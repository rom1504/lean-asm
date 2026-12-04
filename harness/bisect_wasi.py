#!/usr/bin/env python3
"""Ultra-fast O(log N) zero-JSON-parsing streaming WASI bisector for Lean 4 NDJSON files.

Scans raw bytes of an `.ndjson` file for top-level declaration lines
(`"axiom"`, `"def"`, `"thm"`, `"opaque"`, `"quot"`, `"inductive"`) without
parsing JSON, records exact byte offsets of each declaration boundary, and
binary-searches over declaration prefixes `1..N` by streaming the first
`end_offset[mid]` bytes directly into the standalone WASI AOT binary:

    corpora/wasmtime run --allow-precompiled build/lean_kernel_wasi.cwasm

Once the exact first failing declaration `#k` is pinpointed, parses ONLY that
single NDJSON line and resolves its dotted Lean name via backward byte search
(`mmap.rfind`), pinpointing failing declarations even in 332 MiB+ `Init.ndjson`
in a few seconds.
"""

from __future__ import annotations

import argparse
from dataclasses import asdict, dataclass
import json
import mmap
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import threading
import time
from typing import Any, Dict, List, Optional, Tuple

ROOT = Path(__file__).resolve().parent.parent
BUILD_DIR = ROOT / "build"
CORPORA_DIR = ROOT / "corpora"

DEFAULT_WASMTIME = CORPORA_DIR / "wasmtime"
DEFAULT_CWASM = BUILD_DIR / "lean_kernel_wasi.cwasm"
DEFAULT_WASM = BUILD_DIR / "lean_kernel_wasi.wasm"

_DECL_PREFIXES: Tuple[Tuple[bytes, str], ...] = (
    (b'{"axiom":', "axiom"),
    (b'{"def":', "def"),
    (b'{"thm":', "thm"),
    (b'{"opaque":', "opaque"),
    (b'{"quot":', "quot"),
    (b'{"inductive":', "inductive"),
)
_DECL_PREFIX_BYTES: Tuple[bytes, ...] = tuple(p for p, _ in _DECL_PREFIXES)

_WASI_OK_RE = re.compile(r"\bOK\s+(\d+)(?:\s*\(\s*([0-9]+(?:\.[0-9]+)?)\s*ms\s*\))?")
_WASI_ERR_RE = re.compile(r"\bERR\s+(\d+)(?:\s*\(\s*([0-9]+(?:\.[0-9]+)?)\s*ms\s*\))?")

ERR_NAMES: Dict[int, str] = {
    0: "ERR_OK",
    1: "ERR_OOM",
    2: "ERR_UNKNOWN_CONST",
    3: "ERR_TYPE_MISMATCH",
    4: "ERR_NOT_A_FUNCTION",
    5: "ERR_NOT_A_SORT",
    6: "ERR_LEVEL_MISMATCH",
    7: "ERR_LOOSE_BVAR",
    8: "ERR_DUPLICATE_DECL",
    9: "ERR_INVALID_IND",
    10: "ERR_INVALID_PROJ",
    11: "ERR_INVALID_QUOT",
    12: "ERR_MALFORMED_INPUT",
    13: "ERR_STACK_OVERFLOW",
    98: "ERR_WASI_READ",
    99: "ERR_CANARY_CORRUPTED",
}

_STREAM_CHUNK_BYTES = 1024 * 1024  # 1 MiB zero-copy memoryview chunks


@dataclass
class DeclBoundary:
  index: int  # 1-based declaration index
  line_no: int  # 1-based NDJSON line number
  start_offset: int  # byte offset of line start
  end_offset: int  # byte offset immediately after line (including '\n')
  kind: str  # axiom | def | thm | opaque | quot | inductive


@dataclass
class ProbeResult:
  ok: bool
  returncode: int
  err_code: Optional[int]
  err_name: Optional[str]
  checked_decls: Optional[int]
  self_ms: Optional[float]
  wall_ms: float
  stdout: str
  stderr: str
  timed_out: bool = False


def _find_executable(
    explicit: Optional[Path], default: Path, fallback_names: Tuple[str, ...]
) -> Optional[Path]:
  if explicit is not None:
    p = Path(explicit)
    return p if p.is_file() else None
  if default.is_file():
    return default
  for name in fallback_names:
    found = shutil.which(name)
    if found:
      return Path(found)
  return None


def _detect_decl_kind(line: bytes) -> Optional[str]:
  if line.startswith(_DECL_PREFIX_BYTES):
    for prefix, kind in _DECL_PREFIXES:
      if line.startswith(prefix):
        return kind
  # Fallback for non-compact formatting with leading spaces or space after '{'
  stripped = line.lstrip()
  if stripped.startswith(b"{"):
    inner = stripped[1:].lstrip()
    for prefix, kind in _DECL_PREFIXES:
      if inner.startswith(prefix[1:]):
        return kind
  return None


def scan_declaration_boundaries(ndjson_path: Path) -> Tuple[List[DeclBoundary], int, float]:
  """Scan raw NDJSON bytes for declaration line boundaries without JSON parsing.

  Returns (boundaries, total_lines, scan_ms).
  """
  t0 = time.perf_counter()
  boundaries: List[DeclBoundary] = []
  offset = 0
  line_no = 0
  decl_idx = 0
  prefixes = _DECL_PREFIX_BYTES

  with open(ndjson_path, "rb", buffering=4 * 1024 * 1024) as f:
    for line in f:
      line_no += 1
      line_len = len(line)
      end_offset = offset + line_len
      if line.startswith(prefixes):
        decl_idx += 1
        kind = ""
        for prefix, k in _DECL_PREFIXES:
          if line.startswith(prefix):
            kind = k
            break
        boundaries.append(
            DeclBoundary(
                index=decl_idx,
                line_no=line_no,
                start_offset=offset,
                end_offset=end_offset,
                kind=kind,
            )
        )
      elif line[:1] in (b" ", b"\t") or line[:2] == b"{ ":
        kind = _detect_decl_kind(line)
        if kind is not None:
          decl_idx += 1
          boundaries.append(
              DeclBoundary(
                  index=decl_idx,
                  line_no=line_no,
                  start_offset=offset,
                  end_offset=end_offset,
                  kind=kind,
              )
          )
      offset = end_offset

  scan_ms = (time.perf_counter() - t0) * 1000.0
  return boundaries, line_no, scan_ms


def _parse_wasi_output(
    rc: int, stdout: str, stderr: str
) -> Tuple[Optional[int], Optional[str], Optional[int], Optional[float]]:
  err_code: Optional[int] = None
  err_name: Optional[str] = None
  checked_decls: Optional[int] = None
  self_ms: Optional[float] = None

  m_ok = _WASI_OK_RE.search(stdout)
  if m_ok:
    checked_decls = int(m_ok.group(1))
    if m_ok.group(2) is not None:
      self_ms = float(m_ok.group(2))

  m_err = _WASI_ERR_RE.search(stderr) or _WASI_ERR_RE.search(stdout)
  if m_err:
    err_code = int(m_err.group(1))
    err_name = ERR_NAMES.get(err_code, f"ERR_{err_code}")
    if self_ms is None and m_err.group(2) is not None:
      self_ms = float(m_err.group(2))

  if rc != 0 and err_code is None:
    err_name = f"EXIT_{rc}"

  return err_code, err_name, checked_decls, self_ms


def run_wasi_prefix(
    cmd: List[str],
    mm: Optional[mmap.mmap],
    prefix_bytes: int,
    *,
    timeout: float = 120.0,
) -> ProbeResult:
  """Stream the first `prefix_bytes` of `mm` directly to `cmd` stdin via pipe."""
  t0 = time.perf_counter()
  timed_out = False
  proc = subprocess.Popen(
      cmd,
      stdin=subprocess.PIPE,
      stdout=subprocess.PIPE,
      stderr=subprocess.PIPE,
  )

  def _on_timeout() -> None:
    nonlocal timed_out
    timed_out = True
    try:
      proc.kill()
    except OSError:
      pass

  timer = threading.Timer(timeout, _on_timeout)
  timer.daemon = True
  timer.start()

  try:
    assert proc.stdin is not None
    if mm is not None and prefix_bytes > 0:
      mv = memoryview(mm)
      try:
        pos = 0
        while pos < prefix_bytes and not timed_out:
          end = min(pos + _STREAM_CHUNK_BYTES, prefix_bytes)
          try:
            proc.stdin.write(mv[pos:end])
          except (BrokenPipeError, OSError):
            break
          pos = end
      finally:
        mv.release()
    try:
      proc.stdin.close()
    except (BrokenPipeError, OSError):
      pass

    assert proc.stdout is not None and proc.stderr is not None
    out_bytes = proc.stdout.read()
    err_bytes = proc.stderr.read()
    rc = proc.wait()
  finally:
    timer.cancel()

  wall_ms = (time.perf_counter() - t0) * 1000.0
  stdout = out_bytes.decode("utf-8", errors="replace").strip()
  stderr = err_bytes.decode("utf-8", errors="replace").strip()

  if timed_out:
    return ProbeResult(
        ok=False,
        returncode=-1,
        err_code=None,
        err_name="TIMEOUT",
        checked_decls=None,
        self_ms=None,
        wall_ms=wall_ms,
        stdout=stdout,
        stderr=stderr,
        timed_out=True,
    )

  err_code, err_name, checked_decls, self_ms = _parse_wasi_output(rc, stdout, stderr)
  return ProbeResult(
      ok=(rc == 0),
      returncode=rc,
      err_code=err_code,
      err_name=err_name,
      checked_decls=checked_decls,
      self_ms=self_ms,
      wall_ms=wall_ms,
      stdout=stdout,
      stderr=stderr,
      timed_out=False,
  )


def _find_name_def_line(mm: mmap.mmap, name_id: int, search_end: int) -> Optional[bytes]:
  """Locate the NDJSON line defining Name ID `name_id` in `mm[0:search_end]` using backward rfind."""
  # Fast path: lean4export emits sorted keys so `"in"` is always the first key.
  needle_nl = f'\n{{"in":{name_id},'.encode("ascii")
  idx = mm.rfind(needle_nl, 0, search_end)
  if idx != -1:
    line_start = idx + 1
    line_end = mm.find(b"\n", line_start, search_end)
    return mm[line_start : search_end if line_end == -1 else line_end]

  needle_bol = f'{{"in":{name_id},'.encode("ascii")
  if mm[: len(needle_bol)] == needle_bol:
    line_end = mm.find(b"\n", 0, search_end)
    return mm[0 : search_end if line_end == -1 else line_end]

  # Fallback: `"in"` as a later key in the object (e.g., `,"in":14}`).
  for alt in (f',"in":{name_id}}}'.encode("ascii"), f'"in":{name_id},'.encode("ascii")):
    pos = search_end
    while pos > 0:
      hit = mm.rfind(alt, 0, pos)
      if hit == -1:
        break
      line_start = mm.rfind(b"\n", 0, hit)
      line_start = 0 if line_start == -1 else line_start + 1
      line_end = mm.find(b"\n", hit, search_end)
      candidate = mm[line_start : search_end if line_end == -1 else line_end]
      if b'"str"' in candidate or b'"num"' in candidate:
        return candidate
      pos = hit
  return None


def resolve_name_id(
    mm: mmap.mmap,
    name_id: int,
    search_end: int,
    cache: Optional[Dict[int, str]] = None,
) -> str:
  """Resolve a Lean Name ID to its dotted string using targeted backward byte lookups."""
  if name_id == 0:
    return "<anonymous>"
  if cache is None:
    cache = {}

  parts: List[str] = []
  cur = name_id
  seen = set()
  while cur != 0 and cur not in seen:
    if cur in cache:
      parts.append(cache[cur])
      break
    seen.add(cur)
    raw_line = _find_name_def_line(mm, cur, search_end)
    if raw_line is None:
      parts.append(f"<name#{cur}>")
      break
    try:
      obj = json.loads(raw_line)
    except json.JSONDecodeError:
      parts.append(f"<name#{cur}>")
      break
    if "str" in obj and isinstance(obj["str"], dict):
      parts.append(str(obj["str"].get("str", f"<name#{cur}>")))
      cur = int(obj["str"].get("pre", 0))
    elif "num" in obj and isinstance(obj["num"], dict):
      parts.append(str(obj["num"].get("i", f"<name#{cur}>")))
      cur = int(obj["num"].get("pre", 0))
    else:
      parts.append(f"<name#{cur}>")
      break

  resolved = ".".join(reversed(parts))
  cache[name_id] = resolved
  return resolved


def extract_decl_info(
    mm: mmap.mmap, boundary: DeclBoundary
) -> Tuple[str, List[str], str]:
  """Parse ONLY the single failing declaration line and resolve its Lean name(s)."""
  raw_line = mm[boundary.start_offset : boundary.end_offset].rstrip(b"\r\n")
  line_text = raw_line.decode("utf-8", errors="replace")
  try:
    obj = json.loads(line_text)
  except json.JSONDecodeError:
    return boundary.kind, ["<unparseable>"], line_text

  cache: Dict[int, str] = {}
  kind = boundary.kind
  names: List[str] = []

  if "inductive" in obj and isinstance(obj["inductive"], dict):
    kind = "inductive"
    types = obj["inductive"].get("types", [])
    for t in types:
      if isinstance(t, dict) and "name" in t:
        names.append(resolve_name_id(mm, int(t["name"]), boundary.start_offset, cache))
  else:
    for k in ("axiom", "def", "thm", "opaque", "quot"):
      if k in obj and isinstance(obj[k], dict):
        kind = k
        if "name" in obj[k]:
          names.append(resolve_name_id(mm, int(obj[k]["name"]), boundary.start_offset, cache))
        break

  if not names:
    names = ["<unknown>"]
  return kind, names, line_text


def _fmt_bytes(n: int) -> str:
  if n >= 1024 * 1024:
    return f"{n / (1024.0 * 1024.0):.1f} MiB"
  if n >= 1024:
    return f"{n / 1024.0:.1f} KiB"
  return f"{n} B"


def _fmt_probe_short(res: ProbeResult) -> str:
  if res.ok:
    decls_part = f"OK {res.checked_decls}" if res.checked_decls is not None else "OK"
    self_part = f", wasm={res.self_ms:.1f} ms" if res.self_ms is not None else ""
    return f"PASS ({decls_part}, wall={res.wall_ms:.1f} ms{self_part})"
  if res.timed_out:
    return f"TIMEOUT (wall={res.wall_ms:.1f} ms)"
  err_part = f"ERR {res.err_code} ({res.err_name})" if res.err_code is not None else f"rc={res.returncode}"
  return f"FAIL ({err_part}, wall={res.wall_ms:.1f} ms)"


def main(argv: Optional[List[str]] = None) -> int:
  parser = argparse.ArgumentParser(
      description="O(log N) zero-JSON-parsing streaming WASI bisector for Lean 4 NDJSON files."
  )
  parser.add_argument(
      "ndjson",
      type=Path,
      help="Path to the .ndjson export file to bisect.",
  )
  parser.add_argument(
      "--cwasm",
      type=Path,
      default=DEFAULT_CWASM,
      help=f"Path to precompiled AOT .cwasm binary (default: {DEFAULT_CWASM}).",
  )
  parser.add_argument(
      "--wasm",
      type=Path,
      default=None,
      help="Optional path to .wasm binary to run in JIT mode instead of AOT .cwasm.",
  )
  parser.add_argument(
      "--wasmtime",
      type=Path,
      default=None,
      help=f"Path to standalone wasmtime CLI (default: {DEFAULT_WASMTIME}).",
  )
  parser.add_argument(
      "--timeout",
      type=float,
      default=180.0,
      help="Per-probe timeout in seconds (default: 180.0).",
  )
  parser.add_argument(
      "--lo",
      type=int,
      default=1,
      help="Optional 1-based lower bound declaration index for bisection (default: 1).",
  )
  parser.add_argument(
      "--hi",
      type=int,
      default=None,
      help="Optional 1-based upper bound declaration index for bisection (default: N).",
  )
  parser.add_argument(
      "--skip-full-check",
      action="store_true",
      help="Skip initial check at --hi/N and assume it fails.",
  )
  parser.add_argument(
      "--dump-prefix",
      type=Path,
      default=None,
      help="Write the minimal failing NDJSON prefix to this file path.",
  )
  parser.add_argument(
      "--show-line",
      action="store_true",
      help="Print the full raw NDJSON line of the failing declaration without truncation.",
  )
  parser.add_argument(
      "--quiet",
      action="store_true",
      help="Suppress per-step bisection progress logs.",
  )
  parser.add_argument(
      "--json",
      action="store_true",
      help="Emit machine-readable JSON result to stdout.",
  )
  args = parser.parse_args(argv)

  if not args.ndjson.is_file():
    print(f"ERROR: NDJSON file not found: {args.ndjson}", file=sys.stderr)
    return 2

  wasmtime_bin = _find_executable(args.wasmtime, DEFAULT_WASMTIME, ("wasmtime",))
  if wasmtime_bin is None:
    print(f"ERROR: wasmtime binary not found (checked {DEFAULT_WASMTIME} and PATH).", file=sys.stderr)
    return 2

  if args.wasm is not None:
    if not args.wasm.is_file():
      print(f"ERROR: .wasm binary not found: {args.wasm}", file=sys.stderr)
      return 2
    cmd = [str(wasmtime_bin), "run", str(args.wasm)]
    artifact_used = args.wasm
  else:
    if not args.cwasm.is_file():
      print(
          f"ERROR: AOT .cwasm binary not found: {args.cwasm}. Build it with `make aot`.",
          file=sys.stderr,
      )
      return 2
    cmd = [str(wasmtime_bin), "run", "--allow-precompiled", str(args.cwasm)]
    artifact_used = args.cwasm

  t_total_start = time.perf_counter()
  file_size = args.ndjson.stat().st_size
  boundaries, total_lines, scan_ms = scan_declaration_boundaries(args.ndjson)
  n_decls = len(boundaries)

  def _log(msg: str) -> None:
    if not args.quiet and not args.json:
      print(msg, file=sys.stderr, flush=True)

  _log(
      f"[scan] {args.ndjson} ({_fmt_bytes(file_size)}, {total_lines:,} lines) -> "
      f"{n_decls:,} decls indexed in {scan_ms:.1f} ms"
  )

  with open(args.ndjson, "rb") as f:
    mm: Optional[mmap.mmap] = (
        mmap.mmap(f.fileno(), 0, access=mmap.ACCESS_READ) if file_size > 0 else None
    )
    try:
      if n_decls == 0:
        res = run_wasi_prefix(cmd, mm, file_size, timeout=args.timeout)
        total_ms = (time.perf_counter() - t_total_start) * 1000.0
        if args.json:
          print(
              json.dumps(
                  {
                      "file": str(args.ndjson),
                      "file_bytes": file_size,
                      "total_decls": 0,
                      "status": "PASS" if res.ok else "FAIL_PRE_DECL",
                      "probe": asdict(res),
                      "total_ms": round(total_ms, 2),
                  },
                  indent=2,
              )
          )
        else:
          print(f"[result] 0 declarations in file: {_fmt_probe_short(res)}")
        return 0

      lo = max(1, args.lo)
      hi = n_decls if args.hi is None else min(n_decls, args.hi)
      if lo > hi:
        print(f"ERROR: invalid bounds --lo={lo} > --hi={hi} (total decls={n_decls})", file=sys.stderr)
        return 2

      steps = 0
      fail_res: Optional[ProbeResult] = None

      if not args.skip_full_check:
        hi_bytes = boundaries[hi - 1].end_offset
        steps += 1
        hi_res = run_wasi_prefix(cmd, mm, hi_bytes, timeout=args.timeout)
        _log(f"[check hi={hi:,}/{n_decls:,}] ({_fmt_bytes(hi_bytes)}) -> {_fmt_probe_short(hi_res)}")
        if hi_res.ok:
          total_ms = (time.perf_counter() - t_total_start) * 1000.0
          if args.json:
            print(
                json.dumps(
                    {
                        "file": str(args.ndjson),
                        "file_bytes": file_size,
                        "total_lines": total_lines,
                        "total_decls": n_decls,
                        "scan_ms": round(scan_ms, 2),
                        "steps": steps,
                        "status": "PASS",
                        "probe": asdict(hi_res),
                        "total_ms": round(total_ms, 2),
                    },
                    indent=2,
                )
            )
          else:
            print(
                f"PASS: all {hi:,} declarations accepted ({_fmt_probe_short(hi_res)}, "
                f"total={total_ms:.1f} ms)."
            )
          return 0
        fail_res = hi_res

      # O(log N) binary search over [lo, hi]
      max_steps = (hi - lo + 1).bit_length()
      bstep = 0
      while lo < hi:
        mid = (lo + hi) // 2
        bstep += 1
        steps += 1
        mid_bytes = boundaries[mid - 1].end_offset
        res = run_wasi_prefix(cmd, mm, mid_bytes, timeout=args.timeout)
        _log(
            f"[step {bstep}/{max_steps}] mid={mid:,} (line {boundaries[mid - 1].line_no:,}, "
            f"{_fmt_bytes(mid_bytes)}) -> {_fmt_probe_short(res)}"
        )
        if res.ok:
          lo = mid + 1
        else:
          hi = mid
          fail_res = res

      # Ensure we have the exact probe result at `lo`
      failing_boundary = boundaries[lo - 1]
      if fail_res is None:
        steps += 1
        fail_res = run_wasi_prefix(cmd, mm, failing_boundary.end_offset, timeout=args.timeout)

      # If decl #1 failed, check whether the failure occurs even before decl #1
      pre_decl_fail = False
      if lo == 1 and failing_boundary.start_offset > 0:
        pre_res = run_wasi_prefix(cmd, mm, failing_boundary.start_offset, timeout=args.timeout)
        if not pre_res.ok:
          pre_decl_fail = True
          fail_res = pre_res

      assert mm is not None
      decl_kind, decl_names, raw_line_text = extract_decl_info(mm, failing_boundary)
      primary_name = ", ".join(decl_names)

      if args.dump_prefix is not None:
        dump_len = (
            failing_boundary.start_offset if pre_decl_fail else failing_boundary.end_offset
        )
        args.dump_prefix.parent.mkdir(parents=True, exist_ok=True)
        with open(args.dump_prefix, "wb") as out_f:
          pos = 0
          mv = memoryview(mm)
          try:
            while pos < dump_len:
              end = min(pos + _STREAM_CHUNK_BYTES, dump_len)
              out_f.write(mv[pos:end])
              pos = end
          finally:
            mv.release()

      total_ms = (time.perf_counter() - t_total_start) * 1000.0

      if args.json:
        payload: Dict[str, Any] = {
            "file": str(args.ndjson),
            "file_bytes": file_size,
            "total_lines": total_lines,
            "total_decls": n_decls,
            "artifact": str(artifact_used),
            "scan_ms": round(scan_ms, 2),
            "steps": steps,
            "total_ms": round(total_ms, 2),
            "status": "FAIL_PRE_DECL" if pre_decl_fail else "FAIL",
            "failing_decl": {
                "index": failing_boundary.index,
                "line_no": failing_boundary.line_no,
                "kind": decl_kind,
                "names": decl_names,
                "name": primary_name,
                "start_offset": failing_boundary.start_offset,
                "end_offset": failing_boundary.end_offset,
                "ndjson_line": raw_line_text,
            },
            "error": {
                "returncode": fail_res.returncode,
                "err_code": fail_res.err_code,
                "err_name": fail_res.err_name,
                "stdout": fail_res.stdout,
                "stderr": fail_res.stderr,
                "timed_out": fail_res.timed_out,
                "wall_ms": round(fail_res.wall_ms, 2),
            },
        }
        print(json.dumps(payload, indent=2))
      else:
        print("=" * 80)
        if pre_decl_fail:
          print("BISECT RESULT: Failure occurs BEFORE declaration #1 (header/primitive parse error)")
        else:
          print(
              f"BISECT RESULT: First failing declaration is #{failing_boundary.index} "
              f"{primary_name} ({decl_kind})"
          )
        print("=" * 80)
        print(f"File       : {args.ndjson} ({_fmt_bytes(file_size)}, {n_decls:,} decls)")
        print(f"Decl Index : #{failing_boundary.index} / {n_decls:,}")
        print(f"Decl Name  : {primary_name} ({decl_kind})")
        print(
            f"NDJSON Line: {failing_boundary.line_no:,} "
            f"(bytes {failing_boundary.start_offset:,}..{failing_boundary.end_offset:,}, "
            f"prefix {_fmt_bytes(failing_boundary.end_offset)})"
        )
        if fail_res.err_code is not None:
          print(f"Error      : ERR {fail_res.err_code} ({fail_res.err_name})")
        elif fail_res.timed_out:
          print(f"Error      : TIMEOUT after {args.timeout:.1f}s")
        else:
          print(f"Error      : exit code {fail_res.returncode} ({fail_res.stderr or fail_res.stdout})")
        if fail_res.stderr:
          print(f"Stderr     : {fail_res.stderr}")
        if fail_res.stdout:
          print(f"Stdout     : {fail_res.stdout}")
        print(f"Timing     : scan={scan_ms:.1f} ms | probes={steps} | total={total_ms:.1f} ms")
        if args.dump_prefix is not None:
          print(f"Prefix Dump: {args.dump_prefix}")
        if args.show_line or len(raw_line_text) <= 240:
          print(f"NDJSON     : {raw_line_text}")
        else:
          print(f"NDJSON     : {raw_line_text[:240]}... ({len(raw_line_text)} chars; pass --show-line for full)")
        print("=" * 80)

      return 0
    finally:
      if mm is not None:
        mm.close()


if __name__ == "__main__":
  sys.exit(main())
