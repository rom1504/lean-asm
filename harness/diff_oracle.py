#!/usr/bin/env python3
"""Differential oracle & head-to-head benchmark: lean-asm (Wasm AOT) vs. Rust nanoda_bin.

Runs both lean-asm (via KernelRunner AOT + ndjson.pack_ndjson) and Rust nanoda_bin
on any lean4export v3.0 / v3.1 NDJSON file (or a valid prefix of its first N declarations),
reporting exact differential verdict agreement (MATCH / DIVERGE), failing declaration
bisection, wall-clock timings (separating NDJSON->binary pack time from pure Wasm AOT
kernel time), peak memory, binary size comparison, and exact speed ratio.
"""

from __future__ import annotations

import argparse
from dataclasses import asdict, dataclass
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time
from typing import Any, Dict, List, Optional, Tuple, Union

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT / "harness") not in sys.path:
  sys.path.insert(0, str(ROOT / "harness"))

import build
import ndjson
from runner import KernelRunner

DEFAULT_NANODA_BIN = ROOT / "corpora" / "nanoda_lib" / "target" / "release" / "nanoda_bin"

_CHECKED_RE = re.compile(r"Checked\s+(\d+)\s+declarations")


def find_nanoda_bin(explicit: Optional[Path] = None) -> Optional[Path]:
  """Locate the nanoda_bin executable (explicit path, repo default, or PATH)."""
  if explicit is not None:
    p = Path(explicit)
    return p if p.is_file() else None
  if DEFAULT_NANODA_BIN.is_file():
    return DEFAULT_NANODA_BIN
  on_path = shutil.which("nanoda_bin") or shutil.which("nanoda_lib")
  return Path(on_path) if on_path else None


def slice_ndjson_prefix(ndjson_text: str, max_decls: int) -> Tuple[str, int]:
  """Slice an NDJSON export into a valid NDJSON prefix of the first `max_decls` declarations.

  Counts top-level declarations identically to `ndjson.pack_ndjson` so that both
  lean-asm and nanoda_bin receive the exact same prefix stream.
  """
  if max_decls < 0:
    raise ValueError(f"max_decls must be >= 0, got {max_decls}")

  out_lines: List[str] = []
  decl_count = 0
  quot_seen = False

  for raw_line in ndjson_text.splitlines():
    line = raw_line.strip()
    if not line:
      continue
    obj = json.loads(line)

    # Always keep metadata header
    if "meta" in obj:
      out_lines.append(line)
      continue

    if decl_count >= max_decls:
      break

    # Non-declaration DAG definitions (names, levels, exprs)
    if "in" in obj or "il" in obj or "ie" in obj:
      out_lines.append(line)
      continue

    # Declarations
    if "axiom" in obj or "def" in obj or "thm" in obj or "opaque" in obj:
      key = next(k for k in ("axiom", "def", "thm", "opaque") if k in obj)
      val = obj[key]
      if isinstance(val, list):
        remaining = max_decls - decl_count
        if len(val) <= remaining:
          out_lines.append(line)
          decl_count += len(val)
        else:
          out_lines.append(json.dumps({key: val[:remaining]}, separators=(",", ":")))
          decl_count += remaining
          break
      else:
        out_lines.append(line)
        decl_count += 1
      continue

    if "quot" in obj:
      if not quot_seen:
        out_lines.append(line)
        quot_seen = True
        decl_count += 1
      else:
        # Subsequent quot entries (Quot.mk/lift/ind) belong to the same quot block
        out_lines.append(line)
      continue

    if "inductive" in obj:
      ind = obj["inductive"]
      types = ind.get("types")
      if types is None:
        types = ind.get("inductiveVals", [])
      out_lines.append(line)
      decl_count += max(1, len(types))
      continue

    # Pass through any other recognized line
    out_lines.append(line)

  return ("\n".join(out_lines) + "\n") if out_lines else "", decl_count


@dataclass
class NanodaResult:
  ok: bool
  returncode: int
  wall_ms: float
  all_wall_ms: List[float]
  peak_rss_mib: float
  binary_bytes: int
  checked_decls: Optional[int]
  stdout: str
  stderr: str


@dataclass
class LeanAsmResult:
  ok: bool
  ret: int
  err_code: int
  err_name: str
  err_a: int
  err_b: int
  canaries_ok: bool
  pack_ms: float
  aot_ms: float
  all_aot_ms: List[float]
  total_ms: float
  peak_mem_mib: float
  wasm_bytes: int
  aot_bytes: int
  decl_count: int
  payload_bytes: int
  failing_index: Optional[int] = None
  failing_decl: Optional[str] = None


@dataclass
class DiffReport:
  export_path: str
  prefix: Optional[int]
  verdict: str  # "MATCH" or "DIVERGE"
  lean_asm: LeanAsmResult
  nanoda: NanodaResult
  speed_ratio: Optional[float]        # nanoda_ms / lean_asm_aot_ms
  total_speed_ratio: Optional[float]  # nanoda_ms / (pack_ms + lean_asm_aot_ms)
  size_ratio: Optional[float]         # nanoda_bytes / wasm_bytes


def _run_subprocess_with_rusage(
    cmd: List[str],
    timeout: float = 120.0,
) -> Tuple[int, float, float, str, str]:
  """Run a command and return (returncode, wall_ms, peak_rss_mib, stdout, stderr).

  Uses tempfile redirection + os.wait4 to measure exact per-process ru_maxrss
  without pipe-buffer deadlock risk.
  """
  with tempfile.TemporaryFile() as f_out, tempfile.TemporaryFile() as f_err:
    t0 = time.perf_counter()
    proc = subprocess.Popen(cmd, stdout=f_out, stderr=f_err)
    try:
      if hasattr(os, "wait4"):
        _, status, rusage = os.wait4(proc.pid, 0)
        dt_ms = (time.perf_counter() - t0) * 1000.0
        rc = os.waitstatus_to_exitcode(status)
        proc.returncode = rc
        # On Linux ru_maxrss is in KiB; on macOS it is in bytes.
        rss_mib = (
            rusage.ru_maxrss / (1024.0 * 1024.0)
            if sys.platform == "darwin"
            else rusage.ru_maxrss / 1024.0
        )
      else:
        rc = proc.wait(timeout=timeout)
        dt_ms = (time.perf_counter() - t0) * 1000.0
        rss_mib = 0.0
    except subprocess.TimeoutExpired:
      proc.kill()
      proc.wait()
      raise
    f_out.seek(0)
    f_err.seek(0)
    stdout = f_out.read().decode("utf-8", errors="replace")
    stderr = f_err.read().decode("utf-8", errors="replace")
    return rc, dt_ms, rss_mib, stdout, stderr


def run_nanoda(
    export_path: Path,
    nanoda_bin: Optional[Path] = None,
    *,
    iters: int = 1,
    timeout: float = 120.0,
) -> NanodaResult:
  """Run Rust nanoda_bin on an NDJSON export file via a temp JSON config."""
  exe = find_nanoda_bin(nanoda_bin)
  if exe is None:
    raise FileNotFoundError(
        f"nanoda_bin not found (checked {nanoda_bin or DEFAULT_NANODA_BIN} and PATH)"
    )

  cfg_obj = {
      "export_file_path": str(export_path.resolve()),
      "num_threads": 1,
      "unsafe_permit_all_axioms": True,
      "unpermitted_axiom_hard_error": False,
      "nat_extension": True,
      "string_extension": True,
      "print_success_message": True,
      "print_axioms": False,
  }

  binary_bytes = exe.stat().st_size
  all_ms: List[float] = []
  peak_rss = 0.0
  rc = 0
  stdout = ""
  stderr = ""

  with tempfile.NamedTemporaryFile(mode="w", suffix=".json", encoding="utf-8", delete=False) as tf:
    json.dump(cfg_obj, tf)
    cfg_path = Path(tf.name)

  try:
    for _ in range(max(1, iters)):
      rc, dt_ms, rss_mib, stdout, stderr = _run_subprocess_with_rusage(
          [str(exe), str(cfg_path)], timeout=timeout
      )
      all_ms.append(dt_ms)
      if rss_mib > peak_rss:
        peak_rss = rss_mib
  finally:
    cfg_path.unlink(missing_ok=True)

  checked_decls: Optional[int] = None
  m = _CHECKED_RE.search(stdout)
  if m:
    checked_decls = int(m.group(1))

  return NanodaResult(
      ok=(rc == 0),
      returncode=rc,
      wall_ms=min(all_ms),
      all_wall_ms=all_ms,
      peak_rss_mib=peak_rss,
      binary_bytes=binary_bytes,
      checked_decls=checked_decls,
      stdout=stdout.strip(),
      stderr=stderr.strip(),
  )


def build_aot_runner(
    wasm_bytes: Optional[bytes] = None,
) -> Tuple[KernelRunner, bytes, bytes]:
  """Assemble lean-asm and return (r_aot, wasm_bytes, aot_bytes)."""
  if wasm_bytes is None:
    wasm_bytes, _ = build.assemble()
  aot_bytes = KernelRunner.precompile_aot(
      wasm_bytes=wasm_bytes, consume_fuel=False, opt_level="speed"
  )
  r_aot = KernelRunner.from_aot(
      aot_bytes=aot_bytes, wasm_bytes=wasm_bytes, consume_fuel=False, opt_level="speed"
  )
  return r_aot, wasm_bytes, aot_bytes


def run_lean_asm_ndjson(
    ndjson_text_or_path: Union[str, os.PathLike],
    r_aot: KernelRunner,
    *,
    wasm_size: int,
    aot_size: int,
    iters: int = 3,
    bisect_on_fail: bool = True,
) -> LeanAsmResult:
  """Pack NDJSON and run lean-asm Wasm AOT kernel, optionally bisecting on failure."""
  t_pack0 = time.perf_counter()
  payload, meta = ndjson.pack_ndjson(ndjson_text_or_path)
  pack_ms = (time.perf_counter() - t_pack0) * 1000.0

  # Warmup + timed runs
  res = r_aot.check_binary(payload, reinit=True)
  all_aot_ms: List[float] = []
  if iters <= 1:
    all_aot_ms.append(res.wall_ms)
  else:
    for _ in range(iters):
      r = r_aot.check_binary(payload, reinit=True)
      all_aot_ms.append(r.wall_ms)
      res = r

  aot_ms = min(all_aot_ms)
  peak_mem_mib = (res.peak_pages * 65536) / (1024.0 * 1024.0)

  failing_index: Optional[int] = None
  failing_decl: Optional[str] = None
  if not res.ok and bisect_on_fail and meta["decl_count"] > 0:
    binfo = ndjson.bisect_ndjson(ndjson_text_or_path, r_aot)
    failing_index = binfo["failing_index"]
    failing_decl = binfo["failing_decl"]

  return LeanAsmResult(
      ok=res.ok,
      ret=res.ret,
      err_code=res.err_code,
      err_name=res.err_name,
      err_a=res.err_a,
      err_b=res.err_b,
      canaries_ok=res.canaries_ok,
      pack_ms=pack_ms,
      aot_ms=aot_ms,
      all_aot_ms=all_aot_ms,
      total_ms=pack_ms + aot_ms,
      peak_mem_mib=peak_mem_mib,
      wasm_bytes=wasm_size,
      aot_bytes=aot_size,
      decl_count=meta["decl_count"],
      payload_bytes=len(payload),
      failing_index=failing_index,
      failing_decl=failing_decl,
  )


def compare_export(
    export_path: Path,
    *,
    prefix: Optional[int] = None,
    nanoda_bin: Optional[Path] = None,
    r_aot: Optional[KernelRunner] = None,
    wasm_bytes: Optional[bytes] = None,
    iters: int = 3,
    nanoda_iters: int = 1,
    bisect_on_fail: bool = True,
) -> DiffReport:
  """Run differential comparison of lean-asm vs. nanoda_bin on an NDJSON export."""
  export_path = Path(export_path)
  if not export_path.is_file():
    raise FileNotFoundError(f"Export file not found: {export_path}")

  temp_prefix_path: Optional[Path] = None
  try:
    if prefix is not None:
      raw_text = export_path.read_text(encoding="utf-8")
      sliced_text, _ = slice_ndjson_prefix(raw_text, prefix)
      with tempfile.NamedTemporaryFile(
          mode="w", suffix=".ndjson", encoding="utf-8", delete=False
      ) as tf:
        tf.write(sliced_text)
        temp_prefix_path = Path(tf.name)
      target_path = temp_prefix_path
      lean_input: Union[str, Path] = sliced_text
    else:
      target_path = export_path
      lean_input = export_path

    # Run nanoda_bin before loading Wasmtime (when r_aot is not pre-created)
    # so Linux fork/vfork ru_maxrss is not inflated by Wasmtime's 64 MiB memory.
    na_res = run_nanoda(target_path, nanoda_bin=nanoda_bin, iters=nanoda_iters)

    if r_aot is None:
      r_aot, wasm_bytes, aot_bytes = build_aot_runner(wasm_bytes=wasm_bytes)
      wasm_size = len(wasm_bytes)
      aot_size = len(aot_bytes)
    else:
      wasm_size = r_aot.wasm_size if r_aot.wasm_size else (len(wasm_bytes) if wasm_bytes else 0)
      aot_size = r_aot.aot_size

    la_res = run_lean_asm_ndjson(
        lean_input,
        r_aot,
        wasm_size=wasm_size,
        aot_size=aot_size,
        iters=iters,
        bisect_on_fail=bisect_on_fail,
    )
  finally:
    if temp_prefix_path is not None:
      temp_prefix_path.unlink(missing_ok=True)

  verdict = "MATCH" if (la_res.ok == na_res.ok) else "DIVERGE"
  speed_ratio = (na_res.wall_ms / la_res.aot_ms) if la_res.aot_ms > 0 else None
  total_speed_ratio = (na_res.wall_ms / la_res.total_ms) if la_res.total_ms > 0 else None
  size_ratio = (na_res.binary_bytes / la_res.wasm_bytes) if la_res.wasm_bytes > 0 else None

  return DiffReport(
      export_path=str(export_path),
      prefix=prefix,
      verdict=verdict,
      lean_asm=la_res,
      nanoda=na_res,
      speed_ratio=speed_ratio,
      total_speed_ratio=total_speed_ratio,
      size_ratio=size_ratio,
  )


def _display_name(p: Path) -> str:
  return f"{p.parent.name}/{p.name}" if p.name == "export" and p.parent.name else p.name


def format_report(rep: DiffReport) -> str:
  """Format a DiffReport as a clean human-readable summary."""
  la = rep.lean_asm
  na = rep.nanoda
  lines: List[str] = []
  title = _display_name(Path(rep.export_path))
  if rep.prefix is not None:
    title += f" (prefix={rep.prefix})"
  lines.append(f"=== Differential Oracle: {title} ===")
  lines.append(f"Verdict:      {rep.verdict}  (lean-asm={'ACCEPT' if la.ok else 'REJECT'} | nanoda_bin={'ACCEPT' if na.ok else 'REJECT'})")
  lines.append(
      f"Decls:        lean-asm={la.decl_count} top-level"
      + (f" | nanoda_bin={na.checked_decls} total" if na.checked_decls is not None else "")
  )

  if not la.ok:
    fail_str = f"{la.err_name} (code={la.err_code}, a={la.err_a}, b={la.err_b}, canaries={la.canaries_ok})"
    if la.failing_decl is not None:
      fail_str += f" @ decl #{la.failing_index}: {la.failing_decl}"
    lines.append(f"lean-asm err: {fail_str}")
  lines.append(
      f"nanoda_bin:   exit={na.returncode}"
      + (f" ({na.stdout})" if na.ok and na.stdout else "")
  )
  if not na.ok and na.stderr:
    first_err = " | ".join(line.strip() for line in na.stderr.splitlines()[:2] if line.strip())
    lines.append(f"nanoda err:   {first_err}")

  lines.append(
      f"Timing:       lean-asm pack={la.pack_ms:.2f} ms | AOT kernel={la.aot_ms:.2f} ms "
      f"(total={la.total_ms:.2f} ms) | nanoda_bin={na.wall_ms:.2f} ms"
  )
  if rep.speed_ratio is not None:
    lines.append(
        f"Speed ratio:  {rep.speed_ratio:.2f}x (nanoda_ms / lean_asm_aot_ms)"
        + (f" | {rep.total_speed_ratio:.2f}x end-to-end" if rep.total_speed_ratio is not None else "")
    )
  lines.append(
      f"Peak memory:  lean-asm={la.peak_mem_mib:.2f} MiB (Wasm linear mem) | "
      f"nanoda_bin={na.peak_rss_mib:.2f} MiB (RSS)"
  )
  wasm_kb = la.wasm_bytes / 1024.0
  nanoda_mb = na.binary_bytes / (1024.0 * 1024.0)
  size_str = f"Binary size:  lean-asm={wasm_kb:.1f} KiB (.wasm) vs nanoda_bin={nanoda_mb:.2f} MiB"
  if rep.size_ratio is not None:
    size_str += f" ({rep.size_ratio:.1f}x smaller)"
  lines.append(size_str)
  return "\n".join(lines)


def main(argv: Optional[List[str]] = None) -> int:
  parser = argparse.ArgumentParser(
      description="Differential oracle & head-to-head benchmark: lean-asm vs. Rust nanoda_bin"
  )
  parser.add_argument(
      "exports",
      nargs="+",
      type=Path,
      help="Path(s) to lean4export v3.0/v3.1 NDJSON export file(s)",
  )
  parser.add_argument(
      "--prefix",
      type=int,
      default=None,
      help="Compare on a valid NDJSON prefix of the first N declarations",
  )
  parser.add_argument(
      "--iters",
      type=int,
      default=3,
      help="Number of timed Wasm AOT iterations (default: 3)",
  )
  parser.add_argument(
      "--nanoda-iters",
      type=int,
      default=1,
      help="Number of timed nanoda_bin iterations (default: 1)",
  )
  parser.add_argument(
      "--nanoda",
      type=Path,
      default=None,
      help=f"Path to nanoda_bin executable (default: {DEFAULT_NANODA_BIN})",
  )
  parser.add_argument(
      "--no-bisect",
      action="store_true",
      help="Skip O(log N) failing-declaration bisection when lean-asm rejects",
  )
  parser.add_argument(
      "--json",
      action="store_true",
      help="Emit machine-readable JSON output",
  )
  args = parser.parse_args(argv)

  # Pre-slice prefixes (if requested) and run nanoda_bin BEFORE loading Wasmtime
  # so Linux fork/vfork ru_maxrss is not inflated by Wasmtime's linear memory.
  prepared: List[Tuple[Path, Union[str, Path], NanodaResult]] = []
  temp_files: List[Path] = []
  try:
    for exp_path in args.exports:
      if not exp_path.is_file():
        raise FileNotFoundError(f"Export file not found: {exp_path}")
      if args.prefix is not None:
        raw_text = exp_path.read_text(encoding="utf-8")
        sliced_text, _ = slice_ndjson_prefix(raw_text, args.prefix)
        with tempfile.NamedTemporaryFile(
            mode="w", suffix=".ndjson", encoding="utf-8", delete=False
        ) as tf:
          tf.write(sliced_text)
          tmp_p = Path(tf.name)
        temp_files.append(tmp_p)
        na_res = run_nanoda(tmp_p, nanoda_bin=args.nanoda, iters=args.nanoda_iters)
        prepared.append((exp_path, sliced_text, na_res))
      else:
        na_res = run_nanoda(exp_path, nanoda_bin=args.nanoda, iters=args.nanoda_iters)
        prepared.append((exp_path, exp_path, na_res))

    r_aot, wasm_bytes, aot_bytes = build_aot_runner()
    reports: List[DiffReport] = []
    any_diverge = False

    for exp_path, lean_input, na_res in prepared:
      la_res = run_lean_asm_ndjson(
          lean_input,
          r_aot,
          wasm_size=len(wasm_bytes),
          aot_size=len(aot_bytes),
          iters=args.iters,
          bisect_on_fail=not args.no_bisect,
      )
      verdict = "MATCH" if (la_res.ok == na_res.ok) else "DIVERGE"
      rep = DiffReport(
          export_path=str(exp_path),
          prefix=args.prefix,
          verdict=verdict,
          lean_asm=la_res,
          nanoda=na_res,
          speed_ratio=(na_res.wall_ms / la_res.aot_ms) if la_res.aot_ms > 0 else None,
          total_speed_ratio=(na_res.wall_ms / la_res.total_ms) if la_res.total_ms > 0 else None,
          size_ratio=(na_res.binary_bytes / la_res.wasm_bytes) if la_res.wasm_bytes > 0 else None,
      )
      reports.append(rep)
      if rep.verdict != "MATCH":
        any_diverge = True
      if not args.json:
        print(format_report(rep))
        if len(args.exports) > 1:
          print()
  finally:
    for tmp_p in temp_files:
      tmp_p.unlink(missing_ok=True)

  if args.json:
    payload = [asdict(r) for r in reports]
    print(json.dumps(payload if len(payload) > 1 else payload[0], indent=2))

  return 1 if any_diverge else 0


if __name__ == "__main__":
  raise SystemExit(main())
