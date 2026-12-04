#!/usr/bin/env python3
"""Official lean-kernel-arena Soundness & Conformance Suite Runner.

Discovers every `.ndjson` test under `corpora/lean-kernel-arena/tests/`,
reads its paired `.yaml` metadata file for the expected outcome
(`ACCEPT`, `REJECT`, or `EITHER`), and evaluates:
  - lean-asm Pure Wasm AOT (`corpora/wasmtime run --allow-precompiled build/lean_kernel_wasi.cwasm < test.ndjson`)
  - nanoda_bin Rust LTO    (`corpora/nanoda_lib/target/release/nanoda_bin <cfg.json>`)
  - nano-lean nl-fast      (`corpora/nano-lean/target/release/nl-fast -q -j 1 <test.ndjson>`, if present)

Prints a clean side-by-side comparison table and per-engine soundness/completeness
summary, or structured JSON with `--json`.
"""

from __future__ import annotations

import argparse
from dataclasses import asdict, dataclass, field
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time
from typing import Any, Dict, List, Optional, Tuple

ROOT = Path(__file__).resolve().parent.parent
CORPORA_DIR = ROOT / "corpora"
BUILD_DIR = ROOT / "build"

DEFAULT_ARENA_TESTS_DIR = CORPORA_DIR / "lean-kernel-arena" / "tests"
DEFAULT_WASMTIME = CORPORA_DIR / "wasmtime"
DEFAULT_CWASM = BUILD_DIR / "lean_kernel_wasi.cwasm"
DEFAULT_NANODA_BIN = CORPORA_DIR / "nanoda_lib" / "target" / "release" / "nanoda_bin"
DEFAULT_NL_FAST = CORPORA_DIR / "nano-lean" / "target" / "release" / "nl-fast"

_WASI_ERR_RE = re.compile(r"\bERR\s+(\d+)")
_WASI_OK_RE = re.compile(r"\bOK\s+(\d+)")


@dataclass
class EngineResult:
  available: bool
  verdict: str  # ACCEPT | REJECT | TRAP | CRASH | TIMEOUT | N/A
  returncode: Optional[int] = None
  elapsed_ms: Optional[float] = None
  detail: str = ""
  stdout: str = ""
  stderr: str = ""


@dataclass
class ArenaTestCase:
  name: str  # relative path without .ndjson, e.g. "bugs/closure-level-subst"
  category: str  # e.g. "bugs", "corner-cases", "other"
  ndjson_path: str
  yaml_path: str
  expected: str  # ACCEPT | REJECT | EITHER | UNKNOWN
  lean_asm: EngineResult
  nanoda: EngineResult
  nano_lean: EngineResult
  lean_asm_match: bool = False
  lean_asm_status: str = ""  # PASS | SOUNDNESS! | COMPLETENESS! | TRAP! | N/A
  nanoda_match: Optional[bool] = None
  nano_lean_match: Optional[bool] = None


@dataclass
class EngineSummary:
  engine: str
  available: bool
  total: int = 0
  passed: int = 0
  false_accepts: List[str] = field(default_factory=list)  # SOUNDNESS!
  false_rejects: List[str] = field(default_factory=list)  # COMPLETENESS!
  traps_or_crashes: List[str] = field(default_factory=list)
  timeouts: List[str] = field(default_factory=list)


def parse_arena_yaml(yaml_path: Path) -> Dict[str, str]:
  """Parse minimal top-level fields (`outcome`, `file`) from an arena `.yaml` file.

  Avoids requiring PyYAML while supporting the standard arena YAML metadata schema.
  """
  meta: Dict[str, str] = {}
  if not yaml_path.is_file():
    return meta
  for raw_line in yaml_path.read_text(encoding="utf-8", errors="replace").splitlines():
    if not raw_line or raw_line[0].isspace() or raw_line.startswith("#"):
      continue
    if ":" not in raw_line:
      continue
    key, val = raw_line.split(":", 1)
    key = key.strip()
    val = val.strip()
    if "#" in val:
      val = val.split("#", 1)[0].strip()
    if len(val) >= 2 and val[0] == val[-1] and val[0] in ("'", '"'):
      val = val[1:-1]
    if key in ("outcome", "file"):
      meta[key] = val
  return meta


def normalize_expected(raw_outcome: Optional[str]) -> str:
  if not raw_outcome:
    return "UNKNOWN"
  low = raw_outcome.strip().lower()
  if low == "accept":
    return "ACCEPT"
  if low == "reject":
    return "REJECT"
  if low == "either":
    return "EITHER"
  return raw_outcome.strip().upper()


def discover_arena_tests(tests_dir: Path, name_filter: Optional[str] = None) -> List[Tuple[str, str, Path, Path, str]]:
  """Return sorted list of (name, category, ndjson_path, yaml_path, expected)."""
  tests: List[Tuple[str, str, Path, Path, str]] = []
  if not tests_dir.is_dir():
    return tests
  for ndjson_path in sorted(tests_dir.rglob("*.ndjson")):
    rel = ndjson_path.relative_to(tests_dir)
    name = rel.with_suffix("").as_posix()
    if name_filter and name_filter not in name:
      continue
    category = rel.parts[0] if len(rel.parts) > 1 else "root"
    yaml_path = ndjson_path.with_suffix(".yaml")
    meta = parse_arena_yaml(yaml_path)
    expected = normalize_expected(meta.get("outcome"))
    tests.append((name, category, ndjson_path, yaml_path, expected))
  return tests


def _truncate(text: str, limit: int = 300) -> str:
  s = text.strip()
  if len(s) <= limit:
    return s
  return s[: limit - 3] + "..."


def run_lean_asm(
    wasmtime_bin: Path,
    cwasm_path: Path,
    ndjson_path: Path,
    timeout: float,
) -> EngineResult:
  if not wasmtime_bin.is_file() or not cwasm_path.is_file():
    return EngineResult(available=False, verdict="N/A", detail="missing wasmtime or .cwasm")
  cmd = [str(wasmtime_bin), "run", "--allow-precompiled", str(cwasm_path)]
  t0 = time.perf_counter()
  try:
    with open(ndjson_path, "rb") as f_in:
      proc = subprocess.run(
          cmd,
          stdin=f_in,
          capture_output=True,
          timeout=timeout,
          check=False,
      )
    dt_ms = (time.perf_counter() - t0) * 1000.0
  except subprocess.TimeoutExpired:
    return EngineResult(
        available=True,
        verdict="TIMEOUT",
        returncode=None,
        elapsed_ms=timeout * 1000.0,
        detail=f"timeout>{timeout:.1f}s",
    )

  stdout = proc.stdout.decode("utf-8", errors="replace").strip()
  stderr = proc.stderr.decode("utf-8", errors="replace").strip()
  rc = proc.returncode
  combined_lower = (stdout + "\n" + stderr).lower()

  if rc == 0:
    m_ok = _WASI_OK_RE.search(stdout)
    detail = f"OK {m_ok.group(1)}" if m_ok else "OK"
    return EngineResult(
        available=True,
        verdict="ACCEPT",
        returncode=rc,
        elapsed_ms=round(dt_ms, 2),
        detail=detail,
        stdout=_truncate(stdout),
        stderr=_truncate(stderr),
    )

  # Detect Wasm trap / signal crash vs clean kernel rejection (ERR <code>, rc == 1)
  is_trap = (
      rc < 0
      or "wasm trap" in combined_lower
      or "error while executing" in combined_lower
      or (rc != 1)
  )
  if is_trap:
    return EngineResult(
        available=True,
        verdict="TRAP",
        returncode=rc,
        elapsed_ms=round(dt_ms, 2),
        detail=f"rc={rc}",
        stdout=_truncate(stdout),
        stderr=_truncate(stderr),
    )

  m_err = _WASI_ERR_RE.search(stderr) or _WASI_ERR_RE.search(stdout)
  detail = f"ERR {m_err.group(1)}" if m_err else f"rc={rc}"
  return EngineResult(
      available=True,
      verdict="REJECT",
      returncode=rc,
      elapsed_ms=round(dt_ms, 2),
      detail=detail,
      stdout=_truncate(stdout),
      stderr=_truncate(stderr),
  )


def run_nanoda(
    nanoda_bin: Path,
    ndjson_path: Path,
    timeout: float,
) -> EngineResult:
  if not nanoda_bin.is_file():
    return EngineResult(available=False, verdict="N/A", detail="missing nanoda_bin")

  cfg_obj = {
      "export_file_path": str(ndjson_path.resolve()),
      "num_threads": 1,
      "unsafe_permit_all_axioms": True,
      "unpermitted_axiom_hard_error": False,
      "nat_extension": True,
      "string_extension": True,
      "print_success_message": True,
      "print_axioms": False,
  }
  with tempfile.NamedTemporaryFile(
      mode="w", suffix=".json", encoding="utf-8", delete=False
  ) as tf:
    json.dump(cfg_obj, tf)
    cfg_path = Path(tf.name)

  try:
    t0 = time.perf_counter()
    try:
      proc = subprocess.run(
          [str(nanoda_bin), str(cfg_path)],
          capture_output=True,
          timeout=timeout,
          check=False,
      )
      dt_ms = (time.perf_counter() - t0) * 1000.0
    except subprocess.TimeoutExpired:
      return EngineResult(
          available=True,
          verdict="TIMEOUT",
          returncode=None,
          elapsed_ms=timeout * 1000.0,
          detail=f"timeout>{timeout:.1f}s",
      )
  finally:
    try:
      cfg_path.unlink()
    except OSError:
      pass

  stdout = proc.stdout.decode("utf-8", errors="replace").strip()
  stderr = proc.stderr.decode("utf-8", errors="replace").strip()
  rc = proc.returncode
  if rc == 0:
    verdict = "ACCEPT"
  elif rc < 0:
    verdict = "CRASH"
  else:
    verdict = "REJECT"

  return EngineResult(
      available=True,
      verdict=verdict,
      returncode=rc,
      elapsed_ms=round(dt_ms, 2),
      detail=f"rc={rc}",
      stdout=_truncate(stdout),
      stderr=_truncate(stderr),
  )


def run_nano_lean(
    nl_fast_bin: Path,
    ndjson_path: Path,
    timeout: float,
) -> EngineResult:
  if not nl_fast_bin.is_file():
    return EngineResult(available=False, verdict="N/A", detail="not built")

  cmd = [str(nl_fast_bin), "-q", "-j", "1", str(ndjson_path.resolve())]
  t0 = time.perf_counter()
  try:
    proc = subprocess.run(
        cmd,
        capture_output=True,
        timeout=timeout,
        check=False,
    )
    dt_ms = (time.perf_counter() - t0) * 1000.0
  except subprocess.TimeoutExpired:
    return EngineResult(
        available=True,
        verdict="TIMEOUT",
        returncode=None,
        elapsed_ms=timeout * 1000.0,
        detail=f"timeout>{timeout:.1f}s",
    )

  stdout = proc.stdout.decode("utf-8", errors="replace").strip()
  stderr = proc.stderr.decode("utf-8", errors="replace").strip()
  rc = proc.returncode
  if rc == 0:
    verdict = "ACCEPT"
  elif rc < 0:
    verdict = "CRASH"
  else:
    verdict = "REJECT"

  return EngineResult(
      available=True,
      verdict=verdict,
      returncode=rc,
      elapsed_ms=round(dt_ms, 2),
      detail=f"rc={rc}",
      stdout=_truncate(stdout),
      stderr=_truncate(stderr),
  )


def evaluate_match(expected: str, result: EngineResult) -> Tuple[Optional[bool], str]:
  """Compare an engine verdict against expected arena outcome.

  Returns (matched_or_None, status_label).
  """
  if not result.available or result.verdict == "N/A":
    return None, "N/A"
  v = result.verdict
  if v in ("TRAP", "CRASH"):
    return False, f"{v}!"
  if v == "TIMEOUT":
    return False, "TIMEOUT!"
  if expected == "EITHER":
    return (v in ("ACCEPT", "REJECT")), ("PASS" if v in ("ACCEPT", "REJECT") else f"{v}!")
  if expected == "ACCEPT":
    if v == "ACCEPT":
      return True, "PASS"
    return False, "COMPLETENESS!"
  if expected == "REJECT":
    if v == "REJECT":
      return True, "PASS"
    return False, "SOUNDNESS!"
  return False, "UNKNOWN"


def summarize_engine(
    engine_name: str,
    cases: List[ArenaTestCase],
    getter,
) -> EngineSummary:
  if not cases:
    return EngineSummary(engine=engine_name, available=False)
  first_res: EngineResult = getter(cases[0])
  if not first_res.available:
    return EngineSummary(engine=engine_name, available=False, total=len(cases))

  summary = EngineSummary(engine=engine_name, available=True, total=len(cases))
  for tc in cases:
    res: EngineResult = getter(tc)
    matched, status = evaluate_match(tc.expected, res)
    if matched:
      summary.passed += 1
    elif status == "SOUNDNESS!":
      summary.false_accepts.append(tc.name)
    elif status == "COMPLETENESS!":
      summary.false_rejects.append(tc.name)
    elif res.verdict in ("TRAP", "CRASH"):
      summary.traps_or_crashes.append(f"{tc.name} ({res.verdict}, {res.detail})")
    elif res.verdict == "TIMEOUT":
      summary.timeouts.append(tc.name)
  return summary


def run_suite(
    arena_tests_dir: Path = DEFAULT_ARENA_TESTS_DIR,
    wasmtime_bin: Path = DEFAULT_WASMTIME,
    cwasm_path: Path = DEFAULT_CWASM,
    nanoda_bin: Path = DEFAULT_NANODA_BIN,
    nl_fast_bin: Path = DEFAULT_NL_FAST,
    timeout: float = 30.0,
    name_filter: Optional[str] = None,
) -> Dict[str, Any]:
  discovered = discover_arena_tests(arena_tests_dir, name_filter=name_filter)
  cases: List[ArenaTestCase] = []
  for name, category, ndjson_path, yaml_path, expected in discovered:
    r_lean = run_lean_asm(wasmtime_bin, cwasm_path, ndjson_path, timeout=timeout)
    r_nanoda = run_nanoda(nanoda_bin, ndjson_path, timeout=timeout)
    r_nl = run_nano_lean(nl_fast_bin, ndjson_path, timeout=timeout)

    lean_match, lean_status = evaluate_match(expected, r_lean)
    nanoda_match, _ = evaluate_match(expected, r_nanoda)
    nl_match, _ = evaluate_match(expected, r_nl)

    cases.append(
        ArenaTestCase(
            name=name,
            category=category,
            ndjson_path=str(ndjson_path),
            yaml_path=str(yaml_path),
            expected=expected,
            lean_asm=r_lean,
            nanoda=r_nanoda,
            nano_lean=r_nl,
            lean_asm_match=bool(lean_match),
            lean_asm_status=lean_status,
            nanoda_match=nanoda_match,
            nano_lean_match=nl_match,
        )
    )

  summaries = {
      "lean_asm": summarize_engine("lean-asm", cases, lambda c: c.lean_asm),
      "nanoda": summarize_engine("nanoda", cases, lambda c: c.nanoda),
      "nano_lean": summarize_engine("nano-lean", cases, lambda c: c.nano_lean),
  }

  return {
      "arena_tests_dir": str(arena_tests_dir),
      "total_tests": len(cases),
      "engines": {
          "lean_asm": {"wasmtime": str(wasmtime_bin), "cwasm": str(cwasm_path), "available": summaries["lean_asm"].available},
          "nanoda": {"bin": str(nanoda_bin), "available": summaries["nanoda"].available},
          "nano_lean": {"bin": str(nl_fast_bin), "available": summaries["nano_lean"].available},
      },
      "summary": {k: asdict(v) for k, v in summaries.items()},
      "results": [asdict(c) for c in cases],
  }


def _fmt_verdict(res: Dict[str, Any], include_detail: bool = False) -> str:
  v = res["verdict"]
  if include_detail and v == "REJECT" and res.get("detail", "").startswith("ERR "):
    return f"REJECT ({res['detail']})"
  return v


def print_table(report: Dict[str, Any]) -> None:
  results = report["results"]
  name_w = max([len("Test Name")] + [len(r["name"]) for r in results])
  exp_w = max(len("Expected"), 8)
  lean_w = max([len("lean-asm")] + [len(_fmt_verdict(r["lean_asm"], True)) for r in results])
  nanoda_w = max([len("nanoda")] + [len(_fmt_verdict(r["nanoda"])) for r in results])
  nl_w = max([len("nano-lean")] + [len(_fmt_verdict(r["nano_lean"])) for r in results])
  match_w = max([len("Match?")] + [len(r["lean_asm_status"]) for r in results])

  header = (
      f"{'Test Name':<{name_w}} | {'Expected':<{exp_w}} | "
      f"{'lean-asm':<{lean_w}} | {'nanoda':<{nanoda_w}} | "
      f"{'nano-lean':<{nl_w}} | {'Match?':<{match_w}}"
  )
  sep = (
      f"{'-' * name_w}-+-{'-' * exp_w}-+-"
      f"{'-' * lean_w}-+-{'-' * nanoda_w}-+-"
      f"{'-' * nl_w}-+-{'-' * match_w}"
  )
  print(header)
  print(sep)
  for r in results:
    print(
        f"{r['name']:<{name_w}} | {r['expected']:<{exp_w}} | "
        f"{_fmt_verdict(r['lean_asm'], True):<{lean_w}} | "
        f"{_fmt_verdict(r['nanoda']):<{nanoda_w}} | "
        f"{_fmt_verdict(r['nano_lean']):<{nl_w}} | "
        f"{r['lean_asm_status']:<{match_w}}"
    )

  print()
  print("=== Summary ===")
  for key in ("lean_asm", "nanoda", "nano_lean"):
    s = report["summary"][key]
    if not s["available"]:
      print(f"  {s['engine']:<10}: N/A (binary not built/present)")
      continue
    print(f"  {s['engine']:<10}: {s['passed']}/{s['total']} PASS")
    if s["false_accepts"]:
      print(f"    [SOUNDNESS!]    False accepts ({len(s['false_accepts'])}): {', '.join(s['false_accepts'])}")
    else:
      print("    [SOUNDNESS!]    False accepts (0): none")
    if s["false_rejects"]:
      print(f"    [COMPLETENESS!] False rejects ({len(s['false_rejects'])}): {', '.join(s['false_rejects'])}")
    else:
      print("    [COMPLETENESS!] False rejects (0): none")
    if s["traps_or_crashes"]:
      print(f"    [TRAP/CRASH!]   Unexpected traps/crashes ({len(s['traps_or_crashes'])}): {', '.join(s['traps_or_crashes'])}")
    if s["timeouts"]:
      print(f"    [TIMEOUT!]      Timeouts ({len(s['timeouts'])}): {', '.join(s['timeouts'])}")


def parse_args(argv: Optional[List[str]] = None) -> argparse.Namespace:
  p = argparse.ArgumentParser(
      description="Run official lean-kernel-arena soundness & conformance suite."
  )
  p.add_argument("--arena-dir", type=Path, default=DEFAULT_ARENA_TESTS_DIR)
  p.add_argument("--wasmtime", type=Path, default=DEFAULT_WASMTIME)
  p.add_argument("--cwasm", type=Path, default=DEFAULT_CWASM)
  p.add_argument("--nanoda", type=Path, default=DEFAULT_NANODA_BIN)
  p.add_argument("--nl-fast", type=Path, default=DEFAULT_NL_FAST)
  p.add_argument("--timeout", type=float, default=30.0)
  p.add_argument("--filter", type=str, default=None, help="Substring filter on test name")
  p.add_argument("--json", action="store_true", help="Output structured JSON")
  return p.parse_args(argv)


def main(argv: Optional[List[str]] = None) -> int:
  args = parse_args(argv)
  report = run_suite(
      arena_tests_dir=args.arena_dir,
      wasmtime_bin=args.wasmtime,
      cwasm_path=args.cwasm,
      nanoda_bin=args.nanoda,
      nl_fast_bin=args.nl_fast,
      timeout=args.timeout,
      name_filter=args.filter,
  )
  if args.json:
    print(json.dumps(report, indent=2))
  else:
    print_table(report)
  return 0


if __name__ == "__main__":
  sys.exit(main())
