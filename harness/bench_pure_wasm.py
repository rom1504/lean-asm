#!/usr/bin/env python3
"""Standalone CLI 5-way head-to-head benchmark: lean-asm (WASI AOT, wasm2c, x86_64) vs. Rust nanoda_bin vs. Rust nano-lean.

Zero-Python-at-runtime benchmark comparing standalone CLI invocations on identical
Lean 4 NDJSON export files:
  1. lean-asm Pure Wasm AOT:
       corpora/wasmtime run --allow-precompiled build/lean_kernel_wasi.cwasm < <file.ndjson>
  2. lean-asm-wasm2c (native x86_64 C, 1t default, optional -j 4 via --w2c-mt):
       build/lean-asm-wasm2c [-j <threads>] < <file.ndjson>
  3. lean-asm-x86 (hand-written Linux x86_64 assembly ELF, zero libc):
       x86_64/build/lean-asm-x86 < <file.ndjson>
  4. nanoda_bin (Rust LTO, 1 thread):
       corpora/nanoda_lib/target/release/nanoda_bin <cfg.json>
  5. nano-lean (Rust, hash-consing + de Bruijn, 1 thread default, optional -j 4):
       corpora/nano-lean/target/release/nl-fast -q -j <threads> <file.ndjson>

Measures exact verdict (ACCEPT/REJECT), 5-way differential agreement (MATCH/DIVERGE),
median wall-clock ms across --iters runs, peak RSS in MiB via os.wait4 ru_maxrss,
binary sizes (.wasm KiB, .cwasm KiB, wasm2c KiB, x86 KiB vs nanoda_bin MiB & nl-fast MiB),
and true end-to-end speed ratios.
"""

from __future__ import annotations

import argparse
from dataclasses import asdict, dataclass, field
import json
import os
from pathlib import Path
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
import threading
import time
from typing import Any, Dict, List, Optional, Tuple

ROOT = Path(__file__).resolve().parent.parent
BUILD_DIR = ROOT / "build"
WAT_DIR = ROOT / "wat"
CORPORA_DIR = ROOT / "corpora"

DEFAULT_WASMTIME = CORPORA_DIR / "wasmtime"
DEFAULT_NANODA_BIN = CORPORA_DIR / "nanoda_lib" / "target" / "release" / "nanoda_bin"
DEFAULT_NANO_LEAN_BIN = CORPORA_DIR / "nano-lean" / "target" / "release" / "nl-fast"
DEFAULT_WASM = BUILD_DIR / "lean_kernel_wasi.wasm"
DEFAULT_CWASM = BUILD_DIR / "lean_kernel_wasi.cwasm"
DEFAULT_WASM2C_BIN = BUILD_DIR / "lean-asm-wasm2c"
DEFAULT_X86_BIN = ROOT / "x86_64" / "build" / "lean-asm-x86"

DEFAULT_BENCHMARKS: List[Tuple[str, Path]] = [
    ("Empty", CORPORA_DIR / "nanoda_lib" / "test_resources" / "Empty" / "export"),
    ("ProjFromProp", CORPORA_DIR / "nanoda_lib" / "test_resources" / "ProjFromProp" / "export"),
    ("ComputeBench", CORPORA_DIR / "ComputeBench.ndjson"),
    ("ComputeBenchHard", CORPORA_DIR / "ComputeBenchHard.ndjson"),
    ("Init.Prelude", CORPORA_DIR / "Init.Prelude.ndjson"),
    ("Init.Core", CORPORA_DIR / "Init.Core.ndjson"),
]

BIG_CORPORA_BENCHMARKS: List[Tuple[str, Path]] = [
    ("ComputeBenchHard", CORPORA_DIR / "ComputeBenchHard.ndjson"),
    ("Init", CORPORA_DIR / "Init.ndjson"),
    ("Std.Data.HashMap", CORPORA_DIR / "Std.Data.HashMap.ndjson"),
    ("Mathlib.Algebra.Group.Defs", CORPORA_DIR / "Mathlib.Algebra.Group.Defs.ndjson"),
    ("Mathlib.CategoryTheory.Category.Basic", CORPORA_DIR / "Mathlib.CategoryTheory.Category.Basic.ndjson"),
    ("Mathlib.Topology.MetricSpace.Basic", CORPORA_DIR / "Mathlib.Topology.MetricSpace.Basic.ndjson"),
    ("Mathlib.Analysis.Calculus.Deriv.Basic", CORPORA_DIR / "Mathlib.Analysis.Calculus.Deriv.Basic.ndjson"),
    ("Mathlib.MeasureTheory.Integral.Bochner.Basic", CORPORA_DIR / "Mathlib.MeasureTheory.Integral.Bochner.Basic.ndjson"),
]

INIT_BENCHMARK: Tuple[str, Path] = ("Init", CORPORA_DIR / "Init.ndjson")

_CHECKED_RE = re.compile(r"Checked\s+(\d+)\s+declarations")
_NANO_LEAN_DECLS_RE = re.compile(r"\b(?:ok|FAIL)\s+(\d+)\s+declarations\b")
_WASI_OK_RE = re.compile(r"\bOK\s+(\d+)(?:\s*\(\s*([0-9]+(?:\.[0-9]+)?)\s*ms\s*\))?")
_WASI_ERR_RE = re.compile(r"\bERR\s+(\d+)(?:\s*\(\s*([0-9]+(?:\.[0-9]+)?)\s*ms\s*\))?")


@dataclass
class EngineRun:
  available: bool
  verdict: str  # "ACCEPT", "REJECT", or "N/A"
  ok: Optional[bool]
  returncode: Optional[int]
  median_ms: Optional[float]
  min_ms: Optional[float]
  all_ms: List[float]
  peak_rss_mib: Optional[float]
  self_median_ms: Optional[float] = None
  self_min_ms: Optional[float] = None
  all_self_ms: List[float] = field(default_factory=list)
  checked_decls: Optional[int] = None
  stdout: str = ""
  stderr: str = ""
  note: str = ""


@dataclass
class BenchmarkEntry:
  name: str
  path: str
  input_bytes: int
  diff: str  # "MATCH", "DIVERGE", or "N/A"
  speed_ratio_aot: Optional[float]  # nanoda_median_ms / aot_median_ms
  speed_ratio_jit: Optional[float]  # nanoda_median_ms / jit_median_ms
  lean_asm_aot: EngineRun
  lean_asm_jit: EngineRun
  nanoda: EngineRun
  nano_lean: EngineRun
  speed_ratio_aot_self: Optional[float] = None  # nanoda_median_ms / aot_self_median_ms
  speed_ratio_nano_lean_aot: Optional[float] = None  # nano_lean_median_ms / aot_median_ms
  speed_ratio_nano_lean_aot_self: Optional[float] = None  # nano_lean_median_ms / aot_self_median_ms
  speed_ratio_nano_lean_jit: Optional[float] = None  # nano_lean_median_ms / jit_median_ms
  nano_lean_mt: Optional[EngineRun] = None
  speed_ratio_nano_lean_mt_aot: Optional[float] = None  # nano_lean_mt_median_ms / aot_median_ms
  lean_asm_wasm2c: Optional[EngineRun] = None
  lean_asm_wasm2c_mt: Optional[EngineRun] = None
  lean_asm_x86: Optional[EngineRun] = None
  speed_ratio_aot_w2c: Optional[float] = None  # aot_median_ms / w2c_median_ms
  speed_ratio_nanoda_w2c: Optional[float] = None  # nanoda_median_ms / w2c_median_ms
  speed_ratio_nano_lean_w2c: Optional[float] = None  # nano_lean_median_ms / w2c_median_ms
  speed_ratio_aot_x86: Optional[float] = None  # aot_median_ms / x86_median_ms
  speed_ratio_nanoda_x86: Optional[float] = None  # nanoda_median_ms / x86_median_ms
  speed_ratio_nano_lean_x86: Optional[float] = None  # nano_lean_median_ms / x86_median_ms


def _find_executable(explicit: Optional[Path], default: Path, fallback_names: Tuple[str, ...]) -> Optional[Path]:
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


def _get_wasmtime_version(wasmtime_bin: Optional[Path]) -> Optional[str]:
  if wasmtime_bin is None or not wasmtime_bin.is_file():
    return None
  try:
    proc = subprocess.run(
        [str(wasmtime_bin), "--version"],
        capture_output=True,
        text=True,
        timeout=10.0,
        check=False,
    )
    if proc.returncode == 0:
      return proc.stdout.strip()
  except OSError:
    pass
  return None


def _run_subprocess_with_rusage(
    cmd: List[str],
    *,
    stdin_path: Optional[Path] = None,
    timeout: float = 120.0,
) -> Tuple[int, float, float, str, str]:
  """Run a command with optional file-backed stdin and return (rc, wall_ms, peak_rss_mib, stdout, stderr).

  Uses direct file descriptors (no shell wrapper, no Python pipe I/O) and os.wait4
  to measure exact per-process ru_maxrss of the child process.
  """
  f_in = open(stdin_path, "rb") if stdin_path is not None else subprocess.DEVNULL
  try:
    with tempfile.TemporaryFile() as f_out, tempfile.TemporaryFile() as f_err:
      timed_out = False
      t0 = time.perf_counter()
      proc = subprocess.Popen(cmd, stdin=f_in, stdout=f_out, stderr=f_err)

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
        if hasattr(os, "wait4"):
          _, status, rusage = os.wait4(proc.pid, 0)
          dt_ms = (time.perf_counter() - t0) * 1000.0
          rc = os.waitstatus_to_exitcode(status)
          proc.returncode = rc
          # Linux ru_maxrss is in KiB; macOS ru_maxrss is in bytes.
          rss_mib = (
              rusage.ru_maxrss / (1024.0 * 1024.0)
              if sys.platform == "darwin"
              else rusage.ru_maxrss / 1024.0
          )
        else:
          rc = proc.wait(timeout=timeout)
          dt_ms = (time.perf_counter() - t0) * 1000.0
          rss_mib = 0.0
      finally:
        timer.cancel()

      if timed_out:
        raise subprocess.TimeoutExpired(cmd, timeout)

      f_out.seek(0)
      f_err.seek(0)
      stdout = f_out.read().decode("utf-8", errors="replace")
      stderr = f_err.read().decode("utf-8", errors="replace")
      return rc, dt_ms, rss_mib, stdout, stderr
  finally:
    if stdin_path is not None and hasattr(f_in, "close"):
      f_in.close()


def _unavailable_run(note: str) -> EngineRun:
  return EngineRun(
      available=False,
      verdict="N/A",
      ok=None,
      returncode=None,
      median_ms=None,
      min_ms=None,
      all_ms=[],
      peak_rss_mib=None,
      note=note,
  )


def _parse_wasi_output(stdout: str, stderr: str) -> Tuple[Optional[int], Optional[float]]:
  """Parse WASI output (`OK <decls> (<ms> ms)` or `OK <decls>`, plus optional timing on ERR)."""
  checked_decls: Optional[int] = None
  self_ms: Optional[float] = None

  m_ok = _WASI_OK_RE.search(stdout)
  if m_ok:
    checked_decls = int(m_ok.group(1))
    if m_ok.group(2) is not None:
      self_ms = float(m_ok.group(2))
    return checked_decls, self_ms

  m_err = _WASI_ERR_RE.search(stderr) or _WASI_ERR_RE.search(stdout)
  if m_err and m_err.group(2) is not None:
    self_ms = float(m_err.group(2))
  return checked_decls, self_ms


def run_wasmtime_cli(
    wasmtime_bin: Path,
    artifact_path: Path,
    ndjson_path: Path,
    *,
    aot: bool,
    iters: int,
    warmup: int,
    timeout: float,
) -> EngineRun:
  """Benchmark lean-asm Pure Wasm (AOT or JIT) via standalone wasmtime CLI."""
  cmd = [str(wasmtime_bin), "run"]
  if aot:
    cmd.append("--allow-precompiled")
  cmd.append(str(artifact_path))

  try:
    for _ in range(max(0, warmup)):
      _run_subprocess_with_rusage(cmd, stdin_path=ndjson_path, timeout=timeout)

    all_ms: List[float] = []
    all_self_ms: List[float] = []
    peak_rss = 0.0
    rc = 0
    stdout = ""
    stderr = ""
    checked_decls: Optional[int] = None
    for _ in range(max(1, iters)):
      rc, dt_ms, rss_mib, stdout, stderr = _run_subprocess_with_rusage(
          cmd, stdin_path=ndjson_path, timeout=timeout
      )
      all_ms.append(dt_ms)
      if rss_mib > peak_rss:
        peak_rss = rss_mib
      decls, self_ms = _parse_wasi_output(stdout, stderr)
      if decls is not None:
        checked_decls = decls
      if self_ms is not None:
        all_self_ms.append(self_ms)

    ok = rc == 0
    return EngineRun(
        available=True,
        verdict="ACCEPT" if ok else "REJECT",
        ok=ok,
        returncode=rc,
        median_ms=statistics.median(all_ms),
        min_ms=min(all_ms),
        all_ms=all_ms,
        peak_rss_mib=peak_rss,
        self_median_ms=statistics.median(all_self_ms) if all_self_ms else None,
        self_min_ms=min(all_self_ms) if all_self_ms else None,
        all_self_ms=all_self_ms,
        checked_decls=checked_decls,
        stdout=stdout.strip(),
        stderr=stderr.strip(),
    )
  except subprocess.TimeoutExpired:
    return EngineRun(
        available=True,
        verdict="REJECT",
        ok=False,
        returncode=-1,
        median_ms=timeout * 1000.0,
        min_ms=timeout * 1000.0,
        all_ms=[],
        peak_rss_mib=None,
        note=f"timeout after {timeout:.1f}s",
    )


def run_wasm2c_cli(
    wasm2c_bin: Path,
    ndjson_path: Path,
    *,
    threads: Optional[int] = None,
    iters: int,
    warmup: int,
    timeout: float,
) -> EngineRun:
  """Benchmark lean-asm native x86_64 ELF (wasm2c + gcc -O3 -march=native) via stdin."""
  cmd = [str(wasm2c_bin)]
  if threads is not None:
    cmd.extend(["-j", str(max(1, threads))])
  try:
    for _ in range(max(0, warmup)):
      _run_subprocess_with_rusage(cmd, stdin_path=ndjson_path, timeout=timeout)

    all_ms: List[float] = []
    all_self_ms: List[float] = []
    peak_rss = 0.0
    rc = 0
    stdout = ""
    stderr = ""
    checked_decls: Optional[int] = None
    for _ in range(max(1, iters)):
      rc, dt_ms, rss_mib, stdout, stderr = _run_subprocess_with_rusage(
          cmd, stdin_path=ndjson_path, timeout=timeout
      )
      all_ms.append(dt_ms)
      if rss_mib > peak_rss:
        peak_rss = rss_mib
      decls, self_ms = _parse_wasi_output(stdout, stderr)
      if decls is not None:
        checked_decls = decls
      if self_ms is not None:
        all_self_ms.append(self_ms)

    ok = rc == 0
    return EngineRun(
        available=True,
        verdict="ACCEPT" if ok else "REJECT",
        ok=ok,
        returncode=rc,
        median_ms=statistics.median(all_ms),
        min_ms=min(all_ms),
        all_ms=all_ms,
        peak_rss_mib=peak_rss,
        self_median_ms=statistics.median(all_self_ms) if all_self_ms else None,
        self_min_ms=min(all_self_ms) if all_self_ms else None,
        all_self_ms=all_self_ms,
        checked_decls=checked_decls,
        stdout=stdout.strip(),
        stderr=stderr.strip(),
    )
  except subprocess.TimeoutExpired:
    return EngineRun(
        available=True,
        verdict="REJECT",
        ok=False,
        returncode=-1,
        median_ms=timeout * 1000.0,
        min_ms=timeout * 1000.0,
        all_ms=[],
        peak_rss_mib=None,
        note=f"timeout after {timeout:.1f}s",
    )


def run_x86_cli(
    x86_bin: Path,
    ndjson_path: Path,
    *,
    iters: int,
    warmup: int,
    timeout: float,
) -> EngineRun:
  """Benchmark lean-asm-x86 (hand-written Linux x86_64 assembly ELF, zero libc) via stdin."""
  return run_wasm2c_cli(
      x86_bin,
      ndjson_path,
      threads=None,
      iters=iters,
      warmup=warmup,
      timeout=timeout,
  )


def run_nanoda_cli(
    nanoda_bin: Path,
    ndjson_path: Path,
    *,
    iters: int,
    warmup: int,
    timeout: float,
) -> EngineRun:
  """Benchmark Rust nanoda_bin (LTO, 1 thread) via temporary JSON config."""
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

  cmd = [str(nanoda_bin), str(cfg_path)]
  try:
    for _ in range(max(0, warmup)):
      _run_subprocess_with_rusage(cmd, timeout=timeout)

    all_ms: List[float] = []
    peak_rss = 0.0
    rc = 0
    stdout = ""
    stderr = ""
    for _ in range(max(1, iters)):
      rc, dt_ms, rss_mib, stdout, stderr = _run_subprocess_with_rusage(
          cmd, timeout=timeout
      )
      all_ms.append(dt_ms)
      if rss_mib > peak_rss:
        peak_rss = rss_mib

    checked_decls: Optional[int] = None
    m = _CHECKED_RE.search(stdout)
    if m:
      checked_decls = int(m.group(1))

    ok = rc == 0
    return EngineRun(
        available=True,
        verdict="ACCEPT" if ok else "REJECT",
        ok=ok,
        returncode=rc,
        median_ms=statistics.median(all_ms),
        min_ms=min(all_ms),
        all_ms=all_ms,
        peak_rss_mib=peak_rss,
        checked_decls=checked_decls,
        stdout=stdout.strip(),
        stderr=stderr.strip(),
    )
  except subprocess.TimeoutExpired:
    return EngineRun(
        available=True,
        verdict="REJECT",
        ok=False,
        returncode=-1,
        median_ms=timeout * 1000.0,
        min_ms=timeout * 1000.0,
        all_ms=[],
        peak_rss_mib=None,
        note=f"timeout after {timeout:.1f}s",
    )
  finally:
    cfg_path.unlink(missing_ok=True)


def run_nano_lean_cli(
    nano_lean_bin: Path,
    ndjson_path: Path,
    *,
    threads: int = 1,
    iters: int,
    warmup: int,
    timeout: float,
) -> EngineRun:
  """Benchmark Rust nano-lean (nl-fast) via `nl-fast -q -j <threads> <file.ndjson>`."""
  cmd = [
      str(nano_lean_bin),
      "-q",
      "-j",
      str(max(1, threads)),
      str(ndjson_path.resolve()),
  ]
  try:
    for _ in range(max(0, warmup)):
      _run_subprocess_with_rusage(cmd, timeout=timeout)

    all_ms: List[float] = []
    peak_rss = 0.0
    rc = 0
    stdout = ""
    stderr = ""
    for _ in range(max(1, iters)):
      rc, dt_ms, rss_mib, stdout, stderr = _run_subprocess_with_rusage(
          cmd, timeout=timeout
      )
      all_ms.append(dt_ms)
      if rss_mib > peak_rss:
        peak_rss = rss_mib

    checked_decls: Optional[int] = None
    m = _NANO_LEAN_DECLS_RE.search(stderr) or _NANO_LEAN_DECLS_RE.search(stdout)
    if m:
      checked_decls = int(m.group(1))

    ok = rc == 0
    return EngineRun(
        available=True,
        verdict="ACCEPT" if ok else "REJECT",
        ok=ok,
        returncode=rc,
        median_ms=statistics.median(all_ms),
        min_ms=min(all_ms),
        all_ms=all_ms,
        peak_rss_mib=peak_rss,
        checked_decls=checked_decls,
        stdout=stdout.strip(),
        stderr=stderr.strip(),
    )
  except subprocess.TimeoutExpired:
    return EngineRun(
        available=True,
        verdict="REJECT",
        ok=False,
        returncode=-1,
        median_ms=timeout * 1000.0,
        min_ms=timeout * 1000.0,
        all_ms=[],
        peak_rss_mib=None,
        note=f"timeout after {timeout:.1f}s",
    )


def ensure_wasi_artifacts(
    wasm_path: Path,
    cwasm_path: Path,
    wasmtime_bin: Optional[Path],
    *,
    rebuild: bool = False,
    quiet: bool = False,
) -> Tuple[bool, bool, str]:
  """Ensure build/lean_kernel_wasi.wasm and .cwasm exist.

  Automatically invokes `harness/build.py --wasi --compile-aot` when
  `wat/05_ndjson.wat` and `wat/06_wasi.wat` exist and artifacts are missing
  (or --rebuild is set). Returns (has_wasm, has_cwasm, status_message).
  """
  wat_ndjson = WAT_DIR / "05_ndjson.wat"
  wat_wasi = WAT_DIR / "06_wasi.wat"
  can_autobuild = wat_ndjson.is_file() and wat_wasi.is_file()

  need_build = rebuild or not wasm_path.is_file() or not cwasm_path.is_file()

  if need_build and can_autobuild:
    build_script = ROOT / "harness" / "build.py"
    if not quiet:
      print(
          f"[build] Running {build_script.relative_to(ROOT)} --wasi --compile-aot ...",
          file=sys.stderr,
      )
    proc = subprocess.run(
        [sys.executable, str(build_script), "--wasi", "--compile-aot"],
        cwd=str(ROOT),
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
      err_detail = (proc.stderr or proc.stdout).strip()
      return (
          wasm_path.is_file(),
          cwasm_path.is_file(),
          f"auto-build failed (rc={proc.returncode}): {err_detail}",
      )

  # Fallback: if .wasm exists now (or pre-existed) but .cwasm is still missing,
  # compile it directly with standalone wasmtime.
  if wasm_path.is_file() and not cwasm_path.is_file() and wasmtime_bin is not None:
    if not quiet:
      print(
          f"[build] Compiling AOT {cwasm_path.name} with {wasmtime_bin.name} ...",
          file=sys.stderr,
      )
    proc = subprocess.run(
        [str(wasmtime_bin), "compile", str(wasm_path), "-o", str(cwasm_path)],
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
      err_detail = (proc.stderr or proc.stdout).strip()
      return (
          True,
          False,
          f"wasmtime compile failed (rc={proc.returncode}): {err_detail}",
      )

  has_wasm = wasm_path.is_file()
  has_cwasm = cwasm_path.is_file()

  if not has_wasm:
    missing_wat = [
        p.name for p in (wat_ndjson, wat_wasi) if not p.is_file()
    ]
    if missing_wat:
      msg = (
          f"{wasm_path.relative_to(ROOT) if wasm_path.is_relative_to(ROOT) else wasm_path} "
          f"is not built yet (missing wat/{', wat/'.join(missing_wat)}). "
          f"Once ready, run: python3 harness/build.py --wasi --compile-aot"
      )
    else:
      msg = (
          f"{wasm_path} not found. Run: python3 harness/build.py --wasi --compile-aot"
      )
    return has_wasm, has_cwasm, msg

  if not has_cwasm:
    return has_wasm, has_cwasm, f"{cwasm_path} not found (AOT skipped)."

  return has_wasm, has_cwasm, "ok"


def _compute_diff(*runs: Optional[EngineRun]) -> str:
  verdicts: List[bool] = []
  for run in runs:
    if run is not None and run.available and run.ok is not None:
      verdicts.append(run.ok)
  if len(verdicts) < 2:
    return "N/A"
  return "MATCH" if all(v == verdicts[0] for v in verdicts) else "DIVERGE"


def _fmt_size_bytes(n: int) -> str:
  if n >= 1024 * 1024:
    return f"{n / (1024.0 * 1024.0):.1f} MiB"
  if n >= 1024:
    return f"{n / 1024.0:.1f} KiB"
  return f"{n} B"


def _fmt_ms(val: Optional[float]) -> str:
  if val is None:
    return "N/A"
  if val >= 1000.0:
    return f"{val:.1f}"
  return f"{val:.2f}"


def _fmt_rss(val: Optional[float]) -> str:
  if val is None:
    return "N/A"
  return f"{val:.1f}"


def _fmt_ratio(val: Optional[float]) -> str:
  if val is None:
    return "N/A"
  return f"{val:.2f}x"


def _discover_full_ladder_corpora(corpora_dir: Path) -> List[Tuple[str, Path]]:
  """Discover ComputeBench, ComputeBenchHard, Init.ndjson, Std*.ndjson, and Mathlib*.ndjson in corpora/ in ladder order.

  Exact --full ladder order (after DEFAULT_BENCHMARKS: Empty, ProjFromProp, ComputeBench, ComputeBenchHard, Init.Prelude, Init.Core):
    1. ComputeBench.ndjson & ComputeBenchHard.ndjson (if not already added)
    2. Init.ndjson
    3. Std*.ndjson         (sorted by file size, then name)
    4. Mathlib*.ndjson     (sorted by file size, then name; includes Mathlib.Algebra.Group.Defs & Mathlib.CategoryTheory.Category.Basic)
  """
  result: List[Tuple[str, Path]] = []
  seen: set[Path] = set()

  def _add_tier(paths: List[Path]) -> None:
    tier: List[Path] = []
    for p in paths:
      if not p.is_file():
        continue
      rp = p.resolve()
      if rp in seen:
        continue
      if p.stat().st_size == 0:
        print(f"[WARN] skipping empty corpus: {p}", file=sys.stderr)
        continue
      seen.add(rp)
      tier.append(p)
    tier.sort(key=lambda p: (p.stat().st_size, p.name))
    for p in tier:
      label = p.name[:-7] if p.name.endswith(".ndjson") else p.name
      result.append((label, p))

  _add_tier([corpora_dir / "ComputeBench.ndjson", corpora_dir / "ComputeBenchHard.ndjson"])
  _add_tier([corpora_dir / "Init.ndjson"])
  _add_tier(list(corpora_dir.glob("Std*.ndjson")))
  _add_tier(list(corpora_dir.glob("Mathlib*.ndjson")))
  return result


def _fmt_decls(entry: BenchmarkEntry) -> str:
  for run in (
      entry.lean_asm_aot,
      entry.lean_asm_wasm2c,
      entry.lean_asm_x86,
      entry.lean_asm_jit,
      entry.nanoda,
      entry.nano_lean,
      entry.nano_lean_mt,
  ):
    if run is not None and run.checked_decls is not None:
      return f"{run.checked_decls:,}"
  return "N/A"


def _print_table(
    entries: List[BenchmarkEntry],
    *,
    wasm_bytes: Optional[int],
    cwasm_bytes: Optional[int],
    wasm2c_bytes: Optional[int],
    x86_bytes: Optional[int],
    nanoda_bytes: Optional[int],
    nano_lean_bytes: Optional[int],
    wasmtime_version: Optional[str],
    iters: int,
    nano_threads: int,
    nano_mt_threads: Optional[int],
    w2c_mt_threads: Optional[int],
    show_aot: bool = True,
    show_jit: bool = False,
    show_wasm2c: bool = True,
    show_x86: bool = True,
    status_msg: str = "ok",
) -> None:
  name_w = max([18, *(len(e.name) for e in entries)])
  nl_col = f"nl {nano_threads}t ms"
  header_parts = [
      f"{'Benchmark':<{name_w}}",
      f"{'Input':>9}",
      f"{'Decls':>7}",
  ]
  if show_aot:
    header_parts.extend([
        f"{'AOT cli':>9}",
        f"{'AOT wasm':>9}",
        f"{'AOT RSS':>8}",
    ])
  if show_wasm2c:
    header_parts.extend([f"{'w2c ms':>9}", f"{'w2c RSS':>8}"])
    if w2c_mt_threads is not None:
      header_parts.append(f"{f'w2c {w2c_mt_threads}t ms':>10}")
  if show_x86:
    header_parts.extend([f"{'x86 ms':>9}", f"{'x86 RSS':>8}"])
  if show_jit:
    header_parts.extend([f"{'JIT cli':>9}", f"{'JIT wasm':>9}"])
  header_parts.extend([
      f"{'nan 1t ms':>10}",
      f"{'nan RSS':>8}",
      f"{nl_col:>9}",
      f"{'nl RSS':>7}",
  ])
  if nano_mt_threads is not None:
    header_parts.append(f"{f'nl {nano_mt_threads}t ms':>9}")
  if show_aot:
    header_parts.extend([
        f"{'nan/AOT':>8}",
        f"{'nl/AOT':>8}",
    ])
  if show_wasm2c:
    if show_aot:
      header_parts.append(f"{'AOT/w2c':>8}")
    header_parts.append(f"{'nl/w2c':>8}")
  if show_x86:
    if show_aot:
      header_parts.append(f"{'AOT/x86':>8}")
    header_parts.append(f"{'nl/x86':>8}")
  header_parts.append(f"{'Verdict':>14}")
  header = " ".join(header_parts)
  width = max(120, len(header))

  n_engines = 2 + (1 if show_aot else 0) + (1 if show_wasm2c else 0) + (1 if show_x86 else 0)
  way_label = f"{n_engines}-Way"
  lean_asm_variants: List[str] = []
  if show_aot:
    lean_asm_variants.append("AOT")
  if show_wasm2c:
    lean_asm_variants.append("wasm2c")
  if show_x86:
    lean_asm_variants.append("x86")
  if lean_asm_variants:
    engines_label = f"lean-asm ({', '.join(lean_asm_variants)}) vs. nanoda_bin vs. nano-lean"
  else:
    engines_label = "nanoda_bin vs. nano-lean"
  print("=" * width)
  print(f"lean-asm Standalone CLI {way_label} Benchmark: {engines_label} (Zero-Python-at-Runtime)")
  print("=" * width)
  print(
      f"Runtime  : {wasmtime_version or 'wasmtime (not found)'} | "
      f"iters={iters} (median wall-clock ms, WASI self-timed ms, peak RSS via os.wait4)"
  )

  size_parts: List[str] = []
  if wasm_bytes is not None:
    size_parts.append(f".wasm = {wasm_bytes / 1024.0:.1f} KiB ({wasm_bytes:,} B)")
  else:
    size_parts.append(".wasm = N/A (not built)")
  if cwasm_bytes is not None:
    size_parts.append(f".cwasm = {cwasm_bytes / 1024.0:.1f} KiB ({cwasm_bytes:,} B)")
  else:
    size_parts.append(".cwasm = N/A (not built)")
  if show_wasm2c:
    if wasm2c_bytes is not None:
      size_parts.append(f"wasm2c = {wasm2c_bytes / 1024.0:.1f} KiB ({wasm2c_bytes:,} B)")
    else:
      size_parts.append("wasm2c = N/A (not built)")
  if show_x86:
    if x86_bytes is not None:
      size_parts.append(f"x86 = {x86_bytes / 1024.0:.1f} KiB ({x86_bytes:,} B)")
    else:
      size_parts.append("x86 = N/A (not built)")
  if nanoda_bytes is not None:
    size_parts.append(f"nanoda_bin = {nanoda_bytes / (1024.0 * 1024.0):.2f} MiB ({nanoda_bytes:,} B)")
  else:
    size_parts.append("nanoda_bin = N/A")
  if nano_lean_bytes is not None:
    size_parts.append(f"nl-fast = {nano_lean_bytes / (1024.0 * 1024.0):.2f} MiB ({nano_lean_bytes:,} B)")
  else:
    size_parts.append("nl-fast = N/A")
  print("Binaries : " + " | ".join(size_parts))

  ratio_parts: List[str] = []
  if nanoda_bytes is not None and wasm_bytes:
    ratio_parts.append(f"nanoda_bin / .wasm = {nanoda_bytes / wasm_bytes:.1f}x")
    if cwasm_bytes:
      ratio_parts.append(f"nanoda_bin / .cwasm = {nanoda_bytes / cwasm_bytes:.1f}x")
    if show_wasm2c and wasm2c_bytes:
      ratio_parts.append(f"nanoda_bin / wasm2c = {nanoda_bytes / wasm2c_bytes:.1f}x")
    if show_x86 and x86_bytes:
      ratio_parts.append(f"nanoda_bin / x86 = {nanoda_bytes / x86_bytes:.1f}x")
  if nano_lean_bytes is not None and wasm_bytes:
    ratio_parts.append(f"nl-fast / .wasm = {nano_lean_bytes / wasm_bytes:.1f}x")
    if cwasm_bytes:
      ratio_parts.append(f"nl-fast / .cwasm = {nano_lean_bytes / cwasm_bytes:.1f}x")
    if show_wasm2c and wasm2c_bytes:
      ratio_parts.append(f"nl-fast / wasm2c = {nano_lean_bytes / wasm2c_bytes:.1f}x")
    if show_x86 and x86_bytes:
      ratio_parts.append(f"nl-fast / x86 = {nano_lean_bytes / x86_bytes:.1f}x")
  if ratio_parts:
    print("SizeRatio: " + " | ".join(ratio_parts))

  if status_msg and status_msg != "ok":
    print(f"[NOTICE] {status_msg}")

  print("-" * width)
  print(header)
  print("-" * width)

  for e in entries:
    verdict_parts: List[str] = []
    if e.lean_asm_aot.available:
      verdict_parts.append(e.lean_asm_aot.verdict)
    elif e.lean_asm_wasm2c is not None and e.lean_asm_wasm2c.available:
      verdict_parts.append(e.lean_asm_wasm2c.verdict)
    elif e.lean_asm_x86 is not None and e.lean_asm_x86.available:
      verdict_parts.append(e.lean_asm_x86.verdict)
    elif e.lean_asm_jit.available:
      verdict_parts.append(e.lean_asm_jit.verdict)
    elif e.nanoda.available:
      verdict_parts.append(e.nanoda.verdict)
    elif e.nano_lean.available:
      verdict_parts.append(e.nano_lean.verdict)
    else:
      verdict_parts.append("N/A")

    if e.diff != "N/A":
      verdict_str = f"{verdict_parts[0]}/{e.diff}"
    else:
      verdict_str = verdict_parts[0]

    row_parts = [
        f"{e.name:<{name_w}}",
        f"{_fmt_size_bytes(e.input_bytes):>9}",
        f"{_fmt_decls(e):>7}",
    ]
    if show_aot:
      row_parts.extend([
          f"{_fmt_ms(e.lean_asm_aot.median_ms):>9}",
          f"{_fmt_ms(e.lean_asm_aot.self_median_ms):>9}",
          f"{_fmt_rss(e.lean_asm_aot.peak_rss_mib):>8}",
      ])
    if show_wasm2c:
      w2c_ms = e.lean_asm_wasm2c.median_ms if e.lean_asm_wasm2c is not None else None
      w2c_rss = e.lean_asm_wasm2c.peak_rss_mib if e.lean_asm_wasm2c is not None else None
      row_parts.extend([f"{_fmt_ms(w2c_ms):>9}", f"{_fmt_rss(w2c_rss):>8}"])
      if w2c_mt_threads is not None:
        w2c_mt_ms = e.lean_asm_wasm2c_mt.median_ms if e.lean_asm_wasm2c_mt is not None else None
        row_parts.append(f"{_fmt_ms(w2c_mt_ms):>10}")
    if show_x86:
      x86_ms = e.lean_asm_x86.median_ms if e.lean_asm_x86 is not None else None
      x86_rss = e.lean_asm_x86.peak_rss_mib if e.lean_asm_x86 is not None else None
      row_parts.extend([f"{_fmt_ms(x86_ms):>9}", f"{_fmt_rss(x86_rss):>8}"])
    if show_jit:
      row_parts.extend([
          f"{_fmt_ms(e.lean_asm_jit.median_ms):>9}",
          f"{_fmt_ms(e.lean_asm_jit.self_median_ms):>9}",
      ])
    row_parts.extend([
        f"{_fmt_ms(e.nanoda.median_ms):>10}",
        f"{_fmt_rss(e.nanoda.peak_rss_mib):>8}",
        f"{_fmt_ms(e.nano_lean.median_ms):>9}",
        f"{_fmt_rss(e.nano_lean.peak_rss_mib):>7}",
    ])
    if nano_mt_threads is not None:
      mt_ms = e.nano_lean_mt.median_ms if e.nano_lean_mt is not None else None
      row_parts.append(f"{_fmt_ms(mt_ms):>9}")
    if show_aot:
      row_parts.extend([
          f"{_fmt_ratio(e.speed_ratio_aot):>8}",
          f"{_fmt_ratio(e.speed_ratio_nano_lean_aot):>8}",
      ])
    if show_wasm2c:
      if show_aot:
        row_parts.append(f"{_fmt_ratio(e.speed_ratio_aot_w2c):>8}")
      row_parts.append(f"{_fmt_ratio(e.speed_ratio_nano_lean_w2c):>8}")
    if show_x86:
      if show_aot:
        row_parts.append(f"{_fmt_ratio(e.speed_ratio_aot_x86):>8}")
      row_parts.append(f"{_fmt_ratio(e.speed_ratio_nano_lean_x86):>8}")
    row_parts.append(f"{verdict_str:>14}")
    print(" ".join(row_parts))

    if e.diff == "DIVERGE":
      div_parts = [
          f"AOT={e.lean_asm_aot.verdict}(rc={e.lean_asm_aot.returncode})",
          f"JIT={e.lean_asm_jit.verdict}(rc={e.lean_asm_jit.returncode})",
          f"nanoda={e.nanoda.verdict}(rc={e.nanoda.returncode})",
          f"nl-{nano_threads}t={e.nano_lean.verdict}(rc={e.nano_lean.returncode})",
      ]
      if e.lean_asm_wasm2c is not None and show_wasm2c:
        div_parts.insert(
            1,
            f"w2c={e.lean_asm_wasm2c.verdict}(rc={e.lean_asm_wasm2c.returncode})",
        )
      if e.lean_asm_wasm2c_mt is not None and show_wasm2c and w2c_mt_threads is not None:
        div_parts.insert(
            2,
            f"w2c-{w2c_mt_threads}t={e.lean_asm_wasm2c_mt.verdict}(rc={e.lean_asm_wasm2c_mt.returncode})",
        )
      if e.lean_asm_x86 is not None and show_x86:
        div_parts.insert(
            1,
            f"x86={e.lean_asm_x86.verdict}(rc={e.lean_asm_x86.returncode})",
        )
      if e.nano_lean_mt is not None and nano_mt_threads is not None:
        div_parts.append(
            f"nl-{nano_mt_threads}t={e.nano_lean_mt.verdict}(rc={e.nano_lean_mt.returncode})"
        )
      print("  [DIVERGE] " + " ".join(div_parts))
      if e.lean_asm_aot.stderr:
        print(f"    AOT stderr   : {e.lean_asm_aot.stderr.splitlines()[0][:120]}")
      if e.lean_asm_wasm2c is not None and e.lean_asm_wasm2c.stderr:
        print(f"    w2c stderr   : {e.lean_asm_wasm2c.stderr.splitlines()[0][:120]}")
      if e.lean_asm_x86 is not None and e.lean_asm_x86.stderr:
        print(f"    x86 stderr   : {e.lean_asm_x86.stderr.splitlines()[0][:120]}")
      if e.nanoda.stderr:
        print(f"    nanoda stderr: {e.nanoda.stderr.splitlines()[0][:120]}")
      if e.nano_lean.stderr:
        print(f"    nl stderr    : {e.nano_lean.stderr.splitlines()[0][:120]}")

  print("-" * width)
  print(
      "Notes: AOT/JIT/w2c/x86 = total CLI wall-clock ms; AOT/JIT wasm = WASI clock_time_get self-timed ms; "
      "RSS in MiB (os.wait4 ru_maxrss)."
  )
  ratio_note = (
      f"       nan/AOT = nanoda_1t_ms / AOT_cli_ms; nl/AOT = nl_{nano_threads}t_ms / AOT_cli_ms"
  )
  if show_wasm2c:
    ratio_note += f"; AOT/w2c = AOT_cli_ms / w2c_ms; nl/w2c = nl_{nano_threads}t_ms / w2c_ms"
  if show_x86:
    ratio_note += f"; AOT/x86 = AOT_cli_ms / x86_ms; nl/x86 = nl_{nano_threads}t_ms / x86_ms"
  ratio_note += " (>1.00x means lean-asm is faster)."
  print(ratio_note)

  matched = sum(1 for e in entries if e.diff == "MATCH")
  diverged = sum(1 for e in entries if e.diff == "DIVERGE")
  compared = matched + diverged
  if compared > 0:
    print(f"{way_label} differential summary: {matched}/{compared} MATCH, {diverged} DIVERGE.")
  print("=" * width)


def _print_markdown_summary(
    entries: List[BenchmarkEntry],
    *,
    wasm_bytes: Optional[int],
    cwasm_bytes: Optional[int],
    wasm2c_bytes: Optional[int],
    x86_bytes: Optional[int],
    nanoda_bytes: Optional[int],
    nano_lean_bytes: Optional[int],
    wasmtime_version: Optional[str],
    iters: int,
    nano_threads: int,
    nano_mt_threads: Optional[int],
    w2c_mt_threads: Optional[int],
    show_aot: bool = True,
    show_jit: bool = False,
    show_wasm2c: bool = True,
    show_x86: bool = True,
    status_msg: str = "ok",
) -> None:
  """Emit a clean GitHub-flavored Markdown summary table ready for the Wave Scorecard."""
  n_engines = 2 + (1 if show_aot else 0) + (1 if show_wasm2c else 0) + (1 if show_x86 else 0)
  way_label = f"{n_engines}-Way"
  print(f"### `lean-asm` {way_label} Benchmark Summary")
  print()
  print(
      f"- **Runtime:** `{wasmtime_version or 'wasmtime (not found)'}` | "
      f"**Iterations:** `{iters}` (median wall-clock ms, WASI self-timed ms, peak RSS via `os.wait4`)"
  )

  size_parts: List[str] = []
  if wasm_bytes is not None:
    size_parts.append(f"`.wasm` = `{wasm_bytes / 1024.0:.1f} KiB` (`{wasm_bytes:,} B`)")
  else:
    size_parts.append("`.wasm` = N/A")
  if cwasm_bytes is not None:
    size_parts.append(f"`.cwasm` = `{cwasm_bytes / 1024.0:.1f} KiB` (`{cwasm_bytes:,} B`)")
  else:
    size_parts.append("`.cwasm` = N/A")
  if show_wasm2c:
    if wasm2c_bytes is not None:
      size_parts.append(f"`lean-asm-wasm2c` = `{wasm2c_bytes / 1024.0:.1f} KiB` (`{wasm2c_bytes:,} B`)")
    else:
      size_parts.append("`lean-asm-wasm2c` = N/A")
  if show_x86:
    if x86_bytes is not None:
      size_parts.append(f"`lean-asm-x86` = `{x86_bytes / 1024.0:.1f} KiB` (`{x86_bytes:,} B`)")
    else:
      size_parts.append("`lean-asm-x86` = N/A")
  if nanoda_bytes is not None:
    size_parts.append(f"`nanoda_bin` = `{nanoda_bytes / (1024.0 * 1024.0):.2f} MiB` (`{nanoda_bytes:,} B`)")
  else:
    size_parts.append("`nanoda_bin` = N/A")
  if nano_lean_bytes is not None:
    size_parts.append(f"`nl-fast` = `{nano_lean_bytes / (1024.0 * 1024.0):.2f} MiB` (`{nano_lean_bytes:,} B`)")
  else:
    size_parts.append("`nl-fast` = N/A")
  print("- **Binaries:** " + " | ".join(size_parts))

  ratio_parts: List[str] = []
  if nanoda_bytes is not None and wasm_bytes:
    ratio_parts.append(f"`nanoda_bin / .wasm` = `{nanoda_bytes / wasm_bytes:.1f}x`")
    if cwasm_bytes:
      ratio_parts.append(f"`nanoda_bin / .cwasm` = `{nanoda_bytes / cwasm_bytes:.1f}x`")
    if show_wasm2c and wasm2c_bytes:
      ratio_parts.append(f"`nanoda_bin / wasm2c` = `{nanoda_bytes / wasm2c_bytes:.1f}x`")
    if show_x86 and x86_bytes:
      ratio_parts.append(f"`nanoda_bin / x86` = `{nanoda_bytes / x86_bytes:.1f}x`")
  if nano_lean_bytes is not None and wasm_bytes:
    ratio_parts.append(f"`nl-fast / .wasm` = `{nano_lean_bytes / wasm_bytes:.1f}x`")
    if cwasm_bytes:
      ratio_parts.append(f"`nl-fast / .cwasm` = `{nano_lean_bytes / cwasm_bytes:.1f}x`")
    if show_wasm2c and wasm2c_bytes:
      ratio_parts.append(f"`nl-fast / wasm2c` = `{nano_lean_bytes / wasm2c_bytes:.1f}x`")
    if show_x86 and x86_bytes:
      ratio_parts.append(f"`nl-fast / x86` = `{nano_lean_bytes / x86_bytes:.1f}x`")
  if ratio_parts:
    print("- **Size Ratios:** " + " | ".join(ratio_parts))

  if status_msg and status_msg != "ok":
    print(f"- **Notice:** {status_msg}")
  print()

  headers = [
      "Benchmark",
      "Input",
      "Decls",
  ]
  aligns = [":---", "---:", "---:"]
  if show_aot:
    headers.extend(["AOT CLI (ms)", "WASI self (ms)", "AOT RSS (MiB)"])
    aligns.extend(["---:", "---:", "---:"])

  if show_wasm2c:
    headers.extend(["w2c (ms)", "w2c RSS (MiB)"])
    aligns.extend(["---:", "---:"])
    if w2c_mt_threads is not None:
      headers.append(f"w2c {w2c_mt_threads}t (ms)")
      aligns.append("---:")

  if show_x86:
    headers.extend(["x86 (ms)", "x86 RSS (MiB)"])
    aligns.extend(["---:", "---:"])

  if show_jit:
    headers.extend(["JIT CLI (ms)", "JIT self (ms)"])
    aligns.extend(["---:", "---:"])

  headers.extend([
      "nanoda 1t (ms)",
      "nanoda RSS (MiB)",
      f"nl {nano_threads}t (ms)",
      "nl RSS (MiB)",
  ])
  aligns.extend(["---:", "---:", "---:", "---:"])

  if nano_mt_threads is not None:
    headers.append(f"nl {nano_mt_threads}t (ms)")
    aligns.append("---:")

  if show_aot:
    headers.extend(["nan/AOT", "nl/AOT"])
    aligns.extend(["---:", "---:"])
  if show_wasm2c:
    if show_aot:
      headers.append("AOT/w2c")
      aligns.append("---:")
    headers.append("nl/w2c")
    aligns.append("---:")
  if show_x86:
    if show_aot:
      headers.append("AOT/x86")
      aligns.append("---:")
    headers.append("nl/x86")
    aligns.append("---:")
  headers.append("Verdict")
  aligns.append(":---")

  print("| " + " | ".join(headers) + " |")
  print("| " + " | ".join(aligns) + " |")

  divergences: List[str] = []
  for e in entries:
    if e.lean_asm_aot.available:
      base_verdict = e.lean_asm_aot.verdict
    elif e.lean_asm_wasm2c is not None and e.lean_asm_wasm2c.available:
      base_verdict = e.lean_asm_wasm2c.verdict
    elif e.lean_asm_x86 is not None and e.lean_asm_x86.available:
      base_verdict = e.lean_asm_x86.verdict
    elif e.lean_asm_jit.available:
      base_verdict = e.lean_asm_jit.verdict
    elif e.nanoda.available:
      base_verdict = e.nanoda.verdict
    elif e.nano_lean.available:
      base_verdict = e.nano_lean.verdict
    else:
      base_verdict = "N/A"
    verdict_str = f"{base_verdict}/{e.diff}" if e.diff != "N/A" else base_verdict

    row = [
        f"`{e.name}`",
        _fmt_size_bytes(e.input_bytes),
        _fmt_decls(e),
    ]
    if show_aot:
      row.extend([
          _fmt_ms(e.lean_asm_aot.median_ms),
          _fmt_ms(e.lean_asm_aot.self_median_ms),
          _fmt_rss(e.lean_asm_aot.peak_rss_mib),
      ])
    if show_wasm2c:
      w2c_ms = e.lean_asm_wasm2c.median_ms if e.lean_asm_wasm2c is not None else None
      w2c_rss = e.lean_asm_wasm2c.peak_rss_mib if e.lean_asm_wasm2c is not None else None
      row.extend([_fmt_ms(w2c_ms), _fmt_rss(w2c_rss)])
      if w2c_mt_threads is not None:
        w2c_mt_ms = e.lean_asm_wasm2c_mt.median_ms if e.lean_asm_wasm2c_mt is not None else None
        row.append(_fmt_ms(w2c_mt_ms))
    if show_x86:
      x86_ms = e.lean_asm_x86.median_ms if e.lean_asm_x86 is not None else None
      x86_rss = e.lean_asm_x86.peak_rss_mib if e.lean_asm_x86 is not None else None
      row.extend([_fmt_ms(x86_ms), _fmt_rss(x86_rss)])
    if show_jit:
      row.extend([
          _fmt_ms(e.lean_asm_jit.median_ms),
          _fmt_ms(e.lean_asm_jit.self_median_ms),
      ])
    row.extend([
        _fmt_ms(e.nanoda.median_ms),
        _fmt_rss(e.nanoda.peak_rss_mib),
        _fmt_ms(e.nano_lean.median_ms),
        _fmt_rss(e.nano_lean.peak_rss_mib),
    ])
    if nano_mt_threads is not None:
      mt_ms = e.nano_lean_mt.median_ms if e.nano_lean_mt is not None else None
      row.append(_fmt_ms(mt_ms))
    if show_aot:
      row.extend([
          _fmt_ratio(e.speed_ratio_aot),
          _fmt_ratio(e.speed_ratio_nano_lean_aot),
      ])
    if show_wasm2c:
      if show_aot:
        row.append(_fmt_ratio(e.speed_ratio_aot_w2c))
      row.append(_fmt_ratio(e.speed_ratio_nano_lean_w2c))
    if show_x86:
      if show_aot:
        row.append(_fmt_ratio(e.speed_ratio_aot_x86))
      row.append(_fmt_ratio(e.speed_ratio_nano_lean_x86))
    row.append(verdict_str)
    print("| " + " | ".join(row) + " |")

    if e.diff == "DIVERGE":
      div_parts = [
          f"AOT={e.lean_asm_aot.verdict}(rc={e.lean_asm_aot.returncode})",
          f"nanoda={e.nanoda.verdict}(rc={e.nanoda.returncode})",
          f"nl-{nano_threads}t={e.nano_lean.verdict}(rc={e.nano_lean.returncode})",
      ]
      if e.lean_asm_wasm2c is not None and show_wasm2c:
        div_parts.insert(
            1,
            f"w2c={e.lean_asm_wasm2c.verdict}(rc={e.lean_asm_wasm2c.returncode})",
        )
      if e.lean_asm_wasm2c_mt is not None and show_wasm2c and w2c_mt_threads is not None:
        div_parts.insert(
            2,
            f"w2c-{w2c_mt_threads}t={e.lean_asm_wasm2c_mt.verdict}(rc={e.lean_asm_wasm2c_mt.returncode})",
        )
      if e.lean_asm_x86 is not None and show_x86:
        div_parts.insert(
            1,
            f"x86={e.lean_asm_x86.verdict}(rc={e.lean_asm_x86.returncode})",
        )
      if e.nano_lean_mt is not None and nano_mt_threads is not None:
        div_parts.append(
            f"nl-{nano_mt_threads}t={e.nano_lean_mt.verdict}(rc={e.nano_lean_mt.returncode})"
        )
      divergences.append(f"- **`{e.name}` DIVERGE:** " + ", ".join(div_parts))

  print()
  matched = sum(1 for e in entries if e.diff == "MATCH")
  diverged = sum(1 for e in entries if e.diff == "DIVERGE")
  compared = matched + diverged
  if compared > 0:
    print(f"**{way_label} differential:** `{matched}/{compared} MATCH, {diverged} DIVERGE`")
  extra_notes = ""
  if show_wasm2c:
    extra_notes += f"; `w2c` = native `lean-asm-wasm2c` CLI wall-clock ms; `AOT/w2c` = `AOT_CLI / w2c`; `nl/w2c` = `nl_{nano_threads}t / w2c`"
  if show_x86:
    extra_notes += f"; `x86` = hand-written `lean-asm-x86` CLI wall-clock ms; `AOT/x86` = `AOT_CLI / x86`; `nl/x86` = `nl_{nano_threads}t / x86`"
  print(
      f"_Notes: `AOT CLI` = total `wasmtime` CLI wall-clock ms; `WASI self` = in-guest `clock_time_get` ms; "
      f"`nan/AOT` = `nanoda_1t / AOT_CLI`; `nl/AOT` = `nl_{nano_threads}t / AOT_CLI`{extra_notes} "
      f"(>1.00x means `lean-asm` is faster)._"
  )
  if divergences:
    print()
    for line in divergences:
      print(line)


def _ratio(num: Optional[float], den: Optional[float]) -> Optional[float]:
  if num is not None and den is not None and den > 0:
    return num / den
  return None


def main(argv: Optional[List[str]] = None) -> int:
  parser = argparse.ArgumentParser(
      description="Zero-Python-at-runtime 5-way CLI benchmark: lean-asm (AOT, wasm2c, x86) vs. Rust nanoda_bin vs. Rust nano-lean."
  )
  parser.add_argument(
      "files",
      nargs="*",
      help="NDJSON export files to benchmark (defaults to Empty, ProjFromProp, ComputeBench, Init.Prelude, Init.Core).",
  )
  parser.add_argument(
      "--iters",
      type=int,
      default=3,
      help="Timed iterations per engine (default: 3; median wall-clock ms reported).",
  )
  parser.add_argument(
      "--warmup",
      type=int,
      default=0,
      help="Warmup iterations per engine before timing (default: 0).",
  )
  parser.add_argument(
      "--timeout",
      type=float,
      default=180.0,
      help="Per-run timeout in seconds (default: 180.0).",
  )
  parser.add_argument(
      "--include-init",
      action="store_true",
      help="Include corpora/Init.ndjson (332 MiB, ~60k decls) in the default benchmark ladder.",
  )
  parser.add_argument(
      "--full",
      action="store_true",
      help=(
          "Run the full benchmark ladder in order: Empty, ProjFromProp, ComputeBench, ComputeBenchHard, "
          "Init.Prelude, Init.Core, Init.ndjson, Std*.ndjson, Mathlib*.ndjson."
      ),
  )
  parser.add_argument(
      "--big-only",
      action="store_true",
      help=(
          "Run only the Wave 12 stress & massive corpora: ComputeBenchHard, Init, Std.Data.HashMap, "
          "Mathlib.Algebra.Group.Defs, Mathlib.CategoryTheory.Category.Basic, and Mathlib.Topology.MetricSpace.Basic."
      ),
  )
  parser.add_argument(
      "--wasm",
      type=Path,
      default=DEFAULT_WASM,
      help=f"Path to WASI .wasm binary (default: {DEFAULT_WASM}).",
  )
  parser.add_argument(
      "--cwasm",
      type=Path,
      default=DEFAULT_CWASM,
      help=f"Path to precompiled AOT .cwasm binary (default: {DEFAULT_CWASM}).",
  )
  parser.add_argument(
      "--wasm2c",
      type=Path,
      default=None,
      help=f"Path to native wasm2c ELF executable (default: {DEFAULT_WASM2C_BIN}).",
  )
  parser.add_argument(
      "--w2c-mt",
      type=int,
      nargs="?",
      const=4,
      default=None,
      metavar="N",
      help="Optional extra multi-threaded lean-asm-wasm2c column (`-j N`, default 4 threads when flag is passed without a value).",
  )
  parser.add_argument(
      "--x86",
      type=Path,
      default=None,
      help=f"Path to hand-written Linux x86_64 ELF executable (default: {DEFAULT_X86_BIN}).",
  )
  parser.add_argument(
      "--wasmtime",
      type=Path,
      default=None,
      help=f"Path to standalone wasmtime CLI (default: {DEFAULT_WASMTIME}).",
  )
  parser.add_argument(
      "--nanoda-bin",
      type=Path,
      default=None,
      help=f"Path to Rust nanoda_bin executable (default: {DEFAULT_NANODA_BIN}).",
  )
  parser.add_argument(
      "--nano-lean",
      type=Path,
      default=None,
      help=f"Path to Rust nano-lean (nl-fast) executable (default: {DEFAULT_NANO_LEAN_BIN}).",
  )
  parser.add_argument(
      "--nano-threads",
      type=int,
      default=1,
      help="Thread count for primary nano-lean (nl-fast -j N) runs (default: 1 for fair single-thread comparison).",
  )
  parser.add_argument(
      "--nano-mt",
      type=int,
      nargs="?",
      const=4,
      default=None,
      metavar="N",
      help="Optional extra multi-threaded nano-lean column (default 4 threads when flag is passed without a value).",
  )
  parser.add_argument(
      "--rebuild",
      action="store_true",
      help="Force rebuilding WASI .wasm and .cwasm via harness/build.py --wasi --compile-aot.",
  )
  parser.add_argument(
      "--skip-aot",
      action="store_true",
      help="Skip Pure Wasm AOT (.cwasm) runs.",
  )
  parser.add_argument(
      "--skip-jit",
      action="store_true",
      help="Skip Pure Wasm JIT runs (only run AOT, wasm2c, x86, nanoda_bin, and nano-lean).",
  )
  parser.add_argument(
      "--skip-wasm2c",
      action="store_true",
      help="Skip native wasm2c ELF runs.",
  )
  parser.add_argument(
      "--skip-x86",
      action="store_true",
      help="Skip hand-written Linux x86_64 ELF runs.",
  )
  parser.add_argument(
      "--skip-nanoda",
      action="store_true",
      help="Skip Rust nanoda_bin runs.",
  )
  parser.add_argument(
      "--skip-nano-lean",
      action="store_true",
      help="Skip Rust nano-lean (nl-fast) runs.",
  )
  parser.add_argument(
      "--json",
      action="store_true",
      help="Emit machine-readable JSON report to stdout.",
  )
  parser.add_argument(
      "--summary-md",
      action="store_true",
      help="Emit a clean GitHub-flavored Markdown summary table (Wave Scorecard format) to stdout.",
  )
  args = parser.parse_args(argv)

  nano_threads = max(1, args.nano_threads)
  nano_mt_threads: Optional[int] = max(1, args.nano_mt) if args.nano_mt is not None else None
  w2c_mt_threads: Optional[int] = max(1, args.w2c_mt) if args.w2c_mt is not None else None

  wasmtime_bin = _find_executable(args.wasmtime, DEFAULT_WASMTIME, ("wasmtime",))
  wasm2c_bin = (
      None
      if args.skip_wasm2c
      else _find_executable(args.wasm2c, DEFAULT_WASM2C_BIN, ())
  )
  x86_bin = (
      None
      if args.skip_x86
      else _find_executable(args.x86, DEFAULT_X86_BIN, ())
  )
  nanoda_bin = (
      None
      if args.skip_nanoda
      else _find_executable(args.nanoda_bin, DEFAULT_NANODA_BIN, ("nanoda_bin", "nanoda_lib"))
  )
  nano_lean_bin = (
      None
      if args.skip_nano_lean
      else _find_executable(args.nano_lean, DEFAULT_NANO_LEAN_BIN, ("nl-fast",))
  )

  if args.skip_aot and args.skip_jit:
    has_wasm = args.wasm.is_file()
    has_cwasm = args.cwasm.is_file()
    status_msg = "ok"
  else:
    has_wasm, has_cwasm, status_msg = ensure_wasi_artifacts(
        args.wasm,
        args.cwasm,
        wasmtime_bin,
        rebuild=args.rebuild,
        quiet=args.json,
    )

  if wasmtime_bin is None and not (args.skip_aot and args.skip_jit) and (has_wasm or has_cwasm):
    status_msg = f"wasmtime CLI not found (checked {DEFAULT_WASMTIME} and PATH)"

  # Resolve benchmark list
  benchmarks: List[Tuple[str, Path]] = []
  seen_paths: set[Path] = set()

  def _append_bench(label: str, path: Path) -> None:
    rp = path.resolve()
    if rp not in seen_paths:
      seen_paths.add(rp)
      benchmarks.append((label, path))

  if args.files:
    for raw in args.files:
      p = Path(raw)
      if not p.is_file():
        print(f"ERROR: benchmark file not found: {p}", file=sys.stderr)
        return 2
      label = p.name[:-7] if p.name.endswith(".ndjson") else p.name
      _append_bench(label, p)
  elif args.big_only:
    for label, p in BIG_CORPORA_BENCHMARKS:
      if p.is_file():
        _append_bench(label, p)
      else:
        print(f"[WARN] big corpus missing, skipping: {p}", file=sys.stderr)
  else:
    for label, p in DEFAULT_BENCHMARKS:
      if p.is_file():
        _append_bench(label, p)
      else:
        print(f"[WARN] default benchmark missing, skipping: {p}", file=sys.stderr)

    if args.full:
      for label, p in _discover_full_ladder_corpora(CORPORA_DIR):
        _append_bench(label, p)
    elif args.include_init:
      init_label, init_path = INIT_BENCHMARK
      if init_path.is_file():
        _append_bench(init_label, init_path)
      else:
        print(f"[WARN] --include-init requested but missing: {init_path}", file=sys.stderr)

  if not benchmarks:
    print("ERROR: no benchmark files found.", file=sys.stderr)
    return 2

  wasm_bytes = args.wasm.stat().st_size if has_wasm else None
  cwasm_bytes = args.cwasm.stat().st_size if has_cwasm else None
  wasm2c_bytes = wasm2c_bin.stat().st_size if wasm2c_bin is not None else None
  x86_bytes = x86_bin.stat().st_size if x86_bin is not None else None
  nanoda_bytes = nanoda_bin.stat().st_size if nanoda_bin is not None else None
  nano_lean_bytes = nano_lean_bin.stat().st_size if nano_lean_bin is not None else None
  wasmtime_version = _get_wasmtime_version(wasmtime_bin)
  show_wasm2c = not args.skip_wasm2c and wasm2c_bin is not None
  show_x86 = not args.skip_x86 and x86_bin is not None

  entries: List[BenchmarkEntry] = []
  for label, path in benchmarks:
    input_bytes = path.stat().st_size

    if not args.skip_aot and has_cwasm and wasmtime_bin is not None:
      aot_res = run_wasmtime_cli(
          wasmtime_bin,
          args.cwasm,
          path,
          aot=True,
          iters=args.iters,
          warmup=args.warmup,
          timeout=args.timeout,
      )
    else:
      aot_note = "skipped via --skip-aot" if args.skip_aot else (status_msg if status_msg != "ok" else "cwasm unavailable")
      aot_res = _unavailable_run(aot_note)

    if not args.skip_jit and has_wasm and wasmtime_bin is not None:
      jit_res = run_wasmtime_cli(
          wasmtime_bin,
          args.wasm,
          path,
          aot=False,
          iters=args.iters,
          warmup=args.warmup,
          timeout=args.timeout,
      )
    else:
      jit_note = "skipped via --skip-jit" if args.skip_jit else (status_msg if status_msg != "ok" else "wasm unavailable")
      jit_res = _unavailable_run(jit_note)

    if wasm2c_bin is not None:
      wasm2c_res = run_wasm2c_cli(
          wasm2c_bin,
          path,
          threads=1,
          iters=args.iters,
          warmup=args.warmup,
          timeout=args.timeout,
      )
    else:
      wasm2c_res = _unavailable_run(
          "skipped via --skip-wasm2c" if args.skip_wasm2c else "lean-asm-wasm2c not found"
      )

    wasm2c_mt_res: Optional[EngineRun] = None
    if w2c_mt_threads is not None:
      if wasm2c_bin is not None:
        wasm2c_mt_res = run_wasm2c_cli(
            wasm2c_bin,
            path,
            threads=w2c_mt_threads,
            iters=args.iters,
            warmup=args.warmup,
            timeout=args.timeout,
        )
      else:
        wasm2c_mt_res = _unavailable_run(
            "skipped via --skip-wasm2c" if args.skip_wasm2c else "lean-asm-wasm2c not found"
        )

    if x86_bin is not None:
      x86_res = run_x86_cli(
          x86_bin,
          path,
          iters=args.iters,
          warmup=args.warmup,
          timeout=args.timeout,
      )
    else:
      x86_res = _unavailable_run(
          "skipped via --skip-x86" if args.skip_x86 else "lean-asm-x86 not found"
      )

    if nanoda_bin is not None:
      nanoda_res = run_nanoda_cli(
          nanoda_bin,
          path,
          iters=args.iters,
          warmup=args.warmup,
          timeout=args.timeout,
      )
    else:
      nanoda_res = _unavailable_run("skipped via --skip-nanoda" if args.skip_nanoda else "nanoda_bin not found")

    if nano_lean_bin is not None:
      nano_lean_res = run_nano_lean_cli(
          nano_lean_bin,
          path,
          threads=nano_threads,
          iters=args.iters,
          warmup=args.warmup,
          timeout=args.timeout,
      )
    else:
      nano_lean_res = _unavailable_run(
          "skipped via --skip-nano-lean" if args.skip_nano_lean else "nl-fast not found"
      )

    nano_lean_mt_res: Optional[EngineRun] = None
    if nano_mt_threads is not None:
      if nano_lean_bin is not None:
        nano_lean_mt_res = run_nano_lean_cli(
            nano_lean_bin,
            path,
            threads=nano_mt_threads,
            iters=args.iters,
            warmup=args.warmup,
            timeout=args.timeout,
        )
      else:
        nano_lean_mt_res = _unavailable_run(
            "skipped via --skip-nano-lean" if args.skip_nano_lean else "nl-fast not found"
        )

    diff = _compute_diff(
        aot_res,
        jit_res,
        wasm2c_res,
        wasm2c_mt_res,
        x86_res,
        nanoda_res,
        nano_lean_res,
        nano_lean_mt_res,
    )

    speed_ratio_aot = _ratio(
        nanoda_res.median_ms if nanoda_res.available else None,
        aot_res.median_ms if aot_res.available else None,
    )
    speed_ratio_jit = _ratio(
        nanoda_res.median_ms if nanoda_res.available else None,
        jit_res.median_ms if jit_res.available else None,
    )
    speed_ratio_aot_self = _ratio(
        nanoda_res.median_ms if nanoda_res.available else None,
        aot_res.self_median_ms if aot_res.available else None,
    )
    speed_ratio_nano_lean_aot = _ratio(
        nano_lean_res.median_ms if nano_lean_res.available else None,
        aot_res.median_ms if aot_res.available else None,
    )
    speed_ratio_nano_lean_aot_self = _ratio(
        nano_lean_res.median_ms if nano_lean_res.available else None,
        aot_res.self_median_ms if aot_res.available else None,
    )
    speed_ratio_nano_lean_jit = _ratio(
        nano_lean_res.median_ms if nano_lean_res.available else None,
        jit_res.median_ms if jit_res.available else None,
    )
    speed_ratio_nano_lean_mt_aot = _ratio(
        nano_lean_mt_res.median_ms if (nano_lean_mt_res is not None and nano_lean_mt_res.available) else None,
        aot_res.median_ms if aot_res.available else None,
    )
    speed_ratio_aot_w2c = _ratio(
        aot_res.median_ms if aot_res.available else None,
        wasm2c_res.median_ms if wasm2c_res.available else None,
    )
    speed_ratio_nanoda_w2c = _ratio(
        nanoda_res.median_ms if nanoda_res.available else None,
        wasm2c_res.median_ms if wasm2c_res.available else None,
    )
    speed_ratio_nano_lean_w2c = _ratio(
        nano_lean_res.median_ms if nano_lean_res.available else None,
        wasm2c_res.median_ms if wasm2c_res.available else None,
    )
    speed_ratio_aot_x86 = _ratio(
        aot_res.median_ms if aot_res.available else None,
        x86_res.median_ms if x86_res.available else None,
    )
    speed_ratio_nanoda_x86 = _ratio(
        nanoda_res.median_ms if nanoda_res.available else None,
        x86_res.median_ms if x86_res.available else None,
    )
    speed_ratio_nano_lean_x86 = _ratio(
        nano_lean_res.median_ms if nano_lean_res.available else None,
        x86_res.median_ms if x86_res.available else None,
    )

    entries.append(
        BenchmarkEntry(
            name=label,
            path=str(path),
            input_bytes=input_bytes,
            diff=diff,
            speed_ratio_aot=speed_ratio_aot,
            speed_ratio_jit=speed_ratio_jit,
            lean_asm_aot=aot_res,
            lean_asm_jit=jit_res,
            nanoda=nanoda_res,
            nano_lean=nano_lean_res,
            speed_ratio_aot_self=speed_ratio_aot_self,
            speed_ratio_nano_lean_aot=speed_ratio_nano_lean_aot,
            speed_ratio_nano_lean_aot_self=speed_ratio_nano_lean_aot_self,
            speed_ratio_nano_lean_jit=speed_ratio_nano_lean_jit,
            nano_lean_mt=nano_lean_mt_res,
            speed_ratio_nano_lean_mt_aot=speed_ratio_nano_lean_mt_aot,
            lean_asm_wasm2c=wasm2c_res,
            lean_asm_wasm2c_mt=wasm2c_mt_res,
            lean_asm_x86=x86_res,
            speed_ratio_aot_w2c=speed_ratio_aot_w2c,
            speed_ratio_nanoda_w2c=speed_ratio_nanoda_w2c,
            speed_ratio_nano_lean_w2c=speed_ratio_nano_lean_w2c,
            speed_ratio_aot_x86=speed_ratio_aot_x86,
            speed_ratio_nanoda_x86=speed_ratio_nanoda_x86,
            speed_ratio_nano_lean_x86=speed_ratio_nano_lean_x86,
        )
    )

  if args.json:
    payload: Dict[str, Any] = {
        "wasmtime_version": wasmtime_version,
        "iters": args.iters,
        "warmup": args.warmup,
        "nano_threads": nano_threads,
        "nano_mt_threads": nano_mt_threads,
        "w2c_mt_threads": w2c_mt_threads,
        "status": status_msg,
        "binaries": {
            "wasm_path": str(args.wasm),
            "wasm_bytes": wasm_bytes,
            "wasm_kib": round(wasm_bytes / 1024.0, 2) if wasm_bytes is not None else None,
            "cwasm_path": str(args.cwasm),
            "cwasm_bytes": cwasm_bytes,
            "cwasm_kib": round(cwasm_bytes / 1024.0, 2) if cwasm_bytes is not None else None,
            "wasm2c_path": str(wasm2c_bin) if wasm2c_bin is not None else None,
            "wasm2c_bytes": wasm2c_bytes,
            "wasm2c_kib": round(wasm2c_bytes / 1024.0, 2) if wasm2c_bytes is not None else None,
            "x86_path": str(x86_bin) if x86_bin is not None else None,
            "x86_bytes": x86_bytes,
            "x86_kib": round(x86_bytes / 1024.0, 2) if x86_bytes is not None else None,
            "nanoda_path": str(nanoda_bin) if nanoda_bin is not None else None,
            "nanoda_bytes": nanoda_bytes,
            "nanoda_mib": round(nanoda_bytes / (1024.0 * 1024.0), 3) if nanoda_bytes is not None else None,
            "nano_lean_path": str(nano_lean_bin) if nano_lean_bin is not None else None,
            "nano_lean_bytes": nano_lean_bytes,
            "nano_lean_mib": round(nano_lean_bytes / (1024.0 * 1024.0), 3) if nano_lean_bytes is not None else None,
            "size_ratio_wasm": round(nanoda_bytes / wasm_bytes, 2) if (nanoda_bytes and wasm_bytes) else None,
            "size_ratio_cwasm": round(nanoda_bytes / cwasm_bytes, 2) if (nanoda_bytes and cwasm_bytes) else None,
            "size_ratio_wasm2c": round(nanoda_bytes / wasm2c_bytes, 2) if (nanoda_bytes and wasm2c_bytes) else None,
            "size_ratio_x86": round(nanoda_bytes / x86_bytes, 2) if (nanoda_bytes and x86_bytes) else None,
            "size_ratio_nano_lean_wasm": round(nano_lean_bytes / wasm_bytes, 2) if (nano_lean_bytes and wasm_bytes) else None,
            "size_ratio_nano_lean_cwasm": round(nano_lean_bytes / cwasm_bytes, 2) if (nano_lean_bytes and cwasm_bytes) else None,
            "size_ratio_nano_lean_wasm2c": round(nano_lean_bytes / wasm2c_bytes, 2) if (nano_lean_bytes and wasm2c_bytes) else None,
            "size_ratio_nano_lean_x86": round(nano_lean_bytes / x86_bytes, 2) if (nano_lean_bytes and x86_bytes) else None,
        },
        "benchmarks": [asdict(e) for e in entries],
    }
    print(json.dumps(payload, indent=2))
  elif args.summary_md:
    _print_markdown_summary(
        entries,
        wasm_bytes=wasm_bytes,
        cwasm_bytes=cwasm_bytes,
        wasm2c_bytes=wasm2c_bytes,
        x86_bytes=x86_bytes,
        nanoda_bytes=nanoda_bytes,
        nano_lean_bytes=nano_lean_bytes,
        wasmtime_version=wasmtime_version,
        iters=args.iters,
        nano_threads=nano_threads,
        nano_mt_threads=nano_mt_threads,
        w2c_mt_threads=w2c_mt_threads,
        show_aot=not args.skip_aot,
        show_jit=not args.skip_jit,
        show_wasm2c=show_wasm2c,
        show_x86=show_x86,
        status_msg=status_msg,
    )
  else:
    _print_table(
        entries,
        wasm_bytes=wasm_bytes,
        cwasm_bytes=cwasm_bytes,
        wasm2c_bytes=wasm2c_bytes,
        x86_bytes=x86_bytes,
        nanoda_bytes=nanoda_bytes,
        nano_lean_bytes=nano_lean_bytes,
        wasmtime_version=wasmtime_version,
        iters=args.iters,
        nano_threads=nano_threads,
        nano_mt_threads=nano_mt_threads,
        w2c_mt_threads=w2c_mt_threads,
        show_aot=not args.skip_aot,
        show_jit=not args.skip_jit,
        show_wasm2c=show_wasm2c,
        show_x86=show_x86,
        status_msg=status_msg,
    )

  any_diverge = any(e.diff == "DIVERGE" for e in entries)
  return 1 if any_diverge else 0


if __name__ == "__main__":
  sys.exit(main())
