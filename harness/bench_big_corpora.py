#!/usr/bin/env python3
"""Single-command Wave 12 5-engine, big-corpora & code-stats scorecard runner.

Wraps `harness/bench_pure_wasm.py` with Wave 12 defaults so a single command
produces the complete 5-engine scorecard across small, compute-hard, and all
massive corpora (Init 332 MiB, Std.Data.HashMap 361 MiB,
Mathlib.Algebra.Group.Defs 489 MiB, Mathlib.CategoryTheory.Category.Basic 640 MiB,
Mathlib.Topology.MetricSpace.Basic 1006 MiB,
Mathlib.Analysis.Calculus.Deriv.Basic 1428 MiB,
Mathlib.MeasureTheory.Integral.Bochner.Basic 1869 MiB), together with exact LOC and
binary-size tracking.

Examples:
  # Code-size / LOC / binary-size report only (fast, no benchmark runs):
  python3 harness/bench_big_corpora.py --code-stats

  # Full 5-engine Wave 12 scorecard (all corpora + code-stats, Markdown output):
  python3 harness/bench_big_corpora.py --summary-md

  # Big & stress corpora only (all 5 engines + code-stats):
  python3 harness/bench_big_corpora.py --big-only --iters 1 --summary-md

  # Reference baselines only (nl-fast 1t/4t + nanoda_bin 1t on big & stress corpora):
  python3 harness/bench_big_corpora.py --baselines-only --iters 1 --summary-md
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import sys
from typing import Any, Dict, List, Optional, Tuple

import bench_pure_wasm

ROOT = Path(__file__).resolve().parent.parent


def _count_loc(path: Path) -> int:
  """Count lines of code (matching `wc -l` for newline-terminated files)."""
  data = path.read_bytes()
  if not data:
    return 0
  return len(data.splitlines())


def _fmt_binary_size(size_bytes: Optional[int]) -> str:
  if size_bytes is None:
    return "N/A"
  if size_bytes >= 1024 * 1024:
    return f"{size_bytes / (1024.0 * 1024.0):.2f} MiB"
  return f"{size_bytes / 1024.0:.1f} KiB"


def collect_code_stats(root: Path = ROOT) -> Dict[str, Any]:
  """Collect exact LOC for wat/*.wat, native/wasi_shim.c, x86_64/*.s and binary sizes."""
  wat_files = sorted((root / "wat").glob("*.wat"))
  wat_entries = [
      {"path": str(p.relative_to(root)), "loc": _count_loc(p)}
      for p in wat_files
      if p.is_file()
  ]
  wat_total = sum(e["loc"] for e in wat_entries)

  shim_path = root / "native" / "wasi_shim.c"
  shim_loc = _count_loc(shim_path) if shim_path.is_file() else None

  x86_files = sorted((root / "x86_64").glob("*.s"))
  x86_entries = [
      {"path": str(p.relative_to(root)), "loc": _count_loc(p)}
      for p in x86_files
      if p.is_file()
  ]
  x86_total = sum(e["loc"] for e in x86_entries)

  grand_total_loc = wat_total + (shim_loc or 0) + x86_total

  binary_specs: List[Tuple[str, str, Path]] = [
      ("wasm", ".wasm", bench_pure_wasm.DEFAULT_WASM),
      ("cwasm", ".cwasm", bench_pure_wasm.DEFAULT_CWASM),
      ("wasm2c", "lean-asm-wasm2c", bench_pure_wasm.DEFAULT_WASM2C_BIN),
      ("x86", "lean-asm-x86", bench_pure_wasm.DEFAULT_X86_BIN),
      ("nanoda_bin", "nanoda_bin", bench_pure_wasm.DEFAULT_NANODA_BIN),
      ("nl_fast", "nl-fast", bench_pure_wasm.DEFAULT_NANO_LEAN_BIN),
  ]

  binaries: List[Dict[str, Any]] = []
  by_key: Dict[str, Optional[int]] = {}
  for key, label, path in binary_specs:
    size = path.stat().st_size if path.is_file() else None
    by_key[key] = size
    rel = str(path.relative_to(root)) if path.is_relative_to(root) else str(path)
    binaries.append({
        "key": key,
        "label": label,
        "path": rel,
        "bytes": size,
        "kib": round(size / 1024.0, 2) if size is not None else None,
        "mib": round(size / (1024.0 * 1024.0), 3) if size is not None else None,
    })

  nanoda_bytes = by_key.get("nanoda_bin")
  nl_bytes = by_key.get("nl_fast")
  for b in binaries:
    sz = b["bytes"]
    b["ratio_vs_nanoda"] = round(nanoda_bytes / sz, 2) if (nanoda_bytes and sz) else None
    b["ratio_vs_nl_fast"] = round(nl_bytes / sz, 2) if (nl_bytes and sz) else None

  return {
      "loc": {
          "wat": {"files": wat_entries, "total": wat_total},
          "native_wasi_shim": {
              "path": "native/wasi_shim.c",
              "loc": shim_loc,
          },
          "x86_64": {"files": x86_entries, "total": x86_total},
          "grand_total": grand_total_loc,
      },
      "binaries": binaries,
  }


def format_code_stats_md(stats: Dict[str, Any]) -> str:
  """Render exact LOC and binary-size stats as GitHub-flavored Markdown."""
  lines: List[str] = []
  loc = stats["loc"]
  wat_info = loc["wat"]
  shim_info = loc["native_wasi_shim"]
  x86_info = loc["x86_64"]

  lines.append("### Code-Size, LOC & Binary-Size Scorecard")
  lines.append("")
  lines.append("#### Source LOC Breakdown")
  lines.append("")
  lines.append("| Component | Files | Exact LOC |")
  lines.append("|:---|---:|---:|")
  lines.append(f"| `wat/*.wat` | {len(wat_info['files'])} | {wat_info['total']:,} |")
  shim_loc_str = f"{shim_info['loc']:,}" if shim_info["loc"] is not None else "N/A"
  lines.append(f"| `native/wasi_shim.c` | {1 if shim_info['loc'] is not None else 0} | {shim_loc_str} |")
  lines.append(f"| `x86_64/*.s` | {len(x86_info['files'])} | {x86_info['total']:,} |")
  total_files = len(wat_info["files"]) + (1 if shim_info["loc"] is not None else 0) + len(x86_info["files"])
  lines.append(f"| **Total** | **{total_files}** | **{loc['grand_total']:,}** |")
  lines.append("")
  lines.append("<details><summary>Per-file LOC details</summary>")
  lines.append("")
  lines.append("| File | LOC |")
  lines.append("|:---|---:|")
  for entry in wat_info["files"]:
    lines.append(f"| `{entry['path']}` | {entry['loc']:,} |")
  if shim_info["loc"] is not None:
    lines.append(f"| `{shim_info['path']}` | {shim_info['loc']:,} |")
  for entry in x86_info["files"]:
    lines.append(f"| `{entry['path']}` | {entry['loc']:,} |")
  lines.append("")
  lines.append("</details>")
  lines.append("")
  lines.append("#### Binary Sizes")
  lines.append("")
  lines.append("| Binary | Path | Size | Exact Bytes | vs `nanoda_bin` | vs `nl-fast` |")
  lines.append("|:---|:---|---:|---:|---:|---:|")
  for b in stats["binaries"]:
    sz = b["bytes"]
    bytes_str = f"{sz:,}" if sz is not None else "N/A"
    r_nan = f"{b['ratio_vs_nanoda']:.1f}x" if b["ratio_vs_nanoda"] is not None else "N/A"
    r_nl = f"{b['ratio_vs_nl_fast']:.1f}x" if b["ratio_vs_nl_fast"] is not None else "N/A"
    lines.append(
        f"| `{b['label']}` | `{b['path']}` | {_fmt_binary_size(sz)} | {bytes_str} | {r_nan} | {r_nl} |"
    )
  return "\n".join(lines)


def format_code_stats_text(stats: Dict[str, Any]) -> str:
  """Render exact LOC and binary-size stats as a clean plain-text table."""
  lines: List[str] = []
  loc = stats["loc"]
  wat_info = loc["wat"]
  shim_info = loc["native_wasi_shim"]
  x86_info = loc["x86_64"]

  lines.append("=" * 84)
  lines.append("lean-asm Code-Size, LOC & Binary-Size Stats")
  lines.append("=" * 84)
  lines.append("Source LOC:")
  for entry in wat_info["files"]:
    lines.append(f"  {entry['path']:<36} {entry['loc']:>8,} LOC")
  lines.append(f"  {'SUBTOTAL wat/*.wat':<36} {wat_info['total']:>8,} LOC")
  if shim_info["loc"] is not None:
    lines.append(f"  {shim_info['path']:<36} {shim_info['loc']:>8,} LOC")
  else:
    lines.append(f"  {shim_info['path']:<36}      N/A")
  for entry in x86_info["files"]:
    lines.append(f"  {entry['path']:<36} {entry['loc']:>8,} LOC")
  lines.append(f"  {'SUBTOTAL x86_64/*.s':<36} {x86_info['total']:>8,} LOC")
  lines.append("-" * 84)
  lines.append(f"  {'GRAND TOTAL':<36} {loc['grand_total']:>8,} LOC")
  lines.append("")
  lines.append("Binary Sizes:")
  lines.append(
      f"  {'Binary':<18} {'Size':>10} {'Bytes':>12} {'nanoda/bin':>11} {'nl-fast/bin':>12}  Path"
  )
  lines.append("  " + "-" * 80)
  for b in stats["binaries"]:
    sz = b["bytes"]
    bytes_str = f"{sz:,}" if sz is not None else "N/A"
    r_nan = f"{b['ratio_vs_nanoda']:.1f}x" if b["ratio_vs_nanoda"] is not None else "N/A"
    r_nl = f"{b['ratio_vs_nl_fast']:.1f}x" if b["ratio_vs_nl_fast"] is not None else "N/A"
    lines.append(
        f"  {b['label']:<18} {_fmt_binary_size(sz):>10} {bytes_str:>12} {r_nan:>11} {r_nl:>12}  {b['path']}"
    )
  lines.append("=" * 84)
  return "\n".join(lines)


def main(argv: Optional[List[str]] = None) -> int:
  parser = argparse.ArgumentParser(
      description="Wave 12 single-command 5-engine, big-corpora & code-stats scorecard runner."
  )
  parser.add_argument(
      "--big-only",
      action="store_true",
      help="Benchmark only ComputeBenchHard + the massive corpora (Init, Std.Data.HashMap, Mathlib).",
  )
  parser.add_argument(
      "--baselines-only",
      action="store_true",
      help="Run only reference Rust baselines (nl-fast -j 1, nl-fast -j 4, nanoda_bin) on big & stress corpora.",
  )
  parser.add_argument(
      "--code-stats",
      action="store_true",
      help=(
          "Print exact LOC (wat/*.wat, native/wasi_shim.c, x86_64/*.s) and binary sizes "
          "(.wasm, .cwasm, lean-asm-wasm2c, lean-asm-x86, nanoda_bin, nl-fast). "
          "When passed without --big-only/--baselines-only, exits immediately without running benchmarks."
      ),
  )
  parser.add_argument(
      "--iters",
      type=int,
      default=3,
      help="Timed iterations per engine (default: 3).",
  )
  parser.add_argument(
      "--timeout",
      type=float,
      default=300.0,
      help="Per-run timeout in seconds (default: 300.0).",
  )
  parser.add_argument(
      "--summary-md",
      action="store_true",
      help="Emit GitHub-flavored Markdown scorecard table (including Code-Size / LOC / Binary-Size section).",
  )
  parser.add_argument(
      "--json",
      action="store_true",
      help="Emit machine-readable JSON report.",
  )
  parser.add_argument(
      "--skip-x86",
      action="store_true",
      help="Skip lean-asm-x86 runs.",
  )
  parser.add_argument(
      "--skip-aot",
      action="store_true",
      help="Skip lean-asm Wasm AOT runs.",
  )
  parser.add_argument(
      "--skip-wasm2c",
      action="store_true",
      help="Skip lean-asm-wasm2c runs.",
  )
  args, extra = parser.parse_known_args(argv)

  code_stats_only = (
      args.code_stats
      and not args.big_only
      and not args.baselines_only
      and not extra
  )
  if code_stats_only:
    stats = collect_code_stats(ROOT)
    if args.json:
      print(json.dumps({"code_stats": stats}, indent=2))
    elif args.summary_md:
      print(format_code_stats_md(stats))
    else:
      print(format_code_stats_text(stats))
    return 0

  forwarded: List[str] = [
      "--skip-jit",
      "--iters",
      str(args.iters),
      "--timeout",
      str(args.timeout),
      "--nano-mt",
      "4",
  ]

  if args.baselines_only:
    forwarded.extend(["--big-only", "--skip-aot", "--skip-wasm2c", "--skip-x86"])
  else:
    forwarded.append("--big-only" if args.big_only else "--full")
    if not args.skip_wasm2c:
      forwarded.extend(["--w2c-mt", "4"])
    if args.skip_aot:
      forwarded.append("--skip-aot")
    if args.skip_wasm2c:
      forwarded.append("--skip-wasm2c")
    if args.skip_x86:
      forwarded.append("--skip-x86")

  if args.summary_md:
    forwarded.append("--summary-md")
  if args.json:
    forwarded.append("--json")
  forwarded.extend(extra)

  rc = bench_pure_wasm.main(forwarded)

  if not args.json and (args.summary_md or args.code_stats):
    stats = collect_code_stats(ROOT)
    print()
    if args.summary_md:
      print(format_code_stats_md(stats))
    else:
      print(format_code_stats_text(stats))

  return rc


if __name__ == "__main__":
  sys.exit(main())
