#!/usr/bin/env python3
"""Single-command Wave 11 5-engine & big-corpora scorecard runner.

Wraps `harness/bench_pure_wasm.py` with Wave 11 defaults so a single command
produces the complete 5-engine scorecard across small, compute-hard, and all
4 massive corpora (Init 332 MiB, Std.Data.HashMap 361 MiB,
Mathlib.Algebra.Group.Defs 489 MiB, Mathlib.CategoryTheory.Category.Basic 640 MiB).

Examples:
  # Full 5-engine Wave 11 scorecard (all 10 corpora, Markdown output):
  python3 harness/bench_big_corpora.py --summary-md

  # Big & stress corpora only (5 corpora, all 5 engines):
  python3 harness/bench_big_corpora.py --big-only --iters 1 --summary-md

  # Reference baselines only (nl-fast 1t/4t + nanoda_bin 1t on big & stress corpora):
  python3 harness/bench_big_corpora.py --baselines-only --iters 1 --summary-md
"""

from __future__ import annotations

import argparse
import sys
from typing import List, Optional

import bench_pure_wasm


def main(argv: Optional[List[str]] = None) -> int:
  parser = argparse.ArgumentParser(
      description="Wave 11 single-command 5-engine & big-corpora scorecard runner."
  )
  parser.add_argument(
      "--big-only",
      action="store_true",
      help="Benchmark only ComputeBenchHard + the 4 massive corpora (Init, Std.Data.HashMap, Mathlib Group, Mathlib CategoryTheory).",
  )
  parser.add_argument(
      "--baselines-only",
      action="store_true",
      help="Run only reference Rust baselines (nl-fast -j 1, nl-fast -j 4, nanoda_bin) on big & stress corpora.",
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
      help="Emit GitHub-flavored Markdown scorecard table.",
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

  return bench_pure_wasm.main(forwarded)


if __name__ == "__main__":
  sys.exit(main())
