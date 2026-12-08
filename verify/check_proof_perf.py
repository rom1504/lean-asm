#!/usr/bin/env python3
"""
Proof architecture & build-performance audit script for `verify/`.

Audits `verify/Proofs/*.lean` (excluding `VCGDemo.lean`) and `verify/VerticalSoundness*.lean`:
  1. Reports LOC per file and warns/fails if any file exceeds `--max-loc` (default 650).
  2. Counts `set_option maxHeartbeats` (and `maxRecDepth`) overrides.
  3. Counts hardcoded integer `.call <digits>` occurrences (excluding `Wasm/` and `VCGDemo.lean`).
  4. Reports the largest `.olean` files under `verify/.lake/build/lib/lean/`.

Usage:
  python3 verify/check_proof_perf.py            # audit report (exit 0)
  python3 verify/check_proof_perf.py --strict   # fail (exit 1) if any file exceeds --max-loc
"""

import argparse
import glob
import os
import re
import sys

HEARTBEATS_RE = re.compile(r"\bset_option\s+maxHeartbeats\b")
RECDEPTH_RE = re.compile(r"\bset_option\s+maxRecDepth\b")
HARDCODED_CALL_RE = re.compile(r"\.call\s+\d+\b")

EXCLUDED_BASENAMES = {"VCGDemo.lean"}


def collect_proof_files(verify_dir: str) -> list[str]:
    files = []
    proofs_dir = os.path.join(verify_dir, "Proofs")
    if os.path.isdir(proofs_dir):
        for root, _, fnames in os.walk(proofs_dir):
            for fn in sorted(fnames):
                if fn.endswith(".lean") and fn not in EXCLUDED_BASENAMES:
                    files.append(os.path.join(root, fn))
    for path in sorted(glob.glob(os.path.join(verify_dir, "VerticalSoundness*.lean"))):
        if os.path.isfile(path):
            files.append(path)
    return sorted(files)


def strip_line_comment(line: str) -> str:
    idx = line.find("--")
    return line if idx == -1 else line[:idx]


def audit_file(path: str) -> dict:
    with open(path, "r", encoding="utf-8") as f:
        lines = f.readlines()
    loc = len(lines)
    heartbeats = 0
    recdepth = 0
    hardcoded_calls = 0
    for raw in lines:
        code = strip_line_comment(raw)
        if HEARTBEATS_RE.search(code):
            heartbeats += 1
        if RECDEPTH_RE.search(code):
            recdepth += 1
        hardcoded_calls += len(HARDCODED_CALL_RE.findall(code))
    return {
        "path": path,
        "loc": loc,
        "heartbeats": heartbeats,
        "recdepth": recdepth,
        "hardcoded_calls": hardcoded_calls,
    }


def collect_oleans(verify_dir: str) -> list[tuple[int, str]]:
    olean_root = os.path.join(verify_dir, ".lake", "build", "lib", "lean")
    if not os.path.isdir(olean_root):
        return []
    results = []
    for root, _, fnames in os.walk(olean_root):
        for fn in fnames:
            if fn.endswith(".olean"):
                full = os.path.join(root, fn)
                rel = os.path.relpath(full, olean_root)
                results.append((os.path.getsize(full), rel))
    results.sort(key=lambda x: x[0], reverse=True)
    return results


def fmt_bytes(n: int) -> str:
    if n >= 1024 * 1024:
        return f"{n / (1024 * 1024):6.2f} MB"
    if n >= 1024:
        return f"{n / 1024:6.1f} KB"
    return f"{n:6d} B "


def main() -> None:
    parser = argparse.ArgumentParser(description="Audit Lean proof size, overrides, and .olean sizes.")
    parser.add_argument("--verify-dir", default="verify", help="Path to verify/ directory")
    parser.add_argument("--max-loc", type=int, default=650, help="LOC threshold per proof file")
    parser.add_argument("--top-oleans", type=int, default=10, help="Number of largest .olean files to list")
    parser.add_argument(
        "--strict",
        action="store_true",
        help="Exit non-zero if any audited proof file exceeds --max-loc",
    )
    args = parser.parse_args()

    proof_files = collect_proof_files(args.verify_dir)
    if not proof_files:
        print(f"ERROR: No proof files found under {args.verify_dir}", file=sys.stderr)
        sys.exit(1)

    stats = [audit_file(p) for p in proof_files]
    by_loc = sorted(stats, key=lambda s: s["loc"], reverse=True)
    over_loc = [s for s in by_loc if s["loc"] > args.max_loc]

    total_loc = sum(s["loc"] for s in stats)
    total_hb = sum(s["heartbeats"] for s in stats)
    total_rd = sum(s["recdepth"] for s in stats)
    total_calls = sum(s["hardcoded_calls"] for s in stats)

    print("=== Proof Architecture & Perf Audit ===")
    print(f"Audited files            : {len(stats)} ({total_loc:,} total LOC)")
    print(f"Max LOC                  : {by_loc[0]['loc']} ({by_loc[0]['path']})")
    print(f"Files > {args.max_loc} LOC          : {len(over_loc)}")
    print(f"set_option maxHeartbeats : {total_hb}")
    print(f"set_option maxRecDepth   : {total_rd}")
    print(f"Hardcoded `.call <n>`    : {total_calls}")
    print()

    if over_loc:
        tag = "FAIL" if args.strict else "WARN"
        print(f"[{tag}] Files exceeding {args.max_loc} LOC:")
        for s in over_loc:
            print(f"  {s['loc']:5d} LOC  {s['path']}")
        print()

    hb_files = [s for s in sorted(stats, key=lambda s: s["heartbeats"], reverse=True) if s["heartbeats"] > 0]
    if hb_files:
        print("Files with `set_option maxHeartbeats`:")
        for s in hb_files:
            print(f"  {s['heartbeats']:3d}  {s['path']}")
        print()

    call_files = [s for s in sorted(stats, key=lambda s: s["hardcoded_calls"], reverse=True) if s["hardcoded_calls"] > 0]
    if call_files:
        print("Files with hardcoded `.call <digits>`:")
        for s in call_files:
            print(f"  {s['hardcoded_calls']:3d}  {s['path']}")
        print()

    oleans = collect_oleans(args.verify_dir)
    if oleans:
        total_olean = sum(sz for sz, _ in oleans)
        print(f"Largest .olean files (top {min(args.top_oleans, len(oleans))} of {len(oleans)}, total {fmt_bytes(total_olean).strip()}):")
        for sz, rel in oleans[: args.top_oleans]:
            print(f"  {fmt_bytes(sz)}  {rel}")
    else:
        print("No .olean files found (run `lake build` in verify/ first).")

    if args.strict and over_loc:
        sys.exit(1)


if __name__ == "__main__":
    main()
