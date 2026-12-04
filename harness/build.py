#!/usr/bin/env python3
"""Assemble modular WAT files into a single validated Wasm binary."""

import argparse
from pathlib import Path
import sys
import wasmtime

ROOT = Path(__file__).resolve().parent.parent
WAT_DIR = ROOT / "wat"
BUILD_DIR = ROOT / "build"

DEFAULT_FILES = [
    "00_header.wat",
    "01_core.wat",
    "02_reduce.wat",
    "03_checker.wat",
    "04_io.wat",
]


def assemble(files=None, out_path=None, extra_wat=""):
  if files is None:
    files = [WAT_DIR / f for f in DEFAULT_FILES if (WAT_DIR / f).exists()]
  else:
    files = [Path(f) if Path(f).is_absolute() else WAT_DIR / f for f in files]

  parts = ["(module"]
  for p in files:
    parts.append(f"  ;; --- BEGIN {p.name} ---")
    parts.append(p.read_text(encoding="utf-8"))
    parts.append(f"  ;; --- END {p.name} ---")
  if extra_wat:
    parts.append(extra_wat)
  parts.append(")")
  full_wat = "\n".join(parts)

  wasm_bytes = wasmtime.wat2wasm(full_wat)
  # Validate with Wasmtime Engine
  engine = wasmtime.Engine()
  wasmtime.Module.validate(engine, wasm_bytes)

  if out_path is not None:
    out_path = Path(out_path)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_bytes(wasm_bytes)
  return wasm_bytes, full_wat


def main():
  parser = argparse.ArgumentParser(description="Build lean-asm WAT kernel")
  parser.add_argument("--files", nargs="*", help="WAT files in wat/ to include")
  parser.add_argument(
      "--out",
      default=str(BUILD_DIR / "lean_kernel.wasm"),
      help="Output .wasm path",
  )
  parser.add_argument(
      "--emit-wat",
      action="store_true",
      help="Also write combined build/lean_kernel.wat",
  )
  args = parser.parse_args()

  wasm_bytes, full_wat = assemble(files=args.files, out_path=args.out)
  if args.emit_wat:
    (BUILD_DIR / "lean_kernel.wat").write_text(full_wat, encoding="utf-8")
  print(f"Built {args.out} ({len(wasm_bytes)} bytes) — VALID")


if __name__ == "__main__":
  main()
