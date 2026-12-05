#!/usr/bin/env python3
"""Assemble modular WAT files into a single validated Wasm binary."""

import argparse
from pathlib import Path
import subprocess
import sys
import wasmtime

ROOT = Path(__file__).resolve().parent.parent
WAT_DIR = ROOT / "wat"
BUILD_DIR = ROOT / "build"
WASMTIME_BIN = ROOT / "corpora" / "wasmtime"

DEFAULT_FILES = [
    "00_header.wat",
    "01_core.wat",
    "02_reduce.wat",
    "03_checker.wat",
    "04_io.wat",
    "05_ndjson.wat",
    "07_nbe.wat",
    "08_vm.wat",
]

WASI_FILES = DEFAULT_FILES + [
    "06_wasi.wat",
]

WASI_IMPORTS = """\
  ;; --- WASI Preview 1 Imports ---
  (import "wasi_snapshot_preview1" "fd_read" (func $wasi_fd_read (param i32 i32 i32 i32) (result i32)))
  (import "wasi_snapshot_preview1" "fd_write" (func $wasi_fd_write (param i32 i32 i32 i32) (result i32)))
  (import "wasi_snapshot_preview1" "clock_time_get" (func $wasi_clock_time_get (param i32 i64 i32) (result i32)))
  (import "wasi_snapshot_preview1" "proc_exit" (func $wasi_proc_exit (param i32)))"""


def assemble(files=None, out_path=None, extra_wat="", header_wat=""):
  if files is None:
    files = [WAT_DIR / f for f in DEFAULT_FILES if (WAT_DIR / f).exists()]
  else:
    files = [Path(f) if Path(f).is_absolute() else WAT_DIR / f for f in files]

  parts = ["(module"]
  if header_wat:
    parts.append(header_wat)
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


def assemble_wasi(files=None, out_path=None, extra_wat=""):
  if files is None:
    files = [WAT_DIR / f for f in WASI_FILES if (WAT_DIR / f).exists()]
  return assemble(
      files=files,
      out_path=out_path,
      extra_wat=extra_wat,
      header_wat=WASI_IMPORTS,
  )


def compile_aot(wasm_path, cwasm_path=None):
  wasm_path = Path(wasm_path)
  if cwasm_path is None:
    cwasm_path = wasm_path.with_suffix(".cwasm")
  else:
    cwasm_path = Path(cwasm_path)
  cwasm_path.parent.mkdir(parents=True, exist_ok=True)
  subprocess.run(
      [str(WASMTIME_BIN), "compile", str(wasm_path), "-o", str(cwasm_path)],
      check=True,
  )
  return cwasm_path


def main():
  parser = argparse.ArgumentParser(description="Build lean-asm WAT kernel")
  parser.add_argument("--files", nargs="*", help="WAT files in wat/ to include")
  parser.add_argument(
      "--out",
      default=None,
      help="Output .wasm path (defaults to build/lean_kernel.wasm, or build/lean_kernel_wasi.wasm with --wasi)",
  )
  parser.add_argument(
      "--wasi",
      action="store_true",
      help="Build standalone WASI Preview 1 CLI binary (includes 06_wasi.wat and WASI imports)",
  )
  parser.add_argument(
      "--compile-aot",
      action="store_true",
      help="AOT-compile the resulting .wasm to .cwasm via corpora/wasmtime compile",
  )
  parser.add_argument(
      "--emit-wat",
      action="store_true",
      help="Also write combined .wat next to output .wasm",
  )
  args = parser.parse_args()

  if args.out is None:
    out_path = BUILD_DIR / ("lean_kernel_wasi.wasm" if args.wasi else "lean_kernel.wasm")
  else:
    out_path = Path(args.out)

  if args.wasi:
    wasm_bytes, full_wat = assemble_wasi(files=args.files, out_path=out_path)
  else:
    wasm_bytes, full_wat = assemble(files=args.files, out_path=out_path)

  if args.emit_wat:
    out_path.with_suffix(".wat").write_text(full_wat, encoding="utf-8")
  print(f"Built {out_path} ({len(wasm_bytes)} bytes) — VALID")

  if args.compile_aot:
    cwasm_path = compile_aot(out_path)
    print(f"AOT-compiled {cwasm_path} ({cwasm_path.stat().st_size} bytes)")


if __name__ == "__main__":
  main()
