#!/usr/bin/env python3
"""Test and benchmark suite for the hand-written Linux x86_64 assembly Lean 4 kernel."""

import json
import os
import re
import statistics
import subprocess
import sys
import tempfile
import time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
X86_BIN = os.path.join(ROOT, "x86_64", "build", "lean-asm-x86")
WASMTIME = os.path.join(ROOT, "corpora", "wasmtime")
WASM_CWASM = os.path.join(ROOT, "build", "lean_kernel_wasi.cwasm")
WASM_RAW = os.path.join(ROOT, "build", "lean_kernel_wasi.wasm")
NANODA_BIN = os.path.join(ROOT, "corpora", "nanoda_lib", "target", "release", "nanoda_bin")
NANO_LEAN_BIN = os.path.join(ROOT, "corpora", "nano-lean", "target", "release", "nl-fast")

CORPORA = {
    "Empty": os.path.join(ROOT, "corpora", "nanoda_lib", "test_resources", "Empty", "export"),
    "ProjFromProp": os.path.join(ROOT, "corpora", "nanoda_lib", "test_resources", "ProjFromProp", "export"),
    "Nat.add_succ": os.path.join(ROOT, "corpora", "Nat.add_succ.ndjson"),
    "Init.Prelude": os.path.join(ROOT, "corpora", "Init.Prelude.ndjson"),
    "Init.Core": os.path.join(ROOT, "corpora", "Init.Core.ndjson"),
}


def run_x86(corpus_path):
    with open(corpus_path, "rb") as f:
        t0 = time.perf_counter()
        p = subprocess.run([X86_BIN], stdin=f, capture_output=True)
        wall_ms = (time.perf_counter() - t0) * 1000.0
    return p.returncode, p.stdout.decode().strip(), p.stderr.decode().strip(), wall_ms


def bench_cmd(cmd, stdin_path=None, runs=3):
    times = []
    for _ in range(runs):
        if stdin_path is not None:
            with open(stdin_path, "rb") as f:
                t0 = time.perf_counter()
                p = subprocess.run(cmd, stdin=f, capture_output=True)
                dt = (time.perf_counter() - t0) * 1000.0
        else:
            t0 = time.perf_counter()
            p = subprocess.run(cmd, capture_output=True)
            dt = (time.perf_counter() - t0) * 1000.0
        if p.returncode != 0:
            return None
        times.append(dt)
    return statistics.median(times)


def main():
    if not os.path.exists(X86_BIN):
        print(f"ERROR: binary not found: {X86_BIN}", file=sys.stderr)
        sys.exit(1)

    x86_size = os.path.getsize(X86_BIN)
    print(f"=== Binary Sizes ===")
    print(f"  lean-asm-x86 (static x86_64 ELF, zero libc): {x86_size:,} bytes ({x86_size / 1024:.1f} KiB)")
    for label, path in [
        ("lean_kernel_wasi.wasm", WASM_RAW),
        ("lean_kernel_wasi.cwasm (AOT)", WASM_CWASM),
        ("nanoda_bin (Rust)", NANODA_BIN),
        ("nl-fast (nano-lean, Rust)", NANO_LEAN_BIN),
    ]:
        if os.path.exists(path):
            sz = os.path.getsize(path)
            print(f"  {label:32s}: {sz:,} bytes ({sz / 1024:.1f} KiB)")

    print("\n=== Correctness & Soundness Tests ===")
    tests = [
        ("Empty", 0, r"^OK 0 \(\d+ ms\)$", ""),
        ("ProjFromProp", 1, "", r"^ERR 10$"),
        ("Nat.add_succ", 0, r"^OK 19 \(\d+ ms\)$", ""),
        ("Init.Prelude", 0, r"^OK 1837 \(\d+ ms\)$", ""),
        ("Init.Core", 0, r"^OK 3477 \(\d+ ms\)$", ""),
    ]

    all_ok = True
    for name, exp_rc, out_re, err_re in tests:
        path = CORPORA[name]
        if not os.path.exists(path):
            print(f"  [SKIP] {name}: {path} not found")
            continue
        rc, out, err, wall_ms = run_x86(path)
        ok = (rc == exp_rc)
        if out_re:
            ok = ok and bool(re.match(out_re, out))
        if err_re:
            ok = ok and bool(re.match(err_re, err))
        status = "PASS" if ok else "FAIL"
        if not ok:
            all_ok = False
        msg = out if out else err
        print(f"  [{status}] {name:14s}: rc={rc}  output={msg!r:24s}  wall={wall_ms:.1f} ms")

    if not all_ok:
        print("\nSOME TESTS FAILED!", file=sys.stderr)
        sys.exit(1)

    print("\n=== Benchmarks (median of 3 runs, wall-clock ms) ===")
    for cname in ("Init.Prelude", "Init.Core"):
        cpath = CORPORA[cname]
        if not os.path.exists(cpath):
            continue
        print(f"\n  Corpus: {cname} ({os.path.getsize(cpath) / (1024*1024):.2f} MiB)")
        t_x86 = bench_cmd([X86_BIN], stdin_path=cpath)
        print(f"    lean-asm-x86 (hand-written x86_64): {t_x86:.1f} ms")

        if os.path.exists(WASMTIME) and os.path.exists(WASM_CWASM):
            t_wasm = bench_cmd([WASMTIME, "run", "--allow-precompiled", WASM_CWASM], stdin_path=cpath)
            if t_wasm is not None:
                print(f"    lean-asm Wasm AOT (wasmtime)      : {t_wasm:.1f} ms  (x86 is {t_wasm / t_x86:.2f}x faster)")

        if os.path.exists(NANO_LEAN_BIN):
            t_nl = bench_cmd([NANO_LEAN_BIN, "-j", "1", cpath])
            if t_nl is not None:
                print(f"    nano-lean (nl-fast -j 1, Rust)    : {t_nl:.1f} ms  (ratio {t_nl / t_x86:.2f}x)")

        if os.path.exists(NANODA_BIN):
            with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as tf:
                json.dump({
                    "export_file_path": cpath,
                    "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
                    "unpermitted_axiom_hard_error": False,
                    "print_success_message": False,
                    "pp_to_stdout": False,
                }, tf)
                cfg_path = tf.name
            try:
                t_nanoda = bench_cmd([NANODA_BIN, cfg_path])
                if t_nanoda is not None:
                    print(f"    nanoda_bin (Rust)                 : {t_nanoda:.1f} ms  (x86 is {t_nanoda / t_x86:.2f}x faster)")
            finally:
                os.unlink(cfg_path)

    print("\nALL X86_64 TESTS PASSED!")


if __name__ == "__main__":
    main()
