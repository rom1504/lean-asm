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
X86_BIN = os.environ.get("X86_BIN", os.path.join(ROOT, "x86_64", "build", "lean-asm-x86"))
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
    "ComputeBench": os.path.join(ROOT, "corpora", "ComputeBench.ndjson"),
    "ComputeBenchHard": os.path.join(ROOT, "corpora", "ComputeBenchHard.ndjson"),
}


def build_heavy_natrec_rfl_ndjson(sum_n=25000, fib_n=40):
    """Synthesize a valid Lean 4 NDJSON proof with heavy sumUpTo(sum_n) & fib(fib_n) rfl theorems."""
    base = open(CORPORA["ComputeBench"], "r", encoding="utf-8").read().splitlines()
    # Find max existing in/ie IDs and look up key expression/name IDs in ComputeBench.ndjson
    max_in = max_ie = 0
    names = {0: ""}
    name_to_id = {}
    const_expr = {}
    nat_expr = {}
    for line in base:
        d = json.loads(line)
        if "in" in d:
            k = d["in"]
            max_in = max(max_in, k)
            if "str" in d:
                nm = (names.get(d["str"]["pre"], "") + "." + d["str"]["str"]).lstrip(".")
                names[k] = nm
                name_to_id[nm] = k
        if "ie" in d:
            k = d["ie"]
            max_ie = max(max_ie, k)
            if "const" in d and d["const"]["us"] == []:
                const_expr[names.get(d["const"]["name"], "")] = k
            elif "natVal" in d:
                nat_expr[str(d["natVal"])] = k

    extra = []
    def add_name(pre, s):
        nonlocal max_in
        max_in += 1
        extra.append(json.dumps({"in": max_in, "str": {"pre": pre, "str": s}}))
        return max_in
    def add_expr(obj):
        nonlocal max_ie
        max_ie += 1
        obj["ie"] = max_ie
        extra.append(json.dumps(obj))
        return max_ie

    # Locate Eq.{1} and Eq.refl.{1} exprs from ComputeBench.sum_4000
    eq_nat = refl_nat = None
    for line in base:
        d = json.loads(line)
        if "thm" in d and names.get(d["thm"]["name"]) == "ComputeBench.sum_4000":
            # value is App(App(Eq.refl, Nat), 8002000) -> find fn of value
            val_id = d["thm"]["value"]
            ty_id = d["thm"]["type"]
            expr_map = {json.loads(l)["ie"]: json.loads(l) for l in base if '"ie"' in l}
            refl_nat = expr_map[val_id]["app"]["fn"]          # Eq.refl Nat
            eq_nat = expr_map[expr_map[ty_id]["app"]["fn"]]["app"]["fn"]  # Eq Nat
            break

    cb_ns = name_to_id["ComputeBench"]
    # 1. thm ComputeBench.sum_heavy : ComputeBench.sumUpTo sum_n = sum_n*(sum_n+1)/2 := Eq.refl _
    sum_expected = sum_n * (sum_n + 1) // 2
    e_n = add_expr({"natVal": str(sum_n)})
    e_sum_lhs = add_expr({"app": {"fn": const_expr["ComputeBench.sumUpTo"], "arg": e_n}})
    e_sum_rhs = add_expr({"natVal": str(sum_expected)})
    e_sum_ty = add_expr({"app": {"fn": add_expr({"app": {"fn": eq_nat, "arg": e_sum_lhs}}), "arg": e_sum_rhs}})
    e_sum_val = add_expr({"app": {"fn": refl_nat, "arg": e_sum_rhs}})
    n_sum = add_name(cb_ns, "sum_heavy")
    extra.append(json.dumps({"thm": {"all": [n_sum], "levelParams": [], "name": n_sum, "type": e_sum_ty, "value": e_sum_val}}))

    # 2. thm ComputeBench.fib_heavy : ComputeBench.fib fib_n = fib(fib_n) := Eq.refl _
    a, b = 0, 1
    for _ in range(fib_n):
        a, b = b, a + b
    e_fn = add_expr({"natVal": str(fib_n)})
    e_fib_lhs = add_expr({"app": {"fn": const_expr["ComputeBench.fib"], "arg": e_fn}})
    e_fib_rhs = add_expr({"natVal": str(a)})
    e_fib_ty = add_expr({"app": {"fn": add_expr({"app": {"fn": eq_nat, "arg": e_fib_lhs}}), "arg": e_fib_rhs}})
    e_fib_val = add_expr({"app": {"fn": refl_nat, "arg": e_fib_rhs}})
    n_fib = add_name(cb_ns, "fib_heavy")
    extra.append(json.dumps({"thm": {"all": [n_fib], "levelParams": [], "name": n_fib, "type": e_fib_ty, "value": e_fib_val}}))

    return ("\n".join(base + extra) + "\n").encode("utf-8")


def run_x86(corpus_path, extra_args=None):
    cmd = [X86_BIN] + (extra_args or [])
    with open(corpus_path, "rb") as f:
        t0 = time.perf_counter()
        p = subprocess.run(cmd, stdin=f, capture_output=True)
        wall_ms = (time.perf_counter() - t0) * 1000.0
    return p.returncode, p.stdout.decode().strip(), p.stderr.decode().strip(), wall_ms


def run_x86_bytes(data, extra_args=None):
    cmd = [X86_BIN] + (extra_args or [])
    t0 = time.perf_counter()
    p = subprocess.run(cmd, input=data, capture_output=True)
    wall_ms = (time.perf_counter() - t0) * 1000.0
    return p.returncode, p.stdout.decode().strip(), p.stderr.decode().strip(), wall_ms


def build_par_soundness_cases():
    """Build adversarial forward-ref and circular def/thm NDJSON corpora."""
    # Minimal valid prefix: axiom P : Prop, axiom p0 : P
    prefix = [
        {"in": 1, "str": {"pre": 0, "str": "P"}},
        {"in": 2, "str": {"pre": 0, "str": "p0"}},
        {"in": 3, "str": {"pre": 0, "str": "A"}},
        {"in": 4, "str": {"pre": 0, "str": "B"}},
        {"ie": 1, "sort": 0},                              # Prop = Sort 0
        {"ie": 2, "const": {"name": 1, "us": []}},         # P
        {"ie": 3, "const": {"name": 2, "us": []}},         # p0
        {"ie": 4, "const": {"name": 3, "us": []}},         # A
        {"ie": 5, "const": {"name": 4, "us": []}},         # B
        {"axiom": {"name": 1, "levelParams": [], "type": 1}},
        {"axiom": {"name": 2, "levelParams": [], "type": 2}},
    ]
    def encode(lines):
        return ("\n".join(json.dumps(x) for x in lines) + "\n").encode("utf-8")

    return [
        ("circular_def", encode(prefix + [
            {"def": {"name": 3, "levelParams": [], "type": 2, "value": 4, "hints": "opaque"}},
        ])),
        ("forward_ref_def", encode(prefix + [
            {"def": {"name": 3, "levelParams": [], "type": 2, "value": 5, "hints": "opaque"}},
            {"def": {"name": 4, "levelParams": [], "type": 2, "value": 3, "hints": "opaque"}},
        ])),
        ("circular_thm", encode(prefix + [
            {"thm": {"name": 3, "levelParams": [], "type": 2, "value": 4}},
        ])),
        ("forward_ref_thm", encode(prefix + [
            {"thm": {"name": 3, "levelParams": [], "type": 2, "value": 5}},
            {"thm": {"name": 4, "levelParams": [], "type": 2, "value": 3}},
        ])),
    ]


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

    print("\n=== Correctness & Soundness Tests (-j 1 and -j 4) ===")
    tests = [
        ("Empty", 0, r"^OK 0 \(\d+ ms\)$", ""),
        ("ProjFromProp", 1, "", r"^ERR 10$"),
        ("Nat.add_succ", 0, r"^OK 19 \(\d+ ms\)$", ""),
        ("Init.Prelude", 0, r"^OK 1837 \(\d+ ms\)$", ""),
        ("Init.Core", 0, r"^OK 3477 \(\d+ ms\)$", ""),
        ("ComputeBench", 0, r"^OK 61 \(\d+ ms\)$", ""),
        ("ComputeBenchHard", 0, r"^OK \d+ \(\d+ ms\)$", ""),
    ]

    all_ok = True
    for jobs in (1, 4):
        extra = ["-j", str(jobs)] if jobs > 1 else []
        for name, exp_rc, out_re, err_re in tests:
            path = CORPORA[name]
            if not os.path.exists(path):
                print(f"  [SKIP] {name}: {path} not found")
                continue
            rc, out, err, wall_ms = run_x86(path, extra)
            ok = (rc == exp_rc)
            if out_re:
                ok = ok and bool(re.match(out_re, out))
            if err_re:
                ok = ok and bool(re.match(err_re, err))
            status = "PASS" if ok else "FAIL"
            if not ok:
                all_ok = False
            msg = out if out else err
            print(f"  [{status}] {name:18s} (-j {jobs}): rc={rc}  output={msg!r:24s}  wall={wall_ms:.1f} ms")

    print("\n=== Parallel Acyclicity / Forward-Ref Soundness Tests (-j 1 and -j 4) ===")
    for cname, data in build_par_soundness_cases():
        for jobs in (1, 4):
            extra = ["-j", str(jobs)] if jobs > 1 else []
            rc, out, err, wall_ms = run_x86_bytes(data, extra)
            ok = (rc == 1 and bool(re.match(r"^ERR 2$", err)))
            status = "PASS" if ok else "FAIL"
            if not ok:
                all_ok = False
            msg = out if out else err
            print(f"  [{status}] {cname:18s} (-j {jobs}): rc={rc}  output={msg!r:24s}  wall={wall_ms:.1f} ms")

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

    print("\n=== Live PROT_EXEC JIT End-to-End Benchmarks (JIT ON vs JIT OFF) ===")
    if os.path.exists(CORPORA["ComputeBench"]):
        p_on = subprocess.run([X86_BIN, "--jit-stats"], stdin=open(CORPORA["ComputeBench"], "rb"), capture_output=True)
        assert p_on.returncode == 0, p_on.stderr
        jit_info = p_on.stderr.decode().strip()
        t_cb_on = bench_cmd([X86_BIN], stdin_path=CORPORA["ComputeBench"], runs=5)
        t_cb_off = bench_cmd([X86_BIN, "--no-jit"], stdin_path=CORPORA["ComputeBench"], runs=5)
        print(f"  ComputeBench.ndjson (61 decls, {jit_info}):")
        print(f"    JIT ON : {t_cb_on:.1f} ms  |  JIT OFF: {t_cb_off:.1f} ms  ({t_cb_off / t_cb_on:.2f}x faster)")

        heavy_bytes = build_heavy_natrec_rfl_ndjson(sum_n=25000, fib_n=40)
        with tempfile.NamedTemporaryFile("wb", suffix=".ndjson", delete=False) as tf:
            tf.write(heavy_bytes)
            heavy_path = tf.name
        try:
            p_h = subprocess.run([X86_BIN, "--jit-stats"], stdin=open(heavy_path, "rb"), capture_output=True)
            assert p_h.returncode == 0, p_h.stderr
            h_info = p_h.stderr.decode().strip()
            t_h_on = bench_cmd([X86_BIN], stdin_path=heavy_path, runs=3)
            t_h_off = bench_cmd([X86_BIN, "--no-jit"], stdin_path=heavy_path, runs=3)
            print(f"  Heavy rfl (sumUpTo 25000 + fib 40, {h_info}):")
            print(f"    JIT ON : {t_h_on:.1f} ms  |  JIT OFF: {t_h_off:.1f} ms  ({t_h_off / t_h_on:.2f}x faster)")
        finally:
            os.unlink(heavy_path)

    print("\nALL X86_64 TESTS PASSED!")


if __name__ == "__main__":
    main()
