# Wave 14 — Report

> **Design docs**: [design/wave_14.md](../design/wave_14.md) | [design/kernel_asm_opportunities.md](../design/kernel_asm_opportunities.md)

## Executive Summary

Wave 14 shipped all 6 parallel tracks — establishing our **self-verifying Lean 4 formal verification loop**, breaking **under 4 seconds on full 332 MiB `Init.ndjson`**, shrinking `wat/` by **-1,114 net lines**, and bringing our **65 KiB zero-libc `x86_64` assembly kernel** to **100% PASS on 1.005 GiB Mathlib**:

1. **Track 1 — Formal Verification & Self-Check (`verify/`, `Makefile`)**:
   - Built a zero-Mathlib Lean 4 Wasm32 binary decoder & operational semantics (`verify/Wasm/`) mechanically tied to `build/lean_kernel_wasi.wasm` via SHA-256 (`7953faa9...`) and `make verify` drift checking.
   - Formally proved **9 / 377 functions (314 / 88,795 code-section bytes, 0.35%)** with **0 `sorry`** and **0 custom axioms**: `$set_error`, `$cache_epoch_for`, `$cache_epoch_valid`, `$aux_alloc`, `$lctx_push`, `$lctx_pop`, `$level_is_zero`, `$hash_mix`, `$u32_max`.
   - **Self-verification loop closed**: exported `Verify` (`59,155` decls, `335 MiB`) via `lean4export` and checked it with BOTH `lean-asm-wasm2c` (**`OK 59155` in `14.41 s`**) AND `lean-asm-x86` (**`OK 59155` in `34.52 s`**).
2. **Track 2 — Simplification & TCB Reduction (`wat/02,03,04,07,08`)**:
   - Cut **-1,527 LOC (-10.2%)** across owned files (`-1,114` net LOC across all `wat/*.wat`, `.wasm` shrank `120.3 → 116.1 KiB`), leaving `0` dead functions and `0` unused locals while speeding up `Mathlib.CategoryTheory` by **11.4%**.
3. **Track 3 — Zero-COW Transient Expr HT (`wat/01,05,09`, `native/wasi_shim.c`)**:
   - Added L2/L3-resident exact Transient Expr HT (`0x35400000`) + 2-way L2 App Cache + reverse-chunk Phase 2 scheduling, cutting Phase 2 COW minor page faults by **79–91%** (`46,000 → 4,250` per worker).
   - **Merged speeds**: Full `Init` **`4.40 s` (`-j 4`) / `3.93 s` (`-j 8`)** (**1.52× faster than `nano-lean 4t` `5.99 s`**); `Std.Data.HashMap` **`4.10 s` (`-j 8`, `3.91 s` warm)**; `Mathlib.Algebra.Group.Defs` **`5.37 s` (`-j 8`)**; `Mathlib.CategoryTheory` **`7.12 s` (`-j 8`)**; **1.0 GiB `MetricSpace.Basic` `11.42 s` (`-j 8`)** (within **12%** of `nano-lean 4t` `10.16 s`, **12.4× faster than `nanoda`**).
4. **Track 4 — Gold-Lab JIT Breakthroughs (`x86_64/05_jit.s`, `bench_jit.py`)**:
   - Shipped Barrett constant-modulus strength reduction (`powModRec` **`96.5 µs`**, beating Gold `103.3 µs`), branchless `Bool.rec`/`Nat.ble`/`Decidable` + small-def inlining (`decidable_char_alphanum` **`110 ms → 2 ms`**, `2,438×` kernel speedup), and 256-bit 4-limb register carry-chain (`3^160` in **`0.51 µs`**). **80 / 80** JIT unit tests PASS.
5. **Track 5 — `x86_64/` 1.0 GiB Mathlib Parity & Live `List.rec` JIT (`x86_64/00..04`)**:
   - Wired `jit_try_listrec` live (`ComputeBenchHard` **`32.7 ms` `-j 4`**, 5× smaller JIT codegen) and expanded `x86_64` arenas to 23M Exprs → **100% PASS on 640 MiB `Mathlib.CategoryTheory` (`23.3 s` `-j 8`) and 1.005 GiB `Mathlib.Topology.MetricSpace.Basic` (`32.5 s` `-j 8`, beats `nano-lean 1t` `36.1 s`)**.
6. **Track 6 — Hand-Written `x86_64` Lab Round 2 (`x86_64/gold_lab2.s`, `design/kernel_asm_opportunities.md`)**:
   - Verified 4/4 core kernel hot paths: transient `App` pool (**`8.04 ns/op`**, `4.86×` over 128 MiB HT), SSE2 NDJSON (**`1.10 GB/s`** on real `Init.Prelude`), register-only `whnf` spine (**`1.57×`**), and 32 KiB 8B L1d Subst Cache (**`1.65×`** under load).

---

## Compact Wave 14 Scorecard

- **Soundness**: **28 / 28 (100%)** on `lean-kernel-arena` across Wasm AOT, `wasm2c`, and `x86_64`.
- **Formal Verification**: **9 / 377 functions (2.39%)**, **314 / 88,795 bytecode bytes (0.35%)**, **0 `sorry`**, **self-checked by both `lean-asm-wasm2c` & `lean-asm-x86`**.
  - *Remaining TCB*: `extract_wasm.py`, `Wasm32` semantics (4B-aligned word memory), caller preconditions (`aux count_u32 < 0x33000000`, `lctx_sp < 1048570`), 368 unverified Wasm functions, downstream compilers/runtimes (`wasm2c`/`gcc`/`wasmtime`/`wasi_shim.c`).
- **Size**: `.wasm` **116.1 KiB** (`29.4×` smaller than `nl-fast`), `lean-asm-wasm2c` **237.8 KiB** (`14.3×` smaller), `lean-asm-x86` **65.0 KiB** (`52.5×` smaller).
- **Speed (`lean-asm-wasm2c` `-j 4` / `-j 8` vs. `nano-lean 4t` / `nanoda 1t`)**:
  - `Init.Prelude` / `Init.Core` (1t): **60.4 ms / 90.0 ms** (**1.28–1.34× faster** than `nl 1t`)
  - `ComputeBenchHard`: **51.5 ms** (1t) / **32.7 ms** (`-j 4`) in `lean-asm-x86` (**3.6–5.7× faster** than `nl 1t`)
  - **Full `Init` (332 MiB)**: **4.40 s / 3.93 s** vs. `nl 4t` 5.99 s / `nanoda` 66.1 s
  - **`Std.Data.HashMap` (360 MiB)**: **4.67 s / 4.10 s** vs. `nl 4t` 4.02 s / `nanoda` 55.1 s
  - **`Mathlib.Algebra.Group.Defs` (489 MiB)**: **6.15 s / 5.37 s** vs. `nl 4t` 4.46 s / `nanoda` 73.3 s
  - **`Mathlib.CategoryTheory` (640 MiB)**: **8.17 s / 7.12 s** (`x86_64`: 23.3 s) vs. `nl 4t` 6.06 s / `nanoda` 85.3 s
  - **`Mathlib.Topology.MetricSpace` (1.0 GiB)**: **13.31 s / 11.42 s** (`x86_64`: 32.5 s) vs. `nl 4t` 10.16 s / `nanoda` 142.0 s
