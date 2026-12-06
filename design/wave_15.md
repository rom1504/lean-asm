# Wave 15 — Design

## Goals
1. **Formal Verification Phase 2: Loops, Levels & Memory Safety (`verify/`, `Makefile`)**:
   - Extend `verify/Wasm/Eval.lean` with clean loop-invariant reasoning (`block`/`loop`/`br`/`br_if`) and expand coverage **~5×** (`9 → ~20` functions, `314 → ~1,500+` bytecode bytes) with **0 `sorry`** and **0 custom axioms**:
     - Memory safety & canary integrity: `$str_intern`, `$lctx_get_type`, `$lctx_get_val`, `$write_canaries`, `$check_canaries`, `$bump_cache_epoch`, `$aux_reclaim`, `$expr_get_has_lp` / `$expr_set_has_lp`.
     - Pure math & `Level` algebra: `$level_is_zero`, `$level_mk_succ`, `$level_mk_max`, `$level_mk_imax`, `$level_is_eq` / `$level_is_geq` soundness (including `Succ(max)` distribution).
   - Keep mechanical tie to `build/lean_kernel_wasi.wasm` (`make verify` drift check) and re-verify **self-check** by `lean-asm` on the expanded `Verify` export.
2. **Beat `nano-lean 4t` on `Std.Data.HashMap` & 1.0 GiB Mathlib (`wat/01_core.wat`, `05_ndjson.wat`, `09_par.wat`, `native/wasi_shim.c`)**:
   - Port Gold-Lab Round 2 wins into `wat/` + `native/wasi_shim.c`:
     - Fast SSE2/4-digit SWAR NDJSON ingestion in `wasi_shim.c` (direct C fast-path for `{"ie":...,"app":...}` / `{"in":...,"str":...}` / `{"ie":...,"lam":...}` / `{"ie":...,"forallE":...}` or faster `05_ndjson.wat` decimal/key parsing) to slash Phase 1 (`1.9–4.3 s` → `~1.0–2.5 s`).
     - Tighter transient `App` / Subst Cache locality.
   - Targets (`-j 4` / `-j 8`): `Std.Data.HashMap` **`< 3.9 s`**, `Mathlib.Algebra.Group.Defs` **`< 4.8 s`**, `Mathlib.CategoryTheory` **`< 6.2 s`**, **1.0 GiB `MetricSpace.Basic` `< 10.0 s`** (beating `nano-lean 4t` `10.16 s`!).
3. **Port Gold-Lab Round 2 into `x86_64/` (`x86_64/00_runtime.s`..`04_ndjson.s`, `x86_64/Makefile`, `x86_64/test_x86.py`)**:
   - Port all 3 proven Gold-Lab Round 2 wins from `design/kernel_asm_opportunities.md` directly into our standalone zero-libc `x86_64` kernel:
     1. **Zero-COW Transient `App` / `Expr` Pool** (`4.86×` on `expr_mk_app`, eliminating 85%+ Phase 2 COW page faults).
     2. **16-byte SSE2 NDJSON scanner + 4-digit SWAR decimal parser** (`1.10 GB/s`).
     3. **Register-only `whnf` spine + hybrid hot-direct / cold-JT dispatch** (`1.57×`).
   - Targets (`x86_64` `-j 8`): `Init.ndjson` **`< 7.0 s`** (down from `11.1 s`), `Mathlib.CategoryTheory` **`< 14 s`** (down from `23.3 s`), **1.0 GiB `MetricSpace.Basic` `< 20 s`** (down from `32.5 s`).
4. **Simplification & TCB Reduction (`wat/02_reduce.wat`, `03_checker.wat`, `x86_64/05_jit.s`)**:
   - Factor shared `x86_64` emitter / prologue / epilogue / operand helpers in `x86_64/05_jit.s` (currently 5,713 LOC; target **-800+ LOC** and shrink `lean-asm-x86` back under `60 KiB`, keeping **80/80** `bench_jit.py` PASS and 100% ABI compatibility!).
   - Continue simplifying `wat/02_reduce.wat` & `wat/03_checker.wat` (**-300+ LOC**, 0 regressions) ahead of formal verification.
5. **Opportunity Lab Round 3 (`x86_64/gold_lab3.s`, `x86_64/bench_gold_lab3.py`, `design/wave16_opportunities.md`)**:
   - Prototype & benchmark the next 2 architectural breakthroughs:
     1. **Multi-threaded Phase 1 NDJSON chunk parsing** (parallelizing the `4.3 s` serial ingestion wall on 1.0 GiB Mathlib across 4–8 threads before merging `ie`/`in` maps).
     2. **Wasm `v128` SIMD** (16-byte NDJSON scan + 4-way SIMD hash probing under `wasmtime` & `wasm2c`) and **bridging `x86_64/05_jit.s` into `lean-asm-wasm2c`** (projected speedup & clean C shim architecture).

## Parallel Tracks (100% Disjoint File Ownership)

| Track | Files Owned | Done Criteria |
| :--- | :--- | :--- |
| **Track 1** | `verify/*`, `Makefile` (`verify` target only) | Loop-invariant reasoning in `verify/Wasm/Eval.lean`; **~18–20** formally verified Wasm functions (`~1,200+` B, 0 `sorry`, 0 custom axioms); self-checked by `lean-asm`. |
| **Track 2** | `wat/01_core.wat`, `wat/05_ndjson.wat`, `wat/09_par.wat`, `native/wasi_shim.c` | Slash Phase 1 & Phase 2 to beat `nano-lean 4t` on `Std.Data.HashMap` (`< 3.9 s`) and **1.0 GiB `MetricSpace.Basic` (`< 10.0 s`)**; 28/28 arena at `-j 1` & `-j 4`. |
| **Track 3** | `x86_64/00_runtime.s`..`04_ndjson.s`, `x86_64/Makefile`, `x86_64/test_x86.py` | Port Zero-COW Transient Pool, SSE2 NDJSON, and reg-only `whnf` spine into `x86_64/`; cut `x86_64` `-j 8` times by ~40–50% (`Init < 7 s`, `MetricSpace < 20 s`); 28/28 arena & 1.0 GiB PASS. |
| **Track 4** | `wat/02_reduce.wat`, `wat/03_checker.wat`, `x86_64/05_jit.s` | `-800+` LOC in `x86_64/05_jit.s` (`lean-asm-x86 < 60 KiB`, 80/80 `bench_jit.py` PASS) + `-300+` LOC in `wat/02_reduce`/`03_checker` (28/28 arena, zero speed regressions). |
| **Track 5** | `x86_64/gold_lab3.s`, `x86_64/bench_gold_lab3.py`, `design/wave16_opportunities.md` | Verified prototype benchmarks for multi-threaded Phase 1 NDJSON chunking, Wasm `v128` SIMD vs SWAR, and `x86_64` JIT-in-`wasm2c` design in `design/wave16_opportunities.md`. |
