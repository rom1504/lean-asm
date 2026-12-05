# Wave 10 — Design

## Goals
1. **Profile & crush full 332 MiB `Init.ndjson` (`60.05 s` → `< 15–20 s` 1t)** and **unblock 489 MiB `Mathlib.Algebra.Group.Defs.ndjson` (119,096 decls)** from `ERR 1` (`ERR_OOM`).
2. **4-thread parallel checking (`-j 4`)** in `build/lean-asm-wasm2c` (zero-copy Linux COW `fork()` workers checking `thm` proofs in parallel) to race `nano-lean -j 4`.
3. **Hand-written Gold-Standard `x86_64` assembly + Lean-to-`x86_64` `PROT_EXEC` JIT compiler (`x86_64/05_jit.s`)**: directly compare `$whnf` interpreter vs. `08_vm.wat` bytecode VM vs. **Lean-to-`x86_64` JIT** vs. **hand-written gold-standard `x86_64` assembly**, and push `x86_64/` toward 28/28 `lean-kernel-arena`.
4. **Diverse benchmark suite**: add `Mathlib.CategoryTheory.Category.Basic` (640 MiB, heavy universe polymorphism) and a real Lean 4 `decide`/`rfl`/`BitVec`/`Nat` computational reflection export (`ComputeBench.ndjson`), plus 5-engine columns in `harness/bench_pure_wasm.py`.

## Parallel Tracks (100% Disjoint File Ownership)

| Track | Files Owned | Goal & Done Criteria |
| :--- | :--- | :--- |
| **Track 1** | `wat/00_header.wat`, `wat/01_core.wat`, `wat/02_reduce.wat`, `wat/03_checker.wat`, `wat/05_ndjson.wat` | Profile top-10 slowest decls in `Init.ndjson` (`60.05 s` → `< 20 s` 1t) + fix `ERR 1` arena cap on 489 MiB `Mathlib.Algebra.Group.Defs.ndjson` (119,096 / 119,096 PASS). |
| **Track 2** | `wat/09_par.wat`, `native/wasi_shim.c`, `Makefile` | `-j N` parallel declaration checking via zero-copy COW `fork()` workers in `build/lean-asm-wasm2c` (`> 2×` multi-core speedup, 28/28 `lean-kernel-arena` at `-j 4`). |
| **Track 3** | `x86_64/` (`gold_bench.s`, `05_jit.s`, `bench_jit.py`, `03_checker.s`, etc.) | Hand-written gold-standard `x86_64` assembly + real Lean-to-`x86_64` `PROT_EXEC` JIT compiler + 4-tier compiler benchmark + `x86_64` arena soundness push. |
| **Track 4** | `harness/bench_pure_wasm.py`, `tests/bench_compute.lean`, `harness/gen_compute_ndjson.py` | Diverse real corpora (`ComputeBench.ndjson`, `Mathlib.CategoryTheory.Category.Basic.ndjson`) + 5-engine benchmark (`Wasm AOT`, `wasm2c 1t/4t`, `x86_64 asm`, `nanoda`, `nano-lean 1t/4t`). |
