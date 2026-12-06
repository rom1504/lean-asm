# Wave 14 — Design

## Goals
1. **Formal Verification Foundation & Self-Verification Loop (`verify/`, `Makefile`)**:
   - Build a minimal, zero-Mathlib Lean 4 formalization of the Wasm32 subset used by `lean-asm` (`verify/Wasm/Syntax.lean`, `Decode.lean`, `Eval.lean`).
   - Mechanically tie proofs to the **actual compiled bytes of `build/lean_kernel_wasi.wasm`** (`verify/Kernel.lean`), so any instruction change in `wat/*.wat` forces re-verification.
   - Establish our first end-to-end formally verified kernel functions:
     1. **Memory safety** of `$aux_alloc` and `$lctx_push` (bounds checks guarantee all writes stay strictly within `[0x30800000..0x327FFFF0]` / `[0x39000000..0x3AFFFFFF]` and never corrupt canaries or adjacent arenas).
     2. **Soundness invariant** of `$cache_epoch_for` / `$cache_epoch_valid` (persistent `< g_decl_mark` and transient `>= g_decl_mark` epochs never collide).
     3. **Mathematical correctness** of `$level_is_zero` against a clean mathematical `Level` specification.
   - Export `verify` via `lean4export` and **have `lean-asm` self-check the proofs of its own Wasm implementation**, tracking proof coverage (verified functions & Wasm bytes / total) and remaining trusted assumptions (TCB).
2. **Simplification & TCB Reduction (`wat/02_reduce.wat`, `03_checker.wat`, `04_io.wat`, `07_nbe.wat`, `08_vm.wat`)**:
   - Audit & prune dead, unreachable, or duplicated code across `02_reduce.wat` (4,699 LOC), `03_checker.wat` (5,260 LOC), `04_io.wat`, `07_nbe.wat`, and `08_vm.wat` — targeting **`-1,000+` LOC** and smaller `.wasm` with zero speed regressions and 28/28 `lean-kernel-arena`.
3. **Beat `nano-lean 4t` on `Std.Data.HashMap` & Mathlib (`wat/01_core.wat`, `05_ndjson.wat`, `09_par.wat`, `native/wasi_shim.c`)**:
   - Attack the `#1` remaining bottleneck (`expr_mk_app` transient DRAM misses in `wat/01_core.wat`, ~34% of Phase 2 CPU) + Phase 2 scheduling/reclaim to push:
     - `Std.Data.HashMap.ndjson`: **`< 4.0 s`** (`-j 4`/`-j 8`, beating `nano-lean 4t` `4.02 s`)
     - `Mathlib.Algebra.Group.Defs.ndjson`: **`< 5.2 s`** (`-j 4`/`-j 8`)
     - `Mathlib.CategoryTheory.Category.Basic.ndjson`: **`< 7.0 s`** (`-j 4`/`-j 8`)
     - `Mathlib.Topology.MetricSpace.Basic.ndjson` (1.0 GiB): **`< 12.0 s`** (`-j 4`/`-j 8`)
4. **Gold-Lab JIT Breakthroughs (`x86_64/05_jit.s`, `x86_64/bench_jit.py`, `tests/bench_compute.lean`, `harness/gen_compute_ndjson.py`)**:
   - Implement Top opportunities from `design/jit_opportunities.md`:
     - Branchless `Bool.rec` / `Nat.ble` (`Decidable` / `Char` range checks)
     - Barrett constant-modulus strength reduction (replacing slow `div` in `powModRec` / `betaIter`)
     - 256-bit (4-limb) register carry-chain `Nat` ops (removing the `u128` cap on `3^160` / big `Nat.pow`)
   - Keep `jit_try_natrec`, `jit_try_proj`, `jit_try_beta`, `jit_try_listrec` ABIs 100% compatible with `x86_64/02_reduce.s`.
5. **Scale `x86_64/` (`56.9 KiB`) to 1.0 GiB Mathlib & Live `List.rec` JIT (`x86_64/00..04`, `x86_64/Makefile`, `x86_64/test_x86.py`)**:
   - Wire `jit_try_listrec` live into `x86_64/02_reduce.s` (cutting `ComputeBenchHard` from `46.4 ms` → `< 25 ms`!).
   - Expand `x86_64/`'s Expr arena & HT (20.97M+ Exprs, 25-bit ExprId + 7-bit hash tag) and fix any remaining Mathlib edge cases (including `$level_is_geq_core` `Succ^k(max)` distribution) so our standalone zero-libc `x86_64` kernel passes **100% of 640 MiB `Mathlib.CategoryTheory`** and **100% of 1.005 GiB `Mathlib.Topology.MetricSpace.Basic`**!
6. **Hand-Written `x86_64` Assembly Opportunity Lab Round 2: Core Kernel Hot Paths (`x86_64/gold_lab2.s`, `x86_64/bench_gold_lab2.py`, `design/kernel_asm_opportunities.md`)**:
   - Hand-write optimal Gold-Standard `x86_64` assembly for the **4 core kernel hot paths** dominating 1.0 GiB Mathlib:
     1. `expr_mk_app` hash-consing (L1 transient pool / prefetch / fingerprint probe vs. 128 MiB DRAM HT)
     2. `r2_inst_rev_closed` DAG substitution (register-resident worklist + L1 direct-mapped cache)
     3. `whnf` / `is_def_eq` spine unwinding & head dispatch (jump table + zero-stack fast path)
     4. SSE2/AVX2 vectorized NDJSON scanner (`ie`/`in` + `"app"`/`"lam"` vs. 8-byte SWAR)
   - Benchmark against current `lean-asm-wasm2c` & `lean-asm-x86` and write the ranked Wave 15 **Kernel-Speed Opportunity Roadmap** in `design/kernel_asm_opportunities.md`.

## Parallel Tracks (100% Disjoint File Ownership)

| Track | Files Owned | Done Criteria |
| :--- | :--- | :--- |
| **Track 1** | `verify/*`, `Makefile` (`verify` target) | Lean 4 Wasm decoder + semantics mechanically tied to `build/lean_kernel_wasi.wasm`; 3+ end-to-end verified kernel functions; **`lean-asm` self-checks `verify` proof export**; coverage & TCB reported. |
| **Track 2** | `wat/02_reduce.wat`, `03_checker.wat`, `04_io.wat`, `07_nbe.wat`, `08_vm.wat` | `-1,000+` LOC & smaller `.wasm` via dead-code pruning & simplification; 28/28 arena; zero speed regressions. |
| **Track 3** | `wat/01_core.wat`, `05_ndjson.wat`, `09_par.wat`, `native/wasi_shim.c` | Cut `expr_mk_app` DRAM misses & Phase 2 overhead; beat `nano-lean 4t` on `Std.Data.HashMap` (`< 4.0 s`) & push Mathlib toward `nano-lean 4t`; 28/28 arena & 1.0 GiB `MetricSpace.Basic` PASS. |
| **Track 4** | `x86_64/05_jit.s`, `x86_64/bench_jit.py`, `tests/bench_compute.lean`, `harness/gen_compute_ndjson.py` | Implement branchless `Bool.rec`/`Nat.ble`, Barrett constant-mod, and 256-bit 4-limb `Nat` in `05_jit.s`; all unit tests PASS; ABI-compatible with `02_reduce.s`. |
| **Track 5** | `x86_64/00_runtime.s`..`04_ndjson.s`, `x86_64/Makefile`, `x86_64/test_x86.py` | Live `jit_try_listrec` (`ComputeBenchHard` `< 25 ms`); **100% PASS** on 640 MiB `Mathlib.CategoryTheory` & 1.0 GiB `Mathlib.Topology.MetricSpace.Basic` in `x86_64/build/lean-asm-x86`; 28/28 arena at `-j 1` & `-j 4`. |
| **Track 6** | `x86_64/gold_lab2.s`, `x86_64/bench_gold_lab2.py`, `design/kernel_asm_opportunities.md` | 4 hand-written Gold-Standard `x86_64` core kernel hot-path benchmarks verified equivalent + ranked Wave 15 Kernel-Speed Opportunity Roadmap. |
