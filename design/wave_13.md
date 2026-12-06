# Wave 13 — Design

## Goals
1. **Unblock 1.0 GiB `Mathlib.Topology.MetricSpace.Basic.ndjson` (241,401 decls, 16.95M exprs)** (`wat/00_header.wat`, `01_core.wat`, `05_ndjson.wat`):
   - Raise our `16,777,216` (`16.77M`) Expr arena cap (and any Name/Level/Decl/NDJSON-index table caps if needed) without breaking any memory offset used by `wat/02..09`, so `corpora/Mathlib.Topology.MetricSpace.Basic.ndjson` passes **100% (`OK 241401`)**.
   - Speed up Phase 1 sequential NDJSON ingestion (`2.1–4.2 s` on `Std`/`Mathlib`).
2. **Race Rust `nano-lean 4t` on `Std.Data.HashMap` & Mathlib** (`wat/02_reduce.wat`, `03_checker.wat`, `09_par.wat`, `native/wasi_shim.c`):
   - Close the remaining `1.4–1.8×` gap to `nano-lean 4t` on:
     - `Std.Data.HashMap.ndjson` (`5.66 s` → `< 4.5 s` vs `nl 4t` `4.02 s`)
     - `Mathlib.Algebra.Group.Defs.ndjson` (`7.68 s` → `< 5.5 s` vs `nl 4t` `4.46 s`)
     - `Mathlib.CategoryTheory.Category.Basic.ndjson` (`10.90 s` → `< 7.5 s` vs `nl 4t` `6.06 s`)
3. **Next-Gen Lean-to-`x86_64` Live `PROT_EXEC` JIT Compiler** (`x86_64/05_jit.s`, `x86_64/bench_jit.py`, `tests/bench_compute.lean`, `harness/gen_compute_ndjson.py`):
   - Add a **cross-declaration compiled-code cache** (avoid recompiling the same recursor/motive/step across calls), plus expand JIT codegen to cover **multi-arg `Nat.rec`, `BitVec`/`mod`/bitwise loops, and `List.rec`/`foldl`**, keeping the existing `jit_try_natrec` / `jit_try_proj` / `jit_try_beta` ABI 100% compatible with `x86_64/02_reduce.s`.
   - Benchmark on `ComputeBenchHard` (and new reflection tests) targeting **`5–10×+` over `nano-lean`**.
4. **Zero-Libc `fork()` `-j 4` Parallelism & Mathlib Scale-Up for `x86_64/`** (`x86_64/00_runtime.s`..`04_ndjson.s`, `x86_64/Makefile`, `x86_64/test_x86.py`):
   - Add zero-libc Linux `fork()` (`syscall 57`) + shared `MAP_SHARED|MAP_ANONYMOUS` atomic work-stealing (`-j N`) to `x86_64/build/lean-asm-x86` (cutting `Init.ndjson` from `41.1 s` → `~15 s`!) with **28/28 `lean-kernel-arena`** under `-j 1` and `-j 4`.
   - Push `x86_64/build/lean-asm-x86` to **100% PASS on 489 MiB `Mathlib.Algebra.Group.Defs.ndjson` (119,096 decls)**!
5. **Gold-Standard Hand-Written `x86_64` AOT/JIT Opportunity Lab** (`x86_64/gold_lab.s`, `x86_64/bench_gold_lab.py`, `design/jit_opportunities.md`):
   - Profile real hot reduction patterns from `Init`, `Std.Data.HashMap`, `Mathlib`, and `ComputeBenchHard`.
   - Hand-write optimal **Gold-Standard `x86_64` assembly** for 4–5 real Lean reduction families (`BitVec`/modular `mulx`/`adc`, unboxed `List`/`Array` `map`/`foldl`/`reverse`, `Decidable`/`casesOn` branchless state machine, higher-order register-passed closures, and a real extracted `Init`/`Mathlib` hot reduction).
   - Benchmark 4 tiers (`$whnf` vs. `nano-lean` vs. current JIT `05_jit.s` vs. **Hand-Written Gold `x86_64`**) and produce a ranked **Compiler Opportunity Roadmap** in `design/jit_opportunities.md`.

## Parallel Tracks (100% Disjoint File Ownership)

| Track | Files Owned | Done Criteria |
| :--- | :--- | :--- |
| **Track 1** | `wat/00_header.wat`, `wat/01_core.wat`, `wat/05_ndjson.wat` | **100% PASS** on 1,005.6 MiB `Mathlib.Topology.MetricSpace.Basic.ndjson` (241,401 decls) + faster Phase 1 ingestion + 28/28 `lean-kernel-arena` (zero broken offsets in `02..09`). |
| **Track 2** | `wat/02_reduce.wat`, `wat/03_checker.wat`, `wat/09_par.wat`, `native/wasi_shim.c` | Cut `-j 4` / `-j 8` times on `Std.Data.HashMap`, `Mathlib.Algebra.Group.Defs`, and `Mathlib.CategoryTheory` toward `nano-lean 4t`; 28/28 arena at `-j 1` and `-j 4`. |
| **Track 3** | `x86_64/05_jit.s`, `x86_64/bench_jit.py`, `tests/bench_compute.lean`, `harness/gen_compute_ndjson.py` | Cross-decl JIT cache + expanded `Nat.rec`/`BitVec`/`List` JIT codegen, 100% ABI-compatible with `02_reduce.s`, all unit tests + `ComputeBenchHard` PASS with higher JIT hit count & speedup. |
| **Track 4** | `x86_64/00_runtime.s`, `01_core.s`, `02_reduce.s`, `03_checker.s`, `04_ndjson.s`, `x86_64/Makefile`, `x86_64/test_x86.py` | Zero-libc `-j 4` `fork()` parallelism in `x86_64/` (`Init.ndjson` `< 20 s` at `-j 4`), **100% PASS on 489 MiB `Mathlib.Algebra.Group.Defs`**, 28/28 arena at `-j 1` and `-j 4`. |
| **Track 5** | `x86_64/gold_lab.s`, `x86_64/bench_gold_lab.py`, `design/jit_opportunities.md` | 4–5 hand-written Gold-Standard `x86_64` kernels for real Lean reduction patterns, verified numerically equivalent, 4-tier benchmarked, with ranked opportunity roadmap in `design/jit_opportunities.md`. |
