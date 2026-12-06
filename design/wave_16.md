# Wave 16 — Design

## Goals
1. **Clean Sweep Over Rust `nano-lean 4t` on ALL 5 Massive Corpora (`native/wasi_shim.c`, `wat/09_par.wat`, `Makefile`)**:
   - Ship Wave 15 Lab's #1 STRONG GO: **Multi-Threaded SSE2 Phase 1 NDJSON Chunk Pre-Parsing** (`7.20 GB/s`) + fast merge in `native/wasi_shim.c`.
   - Targets (`-j 4` / `-j 8`):
     - `Init.ndjson` (332 MiB): **`< 3.5 s`** (vs `nl 4t` `5.99 s`)
     - `Std.Data.HashMap.ndjson` (360 MiB): **`< 3.2 s`** (vs `nl 4t` `4.02 s`)
     - `Mathlib.Algebra.Group.Defs.ndjson` (489 MiB): **`< 4.2 s`** (beats `nl 4t` `4.46 s`!)
     - `Mathlib.CategoryTheory.Category.Basic.ndjson` (640 MiB): **`< 5.5 s`** (beats `nl 4t` `6.06 s`!)
     - **1.005 GiB `Mathlib.Topology.MetricSpace.Basic.ndjson`**: **`< 8.5 s`** (beats `nl 4t` `10.16 s`!)
2. **Native Wasm `v128` SIMD in `wat/` (`wat/01_core.wat`, `wat/05_ndjson.wat`, `native/simde/wasm/simd128.h`)**:
   - Add ~55-line SSE2 `native/simde/wasm/simd128.h` shim so `wasm2c + gcc -O3 -march=native` compiles Wasm SIMD128 to native SSE2 with zero external dependencies.
   - Add **16-byte `v128` NDJSON scanning** (`i8x16.eq`/`i8x16.bitmask`) in `wat/05_ndjson.wat` and **4-way `i32x4.eq` fingerprint HT probing** in `wat/01_core.wat` — accelerating both portable **Wasmtime AOT** and **`lean-asm-wasm2c`**.
3. **Track 3A — Automated Verified Wasm Symbolic Executor (`verify/Wasm/SymExec.lean`, `verify/extract_all.py`, `verify/Generated/AllKernelBytes.lean`, `verify/Proofs/AutoMemSafe.lean`)**:
   - Build a **verified symbolic-execution / abstract-interpretation memory-safety & canary-preservation checker** in Lean 4, proved **sound once** against `Wasm/Eval.lean` (0 `sorry`, 0 custom axioms).
   - Run it mechanically across `build/lean_kernel_wasi.wasm` to **automatically prove memory safety & canary preservation for 75–120+ real kernel functions** (`25%+` of all functions, `10–15%+` of all bytecode!) in one shot.
4. **Track 3B — Deep Mathematical Soundness Proofs (`verify/Proofs/LevelOrder.lean`, `verify/Proofs/ParAcyclicity.lean`)**:
   - Prove deep inductive/mathematical specs against real extracted bytecode from `build/lean_kernel_wasi.wasm` (0 `sorry`, 0 custom axioms):
     - **`$level_is_geq` / `$level_is_eq` soundness** against `MathLevel` (including `Succ(max)` distribution & reflexivity),
     - **`$par_expr_decls_lt` parallel acyclicity soundness** (proving our `-j N` parallel checker can never accept a forward or circular declaration reference!).
5. **Make 61 KiB Pure `x86_64` Assembly Beat `nano-lean 4t` (`5.99 s`) on Full `Init` (`x86_64/00..04`, `x86_64/Makefile`, `x86_64/test_x86.py`)**:
   - Port **bidirectional `chk_verify_decl_pair`** + **parallel SSE2 Phase 1 chunk pre-parsing (`gold_lab3.s`)** directly into our zero-libc `x86_64` kernel.
   - Targets (`x86_64` `-j 8`): Full 332 MiB `Init.ndjson` **`< 5.9 s`** (beating Rust `nano-lean 4t` `5.99 s` in pure 60 KiB hand-written `x86_64` assembly!) and **1.0 GiB `MetricSpace.Basic` `< 15 s`**!
6. **Simplification + 1.5–2.0 GiB Mathlib Frontier (`wat/02_reduce.wat`, `wat/03_checker.wat`, `harness/bench_big_corpora.py`, `harness/bench_pure_wasm.py`)**:
   - Trim `wat/*.wat` under **21,000 LOC** (`.wasm < 113 KiB`) with zero speed regressions.
   - Export a **~1.5–2.0 GiB real Mathlib stress corpus** into gitignored `corpora/`, collect `nanoda` + `nano-lean` 1t/4t baselines, and wire it into `harness/bench_big_corpora.py`.

## Parallel Tracks (100% Disjoint File Ownership)

| Track | Files Owned | Done Criteria |
| :--- | :--- | :--- |
| **Track 1** | `native/wasi_shim.c`, `wat/09_par.wat`, `Makefile` | Multi-threaded SSE2 Phase 1 NDJSON pre-parsing; beat `nano-lean 4t` across all 5 massive corpora up to **1.0 GiB `MetricSpace.Basic` (`< 8.5 s`)**; 28/28 arena; add `-Inative` to `Makefile` `cc` flags. |
| **Track 2** | `wat/01_core.wat`, `wat/05_ndjson.wat`, `native/simde/wasm/simd128.h` | Native Wasm `v128` SIMD NDJSON scan + 4-way `i32x4.eq` HT probe compiling cleanly in both `wasmtime` and `wasm2c`; measurable speedup on Wasm AOT & `wasm2c`; 28/28 arena. |
| **Track 3A** | `verify/Wasm/SymExec.lean`, `verify/extract_all.py`, `verify/Generated/AllKernelBytes.lean`, `verify/Proofs/AutoMemSafe.lean` | Soundness-proved Wasm symbolic executor in Lean 4 automatically verifying **75–120+ real kernel functions (~25%+ funcs, ~10–15%+ bytecode)** with 0 `sorry`, 0 custom axioms. |
| **Track 3B** | `verify/Proofs/LevelOrder.lean`, `verify/Proofs/ParAcyclicity.lean`, `verify/Generated/DeepKernelBytes.lean` | Deep proofs of `$level_is_geq`/`$level_is_eq` soundness & `$par_expr_decls_lt` parallel acyclicity soundness on real extracted bytecode, 0 `sorry`, 0 custom axioms. |
| **Track 4** | `x86_64/00_runtime.s`..`04_ndjson.s`, `x86_64/Makefile`, `x86_64/test_x86.py` | Bidirectional decl checking + parallel SSE2 Phase 1 in `x86_64/`; beat `nano-lean 4t` (`5.99 s`) on Full `Init` & `< 15 s` on 1.0 GiB `MetricSpace.Basic`; 28/28 arena. |
| **Track 5** | `wat/02_reduce.wat`, `wat/03_checker.wat`, `harness/bench_big_corpora.py`, `harness/bench_pure_wasm.py` | Push `wat/*.wat` `< 21,000 LOC` (`.wasm < 113 KiB`), zero speed regressions; export 1.5–2.0 GiB Mathlib corpus + collect reference baselines. |
