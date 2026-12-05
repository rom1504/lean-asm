# Wave 11 — Design

## Goals
1. **Unblock 640 MiB `Mathlib.CategoryTheory.Category.Basic.ndjson` & Crush 1t Speed (`wat/`)**:
   - Diagnose and fix `ERR 1` at `23.76 s` on `corpora/Mathlib.CategoryTheory.Category.Basic.ndjson` (640 MiB) → **100% PASS**.
   - Profile where `26.63 s` (`Init.ndjson`) and `38.78 s` (`Mathlib.Algebra.Group.Defs.ndjson`) are spent (NDJSON parse, hash-consing, `infer_type`, `is_def_eq`, `$expr_reclaim`) and cut single-threaded `lean-asm-wasm2c` time toward **`< 12–15 s` on `Init`** and **`< 20 s` on `Mathlib.Algebra.Group.Defs`**.
2. **True Multi-Core `-j 4` / `-j 8` Scaling on Mathlib (`wat/09_par.wat`, `native/wasi_shim.c`, `Makefile`)**:
   - Diagnose why `-j 4` gave `1.25×` on `Init` (`26.63 s → 21.29 s`) and `1.00×` on `Mathlib.Algebra.Group.Defs` (`38.78 s → 38.83 s`).
   - Parallelize **`def` body checking** (in addition to `thm` proofs, while preserving strict soundness/dependency order) and reduce COW/ingest/chunking overhead to achieve **`≥ 2.2–3.0×` speedup at `-j 4`** on both `Init` and `Mathlib.Algebra.Group.Defs` with **28/28 `lean-kernel-arena`** intact.
3. **Live `x86_64` JIT Integration & Scale-Up (`x86_64/`)**:
   - Wire `x86_64/05_jit.s` (`PROT_EXEC` Lean-to-`x86_64` JIT) **live** into `x86_64/02_reduce.s` (with clean budget/fallback guards so 28/28 `lean-kernel-arena` and `Init.Prelude`/`Init.Core` remain 100% PASS).
   - Scale the standalone 37 KiB `x86_64/build/lean-asm-x86` kernel toward full 332 MiB `Init.ndjson` (dynamic arena/hash sizing + missing Lean 4.24+ features if any) and benchmark `lean-asm-x86` live JIT on `ComputeBench`.
4. **Hard ComputeBench & 5-Engine Mathlib Benchmark Suite (`harness/`, `tests/`)**:
   - Expand `ComputeBench` with harder real `Nat.rec` / `BitVec` / closed-beta `rfl` proofs (`ComputeBenchHard.ndjson`) that clearly measure live JIT vs. Bytecode VM vs. Rust `nano-lean` & `nanoda`.
   - Benchmark reference engines (`nano-lean` 1t/4t, `nanoda`) on `Mathlib.CategoryTheory.Category.Basic.ndjson` and upgrade `harness/bench_pure_wasm.py` to report the full Wave 11 5-engine matrix including big corpora and compute-stress proofs.

## Parallel Tracks (100% Disjoint File Ownership)

| Track | Files Owned | Goal & Done Criteria |
| :--- | :--- | :--- |
| **Track 1** | `wat/00_header.wat`, `wat/01_core.wat`, `wat/02_reduce.wat`, `wat/03_checker.wat`, `wat/05_ndjson.wat` | 100% PASS on 640 MiB `Mathlib.CategoryTheory.Category.Basic.ndjson`; profile & cut 1t `Init.ndjson` (`26.63 s` → `< 15 s`) and `Mathlib.Algebra.Group.Defs` (`38.78 s` → `< 22 s`); 28/28 `lean-kernel-arena`. |
| **Track 2** | `wat/09_par.wat`, `native/wasi_shim.c`, `Makefile` | Parallelize `def` value-checking + optimize `-j N` COW/chunking/parse overhead; achieve `> 2×` speedup at `-j 4` on `Init.ndjson` and `Mathlib.Algebra.Group.Defs`; 28/28 `lean-kernel-arena` at `-j 4`. |
| **Track 3** | `x86_64/*` | Wire `x86_64/05_jit.s` live into `x86_64/02_reduce.s` (28/28 `lean-kernel-arena` + `Init.Prelude` + `Init.Core` + `ComputeBench` PASS) and push `x86_64/build/lean-asm-x86` to full 332 MiB `Init.ndjson`. |
| **Track 4** | `harness/*`, `tests/*` | Add `ComputeBenchHard.ndjson` (heavy `rfl`/compute proofs), benchmark `nano-lean` 1t/4t & `nanoda` on `Mathlib.CategoryTheory.Category.Basic.ndjson`, and update `harness/bench_pure_wasm.py` for the full Wave 11 scorecard. |
