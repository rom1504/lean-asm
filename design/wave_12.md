# Wave 12 — Design

## Goals
1. **Crush the Amdahl Slow-Decl Tail & Beat `nano-lean 4t` (`5.99 s`) on Full 332 MiB `Init.ndjson` (`wat/02_reduce.wat`, `wat/03_checker.wat`, `wat/09_par.wat`)**:
   - Wave 11 profiling revealed that `-j 4` / `-j 8` is Amdahl-bounded by single declarations: `decl=30878` takes `6.37 s` alone in `Init.ndjson` (out of `8.02 s` total), and `decl=49817` takes `6.78 s` alone in `Mathlib.Algebra.Group.Defs.ndjson` (out of `10.09 s` total).
   - Diagnose the top-5 slowest declarations across `Init.ndjson`, `Mathlib.Algebra.Group.Defs.ndjson`, and `Mathlib.CategoryTheory.Category.Basic.ndjson`, fix the underlying reduction/`is_def_eq`/cache bottlenecks, and target:
     - Full 332 MiB `Init.ndjson`: **`< 5.5 s` at `-j 4` / `-j 8` (beating Rust `nano-lean 4t` `5.99 s`!)**
     - `Mathlib.Algebra.Group.Defs.ndjson` (489 MiB): **`< 6.0 s` at `-j 4` / `-j 8`**
     - `Mathlib.CategoryTheory.Category.Basic.ndjson` (640 MiB): **`< 8.5 s` at `-j 4` / `-j 8`**
2. **Simplification & Dead-Code Cleanup (`wat/00_header.wat`, `wat/01_core.wat`, `wat/05_ndjson.wat`)**:
   - Audit and remove genuinely dead/unreachable/superseded code (such as the unreachable iterative Work-Stack-A fallback sitting after `return` in `$expr_subst_levels`, unused Wave 1–6 helpers, dead branches, redundant cache/reclaim paths) without changing any public behavior or breaking any test.
   - Measure exact before/after LOC, `.wasm` size, and `lean-asm-wasm2c` size + speed (`28/28` arena + `Init.Prelude` + `Init.Core` + `Init.ndjson` + `Mathlib.CategoryTheory`).
3. **Scale `x86_64/build/lean-asm-x86` to 100% Full 332 MiB `Init.ndjson` (`x86_64/*`)**:
   - Currently passes 31,975 / 58,546 decls (~62% of full `Init.ndjson`) with 0 errors before hitting a slow-decl tail in `BitVec`/`Int`/`Array`.
   - Profile and fix the remaining slow-decl tail (and prune any dead code in `x86_64/`) so our ~49 KiB zero-libc hand-written `x86_64` assembly kernel achieves **100% PASS on full 332 MiB `Init.ndjson`**, while preserving **28/28 `lean-kernel-arena`** and live `PROT_EXEC` JIT wins on `ComputeBenchHard`.
4. **Larger (~1 GiB) Mathlib Stress Corpus & Size/LOC Scorecard (`harness/*`, `tests/*`)**:
   - Export a larger real Mathlib module (`~900 MiB–1.2 GiB`, e.g. `Mathlib.RingTheory.*` or `Mathlib.Analysis.*` or `Mathlib.Algebra.Ring.Defs` / `Mathlib.Topology.*`) from `corpora/mathlib4`, collect exact `nanoda` and `nano-lean` (`-j 1` / `-j 4`) reference baselines, and add LOC / binary-size tracking to `harness/bench_big_corpora.py`.

## Parallel Tracks (100% Disjoint File Ownership)

| Track | Files Owned | Goal & Done Criteria |
| :--- | :--- | :--- |
| **Track 1** | `wat/02_reduce.wat`, `wat/03_checker.wat`, `wat/09_par.wat` | Diagnose & crush `decl=30878` (`Init`), `decl=49817` (`Mathlib.Algebra.Group.Defs`), and top-5 slow decls in `Mathlib.CategoryTheory`; beat `nano-lean 4t` (`5.99 s`) on full `Init.ndjson`; 28/28 `lean-kernel-arena` at `-j 1` and `-j 4`. |
| **Track 2** | `wat/00_header.wat`, `wat/01_core.wat`, `wat/05_ndjson.wat` | Prune dead/unreachable/superseded code and simplify hot helpers in `00_header`, `01_core`, and `05_ndjson` without breaking any exported function used by `02..09`; verify 28/28 arena + all 4 massive corpora + measurable LOC & `.wasm` size reduction. |
| **Track 3** | `x86_64/*` | Push `x86_64/build/lean-asm-x86` from 31,975 decls to **100% PASS (58,543 / 58,543) on full 332 MiB `Init.ndjson`**, keeping 28/28 `lean-kernel-arena`, 24/24 `bench_jit.py`, and live JIT speedups on `ComputeBenchHard`. |
| **Track 4** | `harness/*`, `tests/*` | Export a `~900 MiB–1.2 GiB` Mathlib stress corpus (gitignored in `corpora/`), measure `nanoda` + `nano-lean` 1t/4t baselines on it, and add LOC + binary-size + speed summary reporting to `harness/bench_big_corpora.py`. |
