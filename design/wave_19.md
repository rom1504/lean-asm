# Wave 19 Design: Spec Adequacy Audit, Real Entry-Point Vertical Soundness F2, 1.96 GB Sweep, x86_64 Lab-4 Port, Simplification & Asm Lab 5

**Base commit**: `04adfca` (Wave 18 complete)

## Review-Driven Verification Mandates
1. **Audit & Fix `verify/Spec/TypeTheory.lean` against Lean4Lean**: Fix `instantiate1` argument order (and audit every rule in `IsDefEq`, `HasType`, `ValidDecl`, `ValidEnv`), add concrete semantic regression tests and metatheoretic lemmas (`verify/Spec/SpecTests.lean`).
2. **Real Acceptance Entry Point + Init-to-Preservation**: Connect the **actual Wasm declaration-acceptance entry point** (`$check_decl` / `$check_axiom` / `$check_def` / `$check_thm`) to `Spec.ValidDecl` / `Spec.ValidEnv`, establish `ArenaValid` from initialization (`$kernel_init`), and prove preservation across acceptance.
3. **Beyond Cache-Hit-Only & Parameter-Free Paths**: Prove arena-allocation / cache-miss preservation (`$level_intern` miss, `$expr_mk_*` allocation, nontrivial `$expr_subst_levels`) and discharge `L0` (`$level_mk_succ`, `$level_normalize`).
4. **Strengthen `make gate`**: Build all tested executables (`wasi`, `aot`, `native`, `x86`), automatically enforce the strict axiom allowlist (`{propext, Classical.choice, Quot.sound}` only), and track **Specification Adequacy** separately from **Implementation Soundness** in `verify/OBLIGATIONS.md`.

## 6 Parallel Tracks
- **Track 1 (`verify/` Spec Audit, `Init→ArenaValid`, Miss/Alloc Paths, `L0` & Strengthened `make gate`)**: Fix `Spec/TypeTheory.lean`, add `Spec/SpecTests.lean`, prove `Init→ArenaValid`, prove cache-miss/allocation paths + close `L0`, add automatic axiom-allowlist enforcement + full-binary build to `make gate`, and split `verify/OBLIGATIONS.md` into Specification Adequacy vs Implementation Soundness.
- **Track 2 (`verify/` Vertical Soundness F2 — Actual Entry Point + `Lam`/`Pi`/`App`/`Beta` + `Def`/`Thm`)**: Connect actual Wasm declaration-acceptance entry point to `Spec.ValidDecl`/`ValidEnv` for Fragment F2 (`Lam`, `ForallE`, `App`, beta-reduction via `$whnf`/`$expr_instantiate1`, `$is_def_eq`, `Axiom`/`Def`/`Thm`), preserving `ArenaValid` with zero unproven callees.
- **Track 3 (`wat/` + `native/wasi_shim.c` Speed)**: 100% clean sweep over `nano-lean 4t` through `1.96 GB Bochner` (`< 13.5 s`), `1.50 GB Deriv` (`< 9.5 s`), SSSE3 decimal parser + batched `prefetcht0`, and 2.5+ GB Mathlib frontier check.
- **Track 4 (`x86_64/` Speed)**: Port Track 3's W18 wins (`max_fvar`, `lctx_gen[id]`, `len>=4` `LSUBST_CACHE`, iterative right-to-left `is_def_eq_spine`) + Lab 4's 3 GO wins (branchless `cmov` 2-way caches, hot-tag peeled dispatch, SSSE3 decimal parser + batched `prefetcht0`). Target: `Deriv < 12.5 s`, `Bochner < 17.0 s`, `MetricSpace < 7.8 s`, `Init < 2.7 s`.
- **Track 5 (Simplification & TCB Reduction)**: Cut `-800 to -1,200 LOC` across `wat/`, `native/wasi_shim.c`, and `x86_64/` in cleanly separated commits while preserving speed and 28/28 conformance.
- **Track 6 (Hand-Written `x86_64` Assembly Opportunity Lab 5)**: Build `x86_64/gold_lab5.s` + `design/wave19_opportunities.md` testing `clone(CLONE_VM)` threads vs `fork()` COW, `SSE4.2 crc32q` + `SSE2` 32B structural equality, 24B/16B hot-cold `Expr` layout, and JIT expansion for Init/Mathlib hot reductions.

## Mandatory Final Merge Gate
After merging all 6 tracks into `main`, freeze the final executables, re-run unified `verify/extract_all.py`, and require strengthened **`make gate`** (builds all executables + `check_sync.py` + `0 sorry` + `lake build` + automatic axiom allowlist + `28/28` arena + `6/6` differential) to pass on the exact merged binary.
