# Wave 18 Design: Vertical End-to-End Soundness, Mandatory Gate, 1.96 GB Mathlib Sweep, Simplification & Asm Lab 4

**Base commit**: `f1cbf8c` (Wave 17 complete)

## Strategic Goals
1. **Vertical End-to-End Soundness Over Horizontal Coverage**: Define the actual top-level soundness theorem in Lean against a single canonical mathematical typing judgment (`verify/Spec/TypeTheory.lean`, Lean4Lean-style) and discharge a nontrivial vertical slice (**Fragment F1**) end-to-end from real Wasm bytecode over `ByteMem` with zero unproven callee or representation hypotheses.
2. **Verification Hygiene & Mandatory Integration Gate**: Eliminate legacy `Mem` completely (migrate all proofs to `ByteMem`), unify all bytecode extractors onto ONE `WASM_SHA256`-verified generator, discharge `LevelOrderEnv` & `ParEnv` callee hypotheses, track obligations strictly with binary status (`verify/OBLIGATIONS.md`), and enforce `make gate` on the **final merged executable**.
3. **Speed Clean Sweep Through 1.96 GB Mathlib**: Beat Rust `nano-lean 4t` on both `1.50 GB Mathlib.Analysis.Calculus.Deriv` (`< 12.5 s` vs `13.00 s`) and `1.96 GB Mathlib.MeasureTheory.Bochner` (`< 14.5 s` vs `14.87 s`), and fix `x86_64` `ERR 3` on `1.96 GB Bochner.Basic`.
4. **Simplification & TCB Reduction**: Reduce LOC, dead paths, and verification surface across `wat/`, `native/wasi_shim.c`, and `x86_64/` while preserving speed and 28/28 conformance.
5. **Hand-Written Assembly Opportunity Lab (Round 4)**: Benchmark fresh `x86_64` assembly techniques targeting 1.5–2.0 GB Mathlib & pure `x86_64` hot paths (`x86_64/gold_lab4.s` + `design/wave18_opportunities.md`) with GO/NO-GO verdicts for Wave 19.

## Parallel Tracks
- **Track 1 (`verify/` Foundation, Hygiene & Gate)**: Delete legacy `Mem`, migrate all legacy proofs to `ByteMem`, unify all extractors into one `WASM_SHA256`-checked generator, discharge `LevelOrderEnv`/`ParEnv` callee hypotheses, author `verify/OBLIGATIONS.md`, and add `make gate`.
- **Track 2 (`verify/` Vertical End-to-End Soundness Slice v1)**: Author canonical `verify/Spec/TypeTheory.lean` (unifying `ExprCore.MathExpr` into `VExpr`), state `kernel_decl_sound`, and discharge Fragment F1 (`ByteMem` → `ArenaInv` → `Level` → `Expr` → `infer_type` on `Sort`/`Const`/`Pi` → `Axiom` acceptance ⇒ `ValidDecl`) end-to-end on real Wasm bytecode.
- **Track 3 (`wat/` + `native/` Speed)**: Beat `nano-lean 4t` on `1.50 GB Deriv` (`< 12.5 s`) and `1.96 GB Bochner` (`< 14.5 s`).
- **Track 4 (`x86_64/` Bochner Unblock & Speed)**: Fix `ERR 3` on `1.96 GB Bochner.Basic` and accelerate `1.50 GB Deriv` (`< 14 s`).
- **Track 5 (Simplification & TCB Reduction)**: Trim redundant/dead code and simplify `wat/`, `native/wasi_shim.c`, and `x86_64/` to shrink TCB and ease future verification.
- **Track 6 (Hand-Written `x86_64` Assembly Opportunity Lab 4)**: Build & benchmark `x86_64/gold_lab4.s` and write `design/wave18_opportunities.md`.

## Mandatory Final Merge Gate (Coordinator)
After merging all tracks into `main`:
1. Rebuild `build/lean_kernel.wasm`, `build/lean-asm-wasm2c`, and `build/lean-asm-x86`.
2. Re-run the unified extractor on the final merged `build/lean_kernel.wasm`.
3. Require `make gate` (`WASM_SHA256` exact match + `0 sorry` + `lake build` PASS + `28/28` `lean-kernel-arena` + `6/6` 5-way differential) to pass on the **final merged executable**.
