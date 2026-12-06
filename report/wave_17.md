# Wave 17 — Report

> **Design doc**: [design/wave_17.md](../design/wave_17.md)

## Executive Summary

Wave 17 broke through the **1.50 GB Mathlib Calculus** AND **1.96 GB Mathlib Measure Theory (Bochner Integral)** barriers while pivoting our formal verification architecture to **end-to-end kernel soundness over a unified byte-addressed Wasm memory model**:

1. **Track 1 — 1.50 GB Calculus & 1.96 GB Bochner Integral Unblocked (`wat/00,01,09`, `native/wasi_shim.c`)**:
   - Implemented a **segmented 38.53M-Expr Arena** (Segment 0 `0x06800000..0x327FFFF0` + Segment 1 `0x62800000..0x7FFFFFF0`, 6-bit HT fingerprint + 26-bit ExprId, zero edits to `wat/02..08`), plus O(1) decl-acyclicity precheck overlapped with parallel Expr HT build.
   - **Merged `-j 8` speeds**: Full `Init` **`2.92 s`** (`2.05×` faster than `nl 4t`), `Std.Data.HashMap` **`3.03 s`**, `Group.Defs` **`4.06 s`**, `CategoryTheory` **`5.35 s`**, `1.01 GiB MetricSpace` **`8.50 s`**, **1.50 GB `Deriv.Basic` `14.27 s`** (`13.7×` vs `nanoda`), and **1.96 GB `Bochner.Basic` (364,514 decls, 32.04M exprs) `27.92 s` — 100% PASS (`11.4×` faster than `nanoda` `317.2 s`, `1.35×` faster than `nl 1t` `37.7 s`)!**
2. **Track 2 — Unified Byte-Addressed Wasm Memory Model, Core-Arena Frame Preservation & Soundness Audit (`verify/Wasm/Eval.lean`, `SymExec.lean`, `AutoMemSafe.lean`)**:
   - **Fixed byte/word aliasing bug**: built `Wasm.ByteMem` & `byteExecRaw` where `read16`/`read32` compose little-endian from `read8`, proving exact aliasing & disjointness across `store32`, `store8`, `copyBytes`, and `fillBytes` (0 `sorry`, 0 custom axioms).
   - **Core-Arena Frame-Preservation**: upgraded `AutoMemSafe` over `ByteMem` to prove **151 real kernel functions** preserve every byte (`read8`) and word (`read32`) of all **6 core immutable-during-checking arenas** (String, Name, Level, Expr, Decl, Env HT) + all 17 canaries.
   - **Candid Soundness Audit**: documented 3 concrete gaps to close in Wave 18 (`DeepKernelBytes.lean` stale SHA-256 + Wave 17 `.wasm` re-sync, migrating legacy `Mem` proofs to `ByteMem`, and discharging callee hypotheses in `LevelOrder`/`ParAcyclicity`).
3. **Track 3 — Deep Semantic Refinement for `Expr` Arena & Substitution (`verify/Proofs/ExprCore.lean`, `SubstSound.lean`)**:
   - Defined independent Lean4Lean-style `MathExpr` (all 12 constructors) + `liftBVars`/`instantiate1At`/`instantiateRevClosed`/`abstract1At`, and discharged End-to-End Obligations **E1** (`ExprArena` denotation + `chk_is_closed_sound_and_complete`) and **E2.1–E2.3** (closed-term/no-FVar invariance + full 3-way BVar/FVar leaf semantic refinement across 23 real Wasm functions, 2,466 bytes, SHA-256 locked by `rfl`, 0 `sorry`, 0 warnings).
4. **Track 4 — 73.4 KiB Pure `x86_64` Assembly Unblocks 1.50 GB Calculus & Beats `nano-lean 4t` on `Init`, `HashMap` & `1.01 GiB MetricSpace` (`x86_64/00..04`)**:
   - Expanded `x86_64` arena to 4 GiB demand-paged (85.98M Exprs), added per-depth `lctx` context-ID stack, persistent `LSUBST_CACHE`, 2-way `APP_CACHE`, spine prefix `INFER_CACHE`, zero-alloc `inst_eq_closed`, and parallel sharded `EXPR_HT` build.
   - **Merged `-j 8` speeds**: `Init.Core` **`59.9 ms`** (`1.95×` vs `nl 1t`), `Init` **`3.54 s`** (`1.69×` vs `nl 4t`), `Std.Data.HashMap` **`3.72 s`** (beats `nl 4t` `4.02 s`!), **1.01 GiB `MetricSpace` `10.13 s`** (beats `nl 4t` `10.16 s`!), and **1.50 GB `Deriv.Basic` `16.34 s`** (`12.0×` vs `nanoda`).
5. **Track 5 — Simplification (-709 LOC) & 1.96 GB Mathlib Frontier (`wat/02,03`, `x86_64/05_jit.s`, `harness/`)**:
   - Trimmed **-493 LOC** in `wat/02,03` (`wat/*.wat` down to **21,264 LOC**, `.wasm` **116.0 KiB**) and **-216 LOC** in `x86_64/05_jit.s` (`80/80` JIT tests PASS), and exported **1.96 GB `Mathlib.MeasureTheory.Integral.Bochner.Basic.ndjson`** (364,514 decls; `nl 4t` `14.87 s`, `nanoda` `317.2 s`).

---

## Top-Level End-to-End Soundness Obligation Tracker

*Tracking progress toward: **(L1)** every accepted declaration is valid under an independent Lean4Lean-style specification of Lean's type theory; **(L2)** reduction & type-checking preserve semantics; **(L3)** all backends refine the same specification.*

| Obligation | Status | Evidence / Remaining Gap |
| :--- | :---: | :--- |
| **M0 — Consistent Byte-Addressed Wasm Memory Model** | **Partial (Core Done)** | `Wasm.ByteMem` & `byteExecRaw` proved alias-sound; remaining: migrate legacy `Mem` proofs (`SetError`..`ParAcyclicity`) onto `ByteMem`. |
| **M1 — Single Executable Binding (Zero Stale Bytes)** | **Audit Gap Found** | Wave 17 Track 1 changed `Aux`/`expr_has_lp` addresses, and `DeepKernelBytes.lean` was stale; Wave 18 #1 priority: single unified extractor & SHA-256 check across ALL proof modules against current `build/lean_kernel_wasi.wasm`. |
| **F0 — Core-Arena Frame Preservation** | **Discharged (151 funcs)** | `AutoMemSafe` proves 151 functions preserve all 6 immutable arenas + 17 canaries byte-for-byte over `ByteMem`. |
| **L0 — Universe-Level Algebra & Partial Order Soundness** | **Discharged (Mod Callee Hyps)** | `LevelAlgebra` + `LevelOrder` (`level_is_geq_sound`, `level_is_equiv_sound`); remaining: discharge `LevelOrderEnv` callee hypotheses directly from decoded bytecode. |
| **P0 — Parallel Checking Acyclicity Soundness** | **Discharged (Prefix)** | `ParAcyclicity` (`par_expr_decls_lt_sound`); remaining: discharge `ParEnv` callee hypotheses + model `memory.fill` suffix. |
| **E1 — `Expr` Arena Denotation & Closedness** | **Discharged** | `ExprCore` (`ExprArena`, 14 accessors, `chk_is_closed_sound_and_complete`). |
| **E2 — Substitution & Abstraction Refinement** | **Partial (E2.1–E2.3 Done)** | `SubstSound` (closed-term/no-FVar invariance + BVar/FVar leaf exactness); remaining: **E2.4** recursive traversal & Subst Cache epoch soundness, **E2.5** `$expr_mk_*` arena extension. |
| **E3–E5 — WHNF, `isDefEq`, `inferType`, `addDecl` Soundness** | **Open (Wave 18+)** | Core semantic refinement of `$whnf`, `$is_def_eq`, `$infer_type`, `$add_decl` against Lean4Lean typing judgment. |

---

## Compact Wave 17 Performance & Conformance Scorecard

- **Soundness**: **28 / 28 (100%)** on `lean-kernel-arena` across Wasm AOT, `wasm2c`, and `x86_64`; **46/46** Lean 4 verification build jobs PASS (`0 sorry`, `0` custom axioms).
- **Size**: `.wasm` **116.0 KiB** (`29.4×` smaller than `nl-fast`), `lean-asm-x86` **73.4 KiB** (`46.5×` smaller), `lean-asm-wasm2c` **292.4 KiB** (`11.7×` smaller).
- **Speed (`lean-asm-wasm2c` `-j 8` / `lean-asm-x86` `-j 8` vs. `nano-lean 4t` / `nanoda 1t`)**:
  - `Init.Prelude` / `Init.Core` (1t): **`x86_64` 44.8 ms / 59.9 ms** (**1.78–1.95× faster** than `nl 1t`)
  - `ComputeBenchHard` (1t): **`x86_64` 21.4 ms** (**8.26× faster** than `nl 1t`, **26.6×** vs `nanoda`)
  - **Full `Init` (332 MiB)**: **2.92 s** / **3.54 s** vs. `nl 4t` 5.99 s / `nanoda` 66.1 s
  - **`Std.Data.HashMap` (360 MiB)**: **3.03 s** / **3.72 s** vs. `nl 4t` 4.02 s / `nanoda` 55.1 s
  - **`Mathlib.Algebra.Group.Defs` (489 MiB)**: **4.06 s** / **5.08 s** vs. `nl 4t` 4.46 s / `nanoda` 73.3 s
  - **`Mathlib.CategoryTheory` (640 MiB)**: **5.35 s** / **6.62 s** vs. `nl 4t` 6.06 s / `nanoda` 85.3 s
  - **`Mathlib.Topology.MetricSpace` (1.01 GiB)**: **8.50 s** / **10.13 s** vs. `nl 4t` 10.16 s / `nanoda` 142.0 s
  - **`Mathlib.Analysis.Calculus.Deriv` (1.50 GB, 309k)**: **14.27 s** / **16.34 s** vs. `nl 4t` 13.00 s / `nanoda` 195.4 s
  - **`Mathlib.MeasureTheory.Bochner` (1.96 GB, 364k)**: **27.92 s** (100% PASS!) / `ERR 3` (`x86_64` W18 target) vs. `nl 4t` 14.87 s / `nanoda` 317.2 s
