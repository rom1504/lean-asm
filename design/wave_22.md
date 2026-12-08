# Wave 22 Design — Non-Vacuous End-to-End Core DTT Soundness, Typed `wasmtime`-Validated Wasm Semantics & `x86_64` 2.48 GB Scale

**Frozen Wasm Binary**: No `wat/` or `native/` changes in Wave 22 (`WASM_SHA256 = 00140e69d5d352ca170d5bd9209e6d50fdc4433171322b5abfda029c59c4d4fa`).

## Verification Objective (Addressing External Audit)
Deliver **one genuine, non-vacuous, zero-contract end-to-end soundness theorem** for the core dependent-lambda + application + beta-reduction fragment of Lean, together with a **concrete nonempty execution witness** from `postKernelInit` that instantiates that exact theorem:
1. **Fix `ExecDeclSeq` vacuity**: add real Wasm32 allocation/ingestion transitions (`$level_intern`, `$level_mk_succ`, `$expr_mk_*`) into the multi-step execution relation `ExecKernel` so nonempty declarations are genuinely reachable from `postKernelInit`.
2. **Typed Wasm32 semantics validated vs `wasmtime`**: proper `Val := .i32 UInt32 | .i64 UInt64` locals, globals, operand stack, structured control flow, and `call_indirect`, with a proved bridge theorem and differential validation against `wasmtime` (0 divergences).
3. **Concrete nonempty execution witness**: starts from `postKernelInit`, runs real Wasm32 allocators + `$chk_add_decl` to ingest and accept a nontrivial closed declaration using lambdas, dependent functions (`∀`), application, and beta reduction, and instantiates the universal soundness theorem.
4. **Zero-contract discharge**: discharge `InferAppContract`, `InferBinderContract`, `$r2_abstract_range_rec`, and `DefEqCachedContract` (`$whnf` beta/zeta/MData + `$is_def_eq`) directly from real Wasm32 bytecode — no assumed inference, reduction, substitution, caches, or expression construction.
5. **Spec soundness (`S0`)**: strengthen binder freshness in `Spec/TypeTheory.lean` to full `¬VExpr.occursFVar fid`.

## Speed Objective (100% Decoupled `x86_64/`)
- Bump Name cap so pure `x86_64` passes **2.48 GB `Mathlib.Probability.CentralLimitTheorem`**.
- Port Lab 6 #1 (branchless/SIMD `level_is_geq` + SSE2 `lvl_list_eq`) and evaluate Lab 6 #2/#3 for faster `Deriv` / `Bochner` / `CentralLimitTheorem`.

## Parallel Tracks (Zero File Overlap)
- **Track 1 — Typed `Wasm.Val` Semantics (`TypedEval.lean`, `TypedBridge.lean`) & Differential Validation vs `wasmtime` (`verify/test_wasm_semantics.py`)**
  - Owns: `verify/Wasm/TypedEval.lean`, `verify/Wasm/TypedBridge.lean`, `verify/test_wasm_semantics.py`.
- **Track 2 — Spec Freshness (`S0`), Non-Vacuous `ExecKernel` (`Init → (Alloc | AddDecl)*`) & Concrete Nonempty Witness**
  - Owns: `verify/Spec/TypeTheory.lean`, `verify/Spec/SpecTests.lean`, `verify/Proofs/VerticalF3Split/KernelInit.lean`, `verify/Proofs/KernelWitness.lean`.
- **Track 3 — Discharge `$r2_abstract_range_rec`, `InferAppContract` & `InferBinderContract` from Real Bytecode**
  - Owns: `verify/Proofs/SubstAbstract.lean`, `verify/Proofs/InferAppBinder.lean` (plus small submodules under `verify/Proofs/InferAppBinder/` if >550 LOC).
- **Track 4 — Discharge `DefEqCachedContract` (`$whnf` Beta/Zeta/MData + `$is_def_eq`) from Real Bytecode**
  - Owns: `verify/Proofs/WhnfDefEqSound.lean` (plus small submodules under `verify/Proofs/WhnfDefEqSound/` if >550 LOC).
- **Track 5 — Pure `x86_64` 2.48 GB `CentralLimitTheorem` & Lab 6 Port**
  - Owns: `x86_64/*`.

## Hard Exit Gate
- `make gate LAKE=/home/ai/.elan/bin/lake` passes (`SYNC OK`, `0 sorry`, `0 maxHeartbeats`, strict `{propext, Classical.choice, Quot.sound}` axiom allowlist).
- `python3 verify/test_wasm_semantics.py` passes (0 divergences vs `wasmtime` across 30+ Wasm32 tests).
- Concrete nonempty execution witness instantiates the zero-contract universal soundness theorem over `TypedEval`.
- Pure `x86_64` passes `CentralLimitTheorem` (2.48 GB) and beats Wave 20 on `Deriv` / `Bochner`.
