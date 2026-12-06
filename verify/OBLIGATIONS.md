# `lean-asm` Formal Verification Obligations

- **Bound Wasm Binary**: `build/lean_kernel_wasi.wasm`
- **Bound `WASM_SHA256`**: `4a6ab366d0e2296ccb814c0cbe47f59e6bd67742482a9954381f78219e513ae3`
- **Memory Model**: Single unified byte-addressed `Wasm.ByteMem` + `byteExecRaw`
- **Status Policy**: Strictly binary — **`DISCHARGED`** (zero unproven hypotheses, zero axioms outside `{propext, Classical.choice, Quot.sound}` enforced by `verify/check_axioms.py`, mechanically bound to `WASM_SHA256`) vs **`OPEN`** (any unproven callee hypothesis, missing rule/function, or unproved semantic bridge). Partially verified obligations are marked **`OPEN`**. We do **not** claim end-to-end kernel soundness until the actual acceptance entry point (`V2` / `E5`) is connected and all open obligations are discharged.

---

## Section A: Specification Adequacy (`verify/Spec/`)

Audits whether `verify/Spec/TypeTheory.lean` faithfully captures Lean 4's dependent type theory (against Lean4Lean).

| ID | Obligation | Status | Scope / Findings & Remaining Gaps |
|---|---|---|---|
| **S0** | Lean4Lean specification audit of `Spec/TypeTheory.lean` | **OPEN** | **Fixed in Wave 19**: caught & fixed critical dot-notation argument-order bug in `VExpr.instantiate1` (previously `(val e : VExpr)`, causing `body.instantiate1 arg` in `IsDefEq.beta`, `IsDefEq.zeta`, `HasType.app`, `HasType.letE`, `HasType.lam`, `HasType.forallE` to compute `arg[0 := body]` instead of `body[0 := arg]`). Audited `VLevel`, `VExpr`, `IsDefEq`, `HasType`, `ValidDecl`, `ValidEnv`. **Remaining Lean4Lean parity gaps**: (1) `IsDefEq` omits eta, nat/string literal reduction, struct proj reduction, iota/recursor & quotient reduction; (2) `HasType` omits `litNat`, `litStr`, `proj` rules; (3) `ValidDecl` simplifies `induct`/`ctor`/`recursor`/`quot` positivity & recursor-rule side conditions; (4) binder rules (`lam`/`forallE`/`letE`) check `VLctx.find? lctx fid = none` rather than full cofinite freshness `¬occursFVar fid`. |
| **S1** | Concrete semantic regression tests (`Spec/SpecTests.lean`) | **DISCHARGED** | Proves concrete regression tests (all zero-axiom or standard-axiom, imported by `Verify.lean` and audited by `check_axioms.py`): `(λ x : A, x) a ≡ a` (`test_beta_id`), `(λ x : A, b) a ≡ b` (`test_beta_const`), dependent function application typing (`test_dep_app_typing`, `test_dep_app_concrete`), `let` zeta-reduction & typing (`test_zeta_reduce`, `test_let_concrete_zeta`, `test_let_concrete_typing`), nested open-term `instantiate1`/`liftBVars`/`abstract1` tests, and polymorphic `ValidEnv` (`test_valid_env_polymorphic_id`). |
| **S2** | Metatheoretic sanity lemmas (`Spec/SpecTests.lean`) | **DISCHARGED** | Proves `liftBVars_zero_delta`, `instantiate1_bvar0`, `instantiate1_bvar_succ`, `instantiate1_closed`, `abstract1At_instantiate1At_roundtrip`, `abstract1_instantiate1_roundtrip`, and `instantiate1At_abstract1At_roundtrip`. |

---

## Section B: Implementation Soundness (`verify/Proofs/`, `verify/VerticalSoundness.lean`)

Audits whether the compiled Wasm32 kernel (`build/lean_kernel_wasi.wasm`) refines `Spec.TypeTheory` over `Wasm.ByteMem`.

| ID | Obligation | Status | Scope / Remaining Open Hypotheses |
|---|---|---|---|
| **M0** | Single unified byte-addressed memory model (`Wasm.ByteMem`) | **DISCHARGED** | Legacy word-addressed memory model deleted from `verify/Wasm/`. All proof modules in `verify/Proofs/` compile over `ByteMem` only. |
| **M1** | Automated `ByteMem` frame safety & hand-verified allocator/canary safety | **DISCHARGED** | `Proofs.AutoMemSafe`: 147 functions (8,429 bytecode bytes) proved via `regionSafeList_sound` to preserve all 7 core read-only arena segments and all 19 guard canaries over `ByteMem`. Hand-verified in `SetError`, `CacheEpoch`, `AuxAlloc`, `Lctx`, `MemorySafety`, `LevelZero`, `LevelAlgebra`, `ExprCore`, `SubstSound`. *(270 of 417 Wasm functions remain outside `M1`; full kernel memory safety is tracked under `E1`–`E5`.)* |
| **F0** | Single canonical SHA-256-bound extractor & drift gate | **DISCHARGED** | `verify/extract_all.py` generates all 5 `verify/Generated/*.lean` modules with identical `WASM_SHA256` and deletes stale `.lean` files. `verify/check_sync.py` recomputes `sha256(build/lean_kernel_wasi.wasm)` and fails non-zero on any drift. |
| **G0** | Mandatory integration gate (`make gate`) | **DISCHARGED** | Builds all tested executables (`wasi`, `aot`, `native`, `x86`), enforces `verify/check_sync.py`, zero unfinished proofs in `verify/`, `lake build`, strict axiom allowlist via `verify/check_axioms.py` (`{propext, Classical.choice, Quot.sound}`), `tests/test_arena.py`, and differential conformance checks when corpora are present. |
| **I0** | Establish `ArenaValid` from Wasm initialization (`Proofs/InitValid.lean`) | **DISCHARGED** | Proves `initMem_arenaValid : ArenaValid initMem initGlobals [] []`, `init_validEnv : Spec.ValidEnv []`, and `postKernelInit_arenaValid` (writing `Name.anonymous`, `Level.zero`, and executing real compiled Wasm32 `$write_canaries` yields `ArenaValid m_final postInitGlobals [] []` and passes real `$check_canaries`). |
| **V1** | Vertical soundness slice for Fragment F1 (`VerticalSoundness.lean`) | **DISCHARGED** | Proves `infer_type_f1_sound`, `infer_type_only_f1_sound`, `pi_formation_f1_sound`, `axiom_decl_f1_sound`, `axiom_env_f1_sound` directly against extracted Wasm32 bytecode over `ByteMem` with zero unproven callee hypotheses for Fragment F1 (`FVar`, `Sort`, `Const`, `MData`, `ForallE` Pi-formation, `Axiom` decl). *Fragment slice only — does not establish end-to-end soundness of the full kernel.* |
| **V2** | Actual kernel acceptance entry point (`$add_decl` / NDJSON loop → `ValidEnv`) | **OPEN** | Real acceptance entry point (`$add_decl`, `$ndj_process_line`, WASI `_start`) is not yet connected to `ValidEnv`. End-to-end soundness remains **`OPEN`** until `V2` and `E1`–`E5` are discharged. |
| **A0** | Cache-miss & arena-allocation preservation of `ArenaValid` (`Proofs/ArenaAlloc.lean`) | **OPEN** | **Discharged from bytecode over `ByteMem`**: `ArenaValid.extendLevel`, `$level_intern` miss/allocation path (`level_intern_miss_sound`) for all 4 non-zero level constructors (`succ`, `max`, `imax`, `param`), and `$level_mk_succ` miss/allocation path (`level_mk_succ_miss_sound`). **Open**: `$rehash_level_ht`, `$expr_alloc_node` / `$expr_intern` SIMD probe & miss paths, `$expr_mk_*` constructors. |
| **L0** | Universe level ordering & equivalence soundness (`Proofs/LevelOrder.lean`) | **OPEN** | **Discharged from bytecode over `ByteMem`**: `$level_get_base`, `$level_get_offset`, `$level_mk_succ_n` (30 B), `$level_is_geq_core`, `$level_is_geq`, `$level_is_equiv`. *(Note: `$level_mk_succ` miss path is now proved over `ArenaValid` in `Proofs/ArenaAlloc.lean`, while `LevelOrderEnv` still tracks `h_mk_succ` and `h_normalize` over its `LevelArena` abstraction.)* **Remaining open hypotheses in `LevelOrderEnv`**: (1) `h_mk_succ` (`$level_mk_succ`), (2) `h_normalize` (`$level_normalize`). |
| **P0** | Parallel declaration-index acyclicity checker (`Proofs/ParAcyclicity.lean`) | **OPEN** | **Discharged**: `$par_expr_decls_lt` (606 B), `$chk_spb_push`, all 5 Expr field getters. **Open in `ParEnv`**: `h_env_find`, `h_mk_name_nat`/`h_mk_name_str`, `seg0_closed`, fail-path `memory.fill`. |
| **E1** | `Expr` representation, accessors & substitution soundness (`ExprCore`, `SubstSound`) | **OPEN** | **Discharged**: all 14 `$chk_expr_*`/`$r2_expr_*` getters, `$chk_is_closed`, closed-term invariance, `$r2_subst_bvar_leaf` base cases. **Open**: recursive binder/app/let/proj/mdata substitution, Expr Seg 1 (`≥ 0x015FFFF0`), hash-consing `$expr_mk_*`. |
| **E2** | Definitional equality (`$is_def_eq`) & WHNF (`$whnf`) soundness | **OPEN** | Not yet mechanized against extracted Wasm bytecode. |
| **E3** | Full type inference (`$infer_type`) & bidirectional checking soundness | **OPEN** | Beyond Fragment F1 (`V1`), `App`, `Lam`, `LetE`, `Lit`, `Proj`, and conversion checking are not yet mechanized. |
| **E4** | Environment extension, inductives, recursors & quotients (`$add_decl`, `$check_inductive`) | **OPEN** | Positivity, universe constraints, recursor rule generation, and quotient axiom soundness are not yet mechanized. |
| **E5** | Top-level WASI/NDJSON kernel entry point & end-to-end soundness theorem | **OPEN** | Requires discharging `S0`, `V2`, `A0`, `L0`, `P0`, `E1`–`E4` and connecting them to `exit 0 → ValidEnv`. |

---

## Trusted Computing Base (TCB)
1. **Lean 4 Kernel** (`lake build`, strict allowlist `{propext, Classical.choice, Quot.sound}` enforced by `verify/check_axioms.py`).
2. **Specification (`verify/Spec/TypeTheory.lean`)**: audited in `S0` and regression-tested in `Spec/SpecTests.lean` (`S1`, `S2`).
3. **Wasm32 Semantics (`verify/Wasm/`)**: `Syntax.lean`, `Decode.lean`, `Eval.lean` (single byte-addressed `ByteMem` model), `SymExec.lean`.
4. **Extractor (`verify/extract_all.py`) & Sync Checker (`verify/check_sync.py`)**: binds all generated Lean bytecode tables to `WASM_SHA256`.
5. **Downstream Toolchains**: `wasm-tools` (WAT→Wasm), `wasmtime` (Wasm→AOT), `wasm2c` + `gcc` (Wasm→native).
