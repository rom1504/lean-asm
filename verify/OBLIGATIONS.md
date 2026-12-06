# `lean-asm` Formal Verification Soundness Obligations

- **Bound Wasm Binary**: `build/lean_kernel_wasi.wasm`
- **Bound `WASM_SHA256`**: `4a6ab366d0e2296ccb814c0cbe47f59e6bd67742482a9954381f78219e513ae3`
- **Memory Model**: Single unified byte-addressed `Wasm.ByteMem` + `byteExecRaw` (legacy word-addressed `Mem` / `execRaw` deleted)
- **Status Policy**: Strictly binary — **`DISCHARGED`** (zero unproven hypotheses, zero axioms beyond Lean's standard `{propext, Classical.choice, Quot.sound}`, mechanically bound to the current `WASM_SHA256`) vs **`OPEN`** (any unproven callee hypothesis, missing function, or unproved semantic bridge). Partially verified obligations are marked **`OPEN`**.

---

## Summary Table

| ID | Obligation | Status | Scope / Remaining Open Hypotheses |
|---|---|---|---|
| **M0** | Single unified byte-addressed memory model (`Wasm.ByteMem`) | **DISCHARGED** | Legacy `Mem`, `State`, `EvalResult`, `evalInstr`, `evalInstrs`, `execRaw`, `MemSafeTransition`, and `safeList_sound` deleted from `verify/Wasm/`. All 12 proof modules in `verify/Proofs/` compile over `ByteMem` only. |
| **M1** | Automated `ByteMem` frame safety & hand-verified allocator/canary safety | **DISCHARGED** | `Proofs.AutoMemSafe`: 147 functions (8,429 bytecode bytes: 140 unconditional / 8,108 bytes + 145 arena-guarded / 8,368 bytes) proved via `regionSafeList_sound` to preserve all 7 core read-only arena segments and all 19 guard canaries over `ByteMem`. Hand-verified in `SetError`, `CacheEpoch`, `AuxAlloc`, `Lctx`, `MemorySafety`, `LevelZero`, `LevelAlgebra`, `ExprCore`, `SubstSound`. *(Note: 270 of 417 Wasm functions remain outside `M1`'s automated/hand-verified set; end-to-end kernel memory safety is tracked under `E1`–`E5`.)* |
| **F0** | Single canonical SHA-256-bound extractor & drift gate | **DISCHARGED** | `verify/extract_all.py` is the sole extractor; generates all 5 `verify/Generated/*.lean` modules (`KernelBytes`, `AllKernelBytes`, `DeepKernelBytes`, `ExprSubstBytes`, `VerticalBytes`) with identical `WASM_SHA256` and deletes stale `.lean` files. `verify/check_sync.py` recomputes `sha256(build/lean_kernel_wasi.wasm)` and fails non-zero on any drift or stale file. |
| **V1** | Vertical end-to-end soundness slice for Fragment F1 (`VerticalSoundness.lean`) | **DISCHARGED** | `Spec.TypeTheory`, `Proofs.VerticalCore`, `Proofs.VerticalLeaf`, `Proofs.VerticalMid`, `VerticalSoundness`: all 5 flagship theorems (`infer_type_f1_sound`, `infer_type_only_f1_sound`, `pi_formation_f1_sound`, `axiom_decl_f1_sound`, `axiom_env_f1_sound`) proved directly against the extracted Wasm32 bytecode (`WASM_SHA256 = 4a6ab366...`) over `Wasm.ByteMem` with **ZERO unproven callee hypotheses** (covers `FVar`, `Sort u`, monomorphic & universe-polymorphic `Const c ls`, `MData`, `ForallE` Pi-formation, axiom declaration & environment extension, plus InferType cache hits & frame preservation). Full kernel beyond Fragment F1 remains **`OPEN`** under `E2`–`E5`. |
| **L0** | Universe level ordering & equivalence soundness (`Proofs.LevelOrder`) | **OPEN** | **Discharged from bytecode over `ByteMem`**: `$level_get_base`, `$level_get_offset`, `$level_mk_succ_n` (30 B, newly discharged via `LevelOrderEnv.h_mk_succ_n`), `$level_is_geq_core`, `$level_is_geq`, `$level_is_equiv`. **Remaining open hypotheses in `LevelOrderEnv`**: (1) `h_mk_succ` (`$level_mk_succ` — allocates/interns successor level node in Level arena), (2) `h_normalize` (`$level_normalize` — normalizes level expression). |
| **P0** | Parallel declaration-index acyclicity checker (`Proofs.ParAcyclicity`) | **OPEN** | **Discharged from bytecode over `ByteMem`**: `$par_expr_decls_lt` (606 B), `$chk_spb_push`, and all 5 Expr field getters `$chk_expr_tag`, `$chk_expr_a`, `$chk_expr_b`, `$chk_expr_c`, `$chk_expr_d` (newly discharged against `MemMatchesExprGraph` and extracted 16 B bytecode). **Remaining open hypotheses in `ParEnv`**: (1) `h_env_find` (`$env_find` hash-table lookup), (2) `h_mk_name_nat` & `h_mk_name_str` (`$chk_mk_name_u32x2` name interning), (3) 16-byte fail-path `memory.fill` clearing the cache (only executed on `$fail`, which returns `0`). |
| **E1** | `Expr` representation, accessors & substitution soundness (`ExprCore`, `SubstSound`) | **OPEN** | **Discharged from bytecode over `ByteMem`**: all 14 `$chk_expr_*` / `$r2_expr_*` field getters, `$chk_is_closed`, closed-term invariance for `$expr_lift_bvars` / `$expr_instantiate1` / `$expr_instantiate_rev` / `$r2_inst_rev_closed`, no-fvar invariance for `$expr_abstract1` / `$r2_abstract_range`, and `$r2_subst_bvar_leaf` base cases. **Open**: recursive binder/app/let/proj/mdata cases of substitution, Expr Seg 1 (`≥ 0x015FFFF0`) addressing, hash-consing `$expr_mk_*` constructors. |
| **E2** | Definitional equality (`$is_def_eq`) & WHNF (`$whnf`) soundness | **OPEN** | Not yet mechanized against extracted Wasm bytecode. Requires proving `$whnf` (beta, zeta, delta, iota, proj, nat/string lit, quotient reduction) and `$is_def_eq` (structural, proof irrelevance, eta, universe-level equiv, lazy unfolding) sound with respect to Lean's definitional equality relation. |
| **E3** | Type inference (`$infer_type`) & bidirectional checking soundness | **OPEN** | Not yet mechanized against extracted Wasm bytecode. Requires proving every type returned by `$infer_type` is derivable in Lean's dependent type theory (`Spec/TypeTheory.lean`). |
| **E4** | Environment extension, inductives, recursors & quotients (`$add_decl`, `$check_inductive`) | **OPEN** | Not yet mechanized against extracted Wasm bytecode. Requires proving positivity, universe constraints, recursor rule generation, and quotient axiom soundness. |
| **E5** | Top-level WASI/NDJSON kernel entry point & vertical soundness theorem | **OPEN** | Owned in part by Track 2 (`Spec/TypeTheory.lean`, `VerticalSoundness.lean`). Requires connecting `E1`–`E4` + `L0` + `P0` + `M1` to the top-level binary/NDJSON checker loop so that `exit 0` implies every accepted declaration is well-typed in Lean's type theory. |
| **G0** | Mandatory integration gate (`make gate`) | **DISCHARGED** | Enforces: (1) `verify/check_sync.py` SHA-256 & bytecode sync, (2) zero placeholder proofs in `verify/`, (3) `lake build` + `CheckAxioms.lean` standard-axiom verification, (4) `lean-kernel-arena` (28/28) & differential conformance checks. |

---

## Detailed Open-Hypothesis Audit

### `L0` — `verify/Proofs/LevelOrder.lean`
- **Discharged**:
  - `eval_level_get_base_call_sound` (`$level_get_base`)
  - `eval_level_get_offset_call_sound` (`$level_get_offset`)
  - `LevelOrderEnv.h_mk_succ_n` (`$level_mk_succ_n`, 30 bytes — reduced to `h_mk_succ` + `h_normalize`)
  - `level_is_geq_core_sound` (`$level_is_geq_core`), `level_is_geq_sound` (`$level_is_geq`), `level_is_equiv_sound` (`$level_is_equiv`)
- **Open (`LevelOrderEnv` fields)**:
  1. `h_mk_succ`: `$level_mk_succ` allocates/interns a `succ` node in the Level arena and preserves `LevelArena` validity.
  2. `h_normalize`: `$level_normalize` normalizes a level ID while preserving `LevelArena` semantics (`lvlSem`).

### `P0` — `verify/Proofs/ParAcyclicity.lean`
- **Discharged**:
  - `ParEnv.eval_chk_expr_a` (`$chk_expr_a`, 16 bytes) and `ParEnv.eval_chk_expr_c` (`$chk_expr_c`, 16 bytes)
  - Inlined Expr Seg 0 field loads for `tag`, `a`, `b`, `c`, `d` in `$par_expr_decls_lt` (606 bytes) directly against `MemMatchesExprGraph`
  - `eval_chk_spb_push_sound` (`$chk_spb_push`)
  - `par_expr_decls_lt_sound` (`$par_expr_decls_lt` — proves returning `1` implies `AllDeclsLt E maxDecl root`)
- **Open (`ParEnv` fields & assumptions)**:
  1. `h_env_find`: `$env_find` looks up a declaration name in the environment hash table without modifying stack/cache/Expr memory.
  2. `h_mk_name_nat` & `h_mk_name_str`: `$chk_mk_name_u32x2` interns `"Nat"` / `"String"` without modifying stack/cache/Expr memory.
  3. Expr Seg 0 closure (`seg0_closed`): reachable subexpressions have IDs `< 0x015FFFF0` (Seg 0).
  4. Fail-path `memory.fill` (16 bytes at offset 583..599): only reached on `$fail`, which unconditionally returns `0` (`par_expr_decls_lt_sound` only asserts the soundness implication `ret = 1 → AllDeclsLt`).

---

## Trusted Computing Base (TCB)
1. **Lean 4 Kernel** (`lake build`, standard axioms `{propext, Classical.choice, Quot.sound}` verified by `verify/CheckAxioms.lean`).
2. **Wasm32 Semantics (`verify/Wasm/`)**: `Syntax.lean`, `Decode.lean`, `Eval.lean` (single byte-addressed `ByteMem` model), `SymExec.lean`.
3. **Extractor (`verify/extract_all.py`) & Sync Checker (`verify/check_sync.py`)**: parses the Wasm32 code section of `build/lean_kernel_wasi.wasm` and binds all generated Lean bytecode tables to `WASM_SHA256`.
4. **Downstream Toolchains**: `wasm-tools` (WAT→Wasm), `wasmtime` (Wasm→AOT), `wasm2c` + `gcc` (Wasm→native).
