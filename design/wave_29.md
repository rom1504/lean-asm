# Wave 29 Design — Continuous Sprint to 100%: Zero-Defect Audit Fixes, Zero-Open-Hypothesis Core DTT, Full `E4`/`E5`/`C1`, `WasmToX86` Byte Encoder & `wasm2c` CLT Fix

- **Date**: 2026-12-14
- **Baseline**: `main` @ `fa51f2a` (`792/792` Lean jobs, `332/332` audited theorems, `0` sorry, `0` stubs, `x86` `6.38s` Deriv / `9.68s` Bochner / `15.57s` CLT / `13.93s` 1.08 GiB Verify beating `nl-fast` `18.38s`, `wasm2c` `24.99s` 1.08 GiB Verify `100% PASS`).
- **Sprint Goal**: Drive toward **100% zero-open-hypothesis proofs** across Core DTT (`V2`/`E2`/`E3`), Full Lean 4 (`E1`/`E4`/`E5`/`P0`/`S0`), Completeness (`C1`/`C2`), and Verified Native x86-64 (`X0`), committing and pushing cleanly after every phase and running **Option B Post-Merge Adversarial Audit Gate** after every wave.

---

## Phase A — Audit Fixes + Deepest Open Discharges (6 Parallel Tracks, Zero File Overlap)

### Track A1 — Fix Option B Critical #2 (`i32.load16_u` + Genuine `hMatchNatOp`) & Discharge Remaining 8 `VerifyDefEqCoreCallees`
- **Owned files**: `verify/Wasm/Syntax.lean`, `verify/Wasm/Decode.lean`, `verify/Wasm/Eval.lean`, `verify/Wasm/Hoare.lean`, `verify/Wasm/VCG.lean`, `verify/Wasm/SymExec.lean`, `verify/Wasm/TypedBridge.lean`, `verify/WasmToX86/Compiler.lean` (ONLY 1-line `i32Load16U` pattern match if needed), `verify/Proofs/VerifyProfile/DefEqReadOnlyDischarge.lean`, `verify/Proofs/VerifyProfile/DefEqCalleesDischarge.lean`, plus NEW `<400 LOC` files `verify/Proofs/VerifyProfile/DefEqRem*.lean`.
- **Goals**:
  1. Add `i32Load16U` (`0x2f`) to legacy `Wasm.Syntax`/`Decode`/`Eval`/`Hoare`/`VCG`/`SymExec`/`TypedBridge` cleanly and discharge `$red_match_nat_op` (`spec_164`, `hMatchNatOp`) **genuinely** (eliminating Wave 28 Option B Critical #2!).
  2. Discharge the remaining 8 `VerifyDefEqCoreCallees` (`$r2_is_def_eq_binding`, `$r2_unfold_def_step`, `$r2_def_eq_eta`, `$r2_def_eq_lit_nat`, `$r2_def_eq_lit_str`, `$r2_try_struct_eta`, `$r2_try_def_eq_unit`, `hProjCong`) and wire out the redundant `hInferType` from `VerifyClosedWhnfDefEqOps`.

### Track A2 — Discharge `VerifyClosedAllocSubstOps` (18 Helpers) & Remaining 3 `WhnfEval` Blocks on `verifyKernelEnv`
- **Owned files**: `verify/Proofs/InferAppBinder/AppOpsN.lean` (relax `cacheLookup_pwp` from `st1.mem = m` to stat-region `[0x18, 0x2C)` framing), `verify/Proofs/VerifyProfile/Whnf*.lean`, plus NEW `<400 LOC` files `verify/Proofs/VerifyProfile/Alloc*.lean`.
- **Goals**:
  1. Relax `AppOpsN.cacheLookup_pwp` so real `$chk_infer_cache_lookup` (`spec_232`) is dischargeable on `verifyKernelEnv`.
  2. Lift the 18 leaf allocator/subst/typing helpers in `VerifyClosedAllocSubstOps` (`$expr_mk_{fvar,sort,forall,const}`, `$level_mk_{succ,imax}`, `$level_is_equiv`, `$lctx_push*`, `$expr_abstract1`, `$expr_instantiate1`, `$expr_subst_levels`, `cacheGet`/`cacheLookup`, `instEq`, `checkType_pwpn`, `inferProj_pwpn`) onto `KnotFrame` on `verifyKernelEnv`.
  3. Discharge the remaining 3 `WhnfEval` blocks (`cacheStore_pwp`, `hProjConstBlock`, `hLoopRest`) and 3 SPA helpers (`mkApp_spa`, `inst1_spa`, `instRevClosed_spa`).

### Track A3 — Fix Option B Critical #1 (`MutualResidualContracts`) & Close `E4` Semantic Callees + Scalar `verifyKernelEnv` Expr Interning
- **Owned files**: `verify/Proofs/E4InductQuot/*` (and NEW `<400 LOC` files under `verify/Proofs/E4InductQuot/`).
- **Goals**:
  1. Fix `MutualResidualContracts` (`MutualClosedContracts.lean:87–126`) so `hTotalIndsPos`/`hRecBuild`/`hLparamsEq`/`hNumCtorsMatch`/`hTotalIndsGe` are properly guarded by `a5`/`m` and **proved non-vacuously inhabited** with a zero-axiom witness (eliminating Wave 28 Option B Critical #1!).
  2. Discharge scalar `verifyKernelEnv` `$expr_intern` (`spec_53`) and `$expr_mk_app` (`spec_54`/`70`) (0 SIMD in `verifyKernelEnv`!) + semantic `hEnvInsert{Quot,Mk,Lift,Ind,Rec}` / `hValIndDecl` / `hValCtorDecl`.

### Track A4 — Close `E5` Remaining 23 Leaf Callees (`parseLineLeafCallOk`) + `hRet` + Connect `$ndj_parse_decl` to `V2`/`E4`
- **Owned files**: `verify/Proofs/NdjsonEntry/*` (and NEW `<400 LOC` files under `verify/Proofs/NdjsonEntry/`).
- **Goals**:
  1. Lift all 18 arena constructors (`15, 26, 27, 30, 31, 34, 35, 64, 66, 67, 70, 71, 72, 73, 74, 77, 78, 79`), `$ndj_read_string` (`311`), array/nat helpers (`317, 318, 321`), and `$ndj_parse_decl` (`339`) into `CalleeMonoNdjInv verifyTypedKernelEnv`.
  2. Discharge `hRet` (`i32`-globals discipline for `spec_340`) and the `TypedParseLineStepSound → WasiParseLineStepSound` lift, connecting `verify_wasi_start_closed_sound` end-to-end to `V2`/`E4`.

### Track A5 — Close `C1` Remaining 5 `CoreDttResidualContracts`
- **Owned files**: `verify/Proofs/Completeness/*` (and NEW `<400 LOC` files under `verify/Proofs/Completeness/`).
- **Goals**:
  1. Discharge the 5 genuine residual contracts in `CoreDttResidualContracts` (`hInferMissRest`, `hEnsureSortNonSyntactic`, `hSortLevelEq`, `hCheckType`, `hVerifyPairFused`), removing the dead `hSortSplitLvl` field flagged by Option B.
  2. Discharge delta-height/proof-irrel DefEq and multi-arg `$r2_is_def_eq_spine` completeness under `ArenaBudget` + `ArenaMono`.

### Track A6 — Fix `wasm2c` `ERR 1` on `CentralLimitTheorem` (`2.37 GiB`) + Keep 1.08 GiB `Verify` Passing *(0 Lean RAM)*
- **Owned files**: `wat/01_core.wat` (unverified helpers `$expr_ht_probe_app_simd`, `$expr_reclaim_ht`, `$expr_mk_app` ONLY — 0 verified diffs, 0 index shifts!), `x86_64/*`.
- **Goals**:
  1. Diagnose `wasm2c` `ERR 1` on `CentralLimitTheorem` (`2.37 GiB`) using `LEAN_PAR_PROF=1` and fix it cleanly so `build/lean-asm-wasm2c -j 8` **ACCEPTs ALL 4**: `Deriv`, `Bochner`, `CentralLimitTheorem`, AND `1.08 GiB Verify`!
  2. Verify 0 verified-function bytecode diffs, 0 index shifts, `AutoMemSafe` 136/136 intact, and 6/6 5-way differential match.

---

## Phase B — Zero-Hypothesis Core DTT Assembly, `WasmToX86` Byte Encoder/ELF64 & Full Kernel Closure (6 Parallel Tracks)
- **B1**: Assemble `verifyKernelEnv_core_dtt_zero_hyp_sound` from A1 + A2.
- **B2**: Final `E4` + `S0` semantic closure.
- **B3**: Final `E5` `_start → ValidEnvStrict` closure.
- **B4**: `WasmToX86` inter-procedural `ConcreteStack` + raw x86-64 machine-byte encoder (`encodeX86Instr` + decode roundtrip) & ELF64 emitter prototype.
- **B5**: `E1` (`spec_90` wrapper + `ExprIdValid3` upgrade) + `P0` (`NatStrProbe` wiring into `Main.lean`).
- **B6**: `C1`/`C2` final completeness closure.
