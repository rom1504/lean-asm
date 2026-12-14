# Wave 28 Design — 2-Phase Ambitious Mega-Wave: Zero-Open-Hypothesis Core DTT Soundness, Full `E4`/`E5`/`C1`, `WasmToX86` Control Flow & `i64`, and 1 GB+ `wasm2c` Self-Verification

- **Date**: 2026-12-14
- **Baseline**: `main` @ `f5ff840` (`WASM_SHA256 = b8230763...`, `VERIFY_WASM_SHA256 = d04325e2...` 359/359 100% decoded, 614/614 Lean jobs, 311/311 audited theorems, 0 sorry, 0 stubs, `x86` `6.61s` Deriv / `9.99s` Bochner / `16.33s` CLT / `14.28s` 974 MiB Verify beating `nl-fast` `16.98s`).
- **Execution Architecture**: **2-Phase Ambitious Mega-Wave** (5 Lean tracks + 1 zero-RAM C/WAT/x86 track = 6 tracks per phase on 31 GiB / 8T host; warm hardlinked `verify/.lake`; `<400 LOC` modular files & chunked `Decode.decodePrefix` to prevent `rfl` RAM spikes; Option B Post-Merge Adversarial Audit Gate before final push).

---

## Phase A — Core Discharges + 1 GB+ `wasm2c` Fix (6 Parallel Tracks, Zero File Overlap)

### Track A1 — Close `verifyKernelEnv` 16/16 + Discharge `InferTypeAuxOps` & `CoreDttKnotAuxOps`
- **Owned files**: `verify/Proofs/VerifyProfile/CoreDttKnot.lean`, `VerifyAppBinderLet.lean`, `InferTypeOps.lean`, `InferTypePwpn.lean`, plus NEW `<400 LOC` files `verify/Proofs/VerifyProfile/Infer*.lean` & `Aux*.lean`.
- **Goals**:
  1. Wire `stepInferApp`, `stepInferBinder`, and `stepInferLet` directly onto `GeneratedVerify.verifyKernelEnv` (closing all **16/16** recursive steps on `verifyKernelEnv`, matching `allKernelEnv`).
  2. Prove `hNoBr183` by `rfl`/chunked check and eliminate `hCompatF3`/`hCompatExec` in `verifyKernelEnv_chk_add_decl_sound`.
  3. Discharge non-recursive leaf/cache/lctx/subst helpers in `InferTypeAuxOps` (incl. `spOverflow_binder` and `inferProj_pwpn` bridge) and `CoreDttKnotAuxOps` directly from `verifyKernelEnv` bytecode.

### Track A2 — Discharge `VerifyDefEqCoreCallees` & `WhnfEvalAuxOps`
- **Owned files**: `verify/Proofs/VerifyProfile/WhnfEvalHelpers.lean`, `WhnfEvalOps.lean`, `WhnfEvalPwpn.lean`, `VerifyDefEqBodies.lean`, `VerifyDefEqCachedPwpn.lean`, `VerifyDefEqCorePost.lean`, `VerifyDefEqCorePwpn.lean`, plus NEW `<400 LOC` files `verify/Proofs/VerifyProfile/DefEq*.lean` & `Whnf*.lean`.
- **Goals**:
  1. Discharge non-recursive callees in `VerifyDefEqCoreCallees` directly from `verifyKernelEnv` bytecode (`$r2_def_eq_leaf`, `$r2_levels_equiv`, `$r2_statically_not_proof`, `$r2_get_def_decl`, `$r2_is_def_eq_{binding,spine}`, `$r2_def_eq_{eta,lit_nat,lit_str}`, `$r2_try_struct_eta`, `$r2_try_def_eq_unit`, `$r2_unfold_def_step`, `$is_prop`, `hBudget56`, `hWhnfCoreNonZero`).
  2. Discharge `WhnfEvalAuxOps` (`hWhnfCache`, `hScratchMod`, `r2CtxFor_pwp`, `spaPush_pwp`, `rebuildApp_pwp`, `cacheStore_pwp`, `inst1_pwp`, `lctxVal_sound`, and Phase B/C sub-blocks `hBetaBlock`, `hProjConstBlock`, `hLoopRest`) on `verifyKernelEnv`.

### Track A3 — Close `E4` (`$chk_build_mutual_recursor` 2,008 B + `MutualFullContracts` + `$add_quot` `hFreshBody`)
- **Owned files**: `verify/Proofs/E4InductQuot/*` (and NEW `<400 LOC` files under `verify/Proofs/E4InductQuot/`).
- **Goals**:
  1. Byte-for-byte chunked `rfl` decode and modular `PWP` soundness proof of 2,008 B `$chk_build_mutual_recursor` (`spec_280`) on `allKernelEnv`/`verifyKernelEnv`.
  2. Discharge key callees in `MutualFullContracts` (`$chk_lparams_unique`, `$chk_push_ctor_params`, `$chk_env_remove`, `$env_insert`, etc.) from real bytecode.
  3. Discharge `hFreshBody` (`g 15 = 0` fresh quotient registration path) of 673 B `$add_quot` (`spec_257`).

### Track A4 — Close `E5` (`$ndj_parse_line` 1,856 B + `SkipWsPWP` Bridge + WASI `_start` Host Semantics)
- **Owned files**: `verify/Proofs/NdjsonEntry/*` (and NEW `<400 LOC` files under `verify/Proofs/NdjsonEntry/`).
- **Goals**:
  1. Bridge `TypedEval` (`verify_ndj_skip_ws_typedExecRaw_sound`, `spec_305`) to `byteEval` callers via `Wasm.TypedBridge`, discharging `SkipWsPWP verifyKernelEnv`.
  2. Discharge real-bytecode `$ndj_stream_init` (`spec_341`, 193 B) and modular phases of `$ndj_parse_line` (`spec_340`, 1,856 B) + `$ndj_read_key` (`spec_316`) on `verifyKernelEnv`.
  3. Model the 4 WASI Preview 1 host imports (`fd_read`, `fd_write`, `clock_time_get`, `proc_exit`) in `TypedEval` and step through 591 B `_start` (`spec_362`) to connect WASI I/O directly to `$ndj_process_line` (`spec_342`).

### Track A5 — Close `C1` Completeness (Multi-Binder Spines + Closed `TypingCompletenessContractsMono`)
- **Owned files**: `verify/Proofs/Completeness/*` (and NEW `<400 LOC` files under `verify/Proofs/Completeness/`).
- **Goals**:
  1. Generalize `$chk_infer_app`, `$chk_infer_binder`, `$chk_infer_let`, and fused `$chk_verify_decl_pair` completeness from `n = 1` to arbitrary multi-binder spines (`n ≥ 1`).
  2. Discharge DefEq cache-miss write path, delta-unfolding, and general `$whnf` (`allowDelta = 1`) beta/zeta/delta completeness under size-indexed `ArenaBudget` + `ArenaMono`.
  3. Assemble a closed `TypingCompletenessContractsMono` instance for the Core DTT fragment on `verifyKernelEnv` / `allKernelEnv` and update `AuditDischarge.lean` candidly.

### Track A6 — Fix `wasm2c` 1 GB+ Self-Verification + `x86_64` Speed *(0 Lean RAM)*
- **Owned files**: `x86_64/*`, unverified `wat/` helpers ONLY (0 edits to verified functions, 0 function index shifts, keep `AutoMemSafe` 136/136 intact!).
- **Goals**:
  1. **Fix `wasm2c` `ERR 1` (`exprs=0x3cbfff0`) on the 974+ MiB `Verify` corpus**: port `x86_64`'s Spine-Fused Beta & Let Reduction (or mid-decl transient Expr compaction / GC) to unverified `wat/` reduction helpers so `build/lean-asm-wasm2c -j 8` **ACCEPTs** the full 974+ MiB Wave 27 `Verify` corpus in `<17 s` (100% pass alongside `lean-asm-x86`!).
  2. **Push `x86_64` (`82.5 KiB`) further**: target `<6.2 s` Deriv, `<9.5 s` Bochner, `<15.5 s` CLT, `<13.5 s` 1 GB Verify (measured via `os.wait4` CPU-s during wave, quiet-host wall-clock post-merge).

---

## Mid-Wave Sync
Merge Phase A (A1–A6) onto `main`, rebuild `wasi`/`aot`/`native`/`x86`/`verify-wasi`, sync `Generated/` & `GeneratedVerify/`, verify `make gate` + `self_verify.py` (confirming BOTH `x86` and `wasm2c` ACCEPT!), refresh warm `verify/.lake`, and prune Phase A worktrees.

---

## Phase B — Flagship Assembly, Full `E4`/`E5`, `WasmToX86` Control Flow & `E1`/`P0`/`C2` (5 Parallel Tracks)

### Track B1 — Assemble Zero-Open-Hypothesis Core DTT Soundness on `build/lean_kernel_verify.wasm`
- Wire Phase A's A1 + A2 discharges together to minimize/eliminate residual helper hypotheses in `verifyKernelEnv_core_dtt_knot_sound` and `verifyKernelEnv_chk_add_decl_sound`, producing the flagship end-to-end Core DTT soundness theorem on real `build/lean_kernel_verify.wasm`.

### Track B2 — Finish `E4` + `S0` (`ValidEnvStrict` + Lean4Lean Mutual-Recursor Parity)
- Close remaining `MutualFullContracts` callees from Track A3 and wire `Spec.ValidEnvStrict` + mutual recursor-rule parity with Lean4Lean into top-level soundness.

### Track B3 — End-to-End `E5` (WASI `_start` → `chk_add_decl` + `E4` → `ValidEnvStrict`)
- Connect Track A4's WASI `_start` + `$ndj_parse_line` directly to `chk_add_decl` + `E4` soundness on `verifyKernelEnv`.

### Track B4 — `WasmToX86` Full Control Flow + `i64` + Concrete `rsp` Stack Frames (`verify/WasmToX86/`)
- Extend `verify/WasmToX86/` from 35 straight-line/`block`/`ifElse` `i32` opcodes to `loop`, `br`, `brIf`, `ret`, `call`, `i64`, `memory.copy`/`memory.fill`, and concrete `rsp`-addressed memory stack frames (ready for raw x86-64 ELF emission), proving forward simulation with zero custom axioms.

### Track B5 — `E1` (Expr Seg 1/2 + `$expr_subst_levels`) + `P0` (`"Nat"`/`"String"` Probe) + `C2` (`Quot`/`Proj`/Inductives Completeness)
- Discharge Expr Segments 1/2 (`≥ 0x015FFFF0`) denotation and general `$expr_subst_levels` (`E1`), `"Nat"`/`"String"` interned-name probe equality (`P0`), and migrate `C2` (`Quot`/`Proj`/Inductive completeness) onto size-indexed `TypingCompletenessContractsMono`.

---

## Mandatory Post-Wave Gates
1. **Option B Post-Merge Adversarial Audit Gate** (read-only `research` subagent auditing all Phase A + Phase B proofs).
2. `make gate` (0 sorry, 0 custom axioms, 0 stubs, `SYNC OK`, 5-way differential 6/6 MATCH).
3. `verify/test_wasm_semantics.py` (48/48 PASS, 0 divergences vs `wasmtime`).
4. Quiet-host `harness/self_verify.py --full --export --skip-nanoda --clean` (**`Overall: 100% PASS`** across BOTH `x86_64` and `wasm2c`!) + quiet-host Mathlib `-j 8` benchmarks (`Deriv`, `Bochner`, `CentralLimitTheorem`).
5. Candid update of `verify/OBLIGATIONS.md` & `report/wave_28.md` (actual established guarantees, exact open hypotheses, measured timings — no estimated percentages).
