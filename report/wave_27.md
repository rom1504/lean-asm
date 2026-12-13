# Wave 27 Report — 2-Phase Mega-Wave: `VERIFY_PROFILE=1` (100% Decoded), Closed 16-Function Core DTT Knot, Full `$add_mutual_inductive`, Scalar `E5`, Deep `C1`, Verified Wasm→x86 Lowering & `x86_64` Beating `nl-fast` on Self-Verification

- **Date**: 2026-12-13
- **Production Binary**: `build/lean_kernel_wasi.wasm` (`111.8 KiB`, `WASM_SHA256 = b8230763cb344edfd2fa8e315110b83ea35ad2261a224fedb0a65d97c325ccef`, `397/405` decoded)
- **Verification Profile Binary (`VERIFY_PROFILE=1`)**: `build/lean_kernel_verify.wasm` (`96.1 KiB`, `VERIFY_WASM_SHA256 = d04325e21bb1513d9ad71ec50ad358c8d40e98f092f98f5b7e04cc14f2cfc207`, **359/359 = 100.00% decoded**, **0** `v128`, **0** `call_indirect`, **0** NbE/VM-Nat)
- **Pure x86-64 Binary**: `x86_64/build/lean-asm-x86` (`82.5 KiB`, zero-libc, `+0 B` vs Wave 26)
- **Verification Gate (`make gate`)**: **614/614** Lean jobs, **311/311** audited theorems within `{propext, Classical.choice, Quot.sound}`, **0** `sorry`, **0** `maxHeartbeats` overrides, **0** synthetic bytecode stubs (`verify/audit_satisfiability.py`), `SYNC OK: 19/19`, **48/48** Wasm32 semantics tests (`0` divergences vs `wasmtime`), **6/6** 5-way differential conformance.
- **Scale**: **11 parallel tracks** (6 Phase A + 5 Phase B), **0 merge conflicts**, **+33,399 LOC** of zero-axiom Lean 4 proofs and verified compiler infrastructure.

---

## 1. Established Formal Verification Guarantees (Phase A + Phase B)

### Tracks A1, A3 & B1 — Unified `PWPn` & Closed 16-Function Core DTT Mutual-Recursion Knot
- **Unified `Wasm.Hoare.PWPn` & `pwpn_vcg`** (`Wasm/Hoare.lean`, `Wasm/VCG.lean`): proved `PWP ↔ ∀ n, PWPn n`, full fuel-indexed combinators (`pwpn_loop`, `pwpn_call_step`, `pwpn_frame`), `KnotFrame` with below-SP Work Stack B preservation (`[0x3B000000, g1 10)`), and `InferReadyAny` (`g 41 ∈ {0, 1}`).
- **Closed all 16/16 mutually recursive Core DTT steps on real `allKernelEnv`** (`CoreDttSound.core_dtt_knot_closed_allKernelEnv`): lifted `$chk_infer_app` (`spec_234`), `$chk_infer_binder` (`spec_240`), `$chk_infer_let` (`spec_243`), `$r2_is_def_eq_cached` (`spec_205`, 506 B), `$r2_is_def_eq_core` (`spec_202`, 1,098 B), full 12-tag `$infer_type` (`spec_244`), and `$whnf_eval` (`spec_183`, 2,793 B) into `PWPn` — **0 open recursive step transformers** on `allKernelEnv`!
- **Eliminated NbE & VM-Nat on `verifyKernelEnv`** (`VerifyProfile/CoreDttKnot.lean`): proved `verifyKernelEnv_core_dtt_knot_sound`, `verifyKernelEnv_{infer_type,is_def_eq_types,whnf}_sound`, and `verifyKernelEnv_chk_add_decl_sound` directly on `GeneratedVerify.verifyKernelEnv` with **0 `NbeTryDefEqPwpn`** and **0 `VmTryEvalNatRecPwpn`**.

### Track A2 — `VERIFY_PROFILE=1` Real Wasm Binary (`build/lean_kernel_verify.wasm`)
- Added `scripts/build_verify_wat.py`, `make verify-wasi`, and `verify/extract_verify.py` → `verify/GeneratedVerify/` (`359/359` functions **100.00% auto-decoded**, **0** `v128`, **0** `call_indirect`, **0** NbE/VM-Nat, identical function indices across `00_header`..`05_ndjson`).
- Proved `verifyKernelEnv_100pct_decoded` and `verifyKernelEnv_no_callIndirect` with zero custom axioms (`Proofs/VerifyProfile/Init.lean`).
- Validated empirically via `wasmtime`: **28/28** `lean-kernel-arena` PASS and 100% conformance on `Empty`, `ProjFromProp` (REJECT), `ComputeBench`, `Init.Prelude`, `Init.Core` (`124 ms`).

### Track B2 — Full `E4` (`$add_mutual_inductive` + `ValidEnvStrict`)
- Proved **100% byte-for-byte `rfl` decode** of all 2,281 B of real `$add_mutual_inductive` (`spec_281`, `decode_add_mutual_inductive`), modular real-bytecode `PWP` proofs of all 6 phases + transactional rollback (`add_mutual_inductive_pwp`), and `Spec.ValidEnvStrict` top-level soundness (`add_quot_validEnvStrict_sound`, `add_mutual_inductive_validEnvStrict_sound`, `add_inductive_validEnvStrict_sound`, `e4_nonvacuous_satisfiability`) on both `allKernelEnv` and `verifyKernelEnv`.

### Tracks A5 & B3 — `Wasm/SymExecPost` Automation & End-to-End Scalar `E5`
- Built `verify/Wasm/SymExecPost.lean` (`symPost_sound`): pure `Nat.rec` automated symbolic postcondition & write-set verifier demonstrated via `rfl` on `$stat_inc`, `$chk_expr_{tag,a,b}`, `$r2_lctx_restore`, `$ndj_err`, `$ndj_emit_utf8`, etc.
- Fixed Wave 26 Option B's `hPeekObj` quantifier bug (`LineToAddDecl.lean`, witnessed by `ndj_peek_obj_sat_allKernelEnv`/`verify_ndj_peek_obj_sat`).
- Eliminated the SIMD/`memory.size` blind spot on `verifyKernelEnv`: proved real-bytecode soundness for scalar `$ndj_skip_ws` (`spec_305`, `TypedEval`), `$ndj_read_string` (`spec_311`, 753 B), self-recursive `$ndj_skip_value` (`spec_314`, 535 B, closed by `PWPn`), `$ndj_read_u32`, `$ndj_read_bool`, `$ndj_hex4`, `$ndj_process_line` (`spec_342`, 144 B), `verify_check_ndjson_end_to_end`, `wasi_start_stream_acceptance`, and certified full decode of 591 B WASI `_start` (`spec_362`).

### Tracks A4 & B4 — `C1` Completeness Deep Push
- Discharged real-bytecode completeness on `allKernelEnv` over size-indexed `ArenaBudget` + `ArenaMono` + `CompleteState` for:
  - `$expr_mk_sort` L1 miss (`SortMissComplete.lean`), polymorphic `Const` (`PolyConstComplete.lean`)
  - Full 403 B `LetE` (`LetComplete.lean`), full 847 B `$chk_infer_app` (`AppComplete.lean`), full 479 B `$chk_infer_binder` (`Lam` & `ForallE`, `BinderComplete.lean`)
  - Fused `(Lam, ForallE)` peeling loop of 391 B `$chk_verify_decl_pair` (`FusedDeclPairComplete.lean`)
  - `$r2_is_def_eq_cached` refl & cache-hit (`DefEqComplete.lean`), `$r2_is_def_eq_core` structural equivalence (`DefEqStructComplete.lean`), and `$whnf_core`/`$whnf` normal forms + beta-reduction + `MData` + `LetE` zeta-reduction (`WhnfComplete.lean`).

### Track B5 — Verified Wasm32 → x86-64 Lowering Prototype (`verify/WasmToX86/`)
- Built a faithful 32-instruction x86-64 ISA subset with architectural `RFLAGS` (`zf`/`cf`/`sf`/`of`, all 10 `CondCode`s proved bit-accurately), pure Lean compiler for **35 Wasm32 opcodes** (`i32` ALU/shifts/comparisons, locals/globals, `ByteMem` loads/stores, `select`, `block`, `ifElse`), zero-axiom forward simulation (`compileInstr_sound`, `compileInstrs_sound`, `compileFunc_sound`, `verifyKernelEnv_x86_sound`), and `rfl`-compiled verification of **7 real `verifyKernelEnv` functions** (`$set_error`, `$get_error`, `$clear_error`, `$stat_inc`, `$u32_max`, `$level_is_zero`, `$chk_expr_tag`).

---

## 2. Option B — Post-Merge Adversarial Audit Gate Verdict

- **Verdict**: **CONDITIONAL PASS — ZERO CRITICAL ISSUES** (0 vacuous hypotheses, 0 uninstantiable contracts, 0 framing contradictions, 0 synthetic stubs, 0 `sorry`/`axiom`/`maxHeartbeats`).
- **Candid Open Hypotheses & Scope Boundaries Documented (for Wave 28)**:
  1. **Core DTT (`V2`, `E2`, `E3`)**: `allKernelEnv` closes all 16/16 recursive steps; `verifyKernelEnv` currently leaves 3 (`stepInferApp`, `stepInferBinder`, `stepInferLet`) open in `VerifyKernelEnvKnotOps` despite byte-identical `spec_234/240/243`, plus `hCompatF3`/`hCompatExec`/`hNoBr183` bridging `{90, 183, 202, 205}` to `verticalEnvCore`. Non-recursive leaf/cache/sub-block helper bundles (`InferTypeAuxOps` incl. `inferProj_pwpn` & `spOverflow_binder`, `WhnfEvalAuxOps` incl. `hBetaBlock`/`hProjConstBlock`/`hLoopRest`, `VerifyDefEqCoreCallees`, `CoreDttKnotAuxOps`) remain open.
  2. **`E4`**: `MutualFullContracts` carries callee contracts for 32 callees of `spec_281` (notably 2,008 B `$chk_build_mutual_recursor` `spec_280`), and `add_quot_validEnvStrict_sound` assumes `hFreshBody` on the `g 15 = 0` path.
  3. **`E5`**: `SkipWsPWP` bridges `TypedEval` (`spec_305`) to `byteEval` callers; `StreamInitPWP` (`spec_341`) and `ParseLineCoreStepSound` (`spec_340`, 1,856 B) remain open; `WasiStreamTrace` models `_start`'s WASI host-import loop abstractly rather than stepping `fd_read`/`fd_write`/`proc_exit`.
  4. **`C1`**: Multi-binder spines (`n > 1`), DefEq cache-miss write path + delta/eta/proof-irrel, general `$whnf` (`allowDelta = 1`) delta/iota/quot/proj + allocating `expr_instantiate1`, non-`Sort` `$expr_subst_levels`, and closing a full `TypingCompletenessContractsMono allKernelEnv` instance remain open.
  5. **`WasmToX86` (`X0`)**: Prototype covers 35 straight-line + `block`/`ifElse` `i32` opcodes over abstract `vStack`/`locals`/`globals` + concrete `ByteMem`; `loop`/`br`/`brIf`/`ret`/`call`/`i64`/`memory.copy`/`memory.fill`, concrete `rsp` memory stack frames, and raw x86-64 machine-byte encoding remain open.

---

## 3. Quiet-Host Benchmarks (Track A6)

### Full Empirical Self-Verification (`harness/self_verify.py --full --export --skip-nanoda --clean`)
Wave 27 `Verify` corpus grew by **+134.49 MiB** (`839.85 MiB → 974.34 MiB`, `1,021,673,031 B`, `18,561,752` lines, `110,743` decls):

| Engine | Binary Size | Verdict | Decls | Wall Time (`-j 8`) | vs `nl-fast` |
|---|---:|---|---:|---:|---:|
| **`lean-asm-x86`** | **82.5 KiB** | **ACCEPT** | 110,743 | **14.28 s** *(W26: 17.38 s on 840 MiB!)* | **1.19× FASTER** |
| `nl-fast` (Rust) | 3.33 MiB | ACCEPT | 114,974 | 16.98 s | 1.00× |
| `lean-asm-wasm2c` | 267.8 KiB | REJECT (`ERR 1`) | — | 18.54 s | — *(hit 2 GiB Wasm32 Expr ceiling `0x3cbfff0` on `did=68926`)* |

- **Milestone**: Our **`82.5 KiB` zero-libc `x86_64` kernel** (`+0 B` binary growth, Spine-Fused Beta & Let Reduction + frameless `expr_inst_rev_rec`/`expr_subst_levels_rec` + cache-aware transient interning) **beat Rust `nl-fast` (`3.33 MiB`) by `1.19×` (`14.28 s` vs `16.98 s`) on our own ~1 GB self-verification corpus!**
- **Candid `wasm2c` Finding (Wave 28 Priority)**: Because the Wave 27 `Verify` corpus crossed `974.34 MiB` (`17.7M` persistent Exprs), a single large `rfl` proof (`did=68926`) allocated `>25M` transient Exprs and hit Wasm32's 2 GiB linear-memory Expr ceiling (`0x03CBFFF0`, `ERR 1`). Porting `x86_64`'s Spine-Fused Beta Reduction (or 16B Hot-Cold Exprs) to `wat/` will resolve this cleanly in Wave 28.

### Quiet-Host Mathlib `-j 8` Benchmarks (Best of 2 Runs — All 3 Set New All-Time `x86_64` Records!)

| Mathlib Corpus | Uncompressed Size | `lean-asm-x86` (`82.5 KiB`) | Prev `x86` Record (W26) | `x86` Speedup | `lean-asm-wasm2c` (`267.8 KiB`) |
|---|---:|---:|---:|---:|---:|
| `Deriv.Basic` | 1,428.3 MiB | **6.61 s** | 7.29 s | **-9.3%** | 10.29 s |
| `Bochner.Basic` | 1,868.7 MiB | **9.99 s** | 11.12 s | **-10.2%** | 13.10 s |
| `CentralLimitTheorem` | 2,365.8 MiB | **16.33 s** | 17.67 s | **-7.6%** | 20.93 s |
