# Wave 26 Report — Zero Audit Vacuities, Core DTT Mutual-Recursion Knot, Real Indirect-Call Table, Size-Indexed `C1` & All-Time `x86_64` Speed Records

- **Date**: 2026-12-13
- **Bound Binary**: `build/lean_kernel_wasi.wasm` (`111.8 KiB`, `WASM_SHA256 = 82b5b47e5dd43e1837c2bf8c2bb49f2dd9595c74f01aeb8732e4f6c065a9042d`)
- **Pure x86-64 Binary**: `x86_64/build/lean-asm-x86` (`82.5 KiB`, zero-libc, `+0 B` vs Wave 25)
- **Verification Gate (`make gate`)**: **474/474** Lean jobs, **280/280** audited theorems within `{propext, Classical.choice, Quot.sound}`, **0** `sorry`, **0** `maxHeartbeats` overrides, **0** synthetic bytecode stubs (`verify/audit_satisfiability.py`), `SYNC OK: 19/19`, **48/48** Wasm32 semantics tests (`0` divergences vs `wasmtime`), **6/6** 5-way differential conformance.

---

## 1. Established Formal Verification Guarantees (Wave 26)

### Track 1 — Eliminated All 6 Wave 25 Option A & Option B Audit Vacuities
All 6 framing/contract vacuities flagged by Wave 25's Option A (`Wave24Audit.lean`) and Option B audits are fixed and mechanically proved satisfiable on the real `Generated.All.allKernelEnv` with **zero custom axioms**:
1. **`VerticalCore.lean:164,170`**: Fixed `numParams := 4 → 5` for `$r2_inst_rev_closed_rec` (131) and `$r2_abstract_range_rec` (135). Proved full `subEnv_verticalEnv_allKernelEnv : SubEnv verticalEnv allKernelEnv` (`Wave24Audit.lean`).
2. **`DeclMonoInv` & `MonoFrame` (`MonoContracts.lean`, `MonoAddDeclPhases.lean`, `MonoAddDecl.lean`)**: Dropped `[0x2C, 0x3C)` from the frozen memory frame (allowing both `[0x2C, 0x38)` lctx-cache epoch writes at `0x34` by `$r2_lctx_push`/`$r2_lctx_restore` — caught by Wave 26 Option B — and `[56, 60)` speculative defeq budget writes at `0x38` by `spec_205`), tightening `hlpBuf` to `0x3C ≤ lpsOff.toNat`. Proved `declMonoInv_preserves_budget56_mod`.
3. **`AppOps.statInc_pwp` (`InferAppBinder/AppOps.lean`, `AppSpineLoops.lean`)**: Relaxed from `st1.mem = m` to stat-region `[0x18, 0x2C)` framing. Proved `statInc_pwp_allKernelEnv` on real `spec_7` (`$stat_inc`).
4. **`NdjsonEntry/LineToAddDecl.lean`**: Replaced `ExtendsVerticalEnv` with `SubEnv verticalEnvCore`; proved `ndj_line_env_satisfiable_allKernelEnv`.
5. **`ParAcyclicity/Main.lean`**: Bounded `hallValid` by `exprMaxEntries` (instead of `0x015FFFF0`); proved `par_arenaValid_hallValid_satisfiable_initMem`.
6. **`WhnfProjIota.lean`**: Replaced unconstrained universal return values with `CallReturns1` ties on `WhnfProjEnv`/`WhnfIotaEnv`/`WhnfQuotEnv`; proved `allKernelEnv_satisfies_whnfProjEnv`, `allKernelEnv_satisfies_whnfIotaEnv`, `allKernelEnv_whnfQuotEnv_hIsQuotMk`, and non-vacuity witness `recFindRuleReturns_allKernelEnv_zero` on real `spec_179`.

### Track 2 — Fuel-Indexed Core DTT Mutual-Recursion Knot on Real `allKernelEnv`
- Added `verify/Proofs/CoreDttSound/RecursionKnot.lean` (548 LOC):
  - Fuel-indexed partial-correctness calculus `PWPn` with `pwpn_call_step` and unbounded extraction `byteExecRaw_of_forall_pwpn`.
  - `KnotFrame` (permitting stats `[0, 0x2C)`, lctx cache `[0x2C, 0x38)`, and defeq budget `[56, 60)`).
  - Zero-axiom `allKernelEnv_satisfies_knotBytecodeEnv` matching all 20 Core DTT `FuncId.*` bindings in `allKernelEnv` by `rfl`.
  - Discharged all **9** real-bytecode wrapper/dispatch functions (`$chk_infer_lam`, `$chk_infer_forall`, `$chk_infer_type`, `$chk_infer_type_only`, `$r2_is_def_eq`, `$r2_is_def_eq_types`, `$chk_is_def_eq_types`, `$chk_whnf`, `$r2_whnf`) on `allKernelEnv`.
  - Proved `core_dtt_mutual_recursion_knot_allKernelEnv` and unbounded `byteExecRaw` extraction theorems (`allKernelEnv_infer_type_knot_sound`, `allKernelEnv_is_def_eq_types_knot_sound`, `allKernelEnv_whnf_knot_sound`, `allKernelEnv_core_dtt_knot_unbounded`) wired into `ZeroContracts.lean` and `CoreDttSound.lean`.

### Track 3 — Real Wasm Section 9 Indirect-Call Table & 7 `rfl` Bytecode Slice Links
- Extended `verify/extract_all.py` to parse Wasm Section 9 (Element section) and populate `Generated.All.allKernelEnv` with real indirect-call table bindings:
  - `tableSlotKey 0 0 → spec_370` (`$nbe_try_def_eq`)
  - `tableSlotKey 0 1 → spec_389` (`$vm_try_eval_nat_rec`)
- Deleted trap-based `pwp_callIndirect_none` from `RealDefEqCore.lean` and `DefEqCached.lean`, replacing it with explicit `RealDefEqCoreCallees.hNbeTryDefEq` and zero-axiom `RealDefEqCoreBytecodeEnv.hTab0` (`rfl`).
- Aligned all hand-transcribed bytecode snippets to exact real locals/branch depths and proved **7** kernel-checked `rfl` `Decode.decodePrefix` slice theorems linking them verbatim to `spec_*.rawBytes` in `allKernelEnv`:
  - `decode_whnf_delta_step_slice` (`WhnfDelta.lean`)
  - `decode_chk_infer_proj_field_loop_slice`, `decode_infer_type_proj_dispatch_slice` (`InferProj.lean`)
  - `decode_ctor_field_univ_guard_slice`, `decode_subsingleton_init_slice` (`UnivConstraints.lean`)
  - `decode_rec_rule_store_slice`, `decode_rec_decl_store_slice` (`RecursorRules.lean`)

### Track 4 — Size-Indexed `C1` Completeness & Cache-Miss Discharges
- Parameterized `TypingCompletenessContractsMono envM (lStep eStep : VExpr → Nat)` by expression-size step bounds (eliminating Wave 25 Option B's constant-budget warning).
- Extended `subVertical_allKernelEnv` from 31 → **46** real functions (`rfl`).
- Discharged real-bytecode cache-miss `$infer_type` completeness on `allKernelEnv` for `FVar`, `Sort` (L1 hit), `Const` (mono & no-lp poly), `MData`, and `App`/`Lam`/`ForallE` dispatch+epilogue (`Proofs/Completeness/Completeness.lean`).

---

## 2. Option B — Post-Merge Adversarial Audit Gate Verdict

- **Initial Audit**: **CONDITIONAL PASS** — caught 1 residual framing bug: `DeclMonoInv` / `MonoFrame` (`MonoContracts.lean:44,91`) still froze `[0x2C, 0x38)`, which real `$r2_lctx_push` (`spec_119`) and `$r2_lctx_restore` (`spec_120`) mutate at `0x34` on binders.
- **Post-Fix Verdict**: **PASS (0 CRITICAL issues)** — dropped `memAgreeOn m0 m 0x2C 0x38` from `DeclMonoInv` and `MonoFrame` and re-verified `make gate` (**474/474** jobs, **280/280** audited theorems).
- **Exact Open Hypotheses & Audit Warnings Documented for Wave 27**:
  1. `CoreDttKnotStepContracts` (`RecursionKnot.lean`): 7 non-wrapper step transformers (`step_inferType`, `step_inferApp`, `step_inferBinder`, `step_inferLet`, `step_defEqCore`, `step_defEqCached`, `step_whnfEval`) remain open in `PWPn` (and `FuelInferSound` will need `g 41 ∈ {0, 1}` when wiring `$infer_type_only`).
  2. `RealDefEqCoreCallees` (`RealDefEqCore.lean`): callee `PWP` contracts including `hNbeTryDefEq` (from `spec_370` NbE body) remain open.
  3. `C1` (`Completeness/AuditDischarge.lean`): `$chk_infer_app`/`$chk_infer_binder` bodies, `$expr_mk_sort` L1 miss, polymorphic `Const` with level params in `d.type`, `LetE`, general `$whnf`, `$is_def_eq_types`, and the fused `(Lam, ForallE)` loop remain open.
  4. `LineToAddDecl.lean:225`: pre-existing Wave 24 quantifier-scope bug in `ndj_parse_decl_core_sound`'s `hPeekObj` (`∀ m0 g0, ... → m' = m0`; does not affect `ndj_process_line_core_decl_sound` or `check_ndjson_core_decl_sound`).

---

## 3. Quiet-Host Benchmarks (Tracks 5 & 6)

### Full Empirical Self-Verification (`harness/self_verify.py --full --export --skip-nanoda --clean`)
Wave 26 `Verify` corpus: **839.85 MiB** (`880,650,195 B`, `16,055,052` lines, `+9.83 MiB` vs Wave 25's `830.02 MiB`).
Fixed `harness/self_verify.py` so `Overall: 100% PASS (ALL ACCEPT & MATCH)` exits `0` without false-failing on `nl-fast`'s sub-decl counting convention.

| Engine | Binary Size | Verdict | Decls | Wall Time (`-j 8`) | vs `nl-fast` |
|---|---:|---|---:|---:|---:|
| **`lean-asm-x86`** | **82.5 KiB** | **ACCEPT** | 106,303 | **17.38 s** *(W25: 17.85 s)* | 0.88x |
| **`lean-asm-wasm2c`** | **267.8 KiB** | **ACCEPT** | 106,309 | **20.30 s** *(W25: 20.98 s)* | 0.76x |
| `nl-fast` (Rust) | 3.33 MiB | ACCEPT | 110,371 | 15.38 s | 1.00x |

### Quiet-Host Mathlib `-j 8` Benchmarks (Best of 2 Runs)
Track 5 root-caused Wave 25's `x86_64` Mathlib regression to sticky `g_trans_app_mask > 0xFFFF`, fixed it with grace-decay reclaim (`pvd_heavy_grace = 6`) + frameless L1/L2 cache-hit fast paths + inline JIT quick filters + direct-threaded `Nat.beq`/`Nat.mod`, smashing **all three Wave 24 all-time records** with `+0 B` binary growth. Track 6 optimized 8 unverified WAT helpers (`0` hand-verified functions modified, `0` index shifts).

| Mathlib Corpus | Uncompressed Size | `lean-asm-x86` (`82.5 KiB`) | Prev `x86` Record (W24) | `x86` Speedup | `lean-asm-wasm2c` (`267.8 KiB`) |
|---|---:|---:|---:|---:|---:|
| `Deriv.Basic` | 1,428.3 MiB | **7.29 s** | 7.84 s | **-7.0%** | 10.21 s |
| `Bochner.Basic` | 1,868.7 MiB | **11.12 s** | 11.69 s | **-4.9%** | 13.11 s |
| `CentralLimitTheorem` | 2,365.8 MiB | **17.67 s** | 18.68 s | **-5.4%** | 20.61 s |

### Standalone CLI 5-Way Differential Benchmark (Median of 3 Runs, 6/6 MATCH)
- `ComputeBenchHard` (`151.0 KiB`, 82 decls): `x86` **14.48 ms** vs `nl-fast` `158.21 ms` (**10.93x faster**), `wasm2c` `78.46 ms` (**2.02x faster**).
- `Init.Core` (`6.2 MiB`, 3,477 decls): `x86` **54.72 ms** vs `nl-fast` `110.76 ms` (**2.02x faster**), `wasm2c` `78.01 ms` (**1.42x faster**).
