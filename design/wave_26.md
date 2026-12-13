# Wave 26 Design — Eliminate All Option A/B Audit Vacuities, Core DTT Mutual-Recursion Knot, Real Indirect-Call Table (`$nbe_try_def_eq`) + `rfl` Slice Links, Size-Indexed `C1` Completeness & `x86_64` / `wasm2c` Speed Records

**Baseline (`main` @ `5519335`)**:
- `make gate`: **472/472 jobs**, **254/254 audited theorems**, **0 `sorry`**, **0 `set_option maxHeartbeats`**, **0 synthetic stubs** (`audit_satisfiability.py`), **397/405** Wasm functions auto-decoded (`SYNC OK: 19/19`), **48/48 vs `wasmtime`**, **28/28 arena**, **6/6 diff**.
- **Permanent 830.02 MiB Wave 25 `Verify` self-verification (`-j 8`)**: **100% ACCEPT on BOTH kernels** (`x86_64` `17.85 s`, `wasm2c` `20.98 s`, `nl-fast` `15.16 s`).
- **Quiet-host `-j 8` Mathlib benchmarks**: `Deriv` `x86_64` `8.80 s` / `wasm2c` `9.10 s`; `Bochner` `x86_64` `13.50 s` / `wasm2c` `12.96 s`; `CentralLimitTheorem` `x86_64` `22.24 s` (regressed +3.56 s from W24 `18.68 s`) / `wasm2c` `20.22 s` (`nl 4t` `20.74 s`).

---

## Workflow Upgrades for Wave 26
1. **Zero Cold-Build Tax**: Each proving track seeds its branched worktree's `.lake` cache via `cp -al /home/ai/lean_asm_kernel/verify/.lake verify/.lake` (<1 s, ~0 extra disk) and runs `lake build -j 2` to keep RAM well under 31 GiB.
2. **Option B Post-Merge Adversarial Audit Gate**: Runs on the merged Wave 26 diff right after `make gate` passes, before updating `OBLIGATIONS.md`, writing `report/wave_26.md`, and pushing.

---

## Six Strictly Disjoint Parallel Tracks

### Track 1 — Eliminate All Option A & Option B Audit Vacuities (`V2` / `E3` / `E5` / `P0`)
- **Owned files**: `verify/Proofs/VerticalF3Split/MonoContracts.lean` (+ `Mono*.lean` callers of `DeclMonoInv`), `verify/Proofs/InferAppBinder/AppOps.lean` (+ `App*.lean` callers), `verify/Proofs/VerticalCore.lean`, `verify/Proofs/NdjsonEntry/LineToAddDecl.lean`, `verify/Proofs/ParAcyclicity/Main.lean`, `verify/Proofs/WhnfDefEqSound/WhnfProjIota.lean`, `verify/Proofs/Audit/Wave24Audit.lean`.
- **Deliverables**:
  1. Split `DeclMonoInv` (`MonoContracts.lean:44`) around `[56, 60)` (`0x38` speculative defeq budget word) so `DefEqCachedMonoContractFor` is satisfiable on `allKernelEnv` for arbitrary `m_pre`.
  2. Relax `AppOps.statInc_pwp` (`InferAppBinder/AppOps.lean:76-80`) from `st1.mem = m` to stat-region framing (`memAgreeOutside`), and fix `VerticalCore.lean:164,172` (`numParams := 5` for funcs `131`/`135`) so `SubEnv verticalEnv allKernelEnv` holds!
  3. Fix `NdjsonEntry/LineToAddDecl.lean` (`ExtendsVerticalEnv` → `SubEnv`), `ParAcyclicity/Main.lean` (`hallValid`: `x.toNat < exprMaxEntries` / reachable), and `WhnfProjIota.lean` (`WhnfProjEnv.hEnvFind`, `WhnfIotaEnv.hFindRule`, `WhnfQuotEnv.hIsQuotMk` properly tied to `(nm, m, g)`).
  4. Update `Wave24Audit.lean` so every fixed contract is now mechanically verified **satisfiable** (0 axioms) on `allKernelEnv`!

### Track 2 — Close Core DTT Mutual-Recursion Knot on Real `allKernelEnv` (`V2` / `E3`)
- **Owned files**: NEW `verify/Proofs/CoreDttSound/RecursionKnot.lean`, `verify/Proofs/CoreDttSound/ZeroContracts.lean`, `verify/Proofs/CoreDttSound.lean`.
- **Deliverables**:
  1. Prove fuel-indexed `PWP` mutual soundness closing `infer_type` ↔ `chk_infer_{app,binder,let}` ↔ `is_def_eq_types` ↔ `whnf` on real `Generated.All.allKernelEnv` for the Core DTT fragment (with zero synthetic stubs and zero reliance on `AppOps.statInc_pwp`'s old `st1.mem = m`!).
  2. Wire the fuel-indexed Core DTT soundness theorem cleanly into `ZeroContracts.lean` / `CoreDttSound.lean`, documenting candidly the exact remaining non-recursive leaf/cache/WHNF hypotheses (if any).

### Track 3 — Real Indirect-Call Table (`tableSlotKey 0 0` → `$nbe_try_def_eq`) + `rfl` Slice Links (`E2` / `E4`)
- **Owned files**: `verify/extract_all.py`, `verify/Proofs/WhnfDefEqSound/RealDefEqCore.lean`, `verify/Proofs/WhnfDefEqSound/DefEqCached.lean`, `verify/Proofs/WhnfDefEqSound/WhnfDelta.lean`, `verify/Proofs/InferAppBinder/InferProj.lean`, `verify/Proofs/E4InductQuot/UnivConstraints.lean`, `verify/Proofs/E4InductQuot/RecursorRules.lean`.
- **Deliverables**:
  1. Extend `verify/extract_all.py` to export the Wasm indirect-call table (`tableSlotKey 0 0 = $nbe_try_def_eq`) into `Generated.All.allKernelEnv` (keeping `check_sync.py` passing!), and update `RealDefEqCore.lean` / `DefEqCached.lean` to handle `.callIndirect 0 0` via an explicit, realistic `$nbe_try_def_eq` soundness contract instead of `pwp_callIndirect_none` trap!
  2. Add mechanical `rfl` slice theorems linking the hand-transcribed instruction snippets in `WhnfDelta.lean`, `InferProj.lean`, `UnivConstraints.lean`, and `RecursorRules.lean` directly to the extracted `spec_*` / `Generated.Decoded.*` bodies.

### Track 4 — Completeness `C1`: Size-Indexed Budgets (`VExpr → Nat`) & Core Cache-Miss Discharges
- **Owned files**: `verify/Proofs/Completeness/{DeclStep,DeclComplete,AuditDischarge,CoreTypingComplete}.lean`, `verify/Proofs/Completeness.lean`.
- **Deliverables**:
  1. Fix Option B's `TypingCompletenessContractsMono` warning by parameterizing allocation budgets by expression size (`lStep eStep : VExpr → Nat`) instead of global constants.
  2. Discharge cache-miss `inferTypeComplete` directly from real Wasm32 bytecode on `allKernelEnv` for Core DTT constructors (`Sort`, `FVar`, `Const`, `MData`, and as many of `App`/`Lam`/`ForallE` as cleanly fit under 550 LOC/file), reporting candidly what remains open for `C1`.

### Track 5 — Pure `x86_64` Speed Recovery & New Record (`CLT < 18.5 s`, `Verify < 16 s`)
- **Owned files**: `x86_64/` ONLY (100% decoupled from `wat/`).
- **Deliverables**:
  1. Recover the Wave 25 Mathlib regression (`Deriv` `7.84 → 8.80 s`, `Bochner` `11.69 → 13.50 s`, `CLT` `18.68 → 22.24 s`) caused by loading/comparing `g_trans_app_mask` inside `whnf_impl`'s tightest hot path (e.g., hoist the L2-enabled check into a register / separate heavy-mode dispatch or `par_verify_decl` flag without touching Mathlib's L1 hot path!).
  2. Hit quiet-host targets: **`Deriv ≤ 7.8 s`, `Bochner ≤ 11.7 s`, `CentralLimitTheorem ≤ 18.5 s`**, AND **830 MiB `Verify ≤ 16.0 s`**, binary **`< 90 KiB`**, 19/19 guard canaries, 28/28 arena, 6/6 diff.

### Track 6 — `wasm2c` Speed (`Verify < 18 s`, `CLT < 19.5 s`) & `self_verify.py` Normalization
- **Owned files**: `wat/` (unverified/helper functions ONLY — zero edits to hand-verified functions, zero function/global index shifts!), `harness/self_verify.py`.
- **Deliverables**:
  1. Speed up `wasm2c` on 830 MiB `Verify` (`20.98 s → < 18.0 s`, e.g., eliminating the `Prefix.lean` Phase-2 straggler) and `CLT` (`20.22 s → < 19.5 s`) without modifying any hand-verified function or shifting indices.
  2. Update `harness/self_verify.py` so `Overall: PASS` checks 100% `ACCEPT` (exit 0) across all available engines and exact decl-count agreement between `lean-asm-wasm2c` & `lean-asm-x86` (within the known 6-decl `Quot` counting difference) without false-failing on `nl-fast`'s inductive/ctor sub-decl count convention.
