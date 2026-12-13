# Wave 25 Design — Non-Vacuous Universal Core DTT Soundness on Real `allKernelEnv`, Eliminate Remaining Stubs, Close `P0`, Discharge `C1` & 100% Self-Verification of 803 MiB Wave 24 `Verify`

**Baseline (`main` @ `2e205f2`)**:
- `make gate`: **450/450 jobs**, **233/233 audited theorems**, **0 `sorry`**, **0 `set_option maxHeartbeats`**, **397/405** Wasm functions auto-decoded (`SYNC OK: 19/19`), **48/48 vs `wasmtime`**, **28/28 arena**, **6/6 diff**.
- **Concrete witnesses on real `allKernelEnv`**: `witness_polyIdAx_allKernelEnv_assumption_free` and `witness_betaId_allKernelEnv_assumption_free` execute real Wasm32 `$chk_add_decl` from `postInitMem` with **0 assumptions** (no `hAddExec`).
- **Permanent self-verification benchmark (`harness/self_verify.py`)**:
  - Wave 23 `Verify` (`770.91 MiB`, `103,658` decls): **100% PASS** (`wasm2c` `17.64 s`, `x86_64` `18.39 s`).
  - Wave 24 `Verify` (`803.15 MiB`, `109,303` decls, now including Track 7's 71-function `AddDeclExec.lean` `rfl` proofs): `nl-fast` `20.75 s` ACCEPT; `wasm2c` `ERR 4` (`20.03 s`), `x86_64` timeout (`>60 s`).
- **Quiet-host `-j 8` Mathlib benchmarks**: `x86_64` (`82.5 KiB`) #1 fastest everywhere (`Deriv` `7.84 s`, `Bochner` `11.69 s`, `CentralLimitTheorem` `18.68 s`); `wasm2c` CLT regressed `20.30 s → 24.54 s` after L2 WHNF cache changes.

---

## Core Wave 25 Objectives (Concrete Guarantees Only — No Estimated Percentages)

1. **Universal Core DTT Soundness on Real `allKernelEnv` (`V2`)**: Generalize `VerticalF3` from exact `ExtendsVerticalEnv` + no-allocation `F3Contracts` to `SubEnv verticalEnv allKernelEnv` + monotone `ArenaMono A A'`, replace all remaining synthetic stubs (`DefEqCachedBytecodeEnv`), close the Core DTT mutual-recursion knot, and instantiate the universal soundness theorem directly on **`witness_polyIdAx_allKernelEnv_assumption_free`** and **`witness_betaId_allKernelEnv_assumption_free`**.
2. **Close `P0` (`DISCHARGED`)**: Discharge the final `"Nat"`/`"String"` interned-name probe equality in `ParEnv` on real `allKernelEnv`.
3. **Discharge `C1` (`TypingCompletenessContracts`)**: Relax `TypingCompletenessContracts` to monotone `ArenaMono` + `ArenaBudget` and discharge Core DTT `ensureSortComplete`, `inferTypeComplete`, and `verifyPairComplete` from real bytecode on `allKernelEnv`.
4. **100% Self-Verification of the 803.15 MiB Wave 24 `Verify` Corpus (`< 20 s` on BOTH Kernels)**: Fix `wasm2c` `ERR 4` + recover `wasm2c` CLT `< 20.0 s`, and fix `x86_64`'s `>60 s` timeout on `AddDeclExec.lean` while preserving/improving `x86_64`'s #1 Mathlib speed crown.

---

## Seven Conflict-Free Parallel Tracks + Post-Merge Adversarial Audit Gate

### Track 7 — Adversarial Proof Auditor (Option A, Parallel)
- **Owned files**: NEW `verify/Proofs/Audit/Wave24Audit.lean`, NEW `verify/audit_satisfiability.py` (read-only audit of all existing modules; zero edits to Tracks 1–6's files).
- **Deliverables**:
  1. Adversarially audit Wave 24's new modules (`E4InductQuot`, `NdjsonEntry`, `WhnfDefEqSound/{WhnfDelta,WhnfProjIota,DefEqEtaProofIrrel}`, `InferAppBinder/InferProj`) and all 233 theorems in `verify/CheckAxioms.lean` for any hidden vacuous hypotheses, synthetic decode stubs, contradictory `ModuleEnv` assumptions, or un-instantiable no-allocation (`st'.globals = g`) postconditions.
  2. In `verify/Proofs/Audit/Wave24Audit.lean`, mechanically prove `Generated.All.allKernelEnv` satisfiability (zero axioms) for every audited module's `ModuleEnv`/decode hypotheses, and emit a brutal, concrete list of every remaining open/unsatisfiable hypothesis for `verify/OBLIGATIONS.md`.
  3. Build `verify/audit_satisfiability.py` as a lightweight automated gate check scanning `verify/Proofs/` for forbidden synthetic stub patterns and verifying `Proofs.Audit.Wave24Audit` builds cleanly.

### Post-Merge Adversarial Audit Gate (Option B, Sequential Before Push)
- After Tracks 1–7 merge onto `main` and `make gate` passes, run a dedicated post-merge adversarial audit subagent on the **merged Wave 25 diff** (Tracks 1–4's new `VerticalF3`, `RealDefEqCore`, `P0`, `RecursionKnot`, `C1` proofs) to verify zero vacuous hypotheses or synthetic stubs slipped in before final `OBLIGATIONS.md` update, `report/wave_25.md`, and `git push origin main`.

---

### Track 1 — `VerticalF3` Real-Executable Generalization (`SubEnv` + Monotone `ArenaMono`)
- **Owned files**: `verify/Proofs/VerticalF3Split/`, `verify/VerticalSoundnessF3.lean`, `verify/Proofs/CoreDttSound/ZeroContracts.lean`, `verify/Proofs/CoreDttSound.lean`.
- **Deliverables**:
  1. Generalize `ExtendsVerticalEnv` (`=`) to `SubEnv verticalEnv envM` (`∀ f s, verticalEnv f = some s → envM f = some s`) and prove **`subEnv_verticalEnv_allKernelEnv : SubEnv verticalEnv allKernelEnv`** (0 axioms).
  2. Generalize `F3Contracts` (`InferAppContract`, `InferBinderContract`, `InferLetContract`, `DefEqCachedContract`) and `chk_add_decl_f3_sound` from `st'.globals = g ∧ A'.exprValid = A.exprValid` to monotone **`ArenaMono A A'`**.
  3. Wire the real allocating bytecode proofs (`chk_infer_app_pwp`, `chk_infer_lam_pwp`, `chk_infer_forall_pwp`, `chk_infer_let_sound`) directly into `chk_add_decl_f3_sound` on `allKernelEnv`, and instantiate it directly on **`witness_polyIdAx_allKernelEnv_assumption_free`** and **`witness_betaId_allKernelEnv_assumption_free`** (mechanically proving every `ModuleEnv` hypothesis is satisfied by `allKernelEnv`).

### Track 2 — Replace `DefEqCachedBytecodeEnv` Stubs with Real `spec_202` / `spec_205` Bytecode Proofs (`E2`)
- **Owned files**: `verify/Proofs/WhnfDefEqSound/DefEqCached.lean`, NEW `verify/Proofs/WhnfDefEqSound/RealDefEqCore.lean`, `verify/Proofs/WhnfDefEqSound.lean`.
- **Deliverables**:
  1. Delete the synthetic `r2IsDefEqCoreStructInstrs` (21-instr) and `r2IsDefEqCachedStructInstrs` (17-instr) stubs from `DefEqCached.lean`.
  2. Prove soundness of the **actual auto-decoded `body_r2_is_def_eq_core` (`spec_202`) and `body_r2_is_def_eq_cached` (`spec_205`)** directly on `Generated.All.allKernelEnv` (2-way DefEq cache read/write + `0x38` speculative-budget guard + leaf/binding/const/proof-irrel/lazy-delta/eta dispatch) with **zero-axiom `allKernelEnv` satisfiability**.
  3. Document any remaining open callee contracts candidly (zero hidden/synthetic decode assumptions).

### Track 3 — Close `P0` (`DISCHARGED`) & Core DTT Mutual-Recursion Knot (`AppOps`/`BinderOps`/`LetOps`)
- **Owned files**: `verify/Proofs/ParAcyclicity/Main.lean`, NEW `verify/Proofs/ParAcyclicity/NatStrProbe.lean`, NEW `verify/Proofs/CoreDttSound/RecursionKnot.lean`.
- **Deliverables**:
  1. **Close `P0`**: Prove that `$chk_mk_name_u32x2(0, "Nat"/"String")` returns `ExprGraph.natName`/`strName` under `ArenaValid` + `NameTableValid`, yielding a zero-hypothesis `par_expr_decls_lt_allKernel_sound` on `Generated.All.allKernelEnv` so **`P0` moves to `DISCHARGED`**.
  2. **Mutual-Recursion Knot**: Prove fuel-indexed `PWP` mutual soundness closing `infer_type` ↔ `chk_infer_app`/`chk_infer_binder`/`chk_infer_let` ↔ `is_def_eq_types` ↔ `whnf` on `allKernelEnv` for the Core DTT fragment, eliminating the recursive callee assumptions in `AppOps`, `BinderOps`, and `LetOps`.

### Track 4 — Discharge `C1` (`TypingCompletenessContracts` over `ArenaMono` on `allKernelEnv`)
- **Owned files**: `verify/Proofs/Completeness/DeclStep.lean`, `verify/Proofs/Completeness/DeclComplete.lean`, `verify/Proofs/Completeness/AuditDischarge.lean`, NEW `verify/Proofs/Completeness/CoreTypingComplete.lean`.
- **Deliverables**:
  1. Relax `TypingCompletenessContracts` (`inferTypeComplete`, `verifyPairComplete`, `ensureSortComplete`) from `st'.globals = g` to monotone **`ArenaMono A A'` + `ArenaBudget`**.
  2. Discharge `ensureSortComplete` (for arbitrary Core DTT expressions with explicit `$whnf` fuel budget), `inferTypeComplete`, and `verifyPairComplete` directly from real Wasm32 bytecode on `allKernelEnv` (with mechanical `allKernelEnv` satisfiability), and list candidly whether any sub-contract remains open before flipping `C1` to `DISCHARGED`.

### Track 5 — `wasm2c` Self-Verify 803 MiB Wave 24 `Verify` (`< 20 s`) & Recover `CLT < 20 s`
- **Owned files**: `wat/` (surgical edits ONLY in unverified/helper functions — do NOT modify hand-verified functions or shift function/global indices!), `harness/self_verify.py`.
- **Deliverables**:
  1. Diagnose & fix `ERR 4` on the 803.15 MiB Wave 24 `Verify` export (`109,303` decls, including `Proofs.KernelWitness.AddDeclExec`) so `build/lean-asm-wasm2c -j 8` **ACCEPTS 100% of Wave 24 `Verify` in `< 20 s`** (faster than `nl-fast`'s `20.75 s`).
  2. Recover `wasm2c`'s Mathlib speed regression (`CLT` `24.54 s` → **`< 20.0 s`**, `Deriv` `9.88 s` → **`< 9.3 s`**, `Bochner` `14.31 s` → **`< 13.2 s`**) without hurting `Verify` self-verification speed (e.g., gating/sizing L2 WHNF cache & Phase-2 reclaim threshold cleanly).
  3. Confirm `28/28` arena + `6/6` diff + zero broken proofs on `verify/check_sync.py`.

### Track 6 — Pure `x86_64` Self-Verify 803 MiB Wave 24 `Verify` (`< 20 s`) & Hold #1 Speed Crown
- **Owned files**: `x86_64/` ONLY (100% decoupled from `wat/`).
- **Deliverables**:
  1. Profile & eliminate the `>60 s` timeout on `Proofs.KernelWitness.AddDeclExec` in the 803.15 MiB Wave 24 `Verify` export so `x86_64/build/lean-asm-x86 -j 8` **ACCEPTS 100% of Wave 24 `Verify` in `< 20 s`** (faster than `nl-fast`'s `20.75 s`).
  2. Preserve or improve pure `x86_64`'s #1 quiet-host Mathlib speed crown (`Deriv ≤ 7.8 s`, `Bochner ≤ 11.7 s`, `CentralLimitTheorem ≤ 18.7 s`, binary `< 90 KiB`, 19/19 guard canaries intact, `28/28` arena + `6/6` diff).

---

## Proof & Audit Hygiene (Enforced by `make gate`)
- **Zero synthetic/stubbed `ModuleEnv` decode assumptions**: every `ModuleEnv` / decode hypothesis MUST match the real extracted `Generated.All.allKernelEnv` and include a mechanical satisfiability theorem.
- **0 `sorry`** (never write the literal word `sorry` even in comments under `verify/`), **0 `set_option maxHeartbeats`**, every new `.lean` file **≤ 550 LOC**, strict `{propext, Classical.choice, Quot.sound}` allowlist.
- **Candid reporting**: report actual established guarantees, exact remaining hypotheses, and measured benchmark timings — no estimated percentages.
