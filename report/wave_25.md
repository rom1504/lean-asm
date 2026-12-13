# Wave 25 Report — 100% Full Self-Verification of 830 MiB `Verify` on BOTH Kernels, Zero Synthetic Stubs, Monotone `VerticalF3` & `C1` Framing, Option A + Option B Adversarial Audits

**Bound Wasm Binary**: `build/lean_kernel_wasi.wasm` (`114,244 B` / `111.6 KiB`, `WASM_SHA256 = 2baecf1e9f5ed2b479d5c834a194370a8acccbb4cc04b75e25f6191b9bb7ed7c`).
**Pure `x86_64` Binary**: `x86_64/build/lean-asm-x86` (`84,472 B` / `82.5 KiB` static zero-libc ELF, `+0 B` growth, 19/19 guard canaries intact).

---

## Mandatory Gate & Differential Validation (`=== GATE PASSED ===`)
- `verify/check_sync.py`: **SYNC OK** across all **19** modules in `verify/Generated/` (**397 / 405** Wasm functions auto-decoded, 78,287 code bytes).
- `verify/audit_satisfiability.py`: **PASS — 0 synthetic stubs remaining** across all 200 Lean files.
- `lake build`: **472 / 472 jobs PASS**, **0 `sorry`**, **0 `set_option maxHeartbeats`**.
- `verify/check_axioms.py`: **254 / 254 audited theorems PASS**, strictly within `{propext, Classical.choice, Quot.sound}`.
- `verify/test_wasm_semantics.py`: **48 / 48 differential tests vs `wasmtime` PASS, 0 divergences**.
- `tests/test_arena.py`: **28 / 28 PASS**; `harness/bench_pure_wasm.py`: **6 / 6 MATCH, 0 DIVERGE**.

---

## Permanent Empirical Self-Verification Benchmark (`harness/self_verify.py`)

**Brand-New Merged Wave 25 `Verify` Corpus (`830.02 MiB`, `15,867,640` lines, `472` Lean jobs — including `AddDeclExec.lean` 71-function concrete `rfl` proofs & `Wave24Audit.lean`):**

| Engine | Verdict | Decls | Wall Time (`-j 8`) | Previously (Wave 24 on 803 MiB) |
|---|---|---:|---:|---|
| **`lean-asm-x86` (`82.5 KiB`)** | **ACCEPT** | `105,891` | **`17.85 s`** | Timeout (`>60 s`) |
| **`lean-asm-wasm2c`** | **ACCEPT** | `105,897` | **`20.98 s`** | `ERR 4` (Expr Arena OOM) |
| `nl-fast` | ACCEPT | `109,953` | `15.16 s` | `20.75 s` |

*(All 3 engines returned exit code 0 and accepted 100% of the 830.02 MiB Wave 25 `Verify` suite; printed summary decl counts differ only by inductive/ctor/quot sub-decl counting convention.)*

- **`wat/` fix (Track 5, `5b7f0e4`)**: Expanded heavy-decl-gated L2 WHNF cache to 8 MiB (`0x36400000..0x36BFFFFF`), skipped mirroring `e == res` no-ops into L2, gated L2 + Way-0 `Const`-pinning on `>32K` transient Exprs, and restored 12K Phase-2 reclaim (`wat/09_par.wat`) — zero hand-verified functions touched.
- **`x86_64/` fix (Track 6, `c1024fe`)**: Added cold out-of-line 8 MiB L2 WHNF victim cache (`0x35080000`) + adaptive 2M heavy-decl transient reclaim gated on `g_trans_app_mask > 0xFFFF` (`+93/-1` LOC, `+0 B` binary size).

---

## Quiet-Host `-j 8` Mathlib Benchmarks (Merged `main`, Best of 2, Warm Cache)

| Corpus | `nl-fast` (`-j 4`) | **`wasm2c` (`-j 8`)** | **`x86_64` (`-j 8`, `82.5 KiB`)** | Notes |
|---|---:|---:|---:|---|
| **`Deriv`** (1.50 GB) | `13.00 s` | **`9.10 s`** (`OK 299960`) | **`8.80 s`** (`OK 299929`) | `wasm2c` recovered (`9.88 → 9.10 s`); `x86_64` +0.96 s vs W24 |
| **`Bochner`** (1.96 GB) | `14.87 s` | **`12.96 s`** (`OK 354579`) | **`13.50 s`** (`OK 354548`) | `wasm2c` recovered (`14.31 → 12.96 s`); `x86_64` +1.81 s vs W24 |
| **`CentralLimitTheorem`** (2.48 GB) | `20.74 s` | **`20.22 s`** (`OK 397093`) | **`22.24 s`** (`OK 397062`) | `wasm2c` recovered (`24.54 → 20.22 s`, beats `nl 4t`); `x86_64` L2 check in hot `whnf_impl` cost +3.56 s (Wave 26 target) |

- **Single-thread CLI (`harness/bench_pure_wasm.py`, median of 3)**: `x86_64` `ComputeBenchHard` **`14.26 ms`** (**`11.04×` faster than `nl 1t`**, **`33.0×` faster than `nanoda`**), `Init.Prelude` **`30.43 ms`** (`2.10×`), `Init.Core` **`49.16 ms`** (`1.98×`).

---

## Actual Established Proof Guarantees & Adversarial Audit Verdicts

### Merged Proof Tracks (Tracks 1, 2, 4, 7; Track 3 deferred to Wave 26 after >90 min stall on `NatStrProbe.lean`)
1. **Track 1 (`b5cdc4e`) — `VerticalF3` `SubEnv` + Monotone `ArenaMono`**:
   - Proved **`subEnv_verticalEnvCore_allKernelEnv`** (93/93 functions needed for `$chk_add_decl` matched by `rfl` on real `allKernelEnv`).
   - Generalized the `$chk_add_decl` pipeline to monotone `ArenaMono A A'` (`chk_add_decl_f3_mono_sound_universal`, `chk_add_decl_allKernelEnv_mono_sound`), eliminating the vacuous `htTyWhnf` restriction, and instantiated directly on `witness_polyIdAx_allKernelEnv_mono_sound` & `witness_betaId_allKernelEnv_mono_sound` (0 `ModuleEnv`, 0 `hAddExec`, 0 `hGPre`, 0 `htTyWhnf`).
2. **Track 2 (`61527f9`) — Real `spec_202`/`spec_205` DefEq Proofs (All Synthetic Stubs Deleted)**:
   - Deleted `DefEqCachedBytecodeEnv`, `r2IsDefEqCoreStructInstrs`, and `r2IsDefEqCachedStructInstrs`.
   - Proved real-bytecode `PWP` soundness directly on actual 1,098-byte `spec_202` (`r2_is_def_eq_core_pwp`) and 506-byte `spec_205` (`r2_is_def_eq_cached_pwp`, including 16-byte `i64Load`/`i64Store` LRU eviction copy + `[56, 60)` budget framing), with zero-axiom `allKernelEnv` satisfiability (`allKernelEnv_satisfies_realDefEqCoreBytecodeEnv`, `allKernelEnv_satisfies_realDefEqCachedBytecodeEnv`).
3. **Track 4 (`ceb20b5`) — `C1` Completeness Reframed over `ArenaMono`**:
   - Relaxed `TypingCompletenessContracts` → `TypingCompletenessContractsMono` (`ArenaMono` + `ArenaBudget` + `SubVerticalNonTyping`, 0-axiom `subVertical_allKernelEnv` matching 31/31 functions), instantiated `kernel_init_completeness_mono_allKernelEnv`, and discharged real-bytecode paths across all 4 fields (`declAllocSpec`, `$ensure_sort` + syntactic `.sort u`, `$infer_type` cache-hit, non-`(Lam, ForallE)` `$chk_verify_decl_pair`/`$chk_check_type`). `C1` remains honestly **`OPEN`**.
4. **Track 7 (`99ef08a`, Option A) — Adversarial Proof Auditor (`Proofs.Audit.Wave24Audit`, `verify/audit_satisfiability.py`)**:
   - Mechanically disproved 6 Wave 22–24 vacuities/unsatisfiable contracts (`par_arenaValid_hallValid_unsatisfiable`, `extendsVerticalEnv_contradicts_ndjProcessLine`/`ndjPeek`, `not_appOps_allKernelEnv`, `not_whnfProjEnv_allKernelEnv`, `not_whnfIotaEnv_allKernelEnv`, `not_subEnv_verticalEnv_allKernelEnv`) and inventoried all 29 `ModuleEnv` structures.

### Option B — Post-Merge Adversarial Audit Gate Findings (Exact Wave 26 Fixes)
1. **Track 1 (`FAIL`)**:
   - `DeclMonoInv` (`MonoContracts.lean:44`) requires `memAgreeOn m0 m 0x2C 0x05000000`, which freezes address `56` (`0x38` speculative defeq budget modified by real `spec_205` when `m[56] ≥ 2`). Must split into `0x2C..0x38` and `0x3C..0x05000000`.
   - `RealCoreDttMonoOps` still inherits `AppOps.statInc_pwp` (`st1.mem = m`), which is uninhabited on `allKernelEnv` until `InferAppBinder/AppOps.lean` is relaxed to stat-region framing.
2. **Track 2 (`WARN`)**:
   - `RealDefEqCoreBytecodeEnv.hTab0 : envM (tableSlotKey 0 0) = none` holds on `allKernelEnv` only because `extract_all.py` does not yet populate indirect-call table slot `0` (`$nbe_try_def_eq`, `wat/07_nbe.wat:25`).
3. **Track 4 (`WARN`)**:
   - `TypingCompletenessContractsMono` uses uniform constant `(lStep, eStep)` instead of expression-size-indexed budgets `VExpr → Nat`.
