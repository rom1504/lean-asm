# Wave 27 Design — 2-Phase Pipelined Mega-Wave: Unified `PWPn`, `VERIFY_PROFILE=1`, Zero-Assumption Core DTT Soundness, `E4`/`E5`/`C1`, Verified Wasm→x86 Lowering & Speed

- **Date**: 2026-12-13
- **Baseline**: `main` @ `4187283` (`WASM_SHA256 = 82b5b47e5dd43e1837c2bf8c2bb49f2dd9595c74f01aeb8732e4f6c065a9042d`, 474/474 jobs, 280/280 audited theorems, 0 sorry, 0 stubs, `x86` `7.29s` Deriv / `11.12s` Bochner / `17.67s` CLT / `17.38s` 840 MiB Verify, `wasm2c` `20.30s` Verify).
- **Execution Architecture**: **2-Phase Pipelined Mega-Wave** (max 6 concurrent tracks per phase on our 4C/8T 31 GiB host, warm hardlinked `verify/.lake` via `cp -al`, Option B Post-Merge Adversarial Audit Gate before final push).

---

## Phase A — Foundations + Independent Work (6 Parallel Tracks, Zero File Overlap)

### Track A1 — Unified `PWPn` & Lift `InferAppBinder` + `InferLet`
- **Owned files**: `verify/Wasm/Hoare.lean`, `verify/Wasm/VCG.lean`, `verify/Proofs/CoreDttSound/RecursionKnot.lean`, `verify/Proofs/InferAppBinder/*`, `verify/Proofs/CoreDttSound/InferLet.lean`, `verify/Proofs/CoreDttSound/ZeroContracts.lean`.
- **Goals**:
  1. Add native fuel-indexed `PWPn` VCG support (`pwpn_vcg` / `pwpn_seq` / `pwpn_if` / `pwpn_loop` / `pwpn_call`) in `Wasm/Hoare.lean` & `Wasm/VCG.lean` (keeping full backwards compatibility with `PWP`).
  2. Relax `FuelInferSound` in `RecursionKnot.lean` to permit `g 41 ∈ {0, 1}` (fixing Wave 26 Option B's warning so `$infer_type_only` wires cleanly into `step_defEqCore`).
  3. Lift `chk_infer_app_pwp`, `chk_infer_binder_pwp`, and `chk_infer_let_pwp` to `PWPn` and discharge `step_inferApp`, `step_inferBinder`, and `step_inferLet` of `CoreDttKnotStepContracts` on real `allKernelEnv`.

### Track A2 — `VERIFY_PROFILE=1` Real Wasm Binary (100% Auto-Decoded, 0 SIMD, 0 NbE)
- **Owned files**: `scripts/build_verify_wat.py` (NEW), `verify/extract_verify.py` (NEW), `verify/GeneratedVerify/*` (NEW), `verify/Proofs/VerifyProfile/*` (NEW), `Makefile` (add `verify-wasi` target only; do NOT modify existing targets).
- **Goals**:
  1. Build `build/lean_kernel_verify.wasm` from the *same* `wat/*.wat` source via `scripts/build_verify_wat.py` with optimization-only hooks cleanly replaced by scalar/no-op fallbacks (no `v128` SIMD, no `i64.clz`/`i64.ctz`/`memory.size`, no `$nbe_try_def_eq` / `$vm_try_eval_nat_rec` indirect calls).
  2. Extract `verify/GeneratedVerify/VerifyKernelBytes.lean` with **100% of functions auto-decoded** (`0` skipped functions, SHA-256 locked to `build/lean_kernel_verify.wasm`).
  3. Validate `build/lean_kernel_verify.wasm` via `wasmtime` on `tests/test_arena.py`, `Empty`, `ProjFromProp`, `ComputeBench`, `Init.Prelude`, `Init.Core`, and prove `verifyKernelEnv_100pct_decoded` (0 custom axioms).

### Track A3 — Lift `RealDefEqCore` (`spec_202`) & `DefEqCached` (`spec_205`) into `PWPn`
- **Owned files**: `verify/Proofs/WhnfDefEqSound/RealDefEqCorePwpn.lean` (NEW), `verify/Proofs/WhnfDefEqSound/DefEqCachedPwpn.lean` (NEW), `verify/Proofs/WhnfDefEqSound/RealDefEqCore.lean`, `verify/Proofs/WhnfDefEqSound/DefEqCached.lean`.
- **Goals**:
  1. Prove fuel-indexed `PWPn` theorems for real 1,098-byte `spec_202` (`r2_is_def_eq_core_pwpn`) and real 506-byte `spec_205` (`r2_is_def_eq_cached_pwpn`) directly against `Generated.All.allKernelEnv`.
  2. Discharge `step_defEqCore` and `step_defEqCached` transformers matching `CoreDttKnotStepContracts`, and discharge non-NbE callees in `RealDefEqCoreCallees` (level checks, structural equality, hash-consed fast paths).

### Track A4 — `C1` Completeness Deep Push
- **Owned files**: `verify/Proofs/Completeness/*`.
- **Goals**:
  1. Discharge real-bytecode completeness on `allKernelEnv` for `$chk_infer_app` and `$chk_infer_binder` bodies, `$expr_mk_sort` L1 miss, `LetE`, and polymorphic `Const` with level params in `d.type`.
  2. Keep `TypingCompletenessContractsMono` strictly size-indexed (`lStep eStep : VExpr → Nat`) with zero vacuous hypotheses.

### Track A5 — `Wasm/SymExec` Postcondition Automation + `E5` Scalar NDJSON
- **Owned files**: `verify/Wasm/SymExecPost.lean` (NEW), `verify/Proofs/NdjsonEntry/*`.
- **Goals**:
  1. Build `verify/Wasm/SymExecPost.lean`: automated `decide`-based symbolic postcondition & frame verifier for straight-line/acyclic Wasm helpers (getters, stack ops, lexer helpers).
  2. Fix Wave 26 Option B's warning: `ndj_parse_decl_core_sound`'s `hPeekObj` quantifier scope (`LineToAddDecl.lean:225`) and prove satisfiability on `allKernelEnv`.
  3. Prove real-bytecode scalar NDJSON tokenizer/parser and line-dispatch steps in `Proofs/NdjsonEntry/`.

### Track A6 — Speed (`x86_64` & `wasm2c`)
- **Owned files**: `x86_64/*`, unverified `wat/` helpers (strictly 0 edits to verified functions, 0 function index shifts).
- **Goals**:
  1. `x86_64` (`82.5 KiB`): target `<7.0 s` Deriv, `<10.5 s` Bochner, `<16.5 s` CLT, `<16.0 s` 840 MiB Verify (measured via load-independent `os.wait4` CPU-s during wave and quiet-host wall-clock post-merge).
  2. `wasm2c`: target `<18.5 s` 840 MiB Verify and `<19.5 s` CLT with 0 regressions on `make gate` / 5-way differential.

---

## Mid-Wave Sync
Merge Tracks A1–A6 onto `main`, rebuild `wasi`/`aot`/`native`/`x86`/`verify-wasi`, re-sync `verify/Generated/`, run `make gate` (0 sorry, 0 custom axioms, 0 stubs), and refresh warm `verify/.lake` for Phase B.

---

## Phase B — Close the Knots + Full Kernel + Verified Native Lowering (5 Parallel Tracks)

### Track B1 — Zero-Open-Hypothesis Core DTT Soundness on `lean_kernel_verify.wasm`
- Discharge the final 2 knot transformers (`step_whnfEval` for `$whnf_eval` + `step_inferType` for `$infer_type`) using Phase A's unified `PWPn` + `SymExecPost` + `VERIFY_PROFILE=1` (0 NbE, 0 VM-Nat), closing the Core DTT mutual-recursion knot with **zero open hypotheses**.

### Track B2 — Full `E4` (`$add_mutual_inductive` + `ValidEnvStrict`)
- Discharge `$add_mutual_inductive` on `VERIFY_PROFILE=1` and wire `Spec.ValidEnvStrict` into top-level declaration/environment soundness.

### Track B3 — End-to-End `E5` (Scalar NDJSON + WASI `_start` → `ValidEnv`)
- Connect Phase A's scalar NDJSON parser and WASI `_start` I/O loop to `chk_add_decl` soundness.

### Track B4 — Close `C1` Completeness
- Discharge general `$whnf` termination/completeness, `$is_def_eq_types`, and the fused `(Lam, ForallE)` loop on `VERIFY_PROFILE=1`.

### Track B5 — Verified Wasm32 → x86-64 Lowering Prototype (`verify/WasmToX86/`)
- Define a minimal ~40-opcode x86-64 machine semantics + verified compiler/emitter targeting the `VERIFY_PROFILE=1` Wasm subset and prove instruction-level simulation with zero custom axioms.

---

## Mandatory Post-Wave Gates
1. **Option B Post-Merge Adversarial Audit Gate** (read-only `research` subagent auditing all Phase A + Phase B proofs before updating `OBLIGATIONS.md` or pushing).
2. `make gate` (0 sorry, 0 custom axioms, 0 stubs, `SYNC OK`, 5-way differential 6/6 MATCH).
3. `verify/test_wasm_semantics.py` (48/48 PASS, 0 divergences vs `wasmtime`).
4. Quiet-host `harness/self_verify.py --full --export --skip-nanoda --clean` (`Overall: 100% PASS`) + quiet-host Mathlib `-j 8` benchmarks (`Deriv`, `Bochner`, `CentralLimitTheorem`).
5. Candid update of `verify/OBLIGATIONS.md` & `report/wave_27.md` (actual established guarantees, exact open hypotheses, measured timings — no estimated percentages).
