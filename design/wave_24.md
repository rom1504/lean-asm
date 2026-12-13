# Wave 24 Design — 100% Full Self-Verification (`< 22 s`), Close `P0`, Deepen `E2`/`E3`/`E4`/`E5`, Completeness v2 & Pure `x86_64` #1 Speed Crown

**Baseline (`main` @ `7abcd4e`)**:
- `make gate`: **408/408 jobs**, **184/184 audited theorems**, **0 `sorry`**, **0 `set_option maxHeartbeats`**, **48/48 vs `wasmtime`**, **28/28 arena**, **6/6 diff**.
- Empirical self-verification: `Proofs.SetError` (339.9 MiB, 59,352 decls) **100% PASS** (`wasm2c` `3.32 s`, `x86_64` `9.86 s`), while full 726 MiB `Verify` (105,569 decls) hit `ERR 3` on `Wasm.evalTypedPrim.eq_77` in `x86_64` and a slow WHNF/defeq path (>20 min) in `wasm2c`.
- Quiet-host `-j 8` benchmarks: `Deriv` `x86_64` `9.63 s` vs `wasm2c` `9.20 s`; `Bochner` `13.96 s` vs `13.06 s`; `CentralLimitTheorem` `22.34 s` vs `20.30 s` (`nl 4t` `20.74 s`).

---

## Wave 24 Targets

| Objective | Wave 23 | Wave 24 Target | Key Deliverables |
|---|---:|---:|---|
| **1. Soundness** | 55% | **72%** | Close `P0` (`DISCHARGED`); discharge `E2` delta/iota/proj/eta, `E3` `Proj`, `E4` recursor rules & univ constraints; wire `E5` NDJSON → `$chk_add_decl` |
| **2. Completeness** | 30% | **50%** | Extend bounded-resource completeness (`C2`) to `Quot`, `Proj`, basic inductives, and NDJSON line parsing |
| **3. Executable Correctness** | 75% | **85%** | Auto-decode remaining ~38 functions toward `405/405`; prove `E2`/`E4`/`E5` over `TypedEval` / `pwp_vcg` |
| **4. Self-Verification** | 18% | **70%** | **100% empirical self-verification** of full 726 MiB `Verify` by **both** `wasm2c` (`< 20 s`) and `x86_64` (`< 22 s`) |
| **Speed (`x86_64` `-j 8`)** | `9.63 / 13.96 / 22.34 s` | **`< 8.8 / < 12.8 / < 19.8 s`** | Pure zero-libc `x86_64` (`< 90 KiB`) #1 fastest on `Deriv`, `Bochner`, `CLT`, CLI & self-verification |

---

## Six Conflict-Free Parallel Tracks

### Track 1 — `wasm2c` Full 726 MiB `Verify` Self-Verification (`< 20 s`) & `harness/self_verify.py`
- **Owned files**: `wat/`, `harness/self_verify.py`, `scripts/export_verify.sh`.
- **Goals**:
  1. Profile full 726 MiB `Verify` export on `lean-asm-wasm2c` to identify the exact WHNF/defeq bottleneck on heavy `rfl`/`decide` byte-decoding proofs.
  2. Implement a surgical fix in `wat/` (preferring unverified/helper functions so existing `verify/Proofs/` bytecode proofs remain unbroken), rebuild `build/lean_kernel_wasi.wasm` + `lean-asm-wasm2c`, and verify `lean-asm-wasm2c` accepts **100% of full `Verify` in `< 20 s`** (faster than `nl-fast`'s `28.99 s`).
  3. Confirm zero regressions on `tests/test_arena.py` (28/28), `harness/bench_pure_wasm.py` (6/6), and Mathlib `Deriv`/`Bochner`/`CLT`.
  4. Enhance `harness/self_verify.py` with `--quick` / `--full` reporting across `wasm2c`, `x86_64`, `nl-fast`, and `nanoda_bin`.

### Track 2 — Close `P0` (`DISCHARGED`), Auto-Decode `405/405` & `S0` `ValidDecl` Parity
- **Owned files**: `verify/Proofs/ParAcyclicity/`, `verify/extract_all.py`, `verify/Spec/TypeTheory.lean`, `verify/Spec/SpecTests.lean`.
- **Goals**:
  1. Discharge `ParProtectedAgree` directly from `ArenaValid` in `Proofs/ParAcyclicity/` so **`P0` is 100% `DISCHARGED`** with zero open hypotheses.
  2. Extend `verify/extract_all.py` to decode the remaining ~38 Wasm functions toward `405/405` (covering remaining `i64`/`call_indirect`/misc opcodes in `Wasm.Decode`).
  3. Integrate `ValidInductStrict` / `ValidQuotBlock` cleanly into `Spec/TypeTheory.lean` (+ regression tests in `Spec/SpecTests.lean`) while preserving full backward compatibility with all 408 existing proof jobs.

### Track 3 — Deepen `E2` (`$whnf_eval` / `$r2_is_def_eq_core`) & `E3` (`Proj` in `$infer_type`)
- **Owned files**: `verify/Proofs/WhnfDefEqSound/{WhnfDelta,WhnfProjIota,DefEqEtaProofIrrel}.lean`, `verify/Proofs/InferAppBinder/InferProj.lean`.
- **Goals**:
  1. Discharge delta unfolding (`Const` → `env_find` → `instantiate_level_params`), struct projection reduction (`Proj`), and iota/quotient reduction steps in `$whnf_eval` against `Spec.IsDefEq.{proj,iota,quot}`.
  2. Discharge `IsDefEq.eta` and `IsDefEq.proofIrrel` branches in `$r2_is_def_eq_core` (auto-decoded in `Generated.Decoded.DefEqCache`).
  3. Wire `Proj` type inference (`Proofs.E4InductQuot.proj_typing_with_prop_elim_sound`) into `InferAppBinder` / `$infer_type`.
  4. Use Wave 23's `pwp_vcg` & `ArenaFrame` automation; keep every file ≤ 550 LOC, 0 `sorry`, 0 `maxHeartbeats`.

### Track 4 — Deepen `E4` Inductives & Recursors (`$add_inductive`)
- **Owned files**: `verify/Proofs/E4InductQuot/{UnivConstraints,RecursorRules,AddInductive}.lean`, `verify/Proofs/E4InductQuot.lean`.
- **Goals**:
  1. Discharge universe level constraint checks for inductive constructors from real Wasm32 bytecode.
  2. Discharge recursor type & `RecRule` construction (`$add_inductive` recursor registration) from bytecode.
  3. Prove end-to-end `$add_inductive` soundness for non-mutual & mutual inductives (instantiated on concrete `Nat`, `Bool`, `List`, `Eq`) preserving `ArenaValid` and establishing `Spec.ValidInductStrict`.

### Track 5 — Completeness v2 (`C2`) & `E5` NDJSON → `$chk_add_decl` Wiring
- **Owned files**: `verify/Proofs/Completeness/{QuotProjInduct,NdjsonComplete}.lean`, `verify/Proofs/Completeness.lean`, `verify/Proofs/NdjsonEntry/{ParseDecl,LineToAddDecl}.lean`, `verify/Proofs/NdjsonEntry.lean`.
- **Goals**:
  1. Extend bounded-resource completeness (`Proofs.Completeness`) to `Quot` declarations, `Proj` expressions, basic inductives (`Nat`/`Bool`/`Unit`), and NDJSON line deserialization under explicit `ArenaBudget`.
  2. Connect `Proofs.NdjsonEntry` lexer/ID-maps/dispatch directly to `$chk_add_decl`: prove that a `0`-returning `$ndj_process_line` on a Core DTT declaration line refines `$chk_add_decl`, preserves `ArenaValid` + all 19 guard canaries, and extends `Spec.ValidEnv`.

### Track 6 — Pure `x86_64` Full Self-Verification Fix (`< 22 s`) & #1 Speed Crown (`CLT < 19.8 s`)
- **Owned files**: `x86_64/` ONLY (100% decoupled from `wat/`).
- **Goals**:
  1. Diagnose & fix the `ERR 3` rejection on `Wasm.evalTypedPrim.eq_77` in `x86_64/` and optimize WHNF/defeq on heavy `rfl`/`decide` proofs so `lean-asm-x86` accepts **100% of full 726 MiB `Verify` in `< 22 s`**.
  2. Optimize `x86_64/` hot paths (parallel Phase 2 scheduling, defeq/whnf cache & fast paths, NDJSON parser throughput) to hit `-j 8` quiet-host targets:
     - `Deriv` (1.50 GB): **`< 8.8 s`** (beat `wasm2c` `9.20 s`)
     - `Bochner` (1.96 GB): **`< 12.8 s`** (beat `wasm2c` `13.06 s`)
     - `CentralLimitTheorem` (2.48 GB): **`< 19.8 s`** (beat both `wasm2c` `20.30 s` and `nl 4t` `20.74 s`)
  3. Keep binary `< 90 KiB` static zero-libc ELF, 19 guard canaries intact, 28/28 arena + 6/6 diff PASS.

---

## Proof & Build Hygiene (Enforced by `make gate`)
- **0 `sorry`** (never write the literal word `sorry` even in comments under `verify/`).
- **0 `set_option maxHeartbeats`** overrides.
- Every new `.lean` file **≤ 550 LOC**; prefer `pwp_vcg` / `ArenaFrame` / `FuncId.*` (no hardcoded `.call <n>`).
- Strict axiom allowlist `{propext, Classical.choice, Quot.sound}` via `verify/check_axioms.py`.
