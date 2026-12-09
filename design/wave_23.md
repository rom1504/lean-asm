# Wave 23 Design — Zero-Contract Core DTT over `TypedEval`, Proving Velocity 2.0 (`pwp_vcg`), Completeness v1, `E4` Inductives/Quot/Proj, Self-Verification & `x86_64` Sweep

**Frozen Wasm Binary**: No `wat/` or `native/` changes in Wave 23 (`WASM_SHA256 = 00140e69d5d352ca170d5bd9209e6d50fdc4433171322b5abfda029c59c4d4fa`).

## Permanent Objectives & Wave 23 Targets

| Permanent Objective | Wave 22 | Wave 23 Target | Key Wave 23 Deliverables |
|---|---:|---:|---|
| **1. Executable Correctness** *(Wasm32)* | 75% | **88%** | Extract last 3 `i64`/`call_indirect` bytecodes (`171`/`202`/`205`), lift flagship theorem to `wasmtime`-validated `Wasm.TypedEval`, + start `$ndj_process_line` entry-loop proof. |
| **2. Soundness** *(Full Lean 4)* | 40% | **62%** | **100% zero-contract Core DTT** over `TypedEval` instantiated on concrete `betaId` witness; close `P0` → `DISCHARGED`; full `S0` spec parity (`Quot`, `Proj`, `Induct`/recursor/lit reduction); bytecode proofs for `$add_quot`, `$chk_infer_proj`, and `$add_induct` core checks. |
| **3. Completeness** *(Full Lean 4)* | 2% | **25%** | General bounded-resource completeness (`ArenaBudget`) across Core DTT (`Sort`, `FVar`, `Const`, `App`, `Lam`, `ForallE`, `LetE` + beta/zeta acceptance). |
| **4. Self-Verification** | 5% | **25%** | Automated empirical self-check (`lean-asm` checks **100% of `verify/`** via `lean4export` NDJSON) + `E5` NDJSON dispatcher proof started. |

## Parallel Tracks (Zero File Overlap)

1. **Track 1 — Zero-Contract Core DTT Soundness over `TypedEval` + Auto-Decoded Extractor**
   - **Owns**: `verify/extract_all.py`, `verify/check_sync.py`, `verify/Generated/*`, `verify/Proofs/CoreDttSound.lean` (+ `verify/Proofs/CoreDttSound/*.lean`).
   - **Deliverables**:
     - Update `verify/extract_all.py` (and `check_sync.py`) to extract `r2_whnf_cache_store` (171), `r2_is_def_eq_core` (202), and `r2_is_def_eq_cached` (205) cleanly AND auto-generate decoded AST modules (`Generated/Decoded/*.lean`) so future proof tracks never hand-transcribe Wasm opcodes.
     - Close `$chk_infer_let` directly from bytecode.
     - Wire `Proofs.InferAppBinder` + `Proofs.WhnfDefEqSound` + `Wasm.TypedBridge` + `Proofs.KernelWitness` into **one single literal zero-contract universal soundness theorem over `Wasm.TypedEval`** (zero assumed inference, reduction, substitution, cache, or allocation contracts), instantiated directly by the concrete nonempty `betaId` execution witness.

2. **Track 2 — Proving Velocity 2.0 (`pwp_vcg` + `ArenaFrame` Automation)**
   - **Owns**: `verify/Wasm/Hoare.lean`, `verify/Wasm/VCG.lean`, `verify/Proofs/VCGDemo.lean`.
   - **Deliverables**:
     - Lift partial-correctness `PWP` into `Wasm.Hoare` with fuel-induction `pwp_loop` (no termination measure required), `pwp_call`, `pwp_frame`, and `WasmWP → PWP` coercion.
     - Add O(1) head-dispatched **`pwp_vcg`** / **`pwp_step`** worklist tactics in `Wasm.VCG` (matching `wasm_vcg`'s speed and anti-bloat `let`-binding) plus reusable `ArenaMono` / `WorkStackB` frame-discharge helpers.
     - Demonstrate 3×–5× LOC reduction on real kernel functions in `Proofs/VCGDemo.lean` and profile with `lake env lean --profile`.

3. **Track 3 — Completeness v1 (Bounded-Resource Core DTT Acceptance)**
   - **Owns**: `verify/Proofs/Completeness.lean` (+ `verify/Proofs/Completeness/*.lean`).
   - **Deliverables**:
     - Define explicit resource bounds `ArenaBudget` (free level/expr/decl/HT/lctx/stack slots).
     - Prove general bounded-resource completeness: for every `Spec.ValidDecl` in the Core DTT fragment (`Sort`, `FVar`, `Const`, `ForallE`, `Lam`, `App`, `LetE`, `MData` with beta/zeta) within `ArenaBudget`, there exists a real Wasm32 `ExecKernel` run (level/expr allocators + `$chk_add_decl`) from any valid state with sufficient `ArenaBudget` that **accepts (`ret = 1`)** and extends the environment.

4. **Track 4 — `E4` Inductives, `Quot`, `Proj`, Full `S0` Spec Parity & Close `P0`**
   - **Owns**: `verify/Spec/TypeTheory.lean`, `verify/Spec/SpecTests.lean`, `verify/Proofs/ParAcyclicity/Main.lean`, `verify/Proofs/E4InductQuot.lean` (+ `verify/Proofs/E4InductQuot/*.lean`).
   - **Deliverables**:
     - Close remaining `S0` parity gaps in `Spec/TypeTheory.lean` (`IsDefEq` rules for nat/str literal reduction, struct proj reduction, iota/recursor reduction, quotient reduction; `ValidDecl` side conditions for `quot`/`induct`/`ctor`/`recursor` + regression tests in `Spec/SpecTests.lean`, keeping 100% backward compatibility with all existing proofs!).
     - Close the last 2 `P0` hypotheses in `Proofs/ParAcyclicity/Main.lean` (`P0` → `DISCHARGED`).
     - Prove real Wasm32 bytecode soundness for `$add_quot`, `$chk_infer_proj`, and `$add_induct` core checks (positivity, universe constraints, constructor/recursor registration).

5. **Track 5 — Empirical Self-Verification (`lean-asm` checks `verify/`) + `E5` NDJSON Entry-Loop Kickoff**
   - **Owns**: `harness/self_verify.py`, `scripts/export_verify.sh`, `verify/Proofs/NdjsonEntry.lean` (+ `verify/Proofs/NdjsonEntry/*.lean`).
   - **Deliverables**:
     - Build `scripts/export_verify.sh` + `harness/self_verify.py` to export our own 348-module `verify/` Lean 4 proof suite to NDJSON (using `lean4export`) and verify it head-to-head with `lean-asm-wasm2c`, `lean-asm-x86`, `nanoda_bin`, and `nl-fast` (proving empirically that `lean-asm` checks 100% of its own proofs!).
     - Start real Wasm32 bytecode proofs of the NDJSON entry dispatcher (`$ndj_process_line` / command dispatch → `ExecKernel` transitions) in `verify/Proofs/NdjsonEntry.lean`.

6. **Track 6 — Pure `x86_64` Speed (Beat `nl 4t` on 1.96 GB `Bochner` & 2.48 GB `CentralLimitTheorem`)**
   - **Owns**: `x86_64/*` ONLY (100% decoupled from `wat/` and `verify/`).
   - **Deliverables**:
     - Profile why `x86_64` takes `16.13 s` vs `wasm2c` `13.26 s` on `Bochner` and `25.01 s` vs `19.91 s` on `CentralLimitTheorem`.
     - Implement highest-ROI assembly optimizations (target: `Bochner < 14.5 s` and `CentralLimitTheorem < 20.5 s`, sweeping `nl 4t` through 2.48 GB) while passing `tests/test_arena.py`, `harness/bench_pure_wasm.py` (6/6 MATCH), and `x86_64/test_x86.py`.

## Hard Exit Gate
- `make gate LAKE=/home/ai/.elan/bin/lake` passes (`SYNC OK`, `0 sorry`, `0 maxHeartbeats`, strict `{propext, Classical.choice, Quot.sound}` allowlist).
- `python3 verify/test_wasm_semantics.py` passes (48/48, 0 divergences vs `wasmtime`).
- Every new `.lean` file ≤ 550 LOC, `0` hardcoded integer `.call <n>` literals.
- `harness/self_verify.py` confirms `lean-asm` checks 100% of `verify/`.
- Quiet-host `x86_64` benchmarks verified on `Deriv`, `Bochner`, and `CentralLimitTheorem`.
