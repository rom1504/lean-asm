# Wave 23 Report — Zero-Contract Core DTT over `TypedEval`, Completeness v1, `E4`/`E5` Kickoffs, Empirical Self-Verification & Pure `x86_64` Speed Sweep

**Frozen Wasm Binary**: `build/lean_kernel_wasi.wasm` (`112,813 B` / `110.2 KiB`, `WASM_SHA256 = 00140e69d5d352ca170d5bd9209e6d50fdc4433171322b5abfda029c59c4d4fa`).
**Pure `x86_64` Binary**: `x86_64/build/lean-asm-x86` (`80,376 B` / `78.5 KiB` static zero-libc ELF).

---

## Mandatory Gate & Differential Validation (`=== GATE PASSED ===`)
- `verify/check_sync.py`: **SYNC OK** across all **17** modules in `verify/Generated/` (367/405 Wasm functions auto-decoded).
- `lake build`: **408 / 408 jobs PASS**, **0 `sorry`**, **0 `set_option maxHeartbeats`**.
- `verify/check_axioms.py`: **184 / 184 audited theorems PASS**, strictly within `{propext, Classical.choice, Quot.sound}`.
- `verify/test_wasm_semantics.py`: **48 / 48 differential tests vs `wasmtime` PASS, 0 divergences**.
- `tests/test_arena.py`: **28 / 28 PASS**; `harness/bench_pure_wasm.py`: **6 / 6 MATCH, 0 DIVERGE**.

---

## Honest Progress on the Four Permanent Objectives

| Objective | Wave 22 | Wave 23 | Key Wave 23 Milestone |
|---|---:|---:|---|
| **1. Soundness** | 40% | **55%** | Zero-contract `core_dtt_sound_typedEval` + `$chk_infer_let` + `E4` (`Quot`/`Proj`/`Induct` positivity) + `S0` parity + `E5` NDJSON kickoff |
| **2. Completeness** | 5% | **30%** | Bounded-resource Core DTT completeness (`C1` DISCHARGED: `level_ingest_complete`, `expr_ingest_complete`, `kernel_init_completeness`) |
| **3. Executable Correctness** | 65% | **75%** | Flagship theorem & witnesses proved directly over `wasmtime`-validated `Wasm.TypedEval` + 367/405 auto-decoded functions + `pwp_vcg` |
| **4. Self-Verification** | 2% | **18%** | `scripts/export_verify.sh` + `harness/self_verify.py`: `Proofs.SetError` (339.9 MiB, 59,352 decls) **100% self-verified** by both `wasm2c` (`3.32 s`) & `x86_64` (`9.86 s`); full 348-module `Verify` (726 MiB) caught 2 concrete Wave 24 targets |

---

## Track-by-Track Summary (All 6 Tracks Merged Conflict-Free)

1. **Track 1 — Zero-Contract Core DTT over `TypedEval` & Auto-Decoded Extractor (`2149a7b`)**
   - Extended `verify/extract_all.py` (`343 → 367 / 405` decodable functions), generating `verify/Generated/Decoded/{InferLet,DefEqCache}.lean` (`SYNC OK: all 17 modules`).
   - Proved `$chk_infer_let` (`Proofs.CoreDttSound.chk_infer_let_sound`) directly from auto-decoded bytecode (func 243).
   - Proved **zero-contract universal Core DTT soundness directly over `Wasm.TypedEval`**: `Proofs.CoreDttSound.core_dtt_sound_typedEval` (eliminating all 6 `F3Contracts` fields via `f3Contracts_of_bytecode`), instantiated directly on concrete nonempty witnesses **`witness_betaId_typedEval_zero_contracts`** and **`witness_polyIdAx_typedEval_zero_contracts`**.

2. **Track 2 — Proving Velocity 2.0 (`pwp_vcg` & `ArenaFrame` Automation) (`456747c`)**
   - Added `Wasm.Hoare.PWP` + `PartialTriple` + fuel-induction `pwp_loop` (zero termination measure) + `pwp_frame` + `ArenaFrame` helpers in `verify/Wasm/Hoare.lean`.
   - Added O(1) head-dispatched `pwp_step`/`pwp_vcg`/`pwp_vcg_raw`/`pwp_call`/`pwp_loop`/`pwp_frame`/`wasm_disjoint` tactics in `verify/Wasm/VCG.lean` + Demos 8–11 in `verify/Proofs/VCGDemo.lean`.

3. **Track 3 — Completeness v1: Bounded-Resource Core DTT (`657aca5`)**
   - 8 modular files under `verify/Proofs/Completeness/` (`3,345` LOC, all ≤ 539 LOC): explicit `ArenaBudget`, `level_ingest_complete` (all 5 `VLevel` ctors, hits & misses, zero hash-collision assumptions), `expr_ingest_complete` (all 9 Core DTT `VExpr` ctors), `chk_add_decl_complete_triple`, `decl_ingest_and_accept_complete`, `env_completeness`, and **`kernel_init_completeness`** from `postKernelInit`.

4. **Track 4 — `E4` Inductives/Quot/Proj, `S0` Parity & `P0` Bytecode Discharges (`48c5eeb`)**
   - Expanded `verify/Spec/TypeTheory.lean` with `IsDefEq.{proj,quot,iota,natLitZero,natLitSucc,strLit}` + `StrictlyPositive`, `ValidQuotBlock`, `ValidProjPropElim`, `ValidInductStrict` (+ `Spec/SpecTests.lean` & `isDefEq_weaken_env`).
   - Discharged `$chk_mk_name_u32x2`, `$name_mk_str`, `seg0_closed_of_arenaValid`, and `par_expr_decls_lt_arenaValid_sound` in `Proofs/ParAcyclicity/`.
   - Proved `E4` core checks in `Proofs/E4InductQuot/{QuotSound,ProjSound,InductSound}.lean`: `$add_quot`, `$chk_infer_proj` + prop-elim guard, `$chk_validate_type_decl`, `$chk_is_pos_arg_mutual` → `StrictlyPositive`, and `validInductStrict_nat`.

5. **Track 5 — Empirical Self-Verification & `E5` NDJSON Kickoff (`53eaced`)**
   - Built `scripts/export_verify.sh` and `harness/self_verify.py`.
   - **`Proofs.SetError` export (339.91 MiB, 59,352 decls)**: **100% PASS** — `lean-asm-wasm2c` (`3.32 s`), `lean-asm-x86` (`9.86 s`), `nl-fast` (`3.24 s`), and `nanoda_bin` (`56.17 s`) all accept and agree!
   - **Full 348-module `Verify` export (726 MiB, 105,569 decls)**: `nl-fast` accepts (`28.99 s`) and `nanoda_bin` accepts (`688.35 s`); empirical self-verification surfaced two concrete Wave 24 engineering targets:
     1. `lean-asm-x86` rejects `Wasm.evalTypedPrim.eq_77` (a 77-branch `match` lemma) with `ERR 3` (`lean-asm-wasm2c` accepts it).
     2. `lean-asm-wasm2c` hits a slow WHNF/defeq path on heavy `rfl`/`decide` byte-decoding proofs (>20 min on full 726 MiB `Verify`).
   - Proved 18 `E5` NDJSON bytecode theorems in `Proofs/NdjsonEntry/{Regions,IdMaps,Lexer,Dispatch}.lean` (`ndj_preserves_canaries_and_arena`).

6. **Track 6 — Pure `x86_64` Speed Sweep (`eee502b`, `78.5 KiB` zero-libc ELF)**
   - Implemented **16-byte Hot-Cold split `Expr` arena** (contiguous up to 46.1M Exprs), compact 16B `P1ChunkRec` + 2B `u16 META` + sharded `EXPR_HT` (`≤50%` load, 6-bit fingerprint, zero Cold reads except `Let`), `g_sort_cache`, `TRANS_APP_HT` 66.7%, exact `par_precheck_decls_lt`, and single-pass `expr_abstract_range`.
   - **Quiet-Host `-j 8` Benchmarks (Best of 2, Warm Cache)**:
     - **`Deriv` (1.50 GB, 299,929 decls)**: `x86_64` **`9.63 s`** (was `10.67 s`, **-9.7%**, beats `nl 4t` `13.00 s` by 35%) vs `wasm2c` `9.20 s`
     - **`Bochner` (1.96 GB, 354,548 decls)**: `x86_64` **`13.96 s`** (was `16.13 s`, **-13.5%**, **beats `nl 4t` `14.87 s`!**) vs `wasm2c` `13.06 s`
     - **`CentralLimitTheorem` (2.48 GB, 397,062 decls)**: `x86_64` **`22.34 s`** (was `25.01 s`, **-10.7%**) vs `wasm2c` `20.30 s`
   - **Single-Thread 5-Way CLI (`harness/bench_pure_wasm.py`, median of 3)**:
     - `ComputeBenchHard`: `x86_64` **`20.66 ms`** (**`7.94×` faster than `nl 1t`**, **`22.5×` faster than `nanoda`**)
     - `Init.Prelude`: `x86_64` **`29.71 ms`** (**`2.45×` faster than `nl 1t`**)
     - `Init.Core`: `x86_64` **`55.15 ms`** (**`2.01×` faster than `nl 1t`**)
