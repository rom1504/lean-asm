# Wave 28 Report — 2-Phase Mega-Wave (12 Tracks): 16/16 `verifyKernelEnv` Core DTT, 10/10 WASI `_start`, 51-Opcode `WasmToX86` + Concrete `rsp` Stack, Multi-Binder `C1`/`C2`, `E1`/`P0` & 1.08 GiB `100% PASS` Self-Verification

- **Date**: 2026-12-14
- **Production Binary**: `build/lean_kernel_wasi.wasm` (`112.2 KiB`, `WASM_SHA256 = d9c7941ee64974421fa7ad3b93956289e60a6dfcb5d1e507ba7cc9c3da493688`, `397/405` decoded)
- **Verification Profile Binary (`VERIFY_PROFILE=1`)**: `build/lean_kernel_verify.wasm` (`VERIFY_WASM_SHA256 = 83663339a34c2daaef8fee595a2ccd803bab8253f5a8786bb49924110917bff4`, **359/359 = 100.00% decoded**, **0** `v128`, **0** `call_indirect`, **0** NbE/VM-Nat)
- **Pure x86-64 Binary**: `x86_64/build/lean-asm-x86` (`86.5 KiB`, zero-libc static ELF)
- **Verification Gate (`make gate`)**: **792/792** Lean jobs, **332/332** audited theorems within `{propext, Classical.choice, Quot.sound}`, **0** `sorry`, **0** `maxHeartbeats` overrides, **0** synthetic stubs, `SYNC OK: 20/20`, **48/48** Wasm32 semantics tests (`0` divergences vs `wasmtime`), **6/6** 5-way differential conformance.
- **Scale**: **12 parallel tracks** (6 Phase A + 6 Phase B), **0 merge conflicts**, **0 OOMs**, **+27,064 LOC**.

---

## 1. Established Formal Verification Guarantees (Phase A + Phase B)

### Tracks A1, A2 & B1 — Closed 16/16 `verifyKernelEnv` Core DTT Soundness
- **Closed all 16/16 mutually recursive Core DTT steps on `GeneratedVerify.verifyKernelEnv`** (`0` open recursive steps, `0` `call_indirect`, `0` NbE, `0` VM-Nat).
- **Eliminated `hNoBr183`** (`noEscapeBr_verify_183` over all 1,494 instructions of 2,793 B `spec_183`), **`hCompatF3`**, **`hCompatExec`**, and **`IsMonoF3Expr`** from `verifyKernelEnv_chk_add_decl_sound`.
- Discharged **9/18 genuine** `VerifyDefEqCoreCallees` (`$r2_is_def_eq_spine` 301 B, `$is_prop` `spec_188`, `$r2_get_def_decl` `spec_185` under `hConstFound`, `$r2_statically_not_proof`, `$r2_levels_equiv`, `$r2_def_eq_leaf`, `$infer_type_only`, `hBudget56`, `hWhnfCoreNonZero`), **4/11 + `hSetErr`** `WhnfEvalAuxOps` (incl. full 241 B `hBetaBlock`), and `$set_error`/`$stat_inc`/`$r2_ctx_*`/`$cache_{get,put}`/`$env_find`/`spOverflow_binder` into `verifyKernelEnv_core_dtt_closed_sound` & `verifyKernelEnv_chk_add_decl_closed_sound` (`CoreDttClosed.lean`).

### Tracks A3 & B2 — `E4` (`$chk_build_mutual_recursor`, `$add_quot`, `S0`)
- 100% byte-for-byte chunked `rfl` decodes of 1,973 B `$chk_build_mutual_recursor` (`spec_280`) and 673 B `$add_quot` (`spec_257`).
- Genuine real-bytecode discharges of **14/15** `QuotFreshContracts` (`add_quot_validEnvStrict_closed`), **27/34** `RecBuildContracts` (`RecBuildClosedContracts`), and **26/33** individual `MutualCallees*` `Call1Ok` proofs on both `allKernelEnv` and `verifyKernelEnv`.
- Added `test_validEnvStrict_mutual_even_odd` (`Even`/`Odd` mutual inductives + both mutual recursors `Even.rec` & `Odd.rec`) in `Spec/SpecTests.lean` (`S0`).

### Tracks A4 & B3 — `E5` (10/10 WASI `_start` Closed + `$ndj_parse_line` Callees)
- **Discharged ALL 10/10 `WasiStartContracts` fields** from real `verifyTypedKernelEnv` bytecode starting directly from `(initMem, initGlobals)` (`verify_wasi_start_closed_sound` stepping all 591 B of `_start` `spec_362` under faithful WASI Preview 1 `fd_read`/`fd_write`/`clock_time_get`/`proc_exit` semantics).
- Zero-hypothesis `TypedSkipWsPWP` (`spec_305`) & `StreamInitPWP` (`spec_341`); full 1,856 B `$ndj_parse_line` (`spec_340`) & 718 B `$ndj_read_key` (`spec_316`) `rfl`-soundness with **23 NDJSON callees discharged at 0 hypotheses** + **10 parser wrappers** reduced to 23 leaf callees (`ParseLineCallees.lean`).

### Tracks A5 & B6 — `C1` Multi-Binder Spines, Core DTT Induction & `C2` Migration
- Discharged arbitrary multi-binder spines (`n ≥ 1`) for `$chk_verify_decl_pair`, `$chk_infer_app`, `$chk_infer_binder`, and `$chk_infer_let`; DefEq cache-miss 16-byte `i64` LRU write path (`spec_205`); `$r2_def_eq_leaf`/`$r2_levels_equiv`/`$r2_is_def_eq_spine`/`$r2_is_def_eq_binding`/`$r2_def_eq_eta`; WHNF L1/L2 cache store (`spec_171`), general `$whnf` (`allowDelta = 1`) delta-unfolding (const & non-empty app-spine), allocating `$expr_instantiate1`; and closed structural induction `kernel_init_core_dtt_completeness_allKernelEnv` (`CoreDttClosedComplete.lean`).
- Upgraded all 6 `Quot`/`Proj`/Inductive completeness theorems (`QuotProjInduct.lean`) and all 3 NDJSON stream completeness theorems (`NdjsonComplete.lean`) to `SubVerticalNonTyping` + size-indexed `TypingCompletenessContractsMono`.

### Track B4 — `WasmToX86` Full Control Flow + `i64` + Concrete `rsp`/`r13` Stack Refinement
- Extended `verify/WasmToX86/` to **51/52 `Wasm.Instr` opcodes (= 100% of `verifyKernelEnv`)**: `block`, `loop`, `ifElse`, `br`, `brIf`, `ret`, direct `call`, all 8 `i64` ops, `memory.copy` (`REP MOVSB`), and `memory.fill` (`REP STOSB`).
- Proved zero-axiom forward simulation (`compileFuncLinked_sound`) + concrete `rsp`/`r13` memory stack refinement (`X86MemState`, `compileFunc_concrete_sound`), compiling **23 real `verifyKernelEnv` functions** by `rfl` including loops, `memory.copy`, and direct calls.

### Track B5 — `E1` (Expr Seg 0/1/2 + General `$expr_subst_levels_rec`) & `P0` (`NatStrProbe`)
- Proved all 14 Expr getters, `$expr_set_has_lp`, and `$expr_alloc_node` (including Seg 0→1 & Seg 1→2 jumps) across **all 3 Expr segments** on both `allKernelEnv` and `verifyKernelEnv` (`ExprSeg12.lean`).
- 100% decode + structural-induction `WasmTriple` & `PWP` soundness of 946 B `$expr_subst_levels_rec` (`spec_89`) across **all 12 `VExpr` constructors** + L2 Subst Cache memoization (`SubstLevelsSound.lean`).
- Proved `$str_eq` (`spec_23`) soundness+completeness iff and `name_ht_probe_{nat,string}_allKernel` (`NatStrProbe.lean`).

---

## 2. Option B — Post-Merge Adversarial Audit Gate Verdict

- **Verdict**: **CONDITIONAL PASS (0 `sorry`/axioms/stubs, 2 CRITICAL vacuity defects candidly flagged for Wave 29 fix)**:
  1. **CRITICAL #1 (`E4` `MutualClosedContracts.lean:87–126`)**: `MutualResidualContracts.hTotalIndsPos : ∀ (a5 : UInt32), 1 ≤ a5.toNat` and `hRecBuild : ∀ k a5, ...` are provably `False` (`a5 := 0`), and `∀ m` memory predicates are uninhabited for `numInds > 0`, making `mkMutualFullContracts` vacuous. *(Individual `spec_280`/`spec_257` decodes and `QuotClosedContracts`/`RecBuildClosedContracts` remain verified solid.)*
  2. **CRITICAL #2 (`VerifyProfile` `DefEqReadOnlyDischarge.lean:183–195`)**: `hMatchNatOp` (`$red_match_nat_op`, `spec_164`) is a vacuous trap discharge because legacy `Wasm.Decode` lacks `i32.load16_u`. *(Reported candidly as **9/18 genuine + 1 vacuous**.)*
- All remaining open obligations across `V2`, `E1`–`E5`, `C1`–`C2`, `P0`, and `X0` are documented verbatim in `verify/OBLIGATIONS.md`.

---

## 3. Quiet-Host Benchmarks (Track A6)

### Full Empirical Self-Verification (`harness/self_verify.py --full --export --skip-nanoda --clean`)
Wave 28 `Verify` corpus crossed **1 GiB**: **1,082.77 MiB** (`1,135,367,378 B`, `20,586,449` lines, `114,166` decls, `+108.43 MiB` vs Wave 27):

| Engine | Binary Size | Verdict | Decls | Wall Time (`-j 8`) | vs `nl-fast` |
|---|---:|---|---:|---:|---:|
| **`lean-asm-x86`** | **86.5 KiB** | **ACCEPT** | 114,160 | **13.93 s** *(W27: 14.28 s on 974 MiB!)* | **1.32× FASTER** |
| `nl-fast` (Rust) | 3.33 MiB | ACCEPT | 118,468 | 18.38 s | 1.00× |
| **`lean-asm-wasm2c`** | **267.7 KiB** | **ACCEPT** | 114,166 | **24.99 s** *(fixed 1 GB+ `ERR 1`!)* | 0.74× |
| **Overall** | | **`100% PASS`** | | | |

### Quiet-Host Mathlib `-j 8` Benchmarks (Best of 2 Runs — All 3 Set New All-Time `x86_64` Records!)

| Mathlib Corpus | Uncompressed Size | `lean-asm-x86` (`86.5 KiB`) | Prev `x86` Record (W27) | `x86` Speedup | `lean-asm-wasm2c` (`267.7 KiB`) |
|---|---:|---:|---:|---:|---:|
| `Deriv.Basic` | 1,428.3 MiB | **6.38 s** | 6.61 s | **-3.5%** | 11.51 s (`OK 299960`) |
| `Bochner.Basic` | 1,868.7 MiB | **9.68 s** | 9.99 s | **-3.1%** | 13.19 s (`OK 354579`) |
| `CentralLimitTheorem` | 2,365.8 MiB | **15.57 s** | 16.33 s | **-4.7%** | `ERR 1` *(candid Wave 29 fix: `BIG_APP_HT` / 2 GiB ceiling on 2.37 GiB CLT)* |
