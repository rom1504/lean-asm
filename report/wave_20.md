# Wave 20 Report: 151 Audited Theorems (`L0`+`A0` Discharged, Zero-Contract F2, Multi-Decl `Init → ValidEnv` F3), 2.48 GB Mathlib Sweep & Pure x86_64 10.57s Deriv

**Wave 20** delivered all **7 parallel tracks** plus the **strengthened Mandatory Final Merge Gate** (`make gate`) on the frozen final merged executables (`build/lean_kernel_wasi.wasm`, `WASM_SHA256 = 00140e69d5d352ca170d5bd9209e6d50fdc4433171322b5abfda029c59c4d4fa`).

---

## 1. Formal Verification — 3-Track Breakthrough (Tracks 1, 2 & 3)

- **Mandatory Gate (`make gate`)**: **100% PASS** on the exact final merged binary (`00140e69...`):
  - `check_sync.py`: `SYNC OK` (all 5 canonical `verify/Generated/*.lean` modules)
  - `0` `sorry` in `verify/*.lean`
  - **`86 / 86` `lake build` jobs PASS**
  - **`151 / 151` theorems audited** by `verify/check_axioms.py` — strictly within `{propext, Classical.choice, Quot.sound}`
  - `28 / 28` `lean-kernel-arena`, `6 / 6 MATCH` 5-way differential

### Track 1 — Zero-Contract Wasm Semantics, `L0` Discharged & `P0` Advanced
- Extended unified `Wasm.ByteMem` semantics (`Syntax`, `Decode`, `Eval`, `SymExec`, `Hoare`, `VCG`) with **`memory.fill`, `call_indirect`, and all 8 core `i64` ops**.
- **Discharged BOTH remaining leaf contracts** (`DeclAllocContract` on 69 B `$chk_decl_alloc` + `WhnfEvalContract` on 2,798 B `$whnf_eval`) directly from real bytecode via `Wasm.Hoare` + `wasm_vcg` (`Proofs/DeclAlloc.lean`) → exported **`add_axiom_f2_sound_zero_contract`**, **`add_def_f2_sound_zero_contract`**, and **`add_thm_f2_sound_zero_contract`** with **literal ZERO unproven callee hypotheses**.
- **`L0` (`Proofs/LevelOrder.lean`) → `DISCHARGED`**: Proved `LevelOrderEnv.ofBytecode` discharging both `$level_mk_succ` and `$level_normalize` directly from real bytecode.
- **`P0` (`Proofs/ParAcyclicity.lean`)**: Proved full 606-byte `rawBody_par_expr_decls_lt` (including `memory.fill`) and discharged `$env_find` (`eval_env_find_bytecode_sound`).

### Track 2 — `A0` Discharged & Full Recursive Substitution (`SubstRec`)
- **`A0` (`Proofs/ArenaAlloc.lean`, 5,059 lines) → `DISCHARGED`**: Proved all 10 real Wasm32 expression allocators & miss-path constructors (`$expr_alloc_node`, `$expr_intern` hit+miss, `$expr_mk_bvar`, `$expr_mk_sort` miss, `$expr_mk_lam`, `$expr_mk_forall`, `$expr_mk_let`, `$expr_mk_proj`, `$expr_mk_mdata`) preserve `ArenaValid` over `ByteMem` (synced to Track 4's 3-segment Expr arena & 16M-slot HT).
- **`Proofs/SubstRec.lean` (`E1`)**: Proved L2 Subst Cache epoch soundness (`$subst_next_epoch`, `$subst_cache_get`, `$subst_cache_put`) and **full recursive `$r2_inst_rev_closed_rec` (`r2_inst_rev_closed_rec_triple`) over ALL 12 `VExpr` constructors** on arbitrary open/closed Expr DAGs with `ArenaValid` + `SubstCacheValid` + `ArgsValid` preservation.

### Track 3 — Core DTT End-to-End F3 (`Init → AddDecl* → ValidEnv`) & `S0` Parity
- Added `IsDefEq.eta`, `IsDefEq.proofIrrel`, `HasType.litNat`, `HasType.litStr` to `verify/Spec/TypeTheory.lean` + 6 regression tests in `Spec/SpecTests.lean`.
- Proved **`VerticalSoundnessF3`** across all 8 core DTT constructors (`FVar`, `Sort`, `Const`, `App`, `Lam`, `ForallE`, `LetE`, `MData`), `$whnf` (beta/zeta/MData/delta), `$is_def_eq`, `$infer_type`, and real acceptance entry points (`$chk_add_decl`, `$add_axiom`, `$add_def`, `$add_thm`), culminating in the **inductive multi-declaration theorem `kernel_init_to_valid_env_f3`** (`postKernelInit → AddDecl* → ArenaValid + Spec.ValidEnv`).
- **`AutoMemSafe`**: `136 / 405` functions (`7,451` B) frame- & canary-safe on the final merged binary.

---

## 2. Speed, 2.48 GB Frontier & Footprint (Tracks 4, 5 & 6)

### Final Merged Binary Sizes
- **`x86_64/build/lean-asm-x86`**: **`74.5 KiB`** (`76,264 B`)
- **`build/lean_kernel_wasi.wasm`**: **`110.2 KiB`** (`112,813 B`, `-1.6 KiB` vs Wave 19 despite 3-seg Expr + 2-seg Name scaling; Track 6 cut **-752 net LOC**)
- **`build/lean-asm-wasm2c`**: **`267.8 KiB`** (`274,272 B`)

### Final Merged Quiet-Host Benchmarks (`-j 8`, Warm Cache, Best of 2)
| Corpus | Size / Decls | **W20 `w2c -j 8`** | **W20 `x86 -j 8` (74.5 KiB)** | Rust `nl-fast` (4t) | Rust `nanoda` (1t) |
| :--- | :--- | ---: | ---: | ---: | ---: |
| Full `Init` | 332 MiB / 58.5k | **2.60 s** (`2.30×` vs `nl`) | **2.77 s** (`2.16×` vs `nl`) | 5.99 s | 66.08 s |
| `Std.Data.HashMap` | 360 MiB / 64.3k | **2.46 s** (`1.63×` vs `nl`) | **2.57 s** (`1.56×` vs `nl`) | 4.02 s | 55.12 s |
| `MetricSpace` | 1.01 GiB / 233k | **6.37 s** (`1.59×` vs `nl`) | **7.23 s** (`1.41×` vs `nl`) | 10.16 s | 141.97 s |
| `Deriv` | **1.50 GB** / 300k | **9.10 s** (`1.43×` vs `nl`) | **10.57 s** (`1.23×` vs `nl`) | 13.00 s | 195.37 s |
| `Bochner` | **1.96 GB** / 355k | **13.26 s** (**beats `nl 4t`!**) | **16.17 s** (`-1.56 s` vs W19) | 14.87 s | 317.23 s |
| **`CentralLimitTheorem`** | **2.48 GB** / 397k | **19.91 s** (**beats `nl 4t`!**) | `ERR 1` *(2.1M Name cap; W21)* | 20.74 s | — |

- **`lean-asm-wasm2c`**: **100% clean sweep over Rust `nano-lean 4t` all the way through 2.48 GB `Mathlib.Probability.CentralLimitTheorem`** (`19.91 s` vs `20.74 s`!) with 44.30M live Expr capacity (3 segments) + 3.15M Names (2 segments) inside Wasm32's 2 GiB linear memory, and live co-located `MetaDep` cutting Phase 1 `ht` on `Bochner` from `410 ms → 73 ms` (`5.6×`).
- **Pure `x86_64` (74.5 KiB)**: Ported L2 `TRANS_APP_HT` + direct transient `expr_mk_app` + non-App-only `EXPR_HT` + `SSE4.2 crc32q` + `SSE2` 32B equality + AOT direct-threaded hot reductions (`Eq.rec`, `Prod.fst/snd`, `Nat.add/sub/ble`), slashing `Deriv` to **`10.57 s`** and `Bochner` to **`16.17 s`**.

---

## 3. Hand-Written Assembly Opportunity Lab 6 (Track 7)
Built `x86_64/gold_lab6.s` (26 KiB zero-libc ELF) and `design/wave20_opportunities.md` (3×5-run Ivy Bridge hardware verified):
- **STRONG GO #1**: Branchless/SIMD `level_is_geq` (**`2.7×–3.8×`**) & 4-way SSE2 `lvl_list_eq` (**`2.0×–2.9×`**, ~80–120 LOC).
- **STRONG GO #2**: Full 16B `u8 tag` Hot-Cold Split `Expr` Arena (**`1.17×–1.94×`** + **2× Expr capacity** for 4+ GB Mathlib; 4-bit tag-packing is NO-GO).
- **STRONG GO #3**: `clone(CLONE_VM)` `r14` TLS worker pool + lock-free guided stealing (**`1.44×–1.72×`** one-shot, **`4.8×–6.3×`** persistent).
- **NO-GO**: `pread()` / `mmap(MAP_POPULATE)` (current 8T `mmap` demand-paging already hits `11.88 GB/s`).
