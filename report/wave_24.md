# Wave 24 Report — Critical Audit & Assumption-Free `allKernelEnv` Witnesses, Full Self-Verification (`< 19 s`), `P0`/`E2`–`E5`/`C2` Progress & Pure `x86_64` #1 Speed Crown

**Bound Wasm Binary**: `build/lean_kernel_wasi.wasm` (`114,147 B` / `111.5 KiB`, `WASM_SHA256 = 619343822a2fcad4dd1b58f1af1aa58469a65abc6a502a31dfce8e4c8f2cf14a`).
**Pure `x86_64` Binary**: `x86_64/build/lean-asm-x86` (`84,472 B` / `82.5 KiB` static zero-libc ELF, 19/19 guard canaries intact).

---

## Mandatory Gate & Differential Validation (`=== GATE PASSED ===`)
- `verify/check_sync.py`: **SYNC OK** across all **19** modules in `verify/Generated/` (**397 / 405** Wasm functions auto-decoded, 78,190 code bytes; remaining 8 are 5 SIMD `v128` + 3 `i64.clz`/`i64.ctz`/`memory.size`).
- `lake build`: **450 / 450 jobs PASS**, **0 `sorry`**, **0 `set_option maxHeartbeats`**.
- `verify/check_axioms.py`: **233 / 233 audited theorems PASS**, strictly within `{propext, Classical.choice, Quot.sound}`.
- `verify/test_wasm_semantics.py`: **48 / 48 differential tests vs `wasmtime` PASS, 0 divergences**.
- `tests/test_arena.py`: **28 / 28 PASS**; `harness/bench_pure_wasm.py`: **6 / 6 MATCH, 0 DIVERGE**.

---

## Critical Audit & Actual Established Guarantees (Track 7, `af56bc0`)

Wave 24 audited Wave 23's flagship theorems against the **actual generated `ModuleEnv` (`Generated.All.allKernelEnv`)** and fixed two major soundness-credibility gaps:

1. **Removed vacuous Wave 23 `CoreDttBytecodeEnv` stubs & proved `allKernelEnv` satisfiability**:
   - Wave 23's `CoreDttBytecodeEnv` was unsatisfiable (simultaneously requiring `ExtendsVerticalEnv` and synthetic 4-instruction `inferCacheLookupInstrs` + `DefEqCachedBytecodeEnv` stubs).
   - Deleted `inferCacheLookupInstrs`, defined `RealCoreDttEnv` over 35 actual `Generated.All.spec_*` bindings, and proved **`allKernelEnv_satisfies_realCoreDttEnv`** (0 axioms), `allKernelEnv_whnfEvalContract`, and `allKernelEnv_declAllocContract`.
2. **Eliminated `hAddExec` on BOTH concrete witnesses (`Proofs.KernelWitness`)**:
   - Built a verified sparse word-map evaluator (`WordMem`, `FastExec`, `WitnessAsts`, `AddDeclExec`) proven sound against `Wasm.byteExecRaw` across all 71 dynamically invoked functions in `allKernelEnv`.
   - Proved **`polyIdAx_addDecl_exec_allKernelEnv`** and **`betaId_addDecl_exec_allKernelEnv`** (**0 assumptions**): real Wasm32 `$chk_add_decl` executes from `postInitMem` in `allKernelEnv` and returns `some ([1], g', m')`, yielding **`witness_polyIdAx_allKernelEnv_assumption_free`** and **`witness_betaId_allKernelEnv_assumption_free`**.
3. **Reopened `C1` to `OPEN` in `verify/OBLIGATIONS.md`**:
   - Discharged `declAllocSpec_allKernelEnv` and syntactic-`Sort` `ensureSortComplete_sort_fast_allKernelEnv`; `ensureSortComplete` (non-syntactic), `inferTypeComplete`, and `verifyPairComplete` remain open in `TypingCompletenessContracts`.
4. **Exact remaining debt for universal Core DTT soundness on `allKernelEnv`**:
   - Generalize `VerticalF3`'s `ExtendsVerticalEnv` (`=`) → `SubEnv` and `F3Contracts` (`st'.globals = g`) → monotone `ArenaMono A A'` so allocating real-bytecode proofs (`chk_infer_app_pwp`, `chk_infer_lam_pwp`, `chk_infer_forall_pwp`, `chk_infer_let_sound`) plug directly into `chk_add_decl_f3_sound` on `allKernelEnv`.
   - Replace `DefEqCachedBytecodeEnv` stubs (`DefEqCached.lean`) with real `spec_202`/`spec_205` proofs and close the mutual recursion knot (`infer_type` ↔ `chk_infer_*` ↔ `is_def_eq_types` ↔ `whnf`).

---

## Permanent Empirical Self-Verification Benchmark (`harness/self_verify.py`)

### 1. Wave 23 `Verify` Corpus (`770.91 MiB`, `14,765,042` lines) — **100% PASS on BOTH Kernels!**
| Engine | Verdict | Decls | Wall Time (`-j 8`) | Previously (Wave 23) |
|---|---|---:|---:|---|
| **`lean-asm-wasm2c`** | **ACCEPT** | `103,658` | **`17.64 s`** | >20 min hang/crash |
| **`lean-asm-x86`** | **ACCEPT** | `103,652` | **`18.39 s`** | `ERR 3` (`evalTypedPrim.eq_77`) |
| `nl-fast` | ACCEPT | `107,633` | `13.42 s` | `28.99 s` (under load) |

- **Root causes fixed in `wat/` (Track 1, `6bf4114`)**: `TRANS_HT` 100%-load probe infinite loop; `$red_to_lit_nat` `$g_r2_nat_stopped` leak + subexpr caching; 2 MiB L2 WHNF cache + `Const` Way-0 pinning; 512-call speculative `is_def_eq_spine` budget + guarded delta-unfold; NbE depth cap (`1024 → 160`) & Phase-2 reclaim threshold (`12K → 131K`).
- **Root causes fixed in `x86_64/` (Track 6, `acda280`)**: 64-arg stack buffer truncation in `unfold_delta_step` on 77-branch `Wasm.evalTypedPrim.eq_77` (rewrote to Work Stack A); 8-bit `loose_bvar_range` saturation (`BVar ≥ 255`, up to 1087 in `Verify`); 2048-bit bignum fallback for `Nat.*`; struct-eta `major_w` clobber; right-to-left `is_def_eq_spine` 4B-step stack overflow (rewrote to left-to-right); `TRANS_HT` full-table hang; dedicated 64 KiB `WHNF_CONST_CACHE`.

### 2. New Merged Wave 24 `Verify` Corpus (`803.15 MiB`, `15,357,585` lines, including Track 7's 71-function `AddDeclExec.lean` `rfl` proofs)
| Engine | Verdict | Decls | Wall Time (`-j 8`) | Detail |
|---|---|---:|---:|---|
| `nl-fast` | ACCEPT | `109,303` | `20.75 s` | Baseline |
| `lean-asm-wasm2c` | REJECT | — | `20.03 s` | `ERR 4` (Wave 25 target: Track 7 `AddDeclExec` `rfl`) |
| `lean-asm-x86` | TIMEOUT | — | `>60.0 s` | Timeout on Track 7 `AddDeclExec` `rfl` (Wave 25 target) |

---

## Quiet-Host `-j 8` Mathlib Benchmarks (Merged `main`, Best of 2, Warm Cache)

| Corpus | `nl-fast` (`-j 4`) | `wasm2c` (`-j 8`) | **`x86_64` (`-j 8`, `82.5 KiB`)** | `x86_64` vs Wave 23 |
|---|---:|---:|---:|---:|
| **`Deriv`** (1.50 GB, 300k decls) | `13.00 s` | `9.88 s` | **`7.84 s`** (`OK 299929`) | **-18.6%** (`9.63 → 7.84 s`) |
| **`Bochner`** (1.96 GB, 355k decls) | `14.87 s` | `14.31 s` | **`11.69 s`** (`OK 354548`) | **-16.3%** (`13.96 → 11.69 s`) |
| **`CentralLimitTheorem`** (2.48 GB, 397k decls) | `20.74 s` | `24.54 s` | **`18.68 s`** (`OK 397062`) | **-16.4%** (`22.34 → 18.68 s`) |

- **Single-thread CLI (`harness/bench_pure_wasm.py`, median of 3)**: `x86_64` `ComputeBenchHard` **`21.82 ms`** (`7.56×` faster than `nl 1t`, `21.1×` faster than `nanoda`), `Init.Prelude` **`37.28 ms`** (`2.00×`), `Init.Core` **`55.42 ms`** (`1.96×`).
- Pure zero-libc `x86_64` (`82.5 KiB`) is now **#1 fastest on every Mathlib & CLI benchmark**.

---

## Other Proof Tracks Merged (All ≤ 550 LOC/file, 0 `sorry`, 0 `maxHeartbeats`)
- **Track 2 (`e31cdeb`)**: Discharged full `$chk_mk_name_u32x2` → `$name_mk_str` → `$rehash_ht` call tree and `$env_find` on real `allKernelEnv` (`eval_chk_mk_name_u32x2_allKernel_sound`, `eval_env_find_allKernel_sound`); extended `extract_all.py` to **397/405** functions; added `Spec.ValidDeclStrict` / `Spec.ValidEnvStrict` + regression tests.
- **Track 3 (`ddc9451`)**: Discharged real-bytecode `PWP` proofs for `$whnf_eval` Delta/Proj/Quot/Iota, `$r2_is_def_eq_core` delta-height/proof-irrel/eta slices, and `$chk_infer_proj` field-walk loop + tag-10 dispatch — each with zero-axiom `allKernelEnv` satisfiability theorems.
- **Track 4 (`cacdb89`)**: Discharged `E4` constructor universe checks (`ctor_field_univ_check_pwp`), subsingleton elim (`subsingleton_init_pwp`), recursor prefix/rule/decl registration, `$add_inductive` (`add_inductive_pwp`), and concrete `Nat`/`Bool`/`List`/`Eq` `ValidInductStrict` instances.
- **Track 5 (`add506f`)**: Extended `Completeness` (`QuotProjInduct.lean`, `NdjsonComplete.lean`, keeping `C1`/`C2` `OPEN` pending `TypingCompletenessContracts`) and wired `NdjsonEntry` (`ParseDecl.lean`, `LineToAddDecl.lean`: `ndj_process_line_core_decl_sound`, `check_ndjson_core_decl_sound`).
