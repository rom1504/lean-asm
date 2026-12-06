# Wave 18 Report: Vertical End-to-End Soundness Slice v1, Mandatory Gate, 1.96 GB Mathlib Speedup & Asm Lab 4

**Wave 18** delivered all 6 parallel tracks plus the **Mandatory Final Merge Gate** on the frozen merged executable (`build/lean_kernel_wasi.wasm`, `WASM_SHA256 = 4a6ab366d0e2296ccb814c0cbe47f59e6bd67742482a9954381f78219e513ae3`).

---

## 1. Formal Verification — Vertical End-to-End Soundness & Mandatory Gate (Tracks 1 & 2)

### Verification Foundation & Hygiene (Track 1)
- **Eliminated Legacy `Mem`**: Deleted legacy word/byte `Mem`, `State`, `evalInstr`, `execRaw` from `verify/Wasm/Eval.lean` and legacy SymExec helpers from `verify/Wasm/SymExec.lean`. All 12+ proof modules now execute solely over unified byte-addressed **`Wasm.ByteMem`** + `byteExecRaw`.
- **Single SHA-256-Bound Extractor & Sync Gate**: Deleted `verify/extract_wasm.py`; unified all 5 canonical `verify/Generated/*.lean` modules (`KernelBytes`, `AllKernelBytes`, `DeepKernelBytes`, `ExprSubstBytes`, `VerticalBytes`) under `verify/extract_all.py` + `verify/check_sync.py`.
- **Discharged Callee Hypotheses**: Discharged `LevelOrderEnv.h_mk_succ_n` (`$level_mk_succ_n` bytecode) in `verify/Proofs/LevelOrder.lean` and all 5 `h_expr_*` callee hypotheses in `verify/Proofs/ParAcyclicity.lean`. Remaining open hypotheses are explicitly audited in strict binary `verify/OBLIGATIONS.md` (no partial credit).
- **Mandatory Integration Gate (`make gate`)**: Enforces `verify/check_sync.py` (exact `WASM_SHA256` match), `0` `sorry` in `verify/*.lean`, `60/60` `lake build` PASS, `66/66` `CheckAxioms.lean` clean (standard Lean axioms only), and `lean-kernel-arena` + differential conformance on the **final merged executable**.

### Vertical End-to-End Soundness Slice v1 (Track 2)
- **Single Canonical Independent Spec (`verify/Spec/TypeTheory.lean`)**: Defined Lean4Lean-style `VName`, `VLevel`, `VExpr`, `VDecl`, `VEnv`, `VLctx`, mutual `IsDefEq` / `HasType`, `ValidDecl`, `ValidEnv` once — unifying `ExprCore.MathExpr` into `Spec.VExpr` (zero duplicated specs).
- **30+ Real Wasm32 Functions Verified End-to-End over `ByteMem`** with **ZERO unproven callee hypotheses** (`VerticalLeaf.lean`, `VerticalMid.lean`, `VerticalSoundness.lean`), synchronized to the final merged `build/lean_kernel_wasi.wasm` (`4a6ab366...`):
  1. `VerticalSoundness.infer_type_f1_sound` — arbitrary-fuel `byteExecRaw` soundness of `$infer_type` (func 253) for Fragment F1 (`FVar`, `Sort u`, monomorphic/polymorphic `Const`, recursive `MData`, infer-cache hits/puts) ⇒ `Spec.HasType` + core arena & `ArenaValid` preservation.
  2. `VerticalSoundness.infer_type_only_f1_sound` — `$infer_type_only` (func 254) ⇒ `Spec.HasType`.
  3. `VerticalSoundness.pi_formation_f1_sound` — `$infer_type` + `$level_mk_imax` + `$expr_mk_sort` ⇒ `Spec.HasType` (`ForallE`).
  4. `VerticalSoundness.axiom_decl_f1_sound` — `$env_find` + `$chk_lparams_unique` + `$chk_is_closed` + `$chk_expr_lparams_ok` + `$infer_type` + `$chk_expr_tag` ⇒ `Spec.ValidDecl` (`Axiom`).
  5. `VerticalSoundness.axiom_env_f1_sound` — `Spec.ValidEnv env → Spec.ValidEnv (ax :: env)`.
- **Core-Arena Frame Safety (`AutoMemSafe.lean`)**: `147 / 417` distinct functions (`8,429` bytes) verified over `ByteMem` on the final merged binary.

### Strict Obligation Status (`verify/OBLIGATIONS.md`, bound to `4a6ab366...`)
- **DISCHARGED**: `M0` (unified `ByteMem`), `M1` (147-func core-arena frame safety), `F0` (single SHA-256 sync across all 5 generated modules), `G0` (mandatory `make gate`), `V1` (Vertical End-to-End Soundness Slice F1 — all 5 flagship theorems, zero unproven callees).
- **OPEN** (honestly tracked with explicit remaining obligations): `L0` (`$level_mk_succ`/`$level_normalize` callees), `P0` (`$env_find`/`$chk_mk_name_u32x2`/Seg-0 closure), `E2` (recursive subst + cache epochs + `$expr_mk_*`), `E3` (WHNF), `E4` (`isDefEq`), `E5` (full `inferType`/`addDecl` beyond Fragment F1).

---

## 2. Speed, Conformance & Footprint (Tracks 3, 4 & 5)

### Final Merged Binary Sizes
- **`x86_64/build/lean-asm-x86`**: **`73.3 KiB`** (`75,096 B`, `46.5×` smaller than `nl-fast`)
- **`build/lean_kernel_wasi.wasm`**: **`116.1 KiB`** (`118,862 B`, `29.4×` smaller than `nl-fast`)
- **`build/lean-asm-wasm2c`**: **`271.9 KiB`** (`278,432 B`, **-20.5 KiB** vs Wave 17, `12.5×` smaller than `nl-fast`)

### Conformance
- **`lean-kernel-arena`**: **28 / 28 (100%)** across Wasm AOT, `lean-asm-wasm2c`, and `lean-asm-x86`.
- **`harness/bench_pure_wasm.py`**: **6 / 6 MATCH, 0 DIVERGE** (`ComputeBenchHard`: `x86` = **`18.06 ms`**, **`10.06×`** faster than `nl-fast`, **`35.8×`** faster than `nanoda`).
- **`x86_64/bench_jit.py`**: **80 / 80 JIT Unit Tests PASSED** (canaries intact).

### Final Merged Quiet-Host Benchmarks (`-j 8`, Warm Cache, Best of 2)
| Corpus | Size / Decls | W17 `w2c -j 8` | **W18 `w2c -j 8`** | **W18 `x86 -j 8`** | Rust `nl-fast` (4t) | Rust `nanoda` (1t) |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: |
| Full `Init` | 332 MiB / 58.5k | 2.92 s | **2.40 s** (`2.50×` vs `nl`) | **3.43 s** | 5.99 s | 66.08 s |
| `Std.Data.HashMap` | 360 MiB / 64.3k | 3.03 s | **2.41 s** (`1.67×` vs `nl`) | **3.48 s** | 4.02 s | 55.12 s |
| `Mathlib.Topology.MetricSpace` | 1.01 GiB / 233k | 8.50 s | **7.05 s** (`1.44×` vs `nl`) | **9.74 s** | 10.16 s | 141.97 s |
| `Mathlib.Analysis.Calculus.Deriv` | **1.50 GB** / 300k | 14.27 s | **10.82 s** (`1.20×` vs `nl`) | **15.76 s** | 13.00 s | 195.37 s |
| `Mathlib.MeasureTheory.Bochner` | **1.96 GB** / 355k | 27.92 s | **16.18 s** (**1.73×** vs W17) | **28.64 s** (**100% PASS**) | 14.87 s | 317.23 s |

### Key Technical Breakthroughs
- **Track 3 (`wat/` + `native/wasi_shim.c`)**: Per-depth `lctx_gen[id]` + `max_fvar` encoding in Expr `+0x1C` (eliminated ~83 CPU-s of inner-binder cache thrashing; top `Bochner` straggler `tensorTensorTensorComm._proof_2` dropped `7.90 s → 177 ms` = **44.6×**); arbitrary-arity `len >= 4` `$expr_subst_levels` cross-call cache; zero-alloc `$r2_statically_not_proof` + right-to-left iterative `$r2_is_def_eq_spine`; L3-friendly per-worker cache sizing + `MADV_NOHUGEPAGE`; packed `max_dep` + `Level.Param` precheck in Phase 1; fixed pre-existing non-short-circuiting `i32.and` OOB bug in `$r2_def_eq_lit_nat`.
- **Track 4 (`x86_64/`)**: Diagnosed & fixed `ERR 3` on 1.96 GB `Bochner.Basic` (missing `.Lde_unit_eta` fallthrough in `.Lde_s_proj`/`.Lde_s_const` for 0-field `Prod PUnit α` projections); fixed secondary `LSUBST_CACHE` transient-tagging soundness bug; added overlapped O(1) decl-acyclicity precheck, `NAME_MAP` O(1) `env_find`, and bidirectional `chk_check_type`.
- **Track 5 (Simplification & TCB Reduction)**: Removed **-1,054 net LOC** across `wat/` (-213 LOC), `native/wasi_shim.c` (-687 LOC, deleted superseded single-threaded Pass 1 fallback), and `x86_64/` (-154 LOC).

---

## 3. Hand-Written Assembly Opportunity Lab 4 (Track 6)
Built standalone zero-libc `x86_64/gold_lab4.s` (24 KiB ELF) and documented hardware measurements in `design/wave18_opportunities.md` (CPU: Ivy Bridge Xeon E3-1245 V2 — SSE2/SSSE3/SSE4.2/ERMS, no AVX2/BMI2):
- **STRONG GO (#1)**: Branchless `cmov` 2-way cache lookup (`6.28 ns/op` vs `10.2–14.3 ns/op`, **`1.55×–2.20×`**, projected `-0.5 to -1.1 s` on `x86_64`).
- **STRONG GO (#2)**: Register-pinned + hot-tag peeled (`APP`/`CONST`) dispatch (`4.06 ns/op` vs `8.5–10.3 ns/op`, **`2.06×–2.52×`**, projected `-0.4 to -0.8 s` on `x86_64`).
- **GO (#3)**: SSSE3 `pmaddubsw+pmaddwd` 8-digit decimal `u32` parser (`5.30 ns/op` vs `8.30 ns/op`, **`1.51×–1.57×`**).
- **CONDITIONAL GO**: Batched 8-way `prefetcht0` for Phase 1 `EXPR_HT` bulk insert (`1.08×–1.20×`).
- **NO-GO**: Hand-written SSE2/`movntdq` zeroing (Ivy Bridge ERMS `rep stosb` wins at `26–33 GiB/s`).
