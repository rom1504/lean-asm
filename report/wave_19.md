# Wave 19 Report: Spec Audit, Real Entry-Point Vertical Soundness F2, Zero-TCB Wasm32 VCG, 100% Clean Sweep Through 1.96 GB Mathlib & Asm Lab 5

**Wave 19** delivered all **7 parallel tracks** plus the **strengthened Mandatory Final Merge Gate** (`make gate`) on the frozen final merged executables (`build/lean_kernel_wasi.wasm`, `WASM_SHA256 = eec4f0dfa41df818e47ee7ffd1ac9439d7f500231e71432108b6d0b8f9086676`).

---

## 1. Formal Verification — Spec Adequacy, Real Entry Points, Allocation/Miss & Zero-TCB VCG (Tracks 1, 2 & 7)

### Specification Adequacy (`verify/Spec/`, Track 1)
- **Fixed Critical Bug in `verify/Spec/TypeTheory.lean`**: Fixed `VExpr.instantiate1` argument order (`e.instantiate1 val = e[0 := val]`) across `IsDefEq.beta`, `IsDefEq.zeta`, `IsDefEq.lam`, `IsDefEq.forallE`, `HasType.app`, `HasType.letE`, `HasType.lam`, `HasType.forallE`.
- **Added `verify/Spec/SpecTests.lean`** (`S1` & `S2` `DISCHARGED`): Proved concrete semantic regression tests (`test_beta_id`, `test_beta_const`, `test_dep_app_typing`, `test_dep_app_concrete`, `test_zeta_reduce`, `test_let_concrete_typing`, `test_valid_env_polymorphic_id`) and metatheoretic roundtrip lemmas (`instantiate1_bvar0`, `instantiate1_bvar_succ`, `instantiate1_closed`, `abstract1_instantiate1_roundtrip`). Remaining Lean4Lean parity gaps are explicitly tracked in Section A of `verify/OBLIGATIONS.md`.

### `Init → ArenaValid` & Cache-Miss Allocation (`verify/Proofs/`, Track 1)
- **`I0` (`DISCHARGED`, `verify/Proofs/InitValid.lean`)**: Proved `initMem_arenaValid`, `init_validEnv`, and `postKernelInit_arenaValid` from zeroed 2,048 MiB Wasm32 linear memory through real compiled Wasm32 `$write_canaries` and `$check_canaries`.
- **`A0` (`verify/Proofs/ArenaAlloc.lean`)**: Proved `ArenaValid.extendLevel`, `level_intern_miss_sound` (all 4 non-zero constructors: `succ`, `max`, `imax`, `param`), and `level_mk_succ_miss_sound` directly on real extracted Wasm32 bytecode over `Wasm.ByteMem`.

### Real Acceptance Entry Points — Vertical Soundness Slice F2 (`verify/VerticalSoundnessF2.lean`, Track 2)
- Expanded `verify/Generated/VerticalBytes.lean` to **100 SHA-256-locked functions** (98/100 decode and execute directly from real Wasm32 bytecode).
- Connected the **actual Wasm32 declaration-acceptance entry points** directly over `ByteMem` (`byteExecRaw`):
  - **`$chk_add_decl` (257)**, **`$add_axiom` (258)**, **`$add_def` (259)**, **`$add_thm` (260)**, **`$env_insert` (233, ZERO callees)**, **`$chk_verify_decl_pair` (256)**, **`$chk_check_type` (255, ZERO callees)**, **`$chk_infer_sort` (244)**, **`$ensure_sort` (235)**.
  - Proved **`Spec.ValidDecl env d`**, **`Spec.ValidEnv (d :: env)`**, AND **`ArenaValid m' g' (d :: env) []`** preservation across real declaration acceptance (`Axiom`, `Def`, `Thm`).
  - Proved non-trivial beta-reduction & defeq (`beta_reduction_f2_sound`, `r2_inst_rev_closed_bvar0_sound`, `r2_def_eq_leaf_bvar_sound`, `chk_require_def_eq_types_eq_sound`) on pure `verticalEnv` with ZERO unproven callees.
  - Honestly isolated the 2 leaf opcodes outside frozen `Wasm.Instr` (`WhnfEvalContract` for `i64`/`call_indirect`, `DeclAllocContract` for `memory.fill`), keeping `V2` honestly marked `OPEN` in `verify/OBLIGATIONS.md`.

### Zero-TCB Verified Wasm32 Hoare Logic & Symbolic VCG (`H0` `DISCHARGED`, Track 7)
- **`verify/Wasm/Hoare.lean`** (1,493 lines): Compositional WP/Hoare calculus proved directly against `Wasm.byteExecRaw` / `ByteMem` (`seq`, `if`, `block`, `br`, `br_if`, `return`, `loop` invariant+measure, `call`, all 19 binops, `load`/`store`/`memory.copy`, and the **Region Frame Rule** `hoare_frame`).
- **`verify/Wasm/VCG.lean`** (326 lines): `wasm_step`, `wasm_vcg`, `wasm_call`, `wasm_frame` tactics.
- **`verify/Proofs/VCGDemo.lean`** (481 lines): Battle-tested on 6 real extracted kernel functions (`$lctx_get_type` 18→1 line, `$chk_expr_*` 20→1 line, `$cache_epoch_for` 25→4 lines, `$aux_alloc` 85→18 lines with `wasm_call` + `hoare_frame`, `$chk_is_closed` 108→45 lines).

### Strengthened Mandatory Integration Gate (`make gate`)
- Builds all 4 targets (`wasi`, `aot`, `native`, `x86`), verifies `check_sync.py` (`WASM_SHA256 = eec4f0df...`, 5/5 generated modules), checks `0` `sorry` in `verify/*.lean`, passes **78/78 `lake build` jobs**, enforces the strict axiom allowlist via **`verify/check_axioms.py`** (**95/95 theorems** strictly within `{propext, Classical.choice, Quot.sound}`), and passes **28/28 `lean-kernel-arena`** + **6/6 5-way differential**.

---

## 2. Speed, Conformance & Footprint (Tracks 3, 4 & 5)

### Final Merged Binary Sizes
- **`x86_64/build/lean-asm-x86`**: **`74.5 KiB`** (`76,248 B`, `45.8×` smaller than `nl-fast`)
- **`build/lean_kernel_wasi.wasm`**: **`111.8 KiB`** (`114,434 B`, **-4.4 KiB** vs Wave 18, `30.5×` smaller than `nl-fast`)
- **`build/lean-asm-wasm2c`**: **`268.0 KiB`** (`274,384 B`, **-4.0 KiB** vs Wave 18, `12.7×` smaller than `nl-fast`)

### Final Merged Quiet-Host Benchmarks (`-j 8`, Warm Cache, Best of 2)
| Corpus | Size / Decls | W18 `w2c` | **W19 `w2c -j 8`** | W18 `x86` | **W19 `x86 -j 8`** | Rust `nl-fast` (4t) | Rust `nanoda` (1t) |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| Full `Init` | 332 MiB / 58.5k | 2.40 s | **2.47 s** (`2.43×` vs `nl`) | 3.43 s | **2.74 s** (`2.19×` vs `nl`) | 5.99 s | 66.08 s |
| `Std.Data.HashMap` | 360 MiB / 64.3k | 2.41 s | **2.31 s** (`1.74×` vs `nl`) | 3.48 s | **2.82 s** (`1.43×` vs `nl`) | 4.02 s | 55.12 s |
| `MetricSpace` | 1.01 GiB / 233k | 7.05 s | **6.19 s** (`1.64×` vs `nl`) | 9.74 s | **8.16 s** (`1.25×` vs `nl`) | 10.16 s | 141.97 s |
| `Deriv` | **1.50 GB** / 300k | 10.82 s | **8.94 s** (`1.45×` vs `nl`) | 15.76 s | **12.18 s** (**beats `nl 4t`!**) | 13.00 s | 195.37 s |
| `Bochner` | **1.96 GB** / 355k | 16.18 s | **12.81 s** (**beats `nl 4t`!**) | 28.64 s | **17.73 s** (`1.62×` vs W18) | 14.87 s | 317.23 s |

- **100% clean sweep** for `lean-asm-wasm2c` over `nano-lean 4t` across every corpus through **1.96 GB `Bochner`** (`12.81 s` vs `14.87 s`, `24.8×` faster than `nanoda`)!
- **Pure 74.5 KiB `x86_64` assembly** now beats Rust `nano-lean 4t` all the way through **1.50 GB `Deriv`** (`12.18 s` vs `13.00 s`) and slashed `1.96 GB Bochner` from `28.64 s → 17.73 s` (`1.62×`)!
- **Track 5 Simplification**: Cut **-1,105 net LOC** across `wat/` (-640 LOC), `native/wasi_shim.c` (-192 LOC), and `x86_64/` (-273 LOC) with 0 warnings and zero speed regression.

---

## 3. Hand-Written Assembly Opportunity Lab 5 (Track 6)
Built `x86_64/gold_lab5.s` (27 KiB zero-libc ELF) and documented 3×5-run Ivy Bridge hardware measurements in `design/wave19_opportunities.md`:
- **STRONG GO (#1)**: `SSE4.2 crc32q` + `SSE2 pcmpeqd+pand+pmovmskb` 32B `Expr` equality (**`2.31×–2.34×`** faster `EXPR_HT` probe, ~40 LOC).
- **STRONG GO (#2)**: AOT register-peeled direct-threaded hot reductions (`Prod.fst`/`snd`, `Eq.rec`, `Decidable.rec`, `Nat.*`) (**`1.95×–1.98×`**, 96% of RWX JIT speedup with zero RWX/TCB cost).
- **CONDITIONAL GO (2.5–4.0 GB scaling)**: 16B hot-cold split `Expr` arena (**`2.82×–3.77×`** on L3-cliff DAGs + 2× capacity; 24B is **STRONG NO-GO**) and `clone(CLONE_VM)` TLS workers (**`1.3×–5.6×`** vs `fork()` COW).
