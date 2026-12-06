# Wave 17 — Design

## Goals
1. **6-for-6 Clean Sweep Over Rust `nano-lean 4t`: Unblock & Beat `nano-lean 4t` (`13.00 s`) on 1.50 GB `Mathlib.Analysis.Calculus.Deriv.Basic.ndjson` (309,338 decls, 24.18M exprs)** (`wat/00_header.wat`, `01_core.wat`, `05_ndjson.wat`, `09_par.wat`, `native/wasi_shim.c`):
   - Expand the contiguous Wasm Expr Arena from `20.97M` (`640 MiB`) → **`33.5M` (`1,024 MiB`, `0x06800000..0x467FFFFC` or clean non-conflicting layout)** while preserving `0x06800000 + (id << 5)` for `wat/02..08`!
   - **Target**: **100% PASS (`OK 299932`)** and **`< 12.0 s` (`-j 8`)** on 1.50 GB `Deriv.Basic` — beating Rust `nano-lean 4t` (`13.00 s`) and `nanoda` (`195.4 s`), while keeping all 5 existing massive corpora fast (`Init < 3.0 s`, `1.0 GiB MetricSpace < 8.4 s`) and `28/28` arena PASS!
2. **Formal Verification Phase 4A: Push Automated Symbolic Verification Past 65–75% of All Kernel Functions (~30–40% of All Bytecode!)** (`verify/Wasm/Syntax.lean`, `Decode.lean`, `Eval.lean`, `SymExec.lean`, `extract_all.py`, `Generated/AllKernelBytes.lean`, `Proofs/AutoMemSafe.lean`):
   - Backwards-compatibly extend `Wasm/Syntax`, `Decode`, `Eval`, and `SymExec` with `i64` ops, `memory.fill`, `br_table`, and richer arena-pointer invariants (`g_expr_cnt`, `g_name_cnt`, `g_lvl_cnt`, `g_decl_cnt`, `g_aux_ptr`, `g_str_ptr`).
   - **Target**: Auto-verify **250–300+ / 410 real kernel functions (65–75% of all functions, ~30–40% of all bytecode!)** via pure kernel `decide`/`rfl` with **0 `sorry`** and **0 custom axioms**.
3. **Formal Verification Phase 4B: Deep Mathematical Soundness of `Expr` Arena & Closed-Term Substitution (`verify/Generated/ExprSubstBytes.lean`, `verify/Proofs/ExprCore.lean`, `verify/Proofs/SubstSound.lean`)**:
   - Prove deep semantic properties on real executable Wasm bytecode with **0 `sorry`** and **0 custom axioms**:
     - `Expr` arena getters & `loose_bvar_range` / `has_fvar` metadata soundness,
     - Closed-term substitution invariance (`lbr == 0` → `$expr_instantiate1` / `$r2_inst_rev_closed` returns `e` unchanged with zero allocations!).
4. **Scale 69 KiB Pure `x86_64` Assembly to 1.50 GB Mathlib Calculus & Beat `nano-lean 4t` on `Std.Data.HashMap`** (`x86_64/00_runtime.s`..`04_ndjson.s`, `x86_64/Makefile`, `x86_64/test_x86.py`):
   - Expand `x86_64/`'s Expr Arena from `23M` → **`33.5M` Exprs (`1,024 MiB` demand-paged)** → **100% PASS on 1.50 GB `Mathlib.Analysis.Calculus.Deriv.Basic` (`< 22 s` `-j 8`, ~9× faster than `nanoda`)**!
   - Tighten `x86_64` Phase 2 so pure hand-written `x86_64` beats `nano-lean 4t` (`4.02 s`) on `Std.Data.HashMap` (`5.60 s → < 4.5 s`, stretch `< 4.0 s`)!
5. **Simplification (`wat/02_reduce.wat`, `03_checker.wat`, `x86_64/05_jit.s`) + 2.0+ GiB Mathlib Frontier (`harness/`)**:
   - Trim another **-500+ LOC** across `wat/02_reduce`/`03_checker` (pushing `wat/*.wat < 21,100 LOC`, `.wasm < 113 KiB`) and `x86_64/05_jit.s` (keeping `80/80` JIT tests PASS).
   - Export a **~2.0–2.5 GiB real Mathlib stress corpus** into gitignored `corpora/` with `nanoda` + `nano-lean` 1t/4t baselines and wire into `harness/bench_pure_wasm.py`.

## Parallel Tracks (100% Disjoint File Ownership)

| Track | Files Owned | Done Criteria |
| :--- | :--- | :--- |
| **Track 1** | `wat/00_header.wat`, `wat/01_core.wat`, `wat/05_ndjson.wat`, `wat/09_par.wat`, `native/wasi_shim.c` | **100% PASS** & **`< 12.0 s` (`-j 8`)** on 1.50 GB `Mathlib.Analysis.Calculus.Deriv.Basic` (beating `nl 4t` `13.00 s`!); 28/28 arena; zero broken offsets in `wat/02..08`. |
| **Track 2** | `verify/Wasm/*`, `verify/extract_all.py`, `verify/Generated/AllKernelBytes.lean`, `verify/Proofs/AutoMemSafe.lean` | Backwards-compatible `i64`/`memory.fill`/`br_table` + richer arena invariants in `SymExec`; **250–300+ / 410 functions (65–75% of kernel, ~30–40% bytecode)** auto-verified with 0 `sorry`, 0 custom axioms. |
| **Track 3** | `verify/Generated/ExprSubstBytes.lean`, `verify/Proofs/ExprCore.lean`, `verify/Proofs/SubstSound.lean` | Deep soundness proofs of `Expr` getters/metadata & closed-term substitution invariance (`lbr == 0` → identity) on real bytecode, 0 `sorry`, 0 custom axioms. |
| **Track 4** | `x86_64/00_runtime.s`..`04_ndjson.s`, `x86_64/Makefile`, `x86_64/test_x86.py` | **100% PASS** on 1.50 GB `Deriv.Basic` (`< 22 s` `-j 8`) in pure zero-libc `x86_64` assembly; `Std.Data.HashMap` `< 4.5 s`; 28/28 arena at `-j 1` & `-j 4`. |
| **Track 5** | `wat/02_reduce.wat`, `wat/03_checker.wat`, `x86_64/05_jit.s`, `harness/bench_big_corpora.py`, `harness/bench_pure_wasm.py` | `-500+` LOC in `wat/02,03` & `05_jit.s` (`.wasm < 114 KiB`, `80/80` JIT, `28/28` arena); export 2.0+ GiB Mathlib corpus + baselines. |
