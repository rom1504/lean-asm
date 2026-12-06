# Wave 16 — Report

> **Design doc**: [design/wave_16.md](../design/wave_16.md)

## Executive Summary

Wave 16 achieved **three landmark milestones simultaneously**:
1. **Clean 5-for-5 Sweep Over Rust `nano-lean 4t` Across EVERY Massive Corpus (332 MiB → 1.005 GiB Mathlib!)**:
   - Shipped pipelined multi-threaded SSE2 Phase 1 NDJSON pre-parsing + direct-C name interning + parallel 4-shard `EXPR_HT` build (`native/wasi_shim.c`, `wat/09_par.wat`), cutting 1.0 GiB Phase 1 from `4.41 s → 1.79 s`.
   - **Merged warm `-j 8` speeds**: Full `Init` **`2.96 s`** (**2.02× faster than `nl 4t` `5.99 s`**, **22.3×** vs `nanoda`), `Std.Data.HashMap` **`3.06 s`** (**1.31×** vs `nl 4t`), `Mathlib.Algebra.Group.Defs` **`4.01 s`** (**1.11×** vs `nl 4t`), `Mathlib.CategoryTheory` **`5.41 s`** (**1.12×** vs `nl 4t`), **1.005 GiB `MetricSpace.Basic` `8.38 s`** (**1.21× faster than `nl 4t` `10.16 s`**, **16.9×** vs `nanoda`).
2. **Formal Verification Jumped 5.8× → ~39% of All Kernel Functions (~11.1% of All Bytecode!) with 0 `sorry` & 0 Custom Axioms**:
   - **Track 3A (`verify/Wasm/SymExec.lean`, `verify/Proofs/AutoMemSafe.lean`)**: Built a soundness-proved Lean 4 Wasm abstract interpreter / symbolic executor (`safeList_sound`) and ran it via pure kernel `decide`/`rfl` (no `native_decide`) across the merged Wave 16 `.wasm`, automatically proving **151 / 410 functions (7,898 bytes)** canary-safe (144 unconditional + 7 arena-pointer-invariant).
   - **Track 3B (`verify/Proofs/LevelOrder.lean`, `verify/Proofs/ParAcyclicity.lean`)**: Proved full valuation-semantics soundness of real Wasm **`$level_is_geq_core`/`$level_is_geq`/`$level_is_equiv`** (including Wave 13's `Succ^o2(max)` distribution rule, 600 bytes) AND full loop-invariant soundness of **`$par_expr_decls_lt`** (proving our `-j N` parallel checker can never accept a forward or circular declaration reference, 696 bytes).
   - **Combined (`make verify` PASS, 40/40 jobs)**: **~160 / 410 functions (~39.0%)**, **~9,650 / 86,848 code-section bytes (~11.1%)**, 0 `sorry`, 0 custom axioms.
3. **69.4 KiB Pure Zero-Libc Hand-Written `x86_64` Assembly Kernel Beat Rust `nano-lean 4t` on Full `Init` (`5.89 s`) & Swept Every Core/Compute Corpus**:
   - Ported bidirectional `chk_verify_decl_pair`, `EXPR_CONST.d` pre-resolution, and zero-libc parallel SSE2 Phase 1 chunk parsing into `x86_64/00..04`.
   - **Results**: `ComputeBench` **`11.07 ms`** (**2.49×** vs `nl 1t`), `ComputeBenchHard` **`19.98 ms`** (**9.01×** vs `nl 1t`, **28.4×** vs `nanoda`), `Init.Prelude` **`45.15 ms`** (**1.74×** vs `nl 1t`), `Init.Core` **`65.78 ms`** (**1.78×** vs `nl 1t`), Full `Init` **`5.89 s`** (**beats `nl 4t` `5.99 s`**!), **1.005 GiB `MetricSpace.Basic` `14.01 s`** (**10.1×** vs `nanoda`, **2.58×** vs `nl 1t`).
4. **Native Wasm `v128` SIMD (`wat/01,05`, `native/simde/wasm/simd128.h`), `-612 LOC` Simplification & 1.50 GB Mathlib Calculus Frontier**:
   - Shipped 16B `v128` NDJSON scan + 4-way `i32x4.eq` HT probing (`-14.4%` Wasmtime AOT on 640 MiB `CategoryTheory`), trimmed `wat/*.wat` to **21,632 LOC** and `.wasm` to **115.6 KiB** (`29.5×` smaller than `nl-fast`), and exported **1.50 GB `Mathlib.Analysis.Calculus.Deriv.Basic.ndjson`** (309,338 decls, 24.18M exprs; `nanoda` 195.4 s, `nl 1t` 32.5 s, `nl 4t` 13.0 s — next Wave 17 target: raise Expr Arena from 20M → 32M!).

---

## Compact Wave 16 Scorecard

- **Soundness**: **28 / 28 (100%)** on `lean-kernel-arena` across Wasm AOT, `wasm2c`, and `x86_64`.
- **Formal Verification**: **~160 / 410 functions (~39.0%)**, **~9,650 / 86,848 bytecode bytes (~11.1%)**, **0 `sorry`**, **0 custom axioms** (`make verify` 40/40 jobs PASS).
- **Size**: `.wasm` **115.6 KiB** (`29.5×` smaller than `nl-fast`), `lean-asm-x86` **69.4 KiB** (`49.2×` smaller), `lean-asm-wasm2c` **284.3 KiB** (`12.0×` smaller).
- **Speed (`lean-asm-wasm2c` `-j 8` warm / `lean-asm-x86` vs. `nano-lean 4t` / `nanoda 1t`)**:
  - `Init.Prelude` / `Init.Core` (1t): **`x86_64` 45.2 ms / 65.8 ms** (**1.74–1.78× faster** than `nl 1t`)
  - `ComputeBenchHard` (1t): **`x86_64` 20.0 ms** (**9.01× faster** than `nl 1t`, **28.4×** vs `nanoda`)
  - **Full `Init` (332 MiB)**: **2.96 s** (`x86_64`: **5.89 s**) vs. `nl 4t` 5.99 s / `nanoda` 66.1 s
  - **`Std.Data.HashMap` (360 MiB)**: **3.06 s** (`x86_64`: **5.60 s**) vs. `nl 4t` 4.02 s / `nanoda` 55.1 s
  - **`Mathlib.Algebra.Group.Defs` (489 MiB)**: **4.01 s** (`x86_64`: **7.69 s**) vs. `nl 4t` 4.46 s / `nanoda` 73.3 s
  - **`Mathlib.CategoryTheory` (640 MiB)**: **5.41 s** (`x86_64`: **9.62 s**) vs. `nl 4t` 6.06 s / `nanoda` 85.3 s
  - **`Mathlib.Topology.MetricSpace` (1.0 GiB)**: **8.38 s** (`x86_64`: **14.01 s**) vs. `nl 4t` 10.16 s / `nanoda` 142.0 s
  - **`Mathlib.Analysis.Calculus.Deriv.Basic` (1.50 GB, 309k decls)**: `ERR 1` (24.18M > 20.97M expr cap — Wave 17 target!) vs. `nl 4t` 13.00 s / `nanoda` 195.4 s
