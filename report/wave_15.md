# Wave 15 — Report

> **Design docs**: [design/wave_15.md](../design/wave_15.md) | [design/wave16_opportunities.md](../design/wave16_opportunities.md)

## Executive Summary

Wave 15 delivered breakthroughs across all 5 parallel tracks:
1. **Track 1 — Formal Verification Phase 2 (`verify/`, `Makefile`) — 5.27× Bytecode Coverage Jump**:
   - Extended `verify/Wasm/` with `i32.load8_u`, `i32.store8`, `memory.copy`, signed comparisons, byte-level memory safety, and structured loop-invariant induction (`Wasm.eval_loop_invariant`).
   - Expanded coverage from **9 → 27 / 391 defined functions (6.91%)** and **314 → 1,656 / 88,343 code-section bytes (1.87%)** across **40 flagship theorems** with **0 `sorry`** and **0 custom axioms** — including full `$write_canaries`/`$check_canaries` round-trip, `$str_intern` & `$expr_get/set_has_lp` memory safety, and loop/inductive proofs for `$level_get_base`, `$level_get_offset`, `$level_is_nonzero`, `$lvl_list_eq`, `$level_mk_max`, `$level_mk_imax`.
   - **Self-check**: `lean-asm-wasm2c -j 4` checked all **59,634 declarations** (`341 MiB`) of its own formal verification proof in **`5.08 s`** (`OK 59634 (5075 ms)`).
2. **Track 2 — Direct-C SSE2/SWAR Phase 1 (`native/wasi_shim.c`, `wat/09_par.wat`)**:
   - Cut Phase 1 ingestion by **24–30%** (`MetricSpace.Basic` `4.41 → 3.37 s`) via direct-C SSE2/SWAR parsing, 1B/expr `c_meta` cache, 4-ahead spine prefetching, and `fstat` HT pre-sizing.
   - **Merged `-j 8` speeds**: Full `Init` **`3.84 s`** (**1.56× faster than `nano-lean 4t` `5.99 s`**), `Std.Data.HashMap` **`3.77 s`** (**beats `nano-lean 4t` `4.02 s`**), `Mathlib.Algebra.Group.Defs` **`5.07 s`**, `Mathlib.CategoryTheory` **`6.57 s`**, and **1.0 GiB `MetricSpace.Basic` `10.42 s`** (within **2.5%** of `nano-lean 4t` `10.16 s`, **13.6× faster than `nanoda`**).
3. **Track 3 — Gold-Lab Round 2 Ported into `x86_64/` (`61.4 KiB` zero-libc static ELF64)**:
   - Ported Zero-COW Transient `App`/`Expr` HTs, 16-byte SSE2 NDJSON + 4-digit SWAR decimal parsing, and register-only `whnf` spine + hybrid jump table.
   - **`lean-asm-x86` is now the fastest engine of all 5 on core & compute corpora**: `ComputeBench` **`15.1 ms`**, `ComputeBenchHard` **`21.4 ms`** (**8.62× faster than `nano-lean 1t`**, **28.6× faster than `nanoda`**), `Init.Core` **`73.3 ms`** (**1.70× faster than `nano-lean 1t`**, `48.5 MiB` RSS), `Init.Prelude` **`57.7 ms`**!
   - Massive corpora (`x86_64` `-j 8`): `Init` **`8.49 s`**, `Std.Data.HashMap` **`8.50 s`**, `Group.Defs` **`11.49 s`**, `CategoryTheory` **`14.45 s`**, **1.0 GiB `MetricSpace.Basic` `23.85 s`** (`-j 4`, **6.0× faster than `nanoda`**, **1.51× faster than `nano-lean 1t`**).
4. **Track 4 — Simplification & TCB Reduction (`x86_64/05_jit.s`, `wat/02,03`)**:
   - Cut **-1,695 LOC** (`-1,259` in `x86_64/05_jit.s`, `-436` in `wat/02,03`), shrinking `lean-asm-x86` from `65.0 → 61.4 KiB` (even with Track 3's new features!) and `wat/*.wat` to **`21,976 LOC`** (`80/80` JIT tests, `28/28` arena).
5. **Track 5 — Opportunity Lab Round 3 (`x86_64/gold_lab3.s`, `design/wave16_opportunities.md`)**:
   - Proved **8-thread SSE2 parallel Phase 1 NDJSON hits `7.20 GB/s` on 640 MiB `CategoryTheory` (`93 ms`, `13.1×` over scalar)** — projected to drop **1.0 GiB `MetricSpace.Basic` below `~8.5 s`** (beating `nano-lean 4t` `10.16 s` across EVERY corpus!) in Wave 16.
   - Proved Wasm `v128` SIMD hits **10.1 GB/s** (`3.5×`) & **1.37×** 4-way HT probe, and recorded a disciplined **NO-GO** on bridging `05_jit.s` into `wasm2c` to preserve W^X portability.

---

## Compact Wave 15 Scorecard

- **Soundness**: **28 / 28 (100%)** on `lean-kernel-arena` across Wasm AOT, `wasm2c`, and `x86_64`.
- **Formal Verification**: **27 / 391 functions (6.91%)**, **1,656 / 88,343 bytecode bytes (1.87%)**, **40 theorems**, **0 `sorry`**, **self-checked in `5.08 s`**.
  - *Remaining TCB*: `extract_wasm.py`, Wasm32 semantics (word+byte memory, `memory.copy`), caller preconditions (`aux`/`str`/`lctx`/`expr_has_lp` bounds, well-founded `LevelArena`), 364 unverified funcs, `wasm2c`/`gcc`/`wasmtime`/`wasi_shim.c`.
- **Size**: `.wasm` **116.2 KiB** (`29.4×` smaller than `nl-fast`), `lean-asm-wasm2c` **254.3 KiB** (`13.4×` smaller), `lean-asm-x86` **61.4 KiB** (`55.6×` smaller).
- **Speed (`lean-asm-wasm2c` `-j 8` / `lean-asm-x86` vs. `nano-lean 4t` / `nanoda 1t`)**:
  - `Init.Prelude` / `Init.Core` (1t): **57.0 ms / 73.3 ms** (`x86_64` `Init.Core` **1.70× faster** than `nl 1t`)
  - `ComputeBenchHard` (1t): **21.4 ms** (`x86_64` live JIT, **8.62× faster** than `nl 1t`, **28.6×** vs `nanoda`)
  - **Full `Init` (332 MiB)**: **3.84 s** (`x86_64`: 8.49 s) vs. `nl 4t` 5.99 s / `nanoda` 66.1 s
  - **`Std.Data.HashMap` (360 MiB)**: **3.77 s** (`x86_64`: 8.50 s) vs. `nl 4t` 4.02 s / `nanoda` 55.1 s
  - **`Mathlib.Algebra.Group.Defs` (489 MiB)**: **5.07 s** (`x86_64`: 11.49 s) vs. `nl 4t` 4.46 s / `nanoda` 73.3 s
  - **`Mathlib.CategoryTheory` (640 MiB)**: **6.57 s** (`x86_64`: 14.45 s) vs. `nl 4t` 6.06 s / `nanoda` 85.3 s
  - **`Mathlib.Topology.MetricSpace` (1.0 GiB)**: **10.42 s** (`x86_64`: 23.85 s) vs. `nl 4t` 10.16 s / `nanoda` 142.0 s
