# Wave 10 — Report

> **Design doc**: [design/wave_10.md](../design/wave_10.md)

## Executive Summary

Wave 10 shipped all four parallel tracks with zero regressions:
1. **Track 1 (Mathlib Conformance & 2.26–2.66× Speedup)**: Unblocked **489 MiB `Mathlib.Algebra.Group.Defs.ndjson` (119,096 decls)** to **100% PASS (`38.78 s` 1t)** and cut full 332 MiB **`Init.ndjson` from `60.05 s` → `26.63 s` (1t, 2.26× faster)** and 360 MiB **`Std.Data.HashMap.ndjson` from `72.43 s` → `27.20 s` (1t, 2.66× faster)** — now **2.1× faster than Rust `nanoda`** on full `Init`.
2. **Track 2 (`-j N` Parallel Checking)**: Added zero-copy Linux COW `fork()` parallel theorem checking (`wat/09_par.wat` + `native/wasi_shim.c`), taking full `Init.ndjson` down to **`21.29 s` (`-j 4`)** (`2.82×` faster than Wave 9, **`2.6×` faster than `nanoda`**) and `Std.Data.HashMap.ndjson` down to **`24.71 s` (`-j 4`)**, with **28/28 `lean-kernel-arena`** and **4/4** adversarial soundness rejections verified under `-j 4`.
3. **Track 3 (Gold-Standard `x86_64` Assembly + Lean-to-`x86_64` `PROT_EXEC` JIT + 28/28 `x86_64` Arena)**:
   - Hand-written standalone **`x86_64/build/lean-asm-x86` (`37 KiB` zero-libc ELF64)** reached **28 / 28 (100% PERFECT)** on official `lean-kernel-arena` (up from 18/28).
   - Built hand-written Gold-Standard `x86_64` assembly (`x86_64/gold_bench.s`) and a real **Lean-to-`x86_64` `PROT_EXEC` JIT compiler (`x86_64/05_jit.s`)** that hits **`19.0 ns` on `fib 20` (`402,022×` faster than `$whnf`, `1.52×` of hand-written Gold `x86_64`)** and **`130.4 ns` on `deep_clos_beta_500` (`0.86×` — beats the hand-written loop)**.
4. **Track 4 (Diverse Corpora & 5-Engine Harness)**: Added `ComputeBench.ndjson` (real Lean 4 `rfl`/compute proofs; **5/5 ACCEPT/MATCH** across all 5 engines), exported `Mathlib.CategoryTheory.Category.Basic.ndjson` (640 MiB), and upgraded `harness/bench_pure_wasm.py` to 5 engines.

---

## Conformance & Speed Scorecard

### Binary Footprint

| Engine | Binary | Size | Ratio vs. `nano-lean` |
| :--- | :--- | ---: | ---: |
| **Hand-written `x86_64` asm** | `x86_64/build/lean-asm-x86` | **37 KiB** | **93.8× smaller** |
| **Hand-written Wasm (WASI)** | `build/lean_kernel_wasi.wasm` | **117 KiB** | **29.7× smaller** |
| **WAT → `wasm2c` + GCC `-O3 -flto`** | `build/lean-asm-wasm2c` | **225 KiB** | **15.4× smaller** |
| Rust `nanoda_bin` (LTO) | `corpora/nanoda_lib/.../nanoda_bin` | 1.3 MiB | 2.6× smaller |
| Rust `nano-lean` (`nl-fast`) | `corpora/nano-lean/.../nl-fast` | 3.4 MiB | 1.0× |

### Official Soundness & Conformance (`lean-kernel-arena`)

| Engine | Score | Notes |
| :--- | :---: | :--- |
| **`lean-asm` (Wasm AOT)** | **28 / 28 (100%)** | All positive + adversarial negative tests |
| **`lean-asm-wasm2c` (`-j 1` & `-j 4`)** | **28 / 28 (100%)** | + 4/4 parallel forward/circular-ref soundness tests |
| **`lean-asm-x86` (37 KiB `x86_64` asm)** | **28 / 28 (100%)** | Upgraded from 18/28 → 28/28 in Wave 10 |
| Rust `nano-lean` (`nl-fast`) | 28 / 28 (100%) | Reference oracle |
| Rust `nanoda_bin` | 26 / 28 (92.9%) | Fails 2 arena tests |

### End-to-End 5-Engine Corpus Benchmark (Wall Time)

| Corpus | Size / Decls | `lean-asm` Wasm AOT | `lean-asm-wasm2c` 1t | `lean-asm-wasm2c` `-j 4` | `lean-asm-x86` (37 KiB) | Rust `nanoda` 1t | Rust `nano-lean` 1t | Rust `nano-lean` 4t |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| **`ComputeBench.ndjson`** | 47 KiB / 76 | — | **21.15 ms** | **19.88 ms** | PASS | 56.04 ms | 25.75 ms | — |
| **`Init.Prelude.ndjson`** | 3.6 MiB / 2,121 | 118.66 ms (`108 ms` self) | **77.62 ms** (`66 ms` warm) | — | 122.83 ms | 194.96 ms | 72.70 ms | 41.28 ms |
| **`Init.Core.ndjson`** | 6.2 MiB / 3,913 | 200.82 ms (`190 ms` self) | **125.70 ms** | — | 191.56 ms | 307.04 ms | 111.25 ms | 61.03 ms |
| **Full `Init.ndjson`** | 332 MiB / 59,978 | 91.58 s (W9) | **26.63 s** | **21.29 s** | (W11) | ~55.5 s | ~7.2 s | ~3.1 s |
| **`Std.Data.HashMap.ndjson`** | 360 MiB / 65,688 | PASS | **27.20 s** | **24.71 s** | (W11) | ~61 s | ~8.0 s | ~3.5 s |
| **`Mathlib.Algebra.Group.Defs`** | 489 MiB / 119,096 | — | **38.78 s** | **38.83 s** | (W11) | FAIL (`exit 1`) | 11.82 s | 5.25 s |
| **`Mathlib.CategoryTheory...`** | 640 MiB | — | — | `ERR 1` (23.76 s) | (W11) | FAIL | — | — |

### 4-Tier Compiler Benchmark: `$whnf` vs. Bytecode VM vs. Lean-to-`x86_64` JIT vs. Gold-Standard `x86_64`

Measured in `x86_64/bench_jit.py` (24/24 unit tests, 100% exact numerical equivalence):

| Benchmark | Lean `$whnf` Interpreter | Lean-to-`x86_64` JIT (`05_jit.s`) | Gold-Standard Hand-Written `x86_64` (`gold_bench.s`) | JIT vs. `$whnf` | JIT vs. Gold `x86_64` | Emitted Code |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| **`nat_rec_fib_20`** | ~7.64 ms | **19.0 ns** | 12.5 ns | **402,022× faster** | **1.52×** | 98 B |
| **`nat_rec_sum_100000`** | ~281.0 ms | **53.5 µs** | 27.8 µs | **5,253× faster** | **1.92×** | 87 B (147 ns compile) |
| **`nat_rec_pow_3_50`** (`3^50`, 80-bit) | ~233.0 µs | **62.9 ns** | 50.8 ns | **3,705× faster** | **1.24×** | 106 B |
| **`deep_clos_beta_500`** | ~553.4 µs | **130.4 ns** | 151.6 ns | **4,244× faster** | **0.86× (beats Gold!)** | — |

---

## Key Technical Changes

- **Track 1 (`wat/00_header.wat`, `wat/01_core.wat`, `wat/02_reduce.wat`, `wat/05_ndjson.wat`)**:
  - Fixed 4 real Mathlib bugs: lazy-delta skipping optimistic argument comparison on `abbrev` matchers; saving/clearing `$g_r2_in_red_nat` across `PROJ`/`REC_MAJOR`/`QUOT_MAJOR` frames; removing spurious `num_minors == 1` check in `iota_try_eta_struct` for nested structure recursors; tiered O(1) `$expr_reclaim_fast` + thresholds (`delta > 16384`, `g_expr > 9.5M && delta > 256`, `g_expr > 11.0M`).
  - Added `$r2_is_def_eq_app` spine unwinding, `has_level_param` bitsets (`0x37400000` / `0x37800000`) + 2 MiB persistent `LevelSubst` cache (`0x37200000`), and 512 KiB L2-resident `App` hash-consing cache (`0x37500000`).
- **Track 2 (`wat/09_par.wat`, `native/wasi_shim.c`, `Makefile`)**:
  - Zero-copy Linux COW `fork()` worker pool (`-j 1..16`) with atomic work-stealing (`WORKER_CHUNK = 4`) and `$par_expr_decls_lt` soundness check ensuring theorems never reference later/circular declarations.
- **Track 3 (`x86_64/03_checker.s`, `x86_64/04_ndjson.s`, `x86_64/gold_bench.s`, `x86_64/05_jit.s`, `x86_64/bench_jit.py`, `x86_64/Makefile`)**:
  - Fixed remaining 10 `lean-kernel-arena` soundness checks in `x86_64/` → **28/28 (100%)**.
  - Implemented hand-written Gold-Standard `x86_64` reference kernels and a `PROT_EXEC` Lean-to-`x86_64` JIT compiler (`build/libjit_bench.so`).
- **Track 4 (`tests/bench_compute.lean`, `harness/gen_compute_ndjson.py`, `harness/bench_pure_wasm.py`)**:
  - Generated `ComputeBench.ndjson`, exported `Mathlib.CategoryTheory.Category.Basic.ndjson`, and upgraded the benchmark harness to 5 engines.

---

## Candid Gaps & Next Steps (Wave 11 Candidates)

1. **`Mathlib.CategoryTheory.Category.Basic.ndjson` (640 MiB)** currently exits with `ERR 1` at `23.76 s` (likely hitting the 11M `Expr` arena cap or a new heavy universe-polymorphic Mathlib edge case).
2. **`-j 4` scaling on `Mathlib.Algebra.Group.Defs` (`38.78 s` 1t → `38.83 s` 4t)**: single-threaded NDJSON parse + `def`/recursor checking dominates; overlapping streaming parse with checking or parallelizing `def` value-checking (after type-checking) would unlock multi-core scaling on Mathlib.
3. **`nano-lean` gap on massive corpora (`21.29 s` vs `~3.1 s` on `Init`, `38.8 s` vs `5.25 s` on `Mathlib.Algebra.Group.Defs`)**: single-threaded `Init` (`26.63 s` vs `~7.2 s`) is now 3.7× behind `nano-lean` (down from 8.3× in Wave 9!). Closing the remaining gap requires profiling the new post-Track-1 hot spots and parallelizing `def` bodies.
4. **Live `x86_64` JIT + `x86_64/` scale-up**: Wire `x86_64/05_jit.s` live into `x86_64/02_reduce.s` and push the 37 KiB hand-written `x86_64` kernel from `Init.Core` to full 332 MiB `Init.ndjson` and Mathlib.
