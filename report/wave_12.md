# Wave 12 — Report

> **Design doc**: [design/wave_12.md](../design/wave_12.md)

## Executive Summary

Wave 12 hit **three headline milestones simultaneously**:
1. **Beat Rust `nano-lean` on Full 332 MiB `Init.ndjson` at BOTH 1 thread AND 4 threads!**
   - `lean-asm-wasm2c` (`-j 1`): **`13.16 s`** vs. `nano-lean 1t` `17.66 s` (**1.34× faster**) and `nanoda` `66.08 s` (**5.02× faster**).
   - `lean-asm-wasm2c` (`-j 4`): **`5.22 s`** (`5.07 s` at `-j 8`) vs. `nano-lean 4t` `5.99 s` (**1.15× faster**) and `nanoda` `66.08 s` (**12.66× faster**).
   - Root cause crushed: O(n²) `$red_to_lit_nat` trap on `Nat.pred`/`Nat.succ` inside `Char.succ?_eq._proof_1_10` (`decl=30878`, `6.37 s → ms`), zero-`expr_mk_app` iota/def-beta unfolding (eliminated 30M+ allocations), and sound `$infer_type_only` + `$is_def_eq_types`.
2. **Shrank `wat/` by -1,186 net lines (`-1,351` lines in Track 2 alone) and `.wasm` by -5.1 KiB (`120.8 → 115.7 KiB`)**:
   - Removed 293-line unreachable Work-Stack-A code in `$expr_subst_levels`, dead `$level_has_param`, and unified duplicated traversal/rehash/bitwise/NDJSON helpers while improving speed.
3. **48.9 KiB Zero-Libc Hand-Written `x86_64` Assembly Kernel (`x86_64/build/lean-asm-x86`) Reached 100% Full `Init.ndjson` AND 100% `Std.Data.HashMap.ndjson`!**
   - Full 332 MiB `Init.ndjson`: **100% PASS in `41.13 s`** (`397.8 MiB` RSS) — **1.61× faster than Rust `nanoda`** (`66.08 s`, `435.1 MiB` RSS) while being **27.1× smaller** (`48.9 KiB` vs `1.30 MiB`).
   - Bonus 360 MiB `Std.Data.HashMap.ndjson`: **100% PASS in `34.23 s`** — **1.61× faster than Rust `nanoda`** (`55.12 s`).
   - Live `PROT_EXEC` JIT on `ComputeBenchHard.ndjson`: **`64.06 ms`** — **fastest of all 5 engines** (**2.92× faster than `nano-lean 1t`**, **9.57× faster than `nanoda`**).
4. **Exported 1,005.6 MiB `Mathlib.Topology.MetricSpace.Basic.ndjson` (241,401 decls, 16.95M exprs)** & Added `--code-stats` LOC/Binary-Size Tracking:
   - Collected full reference baselines (`nanoda`: `141.97 s`, `nano-lean 1t`: `36.13 s`, `nano-lean 4t`: `10.16 s`) and pinpointed our next scaling target (`16.95M` exprs vs our `16.77M` = 512 MiB Expr arena cap).

---

## Wave 12 Conformance, Size & Speed Scorecard

### Code Size, Binary Footprint & Official Soundness (`lean-kernel-arena`)

| Engine / Source | Source LOC | Binary Size | Ratio vs. `nano-lean` | `lean-kernel-arena` |
| :--- | ---: | ---: | ---: | :---: |
| **`lean-asm-x86`** (`x86_64/*.s`, live `PROT_EXEC` JIT) | 14,410 | **48.9 KiB** (`50,104 B`) | **69.7× smaller** | **28 / 28 (100%)** |
| **`lean-asm` Wasm** (`wat/*.wat`, WASI) | **22,375** *(down from 23,561)* | **115.7 KiB** (`118,469 B`) | **29.5× smaller** | **28 / 28 (100%)** |
| **`lean-asm-wasm2c`** (+ `native/wasi_shim.c` 1,088 LOC) | 23,463 | **233.1 KiB** (`238,696 B`) | **14.6× smaller** | **28 / 28 (100%)** |
| Rust `nanoda_bin` (LTO) | — | 1.30 MiB | 2.6× smaller | 26 / 28 (92.9%) |
| Rust `nano-lean` (`nl-fast`) | — | 3.33 MiB | 1.0× | 28 / 28 (100%) |

### Core & Compute Corpora (3-iter Median Wall Time)

| Corpus | Size / Decls | `lean-asm` Wasm AOT | `lean-asm-wasm2c` 1t | `lean-asm-x86` (live JIT) | `nanoda` 1t | `nano-lean` 1t | Winner (1t) |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | :--- |
| **`ComputeBench`** | 46.8 KiB / 61 | 35.13 ms | **16.02 ms** (`1.68×` vs `nl`) | 30.64 ms | 54.52 ms | 26.97 ms | **`lean-asm-wasm2c`** |
| **`ComputeBenchHard`** | 151.0 KiB / 82 | 164.38 ms (`1.14×` vs `nl`) | 95.73 ms (`1.95×` vs `nl`) | **64.06 ms** (`2.92×` vs `nl`, `9.57×` vs `nanoda`) | 613.28 ms | 186.79 ms | **`lean-asm-x86` (JIT!)** |
| **`Init.Prelude`** | 3.6 MiB / 1,837 | 108.45 ms | **67.92 ms** (`1.13×` vs `nl`) | 100.32 ms | 209.59 ms | 76.99 ms | **`lean-asm-wasm2c`** |
| **`Init.Core`** | 6.2 MiB / 3,477 | 161.70 ms | **99.07 ms** (`1.22×` vs `nl`) | 149.08 ms | 328.56 ms | 120.42 ms | **`lean-asm-wasm2c`** |

### Massive Real Corpora (332 MiB – 1.0 GiB, Wall Time)

| Corpus | Size / Decls | `lean-asm-wasm2c` `-j 1` | `lean-asm-wasm2c` `-j 4` | `lean-asm-wasm2c` `-j 8` | `lean-asm-x86` (48.9 KiB) | `nanoda` 1t | `nano-lean` 1t | `nano-lean` 4t |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| **Full `Init.ndjson`** | 332 MiB / 59,978 | **13.16 s** (`1.34×` faster than `nl 1t`!) | **5.22 s** (`1.15×` faster than `nl 4t`!) | **5.07 s** | **41.13 s** (`1.61×` vs `nanoda`) | 66.08 s | 17.66 s | 5.99 s |
| **`Std.Data.HashMap`** | 360 MiB / 65,688 | **13.89 s** (`3.97×` vs `nanoda`) | **5.66 s** (`9.74×` vs `nanoda`) | **5.42 s** | **34.23 s** (`1.61×` vs `nanoda`) | 55.12 s | 8.50 s | 4.02 s |
| **`Mathlib.Algebra.Group.Defs`** | 489 MiB / 119,096 | **18.41 s** (`3.98×` vs `nanoda`) | **7.68 s** (`9.55×` vs `nanoda`) | **6.95 s** | (W13) | 73.34 s | 10.26 s | 4.46 s |
| **`Mathlib.CategoryTheory`** | 640 MiB / 165,906 | **24.18 s** (`3.53×` vs `nanoda`) | **10.90 s** (`7.82×` vs `nanoda`) | **9.72 s** | (W13) | 85.27 s | 13.71 s | 6.06 s |
| **`Mathlib.Topology.MetricSpace.Basic`** | **1,005.6 MiB** / 241,401 | — | `ERR 1` (16.95M > 16.77M expr cap) | — | (W13) | 141.97 s | 36.13 s | 10.16 s |

---

## Candid Remaining Gaps (Wave 13 Candidates)

1. **Unblock 1.0 GiB `Mathlib.Topology.MetricSpace.Basic.ndjson` (241,401 decls, 16.95M exprs)**:
   - Only ~176k expressions over our 512 MiB (16.77M) Expr arena cap! Growing the Expr arena (or compacting Expr records / dynamic Wasm memory growth) will unblock 1+ GiB Mathlib modules.
2. **Close the final `1.4–1.8×` gap to `nano-lean 4t` on `Std.Data.HashMap` & Mathlib** (`5.66 s` vs `4.02 s`, `7.68 s` vs `4.46 s`, `10.90 s` vs `6.06 s`):
   - Phase 1 (sequential NDJSON parse + `ind`/`quot`/`ax`) is now `2.1 s` / `2.8 s` / `4.2 s` — overlapping or speeding up Phase 1 ingestion + Phase 2 work will push Mathlib into `nano-lean 4t` territory.
3. **Scale `x86_64/` (`48.9 KiB`) to Mathlib (`Mathlib.Algebra.Group.Defs`) and add `-j N` fork parallelism to `x86_64/`**:
   - Our zero-libc `x86_64` assembly kernel already runs `Init` in `41.1 s` single-threaded — adding Linux `fork()` (`syscall 57`) parallelism + `02_reduce.s` optimizations would make a **~50 KiB pure `x86_64` assembly binary** race Rust `nano-lean` on `Init` and Mathlib!
