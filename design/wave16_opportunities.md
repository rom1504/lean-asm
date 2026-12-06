# Wave 16 Architectural Opportunity Roadmap (Opportunity Lab Round 3)

**Author:** Wave 15 Track 5 (`x86_64/gold_lab3.s`, `x86_64/bench_gold_lab3.py`)  
**Hardware:** Intel Xeon E3-1245 V2 @ 3.40 GHz (4C/8T Ivy Bridge, 128 KiB L1d, 1 MiB L2, 8 MiB L3, SSE2/SSE4.2/AVX)  
**Toolchain:** `wasm-tools 1.264.0`, `wasmtime 51.0.0`, `wabt_wasi/bin/wasm2c`, `gcc -O3 -march=native`  
**Verification:** 100% PASS — all prototypes verified bit-for-bit against scalar & Python reference oracles (`python3 x86_64/bench_gold_lab3.py`).

---

## Executive Summary & GO / NO-GO Decisions

| # | Experiment | Headline Measured Result | Projected End-to-End Impact (1.0 GiB `MetricSpace.Basic`) | Complexity / TCB Risk | Recommendation |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **A** | **Multi-Threaded Phase 1 NDJSON Chunk Parsing + Lock-Free Merge** | **7.20 GB/s** (`93.2 ms` @ 8t on 640 MiB `CategoryTheory`, **13.06×** vs 1t scalar); **41.4 ms** direct arena + **113.5 ms** 4t sharded HT on 332 MiB `Init` | Cuts Phase 1 from `~4.3 s` → **`~1.0–1.2 s`** (**-3.1 s** wall-clock; drops total 1.0 GiB runtime from `~11.4 s` → **`~8.3 s`**, crushing `nano-lean 4t`'s `10.16 s`!) | Medium (~400 LOC C/asm in `wasi_shim.c` or `x86_64/04_ndjson.s`, zero kernel soundness TCB change) | **STRONG GO (#1 Priority for Wave 16)** |
| **B1** | **Wasm `v128` SIMD NDJSON Scanner** (`i8x16.eq` + `i8x16.bitmask`) | **10.08 GB/s** (`wasm2c`, **3.48×** vs 8B SWAR) & **8.45 GB/s** (`wasmtime` AOT, **3.25×** vs 8B SWAR) | `-0.8–1.2 s` on `wasmtime` AOT pure-Wasm builds; redundant if `wasm2c` adopts Exp A C/SSE2 pre-parser | Low (requires ~55-line `native/simde/wasm/simd128.h` SSE2 shim for `wasm2c`) | **CONDITIONAL GO** (great for pure-Wasm / `wasmtime` AOT) |
| **B2** | **4-Way Wasm `v128` SIMD Expr HT Probe** (`i32x4.eq` + `i32x4.bitmask`) | **8.28 ns/op** vs `11.32 ns/op` in `wasm2c` (**1.37×**); `18.45` vs `19.16 ns/op` in `wasmtime` (**1.04×**) | `-150–250 ms` on 1.0 GiB Phase 2 `expr_mk_app` HT misses (`wasm2c` only) | Medium (requires 4-slot group HT layout + SIMDe shim; outside `verify/` Wasm32 semantics) | **GO (Medium Priority, `wasm2c` only)** |
| **C** | **Bridge `x86_64/05_jit.s` into `lean-asm-wasm2c`** | `ComputeBenchHard`: `79.6 ms` (`wasm2c`) vs `45.3 ms` (`x86_64` JIT, **-34.3 ms**); `ComputeBench`: `wasm2c` already faster (`23.4` vs `26.7 ms`) | **~0 ms** on `Init` / `Std` / `Mathlib` (near-zero `Nat.rec` compute hotspots) | High (adds `PROT_RWX`, breaks ARM64/portable C, +4.8K LOC TCB coupling) | **NO-GO (Keep `x86_64/` as native JIT flagship)** |

---

## Experiment A — Multi-Threaded Phase 1 NDJSON Chunk Parsing & Lock-Free Merge

### Motivation
On 1.0 GiB `Mathlib.Topology.MetricSpace.Basic.ndjson`, Phase 1 serial NDJSON ingestion accounts for **~4.3 s** (~38% of total `11.42 s` wall-clock time). Profiling `Init.ndjson` (6,495,289 lines, 331.7 MiB) shows that **98.9%** of lines are pure expression/name/level definitions — and `{"app":{"arg":...,"fn":...},"ie":...}` alone is **80.5%** of all lines (`5,228,615` lines), while declarations (`thm`/`def`/`inductive`/`opaque`/`axiom`) are only **0.9%**.

### Prototype (`x86_64/gold_lab3.s` + `x86_64/bench_gold_lab3.py`)
1. **Newline-Aligned Chunk Split**: Split the `mmap`'d NDJSON file into `N` equal byte slices on `\n` boundaries (`O(N)` via `memchr`).
2. **Parallel Chunked Pre-Parser (`lab3_parse_chunk_sse2`)**: Each worker thread parses its chunk with **zero locks and zero shared writes**, emitting 32-byte binary `ChunkRec` structs (2 records/cache line):
   - Eliminates upfront `\n` pre-scanning on fast-path lines by matching canonical 64-bit JSON prefixes (`{"app":{`, `{"ie":`, `{"forallE":`, `{"in":`, `{"const":`, `{"bvar":`, `{"il":`) directly and verifying `}\n` in one pass.
   - Uses **SSE2 16-byte `pcmpeqb`/`pmovmskb`/`bsf`** for simultaneous `"` / `\` / `\n` scanning inside `in.str` strings and for skipping fallback/declaration lines (recording `(raw_off, line_len)` for the general parser).
   - **Verified 100% bit-for-bit identical** (`scalar == SSE2 == 4-chunk parallel split == Python json.loads()` oracle) on all 65,406 lines of `Init.Prelude.ndjson`.
3. **Lock-Free Arena & Sharded HT Merge (`lab3_merge_serial_direct`, `lab3_merge_ht_shard`)**:
   - Because `lean4export` v3.1.0 assigns dense, unique `ie` IDs (`0..M-1`), `EXPR_ARENA[ie + 1]` slots are **disjoint per line**, allowing lock-free parallel or streaming arena population (`41.4 ms` for 6.09M Exprs!).
   - For global `EXPR_HT` population (needed by Phase 2 hash-consing), partitioning `EXPR_HT` into `N` disjoint power-of-2 shards by top hash bits (`shard = (hash & ht_mask) >> shard_shift`, probing modulo `shard_mask`) enables **100% lock-free, atomic-free parallel HT construction** with zero false sharing!

### Measured Throughput (Real Corpora, Median of 3 Runs)

#### 1. `corpora/Init.ndjson` (331.7 MiB, 6,495,289 lines — 96.4% fast-path, 3.6% fallback/decls)

| Stage / Configuration | Wall Time (ms) | Throughput | Speedup vs 1t SSE2 | Speedup vs 1t Scalar |
| :--- | ---: | ---: | ---: | ---: |
| Parse — `1t Scalar` | `562.2 ms` | `0.62 GB/s` | `0.34×` | `1.00×` |
| Parse — `1t SSE2` | `188.5 ms` | `1.85 GB/s` | `1.00×` | `2.98×` |
| Parse — `2t SSE2` | `95.7 ms` | `3.63 GB/s` | `1.97×` | `5.87×` |
| Parse — `4t SSE2` | `86.3 ms` *(62.5 ms best)* | `4.03 GB/s` *(5.57 GB/s)* | `2.18×` *(2.97×)* | `6.51×` *(8.15×)* |
| Parse — `8t SSE2` | **`63.9 ms`** *(55.0 ms best)* | **`5.44 GB/s`** *(6.33 GB/s)* | **`2.95×`** *(3.37×)* | **`8.79×`** *(9.26×)* |
| Merge — Direct Arena (`6,087,222` Exprs, `1t`) | **`41.4 ms`** | `147M Expr/s` | — | — |
| Merge — 7-bit FP HT (`64 MiB`, `1t`, avg probes `1.29`) | `160.5 ms` | `37.9M ins/s` | `1.00×` | — |
| Merge — Lock-Free Sharded HT (`4t`) | **`113.5 ms`** *(83.2 ms best)* | **`53.6M ins/s`** | **`1.41×`** *(1.91×)* | — |
| Merge — Lock-Free Sharded HT (`8t`) | `118.4 ms` | `51.4M ins/s` | `1.36×` | — |

#### 2. `corpora/Mathlib.CategoryTheory.Category.Basic.ndjson` (639.6 MiB, 11,916,701 lines — 94.1% fast-path)

| Configuration | Wall Time (ms) | Throughput | Speedup vs 1t SSE2 | Speedup vs 1t Scalar |
| :--- | ---: | ---: | ---: | ---: |
| Parse — `1t Scalar` | `1,217.0 ms` | `0.55 GB/s` | `0.29×` | `1.00×` |
| Parse — `1t SSE2` | `355.2 ms` | `1.89 GB/s` | `1.00×` | `3.43×` |
| Parse — `2t SSE2` | `197.4 ms` | `3.40 GB/s` | `1.80×` | `6.17×` |
| Parse — `4t SSE2` | `107.7 ms` | `6.23 GB/s` | `3.30×` | `11.30×` |
| Parse — `8t SSE2` | **`93.2 ms`** | **`7.20 GB/s`** | **`3.81×`** | **`13.06×`** |

### Wave 16 Integration Plan (Lock-Free Merge into `Expr`/`Name`/`Level` Arenas)
1. **Stage 1 (Parallel, 8t)**: `mmap` stdin/file (or read into a shared buffer), split on `\n`, run `lab3_parse_chunk_sse2` (in `wasi_shim.c` via `pthread`s for `lean-asm-wasm2c`, or `clone` threads in `x86_64/04_ndjson.s`) into per-thread `ChunkRec[]` buffers.
2. **Stage 2a (Streaming / Direct Arena Populate, ~40–125 ms)**:
   - Intern `REC_IN_STR` names and `REC_IL_*` levels first (only ~4.6% of lines).
   - Populate `EXPR_ARENA[ie + 1]` directly in chunk order (propagating `loose_bvar_range`, `has_fvar`, `has_lp` in a single sequential pass since `fn < ie` and `arg < ie`), and invoke the existing general parser only on the `~3.6–5.9%` `REC_FALLBACK` lines (`thm`/`def`/`inductive`/escaped strings/`const` with non-empty `us`).
3. **Stage 2b (Parallel 4t Lock-Free Sharded HT Build, ~83–340 ms)**:
   - Run 4 workers on `lab3_merge_ht_shard` over `EXPR_ARENA[1..max_ie+1]` (4t is optimal on 4C/8T Ivy Bridge because HT insertion is L3/DRAM bandwidth-bound).
   - **Important detail**: Phase 2 `expr_mk_*` probes must use the same shard-local wrap (`(slot & shard_mask) | (shard_id << shard_shift)`) if sharded wrap is enabled, OR simply use standard global wrap and have each shard stop at its boundary with a tiny (<0.01%) serial overflow list — keeping Phase 2's `expr_mk_app` probe loop **100% unchanged**!

**Verdict: STRONG GO.** On 1.0 GiB `MetricSpace.Basic`, this cuts Phase 1 from `~4.3 s` to `~1.0–1.2 s`, saving **~3.1 s** wall-clock and putting `lean-asm-wasm2c` decisively ahead of `nano-lean 4t` (`~8.3 s` vs `10.16 s`).

---

## Experiment B — Wasm `v128` SIMD under `wasmtime` & `wasm2c`

### Critical Toolchain Finding
- `corpora/wasm-tools 1.264.0` and `corpora/wasmtime 51.0.0` (Cranelift AOT) support Wasm `v128` SIMD natively with zero extra flags.
- `corpora/wabt_wasi/bin/wasm2c` **also supports Wasm `v128` SIMD by default** (no `--enable-simd` flag needed; `--disable-simd` disables it).
- **Gotcha discovered**: `wasm2c`'s generated C emits `#include <simde/wasm/simd128.h>`, which is **absent** from both `corpora/wabt` and system headers. However, a **~55-line zero-dependency SSE2 shim header** (`native/simde/wasm/simd128.h` mapping `simde_v128_t` to `__m128i` and `simde_wasm_*` to `<emmintrin.h>`) compiles cleanly with `gcc -O3 -march=native` and lowers directly to native `movdqu` / `pcmpeqb` / `pmovmskb` / `pcmpeqd` / `movmskps` instructions!

### Measured Microbenchmark Results

#### B1 — 16-Byte Wasm `v128` SIMD NDJSON Scanner vs 8-Byte SWAR
*Workload:* Real `corpora/Init.Prelude.ndjson` (3.81 MiB, 65,406 lines) × 20 reps = `76.24 MiB`. Counts `'\n'`, `'"'`, `':'` (`sum = 1,077,488`, verified 100% identical to Python oracle).

| Runtime | 8-Byte SWAR | 16-Byte `v128` SIMD | Speedup |
| :--- | ---: | ---: | ---: |
| **`wasm2c` + `gcc -O3 -march=native`** | `26.31 ms` (`2,897.9 MB/s`) | **`7.56 ms` (`10,079.3 MB/s`)** | **`3.48×`** |
| **`wasmtime 51.0.0` (AOT `.cwasm`)** | `29.29 ms` (`2,603.1 MB/s`) | **`9.02 ms` (`8,448.9 MB/s`)** | **`3.25×`** |

#### B2 — 4-Way Wasm `v128` SIMD (`i32x4.eq` + `i32x4.bitmask`) 7-Bit FP Expr HT Probe vs Scalar Linear Probe
*Workload:* 4 MiB (1,048,576-slot) 7-bit fingerprint HT at 48% load (500,000 entries), 4,000,000 queries (70% hit / 30% miss). Exact hit checksum `699,902,682,392` verified identical across scalar, SIMD, `wasm2c`, and `wasmtime`.

| Runtime | Scalar Linear Probe | 4-Way `v128` SIMD Probe | Speedup |
| :--- | ---: | ---: | ---: |
| **`wasm2c` + `gcc -O3 -march=native`** | `45.29 ms` (`11.32 ns/op`) | **`33.13 ms` (`8.28 ns/op`)** | **`1.37×`** |
| **`wasmtime 51.0.0` (AOT `.cwasm`)** | `76.64 ms` (`19.16 ns/op`) | `73.81 ms` (`18.45 ns/op`) | `1.04×` |

### Analysis & Verdicts
- **B1 (`v128` NDJSON Scanner) — CONDITIONAL GO**: A clean **`3.25×–3.48×`** win (`8.45–10.08 GB/s`) in both `wasmtime` and `wasm2c`. Worth porting into `wat/05_ndjson.wat` for pure-Wasm / `wasmtime` AOT builds (and requires adding a tiny ~55-line `native/simde/wasm/simd128.h` shim for `wasm2c`). For `lean-asm-wasm2c` specifically, Experiment A's multi-threaded C/SSE2 pre-parser supersedes single-threaded Wasm NDJSON scanning.
- **B2 (`v128` 4-Way Expr HT Probe) — GO (Medium Priority, `wasm2c` only)**: **`1.37×`** faster (`11.32 → 8.28 ns/op`) in `wasm2c` because `gcc` eliminates bounds checks and turns 4 scalar compare-and-branch iterations into one `movdqa` + `pand` + `pcmpeqd` + `movmskps`. In `wasmtime` AOT, Cranelift's per-load guards and short average probe length (~1.3 slots at 48% load) limit the gain to `1.04×`. Note: keep `v128` helpers out of the `verify/` formally verified subset until `verify/Wasm/Eval.lean` models SIMD128.

---

## Experiment C — Bridging `x86_64/05_jit.s` into `lean-asm-wasm2c`

### Live Measured Gap (Median of 3 Wall-Clock Runs)

| Benchmark | `lean-asm-wasm2c` (Wasm NbE/VM) | `lean-asm-x86` (Live JIT) | `lean-asm-x86` (`--no-jit`) | `wasmtime` AOT | Gap (`wasm2c` vs `x86` JIT) |
| :--- | ---: | ---: | ---: | ---: | ---: |
| `ComputeBench.ndjson` (61 decls) | **`23.4 ms`** | `26.7 ms` *(16 JIT hits, 8.7 KiB)* | `43.4 ms` | `40.2 ms` | **`-3.3 ms` (`wasm2c` faster!)** |
| `ComputeBenchHard.ndjson` (82 decls) | `79.6 ms` | **`45.3 ms`** *(33 JIT hits, 22.2 KiB)* | `216.1 ms` | `149.7 ms` | **`+34.3 ms` (`1.76×`)** |

### Minimal Zero-Duplication Bridge Architecture (Evaluated Design)
Because `wat/00_header.wat` and `x86_64/01_core.s` share **identical linear arena offsets** (`EXPR_ARENA = 0x06800000`, `DECL_ARENA = 0x32800000`, `AUX_ARENA = 0x2E800000`, `NAME_ARENA = 0x02000000`, `LEVEL_ARENA = 0x05000000`, `WHNF_CACHE = 0x35000000`), bridging `x86_64/05_jit.o` into `lean-asm-wasm2c` is technically feasible without duplicating the JIT compiler:
1. **Wasm side (`wat/02_reduce.wat`)**: Add one optional host import `(import "env" "jit_try_eval" (func $jit_try_eval (param i32) (result i32)))` called before Wasm NbE/VM on closed `Nat.rec` applications (returns `0` in pure WASI/`wasmtime`).
2. **C/asm trampoline (`native/wasi_shim.c`)**: Save/restore `r15`, load `r15 = inst->w2c_memory.data`, stash `g_w2c_inst = inst`, and call `jit_try_eval(expr_id)` in `x86_64/05_jit.o`.
3. **8 Runtime Callback Shims**: `05_jit.s`'s non-benchmark hot path calls only 8 kernel symbols (`str_intern`, `name_mk_str`, `env_find`, `aux_alloc`, `u64_to_lit_nat`, `expr_mk_lit_nat_big`, `expr_mk_app`, `whnf`), which thin C wrappers can forward to `w2c_lean__kernel__wasi_*` exports.

### Honest Assessment & Verdict: **NO-GO**
Despite the clean shared-arena geometry, bridging `05_jit.s` into `lean-asm-wasm2c` is **not worth the complexity**:
1. **Negligible real-world speedup**: On `ComputeBench`, `lean-asm-wasm2c`'s Wasm NbE/VM is already faster (`23.4 ms` vs `26.7 ms`). Even on synthetic `ComputeBenchHard`, the total saving is only **34.3 ms**, and on real `Init`/`Std`/`Mathlib` corpora, `Nat.rec` compute reduction is `< 0.1%` of runtime.
2. **Portability & Security Regression**: Linking `05_jit.o` into `lean-asm-wasm2c` introduces `mmap(PROT_RWX)` (violating W^X), breaks portable C / ARM64 builds, adds ~4,800 LOC of x86_64 machine-code emission to `lean-asm-wasm2c`'s TCB, and locks `wat/`'s internal arena layout to `05_jit.s`.
3. **Clear Product Separation**: Keep `lean-asm-wasm2c` as our **portable, W^X-safe, formally-verified-core flagship** (accelerated by Experiments A & B), and keep `x86_64/lean-asm-x86` as our **zero-libc native x86_64 + live machine-code JIT flagship**.

---

## Recommended Wave 16 Execution Order
1. **Priority 1 — Experiment A (Parallel Phase 1 NDJSON + Lock-Free Sharded HT)**: Port `lab3_parse_chunk_sse2` + 4t/8t pthread chunking into `native/wasi_shim.c` (with a compact bulk-ingest entry point in `wat/05_ndjson.wat`) AND into `x86_64/04_ndjson.s`. Target: **1.0 GiB `MetricSpace.Basic` < 8.5 s** (decisively beating `nano-lean 4t` `10.16 s`).
2. **Priority 2 — Experiment B1/B2 (Selective Wasm `v128` SIMD)**: Add the 55-line `native/simde/wasm/simd128.h` header; adopt `v128` scanning in `wat/05_ndjson.wat` (3.25× for `wasmtime` AOT) and optionally 4-way `v128` probing for `EXPR_HT` in `wat/01_core.wat` (`1.37×` in `wasm2c`).
3. **Defer — Experiment C**: Do not bridge `05_jit.s` into `lean-asm-wasm2c`; keep `x86_64/` as the native JIT flagship.
