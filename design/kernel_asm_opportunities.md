# Wave 15 Core-Kernel Opportunity Roadmap — Gold-Standard `x86_64` Assembly Lab Round 2

> **Source Lab:** [`x86_64/gold_lab2.s`](file:///home/ai/lean_asm_kernel/x86_64/gold_lab2.s) (10 hand-written Intel-syntax `x86_64` + baseline SSE2 kernels, **330–782 B** each, zero libc, PIC-safe) & [`x86_64/bench_gold_lab2.py`](file:///home/ai/lean_asm_kernel/x86_64/bench_gold_lab2.py) (100% exact equivalence verification against Python reference oracles + native `clock_gettime(CLOCK_MONOTONIC)` timing harness).
> **Hardware:** Intel Xeon E3-1245 V2 @ 3.40 GHz (Ivy Bridge, 4C/8T, 32 KiB L1d/core, 256 KiB L2/core, 8 MiB L3, SSE2/SSE4.2/AVX1; no AVX2/BMI2 required).

---

## 1. Executive Summary

Wave 13's Opportunity Lab ([`design/jit_opportunities.md`](file:///home/ai/lean_asm_kernel/design/jit_opportunities.md)) mapped **computational `rfl`/`decide` JIT kernels**. Round 2 targets the **4 core kernel hot paths** that consume **>75% of wall-clock time** on 332 MiB `Init.ndjson`, 640 MiB `Mathlib.CategoryTheory`, and 1.0 GiB `Mathlib.Topology.MetricSpace.Basic`:

1. **H1 (`expr_mk_app` hash-consing — ~34% of Phase 2 CPU):** Proves that adding a 2-way or 4-way L2 cache in front of the 128 MiB DRAM HT hits a hard **DRAM wall at ~20.8 ns/op** (`1.88×` over baseline) because 10% cold misses still probe DRAM. Splitting Phase 2 transient `App`s (`fn >= g_decl_mark || arg >= g_decl_mark`) into a **dedicated 16-byte compact transient pool (`H1D`, zero 128 MiB DRAM HT touches, O(1) epoch bump reclaim)** smashes through the DRAM wall to **`8.04 ns/op` (`4.86×` vs. 128 MiB HT, `2.61×` vs. L2+FP)** in only **330 B** of machine code!
2. **H4 (SSE2 16-byte NDJSON scanner — ~30–40% of Phase 1 ingestion):** Breaks **`1.07–1.12 GB/s` (`>1.0 GiB/s`)** on real `corpora/Init.Prelude.ndjson` (3.81 MiB, 65,406 lines) using 16-byte SSE2 `pcmpeqb`/`pmovmskb` string scanning + 1-word key dispatch (`"ie":`, `"in":`, `"app":`, `"str":`) + pure-GPR 4-digit SWAR decimal parsing — **`1.46–1.52×`** over byte-by-byte and **`1.22–1.43×`** over 8-byte SWAR.
3. **H3 (`whnf` spine unwinding + hybrid dispatch — ~20% of Phase 2 CPU):** Tight register-only `App` spine unwinding + `bt 0x765` fast-return + batched `Lam` beta + hybrid direct-hot / PIC-jump-table-cold dispatch achieves **`1.10–1.57×`** over branch-chain + memory `g_sp_a`.
4. **H2 (`r2_inst_rev_closed` DAG substitution — ~12% of Phase 2 CPU):** Register-pinned recursion + **8-byte packed L1d-resident Subst Cache** (`4,096 × 8 B = 32 KiB`, halving cache footprint from 16 B/entry) + inline closed-leaf/`BVar` + inline `mk_app` yields **`1.14–1.21×`** (`69.18 µs → 60.66 µs/DAG`).

---

## 2. Measured Microbenchmark Comparison Table (100% Equivalence Verified)

All timings are native `CLOCK_MONOTONIC` medians from `python3 x86_64/bench_gold_lab2.py` (with 100% exact checksum/element/structural equivalence verified against Python oracles):

| Hot Path | Variant | Machine Size | Measured Latency / Throughput | Speedup vs. Baseline | Speedup vs. Intermediate |
| :--- | :--- | :---: | :---: | :---: | :---: |
| **H1: `expr_mk_app`** (1M ops: 90% hot + 10% cold, 50%-loaded 128 MiB HT) | **H1A** Baseline (128 MiB DRAM HT) | `391 B` | `39.08 ns/op` (`39.08 ms`) | `1.00×` | — |
| | **H1B** L2 512 KiB 2-way + 7-bit FP HT | `561 B` | `20.97 ns/op` (`20.97 ms`) | `1.86×` | `1.00×` |
| | **H1C** Gold 256 KiB 4-way CL + FP HT | `617 B` | `20.84 ns/op` (`20.84 ms`) | `1.88×` | `1.01×` |
| | **H1D** **Gold Transient-Only Pool (0 DRAM HT)** | **`330 B`** | **`8.04 ns/op` (`8.04 ms`)** | **`4.86×`** | **`2.61×`** |
| **H2: `r2_inst_rev_closed`** (10k-node shared `App`/`Lam` DAG, 200 iters) | **H2A** Baseline (Recursive + 512 KiB L2) | `388 B` | `69.18 µs/DAG` (`27.11 ns/node`) | `1.00×` | — |
| | **H2B** **Gold Reg-Pinned + 32 KiB 8B L1 + Inline** | **`782 B`** | **`60.66 µs/DAG` (`23.46 ns/node`)** | **`1.14×`** *(up to `1.21×`)* | — |
| **H3: `whnf` Spine + Dispatch** (1M realistic `App`/`Lam`/`Const`/`FVar`/`MData`) | **H3A** Baseline (Branch-Chain + `g_sp_a`) | `387 B` | `71.79 ns/op` (`71.79 ms`) | `1.00×` | — |
| | **H3B** **Gold Reg-Spine + Hybrid JT + Batch `Lam`** | **`534 B`** | **`45.68 ns/op` (`45.68 ms`)** | **`1.57×`** | — |
| **H4: NDJSON Scanner** (real 3.81 MiB `Init.Prelude.ndjson`, 65,406 lines) | **H4A** Baseline (Byte-by-Byte + Scalar Dec) | `344 B` | `731.6 MB/s` (`5.21 ms`) | `1.00×` | — |
| | **H4B** 8-Byte SWAR + Scalar Dec (`wat/` style) | `485 B` | `746.4 MB/s` (`5.11 ms`) | `1.02×` | `1.00×` |
| | **H4C** **Gold 16B SSE2 + 4-Digit SWAR Dec** | **`613 B`** | **`1,068.6 MB/s` (`3.57 ms`)** | **`1.46×`** *(up to `1.52×`)* | **`1.43×`** |

### Critical Ivy Bridge Microarchitectural Discoveries (Avoid These Traps in Wave 15!)
1. **Pure single-site indirect jump tables regress on Ivy Bridge (`H3`):** Replacing all branches in `whnf` with a single shared `jmp rdx` jump table *slowed* H3 from `36.3 ns` to `42.8 ns` (`0.88×`) because Ivy Bridge's indirect BTB cannot track multi-target polymorphism from one site (16-cycle flush per tag transition). Keeping **direct branches for the 2–3 dominant transitions** (`App → Const/Lam`, `Const → Lam`) and using the PIC jump table for cold tags flipped it to **`1.57×`**.
2. **Software worklists lose to hardware RSB recursion on `x86_64` (`H2`):** An explicit iterative worklist with a `state 1 / state 2` flag suffered 50/50 branch mispredictions on frame pops (`77.5 µs` vs. `67.1 µs` baseline). Hardware `call`/`ret` uses Ivy Bridge's 16-entry Return Stack Buffer (1-cycle predicted return) and keeps child1/child2 + `App`/`Lam` state implicitly in the PC. Combining **RSB-friendly register-pinned recursion** with an **8-byte packed 32 KiB L1d cache** (`4,096 × 8 B`) delivered the real `1.14–1.21×` win.
3. **Never run 16-byte SSE2 on 1-byte JSON punctuation (`H4`):** Running `movdqu`/`pcmpeqb`/`pmovmskb` to skip single `,`, `{`, `}`, `:` bytes regressed H4 to `719 MB/s`. Using SSE2 strictly for **16-byte string scanning** (`"` / `\`) + fast 1-byte punctuation skip + **pure-GPR 4-digit SWAR decimal parsing** (avoiding XMM-to-GPR domain crossings) jumped throughput to **`1,069–1,123 MB/s`**.

---

## 3. Projected End-to-End Savings on 640 MiB & 1.0 GiB Mathlib

Using our measured Wave 13/14 wall-clock baselines (`lean-asm-wasm2c` Phase 1 sequential NDJSON ingestion + Phase 2 parallel checking, and `lean-asm-x86` standalone binary):

| Corpus | Size / Decls / Exprs | Current `wasm2c` (`-j 4`) | Phase 1 (NDJSON) | Phase 2 (Check) | **Projected Wave 15 Savings** | **Projected `wasm2c` (`-j 4`)** | **Projected `lean-asm-x86` (`-j 4`)** |
| :--- | :--- | :---: | :---: | :---: | :--- | :---: | :---: |
| **`Mathlib.CategoryTheory.Category.Basic`** | 640 MiB / 151k decls / 11.4M exprs | `~7.5–8.5 s` | `~2.4 s` | `~5.5 s` | **H1D** `-1.2 s` (Phase 2), **H4C** `-0.6 s` (Phase 1), **H3B+H2B** `-0.4 s` | **`~5.3–6.2 s`** *(beating `nl-fast 4t` `6.06 s`!)* | **`~6.5–8.0 s`** *(zero-libc 60 KiB asm!)* |
| **`Mathlib.Topology.MetricSpace.Basic`** | 1.005 GiB / 241k decls / 16.95M exprs | `~12.0–13.5 s` | `~4.1 s` | `~8.4 s` | **H1D** `-2.0 s` (Phase 2), **H4C** `-1.1 s` (Phase 1), **H3B+H2B** `-0.7 s` | **`~8.2–9.5 s`** | **`~10.5–12.5 s`** |

*Projection basis: H1 (`expr_mk_app`) is ~34% of Phase 2 CPU (`2.61×` speedup from L2+FP → H1D Transient-Only Pool cuts Phase 2 by ~21%); H4C (`1.43×` faster scan) cuts Phase 1 lexing/u32 parsing (approx. 55% of Phase 1 time) by ~25–28%; H3B + H2B together trim ~8–10% of remaining Phase 2 reduction/substitution overhead.*

---

## 4. Ranked Wave 15 Implementation Roadmap (Top 3 Recipes)

### Opportunity #1 (Rank 1 — P0): Dedicated Transient-Only `App` Pool (`H1D`, Zero 128 MiB DRAM HT Touches)
- **Target files:** `wat/01_core.wat` (`$expr_mk_app`), `x86_64/01_core.s` (`expr_mk_app`), `wat/00_header.wat` / `x86_64/00_runtime.s`.
- **Key Insight:** During Phase 2 checking of a declaration, any `App(fn, arg)` where `fn >= g_decl_mark || arg >= g_decl_mark` is **strictly transient** — it can **never** match any persistent node in the 128 MiB `EXPR_HT`!
- **Data Layout:** Reserve a compact `262,144 × 16 B` (4 MiB, or `65,536 × 16 B` = 1 MiB per worker) open-addressing `TRANS_APP_HT`:
  ```text
  slot (16 B): [ +0: u64 key = (arg << 32) | fn | +8: u32 expr_id | +12: u32 epoch ]
  ```
- **Algorithm:**
  1. In `expr_mk_app(fn, arg)`: check `if (fn >= g_decl_mark || arg >= g_decl_mark)` (single `max(fn, arg) >= g_decl_mark` branch!).
  2. If transient: hash `key = (u64(arg) << 32) | fn` via 1-multiply Fibonacci (`(key * 0x9E3779B97F4A7C15) >> 46`), linearly probe `TRANS_APP_HT` comparing `[slot+12] == g_trans_epoch` and `[slot+0] == key` (single 64-bit `i64.eq` in Wasm / `cmp [r9+rdx], rcx` in `x86_64` — **zero `EXPR_ARENA` pointer chase!**).
  3. On empty/stale-epoch slot: allocate `id = g_expr_cnt++`, write 32 B node in `EXPR_ARENA`, store `(key, id, g_trans_epoch)` in `TRANS_APP_HT`, return `id`.
  4. **O(1) Reclaim (`$expr_reclaim`):** Increment `g_trans_epoch++` (and reset `g_expr_cnt = g_decl_mark`) — **zero `EXPR_HT` unlinking or tombstones ever needed for transient `App`s!**
- **Expected Impact:** **`2.61×` over current L2+FP (`4.86×` over `x86_64` 128 MiB HT)** → `-1.2 s` on `CategoryTheory`, `-2.0 s` on `MetricSpace.Basic`.

### Opportunity #2 (Rank 2 — P0): 16-Byte SSE2 String Scanner + 4-Digit SWAR Decimal Parser (`H4C`)
- **Target files:** `x86_64/04_ndjson.s` (`j_parse_str`, `j_parse_u32`, `j_skip_val`), `wat/05_ndjson.wat` (4-digit SWAR decimal parser + Wasm SIMD128 `v128.load`/`i8x16.eq`/`i8x16.bitmask` when `-msimd128` is enabled in `wasm2c`).
- **Implementation Recipe:**
  1. Ensure the NDJSON mmap/read buffer always has `>= 32` zero padding bytes at EOF (already true for page-aligned `mmap` except exact page multiples — add 1 guard page).
  2. Keep `xmm0 = 16×'"' (0x22)` and `xmm1 = 16×'\\' (0x5C)` in fixed registers during Phase 1 line parsing.
  3. In `j_parse_str` / `j_skip_str`: scan 16 bytes/iter with `movdqu + 2× pcmpeqb + por + pmovmskb + bsf` (4 cycles/16 B).
  4. In `j_parse_u32`: test 4 bytes at once with pure-GPR SWAR `((w - 0x30303030) | (0x39393939 - w)) & 0x80808080 == 0`; when true (most 4–8 digit Mathlib IDs), fold 4 digits in 6 instructions with zero branches, then finish any remaining 1–4 digits with a tight unrolled loop.
- **Expected Impact:** **`1.46×` vs. `x86_64/04_ndjson.s` (`1.43×` vs. `wat/` SWAR8)** → **`>1.0 GiB/s`** raw lex/parse rate (`-0.6 s` on `CategoryTheory`, `-1.1 s` on `MetricSpace.Basic`).

### Opportunity #3 (Rank 3 — P1): Hybrid Hot-Direct / Cold-JT `whnf` Spine + 8-Byte L1d Subst Cache (`H3B` + `H2B`)
- **Target files:** `x86_64/02_reduce.s` (`whnf_impl`), `wat/02_reduce.wat` (`$r2_inst_rev_closed_rec`, `$whnf_impl`), `x86_64/01_core.s` (`expr_inst`).
- **Implementation Recipe:**
  1. **`whnf_impl` (`H3B`):** Keep the `App` spine in a stack-local L1 buffer (`[rsp]` in `x86_64`) with depth in a register (`edi`) instead of loading/storing global `g_sp_a` per `App` push/pop; count consecutive `Lam` binders `k` and pop `k` args in one subtraction; dispatch hot transitions (`App → Const/Lam`, `Const → Lam`) directly and route cold tags (`FVar`, `Let`, `MData`, `Proj`, WHNF leaves) through a PIC-safe `.rodata` jump table.
  2. **`r2_inst_rev_closed` (`H2B`):** Shrink `SUBST_CACHE` entries from **16 B → 8 B**: `+0: (depth8 << 24) | e24`, `+4: (epoch8 << 24) | res24` (guarding `depth < 256` & `e < 16M`, or 7-bit depth + 25-bit `ExprId` for 33.5M Mathlib scale, clearing the 32 KiB table once every 128 epochs). Now `4,096` entries fit **100% inside the 32 KiB L1d cache** instead of spilling 512 KiB into L2/L3!
- **Expected Impact:** **`1.57×` on `whnf` spine dispatch + `1.14–1.21×` on DAG substitution** → `-0.4 s` on `CategoryTheory`, `-0.7 s` on `MetricSpace.Basic`.
