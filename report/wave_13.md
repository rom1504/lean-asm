# Wave 13 — Report

> **Design docs**: [design/wave_13.md](../design/wave_13.md) | [design/jit_opportunities.md](../design/jit_opportunities.md)

## Executive Summary

Wave 13 shipped all 5 parallel tracks with zero regressions:
1. **Unblocked 1.005 GiB `Mathlib.Topology.MetricSpace.Basic.ndjson` (241,401 decls, 18.3M unique Exprs)**:
   - Expanded the contiguous Expr Arena to 640 MiB (20.97M Exprs), relocated Expr HT (`0x44000000`, 25-bit ExprId + 7-bit hash tag) & `ndj_expr_map` (`0x54000000`, 33.5M slots), fixed a real universe-level `Succ^k(max(x, y))` distribution bug in `$level_is_geq_core`, and accelerated Phase 1 ingestion by 29–46%.
   - **Result**: **100% PASS in `16.45 s` (`-j 4`) / `14.40 s` (`-j 8`)** — **9.9× faster than `nanoda` (`141.97 s`)** and **2.51× faster than `nano-lean 1t` (`36.13 s`)**.
2. **Closed in on `nano-lean 4t` across `Init`, `Std`, and `Mathlib` (`wat/02,03,09`, `native/wasi_shim.c`)**:
   - Added bidirectional `$chk_check_type` + fused `$chk_verify_decl_pair`, zero-allocation `$r2_inst_eq_closed`, 512 KiB Subst Cache, isolated 4 MiB monotonic `$par_expr_decls_lt` cache, deferred Phase 2 `$chk_expr_lparams_ok`, and zero-copy 512 KiB chunked `par_pass1_direct` reader.
   - **Result**: Full `Init` **`4.75 s` (`-j 4`) / `4.02 s` (`-j 8`)** (**1.49× faster than `nano-lean 4t` `5.99 s`**); `Std.Data.HashMap` **`4.22 s` (`-j 8`)** (within 5% of `nano-lean 4t` `4.02 s`); `Mathlib.Algebra.Group.Defs` **`6.59 s` (`-j 4`)**; `Mathlib.CategoryTheory` **`8.35 s` (`-j 8`)**.
3. **Next-Gen Live `PROT_EXEC` `x86_64` JIT (`x86_64/05_jit.s`)**:
   - Added cross-declaration parameterized compiled-code cache (256-slot direct-mapped, epoch-safe), higher-order accumulator `Nat.rec`, bitwise/constant-divisor `Nat` ops, O(1)-stack tail-beta folding, and `List.rec`/`foldl` codegen (**45/45** JIT unit tests PASS).
   - **Result**: `ComputeBenchHard` dropped to **`46.44 ms` wall** (**4.07× faster than `nano-lean 1t` `188.90 ms`**, **13.7× faster than `nanoda` `637.47 ms`**).
4. **Zero-Libc `-j N` `fork()` Parallelism & Mathlib Scale-Up in `x86_64/` (`56.9 KiB` static ELF64)**:
   - Added raw-syscall Linux `fork()` + `lock xadd` work-stealing (`28/28` arena at `-j 1` and `-j 4`, 4/4 adversarial soundness tests PASS).
   - **Result**: `Init.ndjson` **`12.15 s` (`-j 4`) / `11.07 s` (`-j 8`)** (beats `nano-lean 1t` `17.66 s`, **6.0× faster than `nanoda`**); `Std.Data.HashMap` **`11.39 s` (`-j 8`)**; **489 MiB `Mathlib.Algebra.Group.Defs` 100% PASS in `17.03 s` (`-j 8`)** (**4.3× faster than `nanoda`**).
5. **Gold-Standard `x86_64` AOT/JIT Opportunity Lab (`x86_64/gold_lab.s`, `bench_gold_lab.py`, `design/jit_opportunities.md`)**:
   - Hand-wrote and verified 8/8 real-pattern Gold `x86_64` kernels (52–136 B each), uncovering **`3,526×–37,370×` speedup ceilings** and ranking the Top 3 Wave 14 JIT codegen targets (CPS/HO `Nat.rec` defunctionalization, bitwise + branchless `Decidable`/`Char` + Barrett mod, and deforested `List` + 256-bit 4-limb `Nat`).

---

## Compact Wave 13 Scorecard

### Soundness & Size
- **`lean-kernel-arena`**: **28 / 28 (100%)** on Wasm AOT, `wasm2c` (`-j 1`/`-j 4`), and `x86_64` (`-j 1`/`-j 4`) — vs. `nanoda` 26/28, `nano-lean` 28/28.
- **Binaries**: `lean-asm-x86` **56.9 KiB** (60× smaller than `nl-fast`), `.wasm` **120.3 KiB** (28× smaller), `lean-asm-wasm2c` **241.4 KiB** (14× smaller) vs. `nanoda` 1.30 MiB / `nl-fast` 3.33 MiB.

### Speed Highlights
| Corpus | `lean-asm-wasm2c` | `lean-asm-x86` (56.9 KiB) | `nanoda` 1t | `nano-lean` 1t / 4t |
| :--- | :--- | :--- | ---: | :--- |
| **`ComputeBenchHard`** (151 KiB) | 91.2 ms (1t) | **46.4 ms** (live JIT, **4.07×** vs `nl 1t`) | 637.5 ms | 188.9 ms / 110.5 ms |
| **`Init.Prelude` / `Init.Core`** | **63.6 ms / 91.0 ms** (1t) | 99.3 ms / 144.0 ms (1t) | 212 ms / 328 ms | 79.8 ms / 125.2 ms (1t) |
| **Full `Init`** (332 MiB, 60k) | **4.75 s** (`-j 4`) / **4.02 s** (`-j 8`) | **12.15 s** (`-j 4`) / **11.07 s** (`-j 8`) | 66.08 s | 17.66 s / 5.99 s |
| **`Std.Data.HashMap`** (360 MiB, 66k) | **5.34 s** (`-j 4`) / **4.22 s** (`-j 8`) | **14.82 s** (`-j 4`) / **11.39 s** (`-j 8`) | 55.12 s | 8.50 s / 4.02 s |
| **`Mathlib.Algebra.Group.Defs`** (489 MiB, 119k) | **6.59 s** (`-j 4`) | **17.03 s** (`-j 8`) | 73.34 s | 10.26 s / 4.46 s |
| **`Mathlib.CategoryTheory`** (640 MiB, 166k) | **9.35 s** (`-j 4`) / **8.35 s** (`-j 8`) | — | 85.27 s | 13.71 s / 6.06 s |
| **`Mathlib.Topology.MetricSpace`** (**1.0 GiB**, 241k) | **16.45 s** (`-j 4`) / **14.40 s** (`-j 8`) | — | 141.97 s | 36.13 s / 10.16 s |
