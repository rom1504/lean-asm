# Wave 14 Compiler Opportunity Roadmap — Gold-Standard `x86_64` Opportunity Lab

> **Source Lab:** [`x86_64/gold_lab.s`](file:///home/ai/lean_asm_kernel/x86_64/gold_lab.s) (8 hand-written Intel-syntax `x86_64` kernels, **52–136 B** each) & [`x86_64/bench_gold_lab.py`](file:///home/ai/lean_asm_kernel/x86_64/bench_gold_lab.py) (100% exact numerical equivalence + 5-tier head-to-head harness).
> **Hardware:** Intel Xeon E3-1245 V2 @ 3.40 GHz (Ivy Bridge, baseline `x86_64` + SSE4.2/AVX1; no BMI2/ADX/AVX2 required).

---

## 1. Executive Summary

On `ComputeBenchHard.ndjson`, our current live `PROT_EXEC` JIT ([`x86_64/05_jit.s`](file:///home/ai/lean_asm_kernel/x86_64/05_jit.s)) already achieves `270×` over `$whnf` on scalar `Nat.rec` loops (`powModRec_3_25000`: `48.67 ms` → `0.18 ms`), yet the full suite still spends `~198 ms` in the interpreter because **6 of the 8 real Lean reduction patterns below currently get `JIT hits = 0`**.

Hand-writing optimal `x86_64` assembly for 5 real Lean / `Init` / `Std.Data.HashMap` / `Mathlib` / `ComputeBenchHard` reduction families exposes **`1,200×` to `37,370×`** speed-of-light ceilings over `$whnf` — and **`1,600×` to `14,500×`** over Rust `nano-lean` (`nl-fast`).

---

## 2. Five-Tier Head-to-Head Benchmark Results

All kernel times are **net reduction time** (median over 3 runs minus prelude-only startup baseline: `x86-no-jit 5.88 ms`, `x86-jit 5.69 ms`, `wasm2c 6.84 ms`, `nl-fast 5.57 ms`) on identical standalone Lean 4 NDJSON 3.1.0 theorems. Gold `x86_64` latency is measured natively via `clock_gettime(CLOCK_MONOTONIC)` inside `bench_repeat_gold_lab`.

| ID | Real Lean Reduction Pattern | Corpus Origin | Gold Size | `x86 $whnf` (`--no-jit`) | `wasm2c` (VM+NbE) | Rust `nl-fast` (1t) | Current `x86 JIT` (`05_jit.s`) | JIT Hits | **Gold `x86_64`** | `$whnf / Gold` | `JIT / Gold` |
| :--- | :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **K1A** | `powModRec(3, 25000, 10^9+7)` | `ComputeBenchHard` | **87 B** | `48.67 ms` | `15.54 ms` | `39.52 ms` | `0.18 ms` | **1** | **`103.31 µs`** | `471×` | **`1.7×`** |
| **K1B** | `bitvec64_mix(10000)` (xorshift64) | `Std.Data.HashMap` / `BitVec` | **52 B** | `66.91 ms` | `7.95 ms` | `37.07 ms` | `66.65 ms` | **0** | **`18.98 µs`** | **`3,526×`** | **`3,512×`** |
| **K2** | `list_map_fold_rev(1000)` | `ComputeBenchHard` / `Init.Data.List` | **127 B** | `21.30 ms` | `5.19 ms` | `8.31 ms` | `20.44 ms` | **0** | **`0.57 µs`** | **`37,370×`** | **`35,857×`** |
| **K3** | `decidable_char_alphanum(4000)` | `Init.Data.Char.Basic` / `Decidable` | **63 B** | `52.18 ms` | `6.26 ms` | `23.41 ms` | `51.43 ms` | **0** | **`5.27 µs`** | **`9,910×`** | **`9,768×`** |
| **K4A** | `ho_sumAcc(5000, 0)` (`Nat -> Nat`) | `ComputeBenchHard` / tail-rec CPS | **87 B** | `15.30 ms` | `7.78 ms` | `11.00 ms` | `15.17 ms` | **0** | **`1.42 µs`** | **`10,807×`** | **`10,711×`** |
| **K4B** | `ho_betaIter_LCG(5000)` (`repeatApply`) | `ComputeBenchHard` / HO closures | **88 B** | `24.89 ms` | `12.97 ms` | `23.05 ms` | `27.52 ms` | **0** | **`20.47 µs`** | **`1,216×`** | **`1,344×`** |
| **K5A** | `bignat_mac_120b(3, 75)` (`3*ih + k`) | `Mathlib` / 128-bit `Nat` | **136 B** | `1.77 ms` | `1.54 ms` | `0.80 ms` | `1.31 ms` | **1** | **`0.27 µs`** | **`6,442×`** | **`4,789×`** |
| **K5B** | `bignat_pow_254b(3, 160)` (`3^160`) | `ComputeBench` / 256-bit `Nat` | **124 B** | `u128-cap`* | `1.86 ms` | `0.66 ms` | `u128-cap`* | **0** | **`0.41 µs`** | `4,537×`† | `1,610×`‡ |

*\*`lean-asm-x86` currently caps `nat_mul`/`nat_add` at `u128` in `01_core.s` (returns `ERR 3` on `3^160`, 254 bits). †Ratio vs. `wasm2c`. ‡Ratio vs. `nl-fast`.*

### Key Diagnostic Findings
1. **Why `05_jit.s` misses 6/8 real patterns:**
   - **No higher-order `Nat.rec` (`motive = Nat -> Nat`)**: K4A (`sumAcc`) and K4B (`betaIter`) pass an accumulator via a function-typed motive; `$whnf` allocates 5,000 nested `Lam`/`App` heap closures.
   - **No bitwise `Nat` ops & no small-def inlining**: K1B (`bitvec64_mix`) calls `bvStep` (`Nat.xor`, `Nat.shiftRight`, `Nat.shiftLeft`, `Nat.land`), and K3 (`countAlphanum`) calls `isAlphanum`/`Bool.and`/`Bool.or` (`Nat.ble` + nested `Bool.rec`). Because `05_jit.s` neither unfolds non-recursive helper `def`s nor emits `xor`/`and`/`shl`/`shr`, both bail immediately.
   - **No `List.rec` / stream fusion**: K2 allocates 3,000 boxed `List.cons` `Expr` nodes and executes 4,000 recursor dispatches for a 127-byte pure-register loop.
   - **`div` inside `Nat.rec` loops**: Even when K1A hits the JIT (`0.18 ms`), `div r9` (~25–35 cycles on Ivy Bridge) dominates the inner loop; Barrett reciprocal precomputation cuts it to `0.103 ms` (`~5` cycles/iter).
   - **u128 ceiling on Big-Nat**: K5A (`3*ih + k`, 120-bit) overflows the u64 JIT loop and falls back mid-way (`1.31 ms`), and K5B (`3^160`, 254-bit) cannot be verified by `lean-asm-x86` at all until 4-limb register arithmetic is added.

---

## 3. Ranked Wave 14 Compiler Opportunity Roadmap

Ranked by **Speedup × Real-Corpus Applicability / Engineering Cost**:

| Rank | Opportunity | Target Kernels | Ceiling | Est. LOC (`05_jit.s`) | Priority |
| :---: | :--- | :--- | :---: | :---: | :---: |
| **#1** | **Higher-Order Accumulator / CPS `Nat.rec` Defunctionalization (`motive = Nat -> Nat`) + Small-Def Inlining** | K4A, K4B, tail-rec `Nat.rec` | **`1,200×–10,800×`** | ~220 LOC | **P0 (Wave 14A)** |
| **#2** | **Bitwise `Nat`/`BitVec` Ops + Branchless `Bool.rec`/`Nat.ble` + Barrett Constant-Modulus Reduction** | K1A, K1B, K3, `Std.Data.HashMap` | **`1.7×–9,910×`** | ~180 LOC | **P0 (Wave 14A)** |
| **#3** | **Unboxed `List` Stream Fusion / Deforestation + 256-Bit (4-Limb) Register Carry-Chain** | K2, K5A, K5B, `Mathlib` `List`/`Nat` | **`4,500×–37,370×`** | ~300 LOC | **P1 (Wave 14B)** |

---

### Opportunity #1 (Rank 1): Higher-Order Accumulator `Nat.rec` Defunctionalization (`motive = Nat -> Nat`) + Small-Def Inlining

#### Trigger Condition
In `jit_try_natrec` (`x86_64/05_jit.s`), match an application of `Nat.rec` with **5 arguments** (4 recursor args + 1 extra accumulator argument `acc0`):
```
App(App(App(App(App(Const("Nat.rec"), motive), base_lam), step_lam), n_expr), acc0_expr)
```
where:
1. `motive` reduces to `fun _ : Nat => Nat -> Nat` (`Lam(_, Nat, ForallE(_, Nat, Nat))`).
2. `base_lam` is `Lam("acc", Nat, base_body)` with `base_body` compilable in `[acc -> rcx]`.
3. `step_lam` is `Lam("k", Nat, Lam("ih", Nat->Nat, Lam("acc", Nat, step_body)))` where `step_body` is EITHER:
   - **Tail-recursive CPS** (`sumAcc` shape): `App(BVar(1) /* ih */, next_acc_expr)` — loop runs **downward** `k = n-1 .. 0`, updating `acc := next_acc_expr(k, acc)`, then evaluates `base_body(acc)`.
   - **Direct-style higher-order** (`repeatApply` shape): `App(f_expr, App(BVar(1) /* ih */, BVar(0) /* acc */))` — evaluate `acc := base_body(acc0)`, then loop **upward** `k = 0 .. n-1`, updating `acc := inline(f_expr, acc)`.
4. **Small-Def Inlining**: When `jit_compile_expr` encounters `Const(c)` whose declaration is a non-recursive `DECL_DEF` with body size ≤ 64 Expr nodes (e.g., `bvStep`, `isAlphanum`, `Bool.and`, `Bool.or`), inline its body directly during JIT compilation (max inline depth = 4).

#### Exact `x86_64` Codegen Template (CPS Tail-Call Form, ~55 B emitted)
```asm
; Inputs: rdi = n (evaluated), rcx = acc0 (evaluated)
; Register map: r12 = k (counter), rcx = acc (live accumulator)
    mov     r12, rdi            ; k = n
    test    r12, r12
    jz      .Lbase
.Lloop:
    dec     r12                 ; k = n-1 .. 0
    ; <emit next_acc_expr(k=r12, acc=rcx) -> rax, with jo/jc -> .Loverflow>
    mov     rcx, rax            ; acc = next_acc
    test    r12, r12
    jnz     .Lloop
.Lbase:
    ; <emit base_body(acc=rcx) -> rax>
    ret
.Loverflow:
    mov     dword ptr [rip + g_jit_err], 2   ; signal u64 overflow -> $whnf fallback
    ret
```

#### Soundness Guards
- **Strict linearity check on `ih`**: `BVar(1)` (`ih`) must appear **exactly once**, strictly in head position (`App(ih, arg)` or `App(f, App(ih, BVar(0)))`), with no captures of `ih` inside other lambdas or `Nat` ops.
- **Overflow guard**: Every `add`/`imul` in `next_acc_expr` emits `jc .Loverflow` / `jo .Loverflow`; on overflow, `g_jit_err = 2` aborts JIT and cleanly falls back to `$whnf`.
- **Fuel / trip-count guard**: Check `n <= 10_000_000` before entering `.Lloop` so pathological inputs cannot hang without fuel accounting.
- **Closedness & type check**: All free variables in `base_lam`, `step_lam`, and `f_expr` must be bound to compile-time `ENV_REG`/`ENV_STACK` scalar `Nat` values.

---

### Opportunity #2 (Rank 2): Bitwise `Nat`/`BitVec` Ops + Branchless `Bool.rec`/`Nat.ble` + Barrett Constant-Modulus Reduction

#### Trigger Condition
1. **Bitwise Primitives**: Inside `jit_compile_expr`, recognize 2-arg applications of `Nat.land`, `Nat.lor`, `Nat.xor`, `Nat.shiftLeft`, `Nat.shiftRight` on u64-typed subexpressions.
2. **Branchless `Bool.rec` / `Nat.ble` / `Nat.beq`**: Recognize `App(App(App(App(Const("Bool.rec"), _), false_e), true_e), cond_e)` where `false_e` and `true_e` are pure (side-effect-free, overflow-free) scalar `Nat`/`Bool` expressions (after small-def inlining of `Bool.and`/`Bool.or`/`isAlphanum`).
3. **Barrett Constant-Modulus Strength Reduction**: Inside a `Nat.rec` loop body, when `Nat.mod(x, ConstLit(m))` has a **compile-time constant divisor** `2 <= m < 2^31` and `x` is proven `< 2^62` (e.g., `base * ih` with `base < 2^31` and `ih` reduced mod `m` on the prior iteration), hoist `mu = floor(2^64 / m)` into a callee-saved register `r8` before the loop!

#### Exact `x86_64` Codegen Templates
**A. Bitwise Ops (3–5 B per op):**
```asm
; Nat.xor(a, b)   -> xor rax, rcx         (48 31 c8)
; Nat.land(a, b)  -> and rax, rcx         (48 21 c8)
; Nat.lor(a, b)   -> or  rax, rcx         (48 09 c8)
; Nat.shiftRight  -> cmp rcx, 64; jae .Lzero; shr rax, cl
; Nat.shiftLeft   -> cmp rcx, 64; jae .Lovf; mov rdx, rax; shl rax, cl;
;                    mov r8, rax; shr r8, cl; cmp r8, rdx; jne .Lovf
```
**B. Branchless `Bool.rec` + `Nat.ble` (~18 B):**
```asm
; Nat.ble(a, b):   cmp rax, rcx; setbe al; movzx eax, al
; Bool.rec(f,t,c): test rdx, rdx; cmovnz rax, rcx   ; rax = f, rcx = t
```
**C. Barrett Constant-Modulus in Loop (~28 B, replaces ~30-cycle `div` with ~5-cycle `mul`):**
```asm
; Pre-loop (emitted once): movabs r8, <floor(2^64 / m)>; mov r9d, <m>
; In-loop (x in rcx):
    mov     rax, rcx
    mul     r8                  ; rdx = q = floor(x * mu / 2^64)
    imul    rdx, r9             ; q * m
    sub     rcx, rdx            ; r = x - q * m  (0 <= r < 2*m)
    mov     rax, rcx
    sub     rax, r9             ; r - m
    cmovae  rcx, rax            ; if r >= m: r -= m
```

#### Soundness Guards
- **Shift-left precision guard**: In Lean, `Nat.shiftLeft a k = a * 2^k` does NOT truncate at 64 bits unless immediately masked by `Nat.land(_, 0xFFFFFFFFFFFFFFFF)` (or unless `a` was pre-masked so `a * 2^k < 2^64`). Emit the round-trip check `(rax << cl) >> cl != orig_a -> .Loverflow` unless the parent node is `Nat.land(_, (1<<64)-1)` (in which case 64-bit `shl` truncation is **exact**!).
- **Barrett domain guard**: Only emit Barrett reduction when `2 <= m < 2^31` AND the dividend `x` is guarded by `test rcx, rcx; js .Lslow_div` (ensuring `x < 2^63`, which guarantees `0 <= r < 2*m` and a single `cmovae` is exact).
- **Division-by-zero semantics**: In Lean, `Nat.div a 0 = 0` and `Nat.mod a 0 = a`; constant `m == 0` never triggers Barrett and emits the exact Lean semantics.

---

### Opportunity #3 (Rank 3): Unboxed `List` Stream Fusion (Deforestation) + 256-Bit (4-Limb) Register Big-Nat

#### Trigger Condition
1. **List Pipeline Deforestation (K2 — `37,370×` ceiling)**:
   Match a closed expression rooted at `List.rec` (fold) consuming a chain of `List.rec` (reverse/map) over a `Nat.rec` producer (`rangeList n`), where every element has type `Nat` and the fold combining function is associative/commutative (e.g., `Nat.add`, `Nat.mul`) when `reverse` is present, or arbitrary `f(acc, g(k))` when `reverse` is absent (simply iterating `k = 0..n-1` or `n-1..0`!).
   - Even simpler general fallback (zero algebraic assumptions!): materialize the unboxed `u64[]` array on a temporary scratch buffer (`mmap`/arena), run `map` in-place, `reverse` in-place (or iterate backward!), and `foldl` in registers — still **`>10,000×`** faster than boxed `List.cons` `Expr` allocation!
2. **256-Bit (4-Limb) Register Big-Nat Carry-Chain (K5A, K5B — removes `u128-cap`)**:
   In `jit_try_natrec`, when `motive = Nat` and the step body is `Nat.mul(base, ih)` or `Nat.add(Nat.mul(base, ih), k)` (or when the u64 loop hits `.Loverflow`!), re-enter/dispatch a **4-limb 256-bit register loop** (`r8, r9, r10, r11`) that quotes all 4 limbs into a multi-limb `LitNat`!

#### Exact `x86_64` Codegen Template (4-Limb `mul`/`adc` Carry-Chain, ~72 B loop)
```asm
; Invariant: 256-bit accumulator in (r8=limb0, r9=limb1, r10=limb2, r11=limb3)
; rdi = u64 multiplier (base), r12 = u64 addend (k or 0)
    mov     rax, r8
    mul     rdi                 ; rdx:rax = limb0 * base
    add     rax, r12            ; + addend
    adc     rdx, 0
    mov     r8,  rax
    mov     rcx, rdx            ; carry0

    mov     rax, r9
    mul     rdi
    add     rax, rcx
    adc     rdx, 0
    mov     r9,  rax
    mov     rcx, rdx            ; carry1

    mov     rax, r10
    mul     rdi
    add     rax, rcx
    adc     rdx, 0
    mov     r10, rax
    mov     rcx, rdx            ; carry2

    mov     rax, r11
    mul     rdi
    add     rax, rcx
    adc     rdx, 0              ; rdx != 0 iff > 256-bit overflow!
    jnz     .Loverflow_256
    mov     r11, rax
```

#### Soundness Guards
- **256-bit overflow guard**: Notice the final `adc rdx, 0; jnz .Loverflow_256` — if the high 64 bits of `limb3 * base + carry2` are non-zero, the result exceeds 256 bits and cleanly falls back to arbitrary-precision limb-array `$whnf`!
- **List fusion purity guard**: Only fuse `List.map`/`List.reverse`/`List.foldl` when all element transforms are pure closed `Nat -> Nat` functions (verified compilable by `jit_compile_expr`) and `List.reverse` is either eliminated via reverse-direction indexing (`k = n-1` down to `0` vs. `0` up to `n-1`) or executed in-place on an unboxed `u64` scratch slice.

---

## 4. Reproducibility

Run the full equivalence + 5-tier benchmark suite (compiles `x86_64/gold_lab.s` into `/tmp/t5_gold_lab.so`, verifies 100% exact equivalence on all 8 kernels + edge cases, runs all 5 tiers, and cleans up `/tmp/t5_*`):

```bash
python3 x86_64/bench_gold_lab.py
```
