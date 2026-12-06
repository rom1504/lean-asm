.intel_syntax noprefix

# =============================================================================
# gold_lab.s — Wave 13 Gold-Standard Hand-Written x86_64 AOT/JIT Opportunity Lab
#
# Implements 5 real Lean / Mathlib / Std.Data.HashMap / ComputeBenchHard
# reduction families in optimal hand-written Intel-syntax x86_64 assembly
# (compatible with baseline x86_64 / Ivy Bridge+, zero libc, pure registers):
#
#   Kernel 1A: gold_pow_mod_barrett    — powModRec 3 25000 1000000007 (Barrett mod)
#   Kernel 1B: gold_bitvec64_mix       — 64-bit BitVec xorshift/hash mixing loop
#   Kernel 2:  gold_list_map_fold_rev  — deforested list_map_fold_reverse_1000
#   Kernel 3:  gold_decidable_char_class — branchless Char.isAlphanum Decidable loop
#   Kernel 4A: gold_ho_sum_acc         — defunctionalized higher-order sumAcc 5000
#   Kernel 4B: gold_ho_beta_iter       — defunctionalized repeatApply LCG betaIter 5000
#   Kernel 5A: gold_bignat_pow256_rec  — 256-bit (4-limb) register mul/adc Nat.rec pow
#   Kernel 5B: gold_bignat_mac256_rec  — 256-bit (4-limb) register mul+add/adc Nat.rec
#
# Plus native Linux clock_gettime(CLOCK_MONOTONIC) timing harness:
#   bench_repeat_gold_lab(fn, a1, a2, a3, iters, out_ns_ptr) -> last rax
# =============================================================================

.section .text

# =============================================================================
# KERNEL 1A: gold_pow_mod_barrett(rdi = base, rsi = exp, rdx = mod) -> rax
#
# Matches ComputeBenchHard.powModRec:
#   Nat.rec (fun _ => Nat) 1 (fun _ ih => (base * ih) % mod) exp
# Uses precomputed 64-bit Barrett reciprocal mu = floor(2^64 / mod) outside
# the loop, replacing the ~30-cycle `div` instruction inside the hot loop
# with a 3-cycle `mul` + `imul` + `sub` + branchless `cmovae` (~5 cycles/iter).
# Valid for 2 <= mod < 2^31 and base * mod < 2^62.
# =============================================================================
.globl gold_pow_mod_barrett
.type  gold_pow_mod_barrett, @function
.align 16
gold_pow_mod_barrett:
    cmp     rdx, 1
    jbe     .Lpm_zero               # mod <= 1 -> 0
    mov     rcx, 1                  # acc = 1
    test    rsi, rsi
    jz      .Lpm_done               # exp == 0 -> 1

    mov     r9, rdx                 # r9  = mod
    mov     r10, rdi                # r10 = base
    mov     r11, rsi                # r11 = exp

    # Precompute Barrett reciprocal: mu = floor(2^64 / mod)
    mov     edx, 1
    xor     eax, eax
    div     r9                      # rax = mu, rdx = 2^64 % mod
    mov     r8, rax                 # r8  = mu

.align 16
.Lpm_loop:
    imul    rcx, r10                # x = acc * base
    mov     rax, rcx
    mul     r8                      # rdx = q = floor(x * mu / 2^64)
    imul    rdx, r9                 # q * mod
    sub     rcx, rdx                # r = x - q * mod  (0 <= r < 2*mod)
    mov     rax, rcx
    sub     rax, r9                 # r - mod
    cmovae  rcx, rax                # branchless: if r >= mod -> r -= mod
    dec     r11
    jnz     .Lpm_loop

.Lpm_done:
    mov     rax, rcx
    ret
.Lpm_zero:
    xor     eax, eax
    ret
.size gold_pow_mod_barrett, . - gold_pow_mod_barrett

# =============================================================================
# KERNEL 1B: gold_bitvec64_mix(rdi = n, rsi = seed) -> rax
#
# Matches 64-bit BitVec / UInt64 bitwise xorshift64 loop (Std.Data.HashMap /
# ComputeBench.bitvec64_ops style):
#   Nat.rec seed (fun _ x =>
#     let a := Nat.xor x (Nat.shiftRight x 13)
#     let b := Nat.xor a (Nat.shiftLeft (Nat.land a 0x01FFFFFFFFFFFFFF) 7)
#     Nat.xor b (Nat.shiftRight b 17)) n
# Pure 64-bit register ops — 64-bit truncation is free in x86_64!
# =============================================================================
.globl gold_bitvec64_mix
.type  gold_bitvec64_mix, @function
.align 16
gold_bitvec64_mix:
    mov     rax, rsi                # x = seed
    test    rdi, rdi
    jz      .Lbv_done
.align 16
.Lbv_loop:
    mov     rcx, rax
    shr     rcx, 13
    xor     rax, rcx                # a = x ^ (x >> 13)
    mov     rcx, rax
    shl     rcx, 7
    xor     rax, rcx                # b = a ^ ((a << 7) & 0xFFFFFFFFFFFFFFFF)
    mov     rcx, rax
    shr     rcx, 17
    xor     rax, rcx                # c = b ^ (b >> 17)
    dec     rdi
    jnz     .Lbv_loop
.Lbv_done:
    ret
.size gold_bitvec64_mix, . - gold_bitvec64_mix

# =============================================================================
# KERNEL 2: gold_list_map_fold_rev(rdi = n) -> rax
#
# Matches ComputeBenchHard.list_map_fold_reverse_1000:
#   let xs := rangeList n
#   let ys := (xs.map (fun x => x * x + 1)).reverse
#   sumList ys
# Complete stream fusion / deforestation: eliminates all 3*n boxed List.cons
# Expr allocations and 4*n recursor dispatches into a 4x-unrolled register loop.
# =============================================================================
.globl gold_list_map_fold_rev
.type  gold_list_map_fold_rev, @function
.align 16
gold_list_map_fold_rev:
    xor     eax, eax                # acc0 = 0
    xor     r8d, r8d                # acc1 = 0
    xor     r9d, r9d                # acc2 = 0
    xor     r10d, r10d              # acc3 = 0
    xor     ecx, ecx                # k = 0

    mov     rsi, rdi
    and     rsi, -4                 # limit4 = n & ~3
    cmp     rcx, rsi
    jae     .Llmf_tail_check

.align 16
.Llmf_loop4:
    mov     r11, rcx
    imul    r11, r11
    lea     rax, [rax + r11 + 1]    # acc0 += k^2 + 1

    lea     rdx, [rcx + 1]
    imul    rdx, rdx
    lea     r8, [r8 + rdx + 1]      # acc1 += (k+1)^2 + 1

    lea     r11, [rcx + 2]
    imul    r11, r11
    lea     r9, [r9 + r11 + 1]      # acc2 += (k+2)^2 + 1

    lea     rdx, [rcx + 3]
    imul    rdx, rdx
    lea     r10, [r10 + rdx + 1]    # acc3 += (k+3)^2 + 1

    add     rcx, 4
    cmp     rcx, rsi
    jb      .Llmf_loop4

    add     rax, r8
    add     r9, r10
    add     rax, r9

.Llmf_tail_check:
    cmp     rcx, rdi
    jae     .Llmf_done
.Llmf_tail:
    mov     r11, rcx
    imul    r11, r11
    lea     rax, [rax + r11 + 1]
    inc     rcx
    cmp     rcx, rdi
    jb      .Llmf_tail
.Llmf_done:
    ret
.size gold_list_map_fold_rev, . - gold_list_map_fold_rev

# =============================================================================
# KERNEL 3: gold_decidable_char_class(rdi = n) -> rax
#
# Matches Init.Data.Char.Basic Char.isAlphanum + Decidable/Bool.rec count loop:
#   For k = 0..n-1, c = (k * 37 + 48) % 128:
#     if ('0' <= c && c <= '9') || ('A' <= c && c <= 'Z') || ('a' <= c && c <= 'z')
#     then count + 1 else count
# 100% branchless x86_64: folds 'A'..'Z' and 'a'..'z' via (c | 0x20),
# eliminating 6 Nat.ble + 5 Bool.rec / Decidable wrapper reductions per step.
# =============================================================================
.globl gold_decidable_char_class
.type  gold_decidable_char_class, @function
.align 16
gold_decidable_char_class:
    xor     eax, eax                # count = 0
    test    rdi, rdi
    jz      .Ldcc_done
    mov     ecx, 48                 # c_0 = (0 * 37 + 48) % 128 = 48

.align 16
.Ldcc_loop:
    lea     edx, [rcx - 48]         # c - '0'
    cmp     edx, 10
    setb    r8b                     # is_digit: unsigned (c - 48) < 10

    mov     edx, ecx
    or      edx, 0x20               # fold 'A'..'Z' (65..90) -> 'a'..'z' (97..122)
    sub     edx, 97                 # (c | 0x20) - 'a'
    cmp     edx, 26
    setb    r9b                     # is_alpha: unsigned ((c | 0x20) - 97) < 26

    or      r8b, r9b
    movzx   edx, r8b
    add     rax, rdx

    add     ecx, 37
    and     ecx, 127                # c_{k+1} = (c_k + 37) % 128
    dec     rdi
    jnz     .Ldcc_loop

.Ldcc_done:
    ret
.size gold_decidable_char_class, . - gold_decidable_char_class

# =============================================================================
# KERNEL 4A: gold_ho_sum_acc(rdi = n, rsi = acc0) -> rax
#
# Matches ComputeBenchHard.sumAcc_5000:
#   Nat.rec (fun _ => Nat -> Nat) (fun acc => acc)
#     (fun k ih acc => ih (acc + (k + 1))) n acc0
# Defunctionalized register-passed tail-call loop (4x unrolled):
# zero Lam/App closure allocation, zero stack frame!
# =============================================================================
.globl gold_ho_sum_acc
.type  gold_ho_sum_acc, @function
.align 16
gold_ho_sum_acc:
    mov     rax, rsi                # acc0
    xor     r8d, r8d                # acc1
    xor     r9d, r9d                # acc2
    xor     r10d, r10d              # acc3
    xor     ecx, ecx                # k = 0

    mov     rdx, rdi
    and     rdx, -4                 # limit4 = n & ~3
    cmp     rcx, rdx
    jae     .Lhsa_tail_check

.align 16
.Lhsa_loop4:
    lea     rax, [rax + rcx + 1]
    lea     r8,  [r8  + rcx + 2]
    lea     r9,  [r9  + rcx + 3]
    lea     r10, [r10 + rcx + 4]
    add     rcx, 4
    cmp     rcx, rdx
    jb      .Lhsa_loop4

    add     rax, r8
    add     r9, r10
    add     rax, r9

.Lhsa_tail_check:
    cmp     rcx, rdi
    jae     .Lhsa_done
.Lhsa_tail:
    inc     rcx
    add     rax, rcx
    cmp     rcx, rdi
    jb      .Lhsa_tail
.Lhsa_done:
    ret
.size gold_ho_sum_acc, . - gold_ho_sum_acc

# =============================================================================
# KERNEL 4B: gold_ho_beta_iter(rdi = n, rsi = x0, rdx = mod) -> rax
#
# Matches ComputeBenchHard.betaIter_5000:
#   repeatApply (fun x => (x * 3 + 1) % mod) n x0
# Defunctionalized higher-order Nat.rec (motive = Nat -> Nat) with inlined
# LCG step (`lea rcx, [rcx + rcx*2 + 1]`) and Barrett reduction.
# =============================================================================
.globl gold_ho_beta_iter
.type  gold_ho_beta_iter, @function
.align 16
gold_ho_beta_iter:
    mov     rcx, rsi                # x = x0
    test    rdi, rdi
    jz      .Lhbi_done
    cmp     rdx, 1
    jbe     .Lhbi_zero

    mov     r9, rdx                 # r9  = mod
    mov     r11, rdi                # r11 = n

    # Precompute Barrett reciprocal: mu = floor(2^64 / mod)
    mov     edx, 1
    xor     eax, eax
    div     r9
    mov     r8, rax                 # r8  = mu

.align 16
.Lhbi_loop:
    lea     rcx, [rcx + rcx*2 + 1]  # x = 3 * x + 1  (1-cycle LEA!)
    mov     rax, rcx
    mul     r8                      # rdx = q = floor(x * mu / 2^64)
    imul    rdx, r9                 # q * mod
    sub     rcx, rdx                # r = x - q * mod
    mov     rax, rcx
    sub     rax, r9
    cmovae  rcx, rax                # branchless mod reduction
    dec     r11
    jnz     .Lhbi_loop

.Lhbi_done:
    mov     rax, rcx
    ret
.Lhbi_zero:
    xor     eax, eax
    ret
.size gold_ho_beta_iter, . - gold_ho_beta_iter

# =============================================================================
# KERNEL 5A: gold_bignat_pow256_rec(rdi = base, rsi = exp, rdx = out_limbs) -> rax
#
# Matches multi-limb Nat.rec power (e.g., 3^100 [159b], 3^160 [254b]):
#   Nat.rec (fun _ => Nat) 1 (fun _ ih => Nat.mul base ih) exp
# Holds all 4 x 64-bit limbs (256 bits) in registers (r8, r9, r10, r11),
# performing 4-limb x 1-limb multiplication via `mul` + `add`/`adc` carry-chain
# with ZERO heap allocation and ZERO memory traffic inside the loop.
# Writes 4 little-endian u64 limbs to [out_limbs] if non-NULL; returns limb0.
# =============================================================================
.globl gold_bignat_pow256_rec
.type  gold_bignat_pow256_rec, @function
.align 16
gold_bignat_pow256_rec:
    push    rbx
    mov     rbx, rdx                # save out_limbs ptr
    mov     r8d, 1                  # limb0 = 1
    xor     r9d, r9d                # limb1 = 0
    xor     r10d, r10d              # limb2 = 0
    xor     r11d, r11d              # limb3 = 0

    test    rsi, rsi
    jz      .Lbp256_done

.align 16
.Lbp256_loop:
    # Limb 0: rdx:rax = limb0 * base
    mov     rax, r8
    mul     rdi
    mov     r8, rax
    mov     rcx, rdx                # carry0

    # Limb 1: rdx:rax = limb1 * base + carry0
    mov     rax, r9
    mul     rdi
    add     rax, rcx
    adc     rdx, 0
    mov     r9, rax
    mov     rcx, rdx                # carry1

    # Limb 2: rdx:rax = limb2 * base + carry1
    mov     rax, r10
    mul     rdi
    add     rax, rcx
    adc     rdx, 0
    mov     r10, rax
    mov     rcx, rdx                # carry2

    # Limb 3: rax = limb3 * base + carry2
    mov     rax, r11
    mul     rdi
    add     rax, rcx
    mov     r11, rax

    dec     rsi
    jnz     .Lbp256_loop

.Lbp256_done:
    test    rbx, rbx
    jz      .Lbp256_ret
    mov     [rbx],      r8
    mov     [rbx + 8],  r9
    mov     [rbx + 16], r10
    mov     [rbx + 24], r11
.Lbp256_ret:
    mov     rax, r8
    pop     rbx
    ret
.size gold_bignat_pow256_rec, . - gold_bignat_pow256_rec

# =============================================================================
# KERNEL 5B: gold_bignat_mac256_rec(rdi = base, rsi = exp, rdx = out_limbs) -> rax
#
# Multi-limb Nat.mul + Nat.add recurrence:
#   Nat.rec (fun _ => Nat) 1 (fun k ih => Nat.add (Nat.mul base ih) k) exp
# Exercises both 256-bit multiplication AND 256-bit carry-propagated addition
# in pure registers (r8..r11) via `mul` + `add`/`adc`.
# =============================================================================
.globl gold_bignat_mac256_rec
.type  gold_bignat_mac256_rec, @function
.align 16
gold_bignat_mac256_rec:
    push    rbx
    push    r12
    mov     rbx, rdx                # save out_limbs ptr
    mov     r8d, 1                  # limb0 = 1
    xor     r9d, r9d                # limb1 = 0
    xor     r10d, r10d              # limb2 = 0
    xor     r11d, r11d              # limb3 = 0
    xor     r12d, r12d              # k = 0

    cmp     r12, rsi
    jae     .Lbm256_done

.align 16
.Lbm256_loop:
    # Limb 0: rdx:rax = limb0 * base + k
    mov     rax, r8
    mul     rdi
    add     rax, r12
    adc     rdx, 0
    mov     r8, rax
    mov     rcx, rdx                # carry0

    # Limb 1: rdx:rax = limb1 * base + carry0
    mov     rax, r9
    mul     rdi
    add     rax, rcx
    adc     rdx, 0
    mov     r9, rax
    mov     rcx, rdx                # carry1

    # Limb 2: rdx:rax = limb2 * base + carry1
    mov     rax, r10
    mul     rdi
    add     rax, rcx
    adc     rdx, 0
    mov     r10, rax
    mov     rcx, rdx                # carry2

    # Limb 3: rax = limb3 * base + carry2
    mov     rax, r11
    mul     rdi
    add     rax, rcx
    mov     r11, rax

    inc     r12
    cmp     r12, rsi
    jb      .Lbm256_loop

.Lbm256_done:
    test    rbx, rbx
    jz      .Lbm256_ret
    mov     [rbx],      r8
    mov     [rbx + 8],  r9
    mov     [rbx + 16], r10
    mov     [rbx + 24], r11
.Lbm256_ret:
    mov     rax, r8
    pop     r12
    pop     rbx
    ret
.size gold_bignat_mac256_rec, . - gold_bignat_mac256_rec

# =============================================================================
# Native timing harness:
# bench_repeat_gold_lab(rdi = fn_ptr, rsi = arg1, rdx = arg2, rcx = arg3,
#                       r8 = iters, r9 = out_ns_ptr) -> rax (last return val)
# Measures `iters` consecutive calls to fn_ptr(arg1, arg2, arg3) using
# Linux clock_gettime(CLOCK_MONOTONIC) and writes elapsed nanoseconds to [r9].
# =============================================================================
.equ SYS_CLOCK_GETTIME_GL, 228
.equ CLOCK_MONOTONIC_GL,   1

.globl bench_repeat_gold_lab
.type  bench_repeat_gold_lab, @function
.align 16
bench_repeat_gold_lab:
    push    rbx
    push    r12
    push    r13
    push    r14
    push    r15
    sub     rsp, 48                 # [rsp]=ts0, [rsp+16]=ts1, [rsp+32]=out_ns_ptr

    mov     rbx, rdi                # fn_ptr
    mov     r12, rsi                # arg1
    mov     r13, rdx                # arg2
    mov     r14, rcx                # arg3
    mov     r15, r8                 # iters
    mov     [rsp + 32], r9          # out_ns_ptr

    # clock_gettime(CLOCK_MONOTONIC, &ts0)
    mov     eax, SYS_CLOCK_GETTIME_GL
    mov     edi, CLOCK_MONOTONIC_GL
    mov     rsi, rsp
    syscall

    xor     eax, eax
.Lbrgl_loop:
    test    r15, r15
    jz      .Lbrgl_done
    mov     rdi, r12
    mov     rsi, r13
    mov     rdx, r14
    call    rbx
    dec     r15
    jmp     .Lbrgl_loop
.Lbrgl_done:
    mov     r12, rax                # save last result

    # clock_gettime(CLOCK_MONOTONIC, &ts1)
    mov     eax, SYS_CLOCK_GETTIME_GL
    mov     edi, CLOCK_MONOTONIC_GL
    lea     rsi, [rsp + 16]
    syscall

    # elapsed_ns = (ts1.sec - ts0.sec) * 1_000_000_000 + (ts1.nsec - ts0.nsec)
    mov     rax, [rsp + 16]
    sub     rax, [rsp]
    imul    rax, rax, 1000000000
    add     rax, [rsp + 24]
    sub     rax, [rsp + 8]
    mov     rcx, [rsp + 32]
    test    rcx, rcx
    jz      .Lbrgl_ret
    mov     [rcx], rax
.Lbrgl_ret:
    mov     rax, r12
    add     rsp, 48
    pop     r15
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    ret
.size bench_repeat_gold_lab, . - bench_repeat_gold_lab

.section .note.GNU-stack,"",@progbits
