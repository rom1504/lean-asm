.intel_syntax noprefix

# =============================================================================
# gold_bench.s — Hand-Written Gold-Standard Optimal x86_64 Assembly Benchmarks
#                (Pure unboxed 64-bit registers, zero dispatch overhead,
#                 representing the speed-of-light ceiling for Lean compilation)
# =============================================================================

.section .text

# -----------------------------------------------------------------------------
# 1. gold_nat_rec_sum(rdi = n) -> rax
#    Computes sum_{i=1}^{n} i iteratively in pure registers (matching Nat.rec).
# -----------------------------------------------------------------------------
.globl gold_nat_rec_sum
.align 16
gold_nat_rec_sum:
    xor     eax, eax            # acc = 0
    xor     ecx, ecx            # i = 0
    test    rdi, rdi
    jz      .Lgold_sum_done
.align 16
.Lgold_sum_loop:
    inc     rcx
    add     rax, rcx
    cmp     rcx, rdi
    jb      .Lgold_sum_loop
.Lgold_sum_done:
    xor     edx, edx
    ret

# -----------------------------------------------------------------------------
# 2. gold_nat_rec_fib(rdi = n) -> rax
#    Computes fib(n) iteratively in two unboxed registers (a=rax, b=rdx).
# -----------------------------------------------------------------------------
.globl gold_nat_rec_fib
.align 16
gold_nat_rec_fib:
    xor     eax, eax            # a = 0
    mov     edx, 1              # b = 1
    test    rdi, rdi
    jz      .Lgold_fib_done
.align 16
.Lgold_fib_loop:
    lea     rcx, [rax + rdx]    # next = a + b
    mov     rax, rdx            # a = b
    mov     rdx, rcx            # b = next
    dec     rdi
    jnz     .Lgold_fib_loop
.Lgold_fib_done:
    xor     edx, edx
    ret

# -----------------------------------------------------------------------------
# 3. gold_nat_rec_fact(rdi = n) -> rax
#    Computes n! iteratively in pure 64-bit registers.
# -----------------------------------------------------------------------------
.globl gold_nat_rec_fact
.align 16
gold_nat_rec_fact:
    mov     eax, 1              # acc = 1
    xor     ecx, ecx            # i = 0
    test    rdi, rdi
    jz      .Lgold_fact_done
.align 16
.Lgold_fact_loop:
    inc     rcx
    imul    rax, rcx
    cmp     rcx, rdi
    jb      .Lgold_fact_loop
.Lgold_fact_done:
    xor     edx, edx
    ret

# -----------------------------------------------------------------------------
# 4. gold_nat_rec_pow(rdi = base, rsi = exp, rdx = out_hi_ptr) -> rdx:rax
#    Computes base^exp in exact 128-bit arithmetic (r8:rax) in pure registers.
#    If out_hi_ptr != NULL, stores high 64 bits at [out_hi_ptr].
# -----------------------------------------------------------------------------
.globl gold_nat_rec_pow
.align 16
gold_nat_rec_pow:
    mov     rcx, rdx            # save out_hi_ptr
    mov     eax, 1              # acc_lo = 1
    xor     r8d, r8d            # acc_hi = 0
    test    rsi, rsi
    jz      .Lgold_pow_done
.align 16
.Lgold_pow_loop:
    imul    r8, rdi             # acc_hi *= base
    mul     rdi                 # rdx:rax = acc_lo * base
    add     r8, rdx             # acc_hi += carry_hi
    dec     rsi
    jnz     .Lgold_pow_loop
.Lgold_pow_done:
    test    rcx, rcx
    jz      .Lgold_pow_ret
    mov     [rcx], r8
.Lgold_pow_ret:
    mov     rdx, r8
    ret

# -----------------------------------------------------------------------------
# 5. gold_deep_clos_beta(rdi = depth) -> rax
#    Computes let f := fun x => x + 3 in f^depth(0) in pure registers.
# -----------------------------------------------------------------------------
.globl gold_deep_clos_beta
.align 16
gold_deep_clos_beta:
    xor     eax, eax
    test    rdi, rdi
    jz      .Lgold_beta_done
.align 16
.Lgold_beta_loop:
    add     rax, 3
    dec     rdi
    jnz     .Lgold_beta_loop
.Lgold_beta_done:
    xor     edx, edx
    ret

# -----------------------------------------------------------------------------
# Native timing harness helper:
# bench_repeat_gold(rdi = fn_ptr, rsi = arg1, rdx = arg2, rcx = arg3,
#                   r8 = iters, r9 = out_ns_ptr) -> rax (last lo result)
# Measures `iters` consecutive calls to fn_ptr(arg1, arg2, arg3) using
# Linux clock_gettime(CLOCK_MONOTONIC) and writes elapsed nanoseconds to [r9].
# -----------------------------------------------------------------------------
.equ SYS_CLOCK_GETTIME_G, 228
.equ CLOCK_MONOTONIC_G,   1

.globl bench_repeat_gold
.align 16
bench_repeat_gold:
    push    rbx
    push    r12
    push    r13
    push    r14
    push    r15
    sub     rsp, 48             # [rsp]=ts0 (16B), [rsp+16]=ts1 (16B), [rsp+32]=out_ns_ptr

    mov     rbx, rdi            # fn_ptr
    mov     r12, rsi            # arg1
    mov     r13, rdx            # arg2
    mov     r14, rcx            # arg3
    mov     r15, r8             # iters
    mov     [rsp + 32], r9      # out_ns_ptr

    # clock_gettime(CLOCK_MONOTONIC, &ts0)
    mov     eax, SYS_CLOCK_GETTIME_G
    mov     edi, CLOCK_MONOTONIC_G
    mov     rsi, rsp
    syscall

    xor     eax, eax
.Lbrg_loop:
    test    r15, r15
    jz      .Lbrg_done
    mov     rdi, r12
    mov     rsi, r13
    mov     rdx, r14
    call    rbx
    dec     r15
    jmp     .Lbrg_loop
.Lbrg_done:
    mov     r12, rax            # save last result

    # clock_gettime(CLOCK_MONOTONIC, &ts1)
    mov     eax, SYS_CLOCK_GETTIME_G
    mov     edi, CLOCK_MONOTONIC_G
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
    jz      .Lbrg_ret
    mov     [rcx], rax
.Lbrg_ret:
    mov     rax, r12
    add     rsp, 48
    pop     r15
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    ret

.section .note.GNU-stack,"",@progbits
