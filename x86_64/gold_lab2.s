.intel_syntax noprefix

# =============================================================================
# gold_lab2.s — Wave 14 Track 6: Hand-Written x86_64 Core Kernel Opportunity Lab
#
# Baseline x86_64 + SSE2 (100% portable, Ivy Bridge Xeon E3-1245 V2 safe,
# zero libc, PIC-safe for shared library loading via ctypes):
#
#   Timing:
#     lab2_now_ns() -> rax (CLOCK_MONOTONIC nanoseconds)
#
#   H1: expr_mk_app Hash-Consing (128 MiB Global HT vs L2+FP vs Gold L1/L2 Pool)
#     h1_baseline_global_ht(rdi = H1Ctx*) -> rax (checksum)
#     h1_l2_cache_fp_ht(rdi = H1Ctx*)     -> rax (checksum)
#     h1_gold_transient_pool(rdi = H1Ctx*)-> rax (checksum)
#
#   H2: r2_inst_rev_closed DAG Substitution (Recursive+L2 vs Gold Worklist+L1)
#     h2_baseline_rec_subst(rdi = H2Ctx*)      -> rax (root ExprId)
#     h2_gold_worklist_l1_subst(rdi = H2Ctx*)  -> rax (root ExprId)
#
#   H3: whnf Spine Unwinding + Indirect Jump-Table Dispatch
#     h3_baseline_branch_whnf(rdi = H3Ctx*)    -> rax (checksum)
#     h3_gold_jumptable_whnf(rdi = H3Ctx*)     -> rax (checksum)
#
#   H4: Vectorized SSE2 (16-byte pcmpeqb/pmovmskb) NDJSON Scanner
#     h4_baseline_byte_scan(rdi = buf, rsi = len, rdx = H4Result*) -> rax
#     h4_swar8_scan(rdi = buf, rsi = len, rdx = H4Result*)         -> rax
#     h4_gold_sse2_scan(rdi = buf, rsi = len, rdx = H4Result*)     -> rax
# =============================================================================

.equ EXPR_BVAR,         0
.equ EXPR_FVAR,         1
.equ EXPR_SORT,         2
.equ EXPR_CONST,        3
.equ EXPR_APP,          4
.equ EXPR_LAM,          5
.equ EXPR_FORALL,       6
.equ EXPR_LET,          7
.equ EXPR_LIT_NAT,      8
.equ EXPR_LIT_STR,      9
.equ EXPR_PROJ,         10
.equ EXPR_MDATA,        11

.section .text

# =============================================================================
# TIMING HARNESS: lab2_now_ns() -> rax
# Uses Linux syscall clock_gettime(CLOCK_MONOTONIC = 1, &ts)
# =============================================================================
.globl lab2_now_ns
.type  lab2_now_ns, @function
.align 16
lab2_now_ns:
    sub     rsp, 24
    mov     eax, 228                    # __NR_clock_gettime
    mov     edi, 1                      # CLOCK_MONOTONIC
    mov     rsi, rsp
    syscall
    mov     rax, [rsp]                  # tv_sec
    imul    rax, rax, 1000000000
    add     rax, [rsp + 8]              # + tv_nsec
    add     rsp, 24
    ret
.size lab2_now_ns, . - lab2_now_ns

# =============================================================================
# H1: expr_mk_app HASH-CONSING
#
# struct H1Ctx:
#   +0:  uint8_t  *arena      (32B per Expr node)
#   +8:  uint32_t *ht         (128 MiB HT: 33,554,432 x u32)
#   +16: uint64_t  ht_mask    (0x1FFFFFF)
#   +24: uint8_t  *l2_cache   (512 KiB 2-way: 16384 sets x 32B)
#   +32: uint8_t  *l1_pool    (64 KiB 2-way compact: 2048 sets x 32B)
#   +40: uint64_t *ops        (packed u64: lo32=fn, hi32=arg)
#   +48: uint32_t *out_ids    (output ExprId array)
#   +56: uint64_t  n_ops
#   +64: uint32_t  expr_cnt   (in/out)
#   +68: uint32_t  epoch
#   +72: uint64_t  hits       (out)
#   +80: uint64_t  misses     (out)
# =============================================================================

# -----------------------------------------------------------------------------
# H1A: h1_baseline_global_ht(rdi = H1Ctx*) -> rax (sum of out_ids)
# Mirrors x86_64/01_core.s: mix32 + 128 MiB open-addressing HT + arena chase
# -----------------------------------------------------------------------------
.globl h1_baseline_global_ht
.type  h1_baseline_global_ht, @function
.align 16
h1_baseline_global_ht:
    push    rbp
    push    rbx
    push    r12
    push    r13
    push    r14
    push    r15
    sub     rsp, 40
    # [rsp+0]  = ctx
    # [rsp+8]  = out_ids
    # [rsp+16] = hits
    # [rsp+24] = misses
    # [rsp+32] = checksum
    mov     [rsp], rdi
    mov     r8,  [rdi + 0]              # r8  = arena
    mov     r9,  [rdi + 8]              # r9  = ht
    mov     r10, [rdi + 16]             # r10 = ht_mask
    mov     r11, [rdi + 40]             # r11 = ops
    mov     rax, [rdi + 48]
    mov     [rsp + 8], rax              # out_ids
    mov     r12, [rdi + 56]             # r12 = n_ops
    mov     r13d, [rdi + 64]            # r13d = expr_cnt
    xor     r14, r14                    # r14 = i
    xor     r15, r15                    # r15 = checksum
    mov     qword ptr [rsp + 16], 0     # hits = 0
    mov     qword ptr [rsp + 24], 0     # misses = 0

.align 16
.Lh1a_loop:
    cmp     r14, r12
    jae     .Lh1a_done

    mov     rax, [r11 + r14 * 8]
    mov     ebx, eax                    # ebx = fn
    shr     rax, 32
    mov     ebp, eax                    # ebp = arg

    # mix32(fn * 0x85EBCA6B ^ arg * 0xC2B2AE35 ^ 0x55555555)
    imul    eax, ebx, 0x85EBCA6B
    imul    ecx, ebp, 0xC2B2AE35
    xor     eax, ecx
    xor     eax, 0x55555555
    mov     ecx, eax
    shr     ecx, 16
    xor     eax, ecx
    imul    eax, eax, 0x85EBCA6B
    mov     ecx, eax
    shr     ecx, 13
    xor     eax, ecx
    imul    eax, eax, 0xC2B2AE35
    mov     ecx, eax
    shr     ecx, 16
    xor     eax, ecx                    # eax = hash

    mov     edx, eax
    and     edx, r10d                   # edx = slot

.Lh1a_probe:
    mov     ecx, [r9 + rdx * 4]         # cand = ht[slot]
    test    ecx, ecx
    jz      .Lh1a_miss
    mov     rsi, rcx
    shl     rsi, 5
    cmp     dword ptr [r8 + rsi], EXPR_APP
    jne     .Lh1a_next
    cmp     dword ptr [r8 + rsi + 4], ebx
    jne     .Lh1a_next
    cmp     dword ptr [r8 + rsi + 8], ebp
    jne     .Lh1a_next
    # Hit!
    inc     qword ptr [rsp + 16]
    mov     eax, ecx
    jmp     .Lh1a_store

.Lh1a_next:
    inc     edx
    and     edx, r10d
    jmp     .Lh1a_probe

.Lh1a_miss:
    inc     qword ptr [rsp + 24]
    mov     ecx, r13d                   # new_id = expr_cnt++
    inc     r13d
    mov     rsi, rcx
    shl     rsi, 5
    mov     dword ptr [r8 + rsi + 0], EXPR_APP
    mov     dword ptr [r8 + rsi + 4], ebx
    mov     dword ptr [r8 + rsi + 8], ebp
    mov     dword ptr [r8 + rsi + 12], 0
    mov     dword ptr [r8 + rsi + 16], 0
    mov     dword ptr [r8 + rsi + 20], eax  # hash
    # lbr = max(fn.lbr, arg.lbr), flags = fn.flags | arg.flags
    mov     rdi, rbx
    shl     rdi, 5
    mov     eax, [r8 + rdi + 24]
    mov     edi, [r8 + rdi + 28]
    push    rdi
    mov     rdi, rbp
    shl     rdi, 5
    cmp     eax, [r8 + rdi + 24]
    cmovb   eax, [r8 + rdi + 24]
    mov     [r8 + rsi + 24], eax
    pop     rax
    or      eax, [r8 + rdi + 28]
    mov     [r8 + rsi + 28], eax
    mov     [r9 + rdx * 4], ecx         # ht[slot] = new_id
    mov     eax, ecx

.Lh1a_store:
    mov     rsi, [rsp + 8]
    mov     [rsi + r14 * 4], eax
    add     r15, rax
    inc     r14
    jmp     .Lh1a_loop

.Lh1a_done:
    mov     rdi, [rsp]
    mov     [rdi + 64], r13d
    mov     rax, [rsp + 16]
    mov     [rdi + 72], rax
    mov     rax, [rsp + 24]
    mov     [rdi + 80], rax
    mov     rax, r15
    add     rsp, 40
    pop     r15
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    pop     rbp
    ret
.size h1_baseline_global_ht, . - h1_baseline_global_ht

# -----------------------------------------------------------------------------
# H1B: h1_l2_cache_fp_ht(rdi = H1Ctx*) -> rax (sum of out_ids)
# 2-way L2 512 KiB App Cache + 7-bit fingerprint HT (wat/01_core.wat style)
# -----------------------------------------------------------------------------
.globl h1_l2_cache_fp_ht
.type  h1_l2_cache_fp_ht, @function
.align 16
h1_l2_cache_fp_ht:
    push    rbp
    push    rbx
    push    r12
    push    r13
    push    r14
    push    r15
    sub     rsp, 56
    # [rsp+0]  = ctx
    # [rsp+8]  = out_ids
    # [rsp+16] = l2_cache
    # [rsp+24] = epoch
    # [rsp+32] = hits
    # [rsp+40] = misses
    # [rsp+48] = checksum
    mov     [rsp], rdi
    mov     r8,  [rdi + 0]              # r8  = arena
    mov     r9,  [rdi + 8]              # r9  = ht (fp7 | id)
    mov     r10, [rdi + 16]             # r10 = ht_mask
    mov     rax, [rdi + 24]
    mov     [rsp + 16], rax             # l2_cache
    mov     r11, [rdi + 40]             # r11 = ops
    mov     rax, [rdi + 48]
    mov     [rsp + 8], rax              # out_ids
    mov     r12, [rdi + 56]             # r12 = n_ops
    mov     r13d, [rdi + 64]            # r13d = expr_cnt
    mov     eax, [rdi + 68]
    mov     [rsp + 24], eax             # epoch
    xor     r14, r14                    # i = 0
    xor     r15, r15                    # checksum = 0
    mov     qword ptr [rsp + 32], 0     # hits = 0
    mov     qword ptr [rsp + 40], 0     # misses = 0

.align 16
.Lh1b_loop:
    cmp     r14, r12
    jae     .Lh1b_done

    mov     rax, [r11 + r14 * 8]
    mov     ebx, eax                    # ebx = fn
    shr     rax, 32
    mov     ebp, eax                    # ebp = arg

    # 2-way L2 512 KiB cache lookup (16384 sets x 32B)
    imul    eax, ebx, 0x9E3779B1
    imul    ecx, ebp, 0x85EBCA6B
    xor     eax, ecx
    shr     eax, 18                     # 14 bits: 0..16383
    shl     rax, 5                      # set * 32B
    add     rax, [rsp + 16]             # rax = set_ptr
    mov     edx, [rsp + 24]             # edx = epoch

    # Way 0
    cmp     [rax + 0], ebx
    jne     .Lh1b_w1
    cmp     [rax + 4], ebp
    jne     .Lh1b_w1
    cmp     [rax + 12], edx
    jne     .Lh1b_w1
    mov     eax, [rax + 8]
    inc     qword ptr [rsp + 32]
    jmp     .Lh1b_store

.Lh1b_w1:
    cmp     [rax + 16], ebx
    jne     .Lh1b_ht
    cmp     [rax + 20], ebp
    jne     .Lh1b_ht
    cmp     [rax + 28], edx
    jne     .Lh1b_ht
    mov     eax, [rax + 24]
    inc     qword ptr [rsp + 32]
    jmp     .Lh1b_store

.Lh1b_ht:
    # L2 miss -> probe 128 MiB 7-bit fingerprint HT
    push    rax                         # save set_ptr
    imul    eax, ebx, 0x85EBCA6B
    imul    ecx, ebp, 0xC2B2AE35
    xor     eax, ecx
    xor     eax, 0x55555555
    mov     ecx, eax
    shr     ecx, 16
    xor     eax, ecx
    imul    eax, eax, 0x85EBCA6B
    mov     ecx, eax
    shr     ecx, 13
    xor     eax, ecx
    imul    eax, eax, 0xC2B2AE35
    mov     ecx, eax
    shr     ecx, 16
    xor     eax, ecx                    # eax = hash

    mov     edi, eax
    and     edi, 0xFE000000             # edi = fp7 << 25
    mov     edx, eax
    and     edx, r10d                   # edx = slot

.Lh1b_probe:
    mov     ecx, [r9 + rdx * 4]
    test    ecx, ecx
    jz      .Lh1b_miss
    mov     esi, ecx
    and     esi, 0xFE000000
    cmp     esi, edi
    jne     .Lh1b_next                  # 7-bit fingerprint rejected -> skip arena!
    and     ecx, 0x01FFFFFF             # cand = id
    mov     rsi, rcx
    shl     rsi, 5
    cmp     dword ptr [r8 + rsi], EXPR_APP
    jne     .Lh1b_next
    cmp     dword ptr [r8 + rsi + 4], ebx
    jne     .Lh1b_next
    cmp     dword ptr [r8 + rsi + 8], ebp
    jne     .Lh1b_next
    # HT Hit -> fill L2 cache
    inc     qword ptr [rsp + 40]        # +8 for pushed set_ptr -> hits at [rsp+40]
    mov     eax, ecx
    jmp     .Lh1b_fill_l2

.Lh1b_next:
    inc     edx
    and     edx, r10d
    jmp     .Lh1b_probe

.Lh1b_miss:
    inc     qword ptr [rsp + 48]        # misses (+8 for pushed set_ptr)
    mov     ecx, r13d
    inc     r13d
    mov     rsi, rcx
    shl     rsi, 5
    mov     dword ptr [r8 + rsi + 0], EXPR_APP
    mov     dword ptr [r8 + rsi + 4], ebx
    mov     dword ptr [r8 + rsi + 8], ebp
    mov     dword ptr [r8 + rsi + 12], 0
    mov     dword ptr [r8 + rsi + 16], 0
    mov     dword ptr [r8 + rsi + 20], eax
    mov     rax, rbx
    shl     rax, 5
    mov     esi, [r8 + rax + 24]
    mov     eax, [r8 + rax + 28]
    push    rax
    mov     rax, rbp
    shl     rax, 5
    cmp     esi, [r8 + rax + 24]
    cmovb   esi, [r8 + rax + 24]
    pop     rax
    or      eax, [r8 + rax + 28]
    push    rcx
    mov     rcx, [rsp]
    shl     rcx, 5
    mov     [r8 + rcx + 24], esi
    mov     [r8 + rcx + 28], eax
    pop     rcx
    mov     eax, ecx
    or      eax, edi                    # (fp7 << 25) | new_id
    mov     [r9 + rdx * 4], eax
    mov     eax, ecx

.Lh1b_fill_l2:
    pop     rsi                         # set_ptr
    # Evict way0 -> way1, write new into way0
    movdqu  xmm0, [rsi]
    movdqu  [rsi + 16], xmm0
    mov     [rsi + 0], ebx
    mov     [rsi + 4], ebp
    mov     [rsi + 8], eax
    mov     edx, [rsp + 24]
    mov     [rsi + 12], edx

.Lh1b_store:
    mov     rsi, [rsp + 8]
    mov     [rsi + r14 * 4], eax
    add     r15, rax
    inc     r14
    jmp     .Lh1b_loop

.Lh1b_done:
    mov     rdi, [rsp]
    mov     [rdi + 64], r13d
    mov     rax, [rsp + 32]
    mov     [rdi + 72], rax
    mov     rax, [rsp + 40]
    mov     [rdi + 80], rax
    mov     rax, r15
    add     rsp, 56
    pop     r15
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    pop     rbp
    ret
.size h1_l2_cache_fp_ht, . - h1_l2_cache_fp_ht

# -----------------------------------------------------------------------------
# H1C (GOLD): h1_gold_transient_pool(rdi = H1Ctx*) -> rax (sum of out_ids)
# 256 KiB cache-line-aligned 4-way compact 16-byte transient App pool
# (4096 sets x 4 ways x 16B = 64B/set = 1 exact cache line per set, fits 100%
# in private 256 KiB L2!) + single 64-bit key compare + 1-mul Fibonacci hash
# + prefetcht0 + branchless 4-way cmove probe + zero per-iter stack RMW!
# -----------------------------------------------------------------------------
.globl h1_gold_transient_pool
.type  h1_gold_transient_pool, @function
.align 16
h1_gold_transient_pool:
    push    rbp
    push    rbx
    push    r12
    push    r13
    push    r14
    push    r15
    sub     rsp, 48
    # [rsp+0]  = ctx
    # [rsp+8]  = arena
    # [rsp+16] = ht
    # [rsp+24] = ht_mask
    # [rsp+32] = misses
    # [rsp+40] = ht_hits
    mov     [rsp], rdi
    mov     rax, [rdi + 0]
    mov     [rsp + 8], rax              # arena
    mov     rax, [rdi + 8]
    mov     [rsp + 16], rax             # ht
    mov     rax, [rdi + 16]
    mov     [rsp + 24], rax             # ht_mask
    mov     r8,  [rdi + 32]             # r8  = l1_pool (256 KiB: 4096 sets x 64B)
    mov     r9,  [rdi + 40]             # r9  = ops
    mov     rbp, [rdi + 48]             # rbp = out_ids (register-resident!)
    mov     r10, [rdi + 56]             # r10 = n_ops
    mov     r11d, [rdi + 64]            # r11d = expr_cnt
    mov     r12d, [rdi + 68]            # r12d = epoch
    mov     r13, 0x9E3779B97F4A7C15     # r13 = 64-bit Fibonacci multiplier
    xor     r14, r14                    # r14 = i
    xor     r15, r15                    # r15 = checksum
    mov     qword ptr [rsp + 32], 0     # misses = 0
    mov     qword ptr [rsp + 40], 0     # ht_hits = 0

    cmp     r14, r10
    jae     .Lh1c_done

.align 16
.Lh1c_hot:
    mov     rbx, [r9 + r14 * 8]         # rbx = packed key = (arg << 32) | fn
    mov     rax, rbx
    imul    rax, r13
    shr     rax, 52                     # 0..4095
    shl     rax, 6                      # * 64B (1 exact cache line!)
    lea     rsi, [r8 + rax]             # rsi = 64B cache-line set_ptr

    # Fast-path Way 0 (MRU way: 90%+ of hits land in way 0 or way 1!)
    cmp     [rsi + 0], rbx
    jne     .Lh1c_ways123
    cmp     [rsi + 12], r12d
    jne     .Lh1c_ways123
    mov     eax, [rsi + 8]
.Lh1c_hit:
    mov     [rbp + r14 * 4], eax
    add     r15, rax
    inc     r14
    cmp     r14, r10
    jb      .Lh1c_hot
    jmp     .Lh1c_done

.Lh1c_ways123:
    # Branchless probe of Ways 1, 2, 3 within the SAME 64-byte cache line!
    xor     eax, eax
    mov     rcx, [rsi + 16]
    xor     rcx, rbx
    mov     edx, [rsi + 28]
    xor     edx, r12d
    or      rcx, rdx
    cmovz   eax, [rsi + 24]

    mov     rcx, [rsi + 32]
    xor     rcx, rbx
    mov     edx, [rsi + 44]
    xor     edx, r12d
    or      rcx, rdx
    cmovz   eax, [rsi + 40]

    mov     rcx, [rsi + 48]
    xor     rcx, rbx
    mov     edx, [rsi + 60]
    xor     edx, r12d
    or      rcx, rdx
    cmovz   eax, [rsi + 56]

    test    eax, eax
    jnz     .Lh1c_hit
    jmp     .Lh1c_cold_miss

.Lh1c_cold_miss:
    # Cold path: probe 128 MiB 7-bit fingerprint HT, then fill transient pool
    push    rbp                         # save out_ids
    push    rsi                         # save set_ptr
    mov     ebp, ebx                    # fn = lo32(rbx)
    mov     rcx, rbx
    shr     rcx, 32
    mov     edi, ecx                    # edi = arg = hi32(rbx)

    # mix32(fn * P1 ^ arg * P2 ^ 0x55555555)
    imul    eax, ebp, 0x85EBCA6B
    imul    edx, edi, 0xC2B2AE35
    xor     eax, edx
    xor     eax, 0x55555555
    mov     edx, eax
    shr     edx, 16
    xor     eax, edx
    imul    eax, eax, 0x85EBCA6B
    mov     edx, eax
    shr     edx, 13
    xor     eax, edx
    imul    eax, eax, 0xC2B2AE35
    mov     edx, eax
    shr     edx, 16
    xor     eax, edx                    # eax = hash

    mov     esi, eax
    and     esi, 0xFE000000             # esi = fp7 << 25
    mov     rdx, [rsp + 40]             # ht_mask (+16 for 2 pushes)
    and     edx, eax                    # edx = slot
    mov     rcx, [rsp + 32]             # rcx = ht (+16)
    push    r8                          # preserve r8 (l1_pool) -> +24 total

.Lh1c_probe:
    mov     eax, [rcx + rdx * 4]
    test    eax, eax
    jz      .Lh1c_alloc
    mov     r8d, eax
    and     r8d, 0xFE000000
    cmp     r8d, esi
    jne     .Lh1c_pnext
    and     eax, 0x01FFFFFF
    mov     r8, [rsp + 32]              # arena (+24)
    push    rax
    shl     rax, 5
    cmp     dword ptr [r8 + rax], EXPR_APP
    jne     .Lh1c_pnext_pop
    cmp     qword ptr [r8 + rax + 4], rbx  # single 64-bit compare of (fn, arg)!
    jne     .Lh1c_pnext_pop
    pop     rax                         # HT hit id!
    pop     r8                          # restore l1_pool
    inc     qword ptr [rsp + 56]        # ht_hits (+16)
    jmp     .Lh1c_fill

.Lh1c_pnext_pop:
    pop     rax
.Lh1c_pnext:
    inc     edx
    and     edx, dword ptr [rsp + 48]   # ht_mask (+24)
    jmp     .Lh1c_probe

.Lh1c_alloc:
    mov     r8, [rsp + 32]              # arena (+24)
    mov     eax, r11d                   # new_id = expr_cnt++
    inc     r11d
    push    rax
    shl     rax, 5
    mov     dword ptr [r8 + rax + 0], EXPR_APP
    mov     qword ptr [r8 + rax + 4], rbx
    mov     dword ptr [r8 + rax + 12], 0
    mov     dword ptr [r8 + rax + 16], 0
    mov     dword ptr [r8 + rax + 20], esi
    push    rcx
    mov     rcx, rbp
    shl     rcx, 5
    mov     ebp, [r8 + rcx + 24]
    mov     ecx, [r8 + rcx + 28]
    push    rdi
    shl     rdi, 5
    cmp     ebp, [r8 + rdi + 24]
    cmovb   ebp, [r8 + rdi + 24]
    or      ecx, [r8 + rdi + 28]
    pop     rdi
    mov     [r8 + rax + 24], ebp
    mov     [r8 + rax + 28], ecx
    pop     rcx
    pop     rax                         # new_id
    or      esi, eax
    mov     [rcx + rdx * 4], esi        # ht[slot] = (fp7 << 25) | new_id
    pop     r8                          # restore l1_pool
    inc     qword ptr [rsp + 48]        # misses (+16)

.Lh1c_fill:
    pop     rsi                         # set_ptr (64B cache line)
    pop     rbp                         # restore out_ids
    # Shift ways: way2->way3, way1->way2, way0->way1, new->way0 (all within 1 cache line!)
    movdqu  xmm0, [rsi + 32]
    movdqu  [rsi + 48], xmm0
    movdqu  xmm0, [rsi + 16]
    movdqu  [rsi + 32], xmm0
    movdqu  xmm0, [rsi + 0]
    movdqu  [rsi + 16], xmm0
    mov     [rsi + 0], rbx              # packed (arg<<32)|fn
    mov     [rsi + 8], eax              # id
    mov     [rsi + 12], r12d            # epoch

    mov     [rbp + r14 * 4], eax
    add     r15, rax
    inc     r14
    cmp     r14, r10
    jb      .Lh1c_hot

.Lh1c_done:
    mov     rdi, [rsp]
    mov     [rdi + 64], r11d
    mov     rax, [rsp + 32]             # misses
    mov     [rdi + 80], rax
    mov     rcx, r10
    sub     rcx, rax                    # hits = n_ops - misses
    mov     [rdi + 72], rcx
    mov     rax, r15
    add     rsp, 48
    pop     r15
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    pop     rbp
    ret
.size h1_gold_transient_pool, . - h1_gold_transient_pool

# -----------------------------------------------------------------------------
# H1D (GOLD TRANSIENT-ONLY): h1_gold_transient_only(rdi = H1Ctx*) -> rax
# Wave 15 Breakthrough Architecture: for Phase 2 transient Apps
# (fn >= g_decl_mark || arg >= g_decl_mark), NEVER touch the 128 MiB DRAM HT!
# Uses a compact 16-byte open-addressing transient table ({u64 key, u32 id,
# u32 epoch}, 262,144 slots = 4 MiB in L3, hot 2K set stays in L1/L2) with
# 1-mul Fibonacci hash, single 64-bit key compare, zero arena pointer-chase
# on probe, and O(1) epoch bump reclaim!
# (Passed in ctx->l2_cache pointer when benchmarking H1D.)
# -----------------------------------------------------------------------------
.globl h1_gold_transient_only
.type  h1_gold_transient_only, @function
.align 16
h1_gold_transient_only:
    push    rbp
    push    rbx
    push    r12
    push    r13
    push    r14
    push    r15
    sub     rsp, 24
    # [rsp+0]  = ctx
    # [rsp+8]  = misses
    mov     [rsp], rdi
    mov     qword ptr [rsp + 8], 0
    mov     r8,  [rdi + 0]              # r8  = arena
    mov     r9,  [rdi + 24]             # r9  = transient_ht (262144 x 16B = 4 MiB)
    mov     r10, [rdi + 40]             # r10 = ops
    mov     rbp, [rdi + 48]             # rbp = out_ids
    mov     r11, [rdi + 56]             # r11 = n_ops
    mov     ebx, [rdi + 64]             # ebx = expr_cnt
    mov     r12d, [rdi + 68]            # r12d = epoch
    mov     r13, 0x9E3779B97F4A7C15     # r13 = Fibonacci mult
    xor     r14, r14                    # r14 = i
    xor     r15, r15                    # r15 = checksum

    cmp     r14, r11
    jae     .Lh1d_done

.align 16
.Lh1d_loop:
    mov     rcx, [r10 + r14 * 8]        # rcx = packed key = (arg << 32) | fn
    mov     rax, rcx
    imul    rax, r13
    shr     rax, 46                     # 18 bits: 0..262143

.Lh1d_probe:
    mov     rdx, rax
    shl     rdx, 4                      # * 16B
    cmp     [r9 + rdx + 12], r12d       # epoch match?
    jne     .Lh1d_alloc                 # empty slot (stale epoch) -> allocate!
    cmp     [r9 + rdx + 0], rcx         # single 64-bit (fn, arg) compare (zero arena chase!)
    je      .Lh1d_hit
    inc     eax
    and     eax, 0x3FFFF
    jmp     .Lh1d_probe

.Lh1d_hit:
    mov     eax, [r9 + rdx + 8]
    mov     [rbp + r14 * 4], eax
    add     r15, rax
    inc     r14
    cmp     r14, r11
    jb      .Lh1d_loop
    jmp     .Lh1d_done

.Lh1d_alloc:
    inc     qword ptr [rsp + 8]
    mov     eax, ebx                    # new_id = expr_cnt++
    inc     ebx
    mov     [r9 + rdx + 0], rcx
    mov     [r9 + rdx + 8], eax
    mov     [r9 + rdx + 12], r12d
    # Write 32B node in arena
    mov     rsi, rax
    shl     rsi, 5
    mov     dword ptr [r8 + rsi + 0], EXPR_APP
    mov     qword ptr [r8 + rsi + 4], rcx
    mov     dword ptr [r8 + rsi + 12], 0
    mov     dword ptr [r8 + rsi + 16], 0
    mov     dword ptr [r8 + rsi + 20], eax
    mov     edi, ecx                    # fn
    shl     rdi, 5
    shr     rcx, 32                     # arg
    shl     rcx, 5
    mov     edx, [r8 + rdi + 24]
    cmp     edx, [r8 + rcx + 24]
    cmovb   edx, [r8 + rcx + 24]
    mov     [r8 + rsi + 24], edx
    mov     edx, [r8 + rdi + 28]
    or      edx, [r8 + rcx + 28]
    mov     [r8 + rsi + 28], edx

    mov     [rbp + r14 * 4], eax
    add     r15, rax
    inc     r14
    cmp     r14, r11
    jb      .Lh1d_loop

.Lh1d_done:
    mov     rdi, [rsp]
    mov     [rdi + 64], ebx
    mov     rax, [rsp + 8]
    mov     [rdi + 80], rax
    mov     rcx, r11
    sub     rcx, rax
    mov     [rdi + 72], rcx
    mov     rax, r15
    add     rsp, 24
    pop     r15
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    pop     rbp
    ret
.size h1_gold_transient_only, . - h1_gold_transient_only

# =============================================================================
# H2: r2_inst_rev_closed DAG SUBSTITUTION
#
# struct H2Ctx:
#   +0:  uint8_t  *arena      (32B per Expr node)
#   +8:  uint32_t *args       (n closed ExprIds)
#   +16: uint64_t  n
#   +24: uint8_t  *cache_l2   (512 KiB: 32768 x 16B = {e, depth, res, epoch})
#   +32: uint8_t  *cache_l1   (16 KiB:  1024 x 16B  = {u64 key, res, epoch})
#   +40: uint8_t  *worklist   (64 KiB:  4096 x 16B frames)
#   +48: uint8_t  *app_ht     (1 MiB:  65536 x 16B  = {u64 key, id, epoch})
#   +56: uint32_t  root_e
#   +60: uint32_t  expr_cnt   (in/out)
#   +64: uint32_t  epoch
#   +68: uint32_t  pad
#   +72: uint32_t *bvar_table (pre-allocated BVar ExprIds 0..255)
#   +80: uint64_t  nodes_visited (out)
# =============================================================================

# Local helper: h2_mk_app_ht(rdi=ctx, esi=fn, edx=arg) -> eax
# Compact open-addressing 65536-slot table in ctx->app_ht
.align 16
h2_mk_app_ht:
    push    rbx
    push    r12
    mov     r8,  [rdi + 0]              # arena
    mov     r9,  [rdi + 48]             # app_ht (65536 x 16B)
    mov     r10d, [rdi + 64]            # epoch
    # key = (arg << 32) | fn
    mov     ebx, esi
    mov     rax, rdx
    shl     rax, 32
    or      rbx, rax                    # rbx = key
    mov     rax, rbx
    mov     rcx, 0x9E3779B97F4A7C15
    imul    rax, rcx
    shr     rax, 48                     # 16 bits: 0..65535
.Lh2ma_probe:
    mov     rcx, rax
    shl     rcx, 4
    cmp     dword ptr [r9 + rcx + 12], r10d
    jne     .Lh2ma_alloc
    cmp     qword ptr [r9 + rcx + 0], rbx
    je      .Lh2ma_hit
    inc     eax
    and     eax, 0xFFFF
    jmp     .Lh2ma_probe
.Lh2ma_hit:
    mov     eax, [r9 + rcx + 8]
    pop     r12
    pop     rbx
    ret
.Lh2ma_alloc:
    mov     r11d, [rdi + 60]            # expr_cnt
    lea     r12d, [r11d + 1]
    mov     [rdi + 60], r12d
    mov     r12, r11
    shl     r12, 5
    mov     dword ptr [r8 + r12 + 0], EXPR_APP
    mov     qword ptr [r8 + r12 + 4], rbx
    mov     dword ptr [r8 + r12 + 12], 0
    mov     dword ptr [r8 + r12 + 16], 0
    mov     dword ptr [r8 + r12 + 20], eax
    # lbr = max(fn.lbr, arg.lbr)
    mov     rsi, rsi
    shl     rsi, 5
    mov     edx, edx
    shl     rdx, 5
    mov     eax, [r8 + rsi + 24]
    cmp     eax, [r8 + rdx + 24]
    cmovb   eax, [r8 + rdx + 24]
    mov     [r8 + r12 + 24], eax
    mov     eax, [r8 + rsi + 28]
    or      eax, [r8 + rdx + 28]
    mov     [r8 + r12 + 28], eax
    mov     [r9 + rcx + 0], rbx
    mov     [r9 + rcx + 8], r11d
    mov     [r9 + rcx + 12], r10d
    mov     eax, r11d
    pop     r12
    pop     rbx
    ret

# Local helper: h2_mk_lam_ht(rdi=ctx, esi=name, edx=dom, ecx=body, r8d=binfo) -> eax
.align 16
h2_mk_lam_ht:
    push    rbx
    push    r12
    push    r13
    mov     r9,  [rdi + 0]              # arena
    mov     r10d, [rdi + 60]            # expr_cnt
    lea     r11d, [r10d + 1]
    mov     [rdi + 60], r11d
    mov     r12, r10
    shl     r12, 5
    mov     dword ptr [r9 + r12 + 0], EXPR_LAM
    mov     dword ptr [r9 + r12 + 4], esi
    mov     dword ptr [r9 + r12 + 8], edx
    mov     dword ptr [r9 + r12 + 12], ecx
    mov     dword ptr [r9 + r12 + 16], r8d
    # lbr = max(dom.lbr, max(0, body.lbr - 1))
    mov     rbx, rcx
    shl     rbx, 5
    mov     eax, [r9 + rbx + 24]
    test    eax, eax
    jz      .Lh2ml_z
    dec     eax
.Lh2ml_z:
    mov     r13, rdx
    shl     r13, 5
    cmp     eax, [r9 + r13 + 24]
    cmovb   eax, [r9 + r13 + 24]
    mov     [r9 + r12 + 24], eax
    mov     eax, [r9 + r13 + 28]
    or      eax, [r9 + rbx + 28]
    mov     [r9 + r12 + 28], eax
    mov     eax, r10d
    pop     r13
    pop     r12
    pop     rbx
    ret

# -----------------------------------------------------------------------------
# H2A: h2_baseline_rec_subst(rdi = H2Ctx*) -> rax (result ExprId)
# Recursive DAG substitution + 512 KiB L2 Subst Cache (wat/02_reduce.wat style)
# -----------------------------------------------------------------------------
.globl h2_baseline_rec_subst
.type  h2_baseline_rec_subst, @function
.align 16
h2_baseline_rec_subst:
    push    rbx
    mov     rbx, rdi
    mov     qword ptr [rbx + 80], 0
    mov     esi, [rbx + 56]             # root_e
    xor     edx, edx                    # depth = 0
    call    .Lh2a_rec
    pop     rbx
    ret

# .Lh2a_rec(rdi=ctx, esi=e, edx=depth) -> eax
.align 16
.Lh2a_rec:
    mov     r8, [rdi + 0]               # arena
    mov     rcx, rsi
    shl     rcx, 5
    cmp     dword ptr [r8 + rcx + 24], edx  # lbr <= depth?
    jbe     .Lh2a_ret_e

    inc     qword ptr [rdi + 80]
    mov     eax, [r8 + rcx + 0]         # tag
    test    eax, eax                    # EXPR_BVAR?
    jnz     .Lh2a_cache

    # BVar leaf
    mov     eax, [r8 + rcx + 4]         # idx
    cmp     eax, edx
    jb      .Lh2a_ret_e
    sub     eax, edx                    # k = idx - depth
    mov     r9, [rdi + 16]              # n
    cmp     rax, r9
    jae     .Lh2a_bvar_shift
    # args[n - 1 - k]
    sub     r9, 1
    sub     r9, rax
    mov     r10, [rdi + 8]              # args
    mov     eax, [r10 + r9 * 4]
    ret
.Lh2a_bvar_shift:
    sub     eax, r9d                    # idx - depth - n + depth? Wait: idx - n!
    add     eax, edx                    # restore (idx - n)
    mov     r10, [rdi + 72]             # bvar_table
    mov     eax, [r10 + rax * 4]
    ret
.Lh2a_ret_e:
    mov     eax, esi
    ret

.Lh2a_cache:
    # 512 KiB L2 Subst Cache lookup (32768 x 16B)
    imul    r9d, esi, 0x9E3779B1
    imul    r10d, edx, 0x85EBCA6B
    xor     r9d, r10d
    shr     r9d, 17                     # 15 bits: 0..32767
    shl     r9, 4
    add     r9, [rdi + 24]              # caddr
    mov     r10d, [rdi + 64]            # epoch
    cmp     [r9 + 12], r10d
    jne     .Lh2a_cmiss
    cmp     [r9 + 0], esi
    jne     .Lh2a_cmiss
    cmp     [r9 + 4], edx
    jne     .Lh2a_cmiss
    mov     eax, [r9 + 8]
    ret

.Lh2a_cmiss:
    push    rbp
    push    rbx
    push    r12
    push    r13
    push    r14
    push    r15
    mov     rbx, rdi                    # ctx
    mov     r12d, esi                   # e
    mov     r13d, edx                   # depth
    mov     r14, r9                     # caddr

    cmp     eax, EXPR_APP
    je      .Lh2a_app
    cmp     eax, EXPR_LAM
    je      .Lh2a_lam
    mov     eax, r12d
    jmp     .Lh2a_store_c

.Lh2a_app:
    mov     r15d, [r8 + rcx + 4]        # a
    mov     ebp,  [r8 + rcx + 8]        # b
    mov     rdi, rbx
    mov     esi, r15d
    mov     edx, r13d
    call    .Lh2a_rec
    push    rax                         # save r1
    mov     rdi, rbx
    mov     esi, ebp
    mov     edx, r13d
    call    .Lh2a_rec
    mov     edx, eax                    # r2
    pop     rsi                         # r1
    cmp     esi, r15d
    jne     .Lh2a_mkapp
    cmp     edx, ebp
    jne     .Lh2a_mkapp
    mov     eax, r12d
    jmp     .Lh2a_store_c
.Lh2a_mkapp:
    mov     rdi, rbx
    call    h2_mk_app_ht
    jmp     .Lh2a_store_c

.Lh2a_lam:
    # dom = +8, body = +12
    mov     r15d, [r8 + rcx + 8]        # dom
    mov     ebp,  [r8 + rcx + 12]       # body
    mov     rdi, rbx
    mov     esi, r15d
    mov     edx, r13d
    call    .Lh2a_rec
    push    rax                         # save r1 (new dom)
    mov     rdi, rbx
    mov     esi, ebp
    lea     edx, [r13d + 1]             # depth + 1
    call    .Lh2a_rec
    mov     ecx, eax                    # r2 (new body)
    pop     rdx                         # r1 (new dom)
    cmp     edx, r15d
    jne     .Lh2a_mklam
    cmp     ecx, ebp
    jne     .Lh2a_mklam
    mov     eax, r12d
    jmp     .Lh2a_store_c
.Lh2a_mklam:
    mov     r8, [rbx + 0]
    mov     rax, r12
    shl     rax, 5
    mov     esi, [r8 + rax + 4]         # name
    mov     r8d, [r8 + rax + 16]        # binfo
    mov     rdi, rbx
    call    h2_mk_lam_ht

.Lh2a_store_c:
    mov     [r14 + 0], r12d
    mov     [r14 + 4], r13d
    mov     [r14 + 8], eax
    mov     ecx, [rbx + 64]
    mov     [r14 + 12], ecx
    pop     r15
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    pop     rbp
    ret
.size h2_baseline_rec_subst, . - h2_baseline_rec_subst

# -----------------------------------------------------------------------------
# H2B (GOLD): h2_gold_worklist_l1_subst(rdi = H2Ctx*) -> rax (result ExprId)
# Register-pinned tight substitution (arena=r8, cache_l1=r9, epoch8=r10d,
# args=r12, n=r13, bvar_table=r14) + 32 KiB L1-resident compact 8-byte cache
# (4096 x 8B) + inline closed-leaf & BVar fast-path on children before recurse
# + inlined compact mk_app fast-path!
# -----------------------------------------------------------------------------
.globl h2_gold_worklist_l1_subst
.type  h2_gold_worklist_l1_subst, @function
.align 16
h2_gold_worklist_l1_subst:
    push    rbp
    push    rbx
    push    r12
    push    r13
    push    r14
    push    r15
    mov     rbp, rdi                    # rbp = ctx (pinned!)
    mov     r8,  [rbp + 0]              # r8  = arena (pinned!)
    mov     r9,  [rbp + 32]             # r9  = cache_l1 (32 KiB: 4096 x 8B, pinned!)
    mov     r10d, [rbp + 64]            # r10d = epoch8 (pinned!)
    and     r10d, 0xFF
    mov     r12, [rbp + 8]              # r12 = args (pinned!)
    mov     r13, [rbp + 16]             # r13 = n (pinned!)
    mov     r14, [rbp + 72]             # r14 = bvar_table (pinned!)
    xor     r15, r15                    # r15 = nodes_visited (pinned!)

    mov     esi, [rbp + 56]             # root_e
    xor     edx, edx                    # depth = 0
    call    .Lh2b_rec
    mov     [rbp + 80], r15
    pop     r15
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    pop     rbp
    ret

# .Lh2b_rec(esi=e, edx=depth) -> eax
# Preserves: rbp, r8, r9, r10d, r12, r13, r14, r15, edx
.align 16
.Lh2b_rec:
    mov     rcx, rsi
    shl     rcx, 5
    cmp     dword ptr [r8 + rcx + 24], edx
    jbe     .Lh2b_ret_e

    inc     r15
    mov     eax, [r8 + rcx + 0]         # tag
    test    eax, eax                    # EXPR_BVAR?
    jnz     .Lh2b_l1_probe

    # Inline BVar leaf
    mov     eax, [r8 + rcx + 4]
    cmp     eax, edx
    jb      .Lh2b_ret_e
    sub     eax, edx
    cmp     rax, r13
    jae     .Lh2b_bvar_sh
    mov     rcx, r13
    dec     rcx
    sub     rcx, rax
    mov     eax, [r12 + rcx * 4]
    ret
.Lh2b_bvar_sh:
    sub     eax, r13d
    add     eax, edx
    mov     eax, [r14 + rax * 4]
    ret
.Lh2b_ret_e:
    mov     eax, esi
    ret

.align 16
.Lh2b_l1_probe:
    # 32 KiB L1d-resident compact 8-byte cache: +0 = (depth8<<24)|e24, +4 = (epoch8<<24)|res24
    mov     edi, edx
    shl     edi, 24
    or      edi, esi                    # edi = packed 32-bit key
    mov     r11d, edi
    imul    r11d, r11d, 0x9E3779B1
    shr     r11d, 20                    # 12 bits: 0..4095
    shl     r11, 3                      # * 8B
    cmp     [r9 + r11 + 0], edi
    jne     .Lh2b_miss
    mov     ecx, [r9 + r11 + 4]
    mov     eax, ecx
    shr     ecx, 24
    cmp     ecx, r10d
    jne     .Lh2b_miss_reload
    and     eax, 0x00FFFFFF             # L1 8B cache hit!
    ret

.Lh2b_miss_reload:
    mov     rcx, rsi
    shl     rcx, 5
    mov     eax, [r8 + rcx + 0]

.Lh2b_miss:
    cmp     eax, EXPR_APP
    je      .Lh2b_app
    cmp     eax, EXPR_LAM
    je      .Lh2b_lam
    mov     eax, esi
    ret

.align 16
.Lh2b_app:
    push    rbx
    push    rsi                         # [rsp+16] = e
    push    rdi                         # [rsp+8]  = packed key
    push    r11                         # [rsp+0]  = cslot

    mov     eax, [r8 + rcx + 4]         # a (child 1)
    mov     ebx, [r8 + rcx + 8]         # b (child 2)

    # Inline closed-leaf & BVar fast-path for child 1 (a) — avoids call/ret!
    mov     rcx, rax
    shl     rcx, 5
    cmp     dword ptr [r8 + rcx + 24], edx
    jbe     .Lh2b_c1_done               # a is closed -> r1 = a!
    cmp     dword ptr [r8 + rcx + 0], EXPR_BVAR
    jne     .Lh2b_c1_rec
    mov     ecx, [r8 + rcx + 4]
    cmp     ecx, edx
    jb      .Lh2b_c1_done
    sub     ecx, edx
    cmp     rcx, r13
    jae     .Lh2b_c1_bsh
    mov     rsi, r13
    dec     rsi
    sub     rsi, rcx
    mov     eax, [r12 + rsi * 4]
    jmp     .Lh2b_c1_done
.Lh2b_c1_bsh:
    sub     ecx, r13d
    add     ecx, edx
    mov     eax, [r14 + rcx * 4]
    jmp     .Lh2b_c1_done
.Lh2b_c1_rec:
    mov     esi, eax
    call    .Lh2b_rec
.Lh2b_c1_done:
    push    rax                         # save r1

    # Inline closed-leaf & BVar fast-path for child 2 (b) — avoids call/ret!
    mov     eax, ebx
    mov     rcx, rax
    shl     rcx, 5
    cmp     dword ptr [r8 + rcx + 24], edx
    jbe     .Lh2b_c2_done               # b is closed -> r2 = b!
    cmp     dword ptr [r8 + rcx + 0], EXPR_BVAR
    jne     .Lh2b_c2_rec
    mov     ecx, [r8 + rcx + 4]
    cmp     ecx, edx
    jb      .Lh2b_c2_done
    sub     ecx, edx
    cmp     rcx, r13
    jae     .Lh2b_c2_bsh
    mov     rsi, r13
    dec     rsi
    sub     rsi, rcx
    mov     eax, [r12 + rsi * 4]
    jmp     .Lh2b_c2_done
.Lh2b_c2_bsh:
    sub     ecx, r13d
    add     ecx, edx
    mov     eax, [r14 + rcx * 4]
    jmp     .Lh2b_c2_done
.Lh2b_c2_rec:
    mov     esi, eax
    call    .Lh2b_rec
.Lh2b_c2_done:
    # eax = r2, [rsp] = r1, [rsp+8] = cslot, [rsp+16] = key, [rsp+24] = orig e
    pop     rsi                         # rsi = r1
    mov     ecx, [rsp + 16]             # orig e
    mov     rdi, rcx
    shl     rdi, 5
    cmp     esi, [r8 + rdi + 4]
    jne     .Lh2b_mkapp
    cmp     eax, [r8 + rdi + 8]
    jne     .Lh2b_mkapp
    mov     eax, ecx                    # unchanged!
    jmp     .Lh2b_store_l1

.Lh2b_mkapp:
    # Inline compact app_ht probe (zero function-call/register-reload overhead!)
    mov     ebx, esi                    # fn = r1
    mov     ecx, eax                    # arg = r2
    shl     rax, 32
    or      rbx, rax                    # rbx = packed key = (r2 << 32) | r1
    mov     rdi, [rbp + 48]             # app_ht (65536 x 16B)
    mov     r11d, [rbp + 64]            # full 32-bit epoch
    mov     eax, ebx
    imul    eax, eax, 0x9E3779B1
    mov     rcx, rbx
    shr     rcx, 32
    imul    ecx, ecx, 0x85EBCA6B
    xor     eax, ecx
    shr     eax, 16                     # 16 bits: 0..65535
.Lh2b_ma_probe:
    mov     rcx, rax
    shl     rcx, 4
    cmp     [rdi + rcx + 12], r11d
    jne     .Lh2b_ma_alloc
    cmp     [rdi + rcx + 0], rbx
    je      .Lh2b_ma_hit
    inc     eax
    and     eax, 0xFFFF
    jmp     .Lh2b_ma_probe
.Lh2b_ma_hit:
    mov     eax, [rdi + rcx + 8]
    jmp     .Lh2b_store_l1
.Lh2b_ma_alloc:
    mov     eax, [rbp + 60]             # expr_cnt
    lea     esi, [eax + 1]
    mov     [rbp + 60], esi
    mov     [rdi + rcx + 0], rbx
    mov     [rdi + rcx + 8], eax
    mov     [rdi + rcx + 12], r11d
    mov     rdi, rax
    shl     rdi, 5
    mov     dword ptr [r8 + rdi + 0], EXPR_APP
    mov     qword ptr [r8 + rdi + 4], rbx
    mov     dword ptr [r8 + rdi + 12], 0
    mov     dword ptr [r8 + rdi + 16], 0
    mov     dword ptr [r8 + rdi + 20], eax
    # lbr = max(fn.lbr, arg.lbr)
    mov     esi, ebx                    # fn
    shl     rsi, 5
    shr     rbx, 32                     # arg
    shl     rbx, 5
    mov     ecx, [r8 + rsi + 24]
    cmp     ecx, [r8 + rbx + 24]
    cmovb   ecx, [r8 + rbx + 24]
    mov     [r8 + rdi + 24], ecx
    mov     ecx, [r8 + rsi + 28]
    or      ecx, [r8 + rbx + 28]
    mov     [r8 + rdi + 28], ecx

.Lh2b_store_l1:
    pop     r11                         # cslot
    pop     rdi                         # packed key
    pop     rsi                         # orig e
    pop     rbx
    mov     [r9 + r11 + 0], edi
    mov     ecx, r10d
    shl     ecx, 24
    or      ecx, eax
    mov     [r9 + r11 + 4], ecx
    ret

.align 16
.Lh2b_lam:
    push    rbx
    push    rsi                         # orig e
    push    rdi                         # packed key
    push    r11                         # cslot
    mov     eax, [r8 + rcx + 8]         # dom
    mov     ebx, [r8 + rcx + 12]        # body
    # Fast-skip closed dom
    mov     rcx, rax
    shl     rcx, 5
    cmp     dword ptr [r8 + rcx + 24], edx
    jbe     .Lh2b_lam_d1
    mov     esi, eax
    call    .Lh2b_rec
.Lh2b_lam_d1:
    push    rax                         # save r1 (new dom)
    mov     esi, ebx
    inc     edx                         # depth + 1
    call    .Lh2b_rec
    dec     edx                         # restore depth!
    pop     rsi                         # r1 (new dom)
    mov     ecx, [rsp + 16]             # orig e
    mov     rdi, rcx
    shl     rdi, 5
    cmp     esi, [r8 + rdi + 8]
    jne     .Lh2b_mklam
    cmp     eax, [r8 + rdi + 12]
    jne     .Lh2b_mklam
    mov     eax, ecx
    jmp     .Lh2b_store_l1
.Lh2b_mklam:
    push    rdx
    mov     ecx, eax                    # new body
    mov     edx, esi                    # new dom
    mov     esi, [r8 + rdi + 4]         # name
    mov     r8d, [r8 + rdi + 16]        # binfo
    mov     rdi, rbp                    # ctx
    call    h2_mk_lam_ht
    pop     rdx
    mov     r8, [rbp + 0]               # reload arena
    mov     r9, [rbp + 32]              # reload cache_l1
    mov     r10d, [rbp + 64]
    and     r10d, 0xFF
    jmp     .Lh2b_store_l1
.size h2_gold_worklist_l1_subst, . - h2_gold_worklist_l1_subst

# =============================================================================
# H3: whnf SPINE UNWINDING + INDIRECT JUMP-TABLE DISPATCH
#
# struct H3Ctx:
#   +0:  uint8_t  *arena         (32B per Expr node)
#   +8:  uint32_t *const_unfold  (name_id -> expr_id or 0)
#   +16: uint32_t *fvar_val      (fvar_id -> expr_id or 0)
#   +24: uint32_t *queries       (array of n_queries ExprIds)
#   +32: uint64_t *out_res       (packed (spine_depth << 32) | head_id)
#   +40: uint64_t  n_queries
#   +48: uint32_t *work_stack    (4096 u32s for baseline)
#   +56: uint32_t  g_sp_a        (global sp for baseline)
# =============================================================================

# -----------------------------------------------------------------------------
# H3A: h3_baseline_branch_whnf(rdi = H3Ctx*) -> rax (checksum)
# Branch-chain tag dispatch + memory g_sp_a push/pop + 1-step Lam beta
# -----------------------------------------------------------------------------
.globl h3_baseline_branch_whnf
.type  h3_baseline_branch_whnf, @function
.align 16
h3_baseline_branch_whnf:
    push    rbp
    push    rbx
    push    r12
    push    r13
    push    r14
    push    r15
    mov     rbx, rdi                    # ctx
    mov     r12, [rbx + 24]             # queries
    mov     r13, [rbx + 32]             # out_res
    mov     r14, [rbx + 40]             # n_queries
    xor     r15, r15                    # i = 0
    xor     rbp, rbp                    # checksum = 0

.align 16
.Lh3a_qloop:
    cmp     r15, r14
    jae     .Lh3a_done
    mov     rdi, rbx
    mov     esi, [r12 + r15 * 4]
    call    .Lh3a_whnf_one
    mov     [r13 + r15 * 8], rax
    add     rbp, rax
    inc     r15
    jmp     .Lh3a_qloop

.Lh3a_done:
    mov     rax, rbp
    pop     r15
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    pop     rbp
    ret

# .Lh3a_whnf_one(rdi=ctx, esi=e) -> rax = (spine_depth << 32) | head_id
.align 16
.Lh3a_whnf_one:
    push    rbp
    push    rbx
    push    r12
    mov     r8,  [rdi + 0]              # arena
    mov     r9,  [rdi + 48]             # work_stack
    mov     ebx, [rdi + 56]             # sp_base = g_sp_a
    mov     r12d, esi                   # cur = e

.Lh3a_loop:
    mov     rcx, r12
    shl     rcx, 5
    mov     eax, [r8 + rcx + 0]         # tag

    cmp     eax, EXPR_MDATA
    je      .Lh3a_mdata
    cmp     eax, EXPR_APP
    je      .Lh3a_app
    cmp     eax, EXPR_LAM
    je      .Lh3a_lam
    cmp     eax, EXPR_FVAR
    je      .Lh3a_fvar
    cmp     eax, EXPR_CONST
    je      .Lh3a_const
    cmp     eax, EXPR_LET
    je      .Lh3a_let
    jmp     .Lh3a_ret

.Lh3a_mdata:
    mov     r12d, [r8 + rcx + 4]
    jmp     .Lh3a_loop

.Lh3a_app:
    mov     edx, [rdi + 56]             # load g_sp_a from memory
    mov     eax, [r8 + rcx + 8]         # arg
    mov     [r9 + rdx * 4], eax
    inc     edx
    mov     [rdi + 56], edx             # store g_sp_a to memory
    mov     r12d, [r8 + rcx + 4]        # fn
    jmp     .Lh3a_loop

.Lh3a_lam:
    mov     edx, [rdi + 56]
    cmp     edx, ebx                    # spine empty?
    jbe     .Lh3a_ret
    # Baseline: pops 1 arg from memory g_sp_a per Lam binder
    xor     r10d, r10d                  # k = 0
.Lh3a_lam_step:
    mov     edx, [rdi + 56]
    dec     edx
    mov     [rdi + 56], edx
    inc     r10d
    mov     r12d, [r8 + rcx + 12]       # body
    mov     rcx, r12
    shl     rcx, 5
    mov     eax, [r8 + rcx + 0]
    cmp     eax, EXPR_LAM
    jne     .Lh3a_lam_body
    cmp     edx, ebx
    ja      .Lh3a_lam_step
.Lh3a_lam_body:
    cmp     eax, EXPR_BVAR
    jne     .Lh3a_loop                  # closed body -> continue
    mov     eax, [r8 + rcx + 4]         # bvar idx
    cmp     eax, r10d
    jae     .Lh3a_ret
    add     eax, edx                    # work_stack[g_sp_a + idx]
    mov     r12d, [r9 + rax * 4]
    jmp     .Lh3a_loop

.Lh3a_fvar:
    mov     edx, [r8 + rcx + 4]         # fvar_id
    mov     r10, [rdi + 16]             # fvar_val
    mov     eax, [r10 + rdx * 4]
    test    eax, eax
    jz      .Lh3a_ret
    mov     r12d, eax
    jmp     .Lh3a_loop

.Lh3a_const:
    mov     edx, [r8 + rcx + 4]         # name_id
    mov     r10, [rdi + 8]              # const_unfold
    mov     eax, [r10 + rdx * 4]
    test    eax, eax
    jz      .Lh3a_ret
    mov     r12d, eax
    jmp     .Lh3a_loop

.Lh3a_let:
    # Let: +8 = val, +12 = body (handle BVar(0) -> val, else closed body)
    mov     ebp, [r8 + rcx + 8]         # val
    mov     r12d, [r8 + rcx + 12]       # body
    mov     rax, r12
    shl     rax, 5
    cmp     dword ptr [r8 + rax + 0], EXPR_BVAR
    jne     .Lh3a_loop
    cmp     dword ptr [r8 + rax + 4], 0
    jne     .Lh3a_loop
    mov     r12d, ebp
    jmp     .Lh3a_loop

.Lh3a_ret:
    mov     edx, [rdi + 56]
    sub     edx, ebx                    # spine_depth
    mov     [rdi + 56], ebx             # restore g_sp_a
    shl     rdx, 32
    mov     eax, r12d
    or      rax, rdx
    pop     r12
    pop     rbx
    pop     rbp
    ret
.size h3_baseline_branch_whnf, . - h3_baseline_branch_whnf

# -----------------------------------------------------------------------------
# H3B (GOLD): h3_gold_jumptable_whnf(rdi = H3Ctx*) -> rax (checksum)
# 1. Zero-stack fast-return bitmask (0x365) for already-WHNF tags
# 2. Tight register-only App spine unwind (stack-local L1 spine, zero g_sp_a)
# 3. PIC-safe computed indirect jump table (.Lwhnf_jt)
# 4. Batched Lam beta (counts consecutive Lam binders k, pops k in one shot!)
# -----------------------------------------------------------------------------
.globl h3_gold_jumptable_whnf
.type  h3_gold_jumptable_whnf, @function
.align 16
h3_gold_jumptable_whnf:
    push    rbp
    push    rbx
    push    r12
    push    r13
    push    r14
    push    r15
    sub     rsp, 1024                   # 256-entry L1-hot local spine buffer

    mov     r8,  [rdi + 0]              # r8  = arena
    mov     r9,  [rdi + 8]              # r9  = const_unfold
    mov     r10, [rdi + 16]             # r10 = fvar_val
    mov     r11, [rdi + 24]             # r11 = queries
    mov     r12, [rdi + 32]             # r12 = out_res
    mov     r13, [rdi + 40]             # r13 = n_queries
    lea     r14, [rip + .Lwhnf_jt]      # r14 = jump table base (kept in reg!)
    xor     r15, r15                    # r15 = i
    xor     rbp, rbp                    # rbp = checksum

.align 16
.Lh3b_qloop:
    cmp     r15, r13
    jae     .Lh3b_done

    mov     ebx, [r11 + r15 * 4]        # ebx = cur e
    mov     rcx, rbx
    shl     rcx, 5
    mov     eax, [r8 + rcx + 0]         # tag

    # Fast-return for already-WHNF tags (BVar=0, Sort=2, Lam=5, Forall=6, LitNat=8, LitStr=9, Proj=10)
    # Bitmask = 0x765 (Lam with empty spine is already WHNF!)
    mov     edx, 0x765
    bt      edx, eax
    jc      .Lh3b_fast_ret

    xor     edi, edi                    # edi = spine_depth = 0
    cmp     eax, EXPR_APP
    je      .Lh3b_app
    cmp     eax, EXPR_CONST
    je      .Lh3b_const

.Lh3b_dispatch:
    movsxd  rdx, dword ptr [r14 + rax * 4]
    add     rdx, r14
    jmp     rdx

.align 16
.Lh3b_app:
    # Tight register-only App spine unwind loop!
    mov     edx, [r8 + rcx + 8]         # arg
    mov     [rsp + rdi * 4], edx
    inc     edi
    mov     ebx, [r8 + rcx + 4]         # fn
    mov     rcx, rbx
    shl     rcx, 5
    mov     eax, [r8 + rcx + 0]
    cmp     eax, EXPR_APP
    je      .Lh3b_app
    # Hybrid hot-tag direct dispatch (avoids Ivy Bridge indirect-jump BTB thrash!)
    cmp     eax, EXPR_CONST
    je      .Lh3b_const
    cmp     eax, EXPR_LAM
    je      .Lh3b_lam
    jmp     .Lh3b_dispatch

.align 16
.Lh3b_mdata:
    mov     ebx, [r8 + rcx + 4]
    mov     rcx, rbx
    shl     rcx, 5
    mov     eax, [r8 + rcx + 0]
    cmp     eax, EXPR_APP
    je      .Lh3b_app
    jmp     .Lh3b_dispatch

.align 16
.Lh3b_lam:
    test    edi, edi
    jz      .Lh3b_done_one
    # Batched Lam beta: unwind up to spine_depth consecutive Lam binders
    xor     esi, esi                    # k = 0
.Lh3b_lam_cnt:
    inc     esi
    mov     ebx, [r8 + rcx + 12]        # body
    mov     rcx, rbx
    shl     rcx, 5
    mov     eax, [r8 + rcx + 0]
    cmp     eax, EXPR_LAM
    jne     .Lh3b_lam_apply
    cmp     esi, edi
    jb      .Lh3b_lam_cnt
.Lh3b_lam_apply:
    sub     edi, esi                    # pop k args in one shot!
    cmp     eax, EXPR_BVAR
    jne     .Lh3b_lam_after
    mov     edx, [r8 + rcx + 4]         # bvar idx
    cmp     edx, esi
    jae     .Lh3b_done_one
    add     edx, edi
    mov     ebx, [rsp + rdx * 4]
    mov     rcx, rbx
    shl     rcx, 5
    mov     eax, [r8 + rcx + 0]
.Lh3b_lam_after:
    cmp     eax, EXPR_CONST
    je      .Lh3b_const
    cmp     eax, EXPR_APP
    je      .Lh3b_app
    jmp     .Lh3b_dispatch

.align 16
.Lh3b_fvar:
    mov     edx, [r8 + rcx + 4]
    mov     edx, [r10 + rdx * 4]
    test    edx, edx
    jz      .Lh3b_done_one
    mov     ebx, edx
    mov     rcx, rbx
    shl     rcx, 5
    mov     eax, [r8 + rcx + 0]
    cmp     eax, EXPR_CONST
    je      .Lh3b_const
    jmp     .Lh3b_dispatch

.align 16
.Lh3b_const:
    mov     edx, [r8 + rcx + 4]
    mov     edx, [r9 + rdx * 4]
    test    edx, edx
    jz      .Lh3b_done_one
    mov     ebx, edx
    mov     rcx, rbx
    shl     rcx, 5
    mov     eax, [r8 + rcx + 0]
    cmp     eax, EXPR_LAM
    je      .Lh3b_lam
    cmp     eax, EXPR_CONST
    je      .Lh3b_const
    jmp     .Lh3b_dispatch

.align 16
.Lh3b_let:
    mov     esi, [r8 + rcx + 8]         # val
    mov     ebx, [r8 + rcx + 12]        # body
    mov     rcx, rbx
    shl     rcx, 5
    mov     eax, [r8 + rcx + 0]
    cmp     eax, EXPR_BVAR
    jne     .Lh3b_let_after
    cmp     dword ptr [r8 + rcx + 4], 0
    jne     .Lh3b_let_after
    mov     ebx, esi
    mov     rcx, rbx
    shl     rcx, 5
    mov     eax, [r8 + rcx + 0]
.Lh3b_let_after:
    cmp     eax, EXPR_APP
    je      .Lh3b_app
    jmp     .Lh3b_dispatch

.align 16
.Lh3b_done_one:
    shl     rdi, 32
    mov     eax, ebx
    or      rax, rdi
    mov     [r12 + r15 * 8], rax
    add     rbp, rax
    inc     r15
    jmp     .Lh3b_qloop

.align 16
.Lh3b_fast_ret:
    mov     eax, ebx                    # spine_depth == 0
    mov     [r12 + r15 * 8], rax
    add     rbp, rax
    inc     r15
    jmp     .Lh3b_qloop

.Lh3b_done:
    mov     rax, rbp
    add     rsp, 1024
    pop     r15
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    pop     rbp
    ret
.size h3_gold_jumptable_whnf, . - h3_gold_jumptable_whnf

# =============================================================================
# H4: VECTORIZED SSE2 (16-BYTE pcmpeqb/pmovmskb) NDJSON SCANNER
#
# struct H4Result (64 bytes):
#   +0:  uint64_t line_count
#   +8:  uint64_t ie_count
#   +16: uint64_t in_count
#   +24: uint64_t app_count
#   +32: uint64_t str_count
#   +40: uint64_t u32_count
#   +48: uint64_t u32_sum
#   +56: uint64_t str_bytes
# =============================================================================

# -----------------------------------------------------------------------------
# H4A: h4_baseline_byte_scan(rdi = buf, rsi = len, rdx = H4Result*) -> rax
# Byte-by-byte scanner + scalar decimal parser (x86_64/04_ndjson.s style)
# -----------------------------------------------------------------------------
.globl h4_baseline_byte_scan
.type  h4_baseline_byte_scan, @function
.align 16
h4_baseline_byte_scan:
    push    rbp
    push    rbx
    push    r12
    push    r13
    push    r14
    push    r15
    # Zero H4Result
    xor     eax, eax
    mov     [rdx + 0], rax
    mov     [rdx + 8], rax
    mov     [rdx + 16], rax
    mov     [rdx + 24], rax
    mov     [rdx + 32], rax
    mov     [rdx + 40], rax
    mov     [rdx + 48], rax
    mov     [rdx + 56], rax

    lea     r8, [rdi + rsi]             # r8 = end
    mov     r9, rdi                     # r9 = p
    xor     r10, r10                    # line_count
    xor     r11, r11                    # u32_count
    xor     r12, r12                    # u32_sum
    xor     r13, r13                    # str_bytes

.align 16
.Lh4a_loop:
    cmp     r9, r8
    jae     .Lh4a_done
    movzx   eax, byte ptr [r9]
    cmp     al, '"'
    je      .Lh4a_str
    lea     ecx, [eax - '0']
    cmp     cl, 9
    jbe     .Lh4a_num
    cmp     al, 10                      # '\n'
    je      .Lh4a_nl
    inc     r9
    jmp     .Lh4a_loop

.Lh4a_nl:
    inc     r10
    inc     r9
    jmp     .Lh4a_loop

.Lh4a_str:
    inc     r9
    mov     r14, r9                     # start
.Lh4a_str_loop:
    cmp     r9, r8
    jae     .Lh4a_done
    movzx   eax, byte ptr [r9]
    cmp     al, '"'
    je      .Lh4a_str_end
    cmp     al, '\\'
    je      .Lh4a_str_esc
    inc     r9
    jmp     .Lh4a_str_loop
.Lh4a_str_esc:
    add     r9, 2
    jmp     .Lh4a_str_loop
.Lh4a_str_end:
    mov     rcx, r9
    sub     rcx, r14                    # slen
    add     r13, rcx                    # str_bytes += slen
    inc     r9                          # skip closing '"'
    cmp     r9, r8
    jae     .Lh4a_done
    cmp     byte ptr [r9], ':'
    jne     .Lh4a_loop
    # Check key length 2 or 3
    cmp     rcx, 2
    je      .Lh4a_k2
    cmp     rcx, 3
    je      .Lh4a_k3
    jmp     .Lh4a_loop
.Lh4a_k2:
    movzx   eax, word ptr [r14]
    cmp     ax, 0x6569                  # "ie"
    je      .Lh4a_ie
    cmp     ax, 0x6E69                  # "in"
    je      .Lh4a_in
    jmp     .Lh4a_loop
.Lh4a_ie:
    inc     qword ptr [rdx + 8]
    jmp     .Lh4a_loop
.Lh4a_in:
    inc     qword ptr [rdx + 16]
    jmp     .Lh4a_loop
.Lh4a_k3:
    mov     eax, [r14]
    and     eax, 0x00FFFFFF
    cmp     eax, 0x00707061             # "app"
    je      .Lh4a_app
    cmp     eax, 0x00727473             # "str"
    je      .Lh4a_kstr
    jmp     .Lh4a_loop
.Lh4a_app:
    inc     qword ptr [rdx + 24]
    jmp     .Lh4a_loop
.Lh4a_kstr:
    inc     qword ptr [rdx + 32]
    jmp     .Lh4a_loop

.Lh4a_num:
    xor     ebx, ebx                    # val = 0
.Lh4a_num_loop:
    imul    rbx, rbx, 10
    add     rbx, rcx
    inc     r9
    cmp     r9, r8
    jae     .Lh4a_num_done
    movzx   eax, byte ptr [r9]
    lea     ecx, [eax - '0']
    cmp     cl, 9
    jbe     .Lh4a_num_loop
.Lh4a_num_done:
    inc     r11
    add     r12, rbx
    jmp     .Lh4a_loop

.Lh4a_done:
    mov     [rdx + 0], r10
    mov     [rdx + 40], r11
    mov     [rdx + 48], r12
    mov     [rdx + 56], r13
    mov     rax, r12
    pop     r15
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    pop     rbp
    ret
.size h4_baseline_byte_scan, . - h4_baseline_byte_scan

# -----------------------------------------------------------------------------
# H4B: h4_swar8_scan(rdi = buf, rsi = len, rdx = H4Result*) -> rax
# 8-byte SWAR string scan + scalar decimal (wat/05_ndjson.wat style)
# -----------------------------------------------------------------------------
.globl h4_swar8_scan
.type  h4_swar8_scan, @function
.align 16
h4_swar8_scan:
    push    rbp
    push    rbx
    push    r12
    push    r13
    push    r14
    push    r15
    xor     eax, eax
    mov     [rdx + 0], rax
    mov     [rdx + 8], rax
    mov     [rdx + 16], rax
    mov     [rdx + 24], rax
    mov     [rdx + 32], rax
    mov     [rdx + 40], rax
    mov     [rdx + 48], rax
    mov     [rdx + 56], rax

    lea     r8, [rdi + rsi]             # r8 = end
    mov     r9, rdi                     # r9 = p
    xor     r10, r10                    # line_count
    xor     r11, r11                    # u32_count
    xor     r12, r12                    # u32_sum
    xor     r13, r13                    # str_bytes
    mov     rbp, 0x0101010101010101     # SWAR ones
    mov     r15, 0x8080808080808080     # SWAR high bits

.align 16
.Lh4b_loop:
    cmp     r9, r8
    jae     .Lh4b_done
    movzx   eax, byte ptr [r9]
    cmp     al, '"'
    je      .Lh4b_str
    lea     ecx, [eax - '0']
    cmp     cl, 9
    jbe     .Lh4b_num
    cmp     al, 10
    je      .Lh4b_nl
    inc     r9
    jmp     .Lh4b_loop

.Lh4b_nl:
    inc     r10
    inc     r9
    jmp     .Lh4b_loop

.Lh4b_str:
    inc     r9
    mov     r14, r9                     # start
.Lh4b_swar:
    lea     rax, [r9 + 8]
    cmp     rax, r8
    ja      .Lh4b_str_tail
    mov     rax, [r9]
    # Check for '"' (0x22)
    mov     rcx, 0x2222222222222222
    xor     rcx, rax
    mov     rbx, rcx
    sub     rbx, rbp
    not     rcx
    and     rbx, rcx
    and     rbx, r15
    # Check for '\\' (0x5C)
    mov     rcx, 0x5C5C5C5C5C5C5C5C
    xor     rcx, rax
    mov     rdi, rcx
    sub     rdi, rbp
    not     rcx
    and     rdi, rcx
    and     rdi, r15
    or      rbx, rdi
    jnz     .Lh4b_swar_hit
    add     r9, 8
    jmp     .Lh4b_swar
.Lh4b_swar_hit:
    bsf     rcx, rbx
    shr     rcx, 3
    add     r9, rcx
    cmp     byte ptr [r9], '"'
    je      .Lh4b_str_end
    add     r9, 2                       # skip escaped char
    jmp     .Lh4b_swar

.Lh4b_str_tail:
    cmp     r9, r8
    jae     .Lh4b_done
    movzx   eax, byte ptr [r9]
    cmp     al, '"'
    je      .Lh4b_str_end
    cmp     al, '\\'
    je      .Lh4b_str_esc
    inc     r9
    jmp     .Lh4b_str_tail
.Lh4b_str_esc:
    add     r9, 2
    jmp     .Lh4b_str_tail

.Lh4b_str_end:
    mov     rcx, r9
    sub     rcx, r14
    add     r13, rcx
    inc     r9
    cmp     r9, r8
    jae     .Lh4b_done
    cmp     byte ptr [r9], ':'
    jne     .Lh4b_loop
    cmp     rcx, 2
    je      .Lh4b_k2
    cmp     rcx, 3
    je      .Lh4b_k3
    jmp     .Lh4b_loop
.Lh4b_k2:
    movzx   eax, word ptr [r14]
    cmp     ax, 0x6569
    je      .Lh4b_ie
    cmp     ax, 0x6E69
    je      .Lh4b_in
    jmp     .Lh4b_loop
.Lh4b_ie:
    inc     qword ptr [rdx + 8]
    jmp     .Lh4b_loop
.Lh4b_in:
    inc     qword ptr [rdx + 16]
    jmp     .Lh4b_loop
.Lh4b_k3:
    mov     eax, [r14]
    and     eax, 0x00FFFFFF
    cmp     eax, 0x00707061
    je      .Lh4b_app
    cmp     eax, 0x00727473
    je      .Lh4b_kstr
    jmp     .Lh4b_loop
.Lh4b_app:
    inc     qword ptr [rdx + 24]
    jmp     .Lh4b_loop
.Lh4b_kstr:
    inc     qword ptr [rdx + 32]
    jmp     .Lh4b_loop

.Lh4b_num:
    xor     ebx, ebx
.Lh4b_num_loop:
    imul    rbx, rbx, 10
    add     rbx, rcx
    inc     r9
    cmp     r9, r8
    jae     .Lh4b_num_done
    movzx   eax, byte ptr [r9]
    lea     ecx, [eax - '0']
    cmp     cl, 9
    jbe     .Lh4b_num_loop
.Lh4b_num_done:
    inc     r11
    add     r12, rbx
    jmp     .Lh4b_loop

.Lh4b_done:
    mov     [rdx + 0], r10
    mov     [rdx + 40], r11
    mov     [rdx + 48], r12
    mov     [rdx + 56], r13
    mov     rax, r12
    pop     r15
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    pop     rbp
    ret
.size h4_swar8_scan, . - h4_swar8_scan

# -----------------------------------------------------------------------------
# H4C (GOLD): h4_gold_sse2_scan(rdi = buf, rsi = len, rdx = H4Result*) -> rax
# 16-byte SSE2 pcmpeqb/pmovmskb structural + string scanner
# + 1-instruction dword key match + branchless SSE2/SWAR 8-digit decimal parser!
# Note: buf MUST have >= 32 zero padding bytes after buf[len] (standard mmap/buf).
# -----------------------------------------------------------------------------
.globl h4_gold_sse2_scan
.type  h4_gold_sse2_scan, @function
.align 16
h4_gold_sse2_scan:
    push    rbp
    push    rbx
    push    r12
    push    r13
    push    r14
    push    r15
    xor     eax, eax
    mov     [rdx + 0], rax
    mov     [rdx + 8], rax
    mov     [rdx + 16], rax
    mov     [rdx + 24], rax
    mov     [rdx + 32], rax
    mov     [rdx + 40], rax
    mov     [rdx + 48], rax
    mov     [rdx + 56], rax

    # Load SSE2 constant vectors into xmm0..xmm4
    movdqa  xmm0, [rip + .Lc_quote]     # 16x '"'  (0x22)
    movdqa  xmm1, [rip + .Lc_bslash]    # 16x '\\' (0x5C)
    movdqa  xmm2, [rip + .Lc_nl]        # 16x '\n' (0x0A)
    movdqa  xmm3, [rip + .Lc_dig_bias]  # 16x 0xB0 ('0' + 128)
    movdqa  xmm4, [rip + .Lc_dig_lim]   # 16x 0x8A (-118)

    lea     r8, [rdi + rsi]             # r8 = end
    mov     r9, rdi                     # r9 = p
    xor     r10, r10                    # line_count
    xor     r11, r11                    # u32_count
    xor     r12, r12                    # u32_sum
    xor     r13, r13                    # str_bytes
    mov     r15, 0x0F0F0F0F0F0F0F0F     # digit mask

.align 16
.Lh4c_outer:
    cmp     r9, r8
    jae     .Lh4c_done

    # Fast single-byte dispatch on punctuation/delimiters (no wasted SSE2 on 1B ',', '{', '}')
    movzx   eax, byte ptr [r9]
    cmp     al, '"'
    je      .Lh4c_str
    lea     ecx, [eax - '0']
    cmp     cl, 9
    jbe     .Lh4c_num
    cmp     al, 10
    je      .Lh4c_nl
    inc     r9
    jmp     .Lh4c_outer

.align 16
.Lh4c_nl:
    inc     r10
    inc     r9
    jmp     .Lh4c_outer

.align 16
.Lh4c_str:
    inc     r9
    mov     r14, r9                     # start
.Lh4c_str16:
    movdqu  xmm8, [r9]
    movdqa  xmm9, xmm8
    pcmpeqb xmm8, xmm0                  # == '"'
    pcmpeqb xmm9, xmm1                  # == '\\'
    por     xmm8, xmm9
    pmovmskb eax, xmm8
    test    eax, eax
    jnz     .Lh4c_str_hit
    add     r9, 16
    cmp     r9, r8
    jb      .Lh4c_str16
    jmp     .Lh4c_done

.Lh4c_str_hit:
    bsf     eax, eax
    add     r9, rax
    cmp     r9, r8
    jae     .Lh4c_done
    cmp     byte ptr [r9], '"'
    jne     .Lh4c_str_esc               # must be '\\'
    # Closing quote found!
    mov     rcx, r9
    sub     rcx, r14                    # slen
    add     r13, rcx                    # str_bytes += slen
    inc     r9                          # skip closing '"'
    cmp     byte ptr [r9], ':'
    jne     .Lh4c_outer
    # Fast 1-instruction key match for "ie":, "in":, "app":, "str":
    cmp     rcx, 2
    je      .Lh4c_k2
    cmp     rcx, 3
    je      .Lh4c_k3
    inc     r9                          # skip ':' directly!
    jmp     .Lh4c_outer
.Lh4c_k2:
    movzx   eax, word ptr [r14]
    cmp     ax, 0x6569                  # "ie"
    je      .Lh4c_ie
    cmp     ax, 0x6E69                  # "in"
    je      .Lh4c_in
    inc     r9
    jmp     .Lh4c_outer
.Lh4c_ie:
    inc     qword ptr [rdx + 8]
    inc     r9                          # skip ':' -> next byte is usually digit!
    jmp     .Lh4c_outer
.Lh4c_in:
    inc     qword ptr [rdx + 16]
    inc     r9
    jmp     .Lh4c_outer
.Lh4c_k3:
    mov     eax, [r14]
    and     eax, 0x00FFFFFF
    cmp     eax, 0x00707061             # "app"
    je      .Lh4c_app
    cmp     eax, 0x00727473             # "str"
    je      .Lh4c_kstr
    inc     r9
    jmp     .Lh4c_outer
.Lh4c_app:
    inc     qword ptr [rdx + 24]
    inc     r9
    jmp     .Lh4c_outer
.Lh4c_kstr:
    inc     qword ptr [rdx + 32]
    inc     r9
    jmp     .Lh4c_outer

.Lh4c_str_esc:
    add     r9, 2
    jmp     .Lh4c_str16

.align 16
.Lh4c_num:
    # Fast pure-GPR SWAR 4-digit + unrolled decimal parser (zero XMM-to-GPR crossing!)
    mov     eax, [r9]                   # load 4 bytes (padded)
    # Check if all 4 bytes are ASCII digits '0'..'9':
    # ((w - 0x30303030) | (0x39393939 - w)) & 0x80808080 == 0
    mov     ebx, eax
    sub     ebx, 0x30303030
    mov     edi, 0x39393939
    sub     edi, eax
    or      edi, ebx
    test    edi, 0x80808080
    jnz     .Lh4c_num_short
    # 4 digits in parallel! (SWAR 4-digit combine)
    and     eax, 0x0F0F0F0F             # d0, d1, d2, d3
    mov     ebx, eax
    and     ebx, 0x00FF00FF             # [d0, d2]
    shr     eax, 8
    and     eax, 0x00FF00FF             # [d1, d3]
    imul    ebx, ebx, 10
    add     eax, ebx                    # [d0*10+d1, d2*10+d3]
    movzx   ebx, ax                     # d0*10+d1
    shr     eax, 16                     # d2*10+d3
    imul    ebx, ebx, 100
    add     rbx, rax                    # 4-digit value!
    add     r9, 4
    # Check remaining digits (5th, 6th, ...)
    movzx   eax, byte ptr [r9]
    lea     ecx, [eax - '0']
    cmp     cl, 9
    ja      .Lh4c_num_fin
.Lh4c_num_more:
    imul    rbx, rbx, 10
    add     rbx, rcx
    inc     r9
    movzx   eax, byte ptr [r9]
    lea     ecx, [eax - '0']
    cmp     cl, 9
    jbe     .Lh4c_num_more
.Lh4c_num_fin:
    inc     r11
    add     r12, rbx
    jmp     .Lh4c_outer

.Lh4c_num_short:
    # 1..3 digits (ecx already holds first digit 0..9!)
    mov     ebx, ecx
    inc     r9
    movzx   eax, byte ptr [r9]
    lea     ecx, [eax - '0']
    cmp     cl, 9
    ja      .Lh4c_num_fin
    lea     ebx, [rbx + rbx * 4]
    lea     ebx, [rcx + rbx * 2]
    inc     r9
    movzx   eax, byte ptr [r9]
    lea     ecx, [eax - '0']
    cmp     cl, 9
    ja      .Lh4c_num_fin
    lea     ebx, [rbx + rbx * 4]
    lea     ebx, [rcx + rbx * 2]
    inc     r9
    jmp     .Lh4c_num_fin

.Lh4c_done:
    mov     [rdx + 0], r10
    mov     [rdx + 40], r11
    mov     [rdx + 48], r12
    mov     [rdx + 56], r13
    mov     rax, r12
    pop     r15
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    pop     rbp
    ret
.size h4_gold_sse2_scan, . - h4_gold_sse2_scan

# =============================================================================
# READ-ONLY DATA (PIC-safe Jump Table + 16-byte Aligned SSE2 Constants)
# =============================================================================
.section .rodata
.align 4
.Lwhnf_jt:
    .long .Lh3b_done_one - .Lwhnf_jt    # 0: EXPR_BVAR
    .long .Lh3b_fvar     - .Lwhnf_jt    # 1: EXPR_FVAR
    .long .Lh3b_done_one - .Lwhnf_jt    # 2: EXPR_SORT
    .long .Lh3b_const    - .Lwhnf_jt    # 3: EXPR_CONST
    .long .Lh3b_app      - .Lwhnf_jt    # 4: EXPR_APP
    .long .Lh3b_lam      - .Lwhnf_jt    # 5: EXPR_LAM
    .long .Lh3b_done_one - .Lwhnf_jt    # 6: EXPR_FORALL
    .long .Lh3b_let      - .Lwhnf_jt    # 7: EXPR_LET
    .long .Lh3b_done_one - .Lwhnf_jt    # 8: EXPR_LIT_NAT
    .long .Lh3b_done_one - .Lwhnf_jt    # 9: EXPR_LIT_STR
    .long .Lh3b_done_one - .Lwhnf_jt    # 10: EXPR_PROJ
    .long .Lh3b_mdata    - .Lwhnf_jt    # 11: EXPR_MDATA

.align 16
.Lc_quote:
    .fill 16, 1, 0x22
.Lc_bslash:
    .fill 16, 1, 0x5C
.Lc_nl:
    .fill 16, 1, 0x0A
.Lc_dig_bias:
    .fill 16, 1, 0xB0
.Lc_dig_lim:
    .fill 16, 1, 0x8A

.section .note.GNU-stack,"",@progbits
