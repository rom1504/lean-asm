.intel_syntax noprefix

# =============================================================================
# gold_lab4.s — Wave 18 Track 6: Hand-Written x86_64 Assembly Opportunity Lab 4
#
# Standalone zero-libc Linux x86_64 microbenchmark suite targeting 1.5–2.0+ GB
# Mathlib hot paths and pure x86_64 kernel (`lean-asm-x86`) performance gaps.
#
# Target ISA: Baseline x86_64 + SSE2 + SSSE3 + SSE4.1 + SSE4.2 + ERMS
#             (100% Ivy Bridge Xeon E3-1245 V2 safe; NO AVX2, NO BMI1/BMI2).
#
# Build & Run:
#   as -o /tmp/gold_lab4.o x86_64/gold_lab4.s
#   ld -o /tmp/gold_lab4 /tmp/gold_lab4.o
#   /tmp/gold_lab4
#
# Experiments:
#   Exp A1: NDJSON Structural Scanner — 16B SSE2 vs 32B 2x-Unrolled SSE2
#   Exp A2: Decimal u32 Parser — Scalar loop vs SWAR 8-digit vs SSSE3 pmaddubsw
#   Exp B:  256 MiB (64M-slot) EXPR_HT Probe & Insert — Scalar vs 4-way/8-way prefetcht0
#   Exp C:  512 KiB 2-way APP_CACHE — Branchy vs Branchless cmov vs SSE2 + SSE4.2 crc32
#   Exp D:  32 MiB & 512 KiB Table Reset — rep stosq vs ERMS rep stosb vs SSE2 vs movntdq vs O(1) epoch
#   Exp E:  Explicit-Stack WHNF/Expr Dispatch — Mem-spilled switch vs Reg-pinned JT vs Fast-path peeled
# =============================================================================

.equ SYS_WRITE,         1
.equ SYS_MMAP,          9
.equ SYS_MUNMAP,        11
.equ SYS_EXIT,          60
.equ SYS_CLOCK_GETTIME, 228
.equ CLOCK_MONOTONIC,   1

.equ PROT_RW,           3               # PROT_READ | PROT_WRITE
.equ MAP_PRIV_ANON,     0x22            # MAP_PRIVATE | MAP_ANONYMOUS

.equ NUM_RUNS,          5               # Timed iterations per benchmark (report median & best)

# Exp A sizes
.equ EXP_A1_SIZE,       33554432        # 32 MiB NDJSON buffer
.equ EXP_A2_COUNT,      4000000         # 4M decimal integers (1..8 digits)
.equ EXP_A2_BUF_SIZE,   40000000        # ~40 MB ASCII buffer

# Exp B sizes
.equ EXP_B_SLOTS,       67108864        # 64M u32 slots = 256 MiB (32x 8 MiB L3!)
.equ EXP_B_MASK,        67108863
.equ EXP_B_BYTES,       268435456       # 256 MiB
.equ EXP_B_POP,         16000000        # 16M populated entries (25% load, 100% pages touched)
.equ EXP_B_QUERIES,     2000000         # 2M queries per run (50% hit / 50% miss)
.equ EXP_B_INSERTS,     2000000         # 2M fresh inserts per run

# Exp C sizes
.equ EXP_C_SETS,        16384           # 16,384 sets x 2 ways x 16B = 512 KiB (matches APP_CACHE)
.equ EXP_C_SET_MASK,    16383
.equ EXP_C_BYTES,       524288          # 512 KiB
.equ EXP_C_QUERIES,     4000000         # 4M queries per run (40% w0 / 35% w1 / 25% miss)

# Exp D sizes
.equ EXP_D_BIG_BYTES,   33554432        # 32 MiB (4x L3)
.equ EXP_D_SML_BYTES,   524288          # 512 KiB (L2/L3 resident)
.equ EXP_D_SML_REPS,    64              # 64 x 512 KiB = 32 MiB total work
.equ EXP_D_LOOKUPS,     4000000         # 4M lookups for epoch overhead measurement

# Exp E sizes
.equ EXP_E_NODES,       262144          # 256K Expr nodes x 32B = 8 MiB
.equ EXP_E_STEPS,       4000000         # 4M dispatched nodes per run

.section .rodata
.align 16
c_nl_16:        .fill 16, 1, 0x0A       # '\n'
c_qt_16:        .fill 16, 1, 0x22       # '"'
c_col_16:       .fill 16, 1, 0x3A       # ':'
c_zero_16:      .fill 16, 1, 0x30       # '0'
c_nine_16:      .fill 16, 1, 0x09       # 9 (for signed >9 check after sub '0')
c_sub7f_16:     .fill 16, 1, 0x80       # bias for unsigned compare via signed pcmpgtb
c_bias_9_16:    .fill 16, 1, 0x89       # -128 + 9 = 0x89
c_mul_10_1:     .byte 10, 1, 10, 1, 10, 1, 10, 1, 0, 0, 0, 0, 0, 0, 0, 0
c_mul_100_1:    .word 100, 1, 100, 1, 0, 0, 0, 0

# pshufb shift-right-in-big-endian (shift-left in memory) LUT for n=0..8 digits
# Places input bytes [0..n-1] into output lanes [8-n..7], zeros elsewhere (0x80).
.align 16
c_shuf_lut:
    .byte 0x80,0x80,0x80,0x80,0x80,0x80,0x80,0x80, 0x80,0x80,0x80,0x80,0x80,0x80,0x80,0x80 # n=0
    .byte 0x80,0x80,0x80,0x80,0x80,0x80,0x80,0x00, 0x80,0x80,0x80,0x80,0x80,0x80,0x80,0x80 # n=1
    .byte 0x80,0x80,0x80,0x80,0x80,0x80,0x00,0x01, 0x80,0x80,0x80,0x80,0x80,0x80,0x80,0x80 # n=2
    .byte 0x80,0x80,0x80,0x80,0x80,0x00,0x01,0x02, 0x80,0x80,0x80,0x80,0x80,0x80,0x80,0x80 # n=3
    .byte 0x80,0x80,0x80,0x80,0x00,0x01,0x02,0x03, 0x80,0x80,0x80,0x80,0x80,0x80,0x80,0x80 # n=4
    .byte 0x80,0x80,0x80,0x00,0x01,0x02,0x03,0x04, 0x80,0x80,0x80,0x80,0x80,0x80,0x80,0x80 # n=5
    .byte 0x80,0x80,0x00,0x01,0x02,0x03,0x04,0x05, 0x80,0x80,0x80,0x80,0x80,0x80,0x80,0x80 # n=6
    .byte 0x80,0x00,0x01,0x02,0x03,0x04,0x05,0x06, 0x80,0x80,0x80,0x80,0x80,0x80,0x80,0x80 # n=7
    .byte 0x00,0x01,0x02,0x03,0x04,0x05,0x06,0x07, 0x80,0x80,0x80,0x80,0x80,0x80,0x80,0x80 # n=8

# Sample NDJSON line template (64 bytes, realistic lean4export app line)
s_ndjson_tmpl:
    .ascii "{\"app\":{\"arg\":24183921,\"fn\":24183920},\"ie\":24183922}\n{\"bvar\":0}\n"

# Strings for clean output
s_banner:
    .ascii "===========================================================================\n"
    .ascii " Wave 18 Track 6 — Hand-Written x86_64 Assembly Opportunity Lab (Round 4)\n"
    .ascii " Standalone zero-libc ELF | ISA: SSE2/SSSE3/SSE4.2/ERMS (Ivy Bridge native)\n"
    .ascii "===========================================================================\n\n"
s_exp_a1:   .ascii "[Exp A1] NDJSON Structural Scanner (32 MiB buffer, median of 5 runs)\n"
s_exp_a2:   .ascii "\n[Exp A2] Decimal u32 Parser (4M integers, 1..8 digits, median of 5 runs)\n"
s_exp_b:    .ascii "\n[Exp B]  256 MiB (64M-slot) EXPR_HT Probe & Insert (32x L3, median of 5 runs)\n"
s_exp_c:    .ascii "\n[Exp C]  512 KiB 2-Way APP_CACHE Lookup (4M queries, median of 5 runs)\n"
s_exp_d:    .ascii "\n[Exp D]  Table Reset: 32 MiB & 512 KiB Zeroing vs O(1) Epoch (median of 5 runs)\n"
s_exp_e:    .ascii "\n[Exp E]  Explicit-Stack WHNF/Expr Dispatch Loop (4M nodes, median of 5 runs)\n"

s_a1_sse16: .ascii "  A1.1  16B SSE2 (baseline)         : "
s_a1_sse32: .ascii "  A1.2  32B 2x-Unrolled SSE2        : "

s_a2_scal:  .ascii "  A2.1  Scalar PARSE_U32 loop       : "
s_a2_swar:  .ascii "  A2.2  Fused SWAR 8-digit          : "
s_a2_ssse3: .ascii "  A2.3  SSSE3 pmaddubsw+pmaddwd     : "

s_b_p_scal: .ascii "  B.1   Probe Scalar (1-way)        : "
s_b_p_pf4:  .ascii "  B.2   Probe Batched 4-way pf0     : "
s_b_p_pf8:  .ascii "  B.3   Probe Batched 8-way pf0     : "
s_b_i_scal: .ascii "  B.4   Insert Scalar (1-way)       : "
s_b_i_pf8:  .ascii "  B.5   Insert Batched 8-way pf0    : "

s_c_mur:    .ascii "  C.1   Branchy 2-way + Murmur3     : "
s_c_fib:    .ascii "  C.2   Branchy 2-way + Fib64       : "
s_c_cmov:   .ascii "  C.3   Branchless cmov + Fib64     : "
s_c_crc:    .ascii "  C.4   Branchless cmov + CRC32     : "
s_c_simd:   .ascii "  C.5   SSE2 2-way + CRC32          : "

s_d_stosq:  .ascii "  D.1   32 MiB rep stosq            : "
s_d_stosb:  .ascii "  D.2   32 MiB ERMS rep stosb       : "
s_d_sse:    .ascii "  D.3   32 MiB SSE2 movdqa (64B)    : "
s_d_nt:     .ascii "  D.4   32 MiB SSE2 movntdq (64B)   : "
s_d_s_stq:  .ascii "  D.5   512 KiB rep stosq (x64)     : "
s_d_s_stb:  .ascii "  D.6   512 KiB ERMS rep stosb(x64) : "
s_d_s_sse:  .ascii "  D.7   512 KiB SSE2 movdqa (x64)   : "
s_d_s_nt:   .ascii "  D.8   512 KiB SSE2 movntdq (x64)  : "
s_d_ep_no:  .ascii "  D.9   4M lookups (no epoch check) : "
s_d_ep_yes: .ascii "  D.10  4M lookups (with epoch chk) : "

s_e_mem:    .ascii "  E.1   Mem-spilled switch (wasm2c) : "
s_e_reg:    .ascii "  E.2   Reg-pinned central JT       : "
s_e_peel:   .ascii "  E.3   Reg-pinned peeled+threaded  : "

s_ms:       .ascii " ms | "
s_nsop:     .ascii " ns/op | "
s_gibs:     .ascii " GiB/s | "
s_x:        .ascii "x"
s_chk_ok:   .ascii " | PASS\n"
s_chk_fail: .ascii " | FAIL (CHECKSUM MISMATCH!)\n"
s_done:     .ascii "\nAll Lab 4 experiments completed with 100% checksum verification PASS.\n"

.section .bss
.align 16
g_times:        .space 64               # 8 x u64 run times (ns)
g_print_buf:    .space 256
g_e_sp:         .quad 0                 # memory-resident stack pointer for Exp E.1
g_e_arena_ptr:  .quad 0                 # memory-resident arena base for Exp E.1
g_e_stack_ptr:  .quad 0                 # memory-resident stack base for Exp E.1
g_rng_state:    .quad 0
g_last_chk:     .quad 0                 # checksum saved safely across syscalls

.section .text

# =============================================================================
# Utility: now_ns() -> rax (CLOCK_MONOTONIC nanoseconds)
# =============================================================================
.align 16
now_ns:
    sub     rsp, 24
    mov     eax, SYS_CLOCK_GETTIME
    mov     edi, CLOCK_MONOTONIC
    mov     rsi, rsp
    syscall
    mov     rax, [rsp]
    imul    rax, rax, 1000000000
    add     rax, [rsp + 8]
    add     rsp, 24
    ret

# =============================================================================
# Utility: alloc_mem(rdi = size_bytes) -> rax (pointer)
# =============================================================================
.align 16
alloc_mem:
    mov     rsi, rdi
    xor     edi, edi
    mov     edx, PROT_RW
    mov     r10d, MAP_PRIV_ANON
    mov     r8, -1
    xor     r9d, r9d
    mov     eax, SYS_MMAP
    syscall
    cmp     rax, -4096
    jae     .Loom_exit
    ret
.Loom_exit:
    mov     edi, 2
    mov     eax, SYS_EXIT
    syscall

# =============================================================================
# Utility: free_mem(rdi = ptr, rsi = size_bytes)
# =============================================================================
.align 16
free_mem:
    mov     eax, SYS_MUNMAP
    syscall
    ret

# =============================================================================
# Utility: write_str(rdi = ptr, rsi = len)
# =============================================================================
.align 16
write_str:
    mov     rdx, rsi
    mov     rsi, rdi
    mov     edi, 1
    mov     eax, SYS_WRITE
    syscall
    ret

# Write null-less string via macro
.macro PRINT_LIT lbl, len
    lea     rdi, [rip + \lbl]
    mov     rsi, \len
    call    write_str
.endm

# =============================================================================
# Utility: print_fixed2(rdi = value_x100) — prints "XXXX.XX"
# =============================================================================
.align 16
print_fixed2:
    push    rbx
    push    r12
    mov     rax, rdi
    xor     edx, edx
    mov     rcx, 100
    div     rcx                         # rax = int part, rdx = frac (0..99)
    mov     r12, rdx                    # save frac
    lea     rbx, [rip + g_print_buf + 64]
    mov     byte ptr [rbx], 0
    # frac digits
    mov     rax, r12
    xor     edx, edx
    mov     rcx, 10
    div     rcx
    add     dl, '0'
    dec     rbx
    mov     [rbx], dl
    add     al, '0'
    dec     rbx
    mov     [rbx], al
    dec     rbx
    mov     byte ptr [rbx], '.'
    # integer part
    mov     rax, rdi
    xor     edx, edx
    mov     rcx, 100
    div     rcx
    test    rax, rax
    jnz     .Lpf_loop
    dec     rbx
    mov     byte ptr [rbx], '0'
    jmp     .Lpf_emit
.Lpf_loop:
    test    rax, rax
    jz      .Lpf_emit
    xor     edx, edx
    mov     rcx, 10
    div     rcx
    add     dl, '0'
    dec     rbx
    mov     [rbx], dl
    jmp     .Lpf_loop
.Lpf_emit:
    lea     rsi, [rip + g_print_buf + 64]
    sub     rsi, rbx
    mov     rdi, rbx
    call    write_str
    pop     r12
    pop     rbx
    ret

# =============================================================================
# Utility: sort5_median(rdi = ptr to 5 u64s) -> rax (median = arr[2])
# =============================================================================
.align 16
sort5_median:
    # Simple bubble sort on 5 elements
    mov     ecx, 4
.Ls5_outer:
    xor     edx, edx
.Ls5_inner:
    mov     rax, [rdi + rdx*8]
    mov     r8,  [rdi + rdx*8 + 8]
    cmp     rax, r8
    jbe     .Ls5_noswap
    mov     [rdi + rdx*8], r8
    mov     [rdi + rdx*8 + 8], rax
.Ls5_noswap:
    inc     edx
    cmp     edx, ecx
    jb      .Ls5_inner
    dec     ecx
    jnz     .Ls5_outer
    mov     rax, [rdi + 16]             # median
    ret

# =============================================================================
# Utility: report_throughput(rdi=label, rsi=label_len, rdx=med_ns,
#                            rcx=bytes, r8=base_ns, r9=ok_flag)
# Prints: "<label><ms> ms | <GiB/s> GiB/s | <speedup>x | PASS/FAIL\n"
# =============================================================================
.align 16
report_throughput:
    push    rbx
    push    r12
    push    r13
    push    r14
    push    r15
    mov     r12, rdx                    # med_ns
    mov     r13, rcx                    # bytes
    mov     r14, r8                     # base_ns
    mov     r15, r9                     # ok_flag
    call    write_str

    # ms_x100 = med_ns / 10000
    mov     rax, r12
    xor     edx, edx
    mov     rcx, 10000
    div     rcx
    mov     rdi, rax
    call    print_fixed2
    PRINT_LIT s_ms, 6

    # GiB/s_x100 = (bytes * 100 * 1000000000 / 1073741824) / med_ns
    # Simplifies to: (bytes * 93132257 / 1000000) / (med_ns / 1000) ... use 128-bit mul/div!
    # bytes_x100_gb = (bytes * 100000000000) / (1073741824 * med_ns) -> exact with mul+div:
    # num = bytes * 100_000_000_000 / 1_073_741_824 = (bytes * 93132257461) >> 30?
    # Simpler: (bytes >> 10) * 95367432 / med_ns  (exact to 0.0001% since 1e11 / 2^20 = 95367.4316)
    mov     rax, r13
    shr     rax, 10                     # KiB
    mov     rcx, 95367432               # (100 * 1e9 / 2^20) * 1000
    mul     rcx                         # rdx:rax
    mov     rcx, r12
    test    rcx, rcx
    jz      .Lrt_z1
    div     rcx                         # rax = GiB/s * 100 * 1000
    xor     edx, edx
    mov     rcx, 1000
    div     rcx
.Lrt_z1:
    mov     rdi, rax
    call    print_fixed2
    PRINT_LIT s_gibs, 9

    # speedup_x100 = base_ns * 100 / med_ns
    mov     rax, r14
    mov     rcx, 100
    mul     rcx
    mov     rcx, r12
    test    rcx, rcx
    jz      .Lrt_z2
    div     rcx
.Lrt_z2:
    mov     rdi, rax
    call    print_fixed2
    PRINT_LIT s_x, 1

    test    r15, r15
    jz      .Lrt_fail
    PRINT_LIT s_chk_ok, 8
    jmp     .Lrt_done
.Lrt_fail:
    PRINT_LIT s_chk_fail, 29
    mov     edi, 1
    mov     eax, SYS_EXIT
    syscall
.Lrt_done:
    pop     r15
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    ret

# =============================================================================
# Utility: report_latency(rdi=label, rsi=label_len, rdx=med_ns,
#                         rcx=ops, r8=base_ns, r9=ok_flag)
# Prints: "<label><ms> ms | <ns/op> ns/op | <speedup>x | PASS/FAIL\n"
# =============================================================================
.align 16
report_latency:
    push    rbx
    push    r12
    push    r13
    push    r14
    push    r15
    mov     r12, rdx                    # med_ns
    mov     r13, rcx                    # ops
    mov     r14, r8                     # base_ns
    mov     r15, r9                     # ok_flag
    call    write_str

    # ms_x100 = med_ns / 10000
    mov     rax, r12
    xor     edx, edx
    mov     rcx, 10000
    div     rcx
    mov     rdi, rax
    call    print_fixed2
    PRINT_LIT s_ms, 6

    # ns_per_op_x100 = med_ns * 100 / ops
    mov     rax, r12
    mov     rcx, 100
    mul     rcx
    div     r13
    mov     rdi, rax
    call    print_fixed2
    PRINT_LIT s_nsop, 9

    # speedup_x100 = base_ns * 100 / med_ns
    mov     rax, r14
    mov     rcx, 100
    mul     rcx
    mov     rcx, r12
    test    rcx, rcx
    jz      .Lrl_z2
    div     rcx
.Lrl_z2:
    mov     rdi, rax
    call    print_fixed2
    PRINT_LIT s_x, 1

    test    r15, r15
    jz      .Lrl_fail
    PRINT_LIT s_chk_ok, 8
    jmp     .Lrl_done
.Lrl_fail:
    PRINT_LIT s_chk_fail, 29
    mov     edi, 1
    mov     eax, SYS_EXIT
    syscall
.Lrl_done:
    pop     r15
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    ret

# =============================================================================
# PRNG: xorshift64*(rdi = state) -> rax
# =============================================================================
.align 16
rng_next:
    mov     rax, [rip + g_rng_state]
    mov     rcx, rax
    shr     rcx, 12
    xor     rax, rcx
    mov     rcx, rax
    shl     rcx, 25
    xor     rax, rcx
    mov     rcx, rax
    shr     rcx, 27
    xor     rax, rcx
    mov     [rip + g_rng_state], rax
    mov     rcx, 0x2545F4914F6CDD1D
    imul    rax, rcx
    ret

# =============================================================================
# EXP A1: NDJSON Structural Scanner — 16B SSE2 vs 32B 2x-Unrolled SSE2
# Counts occurrences of '\n', '"', ':' in buf[0..len-1].
# =============================================================================
.align 16
exp_a1_sse16:
    # rdi = buf, rsi = len -> rax = structural char count
    movdqa  xmm4, [rip + c_nl_16]
    movdqa  xmm5, [rip + c_qt_16]
    movdqa  xmm6, [rip + c_col_16]
    xor     eax, eax
    xor     ecx, ecx
.align 16
.La1_16_lp:
    movdqu  xmm0, [rdi + rcx]
    movdqa  xmm1, xmm0
    movdqa  xmm2, xmm0
    pcmpeqb xmm0, xmm4
    pcmpeqb xmm1, xmm5
    pcmpeqb xmm2, xmm6
    por     xmm0, xmm1
    por     xmm0, xmm2
    pmovmskb edx, xmm0
    popcnt  edx, edx
    add     rax, rdx
    add     rcx, 16
    cmp     rcx, rsi
    jb      .La1_16_lp
    ret

.align 16
exp_a1_sse32:
    # rdi = buf, rsi = len -> rax = structural char count
    movdqa  xmm4, [rip + c_nl_16]
    movdqa  xmm5, [rip + c_qt_16]
    movdqa  xmm6, [rip + c_col_16]
    xor     eax, eax
    xor     ecx, ecx
.align 16
.La1_32_lp:
    movdqu  xmm0, [rdi + rcx]
    movdqu  xmm7, [rdi + rcx + 16]
    movdqa  xmm1, xmm0
    movdqa  xmm8, xmm7
    movdqa  xmm2, xmm0
    movdqa  xmm9, xmm7
    pcmpeqb xmm0, xmm4
    pcmpeqb xmm7, xmm4
    pcmpeqb xmm1, xmm5
    pcmpeqb xmm8, xmm5
    pcmpeqb xmm2, xmm6
    pcmpeqb xmm9, xmm6
    por     xmm0, xmm1
    por     xmm7, xmm8
    por     xmm0, xmm2
    por     xmm7, xmm9
    pmovmskb edx, xmm0
    pmovmskb r8d, xmm7
    shl     r8d, 16
    or      edx, r8d
    popcnt  edx, edx
    add     rax, rdx
    add     rcx, 32
    cmp     rcx, rsi
    jb      .La1_32_lp
    ret

# =============================================================================
# EXP A2: Decimal u32 Parser (4M integers separated by ',' in ASCII buffer)
#   A2.1: Scalar PARSE_U32 loop (exact 04_ndjson.s / gold_lab3.s loop)
#   A2.2: Fused SWAR 8-digit branchless parser
#   A2.3: SSSE3 pmaddubsw + pmaddwd 8-digit SIMD parser
# Input: rdi = buf, rsi = count -> rax = sum of parsed u32s
# =============================================================================
.align 16
exp_a2_scalar:
    push    rbx
    xor     r8, r8                      # sum
    mov     r9, rsi                     # count
    mov     rsi, rdi                    # cursor
.align 16
.La2s_outer:
    movzx   eax, byte ptr [rsi]
    sub     eax, '0'
    inc     rsi
.La2s_dig:
    movzx   ecx, byte ptr [rsi]
    sub     ecx, '0'
    cmp     ecx, 9
    ja      .La2s_end
    lea     eax, [rax + rax*4]
    lea     eax, [rcx + rax*2]
    inc     rsi
    jmp     .La2s_dig
.La2s_end:
    add     r8, rax
    inc     rsi                         # skip ','
    dec     r9
    jnz     .La2s_outer
    mov     rax, r8
    pop     rbx
    ret

.align 16
exp_a2_swar:
    push    rbx
    push    r12
    push    r13
    push    r14
    push    r15
    xor     r8, r8                      # sum
    mov     r9, rsi                     # count
    mov     rsi, rdi                    # cursor
    mov     r10, 0x7F7F7F7F7F7F7F7F
    mov     r11, 0x4646464646464646
    mov     r12, 0x5050505050505050
    mov     r13, 0x8080808080808080
    mov     r14, 0x0F0F0F0F0F0F0F0F
    mov     r15, 0x00FF00FF00FF00FF
.align 16
.La2w_loop:
    mov     rax, [rsi]                  # load 8 bytes unaligned
    mov     rdx, rax
    and     rdx, r10                    # t = val & 0x7F...
    lea     rbx, [rdx + r11]            # hi_bad = (t + 0x46...) & 0x80...
    add     rdx, r12                    # lo_ok  = (t + 0x50...) & 0x80...
    not     rdx
    or      rdx, rbx
    or      rdx, rax                    # non_ascii
    and     rdx, r13                    # non_digit_mask (bit 7 of each non-digit byte)

    # n_digits in ecx (1..8), shift = (8 - n) * 8
    mov     ecx, 64                     # default if all 8 are digits: bsf skipped -> 64
    bsf     rdx, rdx
    cmovnz  rcx, rdx                    # rcx = bit pos (7,15,...,63) or 64
    shr     ecx, 3                      # n = 0..8
    lea     rsi, [rsi + rcx + 1]        # advance past digits + ','
    shl     ecx, 3                      # n * 8
    neg     ecx
    add     ecx, 64                     # shift = 64 - n*8 (0..56)

    and     rax, r14                    # ASCII '0'..'9' -> 0..9
    shl     rax, cl                     # align to MSB (byte 7 = units digit)

    # Step 1: 8x1B -> 4x2B: (v & 0x00FF..) * 10 + ((v >> 8) & 0x00FF..)
    mov     rdx, rax
    and     rax, r15
    shr     rdx, 8
    and     rdx, r15
    lea     rax, [rax + rax*4]
    lea     rax, [rdx + rax*2]

    # Step 2: 4x2B -> 2x4B: (v1 & 0x0000FFFF..) * 100 + ((v1 >> 16) & 0x0000FFFF..)
    mov     rbx, 0x0000FFFF0000FFFF
    mov     rdx, rax
    and     rax, rbx
    shr     rdx, 16
    and     rdx, rbx
    imul    rax, rax, 100
    add     rax, rdx

    # Step 3: 2x4B -> u32: q0 * 10000 + q1
    mov     edx, eax
    imul    edx, edx, 10000
    shr     rax, 32
    add     eax, edx

    add     r8, rax
    dec     r9
    jnz     .La2w_loop
    mov     rax, r8
    pop     r15
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    ret

.align 16
exp_a2_ssse3:
    push    rbx
    push    r12
    xor     r8, r8                      # sum
    mov     r9, rsi                     # count
    mov     rsi, rdi                    # cursor
    movdqa  xmm4, [rip + c_zero_16]
    movdqa  xmm5, [rip + c_sub7f_16]
    movdqa  xmm6, [rip + c_bias_9_16]
    movdqa  xmm7, [rip + c_mul_10_1]
    movdqa  xmm8, [rip + c_mul_100_1]
    lea     r12, [rip + c_shuf_lut]
.align 16
.La2v_loop:
    movq    xmm0, qword ptr [rsi]
    psubb   xmm0, xmm4                  # d = byte - '0' (0..9 for digits)
    movdqa  xmm1, xmm0
    pxor    xmm1, xmm5                  # signed bias: d - 128
    pcmpgtb xmm1, xmm6                  # 0xFF where unsigned d > 9 (non-digit)
    pmovmskb eax, xmm1
    or      eax, 0x100                  # sentinel at bit 8 if all 8 are digits
    bsf     ecx, eax                    # n = 0..8
    lea     rsi, [rsi + rcx + 1]        # advance past digits + ','
    shl     ecx, 4
    pshufb  xmm0, [r12 + rcx]           # right-align n digits into lanes [8-n..7]
    pmaddubsw xmm0, xmm7                # 8x1B -> 4x2B (10*d0 + d1)
    pmaddwd xmm0, xmm8                  # 4x2B -> 2x4B (100*w0 + w1)
    movq    rax, xmm0
    mov     edx, eax
    imul    edx, edx, 10000
    shr     rax, 32
    add     eax, edx
    add     r8, rax
    dec     r9
    jnz     .La2v_loop
    mov     rax, r8
    pop     r12
    pop     rbx
    ret

# =============================================================================
# EXP B: 256 MiB (64M-slot) EXPR_HT Probing & Insertion
#   Slot format: u32 = (fp7 << 25) | id25  (0 = empty)
#   Hash: Fibonacci mix on u32 key -> (slot = h & MASK, fp7 = h >> 25)
#   B.1: Scalar probe (1 key at a time)
#   B.2: Batched 4-way prefetcht0 probe
#   B.3: Batched 8-way prefetcht0 probe
#   B.4: Scalar insert
#   B.5: Batched 8-way prefetcht0 insert
# =============================================================================
.align 16
exp_b_probe_scalar:
    # rdi = ht, rsi = keys (u32*), rdx = count -> rax = hit_sum
    push    rbx
    xor     r8, r8                      # hit_sum
    xor     r9, r9                      # i
.align 16
.Lbp_s_lp:
    mov     eax, [rsi + r9*4]           # key
    imul    ecx, eax, 0x9E3779B1        # hash
    mov     r10d, ecx
    shr     r10d, 25                    # fp7
    shl     r10d, 25
    and     eax, 0x01FFFFFF             # id25
    or      r10d, eax                   # target = (fp7 << 25) | id25
    and     ecx, EXP_B_MASK
.Lbp_s_pr:
    mov     ebx, [rdi + rcx*4]
    test    ebx, ebx
    jz      .Lbp_s_next
    cmp     ebx, r10d
    je      .Lbp_s_hit
    inc     ecx
    and     ecx, EXP_B_MASK
    jmp     .Lbp_s_pr
.Lbp_s_hit:
    add     r8, rax
.Lbp_s_next:
    inc     r9
    cmp     r9, rdx
    jb      .Lbp_s_lp
    mov     rax, r8
    pop     rbx
    ret

.align 16
exp_b_probe_pf4:
    # rdi = ht, rsi = keys, rdx = count (multiple of 4) -> rax = hit_sum
    push    rbx
    push    r12
    push    r13
    push    r14
    push    r15
    sub     rsp, 64                     # [rsp+0..15]=slots, [rsp+16..31]=targets, [rsp+32..47]=ids
    xor     r8, r8                      # hit_sum
    xor     r9, r9                      # i
.align 16
.Lbp_4_lp:
    # Phase 1: Hash 4 keys & issue 4 prefetcht0s in parallel (MLP = 4)
    .irp k, 0, 1, 2, 3
    mov     eax, [rsi + r9*4 + \k*4]
    imul    ecx, eax, 0x9E3779B1
    mov     r10d, ecx
    and     r10d, 0xFE000000
    and     eax, 0x01FFFFFF
    or      r10d, eax
    and     ecx, EXP_B_MASK
    prefetcht0 [rdi + rcx*4]
    mov     [rsp + \k*4], ecx
    mov     [rsp + 16 + \k*4], r10d
    mov     [rsp + 32 + \k*4], eax
    .endr

    # Phase 2: Probe all 4 prefetched slots
    .irp k, 0, 1, 2, 3
    mov     ecx, [rsp + \k*4]
    mov     r10d, [rsp + 16 + \k*4]
    mov     eax, [rsp + 32 + \k*4]
.Lbp4_pr_\k:
    mov     ebx, [rdi + rcx*4]
    test    ebx, ebx
    jz      .Lbp4_nx_\k
    cmp     ebx, r10d
    je      .Lbp4_hit_\k
    inc     ecx
    and     ecx, EXP_B_MASK
    jmp     .Lbp4_pr_\k
.Lbp4_hit_\k:
    add     r8, rax
.Lbp4_nx_\k:
    .endr

    add     r9, 4
    cmp     r9, rdx
    jb      .Lbp_4_lp
    add     rsp, 64
    mov     rax, r8
    pop     r15
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    ret

.align 16
exp_b_probe_pf8:
    # rdi = ht, rsi = keys, rdx = count (multiple of 8) -> rax = hit_sum
    push    rbx
    push    r12
    push    r13
    push    r14
    push    r15
    sub     rsp, 128                    # [rsp+0..31]=slots, [rsp+32..63]=targets, [rsp+64..95]=ids
    xor     r8, r8                      # hit_sum
    xor     r9, r9                      # i
.align 16
.Lbp_8_lp:
    # Phase 1: Hash 8 keys & issue 8 prefetcht0s (saturates Ivy Bridge 10 LFBs!)
    .irp k, 0, 1, 2, 3, 4, 5, 6, 7
    mov     eax, [rsi + r9*4 + \k*4]
    imul    ecx, eax, 0x9E3779B1
    mov     r10d, ecx
    and     r10d, 0xFE000000
    and     eax, 0x01FFFFFF
    or      r10d, eax
    and     ecx, EXP_B_MASK
    prefetcht0 [rdi + rcx*4]
    mov     [rsp + \k*4], ecx
    mov     [rsp + 32 + \k*4], r10d
    mov     [rsp + 64 + \k*4], eax
    .endr

    # Phase 2: Probe all 8 prefetched slots
    .irp k, 0, 1, 2, 3, 4, 5, 6, 7
    mov     ecx, [rsp + \k*4]
    mov     r10d, [rsp + 32 + \k*4]
    mov     eax, [rsp + 64 + \k*4]
.Lbp8_pr_\k:
    mov     ebx, [rdi + rcx*4]
    test    ebx, ebx
    jz      .Lbp8_nx_\k
    cmp     ebx, r10d
    je      .Lbp8_hit_\k
    inc     ecx
    and     ecx, EXP_B_MASK
    jmp     .Lbp8_pr_\k
.Lbp8_hit_\k:
    add     r8, rax
.Lbp8_nx_\k:
    .endr

    add     r9, 8
    cmp     r9, rdx
    jb      .Lbp_8_lp
    add     rsp, 128
    mov     rax, r8
    pop     r15
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    ret

# Insert helpers (Phase 1 EXPR_HT population):
# We store and then undo (clear) in timed runs or insert into a clean region;
# to measure pure insertion cleanly without growing load across runs, each run
# inserts keys into ht and returns count of probes; caller clears inserted slots after.
.align 16
exp_b_insert_scalar:
    # rdi = ht, rsi = keys, rdx = count -> rax = total_probes
    xor     r8, r8
    xor     r9, r9
.align 16
.Lbi_s_lp:
    mov     eax, [rsi + r9*4]
    imul    ecx, eax, 0x9E3779B1
    mov     r10d, ecx
    and     r10d, 0xFE000000
    and     eax, 0x01FFFFFF
    or      r10d, eax
    and     ecx, EXP_B_MASK
.Lbi_s_pr:
    inc     r8
    cmp     dword ptr [rdi + rcx*4], 0
    je      .Lbi_s_put
    inc     ecx
    and     ecx, EXP_B_MASK
    jmp     .Lbi_s_pr
.Lbi_s_put:
    mov     [rdi + rcx*4], r10d
    inc     r9
    cmp     r9, rdx
    jb      .Lbi_s_lp
    mov     rax, r8
    ret

.align 16
exp_b_insert_pf8:
    # rdi = ht, rsi = keys, rdx = count (multiple of 8) -> rax = total_probes
    sub     rsp, 64
    xor     r8, r8
    xor     r9, r9
.align 16
.Lbi_8_lp:
    .irp k, 0, 1, 2, 3, 4, 5, 6, 7
    mov     eax, [rsi + r9*4 + \k*4]
    imul    ecx, eax, 0x9E3779B1
    mov     r10d, ecx
    and     r10d, 0xFE000000
    and     eax, 0x01FFFFFF
    or      r10d, eax
    and     ecx, EXP_B_MASK
    prefetcht0 [rdi + rcx*4]
    mov     [rsp + \k*4], ecx
    mov     [rsp + 32 + \k*4], r10d
    .endr

    .irp k, 0, 1, 2, 3, 4, 5, 6, 7
    mov     ecx, [rsp + \k*4]
    mov     r10d, [rsp + 32 + \k*4]
.Lbi8_pr_\k:
    inc     r8
    cmp     dword ptr [rdi + rcx*4], 0
    je      .Lbi8_put_\k
    inc     ecx
    and     ecx, EXP_B_MASK
    jmp     .Lbi8_pr_\k
.Lbi8_put_\k:
    mov     [rdi + rcx*4], r10d
    .endr

    add     r9, 8
    cmp     r9, rdx
    jb      .Lbi_8_lp
    add     rsp, 64
    mov     rax, r8
    ret

# Clear inserted keys (undo for repeated timed runs)
.align 16
exp_b_clear_keys:
    # rdi = ht, rsi = keys, rdx = count
    xor     r9, r9
.Lbck_lp:
    mov     eax, [rsi + r9*4]
    imul    ecx, eax, 0x9E3779B1
    mov     r10d, ecx
    and     r10d, 0xFE000000
    and     eax, 0x01FFFFFF
    or      r10d, eax
    and     ecx, EXP_B_MASK
.Lbck_pr:
    mov     r11d, [rdi + rcx*4]
    test    r11d, r11d
    jz      .Lbck_nx
    cmp     r11d, r10d
    je      .Lbck_clr
    inc     ecx
    and     ecx, EXP_B_MASK
    jmp     .Lbck_pr
.Lbck_clr:
    mov     dword ptr [rdi + rcx*4], 0
.Lbck_nx:
    inc     r9
    cmp     r9, rdx
    jb      .Lbck_lp
    ret

# =============================================================================
# EXP C: 512 KiB 2-Way Set-Associative APP_CACHE Lookup
#   Layout (32B per set):
#     Way 0: +0 u64 key, +8 u32 val, +12 u32 epoch
#     Way 1: +16 u64 key, +24 u32 val, +28 u32 epoch
#   Valid iff epoch == 1 (persistent) OR epoch == cur_ep (e.g., 42).
#   Inputs: rdi = cache_base, rsi = queries (u64*), rdx = count, ecx = cur_ep
#   Returns: rax = sum of hit values
# =============================================================================

# C.1: Branchy 2-way + Murmur3 mix32 hash
.align 16
exp_c_branchy_murmur:
    push    rbx
    xor     r8, r8                      # sum
    xor     r9, r9                      # i
.align 16
.Lc1_lp:
    mov     r10, [rsi + r9*8]           # key = (arg << 32) | fn
    mov     eax, r10d                   # fn
    mov     r11, r10
    shr     r11, 32                     # arg
    imul    eax, eax, 0x85EBCA6B
    imul    r11d, r11d, 0xC2B2AE35
    xor     eax, r11d
    mov     ebx, eax
    shr     ebx, 16
    xor     eax, ebx
    imul    eax, eax, 0x85EBCA6B
    mov     ebx, eax
    shr     ebx, 13
    xor     eax, ebx
    imul    eax, eax, 0xC2B2AE35
    mov     ebx, eax
    shr     ebx, 16
    xor     eax, ebx
    and     eax, EXP_C_SET_MASK
    shl     rax, 5

    cmp     [rdi + rax], r10
    jne     .Lc1_w1
    mov     ebx, [rdi + rax + 12]
    cmp     ebx, 1
    je      .Lc1_h0
    cmp     ebx, ecx
    jne     .Lc1_w1
.Lc1_h0:
    mov     ebx, [rdi + rax + 8]
    add     r8, rbx
    jmp     .Lc1_nx
.Lc1_w1:
    cmp     [rdi + rax + 16], r10
    jne     .Lc1_nx
    mov     ebx, [rdi + rax + 28]
    cmp     ebx, 1
    je      .Lc1_h1
    cmp     ebx, ecx
    jne     .Lc1_nx
.Lc1_h1:
    mov     ebx, [rdi + rax + 24]
    add     r8, rbx
.Lc1_nx:
    inc     r9
    cmp     r9, rdx
    jb      .Lc1_lp
    mov     rax, r8
    pop     rbx
    ret

# C.2: Branchy 2-way + Fibonacci 64-bit hash (exact 01_core.s:2102-2131!)
.align 16
exp_c_branchy_fib:
    push    rbx
    push    r12
    mov     r12, 0x9E3779B97F4A7C15
    xor     r8, r8
    xor     r9, r9
.align 16
.Lc2_lp:
    mov     r10, [rsi + r9*8]
    mov     rax, r10
    imul    rax, r12
    shr     rax, 50
    shl     rax, 5

    cmp     [rdi + rax], r10
    jne     .Lc2_w1
    mov     ebx, [rdi + rax + 12]
    cmp     ebx, 1
    je      .Lc2_h0
    cmp     ebx, ecx
    jne     .Lc2_w1
.Lc2_h0:
    mov     ebx, [rdi + rax + 8]
    add     r8, rbx
    jmp     .Lc2_nx
.Lc2_w1:
    cmp     [rdi + rax + 16], r10
    jne     .Lc2_nx
    mov     ebx, [rdi + rax + 28]
    cmp     ebx, 1
    je      .Lc2_h1
    cmp     ebx, ecx
    jne     .Lc2_nx
.Lc2_h1:
    mov     ebx, [rdi + rax + 24]
    add     r8, rbx
.Lc2_nx:
    inc     r9
    cmp     r9, rdx
    jb      .Lc2_lp
    mov     rax, r8
    pop     r12
    pop     rbx
    ret

# C.3: Branchless cmov 2-way + Fibonacci 64-bit hash
.align 16
exp_c_cmov_fib:
    push    rbx
    push    r12
    push    r13
    mov     r12, 0x9E3779B97F4A7C15
    xor     r8, r8
    xor     r9, r9
.align 16
.Lc3_lp:
    mov     r10, [rsi + r9*8]
    mov     rax, r10
    imul    rax, r12
    shr     rax, 50
    shl     rax, 5

    # Evaluate way 0 branchlessly
    xor     ebx, ebx                    # result = 0
    mov     r11d, [rdi + rax + 12]      # ep0
    xor     r13d, r13d
    cmp     r11d, 1
    sete    r13b
    cmp     r11d, ecx
    sete    r11b
    or      r13d, r11d                  # ep0_ok
    cmp     [rdi + rax], r10
    sete    r11b
    and     r13d, r11d                  # hit0
    cmovnz  ebx, [rdi + rax + 8]

    # Evaluate way 1 branchlessly
    mov     r11d, [rdi + rax + 28]      # ep1
    xor     r13d, r13d
    cmp     r11d, 1
    sete    r13b
    cmp     r11d, ecx
    sete    r11b
    or      r13d, r11d                  # ep1_ok
    cmp     [rdi + rax + 16], r10
    sete    r11b
    and     r13d, r11d                  # hit1
    cmovnz  ebx, [rdi + rax + 24]

    add     r8, rbx
    inc     r9
    cmp     r9, rdx
    jb      .Lc3_lp
    mov     rax, r8
    pop     r13
    pop     r12
    pop     rbx
    ret

# C.4: Branchless cmov 2-way + Hardware SSE4.2 CRC32 hash
.align 16
exp_c_cmov_crc32:
    push    rbx
    push    r13
    xor     r8, r8
    xor     r9, r9
.align 16
.Lc4_lp:
    mov     r10, [rsi + r9*8]
    xor     eax, eax
    crc32   rax, r10                    # 1-instruction hardware hash (3c lat, 1c tput)!
    and     eax, EXP_C_SET_MASK
    shl     rax, 5

    xor     ebx, ebx
    mov     r11d, [rdi + rax + 12]
    xor     r13d, r13d
    cmp     r11d, 1
    sete    r13b
    cmp     r11d, ecx
    sete    r11b
    or      r13d, r11d
    cmp     [rdi + rax], r10
    sete    r11b
    and     r13d, r11d
    cmovnz  ebx, [rdi + rax + 8]

    mov     r11d, [rdi + rax + 28]
    xor     r13d, r13d
    cmp     r11d, 1
    sete    r13b
    cmp     r11d, ecx
    sete    r11b
    or      r13d, r11d
    cmp     [rdi + rax + 16], r10
    sete    r11b
    and     r13d, r11d
    cmovnz  ebx, [rdi + rax + 24]

    add     r8, rbx
    inc     r9
    cmp     r9, rdx
    jb      .Lc4_lp
    mov     rax, r8
    pop     r13
    pop     rbx
    ret

# C.5: SSE2 parallel 2-way key+epoch match + SSE4.2 CRC32 hash
.align 16
exp_c_sse2_crc32:
    push    rbx
    # xmm4 = [0, 0, 0, 1] (ep=1 in lane 3), xmm5 = [0, 0, 0, cur_ep]
    mov     eax, 1
    movd    xmm4, eax
    pslldq  xmm4, 12
    movd    xmm5, ecx
    pslldq  xmm5, 12
    xor     r8, r8
    xor     r9, r9
.align 16
.Lc5_lp:
    mov     r10, [rsi + r9*8]
    xor     eax, eax
    crc32   rax, r10
    and     eax, EXP_C_SET_MASK
    shl     rax, 5

    movq    xmm2, r10                   # [key_lo, key_hi, 0, 0]
    movdqa  xmm0, [rdi + rax]           # way 0: [k0_lo, k0_hi, val0, ep0]
    movdqa  xmm1, [rdi + rax + 16]      # way 1: [k1_lo, k1_hi, val1, ep1]

    # Compare key (lanes 0,1) and ep==1 or ep==cur_ep (lane 3)
    movdqa  xmm6, xmm0
    movdqa  xmm7, xmm1
    pcmpeqd xmm6, xmm2                  # lane 0,1 = key0 match
    pcmpeqd xmm7, xmm2                  # lane 0,1 = key1 match
    movdqa  xmm8, xmm0
    movdqa  xmm9, xmm1
    pcmpeqd xmm8, xmm4                  # lane 3 = (ep0 == 1)
    pcmpeqd xmm9, xmm4                  # lane 3 = (ep1 == 1)
    pcmpeqd xmm0, xmm5                  # lane 3 = (ep0 == cur_ep)
    pcmpeqd xmm1, xmm5                  # lane 3 = (ep1 == cur_ep)
    por     xmm8, xmm0                  # lane 3 = ep0 valid
    por     xmm9, xmm1                  # lane 3 = ep1 valid

    movmskps r10d, xmm6                 # bits 0,1 = key0 match
    movmskps r11d, xmm8                 # bit 3 = ep0 valid
    and     r10d, 3
    and     r11d, 8
    or      r10d, r11d                  # == 0xB iff way 0 hit!

    movmskps ebx, xmm7                  # bits 0,1 = key1 match
    movmskps r11d, xmm9                 # bit 3 = ep1 valid
    and     ebx, 3
    and     r11d, 8
    or      ebx, r11d                   # == 0xB iff way 1 hit!

    xor     r11d, r11d
    cmp     r10d, 0xB
    cmove   r11d, [rdi + rax + 8]
    cmp     ebx, 0xB
    cmove   r11d, [rdi + rax + 24]
    add     r8, r11

    inc     r9
    cmp     r9, rdx
    jb      .Lc5_lp
    mov     rax, r8
    pop     rbx
    ret

# =============================================================================
# EXP D: Bulk Table Zeroing vs Generation-Stamped O(1) Reset
#   D.1/D.5: rep stosq
#   D.2/D.6: ERMS rep stosb
#   D.3/D.7: Unrolled 64B SSE2 movdqa
#   D.4/D.8: Unrolled 64B SSE2 movntdq + sfence
#   D.9/D.10: Lookup overhead of epoch stamp check on 4M table probes
# =============================================================================
.align 16
exp_d_stosq:
    # rdi = buf, rsi = bytes
    mov     rcx, rsi
    shr     rcx, 3
    xor     eax, eax
    rep     stosq
    ret

.align 16
exp_d_stosb:
    # rdi = buf, rsi = bytes
    mov     rcx, rsi
    xor     eax, eax
    rep     stosb
    ret

.align 16
exp_d_sse_movdqa:
    # rdi = buf (16B aligned), rsi = bytes (multiple of 64)
    pxor    xmm0, xmm0
    xor     ecx, ecx
.align 16
.Ld_sse_lp:
    movdqa  [rdi + rcx],      xmm0
    movdqa  [rdi + rcx + 16], xmm0
    movdqa  [rdi + rcx + 32], xmm0
    movdqa  [rdi + rcx + 48], xmm0
    add     rcx, 64
    cmp     rcx, rsi
    jb      .Ld_sse_lp
    ret

.align 16
exp_d_sse_movntdq:
    # rdi = buf (16B aligned), rsi = bytes (multiple of 64)
    pxor    xmm0, xmm0
    xor     ecx, ecx
.align 16
.Ld_nt_lp:
    movntdq [rdi + rcx],      xmm0
    movntdq [rdi + rcx + 16], xmm0
    movntdq [rdi + rcx + 32], xmm0
    movntdq [rdi + rcx + 48], xmm0
    add     rcx, 64
    cmp     rcx, rsi
    jb      .Ld_nt_lp
    sfence
    ret

# Epoch lookup overhead: 4M lookups in 512 KiB (32K x 16B) table
.align 16
exp_d_lookup_no_epoch:
    # rdi = table, rsi = indices (u32*), rdx = count -> rax = sum
    xor     r8, r8
    xor     r9, r9
.align 16
.Ldl_no_lp:
    mov     eax, [rsi + r9*4]
    shl     rax, 4
    mov     ecx, [rdi + rax + 8]
    test    ecx, ecx
    jz      .Ldl_no_nx
    add     r8, rcx
.Ldl_no_nx:
    inc     r9
    cmp     r9, rdx
    jb      .Ldl_no_lp
    mov     rax, r8
    ret

.align 16
exp_d_lookup_with_epoch:
    # rdi = table, rsi = indices (u32*), rdx = count, ecx = cur_ep -> rax = sum
    xor     r8, r8
    xor     r9, r9
.align 16
.Ldl_ep_lp:
    mov     eax, [rsi + r9*4]
    shl     rax, 4
    cmp     [rdi + rax + 12], ecx
    jne     .Ldl_ep_nx
    mov     r10d, [rdi + rax + 8]
    add     r8, r10
.Ldl_ep_nx:
    inc     r9
    cmp     r9, rdx
    jb      .Ldl_ep_lp
    mov     rax, r8
    ret

# =============================================================================
# EXP E: Explicit-Stack Iterative WHNF / Expr DAG Dispatch Loop
#   Expr node (32B): +0 tag (0..6), +4 a (fn/next), +8 b (arg/val), +12 c
#   Tags: 0=BVAR, 2=SORT, 3=CONST, 4=APP, 5=LAM, 6=FORALL, 11=MDATA
#   Traverses a realistic Mathlib-weighted Expr DAG for `steps` dispatches,
#   pushing APP args / FORALL bodies onto an explicit work stack and popping
#   on leaf nodes (CONST/BVAR/SORT).
#
#   E.1: Memory-spilled g_e_sp & g_e_arena_ptr + centralized switch JT (wasm2c model)
#   E.2: Register-pinned r12=arena, r13=sp + centralized JT (02_reduce.s model)
#   E.3: Register-pinned r12=arena, r13=sp + fast-path peeled (APP/CONST) + threaded JT
# =============================================================================
.section .rodata
.align 4
e1_jt:
    .long .Le1_leaf  - e1_jt            # 0: BVAR
    .long .Le1_leaf  - e1_jt            # 1: FVAR
    .long .Le1_leaf  - e1_jt            # 2: SORT
    .long .Le1_const - e1_jt            # 3: CONST
    .long .Le1_app   - e1_jt            # 4: APP
    .long .Le1_lam   - e1_jt            # 5: LAM
    .long .Le1_for   - e1_jt            # 6: FORALL
    .long .Le1_mdata - e1_jt            # 7: MDATA

.align 4
e2_jt:
    .long .Le2_leaf  - e2_jt            # 0
    .long .Le2_leaf  - e2_jt            # 1
    .long .Le2_leaf  - e2_jt            # 2
    .long .Le2_const - e2_jt            # 3
    .long .Le2_app   - e2_jt            # 4
    .long .Le2_lam   - e2_jt            # 5
    .long .Le2_for   - e2_jt            # 6
    .long .Le2_mdata - e2_jt            # 7

.align 4
e3_jt:
    .long .Le3_leaf  - e3_jt            # 0
    .long .Le3_leaf  - e3_jt            # 1
    .long .Le3_leaf  - e3_jt            # 2
    .long .Le3_const - e3_jt            # 3
    .long .Le3_app   - e3_jt            # 4
    .long .Le3_lam   - e3_jt            # 5
    .long .Le3_for   - e3_jt            # 6
    .long .Le3_mdata - e3_jt            # 7

.section .text

# E.1: Memory-spilled state + centralized switch JT (models wasm2c linear memory globals)
.align 16
exp_e_mem_switch:
    # rdi = arena, rsi = stack, rdx = steps -> rax = checksum
    push    rbx
    mov     [rip + g_e_arena_ptr], rdi
    mov     [rip + g_e_stack_ptr], rsi
    mov     qword ptr [rip + g_e_sp], 0
    xor     r8, r8                      # checksum
    xor     ebx, ebx                    # cur_id = 0
    mov     rcx, rdx                    # steps remaining
.align 16
.Le1_loop:
    mov     rdi, [rip + g_e_arena_ptr]
    mov     rax, rbx
    shl     rax, 5
    mov     r9d, [rdi + rax]            # tag (0..7)
    lea     r10, [rip + e1_jt]
    movsxd  r11, dword ptr [r10 + r9*4]
    add     r10, r11
    jmp     r10
.Le1_app:
    # push arg onto memory-tracked stack, descend into fn
    mov     r10d, [rdi + rax + 8]       # arg
    mov     r11, [rip + g_e_sp]
    mov     rsi, [rip + g_e_stack_ptr]
    cmp     r11, 2048
    jae     .Le1_app_nopush
    mov     [rsi + r11*4], r10d
    inc     r11
    mov     [rip + g_e_sp], r11
.Le1_app_nopush:
    add     r8, r10
    mov     ebx, [rdi + rax + 4]        # fn
    dec     rcx
    jnz     .Le1_loop
    jmp     .Le1_done
.Le1_const:
    mov     r10d, [rdi + rax + 8]       # payload
    add     r8, r10
    mov     r11, [rip + g_e_sp]
    test    r11, r11
    jz      .Le1_const_next
    dec     r11
    mov     [rip + g_e_sp], r11
    mov     rsi, [rip + g_e_stack_ptr]
    mov     ebx, [rsi + r11*4]
    dec     rcx
    jnz     .Le1_loop
    jmp     .Le1_done
.Le1_const_next:
    mov     ebx, [rdi + rax + 4]
    dec     rcx
    jnz     .Le1_loop
    jmp     .Le1_done
.Le1_lam:
    mov     r10d, [rdi + rax + 8]
    lea     r8, [r8 + r10*2 + 1]
    mov     ebx, [rdi + rax + 4]
    dec     rcx
    jnz     .Le1_loop
    jmp     .Le1_done
.Le1_for:
    mov     r10d, [rdi + rax + 8]
    lea     r8, [r8 + r10*2 + 3]
    mov     ebx, [rdi + rax + 4]
    dec     rcx
    jnz     .Le1_loop
    jmp     .Le1_done
.Le1_mdata:
    inc     r8
    mov     ebx, [rdi + rax + 4]
    dec     rcx
    jnz     .Le1_loop
    jmp     .Le1_done
.Le1_leaf:
    mov     r10d, [rdi + rax + 8]
    add     r8, r10
    mov     r11, [rip + g_e_sp]
    test    r11, r11
    jz      .Le1_leaf_next
    dec     r11
    mov     [rip + g_e_sp], r11
    mov     rsi, [rip + g_e_stack_ptr]
    mov     ebx, [rsi + r11*4]
    dec     rcx
    jnz     .Le1_loop
    jmp     .Le1_done
.Le1_leaf_next:
    mov     ebx, [rdi + rax + 4]
    dec     rcx
    jnz     .Le1_loop
.Le1_done:
    mov     rax, r8
    pop     rbx
    ret

# E.2: Register-pinned r12=arena, r13=stack_base, r14=sp + centralized JT
.align 16
exp_e_reg_jt:
    push    rbx
    push    r12
    push    r13
    push    r14
    push    r15
    mov     r12, rdi                    # arena base pinned in r12
    mov     r13, rsi                    # stack base pinned in r13
    xor     r14, r14                    # sp pinned in r14
    lea     r15, [rip + e2_jt]          # JT base pinned in r15
    xor     r8, r8                      # checksum
    xor     ebx, ebx                    # cur_id
    mov     rcx, rdx                    # steps
.align 16
.Le2_loop:
    mov     rax, rbx
    shl     rax, 5
    mov     r9d, [r12 + rax]
    movsxd  r11, dword ptr [r15 + r9*4]
    add     r11, r15
    jmp     r11
.Le2_app:
    mov     r10d, [r12 + rax + 8]
    cmp     r14, 2048
    jae     .Le2_app_np
    mov     [r13 + r14*4], r10d
    inc     r14
.Le2_app_np:
    add     r8, r10
    mov     ebx, [r12 + rax + 4]
    dec     rcx
    jnz     .Le2_loop
    jmp     .Le2_done
.Le2_const:
    mov     r10d, [r12 + rax + 8]
    add     r8, r10
    test    r14, r14
    jz      .Le2_cn
    dec     r14
    mov     ebx, [r13 + r14*4]
    dec     rcx
    jnz     .Le2_loop
    jmp     .Le2_done
.Le2_cn:
    mov     ebx, [r12 + rax + 4]
    dec     rcx
    jnz     .Le2_loop
    jmp     .Le2_done
.Le2_lam:
    mov     r10d, [r12 + rax + 8]
    lea     r8, [r8 + r10*2 + 1]
    mov     ebx, [r12 + rax + 4]
    dec     rcx
    jnz     .Le2_loop
    jmp     .Le2_done
.Le2_for:
    mov     r10d, [r12 + rax + 8]
    lea     r8, [r8 + r10*2 + 3]
    mov     ebx, [r12 + rax + 4]
    dec     rcx
    jnz     .Le2_loop
    jmp     .Le2_done
.Le2_mdata:
    inc     r8
    mov     ebx, [r12 + rax + 4]
    dec     rcx
    jnz     .Le2_loop
    jmp     .Le2_done
.Le2_leaf:
    mov     r10d, [r12 + rax + 8]
    add     r8, r10
    test    r14, r14
    jz      .Le2_ln
    dec     r14
    mov     ebx, [r13 + r14*4]
    dec     rcx
    jnz     .Le2_loop
    jmp     .Le2_done
.Le2_ln:
    mov     ebx, [r12 + rax + 4]
    dec     rcx
    jnz     .Le2_loop
.Le2_done:
    mov     rax, r8
    pop     r15
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    ret

# E.3: Register-pinned r12/r13/r14 + Fast-Path Peeled (APP/CONST inline!) + Threaded Dispatch
.align 16
exp_e_peeled_threaded:
    push    rbx
    push    r12
    push    r13
    push    r14
    push    r15
    mov     r12, rdi                    # arena base
    mov     r13, rsi                    # stack base
    xor     r14, r14                    # sp
    lea     r15, [rip + e3_jt]          # JT base
    xor     r8, r8                      # checksum
    xor     ebx, ebx                    # cur_id
    mov     rcx, rdx                    # steps
.align 16
.Le3_loop:
    mov     rax, rbx
    shl     rax, 5
    mov     r9d, [r12 + rax]
    # Fast-path peel: 65% of nodes are APP (tag=4), 15% are CONST (tag=3)
    # Direct conditional branches avoid indirect BTB miss completely!
    cmp     r9d, 4
    je      .Le3_app
    cmp     r9d, 3
    je      .Le3_const
    movsxd  r11, dword ptr [r15 + r9*4]
    add     r11, r15
    jmp     r11
.align 16
.Le3_app:
    mov     r10d, [r12 + rax + 8]
    cmp     r14, 2048
    jae     .Le3_app_np
    mov     [r13 + r14*4], r10d
    inc     r14
.Le3_app_np:
    add     r8, r10
    mov     ebx, [r12 + rax + 4]
    dec     rcx
    jz      .Le3_done
    # Threaded next-tag check right inside APP (APP->APP is the #1 transition!)
    mov     rax, rbx
    shl     rax, 5
    mov     r9d, [r12 + rax]
    cmp     r9d, 4
    je      .Le3_app
    cmp     r9d, 3
    je      .Le3_const
    movsxd  r11, dword ptr [r15 + r9*4]
    add     r11, r15
    jmp     r11
.align 16
.Le3_const:
    mov     r10d, [r12 + rax + 8]
    add     r8, r10
    test    r14, r14
    jz      .Le3_cn
    dec     r14
    mov     ebx, [r13 + r14*4]
    dec     rcx
    jnz     .Le3_loop
    jmp     .Le3_done
.Le3_cn:
    mov     ebx, [r12 + rax + 4]
    dec     rcx
    jnz     .Le3_loop
    jmp     .Le3_done
.Le3_lam:
    mov     r10d, [r12 + rax + 8]
    lea     r8, [r8 + r10*2 + 1]
    mov     ebx, [r12 + rax + 4]
    dec     rcx
    jnz     .Le3_loop
    jmp     .Le3_done
.Le3_for:
    mov     r10d, [r12 + rax + 8]
    lea     r8, [r8 + r10*2 + 3]
    mov     ebx, [r12 + rax + 4]
    dec     rcx
    jnz     .Le3_loop
    jmp     .Le3_done
.Le3_mdata:
    inc     r8
    mov     ebx, [r12 + rax + 4]
    dec     rcx
    jnz     .Le3_loop
    jmp     .Le3_done
.Le3_leaf:
    mov     r10d, [r12 + rax + 8]
    add     r8, r10
    test    r14, r14
    jz      .Le3_ln
    dec     r14
    mov     ebx, [r13 + r14*4]
    dec     rcx
    jnz     .Le3_loop
    jmp     .Le3_done
.Le3_ln:
    mov     ebx, [r12 + rax + 4]
    dec     rcx
    jnz     .Le3_loop
.Le3_done:
    mov     rax, r8
    pop     r15
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    ret

# =============================================================================
# _start — Main Benchmark Harness
# =============================================================================
.globl _start
_start:
    # Seed RNG
    mov     rax, 0xCAFEBABE12345678
    mov     [rip + g_rng_state], rax

    PRINT_LIT s_banner, 305

    # =========================================================================
    # RUN EXP A1: NDJSON Structural Scanner (32 MiB)
    # =========================================================================
    PRINT_LIT s_exp_a1, 69
    mov     rdi, EXP_A1_SIZE
    call    alloc_mem
    mov     r12, rax                    # buf

    # Fill 32 MiB with repeating 64B realistic NDJSON template
    xor     rcx, rcx
    lea     rsi, [rip + s_ndjson_tmpl]
    movdqu  xmm0, [rsi]
    movdqu  xmm1, [rsi + 16]
    movdqu  xmm2, [rsi + 32]
    movdqu  xmm3, [rsi + 48]
.Lfill_a1:
    movdqa  [r12 + rcx],      xmm0
    movdqa  [r12 + rcx + 16], xmm1
    movdqa  [r12 + rcx + 32], xmm2
    movdqa  [r12 + rcx + 48], xmm3
    add     rcx, 64
    cmp     rcx, EXP_A1_SIZE
    jb      .Lfill_a1

    # Warmup + 5 runs: A1.1 (16B SSE2)
    mov     rdi, r12
    mov     rsi, EXP_A1_SIZE
    call    exp_a1_sse16
    mov     r13, rax                    # golden checksum
    xor     r14d, r14d
.La1_1_run:
    call    now_ns
    mov     rbx, rax
    mov     rdi, r12
    mov     rsi, EXP_A1_SIZE
    call    exp_a1_sse16
    call    now_ns
    sub     rax, rbx
    lea     rcx, [rip + g_times]
    mov     [rcx + r14*8], rax
    inc     r14d
    cmp     r14d, NUM_RUNS
    jb      .La1_1_run
    lea     rdi, [rip + g_times]
    call    sort5_median
    mov     r15, rax                    # base_ns
    lea     rdi, [rip + s_a1_sse16]
    mov     rsi, 38
    mov     rdx, r15
    mov     rcx, EXP_A1_SIZE
    mov     r8, r15
    mov     r9, 1
    call    report_throughput

    # Warmup + 5 runs: A1.2 (32B 2x-Unrolled SSE2)
    mov     rdi, r12
    mov     rsi, EXP_A1_SIZE
    call    exp_a1_sse32
    xor     r14d, r14d
.La1_2_run:
    call    now_ns
    mov     rbx, rax
    mov     rdi, r12
    mov     rsi, EXP_A1_SIZE
    call    exp_a1_sse32
    mov     rbp, rax
    call    now_ns
    sub     rax, rbx
    lea     rcx, [rip + g_times]
    mov     [rcx + r14*8], rax
    inc     r14d
    cmp     r14d, NUM_RUNS
    jb      .La1_2_run
    lea     rdi, [rip + g_times]
    call    sort5_median
    xor     r9d, r9d
    cmp     rbp, r13
    sete    r9b
    lea     rdi, [rip + s_a1_sse32]
    mov     rsi, 38
    mov     rdx, rax
    mov     rcx, EXP_A1_SIZE
    mov     r8, r15
    call    report_throughput

    mov     rdi, r12
    mov     rsi, EXP_A1_SIZE
    call    free_mem

    # =========================================================================
    # RUN EXP A2: Decimal u32 Parser (4M integers, 1..8 digits)
    # =========================================================================
    PRINT_LIT s_exp_a2, 74
    mov     rdi, EXP_A2_BUF_SIZE
    call    alloc_mem
    mov     r12, rax                    # ascii buf

    # Generate 4M realistic Mathlib IDs (mix of 1..8 digits: mostly 6-8 digits like 24183921)
    mov     r13, r12                    # write ptr
    mov     r14, EXP_A2_COUNT
.Lgen_a2:
    call    rng_next
    # Choose magnitude: 75% in 0..35,000,000 (7-8 digits), 25% in 0..9999 (1-4 digits)
    test    rax, 3
    jz      .Lgen_a2_small
    shr     rax, 8
    xor     edx, edx
    mov     rcx, 35000000
    div     rcx
    mov     rax, rdx
    jmp     .Lgen_a2_fmt
.Lgen_a2_small:
    shr     rax, 8
    and     eax, 0x1FFF                 # 0..8191
.Lgen_a2_fmt:
    # Format eax as decimal into temp stack, then copy to [r13]
    lea     rbx, [rip + g_print_buf + 32]
    test    eax, eax
    jnz     .Lgen_a2_d
    dec     rbx
    mov     byte ptr [rbx], '0'
    jmp     .Lgen_a2_cp
.Lgen_a2_d:
    test    eax, eax
    jz      .Lgen_a2_cp
    xor     edx, edx
    mov     ecx, 10
    div     ecx
    add     dl, '0'
    dec     rbx
    mov     [rbx], dl
    jmp     .Lgen_a2_d
.Lgen_a2_cp:
    lea     rcx, [rip + g_print_buf + 32]
.Lgen_a2_cpl:
    mov     al, [rbx]
    mov     [r13], al
    inc     rbx
    inc     r13
    cmp     rbx, rcx
    jb      .Lgen_a2_cpl
    mov     byte ptr [r13], ','
    inc     r13
    dec     r14
    jnz     .Lgen_a2
    # Pad 16 zero bytes at end for safe unaligned 8B loads
    mov     qword ptr [r13], 0
    mov     qword ptr [r13 + 8], 0

    # A2.1: Scalar
    mov     rdi, r12
    mov     rsi, EXP_A2_COUNT
    call    exp_a2_scalar
    mov     r13, rax                    # golden checksum
    xor     r14d, r14d
.La2_1_run:
    call    now_ns
    mov     rbx, rax
    mov     rdi, r12
    mov     rsi, EXP_A2_COUNT
    call    exp_a2_scalar
    call    now_ns
    sub     rax, rbx
    lea     rcx, [rip + g_times]
    mov     [rcx + r14*8], rax
    inc     r14d
    cmp     r14d, NUM_RUNS
    jb      .La2_1_run
    lea     rdi, [rip + g_times]
    call    sort5_median
    mov     r15, rax                    # base_ns
    lea     rdi, [rip + s_a2_scal]
    mov     rsi, 38
    mov     rdx, r15
    mov     rcx, EXP_A2_COUNT
    mov     r8, r15
    mov     r9, 1
    call    report_latency

    # A2.2: SWAR 8-digit
    mov     rdi, r12
    mov     rsi, EXP_A2_COUNT
    call    exp_a2_swar
    xor     r14d, r14d
.La2_2_run:
    call    now_ns
    mov     rbx, rax
    mov     rdi, r12
    mov     rsi, EXP_A2_COUNT
    call    exp_a2_swar
    mov     rbp, rax
    call    now_ns
    sub     rax, rbx
    lea     rcx, [rip + g_times]
    mov     [rcx + r14*8], rax
    inc     r14d
    cmp     r14d, NUM_RUNS
    jb      .La2_2_run
    lea     rdi, [rip + g_times]
    call    sort5_median
    xor     r9d, r9d
    cmp     rbp, r13
    sete    r9b
    lea     rdi, [rip + s_a2_swar]
    mov     rsi, 38
    mov     rdx, rax
    mov     rcx, EXP_A2_COUNT
    mov     r8, r15
    call    report_latency

    # A2.3: SSSE3 pmaddubsw+pmaddwd
    mov     rdi, r12
    mov     rsi, EXP_A2_COUNT
    call    exp_a2_ssse3
    xor     r14d, r14d
.La2_3_run:
    call    now_ns
    mov     rbx, rax
    mov     rdi, r12
    mov     rsi, EXP_A2_COUNT
    call    exp_a2_ssse3
    mov     rbp, rax
    call    now_ns
    sub     rax, rbx
    lea     rcx, [rip + g_times]
    mov     [rcx + r14*8], rax
    inc     r14d
    cmp     r14d, NUM_RUNS
    jb      .La2_3_run
    lea     rdi, [rip + g_times]
    call    sort5_median
    xor     r9d, r9d
    cmp     rbp, r13
    sete    r9b
    lea     rdi, [rip + s_a2_ssse3]
    mov     rsi, 38
    mov     rdx, rax
    mov     rcx, EXP_A2_COUNT
    mov     r8, r15
    call    report_latency

    mov     rdi, r12
    mov     rsi, EXP_A2_BUF_SIZE
    call    free_mem

    # =========================================================================
    # RUN EXP B: 256 MiB (64M-slot) EXPR_HT Probe & Insert
    # =========================================================================
    PRINT_LIT s_exp_b, 79
    mov     rdi, EXP_B_BYTES
    call    alloc_mem
    mov     r12, rax                    # 256 MiB HT

    # Allocate query array (2M x 4B = 8 MiB) & insert array (2M x 4B = 8 MiB)
    mov     rdi, EXP_B_QUERIES * 4
    call    alloc_mem
    mov     r13, rax                    # queries
    mov     rdi, EXP_B_INSERTS * 4
    call    alloc_mem
    mov     rbp, rax                    # insert keys

    # Populate 16M keys (ids 1..16,000,000) into 256 MiB HT using batched 8-way prefetch
    # Fast inline population loop
    mov     ebx, 1
.Lpop_b:
    mov     eax, ebx
    imul    ecx, eax, 0x9E3779B1
    mov     r10d, ecx
    and     r10d, 0xFE000000
    or      r10d, eax
    and     ecx, EXP_B_MASK
.Lpop_b_pr:
    cmp     dword ptr [r12 + rcx*4], 0
    je      .Lpop_b_put
    inc     ecx
    and     ecx, EXP_B_MASK
    jmp     .Lpop_b_pr
.Lpop_b_put:
    mov     [r12 + rcx*4], r10d
    inc     ebx
    cmp     ebx, EXP_B_POP
    jbe     .Lpop_b

    # Build 2M queries: 50% hits (1..16M), 50% misses (16M+1..32M)
    xor     ebx, ebx
.Lq_b:
    call    rng_next
    and     eax, 0x01FFFFFF             # 0..33M
    inc     eax
    cmp     eax, 32000000
    jbe     .Lq_b_ok
    sub     eax, 16000000
.Lq_b_ok:
    mov     [r13 + rbx*4], eax
    inc     ebx
    cmp     ebx, EXP_B_QUERIES
    jb      .Lq_b

    # Build 2M fresh insert keys (20,000,001 .. 22,000,000, shuffled)
    xor     ebx, ebx
.Li_b:
    lea     eax, [ebx + 20000001]
    mov     [rbp + rbx*4], eax
    inc     ebx
    cmp     ebx, EXP_B_INSERTS
    jb      .Li_b

    # B.1: Probe Scalar
    mov     rdi, r12
    mov     rsi, r13
    mov     rdx, EXP_B_QUERIES
    call    exp_b_probe_scalar
    push    rax                         # save golden probe checksum on stack
    xor     r14d, r14d
.Lb1_run:
    call    now_ns
    mov     rbx, rax
    mov     rdi, r12
    mov     rsi, r13
    mov     rdx, EXP_B_QUERIES
    call    exp_b_probe_scalar
    call    now_ns
    sub     rax, rbx
    lea     rcx, [rip + g_times]
    mov     [rcx + r14*8], rax
    inc     r14d
    cmp     r14d, NUM_RUNS
    jb      .Lb1_run
    lea     rdi, [rip + g_times]
    call    sort5_median
    mov     r15, rax                    # base_ns
    lea     rdi, [rip + s_b_p_scal]
    mov     rsi, 38
    mov     rdx, r15
    mov     rcx, EXP_B_QUERIES
    mov     r8, r15
    mov     r9, 1
    call    report_latency

    # B.2: Probe Batched 4-way prefetcht0
    mov     rdi, r12
    mov     rsi, r13
    mov     rdx, EXP_B_QUERIES
    call    exp_b_probe_pf4
    xor     r14d, r14d
.Lb2_run:
    call    now_ns
    mov     rbx, rax
    mov     rdi, r12
    mov     rsi, r13
    mov     rdx, EXP_B_QUERIES
    call    exp_b_probe_pf4
    mov     [rip + g_last_chk], rax
    call    now_ns
    sub     rax, rbx
    lea     rcx, [rip + g_times]
    mov     [rcx + r14*8], rax
    inc     r14d
    cmp     r14d, NUM_RUNS
    jb      .Lb2_run
    lea     rdi, [rip + g_times]
    call    sort5_median
    xor     r9d, r9d
    mov     rcx, [rip + g_last_chk]
    cmp     rcx, [rsp]
    sete    r9b
    lea     rdi, [rip + s_b_p_pf4]
    mov     rsi, 38
    mov     rdx, rax
    mov     rcx, EXP_B_QUERIES
    mov     r8, r15
    call    report_latency

    # B.3: Probe Batched 8-way prefetcht0
    mov     rdi, r12
    mov     rsi, r13
    mov     rdx, EXP_B_QUERIES
    call    exp_b_probe_pf8
    xor     r14d, r14d
.Lb3_run:
    call    now_ns
    mov     rbx, rax
    mov     rdi, r12
    mov     rsi, r13
    mov     rdx, EXP_B_QUERIES
    call    exp_b_probe_pf8
    mov     [rip + g_last_chk], rax
    call    now_ns
    sub     rax, rbx
    lea     rcx, [rip + g_times]
    mov     [rcx + r14*8], rax
    inc     r14d
    cmp     r14d, NUM_RUNS
    jb      .Lb3_run
    lea     rdi, [rip + g_times]
    call    sort5_median
    xor     r9d, r9d
    mov     rcx, [rip + g_last_chk]
    cmp     rcx, [rsp]
    sete    r9b
    lea     rdi, [rip + s_b_p_pf8]
    mov     rsi, 38
    mov     rdx, rax
    mov     rcx, EXP_B_QUERIES
    mov     r8, r15
    call    report_latency
    pop     rax                         # discard golden probe checksum

    # B.4: Insert Scalar (into 256 MiB HT)
    xor     r14d, r14d
.Lb4_run:
    call    now_ns
    mov     rbx, rax
    mov     rdi, r12
    mov     rsi, rbp
    mov     rdx, EXP_B_INSERTS
    call    exp_b_insert_scalar
    mov     [rip + g_last_chk], rax
    call    now_ns
    sub     rax, rbx
    lea     rcx, [rip + g_times]
    mov     [rcx + r14*8], rax
    mov     rdi, r12
    mov     rsi, rbp
    mov     rdx, EXP_B_INSERTS
    call    exp_b_clear_keys
    inc     r14d
    cmp     r14d, NUM_RUNS
    jb      .Lb4_run
    mov     rax, [rip + g_last_chk]
    push    rax                         # save golden insert probe count
    lea     rdi, [rip + g_times]
    call    sort5_median
    mov     r15, rax                    # base_ns for insert
    lea     rdi, [rip + s_b_i_scal]
    mov     rsi, 38
    mov     rdx, r15
    mov     rcx, EXP_B_INSERTS
    mov     r8, r15
    mov     r9, 1
    call    report_latency

    # B.5: Insert Batched 8-way prefetcht0
    xor     r14d, r14d
.Lb5_run:
    call    now_ns
    mov     rbx, rax
    mov     rdi, r12
    mov     rsi, rbp
    mov     rdx, EXP_B_INSERTS
    call    exp_b_insert_pf8
    mov     [rip + g_last_chk], rax
    call    now_ns
    sub     rax, rbx
    lea     rcx, [rip + g_times]
    mov     [rcx + r14*8], rax
    mov     rdi, r12
    mov     rsi, rbp
    mov     rdx, EXP_B_INSERTS
    call    exp_b_clear_keys
    inc     r14d
    cmp     r14d, NUM_RUNS
    jb      .Lb5_run
    lea     rdi, [rip + g_times]
    call    sort5_median
    xor     r9d, r9d
    mov     rcx, [rip + g_last_chk]
    cmp     rcx, [rsp]
    sete    r9b
    lea     rdi, [rip + s_b_i_pf8]
    mov     rsi, 38
    mov     rdx, rax
    mov     rcx, EXP_B_INSERTS
    mov     r8, r15
    call    report_latency
    pop     rax                         # discard golden insert count

    mov     rdi, r12
    mov     rsi, EXP_B_BYTES
    call    free_mem
    mov     rdi, r13
    mov     rsi, EXP_B_QUERIES * 4
    call    free_mem
    mov     rdi, rbp
    mov     rsi, EXP_B_INSERTS * 4
    call    free_mem

    # =========================================================================
    # RUN EXP C: 512 KiB 2-Way Set-Associative APP_CACHE Lookup
    # =========================================================================
    PRINT_LIT s_exp_c, 72
    mov     rdi, EXP_C_BYTES
    call    alloc_mem
    mov     r12, rax                    # 512 KiB cache (for Murmur3)
    mov     rdi, EXP_C_BYTES
    call    alloc_mem
    mov     r13, rax                    # 512 KiB cache (for Fib64)
    mov     rdi, EXP_C_BYTES
    call    alloc_mem
    mov     rbp, rax                    # 512 KiB cache (for CRC32)
    mov     rdi, EXP_C_QUERIES * 8
    call    alloc_mem
    push    rax                         # [rsp] = queries (u64*)

    # Populate 24K keys into all 3 caches (using their respective hash functions)
    # and build 4M query stream with mixed way0/way1/miss distribution.
    # For clean identical checksum across hash functions, populate 16384 sets x 2 ways
    # with unique synthetic keys directly into each cache, and build queries from
    # a shared pool of 16384 keys where we insert the same (key -> val) into all 3!
    # Wait: different hashes map keys to different sets -> collisions differ slightly.
    # To guarantee 100% identical checksums AND exact cache behavior, let's verify
    # checksums within each hash family:
    #   C.1 (Murmur3) -> self-checked
    #   C.2 (Fib64 branchy) == C.3 (Fib64 branchless cmov) -> exact checksum match!
    #   C.4 (CRC32 branchless cmov) == C.5 (CRC32 SSE2) -> exact checksum match!
    # Populate 24,000 keys (load = 73% of 32,768 slots) into all 3 caches.
    mov     ebx, 1
.Lpop_c:
    # key = ((ebx*2654435761) << 32) | ebx
    mov     eax, ebx
    imul    eax, eax, 2654435761
    shl     rax, 32
    mov     edx, ebx
    or      rax, rdx                    # r10 = key
    mov     r10, rax
    mov     r11d, 42                    # cur_ep = 42
    test    ebx, 1
    jz      .Lpop_c_ep
    mov     r11d, 1                     # persistent epoch = 1
.Lpop_c_ep:
    # Insert into Murmur3 cache (r12)
    mov     eax, r10d
    mov     rcx, r10
    shr     rcx, 32
    imul    eax, eax, 0x85EBCA6B
    imul    ecx, ecx, 0xC2B2AE35
    xor     eax, ecx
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
    xor     eax, edx
    and     eax, EXP_C_SET_MASK
    shl     rax, 5
    cmp     dword ptr [r12 + rax + 12], 0
    jne     .Lpc_m_w1
    mov     [r12 + rax], r10
    mov     [r12 + rax + 8], ebx
    mov     [r12 + rax + 12], r11d
    jmp     .Lpc_fib
.Lpc_m_w1:
    mov     [r12 + rax + 16], r10
    mov     [r12 + rax + 24], ebx
    mov     [r12 + rax + 28], r11d

.Lpc_fib:
    # Insert into Fib64 cache (r13)
    mov     rcx, 0x9E3779B97F4A7C15
    mov     rax, r10
    imul    rax, rcx
    shr     rax, 50
    shl     rax, 5
    cmp     dword ptr [r13 + rax + 12], 0
    jne     .Lpc_f_w1
    mov     [r13 + rax], r10
    mov     [r13 + rax + 8], ebx
    mov     [r13 + rax + 12], r11d
    jmp     .Lpc_crc
.Lpc_f_w1:
    mov     [r13 + rax + 16], r10
    mov     [r13 + rax + 24], ebx
    mov     [r13 + rax + 28], r11d

.Lpc_crc:
    # Insert into CRC32 cache (rbp)
    xor     eax, eax
    crc32   rax, r10
    and     eax, EXP_C_SET_MASK
    shl     rax, 5
    cmp     dword ptr [rbp + rax + 12], 0
    jne     .Lpc_c_w1
    mov     [rbp + rax], r10
    mov     [rbp + rax + 8], ebx
    mov     [rbp + rax + 12], r11d
    jmp     .Lpc_nx
.Lpc_c_w1:
    mov     [rbp + rax + 16], r10
    mov     [rbp + rax + 24], ebx
    mov     [rbp + rax + 28], r11d

.Lpc_nx:
    inc     ebx
    cmp     ebx, 24000
    jbe     .Lpop_c

    # Generate 4M queries (75% in 1..24000, 25% in 24001..32000)
    mov     rsi, [rsp]                  # queries
    xor     ebx, ebx
.Lq_c:
    call    rng_next
    and     eax, 0x7FFF                 # 0..32767
    inc     eax
    mov     edx, eax
    imul    edx, edx, 2654435761
    shl     rdx, 32
    or      rdx, rax
    mov     [rsi + rbx*8], rdx
    inc     ebx
    cmp     ebx, EXP_C_QUERIES
    jb      .Lq_c

    # C.1: Branchy + Murmur3
    mov     rdi, r12
    mov     rsi, [rsp]
    mov     rdx, EXP_C_QUERIES
    mov     ecx, 42
    call    exp_c_branchy_murmur
    xor     r14d, r14d
.Lc1_run:
    call    now_ns
    mov     rbx, rax
    mov     rdi, r12
    mov     rsi, [rsp]
    mov     rdx, EXP_C_QUERIES
    mov     ecx, 42
    call    exp_c_branchy_murmur
    call    now_ns
    sub     rax, rbx
    lea     rcx, [rip + g_times]
    mov     [rcx + r14*8], rax
    inc     r14d
    cmp     r14d, NUM_RUNS
    jb      .Lc1_run
    lea     rdi, [rip + g_times]
    call    sort5_median
    mov     r15, rax                    # base_ns (Murmur3 branchy)
    lea     rdi, [rip + s_c_mur]
    mov     rsi, 38
    mov     rdx, r15
    mov     rcx, EXP_C_QUERIES
    mov     r8, r15
    mov     r9, 1
    call    report_latency

    # C.2: Branchy + Fib64
    mov     rdi, r13
    mov     rsi, [rsp]
    mov     rdx, EXP_C_QUERIES
    mov     ecx, 42
    call    exp_c_branchy_fib
    push    rax                         # [rsp] = golden Fib64 checksum, [rsp+8] = queries
    xor     r14d, r14d
.Lc2_run:
    call    now_ns
    mov     rbx, rax
    mov     rdi, r13
    mov     rsi, [rsp + 8]
    mov     rdx, EXP_C_QUERIES
    mov     ecx, 42
    call    exp_c_branchy_fib
    call    now_ns
    sub     rax, rbx
    lea     rcx, [rip + g_times]
    mov     [rcx + r14*8], rax
    inc     r14d
    cmp     r14d, NUM_RUNS
    jb      .Lc2_run
    lea     rdi, [rip + g_times]
    call    sort5_median
    lea     rdi, [rip + s_c_fib]
    mov     rsi, 38
    mov     rdx, rax
    mov     rcx, EXP_C_QUERIES
    mov     r8, r15
    mov     r9, 1
    call    report_latency

    # C.3: Branchless cmov + Fib64 (verified against C.2!)
    mov     rdi, r13
    mov     rsi, [rsp + 8]
    mov     rdx, EXP_C_QUERIES
    mov     ecx, 42
    call    exp_c_cmov_fib
    xor     r14d, r14d
.Lc3_run:
    call    now_ns
    mov     rbx, rax
    mov     rdi, r13
    mov     rsi, [rsp + 8]
    mov     rdx, EXP_C_QUERIES
    mov     ecx, 42
    call    exp_c_cmov_fib
    mov     [rip + g_last_chk], rax
    call    now_ns
    sub     rax, rbx
    lea     rcx, [rip + g_times]
    mov     [rcx + r14*8], rax
    inc     r14d
    cmp     r14d, NUM_RUNS
    jb      .Lc3_run
    lea     rdi, [rip + g_times]
    call    sort5_median
    xor     r9d, r9d
    mov     rcx, [rip + g_last_chk]
    cmp     rcx, [rsp]
    sete    r9b
    lea     rdi, [rip + s_c_cmov]
    mov     rsi, 38
    mov     rdx, rax
    mov     rcx, EXP_C_QUERIES
    mov     r8, r15
    call    report_latency
    pop     rax                         # pop golden Fib64 checksum

    # C.4: Branchless cmov + CRC32
    mov     rdi, rbp
    mov     rsi, [rsp]
    mov     rdx, EXP_C_QUERIES
    mov     ecx, 42
    call    exp_c_cmov_crc32
    push    rax                         # [rsp] = golden CRC32 checksum, [rsp+8] = queries
    xor     r14d, r14d
.Lc4_run:
    call    now_ns
    mov     rbx, rax
    mov     rdi, rbp
    mov     rsi, [rsp + 8]
    mov     rdx, EXP_C_QUERIES
    mov     ecx, 42
    call    exp_c_cmov_crc32
    call    now_ns
    sub     rax, rbx
    lea     rcx, [rip + g_times]
    mov     [rcx + r14*8], rax
    inc     r14d
    cmp     r14d, NUM_RUNS
    jb      .Lc4_run
    lea     rdi, [rip + g_times]
    call    sort5_median
    lea     rdi, [rip + s_c_crc]
    mov     rsi, 38
    mov     rdx, rax
    mov     rcx, EXP_C_QUERIES
    mov     r8, r15
    mov     r9, 1
    call    report_latency

    # C.5: SSE2 2-way + CRC32 (verified against C.4!)
    mov     rdi, rbp
    mov     rsi, [rsp + 8]
    mov     rdx, EXP_C_QUERIES
    mov     ecx, 42
    call    exp_c_sse2_crc32
    xor     r14d, r14d
.Lc5_run:
    call    now_ns
    mov     rbx, rax
    mov     rdi, rbp
    mov     rsi, [rsp + 8]
    mov     rdx, EXP_C_QUERIES
    mov     ecx, 42
    call    exp_c_sse2_crc32
    mov     [rip + g_last_chk], rax
    call    now_ns
    sub     rax, rbx
    lea     rcx, [rip + g_times]
    mov     [rcx + r14*8], rax
    inc     r14d
    cmp     r14d, NUM_RUNS
    jb      .Lc5_run
    lea     rdi, [rip + g_times]
    call    sort5_median
    xor     r9d, r9d
    mov     rcx, [rip + g_last_chk]
    cmp     rcx, [rsp]
    sete    r9b
    lea     rdi, [rip + s_c_simd]
    mov     rsi, 38
    mov     rdx, rax
    mov     rcx, EXP_C_QUERIES
    mov     r8, r15
    call    report_latency
    pop     rax                         # pop golden CRC32 checksum

    pop     rax                         # pop queries ptr
    mov     rdi, rax
    mov     rsi, EXP_C_QUERIES * 8
    call    free_mem
    mov     rdi, r12
    mov     rsi, EXP_C_BYTES
    call    free_mem
    mov     rdi, r13
    mov     rsi, EXP_C_BYTES
    call    free_mem
    mov     rdi, rbp
    mov     rsi, EXP_C_BYTES
    call    free_mem

    # =========================================================================
    # RUN EXP D: Bulk Zeroing (32 MiB & 512 KiB) vs O(1) Generation Epoch
    # =========================================================================
    PRINT_LIT s_exp_d, 81
    mov     rdi, EXP_D_BIG_BYTES
    call    alloc_mem
    mov     r12, rax                    # 32 MiB buffer

    # Pre-fault all 32 MiB pages
    mov     rdi, r12
    mov     rsi, EXP_D_BIG_BYTES
    call    exp_d_stosq

    # D.1: 32 MiB rep stosq
    xor     r14d, r14d
.Ld1_run:
    call    now_ns
    mov     rbx, rax
    mov     rdi, r12
    mov     rsi, EXP_D_BIG_BYTES
    call    exp_d_stosq
    call    now_ns
    sub     rax, rbx
    lea     rcx, [rip + g_times]
    mov     [rcx + r14*8], rax
    inc     r14d
    cmp     r14d, NUM_RUNS
    jb      .Ld1_run
    lea     rdi, [rip + g_times]
    call    sort5_median
    mov     r15, rax                    # base_ns (32 MiB)
    lea     rdi, [rip + s_d_stosq]
    mov     rsi, 38
    mov     rdx, r15
    mov     rcx, EXP_D_BIG_BYTES
    mov     r8, r15
    mov     r9, 1
    call    report_throughput

    # D.2: 32 MiB ERMS rep stosb
    xor     r14d, r14d
.Ld2_run:
    call    now_ns
    mov     rbx, rax
    mov     rdi, r12
    mov     rsi, EXP_D_BIG_BYTES
    call    exp_d_stosb
    call    now_ns
    sub     rax, rbx
    lea     rcx, [rip + g_times]
    mov     [rcx + r14*8], rax
    inc     r14d
    cmp     r14d, NUM_RUNS
    jb      .Ld2_run
    lea     rdi, [rip + g_times]
    call    sort5_median
    lea     rdi, [rip + s_d_stosb]
    mov     rsi, 38
    mov     rdx, rax
    mov     rcx, EXP_D_BIG_BYTES
    mov     r8, r15
    mov     r9, 1
    call    report_throughput

    # D.3: 32 MiB SSE2 movdqa
    xor     r14d, r14d
.Ld3_run:
    call    now_ns
    mov     rbx, rax
    mov     rdi, r12
    mov     rsi, EXP_D_BIG_BYTES
    call    exp_d_sse_movdqa
    call    now_ns
    sub     rax, rbx
    lea     rcx, [rip + g_times]
    mov     [rcx + r14*8], rax
    inc     r14d
    cmp     r14d, NUM_RUNS
    jb      .Ld3_run
    lea     rdi, [rip + g_times]
    call    sort5_median
    lea     rdi, [rip + s_d_sse]
    mov     rsi, 38
    mov     rdx, rax
    mov     rcx, EXP_D_BIG_BYTES
    mov     r8, r15
    mov     r9, 1
    call    report_throughput

    # D.4: 32 MiB SSE2 movntdq
    xor     r14d, r14d
.Ld4_run:
    call    now_ns
    mov     rbx, rax
    mov     rdi, r12
    mov     rsi, EXP_D_BIG_BYTES
    call    exp_d_sse_movntdq
    call    now_ns
    sub     rax, rbx
    lea     rcx, [rip + g_times]
    mov     [rcx + r14*8], rax
    inc     r14d
    cmp     r14d, NUM_RUNS
    jb      .Ld4_run
    lea     rdi, [rip + g_times]
    call    sort5_median
    lea     rdi, [rip + s_d_nt]
    mov     rsi, 38
    mov     rdx, rax
    mov     rcx, EXP_D_BIG_BYTES
    mov     r8, r15
    mov     r9, 1
    call    report_throughput

    # D.5..D.8: 512 KiB (L2/L3-resident) x 64 reps = 32 MiB total
    # D.5: 512 KiB rep stosq
    xor     r14d, r14d
.Ld5_run:
    call    now_ns
    mov     rbx, rax
    mov     ebp, EXP_D_SML_REPS
.Ld5_rep:
    mov     rdi, r12
    mov     rsi, EXP_D_SML_BYTES
    call    exp_d_stosq
    dec     ebp
    jnz     .Ld5_rep
    call    now_ns
    sub     rax, rbx
    lea     rcx, [rip + g_times]
    mov     [rcx + r14*8], rax
    inc     r14d
    cmp     r14d, NUM_RUNS
    jb      .Ld5_run
    lea     rdi, [rip + g_times]
    call    sort5_median
    mov     r15, rax                    # base_ns (512 KiB x 64)
    lea     rdi, [rip + s_d_s_stq]
    mov     rsi, 38
    mov     rdx, r15
    mov     rcx, EXP_D_BIG_BYTES
    mov     r8, r15
    mov     r9, 1
    call    report_throughput

    # D.6: 512 KiB ERMS rep stosb
    xor     r14d, r14d
.Ld6_run:
    call    now_ns
    mov     rbx, rax
    mov     ebp, EXP_D_SML_REPS
.Ld6_rep:
    mov     rdi, r12
    mov     rsi, EXP_D_SML_BYTES
    call    exp_d_stosb
    dec     ebp
    jnz     .Ld6_rep
    call    now_ns
    sub     rax, rbx
    lea     rcx, [rip + g_times]
    mov     [rcx + r14*8], rax
    inc     r14d
    cmp     r14d, NUM_RUNS
    jb      .Ld6_run
    lea     rdi, [rip + g_times]
    call    sort5_median
    lea     rdi, [rip + s_d_s_stb]
    mov     rsi, 38
    mov     rdx, rax
    mov     rcx, EXP_D_BIG_BYTES
    mov     r8, r15
    mov     r9, 1
    call    report_throughput

    # D.7: 512 KiB SSE2 movdqa
    xor     r14d, r14d
.Ld7_run:
    call    now_ns
    mov     rbx, rax
    mov     ebp, EXP_D_SML_REPS
.Ld7_rep:
    mov     rdi, r12
    mov     rsi, EXP_D_SML_BYTES
    call    exp_d_sse_movdqa
    dec     ebp
    jnz     .Ld7_rep
    call    now_ns
    sub     rax, rbx
    lea     rcx, [rip + g_times]
    mov     [rcx + r14*8], rax
    inc     r14d
    cmp     r14d, NUM_RUNS
    jb      .Ld7_run
    lea     rdi, [rip + g_times]
    call    sort5_median
    lea     rdi, [rip + s_d_s_sse]
    mov     rsi, 38
    mov     rdx, rax
    mov     rcx, EXP_D_BIG_BYTES
    mov     r8, r15
    mov     r9, 1
    call    report_throughput

    # D.8: 512 KiB SSE2 movntdq
    xor     r14d, r14d
.Ld8_run:
    call    now_ns
    mov     rbx, rax
    mov     ebp, EXP_D_SML_REPS
.Ld8_rep:
    mov     rdi, r12
    mov     rsi, EXP_D_SML_BYTES
    call    exp_d_sse_movntdq
    dec     ebp
    jnz     .Ld8_rep
    call    now_ns
    sub     rax, rbx
    lea     rcx, [rip + g_times]
    mov     [rcx + r14*8], rax
    inc     r14d
    cmp     r14d, NUM_RUNS
    jb      .Ld8_run
    lea     rdi, [rip + g_times]
    call    sort5_median
    lea     rdi, [rip + s_d_s_nt]
    mov     rsi, 38
    mov     rdx, rax
    mov     rcx, EXP_D_BIG_BYTES
    mov     r8, r15
    mov     r9, 1
    call    report_throughput

    # D.9 & D.10: Epoch check lookup overhead on 512 KiB table (32K x 16B)
    # Populate first 512 KiB of r12: 75% valid (val=idx+1, ep=7), 25% empty (val=0, ep=0)
    xor     ecx, ecx
.Lpop_d9:
    mov     rax, rcx
    shl     rax, 4
    test    ecx, 3
    jz      .Lpop_d9_e
    lea     edx, [ecx + 1]
    mov     [r12 + rax + 8], edx
    mov     dword ptr [r12 + rax + 12], 7
    jmp     .Lpop_d9_nx
.Lpop_d9_e:
    mov     dword ptr [r12 + rax + 8], 0
    mov     dword ptr [r12 + rax + 12], 0
.Lpop_d9_nx:
    inc     ecx
    cmp     ecx, 32768
    jb      .Lpop_d9

    # Use r12 + 1 MiB as 4M index array (16 MiB)
    lea     r13, [r12 + 1048576]
    xor     ebx, ebx
.Lgen_d9:
    call    rng_next
    and     eax, 32767
    mov     [r13 + rbx*4], eax
    inc     ebx
    cmp     ebx, EXP_D_LOOKUPS
    jb      .Lgen_d9

    # D.9: No epoch check
    mov     rdi, r12
    mov     rsi, r13
    mov     rdx, EXP_D_LOOKUPS
    call    exp_d_lookup_no_epoch
    mov     rbp, rax                    # golden checksum
    xor     r14d, r14d
.Ld9_run:
    call    now_ns
    mov     rbx, rax
    mov     rdi, r12
    mov     rsi, r13
    mov     rdx, EXP_D_LOOKUPS
    call    exp_d_lookup_no_epoch
    call    now_ns
    sub     rax, rbx
    lea     rcx, [rip + g_times]
    mov     [rcx + r14*8], rax
    inc     r14d
    cmp     r14d, NUM_RUNS
    jb      .Ld9_run
    lea     rdi, [rip + g_times]
    call    sort5_median
    mov     r15, rax
    lea     rdi, [rip + s_d_ep_no]
    mov     rsi, 38
    mov     rdx, r15
    mov     rcx, EXP_D_LOOKUPS
    mov     r8, r15
    mov     r9, 1
    call    report_latency

    # D.10: With epoch check
    xor     r14d, r14d
.Ld10_run:
    call    now_ns
    mov     rbx, rax
    mov     rdi, r12
    mov     rsi, r13
    mov     rdx, EXP_D_LOOKUPS
    mov     ecx, 7
    call    exp_d_lookup_with_epoch
    mov     [rip + g_last_chk], rax
    call    now_ns
    sub     rax, rbx
    lea     rcx, [rip + g_times]
    mov     [rcx + r14*8], rax
    inc     r14d
    cmp     r14d, NUM_RUNS
    jb      .Ld10_run
    lea     rdi, [rip + g_times]
    call    sort5_median
    xor     r9d, r9d
    mov     rcx, [rip + g_last_chk]
    cmp     rcx, rbp
    sete    r9b
    lea     rdi, [rip + s_d_ep_yes]
    mov     rsi, 38
    mov     rdx, rax
    mov     rcx, EXP_D_LOOKUPS
    mov     r8, r15
    call    report_latency

    mov     rdi, r12
    mov     rsi, EXP_D_BIG_BYTES
    call    free_mem

    # =========================================================================
    # RUN EXP E: Explicit-Stack WHNF/Expr Dispatch Loop (4M nodes)
    # =========================================================================
    PRINT_LIT s_exp_e, 78
    mov     rdi, EXP_E_NODES * 32       # 8 MiB Expr arena
    call    alloc_mem
    mov     r12, rax
    mov     rdi, 16384                  # 4K u32 explicit stack
    call    alloc_mem
    mov     r13, rax

    # Populate 256K Expr nodes with realistic Mathlib tag distribution:
    #   0..64  (65%): APP   (tag=4)
    #   65..79 (15%): CONST (tag=3)
    #   80..87 ( 8%): BVAR  (tag=0)
    #   88..91 ( 4%): LAM   (tag=5)
    #   92..95 ( 4%): MDATA (tag=7)
    #   96..97 ( 2%): FORALL(tag=6)
    #   98..99 ( 2%): SORT  (tag=2)
    xor     ebx, ebx
.Lgen_e:
    call    rng_next
    mov     rcx, rax
    xor     edx, edx
    mov     r8, 100
    div     r8                          # rdx = 0..99
    mov     eax, 4                      # APP
    cmp     edx, 65
    jb      .Lge_tag
    mov     eax, 3                      # CONST
    cmp     edx, 80
    jb      .Lge_tag
    mov     eax, 0                      # BVAR
    cmp     edx, 88
    jb      .Lge_tag
    mov     eax, 5                      # LAM
    cmp     edx, 92
    jb      .Lge_tag
    mov     eax, 7                      # MDATA
    cmp     edx, 96
    jb      .Lge_tag
    mov     eax, 6                      # FORALL
    cmp     edx, 98
    jb      .Lge_tag
    mov     eax, 2                      # SORT
.Lge_tag:
    mov     r9, rbx
    shl     r9, 5
    mov     [r12 + r9], eax             # tag
    # next/fn = pseudo-random node in 0..262143
    mov     r10, rcx
    shr     r10, 16
    and     r10d, EXP_E_NODES - 1
    mov     [r12 + r9 + 4], r10d        # a (fn/next)
    mov     r11, rcx
    shr     r11, 36
    and     r11d, EXP_E_NODES - 1
    mov     [r12 + r9 + 8], r11d        # b (arg/payload)
    inc     ebx
    cmp     ebx, EXP_E_NODES
    jb      .Lgen_e

    # E.1: Mem-spilled switch (wasm2c model)
    mov     rdi, r12
    mov     rsi, r13
    mov     rdx, EXP_E_STEPS
    call    exp_e_mem_switch
    mov     rbp, rax                    # golden checksum
    xor     r14d, r14d
.Le1_run:
    call    now_ns
    mov     rbx, rax
    mov     rdi, r12
    mov     rsi, r13
    mov     rdx, EXP_E_STEPS
    call    exp_e_mem_switch
    call    now_ns
    sub     rax, rbx
    lea     rcx, [rip + g_times]
    mov     [rcx + r14*8], rax
    inc     r14d
    cmp     r14d, NUM_RUNS
    jb      .Le1_run
    lea     rdi, [rip + g_times]
    call    sort5_median
    mov     r15, rax                    # base_ns
    lea     rdi, [rip + s_e_mem]
    mov     rsi, 38
    mov     rdx, r15
    mov     rcx, EXP_E_STEPS
    mov     r8, r15
    mov     r9, 1
    call    report_latency

    # E.2: Reg-pinned central JT
    mov     rdi, r12
    mov     rsi, r13
    mov     rdx, EXP_E_STEPS
    call    exp_e_reg_jt
    xor     r14d, r14d
.Le2_run:
    call    now_ns
    mov     rbx, rax
    mov     rdi, r12
    mov     rsi, r13
    mov     rdx, EXP_E_STEPS
    call    exp_e_reg_jt
    mov     [rip + g_last_chk], rax
    call    now_ns
    sub     rax, rbx
    lea     rcx, [rip + g_times]
    mov     [rcx + r14*8], rax
    inc     r14d
    cmp     r14d, NUM_RUNS
    jb      .Le2_run
    lea     rdi, [rip + g_times]
    call    sort5_median
    xor     r9d, r9d
    mov     rcx, [rip + g_last_chk]
    cmp     rcx, rbp
    sete    r9b
    lea     rdi, [rip + s_e_reg]
    mov     rsi, 38
    mov     rdx, rax
    mov     rcx, EXP_E_STEPS
    mov     r8, r15
    call    report_latency

    # E.3: Reg-pinned fast-path peeled + threaded
    mov     rdi, r12
    mov     rsi, r13
    mov     rdx, EXP_E_STEPS
    call    exp_e_peeled_threaded
    xor     r14d, r14d
.Le3_run:
    call    now_ns
    mov     rbx, rax
    mov     rdi, r12
    mov     rsi, r13
    mov     rdx, EXP_E_STEPS
    call    exp_e_peeled_threaded
    mov     [rip + g_last_chk], rax
    call    now_ns
    sub     rax, rbx
    lea     rcx, [rip + g_times]
    mov     [rcx + r14*8], rax
    inc     r14d
    cmp     r14d, NUM_RUNS
    jb      .Le3_run
    lea     rdi, [rip + g_times]
    call    sort5_median
    xor     r9d, r9d
    mov     rcx, [rip + g_last_chk]
    cmp     rcx, rbp
    sete    r9b
    lea     rdi, [rip + s_e_peel]
    mov     rsi, 38
    mov     rdx, rax
    mov     rcx, EXP_E_STEPS
    mov     r8, r15
    call    report_latency

    mov     rdi, r12
    mov     rsi, EXP_E_NODES * 32
    call    free_mem
    mov     rdi, r13
    mov     rsi, 16384
    call    free_mem

    PRINT_LIT s_done, 70
    xor     edi, edi
    mov     eax, SYS_EXIT
    syscall
