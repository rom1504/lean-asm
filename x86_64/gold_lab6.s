.intel_syntax noprefix

# =============================================================================
# gold_lab6.s — Wave 20 Track 7: Hand-Written x86_64 Assembly Opportunity Lab 6
#               (4+ GB Frontier & Next-Gen Architecture)
#
# Standalone zero-libc Linux x86_64 microbenchmark suite targeting 2.5-4.0+ GB
# Mathlib architectural breakthroughs on Ivy Bridge Xeon E3-1245 V2.
#
# Target ISA: Baseline x86_64 + SSE2 + SSSE3 + SSE4.1 + SSE4.2 + POPCNT + ERMS
#             (100% Ivy Bridge safe; NO AVX2, NO BMI1/BMI2).
#
# Build & Run:
#   as -o /tmp/gold_lab6.o x86_64/gold_lab6.s
#   ld -o /tmp/gold_lab6 /tmp/gold_lab6.o
#   /tmp/gold_lab6
#
# Experiments:
#   Exp A:  Full 16B Hot-Cold Split Expr Arena Prototype on Realistic Mathlib DAG
#           (512K L3-cliff, 8M Mathlib, 32M 4GB-frontier; mixed infer/whnf/defeq;
#            32B monolithic vs 16B byte-tag vs 16B 4-bit tag-packed in a/b)
#   Exp B:  clone(CLONE_VM) Worker Pool w/ r14 TLS Cache Base + Lock-Free Guided
#           Work-Stealing (lock xadd) vs fork() COW over 2 GiB Resident Arena
#           (8 workers, realistic 64 MiB/worker Phase 2 cache dirtying)
#   Exp C:  Branchless/SIMD Level Normalization & level_is_geq Fast-Path
#           (tag-packed u64 (base, offset) + branchless cmov/setcc + 4-way SSE2
#            lvl_list_eq vs current scalar recursive/branchy implementation)
#   Exp D:  Pipelined Streaming Phase 1 (8-thread pread() into 256 KiB / 64 KiB
#           L2-resident buffers + SSSE3 tokenize vs mmap demand-paging &
#           mmap(MAP_POPULATE) on real 1.96 GB Bochner.Basic.ndjson)
# =============================================================================

.equ SYS_READ,            0
.equ SYS_WRITE,           1
.equ SYS_OPEN,            2
.equ SYS_CLOSE,           3
.equ SYS_FSTAT,           5
.equ SYS_MMAP,            9
.equ SYS_MUNMAP,          11
.equ SYS_PREAD64,         17
.equ SYS_CLONE,           56
.equ SYS_FORK,            57
.equ SYS_EXIT,            60
.equ SYS_WAIT4,           61
.equ SYS_GETRUSAGE,       98
.equ SYS_FUTEX,           202
.equ SYS_CLOCK_GETTIME,   228
.equ SYS_EXIT_GROUP,      231

.equ O_RDONLY,            0
.equ STAT_SIZE_OFF,       48
.equ CLOCK_MONOTONIC,     1
.equ RUSAGE_SELF,         0
.equ RUSAGE_CHILDREN,     -1
.equ RUSAGE_MINFLT_OFF,   64

.equ PROT_READ,           1
.equ PROT_RW,             3             # PROT_READ | PROT_WRITE
.equ MAP_PRIVATE,         0x02
.equ MAP_PRIV_ANON,       0x22          # MAP_PRIVATE | MAP_ANONYMOUS
.equ MAP_SHARED_ANON,     0x21          # MAP_SHARED  | MAP_ANONYMOUS
.equ MAP_POPULATE,        0x8000

.equ CLONE_THREAD_FLAGS,  0x10F00       # VM | FS | FILES | SIGHAND | THREAD
.equ FUTEX_WAIT_PRIVATE,  128
.equ FUTEX_WAKE_PRIVATE,  129

.equ NUM_RUNS,            5
.equ NUM_WORKERS,         8
.equ STACK_SZ,            65536         # 64 KiB per thread stack

# --- Exp A constants ---
.equ EXP_A_NODES_512K,    524288        # 512K: 32B=16MiB (>L3), 16B=8MiB (<=L3)
.equ EXP_A_NODES_8M,      8388608       # 8M:   32B=256MiB, 16B=128MiB
.equ EXP_A_NODES_32M,     33554432      # 32M:  32B=1024MiB, 16B=512MiB
.equ EXP_A_STEPS,         4000000       # 4M mixed infer/whnf/defeq node visits

.equ TAG_APP,             0
.equ TAG_LAM,             1
.equ TAG_FORALL,          2
.equ TAG_CONST,           3
.equ TAG_LET,             4

# --- Exp B constants ---
.equ EXP_B_ARENA_BYTES,   0x80000000    # 2 GiB resident read-only arena
.equ EXP_B_READ_MASK,     0x7FFFFFF8    # 8-byte aligned mask within 2 GiB
.equ EXP_B_CACHE_64M,     67108864      # 64 MiB per worker (TRANS/WHNF/INFER/DEFEQ)
.equ EXP_B_DECLS,         32768         # 32K declarations w/ skewed Mathlib cost
.equ EXP_B_MAX_CHUNKS,    256           # Precomputed reverse-guided chunk table

# --- Exp C constants ---
.equ EXP_C_LEVELS,        4096          # Level arena nodes
.equ EXP_C1_QUERIES,      4000000       # 4M level_is_geq queries
.equ EXP_C2_QUERIES,      4000000       # 4M 4-level Const lvl_list_eq queries
.equ LVL_ZERO,            0
.equ LVL_SUCC,            1
.equ LVL_MAX,             2
.equ LVL_IMAX,            3
.equ LVL_PARAM,           4

# --- Exp D constants ---
.equ EXP_D_BUF_256K,      262144        # 256 KiB per-thread L2-sized buffer
.equ EXP_D_BUF_64K,       65536         # 64 KiB per-thread L1/L2 buffer
.equ EXP_D_SYNTH_SZ,      1610612736    # 1.5 GiB fallback if corpus missing

.section .rodata
s_banner:
    .ascii "===========================================================================\n"
    .ascii " Wave 20 Track 7 — Hand-Written x86_64 Assembly Opportunity Lab (Round 6)\n"
    .ascii " 4+ GB Frontier & Next-Gen Architecture | Zero-Libc | SSE2/SSSE3/SSE4.2\n"
    .ascii "===========================================================================\n\n"
.equ s_banner_len, . - s_banner

s_exp_a:
    .ascii "[Exp A]  16B Hot-Cold Split Expr Arena on Realistic Mathlib Mixed DAG\n"
    .ascii "         (4M mixed infer/whnf/defeq visits, ~9.4% cold reads, median of 5)\n"
.equ s_exp_a_len, . - s_exp_a
s_a1_hdr:   .ascii "  -- A1: 512K-Node L3-Cliff DAG (32B=16M > L3, 16B=8M fits L3!) --\n"
.equ s_a1_hdr_len, . - s_a1_hdr
s_a1_32:    .ascii "  A1.1  32B Monolithic (16 MiB)   : "
s_a1_16b:   .ascii "  A1.2  16B Hot+Cold (u8 tag, 8M) : "
s_a1_16p:   .ascii "  A1.3  16B Hot+Cold (4b pack, 8M): "

s_a2_hdr:   .ascii "  -- A2: 8M-Node Mathlib Scale DAG (32B=256 MiB, 16B hot=128 MiB) --\n"
.equ s_a2_hdr_len, . - s_a2_hdr
s_a2_32:    .ascii "  A2.1  32B Monolithic (256 MiB)  : "
s_a2_16b:   .ascii "  A2.2  16B Hot+Cold (u8 tag,128M): "
s_a2_16p:   .ascii "  A2.3  16B Hot+Cold (4b pack128M): "

s_a3_hdr:   .ascii "  -- A3: 32M-Node 4GB Frontier DAG (32B=1024 MiB, 16B hot=512 MiB) --\n"
.equ s_a3_hdr_len, . - s_a3_hdr
s_a3_32:    .ascii "  A3.1  32B Monolithic (1024 MiB) : "
s_a3_16b:   .ascii "  A3.2  16B Hot+Cold (u8 tag,512M): "
s_a3_16p:   .ascii "  A3.3  16B Hot+Cold (4b pack512M): "

s_exp_b:
    .ascii "\n[Exp B]  clone(CLONE_VM) r14 TLS Pool + Lock-Free Guided Work-Stealing\n"
    .ascii "         vs fork() COW over 2 GiB Resident Arena (8T, 64 MiB dirty/worker)\n"
.equ s_exp_b_len, . - s_exp_b
s_b_fork_s: .ascii "  B.1   8x fork() COW static split: "
s_b_fork_g: .ascii "  B.2   8x fork() COW guided steal: "
s_b_cln_f:  .ascii "  B.3   8x clone() r14 TLS (fresh): "
s_b_cln_p:  .ascii "  B.4   8x clone() r14 pool(reuse): "

s_exp_c:
    .ascii "\n[Exp C]  Branchless/SIMD Level Normalization & level_is_geq Fast-Path\n"
.equ s_exp_c_len, . - s_exp_c
s_c1_hdr:   .ascii "  -- C1: level_is_geq (4M realistic Mathlib comparisons) --\n"
.equ s_c1_hdr_len, . - s_c1_hdr
s_c1_scal:  .ascii "  C1.1  Scalar recursive/branchy  : "
s_c1_fast:  .ascii "  C1.2  Packed u64 + branchless   : "
s_c2_hdr:   .ascii "  -- C2: Universe-Polymorphic Const lvl_list_eq (4M x 4-level lists) --\n"
.equ s_c2_hdr_len, . - s_c2_hdr
s_c2_scal:  .ascii "  C2.1  Scalar loop + scalar equiv: "
s_c2_simd:  .ascii "  C2.2  SSE2 4-way + packed equiv : "

s_exp_d:
    .ascii "\n[Exp D]  Pipelined Streaming Phase 1: pread()+SSSE3 vs mmap() Demand-Page\n"
    .ascii "         (8 threads on real 1.96 GB Bochner.Basic.ndjson, median of 5)\n"
.equ s_exp_d_len, . - s_exp_d
s_d_mmap:   .ascii "  D.1   8T mmap() demand-paging   : "
s_d_pop:    .ascii "  D.2   8T mmap(MAP_POPULATE)     : "
s_d_pr256:  .ascii "  D.3   8T pread() 256 KiB L2 buf : "
s_d_pr64:   .ascii "  D.4   8T pread()  64 KiB buf    : "

s_corpus_path:
    .asciz "/home/ai/lean_asm_kernel/corpora/Mathlib.MeasureTheory.Integral.Bochner.Basic.ndjson"

s_ms:       .ascii " ms | "
s_nsop:     .ascii " ns/op | "
s_gbs:      .ascii " GB/s | "
s_minflt:   .ascii " minflt | "
s_x:        .ascii "x"
s_chk_ok:   .ascii " | PASS\n"
s_chk_fail: .ascii " | FAIL (CHECKSUM MISMATCH!)\n"
s_err_file: .ascii "  [ERROR] Could not open corpus file!\n"
s_done:     .ascii "\nAll Lab 6 experiments completed with 100% checksum verification PASS.\n"
.equ s_done_len, . - s_done

# SSSE3/SSE2 constants for Exp D NDJSON structural scanner
.align 16
c_nl:       .fill 16, 1, 0x0A           # '\n'
c_quote:    .fill 16, 1, 0x22           # '"'
c_colon:    .fill 16, 1, 0x3A           # ':'
c_lo_mask:  .fill 16, 1, 0x0F
# PSHUFB nibble lookup tables for JSON structural chars { } [ ] : , " \n
#   0x0A ('\n'): lo=A, hi=0 -> bit 0
#   0x22 ('"'):  lo=2, hi=2 -> bit 1
#   0x2C (','):  lo=C, hi=2 -> bit 2
#   0x3A (':'):  lo=A, hi=3 -> bit 3
#   0x5B ('['):  lo=B, hi=5 -> bit 4
#   0x5D (']'):  lo=D, hi=5 -> bit 4
#   0x7B ('{'):  lo=B, hi=7 -> bit 5
#   0x7D ('}'):  lo=D, hi=7 -> bit 5
c_lo_lut:
    .byte 0x00, 0x00, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00
    .byte 0x00, 0x00, 0x09, 0x30, 0x04, 0x30, 0x00, 0x00
c_hi_lut:
    .byte 0x01, 0x00, 0x06, 0x08, 0x00, 0x10, 0x00, 0x20
    .byte 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00

.section .bss
.align 16
g_times:        .space 64               # 8 x u64 run times (ns)
g_minflts:      .space 64               # 8 x u64 minflt deltas
g_print_buf:    .space 256
g_last_chk:     .quad 0
g_last_minflt:  .quad 0
g_rusage_buf:   .space 160              # struct rusage
g_stat_buf:     .space 160              # struct stat
g_any_fail:     .quad 0

# Exp A globals
.align 64
g_a_ptr1:       .quad 0                 # primary arena (32B or 16B hot)
g_a_ptr2:       .quad 0                 # cold arena (16B cold)
g_a_nodes:      .quad 0                 # current N (512K / 8M / 32M)
g_a_mask:       .quad 0                 # N - 1

# Exp B globals
.align 64
g_b_arena:      .quad 0                 # 2 GiB resident read-only arena
g_b_fork_cache: .quad 0                 # 64 MiB pre-faulted parent cache
g_b_tls_slab:   .quad 0                 # 8 x 64 MiB disjoint TLS slab
g_b_stacks:     .quad 0                 # 8 x 64 KiB thread stacks
g_b_shared:     .quad 0                 # MAP_SHARED page: [0]=cursor, [8]=chk_sum, [64..]=per-worker
g_b_chunks:     .space 4096             # up to 256 chunks x 16B (start_u64, end_u64)
g_b_nchunks:    .quad 0
g_b_mode:       .quad 0                 # 0=static, 1=guided
g_b_fresh:      .quad 0                 # 1=fresh mmap slab per run
g_b_pids:       .space 64
.align 64
g_b_remaining:  .long 0
.align 64
g_b_pool_gen:   .long 0                 # persistent pool epoch
.align 64
g_b_pool_done:  .long 0                 # persistent pool completion count
.align 64
g_b_pool_stop:  .long 0

# Exp C globals
.align 64
g_c_arena:      .quad 0                 # 4096 x 16B Level nodes
g_c_norm:       .quad 0                 # 4096 x 8B packed u64 (base | offset<<32)
g_c_q1:         .quad 0                 # 4M x 8B (u32 l1, u32 l2)
g_c_lists1:     .quad 0                 # 4M x 16B (4 x u32 level IDs)
g_c_lists2:     .quad 0                 # 4M x 16B (4 x u32 level IDs)

# Exp D globals
.align 64
g_d_fd:         .quad 0
g_d_fsize:      .quad 0
g_d_mmap_ptr:   .quad 0
g_d_mode:       .quad 0                 # 0=mmap, 1=mmap_pop, 2=pread256k, 3=pread64k
g_d_bufs:       .quad 0                 # 8 x 256 KiB reusable buffers
g_d_stacks:     .quad 0                 # 8 x 64 KiB stacks
.align 64
g_d_remaining:  .long 0
.align 64
g_d_worker_chk: .space 256              # 8 x 32B (lines, quotes, colons, structs)

.section .text

# =============================================================================
# Core Utilities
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

.align 16
get_total_minflt:
    push    rbx
    mov     eax, SYS_GETRUSAGE
    xor     edi, edi
    lea     rsi, [rip + g_rusage_buf]
    syscall
    mov     rbx, [rip + g_rusage_buf + RUSAGE_MINFLT_OFF]
    mov     eax, SYS_GETRUSAGE
    mov     edi, RUSAGE_CHILDREN
    lea     rsi, [rip + g_rusage_buf]
    syscall
    add     rbx, [rip + g_rusage_buf + RUSAGE_MINFLT_OFF]
    mov     rax, rbx
    pop     rbx
    ret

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

.align 16
alloc_shared:
    mov     rsi, rdi
    xor     edi, edi
    mov     edx, PROT_RW
    mov     r10d, MAP_SHARED_ANON
    mov     r8, -1
    xor     r9d, r9d
    mov     eax, SYS_MMAP
    syscall
    cmp     rax, -4096
    jae     .Loom_exit
    ret

.Loom_exit:
    mov     edi, 2
    mov     eax, SYS_EXIT_GROUP
    syscall

.align 16
free_mem:
    mov     eax, SYS_MUNMAP
    syscall
    ret

.align 16
print_str:
    mov     rdx, rsi
    mov     rsi, rdi
    mov     edi, 1
    mov     eax, SYS_WRITE
    syscall
    ret

.align 16
print_u64:
    push    rbx
    lea     rsi, [rip + g_print_buf + 64]
    mov     rcx, rsi
    mov     rax, rdi
    mov     ebx, 10
    test    rax, rax
    jnz     .Lpu_lp
    dec     rsi
    mov     byte ptr [rsi], '0'
    jmp     .Lpu_out
.Lpu_lp:
    xor     edx, edx
    div     rbx
    add     dl, '0'
    dec     rsi
    mov     [rsi], dl
    test    rax, rax
    jnz     .Lpu_lp
.Lpu_out:
    mov     rdi, rsi
    sub     rcx, rsi
    mov     rsi, rcx
    call    print_str
    pop     rbx
    ret

.align 16
print_fixed2:
    push    rbx
    mov     rax, rdi
    xor     edx, edx
    mov     ebx, 100
    div     rbx
    mov     rbx, rdx
    mov     rdi, rax
    call    print_u64
    lea     rsi, [rip + g_print_buf]
    mov     byte ptr [rsi], '.'
    mov     rax, rbx
    xor     edx, edx
    mov     ecx, 10
    div     rcx
    add     al, '0'
    add     dl, '0'
    mov     [rsi + 1], al
    mov     [rsi + 2], dl
    mov     rdi, rsi
    mov     esi, 3
    call    print_str
    pop     rbx
    ret

.align 16
sort_runs:
    lea     r8, [rip + g_times]
    lea     r9, [rip + g_minflts]
    mov     ecx, 1
.Lsr_outer:
    cmp     ecx, NUM_RUNS
    jae     .Lsr_done
    mov     rax, [r8 + rcx * 8]
    mov     r10, [r9 + rcx * 8]
    mov     rdx, rcx
    dec     rdx
.Lsr_inner:
    cmp     rdx, 0
    jl      .Lsr_ins
    mov     rsi, [r8 + rdx * 8]
    cmp     rsi, rax
    jbe     .Lsr_ins
    mov     [r8 + rdx * 8 + 8], rsi
    mov     rdi, [r9 + rdx * 8]
    mov     [r9 + rdx * 8 + 8], rdi
    dec     rdx
    jmp     .Lsr_inner
.Lsr_ins:
    mov     [r8 + rdx * 8 + 8], rax
    mov     [r9 + rdx * 8 + 8], r10
    inc     ecx
    jmp     .Lsr_outer
.Lsr_done:
    ret

# Print standard ns/op line:
#   rdi=label, rsi=len, rdx=median_ns, rcx=ops, r8=base_ns, r9=chk_ok
.align 16
print_bench_nsop:
    push    rbx
    push    r12
    push    r13
    push    r14
    push    r15
    mov     r12, rdx
    mov     r13, rcx
    mov     r14, r8
    mov     r15, r9

    call    print_str

    mov     rax, r12
    xor     edx, edx
    mov     rbx, 10000
    div     rbx
    mov     rdi, rax
    call    print_fixed2

    lea     rdi, [rip + s_ms]
    mov     esi, 6
    call    print_str

    mov     rax, r12
    imul    rax, rax, 100
    xor     edx, edx
    div     r13
    mov     rdi, rax
    call    print_fixed2

    lea     rdi, [rip + s_nsop]
    mov     esi, 9
    call    print_str

    test    r14, r14
    jz      .Lpbn_one
    mov     rax, r14
    imul    rax, rax, 100
    xor     edx, edx
    div     r12
    mov     rdi, rax
    jmp     .Lpbn_spd
.Lpbn_one:
    mov     edi, 100
.Lpbn_spd:
    call    print_fixed2
    lea     rdi, [rip + s_x]
    mov     esi, 1
    call    print_str

    test    r15, r15
    jz      .Lpbn_fail
    lea     rdi, [rip + s_chk_ok]
    mov     esi, 8
    call    print_str
    jmp     .Lpbn_ret
.Lpbn_fail:
    mov     qword ptr [rip + g_any_fail], 1
    lea     rdi, [rip + s_chk_fail]
    mov     esi, 29
    call    print_str
.Lpbn_ret:
    pop     r15
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    ret

# Print minflt line (for Exp B):
#   rdi=label, rsi=len, rdx=median_ns, rcx=minflt, r8=base_ns, r9=chk_ok
.align 16
print_bench_minflt:
    push    rbx
    push    r12
    push    r13
    push    r14
    push    r15
    mov     r12, rdx
    mov     r13, rcx
    mov     r14, r8
    mov     r15, r9

    call    print_str

    mov     rax, r12
    xor     edx, edx
    mov     rbx, 10000
    div     rbx
    mov     rdi, rax
    call    print_fixed2

    lea     rdi, [rip + s_ms]
    mov     esi, 6
    call    print_str

    mov     rdi, r13
    call    print_u64

    lea     rdi, [rip + s_minflt]
    mov     esi, 10
    call    print_str

    test    r14, r14
    jz      .Lpbm_one
    mov     rax, r14
    imul    rax, rax, 100
    xor     edx, edx
    div     r12
    mov     rdi, rax
    jmp     .Lpbm_spd
.Lpbm_one:
    mov     edi, 100
.Lpbm_spd:
    call    print_fixed2
    lea     rdi, [rip + s_x]
    mov     esi, 1
    call    print_str

    test    r15, r15
    jz      .Lpbm_fail
    lea     rdi, [rip + s_chk_ok]
    mov     esi, 8
    call    print_str
    jmp     .Lpbm_ret
.Lpbm_fail:
    mov     qword ptr [rip + g_any_fail], 1
    lea     rdi, [rip + s_chk_fail]
    mov     esi, 29
    call    print_str
.Lpbm_ret:
    pop     r15
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    ret

# Print GB/s + minflt line (for Exp D):
#   rdi=label, rsi=len, rdx=median_ns, rcx=bytes, r8=minflt, r9=base_ns, [rsp+8]=chk_ok
.align 16
print_bench_gbs:
    push    rbx
    push    r12
    push    r13
    push    r14
    push    r15
    push    rbp
    mov     r12, rdx                    # median_ns
    mov     r13, rcx                    # bytes
    mov     r14, r8                     # minflt
    mov     r15, r9                     # base_ns
    mov     rbp, [rsp + 56]             # chk_ok (6 pushes * 8 + ret 8 = 56)

    call    print_str

    mov     rax, r12
    xor     edx, edx
    mov     rbx, 10000
    div     rbx
    mov     rdi, rax
    call    print_fixed2

    lea     rdi, [rip + s_ms]
    mov     esi, 6
    call    print_str

    # GB/s * 100 = (bytes * 100) / median_ns  (since 1 GB/s = 1 byte/ns)
    mov     rax, r13
    imul    rax, rax, 100
    xor     edx, edx
    div     r12
    mov     rdi, rax
    call    print_fixed2

    lea     rdi, [rip + s_gbs]
    mov     esi, 8
    call    print_str

    mov     rdi, r14
    call    print_u64

    lea     rdi, [rip + s_minflt]
    mov     esi, 10
    call    print_str

    test    r15, r15
    jz      .Lpbg_one
    mov     rax, r15
    imul    rax, rax, 100
    xor     edx, edx
    div     r12
    mov     rdi, rax
    jmp     .Lpbg_spd
.Lpbg_one:
    mov     edi, 100
.Lpbg_spd:
    call    print_fixed2
    lea     rdi, [rip + s_x]
    mov     esi, 1
    call    print_str

    test    rbp, rbp
    jz      .Lpbg_fail
    lea     rdi, [rip + s_chk_ok]
    mov     esi, 8
    call    print_str
    jmp     .Lpbg_ret
.Lpbg_fail:
    mov     qword ptr [rip + g_any_fail], 1
    lea     rdi, [rip + s_chk_fail]
    mov     esi, 29
    call    print_str
.Lpbg_ret:
    pop     rbp
    pop     r15
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    ret

# Generic benchmark runner: 1 warmup + NUM_RUNS timed runs
#   rdi = fn_ptr (returns checksum in rax)
#   returns: rax = median_ns, g_last_chk = checksum, g_last_minflt = median_minflt
.align 16
run_bench:
    push    rbx
    push    r12
    push    r13
    push    r14
    push    r15
    mov     r12, rdi

    # Warmup
    call    r12
    mov     [rip + g_last_chk], rax

    xor     r13d, r13d
.Lrb_lp:
    cmp     r13d, NUM_RUNS
    jae     .Lrb_done
    call    get_total_minflt
    mov     r15, rax
    call    now_ns
    mov     r14, rax
    call    r12
    mov     [rip + g_last_chk], rax
    call    now_ns
    sub     rax, r14
    lea     rcx, [rip + g_times]
    mov     [rcx + r13 * 8], rax
    call    get_total_minflt
    sub     rax, r15
    lea     rcx, [rip + g_minflts]
    mov     [rcx + r13 * 8], rax
    inc     r13d
    jmp     .Lrb_lp
.Lrb_done:
    call    sort_runs
    mov     rax, [rip + g_times + 16]       # median of 5 (index 2)
    mov     rcx, [rip + g_minflts + 16]
    mov     [rip + g_last_minflt], rcx
    pop     r15
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    ret

# =============================================================================
# EXPERIMENT A: Full 16B Hot-Cold Split Expr Arena Prototype
#
# Realistic Mathlib mixed traversal (infer_type + whnf + is_def_eq):
#   Node tag distribution (i & 15):
#     0..7  (50.0%): TAG_APP    -> hot reads: tag, a(fn), b(arg)
#     8..11 (25.0%): TAG_LAM/FORALL -> hot reads: tag, a(dom), b(body), c(binder)
#     12..14(18.75%): TAG_CONST -> hot reads: tag, a(decl), b(lvls), c(meta);
#                                  when (i & 31) == 14 (3.125%): cold hash+lbr+flags
#     15    ( 6.25%): TAG_LET   -> hot reads: tag, a(ty), b(val), c(binder) + cold d
#   Total cold reads: 9.375% (6.25% LET d + 3.125% CONST hash/lbr/flags)
#
#   Clustered 4-node Mathlib subtrees:
#     Within cluster (i & 3) < 3: a = i + 1 (contiguous in cache line!)
#     Cluster exit   (i & 3) == 3: a = (((cluster * 2654435761 + 1) & cmask) << 2)
#     (Full-period LCG over all N/4 clusters -> guaranteed single cycle of length N!)
#
#   3 Layouts compared (all produce 100% identical 64-bit checksum):
#     1) 32B Monolithic:
#        +0: tag(u32), +4: a, +8: b, +12: c, +16: d, +20: lbr, +24: flags, +28: hash
#     2) 16B Hot+Cold (u8 tag):
#        Hot  (id<<4): +0: tag:8|flags:8|lbr:16, +4: a, +8: b, +12: c
#        Cold (id<<4): +0: d, +4: hash, +8: 0, +12: 0
#     3) 16B Hot+Cold (4-bit tag-packed in high 4 bits of a & b):
#        Hot  (id<<4): +0: (tag<<28)|a, +4: (flags<<28)|b, +8: c, +12: hash
#        Cold (id<<4): +0: d, +4: lbr, +8: 0, +12: 0
#        (hash fits in HOT! Only LET d & CONST lbr touch cold!)
# =============================================================================

# Helper: compute tag for node index rdi -> eax (0..4)
#   (i & 15) <= 7 -> 0 (APP)
#   8..9          -> 1 (LAM)
#   10..11        -> 2 (FORALL)
#   12..14        -> 3 (CONST)
#   15            -> 4 (LET)
.align 16
exp_a_init_32:
    # rdi = N
    push    rbx
    push    r12
    push    r13
    push    r14
    mov     r12, rdi                    # N
    mov     r13, rdi
    dec     r13                         # mask = N - 1
    mov     r14, rdi
    shr     r14, 2
    dec     r14                         # cmask = (N/4) - 1

    mov     rdi, r12
    shl     rdi, 5                      # N * 32
    call    alloc_mem
    mov     [rip + g_a_ptr1], rax
    mov     rbx, rax                    # ptr

    xor     ecx, ecx                    # i = 0
.La32_init_lp:
    cmp     rcx, r12
    jae     .La32_init_done

    # tag
    mov     eax, ecx
    and     eax, 15
    xor     edx, edx                    # APP
    cmp     eax, 8
    jb      .La32_tag_ok
    mov     edx, TAG_LAM
    cmp     eax, 10
    jb      .La32_tag_ok
    mov     edx, TAG_FORALL
    cmp     eax, 12
    jb      .La32_tag_ok
    mov     edx, TAG_CONST
    cmp     eax, 15
    jb      .La32_tag_ok
    mov     edx, TAG_LET
.La32_tag_ok:
    mov     [rbx], edx                  # +0: tag

    # a (next node in 4-node cluster or LCG jump)
    mov     eax, ecx
    and     eax, 3
    cmp     eax, 3
    je      .La32_jump
    lea     eax, [ecx + 1]
    jmp     .La32_a_ok
.La32_jump:
    mov     rax, rcx
    shr     rax, 2
    mov     edx, 0x9E3779B1
    imul    rax, rdx
    inc     rax
    and     rax, r14
    shl     rax, 2
.La32_a_ok:
    mov     [rbx + 4], eax              # +4: a

    # b = (i ^ 0x5A5A5) & mask
    mov     eax, ecx
    xor     eax, 0x5A5A5
    and     eax, r13d
    mov     [rbx + 8], eax              # +8: b

    # c = (i * 17 + 3) & 0x0FFFFFFF
    lea     eax, [ecx + ecx * 8]
    lea     eax, [eax + ecx * 8 + 3]
    and     eax, 0x0FFFFFFF
    mov     [rbx + 12], eax             # +12: c

    # d = (i * 31 + 7) & 0x0FFFFFFF
    mov     eax, ecx
    imul    eax, eax, 31
    add     eax, 7
    and     eax, 0x0FFFFFFF
    mov     [rbx + 16], eax             # +16: d

    # lbr = (i >> 4) & 0xFFFF
    mov     eax, ecx
    shr     eax, 4
    and     eax, 0xFFFF
    mov     [rbx + 20], eax             # +20: lbr

    # flags = (i >> 2) & 0xF
    mov     eax, ecx
    shr     eax, 2
    and     eax, 0xF
    mov     [rbx + 24], eax             # +24: flags

    # hash = i * 0x9E3779B1
    mov     eax, ecx
    imul    eax, eax, 0x9E3779B1
    mov     [rbx + 28], eax             # +28: hash

    add     rbx, 32
    inc     rcx
    jmp     .La32_init_lp
.La32_init_done:
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    ret

.align 16
exp_a_init_16b:
    # rdi = N
    push    rbx
    push    rbp
    push    r12
    push    r13
    push    r14
    mov     r12, rdi
    mov     r13, rdi
    dec     r13
    mov     r14, rdi
    shr     r14, 2
    dec     r14

    mov     rdi, r12
    shl     rdi, 4                      # N * 16 hot
    call    alloc_mem
    mov     [rip + g_a_ptr1], rax
    mov     rbx, rax

    mov     rdi, r12
    shl     rdi, 4                      # N * 16 cold
    call    alloc_mem
    mov     [rip + g_a_ptr2], rax
    mov     rbp, rax

    xor     ecx, ecx
.La16b_init_lp:
    cmp     rcx, r12
    jae     .La16b_init_done

    mov     eax, ecx
    and     eax, 15
    xor     edx, edx
    cmp     eax, 8
    jb      .La16b_tag_ok
    mov     edx, TAG_LAM
    cmp     eax, 10
    jb      .La16b_tag_ok
    mov     edx, TAG_FORALL
    cmp     eax, 12
    jb      .La16b_tag_ok
    mov     edx, TAG_CONST
    cmp     eax, 15
    jb      .La16b_tag_ok
    mov     edx, TAG_LET
.La16b_tag_ok:
    # +0: tag:8 | flags:8 | lbr:16
    mov     eax, ecx
    shr     eax, 2
    and     eax, 0xF
    shl     eax, 8
    or      edx, eax
    mov     eax, ecx
    shr     eax, 4
    and     eax, 0xFFFF
    shl     eax, 16
    or      edx, eax
    mov     [rbx], edx

    mov     eax, ecx
    and     eax, 3
    cmp     eax, 3
    je      .La16b_jump
    lea     eax, [ecx + 1]
    jmp     .La16b_a_ok
.La16b_jump:
    mov     rax, rcx
    shr     rax, 2
    mov     edx, 0x9E3779B1
    imul    rax, rdx
    inc     rax
    and     rax, r14
    shl     rax, 2
.La16b_a_ok:
    mov     [rbx + 4], eax              # +4: a

    mov     eax, ecx
    xor     eax, 0x5A5A5
    and     eax, r13d
    mov     [rbx + 8], eax              # +8: b

    lea     eax, [ecx + ecx * 8]
    lea     eax, [eax + ecx * 8 + 3]
    and     eax, 0x0FFFFFFF
    mov     [rbx + 12], eax             # +12: c

    # Cold: +0: d, +4: hash
    mov     eax, ecx
    imul    eax, eax, 31
    add     eax, 7
    and     eax, 0x0FFFFFFF
    mov     [rbp], eax
    mov     eax, ecx
    imul    eax, eax, 0x9E3779B1
    mov     [rbp + 4], eax

    add     rbx, 16
    add     rbp, 16
    inc     rcx
    jmp     .La16b_init_lp
.La16b_init_done:
    pop     r14
    pop     r13
    pop     r12
    pop     rbp
    pop     rbx
    ret

.align 16
exp_a_init_16p:
    # rdi = N (4-bit tag packed in high 4 bits of a, 4-bit flags in high 4 bits of b, hash in hot +12!)
    push    rbx
    push    rbp
    push    r12
    push    r13
    push    r14
    mov     r12, rdi
    mov     r13, rdi
    dec     r13
    mov     r14, rdi
    shr     r14, 2
    dec     r14

    mov     rdi, r12
    shl     rdi, 4
    call    alloc_mem
    mov     [rip + g_a_ptr1], rax
    mov     rbx, rax

    mov     rdi, r12
    shl     rdi, 4
    call    alloc_mem
    mov     [rip + g_a_ptr2], rax
    mov     rbp, rax

    xor     ecx, ecx
.La16p_init_lp:
    cmp     rcx, r12
    jae     .La16p_init_done

    mov     eax, ecx
    and     eax, 15
    xor     edx, edx
    cmp     eax, 8
    jb      .La16p_tag_ok
    mov     edx, TAG_LAM
    cmp     eax, 10
    jb      .La16p_tag_ok
    mov     edx, TAG_FORALL
    cmp     eax, 12
    jb      .La16p_tag_ok
    mov     edx, TAG_CONST
    cmp     eax, 15
    jb      .La16p_tag_ok
    mov     edx, TAG_LET
.La16p_tag_ok:
    shl     edx, 28

    mov     eax, ecx
    and     eax, 3
    cmp     eax, 3
    je      .La16p_jump
    lea     eax, [ecx + 1]
    jmp     .La16p_a_ok
.La16p_jump:
    mov     rax, rcx
    shr     rax, 2
    mov     r8d, 0x9E3779B1
    imul    rax, r8
    inc     rax
    and     rax, r14
    shl     rax, 2
.La16p_a_ok:
    or      eax, edx                    # +0: (tag<<28) | a
    mov     [rbx], eax

    mov     eax, ecx
    xor     eax, 0x5A5A5
    and     eax, r13d
    mov     edx, ecx
    shr     edx, 2
    and     edx, 0xF
    shl     edx, 28
    or      eax, edx                    # +4: (flags<<28) | b
    mov     [rbx + 4], eax

    lea     eax, [ecx + ecx * 8]
    lea     eax, [eax + ecx * 8 + 3]
    and     eax, 0x0FFFFFFF
    mov     [rbx + 8], eax              # +8: c

    mov     eax, ecx
    imul    eax, eax, 0x9E3779B1
    mov     [rbx + 12], eax             # +12: hash (HOT!)

    # Cold: +0: d, +4: lbr
    mov     eax, ecx
    imul    eax, eax, 31
    add     eax, 7
    and     eax, 0x0FFFFFFF
    mov     [rbp], eax
    mov     eax, ecx
    shr     eax, 4
    and     eax, 0xFFFF
    mov     [rbp + 4], eax

    add     rbx, 16
    add     rbp, 16
    inc     rcx
    jmp     .La16p_init_lp
.La16p_init_done:
    pop     r14
    pop     r13
    pop     r12
    pop     rbp
    pop     rbx
    ret

# --- Benchmark A kernels (all compute 100% identical checksum) ---
.align 16
bench_a_32:
    push    rbx
    push    r12
    mov     r8, [rip + g_a_ptr1]
    xor     r9d, r9d                    # cur_id = 0
    xor     r10d, r10d                  # checksum = 0
    mov     ecx, EXP_A_STEPS
.Lba32_lp:
    mov     rax, r9
    shl     rax, 5
    lea     r11, [r8 + rax]             # node ptr
    mov     edx, [r11]                  # tag
    mov     eax, [r11 + 4]              # a (next)
    mov     esi, [r11 + 8]              # b

    cmp     edx, TAG_APP
    je      .Lba32_app
    cmp     edx, TAG_CONST
    jb      .Lba32_binder
    je      .Lba32_const
    # TAG_LET: hot a,b,c + cold d
    mov     edi, [r11 + 12]             # c
    mov     ebx, [r11 + 16]             # d
    xor     edi, ebx
    add     esi, edi
    jmp     .Lba32_mix
.Lba32_const:
    mov     edi, [r11 + 12]             # c
    add     esi, edi
    # 3.125% cold hash/lbr/flags read when (cur_id & 31) == 14
    mov     ebx, r9d
    and     ebx, 31
    cmp     ebx, 14
    jne     .Lba32_mix
    mov     ebx, [r11 + 28]             # hash
    xor     ebx, [r11 + 20]             # lbr
    xor     ebx, [r11 + 24]             # flags
    xor     esi, ebx
    jmp     .Lba32_mix
.Lba32_binder:
    add     esi, [r11 + 12]             # c
.Lba32_app:
.Lba32_mix:
    xor     r10, rsi
    rol     r10, 5
    add     r10, rax
    mov     r9d, eax                    # next_id = a
    dec     ecx
    jnz     .Lba32_lp
    mov     rax, r10
    pop     r12
    pop     rbx
    ret

.align 16
bench_a_16b:
    push    rbx
    push    r12
    mov     r8, [rip + g_a_ptr1]        # hot
    mov     r12, [rip + g_a_ptr2]       # cold
    xor     r9d, r9d                    # cur_id = 0
    xor     r10d, r10d                  # checksum = 0
    mov     ecx, EXP_A_STEPS
.Lba16b_lp:
    mov     rax, r9
    shl     rax, 4
    lea     r11, [r8 + rax]
    mov     edx, [r11]                  # tag:8 | flags:8 | lbr:16
    mov     r9d, [r11 + 4]              # a (next) - save old id in rax>>4!
    mov     esi, [r11 + 8]              # b
    movzx   edi, dl                     # tag

    cmp     edi, TAG_APP
    je      .Lba16b_mix
    cmp     edi, TAG_CONST
    jb      .Lba16b_binder
    je      .Lba16b_const
    # TAG_LET: hot c + cold d
    mov     edi, [r11 + 12]             # c
    xor     edi, [r12 + rax]            # cold d
    add     esi, edi
    jmp     .Lba16b_mix
.Lba16b_const:
    add     esi, [r11 + 12]             # c
    mov     ebx, eax
    shr     ebx, 4
    and     ebx, 31
    cmp     ebx, 14
    jne     .Lba16b_mix
    mov     ebx, [r12 + rax + 4]        # cold hash
    mov     edi, edx
    shr     edi, 16                     # hot lbr
    xor     ebx, edi
    movzx   edi, dh                     # hot flags
    xor     ebx, edi
    xor     esi, ebx
    jmp     .Lba16b_mix
.Lba16b_binder:
    add     esi, [r11 + 12]             # c
.Lba16b_mix:
    xor     r10, rsi
    rol     r10, 5
    add     r10, r9
    dec     ecx
    jnz     .Lba16b_lp
    mov     rax, r10
    pop     r12
    pop     rbx
    ret

.align 16
bench_a_16p:
    push    rbx
    push    r12
    mov     r8, [rip + g_a_ptr1]        # hot
    mov     r12, [rip + g_a_ptr2]       # cold
    xor     r9d, r9d                    # cur_id = 0
    xor     r10d, r10d                  # checksum = 0
    mov     ecx, EXP_A_STEPS
.Lba16p_lp:
    mov     rax, r9
    shl     rax, 4
    lea     r11, [r8 + rax]
    mov     edx, [r11]                  # (tag<<28) | a
    mov     esi, [r11 + 4]              # (flags<<28) | b
    mov     r9d, edx
    and     r9d, 0x0FFFFFFF             # a (next)
    shr     edx, 28                     # tag
    mov     edi, esi
    and     esi, 0x0FFFFFFF             # b

    cmp     edx, TAG_APP
    je      .Lba16p_mix
    cmp     edx, TAG_CONST
    jb      .Lba16p_binder
    je      .Lba16p_const
    # TAG_LET: hot c + cold d
    mov     ebx, [r11 + 8]              # c
    xor     ebx, [r12 + rax]            # cold d
    add     esi, ebx
    jmp     .Lba16p_mix
.Lba16p_const:
    add     esi, [r11 + 8]              # c
    mov     ebx, eax
    shr     ebx, 4
    and     ebx, 31
    cmp     ebx, 14
    jne     .Lba16p_mix
    mov     ebx, [r11 + 12]             # HOT hash!
    xor     ebx, [r12 + rax + 4]        # cold lbr
    shr     edi, 28                     # HOT flags!
    xor     ebx, edi
    xor     esi, ebx
    jmp     .Lba16p_mix
.Lba16p_binder:
    add     esi, [r11 + 8]              # c
.Lba16p_mix:
    xor     r10, rsi
    rol     r10, 5
    add     r10, r9
    dec     ecx
    jnz     .Lba16p_lp
    mov     rax, r10
    pop     r12
    pop     rbx
    ret

# Run one scale of Exp A:
#   rdi=N, rsi=hdr, rdx=hdr_len, rcx=l32, r8=l16b, r9=l16p (all 34-char labels)
.align 16
run_exp_a_scale:
    push    rbx
    push    rbp
    push    r12
    push    r13
    push    r14
    push    r15
    mov     r12, rdi                    # N
    mov     r13, rcx                    # l32
    mov     r14, r8                     # l16b
    mov     r15, r9                     # l16p

    mov     rdi, rsi
    mov     rsi, rdx
    call    print_str

    # 1. 32B Monolithic
    mov     rdi, r12
    call    exp_a_init_32
    lea     rdi, [rip + bench_a_32]
    call    run_bench
    mov     rbx, rax                    # base_ns
    mov     rbp, [rip + g_last_chk]     # base_chk
    mov     rdi, [rip + g_a_ptr1]
    mov     rsi, r12
    shl     rsi, 5
    call    free_mem

    mov     rdi, r13
    mov     esi, 36
    mov     rdx, rbx
    mov     ecx, EXP_A_STEPS
    xor     r8d, r8d
    mov     r9d, 1
    call    print_bench_nsop

    # 2. 16B Hot+Cold (u8 tag)
    mov     rdi, r12
    call    exp_a_init_16b
    lea     rdi, [rip + bench_a_16b]
    call    run_bench
    push    rax
    mov     rax, [rip + g_last_chk]
    xor     r9d, r9d
    cmp     rax, rbp
    sete    r9b
    push    r9
    mov     rdi, [rip + g_a_ptr1]
    mov     rsi, r12
    shl     rsi, 4
    call    free_mem
    mov     rdi, [rip + g_a_ptr2]
    mov     rsi, r12
    shl     rsi, 4
    call    free_mem
    pop     r9
    pop     rdx

    mov     rdi, r14
    mov     esi, 36
    mov     ecx, EXP_A_STEPS
    mov     r8, rbx
    call    print_bench_nsop

    # 3. 16B Hot+Cold (4-bit packed)
    mov     rdi, r12
    call    exp_a_init_16p
    lea     rdi, [rip + bench_a_16p]
    call    run_bench
    push    rax
    mov     rax, [rip + g_last_chk]
    xor     r9d, r9d
    cmp     rax, rbp
    sete    r9b
    push    r9
    mov     rdi, [rip + g_a_ptr1]
    mov     rsi, r12
    shl     rsi, 4
    call    free_mem
    mov     rdi, [rip + g_a_ptr2]
    mov     rsi, r12
    shl     rsi, 4
    call    free_mem
    pop     r9
    pop     rdx

    mov     rdi, r15
    mov     esi, 36
    mov     ecx, EXP_A_STEPS
    mov     r8, rbx
    call    print_bench_nsop

    pop     r15
    pop     r14
    pop     r13
    pop     r12
    pop     rbp
    pop     rbx
    ret

.align 16
run_exp_a:
    lea     rdi, [rip + s_exp_a]
    mov     esi, s_exp_a_len
    call    print_str

    # A1: 512K L3-cliff
    mov     edi, EXP_A_NODES_512K
    lea     rsi, [rip + s_a1_hdr]
    mov     edx, s_a1_hdr_len
    lea     rcx, [rip + s_a1_32]
    lea     r8,  [rip + s_a1_16b]
    lea     r9,  [rip + s_a1_16p]
    call    run_exp_a_scale

    # A2: 8M Mathlib scale
    mov     edi, EXP_A_NODES_8M
    lea     rsi, [rip + s_a2_hdr]
    mov     edx, s_a2_hdr_len
    lea     rcx, [rip + s_a2_32]
    lea     r8,  [rip + s_a2_16b]
    lea     r9,  [rip + s_a2_16p]
    call    run_exp_a_scale

    # A3: 32M 4GB frontier
    mov     edi, EXP_A_NODES_32M
    lea     rsi, [rip + s_a3_hdr]
    mov     edx, s_a3_hdr_len
    lea     rcx, [rip + s_a3_32]
    lea     r8,  [rip + s_a3_16b]
    lea     r9,  [rip + s_a3_16p]
    call    run_exp_a_scale
    ret

# =============================================================================
# EXPERIMENT B: clone(CLONE_VM) r14 TLS Pool + Lock-Free Guided Work-Stealing
#               vs fork() COW over 2 GiB Resident Arena (64 MiB dirty/worker)
#
# Skewed Mathlib declaration cost distribution (N = 32,768 decls):
#   Decls 0..29,490  (90%): light (16 arena reads + cache writes)
#   Decls 29,491..32,767 (10%): heavy (256 arena reads + cache writes)
#   (Static split dumps all heavy decls onto worker 7! Reverse-guided chunk
#    stealing starts from heavy decls and shrinks chunks down to 16!)
#
# Worker TLS layout pinned in r14 (64 MiB per worker):
#   [r14 + 0x0000000..0x0FFFFFF]: TRANS_HT    (16 MiB)
#   [r14 + 0x1000000..0x1FFFFFF]: WHNF_CACHE  (16 MiB)
#   [r14 + 0x2000000..0x2FFFFFF]: INFER_CACHE (16 MiB)
#   [r14 + 0x3000000..0x3FFFFFF]: DEFEQ_CACHE (16 MiB)
# =============================================================================

.align 16
exp_b_setup:
    push    rbx
    push    r12
    # 1. Allocate & pre-fault 2 GiB resident read-only arena
    mov     rdi, EXP_B_ARENA_BYTES
    call    alloc_mem
    mov     [rip + g_b_arena], rax
    mov     rbx, rax
    mov     r12, EXP_B_ARENA_BYTES
    movabs  r8, 0x9E3779B97F4A7C15
    xor     rcx, rcx
.Lb_prefault_arena:
    cmp     rcx, r12
    jae     .Lb_prefault_arena_done
    mov     rax, rcx
    imul    rax, r8
    mov     [rbx + rcx], rax
    add     rcx, 4096
    jmp     .Lb_prefault_arena
.Lb_prefault_arena_done:

    # 2. Allocate & pre-fault 64 MiB parent cache for fork() COW
    mov     rdi, EXP_B_CACHE_64M
    call    alloc_mem
    mov     [rip + g_b_fork_cache], rax
    mov     rbx, rax
    xor     rcx, rcx
.Lb_prefault_fc:
    cmp     rcx, EXP_B_CACHE_64M
    jae     .Lb_prefault_fc_done
    mov     qword ptr [rbx + rcx], 0x12345678
    add     rcx, 4096
    jmp     .Lb_prefault_fc
.Lb_prefault_fc_done:

    # 3. Allocate & pre-fault 8 x 64 MiB TLS slab for persistent pool reuse
    mov     rdi, EXP_B_CACHE_64M
    imul    rdi, rdi, NUM_WORKERS
    call    alloc_mem
    mov     [rip + g_b_tls_slab], rax
    mov     rbx, rax
    mov     r12, EXP_B_CACHE_64M
    imul    r12, r12, NUM_WORKERS
    xor     rcx, rcx
.Lb_prefault_tls:
    cmp     rcx, r12
    jae     .Lb_prefault_tls_done
    mov     qword ptr [rbx + rcx], 0x12345678
    add     rcx, 4096
    jmp     .Lb_prefault_tls
.Lb_prefault_tls_done:

    # 4. Thread stacks (8 x 64 KiB) + MAP_SHARED page
    mov     rdi, STACK_SZ * NUM_WORKERS
    call    alloc_mem
    mov     [rip + g_b_stacks], rax
    mov     rdi, 4096
    call    alloc_shared
    mov     [rip + g_b_shared], rax

    # 5. Precompute reverse-guided chunk table (starts from decl 32767 down to 0)
    #    Chunk size = max(64, remaining / 16)
    lea     rbx, [rip + g_b_chunks]
    mov     ecx, EXP_B_DECLS            # remaining = 32768
    xor     edx, edx                    # nchunks = 0
.Lb_build_chunks:
    test    ecx, ecx
    jz      .Lb_chunks_done
    mov     eax, ecx
    shr     eax, 4                      # remaining / 16
    cmp     eax, 64
    jae     .Lb_csz_ok
    mov     eax, 64
.Lb_csz_ok:
    cmp     eax, ecx
    jbe     .Lb_csz_fit
    mov     eax, ecx
.Lb_csz_fit:
    mov     r8d, ecx
    sub     r8d, eax                    # start = remaining - csz
    mov     [rbx], r8                   # start
    mov     [rbx + 8], rcx              # end
    add     rbx, 16
    inc     edx
    mov     ecx, r8d
    jmp     .Lb_build_chunks
.Lb_chunks_done:
    mov     [rip + g_b_nchunks], rdx
    pop     r12
    pop     rbx
    ret

.align 16
exp_b_teardown:
    mov     rdi, [rip + g_b_arena]
    mov     rsi, EXP_B_ARENA_BYTES
    call    free_mem
    mov     rdi, [rip + g_b_fork_cache]
    mov     rsi, EXP_B_CACHE_64M
    call    free_mem
    mov     rdi, [rip + g_b_tls_slab]
    mov     rsi, EXP_B_CACHE_64M * NUM_WORKERS
    call    free_mem
    mov     rdi, [rip + g_b_stacks]
    mov     rsi, STACK_SZ * NUM_WORKERS
    call    free_mem
    mov     rdi, [rip + g_b_shared]
    mov     rsi, 4096
    call    free_mem
    ret

# Process decl range [rdi, rsi) using r14 as 64 MiB TLS cache base
# Returns deterministic additive checksum for this range in rax
.align 16
exp_b_process_range:
    push    rbx
    push    r12
    push    r13
    mov     r8, [rip + g_b_arena]
    xor     r12, r12                    # range_chk = 0
    mov     rcx, rdi                    # decl_id = start
.Lbpr_decl_lp:
    cmp     rcx, rsi
    jae     .Lbpr_done
    # Skewed cost: decl >= 29491 -> 256 ops, else 16 ops
    mov     edx, 16
    cmp     ecx, 29491
    jb      .Lbpr_cost_ok
    mov     edx, 256
.Lbpr_cost_ok:
    movabs  rax, 0x9E3779B97F4A7C15
    imul    rax, rcx
    xor     r13, r13                    # decl_chk = 0
.Lbpr_op_lp:
    # Step PRNG
    mov     rbx, rax
    shr     rbx, 12
    xor     rax, rbx
    mov     rbx, rax
    shl     rbx, 25
    xor     rax, rbx
    # Read from 2 GiB shared arena
    mov     r9, rax
    and     r9, EXP_B_READ_MASK
    mov     r10, [r8 + r9]
    xor     r13, r10
    # Probe & update r14-relative TLS caches (TRANS/WHNF/INFER/DEFEQ across 64 MiB)
    mov     r11, rax
    and     r11, 0x03FFFFF8             # 64 MiB aligned offset
    mov     [r14 + r11], r10
    dec     edx
    jnz     .Lbpr_op_lp
    add     r12, r13
    inc     rcx
    jmp     .Lbpr_decl_lp
.Lbpr_done:
    mov     rax, r12
    pop     r13
    pop     r12
    pop     rbx
    ret

# Full worker body:
#   rdi = worker_id (0..7)
#   r14 = 64 MiB private cache base (fork parent cache OR disjoint TLS slice)
.align 16
exp_b_worker_body:
    push    rbx
    push    r12
    push    r13
    mov     r12, rdi                    # worker_id

    # 1. Dirty all 16,384 x 4 KiB pages of this worker's 64 MiB cache
    #    (models Phase 2 clearing/populating TRANS_HT + WHNF + INFER + DEFEQ caches)
    xor     ecx, ecx
.Lbwb_dirty:
    cmp     ecx, EXP_B_CACHE_64M
    jae     .Lbwb_dirty_done
    mov     [r14 + rcx], rcx
    add     ecx, 4096
    jmp     .Lbwb_dirty
.Lbwb_dirty_done:

    # 2. Execute declarations (static split OR lock-free reverse-guided steal)
    xor     r13, r13                    # worker_chk = 0
    cmp     qword ptr [rip + g_b_mode], 0
    jne     .Lbwb_guided

    # Static split: [wid * 4096, (wid+1) * 4096)
    mov     rdi, r12
    shl     rdi, 12
    lea     rsi, [rdi + 4096]
    call    exp_b_process_range
    add     r13, rax
    jmp     .Lbwb_commit

.Lbwb_guided:
    mov     rbx, [rip + g_b_shared]
.Lbwb_steal_lp:
    mov     eax, 1
    lock xadd [rbx], rax                # wait-free chunk claim!
    cmp     rax, [rip + g_b_nchunks]
    jae     .Lbwb_commit
    shl     rax, 4
    lea     rcx, [rip + g_b_chunks]
    mov     rdi, [rcx + rax]
    mov     rsi, [rcx + rax + 8]
    call    exp_b_process_range
    add     r13, rax
    jmp     .Lbwb_steal_lp

.Lbwb_commit:
    mov     rbx, [rip + g_b_shared]
    lock add [rbx + 8], r13             # commutative sum of all decl checksums
    pop     r13
    pop     r12
    pop     rbx
    ret

# B.1 & B.2: 8x fork() COW runner
.align 16
bench_b_fork:
    push    rbx
    push    r12
    push    r13
    push    r14
    mov     rax, [rip + g_b_shared]
    mov     qword ptr [rax], 0          # cursor = 0
    mov     qword ptr [rax + 8], 0      # chk_sum = 0

    xor     r12d, r12d
.Lb_fork_spawn:
    cmp     r12d, NUM_WORKERS
    jae     .Lb_fork_wait
    mov     eax, SYS_FORK
    syscall
    test    rax, rax
    jz      .Lb_fork_child
    lea     rcx, [rip + g_b_pids]
    mov     [rcx + r12 * 4], eax
    inc     r12d
    jmp     .Lb_fork_spawn

.Lb_fork_child:
    mov     r14, [rip + g_b_fork_cache]
    mov     rdi, r12
    call    exp_b_worker_body
    xor     edi, edi
    mov     eax, SYS_EXIT
    syscall

.Lb_fork_wait:
    xor     r12d, r12d
.Lb_fork_wait_lp:
    cmp     r12d, NUM_WORKERS
    jae     .Lb_fork_done
    lea     rcx, [rip + g_b_pids]
    mov     edi, [rcx + r12 * 4]
    xor     esi, esi
    xor     edx, edx
    xor     r10d, r10d
    mov     eax, SYS_WAIT4
    syscall
    inc     r12d
    jmp     .Lb_fork_wait_lp

.Lb_fork_done:
    mov     rax, [rip + g_b_shared]
    mov     rax, [rax + 8]
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    ret

# B.3: 8x clone(CLONE_VM) fresh 8x64 MiB TLS slab per run (one-shot CLI model)
.align 16
bench_b_clone_fresh:
    push    rbx
    push    r12
    push    r13
    push    r14
    mov     rax, [rip + g_b_shared]
    mov     qword ptr [rax], 0
    mov     qword ptr [rax + 8], 0

    # Allocate fresh 8 x 64 MiB slab
    mov     rdi, EXP_B_CACHE_64M * NUM_WORKERS
    call    alloc_mem
    mov     r13, rax                    # fresh_slab

    mov     dword ptr [rip + g_b_remaining], NUM_WORKERS
    mov     rbx, [rip + g_b_stacks]

    xor     r12d, r12d
.Lb_cf_spawn:
    cmp     r12d, NUM_WORKERS
    jae     .Lb_cf_join
    mov     rsi, r12
    inc     rsi
    imul    rsi, rsi, STACK_SZ
    add     rsi, rbx
    sub     rsi, 16
    mov     [rsi], r12                  # wid
    mov     rax, r12
    imul    rax, rax, EXP_B_CACHE_64M
    add     rax, r13
    mov     [rsi + 8], rax              # r14 TLS base

    mov     edi, CLONE_THREAD_FLAGS
    xor     edx, edx
    xor     r10d, r10d
    xor     r8d, r8d
    mov     eax, SYS_CLONE
    syscall
    test    rax, rax
    jz      .Lb_cf_child
    inc     r12d
    jmp     .Lb_cf_spawn

.Lb_cf_child:
    mov     rdi, [rsp]
    mov     r14, [rsp + 8]
    call    exp_b_worker_body
    lock dec dword ptr [rip + g_b_remaining]
    jnz     .Lb_cf_exit
    lea     rdi, [rip + g_b_remaining]
    mov     esi, FUTEX_WAKE_PRIVATE
    mov     edx, 1
    xor     r10d, r10d
    xor     r8d, r8d
    xor     r9d, r9d
    mov     eax, SYS_FUTEX
    syscall
.Lb_cf_exit:
    xor     edi, edi
    mov     eax, SYS_EXIT
    syscall

.Lb_cf_join:
    mov     edx, [rip + g_b_remaining]
    test    edx, edx
    jz      .Lb_cf_done
    lea     rdi, [rip + g_b_remaining]
    mov     esi, FUTEX_WAIT_PRIVATE
    xor     r10d, r10d
    xor     r8d, r8d
    xor     r9d, r9d
    mov     eax, SYS_FUTEX
    syscall
    jmp     .Lb_cf_join

.Lb_cf_done:
    mov     rdi, r13
    mov     rsi, EXP_B_CACHE_64M * NUM_WORKERS
    call    free_mem
    mov     rax, [rip + g_b_shared]
    mov     rax, [rax + 8]
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    ret

# B.4: 8x clone(CLONE_VM) persistent worker pool (reused r14 TLS slabs, 0 minflt!)
.align 16
exp_b_pool_start:
    push    rbx
    push    r12
    mov     dword ptr [rip + g_b_pool_gen], 0
    mov     dword ptr [rip + g_b_pool_stop], 0
    mov     rbx, [rip + g_b_stacks]
    xor     r12d, r12d
.Lb_ps_lp:
    cmp     r12d, NUM_WORKERS
    jae     .Lb_ps_done
    mov     rsi, r12
    inc     rsi
    imul    rsi, rsi, STACK_SZ
    add     rsi, rbx
    sub     rsi, 16
    mov     [rsi], r12
    mov     rax, r12
    imul    rax, rax, EXP_B_CACHE_64M
    add     rax, [rip + g_b_tls_slab]
    mov     [rsi + 8], rax

    mov     edi, CLONE_THREAD_FLAGS
    xor     edx, edx
    xor     r10d, r10d
    xor     r8d, r8d
    mov     eax, SYS_CLONE
    syscall
    test    rax, rax
    jz      .Lb_pool_thread
    inc     r12d
    jmp     .Lb_ps_lp
.Lb_ps_done:
    pop     r12
    pop     rbx
    ret

.Lb_pool_thread:
    mov     r12, [rsp]                  # wid
    mov     r14, [rsp + 8]              # pinned r14 TLS base
    xor     r13d, r13d                  # last_gen = 0
.Lb_pt_wait:
    mov     eax, [rip + g_b_pool_gen]
    cmp     eax, r13d
    jne     .Lb_pt_run
    cmp     dword ptr [rip + g_b_pool_stop], 0
    jne     .Lb_pt_exit
    lea     rdi, [rip + g_b_pool_gen]
    mov     esi, FUTEX_WAIT_PRIVATE
    mov     edx, r13d
    xor     r10d, r10d
    xor     r8d, r8d
    xor     r9d, r9d
    mov     eax, SYS_FUTEX
    syscall
    jmp     .Lb_pt_wait
.Lb_pt_run:
    mov     r13d, eax
    cmp     dword ptr [rip + g_b_pool_stop], 0
    jne     .Lb_pt_exit
    mov     rdi, r12
    call    exp_b_worker_body
    lock dec dword ptr [rip + g_b_pool_done]
    jnz     .Lb_pt_wait
    lea     rdi, [rip + g_b_pool_done]
    mov     esi, FUTEX_WAKE_PRIVATE
    mov     edx, 1
    xor     r10d, r10d
    xor     r8d, r8d
    xor     r9d, r9d
    mov     eax, SYS_FUTEX
    syscall
    jmp     .Lb_pt_wait
.Lb_pt_exit:
    xor     edi, edi
    mov     eax, SYS_EXIT
    syscall

.align 16
exp_b_pool_stop_all:
    mov     dword ptr [rip + g_b_pool_stop], 1
    lock inc dword ptr [rip + g_b_pool_gen]
    lea     rdi, [rip + g_b_pool_gen]
    mov     esi, FUTEX_WAKE_PRIVATE
    mov     edx, NUM_WORKERS
    xor     r10d, r10d
    xor     r8d, r8d
    xor     r9d, r9d
    mov     eax, SYS_FUTEX
    syscall
    ret

.align 16
bench_b_clone_pool:
    mov     rax, [rip + g_b_shared]
    mov     qword ptr [rax], 0
    mov     qword ptr [rax + 8], 0
    mov     dword ptr [rip + g_b_pool_done], NUM_WORKERS
    lock inc dword ptr [rip + g_b_pool_gen]
    lea     rdi, [rip + g_b_pool_gen]
    mov     esi, FUTEX_WAKE_PRIVATE
    mov     edx, NUM_WORKERS
    xor     r10d, r10d
    xor     r8d, r8d
    xor     r9d, r9d
    mov     eax, SYS_FUTEX
    syscall
.Lb_cp_wait:
    mov     edx, [rip + g_b_pool_done]
    test    edx, edx
    jz      .Lb_cp_done
    lea     rdi, [rip + g_b_pool_done]
    mov     esi, FUTEX_WAIT_PRIVATE
    xor     r10d, r10d
    xor     r8d, r8d
    xor     r9d, r9d
    mov     eax, SYS_FUTEX
    syscall
    jmp     .Lb_cp_wait
.Lb_cp_done:
    mov     rax, [rip + g_b_shared]
    mov     rax, [rax + 8]
    ret

.align 16
run_exp_b:
    push    rbx
    push    rbp
    lea     rdi, [rip + s_exp_b]
    mov     esi, s_exp_b_len
    call    print_str

    call    exp_b_setup

    # B.1: fork() COW static split
    mov     qword ptr [rip + g_b_mode], 0
    lea     rdi, [rip + bench_b_fork]
    call    run_bench
    mov     rbx, rax                    # base_ns
    mov     rbp, [rip + g_last_chk]     # base_chk
    lea     rdi, [rip + s_b_fork_s]
    mov     esi, 36
    mov     rdx, rbx
    mov     rcx, [rip + g_last_minflt]
    xor     r8d, r8d
    mov     r9d, 1
    call    print_bench_minflt

    # B.2: fork() COW guided steal
    mov     qword ptr [rip + g_b_mode], 1
    lea     rdi, [rip + bench_b_fork]
    call    run_bench
    xor     r9d, r9d
    cmp     [rip + g_last_chk], rbp
    sete    r9b
    lea     rdi, [rip + s_b_fork_g]
    mov     esi, 36
    mov     rdx, rax
    mov     rcx, [rip + g_last_minflt]
    mov     r8, rbx
    call    print_bench_minflt

    # B.3: clone(CLONE_VM) fresh 8x64 MiB TLS + r14 + guided steal
    mov     qword ptr [rip + g_b_mode], 1
    lea     rdi, [rip + bench_b_clone_fresh]
    call    run_bench
    xor     r9d, r9d
    cmp     [rip + g_last_chk], rbp
    sete    r9b
    lea     rdi, [rip + s_b_cln_f]
    mov     esi, 36
    mov     rdx, rax
    mov     rcx, [rip + g_last_minflt]
    mov     r8, rbx
    call    print_bench_minflt

    # B.4: clone(CLONE_VM) persistent pool + r14 reused TLS + guided steal
    call    exp_b_pool_start
    mov     qword ptr [rip + g_b_mode], 1
    lea     rdi, [rip + bench_b_clone_pool]
    call    run_bench
    xor     r9d, r9d
    cmp     [rip + g_last_chk], rbp
    sete    r9b
    lea     rdi, [rip + s_b_cln_p]
    mov     esi, 36
    mov     rdx, rax
    mov     rcx, [rip + g_last_minflt]
    mov     r8, rbx
    call    print_bench_minflt
    call    exp_b_pool_stop_all

    call    exp_b_teardown
    pop     rbp
    pop     rbx
    ret

# =============================================================================
# EXPERIMENT C: Branchless/SIMD Level Normalization & level_is_geq Fast-Path
#
# Level Arena layout (16B/node, mirrors x86_64/01_core.s):
#   +0: tag (0=ZERO, 1=SUCC, 2=MAX, 3=IMAX, 4=PARAM)
#   +4: a   (child for SUCC, lhs for MAX, param_id for PARAM)
#   +8: b   (rhs for MAX)
#   +12: 0
#
# Packed pre-normalized table LEVEL_NORM[id] (8B/node):
#   If simple (Zero, Param, or Succ^k(Zero/Param)):
#     bits 0..31  = base_id (0=Zero, 1..64=Param_id)
#     bits 32..63 = offset (k)
#   If complex (Max(a, b) or Succ^k(Max(a, b))):
#     bit 31 = 1 (complex flag)
#     bits 0..30 = base_node_id (the Max node ID)
#     bits 32..63 = offset (k)
# =============================================================================

.align 16
exp_c_setup:
    push    rbx
    push    rbp
    push    r12
    push    r13
    push    r14

    mov     rdi, EXP_C_LEVELS * 16
    call    alloc_mem
    mov     [rip + g_c_arena], rax
    mov     rbx, rax                    # arena

    mov     rdi, EXP_C_LEVELS * 8
    call    alloc_mem
    mov     [rip + g_c_norm], rax
    mov     rbp, rax                    # norm

    # Build deterministic Level universe:
    #   ID 0: Zero
    mov     dword ptr [rbx], LVL_ZERO
    mov     qword ptr [rbp], 0          # base=0, off=0

    #   IDs 1..16: Param(1..16)
    mov     ecx, 1
.Lc_mk_params:
    cmp     ecx, 17
    jae     .Lc_mk_succs
    mov     rax, rcx
    shl     rax, 4
    mov     dword ptr [rbx + rax], LVL_PARAM
    mov     [rbx + rax + 4], ecx
    mov     [rbp + rcx * 8], rcx        # base=ecx, off=0
    inc     ecx
    jmp     .Lc_mk_params

    #   IDs 17..67: Succ^1..3 of Zero and Params 1..16 (17 bases x 3 = 51 nodes)
.Lc_mk_succs:
    mov     r12d, 17                    # next_id
    xor     r13d, r13d                  # base_node = 0..16
.Lc_succ_base_lp:
    cmp     r13d, 17
    jae     .Lc_mk_maxs
    mov     r14d, r13d                  # prev_id = base_node
    mov     ecx, 1                      # offset = 1..3
.Lc_succ_k_lp:
    cmp     ecx, 4
    jae     .Lc_succ_base_next
    mov     rax, r12
    shl     rax, 4
    mov     dword ptr [rbx + rax], LVL_SUCC
    mov     [rbx + rax + 4], r14d
    # norm = base_id | (offset << 32)
    mov     rax, rcx
    shl     rax, 32
    or      rax, r13
    mov     [rbp + r12 * 8], rax
    mov     r14d, r12d
    inc     r12d
    inc     ecx
    jmp     .Lc_succ_k_lp
.Lc_succ_base_next:
    inc     r13d
    jmp     .Lc_succ_base_lp

    #   IDs 68..195: 128 Max(a, b) nodes over simple levels (IDs 1..67)
    #   Note: pairs (68+2k, 68+2k+1) are Max(u, v) and Max(v, u) for realistic equiv tests!
.Lc_mk_maxs:
    xor     ecx, ecx                    # k = 0..63
.Lc_max_lp:
    cmp     ecx, 64
    jae     .Lc_mk_queries
    mov     eax, ecx
    and     eax, 15
    inc     eax                         # u in 1..16
    mov     edx, ecx
    add     edx, 5
    and     edx, 15
    inc     edx                         # v in 1..16
    # Optionally bump u to Succ(u) for half of them
    test    ecx, 1
    jz      .Lc_max_no_s
    # Succ(u) is at ID 17 + u*3
    imul    eax, eax, 3
    add     eax, 17
.Lc_max_no_s:
    # Node r12d = Max(u, v)
    mov     r8, r12
    shl     r8, 4
    mov     dword ptr [rbx + r8], LVL_MAX
    mov     [rbx + r8 + 4], eax
    mov     [rbx + r8 + 8], edx
    mov     r9d, r12d
    or      r9d, 0x80000000             # complex flag
    mov     [rbp + r12 * 8], r9
    inc     r12d
    # Node r12d = Max(v, u) (semantically equivalent!)
    mov     r8, r12
    shl     r8, 4
    mov     dword ptr [rbx + r8], LVL_MAX
    mov     [rbx + r8 + 4], edx
    mov     [rbx + r8 + 8], eax
    mov     r9d, r12d
    or      r9d, 0x80000000
    mov     [rbp + r12 * 8], r9
    inc     r12d
    inc     ecx
    jmp     .Lc_max_lp

.Lc_mk_queries:
    # Allocate C1 queries (4M x 8B)
    mov     rdi, EXP_C1_QUERIES * 8
    call    alloc_mem
    mov     [rip + g_c_q1], rax
    mov     r8, rax
    mov     rax, 0x123456789ABCDEF1     # PRNG state
    xor     ecx, ecx
.Lc_q1_lp:
    cmp     ecx, EXP_C1_QUERIES
    jae     .Lc_mk_lists
    # Step PRNG
    mov     rdx, rax
    shr     rdx, 12
    xor     rax, rdx
    mov     rdx, rax
    shl     rdx, 25
    xor     rax, rdx
    mov     rdx, rax
    shr     rdx, 27
    xor     rax, rdx

    # Mix: 35% identical, 35% same-base/zero offsets, 20% Max, 10% distinct params
    mov     r9d, eax
    and     r9d, 127
    cmp     r9d, 45                     # ~35% identical
    jb      .Lc_q1_eq
    cmp     r9d, 90                     # ~35% offset-only (same param or vs Zero)
    jb      .Lc_q1_off
    cmp     r9d, 115                    # ~20% Max comparisons
    jb      .Lc_q1_max
    # ~10% distinct params
    mov     r10d, eax
    shr     r10d, 8
    and     r10d, 15
    inc     r10d
    mov     r11d, r10d
    add     r11d, 3
    and     r11d, 15
    inc     r11d
    jmp     .Lc_q1_store
.Lc_q1_eq:
    mov     r10d, eax
    shr     r10d, 8
    and     r10d, 63
    mov     r11d, r10d
    jmp     .Lc_q1_store
.Lc_q1_off:
    # Pick base b in 0..16, offset k1 in 0..3, k2 in 0..3
    mov     r10d, eax
    shr     r10d, 8
    and     r10d, 15                    # b in 0..15
    mov     edx, eax
    shr     edx, 12
    and     edx, 3                      # k1 in 0..3
    test    edx, edx
    jz      .Lc_q1_o1_ok
    imul    r10d, r10d, 3
    lea     r10d, [r10d + edx + 16]
.Lc_q1_o1_ok:
    mov     r11d, eax
    shr     r11d, 8
    and     r11d, 15
    # 25% of offset tests compare against Zero+k2
    test    eax, 0x10000
    jz      .Lc_q1_o2_same
    xor     r11d, r11d
.Lc_q1_o2_same:
    mov     edx, eax
    shr     edx, 14
    and     edx, 3
    test    edx, edx
    jz      .Lc_q1_store
    imul    r11d, r11d, 3
    lea     r11d, [r11d + edx + 16]
    jmp     .Lc_q1_store
.Lc_q1_max:
    # Pick a Max node (68..195) vs its pair or a component
    mov     r10d, eax
    shr     r10d, 8
    and     r10d, 127
    add     r10d, 68
    test    eax, 0x20000
    jz      .Lc_q1_max_pair
    # Compare Max(u,v) vs u or v
    mov     r11d, r10d
    shl     r11d, 4
    mov     r11d, [rbx + r11 + 4]
    jmp     .Lc_q1_store
.Lc_q1_max_pair:
    mov     r11d, r10d
    xor     r11d, 1                     # Max(u,v) vs Max(v,u)
.Lc_q1_store:
    mov     [r8 + rcx * 8], r10d
    mov     [r8 + rcx * 8 + 4], r11d
    inc     ecx
    jmp     .Lc_q1_lp

.Lc_mk_lists:
    # Allocate C2 4-level Const lists (4M x 16B each)
    mov     rdi, EXP_C2_QUERIES * 16
    call    alloc_mem
    mov     [rip + g_c_lists1], rax
    mov     rdi, EXP_C2_QUERIES * 16
    call    alloc_mem
    mov     [rip + g_c_lists2], rax
    mov     r8, [rip + g_c_lists1]
    mov     r9, rax

    mov     rax, 0xCAFEBABE12345679
    xor     ecx, ecx
.Lc_q2_lp:
    cmp     ecx, EXP_C2_QUERIES
    jae     .Lc_setup_done
    mov     rdx, rax
    shr     rdx, 12
    xor     rax, rdx
    mov     rdx, rax
    shl     rdx, 25
    xor     rax, rdx

    # Fill 4 level IDs into list1 & list2
    mov     r10d, eax
    and     r10d, 63
    mov     r11d, eax
    shr     r11d, 6
    and     r11d, 63
    mov     edx, eax
    shr     edx, 12
    and     edx, 63
    mov     r12d, eax
    shr     r12d, 18
    and     r12d, 63

    mov     r13, rcx
    shl     r13, 4
    mov     [r8 + r13],      r10d
    mov     [r8 + r13 + 4],  r11d
    mov     [r8 + r13 + 8],  edx
    mov     [r8 + r13 + 12], r12d
    mov     [r9 + r13],      r10d
    mov     [r9 + r13 + 4],  r11d
    mov     [r9 + r13 + 8],  edx
    mov     [r9 + r13 + 12], r12d

    # Mix: 70% structurally identical, 15% semantically equiv (Max(u,v) vs Max(v,u)), 15% unequal
    mov     r14d, eax
    shr     r14d, 24
    and     r14d, 127
    cmp     r14d, 90                    # 70% identical
    jb      .Lc_q2_next
    cmp     r14d, 109                   # 15% semantically equiv in lane (ecx & 3)
    jb      .Lc_q2_equiv
    # 15% unequal in lane (ecx & 3)
    mov     r14d, ecx
    and     r14d, 3
    lea     r14, [r13 + r14 * 4]
    mov     dword ptr [r8 + r14], 1
    mov     dword ptr [r9 + r14], 2
    jmp     .Lc_q2_next
.Lc_q2_equiv:
    mov     r14d, ecx
    and     r14d, 3
    lea     r14, [r13 + r14 * 4]
    mov     r10, rax
    shr     r10, 32
    and     r10d, 126
    add     r10d, 68                    # Max(u,v)
    lea     r11d, [r10d + 1]            # Max(v,u)
    mov     [r8 + r14], r10d
    mov     [r9 + r14], r11d
.Lc_q2_next:
    inc     ecx
    jmp     .Lc_q2_lp

.Lc_setup_done:
    pop     r14
    pop     r13
    pop     r12
    pop     rbp
    pop     rbx
    ret

.align 16
exp_c_teardown:
    mov     rdi, [rip + g_c_arena]
    mov     rsi, EXP_C_LEVELS * 16
    call    free_mem
    mov     rdi, [rip + g_c_norm]
    mov     rsi, EXP_C_LEVELS * 8
    call    free_mem
    mov     rdi, [rip + g_c_q1]
    mov     rsi, EXP_C1_QUERIES * 8
    call    free_mem
    mov     rdi, [rip + g_c_lists1]
    mov     rsi, EXP_C2_QUERIES * 16
    call    free_mem
    mov     rdi, [rip + g_c_lists2]
    mov     rsi, EXP_C2_QUERIES * 16
    call    free_mem
    ret

# --- C1.1: Current Scalar Recursive/Branchy level_is_geq_core (mirrors 01_core.s) ---
#   r15 = LEVEL_ARENA base
#   edi = l1, esi = l2, edx = balance -> eax (0/1)
.align 16
scalar_level_to_offset:
    # edi = l -> eax = base_id, edx = offset
    xor     edx, edx
.Lslto_lp:
    test    edi, edi
    jz      .Lslto_done
    mov     eax, edi
    shl     eax, 4
    cmp     dword ptr [r15 + rax], LVL_SUCC
    jne     .Lslto_done
    mov     edi, [r15 + rax + 4]
    inc     edx
    jmp     .Lslto_lp
.Lslto_done:
    mov     eax, edi
    ret

.align 16
scalar_level_is_geq:
    push    rbx
    push    r12
    push    r13
    push    r14
    mov     r12d, edi
    mov     r13d, esi
    mov     r14d, edx

    cmp     r12d, r13d
    jne     .Lsgq_strip
    cmp     r14d, 0
    jge     .Lsgq_yes
.Lsgq_strip:
    mov     edi, r12d
    call    scalar_level_to_offset
    mov     r12d, eax
    add     r14d, edx
    mov     edi, r13d
    call    scalar_level_to_offset
    mov     r13d, eax
    sub     r14d, edx

    test    r13d, r13d
    jnz     .Lsgq_chk_eq
    cmp     r14d, 0
    jge     .Lsgq_yes
.Lsgq_chk_eq:
    cmp     r12d, r13d
    jne     .Lsgq_chk_l1_zero
    cmp     r14d, 0
    jge     .Lsgq_yes
    jmp     .Lsgq_no
.Lsgq_chk_l1_zero:
    test    r12d, r12d
    jnz     .Lsgq_tags
    cmp     r14d, 0
    jl      .Lsgq_no
.Lsgq_tags:
    mov     eax, r13d
    shl     eax, 4
    cmp     dword ptr [r15 + rax], LVL_MAX
    je      .Lsgq_l2_max
    mov     eax, r12d
    shl     eax, 4
    cmp     dword ptr [r15 + rax], LVL_MAX
    je      .Lsgq_l1_max
    jmp     .Lsgq_no
.Lsgq_l2_max:
    mov     ebx, [r15 + rax + 8]
    mov     edi, r12d
    mov     esi, [r15 + rax + 4]
    mov     edx, r14d
    call    scalar_level_is_geq
    test    eax, eax
    jz      .Lsgq_no
    mov     edi, r12d
    mov     esi, ebx
    mov     edx, r14d
    call    scalar_level_is_geq
    jmp     .Lsgq_ret
.Lsgq_l1_max:
    mov     ebx, [r15 + rax + 8]
    mov     edi, [r15 + rax + 4]
    mov     esi, r13d
    mov     edx, r14d
    call    scalar_level_is_geq
    test    eax, eax
    jnz     .Lsgq_yes
    mov     edi, ebx
    mov     esi, r13d
    mov     edx, r14d
    call    scalar_level_is_geq
    jmp     .Lsgq_ret
.Lsgq_yes:
    mov     eax, 1
    jmp     .Lsgq_ret
.Lsgq_no:
    xor     eax, eax
.Lsgq_ret:
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    ret

# --- C1.2: Packed u64 (base, offset) + Branchless Fast-Path level_is_geq ---
#   r15 = LEVEL_ARENA, r14 = LEVEL_NORM
#   edi = l1, esi = l2 -> eax (0/1)
#   Fast path (zero branches for simple levels, zero level_to_offset loops!):
#     p1 = LEVEL_NORM[l1], p2 = LEVEL_NORM[l2]
#     if (!((p1 | p2) & 0x80000000)):
#       return (off1 >= off2) & ((base1 == base2) | (base2 == 0))
.align 16
fast_level_is_geq:
    mov     rax, [r14 + rdi * 8]
    mov     rdx, [r14 + rsi * 8]
    mov     ecx, eax
    or      ecx, edx
    test    ecx, ecx
    js      .Lfgq_complex               # sign bit = bit 31 = complex Max/IMax!
    # 100% BRANCHLESS simple level comparison!
    cmp     eax, edx                    # base1 == base2 (low 32 bits)
    sete    cl
    test    edx, edx                    # base2 == 0
    sete    r8b
    or      cl, r8b
    shr     rax, 32                     # off1
    shr     rdx, 32                     # off2
    cmp     eax, edx                    # off1 >= off2
    setae   r8b
    and     cl, r8b
    movzx   eax, cl
    ret
.Lfgq_complex:
    # Handle 1-level Max without recursion or level_to_offset!
    # Check if l2 is Max (edx < 0)
    test    edx, edx
    js      .Lfgq_l2_max
    # l1 is Max(a, b), l2 is simple (rdx): true iff geq(a, l2) | geq(b, l2)
    and     eax, 0x7FFFFFFF
    shl     eax, 4
    mov     r8d, [r15 + rax + 4]        # a
    mov     r9d, [r15 + rax + 8]        # b
    # Inline branchless geq(a, rdx)
    mov     rcx, [r14 + r8 * 8]
    cmp     ecx, edx
    sete    r10b
    test    edx, edx
    sete    r11b
    or      r10b, r11b
    shr     rcx, 32
    mov     r8, rdx
    shr     r8, 32
    cmp     ecx, r8d
    setae   r11b
    and     r10b, r11b
    # Inline branchless geq(b, rdx)
    mov     rcx, [r14 + r9 * 8]
    cmp     ecx, edx
    sete    al
    test    edx, edx
    sete    r11b
    or      al, r11b
    shr     rcx, 32
    cmp     ecx, r8d
    setae   r11b
    and     al, r11b
    or      al, r10b
    movzx   eax, al
    ret
.Lfgq_l2_max:
    # l2 is Max(a, b): need geq(l1, a) & geq(l1, b)
    push    rbx
    push    rbp
    mov     ebx, edi                    # l1
    and     edx, 0x7FFFFFFF
    shl     edx, 4
    mov     ebp, [r15 + rdx + 8]        # b
    mov     esi, [r15 + rdx + 4]        # a
    call    fast_level_is_geq
    test    eax, eax
    jz      .Lfgq_l2m_no
    mov     edi, ebx
    mov     esi, ebp
    call    fast_level_is_geq
    pop     rbp
    pop     rbx
    ret
.Lfgq_l2m_no:
    xor     eax, eax
    pop     rbp
    pop     rbx
    ret

.align 16
bench_c1_scalar:
    push    rbx
    push    r12
    push    r13
    push    r15
    mov     r15, [rip + g_c_arena]
    mov     r12, [rip + g_c_q1]
    xor     r13, r13                    # chk
    xor     ebx, ebx
.Lbc1s_lp:
    cmp     ebx, EXP_C1_QUERIES
    jae     .Lbc1s_done
    mov     edi, [r12 + rbx * 8]
    mov     esi, [r12 + rbx * 8 + 4]
    xor     edx, edx
    call    scalar_level_is_geq
    rol     r13, 1
    xor     r13, rax
    inc     ebx
    jmp     .Lbc1s_lp
.Lbc1s_done:
    mov     rax, r13
    pop     r15
    pop     r13
    pop     r12
    pop     rbx
    ret

.align 16
bench_c1_fast:
    push    rbx
    push    r12
    push    r13
    push    r14
    push    r15
    mov     r15, [rip + g_c_arena]
    mov     r14, [rip + g_c_norm]
    mov     r12, [rip + g_c_q1]
    xor     r13, r13                    # chk
    xor     ebx, ebx
.Lbc1f_lp:
    cmp     ebx, EXP_C1_QUERIES
    jae     .Lbc1f_done
    mov     edi, [r12 + rbx * 8]
    mov     esi, [r12 + rbx * 8 + 4]
    # Inline fast path for simple levels!
    mov     rax, [r14 + rdi * 8]
    mov     rdx, [r14 + rsi * 8]
    mov     ecx, eax
    or      ecx, edx
    test    ecx, ecx
    js      .Lbc1f_slow
    cmp     eax, edx
    sete    cl
    test    edx, edx
    sete    r8b
    or      cl, r8b
    shr     rax, 32
    shr     rdx, 32
    cmp     eax, edx
    setae   r8b
    and     cl, r8b
    movzx   eax, cl
    jmp     .Lbc1f_acc
.Lbc1f_slow:
    call    fast_level_is_geq
.Lbc1f_acc:
    rol     r13, 1
    xor     r13, rax
    inc     ebx
    jmp     .Lbc1f_lp
.Lbc1f_done:
    mov     rax, r13
    pop     r15
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    ret

# --- C2.1: Current Scalar lvl_list_eq (4-level Const lists) ---
.align 16
bench_c2_scalar:
    push    rbx
    push    rbp
    push    r12
    push    r13
    push    r14
    push    r15
    mov     r15, [rip + g_c_arena]
    mov     r12, [rip + g_c_lists1]
    mov     r13, [rip + g_c_lists2]
    xor     r14, r14                    # chk
    xor     ebx, ebx
.Lbc2s_lp:
    cmp     ebx, EXP_C2_QUERIES
    jae     .Lbc2s_done
    mov     rbp, rbx
    shl     rbp, 4
    xor     ecx, ecx                    # lane 0..3
.Lbc2s_lane:
    cmp     ecx, 4
    jae     .Lbc2s_eq
    lea     rax, [rbp + rcx * 4]
    mov     edi, [r12 + rax]
    mov     esi, [r13 + rax]
    cmp     edi, esi
    je      .Lbc2s_next_lane
    # Call scalar level_is_equiv = geq(l1,l2) && geq(l2,l1)
    push    rcx
    push    rdi
    push    rsi
    xor     edx, edx
    call    scalar_level_is_geq
    pop     rdi                         # swapped: l2
    pop     rsi                         # swapped: l1
    test    eax, eax
    jz      .Lbc2s_neq_pop
    xor     edx, edx
    call    scalar_level_is_geq
    pop     rcx
    test    eax, eax
    jz      .Lbc2s_neq
.Lbc2s_next_lane:
    inc     ecx
    jmp     .Lbc2s_lane
.Lbc2s_neq_pop:
    pop     rcx
.Lbc2s_neq:
    xor     eax, eax
    jmp     .Lbc2s_acc
.Lbc2s_eq:
    mov     eax, 1
.Lbc2s_acc:
    rol     r14, 1
    xor     r14, rax
    inc     ebx
    jmp     .Lbc2s_lp
.Lbc2s_done:
    mov     rax, r14
    pop     r15
    pop     r14
    pop     r13
    pop     r12
    pop     rbp
    pop     rbx
    ret

# --- C2.2: 4-Way SSE2 pcmpeqd+pmovmskb + Packed Branchless level_is_equiv ---
.align 16
bench_c2_simd:
    push    rbx
    push    rbp
    push    r12
    push    r13
    push    r14
    push    r15
    mov     r15, [rip + g_c_arena]
    mov     r14, [rip + g_c_norm]
    mov     r12, [rip + g_c_lists1]
    mov     r13, [rip + g_c_lists2]
    xor     rbp, rbp                    # chk
    xor     ebx, ebx
.Lbc2v_lp:
    cmp     ebx, EXP_C2_QUERIES
    jae     .Lbc2v_done
    mov     rax, rbx
    shl     rax, 4
    movdqu  xmm0, [r12 + rax]
    movdqu  xmm1, [r13 + rax]
    pcmpeqd xmm0, xmm1
    pmovmskb ecx, xmm0
    cmp     ecx, 0xFFFF
    jne     .Lbc2v_mismatch
    mov     eax, 1
    rol     rbp, 1
    xor     rbp, rax
    inc     ebx
    jmp     .Lbc2v_lp
.Lbc2v_mismatch:
    # Check only mismatched lanes using bitmask (~ecx & 0xFFFF)!
    not     ecx
    and     ecx, 0xFFFF
    push    rax                         # save offset
.Lbc2v_mlane:
    bsf     edx, ecx                    # first mismatched byte (0,4,8,12)
    mov     rax, [rsp]
    add     rax, rdx
    mov     edi, [r12 + rax]
    mov     esi, [r13 + rax]
    push    rcx
    push    rdx
    push    rdi
    push    rsi
    call    fast_level_is_geq
    pop     rdi                         # swapped
    pop     rsi
    test    eax, eax
    jz      .Lbc2v_fail_pop
    call    fast_level_is_geq
    pop     rdx
    pop     rcx
    test    eax, eax
    jz      .Lbc2v_fail
    # Clear the 4 bits of this lane in ecx via shift by dl
    push    rcx
    mov     ecx, edx
    mov     r8d, 0xF
    shl     r8d, cl
    pop     rcx
    not     r8d
    and     ecx, r8d
    jnz     .Lbc2v_mlane
    add     rsp, 8
    mov     eax, 1
    jmp     .Lbc2v_acc
.Lbc2v_fail_pop:
    add     rsp, 16
.Lbc2v_fail:
    add     rsp, 8
    xor     eax, eax
.Lbc2v_acc:
    rol     rbp, 1
    xor     rbp, rax
    inc     ebx
    jmp     .Lbc2v_lp
.Lbc2v_done:
    mov     rax, rbp
    pop     r15
    pop     r14
    pop     r13
    pop     r12
    pop     rbp
    pop     rbx
    ret

.align 16
run_exp_c:
    push    rbx
    push    rbp
    lea     rdi, [rip + s_exp_c]
    mov     esi, s_exp_c_len
    call    print_str

    call    exp_c_setup

    # C1
    lea     rdi, [rip + s_c1_hdr]
    mov     esi, s_c1_hdr_len
    call    print_str

    lea     rdi, [rip + bench_c1_scalar]
    call    run_bench
    mov     rbx, rax
    mov     rbp, [rip + g_last_chk]
    lea     rdi, [rip + s_c1_scal]
    mov     esi, 36
    mov     rdx, rbx
    mov     ecx, EXP_C1_QUERIES
    xor     r8d, r8d
    mov     r9d, 1
    call    print_bench_nsop

    lea     rdi, [rip + bench_c1_fast]
    call    run_bench
    xor     r9d, r9d
    cmp     [rip + g_last_chk], rbp
    sete    r9b
    lea     rdi, [rip + s_c1_fast]
    mov     esi, 36
    mov     rdx, rax
    mov     ecx, EXP_C1_QUERIES
    mov     r8, rbx
    call    print_bench_nsop

    # C2
    lea     rdi, [rip + s_c2_hdr]
    mov     esi, s_c2_hdr_len
    call    print_str

    lea     rdi, [rip + bench_c2_scalar]
    call    run_bench
    mov     rbx, rax
    mov     rbp, [rip + g_last_chk]
    lea     rdi, [rip + s_c2_scal]
    mov     esi, 36
    mov     rdx, rbx
    mov     ecx, EXP_C2_QUERIES
    xor     r8d, r8d
    mov     r9d, 1
    call    print_bench_nsop

    lea     rdi, [rip + bench_c2_simd]
    call    run_bench
    xor     r9d, r9d
    cmp     [rip + g_last_chk], rbp
    sete    r9b
    lea     rdi, [rip + s_c2_simd]
    mov     esi, 36
    mov     rdx, rax
    mov     ecx, EXP_C2_QUERIES
    mov     r8, rbx
    call    print_bench_nsop

    call    exp_c_teardown
    pop     rbp
    pop     rbx
    ret

# =============================================================================
# EXPERIMENT D: Pipelined Streaming Phase 1 (pread() + SSSE3 vs mmap())
#
# Scans real 1.96 GB Mathlib.MeasureTheory.Integral.Bochner.Basic.ndjson
# across 8 clone(CLONE_VM) threads.
#
# Every thread runs the exact same SSSE3/SSE2 structural NDJSON scanner:
#   - Counts '\n' (lines), '"' (quotes), ':' (colons), and SSSE3 pshufb
#     structural JSON tokens ({ } [ ] : , " \n) across every single byte!
#   - All 4 variants produce 100% identical 64-bit checksum!
#
#   D.1: 8T mmap(PROT_READ, MAP_PRIVATE) demand-paging + munmap
#   D.2: 8T mmap(PROT_READ, MAP_PRIVATE | MAP_POPULATE) + munmap
#   D.3: 8T pread() into 256 KiB L2-sized reusable per-thread buffers
#   D.4: 8T pread() into  64 KiB reusable per-thread buffers
# =============================================================================

# SSSE3/SSE2 NDJSON scanner over buffer [rdi, rdi+rsi), accumulating into [rdx]:
#   [rdx+0]  += lines ('\n')
#   [rdx+8]  += quotes ('"')
#   [rdx+16] += colons (':')
#   [rdx+24] += structural chars (SSSE3 pshufb nibble LUT)
.align 16
scan_ndjson_ssse3:
    push    rbx
    push    r12
    push    r13
    push    r14
    push    r15
    mov     r8, [rdx]                   # lines
    mov     r9, [rdx + 8]               # quotes
    mov     r10, [rdx + 16]             # colons
    mov     r11, [rdx + 24]             # structs

    movdqa  xmm8,  [rip + c_nl]
    movdqa  xmm9,  [rip + c_quote]
    movdqa  xmm10, [rip + c_colon]
    movdqa  xmm11, [rip + c_lo_mask]
    movdqa  xmm12, [rip + c_lo_lut]
    movdqa  xmm13, [rip + c_hi_lut]
    pxor    xmm14, xmm14

    mov     rcx, rsi
    shr     rcx, 4                      # 16-byte chunks
    test    rcx, rcx
    jz      .Lsd_tail
.Lsd_vec_lp:
    movdqu  xmm0, [rdi]
    # '\n'
    movdqa  xmm1, xmm0
    pcmpeqb xmm1, xmm8
    pmovmskb eax, xmm1
    popcnt  eax, eax
    add     r8, rax
    # '"'
    movdqa  xmm2, xmm0
    pcmpeqb xmm2, xmm9
    pmovmskb eax, xmm2
    popcnt  eax, eax
    add     r9, rax
    # ':'
    movdqa  xmm3, xmm0
    pcmpeqb xmm3, xmm10
    pmovmskb eax, xmm3
    popcnt  eax, eax
    add     r10, rax
    # SSSE3 pshufb structural nibble LUT
    movdqa  xmm4, xmm0
    pand    xmm4, xmm11                 # lo nibble
    movdqa  xmm5, xmm0
    psrlw   xmm5, 4
    pand    xmm5, xmm11                 # hi nibble
    movdqa  xmm6, xmm12
    pshufb  xmm6, xmm4
    movdqa  xmm7, xmm13
    pshufb  xmm7, xmm5
    pand    xmm6, xmm7
    pcmpeqb xmm6, xmm14                 # 0xFF where NOT structural
    pmovmskb eax, xmm6
    not     eax
    and     eax, 0xFFFF
    popcnt  eax, eax
    add     r11, rax

    add     rdi, 16
    dec     rcx
    jnz     .Lsd_vec_lp

.Lsd_tail:
    and     rsi, 15
    test    rsi, rsi
    jz      .Lsd_done
.Lsd_tail_lp:
    movzx   eax, byte ptr [rdi]
    cmp     al, 0x0A
    jne     .Lsd_t1
    inc     r8
    inc     r11
    jmp     .Lsd_t_next
.Lsd_t1:
    cmp     al, 0x22
    jne     .Lsd_t2
    inc     r9
    inc     r11
    jmp     .Lsd_t_next
.Lsd_t2:
    cmp     al, 0x3A
    jne     .Lsd_t3
    inc     r10
    inc     r11
    jmp     .Lsd_t_next
.Lsd_t3:
    cmp     al, ','
    je      .Lsd_t_st
    cmp     al, '{'
    je      .Lsd_t_st
    cmp     al, '}'
    je      .Lsd_t_st
    cmp     al, '['
    je      .Lsd_t_st
    cmp     al, ']'
    jne     .Lsd_t_next
.Lsd_t_st:
    inc     r11
.Lsd_t_next:
    inc     rdi
    dec     rsi
    jnz     .Lsd_tail_lp

.Lsd_done:
    mov     [rdx],      r8
    mov     [rdx + 8],  r9
    mov     [rdx + 16], r10
    mov     [rdx + 24], r11
    pop     r15
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    ret

# Exp D worker thread:
#   [rsp+0] = wid (0..7)
.align 16
exp_d_worker:
    mov     r12, [rsp]                  # wid
    # Compute byte slice [start, end) = [wid*fsize/8, (wid+1)*fsize/8)
    mov     rax, [rip + g_d_fsize]
    imul    rax, r12
    shr     rax, 3
    mov     r13, rax                    # start_off

    lea     rax, [r12 + 1]
    imul    rax, [rip + g_d_fsize]
    shr     rax, 3
    sub     rax, r13
    mov     r14, rax                    # remaining bytes

    # Output stats slot = g_d_worker_chk + wid * 32
    mov     r15, r12
    shl     r15, 5
    lea     rax, [rip + g_d_worker_chk]
    add     r15, rax
    mov     qword ptr [r15], 0
    mov     qword ptr [r15 + 8], 0
    mov     qword ptr [r15 + 16], 0
    mov     qword ptr [r15 + 24], 0

    mov     rax, [rip + g_d_mode]
    cmp     rax, 2
    jae     .Ledw_pread

    # mmap mode (D.1 / D.2): scan [mmap_ptr + start_off, len)
    mov     rdi, [rip + g_d_mmap_ptr]
    add     rdi, r13
    mov     rsi, r14
    mov     rdx, r15
    call    scan_ndjson_ssse3
    jmp     .Ledw_done

.Ledw_pread:
    # pread mode (D.3 = 256 KiB, D.4 = 64 KiB)
    mov     ebx, EXP_D_BUF_256K
    cmp     rax, 2
    je      .Ledw_bsz_ok
    mov     ebx, EXP_D_BUF_64K
.Ledw_bsz_ok:
    mov     rbp, r12
    imul    rbp, rbp, EXP_D_BUF_256K
    add     rbp, [rip + g_d_bufs]       # thread-local reusable buffer
.Ledw_pr_lp:
    test    r14, r14
    jz      .Ledw_done
    mov     rdx, rbx
    cmp     rdx, r14
    jbe     .Ledw_cnt_ok
    mov     rdx, r14
.Ledw_cnt_ok:
    mov     rdi, [rip + g_d_fd]
    mov     rsi, rbp
    mov     r10, r13                    # file offset
    mov     eax, SYS_PREAD64
    syscall
    cmp     rax, 0
    jle     .Ledw_done
    push    rax
    mov     rdi, rbp
    mov     rsi, rax
    mov     rdx, r15
    call    scan_ndjson_ssse3
    pop     rax
    add     r13, rax
    sub     r14, rax
    jmp     .Ledw_pr_lp

.Ledw_done:
    lock dec dword ptr [rip + g_d_remaining]
    jnz     .Ledw_exit
    lea     rdi, [rip + g_d_remaining]
    mov     esi, FUTEX_WAKE_PRIVATE
    mov     edx, 1
    xor     r10d, r10d
    xor     r8d, r8d
    xor     r9d, r9d
    mov     eax, SYS_FUTEX
    syscall
.Ledw_exit:
    xor     edi, edi
    mov     eax, SYS_EXIT
    syscall

.align 16
bench_d_run:
    push    rbx
    push    r12
    push    r13

    mov     rax, [rip + g_d_mode]
    cmp     rax, 2
    jae     .Lbdr_spawn

    # mmap file (D.1 = MAP_PRIVATE, D.2 = MAP_PRIVATE | MAP_POPULATE)
    mov     r10d, MAP_PRIVATE
    cmp     rax, 1
    jne     .Lbdr_do_mmap
    or      r10d, MAP_POPULATE
.Lbdr_do_mmap:
    xor     edi, edi
    mov     rsi, [rip + g_d_fsize]
    mov     edx, PROT_READ
    mov     r8, [rip + g_d_fd]
    xor     r9d, r9d
    mov     eax, SYS_MMAP
    syscall
    cmp     rax, -4096
    jae     .Loom_exit
    mov     [rip + g_d_mmap_ptr], rax

.Lbdr_spawn:
    mov     dword ptr [rip + g_d_remaining], NUM_WORKERS
    mov     rbx, [rip + g_d_stacks]
    xor     r12d, r12d
.Lbdr_sp_lp:
    cmp     r12d, NUM_WORKERS
    jae     .Lbdr_join
    mov     rsi, r12
    inc     rsi
    imul    rsi, rsi, STACK_SZ
    add     rsi, rbx
    sub     rsi, 16
    mov     [rsi], r12

    mov     edi, CLONE_THREAD_FLAGS
    xor     edx, edx
    xor     r10d, r10d
    xor     r8d, r8d
    mov     eax, SYS_CLONE
    syscall
    test    rax, rax
    jz      exp_d_worker
    inc     r12d
    jmp     .Lbdr_sp_lp

.Lbdr_join:
    mov     edx, [rip + g_d_remaining]
    test    edx, edx
    jz      .Lbdr_joined
    lea     rdi, [rip + g_d_remaining]
    mov     esi, FUTEX_WAIT_PRIVATE
    xor     r10d, r10d
    xor     r8d, r8d
    xor     r9d, r9d
    mov     eax, SYS_FUTEX
    syscall
    jmp     .Lbdr_join

.Lbdr_joined:
    # munmap if mmap mode (real CLI pays munmap TLB shootdown!)
    cmp     qword ptr [rip + g_d_mode], 2
    jae     .Lbdr_chk
    mov     rdi, [rip + g_d_mmap_ptr]
    mov     rsi, [rip + g_d_fsize]
    call    free_mem

.Lbdr_chk:
    # Aggregate 8 workers' exact counts into deterministic 64-bit checksum
    lea     rbx, [rip + g_d_worker_chk]
    xor     r8, r8
    xor     r9, r9
    xor     r10, r10
    xor     r11, r11
    xor     ecx, ecx
.Lbdr_sum:
    cmp     ecx, NUM_WORKERS
    jae     .Lbdr_sum_done
    mov     rax, rcx
    shl     rax, 5
    add     r8,  [rbx + rax]
    add     r9,  [rbx + rax + 8]
    add     r10, [rbx + rax + 16]
    add     r11, [rbx + rax + 24]
    inc     ecx
    jmp     .Lbdr_sum
.Lbdr_sum_done:
    imul    r8, r8, 1315423911
    mov     eax, 0x9E3779B1
    imul    r9, rax
    imul    r10, r10, 40503
    xor     r8, r9
    xor     r8, r10
    xor     r8, r11
    mov     rax, r8
    pop     r13
    pop     r12
    pop     rbx
    ret

.align 16
run_exp_d:
    push    rbx
    push    rbp
    lea     rdi, [rip + s_exp_d]
    mov     esi, s_exp_d_len
    call    print_str

    # Open corpus file
    lea     rdi, [rip + s_corpus_path]
    xor     esi, esi                    # O_RDONLY
    xor     edx, edx
    mov     eax, SYS_OPEN
    syscall
    cmp     rax, 0
    jl      .Ld_open_err
    mov     [rip + g_d_fd], rax

    # fstat to get exact byte size
    mov     rdi, rax
    lea     rsi, [rip + g_stat_buf]
    mov     eax, SYS_FSTAT
    syscall
    mov     rax, [rip + g_stat_buf + STAT_SIZE_OFF]
    mov     [rip + g_d_fsize], rax

    # Allocate 8 x 256 KiB reusable buffers + 8 x 64 KiB stacks
    mov     rdi, EXP_D_BUF_256K * NUM_WORKERS
    call    alloc_mem
    mov     [rip + g_d_bufs], rax
    # Pre-fault reusable buffers once
    xor     rcx, rcx
.Ld_pf_bufs:
    cmp     rcx, EXP_D_BUF_256K * NUM_WORKERS
    jae     .Ld_pf_done
    mov     qword ptr [rax + rcx], 0
    add     rcx, 4096
    jmp     .Ld_pf_bufs
.Ld_pf_done:
    mov     rdi, STACK_SZ * NUM_WORKERS
    call    alloc_mem
    mov     [rip + g_d_stacks], rax

    # D.1: 8T mmap() demand-paging
    mov     qword ptr [rip + g_d_mode], 0
    lea     rdi, [rip + bench_d_run]
    call    run_bench
    mov     rbx, rax                    # base_ns
    mov     rbp, [rip + g_last_chk]     # base_chk
    push    qword ptr 1
    lea     rdi, [rip + s_d_mmap]
    mov     esi, 36
    mov     rdx, rbx
    mov     rcx, [rip + g_d_fsize]
    mov     r8, [rip + g_last_minflt]
    xor     r9d, r9d
    call    print_bench_gbs
    add     rsp, 8

    # D.2: 8T mmap(MAP_POPULATE)
    mov     qword ptr [rip + g_d_mode], 1
    lea     rdi, [rip + bench_d_run]
    call    run_bench
    xor     r10d, r10d
    cmp     [rip + g_last_chk], rbp
    sete    r10b
    push    r10
    lea     rdi, [rip + s_d_pop]
    mov     esi, 36
    mov     rdx, rax
    mov     rcx, [rip + g_d_fsize]
    mov     r8, [rip + g_last_minflt]
    mov     r9, rbx
    call    print_bench_gbs
    add     rsp, 8

    # D.3: 8T pread() 256 KiB L2 buf
    mov     qword ptr [rip + g_d_mode], 2
    lea     rdi, [rip + bench_d_run]
    call    run_bench
    xor     r10d, r10d
    cmp     [rip + g_last_chk], rbp
    sete    r10b
    push    r10
    lea     rdi, [rip + s_d_pr256]
    mov     esi, 36
    mov     rdx, rax
    mov     rcx, [rip + g_d_fsize]
    mov     r8, [rip + g_last_minflt]
    mov     r9, rbx
    call    print_bench_gbs
    add     rsp, 8

    # D.4: 8T pread() 64 KiB buf
    mov     qword ptr [rip + g_d_mode], 3
    lea     rdi, [rip + bench_d_run]
    call    run_bench
    xor     r10d, r10d
    cmp     [rip + g_last_chk], rbp
    sete    r10b
    push    r10
    lea     rdi, [rip + s_d_pr64]
    mov     esi, 36
    mov     rdx, rax
    mov     rcx, [rip + g_d_fsize]
    mov     r8, [rip + g_last_minflt]
    mov     r9, rbx
    call    print_bench_gbs
    add     rsp, 8

    # Cleanup
    mov     rdi, [rip + g_d_bufs]
    mov     rsi, EXP_D_BUF_256K * NUM_WORKERS
    call    free_mem
    mov     rdi, [rip + g_d_stacks]
    mov     rsi, STACK_SZ * NUM_WORKERS
    call    free_mem
    mov     rdi, [rip + g_d_fd]
    mov     eax, SYS_CLOSE
    syscall
    pop     rbp
    pop     rbx
    ret

.Ld_open_err:
    lea     rdi, [rip + s_err_file]
    mov     esi, 38
    call    print_str
    mov     qword ptr [rip + g_any_fail], 1
    pop     rbp
    pop     rbx
    ret

# =============================================================================
# Entry Point
# =============================================================================
.globl _start
_start:
    lea     rdi, [rip + s_banner]
    mov     esi, s_banner_len
    call    print_str

    call    run_exp_a
    call    run_exp_b
    call    run_exp_c
    call    run_exp_d

    cmp     qword ptr [rip + g_any_fail], 0
    jne     .Lexit_fail
    lea     rdi, [rip + s_done]
    mov     esi, s_done_len
    call    print_str
    xor     edi, edi
    mov     eax, SYS_EXIT_GROUP
    syscall
.Lexit_fail:
    mov     edi, 1
    mov     eax, SYS_EXIT_GROUP
    syscall
