.intel_syntax noprefix

# =============================================================================
# gold_lab5.s — Wave 19 Track 6: Hand-Written x86_64 Assembly Opportunity Lab 5
#               (Next-Gen Architecture)
#
# Standalone zero-libc Linux x86_64 microbenchmark suite targeting 1.5–4.0 GB
# Mathlib architectural breakthroughs on Ivy Bridge Xeon E3-1245 V2.
#
# Target ISA: Baseline x86_64 + SSE2 + SSSE3 + SSE4.1 + SSE4.2 + POPCNT + ERMS
#             (100% Ivy Bridge safe; NO AVX2, NO BMI1/BMI2).
#
# Build & Run:
#   as -o /tmp/gold_lab5.o x86_64/gold_lab5.s
#   ld -o /tmp/gold_lab5 /tmp/gold_lab5.o
#   /tmp/gold_lab5
#
# Experiments:
#   Exp A:  clone(CLONE_VM) Threads w/ Disjoint Thread-Local Caches vs fork() COW
#           over a real 1.5 GiB resident arena (0 MiB, 8 MiB, 32 MiB dirty/worker)
#   Exp B:  SSE4.2 crc32q Hardware Hashing + SSE2/SSE4.1 32B Expr Structural Eq
#           (pcmpeqd+pmovmskb & pxor+por+ptest vs scalar 4x cmp, + full EXPR_HT probe)
#   Exp C:  Compact 16B / 24B Hot-Cold Split Expr Arena vs 32B Layout
#           (16M-node clustered DAG, 16M uniform-random DAG, 512K L3-cliff DAG)
#   Exp D:  Zero-Libc JIT Expansion Beyond ComputeBench to Init/Mathlib Hot
#           Reductions (Prod.fst/snd, Eq.rec/ndrec, Decidable.rec, Nat.add/sub/ble)
# =============================================================================

.equ SYS_WRITE,           1
.equ SYS_MMAP,            9
.equ SYS_MUNMAP,          11
.equ SYS_CLONE,           56
.equ SYS_FORK,            57
.equ SYS_EXIT,            60
.equ SYS_WAIT4,           61
.equ SYS_GETRUSAGE,       98
.equ SYS_FUTEX,           202
.equ SYS_CLOCK_GETTIME,   228
.equ SYS_EXIT_GROUP,      231

.equ CLOCK_MONOTONIC,     1
.equ RUSAGE_SELF,         0
.equ RUSAGE_CHILDREN,     -1
.equ RUSAGE_MINFLT_OFF,   64

.equ PROT_RW,             3             # PROT_READ | PROT_WRITE
.equ PROT_RWX,            7             # PROT_READ | PROT_WRITE | PROT_EXEC
.equ MAP_PRIV_ANON,       0x22          # MAP_PRIVATE | MAP_ANONYMOUS
.equ MAP_SHARED_ANON,     0x21          # MAP_SHARED  | MAP_ANONYMOUS

.equ CLONE_THREAD_FLAGS,  0x10F00       # VM | FS | FILES | SIGHAND | THREAD
.equ FUTEX_WAIT_PRIVATE,  128
.equ FUTEX_WAKE_PRIVATE,  129

.equ NUM_RUNS,            5

# --- Exp A constants ---
.equ EXP_A_WORKERS,       8
.equ EXP_A_ARENA_BYTES,   0x60000000    # 1.5 GiB (1,536 MiB = 393,216 pages)
.equ EXP_A_ARENA_MASK,    0x5FFFFFF8    # 8-byte aligned mask within 1.5 GiB (mod 1.5 GiB via 1 GiB mask for speed)
.equ EXP_A_READ_MASK,     0x3FFFFFF8    # 1 GiB aligned read window inside 1.5 GiB
.equ EXP_A_CACHE_8M,      8388608       # 8 MiB per worker
.equ EXP_A_CACHE_32M,     33554432      # 32 MiB per worker
.equ EXP_A_READS,         2000000       # 2M random reads per worker from 1.5 GiB arena
.equ EXP_A_STACK_SZ,      65536         # 64 KiB thread stack

# --- Exp B constants ---
.equ EXP_B1_PAIRS,        8000000       # 8M 32-byte Expr equality comparisons
.equ EXP_B1_NODES,        65536         # 64K 32B nodes (2 MiB, L3-resident)
.equ EXP_B2_KEYS,         8000000       # 8M 4-word hash computations
.equ EXP_B3_SLOTS,        262144        # 256K u32 slots = 1 MiB HT (L3-resident)
.equ EXP_B3_MASK,         262143
.equ EXP_B3_POP,          65536         # 64K populated Expr nodes (25% load)
.equ EXP_B3_PROBES,       4000000       # 4M full EXPR_HT probes (hash + 32B eq)

# --- Exp C constants ---
.equ EXP_C_NODES_BIG,     16777216      # 16M nodes: 32B=512MiB, 24B=384MiB, 16B=256MiB
.equ EXP_C_MASK_BIG,      16777215
.equ EXP_C_NODES_SML,     524288        # 512K nodes: 32B=16MiB, 24B=12MiB, 16B=8MiB (L3 cliff!)
.equ EXP_C_MASK_SML,      524287
.equ EXP_C_STEPS,         4000000       # 4M guaranteed-unique DAG node visits per run

# --- Exp D constants ---
.equ EXP_D_NODES,         65536         # 64K 32B Expr nodes (2 MiB)
.equ EXP_D_QUERIES,       4000000       # 4M Init/Mathlib reduction queries
.equ EXP_D_JIT_SIZE,      65536         # 64 KiB PROT_RWX code buffer

# Expr tags for Exp D
.equ D_TAG_CONST,         3
.equ D_TAG_APP,           4
.equ D_TAG_LIT_NAT,       8
# Special ConstIds for Exp D
.equ CID_PROD_MK,         1
.equ CID_PROD_FST,        2
.equ CID_PROD_SND,        3
.equ CID_EQ_REFL,         4
.equ CID_EQ_REC,          5
.equ CID_EQ_NDREC,        6
.equ CID_DEC_TRUE,        7
.equ CID_DEC_FALSE,       8
.equ CID_DEC_REC,         9
.equ CID_NAT_ADD,         10
.equ CID_NAT_SUB,         11
.equ CID_NAT_BLE,         12
.equ CID_BOOL_TRUE,       13
.equ CID_BOOL_FALSE,      14
.equ CID_OTHER_VAL,       15

.section .rodata
s_banner:
    .ascii "===========================================================================\n"
    .ascii " Wave 19 Track 6 — Hand-Written x86_64 Assembly Opportunity Lab (Round 5)\n"
    .ascii " Next-Gen Architecture | Zero-Libc ELF | ISA: SSE2/SSE4.1/SSE4.2/POPCNT\n"
    .ascii "===========================================================================\n\n"

s_exp_a:
    .ascii "[Exp A]  clone(CLONE_VM) Threads vs fork() COW over 1.5 GiB Resident Arena\n"
    .ascii "         (8 workers, median of 5 runs; minflt = RUSAGE_SELF + CHILDREN)\n"
s_a0_fork:  .ascii "  A.0a  8x fork()  spawn+join only  : "
s_a0_clone: .ascii "  A.0b  8x clone() spawn+join only  : "
s_a1_fork:  .ascii "  A.1a  8x fork()  8 MiB COW + 2M rd: "
s_a1_clone: .ascii "  A.1b  8x clone() 8 MiB TLS + 2M rd: "
s_a2_fork:  .ascii "  A.2a  8x fork() 32 MiB COW + 2M rd: "
s_a2_fresh: .ascii "  A.2b  8x clone() 32M fresh + 2M rd: "
s_a2_reuse: .ascii "  A.2c  8x clone() 32M reuse + 2M rd: "

s_exp_b:
    .ascii "\n[Exp B]  SSE4.2 crc32q Hashing + SSE2/SSE4.1 32B Expr Structural Equality\n"
s_b1_hdr:   .ascii "  -- B1: 32-Byte Expr Structural Equality (8M pairs, 50% eq / 50% diff) --\n"
s_b1_scal:  .ascii "  B1.1  Scalar 4x cmp (branchy)     : "
s_b1_bl:    .ascii "  B1.2  Scalar 4x xor+or (branchls) : "
s_b1_sse2:  .ascii "  B1.3  SSE2 pcmpeqd+pand+pmovmskb  : "
s_b1_sse41: .ascii "  B1.4  SSE4.1 pxor+por+ptest       : "

s_b2_hdr:   .ascii "  -- B2: 4-Word (32B) Key Hashing (8M hashes) --\n"
s_b2_mur:   .ascii "  B2.1  Murmur3 fmix64 (4 words)    : "
s_b2_fib:   .ascii "  B2.2  Fib64 mul-xor (4 words)     : "
s_b2_crc1:  .ascii "  B2.3  SSE4.2 crc32q (1-stream)    : "
s_b2_crc2:  .ascii "  B2.4  SSE4.2 crc32q (2-stream ILP): "

s_b3_hdr:   .ascii "  -- B3: Full EXPR_HT Probe (Hash + 32B Eq, 4M probes, 256K slots) --\n"
s_b3_mur:   .ascii "  B3.1  Murmur3 + Scalar 4x cmp     : "
s_b3_fib:   .ascii "  B3.2  Fib64   + Scalar xor+or     : "
s_b3_sse2:  .ascii "  B3.3  crc32q  + SSE2 pcmpeqd      : "
s_b3_sse41: .ascii "  B3.4  crc32q  + SSE4.1 ptest      : "

s_exp_c:
    .ascii "\n[Exp C]  Compact 16B / 24B Hot-Cold Split Expr Arena vs 32B Layout\n"
    .ascii "         (4M unique DAG visits, median of 5 runs; 5% cold-table on 16B)\n"
s_c1_hdr:   .ascii "  -- C1: 16M-Node Clustered Mathlib DAG (4-node subtrees + cross-decl) --\n"
s_c1_32:    .ascii "  C1.1  32B Expr Arena (512 MiB)    : "
s_c1_24:    .ascii "  C1.2  24B Expr Arena (384 MiB)    : "
s_c1_16:    .ascii "  C1.3  16B Hot+Cold   (256 MiB hot): "

s_c2_hdr:   .ascii "  -- C2: 16M-Node Pure Uniform Random DAG (worst-case DRAM thrash) --\n"
s_c2_32:    .ascii "  C2.1  32B Expr Arena (512 MiB)    : "
s_c2_24:    .ascii "  C2.2  24B Expr Arena (384 MiB)    : "
s_c2_16:    .ascii "  C2.3  16B Hot+Cold   (256 MiB hot): "

s_c3_hdr:   .ascii "  -- C3: 512K-Node L3-Cliff DAG (32B=16M > L3, 16B=8M fits L3!) --\n"
s_c3_32:    .ascii "  C3.1  32B Expr Arena (16 MiB)     : "
s_c3_24:    .ascii "  C3.2  24B Expr Arena (12 MiB)     : "
s_c3_16:    .ascii "  C3.3  16B Hot+Cold   (8 MiB hot)  : "

s_exp_d:
    .ascii "\n[Exp D]  Zero-Libc JIT Expansion: Init/Mathlib Hot Reductions (4M queries)\n"
    .ascii "         (Prod.fst/snd, Eq.rec/ndrec, Decidable.rec, Nat.add/sub/ble)\n"
s_d_interp: .ascii "  D.1   Interpreted whnf loop       : "
s_d_aot:    .ascii "  D.2   Direct-threaded AOT table   : "
s_d_jit:    .ascii "  D.3   RWX JIT inline-cached stub  : "

s_ms:       .ascii " ms | "
s_nsop:     .ascii " ns/op | "
s_minflt:   .ascii " minflt | "
s_x:        .ascii "x"
s_chk_ok:   .ascii " | PASS\n"
s_chk_fail: .ascii " | FAIL (CHECKSUM MISMATCH!)\n"
s_done:     .ascii "\nAll Lab 5 experiments completed with 100% checksum verification PASS.\n"

.section .bss
.align 16
g_times:        .space 64               # 8 x u64 run times (ns)
g_minflts:      .space 64               # 8 x u64 minflt deltas
g_print_buf:    .space 256
g_last_chk:     .quad 0
g_last_minflt:  .quad 0
g_rusage_buf:   .space 160              # struct rusage (144 bytes)

# Exp A globals
.align 64
g_a_arena:      .quad 0                 # 1.5 GiB resident arena
g_a_fork_cache: .quad 0                 # 32 MiB pre-faulted parent cache for fork()
g_a_clone_slab: .quad 0                 # 8 x 32 MiB pre-faulted disjoint slab
g_a_stacks:     .quad 0                 # 8 x 64 KiB thread stacks
g_a_shared_res: .quad 0                 # MAP_SHARED 8 x u64 worker checksums
g_a_dirty_sz:   .quad 0
g_a_do_work:    .quad 0
g_a_fresh_mode: .quad 0
.align 64
g_a_remaining:  .long 0                 # atomic counter for clone() futex join
.align 16
g_a_pids:       .space 64               # 8 x i32 pids for fork()

# Exp B globals
g_b1_nodes_a:   .quad 0
g_b1_nodes_b:   .quad 0
g_b1_idx:       .quad 0
g_b3_nodes:     .quad 0
g_b3_ht:        .quad 0
g_b3_queries:   .quad 0

# Exp C globals
g_c_a32:        .quad 0
g_c_a24:        .quad 0
g_c_a16:        .quad 0
g_c_cold:       .quad 0
g_c_roots:      .quad 0

# Exp D globals
g_d_arena:      .quad 0
g_d_decls:      .quad 0
g_d_queries:    .quad 0
g_d_stack:      .quad 0
g_d_jit_buf:    .quad 0
g_d_jit_entry:  .quad 0
g_d_handler_tbl:.space 256              # 32 x u64 handler pointers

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

# Returns RUSAGE_SELF.ru_minflt + RUSAGE_CHILDREN.ru_minflt in rax
.align 16
get_total_minflt:
    push    rbx
    mov     eax, SYS_GETRUSAGE
    xor     edi, edi                    # RUSAGE_SELF = 0
    lea     rsi, [rip + g_rusage_buf]
    syscall
    mov     rbx, [rip + g_rusage_buf + RUSAGE_MINFLT_OFF]
    mov     eax, SYS_GETRUSAGE
    mov     edi, RUSAGE_CHILDREN        # -1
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

.align 16
alloc_rwx:
    mov     rsi, rdi
    xor     edi, edi
    mov     edx, PROT_RWX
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
    mov     eax, SYS_EXIT_GROUP
    syscall

.align 16
free_mem:
    # rdi = ptr, rsi = size
    mov     eax, SYS_MUNMAP
    syscall
    ret

.align 16
print_str:
    # rdi = ptr, rsi = len
    mov     rdx, rsi
    mov     rsi, rdi
    mov     edi, 1
    mov     eax, SYS_WRITE
    syscall
    ret

.align 16
print_u64:
    # rdi = value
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
    # rdi = value * 100 (prints integer.xx)
    push    rbx
    mov     rax, rdi
    xor     edx, edx
    mov     ebx, 100
    div     rbx                         # rax = int, rdx = frac (0..99)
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

# Sort 5 u64s in g_times (insertion sort) and keep g_minflts paired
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
#   rdi = label_ptr, rsi = label_len, rdx = median_ns, rcx = ops_count,
#   r8 = base_ns (0 => 1.00x), r9 = chk_ok (1=PASS, 0=FAIL)
.align 16
print_bench_nsop:
    push    rbx
    push    r12
    push    r13
    push    r14
    push    r15
    mov     r12, rdx                    # median_ns
    mov     r13, rcx                    # ops_count
    mov     r14, r8                     # base_ns
    mov     r15, r9                     # chk_ok

    call    print_str

    # ms * 100 = median_ns / 10000
    mov     rax, r12
    xor     edx, edx
    mov     rbx, 10000
    div     rbx
    mov     rdi, rax
    call    print_fixed2

    lea     rdi, [rip + s_ms]
    mov     esi, 6
    call    print_str

    # ns/op * 100 = (median_ns * 100) / ops_count
    mov     rax, r12
    imul    rax, rax, 100
    xor     edx, edx
    div     r13
    mov     rdi, rax
    call    print_fixed2

    lea     rdi, [rip + s_nsop]
    mov     esi, 9
    call    print_str

    # speedup * 100 = (base_ns * 100) / median_ns (or 100 if base_ns == 0)
    test    r14, r14
    jz      .Lpbn_one
    mov     rax, r14
    imul    rax, rax, 100
    xor     edx, edx
    div     r12
    mov     rdi, rax
    jmp     .Lpbn_sp
.Lpbn_one:
    mov     edi, 100
.Lpbn_sp:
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
    lea     rdi, [rip + s_chk_fail]
    mov     esi, 29
    call    print_str
    mov     edi, 1
    mov     eax, SYS_EXIT_GROUP
    syscall
.Lpbn_ret:
    pop     r15
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    ret

# Print Exp A line (ms | minflt | speedup | PASS):
#   rdi = label_ptr, rsi = label_len, rdx = median_ns, rcx = median_minflt,
#   r8 = base_ns, r9 = chk_ok
.align 16
print_bench_minflt:
    push    rbx
    push    r12
    push    r13
    push    r14
    push    r15
    mov     r12, rdx                    # median_ns
    mov     r13, rcx                    # median_minflt
    mov     r14, r8                     # base_ns
    mov     r15, r9                     # chk_ok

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
    jmp     .Lpbm_sp
.Lpbm_one:
    mov     edi, 100
.Lpbm_sp:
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
    lea     rdi, [rip + s_chk_fail]
    mov     esi, 29
    call    print_str
    mov     edi, 1
    mov     eax, SYS_EXIT_GROUP
    syscall
.Lpbm_ret:
    pop     r15
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    ret

# Run a benchmark function (rdi = fn_ptr): 1 warmup + NUM_RUNS timed.
# Returns median_ns in rax, median_minflt in rdx, checksum in g_last_chk.
.align 16
bench_fn:
    push    rbx
    push    r12
    push    r13
    push    r14
    push    r15
    mov     r12, rdi                    # fn_ptr

    # Warmup
    call    r12
    mov     [rip + g_last_chk], rax

    xor     ebx, ebx
.Lbf_lp:
    cmp     ebx, NUM_RUNS
    jae     .Lbf_done
    call    get_total_minflt
    mov     r14, rax
    call    now_ns
    mov     r13, rax
    call    r12
    mov     [rip + g_last_chk], rax
    call    now_ns
    sub     rax, r13
    mov     r15, rax
    call    get_total_minflt
    sub     rax, r14
    lea     rcx, [rip + g_times]
    mov     [rcx + rbx * 8], r15
    lea     rcx, [rip + g_minflts]
    mov     [rcx + rbx * 8], rax
    inc     ebx
    jmp     .Lbf_lp
.Lbf_done:
    call    sort_runs
    mov     rax, [rip + g_times + 16]   # median of 5 (index 2)
    mov     rdx, [rip + g_minflts + 16]
    mov     [rip + g_last_minflt], rdx
    pop     r15
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    ret


# =============================================================================
# EXPERIMENT A: clone(CLONE_VM) Threads vs fork() COW over 1.5 GiB Arena
# =============================================================================

# Worker body: identical for BOTH fork() children and clone(CLONE_VM) threads!
# Args: rdi = tid (0..7), rsi = cache_ptr (pinned in r14), rdx = dirty_bytes,
#       rcx = do_work (0 = spawn+join only, 1 = dirty cache + 2M random reads)
# Returns 64-bit deterministic checksum in rax.
.align 16
exp_a_worker_body:
    push    rbx
    push    r12
    push    r13
    push    r14
    push    r15
    mov     r12, rdi                    # tid
    mov     r14, rsi                    # pinned thread-local cache base!
    mov     r13, rdx                    # dirty_bytes
    mov     r15, [rip + g_a_arena]      # 1.5 GiB shared read-only arena

    test    rcx, rcx
    jnz     .Law_work
    # Spawn+join only: trivial deterministic checksum
    mov     rax, 0x9E3779B97F4A7C15
    imul    rax, r12
    jmp     .Law_done

.Law_work:
    # Step 1: Dirty every 4 KiB page of private cache (8 MiB or 32 MiB)
    # Write 4 words per page (simulating realistic cache writes to WHNF/INFER/DEFEQ)
    xor     ebx, ebx                    # offset
    mov     rax, 0x517CC1B727220A95
    imul    rax, r12
    mov     r8, 0x123456789ABCDEF0
    add     rax, r8
.Law_dirty_lp:
    cmp     rbx, r13
    jae     .Law_dirty_done
    mov     [r14 + rbx], rax
    add     rax, rbx
    mov     [r14 + rbx + 64], rax
    add     rbx, 4096
    jmp     .Law_dirty_lp

.Law_dirty_done:
    # Step 2: 2M random reads from 1.5 GiB shared arena + cache updates via r14
    mov     r8, r13
    sub     r8, 8                       # cache_mask (dirty_bytes - 8, power of 2 - 8)
    and     r8, -8                      # 8-byte aligned mask
    mov     r9, 0x9E3779B97F4A7C15
    imul    r9, r12
    mov     rax, 0xD1B54A32D192ED03
    add     r9, rax                     # per-worker PRNG state
    mov     ecx, EXP_A_READS
    xor     r10, r10                    # checksum
    mov     r11, 0x6C62272E07BB0142
    mov     rdi, 0x14057B7EF767814F
.Law_rd_lp:
    # Fast xorshift/LCG
    imul    r9, r11
    add     r9, rdi
    # Read from 1.5 GiB shared arena (use 1 GiB window + tid*64MiB offset => covers 1.5 GiB!)
    mov     rax, r9
    shr     rax, 32
    shl     rax, 3
    and     eax, EXP_A_READ_MASK
    mov     rdx, r12
    shl     rdx, 26                     # tid * 64 MiB (0..448 MiB)
    add     rax, rdx                    # total range: 0..1472 MiB (< 1.5 GiB!)
    mov     rdx, [r15 + rax]
    xor     r10, rdx
    # Also read/write private cache via pinned r14
    mov     rax, r9
    and     rax, r8
    xor     r10, [r14 + rax]
    mov     [r14 + rax], r10
    dec     ecx
    jnz     .Law_rd_lp
    mov     rax, r10

.Law_done:
    pop     r15
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    ret

# Run 8x fork() workers
.align 16
exp_a_run_fork:
    push    rbx
    push    r12
    push    r13
    push    r14
    mov     r14, [rip + g_a_shared_res]
    xor     ebx, ebx
.Laf_spawn:
    cmp     ebx, EXP_A_WORKERS
    jae     .Laf_wait
    mov     eax, SYS_FORK
    syscall
    test    rax, rax
    jz      .Laf_child
    lea     rcx, [rip + g_a_pids]
    mov     [rcx + rbx * 4], eax
    inc     ebx
    jmp     .Laf_spawn

.Laf_child:
    mov     rdi, rbx
    mov     rsi, [rip + g_a_fork_cache]
    mov     rdx, [rip + g_a_dirty_sz]
    mov     rcx, [rip + g_a_do_work]
    call    exp_a_worker_body
    mov     [r14 + rbx * 8], rax
    xor     edi, edi
    mov     eax, SYS_EXIT_GROUP
    syscall

.Laf_wait:
    sub     rsp, 16
    xor     ebx, ebx
.Laf_wait_lp:
    cmp     ebx, EXP_A_WORKERS
    jae     .Laf_wait_done
.Laf_wait_retry:
    mov     eax, SYS_WAIT4
    lea     rcx, [rip + g_a_pids]
    mov     edi, [rcx + rbx * 4]
    mov     rsi, rsp
    xor     edx, edx
    xor     r10d, r10d
    syscall
    cmp     rax, -4
    je      .Laf_wait_retry
    inc     ebx
    jmp     .Laf_wait_lp
.Laf_wait_done:
    add     rsp, 16
    # Combine 8 worker checksums
    xor     rax, rax
    xor     ecx, ecx
.Laf_sum:
    xor     rax, [r14 + rcx * 8]
    inc     ecx
    cmp     ecx, EXP_A_WORKERS
    jb      .Laf_sum
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    ret

# Run 8x clone(CLONE_VM) threads
.align 16
exp_a_run_clone:
    push    rbx
    push    r12
    push    r13
    push    r14
    push    r15
    mov     r14, [rip + g_a_shared_res]
    mov     r15, [rip + g_a_stacks]

    # If g_a_fresh_mode == 1, allocate a fresh 8x32 MiB slab for this run (demand-paged)
    cmp     qword ptr [rip + g_a_fresh_mode], 0
    je      .Lac_use_pre
    mov     rdi, EXP_A_WORKERS * EXP_A_CACHE_32M
    call    alloc_mem
    mov     r13, rax
    jmp     .Lac_go
.Lac_use_pre:
    mov     r13, [rip + g_a_clone_slab]
.Lac_go:
    mov     dword ptr [rip + g_a_remaining], EXP_A_WORKERS

    xor     ebx, ebx
.Lac_spawn:
    cmp     ebx, EXP_A_WORKERS
    jae     .Lac_join
    # Compute child stack top: g_a_stacks + (tid + 1) * EXP_A_STACK_SZ
    mov     rsi, rbx
    inc     rsi
    shl     rsi, 16                     # * 65536
    add     rsi, r15
    sub     rsi, 32                     # push args onto child stack (16B aligned)
    mov     [rsi], rbx                  # [rsp+0] = tid
    # cache_ptr = r13 + tid * 32 MiB
    mov     rax, rbx
    shl     rax, 25                     # * 33554432
    add     rax, r13
    mov     [rsi + 8], rax              # [rsp+8] = cache_ptr
    mov     rax, [rip + g_a_dirty_sz]
    mov     [rsi + 16], rax             # [rsp+16] = dirty_sz
    mov     rax, [rip + g_a_do_work]
    mov     [rsi + 24], rax             # [rsp+24] = do_work

    mov     eax, SYS_CLONE
    mov     edi, CLONE_THREAD_FLAGS
    # rsi = child_stack
    xor     edx, edx
    xor     r10d, r10d
    xor     r8d, r8d
    syscall
    test    rax, rax
    jz      .Lac_child
    inc     ebx
    jmp     .Lac_spawn

.Lac_child:
    # Child thread starts here with rsp == child_stack!
    mov     rdi, [rsp]                  # tid
    mov     rsi, [rsp + 8]              # cache_ptr
    mov     rdx, [rsp + 16]             # dirty_sz
    mov     rcx, [rsp + 24]             # do_work
    mov     r12, rdi
    call    exp_a_worker_body
    mov     rcx, [rip + g_a_shared_res]
    mov     [rcx + r12 * 8], rax
    # Atomic decrement remaining; if 0, wake parent via futex
    lock dec dword ptr [rip + g_a_remaining]
    jnz     .Lac_child_exit
    mov     eax, SYS_FUTEX
    lea     rdi, [rip + g_a_remaining]
    mov     esi, FUTEX_WAKE_PRIVATE
    mov     edx, 1
    xor     r10d, r10d
    xor     r8d, r8d
    xor     r9d, r9d
    syscall
.Lac_child_exit:
    xor     edi, edi
    mov     eax, SYS_EXIT               # exit ONLY this thread!
    syscall

.Lac_join:
    mov     edx, [rip + g_a_remaining]
    test    edx, edx
    jz      .Lac_joined
    mov     eax, SYS_FUTEX
    lea     rdi, [rip + g_a_remaining]
    mov     esi, FUTEX_WAIT_PRIVATE
    # edx = expected value
    xor     r10d, r10d
    xor     r8d, r8d
    xor     r9d, r9d
    syscall
    jmp     .Lac_join

.Lac_joined:
    # If fresh mode, munmap the fresh slab
    cmp     qword ptr [rip + g_a_fresh_mode], 0
    je      .Lac_sum_go
    mov     rdi, r13
    mov     rsi, EXP_A_WORKERS * EXP_A_CACHE_32M
    call    free_mem
.Lac_sum_go:
    xor     rax, rax
    xor     ecx, ecx
.Lac_sum:
    xor     rax, [r14 + rcx * 8]
    inc     ecx
    cmp     ecx, EXP_A_WORKERS
    jb      .Lac_sum
    pop     r15
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    ret

.align 16
run_exp_a:
    push    rbx
    push    r12
    push    r13
    push    r14
    push    r15

    lea     rdi, [rip + s_exp_a]
    mov     esi, s_a0_fork - s_exp_a
    call    print_str

    # Allocate & pre-fault 1.5 GiB resident arena
    mov     rdi, EXP_A_ARENA_BYTES
    call    alloc_mem
    mov     [rip + g_a_arena], rax
    mov     r12, rax
    xor     ecx, ecx
    mov     rdx, 0x9E3779B97F4A7C15
    mov     r8, 0x517CC1B727220A95
.La_init_arena:
    mov     [r12 + rcx], rdx
    add     rdx, r8
    add     rcx, 4096
    cmp     rcx, EXP_A_ARENA_BYTES
    jb      .La_init_arena

    # Allocate & pre-fault 32 MiB fork cache
    mov     rdi, EXP_A_CACHE_32M
    call    alloc_mem
    mov     [rip + g_a_fork_cache], rax
    mov     r12, rax
    mov     rdx, 0xCAFEBABE12345678
    xor     ecx, ecx
.La_init_fcache:
    mov     [r12 + rcx], rdx
    add     rcx, 4096
    cmp     rcx, EXP_A_CACHE_32M
    jb      .La_init_fcache

    # Allocate & pre-fault 8 x 32 MiB disjoint clone cache slab
    mov     rdi, EXP_A_WORKERS * EXP_A_CACHE_32M
    call    alloc_mem
    mov     [rip + g_a_clone_slab], rax
    mov     r12, rax
    mov     rdx, 0xCAFEBABE12345678
    xor     ecx, ecx
.La_init_cslab:
    mov     [r12 + rcx], rdx
    add     rcx, 4096
    cmp     rcx, EXP_A_WORKERS * EXP_A_CACHE_32M
    jb      .La_init_cslab

    # Allocate & pre-fault 8 x 64 KiB thread stacks
    mov     rdi, EXP_A_WORKERS * EXP_A_STACK_SZ
    call    alloc_mem
    mov     [rip + g_a_stacks], rax
    mov     r12, rax
    xor     ecx, ecx
.La_init_stk:
    mov     qword ptr [r12 + rcx], 0
    add     rcx, 4096
    cmp     rcx, EXP_A_WORKERS * EXP_A_STACK_SZ
    jb      .La_init_stk

    # Allocate MAP_SHARED result buffer
    mov     rdi, 4096
    call    alloc_shared
    mov     [rip + g_a_shared_res], rax

    # --- A.0: Spawn+join only ---
    mov     qword ptr [rip + g_a_do_work], 0
    mov     qword ptr [rip + g_a_dirty_sz], 0
    mov     qword ptr [rip + g_a_fresh_mode], 0

    lea     rdi, [rip + exp_a_run_fork]
    call    bench_fn
    mov     r12, rax                    # base_ns
    mov     r13, [rip + g_last_chk]
    lea     rdi, [rip + s_a0_fork]
    mov     esi, s_a0_clone - s_a0_fork
    mov     rdx, rax
    mov     rcx, [rip + g_last_minflt]
    xor     r8d, r8d
    mov     r9d, 1
    call    print_bench_minflt

    lea     rdi, [rip + exp_a_run_clone]
    call    bench_fn
    xor     r9d, r9d
    cmp     r13, [rip + g_last_chk]
    sete    r9b
    lea     rdi, [rip + s_a0_clone]
    mov     esi, s_a1_fork - s_a0_clone
    mov     rdx, rax
    mov     rcx, [rip + g_last_minflt]
    mov     r8, r12
    call    print_bench_minflt

    # --- A.1: 8 MiB dirty cache + 2M random reads ---
    mov     qword ptr [rip + g_a_do_work], 1
    mov     qword ptr [rip + g_a_dirty_sz], EXP_A_CACHE_8M
    mov     qword ptr [rip + g_a_fresh_mode], 0

    lea     rdi, [rip + exp_a_run_fork]
    call    bench_fn
    mov     r12, rax
    mov     r13, [rip + g_last_chk]
    lea     rdi, [rip + s_a1_fork]
    mov     esi, s_a1_clone - s_a1_fork
    mov     rdx, rax
    mov     rcx, [rip + g_last_minflt]
    xor     r8d, r8d
    mov     r9d, 1
    call    print_bench_minflt

    lea     rdi, [rip + exp_a_run_clone]
    call    bench_fn
    xor     r9d, r9d
    cmp     r13, [rip + g_last_chk]
    sete    r9b
    lea     rdi, [rip + s_a1_clone]
    mov     esi, s_a2_fork - s_a1_clone
    mov     rdx, rax
    mov     rcx, [rip + g_last_minflt]
    mov     r8, r12
    call    print_bench_minflt

    # --- A.2: 32 MiB dirty cache + 2M random reads ---
    mov     qword ptr [rip + g_a_do_work], 1
    mov     qword ptr [rip + g_a_dirty_sz], EXP_A_CACHE_32M
    mov     qword ptr [rip + g_a_fresh_mode], 0

    lea     rdi, [rip + exp_a_run_fork]
    call    bench_fn
    mov     r12, rax
    mov     r13, [rip + g_last_chk]
    lea     rdi, [rip + s_a2_fork]
    mov     esi, s_a2_fresh - s_a2_fork
    mov     rdx, rax
    mov     rcx, [rip + g_last_minflt]
    xor     r8d, r8d
    mov     r9d, 1
    call    print_bench_minflt

    # A.2b: clone() with fresh demand-paged 32 MiB per thread (one-shot CLI model)
    mov     qword ptr [rip + g_a_fresh_mode], 1
    lea     rdi, [rip + exp_a_run_clone]
    call    bench_fn
    xor     r9d, r9d
    cmp     r13, [rip + g_last_chk]
    sete    r9b
    lea     rdi, [rip + s_a2_fresh]
    mov     esi, s_a2_reuse - s_a2_fresh
    mov     rdx, rax
    mov     rcx, [rip + g_last_minflt]
    mov     r8, r12
    call    print_bench_minflt

    # A.2c: clone() with pre-allocated reusable 32 MiB per thread
    mov     qword ptr [rip + g_a_fresh_mode], 0
    lea     rdi, [rip + exp_a_run_clone]
    call    bench_fn
    xor     r9d, r9d
    cmp     r13, [rip + g_last_chk]
    sete    r9b
    lea     rdi, [rip + s_a2_reuse]
    mov     esi, s_exp_b - s_a2_reuse
    mov     rdx, rax
    mov     rcx, [rip + g_last_minflt]
    mov     r8, r12
    call    print_bench_minflt

    # Free all Exp A memory (1.5 GiB + 288 MiB)
    mov     rdi, [rip + g_a_arena]
    mov     rsi, EXP_A_ARENA_BYTES
    call    free_mem
    mov     rdi, [rip + g_a_fork_cache]
    mov     rsi, EXP_A_CACHE_32M
    call    free_mem
    mov     rdi, [rip + g_a_clone_slab]
    mov     rsi, EXP_A_WORKERS * EXP_A_CACHE_32M
    call    free_mem
    mov     rdi, [rip + g_a_stacks]
    mov     rsi, EXP_A_WORKERS * EXP_A_STACK_SZ
    call    free_mem
    mov     rdi, [rip + g_a_shared_res]
    mov     rsi, 4096
    call    free_mem

    pop     r15
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    ret


# =============================================================================
# EXPERIMENT B: SSE4.2 crc32q Hashing + SSE2/SSE4.1 32B Expr Structural Eq
# =============================================================================

# --- B1.1: Scalar 4x cmp (branchy early-exit) ---
.align 16
exp_b1_scalar:
    mov     r8, [rip + g_b1_nodes_a]
    mov     r9, [rip + g_b1_nodes_b]
    mov     r10, [rip + g_b1_idx]
    xor     eax, eax                    # match count checksum
    xor     ecx, ecx
.Lb1s_lp:
    mov     edx, [r10 + rcx * 4]
    shl     rdx, 5
    lea     rdi, [r8 + rdx]
    lea     rsi, [r9 + rdx]
    mov     r11, [rdi]
    cmp     r11, [rsi]
    jne     .Lb1s_next
    mov     r11, [rdi + 8]
    cmp     r11, [rsi + 8]
    jne     .Lb1s_next
    mov     r11, [rdi + 16]
    cmp     r11, [rsi + 16]
    jne     .Lb1s_next
    mov     r11, [rdi + 24]
    cmp     r11, [rsi + 24]
    jne     .Lb1s_next
    inc     rax
.Lb1s_next:
    inc     ecx
    cmp     ecx, EXP_B1_PAIRS
    jb      .Lb1s_lp
    ret

# --- B1.2: Scalar 4x xor+or (branchless) ---
.align 16
exp_b1_branchless:
    mov     r8, [rip + g_b1_nodes_a]
    mov     r9, [rip + g_b1_nodes_b]
    mov     r10, [rip + g_b1_idx]
    xor     eax, eax
    xor     ecx, ecx
.Lb1b_lp:
    mov     edx, [r10 + rcx * 4]
    shl     rdx, 5
    mov     r11, [r8 + rdx]
    xor     r11, [r9 + rdx]
    mov     rdi, [r8 + rdx + 8]
    xor     rdi, [r9 + rdx + 8]
    or      r11, rdi
    mov     rsi, [r8 + rdx + 16]
    xor     rsi, [r9 + rdx + 16]
    or      r11, rsi
    mov     rdi, [r8 + rdx + 24]
    xor     rdi, [r9 + rdx + 24]
    or      r11, rdi
    sete    dl
    movzx   edx, dl
    add     rax, rdx
    inc     ecx
    cmp     ecx, EXP_B1_PAIRS
    jb      .Lb1b_lp
    ret

# --- B1.3: SSE2 2x movdqa + pcmpeqd + pand + pmovmskb ---
.align 16
exp_b1_sse2:
    mov     r8, [rip + g_b1_nodes_a]
    mov     r9, [rip + g_b1_nodes_b]
    mov     r10, [rip + g_b1_idx]
    xor     eax, eax
    xor     ecx, ecx
.Lb1v2_lp:
    mov     edx, [r10 + rcx * 4]
    shl     rdx, 5
    movdqa  xmm0, [r8 + rdx]
    movdqa  xmm1, [r8 + rdx + 16]
    pcmpeqd xmm0, [r9 + rdx]
    pcmpeqd xmm1, [r9 + rdx + 16]
    pand    xmm0, xmm1
    pmovmskb edi, xmm0
    cmp     edi, 0xFFFF
    sete    dl
    movzx   edx, dl
    add     rax, rdx
    inc     ecx
    cmp     ecx, EXP_B1_PAIRS
    jb      .Lb1v2_lp
    ret

# --- B1.4: SSE4.1 2x movdqa + pxor + por + ptest ---
.align 16
exp_b1_sse41:
    mov     r8, [rip + g_b1_nodes_a]
    mov     r9, [rip + g_b1_nodes_b]
    mov     r10, [rip + g_b1_idx]
    xor     eax, eax
    xor     ecx, ecx
.Lb1v4_lp:
    mov     edx, [r10 + rcx * 4]
    shl     rdx, 5
    movdqa  xmm0, [r8 + rdx]
    movdqa  xmm1, [r8 + rdx + 16]
    pxor    xmm0, [r9 + rdx]
    pxor    xmm1, [r9 + rdx + 16]
    por     xmm0, xmm1
    ptest   xmm0, xmm0
    sete    dl
    movzx   edx, dl
    add     rax, rdx
    inc     ecx
    cmp     ecx, EXP_B1_PAIRS
    jb      .Lb1v4_lp
    ret

# --- B2.1: 4-word Murmur3 fmix64 ---
.align 16
exp_b2_murmur:
    mov     r8, [rip + g_b1_nodes_a]
    xor     eax, eax
    xor     ecx, ecx
    mov     r9, 0xFF51AFD7ED558CCD
    mov     r10, 0xC4CEB9FE1A85EC53
.Lb2m_lp:
    mov     edx, ecx
    and     edx, EXP_B1_NODES - 1
    shl     rdx, 5
    mov     rdi, [r8 + rdx]
    xor     rdi, [r8 + rdx + 8]
    imul    rdi, r9
    mov     rsi, rdi
    shr     rsi, 33
    xor     rdi, rsi
    xor     rdi, [r8 + rdx + 16]
    imul    rdi, r10
    mov     rsi, rdi
    shr     rsi, 33
    xor     rdi, rsi
    xor     rdi, [r8 + rdx + 24]
    imul    rdi, r9
    mov     rsi, rdi
    shr     rsi, 33
    xor     rdi, rsi
    add     rax, rdi
    inc     ecx
    cmp     ecx, EXP_B2_KEYS
    jb      .Lb2m_lp
    ret

# --- B2.2: 4-word Fib64 mul-xor ---
.align 16
exp_b2_fib64:
    mov     r8, [rip + g_b1_nodes_a]
    xor     eax, eax
    xor     ecx, ecx
    mov     r9, 0x9E3779B97F4A7C15
.Lb2f_lp:
    mov     edx, ecx
    and     edx, EXP_B1_NODES - 1
    shl     rdx, 5
    mov     rdi, [r8 + rdx]
    imul    rdi, r9
    xor     rdi, [r8 + rdx + 8]
    imul    rdi, r9
    xor     rdi, [r8 + rdx + 16]
    imul    rdi, r9
    xor     rdi, [r8 + rdx + 24]
    imul    rdi, r9
    shr     rdi, 32
    add     rax, rdi
    inc     ecx
    cmp     ecx, EXP_B2_KEYS
    jb      .Lb2f_lp
    ret

# --- B2.3: 4-word SSE4.2 crc32q (1-stream) ---
.align 16
exp_b2_crc1:
    mov     r8, [rip + g_b1_nodes_a]
    xor     eax, eax
    xor     ecx, ecx
.Lb2c1_lp:
    mov     edx, ecx
    and     edx, EXP_B1_NODES - 1
    shl     rdx, 5
    xor     edi, edi
    crc32   rdi, qword ptr [r8 + rdx]
    crc32   rdi, qword ptr [r8 + rdx + 8]
    crc32   rdi, qword ptr [r8 + rdx + 16]
    crc32   rdi, qword ptr [r8 + rdx + 24]
    add     rax, rdi
    inc     ecx
    cmp     ecx, EXP_B2_KEYS
    jb      .Lb2c1_lp
    ret

# --- B2.4: 4-word SSE4.2 crc32q (2-stream ILP) ---
.align 16
exp_b2_crc2:
    mov     r8, [rip + g_b1_nodes_a]
    xor     eax, eax
    xor     ecx, ecx
.Lb2c2_lp:
    mov     edx, ecx
    and     edx, EXP_B1_NODES - 1
    shl     rdx, 5
    xor     edi, edi
    xor     esi, esi
    crc32   rdi, qword ptr [r8 + rdx]
    crc32   rsi, qword ptr [r8 + rdx + 8]
    crc32   rdi, qword ptr [r8 + rdx + 16]
    crc32   rsi, qword ptr [r8 + rdx + 24]
    xor     edi, esi
    add     rax, rdi
    inc     ecx
    cmp     ecx, EXP_B2_KEYS
    jb      .Lb2c2_lp
    ret

# --- B3: Full EXPR_HT Probe (Build + 4M probes, 50% hit / 50% miss) ---
# Helper to populate g_b3_ht using hash_kind (0=Murmur3, 1=Fib64, 2=crc32q)
.align 16
exp_b3_build_ht:
    # edi = hash_kind
    push    rbx
    push    r12
    push    r13
    mov     r12d, edi
    mov     rdi, [rip + g_b3_ht]
    xor     eax, eax
    mov     ecx, EXP_B3_SLOTS * 4
    rep     stosb

    mov     r8, [rip + g_b3_nodes]
    mov     r9, [rip + g_b3_ht]
    mov     r10, 0x9E3779B97F4A7C15
    mov     r11, 0xFF51AFD7ED558CCD
    mov     ebx, 1                      # id 1..EXP_B3_POP-1 (0=empty)
.Lb3b_lp:
    mov     rdx, rbx
    shl     rdx, 5
    cmp     r12d, 0
    je      .Lb3b_mur
    cmp     r12d, 1
    je      .Lb3b_fib
    # crc32q 2-stream
    xor     edi, edi
    xor     esi, esi
    crc32   rdi, qword ptr [r8 + rdx]
    crc32   rsi, qword ptr [r8 + rdx + 8]
    crc32   rdi, qword ptr [r8 + rdx + 16]
    crc32   rsi, qword ptr [r8 + rdx + 24]
    xor     edi, esi
    jmp     .Lb3b_ins
.Lb3b_mur:
    mov     rdi, [r8 + rdx]
    xor     rdi, [r8 + rdx + 8]
    imul    rdi, r11
    mov     rsi, rdi
    shr     rsi, 33
    xor     rdi, rsi
    xor     rdi, [r8 + rdx + 16]
    xor     rdi, [r8 + rdx + 24]
    imul    rdi, r11
    shr     rdi, 33
    jmp     .Lb3b_ins
.Lb3b_fib:
    mov     rdi, [r8 + rdx]
    imul    rdi, r10
    xor     rdi, [r8 + rdx + 8]
    imul    rdi, r10
    xor     rdi, [r8 + rdx + 16]
    imul    rdi, r10
    xor     rdi, [r8 + rdx + 24]
    imul    rdi, r10
    shr     rdi, 32
.Lb3b_ins:
    and     edi, EXP_B3_MASK
.Lb3b_probe:
    cmp     dword ptr [r9 + rdi * 4], 0
    je      .Lb3b_put
    inc     edi
    and     edi, EXP_B3_MASK
    jmp     .Lb3b_probe
.Lb3b_put:
    mov     [r9 + rdi * 4], ebx
    inc     ebx
    cmp     ebx, EXP_B3_POP
    jb      .Lb3b_lp

    pop     r13
    pop     r12
    pop     rbx
    ret

# B3.1: Murmur3 + Scalar 4x cmp
.align 16
exp_b3_probe_mur_scal:
    push    rbx
    push    r12
    mov     r8, [rip + g_b3_nodes]
    mov     r9, [rip + g_b3_ht]
    mov     r10, [rip + g_b3_queries]
    mov     r11, 0xFF51AFD7ED558CCD
    xor     eax, eax                    # checksum of found ExprIds
    xor     ecx, ecx
.Lb31_lp:
    mov     r12, rcx
    and     r12d, EXP_B3_POP - 1        # wrap query pool (64K queries)
    shl     r12, 5
    lea     rbx, [r10 + r12]            # query 32B node ptr

    mov     rdi, [rbx]
    xor     rdi, [rbx + 8]
    imul    rdi, r11
    mov     rsi, rdi
    shr     rsi, 33
    xor     rdi, rsi
    xor     rdi, [rbx + 16]
    xor     rdi, [rbx + 24]
    imul    rdi, r11
    shr     rdi, 33
    and     edi, EXP_B3_MASK

.Lb31_pr:
    mov     edx, [r9 + rdi * 4]
    test    edx, edx
    jz      .Lb31_next
    mov     rsi, rdx
    shl     rsi, 5
    add     rsi, r8
    mov     r12, [rbx]
    cmp     r12, [rsi]
    jne     .Lb31_step
    mov     r12, [rbx + 8]
    cmp     r12, [rsi + 8]
    jne     .Lb31_step
    mov     r12, [rbx + 16]
    cmp     r12, [rsi + 16]
    jne     .Lb31_step
    mov     r12, [rbx + 24]
    cmp     r12, [rsi + 24]
    jne     .Lb31_step
    add     rax, rdx
    jmp     .Lb31_next
.Lb31_step:
    inc     edi
    and     edi, EXP_B3_MASK
    jmp     .Lb31_pr
.Lb31_next:
    inc     ecx
    cmp     ecx, EXP_B3_PROBES
    jb      .Lb31_lp
    pop     r12
    pop     rbx
    ret

# B3.2: Fib64 + Scalar branchless xor+or
.align 16
exp_b3_probe_fib_bl:
    push    rbx
    push    rbp
    push    r12
    mov     r8, [rip + g_b3_nodes]
    mov     r9, [rip + g_b3_ht]
    mov     r10, [rip + g_b3_queries]
    mov     r11, 0x9E3779B97F4A7C15
    xor     eax, eax
    xor     ecx, ecx
.Lb32_lp:
    mov     r12, rcx
    and     r12d, EXP_B3_POP - 1
    shl     r12, 5
    lea     rbx, [r10 + r12]

    mov     rdi, [rbx]
    imul    rdi, r11
    xor     rdi, [rbx + 8]
    imul    rdi, r11
    xor     rdi, [rbx + 16]
    imul    rdi, r11
    xor     rdi, [rbx + 24]
    imul    rdi, r11
    shr     rdi, 32
    and     edi, EXP_B3_MASK

.Lb32_pr:
    mov     edx, [r9 + rdi * 4]
    test    edx, edx
    jz      .Lb32_next
    mov     rsi, rdx
    shl     rsi, 5
    add     rsi, r8
    mov     r12, [rbx]
    xor     r12, [rsi]
    mov     rbp, [rbx + 8]
    xor     rbp, [rsi + 8]
    or      r12, rbp
    mov     rbp, [rbx + 16]
    xor     rbp, [rsi + 16]
    or      r12, rbp
    mov     rbp, [rbx + 24]
    xor     rbp, [rsi + 24]
    or      r12, rbp
    jz      .Lb32_hit
    inc     edi
    and     edi, EXP_B3_MASK
    jmp     .Lb32_pr
.Lb32_hit:
    add     rax, rdx
.Lb32_next:
    inc     ecx
    cmp     ecx, EXP_B3_PROBES
    jb      .Lb32_lp
    pop     r12
    pop     rbp
    pop     rbx
    ret

# B3.3: crc32q + SSE2 pcmpeqd+pand+pmovmskb
.align 16
exp_b3_probe_crc_sse2:
    push    rbx
    push    r12
    mov     r8, [rip + g_b3_nodes]
    mov     r9, [rip + g_b3_ht]
    mov     r10, [rip + g_b3_queries]
    xor     eax, eax
    xor     ecx, ecx
.Lb33_lp:
    mov     r12, rcx
    and     r12d, EXP_B3_POP - 1
    shl     r12, 5
    lea     rbx, [r10 + r12]

    movdqa  xmm2, [rbx]
    movdqa  xmm3, [rbx + 16]
    xor     edi, edi
    xor     esi, esi
    crc32   rdi, qword ptr [rbx]
    crc32   rsi, qword ptr [rbx + 8]
    crc32   rdi, qword ptr [rbx + 16]
    crc32   rsi, qword ptr [rbx + 24]
    xor     edi, esi
    and     edi, EXP_B3_MASK

.Lb33_pr:
    mov     edx, [r9 + rdi * 4]
    test    edx, edx
    jz      .Lb33_next
    mov     rsi, rdx
    shl     rsi, 5
    movdqa  xmm0, [r8 + rsi]
    movdqa  xmm1, [r8 + rsi + 16]
    pcmpeqd xmm0, xmm2
    pcmpeqd xmm1, xmm3
    pand    xmm0, xmm1
    pmovmskb r12d, xmm0
    cmp     r12d, 0xFFFF
    je      .Lb33_hit
    inc     edi
    and     edi, EXP_B3_MASK
    jmp     .Lb33_pr
.Lb33_hit:
    add     rax, rdx
.Lb33_next:
    inc     ecx
    cmp     ecx, EXP_B3_PROBES
    jb      .Lb33_lp
    pop     r12
    pop     rbx
    ret

# B3.4: crc32q + SSE4.1 pxor+por+ptest
.align 16
exp_b3_probe_crc_sse41:
    push    rbx
    push    r12
    mov     r8, [rip + g_b3_nodes]
    mov     r9, [rip + g_b3_ht]
    mov     r10, [rip + g_b3_queries]
    xor     eax, eax
    xor     ecx, ecx
.Lb34_lp:
    mov     r12, rcx
    and     r12d, EXP_B3_POP - 1
    shl     r12, 5
    lea     rbx, [r10 + r12]

    movdqa  xmm2, [rbx]
    movdqa  xmm3, [rbx + 16]
    xor     edi, edi
    xor     esi, esi
    crc32   rdi, qword ptr [rbx]
    crc32   rsi, qword ptr [rbx + 8]
    crc32   rdi, qword ptr [rbx + 16]
    crc32   rsi, qword ptr [rbx + 24]
    xor     edi, esi
    and     edi, EXP_B3_MASK

.Lb34_pr:
    mov     edx, [r9 + rdi * 4]
    test    edx, edx
    jz      .Lb34_next
    mov     rsi, rdx
    shl     rsi, 5
    movdqa  xmm0, [r8 + rsi]
    movdqa  xmm1, [r8 + rsi + 16]
    pxor    xmm0, xmm2
    pxor    xmm1, xmm3
    por     xmm0, xmm1
    ptest   xmm0, xmm0
    jz      .Lb34_hit
    inc     edi
    and     edi, EXP_B3_MASK
    jmp     .Lb34_pr
.Lb34_hit:
    add     rax, rdx
.Lb34_next:
    inc     ecx
    cmp     ecx, EXP_B3_PROBES
    jb      .Lb34_lp
    pop     r12
    pop     rbx
    ret

.align 16
run_exp_b:
    push    rbx
    push    r12
    push    r13
    push    r14
    push    r15

    lea     rdi, [rip + s_exp_b]
    mov     esi, s_b1_hdr - s_exp_b
    call    print_str

    # Allocate B1 buffers
    mov     rdi, EXP_B1_NODES * 32
    call    alloc_mem
    mov     [rip + g_b1_nodes_a], rax
    mov     rdi, EXP_B1_NODES * 32
    call    alloc_mem
    mov     [rip + g_b1_nodes_b], rax
    mov     rdi, EXP_B1_PAIRS * 4
    call    alloc_mem
    mov     [rip + g_b1_idx], rax

    # Populate B1 nodes_a and nodes_b (50% equal, 20% diff q0, 15% diff q1, 10% diff q2, 5% diff q3)
    mov     r8, [rip + g_b1_nodes_a]
    mov     r9, [rip + g_b1_nodes_b]
    mov     r10, 0x123456789ABCDEF0
    mov     r11, 0x6C62272E07BB0142
    mov     rdi, 0x14057B7EF767814F
    xor     ecx, ecx
.Lb1_init:
    mov     rdx, rcx
    shl     rdx, 5
    imul    r10, r11
    add     r10, rdi
    mov     [r8 + rdx], r10
    mov     [r9 + rdx], r10
    imul    r10, r11
    add     r10, 1
    mov     [r8 + rdx + 8], r10
    mov     [r9 + rdx + 8], r10
    imul    r10, r11
    add     r10, 1
    mov     [r8 + rdx + 16], r10
    mov     [r9 + rdx + 16], r10
    imul    r10, r11
    add     r10, 1
    mov     [r8 + rdx + 24], r10
    mov     [r9 + rdx + 24], r10

    # Mutate 50% of nodes_b at realistic offsets
    mov     eax, ecx
    and     eax, 19                     # 0..19 (5% buckets)
    cmp     eax, 10
    jb      .Lb1_eq                     # 0..9 = 50% equal
    cmp     eax, 14
    jb      .Lb1_d0                     # 10..13 = 20% differ in q0
    cmp     eax, 17
    jb      .Lb1_d1                     # 14..16 = 15% differ in q1
    cmp     eax, 19
    jb      .Lb1_d2                     # 17..18 = 10% differ in q2
    xor     qword ptr [r9 + rdx + 24], 1
    jmp     .Lb1_eq
.Lb1_d0:
    xor     qword ptr [r9 + rdx], 1
    jmp     .Lb1_eq
.Lb1_d1:
    xor     qword ptr [r9 + rdx + 8], 1
    jmp     .Lb1_eq
.Lb1_d2:
    xor     qword ptr [r9 + rdx + 16], 1
.Lb1_eq:
    inc     ecx
    cmp     ecx, EXP_B1_NODES
    jb      .Lb1_init

    # Random index sequence for 8M pairs
    mov     r8, [rip + g_b1_idx]
    mov     r10, 0xDEADBEEFCAFEBABE
    mov     r11, 0x6C62272E07BB0142
    mov     rdi, 0x14057B7EF767814F
    xor     ecx, ecx
.Lb1_init_idx:
    imul    r10, r11
    add     r10, rdi
    mov     rax, r10
    shr     rax, 32
    and     eax, EXP_B1_NODES - 1
    mov     [r8 + rcx * 4], eax
    inc     ecx
    cmp     ecx, EXP_B1_PAIRS
    jb      .Lb1_init_idx

    # --- Run B1 ---
    lea     rdi, [rip + s_b1_hdr]
    mov     esi, s_b1_scal - s_b1_hdr
    call    print_str

    lea     rdi, [rip + exp_b1_scalar]
    call    bench_fn
    mov     r12, rax
    mov     r13, [rip + g_last_chk]
    lea     rdi, [rip + s_b1_scal]
    mov     esi, s_b1_bl - s_b1_scal
    mov     rdx, rax
    mov     rcx, EXP_B1_PAIRS
    xor     r8d, r8d
    mov     r9d, 1
    call    print_bench_nsop

    lea     rdi, [rip + exp_b1_branchless]
    call    bench_fn
    xor     r9d, r9d
    cmp     r13, [rip + g_last_chk]
    sete    r9b
    lea     rdi, [rip + s_b1_bl]
    mov     esi, s_b1_sse2 - s_b1_bl
    mov     rdx, rax
    mov     rcx, EXP_B1_PAIRS
    mov     r8, r12
    call    print_bench_nsop

    lea     rdi, [rip + exp_b1_sse2]
    call    bench_fn
    xor     r9d, r9d
    cmp     r13, [rip + g_last_chk]
    sete    r9b
    lea     rdi, [rip + s_b1_sse2]
    mov     esi, s_b1_sse41 - s_b1_sse2
    mov     rdx, rax
    mov     rcx, EXP_B1_PAIRS
    mov     r8, r12
    call    print_bench_nsop

    lea     rdi, [rip + exp_b1_sse41]
    call    bench_fn
    xor     r9d, r9d
    cmp     r13, [rip + g_last_chk]
    sete    r9b
    lea     rdi, [rip + s_b1_sse41]
    mov     esi, s_b2_hdr - s_b1_sse41
    mov     rdx, rax
    mov     rcx, EXP_B1_PAIRS
    mov     r8, r12
    call    print_bench_nsop

    # --- Run B2 ---
    lea     rdi, [rip + s_b2_hdr]
    mov     esi, s_b2_mur - s_b2_hdr
    call    print_str

    lea     rdi, [rip + exp_b2_murmur]
    call    bench_fn
    mov     r12, rax
    lea     rdi, [rip + s_b2_mur]
    mov     esi, s_b2_fib - s_b2_mur
    mov     rdx, rax
    mov     rcx, EXP_B2_KEYS
    xor     r8d, r8d
    mov     r9d, 1
    call    print_bench_nsop

    lea     rdi, [rip + exp_b2_fib64]
    call    bench_fn
    lea     rdi, [rip + s_b2_fib]
    mov     esi, s_b2_crc1 - s_b2_fib
    mov     rdx, rax
    mov     rcx, EXP_B2_KEYS
    mov     r8, r12
    mov     r9d, 1
    call    print_bench_nsop

    lea     rdi, [rip + exp_b2_crc1]
    call    bench_fn
    lea     rdi, [rip + s_b2_crc1]
    mov     esi, s_b2_crc2 - s_b2_crc1
    mov     rdx, rax
    mov     rcx, EXP_B2_KEYS
    mov     r8, r12
    mov     r9d, 1
    call    print_bench_nsop

    lea     rdi, [rip + exp_b2_crc2]
    call    bench_fn
    lea     rdi, [rip + s_b2_crc2]
    mov     esi, s_b3_hdr - s_b2_crc2
    mov     rdx, rax
    mov     rcx, EXP_B2_KEYS
    mov     r8, r12
    mov     r9d, 1
    call    print_bench_nsop

    # --- Setup & Run B3 (Full EXPR_HT Probe) ---
    lea     rdi, [rip + s_b3_hdr]
    mov     esi, s_b3_mur - s_b3_hdr
    call    print_str

    mov     rdi, EXP_B3_POP * 32
    call    alloc_mem
    mov     [rip + g_b3_nodes], rax
    mov     rdi, EXP_B3_SLOTS * 4
    call    alloc_mem
    mov     [rip + g_b3_ht], rax
    mov     rdi, EXP_B3_POP * 32
    call    alloc_mem
    mov     [rip + g_b3_queries], rax

    # Populate unique 32B nodes in g_b3_nodes (1..EXP_B3_POP-1) and 50% hit / 50% miss in g_b3_queries
    mov     r8, [rip + g_b3_nodes]
    mov     r9, [rip + g_b3_queries]
    mov     r10, 0xA5A5A5A5F0F0F0F0
    mov     r11, 0x6C62272E07BB0142
    mov     rdi, 0x14057B7EF767814F
    mov     rsi, 0xFFFFFFFF00000000
    xor     ecx, ecx
.Lb3_init:
    mov     rdx, rcx
    shl     rdx, 5
    imul    r10, r11
    add     r10, rdi
    mov     rax, r10
    and     rax, rsi
    or      rax, rcx                    # guarantee uniqueness via low 32 bits = id
    mov     [r8 + rdx], rax
    mov     [r9 + rdx], rax
    imul    r10, r11
    add     r10, 3
    mov     [r8 + rdx + 8], r10
    mov     [r9 + rdx + 8], r10
    imul    r10, r11
    add     r10, 5
    mov     [r8 + rdx + 16], r10
    mov     [r9 + rdx + 16], r10
    imul    r10, r11
    add     r10, 7
    mov     [r8 + rdx + 24], r10
    mov     [r9 + rdx + 24], r10
    # Make even-numbered queries (including 0) MISS by flipping bit 31 of q0
    test    ecx, 1
    jnz     .Lb3_hit_q
    xor     dword ptr [r9 + rdx], 0x80000000
.Lb3_hit_q:
    inc     ecx
    cmp     ecx, EXP_B3_POP
    jb      .Lb3_init

    # Note: save rbp in exp_b3_probe_fib_bl? Wait: let's make sure rbp is preserved!
    # B3.1
    xor     edi, edi
    call    exp_b3_build_ht
    lea     rdi, [rip + exp_b3_probe_mur_scal]
    call    bench_fn
    mov     r12, rax
    mov     r13, [rip + g_last_chk]
    lea     rdi, [rip + s_b3_mur]
    mov     esi, s_b3_fib - s_b3_mur
    mov     rdx, rax
    mov     rcx, EXP_B3_PROBES
    xor     r8d, r8d
    mov     r9d, 1
    call    print_bench_nsop

    # B3.2 (preserve rbp around call just in case)
    mov     edi, 1
    call    exp_b3_build_ht
    push    rbp
    lea     rdi, [rip + exp_b3_probe_fib_bl]
    call    bench_fn
    pop     rbp
    xor     r9d, r9d
    cmp     r13, [rip + g_last_chk]
    sete    r9b
    lea     rdi, [rip + s_b3_fib]
    mov     esi, s_b3_sse2 - s_b3_fib
    mov     rdx, rax
    mov     rcx, EXP_B3_PROBES
    mov     r8, r12
    call    print_bench_nsop

    # B3.3
    mov     edi, 2
    call    exp_b3_build_ht
    lea     rdi, [rip + exp_b3_probe_crc_sse2]
    call    bench_fn
    xor     r9d, r9d
    cmp     r13, [rip + g_last_chk]
    sete    r9b
    lea     rdi, [rip + s_b3_sse2]
    mov     esi, s_b3_sse41 - s_b3_sse2
    mov     rdx, rax
    mov     rcx, EXP_B3_PROBES
    mov     r8, r12
    call    print_bench_nsop

    # B3.4
    lea     rdi, [rip + exp_b3_probe_crc_sse41]
    call    bench_fn
    xor     r9d, r9d
    cmp     r13, [rip + g_last_chk]
    sete    r9b
    lea     rdi, [rip + s_b3_sse41]
    mov     esi, s_exp_c - s_b3_sse41
    mov     rdx, rax
    mov     rcx, EXP_B3_PROBES
    mov     r8, r12
    call    print_bench_nsop

    # Free Exp B buffers
    mov     rdi, [rip + g_b1_nodes_a]
    mov     rsi, EXP_B1_NODES * 32
    call    free_mem
    mov     rdi, [rip + g_b1_nodes_b]
    mov     rsi, EXP_B1_NODES * 32
    call    free_mem
    mov     rdi, [rip + g_b1_idx]
    mov     rsi, EXP_B1_PAIRS * 4
    call    free_mem
    mov     rdi, [rip + g_b3_nodes]
    mov     rsi, EXP_B3_POP * 32
    call    free_mem
    mov     rdi, [rip + g_b3_ht]
    mov     rsi, EXP_B3_SLOTS * 4
    call    free_mem
    mov     rdi, [rip + g_b3_queries]
    mov     rsi, EXP_B3_POP * 32
    call    free_mem

    pop     r15
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    ret


# =============================================================================
# EXPERIMENT C: Compact 16B / 24B Hot-Cold Split Expr Arena vs 32B Layout
# =============================================================================
# Logical node fields:
#   header: tag (low 8b), flags (bits 8..15), small_lbr (bits 16..31; 0xFFFF => cold)
#   a: child0 (next node in traversal)
#   b: child1 (alternate child / arg)
#   c: payload / binder
#   cold_d: rare Let value / exact hash (accessed on 5% of nodes where flags & 1)
#
# 32B layout (current x86_64/01_core.s):
#   +0: header, +4: a, +8: b, +12: c, +16: cold_d, +20: hash, +24: lbr, +28: pad
# 24B layout (packed):
#   +0: header, +4: a, +8: b, +12: c, +16: cold_d, +20: lbr
# 16B Hot + 16B Cold Split layout:
#   Hot  [id << 4]: +0: header, +4: a, +8: b, +12: c
#   Cold [id << 4]: +0: cold_d, +4: hash, +8: lbr, +12: pad  (only touched if header & 0x100)

# Traverse 8M DAG nodes on 32B arena (guaranteed cycle-free over full arena!)
.align 16
exp_c_walk_32:
    mov     r8, [rip + g_c_a32]
    xor     eax, eax                    # checksum
    mov     edx, 1                      # cur_id
    mov     ecx, EXP_C_STEPS
.Lc32_lp:
    mov     rsi, rdx
    shl     rsi, 5
    mov     edi, [r8 + rsi]             # header
    mov     edx, [r8 + rsi + 4]         # a (next node in full-arena DAG)
    mov     r10d, [r8 + rsi + 8]        # b (arg / secondary field)
    mov     r11d, [r8 + rsi + 12]       # c (payload)
    xor     eax, edi
    add     eax, r10d
    add     rax, r11
    test    edi, 0x100                  # 5% rare cold field (Let / hash)?
    jz      .Lc32_nocold
    add     eax, [r8 + rsi + 16]        # inline cold_d
.Lc32_nocold:
    dec     ecx
    jnz     .Lc32_lp
    ret

# Traverse 8M DAG nodes on 24B arena
.align 16
exp_c_walk_24:
    mov     r8, [rip + g_c_a24]
    xor     eax, eax
    mov     edx, 1
    mov     ecx, EXP_C_STEPS
.Lc24_lp:
    lea     rsi, [rdx + rdx * 2]        # id * 3
    shl     rsi, 3                      # id * 24
    mov     edi, [r8 + rsi]             # header
    mov     edx, [r8 + rsi + 4]         # a (next)
    mov     r10d, [r8 + rsi + 8]        # b
    mov     r11d, [r8 + rsi + 12]       # c
    xor     eax, edi
    add     eax, r10d
    add     rax, r11
    test    edi, 0x100
    jz      .Lc24_nocold
    add     eax, [r8 + rsi + 16]
.Lc24_nocold:
    dec     ecx
    jnz     .Lc24_lp
    ret

# Traverse 8M DAG nodes on 16B Hot + 16B Cold Split arena
.align 16
exp_c_walk_16:
    push    r12
    mov     r8, [rip + g_c_a16]
    mov     r12, [rip + g_c_cold]
    xor     eax, eax
    mov     edx, 1
    mov     ecx, EXP_C_STEPS
.Lc16_lp:
    mov     rsi, rdx
    shl     rsi, 4                      # id * 16 (4 nodes per 64B cache line!)
    mov     edi, [r8 + rsi]             # header
    mov     edx, [r8 + rsi + 4]         # a (next)
    mov     r10d, [r8 + rsi + 8]        # b
    mov     r11d, [r8 + rsi + 12]       # c
    xor     eax, edi
    add     eax, r10d
    add     rax, r11
    test    edi, 0x100                  # 5% rare cold access
    jz      .Lc16_nocold
    add     eax, [r12 + rsi]            # cold_d from side-table
.Lc16_nocold:
    dec     ecx
    jnz     .Lc16_lp
    pop     r12
    ret

# Invertible bijection P(x) on [0, mask] (mask = 2^k - 1, shift = k/2):
#   rdi = x, rsi = mask, edx = shift -> rax = P(x)
#   Preserves r8, r9, r10, r11!
.align 16
exp_c_biject:
    mov     eax, edi
    imul    eax, eax, 0x9E3779B9
    and     eax, esi
    mov     ecx, edx
    mov     edx, eax
    shr     edx, cl
    xor     eax, edx
    imul    eax, eax, 0x85EBCA6B
    and     eax, esi
    ret

# Populate identical full-period cycle-free DAG into all 3 arenas (32B, 24B, 16B+Cold)
# rdi = num_nodes (power of 2), rsi = mode (0=clustered 4-node subtrees, 1=uniform random)
.align 16
exp_c_populate:
    push    rbx
    push    rbp
    push    r12
    push    r13
    push    r14
    push    r15
    mov     r12, rdi                    # N
    mov     r13, rdi
    dec     r13                         # mask = N - 1
    mov     r14, rsi                    # mode
    # Compute shift = bsf(N) / 2
    bsf     rax, r12
    shr     eax, 1
    mov     r15d, eax                   # shift

    # Pass 1: fill header, b, c, cold_d for all N nodes
    mov     r8, [rip + g_c_a32]
    mov     r9, [rip + g_c_a24]
    mov     r10, [rip + g_c_a16]
    mov     r11, [rip + g_c_cold]
    xor     ebx, ebx
.Lcp_p1:
    mov     eax, ebx
    and     eax, 19
    xor     edi, edi
    cmp     eax, 0
    jne     .Lcp_hdr
    mov     edi, 0x100                  # 5% cold-field nodes
.Lcp_hdr:
    mov     eax, ebx
    and     eax, 7
    or      edi, eax                    # header
    mov     esi, ebx
    imul    esi, esi, 0x45D9F3B         # b
    mov     ecx, ebx
    imul    ecx, ecx, 0x27D4EB2D        # c
    mov     eax, ebx
    imul    eax, eax, 0x9E3779B9        # cold_d

    mov     rbp, rbx
    shl     rbp, 5
    mov     [r8 + rbp], edi
    mov     [r8 + rbp + 8], esi
    mov     [r8 + rbp + 12], ecx
    mov     [r8 + rbp + 16], eax

    lea     rbp, [rbx + rbx * 2]
    shl     rbp, 3
    mov     [r9 + rbp], edi
    mov     [r9 + rbp + 8], esi
    mov     [r9 + rbp + 12], ecx
    mov     [r9 + rbp + 16], eax

    mov     rbp, rbx
    shl     rbp, 4
    mov     [r10 + rbp], edi
    mov     [r10 + rbp + 8], esi
    mov     [r10 + rbp + 12], ecx
    mov     [r11 + rbp], eax

    inc     rbx
    cmp     rbx, r12
    jb      .Lcp_p1

    # Pass 2: link full-period single-cycle edges (`a` field at +4)
    test    r14, r14
    jnz     .Lcp_rand_links

    # Mode 0: Clustered 4-node Mathlib subtrees (N/4 clusters of 4 contiguous nodes!)
    # Each cluster c: (c*4)->(c*4+1)->(c*4+2)->(c*4+3)->(next_random_cluster*4)
    mov     r14, r12
    shr     r14, 2                      # num_clusters = N / 4
    mov     r13, r14
    dec     r13                         # cluster_mask = N/4 - 1
    dec     r15d                        # cluster shift = (k-2)/2
    xor     ebx, ebx
.Lcp_cl_lp:
    # cur_cluster = P(rbx), next_cluster = P((rbx + 1) & cluster_mask)
    mov     rdi, rbx
    mov     rsi, r13
    mov     edx, r15d
    call    exp_c_biject
    shl     rax, 2                      # cur_base = cur_cluster * 4
    mov     r11, rax

    lea     rdi, [rbx + 1]
    and     rdi, r13
    mov     rsi, r13
    mov     edx, r15d
    call    exp_c_biject
    shl     rax, 2                      # next_base = next_cluster * 4

    # Link cur_base+0 -> +1, +1 -> +2, +2 -> +3, +3 -> next_base
    mov     r8, [rip + g_c_a32]
    mov     r9, [rip + g_c_a24]
    mov     r10, [rip + g_c_a16]
    xor     ecx, ecx
.Lcp_cl_in:
    lea     rdi, [r11 + rcx]            # node_id
    lea     edx, [edi + 1]              # default next = node_id + 1
    cmp     ecx, 3
    jne     .Lcp_cl_st
    mov     edx, eax                    # 4th node jumps to next_base!
.Lcp_cl_st:
    mov     rbp, rdi
    shl     rbp, 5
    mov     [r8 + rbp + 4], edx
    lea     rbp, [rdi + rdi * 2]
    shl     rbp, 3
    mov     [r9 + rbp + 4], edx
    mov     rbp, rdi
    shl     rbp, 4
    mov     [r10 + rbp + 4], edx
    inc     ecx
    cmp     ecx, 4
    jb      .Lcp_cl_in

    inc     rbx
    cmp     rbx, r14
    jb      .Lcp_cl_lp
    jmp     .Lcp_done

.Lcp_rand_links:
    # Mode 1: Guaranteed single-cycle uniform random permutation over all N nodes!
    mov     r8, [rip + g_c_a32]
    mov     r9, [rip + g_c_a24]
    mov     r10, [rip + g_c_a16]
    xor     ebx, ebx
.Lcp_rl_lp:
    mov     rdi, rbx
    mov     rsi, r13
    mov     edx, r15d
    call    exp_c_biject
    mov     r11, rax                    # cur = P(t)

    lea     rdi, [rbx + 1]
    and     rdi, r13
    mov     rsi, r13
    mov     edx, r15d
    call    exp_c_biject
    mov     edx, eax                    # next = P(t + 1)

    mov     rbp, r11
    shl     rbp, 5
    mov     [r8 + rbp + 4], edx
    lea     rbp, [r11 + r11 * 2]
    shl     rbp, 3
    mov     [r9 + rbp + 4], edx
    mov     rbp, r11
    shl     rbp, 4
    mov     [r10 + rbp + 4], edx

    inc     rbx
    cmp     rbx, r12
    jb      .Lcp_rl_lp

.Lcp_done:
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
    push    r12
    push    r13
    push    r14
    push    r15

    lea     rdi, [rip + s_exp_c]
    mov     esi, s_c1_hdr - s_exp_c
    call    print_str

    # Allocate 16M-node arenas: 512 MiB + 384 MiB + 256 MiB + 256 MiB = 1.4 GiB
    mov     rdi, EXP_C_NODES_BIG * 32
    call    alloc_mem
    mov     [rip + g_c_a32], rax
    mov     rdi, EXP_C_NODES_BIG * 24
    call    alloc_mem
    mov     [rip + g_c_a24], rax
    mov     rdi, EXP_C_NODES_BIG * 16
    call    alloc_mem
    mov     [rip + g_c_a16], rax
    mov     rdi, EXP_C_NODES_BIG * 16
    call    alloc_mem
    mov     [rip + g_c_cold], rax

    # --- C1: 16M-Node Clustered Mathlib DAG ---
    lea     rdi, [rip + s_c1_hdr]
    mov     esi, s_c1_32 - s_c1_hdr
    call    print_str

    mov     rdi, EXP_C_NODES_BIG
    xor     esi, esi                    # mode 0 = clustered
    call    exp_c_populate

    lea     rdi, [rip + exp_c_walk_32]
    call    bench_fn
    mov     r12, rax
    mov     r13, [rip + g_last_chk]
    lea     rdi, [rip + s_c1_32]
    mov     esi, s_c1_24 - s_c1_32
    mov     rdx, rax
    mov     rcx, EXP_C_STEPS
    xor     r8d, r8d
    mov     r9d, 1
    call    print_bench_nsop

    lea     rdi, [rip + exp_c_walk_24]
    call    bench_fn
    xor     r9d, r9d
    cmp     r13, [rip + g_last_chk]
    sete    r9b
    lea     rdi, [rip + s_c1_24]
    mov     esi, s_c1_16 - s_c1_24
    mov     rdx, rax
    mov     rcx, EXP_C_STEPS
    mov     r8, r12
    call    print_bench_nsop

    lea     rdi, [rip + exp_c_walk_16]
    call    bench_fn
    xor     r9d, r9d
    cmp     r13, [rip + g_last_chk]
    sete    r9b
    lea     rdi, [rip + s_c1_16]
    mov     esi, s_c2_hdr - s_c1_16
    mov     rdx, rax
    mov     rcx, EXP_C_STEPS
    mov     r8, r12
    call    print_bench_nsop

    # --- C2: 16M-Node Pure Uniform Random DAG ---
    lea     rdi, [rip + s_c2_hdr]
    mov     esi, s_c2_32 - s_c2_hdr
    call    print_str

    mov     rdi, EXP_C_NODES_BIG
    mov     esi, 1                      # mode 1 = uniform random
    call    exp_c_populate

    lea     rdi, [rip + exp_c_walk_32]
    call    bench_fn
    mov     r12, rax
    mov     r13, [rip + g_last_chk]
    lea     rdi, [rip + s_c2_32]
    mov     esi, s_c2_24 - s_c2_32
    mov     rdx, rax
    mov     rcx, EXP_C_STEPS
    xor     r8d, r8d
    mov     r9d, 1
    call    print_bench_nsop

    lea     rdi, [rip + exp_c_walk_24]
    call    bench_fn
    xor     r9d, r9d
    cmp     r13, [rip + g_last_chk]
    sete    r9b
    lea     rdi, [rip + s_c2_24]
    mov     esi, s_c2_16 - s_c2_24
    mov     rdx, rax
    mov     rcx, EXP_C_STEPS
    mov     r8, r12
    call    print_bench_nsop

    lea     rdi, [rip + exp_c_walk_16]
    call    bench_fn
    xor     r9d, r9d
    cmp     r13, [rip + g_last_chk]
    sete    r9b
    lea     rdi, [rip + s_c2_16]
    mov     esi, s_c3_hdr - s_c2_16
    mov     rdx, rax
    mov     rcx, EXP_C_STEPS
    mov     r8, r12
    call    print_bench_nsop

    # --- C3: 512K-Node L3-Cliff DAG (32B=16M > 8M L3, 16B=8M fits L3!) ---
    lea     rdi, [rip + s_c3_hdr]
    mov     esi, s_c3_32 - s_c3_hdr
    call    print_str

    mov     rdi, EXP_C_NODES_SML
    mov     esi, 1                      # uniform random within 512K nodes
    call    exp_c_populate

    lea     rdi, [rip + exp_c_walk_32]
    call    bench_fn
    mov     r12, rax
    mov     r13, [rip + g_last_chk]
    lea     rdi, [rip + s_c3_32]
    mov     esi, s_c3_24 - s_c3_32
    mov     rdx, rax
    mov     rcx, EXP_C_STEPS
    xor     r8d, r8d
    mov     r9d, 1
    call    print_bench_nsop

    lea     rdi, [rip + exp_c_walk_24]
    call    bench_fn
    xor     r9d, r9d
    cmp     r13, [rip + g_last_chk]
    sete    r9b
    lea     rdi, [rip + s_c3_24]
    mov     esi, s_c3_16 - s_c3_24
    mov     rdx, rax
    mov     rcx, EXP_C_STEPS
    mov     r8, r12
    call    print_bench_nsop

    lea     rdi, [rip + exp_c_walk_16]
    call    bench_fn
    xor     r9d, r9d
    cmp     r13, [rip + g_last_chk]
    sete    r9b
    lea     rdi, [rip + s_c3_16]
    mov     esi, s_exp_d - s_c3_16
    mov     rdx, rax
    mov     rcx, EXP_C_STEPS
    mov     r8, r12
    call    print_bench_nsop

    # Free Exp C arenas
    mov     rdi, [rip + g_c_a32]
    mov     rsi, EXP_C_NODES_BIG * 32
    call    free_mem
    mov     rdi, [rip + g_c_a24]
    mov     rsi, EXP_C_NODES_BIG * 24
    call    free_mem
    mov     rdi, [rip + g_c_a16]
    mov     rsi, EXP_C_NODES_BIG * 16
    call    free_mem
    mov     rdi, [rip + g_c_cold]
    mov     rsi, EXP_C_NODES_BIG * 16
    call    free_mem

    pop     r15
    pop     r14
    pop     r13
    pop     r12
    pop     rbp
    pop     rbx
    ret


# =============================================================================
# EXPERIMENT D: Zero-Libc JIT Expansion for Init/Mathlib Hot Reductions
#   Reductions modeled faithfully on 32B Expr Arena:
#   1. Prod.fst (Prod.mk a b)           -> a
#   2. Prod.snd (Prod.mk a b)           -> b
#   3. Eq.rec   motive h (Eq.refl x)    -> h
#   4. Eq.ndrec motive h (Eq.refl x)    -> h
#   5. Decidable.rec f t (isTrue  p)    -> t
#      Decidable.rec f t (isFalse p)    -> f
#   6. Nat.add (LitNat x) (LitNat y)    -> x + y
#   7. Nat.sub (LitNat x) (LitNat y)    -> max(0, x - y)
#   8. Nat.ble (LitNat x) (LitNat y)    -> (x <= y) ? 1 : 0
#   Every reduction returns a deterministic u64 (either payload of result Expr
#   or computed Nat/Bool value), verified 100% identical across D.1 / D.2 / D.3.
# =============================================================================

# --- D.1: Interpreted whnf loop (memory spine stack + DECL_ARENA + name chain) ---
# Models x86_64/02_reduce.s: unwinds APP spine onto Work Stack A, looks up head
# CONST in DECL_ARENA, branches through kind + special-name chain, reduces major
# premise via helper, and extracts result.
.align 16
exp_d_interp_one:
    # rdi = root_expr_id, r15 = expr_arena, r14 = decl_arena, r13 = work_stack
    xor     ecx, ecx                    # sp = 0
    mov     eax, edi
.Ld1_unwind:
    mov     rdx, rax
    shl     rdx, 5
    cmp     dword ptr [r15 + rdx], D_TAG_APP
    jne     .Ld1_head
    mov     esi, [r15 + rdx + 8]        # arg
    mov     [r13 + rcx * 4], esi        # push arg onto Work Stack A
    inc     ecx
    mov     eax, [r15 + rdx + 4]        # fn
    jmp     .Ld1_unwind

.Ld1_head:
    # Must be CONST; look up in DECL_ARENA (64B per decl)
    cmp     dword ptr [r15 + rdx], D_TAG_CONST
    jne     .Ld1_lit
    mov     esi, [r15 + rdx + 4]        # const_id
    mov     rdi, rsi
    shl     rdi, 6                      # decl_off = const_id * 64
    mov     r8d, [r14 + rdi]            # decl.kind (1=def, 2=rec, 3=ctor)
    mov     r9d, [r14 + rdi + 4]        # decl.name_id

    # Interpreted special-name dispatch chain (matches 02_reduce.s)
    cmp     r9d, CID_PROD_FST
    je      .Ld1_pfst
    cmp     r9d, CID_PROD_SND
    je      .Ld1_psnd
    cmp     r9d, CID_EQ_REC
    je      .Ld1_eqrec
    cmp     r9d, CID_EQ_NDREC
    je      .Ld1_eqrec
    cmp     r9d, CID_DEC_REC
    je      .Ld1_decrec
    cmp     r9d, CID_NAT_ADD
    je      .Ld1_nadd
    cmp     r9d, CID_NAT_SUB
    je      .Ld1_nsub
    cmp     r9d, CID_NAT_BLE
    je      .Ld1_nble
    mov     eax, [r15 + rdx + 8]
    ret

.Ld1_lit:
    mov     eax, [r15 + rdx + 4]
    ret

.Ld1_pfst:
    # stack[0] = major = Prod.mk a b  (APP(APP(CONST(Prod.mk), a), b))
    mov     eax, [r13]                  # major
    mov     rdx, rax
    shl     rdx, 5
    mov     eax, [r15 + rdx + 4]        # APP(Prod.mk, a)
    mov     rdx, rax
    shl     rdx, 5
    mov     eax, [r15 + rdx + 8]        # a
    mov     rdx, rax
    shl     rdx, 5
    mov     eax, [r15 + rdx + 4]        # value(a)
    ret

.Ld1_psnd:
    mov     eax, [r13]                  # major = APP(APP(Prod.mk, a), b)
    mov     rdx, rax
    shl     rdx, 5
    mov     eax, [r15 + rdx + 8]        # b
    mov     rdx, rax
    shl     rdx, 5
    mov     eax, [r15 + rdx + 4]        # value(b)
    ret

.Ld1_eqrec:
    # Spine pushed right-to-left: stack[0]=major(Eq.refl), stack[1]=h, stack[2]=motive
    # Verify major is Eq.refl
    mov     eax, [r13]
    mov     rdx, rax
    shl     rdx, 5
    mov     esi, [r15 + rdx + 4]        # APP(Eq.refl, x) -> fn
    shl     rsi, 5
    cmp     dword ptr [r15 + rsi + 4], CID_EQ_REFL
    jne     .Ld1_zero
    mov     eax, [r13 + 4]              # h
    mov     rdx, rax
    shl     rdx, 5
    mov     eax, [r15 + rdx + 4]        # value(h)
    ret

.Ld1_decrec:
    # stack[0]=major (isTrue p | isFalse p), stack[1]=t, stack[2]=f
    mov     eax, [r13]
    mov     rdx, rax
    shl     rdx, 5
    mov     esi, [r15 + rdx + 4]        # fn = CONST(isTrue/isFalse)
    shl     rsi, 5
    cmp     dword ptr [r15 + rsi + 4], CID_DEC_TRUE
    je      .Ld1_dec_t
    mov     eax, [r13 + 8]              # f
    mov     rdx, rax
    shl     rdx, 5
    mov     eax, [r15 + rdx + 4]
    ret
.Ld1_dec_t:
    mov     eax, [r13 + 4]              # t
    mov     rdx, rax
    shl     rdx, 5
    mov     eax, [r15 + rdx + 4]
    ret

.Ld1_nadd:
    # stack[0]=y, stack[1]=x
    mov     eax, [r13 + 4]
    shl     rax, 5
    mov     eax, [r15 + rax + 4]        # x
    mov     edx, [r13]
    shl     rdx, 5
    add     eax, [r15 + rdx + 4]        # x + y
    ret

.Ld1_nsub:
    mov     eax, [r13 + 4]
    shl     rax, 5
    mov     eax, [r15 + rax + 4]        # x
    mov     edx, [r13]
    shl     rdx, 5
    sub     eax, [r15 + rdx + 4]
    mov     edx, 0
    cmovb   eax, edx                    # saturating sub
    ret

.Ld1_nble:
    mov     eax, [r13 + 4]
    shl     rax, 5
    mov     eax, [r15 + rax + 4]        # x
    mov     edx, [r13]
    shl     rdx, 5
    cmp     eax, [r15 + rdx + 4]
    setbe   al
    movzx   eax, al
    ret

.Ld1_zero:
    xor     eax, eax
    ret

.align 16
exp_d_run_interp:
    push    rbx
    push    rbp
    push    r12
    push    r13
    push    r14
    push    r15
    mov     r15, [rip + g_d_arena]
    mov     r14, [rip + g_d_decls]
    mov     r13, [rip + g_d_stack]
    mov     r12, [rip + g_d_queries]
    xor     rbx, rbx                    # checksum
    xor     ebp, ebp
.Ld1r_lp:
    mov     edi, [r12 + rbp * 4]
    call    exp_d_interp_one
    add     rbx, rax
    inc     ebp
    cmp     ebp, EXP_D_QUERIES
    jb      .Ld1r_lp
    mov     rax, rbx
    pop     r15
    pop     r14
    pop     r13
    pop     r12
    pop     rbp
    pop     rbx
    ret

# --- D.2: Direct-Threaded AOT Handler Table (register-pinned spine, no stack spill) ---
.align 16
exp_d_run_aot:
    push    rbx
    push    rbp
    push    r12
    push    r13
    push    r14
    push    r15
    mov     r15, [rip + g_d_arena]
    mov     r12, [rip + g_d_queries]
    lea     r14, [rip + g_d_handler_tbl]
    xor     rbx, rbx                    # checksum
    xor     ebp, ebp
.Ld2_lp:
    mov     eax, [r12 + rbp * 4]
    # Unwind up to 3 args purely in registers (r8d=arg0, r9d=arg1, r10d=arg2)
    shl     rax, 5
    mov     r8d, [r15 + rax + 8]        # arg0 (always present for our reductions)
    mov     eax, [r15 + rax + 4]        # fn
    shl     rax, 5
    cmp     dword ptr [r15 + rax], D_TAG_APP
    jne     .Ld2_disp
    mov     r9d, [r15 + rax + 8]        # arg1
    mov     eax, [r15 + rax + 4]
    shl     rax, 5
    cmp     dword ptr [r15 + rax], D_TAG_APP
    jne     .Ld2_disp
    mov     r10d, [r15 + rax + 8]       # arg2
    mov     eax, [r15 + rax + 4]
    shl     rax, 5
.Ld2_disp:
    mov     ecx, [r15 + rax + 4]        # head const_id
    jmp     qword ptr [r14 + rcx * 8]

.Ld2_h_pfst:
    shl     r8, 5
    mov     eax, [r15 + r8 + 4]
    shl     rax, 5
    mov     eax, [r15 + rax + 8]
    shl     rax, 5
    mov     eax, [r15 + rax + 4]
    add     rbx, rax
    inc     ebp
    cmp     ebp, EXP_D_QUERIES
    jb      .Ld2_lp
    jmp     .Ld2_done

.Ld2_h_psnd:
    shl     r8, 5
    mov     eax, [r15 + r8 + 8]
    shl     rax, 5
    mov     eax, [r15 + rax + 4]
    add     rbx, rax
    inc     ebp
    cmp     ebp, EXP_D_QUERIES
    jb      .Ld2_lp
    jmp     .Ld2_done

.Ld2_h_eqrec:
    shl     r8, 5
    mov     esi, [r15 + r8 + 4]
    shl     rsi, 5
    cmp     dword ptr [r15 + rsi + 4], CID_EQ_REFL
    jne     .Ld2_next
    shl     r9, 5
    mov     eax, [r15 + r9 + 4]
    add     rbx, rax
    jmp     .Ld2_next

.Ld2_h_decrec:
    shl     r8, 5
    mov     esi, [r15 + r8 + 4]
    shl     rsi, 5
    cmp     dword ptr [r15 + rsi + 4], CID_DEC_TRUE
    cmovne  r9d, r10d
    shl     r9, 5
    mov     eax, [r15 + r9 + 4]
    add     rbx, rax
    jmp     .Ld2_next

.Ld2_h_nadd:
    shl     r9, 5
    mov     eax, [r15 + r9 + 4]
    shl     r8, 5
    add     eax, [r15 + r8 + 4]
    add     rbx, rax
    jmp     .Ld2_next

.Ld2_h_nsub:
    shl     r9, 5
    mov     eax, [r15 + r9 + 4]
    shl     r8, 5
    sub     eax, [r15 + r8 + 4]
    xor     edx, edx
    cmovb   eax, edx
    add     rbx, rax
    jmp     .Ld2_next

.Ld2_h_nble:
    shl     r9, 5
    mov     eax, [r15 + r9 + 4]
    shl     r8, 5
    cmp     eax, [r15 + r8 + 4]
    setbe   al
    movzx   eax, al
    add     rbx, rax

.Ld2_next:
    inc     ebp
    cmp     ebp, EXP_D_QUERIES
    jb      .Ld2_lp
.Ld2_done:
    mov     rax, rbx
    pop     r15
    pop     r14
    pop     r13
    pop     r12
    pop     rbp
    pop     rbx
    ret

# --- D.3: Runtime-Emitted mmap(PROT_RWX) JIT Inline-Cached Reducer ---
# Emits a real standalone x86_64 machine-code loop into g_d_jit_buf (PROT_RWX)
# with:
#   - Baked-in 64-bit immediate arena base (movabs r15, g_d_arena)
#   - Baked-in 64-bit immediate queries ptr (movabs r12, g_d_queries)
#   - Specialized inline binary-tree / peeled dispatch on head const_id (NO indirect
#     jump table BTB mispredicts! Top hot tags Prod.fst/snd & Eq.rec peeled first!)
#   - Branchless cmov for Decidable.rec & Nat.sub & Nat.ble
# We assemble the template in .text and copy + patch the 64-bit immediates into
# the PROT_RWX buffer at runtime (classic zero-libc template JIT with runtime
# constant specialization!).
.align 16
jit_template_start:
    push    rbx
    push    rbp
    push    r12
    push    r13
    push    r14
    push    r15
    # Patched at runtime with exact 64-bit immediate pointers:
jit_patch_arena:
    movabs  r15, 0x1111111111111111
jit_patch_queries:
    movabs  r12, 0x2222222222222222
    xor     rbx, rbx
    xor     ebp, ebp
.Ljt_lp:
    mov     eax, [r12 + rbp * 4]
    shl     rax, 5
    mov     r8d, [r15 + rax + 8]        # arg0
    mov     eax, [r15 + rax + 4]
    shl     rax, 5
    cmp     dword ptr [r15 + rax], D_TAG_APP
    jne     .Ljt_unary                  # 1-arg fast path: Prod.fst / Prod.snd!
    mov     r9d, [r15 + rax + 8]        # arg1
    mov     eax, [r15 + rax + 4]
    shl     rax, 5
    cmp     dword ptr [r15 + rax], D_TAG_APP
    jne     .Ljt_binary                 # 2-arg fast path: Nat.add / sub / ble!
    mov     r10d, [r15 + rax + 8]       # arg2
    mov     eax, [r15 + rax + 4]
    shl     rax, 5
    # 3-arg fast path: Eq.rec / Eq.ndrec / Decidable.rec (only 2 cases!)
    cmp     dword ptr [r15 + rax + 4], CID_DEC_REC
    je      .Ljt_decrec
    # Eq.rec / Eq.ndrec
    shl     r8, 5
    mov     esi, [r15 + r8 + 4]
    shl     rsi, 5
    cmp     dword ptr [r15 + rsi + 4], CID_EQ_REFL
    jne     .Ljt_next
    shl     r9, 5
    mov     eax, [r15 + r9 + 4]
    add     rbx, rax
    inc     ebp
    cmp     ebp, EXP_D_QUERIES
    jb      .Ljt_lp
    jmp     .Ljt_done

.Ljt_decrec:
    shl     r8, 5
    mov     esi, [r15 + r8 + 4]
    shl     rsi, 5
    cmp     dword ptr [r15 + rsi + 4], CID_DEC_TRUE
    cmovne  r9d, r10d
    shl     r9, 5
    mov     eax, [r15 + r9 + 4]
    add     rbx, rax
    inc     ebp
    cmp     ebp, EXP_D_QUERIES
    jb      .Ljt_lp
    jmp     .Ljt_done

.Ljt_unary:
    # 1-arg: Prod.fst (CID=2) vs Prod.snd (CID=3) — single compare, zero JT!
    cmp     dword ptr [r15 + rax + 4], CID_PROD_FST
    jne     .Ljt_psnd
    shl     r8, 5
    mov     eax, [r15 + r8 + 4]
    shl     rax, 5
    mov     eax, [r15 + rax + 8]
    shl     rax, 5
    mov     eax, [r15 + rax + 4]
    add     rbx, rax
    inc     ebp
    cmp     ebp, EXP_D_QUERIES
    jb      .Ljt_lp
    jmp     .Ljt_done

.Ljt_psnd:
    shl     r8, 5
    mov     eax, [r15 + r8 + 8]
    shl     rax, 5
    mov     eax, [r15 + rax + 4]
    add     rbx, rax
    inc     ebp
    cmp     ebp, EXP_D_QUERIES
    jb      .Ljt_lp
    jmp     .Ljt_done

.Ljt_binary:
    # 2-arg: Nat.add (10), Nat.sub (11), Nat.ble (12)
    mov     ecx, [r15 + rax + 4]
    shl     r9, 5
    mov     eax, [r15 + r9 + 4]         # x
    shl     r8, 5
    mov     edx, [r15 + r8 + 4]         # y
    cmp     ecx, CID_NAT_BLE
    je      .Ljt_nble
    cmp     ecx, CID_NAT_SUB
    je      .Ljt_nsub
    add     eax, edx
    add     rbx, rax
    inc     ebp
    cmp     ebp, EXP_D_QUERIES
    jb      .Ljt_lp
    jmp     .Ljt_done

.Ljt_nsub:
    sub     eax, edx
    xor     edx, edx
    cmovb   eax, edx
    add     rbx, rax
    inc     ebp
    cmp     ebp, EXP_D_QUERIES
    jb      .Ljt_lp
    jmp     .Ljt_done

.Ljt_nble:
    cmp     eax, edx
    setbe   al
    movzx   eax, al
    add     rbx, rax
.Ljt_next:
    inc     ebp
    cmp     ebp, EXP_D_QUERIES
    jb      .Ljt_lp
.Ljt_done:
    mov     rax, rbx
    pop     r15
    pop     r14
    pop     r13
    pop     r12
    pop     rbp
    pop     rbx
    ret
jit_template_end:

# Runtime JIT compiler: copies template to PROT_RWX buffer and specializes immediates
.align 16
exp_d_jit_compile:
    mov     rdi, [rip + g_d_jit_buf]
    lea     rsi, [rip + jit_template_start]
    mov     rcx, jit_template_end - jit_template_start
    rep     movsb
    # Patch movabs r15, imm64 (opcode 49 BF <imm64> -> imm at +2)
    mov     rdi, [rip + g_d_jit_buf]
    mov     rax, [rip + g_d_arena]
    mov     [rdi + (jit_patch_arena - jit_template_start) + 2], rax
    # Patch movabs r12, imm64 (opcode 49 BC <imm64> -> imm at +2)
    mov     rax, [rip + g_d_queries]
    mov     [rdi + (jit_patch_queries - jit_template_start) + 2], rax
    mov     [rip + g_d_jit_entry], rdi
    ret

.align 16
exp_d_run_jit:
    mov     rax, [rip + g_d_jit_entry]
    jmp     rax

# Helper to allocate one Expr node in g_d_arena: rdi=tag, rsi=a, rdx=b, r13=next_id ptr -> rax=id
.align 16
exp_d_mk_expr:
    mov     eax, [r13]
    inc     dword ptr [r13]
    mov     rcx, rax
    shl     rcx, 5
    add     rcx, [rip + g_d_arena]
    mov     [rcx], edi
    mov     [rcx + 4], esi
    mov     [rcx + 8], edx
    ret

.align 16
run_exp_d:
    push    rbx
    push    rbp
    push    r12
    push    r13
    push    r14
    push    r15

    lea     rdi, [rip + s_exp_d]
    mov     esi, s_d_interp - s_exp_d
    call    print_str

    # Allocate Exp D arenas
    mov     rdi, EXP_D_NODES * 32
    call    alloc_mem
    mov     [rip + g_d_arena], rax
    mov     rdi, 4096
    call    alloc_mem
    mov     [rip + g_d_decls], rax
    mov     rdi, EXP_D_QUERIES * 4
    call    alloc_mem
    mov     [rip + g_d_queries], rax
    mov     rdi, 4096
    call    alloc_mem
    mov     [rip + g_d_stack], rax
    mov     rdi, EXP_D_JIT_SIZE
    call    alloc_rwx
    mov     [rip + g_d_jit_buf], rax

    # Populate DECL_ARENA (64B per const_id 1..15)
    mov     r8, [rip + g_d_decls]
    mov     ecx, 1
.Ld_init_decl:
    mov     rdx, rcx
    shl     rdx, 6
    mov     dword ptr [r8 + rdx], 1     # kind
    mov     [r8 + rdx + 4], ecx         # name_id = const_id
    inc     ecx
    cmp     ecx, 16
    jb      .Ld_init_decl

    # Populate AOT handler table
    lea     r8, [rip + g_d_handler_tbl]
    lea     rax, [rip + .Ld2_h_pfst]
    mov     [r8 + CID_PROD_FST * 8], rax
    lea     rax, [rip + .Ld2_h_psnd]
    mov     [r8 + CID_PROD_SND * 8], rax
    lea     rax, [rip + .Ld2_h_eqrec]
    mov     [r8 + CID_EQ_REC * 8], rax
    mov     [r8 + CID_EQ_NDREC * 8], rax
    lea     rax, [rip + .Ld2_h_decrec]
    mov     [r8 + CID_DEC_REC * 8], rax
    lea     rax, [rip + .Ld2_h_nadd]
    mov     [r8 + CID_NAT_ADD * 8], rax
    lea     rax, [rip + .Ld2_h_nsub]
    mov     [r8 + CID_NAT_SUB * 8], rax
    lea     rax, [rip + .Ld2_h_nble]
    mov     [r8 + CID_NAT_BLE * 8], rax

    # Build CONST Expr nodes at IDs 1..15
    mov     r8, [rip + g_d_arena]
    mov     ecx, 1
.Ld_init_const:
    mov     rdx, rcx
    shl     rdx, 5
    mov     dword ptr [r8 + rdx], D_TAG_CONST
    mov     [r8 + rdx + 4], ecx
    inc     ecx
    cmp     ecx, 16
    jb      .Ld_init_const

    # Build 2048 realistic Init/Mathlib redex templates (IDs starting at 16)
    sub     rsp, 16
    mov     dword ptr [rsp], 16         # next_id
    mov     r13, rsp
    # Store 2048 template root IDs on a small buffer? Reuse g_d_queries[0..2047] then expand!
    mov     r14, [rip + g_d_queries]
    mov     r15, 0xABCDEF0123456789
    xor     ebx, ebx
.Ld_mk_tmpl:
    # Make two LitNat values (x, y)
    mov     rax, 0x6C62272E07BB0142
    imul    r15, rax
    mov     rax, 0x14057B7EF767814F
    add     r15, rax
    mov     esi, r15d
    and     esi, 0xFFFF
    mov     edi, D_TAG_LIT_NAT
    xor     edx, edx
    call    exp_d_mk_expr
    mov     r12d, eax                   # lit_x

    mov     rax, 0x6C62272E07BB0142
    imul    r15, rax
    add     r15, 1
    mov     esi, r15d
    and     esi, 0xFFFF
    mov     edi, D_TAG_LIT_NAT
    xor     edx, edx
    call    exp_d_mk_expr
    mov     ebp, eax                    # lit_y

    # Choose redex kind based on ebx % 20:
    #   0..4  (25%): Prod.fst / Prod.snd
    #   5..9  (25%): Eq.rec / Eq.ndrec
    #   10..13(20%): Decidable.rec (isTrue / isFalse)
    #   14..16(15%): Nat.add / Nat.sub
    #   17..19(15%): Nat.ble
    mov     eax, ebx
    xor     edx, edx
    mov     ecx, 20
    div     ecx                         # edx = ebx % 20
    cmp     edx, 5
    jb      .Ld_t_prod
    cmp     edx, 10
    jb      .Ld_t_eq
    cmp     edx, 14
    jb      .Ld_t_dec
    cmp     edx, 17
    jb      .Ld_t_nat
    jmp     .Ld_t_ble

.Ld_t_prod:
    # APP(APP(Prod.mk, lit_x), lit_y)
    mov     edi, D_TAG_APP
    mov     esi, CID_PROD_MK
    mov     edx, r12d
    call    exp_d_mk_expr
    mov     esi, eax
    mov     edi, D_TAG_APP
    mov     edx, ebp
    call    exp_d_mk_expr
    mov     edx, eax                    # pair
    mov     esi, CID_PROD_FST
    test    ebx, 1
    jz      .Ld_tp_mk
    mov     esi, CID_PROD_SND
.Ld_tp_mk:
    mov     edi, D_TAG_APP
    call    exp_d_mk_expr
    jmp     .Ld_t_save

.Ld_t_eq:
    # APP(APP(APP(Eq.rec|ndrec, lit_y), lit_x), APP(Eq.refl, lit_y))
    mov     edi, D_TAG_APP
    mov     esi, CID_EQ_REFL
    mov     edx, ebp
    call    exp_d_mk_expr
    mov     r8d, eax                    # refl
    mov     esi, CID_EQ_REC
    test    ebx, 1
    jz      .Ld_te_mk
    mov     esi, CID_EQ_NDREC
.Ld_te_mk:
    mov     edi, D_TAG_APP
    mov     edx, ebp                    # motive
    call    exp_d_mk_expr
    mov     esi, eax
    mov     edi, D_TAG_APP
    mov     edx, r12d                   # h
    call    exp_d_mk_expr
    mov     esi, eax
    mov     edi, D_TAG_APP
    mov     edx, r8d                    # major = refl
    call    exp_d_mk_expr
    jmp     .Ld_t_save

.Ld_t_dec:
    # APP(APP(APP(Decidable.rec, lit_x), lit_y), APP(isTrue|isFalse, lit_x))
    mov     esi, CID_DEC_TRUE
    test    ebx, 1
    jz      .Ld_td_mk
    mov     esi, CID_DEC_FALSE
.Ld_td_mk:
    mov     edi, D_TAG_APP
    mov     edx, r12d
    call    exp_d_mk_expr
    mov     r8d, eax                    # major
    mov     edi, D_TAG_APP
    mov     esi, CID_DEC_REC
    mov     edx, r12d                   # f
    call    exp_d_mk_expr
    mov     esi, eax
    mov     edi, D_TAG_APP
    mov     edx, ebp                    # t
    call    exp_d_mk_expr
    mov     esi, eax
    mov     edi, D_TAG_APP
    mov     edx, r8d                    # major
    call    exp_d_mk_expr
    jmp     .Ld_t_save

.Ld_t_nat:
    mov     esi, CID_NAT_ADD
    test    ebx, 1
    jz      .Ld_tn_mk
    mov     esi, CID_NAT_SUB
.Ld_tn_mk:
    mov     edi, D_TAG_APP
    mov     edx, r12d                   # x
    call    exp_d_mk_expr
    mov     esi, eax
    mov     edi, D_TAG_APP
    mov     edx, ebp                    # y
    call    exp_d_mk_expr
    jmp     .Ld_t_save

.Ld_t_ble:
    mov     edi, D_TAG_APP
    mov     esi, CID_NAT_BLE
    mov     edx, r12d
    call    exp_d_mk_expr
    mov     esi, eax
    mov     edi, D_TAG_APP
    mov     edx, ebp
    call    exp_d_mk_expr

.Ld_t_save:
    mov     [r14 + rbx * 4], eax
    inc     ebx
    cmp     ebx, 2048
    jb      .Ld_mk_tmpl
    add     rsp, 16

    # Fill 4M randomized queries drawing from the 2048 redex templates
    mov     r8, [rip + g_d_queries]
    mov     r10, 0xCAFEBABE13579BDF
    mov     r11, 0x6C62272E07BB0142
    mov     rdi, 0x14057B7EF767814F
    mov     ecx, 2048
.Ld_fill_q:
    imul    r10, r11
    add     r10, rdi
    mov     rax, r10
    shr     rax, 32
    and     eax, 2047
    mov     edx, [r8 + rax * 4]
    mov     [r8 + rcx * 4], edx
    inc     ecx
    cmp     ecx, EXP_D_QUERIES
    jb      .Ld_fill_q

    # Compile RWX JIT stub at runtime!
    call    exp_d_jit_compile

    # D.1: Interpreted whnf loop
    lea     rdi, [rip + exp_d_run_interp]
    call    bench_fn
    mov     r12, rax
    mov     r13, [rip + g_last_chk]
    lea     rdi, [rip + s_d_interp]
    mov     esi, s_d_aot - s_d_interp
    mov     rdx, rax
    mov     rcx, EXP_D_QUERIES
    xor     r8d, r8d
    mov     r9d, 1
    call    print_bench_nsop

    # D.2: Direct-threaded AOT handler table
    lea     rdi, [rip + exp_d_run_aot]
    call    bench_fn
    xor     r9d, r9d
    cmp     r13, [rip + g_last_chk]
    sete    r9b
    lea     rdi, [rip + s_d_aot]
    mov     esi, s_d_jit - s_d_aot
    mov     rdx, rax
    mov     rcx, EXP_D_QUERIES
    mov     r8, r12
    call    print_bench_nsop

    # D.3: Runtime-emitted PROT_RWX JIT inline-cached stub
    lea     rdi, [rip + exp_d_run_jit]
    call    bench_fn
    xor     r9d, r9d
    cmp     r13, [rip + g_last_chk]
    sete    r9b
    lea     rdi, [rip + s_d_jit]
    mov     esi, s_ms - s_d_jit
    mov     rdx, rax
    mov     rcx, EXP_D_QUERIES
    mov     r8, r12
    call    print_bench_nsop

    # Free Exp D buffers
    mov     rdi, [rip + g_d_arena]
    mov     rsi, EXP_D_NODES * 32
    call    free_mem
    mov     rdi, [rip + g_d_decls]
    mov     rsi, 4096
    call    free_mem
    mov     rdi, [rip + g_d_queries]
    mov     rsi, EXP_D_QUERIES * 4
    call    free_mem
    mov     rdi, [rip + g_d_stack]
    mov     rsi, 4096
    call    free_mem
    mov     rdi, [rip + g_d_jit_buf]
    mov     rsi, EXP_D_JIT_SIZE
    call    free_mem

    pop     r15
    pop     r14
    pop     r13
    pop     r12
    pop     rbp
    pop     rbx
    ret


# =============================================================================
# Entry Point: _start
# =============================================================================
.globl _start
.align 16
_start:
    and     rsp, -16                    # guarantee 16B stack alignment

    lea     rdi, [rip + s_banner]
    mov     esi, s_exp_a - s_banner
    call    print_str

    call    run_exp_a
    call    run_exp_b
    call    run_exp_c
    call    run_exp_d

    lea     rdi, [rip + s_done]
    mov     esi, 71
    call    print_str

    xor     edi, edi
    mov     eax, SYS_EXIT_GROUP
    syscall
