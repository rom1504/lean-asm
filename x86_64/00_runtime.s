.intel_syntax noprefix

# =============================================================================
# 00_runtime.s — Linux x86_64 Syscalls, 2 GiB mmap Arena, Canaries,
#                Bump Allocators, Local Context, Streaming _start & Timing
# =============================================================================

.equ SYS_READ,          0
.equ SYS_WRITE,         1
.equ SYS_FSTAT,         5
.equ SYS_MMAP,          9
.equ SYS_MADVISE,       28
.equ SYS_FORK,          57
.equ SYS_WAIT4,         61
.equ SYS_CLOCK_GETTIME, 228
.equ SYS_EXIT_GROUP,    231

.equ CLOCK_MONOTONIC,   1
.equ PROT_RW,           3
.equ MADV_NOHUGEPAGE,   15
.equ LCTX_GEN_TABLE,    0x39C00000
.equ MAP_PRIV_ANON_NR,  0x4022      # MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE
.equ MAP_SHARED_ANON,   0x21        # MAP_SHARED | MAP_ANONYMOUS
.equ ARENA_SIZE,        0x100000000 # 4 GiB virtual reservation (demand-paged)
.equ PAR_SHM_SIZE,      0x00201000  # 4 KiB header + 2 MiB deferred decl_ids (524,288)
.equ P1_MIN_FILE_SIZE,  0x01000000  # 16 MiB threshold for parallel SSE2 Phase 1

.equ STREAM_BUF_OFF,    0x42000000
.equ STREAM_BUF_CAP,    0x01FFFFC0  # ~32 MiB max single line (64B guard slack)
.equ READ_CHUNK_SIZE,   262144      # 256 KiB

.section .bss
.align 8

.globl g_arena_base, g_par_shm, g_stdin_size, g_expr_cold
g_arena_base:       .quad 0
g_par_shm:          .quad 0
g_stdin_size:       .quad 0
g_expr_cold:        .quad 0
g_start_ts:         .quad 0, 0      # tv_sec, tv_nsec
g_end_ts:           .quad 0, 0
.globl g_p1_aux_base, g_p1_nonapp_cnt
g_p1_aux_base:      .quad 0
g_p1_nonapp_cnt:    .long 0

.align 4
.globl g_str_ptr, g_name_cnt, g_level_cnt, g_expr_cnt
.globl g_aux_ptr, g_decl_cnt, g_lctx_sp, g_lctx_gen, g_lctx_next_id, g_lctx_reclaim_gen
.globl g_sp_a, g_sp_b, g_cache_epoch, g_trans_epoch, g_decl_mark, g_inst1_epoch, g_quot_init
.globl g_trans_app_epoch, g_trans_expr_epoch, g_trans_app_cnt, g_trans_expr_cnt
.globl g_trans_app_mask, g_trans_app_shift, g_trans_expr_mask
.globl g_name_ht_mask, g_level_ht_mask, g_expr_ht_mask, g_env_ht_mask
.globl g_decl_checked
.globl g_num_jobs, g_par_base_expr_cnt, g_par_base_aux_ptr, g_par_decl_epoch, g_p1_direct, g_p1_app_cnt, g_par_n2d_ready

g_str_ptr:          .long 0
g_name_cnt:         .long 0
g_level_cnt:        .long 0
g_expr_cnt:         .long 0
g_aux_ptr:          .long 0
g_decl_cnt:         .long 0
g_lctx_sp:          .long 0
g_lctx_gen:         .long 0
g_lctx_next_id:     .long 0
g_lctx_reclaim_gen: .long 0
g_sp_a:             .long 0
g_sp_b:             .long 0
g_cache_epoch:      .long 0
g_trans_epoch:      .long 0
g_decl_mark:        .long 0
g_inst1_epoch:      .long 0
g_quot_init:        .long 0
g_trans_app_epoch:  .long 0
g_trans_expr_epoch: .long 0
g_trans_app_cnt:    .long 0
g_trans_expr_cnt:   .long 0
g_trans_app_mask:   .long 0
g_trans_app_shift:  .long 0
g_trans_expr_mask:  .long 0
g_name_ht_mask:     .long 0
g_level_ht_mask:    .long 0
g_expr_ht_mask:     .long 0
g_env_ht_mask:      .long 0
g_decl_checked:     .long 0
g_num_jobs:         .long 0
g_par_base_expr_cnt:.long 0
g_par_base_aux_ptr: .long 0
g_par_decl_epoch:   .long 0
g_p1_direct:        .long 0
g_p1_app_cnt:       .long 0
g_par_n2d_ready:    .long 0
g_child_pids:       .space 64       # up to 16 worker PIDs

# Well-known cached NameIds (populated by kernel_init)
.globl g_name_Nat, g_name_Nat_zero, g_name_Nat_succ
.globl g_name_Nat_add, g_name_Nat_sub, g_name_Nat_mul
.globl g_name_Nat_div, g_name_Nat_mod, g_name_Nat_pow, g_name_Nat_gcd
.globl g_name_Nat_beq, g_name_Nat_ble
.globl g_name_Nat_land, g_name_Nat_lor, g_name_Nat_xor
.globl g_name_Nat_shiftLeft, g_name_Nat_shiftRight
.globl g_name_Bool, g_name_Bool_true, g_name_Bool_false
.globl g_name_String, g_name_String_ofList, g_name_String_mk, g_aux_lvl0
.globl g_name_Char, g_name_Char_ofNat
.globl g_name_List, g_name_List_nil, g_name_List_cons, g_name_List_rec_id
.globl g_name_Quot, g_name_Quot_mk, g_name_Quot_lift, g_name_Quot_ind
.globl g_name_Eq, g_name_Eq_refl, g_name_Eq_rec, g_name_Eq_ndrec, g_name_rec
.globl g_name_Prod, g_name_Prod_mk, g_name_Prod_fst, g_name_Prod_snd
.globl g_hot_const_handler
.globl g_name_Eq, g_name_rec

g_name_Nat:             .long 0
g_name_Nat_zero:        .long 0
g_name_Nat_succ:        .long 0
g_name_Nat_add:         .long 0
g_name_Nat_sub:         .long 0
g_name_Nat_mul:         .long 0
g_name_Nat_div:         .long 0
g_name_Nat_mod:         .long 0
g_name_Nat_pow:         .long 0
g_name_Nat_gcd:         .long 0
g_name_Nat_beq:         .long 0
g_name_Nat_ble:         .long 0
g_name_Nat_land:        .long 0
g_name_Nat_lor:         .long 0
g_name_Nat_xor:         .long 0
g_name_Nat_shiftLeft:   .long 0
g_name_Nat_shiftRight:  .long 0
g_name_Bool:            .long 0
g_name_Bool_true:       .long 0
g_name_Bool_false:      .long 0
g_name_String:          .long 0
g_name_String_ofList:   .long 0
g_name_String_mk:       .long 0
g_aux_lvl0:             .long 0
g_name_Char:            .long 0
g_name_Char_ofNat:      .long 0
g_name_List:            .long 0
g_name_List_nil:        .long 0
g_name_List_cons:       .long 0
g_name_List_rec_id:     .long 0
g_name_Quot:            .long 0
g_name_Quot_mk:         .long 0
g_name_Quot_lift:       .long 0
g_name_Quot_ind:        .long 0
g_name_Eq:              .long 0
g_name_Eq_refl:         .long 0
g_name_Eq_rec:          .long 0
g_name_Eq_ndrec:        .long 0
g_name_rec:             .long 0
g_name_Prod:            .long 0
g_name_Prod_mk:         .long 0
g_name_Prod_fst:        .long 0
g_name_Prod_snd:        .long 0

.align 8
g_hot_const_handler:    .space 512      # 64 x u64 AOT direct-threaded hot reduction handlers

g_fmt_buf:          .space 128
g_rev_buf:          .space 32

.section .rodata
s_Nat:          .ascii "Nat"
s_zero:         .ascii "zero"
s_succ:         .ascii "succ"
s_add:          .ascii "add"
s_sub:          .ascii "sub"
s_mul:          .ascii "mul"
s_div:          .ascii "div"
s_mod:          .ascii "mod"
s_pow:          .ascii "pow"
s_gcd:          .ascii "gcd"
s_beq:          .ascii "beq"
s_ble:          .ascii "ble"
s_land:         .ascii "land"
s_lor:          .ascii "lor"
s_xor:          .ascii "xor"
s_shiftLeft:    .ascii "shiftLeft"
s_shiftRight:   .ascii "shiftRight"
s_Bool:         .ascii "Bool"
s_true:         .ascii "true"
s_false:        .ascii "false"
s_String:       .ascii "String"
s_ofList:       .ascii "ofList"
s_Char:         .ascii "Char"
s_ofNat:        .ascii "ofNat"
s_List:         .ascii "List"
s_nil:          .ascii "nil"
s_cons:         .ascii "cons"
s_Quot:         .ascii "Quot"
s_mk:           .ascii "mk"
s_lift:         .ascii "lift"
s_ind:          .ascii "ind"
s_Eq:           .ascii "Eq"
s_refl:         .ascii "refl"
s_ndrec:        .ascii "ndrec"
s_rec:          .ascii "rec"
s_Prod:         .ascii "Prod"
s_fst:          .ascii "fst"
s_snd:          .ascii "snd"

.align 4
canary_offsets:
    .long 0x0000FFFC
    .long 0x04FFFFFC
    .long 0x05FFFFFC
    .long 0x067FFFFC
    .long 0x327FFFFC
    .long 0x347FFFFC
    .long 0x34FFFFFC
    .long 0x38FFFFFC
    .long 0x39FFFFFC
    .long 0x3AFFFFFC
    .long 0x3BFFFFFC
    .long 0x41FFFFFC
    .long 0x53FFFFFC
    .long 0x5BFFFFFC
    .long 0x6BFFFFFC
    .long 0x7BFFFFFC
    .long 0x7DFFFFFC
    .long 0x7EFFFFFC
    .long 0x7F7FFFFC
.equ NUM_CANARIES, 19

.align 16
.Lc_rt_nl:
    .fill 16, 1, 10

.section .text

# -----------------------------------------------------------------------------
# set_error(edi=code, esi=a, edx=b)
# Records the first error if none is currently set (or overwrites if code == 0).
# -----------------------------------------------------------------------------
.globl set_error
set_error:
    mov     eax, [r15]
    test    eax, eax
    jz      .Lse_write
    test    edi, edi
    jnz     .Lse_done
.Lse_write:
    mov     [r15], edi
    mov     [r15 + 4], esi
    mov     [r15 + 8], edx
.Lse_done:
    ret

.globl get_error
get_error:
    mov     eax, [r15]
    ret

# -----------------------------------------------------------------------------
# write_canaries() / check_canaries() -> eax (1=ok, 0=corrupted)
# -----------------------------------------------------------------------------
.globl write_canaries
write_canaries:
    lea     rsi, [rip + canary_offsets]
    mov     ecx, NUM_CANARIES
.Lwc_loop:
    mov     eax, [rsi]
    mov     dword ptr [r15 + rax], 0xDEADBEEF
    add     rsi, 4
    dec     ecx
    jnz     .Lwc_loop
    ret

.globl check_canaries
check_canaries:
    lea     rsi, [rip + canary_offsets]
    mov     ecx, NUM_CANARIES
.Lcc_loop:
    mov     eax, [rsi]
    cmp     dword ptr [r15 + rax], 0xDEADBEEF
    jne     .Lcc_fail
    add     rsi, 4
    dec     ecx
    jnz     .Lcc_loop
    mov     eax, 1
    ret
.Lcc_fail:
    xor     eax, eax
    ret

# -----------------------------------------------------------------------------
# bump_cache_epoch()
# -----------------------------------------------------------------------------
.globl bump_cache_epoch
bump_cache_epoch:
    inc     dword ptr [rip + g_cache_epoch]
    inc     dword ptr [rip + g_trans_epoch]
    ret

# -----------------------------------------------------------------------------
# aux_alloc(edi=count_u32) -> eax (byte offset in arena, 0 on OOM)
# -----------------------------------------------------------------------------
.globl aux_alloc
aux_alloc:
    mov     eax, [rip + g_aux_ptr]
    mov     ecx, edi
    shl     ecx, 2
    lea     edx, [rax + rcx]
    cmp     edx, 0x5BFFFFF0
    ja      .Laa_oom
    mov     [rip + g_aux_ptr], edx
    ret
.Laa_oom:
    mov     esi, eax
    mov     edx, edi
    mov     edi, 1
    call    set_error
    xor     eax, eax
    ret

# -----------------------------------------------------------------------------
# str_intern(rdi=src_ptr_64, esi=len) -> eax (u32 byte offset in String Arena)
# Layout: [u32 len][utf8 bytes...] padded to 4B alignment
# -----------------------------------------------------------------------------
.globl str_intern
str_intern:
    mov     eax, [rip + g_str_ptr]
    mov     ecx, esi
    add     ecx, 7
    and     ecx, -4                     # 4 + align4(len)
    lea     edx, [rax + rcx]
    cmp     edx, 0x04FFFFF0
    ja      .Lsi_oom
    mov     [rip + g_str_ptr], edx
    # Write length
    mov     [r15 + rax], esi
    # Copy esi bytes from rdi -> r15 + rax + 4
    test    esi, esi
    jz      .Lsi_done
    lea     r8, [r15 + rax + 4]
    xor     r9d, r9d
.Lsi_copy:
    movzx   edx, byte ptr [rdi + r9]
    mov     [r8 + r9], dl
    inc     r9d
    cmp     r9d, esi
    jb      .Lsi_copy
.Lsi_done:
    ret
.Lsi_oom:
    mov     edx, esi
    mov     esi, eax
    mov     edi, 1
    call    set_error
    xor     eax, eax
    ret

# -----------------------------------------------------------------------------
# str_eq_arena(edi=off1, esi=off2) -> eax (1 if equal, 0 otherwise)
# -----------------------------------------------------------------------------
.globl str_eq_arena
str_eq_arena:
    cmp     edi, esi
    je      .Lseq_true
    mov     eax, edi
    mov     ecx, esi
    mov     edx, [r15 + rax]            # len1
    cmp     edx, [r15 + rcx]            # len2
    jne     .Lseq_false
    test    edx, edx
    jz      .Lseq_true
    lea     r8, [r15 + rax + 4]
    lea     r9, [r15 + rcx + 4]
    xor     r10d, r10d
.Lseq_loop:
    movzx   eax, byte ptr [r8 + r10]
    cmp     al, [r9 + r10]
    jne     .Lseq_false
    inc     r10d
    cmp     r10d, edx
    jb      .Lseq_loop
.Lseq_true:
    mov     eax, 1
    ret
.Lseq_false:
    xor     eax, eax
    ret

# -----------------------------------------------------------------------------
# lctx_push(edi=name, esi=type, edx=val, ecx=binfo) -> eax (fvar_id >= 1)
# Local Context entry at r15 + 0x39000000 + (fvar_id << 4):
#   +0 type, +4 val, +8 name, +12 binfo
# Per-depth generation table at r15 + LCTX_GEN_TABLE (0x39C00000) + (id << 2).
# Reuses lctx_gen[id] when (type, val) is identical and lctx[1..id-1] & reclaim
# epoch are unchanged!
# -----------------------------------------------------------------------------
.globl lctx_push
lctx_push:
    mov     eax, [rip + g_lctx_sp]
    inc     eax
    cmp     eax, 786430
    jae     .Llp_oom
    mov     [rip + g_lctx_sp], eax
    mov     r8d, eax
    shl     r8d, 4
    add     r8d, 0x39000000
    mov     r9d, [r15 + rax * 4 + LCTX_GEN_TABLE]       # old_gen
    cmp     r9d, [rip + g_lctx_reclaim_gen]
    jbe     .Llp_new_gen
    cmp     r9d, [r15 + rax * 4 + LCTX_GEN_TABLE - 4]   # old_gen > par_gen?
    jbe     .Llp_new_gen
    cmp     [r15 + r8], esi                             # same type?
    jne     .Llp_new_gen
    cmp     [r15 + r8 + 4], edx                         # same val?
    jne     .Llp_new_gen
    mov     [r15 + r8 + 8], edi                         # name
    mov     [r15 + r8 + 12], ecx                        # binfo
    mov     [rip + g_lctx_gen], r9d
    ret
.Llp_new_gen:
    mov     [r15 + r8], esi                             # type
    mov     [r15 + r8 + 4], edx                         # val
    mov     [r15 + r8 + 8], edi                         # name
    mov     [r15 + r8 + 12], ecx                        # binfo
    mov     r9d, [rip + g_lctx_next_id]
    inc     r9d
    mov     [rip + g_lctx_next_id], r9d
    mov     [rip + g_lctx_gen], r9d
    mov     [r15 + rax * 4 + LCTX_GEN_TABLE], r9d
    ret
.Llp_oom:
    mov     esi, eax
    xor     edx, edx
    mov     edi, 13
    call    set_error
    xor     eax, eax
    ret

.globl lctx_restore
lctx_restore:
    mov     [rip + g_lctx_sp], edi
    mov     ecx, [r15 + rdi * 4 + LCTX_GEN_TABLE]
    mov     [rip + g_lctx_gen], ecx
    ret

.globl lctx_pop
lctx_pop:
    mov     eax, [rip + g_lctx_sp]
    test    eax, eax
    jz      .Llpop_done
    dec     eax
    mov     [rip + g_lctx_sp], eax
    mov     ecx, [r15 + rax * 4 + LCTX_GEN_TABLE]
    mov     [rip + g_lctx_gen], ecx
.Llpop_done:
    ret

# -----------------------------------------------------------------------------
# ctx_for(edi=e) -> eax (exact per-expr lctx_gen key via max_fvar, 0 if closed)
# Preserves r8-r11? Clobbers eax, ecx, edx only!
# -----------------------------------------------------------------------------
.globl ctx_for
ctx_for:
    mov     ecx, [rip + g_lctx_sp]
    test    ecx, ecx
    jz      .Lcf_zero
    mov     eax, edi
    shl     rax, 4
    movzx   edx, byte ptr [r15 + rax + 0x06800000 + 3]  # small_max_fvar (0..254, 255=Cold)
    test    edx, edx
    jz      .Lcf_zero
    cmp     edx, 255
    je      .Lcf_cold
.Lcf_have:
    cmp     edx, ecx
    ja      .Lcf_cur
    mov     eax, [r15 + rdx * 4 + LCTX_GEN_TABLE]
    ret
.Lcf_cold:
    mov     rdx, [rip + g_expr_cold]
    mov     edx, [rdx + rax + 8]
    shr     edx, 2
    jmp     .Lcf_have
.Lcf_cur:
    mov     eax, [rip + g_lctx_gen]
    ret
.Lcf_zero:
    xor     eax, eax
    ret

# -----------------------------------------------------------------------------
# ctx_for2(edi=e1, esi=e2) -> eax (exact per-pair lctx_gen key, 0 if both closed)
# Clobbers eax, ecx, edx only!
# -----------------------------------------------------------------------------
.globl ctx_for2
ctx_for2:
    mov     ecx, [rip + g_lctx_sp]
    test    ecx, ecx
    jz      .Lcf2_zero
    mov     eax, edi
    shl     rax, 4
    movzx   edx, byte ptr [r15 + rax + 0x06800000 + 3]
    mov     eax, esi
    shl     rax, 4
    movzx   eax, byte ptr [r15 + rax + 0x06800000 + 3]
    cmp     edx, eax
    cmovb   edx, eax
    test    edx, edx
    jz      .Lcf2_zero
    cmp     edx, 255
    je      .Lcf2_cold
.Lcf2_have:
    cmp     edx, ecx
    ja      .Lcf2_cur
    mov     eax, [r15 + rdx * 4 + LCTX_GEN_TABLE]
    ret
.Lcf2_cold:
    mov     eax, edi
    shl     rax, 4
    add     rax, [rip + g_expr_cold]
    mov     edx, [rax + 8]
    mov     eax, esi
    shl     rax, 4
    add     rax, [rip + g_expr_cold]
    mov     eax, [rax + 8]
    cmp     edx, eax
    cmovb   edx, eax
    shr     edx, 2
    jmp     .Lcf2_have
.Lcf2_cur:
    mov     eax, [rip + g_lctx_gen]
    ret
.Lcf2_zero:
    xor     eax, eax
    ret

# -----------------------------------------------------------------------------
# Helper: intern_name_lit(edi=parent, rsi=lit_ptr, edx=len) -> eax (NameId)
# -----------------------------------------------------------------------------
intern_name_lit:
    push    rbx
    mov     ebx, edi                    # parent
    mov     rdi, rsi                    # src_ptr
    mov     esi, edx                    # len
    call    str_intern
    mov     edi, ebx                    # parent
    mov     esi, eax                    # str_off
    call    name_mk_str
    pop     rbx
    ret

# Helper: presize_mask(rdi=target_slots, esi=min_mask, edx=max_mask) -> eax (mask)
presize_mask:
    mov     eax, esi
.Lpm_lp:
    cmp     eax, edx
    jae     .Lpm_done
    lea     rcx, [rax + 1]
    cmp     rcx, rdi
    jae     .Lpm_done
    lea     eax, [eax * 2 + 1]
    jmp     .Lpm_lp
.Lpm_done:
    ret

# -----------------------------------------------------------------------------
# kernel_init()
# Initializes globals, Name.anonymous (0), Level.zero (0), canaries, and
# pre-interns well-known kernel names (Nat.*, Bool.*, String.*, Quot.*, Eq).
# -----------------------------------------------------------------------------
.globl kernel_init
kernel_init:
    push    rbx
    # Clear error & stats (0x0000..0x003F)
    xor     eax, eax
    mov     [r15], rax
    mov     [r15 + 8], rax
    mov     [r15 + 16], rax
    mov     [r15 + 24], rax
    mov     [r15 + 32], rax
    mov     [r15 + 40], rax
    mov     [r15 + 48], rax
    mov     [r15 + 56], rax

    # Reset globals
    mov     dword ptr [rip + g_str_ptr],       0x00010000
    mov     dword ptr [rip + g_name_cnt],      1
    mov     dword ptr [rip + g_level_cnt],     1
    mov     dword ptr [rip + g_expr_cnt],      1
    mov     dword ptr [rip + g_aux_ptr],       0x54000000
    mov     dword ptr [rip + g_decl_cnt],      1
    mov     dword ptr [rip + g_lctx_sp],       0
    mov     dword ptr [rip + g_lctx_gen],      1
    mov     dword ptr [rip + g_lctx_next_id],  1
    mov     dword ptr [rip + g_lctx_reclaim_gen], 1
    mov     dword ptr [r15 + LCTX_GEN_TABLE],  0
    mov     dword ptr [rip + g_sp_a],          0x3A000000
    mov     dword ptr [rip + g_sp_b],          0x3B000000
    mov     dword ptr [rip + g_cache_epoch],   1
    mov     dword ptr [rip + g_trans_epoch],   1
    mov     dword ptr [rip + g_decl_mark],     0xFFFFFFFF
    mov     dword ptr [rip + g_inst1_epoch],   0x40000001
    mov     dword ptr [rip + g_quot_init],     0
    mov     dword ptr [rip + g_trans_app_epoch],  1
    mov     dword ptr [rip + g_trans_expr_epoch], 1
    mov     dword ptr [rip + g_trans_app_cnt],    0
    mov     dword ptr [rip + g_trans_expr_cnt],   0
    mov     dword ptr [rip + g_trans_app_mask],   0x3FFF
    mov     dword ptr [rip + g_trans_app_shift],  50
    mov     dword ptr [rip + g_trans_expr_mask],  0x1FFF
    mov     dword ptr [rip + g_name_ht_mask],  0xFFFF
    mov     dword ptr [rip + g_level_ht_mask], 0xFFFF
    mov     dword ptr [rip + g_expr_ht_mask],  0x3FFFF
    mov     dword ptr [rip + g_env_ht_mask],   0xFFFF

    # Pre-size EXPR_HT / NAME_HT / ENV_HT from stdin file size (>= 1 MiB) to eliminate
    # all Phase 1 hash-table rehashes (arenas are already zero-initialized by mmap).
    mov     rax, [rip + g_stdin_size]
    cmp     rax, 1048576
    jb      .Lki_presize_done
    # EXPR_HT: target_slots = file_size / 20, clamped to [0x3FFFF, 0x3FFFFFF]
    xor     edx, edx
    mov     rcx, 20
    div     rcx
    mov     rdi, rax
    mov     esi, 0x3FFFF
    mov     edx, 0x3FFFFFF
    call    presize_mask
    mov     [rip + g_expr_ht_mask], eax
    # NAME_HT: target_slots = file_size / 200, clamped to [0xFFFF, 0x7FFFFF]
    mov     rax, [rip + g_stdin_size]
    xor     edx, edx
    mov     rcx, 200
    div     rcx
    mov     rdi, rax
    mov     esi, 0xFFFF
    mov     edx, 0x7FFFFF
    call    presize_mask
    mov     [rip + g_name_ht_mask], eax
    # ENV_HT: target_slots = file_size / 1500, clamped to [0xFFFF, 0x1FFFFF]
    mov     rax, [rip + g_stdin_size]
    xor     edx, edx
    mov     rcx, 1500
    div     rcx
    mov     rdi, rax
    mov     esi, 0xFFFF
    mov     edx, 0x1FFFFF
    call    presize_mask
    mov     [rip + g_env_ht_mask], eax
.Lki_presize_done:
    mov     dword ptr [rip + g_decl_checked],  0
    mov     dword ptr [rip + g_par_base_expr_cnt], 0
    mov     dword ptr [rip + g_par_base_aux_ptr],  0
    mov     dword ptr [rip + g_par_decl_epoch],    0xC0000001
    mov     dword ptr [rip + g_p1_direct],         0
    mov     rax, 0x80000000
    add     rax, r15
    mov     [rip + g_expr_cold], rax

    # Initialize Name.anonymous at NameId=0 (0x78000000)
    mov     eax, 0x78000000
    mov     dword ptr [r15 + rax],      0
    mov     dword ptr [r15 + rax + 4],  0
    mov     dword ptr [r15 + rax + 8],  0
    mov     dword ptr [r15 + rax + 12], 0x811C9DC5

    # Initialize Level.zero at LevelId=0 (0x05000000) & LEVEL_NORM[0] (0x7F000000)
    mov     eax, 0x05000000
    mov     dword ptr [r15 + rax],      0
    mov     dword ptr [r15 + rax + 4],  0
    mov     dword ptr [r15 + rax + 8],  0
    mov     dword ptr [r15 + rax + 12], 0x9E3779B9
    mov     qword ptr [r15 + 0x7F000000], 0

    call    write_canaries

    # Pre-intern well-known names
    xor     edi, edi
    lea     rsi, [rip + s_Nat]
    mov     edx, 3
    call    intern_name_lit
    mov     [rip + g_name_Nat], eax
    mov     ebx, eax

    mov     edi, ebx
    lea     rsi, [rip + s_zero]
    mov     edx, 4
    call    intern_name_lit
    mov     [rip + g_name_Nat_zero], eax

    mov     edi, ebx
    lea     rsi, [rip + s_succ]
    mov     edx, 4
    call    intern_name_lit
    mov     [rip + g_name_Nat_succ], eax

    mov     edi, ebx
    lea     rsi, [rip + s_add]
    mov     edx, 3
    call    intern_name_lit
    mov     [rip + g_name_Nat_add], eax

    mov     edi, ebx
    lea     rsi, [rip + s_sub]
    mov     edx, 3
    call    intern_name_lit
    mov     [rip + g_name_Nat_sub], eax

    mov     edi, ebx
    lea     rsi, [rip + s_mul]
    mov     edx, 3
    call    intern_name_lit
    mov     [rip + g_name_Nat_mul], eax

    mov     edi, ebx
    lea     rsi, [rip + s_div]
    mov     edx, 3
    call    intern_name_lit
    mov     [rip + g_name_Nat_div], eax

    mov     edi, ebx
    lea     rsi, [rip + s_mod]
    mov     edx, 3
    call    intern_name_lit
    mov     [rip + g_name_Nat_mod], eax

    mov     edi, ebx
    lea     rsi, [rip + s_pow]
    mov     edx, 3
    call    intern_name_lit
    mov     [rip + g_name_Nat_pow], eax

    mov     edi, ebx
    lea     rsi, [rip + s_gcd]
    mov     edx, 3
    call    intern_name_lit
    mov     [rip + g_name_Nat_gcd], eax

    mov     edi, ebx
    lea     rsi, [rip + s_beq]
    mov     edx, 3
    call    intern_name_lit
    mov     [rip + g_name_Nat_beq], eax

    mov     edi, ebx
    lea     rsi, [rip + s_ble]
    mov     edx, 3
    call    intern_name_lit
    mov     [rip + g_name_Nat_ble], eax

    mov     edi, ebx
    lea     rsi, [rip + s_land]
    mov     edx, 4
    call    intern_name_lit
    mov     [rip + g_name_Nat_land], eax

    mov     edi, ebx
    lea     rsi, [rip + s_lor]
    mov     edx, 3
    call    intern_name_lit
    mov     [rip + g_name_Nat_lor], eax

    mov     edi, ebx
    lea     rsi, [rip + s_xor]
    mov     edx, 3
    call    intern_name_lit
    mov     [rip + g_name_Nat_xor], eax

    mov     edi, ebx
    lea     rsi, [rip + s_shiftLeft]
    mov     edx, 9
    call    intern_name_lit
    mov     [rip + g_name_Nat_shiftLeft], eax

    mov     edi, ebx
    lea     rsi, [rip + s_shiftRight]
    mov     edx, 10
    call    intern_name_lit
    mov     [rip + g_name_Nat_shiftRight], eax

    # Bool, Bool.true, Bool.false
    xor     edi, edi
    lea     rsi, [rip + s_Bool]
    mov     edx, 4
    call    intern_name_lit
    mov     [rip + g_name_Bool], eax
    mov     ebx, eax

    mov     edi, ebx
    lea     rsi, [rip + s_true]
    mov     edx, 4
    call    intern_name_lit
    mov     [rip + g_name_Bool_true], eax

    mov     edi, ebx
    lea     rsi, [rip + s_false]
    mov     edx, 5
    call    intern_name_lit
    mov     [rip + g_name_Bool_false], eax

    # String, String.ofList, String.mk
    xor     edi, edi
    lea     rsi, [rip + s_String]
    mov     edx, 6
    call    intern_name_lit
    mov     [rip + g_name_String], eax
    mov     ebx, eax

    mov     edi, ebx
    lea     rsi, [rip + s_ofList]
    mov     edx, 6
    call    intern_name_lit
    mov     [rip + g_name_String_ofList], eax

    mov     edi, ebx
    lea     rsi, [rip + s_mk]
    mov     edx, 2
    call    intern_name_lit
    mov     [rip + g_name_String_mk], eax

    mov     dword ptr [rip + g_aux_lvl0], 0

    # Char, Char.ofNat
    xor     edi, edi
    lea     rsi, [rip + s_Char]
    mov     edx, 4
    call    intern_name_lit
    mov     [rip + g_name_Char], eax
    mov     ebx, eax

    mov     edi, ebx
    lea     rsi, [rip + s_ofNat]
    mov     edx, 5
    call    intern_name_lit
    mov     [rip + g_name_Char_ofNat], eax

    # List, List.nil, List.cons
    xor     edi, edi
    lea     rsi, [rip + s_List]
    mov     edx, 4
    call    intern_name_lit
    mov     [rip + g_name_List], eax
    mov     ebx, eax

    mov     edi, ebx
    lea     rsi, [rip + s_nil]
    mov     edx, 3
    call    intern_name_lit
    mov     [rip + g_name_List_nil], eax

    mov     edi, ebx
    lea     rsi, [rip + s_cons]
    mov     edx, 4
    call    intern_name_lit
    mov     [rip + g_name_List_cons], eax

    mov     edi, ebx
    lea     rsi, [rip + s_rec]
    mov     edx, 3
    call    intern_name_lit
    mov     [rip + g_name_List_rec_id], eax

    # Quot, Quot.mk, Quot.lift, Quot.ind
    xor     edi, edi
    lea     rsi, [rip + s_Quot]
    mov     edx, 4
    call    intern_name_lit
    mov     [rip + g_name_Quot], eax
    mov     ebx, eax

    mov     edi, ebx
    lea     rsi, [rip + s_mk]
    mov     edx, 2
    call    intern_name_lit
    mov     [rip + g_name_Quot_mk], eax

    mov     edi, ebx
    lea     rsi, [rip + s_lift]
    mov     edx, 4
    call    intern_name_lit
    mov     [rip + g_name_Quot_lift], eax

    mov     edi, ebx
    lea     rsi, [rip + s_ind]
    mov     edx, 3
    call    intern_name_lit
    mov     [rip + g_name_Quot_ind], eax

    # Zero AOT hot reduction handler table (64 x 8B)
    lea     rdi, [rip + g_hot_const_handler]
    xor     eax, eax
    mov     ecx, 64
    rep     stosq

    # Eq, Eq.refl, Eq.rec, Eq.ndrec, rec
    xor     edi, edi
    lea     rsi, [rip + s_Eq]
    mov     edx, 2
    call    intern_name_lit
    mov     [rip + g_name_Eq], eax
    mov     ebx, eax

    mov     edi, ebx
    lea     rsi, [rip + s_refl]
    mov     edx, 4
    call    intern_name_lit
    mov     [rip + g_name_Eq_refl], eax

    mov     edi, ebx
    lea     rsi, [rip + s_rec]
    mov     edx, 3
    call    intern_name_lit
    mov     [rip + g_name_Eq_rec], eax

    mov     edi, ebx
    lea     rsi, [rip + s_ndrec]
    mov     edx, 5
    call    intern_name_lit
    mov     [rip + g_name_Eq_ndrec], eax

    xor     edi, edi
    lea     rsi, [rip + s_rec]
    mov     edx, 3
    call    intern_name_lit
    mov     [rip + g_name_rec], eax

    # Prod, Prod.mk, Prod.fst, Prod.snd
    xor     edi, edi
    lea     rsi, [rip + s_Prod]
    mov     edx, 4
    call    intern_name_lit
    mov     [rip + g_name_Prod], eax
    mov     ebx, eax

    mov     edi, ebx
    lea     rsi, [rip + s_mk]
    mov     edx, 2
    call    intern_name_lit
    mov     [rip + g_name_Prod_mk], eax

    mov     edi, ebx
    lea     rsi, [rip + s_fst]
    mov     edx, 3
    call    intern_name_lit
    mov     [rip + g_name_Prod_fst], eax

    mov     edi, ebx
    lea     rsi, [rip + s_snd]
    mov     edx, 3
    call    intern_name_lit
    mov     [rip + g_name_Prod_snd], eax

    pop     rbx
    ret

# -----------------------------------------------------------------------------
# fmt_u64(rdi=val, rsi=dst_ptr) -> eax (bytes written)
# -----------------------------------------------------------------------------
.globl fmt_u64
fmt_u64:
    test    rdi, rdi
    jnz     .Lf_nonzero
    mov     byte ptr [rsi], '0'
    mov     eax, 1
    ret
.Lf_nonzero:
    lea     r8, [rip + g_rev_buf]
    xor     ecx, ecx
    mov     rax, rdi
    mov     r9, 10
.Lf_div:
    xor     edx, edx
    div     r9
    add     dl, '0'
    mov     [r8 + rcx], dl
    inc     ecx
    test    rax, rax
    jnz     .Lf_div
    # Reverse into rsi
    mov     eax, ecx
    xor     edx, edx
.Lf_rev:
    dec     ecx
    mov     r10b, [r8 + rcx]
    mov     [rsi + rdx], r10b
    inc     edx
    test    ecx, ecx
    jnz     .Lf_rev
    ret

# -----------------------------------------------------------------------------
# sys_write_all(edi=fd, rsi=ptr, rdx=len)
# -----------------------------------------------------------------------------
.globl sys_write_all
sys_write_all:
    push    rbx
    push    r12
    push    r13
    mov     ebx, edi
    mov     r12, rsi
    mov     r13, rdx
.Lwa_loop:
    test    r13, r13
    jz      .Lwa_done
    mov     eax, SYS_WRITE
    mov     edi, ebx
    mov     rsi, r12
    mov     rdx, r13
    syscall
    cmp     rax, 0
    jle     .Lwa_done
    add     r12, rax
    sub     r13, rax
    jmp     .Lwa_loop
.Lwa_done:
    pop     r13
    pop     r12
    pop     rbx
    ret

# -----------------------------------------------------------------------------
# rt_fail(edi=code) — prints "ERR <code>\n" to stderr (fd=2) and exits 1
# -----------------------------------------------------------------------------
.globl rt_fail
rt_fail:
    mov     r12d, edi
    lea     rsi, [rip + g_fmt_buf]
    mov     byte ptr [rsi],     'E'
    mov     byte ptr [rsi + 1], 'R'
    mov     byte ptr [rsi + 2], 'R'
    mov     byte ptr [rsi + 3], ' '
    mov     edi, r12d
    add     rsi, 4
    call    fmt_u64
    lea     rsi, [rip + g_fmt_buf]
    mov     byte ptr [rsi + rax + 4], 10
    lea     edx, [eax + 5]
    mov     edi, 2
    call    sys_write_all
    mov     eax, SYS_EXIT_GROUP
    mov     edi, 1
    syscall

# -----------------------------------------------------------------------------
# _start — Linux x86_64 ELF entry point
# -----------------------------------------------------------------------------
.globl _start
_start:
    # Default to 1 worker (-j 1)
    mov     dword ptr [rip + g_num_jobs], 1

    # Parse optional CLI flags (--no-jit, --jit-stats, -j N) before aligning rsp
    mov     rcx, [rsp]                  # argc
    lea     rsi, [rsp + 16]             # &argv[1]
    dec     rcx
.Lcli_loop:
    cmp     rcx, 0
    jle     .Lcli_done
    mov     rax, [rsi]                  # argv[i]
    test    rax, rax
    jz      .Lcli_next
    # Check "-j" (either "-j N" or "-jN")
    cmp     byte ptr [rax], '-'
    jne     .Lcli_chk_nojit
    cmp     byte ptr [rax + 1], 'j'
    jne     .Lcli_chk_nojit
    cmp     byte ptr [rax + 2], 0
    jne     .Lcli_j_attached
    cmp     rcx, 1
    jle     .Lcli_next
    add     rsi, 8
    dec     rcx
    mov     rdx, [rsi]
    test    rdx, rdx
    jz      .Lcli_next
    jmp     .Lcli_j_parse
.Lcli_j_attached:
    lea     rdx, [rax + 2]
.Lcli_j_parse:
    xor     r8d, r8d
.Lcli_j_dig:
    movzx   r9d, byte ptr [rdx]
    sub     r9d, '0'
    cmp     r9d, 9
    ja      .Lcli_j_done
    imul    r8d, r8d, 10
    add     r8d, r9d
    inc     rdx
    jmp     .Lcli_j_dig
.Lcli_j_done:
    cmp     r8d, 1
    jae     .Lcli_j_ge1
    mov     r8d, 1
.Lcli_j_ge1:
    cmp     r8d, 16
    jbe     .Lcli_j_le16
    mov     r8d, 16
.Lcli_j_le16:
    mov     [rip + g_num_jobs], r8d
    jmp     .Lcli_next
.Lcli_chk_nojit:
    # Check "--no-jit" ('-' '-' 'n' 'o' = 0x6F6E2D2D, '-' 'j' 'i' 't' = 0x74696A2D)
    cmp     dword ptr [rax], 0x6F6E2D2D
    jne     .Lcli_chk_stats
    cmp     dword ptr [rax + 4], 0x74696A2D
    jne     .Lcli_chk_stats
    mov     dword ptr [rip + g_jit_disabled], 1
    jmp     .Lcli_next
.Lcli_chk_stats:
    # Check "--jit-stats" ('-' '-' 'j' 'i' = 0x696A2D2D, 't' '-' 's' 't' = 0x74732D74)
    cmp     dword ptr [rax], 0x696A2D2D
    jne     .Lcli_next
    cmp     dword ptr [rax + 4], 0x74732D74
    jne     .Lcli_next
    mov     dword ptr [rip + g_jit_stats], 1
.Lcli_next:
    add     rsi, 8
    dec     rcx
    jmp     .Lcli_loop
.Lcli_done:
    and     rsp, -16                    # Ensure 16-byte stack alignment

    # 1. Record start timestamp
    mov     eax, SYS_CLOCK_GETTIME
    mov     edi, CLOCK_MONOTONIC
    lea     rsi, [rip + g_start_ts]
    syscall

    # 2. Allocate 2 GiB virtual arena via mmap
    mov     eax, SYS_MMAP
    xor     edi, edi                    # addr = NULL
    mov     rsi, ARENA_SIZE             # length = 2 GiB
    mov     edx, PROT_RW                # PROT_READ | PROT_WRITE
    mov     r10d, MAP_PRIV_ANON_NR      # MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE
    mov     r8, -1                      # fd = -1
    xor     r9d, r9d                    # offset = 0
    syscall
    cmp     rax, -4096
    jae     .Lstart_mmap_fail
    mov     r15, rax
    mov     [rip + g_arena_base], rax
    mov     rdx, 0x80000000
    add     rdx, rax
    mov     [rip + g_expr_cold], rdx

    # 2b. If -j N > 1, allocate shared work-queue page(s) via mmap(MAP_SHARED|MAP_ANONYMOUS)
    cmp     dword ptr [rip + g_num_jobs], 1
    jbe     .Lstart_no_shm
    mov     eax, SYS_MMAP
    xor     edi, edi
    mov     rsi, PAR_SHM_SIZE
    mov     edx, PROT_RW
    mov     r10d, MAP_SHARED_ANON
    mov     r8, -1
    xor     r9d, r9d
    syscall
    cmp     rax, -4096
    jae     .Lstart_mmap_fail
    mov     [rip + g_par_shm], rax
    # 2b2. Remap 256 MiB EXPR_HT (0x44000000..0x54000000) as MAP_SHARED|MAP_FIXED so
    #      parallel Phase 1 workers can build disjoint EXPR_HT shards in place!
    #      (Phase 2 is 100% read-only on EXPR_HT, so MAP_SHARED has zero COW/conflict.)
    mov     eax, SYS_MMAP
    lea     rdi, [r15 + 0x44000000]
    mov     rsi, 0x10000000             # 256 MiB
    mov     edx, PROT_RW
    mov     r10d, 0x4031                # MAP_SHARED | MAP_FIXED | MAP_ANONYMOUS | MAP_NORESERVE
    mov     r8, -1
    xor     r9d, r9d
    syscall
    cmp     rax, -4096
    jae     .Lstart_mmap_fail
.Lstart_no_shm:

    # 2c. Probe stdin with fstat(0) to detect regular file size for HT pre-sizing
    #     and parallel mmap SSE2 Phase 1 chunk parsing.
    mov     qword ptr [rip + g_stdin_size], 0
    sub     rsp, 160
    mov     eax, SYS_FSTAT
    xor     edi, edi                    # fd = 0 (stdin)
    mov     rsi, rsp
    syscall
    test    rax, rax
    jnz     .Lstart_fstat_done
    mov     eax, [rsp + 24]             # st_mode
    and     eax, 0xF000
    cmp     eax, 0x8000                 # S_IFREG
    jne     .Lstart_fstat_done
    mov     rax, [rsp + 48]             # st_size
    test    rax, rax
    jle     .Lstart_fstat_done
    mov     [rip + g_stdin_size], rax
.Lstart_fstat_done:
    add     rsp, 160

    # 3. Initialize kernel and NDJSON streaming state
    call    kernel_init
    call    ndj_stream_init

    # 3b. If -j N > 1 and stdin is a regular file >= 16 MiB, run parallel SSE2 Phase 1!
    cmp     dword ptr [rip + g_num_jobs], 1
    jbe     .Lstart_stream
    cmp     qword ptr [rip + g_stdin_size], P1_MIN_FILE_SIZE
    jb      .Lstart_stream
    call    p1_run_parallel
    cmp     eax, 1
    je      .Lall_done
    test    eax, eax
    jz      .Lprocess_fail
    # eax == -1 -> graceful fallback to streaming read()

.Lstart_stream:
    # 4. Stream stdin in 256 KiB chunks into r15 + STREAM_BUF_OFF
    # Callee-saved locals:
    #   rbx = valid_len (u64)
    #   r12 = line_start (ptr)
    #   r13 = cur (ptr)
    #   r14 = end (ptr)
    xor     ebx, ebx
.Lread_loop:
    mov     rax, STREAM_BUF_CAP
    sub     rax, rbx
    test    rax, rax
    jz      .Lline_oom
    mov     rdx, READ_CHUNK_SIZE
    cmp     rax, rdx
    cmovb   rdx, rax                    # chunk = min(avail, 256 KiB)

    mov     eax, SYS_READ
    xor     edi, edi                    # fd = 0 (stdin)
    lea     rsi, [r15 + STREAM_BUF_OFF]
    add     rsi, rbx
    syscall
    cmp     rax, 0
    jl      .Lread_err
    je      .Lread_eof

    # Scan newly read bytes [buf + valid_len .. buf + valid_len + nread) for '\n'
    # using 16-byte SSE2 pcmpeqb/pmovmskb/bsf (16x fewer iterations than byte loop)
    lea     r12, [r15 + STREAM_BUF_OFF] # line_start
    lea     r13, [r12 + rbx]            # cur
    lea     r14, [r13 + rax]            # end
    # Zero 16 guard bytes past end for safe speculative loads
    xor     edx, edx
    mov     [r14], rdx
    mov     [r14 + 8], rdx
    movdqa  xmm0, [rip + .Lc_rt_nl]

.Lscan_sse:
    lea     rax, [r13 + 16]
    cmp     rax, r14
    ja      .Lscan_tail
    movdqu  xmm1, [r13]
    pcmpeqb xmm1, xmm0
    pmovmskb eax, xmm1
    test    eax, eax
    jnz     .Lscan_sse_hit
    add     r13, 16
    jmp     .Lscan_sse

.Lscan_sse_hit:
    bsf     eax, eax
    add     r13, rax
    mov     rdi, r12                    # line_ptr
    mov     rsi, r13
    sub     rsi, r12                    # line_len
    call    ndj_process_line
    test    eax, eax
    jz      .Lprocess_fail
    movdqa  xmm0, [rip + .Lc_rt_nl]
    inc     r13
    mov     r12, r13
    jmp     .Lscan_sse

.Lscan_tail:
    cmp     r13, r14
    jae     .Lscan_done
    cmp     byte ptr [r13], 10          # '\n'
    jne     .Lscan_tail_next
    mov     rdi, r12                    # line_ptr
    mov     rsi, r13
    sub     rsi, r12                    # line_len
    call    ndj_process_line
    test    eax, eax
    jz      .Lprocess_fail
    inc     r13
    mov     r12, r13
    jmp     .Lscan_tail
.Lscan_tail_next:
    inc     r13
    jmp     .Lscan_tail

.Lscan_done:
    # Shift remaining partial line [r12..r14) to STREAM_BUF_OFF
    mov     rbx, r14
    sub     rbx, r12                    # tail_len
    test    rbx, rbx
    jz      .Lread_loop
    lea     rdi, [r15 + STREAM_BUF_OFF]
    cmp     r12, rdi
    je      .Lread_loop
    # Copy rbx bytes from r12 -> rdi (non-overlapping or forward overlapping: rdi < r12)
    mov     rsi, r12
    mov     rcx, rbx
    rep     movsb
    jmp     .Lread_loop

.Lread_eof:
    # Process final partial line if non-empty
    test    rbx, rbx
    jz      .Lall_done
    lea     rdi, [r15 + STREAM_BUF_OFF]
    mov     rsi, rbx
    call    ndj_process_line
    test    eax, eax
    jz      .Lprocess_fail

.Lall_done:
    # If -j N > 1, fork COW workers to verify all deferred declarations in Phase 2
    cmp     dword ptr [rip + g_num_jobs], 1
    jbe     .Lpar_skip
    call    par_run_phase2
    test    eax, eax
    jz      .Lpar_skip
    mov     edi, eax
    jmp     rt_fail
.Lpar_skip:
    # Check canaries
    call    check_canaries
    test    eax, eax
    jz      .Lcanary_fail

    # Record end timestamp and compute elapsed_ms
    mov     eax, SYS_CLOCK_GETTIME
    mov     edi, CLOCK_MONOTONIC
    lea     rsi, [rip + g_end_ts]
    syscall

    mov     rax, [rip + g_end_ts]
    sub     rax, [rip + g_start_ts]     # delta_sec
    imul    rax, 1000000000
    add     rax, [rip + g_end_ts + 8]
    sub     rax, [rip + g_start_ts + 8] # delta_ns
    test    rax, rax
    jns     .Lts_pos
    xor     eax, eax
.Lts_pos:
    xor     edx, edx
    mov     rcx, 1000000
    div     rcx
    mov     r12, rax                    # elapsed_ms

    # Format "OK <decls> (<ms> ms)\n"
    lea     rbx, [rip + g_fmt_buf]
    mov     byte ptr [rbx],     'O'
    mov     byte ptr [rbx + 1], 'K'
    mov     byte ptr [rbx + 2], ' '
    add     rbx, 3

    mov     edi, [rip + g_decl_checked]
    mov     rsi, rbx
    call    fmt_u64
    add     rbx, rax

    mov     byte ptr [rbx],     ' '
    mov     byte ptr [rbx + 1], '('
    add     rbx, 2

    mov     rdi, r12
    mov     rsi, rbx
    call    fmt_u64
    add     rbx, rax

    mov     byte ptr [rbx],     ' '
    mov     byte ptr [rbx + 1], 'm'
    mov     byte ptr [rbx + 2], 's'
    mov     byte ptr [rbx + 3], ')'
    mov     byte ptr [rbx + 4], 10
    add     rbx, 5

    lea     rsi, [rip + g_fmt_buf]
    mov     rdx, rbx
    sub     rdx, rsi
    mov     edi, 1                      # stdout
    call    sys_write_all

    # If --jit-stats was passed, print "JIT hits=<N> bytes=<B>\n" to stderr (fd=2)
    cmp     dword ptr [rip + g_jit_stats], 0
    je      .Lexit_ok
    lea     rbx, [rip + g_fmt_buf]
    mov     dword ptr [rbx],     0x2054494A     # "JIT "
    mov     dword ptr [rbx + 4], 0x73746968     # "hits"
    mov     byte ptr  [rbx + 8], '='
    add     rbx, 9
    mov     edi, [rip + g_jit_hits]
    mov     rsi, rbx
    call    fmt_u64
    add     rbx, rax
    mov     dword ptr [rbx],     0x74796220     # " byt"
    mov     word ptr  [rbx + 4], 0x7365         # "es"
    mov     byte ptr  [rbx + 6], '='
    add     rbx, 7
    mov     edi, [rip + g_jit_bytes]
    mov     rsi, rbx
    call    fmt_u64
    add     rbx, rax
    mov     byte ptr [rbx], 10
    inc     rbx
    lea     rsi, [rip + g_fmt_buf]
    mov     rdx, rbx
    sub     rdx, rsi
    mov     edi, 2                      # stderr
    call    sys_write_all

.Lexit_ok:
    mov     eax, SYS_EXIT_GROUP
    xor     edi, edi
    syscall

.Lstart_mmap_fail:
    mov     edi, 1
    jmp     rt_fail
.Lline_oom:
    mov     edi, 1
    jmp     rt_fail
.Lread_err:
    mov     edi, 98
    jmp     rt_fail
.Lcanary_fail:
    mov     edi, 99
    jmp     rt_fail
.Lprocess_fail:
    call    check_canaries
    test    eax, eax
    jz      .Lcanary_fail
    call    get_error
    mov     edi, eax
    jmp     rt_fail

# -----------------------------------------------------------------------------
# par_run_phase2() -> eax (0 on success, non-zero error code on failure)
# Forks N zero-copy COW workers to verify deferred def/thm/opaque decls using
# atomic lock xadd guided chunk stealing (chunk size 4..64).
# -----------------------------------------------------------------------------
par_run_phase2:
    push    rbp
    push    rbx
    push    r12
    push    r13
    push    r14

    mov     r14, [rip + g_par_shm]
    mov     r12d, [r14 + 8]             # total_work
    test    r12d, r12d
    jz      .Lpp2_ok

    # Set Phase 2 persistent-vs-transient watermark
    mov     eax, [rip + g_expr_cnt]
    mov     [rip + g_par_base_expr_cnt], eax
    mov     [rip + g_decl_mark], eax
    mov     eax, [rip + g_aux_ptr]
    mov     [rip + g_par_base_aux_ptr], eax

    # Run O(1) decl-acyclicity precheck + NAME_MAP direct lookup table if not already
    # overlapped with p1_build_expr_ht_sharded (e.g. streaming stdin or < 16 MiB file).
    cmp     dword ptr [rip + g_par_n2d_ready], 0
    jnz     .Lpp2_res_done
    call    par_precheck_decls_lt
.Lpp2_res_done:

    # nworkers = min(g_num_jobs, total_work)
    mov     ebx, [rip + g_num_jobs]
    cmp     ebx, r12d
    jbe     .Lpp2_nw_ok
    mov     ebx, r12d
.Lpp2_nw_ok:

    # Prevent 2 MiB THP COW faults in private per-worker caches (0x35000000..0x3BFFFFFF)
    mov     eax, SYS_MADVISE
    lea     rdi, [r15 + 0x35000000]
    mov     esi, 0x07000000
    mov     edx, MADV_NOHUGEPAGE
    syscall

    # Fork ebx worker processes
    xor     r13d, r13d                  # spawned count
.Lpp2_fork_lp:
    cmp     r13d, ebx
    jae     .Lpp2_wait_start
    mov     eax, SYS_FORK
    syscall
    test    rax, rax
    jz      .Lpw_entry                  # child process
    js      .Lpp2_fork_err              # fork failed
    lea     rdx, [rip + g_child_pids]
    mov     [rdx + r13 * 4], eax
    inc     r13d
    jmp     .Lpp2_fork_lp

.Lpp2_fork_err:
    # Record error if not already set, then wait for any already-spawned children
    mov     edx, 1
    xor     eax, eax
    lock cmpxchg [r14 + 4], edx

.Lpp2_wait_start:
    sub     rsp, 16                     # [rsp] = int wstatus (keeps 16B alignment)
    xor     r12d, r12d                  # any_fail = 0
    xor     ebx, ebx                    # i = 0
.Lpp2_wait_lp:
    cmp     ebx, r13d
    jae     .Lpp2_wait_done
.Lpp2_wait_retry:
    mov     eax, SYS_WAIT4
    lea     rdx, [rip + g_child_pids]
    mov     edi, [rdx + rbx * 4]
    mov     rsi, rsp
    xor     edx, edx
    xor     r10d, r10d
    syscall
    cmp     rax, -4                     # EINTR?
    je      .Lpp2_wait_retry
    cmp     dword ptr [rsp], 0
    je      .Lpp2_wait_next
    mov     r12d, 1
.Lpp2_wait_next:
    inc     ebx
    jmp     .Lpp2_wait_lp

.Lpp2_wait_done:
    add     rsp, 16
    mov     dword ptr [rip + g_decl_mark], 0xFFFFFFFF
    mov     eax, [r14 + 4]              # err_flag
    test    eax, eax
    jnz     .Lpp2_ret
    test    r12d, r12d
    jz      .Lpp2_ok
    mov     eax, 3                      # fallback error code if child died without err_flag
    jmp     .Lpp2_ret
.Lpp2_ok:
    xor     eax, eax
.Lpp2_ret:
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    pop     rbp
    ret

# Child worker main loop (never returns — exits via SYS_EXIT_GROUP)
# On entry: r14 = g_par_shm, r12d = total_work, ebx = nworkers, rsp is 16B-aligned
# Uses reverse-chunk guided scheduling (heaviest target-module decls at the end
# of the corpus run FIRST to eliminate worker tail stragglers!).
.Lpw_entry:
    mov     r13d, ebx
    shl     r13d, 4                     # divisor = 16 * nworkers
.Lpw_outer:
    cmp     dword ptr [r14 + 4], 0      # err_flag set by peer?
    jne     .Lpw_exit_ok
    mov     eax, [r14]                  # peek next_idx
    cmp     eax, r12d
    jae     .Lpw_done
    mov     ecx, r12d
    sub     ecx, eax                    # rem = total_work - next_idx
    mov     eax, ecx
    xor     edx, edx
    div     r13d                        # guided chunk = rem / (16 * nworkers)
    cmp     eax, 4
    jae     .Lpw_c_ge4
    mov     eax, 4
.Lpw_c_ge4:
    cmp     eax, 64
    jbe     .Lpw_c_le64
    mov     eax, 64
.Lpw_c_le64:
    mov     ecx, eax                    # chunk
    lock xadd [r14], eax                # eax = start
    cmp     eax, r12d
    jae     .Lpw_done
    lea     edx, [eax + ecx]            # end = start + chunk
    cmp     edx, r12d
    jbe     .Lpw_end_ok
    mov     edx, r12d
.Lpw_end_ok:
    # Reverse chunk (heaviest target decls first), forward within chunk for cache locality!
    mov     ebx, r12d
    sub     ebx, edx                    # rbase = total_work - end
    mov     ebp, r12d
    sub     ebp, eax                    # rend = total_work - start
.Lpw_inner:
    cmp     ebx, ebp
    jae     .Lpw_outer
    cmp     dword ptr [r14 + 4], 0      # fast abort if peer errored
    jne     .Lpw_exit_ok
    mov     eax, [r14 + 16 + rbx * 4]   # raw_id = (skip_decls_lt << 31) | (skip_lparams << 30) | decl_id
    mov     edi, eax
    and     edi, 0x3FFFFFFF             # decl_id
    mov     esi, eax
    shr     esi, 30                     # skip_flags: bit 0=skip_lparams, bit 1=skip_decls_lt
    call    par_verify_decl
    test    eax, eax
    jz      .Lpw_err
    inc     ebx
    jmp     .Lpw_inner
.Lpw_err:
    call    get_error
    test    eax, eax
    jnz     .Lpw_err_set
    mov     eax, 3
.Lpw_err_set:
    mov     edx, eax
    xor     eax, eax
    lock cmpxchg [r14 + 4], edx
    mov     eax, SYS_EXIT_GROUP
    mov     edi, 1
    syscall
.Lpw_done:
    call    check_canaries
    test    eax, eax
    jnz     .Lpw_exit_ok
    mov     edx, 99
    xor     eax, eax
    lock cmpxchg [r14 + 4], edx
    mov     eax, SYS_EXIT_GROUP
    mov     edi, 1
    syscall
.Lpw_exit_ok:
    mov     eax, SYS_EXIT_GROUP
    xor     edi, edi
    syscall

# -----------------------------------------------------------------------------
# par_precheck_decls_lt() — READ-ONLY on EXPR_ARENA/DECL_ARENA (zero COW!)
# 1) Builds NameId -> DeclId direct lookup table in dead NAME_MAP (0x7E000000)
#    and sets g_par_n2d_ready = g_name_cnt for 3-instruction O(1) env_find!
# 2) Computes bottom-up max_dep[cid(e)] in dead EXPR_MAP (0x5C000000) and tags
#    acyclic deferred Thm/Opaque decls in g_par_shm with bit 31.
# Designed to run in parent OVERLAPPED with p1_build_expr_ht_sharded children!
# -----------------------------------------------------------------------------
.globl par_precheck_decls_lt
par_precheck_decls_lt:
    push    rbp
    push    rbx
    push    r12
    push    r13
    push    r14

    mov     r14, [rip + g_par_shm]
    test    r14, r14
    jz      .Lpdl_ret
    mov     r12d, [r14 + 8]                             # total_work
    test    r12d, r12d
    jz      .Lpdl_ret

    mov     ecx, [rip + g_name_cnt]
    shl     ecx, 2
    lea     rdi, [r15 + 0x7E000000]
    xor     eax, eax
    rep     stosb

    mov     ecx, [rip + g_decl_cnt]
    mov     edx, 1
.Lpdl_n2d_lp:
    cmp     edx, ecx
    jae     .Lpdl_n2d_done
    mov     rax, rdx
    shl     rax, 6
    mov     eax, [r15 + rax + 0x32800000 + 4]           # decl.name
    mov     [r15 + rax * 4 + 0x7E000000], edx           # NAME_MAP[name] = d
    inc     edx
    jmp     .Lpdl_n2d_lp
.Lpdl_n2d_done:
    mov     eax, [rip + g_name_cnt]
    mov     [rip + g_par_n2d_ready], eax

    # Guard EXPR_MAP capacity (67M u32s), DECL count (< 2^20), and LEVEL count (< 4M)
    cmp     dword ptr [rip + g_decl_cnt], 0xFFFF0
    jae     .Lpdl_ret
    mov     eax, [rip + g_level_cnt]
    cmp     eax, 0x3FFFF0
    jae     .Lpdl_ret
    mov     r13d, [rip + g_expr_cnt]
    mov     eax, r13d
    lea     edx, [eax - (0x04000000 - 23068670)]
    cmp     eax, 0x04000000
    cmovae  eax, edx
    cmp     eax, 0x03FFFFF0
    jae     .Lpdl_ret

    # Bottom-up scan over contiguous 16B EXPR_ARENA using complete NAME_MAP (exact even for
    # forward-referenced inductive Consts like Nat/Eq/Prod created before their own `ind`!).
.Lpdl_slow_scan:
    mov     r13d, [rip + g_expr_cnt]
    # Phase 1a: Bottom-up 12-bit Level.Param bitmask in dead WORK_STACK_A (0x3A000000)
    # Tracks up to 11 unique LVL_PARAM NameIds on stack [rsp..rsp+44]; bit 11 (0x800) = overflow.
    sub     rsp, 64                                     # [rsp..rsp+43] = lp_names[11], [rsp+48] = n_lp
    mov     dword ptr [rsp + 48], 0                     # n_lp = 0
    mov     dword ptr [r15 + 0x3A000000], 0             # lvl_mask[0] = 0
    mov     ecx, [rip + g_level_cnt]
    mov     ebx, 1                                      # lid = 1
.Lpdl_lvl_lp:
    cmp     ebx, ecx
    jae     .Lpdl_lvl_done
    mov     rax, rbx
    shl     rax, 4
    mov     edx, [r15 + rax + 0x05000000]               # tag
    cmp     edx, 1                                      # LVL_SUCC
    je      .Lpdl_lvl_succ
    cmp     edx, 4                                      # LVL_PARAM
    je      .Lpdl_lvl_param
    cmp     edx, 2                                      # LVL_MAX / LVL_IMAX (2 or 3)
    jb      .Lpdl_lvl_zero
    mov     esi, [r15 + rax + 0x05000000 + 4]
    mov     edi, [r15 + rax + 0x05000000 + 8]
    mov     edx, [r15 + rsi * 4 + 0x3A000000]
    or      edx, [r15 + rdi * 4 + 0x3A000000]
    jmp     .Lpdl_lvl_st
.Lpdl_lvl_zero:
    xor     edx, edx
    jmp     .Lpdl_lvl_st
.Lpdl_lvl_succ:
    mov     esi, [r15 + rax + 0x05000000 + 4]
    mov     edx, [r15 + rsi * 4 + 0x3A000000]
    jmp     .Lpdl_lvl_st
.Lpdl_lvl_param:
    mov     esi, [r15 + rax + 0x05000000 + 4]           # param NameId
    mov     r8d, [rsp + 48]                             # n_lp
    xor     edi, edi
.Lpdl_lp_find:
    cmp     edi, r8d
    jae     .Lpdl_lp_add
    cmp     [rsp + rdi * 4], esi
    je      .Lpdl_lp_hit
    inc     edi
    jmp     .Lpdl_lp_find
.Lpdl_lp_add:
    cmp     r8d, 11
    jae     .Lpdl_lp_ovf
    mov     [rsp + r8 * 4], esi
    mov     edi, r8d
    inc     r8d
    mov     [rsp + 48], r8d
.Lpdl_lp_hit:
    mov     edx, 1
    push    rcx
    mov     ecx, edi
    shl     edx, cl
    pop     rcx
    jmp     .Lpdl_lvl_st
.Lpdl_lp_ovf:
    mov     edx, 0x800
.Lpdl_lvl_st:
    mov     [r15 + rbx * 4 + 0x3A000000], edx
    inc     ebx
    jmp     .Lpdl_lvl_lp
.Lpdl_lvl_done:

    mov     eax, [rip + g_name_Nat]
    mov     r8d, [r15 + rax * 4 + 0x7E000000]
    mov     ecx, 0x000FFFFF
    test    r8d, r8d
    cmovz   r8d, ecx
    mov     eax, [rip + g_name_String]
    mov     r9d, [r15 + rax * 4 + 0x7E000000]
    test    r9d, r9d
    cmovz   r9d, ecx

    mov     dword ptr [r15 + 0x5C000000], 0
    mov     ebx, 1                                      # id (contiguous 16B EXPR_ARENA: cid == id!)
.Lpdl_lp:
    cmp     ebx, r13d
    jae     .Lpdl_tag
    mov     rax, rbx
    shl     rax, 4
    movzx   ecx, byte ptr [r15 + rax + 0x06800000]
    cmp     ecx, 4
    je      .Lpdl_app
    cmp     ecx, 3
    je      .Lpdl_const
    cmp     ecx, 5
    je      .Lpdl_bind
    cmp     ecx, 6
    je      .Lpdl_bind
    cmp     ecx, 2
    je      .Lpdl_sort
    jb      .Lpdl_zero
    cmp     ecx, 7
    je      .Lpdl_let
    cmp     ecx, 8
    je      .Lpdl_nat
    cmp     ecx, 9
    je      .Lpdl_str
    cmp     ecx, 10
    je      .Lpdl_proj
    mov     eax, [r15 + rax + 0x06800000 + 4]           # MData.expr (+4!)
    mov     edx, [r15 + rax * 4 + 0x5C000000]
    jmp     .Lpdl_store
.Lpdl_zero:
    xor     edx, edx
    jmp     .Lpdl_store
.Lpdl_sort:
    mov     ecx, [r15 + rax + 0x06800000 + 4]           # level_id
    mov     edx, [r15 + rcx * 4 + 0x3A000000]
    shl     edx, 20
    jmp     .Lpdl_store
.Lpdl_nat:
    mov     edx, r8d
    jmp     .Lpdl_store
.Lpdl_str:
    mov     edx, r9d
    jmp     .Lpdl_store
.Lpdl_const:
    mov     ecx, [r15 + rax + 0x06800000 + 4]
    mov     edx, [r15 + rcx * 4 + 0x7E000000]
    mov     ecx, 0x000FFFFF
    test    edx, edx
    cmovz   edx, ecx
    mov     ecx, [r15 + rax + 0x06800000 + 12]          # lvls_len
    test    ecx, ecx
    jz      .Lpdl_store
    mov     esi, [r15 + rax + 0x06800000 + 8]           # lvls_off
    xor     edi, edi                                    # lp_mask = 0
.Lpdl_clvl_lp:
    mov     r10d, [r15 + rsi]
    or      edi, [r15 + r10 * 4 + 0x3A000000]
    add     esi, 4
    dec     ecx
    jnz     .Lpdl_clvl_lp
    shl     edi, 20
    or      edx, edi
    jmp     .Lpdl_store
.Lpdl_bind:
    add     rax, 4
.Lpdl_app:
    mov     ecx, [r15 + rax + 0x06800000 + 4]
    mov     edx, [r15 + rcx * 4 + 0x5C000000]
    mov     ecx, [r15 + rax + 0x06800000 + 8]
    mov     esi, [r15 + rcx * 4 + 0x5C000000]
    mov     edi, edx
    or      edi, esi
    and     edi, 0xFFF00000
    and     edx, 0x000FFFFF
    and     esi, 0x000FFFFF
    cmp     edx, esi
    cmovb   edx, esi
    or      edx, edi
    jmp     .Lpdl_store
.Lpdl_let:
    mov     ecx, [r15 + rax + 0x06800000 + 8]
    mov     edx, [r15 + rcx * 4 + 0x5C000000]
    mov     ecx, [r15 + rax + 0x06800000 + 12]
    mov     esi, [r15 + rcx * 4 + 0x5C000000]
    mov     edi, edx
    or      edi, esi
    and     edx, 0x000FFFFF
    and     esi, 0x000FFFFF
    cmp     edx, esi
    cmovb   edx, esi
    mov     rsi, [rip + g_expr_cold]
    mov     ecx, [rsi + rax]                            # Let.body in Cold +0
    mov     esi, [r15 + rcx * 4 + 0x5C000000]
    or      edi, esi
    and     esi, 0x000FFFFF
    cmp     edx, esi
    cmovb   edx, esi
    and     edi, 0xFFF00000
    or      edx, edi
    jmp     .Lpdl_store
.Lpdl_proj:
    mov     ecx, [r15 + rax + 0x06800000 + 4]
    mov     edx, [r15 + rcx * 4 + 0x7E000000]
    mov     esi, 0x000FFFFF
    test    edx, edx
    cmovz   edx, esi
    mov     ecx, [r15 + rax + 0x06800000 + 12]
    mov     esi, [r15 + rcx * 4 + 0x5C000000]
    mov     edi, esi
    and     edi, 0xFFF00000
    and     esi, 0x000FFFFF
    cmp     edx, esi
    cmovb   edx, esi
    or      edx, edi
.Lpdl_store:
    mov     [r15 + rbx * 4 + 0x5C000000], edx
    inc     ebx
    jmp     .Lpdl_lp

.Lpdl_tag:
    xor     ebx, ebx
.Lpdl_td_lp:
    cmp     ebx, r12d
    jae     .Lpdl_done_stk
    mov     ecx, [r14 + 16 + rbx * 4]
    mov     rax, rcx
    shl     rax, 6
    # Load exact packed dep_lp for type (r8d) and val (r9d) from EXPR_MAP (0x5C000000)
    mov     edx, [r15 + rax + 0x32800000 + 16]
    mov     r8d, [r15 + rdx * 4 + 0x5C000000]
    mov     edx, [r15 + rax + 0x32800000 + 20]
    mov     r9d, [r15 + rdx * 4 + 0x5C000000]
.Lpdl_td_loaded:

    # 1) Check acyclicity (bit 31 = skip_decls_lt) for non-Def decls
    cmp     dword ptr [r15 + rax + 0x32800000], 2
    je      .Lpdl_td_lpchk
    mov     edx, r8d
    and     edx, 0x000FFFFF
    cmp     edx, ecx
    jae     .Lpdl_td_lpchk
    mov     edx, r9d
    and     edx, 0x000FFFFF
    cmp     edx, ecx
    jae     .Lpdl_td_lpchk
    or      ecx, 0x80000000

.Lpdl_td_lpchk:
    # 2) Check Level.Param scope (bit 30 = skip_lparams)
    mov     r10d, r8d
    or      r10d, r9d
    shr     r10d, 20                                    # used_lp_mask (bits 0..11)
    test    r10d, 0x800                                 # overflow bit set?
    jnz     .Lpdl_td_store
    test    r10d, r10d                                  # no level params used at all?
    jz      .Lpdl_td_lp_ok
    # Build decl_lp_mask from decl.lp_off (+8) / decl.lp_len (+12)
    mov     edx, [r15 + rax + 0x32800000 + 12]          # lp_len
    test    edx, edx
    jz      .Lpdl_td_store                              # used != 0 but decl has 0 params!
    mov     esi, [r15 + rax + 0x32800000 + 8]           # lp_off
    mov     ebp, [rsp + 48]                             # n_lp
    xor     r11d, r11d                                  # decl_lp_mask = 0
.Lpdl_dlm_lp:
    mov     edi, [r15 + rsi]                            # param NameId
    xor     r8d, r8d
.Lpdl_dlm_find:
    cmp     r8d, ebp
    jae     .Lpdl_dlm_next
    cmp     [rsp + r8 * 4], edi
    je      .Lpdl_dlm_set
    inc     r8d
    jmp     .Lpdl_dlm_find
.Lpdl_dlm_set:
    mov     r9d, 1
    push    rcx
    mov     ecx, r8d
    shl     r9d, cl
    pop     rcx
    or      r11d, r9d
.Lpdl_dlm_next:
    add     rsi, 4
    dec     edx
    jnz     .Lpdl_dlm_lp
    not     r11d
    test    r10d, r11d
    jnz     .Lpdl_td_store
.Lpdl_td_lp_ok:
    or      ecx, 0x40000000
.Lpdl_td_store:
    mov     [r14 + 16 + rbx * 4], ecx
    inc     ebx
    jmp     .Lpdl_td_lp

.Lpdl_done_stk:
    add     rsp, 64

.Lpdl_ret:
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    pop     rbp
    ret

# -----------------------------------------------------------------------------
# p1_update_metadep(edi=expr_id) -> eax=expr_id
# Stores compact u16 META[expr_id] = (small_lbr << 8) | (flags & 3) in g_p1_aux_base.
# -----------------------------------------------------------------------------
.globl p1_update_metadep
p1_update_metadep:
    mov     eax, edi
    mov     r11, [rip + g_p1_aux_base]
    test    r11, r11
    jz      .Lp1um_ret
    mov     r8, rdi
    shl     r8, 4
    movzx   ecx, word ptr [r15 + r8 + 0x06800000 + 1]   # lo=flags_binfo, hi=small_lbr
    and     ecx, 0xFF03                                 # clear binfo bits 2..3
    mov     [r11 + rdi * 2], cx
.Lp1um_ret:
    ret
