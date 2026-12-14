.intel_syntax noprefix

# =============================================================================
# 01_core.s — Name, Level, Expr Arenas (Open-Addressing Hash-Consing),
#             Level Algebra, Expr Substitution/Abstraction, Nat Arithmetic
# =============================================================================

.equ NAME_ARENA,        0x78000000
.equ NAME_HT,           0x7C000000
.equ LEVEL_ARENA,       0x05000000
.equ LEVEL_HT,          0x06000000
.equ LEVEL_NORM,        0x7F000000  # 8B/node packed u64: low32=base_id|(complex<<31), high32=succ_offset
.equ EXPR_ARENA,        0x06800000
.equ EXPR_HT,           0x44000000
.equ TRANS_APP_HT,      0x6C000000  # 1 MiB (64K) -> dynamically grows up to 128 MiB (8M)
.equ TRANS_EXPR_HT,     0x74000000  # 512 KiB (64K) -> dynamically grows up to 64 MiB (8M)
.equ SUBST_CACHE,       0x38000000
.equ SUBST_CACHE_MASK,  0xFFF       # 4,096 entries x 16B = 64 KiB (L2-resident!)
.equ LSUBST_CACHE,      0x37200000  # 4,096 entries x 32B = 128 KiB persistent cross-call LevelSubst cache
.equ APP_CACHE,         0x37500000  # 8,192 sets x 2 ways x 16B = 256 KiB (L2/L3-resident!)

# Expr tags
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

# Level tags (0 = zero)
.equ LVL_SUCC,          1
.equ LVL_MAX,           2
.equ LVL_IMAX,          3
.equ LVL_PARAM,         4

.section .text

# -----------------------------------------------------------------------------
# mix32(edi=x) -> eax
# -----------------------------------------------------------------------------
.globl mix32
mix32:
    mov     eax, 0x9E3779B9
    crc32   eax, edi
    mov     ecx, eax
    ror     ecx, 16
    crc32   eax, ecx
    ret

# -----------------------------------------------------------------------------
# str_hash_arena(edi=str_off) -> eax (FNV-1a)
# -----------------------------------------------------------------------------
.globl str_hash_arena
str_hash_arena:
    mov     ecx, edi
    mov     edx, [r15 + rcx]            # len
    lea     r8, [r15 + rcx + 4]
    mov     eax, 0x811C9DC5
    xor     r9d, r9d
.Lsh_loop:
    cmp     r9d, edx
    jae     .Lsh_done
    movzx   r10d, byte ptr [r8 + r9]
    xor     eax, r10d
    imul    eax, eax, 0x01000193
    inc     r9d
    jmp     .Lsh_loop
.Lsh_done:
    ret

# =============================================================================
# NAME ARENA & HASH-CONSING
# Node (16B) at NAME_ARENA + (id << 4): +0 tag, +4 parent, +8 payload, +12 hash
# =============================================================================

# Rehash Name HT when doubling mask
name_ht_grow:
    push    rbx
    push    r12
    mov     eax, [rip + g_name_ht_mask]
    cmp     eax, 0x7FFFFF
    jae     .Lnhg_done
    lea     ebx, [eax * 2 + 1]          # new_mask
    mov     [rip + g_name_ht_mask], ebx
    # Zero new_mask + 1 u32 slots (clamped below canary)
    mov     ecx, ebx
    inc     ecx
    cmp     ecx, 0x7FFFFF
    jbe     .Lnhg_z
    mov     ecx, 0x7FFFFF
.Lnhg_z:
    lea     rdi, [r15 + NAME_HT]
    xor     eax, eax
    rep     stosd
    # Reinsert NameId 1 .. g_name_cnt - 1
    mov     r12d, [rip + g_name_cnt]
    mov     edx, 1
.Lnhg_reins:
    cmp     edx, r12d
    jae     .Lnhg_done
    mov     eax, edx
    shl     eax, 4
    mov     r8d, [r15 + rax + NAME_ARENA + 12] # hash
    and     r8d, ebx
.Lnhg_probe:
    cmp     r8d, 0x7FFFFE
    jbe     .Lnhg_p2
    xor     r8d, r8d
.Lnhg_p2:
    lea     r9d, [r8d * 4]
    cmp     dword ptr [r15 + r9 + NAME_HT], 0
    je      .Lnhg_put
    inc     r8d
    and     r8d, ebx
    jmp     .Lnhg_probe
.Lnhg_put:
    mov     [r15 + r9 + NAME_HT], edx
    inc     edx
    jmp     .Lnhg_reins
.Lnhg_done:
    pop     r12
    pop     rbx
    ret

# name_mk_str(edi=parent, esi=str_off) -> eax (NameId)
.globl name_mk_str
name_mk_str:
    push    rbx
    push    r12
    push    r13
    push    r14
    mov     r12d, edi                   # parent
    mov     r13d, esi                   # str_off

    # Compute hash = mix32(parent_hash ^ (str_hash * 0x9E3779B9) ^ 1)
    mov     edi, r13d
    call    str_hash_arena
    imul    eax, eax, 0x9E3779B9
    mov     ecx, r12d
    shl     ecx, 4
    xor     eax, [r15 + rcx + NAME_ARENA + 12]
    xor     eax, 1
    mov     edi, eax
    call    mix32
    mov     r14d, eax                   # hash

    # Check load factor
    mov     eax, [rip + g_name_cnt]
    shl     eax, 1
    cmp     eax, [rip + g_name_ht_mask]
    jbe     .Lnms_probe_init
    call    name_ht_grow

.Lnms_probe_init:
    mov     ebx, r14d
    and     ebx, [rip + g_name_ht_mask]
.Lnms_probe:
    cmp     ebx, 0x7FFFFE
    jbe     .Lnms_p2
    xor     ebx, ebx
.Lnms_p2:
    lea     eax, [ebx * 4]
    mov     ecx, [r15 + rax + NAME_HT]
    test    ecx, ecx
    jz      .Lnms_insert
    # Compare node ecx
    mov     edx, ecx
    shl     edx, 4
    cmp     dword ptr [r15 + rdx + NAME_ARENA], 1
    jne     .Lnms_next
    cmp     [r15 + rdx + NAME_ARENA + 4], r12d
    jne     .Lnms_next
    cmp     [r15 + rdx + NAME_ARENA + 12], r14d
    jne     .Lnms_next
    push    rcx
    mov     edi, [r15 + rdx + NAME_ARENA + 8]
    mov     esi, r13d
    call    str_eq_arena
    pop     rcx
    test    eax, eax
    jnz     .Lnms_hit
.Lnms_next:
    inc     ebx
    and     ebx, [rip + g_name_ht_mask]
    jmp     .Lnms_probe

.Lnms_hit:
    mov     eax, ecx
    jmp     .Lnms_ret

.Lnms_insert:
    mov     eax, [rip + g_name_cnt]
    cmp     eax, 4194302
    jae     .Lnms_oom
    lea     edx, [eax + 1]
    mov     [rip + g_name_cnt], edx
    mov     ecx, eax
    shl     ecx, 4
    mov     dword ptr [r15 + rcx + NAME_ARENA],      1
    mov     [r15 + rcx + NAME_ARENA + 4],  r12d
    mov     [r15 + rcx + NAME_ARENA + 8],  r13d
    mov     [r15 + rcx + NAME_ARENA + 12], r14d
    lea     edx, [ebx * 4]
    mov     [r15 + rdx + NAME_HT], eax
    jmp     .Lnms_ret

.Lnms_oom:
    mov     edi, 1
    mov     esi, eax
    xor     edx, edx
    call    set_error
    xor     eax, eax
.Lnms_ret:
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    ret

# name_mk_num(edi=parent, esi=num) -> eax (NameId)
.globl name_mk_num
name_mk_num:
    push    rbx
    push    r12
    push    r13
    push    r14
    mov     r12d, edi                   # parent
    mov     r13d, esi                   # num

    mov     ecx, r12d
    shl     ecx, 4
    mov     eax, [r15 + rcx + NAME_ARENA + 12]
    mov     edx, r13d
    imul    edx, edx, 0x9E3779B9
    xor     eax, edx
    xor     eax, 2
    mov     edi, eax
    call    mix32
    mov     r14d, eax

    mov     eax, [rip + g_name_cnt]
    shl     eax, 1
    cmp     eax, [rip + g_name_ht_mask]
    jbe     .Lnmn_probe_init
    call    name_ht_grow

.Lnmn_probe_init:
    mov     ebx, r14d
    and     ebx, [rip + g_name_ht_mask]
.Lnmn_probe:
    cmp     ebx, 0x7FFFFE
    jbe     .Lnmn_p2
    xor     ebx, ebx
.Lnmn_p2:
    lea     eax, [ebx * 4]
    mov     ecx, [r15 + rax + NAME_HT]
    test    ecx, ecx
    jz      .Lnmn_insert
    mov     edx, ecx
    shl     edx, 4
    cmp     dword ptr [r15 + rdx + NAME_ARENA], 2
    jne     .Lnmn_next
    cmp     [r15 + rdx + NAME_ARENA + 4], r12d
    jne     .Lnmn_next
    cmp     [r15 + rdx + NAME_ARENA + 8], r13d
    je      .Lnmn_hit
.Lnmn_next:
    inc     ebx
    and     ebx, [rip + g_name_ht_mask]
    jmp     .Lnmn_probe

.Lnmn_hit:
    mov     eax, ecx
    jmp     .Lnmn_ret

.Lnmn_insert:
    mov     eax, [rip + g_name_cnt]
    cmp     eax, 4194302
    jae     .Lnmn_oom
    lea     edx, [eax + 1]
    mov     [rip + g_name_cnt], edx
    mov     ecx, eax
    shl     ecx, 4
    mov     dword ptr [r15 + rcx + NAME_ARENA],      2
    mov     [r15 + rcx + NAME_ARENA + 4],  r12d
    mov     [r15 + rcx + NAME_ARENA + 8],  r13d
    mov     [r15 + rcx + NAME_ARENA + 12], r14d
    lea     edx, [ebx * 4]
    mov     [r15 + rdx + NAME_HT], eax
    jmp     .Lnmn_ret

.Lnmn_oom:
    mov     edi, 1
    mov     esi, eax
    xor     edx, edx
    call    set_error
    xor     eax, eax
.Lnmn_ret:
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    ret

# =============================================================================
# LEVEL ARENA, HASH-CONSING & LEVEL ALGEBRA
# Node (16B) at LEVEL_ARENA + (id << 4): +0 tag, +4 a, +8 b, +12 hash
# =============================================================================

level_ht_grow:
    push    rbx
    push    r12
    mov     eax, [rip + g_level_ht_mask]
    cmp     eax, 0x1FFFFF
    jae     .Llhg_done
    lea     ebx, [eax * 2 + 1]
    mov     [rip + g_level_ht_mask], ebx
    mov     ecx, ebx
    inc     ecx
    cmp     ecx, 0x1FFFFF
    jbe     .Llhg_z
    mov     ecx, 0x1FFFFF
.Llhg_z:
    lea     rdi, [r15 + LEVEL_HT]
    xor     eax, eax
    rep     stosd
    mov     r12d, [rip + g_level_cnt]
    mov     edx, 1
.Llhg_reins:
    cmp     edx, r12d
    jae     .Llhg_done
    mov     eax, edx
    shl     eax, 4
    mov     r8d, [r15 + rax + LEVEL_ARENA + 12]
    and     r8d, ebx
.Llhg_probe:
    cmp     r8d, 0x1FFFFE
    jbe     .Llhg_p2
    xor     r8d, r8d
.Llhg_p2:
    lea     r9d, [r8d * 4]
    cmp     dword ptr [r15 + r9 + LEVEL_HT], 0
    je      .Llhg_put
    inc     r8d
    and     r8d, ebx
    jmp     .Llhg_probe
.Llhg_put:
    mov     [r15 + r9 + LEVEL_HT], edx
    inc     edx
    jmp     .Llhg_reins
.Llhg_done:
    pop     r12
    pop     rbx
    ret

# level_mk_raw(edi=tag, esi=a, edx=b) -> eax (LevelId)
level_mk_raw:
    push    rbx
    push    r12
    push    r13
    push    r14
    mov     r12d, edi                   # tag
    mov     r13d, esi                   # a
    mov     r14d, edx                   # b

    # hash = mix32(tag * 0x9E3779B9 ^ a * 0x85EBCA6B ^ b * 0xC2B2AE35)
    imul    eax, r12d, 0x9E3779B9
    imul    ecx, r13d, 0x85EBCA6B
    xor     eax, ecx
    imul    edx, r14d, 0xC2B2AE35
    xor     eax, edx
    mov     edi, eax
    call    mix32
    mov     ebx, eax                    # hash

    mov     eax, [rip + g_level_cnt]
    shl     eax, 1
    cmp     eax, [rip + g_level_ht_mask]
    jbe     .Llmr_probe_init
    call    level_ht_grow

.Llmr_probe_init:
    mov     r8d, ebx
    and     r8d, [rip + g_level_ht_mask]
.Llmr_probe:
    cmp     r8d, 0x1FFFFE
    jbe     .Llmr_p2
    xor     r8d, r8d
.Llmr_p2:
    lea     eax, [r8d * 4]
    mov     ecx, [r15 + rax + LEVEL_HT]
    test    ecx, ecx
    jz      .Llmr_insert
    mov     edx, ecx
    shl     edx, 4
    cmp     [r15 + rdx + LEVEL_ARENA],     r12d
    jne     .Llmr_next
    cmp     [r15 + rdx + LEVEL_ARENA + 4], r13d
    jne     .Llmr_next
    cmp     [r15 + rdx + LEVEL_ARENA + 8], r14d
    je      .Llmr_hit
.Llmr_next:
    inc     r8d
    and     r8d, [rip + g_level_ht_mask]
    jmp     .Llmr_probe

.Llmr_hit:
    mov     eax, ecx
    jmp     .Llmr_ret

.Llmr_insert:
    mov     eax, [rip + g_level_cnt]
    cmp     eax, 1048574
    jae     .Llmr_oom
    lea     edx, [eax + 1]
    mov     [rip + g_level_cnt], edx
    mov     ecx, eax
    shl     ecx, 4
    mov     [r15 + rcx + LEVEL_ARENA],      r12d
    mov     [r15 + rcx + LEVEL_ARENA + 4],  r13d
    mov     [r15 + rcx + LEVEL_ARENA + 8],  r14d
    mov     [r15 + rcx + LEVEL_ARENA + 12], ebx
    lea     edx, [r8d * 4]
    mov     [r15 + rdx + LEVEL_HT], eax
    # Populate LEVEL_NORM[eax]: low32 = base_id | (complex << 31), high32 = succ_offset
    cmp     r12d, LVL_SUCC
    je      .Llmr_norm_succ
    mov     ecx, eax
    cmp     r12d, LVL_PARAM
    je      .Llmr_norm_st
    or      ecx, 0x80000000             # LVL_MAX / LVL_IMAX: bit 31 = complex
    jmp     .Llmr_norm_st
.Llmr_norm_succ:
    mov     rcx, [r15 + r13 * 8 + LEVEL_NORM]
    mov     rdx, 0x100000000
    add     rcx, rdx
.Llmr_norm_st:
    mov     [r15 + rax * 8 + LEVEL_NORM], rcx
    jmp     .Llmr_ret

.Llmr_oom:
    mov     edi, 1
    mov     esi, eax
    xor     edx, edx
    call    set_error
    xor     eax, eax
.Llmr_ret:
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    ret

.globl level_mk_succ
level_mk_succ:
    mov     esi, edi
    mov     edi, LVL_SUCC
    xor     edx, edx
    jmp     level_mk_raw

.globl level_mk_param
level_mk_param:
    mov     esi, edi
    mov     edi, LVL_PARAM
    xor     edx, edx
    jmp     level_mk_raw

# level_is_zero(edi=l) -> eax (0/1)
.globl level_is_zero
level_is_zero:
    test    edi, edi
    jz      .Lliz_yes
    mov     eax, edi
    shl     eax, 4
    mov     ecx, [r15 + rax + LEVEL_ARENA]
    cmp     ecx, LVL_MAX
    je      .Lliz_max
    cmp     ecx, LVL_IMAX
    je      .Lliz_imax
    xor     eax, eax
    ret
.Lliz_max:
    push    rbx
    mov     ebx, [r15 + rax + LEVEL_ARENA + 8]
    mov     edi, [r15 + rax + LEVEL_ARENA + 4]
    call    level_is_zero
    test    eax, eax
    jz      .Lliz_no_pop
    mov     edi, ebx
    call    level_is_zero
    pop     rbx
    ret
.Lliz_no_pop:
    xor     eax, eax
    pop     rbx
    ret
.Lliz_imax:
    mov     edi, [r15 + rax + LEVEL_ARENA + 8]
    jmp     level_is_zero
.Lliz_yes:
    mov     eax, 1
    ret

# level_is_nonzero(edi=l) -> eax (0/1)
.globl level_is_nonzero
level_is_nonzero:
    test    edi, edi
    jz      .Llin_no
    mov     eax, edi
    shl     eax, 4
    mov     ecx, [r15 + rax + LEVEL_ARENA]
    cmp     ecx, LVL_SUCC
    je      .Llin_yes
    cmp     ecx, LVL_MAX
    je      .Llin_max
    cmp     ecx, LVL_IMAX
    je      .Llin_imax
.Llin_no:
    xor     eax, eax
    ret
.Llin_yes:
    mov     eax, 1
    ret
.Llin_max:
    push    rbx
    mov     ebx, [r15 + rax + LEVEL_ARENA + 8]
    mov     edi, [r15 + rax + LEVEL_ARENA + 4]
    call    level_is_nonzero
    test    eax, eax
    jnz     .Llin_yes_pop
    mov     edi, ebx
    call    level_is_nonzero
    pop     rbx
    ret
.Llin_yes_pop:
    mov     eax, 1
    pop     rbx
    ret
.Llin_imax:
    mov     edi, [r15 + rax + LEVEL_ARENA + 8]
    jmp     level_is_nonzero

# level_mk_max(edi=l1, esi=l2) -> eax
.globl level_mk_max
level_mk_max:
    test    edi, edi
    jz      .Llmm_ret2
    test    esi, esi
    jz      .Llmm_ret1
    cmp     edi, esi
    je      .Llmm_ret1
    # Check if both are Succ
    mov     eax, edi
    shl     eax, 4
    cmp     dword ptr [r15 + rax + LEVEL_ARENA], LVL_SUCC
    jne     .Llmm_raw
    mov     ecx, esi
    shl     ecx, 4
    cmp     dword ptr [r15 + rcx + LEVEL_ARENA], LVL_SUCC
    jne     .Llmm_raw
    # max(succ a, succ b) = succ(max(a, b))
    push    rbx
    mov     edi, [r15 + rax + LEVEL_ARENA + 4]
    mov     esi, [r15 + rcx + LEVEL_ARENA + 4]
    call    level_mk_max
    mov     edi, eax
    call    level_mk_succ
    pop     rbx
    ret
.Llmm_raw:
    mov     edx, esi
    mov     esi, edi
    mov     edi, LVL_MAX
    jmp     level_mk_raw
.Llmm_ret1:
    mov     eax, edi
    ret
.Llmm_ret2:
    mov     eax, esi
    ret

# level_mk_imax(edi=l1, esi=l2) -> eax
# Zero-spill O(1) fast path via LEVEL_NORM[l2] for Zero / Succ / Param!
.globl level_mk_imax
level_mk_imax:
    test    esi, esi
    jz      .Llmi_ret0_fast
    mov     ecx, esi
    mov     rax, [r15 + rcx * 8 + LEVEL_NORM]
    mov     rdx, rax
    shr     rdx, 32
    test    edx, edx                    # offset > 0 => Succ(...) => definitely nonzero!
    jnz     level_mk_max
    test    eax, eax
    js      .Llmi_complex               # bit 31 set => Max/IMax base
    # l2 is bare Param(u) (neither zero nor nonzero)
    cmp     edi, esi
    je      .Llmi_ret1_fast
    test    edi, edi
    jz      .Llmi_ret2_fast
    mov     edx, esi
    mov     esi, edi
    mov     edi, LVL_IMAX
    jmp     level_mk_raw
.Llmi_ret0_fast:
    xor     eax, eax
    ret
.Llmi_ret1_fast:
    mov     eax, edi
    ret
.Llmi_ret2_fast:
    mov     eax, esi
    ret
.Llmi_complex:
    push    rbx
    push    r12
    mov     ebx, edi                    # l1
    mov     r12d, esi                   # l2
    mov     edi, r12d
    call    level_is_zero
    test    eax, eax
    jnz     .Llmi_zero
    mov     edi, r12d
    call    level_is_nonzero
    test    eax, eax
    jnz     .Llmi_max
    cmp     ebx, r12d
    je      .Llmi_ret1
    test    ebx, ebx
    jz      .Llmi_ret2
    mov     edi, LVL_IMAX
    mov     esi, ebx
    mov     edx, r12d
    call    level_mk_raw
    pop     r12
    pop     rbx
    ret
.Llmi_zero:
    xor     eax, eax
    pop     r12
    pop     rbx
    ret
.Llmi_max:
    mov     edi, ebx
    mov     esi, r12d
    call    level_mk_max
    pop     r12
    pop     rbx
    ret
.Llmi_ret1:
    mov     eax, ebx
    pop     r12
    pop     rbx
    ret
.Llmi_ret2:
    mov     eax, r12d
    pop     r12
    pop     rbx
    ret

# level_has_param(edi=l) -> eax (0/1)
# O(1) fast path via LEVEL_NORM for Zero/Succ^k(Zero)/Param/Succ^k(Param)
.globl level_has_param
level_has_param:
    mov     eax, edi
    mov     eax, [r15 + rax * 8 + LEVEL_NORM]
    test    eax, eax
    jz      .Llhp_no                    # base == 0 => Succ^k(Zero)
    jns     .Llhp_yes                   # bit 31 == 0, base != 0 => Succ^k(Param)
    and     eax, 0x7FFFFFFF             # base is Max or IMax
    shl     eax, 4
.Llhp_bin:
    push    rbx
    mov     ebx, [r15 + rax + LEVEL_ARENA + 8]
    mov     edi, [r15 + rax + LEVEL_ARENA + 4]
    call    level_has_param
    test    eax, eax
    jnz     .Llhp_yes_pop
    mov     edi, ebx
    call    level_has_param
    pop     rbx
    ret
.Llhp_yes_pop:
    mov     eax, 1
    pop     rbx
    ret
.Llhp_no:
    xor     eax, eax
    ret
.Llhp_yes:
    mov     eax, 1
    ret

# level_to_offset(edi=l) -> eax=base, edx=offset (O(1) via LEVEL_NORM)
level_to_offset:
    mov     eax, edi
    mov     rax, [r15 + rax * 8 + LEVEL_NORM]
    mov     rdx, rax
    shr     rdx, 32
    and     eax, 0x7FFFFFFF
    ret

# level_subst_param(edi=l, esi=param_name, edx=val_lvl) -> eax
level_subst_param:
    test    edi, edi
    jz      .Llsp_ret0
    push    rbx
    push    r12
    push    r13
    mov     ebx, edi
    mov     r12d, esi
    mov     r13d, edx
    mov     eax, ebx
    shl     eax, 4
    mov     ecx, [r15 + rax + LEVEL_ARENA]
    cmp     ecx, LVL_PARAM
    je      .Llsp_param
    cmp     ecx, LVL_SUCC
    je      .Llsp_succ
    cmp     ecx, LVL_MAX
    je      .Llsp_max
    cmp     ecx, LVL_IMAX
    je      .Llsp_imax
    mov     eax, ebx
    jmp     .Llsp_done
.Llsp_param:
    cmp     [r15 + rax + LEVEL_ARENA + 4], r12d
    je      .Llsp_hit
    mov     eax, ebx
    jmp     .Llsp_done
.Llsp_hit:
    mov     eax, r13d
    jmp     .Llsp_done
.Llsp_succ:
    mov     edi, [r15 + rax + LEVEL_ARENA + 4]
    mov     esi, r12d
    mov     edx, r13d
    call    level_subst_param
    mov     edi, eax
    call    level_mk_succ
    jmp     .Llsp_done
.Llsp_max:
    push    qword ptr [r15 + rax + LEVEL_ARENA + 8] # save b in low 32
    mov     edi, [r15 + rax + LEVEL_ARENA + 4]
    mov     esi, r12d
    mov     edx, r13d
    call    level_subst_param
    pop     rdi
    push    rax
    mov     edi, edi
    mov     esi, r12d
    mov     edx, r13d
    call    level_subst_param
    pop     rdi
    mov     esi, eax
    call    level_mk_max
    jmp     .Llsp_done
.Llsp_imax:
    push    qword ptr [r15 + rax + LEVEL_ARENA + 8]
    mov     edi, [r15 + rax + LEVEL_ARENA + 4]
    mov     esi, r12d
    mov     edx, r13d
    call    level_subst_param
    pop     rdi
    push    rax
    mov     edi, edi
    mov     esi, r12d
    mov     edx, r13d
    call    level_subst_param
    pop     rdi
    mov     esi, eax
    call    level_mk_imax
.Llsp_done:
    pop     r13
    pop     r12
    pop     rbx
    ret
.Llsp_ret0:
    xor     eax, eax
    ret

# level_normalize(edi=l) -> eax
.globl level_normalize
level_normalize:
    test    edi, edi
    jz      .Lln_zero
    push    rbx
    push    r12
    mov     eax, edi
    shl     eax, 4
    mov     ecx, [r15 + rax + LEVEL_ARENA]
    cmp     ecx, LVL_SUCC
    je      .Lln_succ
    cmp     ecx, LVL_MAX
    je      .Lln_max
    cmp     ecx, LVL_IMAX
    je      .Lln_imax
    mov     eax, edi
    pop     r12
    pop     rbx
    ret
.Lln_succ:
    mov     edi, [r15 + rax + LEVEL_ARENA + 4]
    call    level_normalize
    mov     edi, eax
    call    level_mk_succ
    pop     r12
    pop     rbx
    ret
.Lln_max:
    mov     ebx, [r15 + rax + LEVEL_ARENA + 8]
    mov     edi, [r15 + rax + LEVEL_ARENA + 4]
    call    level_normalize
    mov     r12d, eax
    mov     edi, ebx
    call    level_normalize
    mov     edi, r12d
    mov     esi, eax
    call    level_mk_max
    pop     r12
    pop     rbx
    ret
.Lln_imax:
    mov     ebx, [r15 + rax + LEVEL_ARENA + 8]
    mov     edi, [r15 + rax + LEVEL_ARENA + 4]
    call    level_normalize
    mov     r12d, eax
    mov     edi, ebx
    call    level_normalize
    mov     edi, r12d
    mov     esi, eax
    call    level_mk_imax
    pop     r12
    pop     rbx
    ret
.Lln_zero:
    xor     eax, eax
    ret

# level_is_geq_core(edi=l1, esi=l2, edx=balance) -> eax (0/1)
# Returns 1 iff l1 + balance >= l2 for all assignments (balance is signed i32).
# Branchless O(1) fast path via packed LEVEL_NORM[id] (Lab 6 Exp C).
level_is_geq_core:
    mov     eax, edi
    mov     ecx, esi
    mov     rax, [r15 + rax * 8 + LEVEL_NORM]
    mov     rcx, [r15 + rcx * 8 + LEVEL_NORM]
    mov     r8d, eax
    or      r8d, ecx
    test    r8d, r8d
    js      .Lgq_slow
    # Both l1 and l2 are simple Succ^k(Zero/Param): 100% branchless, zero stack spills!
    cmp     eax, ecx                    # base1 == base2
    sete    r8b
    test    ecx, ecx                    # base2 == 0
    sete    r9b
    or      r8b, r9b                    # (base1 == base2) | (base2 == 0)
    shr     rax, 32                     # off1
    shr     rcx, 32                     # off2
    sub     eax, ecx                    # off1 - off2
    add     eax, edx                    # net_bal = off1 - off2 + balance
    cmp     eax, 0
    setge   r9b                         # net_bal >= 0
    and     r8b, r9b
    movzx   eax, r8b
    ret

.Lgq_slow:
    push    rbx
    push    r12
    push    r13
    push    r14
    # Already stripped Succ offsets via LEVEL_NORM!
    mov     r12d, eax
    and     r12d, 0x7FFFFFFF            # base1
    mov     r13d, ecx
    and     r13d, 0x7FFFFFFF            # base2
    shr     rax, 32                     # off1
    shr     rcx, 32                     # off2
    sub     eax, ecx                    # off1 - off2
    lea     r14d, [edx + eax]           # balance' = balance + off1 - off2

    # If l2 == Zero && balance >= 0 -> true
    test    r13d, r13d
    jnz     .Lgq_chk_eq
    cmp     r14d, 0
    jge     .Lgq_yes

.Lgq_chk_eq:
    # If l1 == l2 -> balance >= 0
    cmp     r12d, r13d
    jne     .Lgq_chk_l1_zero
    cmp     r14d, 0
    jge     .Lgq_yes
    jmp     .Lgq_no

.Lgq_chk_l1_zero:
    # If l1 == Zero && balance < 0 -> false (since l2 >= 0, 0 + balance < 0 <= l2)
    test    r12d, r12d
    jnz     .Lgq_tags
    cmp     r14d, 0
    jl      .Lgq_no

.Lgq_tags:
    mov     eax, r13d
    shl     eax, 4
    mov     ebx, [r15 + rax + LEVEL_ARENA]      # tag2

    # If l2 == Max(a, b): need (l1 + bal >= a) && (l1 + bal >= b)
    cmp     ebx, LVL_MAX
    je      .Lgq_l2_max
    # If l2 == IMax(a, b): case split on b (if Param, test b=0 and b=succ b)
    cmp     ebx, LVL_IMAX
    je      .Lgq_l2_imax

    mov     eax, r12d
    shl     eax, 4
    mov     ecx, [r15 + rax + LEVEL_ARENA]      # tag1
    # If l1 == Max(a, b): true if (a + bal >= l2) || (b + bal >= l2)
    cmp     ecx, LVL_MAX
    je      .Lgq_l1_max
    # If l1 == IMax(a, b): case split on b
    cmp     ecx, LVL_IMAX
    je      .Lgq_l1_imax

    # Otherwise l1, l2 are distinct Zero/Param -> false (already checked l1==l2 and l2==Zero)
    jmp     .Lgq_no

.Lgq_l2_max:
    push    qword ptr [r15 + rax + LEVEL_ARENA + 8]
    mov     edi, r12d
    mov     esi, [r15 + rax + LEVEL_ARENA + 4]
    mov     edx, r14d
    call    level_is_geq_core
    pop     rsi
    test    eax, eax
    jz      .Lgq_no
    mov     edi, r12d
    mov     esi, esi
    mov     edx, r14d
    call    level_is_geq_core
    jmp     .Lgq_ret

.Lgq_l1_max:
    push    qword ptr [r15 + rax + LEVEL_ARENA + 8]
    mov     edi, [r15 + rax + LEVEL_ARENA + 4]
    mov     esi, r13d
    mov     edx, r14d
    call    level_is_geq_core
    pop     rdi
    test    eax, eax
    jnz     .Lgq_yes
    mov     edi, edi
    mov     esi, r13d
    mov     edx, r14d
    call    level_is_geq_core
    jmp     .Lgq_ret

# Helper: level_find_param(edi=l) -> eax (param_name or 0)
level_find_param:
    test    edi, edi
    jz      .Llfp_0
    mov     eax, edi
    shl     eax, 4
    mov     ecx, [r15 + rax + LEVEL_ARENA]
    cmp     ecx, LVL_PARAM
    je      .Llfp_hit
    cmp     ecx, LVL_IMAX
    je      .Llfp_imax
    cmp     ecx, LVL_MAX
    je      .Llfp_max
    cmp     ecx, LVL_SUCC
    je      .Llfp_succ
.Llfp_0:
    xor     eax, eax
    ret
.Llfp_hit:
    mov     eax, [r15 + rax + LEVEL_ARENA + 4]
    ret
.Llfp_imax:
    mov     edi, [r15 + rax + LEVEL_ARENA + 8]
    jmp     level_find_param
.Llfp_succ:
    mov     edi, [r15 + rax + LEVEL_ARENA + 4]
    jmp     level_find_param
.Llfp_max:
    push    rbx
    mov     ebx, [r15 + rax + LEVEL_ARENA + 8]
    mov     edi, [r15 + rax + LEVEL_ARENA + 4]
    call    level_find_param
    test    eax, eax
    jnz     .Llfp_ret
    mov     edi, ebx
    call    level_find_param
.Llfp_ret:
    pop     rbx
    ret

.Lgq_l2_imax:
    # l2 = imax(a, b). Find a Param inside b to split p -> 0 and p -> succ(p).
    mov     edi, [r15 + rax + LEVEL_ARENA + 8]  # b
    call    level_find_param
    test    eax, eax
    jz      .Lgq_no
    mov     ebx, eax                            # param_name
    jmp     .Lgq_split_param

.Lgq_l1_imax:
    # l1 = imax(a, b). Find a Param inside b to split p -> 0 and p -> succ(p).
    mov     edi, [r15 + rax + LEVEL_ARENA + 8]  # b
    call    level_find_param
    test    eax, eax
    jz      .Lgq_no
    mov     ebx, eax                            # param_name

.Lgq_split_param:
    # Case 1: param ebx = 0
    mov     edi, r12d
    mov     esi, ebx
    xor     edx, edx
    call    level_subst_param
    push    rax
    mov     edi, r13d
    mov     esi, ebx
    xor     edx, edx
    call    level_subst_param
    pop     rdi
    mov     esi, eax
    mov     edx, r14d
    call    level_is_geq_core
    test    eax, eax
    jz      .Lgq_no

    # Case 2: param ebx = succ(param(ebx))
    mov     edi, ebx
    call    level_mk_param
    mov     edi, eax
    call    level_mk_succ
    mov     r8d, eax
    push    r8
    mov     edi, r12d
    mov     esi, ebx
    mov     edx, r8d
    call    level_subst_param
    pop     r8
    push    rax
    mov     edi, r13d
    mov     esi, ebx
    mov     edx, r8d
    call    level_subst_param
    pop     rdi
    mov     esi, eax
    mov     edx, r14d
    call    level_is_geq_core
    jmp     .Lgq_ret

.Lgq_yes:
    mov     eax, 1
    jmp     .Lgq_ret
.Lgq_no:
    xor     eax, eax
.Lgq_ret:
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    ret

# level_is_equiv(edi=l1, esi=l2) -> eax (0/1)
# Hash-consed simple levels (bit 31 == 0 in LEVEL_NORM) are canonical, so
# distinct simple LevelIds are immediately non-equivalent in 6 instructions!
.globl level_is_equiv
level_is_equiv:
    cmp     edi, esi
    je      .Llie_yes
    mov     eax, edi
    mov     ecx, esi
    mov     eax, [r15 + rax * 8 + LEVEL_NORM]
    or      eax, [r15 + rcx * 8 + LEVEL_NORM]
    test    eax, eax
    jns     .Llie_no_fast
    push    rbx
    push    r12
    mov     ebx, edi
    mov     r12d, esi
    xor     edx, edx
    call    level_is_geq_core
    test    eax, eax
    jz      .Llie_no
    mov     edi, r12d
    mov     esi, ebx
    xor     edx, edx
    call    level_is_geq_core
    pop     r12
    pop     rbx
    ret
.Llie_no:
    xor     eax, eax
    pop     r12
    pop     rbx
    ret
.Llie_no_fast:
    xor     eax, eax
    ret
.Llie_yes:
    mov     eax, 1
    ret

# level_subst(edi=l, esi=params_off, edx=args_off, ecx=len) -> eax
.globl level_subst
level_subst:
    test    edi, edi
    jz      .Lls_ret0
    test    ecx, ecx
    jz      .Lls_ret_self
    push    rbx
    push    r12
    push    r13
    push    r14
    mov     ebx, edi                    # l
    mov     r12d, esi                   # params_off (arena byte offset)
    mov     r13d, edx                   # args_off (arena byte offset)
    mov     r14d, ecx                   # len

    mov     eax, ebx
    shl     eax, 4
    mov     ecx, [r15 + rax + LEVEL_ARENA]
    cmp     ecx, LVL_PARAM
    je      .Lls_param
    cmp     ecx, LVL_SUCC
    je      .Lls_succ
    cmp     ecx, LVL_MAX
    je      .Lls_max
    cmp     ecx, LVL_IMAX
    je      .Lls_imax
    mov     eax, ebx
    jmp     .Lls_done

.Lls_param:
    mov     edx, [r15 + rax + LEVEL_ARENA + 4]  # param_name
    xor     r8d, r8d
.Lls_pfind:
    cmp     r8d, r14d
    jae     .Lls_pnotfound
    lea     r9d, [r12d + r8d * 4]
    cmp     [r15 + r9], edx
    je      .Lls_phit
    inc     r8d
    jmp     .Lls_pfind
.Lls_phit:
    lea     r9d, [r13d + r8d * 4]
    mov     eax, [r15 + r9]
    jmp     .Lls_done
.Lls_pnotfound:
    mov     eax, ebx
    jmp     .Lls_done

.Lls_succ:
    mov     edi, [r15 + rax + LEVEL_ARENA + 4]
    mov     esi, r12d
    mov     edx, r13d
    mov     ecx, r14d
    call    level_subst
    mov     edi, eax
    call    level_mk_succ
    jmp     .Lls_done

.Lls_max:
    push    qword ptr [r15 + rax + LEVEL_ARENA + 8]
    mov     edi, [r15 + rax + LEVEL_ARENA + 4]
    mov     esi, r12d
    mov     edx, r13d
    mov     ecx, r14d
    call    level_subst
    pop     rdi
    push    rax
    mov     edi, edi
    mov     esi, r12d
    mov     edx, r13d
    mov     ecx, r14d
    call    level_subst
    pop     rdi
    mov     esi, eax
    call    level_mk_max
    jmp     .Lls_done

.Lls_imax:
    push    qword ptr [r15 + rax + LEVEL_ARENA + 8]
    mov     edi, [r15 + rax + LEVEL_ARENA + 4]
    mov     esi, r12d
    mov     edx, r13d
    mov     ecx, r14d
    call    level_subst
    pop     rdi
    push    rax
    mov     edi, edi
    mov     esi, r12d
    mov     edx, r13d
    mov     ecx, r14d
    call    level_subst
    pop     rdi
    mov     esi, eax
    call    level_mk_imax

.Lls_done:
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    ret
.Lls_ret0:
    xor     eax, eax
    ret
.Lls_ret_self:
    mov     eax, edi
    ret

# =============================================================================
# EXPR ARENA & HASH-CONSING
# Node (32B) at EXPR_ARENA + (id << 5):
#   +0 tag, +4 a, +8 b, +12 c, +16 d, +20 hash, +24 loose_bvar_range, +28 flags
# =============================================================================

expr_ht_grow:
    push    rbx
    push    r12
    mov     eax, [rip + g_expr_ht_mask]
    cmp     eax, 0x3FFFFFF
    jae     .Lehg_done
    lea     ebx, [eax * 2 + 1]
    mov     [rip + g_expr_ht_mask], ebx
    mov     ecx, ebx
    inc     ecx
    cmp     ecx, 0x3FFFFFF
    jbe     .Lehg_z
    mov     ecx, 0x3FFFFFF
.Lehg_z:
    lea     rdi, [r15 + EXPR_HT]
    xor     eax, eax
    rep     stosd
    mov     r12d, [rip + g_expr_cnt]
    mov     edx, 1
.Lehg_reins:
    cmp     edx, r12d
    jae     .Lehg_done
    mov     eax, edx
    shl     rax, 4
    mov     r8, [rip + g_expr_cold]
    mov     r8d, [r8 + rax + 4]
    mov     r10d, r8d
    and     r10d, 0xFC000000
    or      r10d, edx                           # packed (fp7 | id25)
    and     r8d, ebx
.Lehg_probe:
    cmp     r8d, 0x3FFFFFE
    jbe     .Lehg_p2
    xor     r8d, r8d
.Lehg_p2:
    lea     r9, [r8 * 4]
    cmp     dword ptr [r15 + r9 + EXPR_HT], 0
    je      .Lehg_put
    inc     r8d
    and     r8d, ebx
    jmp     .Lehg_probe
.Lehg_put:
    mov     [r15 + r9 + EXPR_HT], r10d
    inc     edx
    jmp     .Lehg_reins
.Lehg_done:
    pop     r12
    pop     rbx
    ret

# -----------------------------------------------------------------------------
# expr_reclaim_fast(edi=mark)
# O(1) zero-COW reclaim! Because all transient Exprs (id >= g_decl_mark) are
# stored exclusively in TRANS_APP_HT / TRANS_EXPR_HT and NEVER written to the
# 256 MiB global EXPR_HT, reclaim is a pure O(1) watermark reset + epoch bump!
# -----------------------------------------------------------------------------
.globl expr_reclaim_fast
expr_reclaim_fast:
    mov     eax, [rip + g_expr_cnt]
    cmp     eax, edi
    jbe     .Lerf_noop
    test    edi, edi
    jnz     .Lerf_go
    mov     edi, 1
.Lerf_go:
    mov     [rip + g_expr_cnt], edi
    inc     dword ptr [rip + g_trans_app_epoch]
    inc     dword ptr [rip + g_trans_expr_epoch]
    mov     dword ptr [rip + g_trans_app_cnt], 0
    mov     dword ptr [rip + g_trans_expr_cnt], 0
    mov     dword ptr [rip + g_trans_app_mask], 0x3FFF
    mov     dword ptr [rip + g_trans_app_shift], 50
    mov     dword ptr [rip + g_trans_expr_mask], 0x1FFF
    inc     dword ptr [rip + g_trans_epoch]
    inc     dword ptr [rip + g_inst1_epoch]
    inc     dword ptr [rip + g_sl_epoch]
    mov     eax, [rip + g_lctx_next_id]
    mov     [rip + g_lctx_reclaim_gen], eax
.Lerf_noop:
    ret

# trans_app_ht_grow(): doubles TRANS_APP_HT (up to 8M slots) and re-inserts
# all transient EXPR_APP nodes in [g_decl_mark .. g_expr_cnt). Zero memset!
trans_app_ht_grow:
    push    rbx
    push    r12
    push    r13
    push    r14
    mov     eax, [rip + g_trans_app_mask]
    cmp     eax, 0x7FFFFF
    jb      .Ltahg_grow
    # At max 8M capacity: O(1) epoch bump clears table so linear probe can never hang!
    inc     dword ptr [rip + g_trans_app_epoch]
    mov     dword ptr [rip + g_trans_app_cnt], 0
    jmp     .Ltahg_done
.Ltahg_grow:
    lea     ebx, [eax * 4 + 3]          # 4x growth (halves rehashes!), clamped to 0x7FFFFF
    cmp     ebx, 0x7FFFFF
    jbe     .Ltahg_mask_ok
    mov     ebx, 0x7FFFFF
.Ltahg_mask_ok:
    mov     [rip + g_trans_app_mask], ebx
    dec     dword ptr [rip + g_trans_app_shift]
    mov     r12d, [rip + g_trans_app_epoch]
    inc     r12d
    mov     [rip + g_trans_app_epoch], r12d
    mov     r13d, [rip + g_decl_mark]
    mov     r14d, [rip + g_expr_cnt]
    xor     r8d, r8d                    # new_cnt = 0
.Ltahg_lp:
    cmp     r13d, r14d
    jae     .Ltahg_fin
    mov     rax, r13
    shl     rax, 4
    cmp     byte ptr [r15 + rax + EXPR_ARENA], EXPR_APP
    jne     .Ltahg_next
    mov     r10, [r15 + rax + EXPR_ARENA + 4]   # packed (arg << 32) | fn
    mov     eax, 0x9E3779B9
    crc32   rax, r10
    and     eax, ebx
.Ltahg_probe:
    mov     rdx, rax
    shl     rdx, 4
    cmp     [r15 + rdx + TRANS_APP_HT + 12], r12d
    jne     .Ltahg_put
    inc     eax
    and     eax, ebx
    jmp     .Ltahg_probe
.Ltahg_put:
    mov     [r15 + rdx + TRANS_APP_HT],      r10
    mov     [r15 + rdx + TRANS_APP_HT + 8],  r13d
    mov     [r15 + rdx + TRANS_APP_HT + 12], r12d
    inc     r8d
.Ltahg_next:
    inc     r13d
    jmp     .Ltahg_lp
.Ltahg_fin:
    mov     [rip + g_trans_app_cnt], r8d
.Ltahg_done:
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    ret

# trans_expr_ht_grow(): doubles TRANS_EXPR_HT (up to 8M slots) and re-inserts
# all non-App transient Expr nodes in [g_decl_mark .. g_expr_cnt). Zero memset!
trans_expr_ht_grow:
    push    rbx
    push    r12
    push    r13
    push    r14
    mov     eax, [rip + g_trans_expr_mask]
    cmp     eax, 0x7FFFFF
    jb      .Ltehg_grow
    # At max 8M capacity: O(1) epoch bump clears table so linear probe can never hang!
    inc     dword ptr [rip + g_trans_expr_epoch]
    mov     dword ptr [rip + g_trans_expr_cnt], 0
    jmp     .Ltehg_done
.Ltehg_grow:
    lea     ebx, [eax * 4 + 3]          # 4x growth, clamped to 0x7FFFFF
    cmp     ebx, 0x7FFFFF
    jbe     .Ltehg_mask_ok
    mov     ebx, 0x7FFFFF
.Ltehg_mask_ok:
    mov     [rip + g_trans_expr_mask], ebx
    mov     r12d, [rip + g_trans_expr_epoch]
    inc     r12d
    mov     [rip + g_trans_expr_epoch], r12d
    mov     r13d, [rip + g_decl_mark]
    mov     r14d, [rip + g_expr_cnt]
    xor     r8d, r8d                    # new_cnt = 0
.Ltehg_lp:
    cmp     r13d, r14d
    jae     .Ltehg_fin
    mov     rax, r13
    shl     rax, 4
    cmp     byte ptr [r15 + rax + EXPR_ARENA], EXPR_APP
    je      .Ltehg_next
    mov     rcx, [rip + g_expr_cold]
    mov     ecx, [rcx + rax + 4]                # hash in Cold +4
    mov     r9d, ecx
    and     r9d, 0xFC000000
    or      r9d, r13d                   # fp7 | id25
    and     ecx, ebx
.Ltehg_probe:
    lea     rdx, [rcx * 8]
    cmp     [r15 + rdx + TRANS_EXPR_HT + 4], r12d
    jne     .Ltehg_put
    inc     ecx
    and     ecx, ebx
    jmp     .Ltehg_probe
.Ltehg_put:
    mov     [r15 + rdx + TRANS_EXPR_HT],     r9d
    mov     [r15 + rdx + TRANS_EXPR_HT + 4], r12d
    inc     r8d
.Ltehg_next:
    inc     r13d
    jmp     .Ltehg_lp
.Ltehg_fin:
    mov     [rip + g_trans_expr_cnt], r8d
.Ltehg_done:
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    ret

# Helper: u32_arr_eq(edi=off1, esi=off2, edx=len) -> eax (0/1)
u32_arr_eq:
    cmp     edi, esi
    je      .Luae_yes
    xor     ecx, ecx
.Luae_loop:
    cmp     ecx, edx
    jae     .Luae_yes
    lea     r8d, [edi + ecx * 4]
    lea     r9d, [esi + ecx * 4]
    mov     eax, [r15 + r8]
    cmp     eax, [r15 + r9]
    jne     .Luae_no
    inc     ecx
    jmp     .Luae_loop
.Luae_yes:
    mov     eax, 1
    ret
.Luae_no:
    xor     eax, eax
    ret

# expr_intern_core(edi=tag, esi=a, edx=b, ecx=c, r8d=d, r9d=hash,
#                  [rsp+8]=lbr, [rsp+16]=flags) -> eax (ExprId)
# Note: Caller pushes flags, then lbr, then calls expr_intern_core (16B aligned).
expr_intern_core:
    push    rbp
    mov     rbp, rsp
    push    rbx
    push    r12
    push    r13
    push    r14
    sub     rsp, 32
    # [rbp+16] = lbr, [rbp+24] = flags
    # Pack (tag, a, b, c) into xmm0 via pinsrd & (hash<<32)|d as 1 qword store (zero store-fwd stalls!)
    mov     [rbp - 64], edi             # tag
    mov     [rbp - 60], esi             # a
    mov     [rbp - 56], edx             # b
    mov     [rbp - 52], ecx             # c
    mov     r14d, r9d                   # hash
    mov     eax, r9d
    shl     rax, 32
    mov     r9d, r8d                    # zero-extend d
    or      rax, r9
    mov     [rbp - 48], rax             # qword (hash << 32) | d
    # Pack header_u32 = tag | ((flags & 3) << 8) | ((binfo if Lam/Forall) << 10)
    #                 | (min(lbr,255) << 16) | (min(flags>>2,255) << 24)
    mov     eax, [rbp + 24]             # flags
    and     eax, 3
    shl     eax, 8
    or      eax, edi
    cmp     edi, EXPR_LAM
    je      .Leic_hdr_bi
    cmp     edi, EXPR_FORALL
    jne     .Leic_hdr_nobi
.Leic_hdr_bi:
    mov     r10d, r8d
    shl     r10d, 10
    or      eax, r10d
.Leic_hdr_nobi:
    mov     r10d, [rbp + 16]            # lbr
    cmp     r10d, 255
    jb      .Leic_lbr_ok
    mov     r10d, 255
.Leic_lbr_ok:
    shl     r10d, 16
    or      eax, r10d
    mov     r10d, [rbp + 24]            # flags -> max_fvar = flags >> 2
    shr     r10d, 2
    cmp     r10d, 255
    jb      .Leic_fv_ok
    mov     r10d, 255
.Leic_fv_ok:
    shl     r10d, 24
    or      eax, r10d
    movd    xmm0, eax
    pinsrd  xmm0, esi, 1
    pinsrd  xmm0, edx, 2
    pinsrd  xmm0, ecx, 3

    # Zero-COW Transient Mode: when g_decl_mark != 0xFFFFFFFF, NEVER write to EXPR_HT!
    mov     eax, [rip + g_decl_mark]
    cmp     eax, 0xFFFFFFFF
    jne     .Leic_trans_mode

    # Direct Arena Populate (Phase 1): skip 256 MiB EXPR_HT completely; built in parallel after merge!
    cmp     dword ptr [rip + g_p1_direct], 0
    jne     .Leic_insert

    mov     eax, [rip + g_expr_cnt]
    shl     eax, 1
    cmp     eax, [rip + g_expr_ht_mask]
    jbe     .Leic_probe_init
    call    expr_ht_grow

.Leic_probe_init:
    mov     ebx, r14d
    and     ebx, [rip + g_expr_ht_mask]
.Leic_probe:
    cmp     ebx, 0x3FFFFFE
    jbe     .Leic_p2
    xor     ebx, ebx
.Leic_p2:
    lea     r10, [rbx * 4]
    mov     r12d, [r15 + r10 + EXPR_HT]
    test    r12d, r12d
    jz      .Leic_insert
    # 6-bit hash fingerprint check BEFORE touching EXPR_ARENA!
    mov     eax, r12d
    xor     eax, r14d
    test    eax, 0xFC000000
    jnz     .Leic_next
    and     r12d, 0x03FFFFFF
    mov     r13, r12
    shl     r13, 4
    mov     eax, [rbp - 64]
    cmp     eax, EXPR_CONST
    je      .Leic_eq_const
    cmp     eax, EXPR_LIT_STR
    je      .Leic_eq_str
    cmp     eax, EXPR_LIT_NAT
    je      .Leic_eq_nat

    # SSE2 16B Hot structural equality (ZERO Cold read for all tags except Let!)
    movdqa  xmm1, [r15 + r13 + EXPR_ARENA]
    pcmpeqd xmm1, xmm0
    pmovmskb ecx, xmm1
    cmp     ecx, 0xFFFF
    jne     .Leic_next
    cmp     eax, EXPR_LET
    jne     .Leic_hit
    mov     r10, [rip + g_expr_cold]
    mov     eax, [rbp - 48]
    cmp     [r10 + r13], eax
    je      .Leic_hit
    jmp     .Leic_next

.Leic_eq_const:
    cmp     byte ptr [r15 + r13 + EXPR_ARENA], EXPR_CONST
    jne     .Leic_next
    mov     ecx, [rbp - 60]             # name
    cmp     [r15 + r13 + EXPR_ARENA + 4], ecx
    jne     .Leic_next
    mov     edx, [rbp - 52]             # lvls_len
    cmp     [r15 + r13 + EXPR_ARENA + 12], edx
    jne     .Leic_next
    test    edx, edx
    jz      .Leic_hit
    mov     edi, [r15 + r13 + EXPR_ARENA + 8]
    mov     esi, [rbp - 56]
    call    u32_arr_eq
    test    eax, eax
    jnz     .Leic_hit
    jmp     .Leic_next

.Leic_eq_str:
    cmp     byte ptr [r15 + r13 + EXPR_ARENA], EXPR_LIT_STR
    jne     .Leic_next
    mov     edi, [r15 + r13 + EXPR_ARENA + 4]
    mov     esi, [rbp - 60]
    call    str_eq_arena
    test    eax, eax
    jnz     .Leic_hit
    jmp     .Leic_next

.Leic_eq_nat:
    cmp     byte ptr [r15 + r13 + EXPR_ARENA], EXPR_LIT_NAT
    jne     .Leic_next
    mov     edx, [rbp - 52]             # c (0 for <=64b, else num_limbs)
    cmp     [r15 + r13 + EXPR_ARENA + 12], edx
    jne     .Leic_next
    test    edx, edx
    jnz     .Leic_eq_nat_big
    mov     rax, [rbp - 60]
    cmp     [r15 + r13 + EXPR_ARENA + 4], rax
    je      .Leic_hit
    jmp     .Leic_next
.Leic_eq_nat_big:
    mov     edi, [r15 + r13 + EXPR_ARENA + 4]
    mov     esi, [rbp - 60]
    call    u32_arr_eq
    test    eax, eax
    jnz     .Leic_hit
    jmp     .Leic_next

.Leic_next:
    inc     ebx
    and     ebx, [rip + g_expr_ht_mask]
    jmp     .Leic_probe

# --- Zero-COW Transient Mode (g_decl_mark != 0xFFFFFFFF) ---
# 1. Probe L2/L3-resident TRANS_EXPR_HT FIRST (holds both transient exprs AND cached persistent hits!).
# 2. On miss, if all children < g_decl_mark, read-only probe persistent EXPR_HT; on hit, cache in TRANS_EXPR_HT!
# 3. Otherwise allocate in EXPR_ARENA and insert into TRANS_EXPR_HT.
.Leic_trans_mode:
    mov     eax, [rip + g_trans_expr_cnt]
    shl     eax, 1
    cmp     eax, [rip + g_trans_expr_mask]
    jbe     .Leic_tht_go
    call    trans_expr_ht_grow
.Leic_tht_go:
    mov     ebx, r14d
    and     ebx, [rip + g_trans_expr_mask]
.Leic_tht_probe:
    lea     r10, [rbx * 8]
    mov     eax, [r15 + r10 + TRANS_EXPR_HT + 4]
    cmp     eax, [rip + g_trans_expr_epoch]
    jne     .Leic_tht_miss
    mov     r12d, [r15 + r10 + TRANS_EXPR_HT]
    mov     eax, r12d
    xor     eax, r14d
    test    eax, 0xFC000000
    jnz     .Leic_tht_next
    and     r12d, 0x03FFFFFF
    mov     r13, r12
    shl     r13, 4
    mov     eax, [rbp - 64]
    cmp     eax, EXPR_CONST
    je      .Leic_tht_const
    cmp     eax, EXPR_LIT_STR
    je      .Leic_tht_str
    cmp     eax, EXPR_LIT_NAT
    je      .Leic_tht_nat
    movdqa  xmm1, [r15 + r13 + EXPR_ARENA]
    pcmpeqd xmm1, xmm0
    pmovmskb ecx, xmm1
    cmp     ecx, 0xFFFF
    jne     .Leic_tht_next
    cmp     eax, EXPR_LET
    jne     .Leic_hit
    mov     r10, [rip + g_expr_cold]
    mov     eax, [rbp - 48]
    cmp     [r10 + r13], eax
    je      .Leic_hit
    jmp     .Leic_tht_next
.Leic_tht_const:
    cmp     byte ptr [r15 + r13 + EXPR_ARENA], EXPR_CONST
    jne     .Leic_tht_next
    mov     ecx, [rbp - 60]
    cmp     [r15 + r13 + EXPR_ARENA + 4], ecx
    jne     .Leic_tht_next
    mov     edx, [rbp - 52]
    cmp     [r15 + r13 + EXPR_ARENA + 12], edx
    jne     .Leic_tht_next
    test    edx, edx
    jz      .Leic_hit
    mov     edi, [r15 + r13 + EXPR_ARENA + 8]
    mov     esi, [rbp - 56]
    call    u32_arr_eq
    test    eax, eax
    jnz     .Leic_hit
    jmp     .Leic_tht_next
.Leic_tht_str:
    cmp     byte ptr [r15 + r13 + EXPR_ARENA], EXPR_LIT_STR
    jne     .Leic_tht_next
    mov     edi, [r15 + r13 + EXPR_ARENA + 4]
    mov     esi, [rbp - 60]
    call    str_eq_arena
    test    eax, eax
    jnz     .Leic_hit
    jmp     .Leic_tht_next
.Leic_tht_nat:
    cmp     byte ptr [r15 + r13 + EXPR_ARENA], EXPR_LIT_NAT
    jne     .Leic_tht_next
    mov     edx, [rbp - 52]
    cmp     [r15 + r13 + EXPR_ARENA + 12], edx
    jne     .Leic_tht_next
    test    edx, edx
    jnz     .Leic_tht_nat_big
    mov     rax, [rbp - 60]
    cmp     [r15 + r13 + EXPR_ARENA + 4], rax
    je      .Leic_hit
    jmp     .Leic_tht_next
.Leic_tht_nat_big:
    mov     edi, [r15 + r13 + EXPR_ARENA + 4]
    mov     esi, [rbp - 60]
    call    u32_arr_eq
    test    eax, eax
    jnz     .Leic_hit
.Leic_tht_next:
    inc     ebx
    and     ebx, [rip + g_trans_expr_mask]
    jmp     .Leic_tht_probe

.Leic_tht_miss:
    # rbx = empty slot in TRANS_EXPR_HT; check if persistent EXPR_HT can contain this node
    mov     eax, [rip + g_decl_mark]
    mov     edi, [rbp - 64]             # tag
    cmp     edi, EXPR_LAM
    je      .Leic_chk_bc
    cmp     edi, EXPR_FORALL
    je      .Leic_chk_bc
    cmp     edi, EXPR_LET
    je      .Leic_chk_bcd
    cmp     edi, EXPR_PROJ
    je      .Leic_chk_c
    cmp     edi, EXPR_MDATA
    je      .Leic_chk_a
    cmp     edi, EXPR_FVAR
    je      .Leic_tht_insert
    cmp     edi, EXPR_APP
    je      .Leic_tht_insert
    jmp     .Leic_ro_init
.Leic_chk_bc:
    cmp     [rbp - 56], eax
    jae     .Leic_tht_insert
    cmp     [rbp - 52], eax
    jae     .Leic_tht_insert
    jmp     .Leic_ro_init
.Leic_chk_bcd:
    cmp     [rbp - 56], eax
    jae     .Leic_tht_insert
    cmp     [rbp - 52], eax
    jae     .Leic_tht_insert
    cmp     [rbp - 48], eax
    jae     .Leic_tht_insert
    jmp     .Leic_ro_init
.Leic_chk_c:
    cmp     [rbp - 52], eax
    jae     .Leic_tht_insert
    jmp     .Leic_ro_init
.Leic_chk_a:
    cmp     [rbp - 60], eax
    jae     .Leic_tht_insert

.Leic_ro_init:
    mov     [rbp - 40], ebx             # save empty TRANS_EXPR_HT slot
    mov     ebx, r14d
    and     ebx, [rip + g_expr_ht_mask]
.Leic_ro_probe:
    cmp     ebx, 0x3FFFFFE
    jbe     .Leic_ro_p2
    xor     ebx, ebx
.Leic_ro_p2:
    lea     r10, [rbx * 4]
    mov     r12d, [r15 + r10 + EXPR_HT]
    test    r12d, r12d
    jz      .Leic_ro_miss
    mov     eax, r12d
    xor     eax, r14d
    test    eax, 0xFC000000
    jnz     .Leic_ro_next
    and     r12d, 0x03FFFFFF
    mov     r13, r12
    shl     r13, 4
    mov     eax, [rbp - 64]
    cmp     eax, EXPR_CONST
    je      .Leic_ro_const
    cmp     eax, EXPR_LIT_STR
    je      .Leic_ro_str
    cmp     eax, EXPR_LIT_NAT
    je      .Leic_ro_nat
    movdqa  xmm1, [r15 + r13 + EXPR_ARENA]
    pcmpeqd xmm1, xmm0
    pmovmskb ecx, xmm1
    cmp     ecx, 0xFFFF
    jne     .Leic_ro_next
    cmp     eax, EXPR_LET
    jne     .Leic_ro_hit
    mov     r10, [rip + g_expr_cold]
    mov     eax, [rbp - 48]
    cmp     [r10 + r13], eax
    je      .Leic_ro_hit
    jmp     .Leic_ro_next
.Leic_ro_const:
    cmp     byte ptr [r15 + r13 + EXPR_ARENA], EXPR_CONST
    jne     .Leic_ro_next
    mov     ecx, [rbp - 60]
    cmp     [r15 + r13 + EXPR_ARENA + 4], ecx
    jne     .Leic_ro_next
    mov     edx, [rbp - 52]
    cmp     [r15 + r13 + EXPR_ARENA + 12], edx
    jne     .Leic_ro_next
    test    edx, edx
    jz      .Leic_ro_hit
    mov     edi, [r15 + r13 + EXPR_ARENA + 8]
    mov     esi, [rbp - 56]
    call    u32_arr_eq
    test    eax, eax
    jnz     .Leic_ro_hit
    jmp     .Leic_ro_next
.Leic_ro_str:
    cmp     byte ptr [r15 + r13 + EXPR_ARENA], EXPR_LIT_STR
    jne     .Leic_ro_next
    mov     edi, [r15 + r13 + EXPR_ARENA + 4]
    mov     esi, [rbp - 60]
    call    str_eq_arena
    test    eax, eax
    jnz     .Leic_ro_hit
    jmp     .Leic_ro_next
.Leic_ro_nat:
    cmp     byte ptr [r15 + r13 + EXPR_ARENA], EXPR_LIT_NAT
    jne     .Leic_ro_next
    mov     edx, [rbp - 52]
    cmp     [r15 + r13 + EXPR_ARENA + 12], edx
    jne     .Leic_ro_next
    test    edx, edx
    jnz     .Leic_ro_nat_big
    mov     rax, [rbp - 60]
    cmp     [r15 + r13 + EXPR_ARENA + 4], rax
    je      .Leic_ro_hit
    jmp     .Leic_ro_next
.Leic_ro_nat_big:
    mov     edi, [r15 + r13 + EXPR_ARENA + 4]
    mov     esi, [rbp - 60]
    call    u32_arr_eq
    test    eax, eax
    jnz     .Leic_ro_hit
.Leic_ro_next:
    inc     ebx
    and     ebx, [rip + g_expr_ht_mask]
    jmp     .Leic_ro_probe

.Leic_ro_hit:
    # Cache persistent EXPR_HT hit in L2-hot TRANS_EXPR_HT!
    mov     ebx, [rbp - 40]
    lea     r10, [rbx * 8]
    mov     ecx, r14d
    and     ecx, 0xFC000000
    or      ecx, r12d
    mov     [r15 + r10 + TRANS_EXPR_HT], ecx
    mov     edx, [rip + g_trans_expr_epoch]
    mov     [r15 + r10 + TRANS_EXPR_HT + 4], edx
    inc     dword ptr [rip + g_trans_expr_cnt]
    jmp     .Leic_hit

.Leic_ro_miss:
    mov     ebx, [rbp - 40]             # restore empty TRANS_EXPR_HT slot

.Leic_tht_insert:
    mov     eax, [rip + g_expr_cnt]
    cmp     eax, 46137340
    jae     .Leic_oom
    lea     edx, [eax + 1]
    mov     [rip + g_expr_cnt], edx
    mov     r13, rax
    shl     r13, 4
    movdqa  [r15 + r13 + EXPR_ARENA], xmm0
    mov     r10, [rip + g_expr_cold]
    mov     rcx, [rbp - 48]
    mov     [r10 + r13], rcx
    mov     ecx, [rbp + 24]             # flags (max_fvar in bits 2..31)
    mov     [r10 + r13 + 8], ecx
    mov     ecx, [rbp + 16]             # full 32-bit lbr
    mov     [r10 + r13 + 12], ecx
    lea     r10, [rbx * 8]
    mov     ecx, r14d
    and     ecx, 0xFC000000
    or      ecx, eax
    mov     [r15 + r10 + TRANS_EXPR_HT], ecx
    mov     edx, [rip + g_trans_expr_epoch]
    mov     [r15 + r10 + TRANS_EXPR_HT + 4], edx
    inc     dword ptr [rip + g_trans_expr_cnt]
    jmp     .Leic_ret

.Leic_hit:
    mov     eax, r12d
    jmp     .Leic_ret

.Leic_insert:
    mov     eax, [rip + g_expr_cnt]
    cmp     eax, 46137340
    jae     .Leic_oom
    lea     edx, [eax + 1]
    mov     [rip + g_expr_cnt], edx
    mov     r13, rax
    shl     r13, 4
    movdqa  [r15 + r13 + EXPR_ARENA], xmm0
    mov     r10, [rip + g_expr_cold]
    mov     rcx, [rbp - 48]
    mov     [r10 + r13], rcx
    mov     ecx, [rbp + 24]             # flags (max_fvar in bits 2..31)
    mov     [r10 + r13 + 8], ecx
    mov     ecx, [rbp + 16]             # full 32-bit lbr
    mov     [r10 + r13 + 12], ecx
    cmp     dword ptr [rip + g_p1_direct], 0
    jne     .Leic_p1_direct
    lea     r10, [rbx * 4]
    mov     ecx, r14d
    and     ecx, 0xFC000000
    or      ecx, eax
    mov     [r15 + r10 + EXPR_HT], ecx
    jmp     .Leic_ret
.Leic_p1_direct:
    mov     rcx, [rip + g_p1_aux_base]
    test    rcx, rcx
    jz      .Leic_ret
    mov     edx, [rip + g_p1_nonapp_cnt]
    cmp     edx, 0x1000000
    jae     .Leic_p1_noappend
    mov     [rcx + rdx * 8 + 0x20000000],     r14d
    mov     [rcx + rdx * 8 + 0x20000000 + 4], eax
    inc     edx
    mov     [rip + g_p1_nonapp_cnt], edx
.Leic_p1_noappend:
    mov     edi, eax
    call    p1_update_metadep
    jmp     .Leic_ret

.Leic_oom:
    mov     edi, 1
    mov     esi, eax
    xor     edx, edx
    call    set_error
    xor     eax, eax
.Leic_ret:
    add     rsp, 32
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    pop     rbp
    ret

# --- Expr constructors ---

.section .bss
.align 8
g_bvar_cache:       .space 512      # 64 x (u32 id, u32 epoch)
g_fvar_cache:       .space 1024     # 128 x (u32 id, u32 epoch)
g_sort_cache:       .space 512      # 64 x (u32 id, u32 epoch)
.section .text

# expr_mk_bvar(edi=idx) -> eax
.globl expr_mk_bvar
expr_mk_bvar:
    cmp     edi, 64
    jae     .Lemb_slow
    cmp     dword ptr [rip + g_decl_mark], 0xFFFFFFFF
    je      .Lemb_slow
    lea     rcx, [rip + g_bvar_cache]
    mov     eax, [rcx + rdi * 8 + 4]
    cmp     eax, 1
    je      .Lemb_hit
    mov     edx, [rip + g_trans_epoch]
    shl     edx, 1
    cmp     eax, edx
    jne     .Lemb_slow
.Lemb_hit:
    mov     eax, [rcx + rdi * 8]
    ret
.Lemb_slow:
    push    rbx
    mov     ebx, edi
    imul    edi, ebx, 0x85EBCA6B
    xor     edi, 0x11111111
    call    mix32
    mov     r9d, eax                    # hash
    lea     eax, [ebx + 1]              # lbr = idx + 1
    push    0                           # flags = 0
    push    rax                         # lbr
    mov     edi, EXPR_BVAR
    mov     esi, ebx
    xor     edx, edx
    xor     ecx, ecx
    xor     r8d, r8d
    call    expr_intern_core
    add     rsp, 16
    cmp     ebx, 64
    jae     .Lemb_ret
    mov     ecx, [rip + g_decl_mark]
    cmp     ecx, 0xFFFFFFFF
    je      .Lemb_ret
    test    eax, eax
    jz      .Lemb_ret
    mov     edx, 1
    cmp     eax, ecx
    jb      .Lemb_st
    mov     edx, [rip + g_trans_epoch]
    shl     edx, 1
.Lemb_st:
    lea     rcx, [rip + g_bvar_cache]
    mov     [rcx + rbx * 8], eax
    mov     [rcx + rbx * 8 + 4], edx
.Lemb_ret:
    pop     rbx
    ret

# expr_mk_fvar(edi=fvar_id) -> eax
.globl expr_mk_fvar
expr_mk_fvar:
    cmp     edi, 128
    jae     .Lemf_slow
    cmp     dword ptr [rip + g_decl_mark], 0xFFFFFFFF
    je      .Lemf_slow
    lea     rcx, [rip + g_fvar_cache]
    mov     edx, [rip + g_trans_epoch]
    cmp     [rcx + rdi * 8 + 4], edx
    jne     .Lemf_slow
    mov     eax, [rcx + rdi * 8]
    ret
.Lemf_slow:
    push    rbx
    mov     ebx, edi
    imul    edi, ebx, 0x85EBCA6B
    xor     edi, 0x22222222
    call    mix32
    mov     r9d, eax
    lea     eax, [rbx * 4 + 1]          # flags = (fvar_id << 2) | has_fvar (1)
    push    rax
    push    0                           # lbr = 0
    mov     edi, EXPR_FVAR
    mov     esi, ebx
    xor     edx, edx
    xor     ecx, ecx
    xor     r8d, r8d
    call    expr_intern_core
    add     rsp, 16
    cmp     ebx, 128
    jae     .Lemf_ret
    cmp     dword ptr [rip + g_decl_mark], 0xFFFFFFFF
    je      .Lemf_ret
    test    eax, eax
    jz      .Lemf_ret
    lea     rcx, [rip + g_fvar_cache]
    mov     edx, [rip + g_trans_epoch]
    mov     [rcx + rbx * 8], eax
    mov     [rcx + rbx * 8 + 4], edx
.Lemf_ret:
    pop     rbx
    ret

# expr_mk_sort(edi=lvl) -> eax
.globl expr_mk_sort
expr_mk_sort:
    cmp     edi, 64
    jae     .Lems_slow
    cmp     dword ptr [rip + g_decl_mark], 0xFFFFFFFF
    je      .Lems_slow
    lea     rcx, [rip + g_sort_cache]
    mov     eax, [rcx + rdi * 8 + 4]
    cmp     eax, 1
    je      .Lems_hit
    mov     edx, [rip + g_trans_epoch]
    shl     edx, 1
    cmp     eax, edx
    jne     .Lems_slow
.Lems_hit:
    mov     eax, [rcx + rdi * 8]
    ret
.Lems_slow:
    push    rbx
    push    r12
    mov     ebx, edi
    call    level_has_param
    shl     eax, 1                      # bit 1 = has_level_param
    mov     r12d, eax
    imul    edi, ebx, 0x85EBCA6B
    xor     edi, 0x33333333
    call    mix32
    mov     r9d, eax
    push    r12                         # flags
    push    0                           # lbr
    mov     edi, EXPR_SORT
    mov     esi, ebx
    xor     edx, edx
    xor     ecx, ecx
    xor     r8d, r8d
    call    expr_intern_core
    add     rsp, 16
    cmp     ebx, 64
    jae     .Lems_ret
    mov     ecx, [rip + g_decl_mark]
    cmp     ecx, 0xFFFFFFFF
    je      .Lems_ret
    test    eax, eax
    jz      .Lems_ret
    mov     edx, 1
    cmp     eax, ecx
    jb      .Lems_st
    mov     edx, [rip + g_trans_epoch]
    shl     edx, 1
.Lems_st:
    lea     rcx, [rip + g_sort_cache]
    mov     [rcx + rbx * 8], eax
    mov     [rcx + rbx * 8 + 4], edx
.Lems_ret:
    pop     r12
    pop     rbx
    ret

# expr_mk_const(edi=name, esi=lvls_off, edx=lvls_len) -> eax
.globl expr_mk_const
expr_mk_const:
    push    rbx
    push    r12
    push    r13
    push    r14
    mov     r12d, edi                   # name
    mov     r13d, esi                   # lvls_off
    mov     r14d, edx                   # lvls_len

    # Hash = mix32(name * P1 ^ lvls_len * P2 ^ fold(lvls)) & compute has_level_param
    imul    ebx, r12d, 0x85EBCA6B
    xor     ebx, 0x44444444
    imul    eax, r14d, 0xC2B2AE35
    xor     ebx, eax
    xor     eax, eax                    # flags
    push    rax
    xor     ecx, ecx
.Lemc_loop:
    cmp     ecx, r14d
    jae     .Lemc_hdone
    lea     edx, [r13d + ecx * 4]
    mov     edi, [r15 + rdx]
    imul    edx, edi, 0x9E3779B9
    xor     ebx, edx
    ror     ebx, 7
    push    rcx
    call    level_has_param
    pop     rcx
    test    eax, eax
    jz      .Lemc_next
    or      qword ptr [rsp], 2
.Lemc_next:
    inc     ecx
    jmp     .Lemc_loop
.Lemc_hdone:
    mov     edi, ebx
    call    mix32
    mov     r9d, eax
    pop     rax                         # flags
    push    rax                         # flags
    push    0                           # lbr = 0
    mov     edi, EXPR_CONST
    mov     esi, r12d
    mov     edx, r13d
    mov     ecx, r14d
    xor     r8d, r8d
    call    expr_intern_core
    add     rsp, 16
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    ret

# expr_mk_app(edi=fn, esi=arg) -> eax
# H1D Gold Architecture: when g_decl_mark != 0xFFFFFFFF (Phase 2 / decl check),
# probe 4 MiB L2/L3-resident TRANS_APP_HT ({u64 key, u32 id, u32 epoch}) with
# 1-mul Fibonacci hash & inline 64-bit key compare (zero EXPR_ARENA chase!).
# Strictly transient Apps (fn >= mark || arg >= mark) NEVER touch 256 MiB EXPR_HT;
# persistent-child Apps do a read-only EXPR_HT probe and cache hits in TRANS_APP_HT.
.globl expr_mk_app
.align 16
expr_mk_app:
    cmp     dword ptr [rip + g_decl_mark], 0xFFFFFFFF
    je      .Lema_persist

    # Direct L2-resident TRANS_APP_HT transient App interning (SSE4.2 crc32q)
    # key = (u64(arg) << 32) | u64(fn)
    mov     rcx, rsi
    shl     rcx, 32
    mov     eax, edi
    or      rcx, rax                    # rcx = key
    mov     r8d, [rip + g_trans_app_epoch]
    mov     r11d, [rip + g_trans_app_mask]
    mov     eax, 0x9E3779B9
    crc32   rax, rcx
    cmp     r11d, 0xFFFF
    ja      .Lema_t_front
    and     eax, r11d                   # slot in [0 .. g_trans_app_mask]

.Lema_tprobe:
    mov     rdx, rax
    shl     rdx, 4                      # * 16B
    cmp     [r15 + rdx + TRANS_APP_HT + 12], r8d
    jne     .Lema_talloc
    cmp     [r15 + rdx + TRANS_APP_HT], rcx
    je      .Lema_thit
    inc     eax
    and     eax, r11d
    jmp     .Lema_tprobe

.Lema_t_front:
    # Heavy decl (TRANS_APP_HT >= 4 MiB): 64 KiB L2-hot APP_CACHE with 2nd-use promotion!
    mov     r9d, eax
    and     r9d, 0xFFF
    shl     r9, 4
    mov     r10d, [rip + g_trans_epoch]
    cmp     [r15 + r9 + APP_CACHE + 12], r10d
    jne     .Lema_tf_miss
    cmp     [r15 + r9 + APP_CACHE], rcx
    jne     .Lema_tf_miss
    mov     eax, [r15 + r9 + APP_CACHE + 8]
    ret
.Lema_tf_miss:
    and     eax, r11d
.Lema_tf_probe:
    mov     rdx, rax
    shl     rdx, 4
    cmp     [r15 + rdx + TRANS_APP_HT + 12], r8d
    jne     .Lema_talloc
    cmp     [r15 + rdx + TRANS_APP_HT], rcx
    je      .Lema_tf_hit
    inc     eax
    and     eax, r11d
    jmp     .Lema_tf_probe
.Lema_tf_hit:
    mov     eax, [r15 + rdx + TRANS_APP_HT + 8]
    mov     [r15 + r9 + APP_CACHE],      rcx
    mov     [r15 + r9 + APP_CACHE + 8],  eax
    mov     [r15 + r9 + APP_CACHE + 12], r10d
    ret

.Lema_thit:
    mov     eax, [r15 + rdx + TRANS_APP_HT + 8]
    ret

.Lema_talloc:
    mov     eax, [rip + g_expr_cnt]
    cmp     eax, 46137340
    jae     .Lema_toom
    lea     r9d, [eax + 1]
    mov     [rip + g_expr_cnt], r9d
    mov     r9, rax
    shl     r9, 4
    mov     qword ptr [r15 + r9 + EXPR_ARENA + 4],  rcx
    mov     dword ptr [r15 + r9 + EXPR_ARENA + 12], 0
    mov     r10d, edi
    shl     r10, 4
    mov     r11d, esi
    shl     r11, 4
    # Packed 32-bit header merge via SSE2 pmaxub (2 loads instead of 6!)
    mov     edi, [r15 + r10 + EXPR_ARENA]
    mov     esi, [r15 + r11 + EXPR_ARENA]
    movd    xmm0, edi
    movd    xmm1, esi
    pmaxub  xmm0, xmm1
    or      edi, esi
    and     edi, 0x00000300                             # (fn.flags | arg.flags) & 3 in byte 1
    movd    esi, xmm0                                   # (max_mfv<<24) | (max_lbr<<16) | ...
    and     esi, 0xFFFF0000
    or      edi, esi
    or      edi, EXPR_APP
    mov     [r15 + r9 + EXPR_ARENA], edi
    shr     esi, 16                                     # sil = max_lbr, esi>>8 = max_mfv
    cmp     sil, 255
    je      .Lema_tlbr_ovf
    cmp     esi, 0xFF00
    jae     .Lema_tfv_ovf
    jmp     .Lema_tcache

.Lema_tlbr_ovf:
    push    rbx
    mov     rbx, [rip + g_expr_cold]
    movzx   edi, byte ptr [r15 + r10 + EXPR_ARENA + 2]
    cmp     edi, 255
    jne     .Lema_tlbr1
    mov     edi, [rbx + r10 + 12]
.Lema_tlbr1:
    movzx   r10d, byte ptr [r15 + r11 + EXPR_ARENA + 2]
    cmp     r10d, 255
    jne     .Lema_tlbr2
    mov     r10d, [rbx + r11 + 12]
.Lema_tlbr2:
    cmp     edi, r10d
    cmovb   edi, r10d
    mov     [rbx + r9 + 12], edi
    pop     rbx
    cmp     esi, 0xFF00
    jb      .Lema_tcache

.Lema_tfv_ovf:
    # Rare overflow (max_fvar >= 255): merge full max_fvar in Cold +8
    push    rbx
    mov     rbx, [rip + g_expr_cold]
    mov     r10d, ecx                                   # fn
    shl     r10, 4
    xor     edi, edi
    test    byte ptr [r15 + r10 + EXPR_ARENA + 1], 1
    jz      .Lema_tfv2
    mov     edi, [rbx + r10 + 8]
.Lema_tfv2:
    test    byte ptr [r15 + r11 + EXPR_ARENA + 1], 1
    jz      .Lema_tfv_st
    mov     esi, [rbx + r11 + 8]
    cmp     edi, esi
    cmovb   edi, esi
.Lema_tfv_st:
    mov     [rbx + r9 + 8], edi
    pop     rbx

.Lema_tcache:
    mov     r9d, [rip + g_trans_app_cnt]
    mov     r10d, r9d
    shr     r10d, 1
    add     r10d, r9d                   # 1.5 * cnt >= mask => 66.7% load (10,922 at 0x3FFF > 8192 reclaim!)
    cmp     r10d, [rip + g_trans_app_mask]
    jae     .Lema_tgrow
    inc     r9d
    mov     [rip + g_trans_app_cnt], r9d
    mov     [r15 + rdx + TRANS_APP_HT],      rcx
    mov     [r15 + rdx + TRANS_APP_HT + 8],  eax
    mov     [r15 + rdx + TRANS_APP_HT + 12], r8d
    ret

.Lema_tgrow:
    # Grow TRANS_APP_HT (2x, up to 8M slots) and insert (rcx, eax)
    push    rax                         # save result id
    push    rcx                         # save key
    sub     rsp, 8                      # 16B stack align
    call    trans_app_ht_grow
    add     rsp, 8
    pop     rcx
    pop     rax
    mov     r8d, [rip + g_trans_app_epoch]
    mov     r11d, [rip + g_trans_app_mask]
    mov     r10d, 0x9E3779B9
    crc32   r10, rcx
    and     r10d, r11d
.Lema_tg_probe:
    mov     rdx, r10
    shl     rdx, 4
    cmp     [r15 + rdx + TRANS_APP_HT + 12], r8d
    jne     .Lema_tg_put
    cmp     [r15 + rdx + TRANS_APP_HT], rcx
    je      .Lema_tg_done               # already re-inserted by trans_app_ht_grow!
    inc     r10d
    and     r10d, r11d
    jmp     .Lema_tg_probe
.Lema_tg_put:
    mov     [r15 + rdx + TRANS_APP_HT],      rcx
    mov     [r15 + rdx + TRANS_APP_HT + 8],  eax
    mov     [r15 + rdx + TRANS_APP_HT + 12], r8d
    inc     dword ptr [rip + g_trans_app_cnt]
.Lema_tg_done:
    ret

.Lema_toom:
    mov     esi, eax
    xor     edx, edx
    mov     edi, 1
    call    set_error
    xor     eax, eax
    ret

.Lema_persist:
    # Fast inline persistent App interning (zero expr_intern_core / mix32 call overhead!)
    push    rbx
    push    r12
    mov     ebx, edi                    # fn
    mov     r12d, esi                   # arg
    # Inline mix32(fn * 0x85EBCA6B ^ arg * 0xC2B2AE35 ^ 0x55555555) -> r10d
    imul    r10d, ebx, 0x85EBCA6B
    imul    eax, r12d, 0xC2B2AE35
    xor     r10d, eax
    xor     r10d, 0x55555555
    mov     eax, r10d
    shr     eax, 16
    xor     r10d, eax
    imul    r10d, r10d, 0x85EBCA6B
    mov     eax, r10d
    shr     eax, 13
    xor     r10d, eax
    imul    r10d, r10d, 0xC2B2AE35
    mov     eax, r10d
    shr     eax, 16
    xor     r10d, eax                   # r10d = hash
    mov     ecx, r12d
    shl     rcx, 32
    mov     eax, ebx
    or      rcx, rax                    # rcx = (arg << 32) | fn
    cmp     dword ptr [rip + g_p1_direct], 0
    jne     .Lema_p_insert

    # Check load factor
    mov     eax, [rip + g_expr_cnt]
    shl     eax, 1
    cmp     eax, [rip + g_expr_ht_mask]
    jbe     .Lema_p_go
    push    rcx
    push    r10
    call    expr_ht_grow
    pop     r10
    pop     rcx
.Lema_p_go:
    mov     r11d, [rip + g_expr_ht_mask]
    mov     edx, r10d
    and     edx, r11d
.Lema_p_probe:
    cmp     edx, 0x3FFFFFE
    jbe     .Lema_p_p2
    xor     edx, edx
.Lema_p_p2:
    mov     eax, [r15 + rdx * 4 + EXPR_HT]
    test    eax, eax
    jz      .Lema_p_insert
    mov     r8d, eax
    xor     r8d, r10d
    test    r8d, 0xFC000000
    jnz     .Lema_p_next
    and     eax, 0x03FFFFFF
    mov     r8, rax
    shl     r8, 4
    cmp     byte ptr [r15 + r8 + EXPR_ARENA], EXPR_APP
    jne     .Lema_p_next
    cmp     qword ptr [r15 + r8 + EXPR_ARENA + 4], rcx
    je      .Lema_p_ret
.Lema_p_next:
    inc     edx
    and     edx, r11d
    jmp     .Lema_p_probe

.Lema_p_insert:
    mov     eax, [rip + g_expr_cnt]
    cmp     eax, 46137340
    jae     .Lema_p_oom
    lea     r8d, [eax + 1]
    mov     [rip + g_expr_cnt], r8d
    mov     r8, rax
    shl     r8, 4
    mov     qword ptr [r15 + r8 + EXPR_ARENA + 4],  rcx
    mov     dword ptr [r15 + r8 + EXPR_ARENA + 12], 0
    mov     r9, rbx
    shl     r9, 4
    mov     r11, r12
    shl     r11, 4
    movzx   ecx, byte ptr [r15 + r9 + EXPR_ARENA + 2]
    movzx   esi, byte ptr [r15 + r11 + EXPR_ARENA + 2]
    cmp     ecx, esi
    cmovb   ecx, esi
    cmp     ecx, 255
    jne     .Lema_plbr_ok
    mov     rdi, [rip + g_expr_cold]
    movzx   ecx, byte ptr [r15 + r9 + EXPR_ARENA + 2]
    cmp     ecx, 255
    jne     .Lema_plbr1
    mov     ecx, [rdi + r9 + 12]
.Lema_plbr1:
    movzx   esi, byte ptr [r15 + r11 + EXPR_ARENA + 2]
    cmp     esi, 255
    jne     .Lema_plbr2
    mov     esi, [rdi + r11 + 12]
.Lema_plbr2:
    cmp     ecx, esi
    cmovb   ecx, esi
    mov     [rdi + r8 + 12], ecx
    mov     ecx, 255
.Lema_plbr_ok:
    shl     ecx, 16
    movzx   esi, byte ptr [r15 + r9 + EXPR_ARENA + 1]
    or      sil, byte ptr [r15 + r11 + EXPR_ARENA + 1]
    and     esi, 3
    shl     esi, 8
    or      ecx, esi
    or      ecx, EXPR_APP
    movzx   esi, byte ptr [r15 + r9 + EXPR_ARENA + 3]
    movzx   edi, byte ptr [r15 + r11 + EXPR_ARENA + 3]
    cmp     esi, edi
    cmovb   esi, edi
    mov     edi, esi
    shl     edi, 24
    or      ecx, edi
    mov     [r15 + r8 + EXPR_ARENA], ecx
    mov     rcx, [rip + g_expr_cold]
    mov     dword ptr [rcx + r8], 0
    mov     [rcx + r8 + 4], r10d
    cmp     esi, 255
    jne     .Lema_p_nofv
    xor     edi, edi
    test    byte ptr [r15 + r9 + EXPR_ARENA + 1], 1
    jz      .Lema_pfv2
    mov     edi, [rcx + r9 + 8]
.Lema_pfv2:
    test    byte ptr [r15 + r11 + EXPR_ARENA + 1], 1
    jz      .Lema_pfv_st
    mov     esi, [rcx + r11 + 8]
    cmp     edi, esi
    cmovb   edi, esi
.Lema_pfv_st:
    mov     [rcx + r8 + 8], edi
.Lema_p_nofv:
    cmp     dword ptr [rip + g_p1_direct], 0
    jne     .Lema_p1_direct
    and     r10d, 0xFC000000
    or      r10d, eax
    mov     [r15 + rdx * 4 + EXPR_HT], r10d
    jmp     .Lema_p_ret
.Lema_p1_direct:
    cmp     qword ptr [rip + g_p1_aux_base], 0
    je      .Lema_p_ret
    mov     edi, eax
    call    p1_update_metadep
.Lema_p_ret:
    pop     r12
    pop     rbx
    ret
.Lema_p_oom:
    mov     esi, eax
    xor     edx, edx
    mov     edi, 1
    call    set_error
    xor     eax, eax
    pop     r12
    pop     rbx
    ret

# expr_mk_binder(tag in r10d, edi=name, esi=dom, edx=body, ecx=binfo)
expr_mk_binder:
    push    rbx
    push    r12
    push    r13
    push    r14
    push    r10                         # tag
    mov     r12d, edi                   # name
    mov     r13d, esi                   # dom
    mov     r14d, edx                   # body
    mov     ebx, ecx                    # binfo

    mov     r8, r13
    shl     r8, 4
    mov     r9, r14
    shl     r9, 4
    # lbr = max(dom.lbr, max(0, body.lbr - 1))
    movzx   ecx, byte ptr [r15 + r9 + EXPR_ARENA + 2]
    cmp     ecx, 255
    jne     .Lemb_lbr_b_ok
    mov     rax, [rip + g_expr_cold]
    mov     ecx, [rax + r9 + 12]
.Lemb_lbr_b_ok:
    test    ecx, ecx
    jz      .Lemb_lbr1
    dec     ecx
.Lemb_lbr1:
    movzx   edx, byte ptr [r15 + r8 + EXPR_ARENA + 2]
    cmp     edx, 255
    jne     .Lemb_lbr_d_ok
    mov     rax, [rip + g_expr_cold]
    mov     edx, [rax + r8 + 12]
.Lemb_lbr_d_ok:
    cmp     ecx, edx
    cmovb   ecx, edx
    # flags = max_fvar(dom, body) | ((dom.flags | body.flags) & 3)
    movzx   edx, byte ptr [r15 + r8 + EXPR_ARENA + 1]
    movzx   r11d, byte ptr [r15 + r9 + EXPR_ARENA + 1]
    or      edx, r11d
    and     edx, 3
    movzx   r11d, byte ptr [r15 + r8 + EXPR_ARENA + 3]
    movzx   eax, byte ptr [r15 + r9 + EXPR_ARENA + 3]
    cmp     r11d, eax
    cmovb   r11d, eax
    cmp     r11d, 255
    je      .Lemb_fv_cold
    shl     r11d, 2
    or      edx, r11d
    jmp     .Lemb_fl_done
.Lemb_fv_cold:
    mov     rax, [rip + g_expr_cold]
    xor     r11d, r11d
    test    byte ptr [r15 + r8 + EXPR_ARENA + 1], 1
    jz      .Lemb_fv2
    mov     r11d, [rax + r8 + 8]
.Lemb_fv2:
    test    byte ptr [r15 + r9 + EXPR_ARENA + 1], 1
    jz      .Lemb_fv_m
    mov     esi, [rax + r9 + 8]
    cmp     r11d, esi
    cmovb   r11d, esi
.Lemb_fv_m:
    and     r11d, -4
    or      edx, r11d
.Lemb_fl_done:

    pop     r10                         # tag
    push    rdx                         # flags
    push    rcx                         # lbr

    # 1-stream SSE4.2 crc32q hash matching .Lp1m_binder (Lab 5 Exp B)
    mov     eax, r10d
    shl     rax, 32
    or      rax, r12                    # (tag << 32) | name
    mov     r9d, 0x9E3779B9
    crc32   r9, rax
    mov     eax, r13d
    shl     rax, 32
    or      rax, r14                    # (dom << 32) | body
    crc32   r9, rax
    crc32   r9d, ebx                    # binfo
    mov     edi, r10d
    mov     esi, r12d
    mov     edx, r13d
    mov     ecx, r14d
    mov     r8d, ebx
    call    expr_intern_core
    add     rsp, 16
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    ret

.globl expr_mk_lam
expr_mk_lam:
    mov     r10d, EXPR_LAM
    jmp     expr_mk_binder

.globl expr_mk_forall
expr_mk_forall:
    mov     r10d, EXPR_FORALL
    jmp     expr_mk_binder

# expr_mk_let(edi=name, esi=ty, edx=val, ecx=body) -> eax
.globl expr_mk_let
expr_mk_let:
    push    rbx
    push    r12
    push    r13
    push    r14
    mov     r12d, edi                   # name
    mov     r13d, esi                   # ty
    mov     r14d, edx                   # val
    mov     ebx, ecx                    # body

    mov     r8, r13
    shl     r8, 4
    mov     r9, r14
    shl     r9, 4
    mov     r10, rbx
    shl     r10, 4
    # lbr = max(ty.lbr, val.lbr, max(0, body.lbr - 1))
    movzx   ecx, byte ptr [r15 + r10 + EXPR_ARENA + 2]
    cmp     ecx, 255
    jne     .Leml_lbr_b_ok
    mov     rax, [rip + g_expr_cold]
    mov     ecx, [rax + r10 + 12]
.Leml_lbr_b_ok:
    test    ecx, ecx
    jz      .Leml_lbr1
    dec     ecx
.Leml_lbr1:
    movzx   edx, byte ptr [r15 + r8 + EXPR_ARENA + 2]
    cmp     edx, 255
    jne     .Leml_lbr_t_ok
    mov     rax, [rip + g_expr_cold]
    mov     edx, [rax + r8 + 12]
.Leml_lbr_t_ok:
    cmp     ecx, edx
    cmovb   ecx, edx
    movzx   edx, byte ptr [r15 + r9 + EXPR_ARENA + 2]
    cmp     edx, 255
    jne     .Leml_lbr_v_ok
    mov     rax, [rip + g_expr_cold]
    mov     edx, [rax + r9 + 12]
.Leml_lbr_v_ok:
    cmp     ecx, edx
    cmovb   ecx, edx
    # flags = max_fvar(ty, val, body) | ((ty.flags | val.flags | body.flags) & 3)
    movzx   edx, byte ptr [r15 + r8 + EXPR_ARENA + 1]
    or      dl, byte ptr [r15 + r9 + EXPR_ARENA + 1]
    or      dl, byte ptr [r15 + r10 + EXPR_ARENA + 1]
    and     edx, 3
    movzx   r11d, byte ptr [r15 + r8 + EXPR_ARENA + 3]
    movzx   eax, byte ptr [r15 + r9 + EXPR_ARENA + 3]
    cmp     r11d, eax
    cmovb   r11d, eax
    movzx   eax, byte ptr [r15 + r10 + EXPR_ARENA + 3]
    cmp     r11d, eax
    cmovb   r11d, eax
    cmp     r11d, 255
    je      .Leml_fv_cold
    shl     r11d, 2
    or      edx, r11d
    jmp     .Leml_fl_done
.Leml_fv_cold:
    mov     rax, [rip + g_expr_cold]
    xor     r11d, r11d
    test    byte ptr [r15 + r8 + EXPR_ARENA + 1], 1
    jz      .Leml_fv2
    mov     r11d, [rax + r8 + 8]
.Leml_fv2:
    test    byte ptr [r15 + r9 + EXPR_ARENA + 1], 1
    jz      .Leml_fv3
    mov     esi, [rax + r9 + 8]
    cmp     r11d, esi
    cmovb   r11d, esi
.Leml_fv3:
    test    byte ptr [r15 + r10 + EXPR_ARENA + 1], 1
    jz      .Leml_fv_m
    mov     esi, [rax + r10 + 8]
    cmp     r11d, esi
    cmovb   r11d, esi
.Leml_fv_m:
    and     r11d, -4
    or      edx, r11d
.Leml_fl_done:

    push    rdx                         # flags
    push    rcx                         # lbr
    imul    edi, r12d, 0x85EBCA6B
    imul    eax, r13d, 0xC2B2AE35
    xor     edi, eax
    imul    eax, r14d, 0x9E3779B9
    xor     edi, eax
    imul    eax, ebx, 0x27D4EB2D
    xor     edi, eax
    xor     edi, 0x77777777
    call    mix32
    mov     r9d, eax
    mov     edi, EXPR_LET
    mov     esi, r12d
    mov     edx, r13d
    mov     ecx, r14d
    mov     r8d, ebx
    call    expr_intern_core
    add     rsp, 16
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    ret

# expr_mk_lit_nat(edi=lo, esi=hi) -> eax
.globl expr_mk_lit_nat
expr_mk_lit_nat:
    push    rbx
    push    r12
    mov     ebx, edi
    mov     r12d, esi
    imul    edi, ebx, 0x85EBCA6B
    imul    eax, r12d, 0xC2B2AE35
    xor     edi, eax
    xor     edi, 0x88888888
    call    mix32
    mov     r9d, eax
    push    0                           # flags
    push    0                           # lbr
    mov     edi, EXPR_LIT_NAT
    mov     esi, ebx
    mov     edx, r12d
    xor     ecx, ecx
    xor     r8d, r8d
    call    expr_intern_core
    add     rsp, 16
    pop     r12
    pop     rbx
    ret

# expr_mk_lit_nat_big(edi=limbs_off, esi=num_limbs) -> eax
.globl expr_mk_lit_nat_big
expr_mk_lit_nat_big:
    # Normalize trailing zeros
.Llnb_trim:
    test    esi, esi
    jz      .Llnb_zero
    lea     eax, [esi - 1]
    lea     ecx, [edi + eax * 4]
    cmp     dword ptr [r15 + rcx], 0
    jne     .Llnb_chk2
    dec     esi
    jmp     .Llnb_trim
.Llnb_zero:
    xor     edi, edi
    xor     esi, esi
    jmp     expr_mk_lit_nat
.Llnb_chk2:
    cmp     esi, 1
    je      .Llnb_one
    cmp     esi, 2
    je      .Llnb_two
    push    rbx
    push    r12
    mov     ebx, edi
    mov     r12d, esi
    mov     edx, 0x88889999
    xor     ecx, ecx
.Llnb_h:
    cmp     ecx, r12d
    jae     .Llnb_hdone
    lea     eax, [ebx + ecx * 4]
    xor     edx, [r15 + rax]
    imul    edx, edx, 0x9E3779B9
    inc     ecx
    jmp     .Llnb_h
.Llnb_hdone:
    mov     edi, edx
    call    mix32
    mov     r9d, eax
    push    0
    push    0
    mov     edi, EXPR_LIT_NAT
    mov     esi, ebx
    xor     edx, edx
    mov     ecx, r12d
    xor     r8d, r8d
    call    expr_intern_core
    add     rsp, 16
    pop     r12
    pop     rbx
    ret
.Llnb_one:
    mov     eax, edi
    mov     edi, [r15 + rax]
    xor     esi, esi
    jmp     expr_mk_lit_nat
.Llnb_two:
    mov     eax, edi
    mov     edi, [r15 + rax]
    mov     esi, [r15 + rax + 4]
    jmp     expr_mk_lit_nat

# expr_mk_lit_str(edi=str_off) -> eax
.globl expr_mk_lit_str
expr_mk_lit_str:
    push    rbx
    mov     ebx, edi
    call    str_hash_arena
    xor     eax, 0x99999999
    mov     edi, eax
    call    mix32
    mov     r9d, eax
    push    0
    push    0
    mov     edi, EXPR_LIT_STR
    mov     esi, ebx
    xor     edx, edx
    xor     ecx, ecx
    xor     r8d, r8d
    call    expr_intern_core
    add     rsp, 16
    pop     rbx
    ret

# expr_mk_proj(edi=sname, esi=idx, edx=expr) -> eax
.globl expr_mk_proj
expr_mk_proj:
    push    rbx
    push    r12
    push    r13
    mov     ebx, edi
    mov     r12d, esi
    mov     r13d, edx
    mov     r8, r13
    shl     r8, 4
    movzx   ecx, byte ptr [r15 + r8 + EXPR_ARENA + 2]
    cmp     ecx, 255
    jne     .Lemp_lbr_ok
    mov     rax, [rip + g_expr_cold]
    mov     ecx, [rax + r8 + 12]
.Lemp_lbr_ok:
    movzx   edx, byte ptr [r15 + r8 + EXPR_ARENA + 1]
    and     edx, 3
    movzx   eax, byte ptr [r15 + r8 + EXPR_ARENA + 3]
    cmp     eax, 255
    je      .Lemp_fl_cold
    shl     eax, 2
    or      edx, eax
    jmp     .Lemp_fl_ok
.Lemp_fl_cold:
    mov     rax, [rip + g_expr_cold]
    mov     eax, [rax + r8 + 8]
    and     eax, -4
    or      edx, eax
.Lemp_fl_ok:
    push    rdx                         # flags
    push    rcx                         # lbr
    imul    edi, ebx, 0x85EBCA6B
    imul    eax, r12d, 0xC2B2AE35
    xor     edi, eax
    imul    eax, r13d, 0x9E3779B9
    xor     edi, eax
    xor     edi, 0xAAAAAAAA
    call    mix32
    mov     r9d, eax
    mov     edi, EXPR_PROJ
    mov     esi, ebx
    mov     edx, r12d
    mov     ecx, r13d
    xor     r8d, r8d
    call    expr_intern_core
    add     rsp, 16
    pop     r13
    pop     r12
    pop     rbx
    ret

# expr_mk_mdata(edi=inner) -> eax
.globl expr_mk_mdata
expr_mk_mdata:
    push    rbx
    mov     ebx, edi
    mov     r8, rbx
    shl     r8, 4
    movzx   ecx, byte ptr [r15 + r8 + EXPR_ARENA + 2]
    cmp     ecx, 255
    jne     .Lemm_lbr_ok
    mov     rax, [rip + g_expr_cold]
    mov     ecx, [rax + r8 + 12]
.Lemm_lbr_ok:
    movzx   edx, byte ptr [r15 + r8 + EXPR_ARENA + 1]
    and     edx, 3
    movzx   eax, byte ptr [r15 + r8 + EXPR_ARENA + 3]
    cmp     eax, 255
    je      .Lemm_fl_cold
    shl     eax, 2
    or      edx, eax
    jmp     .Lemm_fl_ok
.Lemm_fl_cold:
    mov     rax, [rip + g_expr_cold]
    mov     eax, [rax + r8 + 8]
    and     eax, -4
    or      edx, eax
.Lemm_fl_ok:
    push    rdx
    push    rcx
    imul    edi, ebx, 0x85EBCA6B
    xor     edi, 0xBBBBBBBB
    call    mix32
    mov     r9d, eax
    mov     edi, EXPR_MDATA
    mov     esi, ebx
    xor     edx, edx
    xor     ecx, ecx
    xor     r8d, r8d
    call    expr_intern_core
    add     rsp, 16
    pop     rbx
    ret

# =============================================================================
# EXPR OPERATIONS: lift_bvars, instantiate_rev, instantiate1, abstract1,
#                  subst_levels, has_loose_bvar
# =============================================================================

# expr_lift_bvars(edi=e, esi=start, edx=delta) -> eax
.globl expr_lift_bvars
expr_lift_bvars:
    test    edx, edx
    jz      .Lelb_self
    mov     r8d, edi
    shl     r8, 4
    movzx   eax, byte ptr [r15 + r8 + EXPR_ARENA + 2]
    cmp     eax, 255
    jne     .Lelb_lbr_ok
    mov     rax, [rip + g_expr_cold]
    mov     eax, [rax + r8 + 12]
.Lelb_lbr_ok:
    cmp     eax, esi
    jbe     .Lelb_self                  # lbr <= start => no bvars >= start

    push    rbx
    push    r12
    push    r13
    push    r14
    mov     ebx, edi
    mov     r12d, esi                   # start
    mov     r13d, edx                   # delta
    movzx     eax, byte ptr [r15 + r8 + EXPR_ARENA]

    cmp     eax, EXPR_BVAR
    je      .Lelb_bvar
    cmp     eax, EXPR_APP
    je      .Lelb_app
    cmp     eax, EXPR_LAM
    je      .Lelb_binder
    cmp     eax, EXPR_FORALL
    je      .Lelb_binder
    cmp     eax, EXPR_LET
    je      .Lelb_let
    cmp     eax, EXPR_PROJ
    je      .Lelb_proj
    cmp     eax, EXPR_MDATA
    je      .Lelb_mdata
    mov     eax, ebx
    jmp     .Lelb_done

.Lelb_bvar:
    mov     edi, [r15 + r8 + EXPR_ARENA + 4]
    cmp     edi, r12d
    jb      .Lelb_ret_self
    add     edi, r13d
    call    expr_mk_bvar
    jmp     .Lelb_done

.Lelb_app:
    push    qword ptr [r15 + r8 + EXPR_ARENA + 8]
    mov     edi, [r15 + r8 + EXPR_ARENA + 4]
    mov     esi, r12d
    mov     edx, r13d
    call    expr_lift_bvars
    pop     rdi
    push    rax
    mov     edi, edi
    mov     esi, r12d
    mov     edx, r13d
    call    expr_lift_bvars
    pop     rdi
    mov     esi, eax
    call    expr_mk_app
    jmp     .Lelb_done

.Lelb_binder:
    mov     r14d, eax                   # tag (LAM or FORALL)
    mov     edi, [r15 + r8 + EXPR_ARENA + 8]   # dom
    push    qword ptr [r15 + r8 + EXPR_ARENA + 4]  # name
    push    qword ptr [r15 + r8 + EXPR_ARENA + 12] # body
    movzx   eax, byte ptr [r15 + r8 + EXPR_ARENA + 1]
    shr     eax, 2
    push    rax                                    # binfo
    mov     esi, r12d
    mov     edx, r13d
    call    expr_lift_bvars
    mov     ebx, eax                    # new_dom
    mov     edi, [rsp + 8]              # body
    lea     esi, [r12d + 1]
    mov     edx, r13d
    call    expr_lift_bvars
    pop     rcx                         # binfo
    add     rsp, 8                      # pop body
    pop     rdi                         # name
    mov     esi, ebx                    # new_dom
    mov     edx, eax                    # new_body
    mov     r10d, r14d
    call    expr_mk_binder
    jmp     .Lelb_done

.Lelb_let:
    push    qword ptr [r15 + r8 + EXPR_ARENA + 4]  # name
    push    qword ptr [r15 + r8 + EXPR_ARENA + 12] # val
    mov     rax, [rip + g_expr_cold]
    mov     eax, [rax + r8]
    push    rax                                    # body
    mov     edi, [r15 + r8 + EXPR_ARENA + 8]       # ty
    mov     esi, r12d
    mov     edx, r13d
    call    expr_lift_bvars
    mov     r14d, eax                   # new_ty
    mov     edi, [rsp + 8]              # val
    mov     esi, r12d
    mov     edx, r13d
    call    expr_lift_bvars
    mov     ebx, eax                    # new_val
    mov     edi, [rsp]                  # body
    lea     esi, [r12d + 1]
    mov     edx, r13d
    call    expr_lift_bvars
    add     rsp, 16
    pop     rdi                         # name
    mov     esi, r14d                   # new_ty
    mov     edx, ebx                    # new_val
    mov     ecx, eax                    # new_body
    call    expr_mk_let
    jmp     .Lelb_done

.Lelb_proj:
    push    qword ptr [r15 + r8 + EXPR_ARENA + 4]  # sname
    push    qword ptr [r15 + r8 + EXPR_ARENA + 8]  # idx
    mov     edi, [r15 + r8 + EXPR_ARENA + 12]      # expr
    mov     esi, r12d
    mov     edx, r13d
    call    expr_lift_bvars
    pop     rsi
    pop     rdi
    mov     edx, eax
    call    expr_mk_proj
    jmp     .Lelb_done

.Lelb_mdata:
    mov     edi, [r15 + r8 + EXPR_ARENA + 4]
    mov     esi, r12d
    mov     edx, r13d
    call    expr_lift_bvars
    mov     edi, eax
    call    expr_mk_mdata
    jmp     .Lelb_done

.Lelb_ret_self:
    mov     eax, ebx
.Lelb_done:
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    ret
.Lelb_self:
    mov     eax, edi
    ret

# Internal helper: expr_inst_rev_rec(edi=e, rsi=args_ptr_64, edx=n, ecx=offset) -> eax
# Replaces BVar(j) with:
#   - if j < offset: BVar(j)
#   - if offset <= j < offset + n: lift(args[n - 1 - (j - offset)], 0, offset)
#   - if j >= offset + n: BVar(j - n)
.globl expr_inst_rev_rec
expr_inst_rev_rec:
    mov     r8d, edi
    shl     r8, 4
    movzx   eax, byte ptr [r15 + r8 + EXPR_ARENA + 2]
    cmp     eax, 255
    jne     .Leir_lbr_ok
    mov     rax, [rip + g_expr_cold]
    mov     eax, [rax + r8 + 12]
.Leir_lbr_ok:
    cmp     eax, ecx
    jbe     .Leir_self                  # lbr <= offset => unchanged

    # Frameless BVar leaf fast path (0 pushes, 0 SUBST_CACHE probe/pollution!)
    movzx   r10d, byte ptr [r15 + r8 + EXPR_ARENA]
    cmp     r10d, EXPR_BVAR
    je      .Leir_bvar_fast

    # Frameless SUBST_CACHE lookup (0 pushes on DAG cache hit!)
    cmp     edx, 1
    jne     .Leir_chk_ep
    test    ecx, ecx
    jnz     .Leir_chk_ep
    mov     r9d, [rsi]                  # arg0
    imul    eax, edi, 0x85EBCA6B
    imul    r11d, r9d, 0xC2B2AE35
    xor     eax, r11d
    and     eax, SUBST_CACHE_MASK
    shl     eax, 4
    mov     r11d, [rip + g_inst1_epoch]
    cmp     [r15 + rax + SUBST_CACHE], r11d
    jne     .Leir_miss
    cmp     [r15 + rax + SUBST_CACHE + 4], edi
    jne     .Leir_miss
    cmp     [r15 + rax + SUBST_CACHE + 8], r9d
    jne     .Leir_miss
    mov     eax, [r15 + rax + SUBST_CACHE + 12]
    ret
.Leir_chk_ep:
    mov     r9d, [rip + g_sl_epoch]
    imul    eax, edi, 0x85EBCA6B
    imul    r11d, ecx, 0xC2B2AE35
    xor     eax, r11d
    xor     eax, r9d
    and     eax, SUBST_CACHE_MASK       # 16384-entry L2-hot DAG memo slice
    shl     eax, 4
    cmp     [r15 + rax + SUBST_CACHE], r9d
    jne     .Leir_miss
    cmp     [r15 + rax + SUBST_CACHE + 4], edi
    jne     .Leir_miss
    cmp     [r15 + rax + SUBST_CACHE + 8], ecx
    jne     .Leir_miss
    mov     eax, [r15 + rax + SUBST_CACHE + 12]
    ret

.Leir_bvar_fast:
    mov     eax, [r15 + r8 + EXPR_ARENA + 4]    # j (guaranteed >= offset since lbr > offset)
    sub     eax, ecx                            # j - offset
    cmp     eax, edx
    jae     .Leir_bvar_fast_shift
    sub     edx, eax                            # n - (j - offset) >= 1
    mov     eax, [rsi + rdx * 4 - 4]            # args[n - 1 - (j - offset)]
    test    ecx, ecx
    jz      .Leir_bvar_fast_ret
    mov     r9d, eax
    shl     r9, 4
    cmp     byte ptr [r15 + r9 + EXPR_ARENA + 2], 0
    je      .Leir_bvar_fast_ret
    mov     edi, eax
    xor     esi, esi
    mov     edx, ecx
    jmp     expr_lift_bvars
.Leir_bvar_fast_shift:
    mov     edi, [r15 + r8 + EXPR_ARENA + 4]
    sub     edi, edx
    jmp     expr_mk_bvar
.Leir_bvar_fast_ret:
    ret

.Leir_miss:
    push    rbx
    push    r12
    push    r13
    push    r14
    mov     ebx, edi                    # e
    mov     r12, rsi                    # args_ptr_64
    mov     r13d, edx                   # n
    mov     r14d, ecx                   # offset

    cmp     r10d, EXPR_APP
    je      .Leir_app
    cmp     r10d, EXPR_LAM
    je      .Leir_binder
    cmp     r10d, EXPR_FORALL
    je      .Leir_binder
    cmp     r10d, EXPR_LET
    je      .Leir_let
    cmp     r10d, EXPR_PROJ
    je      .Leir_proj
    cmp     r10d, EXPR_MDATA
    je      .Leir_mdata
    mov     eax, ebx
    jmp     .Leir_done

.Leir_app:
    mov     edi, [r15 + r8 + EXPR_ARENA + 4]    # fn
    mov     eax, [r15 + r8 + EXPR_ARENA + 8]    # arg
    push    rax
    mov     r9d, edi
    shl     r9, 4
    movzx   eax, byte ptr [r15 + r9 + EXPR_ARENA + 2]
    cmp     eax, 255
    je      .Leir_app_call_fn
    cmp     eax, r14d
    ja      .Leir_app_call_fn
    mov     eax, edi
    jmp     .Leir_app_got_fn
.Leir_app_call_fn:
    mov     rsi, r12
    mov     edx, r13d
    mov     ecx, r14d
    call    expr_inst_rev_rec
.Leir_app_got_fn:
    pop     rdi
    push    rax
    mov     r9d, edi
    shl     r9, 4
    movzx   eax, byte ptr [r15 + r9 + EXPR_ARENA + 2]
    cmp     eax, 255
    je      .Leir_app_call_arg
    cmp     eax, r14d
    ja      .Leir_app_call_arg
    mov     eax, edi
    jmp     .Leir_app_got_arg
.Leir_app_call_arg:
    mov     rsi, r12
    mov     edx, r13d
    mov     ecx, r14d
    call    expr_inst_rev_rec
.Leir_app_got_arg:
    pop     rdi
    mov     esi, eax
    mov     r8, rbx
    shl     r8, 4
    cmp     edi, [r15 + r8 + EXPR_ARENA + 4]
    jne     .Leir_app_mk
    cmp     esi, [r15 + r8 + EXPR_ARENA + 8]
    je      .Leir_ret_self
.Leir_app_mk:
    call    expr_mk_app
    jmp     .Leir_cache_store

.Leir_binder:
    push    r10                                 # tag
    push    qword ptr [r15 + r8 + EXPR_ARENA + 4]   # name
    push    qword ptr [r15 + r8 + EXPR_ARENA + 12]  # body
    movzx   eax, byte ptr [r15 + r8 + EXPR_ARENA + 1]
    shr     eax, 2
    push    rax                                     # binfo
    mov     edi, [r15 + r8 + EXPR_ARENA + 8]        # dom
    mov     rsi, r12
    mov     edx, r13d
    mov     ecx, r14d
    call    expr_inst_rev_rec
    push    rax                                 # new_dom
    mov     edi, [rsp + 16]                     # body
    mov     rsi, r12
    mov     edx, r13d
    lea     ecx, [r14d + 1]
    call    expr_inst_rev_rec
    pop     rsi                                 # new_dom
    pop     rcx                                 # binfo
    add     rsp, 8                              # pop body
    pop     rdi                                 # name
    pop     r10                                 # tag
    mov     edx, eax                            # new_body
    mov     r8, rbx
    shl     r8, 4
    cmp     esi, [r15 + r8 + EXPR_ARENA + 8]
    jne     .Leir_bind_mk
    cmp     edx, [r15 + r8 + EXPR_ARENA + 12]
    je      .Leir_ret_self
.Leir_bind_mk:
    call    expr_mk_binder
    jmp     .Leir_cache_store

.Leir_let:
    push    qword ptr [r15 + r8 + EXPR_ARENA + 4]   # name
    push    qword ptr [r15 + r8 + EXPR_ARENA + 12]  # val
    mov     rax, [rip + g_expr_cold]
    mov     eax, [rax + r8]
    push    rax                                     # body
    mov     edi, [r15 + r8 + EXPR_ARENA + 8]        # ty
    mov     rsi, r12
    mov     edx, r13d
    mov     ecx, r14d
    call    expr_inst_rev_rec
    push    rax                                 # new_ty
    mov     edi, [rsp + 16]                     # val
    mov     rsi, r12
    mov     edx, r13d
    mov     ecx, r14d
    call    expr_inst_rev_rec
    push    rax                                 # new_val
    mov     edi, [rsp + 16]                     # body
    mov     rsi, r12
    mov     edx, r13d
    lea     ecx, [r14d + 1]
    call    expr_inst_rev_rec
    pop     rdx                                 # new_val
    pop     rsi                                 # new_ty
    add     rsp, 16                             # pop body, val
    pop     rdi                                 # name
    mov     ecx, eax                            # new_body
    call    expr_mk_let
    jmp     .Leir_cache_store

.Leir_proj:
    push    qword ptr [r15 + r8 + EXPR_ARENA + 4]   # sname
    push    qword ptr [r15 + r8 + EXPR_ARENA + 8]   # idx
    mov     edi, [r15 + r8 + EXPR_ARENA + 12]       # expr
    mov     rsi, r12
    mov     edx, r13d
    mov     ecx, r14d
    call    expr_inst_rev_rec
    pop     rsi
    pop     rdi
    mov     edx, eax
    mov     r8, rbx
    shl     r8, 4
    cmp     edx, [r15 + r8 + EXPR_ARENA + 12]
    je      .Leir_ret_self
    call    expr_mk_proj
    jmp     .Leir_cache_store

.Leir_mdata:
    mov     edi, [r15 + r8 + EXPR_ARENA + 4]
    mov     rsi, r12
    mov     edx, r13d
    mov     ecx, r14d
    call    expr_inst_rev_rec
    mov     r8, rbx
    shl     r8, 4
    cmp     eax, [r15 + r8 + EXPR_ARENA + 4]
    je      .Leir_ret_self
    mov     edi, eax
    call    expr_mk_mdata

.Leir_cache_store:
    test    eax, eax
    jz      .Leir_done
    cmp     r13d, 1
    jne     .Leir_store_ep
    test    r14d, r14d
    jnz     .Leir_store_ep
    mov     r9d, [r12]
    imul    ecx, ebx, 0x85EBCA6B
    imul    edx, r9d, 0xC2B2AE35
    xor     ecx, edx
    and     ecx, SUBST_CACHE_MASK
    shl     ecx, 4
    mov     edx, [rip + g_inst1_epoch]
    mov     [r15 + rcx + SUBST_CACHE],      edx
    mov     [r15 + rcx + SUBST_CACHE + 4],  ebx
    mov     [r15 + rcx + SUBST_CACHE + 8],  r9d
    mov     [r15 + rcx + SUBST_CACHE + 12], eax
    jmp     .Leir_done
.Leir_store_ep:
    mov     r9d, [rip + g_sl_epoch]
    imul    ecx, ebx, 0x85EBCA6B
    imul    edx, r14d, 0xC2B2AE35
    xor     ecx, edx
    xor     ecx, r9d
    and     ecx, SUBST_CACHE_MASK
    shl     ecx, 4
    mov     [r15 + rcx + SUBST_CACHE],      r9d
    mov     [r15 + rcx + SUBST_CACHE + 4],  ebx
    mov     [r15 + rcx + SUBST_CACHE + 8],  r14d
    mov     [r15 + rcx + SUBST_CACHE + 12], eax
    jmp     .Leir_done

.Leir_ret_self:
    mov     eax, ebx
.Leir_done:
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    ret
.Leir_self:
    mov     eax, edi
    ret

# expr_instantiate_rev(edi=e, rsi=args_ptr_64, edx=n) -> eax
.globl expr_instantiate_rev
expr_instantiate_rev:
    test    edx, edx
    jz      .Leirv_self
    mov     r8d, edi
    shl     r8, 4
    cmp     byte ptr [r15 + r8 + EXPR_ARENA + 2], 0
    je      .Leirv_self
    mov     eax, [rip + g_sl_epoch]
    inc     eax
    cmp     eax, 2
    jae     .Leirv_ep_ok
    mov     eax, 2
.Leirv_ep_ok:
    mov     [rip + g_sl_epoch], eax
    xor     ecx, ecx
    jmp     expr_inst_rev_rec
.Leirv_self:
    mov     eax, edi
    ret

# expr_instantiate1(edi=e, esi=subst) -> eax
.globl expr_instantiate1
expr_instantiate1:
    mov     eax, [rip + g_sl_epoch]
    inc     eax
    cmp     eax, 2
    jae     .Lei1_ep_ok
    mov     eax, 2
.Lei1_ep_ok:
    mov     [rip + g_sl_epoch], eax
    sub     rsp, 16
    mov     [rsp], esi
    mov     rsi, rsp
    mov     edx, 1
    xor     ecx, ecx
    call    expr_inst_rev_rec
    add     rsp, 16
    ret

# Internal helper: expr_abs1_rec(edi=e, esi=fvar_id, edx=depth) -> eax
expr_abs1_rec:
    mov     r8d, edi
    shl     r8, 4
    test    byte ptr [r15 + r8 + EXPR_ARENA + 1], 1   # has_fvar?
    jz      .Leab_no_fvar

    # DAG memo lookup in SUBST_CACHE keyed by (g_sl_epoch, e, depth)
    mov     r9d, [rip + g_sl_epoch]
    imul    eax, edi, 0x85EBCA6B
    imul    ecx, edx, 0xC2B2AE35
    xor     eax, ecx
    xor     eax, r9d
    and     eax, SUBST_CACHE_MASK
    shl     eax, 4
    cmp     [r15 + rax + SUBST_CACHE], r9d
    jne     .Leab_miss
    cmp     [r15 + rax + SUBST_CACHE + 4], edi
    jne     .Leab_miss
    cmp     [r15 + rax + SUBST_CACHE + 8], edx
    jne     .Leab_miss
    mov     eax, [r15 + rax + SUBST_CACHE + 12]
    ret

.Leab_miss:
    push    rbx
    push    r12
    push    r13
    mov     ebx, edi
    mov     r12d, esi                   # fvar_id
    mov     r13d, edx                   # depth
    movzx     eax, byte ptr [r15 + r8 + EXPR_ARENA]

    cmp     eax, EXPR_FVAR
    je      .Leab_fvar
    cmp     eax, EXPR_BVAR
    je      .Leab_bvar
    cmp     eax, EXPR_APP
    je      .Leab_app
    cmp     eax, EXPR_LAM
    je      .Leab_binder
    cmp     eax, EXPR_FORALL
    je      .Leab_binder
    cmp     eax, EXPR_LET
    je      .Leab_let
    cmp     eax, EXPR_PROJ
    je      .Leab_proj
    cmp     eax, EXPR_MDATA
    je      .Leab_mdata
    mov     eax, ebx
    jmp     .Leab_done

.Leab_fvar:
    cmp     [r15 + r8 + EXPR_ARENA + 4], r12d
    jne     .Leab_ret_self
    mov     edi, r13d
    call    expr_mk_bvar
    jmp     .Leab_done

.Leab_bvar:
    mov     edi, [r15 + r8 + EXPR_ARENA + 4]
    cmp     edi, r13d
    jb      .Leab_ret_self
    inc     edi
    call    expr_mk_bvar
    jmp     .Leab_done

.Leab_app:
    push    qword ptr [r15 + r8 + EXPR_ARENA + 8]
    mov     edi, [r15 + r8 + EXPR_ARENA + 4]
    mov     esi, r12d
    mov     edx, r13d
    call    expr_abs1_rec
    pop     rdi
    push    rax
    mov     edi, edi
    mov     esi, r12d
    mov     edx, r13d
    call    expr_abs1_rec
    pop     rdi
    mov     esi, eax
    call    expr_mk_app
    jmp     .Leab_done

.Leab_binder:
    push    rax
    push    qword ptr [r15 + r8 + EXPR_ARENA + 4]   # name
    push    qword ptr [r15 + r8 + EXPR_ARENA + 12]  # body
    movzx   eax, byte ptr [r15 + r8 + EXPR_ARENA + 1]
    shr     eax, 2
    push    rax                                     # binfo
    mov     edi, [r15 + r8 + EXPR_ARENA + 8]        # dom
    mov     esi, r12d
    mov     edx, r13d
    call    expr_abs1_rec
    push    rax
    mov     edi, [rsp + 16]
    mov     esi, r12d
    lea     edx, [r13d + 1]
    call    expr_abs1_rec
    pop     rsi
    pop     rcx
    add     rsp, 8
    pop     rdi
    pop     r10
    mov     edx, eax
    call    expr_mk_binder
    jmp     .Leab_done

.Leab_let:
    push    qword ptr [r15 + r8 + EXPR_ARENA + 4]   # name
    push    qword ptr [r15 + r8 + EXPR_ARENA + 12]  # val
    mov     rax, [rip + g_expr_cold]
    mov     eax, [rax + r8]
    push    rax                                     # body
    mov     edi, [r15 + r8 + EXPR_ARENA + 8]        # ty
    mov     esi, r12d
    mov     edx, r13d
    call    expr_abs1_rec
    push    rax
    mov     edi, [rsp + 16]
    mov     esi, r12d
    mov     edx, r13d
    call    expr_abs1_rec
    push    rax
    mov     edi, [rsp + 16]
    mov     esi, r12d
    lea     edx, [r13d + 1]
    call    expr_abs1_rec
    pop     rdx
    pop     rsi
    add     rsp, 16
    pop     rdi
    mov     ecx, eax
    call    expr_mk_let
    jmp     .Leab_done

.Leab_proj:
    push    qword ptr [r15 + r8 + EXPR_ARENA + 4]
    push    qword ptr [r15 + r8 + EXPR_ARENA + 8]
    mov     edi, [r15 + r8 + EXPR_ARENA + 12]
    mov     esi, r12d
    mov     edx, r13d
    call    expr_abs1_rec
    pop     rsi
    pop     rdi
    mov     edx, eax
    call    expr_mk_proj
    jmp     .Leab_done

.Leab_mdata:
    mov     edi, [r15 + r8 + EXPR_ARENA + 4]
    mov     esi, r12d
    mov     edx, r13d
    call    expr_abs1_rec
    mov     edi, eax
    call    expr_mk_mdata
    jmp     .Leab_done

.Leab_ret_self:
    mov     eax, ebx
.Leab_done:
    mov     r9d, [rip + g_sl_epoch]
    imul    ecx, ebx, 0x85EBCA6B
    imul    edx, r13d, 0xC2B2AE35
    xor     ecx, edx
    xor     ecx, r9d
    and     ecx, SUBST_CACHE_MASK
    shl     ecx, 4
    mov     [r15 + rcx + SUBST_CACHE],      r9d
    mov     [r15 + rcx + SUBST_CACHE + 4],  ebx
    mov     [r15 + rcx + SUBST_CACHE + 8],  r13d
    mov     [r15 + rcx + SUBST_CACHE + 12], eax
    pop     r13
    pop     r12
    pop     rbx
    ret
.Leab_no_fvar:
    # No fvar: if lbr <= depth, return e immediately; else lift loose bvars >= depth by 1
    movzx   eax, byte ptr [r15 + r8 + EXPR_ARENA + 2]
    cmp     eax, 255
    jne     .Leab_nf_lbr_ok
    mov     rax, [rip + g_expr_cold]
    mov     eax, [rax + r8 + 12]
.Leab_nf_lbr_ok:
    cmp     eax, edx
    jbe     .Leab_no_fvar_self
    mov     esi, edx
    mov     edx, 1
    jmp     expr_lift_bvars
.Leab_no_fvar_self:
    mov     eax, edi
    ret

# expr_abstract_range(edi=e, esi=fvar_base, edx=n) -> eax
# Single-pass O(|e|) batched abstraction of consecutive FVars [fvar_base .. fvar_base + n - 1].
# Replaces FVar(fvar_base + j) -> BVar(depth + n - 1 - j) and shifts BVar(m >= depth) -> BVar(m + n).
.globl expr_abstract_range
expr_abstract_range:
    test    edx, edx
    jz      .Lear_noop
    cmp     edx, 1
    je      expr_abstract1
    # Quick closed/below-range check before bumping epoch
    mov     r8d, edi
    shl     r8, 4
    movzx   eax, byte ptr [r15 + r8 + EXPR_ARENA + 3]   # small_max_fvar
    cmp     eax, 255
    je      .Lear_go
    cmp     eax, esi
    jae     .Lear_go
    movzx   eax, byte ptr [r15 + r8 + EXPR_ARENA + 2]   # small_lbr
    test    eax, eax
    jz      .Lear_noop
    xor     esi, esi                                    # start = 0
    jmp     expr_lift_bvars                             # edx = n
.Lear_noop:
    mov     eax, edi
    ret
.Lear_go:
    inc     dword ptr [rip + g_sl_epoch]
    xor     ecx, ecx                                    # depth = 0
expr_abs_range_rec:
    mov     r8d, edi
    shl     r8, 4
    movzx   eax, byte ptr [r15 + r8 + EXPR_ARENA + 3]   # small_max_fvar
    cmp     eax, 255
    je      .Lear_chk_cache
    cmp     eax, esi
    jae     .Lear_chk_cache
    movzx   eax, byte ptr [r15 + r8 + EXPR_ARENA + 2]   # small_lbr
    cmp     eax, 255
    je      .Lear_lift
    cmp     eax, ecx
    jbe     .Lear_noop
.Lear_lift:
    mov     esi, ecx                                    # start = depth
    jmp     expr_lift_bvars                             # edx = n
.Lear_chk_cache:
    mov     r9d, [rip + g_sl_epoch]
    imul    eax, edi, 0x85EBCA6B
    imul    r10d, ecx, 0xC2B2AE35
    xor     eax, r10d
    xor     eax, r9d
    and     eax, SUBST_CACHE_MASK
    shl     eax, 4
    cmp     [r15 + rax + SUBST_CACHE], r9d
    jne     .Lear_miss
    cmp     [r15 + rax + SUBST_CACHE + 4], edi
    jne     .Lear_miss
    cmp     [r15 + rax + SUBST_CACHE + 8], ecx
    jne     .Lear_miss
    mov     eax, [r15 + rax + SUBST_CACHE + 12]
    ret
.Lear_miss:
    push    rbx
    push    r12
    push    r13
    push    r14
    mov     ebx, edi                                    # e
    mov     r12d, esi                                   # fvar_base
    mov     r13d, edx                                   # n
    mov     r14d, ecx                                   # depth
    movzx   eax, byte ptr [r15 + r8 + EXPR_ARENA]
    cmp     eax, EXPR_APP
    je      .Lear_app
    cmp     eax, EXPR_FVAR
    je      .Lear_fvar
    cmp     eax, EXPR_BVAR
    je      .Lear_bvar
    cmp     eax, EXPR_LAM
    je      .Lear_binder
    cmp     eax, EXPR_FORALL
    je      .Lear_binder
    cmp     eax, EXPR_LET
    je      .Lear_let
    cmp     eax, EXPR_PROJ
    je      .Lear_proj
    cmp     eax, EXPR_MDATA
    je      .Lear_mdata
    jmp     .Lear_ret_self
.Lear_bvar:
    mov     eax, [r15 + r8 + EXPR_ARENA + 4]
    cmp     eax, r14d
    jb      .Lear_ret_self
    lea     edi, [eax + r13d]
    call    expr_mk_bvar
    jmp     .Lear_done
.Lear_fvar:
    mov     eax, [r15 + r8 + EXPR_ARENA + 4]            # fid
    sub     eax, r12d                                   # j = fid - fvar_base
    cmp     eax, r13d
    jae     .Lear_ret_self
    mov     edi, r13d
    dec     edi
    sub     edi, eax                                    # n - 1 - j
    add     edi, r14d                                   # depth + n - 1 - j
    call    expr_mk_bvar
    jmp     .Lear_done
.Lear_app:
    push    qword ptr [r15 + r8 + EXPR_ARENA + 8]       # arg
    mov     edi, [r15 + r8 + EXPR_ARENA + 4]            # fn
    mov     esi, r12d
    mov     edx, r13d
    mov     ecx, r14d
    call    expr_abs_range_rec
    pop     rdi                                         # arg
    push    rax                                         # new_fn
    mov     esi, r12d
    mov     edx, r13d
    mov     ecx, r14d
    call    expr_abs_range_rec
    pop     rdi                                         # new_fn
    mov     esi, eax                                    # new_arg
    mov     r8, rbx
    shl     r8, 4
    cmp     edi, [r15 + r8 + EXPR_ARENA + 4]
    jne     .Lear_app_mk
    cmp     esi, [r15 + r8 + EXPR_ARENA + 8]
    je      .Lear_ret_self
.Lear_app_mk:
    call    expr_mk_app
    jmp     .Lear_done
.Lear_binder:
    push    rax                                         # tag
    push    qword ptr [r15 + r8 + EXPR_ARENA + 4]       # name
    push    qword ptr [r15 + r8 + EXPR_ARENA + 12]      # body
    movzx   eax, byte ptr [r15 + r8 + EXPR_ARENA + 1]
    shr     eax, 2
    push    rax                                         # binfo
    mov     edi, [r15 + r8 + EXPR_ARENA + 8]            # dom
    mov     esi, r12d
    mov     edx, r13d
    mov     ecx, r14d
    call    expr_abs_range_rec
    push    rax                                         # new_dom
    mov     edi, [rsp + 16]                             # body
    mov     esi, r12d
    mov     edx, r13d
    lea     ecx, [r14d + 1]
    call    expr_abs_range_rec
    pop     rsi                                         # new_dom
    pop     rcx                                         # binfo
    add     rsp, 8                                      # pop body
    pop     rdi                                         # name
    pop     r10                                         # tag
    mov     edx, eax                                    # new_body
    mov     r8, rbx
    shl     r8, 4
    cmp     esi, [r15 + r8 + EXPR_ARENA + 8]
    jne     .Lear_bind_mk
    cmp     edx, [r15 + r8 + EXPR_ARENA + 12]
    je      .Lear_ret_self
.Lear_bind_mk:
    call    expr_mk_binder
    jmp     .Lear_done
.Lear_let:
    push    qword ptr [r15 + r8 + EXPR_ARENA + 4]       # name
    push    qword ptr [r15 + r8 + EXPR_ARENA + 12]      # val
    mov     rax, [rip + g_expr_cold]
    mov     eax, [rax + r8]
    push    rax                                         # body
    mov     edi, [r15 + r8 + EXPR_ARENA + 8]            # ty
    mov     esi, r12d
    mov     edx, r13d
    mov     ecx, r14d
    call    expr_abs_range_rec
    push    rax                                         # new_ty
    mov     edi, [rsp + 16]                             # val
    mov     esi, r12d
    mov     edx, r13d
    mov     ecx, r14d
    call    expr_abs_range_rec
    push    rax                                         # new_val
    mov     edi, [rsp + 16]                             # body
    mov     esi, r12d
    mov     edx, r13d
    lea     ecx, [r14d + 1]
    call    expr_abs_range_rec
    pop     rdx                                         # new_val
    pop     rsi                                         # new_ty
    add     rsp, 16                                     # pop body, val
    pop     rdi                                         # name
    mov     ecx, eax                                    # new_body
    call    expr_mk_let
    jmp     .Lear_done
.Lear_proj:
    push    qword ptr [r15 + r8 + EXPR_ARENA + 4]
    push    qword ptr [r15 + r8 + EXPR_ARENA + 8]
    mov     edi, [r15 + r8 + EXPR_ARENA + 12]
    mov     esi, r12d
    mov     edx, r13d
    mov     ecx, r14d
    call    expr_abs_range_rec
    pop     rsi
    pop     rdi
    mov     edx, eax
    call    expr_mk_proj
    jmp     .Lear_done
.Lear_mdata:
    mov     edi, [r15 + r8 + EXPR_ARENA + 4]
    mov     esi, r12d
    mov     edx, r13d
    mov     ecx, r14d
    call    expr_abs_range_rec
    mov     edi, eax
    call    expr_mk_mdata
    jmp     .Lear_done
.Lear_ret_self:
    mov     eax, ebx
.Lear_done:
    mov     r9d, [rip + g_sl_epoch]
    imul    ecx, ebx, 0x85EBCA6B
    imul    edx, r14d, 0xC2B2AE35
    xor     ecx, edx
    xor     ecx, r9d
    and     ecx, SUBST_CACHE_MASK
    shl     ecx, 4
    mov     [r15 + rcx + SUBST_CACHE],      r9d
    mov     [r15 + rcx + SUBST_CACHE + 4],  ebx
    mov     [r15 + rcx + SUBST_CACHE + 8],  r14d
    mov     [r15 + rcx + SUBST_CACHE + 12], eax
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    ret

# expr_abstract1(edi=e, esi=fvar_id) -> eax
.globl expr_abstract1
expr_abstract1:
    mov     r8d, edi
    shl     r8, 4
    test    byte ptr [r15 + r8 + EXPR_ARENA + 1], 1
    jz      .Leab_top_no_fvar
    mov     eax, [rip + g_sl_epoch]
    inc     eax
    cmp     eax, 2
    jae     .Leab_ep_ok
    mov     eax, 2
.Leab_ep_ok:
    mov     [rip + g_sl_epoch], eax
    xor     edx, edx
    jmp     expr_abs1_rec
.Leab_top_no_fvar:
    cmp     byte ptr [r15 + r8 + EXPR_ARENA + 2], 0
    je      .Leab_no_fvar_self
    xor     esi, esi
    mov     edx, 1
    jmp     expr_lift_bvars

.section .bss
.align 4
.globl g_sl_epoch
g_sl_epoch: .long 0
.section .text

# expr_subst_levels(edi=e, esi=params_off, edx=args_off, ecx=len) -> eax
.globl expr_subst_levels
expr_subst_levels:
    test    ecx, ecx
    jz      .Lesl_self
    mov     r8d, edi
    shl     r8, 4
    test    byte ptr [r15 + r8 + EXPR_ARENA + 1], 2   # has_level_param?
    jz      .Lesl_self
    # Identity-substitution fast exit: if every args[i] == LVL_PARAM(params[i]), return e!
    xor     r9d, r9d
.Lesl_id_lp:
    cmp     r9d, ecx
    jae     .Lesl_self
    lea     r10d, [edx + r9d * 4]
    mov     eax, [r15 + r10]
    shl     rax, 4
    cmp     dword ptr [r15 + rax + LEVEL_ARENA], LVL_PARAM
    jne     .Lesl_not_id
    lea     r11d, [esi + r9d * 4]
    mov     r11d, [r15 + r11]
    cmp     [r15 + rax + LEVEL_ARENA + 4], r11d
    jne     .Lesl_not_id
    inc     r9d
    jmp     .Lesl_id_lp
.Lesl_not_id:
    # Persistent cross-call LSUBST_CACHE (0x37200000, 4,096 x 32B = 128 KiB) for ALL len >= 1
    cmp     dword ptr [rip + g_decl_mark], 0xFFFFFFFF
    je      .Lesl_nocache
    cmp     ecx, 3
    ja      .Lesl_ge4_push
    # Frameless LSUBST_CACHE lookup for len in 1..3 (0 pushes/pops on ~90% cache hit!)
    mov     r8d, [r15 + rdx]            # a0
    xor     r9d, r9d                    # a1 = 0
    xor     r10d, r10d                  # a2 = 0
    cmp     ecx, 2
    jb      .Lesl_fr_h
    mov     r9d, [r15 + rdx + 4]        # a1
    cmp     ecx, 3
    jb      .Lesl_fr_h
    mov     r10d, [r15 + rdx + 8]       # a2
.Lesl_fr_h:
    imul    eax, edi, 0x9E3779B1
    imul    r11d, r8d, 0x85EBCA6B
    xor     eax, r11d
    imul    r11d, r9d, 0xC2B2AE35
    xor     eax, r11d
    imul    r11d, r10d, 0x27D4EB2D
    xor     eax, r11d
    mov     r11d, eax
    shr     r11d, 16
    xor     eax, r11d
    and     eax, 0xFFF
    shl     eax, 5                      # slot_off (0..0x1FFE0)
    mov     r11d, eax
    cmp     [r15 + r11 + LSUBST_CACHE], edi
    jne     .Lesl_fr_miss
    cmp     [r15 + r11 + LSUBST_CACHE + 4], esi
    jne     .Lesl_fr_miss
    cmp     [r15 + r11 + LSUBST_CACHE + 8], r8d
    jne     .Lesl_fr_miss
    cmp     [r15 + r11 + LSUBST_CACHE + 12], r9d
    jne     .Lesl_fr_miss
    cmp     [r15 + r11 + LSUBST_CACHE + 16], r10d
    jne     .Lesl_fr_miss
    mov     eax, [r15 + r11 + LSUBST_CACHE + 20]
    lea     r8d, [ecx + 4]              # persistent tag = 4 | len
    cmp     eax, r8d
    je      .Lesl_fr_hit
    mov     r8d, [rip + g_trans_epoch]
    shl     r8d, 3
    or      r8d, ecx                    # transient tag = (g_trans_epoch << 3) | len
    cmp     eax, r8d
    jne     .Lesl_fr_miss
.Lesl_fr_hit:
    mov     eax, [r15 + r11 + LSUBST_CACHE + 24]
    ret
.Lesl_fr_miss:
    push    rbx
    push    r12
    push    r13
    push    r14
    push    rbp
    mov     ebx, edi                    # e
    mov     r12d, esi                   # params_off
    mov     r13d, edx                   # args_off
    mov     r14d, ecx                   # len
    mov     ebp, r11d                   # slot_off
    mov     r8d, [r15 + r13]            # reload a0 (clobbered on epoch check)
    jmp     .Lesl_lsc_miss
.Lesl_ge4_push:
    push    rbx
    push    r12
    push    r13
    push    r14
    push    rbp
    mov     ebx, edi                    # e
    mov     r12d, esi                   # params_off
    mov     r13d, edx                   # args_off
    mov     r14d, ecx                   # len
.Lesl_lsc_ge4:
    mov     r8d, r13d                   # +8  = args_off
    mov     r9d, 0x811C9DC5             # +12 = FNV-1a hash of args[0..len-1]
    lea     rsi, [r15 + r13]
    xor     ecx, ecx
.Lesl_fnv_lp:
    xor     r9d, [rsi + rcx * 4]
    imul    r9d, r9d, 0x01000193
    inc     ecx
    cmp     ecx, r14d
    jb      .Lesl_fnv_lp
    mov     r10d, r14d                  # +16 = len
    imul    eax, ebx, 0x9E3779B1
    imul    ebp, r12d, 0x85EBCA6B
    xor     eax, ebp
    xor     eax, r9d
    mov     ebp, eax
    shr     ebp, 16
    xor     eax, ebp
    and     eax, 0xFFF
    shl     eax, 5
    mov     ebp, eax
    cmp     [r15 + rbp + LSUBST_CACHE], ebx
    jne     .Lesl_lsc_miss
    cmp     [r15 + rbp + LSUBST_CACHE + 4], r12d
    jne     .Lesl_lsc_miss
    cmp     [r15 + rbp + LSUBST_CACHE + 16], r14d
    jne     .Lesl_lsc_miss
    mov     eax, [r15 + rbp + LSUBST_CACHE + 20]
    cmp     eax, 4
    je      .Lesl_ge4_chk
    mov     edx, [rip + g_trans_epoch]
    shl     edx, 3
    cmp     eax, edx
    jne     .Lesl_lsc_miss
.Lesl_ge4_chk:
    mov     ecx, [r15 + rbp + LSUBST_CACHE + 8]
    cmp     ecx, r13d
    je      .Lesl_lsc_hit
    cmp     [r15 + rbp + LSUBST_CACHE + 12], r9d
    jne     .Lesl_lsc_miss
    lea     rdi, [r15 + rcx]
    xor     edx, edx
.Lesl_ge4_cmp:
    mov     eax, [rsi + rdx * 4]
    cmp     eax, [rdi + rdx * 4]
    jne     .Lesl_lsc_miss
    inc     edx
    cmp     edx, r14d
    jb      .Lesl_ge4_cmp
.Lesl_lsc_hit:
    mov     eax, [r15 + rbp + LSUBST_CACHE + 24]
    pop     rbp
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    ret
.Lesl_lsc_miss:
    push    r8
    push    r9
    push    r10
    sub     rsp, 8                      # 16B align (5 pushes + 3 pushes + 8 + retaddr = 80B)
    mov     eax, [rip + g_sl_epoch]
    inc     eax
    cmp     eax, 2
    jae     .Lesl_lsc_ep_ok
    mov     eax, 2
.Lesl_lsc_ep_ok:
    mov     [rip + g_sl_epoch], eax
    mov     edi, ebx
    mov     esi, r12d
    mov     edx, r13d
    mov     ecx, r14d
    call    expr_subst_levels_rec
    add     rsp, 8
    pop     r10
    pop     r9
    pop     r8
    test    eax, eax
    jz      .Lesl_lsc_ret
    mov     [r15 + rbp + LSUBST_CACHE],      ebx
    mov     [r15 + rbp + LSUBST_CACHE + 4],  r12d
    mov     [r15 + rbp + LSUBST_CACHE + 8],  r8d
    mov     [r15 + rbp + LSUBST_CACHE + 12], r9d
    mov     [r15 + rbp + LSUBST_CACHE + 16], r10d
    mov     [r15 + rbp + LSUBST_CACHE + 24], eax
    cmp     r14d, 3
    ja      .Lesl_lsc_tag4
    lea     edx, [r14d + 4]             # persistent tag = 4 | len
    cmp     ebx, [rip + g_decl_mark]
    jae     .Lesl_lsc_trans
    cmp     eax, [rip + g_decl_mark]
    jb      .Lesl_lsc_tag_ok
.Lesl_lsc_trans:
    mov     edx, [rip + g_trans_epoch]
    shl     edx, 3
    or      edx, r14d
    jmp     .Lesl_lsc_tag_ok
.Lesl_lsc_tag4:
    mov     edx, 4                      # persistent tag for len >= 4
    cmp     ebx, [rip + g_decl_mark]
    jae     .Lesl_lsc_trans4
    cmp     eax, [rip + g_decl_mark]
    jae     .Lesl_lsc_trans4
    cmp     r13d, [rip + g_par_base_aux_ptr]
    jb      .Lesl_lsc_tag_ok
.Lesl_lsc_trans4:
    mov     edx, [rip + g_trans_epoch]
    shl     edx, 3
.Lesl_lsc_tag_ok:
    mov     [r15 + rbp + LSUBST_CACHE + 20], edx
.Lesl_lsc_ret:
    pop     rbp
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    ret

.Lesl_nocache:
    # Bump g_sl_epoch (always >= 2 so it never collides with expr_instantiate tag 1)
    mov     eax, [rip + g_sl_epoch]
    inc     eax
    cmp     eax, 2
    jae     .Lesl_ep_ok
    mov     eax, 2
.Lesl_ep_ok:
    mov     [rip + g_sl_epoch], eax
    jmp     expr_subst_levels_rec

expr_subst_levels_rec:
    mov     r8d, edi
    shl     r8, 4
    test    byte ptr [r15 + r8 + EXPR_ARENA + 1], 2   # has_level_param?
    jz      .Lesl_self

    # Lookup SUBST_CACHE keyed by (g_sl_epoch, e) in L1/L2-hot 4096-entry slice
    mov     r9d, [rip + g_sl_epoch]
    mov     eax, edi
    imul    eax, eax, 0x9E3779B9
    xor     eax, r9d
    and     eax, SUBST_CACHE_MASK
    shl     eax, 4
    cmp     [r15 + rax + SUBST_CACHE], r9d
    jne     .Lesl_miss
    cmp     [r15 + rax + SUBST_CACHE + 4], edi
    jne     .Lesl_miss
    mov     eax, [r15 + rax + SUBST_CACHE + 12]
    ret

.Lesl_miss:
    push    rbx
    push    r12
    push    r13
    push    r14
    mov     ebx, edi
    mov     r12d, esi                   # params_off
    mov     r13d, edx                   # args_off
    mov     r14d, ecx                   # len
    movzx     eax, byte ptr [r15 + r8 + EXPR_ARENA]

    cmp     eax, EXPR_APP
    je      .Lesl_app
    cmp     eax, EXPR_CONST
    je      .Lesl_const
    cmp     eax, EXPR_LAM
    je      .Lesl_binder
    cmp     eax, EXPR_FORALL
    je      .Lesl_binder
    cmp     eax, EXPR_SORT
    je      .Lesl_sort
    cmp     eax, EXPR_LET
    je      .Lesl_let
    cmp     eax, EXPR_PROJ
    je      .Lesl_proj
    cmp     eax, EXPR_MDATA
    je      .Lesl_mdata
    mov     eax, ebx
    jmp     .Lesl_done

.Lesl_sort:
    mov     edi, [r15 + r8 + EXPR_ARENA + 4]
    push    rdi
    mov     esi, r12d
    mov     edx, r13d
    mov     ecx, r14d
    call    level_subst
    pop     rcx
    cmp     eax, ecx
    je      .Lesl_ret_self
    mov     edi, eax
    call    expr_mk_sort
    jmp     .Lesl_done

.Lesl_const:
    mov     ecx, [r15 + r8 + EXPR_ARENA + 12]   # lvls_len
    test    ecx, ecx
    jz      .Lesl_ret_self
    push    rbx                                     # save orig expr e
    push    qword ptr [r15 + r8 + EXPR_ARENA + 4]   # name
    push    qword ptr [r15 + r8 + EXPR_ARENA + 8]   # old_lvls_off
    push    rcx                                     # lvls_len
    mov     edi, ecx
    call    aux_alloc
    test    eax, eax
    jz      .Lesl_const_oom
    push    rax                                     # new_lvls_off
    push    0                                       # changed flag (0)
    xor     ebx, ebx
.Lesl_cloop:
    cmp     ebx, [rsp + 16]
    jae     .Lesl_cdone
    mov     eax, [rsp + 24]                         # old_lvls_off
    lea     edx, [eax + ebx * 4]
    mov     edi, [r15 + rdx]
    push    rdi
    mov     esi, r12d
    mov     edx, r13d
    mov     ecx, r14d
    call    level_subst
    pop     rdi
    cmp     eax, edi
    je      .Lesl_c_same
    mov     qword ptr [rsp], 1                      # changed = 1
.Lesl_c_same:
    mov     edx, [rsp + 8]                          # new_lvls_off
    lea     ecx, [edx + ebx * 4]
    mov     [r15 + rcx], eax
    inc     ebx
    jmp     .Lesl_cloop
.Lesl_cdone:
    pop     rax                                     # changed
    test    rax, rax
    jnz     .Lesl_c_mk
    # Unchanged! Reclaim aux_alloc and return orig expr e without expr_mk_const!
    pop     rcx                                     # new_lvls_off
    pop     rdx                                     # lvls_len
    add     rsp, 16                                 # pop old_lvls_off & name
    pop     rbx                                     # restore orig expr e
    lea     edx, [ecx + edx * 4]
    cmp     [rip + g_aux_ptr], edx
    jne     .Lesl_ret_self
    mov     [rip + g_aux_ptr], ecx
    jmp     .Lesl_ret_self
.Lesl_c_mk:
    mov     rsi, [rsp]                              # new_lvls_off (keep on stack)
    mov     rdx, [rsp + 8]                          # lvls_len
    mov     rdi, [rsp + 24]                         # name
    mov     edi, edi
    mov     esi, esi
    mov     edx, edx
    call    expr_mk_const
    # Reclaim aux_alloc if expr_mk_const hit an existing Const node!
    pop     rcx                                     # new_lvls_off
    pop     rdx                                     # lvls_len
    add     rsp, 16                                 # pop old_lvls_off & name
    pop     rbx                                     # restore orig expr e
    test    eax, eax
    jz      .Lesl_done
    mov     r8d, eax
    shl     r8, 4
    cmp     [r15 + r8 + EXPR_ARENA + 8], ecx
    je      .Lesl_done
    lea     edx, [ecx + edx * 4]
    cmp     [rip + g_aux_ptr], edx
    jne     .Lesl_done
    mov     [rip + g_aux_ptr], ecx
    jmp     .Lesl_done
.Lesl_const_oom:
    add     rsp, 24
    pop     rbx
    xor     eax, eax
    jmp     .Lesl_done_nocache

.Lesl_app:
    mov     edi, [r15 + r8 + EXPR_ARENA + 4]
    mov     eax, [r15 + r8 + EXPR_ARENA + 8]
    push    rax
    mov     r9d, edi
    shl     r9, 4
    test    byte ptr [r15 + r9 + EXPR_ARENA + 1], 2
    jnz     .Lesl_app_call_fn
    mov     eax, edi
    jmp     .Lesl_app_got_fn
.Lesl_app_call_fn:
    mov     esi, r12d
    mov     edx, r13d
    mov     ecx, r14d
    call    expr_subst_levels_rec
.Lesl_app_got_fn:
    pop     rdi
    push    rax
    mov     r9d, edi
    shl     r9, 4
    test    byte ptr [r15 + r9 + EXPR_ARENA + 1], 2
    jnz     .Lesl_app_call_arg
    mov     eax, edi
    jmp     .Lesl_app_got_arg
.Lesl_app_call_arg:
    mov     esi, r12d
    mov     edx, r13d
    mov     ecx, r14d
    call    expr_subst_levels_rec
.Lesl_app_got_arg:
    pop     rdi
    mov     esi, eax
    mov     r8, rbx
    shl     r8, 4
    cmp     edi, [r15 + r8 + EXPR_ARENA + 4]
    jne     .Lesl_app_mk
    cmp     esi, [r15 + r8 + EXPR_ARENA + 8]
    je      .Lesl_ret_self
.Lesl_app_mk:
    call    expr_mk_app
    jmp     .Lesl_done

.Lesl_binder:
    push    rax
    push    qword ptr [r15 + r8 + EXPR_ARENA + 4]
    push    qword ptr [r15 + r8 + EXPR_ARENA + 12]
    movzx   eax, byte ptr [r15 + r8 + EXPR_ARENA + 1]
    shr     eax, 2
    push    rax
    mov     edi, [r15 + r8 + EXPR_ARENA + 8]
    mov     esi, r12d
    mov     edx, r13d
    mov     ecx, r14d
    call    expr_subst_levels_rec
    push    rax
    mov     edi, [rsp + 16]
    mov     esi, r12d
    mov     edx, r13d
    mov     ecx, r14d
    call    expr_subst_levels_rec
    pop     rsi
    pop     rcx
    add     rsp, 8
    pop     rdi
    pop     r10
    mov     edx, eax
    mov     r8, rbx
    shl     r8, 4
    cmp     esi, [r15 + r8 + EXPR_ARENA + 8]
    jne     .Lesl_bind_mk
    cmp     edx, [r15 + r8 + EXPR_ARENA + 12]
    je      .Lesl_ret_self
.Lesl_bind_mk:
    call    expr_mk_binder
    jmp     .Lesl_done

.Lesl_let:
    push    qword ptr [r15 + r8 + EXPR_ARENA + 4]
    push    qword ptr [r15 + r8 + EXPR_ARENA + 12]
    mov     rax, [rip + g_expr_cold]
    mov     eax, [rax + r8]
    push    rax
    mov     edi, [r15 + r8 + EXPR_ARENA + 8]
    mov     esi, r12d
    mov     edx, r13d
    mov     ecx, r14d
    call    expr_subst_levels_rec
    push    rax
    mov     edi, [rsp + 16]
    mov     esi, r12d
    mov     edx, r13d
    mov     ecx, r14d
    call    expr_subst_levels_rec
    push    rax
    mov     edi, [rsp + 16]
    mov     esi, r12d
    mov     edx, r13d
    mov     ecx, r14d
    call    expr_subst_levels_rec
    pop     rdx
    pop     rsi
    add     rsp, 16
    pop     rdi
    mov     ecx, eax
    call    expr_mk_let
    jmp     .Lesl_done

.Lesl_proj:
    push    qword ptr [r15 + r8 + EXPR_ARENA + 4]
    push    qword ptr [r15 + r8 + EXPR_ARENA + 8]
    mov     edi, [r15 + r8 + EXPR_ARENA + 12]
    mov     esi, r12d
    mov     edx, r13d
    mov     ecx, r14d
    call    expr_subst_levels_rec
    pop     rsi
    pop     rdi
    mov     edx, eax
    call    expr_mk_proj
    jmp     .Lesl_done

.Lesl_mdata:
    mov     edi, [r15 + r8 + EXPR_ARENA + 4]
    mov     esi, r12d
    mov     edx, r13d
    mov     ecx, r14d
    call    expr_subst_levels_rec
    mov     edi, eax
    call    expr_mk_mdata
    jmp     .Lesl_done

.Lesl_ret_self:
    mov     eax, ebx
.Lesl_done:
    test    eax, eax
    jz      .Lesl_done_nocache
    mov     r9d, [rip + g_sl_epoch]
    mov     ecx, ebx
    imul    ecx, ecx, 0x9E3779B9
    xor     ecx, r9d
    and     ecx, SUBST_CACHE_MASK
    shl     ecx, 4
    mov     [r15 + rcx + SUBST_CACHE],      r9d
    mov     [r15 + rcx + SUBST_CACHE + 4],  ebx
    mov     dword ptr [r15 + rcx + SUBST_CACHE + 8], 0
    mov     [r15 + rcx + SUBST_CACHE + 12], eax
.Lesl_done_nocache:
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    ret
.Lesl_self:
    mov     eax, edi
    ret

# =============================================================================
# NAT ARITHMETIC ON LitNat ExprIds (64-bit fast path; big-int returns 0 if >64b)
# =============================================================================

# Helper: lit_nat_u128(edi=e) -> rax=lo64, rdx=hi64, ecx=1 if <=128b else 0
lit_nat_u128:
    mov     r8d, edi
    shl     r8, 4
    mov     ecx, [r15 + r8 + EXPR_ARENA + 12]   # num_limbs (0 for <=64b)
    test    ecx, ecx
    jz      .Lln128_64
    cmp     ecx, 4
    ja      .Lln128_big
    mov     r9d, [r15 + r8 + EXPR_ARENA + 4]    # limbs_off
    mov     eax, [r15 + r9]
    mov     r10d, [r15 + r9 + 4]
    shl     r10, 32
    or      rax, r10
    mov     edx, [r15 + r9 + 8]
    cmp     ecx, 3
    je      .Lln128_ok
    mov     r10d, [r15 + r9 + 12]
    shl     r10, 32
    or      rdx, r10
.Lln128_ok:
    mov     ecx, 1
    ret
.Lln128_64:
    mov     eax, [r15 + r8 + EXPR_ARENA + 4]
    mov     r10d, [r15 + r8 + EXPR_ARENA + 8]
    shl     r10, 32
    or      rax, r10
    xor     edx, edx
    mov     ecx, 1
    ret
.Lln128_big:
    xor     ecx, ecx
    ret

# Helper: u128_to_lit_nat(rdi=lo64, rsi=hi64) -> eax (ExprId)
u128_to_lit_nat:
    test    rsi, rsi
    jz      u64_to_lit_nat
    push    rdi
    push    rsi
    mov     edi, 4
    call    aux_alloc
    pop     rsi
    pop     rdi
    test    eax, eax
    jz      .Lu128_fail
    mov     [r15 + rax],      rdi
    mov     [r15 + rax + 8],  rsi
    mov     edi, eax
    mov     esi, 4
    jmp     expr_mk_lit_nat_big
.Lu128_fail:
    xor     eax, eax
    ret

# Helper: lit_nat_u64(edi=e) -> rax=val, edx=1 if <=64b else edx=0
lit_nat_u64:
    mov     r8d, edi
    shl     r8, 4
    cmp     dword ptr [r15 + r8 + EXPR_ARENA + 12], 0
    jne     .Llnu_big
    mov     eax, [r15 + r8 + EXPR_ARENA + 4]    # lo
    mov     ecx, [r15 + r8 + EXPR_ARENA + 8]    # hi
    shl     rcx, 32
    or      rax, rcx
    mov     edx, 1
    ret
.Llnu_big:
    xor     edx, edx
    ret

# Helper: u64_to_lit_nat(rdi=val) -> eax (ExprId)
.globl u64_to_lit_nat
u64_to_lit_nat:
    mov     rsi, rdi
    shr     rsi, 32
    mov     edi, edi
    jmp     expr_mk_lit_nat

.globl nat_is_zero
nat_is_zero:
    mov     r8d, edi
    shl     r8, 4
    cmp     dword ptr [r15 + r8 + EXPR_ARENA + 12], 0
    jne     .Lniz_no
    mov     eax, [r15 + r8 + EXPR_ARENA + 4]
    or      eax, [r15 + r8 + EXPR_ARENA + 8]
    sete    al
    movzx   eax, al
    ret
.Lniz_no:
    xor     eax, eax
    ret

.globl nat_succ
nat_succ:
    call    lit_nat_u128
    test    ecx, ecx
    jz      nat_succ_big
    add     rax, 1
    adc     rdx, 0
    jc      nat_succ_big
    mov     rdi, rax
    mov     rsi, rdx
    jmp     u128_to_lit_nat

.globl nat_pred
nat_pred:
    call    lit_nat_u128
    test    ecx, ecx
    jz      nat_pred_big
    mov     rcx, rax
    or      rcx, rdx
    jz      .Lnp_z
    sub     rax, 1
    sbb     rdx, 0
.Lnp_z:
    mov     rdi, rax
    mov     rsi, rdx
    jmp     u128_to_lit_nat

.globl nat_add
nat_add:
    push    rbx
    push    r12
    push    rdi
    push    rsi
    call    lit_nat_u128
    test    ecx, ecx
    jz      .Lnadd_big
    mov     rbx, rax
    mov     r12, rdx
    mov     rdi, [rsp]
    call    lit_nat_u128
    test    ecx, ecx
    jz      .Lnadd_big
    add     rax, rbx
    adc     rdx, r12
    jc      .Lnadd_big
    add     rsp, 16
    mov     rdi, rax
    mov     rsi, rdx
    call    u128_to_lit_nat
    pop     r12
    pop     rbx
    ret
.Lnadd_big:
    pop     rsi
    pop     rdi
    pop     r12
    pop     rbx
    jmp     nat_add_big

.globl nat_sub
nat_sub:
    push    rbx
    push    r12
    push    rdi
    push    rsi
    call    lit_nat_u128
    test    ecx, ecx
    jz      .Lnsub_big
    mov     rbx, rax
    mov     r12, rdx
    mov     rdi, [rsp]
    call    lit_nat_u128
    test    ecx, ecx
    jz      .Lnsub_big
    add     rsp, 16
    sub     rbx, rax
    sbb     r12, rdx
    jnc     .Lns_ok
    xor     ebx, ebx
    xor     r12d, r12d
.Lns_ok:
    mov     rdi, rbx
    mov     rsi, r12
    call    u128_to_lit_nat
    pop     r12
    pop     rbx
    ret
.Lnsub_big:
    pop     rsi
    pop     rdi
    pop     r12
    pop     rbx
    jmp     nat_sub_big

# Helper: u128_divmod(rdi=n_lo, rsi=n_hi, rdx=d_lo, rcx=d_hi)
#   Assumes d != 0. Returns rax=q_lo, rdx=q_hi, r8=r_lo, r9=r_hi.
u128_divmod:
    test    rsi, rsi
    jnz     .Lud_slow
    test    rcx, rcx
    jnz     .Lud_slow
    # Fast path: 64-bit / 64-bit
    mov     r10, rdx
    mov     rax, rdi
    xor     edx, edx
    div     r10
    mov     r8, rdx                     # r_lo
    xor     r9d, r9d                    # r_hi
    xor     edx, edx                    # q_hi
    ret
.Lud_slow:
    # Binary long division: q = r11:r10, r = r9:r8, n = rsi:rdi, d = rcx:rdx
    xor     r8d, r8d                    # r_lo
    xor     r9d, r9d                    # r_hi
    xor     r10d, r10d                  # q_lo
    xor     r11d, r11d                  # q_hi
    mov     eax, 128
.Lud_loop:
    # Shift n left by 1, carry into r
    shl     rdi, 1
    rcl     rsi, 1
    rcl     r8, 1
    rcl     r9, 1
    # Shift q left by 1
    shl     r10, 1
    rcl     r11, 1
    # If r >= d: r -= d, q_lo |= 1
    cmp     r9, rcx
    jb      .Lud_next
    ja      .Lud_sub
    cmp     r8, rdx
    jb      .Lud_next
.Lud_sub:
    sub     r8, rdx
    sbb     r9, rcx
    or      r10, 1
.Lud_next:
    dec     eax
    jnz     .Lud_loop
    mov     rax, r10
    mov     rdx, r11
    ret

.globl nat_mul
nat_mul:
    push    rbx
    push    r12
    push    rdi
    push    rsi
    call    lit_nat_u128
    test    ecx, ecx
    jz      .Lnmul_big
    mov     rbx, rax                    # a_lo
    mov     r12, rdx                    # a_hi
    mov     rdi, [rsp]
    call    lit_nat_u128
    test    ecx, ecx
    jz      .Lnmul_big
    # a = r12:rbx, b = rdx:rax
    mov     r8, rax                     # b_lo
    mov     r9, rdx                     # b_hi
    # If both a_hi != 0 and b_hi != 0 -> overflow
    test    r12, r12
    jz      .Lnmul_chk2
    test    r9, r9
    jnz     .Lnmul_big
.Lnmul_chk2:
    # lo:hi = a_lo * b_lo
    mov     rax, rbx
    mul     r8                          # rdx:rax = a_lo * b_lo
    mov     r10, rax                    # res_lo
    mov     r11, rdx                    # res_hi
    # += a_hi * b_lo << 64
    test    r12, r12
    jz      .Lnmul_c2
    mov     rax, r12
    mul     r8
    test    rdx, rdx
    jnz     .Lnmul_big
    add     r11, rax
    jc      .Lnmul_big
.Lnmul_c2:
    # += a_lo * b_hi << 64
    test    r9, r9
    jz      .Lnmul_done
    mov     rax, rbx
    mul     r9
    test    rdx, rdx
    jnz     .Lnmul_big
    add     r11, rax
    jc      .Lnmul_big
.Lnmul_done:
    add     rsp, 16
    mov     rdi, r10
    mov     rsi, r11
    call    u128_to_lit_nat
    pop     r12
    pop     rbx
    ret
.Lnmul_big:
    pop     rsi
    pop     rdi
    pop     r12
    pop     rbx
    jmp     nat_mul_big

.globl nat_div
nat_div:
    push    rbx
    push    r12
    push    rdi
    push    rsi
    call    lit_nat_u128
    test    ecx, ecx
    jz      .Lndiv_big
    mov     rbx, rax                    # n_lo
    mov     r12, rdx                    # n_hi
    mov     rdi, [rsp]
    call    lit_nat_u128
    test    ecx, ecx
    jz      .Lndiv_big
    add     rsp, 16
    mov     rcx, rax
    or      rcx, rdx
    jz      .Lnd_zero
    mov     rdi, rbx
    mov     rsi, r12
    mov     rcx, rdx
    mov     rdx, rax
    call    u128_divmod
    mov     rdi, rax
    mov     rsi, rdx
    call    u128_to_lit_nat
    pop     r12
    pop     rbx
    ret
.Lnd_zero:
    xor     edi, edi
    xor     esi, esi
    call    u128_to_lit_nat
    pop     r12
    pop     rbx
    ret
.Lndiv_big:
    pop     rsi
    pop     rdi
    pop     r12
    pop     rbx
    jmp     nat_div_big

.globl nat_mod
nat_mod:
    push    rbx
    push    r12
    push    rdi
    push    rsi
    call    lit_nat_u128
    test    ecx, ecx
    jz      .Lnmod_big
    mov     rbx, rax                    # n_lo
    mov     r12, rdx                    # n_hi
    mov     rdi, [rsp]
    call    lit_nat_u128
    test    ecx, ecx
    jz      .Lnmod_big
    add     rsp, 16
    mov     rcx, rax
    or      rcx, rdx
    jz      .Lnm_z
    mov     rdi, rbx
    mov     rsi, r12
    mov     rcx, rdx
    mov     rdx, rax
    call    u128_divmod
    mov     rdi, r8
    mov     rsi, r9
    call    u128_to_lit_nat
    pop     r12
    pop     rbx
    ret
.Lnm_z:
    mov     rdi, rbx
    mov     rsi, r12
    call    u128_to_lit_nat
    pop     r12
    pop     rbx
    ret
.Lnmod_big:
    pop     rsi
    pop     rdi
    pop     r12
    pop     rbx
    jmp     nat_mod_big

.globl nat_beq
nat_beq:
    cmp     edi, esi
    je      .Lnb_yes
    mov     r8d, edi
    shl     r8, 4
    mov     r9d, esi
    shl     r9, 4
    mov     edx, [r15 + r8 + EXPR_ARENA + 12]   # c1 (0 for <=64b, else num_limbs)
    cmp     edx, [r15 + r9 + EXPR_ARENA + 12]   # c2
    jne     .Lnb_no
    test    edx, edx
    jnz     .Lnb_big
    mov     rax, [r15 + r8 + EXPR_ARENA + 4]
    cmp     rax, [r15 + r9 + EXPR_ARENA + 4]
    sete    al
    movzx   eax, al
    ret
.Lnb_big:
    mov     edi, [r15 + r8 + EXPR_ARENA + 4]
    mov     esi, [r15 + r9 + EXPR_ARENA + 4]
    jmp     u32_arr_eq
.Lnb_yes:
    mov     eax, 1
    ret
.Lnb_no:
    xor     eax, eax
    ret

.globl nat_ble
nat_ble:
    push    rbx
    push    r12
    push    rdi
    push    rsi
    call    lit_nat_u128
    test    ecx, ecx
    jz      .Lnble_big
    mov     rbx, rax
    mov     r12, rdx
    mov     rdi, [rsp]
    call    lit_nat_u128
    test    ecx, ecx
    jz      .Lnble_big
    add     rsp, 16
    cmp     r12, rdx
    jb      .Lnble_yes
    ja      .Lnble_no
    cmp     rbx, rax
    setbe   al
    movzx   eax, al
    pop     r12
    pop     rbx
    ret
.Lnble_yes:
    mov     eax, 1
    pop     r12
    pop     rbx
    ret
.Lnble_no:
    xor     eax, eax
    pop     r12
    pop     rbx
    ret
.Lnble_big:
    pop     rsi
    pop     rdi
    pop     r12
    pop     rbx
    jmp     nat_ble_big

.globl nat_land
nat_land:
    push    rbx
    push    r12
    push    rsi
    call    lit_nat_u128
    pop     rdi
    test    ecx, ecx
    jz      .Lnat_fail_p2
    mov     rbx, rax
    mov     r12, rdx
    call    lit_nat_u128
    test    ecx, ecx
    jz      .Lnat_fail_p2
    and     rax, rbx
    and     rdx, r12
    mov     rdi, rax
    mov     rsi, rdx
    call    u128_to_lit_nat
    pop     r12
    pop     rbx
    ret

.globl nat_lor
nat_lor:
    push    rbx
    push    r12
    push    rsi
    call    lit_nat_u128
    pop     rdi
    test    ecx, ecx
    jz      .Lnat_fail_p2
    mov     rbx, rax
    mov     r12, rdx
    call    lit_nat_u128
    test    ecx, ecx
    jz      .Lnat_fail_p2
    or      rax, rbx
    or      rdx, r12
    mov     rdi, rax
    mov     rsi, rdx
    call    u128_to_lit_nat
    pop     r12
    pop     rbx
    ret

.globl nat_xor
nat_xor:
    push    rbx
    push    r12
    push    rsi
    call    lit_nat_u128
    pop     rdi
    test    ecx, ecx
    jz      .Lnat_fail_p2
    mov     rbx, rax
    mov     r12, rdx
    call    lit_nat_u128
    test    ecx, ecx
    jz      .Lnat_fail_p2
    xor     rax, rbx
    xor     rdx, r12
    mov     rdi, rax
    mov     rsi, rdx
    call    u128_to_lit_nat
    pop     r12
    pop     rbx
    ret

.globl nat_shift_left
nat_shift_left:
    push    rbx
    push    r12
    push    rsi
    call    lit_nat_u128
    pop     rdi
    test    ecx, ecx
    jz      .Lnat_fail_p2
    mov     rbx, rax                    # a_lo
    mov     r12, rdx                    # a_hi
    call    lit_nat_u64
    test    edx, edx
    jz      .Lnat_fail_p2
    test    rax, rax
    jz      .Lnsl_done
    cmp     rax, 128
    jae     .Lnsl_chk_zero
    cmp     rax, 64
    jae     .Lnsl_ge64
    # 1..63
    mov     cl, al
    mov     r8, r12
    mov     r9, rbx
    shld    r12, rbx, cl
    shl     rbx, cl
    # Check overflow: shift right back must equal original
    mov     rax, rbx
    mov     rdx, r12
    shrd    rax, rdx, cl
    shr     rdx, cl
    cmp     rax, r9
    jne     .Lnat_fail_p2
    cmp     rdx, r8
    jne     .Lnat_fail_p2
    jmp     .Lnsl_done
.Lnsl_ge64:
    test    r12, r12
    jnz     .Lnat_fail_p2
    sub     eax, 64
    mov     cl, al
    mov     r12, rbx
    shl     r12, cl
    mov     rdx, r12
    shr     rdx, cl
    cmp     rdx, rbx
    jne     .Lnat_fail_p2
    xor     ebx, ebx
    jmp     .Lnsl_done
.Lnsl_chk_zero:
    mov     rcx, rbx
    or      rcx, r12
    jnz     .Lnat_fail_p2
.Lnsl_done:
    mov     rdi, rbx
    mov     rsi, r12
    call    u128_to_lit_nat
    pop     r12
    pop     rbx
    ret

.globl nat_shift_right
nat_shift_right:
    push    rbx
    push    r12
    push    rsi
    call    lit_nat_u128
    pop     rdi
    test    ecx, ecx
    jz      .Lnat_fail_p2
    mov     rbx, rax                    # a_lo
    mov     r12, rdx                    # a_hi
    call    lit_nat_u64
    test    edx, edx
    jz      .Lnat_fail_p2
    cmp     rax, 128
    jae     .Lnsr_z
    cmp     rax, 64
    jae     .Lnsr_ge64
    mov     cl, al
    shrd    rbx, r12, cl
    shr     r12, cl
    mov     rdi, rbx
    mov     rsi, r12
    call    u128_to_lit_nat
    pop     r12
    pop     rbx
    ret
.Lnsr_ge64:
    sub     eax, 64
    mov     cl, al
    mov     rdi, r12
    shr     rdi, cl
    xor     esi, esi
    call    u128_to_lit_nat
    pop     r12
    pop     rbx
    ret
.Lnsr_z:
    xor     edi, edi
    xor     esi, esi
    call    u128_to_lit_nat
    pop     r12
    pop     rbx
    ret

.globl nat_pow
nat_pow:
    push    rbx
    push    r12
    push    rdi
    push    rsi
    call    lit_nat_u64
    test    edx, edx
    jz      .Lnpow_big
    mov     rbx, rax                    # base
    mov     rdi, [rsp]
    call    lit_nat_u64
    test    edx, edx
    jz      .Lnpow_big
    mov     r12, rax                    # exp
    # Fast path for 2^exp (exp < 128), e.g., UInt64.size = 2^64!
    cmp     rbx, 2
    jne     .Lnpow_gen
    cmp     r12, 128
    jae     .Lnpow_big
    add     rsp, 16
    cmp     r12, 64
    jae     .Lnpow_2hi
    mov     rdi, 1
    mov     cl, r12b
    shl     rdi, cl
    xor     esi, esi
    call    u128_to_lit_nat
    pop     r12
    pop     rbx
    ret
.Lnpow_2hi:
    xor     edi, edi
    mov     rsi, 1
    mov     ecx, r12d
    sub     ecx, 64
    shl     rsi, cl
    call    u128_to_lit_nat
    pop     r12
    pop     rbx
    ret
.Lnpow_gen:
    mov     rax, 1                      # acc
.Lnpow_loop:
    test    r12, r12
    jz      .Lnpow_done
    test    r12, 1
    jz      .Lnpow_sq
    mul     rbx
    jc      .Lnpow_big
.Lnpow_sq:
    shr     r12, 1
    jz      .Lnpow_done
    mov     rcx, rax
    mov     rax, rbx
    mul     rbx
    jc      .Lnpow_big
    mov     rbx, rax
    mov     rax, rcx
    jmp     .Lnpow_loop
.Lnpow_done:
    add     rsp, 16
    mov     rdi, rax
    call    u64_to_lit_nat
    pop     r12
    pop     rbx
    ret
.Lnpow_big:
    pop     rsi
    pop     rdi
    pop     r12
    pop     rbx
    jmp     nat_pow_big

.globl nat_gcd
nat_gcd:
    push    rbx
    push    rdi
    push    rsi
    call    lit_nat_u64
    test    edx, edx
    jz      .Lngcd_big
    mov     rbx, rax
    mov     rdi, [rsp]
    call    lit_nat_u64
    test    edx, edx
    jz      .Lngcd_big
    add     rsp, 16
    mov     rcx, rax
    mov     rax, rbx
.Lngcd_loop:
    test    rcx, rcx
    jz      .Lngcd_done
    xor     edx, edx
    div     rcx
    mov     rax, rcx
    mov     rcx, rdx
    jmp     .Lngcd_loop
.Lngcd_done:
    mov     rdi, rax
    call    u64_to_lit_nat
    pop     rbx
    ret
.Lngcd_big:
    pop     rsi
    pop     rdi
    pop     rbx
    jmp     nat_gcd_big

.Lnat_fail_p2:
    pop     r12
.Lnat_fail_p:
    pop     rbx
.Lnat_fail:
    xor     eax, eax
    ret

# =============================================================================
# ARBITRARY-PRECISION BIGNUM FALLBACK (up to 64 u32 limbs = 2048 bits)
# Keeps u128 fast paths 100% untouched; prevents Peano Nat.mul/add explosion
# on >128-bit omega/BitVec arithmetic!
# =============================================================================
.equ BN_MAX_LIMBS, 64

# bn_load(edi=e, rsi=buf, edx=max_limbs) -> eax=nlimbs (-1 if overflow)
bn_load:
    mov     r8d, edi
    shl     r8, 4
    mov     ecx, [r15 + r8 + EXPR_ARENA + 12]
    test    ecx, ecx
    jz      .Lbnl_64
    cmp     ecx, edx
    ja      .Lbnl_ovf
    mov     r9d, [r15 + r8 + EXPR_ARENA + 4]
    add     r9, r15
    xor     eax, eax
.Lbnl_cp:
    cmp     eax, ecx
    jae     .Lbnl_trim
    mov     r10d, [r9 + rax * 4]
    mov     [rsi + rax * 4], r10d
    inc     eax
    jmp     .Lbnl_cp
.Lbnl_64:
    mov     r9d, [r15 + r8 + EXPR_ARENA + 4]
    mov     r10d, [r15 + r8 + EXPR_ARENA + 8]
    test    r10d, r10d
    jnz     .Lbnl_2
    test    r9d, r9d
    jnz     .Lbnl_1
    xor     eax, eax
    ret
.Lbnl_1:
    mov     [rsi], r9d
    mov     eax, 1
    ret
.Lbnl_2:
    mov     [rsi], r9d
    mov     [rsi + 4], r10d
    mov     eax, 2
    ret
.Lbnl_trim:
    test    eax, eax
    jz      .Lbnl_ret
    cmp     dword ptr [rsi + rax * 4 - 4], 0
    jne     .Lbnl_ret
    dec     eax
    jmp     .Lbnl_trim
.Lbnl_ret:
    ret
.Lbnl_ovf:
    mov     eax, -1
    ret

# bn_store(rdi=buf, esi=nlimbs) -> eax=ExprId
bn_store:
.Lbns_trim:
    test    esi, esi
    jz      .Lbns_z
    cmp     dword ptr [rdi + rsi * 4 - 4], 0
    jne     .Lbns_chk2
    dec     esi
    jmp     .Lbns_trim
.Lbns_z:
    xor     edi, edi
    xor     esi, esi
    jmp     expr_mk_lit_nat
.Lbns_chk2:
    cmp     esi, 1
    je      .Lbns_1
    cmp     esi, 2
    je      .Lbns_2
    push    rbx
    push    r12
    sub     rsp, 8
    mov     rbx, rdi
    mov     r12d, esi
    mov     edi, r12d
    call    aux_alloc
    test    eax, eax
    jz      .Lbns_oom
    lea     r8, [r15 + rax]
    xor     ecx, ecx
.Lbns_cp:
    cmp     ecx, r12d
    jae     .Lbns_mk
    mov     edx, [rbx + rcx * 4]
    mov     [r8 + rcx * 4], edx
    inc     ecx
    jmp     .Lbns_cp
.Lbns_mk:
    mov     edi, eax
    mov     esi, r12d
    call    expr_mk_lit_nat_big
    add     rsp, 8
    pop     r12
    pop     rbx
    ret
.Lbns_oom:
    xor     eax, eax
    add     rsp, 8
    pop     r12
    pop     rbx
    ret
.Lbns_1:
    mov     edi, [rdi]
    xor     esi, esi
    jmp     expr_mk_lit_nat
.Lbns_2:
    mov     esi, [rdi + 4]
    mov     edi, [rdi]
    jmp     expr_mk_lit_nat

# bn_cmp(rdi=a, esi=na, rdx=b, ecx=nb) -> eax (-1, 0, 1)
bn_cmp:
    cmp     esi, ecx
    jb      .Lbnc_lt
    ja      .Lbnc_gt
    mov     eax, esi
.Lbnc_lp:
    test    eax, eax
    jz      .Lbnc_eq
    dec     eax
    mov     r8d, [rdi + rax * 4]
    cmp     r8d, [rdx + rax * 4]
    jb      .Lbnc_lt
    ja      .Lbnc_gt
    jmp     .Lbnc_lp
.Lbnc_eq:
    xor     eax, eax
    ret
.Lbnc_lt:
    mov     eax, -1
    ret
.Lbnc_gt:
    mov     eax, 1
    ret

# bn_add_limbs(rdi=a, esi=na, rdx=b, ecx=nb, r8=out) -> eax=nout
bn_add_limbs:
    mov     r9d, esi
    cmp     r9d, ecx
    cmovb   r9d, ecx                    # n = max(na, nb)
    xor     r10d, r10d                  # i = 0
    xor     r11d, r11d                  # carry = 0
.Lbna_lp:
    cmp     r10d, r9d
    jae     .Lbna_tail
    xor     eax, eax
    cmp     r10d, esi
    jae     .Lbna_noa
    mov     eax, [rdi + r10 * 4]
.Lbna_noa:
    add     rax, r11
    cmp     r10d, ecx
    jae     .Lbna_nob
    mov     r11d, [rdx + r10 * 4]
    add     rax, r11
.Lbna_nob:
    mov     [r8 + r10 * 4], eax
    shr     rax, 32
    mov     r11d, eax
    inc     r10d
    jmp     .Lbna_lp
.Lbna_tail:
    test    r11d, r11d
    jz      .Lbna_ret
    mov     [r8 + r10 * 4], r11d
    inc     r10d
.Lbna_ret:
    mov     eax, r10d
    ret

# bn_sub_limbs(rdi=a, esi=na, rdx=b, ecx=nb, r8=out) -> eax=nout (assumes a >= b)
bn_sub_limbs:
    xor     r10d, r10d                  # i = 0
    xor     r11d, r11d                  # borrow = 0
.Lbnsb_lp:
    cmp     r10d, esi
    jae     .Lbnsb_trim
    mov     eax, [rdi + r10 * 4]
    sub     rax, r11
    cmp     r10d, ecx
    jae     .Lbnsb_nob
    mov     r9d, [rdx + r10 * 4]
    sub     rax, r9
.Lbnsb_nob:
    mov     [r8 + r10 * 4], eax
    mov     r11d, 0
    test    rax, rax
    jns     .Lbnsb_nc
    mov     r11d, 1
.Lbnsb_nc:
    inc     r10d
    jmp     .Lbnsb_lp
.Lbnsb_trim:
    mov     eax, esi
.Lbnsb_tr:
    test    eax, eax
    jz      .Lbnsb_ret
    cmp     dword ptr [r8 + rax * 4 - 4], 0
    jne     .Lbnsb_ret
    dec     eax
    jmp     .Lbnsb_tr
.Lbnsb_ret:
    ret

# bn_mul_limbs(rdi=a, esi=na, rdx=b, ecx=nb, r8=out) -> eax=nout
bn_mul_limbs:
    push    rbx
    push    r12
    push    r13
    push    r14
    mov     r12, rdx                    # b
    mov     r13d, ecx                   # nb
    lea     r14d, [esi + ecx]           # nout = na + nb
    # Zero out[0..nout-1]
    xor     eax, eax
.Lbnm_z:
    cmp     eax, r14d
    jae     .Lbnm_outer
    mov     dword ptr [r8 + rax * 4], 0
    inc     eax
    jmp     .Lbnm_z
.Lbnm_outer:
    xor     r9d, r9d                    # i = 0
.Lbnm_i:
    cmp     r9d, esi
    jae     .Lbnm_trim
    mov     ebx, [rdi + r9 * 4]         # a[i]
    test    ebx, ebx
    jz      .Lbnm_next_i
    xor     r10d, r10d                  # j = 0
    xor     r11d, r11d                  # carry = 0
.Lbnm_j:
    cmp     r10d, r13d
    jae     .Lbnm_ic
    mov     eax, [r12 + r10 * 4]        # b[j]
    imul    rax, rbx                    # u64(a[i]) * u64(b[j])
    lea     ecx, [r9d + r10d]
    mov     edx, [r8 + rcx * 4]
    add     rax, rdx
    add     rax, r11
    mov     [r8 + rcx * 4], eax
    shr     rax, 32
    mov     r11d, eax
    inc     r10d
    jmp     .Lbnm_j
.Lbnm_ic:
    lea     ecx, [r9d + r13d]
    add     [r8 + rcx * 4], r11d
.Lbnm_next_i:
    inc     r9d
    jmp     .Lbnm_i
.Lbnm_trim:
    mov     eax, r14d
.Lbnm_tr:
    test    eax, eax
    jz      .Lbnm_ret
    cmp     dword ptr [r8 + rax * 4 - 4], 0
    jne     .Lbnm_ret
    dec     eax
    jmp     .Lbnm_tr
.Lbnm_ret:
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    ret

# bn_divmod_limbs(rdi=a, esi=na, rdx=b, ecx=nb, r8=q, r9=r) -> eax=nq, edx=nr (assumes nb > 0)
bn_divmod_limbs:
    push    rbp
    mov     rbp, rsp
    push    rbx
    push    r12
    push    r13
    push    r14
    sub     rsp, 48
    mov     [rbp - 40], rdi             # a
    mov     [rbp - 44], esi             # na
    mov     [rbp - 56], rdx             # b
    mov     [rbp - 60], ecx             # nb
    mov     [rbp - 72], r8              # q
    mov     [rbp - 80], r9              # r
    # Zero q[0..na-1] and r[0..nb]
    xor     eax, eax
.Lbnd_zq:
    cmp     eax, esi
    jae     .Lbnd_zr_init
    mov     dword ptr [r8 + rax * 4], 0
    inc     eax
    jmp     .Lbnd_zq
.Lbnd_zr_init:
    xor     eax, eax
.Lbnd_zr:
    cmp     eax, ecx
    ja      .Lbnd_go
    mov     dword ptr [r9 + rax * 4], 0
    inc     eax
    jmp     .Lbnd_zr
.Lbnd_go:
    xor     r12d, r12d                  # nr = 0
    mov     r13d, esi
    shl     r13d, 5                     # bit = na * 32
.Lbnd_bit:
    test    r13d, r13d
    jz      .Lbnd_done
    dec     r13d
    # Extract bit r13d of a
    mov     eax, r13d
    shr     eax, 5
    mov     ecx, r13d
    and     ecx, 31
    mov     rdi, [rbp - 40]
    mov     edx, [rdi + rax * 4]
    shr     edx, cl
    and     edx, 1                      # carry_in = bit
    # Shift r left by 1 with carry_in
    mov     r9, [rbp - 80]
    xor     eax, eax
.Lbnd_shl:
    cmp     eax, r12d
    jae     .Lbnd_shl_end
    mov     ecx, [r9 + rax * 4]
    mov     ebx, ecx
    shl     ecx, 1
    or      ecx, edx
    mov     [r9 + rax * 4], ecx
    shr     ebx, 31
    mov     edx, ebx
    inc     eax
    jmp     .Lbnd_shl
.Lbnd_shl_end:
    test    edx, edx
    jz      .Lbnd_chk
    mov     [r9 + r12 * 4], edx
    inc     r12d
.Lbnd_chk:
    # Compare r (nr=r12d) >= b (nb=[rbp-60])
    mov     rdi, r9
    mov     esi, r12d
    mov     rdx, [rbp - 56]
    mov     ecx, [rbp - 60]
    call    bn_cmp
    cmp     eax, 0
    jl      .Lbnd_bit
    # r -= b
    mov     rdi, [rbp - 80]
    mov     esi, r12d
    mov     rdx, [rbp - 56]
    mov     ecx, [rbp - 60]
    mov     r8, rdi
    call    bn_sub_limbs
    mov     r12d, eax
    # Set bit r13d of q
    mov     eax, r13d
    shr     eax, 5
    mov     ecx, r13d
    and     ecx, 31
    mov     edx, 1
    shl     edx, cl
    mov     r8, [rbp - 72]
    or      [r8 + rax * 4], edx
    jmp     .Lbnd_bit
.Lbnd_done:
    mov     eax, [rbp - 44]             # na
    mov     r8, [rbp - 72]
.Lbnd_trq:
    test    eax, eax
    jz      .Lbnd_ret
    cmp     dword ptr [r8 + rax * 4 - 4], 0
    jne     .Lbnd_ret
    dec     eax
    jmp     .Lbnd_trq
.Lbnd_ret:
    mov     edx, r12d                   # nr
    add     rsp, 48
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    pop     rbp
    ret

# --- Big Nat entry points ---
nat_succ_big:
    sub     rsp, 520                    # [rsp]=a(256B), [rsp+256]=out(260B)
    mov     rsi, rsp
    mov     edx, BN_MAX_LIMBS
    call    bn_load
    cmp     eax, 0
    jl      .Lnbig_fail520
    mov     dword ptr [rsp + 516], 1
    mov     rdi, rsp
    mov     esi, eax
    lea     rdx, [rsp + 516]
    mov     ecx, 1
    lea     r8, [rsp + 256]
    call    bn_add_limbs
    lea     rdi, [rsp + 256]
    mov     esi, eax
    call    bn_store
    add     rsp, 520
    ret
.Lnbig_fail520:
    xor     eax, eax
    add     rsp, 520
    ret

nat_pred_big:
    sub     rsp, 520
    mov     rsi, rsp
    mov     edx, BN_MAX_LIMBS
    call    bn_load
    cmp     eax, 0
    jl      .Lnbig_fail520
    test    eax, eax
    jz      .Lnpb_z
    mov     dword ptr [rsp + 516], 1
    mov     rdi, rsp
    mov     esi, eax
    lea     rdx, [rsp + 516]
    mov     ecx, 1
    lea     r8, [rsp + 256]
    call    bn_sub_limbs
    lea     rdi, [rsp + 256]
    mov     esi, eax
    call    bn_store
    add     rsp, 520
    ret
.Lnpb_z:
    xor     edi, edi
    xor     esi, esi
    call    expr_mk_lit_nat
    add     rsp, 520
    ret

nat_add_big:
    push    rbx
    push    r12
    sub     rsp, 792                    # [rsp]=a(256), [rsp+256]=b(256), [rsp+512]=out(260)
    mov     r12d, esi
    mov     rsi, rsp
    mov     edx, BN_MAX_LIMBS
    call    bn_load
    cmp     eax, 0
    jl      .Lnab_fail
    mov     ebx, eax                    # na
    mov     edi, r12d
    lea     rsi, [rsp + 256]
    mov     edx, BN_MAX_LIMBS
    call    bn_load
    cmp     eax, 0
    jl      .Lnab_fail
    mov     rdi, rsp
    mov     esi, ebx
    lea     rdx, [rsp + 256]
    mov     ecx, eax
    lea     r8, [rsp + 512]
    call    bn_add_limbs
    lea     rdi, [rsp + 512]
    mov     esi, eax
    call    bn_store
    add     rsp, 792
    pop     r12
    pop     rbx
    ret
.Lnab_fail:
    xor     eax, eax
    add     rsp, 792
    pop     r12
    pop     rbx
    ret

nat_sub_big:
    push    rbx
    push    r12
    sub     rsp, 792
    mov     r12d, esi
    mov     rsi, rsp
    mov     edx, BN_MAX_LIMBS
    call    bn_load
    cmp     eax, 0
    jl      .Lnab_fail
    mov     ebx, eax
    mov     edi, r12d
    lea     rsi, [rsp + 256]
    mov     edx, BN_MAX_LIMBS
    call    bn_load
    cmp     eax, 0
    jl      .Lnab_fail
    mov     r12d, eax                   # nb
    mov     rdi, rsp
    mov     esi, ebx
    lea     rdx, [rsp + 256]
    mov     ecx, r12d
    call    bn_cmp
    cmp     eax, 0
    jl      .Lnsb_z
    mov     rdi, rsp
    mov     esi, ebx
    lea     rdx, [rsp + 256]
    mov     ecx, r12d
    lea     r8, [rsp + 512]
    call    bn_sub_limbs
    lea     rdi, [rsp + 512]
    mov     esi, eax
    call    bn_store
    add     rsp, 792
    pop     r12
    pop     rbx
    ret
.Lnsb_z:
    xor     edi, edi
    xor     esi, esi
    call    expr_mk_lit_nat
    add     rsp, 792
    pop     r12
    pop     rbx
    ret

nat_mul_big:
    push    rbx
    push    r12
    sub     rsp, 1032                   # [rsp]=a(256), [rsp+256]=b(256), [rsp+512]=out(512)
    mov     r12d, esi
    mov     rsi, rsp
    mov     edx, BN_MAX_LIMBS
    call    bn_load
    cmp     eax, 0
    jl      .Lnmb_fail
    mov     ebx, eax
    mov     edi, r12d
    lea     rsi, [rsp + 256]
    mov     edx, BN_MAX_LIMBS
    call    bn_load
    cmp     eax, 0
    jl      .Lnmb_fail
    mov     rdi, rsp
    mov     esi, ebx
    lea     rdx, [rsp + 256]
    mov     ecx, eax
    lea     r8, [rsp + 512]
    call    bn_mul_limbs
    lea     rdi, [rsp + 512]
    mov     esi, eax
    call    bn_store
    add     rsp, 1032
    pop     r12
    pop     rbx
    ret
.Lnmb_fail:
    xor     eax, eax
    add     rsp, 1032
    pop     r12
    pop     rbx
    ret

nat_div_big:
    xor     edx, edx                    # want_mod = 0
    jmp     nat_divmod_big
nat_mod_big:
    mov     edx, 1                      # want_mod = 1
nat_divmod_big:
    push    rbx
    push    r12
    push    r13
    sub     rsp, 1040                   # [rsp]=a(256), [rsp+256]=b(256), [rsp+512]=q(256), [rsp+768]=r(264)
    mov     r12d, esi
    mov     r13d, edx                   # want_mod
    mov     rsi, rsp
    mov     edx, BN_MAX_LIMBS
    call    bn_load
    cmp     eax, 0
    jl      .Lndmb_fail
    mov     ebx, eax                    # na
    mov     edi, r12d
    lea     rsi, [rsp + 256]
    mov     edx, BN_MAX_LIMBS
    call    bn_load
    cmp     eax, 0
    jl      .Lndmb_fail
    test    eax, eax
    jz      .Lndmb_zero_div
    mov     rdi, rsp
    mov     esi, ebx
    lea     rdx, [rsp + 256]
    mov     ecx, eax
    lea     r8, [rsp + 512]
    lea     r9, [rsp + 768]
    call    bn_divmod_limbs
    test    r13d, r13d
    jnz     .Lndmb_ret_r
    lea     rdi, [rsp + 512]
    mov     esi, eax
    call    bn_store
    jmp     .Lndmb_done
.Lndmb_ret_r:
    lea     rdi, [rsp + 768]
    mov     esi, edx
    call    bn_store
    jmp     .Lndmb_done
.Lndmb_zero_div:
    test    r13d, r13d
    jnz     .Lndmb_zd_mod
    xor     edi, edi
    xor     esi, esi
    call    expr_mk_lit_nat
    jmp     .Lndmb_done
.Lndmb_zd_mod:
    mov     rdi, rsp
    mov     esi, ebx
    call    bn_store
.Lndmb_done:
    add     rsp, 1040
    pop     r13
    pop     r12
    pop     rbx
    ret
.Lndmb_fail:
    xor     eax, eax
    add     rsp, 1040
    pop     r13
    pop     r12
    pop     rbx
    ret

nat_ble_big:
    push    rbx
    push    r12
    sub     rsp, 520                    # [rsp]=a(256), [rsp+256]=b(256)
    mov     r12d, esi
    mov     rsi, rsp
    mov     edx, BN_MAX_LIMBS
    call    bn_load
    cmp     eax, 0
    jl      .Lnbleb_fail
    mov     ebx, eax
    mov     edi, r12d
    lea     rsi, [rsp + 256]
    mov     edx, BN_MAX_LIMBS
    call    bn_load
    cmp     eax, 0
    jl      .Lnbleb_fail
    mov     rdi, rsp
    mov     esi, ebx
    lea     rdx, [rsp + 256]
    mov     ecx, eax
    call    bn_cmp
    cmp     eax, 0
    setle   al
    movzx   eax, al
    add     rsp, 520
    pop     r12
    pop     rbx
    ret
.Lnbleb_fail:
    xor     eax, eax
    add     rsp, 520
    pop     r12
    pop     rbx
    ret

nat_pow_big:
    push    rbx
    push    r12
    push    r13
    sub     rsp, 1040                   # [rsp]=base(256), [rsp+256]=acc(256), [rsp+512]=tmp(512)
    mov     r12d, esi                   # exp expr
    mov     rsi, rsp
    mov     edx, BN_MAX_LIMBS
    call    bn_load
    cmp     eax, 0
    jl      .Lnpb_fail
    mov     ebx, eax                    # nbase
    mov     edi, r12d
    call    lit_nat_u64
    test    edx, edx
    jz      .Lnpb_fail
    mov     r12, rax                    # exp
    mov     dword ptr [rsp + 256], 1    # acc = 1
    mov     r13d, 1                     # nacc = 1
.Lnpb_lp:
    test    r12, r12
    jz      .Lnpb_done
    test    r12, 1
    jz      .Lnpb_sq
    lea     eax, [r13d + ebx]
    cmp     eax, BN_MAX_LIMBS
    ja      .Lnpb_fail
    lea     rdi, [rsp + 256]
    mov     esi, r13d
    mov     rdx, rsp
    mov     ecx, ebx
    lea     r8, [rsp + 512]
    call    bn_mul_limbs
    mov     r13d, eax
    xor     ecx, ecx
.Lnpb_c1:
    cmp     ecx, r13d
    jae     .Lnpb_sq
    mov     edx, [rsp + 512 + rcx * 4]
    mov     [rsp + 256 + rcx * 4], edx
    inc     ecx
    jmp     .Lnpb_c1
.Lnpb_sq:
    shr     r12, 1
    jz      .Lnpb_done
    lea     eax, [ebx + ebx]
    cmp     eax, BN_MAX_LIMBS
    ja      .Lnpb_fail
    mov     rdi, rsp
    mov     esi, ebx
    mov     rdx, rsp
    mov     ecx, ebx
    lea     r8, [rsp + 512]
    call    bn_mul_limbs
    mov     ebx, eax
    xor     ecx, ecx
.Lnpb_c2:
    cmp     ecx, ebx
    jae     .Lnpb_lp
    mov     edx, [rsp + 512 + rcx * 4]
    mov     [rsp + rcx * 4], edx
    inc     ecx
    jmp     .Lnpb_c2
.Lnpb_done:
    lea     rdi, [rsp + 256]
    mov     esi, r13d
    call    bn_store
    add     rsp, 1040
    pop     r13
    pop     r12
    pop     rbx
    ret
.Lnpb_fail:
    xor     eax, eax
    add     rsp, 1040
    pop     r13
    pop     r12
    pop     rbx
    ret

nat_gcd_big:
    push    rbx
    push    r12
    sub     rsp, 1032                   # [rsp]=a(256), [rsp+256]=b(256), [rsp+512]=q(256), [rsp+768]=r(264)
    mov     r12d, esi
    mov     rsi, rsp
    mov     edx, BN_MAX_LIMBS
    call    bn_load
    cmp     eax, 0
    jl      .Lngb_fail
    mov     ebx, eax                    # na
    mov     edi, r12d
    lea     rsi, [rsp + 256]
    mov     edx, BN_MAX_LIMBS
    call    bn_load
    cmp     eax, 0
    jl      .Lngb_fail
    mov     r12d, eax                   # nb
.Lngb_lp:
    test    r12d, r12d
    jz      .Lngb_done
    mov     rdi, rsp
    mov     esi, ebx
    lea     rdx, [rsp + 256]
    mov     ecx, r12d
    lea     r8, [rsp + 512]
    lea     r9, [rsp + 768]
    call    bn_divmod_limbs
    # a = b (r12d limbs), b = r (edx limbs)
    xor     ecx, ecx
.Lngb_c1:
    cmp     ecx, r12d
    jae     .Lngb_c2_init
    mov     eax, [rsp + 256 + rcx * 4]
    mov     [rsp + rcx * 4], eax
    inc     ecx
    jmp     .Lngb_c1
.Lngb_c2_init:
    mov     ebx, r12d
    mov     r12d, edx
    xor     ecx, ecx
.Lngb_c2:
    cmp     ecx, r12d
    jae     .Lngb_lp
    mov     eax, [rsp + 768 + rcx * 4]
    mov     [rsp + 256 + rcx * 4], eax
    inc     ecx
    jmp     .Lngb_c2
.Lngb_done:
    mov     rdi, rsp
    mov     esi, ebx
    call    bn_store
    add     rsp, 1032
    pop     r12
    pop     rbx
    ret
.Lngb_fail:
    xor     eax, eax
    add     rsp, 1032
    pop     r12
    pop     rbx
    ret
