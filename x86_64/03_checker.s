.intel_syntax noprefix

# =============================================================================
# 03_checker.s — Environment Hash Table, infer_type (with cache & lctx),
#                Declaration Checkers (Axiom, Def, Thm, Opaque, Quot, Inductive)
# =============================================================================

.equ NAME_ARENA,        0x78000000
.equ LEVEL_ARENA,       0x05000000
.equ EXPR_ARENA,        0x06800000
.equ DECL_ARENA,        0x32800000
.equ ENV_HT,            0x34800000
.equ INFER_CACHE,       0x36000000
.equ INFER_SET_MASK,    0x1FFF      # 8,192 sets * 2 ways * 16B = 256 KiB (L2/L3-resident!)
.equ SUBST_CACHE,       0x38000000
.equ LCTX_GEN_TABLE,    0x39C00000
.equ LCTX_ARENA,        0x39000000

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

.equ DECL_AXIOM,        1
.equ DECL_DEF,          2
.equ DECL_THM,          3
.equ DECL_OPAQUE,       4
.equ DECL_QUOT,         5
.equ DECL_IND,          6
.equ DECL_CTOR,         7
.equ DECL_REC,          8

.section .text

# =============================================================================
# ENVIRONMENT HASH TABLE (NameId -> DeclId)
# =============================================================================

# env_ht_grow(edi=skip_decl_id): doubles ENV_HT and re-inserts all decls except skip_decl_id
env_ht_grow:
    push    rbx
    push    r12
    push    r13
    mov     r13d, edi                                   # skip_decl_id
    mov     eax, [rip + g_env_ht_mask]
    cmp     eax, 0x1FFFFF
    jae     .Lehg2_done
    lea     ebx, [eax * 2 + 1]
    mov     [rip + g_env_ht_mask], ebx
    mov     ecx, ebx
    inc     ecx
    cmp     ecx, 0x1FFFFF
    jbe     .Lehg2_z
    mov     ecx, 0x1FFFFF
.Lehg2_z:
    lea     rdi, [r15 + ENV_HT]
    xor     eax, eax
    rep     stosd
    mov     r12d, [rip + g_decl_cnt]
    mov     edx, 1
.Lehg2_reins:
    cmp     edx, r12d
    jae     .Lehg2_done
    cmp     edx, r13d
    je      .Lehg2_skip
    mov     rax, rdx
    shl     rax, 6
    mov     r8d, [r15 + rax + DECL_ARENA + 4]           # name
    imul    r8d, r8d, 0x9E3779B9
    and     r8d, ebx
.Lehg2_probe:
    cmp     r8d, 0x1FFFFE
    jbe     .Lehg2_p2
    xor     r8d, r8d
.Lehg2_p2:
    lea     r9, [r8 * 4]
    cmp     dword ptr [r15 + r9 + ENV_HT], 0
    je      .Lehg2_put
    inc     r8d
    and     r8d, ebx
    jmp     .Lehg2_probe
.Lehg2_put:
    mov     [r15 + r9 + ENV_HT], edx
.Lehg2_skip:
    inc     edx
    jmp     .Lehg2_reins
.Lehg2_done:
    pop     r13
    pop     r12
    pop     rbx
    ret

# env_find(edi=name) -> eax (DeclId, 0 if not found)
.globl env_find
env_find:
    cmp     edi, [rip + g_par_n2d_ready]
    jae     .Lef_ht
    mov     eax, [r15 + rdi * 4 + 0x7E000000]
    ret
.Lef_ht:
    mov     edx, [rip + g_env_ht_mask]
    mov     ecx, edi
    imul    ecx, ecx, 0x9E3779B9
    and     ecx, edx
.Lef_probe:
    cmp     ecx, 0x1FFFFE
    jbe     .Lef_p2
    xor     ecx, ecx
.Lef_p2:
    lea     r8, [rcx * 4]
    mov     eax, [r15 + r8 + ENV_HT]
    test    eax, eax
    jz      .Lef_ret
    mov     r9, rax
    shl     r9, 6
    cmp     [r15 + r9 + DECL_ARENA + 4], edi
    je      .Lef_ret
    inc     ecx
    and     ecx, edx
    jmp     .Lef_probe
.Lef_ret:
    ret

# env_insert(edi=decl_id) -> eax (1=ok, 0=duplicate)
.globl env_insert
env_insert:
    push    rbx
    mov     ebx, edi
    mov     eax, [rip + g_decl_cnt]
    shl     eax, 1
    cmp     eax, [rip + g_env_ht_mask]
    jbe     .Lei_go
    mov     edi, ebx
    call    env_ht_grow
.Lei_go:
    mov     r9, rbx
    shl     r9, 6
    mov     esi, [r15 + r9 + DECL_ARENA + 4]            # name
    mov     edx, [rip + g_env_ht_mask]
    mov     ecx, esi
    imul    ecx, ecx, 0x9E3779B9
    and     ecx, edx
.Lei_probe:
    cmp     ecx, 0x1FFFFE
    jbe     .Lei_p2
    xor     ecx, ecx
.Lei_p2:
    lea     r8, [rcx * 4]
    mov     eax, [r15 + r8 + ENV_HT]
    test    eax, eax
    jz      .Lei_put
    mov     r10, rax
    shl     r10, 6
    cmp     [r15 + r10 + DECL_ARENA + 4], esi
    je      .Lei_dup
    inc     ecx
    and     ecx, edx
    jmp     .Lei_probe
.Lei_put:
    mov     [r15 + r8 + ENV_HT], ebx
    cmp     esi, 64
    jae     .Lei_ok
    mov     edi, esi
    mov     esi, ebx
    call    whnf_register_hot_decl
.Lei_ok:
    mov     eax, 1
    pop     rbx
    ret
.Lei_dup:
    mov     edi, 8                                      # ERR_DUPLICATE_DECL
    mov     edx, ebx
    call    set_error
    xor     eax, eax
    pop     rbx
    ret

# decl_alloc() -> eax (DeclId, 0 on OOM)
decl_alloc:
    mov     eax, [rip + g_decl_cnt]
    cmp     eax, 524286
    jae     .Lda_oom
    lea     ecx, [eax + 1]
    mov     [rip + g_decl_cnt], ecx
    # Zero the 64-byte slot
    mov     r8, rax
    shl     r8, 6
    xor     edx, edx
    mov     [r15 + r8 + DECL_ARENA],      rdx
    mov     [r15 + r8 + DECL_ARENA + 8],  rdx
    mov     [r15 + r8 + DECL_ARENA + 16], rdx
    mov     [r15 + r8 + DECL_ARENA + 24], rdx
    mov     [r15 + r8 + DECL_ARENA + 32], rdx
    mov     [r15 + r8 + DECL_ARENA + 40], rdx
    mov     [r15 + r8 + DECL_ARENA + 48], rdx
    mov     [r15 + r8 + DECL_ARENA + 56], rdx
    ret
.Lda_oom:
    mov     esi, eax
    xor     edx, edx
    mov     edi, 1
    call    set_error
    xor     eax, eax
    ret

# =============================================================================
# ensure_sort(edi=e) -> eax (LevelId >= 0, or -1 on error)
# =============================================================================
.globl ensure_sort
ensure_sort:
    push    rbx
    mov     ebx, edi
    call    whnf
    mov     r8, rax
    shl     r8, 4
    cmp     byte ptr [r15 + r8 + EXPR_ARENA], EXPR_SORT
    jne     .Les_err
    mov     eax, [r15 + r8 + EXPR_ARENA + 4]
    pop     rbx
    ret
.Les_err:
    mov     edi, 5                                      # ERR_NOT_A_SORT
    mov     esi, ebx
    mov     edx, eax
    call    set_error
    mov     eax, -1
    pop     rbx
    ret

# =============================================================================
# infer_type(edi=e) -> eax (ExprId, 0 on error)
# =============================================================================
.globl infer_type
.globl infer_type_only
infer_type:
    xor     esi, esi
    jmp     infer_type_core
infer_type_only:
    mov     esi, 1
infer_type_core:
    # Zero-overhead fast-return for FVar(1) and level-monomorphic Const(3) —
    # skips stack frame AND avoids polluting INFER_CACHE with trivial 1-load entries!
    mov     r8d, edi
    shl     r8, 4
    movzx     eax, byte ptr [r15 + r8 + EXPR_ARENA]
    cmp     eax, EXPR_FVAR
    je      .Lit_fast_fvar
    cmp     eax, EXPR_CONST
    jne     .Lit_slow_entry
    cmp     dword ptr [r15 + r8 + EXPR_ARENA + 12], 0   # lvls_len == 0?
    jne     .Lit_slow_entry
    mov     ecx, [r15 + r8 + EXPR_ARENA + 4]            # name
    cmp     ecx, [rip + g_par_n2d_ready]
    jae     .Lit_slow_entry
    mov     eax, [r15 + rcx * 4 + 0x7E000000]           # decl_id = NAME_MAP[name]
    test    eax, eax
    jz      .Lit_slow_entry
    shl     rax, 6
    cmp     dword ptr [r15 + rax + DECL_ARENA + 12], 0  # decl.lparams_len == 0?
    jne     .Lit_slow_entry
    mov     eax, [r15 + rax + DECL_ARENA + 16]          # decl.type
    ret
.Lit_fast_fvar:
    mov     eax, [r15 + r8 + EXPR_ARENA + 4]            # fvar_id
    test    eax, eax
    jz      .Lit_slow_entry
    cmp     eax, [rip + g_lctx_sp]
    ja      .Lit_slow_entry
    shl     rax, 4
    mov     eax, [r15 + rax + LCTX_ARENA]               # lctx[fvar_id].type
    ret
.Lit_slow_entry:
    # Frameless INFER_CACHE lookup BEFORE pushing any callee-saved regs!
    # Invariant: edi = e, esi = infer_only (0 or 1), r8 = e << 4. Preserves edi, esi, r8.
    xor     ecx, ecx
    mov     r9d, [rip + g_lctx_sp]
    test    r9d, r9d
    jz      .Lit_fr_cg_ok
    movzx   eax, byte ptr [r15 + r8 + EXPR_ARENA + 3]   # small_max_fvar
    test    eax, eax
    jz      .Lit_fr_cg_ok
    cmp     eax, 255
    je      .Lit_fr_cg_cold
.Lit_fr_cg_have:
    cmp     eax, r9d
    ja      .Lit_fr_cg_cur
    mov     ecx, [r15 + rax * 4 + LCTX_GEN_TABLE]
.Lit_fr_cg_ok:
    imul    eax, edi, 0x9E3779B9
    imul    edx, ecx, 0x85EBCA6B
    xor     eax, edx
    mov     edx, eax
    shr     edx, 16
    xor     eax, edx
    and     eax, INFER_SET_MASK
    shl     eax, 5
    mov     r10d, [rip + g_cache_epoch]
    shl     r10d, 1
    mov     r11d, [rip + g_trans_epoch]
    lea     r11d, [r11d * 2 + 1]
    lea     r9d, [rcx + rcx]                            # (gen << 1) | 0
    # Way 0
    cmp     [r15 + rax + INFER_CACHE + 4], edi
    jne     .Lit_fr_w1
    mov     edx, [r15 + rax + INFER_CACHE]
    xor     edx, r9d
    cmp     edx, esi                                    # stored_gen == ecx && stored_infer_only <= esi
    ja      .Lit_fr_w1
    mov     edx, [r15 + rax + INFER_CACHE + 12]
    cmp     edx, r10d
    je      .Lit_fr_hit0
    cmp     edx, r11d
    je      .Lit_fr_hit0
.Lit_fr_w1:
    cmp     [r15 + rax + INFER_CACHE + 20], edi
    jne     .Lit_fr_miss
    mov     edx, [r15 + rax + INFER_CACHE + 16]
    xor     edx, r9d
    cmp     edx, esi
    ja      .Lit_fr_miss
    mov     edx, [r15 + rax + INFER_CACHE + 28]
    cmp     edx, r10d
    je      .Lit_fr_hit1
    cmp     edx, r11d
    je      .Lit_fr_hit1
    jmp     .Lit_fr_miss
.Lit_fr_hit0:
    mov     eax, [r15 + rax + INFER_CACHE + 8]
    ret
.Lit_fr_hit1:
    mov     eax, [r15 + rax + INFER_CACHE + 24]
    ret
.Lit_fr_cg_cold:
    mov     rax, [rip + g_expr_cold]
    mov     eax, [rax + r8 + 8]
    shr     eax, 2
    jmp     .Lit_fr_cg_have
.Lit_fr_cg_cur:
    mov     ecx, [rip + g_lctx_gen]
    jmp     .Lit_fr_cg_ok

.Lit_fr_miss:
    push    rbp
    mov     rbp, rsp
    push    rbx
    push    r12
    push    r13
    push    r14
    sub     rsp, 48
    mov     r12d, edi                                   # e
    mov     [rbp - 52], esi                             # infer_only (0=check, 1=infer_only)

.Lit_miss:
    movzx     eax, byte ptr [r15 + r8 + EXPR_ARENA]     # r8 is already e << 4!

    # Hot-tag peeled dispatch (Lab 4 Exp E: APP/CONST = ~80% of Mathlib nodes!)
    cmp     eax, EXPR_APP
    je      .Lit_app
    cmp     eax, EXPR_CONST
    je      .Lit_const
    cmp     eax, EXPR_FVAR
    je      .Lit_fvar
    cmp     eax, EXPR_LAM
    je      .Lit_lam
    cmp     eax, EXPR_FORALL
    je      .Lit_forall
    cmp     eax, EXPR_PROJ
    je      .Lit_proj
    cmp     eax, EXPR_SORT
    je      .Lit_sort
    cmp     eax, EXPR_LET
    je      .Lit_let
    cmp     eax, EXPR_LIT_NAT
    je      .Lit_nat
    cmp     eax, EXPR_LIT_STR
    je      .Lit_str
    cmp     eax, EXPR_MDATA
    je      .Lit_mdata
    cmp     eax, EXPR_BVAR
    je      .Lit_bvar
    jmp     .Lit_err_bvar

.Lit_bvar:
.Lit_err_bvar:
    mov     edi, 7                                      # ERR_LOOSE_BVAR
    mov     esi, r12d
    xor     edx, edx
    call    set_error
    xor     eax, eax
    jmp     .Lit_ret_nocache

.Lit_fvar:
    mov     ecx, [r15 + r8 + EXPR_ARENA + 4]
    test    ecx, ecx
    jz      .Lit_err_bvar
    cmp     ecx, [rip + g_lctx_sp]
    ja      .Lit_err_bvar
    shl     ecx, 4
    mov     eax, [r15 + rcx + LCTX_ARENA]               # type
    jmp     .Lit_store_cache

.Lit_sort:
    mov     edi, [r15 + r8 + EXPR_ARENA + 4]
    call    level_mk_succ
    mov     edi, eax
    call    expr_mk_sort
    jmp     .Lit_store_cache

.Lit_const:
    mov     ebx, [r15 + r8 + EXPR_ARENA + 4]            # name
    mov     r13d, [r15 + r8 + EXPR_ARENA + 8]           # lvls_off
    mov     r14d, [r15 + r8 + EXPR_ARENA + 12]          # lvls_len
    mov     edi, ebx
    call    env_find
    test    eax, eax
    jz      .Lit_unk_const
.Lit_const_have_d:
    mov     r9, rax
    shl     r9, 6
    cmp     [r15 + r9 + DECL_ARENA + 12], r14d
    jne     .Lit_lvl_mismatch
    mov     edi, [r15 + r9 + DECL_ARENA + 16]           # decl.type
    mov     esi, [r15 + r9 + DECL_ARENA + 8]            # lparams_off
    mov     edx, r13d                                   # lvls_off
    mov     ecx, r14d                                   # lvls_len
    call    expr_subst_levels
    jmp     .Lit_store_cache
.Lit_unk_const:
    mov     edi, 2                                      # ERR_UNKNOWN_CONST
    mov     esi, ebx
    xor     edx, edx
    call    set_error
    xor     eax, eax
    jmp     .Lit_ret_nocache
.Lit_lvl_mismatch:
    mov     edi, 6                                      # ERR_LEVEL_MISMATCH
    mov     esi, ebx
    mov     edx, r14d
    call    set_error
    xor     eax, eax
    jmp     .Lit_ret_nocache

.Lit_app:
    # Batched spine infer_app with inline prefix INFER_CACHE lookup (up to 64 args)
    # Stack: [rsp+0..255]=args[64], [rsp+256]=nargs, [rsp+260]=start, [rsp+264]=arg_ty
    sub     rsp, 272
    mov     ebx, r12d                                   # cur = root
    xor     edx, edx                                    # k = 0
    xor     r14d, r14d                                  # f_ty = 0
    mov     r10d, [rip + g_cache_epoch]
    shl     r10d, 1
    mov     r11d, [rip + g_trans_epoch]
    lea     r11d, [r11d * 2 + 1]
    mov     r13d, [rbp - 52]                            # infer_only
.Lit_app_sp_lp:
    cmp     edx, 64
    jae     .Lit_app_sp_done
    mov     r8, rbx
    shl     r8, 4
    cmp     byte ptr [r15 + r8 + EXPR_ARENA], EXPR_APP
    jne     .Lit_app_sp_done
    test    edx, edx
    jz      .Lit_app_sp_push
    # Probe INFER_CACHE for intermediate prefix cur != root (exact ctx_for via max_fvar)
    xor     ecx, ecx
    mov     edi, [rip + g_lctx_sp]
    test    edi, edi
    jz      .Lit_app_sp_gok
    movzx   ecx, byte ptr [r15 + r8 + EXPR_ARENA + 3]
    test    ecx, ecx
    jz      .Lit_app_sp_gok
    cmp     ecx, 255
    jne     .Lit_app_sp_fvok
    mov     rcx, [rip + g_expr_cold]
    mov     ecx, [rcx + r8 + 8]
    shr     ecx, 2
.Lit_app_sp_fvok:
    cmp     ecx, edi
    ja      .Lit_app_sp_gcur
    mov     ecx, [r15 + rcx * 4 + 0x39C00000]
    jmp     .Lit_app_sp_gok
.Lit_app_sp_gcur:
    mov     ecx, [rip + g_lctx_gen]
.Lit_app_sp_gok:
    imul    eax, ebx, 0x9E3779B9
    imul    esi, ecx, 0x85EBCA6B
    xor     eax, esi
    mov     esi, eax
    shr     esi, 16
    xor     eax, esi
    and     eax, INFER_SET_MASK
    shl     eax, 5
    # Fast 2-way INFER_CACHE probe for intermediate App prefix (4-insn miss!)
    lea     edi, [rcx + rcx]
    cmp     [r15 + rax + INFER_CACHE + 4], ebx
    jne     .Lit_app_sp_w1
    mov     esi, [r15 + rax + INFER_CACHE]
    xor     esi, edi
    cmp     esi, r13d
    ja      .Lit_app_sp_w1
    mov     esi, [r15 + rax + INFER_CACHE + 12]
    cmp     esi, r10d
    je      .Lit_app_sp_h0
    cmp     esi, r11d
    je      .Lit_app_sp_h0
.Lit_app_sp_w1:
    cmp     [r15 + rax + INFER_CACHE + 20], ebx
    jne     .Lit_app_sp_push
    mov     esi, [r15 + rax + INFER_CACHE + 16]
    xor     esi, edi
    cmp     esi, r13d
    ja      .Lit_app_sp_push
    mov     esi, [r15 + rax + INFER_CACHE + 28]
    cmp     esi, r10d
    je      .Lit_app_sp_h1
    cmp     esi, r11d
    je      .Lit_app_sp_h1
    jmp     .Lit_app_sp_push
.Lit_app_sp_h0:
    mov     r14d, [r15 + rax + INFER_CACHE + 8]
    jmp     .Lit_app_sp_done
.Lit_app_sp_h1:
    mov     r14d, [r15 + rax + INFER_CACHE + 24]
    jmp     .Lit_app_sp_done
.Lit_app_sp_push:
    mov     eax, [r15 + r8 + EXPR_ARENA + 8]            # arg
    mov     [rsp + rdx * 4], eax
    inc     edx
    mov     ebx, [r15 + r8 + EXPR_ARENA + 4]            # fn
    jmp     .Lit_app_sp_lp

.Lit_app_sp_done:
    # Reverse args[0..k-1] in-place so args[0]=a1 .. args[k-1]=ak
    cmp     edx, 1
    jbe     .Lit_app_rev_done
    xor     esi, esi
    lea     edi, [edx - 1]
.Lit_app_rev_lp:
    cmp     esi, edi
    jae     .Lit_app_rev_done
    mov     eax, [rsp + rsi * 4]
    mov     ecx, [rsp + rdi * 4]
    mov     [rsp + rsi * 4], ecx
    mov     [rsp + rdi * 4], eax
    inc     esi
    dec     edi
    jmp     .Lit_app_rev_lp
.Lit_app_rev_done:
    mov     [rsp + 256], edx                            # nargs
    mov     dword ptr [rsp + 260], 0                    # start = 0
    test    r14d, r14d
    jnz     .Lit_app_have_fty
    mov     edi, ebx                                    # head
    mov     esi, [rbp - 52]
    call    infer_type_core
    test    eax, eax
    jz      .Lit_app_fail0
    mov     r14d, eax                                   # f_ty
.Lit_app_have_fty:
    xor     ebx, ebx                                    # i = 0
.Lit_app_loop:
    cmp     ebx, [rsp + 256]
    jae     .Lit_app_done
    mov     r9, r14
    shl     r9, 4
    cmp     byte ptr [r15 + r9 + EXPR_ARENA], EXPR_FORALL
    je      .Lit_app_is_fa
    # Instantiate pending args[start..i-1] into f_ty, then whnf
    mov     ecx, [rsp + 260]                            # start
    mov     edx, ebx
    sub     edx, ecx                                    # count = i - start
    test    edx, edx
    jz      .Lit_app_whnf
    mov     edi, r14d
    lea     rsi, [rsp + rcx * 4]
    call    expr_instantiate_rev
    mov     r14d, eax
    mov     [rsp + 260], ebx                            # start = i
.Lit_app_whnf:
    mov     edi, r14d
    call    whnf
    mov     r14d, eax
    mov     r9, r14
    shl     r9, 4
    cmp     byte ptr [r15 + r9 + EXPR_ARENA], EXPR_FORALL
    jne     .Lit_app_not_fn
.Lit_app_is_fa:
    cmp     dword ptr [rbp - 52], 0
    jne     .Lit_app_next
    # Bidirectional fast path: if arg_i is Lam and dom is ForallE, call chk_check_type directly!
    # Avoids abstracting body_ty over Lam binders, allocating ForallE nodes, and re-instantiating in is_def_eq!
    mov     r13d, [rsp + rbx * 4]                       # arg_i
    mov     r8, r13
    shl     r8, 4
    movzx     eax, byte ptr [r15 + r8 + EXPR_ARENA]                # tag(arg_i)
    cmp     eax, EXPR_LAM
    jne     .Lit_app_not_lam
    mov     edi, [r15 + r9 + EXPR_ARENA + 8]            # dom (uninstantiated)
    mov     r10, rdi
    shl     r10, 4
    cmp     byte ptr [r15 + r10 + EXPR_ARENA], EXPR_FORALL
    jne     .Lit_app_infer_arg
    mov     ecx, [rsp + 260]                            # start
    mov     edx, ebx
    sub     edx, ecx                                    # count = i - start
    test    edx, edx
    jz      .Lit_app_lam_chk
    cmp     byte ptr [r15 + r10 + EXPR_ARENA + 2], 0  # loose_bvar_range(dom) == 0?
    je      .Lit_app_lam_chk
    lea     rsi, [rsp + rcx * 4]
    call    expr_instantiate_rev
    mov     edi, eax                                    # dom_inst
.Lit_app_lam_chk:
    mov     esi, edi                                    # exp_ty = dom_inst
    mov     edi, r13d                                   # val = arg_i
    call    chk_check_type
    test    eax, eax
    jz      .Lit_app_fail0
    mov     r9, r14
    shl     r9, 4
    jmp     .Lit_app_next
.Lit_app_not_lam:
    # Inline FVar & monomorphic Const fast paths: skip infer_type call & INFER_CACHE probe!
    cmp     eax, EXPR_FVAR
    jne     .Lit_app_chk_const
    mov     eax, [r15 + r8 + EXPR_ARENA + 4]            # fvar_id
    shl     rax, 4
    mov     eax, [r15 + rax + LCTX_ARENA]               # lctx[fvar_id].type
    jmp     .Lit_app_have_arg_ty
.Lit_app_chk_const:
    cmp     eax, EXPR_CONST
    jne     .Lit_app_infer_arg
    cmp     dword ptr [r15 + r8 + EXPR_ARENA + 12], 0   # lvls_len == 0?
    jne     .Lit_app_infer_arg
    mov     ecx, [r15 + r8 + EXPR_ARENA + 4]            # name
    cmp     ecx, [rip + g_par_n2d_ready]
    jae     .Lit_app_infer_arg
    mov     eax, [r15 + rcx * 4 + 0x7E000000]           # decl_id = NAME_MAP[name]
    test    eax, eax
    jz      .Lit_app_infer_arg
    shl     rax, 6
    cmp     dword ptr [r15 + rax + DECL_ARENA + 12], 0  # decl.lparams_len == 0?
    jne     .Lit_app_infer_arg
    mov     eax, [r15 + rax + DECL_ARENA + 16]          # decl.type
    jmp     .Lit_app_have_arg_ty
.Lit_app_infer_arg:
    mov     edi, r13d
    call    infer_type
    test    eax, eax
    jz      .Lit_app_fail0
.Lit_app_have_arg_ty:
    mov     [rsp + 264], eax                            # arg_ty
    mov     r9, r14
    shl     r9, 4
    mov     edi, [r15 + r9 + EXPR_ARENA + 8]            # dom (uninstantiated)
    mov     ecx, [rsp + 260]                            # start
    mov     edx, ebx
    sub     edx, ecx                                    # count = i - start
    test    edx, edx
    jz      .Lit_app_dom_n0
    # Non-dependent domain fast-path (lbr(dom) == 0): skip inst_eq_closed & expr_instantiate_rev!
    mov     r10, rdi
    shl     r10, 4
    cmp     byte ptr [r15 + r10 + EXPR_ARENA + 2], 0
    je      .Lit_app_dom_n0
    # Try zero-alloc structural equality: inst_rev(dom, &args[start], count) == arg_ty
    lea     rsi, [rsp + rcx * 4]
    mov     r8d, eax                                    # arg_ty
    push    rdi                                         # save dom
    push    rdx                                         # save count
    xor     ecx, ecx                                    # depth = 0
    call    inst_eq_closed
    pop     rdx
    pop     rdi
    test    eax, eax
    jnz     .Lit_app_fast_ok
    # Fallback: materialize dom_inst and run full is_def_eq_types
    mov     ecx, [rsp + 260]
    lea     rsi, [rsp + rcx * 4]
    call    expr_instantiate_rev
    mov     esi, eax                                    # dom_inst
    mov     edi, [rsp + 264]                            # arg_ty
    call    is_def_eq_types
    test    eax, eax
    jz      .Lit_app_mismatch
.Lit_app_fast_ok:
    mov     r9, r14
    shl     r9, 4
    jmp     .Lit_app_next
.Lit_app_dom_n0:
    cmp     edi, eax                                    # dom == arg_ty?
    je      .Lit_app_next
    mov     esi, edi                                    # dom
    mov     edi, eax                                    # arg_ty
    call    is_def_eq_types
    test    eax, eax
    jz      .Lit_app_mismatch
    mov     r9, r14
    shl     r9, 4
.Lit_app_next:
    mov     r14d, [r15 + r9 + EXPR_ARENA + 12]          # body
    inc     ebx
    jmp     .Lit_app_loop
.Lit_app_done:
    mov     ecx, [rsp + 260]
    mov     edx, ebx
    sub     edx, ecx
    mov     eax, r14d
    test    edx, edx
    jz      .Lit_app_ret
    mov     edi, r14d
    lea     rsi, [rsp + rcx * 4]
    call    expr_instantiate_rev
.Lit_app_ret:
    add     rsp, 272
    jmp     .Lit_store_cache
.Lit_app_fail0:
    add     rsp, 272
    jmp     .Lit_ret_nocache
.Lit_app_not_fn:
    add     rsp, 272
    jmp     .Lit_not_fn
.Lit_app_mismatch:
    add     rsp, 272
    jmp     .Lit_type_mismatch
.Lit_not_fn:
    mov     edi, 4                                      # ERR_NOT_A_FUNCTION
    mov     esi, r12d
    mov     edx, r14d
    call    set_error
    xor     eax, eax
    jmp     .Lit_ret_nocache
.Lit_type_mismatch:
    mov     edi, 3                                      # ERR_TYPE_MISMATCH
    mov     esi, r12d
    mov     edx, r13d
    call    set_error
    xor     eax, eax
    jmp     .Lit_ret_nocache

.Lit_lam:
    # Batched Lam(name=a, dom=b, body=c, binfo=d): peel up to 64 consecutive Lams!
    # Stack frame: [rsp+0..255]=fvars, [rsp+256..511]=lam_es (total 512B = 16B aligned)
    sub     rsp, 512
    mov     ebx, r12d                                   # cur
    xor     r13d, r13d                                  # k = 0
.Lit_lam_loop:
    cmp     r13d, 64
    jae     .Lit_lam_body
    mov     r8, rbx
    shl     r8, 4
    cmp     byte ptr [r15 + r8 + EXPR_ARENA], EXPR_LAM
    jne     .Lit_lam_body
    mov     [rsp + 256 + r13 * 4], ebx                  # save original lam_e
    mov     edi, [r15 + r8 + EXPR_ARENA + 8]            # dom
    mov     r14d, edi
    test    r13d, r13d
    jz      .Lit_lam_dom_inst_ok
    mov     r9, rdi
    shl     r9, 4
    cmp     byte ptr [r15 + r9 + EXPR_ARENA + 2], 0
    je      .Lit_lam_dom_inst_ok
    mov     rsi, rsp
    mov     edx, r13d
    call    expr_instantiate_rev
    mov     r14d, eax                                   # dom_inst
.Lit_lam_dom_inst_ok:
    cmp     dword ptr [rbp - 52], 0
    jne     .Lit_lam_dom_ok
    mov     edi, r14d
    call    infer_type
    test    eax, eax
    jz      .Lit_lam_pop_fail
    mov     edi, eax
    call    ensure_sort
    cmp     eax, 0
    jl      .Lit_lam_pop_fail
.Lit_lam_dom_ok:
    mov     r8, rbx
    shl     r8, 4
    mov     edi, [r15 + r8 + EXPR_ARENA + 4]            # name
    movzx   ecx, byte ptr [r15 + r8 + EXPR_ARENA + 1]
    shr     ecx, 2                                      # binfo
    mov     esi, r14d                                   # dom_inst
    xor     edx, edx
    call    lctx_push
    test    eax, eax
    jz      .Lit_lam_pop_fail
    mov     edi, eax
    call    expr_mk_fvar
    mov     [rsp + r13 * 4], eax                        # fvar_expr
    inc     r13d
    mov     r8, rbx
    shl     r8, 4
    mov     ebx, [r15 + r8 + EXPR_ARENA + 12]           # body
    jmp     .Lit_lam_loop

.Lit_lam_body:
    mov     edi, ebx
    mov     rsi, rsp
    mov     edx, r13d
    call    expr_instantiate_rev
    mov     edi, eax
    mov     esi, [rbp - 52]
    call    infer_type_core
    mov     r14d, eax                                   # body_ty
    # Pop all k lctx entries in O(1) via lctx_restore (leaving g_lctx_sp = fvar_base - 1!)
    test    r13d, r13d
    jz      .Lit_lam_pop_done
    mov     edi, [rip + g_lctx_sp]
    sub     edi, r13d
    call    lctx_restore
.Lit_lam_pop_done:
    test    r14d, r14d
    jz      .Lit_lam_fail_free
    # Single-pass O(|body_ty|) batched abstraction of [g_lctx_sp + 1 .. g_lctx_sp + k]!
    mov     edi, r14d
    mov     esi, [rip + g_lctx_sp]
    inc     esi                                         # fvar_base
    mov     edx, r13d                                   # k
    call    expr_abstract_range
    mov     r14d, eax
    # Wrap abstracted body_ty in original Lam domains in reverse: i = k-1 .. 0
.Lit_lam_wrap:
    dec     r13d
    js      .Lit_lam_done
    mov     ebx, [rsp + 256 + r13 * 4]                  # orig lam_e
    shl     rbx, 4
    mov     edi, [r15 + rbx + EXPR_ARENA + 4]           # name
    mov     esi, [r15 + rbx + EXPR_ARENA + 8]           # orig dom (already bound!)
    mov     edx, r14d                                   # body
    movzx   ecx, byte ptr [r15 + rbx + EXPR_ARENA + 1]
    shr     ecx, 2                                      # binfo
    call    expr_mk_forall
    mov     r14d, eax
    jmp     .Lit_lam_wrap
.Lit_lam_done:
    mov     eax, r14d
    add     rsp, 512
    jmp     .Lit_store_cache
.Lit_lam_pop_fail:
    test    r13d, r13d
    jz      .Lit_lam_fail_free
    call    lctx_pop
    dec     r13d
    jmp     .Lit_lam_pop_fail
.Lit_lam_fail_free:
    add     rsp, 512
    jmp     .Lit_fail0

.Lit_forall:
    # Batched Forall(name=a, dom=b, body=c, binfo=d): peel up to 64 consecutive Foralls!
    # Stack frame: [rsp+0..255]=fvars, [rsp+256..511]=u_lvls (total 512B = 16B aligned)
    sub     rsp, 512
    mov     ebx, r12d                                   # cur
    xor     r13d, r13d                                  # k = 0
.Lit_fa_loop:
    cmp     r13d, 64
    jae     .Lit_fa_body
    mov     r8, rbx
    shl     r8, 4
    cmp     byte ptr [r15 + r8 + EXPR_ARENA], EXPR_FORALL
    jne     .Lit_fa_body
    mov     edi, [r15 + r8 + EXPR_ARENA + 8]            # dom
    mov     rsi, rsp
    mov     edx, r13d
    call    expr_instantiate_rev
    mov     r14d, eax                                   # dom_inst
    mov     edi, r14d
    mov     esi, [rbp - 52]
    call    infer_type_core
    test    eax, eax
    jz      .Lit_fa_pop_fail
    mov     edi, eax
    call    ensure_sort
    cmp     eax, 0
    jl      .Lit_fa_pop_fail
    mov     [rsp + 256 + r13 * 4], eax                  # u_i
    mov     r8, rbx
    shl     r8, 4
    mov     edi, [r15 + r8 + EXPR_ARENA + 4]            # name
    mov     esi, r14d                                   # dom_inst
    xor     edx, edx
    movzx   ecx, byte ptr [r15 + r8 + EXPR_ARENA + 1]
    shr     ecx, 2                                      # binfo
    call    lctx_push
    test    eax, eax
    jz      .Lit_fa_pop_fail
    mov     edi, eax
    call    expr_mk_fvar
    mov     [rsp + r13 * 4], eax                        # fvar_expr
    inc     r13d
    mov     r8, rbx
    shl     r8, 4
    mov     ebx, [r15 + r8 + EXPR_ARENA + 12]           # body
    jmp     .Lit_fa_loop

.Lit_fa_body:
    mov     edi, ebx
    mov     rsi, rsp
    mov     edx, r13d
    call    expr_instantiate_rev
    mov     edi, eax
    mov     esi, [rbp - 52]
    call    infer_type_core
    mov     r14d, eax                                   # body_ty
    test    r14d, r14d
    jz      .Lit_fa_pop_fail
    mov     edi, r14d
    call    ensure_sort
    mov     r14d, eax                                   # u_body
    # Pop all k lctx entries
    mov     ecx, r13d
.Lit_fa_pop:
    test    ecx, ecx
    jz      .Lit_fa_pop_done
    push    rcx
    call    lctx_pop
    pop     rcx
    dec     ecx
    jmp     .Lit_fa_pop
.Lit_fa_pop_done:
    cmp     r14d, 0
    jl      .Lit_fa_fail_free
    # Fold imax(u_i, res) for i = k-1 .. 0
.Lit_fa_fold:
    dec     r13d
    js      .Lit_fa_done
    mov     edi, [rsp + 256 + r13 * 4]
    mov     esi, r14d
    call    level_mk_imax
    mov     r14d, eax
    jmp     .Lit_fa_fold
.Lit_fa_done:
    mov     edi, r14d
    call    expr_mk_sort
    add     rsp, 512
    jmp     .Lit_store_cache
.Lit_fa_pop_fail:
    test    r13d, r13d
    jz      .Lit_fa_fail_free
    call    lctx_pop
    dec     r13d
    jmp     .Lit_fa_pop_fail
.Lit_fa_fail_free:
    add     rsp, 512
    jmp     .Lit_fail0

.Lit_let:
    # Let(name=a, ty=b, val=c, body=d)
    mov     ebx, [r15 + r8 + EXPR_ARENA + 8]            # ty
    mov     r13d, [r15 + r8 + EXPR_ARENA + 12]          # val
    cmp     dword ptr [rbp - 52], 0
    jne     .Lit_let_push
    mov     edi, ebx
    call    infer_type
    test    eax, eax
    jz      .Lit_ret_nocache
    mov     edi, eax
    call    ensure_sort
    cmp     eax, 0
    jl      .Lit_fail0
    mov     edi, r13d
    call    infer_type
    test    eax, eax
    jz      .Lit_ret_nocache
    mov     edi, eax
    mov     esi, ebx
    call    is_def_eq_types
    test    eax, eax
    jz      .Lit_type_mismatch
.Lit_let_push:
    mov     r8, r12
    shl     r8, 4
    mov     edi, [r15 + r8 + EXPR_ARENA + 4]            # name
    mov     esi, ebx                                    # ty
    mov     edx, r13d                                   # val
    xor     ecx, ecx
    call    lctx_push
    test    eax, eax
    jz      .Lit_ret_nocache
    mov     [rbp - 40], eax                             # fvar_id
    mov     edi, eax
    call    expr_mk_fvar
    mov     r8, r12
    shl     r8, 4
    mov     rdi, [rip + g_expr_cold]
    mov     edi, [rdi + r8]                             # body
    mov     esi, eax
    call    expr_instantiate1
    mov     edi, eax
    mov     esi, [rbp - 52]
    call    infer_type_core
    mov     r14d, eax
    call    lctx_pop
    test    r14d, r14d
    jz      .Lit_fail0
    # Replace fvar with val in body_ty
    mov     edi, r14d
    mov     esi, [rbp - 40]
    call    expr_abstract1
    mov     edi, eax
    mov     esi, r13d
    call    expr_instantiate1
    jmp     .Lit_store_cache

.Lit_nat:
    mov     edi, [rip + g_name_Nat]
    call    env_find
    test    eax, eax
    jz      .Lit_unk_nat
    mov     edi, [rip + g_name_Nat]
    xor     esi, esi
    xor     edx, edx
    call    expr_mk_const
    jmp     .Lit_store_cache
.Lit_unk_nat:
    mov     edi, 2
    mov     esi, [rip + g_name_Nat]
    xor     edx, edx
    call    set_error
    jmp     .Lit_fail0

.Lit_str:
    mov     edi, [rip + g_name_String]
    call    env_find
    test    eax, eax
    jz      .Lit_unk_str
    mov     edi, [rip + g_name_String]
    xor     esi, esi
    xor     edx, edx
    call    expr_mk_const
    jmp     .Lit_store_cache
.Lit_unk_str:
    mov     edi, 2
    mov     esi, [rip + g_name_String]
    xor     edx, edx
    call    set_error
    jmp     .Lit_fail0

.Lit_mdata:
    mov     edi, [r15 + r8 + EXPR_ARENA + 4]
    mov     esi, [rbp - 52]
    call    infer_type_core
    jmp     .Lit_store_cache

.Lit_proj:
    # Proj(sname=a, idx=b, struct_e=c) — enforces Proj-from-Prop soundness (ERR 10)!
    mov     ebx, [r15 + r8 + EXPR_ARENA + 4]            # sname
    mov     r13d, [r15 + r8 + EXPR_ARENA + 8]           # idx
    mov     r14d, [r15 + r8 + EXPR_ARENA + 12]          # struct_e
    mov     edi, r14d
    mov     esi, [rbp - 52]
    call    infer_type_core
    test    eax, eax
    jz      .Lit_ret_nocache
    mov     edi, eax
    call    whnf
    mov     [rbp - 40], eax                             # s_ty_w

    # Unwind s_ty_w into head + params on stack (up to 64 params)
    sub     rsp, 256
    mov     edi, eax
    mov     rsi, rsp
    mov     edx, 64
    call    get_app_head_args
    # eax = head, edx = nargs
    mov     [rbp - 44], eax                             # head
    mov     [rbp - 48], edx                             # nargs

    mov     r8, rax
    shl     r8, 4
    cmp     byte ptr [r15 + r8 + EXPR_ARENA], EXPR_CONST
    jne     .Lit_proj_err
    cmp     [r15 + r8 + EXPR_ARENA + 4], ebx            # head.name == sname?
    jne     .Lit_proj_err

    mov     edi, ebx
    call    env_find
    test    eax, eax
    jz      .Lit_proj_err
    mov     r9, rax
    shl     r9, 6
    cmp     dword ptr [r15 + r9 + DECL_ARENA], DECL_IND
    jne     .Lit_proj_err
    # Must have 1 ctor, 0 indices, and nargs == num_params
    cmp     dword ptr [r15 + r9 + DECL_ARENA + 40], 1   # num_ctors == 1
    jne     .Lit_proj_err
    cmp     dword ptr [r15 + r9 + DECL_ARENA + 32], 0   # num_indices == 0
    jne     .Lit_proj_err
    mov     ecx, [r15 + r9 + DECL_ARENA + 28]           # num_params
    cmp     ecx, [rbp - 48]                             # nargs == num_params
    jne     .Lit_proj_err
    mov     eax, [rbp - 44]                             # head
    mov     r8, rax
    shl     r8, 4
    mov     edx, [r15 + r8 + EXPR_ARENA + 12]           # lvls_len
    cmp     edx, [r15 + r9 + DECL_ARENA + 12]           # == ind.lparams_len
    jne     .Lit_proj_err

    # Get unique constructor
    mov     edx, [r15 + r9 + DECL_ARENA + 36]           # ctors_off
    mov     edi, [r15 + rdx]                            # ctor_name
    push    rcx                                         # save num_params
    call    env_find
    pop     rcx                                         # num_params
    test    eax, eax
    jz      .Lit_proj_err
    mov     r10, rax
    shl     r10, 6
    cmp     r13d, [r15 + r10 + DECL_ARENA + 40]         # idx < num_fields?
    jae     .Lit_proj_err

    # Instantiate ctor_type with head's universe levels
    push    rcx                                         # save num_params
    mov     eax, [rbp - 44]
    mov     r8, rax
    shl     r8, 4
    mov     edi, [r15 + r10 + DECL_ARENA + 16]          # ctor.type
    mov     esi, [r15 + r10 + DECL_ARENA + 8]           # ctor.lparams_off
    mov     edx, [r15 + r8 + EXPR_ARENA + 8]            # head.lvls_off
    mov     ecx, [r15 + r8 + EXPR_ARENA + 12]           # head.lvls_len
    call    expr_subst_levels
    pop     rcx                                         # num_params

    # Peel num_params Foralls, instantiating with params[0..num_params-1]
    xor     edx, edx
.Lit_proj_ploop:
    cmp     edx, ecx
    jae     .Lit_proj_floop_init
    push    rcx
    push    rdx
    mov     edi, eax
    call    whnf
    mov     r8, rax
    shl     r8, 4
    cmp     byte ptr [r15 + r8 + EXPR_ARENA], EXPR_FORALL
    jne     .Lit_proj_err2
    mov     edx, [rsp]                                  # i
    mov     esi, [rsp + 16 + rdx * 4]                   # params[i]
    mov     edi, [r15 + r8 + EXPR_ARENA + 12]           # body
    call    expr_instantiate1
    pop     rdx
    pop     rcx
    inc     edx
    jmp     .Lit_proj_ploop

.Lit_proj_floop_init:
    add     rsp, 256                                    # done with params[]
    # Peel idx Foralls for fields 0..idx-1, instantiating with Proj(sname, j, struct_e)
    xor     ecx, ecx
.Lit_proj_floop:
    cmp     ecx, r13d
    jae     .Lit_proj_target
    push    rcx
    mov     edi, eax
    call    whnf
    mov     r8, rax
    shl     r8, 4
    cmp     byte ptr [r15 + r8 + EXPR_ARENA], EXPR_FORALL
    jne     .Lit_proj_err1
    push    qword ptr [r15 + r8 + EXPR_ARENA + 12]      # body
    mov     edi, ebx                                    # sname
    mov     esi, [rsp + 8]                              # j
    mov     edx, r14d                                   # struct_e
    call    expr_mk_proj
    pop     rdi                                         # body
    mov     esi, eax                                    # Proj(sname, j, struct_e)
    call    expr_instantiate1
    pop     rcx
    inc     ecx
    jmp     .Lit_proj_floop

.Lit_proj_target:
    mov     edi, eax
    call    whnf
    mov     r8, rax
    shl     r8, 4
    cmp     byte ptr [r15 + r8 + EXPR_ARENA], EXPR_FORALL
    jne     .Lit_proj_err0
    mov     r14d, [r15 + r8 + EXPR_ARENA + 8]           # field_ty

    # SOUNDNESS CHECK: if struct's type is in Prop, field_ty MUST also be in Prop!
    cmp     dword ptr [rbp - 52], 0
    jne     .Lit_proj_ok
    mov     edi, [rbp - 40]                             # s_ty_w
    call    infer_type_only
    test    eax, eax
    jz      .Lit_fail0
    mov     edi, eax
    call    ensure_sort
    cmp     eax, 0
    jl      .Lit_fail0
    mov     edi, eax
    call    level_is_zero
    test    eax, eax
    jz      .Lit_proj_ok                                # struct is in Type, any field ok
    # Struct is in Prop! Check field_ty's sort is also zero (Prop)
    mov     edi, r14d
    call    infer_type_only
    test    eax, eax
    jz      .Lit_fail0
    mov     edi, eax
    call    ensure_sort
    cmp     eax, 0
    jl      .Lit_fail0
    mov     edi, eax
    call    level_is_zero
    test    eax, eax
    jz      .Lit_proj_err0                              # Proj from Prop to non-Prop -> ERR 10!

.Lit_proj_ok:
    mov     eax, r14d
    jmp     .Lit_store_cache

.Lit_proj_err2:
    add     rsp, 16
.Lit_proj_err:
    add     rsp, 256
    jmp     .Lit_proj_err0
.Lit_proj_err1:
    add     rsp, 8
.Lit_proj_err0:
    mov     edi, 10                                     # ERR_INVALID_PROJ
    mov     esi, ebx
    mov     edx, r13d
    call    set_error
    xor     eax, eax
    jmp     .Lit_ret_nocache

.Lit_store_cache:
    test    eax, eax
    jz      .Lit_ret_nocache
    mov     r9, r12
    shl     r9, 4
    xor     edx, edx
    mov     ecx, [rip + g_lctx_sp]
    test    ecx, ecx
    jz      .Lit_sgen_ok
    movzx   edx, byte ptr [r15 + r9 + EXPR_ARENA + 3]
    test    edx, edx
    jz      .Lit_sgen_ok
    cmp     edx, 255
    jne     .Lit_sgen_fvok
    mov     rdx, [rip + g_expr_cold]
    mov     edx, [rdx + r9 + 8]
    shr     edx, 2
.Lit_sgen_fvok:
    cmp     edx, ecx
    ja      .Lit_sgen_cur
    mov     edx, [r15 + rdx * 4 + 0x39C00000]
    jmp     .Lit_sgen_ok
.Lit_sgen_cur:
    mov     edx, [rip + g_lctx_gen]
.Lit_sgen_ok:
    imul    ecx, r12d, 0x9E3779B9
    imul    r8d, edx, 0x85EBCA6B
    xor     ecx, r8d
    mov     r8d, ecx
    shr     r8d, 16
    xor     ecx, r8d
    and     ecx, INFER_SET_MASK
    shl     ecx, 5
    shl     edx, 1
    or      edx, [rbp - 52]
    mov     r8d, [rip + g_cache_epoch]
    shl     r8d, 1
    mov     r9d, [rip + g_decl_mark]
    cmp     r12d, r9d
    jae     .Lit_sep_trans
    cmp     eax, r9d
    jb      .Lit_sep_ok
.Lit_sep_trans:
    mov     r8d, [rip + g_trans_epoch]
    lea     r8d, [r8d * 2 + 1]
.Lit_sep_ok:
    # Shift way0 -> way1, write way0
    mov     r9,  [r15 + rcx + INFER_CACHE]
    mov     r10, [r15 + rcx + INFER_CACHE + 8]
    mov     [r15 + rcx + INFER_CACHE + 16], r9
    mov     [r15 + rcx + INFER_CACHE + 24], r10
    mov     [r15 + rcx + INFER_CACHE],      edx
    mov     [r15 + rcx + INFER_CACHE + 4],  r12d
    mov     [r15 + rcx + INFER_CACHE + 8],  eax
    mov     [r15 + rcx + INFER_CACHE + 12], r8d
    jmp     .Lit_ret_nocache

.Lit_fail0:
    xor     eax, eax
.Lit_ret_nocache:
    add     rsp, 48
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    pop     rbp
    ret

# =============================================================================
# DECLARATION CHECKERS
# =============================================================================

# add_axiom(edi=name, esi=lparams_off, edx=lparams_len, ecx=type) -> eax (1/0)
.globl add_axiom
add_axiom:
    push    rbx
    push    r12
    push    r13
    push    r14
    mov     r12d, edi                                   # name
    mov     r13d, esi                                   # lparams_off
    mov     r14d, edx                                   # lparams_len
    mov     ebx, ecx                                    # type

    mov     edi, ebx
    call    infer_type
    test    eax, eax
    jz      .Lchk_fail
    mov     edi, eax
    call    ensure_sort
    cmp     eax, 0
    jl      .Lchk_fail

    call    decl_alloc
    test    eax, eax
    jz      .Lchk_fail
    mov     r9, rax
    shl     r9, 6
    mov     dword ptr [r15 + r9 + DECL_ARENA],      DECL_AXIOM
    mov     [r15 + r9 + DECL_ARENA + 4],  r12d
    mov     [r15 + r9 + DECL_ARENA + 8],  r13d
    mov     [r15 + r9 + DECL_ARENA + 12], r14d
    mov     [r15 + r9 + DECL_ARENA + 16], ebx
    mov     edi, eax
    call    env_insert
    test    eax, eax
    jz      .Lchk_fail
    inc     dword ptr [rip + g_decl_checked]
    mov     eax, 1
    jmp     .Lchk_done

# chk_verify_decl_pair(edi=val, esi=type, edx=require_prop) -> eax (1=ok, 0=err)
# Bidirectional declaration verification: peels matching leading (Lam, ForallE)
# telescopes ONCE, shares the live lctx (and all FVar-keyed Infer/WHNF/DefEq
# cache hits) between type and val, skips domain re-checking when v_dom == t_dom,
# and eliminates top-level expr_abstract1 + expr_mk_forall + is_def_eq_binding!
chk_verify_decl_pair:
    push    rbp
    mov     rbp, rsp
    push    rbx
    push    r12
    push    r13
    push    r14
    sub     rsp, 48
    # [rbp - 40] = val
    # [rbp - 44] = type
    # [rbp - 48] = require_prop
    # [rbp - 52] = n (peel count)
    # [rbp - 56] = sp_base
    # [rbp - 60] = lctx_base
    # [rbp - 64] = orig_v_dom (temp)
    # [rbp - 68] = orig_t_dom (temp)
    mov     [rbp - 40], edi
    mov     [rbp - 44], esi
    mov     [rbp - 48], edx

    # Count matching leading (Lam, ForallE) pairs
    mov     eax, edi                                    # cur_v
    mov     ecx, esi                                    # cur_t
    xor     r8d, r8d                                    # n = 0
.Lvdp_cnt:
    mov     r9, rax
    shl     r9, 4
    cmp     byte ptr [r15 + r9 + EXPR_ARENA], EXPR_LAM
    jne     .Lvdp_cnt_done
    mov     r10, rcx
    shl     r10, 4
    cmp     byte ptr [r15 + r10 + EXPR_ARENA], EXPR_FORALL
    jne     .Lvdp_cnt_done
    mov     eax, [r15 + r9 + EXPR_ARENA + 12]           # cur_v = cur_v.body
    mov     ecx, [r15 + r10 + EXPR_ARENA + 12]          # cur_t = cur_t.body
    inc     r8d
    jmp     .Lvdp_cnt

.Lvdp_cnt_done:
    test    r8d, r8d
    jnz     .Lvdp_peel

    # Fast fallback when n == 0 (not Lam/ForallE)
    mov     edi, [rbp - 44]                             # type
    call    infer_type
    test    eax, eax
    jz      .Lvdp_ret0
    mov     edi, eax
    call    ensure_sort
    cmp     eax, 0
    jl      .Lvdp_ret0
    cmp     dword ptr [rbp - 48], 0
    je      .Lvdp_n0_val
    mov     edi, eax
    call    level_is_zero
    test    eax, eax
    jz      .Lvdp_n0_tm
.Lvdp_n0_val:
    mov     edi, [rbp - 40]                             # val
    call    infer_type
    test    eax, eax
    jz      .Lvdp_ret0
    mov     edi, eax
    mov     esi, [rbp - 44]                             # type
    call    is_def_eq_types
    test    eax, eax
    jz      .Lvdp_n0_tm
    mov     eax, 1
    jmp     .Lvdp_done
.Lvdp_n0_tm:
    mov     edi, 3                                      # ERR_TYPE_MISMATCH
    mov     esi, [rbp - 40]
    mov     edx, [rbp - 44]
    call    set_error
.Lvdp_ret0:
    xor     eax, eax
    jmp     .Lvdp_done

.Lvdp_peel:
    mov     [rbp - 52], r8d                             # n
    mov     eax, [rip + g_sp_b]
    mov     [rbp - 56], eax                             # sp_base
    mov     ecx, r8d
    shl     ecx, 2
    add     ecx, eax
    cmp     ecx, 0x3BFFFFF0
    ja      .Lvdp_stack_oom
    mov     [rip + g_sp_b], ecx
    mov     eax, [rip + g_lctx_sp]
    mov     [rbp - 60], eax                             # lctx_base

    mov     r12d, [rbp - 40]                            # cur_v
    mov     r13d, [rbp - 44]                            # cur_t
    xor     r14d, r14d                                  # i = 0

.Lvdp_loop:
    cmp     r14d, [rbp - 52]
    jae     .Lvdp_bodies

    mov     r8, r12
    shl     r8, 4
    mov     eax, [r15 + r8 + EXPR_ARENA + 8]            # orig_v_dom
    mov     [rbp - 64], eax
    mov     r9, r13
    shl     r9, 4
    mov     ecx, [r15 + r9 + EXPR_ARENA + 8]            # orig_t_dom
    mov     [rbp - 68], ecx

    # t_dom = inst_if_loose(orig_t_dom, sp_base, i)
    mov     ebx, ecx
    test    r14d, r14d
    jz      .Lvdp_tdom_ok
    mov     rax, rbx
    shl     rax, 4
    cmp     byte ptr [r15 + rax + EXPR_ARENA + 2], 0
    je      .Lvdp_tdom_ok
    mov     edi, ebx
    mov     eax, [rbp - 56]
    lea     rsi, [r15 + rax]
    mov     edx, r14d
    call    expr_instantiate_rev
    mov     ebx, eax
    test    ebx, ebx
    jz      .Lvdp_cleanup_fail
.Lvdp_tdom_ok:
    # Verify t_dom is a Sort
    mov     edi, ebx
    call    infer_type
    test    eax, eax
    jz      .Lvdp_cleanup_fail
    mov     edi, eax
    call    ensure_sort
    cmp     eax, 0
    jl      .Lvdp_cleanup_fail

    # If orig_v_dom != orig_t_dom, instantiate & check v_dom == t_dom
    mov     eax, [rbp - 64]                             # orig_v_dom
    cmp     eax, [rbp - 68]                             # orig_t_dom
    je      .Lvdp_push_fvar
    test    r14d, r14d
    jz      .Lvdp_vdom_ok
    mov     rcx, rax
    shl     rcx, 4
    cmp     byte ptr [r15 + rcx + EXPR_ARENA + 2], 0
    je      .Lvdp_vdom_ok
    mov     edi, eax
    mov     ecx, [rbp - 56]
    lea     rsi, [r15 + rcx]
    mov     edx, r14d
    call    expr_instantiate_rev
    test    eax, eax
    jz      .Lvdp_cleanup_fail
.Lvdp_vdom_ok:
    mov     [rbp - 64], eax                             # v_dom_inst
    mov     edi, eax
    call    infer_type
    test    eax, eax
    jz      .Lvdp_cleanup_fail
    mov     edi, eax
    call    ensure_sort
    cmp     eax, 0
    jl      .Lvdp_cleanup_fail
    mov     edi, [rbp - 64]                             # v_dom_inst
    mov     esi, ebx                                    # t_dom
    call    is_def_eq_types
    test    eax, eax
    jz      .Lvdp_cleanup_tm

.Lvdp_push_fvar:
    mov     r9, r13
    shl     r9, 4
    mov     edi, [r15 + r9 + EXPR_ARENA + 4]            # cur_t.name
    mov     esi, ebx                                    # t_dom
    xor     edx, edx                                    # val = 0
    movzx   ecx, byte ptr [r15 + r9 + EXPR_ARENA + 1]
    shr     ecx, 2                                      # cur_t.binfo
    call    lctx_push
    test    eax, eax
    jz      .Lvdp_cleanup_fail
    mov     edi, eax
    call    expr_mk_fvar
    mov     ecx, [rbp - 56]
    lea     ecx, [ecx + r14d * 4]
    mov     [r15 + rcx], eax

    mov     r8, r12
    shl     r8, 4
    mov     r12d, [r15 + r8 + EXPR_ARENA + 12]          # cur_v = cur_v.body
    mov     r9, r13
    shl     r9, 4
    mov     r13d, [r15 + r9 + EXPR_ARENA + 12]          # cur_t = cur_t.body
    inc     r14d
    jmp     .Lvdp_loop

.Lvdp_bodies:
    # Instantiate cur_t with all n fvars
    mov     rax, r13
    shl     rax, 4
    cmp     byte ptr [r15 + rax + EXPR_ARENA + 2], 0
    je      .Lvdp_t_inst_ok
    mov     edi, r13d
    mov     eax, [rbp - 56]
    lea     rsi, [r15 + rax]
    mov     edx, [rbp - 52]
    call    expr_instantiate_rev
    mov     r13d, eax
    test    r13d, r13d
    jz      .Lvdp_cleanup_fail
.Lvdp_t_inst_ok:
    mov     edi, r13d
    call    infer_type
    test    eax, eax
    jz      .Lvdp_cleanup_fail
    mov     edi, eax
    call    ensure_sort
    cmp     eax, 0
    jl      .Lvdp_cleanup_fail
    cmp     dword ptr [rbp - 48], 0
    je      .Lvdp_v_inst
    mov     edi, eax
    call    level_is_zero
    test    eax, eax
    jz      .Lvdp_cleanup_tm

.Lvdp_v_inst:
    mov     rax, r12
    shl     rax, 4
    cmp     byte ptr [r15 + rax + EXPR_ARENA + 2], 0
    je      .Lvdp_v_inst_ok
    mov     edi, r12d
    mov     eax, [rbp - 56]
    lea     rsi, [r15 + rax]
    mov     edx, [rbp - 52]
    call    expr_instantiate_rev
    mov     r12d, eax
    test    r12d, r12d
    jz      .Lvdp_cleanup_fail
.Lvdp_v_inst_ok:
    mov     edi, r12d
    call    infer_type
    test    eax, eax
    jz      .Lvdp_cleanup_fail
    mov     edi, eax
    mov     esi, r13d
    call    is_def_eq_types
    test    eax, eax
    jz      .Lvdp_cleanup_tm

    # Success: restore lctx_sp (bump g_lctx_gen once on pop) and sp_b
    mov     edi, [rbp - 60]
    call    lctx_restore
    mov     eax, [rbp - 56]
    mov     [rip + g_sp_b], eax
    mov     eax, 1
    jmp     .Lvdp_done

.Lvdp_stack_oom:
    mov     edi, 13
    mov     esi, [rbp - 40]
    mov     edx, r8d
    call    set_error
    xor     eax, eax
    jmp     .Lvdp_done

.Lvdp_cleanup_tm:
    mov     edi, 3                                      # ERR_TYPE_MISMATCH
    mov     esi, [rbp - 40]
    mov     edx, [rbp - 44]
    call    set_error
.Lvdp_cleanup_fail:
    mov     edi, [rbp - 60]
    call    lctx_restore
    mov     eax, [rbp - 56]
    mov     [rip + g_sp_b], eax
    xor     eax, eax
.Lvdp_done:
    add     rsp, 48
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    pop     rbp
    ret

# -----------------------------------------------------------------------------
# chk_check_type(edi=val, esi=exp_ty) -> eax (1=ok, 0=err)
# Bidirectional type checking: verifies val is well-typed AND its type is
# def-eq to exp_ty (precondition: exp_ty is already known to be a well-typed Sort).
# Peels matching (Lam, ForallE) spines without allocating ForallE or abstracting.
# -----------------------------------------------------------------------------
chk_check_type:
    push    rbp
    mov     rbp, rsp
    push    rbx
    push    r12
    push    r13
    push    r14
    sub     rsp, 48
    # [rbp-40]=val, [rbp-44]=exp_ty, [rbp-48]=all_dom_eq, [rbp-52]=n,
    # [rbp-56]=sp_base, [rbp-60]=lctx_base, [rbp-64]=orig_v_dom, [rbp-68]=orig_t_dom
    mov     [rbp - 40], edi
    mov     [rbp - 44], esi

    # Count matching leading (Lam, ForallE) pairs
    xor     r8d, r8d
    mov     ecx, edi
    mov     edx, esi
.Lcct_cnt:
    mov     rax, rcx
    shl     rax, 4
    cmp     byte ptr [r15 + rax + EXPR_ARENA], EXPR_LAM
    jne     .Lcct_cnt_done
    mov     r9, rdx
    shl     r9, 4
    cmp     byte ptr [r15 + r9 + EXPR_ARENA], EXPR_FORALL
    jne     .Lcct_cnt_done
    mov     ecx, [r15 + rax + EXPR_ARENA + 12]
    mov     edx, [r15 + r9 + EXPR_ARENA + 12]
    inc     r8d
    jmp     .Lcct_cnt

.Lcct_cnt_done:
    test    r8d, r8d
    jnz     .Lcct_peel
    mov     edi, [rbp - 40]
    call    infer_type
    test    eax, eax
    jz      .Lcct_ret0
    mov     edi, eax
    mov     esi, [rbp - 44]
    call    is_def_eq_types
    test    eax, eax
    jz      .Lcct_n0_tm
    mov     eax, 1
    jmp     .Lcct_done
.Lcct_n0_tm:
    mov     edi, 3
    mov     esi, [rbp - 40]
    mov     edx, [rbp - 44]
    call    set_error
.Lcct_ret0:
    xor     eax, eax
    jmp     .Lcct_done

.Lcct_peel:
    mov     [rbp - 52], r8d                             # n
    mov     eax, [rip + g_sp_b]
    mov     [rbp - 56], eax                             # sp_base
    mov     ecx, r8d
    shl     ecx, 2
    add     ecx, eax
    cmp     ecx, 0x3BFFFFF0
    ja      .Lcct_stack_oom
    mov     [rip + g_sp_b], ecx
    mov     eax, [rip + g_lctx_sp]
    mov     [rbp - 60], eax                             # lctx_base
    mov     dword ptr [rbp - 48], 1                     # all_dom_eq = 1
    mov     r12d, [rbp - 40]                            # cur_v
    mov     r13d, [rbp - 44]                            # cur_t
    xor     r14d, r14d                                  # i = 0

.Lcct_loop:
    cmp     r14d, [rbp - 52]
    jae     .Lcct_bodies
    mov     r8, r12
    shl     r8, 4
    mov     eax, [r15 + r8 + EXPR_ARENA + 8]            # orig_v_dom
    mov     [rbp - 64], eax
    mov     r9, r13
    shl     r9, 4
    mov     ecx, [r15 + r9 + EXPR_ARENA + 8]            # orig_t_dom
    mov     [rbp - 68], ecx

    # If all_dom_eq && orig_v_dom == orig_t_dom: skip infer_sort & is_def_eq_types!
    cmp     dword ptr [rbp - 48], 0
    je      .Lcct_dom_diff
    cmp     eax, ecx
    jne     .Lcct_dom_diff
    mov     ebx, eax
    test    r14d, r14d
    jz      .Lcct_push_fvar
    mov     rdx, rbx
    shl     rdx, 4
    cmp     byte ptr [r15 + rdx + EXPR_ARENA + 2], 0
    je      .Lcct_push_fvar
    mov     edi, ebx
    mov     edx, [rbp - 56]
    lea     rsi, [r15 + rdx]
    mov     edx, r14d
    call    expr_instantiate_rev
    mov     ebx, eax
    test    ebx, ebx
    jz      .Lcct_cleanup_fail
    jmp     .Lcct_push_fvar

.Lcct_dom_diff:
    mov     dword ptr [rbp - 48], 0                     # all_dom_eq = 0
    # v_dom = inst_if_loose(orig_v_dom, sp_base, i)
    mov     ebx, eax
    test    r14d, r14d
    jz      .Lcct_vdom_ok
    mov     rdx, rbx
    shl     rdx, 4
    cmp     byte ptr [r15 + rdx + EXPR_ARENA + 2], 0
    je      .Lcct_vdom_ok
    mov     edi, ebx
    mov     edx, [rbp - 56]
    lea     rsi, [r15 + rdx]
    mov     edx, r14d
    call    expr_instantiate_rev
    mov     ebx, eax
    test    ebx, ebx
    jz      .Lcct_cleanup_fail
.Lcct_vdom_ok:
    # t_dom = inst_if_loose(orig_t_dom, sp_base, i)
    mov     eax, [rbp - 68]
    test    r14d, r14d
    jz      .Lcct_tdom_ok
    mov     rdx, rax
    shl     rdx, 4
    cmp     byte ptr [r15 + rdx + EXPR_ARENA + 2], 0
    je      .Lcct_tdom_ok
    mov     edi, eax
    mov     edx, [rbp - 56]
    lea     rsi, [r15 + rdx]
    mov     edx, r14d
    call    expr_instantiate_rev
    test    eax, eax
    jz      .Lcct_cleanup_fail
.Lcct_tdom_ok:
    mov     [rbp - 68], eax                             # t_dom_inst
    mov     edi, ebx                                    # v_dom_inst
    call    infer_type
    test    eax, eax
    jz      .Lcct_cleanup_fail
    mov     edi, eax
    call    ensure_sort
    cmp     eax, 0
    jl      .Lcct_cleanup_fail
    mov     edi, ebx                                    # v_dom_inst
    mov     esi, [rbp - 68]                             # t_dom_inst
    call    is_def_eq_types
    test    eax, eax
    jz      .Lcct_cleanup_tm

.Lcct_push_fvar:
    mov     r8, r12
    shl     r8, 4
    mov     edi, [r15 + r8 + EXPR_ARENA + 4]            # cur_v.name
    mov     esi, ebx                                    # v_dom
    xor     edx, edx                                    # val = 0
    movzx   ecx, byte ptr [r15 + r8 + EXPR_ARENA + 1]
    shr     ecx, 2                                      # cur_v.binfo
    call    lctx_push
    test    eax, eax
    jz      .Lcct_cleanup_fail
    mov     edi, eax
    call    expr_mk_fvar
    mov     ecx, [rbp - 56]
    lea     ecx, [ecx + r14d * 4]
    mov     [r15 + rcx], eax
    mov     r8, r12
    shl     r8, 4
    mov     r12d, [r15 + r8 + EXPR_ARENA + 12]          # cur_v = cur_v.body
    mov     r9, r13
    shl     r9, 4
    mov     r13d, [r15 + r9 + EXPR_ARENA + 12]          # cur_t = cur_t.body
    inc     r14d
    jmp     .Lcct_loop

.Lcct_bodies:
    mov     rax, r12
    shl     rax, 4
    cmp     byte ptr [r15 + rax + EXPR_ARENA + 2], 0
    je      .Lcct_v_ok
    mov     edi, r12d
    mov     eax, [rbp - 56]
    lea     rsi, [r15 + rax]
    mov     edx, [rbp - 52]
    call    expr_instantiate_rev
    mov     r12d, eax
    test    r12d, r12d
    jz      .Lcct_cleanup_fail
.Lcct_v_ok:
    mov     rax, r13
    shl     rax, 4
    cmp     byte ptr [r15 + rax + EXPR_ARENA + 2], 0
    je      .Lcct_t_ok
    mov     edi, r13d
    mov     eax, [rbp - 56]
    lea     rsi, [r15 + rax]
    mov     edx, [rbp - 52]
    call    expr_instantiate_rev
    mov     r13d, eax
    test    r13d, r13d
    jz      .Lcct_cleanup_fail
.Lcct_t_ok:
    mov     edi, r12d
    call    infer_type
    test    eax, eax
    jz      .Lcct_cleanup_fail
    mov     edi, eax
    mov     esi, r13d
    call    is_def_eq_types
    test    eax, eax
    jz      .Lcct_cleanup_tm
    mov     edi, [rbp - 60]
    call    lctx_restore
    mov     eax, [rbp - 56]
    mov     [rip + g_sp_b], eax
    mov     eax, 1
    jmp     .Lcct_done
.Lcct_stack_oom:
    mov     edi, 13
    mov     esi, [rbp - 40]
    mov     edx, r8d
    call    set_error
    xor     eax, eax
    jmp     .Lcct_done
.Lcct_cleanup_tm:
    mov     edi, 3
    mov     esi, [rbp - 40]
    mov     edx, [rbp - 44]
    call    set_error
.Lcct_cleanup_fail:
    mov     edi, [rbp - 60]
    call    lctx_restore
    mov     eax, [rbp - 56]
    mov     [rip + g_sp_b], eax
    xor     eax, eax
.Lcct_done:
    add     rsp, 48
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    pop     rbp
    ret

# add_def(edi=name, esi=lparams_off, edx=lparams_len, ecx=type, r8d=val, r9d=hints) -> eax
.globl add_def
add_def:
    push    rbp
    mov     rbp, rsp
    push    rbx
    push    r12
    push    r13
    push    r14
    sub     rsp, 32
    mov     [rbp - 40], edi                             # name
    mov     [rbp - 44], esi                             # lparams_off
    mov     [rbp - 48], edx                             # lparams_len
    mov     r12d, ecx                                   # type
    mov     r13d, r8d                                   # val
    mov     r14d, r9d                                   # hints

    mov     edi, r13d                                   # val
    mov     esi, r12d                                   # type
    xor     edx, edx                                    # require_prop = 0
    call    chk_verify_decl_pair
    test    eax, eax
    jz      .Ldef_fail

    call    decl_alloc
    test    eax, eax
    jz      .Ldef_fail
    mov     r9, rax
    shl     r9, 6
    mov     dword ptr [r15 + r9 + DECL_ARENA], DECL_DEF
    mov     ecx, [rbp - 40]
    mov     [r15 + r9 + DECL_ARENA + 4],  ecx
    mov     ecx, [rbp - 44]
    mov     [r15 + r9 + DECL_ARENA + 8],  ecx
    mov     ecx, [rbp - 48]
    mov     [r15 + r9 + DECL_ARENA + 12], ecx
    mov     [r15 + r9 + DECL_ARENA + 16], r12d
    mov     [r15 + r9 + DECL_ARENA + 20], r13d
    mov     [r15 + r9 + DECL_ARENA + 24], r14d
    mov     edi, eax
    call    env_insert
    test    eax, eax
    jz      .Ldef_fail
    inc     dword ptr [rip + g_decl_checked]
    mov     eax, 1
    jmp     .Ldef_ret
.Ldef_fail:
    xor     eax, eax
.Ldef_ret:
    add     rsp, 32
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    pop     rbp
    ret

# add_thm(edi=name, esi=lparams_off, edx=lparams_len, ecx=type, r8d=val) -> eax
.globl add_thm
add_thm:
    push    rbp
    mov     rbp, rsp
    push    rbx
    push    r12
    push    r13
    push    r14
    sub     rsp, 32
    mov     [rbp - 40], edi
    mov     [rbp - 44], esi
    mov     [rbp - 48], edx
    mov     r12d, ecx                                   # type
    mov     r13d, r8d                                   # val

    mov     edi, r13d                                   # val
    mov     esi, r12d                                   # type
    mov     edx, 1                                      # require_prop = 1
    call    chk_verify_decl_pair
    test    eax, eax
    jz      .Ldef_fail

    call    decl_alloc
    test    eax, eax
    jz      .Ldef_fail
    mov     r9, rax
    shl     r9, 6
    mov     dword ptr [r15 + r9 + DECL_ARENA], DECL_THM
    mov     ecx, [rbp - 40]
    mov     [r15 + r9 + DECL_ARENA + 4],  ecx
    mov     ecx, [rbp - 44]
    mov     [r15 + r9 + DECL_ARENA + 8],  ecx
    mov     ecx, [rbp - 48]
    mov     [r15 + r9 + DECL_ARENA + 12], ecx
    mov     [r15 + r9 + DECL_ARENA + 16], r12d
    mov     [r15 + r9 + DECL_ARENA + 20], r13d
    mov     dword ptr [r15 + r9 + DECL_ARENA + 24], 0
    mov     edi, eax
    call    env_insert
    test    eax, eax
    jz      .Ldef_fail
    inc     dword ptr [rip + g_decl_checked]
    mov     eax, 1
    jmp     .Ldef_ret

# add_opaque(edi=name, esi=lparams_off, edx=lparams_len, ecx=type, r8d=val) -> eax
.globl add_opaque
add_opaque:
    push    rbp
    mov     rbp, rsp
    push    rbx
    push    r12
    push    r13
    push    r14
    sub     rsp, 32
    mov     [rbp - 40], edi
    mov     [rbp - 44], esi
    mov     [rbp - 48], edx
    mov     r12d, ecx                                   # type
    mov     r13d, r8d                                   # val

    mov     edi, r13d                                   # val
    mov     esi, r12d                                   # type
    xor     edx, edx                                    # require_prop = 0
    call    chk_verify_decl_pair
    test    eax, eax
    jz      .Ldef_fail

    call    decl_alloc
    test    eax, eax
    jz      .Ldef_fail
    mov     r9, rax
    shl     r9, 6
    mov     dword ptr [r15 + r9 + DECL_ARENA], DECL_OPAQUE
    mov     ecx, [rbp - 40]
    mov     [r15 + r9 + DECL_ARENA + 4],  ecx
    mov     ecx, [rbp - 44]
    mov     [r15 + r9 + DECL_ARENA + 8],  ecx
    mov     ecx, [rbp - 48]
    mov     [r15 + r9 + DECL_ARENA + 12], ecx
    mov     [r15 + r9 + DECL_ARENA + 16], r12d
    mov     [r15 + r9 + DECL_ARENA + 20], r13d
    mov     dword ptr [r15 + r9 + DECL_ARENA + 24], 0
    mov     edi, eax
    call    env_insert
    test    eax, eax
    jz      .Ldef_fail
    inc     dword ptr [rip + g_decl_checked]
    mov     eax, 1
    jmp     .Ldef_ret

# add_quot_decl(edi=name, esi=lparams_off, edx=lparams_len, ecx=type, r8d=quot_kind) -> eax
.globl add_quot_decl
add_quot_decl:
    push    rbp
    mov     rbp, rsp
    push    rbx
    push    r12
    push    r13
    push    r14
    sub     rsp, 32
    mov     [rbp - 40], edi
    mov     [rbp - 44], esi
    mov     [rbp - 48], edx
    mov     r12d, ecx                                   # type
    mov     r13d, r8d                                   # quot_kind

    # Soundness check: Eq must exist, name/lparams_len must match quot_kind,
    # and type must be a Forall (rejects forged types like `Quot : False`).
    mov     edi, [rip + g_name_Eq]
    call    env_find
    test    eax, eax
    jz      .Lqd_inv
    mov     eax, [rbp - 40]                             # name
    mov     ecx, [rbp - 48]                             # lparams_len
    cmp     r13d, 0
    je      .Lqd_chk0
    cmp     r13d, 1
    je      .Lqd_chk1
    cmp     r13d, 2
    je      .Lqd_chk2
    cmp     r13d, 3
    je      .Lqd_chk3
    jmp     .Lqd_inv
.Lqd_chk0:
    cmp     eax, [rip + g_name_Quot]
    jne     .Lqd_inv
    cmp     ecx, 1
    jne     .Lqd_inv
    jmp     .Lqd_chk_ty
.Lqd_chk1:
    cmp     eax, [rip + g_name_Quot_mk]
    jne     .Lqd_inv
    cmp     ecx, 1
    jne     .Lqd_inv
    jmp     .Lqd_chk_ty
.Lqd_chk2:
    cmp     eax, [rip + g_name_Quot_lift]
    jne     .Lqd_inv
    cmp     ecx, 2
    jne     .Lqd_inv
    jmp     .Lqd_chk_ty
.Lqd_chk3:
    cmp     eax, [rip + g_name_Quot_ind]
    jne     .Lqd_inv
    cmp     ecx, 1
    jne     .Lqd_inv
.Lqd_chk_ty:
    mov     edi, r12d
    call    whnf
    mov     rcx, rax
    shl     rcx, 4
    cmp     byte ptr [r15 + rcx + EXPR_ARENA], EXPR_FORALL
    jne     .Lqd_inv

    mov     edi, r12d
    call    infer_type
    test    eax, eax
    jz      .Ldef_fail
    mov     edi, eax
    call    ensure_sort
    cmp     eax, 0
    jl      .Ldef_fail

    call    decl_alloc
    test    eax, eax
    jz      .Ldef_fail
    mov     r9, rax
    shl     r9, 6
    mov     dword ptr [r15 + r9 + DECL_ARENA], DECL_QUOT
    mov     ecx, [rbp - 40]
    mov     [r15 + r9 + DECL_ARENA + 4],  ecx
    mov     ecx, [rbp - 44]
    mov     [r15 + r9 + DECL_ARENA + 8],  ecx
    mov     ecx, [rbp - 48]
    mov     [r15 + r9 + DECL_ARENA + 12], ecx
    mov     [r15 + r9 + DECL_ARENA + 16], r12d
    mov     [r15 + r9 + DECL_ARENA + 28], r13d          # extra1 = quot_kind
    mov     edi, eax
    call    env_insert
    test    eax, eax
    jz      .Ldef_fail
    call    bump_cache_epoch
    cmp     dword ptr [rip + g_quot_init], 0
    jne     .Lqd_done
    mov     dword ptr [rip + g_quot_init], 1
    inc     dword ptr [rip + g_decl_checked]
.Lqd_done:
    mov     eax, 1
    jmp     .Ldef_ret
.Lqd_inv:
    mov     edi, 11                                     # ERR_INVALID_QUOT
    xor     esi, esi
    xor     edx, edx
    call    set_error
    jmp     .Ldef_fail

.Lchk_fail:
    xor     eax, eax
.Lchk_done:
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    ret

# =============================================================================
# SOUNDNESS HELPERS:
#   level_check_lparams(edi=lvl, esi=lp_off, edx=lp_len) -> eax (1=ok, 0=undecl)
#   expr_check_lparams(edi=expr, esi=lp_off, edx=lp_len) -> eax (1=ok, 0=undecl)
#   expr_check_consts_exist(edi=expr) -> eax (1=all exist in env, 0=missing)
# =============================================================================
level_check_lparams:
    push    rbx
    push    r12
    push    r13
    mov     ebx, edi
    mov     r12d, esi
    mov     r13d, edx
    mov     rax, rbx
    shl     rax, 4
    mov     ecx, [r15 + rax + LEVEL_ARENA]              # tag
    test    ecx, ecx                                    # LVL_ZERO
    jz      .Llcl_ok
    cmp     ecx, 1                                      # LVL_SUCC
    je      .Llcl_a
    cmp     ecx, 4                                      # LVL_PARAM
    je      .Llcl_param
    # LVL_MAX (2) or LVL_IMAX (3): check a and b
    mov     edi, [r15 + rax + LEVEL_ARENA + 4]
    mov     esi, r12d
    mov     edx, r13d
    call    level_check_lparams
    test    eax, eax
    jz      .Llcl_fail
    mov     rax, rbx
    shl     rax, 4
    mov     edi, [r15 + rax + LEVEL_ARENA + 8]
    mov     esi, r12d
    mov     edx, r13d
    call    level_check_lparams
    jmp     .Llcl_ret
.Llcl_a:
    mov     edi, [r15 + rax + LEVEL_ARENA + 4]
    mov     esi, r12d
    mov     edx, r13d
    call    level_check_lparams
    jmp     .Llcl_ret
.Llcl_param:
    mov     r8d, [r15 + rax + LEVEL_ARENA + 4]          # param NameId
    xor     ecx, ecx
.Llcl_ploop:
    cmp     ecx, r13d
    jae     .Llcl_fail
    lea     r9d, [r12d + ecx * 4]
    cmp     [r15 + r9], r8d
    je      .Llcl_ok
    inc     ecx
    jmp     .Llcl_ploop
.Llcl_ok:
    mov     eax, 1
    jmp     .Llcl_ret
.Llcl_fail:
    xor     eax, eax
.Llcl_ret:
    pop     r13
    pop     r12
    pop     rbx
    ret

expr_check_lparams:
    test    edi, edi
    jz      .Lecl_ret1
    mov     rax, rdi
    shl     rax, 4
    test    byte ptr [r15 + rax + EXPR_ARENA + 1], 2  # has_level_param?
    jnz     .Lecl_slow
.Lecl_ret1:
    mov     eax, 1
    ret
.Lecl_slow:
    # Iterative DAG-memoized level-param scope check (O(DAG), zero exponential walk)
    push    rbp
    mov     rbp, rsp
    push    rbx
    push    r12
    push    r13
    push    r14
    sub     rsp, 16
    # [rbp - 40] = sp_base, [rbp - 44] = epoch
    mov     r12d, esi                                   # lp_off
    mov     r13d, edx                                   # lp_len
    mov     eax, [rip + g_sp_b]
    mov     [rbp - 40], eax                             # sp_base
    mov     r14d, [rip + g_par_decl_epoch]
    inc     r14d
    test    r14d, r14d
    jnz     .Lecl_ep_ok
    mov     r14d, 0xC0000001
.Lecl_ep_ok:
    mov     [rip + g_par_decl_epoch], r14d
    mov     [rbp - 44], r14d

    call    par_spb_push                                # edi = root
    test    eax, eax
    jz      .Lecl_fail

.Lecl_lp:
    mov     ecx, [rip + g_sp_b]
    cmp     ecx, [rbp - 40]
    jbe     .Lecl_ok
    sub     ecx, 4
    mov     [rip + g_sp_b], ecx
    mov     ebx, [r15 + rcx]                            # e
    test    ebx, ebx
    jz      .Lecl_lp

    mov     r8, rbx
    shl     r8, 4
    test    byte ptr [r15 + r8 + EXPR_ARENA + 1], 2   # has_level_param?
    jz      .Lecl_lp

    # DAG memoization in SUBST_CACHE (0x38000000) with epoch r14d & sentinel 0xFFFFFFFD
    mov     eax, ebx
    shr     eax, 16
    xor     eax, ebx
    and     eax, 0xFFFF
    shl     eax, 4
    cmp     [r15 + rax + SUBST_CACHE], r14d
    jne     .Lecl_memo_miss
    cmp     [r15 + rax + SUBST_CACHE + 4], ebx
    jne     .Lecl_memo_miss
    cmp     dword ptr [r15 + rax + SUBST_CACHE + 8], 0xFFFFFFFD
    je      .Lecl_lp
.Lecl_memo_miss:
    mov     [r15 + rax + SUBST_CACHE], r14d
    mov     [r15 + rax + SUBST_CACHE + 4], ebx
    mov     dword ptr [r15 + rax + SUBST_CACHE + 8], 0xFFFFFFFD
    mov     dword ptr [r15 + rax + SUBST_CACHE + 12], 1

    movzx     eax, byte ptr [r15 + r8 + EXPR_ARENA]                # tag
    cmp     eax, EXPR_APP
    je      .Lecl_ab
    cmp     eax, EXPR_LAM
    je      .Lecl_bc
    cmp     eax, EXPR_FORALL
    je      .Lecl_bc
    cmp     eax, EXPR_CONST
    je      .Lecl_const
    cmp     eax, EXPR_SORT
    je      .Lecl_sort
    cmp     eax, EXPR_LET
    je      .Lecl_let
    cmp     eax, EXPR_PROJ
    je      .Lecl_c
    cmp     eax, EXPR_MDATA
    je      .Lecl_a
    jmp     .Lecl_lp

.Lecl_a:
    mov     edi, [r15 + r8 + EXPR_ARENA + 4]
    call    par_spb_push
    test    eax, eax
    jz      .Lecl_fail
    jmp     .Lecl_lp
.Lecl_sort:
    mov     edi, [r15 + r8 + EXPR_ARENA + 4]
    mov     esi, r12d
    mov     edx, r13d
    call    level_check_lparams
    test    eax, eax
    jz      .Lecl_fail
    jmp     .Lecl_lp
.Lecl_const:
    mov     r14d, [r15 + r8 + EXPR_ARENA + 8]           # lvls_off
    mov     ebx, [r15 + r8 + EXPR_ARENA + 12]           # lvls_len
    xor     ecx, ecx
.Lecl_cloop:
    cmp     ecx, ebx
    jae     .Lecl_cdone
    lea     r9d, [r14d + ecx * 4]
    mov     edi, [r15 + r9]
    mov     esi, r12d
    mov     edx, r13d
    push    rcx
    call    level_check_lparams
    pop     rcx
    test    eax, eax
    jz      .Lecl_fail
    inc     ecx
    jmp     .Lecl_cloop
.Lecl_cdone:
    mov     r14d, [rbp - 44]                            # restore epoch
    jmp     .Lecl_lp
.Lecl_ab:
    mov     edi, [r15 + r8 + EXPR_ARENA + 8]
    call    par_spb_push
    test    eax, eax
    jz      .Lecl_fail
    mov     r8, rbx
    shl     r8, 4
    mov     edi, [r15 + r8 + EXPR_ARENA + 4]
    call    par_spb_push
    test    eax, eax
    jz      .Lecl_fail
    jmp     .Lecl_lp
.Lecl_bc:
    mov     edi, [r15 + r8 + EXPR_ARENA + 12]
    call    par_spb_push
    test    eax, eax
    jz      .Lecl_fail
    mov     r8, rbx
    shl     r8, 4
    mov     edi, [r15 + r8 + EXPR_ARENA + 8]
    call    par_spb_push
    test    eax, eax
    jz      .Lecl_fail
    jmp     .Lecl_lp
.Lecl_c:
    mov     edi, [r15 + r8 + EXPR_ARENA + 12]
    call    par_spb_push
    test    eax, eax
    jz      .Lecl_fail
    jmp     .Lecl_lp
.Lecl_let:
    mov     rdi, [rip + g_expr_cold]
    mov     edi, [rdi + r8]
    call    par_spb_push
    test    eax, eax
    jz      .Lecl_fail
    mov     r8, rbx
    shl     r8, 4
    mov     edi, [r15 + r8 + EXPR_ARENA + 12]
    call    par_spb_push
    test    eax, eax
    jz      .Lecl_fail
    mov     r8, rbx
    shl     r8, 4
    mov     edi, [r15 + r8 + EXPR_ARENA + 8]
    call    par_spb_push
    test    eax, eax
    jz      .Lecl_fail
    jmp     .Lecl_lp
.Lecl_ok:
    mov     eax, [rbp - 40]
    mov     [rip + g_sp_b], eax
    mov     eax, 1
    jmp     .Lecl_ret
.Lecl_fail:
    mov     eax, [rbp - 40]
    mov     [rip + g_sp_b], eax
    xor     eax, eax
.Lecl_ret:
    add     rsp, 16
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    pop     rbp
    ret

# expr_check_consts_exist(edi=expr) -> eax (1=all Consts exist in env, 0=missing)
expr_check_consts_exist:
    push    rbx
    mov     ebx, edi
    mov     rax, rbx
    shl     rax, 4
    movzx     ecx, byte ptr [r15 + rax + EXPR_ARENA]
    cmp     ecx, EXPR_CONST
    je      .Lece_const
    cmp     ecx, EXPR_APP
    je      .Lece_ab
    cmp     ecx, EXPR_LAM
    je      .Lece_bc
    cmp     ecx, EXPR_FORALL
    je      .Lece_bc
    cmp     ecx, EXPR_LET
    je      .Lece_let
    cmp     ecx, EXPR_PROJ
    je      .Lece_c
    cmp     ecx, EXPR_MDATA
    je      .Lece_b
    mov     eax, 1
    pop     rbx
    ret
.Lece_const:
    mov     edi, [r15 + rax + EXPR_ARENA + 4]
    call    env_find
    test    eax, eax
    setnz   al
    movzx   eax, al
    pop     rbx
    ret
.Lece_ab:
    mov     edi, [r15 + rax + EXPR_ARENA + 4]
    call    expr_check_consts_exist
    test    eax, eax
    jz      .Lece_fail
    mov     rax, rbx
    shl     rax, 4
.Lece_b:
    mov     edi, [r15 + rax + EXPR_ARENA + 8]
    call    expr_check_consts_exist
    pop     rbx
    ret
.Lece_bc:
    mov     edi, [r15 + rax + EXPR_ARENA + 8]
    call    expr_check_consts_exist
    test    eax, eax
    jz      .Lece_fail
    mov     rax, rbx
    shl     rax, 4
.Lece_c:
    mov     edi, [r15 + rax + EXPR_ARENA + 12]
    call    expr_check_consts_exist
    pop     rbx
    ret
.Lece_let:
    mov     edi, [r15 + rax + EXPR_ARENA + 8]
    call    expr_check_consts_exist
    test    eax, eax
    jz      .Lece_fail
    mov     rax, rbx
    shl     rax, 4
    mov     edi, [r15 + rax + EXPR_ARENA + 12]
    call    expr_check_consts_exist
    test    eax, eax
    jz      .Lece_fail
    mov     rax, rbx
    shl     rax, 4
    mov     rdi, [rip + g_expr_cold]
    mov     edi, [rdi + rax]
    call    expr_check_consts_exist
    pop     rbx
    ret
.Lece_fail:
    xor     eax, eax
    pop     rbx
    ret

# =============================================================================
# add_inductive_group(edi=types_off, esi=num_types, edx=ctors_off, ecx=num_ctors,
#                     r8d=recs_off, r9d=num_recs) -> eax (1/0)
#
# Record layouts in Aux Arena (created by 04_ndjson.s):
#   IndRec (36B = 9 u32):
#     +0 name, +4 lparams_off, +8 lparams_len, +12 type,
#     +16 num_params, +20 num_indices, +24 ctors_off, +28 num_ctors, +32 is_rec
#   CtorRec (32B = 8 u32):
#     +0 name, +4 lparams_off, +8 lparams_len, +12 type,
#     +16 ind_name, +20 cidx, +24 num_params, +28 num_fields
#   RecRec (44B = 11 u32):
#     +0 name, +4 lparams_off, +8 lparams_len, +12 type,
#     +16 num_params, +20 num_indices, +24 num_motives, +28 num_minors,
#     +32 rules_off, +36 num_rules, +40 k_flag
# =============================================================================
.globl add_inductive_group
add_inductive_group:
    push    rbp
    mov     rbp, rsp
    push    rbx
    push    r12
    push    r13
    push    r14
    sub     rsp, 64
    mov     [rbp - 40], edi                             # types_off
    mov     [rbp - 44], esi                             # num_types
    mov     [rbp - 48], edx                             # ctors_off
    mov     [rbp - 52], ecx                             # num_ctors
    mov     [rbp - 56], r8d                             # recs_off
    mov     [rbp - 60], r9d                             # num_recs

    # 1. Validate & register all Inductive types
    xor     ebx, ebx
.Lig_tloop:
    cmp     ebx, [rbp - 44]
    jae     .Lig_ctors
    imul    r12d, ebx, 36
    add     r12d, [rbp - 40]                            # r12d = IndRec off

    # Check all level params in ind.type are declared
    mov     edi, [r15 + r12 + 12]                       # ind.type
    mov     esi, [r15 + r12 + 4]                        # lparams_off
    mov     edx, [r15 + r12 + 8]                        # lparams_len
    call    expr_check_lparams
    test    eax, eax
    jz      .Lig_lvl_err

    # Check ind_type is well-typed Sort
    mov     edi, [r15 + r12 + 12]                       # ind.type
    call    infer_type
    test    eax, eax
    jz      .Lig_fail
    mov     edi, eax
    call    ensure_sort
    cmp     eax, 0
    jl      .Lig_fail

    # Peel (num_params + num_indices) Foralls from ind.type to determine ind_lvl
    mov     r13d, [r15 + r12 + 12]                      # cur_ty
    mov     r14d, [r15 + r12 + 16]                      # num_params
    add     r14d, [r15 + r12 + 20]                      # + num_indices
.Lig_peel:
    test    r14d, r14d
    jz      .Lig_peel_done
    mov     edi, r13d
    call    whnf
    mov     r8, rax
    shl     r8, 4
    cmp     byte ptr [r15 + r8 + EXPR_ARENA], EXPR_FORALL
    jne     .Lig_inv_ind
    mov     r13d, [r15 + r8 + EXPR_ARENA + 12]          # body
    dec     r14d
    jmp     .Lig_peel
.Lig_peel_done:
    mov     edi, r13d
    call    ensure_sort
    cmp     eax, 0
    jl      .Lig_inv_ind
    mov     r13d, eax                                   # r13d = ind_lvl
    mov     edi, r13d
    call    level_is_zero
    mov     r14d, eax                                   # is_prop (0/1)
    mov     edi, r13d
    call    level_is_nonzero
    mov     [rbp - 64], eax                             # is_nonzero (0/1)

    # Build flags: bit 0=is_rec, bit 1=is_prop, bit 2=is_struct, bit 3=is_nonzero
    mov     ecx, [r15 + r12 + 32]                       # is_rec
    and     ecx, 1
    shl     r14d, 1
    or      ecx, r14d
    mov     eax, [rbp - 64]
    shl     eax, 3
    or      ecx, eax
    cmp     dword ptr [rbp - 44], 1                     # num_types == 1?
    jne     .Lig_not_struct
    cmp     dword ptr [r15 + r12 + 28], 1               # num_ctors == 1?
    jne     .Lig_not_struct
    cmp     dword ptr [r15 + r12 + 20], 0               # num_indices == 0?
    jne     .Lig_not_struct
    test    ecx, 1                                      # !is_rec?
    jnz     .Lig_not_struct
    or      ecx, 4                                      # is_struct = 1
.Lig_not_struct:
    mov     r14d, ecx                                   # flags

    call    decl_alloc
    test    eax, eax
    jz      .Lig_fail
    mov     r9, rax
    shl     r9, 6
    mov     dword ptr [r15 + r9 + DECL_ARENA], DECL_IND
    mov     ecx, [r15 + r12]                            # name
    mov     [r15 + r9 + DECL_ARENA + 4],  ecx
    mov     ecx, [r15 + r12 + 4]                        # lparams_off
    mov     [r15 + r9 + DECL_ARENA + 8],  ecx
    mov     ecx, [r15 + r12 + 8]                        # lparams_len
    mov     [r15 + r9 + DECL_ARENA + 12], ecx
    mov     ecx, [r15 + r12 + 12]                       # type
    mov     [r15 + r9 + DECL_ARENA + 16], ecx
    mov     ecx, [r15 + r12 + 16]                       # num_params
    mov     [r15 + r9 + DECL_ARENA + 28], ecx
    mov     ecx, [r15 + r12 + 20]                       # num_indices
    mov     [r15 + r9 + DECL_ARENA + 32], ecx
    mov     ecx, [r15 + r12 + 24]                       # ctors_off
    mov     [r15 + r9 + DECL_ARENA + 36], ecx
    mov     ecx, [r15 + r12 + 28]                       # num_ctors
    mov     [r15 + r9 + DECL_ARENA + 40], ecx
    mov     [r15 + r9 + DECL_ARENA + 44], r14d          # flags
    mov     edi, eax
    call    env_insert
    test    eax, eax
    jz      .Lig_fail
    call    bump_cache_epoch
    inc     ebx
    jmp     .Lig_tloop

    # 2. Validate & register all Constructors
.Lig_ctors:
    xor     ebx, ebx
.Lig_cloop:
    cmp     ebx, [rbp - 52]
    jae     .Lig_recs
    imul    r12d, ebx, 32
    add     r12d, [rbp - 48]                            # r12d = CtorRec off

    # Soundness: check ctor.ind_name belongs to an IndRec in this block
    # AND ctor.name appears in that IndRec's ctors list (rejects orphan-ctor).
    mov     r13d, [r15 + r12 + 16]                      # ctor.ind_name
    mov     r14d, [r15 + r12]                           # ctor.name
    xor     ecx, ecx
.Lig_cfind_ind:
    cmp     ecx, [rbp - 44]
    jae     .Lig_inv_ind
    imul    eax, ecx, 36
    add     eax, [rbp - 40]
    cmp     [r15 + rax], r13d                           # ind.name == ctor.ind_name?
    je      .Lig_cfound_ind
    inc     ecx
    jmp     .Lig_cfind_ind
.Lig_cfound_ind:
    mov     r8d, [r15 + rax + 24]                       # ind.ctors_off
    mov     r9d, [r15 + rax + 28]                       # ind.num_ctors
    xor     ecx, ecx
.Lig_cfind_cn:
    cmp     ecx, r9d
    jae     .Lig_inv_ind
    lea     r10d, [r8d + ecx * 4]
    cmp     [r15 + r10], r14d                           # ind.ctors[ecx] == ctor.name?
    je      .Lig_ctor_owned
    inc     ecx
    jmp     .Lig_cfind_cn
.Lig_ctor_owned:

    # Check all level params in ctor.type are declared
    mov     edi, [r15 + r12 + 12]
    mov     esi, [r15 + r12 + 4]
    mov     edx, [r15 + r12 + 8]
    call    expr_check_lparams
    test    eax, eax
    jz      .Lig_lvl_err

    mov     edi, [r15 + r12 + 12]                       # ctor.type
    call    infer_type
    test    eax, eax
    jz      .Lig_fail
    mov     edi, eax
    call    ensure_sort
    cmp     eax, 0
    jl      .Lig_fail

    call    decl_alloc
    test    eax, eax
    jz      .Lig_fail
    mov     r9, rax
    shl     r9, 6
    mov     dword ptr [r15 + r9 + DECL_ARENA], DECL_CTOR
    mov     ecx, [r15 + r12]                            # name
    mov     [r15 + r9 + DECL_ARENA + 4],  ecx
    mov     ecx, [r15 + r12 + 4]                        # lparams_off
    mov     [r15 + r9 + DECL_ARENA + 8],  ecx
    mov     ecx, [r15 + r12 + 8]                        # lparams_len
    mov     [r15 + r9 + DECL_ARENA + 12], ecx
    mov     ecx, [r15 + r12 + 12]                       # type
    mov     [r15 + r9 + DECL_ARENA + 16], ecx
    mov     ecx, [r15 + r12 + 16]                       # ind_name
    mov     [r15 + r9 + DECL_ARENA + 28], ecx
    mov     ecx, [r15 + r12 + 20]                       # cidx
    mov     [r15 + r9 + DECL_ARENA + 32], ecx
    mov     ecx, [r15 + r12 + 24]                       # num_params
    mov     [r15 + r9 + DECL_ARENA + 36], ecx
    mov     ecx, [r15 + r12 + 28]                       # num_fields
    mov     [r15 + r9 + DECL_ARENA + 40], ecx
    mov     edi, eax
    call    env_insert
    test    eax, eax
    jz      .Lig_fail
    call    bump_cache_epoch
    inc     ebx
    jmp     .Lig_cloop

    # 3. Validate & register all Recursors
.Lig_recs:
    xor     ebx, ebx
.Lig_rloop:
    cmp     ebx, [rbp - 60]
    jae     .Lig_rec_rules_chk
    imul    r12d, ebx, 44
    add     r12d, [rbp - 56]                            # r12d = RecRec off

    # Soundness: rec.name must be <ind_name>.<str> where <ind_name> is in types[]
    # (rejects orphan-rec and extra-rec!).
    mov     eax, [r15 + r12]                            # rec.name
    shl     rax, 4
    cmp     dword ptr [r15 + rax + NAME_ARENA], 1       # Name.str?
    jne     .Lig_inv_ind
    mov     r13d, [r15 + rax + NAME_ARENA + 4]          # parent NameId
    xor     ecx, ecx
.Lig_rfind_ind:
    cmp     ecx, [rbp - 44]
    jae     .Lig_inv_ind
    imul    eax, ecx, 36
    add     eax, [rbp - 40]
    cmp     [r15 + rax], r13d                           # ind.name == rec.parent?
    je      .Lig_rfound_ind
    inc     ecx
    jmp     .Lig_rfind_ind
.Lig_rfound_ind:
    mov     r14d, eax                                   # r14d = owning IndRec off

    # Large-elimination soundness (rejects large-elim-param):
    # If rec has extra motive universe param (rec.lparams_len > ind.lparams_len)
    # and ind has >= 2 constructors, ind MUST be guaranteed non-Prop (bit 3 of flags)!
    mov     ecx, [r15 + r12 + 8]                        # rec.lparams_len
    cmp     ecx, [r15 + r14 + 8]                        # > ind.lparams_len?
    jbe     .Lig_le_ok
    cmp     dword ptr [r15 + r14 + 28], 2               # ind.num_ctors >= 2?
    jb      .Lig_le_ok
    mov     edi, r13d
    call    env_find
    test    eax, eax
    jz      .Lig_inv_ind
    shl     rax, 6
    test    dword ptr [r15 + rax + DECL_ARENA + 44], 8  # bit 3 = is_nonzero?
    jz      .Lig_inv_ind
.Lig_le_ok:

    # Check all level params in rec.type are declared
    mov     edi, [r15 + r12 + 12]
    mov     esi, [r15 + r12 + 4]
    mov     edx, [r15 + r12 + 8]
    call    expr_check_lparams
    test    eax, eax
    jz      .Lig_lvl_err

    mov     edi, [r15 + r12 + 12]                       # rec.type
    call    infer_type
    test    eax, eax
    jz      .Lig_fail
    mov     edi, eax
    call    ensure_sort
    cmp     eax, 0
    jl      .Lig_fail

    call    decl_alloc
    test    eax, eax
    jz      .Lig_fail
    mov     r9, rax
    shl     r9, 6
    mov     dword ptr [r15 + r9 + DECL_ARENA], DECL_REC
    mov     ecx, [r15 + r12]                            # name
    mov     [r15 + r9 + DECL_ARENA + 4],  ecx
    mov     ecx, [r15 + r12 + 4]                        # lparams_off
    mov     [r15 + r9 + DECL_ARENA + 8],  ecx
    mov     ecx, [r15 + r12 + 8]                        # lparams_len
    mov     [r15 + r9 + DECL_ARENA + 12], ecx
    mov     ecx, [r15 + r12 + 12]                       # type
    mov     [r15 + r9 + DECL_ARENA + 16], ecx
    mov     ecx, [r15 + r12 + 16]                       # num_params
    mov     [r15 + r9 + DECL_ARENA + 28], ecx
    mov     ecx, [r15 + r12 + 20]                       # num_indices
    mov     [r15 + r9 + DECL_ARENA + 32], ecx
    mov     ecx, [r15 + r12 + 24]                       # num_motives
    mov     [r15 + r9 + DECL_ARENA + 36], ecx
    mov     ecx, [r15 + r12 + 28]                       # num_minors
    mov     [r15 + r9 + DECL_ARENA + 40], ecx
    mov     ecx, [r15 + r12 + 32]                       # rules_off
    mov     [r15 + r9 + DECL_ARENA + 44], ecx
    mov     ecx, [r15 + r12 + 36]                       # num_rules
    mov     [r15 + r9 + DECL_ARENA + 48], ecx
    mov     ecx, [r15 + r12 + 40]                       # k_flag
    mov     [r15 + r9 + DECL_ARENA + 52], ecx
    mov     edi, eax
    call    env_insert
    test    eax, eax
    jz      .Lig_fail
    call    bump_cache_epoch
    inc     ebx
    jmp     .Lig_rloop

    # 4. Validate Recursor Rules (after all recs in block are in env):
    #    - Every Const in rule.rhs must exist in env (rejects nested-name-capture!)
    #    - Rule lambda arity & minor-premise head BVar check (rejects nat-rec-rules!)
.Lig_rec_rules_chk:
    xor     ebx, ebx
.Lig_rchk_loop:
    cmp     ebx, [rbp - 60]
    jae     .Lig_ok
    imul    r12d, ebx, 44
    add     r12d, [rbp - 56]                            # r12d = RecRec off
    mov     r13d, [r15 + r12 + 32]                      # rules_off
    mov     r14d, [r15 + r12 + 36]                      # num_rules
    xor     ecx, ecx
.Lig_rule_i:
    cmp     ecx, r14d
    jae     .Lig_rchk_next
    imul    eax, ecx, 12
    add     eax, r13d
    mov     edi, [r15 + rax + 8]                        # rule.rhs
    push    rcx
    push    rax
    call    expr_check_consts_exist
    pop     r8                                          # r8d = rule ptr off
    pop     rcx
    test    eax, eax
    jz      .Lig_inv_ind
    # Check minor-premise head BVar when num_motives == 1
    cmp     dword ptr [r15 + r12 + 24], 1               # num_motives == 1?
    jne     .Lig_rule_next
    # Peel leading Lams from rule.rhs
    mov     edx, [r15 + r8 + 8]                         # cur = rule.rhs
    xor     r9d, r9d                                    # nlam = 0
.Lig_peel_lam:
    mov     rax, rdx
    shl     rax, 4
    cmp     byte ptr [r15 + rax + EXPR_ARENA], EXPR_LAM
    jne     .Lig_peel_lam_done
    mov     edx, [r15 + rax + EXPR_ARENA + 12]
    inc     r9d
    jmp     .Lig_peel_lam
.Lig_peel_lam_done:
    # Expected nlam = num_params + num_motives + num_minors + rule.nfields
    mov     r10d, [r15 + r12 + 16]                      # num_params
    add     r10d, [r15 + r12 + 24]                      # + num_motives
    add     r10d, [r15 + r12 + 28]                      # + num_minors
    add     r10d, [r15 + r8 + 4]                        # + rule.nfields
    cmp     r9d, r10d
    jne     .Lig_inv_ind
    # Unwrap App head of body (edx)
.Lig_peel_app:
    mov     rax, rdx
    shl     rax, 4
    cmp     byte ptr [r15 + rax + EXPR_ARENA], EXPR_APP
    jne     .Lig_peel_app_done
    mov     edx, [r15 + rax + EXPR_ARENA + 4]
    jmp     .Lig_peel_app
.Lig_peel_app_done:
    cmp     byte ptr [r15 + rax + EXPR_ARENA], EXPR_BVAR
    jne     .Lig_rule_next
    mov     r9d, [r15 + rax + EXPR_ARENA + 4]           # head bvar idx
    # Look up ctor decl to get cidx
    push    rcx
    push    r8
    push    r9
    mov     edi, [r15 + r8]                             # rule.ctor_name
    call    env_find
    pop     r9
    pop     r8
    pop     rcx
    test    eax, eax
    jz      .Lig_rule_next
    shl     rax, 6
    mov     r10d, [r15 + rax + DECL_ARENA + 32]         # cidx
    mov     r11d, [r15 + r12 + 28]                      # num_minors
    cmp     r10d, r11d
    jae     .Lig_rule_next
    # Expected minor BVar idx = rule.nfields + (num_minors - 1 - cidx)
    sub     r11d, 1
    sub     r11d, r10d
    add     r11d, [r15 + r8 + 4]                        # + rule.nfields
    cmp     r9d, r11d
    jne     .Lig_inv_ind
.Lig_rule_next:
    inc     ecx
    jmp     .Lig_rule_i
.Lig_rchk_next:
    inc     ebx
    jmp     .Lig_rchk_loop

.Lig_ok:
    inc     dword ptr [rip + g_decl_checked]
    mov     eax, 1
    jmp     .Lig_ret
.Lig_lvl_err:
    mov     edi, 6                                      # ERR_LEVEL_MISMATCH
    xor     esi, esi
    xor     edx, edx
    call    set_error
    jmp     .Lig_fail
.Lig_inv_ind:
    mov     edi, 9                                      # ERR_INVALID_IND
    xor     esi, esi
    xor     edx, edx
    call    set_error
.Lig_fail:
    xor     eax, eax
.Lig_ret:
    add     rsp, 64
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    pop     rbp
    ret

# =============================================================================
# PARALLEL DECLARATION VERIFICATION (-j N > 1)
#   par_expr_decls_lt(edi=root, esi=max_decl) -> eax (1=ok, 0=err)
#   par_register_def / par_register_thm / par_register_opaque -> eax (1=ok, 0=err)
#   par_verify_decl(edi=decl_id) -> eax (1=ok, 0=err)
# =============================================================================

# par_spb_push(edi=val) -> eax (1=ok, 0=stack overflow)
par_spb_push:
    mov     ecx, [rip + g_sp_b]
    cmp     ecx, 0x3BFFFFF0
    jae     .Lpspb_oom
    mov     [r15 + rcx], edi
    add     ecx, 4
    mov     [rip + g_sp_b], ecx
    mov     eax, 1
    ret
.Lpspb_oom:
    mov     edi, 13                                     # ERR_STACK_OVERFLOW
    xor     esi, esi
    xor     edx, edx
    call    set_error
    xor     eax, eax
    ret

# par_expr_decls_lt(edi=root, esi=max_decl) -> eax (1=ok, 0=err)
# Iterative DAG-memoized check that every Const, Proj, LitNat (Nat), and
# LitStr (String) in root refers to a decl with 0 < env_find(name) < max_decl.
.globl par_expr_decls_lt
par_expr_decls_lt:
    test    edi, edi
    jnz     .Lped_start
    mov     eax, 1
    ret
.Lped_start:
    push    rbp
    mov     rbp, rsp
    push    rbx
    push    r12
    push    r13
    push    r14
    sub     rsp, 16                                     # [rbp-44]=nat_d, [rbp-48]=str_d

    mov     r12d, esi                                   # max_decl
    mov     r13d, [rip + g_sp_b]                        # sp_base
    mov     r14d, [rip + g_par_decl_epoch]
    inc     r14d
    test    r14d, r14d
    jnz     .Lped_ep_ok
    mov     r14d, 0xC0000001
.Lped_ep_ok:
    mov     [rip + g_par_decl_epoch], r14d
    mov     dword ptr [rbp - 44], -1                    # nat_d = -1
    mov     dword ptr [rbp - 48], -1                    # str_d = -1

    call    par_spb_push                                # edi = root
    test    eax, eax
    jz      .Lped_fail

.Lped_lp:
    mov     ecx, [rip + g_sp_b]
    cmp     ecx, r13d
    jbe     .Lped_ok
    sub     ecx, 4
    mov     [rip + g_sp_b], ecx
    mov     ebx, [r15 + rcx]                            # e
    test    ebx, ebx
    jz      .Lped_lp

    # DAG memoization in SUBST_CACHE (0x38000000) with epoch r14d & sentinel 0xFFFFFFFE
    mov     eax, ebx
    shr     eax, 16
    xor     eax, ebx
    and     eax, 0xFFFF
    shl     eax, 4
    cmp     [r15 + rax + SUBST_CACHE], r14d
    jne     .Lped_memo_miss
    cmp     [r15 + rax + SUBST_CACHE + 4], ebx
    jne     .Lped_memo_miss
    cmp     dword ptr [r15 + rax + SUBST_CACHE + 8], 0xFFFFFFFE
    je      .Lped_lp
.Lped_memo_miss:
    mov     [r15 + rax + SUBST_CACHE], r14d
    mov     [r15 + rax + SUBST_CACHE + 4], ebx
    mov     dword ptr [r15 + rax + SUBST_CACHE + 8], 0xFFFFFFFE
    mov     dword ptr [r15 + rax + SUBST_CACHE + 12], 1

    mov     r8, rbx
    shl     r8, 4
    movzx     eax, byte ptr [r15 + r8 + EXPR_ARENA]                # tag

    cmp     eax, EXPR_CONST
    je      .Lped_const
    cmp     eax, EXPR_APP
    je      .Lped_app
    cmp     eax, EXPR_LAM
    je      .Lped_binder
    cmp     eax, EXPR_FORALL
    je      .Lped_binder
    cmp     eax, EXPR_LET
    je      .Lped_let
    cmp     eax, EXPR_LIT_NAT
    je      .Lped_nat
    cmp     eax, EXPR_LIT_STR
    je      .Lped_str
    cmp     eax, EXPR_PROJ
    je      .Lped_proj
    cmp     eax, EXPR_MDATA
    je      .Lped_mdata
    jmp     .Lped_lp

.Lped_const:
    mov     ebx, [r15 + r8 + EXPR_ARENA + 4]            # name
    mov     edi, ebx
    call    env_find
    test    eax, eax
    jz      .Lped_unk
.Lped_const_chk:
    cmp     eax, r12d
    jae     .Lped_unk
    jmp     .Lped_lp

.Lped_app:
    mov     edi, [r15 + r8 + EXPR_ARENA + 8]            # arg
    call    par_spb_push
    test    eax, eax
    jz      .Lped_fail
    mov     r8, rbx
    shl     r8, 4
    mov     edi, [r15 + r8 + EXPR_ARENA + 4]            # fn
    call    par_spb_push
    test    eax, eax
    jz      .Lped_fail
    jmp     .Lped_lp

.Lped_binder:
    mov     edi, [r15 + r8 + EXPR_ARENA + 12]           # body
    call    par_spb_push
    test    eax, eax
    jz      .Lped_fail
    mov     r8, rbx
    shl     r8, 4
    mov     edi, [r15 + r8 + EXPR_ARENA + 8]            # dom
    call    par_spb_push
    test    eax, eax
    jz      .Lped_fail
    jmp     .Lped_lp

.Lped_let:
    mov     rdi, [rip + g_expr_cold]
    mov     edi, [rdi + r8]                             # body
    call    par_spb_push
    test    eax, eax
    jz      .Lped_fail
    mov     r8, rbx
    shl     r8, 4
    mov     edi, [r15 + r8 + EXPR_ARENA + 12]           # val
    call    par_spb_push
    test    eax, eax
    jz      .Lped_fail
    mov     r8, rbx
    shl     r8, 4
    mov     edi, [r15 + r8 + EXPR_ARENA + 8]            # ty
    call    par_spb_push
    test    eax, eax
    jz      .Lped_fail
    jmp     .Lped_lp

.Lped_nat:
    mov     eax, [rbp - 44]
    cmp     eax, -1
    jne     .Lped_nat_chk
    mov     edi, [rip + g_name_Nat]
    call    env_find
    mov     [rbp - 44], eax
.Lped_nat_chk:
    test    eax, eax
    jz      .Lped_unk
    cmp     eax, r12d
    jae     .Lped_unk
    jmp     .Lped_lp

.Lped_str:
    mov     eax, [rbp - 48]
    cmp     eax, -1
    jne     .Lped_str_chk
    mov     edi, [rip + g_name_String]
    call    env_find
    mov     [rbp - 48], eax
.Lped_str_chk:
    test    eax, eax
    jz      .Lped_unk
    cmp     eax, r12d
    jae     .Lped_unk
    jmp     .Lped_lp

.Lped_proj:
    mov     edi, [r15 + r8 + EXPR_ARENA + 4]            # struct_name
    push    rbx
    mov     ebx, edi
    call    env_find
    test    eax, eax
    jz      .Lped_proj_unk
    cmp     eax, r12d
    jae     .Lped_proj_unk
    pop     rbx
    mov     r8, rbx
    shl     r8, 4
    mov     edi, [r15 + r8 + EXPR_ARENA + 12]           # struct_expr
    call    par_spb_push
    test    eax, eax
    jz      .Lped_fail
    jmp     .Lped_lp
.Lped_proj_unk:
    pop     rax                                         # discard saved rbx (ebx has name)
    jmp     .Lped_unk

.Lped_mdata:
    mov     edi, [r15 + r8 + EXPR_ARENA + 4]            # inner
    call    par_spb_push
    test    eax, eax
    jz      .Lped_fail
    jmp     .Lped_lp

.Lped_unk:
    mov     edi, 2                                      # ERR_UNKNOWN_CONST
    mov     esi, ebx
    mov     edx, r12d
    call    set_error
.Lped_fail:
    mov     [rip + g_sp_b], r13d
    xor     eax, eax
    jmp     .Lped_ret
.Lped_ok:
    mov     [rip + g_sp_b], r13d
    mov     eax, 1
.Lped_ret:
    add     rsp, 16
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    pop     rbp
    ret

# par_register_def/thm/opaque(edi=name, esi=lp_off, edx=lp_len, ecx=type, r8d=val, r9d=hints) -> eax (1/0)
.globl par_register_def
.globl par_register_thm
.globl par_register_opaque
par_register_def:
    mov     eax, DECL_DEF
    jmp     par_register_common
par_register_thm:
    mov     eax, DECL_THM
    xor     r9d, r9d
    jmp     par_register_common
par_register_opaque:
    mov     eax, DECL_OPAQUE
    xor     r9d, r9d
par_register_common:
    push    rbp
    mov     rbp, rsp
    push    rbx
    push    r12
    push    r13
    push    r14
    sub     rsp, 32
    mov     [rbp - 40], eax                             # kind
    mov     [rbp - 44], edi                             # name
    mov     [rbp - 48], esi                             # lp_off
    mov     [rbp - 52], edx                             # lp_len
    mov     r12d, ecx                                   # type
    mov     r13d, r8d                                   # val
    mov     r14d, r9d                                   # hints

    # 1. Duplicate declaration check
    call    env_find                                    # edi = name
    test    eax, eax
    jnz     .Lprc_dup

    # 2. Non-null type/val & closedness check (loose_bvar_range == 0)
    test    r12d, r12d
    jz      .Lprc_malformed
    test    r13d, r13d
    jz      .Lprc_malformed
    mov     rax, r12
    shl     rax, 4
    cmp     byte ptr [r15 + rax + EXPR_ARENA + 2], 0
    jne     .Lprc_loose
    mov     rax, r13
    shl     rax, 4
    cmp     byte ptr [r15 + rax + EXPR_ARENA + 2], 0
    jne     .Lprc_loose

    # 3. Level-parameter uniqueness check
    mov     ecx, [rbp - 52]                             # lp_len
    cmp     ecx, 1
    jbe     .Lprc_lp_uniq_ok
    mov     r8d, [rbp - 48]                             # lp_off
    xor     ebx, ebx                                    # i = 0
.Lprc_lpu_i:
    cmp     ebx, ecx
    jae     .Lprc_lp_uniq_ok
    lea     r9d, [r8d + ebx * 4]
    mov     r10d, [r15 + r9]                            # lp[i]
    lea     edx, [ebx + 1]                              # j = i + 1
.Lprc_lpu_j:
    cmp     edx, ecx
    jae     .Lprc_lpu_inext
    lea     r11d, [r8d + edx * 4]
    cmp     [r15 + r11], r10d
    je      .Lprc_lvl_err
    inc     edx
    jmp     .Lprc_lpu_j
.Lprc_lpu_inext:
    inc     ebx
    jmp     .Lprc_lpu_i
.Lprc_lp_uniq_ok:

    # 4. Level-parameter scope check is deferred to parallel Phase 2 (par_verify_decl)

    # 5. For Def (kind == 2), enforce strict declaration-order acyclicity BEFORE
    #    env_insert so no Phase-1 inductive can ever unfold a circular/forward Def.
    cmp     dword ptr [rbp - 40], DECL_DEF
    jne     .Lprc_alloc
    mov     edi, r12d
    mov     esi, [rip + g_decl_cnt]
    call    par_expr_decls_lt
    test    eax, eax
    jz      .Lprc_fail
    mov     edi, r13d
    mov     esi, [rip + g_decl_cnt]
    call    par_expr_decls_lt
    test    eax, eax
    jz      .Lprc_fail

.Lprc_alloc:
    call    decl_alloc
    test    eax, eax
    jz      .Lprc_fail
    mov     ebx, eax                                    # decl_id
    mov     r9, rbx
    shl     r9, 6
    mov     ecx, [rbp - 40]
    mov     [r15 + r9 + DECL_ARENA],      ecx           # kind
    mov     ecx, [rbp - 44]
    mov     [r15 + r9 + DECL_ARENA + 4],  ecx           # name
    mov     ecx, [rbp - 48]
    mov     [r15 + r9 + DECL_ARENA + 8],  ecx           # lp_off
    mov     ecx, [rbp - 52]
    mov     [r15 + r9 + DECL_ARENA + 12], ecx           # lp_len
    mov     [r15 + r9 + DECL_ARENA + 16], r12d          # type
    mov     [r15 + r9 + DECL_ARENA + 20], r13d          # val
    mov     [r15 + r9 + DECL_ARENA + 24], r14d          # hints

    mov     edi, ebx
    call    env_insert
    test    eax, eax
    jz      .Lprc_fail

    inc     dword ptr [rip + g_decl_checked]

    # Enqueue decl_id into shared work queue g_par_shm
    mov     rax, [rip + g_par_shm]
    mov     ecx, [rax + 8]                              # total_work
    mov     [rax + 16 + rcx * 4], ebx
    inc     ecx
    mov     [rax + 8], ecx

    mov     eax, 1
    jmp     .Lprc_ret

.Lprc_dup:
    mov     edi, 8                                      # ERR_DUPLICATE_DECL
    mov     esi, [rbp - 44]
    xor     edx, edx
    call    set_error
    jmp     .Lprc_fail
.Lprc_malformed:
    mov     edi, 12                                     # ERR_MALFORMED_INPUT
    mov     esi, [rbp - 44]
    xor     edx, edx
    call    set_error
    jmp     .Lprc_fail
.Lprc_loose:
    mov     edi, 7                                      # ERR_LOOSE_BVAR
    mov     esi, [rbp - 44]
    xor     edx, edx
    call    set_error
    jmp     .Lprc_fail
.Lprc_lvl_err:
    mov     edi, 6                                      # ERR_LEVEL_MISMATCH
    mov     esi, [rbp - 44]
    xor     edx, edx
    call    set_error
.Lprc_fail:
    xor     eax, eax
.Lprc_ret:
    add     rsp, 32
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    pop     rbp
    ret

# par_verify_decl(edi=decl_id, esi=skip_decls_lt) -> eax (1=ok, 0=err)
# Verifies a deferred Def/Thm/Opaque registered at decl_id in Phase 1.
.globl par_verify_decl
par_verify_decl:
    push    rbp
    mov     rbp, rsp
    push    rbx
    push    r12
    push    r13
    push    r14

    mov     ebx, edi                                    # decl_id
    test    ebx, ebx
    jz      .Lpvd_bad_id
    cmp     ebx, [rip + g_decl_cnt]
    jae     .Lpvd_bad_id

    mov     rax, rbx
    shl     rax, 6
    mov     r14d, [r15 + rax + DECL_ARENA]              # kind
    mov     r12d, [r15 + rax + DECL_ARENA + 16]         # type
    mov     r13d, [r15 + rax + DECL_ARENA + 20]         # val

    # For Thm (3) and Opaque (4), verify strict declaration-order acyclicity
    # (Def (2) was already verified in Phase 1; skip if bit 1 of esi is set).
    push    rsi                                         # save skip_flags (bit 0=skip_lparams, bit 1=skip_decls_lt)
    sub     rsp, 8                                      # 16B align
    cmp     r14d, DECL_DEF
    je      .Lpvd_chk_ty
    test    esi, 2
    jnz     .Lpvd_chk_ty
    mov     edi, r12d
    mov     esi, ebx
    call    par_expr_decls_lt
    test    eax, eax
    jz      .Lpvd_fail_stk
    mov     edi, r13d
    mov     esi, ebx
    call    par_expr_decls_lt
    test    eax, eax
    jz      .Lpvd_fail_stk

.Lpvd_chk_ty:
    add     rsp, 8
    pop     rsi                                         # restore skip_flags
    # Deferred level-parameter scope check (skip if pre-verified in Phase 1: bit 0 of esi)
    test    esi, 1
    jnz     .Lpvd_chk_pair
    mov     rax, rbx
    shl     rax, 6
    mov     esi, [r15 + rax + DECL_ARENA + 8]           # lp_off
    mov     edx, [r15 + rax + DECL_ARENA + 12]          # lp_len
    mov     edi, r12d                                   # type
    call    expr_check_lparams
    test    eax, eax
    jz      .Lpvd_lvl_err
    mov     rax, rbx
    shl     rax, 6
    mov     esi, [r15 + rax + DECL_ARENA + 8]           # lp_off
    mov     edx, [r15 + rax + DECL_ARENA + 12]          # lp_len
    mov     edi, r13d                                   # val
    call    expr_check_lparams
    test    eax, eax
    jz      .Lpvd_lvl_err

.Lpvd_chk_pair:
    # Bidirectional fused (Lam, ForallE) declaration verification
    mov     ebx, [rip + g_expr_cnt]                     # expr_cnt before this decl
    mov     edi, r13d                                   # val
    mov     esi, r12d                                   # type
    xor     edx, edx
    cmp     r14d, DECL_THM
    sete    dl                                          # require_prop = (kind == DECL_THM)
    call    chk_verify_decl_pair
    test    eax, eax
    jz      .Lpvd_fail

    # Lazy O(1)-invalidation expr + aux reclaim to bound COW RSS while keeping
    # persistent WHNF/DefEq/Infer caches hot across Phase 2.
    mov     ecx, [rip + g_par_base_expr_cnt]
    test    ecx, ecx
    jz      .Lpvd_ok
    mov     eax, [rip + g_expr_cnt]
    cmp     eax, 46000000
    ja      .Lpvd_reclaim
    lea     edx, [ecx + 8192]
    cmp     dword ptr [rip + g_trans_app_mask], 0xFFFF
    jbe     .Lpvd_chk_thresh
    # Heavy mode active: keep WHNF_CONST_CACHE + L2 warm ONLY during streaks of heavy decls!
    # A heavy decl (delta >= 8192) refreshes grace = 4; after 4 small decls, reclaim immediately
    # so isolated heavy Mathlib decls never poison subsequent normal decls!
    mov     esi, eax
    sub     esi, ebx
    cmp     esi, 2048
    jb      .Lpvd_dec_grace
    mov     dword ptr [rip + pvd_heavy_grace], 6
    jmp     .Lpvd_use_heavy
.Lpvd_dec_grace:
    mov     esi, [rip + pvd_heavy_grace]
    test    esi, esi
    jz      .Lpvd_chk_thresh
    dec     esi
    mov     [rip + pvd_heavy_grace], esi
.Lpvd_use_heavy:
    lea     edx, [ecx + 2097152]                        # heavy rfl decls (>32K Apps): keep WHNF_CONST_CACHE + L2 warm!
.Lpvd_chk_thresh:
    cmp     eax, edx
    ja      .Lpvd_reclaim
    mov     eax, [rip + g_aux_ptr]
    cmp     eax, 0x5B000000
    ja      .Lpvd_reclaim
    mov     edx, [rip + g_par_base_aux_ptr]
    add     edx, 0x01000000
    cmp     eax, edx
    jbe     .Lpvd_ok
.Lpvd_reclaim:
    mov     dword ptr [rip + pvd_heavy_grace], 0
    mov     edi, ecx
    call    expr_reclaim_fast
    mov     eax, [rip + g_par_base_aux_ptr]
    test    eax, eax
    jz      .Lpvd_ok
    cmp     eax, [rip + g_aux_ptr]
    je      .Lpvd_ok
    mov     [rip + g_aux_ptr], eax
    inc     dword ptr [rip + g_trans_epoch]

.Lpvd_ok:
    mov     eax, 1
    jmp     .Lpvd_ret
.Lpvd_bad_id:
    mov     edi, 12
    mov     esi, 295
    mov     edx, ebx
    call    set_error
    jmp     .Lpvd_fail
.Lpvd_lvl_err:
    mov     edi, 6                                      # ERR_LEVEL_MISMATCH
    mov     esi, ebx
    xor     edx, edx
    call    set_error
    jmp     .Lpvd_fail
.Lpvd_fail_stk:
    add     rsp, 16
.Lpvd_fail:
    xor     eax, eax
.Lpvd_ret:
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    pop     rbp
    ret

# =============================================================================
# inst_eq_closed(edi=e, rsi=args_ptr, edx=n, ecx=depth, r8d=target) -> eax (0/1)
# Zero-allocation structural equality check: instantiate_rev(e, args[0..n-1], depth) == target.
# Preserves rsi, rdx, rcx across recursive calls. Bounded by 128-step budget.
# =============================================================================
.section .bss
.align 4
g_ieq_budget: .long 0
.section .text

inst_eq_closed:
    mov     dword ptr [rip + g_ieq_budget], 128
inst_eq_closed_rec:
    mov     r9d, edi
    shl     r9, 4
    movzx   eax, byte ptr [r15 + r9 + EXPR_ARENA + 2]
    cmp     eax, 255
    jne     .Lieq_lbr_ok
    mov     rax, [rip + g_expr_cold]
    mov     eax, [rax + r9 + 12]
.Lieq_lbr_ok:
    cmp     eax, ecx
    jbe     .Lieq_eq_direct
    movzx     eax, byte ptr [r15 + r9 + EXPR_ARENA]
    test    eax, eax
    jz      .Lieq_bvar

    dec     dword ptr [rip + g_ieq_budget]
    jle     .Lieq_no
    mov     r10d, r8d
    shl     r10, 4
    cmp     byte ptr [r15 + r10 + EXPR_ARENA], al
    jne     .Lieq_no
    cmp     eax, EXPR_APP
    je      .Lieq_app
    cmp     eax, EXPR_LAM
    je      .Lieq_bind
    cmp     eax, EXPR_FORALL
    je      .Lieq_bind
    cmp     eax, EXPR_LET
    je      .Lieq_let
    cmp     eax, EXPR_PROJ
    je      .Lieq_proj
    cmp     eax, EXPR_MDATA
    je      .Lieq_mdata
.Lieq_eq_direct:
    xor     eax, eax
    cmp     edi, r8d
    sete    al
    ret
.Lieq_no:
    xor     eax, eax
    ret

.Lieq_bvar:
    mov     r10d, [r15 + r9 + EXPR_ARENA + 4]
    cmp     r10d, ecx
    jb      .Lieq_eq_direct
    sub     r10d, ecx
    cmp     r10d, edx
    jae     .Lieq_bvar_shift
    mov     r11d, edx
    dec     r11d
    sub     r11d, r10d
    xor     eax, eax
    cmp     [rsi + r11 * 4], r8d
    sete    al
    ret
.Lieq_bvar_shift:
    add     r10d, ecx
    sub     r10d, edx
    mov     r11d, r8d
    shl     r11, 4
    cmp     byte ptr [r15 + r11 + EXPR_ARENA], EXPR_BVAR
    jne     .Lieq_no
    xor     eax, eax
    cmp     [r15 + r11 + EXPR_ARENA + 4], r10d
    sete    al
    ret

.Lieq_app:
    push    r9
    push    r10
    sub     rsp, 8
    mov     edi, [r15 + r9 + EXPR_ARENA + 4]
    mov     r8d, [r15 + r10 + EXPR_ARENA + 4]
    call    inst_eq_closed_rec
    add     rsp, 8
    pop     r10
    pop     r9
    test    eax, eax
    jz      .Lieq_no
    mov     edi, [r15 + r9 + EXPR_ARENA + 8]
    mov     r8d, [r15 + r10 + EXPR_ARENA + 8]
    jmp     inst_eq_closed_rec

.Lieq_bind:
    push    r9
    push    r10
    sub     rsp, 8
    mov     edi, [r15 + r9 + EXPR_ARENA + 8]
    mov     r8d, [r15 + r10 + EXPR_ARENA + 8]
    call    inst_eq_closed_rec
    add     rsp, 8
    pop     r10
    pop     r9
    test    eax, eax
    jz      .Lieq_no
    sub     rsp, 8
    inc     ecx
    mov     edi, [r15 + r9 + EXPR_ARENA + 12]
    mov     r8d, [r15 + r10 + EXPR_ARENA + 12]
    call    inst_eq_closed_rec
    dec     ecx
    add     rsp, 8
    ret

.Lieq_let:
    push    r9
    push    r10
    sub     rsp, 8
    mov     edi, [r15 + r9 + EXPR_ARENA + 8]
    mov     r8d, [r15 + r10 + EXPR_ARENA + 8]
    call    inst_eq_closed_rec
    test    eax, eax
    jz      .Lieq_let_no
    mov     r9,  [rsp + 16]
    mov     r10, [rsp + 8]
    mov     edi, [r15 + r9 + EXPR_ARENA + 12]
    mov     r8d, [r15 + r10 + EXPR_ARENA + 12]
    call    inst_eq_closed_rec
    test    eax, eax
    jz      .Lieq_let_no
    mov     r9,  [rsp + 16]
    mov     r10, [rsp + 8]
    inc     ecx
    mov     rax, [rip + g_expr_cold]
    mov     edi, [rax + r9]
    mov     r8d, [rax + r10]
    call    inst_eq_closed_rec
    dec     ecx
    add     rsp, 8
    pop     r10
    pop     r9
    ret
.Lieq_let_no:
    add     rsp, 8
    pop     r10
    pop     r9
    xor     eax, eax
    ret

.Lieq_proj:
    mov     eax, [r15 + r9 + EXPR_ARENA + 4]
    cmp     eax, [r15 + r10 + EXPR_ARENA + 4]
    jne     .Lieq_no
    mov     eax, [r15 + r9 + EXPR_ARENA + 8]
    cmp     eax, [r15 + r10 + EXPR_ARENA + 8]
    jne     .Lieq_no
    mov     edi, [r15 + r9 + EXPR_ARENA + 12]
    mov     r8d, [r15 + r10 + EXPR_ARENA + 12]
    jmp     inst_eq_closed_rec

.Lieq_mdata:
    mov     edi, [r15 + r9 + EXPR_ARENA + 4]
    mov     r8d, [r15 + r10 + EXPR_ARENA + 4]
    jmp     inst_eq_closed_rec

.section .bss
.align 4
pvd_heavy_grace:    .long 0
