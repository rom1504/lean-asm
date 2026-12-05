.intel_syntax noprefix

# =============================================================================
# 03_checker.s — Environment Hash Table, infer_type (with cache & lctx),
#                Declaration Checkers (Axiom, Def, Thm, Opaque, Quot, Inductive)
# =============================================================================

.equ EXPR_ARENA,        0x06800000
.equ DECL_ARENA,        0x32800000
.equ ENV_HT,            0x34800000
.equ INFER_CACHE,       0x36000000
.equ INFER_CACHE_MASK,  0xFFFFE     # 1,048,575 entries * 16B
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

env_ht_grow:
    push    rbx
    push    r12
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
    inc     edx
    jmp     .Lehg2_reins
.Lehg2_done:
    pop     r12
    pop     rbx
    ret

# env_find(edi=name) -> eax (DeclId, 0 if not found)
.globl env_find
env_find:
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
    shl     r8, 5
    cmp     dword ptr [r15 + r8 + EXPR_ARENA], EXPR_SORT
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
infer_type:
    push    rbp
    mov     rbp, rsp
    push    rbx
    push    r12
    push    r13
    push    r14
    sub     rsp, 48
    mov     r12d, edi                                   # e

    # InferType cache lookup (keyed by (lctx_gen, e, cache_epoch))
    mov     eax, r12d
    imul    eax, eax, 0x9E3779B9
    xor     eax, [rip + g_lctx_gen]
    and     eax, INFER_CACHE_MASK
    shl     eax, 4
    mov     ecx, [rip + g_lctx_gen]
    cmp     [r15 + rax + INFER_CACHE], ecx
    jne     .Lit_miss
    cmp     [r15 + rax + INFER_CACHE + 4], r12d
    jne     .Lit_miss
    mov     edx, [rip + g_cache_epoch]
    cmp     [r15 + rax + INFER_CACHE + 12], edx
    jne     .Lit_miss
    mov     eax, [r15 + rax + INFER_CACHE + 8]
    jmp     .Lit_ret_nocache

.Lit_miss:
    mov     r8, r12
    shl     r8, 5
    mov     eax, [r15 + r8 + EXPR_ARENA]

    cmp     eax, EXPR_BVAR
    je      .Lit_bvar
    cmp     eax, EXPR_FVAR
    je      .Lit_fvar
    cmp     eax, EXPR_SORT
    je      .Lit_sort
    cmp     eax, EXPR_CONST
    je      .Lit_const
    cmp     eax, EXPR_APP
    je      .Lit_app
    cmp     eax, EXPR_LAM
    je      .Lit_lam
    cmp     eax, EXPR_FORALL
    je      .Lit_forall
    cmp     eax, EXPR_LET
    je      .Lit_let
    cmp     eax, EXPR_LIT_NAT
    je      .Lit_nat
    cmp     eax, EXPR_LIT_STR
    je      .Lit_str
    cmp     eax, EXPR_PROJ
    je      .Lit_proj
    cmp     eax, EXPR_MDATA
    je      .Lit_mdata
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
    mov     ebx, [r15 + r8 + EXPR_ARENA + 4]            # fn
    mov     r13d, [r15 + r8 + EXPR_ARENA + 8]           # arg
    mov     edi, ebx
    call    infer_type
    test    eax, eax
    jz      .Lit_ret_nocache
    mov     edi, eax
    call    whnf
    mov     r14d, eax                                   # fn_ty_w
    mov     r9, r14
    shl     r9, 5
    cmp     dword ptr [r15 + r9 + EXPR_ARENA], EXPR_FORALL
    jne     .Lit_not_fn
    mov     edi, r13d
    call    infer_type
    test    eax, eax
    jz      .Lit_ret_nocache
    mov     r9, r14
    shl     r9, 5
    mov     edi, eax                                    # arg_ty
    mov     esi, [r15 + r9 + EXPR_ARENA + 8]            # dom
    call    is_def_eq
    test    eax, eax
    jz      .Lit_type_mismatch
    mov     r9, r14
    shl     r9, 5
    mov     edi, [r15 + r9 + EXPR_ARENA + 12]           # body
    mov     esi, r13d                                   # arg
    call    expr_instantiate1
    jmp     .Lit_store_cache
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
    # Lam(name=a, dom=b, body=c, binfo=d)
    mov     ebx, [r15 + r8 + EXPR_ARENA + 8]            # dom
    mov     edi, ebx
    call    infer_type
    test    eax, eax
    jz      .Lit_ret_nocache
    mov     edi, eax
    call    ensure_sort
    cmp     eax, 0
    jl      .Lit_fail0
    mov     r8, r12
    shl     r8, 5
    mov     edi, [r15 + r8 + EXPR_ARENA + 4]            # name
    mov     esi, ebx                                    # dom
    xor     edx, edx
    mov     ecx, [r15 + r8 + EXPR_ARENA + 16]           # binfo
    call    lctx_push
    test    eax, eax
    jz      .Lit_ret_nocache
    mov     r13d, eax                                   # fvar_id
    mov     edi, eax
    call    expr_mk_fvar
    mov     r8, r12
    shl     r8, 5
    mov     edi, [r15 + r8 + EXPR_ARENA + 12]           # body
    mov     esi, eax
    call    expr_instantiate1
    mov     edi, eax
    call    infer_type
    mov     r14d, eax                                   # body_ty
    call    lctx_pop
    test    r14d, r14d
    jz      .Lit_fail0
    mov     edi, r14d
    mov     esi, r13d
    call    expr_abstract1
    mov     r8, r12
    shl     r8, 5
    mov     edi, [r15 + r8 + EXPR_ARENA + 4]            # name
    mov     esi, ebx                                    # dom
    mov     edx, eax                                    # body_ty_abs
    mov     ecx, [r15 + r8 + EXPR_ARENA + 16]           # binfo
    call    expr_mk_forall
    jmp     .Lit_store_cache

.Lit_forall:
    # Forall(name=a, dom=b, body=c, binfo=d)
    mov     ebx, [r15 + r8 + EXPR_ARENA + 8]            # dom
    mov     edi, ebx
    call    infer_type
    test    eax, eax
    jz      .Lit_ret_nocache
    mov     edi, eax
    call    ensure_sort
    cmp     eax, 0
    jl      .Lit_fail0
    mov     [rbp - 40], eax                             # u1
    mov     r8, r12
    shl     r8, 5
    mov     edi, [r15 + r8 + EXPR_ARENA + 4]            # name
    mov     esi, ebx                                    # dom
    xor     edx, edx
    mov     ecx, [r15 + r8 + EXPR_ARENA + 16]           # binfo
    call    lctx_push
    test    eax, eax
    jz      .Lit_ret_nocache
    mov     edi, eax
    call    expr_mk_fvar
    mov     r8, r12
    shl     r8, 5
    mov     edi, [r15 + r8 + EXPR_ARENA + 12]           # body
    mov     esi, eax
    call    expr_instantiate1
    mov     edi, eax
    call    infer_type
    mov     r14d, eax                                   # body_ty
    test    r14d, r14d
    jz      .Lit_fa_pop_fail
    mov     edi, r14d
    call    ensure_sort
    mov     r14d, eax                                   # u2
    call    lctx_pop
    cmp     r14d, 0
    jl      .Lit_fail0
    mov     edi, [rbp - 40]                             # u1
    mov     esi, r14d                                   # u2
    call    level_mk_imax
    mov     edi, eax
    call    expr_mk_sort
    jmp     .Lit_store_cache
.Lit_fa_pop_fail:
    call    lctx_pop
    jmp     .Lit_fail0

.Lit_let:
    # Let(name=a, ty=b, val=c, body=d)
    mov     ebx, [r15 + r8 + EXPR_ARENA + 8]            # ty
    mov     r13d, [r15 + r8 + EXPR_ARENA + 12]          # val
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
    call    is_def_eq
    test    eax, eax
    jz      .Lit_type_mismatch
    mov     r8, r12
    shl     r8, 5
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
    shl     r8, 5
    mov     edi, [r15 + r8 + EXPR_ARENA + 16]           # body
    mov     esi, eax
    call    expr_instantiate1
    mov     edi, eax
    call    infer_type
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
    call    infer_type
    jmp     .Lit_store_cache

.Lit_proj:
    # Proj(sname=a, idx=b, struct_e=c) — enforces Proj-from-Prop soundness (ERR 10)!
    mov     ebx, [r15 + r8 + EXPR_ARENA + 4]            # sname
    mov     r13d, [r15 + r8 + EXPR_ARENA + 8]           # idx
    mov     r14d, [r15 + r8 + EXPR_ARENA + 12]          # struct_e
    mov     edi, r14d
    call    infer_type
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
    shl     r8, 5
    cmp     dword ptr [r15 + r8 + EXPR_ARENA], EXPR_CONST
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
    shl     r8, 5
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
    shl     r8, 5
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
    shl     r8, 5
    cmp     dword ptr [r15 + r8 + EXPR_ARENA], EXPR_FORALL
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
    shl     r8, 5
    cmp     dword ptr [r15 + r8 + EXPR_ARENA], EXPR_FORALL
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
    shl     r8, 5
    cmp     dword ptr [r15 + r8 + EXPR_ARENA], EXPR_FORALL
    jne     .Lit_proj_err0
    mov     r14d, [r15 + r8 + EXPR_ARENA + 8]           # field_ty

    # SOUNDNESS CHECK: if struct's type is in Prop, field_ty MUST also be in Prop!
    mov     edi, [rbp - 40]                             # s_ty_w
    call    infer_type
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
    call    infer_type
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
    mov     ecx, r12d
    imul    ecx, ecx, 0x9E3779B9
    xor     ecx, [rip + g_lctx_gen]
    and     ecx, INFER_CACHE_MASK
    shl     ecx, 4
    mov     edx, [rip + g_lctx_gen]
    mov     r8d, [rip + g_cache_epoch]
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
    call    bump_cache_epoch
    inc     dword ptr [rip + g_decl_checked]
    mov     eax, 1
    jmp     .Lchk_done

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

    mov     edi, r12d
    call    infer_type
    test    eax, eax
    jz      .Ldef_fail
    mov     edi, eax
    call    ensure_sort
    cmp     eax, 0
    jl      .Ldef_fail

    mov     edi, r13d
    call    infer_type
    test    eax, eax
    jz      .Ldef_fail
    mov     edi, eax
    mov     esi, r12d
    call    is_def_eq
    test    eax, eax
    jz      .Ldef_tm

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
    call    bump_cache_epoch
    inc     dword ptr [rip + g_decl_checked]
    mov     eax, 1
    jmp     .Ldef_ret
.Ldef_tm:
    mov     edi, 3
    mov     esi, [rbp - 40]
    mov     edx, r12d
    call    set_error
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

    mov     edi, r12d
    call    infer_type
    test    eax, eax
    jz      .Ldef_fail
    mov     edi, eax
    call    ensure_sort
    cmp     eax, 0
    jl      .Ldef_fail
    mov     edi, eax
    call    level_is_zero
    test    eax, eax
    jz      .Ldef_tm                                    # theorem type must be Prop

    mov     edi, r13d
    call    infer_type
    test    eax, eax
    jz      .Ldef_fail
    mov     edi, eax
    mov     esi, r12d
    call    is_def_eq
    test    eax, eax
    jz      .Ldef_tm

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
    call    bump_cache_epoch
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

    mov     edi, r12d
    call    infer_type
    test    eax, eax
    jz      .Ldef_fail
    mov     edi, eax
    call    ensure_sort
    cmp     eax, 0
    jl      .Ldef_fail

    mov     edi, r13d
    call    infer_type
    test    eax, eax
    jz      .Ldef_fail
    mov     edi, eax
    mov     esi, r12d
    call    is_def_eq
    test    eax, eax
    jz      .Ldef_tm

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
    call    bump_cache_epoch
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

.Lchk_fail:
    xor     eax, eax
.Lchk_done:
    pop     r14
    pop     r13
    pop     r12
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
    shl     r8, 5
    cmp     dword ptr [r15 + r8 + EXPR_ARENA], EXPR_FORALL
    jne     .Lig_inv_ind
    mov     r13d, [r15 + r8 + EXPR_ARENA + 12]          # body
    dec     r14d
    jmp     .Lig_peel
.Lig_peel_done:
    mov     edi, r13d
    call    ensure_sort
    cmp     eax, 0
    jl      .Lig_inv_ind
    mov     edi, eax
    call    level_is_zero
    mov     r14d, eax                                   # is_prop (0/1)

    # Build flags: bit 0=is_rec, bit 1=is_prop, bit 2=is_struct
    mov     ecx, [r15 + r12 + 32]                       # is_rec
    and     ecx, 1
    shl     r14d, 1
    or      ecx, r14d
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
    jae     .Lig_ok
    imul    r12d, ebx, 44
    add     r12d, [rbp - 56]                            # r12d = RecRec off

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

.Lig_ok:
    inc     dword ptr [rip + g_decl_checked]
    mov     eax, 1
    jmp     .Lig_ret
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
