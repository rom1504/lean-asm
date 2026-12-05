.intel_syntax noprefix

# =============================================================================
# 02_reduce.s — Iterative WHNF (beta, zeta, delta, iota, Nat.*, Proj, Quot),
#               Definitional Equality (lazy delta, proof irrel, eta, K-rule)
# =============================================================================

.equ EXPR_ARENA,        0x06800000
.equ DECL_ARENA,        0x32800000
.equ WHNF_CACHE,        0x35000000
.equ DEFEQ_CACHE,       0x37000000
.equ LCTX_ARENA,        0x39000000
.equ WORK_STACK_A_MAX,  0x3AFFFFF0

.equ WHNF_SET_MASK,     0x7FFFE     # 524,287 sets * 2 ways * 16B
.equ DEFEQ_SET_MASK,    0x7FFFE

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

# -----------------------------------------------------------------------------
# Helper: get_app_head_args(edi=e, rsi=out_args_ptr_64, edx=max_args)
#   -> eax = head ExprId, edx = nargs (args stored left-to-right in out_args[0..nargs-1])
# -----------------------------------------------------------------------------
.globl get_app_head_args
get_app_head_args:
    xor     ecx, ecx                    # count
    mov     eax, edi
.Lgaha_walk:
    mov     r8, rax
    shl     r8, 5
    mov     r9d, [r15 + r8 + EXPR_ARENA]
    cmp     r9d, EXPR_MDATA
    je      .Lgaha_mdata
    cmp     r9d, EXPR_APP
    jne     .Lgaha_rev
    cmp     ecx, edx
    jae     .Lgaha_rev
    mov     r10d, [r15 + r8 + EXPR_ARENA + 8]   # arg
    mov     [rsi + rcx * 4], r10d
    inc     ecx
    mov     eax, [r15 + r8 + EXPR_ARENA + 4]    # fn
    jmp     .Lgaha_walk
.Lgaha_mdata:
    mov     eax, [r15 + r8 + EXPR_ARENA + 4]
    jmp     .Lgaha_walk
.Lgaha_rev:
    # Reverse out_args[0..ecx-1] in place
    mov     edx, ecx
    cmp     ecx, 2
    jb      .Lgaha_done
    xor     r8d, r8d
    lea     r9d, [ecx - 1]
.Lgaha_swap:
    cmp     r8d, r9d
    jae     .Lgaha_done
    mov     r10d, [rsi + r8 * 4]
    mov     r11d, [rsi + r9 * 4]
    mov     [rsi + r8 * 4], r11d
    mov     [rsi + r9 * 4], r10d
    inc     r8d
    dec     r9d
    jmp     .Lgaha_swap
.Lgaha_done:
    ret

# -----------------------------------------------------------------------------
# Helper: expr_to_nat_lit(edi=e) -> eax (LitNat ExprId, or 0 if not a nat lit)
# Recognizes LitNat, Nat.zero, Nat.succ(n)
# -----------------------------------------------------------------------------
expr_to_nat_lit:
    push    rbx
    mov     ebx, edi
    call    whnf
    mov     r8, rax
    shl     r8, 5
    mov     ecx, [r15 + r8 + EXPR_ARENA]
    cmp     ecx, EXPR_LIT_NAT
    je      .Letn_ret
    cmp     ecx, EXPR_CONST
    je      .Letn_const
    cmp     ecx, EXPR_APP
    je      .Letn_app
    xor     eax, eax
    pop     rbx
    ret
.Letn_const:
    mov     edx, [r15 + r8 + EXPR_ARENA + 4]
    cmp     edx, [rip + g_name_Nat_zero]
    jne     .Letn_no
    xor     edi, edi
    xor     esi, esi
    call    expr_mk_lit_nat
    pop     rbx
    ret
.Letn_app:
    mov     edi, [r15 + r8 + EXPR_ARENA + 4]    # fn
    mov     r9, rdi
    shl     r9, 5
    cmp     dword ptr [r15 + r9 + EXPR_ARENA], EXPR_CONST
    jne     .Letn_no
    mov     edx, [r15 + r9 + EXPR_ARENA + 4]
    cmp     edx, [rip + g_name_Nat_succ]
    jne     .Letn_no
    mov     edi, [r15 + r8 + EXPR_ARENA + 8]    # arg
    call    expr_to_nat_lit
    test    eax, eax
    jz      .Letn_no
    mov     edi, eax
    call    nat_succ
    pop     rbx
    ret
.Letn_no:
    xor     eax, eax
.Letn_ret:
    pop     rbx
    ret

# -----------------------------------------------------------------------------
# Helper: try_reduce_nat(edi=name, esi=arg0, edx=arg1) -> eax (ExprId or 0)
# -----------------------------------------------------------------------------
try_reduce_nat:
    push    rbx
    push    r12
    push    r13
    mov     r12d, edi                   # name
    mov     ebx, esi                    # arg0
    mov     r13d, edx                   # arg1

    # Quick filter: check if name is one of the Nat.* ops
    cmp     r12d, [rip + g_name_Nat_add]
    je      .Ltrn_eval
    cmp     r12d, [rip + g_name_Nat_sub]
    je      .Ltrn_eval
    cmp     r12d, [rip + g_name_Nat_mul]
    je      .Ltrn_eval
    cmp     r12d, [rip + g_name_Nat_div]
    je      .Ltrn_eval
    cmp     r12d, [rip + g_name_Nat_mod]
    je      .Ltrn_eval
    cmp     r12d, [rip + g_name_Nat_pow]
    je      .Ltrn_eval
    cmp     r12d, [rip + g_name_Nat_gcd]
    je      .Ltrn_eval
    cmp     r12d, [rip + g_name_Nat_beq]
    je      .Ltrn_eval
    cmp     r12d, [rip + g_name_Nat_ble]
    je      .Ltrn_eval
    cmp     r12d, [rip + g_name_Nat_land]
    je      .Ltrn_eval
    cmp     r12d, [rip + g_name_Nat_lor]
    je      .Ltrn_eval
    cmp     r12d, [rip + g_name_Nat_xor]
    je      .Ltrn_eval
    cmp     r12d, [rip + g_name_Nat_shiftLeft]
    je      .Ltrn_eval
    cmp     r12d, [rip + g_name_Nat_shiftRight]
    je      .Ltrn_eval
    xor     eax, eax
    jmp     .Ltrn_done

.Ltrn_eval:
    mov     edi, ebx
    call    expr_to_nat_lit
    test    eax, eax
    jz      .Ltrn_fail
    mov     ebx, eax
    mov     edi, r13d
    call    expr_to_nat_lit
    test    eax, eax
    jz      .Ltrn_fail
    mov     r13d, eax

    mov     edi, ebx
    mov     esi, r13d
    cmp     r12d, [rip + g_name_Nat_add]
    jne     .Ltrn_1
    call    nat_add
    jmp     .Ltrn_done
.Ltrn_1:
    cmp     r12d, [rip + g_name_Nat_sub]
    jne     .Ltrn_2
    call    nat_sub
    jmp     .Ltrn_done
.Ltrn_2:
    cmp     r12d, [rip + g_name_Nat_mul]
    jne     .Ltrn_3
    call    nat_mul
    jmp     .Ltrn_done
.Ltrn_3:
    cmp     r12d, [rip + g_name_Nat_div]
    jne     .Ltrn_4
    call    nat_div
    jmp     .Ltrn_done
.Ltrn_4:
    cmp     r12d, [rip + g_name_Nat_mod]
    jne     .Ltrn_5
    call    nat_mod
    jmp     .Ltrn_done
.Ltrn_5:
    cmp     r12d, [rip + g_name_Nat_pow]
    jne     .Ltrn_6
    call    nat_pow
    jmp     .Ltrn_done
.Ltrn_6:
    cmp     r12d, [rip + g_name_Nat_gcd]
    jne     .Ltrn_7
    call    nat_gcd
    jmp     .Ltrn_done
.Ltrn_7:
    cmp     r12d, [rip + g_name_Nat_beq]
    jne     .Ltrn_8
    call    nat_beq
    jmp     .Ltrn_bool
.Ltrn_8:
    cmp     r12d, [rip + g_name_Nat_ble]
    jne     .Ltrn_9
    call    nat_ble
    jmp     .Ltrn_bool
.Ltrn_9:
    cmp     r12d, [rip + g_name_Nat_land]
    jne     .Ltrn_10
    call    nat_land
    jmp     .Ltrn_done
.Ltrn_10:
    cmp     r12d, [rip + g_name_Nat_lor]
    jne     .Ltrn_11
    call    nat_lor
    jmp     .Ltrn_done
.Ltrn_11:
    cmp     r12d, [rip + g_name_Nat_xor]
    jne     .Ltrn_12
    call    nat_xor
    jmp     .Ltrn_done
.Ltrn_12:
    cmp     r12d, [rip + g_name_Nat_shiftLeft]
    jne     .Ltrn_13
    call    nat_shift_left
    jmp     .Ltrn_done
.Ltrn_13:
    call    nat_shift_right
    jmp     .Ltrn_done

.Ltrn_bool:
    test    eax, eax
    jz      .Ltrn_false
    mov     edi, [rip + g_name_Bool_true]
    xor     esi, esi
    xor     edx, edx
    call    expr_mk_const
    jmp     .Ltrn_done
.Ltrn_false:
    mov     edi, [rip + g_name_Bool_false]
    xor     esi, esi
    xor     edx, edx
    call    expr_mk_const
    jmp     .Ltrn_done

.Ltrn_fail:
    xor     eax, eax
.Ltrn_done:
    pop     r13
    pop     r12
    pop     rbx
    ret

# -----------------------------------------------------------------------------
# whnf_impl(edi=e, esi=unfold_delta) -> eax
# Iterative WHNF using Work Stack A for the application spine.
# -----------------------------------------------------------------------------
whnf_impl:
    push    rbp
    mov     rbp, rsp
    push    rbx
    push    r12
    push    r13
    push    r14
    sub     rsp, 48
    # [rbp-40] = orig_e, [rbp-44] = unfold_delta, [rbp-48] = sp_base
    # [rbp-52] = cacheable (1 if unfold_delta==1 && (orig.flags & 1)==0)
    mov     [rbp - 40], edi
    mov     [rbp - 44], esi
    mov     r12d, edi                   # cur e

    # Check WHNF cache if unfold_delta == 1 and e has no FVars
    xor     eax, eax
    test    esi, esi
    jz      .Lw_nocache
    mov     r8, r12
    shl     r8, 5
    test    dword ptr [r15 + r8 + EXPR_ARENA + 28], 1
    jnz     .Lw_nocache
    mov     eax, 1
.Lw_nocache:
    mov     [rbp - 52], eax
    test    eax, eax
    jz      .Lw_init_sp

    # 2-way WHNF cache lookup
    mov     eax, r12d
    imul    eax, eax, 0x9E3779B9
    and     eax, WHNF_SET_MASK
    shl     eax, 5                      # set * 32B
    mov     ecx, [rip + g_cache_epoch]
    cmp     [r15 + rax + WHNF_CACHE], ecx
    jne     .Lw_cway1
    cmp     [r15 + rax + WHNF_CACHE + 4], r12d
    jne     .Lw_cway1
    mov     eax, [r15 + rax + WHNF_CACHE + 8]
    jmp     .Lw_ret
.Lw_cway1:
    cmp     [r15 + rax + WHNF_CACHE + 16], ecx
    jne     .Lw_init_sp
    cmp     [r15 + rax + WHNF_CACHE + 20], r12d
    jne     .Lw_init_sp
    mov     eax, [r15 + rax + WHNF_CACHE + 24]
    jmp     .Lw_ret

.Lw_init_sp:
    mov     eax, [rip + g_sp_a]
    mov     [rbp - 48], eax             # sp_base

.Lw_loop:
    mov     r8, r12
    shl     r8, 5
    mov     eax, [r15 + r8 + EXPR_ARENA]

    cmp     eax, EXPR_MDATA
    je      .Lw_mdata
    cmp     eax, EXPR_APP
    je      .Lw_app
    cmp     eax, EXPR_LAM
    je      .Lw_lam
    cmp     eax, EXPR_LET
    je      .Lw_let
    cmp     eax, EXPR_FVAR
    je      .Lw_fvar
    cmp     eax, EXPR_PROJ
    je      .Lw_proj
    cmp     eax, EXPR_CONST
    je      .Lw_const
    jmp     .Lw_rebuild

.Lw_mdata:
    mov     r12d, [r15 + r8 + EXPR_ARENA + 4]
    jmp     .Lw_loop

.Lw_app:
    # Push arg onto Work Stack A
    mov     ecx, [rip + g_sp_a]
    cmp     ecx, WORK_STACK_A_MAX
    jae     .Lw_stack_oom
    mov     edx, [r15 + r8 + EXPR_ARENA + 8]    # arg
    mov     [r15 + rcx], edx
    add     ecx, 4
    mov     [rip + g_sp_a], ecx
    mov     r12d, [r15 + r8 + EXPR_ARENA + 4]   # fn
    jmp     .Lw_loop

.Lw_lam:
    # Beta reduction if spine non-empty
    mov     ecx, [rip + g_sp_a]
    cmp     ecx, [rbp - 48]
    jbe     .Lw_rebuild
    sub     ecx, 4
    mov     [rip + g_sp_a], ecx
    mov     esi, [r15 + rcx]                    # arg
    mov     edi, [r15 + r8 + EXPR_ARENA + 12]   # body
    call    expr_instantiate1
    mov     r12d, eax
    jmp     .Lw_loop

.Lw_let:
    mov     edi, [r15 + r8 + EXPR_ARENA + 16]   # body
    mov     esi, [r15 + r8 + EXPR_ARENA + 12]   # val
    call    expr_instantiate1
    mov     r12d, eax
    jmp     .Lw_loop

.Lw_fvar:
    mov     ecx, [r15 + r8 + EXPR_ARENA + 4]    # fvar_id
    shl     ecx, 4
    mov     edx, [r15 + rcx + LCTX_ARENA + 4]   # val
    test    edx, edx
    jz      .Lw_rebuild
    mov     r12d, edx
    jmp     .Lw_loop

.Lw_proj:
    # Proj(sname=a, idx=b, struct=c)
    mov     ebx, [r15 + r8 + EXPR_ARENA + 4]    # sname
    mov     r13d, [r15 + r8 + EXPR_ARENA + 8]   # idx
    mov     edi, [r15 + r8 + EXPR_ARENA + 12]   # struct_e
    call    whnf
    # Unwind struct_w into head + args on stack (up to 64 args)
    sub     rsp, 256
    mov     edi, eax
    mov     rsi, rsp
    mov     edx, 64
    call    get_app_head_args
    # eax = head, edx = nargs
    mov     r8, rax
    shl     r8, 5
    cmp     dword ptr [r15 + r8 + EXPR_ARENA], EXPR_CONST
    jne     .Lw_proj_stuck
    mov     edi, [r15 + r8 + EXPR_ARENA + 4]    # ctor_name
    push    rdx
    call    env_find
    pop     rdx
    test    eax, eax
    jz      .Lw_proj_stuck
    mov     r9, rax
    shl     r9, 6
    cmp     dword ptr [r15 + r9 + DECL_ARENA], DECL_CTOR
    jne     .Lw_proj_stuck
    cmp     [r15 + r9 + DECL_ARENA + 28], ebx   # extra1 == ind_name == sname?
    jne     .Lw_proj_stuck
    mov     ecx, [r15 + r9 + DECL_ARENA + 36]   # extra3 = num_params
    add     ecx, r13d                           # field_pos = num_params + idx
    cmp     ecx, edx
    jae     .Lw_proj_stuck
    mov     r12d, [rsp + rcx * 4]
    add     rsp, 256
    jmp     .Lw_loop
.Lw_proj_stuck:
    add     rsp, 256
    jmp     .Lw_rebuild

.Lw_const:
    # Const(name=a, lvls_off=b, lvls_len=c)
    mov     ebx, [r15 + r8 + EXPR_ARENA + 4]    # name
    mov     edi, ebx
    call    env_find
    test    eax, eax
    jz      .Lw_rebuild
    mov     r13d, eax                           # decl_id
    mov     r9, r13
    shl     r9, 6
    mov     ecx, [r15 + r9 + DECL_ARENA]        # kind

    cmp     ecx, DECL_REC
    je      .Lw_recursor
    cmp     ecx, DECL_QUOT
    je      .Lw_quot
    cmp     ecx, DECL_DEF
    je      .Lw_def
    jmp     .Lw_rebuild

.Lw_def:
    cmp     dword ptr [rbp - 44], 0             # unfold_delta?
    je      .Lw_rebuild
    # Check Nat.* fast path if nargs >= 2
    mov     ecx, [rip + g_sp_a]
    sub     ecx, [rbp - 48]
    shr     ecx, 2                              # nargs
    cmp     ecx, 2
    jb      .Lw_def_unfold
    # Top of Work Stack A is arg0 (sp - 4), arg1 is (sp - 8)
    mov     edx, [rip + g_sp_a]
    mov     esi, [r15 + rdx - 4]                # arg0
    mov     edx, [r15 + rdx - 8]                # arg1
    mov     edi, ebx                            # name
    call    try_reduce_nat
    test    eax, eax
    jz      .Lw_def_unfold
    # Pop 2 args and replace cur e with result
    sub     dword ptr [rip + g_sp_a], 8
    mov     r12d, eax
    jmp     .Lw_loop

.Lw_def_unfold:
    mov     r9, r13
    shl     r9, 6
    mov     edi, [r15 + r9 + DECL_ARENA + 20]           # value
    test    edi, edi
    jz      .Lw_rebuild
    mov     r8, r12
    shl     r8, 5
    mov     esi, [r15 + r9 + DECL_ARENA + 8]            # lparams_off
    mov     edx, [r15 + r8 + EXPR_ARENA + 8]            # lvls_off
    mov     ecx, [r15 + r8 + EXPR_ARENA + 12]           # lvls_len
    call    expr_subst_levels
    mov     r12d, eax
    jmp     .Lw_loop

.Lw_quot:
    # Quot.lift.{u,v} {α} {r} {β} f h (Quot.mk r a) -> f a
    cmp     dword ptr [r15 + r9 + DECL_ARENA + 28], 2   # quot_kind == lift?
    jne     .Lw_rebuild
    mov     ecx, [rip + g_sp_a]
    sub     ecx, [rbp - 48]
    shr     ecx, 2                                      # nargs
    cmp     ecx, 6
    jb      .Lw_rebuild
    # Spine has arg_i at sp - 4*(i+1): arg3 = f at sp-16, arg5 = major at sp-24
    mov     edx, [rip + g_sp_a]
    mov     edi, [r15 + rdx - 24]                       # major
    call    whnf
    sub     rsp, 64
    mov     edi, eax
    mov     rsi, rsp
    mov     edx, 16
    call    get_app_head_args
    cmp     edx, 3
    jb      .Lw_quot_stuck
    mov     r8, rax
    shl     r8, 5
    cmp     dword ptr [r15 + r8 + EXPR_ARENA], EXPR_CONST
    jne     .Lw_quot_stuck
    mov     ecx, [r15 + r8 + EXPR_ARENA + 4]
    cmp     ecx, [rip + g_name_Quot_mk]
    jne     .Lw_quot_stuck
    # Reduce: App(f, a) where a = margs[2]
    mov     esi, [rsp + 8]                              # a = margs[2]
    add     rsp, 64
    mov     edx, [rip + g_sp_a]
    mov     edi, [r15 + rdx - 16]                       # f = args[3]
    sub     edx, 24                                     # pop 6 args
    mov     [rip + g_sp_a], edx
    call    expr_mk_app
    mov     r12d, eax
    jmp     .Lw_loop
.Lw_quot_stuck:
    add     rsp, 64
    jmp     .Lw_rebuild

.Lw_recursor:
    # Decl(Recursor) at r15 + r9 + DECL_ARENA:
    #   +28 num_params, +32 num_indices, +36 num_motives, +40 num_minors
    #   +44 rules_off, +48 num_rules, +52 k_flag
    mov     eax, [r15 + r9 + DECL_ARENA + 28]           # num_params
    add     eax, [r15 + r9 + DECL_ARENA + 36]           # + num_motives
    add     eax, [r15 + r9 + DECL_ARENA + 40]           # + num_minors
    mov     r14d, eax                                   # n_pmm = params + motives + minors
    add     eax, [r15 + r9 + DECL_ARENA + 32]           # + num_indices = major_idx
    mov     ecx, [rip + g_sp_a]
    sub     ecx, [rbp - 48]
    shr     ecx, 2                                      # nargs
    cmp     ecx, eax
    jbe     .Lw_rebuild                                 # nargs <= major_idx -> stuck

    # major = args[major_idx] at sp - 4*(major_idx + 1)
    mov     [rbp - 56], eax                             # save major_idx
    mov     edx, [rip + g_sp_a]
    lea     ecx, [eax + 1]
    shl     ecx, 2
    sub     edx, ecx
    mov     edi, [r15 + rdx]                            # major

    # Check K-rule first if k_flag != 0 and num_rules == 1
    cmp     dword ptr [r15 + r9 + DECL_ARENA + 52], 0
    je      .Lw_rec_normal
    cmp     dword ptr [r15 + r9 + DECL_ARENA + 48], 1
    jne     .Lw_rec_normal
    # K-rule: check if infer_type(major) is def_eq to type of ctor applied to params
    push    rdi                                         # save major
    # Save error state around speculative K-rule check
    push    qword ptr [r15]
    push    qword ptr [r15 + 8]
    call    infer_type
    test    eax, eax
    jz      .Lw_k_fail
    push    rax                                         # major_ty
    mov     r9, r13
    shl     r9, 6
    mov     ecx, [r15 + r9 + DECL_ARENA + 44]           # rules_off
    mov     edi, [r15 + rcx]                            # unique ctor_name
    call    env_find
    test    eax, eax
    jz      .Lw_k_fail2
    mov     r10, rax
    shl     r10, 6
    # Build ctor_app = Const(ctor_name, ctor_lvls) applied to params
    # Note: Recursor lvls are [motive_u, ind_lparams...] if len > ctor.lparams_len, else same.
    mov     r8, r12
    shl     r8, 5
    mov     edx, [r15 + r10 + DECL_ARENA + 12]          # ctor.lparams_len
    mov     ecx, [r15 + r8 + EXPR_ARENA + 12]           # rec.lvls_len
    mov     esi, [r15 + r8 + EXPR_ARENA + 8]            # rec.lvls_off
    cmp     ecx, edx
    je      .Lw_k_lvls_ok
    add     esi, 4                                      # skip motive level param
.Lw_k_lvls_ok:
    mov     edi, [r15 + r10 + DECL_ARENA + 4]           # ctor_name
    call    expr_mk_const
    # Apply num_params args from spine
    mov     r9, r13
    shl     r9, 6
    mov     ecx, [r15 + r9 + DECL_ARENA + 28]           # num_params
    xor     ebx, ebx
.Lw_k_papp:
    cmp     ebx, ecx
    jae     .Lw_k_papp_done
    push    rcx
    mov     edx, [rip + g_sp_a]
    lea     r10d, [ebx + 1]
    shl     r10d, 2
    sub     edx, r10d
    mov     esi, [r15 + rdx]
    mov     edi, eax
    call    expr_mk_app
    pop     rcx
    inc     ebx
    jmp     .Lw_k_papp
.Lw_k_papp_done:
    mov     edi, eax
    call    infer_type
    test    eax, eax
    jz      .Lw_k_fail2
    pop     rdi                                         # major_ty
    mov     esi, eax                                    # ctor_ty
    call    is_def_eq
    pop     qword ptr [r15 + 8]
    pop     qword ptr [r15]
    pop     rdi                                         # major
    test    eax, eax
    jz      .Lw_rec_normal
    # K-rule fires! Use rule 0 with 0 fields!
    mov     r9, r13
    shl     r9, 6
    mov     ecx, [r15 + r9 + DECL_ARENA + 44]           # rules_off
    mov     ebx, [r15 + rcx + 8]                        # rhs
    xor     edx, edx                                    # nfields = 0
    xor     eax, eax                                    # field_start = 0
    sub     rsp, 256                                    # dummy margs
    jmp     .Lw_rec_apply_rule

.Lw_k_fail2:
    add     rsp, 8
.Lw_k_fail:
    pop     qword ptr [r15 + 8]
    pop     qword ptr [r15]
    pop     rdi                                         # major

.Lw_rec_normal:
    mov     [rbp - 60], edi                             # save original major for struct eta
    call    whnf
    # Unwind major_w into margs on stack (up to 64 args)
    sub     rsp, 256
    mov     r8, rax
    shl     r8, 5
    mov     ecx, [r15 + r8 + EXPR_ARENA]
    cmp     ecx, EXPR_LIT_NAT
    je      .Lw_rec_lit_nat

    mov     edi, eax
    mov     rsi, rsp
    mov     edx, 64
    call    get_app_head_args
    # eax = mhead, edx = m_nargs
    mov     r8, rax
    shl     r8, 5
    cmp     dword ptr [r15 + r8 + EXPR_ARENA], EXPR_CONST
    jne     .Lw_rec_try_struct_eta
    mov     ecx, [r15 + r8 + EXPR_ARENA + 4]            # mctor_name
    jmp     .Lw_rec_find_rule

.Lw_rec_lit_nat:
    # Expand LitNat: 0 -> Nat.zero (0 args), n+1 -> Nat.succ (1 arg: LitNat(n))
    push    rax
    mov     edi, eax
    call    nat_is_zero
    pop     rdi
    test    eax, eax
    jnz     .Lw_rec_nat0
    call    nat_pred
    test    eax, eax
    jz      .Lw_rec_stuck
    mov     [rsp], eax                                  # margs[0] = pred
    mov     edx, 1
    mov     ecx, [rip + g_name_Nat_succ]
    jmp     .Lw_rec_find_rule
.Lw_rec_nat0:
    xor     edx, edx
    mov     ecx, [rip + g_name_Nat_zero]

.Lw_rec_find_rule:
    # Search decl.rules for ctor == ecx
    mov     r9, r13
    shl     r9, 6
    mov     r10d, [r15 + r9 + DECL_ARENA + 44]          # rules_off
    mov     r11d, [r15 + r9 + DECL_ARENA + 48]          # num_rules
    xor     ebx, ebx
.Lw_rec_rloop:
    cmp     ebx, r11d
    jae     .Lw_rec_try_struct_eta
    cmp     [r15 + r10], ecx
    je      .Lw_rec_found
    add     r10d, 12
    inc     ebx
    jmp     .Lw_rec_rloop

.Lw_rec_try_struct_eta:
    # Structure eta for recursor major premise (to_ctor_when_structure):
    # If num_rules == 1 and num_indices == 0 and the inductive is a non-Prop structure,
    # synthesize fields as Proj(ind_name, i, major) for i = 0..nfields-1!
    mov     r9, r13
    shl     r9, 6
    cmp     dword ptr [r15 + r9 + DECL_ARENA + 48], 1   # num_rules == 1?
    jne     .Lw_rec_stuck
    cmp     dword ptr [r15 + r9 + DECL_ARENA + 32], 0   # num_indices == 0?
    jne     .Lw_rec_stuck
    mov     r10d, [r15 + r9 + DECL_ARENA + 44]          # rules_off
    mov     edi, [r15 + r10]                            # ctor_name
    call    env_find
    test    eax, eax
    jz      .Lw_rec_stuck
    mov     r8, rax
    shl     r8, 6
    mov     ebx, [r15 + r8 + DECL_ARENA + 28]           # ind_name
    mov     edi, ebx
    call    env_find
    test    eax, eax
    jz      .Lw_rec_stuck
    mov     r8, rax
    shl     r8, 6
    mov     ecx, [r15 + r8 + DECL_ARENA + 44]           # ind.flags
    test    ecx, 4                                      # is_struct?
    jz      .Lw_rec_stuck
    test    ecx, 2                                      # is_prop?
    jnz     .Lw_rec_stuck
    # Fill margs[0..nfields-1] with Proj(ind_name, i, major)
    mov     r9, r13
    shl     r9, 6
    mov     r10d, [r15 + r9 + DECL_ARENA + 44]          # rules_off
    mov     edx, [r15 + r10 + 4]                        # nfields
    xor     ecx, ecx
.Lw_rec_se_loop:
    cmp     ecx, edx
    jae     .Lw_rec_se_done
    push    rcx
    push    rdx
    mov     edi, ebx                                    # ind_name
    mov     esi, ecx                                    # field idx
    mov     edx, [rbp - 60]                             # major
    call    expr_mk_proj
    pop     rdx
    pop     rcx
    mov     [rsp + rcx * 4], eax
    inc     ecx
    jmp     .Lw_rec_se_loop
.Lw_rec_se_done:
    mov     r9, r13
    shl     r9, 6
    mov     r10d, [r15 + r9 + DECL_ARENA + 44]
    mov     ebx, [r15 + r10 + 8]                        # rhs
    xor     eax, eax                                    # field_start = 0
    jmp     .Lw_rec_apply_rule

.Lw_rec_found:
    # Rule at r15 + r10: +0 ctor, +4 nfields, +8 rhs
    # Fields are the LAST nfields args of major: margs[m_nargs - nfields .. m_nargs - 1]
    mov     ecx, [r15 + r10 + 4]                        # nfields
    cmp     edx, ecx
    jb      .Lw_rec_stuck                               # m_nargs < nfields
    mov     eax, edx
    sub     eax, ecx                                    # field_start = m_nargs - nfields
    mov     edx, ecx                                    # nfields
    mov     ebx, [r15 + r10 + 8]                        # rhs

.Lw_rec_apply_rule:
    # ebx = rhs, edx = nfields, eax = field_start, r14d = n_pmm, [rbp-56] = major_idx, margs at [rsp]
    push    rax                                         # save field_start ([rsp+8])
    push    rdx                                         # save nfields ([rsp])
    mov     r9, r13
    shl     r9, 6
    mov     r8, r12
    shl     r8, 5
    mov     edi, ebx                                    # rhs
    mov     esi, [r15 + r9 + DECL_ARENA + 8]            # lparams_off
    mov     edx, [r15 + r8 + EXPR_ARENA + 8]            # lvls_off
    mov     ecx, [r15 + r8 + EXPR_ARENA + 12]           # lvls_len
    call    expr_subst_levels
    mov     ebx, eax                                    # acc = rhs_inst

    # 1. Apply n_pmm args (params, motives, minors) from spine: args[0..n_pmm-1]
    xor     ecx, ecx
.Lw_rec_app1:
    cmp     ecx, r14d
    jae     .Lw_rec_app1_done
    push    rcx
    mov     edx, [rip + g_sp_a]
    lea     r10d, [ecx + 1]
    shl     r10d, 2
    sub     edx, r10d
    mov     esi, [r15 + rdx]
    mov     edi, ebx
    call    expr_mk_app
    mov     ebx, eax
    pop     rcx
    inc     ecx
    jmp     .Lw_rec_app1
.Lw_rec_app1_done:

    # 2. Apply nfields args from margs[field_start .. field_start + nfields - 1]
    pop     rdx                                         # nfields
    pop     r10                                         # field_start
    xor     ecx, ecx
.Lw_rec_app2:
    cmp     ecx, edx
    jae     .Lw_rec_app2_done
    push    rcx
    push    rdx
    push    r10
    lea     eax, [r10d + ecx]
    mov     esi, [rsp + 24 + rax * 4]                   # margs[field_start + ecx]
    mov     edi, ebx
    call    expr_mk_app
    mov     ebx, eax
    pop     r10
    pop     rdx
    pop     rcx
    inc     ecx
    jmp     .Lw_rec_app2
.Lw_rec_app2_done:
    add     rsp, 256                                    # pop margs

    # Pop (major_idx + 1) args from Work Stack A (leaving any extra args on spine!)
    mov     eax, [rbp - 56]
    inc     eax
    shl     eax, 2
    sub     [rip + g_sp_a], eax
    mov     r12d, ebx
    jmp     .Lw_loop

.Lw_rec_stuck:
    add     rsp, 256
    jmp     .Lw_rebuild

.Lw_rebuild:
    mov     ecx, [rip + g_sp_a]
    mov     ebx, [rbp - 48]                             # sp_base
.Lw_reb_loop:
    cmp     ecx, ebx
    jbe     .Lw_reb_done
    sub     ecx, 4
    mov     [rip + g_sp_a], ecx
    mov     esi, [r15 + rcx]
    mov     edi, r12d
    call    expr_mk_app
    mov     r12d, eax
    mov     ecx, [rip + g_sp_a]
    jmp     .Lw_reb_loop

.Lw_reb_done:
    mov     eax, r12d
    cmp     dword ptr [rbp - 52], 0
    je      .Lw_ret
    # Store in 2-way WHNF cache
    mov     edx, [rbp - 40]                             # orig_e
    mov     ecx, edx
    imul    ecx, ecx, 0x9E3779B9
    and     ecx, WHNF_SET_MASK
    shl     ecx, 5
    mov     r8d, [rip + g_cache_epoch]
    # Shift way0 -> way1, write way0
    mov     r9,  [r15 + rcx + WHNF_CACHE]
    mov     r10, [r15 + rcx + WHNF_CACHE + 8]
    mov     [r15 + rcx + WHNF_CACHE + 16], r9
    mov     [r15 + rcx + WHNF_CACHE + 24], r10
    mov     [r15 + rcx + WHNF_CACHE],      r8d
    mov     [r15 + rcx + WHNF_CACHE + 4],  edx
    mov     [r15 + rcx + WHNF_CACHE + 8],  eax
    mov     dword ptr [r15 + rcx + WHNF_CACHE + 12], 0
    jmp     .Lw_ret

.Lw_stack_oom:
    mov     eax, [rbp - 48]
    mov     [rip + g_sp_a], eax
    mov     edi, 13
    xor     esi, esi
    xor     edx, edx
    call    set_error
    mov     eax, r12d

.Lw_ret:
    add     rsp, 48
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    pop     rbp
    ret

.globl whnf
whnf:
    mov     esi, 1
    jmp     whnf_impl

.globl whnf_core
whnf_core:
    xor     esi, esi
    jmp     whnf_impl

# -----------------------------------------------------------------------------
# is_prop(edi=e) -> eax (0/1)
# Returns 1 iff infer_type(e) has type Sort(0). Preserves global error state.
# -----------------------------------------------------------------------------
.globl is_prop
is_prop:
    push    rbx
    push    qword ptr [r15]
    push    qword ptr [r15 + 8]
    call    infer_type
    test    eax, eax
    jz      .Lip_no
    mov     edi, eax
    call    infer_type
    test    eax, eax
    jz      .Lip_no
    mov     edi, eax
    call    whnf
    mov     r8, rax
    shl     r8, 5
    cmp     dword ptr [r15 + r8 + EXPR_ARENA], EXPR_SORT
    jne     .Lip_no
    mov     edi, [r15 + r8 + EXPR_ARENA + 4]
    call    level_is_zero
    jmp     .Lip_ret
.Lip_no:
    xor     eax, eax
.Lip_ret:
    pop     qword ptr [r15 + 8]
    pop     qword ptr [r15]
    pop     rbx
    ret

# -----------------------------------------------------------------------------
# Helper: get_delta_info(edi=e) -> eax=decl_id (0 if not delta-reducible), edx=hints
# -----------------------------------------------------------------------------
get_delta_info:
    mov     eax, edi
.Lgdi_walk:
    mov     r8, rax
    shl     r8, 5
    mov     ecx, [r15 + r8 + EXPR_ARENA]
    cmp     ecx, EXPR_APP
    je      .Lgdi_app
    cmp     ecx, EXPR_MDATA
    je      .Lgdi_app
    cmp     ecx, EXPR_CONST
    jne     .Lgdi_no
    mov     edi, [r15 + r8 + EXPR_ARENA + 4]
    call    env_find
    test    eax, eax
    jz      .Lgdi_no
    mov     r9, rax
    shl     r9, 6
    cmp     dword ptr [r15 + r9 + DECL_ARENA], DECL_DEF
    jne     .Lgdi_no
    mov     edx, [r15 + r9 + DECL_ARENA + 24]           # hints (0=Opaque, 1=Abbrev, >=2=Regular)
    cmp     dword ptr [r15 + r9 + DECL_ARENA + 20], 0   # value == 0?
    je      .Lgdi_no
    ret
.Lgdi_app:
    mov     eax, [r15 + r8 + EXPR_ARENA + 4]
    jmp     .Lgdi_walk
.Lgdi_no:
    xor     eax, eax
    xor     edx, edx
    ret

# -----------------------------------------------------------------------------
# Helper: unfold_delta_step(edi=e) -> eax
# Unfolds the head Const(Def) of e one step and applies whnf_core.
# -----------------------------------------------------------------------------
unfold_delta_step:
    push    rbx
    push    r12
    sub     rsp, 256
    mov     rsi, rsp
    mov     edx, 64
    call    get_app_head_args
    # eax = head, edx = nargs
    mov     ebx, edx
    mov     r8, rax
    shl     r8, 5
    cmp     dword ptr [r15 + r8 + EXPR_ARENA], EXPR_CONST
    jne     .Luds_fail
    mov     r12d, eax                                   # head
    mov     edi, [r15 + r8 + EXPR_ARENA + 4]
    call    env_find
    test    eax, eax
    jz      .Luds_fail
    mov     r9, rax
    shl     r9, 6
    mov     r8, r12
    shl     r8, 5
    # Check Nat.* fast path when nargs >= 2
    cmp     ebx, 2
    jb      .Luds_val
    mov     edi, [r15 + r8 + EXPR_ARENA + 4]
    mov     esi, [rsp]
    mov     edx, [rsp + 4]
    push    r9
    call    try_reduce_nat
    pop     r9
    test    eax, eax
    jz      .Luds_val
    # Replace head + arg0 + arg1 with eax, apply remaining args [2..ebx-1]
    mov     r12d, eax
    mov     ecx, 2
    jmp     .Luds_reapp
.Luds_val:
    mov     r8, r12
    shl     r8, 5
    mov     edi, [r15 + r9 + DECL_ARENA + 20]           # value
    mov     esi, [r15 + r9 + DECL_ARENA + 8]            # lparams_off
    mov     edx, [r15 + r8 + EXPR_ARENA + 8]            # lvls_off
    mov     ecx, [r15 + r8 + EXPR_ARENA + 12]           # lvls_len
    call    expr_subst_levels
    mov     r12d, eax
    xor     ecx, ecx
.Luds_reapp:
    cmp     ecx, ebx
    jae     .Luds_whnf
    push    rcx
    mov     edi, r12d
    mov     esi, [rsp + 8 + rcx * 4]
    call    expr_mk_app
    mov     r12d, eax
    pop     rcx
    inc     ecx
    jmp     .Luds_reapp
.Luds_whnf:
    add     rsp, 256
    mov     edi, r12d
    call    whnf_core
    pop     r12
    pop     rbx
    ret
.Luds_fail:
    add     rsp, 256
    xor     eax, eax
    pop     r12
    pop     rbx
    ret

# -----------------------------------------------------------------------------
# Helper: levels_equiv(edi=off1, esi=off2, edx=len) -> eax (0/1)
# -----------------------------------------------------------------------------
levels_equiv:
    push    rbx
    push    r12
    push    r13
    push    r14
    mov     r12d, edi
    mov     r13d, esi
    mov     r14d, edx
    xor     ebx, ebx
.Lle_loop:
    cmp     ebx, r14d
    jae     .Lle_yes
    lea     eax, [r12d + ebx * 4]
    lea     ecx, [r13d + ebx * 4]
    mov     edi, [r15 + rax]
    mov     esi, [r15 + rcx]
    call    level_is_equiv
    test    eax, eax
    jz      .Lle_no
    inc     ebx
    jmp     .Lle_loop
.Lle_yes:
    mov     eax, 1
    jmp     .Lle_ret
.Lle_no:
    xor     eax, eax
.Lle_ret:
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    ret

# -----------------------------------------------------------------------------
# Helper: is_def_eq_binding(edi=e1, esi=e2) -> eax (0/1)
# Both e1 and e2 have same binder tag (Lam or Forall).
# -----------------------------------------------------------------------------
is_def_eq_binding:
    push    rbx
    push    r12
    push    r13
    mov     r12d, edi
    mov     r13d, esi
    mov     r8, r12
    shl     r8, 5
    mov     r9, r13
    shl     r9, 5
    mov     edi, [r15 + r8 + EXPR_ARENA + 8]            # dom1
    mov     esi, [r15 + r9 + EXPR_ARENA + 8]            # dom2
    call    is_def_eq
    test    eax, eax
    jz      .Ldeb_no
    mov     r8, r12
    shl     r8, 5
    mov     edi, [r15 + r8 + EXPR_ARENA + 4]            # name
    mov     esi, [r15 + r8 + EXPR_ARENA + 8]            # dom1
    xor     edx, edx                                    # val = 0
    mov     ecx, [r15 + r8 + EXPR_ARENA + 16]           # binfo
    call    lctx_push
    test    eax, eax
    jz      .Ldeb_no
    mov     edi, eax
    call    expr_mk_fvar
    mov     ebx, eax                                    # fvar_expr
    mov     r8, r12
    shl     r8, 5
    mov     edi, [r15 + r8 + EXPR_ARENA + 12]           # body1
    mov     esi, ebx
    call    expr_instantiate1
    push    rax
    mov     r9, r13
    shl     r9, 5
    mov     edi, [r15 + r9 + EXPR_ARENA + 12]           # body2
    mov     esi, ebx
    call    expr_instantiate1
    pop     rdi
    mov     esi, eax
    call    is_def_eq
    push    rax
    call    lctx_pop
    pop     rax
    jmp     .Ldeb_ret
.Ldeb_no:
    xor     eax, eax
.Ldeb_ret:
    pop     r13
    pop     r12
    pop     rbx
    ret

# -----------------------------------------------------------------------------
# Helper: is_def_eq_args_same_head(edi=t1, esi=t2) -> eax (0/1)
# Checks if t1 and t2 are applications of the SAME Const (with equiv lvls)
# and same number of args, and all args are def_eq.
# -----------------------------------------------------------------------------
is_def_eq_args_same_head:
    push    rbx
    push    r12
    push    r13
    sub     rsp, 512                                    # args1[64], args2[64]
    mov     rsi, rsp
    mov     edx, 64
    call    get_app_head_args
    mov     r12d, eax                                   # head1
    mov     ebx, edx                                    # n1
    # Note: original esi was clobbered; caller passes via stack? Let's fix!
    # Actually let's save esi in r13 before calling get_app_head_args!
    add     rsp, 512
    xor     eax, eax
    pop     r13
    pop     r12
    pop     rbx
    ret

# Clean version: is_def_eq_same_const_app(edi=t1, esi=t2) -> eax (0/1)
is_def_eq_same_const_app:
    push    rbx
    push    r12
    push    r13
    push    r14
    mov     r13d, esi                                   # save t2
    sub     rsp, 512                                    # [rsp]=args1, [rsp+256]=args2
    mov     rsi, rsp
    mov     edx, 64
    call    get_app_head_args
    mov     r12d, eax                                   # head1
    mov     ebx, edx                                    # n1
    mov     edi, r13d
    lea     rsi, [rsp + 256]
    mov     edx, 64
    call    get_app_head_args
    mov     r14d, eax                                   # head2
    cmp     edx, ebx
    jne     .Lsca_no

    mov     r8, r12
    shl     r8, 5
    mov     r9, r14
    shl     r9, 5
    cmp     dword ptr [r15 + r8 + EXPR_ARENA], EXPR_CONST
    jne     .Lsca_no
    cmp     dword ptr [r15 + r9 + EXPR_ARENA], EXPR_CONST
    jne     .Lsca_no
    mov     eax, [r15 + r8 + EXPR_ARENA + 4]
    cmp     eax, [r15 + r9 + EXPR_ARENA + 4]
    jne     .Lsca_no
    mov     edx, [r15 + r8 + EXPR_ARENA + 12]
    cmp     edx, [r15 + r9 + EXPR_ARENA + 12]
    jne     .Lsca_no
    mov     edi, [r15 + r8 + EXPR_ARENA + 8]
    mov     esi, [r15 + r9 + EXPR_ARENA + 8]
    call    levels_equiv
    test    eax, eax
    jz      .Lsca_no

    xor     r14d, r14d
.Lsca_loop:
    cmp     r14d, ebx
    jae     .Lsca_yes
    mov     edi, [rsp + r14 * 4]
    mov     esi, [rsp + 256 + r14 * 4]
    call    is_def_eq
    test    eax, eax
    jz      .Lsca_no
    inc     r14d
    jmp     .Lsca_loop
.Lsca_yes:
    mov     eax, 1
    jmp     .Lsca_ret
.Lsca_no:
    xor     eax, eax
.Lsca_ret:
    add     rsp, 512
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    ret

# -----------------------------------------------------------------------------
# is_def_eq(edi=e1, esi=e2) -> eax (0/1)
# -----------------------------------------------------------------------------
.globl is_def_eq
is_def_eq:
    cmp     edi, esi
    je      .Lde_fast_yes

    # Strip MData
.Lde_strip1:
    mov     r8d, edi
    shl     r8, 5
    cmp     dword ptr [r15 + r8 + EXPR_ARENA], EXPR_MDATA
    jne     .Lde_strip2
    mov     edi, [r15 + r8 + EXPR_ARENA + 4]
    jmp     .Lde_strip1
.Lde_strip2:
    mov     r9d, esi
    shl     r9, 5
    cmp     dword ptr [r15 + r9 + EXPR_ARENA], EXPR_MDATA
    jne     .Lde_chk_eq2
    mov     esi, [r15 + r9 + EXPR_ARENA + 4]
    jmp     .Lde_strip2
.Lde_chk_eq2:
    cmp     edi, esi
    je      .Lde_fast_yes

    push    rbp
    mov     rbp, rsp
    push    rbx
    push    r12
    push    r13
    push    r14
    sub     rsp, 32
    # [rbp-40] = orig_e1, [rbp-44] = orig_e2, [rbp-48] = cacheable
    mov     [rbp - 40], edi
    mov     [rbp - 44], esi
    mov     r12d, edi
    mov     r13d, esi

    # Check 2-way IsDefEq cache if neither has FVars
    mov     eax, [r15 + r8 + EXPR_ARENA + 28]
    or      eax, [r15 + r9 + EXPR_ARENA + 28]
    and     eax, 1
    xor     eax, 1
    mov     [rbp - 48], eax
    test    eax, eax
    jz      .Lde_quick

    imul    eax, r12d, 0x85EBCA6B
    imul    ecx, r13d, 0xC2B2AE35
    xor     eax, ecx
    and     eax, DEFEQ_SET_MASK
    shl     eax, 5
    mov     ecx, [rip + g_cache_epoch]
    cmp     [r15 + rax + DEFEQ_CACHE], ecx
    jne     .Lde_cway1
    cmp     [r15 + rax + DEFEQ_CACHE + 4], r12d
    jne     .Lde_cway1
    cmp     [r15 + rax + DEFEQ_CACHE + 8], r13d
    jne     .Lde_cway1
    mov     eax, [r15 + rax + DEFEQ_CACHE + 12]
    jmp     .Lde_ret_nocache
.Lde_cway1:
    cmp     [r15 + rax + DEFEQ_CACHE + 16], ecx
    jne     .Lde_quick
    cmp     [r15 + rax + DEFEQ_CACHE + 20], r12d
    jne     .Lde_quick
    cmp     [r15 + rax + DEFEQ_CACHE + 24], r13d
    jne     .Lde_quick
    mov     eax, [r15 + rax + DEFEQ_CACHE + 28]
    jmp     .Lde_ret_nocache

.Lde_quick:
    # Quick structural check before WHNF
    mov     r8, r12
    shl     r8, 5
    mov     r9, r13
    shl     r9, 5
    mov     eax, [r15 + r8 + EXPR_ARENA]
    cmp     eax, [r15 + r9 + EXPR_ARENA]
    jne     .Lde_whnf_core
    cmp     eax, EXPR_SORT
    je      .Lde_q_sort
    cmp     eax, EXPR_LAM
    je      .Lde_q_bind
    cmp     eax, EXPR_FORALL
    je      .Lde_q_bind
    jmp     .Lde_whnf_core

.Lde_q_sort:
    mov     edi, [r15 + r8 + EXPR_ARENA + 4]
    mov     esi, [r15 + r9 + EXPR_ARENA + 4]
    call    level_is_equiv
    jmp     .Lde_ret

.Lde_q_bind:
    mov     edi, r12d
    mov     esi, r13d
    call    is_def_eq_binding
    jmp     .Lde_ret

.Lde_whnf_core:
    mov     edi, r12d
    call    whnf_core
    mov     r12d, eax
    mov     edi, r13d
    call    whnf_core
    mov     r13d, eax
    cmp     r12d, r13d
    je      .Lde_yes

    # Proof irrelevance check (speculative, preserves error state)
    push    qword ptr [r15]
    push    qword ptr [r15 + 8]
    mov     edi, r12d
    call    infer_type
    test    eax, eax
    jz      .Lde_pi_skip
    mov     ebx, eax                                    # ty1
    mov     edi, ebx
    call    infer_type
    test    eax, eax
    jz      .Lde_pi_skip
    mov     edi, eax
    call    whnf
    mov     r8, rax
    shl     r8, 5
    cmp     dword ptr [r15 + r8 + EXPR_ARENA], EXPR_SORT
    jne     .Lde_pi_skip
    mov     edi, [r15 + r8 + EXPR_ARENA + 4]
    call    level_is_zero
    test    eax, eax
    jz      .Lde_pi_skip
    # t1 is a proof of Prop ty1! Check if ty1 == infer_type(t2)
    mov     edi, r13d
    call    infer_type
    test    eax, eax
    jz      .Lde_pi_skip
    pop     qword ptr [r15 + 8]
    pop     qword ptr [r15]
    mov     edi, ebx
    mov     esi, eax
    call    is_def_eq
    test    eax, eax
    jnz     .Lde_yes
    jmp     .Lde_lazy_delta
.Lde_pi_skip:
    pop     qword ptr [r15 + 8]
    pop     qword ptr [r15]

    # Lazy delta reduction loop
.Lde_lazy_delta:
    mov     edi, r12d
    call    get_delta_info
    mov     ebx, eax                                    # d1
    mov     r14d, edx                                   # h1
    mov     edi, r13d
    call    get_delta_info
    # eax = d2, edx = h2
    test    ebx, ebx
    jnz     .Lde_ld_has1
    test    eax, eax
    jz      .Lde_after_delta
    # Only side 2 is delta-reducible
    mov     edi, r13d
    call    unfold_delta_step
    mov     r13d, eax
    cmp     r12d, r13d
    je      .Lde_yes
    jmp     .Lde_lazy_delta

.Lde_ld_has1:
    test    eax, eax
    jnz     .Lde_ld_both
    # Only side 1 is delta-reducible
    mov     edi, r12d
    call    unfold_delta_step
    mov     r12d, eax
    cmp     r12d, r13d
    je      .Lde_yes
    jmp     .Lde_lazy_delta

.Lde_ld_both:
    # Both delta-reducible! If same decl_id, try comparing args first!
    cmp     ebx, eax
    jne     .Lde_ld_cmp_hints
    push    rax
    push    rdx
    mov     edi, r12d
    mov     esi, r13d
    call    is_def_eq_same_const_app
    pop     rdx
    pop     rcx
    test    eax, eax
    jnz     .Lde_yes
    # Unfold both
    mov     edi, r12d
    call    unfold_delta_step
    mov     r12d, eax
    mov     edi, r13d
    call    unfold_delta_step
    mov     r13d, eax
    cmp     r12d, r13d
    je      .Lde_yes
    jmp     .Lde_lazy_delta

.Lde_ld_cmp_hints:
    # h1 in r14d, h2 in edx. Abbrev (1) unfolds before Regular (>=2); higher Regular unfolds first.
    cmp     r14d, 1
    je      .Lde_ld_u1
    cmp     edx, 1
    je      .Lde_ld_u2
    cmp     r14d, edx
    ja      .Lde_ld_u1
    jb      .Lde_ld_u2
    # Equal height: unfold both
    mov     edi, r12d
    call    unfold_delta_step
    mov     r12d, eax
    mov     edi, r13d
    call    unfold_delta_step
    mov     r13d, eax
    cmp     r12d, r13d
    je      .Lde_yes
    jmp     .Lde_lazy_delta
.Lde_ld_u1:
    mov     edi, r12d
    call    unfold_delta_step
    mov     r12d, eax
    cmp     r12d, r13d
    je      .Lde_yes
    jmp     .Lde_lazy_delta
.Lde_ld_u2:
    mov     edi, r13d
    call    unfold_delta_step
    mov     r13d, eax
    cmp     r12d, r13d
    je      .Lde_yes
    jmp     .Lde_lazy_delta

.Lde_after_delta:
    cmp     r12d, r13d
    je      .Lde_yes

    # Check LitNat vs Nat.zero / Nat.succ
    mov     r8, r12
    shl     r8, 5
    mov     r9, r13
    shl     r9, 5
    mov     eax, [r15 + r8 + EXPR_ARENA]
    mov     ecx, [r15 + r9 + EXPR_ARENA]

    cmp     eax, EXPR_LIT_NAT
    je      .Lde_nat_l
    cmp     ecx, EXPR_LIT_NAT
    je      .Lde_nat_r
    jmp     .Lde_struct

.Lde_nat_l:
    cmp     ecx, EXPR_LIT_NAT
    je      .Lde_no                                     # hash-consed, already checked r12==r13
    mov     edi, r12d
    mov     esi, r13d
    call    is_def_eq_nat_lit
    jmp     .Lde_ret
.Lde_nat_r:
    mov     edi, r13d
    mov     esi, r12d
    call    is_def_eq_nat_lit
    jmp     .Lde_ret

.Lde_struct:
    cmp     eax, ecx
    jne     .Lde_eta_check

    cmp     eax, EXPR_SORT
    je      .Lde_s_sort
    cmp     eax, EXPR_CONST
    je      .Lde_s_const
    cmp     eax, EXPR_APP
    je      .Lde_s_app
    cmp     eax, EXPR_LAM
    je      .Lde_s_bind
    cmp     eax, EXPR_FORALL
    je      .Lde_s_bind
    cmp     eax, EXPR_PROJ
    je      .Lde_s_proj
    jmp     .Lde_unit_eta                               # BVar/FVar/LitStr not equal

.Lde_s_sort:
    mov     edi, [r15 + r8 + EXPR_ARENA + 4]
    mov     esi, [r15 + r9 + EXPR_ARENA + 4]
    call    level_is_equiv
    jmp     .Lde_ret

.Lde_s_const:
    mov     eax, [r15 + r8 + EXPR_ARENA + 4]
    cmp     eax, [r15 + r9 + EXPR_ARENA + 4]
    jne     .Lde_no
    mov     edx, [r15 + r8 + EXPR_ARENA + 12]
    cmp     edx, [r15 + r9 + EXPR_ARENA + 12]
    jne     .Lde_no
    mov     edi, [r15 + r8 + EXPR_ARENA + 8]
    mov     esi, [r15 + r9 + EXPR_ARENA + 8]
    call    levels_equiv
    jmp     .Lde_ret

.Lde_s_app:
    mov     edi, [r15 + r8 + EXPR_ARENA + 4]
    mov     esi, [r15 + r9 + EXPR_ARENA + 4]
    call    is_def_eq
    test    eax, eax
    jz      .Lde_unit_eta
    mov     r8, r12
    shl     r8, 5
    mov     r9, r13
    shl     r9, 5
    mov     edi, [r15 + r8 + EXPR_ARENA + 8]
    mov     esi, [r15 + r9 + EXPR_ARENA + 8]
    call    is_def_eq
    test    eax, eax
    jnz     .Lde_yes
    jmp     .Lde_unit_eta

.Lde_s_bind:
    mov     edi, r12d
    mov     esi, r13d
    call    is_def_eq_binding
    jmp     .Lde_ret

.Lde_s_proj:
    mov     eax, [r15 + r8 + EXPR_ARENA + 4]
    cmp     eax, [r15 + r9 + EXPR_ARENA + 4]
    jne     .Lde_unit_eta
    mov     eax, [r15 + r8 + EXPR_ARENA + 8]
    cmp     eax, [r15 + r9 + EXPR_ARENA + 8]
    jne     .Lde_unit_eta
    mov     edi, [r15 + r8 + EXPR_ARENA + 12]
    mov     esi, [r15 + r9 + EXPR_ARENA + 12]
    call    is_def_eq
    jmp     .Lde_ret

.Lde_eta_check:
    # Lambda eta: Lam vs non-Lam
    cmp     eax, EXPR_LAM
    je      .Lde_eta_l
    cmp     ecx, EXPR_LAM
    je      .Lde_eta_r
    jmp     .Lde_unit_eta

.Lde_eta_l:
    mov     edi, r12d
    mov     esi, r13d
    call    is_def_eq_lam_eta
    jmp     .Lde_ret
.Lde_eta_r:
    mov     edi, r13d
    mov     esi, r12d
    call    is_def_eq_lam_eta
    jmp     .Lde_ret

.Lde_unit_eta:
    # Structure / Unit-like eta (for 1-ctor non-recursive structures like PUnit, Prod, Sigma)
    mov     edi, r12d
    mov     esi, r13d
    call    is_def_eq_struct_eta
    jmp     .Lde_ret

.Lde_yes:
    mov     eax, 1
    jmp     .Lde_ret
.Lde_no:
    xor     eax, eax

.Lde_ret:
    cmp     dword ptr [rbp - 48], 0
    je      .Lde_ret_nocache
    mov     edx, [rbp - 40]                             # orig_e1
    mov     r8d, [rbp - 44]                             # orig_e2
    imul    ecx, edx, 0x85EBCA6B
    imul    r9d, r8d, 0xC2B2AE35
    xor     ecx, r9d
    and     ecx, DEFEQ_SET_MASK
    shl     ecx, 5
    mov     r9,  [r15 + rcx + DEFEQ_CACHE]
    mov     r10, [r15 + rcx + DEFEQ_CACHE + 8]
    mov     [r15 + rcx + DEFEQ_CACHE + 16], r9
    mov     [r15 + rcx + DEFEQ_CACHE + 24], r10
    mov     r9d, [rip + g_cache_epoch]
    mov     [r15 + rcx + DEFEQ_CACHE],      r9d
    mov     [r15 + rcx + DEFEQ_CACHE + 4],  edx
    mov     [r15 + rcx + DEFEQ_CACHE + 8],  r8d
    mov     [r15 + rcx + DEFEQ_CACHE + 12], eax

.Lde_ret_nocache:
    add     rsp, 32
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    pop     rbp
    ret

.Lde_fast_yes:
    mov     eax, 1
    ret

# Helper: is_def_eq_nat_lit(edi=lit_nat, esi=other) -> eax (0/1)
is_def_eq_nat_lit:
    push    rbx
    push    r12
    mov     ebx, edi
    mov     r12d, esi
    call    nat_is_zero
    test    eax, eax
    jnz     .Ldenl_z
    # lit > 0: other must be App(Const(Nat.succ), x)
    mov     r8, r12
    shl     r8, 5
    cmp     dword ptr [r15 + r8 + EXPR_ARENA], EXPR_APP
    jne     .Ldenl_no
    mov     eax, [r15 + r8 + EXPR_ARENA + 4]
    mov     r9, rax
    shl     r9, 5
    cmp     dword ptr [r15 + r9 + EXPR_ARENA], EXPR_CONST
    jne     .Ldenl_no
    mov     ecx, [r15 + r9 + EXPR_ARENA + 4]
    cmp     ecx, [rip + g_name_Nat_succ]
    jne     .Ldenl_no
    mov     r12d, [r15 + r8 + EXPR_ARENA + 8]           # x
    mov     edi, ebx
    call    nat_pred
    test    eax, eax
    jz      .Ldenl_no
    mov     edi, eax
    mov     esi, r12d
    call    is_def_eq
    pop     r12
    pop     rbx
    ret
.Ldenl_z:
    mov     r8, r12
    shl     r8, 5
    cmp     dword ptr [r15 + r8 + EXPR_ARENA], EXPR_CONST
    jne     .Ldenl_no
    mov     ecx, [r15 + r8 + EXPR_ARENA + 4]
    cmp     ecx, [rip + g_name_Nat_zero]
    sete    al
    movzx   eax, al
    pop     r12
    pop     rbx
    ret
.Ldenl_no:
    xor     eax, eax
    pop     r12
    pop     rbx
    ret

# Helper: is_def_eq_lam_eta(edi=lam_e, esi=other_e) -> eax (0/1)
is_def_eq_lam_eta:
    push    rbx
    push    r12
    push    r13
    mov     r12d, edi
    mov     r13d, esi
    mov     r8, r12
    shl     r8, 5
    mov     edi, [r15 + r8 + EXPR_ARENA + 4]            # name
    mov     esi, [r15 + r8 + EXPR_ARENA + 8]            # dom
    xor     edx, edx
    mov     ecx, [r15 + r8 + EXPR_ARENA + 16]           # binfo
    call    lctx_push
    test    eax, eax
    jz      .Ldela_no
    mov     edi, eax
    call    expr_mk_fvar
    mov     ebx, eax
    mov     r8, r12
    shl     r8, 5
    mov     edi, [r15 + r8 + EXPR_ARENA + 12]           # body
    mov     esi, ebx
    call    expr_instantiate1
    push    rax
    mov     edi, r13d
    mov     esi, ebx
    call    expr_mk_app
    pop     rdi
    mov     esi, eax
    call    is_def_eq
    push    rax
    call    lctx_pop
    pop     rax
    pop     r13
    pop     r12
    pop     rbx
    ret
.Ldela_no:
    xor     eax, eax
    pop     r13
    pop     r12
    pop     rbx
    ret

# Helper: is_def_eq_struct_eta(edi=t1, esi=t2) -> eax (0/1)
# Handles Lean 4 structure eta (both 0-field Unit-like and k-field structures).
is_def_eq_struct_eta:
    push    rbx
    push    r12
    push    r13
    push    r14
    mov     r12d, edi
    mov     r13d, esi
    push    qword ptr [r15]
    push    qword ptr [r15 + 8]

    mov     edi, r12d
    call    infer_type
    test    eax, eax
    jz      .Ldese_no
    mov     edi, eax
    call    whnf
    # Unwind type of t1 to head
    sub     rsp, 64
    mov     edi, eax
    mov     rsi, rsp
    mov     edx, 16
    call    get_app_head_args
    add     rsp, 64
    mov     r8, rax
    shl     r8, 5
    cmp     dword ptr [r15 + r8 + EXPR_ARENA], EXPR_CONST
    jne     .Ldese_no
    mov     ebx, [r15 + r8 + EXPR_ARENA + 4]            # ind_name
    mov     edi, ebx
    call    env_find
    test    eax, eax
    jz      .Ldese_no
    mov     r9, rax
    shl     r9, 6
    cmp     dword ptr [r15 + r9 + DECL_ARENA], DECL_IND
    jne     .Ldese_no
    # Must be a structure: bit 2 of extra5 (is_struct) set, and NOT Prop (bit 1 == 0)
    mov     ecx, [r15 + r9 + DECL_ARENA + 44]
    test    ecx, 4
    jz      .Ldese_no
    test    ecx, 2
    jnz     .Ldese_no
    # Get unique constructor
    mov     edx, [r15 + r9 + DECL_ARENA + 36]           # ctors_off
    mov     edi, [r15 + rdx]                            # ctor_name
    call    env_find
    test    eax, eax
    jz      .Ldese_no
    mov     r10, rax
    shl     r10, 6
    mov     r14d, [r15 + r10 + DECL_ARENA + 40]         # num_fields

    # Check if t2 has the same type (for 0-field Unit-like eta, or general struct eta)
    # Restore error state before recursive is_def_eq calls
    pop     qword ptr [r15 + 8]
    pop     qword ptr [r15]

    test    r14d, r14d
    jnz     .Ldese_fields
    # 0-field structure (e.g. PUnit / Unit): equal iff types are def_eq!
    mov     edi, r12d
    call    infer_type
    test    eax, eax
    jz      .Ldese_no2
    push    rax
    mov     edi, r13d
    call    infer_type
    pop     rdi
    test    eax, eax
    jz      .Ldese_no2
    mov     esi, eax
    call    is_def_eq
    jmp     .Ldese_ret

.Ldese_fields:
    # Check that at least one of t1, t2 is a constructor application (prevents infinite recursion!)
    sub     rsp, 64
    mov     edi, r12d
    mov     rsi, rsp
    mov     edx, 16
    call    get_app_head_args
    add     rsp, 64
    mov     r8, rax
    shl     r8, 5
    cmp     dword ptr [r15 + r8 + EXPR_ARENA], EXPR_CONST
    jne     .Ldese_chk2
    mov     edi, [r15 + r8 + EXPR_ARENA + 4]
    call    env_find
    test    eax, eax
    jz      .Ldese_chk2
    mov     r9, rax
    shl     r9, 6
    cmp     dword ptr [r15 + r9 + DECL_ARENA], DECL_CTOR
    je      .Ldese_do_proj
.Ldese_chk2:
    sub     rsp, 64
    mov     edi, r13d
    mov     rsi, rsp
    mov     edx, 16
    call    get_app_head_args
    add     rsp, 64
    mov     r8, rax
    shl     r8, 5
    cmp     dword ptr [r15 + r8 + EXPR_ARENA], EXPR_CONST
    jne     .Ldese_no2
    mov     edi, [r15 + r8 + EXPR_ARENA + 4]
    call    env_find
    test    eax, eax
    jz      .Ldese_no2
    mov     r9, rax
    shl     r9, 6
    cmp     dword ptr [r15 + r9 + DECL_ARENA], DECL_CTOR
    jne     .Ldese_no2

.Ldese_do_proj:
    # Compare Proj(ebx, i, t1) == Proj(ebx, i, t2) for i = 0..r14d-1
    xor     ecx, ecx
.Ldese_ploop:
    cmp     ecx, r14d
    jae     .Ldese_yes
    push    rcx
    mov     edi, ebx
    mov     esi, ecx
    mov     edx, r12d
    call    expr_mk_proj
    push    rax
    mov     edi, ebx
    mov     esi, [rsp + 8]
    mov     edx, r13d
    call    expr_mk_proj
    pop     rdi
    mov     esi, eax
    call    is_def_eq
    pop     rcx
    test    eax, eax
    jz      .Ldese_no2
    inc     ecx
    jmp     .Ldese_ploop

.Ldese_yes:
    mov     eax, 1
    jmp     .Ldese_ret
.Ldese_no:
    pop     qword ptr [r15 + 8]
    pop     qword ptr [r15]
.Ldese_no2:
    xor     eax, eax
.Ldese_ret:
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    ret
