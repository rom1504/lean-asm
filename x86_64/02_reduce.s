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

.equ WHNF_SET_MASK,     0x1FFF      # 8,192 sets * 2 ways * 16B = 256 KiB (L2/L3-resident!)
.equ WHNF_CONST_CACHE,  0x35040000  # Dedicated closed-Const 2-way WHNF cache (2,048 sets * 32B = 64 KiB)
.equ WHNF_CONST_MASK,   0x7FF       # 2,048 sets (never evicted by App/Proj traffic!)
.equ WHNF_L2_CACHE,     0x35080000  # Adaptive L2 2-way victim WHNF cache (262,144 sets * 32B = 8 MiB)
.equ WHNF_L2_MASK,      0x3FFFF     # Active only when g_trans_app_mask > 0x3FFF (heavy rfl decls)
.equ LCTX_GEN_TABLE,    0x39C00000  # Per-depth lctx_gen table (for inlined ctx_for)
.equ DEFEQ_SET_MASK,    0xFFF       # 4,096 sets * 2 ways * 16B = 128 KiB (L2/L3-resident!)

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

.section .rodata
.align 4
.Lw_jt:
    .long .Lw_rebuild - .Lw_jt          # 0: EXPR_BVAR
    .long .Lw_fvar    - .Lw_jt          # 1: EXPR_FVAR
    .long .Lw_rebuild - .Lw_jt          # 2: EXPR_SORT
    .long .Lw_const   - .Lw_jt          # 3: EXPR_CONST
    .long .Lw_app     - .Lw_jt          # 4: EXPR_APP
    .long .Lw_lam     - .Lw_jt          # 5: EXPR_LAM
    .long .Lw_rebuild - .Lw_jt          # 6: EXPR_FORALL
    .long .Lw_let     - .Lw_jt          # 7: EXPR_LET
    .long .Lw_rebuild - .Lw_jt          # 8: EXPR_LIT_NAT
    .long .Lw_rebuild - .Lw_jt          # 9: EXPR_LIT_STR
    .long .Lw_proj    - .Lw_jt          # 10: EXPR_PROJ
    .long .Lw_mdata   - .Lw_jt          # 11: EXPR_MDATA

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
    shl     r8, 4
    movzx     r9d, byte ptr [r15 + r8 + EXPR_ARENA]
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
# Helper: lit_str_to_list(edi=lit_str) -> eax (List.cons Char (Char.ofNat ...) ...)
# Decodes UTF-8 bytes onto Work Stack A, then builds List in reverse.
# -----------------------------------------------------------------------------
lit_str_to_list:
    push    rbx
    push    r12
    push    r13
    push    r14
    push    rbp
    sub     rsp, 40                         # [rsp]=str_off, [rsp+4]=len, [rsp+8]=lvl0_off, [rsp+12]=c_char, [rsp+16]=c_ofnat, [rsp+20]=sp0, [rsp+24]=c_cons_char
    mov     r8, rdi
    shl     r8, 4
    mov     eax, [r15 + r8 + EXPR_ARENA + 4]
    mov     [rsp], eax                      # str_off
    mov     ecx, [r15 + rax]
    mov     [rsp + 4], ecx                  # len

    # Get or allocate aux_lvl0 (1 u32 zero)
    mov     eax, [rip + g_aux_lvl0]
    test    eax, eax
    jnz     .Llsl_have_lvl0
    mov     edi, 1
    call    aux_alloc
    mov     dword ptr [r15 + rax], 0
    mov     [rip + g_aux_lvl0], eax
.Llsl_have_lvl0:
    mov     [rsp + 8], eax                  # lvl0_off

    mov     edi, [rip + g_name_Char]
    xor     esi, esi
    xor     edx, edx
    call    expr_mk_const
    mov     [rsp + 12], eax                 # c_char

    mov     edi, [rip + g_name_Char_ofNat]
    xor     esi, esi
    xor     edx, edx
    call    expr_mk_const
    mov     [rsp + 16], eax                 # c_ofnat

    mov     edi, [rip + g_name_List_nil]
    mov     esi, [rsp + 8]
    mov     edx, 1
    call    expr_mk_const
    mov     edi, eax
    mov     esi, [rsp + 12]
    call    expr_mk_app
    mov     r12d, eax                       # cur = List.nil.{0} Char

    mov     r13d, [rsp + 4]                 # len
    test    r13d, r13d
    jz      .Llsl_done

    mov     eax, [rip + g_sp_a]
    mov     [rsp + 20], eax                 # sp0
    mov     r14d, [rsp]                     # str_off
    add     r14d, 4                         # bytes base
    xor     ebx, ebx                        # i = 0
.Llsl_dec:
    cmp     ebx, r13d
    jae     .Llsl_dec_done
    lea     r8d, [r14d + ebx]
    movzx   eax, byte ptr [r15 + r8]        # b0
    cmp     eax, 0x80
    jae     .Llsl_utf8_2
    inc     ebx
    jmp     .Llsl_push_cp
.Llsl_utf8_2:
    mov     ecx, eax
    and     ecx, 0xE0
    cmp     ecx, 0xC0
    jne     .Llsl_utf8_3
    lea     edx, [ebx + 1]
    cmp     edx, r13d
    jae     .Llsl_utf8_1
    movzx   ecx, byte ptr [r15 + r8 + 1]
    and     eax, 0x1F
    shl     eax, 6
    and     ecx, 0x3F
    or      eax, ecx
    add     ebx, 2
    jmp     .Llsl_push_cp
.Llsl_utf8_3:
    mov     ecx, eax
    and     ecx, 0xF0
    cmp     ecx, 0xE0
    jne     .Llsl_utf8_4
    lea     edx, [ebx + 2]
    cmp     edx, r13d
    jae     .Llsl_utf8_1
    movzx   ecx, byte ptr [r15 + r8 + 1]
    movzx   edx, byte ptr [r15 + r8 + 2]
    and     eax, 0x0F
    shl     eax, 12
    and     ecx, 0x3F
    shl     ecx, 6
    and     edx, 0x3F
    or      eax, ecx
    or      eax, edx
    add     ebx, 3
    jmp     .Llsl_push_cp
.Llsl_utf8_4:
    mov     ecx, eax
    and     ecx, 0xF8
    cmp     ecx, 0xF0
    jne     .Llsl_utf8_1
    lea     edx, [ebx + 3]
    cmp     edx, r13d
    jae     .Llsl_utf8_1
    movzx   ecx, byte ptr [r15 + r8 + 1]
    movzx   edx, byte ptr [r15 + r8 + 2]
    movzx   r9d, byte ptr [r15 + r8 + 3]
    and     eax, 0x07
    shl     eax, 18
    and     ecx, 0x3F
    shl     ecx, 12
    and     edx, 0x3F
    shl     edx, 6
    and     r9d, 0x3F
    or      eax, ecx
    or      eax, edx
    or      eax, r9d
    add     ebx, 4
    jmp     .Llsl_push_cp
.Llsl_utf8_1:
    inc     ebx
.Llsl_push_cp:
    mov     ecx, [rip + g_sp_a]
    cmp     ecx, WORK_STACK_A_MAX
    jae     .Llsl_oom
    mov     [r15 + rcx], eax
    add     ecx, 4
    mov     [rip + g_sp_a], ecx
    jmp     .Llsl_dec
.Llsl_oom:
    mov     eax, [rsp + 20]
    mov     [rip + g_sp_a], eax
    jmp     .Llsl_done

.Llsl_dec_done:
    mov     edi, [rip + g_name_List_cons]
    mov     esi, [rsp + 8]
    mov     edx, 1
    call    expr_mk_const
    mov     edi, eax
    mov     esi, [rsp + 12]
    call    expr_mk_app
    mov     [rsp + 24], eax                 # c_cons_char
    mov     ebp, [rsp + 20]                 # sp0
.Llsl_build:
    mov     ecx, [rip + g_sp_a]
    cmp     ecx, ebp
    jbe     .Llsl_done
    sub     ecx, 4
    mov     [rip + g_sp_a], ecx
    mov     edi, [r15 + rcx]                # cp
    xor     esi, esi
    call    expr_mk_lit_nat
    mov     edi, [rsp + 16]                 # c_ofnat
    mov     esi, eax
    call    expr_mk_app
    mov     esi, eax                        # ch
    mov     edi, [rsp + 24]                 # c_cons_char
    call    expr_mk_app
    mov     edi, eax
    mov     esi, r12d
    call    expr_mk_app
    mov     r12d, eax
    jmp     .Llsl_build
.Llsl_done:
    mov     eax, r12d
    add     rsp, 40
    pop     rbp
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    ret

# -----------------------------------------------------------------------------
# Helper: lit_str_to_expr(edi=lit_str) -> eax (String.ofList (...) or String.mk (...))
# -----------------------------------------------------------------------------
lit_str_to_expr:
    push    rbx
    push    r12
    sub     rsp, 8
    mov     ebx, edi
    mov     edi, [rip + g_name_String_ofList]
    call    env_find
    test    eax, eax
    jz      .Llse_mk
    mov     edi, [rip + g_name_String_ofList]
    jmp     .Llse_build
.Llse_mk:
    mov     edi, [rip + g_name_String_mk]
.Llse_build:
    xor     esi, esi
    xor     edx, edx
    call    expr_mk_const
    mov     r12d, eax
    mov     edi, ebx
    call    lit_str_to_list
    mov     edi, r12d
    mov     esi, eax
    call    expr_mk_app
    add     rsp, 8
    pop     r12
    pop     rbx
    ret

# -----------------------------------------------------------------------------
# Helper: is_def_eq_lit_str(edi=lit, esi=other) -> eax (0 or 1)
# -----------------------------------------------------------------------------
is_def_eq_lit_str:
    push    rbx
    push    r12
    sub     rsp, 8
    mov     ebx, edi                        # lit
    mov     r12d, esi                       # other
    mov     eax, esi
.Ldel_uw:
    mov     r8, rax
    shl     r8, 4
    movzx     ecx, byte ptr [r15 + r8 + EXPR_ARENA]
    cmp     ecx, EXPR_APP
    je      .Ldel_uw_next
    cmp     ecx, EXPR_MDATA
    jne     .Ldel_check
.Ldel_uw_next:
    mov     eax, [r15 + r8 + EXPR_ARENA + 4]
    jmp     .Ldel_uw
.Ldel_check:
    cmp     ecx, EXPR_CONST
    jne     .Ldel_no
    cmp     dword ptr [r15 + r8 + EXPR_ARENA + 12], 0
    jne     .Ldel_no
    mov     edi, [r15 + r8 + EXPR_ARENA + 4]
    cmp     edi, [rip + g_name_String_mk]
    je      .Ldel_expand
    cmp     edi, [rip + g_name_String_ofList]
    je      .Ldel_expand
    call    env_find
    test    eax, eax
    jz      .Ldel_no
    mov     r9, rax
    shl     r9, 6
    cmp     dword ptr [r15 + r9 + DECL_ARENA], DECL_CTOR
    jne     .Ldel_no
.Ldel_expand:
    mov     edi, ebx
    call    lit_str_to_expr
    mov     edi, eax
    mov     esi, r12d
    call    is_def_eq
    jmp     .Ldel_ret
.Ldel_no:
    xor     eax, eax
.Ldel_ret:
    add     rsp, 8
    pop     r12
    pop     rbx
    ret

# -----------------------------------------------------------------------------
# Helper: list_materialize_nat(edi=major_w) -> eax (concrete List.cons LitNat... or 0)
# Materializes a closed concrete List Nat (up to 4096 elems) for jit_try_listrec.
# -----------------------------------------------------------------------------
list_materialize_nat:
    mov     r8, rdi
    shl     r8, 4
    cmp     byte ptr [r15 + r8 + EXPR_ARENA + 2], 0   # lbr == 0?
    jne     .Llmn_ret0
    test    byte ptr [r15 + r8 + EXPR_ARENA + 1], 1   # has_fvar == 0?
    jnz     .Llmn_ret0
    push    rbx
    push    r12
    push    r13
    push    r14
    push    rbp
    sub     rsp, 32                                     # [rsp]=orig, [rsp+4]=cons_alpha, [rsp+8]=nil_expr, [rsp+12]=tl
    mov     [rsp], edi                                  # orig major_w
    mov     r12d, edi                                   # cur
    mov     r13d, [rip + g_sp_b]                        # sp_b0
    xor     r14d, r14d                                  # count = 0
    xor     ebx, ebx                                    # dirty = 0
.Llmn_loop:
    xor     ebp, ebp                                    # tried_whnf = 0
.Llmn_chk:
    mov     r8, r12
    shl     r8, 4
    cmp     byte ptr [r15 + r8 + EXPR_ARENA], EXPR_APP
    jne     .Llmn_need_whnf
    mov     eax, [r15 + r8 + EXPR_ARENA + 4]            # fn1
    mov     r9, rax
    shl     r9, 4
    movzx     ecx, byte ptr [r15 + r9 + EXPR_ARENA]
    cmp     ecx, EXPR_CONST
    je      .Llmn_chk_nil
    cmp     ecx, EXPR_APP
    jne     .Llmn_need_whnf
    # fn1 = App(fn2, hd), cur = App(fn1, tl)
    mov     edx, [r15 + r9 + EXPR_ARENA + 4]            # fn2 = App(Const(List.cons), alpha)
    mov     r10, rdx
    shl     r10, 4
    cmp     byte ptr [r15 + r10 + EXPR_ARENA], EXPR_APP
    jne     .Llmn_need_whnf
    mov     esi, [r15 + r10 + EXPR_ARENA + 4]           # fn3 = Const(List.cons)
    mov     r11, rsi
    shl     r11, 4
    cmp     byte ptr [r15 + r11 + EXPR_ARENA], EXPR_CONST
    jne     .Llmn_need_whnf
    mov     ecx, [r15 + r11 + EXPR_ARENA + 4]
    cmp     ecx, [rip + g_name_List_cons]
    jne     .Llmn_need_whnf
    # Matched List.cons! edx = cons_alpha, [r15+r9+EXPR_ARENA+8] = hd, [r15+r8+EXPR_ARENA+8] = tl
    mov     [rsp + 4], edx
    mov     eax, [r15 + r8 + EXPR_ARENA + 8]
    mov     [rsp + 12], eax                             # tl
    cmp     r14d, 4096
    jae     .Llmn_fail
    mov     edi, [r15 + r9 + EXPR_ARENA + 8]            # hd
    mov     r10, rdi
    shl     r10, 4
    movzx     ecx, byte ptr [r15 + r10 + EXPR_ARENA]
    cmp     ecx, EXPR_LIT_NAT
    je      .Llmn_hd_lit
    cmp     ecx, EXPR_CONST
    jne     .Llmn_hd_whnf
    mov     eax, [r15 + r10 + EXPR_ARENA + 4]
    cmp     eax, [rip + g_name_Nat_zero]
    je      .Llmn_hd_ok
.Llmn_hd_whnf:
    cmp     byte ptr [r15 + r10 + EXPR_ARENA + 2], 0  # hd closed?
    jne     .Llmn_fail
    test    byte ptr [r15 + r10 + EXPR_ARENA + 1], 1
    jnz     .Llmn_fail
    call    whnf
    mov     ebx, 1                                      # dirty = 1
    mov     edi, eax
    mov     r10, rdi
    shl     r10, 4
    movzx     ecx, byte ptr [r15 + r10 + EXPR_ARENA]
    cmp     ecx, EXPR_LIT_NAT
    je      .Llmn_hd_lit
    cmp     ecx, EXPR_CONST
    jne     .Llmn_fail
    mov     eax, [r15 + r10 + EXPR_ARENA + 4]
    cmp     eax, [rip + g_name_Nat_zero]
    jne     .Llmn_fail
    jmp     .Llmn_hd_ok
.Llmn_hd_lit:
    cmp     dword ptr [r15 + r10 + EXPR_ARENA + 12], 0  # u64 inline only
    jne     .Llmn_fail
.Llmn_hd_ok:
    mov     ecx, [rip + g_sp_b]
    cmp     ecx, 0x3BFFFFF0
    jae     .Llmn_fail
    mov     [r15 + rcx], edi
    add     ecx, 4
    mov     [rip + g_sp_b], ecx
    inc     r14d
    mov     r12d, [rsp + 12]                            # cur = tl
    jmp     .Llmn_loop
.Llmn_chk_nil:
    mov     eax, [r15 + r9 + EXPR_ARENA + 4]
    cmp     eax, [rip + g_name_List_nil]
    jne     .Llmn_need_whnf
    mov     [rsp + 8], r12d                             # nil_expr
    jmp     .Llmn_done_walk
.Llmn_need_whnf:
    test    ebp, ebp
    jnz     .Llmn_fail
    mov     ebp, 1
    cmp     byte ptr [r15 + r8 + EXPR_ARENA + 2], 0   # cur closed?
    jne     .Llmn_fail
    test    byte ptr [r15 + r8 + EXPR_ARENA + 1], 1
    jnz     .Llmn_fail
    mov     edi, r12d
    call    whnf
    mov     r12d, eax
    mov     ebx, 1                                      # dirty = 1
    jmp     .Llmn_chk
.Llmn_done_walk:
    test    r14d, r14d
    jz      .Llmn_fail
    test    ebx, ebx
    jnz     .Llmn_rebuild
    mov     [rip + g_sp_b], r13d
    mov     eax, [rsp]                                  # already concrete!
    jmp     .Llmn_ret
.Llmn_rebuild:
    mov     r12d, [rsp + 8]                             # acc = nil_expr
.Llmn_reb_lp:
    mov     ecx, [rip + g_sp_b]
    cmp     ecx, r13d
    jbe     .Llmn_reb_done
    sub     ecx, 4
    mov     [rip + g_sp_b], ecx
    mov     esi, [r15 + rcx]                            # hd_w
    mov     edi, [rsp + 4]                              # cons_alpha
    call    expr_mk_app
    mov     edi, eax
    mov     esi, r12d
    call    expr_mk_app
    mov     r12d, eax
    jmp     .Llmn_reb_lp
.Llmn_reb_done:
    mov     eax, r12d
    jmp     .Llmn_ret
.Llmn_fail:
    mov     [rip + g_sp_b], r13d
    xor     eax, eax
.Llmn_ret:
    add     rsp, 32
    pop     rbp
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    ret
.Llmn_ret0:
    xor     eax, eax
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
    shl     r8, 4
    movzx     ecx, byte ptr [r15 + r8 + EXPR_ARENA]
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
    shl     r9, 4
    cmp     byte ptr [r15 + r9 + EXPR_ARENA], EXPR_CONST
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
    # Fast-reject if either operand is directly a non-let FVar (avoids evaluating
    # arg0 like `Nat.rec ... 0xFFFFFFFE` when arg1 is an opaque free variable!)
    mov     r8d, ebx
    shl     r8, 4
    cmp     byte ptr [r15 + r8 + EXPR_ARENA], EXPR_FVAR
    jne     .Ltrn_chk_fv1
    mov     eax, [r15 + r8 + EXPR_ARENA + 4]
    shl     rax, 4
    cmp     dword ptr [r15 + rax + LCTX_ARENA + 4], 0
    je      .Ltrn_fail
.Ltrn_chk_fv1:
    mov     r8d, r13d
    shl     r8, 4
    cmp     byte ptr [r15 + r8 + EXPR_ARENA], EXPR_FVAR
    jne     .Ltrn_go
    mov     eax, [r15 + r8 + EXPR_ARENA + 4]
    shl     rax, 4
    cmp     dword ptr [r15 + rax + LCTX_ARENA + 4], 0
    je      .Ltrn_fail
.Ltrn_go:
    # Evaluate arg1 BEFORE arg0! In `Nat.mul c 0xFFFFFFFF -> Nat.add (Nat.rec ... 0xFFFFFFFE) c`,
    # arg1 (`c`) fails expr_to_nat_lit in O(1) without ever descending into the 4B-step Nat.rec!
    mov     edi, r13d
    call    expr_to_nat_lit
    test    eax, eax
    jz      .Ltrn_fail
    mov     r13d, eax
    mov     edi, ebx
    call    expr_to_nat_lit
    test    eax, eax
    jz      .Ltrn_fail
    mov     ebx, eax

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
    # Zero-overhead fast-return for already-WHNF head tags (before pushing any regs!)
    # BVar(0), Sort(2), Lam(5), Forall(6), LitNat(8), LitStr(9) => 0x365
    # Plus Const(3) when unfold_delta == 0 => 0x36D
    mov     r8d, edi
    shl     r8, 4
    movzx     ecx, byte ptr [r15 + r8 + EXPR_ARENA]
    mov     eax, 0x36D
    test    esi, esi
    jz      .Lw_fast_chk
    mov     eax, 0x365
.Lw_fast_chk:
    bt      eax, ecx
    jc      .Lw_fast_ret
    # Non-let FVar(1) is already in WHNF — skip stack frame & WHNF_CACHE pollution!
    cmp     ecx, EXPR_FVAR
    jne     .Lw_try_cache
    mov     eax, [r15 + r8 + EXPR_ARENA + 4]
    shl     rax, 4
    cmp     dword ptr [r15 + rax + LCTX_ARENA + 4], 0
    jne     .Lw_try_cache
.Lw_fast_ret:
    mov     eax, edi
    ret

.Lw_try_cache:
    # Frameless WHNF_CACHE / WHNF_CONST_CACHE (+ L2) lookup BEFORE pushing any callee-saved regs!
    # Invariant: edi = e, esi = unfold_delta, r8 = e << 4, ecx = tag. Preserves edi, esi.
    mov     edx, -1
    test    esi, esi
    jz      .Lw_slow
    # Inlined ctx_for(e) using already-computed r8 = e << 4 -> edx = cache_gen
    xor     edx, edx
    mov     r9d, [rip + g_lctx_sp]
    test    r9d, r9d
    jz      .Lw_fr_cg_ok
    movzx   eax, byte ptr [r15 + r8 + EXPR_ARENA + 3]   # small_max_fvar (0..254, 255=Cold)
    test    eax, eax
    jz      .Lw_fr_cg_ok
    cmp     eax, 255
    je      .Lw_fr_cg_cold
.Lw_fr_cg_have:
    cmp     eax, r9d
    ja      .Lw_fr_cg_cur
    mov     edx, [r15 + rax * 4 + LCTX_GEN_TABLE]
.Lw_fr_cg_ok:
    imul    eax, edi, 0x9E3779B9
    imul    r9d, edx, 0x85EBCA6B
    xor     eax, r9d
    mov     r9d, eax
    shr     r9d, 16
    xor     eax, r9d
    mov     r11d, eax                   # save unmasked hash for L2 victim cache probe
    test    edx, edx
    jnz     .Lw_lu_main
    cmp     ecx, EXPR_CONST             # ecx already holds tag!
    jne     .Lw_lu_main
    and     eax, WHNF_CONST_MASK
    shl     eax, 5
    add     eax, WHNF_CONST_CACHE
    jmp     .Lw_lu_go
.Lw_lu_main:
    and     eax, WHNF_SET_MASK
    shl     eax, 5                      # set * 32B
    add     eax, WHNF_CACHE
.Lw_lu_go:
    mov     ecx, [rip + g_cache_epoch]
    shl     ecx, 1                      # persistent epoch (even)
    mov     r9d, [rip + g_trans_epoch]
    lea     r9d, [r9d * 2 + 1]          # transient epoch (odd)
    # Way 0 (MRU)
    cmp     [r15 + rax + 4], edi
    jne     .Lw_lu_w1
    cmp     [r15 + rax + 12], edx
    jne     .Lw_lu_w1
    mov     r10d, [r15 + rax]
    cmp     r10d, ecx
    je      .Lw_fr_hit0
    cmp     r10d, r9d
    je      .Lw_fr_hit0
.Lw_lu_w1:
    cmp     [r15 + rax + 20], edi
    jne     .Lw_l1_miss
    cmp     [r15 + rax + 28], edx
    jne     .Lw_l1_miss
    mov     r10d, [r15 + rax + 16]
    cmp     r10d, ecx
    je      .Lw_fr_hit1
    cmp     r10d, r9d
    je      .Lw_fr_hit1
.Lw_l1_miss:
    # Adaptive L2 victim cache probe (cold out-of-line; ONLY active when g_trans_app_mask > 0xFFFF)
    cmp     dword ptr [rip + g_trans_app_mask], 0xFFFF
    ja      .Lw_lu_l2
    jmp     .Lw_slow
.Lw_fr_hit0:
    mov     eax, [r15 + rax + 8]
    ret
.Lw_fr_hit1:
    mov     eax, [r15 + rax + 24]
    ret

.Lw_slow:
    push    rbp
    mov     rbp, rsp
    push    rbx
    push    r12
    push    r13
    push    r14
    sub     rsp, 48
    # [rbp-40] = orig_e, [rbp-44] = unfold_delta, [rbp-48] = sp_base
    # [rbp-52] = cache_gen (0 if closed, g_lctx_gen if has_fvar, -1 if whnf_core)
    mov     [rbp - 40], edi
    mov     [rbp - 44], esi
    mov     [rbp - 52], edx
    mov     r12d, edi                   # cur e

.Lw_init_sp:
    mov     eax, [rip + g_sp_a]
    mov     [rbp - 48], eax             # sp_base
    mov     dword ptr [rbp - 64], 0     # did_reduce = 0
    jmp     .Lw_loop_entry

.align 16
.Lw_loop:
    mov     dword ptr [rbp - 64], 1     # any return to .Lw_loop means a reduction occurred
.Lw_loop_entry:
    mov     r8, r12
    shl     r8, 4
    movzx     eax, byte ptr [r15 + r8 + EXPR_ARENA]
    # Hybrid hot-tag direct dispatch (avoids Ivy Bridge indirect-jump BTB thrash!)
    cmp     eax, EXPR_APP
    je      .Lw_app
    cmp     eax, EXPR_CONST
    je      .Lw_const
    cmp     eax, EXPR_LAM
    je      .Lw_lam
.Lw_dispatch:
    lea     rcx, [rip + .Lw_jt]
    movsxd  rdx, dword ptr [rcx + rax * 4]
    add     rdx, rcx
    jmp     rdx

.align 16
.Lw_mdata:
    mov     r12d, [r15 + r8 + EXPR_ARENA + 4]
    jmp     .Lw_loop

.align 16
.Lw_app:
    # Tight register-only App spine unwind loop (zero g_sp_a memory RMW per App!)
    mov     ecx, [rip + g_sp_a]
.Lw_app_loop:
    cmp     ecx, WORK_STACK_A_MAX
    jae     .Lw_stack_oom
    mov     edx, [r15 + r8 + EXPR_ARENA + 8]    # arg
    mov     [r15 + rcx], edx
    add     ecx, 4
    mov     r12d, [r15 + r8 + EXPR_ARENA + 4]   # fn
    mov     r8, r12
    shl     r8, 4
    movzx     eax, byte ptr [r15 + r8 + EXPR_ARENA]
    cmp     eax, EXPR_APP
    je      .Lw_app_loop
    mov     [rip + g_sp_a], ecx                 # flush g_sp_a ONCE at spine head!
    cmp     eax, EXPR_CONST
    je      .Lw_const
    cmp     eax, EXPR_LAM
    je      .Lw_lam
    jmp     .Lw_dispatch

.align 16
.Lw_lam:
    # Batched beta reduction: peel up to 64 consecutive Lams while spine is non-empty!
    mov     ecx, [rip + g_sp_a]
    cmp     ecx, [rbp - 48]
    jbe     .Lw_rebuild
    # Live JIT hook for deep closed Nat-valued beta chains (e.g. deep_clos_beta_500)
    # Inline quick filter: lam closed (lbr==0 && has_fvar==0) & lam.dom == Const(Nat)
    test    dword ptr [r15 + r8 + EXPR_ARENA], 0x00FF0100
    jnz     .Lw_lam_no_jit
    mov     eax, [r15 + r8 + EXPR_ARENA + 8]    # lam.dom
    shl     rax, 4
    cmp     byte ptr [r15 + rax + EXPR_ARENA], EXPR_CONST
    jne     .Lw_lam_no_jit
    mov     eax, [r15 + rax + EXPR_ARENA + 4]
    cmp     eax, [rip + g_name_Nat]
    jne     .Lw_lam_no_jit
    cmp     dword ptr [rip + g_jit_disabled], 0
    jne     .Lw_lam_no_jit
    mov     esi, [r15 + rcx - 4]                # top arg
    mov     edi, r12d                           # lam_e
    call    jit_try_beta
    test    eax, eax
    jz      .Lw_lam_no_jit
    sub     dword ptr [rip + g_sp_a], 4
    mov     r12d, eax
    jmp     .Lw_loop
.Lw_lam_no_jit:
    mov     ecx, [rip + g_sp_a]
    sub     rsp, 256
    xor     edx, edx                            # k = 0
.Lw_lam_peel:
    cmp     edx, 64
    jae     .Lw_lam_inst
    cmp     ecx, [rbp - 48]
    jbe     .Lw_lam_inst
    mov     r8, r12
    shl     r8, 4
    cmp     byte ptr [r15 + r8 + EXPR_ARENA], EXPR_LAM
    jne     .Lw_lam_inst
    sub     ecx, 4
    mov     eax, [r15 + rcx]
    mov     [rsp + rdx * 4], eax                # args[k] = popped spine arg
    mov     r12d, [r15 + r8 + EXPR_ARENA + 12]  # body
    inc     edx
    jmp     .Lw_lam_peel
.Lw_lam_inst:
    mov     [rip + g_sp_a], ecx
    # Fast-path closed body (lbr == 0) or direct BVar(j < k): zero call overhead!
    mov     r8, r12
    shl     r8, 4
    cmp     byte ptr [r15 + r8 + EXPR_ARENA + 2], 0
    je      .Lw_lam_done_fast
    cmp     byte ptr [r15 + r8 + EXPR_ARENA], EXPR_BVAR
    jne     .Lw_lam_call_inst
    mov     eax, [r15 + r8 + EXPR_ARENA + 4]    # bvar idx
    cmp     eax, edx
    jae     .Lw_lam_call_inst
    mov     ecx, edx
    dec     ecx
    sub     ecx, eax
    mov     r12d, [rsp + rcx * 4]
.Lw_lam_done_fast:
    add     rsp, 256
    jmp     .Lw_loop
.Lw_lam_call_inst:
    # Spine-Fused Beta Reduction: if body is App(...), peel outer App spine directly onto WORK_STACK_A
    # without allocating dead intermediate App nodes in EXPR_ARENA / TRANS_APP_HT!
    cmp     byte ptr [r15 + r8 + EXPR_ARENA], EXPR_APP
    jne     .Lw_lam_call_inst_plain
    mov     ebx, edx                            # ebx = k (1..64)
    mov     r13d, [rip + g_sp_a]                # r13d = sp_a
    mov     eax, [rip + g_sl_epoch]
    inc     eax
    cmp     eax, 2
    jae     .Lw_lam_ep_ok
    mov     eax, 2
.Lw_lam_ep_ok:
    mov     [rip + g_sl_epoch], eax
.Lw_lam_spine_lp:
    cmp     r13d, WORK_STACK_A_MAX
    jae     .Lw_lam_stack_oom
    mov     edi, [r15 + r8 + EXPR_ARENA + 8]    # arg
    mov     r12d, [r15 + r8 + EXPR_ARENA + 4]   # fn
    mov     r9d, edi
    shl     r9, 4
    cmp     byte ptr [r15 + r9 + EXPR_ARENA + 2], 0
    je      .Lw_lam_sp_push
    cmp     byte ptr [r15 + r9 + EXPR_ARENA], EXPR_BVAR
    jne     .Lw_lam_sp_inst
    mov     eax, [r15 + r9 + EXPR_ARENA + 4]
    cmp     eax, ebx
    jae     .Lw_lam_sp_inst
    mov     ecx, ebx
    dec     ecx
    sub     ecx, eax
    mov     edi, [rsp + rcx * 4]
    jmp     .Lw_lam_sp_push
.Lw_lam_sp_inst:
    mov     rsi, rsp
    mov     edx, ebx
    xor     ecx, ecx
    call    expr_inst_rev_rec
    mov     edi, eax
.Lw_lam_sp_push:
    mov     [r15 + r13], edi
    add     r13d, 4
    mov     r8, r12
    shl     r8, 4
    cmp     byte ptr [r15 + r8 + EXPR_ARENA], EXPR_APP
    je      .Lw_lam_spine_lp
    mov     [rip + g_sp_a], r13d
    cmp     byte ptr [r15 + r8 + EXPR_ARENA + 2], 0
    je      .Lw_lam_done_fast
    cmp     byte ptr [r15 + r8 + EXPR_ARENA], EXPR_BVAR
    jne     .Lw_lam_sp_head_inst
    mov     eax, [r15 + r8 + EXPR_ARENA + 4]
    cmp     eax, ebx
    jae     .Lw_lam_sp_head_inst
    mov     ecx, ebx
    dec     ecx
    sub     ecx, eax
    mov     r12d, [rsp + rcx * 4]
    jmp     .Lw_lam_done_fast
.Lw_lam_sp_head_inst:
    mov     edi, r12d
    mov     rsi, rsp
    mov     edx, ebx
    xor     ecx, ecx
    call    expr_inst_rev_rec
    add     rsp, 256
    mov     r12d, eax
    jmp     .Lw_loop
.Lw_lam_stack_oom:
    mov     [rip + g_sp_a], r13d
    add     rsp, 256
    jmp     .Lw_stack_oom
.Lw_lam_call_inst_plain:
    mov     edi, r12d
    mov     rsi, rsp
    # edx = k >= 1
    call    expr_instantiate_rev
    add     rsp, 256
    mov     r12d, eax
    jmp     .Lw_loop

.Lw_let:
    mov     rdi, [rip + g_expr_cold]
    mov     r12d, [rdi + r8]                    # body
    mov     eax, [r15 + r8 + EXPR_ARENA + 12]   # val
    sub     rsp, 256
    mov     [rsp], eax                          # args[0] = val
    mov     edx, 1                              # k = 1
    mov     ecx, [rip + g_sp_a]
    jmp     .Lw_lam_inst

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
    # Live JIT hook for Prod.fst/snd of hot pair-valued Nat.rec (e.g. fibPair n)!
    # Inline quick filter: sname == Prod && idx <= 1 && closed
    cmp     ebx, [rip + g_name_Prod]
    jne     .Lw_proj_no_jit
    cmp     r13d, 1
    ja      .Lw_proj_no_jit
    test    dword ptr [r15 + r8 + EXPR_ARENA], 0x00FF0100
    jnz     .Lw_proj_no_jit
    cmp     dword ptr [rip + g_jit_disabled], 0
    jne     .Lw_proj_no_jit
    push    rdi
    mov     edx, edi
    mov     edi, ebx
    mov     esi, r13d
    call    jit_try_proj
    pop     rdi
    test    eax, eax
    jz      .Lw_proj_no_jit
    mov     r12d, eax
    jmp     .Lw_loop
.Lw_proj_no_jit:
    call    whnf
    # If struct_w is LitStr, expand to String.ofList/String.mk and WHNF
    mov     r8, rax
    shl     r8, 4
    cmp     byte ptr [r15 + r8 + EXPR_ARENA], EXPR_LIT_STR
    jne     .Lw_proj_not_str
    push    rax
    mov     edi, [rip + g_name_String_ofList]
    call    env_find
    pop     rdi
    test    eax, eax
    jz      .Lw_proj_str_old
    call    lit_str_to_expr
    mov     edi, eax
    call    whnf
    jmp     .Lw_proj_not_str
.Lw_proj_str_old:
    test    r13d, r13d
    jnz     .Lw_rebuild
    call    lit_str_to_list
    mov     r12d, eax
    jmp     .Lw_loop
.Lw_proj_not_str:
    # AOT register-peeled fast path for Prod.0 / Prod.1 on Prod.mk _ _ x y (Lab 5 Exp D.2)
    cmp     ebx, [rip + g_name_Prod]
    jne     .Lw_proj_generic
    cmp     r13d, 1
    ja      .Lw_proj_generic
    mov     ecx, [rip + g_name_Prod_fst]
    lea     rdx, [rip + g_hot_const_handler]
    cmp     qword ptr [rdx + rcx * 8], 0
    je      .Lw_proj_generic
    mov     r8, rax
    shl     r8, 4
    cmp     byte ptr [r15 + r8 + EXPR_ARENA], EXPR_APP
    jne     .Lw_proj_generic
    mov     r10d, [r15 + r8 + EXPR_ARENA + 8]   # y
    mov     edx, [r15 + r8 + EXPR_ARENA + 4]    # f1
    shl     rdx, 4
    cmp     byte ptr [r15 + rdx + EXPR_ARENA], EXPR_APP
    jne     .Lw_proj_generic
    mov     r9d, [r15 + rdx + EXPR_ARENA + 8]   # x
    mov     edx, [r15 + rdx + EXPR_ARENA + 4]   # f2
    shl     rdx, 4
    cmp     byte ptr [r15 + rdx + EXPR_ARENA], EXPR_APP
    jne     .Lw_proj_generic
    mov     edx, [r15 + rdx + EXPR_ARENA + 4]   # f3
    shl     rdx, 4
    cmp     byte ptr [r15 + rdx + EXPR_ARENA], EXPR_APP
    jne     .Lw_proj_generic
    mov     edx, [r15 + rdx + EXPR_ARENA + 4]   # f4
    shl     rdx, 4
    cmp     byte ptr [r15 + rdx + EXPR_ARENA], EXPR_CONST
    jne     .Lw_proj_generic
    mov     ecx, [rip + g_name_Prod_mk]
    cmp     [r15 + rdx + EXPR_ARENA + 4], ecx
    jne     .Lw_proj_generic
    test    r13d, r13d
    cmovnz  r9d, r10d
    mov     r12d, r9d
    jmp     .Lw_loop

.Lw_proj_generic:
    # Unwind struct_w into head + args on stack (up to 64 args)
    sub     rsp, 256
    mov     edi, eax
    mov     rsi, rsp
    mov     edx, 64
    call    get_app_head_args
    # eax = head, edx = nargs
    mov     r8, rax
    shl     r8, 4
    cmp     byte ptr [r15 + r8 + EXPR_ARENA], EXPR_CONST
    jne     .Lw_proj_stuck
    mov     edi, [r15 + r8 + EXPR_ARENA + 4]    # ctor_name
    cmp     edi, [rip + g_par_n2d_ready]
    jae     .Lw_proj_env_slow
    mov     eax, [r15 + rdi * 4 + 0x7E000000]
    test    eax, eax
    jnz     .Lw_proj_have_d
    jmp     .Lw_proj_stuck
.Lw_proj_env_slow:
    push    rdx
    call    env_find
    pop     rdx
    test    eax, eax
    jz      .Lw_proj_stuck
.Lw_proj_have_d:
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
    # Const(name=a, lvls_off=b, lvls_len=c, cached_decl=d)
    mov     ebx, [r15 + r8 + EXPR_ARENA + 4]    # name
    # AOT Direct-Threaded Hot Reduction Dispatch (Lab 5 Exp D.2: zero RWX/TCB!)
    cmp     ebx, 64
    jae     .Lw_const_normal
    lea     rax, [rip + g_hot_const_handler]
    mov     rax, [rax + rbx * 8]
    test    rax, rax
    jz      .Lw_const_normal
    jmp     rax

.Lw_const_normal:
    cmp     ebx, [rip + g_par_n2d_ready]
    jae     .Lw_const_env_slow
    mov     eax, [r15 + rbx * 4 + 0x7E000000]
    test    eax, eax
    jnz     .Lw_const_have_d
    jmp     .Lw_rebuild
.Lw_const_env_slow:
    mov     edi, ebx
    call    env_find
    test    eax, eax
    jz      .Lw_rebuild
.Lw_const_have_d:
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
    # Quick filter: all Nat.* ops have pre-interned name ID <= g_name_Nat_shiftRight!
    cmp     ebx, [rip + g_name_Nat_shiftRight]
    ja      .Lw_def_unfold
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
    shl     r8, 4
    mov     ecx, [r15 + r8 + EXPR_ARENA + 12]           # lvls_len
    test    ecx, ecx
    jz      .Lw_def_nolvl
    mov     esi, [r15 + r9 + DECL_ARENA + 8]            # lparams_off
    mov     edx, [r15 + r8 + EXPR_ARENA + 8]            # lvls_off
    call    expr_subst_levels
    mov     r12d, eax
    jmp     .Lw_loop
.Lw_def_nolvl:
    mov     r12d, edi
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
    shl     r8, 4
    cmp     byte ptr [r15 + r8 + EXPR_ARENA], EXPR_CONST
    jne     .Lw_quot_stuck
    mov     ecx, [r15 + r8 + EXPR_ARENA + 4]
    cmp     ecx, [rip + g_name_Quot_mk]
    jne     .Lw_quot_stuck
    # Reduce: App(f, a) where a = margs[2] — push a directly onto WORK_STACK_A (0 expr_mk_app!)
    mov     esi, [rsp + 8]                              # a = margs[2]
    add     rsp, 64
    mov     edx, [rip + g_sp_a]
    mov     r12d, [r15 + rdx - 16]                      # f = args[3]
    sub     edx, 20                                     # pop 6 args, push 1 arg (a)
    mov     [r15 + rdx - 4], esi                        # top of spine = a
    mov     [rip + g_sp_a], edx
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

    # Live JIT hook for hot closed scalar Nat.rec (motive : Nat -> Nat, major = LitNat >= 16)
    cmp     eax, 3                                      # major_idx == 3 (Nat.rec)?
    jne     .Lw_rec_no_jit
    mov     r8d, edi
    shl     r8, 4
    cmp     byte ptr [r15 + r8 + EXPR_ARENA], EXPR_LIT_NAT
    jne     .Lw_rec_no_jit
    cmp     dword ptr [rip + g_jit_disabled], 0
    jne     .Lw_rec_no_jit
    push    rdi                                         # save major
    mov     edx, [rip + g_sp_a]
    mov     esi, [r15 + rdx - 4]                        # arg0 = motive
    mov     ecx, [r15 + rdx - 12]                       # arg2 = succ_case
    mov     edx, [r15 + rdx - 8]                        # arg1 = zero_case
    mov     r8d, edi                                    # arg3 = major
    mov     edi, r12d                                   # head_const
    call    jit_try_natrec
    pop     rdi
    test    eax, eax
    jz      .Lw_rec_no_jit
    sub     dword ptr [rip + g_sp_a], 16                # pop 4 args
    mov     r12d, eax
    jmp     .Lw_loop
.Lw_rec_no_jit:
    mov     r9, r13
    shl     r9, 6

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
    call    infer_type_only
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
    shl     r8, 4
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
    call    infer_type_only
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
    # Live JIT hook for List.rec (scalar 5-arg and higher-order foldl 6-arg)
    cmp     dword ptr [rip + g_jit_disabled], 0
    jne     .Lw_rec_no_listjit
    mov     r8, r12
    shl     r8, 4
    mov     ecx, [r15 + r8 + EXPR_ARENA + 4]            # head const name
    cmp     ecx, [rip + g_name_List_rec_id]
    jne     .Lw_rec_no_listjit
    mov     r8, rax
    shl     r8, 4
    cmp     byte ptr [r15 + r8 + EXPR_ARENA], EXPR_APP
    jne     .Lw_rec_no_listjit
    mov     edx, [rip + g_sp_a]
    mov     ecx, [r15 + rdx - 8]                        # arg1 = motive
    mov     r8, rcx
    shl     r8, 4
    cmp     byte ptr [r15 + r8 + EXPR_ARENA], EXPR_LAM
    jne     .Lw_rec_no_listjit
    mov     ecx, [r15 + r8 + EXPR_ARENA + 12]           # motive.body
    mov     r8, rcx
    shl     r8, 4
    movzx     r9d, byte ptr [r15 + r8 + EXPR_ARENA]                # motive.body.tag
    cmp     r9d, EXPR_CONST
    je      .Lw_rec_lj_chk5
    cmp     r9d, EXPR_FORALL
    jne     .Lw_rec_no_listjit
    mov     ecx, [rip + g_sp_a]
    sub     ecx, [rbp - 48]
    shr     ecx, 2
    cmp     ecx, 6
    jb      .Lw_rec_no_listjit
    mov     ecx, [r15 + r8 + EXPR_ARENA + 8]            # dom
    mov     r10, rcx
    shl     r10, 4
    cmp     byte ptr [r15 + r10 + EXPR_ARENA], EXPR_CONST
    jne     .Lw_rec_no_listjit
    mov     ecx, [r15 + r10 + EXPR_ARENA + 4]
    cmp     ecx, [rip + g_name_Nat]
    jne     .Lw_rec_no_listjit
    mov     ecx, [r15 + r8 + EXPR_ARENA + 12]           # cod
    mov     r10, rcx
    shl     r10, 4
    cmp     byte ptr [r15 + r10 + EXPR_ARENA], EXPR_CONST
    jne     .Lw_rec_no_listjit
    mov     ecx, [r15 + r10 + EXPR_ARENA + 4]
    cmp     ecx, [rip + g_name_Nat]
    jne     .Lw_rec_no_listjit
    mov     ebx, 6
    jmp     .Lw_rec_lj_build
.Lw_rec_lj_chk5:
    mov     ecx, [r15 + r8 + EXPR_ARENA + 4]
    cmp     ecx, [rip + g_name_Nat]
    jne     .Lw_rec_no_listjit
    mov     ebx, 5
.Lw_rec_lj_build:
    sub     rsp, 16
    mov     [rsp], eax                                  # save major_w
    mov     edi, eax
    call    list_materialize_nat
    test    eax, eax
    jz      .Lw_rec_lj_miss
    mov     [rsp + 4], eax                              # materialized list_expr
    mov     edx, [rip + g_sp_a]
    mov     edi, r12d                                   # List.rec
    mov     esi, [r15 + rdx - 4]                        # arg0 = alpha
    call    expr_mk_app
    mov     edx, [rip + g_sp_a]
    mov     edi, eax
    mov     esi, [r15 + rdx - 8]                        # arg1 = motive
    call    expr_mk_app
    mov     edx, [rip + g_sp_a]
    mov     edi, eax
    mov     esi, [r15 + rdx - 12]                       # arg2 = nil_case
    call    expr_mk_app
    mov     edx, [rip + g_sp_a]
    mov     edi, eax
    mov     esi, [r15 + rdx - 16]                       # arg3 = cons_case
    call    expr_mk_app
    mov     edi, eax
    mov     esi, [rsp + 4]                              # arg4 = materialized list
    call    expr_mk_app
    cmp     ebx, 6
    jne     .Lw_rec_lj_call
    mov     edx, [rip + g_sp_a]
    mov     edi, eax
    mov     esi, [r15 + rdx - 24]                       # arg5 = init_acc
    call    expr_mk_app
.Lw_rec_lj_call:
    mov     edi, eax
    call    jit_try_listrec
    test    eax, eax
    jz      .Lw_rec_lj_miss
    add     rsp, 16
    shl     ebx, 2                                      # 20 or 24 bytes
    sub     [rip + g_sp_a], ebx
    mov     r12d, eax
    jmp     .Lw_loop
.Lw_rec_lj_miss:
    mov     eax, [rsp]
    add     rsp, 16
.Lw_rec_no_listjit:
    # If major_w is LitStr, expand to String.ofList/String.mk and WHNF
    mov     r8, rax
    shl     r8, 4
    cmp     byte ptr [r15 + r8 + EXPR_ARENA], EXPR_LIT_STR
    jne     .Lw_rec_not_str
    mov     edi, eax
    call    lit_str_to_expr
    mov     edi, eax
    call    whnf
.Lw_rec_not_str:
    mov     [rbp - 60], eax                             # save major_w (NOT unreduced major!) for struct eta
    # Unwind major_w into margs on stack (up to 64 args)
    sub     rsp, 256
    mov     r8, rax
    shl     r8, 4
    movzx     ecx, byte ptr [r15 + r8 + EXPR_ARENA]
    cmp     ecx, EXPR_LIT_NAT
    je      .Lw_rec_lit_nat

    mov     edi, eax
    mov     rsi, rsp
    mov     edx, 64
    call    get_app_head_args
    # eax = mhead, edx = m_nargs
    mov     r8, rax
    shl     r8, 4
    cmp     byte ptr [r15 + r8 + EXPR_ARENA], EXPR_CONST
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
    # Zero-Alloc Pre-Peeled Spine-Direct Iota fast path (k = n_pmm + nfields in 1..64):
    # Peels k outer Lams off rhs BEFORE expr_subst_levels (skipping dead Lam domain level subst!),
    # packs args[0..n_pmm-1] + margs[field_start..+nfields] directly into [rsp] (reusing 256B margs),
    # and jumps straight to .Lw_lam_inst (Spine-Fused Beta -> 0 expr_mk_app calls!)
    lea     ecx, [r14d + edx]                           # k = n_pmm + nfields
    test    ecx, ecx
    jz      .Lw_rec_apply_slow
    cmp     ecx, 64
    ja      .Lw_rec_apply_slow
    mov     edi, ebx                                    # cur = rhs
    xor     r10d, r10d                                  # peeled = 0
.Lw_rec_peel:
    cmp     r10d, ecx
    jae     .Lw_rec_peel_ok
    mov     r8, rdi
    shl     r8, 4
    cmp     byte ptr [r15 + r8 + EXPR_ARENA], EXPR_LAM
    jne     .Lw_rec_apply_slow
    mov     edi, [r15 + r8 + EXPR_ARENA + 12]
    inc     r10d
    jmp     .Lw_rec_peel
.Lw_rec_peel_ok:
    # edi = inner body (k Lams peeled); only subst levels if body actually has level params!
    mov     r8, rdi
    shl     r8, 4
    test    byte ptr [r15 + r8 + EXPR_ARENA + 1], 2     # EXPR_FLAG_HAS_LPARAM
    jz      .Lw_rec_body_ok
    mov     r8, r12
    shl     r8, 4
    mov     r10d, [r15 + r8 + EXPR_ARENA + 12]          # lvls_len
    test    r10d, r10d
    jz      .Lw_rec_body_ok
    push    rax                                         # save field_start
    push    rdx                                         # save nfields
    push    rcx                                         # save k
    mov     r9, r13
    shl     r9, 6
    mov     esi, [r15 + r9 + DECL_ARENA + 8]            # lparams_off
    mov     edx, [r15 + r8 + EXPR_ARENA + 8]            # lvls_off
    mov     ecx, r10d                                   # lvls_len
    call    expr_subst_levels
    mov     edi, eax
    pop     rcx                                         # k
    pop     rdx                                         # nfields
    pop     rax                                         # field_start
.Lw_rec_body_ok:
    mov     ebx, edi                                    # ebx = body_inst
    # Move margs[field_start .. field_start+nfields-1] to [rsp + n_pmm*4 ..]
    test    edx, edx
    jz      .Lw_rec_margs_done
    cmp     r14d, eax
    je      .Lw_rec_margs_done
    ja      .Lw_rec_margs_bwd
    xor     r10d, r10d
.Lw_rec_margs_fwd:
    cmp     r10d, edx
    jae     .Lw_rec_margs_done
    lea     r8d, [eax + r10d]
    mov     r9d, [rsp + r8 * 4]
    lea     r8d, [r14d + r10d]
    mov     [rsp + r8 * 4], r9d
    inc     r10d
    jmp     .Lw_rec_margs_fwd
.Lw_rec_margs_bwd:
    mov     r10d, edx
.Lw_rec_margs_bwd_lp:
    dec     r10d
    lea     r8d, [eax + r10d]
    mov     r9d, [rsp + r8 * 4]
    lea     r8d, [r14d + r10d]
    mov     [rsp + r8 * 4], r9d
    test    r10d, r10d
    jnz     .Lw_rec_margs_bwd_lp
.Lw_rec_margs_done:
    # Copy args[0..n_pmm-1] from WORK_STACK_A into [rsp + 0..n_pmm-1]
    mov     r8d, [rip + g_sp_a]
    xor     r10d, r10d
.Lw_rec_cp_pmm:
    cmp     r10d, r14d
    jae     .Lw_rec_cp_pmm_done
    sub     r8d, 4
    mov     r9d, [r15 + r8]
    mov     [rsp + r10 * 4], r9d
    inc     r10d
    jmp     .Lw_rec_cp_pmm
.Lw_rec_cp_pmm_done:
    mov     r8d, [rip + g_sp_a]
    mov     r9d, [rbp - 56]                             # major_idx
    inc     r9d
    shl     r9d, 2
    sub     r8d, r9d                                    # new g_sp_a
    mov     r12d, ebx                                   # r12d = body_inst
    mov     edx, ecx                                    # edx = k (1..64)
    mov     ecx, r8d                                    # ecx = new g_sp_a
    jmp     .Lw_lam_inst

.Lw_rec_apply_slow:
    push    rax                                         # save field_start ([rsp+8])
    push    rdx                                         # save nfields ([rsp])
    mov     r9, r13
    shl     r9, 6
    mov     r8, r12
    shl     r8, 4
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
    # Fast-path: if no reduction occurred at all (stuck App spine), return orig_e
    # directly and restore g_sp_a without calling expr_mk_app!
    cmp     dword ptr [rbp - 64], 0
    jne     .Lw_reb_go
    mov     eax, [rbp - 48]
    mov     [rip + g_sp_a], eax
    mov     r12d, [rbp - 40]
    jmp     .Lw_reb_done
.Lw_reb_go:
    mov     r13d, [rip + g_sp_a]
    mov     ebx, [rbp - 48]                             # sp_base
    mov     [rip + g_sp_a], ebx                         # expr_mk_app never uses g_sp_a
.Lw_reb_loop:
    cmp     r13d, ebx
    jbe     .Lw_reb_done
    sub     r13d, 4
    mov     esi, [r15 + r13]
    mov     edi, r12d
    call    expr_mk_app
    mov     r12d, eax
    jmp     .Lw_reb_loop

.Lw_reb_done:
    mov     eax, r12d
    mov     r11d, [rbp - 52]                            # cache_gen (-1 => no cache)
    cmp     r11d, 0
    jl      .Lw_ret
    # Store in 2-way WHNF cache (closed EXPR_CONST uses dedicated WHNF_CONST_CACHE)
    mov     edx, [rbp - 40]                             # orig_e
    imul    ecx, edx, 0x9E3779B9
    imul    r8d, r11d, 0x85EBCA6B
    xor     ecx, r8d
    mov     r8d, ecx
    shr     r8d, 16
    xor     ecx, r8d
    test    r11d, r11d
    jnz     .Lw_st_main
    mov     r8, rdx
    shl     r8, 4
    cmp     byte ptr [r15 + r8 + EXPR_ARENA], EXPR_CONST
    jne     .Lw_st_main
    and     ecx, WHNF_CONST_MASK
    shl     ecx, 5
    add     ecx, WHNF_CONST_CACHE
    jmp     .Lw_st_go
.Lw_st_main:
    and     ecx, WHNF_SET_MASK
    shl     ecx, 5
    add     ecx, WHNF_CACHE
.Lw_st_go:
    mov     r8d, [rip + g_cache_epoch]
    shl     r8d, 1
    mov     r9d, [rip + g_decl_mark]
    cmp     edx, r9d
    jae     .Lw_ep_trans
    cmp     eax, r9d
    jb      .Lw_ep_ok
.Lw_ep_trans:
    mov     r8d, [rip + g_trans_epoch]
    lea     r8d, [r8d * 2 + 1]
.Lw_ep_ok:
    # Adaptive L2 victim spill (cold out-of-line; ONLY active when g_trans_app_mask > 0xFFFF)
    cmp     dword ptr [rip + g_trans_app_mask], 0xFFFF
    ja      .Lw_st_l2_spill
.Lw_st_l1_only:
    # Shift way0 -> way1, write way0
    mov     r9,  [r15 + rcx]
    mov     r10, [r15 + rcx + 8]
    mov     [r15 + rcx + 16], r9
    mov     [r15 + rcx + 24], r10
    mov     [r15 + rcx],      r8d
    mov     [r15 + rcx + 4],  edx
    mov     [r15 + rcx + 8],  eax
    mov     [r15 + rcx + 12], r11d
    jmp     .Lw_ret

# --- AOT Direct-Threaded Hot Reduction Handlers (Lab 5 Exp D.2, zero RWX/TCB!) ---
# Invariant on entry: r12d = Const ExprId, r8 = r12 << 5, ebx = name.
# Must preserve r8 & ebx if falling back to .Lw_const_normal!

.align 16
.Lw_hot_eq_ndrec:
    cmp     dword ptr [rbp - 44], 0             # unfold_delta == 1?
    je      .Lw_rebuild
.Lw_hot_eq_rec:
    # Eq.rec / Eq.ndrec α a motive refl b h (6 args): if h == Eq.refl _ _ -> refl (arg3)!
    mov     edx, [rip + g_sp_a]
    mov     ecx, edx
    sub     ecx, [rbp - 48]
    cmp     ecx, 24                             # >= 6 args (6 * 4 = 24B)?
    jb      .Lw_const_normal
    mov     eax, [r15 + rdx - 24]               # arg5 = major (h)
    mov     r9, rax
    shl     r9, 4
    cmp     byte ptr [r15 + r9 + EXPR_ARENA], EXPR_APP
    jne     .Lw_const_normal
    mov     eax, [r15 + r9 + EXPR_ARENA + 4]    # h.fn
    mov     r9, rax
    shl     r9, 4
    cmp     byte ptr [r15 + r9 + EXPR_ARENA], EXPR_APP
    jne     .Lw_const_normal
    mov     eax, [r15 + r9 + EXPR_ARENA + 4]    # h.fn.fn
    mov     r9, rax
    shl     r9, 4
    cmp     byte ptr [r15 + r9 + EXPR_ARENA], EXPR_CONST
    jne     .Lw_const_normal
    mov     ecx, [rip + g_name_Eq_refl]
    cmp     [r15 + r9 + EXPR_ARENA + 4], ecx
    jne     .Lw_const_normal
    mov     r12d, [r15 + rdx - 16]              # arg3 = refl/m!
    sub     edx, 24                             # pop 6 args
    mov     [rip + g_sp_a], edx
    jmp     .Lw_loop

.align 16
.Lw_hot_prod_fst:
    xor     r11d, r11d                          # idx = 0
    jmp     .Lw_hot_prod_common
.align 16
.Lw_hot_prod_snd:
    mov     r11d, 1                             # idx = 1
.Lw_hot_prod_common:
    cmp     dword ptr [rbp - 44], 0             # unfold_delta == 1?
    je      .Lw_rebuild
    mov     edx, [rip + g_sp_a]
    mov     ecx, edx
    sub     ecx, [rbp - 48]
    cmp     ecx, 12                             # >= 3 args (α, β, p)?
    jb      .Lw_const_normal
    mov     eax, [r15 + rdx - 12]               # arg2 = p
    mov     r9, rax
    shl     r9, 4
    cmp     byte ptr [r15 + r9 + EXPR_ARENA], EXPR_APP
    jne     .Lw_const_normal
    mov     r10d, [r15 + r9 + EXPR_ARENA + 8]   # y
    mov     eax, [r15 + r9 + EXPR_ARENA + 4]    # f1
    mov     r9, rax
    shl     r9, 4
    cmp     byte ptr [r15 + r9 + EXPR_ARENA], EXPR_APP
    jne     .Lw_const_normal
    mov     ecx, [r15 + r9 + EXPR_ARENA + 8]    # x
    mov     eax, [r15 + r9 + EXPR_ARENA + 4]    # f2
    mov     r9, rax
    shl     r9, 4
    cmp     byte ptr [r15 + r9 + EXPR_ARENA], EXPR_APP
    jne     .Lw_const_normal
    mov     eax, [r15 + r9 + EXPR_ARENA + 4]    # f3
    mov     r9, rax
    shl     r9, 4
    cmp     byte ptr [r15 + r9 + EXPR_ARENA], EXPR_APP
    jne     .Lw_const_normal
    mov     eax, [r15 + r9 + EXPR_ARENA + 4]    # f4
    mov     r9, rax
    shl     r9, 4
    cmp     byte ptr [r15 + r9 + EXPR_ARENA], EXPR_CONST
    jne     .Lw_const_normal
    mov     eax, [rip + g_name_Prod_mk]
    cmp     [r15 + r9 + EXPR_ARENA + 4], eax
    jne     .Lw_const_normal
    test    r11d, r11d
    cmovnz  ecx, r10d
    mov     r12d, ecx
    sub     edx, 12                             # pop 3 args
    mov     [rip + g_sp_a], edx
    jmp     .Lw_loop

.align 16
.Lw_hot_nat_add:
    cmp     dword ptr [rbp - 44], 0
    je      .Lw_rebuild
    mov     edx, [rip + g_sp_a]
    mov     ecx, edx
    sub     ecx, [rbp - 48]
    cmp     ecx, 8
    jb      .Lw_const_normal
    mov     r9d, [r15 + rdx - 4]                # a
    mov     r10d, [r15 + rdx - 8]               # b
    shl     r9, 4
    shl     r10, 4
    cmp     byte ptr [r15 + r9 + EXPR_ARENA], EXPR_LIT_NAT
    jne     .Lw_const_normal
    cmp     byte ptr [r15 + r10 + EXPR_ARENA], EXPR_LIT_NAT
    jne     .Lw_const_normal
    mov     ecx, [r15 + r9 + EXPR_ARENA + 12]
    or      ecx, [r15 + r10 + EXPR_ARENA + 12]
    jnz     .Lw_const_normal                    # big int -> fallback
    mov     rax, [r15 + r9 + EXPR_ARENA + 4]
    add     rax, [r15 + r10 + EXPR_ARENA + 4]
    jc      .Lw_const_normal                    # 64-bit overflow -> fallback
    mov     edi, eax
    mov     rsi, rax
    shr     rsi, 32
    call    expr_mk_lit_nat
    sub     dword ptr [rip + g_sp_a], 8
    mov     r12d, eax
    jmp     .Lw_loop

.align 16
.Lw_hot_nat_sub:
    cmp     dword ptr [rbp - 44], 0
    je      .Lw_rebuild
    mov     edx, [rip + g_sp_a]
    mov     ecx, edx
    sub     ecx, [rbp - 48]
    cmp     ecx, 8
    jb      .Lw_const_normal
    mov     r9d, [r15 + rdx - 4]                # a
    mov     r10d, [r15 + rdx - 8]               # b
    shl     r9, 4
    shl     r10, 4
    cmp     byte ptr [r15 + r9 + EXPR_ARENA], EXPR_LIT_NAT
    jne     .Lw_const_normal
    cmp     byte ptr [r15 + r10 + EXPR_ARENA], EXPR_LIT_NAT
    jne     .Lw_const_normal
    mov     ecx, [r15 + r9 + EXPR_ARENA + 12]
    or      ecx, [r15 + r10 + EXPR_ARENA + 12]
    jnz     .Lw_const_normal
    mov     rax, [r15 + r9 + EXPR_ARENA + 4]
    xor     ecx, ecx
    sub     rax, [r15 + r10 + EXPR_ARENA + 4]
    cmovb   rax, rcx                            # branchless saturating sub
    mov     edi, eax
    mov     rsi, rax
    shr     rsi, 32
    call    expr_mk_lit_nat
    sub     dword ptr [rip + g_sp_a], 8
    mov     r12d, eax
    jmp     .Lw_loop

.align 16
.Lw_hot_nat_ble:
    cmp     dword ptr [rbp - 44], 0
    je      .Lw_rebuild
    mov     edx, [rip + g_sp_a]
    mov     ecx, edx
    sub     ecx, [rbp - 48]
    cmp     ecx, 8
    jb      .Lw_const_normal
    mov     r9d, [r15 + rdx - 4]                # a
    mov     r10d, [r15 + rdx - 8]               # b
    shl     r9, 4
    shl     r10, 4
    cmp     byte ptr [r15 + r9 + EXPR_ARENA], EXPR_LIT_NAT
    jne     .Lw_const_normal
    cmp     byte ptr [r15 + r10 + EXPR_ARENA], EXPR_LIT_NAT
    jne     .Lw_const_normal
    mov     ecx, [r15 + r9 + EXPR_ARENA + 12]
    or      ecx, [r15 + r10 + EXPR_ARENA + 12]
    jnz     .Lw_const_normal
    mov     rax, [r15 + r9 + EXPR_ARENA + 4]
    cmp     rax, [r15 + r10 + EXPR_ARENA + 4]
    mov     edi, [rip + g_name_Bool_false]
    mov     ecx, [rip + g_name_Bool_true]
    cmovbe  edi, ecx                            # branchless Bool.true / Bool.false
    xor     esi, esi
    xor     edx, edx
    call    expr_mk_const
    sub     dword ptr [rip + g_sp_a], 8
    mov     r12d, eax
    jmp     .Lw_loop

.align 16
.Lw_hot_nat_beq:
    cmp     dword ptr [rbp - 44], 0
    je      .Lw_rebuild
    mov     edx, [rip + g_sp_a]
    mov     ecx, edx
    sub     ecx, [rbp - 48]
    cmp     ecx, 8
    jb      .Lw_const_normal
    mov     r9d, [r15 + rdx - 4]                # a
    mov     r10d, [r15 + rdx - 8]               # b
    shl     r9, 4
    shl     r10, 4
    cmp     byte ptr [r15 + r9 + EXPR_ARENA], EXPR_LIT_NAT
    jne     .Lw_const_normal
    cmp     byte ptr [r15 + r10 + EXPR_ARENA], EXPR_LIT_NAT
    jne     .Lw_const_normal
    mov     ecx, [r15 + r9 + EXPR_ARENA + 12]
    or      ecx, [r15 + r10 + EXPR_ARENA + 12]
    jnz     .Lw_const_normal
    mov     rax, [r15 + r9 + EXPR_ARENA + 4]
    cmp     rax, [r15 + r10 + EXPR_ARENA + 4]
    mov     edi, [rip + g_name_Bool_false]
    mov     ecx, [rip + g_name_Bool_true]
    cmove   edi, ecx                            # branchless Bool.true / Bool.false
    xor     esi, esi
    xor     edx, edx
    call    expr_mk_const
    sub     dword ptr [rip + g_sp_a], 8
    mov     r12d, eax
    jmp     .Lw_loop

.align 16
.Lw_hot_nat_mod:
    cmp     dword ptr [rbp - 44], 0
    je      .Lw_rebuild
    mov     edx, [rip + g_sp_a]
    mov     ecx, edx
    sub     ecx, [rbp - 48]
    cmp     ecx, 8
    jb      .Lw_const_normal
    mov     r9d, [r15 + rdx - 4]                # a
    mov     r10d, [r15 + rdx - 8]               # b
    shl     r9, 4
    shl     r10, 4
    cmp     byte ptr [r15 + r9 + EXPR_ARENA], EXPR_LIT_NAT
    jne     .Lw_const_normal
    cmp     byte ptr [r15 + r10 + EXPR_ARENA], EXPR_LIT_NAT
    jne     .Lw_const_normal
    mov     ecx, [r15 + r9 + EXPR_ARENA + 12]
    or      ecx, [r15 + r10 + EXPR_ARENA + 12]
    jnz     .Lw_const_normal
    mov     rax, [r15 + r9 + EXPR_ARENA + 4]    # a
    mov     rcx, [r15 + r10 + EXPR_ARENA + 4]   # b
    test    rcx, rcx
    jz      .Lw_hot_nat_mod_emit                # a % 0 == a in Lean!
    lea     rdx, [rcx - 1]
    test    rcx, rdx                            # power of 2 (e.g. UInt32.size = 2^32)?
    jnz     .Lw_hot_nat_mod_div
    and     rax, rdx                            # 1-cycle bitmask instead of 40-cycle div!
    jmp     .Lw_hot_nat_mod_emit
.Lw_hot_nat_mod_div:
    xor     edx, edx
    div     rcx
    mov     rax, rdx
.Lw_hot_nat_mod_emit:
    mov     edi, eax
    mov     rsi, rax
    shr     rsi, 32
    call    expr_mk_lit_nat
    sub     dword ptr [rip + g_sp_a], 8
    mov     r12d, eax
    jmp     .Lw_loop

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

# Cold out-of-line helpers for frameless whnf_impl cache lookup (never fetched into I-cache on common path!)
.Lw_fr_cg_cold:
    mov     rax, [rip + g_expr_cold]
    mov     eax, [rax + r8 + 8]
    shr     eax, 2
    jmp     .Lw_fr_cg_have
.Lw_fr_cg_cur:
    mov     edx, [rip + g_lctx_gen]
    jmp     .Lw_fr_cg_ok

# Cold out-of-line Adaptive L2 WHNF victim cache handlers (frameless! preserves edi=e, esi=unfold_delta, edx=cache_gen)
.Lw_lu_l2:
    mov     eax, r11d
    and     eax, WHNF_L2_MASK
    shl     eax, 5
    add     eax, WHNF_L2_CACHE
    # L2 Way 0
    cmp     [r15 + rax + 4], edi
    jne     .Lw_lu_l2_w1
    cmp     [r15 + rax + 12], edx
    jne     .Lw_lu_l2_w1
    mov     r10d, [r15 + rax]
    cmp     r10d, ecx
    je      .Lw_fr_hit0
    cmp     r10d, r9d
    je      .Lw_fr_hit0
.Lw_lu_l2_w1:
    cmp     [r15 + rax + 20], edi
    jne     .Lw_slow
    cmp     [r15 + rax + 28], edx
    jne     .Lw_slow
    mov     r10d, [r15 + rax + 16]
    cmp     r10d, ecx
    je      .Lw_fr_hit1
    cmp     r10d, r9d
    je      .Lw_fr_hit1
    jmp     .Lw_slow

.Lw_st_l2_spill:
    cmp     ecx, WHNF_CONST_CACHE
    jae     .Lw_st_l1_only
    mov     edi, [r15 + rcx + 16]                       # old_way1.epoch
    mov     esi, [rip + g_cache_epoch]
    shl     esi, 1
    cmp     edi, esi
    je      .Lw_st_spill
    mov     esi, [rip + g_trans_epoch]
    lea     esi, [rsi * 2 + 1]
    cmp     edi, esi
    jne     .Lw_st_l1_only
.Lw_st_spill:
    mov     edi, [r15 + rcx + 20]                       # old_way1.key
    cmp     edi, [r15 + rcx + 24]                       # skip spilling no-op (key == res) into L2!
    je      .Lw_st_l1_only
    mov     esi, [r15 + rcx + 28]                       # old_way1.gen
    imul    edi, edi, 0x9E3779B9
    imul    esi, esi, 0x85EBCA6B
    xor     edi, esi
    mov     esi, edi
    shr     esi, 16
    xor     edi, esi
    and     edi, WHNF_L2_MASK
    shl     edi, 5
    add     edi, WHNF_L2_CACHE
    mov     r9,  [r15 + rdi]
    mov     r10, [r15 + rdi + 8]
    mov     [r15 + rdi + 16], r9
    mov     [r15 + rdi + 24], r10
    mov     r9,  [r15 + rcx + 16]
    mov     r10, [r15 + rcx + 24]
    mov     [r15 + rdi],      r9
    mov     [r15 + rdi + 8],  r10
    jmp     .Lw_st_l1_only

# -----------------------------------------------------------------------------
# whnf_register_hot_decl(edi=name (<64), esi=decl_id)
# Verifies exact standard Lean 4 signature/body before enabling AOT fast path!
# -----------------------------------------------------------------------------
.globl whnf_register_hot_decl
whnf_register_hot_decl:
    mov     r9, rsi
    shl     r9, 6
    mov     ecx, [r15 + r9 + DECL_ARENA]        # kind
    lea     r10, [rip + g_hot_const_handler]

    cmp     edi, [rip + g_name_Eq_rec]
    je      .Lwrh_eq_rec
    cmp     edi, [rip + g_name_Eq_ndrec]
    je      .Lwrh_eq_ndrec
    cmp     edi, [rip + g_name_Prod_fst]
    je      .Lwrh_prod_fst
    cmp     edi, [rip + g_name_Prod_snd]
    je      .Lwrh_prod_snd
    cmp     edi, [rip + g_name_Nat_add]
    je      .Lwrh_nat_add
    cmp     edi, [rip + g_name_Nat_sub]
    je      .Lwrh_nat_sub
    cmp     edi, [rip + g_name_Nat_ble]
    je      .Lwrh_nat_ble
    cmp     edi, [rip + g_name_Nat_beq]
    je      .Lwrh_nat_beq
    cmp     edi, [rip + g_name_Nat_mod]
    je      .Lwrh_nat_mod
    ret

.Lwrh_eq_rec:
    cmp     ecx, DECL_REC
    jne     .Lwrh_ret
    cmp     dword ptr [r15 + r9 + DECL_ARENA + 28], 2   # num_params == 2
    jne     .Lwrh_ret
    cmp     dword ptr [r15 + r9 + DECL_ARENA + 32], 1   # num_indices == 1
    jne     .Lwrh_ret
    cmp     dword ptr [r15 + r9 + DECL_ARENA + 36], 1   # num_motives == 1
    jne     .Lwrh_ret
    cmp     dword ptr [r15 + r9 + DECL_ARENA + 40], 1   # num_minors == 1
    jne     .Lwrh_ret
    cmp     dword ptr [r15 + r9 + DECL_ARENA + 48], 1   # num_rules == 1
    jne     .Lwrh_ret
    mov     edx, [r15 + r9 + DECL_ARENA + 44]           # rules_off
    mov     eax, [rip + g_name_Eq_refl]
    cmp     [r15 + rdx], eax                            # rule0.ctor == Eq.refl
    jne     .Lwrh_ret
    cmp     dword ptr [r15 + rdx + 4], 0                # rule0.nfields == 0
    jne     .Lwrh_ret
    lea     rax, [rip + .Lw_hot_eq_rec]
    mov     [r10 + rdi * 8], rax
    ret

.Lwrh_eq_ndrec:
    cmp     ecx, DECL_DEF
    jne     .Lwrh_ret
    mov     eax, [rip + g_name_Eq_rec]
    cmp     qword ptr [r10 + rax * 8], 0                # Eq.rec must be verified first
    je      .Lwrh_ret
    # Verify value is 6 nested Lams whose body is App(App(App(..., #2), #1), #0)
    mov     eax, [r15 + r9 + DECL_ARENA + 20]           # value
    mov     edx, 6
.Lwrh_en_lam:
    mov     r8, rax
    shl     r8, 4
    cmp     byte ptr [r15 + r8 + EXPR_ARENA], EXPR_LAM
    jne     .Lwrh_ret
    mov     eax, [r15 + r8 + EXPR_ARENA + 12]           # body
    dec     edx
    jnz     .Lwrh_en_lam
    # Peel 3 args (#0, #1, #2) and verify head after 3 more apps is Const(Eq.rec)
    xor     edx, edx
.Lwrh_en_app:
    mov     r8, rax
    shl     r8, 4
    cmp     byte ptr [r15 + r8 + EXPR_ARENA], EXPR_APP
    jne     .Lwrh_ret
    mov     ecx, [r15 + r8 + EXPR_ARENA + 8]            # arg
    mov     r11, rcx
    shl     r11, 4
    cmp     byte ptr [r15 + r11 + EXPR_ARENA], EXPR_BVAR
    jne     .Lwrh_ret
    cmp     [r15 + r11 + EXPR_ARENA + 4], edx           # BVar(0), BVar(1), BVar(2)
    jne     .Lwrh_ret
    mov     eax, [r15 + r8 + EXPR_ARENA + 4]            # fn
    inc     edx
    cmp     edx, 3
    jb      .Lwrh_en_app
    # Peel 3 more apps (motive, a, α) -> Const(Eq.rec)
    mov     edx, 3
.Lwrh_en_app2:
    mov     r8, rax
    shl     r8, 4
    cmp     byte ptr [r15 + r8 + EXPR_ARENA], EXPR_APP
    jne     .Lwrh_ret
    mov     eax, [r15 + r8 + EXPR_ARENA + 4]
    dec     edx
    jnz     .Lwrh_en_app2
    mov     r8, rax
    shl     r8, 4
    cmp     byte ptr [r15 + r8 + EXPR_ARENA], EXPR_CONST
    jne     .Lwrh_ret
    mov     ecx, [rip + g_name_Eq_rec]
    cmp     [r15 + r8 + EXPR_ARENA + 4], ecx
    jne     .Lwrh_ret
    lea     rax, [rip + .Lw_hot_eq_ndrec]
    mov     [r10 + rdi * 8], rax
    ret

.Lwrh_prod_fst:
    xor     r11d, r11d                                  # expected proj idx = 0
    lea     rsi, [rip + .Lw_hot_prod_fst]
    jmp     .Lwrh_prod_chk
.Lwrh_prod_snd:
    mov     r11d, 1                                     # expected proj idx = 1
    lea     rsi, [rip + .Lw_hot_prod_snd]
.Lwrh_prod_chk:
    cmp     ecx, DECL_DEF
    jne     .Lwrh_ret
    mov     eax, [r15 + r9 + DECL_ARENA + 20]           # value
    mov     edx, 3
.Lwrh_p_lam:
    mov     r8, rax
    shl     r8, 4
    cmp     byte ptr [r15 + r8 + EXPR_ARENA], EXPR_LAM
    jne     .Lwrh_ret
    mov     eax, [r15 + r8 + EXPR_ARENA + 12]           # body
    dec     edx
    jnz     .Lwrh_p_lam
    mov     r8, rax
    shl     r8, 4
    cmp     byte ptr [r15 + r8 + EXPR_ARENA], EXPR_PROJ
    jne     .Lwrh_ret
    mov     ecx, [rip + g_name_Prod]
    cmp     [r15 + r8 + EXPR_ARENA + 4], ecx            # sname == Prod
    jne     .Lwrh_ret
    cmp     [r15 + r8 + EXPR_ARENA + 8], r11d           # idx == 0/1
    jne     .Lwrh_ret
    mov     eax, [r15 + r8 + EXPR_ARENA + 12]           # struct
    mov     r8, rax
    shl     r8, 4
    cmp     byte ptr [r15 + r8 + EXPR_ARENA], EXPR_BVAR
    jne     .Lwrh_ret
    cmp     dword ptr [r15 + r8 + EXPR_ARENA + 4], 0    # BVar(0)
    jne     .Lwrh_ret
    mov     [r10 + rdi * 8], rsi
    ret

.Lwrh_nat_add:
    cmp     ecx, DECL_DEF
    jne     .Lwrh_ret
    lea     rax, [rip + .Lw_hot_nat_add]
    mov     [r10 + rdi * 8], rax
    ret
.Lwrh_nat_sub:
    cmp     ecx, DECL_DEF
    jne     .Lwrh_ret
    lea     rax, [rip + .Lw_hot_nat_sub]
    mov     [r10 + rdi * 8], rax
    ret
.Lwrh_nat_ble:
    cmp     ecx, DECL_DEF
    jne     .Lwrh_ret
    lea     rax, [rip + .Lw_hot_nat_ble]
    mov     [r10 + rdi * 8], rax
    ret
.Lwrh_nat_beq:
    cmp     ecx, DECL_DEF
    jne     .Lwrh_ret
    lea     rax, [rip + .Lw_hot_nat_beq]
    mov     [r10 + rdi * 8], rax
    ret
.Lwrh_nat_mod:
    cmp     ecx, DECL_DEF
    jne     .Lwrh_ret
    lea     rax, [rip + .Lw_hot_nat_mod]
    mov     [r10 + rdi * 8], rax
.Lwrh_ret:
    ret

# -----------------------------------------------------------------------------
# Helper: get_delta_info(edi=e) -> eax=decl_id (0 if not delta-reducible), edx=hints
# -----------------------------------------------------------------------------
get_delta_info:
    mov     eax, edi
.Lgdi_walk:
    mov     r8, rax
    shl     r8, 4
    movzx     ecx, byte ptr [r15 + r8 + EXPR_ARENA]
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
.Lgdi_have_d:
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
# Uses Work Stack A (g_sp_a) so arbitrary arity (>64 args, e.g. 77-branch match)
# is handled without truncation!
# -----------------------------------------------------------------------------
unfold_delta_step:
    push    rbx
    push    r12
    push    r13
    push    r14
    push    rbp
    # Stack aligned: 5 pushes + ret = 48 bytes (16B aligned)
    mov     ebp, [rip + g_sp_a]                         # sp0
    mov     r13d, ebp                                   # cur sp
    mov     r12d, edi                                   # cur expr
.Luds_walk:
    mov     r8, r12
    shl     r8, 4
    movzx   ecx, byte ptr [r15 + r8 + EXPR_ARENA]
    cmp     ecx, EXPR_APP
    je      .Luds_push_arg
    cmp     ecx, EXPR_MDATA
    je      .Luds_mdata
    jmp     .Luds_walk_done
.Luds_mdata:
    mov     r12d, [r15 + r8 + EXPR_ARENA + 4]
    jmp     .Luds_walk
.Luds_push_arg:
    cmp     r13d, WORK_STACK_A_MAX
    jae     .Luds_stack_ovf
    mov     eax, [r15 + r8 + EXPR_ARENA + 8]            # arg
    mov     [r15 + r13], eax
    add     r13d, 4
    mov     r12d, [r15 + r8 + EXPR_ARENA + 4]           # fn
    jmp     .Luds_walk
.Luds_stack_ovf:
    mov     [rip + g_sp_a], ebp
    mov     edi, 13
    call    set_error
    jmp     .Luds_fail
.Luds_walk_done:
    mov     [rip + g_sp_a], r13d                        # reserve pushed args on Work Stack A
    mov     ebx, r13d
    sub     ebx, ebp
    shr     ebx, 2                                      # ebx = nargs
    mov     r8, r12
    shl     r8, 4
    cmp     byte ptr [r15 + r8 + EXPR_ARENA], EXPR_CONST
    jne     .Luds_fail
    mov     edi, [r15 + r8 + EXPR_ARENA + 4]
    call    env_find
    test    eax, eax
    jz      .Luds_fail
.Luds_have_d:
    mov     r9, rax
    shl     r9, 6
    mov     r8, r12
    shl     r8, 4
    # Check Nat.* fast path when nargs >= 2
    cmp     ebx, 2
    jb      .Luds_val
    mov     edi, [r15 + r8 + EXPR_ARENA + 4]
    mov     esi, [r15 + r13 - 4]                        # arg0
    mov     edx, [r15 + r13 - 8]                        # arg1
    push    r9
    sub     rsp, 8
    call    try_reduce_nat
    add     rsp, 8
    pop     r9
    test    eax, eax
    jz      .Luds_val
    # Replace head + arg0 + arg1 with eax, apply remaining args [2..ebx-1]
    mov     r12d, eax
    mov     r14d, 2
    jmp     .Luds_reapp
.Luds_val:
    mov     r8, r12
    shl     r8, 4
    mov     edi, [r15 + r9 + DECL_ARENA + 20]           # value
    # Pre-peel up to min(ebx, 64) outer Lams BEFORE expr_subst_levels & expr_mk_app!
    # Skips dead Lam domain level substitutions AND avoids building/unwinding dead App nodes!
    xor     r14d, r14d                                  # k = 0
    mov     ecx, ebx
    cmp     ecx, 64
    jbe     .Luds_peel_lp
    mov     ecx, 64
.Luds_peel_lp:
    cmp     r14d, ecx
    jae     .Luds_peel_done
    mov     rax, rdi
    shl     rax, 4
    cmp     byte ptr [r15 + rax + EXPR_ARENA], EXPR_LAM
    jne     .Luds_peel_done
    mov     edi, [r15 + rax + EXPR_ARENA + 12]          # body
    inc     r14d
    jmp     .Luds_peel_lp
.Luds_peel_done:
    mov     esi, [r15 + r9 + DECL_ARENA + 8]            # lparams_off
    mov     edx, [r15 + r8 + EXPR_ARENA + 8]            # lvls_off
    mov     ecx, [r15 + r8 + EXPR_ARENA + 12]           # lvls_len
    call    expr_subst_levels
    mov     r12d, eax
    test    r14d, r14d
    jz      .Luds_reapp
    # Fast-path closed body (lbr == 0) or direct BVar(j < k) before instantiating!
    mov     r8, r12
    shl     r8, 4
    cmp     byte ptr [r15 + r8 + EXPR_ARENA + 2], 0
    je      .Luds_reapp
    cmp     byte ptr [r15 + r8 + EXPR_ARENA], EXPR_BVAR
    jne     .Luds_inst_k
    mov     eax, [r15 + r8 + EXPR_ARENA + 4]
    cmp     eax, r14d
    jae     .Luds_inst_k
    mov     ecx, r14d
    sub     ecx, eax                                    # k - j (1..k)
    shl     ecx, 2
    mov     eax, r13d
    sub     eax, ecx
    mov     r12d, [r15 + rax]
    jmp     .Luds_reapp
.Luds_inst_k:
    # Copy k args[0..k-1] from WORK_STACK_A (top-down) into stack buffer and instantiate!
    sub     rsp, 256
    xor     ecx, ecx
    mov     eax, r13d
.Luds_cp_args:
    cmp     ecx, r14d
    jae     .Luds_cp_done
    sub     eax, 4
    mov     edx, [r15 + rax]
    mov     [rsp + rcx * 4], edx
    inc     ecx
    jmp     .Luds_cp_args
.Luds_cp_done:
    mov     edi, r12d
    mov     rsi, rsp
    mov     edx, r14d
    call    expr_instantiate_rev
    add     rsp, 256
    mov     r12d, eax
.Luds_reapp:
    cmp     r14d, ebx
    jae     .Luds_whnf
    mov     eax, r13d
    lea     edx, [r14d + 1]
    shl     edx, 2
    sub     eax, edx
    mov     esi, [r15 + rax]                            # arg[r14d]
    mov     edi, r12d
    call    expr_mk_app
    mov     r12d, eax
    inc     r14d
    jmp     .Luds_reapp
.Luds_whnf:
    mov     [rip + g_sp_a], ebp                         # pop args before whnf_core
    mov     edi, r12d
    call    whnf_core
    pop     rbp
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    ret
.Luds_fail:
    mov     [rip + g_sp_a], ebp
    xor     eax, eax
    pop     rbp
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    ret

# -----------------------------------------------------------------------------
# Helper: levels_equiv(edi=off1, esi=off2, edx=len) -> eax (0/1)
# 4-way SSE2 pcmpeqd + pmovmskb fast path + zero-spill len<=1 fast path (Lab 6 Exp C)
# -----------------------------------------------------------------------------
levels_equiv:
    test    edx, edx
    jz      .Lle_yes_fast
    cmp     edi, esi
    je      .Lle_yes_fast
    mov     edi, edi
    mov     esi, esi
    cmp     edx, 1
    jne     .Lle_multi
    mov     edi, [r15 + rdi]
    mov     esi, [r15 + rsi]
    cmp     edi, esi
    je      .Lle_yes_fast
    jmp     level_is_equiv
.Lle_yes_fast:
    mov     eax, 1
    ret
.Lle_multi:
    # 4-way SSE2 chunk loop (no callee-saved spills when all 4-wide chunks match!)
    cmp     edx, 4
    jb      .Lle_tail_fast
.Lle_sse_lp:
    movdqu  xmm0, [r15 + rdi]
    movdqu  xmm1, [r15 + rsi]
    pcmpeqd xmm0, xmm1
    pmovmskb eax, xmm0
    cmp     eax, 0xFFFF
    jne     .Lle_slow_entry
    add     edi, 16
    add     esi, 16
    sub     edx, 4
    cmp     edx, 4
    jae     .Lle_sse_lp
    test    edx, edx
    jz      .Lle_yes_fast
.Lle_tail_fast:
    mov     eax, [r15 + rdi]
    cmp     eax, [r15 + rsi]
    jne     .Lle_slow_entry
    add     edi, 4
    add     esi, 4
    dec     edx
    jnz     .Lle_tail_fast
    mov     eax, 1
    ret
.Lle_slow_entry:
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
    cmp     edi, esi
    je      .Lle_next
    call    level_is_equiv
    test    eax, eax
    jz      .Lle_no
.Lle_next:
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
# Batches up to 64 consecutive binders of the same tag (Lam or Forall).
# -----------------------------------------------------------------------------
is_def_eq_binding:
    push    rbx
    push    r12
    push    r13
    push    r14
    push    rbp
    sub     rsp, 272                                    # [rsp..rsp+255]=fvars[64], [rsp+256]=tag, [rsp+260]=dom1_inst
    mov     r12d, edi                                   # t1
    mov     r13d, esi                                   # t2
    mov     r8, r12
    shl     r8, 4
    movzx     eax, byte ptr [r15 + r8 + EXPR_ARENA]
    mov     [rsp + 256], eax                            # tag
    xor     r14d, r14d                                  # k = 0

.Ldeb_loop:
    cmp     r12d, r13d
    je      .Ldeb_body_yes
    cmp     r14d, 64
    jae     .Ldeb_body
    mov     r8, r12
    shl     r8, 4
    mov     r9, r13
    shl     r9, 4
    mov     eax, [rsp + 256]
    cmp     byte ptr [r15 + r8 + EXPR_ARENA], al
    jne     .Ldeb_body
    cmp     byte ptr [r15 + r9 + EXPR_ARENA], al
    jne     .Ldeb_body

    # Instantiate dom1 and dom2 with fvars[0..k-1] (fast-skip if dom1 == dom2!)
    mov     edi, [r15 + r8 + EXPR_ARENA + 8]            # dom1
    mov     ebx, [r15 + r9 + EXPR_ARENA + 8]            # dom2
    cmp     edi, ebx
    je      .Ldeb_same_dom
    mov     [rsp + 264], ebx                            # save dom2
    mov     rsi, rsp
    mov     edx, r14d
    call    expr_instantiate_rev
    mov     ebx, eax                                    # dom1_inst
    mov     [rsp + 260], ebx
    mov     edi, [rsp + 264]                            # dom2
    mov     rsi, rsp
    mov     edx, r14d
    call    expr_instantiate_rev
    mov     edi, ebx
    mov     esi, eax
    call    is_def_eq_types
    test    eax, eax
    jz      .Ldeb_fail_pop
    jmp     .Ldeb_dom_ok
.Ldeb_same_dom:
    mov     eax, edi
    test    r14d, r14d
    jz      .Ldeb_same_dom_st
    mov     r10, rdi
    shl     r10, 4
    cmp     byte ptr [r15 + r10 + EXPR_ARENA + 2], 0
    je      .Ldeb_same_dom_st
    mov     rsi, rsp
    mov     edx, r14d
    call    expr_instantiate_rev
.Ldeb_same_dom_st:
    mov     [rsp + 260], eax                            # dom1_inst
.Ldeb_dom_ok:

    mov     r8, r12
    shl     r8, 4
    mov     edi, [r15 + r8 + EXPR_ARENA + 4]            # name
    mov     esi, [rsp + 260]                            # dom1_inst
    xor     edx, edx
    movzx   ecx, byte ptr [r15 + r8 + EXPR_ARENA + 1]
    shr     ecx, 2                                      # binfo
    call    lctx_push
    test    eax, eax
    jz      .Ldeb_fail_pop
    mov     edi, eax
    call    expr_mk_fvar
    mov     [rsp + r14 * 4], eax                        # fvars[k]
    inc     r14d
    mov     r8, r12
    shl     r8, 4
    mov     r9, r13
    shl     r9, 4
    mov     r12d, [r15 + r8 + EXPR_ARENA + 12]          # body1
    mov     r13d, [r15 + r9 + EXPR_ARENA + 12]          # body2
    jmp     .Ldeb_loop

.Ldeb_body:
    cmp     r12d, r13d
    je      .Ldeb_body_yes
    mov     edi, r12d
    mov     rsi, rsp
    mov     edx, r14d
    call    expr_instantiate_rev
    mov     ebx, eax
    mov     edi, r13d
    mov     rsi, rsp
    mov     edx, r14d
    call    expr_instantiate_rev
    mov     edi, ebx
    mov     esi, eax
    cmp     dword ptr [rsp + 256], EXPR_FORALL
    je      .Ldeb_body_ty
    call    is_def_eq
    jmp     .Ldeb_body_res
.Ldeb_body_ty:
    call    is_def_eq_types
.Ldeb_body_res:
    mov     ebp, eax
    jmp     .Ldeb_pop_all
.Ldeb_body_yes:
    mov     ebp, 1
    jmp     .Ldeb_pop_all

.Ldeb_fail_pop:
    xor     ebp, ebp
.Ldeb_pop_all:
    test    r14d, r14d
    jz      .Ldeb_done
    mov     edi, [rip + g_lctx_sp]
    sub     edi, r14d
    call    lctx_restore
.Ldeb_done:
    mov     eax, ebp
    add     rsp, 272
    pop     rbp
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    ret

# -----------------------------------------------------------------------------
# Helper: uninst_type(edi=e) -> eax
# Zero-allocation uninstantiated result type of an App/Const/FVar expression.
# Returns 0 if head is not Const/FVar or lacks enough syntactic ForallE binders.
# -----------------------------------------------------------------------------
uninst_type:
    xor     ecx, ecx                                    # n = 0
    mov     eax, edi
.Lut_hd_lp:
    mov     r8, rax
    shl     r8, 4
    movzx     edx, byte ptr [r15 + r8 + EXPR_ARENA]
    cmp     edx, EXPR_APP
    je      .Lut_hd_app
    cmp     edx, EXPR_MDATA
    je      .Lut_hd_mdata
    cmp     edx, EXPR_CONST
    je      .Lut_hd_const
    cmp     edx, EXPR_FVAR
    je      .Lut_hd_fvar
    xor     eax, eax
    ret
.Lut_hd_app:
    mov     eax, [r15 + r8 + EXPR_ARENA + 4]
    inc     ecx
    jmp     .Lut_hd_lp
.Lut_hd_mdata:
    mov     eax, [r15 + r8 + EXPR_ARENA + 8]
    jmp     .Lut_hd_lp
.Lut_hd_const:
    mov     edx, [r15 + r8 + EXPR_ARENA + 4]            # name
    cmp     edx, [rip + g_par_n2d_ready]
    jae     .Lut_const_find
    mov     edx, [r15 + rdx * 4 + 0x7E000000]
    test    edx, edx
    jnz     .Lut_const_ok
    xor     eax, eax
    ret
.Lut_const_find:
    push    rcx
    mov     edi, edx
    call    env_find
    pop     rcx
    mov     edx, eax
    test    edx, edx
    jz      .Lut_zero
.Lut_const_ok:
    shl     rdx, 6
    mov     eax, [r15 + rdx + DECL_ARENA + 16]          # decl.type
    jmp     .Lut_pi_lp
.Lut_hd_fvar:
    mov     edx, [r15 + r8 + EXPR_ARENA + 4]            # fvar_id
    test    edx, edx
    jz      .Lut_zero
    cmp     edx, [rip + g_lctx_sp]
    ja      .Lut_zero
    shl     rdx, 4
    mov     eax, [r15 + rdx + LCTX_ARENA]               # lctx[id].type
.Lut_pi_lp:
    mov     r8, rax
    shl     r8, 4
    movzx     edx, byte ptr [r15 + r8 + EXPR_ARENA]
    cmp     edx, EXPR_MDATA
    je      .Lut_pi_mdata
    test    ecx, ecx
    jz      .Lut_ret
    cmp     edx, EXPR_FORALL
    jne     .Lut_zero
    mov     eax, [r15 + r8 + EXPR_ARENA + 12]           # ForallE.body
    dec     ecx
    jmp     .Lut_pi_lp
.Lut_pi_mdata:
    mov     eax, [r15 + r8 + EXPR_ARENA + 8]
    jmp     .Lut_pi_lp
.Lut_zero:
    xor     eax, eax
.Lut_ret:
    ret

# -----------------------------------------------------------------------------
# Helper: statically_not_proof(edi=e) -> eax (1 if guaranteed NOT a proof)
# -----------------------------------------------------------------------------
statically_not_proof:
    call    uninst_type
    test    eax, eax
    jz      .Lsnp_ret
    mov     r8, rax
    shl     r8, 4
    cmp     byte ptr [r15 + r8 + EXPR_ARENA], EXPR_SORT
    je      .Lsnp_yes
    mov     edi, eax
    call    uninst_type
    test    eax, eax
    jz      .Lsnp_ret
    mov     r8, rax
    shl     r8, 4
    cmp     byte ptr [r15 + r8 + EXPR_ARENA], EXPR_SORT
    jne     .Lsnp_no
    mov     edi, [r15 + r8 + EXPR_ARENA + 4]
    jmp     level_is_nonzero
.Lsnp_yes:
    mov     eax, 1
    ret
.Lsnp_no:
    xor     eax, eax
.Lsnp_ret:
    ret

# -----------------------------------------------------------------------------
# Helper: is_def_eq_spine(edi=e1, esi=e2, edx=const_only) -> eax (0/1)
# Iterative right-to-left App-spine comparison:
# 1) Fast O(k) head & arity scan (stops early if p1 == p2)
# 2) Verify head compatibility before comparing any arguments
# 3) Compare differing arguments RIGHT-TO-LEFT (explicit value args before
#    heavy implicit typeclass instances!)
# -----------------------------------------------------------------------------
is_def_eq_spine:
    push    rbx
    push    r12
    push    r13
    push    r14
    sub     rsp, 8                                      # 16B aligned (4*8+8+8=48)
    mov     ebx, edx                                    # const_only
    mov     r14d, [rip + g_sp_a]                        # sp0
    # Strip MData from e1 and e2
    mov     r12d, edi
.Lsp_sm1:
    mov     r8, r12
    shl     r8, 4
    cmp     byte ptr [r15 + r8 + EXPR_ARENA], EXPR_MDATA
    jne     .Lsp_sm1_done
    mov     r12d, [r15 + r8 + EXPR_ARENA + 4]
    jmp     .Lsp_sm1
.Lsp_sm1_done:
    mov     r13d, esi
.Lsp_sm2:
    mov     r9, r13
    shl     r9, 4
    cmp     byte ptr [r15 + r9 + EXPR_ARENA], EXPR_MDATA
    jne     .Lsp_sm2_done
    mov     r13d, [r15 + r9 + EXPR_ARENA + 4]
    jmp     .Lsp_sm2
.Lsp_sm2_done:
    cmp     r12d, r13d
    je      .Lsp_yes
    mov     ecx, r14d                                   # cur_sp on Work Stack A
.Lsp_hd_lp:
    mov     r8, r12
    shl     r8, 4
    cmp     byte ptr [r15 + r8 + EXPR_ARENA], EXPR_APP
    jne     .Lsp_hd_done
    mov     r9, r13
    shl     r9, 4
    cmp     byte ptr [r15 + r9 + EXPR_ARENA], EXPR_APP
    jne     .Lsp_hd_done
    # Push differing (arg1, arg2) pairs onto Work Stack A so we compare LEFT-TO-RIGHT!
    mov     eax, [r15 + r8 + EXPR_ARENA + 8]
    mov     edx, [r15 + r9 + EXPR_ARENA + 8]
    cmp     eax, edx
    je      .Lsp_hd_same_arg
    cmp     ecx, WORK_STACK_A_MAX - 8
    jae     .Lsp_no
    mov     [r15 + rcx], eax
    mov     [r15 + rcx + 4], edx
    add     ecx, 8
.Lsp_hd_same_arg:
    mov     r12d, [r15 + r8 + EXPR_ARENA + 4]
.Lsp_hm1:
    mov     r8, r12
    shl     r8, 4
    cmp     byte ptr [r15 + r8 + EXPR_ARENA], EXPR_MDATA
    jne     .Lsp_hm1_ok
    mov     r12d, [r15 + r8 + EXPR_ARENA + 4]
    jmp     .Lsp_hm1
.Lsp_hm1_ok:
    mov     r13d, [r15 + r9 + EXPR_ARENA + 4]
.Lsp_hm2:
    mov     r9, r13
    shl     r9, 4
    cmp     byte ptr [r15 + r9 + EXPR_ARENA], EXPR_MDATA
    jne     .Lsp_hm2_ok
    mov     r13d, [r15 + r9 + EXPR_ARENA + 4]
    jmp     .Lsp_hm2
.Lsp_hm2_ok:
    cmp     r12d, r13d
    jne     .Lsp_hd_lp
.Lsp_hd_done:
    mov     [rip + g_sp_a], ecx                         # reserve pushed pairs
    cmp     r12d, r13d
    je      .Lsp_args
    mov     r8, r12
    shl     r8, 4
    mov     r9, r13
    shl     r9, 4
    test    ebx, ebx
    jz      .Lsp_hd_gen
    # const_only: both must be EXPR_CONST with same name & equiv levels
    cmp     byte ptr [r15 + r8 + EXPR_ARENA], EXPR_CONST
    jne     .Lsp_no
    cmp     byte ptr [r15 + r9 + EXPR_ARENA], EXPR_CONST
    jne     .Lsp_no
    mov     eax, [r15 + r8 + EXPR_ARENA + 4]
    cmp     eax, [r15 + r9 + EXPR_ARENA + 4]
    jne     .Lsp_no
    mov     edx, [r15 + r8 + EXPR_ARENA + 12]
    cmp     edx, [r15 + r9 + EXPR_ARENA + 12]
    jne     .Lsp_no
    mov     ebx, ecx                                    # save cur_sp across call
    mov     edi, [r15 + r8 + EXPR_ARENA + 8]
    mov     esi, [r15 + r9 + EXPR_ARENA + 8]
    call    levels_equiv
    test    eax, eax
    jz      .Lsp_no
    mov     ecx, ebx
    jmp     .Lsp_args
.Lsp_hd_gen:
    cmp     byte ptr [r15 + r8 + EXPR_ARENA], EXPR_APP
    je      .Lsp_no
    cmp     byte ptr [r15 + r9 + EXPR_ARENA], EXPR_APP
    je      .Lsp_no
    mov     ebx, ecx                                    # save cur_sp across call
    mov     edi, r12d
    mov     esi, r13d
    call    is_def_eq
    test    eax, eax
    jz      .Lsp_no
    mov     ecx, ebx
.Lsp_args:
    mov     ebx, ecx                                    # ebx = cur_sp
.Lsp_arg_lp:
    cmp     ebx, r14d
    jbe     .Lsp_yes
    sub     ebx, 8
    mov     edi, [r15 + rbx]
    mov     esi, [r15 + rbx + 4]
    mov     [rip + g_sp_a], ebx                         # pop pair before recursive call
    call    is_def_eq
    test    eax, eax
    jz      .Lsp_no
    jmp     .Lsp_arg_lp
.Lsp_yes:
    mov     [rip + g_sp_a], r14d
    mov     eax, 1
    jmp     .Lsp_ret
.Lsp_no:
    mov     [rip + g_sp_a], r14d
    xor     eax, eax
.Lsp_ret:
    add     rsp, 8
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    ret

# -----------------------------------------------------------------------------
# is_def_eq(edi=e1, esi=e2) -> eax (0/1)
# -----------------------------------------------------------------------------
.globl is_def_eq
.globl is_def_eq_types
is_def_eq:
    xor     edx, edx                                    # is_type = 0
    jmp     is_def_eq_core
is_def_eq_types:
    mov     edx, 1                                      # is_type = 1
is_def_eq_core:
    cmp     edi, esi
    je      .Lde_fast_yes

    # Strip MData
.Lde_strip1:
    mov     r8d, edi
    shl     r8, 4
    cmp     byte ptr [r15 + r8 + EXPR_ARENA], EXPR_MDATA
    jne     .Lde_strip2
    mov     edi, [r15 + r8 + EXPR_ARENA + 4]
    jmp     .Lde_strip1
.Lde_strip2:
    mov     r9d, esi
    shl     r9, 4
    cmp     byte ptr [r15 + r9 + EXPR_ARENA], EXPR_MDATA
    jne     .Lde_chk_eq2
    mov     esi, [r15 + r9 + EXPR_ARENA + 4]
    jmp     .Lde_strip2
.Lde_chk_eq2:
    cmp     edi, esi
    je      .Lde_fast_yes

    # Frameless DEFEQ_CACHE lookup BEFORE pushing any callee-saved regs!
    # Invariant: edi = e1, esi = e2, edx = is_type, r8 = e1 << 4, r9 = e2 << 4.
    mov     r10d, edx                                   # save is_type
    xor     edx, edx
    mov     ecx, [rip + g_lctx_sp]
    test    ecx, ecx
    jz      .Lde_fr_cg_ok
    movzx   edx, byte ptr [r15 + r8 + EXPR_ARENA + 3]
    movzx   eax, byte ptr [r15 + r9 + EXPR_ARENA + 3]
    cmp     edx, eax
    cmovb   edx, eax
    test    edx, edx
    jz      .Lde_fr_cg_ok
    cmp     edx, 255
    je      .Lde_fr_cg_cold
.Lde_fr_cg_have:
    cmp     edx, ecx
    ja      .Lde_fr_cg_cur
    mov     edx, [r15 + rdx * 4 + LCTX_GEN_TABLE]
    and     edx, 0x7FFFFFFF
.Lde_fr_cg_ok:
    imul    eax, edi, 0x85EBCA6B
    imul    ecx, esi, 0xC2B2AE35
    xor     eax, ecx
    imul    ecx, edx, 0x9E3779B9
    xor     eax, ecx
    mov     ecx, eax
    shr     ecx, 16
    xor     eax, ecx
    and     eax, DEFEQ_SET_MASK
    shl     eax, 5
    mov     ecx, [rip + g_cache_epoch]
    shl     ecx, 1
    mov     r8d, [rip + g_trans_epoch]
    lea     r8d, [r8d * 2 + 1]
    # Pack (e2 << 32) | e1 into r9 for single 64-bit key compare on both ways!
    mov     r9d, esi
    shl     r9, 32
    or      r9, rdi
    # Way 0
    cmp     qword ptr [r15 + rax + DEFEQ_CACHE + 4], r9
    jne     .Lde_fr_w1
    mov     r11d, [r15 + rax + DEFEQ_CACHE + 12]
    mov     r9d, r11d
    shr     r11d, 1
    cmp     r11d, edx
    jne     .Lde_fr_w1_repack
    mov     r11d, [r15 + rax + DEFEQ_CACHE]
    cmp     r11d, ecx
    je      .Lde_fr_hit
    cmp     r11d, r8d
    je      .Lde_fr_hit
.Lde_fr_w1_repack:
    mov     r9d, esi
    shl     r9, 32
    or      r9, rdi
.Lde_fr_w1:
    cmp     qword ptr [r15 + rax + DEFEQ_CACHE + 20], r9
    jne     .Lde_slow
    mov     r9d, [r15 + rax + DEFEQ_CACHE + 28]
    mov     r11d, r9d
    shr     r11d, 1
    cmp     r11d, edx
    jne     .Lde_slow
    mov     r11d, [r15 + rax + DEFEQ_CACHE + 16]
    cmp     r11d, ecx
    je      .Lde_fr_hit
    cmp     r11d, r8d
    je      .Lde_fr_hit
    jmp     .Lde_slow
.Lde_fr_hit:
    mov     eax, r9d
    and     eax, 1
    ret
.Lde_fr_cg_cold:
    mov     rax, [rip + g_expr_cold]
    mov     edx, [rax + r8 + 8]
    mov     eax, [rax + r9 + 8]
    cmp     edx, eax
    cmovb   edx, eax
    shr     edx, 2
    jmp     .Lde_fr_cg_have
.Lde_fr_cg_cur:
    mov     edx, [rip + g_lctx_gen]
    and     edx, 0x7FFFFFFF
    jmp     .Lde_fr_cg_ok

.Lde_slow:
    push    rbp
    mov     rbp, rsp
    push    rbx
    push    r12
    push    r13
    push    r14
    sub     rsp, 32
    # [rbp-40] = orig_e1, [rbp-44] = orig_e2, [rbp-48] = cacheable, [rbp-52] = is_type
    mov     [rbp - 40], edi
    mov     [rbp - 44], esi
    mov     [rbp - 48], edx
    mov     [rbp - 52], r10d
    mov     r12d, edi
    mov     r13d, esi

.Lde_quick:
    # Quick structural check before WHNF
    mov     r8, r12
    shl     r8, 4
    mov     r9, r13
    shl     r9, 4
    movzx     eax, byte ptr [r15 + r8 + EXPR_ARENA]
    cmp     al, byte ptr [r15 + r9 + EXPR_ARENA]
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
    # Quick structural checks before proof irrelevance:
    mov     r8, r12
    shl     r8, 4
    mov     r9, r13
    shl     r9, 4
    movzx     ecx, byte ptr [r15 + r8 + EXPR_ARENA]
    movzx     edx, byte ptr [r15 + r9 + EXPR_ARENA]
    cmp     ecx, edx
    jne     .Lde_pi_tag_chk
    cmp     ecx, EXPR_SORT
    je      .Lde_s_sort
    cmp     ecx, EXPR_FORALL
    je      .Lde_s_bind
    cmp     ecx, EXPR_LIT_NAT
    je      .Lde_no
    cmp     ecx, EXPR_LIT_STR
    je      .Lde_no
    cmp     ecx, EXPR_BVAR
    je      .Lde_no
    cmp     ecx, EXPR_CONST
    jne     .Lde_pi_tag_chk
    # Optimistic Const == Const (same name & equiv levels)
    mov     eax, [r15 + r8 + EXPR_ARENA + 4]
    cmp     eax, [r15 + r9 + EXPR_ARENA + 4]
    jne     .Lde_pi_tag_chk
    mov     eax, [r15 + r8 + EXPR_ARENA + 12]
    cmp     eax, [r15 + r9 + EXPR_ARENA + 12]
    jne     .Lde_pi_tag_chk
    push    rcx
    push    rdx
    mov     edi, [r15 + r8 + EXPR_ARENA + 8]
    mov     esi, [r15 + r9 + EXPR_ARENA + 8]
    mov     edx, eax
    call    levels_equiv
    pop     rdx
    pop     rcx
    test    eax, eax
    jnz     .Lde_yes

.Lde_pi_tag_chk:
    # Skip proof irrelevance for known Type comparisons (is_type != 0)!
    cmp     dword ptr [rbp - 52], 0
    jne     .Lde_lazy_delta
    # Skip Sort(2), Forall(6), LitNat(8), LitStr(9) (mask 0x344) on EITHER side — never Prop!
    mov     eax, 0x344
    bt      eax, ecx
    jc      .Lde_lazy_delta
    bt      eax, edx
    jc      .Lde_lazy_delta
    # Zero-allocation statically_not_proof fast-path on BOTH sides (skips infer_type_only!)
    mov     edi, r12d
    call    statically_not_proof
    test    eax, eax
    jnz     .Lde_lazy_delta
    mov     edi, r13d
    call    statically_not_proof
    test    eax, eax
    jnz     .Lde_lazy_delta
.Lde_pi_run:
    push    qword ptr [r15]
    push    qword ptr [r15 + 8]
    mov     edi, r12d
    call    infer_type_only
    test    eax, eax
    jz      .Lde_pi_skip
    mov     ebx, eax                                    # ty1
    # Sort(2), LitNat(8), LitStr(9) can never be a Prop (mask 0x304)
    mov     r8, rbx
    shl     r8, 4
    movzx     ecx, byte ptr [r15 + r8 + EXPR_ARENA]
    mov     eax, 0x304
    bt      eax, ecx
    jc      .Lde_pi_skip
    # Zero-alloc is_prop fast-path via ForallE-peeling + uninst_type(ty1)
    # Sound because (∀ x:A, B) : Sort(imax u v) is Prop iff B : Prop (v==0)!
    mov     edi, ebx
.Lde_pi_peel:
    mov     r8, rdi
    shl     r8, 4
    movzx     ecx, byte ptr [r15 + r8 + EXPR_ARENA]
    cmp     ecx, EXPR_FORALL
    je      .Lde_pi_peel_fa
    cmp     ecx, EXPR_MDATA
    jne     .Lde_pi_ut
    mov     edi, [r15 + r8 + EXPR_ARENA + 4]
    jmp     .Lde_pi_peel
.Lde_pi_peel_fa:
    mov     edi, [r15 + r8 + EXPR_ARENA + 12]
    jmp     .Lde_pi_peel
.Lde_pi_ut:
    call    uninst_type
    test    eax, eax
    jz      .Lde_pi_infer_ty
    mov     r8, rax
    shl     r8, 4
    cmp     byte ptr [r15 + r8 + EXPR_ARENA], EXPR_SORT
    jne     .Lde_pi_infer_ty
    mov     r14d, [r15 + r8 + EXPR_ARENA + 4]
    mov     edi, r14d
    call    level_is_zero
    test    eax, eax
    jnz     .Lde_pi_is_prop
    mov     edi, r14d
    call    level_is_nonzero
    test    eax, eax
    jnz     .Lde_pi_skip
.Lde_pi_infer_ty:
    mov     edi, ebx
    call    infer_type_only
    test    eax, eax
    jz      .Lde_pi_skip
    mov     edi, eax
    call    whnf
    mov     r8, rax
    shl     r8, 4
    cmp     byte ptr [r15 + r8 + EXPR_ARENA], EXPR_SORT
    jne     .Lde_pi_skip
    mov     edi, [r15 + r8 + EXPR_ARENA + 4]
    call    level_is_zero
    test    eax, eax
    jz      .Lde_pi_skip
.Lde_pi_is_prop:
    # t1 is a proof of Prop ty1! Check if ty1 == infer_type(t2)
    mov     edi, r13d
    call    infer_type_only
    test    eax, eax
    jz      .Lde_pi_skip
    pop     qword ptr [r15 + 8]
    pop     qword ptr [r15]
    mov     edi, ebx
    mov     esi, eax
    call    is_def_eq_types
    jmp     .Lde_ret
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
    # Only side 2 is delta-reducible: side 1 is non-delta, so looping unfold_delta_step
    # on side 2 is mathematically identical to whnf(r13d), EXCEPT whnf uses WHNF_CACHE,
    # AOT hot handlers, JIT, and avoids rebuilding App spines on every delta step!
    mov     edi, r13d
    call    whnf
    mov     r13d, eax
    jmp     .Lde_after_delta

.Lde_ld_has1:
    test    eax, eax
    jnz     .Lde_ld_both
    # Only side 1 is delta-reducible: call whnf(r12d) directly (cached + fast!)
    mov     edi, r12d
    call    whnf
    mov     r12d, eax
    jmp     .Lde_after_delta

.Lde_ld_both:
    # Both delta-reducible! If same regular (non-abbrev) decl_id, try comparing args first!
    # Never do this for abbrev defs (r14d == 1, e.g. casesOn/match_1/recOn), which must unfold
    # immediately to avoid comparing dead matcher branches under free variables!
    cmp     ebx, eax
    jne     .Lde_ld_cmp_hints
    cmp     r14d, 1
    je      .Lde_ld_unfold_both
    push    rax
    push    rdx
    mov     edi, r12d
    mov     esi, r13d
    mov     edx, 1
    call    is_def_eq_spine
    pop     rdx
    pop     rcx
    test    eax, eax
    jnz     .Lde_yes
.Lde_ld_unfold_both:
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
    shl     r8, 4
    mov     r9, r13
    shl     r9, 4
    movzx     eax, byte ptr [r15 + r8 + EXPR_ARENA]
    movzx     ecx, byte ptr [r15 + r9 + EXPR_ARENA]

    cmp     eax, EXPR_LIT_NAT
    je      .Lde_nat_l
    cmp     ecx, EXPR_LIT_NAT
    je      .Lde_nat_r
    cmp     eax, EXPR_LIT_STR
    je      .Lde_str_l
    cmp     ecx, EXPR_LIT_STR
    je      .Lde_str_r
    jmp     .Lde_struct

.Lde_str_l:
    cmp     ecx, EXPR_LIT_STR
    jne     .Lde_str_l_other
    mov     edi, [r15 + r8 + EXPR_ARENA + 4]
    mov     esi, [r15 + r9 + EXPR_ARENA + 4]
    call    str_eq_arena
    jmp     .Lde_ret
.Lde_str_l_other:
    mov     edi, r12d
    mov     esi, r13d
    call    is_def_eq_lit_str
    jmp     .Lde_ret
.Lde_str_r:
    mov     edi, r13d
    mov     esi, r12d
    call    is_def_eq_lit_str
    jmp     .Lde_ret

.Lde_nat_l:
    cmp     ecx, EXPR_LIT_NAT
    jne     .Lde_nat_l_other
    mov     edx, [r15 + r8 + EXPR_ARENA + 12]           # c1 (0=inline u64, >0=bignum limbs)
    cmp     edx, [r15 + r9 + EXPR_ARENA + 12]
    jne     .Lde_no
    test    edx, edx
    jnz     .Lde_nat_big_eq
    mov     rax, [r15 + r8 + EXPR_ARENA + 4]            # (hi<<32)|lo
    cmp     rax, [r15 + r9 + EXPR_ARENA + 4]
    je      .Lde_yes
    jmp     .Lde_no
.Lde_nat_big_eq:
    mov     edi, [r15 + r8 + EXPR_ARENA + 4]
    mov     esi, [r15 + r9 + EXPR_ARENA + 4]
    xor     ecx, ecx
.Lde_nat_blp:
    cmp     ecx, edx
    jae     .Lde_yes
    lea     r10d, [edi + ecx * 4]
    lea     r11d, [esi + ecx * 4]
    mov     eax, [r15 + r10]
    cmp     eax, [r15 + r11]
    jne     .Lde_no
    inc     ecx
    jmp     .Lde_nat_blp
.Lde_nat_l_other:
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

    cmp     eax, EXPR_APP
    je      .Lde_s_app
    cmp     eax, EXPR_CONST
    je      .Lde_s_const
    cmp     eax, EXPR_LAM
    je      .Lde_s_bind
    cmp     eax, EXPR_FORALL
    je      .Lde_s_bind
    cmp     eax, EXPR_PROJ
    je      .Lde_s_proj
    cmp     eax, EXPR_SORT
    je      .Lde_s_sort
    jmp     .Lde_unit_eta                               # BVar/FVar/LitStr not equal

.Lde_s_sort:
    mov     edi, [r15 + r8 + EXPR_ARENA + 4]
    mov     esi, [r15 + r9 + EXPR_ARENA + 4]
    call    level_is_equiv
    jmp     .Lde_ret

.Lde_s_const:
    mov     eax, [r15 + r8 + EXPR_ARENA + 4]
    cmp     eax, [r15 + r9 + EXPR_ARENA + 4]
    jne     .Lde_unit_eta
    mov     edx, [r15 + r8 + EXPR_ARENA + 12]
    cmp     edx, [r15 + r9 + EXPR_ARENA + 12]
    jne     .Lde_unit_eta
    mov     edi, [r15 + r8 + EXPR_ARENA + 8]
    mov     esi, [r15 + r9 + EXPR_ARENA + 8]
    call    levels_equiv
    test    eax, eax
    jnz     .Lde_yes
    jmp     .Lde_unit_eta

.Lde_s_app:
    # Iterative right-to-left App-spine comparison
    mov     edi, r12d
    mov     esi, r13d
    xor     edx, edx
    call    is_def_eq_spine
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
    test    eax, eax
    jnz     .Lde_yes
    jmp     .Lde_unit_eta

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
    # Known Type comparisons can never be 1-ctor structure values!
    cmp     dword ptr [rbp - 52], 0
    jne     .Lde_no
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
    mov     r11d, [rbp - 48]                            # cache_gen
    mov     edx, [rbp - 40]                             # orig_e1
    mov     r8d, [rbp - 44]                             # orig_e2
    imul    ecx, edx, 0x85EBCA6B
    imul    r9d, r8d, 0xC2B2AE35
    xor     ecx, r9d
    imul    r9d, r11d, 0x9E3779B9
    xor     ecx, r9d
    mov     r9d, ecx
    shr     r9d, 16
    xor     ecx, r9d
    and     ecx, DEFEQ_SET_MASK
    shl     ecx, 5
    mov     r9,  [r15 + rcx + DEFEQ_CACHE]
    mov     r10, [r15 + rcx + DEFEQ_CACHE + 8]
    mov     [r15 + rcx + DEFEQ_CACHE + 16], r9
    mov     [r15 + rcx + DEFEQ_CACHE + 24], r10
    mov     r9d, [rip + g_cache_epoch]
    shl     r9d, 1
    mov     r10d, [rip + g_decl_mark]
    cmp     edx, r10d
    jae     .Lde_ep_trans
    cmp     r8d, r10d
    jb      .Lde_ep_ok
.Lde_ep_trans:
    mov     r9d, [rip + g_trans_epoch]
    lea     r9d, [r9d * 2 + 1]
.Lde_ep_ok:
    mov     [r15 + rcx + DEFEQ_CACHE],      r9d
    mov     [r15 + rcx + DEFEQ_CACHE + 4],  edx
    mov     [r15 + rcx + DEFEQ_CACHE + 8],  r8d
    shl     r11d, 1
    or      r11d, eax
    mov     [r15 + rcx + DEFEQ_CACHE + 12], r11d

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
    shl     r8, 4
    cmp     byte ptr [r15 + r8 + EXPR_ARENA], EXPR_APP
    jne     .Ldenl_no
    mov     eax, [r15 + r8 + EXPR_ARENA + 4]
    mov     r9, rax
    shl     r9, 4
    cmp     byte ptr [r15 + r9 + EXPR_ARENA], EXPR_CONST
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
    shl     r8, 4
    cmp     byte ptr [r15 + r8 + EXPR_ARENA], EXPR_CONST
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
    shl     r8, 4
    mov     edi, [r15 + r8 + EXPR_ARENA + 4]            # name
    mov     esi, [r15 + r8 + EXPR_ARENA + 8]            # dom
    xor     edx, edx
    movzx   ecx, byte ptr [r15 + r8 + EXPR_ARENA + 1]
    shr     ecx, 2                                      # binfo
    call    lctx_push
    test    eax, eax
    jz      .Ldela_no
    mov     edi, eax
    call    expr_mk_fvar
    mov     ebx, eax
    mov     r8, r12
    shl     r8, 4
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

# Helper: expr_get_app_head(edi=e) -> eax (unwinds unlimited App / MData)
expr_get_app_head:
    mov     eax, edi
.Legah_lp:
    mov     r8, rax
    shl     r8, 4
    movzx     ecx, byte ptr [r15 + r8 + EXPR_ARENA]
    cmp     ecx, EXPR_APP
    je      .Legah_app
    cmp     ecx, EXPR_MDATA
    je      .Legah_mdata
    ret
.Legah_app:
    mov     eax, [r15 + r8 + EXPR_ARENA + 4]
    jmp     .Legah_lp
.Legah_mdata:
    mov     eax, [r15 + r8 + EXPR_ARENA + 8]
    jmp     .Legah_lp

# Helper: is_def_eq_struct_eta(edi=t1, esi=t2) -> eax (0/1)
# Handles Lean 4 structure eta (both 0-field Unit-like and k-field structures).
is_def_eq_struct_eta:
    # Quick reject Sort(2), Lam(5), Forall(6), LitNat(8), LitStr(9) (mask 0x364)
    mov     r8d, edi
    shl     r8, 4
    movzx     ecx, byte ptr [r15 + r8 + EXPR_ARENA]
    mov     eax, 0x364
    bt      eax, ecx
    jc      .Ldese_fast_no
    push    rbp
    push    rbx
    push    r12
    push    r13
    push    r14
    sub     rsp, 16
    mov     r12d, edi
    mov     r13d, esi
    push    qword ptr [r15]
    push    qword ptr [r15 + 8]

    mov     edi, r12d
    call    infer_type_only
    test    eax, eax
    jz      .Ldese_no
    mov     edi, eax
    call    whnf
    # Unwind type of t1 to head (unlimited arity!)
    mov     edi, eax
    call    expr_get_app_head
    mov     r8, rax
    shl     r8, 4
    cmp     byte ptr [r15 + r8 + EXPR_ARENA], EXPR_CONST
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
    mov     ebp, [r15 + rdx]                            # ctor_name
    mov     edi, ebp
    call    env_find
    test    eax, eax
    jz      .Ldese_no
    mov     r10, rax
    shl     r10, 6
    mov     r14d, [r15 + r10 + DECL_ARENA + 40]         # num_fields
    mov     eax, [r15 + r10 + DECL_ARENA + 36]          # num_params
    add     eax, r14d                                   # min_args = num_params + num_fields
    mov     [rsp + 16], eax                             # save min_args (above the 2 saved error qwords)

    # Check if t2 has the same type (for 0-field Unit-like eta, or general struct eta)
    # Restore error state before recursive is_def_eq calls
    pop     qword ptr [r15 + 8]
    pop     qword ptr [r15]

    test    r14d, r14d
    jnz     .Ldese_fields
    # 0-field structure (e.g. PUnit / Unit): equal iff types are def_eq!
    mov     edi, r12d
    call    infer_type_only
    test    eax, eax
    jz      .Ldese_no2
    push    rax
    mov     edi, r13d
    call    infer_type_only
    pop     rdi
    test    eax, eax
    jz      .Ldese_no2
    mov     esi, eax
    call    is_def_eq
    jmp     .Ldese_ret

.Ldese_fields:
    # Check that at least one of t1, t2 is a fully-applied application of THIS structure's
    # unique constructor (ctor_name == ebp, nargs >= num_params + num_fields) — prevents
    # cross-type infinite recursion!
    mov     edx, [rsp]                                  # min_args
    mov     eax, r12d
    xor     ecx, ecx
.Ldese_h1_lp:
    mov     r8, rax
    shl     r8, 4
    movzx     esi, byte ptr [r15 + r8 + EXPR_ARENA]
    cmp     esi, EXPR_APP
    je      .Ldese_h1_app
    cmp     esi, EXPR_MDATA
    je      .Ldese_h1_md
    cmp     esi, EXPR_CONST
    jne     .Ldese_chk2
    cmp     [r15 + r8 + EXPR_ARENA + 4], ebp
    jne     .Ldese_chk2
    cmp     ecx, edx
    jae     .Ldese_do_proj
    jmp     .Ldese_chk2
.Ldese_h1_app:
    mov     eax, [r15 + r8 + EXPR_ARENA + 4]
    inc     ecx
    jmp     .Ldese_h1_lp
.Ldese_h1_md:
    mov     eax, [r15 + r8 + EXPR_ARENA + 8]
    jmp     .Ldese_h1_lp
.Ldese_chk2:
    mov     eax, r13d
    xor     ecx, ecx
.Ldese_h2_lp:
    mov     r8, rax
    shl     r8, 4
    movzx     esi, byte ptr [r15 + r8 + EXPR_ARENA]
    cmp     esi, EXPR_APP
    je      .Ldese_h2_app
    cmp     esi, EXPR_MDATA
    je      .Ldese_h2_md
    cmp     esi, EXPR_CONST
    jne     .Ldese_no2
    cmp     [r15 + r8 + EXPR_ARENA + 4], ebp
    jne     .Ldese_no2
    cmp     ecx, edx
    jb      .Ldese_no2
    jmp     .Ldese_do_proj
.Ldese_h2_app:
    mov     eax, [r15 + r8 + EXPR_ARENA + 4]
    inc     ecx
    jmp     .Ldese_h2_lp
.Ldese_h2_md:
    mov     eax, [r15 + r8 + EXPR_ARENA + 8]
    jmp     .Ldese_h2_lp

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
    add     rsp, 16
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    pop     rbp
    ret
.Ldese_fast_no:
    xor     eax, eax
    ret
