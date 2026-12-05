.intel_syntax noprefix

# =============================================================================
# 05_jit.s — Real Lean-to-x86_64 Native Machine-Code JIT Compiler
#
# Allocates a 4 MiB executable code buffer via Linux mmap(PROT_READ|WRITE|EXEC),
# compiles closed Lean Exprs (LitNat, Nat.add/sub/mul/div/mod/succ/pred/beq/ble,
# LetE, Lam/App beta-redexes, Prod.mk/Proj, Bool.rec, and register-allocated
# Nat.rec loops — scalar, 128-bit multiplicative, and unboxed Prod pairs!)
# directly into native x86_64 machine code bytes, executes via `call rbx`,
# and quotes the returned u64/u128 back into a hash-consed Lean ExprId (LitNat).
# =============================================================================

.equ SYS_MMAP_J,            9
.equ SYS_CLOCK_GETTIME_J,   228
.equ CLOCK_MONOTONIC_J,     1
.equ PROT_RWX,              7           # PROT_READ | PROT_WRITE | PROT_EXEC
.equ MAP_PRIV_ANON,         0x22        # MAP_PRIVATE | MAP_ANONYMOUS
.equ JIT_BUF_SIZE,          0x400000    # 4 MiB executable JIT buffer
.equ ARENA_SIZE_J,          0x80000000  # 2 GiB kernel arena
.equ PROT_RW_J,             3
.equ MAP_PRIV_ANON_NR_J,    0x4022

.equ EXPR_ARENA_J,          0x06800000
.equ DECL_ARENA_J,          0x32800000
.equ WHNF_CACHE_J,          0x35000000
.equ WHNF_CACHE_BYTES_J,    0x01000000  # 16 MiB

.equ EXPR_BVAR_J,           0
.equ EXPR_FVAR_J,           1
.equ EXPR_SORT_J,           2
.equ EXPR_CONST_J,          3
.equ EXPR_APP_J,            4
.equ EXPR_LAM_J,            5
.equ EXPR_FORALL_J,         6
.equ EXPR_LET_J,            7
.equ EXPR_LIT_NAT_J,        8
.equ EXPR_LIT_STR_J,        9
.equ EXPR_PROJ_J,           10
.equ EXPR_MDATA_J,          11

# Compile-time environment entry kinds (16 bytes per entry: +0 kind, +4 val1, +8 val2)
.equ ENV_REG,               1           # val1 = reg id (0=rbx, 1=r12, 2=r13, 3=r14)
.equ ENV_STACK,             2           # val1 = positive byte offset from rbp ([rbp - val1])
.equ ENV_LAM,               3           # val1 = ExprId of Lam node (for beta-inlining)
.equ ENV_PAIR_REG,          4           # val1 = reg_fst (r13=2), val2 = reg_snd (r14=3)
.equ ENV_PAIR_STACK,        5           # val1 = slot_fst, val2 = slot_snd

.equ JIT_ENV_CAP,           256
.equ JIT_SPINE_CAP,         64

.section .bss
.align 8
.globl g_jit_buf, g_jit_ptr, g_jit_end
.globl g_jit_disabled, g_jit_stats, g_jit_hits, g_jit_bytes
g_jit_buf:          .quad 0
g_jit_ptr:          .quad 0
g_jit_end:          .quad 0
g_jit_last_start:   .quad 0
g_jit_last_size:    .long 0
g_jit_err:          .long 0
g_jit_ret_u128:     .long 0
g_jit_env_len:      .long 0
g_jit_next_slot:    .long 0             # next stack slot offset from rbp (starts at 40)
g_jit_disabled:     .long 0
g_jit_stats:        .long 0
g_jit_hits:         .long 0
g_jit_bytes:        .long 0
g_name_Nat_rec:     .long 0
g_name_Nat_pred:    .long 0
g_name_Bool_rec:    .long 0
g_name_Prod:        .long 0
g_name_Prod_mk:     .long 0

.align 16
g_jit_env:          .space (JIT_ENV_CAP * 16)

.section .rodata
s_jit_Prod:         .ascii "Prod"
s_jit_mk:           .ascii "mk"
s_jit_rec:          .ascii "rec"
s_jit_pred:         .ascii "pred"

.section .text

# =============================================================================
# LOW-LEVEL x86_64 MACHINE-CODE EMITTERS
# rdi = byte/word/dword/qword to emit; writes to [g_jit_ptr] and advances it.
# Preserves all callee-saved registers and r15.
# =============================================================================

jit_emit8:
    mov     rax, [rip + g_jit_ptr]
    cmp     rax, [rip + g_jit_end]
    jae     .Lje_oom
    mov     [rax], dil
    inc     rax
    mov     [rip + g_jit_ptr], rax
    ret
.Lje_oom:
    mov     dword ptr [rip + g_jit_err], 1
    ret

jit_emit16:
    mov     rax, [rip + g_jit_ptr]
    lea     rcx, [rax + 2]
    cmp     rcx, [rip + g_jit_end]
    ja      .Lje_oom
    mov     [rax], di
    mov     [rip + g_jit_ptr], rcx
    ret

jit_emit24:
    # dil = b0, sil = b1, dl = b2
    mov     rax, [rip + g_jit_ptr]
    lea     rcx, [rax + 3]
    cmp     rcx, [rip + g_jit_end]
    ja      .Lje_oom
    mov     [rax], dil
    mov     [rax + 1], sil
    mov     [rax + 2], dl
    mov     [rip + g_jit_ptr], rcx
    ret

jit_emit32:
    mov     rax, [rip + g_jit_ptr]
    lea     rcx, [rax + 4]
    cmp     rcx, [rip + g_jit_end]
    ja      .Lje_oom
    mov     [rax], edi
    mov     [rip + g_jit_ptr], rcx
    ret

jit_emit64:
    mov     rax, [rip + g_jit_ptr]
    lea     rcx, [rax + 8]
    cmp     rcx, [rip + g_jit_end]
    ja      .Lje_oom
    mov     [rax], rdi
    mov     [rip + g_jit_ptr], rcx
    ret

# jit_emit_mov_rax_imm64(rdi = imm64)
jit_emit_mov_rax_imm64:
    test    rdi, rdi
    jnz     .Lmri_nz
    # xor eax, eax (31 C0)
    mov     edi, 0xC031
    jmp     jit_emit16
.Lmri_nz:
    mov     rax, 0xFFFFFFFF
    cmp     rdi, rax
    ja      .Lmri_64
    # mov eax, imm32 (B8 <imm32>)
    push    rdi
    mov     edi, 0xB8
    call    jit_emit8
    pop     rdi
    jmp     jit_emit32
.Lmri_64:
    # movabs rax, imm64 (48 B8 <imm64>)
    push    rdi
    mov     edi, 0xB848
    call    jit_emit16
    pop     rdi
    jmp     jit_emit64

# jit_emit_mov_rax_reg(edi = reg_id: 0=rbx, 1=r12, 2=r13, 3=r14)
jit_emit_mov_rax_reg:
    cmp     edi, 0
    je      .Lmrr_rbx
    cmp     edi, 1
    je      .Lmrr_r12
    cmp     edi, 2
    je      .Lmrr_r13
    # r14: mov rax, r14 (4C 89 F0)
    mov     edi, 0x4C
    mov     esi, 0x89
    mov     edx, 0xF0
    jmp     jit_emit24
.Lmrr_rbx:
    # mov rax, rbx (48 89 D8)
    mov     edi, 0x48
    mov     esi, 0x89
    mov     edx, 0xD8
    jmp     jit_emit24
.Lmrr_r12:
    # mov rax, r12 (4C 89 E0)
    mov     edi, 0x4C
    mov     esi, 0x89
    mov     edx, 0xE0
    jmp     jit_emit24
.Lmrr_r13:
    # mov rax, r13 (4C 89 E8)
    mov     edi, 0x4C
    mov     esi, 0x89
    mov     edx, 0xE8
    jmp     jit_emit24

# jit_emit_ovf_check(): emits `adc r11d, 0` (41 83 D3 00) — 1-cycle branchless overflow latch
jit_emit_ovf_check:
    mov     edi, 0x00D38341
    jmp     jit_emit32

# jit_emit_add_rax_reg(edi = reg_id: 0=rbx, 1=r12, 2=r13, 3=r14)
jit_emit_add_rax_reg:
    cmp     edi, 0
    je      .Larr_rbx
    cmp     edi, 1
    je      .Larr_r12
    cmp     edi, 2
    je      .Larr_r13
    # add rax, r14 (4C 01 F0)
    mov     edi, 0x4C
    mov     esi, 0x01
    mov     edx, 0xF0
    call    jit_emit24
    jmp     jit_emit_ovf_check
.Larr_rbx:
    # add rax, rbx (48 01 D8)
    mov     edi, 0x48
    mov     esi, 0x01
    mov     edx, 0xD8
    call    jit_emit24
    jmp     jit_emit_ovf_check
.Larr_r12:
    # add rax, r12 (4C 01 E0)
    mov     edi, 0x4C
    mov     esi, 0x01
    mov     edx, 0xE0
    call    jit_emit24
    jmp     jit_emit_ovf_check
.Larr_r13:
    # add rax, r13 (4C 01 E8)
    mov     edi, 0x4C
    mov     esi, 0x01
    mov     edx, 0xE8
    call    jit_emit24
    jmp     jit_emit_ovf_check

# Helper: check if expr (edi) is directly in a callee-saved register
# (BVar -> ENV_REG, or Proj(0/1, BVar -> ENV_PAIR_REG)).
# Returns eax = 1 (and edx = reg_id 0..3) if yes, else eax = 0.
jit_is_reg_expr:
    mov     rax, rdi
    shl     rax, 5
    mov     ecx, [r15 + rax + EXPR_ARENA_J]
    cmp     ecx, EXPR_BVAR_J
    je      .Lire_bvar
    cmp     ecx, EXPR_PROJ_J
    je      .Lire_proj
    xor     eax, eax
    ret
.Lire_bvar:
    mov     r8d, [r15 + rax + EXPR_ARENA_J + 4]
    mov     r9d, [rip + g_jit_env_len]
    cmp     r8d, r9d
    jae     .Lire_no
    sub     r9d, 1
    sub     r9d, r8d
    shl     r9, 4
    lea     r10, [rip + g_jit_env]
    cmp     dword ptr [r10 + r9], ENV_REG
    jne     .Lire_no
    mov     edx, [r10 + r9 + 4]
    mov     eax, 1
    ret
.Lire_proj:
    mov     r11d, [r15 + rax + EXPR_ARENA_J + 8]    # idx (0 or 1)
    cmp     r11d, 1
    ja      .Lire_no
    mov     ecx, [r15 + rax + EXPR_ARENA_J + 12]    # inner
    mov     rax, rcx
    shl     rax, 5
    cmp     dword ptr [r15 + rax + EXPR_ARENA_J], EXPR_BVAR_J
    jne     .Lire_no
    mov     r8d, [r15 + rax + EXPR_ARENA_J + 4]
    mov     r9d, [rip + g_jit_env_len]
    cmp     r8d, r9d
    jae     .Lire_no
    sub     r9d, 1
    sub     r9d, r8d
    shl     r9, 4
    lea     r10, [rip + g_jit_env]
    cmp     dword ptr [r10 + r9], ENV_PAIR_REG
    jne     .Lire_no
    mov     edx, [r10 + r9 + 4]
    test    r11d, r11d
    jz      .Lire_yes
    mov     edx, [r10 + r9 + 8]
.Lire_yes:
    mov     eax, 1
    ret
.Lire_no:
    xor     eax, eax
    ret

# jit_emit_store_slot(edi = positive slot_off): mov [rbp - slot_off], rax (48 89 85 <neg32>)
jit_emit_store_slot:
    push    rdi
    mov     edi, 0x48
    mov     esi, 0x89
    mov     edx, 0x85
    call    jit_emit24
    pop     rdi
    neg     edi
    jmp     jit_emit32

# jit_emit_load_slot(edi = positive slot_off): mov rax, [rbp - slot_off] (48 8B 85 <neg32>)
jit_emit_load_slot:
    push    rdi
    mov     edi, 0x48
    mov     esi, 0x8B
    mov     edx, 0x85
    call    jit_emit24
    pop     rdi
    neg     edi
    jmp     jit_emit32

# jit_emit_add_rax_imm32(edi = imm32):
#   if 0..127: 48 83 C0 <imm8>
#   else:      48 05 <imm32>
jit_emit_add_rax_imm32:
    cmp     edi, 127
    ja      .Lari_32
    push    rdi
    mov     edi, 0x48
    mov     esi, 0x83
    mov     edx, 0xC0
    call    jit_emit24
    pop     rdi
    call    jit_emit8
    jmp     jit_emit_ovf_check
.Lari_32:
    push    rdi
    mov     edi, 0x0548
    call    jit_emit16
    pop     rdi
    call    jit_emit32
    jmp     jit_emit_ovf_check

# =============================================================================
# COMPILE-TIME ENVIRONMENT HELPERS
# =============================================================================

# jit_env_push(edi = kind, esi = val1, edx = val2)
jit_env_push:
    mov     eax, [rip + g_jit_env_len]
    cmp     eax, JIT_ENV_CAP
    jae     .Ljep_err
    mov     ecx, eax
    inc     eax
    mov     [rip + g_jit_env_len], eax
    shl     rcx, 4
    lea     r8, [rip + g_jit_env]
    mov     [r8 + rcx], edi
    mov     [r8 + rcx + 4], esi
    mov     [r8 + rcx + 8], edx
    ret
.Ljep_err:
    mov     dword ptr [rip + g_jit_err], 1
    ret

jit_env_pop:
    mov     eax, [rip + g_jit_env_len]
    test    eax, eax
    jz      .Ljepop_ret
    dec     eax
    mov     [rip + g_jit_env_len], eax
.Ljepop_ret:
    ret

# Helper: resolve cached JIT names (Nat.rec, Bool.rec, Prod, Prod.mk) lazily
jit_ensure_names:
    push    rbx
    cmp     dword ptr [rip + g_name_Nat_rec], 0
    jne     .Ljen_done
    # Intern "rec"
    lea     rdi, [rip + s_jit_rec]
    mov     esi, 3
    call    str_intern
    mov     ebx, eax
    # Nat.rec
    mov     edi, [rip + g_name_Nat]
    mov     esi, ebx
    call    name_mk_str
    mov     [rip + g_name_Nat_rec], eax
    # Nat.pred
    lea     rdi, [rip + s_jit_pred]
    mov     esi, 4
    call    str_intern
    mov     edi, [rip + g_name_Nat]
    mov     esi, eax
    call    name_mk_str
    mov     [rip + g_name_Nat_pred], eax
    # Bool.rec
    mov     edi, [rip + g_name_Bool]
    mov     esi, ebx
    call    name_mk_str
    mov     [rip + g_name_Bool_rec], eax
    # Prod
    lea     rdi, [rip + s_jit_Prod]
    mov     esi, 4
    call    str_intern
    xor     edi, edi
    mov     esi, eax
    call    name_mk_str
    mov     [rip + g_name_Prod], eax
    mov     ebx, eax
    # Prod.mk
    lea     rdi, [rip + s_jit_mk]
    mov     esi, 2
    call    str_intern
    mov     edi, ebx
    mov     esi, eax
    call    name_mk_str
    mov     [rip + g_name_Prod_mk], eax
.Ljen_done:
    pop     rbx
    ret

# Helper: check if ExprId (edi) is small LitNat fitting in signed imm32 (0..0x7FFFFFFF).
# Returns eax = 1 (and edx = value) if yes, else eax = 0.
jit_is_small_nat:
    mov     rax, rdi
    shl     rax, 5
    cmp     dword ptr [r15 + rax + EXPR_ARENA_J], EXPR_LIT_NAT_J
    jne     .Lisn_no
    cmp     dword ptr [r15 + rax + EXPR_ARENA_J + 12], 0    # num_limbs == 0
    jne     .Lisn_no
    cmp     dword ptr [r15 + rax + EXPR_ARENA_J + 8], 0     # hi == 0
    jne     .Lisn_no
    mov     edx, [r15 + rax + EXPR_ARENA_J + 4]             # lo
    cmp     edx, 0x7FFFFFFF
    ja      .Lisn_no
    mov     eax, 1
    ret
.Lisn_no:
    xor     eax, eax
    ret

# Helper: unwrap App spine into stack buffer [rsi] (args in application order 0..argc-1).
# jit_get_spine(edi = expr, rsi = args_buf, edx = cap) -> eax = head_expr, ecx = argc
jit_get_spine:
    xor     ecx, ecx
    mov     eax, edi
.Ljgs_loop:
    mov     r8, rax
    shl     r8, 5
    mov     r9d, [r15 + r8 + EXPR_ARENA_J]
    cmp     r9d, EXPR_MDATA_J
    jne     .Ljgs_chk_app
    mov     eax, [r15 + r8 + EXPR_ARENA_J + 8]              # unwrap MData
    jmp     .Ljgs_loop
.Ljgs_chk_app:
    cmp     r9d, EXPR_APP_J
    jne     .Ljgs_rev
    cmp     ecx, edx
    jae     .Ljgs_rev
    mov     r10d, [r15 + r8 + EXPR_ARENA_J + 8]             # arg
    mov     [rsi + rcx * 4], r10d
    inc     ecx
    mov     eax, [r15 + r8 + EXPR_ARENA_J + 4]              # fn
    jmp     .Ljgs_loop
.Ljgs_rev:
    # Reverse args[0..argc-1] in place
    xor     r8d, r8d
    lea     r9d, [ecx - 1]
.Ljgs_rloop:
    cmp     r8d, r9d
    jge     .Ljgs_done
    mov     r10d, [rsi + r8 * 4]
    mov     r11d, [rsi + r9 * 4]
    mov     [rsi + r8 * 4], r11d
    mov     [rsi + r9 * 4], r10d
    inc     r8d
    dec     r9d
    jmp     .Ljgs_rloop
.Ljgs_done:
    ret

# Helper: check if expr (edi) is Prod.mk _ _ e0 e1 (4 args, head = Const Prod.mk).
# Returns eax = 1 (and r8d = e0, r9d = e1) if yes, else eax = 0.
jit_match_prod_mk:
    sub     rsp, 40                     # 32B args_buf + 8B align
    mov     rsi, rsp
    mov     edx, 8
    call    jit_get_spine               # eax = head, ecx = argc
    cmp     ecx, 4
    jne     .Lmpm_no
    mov     r10, rax
    shl     r10, 5
    cmp     dword ptr [r15 + r10 + EXPR_ARENA_J], EXPR_CONST_J
    jne     .Lmpm_no
    mov     edx, [r15 + r10 + EXPR_ARENA_J + 4]
    cmp     edx, [rip + g_name_Prod_mk]
    jne     .Lmpm_no
    mov     r8d, [rsp + 8]              # arg[2] = fst
    mov     r9d, [rsp + 12]             # arg[3] = snd
    add     rsp, 40
    mov     eax, 1
    ret
.Lmpm_no:
    add     rsp, 40
    xor     eax, eax
    ret

# Helper: check if expr (edi) is Nat.mul (BVar 0) factor OR Nat.mul factor (BVar 0).
# Returns eax = 1 (and edx = factor_expr) if yes, else eax = 0.
jit_match_mul_ih:
    sub     rsp, 40
    mov     rsi, rsp
    mov     edx, 8
    call    jit_get_spine
    cmp     ecx, 2
    jne     .Lmmi_no
    mov     r10, rax
    shl     r10, 5
    cmp     dword ptr [r15 + r10 + EXPR_ARENA_J], EXPR_CONST_J
    jne     .Lmmi_no
    mov     r11d, [r15 + r10 + EXPR_ARENA_J + 4]
    cmp     r11d, [rip + g_name_Nat_mul]
    jne     .Lmmi_no
    # Check arg[0] == BVar 0
    mov     r8d, [rsp]
    mov     r9, r8
    shl     r9, 5
    cmp     dword ptr [r15 + r9 + EXPR_ARENA_J], EXPR_BVAR_J
    jne     .Lmmi_chk1
    cmp     dword ptr [r15 + r9 + EXPR_ARENA_J + 4], 0
    jne     .Lmmi_chk1
    mov     edx, [rsp + 4]              # factor = arg[1]
    add     rsp, 40
    mov     eax, 1
    ret
.Lmmi_chk1:
    mov     r8d, [rsp + 4]
    mov     r9, r8
    shl     r9, 5
    cmp     dword ptr [r15 + r9 + EXPR_ARENA_J], EXPR_BVAR_J
    jne     .Lmmi_no
    cmp     dword ptr [r15 + r9 + EXPR_ARENA_J + 4], 0
    jne     .Lmmi_no
    mov     edx, [rsp]                  # factor = arg[0]
    add     rsp, 40
    mov     eax, 1
    ret
.Lmmi_no:
    add     rsp, 40
    xor     eax, eax
    ret

# =============================================================================
# RECURSIVE EXPRESSION COMPILER
# jit_compile_expr(edi = expr_id) -> compiles expression to leave result in rax
# (Sets g_jit_err = 1 if expression is unsupported or buffer full)
# =============================================================================
jit_compile_expr:
    cmp     dword ptr [rip + g_jit_err], 0
    jne     .Ljce_ret_early
    push    rbp
    mov     rbp, rsp
    push    rbx
    push    r12
    push    r13
    push    r14
    sub     rsp, 288                    # local args buffer (64*4=256B) + locals

    mov     ebx, edi                    # ebx = expr_id
    mov     rax, rbx
    shl     rax, 5
    mov     r12d, [r15 + rax + EXPR_ARENA_J]    # tag

    # --- MData: unwrap ---
    cmp     r12d, EXPR_MDATA_J
    jne     .Ljce_chk_lit
    mov     edi, [r15 + rax + EXPR_ARENA_J + 8]
    call    jit_compile_expr
    jmp     .Ljce_done

    # --- LitNat ---
.Ljce_chk_lit:
    cmp     r12d, EXPR_LIT_NAT_J
    jne     .Ljce_chk_bvar
    cmp     dword ptr [r15 + rax + EXPR_ARENA_J + 12], 0    # bignum?
    jne     .Ljce_fail
    mov     edi, [r15 + rax + EXPR_ARENA_J + 4]             # lo32
    mov     esi, [r15 + rax + EXPR_ARENA_J + 8]             # hi32
    shl     rsi, 32
    or      rdi, rsi
    call    jit_emit_mov_rax_imm64
    jmp     .Ljce_done

    # --- BVar ---
.Ljce_chk_bvar:
    cmp     r12d, EXPR_BVAR_J
    jne     .Ljce_chk_const
    mov     ecx, [r15 + rax + EXPR_ARENA_J + 4]             # idx
    mov     edx, [rip + g_jit_env_len]
    cmp     ecx, edx
    jae     .Ljce_fail
    sub     edx, 1
    sub     edx, ecx                                        # env slot index
    shl     rdx, 4
    lea     r8, [rip + g_jit_env]
    mov     r9d, [r8 + rdx]                                 # kind
    mov     edi, [r8 + rdx + 4]                             # val1
    cmp     r9d, ENV_REG
    je      .Ljce_bvar_reg
    cmp     r9d, ENV_STACK
    je      .Ljce_bvar_stack
    jmp     .Ljce_fail
.Ljce_bvar_reg:
    call    jit_emit_mov_rax_reg
    jmp     .Ljce_done
.Ljce_bvar_stack:
    call    jit_emit_load_slot
    jmp     .Ljce_done

    # --- Const ---
.Ljce_chk_const:
    cmp     r12d, EXPR_CONST_J
    jne     .Ljce_chk_let
    mov     r13d, [r15 + rax + EXPR_ARENA_J + 4]            # name_id
    cmp     r13d, [rip + g_name_Nat_zero]
    je      .Ljce_const_zero
    cmp     r13d, [rip + g_name_Bool_false]
    je      .Ljce_const_zero
    cmp     r13d, [rip + g_name_Bool_true]
    je      .Ljce_const_one
    # Transparent Def unfolding
    mov     edi, r13d
    call    env_find
    test    eax, eax
    jz      .Ljce_fail
    mov     rcx, rax
    shl     rcx, 6
    cmp     dword ptr [r15 + rcx + DECL_ARENA_J], 2         # DECL_DEF
    jne     .Ljce_fail
    mov     edi, [r15 + rcx + DECL_ARENA_J + 20]            # value
    test    edi, edi
    jz      .Ljce_fail
    call    jit_compile_expr
    jmp     .Ljce_done
.Ljce_const_zero:
    xor     edi, edi
    call    jit_emit_mov_rax_imm64
    jmp     .Ljce_done
.Ljce_const_one:
    mov     edi, 1
    call    jit_emit_mov_rax_imm64
    jmp     .Ljce_done

    # --- LetE (a=name, b=type, c=val, d=body) ---
.Ljce_chk_let:
    cmp     r12d, EXPR_LET_J
    jne     .Ljce_chk_proj
    mov     r13d, [r15 + rax + EXPR_ARENA_J + 12]           # val
    mov     r14d, [r15 + rax + EXPR_ARENA_J + 16]           # body
    mov     rcx, r13
    shl     rcx, 5
    cmp     dword ptr [r15 + rcx + EXPR_ARENA_J], EXPR_LAM_J
    je      .Ljce_let_lam
    # Check if val is Prod.mk
    mov     edi, r13d
    call    jit_match_prod_mk
    test    eax, eax
    jnz     .Ljce_let_prod
    # General scalar LetE: eval val -> stack slot
    mov     edi, r13d
    call    jit_compile_expr
    mov     r12d, [rip + g_jit_next_slot]
    add     dword ptr [rip + g_jit_next_slot], 8
    cmp     r12d, 280
    ja      .Ljce_fail
    mov     edi, r12d
    call    jit_emit_store_slot
    mov     edi, ENV_STACK
    mov     esi, r12d
    xor     edx, edx
    call    jit_env_push
    mov     edi, r14d
    call    jit_compile_expr
    call    jit_env_pop
    sub     dword ptr [rip + g_jit_next_slot], 8
    jmp     .Ljce_done
.Ljce_let_lam:
    # Zero-cost compile-time lambda binding
    mov     edi, ENV_LAM
    mov     esi, r13d
    xor     edx, edx
    call    jit_env_push
    mov     edi, r14d
    call    jit_compile_expr
    call    jit_env_pop
    jmp     .Ljce_done
.Ljce_let_prod:
    # r8d = e0, r9d = e1
    mov     [rbp - 280], r8d
    mov     [rbp - 284], r9d
    mov     edi, r8d
    call    jit_compile_expr
    mov     r12d, [rip + g_jit_next_slot]
    add     dword ptr [rip + g_jit_next_slot], 16
    cmp     r12d, 272
    ja      .Ljce_fail
    mov     edi, r12d
    call    jit_emit_store_slot
    mov     edi, [rbp - 284]
    call    jit_compile_expr
    lea     edi, [r12d + 8]
    call    jit_emit_store_slot
    mov     edi, ENV_PAIR_STACK
    mov     esi, r12d
    lea     edx, [r12d + 8]
    call    jit_env_push
    mov     edi, r14d
    call    jit_compile_expr
    call    jit_env_pop
    sub     dword ptr [rip + g_jit_next_slot], 16
    jmp     .Ljce_done

    # --- Proj (a=struct_name, b=idx, c=inner) ---
.Ljce_chk_proj:
    cmp     r12d, EXPR_PROJ_J
    jne     .Ljce_chk_app
    mov     r13d, [r15 + rax + EXPR_ARENA_J + 8]            # idx (0 or 1)
    mov     r14d, [r15 + rax + EXPR_ARENA_J + 12]           # inner
    cmp     r13d, 1
    ja      .Ljce_fail
    # 1. Is inner a BVar bound to ENV_PAIR_REG or ENV_PAIR_STACK?
    mov     rcx, r14
    shl     rcx, 5
    cmp     dword ptr [r15 + rcx + EXPR_ARENA_J], EXPR_BVAR_J
    jne     .Ljce_proj_mk
    mov     edx, [r15 + rcx + EXPR_ARENA_J + 4]             # bvar idx
    mov     r8d, [rip + g_jit_env_len]
    cmp     edx, r8d
    jae     .Ljce_fail
    sub     r8d, 1
    sub     r8d, edx
    shl     r8, 4
    lea     r9, [rip + g_jit_env]
    mov     r10d, [r9 + r8]
    cmp     r10d, ENV_PAIR_REG
    je      .Ljce_proj_preg
    cmp     r10d, ENV_PAIR_STACK
    je      .Ljce_proj_pstack
    jmp     .Ljce_fail
.Ljce_proj_preg:
    mov     edi, [r9 + r8 + 4]
    test    r13d, r13d
    jz      .Ljce_proj_preg_go
    mov     edi, [r9 + r8 + 8]
.Ljce_proj_preg_go:
    call    jit_emit_mov_rax_reg
    jmp     .Ljce_done
.Ljce_proj_pstack:
    mov     edi, [r9 + r8 + 4]
    test    r13d, r13d
    jz      .Ljce_proj_pstack_go
    mov     edi, [r9 + r8 + 8]
.Ljce_proj_pstack_go:
    call    jit_emit_load_slot
    jmp     .Ljce_done
.Ljce_proj_mk:
    # 2. Is inner Prod.mk _ _ e0 e1?
    mov     edi, r14d
    call    jit_match_prod_mk
    test    eax, eax
    jz      .Ljce_proj_natrec
    mov     edi, r8d
    test    r13d, r13d
    jz      .Ljce_proj_mk_go
    mov     edi, r9d
.Ljce_proj_mk_go:
    call    jit_compile_expr
    jmp     .Ljce_done
.Ljce_proj_natrec:
    # 3. Is inner a pair-valued Nat.rec? Compile loop into (r13, r14), then pick idx!
    mov     edi, r14d
    mov     esi, r13d
    call    jit_compile_natrec_pair
    jmp     .Ljce_done

    # --- App ---
.Ljce_chk_app:
    cmp     r12d, EXPR_APP_J
    jne     .Ljce_fail
    mov     edi, ebx
    lea     rsi, [rbp - 272]            # 64 u32 args buffer
    mov     edx, JIT_SPINE_CAP
    call    jit_get_spine               # eax = head_expr, ecx = argc
    mov     r13d, eax                   # head_expr
    mov     r14d, ecx                   # argc

    mov     rax, r13
    shl     rax, 5
    mov     edx, [r15 + rax + EXPR_ARENA_J]

    # Check if head is Lam or BVar->ENV_LAM (beta-redex!)
    cmp     edx, EXPR_LAM_J
    je      .Ljce_app_lam
    cmp     edx, EXPR_BVAR_J
    je      .Ljce_app_bvar_lam
    cmp     edx, EXPR_CONST_J
    jne     .Ljce_fail

    # Head is Const: dispatch on NameId
    mov     r12d, [r15 + rax + EXPR_ARENA_J + 4]            # head_name

    # --- Nat.succ (1 arg) ---
    cmp     r12d, [rip + g_name_Nat_succ]
    jne     .Ljce_app_pred
    cmp     r14d, 1
    jne     .Ljce_fail
    mov     edi, [rbp - 272]
    call    jit_compile_expr
    # add rax, 1 (48 83 C0 01) + adc r11d, 0
    mov     edi, 1
    call    jit_emit_add_rax_imm32
    jmp     .Ljce_done

    # --- Nat.pred (1 arg) ---
.Ljce_app_pred:
    cmp     r12d, [rip + g_name_Nat_pred]
    jne     .Ljce_app_add
    cmp     r14d, 1
    jne     .Ljce_fail
    mov     edi, [rbp - 272]
    call    jit_compile_expr
    # test rax, rax (48 85 C0); jz +3 (74 03); dec rax (48 FF C8)
    mov     edi, 0x48
    mov     esi, 0x85
    mov     edx, 0xC0
    call    jit_emit24
    mov     edi, 0x0374
    call    jit_emit16
    mov     edi, 0x48
    mov     esi, 0xFF
    mov     edx, 0xC8
    call    jit_emit24
    jmp     .Ljce_done

    # --- Nat.add (2 args) ---
.Ljce_app_add:
    cmp     r12d, [rip + g_name_Nat_add]
    jne     .Ljce_app_sub
    cmp     r14d, 2
    jne     .Ljce_fail
    # Fast path: if arg[1] is small LitNat -> compile arg[0], emit add rax, imm32
    mov     edi, [rbp - 268]
    call    jit_is_small_nat
    test    eax, eax
    jz      .Ljce_add_gen
    mov     [rbp - 280], edx
    mov     edi, [rbp - 272]
    call    jit_compile_expr
    mov     edi, [rbp - 280]
    call    jit_emit_add_rax_imm32
    jmp     .Ljce_done
.Ljce_add_gen:
    # Fast path 2: if arg[0] is in a hardware register -> compile arg[1], emit add rax, reg!
    mov     edi, [rbp - 272]
    call    jit_is_reg_expr
    test    eax, eax
    jz      .Ljce_add_reg1
    mov     [rbp - 280], edx
    mov     edi, [rbp - 268]
    call    jit_compile_expr
    mov     edi, [rbp - 280]
    call    jit_emit_add_rax_reg
    jmp     .Ljce_done
.Ljce_add_reg1:
    # Fast path 3: if arg[1] is in a hardware register -> compile arg[0], emit add rax, reg!
    mov     edi, [rbp - 268]
    call    jit_is_reg_expr
    test    eax, eax
    jz      .Ljce_add_stack
    mov     [rbp - 280], edx
    mov     edi, [rbp - 272]
    call    jit_compile_expr
    mov     edi, [rbp - 280]
    call    jit_emit_add_rax_reg
    jmp     .Ljce_done
.Ljce_add_stack:
    mov     edi, [rbp - 272]
    call    jit_compile_expr
    mov     edi, 0x50                   # push rax
    call    jit_emit8
    mov     edi, [rbp - 268]
    call    jit_compile_expr
    mov     edi, 0x59                   # pop rcx
    call    jit_emit8
    # add rax, rcx (48 01 C8) + adc r11d, 0
    mov     edi, 0x48
    mov     esi, 0x01
    mov     edx, 0xC8
    call    jit_emit24
    call    jit_emit_ovf_check
    jmp     .Ljce_done

    # --- Nat.sub (2 args, saturating) ---
.Ljce_app_sub:
    cmp     r12d, [rip + g_name_Nat_sub]
    jne     .Ljce_app_mul
    cmp     r14d, 2
    jne     .Ljce_fail
    mov     edi, [rbp - 272]
    call    jit_compile_expr
    mov     edi, 0x50                   # push rax
    call    jit_emit8
    mov     edi, [rbp - 268]
    call    jit_compile_expr
    # mov rcx, rax (48 89 C1)
    mov     edi, 0x48
    mov     esi, 0x89
    mov     edx, 0xC1
    call    jit_emit24
    mov     edi, 0x58                   # pop rax
    call    jit_emit8
    # xor edx, edx (31 D2) BEFORE sub so CF from sub is preserved!
    mov     edi, 0xD231
    call    jit_emit16
    # sub rax, rcx (48 29 C8)
    mov     edi, 0x48
    mov     esi, 0x29
    mov     edx, 0xC8
    call    jit_emit24
    # cmovb rax, rdx (48 0F 42 C2)
    mov     edi, 0xC2420F48
    call    jit_emit32
    jmp     .Ljce_done

    # --- Nat.mul (2 args) ---
.Ljce_app_mul:
    cmp     r12d, [rip + g_name_Nat_mul]
    jne     .Ljce_app_div
    cmp     r14d, 2
    jne     .Ljce_fail
    mov     edi, [rbp - 268]
    call    jit_is_small_nat
    test    eax, eax
    jz      .Ljce_mul_gen
    mov     [rbp - 280], edx
    mov     edi, [rbp - 272]
    call    jit_compile_expr
    # imul rax, rax, imm32 (48 69 C0 <imm32>) + adc r11d, 0
    mov     edi, 0x48
    mov     esi, 0x69
    mov     edx, 0xC0
    call    jit_emit24
    mov     edi, [rbp - 280]
    call    jit_emit32
    call    jit_emit_ovf_check
    jmp     .Ljce_done
.Ljce_mul_gen:
    mov     edi, [rbp - 272]
    call    jit_compile_expr
    mov     edi, 0x50                   # push rax
    call    jit_emit8
    mov     edi, [rbp - 268]
    call    jit_compile_expr
    mov     edi, 0x59                   # pop rcx
    call    jit_emit8
    # mul rcx (48 F7 E1) + adc r11d, 0 (unsigned 64-bit overflow -> CF=1!)
    mov     edi, 0x48
    mov     esi, 0xF7
    mov     edx, 0xE1
    call    jit_emit24
    call    jit_emit_ovf_check
    jmp     .Ljce_done

    # --- Nat.div (2 args, div-by-0 -> 0) ---
.Ljce_app_div:
    cmp     r12d, [rip + g_name_Nat_div]
    jne     .Ljce_app_mod
    cmp     r14d, 2
    jne     .Ljce_fail
    mov     edi, [rbp - 272]
    call    jit_compile_expr
    mov     edi, 0x50                   # push rax
    call    jit_emit8
    mov     edi, [rbp - 268]
    call    jit_compile_expr
    # mov rcx, rax; pop rax; test rcx, rcx; jnz +4; xor eax, eax; jmp +5; xor edx, edx; div rcx
    mov     edi, 0x48
    mov     esi, 0x89
    mov     edx, 0xC1
    call    jit_emit24
    mov     edi, 0x58
    call    jit_emit8
    mov     edi, 0x48
    mov     esi, 0x85
    mov     edx, 0xC9
    call    jit_emit24
    mov     edi, 0x0475                 # jnz +4
    call    jit_emit16
    mov     edi, 0xC031                 # xor eax, eax
    call    jit_emit16
    mov     edi, 0x05EB                 # jmp +5
    call    jit_emit16
    mov     edi, 0xD231                 # xor edx, edx
    call    jit_emit16
    mov     edi, 0x48
    mov     esi, 0xF7
    mov     edx, 0xF1
    call    jit_emit24
    jmp     .Ljce_done

    # --- Nat.mod (2 args, mod-by-0 -> a) ---
.Ljce_app_mod:
    cmp     r12d, [rip + g_name_Nat_mod]
    jne     .Ljce_app_beq
    cmp     r14d, 2
    jne     .Ljce_fail
    mov     edi, [rbp - 272]
    call    jit_compile_expr
    mov     edi, 0x50
    call    jit_emit8
    mov     edi, [rbp - 268]
    call    jit_compile_expr
    mov     edi, 0x48
    mov     esi, 0x89
    mov     edx, 0xC1
    call    jit_emit24
    mov     edi, 0x58
    call    jit_emit8
    mov     edi, 0x48
    mov     esi, 0x85
    mov     edx, 0xC9
    call    jit_emit24
    mov     edi, 0x0874                 # jz +8
    call    jit_emit16
    mov     edi, 0xD231                 # xor edx, edx
    call    jit_emit16
    mov     edi, 0x48
    mov     esi, 0xF7
    mov     edx, 0xF1
    call    jit_emit24
    mov     edi, 0x48
    mov     esi, 0x89
    mov     edx, 0xD0                   # mov rax, rdx
    call    jit_emit24
    jmp     .Ljce_done

    # --- Nat.beq (2 args) ---
.Ljce_app_beq:
    cmp     r12d, [rip + g_name_Nat_beq]
    jne     .Ljce_app_ble
    cmp     r14d, 2
    jne     .Ljce_fail
    mov     edi, [rbp - 272]
    call    jit_compile_expr
    mov     edi, 0x50
    call    jit_emit8
    mov     edi, [rbp - 268]
    call    jit_compile_expr
    mov     edi, 0x59                   # pop rcx
    call    jit_emit8
    mov     edi, 0x48
    mov     esi, 0x39
    mov     edx, 0xC1                   # cmp rcx, rax
    call    jit_emit24
    mov     edi, 0x0F
    mov     esi, 0x94
    mov     edx, 0xC0                   # sete al
    call    jit_emit24
    mov     edi, 0x0F
    mov     esi, 0xB6
    mov     edx, 0xC0                   # movzx eax, al
    call    jit_emit24
    jmp     .Ljce_done

    # --- Nat.ble (2 args) ---
.Ljce_app_ble:
    cmp     r12d, [rip + g_name_Nat_ble]
    jne     .Ljce_app_boolrec
    cmp     r14d, 2
    jne     .Ljce_fail
    mov     edi, [rbp - 272]
    call    jit_compile_expr
    mov     edi, 0x50
    call    jit_emit8
    mov     edi, [rbp - 268]
    call    jit_compile_expr
    mov     edi, 0x59
    call    jit_emit8
    mov     edi, 0x48
    mov     esi, 0x39
    mov     edx, 0xC1                   # cmp rcx, rax
    call    jit_emit24
    mov     edi, 0x0F
    mov     esi, 0x96
    mov     edx, 0xC0                   # setbe al
    call    jit_emit24
    mov     edi, 0x0F
    mov     esi, 0xB6
    mov     edx, 0xC0                   # movzx eax, al
    call    jit_emit24
    jmp     .Ljce_done

    # --- Bool.rec motive f_case t_case cond (4 args) ---
.Ljce_app_boolrec:
    cmp     r12d, [rip + g_name_Bool_rec]
    jne     .Ljce_app_natrec
    cmp     r14d, 4
    jne     .Ljce_fail
    # Compile cond (arg[3])
    mov     edi, [rbp - 260]
    call    jit_compile_expr
    # test rax, rax (48 85 C0)
    mov     edi, 0x48
    mov     esi, 0x85
    mov     edx, 0xC0
    call    jit_emit24
    # jnz rel32 (0F 85 <patch1>)
    mov     edi, 0x850F
    call    jit_emit16
    mov     r12, [rip + g_jit_ptr]      # patch1 addr
    xor     edi, edi
    call    jit_emit32
    # f_case (arg[1])
    mov     edi, [rbp - 268]
    call    jit_compile_expr
    # jmp rel32 (E9 <patch2>)
    mov     edi, 0xE9
    call    jit_emit8
    mov     r13, [rip + g_jit_ptr]      # patch2 addr
    xor     edi, edi
    call    jit_emit32
    # Patch jnz -> here (t_case)
    mov     rax, [rip + g_jit_ptr]
    sub     rax, r12
    sub     rax, 4
    mov     [r12], eax
    # t_case (arg[2])
    mov     edi, [rbp - 264]
    call    jit_compile_expr
    # Patch jmp -> here (end)
    mov     rax, [rip + g_jit_ptr]
    sub     rax, r13
    sub     rax, 4
    mov     [r13], eax
    jmp     .Ljce_done

    # --- Nat.rec motive zero_case succ_case n (4 args) ---
.Ljce_app_natrec:
    cmp     r12d, [rip + g_name_Nat_rec]
    jne     .Ljce_fail
    cmp     r14d, 4
    jne     .Ljce_fail
    mov     edi, [rbp - 268]            # zero_case (arg[1])
    mov     esi, [rbp - 264]            # succ_case (arg[2])
    mov     edx, [rbp - 260]            # n_expr (arg[3])
    call    jit_compile_natrec_scalar
    jmp     .Ljce_done

    # --- App(BVar -> ENV_LAM, arg) ---
.Ljce_app_bvar_lam:
    cmp     r14d, 1
    jne     .Ljce_fail
    mov     ecx, [r15 + rax + EXPR_ARENA_J + 4]             # bvar idx
    mov     edx, [rip + g_jit_env_len]
    cmp     ecx, edx
    jae     .Ljce_fail
    sub     edx, 1
    sub     edx, ecx
    shl     rdx, 4
    lea     r8, [rip + g_jit_env]
    cmp     dword ptr [r8 + rdx], ENV_LAM
    jne     .Ljce_fail
    mov     r13d, [r8 + rdx + 4]        # lam ExprId
    # Fall through to .Ljce_app_lam

    # --- App(Lam(x, dom, body), arg) ---
.Ljce_app_lam:
    cmp     r14d, 1
    jne     .Ljce_fail
    mov     rax, r13
    shl     rax, 5
    mov     r12d, [r15 + rax + EXPR_ARENA_J + 12]           # lam.body
    # Peephole: is lam.body == Nat.add (BVar 0) (small LitNat k)?
    # If so, compile arg -> rax and emit `add rax, k` directly (zero stack spill!).
    mov     edi, r12d
    lea     rsi, [rbp - 208]            # temp small spine buf (only need 2 args)
    mov     edx, 4
    call    jit_get_spine
    cmp     ecx, 2
    jne     .Ljce_beta_gen
    mov     rcx, rax
    shl     rcx, 5
    cmp     dword ptr [r15 + rcx + EXPR_ARENA_J], EXPR_CONST_J
    jne     .Ljce_beta_gen
    mov     edx, [r15 + rcx + EXPR_ARENA_J + 4]
    cmp     edx, [rip + g_name_Nat_add]
    jne     .Ljce_beta_gen
    # Check arg0 == BVar 0
    mov     r8d, [rbp - 208]
    mov     r9, r8
    shl     r9, 5
    cmp     dword ptr [r15 + r9 + EXPR_ARENA_J], EXPR_BVAR_J
    jne     .Ljce_beta_gen
    cmp     dword ptr [r15 + r9 + EXPR_ARENA_J + 4], 0
    jne     .Ljce_beta_gen
    # Check arg1 == small LitNat
    mov     edi, [rbp - 204]
    call    jit_is_small_nat
    test    eax, eax
    jz      .Ljce_beta_gen
    # Fast-path beta-inline: compile outer arg -> rax, then add rax, k!
    mov     [rbp - 280], edx
    mov     edi, [rbp - 272]
    call    jit_compile_expr
    mov     edi, [rbp - 280]
    call    jit_emit_add_rax_imm32
    jmp     .Ljce_done

.Ljce_beta_gen:
    # General beta-redex: compile arg -> rax, spill to reusable stack slot, compile body
    mov     edi, [rbp - 272]
    call    jit_compile_expr
    mov     r13d, [rip + g_jit_next_slot]
    add     dword ptr [rip + g_jit_next_slot], 8
    cmp     r13d, 280
    ja      .Ljce_fail
    mov     edi, r13d
    call    jit_emit_store_slot
    mov     edi, ENV_STACK
    mov     esi, r13d
    xor     edx, edx
    call    jit_env_push
    mov     edi, r12d
    call    jit_compile_expr
    call    jit_env_pop
    sub     dword ptr [rip + g_jit_next_slot], 8
    jmp     .Ljce_done

.Ljce_fail:
    mov     dword ptr [rip + g_jit_err], 1
.Ljce_done:
    add     rsp, 288
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    pop     rbp
.Ljce_ret_early:
    ret

# =============================================================================
# REGISTER-ALLOCATED Nat.rec SCALAR LOOP COMPILER
# jit_compile_natrec_scalar(edi = zero_case, esi = succ_case, edx = n_expr)
# Uses: r12 = limit (n), rbx = counter (i = 0..n-1), r13 = ih_lo, r14 = ih_hi
# Automatically upgrades to exact 128-bit (r14:r13) when step is `Nat.mul ih f`!
# =============================================================================
jit_compile_natrec_scalar:
    push    rbp
    mov     rbp, rsp
    push    rbx
    push    r12
    push    r13
    push    r14
    sub     rsp, 32

    mov     [rbp - 40], edi             # zero_case
    mov     [rbp - 44], esi             # succ_case
    mov     [rbp - 48], edx             # n_expr

    # Expect succ_case = Lam(n, _, Lam(ih, _, step_body))
    mov     rax, rsi
    shl     rax, 5
    cmp     dword ptr [r15 + rax + EXPR_ARENA_J], EXPR_LAM_J
    jne     .Lnrs_fail
    mov     ecx, [r15 + rax + EXPR_ARENA_J + 12]
    mov     rax, rcx
    shl     rax, 5
    cmp     dword ptr [r15 + rax + EXPR_ARENA_J], EXPR_LAM_J
    jne     .Lnrs_fail
    mov     r12d, [r15 + rax + EXPR_ARENA_J + 12]   # r12d = step_body

    # Compile n_expr -> rax; mov r12, rax (49 89 C4)
    mov     edi, [rbp - 48]
    call    jit_compile_expr
    mov     edi, 0x49
    mov     esi, 0x89
    mov     edx, 0xC4
    call    jit_emit24

    # Compile zero_case -> rax; mov r13, rax (49 89 C5)
    mov     edi, [rbp - 40]
    call    jit_compile_expr
    mov     edi, 0x49
    mov     esi, 0x89
    mov     edx, 0xC5
    call    jit_emit24

    # Check if step_body matches `Nat.mul (BVar 0) factor` -> 128-bit mul loop!
    mov     edi, r12d
    call    jit_match_mul_ih
    test    eax, eax
    jnz     .Lnrs_mul128

    # --- Standard 64-bit scalar loop ---
    # xor ebx, ebx (31 DB)
    mov     edi, 0xDB31
    call    jit_emit16
    # cmp rbx, r12 (4C 39 E3)
    mov     edi, 0x4C
    mov     esi, 0x39
    mov     edx, 0xE3
    call    jit_emit24
    # jae rel32 (0F 83 <patch_done>)
    mov     edi, 0x830F
    call    jit_emit16
    mov     rbx, [rip + g_jit_ptr]      # patch_done
    xor     edi, edi
    call    jit_emit32

    mov     r13, [rip + g_jit_ptr]      # loop_top
    # Bind bvar 1 -> rbx (reg 0), bvar 0 -> r13 (reg 2)
    mov     edi, ENV_REG
    xor     esi, esi                    # 0 = rbx
    xor     edx, edx
    call    jit_env_push
    mov     edi, ENV_REG
    mov     esi, 2                      # 2 = r13
    xor     edx, edx
    call    jit_env_push

    mov     edi, r12d
    call    jit_compile_expr

    call    jit_env_pop
    call    jit_env_pop

    # mov r13, rax (49 89 C5)
    mov     edi, 0x49
    mov     esi, 0x89
    mov     edx, 0xC5
    call    jit_emit24
    # inc rbx (48 FF C3)
    mov     edi, 0x48
    mov     esi, 0xFF
    mov     edx, 0xC3
    call    jit_emit24
    # cmp rbx, r12 (4C 39 E3)
    mov     edi, 0x4C
    mov     esi, 0x39
    mov     edx, 0xE3
    call    jit_emit24
    # jb loop_top (0F 82 <rel32>)
    mov     edi, 0x820F
    call    jit_emit16
    mov     rax, r13
    sub     rax, [rip + g_jit_ptr]
    sub     rax, 4
    mov     edi, eax
    call    jit_emit32

    # Patch jae -> done
    mov     rax, [rip + g_jit_ptr]
    sub     rax, rbx
    sub     rax, 4
    mov     [rbx], eax
    # mov rax, r13 (4C 89 E8)
    mov     edi, 0x4C
    mov     esi, 0x89
    mov     edx, 0xE8
    call    jit_emit24
    jmp     .Lnrs_done

.Lnrs_mul128:
    # edx = factor_expr
    mov     r14d, edx
    mov     dword ptr [rip + g_jit_ret_u128], 1
    # xor r14d, r14d (45 31 F6) — acc_hi = 0
    mov     edi, 0x45
    mov     esi, 0x31
    mov     edx, 0xF6
    call    jit_emit24
    # xor ebx, ebx (31 DB)
    mov     edi, 0xDB31
    call    jit_emit16
    # cmp rbx, r12 (4C 39 E3)
    mov     edi, 0x4C
    mov     esi, 0x39
    mov     edx, 0xE3
    call    jit_emit24
    # jae rel32 (0F 83 <patch_done>)
    mov     edi, 0x830F
    call    jit_emit16
    mov     rbx, [rip + g_jit_ptr]
    xor     edi, edi
    call    jit_emit32

    mov     r13, [rip + g_jit_ptr]      # loop_top
    # Bind bvar 1 -> rbx, bvar 0 -> r13
    mov     edi, ENV_REG
    xor     esi, esi
    xor     edx, edx
    call    jit_env_push
    mov     edi, ENV_REG
    mov     esi, 2
    xor     edx, edx
    call    jit_env_push

    mov     edi, r14d                   # compile factor_expr -> rax
    call    jit_compile_expr

    call    jit_env_pop
    call    jit_env_pop

    # mov rcx, rax (48 89 C1)
    mov     edi, 0x48
    mov     esi, 0x89
    mov     edx, 0xC1
    call    jit_emit24
    # mov rax, r13 (4C 89 E8)
    mov     edi, 0x4C
    mov     esi, 0x89
    mov     edx, 0xE8
    call    jit_emit24
    # imul r14, rcx (4C 0F AF F1) + adc r11d, 0
    mov     edi, 0xF1AF0F4C
    call    jit_emit32
    call    jit_emit_ovf_check
    # mul rcx (48 F7 E1) -> rdx:rax = acc_lo * factor
    mov     edi, 0x48
    mov     esi, 0xF7
    mov     edx, 0xE1
    call    jit_emit24
    # mov r13, rax (49 89 C5)
    mov     edi, 0x49
    mov     esi, 0x89
    mov     edx, 0xC5
    call    jit_emit24
    # add r14, rdx (49 01 D6) + adc r11d, 0
    mov     edi, 0x49
    mov     esi, 0x01
    mov     edx, 0xD6
    call    jit_emit24
    call    jit_emit_ovf_check
    # inc rbx (48 FF C3)
    mov     edi, 0x48
    mov     esi, 0xFF
    mov     edx, 0xC3
    call    jit_emit24
    # cmp rbx, r12 (4C 39 E3)
    mov     edi, 0x4C
    mov     esi, 0x39
    mov     edx, 0xE3
    call    jit_emit24
    # jb loop_top (0F 82 <rel32>)
    mov     edi, 0x820F
    call    jit_emit16
    mov     rax, r13
    sub     rax, [rip + g_jit_ptr]
    sub     rax, 4
    mov     edi, eax
    call    jit_emit32

    # Patch jae -> done
    mov     rax, [rip + g_jit_ptr]
    sub     rax, rbx
    sub     rax, 4
    mov     [rbx], eax
    # mov rax, r13 (4C 89 E8); mov rdx, r14 (4C 89 F2)
    mov     edi, 0x4C
    mov     esi, 0x89
    mov     edx, 0xE8
    call    jit_emit24
    mov     edi, 0x4C
    mov     esi, 0x89
    mov     edx, 0xF2
    call    jit_emit24
    jmp     .Lnrs_done

.Lnrs_fail:
    mov     dword ptr [rip + g_jit_err], 1
.Lnrs_done:
    add     rsp, 32
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    pop     rbp
    ret

# =============================================================================
# UNBOXED PAIR-VALUED Nat.rec LOOP COMPILER (e.g., Fibonacci via Prod)
# jit_compile_natrec_pair(edi = natrec_expr, esi = proj_idx (0 or 1))
# Unboxes Prod (a, b) into pure hardware registers (r13, r14) — ZERO heap alloc!
# =============================================================================
jit_compile_natrec_pair:
    push    rbp
    mov     rbp, rsp
    push    rbx
    push    r12
    push    r13
    push    r14
    sub     rsp, 64                     # [rbp-64..-32]: args_buf (8 u32s), locals

    mov     [rbp - 72], esi             # proj_idx
    lea     rsi, [rbp - 64]
    mov     edx, 8
    call    jit_get_spine               # eax = head, ecx = argc
    cmp     ecx, 4
    jne     .Lnrp_fail
    mov     rcx, rax
    shl     rcx, 5
    cmp     dword ptr [r15 + rcx + EXPR_ARENA_J], EXPR_CONST_J
    jne     .Lnrp_fail
    mov     edx, [r15 + rcx + EXPR_ARENA_J + 4]
    cmp     edx, [rip + g_name_Nat_rec]
    jne     .Lnrp_fail

    # Match zero_case (arg[1]) == Prod.mk _ _ a0 b0
    mov     edi, [rbp - 60]
    call    jit_match_prod_mk
    test    eax, eax
    jz      .Lnrp_fail
    mov     [rbp - 76], r8d             # a0
    mov     [rbp - 80], r9d             # b0

    # Match succ_case (arg[2]) == Lam(_, Lam(_, Prod.mk _ _ e0 e1))
    mov     eax, [rbp - 56]
    shl     rax, 5
    cmp     dword ptr [r15 + rax + EXPR_ARENA_J], EXPR_LAM_J
    jne     .Lnrp_fail
    mov     ecx, [r15 + rax + EXPR_ARENA_J + 12]
    mov     rax, rcx
    shl     rax, 5
    cmp     dword ptr [r15 + rax + EXPR_ARENA_J], EXPR_LAM_J
    jne     .Lnrp_fail
    mov     edi, [r15 + rax + EXPR_ARENA_J + 12]
    call    jit_match_prod_mk
    test    eax, eax
    jz      .Lnrp_fail
    mov     [rbp - 84], r8d             # e0
    mov     [rbp - 88], r9d             # e1

    # Compile n (arg[3]) -> r12
    mov     edi, [rbp - 52]
    call    jit_compile_expr
    mov     edi, 0x49
    mov     esi, 0x89
    mov     edx, 0xC4                   # mov r12, rax
    call    jit_emit24

    # Compile a0 -> r13, b0 -> r14
    mov     edi, [rbp - 76]
    call    jit_compile_expr
    mov     edi, 0x49
    mov     esi, 0x89
    mov     edx, 0xC5                   # mov r13, rax
    call    jit_emit24
    mov     edi, [rbp - 80]
    call    jit_compile_expr
    mov     edi, 0x49
    mov     esi, 0x89
    mov     edx, 0xC6                   # mov r14, rax
    call    jit_emit24

    # xor ebx, ebx; cmp rbx, r12; jae done
    mov     edi, 0xDB31
    call    jit_emit16
    mov     edi, 0x4C
    mov     esi, 0x39
    mov     edx, 0xE3
    call    jit_emit24
    mov     edi, 0x830F
    call    jit_emit16
    mov     rbx, [rip + g_jit_ptr]      # patch_done
    xor     edi, edi
    call    jit_emit32

    mov     r13, [rip + g_jit_ptr]      # loop_top
    # Push bvar 1 = rbx (reg 0), bvar 0 = ENV_PAIR_REG(r13=2, r14=3)
    mov     edi, ENV_REG
    xor     esi, esi
    xor     edx, edx
    call    jit_env_push
    mov     edi, ENV_PAIR_REG
    mov     esi, 2
    mov     edx, 3
    call    jit_env_push

    # Compile e0 -> push rax; compile e1 -> mov r14, rax; pop r13
    mov     edi, [rbp - 84]
    call    jit_compile_expr
    mov     edi, 0x50                   # push rax
    call    jit_emit8
    mov     edi, [rbp - 88]
    call    jit_compile_expr
    mov     edi, 0x49
    mov     esi, 0x89
    mov     edx, 0xC6                   # mov r14, rax
    call    jit_emit24
    mov     edi, 0x5D41                 # pop r13 (41 5D)
    call    jit_emit16

    call    jit_env_pop
    call    jit_env_pop

    # inc rbx; cmp rbx, r12; jb loop_top
    mov     edi, 0x48
    mov     esi, 0xFF
    mov     edx, 0xC3
    call    jit_emit24
    mov     edi, 0x4C
    mov     esi, 0x39
    mov     edx, 0xE3
    call    jit_emit24
    mov     edi, 0x820F
    call    jit_emit16
    mov     rax, r13
    sub     rax, [rip + g_jit_ptr]
    sub     rax, 4
    mov     edi, eax
    call    jit_emit32

    # Patch jae -> done
    mov     rax, [rip + g_jit_ptr]
    sub     rax, rbx
    sub     rax, 4
    mov     [rbx], eax

    # Select proj_idx: 0 -> mov rax, r13; 1 -> mov rax, r14
    mov     edi, 2
    cmp     dword ptr [rbp - 72], 0
    je      .Lnrp_pick
    mov     edi, 3
.Lnrp_pick:
    call    jit_emit_mov_rax_reg
    jmp     .Lnrp_done

.Lnrp_fail:
    mov     dword ptr [rip + g_jit_err], 1
.Lnrp_done:
    add     rsp, 64
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    pop     rbp
    ret

# =============================================================================
# PUBLIC JIT API (Internal + C-ABI safe)
# =============================================================================

# jit_init() -> rax (code buffer base ptr, or 0 on mmap failure)
.globl jit_init
jit_init:
    mov     rax, [rip + g_jit_buf]
    test    rax, rax
    jnz     .Lji_already
    mov     eax, SYS_MMAP_J
    xor     edi, edi
    mov     esi, JIT_BUF_SIZE
    mov     edx, PROT_RWX
    mov     r10d, MAP_PRIV_ANON
    mov     r8, -1
    xor     r9d, r9d
    syscall
    cmp     rax, -4095
    jae     .Lji_fail
    mov     [rip + g_jit_buf], rax
    mov     [rip + g_jit_ptr], rax
    lea     rcx, [rax + JIT_BUF_SIZE]
    mov     [rip + g_jit_end], rcx
.Lji_already:
    ret
.Lji_fail:
    xor     eax, eax
    ret

# jit_reset()
.globl jit_reset
jit_reset:
    mov     rax, [rip + g_jit_buf]
    mov     [rip + g_jit_ptr], rax
    ret

# jit_code_size() -> eax
.globl jit_code_size
jit_code_size:
    mov     eax, [rip + g_jit_last_size]
    ret

# jit_compile(edi = expr_id) -> rax (executable function pointer, or 0 on error)
.globl jit_compile
jit_compile:
    push    rbx
    push    r12
    push    r15
    mov     r15, [rip + g_arena_base]
    mov     ebx, edi

    # Ensure JIT buffer & cached names are initialized
    cmp     qword ptr [rip + g_jit_buf], 0
    jne     .Ljc_buf_ok
    call    jit_init
    test    rax, rax
    jz      .Ljc_fail
.Ljc_buf_ok:
    call    jit_ensure_names

    # Align g_jit_ptr to 16 bytes
    mov     rax, [rip + g_jit_ptr]
    add     rax, 15
    and     rax, -16
    mov     [rip + g_jit_ptr], rax
    mov     r12, rax                    # r12 = fn_start
    mov     [rip + g_jit_last_start], rax

    # Reset per-function compiler state
    mov     dword ptr [rip + g_jit_err], 0
    mov     dword ptr [rip + g_jit_ret_u128], 0
    mov     dword ptr [rip + g_jit_env_len], 0
    mov     dword ptr [rip + g_jit_next_slot], 40

    # Emit prologue:
    # push rbp (55); mov rbp, rsp (48 89 E5); push rbx (53);
    # push r12 (41 54); push r13 (41 55); push r14 (41 56);
    # sub rsp, 256 (48 81 EC 00 01 00 00)
    mov     edi, 0xE5894855             # 55 48 89 E5
    call    jit_emit32
    mov     edi, 0x53                   # push rbx
    call    jit_emit8
    mov     edi, 0x5441                 # 41 54
    call    jit_emit16
    mov     edi, 0x5541                 # 41 55
    call    jit_emit16
    mov     edi, 0x5641                 # 41 56
    call    jit_emit16
    mov     edi, 0x48
    mov     esi, 0x81
    mov     edx, 0xEC
    call    jit_emit24
    mov     edi, 256
    call    jit_emit32
    # xor r11d, r11d (45 31 DB) — clear branchless overflow latch
    mov     edi, 0x45
    mov     esi, 0x31
    mov     edx, 0xDB
    call    jit_emit24

    # Compile root expression
    mov     edi, ebx
    call    jit_compile_expr
    cmp     dword ptr [rip + g_jit_err], 0
    jne     .Ljc_fail_rewind

    # Emit epilogue:
    # if (!g_jit_ret_u128): xor edx, edx (31 D2)
    cmp     dword ptr [rip + g_jit_ret_u128], 0
    jne     .Ljc_ep_u128
    mov     edi, 0xD231
    call    jit_emit16
.Ljc_ep_u128:
    # add rsp, 256 (48 81 C4 00 01 00 00)
    mov     edi, 0x48
    mov     esi, 0x81
    mov     edx, 0xC4
    call    jit_emit24
    mov     edi, 256
    call    jit_emit32
    # pop r14 (41 5E); pop r13 (41 5D); pop r12 (41 5C); pop rbx (5B); pop rbp (5D); ret (C3)
    mov     edi, 0x5E41
    call    jit_emit16
    mov     edi, 0x5D41
    call    jit_emit16
    mov     edi, 0x5C41
    call    jit_emit16
    mov     edi, 0x5D5B
    call    jit_emit16
    mov     edi, 0xC3
    call    jit_emit8

    cmp     dword ptr [rip + g_jit_err], 0
    jne     .Ljc_fail_rewind

    mov     rax, [rip + g_jit_ptr]
    sub     rax, r12
    mov     [rip + g_jit_last_size], eax
    mov     rax, r12
    pop     r15
    pop     r12
    pop     rbx
    ret

.Ljc_fail_rewind:
    mov     [rip + g_jit_ptr], r12
.Ljc_fail:
    xor     eax, eax
    pop     r15
    pop     r12
    pop     rbx
    ret

# jit_run_code(rdi = code_ptr, rsi = out_hi_ptr) -> rax (lo64)
.globl jit_run_code
jit_run_code:
    push    rbx
    push    r12
    mov     rbx, rdi
    mov     r12, rsi
    call    rbx                         # returns rdx:rax
    test    r12, r12
    jz      .Ljrc_ret
    mov     [r12], rdx
.Ljrc_ret:
    pop     r12
    pop     rbx
    ret

# jit_compile_and_run(edi = expr_id) -> eax (quoted LitNat ExprId, or 0 on unsupported)
.globl jit_compile_and_run
jit_compile_and_run:
    push    rbx
    push    r12
    push    r13
    push    r15
    sub     rsp, 8                      # align stack to 16B
    mov     r15, [rip + g_arena_base]

    call    jit_compile
    test    rax, rax
    jz      .Ljcar_fail

    mov     rbx, rax
    call    rbx                         # native execution! returns u128 in rdx:rax, r11d=ovf
    test    r11d, r11d
    jnz     .Ljcar_fail                 # overflow detected -> safe fallback to $whnf!
    mov     r12, rax                    # lo64
    mov     r13, rdx                    # hi64

    test    r13, r13
    jnz     .Ljcar_big
    mov     rdi, r12
    call    u64_to_lit_nat
    jmp     .Ljcar_done

.Ljcar_big:
    # Quote 128-bit (r13:r12) via expr_mk_lit_nat_big(aux_limbs, 4)
    mov     edi, 4
    call    aux_alloc
    mov     ebx, eax
    mov     [r15 + rbx], r12d
    shr     r12, 32
    mov     [r15 + rbx + 4], r12d
    mov     [r15 + rbx + 8], r13d
    shr     r13, 32
    mov     [r15 + rbx + 12], r13d
    mov     edi, ebx
    mov     esi, 4
    call    expr_mk_lit_nat_big
    jmp     .Ljcar_done

.Ljcar_fail:
    xor     eax, eax
.Ljcar_done:
    add     rsp, 8
    pop     r15
    pop     r13
    pop     r12
    pop     rbx
    ret

# =============================================================================
# LIVE KERNEL WHNF JIT HOOKS (100% SOUND, ZERO-LIBC, SAFE FALLBACK TO $whnf)
# =============================================================================

# Helper: jit_check_nat_lit_range(edi=e, esi=min_n) -> eax (1 if closed u64 LitNat in [min_n, 10M], else 0)
jit_check_nat_lit_range:
    mov     r8d, edi
    shl     r8, 5
    cmp     dword ptr [r15 + r8 + EXPR_ARENA_J], EXPR_LIT_NAT_J
    jne     .Ljcnr_no
    cmp     dword ptr [r15 + r8 + EXPR_ARENA_J + 12], 0     # inline u64?
    jne     .Ljcnr_no
    cmp     dword ptr [r15 + r8 + EXPR_ARENA_J + 8], 0      # hi32 == 0?
    jne     .Ljcnr_no
    mov     eax, [r15 + r8 + EXPR_ARENA_J + 4]              # lo32
    cmp     eax, esi
    jb      .Ljcnr_no
    cmp     eax, 10000000
    ja      .Ljcnr_no
    mov     eax, 1
    ret
.Ljcnr_no:
    xor     eax, eax
    ret

# Helper: jit_is_closed(edi=e) -> eax (1 if loose_bvar_range==0 and has_fvar==0)
jit_is_closed:
    mov     r8d, edi
    shl     r8, 5
    cmp     dword ptr [r15 + r8 + EXPR_ARENA_J + 24], 0
    jne     .Ljic_no
    test    dword ptr [r15 + r8 + EXPR_ARENA_J + 28], 1
    jnz     .Ljic_no
    mov     eax, 1
    ret
.Ljic_no:
    xor     eax, eax
    ret

# Helper: jit_run_live(edi=expr_id) -> eax (LitNat ExprId or 0)
# Recycles 4 MiB JIT buffer if low on headroom, runs jit_compile_and_run, updates stats.
jit_run_live:
    push    rbx
    mov     ebx, edi
    mov     rax, [rip + g_jit_buf]
    test    rax, rax
    jz      .Ljrl_go
    mov     rcx, [rip + g_jit_end]
    sub     rcx, [rip + g_jit_ptr]
    cmp     rcx, 65536
    jae     .Ljrl_go
    call    jit_reset
.Ljrl_go:
    mov     edi, ebx
    call    jit_compile_and_run
    test    eax, eax
    jz      .Ljrl_done
    inc     dword ptr [rip + g_jit_hits]
    mov     ecx, [rip + g_jit_last_size]
    add     [rip + g_jit_bytes], ecx
.Ljrl_done:
    pop     rbx
    ret

# jit_try_natrec(edi=head_const, esi=motive, edx=zero_case, ecx=succ_case, r8d=major) -> eax (LitNat or 0)
# Triggered from whnf .Lw_recursor when head is Nat.rec and nargs == 4.
.globl jit_try_natrec
jit_try_natrec:
    cmp     dword ptr [rip + g_jit_disabled], 0
    jne     .Ljtn_no0
    push    rbx
    push    r12
    push    r13
    push    r14
    push    rbp
    mov     r12d, edi                   # head_const
    mov     r13d, esi                   # motive
    mov     r14d, edx                   # zero_case
    mov     ebp, ecx                    # succ_case
    mov     ebx, r8d                    # major

    # 1. major must be LitNat in [16, 10_000_000]
    mov     edi, ebx
    mov     esi, 16
    call    jit_check_nat_lit_range
    test    eax, eax
    jz      .Ljtn_fail

    # 2. motive must be Lam(_, _, Const(g_name_Nat, lvls_len=0)) -> guarantees Nat return type!
    mov     r8, r13
    shl     r8, 5
    cmp     dword ptr [r15 + r8 + EXPR_ARENA_J], EXPR_LAM_J
    jne     .Ljtn_fail
    mov     eax, [r15 + r8 + EXPR_ARENA_J + 12]             # motive.body
    mov     r9, rax
    shl     r9, 5
    cmp     dword ptr [r15 + r9 + EXPR_ARENA_J], EXPR_CONST_J
    jne     .Ljtn_fail
    mov     ecx, [r15 + r9 + EXPR_ARENA_J + 4]
    cmp     ecx, [rip + g_name_Nat]
    jne     .Ljtn_fail

    # 3. zero_case and succ_case must be closed
    mov     edi, r14d
    call    jit_is_closed
    test    eax, eax
    jz      .Ljtn_fail
    mov     edi, ebp
    call    jit_is_closed
    test    eax, eax
    jz      .Ljtn_fail

    # 4. Build rec_e = (((head motive) zero_case) succ_case) major and JIT-run!
    mov     edi, r12d
    mov     esi, r13d
    call    expr_mk_app
    mov     edi, eax
    mov     esi, r14d
    call    expr_mk_app
    mov     edi, eax
    mov     esi, ebp
    call    expr_mk_app
    mov     edi, eax
    mov     esi, ebx
    call    expr_mk_app
    mov     edi, eax
    call    jit_run_live
    pop     rbp
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    ret
.Ljtn_fail:
    xor     eax, eax
    pop     rbp
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    ret
.Ljtn_no0:
    xor     eax, eax
    ret

# jit_try_proj(edi=sname, esi=idx, edx=struct_e) -> eax (LitNat or 0)
# Triggered from whnf .Lw_proj for Prod.fst/snd of a hot pair-valued Nat.rec (e.g. fibPair n)!
.globl jit_try_proj
jit_try_proj:
    cmp     dword ptr [rip + g_jit_disabled], 0
    jne     .Ljtp_no0
    cmp     esi, 1
    ja      .Ljtp_no0
    push    rbx
    push    r12
    push    r13
    push    r14
    push    rbp
    sub     rsp, 32                     # [rsp..rsp+15] = 4 args for Nat.rec
    mov     r12d, edi                   # sname
    mov     r13d, esi                   # idx
    mov     ebx, edx                    # struct_e

    call    jit_ensure_names
    cmp     r12d, [rip + g_name_Prod]
    jne     .Ljtp_fail
    mov     edi, ebx
    call    jit_is_closed
    test    eax, eax
    jz      .Ljtp_fail

    # Optional 1-step delta+beta if struct_e is App(Const(def, []), LitNat)
    mov     r8, rbx
    shl     r8, 5
    cmp     dword ptr [r15 + r8 + EXPR_ARENA_J], EXPR_APP_J
    jne     .Ljtp_fail
    mov     r14d, [r15 + r8 + EXPR_ARENA_J + 4]             # fn
    mov     ebp, [r15 + r8 + EXPR_ARENA_J + 8]              # arg
    mov     r9, r14
    shl     r9, 5
    cmp     dword ptr [r15 + r9 + EXPR_ARENA_J], EXPR_CONST_J
    jne     .Ljtp_chk_rec
    cmp     dword ptr [r15 + r9 + EXPR_ARENA_J + 12], 0
    jne     .Ljtp_chk_rec
    mov     edi, ebp
    mov     esi, 8
    call    jit_check_nat_lit_range
    test    eax, eax
    jz      .Ljtp_chk_rec
    mov     r9, r14
    shl     r9, 5
    mov     edi, [r15 + r9 + EXPR_ARENA_J + 4]              # def_name
    call    env_find
    test    eax, eax
    jz      .Ljtp_chk_rec
    mov     r10, rax
    shl     r10, 6
    cmp     dword ptr [r15 + r10 + DECL_ARENA_J], 2         # DECL_DEF
    jne     .Ljtp_chk_rec
    mov     eax, [r15 + r10 + DECL_ARENA_J + 20]            # value
    test    eax, eax
    jz      .Ljtp_chk_rec
    mov     r11, rax
    shl     r11, 5
    cmp     dword ptr [r15 + r11 + EXPR_ARENA_J], EXPR_LAM_J
    jne     .Ljtp_chk_rec
    mov     edi, [r15 + r11 + EXPR_ARENA_J + 12]            # lam.body
    mov     esi, ebp
    call    expr_instantiate1
    mov     ebx, eax

.Ljtp_chk_rec:
    # Check struct_e is Nat.rec motive z s n (4 args)
    mov     edi, ebx
    mov     rsi, rsp
    mov     edx, 4
    call    jit_get_spine               # eax = head, ecx = argc
    cmp     ecx, 4
    jne     .Ljtp_fail
    mov     r8, rax
    shl     r8, 5
    cmp     dword ptr [r15 + r8 + EXPR_ARENA_J], EXPR_CONST_J
    jne     .Ljtp_fail
    mov     ecx, [r15 + r8 + EXPR_ARENA_J + 4]
    cmp     ecx, [rip + g_name_Nat_rec]
    jne     .Ljtp_fail

    # Check n (args[3]) is LitNat in [8, 10_000_000]
    mov     edi, [rsp + 12]
    mov     esi, 8
    call    jit_check_nat_lit_range
    test    eax, eax
    jz      .Ljtp_fail

    # Check motive (args[0]) is Lam(_, _, App(App(Const(Prod), Const(Nat)), Const(Nat)))
    mov     eax, [rsp]
    mov     r8, rax
    shl     r8, 5
    cmp     dword ptr [r15 + r8 + EXPR_ARENA_J], EXPR_LAM_J
    jne     .Ljtp_fail
    mov     eax, [r15 + r8 + EXPR_ARENA_J + 12]             # motive.body
    mov     r8, rax
    shl     r8, 5
    cmp     dword ptr [r15 + r8 + EXPR_ARENA_J], EXPR_APP_J
    jne     .Ljtp_fail
    # arg2 of Prod must be Const(Nat)
    mov     ecx, [r15 + r8 + EXPR_ARENA_J + 8]
    mov     r9, rcx
    shl     r9, 5
    cmp     dword ptr [r15 + r9 + EXPR_ARENA_J], EXPR_CONST_J
    jne     .Ljtp_fail
    mov     edx, [r15 + r9 + EXPR_ARENA_J + 4]
    cmp     edx, [rip + g_name_Nat]
    jne     .Ljtp_fail
    # fn must be App(Const(Prod), Const(Nat))
    mov     eax, [r15 + r8 + EXPR_ARENA_J + 4]
    mov     r8, rax
    shl     r8, 5
    cmp     dword ptr [r15 + r8 + EXPR_ARENA_J], EXPR_APP_J
    jne     .Ljtp_fail
    mov     ecx, [r15 + r8 + EXPR_ARENA_J + 8]
    mov     r9, rcx
    shl     r9, 5
    cmp     dword ptr [r15 + r9 + EXPR_ARENA_J], EXPR_CONST_J
    jne     .Ljtp_fail
    mov     edx, [r15 + r9 + EXPR_ARENA_J + 4]
    cmp     edx, [rip + g_name_Nat]
    jne     .Ljtp_fail
    mov     eax, [r15 + r8 + EXPR_ARENA_J + 4]
    mov     r8, rax
    shl     r8, 5
    cmp     dword ptr [r15 + r8 + EXPR_ARENA_J], EXPR_CONST_J
    jne     .Ljtp_fail
    mov     edx, [r15 + r8 + EXPR_ARENA_J + 4]
    cmp     edx, [rip + g_name_Prod]
    jne     .Ljtp_fail

    # Build Proj(Prod, idx, struct_e) and JIT-run!
    mov     edi, r12d
    mov     esi, r13d
    mov     edx, ebx
    call    expr_mk_proj
    mov     edi, eax
    call    jit_run_live
    add     rsp, 32
    pop     rbp
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    ret
.Ljtp_fail:
    xor     eax, eax
    add     rsp, 32
    pop     rbp
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    ret
.Ljtp_no0:
    xor     eax, eax
    ret

# jit_try_beta(edi=lam_e, esi=arg_e) -> eax (LitNat or 0)
# Triggered from whnf .Lw_lam for deep closed Nat-valued beta chains (depth >= 8).
.globl jit_try_beta
jit_try_beta:
    cmp     dword ptr [rip + g_jit_disabled], 0
    jne     .Ljtb_no0
    # Quick filter: lam_e must be closed, arg_e must be closed App(Lam, _)
    mov     r8d, edi
    shl     r8, 5
    cmp     dword ptr [r15 + r8 + EXPR_ARENA_J + 24], 0
    jne     .Ljtb_no0
    test    dword ptr [r15 + r8 + EXPR_ARENA_J + 28], 1
    jnz     .Ljtb_no0
    # Check lam.dom == Const(g_name_Nat)
    mov     eax, [r15 + r8 + EXPR_ARENA_J + 8]
    mov     r9, rax
    shl     r9, 5
    cmp     dword ptr [r15 + r9 + EXPR_ARENA_J], EXPR_CONST_J
    jne     .Ljtb_no0
    mov     ecx, [r15 + r9 + EXPR_ARENA_J + 4]
    cmp     ecx, [rip + g_name_Nat]
    jne     .Ljtb_no0
    # Check depth >= 8 of nested App(Lam, ...) in arg_e
    mov     ecx, esi
    xor     edx, edx
.Ljtb_depth:
    mov     r9, rcx
    shl     r9, 5
    cmp     dword ptr [r15 + r9 + EXPR_ARENA_J], EXPR_APP_J
    jne     .Ljtb_no0
    mov     eax, [r15 + r9 + EXPR_ARENA_J + 4]
    mov     r10, rax
    shl     r10, 5
    cmp     dword ptr [r15 + r10 + EXPR_ARENA_J], EXPR_LAM_J
    jne     .Ljtb_no0
    mov     ecx, [r15 + r9 + EXPR_ARENA_J + 8]
    inc     edx
    cmp     edx, 8
    jb      .Ljtb_depth
    # Also check arg_e is closed
    mov     r9d, esi
    shl     r9, 5
    cmp     dword ptr [r15 + r9 + EXPR_ARENA_J + 24], 0
    jne     .Ljtb_no0
    test    dword ptr [r15 + r9 + EXPR_ARENA_J + 28], 1
    jnz     .Ljtb_no0
    # Build App(lam_e, arg_e) and JIT-run!
    push    rbx
    call    expr_mk_app
    mov     edi, eax
    call    jit_run_live
    pop     rbx
    ret
.Ljtb_no0:
    xor     eax, eax
    ret

# =============================================================================
# NATIVE TIMING BENCHMARK HELPERS (clock_gettime CLOCK_MONOTONIC)
# =============================================================================

# jit_bench_compile(edi = expr_id, esi = iters, rdx = out_ns_ptr) -> rax (last code_ptr)
.globl jit_bench_compile
jit_bench_compile:
    push    rbx
    push    r12
    push    r13
    push    r14
    push    r15
    sub     rsp, 48                     # [rsp]=ts0, [rsp+16]=ts1, [rsp+32]=out_ns_ptr

    mov     r12d, edi                   # expr_id
    mov     r13d, esi                   # iters
    mov     [rsp + 32], rdx             # out_ns_ptr
    xor     r14d, r14d                  # last code_ptr

    mov     eax, SYS_CLOCK_GETTIME_J
    mov     edi, CLOCK_MONOTONIC_J
    mov     rsi, rsp
    syscall

.Ljbc_loop:
    test    r13d, r13d
    jz      .Ljbc_done
    call    jit_reset
    mov     edi, r12d
    call    jit_compile
    mov     r14, rax
    dec     r13d
    jmp     .Ljbc_loop
.Ljbc_done:
    mov     eax, SYS_CLOCK_GETTIME_J
    mov     edi, CLOCK_MONOTONIC_J
    lea     rsi, [rsp + 16]
    syscall

    mov     rax, [rsp + 16]
    sub     rax, [rsp]
    imul    rax, rax, 1000000000
    add     rax, [rsp + 24]
    sub     rax, [rsp + 8]
    mov     rcx, [rsp + 32]
    test    rcx, rcx
    jz      .Ljbc_ret
    mov     [rcx], rax
.Ljbc_ret:
    mov     rax, r14
    add     rsp, 48
    pop     r15
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    ret

# jit_bench_run(rdi = code_ptr, rsi = iters, rdx = out_ns_ptr, rcx = out_hi_ptr) -> rax (lo64)
.globl jit_bench_run
jit_bench_run:
    push    rbx
    push    r12
    push    r13
    push    r14
    push    r15
    sub     rsp, 48                     # [rsp]=ts0, [rsp+16]=ts1, [rsp+32]=out_ns, [rsp+40]=out_hi

    mov     rbx, rdi                    # code_ptr
    mov     r12, rsi                    # iters
    mov     [rsp + 32], rdx
    mov     [rsp + 40], rcx
    xor     r13d, r13d
    xor     r14d, r14d

    mov     eax, SYS_CLOCK_GETTIME_J
    mov     edi, CLOCK_MONOTONIC_J
    mov     rsi, rsp
    syscall

.Ljbr_loop:
    test    r12, r12
    jz      .Ljbr_done
    call    rbx
    mov     r13, rax
    mov     r14, rdx
    dec     r12
    jmp     .Ljbr_loop
.Ljbr_done:
    mov     eax, SYS_CLOCK_GETTIME_J
    mov     edi, CLOCK_MONOTONIC_J
    lea     rsi, [rsp + 16]
    syscall

    mov     rax, [rsp + 16]
    sub     rax, [rsp]
    imul    rax, rax, 1000000000
    add     rax, [rsp + 24]
    sub     rax, [rsp + 8]
    mov     rcx, [rsp + 32]
    test    rcx, rcx
    jz      .Ljbr_hi
    mov     [rcx], rax
.Ljbr_hi:
    mov     rcx, [rsp + 40]
    test    rcx, rcx
    jz      .Ljbr_ret
    mov     [rcx], r14
.Ljbr_ret:
    mov     rax, r13
    add     rsp, 48
    pop     r15
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    ret

# =============================================================================
# C-ABI SHARED-LIBRARY WRAPPERS FOR PYTHON ctypes (libjit_bench.so)
# Every wrapper saves/restores callee-saved r15 and loads r15 = g_arena_base.
# =============================================================================

.globl jit_lib_init
jit_lib_init:
    push    r15
    mov     rax, [rip + g_arena_base]
    test    rax, rax
    jnz     .Ljli_have_arena
    mov     eax, SYS_MMAP_J
    xor     edi, edi
    mov     esi, ARENA_SIZE_J
    mov     edx, PROT_RW_J
    mov     r10d, MAP_PRIV_ANON_NR_J
    mov     r8, -1
    xor     r9d, r9d
    syscall
    cmp     rax, -4095
    jae     .Ljli_fail
    mov     [rip + g_arena_base], rax
.Ljli_have_arena:
    mov     r15, rax
    call    kernel_init
    mov     dword ptr [rip + g_name_Nat_rec], 0
    call    jit_init
    test    rax, rax
    jz      .Ljli_fail
    call    jit_reset
    mov     eax, 1
    pop     r15
    ret
.Ljli_fail:
    xor     eax, eax
    pop     r15
    ret

.globl c_str_intern
c_str_intern:
    push    r15
    mov     r15, [rip + g_arena_base]
    call    str_intern
    pop     r15
    ret

.globl c_name_mk_str
c_name_mk_str:
    push    r15
    mov     r15, [rip + g_arena_base]
    call    name_mk_str
    pop     r15
    ret

.globl c_level_mk_succ
c_level_mk_succ:
    push    r15
    mov     r15, [rip + g_arena_base]
    call    level_mk_succ
    pop     r15
    ret

.globl c_level_mk_param
c_level_mk_param:
    push    r15
    mov     r15, [rip + g_arena_base]
    call    level_mk_param
    pop     r15
    ret

.globl c_level_mk_max
c_level_mk_max:
    push    r15
    mov     r15, [rip + g_arena_base]
    call    level_mk_max
    pop     r15
    ret

# c_aux_alloc_write(rdi = src_u32_ptr, esi = count) -> eax (aux_off)
.globl c_aux_alloc_write
c_aux_alloc_write:
    push    rbx
    push    r12
    push    r15
    mov     r15, [rip + g_arena_base]
    mov     rbx, rdi
    mov     r12d, esi
    mov     edi, esi
    call    aux_alloc
    test    eax, eax
    jz      .Lcaaw_ret
    xor     ecx, ecx
.Lcaaw_loop:
    cmp     ecx, r12d
    jae     .Lcaaw_ret
    mov     edx, [rbx + rcx * 4]
    lea     r8d, [eax + ecx * 4]
    mov     [r15 + r8], edx
    inc     ecx
    jmp     .Lcaaw_loop
.Lcaaw_ret:
    pop     r15
    pop     r12
    pop     rbx
    ret

.globl c_expr_mk_bvar
c_expr_mk_bvar:
    push    r15
    mov     r15, [rip + g_arena_base]
    call    expr_mk_bvar
    pop     r15
    ret

.globl c_expr_mk_sort
c_expr_mk_sort:
    push    r15
    mov     r15, [rip + g_arena_base]
    call    expr_mk_sort
    pop     r15
    ret

.globl c_expr_mk_const
c_expr_mk_const:
    push    r15
    mov     r15, [rip + g_arena_base]
    call    expr_mk_const
    pop     r15
    ret

.globl c_expr_mk_app
c_expr_mk_app:
    push    r15
    mov     r15, [rip + g_arena_base]
    call    expr_mk_app
    pop     r15
    ret

.globl c_expr_mk_lam
c_expr_mk_lam:
    push    r15
    mov     r15, [rip + g_arena_base]
    call    expr_mk_lam
    pop     r15
    ret

.globl c_expr_mk_forall
c_expr_mk_forall:
    push    r15
    mov     r15, [rip + g_arena_base]
    call    expr_mk_forall
    pop     r15
    ret

.globl c_expr_mk_let
c_expr_mk_let:
    push    r15
    mov     r15, [rip + g_arena_base]
    call    expr_mk_let
    pop     r15
    ret

.globl c_expr_mk_lit_nat
c_expr_mk_lit_nat:
    push    r15
    mov     r15, [rip + g_arena_base]
    call    expr_mk_lit_nat
    pop     r15
    ret

.globl c_expr_mk_proj
c_expr_mk_proj:
    push    r15
    mov     r15, [rip + g_arena_base]
    call    expr_mk_proj
    pop     r15
    ret

.globl c_add_axiom
c_add_axiom:
    push    r15
    mov     r15, [rip + g_arena_base]
    call    add_axiom
    pop     r15
    ret

.globl c_add_inductive_group
c_add_inductive_group:
    push    r15
    mov     r15, [rip + g_arena_base]
    call    add_inductive_group
    pop     r15
    ret

.globl c_whnf
c_whnf:
    push    r15
    mov     r15, [rip + g_arena_base]
    call    whnf
    pop     r15
    ret

.globl c_clear_whnf_cache
c_clear_whnf_cache:
    push    r15
    mov     r15, [rip + g_arena_base]
    call    bump_cache_epoch
    pop     r15
    ret

# c_read_nat(edi = expr_id, rsi = out_u32_limbs, edx = max_limbs) -> eax (num_limbs, or -1 if not LitNat)
.globl c_read_nat
c_read_nat:
    push    r15
    mov     r15, [rip + g_arena_base]
    mov     rax, rdi
    shl     rax, 5
    cmp     dword ptr [r15 + rax + EXPR_ARENA_J], EXPR_LIT_NAT_J
    jne     .Lcrn_err
    mov     ecx, [r15 + rax + EXPR_ARENA_J + 12]    # num_limbs (0 => 64-bit inline)
    test    ecx, ecx
    jnz     .Lcrn_big
    cmp     edx, 2
    jb      .Lcrn_err
    mov     r8d, [r15 + rax + EXPR_ARENA_J + 4]     # lo
    mov     r9d, [r15 + rax + EXPR_ARENA_J + 8]     # hi
    mov     [rsi], r8d
    mov     [rsi + 4], r9d
    mov     eax, 2
    pop     r15
    ret
.Lcrn_big:
    cmp     ecx, edx
    ja      .Lcrn_err
    mov     r8d, [r15 + rax + EXPR_ARENA_J + 4]     # aux_off
    xor     r9d, r9d
.Lcrn_bloop:
    cmp     r9d, ecx
    jae     .Lcrn_bdone
    lea     r10d, [r8d + r9d * 4]
    mov     r11d, [r15 + r10]
    mov     [rsi + r9 * 4], r11d
    inc     r9d
    jmp     .Lcrn_bloop
.Lcrn_bdone:
    mov     eax, ecx
    pop     r15
    ret
.Lcrn_err:
    mov     eax, -1
    pop     r15
    ret

.globl c_check_canaries
c_check_canaries:
    push    r15
    mov     r15, [rip + g_arena_base]
    call    check_canaries
    pop     r15
    ret

.globl c_get_error
c_get_error:
    push    r15
    mov     r15, [rip + g_arena_base]
    call    get_error
    pop     r15
    ret

.section .note.GNU-stack,"",@progbits
