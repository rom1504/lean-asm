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
.equ ENV_FORBIDDEN,         0           # disallowed BVar (triggers compile fallback)
.equ ENV_REG,               1           # val1 = reg id (0=rbx, 1=r12, 2=r13, 3=r14)
.equ ENV_STACK,             2           # val1 = positive byte offset from rbp ([rbp - val1])
.equ ENV_LAM,               3           # val1 = ExprId of Lam node (for beta-inlining)
.equ ENV_PAIR_REG,          4           # val1 = reg_fst (r13=2), val2 = reg_snd (r14=3)
.equ ENV_PAIR_STACK,        5           # val1 = slot_fst, val2 = slot_snd
.equ ENV_IH_FN,             6           # val1 = reg_id (2=r13), val2 = expected x env_idx

.equ JIT_ENV_CAP,           256
.equ JIT_SPINE_CAP,         64
.equ JIT_CACHE_SIZE,        256
.equ JIT_CACHE_MASK,        255
.equ JIT_CACHE_ENTRY_SZ,    32
.equ JIT_LIST_CAP,          4096

.section .bss
.align 8
.globl g_jit_buf, g_jit_ptr, g_jit_end
.globl g_jit_disabled, g_jit_stats, g_jit_hits, g_jit_bytes, g_jit_cache_hits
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
g_jit_cache_hits:   .long 0
g_jit_cache_epoch:  .long 0
g_jit_param_mode:   .long 0
g_jit_inline_depth: .long 0
g_jit_in_loop:      .long 0
g_name_Nat_rec:     .long 0
g_name_Nat_pred:    .long 0
g_name_Bool_rec:    .long 0
g_name_Prod:        .long 0
g_name_Prod_mk:     .long 0
g_name_List_rec:    .long 0
g_name_Decidable_rec:     .long 0
g_name_Decidable_isFalse: .long 0
g_name_Decidable_isTrue:  .long 0

.align 16
g_jit_env:          .space (JIT_ENV_CAP * 16)

.align 32
# Direct-mapped cross-declaration compiled-code cache (256 * 32B = 8 KiB)
# Entry layout: +0 kind, +4 k1, +8 k2, +12 jit_epoch, +16 trans_epoch, +20 code_size, +24 code_ptr
g_jit_cache:        .space (JIT_CACHE_SIZE * JIT_CACHE_ENTRY_SZ)

.align 8
g_jit_list_buf:     .space (JIT_LIST_CAP * 8)

.section .rodata
s_jit_Prod:         .ascii "Prod"
s_jit_mk:           .ascii "mk"
s_jit_rec:          .ascii "rec"
s_jit_pred:         .ascii "pred"
s_jit_Decidable:    .ascii "Decidable"
s_jit_isFalse:      .ascii "isFalse"
s_jit_isTrue:       .ascii "isTrue"

# Length-prefixed machine-code blobs emitted via jit_emit_blob
.Lb_prologue:
    .byte 21
    .byte 0x55, 0x48, 0x89, 0xE5        # push rbp; mov rbp, rsp
    .byte 0x53, 0x41, 0x54, 0x41, 0x55, 0x41, 0x56  # push rbx, r12, r13, r14
    .byte 0x48, 0x81, 0xEC, 0x00, 0x01, 0x00, 0x00  # sub rsp, 256
    .byte 0x45, 0x31, 0xDB              # xor r11d, r11d
.Lb_epilogue_z:
    .byte 8
    .byte 0x31, 0xD2                    # xor edx, edx
    .byte 0x45, 0x31, 0xC0              # xor r8d, r8d
    .byte 0x45, 0x31, 0xC9              # xor r9d, r9d
.Lb_epilogue:
    .byte 16
    .byte 0x48, 0x81, 0xC4, 0x00, 0x01, 0x00, 0x00  # add rsp, 256
    .byte 0x41, 0x5E, 0x41, 0x5D, 0x41, 0x5C, 0x5B, 0x5D, 0xC3  # pop r14..rbp; ret
.Lb_pred:
    .byte 8
    .byte 0x48, 0x85, 0xC0, 0x74, 0x03, 0x48, 0xFF, 0xC8  # test rax,rax; jz +3; dec rax
.Lb_sub:
    .byte 9
    .byte 0x31, 0xD2, 0x48, 0x29, 0xC8, 0x48, 0x0F, 0x42, 0xC2  # xor edx,edx; sub rax,rcx; cmovb rax,rdx
.Lb_div:
    .byte 14
    .byte 0x48, 0x85, 0xC9, 0x75, 0x04, 0x31, 0xC0, 0xEB, 0x05  # test rcx,rcx; jnz +4; xor eax,eax; jmp +5
    .byte 0x31, 0xD2, 0x48, 0xF7, 0xF1                          # xor edx,edx; div rcx
.Lb_mod:
    .byte 13
    .byte 0x48, 0x85, 0xC9, 0x74, 0x08  # test rcx,rcx; jz +8
    .byte 0x31, 0xD2, 0x48, 0xF7, 0xF1  # xor edx,edx; div rcx
    .byte 0x48, 0x89, 0xD0              # mov rax, rdx
.Lb_shr:
    .byte 13
    .byte 0x48, 0x83, 0xF9, 0x40, 0x72, 0x04, 0x31, 0xC0, 0xEB, 0x03  # cmp rcx,64; jb +4; xor eax,eax; jmp +3
    .byte 0x48, 0xD3, 0xE8                                            # shr rax, cl
.Lb_shl:
    .byte 31
    .byte 0x48, 0x85, 0xC0, 0x74, 0x1A  # test rax,rax; jz +26
    .byte 0x48, 0x83, 0xF9, 0x40, 0x73, 0x11  # cmp rcx,64; jae +17
    .byte 0x48, 0x89, 0xC2, 0x48, 0xD3, 0xE0  # mov rdx,rax; shl rax,cl
    .byte 0x48, 0x89, 0xC6, 0x48, 0xD3, 0xEE  # mov rsi,rax; shr rsi,cl
    .byte 0x48, 0x39, 0xD6, 0x74, 0x03, 0x41, 0xFF, 0xC3  # cmp rsi,rdx; je +3; inc r11d
.Lb_barrett_mod_fin:
    .byte 17
    .byte 0x49, 0x0F, 0xAF, 0xD1        # imul rdx, r9
    .byte 0x48, 0x29, 0xD1              # sub rcx, rdx
    .byte 0x48, 0x89, 0xC8              # mov rax, rcx
    .byte 0x4C, 0x29, 0xC8              # sub rax, r9
    .byte 0x48, 0x0F, 0x42, 0xC1        # cmovb rax, rcx
.Lb_barrett_div_fin:
    .byte 22
    .byte 0x48, 0x89, 0xD0              # mov rax, rdx
    .byte 0x49, 0x0F, 0xAF, 0xD1        # imul rdx, r9
    .byte 0x48, 0x29, 0xD1              # sub rcx, rdx
    .byte 0x4C, 0x39, 0xC9              # cmp rcx, r9
    .byte 0x0F, 0x93, 0xC1              # setae cl
    .byte 0x0F, 0xB6, 0xC9              # movzx ecx, cl
    .byte 0x48, 0x01, 0xC8              # add rax, rcx
.Lb_br_f0:
    .byte 10
    .byte 0x5A, 0x31, 0xC9, 0x48, 0x85, 0xD2, 0x48, 0x0F, 0x44, 0xC1  # pop rdx; xor ecx,ecx; test rdx,rdx; cmovz rax,rcx
.Lb_br_t1:
    .byte 13
    .byte 0x5A, 0xB9, 0x01, 0x00, 0x00, 0x00, 0x48, 0x85, 0xD2, 0x48, 0x0F, 0x45, 0xC1  # pop rdx; mov ecx,1; test rdx,rdx; cmovnz rax,rcx
.Lb_br_cmov:
    .byte 9
    .byte 0x59, 0x5A, 0x48, 0x85, 0xD2, 0x48, 0x0F, 0x44, 0xC1  # pop rcx; pop rdx; test rdx,rdx; cmovz rax,rcx
.Lb_m256_zero:
    .byte 9
    .byte 0x45, 0x31, 0xF6, 0x45, 0x31, 0xC0, 0x45, 0x31, 0xC9  # xor r14d,r14d; xor r8d,r8d; xor r9d,r9d
.Lb_m256_limbs123:
    .byte 66
    # Limb 1: mov rax,r14; mul r10; add rax,rcx; adc rdx,0; mov r14,rax; mov rcx,rdx
    .byte 0x4C, 0x89, 0xF0, 0x49, 0xF7, 0xE2, 0x48, 0x01, 0xC8, 0x48, 0x83, 0xD2, 0x00, 0x49, 0x89, 0xC6, 0x48, 0x89, 0xD1
    # Limb 2: mov rax,r8;  mul r10; add rax,rcx; adc rdx,0; mov r8,rax;  mov rcx,rdx
    .byte 0x4C, 0x89, 0xC0, 0x49, 0xF7, 0xE2, 0x48, 0x01, 0xC8, 0x48, 0x83, 0xD2, 0x00, 0x49, 0x89, 0xC0, 0x48, 0x89, 0xD1
    # Limb 3: mov rax,r9;  mul r10; add rax,rcx; adc rdx,0; mov r9,rax
    .byte 0x4C, 0x89, 0xC8, 0x49, 0xF7, 0xE2, 0x48, 0x01, 0xC8, 0x48, 0x83, 0xD2, 0x00, 0x49, 0x89, 0xC1
    # Overflow latch: test rdx,rdx; setnz cl; movzx ecx,cl; or r11d,ecx
    .byte 0x48, 0x85, 0xD2, 0x0F, 0x95, 0xC1, 0x0F, 0xB6, 0xC9, 0x41, 0x09, 0xCB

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

# jit_emit24p(edi = 0x00B2B1B0): emits 3 packed bytes (b0, b1, b2)
jit_emit24p:
    mov     rax, [rip + g_jit_ptr]
    lea     rcx, [rax + 3]
    cmp     rcx, [rip + g_jit_end]
    ja      .Lje_oom
    mov     [rax], di
    shr     edi, 16
    mov     [rax + 2], dil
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

# jit_emit_blob(rsi = ptr to [len_u8, bytes...])
jit_emit_blob:
    movzx   ecx, byte ptr [rsi]
    mov     rdi, [rip + g_jit_ptr]
    lea     rax, [rdi + rcx]
    cmp     rax, [rip + g_jit_end]
    ja      .Lje_oom
    inc     rsi
    mov     [rip + g_jit_ptr], rax
    rep     movsb
    ret

# jit_emit_rel32_back(rdi = target_ptr): emits rel32 = target_ptr - (g_jit_ptr + 4)
jit_emit_rel32_back:
    sub     rdi, [rip + g_jit_ptr]
    sub     rdi, 4
    jmp     jit_emit32

# jit_patch_rel32(rdi = patch_ptr): writes g_jit_ptr - (patch_ptr + 4) to [patch_ptr]
jit_patch_rel32:
    mov     rax, [rip + g_jit_ptr]
    sub     rax, rdi
    sub     rax, 4
    mov     [rdi], eax
    ret

# jit_emit_loop_hdr() -> rax = patch_done ptr (emits: xor ebx,ebx; cmp rbx,r12; jae rel32(0))
jit_emit_loop_hdr:
    mov     edi, 0xDB31                 # xor ebx, ebx
    call    jit_emit16
    mov     edi, 0xE3394C               # cmp rbx, r12
    call    jit_emit24p
    mov     edi, 0x830F                 # jae rel32
    call    jit_emit16
    push    qword ptr [rip + g_jit_ptr]
    xor     edi, edi
    call    jit_emit32
    pop     rax
    ret

# jit_emit_loop_end(rdi = loop_top, rsi = patch_done): inc rbx; cmp rbx,r12; jb loop_top; patch_done
jit_emit_loop_end:
    push    rdi
    push    rsi
    mov     edi, 0xC3FF48               # inc rbx
    call    jit_emit24p
    mov     edi, 0xE3394C               # cmp rbx, r12
    call    jit_emit24p
    mov     edi, 0x820F                 # jb rel32
    call    jit_emit16
    pop     rsi
    pop     rdi
    push    rsi
    call    jit_emit_rel32_back
    pop     rdi
    jmp     jit_patch_rel32

# jit_emit_mov_rax_imm64(rdi = imm64)
jit_emit_mov_rax_imm64:
    test    rdi, rdi
    jnz     .Lmri_nz
    mov     edi, 0xC031                 # xor eax, eax
    jmp     jit_emit16
.Lmri_nz:
    mov     rax, 0xFFFFFFFF
    cmp     rdi, rax
    ja      .Lmri_64
    push    rdi
    mov     edi, 0xB8                   # mov eax, imm32
    call    jit_emit8
    pop     rdi
    jmp     jit_emit32
.Lmri_64:
    push    rdi
    mov     edi, 0xB848                 # movabs rax, imm64
    call    jit_emit16
    pop     rdi
    jmp     jit_emit64

# jit_emit_mov_rax_reg(edi = reg_id: 0=rbx, 1=r12, 2=r13, 3=r14)
jit_emit_mov_rax_reg:
    mov     esi, 0x89
jit_emit_rax_reg_op:
    mov     eax, 0x48
    mov     ecx, 0x4C
    test    edi, edi
    cmovnz  eax, ecx
    shl     esi, 8
    or      eax, esi
    lea     ecx, [edi * 8 + 0xD8]
    shl     ecx, 16
    or      eax, ecx
    mov     edi, eax
    jmp     jit_emit24p

# jit_emit_ovf_check(): emits `adc r11d, 0` (41 83 D3 00) — 1-cycle branchless overflow latch
jit_emit_ovf_check:
    mov     edi, 0x00D38341
    jmp     jit_emit32

# jit_emit_add_rax_reg(edi = reg_id: 0=rbx, 1=r12, 2=r13, 3=r14)
jit_emit_add_rax_reg:
    mov     esi, 0x01
    call    jit_emit_rax_reg_op
    jmp     jit_emit_ovf_check

# Helper: jit_env_lookup(edi = bvar_idx) -> rax = ptr to g_jit_env entry (or 0), edx = env_idx
jit_env_lookup:
    mov     edx, [rip + g_jit_env_len]
    cmp     edi, edx
    jae     .Ljelk_no
    sub     edx, 1
    sub     edx, edi
    mov     eax, edx
    shl     rax, 4
    lea     rcx, [rip + g_jit_env]
    add     rax, rcx
    ret
.Ljelk_no:
    xor     eax, eax
    ret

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
    mov     edi, [r15 + rax + EXPR_ARENA_J + 4]
    call    jit_env_lookup
    test    rax, rax
    jz      .Lire_no
    cmp     dword ptr [rax], ENV_REG
    jne     .Lire_no
    mov     edx, [rax + 4]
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
    mov     edi, [r15 + rax + EXPR_ARENA_J + 4]
    call    jit_env_lookup
    test    rax, rax
    jz      .Lire_no
    cmp     dword ptr [rax], ENV_PAIR_REG
    jne     .Lire_no
    mov     edx, [rax + 4 + r11 * 4]
    mov     eax, 1
    ret
.Lire_no:
    xor     eax, eax
    ret

# jit_emit_store_slot / jit_emit_load_slot(edi = positive slot_off)
jit_emit_store_slot:
    mov     esi, 0x858948               # mov [rbp - slot_off], rax
    jmp     .Ljesl_go
jit_emit_load_slot:
    mov     esi, 0x858B48               # mov rax, [rbp - slot_off]
.Ljesl_go:
    push    rdi
    mov     edi, esi
    call    jit_emit24p
    pop     rdi
    neg     edi
    jmp     jit_emit32

# jit_emit_add_rax_imm32(edi = imm32)
jit_emit_add_rax_imm32:
    push    rdi
    cmp     edi, 127
    ja      .Lari_32
    mov     edi, 0xC08348               # add rax, imm8
    call    jit_emit24p
    pop     rdi
    call    jit_emit8
    jmp     jit_emit_ovf_check
.Lari_32:
    mov     edi, 0x0548                 # add rax, imm32
    call    jit_emit16
    pop     rdi
    call    jit_emit32
    jmp     jit_emit_ovf_check

# =============================================================================
# COMPILE-TIME ENVIRONMENT & EXPR MATCHING HELPERS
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
    mov     edi, 1
jit_env_pop_n:
    mov     eax, [rip + g_jit_env_len]
    sub     eax, edi
    jns     .Ljepop_ok
    xor     eax, eax
.Ljepop_ok:
    mov     [rip + g_jit_env_len], eax
    ret

# Helper: jit_peel_lams(edi = expr, esi = count) -> eax = inner body (or 0 if failed)
jit_peel_lams:
    mov     eax, edi
.Ljpl_lp:
    test    esi, esi
    jz      .Ljpl_ok
    mov     rcx, rax
    shl     rcx, 5
    cmp     dword ptr [r15 + rcx + EXPR_ARENA_J], EXPR_LAM_J
    jne     .Ljpl_no
    mov     eax, [r15 + rcx + EXPR_ARENA_J + 12]
    dec     esi
    jmp     .Ljpl_lp
.Ljpl_no:
    xor     eax, eax
.Ljpl_ok:
    ret

# Helper: jit_is_const(edi = expr, esi = name_id) -> eax (1 if Const(name_id), else 0)
jit_is_const:
    mov     rax, rdi
    shl     rax, 5
    cmp     dword ptr [r15 + rax + EXPR_ARENA_J], EXPR_CONST_J
    jne     .Ljicst_no
    cmp     [r15 + rax + EXPR_ARENA_J + 4], esi
    jne     .Ljicst_no
    mov     eax, 1
    ret
.Ljicst_no:
    xor     eax, eax
    ret

# Helper: jit_intern_child(edi = parent_name, rsi = str_ptr, edx = str_len) -> eax (NameId)
jit_intern_child:
    push    rdi
    mov     rdi, rsi
    mov     esi, edx
    call    str_intern
    pop     rdi
    mov     esi, eax
    jmp     name_mk_str

# Helper: resolve cached JIT names lazily
jit_ensure_names:
    push    rbx
    cmp     dword ptr [rip + g_name_Nat_rec], 0
    jne     .Ljen_done
    lea     rdi, [rip + s_jit_rec]
    mov     esi, 3
    call    str_intern
    mov     ebx, eax                    # "rec" str_id
    mov     edi, [rip + g_name_Nat]
    mov     esi, ebx
    call    name_mk_str
    mov     [rip + g_name_Nat_rec], eax
    mov     edi, [rip + g_name_Bool]
    mov     esi, ebx
    call    name_mk_str
    mov     [rip + g_name_Bool_rec], eax
    mov     edi, [rip + g_name_List]
    mov     esi, ebx
    call    name_mk_str
    mov     [rip + g_name_List_rec], eax
    mov     edi, [rip + g_name_Nat]
    lea     rsi, [rip + s_jit_pred]
    mov     edx, 4
    call    jit_intern_child
    mov     [rip + g_name_Nat_pred], eax
    xor     edi, edi
    lea     rsi, [rip + s_jit_Prod]
    mov     edx, 4
    call    jit_intern_child
    mov     [rip + g_name_Prod], eax
    mov     edi, eax
    lea     rsi, [rip + s_jit_mk]
    mov     edx, 2
    call    jit_intern_child
    mov     [rip + g_name_Prod_mk], eax
    xor     edi, edi
    lea     rsi, [rip + s_jit_Decidable]
    mov     edx, 9
    call    jit_intern_child
    mov     [rip + g_name_Decidable_rec], eax   # temp hold Decidable in rbx
    mov     ecx, eax
    mov     edi, ecx
    mov     esi, ebx
    push    rcx
    call    name_mk_str
    mov     [rip + g_name_Decidable_rec], eax
    pop     rbx
    mov     edi, ebx
    lea     rsi, [rip + s_jit_isFalse]
    mov     edx, 7
    call    jit_intern_child
    mov     [rip + g_name_Decidable_isFalse], eax
    mov     edi, ebx
    lea     rsi, [rip + s_jit_isTrue]
    mov     edx, 6
    call    jit_intern_child
    mov     [rip + g_name_Decidable_isTrue], eax
.Ljen_done:
    pop     rbx
    ret

# =============================================================================
# CROSS-DECLARATION COMPILED-CODE CACHE (Direct-Mapped, Epoch-Safe)
# =============================================================================

# jit_cache_slot(edi=kind, esi=k1, edx=k2) -> r9 = ptr to entry (preserves rdi,rsi,rdx,rcx,r8)
jit_cache_slot:
    imul    r9d, esi, 2654435761
    imul    r10d, edx, 2246822519
    imul    r11d, edi, 3266489917
    xor     r9d, r10d
    xor     r9d, r11d
    mov     r10d, r9d
    shr     r10d, 16
    xor     r9d, r10d
    and     r9d, JIT_CACHE_MASK
    shl     r9, 5
    lea     r10, [rip + g_jit_cache]
    add     r9, r10
    ret

# jit_cache_lookup(edi=kind, esi=k1, edx=k2) -> rax (code_ptr or 0)
jit_cache_lookup:
    call    jit_cache_slot
    cmp     [r9], edi
    jne     .Ljcl_miss
    cmp     [r9 + 4], esi
    jne     .Ljcl_miss
    cmp     [r9 + 8], edx
    jne     .Ljcl_miss
    mov     ecx, [rip + g_jit_cache_epoch]
    cmp     [r9 + 12], ecx
    jne     .Ljcl_miss
    mov     eax, [r9 + 16]
    cmp     eax, 0xFFFFFFFF
    je      .Ljcl_hit
    cmp     eax, [rip + g_trans_epoch]
    jne     .Ljcl_miss
.Ljcl_hit:
    mov     rax, [r9 + 24]
    ret
.Ljcl_miss:
    xor     eax, eax
    ret

# jit_cache_store(edi=kind, esi=k1, edx=k2, rcx=code_ptr, r8d=code_size)
jit_cache_store:
    mov     r11d, [rip + g_decl_mark]
    mov     eax, 0xFFFFFFFF
    cmp     esi, r11d
    jae     .Ljcs_trans
    cmp     edx, r11d
    jb      .Ljcs_have_ep
.Ljcs_trans:
    mov     eax, [rip + g_trans_epoch]
    cmp     eax, 0xFFFFFFFF
    je      .Ljcs_ret
.Ljcs_have_ep:
    call    jit_cache_slot
    mov     [r9], edi
    mov     [r9 + 4], esi
    mov     [r9 + 8], edx
    mov     r11d, [rip + g_jit_cache_epoch]
    mov     [r9 + 12], r11d
    mov     [r9 + 16], eax
    mov     [r9 + 20], r8d
    mov     [r9 + 24], rcx
.Ljcs_ret:
    ret

# Helper: check if ExprId (edi) is small LitNat fitting in signed imm32 (0..0x7FFFFFFF).
# Returns eax = 1 (and edx = value) if yes, else eax = 0.
jit_is_small_nat:
    call    jit_is_u64_nat
    test    eax, eax
    jz      .Lisn_no
    cmp     rdx, 0x7FFFFFFF
    ja      .Lisn_no
    ret
.Lisn_no:
    xor     eax, eax
    ret

# Helper: check if ExprId (edi) is inline u64 LitNat (any 0..2^64-1).
# Returns eax = 1 (and rdx = u64 value) if yes, else eax = 0.
jit_is_u64_nat:
    mov     rax, rdi
    shl     rax, 5
    cmp     dword ptr [r15 + rax + EXPR_ARENA_J], EXPR_LIT_NAT_J
    jne     .Liun_no
    cmp     dword ptr [r15 + rax + EXPR_ARENA_J + 12], 0
    jne     .Liun_no
    mov     edx, [r15 + rax + EXPR_ARENA_J + 4]
    mov     ecx, [r15 + rax + EXPR_ARENA_J + 8]
    shl     rcx, 32
    or      rdx, rcx
    mov     eax, 1
    ret
.Liun_no:
    xor     eax, eax
    ret

# Helper: shared Barrett prefix for d = rbx (d >= 2, not power of 2):
# computes M = floor((2^64-1)/d), emits: mov rcx,rax; movabs r8,M; mul r8; mov r9d/movabs r9,d
jit_emit_barrett_prefix:
    xor     edx, edx
    mov     rax, -1
    div     rbx
    push    rax                         # M
    mov     edi, 0xC18948               # mov rcx, rax
    call    jit_emit24p
    mov     edi, 0xB849                 # movabs r8, M
    call    jit_emit16
    pop     rdi
    call    jit_emit64
    mov     edi, 0xE0F749               # mul r8 -> rdx = q_hat
    call    jit_emit24p
    mov     rax, 0xFFFFFFFF
    cmp     rbx, rax
    ja      .Ljbp_d64
    mov     edi, 0xB941                 # mov r9d, imm32
    call    jit_emit16
    mov     edi, ebx
    jmp     jit_emit32
.Ljbp_d64:
    mov     edi, 0xB949                 # movabs r9, imm64
    call    jit_emit16
    mov     rdi, rbx
    jmp     jit_emit64

# Helper: emit Barrett / power-of-2 constant-modulus reduction on rax for d = rdi (d >= 1).
jit_emit_barrett_mod:
    push    rbx
    mov     rbx, rdi
    cmp     rbx, 1
    jne     .Ljbm_chk_pow2
    mov     edi, 0xC031                 # xor eax, eax
    call    jit_emit16
    pop     rbx
    ret
.Ljbm_chk_pow2:
    lea     rax, [rbx - 1]
    test    rbx, rax
    jnz     .Ljbm_barrett
    mov     rbx, rax                    # mask = d - 1
    mov     rcx, 0x7FFFFFFF
    cmp     rbx, rcx
    ja      .Ljbm_pow2_64
    mov     edi, 0x25                   # and eax, imm32
    call    jit_emit8
    mov     edi, ebx
    call    jit_emit32
    pop     rbx
    ret
.Ljbm_pow2_64:
    mov     edi, 0xB948                 # movabs rcx, mask
    call    jit_emit16
    mov     rdi, rbx
    call    jit_emit64
    mov     edi, 0xC82148               # and rax, rcx
    call    jit_emit24p
    pop     rbx
    ret
.Ljbm_barrett:
    call    jit_emit_barrett_prefix
    lea     rsi, [rip + .Lb_barrett_mod_fin]
    call    jit_emit_blob
    pop     rbx
    ret

# Helper: emit Barrett / power-of-2 constant-divisor division on rax for d = rdi (d >= 1).
jit_emit_barrett_div:
    push    rbx
    mov     rbx, rdi
    cmp     rbx, 1
    je      .Ljbd_ret
    lea     rax, [rbx - 1]
    test    rbx, rax
    jnz     .Ljbd_barrett
    bsf     rbx, rbx
    mov     edi, 0xE8C148               # shr rax, imm8
    call    jit_emit24p
    mov     edi, ebx
    call    jit_emit8
.Ljbd_ret:
    pop     rbx
    ret
.Ljbd_barrett:
    call    jit_emit_barrett_prefix
    lea     rsi, [rip + .Lb_barrett_div_fin]
    call    jit_emit_blob
    pop     rbx
    ret

# Helper: jit_is_zero_or_false(edi = expr) -> eax (1 if LitNat(0) / Nat.zero / Bool.false, else 0)
jit_is_zero_or_false:
    mov     rax, rdi
    shl     rax, 5
    mov     ecx, [r15 + rax + EXPR_ARENA_J]
    cmp     ecx, EXPR_LIT_NAT_J
    je      .Lizf_lit
    cmp     ecx, EXPR_CONST_J
    jne     .Lizf_no
    mov     edx, [r15 + rax + EXPR_ARENA_J + 4]
    cmp     edx, [rip + g_name_Nat_zero]
    je      .Lizf_yes
    cmp     edx, [rip + g_name_Bool_false]
    je      .Lizf_yes
.Lizf_no:
    xor     eax, eax
    ret
.Lizf_lit:
    cmp     dword ptr [r15 + rax + EXPR_ARENA_J + 12], 0
    jne     .Lizf_no
    mov     edx, [r15 + rax + EXPR_ARENA_J + 4]
    or      edx, [r15 + rax + EXPR_ARENA_J + 8]
    jnz     .Lizf_no
.Lizf_yes:
    mov     eax, 1
    ret

# Helper: jit_is_one_or_true(edi = expr) -> eax (1 if LitNat(1) / Bool.true, else 0)
jit_is_one_or_true:
    mov     rax, rdi
    shl     rax, 5
    mov     ecx, [r15 + rax + EXPR_ARENA_J]
    cmp     ecx, EXPR_LIT_NAT_J
    je      .Liot_lit
    cmp     ecx, EXPR_CONST_J
    jne     .Liot_no
    mov     edx, [r15 + rax + EXPR_ARENA_J + 4]
    cmp     edx, [rip + g_name_Bool_true]
    je      .Liot_yes
.Liot_no:
    xor     eax, eax
    ret
.Liot_lit:
    cmp     dword ptr [r15 + rax + EXPR_ARENA_J + 12], 0
    jne     .Liot_no
    cmp     dword ptr [r15 + rax + EXPR_ARENA_J + 8], 0
    jne     .Liot_no
    cmp     dword ptr [r15 + rax + EXPR_ARENA_J + 4], 1
    jne     .Liot_no
.Liot_yes:
    mov     eax, 1
    ret

# Helper: jit_is_branchless_expr(edi = expr, esi = depth) -> eax (1 if pure small scalar expr)
jit_is_branchless_expr:
    cmp     esi, 8
    ja      .Libe_no0
    push    rbx
    push    r12
    push    r13
    push    r14
    sub     rsp, 40                     # [rsp..rsp+31] = 8-arg spine buf
    mov     ebx, edi
    mov     r12d, esi
.Libe_tail:
    mov     rax, rbx
    shl     rax, 5
    mov     ecx, [r15 + rax + EXPR_ARENA_J]
    cmp     ecx, EXPR_MDATA_J
    jne     .Libe_chk_lit
    mov     ebx, [r15 + rax + EXPR_ARENA_J + 8]
    jmp     .Libe_tail
.Libe_chk_lit:
    cmp     ecx, EXPR_LIT_NAT_J
    jne     .Libe_chk_bvar
    cmp     dword ptr [r15 + rax + EXPR_ARENA_J + 12], 0
    je      .Libe_yes
    jmp     .Libe_no
.Libe_chk_bvar:
    cmp     ecx, EXPR_BVAR_J
    je      .Libe_yes
    cmp     ecx, EXPR_CONST_J
    jne     .Libe_chk_app
    mov     edx, [r15 + rax + EXPR_ARENA_J + 4]
    cmp     edx, [rip + g_name_Nat_zero]
    je      .Libe_yes
    cmp     edx, [rip + g_name_Bool_false]
    je      .Libe_yes
    cmp     edx, [rip + g_name_Bool_true]
    je      .Libe_yes
    jmp     .Libe_no
.Libe_chk_app:
    cmp     ecx, EXPR_APP_J
    jne     .Libe_no
    mov     edi, ebx
    mov     rsi, rsp
    mov     edx, 8
    call    jit_get_spine               # eax = head, ecx = argc
    mov     r13d, ecx                   # argc
    mov     r8, rax
    shl     r8, 5
    cmp     dword ptr [r15 + r8 + EXPR_ARENA_J], EXPR_CONST_J
    jne     .Libe_no
    mov     r14d, [r15 + r8 + EXPR_ARENA_J + 4]             # head_name
    cmp     r13d, 1
    jne     .Libe_chk_bin
    cmp     r14d, [rip + g_name_Nat_succ]
    je      .Libe_chk_1arg
    cmp     r14d, [rip + g_name_Nat_pred]
    je      .Libe_chk_1arg
    jmp     .Libe_chk_def
.Libe_chk_1arg:
    mov     edi, [rsp]
    lea     esi, [r12d + 1]
    call    jit_is_branchless_expr
    jmp     .Libe_ret
.Libe_chk_bin:
    cmp     r13d, 2
    jne     .Libe_chk_boolrec
    cmp     r14d, [rip + g_name_Decidable_isFalse]
    je      .Libe_yes
    cmp     r14d, [rip + g_name_Decidable_isTrue]
    je      .Libe_yes
    cmp     r14d, [rip + g_name_Nat_add]
    je      .Libe_chk_2args
    cmp     r14d, [rip + g_name_Nat_sub]
    je      .Libe_chk_2args
    cmp     r14d, [rip + g_name_Nat_mul]
    je      .Libe_chk_2args
    cmp     r14d, [rip + g_name_Nat_land]
    je      .Libe_chk_2args
    cmp     r14d, [rip + g_name_Nat_lor]
    je      .Libe_chk_2args
    cmp     r14d, [rip + g_name_Nat_xor]
    je      .Libe_chk_2args
    cmp     r14d, [rip + g_name_Nat_beq]
    je      .Libe_chk_2args
    cmp     r14d, [rip + g_name_Nat_ble]
    je      .Libe_chk_2args
    jmp     .Libe_chk_def
.Libe_chk_2args:
    mov     edi, [rsp]
    lea     esi, [r12d + 1]
    call    jit_is_branchless_expr
    test    eax, eax
    jz      .Libe_no
    mov     edi, [rsp + 4]
    lea     esi, [r12d + 1]
    call    jit_is_branchless_expr
    jmp     .Libe_ret
.Libe_chk_boolrec:
    cmp     r13d, 4
    jne     .Libe_chk_def
    cmp     r14d, [rip + g_name_Bool_rec]
    jne     .Libe_chk_def
    mov     edi, [rsp + 4]              # f_case
    lea     esi, [r12d + 1]
    call    jit_is_branchless_expr
    test    eax, eax
    jz      .Libe_no
    mov     edi, [rsp + 8]              # t_case
    lea     esi, [r12d + 1]
    call    jit_is_branchless_expr
    test    eax, eax
    jz      .Libe_no
    mov     edi, [rsp + 12]             # cond
    lea     esi, [r12d + 1]
    call    jit_is_branchless_expr
    jmp     .Libe_ret
.Libe_chk_def:
    cmp     r12d, 4
    ja      .Libe_no
    cmp     r13d, 4
    ja      .Libe_no
    mov     edi, r14d
    call    env_find
    test    eax, eax
    jz      .Libe_no
    mov     rcx, rax
    shl     rcx, 6
    cmp     dword ptr [r15 + rcx + DECL_ARENA_J], 2         # DECL_DEF
    jne     .Libe_no
    cmp     dword ptr [r15 + rcx + DECL_ARENA_J + 12], 0    # lparams_len == 0
    jne     .Libe_no
    mov     eax, [r15 + rcx + DECL_ARENA_J + 20]            # value
    test    eax, eax
    jz      .Libe_no
    mov     ecx, r13d
.Libe_peel:
    test    ecx, ecx
    jz      .Libe_peel_ok
    mov     rdx, rax
    shl     rdx, 5
    cmp     dword ptr [r15 + rdx + EXPR_ARENA_J], EXPR_LAM_J
    jne     .Libe_no
    mov     eax, [r15 + rdx + EXPR_ARENA_J + 12]
    dec     ecx
    jmp     .Libe_peel
.Libe_peel_ok:
    mov     edi, eax
    lea     esi, [r12d + 1]
    call    jit_is_branchless_expr
    test    eax, eax
    jz      .Libe_no
    xor     ebx, ebx
.Libe_arg_lp:
    cmp     ebx, r13d
    jae     .Libe_yes
    mov     edi, [rsp + rbx * 4]
    lea     esi, [r12d + 1]
    call    jit_is_branchless_expr
    test    eax, eax
    jz      .Libe_no
    inc     ebx
    jmp     .Libe_arg_lp
.Libe_yes:
    mov     eax, 1
    jmp     .Libe_ret
.Libe_no:
    xor     eax, eax
.Libe_ret:
    add     rsp, 40
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    ret
.Libe_no0:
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

# Helper: jit_match_const_app(edi=expr, esi=name_id, edx=expected_argc, rcx=args_buf) -> eax (0/1)
# Unwraps up to 8-arg spine into args_buf, verifies argc == expected_argc and head == Const(name_id).
jit_match_const_app:
    push    rbx
    push    r12
    mov     ebx, esi                    # name_id
    mov     r12d, edx                   # expected_argc
    mov     rsi, rcx                    # args_buf
    mov     edx, 8
    call    jit_get_spine               # eax = head, ecx = argc
    cmp     ecx, r12d
    jne     .Lmca_no
    mov     edi, eax
    mov     esi, ebx
    call    jit_is_const
    pop     r12
    pop     rbx
    ret
.Lmca_no:
    xor     eax, eax
    pop     r12
    pop     rbx
    ret

# Helper: check if expr (edi) is Prod.mk _ _ e0 e1 (4 args, head = Const Prod.mk).
# Returns eax = 1 (and r8d = e0, r9d = e1) if yes, else eax = 0.
jit_match_prod_mk:
    sub     rsp, 40
    mov     esi, [rip + g_name_Prod_mk]
    mov     edx, 4
    mov     rcx, rsp
    call    jit_match_const_app
    test    eax, eax
    jz      .Lmpm_ret
    mov     r8d, [rsp + 8]
    mov     r9d, [rsp + 12]
.Lmpm_ret:
    add     rsp, 40
    ret

# Helper: jit_uses_bvar(edi = expr, esi = target_idx) -> eax (1 if BVar(target_idx) appears free)
jit_uses_bvar:
    mov     rax, rdi
    shl     rax, 5
    cmp     esi, [r15 + rax + EXPR_ARENA_J + 24]            # target_idx >= loose_bvar_range?
    jae     .Liub_no0
    mov     ecx, [r15 + rax + EXPR_ARENA_J]
    cmp     ecx, EXPR_BVAR_J
    jne     .Liub_chk_mdata
    cmp     esi, [r15 + rax + EXPR_ARENA_J + 4]
    je      .Liub_yes0
.Liub_no0:
    xor     eax, eax
    ret
.Liub_yes0:
    mov     eax, 1
    ret
.Liub_chk_mdata:
    cmp     ecx, EXPR_MDATA_J
    jne     .Liub_chk_proj
    mov     edi, [r15 + rax + EXPR_ARENA_J + 8]
    jmp     jit_uses_bvar
.Liub_chk_proj:
    cmp     ecx, EXPR_PROJ_J
    jne     .Liub_chk_app
    mov     edi, [r15 + rax + EXPR_ARENA_J + 12]
    jmp     jit_uses_bvar
.Liub_chk_app:
    cmp     ecx, EXPR_APP_J
    jne     .Liub_chk_lam
    push    rbx
    push    r12
    mov     ebx, [r15 + rax + EXPR_ARENA_J + 8]             # arg
    mov     r12d, esi
    mov     edi, [r15 + rax + EXPR_ARENA_J + 4]             # fn
    call    jit_uses_bvar
    test    eax, eax
    jnz     .Liub_ret1
    mov     edi, ebx
    mov     esi, r12d
    call    jit_uses_bvar
    pop     r12
    pop     rbx
    ret
.Liub_ret1:
    mov     eax, 1
    pop     r12
    pop     rbx
    ret
.Liub_chk_lam:
    cmp     ecx, EXPR_LAM_J
    je      .Liub_binder
    cmp     ecx, EXPR_FORALL_J
    je      .Liub_binder
    cmp     ecx, EXPR_LET_J
    jne     .Liub_no0
    push    rbx
    push    r12
    mov     ebx, [r15 + rax + EXPR_ARENA_J + 16]            # body
    mov     r12d, esi
    mov     edi, [r15 + rax + EXPR_ARENA_J + 12]            # val
    call    jit_uses_bvar
    test    eax, eax
    jnz     .Liub_ret1
    mov     edi, ebx
    lea     esi, [r12d + 1]
    call    jit_uses_bvar
    pop     r12
    pop     rbx
    ret
.Liub_binder:
    mov     edi, [r15 + rax + EXPR_ARENA_J + 12]            # body
    inc     esi
    jmp     jit_uses_bvar

# Helper: check if expr (edi) is Nat.mul (BVar 0) factor OR Nat.mul factor (BVar 0)
# with !jit_uses_bvar(factor, 0). Returns eax = 1 (edx = factor_expr) if yes, else 0.
jit_match_mul_ih_pure:
    push    rbx
    sub     rsp, 40
    mov     esi, [rip + g_name_Nat_mul]
    mov     edx, 2
    mov     rcx, rsp
    call    jit_match_const_app
    test    eax, eax
    jz      .Lmmip_no
    # Check arg[0] == BVar 0 (factor = arg[1]) or arg[1] == BVar 0 (factor = arg[0])
    mov     ebx, [rsp + 4]
    mov     r8d, [rsp]
    call    .Lmmip_is_bv0
    je      .Lmmip_chk_fac
    mov     ebx, [rsp]
    mov     r8d, [rsp + 4]
    call    .Lmmip_is_bv0
    jne     .Lmmip_no
.Lmmip_chk_fac:
    mov     edi, ebx
    xor     esi, esi
    call    jit_uses_bvar
    test    eax, eax
    jnz     .Lmmip_no
    mov     edx, ebx
    mov     eax, 1
    jmp     .Lmmip_ret
.Lmmip_no:
    xor     eax, eax
.Lmmip_ret:
    add     rsp, 40
    pop     rbx
    ret
.Lmmip_is_bv0:
    mov     r9, r8
    shl     r9, 5
    cmp     dword ptr [r15 + r9 + EXPR_ARENA_J], EXPR_BVAR_J
    jne     .Lmmip_bv_ret
    cmp     dword ptr [r15 + r9 + EXPR_ARENA_J + 4], 0
.Lmmip_bv_ret:
    ret

# Helper: check if expr (edi) is:
#   1) Nat.mul ih factor (or symmetric) -> eax=1, edx=factor, ecx=0
#   2) Nat.add (Nat.mul ih factor) addend (or symmetric) -> eax=2, edx=factor, ecx=addend
jit_match_mul_ih:
    push    rbx
    push    r12
    sub     rsp, 40
    mov     ebx, edi
    call    jit_match_mul_ih_pure
    test    eax, eax
    jz      .Lmmi_chk_mac
    xor     ecx, ecx
    jmp     .Lmmi_ret
.Lmmi_chk_mac:
    mov     edi, ebx
    mov     esi, [rip + g_name_Nat_add]
    mov     edx, 2
    mov     rcx, rsp
    call    jit_match_const_app
    test    eax, eax
    jz      .Lmmi_no
    # Try arg[0] = mul_ih, arg[1] = addend; else swap
    mov     edi, [rsp]
    mov     ebx, [rsp + 4]
    call    jit_match_mul_ih_pure
    test    eax, eax
    jnz     .Lmmi_chk_add
    mov     edi, [rsp + 4]
    mov     ebx, [rsp]
    call    jit_match_mul_ih_pure
    test    eax, eax
    jz      .Lmmi_no
.Lmmi_chk_add:
    mov     r12d, edx                   # factor
    mov     edi, ebx
    xor     esi, esi
    call    jit_uses_bvar
    test    eax, eax
    jnz     .Lmmi_no
    mov     edx, r12d
    mov     ecx, ebx
    mov     eax, 2
    jmp     .Lmmi_ret
.Lmmi_no:
    xor     eax, eax
.Lmmi_ret:
    add     rsp, 40
    pop     r12
    pop     rbx
    ret

# Helper: jit_compile_binop_args(edi=arg0, esi=arg1, edx=pop_rcx_flag)
# Compiles arg0 -> push rax -> compiles arg1 -> pop rcx (if edx!=0) or mov rcx,rax; pop rax (if edx==0).
jit_compile_binop_args:
    push    rbx
    push    r12
    mov     ebx, esi
    mov     r12d, edx
    call    jit_compile_expr
    mov     edi, 0x50                   # push rax
    call    jit_emit8
    mov     edi, ebx
    call    jit_compile_expr
    test    r12d, r12d
    jz      .Ljcba_swap
    mov     edi, 0x59                   # pop rcx
    call    jit_emit8
    pop     r12
    pop     rbx
    ret
.Ljcba_swap:
    mov     edi, 0x58C18948             # mov rcx, rax; pop rax
    call    jit_emit32
    pop     r12
    pop     rbx
    ret

# Helper: jit_emit_setcc(edi = setcc_op: 0x94=sete, 0x96=setbe, 0x93=setae)
# Emits: 0F <cc> C0 (setcc al); 0F B6 C0 (movzx eax, al)
jit_emit_setcc:
    shl     edi, 8
    or      edi, 0xC0000F
    call    jit_emit24p
    mov     edi, 0xC0B60F               # movzx eax, al
    jmp     jit_emit24p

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
    mov     edi, [r15 + rax + EXPR_ARENA_J + 4]             # idx
    call    jit_env_lookup
    test    rax, rax
    jz      .Ljce_fail
    mov     r9d, [rax]                                      # kind
    mov     edi, [rax + 4]                                  # val1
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
    mov     edi, ENV_LAM
    mov     esi, r13d
    xor     edx, edx
    call    jit_env_push
    mov     edi, r14d
    call    jit_compile_expr
    call    jit_env_pop
    jmp     .Ljce_done
.Ljce_let_prod:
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
    mov     edi, [r15 + rcx + EXPR_ARENA_J + 4]
    call    jit_env_lookup
    test    rax, rax
    jz      .Ljce_fail
    mov     r10d, [rax]
    mov     edi, [rax + 4 + r13 * 4]
    cmp     r10d, ENV_PAIR_REG
    je      .Ljce_bvar_reg
    cmp     r10d, ENV_PAIR_STACK
    je      .Ljce_bvar_stack
    jmp     .Ljce_fail
.Ljce_proj_mk:
    # 2. Is inner Prod.mk _ _ e0 e1?
    mov     edi, r14d
    call    jit_match_prod_mk
    test    eax, eax
    jz      .Ljce_proj_natrec
    mov     edi, r8d
    test    r13d, r13d
    cmovnz  edi, r9d
    call    jit_compile_expr
    jmp     .Ljce_done
.Ljce_proj_natrec:
    # 3. Is inner a pair-valued Nat.rec?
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

    cmp     edx, EXPR_LAM_J
    je      .Ljce_app_lam
    cmp     edx, EXPR_BVAR_J
    je      .Ljce_app_bvar_lam
    cmp     edx, EXPR_CONST_J
    jne     .Ljce_fail

    mov     r12d, [r15 + rax + EXPR_ARENA_J + 4]            # head_name

    # --- Nat.succ (1 arg) ---
    cmp     r12d, [rip + g_name_Nat_succ]
    jne     .Ljce_app_pred
    cmp     r14d, 1
    jne     .Ljce_fail
    mov     edi, [rbp - 272]
    call    jit_compile_expr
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
    lea     rsi, [rip + .Lb_pred]
    call    jit_emit_blob
    jmp     .Ljce_done

    # --- Nat.add (2 args) ---
.Ljce_app_add:
    cmp     r12d, [rip + g_name_Nat_add]
    jne     .Ljce_app_sub
    cmp     r14d, 2
    jne     .Ljce_fail
    # Fast path 0: iterative left-nested Nat.add constant chain (e.g. sumAcc_5000 at n=0)
    mov     ecx, ebx
    xor     r8, r8
    xor     r9d, r9d
.Ljce_add_chain_lp:
    mov     r10, rcx
    shl     r10, 5
    cmp     dword ptr [r15 + r10 + EXPR_ARENA_J], EXPR_APP_J
    jne     .Ljce_add_chain_end
    mov     r11d, [r15 + r10 + EXPR_ARENA_J + 4]
    mov     edi, [r15 + r10 + EXPR_ARENA_J + 8]
    mov     rax, r11
    shl     rax, 5
    cmp     dword ptr [r15 + rax + EXPR_ARENA_J], EXPR_APP_J
    jne     .Ljce_add_chain_end
    mov     edx, [r15 + rax + EXPR_ARENA_J + 4]
    mov     esi, [r15 + rax + EXPR_ARENA_J + 8]
    mov     rax, rdx
    shl     rax, 5
    cmp     dword ptr [r15 + rax + EXPR_ARENA_J], EXPR_CONST_J
    jne     .Ljce_add_chain_end
    mov     eax, [r15 + rax + EXPR_ARENA_J + 4]
    cmp     eax, [rip + g_name_Nat_add]
    jne     .Ljce_add_chain_end
    mov     rax, rdi
    shl     rax, 5
    mov     edx, [r15 + rax + EXPR_ARENA_J]
    cmp     edx, EXPR_LIT_NAT_J
    je      .Ljce_ac_lit
    cmp     edx, EXPR_APP_J
    jne     .Ljce_add_chain_end
    mov     r10d, [r15 + rax + EXPR_ARENA_J + 4]
    mov     r11d, [r15 + rax + EXPR_ARENA_J + 8]
    mov     rax, r10
    shl     rax, 5
    cmp     dword ptr [r15 + rax + EXPR_ARENA_J], EXPR_CONST_J
    jne     .Ljce_add_chain_end
    mov     eax, [r15 + rax + EXPR_ARENA_J + 4]
    cmp     eax, [rip + g_name_Nat_succ]
    jne     .Ljce_add_chain_end
    mov     rax, r11
    shl     rax, 5
    cmp     dword ptr [r15 + rax + EXPR_ARENA_J], EXPR_LIT_NAT_J
    jne     .Ljce_add_chain_end
    cmp     dword ptr [r15 + rax + EXPR_ARENA_J + 12], 0
    jne     .Ljce_add_chain_end
    cmp     dword ptr [r15 + rax + EXPR_ARENA_J + 8], 0
    jne     .Ljce_add_chain_end
    mov     eax, [r15 + rax + EXPR_ARENA_J + 4]
    add     rax, 1
    jmp     .Ljce_ac_acc
.Ljce_ac_lit:
    cmp     dword ptr [r15 + rax + EXPR_ARENA_J + 12], 0
    jne     .Ljce_add_chain_end
    cmp     dword ptr [r15 + rax + EXPR_ARENA_J + 8], 0
    jne     .Ljce_add_chain_end
    mov     eax, [r15 + rax + EXPR_ARENA_J + 4]
.Ljce_ac_acc:
    add     r8, rax
    jc      .Ljce_add_chain_abort
    mov     ecx, esi
    inc     r9d
    jmp     .Ljce_add_chain_lp
.Ljce_add_chain_end:
    cmp     r9d, 2
    jb      .Ljce_add_chain_abort
    mov     [rbp - 288], r8
    mov     edi, ecx
    call    jit_compile_expr
    mov     rax, [rbp - 288]
    cmp     rax, 0x7FFFFFFF
    ja      .Ljce_ac_add64
    mov     edi, eax
    call    jit_emit_add_rax_imm32
    jmp     .Ljce_done
.Ljce_ac_add64:
    mov     edi, 0xB948                 # movabs rcx, imm64
    call    jit_emit16
    mov     rdi, [rbp - 288]
    call    jit_emit64
    mov     edi, 0xC80148               # add rax, rcx
    call    jit_emit24p
    call    jit_emit_ovf_check
    jmp     .Ljce_done
.Ljce_add_chain_abort:
    # Fast path 1: arg[1] is small LitNat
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
    # Fast paths 2 & 3: arg[0] or arg[1] in hardware register
    mov     edi, [rbp - 272]
    mov     r13d, [rbp - 268]
    call    jit_is_reg_expr
    test    eax, eax
    jnz     .Ljce_add_reg_go
    mov     edi, [rbp - 268]
    mov     r13d, [rbp - 272]
    call    jit_is_reg_expr
    test    eax, eax
    jz      .Ljce_add_stack
.Ljce_add_reg_go:
    mov     [rbp - 280], edx
    mov     edi, r13d
    call    jit_compile_expr
    mov     edi, [rbp - 280]
    call    jit_emit_add_rax_reg
    jmp     .Ljce_done
.Ljce_add_stack:
    mov     edi, [rbp - 272]
    mov     esi, [rbp - 268]
    mov     edx, 1
    call    jit_compile_binop_args
    mov     edi, 0xC80148               # add rax, rcx
    call    jit_emit24p
    call    jit_emit_ovf_check
    jmp     .Ljce_done

    # --- Nat.sub (2 args, saturating) ---
.Ljce_app_sub:
    cmp     r12d, [rip + g_name_Nat_sub]
    jne     .Ljce_app_mul
    cmp     r14d, 2
    jne     .Ljce_fail
    mov     edi, [rbp - 272]
    mov     esi, [rbp - 268]
    xor     edx, edx
    call    jit_compile_binop_args
    lea     rsi, [rip + .Lb_sub]
    call    jit_emit_blob
    jmp     .Ljce_done

    # --- Nat.mul (2 args) ---
.Ljce_app_mul:
    cmp     r12d, [rip + g_name_Nat_mul]
    jne     .Ljce_app_div
    cmp     r14d, 2
    jne     .Ljce_fail
    mov     edi, [rbp - 268]
    mov     r13d, [rbp - 272]
    call    jit_is_small_nat
    test    eax, eax
    jnz     .Ljce_mul_imm
    mov     edi, [rbp - 272]
    mov     r13d, [rbp - 268]
    call    jit_is_small_nat
    test    eax, eax
    jz      .Ljce_mul_gen
.Ljce_mul_imm:
    mov     [rbp - 280], edx
    mov     edi, r13d
    call    jit_compile_expr
    mov     edi, 0xC06948               # imul rax, rax, imm32
    call    jit_emit24p
    mov     edi, [rbp - 280]
    call    jit_emit32
    call    jit_emit_ovf_check
    jmp     .Ljce_done
.Ljce_mul_gen:
    mov     edi, [rbp - 272]
    mov     esi, [rbp - 268]
    mov     edx, 1
    call    jit_compile_binop_args
    mov     edi, 0xE1F748               # mul rcx
    call    jit_emit24p
    call    jit_emit_ovf_check
    jmp     .Ljce_done

    # --- Nat.div (2 args, div-by-0 -> 0) ---
.Ljce_app_div:
    cmp     r12d, [rip + g_name_Nat_div]
    jne     .Ljce_app_mod
    cmp     r14d, 2
    jne     .Ljce_fail
    mov     edi, [rbp - 268]
    call    jit_is_u64_nat
    test    eax, eax
    jz      .Ljce_div_gen
    test    rdx, rdx
    jz      .Ljce_div_gen
    mov     [rbp - 288], rdx
    mov     edi, [rbp - 272]
    call    jit_compile_expr
    mov     rdi, [rbp - 288]
    call    jit_emit_barrett_div
    jmp     .Ljce_done
.Ljce_div_gen:
    mov     edi, [rbp - 272]
    mov     esi, [rbp - 268]
    xor     edx, edx
    call    jit_compile_binop_args
    lea     rsi, [rip + .Lb_div]
    call    jit_emit_blob
    jmp     .Ljce_done

    # --- Nat.mod (2 args, mod-by-0 -> a) ---
.Ljce_app_mod:
    cmp     r12d, [rip + g_name_Nat_mod]
    jne     .Ljce_app_land
    cmp     r14d, 2
    jne     .Ljce_fail
    mov     edi, [rbp - 268]
    call    jit_is_u64_nat
    test    eax, eax
    jz      .Ljce_mod_gen
    test    rdx, rdx
    jz      .Ljce_mod_gen
    mov     [rbp - 288], rdx
    mov     edi, [rbp - 272]
    call    jit_compile_expr
    mov     rdi, [rbp - 288]
    call    jit_emit_barrett_mod
    jmp     .Ljce_done
.Ljce_mod_gen:
    mov     edi, [rbp - 272]
    mov     esi, [rbp - 268]
    xor     edx, edx
    call    jit_compile_binop_args
    lea     rsi, [rip + .Lb_mod]
    call    jit_emit_blob
    jmp     .Ljce_done

    # --- Nat.land / Nat.lor / Nat.xor (2 args) ---
.Ljce_app_land:
    mov     r13d, 0xC82148              # and rax, rcx
    cmp     r12d, [rip + g_name_Nat_land]
    je      .Ljce_bitwise
    mov     r13d, 0xC80948              # or rax, rcx
    cmp     r12d, [rip + g_name_Nat_lor]
    je      .Ljce_bitwise
    mov     r13d, 0xC83148              # xor rax, rcx
    cmp     r12d, [rip + g_name_Nat_xor]
    jne     .Ljce_app_shr
.Ljce_bitwise:
    cmp     r14d, 2
    jne     .Ljce_fail
    mov     edi, [rbp - 272]
    mov     esi, [rbp - 268]
    mov     edx, 1
    call    jit_compile_binop_args
    mov     edi, r13d
    call    jit_emit24p
    jmp     .Ljce_done

    # --- Nat.shiftRight / Nat.shiftLeft (2 args) ---
.Ljce_app_shr:
    lea     r13, [rip + .Lb_shr]
    cmp     r12d, [rip + g_name_Nat_shiftRight]
    je      .Ljce_shift_go
    lea     r13, [rip + .Lb_shl]
    cmp     r12d, [rip + g_name_Nat_shiftLeft]
    jne     .Ljce_app_beq
.Ljce_shift_go:
    cmp     r14d, 2
    jne     .Ljce_fail
    mov     edi, [rbp - 272]
    mov     esi, [rbp - 268]
    xor     edx, edx
    call    jit_compile_binop_args
    mov     rsi, r13
    call    jit_emit_blob
    jmp     .Ljce_done

    # --- Nat.beq / Nat.ble (2 args, imm32 fast paths) ---
.Ljce_app_beq:
    cmp     r12d, [rip + g_name_Nat_beq]
    je      .Ljce_cmp_beq
    cmp     r12d, [rip + g_name_Nat_ble]
    jne     .Ljce_app_boolrec
    mov     r13d, 0x96                  # setbe (for arg0 <= imm and gen)
    mov     r12d, 0x93                  # setae (for imm <= arg1)
    jmp     .Ljce_cmp_go
.Ljce_cmp_beq:
    mov     r13d, 0x94                  # sete
    mov     r12d, 0x94                  # sete
.Ljce_cmp_go:
    cmp     r14d, 2
    jne     .Ljce_fail
    mov     edi, [rbp - 268]
    call    jit_is_small_nat
    test    eax, eax
    jz      .Ljce_cmp_chk0
    mov     [rbp - 280], edx
    mov     edi, [rbp - 272]
    call    jit_compile_expr
    jmp     .Ljce_cmp_imm
.Ljce_cmp_chk0:
    mov     edi, [rbp - 272]
    call    jit_is_small_nat
    test    eax, eax
    jz      .Ljce_cmp_gen
    mov     [rbp - 280], edx
    mov     r13d, r12d
    mov     edi, [rbp - 268]
    call    jit_compile_expr
.Ljce_cmp_imm:
    mov     edi, 0x3D48                 # cmp rax, imm32
    call    jit_emit16
    mov     edi, [rbp - 280]
    call    jit_emit32
    mov     edi, r13d
    call    jit_emit_setcc
    jmp     .Ljce_done
.Ljce_cmp_gen:
    mov     edi, [rbp - 272]
    mov     esi, [rbp - 268]
    mov     edx, 1
    call    jit_compile_binop_args
    mov     edi, 0xC13948               # cmp rcx, rax
    call    jit_emit24p
    mov     edi, r13d
    call    jit_emit_setcc
    jmp     .Ljce_done

    # --- Bool.rec motive f_case t_case cond (4 args, branchless cmov when pure!) ---
.Ljce_app_boolrec:
    cmp     r12d, [rip + g_name_Bool_rec]
    jne     .Ljce_app_dec_false
    cmp     r14d, 4
    jne     .Ljce_fail
    mov     edi, [rbp - 268]            # f_case
    xor     esi, esi
    call    jit_is_branchless_expr
    test    eax, eax
    jz      .Ljce_br_branching
    mov     edi, [rbp - 264]            # t_case
    xor     esi, esi
    call    jit_is_branchless_expr
    test    eax, eax
    jz      .Ljce_br_branching
    # Branchless fast-path A: f_case is 0 / Bool.false
    mov     edi, [rbp - 268]
    call    jit_is_zero_or_false
    test    eax, eax
    jz      .Ljce_br_chk_t1
    mov     edi, [rbp - 260]
    call    jit_compile_expr
    mov     edi, 0x50
    call    jit_emit8
    mov     edi, [rbp - 264]
    call    jit_compile_expr
    lea     rsi, [rip + .Lb_br_f0]
    call    jit_emit_blob
    jmp     .Ljce_done
.Ljce_br_chk_t1:
    # Branchless fast-path B: t_case is 1 / Bool.true
    mov     edi, [rbp - 264]
    call    jit_is_one_or_true
    test    eax, eax
    jz      .Ljce_br_cmov_gen
    mov     edi, [rbp - 260]
    call    jit_compile_expr
    mov     edi, 0x50
    call    jit_emit8
    mov     edi, [rbp - 268]
    call    jit_compile_expr
    lea     rsi, [rip + .Lb_br_t1]
    call    jit_emit_blob
    jmp     .Ljce_done
.Ljce_br_cmov_gen:
    mov     edi, [rbp - 260]
    call    jit_compile_expr
    mov     edi, 0x50
    call    jit_emit8
    mov     edi, [rbp - 268]
    call    jit_compile_expr
    mov     edi, 0x50
    call    jit_emit8
    mov     edi, [rbp - 264]
    call    jit_compile_expr
    lea     rsi, [rip + .Lb_br_cmov]
    call    jit_emit_blob
    jmp     .Ljce_done
.Ljce_br_branching:
    mov     edi, [rbp - 260]
    call    jit_compile_expr
    mov     edi, 0xC08548               # test rax, rax
    call    jit_emit24p
    mov     edi, 0x850F                 # jnz rel32
    call    jit_emit16
    mov     r12, [rip + g_jit_ptr]
    xor     edi, edi
    call    jit_emit32
    mov     edi, [rbp - 268]
    call    jit_compile_expr
    mov     edi, 0xE9                   # jmp rel32
    call    jit_emit8
    mov     r13, [rip + g_jit_ptr]
    xor     edi, edi
    call    jit_emit32
    mov     rdi, r12
    call    jit_patch_rel32
    mov     edi, [rbp - 264]
    call    jit_compile_expr
    mov     rdi, r13
    call    jit_patch_rel32
    jmp     .Ljce_done

    # --- Decidable.isFalse / Decidable.isTrue (2 args -> 0 / 1) ---
.Ljce_app_dec_false:
    cmp     r12d, [rip + g_name_Decidable_isFalse]
    jne     .Ljce_app_dec_true
    cmp     r14d, 2
    jne     .Ljce_fail
    jmp     .Ljce_const_zero
.Ljce_app_dec_true:
    cmp     r12d, [rip + g_name_Decidable_isTrue]
    jne     .Ljce_app_decrec
    cmp     r14d, 2
    jne     .Ljce_fail
    jmp     .Ljce_const_one

    # --- Decidable.rec p motive (fun h => f_body) (fun h => t_body) inst (5 args) ---
.Ljce_app_decrec:
    cmp     r12d, [rip + g_name_Decidable_rec]
    jne     .Ljce_app_natrec
    cmp     r14d, 5
    jne     .Ljce_fail
    mov     edi, [rbp - 264]
    mov     esi, 1
    call    jit_peel_lams
    test    eax, eax
    jz      .Ljce_fail
    mov     [rbp - 280], eax
    mov     edi, [rbp - 260]
    mov     esi, 1
    call    jit_peel_lams
    test    eax, eax
    jz      .Ljce_fail
    mov     [rbp - 284], eax
    mov     edi, [rbp - 256]
    call    jit_compile_expr
    mov     edi, 0x50
    call    jit_emit8
    mov     edi, ENV_FORBIDDEN
    xor     esi, esi
    xor     edx, edx
    call    jit_env_push
    mov     edi, [rbp - 280]
    call    jit_compile_expr
    mov     edi, 0x50
    call    jit_emit8
    mov     edi, [rbp - 284]
    call    jit_compile_expr
    call    jit_env_pop
    lea     rsi, [rip + .Lb_br_cmov]
    call    jit_emit_blob
    jmp     .Ljce_done

    # --- Nat.rec motive zero_case succ_case n [init_acc] (4 or 5 args) ---
.Ljce_app_natrec:
    cmp     r12d, [rip + g_name_Nat_rec]
    jne     .Ljce_app_listrec
    cmp     r14d, 4
    je      .Ljce_natrec_4
    cmp     r14d, 5
    jne     .Ljce_fail
    mov     edi, [rbp - 268]            # zero_case (arg[1])
    mov     esi, [rbp - 264]            # succ_case (arg[2])
    mov     edx, [rbp - 260]            # n_expr (arg[3])
    mov     ecx, [rbp - 256]            # init_acc (arg[4])
    call    jit_compile_natrec_ho
    jmp     .Ljce_done
.Ljce_natrec_4:
    mov     edi, [rbp - 268]            # zero_case (arg[1])
    mov     esi, [rbp - 264]            # succ_case (arg[2])
    mov     edx, [rbp - 260]            # n_expr (arg[3])
    call    jit_compile_natrec_scalar
    jmp     .Ljce_done

    # --- List.rec alpha motive nil_case cons_case xs [init_acc] (5 or 6 args) ---
.Ljce_app_listrec:
    cmp     r12d, [rip + g_name_List_rec]
    jne     .Ljce_app_def_inline
    cmp     r14d, 5
    je      .Ljce_listrec_5
    cmp     r14d, 6
    jne     .Ljce_fail
    mov     edi, [rbp - 264]            # nil_case (arg[2])
    mov     esi, [rbp - 260]            # cons_case (arg[3])
    mov     edx, [rbp - 256]            # list_expr (arg[4])
    mov     ecx, [rbp - 252]            # init_acc (arg[5])
    call    jit_compile_listrec_ho
    jmp     .Ljce_done
.Ljce_listrec_5:
    mov     edi, [rbp - 264]            # nil_case (arg[2])
    mov     esi, [rbp - 260]            # cons_case (arg[3])
    mov     edx, [rbp - 256]            # list_expr (arg[4])
    call    jit_compile_listrec_scalar
    jmp     .Ljce_done

    # --- Small-Def Inlining: App(Const(DECL_DEF), arg0..arg_{k-1}) ---
    # Unfolds non-recursive transparent DECL_DEF (lparams_len==0, 1<=argc<=8, depth<8)
    # e.g., Bool.and, Bool.or, isAlphanum, bvStep, Decidable.decide!
.Ljce_app_def_inline:
    cmp     dword ptr [rip + g_jit_inline_depth], 8
    jae     .Ljce_fail
    cmp     r14d, 1
    jb      .Ljce_fail
    cmp     r14d, 8
    ja      .Ljce_fail
    mov     edi, r12d
    call    env_find
    test    eax, eax
    jz      .Ljce_fail
    mov     rcx, rax
    shl     rcx, 6
    cmp     dword ptr [r15 + rcx + DECL_ARENA_J], 2         # DECL_DEF
    jne     .Ljce_fail
    cmp     dword ptr [r15 + rcx + DECL_ARENA_J + 12], 0    # lparams_len == 0
    jne     .Ljce_fail
    mov     eax, [r15 + rcx + DECL_ARENA_J + 20]            # decl.value
    test    eax, eax
    jz      .Ljce_fail
    # Verify decl.value is closed (loose_bvar_range == 0)
    mov     rdx, rax
    shl     rdx, 5
    cmp     dword ptr [r15 + rdx + EXPR_ARENA_J + 24], 0
    jne     .Ljce_fail
    # Peel r14d leading Lam wrappers -> inner_body
    mov     edi, eax
    mov     esi, r14d
    call    jit_peel_lams
    test    eax, eax
    jz      .Ljce_fail
    mov     [rbp - 284], eax            # inner_body
    mov     eax, [rip + g_jit_next_slot]
    mov     [rbp - 280], eax            # saved_next_slot
    # Compile each arg[0..r14d-1] in caller's env, storing (kind, val) at [rbp - 240 + i*8]
    xor     ebx, ebx
.Ljce_di_arg_lp:
    cmp     ebx, r14d
    jae     .Ljce_di_push_lp_init
    mov     r12d, [rbp - 272 + rbx * 4]
    mov     rax, r12
    shl     rax, 5
    mov     ecx, [r15 + rax + EXPR_ARENA_J]
    cmp     ecx, EXPR_LAM_J
    je      .Ljce_di_arg_lam
    cmp     ecx, EXPR_SORT_J
    je      .Ljce_di_arg_forb
    cmp     ecx, EXPR_FORALL_J
    je      .Ljce_di_arg_forb
    mov     rax, [rip + g_jit_ptr]
    mov     [rbp - 296], rax
    mov     edi, r12d
    call    jit_compile_expr
    cmp     dword ptr [rip + g_jit_err], 0
    jne     .Ljce_di_arg_rewind
    mov     r13d, [rip + g_jit_next_slot]
    add     dword ptr [rip + g_jit_next_slot], 8
    cmp     r13d, 280
    ja      .Ljce_di_slot_oom
    mov     edi, r13d
    call    jit_emit_store_slot
    mov     dword ptr [rbp - 240 + rbx * 8], ENV_STACK
    mov     [rbp - 240 + rbx * 8 + 4], r13d
    jmp     .Ljce_di_arg_next
.Ljce_di_arg_rewind:
    mov     rax, [rbp - 296]
    mov     [rip + g_jit_ptr], rax
    mov     dword ptr [rip + g_jit_err], 0
.Ljce_di_arg_forb:
    mov     dword ptr [rbp - 240 + rbx * 8], ENV_FORBIDDEN
    mov     dword ptr [rbp - 240 + rbx * 8 + 4], 0
    jmp     .Ljce_di_arg_next
.Ljce_di_arg_lam:
    mov     dword ptr [rbp - 240 + rbx * 8], ENV_LAM
    mov     [rbp - 240 + rbx * 8 + 4], r12d
.Ljce_di_arg_next:
    inc     ebx
    jmp     .Ljce_di_arg_lp
.Ljce_di_push_lp_init:
    xor     ebx, ebx
.Ljce_di_push_lp:
    cmp     ebx, r14d
    jae     .Ljce_di_compile_body
    mov     edi, [rbp - 240 + rbx * 8]
    mov     esi, [rbp - 240 + rbx * 8 + 4]
    xor     edx, edx
    call    jit_env_push
    inc     ebx
    jmp     .Ljce_di_push_lp
.Ljce_di_compile_body:
    inc     dword ptr [rip + g_jit_inline_depth]
    mov     edi, [rbp - 284]
    call    jit_compile_expr
    dec     dword ptr [rip + g_jit_inline_depth]
    mov     edi, r14d
    call    jit_env_pop_n
    mov     eax, [rbp - 280]
    mov     [rip + g_jit_next_slot], eax
    jmp     .Ljce_done
.Ljce_di_slot_oom:
    mov     eax, [rbp - 280]
    mov     [rip + g_jit_next_slot], eax
    jmp     .Ljce_fail

    # --- App(BVar -> ENV_LAM or ENV_IH_FN, arg) ---
.Ljce_app_bvar_lam:
    cmp     r14d, 1
    jne     .Ljce_fail
    mov     edi, [r15 + rax + EXPR_ARENA_J + 4]
    call    jit_env_lookup
    test    rax, rax
    jz      .Ljce_fail
    mov     r9d, [rax]
    cmp     r9d, ENV_LAM
    je      .Ljce_bvar_is_lam
    cmp     r9d, ENV_IH_FN
    jne     .Ljce_fail
    mov     r10d, [rax + 4]             # reg_id
    mov     r11d, [rax + 8]             # expected_x_env_idx
    mov     eax, [rbp - 272]
    shl     rax, 5
    cmp     dword ptr [r15 + rax + EXPR_ARENA_J], EXPR_BVAR_J
    jne     .Ljce_fail
    mov     edi, [r15 + rax + EXPR_ARENA_J + 4]
    call    jit_env_lookup
    test    rax, rax
    jz      .Ljce_fail
    cmp     edx, r11d
    jne     .Ljce_fail
    mov     edi, r10d
    call    jit_emit_mov_rax_reg
    jmp     .Ljce_done
.Ljce_bvar_is_lam:
    mov     r13d, [rax + 4]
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
    # General beta-redex with O(1)-stack tail-beta loop for closed inner lambdas (e.g. betaSubst_500)!
    mov     edi, [rbp - 272]
    call    jit_compile_expr
    # Fast-path in-register folding while cur_body == App(closed_lam, Nat.add (BVar 0) small_nat)
    xor     r14, r14                    # accumulated constant addend
.Ljce_bt_fold:
    mov     rax, r12
    shl     rax, 5
    cmp     dword ptr [r15 + rax + EXPR_ARENA_J], EXPR_APP_J
    jne     .Ljce_bt_fold_done
    mov     ecx, [r15 + rax + EXPR_ARENA_J + 4]             # inner_fn
    mov     edx, [r15 + rax + EXPR_ARENA_J + 8]             # next_arg
    mov     r8, rcx
    shl     r8, 5
    cmp     dword ptr [r15 + r8 + EXPR_ARENA_J], EXPR_LAM_J
    jne     .Ljce_bt_fold_done
    cmp     dword ptr [r15 + r8 + EXPR_ARENA_J + 24], 0     # closed?
    jne     .Ljce_bt_fold_done
    # Check next_arg == App(App(Const(Nat.add), BVar 0), small_nat)
    mov     r9, rdx
    shl     r9, 5
    cmp     dword ptr [r15 + r9 + EXPR_ARENA_J], EXPR_APP_J
    jne     .Ljce_bt_fold_done
    mov     r10d, [r15 + r9 + EXPR_ARENA_J + 4]             # App(Nat.add, BVar 0)
    mov     edi, [r15 + r9 + EXPR_ARENA_J + 8]              # k_expr
    mov     r11, r10
    shl     r11, 5
    cmp     dword ptr [r15 + r11 + EXPR_ARENA_J], EXPR_APP_J
    jne     .Ljce_bt_fold_done
    mov     eax, [r15 + r11 + EXPR_ARENA_J + 4]             # head
    mov     esi, [r15 + r11 + EXPR_ARENA_J + 8]             # arg0
    mov     r9, rax
    shl     r9, 5
    cmp     dword ptr [r15 + r9 + EXPR_ARENA_J], EXPR_CONST_J
    jne     .Ljce_bt_fold_done
    mov     eax, [r15 + r9 + EXPR_ARENA_J + 4]
    cmp     eax, [rip + g_name_Nat_add]
    jne     .Ljce_bt_fold_done
    mov     r9, rsi
    shl     r9, 5
    cmp     dword ptr [r15 + r9 + EXPR_ARENA_J], EXPR_BVAR_J
    jne     .Ljce_bt_fold_done
    cmp     dword ptr [r15 + r9 + EXPR_ARENA_J + 4], 0
    jne     .Ljce_bt_fold_done
    push    r8
    call    jit_is_small_nat
    pop     r8
    test    eax, eax
    jz      .Ljce_bt_fold_done
    # Accumulate edx into r14 (abort fold if > 0x7FFFFFFF)
    mov     eax, edx
    add     rax, r14
    cmp     rax, 0x7FFFFFFF
    ja      .Ljce_bt_fold_done
    mov     r14, rax
    mov     r12d, [r15 + r8 + EXPR_ARENA_J + 12]            # cur_body = inner_lam.body
    jmp     .Ljce_bt_fold
.Ljce_bt_fold_done:
    test    r14, r14
    jz      .Ljce_bt_chk_id
    mov     edi, r14d
    call    jit_emit_add_rax_imm32
.Ljce_bt_chk_id:
    # If cur_body is BVar 0, result is ALREADY in rax (zero stack spill!)
    mov     rax, r12
    shl     rax, 5
    cmp     dword ptr [r15 + rax + EXPR_ARENA_J], EXPR_BVAR_J
    jne     .Ljce_bt_spill
    cmp     dword ptr [r15 + rax + EXPR_ARENA_J + 4], 0
    je      .Ljce_done
.Ljce_bt_spill:
    mov     r13d, [rip + g_jit_next_slot]
    add     dword ptr [rip + g_jit_next_slot], 8
    cmp     r13d, 280
    ja      .Ljce_beta_slot_oom
    mov     edi, ENV_STACK
    mov     esi, r13d
    xor     edx, edx
    call    jit_env_push
.Ljce_beta_tail_lp:
    cmp     dword ptr [rip + g_jit_err], 0
    jne     .Ljce_beta_tail_done
    mov     edi, r13d
    call    jit_emit_store_slot
    # Check if cur body (r12d) == App(inner_lam, next_arg) with inner_lam closed Lam!
    mov     rax, r12
    shl     rax, 5
    cmp     dword ptr [r15 + rax + EXPR_ARENA_J], EXPR_APP_J
    jne     .Ljce_beta_tail_final
    mov     ecx, [r15 + rax + EXPR_ARENA_J + 4]             # inner_fn
    mov     r14d, [r15 + rax + EXPR_ARENA_J + 8]            # next_arg
    mov     rdx, rcx
    shl     rdx, 5
    cmp     dword ptr [r15 + rdx + EXPR_ARENA_J], EXPR_LAM_J
    jne     .Ljce_beta_tail_final
    cmp     dword ptr [r15 + rdx + EXPR_ARENA_J + 24], 0    # inner_lam loose_bvar_range == 0?
    jne     .Ljce_beta_tail_final
    # Outer var is DEAD after next_arg! Compile next_arg -> rax, reuse slot r13d for inner_lam!
    mov     r12d, [r15 + rdx + EXPR_ARENA_J + 12]           # cur_body = inner_lam.body
    mov     edi, r14d
    call    jit_compile_expr
    jmp     .Ljce_beta_tail_lp
.Ljce_beta_tail_final:
    mov     edi, r12d
    call    jit_compile_expr
.Ljce_beta_tail_done:
    call    jit_env_pop
    sub     dword ptr [rip + g_jit_next_slot], 8
    jmp     .Ljce_done
.Ljce_beta_slot_oom:
    sub     dword ptr [rip + g_jit_next_slot], 8
    jmp     .Ljce_fail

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

# Helper: jit_emit_n_to_r12(edi = n_expr): loads n into r12 (from rdi if param_mode, else compile n_expr)
jit_emit_n_to_r12:
    cmp     dword ptr [rip + g_jit_param_mode], 0
    je      .Ljentr_expr
    mov     dword ptr [rip + g_jit_param_mode], 0
    mov     edi, 0xFC8949               # mov r12, rdi
    jmp     jit_emit24p
.Ljentr_expr:
    call    jit_compile_expr
    mov     edi, 0xC48949               # mov r12, rax
    jmp     jit_emit24p

# =============================================================================
# REGISTER-ALLOCATED Nat.rec SCALAR LOOP COMPILER
# jit_compile_natrec_scalar(edi = zero_case, esi = succ_case, edx = n_expr)
# Uses: r12 = limit (n), rbx = counter (i = 0..n-1), r13 = ih_lo, r14 = ih_hi
# Automatically upgrades to exact 256-bit (r9:r8:r14:r13) when step is `Nat.mul ih f`!
# =============================================================================
jit_compile_natrec_scalar:
    cmp     dword ptr [rip + g_jit_in_loop], 0
    jne     .Lnrs_nested_fail
    push    rbp
    mov     rbp, rsp
    push    rbx
    push    r12
    push    r13
    push    r14
    sub     rsp, 48
    mov     dword ptr [rip + g_jit_in_loop], 1

    mov     [rbp - 40], edi             # zero_case
    mov     [rbp - 44], esi             # succ_case
    mov     [rbp - 48], edx             # n_expr

    # Expect succ_case = Lam(n, _, Lam(ih, _, step_body))
    mov     edi, esi
    mov     esi, 2
    call    jit_peel_lams
    test    eax, eax
    jz      .Lnrs_fail
    mov     r12d, eax                   # r12d = step_body

    mov     edi, [rbp - 48]
    call    jit_emit_n_to_r12

    # Compile zero_case -> mov r13, rax
    mov     edi, [rbp - 40]
    call    jit_compile_expr
    mov     edi, 0xC58949               # mov r13, rax
    call    jit_emit24p

    # Check if step_body matches `Nat.mul (BVar 0) factor` -> 256-bit mul loop!
    mov     edi, r12d
    call    jit_match_mul_ih
    test    eax, eax
    jnz     .Lnrs_mul128

    # --- Standard 64-bit scalar loop ---
    call    jit_emit_loop_hdr
    mov     rbx, rax                    # patch_done
    mov     r13, [rip + g_jit_ptr]      # loop_top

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

    mov     edi, 2
    call    jit_env_pop_n

    mov     edi, 0xC58949               # mov r13, rax
    call    jit_emit24p
    mov     rdi, r13
    mov     rsi, rbx
    call    jit_emit_loop_end
    mov     edi, 0xE8894C               # mov rax, r13
    call    jit_emit24p
    jmp     .Lnrs_done

.Lnrs_mul128:
    # 256-bit (4-limb) register carry-chain loop: (r9:r8:r14:r13), r11d=ovf (>256b)
    mov     [rbp - 52], edx             # factor_expr
    mov     [rbp - 56], ecx             # addend_expr (0 if none)
    mov     dword ptr [rip + g_jit_ret_u128], 1
    lea     rsi, [rip + .Lb_m256_zero]
    call    jit_emit_blob

    mov     dword ptr [rbp - 60], 0     # is_const_factor = 0
    cmp     dword ptr [rbp - 56], 0
    jne     .Lnrs_m256_loop_hdr
    mov     edi, [rbp - 52]
    call    jit_is_u64_nat
    test    eax, eax
    jz      .Lnrs_m256_loop_hdr
    mov     dword ptr [rbp - 60], 1
    push    rdx
    mov     rax, 0xFFFFFFFF
    cmp     rdx, rax
    ja      .Lnrs_m256_r10_64
    mov     edi, 0xBA41                 # mov r10d, imm32
    call    jit_emit16
    pop     rdi
    call    jit_emit32
    jmp     .Lnrs_m256_loop_hdr
.Lnrs_m256_r10_64:
    mov     edi, 0xBA49                 # movabs r10, imm64
    call    jit_emit16
    pop     rdi
    call    jit_emit64

.Lnrs_m256_loop_hdr:
    call    jit_emit_loop_hdr
    mov     rbx, rax                    # patch_done
    mov     r13, [rip + g_jit_ptr]      # loop_top
    cmp     dword ptr [rbp - 60], 0
    jne     .Lnrs_m256_body_const

    # Dynamic factor / MAC: save r8, r9 across jit_compile_expr
    mov     edi, 0x51415041             # push r8; push r9
    call    jit_emit32
    mov     edi, ENV_REG
    xor     esi, esi
    xor     edx, edx
    call    jit_env_push
    mov     edi, ENV_FORBIDDEN
    xor     esi, esi
    xor     edx, edx
    call    jit_env_push

    mov     edi, [rbp - 52]
    call    jit_compile_expr
    mov     edi, 0x50                   # push rax (factor)
    call    jit_emit8
    cmp     dword ptr [rbp - 56], 0
    je      .Lnrs_m256_no_addend
    mov     edi, [rbp - 56]
    call    jit_compile_expr
    mov     edi, 0xC68948               # mov rsi, rax (addend)
    call    jit_emit24p
.Lnrs_m256_no_addend:
    mov     edi, 2
    call    jit_env_pop_n
    mov     edi, 0x59415A41             # pop r10; pop r9
    call    jit_emit32
    mov     edi, 0x5841                 # pop r8
    call    jit_emit16

.Lnrs_m256_body_const:
    # Limb 0: mov rax, r13; mul r10
    mov     edi, 0xE8894C
    call    jit_emit24p
    mov     edi, 0xE2F749
    call    jit_emit24p
    cmp     dword ptr [rbp - 56], 0
    je      .Lnrs_m256_l0_store
    mov     edi, 0xF00148               # add rax, rsi
    call    jit_emit24p
    mov     edi, 0x00D28348             # adc rdx, 0
    call    jit_emit32
.Lnrs_m256_l0_store:
    mov     edi, 0xC58949               # mov r13, rax
    call    jit_emit24p
    mov     edi, 0xD18948               # mov rcx, rdx
    call    jit_emit24p

    # Limbs 1, 2, 3 + >256-bit overflow latch
    lea     rsi, [rip + .Lb_m256_limbs123]
    call    jit_emit_blob

    mov     rdi, r13
    mov     rsi, rbx
    call    jit_emit_loop_end
    mov     edi, 0xE8894C               # mov rax, r13
    call    jit_emit24p
    mov     edi, 0xF2894C               # mov rdx, r14
    call    jit_emit24p
    jmp     .Lnrs_done

.Lnrs_fail:
    mov     dword ptr [rip + g_jit_err], 1
.Lnrs_done:
    mov     dword ptr [rip + g_jit_in_loop], 0
    add     rsp, 48
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    pop     rbp
    ret
.Lnrs_nested_fail:
    mov     dword ptr [rip + g_jit_err], 1
    ret

# =============================================================================
# UNBOXED PAIR-VALUED Nat.rec LOOP COMPILER (e.g., Fibonacci via Prod)
# =============================================================================
jit_compile_natrec_pair:
    push    rbp
    mov     rbp, rsp
    sub     rsp, 48
    mov     [rbp - 36], esi
    mov     esi, [rip + g_name_Nat_rec]
    mov     edx, 4
    lea     rcx, [rbp - 32]
    call    jit_match_const_app
    test    eax, eax
    jz      .Lnrp_wfail
    mov     edi, [rbp - 28]             # zero_case
    mov     esi, [rbp - 24]             # succ_case
    mov     edx, [rbp - 20]             # n_expr
    mov     ecx, [rbp - 36]             # proj_idx
    call    jit_compile_natrec_pair_core
    jmp     .Lnrp_wret
.Lnrp_wfail:
    mov     dword ptr [rip + g_jit_err], 1
.Lnrp_wret:
    add     rsp, 48
    pop     rbp
    ret

# jit_compile_natrec_pair_core(edi=zero_case, esi=succ_case, edx=n_expr, ecx=proj_idx)
jit_compile_natrec_pair_core:
    push    rbp
    mov     rbp, rsp
    push    rbx
    push    r12
    push    r13
    push    r14
    sub     rsp, 64

    mov     [rbp - 40], edi
    mov     [rbp - 44], esi
    mov     [rbp - 48], edx
    mov     [rbp - 52], ecx

    call    jit_match_prod_mk
    test    eax, eax
    jz      .Lnrp_fail
    mov     [rbp - 56], r8d             # a0
    mov     [rbp - 60], r9d             # b0

    mov     edi, [rbp - 44]
    mov     esi, 2
    call    jit_peel_lams
    test    eax, eax
    jz      .Lnrp_fail
    mov     edi, eax
    call    jit_match_prod_mk
    test    eax, eax
    jz      .Lnrp_fail
    mov     [rbp - 64], r8d             # e0
    mov     [rbp - 68], r9d             # e1

    mov     edi, [rbp - 48]
    call    jit_emit_n_to_r12

    mov     edi, [rbp - 56]
    call    jit_compile_expr
    mov     edi, 0xC58949               # mov r13, rax
    call    jit_emit24p
    mov     edi, [rbp - 60]
    call    jit_compile_expr
    mov     edi, 0xC68949               # mov r14, rax
    call    jit_emit24p

    call    jit_emit_loop_hdr
    mov     rbx, rax                    # patch_done
    mov     r13, [rip + g_jit_ptr]      # loop_top

    mov     edi, ENV_REG
    xor     esi, esi
    xor     edx, edx
    call    jit_env_push
    mov     edi, ENV_PAIR_REG
    mov     esi, 2
    mov     edx, 3
    call    jit_env_push

    mov     edi, [rbp - 64]
    call    jit_compile_expr
    mov     edi, 0x50                   # push rax
    call    jit_emit8
    mov     edi, [rbp - 68]
    call    jit_compile_expr
    mov     edi, 0xC68949               # mov r14, rax
    call    jit_emit24p
    mov     edi, 0x5D41                 # pop r13
    call    jit_emit16

    mov     edi, 2
    call    jit_env_pop_n

    mov     rdi, r13
    mov     rsi, rbx
    call    jit_emit_loop_end

    mov     edi, 2
    cmp     dword ptr [rbp - 52], 0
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
# HIGHER-ORDER / ACCUMULATOR Nat.rec COMPILER (motive = fun _ => Nat -> Nat)
# =============================================================================
jit_compile_natrec_ho:
    push    rbp
    mov     rbp, rsp
    push    rbx
    push    r12
    push    r13
    push    r14
    sub     rsp, 48

    mov     [rbp - 40], edi             # zero_case
    mov     [rbp - 44], esi             # succ_case
    mov     [rbp - 48], edx             # n_expr
    mov     [rbp - 52], ecx             # init_acc

    # Expect zero_case = Lam(acc, _, z_body), succ_case = Lam(k, Lam(ih, Lam(acc, s_body)))
    mov     esi, 1
    call    jit_peel_lams
    test    eax, eax
    jz      .Lnrho_fail
    mov     [rbp - 56], eax             # z_body

    mov     edi, [rbp - 44]
    mov     esi, 3
    call    jit_peel_lams
    test    eax, eax
    jz      .Lnrho_fail
    mov     r12d, eax                   # s_body
    mov     [rbp - 60], r12d

    # Check Pattern 2 (tail-recursive accumulator): s_body == App(BVar 1, new_acc)
    mov     rax, r12
    shl     rax, 5
    cmp     dword ptr [r15 + rax + EXPR_ARENA_J], EXPR_APP_J
    jne     .Lnrho_pat1
    mov     ecx, [r15 + rax + EXPR_ARENA_J + 4]
    mov     edx, [r15 + rax + EXPR_ARENA_J + 8]
    mov     r8, rcx
    shl     r8, 5
    cmp     dword ptr [r15 + r8 + EXPR_ARENA_J], EXPR_BVAR_J
    jne     .Lnrho_pat1
    cmp     dword ptr [r15 + r8 + EXPR_ARENA_J + 4], 1
    jne     .Lnrho_pat1
    mov     [rbp - 64], edx

    # --- Pattern 2: descending loop k = n-1 .. 0, r13 = acc ---
    mov     edi, [rbp - 48]
    call    jit_compile_expr
    mov     edi, 0xC38948               # mov rbx, rax
    call    jit_emit24p
    mov     edi, [rbp - 52]
    call    jit_compile_expr
    mov     edi, 0xC58949               # mov r13, rax
    call    jit_emit24p
    mov     edi, 0xDB8548               # test rbx, rbx
    call    jit_emit24p
    mov     edi, 0x840F                 # jz done
    call    jit_emit16
    mov     rbx, [rip + g_jit_ptr]
    xor     edi, edi
    call    jit_emit32

    mov     r13, [rip + g_jit_ptr]      # loop_top
    mov     edi, 0xCBFF48               # dec rbx
    call    jit_emit24p
    mov     edi, ENV_REG
    xor     esi, esi
    xor     edx, edx
    call    jit_env_push
    mov     edi, ENV_FORBIDDEN
    xor     esi, esi
    xor     edx, edx
    call    jit_env_push
    mov     edi, ENV_REG
    mov     esi, 2
    xor     edx, edx
    call    jit_env_push

    mov     edi, [rbp - 64]
    call    jit_compile_expr

    mov     edi, 3
    call    jit_env_pop_n

    mov     edi, 0xC58949               # mov r13, rax
    call    jit_emit24p
    mov     edi, 0xDB8548               # test rbx, rbx
    call    jit_emit24p
    mov     edi, 0x850F                 # jnz loop_top
    call    jit_emit16
    mov     rdi, r13
    call    jit_emit_rel32_back
    mov     rdi, rbx
    call    jit_patch_rel32

    mov     edi, ENV_REG
    mov     esi, 2
    xor     edx, edx
    call    jit_env_push
    mov     edi, [rbp - 56]
    call    jit_compile_expr
    call    jit_env_pop
    jmp     .Lnrho_done

.Lnrho_pat1:
    # --- Pattern 1: direct bottom-up loop i = 0 .. n-1, r14 = init_acc, r13 = ih(x) ---
    mov     edi, [rbp - 48]
    call    jit_compile_expr
    mov     edi, 0xC48949               # mov r12, rax
    call    jit_emit24p
    mov     edi, [rbp - 52]
    call    jit_compile_expr
    mov     edi, 0xC68949               # mov r14, rax
    call    jit_emit24p
    mov     edi, ENV_REG
    mov     esi, 3                      # r14
    xor     edx, edx
    call    jit_env_push
    mov     edi, [rbp - 56]
    call    jit_compile_expr
    call    jit_env_pop
    mov     edi, 0xC58949               # mov r13, rax
    call    jit_emit24p

    call    jit_emit_loop_hdr
    mov     rbx, rax                    # patch_done
    mov     r13, [rip + g_jit_ptr]      # loop_top

    mov     edi, ENV_REG
    xor     esi, esi
    xor     edx, edx
    call    jit_env_push
    mov     edx, [rip + g_jit_env_len]
    inc     edx
    mov     edi, ENV_IH_FN
    mov     esi, 2
    call    jit_env_push
    mov     edi, ENV_REG
    mov     esi, 3
    xor     edx, edx
    call    jit_env_push

    mov     edi, [rbp - 60]
    call    jit_compile_expr

    mov     edi, 3
    call    jit_env_pop_n

    mov     edi, 0xC58949               # mov r13, rax
    call    jit_emit24p
    mov     rdi, r13
    mov     rsi, rbx
    call    jit_emit_loop_end
    mov     edi, 0xE8894C               # mov rax, r13
    call    jit_emit24p
    jmp     .Lnrho_done

.Lnrho_fail:
    mov     dword ptr [rip + g_jit_err], 1
.Lnrho_done:
    add     rsp, 48
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    pop     rbp
    ret

# =============================================================================
# List.rec COMPILER (Scalar foldr/length/sum & Higher-Order foldl)
# =============================================================================

# Helper: jit_extract_list(edi=list_expr) -> eax = len (>=0) or -1 on unsupported
# Extracts concrete List.cons u64 LitNat/Nat.zero elements into g_jit_list_buf.
jit_extract_list:
    push    rbx
    push    r12
    sub     rsp, 40                     # [rsp..rsp+31] = 8-arg spine buf
    mov     ebx, edi                    # cur list expr
    xor     r12d, r12d                  # len = 0
.Ljel_loop:
    mov     edi, ebx
    mov     rsi, rsp
    mov     edx, 8
    call    jit_get_spine               # eax = head, ecx = argc
    mov     r8, rax
    shl     r8, 5
    cmp     dword ptr [r15 + r8 + EXPR_ARENA_J], EXPR_CONST_J
    jne     .Ljel_fail
    mov     r9d, [r15 + r8 + EXPR_ARENA_J + 4]
    cmp     r9d, [rip + g_name_List_nil]
    je      .Ljel_ok
    cmp     r9d, [rip + g_name_List_cons]
    jne     .Ljel_fail
    cmp     ecx, 3
    jne     .Ljel_fail
    cmp     r12d, JIT_LIST_CAP
    jae     .Ljel_fail
    # Extract hd (args[1]) as u64
    mov     eax, [rsp + 4]
    mov     r8, rax
    shl     r8, 5
    mov     r9d, [r15 + r8 + EXPR_ARENA_J]
    cmp     r9d, EXPR_LIT_NAT_J
    je      .Ljel_lit
    cmp     r9d, EXPR_CONST_J
    jne     .Ljel_fail
    mov     eax, [r15 + r8 + EXPR_ARENA_J + 4]
    cmp     eax, [rip + g_name_Nat_zero]
    jne     .Ljel_fail
    xor     rax, rax
    jmp     .Ljel_store
.Ljel_lit:
    cmp     dword ptr [r15 + r8 + EXPR_ARENA_J + 12], 0
    jne     .Ljel_fail
    mov     eax, [r15 + r8 + EXPR_ARENA_J + 4]
    mov     edx, [r15 + r8 + EXPR_ARENA_J + 8]
    shl     rdx, 32
    or      rax, rdx
.Ljel_store:
    lea     r10, [rip + g_jit_list_buf]
    mov     [r10 + r12 * 8], rax
    inc     r12d
    mov     ebx, [rsp + 8]              # tl = args[2]
    jmp     .Ljel_loop
.Ljel_ok:
    mov     eax, r12d
    add     rsp, 40
    pop     r12
    pop     rbx
    ret
.Ljel_fail:
    mov     eax, -1
    add     rsp, 40
    pop     r12
    pop     rbx
    ret

# Helper: jit_emit_list_data(edi = len): embeds g_jit_list_buf[0..len-1] inline after jmp,
# then emits `lea r14, [rip + disp32]` pointing to the embedded u64 array.
jit_emit_list_data:
    push    rbx
    push    r12
    push    r13
    mov     ebx, edi                    # len
    mov     edi, 0xE9                   # jmp rel32
    call    jit_emit8
    mov     r12, [rip + g_jit_ptr]      # patch_over_data
    xor     edi, edi
    call    jit_emit32
    mov     r13, [rip + g_jit_ptr]      # data_start
    xor     ecx, ecx
.Ljeld_lp:
    cmp     ecx, ebx
    jae     .Ljeld_done
    lea     r8, [rip + g_jit_list_buf]
    mov     rdi, [r8 + rcx * 8]
    push    rcx
    call    jit_emit64
    pop     rcx
    inc     ecx
    jmp     .Ljeld_lp
.Ljeld_done:
    mov     rdi, r12
    call    jit_patch_rel32
    mov     edi, 0x358D4C               # lea r14, [rip + disp32]
    call    jit_emit24p
    mov     rdi, r13
    call    jit_emit_rel32_back
    pop     r13
    pop     r12
    pop     rbx
    ret

# jit_compile_listrec_scalar(edi=nil_case, esi=cons_case, edx=list_expr)
jit_compile_listrec_scalar:
    cmp     dword ptr [rip + g_jit_in_loop], 0
    jne     .Llrs_nested_fail
    push    rbp
    mov     rbp, rsp
    push    rbx
    push    r12
    push    r13
    push    r14
    sub     rsp, 48
    mov     dword ptr [rip + g_jit_in_loop], 1

    mov     [rbp - 40], edi
    mov     [rbp - 44], esi
    mov     [rbp - 48], edx

    mov     edi, edx
    call    jit_extract_list
    cmp     eax, 0
    jl      .Llrs_fail
    mov     [rbp - 52], eax             # len

    mov     edi, [rbp - 44]
    mov     esi, 3
    call    jit_peel_lams
    test    eax, eax
    jz      .Llrs_fail
    mov     [rbp - 56], eax             # body

    mov     edi, [rbp - 40]
    call    jit_compile_expr
    mov     edi, 0xC58949               # mov r13, rax
    call    jit_emit24p

    cmp     dword ptr [rbp - 52], 0
    je      .Llrs_ret_r13

    mov     edi, [rbp - 52]
    call    jit_emit_list_data

    mov     edi, [rbp - 52]
    call    jit_emit_mov_rax_imm64
    mov     edi, 0xC38948               # mov rbx, rax
    call    jit_emit24p

    mov     r12d, [rip + g_jit_next_slot]
    add     dword ptr [rip + g_jit_next_slot], 8
    cmp     r12d, 280
    ja      .Llrs_slot_fail

    mov     r13, [rip + g_jit_ptr]      # loop_top
    mov     edi, 0xCBFF48               # dec rbx
    call    jit_emit24p
    mov     edi, 0xDE048B49             # mov rax, [r14 + rbx*8]
    call    jit_emit32
    mov     edi, r12d
    call    jit_emit_store_slot

    mov     edi, ENV_STACK
    mov     esi, r12d
    xor     edx, edx
    call    jit_env_push
    mov     edi, ENV_FORBIDDEN
    xor     esi, esi
    xor     edx, edx
    call    jit_env_push
    mov     edi, ENV_REG
    mov     esi, 2
    xor     edx, edx
    call    jit_env_push

    mov     edi, [rbp - 56]
    call    jit_compile_expr

    mov     edi, 3
    call    jit_env_pop_n
    sub     dword ptr [rip + g_jit_next_slot], 8

    mov     edi, 0xC58949               # mov r13, rax
    call    jit_emit24p
    mov     edi, 0xDB8548               # test rbx, rbx
    call    jit_emit24p
    mov     edi, 0x850F                 # jnz loop_top
    call    jit_emit16
    mov     rdi, r13
    call    jit_emit_rel32_back

.Llrs_ret_r13:
    mov     edi, 0xE8894C               # mov rax, r13
    call    jit_emit24p
    jmp     .Llrs_done
.Llrs_slot_fail:
    sub     dword ptr [rip + g_jit_next_slot], 8
.Llrs_fail:
    mov     dword ptr [rip + g_jit_err], 1
.Llrs_done:
    mov     dword ptr [rip + g_jit_in_loop], 0
    add     rsp, 48
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    pop     rbp
    ret
.Llrs_nested_fail:
    mov     dword ptr [rip + g_jit_err], 1
    ret

# jit_compile_listrec_ho(edi=nil_case, esi=cons_case, edx=list_expr, ecx=init_acc)
jit_compile_listrec_ho:
    cmp     dword ptr [rip + g_jit_in_loop], 0
    jne     .Llrh_nested_fail
    push    rbp
    mov     rbp, rsp
    push    rbx
    push    r12
    push    r13
    push    r14
    sub     rsp, 48
    mov     dword ptr [rip + g_jit_in_loop], 1

    mov     [rbp - 40], edi
    mov     [rbp - 44], esi
    mov     [rbp - 48], edx
    mov     [rbp - 52], ecx

    mov     edi, edx
    call    jit_extract_list
    cmp     eax, 0
    jl      .Llrh_fail
    mov     [rbp - 56], eax             # len

    mov     edi, [rbp - 40]
    mov     esi, 1
    call    jit_peel_lams
    test    eax, eax
    jz      .Llrh_fail
    mov     [rbp - 60], eax             # z_body

    mov     edi, [rbp - 44]
    mov     esi, 4
    call    jit_peel_lams
    test    eax, eax
    jz      .Llrh_fail
    shl     rax, 5
    cmp     dword ptr [r15 + rax + EXPR_ARENA_J], EXPR_APP_J
    jne     .Llrh_fail
    mov     ecx, [r15 + rax + EXPR_ARENA_J + 4]
    mov     edx, [r15 + rax + EXPR_ARENA_J + 8]
    mov     r8, rcx
    shl     r8, 5
    cmp     dword ptr [r15 + r8 + EXPR_ARENA_J], EXPR_BVAR_J
    jne     .Llrh_fail
    cmp     dword ptr [r15 + r8 + EXPR_ARENA_J + 4], 1
    jne     .Llrh_fail
    mov     [rbp - 64], edx             # new_acc

    mov     edi, [rbp - 52]
    call    jit_compile_expr
    mov     edi, 0xC58949               # mov r13, rax
    call    jit_emit24p

    cmp     dword ptr [rbp - 56], 0
    je      .Llrh_finish

    mov     edi, [rbp - 56]
    call    jit_emit_list_data

    mov     edi, [rbp - 56]
    call    jit_emit_mov_rax_imm64
    mov     edi, 0xC48949               # mov r12, rax
    call    jit_emit24p
    mov     edi, 0xDB31                 # xor ebx, ebx
    call    jit_emit16

    mov     r12d, [rip + g_jit_next_slot]
    add     dword ptr [rip + g_jit_next_slot], 8
    cmp     r12d, 280
    ja      .Llrh_slot_fail

    mov     r13, [rip + g_jit_ptr]      # loop_top
    mov     edi, 0xDE048B49             # mov rax, [r14 + rbx*8]
    call    jit_emit32
    mov     edi, r12d
    call    jit_emit_store_slot

    mov     edi, ENV_STACK
    mov     esi, r12d
    xor     edx, edx
    call    jit_env_push
    mov     edi, ENV_FORBIDDEN
    xor     esi, esi
    xor     edx, edx
    call    jit_env_push
    mov     edi, ENV_FORBIDDEN
    xor     esi, esi
    xor     edx, edx
    call    jit_env_push
    mov     edi, ENV_REG
    mov     esi, 2
    xor     edx, edx
    call    jit_env_push

    mov     edi, [rbp - 64]
    call    jit_compile_expr

    mov     edi, 4
    call    jit_env_pop_n
    sub     dword ptr [rip + g_jit_next_slot], 8

    mov     edi, 0xC58949               # mov r13, rax
    call    jit_emit24p
    mov     edi, 0xC3FF48               # inc rbx
    call    jit_emit24p
    mov     edi, 0xE3394C               # cmp rbx, r12
    call    jit_emit24p
    mov     edi, 0x820F                 # jb loop_top
    call    jit_emit16
    mov     rdi, r13
    call    jit_emit_rel32_back

.Llrh_finish:
    mov     edi, ENV_REG
    mov     esi, 2
    xor     edx, edx
    call    jit_env_push
    mov     edi, [rbp - 60]
    call    jit_compile_expr
    call    jit_env_pop
    jmp     .Llrh_done
.Llrh_slot_fail:
    sub     dword ptr [rip + g_jit_next_slot], 8
.Llrh_fail:
    mov     dword ptr [rip + g_jit_err], 1
.Llrh_done:
    mov     dword ptr [rip + g_jit_in_loop], 0
    add     rsp, 48
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    pop     rbp
    ret
.Llrh_nested_fail:
    mov     dword ptr [rip + g_jit_err], 1
    ret

# =============================================================================
# PUBLIC JIT API (Internal + C-ABI safe)
# =============================================================================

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

.globl jit_reset
jit_reset:
    mov     rax, [rip + g_jit_buf]
    mov     [rip + g_jit_ptr], rax
    mov     eax, [rip + g_jit_cache_epoch]
    inc     eax
    jnz     .Ljr_ep_ok
    mov     eax, 1
.Ljr_ep_ok:
    mov     [rip + g_jit_cache_epoch], eax
    ret

.globl jit_code_size
jit_code_size:
    mov     eax, [rip + g_jit_last_size]
    ret

.globl jit_cache_hits
jit_cache_hits:
    mov     eax, [rip + g_jit_cache_hits]
    ret

jit_emit_fn_prologue:
    lea     rsi, [rip + .Lb_prologue]
    jmp     jit_emit_blob

jit_emit_fn_epilogue:
    cmp     dword ptr [rip + g_jit_ret_u128], 0
    jne     .Ljefe_u128
    lea     rsi, [rip + .Lb_epilogue_z]
    call    jit_emit_blob
.Ljefe_u128:
    lea     rsi, [rip + .Lb_epilogue]
    jmp     jit_emit_blob

jit_ensure_headroom:
    cmp     qword ptr [rip + g_jit_buf], 0
    jne     .Ljeh_chk
    call    jit_init
    test    rax, rax
    jz      .Ljeh_fail
.Ljeh_chk:
    mov     rcx, [rip + g_jit_end]
    sub     rcx, [rip + g_jit_ptr]
    cmp     rcx, 65536
    jae     .Ljeh_ok
    call    jit_reset
.Ljeh_ok:
    mov     eax, 1
    ret
.Ljeh_fail:
    xor     eax, eax
    ret

# Helper: jit_compile_begin(edi = param_mode, esi = check_headroom) -> rax = fn_start (or 0)
jit_compile_begin:
    push    rbx
    mov     ebx, edi
    test    esi, esi
    jz      .Ljcb_no_hr
    call    jit_ensure_headroom
    test    eax, eax
    jz      .Ljcb_fail
    jmp     .Ljcb_init_ok
.Ljcb_no_hr:
    cmp     qword ptr [rip + g_jit_buf], 0
    jne     .Ljcb_init_ok
    call    jit_init
    test    rax, rax
    jz      .Ljcb_fail
.Ljcb_init_ok:
    call    jit_ensure_names
    mov     rax, [rip + g_jit_ptr]
    add     rax, 15
    and     rax, -16
    mov     [rip + g_jit_ptr], rax
    mov     [rip + g_jit_last_start], rax
    push    rax
    mov     dword ptr [rip + g_jit_err], 0
    mov     dword ptr [rip + g_jit_ret_u128], 0
    mov     dword ptr [rip + g_jit_env_len], 0
    mov     dword ptr [rip + g_jit_next_slot], 40
    mov     [rip + g_jit_param_mode], ebx
    mov     dword ptr [rip + g_jit_inline_depth], 0
    mov     dword ptr [rip + g_jit_in_loop], 0
    call    jit_emit_fn_prologue
    pop     rax
    pop     rbx
    ret
.Ljcb_fail:
    xor     eax, eax
    pop     rbx
    ret

# Helper: jit_compile_end(rdi = fn_start) -> rax = fn_start (or 0 on error, rewinding g_jit_ptr)
jit_compile_end:
    push    rdi
    mov     dword ptr [rip + g_jit_param_mode], 0
    cmp     dword ptr [rip + g_jit_err], 0
    jne     .Ljce_end_fail
    call    jit_emit_fn_epilogue
    cmp     dword ptr [rip + g_jit_err], 0
    jne     .Ljce_end_fail
    pop     rdx
    mov     rax, [rip + g_jit_ptr]
    sub     rax, rdx
    mov     [rip + g_jit_last_size], eax
    mov     rax, rdx
    ret
.Ljce_end_fail:
    pop     rdx
    mov     [rip + g_jit_ptr], rdx
    xor     eax, eax
    ret

# jit_compile(edi = expr_id) -> rax (executable function pointer, or 0 on error)
.globl jit_compile
jit_compile:
    push    rbx
    push    r12
    push    r15
    mov     r15, [rip + g_arena_base]
    mov     ebx, edi
    xor     edi, edi
    xor     esi, esi
    call    jit_compile_begin
    test    rax, rax
    jz      .Ljc_ret
    mov     r12, rax
    mov     edi, ebx
    call    jit_compile_expr
    mov     rdi, r12
    call    jit_compile_end
.Ljc_ret:
    pop     r15
    pop     r12
    pop     rbx
    ret

# jit_compile_natrec_scalar_param(edi=zero_case, esi=succ_case) -> rax (fn(u64 n) -> u256, or 0)
jit_compile_natrec_scalar_param:
    push    rbx
    push    r12
    push    r13
    mov     ebx, edi
    mov     r13d, esi
    mov     edi, 1
    mov     esi, 1
    call    jit_compile_begin
    test    rax, rax
    jz      .Ljcnsp_ret
    mov     r12, rax
    mov     edi, ebx
    mov     esi, r13d
    xor     edx, edx
    call    jit_compile_natrec_scalar
    mov     rdi, r12
    call    jit_compile_end
.Ljcnsp_ret:
    pop     r13
    pop     r12
    pop     rbx
    ret

# jit_compile_natrec_pair_param(edi=zero_case, esi=succ_case, edx=proj_idx) -> rax (fn(u64 n) -> u64, or 0)
jit_compile_natrec_pair_param:
    push    rbx
    push    r12
    push    r13
    push    r14
    mov     ebx, edi
    mov     r13d, esi
    mov     r14d, edx
    mov     edi, 1
    mov     esi, 1
    call    jit_compile_begin
    test    rax, rax
    jz      .Ljcnpp_ret
    mov     r12, rax
    mov     edi, ebx
    mov     esi, r13d
    xor     edx, edx
    mov     ecx, r14d
    call    jit_compile_natrec_pair_core
    mov     rdi, r12
    call    jit_compile_end
.Ljcnpp_ret:
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    ret

# Helper: jit_exec_and_quote(rdi=code_ptr, rsi=arg0) -> eax (LitNat ExprId, or 0 on overflow)
jit_exec_and_quote:
    push    rbx
    push    r12
    push    r13
    sub     rsp, 32
    mov     rbx, rdi
    mov     rdi, rsi
    call    rbx                         # returns (r9:r8:rdx:rax), r11d=ovf
    test    r11d, r11d
    jnz     .Ljeq_fail
    mov     [rsp], rax
    mov     [rsp + 8], rdx
    mov     [rsp + 16], r8
    mov     [rsp + 24], r9
    mov     rcx, rdx
    or      rcx, r8
    or      rcx, r9
    jnz     .Ljeq_big
    mov     rdi, rax
    call    u64_to_lit_nat
    jmp     .Ljeq_ret
.Ljeq_big:
    mov     edi, 8
    call    aux_alloc
    mov     ebx, eax
    mov     rax, [rsp]
    mov     [r15 + rbx], rax
    mov     rax, [rsp + 8]
    mov     [r15 + rbx + 8], rax
    mov     rax, [rsp + 16]
    mov     [r15 + rbx + 16], rax
    mov     rax, [rsp + 24]
    mov     [r15 + rbx + 24], rax
    mov     edi, ebx
    mov     esi, 8
    call    expr_mk_lit_nat_big
    jmp     .Ljeq_ret
.Ljeq_fail:
    xor     eax, eax
.Ljeq_ret:
    add     rsp, 32
    pop     r13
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
    call    rbx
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
    push    r15
    mov     r15, [rip + g_arena_base]
    call    jit_compile
    test    rax, rax
    jz      .Ljcar_ret
    mov     rdi, rax
    xor     esi, esi
    call    jit_exec_and_quote
.Ljcar_ret:
    pop     r15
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

# Helper: jit_cache_exec(rdi=code_ptr, rsi=arg0, edx=is_cache_hit) -> eax (LitNat or 0)
jit_cache_exec:
    push    rbx
    mov     ebx, edx
    call    jit_exec_and_quote
    test    eax, eax
    jz      .Ljce_x_ret
    inc     dword ptr [rip + g_jit_hits]
    test    ebx, ebx
    jz      .Ljce_x_miss
    inc     dword ptr [rip + g_jit_cache_hits]
    jmp     .Ljce_x_ret
.Ljce_x_miss:
    mov     ecx, [rip + g_jit_last_size]
    add     [rip + g_jit_bytes], ecx
.Ljce_x_ret:
    pop     rbx
    ret

# Helper: jit_run_live(edi=expr_id) -> eax (LitNat ExprId or 0)
jit_run_live:
    push    rbx
    mov     ebx, edi
    call    jit_ensure_headroom
    test    eax, eax
    jz      .Ljrl_done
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
.globl jit_try_natrec
jit_try_natrec:
    cmp     dword ptr [rip + g_jit_disabled], 0
    jne     .Ljtn_no0
    push    rbx
    push    r12
    push    r13
    push    r14
    push    rbp
    mov     r13d, esi                   # motive
    mov     r14d, edx                   # zero_case
    mov     ebp, ecx                    # succ_case
    mov     ebx, r8d                    # major

    mov     edi, ebx
    mov     esi, 16
    call    jit_check_nat_lit_range
    test    eax, eax
    jz      .Ljtn_fail

    # motive must be Lam(_, _, Const(g_name_Nat))
    mov     edi, r13d
    mov     esi, 1
    call    jit_peel_lams
    test    eax, eax
    jz      .Ljtn_fail
    mov     edi, eax
    mov     esi, [rip + g_name_Nat]
    call    jit_is_const
    test    eax, eax
    jz      .Ljtn_fail

    mov     edi, r14d
    call    jit_is_closed
    test    eax, eax
    jz      .Ljtn_fail
    mov     edi, ebp
    call    jit_is_closed
    test    eax, eax
    jz      .Ljtn_fail

    mov     rax, rbx
    shl     rax, 5
    mov     r12d, [r15 + rax + EXPR_ARENA_J + 4]

    mov     edi, 1
    mov     esi, r14d
    mov     edx, ebp
    call    jit_cache_lookup
    test    rax, rax
    jz      .Ljtn_compile
    mov     rdi, rax
    mov     rsi, r12
    mov     edx, 1
    call    jit_cache_exec
    jmp     .Ljtn_ret

.Ljtn_compile:
    mov     edi, r14d
    mov     esi, ebp
    call    jit_compile_natrec_scalar_param
    test    rax, rax
    jz      .Ljtn_fail
    mov     rbx, rax
    mov     edi, 1
    mov     esi, r14d
    mov     edx, ebp
    mov     rcx, rbx
    mov     r8d, [rip + g_jit_last_size]
    call    jit_cache_store
    mov     rdi, rbx
    mov     rsi, r12
    xor     edx, edx
    call    jit_cache_exec
    jmp     .Ljtn_ret
.Ljtn_fail:
    xor     eax, eax
.Ljtn_ret:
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
    sub     rsp, 48                     # [rsp..rsp+31] = 8-arg spine buf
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
    mov     r14d, [r15 + r8 + EXPR_ARENA_J + 4]
    mov     ebp, [r15 + r8 + EXPR_ARENA_J + 8]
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
    mov     edi, [r15 + r9 + EXPR_ARENA_J + 4]
    call    env_find
    test    eax, eax
    jz      .Ljtp_chk_rec
    mov     r10, rax
    shl     r10, 6
    cmp     dword ptr [r15 + r10 + DECL_ARENA_J], 2
    jne     .Ljtp_chk_rec
    mov     edi, [r15 + r10 + DECL_ARENA_J + 20]
    test    edi, edi
    jz      .Ljtp_chk_rec
    mov     esi, 1
    call    jit_peel_lams
    test    eax, eax
    jz      .Ljtp_chk_rec
    mov     edi, eax
    mov     esi, ebp
    call    expr_instantiate1
    mov     ebx, eax

.Ljtp_chk_rec:
    mov     edi, ebx
    mov     esi, [rip + g_name_Nat_rec]
    mov     edx, 4
    mov     rcx, rsp
    call    jit_match_const_app
    test    eax, eax
    jz      .Ljtp_fail

    mov     edi, [rsp + 12]
    mov     esi, 8
    call    jit_check_nat_lit_range
    test    eax, eax
    jz      .Ljtp_fail

    # Check motive (args[0]) is Lam(_, _, Prod Nat Nat)
    mov     edi, [rsp]
    mov     esi, 1
    call    jit_peel_lams
    test    eax, eax
    jz      .Ljtp_fail
    mov     r14d, [rsp + 4]             # zero_case
    mov     ebp, [rsp + 8]              # succ_case
    mov     ecx, [rsp + 12]             # n_expr
    shl     rcx, 5
    mov     r12d, [r15 + rcx + EXPR_ARENA_J + 4]    # n (u64)
    mov     edi, eax
    mov     esi, [rip + g_name_Prod]
    mov     edx, 2
    mov     rcx, rsp                    # reuse rsp for Prod args
    call    jit_match_const_app
    test    eax, eax
    jz      .Ljtp_fail
    mov     edi, [rsp]
    mov     esi, [rip + g_name_Nat]
    call    jit_is_const
    test    eax, eax
    jz      .Ljtp_fail
    mov     edi, [rsp + 4]
    mov     esi, [rip + g_name_Nat]
    call    jit_is_const
    test    eax, eax
    jz      .Ljtp_fail

    lea     edi, [r13d + 2]
    mov     esi, r14d
    mov     edx, ebp
    call    jit_cache_lookup
    test    rax, rax
    jz      .Ljtp_compile
    mov     rdi, rax
    mov     rsi, r12
    mov     edx, 1
    call    jit_cache_exec
    jmp     .Ljtp_ret

.Ljtp_compile:
    mov     edi, r14d
    mov     esi, ebp
    mov     edx, r13d
    call    jit_compile_natrec_pair_param
    test    rax, rax
    jz      .Ljtp_fail
    mov     rbx, rax
    lea     edi, [r13d + 2]
    mov     esi, r14d
    mov     edx, ebp
    mov     rcx, rbx
    mov     r8d, [rip + g_jit_last_size]
    call    jit_cache_store
    mov     rdi, rbx
    mov     rsi, r12
    xor     edx, edx
    call    jit_cache_exec
    jmp     .Ljtp_ret
.Ljtp_fail:
    xor     eax, eax
.Ljtp_ret:
    add     rsp, 48
    pop     rbp
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    ret
.Ljtp_no0:
    xor     eax, eax
    ret

# Helper: jit_is_nat_body(edi = body_expr) -> eax (1 if provably Nat-valued, 0 otherwise)
# Used by jit_try_beta to guarantee soundness (never returns LitNat for a Bool/List/Prod lambda).
jit_is_nat_body:
    mov     ecx, edi
.Ljinb_lp:
    mov     r8, rcx
    shl     r8, 5
    mov     eax, [r15 + r8 + EXPR_ARENA_J]
    cmp     eax, EXPR_BVAR_J
    je      .Ljinb_bvar
    cmp     eax, EXPR_LIT_NAT_J
    je      .Ljinb_yes
    cmp     eax, EXPR_APP_J
    jne     .Ljinb_no
    # Walk to head of App spine
    mov     edx, ecx
.Ljinb_head:
    mov     r9, rdx
    shl     r9, 5
    mov     eax, [r15 + r9 + EXPR_ARENA_J]
    cmp     eax, EXPR_APP_J
    jne     .Ljinb_chk_head
    mov     edx, [r15 + r9 + EXPR_ARENA_J + 4]
    jmp     .Ljinb_head
.Ljinb_chk_head:
    cmp     eax, EXPR_LAM_J
    je      .Ljinb_lam
    cmp     eax, EXPR_CONST_J
    jne     .Ljinb_no
    mov     eax, [r15 + r9 + EXPR_ARENA_J + 4]
    cmp     eax, [rip + g_name_Nat_succ]
    je      .Ljinb_yes
    cmp     eax, [rip + g_name_Nat_pred]
    je      .Ljinb_yes
    cmp     eax, [rip + g_name_Nat_add]
    je      .Ljinb_yes
    cmp     eax, [rip + g_name_Nat_sub]
    je      .Ljinb_yes
    cmp     eax, [rip + g_name_Nat_mul]
    je      .Ljinb_yes
    cmp     eax, [rip + g_name_Nat_div]
    je      .Ljinb_yes
    cmp     eax, [rip + g_name_Nat_mod]
    je      .Ljinb_yes
    cmp     eax, [rip + g_name_Nat_land]
    je      .Ljinb_yes
    cmp     eax, [rip + g_name_Nat_lor]
    je      .Ljinb_yes
    cmp     eax, [rip + g_name_Nat_xor]
    je      .Ljinb_yes
    cmp     eax, [rip + g_name_Nat_shiftLeft]
    je      .Ljinb_yes
    cmp     eax, [rip + g_name_Nat_shiftRight]
    je      .Ljinb_yes
    jmp     .Ljinb_no
.Ljinb_lam:
    # Inner Lam must have domain Nat; follow its body!
    mov     eax, [r15 + r9 + EXPR_ARENA_J + 8]              # lam.dom
    mov     r10, rax
    shl     r10, 5
    cmp     dword ptr [r15 + r10 + EXPR_ARENA_J], EXPR_CONST_J
    jne     .Ljinb_no
    mov     eax, [r15 + r10 + EXPR_ARENA_J + 4]
    cmp     eax, [rip + g_name_Nat]
    jne     .Ljinb_no
    mov     ecx, [r15 + r9 + EXPR_ARENA_J + 12]             # lam.body
    jmp     .Ljinb_lp
.Ljinb_bvar:
    cmp     dword ptr [r15 + r8 + EXPR_ARENA_J + 4], 0
    jne     .Ljinb_no
.Ljinb_yes:
    mov     eax, 1
    ret
.Ljinb_no:
    xor     eax, eax
    ret

# jit_try_beta(edi=lam_e, esi=arg_e) -> eax (LitNat or 0)
# Triggered from whnf .Lw_lam for:
#   (A) deep closed App(Lam, App(Lam, ...)) chains in arg_e (betaChain_500)
#   (B) deep closed App(Lam, ...) chains in lam_e.body (betaSubst_500)
#   (C) higher-order Nat.rec (fun _ => Nat -> Nat) applied to init_acc in arg_e (betaIter_500/5000)
#   (D) deep closed left-nested Nat.add chain when lam_e = fun x => x (sumAcc_5000 at n=0)
.globl jit_try_beta
jit_try_beta:
    cmp     dword ptr [rip + g_jit_disabled], 0
    jne     .Ljtb_no0
    # Quick filter: lam_e must be closed, lam.dom == Const(g_name_Nat), arg_e must be closed
    mov     r8d, edi
    shl     r8, 5
    cmp     dword ptr [r15 + r8 + EXPR_ARENA_J + 24], 0
    jne     .Ljtb_no0
    test    dword ptr [r15 + r8 + EXPR_ARENA_J + 28], 1
    jnz     .Ljtb_no0
    mov     r9d, esi
    shl     r9, 5
    cmp     dword ptr [r15 + r9 + EXPR_ARENA_J + 24], 0
    jne     .Ljtb_no0
    test    dword ptr [r15 + r9 + EXPR_ARENA_J + 28], 1
    jnz     .Ljtb_no0
    mov     eax, [r15 + r8 + EXPR_ARENA_J + 8]              # lam.dom
    mov     r10, rax
    shl     r10, 5
    cmp     dword ptr [r15 + r10 + EXPR_ARENA_J], EXPR_CONST_J
    jne     .Ljtb_no0
    mov     ecx, [r15 + r10 + EXPR_ARENA_J + 4]
    cmp     ecx, [rip + g_name_Nat]
    jne     .Ljtb_no0

    # Pattern A: depth >= 8 of nested App(Lam, ...) in arg_e
    mov     ecx, esi
    xor     edx, edx
.Ljtb_patA:
    mov     r9, rcx
    shl     r9, 5
    cmp     dword ptr [r15 + r9 + EXPR_ARENA_J], EXPR_APP_J
    jne     .Ljtb_chk_patB
    mov     eax, [r15 + r9 + EXPR_ARENA_J + 4]
    mov     r10, rax
    shl     r10, 5
    cmp     dword ptr [r15 + r10 + EXPR_ARENA_J], EXPR_LAM_J
    jne     .Ljtb_chk_patB
    mov     ecx, [r15 + r9 + EXPR_ARENA_J + 8]
    inc     edx
    cmp     edx, 8
    jb      .Ljtb_patA
    jmp     .Ljtb_matched

    # Pattern B: depth >= 8 of nested App(Lam, _) inside lam_e.body (betaSubst_500!)
.Ljtb_chk_patB:
    mov     r8d, edi
    shl     r8, 5
    mov     ecx, [r15 + r8 + EXPR_ARENA_J + 12]             # lam.body
    xor     edx, edx
.Ljtb_patB:
    mov     r9, rcx
    shl     r9, 5
    cmp     dword ptr [r15 + r9 + EXPR_ARENA_J], EXPR_APP_J
    jne     .Ljtb_chk_patC
    mov     eax, [r15 + r9 + EXPR_ARENA_J + 4]
    mov     r10, rax
    shl     r10, 5
    cmp     dword ptr [r15 + r10 + EXPR_ARENA_J], EXPR_LAM_J
    jne     .Ljtb_chk_patC
    mov     ecx, [r15 + r10 + EXPR_ARENA_J + 12]            # inner_lam.body
    inc     edx
    cmp     edx, 8
    jb      .Ljtb_patB
    jmp     .Ljtb_matched

    # Pattern C: arg_e == App(Nat.rec motive z s n, init_acc) with n >= 8 (betaIter_500/5000!)
.Ljtb_chk_patC:
    mov     r9d, esi
    shl     r9, 5
    cmp     dword ptr [r15 + r9 + EXPR_ARENA_J], EXPR_APP_J
    jne     .Ljtb_no0
    # Unwind 5-arg spine of arg_e: head = Const(Nat.rec), arg[3] = LitNat >= 8
    mov     eax, [r15 + r9 + EXPR_ARENA_J + 4]              # fn4 = Nat.rec m z s n
    mov     r10, rax
    shl     r10, 5
    cmp     dword ptr [r15 + r10 + EXPR_ARENA_J], EXPR_APP_J
    jne     .Ljtb_chk_patD
    mov     edx, [r15 + r10 + EXPR_ARENA_J + 8]             # n (arg[3])
    mov     eax, [r15 + r10 + EXPR_ARENA_J + 4]             # fn3 = Nat.rec m z s
    mov     r10, rax
    shl     r10, 5
    cmp     dword ptr [r15 + r10 + EXPR_ARENA_J], EXPR_APP_J
    jne     .Ljtb_chk_patD
    mov     eax, [r15 + r10 + EXPR_ARENA_J + 4]             # fn2 = Nat.rec m z
    mov     r10, rax
    shl     r10, 5
    cmp     dword ptr [r15 + r10 + EXPR_ARENA_J], EXPR_APP_J
    jne     .Ljtb_chk_patD
    mov     eax, [r15 + r10 + EXPR_ARENA_J + 4]             # fn1 = Nat.rec m
    mov     r10, rax
    shl     r10, 5
    cmp     dword ptr [r15 + r10 + EXPR_ARENA_J], EXPR_APP_J
    jne     .Ljtb_chk_patD
    mov     eax, [r15 + r10 + EXPR_ARENA_J + 4]             # head
    mov     r10, rax
    shl     r10, 5
    cmp     dword ptr [r15 + r10 + EXPR_ARENA_J], EXPR_CONST_J
    jne     .Ljtb_chk_patD
    mov     ecx, [r15 + r10 + EXPR_ARENA_J + 4]
    cmp     ecx, [rip + g_name_Nat_rec]
    jne     .Ljtb_chk_patD
    # Check n (edx) is LitNat in [8, 10_000_000]
    push    rdi
    push    rsi
    mov     edi, edx
    mov     esi, 8
    call    jit_check_nat_lit_range
    pop     rsi
    pop     rdi
    test    eax, eax
    jnz     .Ljtb_matched

    # Pattern D: lam_e = fun x => x and arg_e is depth >= 16 left-nested Nat.add chain (sumAcc_5000 at n=0!)
.Ljtb_chk_patD:
    mov     r8d, edi
    shl     r8, 5
    mov     eax, [r15 + r8 + EXPR_ARENA_J + 12]             # lam.body
    mov     r9, rax
    shl     r9, 5
    cmp     dword ptr [r15 + r9 + EXPR_ARENA_J], EXPR_BVAR_J
    jne     .Ljtb_no0
    cmp     dword ptr [r15 + r9 + EXPR_ARENA_J + 4], 0
    jne     .Ljtb_no0
    mov     ecx, esi
    xor     edx, edx
.Ljtb_patD:
    mov     r9, rcx
    shl     r9, 5
    cmp     dword ptr [r15 + r9 + EXPR_ARENA_J], EXPR_APP_J
    jne     .Ljtb_no0
    mov     eax, [r15 + r9 + EXPR_ARENA_J + 4]              # App(Nat.add, lhs)
    mov     r10, rax
    shl     r10, 5
    cmp     dword ptr [r15 + r10 + EXPR_ARENA_J], EXPR_APP_J
    jne     .Ljtb_no0
    mov     ecx, [r15 + r10 + EXPR_ARENA_J + 8]             # lhs
    mov     eax, [r15 + r10 + EXPR_ARENA_J + 4]             # head
    mov     r10, rax
    shl     r10, 5
    cmp     dword ptr [r15 + r10 + EXPR_ARENA_J], EXPR_CONST_J
    jne     .Ljtb_no0
    mov     eax, [r15 + r10 + EXPR_ARENA_J + 4]
    cmp     eax, [rip + g_name_Nat_add]
    jne     .Ljtb_no0
    inc     edx
    cmp     edx, 16
    jb      .Ljtb_patD

.Ljtb_matched:
    push    rbx
    push    r12
    push    r13
    mov     r12d, edi                   # lam_e
    mov     r13d, esi                   # arg_e
    call    jit_ensure_names
    mov     r8, r12
    shl     r8, 5
    mov     edi, [r15 + r8 + EXPR_ARENA_J + 12]
    call    jit_is_nat_body
    test    eax, eax
    jz      .Ljtb_fail_pop

    mov     edi, 4
    mov     esi, r12d
    mov     edx, r13d
    call    jit_cache_lookup
    test    rax, rax
    jz      .Ljtb_compile
    mov     rdi, rax
    xor     esi, esi
    mov     edx, 1
    call    jit_cache_exec
    jmp     .Ljtb_ret_pop

.Ljtb_compile:
    call    jit_ensure_headroom
    test    eax, eax
    jz      .Ljtb_fail_pop
    mov     edi, r12d
    mov     esi, r13d
    call    expr_mk_app
    mov     edi, eax
    call    jit_compile
    test    rax, rax
    jz      .Ljtb_fail_pop
    mov     rbx, rax
    mov     edi, 4
    mov     esi, r12d
    mov     edx, r13d
    mov     rcx, rbx
    mov     r8d, [rip + g_jit_last_size]
    call    jit_cache_store
    mov     rdi, rbx
    xor     esi, esi
    xor     edx, edx
    call    jit_cache_exec
    jmp     .Ljtb_ret_pop
.Ljtb_fail_pop:
    xor     eax, eax
.Ljtb_ret_pop:
    pop     r13
    pop     r12
    pop     rbx
    ret
.Ljtb_no0:
    xor     eax, eax
    ret

# jit_try_listrec(edi = listrec_expr) -> eax (LitNat or 0)
.globl jit_try_listrec
jit_try_listrec:
    cmp     dword ptr [rip + g_jit_disabled], 0
    jne     .Ljtl_no0
    push    rbx
    push    r12
    push    r15
    sub     rsp, 32
    mov     r15, [rip + g_arena_base]
    mov     ebx, edi
    call    jit_ensure_names
    mov     edi, ebx
    call    jit_is_closed
    test    eax, eax
    jz      .Ljtl_fail
    mov     edi, ebx
    mov     rsi, rsp
    mov     edx, 8
    call    jit_get_spine               # eax = head, ecx = argc
    mov     r12d, ecx                   # save argc across calls!
    mov     edi, eax
    mov     esi, [rip + g_name_List_rec]
    call    jit_is_const
    test    eax, eax
    jz      .Ljtl_fail
    mov     edi, [rsp + 4]              # motive
    mov     esi, 1
    call    jit_peel_lams
    test    eax, eax
    jz      .Ljtl_fail
    cmp     r12d, 5
    je      .Ljtl_chk_nat_motive
    cmp     r12d, 6
    jne     .Ljtl_fail
    mov     r9, rax
    shl     r9, 5
    cmp     dword ptr [r15 + r9 + EXPR_ARENA_J], EXPR_FORALL_J
    jne     .Ljtl_fail
    mov     r12d, [r15 + r9 + EXPR_ARENA_J + 12]       # cod
    mov     edi, [r15 + r9 + EXPR_ARENA_J + 8]         # dom
    mov     esi, [rip + g_name_Nat]
    call    jit_is_const
    test    eax, eax
    jz      .Ljtl_fail
    mov     eax, r12d                   # cod
.Ljtl_chk_nat_motive:
    mov     edi, eax
    mov     esi, [rip + g_name_Nat]
    call    jit_is_const
    test    eax, eax
    jz      .Ljtl_fail
    mov     edi, ebx
    call    jit_run_live
    jmp     .Ljtl_ret
.Ljtl_fail:
    xor     eax, eax
.Ljtl_ret:
    add     rsp, 32
    pop     r15
    pop     r12
    pop     rbx
    ret
.Ljtl_no0:
    xor     eax, eax
    ret

# =============================================================================
# NATIVE TIMING BENCHMARK & C-ABI WRAPPERS FOR libjit_bench.so
# Placed in .text.c_abi so --gc-sections drops unused ctypes/bench glue from lean-asm-x86
# while keeping 100% of exported symbols in libjit_bench.so.
# =============================================================================
.section .text.c_abi,"ax",@progbits

.macro C_WRAP cname, target
.globl \cname
\cname:
    push    r15
    mov     r15, [rip + g_arena_base]
    call    \target
    pop     r15
    ret
.endm

# Helper: clock_delta_ns(rdi = ts0_ptr, rsi = ts1_ptr) -> rax (elapsed ns)
jit_clock_delta_ns:
    mov     rax, [rsi]
    sub     rax, [rdi]
    imul    rax, rax, 1000000000
    add     rax, [rsi + 8]
    sub     rax, [rdi + 8]
    ret

# jit_bench_compile(edi = expr_id, esi = iters, rdx = out_ns_ptr) -> rax (last code_ptr)
.globl jit_bench_compile
jit_bench_compile:
    push    rbx
    push    r12
    push    r13
    push    r14
    push    r15
    sub     rsp, 48
    mov     r12d, edi
    mov     r13d, esi
    mov     [rsp + 32], rdx
    xor     r14d, r14d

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
    mov     rdi, rsp
    lea     rsi, [rsp + 16]
    call    jit_clock_delta_ns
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
    sub     rsp, 48
    mov     rbx, rdi
    mov     r12, rsi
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
    mov     rdi, rsp
    lea     rsi, [rsp + 16]
    call    jit_clock_delta_ns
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
    mov     dword ptr [rip + g_name_List_rec], 0
    mov     dword ptr [rip + g_jit_hits], 0
    mov     dword ptr [rip + g_jit_bytes], 0
    mov     dword ptr [rip + g_jit_cache_hits], 0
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

# c_read_nat(edi = expr_id, rsi = out_u32_limbs, edx = max_limbs) -> eax (num_limbs, or -1 if not LitNat)
.globl c_read_nat
c_read_nat:
    push    r15
    mov     r15, [rip + g_arena_base]
    mov     rax, rdi
    shl     rax, 5
    cmp     dword ptr [r15 + rax + EXPR_ARENA_J], EXPR_LIT_NAT_J
    jne     .Lcrn_err
    mov     ecx, [r15 + rax + EXPR_ARENA_J + 12]
    test    ecx, ecx
    jnz     .Lcrn_big
    cmp     edx, 2
    jb      .Lcrn_err
    mov     r8d, [r15 + rax + EXPR_ARENA_J + 4]
    mov     r9d, [r15 + rax + EXPR_ARENA_J + 8]
    mov     [rsi], r8d
    mov     [rsi + 4], r9d
    mov     eax, 2
    pop     r15
    ret
.Lcrn_big:
    cmp     ecx, edx
    ja      .Lcrn_err
    mov     r8d, [r15 + rax + EXPR_ARENA_J + 4]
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

C_WRAP c_str_intern, str_intern
C_WRAP c_name_mk_str, name_mk_str
C_WRAP c_level_mk_succ, level_mk_succ
C_WRAP c_level_mk_param, level_mk_param
C_WRAP c_level_mk_max, level_mk_max
C_WRAP c_expr_mk_bvar, expr_mk_bvar
C_WRAP c_expr_mk_sort, expr_mk_sort
C_WRAP c_expr_mk_const, expr_mk_const
C_WRAP c_expr_mk_app, expr_mk_app
C_WRAP c_expr_mk_lam, expr_mk_lam
C_WRAP c_expr_mk_forall, expr_mk_forall
C_WRAP c_expr_mk_let, expr_mk_let
C_WRAP c_expr_mk_lit_nat, expr_mk_lit_nat
C_WRAP c_expr_mk_proj, expr_mk_proj
C_WRAP c_add_axiom, add_axiom
C_WRAP c_add_inductive_group, add_inductive_group
C_WRAP c_whnf, whnf
C_WRAP c_clear_whnf_cache, bump_cache_epoch
C_WRAP c_check_canaries, check_canaries
C_WRAP c_get_error, get_error
C_WRAP c_jit_try_natrec, jit_try_natrec
C_WRAP c_jit_try_proj, jit_try_proj

.globl jit_get_hits
jit_get_hits:
    mov     eax, [rip + g_jit_hits]
    ret

.globl jit_get_bytes
jit_get_bytes:
    mov     eax, [rip + g_jit_bytes]
    ret

.section .note.GNU-stack,"",@progbits
