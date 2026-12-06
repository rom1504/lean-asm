.intel_syntax noprefix

# =============================================================================
# 04_ndjson.s — Streaming lean4export v3.0/v3.1 NDJSON Parser in x86_64 Assembly
# =============================================================================

.equ NAME_MAP,          0x3C000000
.equ LEVEL_MAP,         0x3C800000
.equ EXPR_MAP,          0x5C000000
.equ STR_SCRATCH,       0x40C00000
.equ ARR_SCRATCH,       0x40D00000      # temp u32 array scratch (for parsing arrays)
.equ IND_TYPES_BUF,     0x40E00000      # temp IndRec array (up to 4096)
.equ IND_CTORS_BUF,     0x40E40000      # temp CtorRec array (up to 4096)
.equ IND_RECS_BUF,      0x40E80000      # temp RecRec array (up to 4096)
.equ IND_RULES_BUF,     0x40EC0000      # temp Rule array (up to 4096)

.section .bss
.align 8
g_jp:               .quad 0             # current JSON cursor
g_je:               .quad 0             # end of current line
g_ind_cur_idx:      .long 0
g_ind_all_off:      .space 256
g_ind_all_len:      .space 256

.section .rodata
k_meta:             .ascii "meta"
k_in:               .ascii "in"
k_il:               .ascii "il"
k_ie:               .ascii "ie"
k_str:              .ascii "str"
k_num:              .ascii "num"
k_pre:              .ascii "pre"
k_i:                .ascii "i"
k_succ:             .ascii "succ"
k_max:              .ascii "max"
k_imax:             .ascii "imax"
k_param:            .ascii "param"
k_bvar:             .ascii "bvar"
k_sort:             .ascii "sort"
k_const:            .ascii "const"
k_app:              .ascii "app"
k_lam:              .ascii "lam"
k_forallE:          .ascii "forallE"
k_letE:             .ascii "letE"
k_proj:             .ascii "proj"
k_natVal:           .ascii "natVal"
k_strVal:           .ascii "strVal"
k_mdata:            .ascii "mdata"
k_name:             .ascii "name"
k_us:               .ascii "us"
k_fn:               .ascii "fn"
k_arg:              .ascii "arg"
k_type:             .ascii "type"
k_body:             .ascii "body"
k_binderInfo:       .ascii "binderInfo"
k_value:            .ascii "value"
k_typeName:         .ascii "typeName"
k_idx:              .ascii "idx"
k_struct:           .ascii "struct"
k_expr:             .ascii "expr"
k_axiom:            .ascii "axiom"
k_def:              .ascii "def"
k_thm:              .ascii "thm"
k_opaque:           .ascii "opaque"
k_quot:             .ascii "quot"
k_inductive:        .ascii "inductive"
k_levelParams:      .ascii "levelParams"
k_hints:            .ascii "hints"
k_kind:             .ascii "kind"
k_types:            .ascii "types"
k_ctors:            .ascii "ctors"
k_recs:             .ascii "recs"
k_inductiveVals:    .ascii "inductiveVals"
k_constructorVals:  .ascii "constructorVals"
k_recursorVals:     .ascii "recursorVals"
k_numParams:        .ascii "numParams"
k_numIndices:       .ascii "numIndices"
k_isRec:            .ascii "isRec"
k_all:              .ascii "all"
k_induct:           .ascii "induct"
k_cidx:             .ascii "cidx"
k_numFields:        .ascii "numFields"
k_numMotives:       .ascii "numMotives"
k_numMinors:        .ascii "numMinors"
k_rules:            .ascii "rules"
k_k:                .ascii "k"
k_ctor:             .ascii "ctor"
k_nfields:          .ascii "nfields"
k_rhs:              .ascii "rhs"
k_abbrev:           .ascii "abbrev"
k_default:          .ascii "default"
k_implicit:         .ascii "implicit"
k_strictImplicit:   .ascii "strictImplicit"
k_lift:             .ascii "lift"

.align 16
.Lc_ndj_quote:      .fill 16, 1, 0x22
.Lc_ndj_bslash:     .fill 16, 1, 0x5C
.Lc_fpu_zero:       .fill 16, 1, 0x30
.Lc_fpu_sub7f:      .fill 16, 1, 0x80
.Lc_fpu_bias9:      .fill 16, 1, 0x89
.Lc_fpu_m10:        .byte 10, 1, 10, 1, 10, 1, 10, 1, 0, 0, 0, 0, 0, 0, 0, 0
.Lc_fpu_m100:       .word 100, 1, 100, 1, 0, 0, 0, 0
.Lc_fpu_shuf:
    .byte 0x80,0x80,0x80,0x80,0x80,0x80,0x80,0x80, 0x80,0x80,0x80,0x80,0x80,0x80,0x80,0x80
    .byte 0x80,0x80,0x80,0x80,0x80,0x80,0x80,0x00, 0x80,0x80,0x80,0x80,0x80,0x80,0x80,0x80
    .byte 0x80,0x80,0x80,0x80,0x80,0x80,0x00,0x01, 0x80,0x80,0x80,0x80,0x80,0x80,0x80,0x80
    .byte 0x80,0x80,0x80,0x80,0x80,0x00,0x01,0x02, 0x80,0x80,0x80,0x80,0x80,0x80,0x80,0x80
    .byte 0x80,0x80,0x80,0x80,0x00,0x01,0x02,0x03, 0x80,0x80,0x80,0x80,0x80,0x80,0x80,0x80
    .byte 0x80,0x80,0x80,0x00,0x01,0x02,0x03,0x04, 0x80,0x80,0x80,0x80,0x80,0x80,0x80,0x80
    .byte 0x80,0x80,0x00,0x01,0x02,0x03,0x04,0x05, 0x80,0x80,0x80,0x80,0x80,0x80,0x80,0x80
    .byte 0x80,0x00,0x01,0x02,0x03,0x04,0x05,0x06, 0x80,0x80,0x80,0x80,0x80,0x80,0x80,0x80
    .byte 0x00,0x01,0x02,0x03,0x04,0x05,0x06,0x07, 0x80,0x80,0x80,0x80,0x80,0x80,0x80,0x80

.section .text

# -----------------------------------------------------------------------------
# ndj_stream_init()
# -----------------------------------------------------------------------------
.globl ndj_stream_init
ndj_stream_init:
    mov     dword ptr [r15 + NAME_MAP],  0          # 0 -> Name.anonymous
    mov     dword ptr [r15 + LEVEL_MAP], 0          # 0 -> Level.zero
    ret

# -----------------------------------------------------------------------------
# JSON Lexer Primitives
# -----------------------------------------------------------------------------
j_skip_ws:
    mov     rax, [rip + g_jp]
    mov     rcx, [rip + g_je]
.Ljsw_loop:
    cmp     rax, rcx
    jae     .Ljsw_done
    movzx   edx, byte ptr [rax]
    cmp     dl, ' '
    je      .Ljsw_inc
    cmp     dl, 9
    je      .Ljsw_inc
    cmp     dl, 13
    je      .Ljsw_inc
    cmp     dl, 10
    je      .Ljsw_inc
    jmp     .Ljsw_done
.Ljsw_inc:
    inc     rax
    jmp     .Ljsw_loop
.Ljsw_done:
    mov     [rip + g_jp], rax
    ret

# j_expect(dil=ch) -> eax (1=ok, 0=fail)
j_expect:
    push    rdi
    call    j_skip_ws
    pop     rdi
    mov     rax, [rip + g_jp]
    cmp     rax, [rip + g_je]
    jae     .Lje_fail
    cmp     [rax], dil
    jne     .Lje_fail
    inc     rax
    mov     [rip + g_jp], rax
    mov     eax, 1
    ret
.Lje_fail:
    xor     eax, eax
    ret

# j_peek() -> eax (byte or -1 on EOF)
j_peek:
    call    j_skip_ws
    mov     rax, [rip + g_jp]
    cmp     rax, [rip + g_je]
    jae     .Ljp_eof
    movzx   eax, byte ptr [rax]
    ret
.Ljp_eof:
    mov     eax, -1
    ret

# j_parse_u64() -> rax
# SSSE3 pmaddubsw+pmaddwd 8-digit decimal parser (Lab 4 Exp A2: 1.55x faster!)
.align 16
j_parse_u64:
    mov     rsi, [rip + g_jp]
    mov     rcx, [rip + g_je]
    cmp     rsi, rcx
    jae     .Ljpu_zero
    cmp     byte ptr [rsi], ' '
    ja      .Ljpu_go
    call    j_skip_ws
    mov     rsi, [rip + g_jp]
    mov     rcx, [rip + g_je]
.Ljpu_go:
    lea     rax, [rsi + 8]
    cmp     rax, rcx
    ja      .Ljpu_short
    movq    xmm0, qword ptr [rsi]
    psubb   xmm0, [rip + .Lc_fpu_zero]
    movdqa  xmm1, xmm0
    pxor    xmm1, [rip + .Lc_fpu_sub7f]
    pcmpgtb xmm1, [rip + .Lc_fpu_bias9]
    pmovmskb eax, xmm1
    or      eax, 0x100
    bsf     edx, eax
    test    edx, edx
    jz      .Ljpu_zero
    add     rsi, rdx
    mov     r8d, edx
    shl     r8d, 4
    lea     rax, [rip + .Lc_fpu_shuf]
    pshufb  xmm0, [rax + r8]
    pmaddubsw xmm0, [rip + .Lc_fpu_m10]
    pmaddwd xmm0, [rip + .Lc_fpu_m100]
    movq    rax, xmm0
    mov     r8d, eax
    imul    r8d, r8d, 10000
    shr     rax, 32
    add     eax, r8d
    cmp     edx, 8
    jne     .Ljpu_done
.Ljpu_more:
    cmp     rsi, rcx
    jae     .Ljpu_done
    movzx   edx, byte ptr [rsi]
    sub     edx, '0'
    cmp     edx, 9
    ja      .Ljpu_done
    imul    rax, rax, 10
    add     rax, rdx
    inc     rsi
    jmp     .Ljpu_more
.Ljpu_short:
    xor     eax, eax
    jmp     .Ljpu_more
.Ljpu_done:
    mov     [rip + g_jp], rsi
    ret
.Ljpu_zero:
    xor     eax, eax
    ret

# fast_parse_u32: r12 = ptr (in/out), r13 = end -> eax = u32, CF=1 if no digit
# SSSE3 pmaddubsw+pmaddwd 8-digit decimal parser (Lab 4 Exp A2: 1.55x faster!)
# Uses only xmm0/xmm1 (preserves xmm5/xmm6/xmm7 for Phase 1 scanner).
.align 16
fast_parse_u32:
    lea     rax, [r12 + 8]
    cmp     rax, r13
    ja      .Lfpu_short
    movq    xmm0, qword ptr [r12]
    psubb   xmm0, [rip + .Lc_fpu_zero]
    movdqa  xmm1, xmm0
    pxor    xmm1, [rip + .Lc_fpu_sub7f]
    pcmpgtb xmm1, [rip + .Lc_fpu_bias9]
    pmovmskb eax, xmm1
    or      eax, 0x100
    bsf     ecx, eax
    test    ecx, ecx
    jz      .Lfpu_fail
    add     r12, rcx
    mov     edx, ecx
    shl     edx, 4
    lea     rax, [rip + .Lc_fpu_shuf]
    pshufb  xmm0, [rax + rdx]
    pmaddubsw xmm0, [rip + .Lc_fpu_m10]
    pmaddwd xmm0, [rip + .Lc_fpu_m100]
    movq    rax, xmm0
    mov     edx, eax
    imul    edx, edx, 10000
    shr     rax, 32
    add     eax, edx
    cmp     ecx, 8
    je      .Lfpu_more
    clc
    ret
.Lfpu_more:
    cmp     r12, r13
    jae     .Lfpu_ok
    movzx   ecx, byte ptr [r12]
    sub     ecx, '0'
    cmp     ecx, 9
    ja      .Lfpu_ok
    lea     eax, [eax + eax * 4]
    lea     eax, [ecx + eax * 2]
    inc     r12
    jmp     .Lfpu_more
.Lfpu_short:
    cmp     r12, r13
    jae     .Lfpu_fail
    movzx   eax, byte ptr [r12]
    sub     eax, '0'
    cmp     eax, 9
    ja      .Lfpu_fail
    inc     r12
    jmp     .Lfpu_more
.Lfpu_ok:
    clc
    ret
.Lfpu_fail:
    stc
    ret

# j_parse_bool() -> eax (1=true, 0=false)
j_parse_bool:
    call    j_skip_ws
    mov     rsi, [rip + g_jp]
    cmp     byte ptr [rsi], 't'
    je      .Ljpb_true
    add     rsi, 5
    mov     [rip + g_jp], rsi
    xor     eax, eax
    ret
.Ljpb_true:
    add     rsi, 4
    mov     [rip + g_jp], rsi
    mov     eax, 1
    ret

# Helper: hex_nibble(al) -> eax (0..15)
hex_nibble:
    movzx   eax, al
    cmp     al, '9'
    jbe     .Lhn_dig
    or      al, 0x20
    sub     al, 'a' - 10
    movzx   eax, al
    ret
.Lhn_dig:
    sub     al, '0'
    movzx   eax, al
    ret

# j_parse_str_to_scratch() -> eax (byte length in r15 + STR_SCRATCH, or -1 on err)
# H4C Gold 16-byte SSE2 pcmpeqb/pmovmskb string scanner + scalar tail!
.align 16
j_parse_str_to_scratch:
    mov     rsi, [rip + g_jp]
    mov     rcx, [rip + g_je]
    cmp     rsi, rcx
    jae     .Ljps_expect
    cmp     byte ptr [rsi], '"'
    jne     .Ljps_expect
    inc     rsi
    jmp     .Ljps_start
.Ljps_expect:
    mov     dil, '"'
    call    j_expect
    test    eax, eax
    jz      .Ljps_err
    mov     rsi, [rip + g_jp]
    mov     rcx, [rip + g_je]
.Ljps_start:
    lea     rdi, [r15 + STR_SCRATCH]
    xor     r8d, r8d                    # out_len
    movdqa  xmm0, [rip + .Lc_ndj_quote]
    movdqa  xmm1, [rip + .Lc_ndj_bslash]
.Ljps_sse:
    lea     rax, [rsi + 16]
    cmp     rax, rcx
    ja      .Ljps_loop
    movdqu  xmm2, [rsi]
    movdqa  xmm3, xmm2
    movdqa  xmm4, xmm2
    pcmpeqb xmm3, xmm0                  # == '"'
    pcmpeqb xmm4, xmm1                  # == '\\'
    por     xmm3, xmm4
    pmovmskb eax, xmm3
    movdqu  [rdi + r8], xmm2            # speculative 16B copy into STR_SCRATCH
    test    eax, eax
    jnz     .Ljps_sse_hit
    add     rsi, 16
    add     r8d, 16
    jmp     .Ljps_sse
.Ljps_sse_hit:
    bsf     eax, eax
    add     rsi, rax
    add     r8d, eax
    movzx   eax, byte ptr [rsi]
    inc     rsi
    cmp     al, '"'
    je      .Ljps_done
    jmp     .Ljps_esc
.Ljps_loop:
    cmp     rsi, rcx
    jae     .Ljps_err
    movzx   eax, byte ptr [rsi]
    inc     rsi
    cmp     al, '"'
    je      .Ljps_done
    cmp     al, '\\'
    je      .Ljps_esc
    mov     [rdi + r8], al
    inc     r8d
    jmp     .Ljps_loop
.Ljps_esc:
    cmp     rsi, rcx
    jae     .Ljps_err
    movzx   eax, byte ptr [rsi]
    inc     rsi
    cmp     al, '"'
    je      .Ljps_emit
    cmp     al, '\\'
    je      .Ljps_emit
    cmp     al, '/'
    je      .Ljps_emit
    cmp     al, 'n'
    je      .Ljps_n
    cmp     al, 'r'
    je      .Ljps_r
    cmp     al, 't'
    je      .Ljps_t
    cmp     al, 'b'
    je      .Ljps_b
    cmp     al, 'f'
    je      .Ljps_f
    cmp     al, 'u'
    je      .Ljps_u
    jmp     .Ljps_emit
.Ljps_n:
    mov     al, 10
    jmp     .Ljps_emit
.Ljps_r:
    mov     al, 13
    jmp     .Ljps_emit
.Ljps_t:
    mov     al, 9
    jmp     .Ljps_emit
.Ljps_b:
    mov     al, 8
    jmp     .Ljps_emit
.Ljps_f:
    mov     al, 12
    jmp     .Ljps_emit
.Ljps_u:
    # Parse 4 hex digits into edx (code point)
    xor     edx, edx
    mov     r9d, 4
.Ljps_uloop:
    mov     al, [rsi]
    inc     rsi
    call    hex_nibble
    shl     edx, 4
    or      edx, eax
    dec     r9d
    jnz     .Ljps_uloop
    # Encode UTF-8
    cmp     edx, 0x80
    jb      .Ljps_u1
    cmp     edx, 0x800
    jb      .Ljps_u2
    # 3-byte UTF-8
    mov     eax, edx
    shr     eax, 12
    or      eax, 0xE0
    mov     [rdi + r8], al
    inc     r8d
    mov     eax, edx
    shr     eax, 6
    and     eax, 0x3F
    or      eax, 0x80
    mov     [rdi + r8], al
    inc     r8d
    mov     eax, edx
    and     eax, 0x3F
    or      eax, 0x80
    mov     [rdi + r8], al
    inc     r8d
    jmp     .Ljps_loop
.Ljps_u2:
    mov     eax, edx
    shr     eax, 6
    or      eax, 0xC0
    mov     [rdi + r8], al
    inc     r8d
    mov     eax, edx
    and     eax, 0x3F
    or      eax, 0x80
    mov     [rdi + r8], al
    inc     r8d
    jmp     .Ljps_loop
.Ljps_u1:
    mov     al, dl
.Ljps_emit:
    mov     [rdi + r8], al
    inc     r8d
    jmp     .Ljps_loop
.Ljps_done:
    mov     [rip + g_jp], rsi
    mov     eax, r8d
    ret
.Ljps_err:
    mov     eax, -1
    ret

# j_key_eq(rdi=lit_ptr, esi=lit_len, edx=scratch_len) -> eax (0/1)
# j_read_key() -> edx=key_len (parses JSON key into STR_SCRATCH and consumes ':')
j_read_key:
    push    rbx
    call    j_parse_str_to_scratch
    mov     ebx, eax
    mov     dil, ':'
    call    j_expect
    mov     edx, ebx
    pop     rbx
    ret

j_key_eq:
    cmp     esi, edx
    jne     .Ljke_no
    lea     r8, [r15 + STR_SCRATCH]
    xor     ecx, ecx
.Ljke_loop:
    cmp     ecx, esi
    jae     .Ljke_yes
    movzx   eax, byte ptr [rdi + rcx]
    cmp     al, [r8 + rcx]
    jne     .Ljke_no
    inc     ecx
    jmp     .Ljke_loop
.Ljke_yes:
    mov     eax, 1
    ret
.Ljke_no:
    xor     eax, eax
    ret

# j_skip_value() — skips any valid JSON value
j_skip_value:
    call    j_peek
    cmp     eax, '"'
    je      .Ljsv_str
    cmp     eax, '{'
    je      .Ljsv_obj
    cmp     eax, '['
    je      .Ljsv_arr
    # Primitive: number, true, false, null -> advance until delimiter
    mov     rsi, [rip + g_jp]
    mov     rcx, [rip + g_je]
.Ljsv_prim:
    cmp     rsi, rcx
    jae     .Ljsv_pstop
    movzx   eax, byte ptr [rsi]
    cmp     al, ','
    je      .Ljsv_pstop
    cmp     al, '}'
    je      .Ljsv_pstop
    cmp     al, ']'
    je      .Ljsv_pstop
    cmp     al, ' '
    je      .Ljsv_pstop
    cmp     al, 9
    je      .Ljsv_pstop
    cmp     al, 13
    je      .Ljsv_pstop
    cmp     al, 10
    je      .Ljsv_pstop
    inc     rsi
    jmp     .Ljsv_prim
.Ljsv_pstop:
    mov     [rip + g_jp], rsi
    ret
.Ljsv_str:
    call    j_parse_str_to_scratch
    ret
.Ljsv_obj:
    inc     qword ptr [rip + g_jp]
    call    j_peek
    cmp     eax, '}'
    je      .Ljsv_close
.Ljsv_oloop:
    call    j_parse_str_to_scratch
    mov     dil, ':'
    call    j_expect
    call    j_skip_value
    call    j_peek
    cmp     eax, ','
    jne     .Ljsv_close
    inc     qword ptr [rip + g_jp]
    jmp     .Ljsv_oloop
.Ljsv_arr:
    inc     qword ptr [rip + g_jp]
    call    j_peek
    cmp     eax, ']'
    je      .Ljsv_close
.Ljsv_aloop:
    call    j_skip_value
    call    j_peek
    cmp     eax, ','
    jne     .Ljsv_close
    inc     qword ptr [rip + g_jp]
    jmp     .Ljsv_aloop
.Ljsv_close:
    inc     qword ptr [rip + g_jp]
    ret

# Helper: j_parse_mapped_arr(edi=map_base_off) -> eax=aux_off, edx=len
j_parse_mapped_arr:
    push    rbx
    push    r12
    push    r13
    mov     r12d, edi                                   # map_base_off
    mov     dil, '['
    call    j_expect
    xor     ebx, ebx                                    # count
    call    j_peek
    cmp     eax, ']'
    je      .Lpma_empty
.Lpma_loop:
    call    j_parse_u64
    lea     ecx, [eax * 4]
    add     ecx, r12d
    mov     edx, [r15 + rcx]                            # mapped id
    lea     r8d, [ebx * 4 + ARR_SCRATCH]
    mov     [r15 + r8], edx
    inc     ebx
    call    j_peek
    cmp     eax, ','
    jne     .Lpma_end
    inc     qword ptr [rip + g_jp]
    jmp     .Lpma_loop
.Lpma_empty:
    inc     qword ptr [rip + g_jp]
    xor     eax, eax
    xor     edx, edx
    pop     r13
    pop     r12
    pop     rbx
    ret
.Lpma_end:
    mov     dil, ']'
    call    j_expect
    mov     edi, ebx
    call    aux_alloc
    mov     r13d, eax                                   # aux_off
    xor     ecx, ecx
.Lpma_copy:
    cmp     ecx, ebx
    jae     .Lpma_done
    lea     r8d, [ecx * 4 + ARR_SCRATCH]
    mov     edx, [r15 + r8]
    lea     r9d, [r13d + ecx * 4]
    mov     [r15 + r9], edx
    inc     ecx
    jmp     .Lpma_copy
.Lpma_done:
    mov     eax, r13d
    mov     edx, ebx
    pop     r13
    pop     r12
    pop     rbx
    ret

# j_parse_binder_info() -> eax (0..3)
j_parse_binder_info:
    call    j_parse_str_to_scratch
    mov     edx, eax
    lea     rdi, [rip + k_default]
    mov     esi, 7
    call    j_key_eq
    test    eax, eax
    jnz     .Lpbi_0
    lea     rdi, [rip + k_implicit]
    mov     esi, 8
    call    j_key_eq
    test    eax, eax
    jnz     .Lpbi_1
    lea     rdi, [rip + k_strictImplicit]
    mov     esi, 14
    call    j_key_eq
    test    eax, eax
    jnz     .Lpbi_2
    mov     eax, 3
    ret
.Lpbi_0:
    xor     eax, eax
    ret
.Lpbi_1:
    mov     eax, 1
    ret
.Lpbi_2:
    mov     eax, 2
    ret

# j_parse_hints() -> eax (0=opaque, 1=abbrev, >=2=regular(h)+1)
j_parse_hints:
    call    j_peek
    cmp     eax, '{'
    je      .Lph_reg
    call    j_parse_str_to_scratch
    mov     edx, eax
    lea     rdi, [rip + k_abbrev]
    mov     esi, 6
    call    j_key_eq
    test    eax, eax
    jnz     .Lph_abbrev
    xor     eax, eax                                    # opaque = 0
    ret
.Lph_abbrev:
    mov     eax, 1
    ret
.Lph_reg:
    inc     qword ptr [rip + g_jp]                      # '{'
    call    j_parse_str_to_scratch                      # "regular"
    mov     dil, ':'
    call    j_expect
    call    j_parse_u64
    push    rax
    mov     dil, '}'
    call    j_expect
    pop     rax
    add     eax, 2                                      # regular(h) -> h + 2 (so > 1)
    ret

# j_parse_nat_val() -> eax (LitNat ExprId)
# Parses JSON decimal string "12345..." into LitNat (<=64b or big-int limbs)
j_parse_nat_val:
    push    rbx
    push    r12
    push    r13
    call    j_parse_str_to_scratch
    mov     r12d, eax                                   # len
    lea     rsi, [r15 + STR_SCRATCH]
    # Try 64-bit accumulation first if len <= 19
    cmp     r12d, 19
    ja      .Lpnv_big
    xor     rax, rax
    xor     ecx, ecx
.Lpnv_64:
    cmp     ecx, r12d
    jae     .Lpnv_64_done
    movzx   edx, byte ptr [rsi + rcx]
    sub     edx, '0'
    imul    rax, rax, 10
    add     rax, rdx
    inc     ecx
    jmp     .Lpnv_64
.Lpnv_64_done:
    mov     rdi, rax
    call    u64_to_lit_nat
    pop     r13
    pop     r12
    pop     rbx
    ret
.Lpnv_big:
    # Big-int decimal string -> base 2^32 limbs in ARR_SCRATCH
    mov     dword ptr [r15 + ARR_SCRATCH], 0
    mov     ebx, 1                                      # num_limbs
    xor     ecx, ecx                                    # char idx
.Lpnv_bloop:
    cmp     ecx, r12d
    jae     .Lpnv_bdone
    movzx   r13d, byte ptr [rsi + rcx]
    sub     r13d, '0'                                   # carry = digit
    xor     r8d, r8d                                    # limb idx
.Lpnv_mul10:
    cmp     r8d, ebx
    jae     .Lpnv_mcarry
    lea     r9d, [r8d * 4 + ARR_SCRATCH]
    mov     eax, [r15 + r9]
    imul    rax, rax, 10
    add     rax, r13
    mov     [r15 + r9], eax
    mov     r13, rax
    shr     r13, 32
    inc     r8d
    jmp     .Lpnv_mul10
.Lpnv_mcarry:
    test    r13, r13
    jz      .Lpnv_bnext
    lea     r9d, [ebx * 4 + ARR_SCRATCH]
    mov     [r15 + r9], r13d
    inc     ebx
.Lpnv_bnext:
    inc     ecx
    jmp     .Lpnv_bloop
.Lpnv_bdone:
    mov     edi, ebx
    call    aux_alloc
    mov     r13d, eax
    xor     ecx, ecx
.Lpnv_bcopy:
    cmp     ecx, ebx
    jae     .Lpnv_bmk
    lea     r8d, [ecx * 4 + ARR_SCRATCH]
    mov     edx, [r15 + r8]
    lea     r9d, [r13d + ecx * 4]
    mov     [r15 + r9], edx
    inc     ecx
    jmp     .Lpnv_bcopy
.Lpnv_bmk:
    mov     edi, r13d
    mov     esi, ebx
    call    expr_mk_lit_nat_big
    pop     r13
    pop     r12
    pop     rbx
    ret

# =============================================================================
# OBJECT PARSERS FOR PRIMITIVES & DECLARATIONS
# =============================================================================

# parse_obj_str() -> eax (NameId)
parse_obj_str:
    push    rbx
    push    r12
    xor     ebx, ebx                                    # pre (NameId)
    xor     r12d, r12d                                  # str_off
    mov     dil, '{'
    call    j_expect
.Lpos_loop:
    call    j_peek
    cmp     eax, '}'
    je      .Lpos_end
    call    j_read_key
    lea     rdi, [rip + k_pre]
    mov     esi, 3
    call    j_key_eq
    test    eax, eax
    jnz     .Lpos_pre
    lea     rdi, [rip + k_str]
    mov     esi, 3
    call    j_key_eq
    test    eax, eax
    jnz     .Lpos_str
    call    j_skip_value
    jmp     .Lpos_next
.Lpos_pre:
    call    j_parse_u64
    mov     ebx, [r15 + rax * 4 + NAME_MAP]
    jmp     .Lpos_next
.Lpos_str:
    call    j_parse_str_to_scratch
    lea     rdi, [r15 + STR_SCRATCH]
    mov     esi, eax
    call    str_intern
    mov     r12d, eax
.Lpos_next:
    call    j_peek
    cmp     eax, ','
    jne     .Lpos_end
    inc     qword ptr [rip + g_jp]
    jmp     .Lpos_loop
.Lpos_end:
    mov     dil, '}'
    call    j_expect
    mov     edi, ebx
    mov     esi, r12d
    call    name_mk_str
    pop     r12
    pop     rbx
    ret

# parse_obj_num() -> eax (NameId)
parse_obj_num:
    push    rbx
    push    r12
    xor     ebx, ebx
    xor     r12d, r12d
    mov     dil, '{'
    call    j_expect
.Lpon_loop:
    call    j_peek
    cmp     eax, '}'
    je      .Lpon_end
    call    j_read_key
    lea     rdi, [rip + k_pre]
    mov     esi, 3
    call    j_key_eq
    test    eax, eax
    jnz     .Lpon_pre
    lea     rdi, [rip + k_i]
    mov     esi, 1
    call    j_key_eq
    test    eax, eax
    jnz     .Lpon_i
    call    j_skip_value
    jmp     .Lpon_next
.Lpon_pre:
    call    j_parse_u64
    mov     ebx, [r15 + rax * 4 + NAME_MAP]
    jmp     .Lpon_next
.Lpon_i:
    call    j_parse_u64
    mov     r12d, eax
.Lpon_next:
    call    j_peek
    cmp     eax, ','
    jne     .Lpon_end
    inc     qword ptr [rip + g_jp]
    jmp     .Lpon_loop
.Lpon_end:
    mov     dil, '}'
    call    j_expect
    mov     edi, ebx
    mov     esi, r12d
    call    name_mk_num
    pop     r12
    pop     rbx
    ret

# parse_pair_lvl() -> eax=l1, edx=l2
parse_pair_lvl:
    push    rbx
    mov     dil, '['
    call    j_expect
    call    j_parse_u64
    mov     ebx, [r15 + rax * 4 + LEVEL_MAP]
    mov     dil, ','
    call    j_expect
    call    j_parse_u64
    mov     edx, [r15 + rax * 4 + LEVEL_MAP]
    push    rdx
    mov     dil, ']'
    call    j_expect
    pop     rdx
    mov     eax, ebx
    pop     rbx
    ret

# parse_obj_const() -> eax (ExprId)
parse_obj_const:
    push    rbx
    push    r12
    push    r13
    xor     ebx, ebx                                    # name
    xor     r12d, r12d                                  # lvls_off
    xor     r13d, r13d                                  # lvls_len
    mov     dil, '{'
    call    j_expect
.Lpoc_loop:
    call    j_peek
    cmp     eax, '}'
    je      .Lpoc_end
    call    j_read_key
    lea     rdi, [rip + k_name]
    mov     esi, 4
    call    j_key_eq
    test    eax, eax
    jnz     .Lpoc_name
    lea     rdi, [rip + k_us]
    mov     esi, 2
    call    j_key_eq
    test    eax, eax
    jnz     .Lpoc_us
    call    j_skip_value
    jmp     .Lpoc_next
.Lpoc_name:
    call    j_parse_u64
    mov     ebx, [r15 + rax * 4 + NAME_MAP]
    jmp     .Lpoc_next
.Lpoc_us:
    mov     edi, LEVEL_MAP
    call    j_parse_mapped_arr
    mov     r12d, eax
    mov     r13d, edx
.Lpoc_next:
    call    j_peek
    cmp     eax, ','
    jne     .Lpoc_end
    inc     qword ptr [rip + g_jp]
    jmp     .Lpoc_loop
.Lpoc_end:
    mov     dil, '}'
    call    j_expect
    mov     edi, ebx
    mov     esi, r12d
    mov     edx, r13d
    call    expr_mk_const
    pop     r13
    pop     r12
    pop     rbx
    ret

# parse_obj_app() -> eax (ExprId)
parse_obj_app:
    push    rbx
    push    r12
    xor     ebx, ebx
    xor     r12d, r12d
    mov     dil, '{'
    call    j_expect
.Lpoa_loop:
    call    j_peek
    cmp     eax, '}'
    je      .Lpoa_end
    call    j_read_key
    lea     rdi, [rip + k_fn]
    mov     esi, 2
    call    j_key_eq
    test    eax, eax
    jnz     .Lpoa_fn
    lea     rdi, [rip + k_arg]
    mov     esi, 3
    call    j_key_eq
    test    eax, eax
    jnz     .Lpoa_arg
    call    j_skip_value
    jmp     .Lpoa_next
.Lpoa_fn:
    call    j_parse_u64
    mov     ebx, [r15 + rax * 4 + EXPR_MAP]
    jmp     .Lpoa_next
.Lpoa_arg:
    call    j_parse_u64
    mov     r12d, [r15 + rax * 4 + EXPR_MAP]
.Lpoa_next:
    call    j_peek
    cmp     eax, ','
    jne     .Lpoa_end
    inc     qword ptr [rip + g_jp]
    jmp     .Lpoa_loop
.Lpoa_end:
    mov     dil, '}'
    call    j_expect
    mov     edi, ebx
    mov     esi, r12d
    call    expr_mk_app
    pop     r12
    pop     rbx
    ret

# parse_obj_binder(edi=is_forall) -> eax (ExprId)
parse_obj_binder:
    push    rbp
    mov     rbp, rsp
    push    rbx
    push    r12
    push    r13
    push    r14
    sub     rsp, 16
    mov     [rbp - 40], edi                             # is_forall
    xor     ebx, ebx                                    # name
    xor     r12d, r12d                                  # type
    xor     r13d, r13d                                  # body
    xor     r14d, r14d                                  # binfo
    mov     dil, '{'
    call    j_expect
.Lpob_loop:
    call    j_peek
    cmp     eax, '}'
    je      .Lpob_end
    call    j_read_key
    lea     rdi, [rip + k_name]
    mov     esi, 4
    call    j_key_eq
    test    eax, eax
    jnz     .Lpob_name
    lea     rdi, [rip + k_type]
    mov     esi, 4
    call    j_key_eq
    test    eax, eax
    jnz     .Lpob_type
    lea     rdi, [rip + k_body]
    mov     esi, 4
    call    j_key_eq
    test    eax, eax
    jnz     .Lpob_body
    lea     rdi, [rip + k_binderInfo]
    mov     esi, 10
    call    j_key_eq
    test    eax, eax
    jnz     .Lpob_binfo
    call    j_skip_value
    jmp     .Lpob_next
.Lpob_name:
    call    j_parse_u64
    mov     ebx, [r15 + rax * 4 + NAME_MAP]
    jmp     .Lpob_next
.Lpob_type:
    call    j_parse_u64
    mov     r12d, [r15 + rax * 4 + EXPR_MAP]
    jmp     .Lpob_next
.Lpob_body:
    call    j_parse_u64
    mov     r13d, [r15 + rax * 4 + EXPR_MAP]
    jmp     .Lpob_next
.Lpob_binfo:
    call    j_parse_binder_info
    mov     r14d, eax
.Lpob_next:
    call    j_peek
    cmp     eax, ','
    jne     .Lpob_end
    inc     qword ptr [rip + g_jp]
    jmp     .Lpob_loop
.Lpob_end:
    mov     dil, '}'
    call    j_expect
    mov     edi, ebx
    mov     esi, r12d
    mov     edx, r13d
    mov     ecx, r14d
    cmp     dword ptr [rbp - 40], 0
    jne     .Lpob_fa
    call    expr_mk_lam
    jmp     .Lpob_ret
.Lpob_fa:
    call    expr_mk_forall
.Lpob_ret:
    add     rsp, 16
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    pop     rbp
    ret

# parse_obj_let() -> eax (ExprId)
parse_obj_let:
    push    rbx
    push    r12
    push    r13
    push    r14
    xor     ebx, ebx                                    # name
    xor     r12d, r12d                                  # type
    xor     r13d, r13d                                  # value
    xor     r14d, r14d                                  # body
    mov     dil, '{'
    call    j_expect
.Lpol_loop:
    call    j_peek
    cmp     eax, '}'
    je      .Lpol_end
    call    j_read_key
    lea     rdi, [rip + k_name]
    mov     esi, 4
    call    j_key_eq
    test    eax, eax
    jnz     .Lpol_name
    lea     rdi, [rip + k_type]
    mov     esi, 4
    call    j_key_eq
    test    eax, eax
    jnz     .Lpol_type
    lea     rdi, [rip + k_value]
    mov     esi, 5
    call    j_key_eq
    test    eax, eax
    jnz     .Lpol_val
    lea     rdi, [rip + k_body]
    mov     esi, 4
    call    j_key_eq
    test    eax, eax
    jnz     .Lpol_body
    call    j_skip_value
    jmp     .Lpol_next
.Lpol_name:
    call    j_parse_u64
    mov     ebx, [r15 + rax * 4 + NAME_MAP]
    jmp     .Lpol_next
.Lpol_type:
    call    j_parse_u64
    mov     r12d, [r15 + rax * 4 + EXPR_MAP]
    jmp     .Lpol_next
.Lpol_val:
    call    j_parse_u64
    mov     r13d, [r15 + rax * 4 + EXPR_MAP]
    jmp     .Lpol_next
.Lpol_body:
    call    j_parse_u64
    mov     r14d, [r15 + rax * 4 + EXPR_MAP]
.Lpol_next:
    call    j_peek
    cmp     eax, ','
    jne     .Lpol_end
    inc     qword ptr [rip + g_jp]
    jmp     .Lpol_loop
.Lpol_end:
    mov     dil, '}'
    call    j_expect
    mov     edi, ebx
    mov     esi, r12d
    mov     edx, r13d
    mov     ecx, r14d
    call    expr_mk_let
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    ret

# parse_obj_proj() -> eax (ExprId)
parse_obj_proj:
    push    rbx
    push    r12
    push    r13
    xor     ebx, ebx                                    # typeName
    xor     r12d, r12d                                  # idx
    xor     r13d, r13d                                  # struct
    mov     dil, '{'
    call    j_expect
.Lpop_loop:
    call    j_peek
    cmp     eax, '}'
    je      .Lpop_end
    call    j_read_key
    lea     rdi, [rip + k_typeName]
    mov     esi, 8
    call    j_key_eq
    test    eax, eax
    jnz     .Lpop_tn
    lea     rdi, [rip + k_idx]
    mov     esi, 3
    call    j_key_eq
    test    eax, eax
    jnz     .Lpop_idx
    lea     rdi, [rip + k_struct]
    mov     esi, 6
    call    j_key_eq
    test    eax, eax
    jnz     .Lpop_st
    call    j_skip_value
    jmp     .Lpop_next
.Lpop_tn:
    call    j_parse_u64
    mov     ebx, [r15 + rax * 4 + NAME_MAP]
    jmp     .Lpop_next
.Lpop_idx:
    call    j_parse_u64
    mov     r12d, eax
    jmp     .Lpop_next
.Lpop_st:
    call    j_parse_u64
    mov     r13d, [r15 + rax * 4 + EXPR_MAP]
.Lpop_next:
    call    j_peek
    cmp     eax, ','
    jne     .Lpop_end
    inc     qword ptr [rip + g_jp]
    jmp     .Lpop_loop
.Lpop_end:
    mov     dil, '}'
    call    j_expect
    mov     edi, ebx
    mov     esi, r12d
    mov     edx, r13d
    call    expr_mk_proj
    pop     r13
    pop     r12
    pop     rbx
    ret

# parse_obj_mdata() -> eax (ExprId)
parse_obj_mdata:
    push    rbx
    xor     ebx, ebx
    mov     dil, '{'
    call    j_expect
.Lpom_loop:
    call    j_peek
    cmp     eax, '}'
    je      .Lpom_end
    call    j_read_key
    lea     rdi, [rip + k_expr]
    mov     esi, 4
    call    j_key_eq
    test    eax, eax
    jnz     .Lpom_expr
    call    j_skip_value
    jmp     .Lpom_next
.Lpom_expr:
    call    j_parse_u64
    mov     ebx, [r15 + rax * 4 + EXPR_MAP]
.Lpom_next:
    call    j_peek
    cmp     eax, ','
    jne     .Lpom_end
    inc     qword ptr [rip + g_jp]
    jmp     .Lpom_loop
.Lpom_end:
    mov     dil, '}'
    call    j_expect
    mov     edi, ebx
    call    expr_mk_mdata
    pop     rbx
    ret

# =============================================================================
# DECLARATION OBJECT PARSERS
# =============================================================================

# parse_decl_common(edi=decl_kind: 1=axiom, 2=def, 3=thm, 4=opaque, 5=quot) -> eax (1/0)
# Supports both v3.1 single object {...} and v3.0 array [{...}, ...].
parse_decl_common:
    push    rbx
    mov     ebx, edi
    call    j_peek
    cmp     eax, '['
    jne     .Lpdc_single
    inc     qword ptr [rip + g_jp]
    call    j_peek
    cmp     eax, ']'
    je      .Lpdc_arr_empty
.Lpdc_arr_loop:
    mov     edi, ebx
    call    parse_decl_common_one
    test    eax, eax
    jz      .Lpdc_arr_fail
    call    j_peek
    cmp     eax, ','
    jne     .Lpdc_arr_end
    inc     qword ptr [rip + g_jp]
    jmp     .Lpdc_arr_loop
.Lpdc_arr_empty:
    inc     qword ptr [rip + g_jp]
    mov     eax, 1
    pop     rbx
    ret
.Lpdc_arr_end:
    mov     dil, ']'
    call    j_expect
    mov     eax, 1
    pop     rbx
    ret
.Lpdc_arr_fail:
    xor     eax, eax
    pop     rbx
    ret
.Lpdc_single:
    mov     edi, ebx
    call    parse_decl_common_one
    pop     rbx
    ret

parse_decl_common_one:
    push    rbp
    mov     rbp, rsp
    push    rbx
    push    r12
    push    r13
    push    r14
    sub     rsp, 48
    mov     [rbp - 40], edi                             # decl_kind
    mov     dword ptr [rbp - 44], 0                     # name
    mov     dword ptr [rbp - 48], 0                     # lparams_off
    mov     dword ptr [rbp - 52], 0                     # lparams_len
    mov     dword ptr [rbp - 56], 0                     # type
    mov     dword ptr [rbp - 60], 0                     # value
    mov     dword ptr [rbp - 64], 0                     # hints / quot_kind

    mov     dil, '{'
    call    j_expect
.Lpdc_loop:
    call    j_peek
    cmp     eax, '}'
    je      .Lpdc_end
    call    j_read_key

    lea     rdi, [rip + k_name]
    mov     esi, 4
    call    j_key_eq
    test    eax, eax
    jnz     .Lpdc_name

    lea     rdi, [rip + k_levelParams]
    mov     esi, 11
    call    j_key_eq
    test    eax, eax
    jnz     .Lpdc_lp

    lea     rdi, [rip + k_type]
    mov     esi, 4
    call    j_key_eq
    test    eax, eax
    jnz     .Lpdc_type

    lea     rdi, [rip + k_value]
    mov     esi, 5
    call    j_key_eq
    test    eax, eax
    jnz     .Lpdc_val

    lea     rdi, [rip + k_hints]
    mov     esi, 5
    call    j_key_eq
    test    eax, eax
    jnz     .Lpdc_hints

    lea     rdi, [rip + k_kind]
    mov     esi, 4
    call    j_key_eq
    test    eax, eax
    jnz     .Lpdc_qkind

    call    j_skip_value
    jmp     .Lpdc_next

.Lpdc_name:
    call    j_parse_u64
    mov     eax, [r15 + rax * 4 + NAME_MAP]
    mov     [rbp - 44], eax
    jmp     .Lpdc_next
.Lpdc_lp:
    mov     edi, NAME_MAP
    call    j_parse_mapped_arr
    mov     [rbp - 48], eax
    mov     [rbp - 52], edx
    jmp     .Lpdc_next
.Lpdc_type:
    call    j_parse_u64
    mov     eax, [r15 + rax * 4 + EXPR_MAP]
    mov     [rbp - 56], eax
    jmp     .Lpdc_next
.Lpdc_val:
    call    j_parse_u64
    mov     eax, [r15 + rax * 4 + EXPR_MAP]
    mov     [rbp - 60], eax
    jmp     .Lpdc_next
.Lpdc_hints:
    call    j_parse_hints
    mov     [rbp - 64], eax
    jmp     .Lpdc_next
.Lpdc_qkind:
    call    j_parse_str_to_scratch
    mov     edx, eax
    lea     rdi, [rip + k_type]
    mov     esi, 4
    call    j_key_eq
    test    eax, eax
    jnz     .Lpdc_qk0
    lea     rdi, [rip + k_ctor]
    mov     esi, 4
    call    j_key_eq
    test    eax, eax
    jnz     .Lpdc_qk1
    lea     rdi, [rip + k_lift]
    mov     esi, 4
    call    j_key_eq
    test    eax, eax
    jnz     .Lpdc_qk2
    mov     dword ptr [rbp - 64], 3
    jmp     .Lpdc_next
.Lpdc_qk0:
    mov     dword ptr [rbp - 64], 0
    jmp     .Lpdc_next
.Lpdc_qk1:
    mov     dword ptr [rbp - 64], 1
    jmp     .Lpdc_next
.Lpdc_qk2:
    mov     dword ptr [rbp - 64], 2
.Lpdc_next:
    call    j_peek
    cmp     eax, ','
    jne     .Lpdc_end
    inc     qword ptr [rip + g_jp]
    jmp     .Lpdc_loop

.Lpdc_end:
    mov     dil, '}'
    call    j_expect

    mov     r14d, [rip + g_expr_cnt]
    mov     [rip + g_decl_mark], r14d

    mov     edi, [rbp - 44]                             # name
    mov     esi, [rbp - 48]                             # lparams_off
    mov     edx, [rbp - 52]                             # lparams_len
    mov     ecx, [rbp - 56]                             # type
    mov     r8d, [rbp - 60]                             # value
    mov     r9d, [rbp - 64]                             # hints / quot_kind

    mov     eax, [rbp - 40]
    cmp     eax, 1
    je      .Lpdc_do_ax
    cmp     eax, 2
    je      .Lpdc_do_def
    cmp     eax, 3
    je      .Lpdc_do_thm
    cmp     eax, 4
    je      .Lpdc_do_opq
    mov     r8d, r9d                                    # quot_kind
    call    add_quot_decl
    jmp     .Lpdc_after
.Lpdc_do_ax:
    call    add_axiom
    jmp     .Lpdc_after
.Lpdc_do_def:
    cmp     dword ptr [rip + g_num_jobs], 1
    ja      .Lpdc_par_def
    call    add_def
    jmp     .Lpdc_after
.Lpdc_par_def:
    call    par_register_def
    jmp     .Lpdc_after
.Lpdc_do_thm:
    cmp     dword ptr [rip + g_num_jobs], 1
    ja      .Lpdc_par_thm
    call    add_thm
    jmp     .Lpdc_after
.Lpdc_par_thm:
    call    par_register_thm
    jmp     .Lpdc_after
.Lpdc_do_opq:
    cmp     dword ptr [rip + g_num_jobs], 1
    ja      .Lpdc_par_opq
    call    add_opaque
    jmp     .Lpdc_after
.Lpdc_par_opq:
    call    par_register_opaque
.Lpdc_after:
    mov     dword ptr [rip + g_decl_mark], 0xFFFFFFFF
    test    eax, eax
    jz      .Lpdc_ret
    mov     ebx, eax
    mov     edi, r14d
    call    expr_reclaim_fast
    mov     eax, ebx
.Lpdc_ret:
    add     rsp, 48
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    pop     rbp
    ret

# parse_ind_type(rdi=dst_ptr_64) — parses one InductiveVal into 36B IndRec
parse_ind_type:
    push    rbx
    mov     rbx, rdi
    # Zero 36 bytes
    xor     eax, eax
    mov     [rbx],      rax
    mov     [rbx + 8],  rax
    mov     [rbx + 16], rax
    mov     [rbx + 24], rax
    mov     [rbx + 32], eax
    mov     dil, '{'
    call    j_expect
.Lpit_loop:
    call    j_peek
    cmp     eax, '}'
    je      .Lpit_end
    call    j_read_key

    lea     rdi, [rip + k_name]
    mov     esi, 4
    call    j_key_eq
    test    eax, eax
    jnz     .Lpit_name
    lea     rdi, [rip + k_levelParams]
    mov     esi, 11
    call    j_key_eq
    test    eax, eax
    jnz     .Lpit_lp
    lea     rdi, [rip + k_type]
    mov     esi, 4
    call    j_key_eq
    test    eax, eax
    jnz     .Lpit_type
    lea     rdi, [rip + k_numParams]
    mov     esi, 9
    call    j_key_eq
    test    eax, eax
    jnz     .Lpit_np
    lea     rdi, [rip + k_numIndices]
    mov     esi, 10
    call    j_key_eq
    test    eax, eax
    jnz     .Lpit_ni
    lea     rdi, [rip + k_ctors]
    mov     esi, 5
    call    j_key_eq
    test    eax, eax
    jnz     .Lpit_ctors
    lea     rdi, [rip + k_isRec]
    mov     esi, 5
    call    j_key_eq
    test    eax, eax
    jnz     .Lpit_isrec
    lea     rdi, [rip + k_all]
    mov     esi, 3
    call    j_key_eq
    test    eax, eax
    jnz     .Lpit_all
    call    j_skip_value
    jmp     .Lpit_next

.Lpit_name:
    call    j_parse_u64
    mov     eax, [r15 + rax * 4 + NAME_MAP]
    mov     [rbx], eax
    jmp     .Lpit_next
.Lpit_lp:
    mov     edi, NAME_MAP
    call    j_parse_mapped_arr
    mov     [rbx + 4], eax
    mov     [rbx + 8], edx
    jmp     .Lpit_next
.Lpit_type:
    call    j_parse_u64
    mov     eax, [r15 + rax * 4 + EXPR_MAP]
    mov     [rbx + 12], eax
    jmp     .Lpit_next
.Lpit_np:
    call    j_parse_u64
    mov     [rbx + 16], eax
    jmp     .Lpit_next
.Lpit_ni:
    call    j_parse_u64
    mov     [rbx + 20], eax
    jmp     .Lpit_next
.Lpit_ctors:
    mov     edi, NAME_MAP
    call    j_parse_mapped_arr
    mov     [rbx + 24], eax
    mov     [rbx + 28], edx
    jmp     .Lpit_next
.Lpit_isrec:
    call    j_parse_bool
    mov     [rbx + 32], eax
    jmp     .Lpit_next
.Lpit_all:
    mov     edi, NAME_MAP
    call    j_parse_mapped_arr
    mov     ecx, [rip + g_ind_cur_idx]
    cmp     ecx, 64
    jae     .Lpit_next
    lea     r8, [rip + g_ind_all_off]
    mov     [r8 + rcx * 4], eax
    test    edx, edx
    jnz     .Lpit_all_nz
    mov     edx, 0xFFFFFFFF                             # mark explicit empty "all": []
.Lpit_all_nz:
    lea     r8, [rip + g_ind_all_len]
    mov     [r8 + rcx * 4], edx
.Lpit_next:
    call    j_peek
    cmp     eax, ','
    jne     .Lpit_end
    inc     qword ptr [rip + g_jp]
    jmp     .Lpit_loop
.Lpit_end:
    mov     dil, '}'
    call    j_expect
    pop     rbx
    ret

# parse_ind_ctor(rdi=dst_ptr_64) — parses one ConstructorVal into 32B CtorRec
parse_ind_ctor:
    push    rbx
    mov     rbx, rdi
    xor     eax, eax
    mov     [rbx],      rax
    mov     [rbx + 8],  rax
    mov     [rbx + 16], rax
    mov     [rbx + 24], rax
    mov     dil, '{'
    call    j_expect
.Lpic_loop:
    call    j_peek
    cmp     eax, '}'
    je      .Lpic_end
    call    j_read_key

    lea     rdi, [rip + k_name]
    mov     esi, 4
    call    j_key_eq
    test    eax, eax
    jnz     .Lpic_name
    lea     rdi, [rip + k_levelParams]
    mov     esi, 11
    call    j_key_eq
    test    eax, eax
    jnz     .Lpic_lp
    lea     rdi, [rip + k_type]
    mov     esi, 4
    call    j_key_eq
    test    eax, eax
    jnz     .Lpic_type
    lea     rdi, [rip + k_induct]
    mov     esi, 6
    call    j_key_eq
    test    eax, eax
    jnz     .Lpic_ind
    lea     rdi, [rip + k_cidx]
    mov     esi, 4
    call    j_key_eq
    test    eax, eax
    jnz     .Lpic_cidx
    lea     rdi, [rip + k_numParams]
    mov     esi, 9
    call    j_key_eq
    test    eax, eax
    jnz     .Lpic_np
    lea     rdi, [rip + k_numFields]
    mov     esi, 9
    call    j_key_eq
    test    eax, eax
    jnz     .Lpic_nf
    call    j_skip_value
    jmp     .Lpic_next

.Lpic_name:
    call    j_parse_u64
    mov     eax, [r15 + rax * 4 + NAME_MAP]
    mov     [rbx], eax
    jmp     .Lpic_next
.Lpic_lp:
    mov     edi, NAME_MAP
    call    j_parse_mapped_arr
    mov     [rbx + 4], eax
    mov     [rbx + 8], edx
    jmp     .Lpic_next
.Lpic_type:
    call    j_parse_u64
    mov     eax, [r15 + rax * 4 + EXPR_MAP]
    mov     [rbx + 12], eax
    jmp     .Lpic_next
.Lpic_ind:
    call    j_parse_u64
    mov     eax, [r15 + rax * 4 + NAME_MAP]
    mov     [rbx + 16], eax
    jmp     .Lpic_next
.Lpic_cidx:
    call    j_parse_u64
    mov     [rbx + 20], eax
    jmp     .Lpic_next
.Lpic_np:
    call    j_parse_u64
    mov     [rbx + 24], eax
    jmp     .Lpic_next
.Lpic_nf:
    call    j_parse_u64
    mov     [rbx + 28], eax
.Lpic_next:
    call    j_peek
    cmp     eax, ','
    jne     .Lpic_end
    inc     qword ptr [rip + g_jp]
    jmp     .Lpic_loop
.Lpic_end:
    mov     dil, '}'
    call    j_expect
    pop     rbx
    ret

# parse_rec_rules() -> eax=aux_off, edx=num_rules (each rule = 3 u32: ctor, nfields, rhs)
parse_rec_rules:
    push    rbx
    push    r12
    push    r13
    mov     dil, '['
    call    j_expect
    xor     ebx, ebx                                    # num_rules
    call    j_peek
    cmp     eax, ']'
    je      .Lprr_empty
.Lprr_arr:
    imul    r12d, ebx, 12
    add     r12d, IND_RULES_BUF
    mov     dword ptr [r15 + r12],     0
    mov     dword ptr [r15 + r12 + 4], 0
    mov     dword ptr [r15 + r12 + 8], 0
    mov     dil, '{'
    call    j_expect
.Lprr_obj:
    call    j_peek
    cmp     eax, '}'
    je      .Lprr_oend
    call    j_read_key
    lea     rdi, [rip + k_ctor]
    mov     esi, 4
    call    j_key_eq
    test    eax, eax
    jnz     .Lprr_ctor
    lea     rdi, [rip + k_nfields]
    mov     esi, 7
    call    j_key_eq
    test    eax, eax
    jnz     .Lprr_nf
    lea     rdi, [rip + k_rhs]
    mov     esi, 3
    call    j_key_eq
    test    eax, eax
    jnz     .Lprr_rhs
    call    j_skip_value
    jmp     .Lprr_onext
.Lprr_ctor:
    call    j_parse_u64
    mov     eax, [r15 + rax * 4 + NAME_MAP]
    mov     [r15 + r12], eax
    jmp     .Lprr_onext
.Lprr_nf:
    call    j_parse_u64
    mov     [r15 + r12 + 4], eax
    jmp     .Lprr_onext
.Lprr_rhs:
    call    j_parse_u64
    mov     eax, [r15 + rax * 4 + EXPR_MAP]
    mov     [r15 + r12 + 8], eax
.Lprr_onext:
    call    j_peek
    cmp     eax, ','
    jne     .Lprr_oend
    inc     qword ptr [rip + g_jp]
    jmp     .Lprr_obj
.Lprr_oend:
    mov     dil, '}'
    call    j_expect
    inc     ebx
    call    j_peek
    cmp     eax, ','
    jne     .Lprr_aend
    inc     qword ptr [rip + g_jp]
    jmp     .Lprr_arr
.Lprr_empty:
    inc     qword ptr [rip + g_jp]
    xor     eax, eax
    xor     edx, edx
    pop     r13
    pop     r12
    pop     rbx
    ret
.Lprr_aend:
    mov     dil, ']'
    call    j_expect
    imul    edi, ebx, 3
    call    aux_alloc
    mov     r13d, eax
    imul    ecx, ebx, 3
    xor     edx, edx
.Lprr_copy:
    cmp     edx, ecx
    jae     .Lprr_done
    lea     r8d, [edx * 4 + IND_RULES_BUF]
    mov     eax, [r15 + r8]
    lea     r9d, [r13d + edx * 4]
    mov     [r15 + r9], eax
    inc     edx
    jmp     .Lprr_copy
.Lprr_done:
    mov     eax, r13d
    mov     edx, ebx
    pop     r13
    pop     r12
    pop     rbx
    ret

# parse_ind_rec(rdi=dst_ptr_64) — parses one RecursorVal into 44B RecRec
parse_ind_rec:
    push    rbx
    mov     rbx, rdi
    xor     eax, eax
    mov     [rbx],      rax
    mov     [rbx + 8],  rax
    mov     [rbx + 16], rax
    mov     [rbx + 24], rax
    mov     [rbx + 32], rax
    mov     [rbx + 40], eax
    mov     dil, '{'
    call    j_expect
.Lpir_loop:
    call    j_peek
    cmp     eax, '}'
    je      .Lpir_end
    call    j_read_key

    lea     rdi, [rip + k_name]
    mov     esi, 4
    call    j_key_eq
    test    eax, eax
    jnz     .Lpir_name
    lea     rdi, [rip + k_levelParams]
    mov     esi, 11
    call    j_key_eq
    test    eax, eax
    jnz     .Lpir_lp
    lea     rdi, [rip + k_type]
    mov     esi, 4
    call    j_key_eq
    test    eax, eax
    jnz     .Lpir_type
    lea     rdi, [rip + k_numParams]
    mov     esi, 9
    call    j_key_eq
    test    eax, eax
    jnz     .Lpir_np
    lea     rdi, [rip + k_numIndices]
    mov     esi, 10
    call    j_key_eq
    test    eax, eax
    jnz     .Lpir_ni
    lea     rdi, [rip + k_numMotives]
    mov     esi, 10
    call    j_key_eq
    test    eax, eax
    jnz     .Lpir_nmot
    lea     rdi, [rip + k_numMinors]
    mov     esi, 9
    call    j_key_eq
    test    eax, eax
    jnz     .Lpir_nmin
    lea     rdi, [rip + k_rules]
    mov     esi, 5
    call    j_key_eq
    test    eax, eax
    jnz     .Lpir_rules
    lea     rdi, [rip + k_k]
    mov     esi, 1
    call    j_key_eq
    test    eax, eax
    jnz     .Lpir_k
    call    j_skip_value
    jmp     .Lpir_next

.Lpir_name:
    call    j_parse_u64
    mov     eax, [r15 + rax * 4 + NAME_MAP]
    mov     [rbx], eax
    jmp     .Lpir_next
.Lpir_lp:
    mov     edi, NAME_MAP
    call    j_parse_mapped_arr
    mov     [rbx + 4], eax
    mov     [rbx + 8], edx
    jmp     .Lpir_next
.Lpir_type:
    call    j_parse_u64
    mov     eax, [r15 + rax * 4 + EXPR_MAP]
    mov     [rbx + 12], eax
    jmp     .Lpir_next
.Lpir_np:
    call    j_parse_u64
    mov     [rbx + 16], eax
    jmp     .Lpir_next
.Lpir_ni:
    call    j_parse_u64
    mov     [rbx + 20], eax
    jmp     .Lpir_next
.Lpir_nmot:
    call    j_parse_u64
    mov     [rbx + 24], eax
    jmp     .Lpir_next
.Lpir_nmin:
    call    j_parse_u64
    mov     [rbx + 28], eax
    jmp     .Lpir_next
.Lpir_rules:
    call    parse_rec_rules
    mov     [rbx + 32], eax
    mov     [rbx + 36], edx
    jmp     .Lpir_next
.Lpir_k:
    call    j_parse_bool
    mov     [rbx + 40], eax
.Lpir_next:
    call    j_peek
    cmp     eax, ','
    jne     .Lpir_end
    inc     qword ptr [rip + g_jp]
    jmp     .Lpir_loop
.Lpir_end:
    mov     dil, '}'
    call    j_expect
    pop     rbx
    ret

# parse_decl_inductive() -> eax (1/0)
parse_decl_inductive:
    push    rbx
    push    r12
    push    r13
    push    r14
    xor     r12d, r12d                                  # num_types
    xor     r13d, r13d                                  # num_ctors
    xor     r14d, r14d                                  # num_recs
    mov     dil, '{'
    call    j_expect
.Lpdi_loop:
    call    j_peek
    cmp     eax, '}'
    je      .Lpdi_end
    call    j_read_key

    lea     rdi, [rip + k_types]
    mov     esi, 5
    call    j_key_eq
    test    eax, eax
    jnz     .Lpdi_types
    lea     rdi, [rip + k_inductiveVals]
    mov     esi, 13
    call    j_key_eq
    test    eax, eax
    jnz     .Lpdi_types
    lea     rdi, [rip + k_ctors]
    mov     esi, 5
    call    j_key_eq
    test    eax, eax
    jnz     .Lpdi_ctors
    lea     rdi, [rip + k_constructorVals]
    mov     esi, 15
    call    j_key_eq
    test    eax, eax
    jnz     .Lpdi_ctors
    lea     rdi, [rip + k_recs]
    mov     esi, 4
    call    j_key_eq
    test    eax, eax
    jnz     .Lpdi_recs
    lea     rdi, [rip + k_recursorVals]
    mov     esi, 12
    call    j_key_eq
    test    eax, eax
    jnz     .Lpdi_recs
    call    j_skip_value
    jmp     .Lpdi_next

.Lpdi_types:
    mov     dil, '['
    call    j_expect
    call    j_peek
    cmp     eax, ']'
    je      .Lpdi_tclose
.Lpdi_tloop:
    mov     [rip + g_ind_cur_idx], r12d
    cmp     r12d, 64
    jae     .Lpdi_tloop_go
    lea     rax, [rip + g_ind_all_len]
    mov     dword ptr [rax + r12 * 4], 0
.Lpdi_tloop_go:
    imul    eax, r12d, 36
    lea     rdi, [r15 + rax + IND_TYPES_BUF]
    call    parse_ind_type
    inc     r12d
    call    j_peek
    cmp     eax, ','
    jne     .Lpdi_tclose
    inc     qword ptr [rip + g_jp]
    jmp     .Lpdi_tloop
.Lpdi_tclose:
    mov     dil, ']'
    call    j_expect
    jmp     .Lpdi_next

.Lpdi_ctors:
    mov     dil, '['
    call    j_expect
    call    j_peek
    cmp     eax, ']'
    je      .Lpdi_cclose
.Lpdi_cloop:
    imul    eax, r13d, 32
    lea     rdi, [r15 + rax + IND_CTORS_BUF]
    call    parse_ind_ctor
    inc     r13d
    call    j_peek
    cmp     eax, ','
    jne     .Lpdi_cclose
    inc     qword ptr [rip + g_jp]
    jmp     .Lpdi_cloop
.Lpdi_cclose:
    mov     dil, ']'
    call    j_expect
    jmp     .Lpdi_next

.Lpdi_recs:
    mov     dil, '['
    call    j_expect
    call    j_peek
    cmp     eax, ']'
    je      .Lpdi_rclose
.Lpdi_rloop:
    imul    eax, r14d, 44
    lea     rdi, [r15 + rax + IND_RECS_BUF]
    call    parse_ind_rec
    inc     r14d
    call    j_peek
    cmp     eax, ','
    jne     .Lpdi_rclose
    inc     qword ptr [rip + g_jp]
    jmp     .Lpdi_rloop
.Lpdi_rclose:
    mov     dil, ']'
    call    j_expect

.Lpdi_next:
    call    j_peek
    cmp     eax, ','
    jne     .Lpdi_end
    inc     qword ptr [rip + g_jp]
    jmp     .Lpdi_loop

.Lpdi_end:
    mov     dil, '}'
    call    j_expect
    # Soundness: verify every IndRec's "all" list matches types[0..r12d-1].name
    # (rejects inductive-forged-all and inductive-split-all!).
    xor     ebx, ebx
.Lpdi_chk_all_i:
    cmp     ebx, r12d
    jae     .Lpdi_call_grp
    cmp     ebx, 64
    jae     .Lpdi_call_grp
    lea     rax, [rip + g_ind_all_len]
    mov     ecx, [rax + rbx * 4]
    test    ecx, ecx
    jz      .Lpdi_chk_all_next                          # "all" omitted
    cmp     ecx, r12d
    jne     .Lpdi_all_bad
    lea     rax, [rip + g_ind_all_off]
    mov     r8d, [rax + rbx * 4]                        # all_off
    xor     edx, edx
.Lpdi_chk_all_j:
    cmp     edx, r12d
    jae     .Lpdi_chk_all_next
    lea     r9d, [r8d + edx * 4]
    mov     r10d, [r15 + r9]                            # all[j]
    imul    eax, edx, 36
    cmp     r10d, [r15 + rax + IND_TYPES_BUF]           # types[j].name
    jne     .Lpdi_all_bad
    inc     edx
    jmp     .Lpdi_chk_all_j
.Lpdi_chk_all_next:
    inc     ebx
    jmp     .Lpdi_chk_all_i
.Lpdi_all_bad:
    mov     edi, 9                                      # ERR_INVALID_IND
    xor     esi, esi
    xor     edx, edx
    call    set_error
    xor     eax, eax
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    ret
.Lpdi_call_grp:
    mov     eax, [rip + g_expr_cnt]
    mov     [rip + g_decl_mark], eax
    mov     edi, IND_TYPES_BUF
    mov     esi, r12d
    mov     edx, IND_CTORS_BUF
    mov     ecx, r13d
    mov     r8d, IND_RECS_BUF
    mov     r9d, r14d
    call    add_inductive_group
    push    rax
    mov     edi, [rip + g_decl_mark]
    mov     dword ptr [rip + g_decl_mark], 0xFFFFFFFF
    call    expr_reclaim_fast
    pop     rax
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    ret

# =============================================================================
# ndj_process_line(rdi=line_ptr, rsi=line_len) -> eax (1=ok, 0=err)
# =============================================================================
.globl ndj_process_line
ndj_process_line:
    push    rbp
    mov     rbp, rsp
    push    rbx
    push    r12
    push    r13
    push    r14
    sub     rsp, 32
    # Save original line_ptr / line_len in [rbp-40] / [rbp-48] for fallback
    mov     [rbp - 40], rdi
    mov     [rbp - 48], rsi

    # Fast-paths for the 5 dominant lean4export v3.1.0 line formats (>95% of corpus!)
    # Any byte mismatch falls through cleanly to .Lnpl_slow (general JSON parser).
    cmp     rsi, 14
    jb      .Lnpl_slow
    lea     r13, [rdi + rsi]            # r13 = end_ptr
    mov     rax, [rdi]

    # --- Fast path 1: {"app":{"arg":<u32>,"fn":<u32>},"ie":<u32>} ---
    mov     rcx, 0x7B3A22707061227B     # {"app":{
    cmp     rax, rcx
    jne     .Lfp_chk_in
    cmp     dword ptr [rdi + 8], 0x67726122  # "arg
    jne     .Lnpl_slow
    cmp     word ptr [rdi + 12], 0x3A22      # ":
    jne     .Lnpl_slow
    lea     r12, [rdi + 14]
    call    fast_parse_u32
    jc      .Lnpl_slow
    mov     ebx, eax                    # arg_idx
    lea     rax, [r12 + 14]
    cmp     rax, r13
    ja      .Lnpl_slow
    cmp     dword ptr [r12], 0x6E66222C      # ,"fn
    jne     .Lnpl_slow
    cmp     word ptr [r12 + 4], 0x3A22       # ":
    jne     .Lnpl_slow
    add     r12, 6
    call    fast_parse_u32
    jc      .Lnpl_slow
    mov     r14d, eax                   # fn_idx
    lea     rax, [r12 + 8]
    cmp     rax, r13
    ja      .Lnpl_slow
    cmp     dword ptr [r12], 0x69222C7D      # },"i
    jne     .Lnpl_slow
    cmp     word ptr [r12 + 4], 0x2265       # e"
    jne     .Lnpl_slow
    cmp     byte ptr [r12 + 6], ':'
    jne     .Lnpl_slow
    add     r12, 7
    call    fast_parse_u32
    jc      .Lnpl_slow
    cmp     r12, r13
    jae     .Lnpl_slow
    cmp     byte ptr [r12], '}'
    jne     .Lnpl_slow
    mov     r12d, eax                   # ie_idx
    mov     edi, [r15 + r14 * 4 + EXPR_MAP]
    mov     esi, [r15 + rbx * 4 + EXPR_MAP]
    call    expr_mk_app
    mov     [r15 + r12 * 4 + EXPR_MAP], eax
    mov     eax, 1
    jmp     .Lnpl_ret

.Lfp_chk_in:
    # --- Fast path 2: {"in":<u32>,"str":{"pre":<u32>,"str":"<no-esc>"}} ---
    cmp     eax, 0x6E69227B             # {"in
    jne     .Lfp_chk_bvar
    cmp     word ptr [rdi + 4], 0x3A22  # ":
    jne     .Lnpl_slow
    lea     r12, [rdi + 6]
    call    fast_parse_u32
    jc      .Lnpl_slow
    mov     ebx, eax                    # in_idx
    lea     rax, [r12 + 24]
    cmp     rax, r13
    ja      .Lnpl_slow
    mov     rcx, 0x7B3A22727473222C     # ,"str":{
    cmp     [r12], rcx
    jne     .Lnpl_slow
    cmp     dword ptr [r12 + 8], 0x65727022  # "pre
    jne     .Lnpl_slow
    cmp     word ptr [r12 + 12], 0x3A22      # ":
    jne     .Lnpl_slow
    add     r12, 14
    call    fast_parse_u32
    jc      .Lnpl_slow
    mov     r14d, eax                   # pre_idx
    lea     rax, [r12 + 11]
    cmp     rax, r13
    ja      .Lnpl_slow
    mov     rcx, 0x223A22727473222C     # ,"str":"
    cmp     [r12], rcx
    jne     .Lnpl_slow
    add     r12, 8
    mov     rdx, r12                    # str_start
    movdqa  xmm0, [rip + .Lc_ndj_quote]
    movdqa  xmm1, [rip + .Lc_ndj_bslash]
.Lfp_in_sse:
    lea     rax, [r12 + 16]
    cmp     rax, r13
    ja      .Lfp_in_tail
    movdqu  xmm2, [r12]
    movdqa  xmm3, xmm2
    pcmpeqb xmm2, xmm0
    pcmpeqb xmm3, xmm1
    por     xmm2, xmm3
    pmovmskb eax, xmm2
    test    eax, eax
    jnz     .Lfp_in_hit
    add     r12, 16
    jmp     .Lfp_in_sse
.Lfp_in_hit:
    bsf     eax, eax
    add     r12, rax
    cmp     byte ptr [r12], '"'
    jne     .Lnpl_slow                  # backslash escape -> general parser
    jmp     .Lfp_in_end
.Lfp_in_tail:
    cmp     r12, r13
    jae     .Lnpl_slow
    movzx   eax, byte ptr [r12]
    cmp     al, '"'
    je      .Lfp_in_end
    cmp     al, '\\'
    je      .Lnpl_slow
    inc     r12
    jmp     .Lfp_in_tail
.Lfp_in_end:
    lea     rax, [r12 + 3]
    cmp     rax, r13
    ja      .Lnpl_slow
    cmp     word ptr [r12 + 1], 0x7D7D  # }}
    jne     .Lnpl_slow
    mov     rdi, rdx                    # str_start
    mov     rsi, r12
    sub     rsi, rdx                    # str_len
    call    str_intern
    mov     edi, [r15 + r14 * 4 + NAME_MAP]
    mov     esi, eax
    call    name_mk_str
    mov     [r15 + rbx * 4 + NAME_MAP], eax
    mov     eax, 1
    jmp     .Lnpl_ret

.Lfp_chk_bvar:
    # --- Fast path 3: {"bvar":<u32>,"ie":<u32>} ---
    mov     rcx, 0x3A2272617662227B     # {"bvar":
    cmp     rax, rcx
    jne     .Lfp_chk_const
    lea     r12, [rdi + 8]
    call    fast_parse_u32
    jc      .Lnpl_slow
    mov     ebx, eax                    # bvar_idx
    lea     rax, [r12 + 7]
    cmp     rax, r13
    ja      .Lnpl_slow
    cmp     dword ptr [r12], 0x6569222C      # ,"ie
    jne     .Lnpl_slow
    cmp     word ptr [r12 + 4], 0x3A22       # ":
    jne     .Lnpl_slow
    add     r12, 6
    call    fast_parse_u32
    jc      .Lnpl_slow
    cmp     r12, r13
    jae     .Lnpl_slow
    cmp     byte ptr [r12], '}'
    jne     .Lnpl_slow
    mov     r14d, eax                   # ie_idx
    mov     edi, ebx
    call    expr_mk_bvar
    mov     [r15 + r14 * 4 + EXPR_MAP], eax
    mov     eax, 1
    jmp     .Lnpl_ret

.Lfp_chk_const:
    # --- Fast path 4: {"const":{"name":<u32>,"us":[...]},"ie":<u32>} ---
    mov     rcx, 0x2274736E6F63227B     # {"const"
    cmp     rax, rcx
    jne     .Lfp_chk_lam
    cmp     rsi, 28
    jb      .Lnpl_slow
    mov     rcx, 0x22656D616E227B3A     # :{"name"
    cmp     [rdi + 8], rcx
    jne     .Lnpl_slow
    cmp     byte ptr [rdi + 16], ':'
    jne     .Lnpl_slow
    lea     r12, [rdi + 17]
    call    fast_parse_u32
    jc      .Lnpl_slow
    mov     ebx, eax                    # name_idx
    lea     rax, [r12 + 10]
    cmp     rax, r13
    ja      .Lnpl_slow
    cmp     dword ptr [r12], 0x7375222C      # ,"us
    jne     .Lnpl_slow
    cmp     word ptr [r12 + 4], 0x3A22       # ":
    jne     .Lnpl_slow
    cmp     byte ptr [r12 + 6], '['
    jne     .Lnpl_slow
    add     r12, 7
    xor     r14d, r14d                  # us_len = 0
    cmp     byte ptr [r12], ']'
    je      .Lfp_const_us_done
.Lfp_const_us_lp:
    call    fast_parse_u32
    jc      .Lnpl_slow
    mov     edx, [r15 + rax * 4 + LEVEL_MAP]
    lea     ecx, [r14d * 4 + ARR_SCRATCH]
    mov     [r15 + rcx], edx
    inc     r14d
    cmp     r12, r13
    jae     .Lnpl_slow
    cmp     byte ptr [r12], ','
    jne     .Lfp_const_us_chk
    inc     r12
    jmp     .Lfp_const_us_lp
.Lfp_const_us_chk:
    cmp     byte ptr [r12], ']'
    jne     .Lnpl_slow
.Lfp_const_us_done:
    inc     r12                         # skip ']'
    lea     rax, [r12 + 8]
    cmp     rax, r13
    ja      .Lnpl_slow
    cmp     dword ptr [r12], 0x69222C7D      # },"i
    jne     .Lnpl_slow
    cmp     word ptr [r12 + 4], 0x2265       # e"
    jne     .Lnpl_slow
    cmp     byte ptr [r12 + 6], ':'
    jne     .Lnpl_slow
    add     r12, 7
    call    fast_parse_u32
    jc      .Lnpl_slow
    cmp     r12, r13
    jae     .Lnpl_slow
    cmp     byte ptr [r12], '}'
    jne     .Lnpl_slow
    mov     r12d, eax                   # ie_idx
    xor     esi, esi                    # us_off = 0
    test    r14d, r14d
    jz      .Lfp_const_mk
    mov     edi, r14d
    call    aux_alloc
    mov     esi, eax
    xor     ecx, ecx
.Lfp_const_cp:
    lea     edx, [ecx * 4 + ARR_SCRATCH]
    mov     r8d, [r15 + rdx]
    lea     edx, [esi + ecx * 4]
    mov     [r15 + rdx], r8d
    inc     ecx
    cmp     ecx, r14d
    jb      .Lfp_const_cp
.Lfp_const_mk:
    mov     edi, [r15 + rbx * 4 + NAME_MAP]
    mov     edx, r14d
    call    expr_mk_const
    mov     [r15 + r12 * 4 + EXPR_MAP], eax
    mov     eax, 1
    jmp     .Lnpl_ret

.Lfp_chk_lam:
    # --- Fast path 5: {"lam":{"binderInfo":"...","body":<u32>,"name":<u32>,"type":<u32>},"ie":<u32>} ---
    #                  {"forallE":{"binderInfo":"...","body":<u32>,"name":<u32>,"type":<u32>},"ie":<u32>}
    mov     rcx, 0x7B3A226D616C227B     # {"lam":{
    cmp     rax, rcx
    je      .Lfp_is_lam
    mov     rcx, 0x6C6C61726F66227B     # {"forall
    cmp     rax, rcx
    jne     .Lnpl_slow
    cmp     rsi, 56
    jb      .Lnpl_slow
    cmp     dword ptr [rdi + 8], 0x7B3A2245  # E":{
    jne     .Lnpl_slow
    mov     dword ptr [rbp - 52], 1     # is_forall = 1
    lea     r12, [rdi + 12]
    jmp     .Lfp_binder_bi
.Lfp_is_lam:
    cmp     rsi, 52
    jb      .Lnpl_slow
    mov     dword ptr [rbp - 52], 0     # is_forall = 0
    lea     r12, [rdi + 8]
.Lfp_binder_bi:
    mov     rcx, 0x497265646E696222     # "binderI
    cmp     [r12], rcx
    jne     .Lnpl_slow
    cmp     dword ptr [r12 + 8], 0x226F666E  # nfo"
    jne     .Lnpl_slow
    cmp     word ptr [r12 + 12], 0x223A      # :"
    jne     .Lnpl_slow
    add     r12, 14
    movzx   eax, byte ptr [r12]
    cmp     al, 'd'
    je      .Lfp_bi_def
    cmp     al, 's'
    je      .Lfp_bi_strict
    cmp     al, 'i'
    jne     .Lnpl_slow
    cmp     byte ptr [r12 + 1], 'm'
    je      .Lfp_bi_imp
    cmp     byte ptr [r12 + 1], 'n'
    jne     .Lnpl_slow
    # instImplicit" (13 bytes)
    cmp     byte ptr [r12 + 12], '"'
    jne     .Lnpl_slow
    add     r12, 13
    mov     dword ptr [rbp - 56], 3
    jmp     .Lfp_binder_body
.Lfp_bi_def:
    # default" (8 bytes)
    cmp     byte ptr [r12 + 7], '"'
    jne     .Lnpl_slow
    add     r12, 8
    mov     dword ptr [rbp - 56], 0
    jmp     .Lfp_binder_body
.Lfp_bi_imp:
    # implicit" (9 bytes)
    cmp     byte ptr [r12 + 8], '"'
    jne     .Lnpl_slow
    add     r12, 9
    mov     dword ptr [rbp - 56], 1
    jmp     .Lfp_binder_body
.Lfp_bi_strict:
    # strictImplicit" (15 bytes)
    cmp     byte ptr [r12 + 14], '"'
    jne     .Lnpl_slow
    add     r12, 15
    mov     dword ptr [rbp - 56], 2
.Lfp_binder_body:
    lea     rax, [r12 + 28]
    cmp     rax, r13
    ja      .Lnpl_slow
    mov     rcx, 0x3A2279646F62222C     # ,"body":
    cmp     [r12], rcx
    jne     .Lnpl_slow
    add     r12, 8
    call    fast_parse_u32
    jc      .Lnpl_slow
    mov     ebx, eax                    # body_idx
    lea     rax, [r12 + 20]
    cmp     rax, r13
    ja      .Lnpl_slow
    mov     rcx, 0x3A22656D616E222C     # ,"name":
    cmp     [r12], rcx
    jne     .Lnpl_slow
    add     r12, 8
    call    fast_parse_u32
    jc      .Lnpl_slow
    mov     r14d, eax                   # name_idx
    lea     rax, [r12 + 16]
    cmp     rax, r13
    ja      .Lnpl_slow
    mov     rcx, 0x3A2265707974222C     # ,"type":
    cmp     [r12], rcx
    jne     .Lnpl_slow
    add     r12, 8
    call    fast_parse_u32
    jc      .Lnpl_slow
    mov     [rbp - 60], eax             # type_idx
    lea     rax, [r12 + 8]
    cmp     rax, r13
    ja      .Lnpl_slow
    cmp     dword ptr [r12], 0x69222C7D      # },"i
    jne     .Lnpl_slow
    cmp     word ptr [r12 + 4], 0x2265       # e"
    jne     .Lnpl_slow
    cmp     byte ptr [r12 + 6], ':'
    jne     .Lnpl_slow
    add     r12, 7
    call    fast_parse_u32
    jc      .Lnpl_slow
    cmp     r12, r13
    jae     .Lnpl_slow
    cmp     byte ptr [r12], '}'
    jne     .Lnpl_slow
    mov     r12d, eax                   # ie_idx
    mov     edi, [r15 + r14 * 4 + NAME_MAP]
    mov     eax, [rbp - 60]
    mov     esi, [r15 + rax * 4 + EXPR_MAP]
    mov     edx, [r15 + rbx * 4 + EXPR_MAP]
    mov     ecx, [rbp - 56]             # binfo
    cmp     dword ptr [rbp - 52], 0
    jne     .Lfp_mk_forall
    call    expr_mk_lam
    jmp     .Lfp_binder_st
.Lfp_mk_forall:
    call    expr_mk_forall
.Lfp_binder_st:
    mov     [r15 + r12 * 4 + EXPR_MAP], eax
    mov     eax, 1
    jmp     .Lnpl_ret

.Lnpl_slow:
    mov     rdi, [rbp - 40]
    mov     rsi, [rbp - 48]
    mov     [rip + g_jp], rdi
    add     rdi, rsi
    mov     [rip + g_je], rdi

    call    j_peek
    cmp     eax, -1
    je      .Lnpl_ok                                    # blank line
    cmp     eax, '{'
    jne     .Lnpl_malformed
    inc     qword ptr [rip + g_jp]

    xor     r12d, r12d                                  # target_kind (0=none, 1=in, 2=il, 3=ie)
    xor     r13d, r13d                                  # target_idx
    xor     r14d, r14d                                  # result_id
    mov     ebx, 1                                      # ok flag

.Lnpl_loop:
    call    j_peek
    cmp     eax, '}'
    je      .Lnpl_end
    call    j_parse_str_to_scratch
    cmp     eax, 0
    jl      .Lnpl_malformed
    mov     edx, eax
    mov     dil, ':'
    push    rdx
    call    j_expect
    pop     rdx
    test    eax, eax
    jz      .Lnpl_malformed

    # Check index keys first: "in", "il", "ie"
    lea     rdi, [rip + k_in]
    mov     esi, 2
    call    j_key_eq
    test    eax, eax
    jnz     .Lnpl_in

    lea     rdi, [rip + k_il]
    mov     esi, 2
    call    j_key_eq
    test    eax, eax
    jnz     .Lnpl_il

    lea     rdi, [rip + k_ie]
    mov     esi, 2
    call    j_key_eq
    test    eax, eax
    jnz     .Lnpl_ie

    # "meta"
    lea     rdi, [rip + k_meta]
    mov     esi, 4
    call    j_key_eq
    test    eax, eax
    jnz     .Lnpl_skip

    # Names: "str", "num"
    lea     rdi, [rip + k_str]
    mov     esi, 3
    call    j_key_eq
    test    eax, eax
    jnz     .Lnpl_str

    lea     rdi, [rip + k_num]
    mov     esi, 3
    call    j_key_eq
    test    eax, eax
    jnz     .Lnpl_num

    # Levels: "succ", "max", "imax", "param"
    lea     rdi, [rip + k_succ]
    mov     esi, 4
    call    j_key_eq
    test    eax, eax
    jnz     .Lnpl_succ

    lea     rdi, [rip + k_max]
    mov     esi, 3
    call    j_key_eq
    test    eax, eax
    jnz     .Lnpl_max

    lea     rdi, [rip + k_imax]
    mov     esi, 4
    call    j_key_eq
    test    eax, eax
    jnz     .Lnpl_imax

    lea     rdi, [rip + k_param]
    mov     esi, 5
    call    j_key_eq
    test    eax, eax
    jnz     .Lnpl_param

    # Exprs: "bvar", "sort", "const", "app", "lam", "forallE", "letE", "proj", "natVal", "strVal", "mdata"
    lea     rdi, [rip + k_bvar]
    mov     esi, 4
    call    j_key_eq
    test    eax, eax
    jnz     .Lnpl_bvar

    lea     rdi, [rip + k_sort]
    mov     esi, 4
    call    j_key_eq
    test    eax, eax
    jnz     .Lnpl_sort

    lea     rdi, [rip + k_const]
    mov     esi, 5
    call    j_key_eq
    test    eax, eax
    jnz     .Lnpl_const

    lea     rdi, [rip + k_app]
    mov     esi, 3
    call    j_key_eq
    test    eax, eax
    jnz     .Lnpl_app

    lea     rdi, [rip + k_lam]
    mov     esi, 3
    call    j_key_eq
    test    eax, eax
    jnz     .Lnpl_lam

    lea     rdi, [rip + k_forallE]
    mov     esi, 7
    call    j_key_eq
    test    eax, eax
    jnz     .Lnpl_forall

    lea     rdi, [rip + k_letE]
    mov     esi, 4
    call    j_key_eq
    test    eax, eax
    jnz     .Lnpl_let

    lea     rdi, [rip + k_proj]
    mov     esi, 4
    call    j_key_eq
    test    eax, eax
    jnz     .Lnpl_proj

    lea     rdi, [rip + k_natVal]
    mov     esi, 6
    call    j_key_eq
    test    eax, eax
    jnz     .Lnpl_natVal

    lea     rdi, [rip + k_strVal]
    mov     esi, 6
    call    j_key_eq
    test    eax, eax
    jnz     .Lnpl_strVal

    lea     rdi, [rip + k_mdata]
    mov     esi, 5
    call    j_key_eq
    test    eax, eax
    jnz     .Lnpl_mdata

    # Declarations: "axiom", "def", "thm", "opaque", "quot", "inductive"
    lea     rdi, [rip + k_axiom]
    mov     esi, 5
    call    j_key_eq
    test    eax, eax
    jnz     .Lnpl_axiom

    lea     rdi, [rip + k_def]
    mov     esi, 3
    call    j_key_eq
    test    eax, eax
    jnz     .Lnpl_def

    lea     rdi, [rip + k_thm]
    mov     esi, 3
    call    j_key_eq
    test    eax, eax
    jnz     .Lnpl_thm

    lea     rdi, [rip + k_opaque]
    mov     esi, 6
    call    j_key_eq
    test    eax, eax
    jnz     .Lnpl_opaque

    lea     rdi, [rip + k_quot]
    mov     esi, 4
    call    j_key_eq
    test    eax, eax
    jnz     .Lnpl_quot

    lea     rdi, [rip + k_inductive]
    mov     esi, 9
    call    j_key_eq
    test    eax, eax
    jnz     .Lnpl_inductive

.Lnpl_skip:
    call    j_skip_value
    jmp     .Lnpl_next

.Lnpl_in:
    mov     r12d, 1
    call    j_parse_u64
    mov     r13d, eax
    jmp     .Lnpl_next
.Lnpl_il:
    mov     r12d, 2
    call    j_parse_u64
    mov     r13d, eax
    jmp     .Lnpl_next
.Lnpl_ie:
    mov     r12d, 3
    call    j_parse_u64
    mov     r13d, eax
    jmp     .Lnpl_next

.Lnpl_str:
    call    parse_obj_str
    mov     r14d, eax
    jmp     .Lnpl_next
.Lnpl_num:
    call    parse_obj_num
    mov     r14d, eax
    jmp     .Lnpl_next

.Lnpl_succ:
    call    j_parse_u64
    mov     edi, [r15 + rax * 4 + LEVEL_MAP]
    call    level_mk_succ
    mov     r14d, eax
    jmp     .Lnpl_next
.Lnpl_max:
    call    parse_pair_lvl
    mov     edi, eax
    mov     esi, edx
    call    level_mk_max
    mov     r14d, eax
    jmp     .Lnpl_next
.Lnpl_imax:
    call    parse_pair_lvl
    mov     edi, eax
    mov     esi, edx
    call    level_mk_imax
    mov     r14d, eax
    jmp     .Lnpl_next
.Lnpl_param:
    call    j_parse_u64
    mov     edi, [r15 + rax * 4 + NAME_MAP]
    call    level_mk_param
    mov     r14d, eax
    jmp     .Lnpl_next

.Lnpl_bvar:
    call    j_parse_u64
    mov     edi, eax
    call    expr_mk_bvar
    mov     r14d, eax
    jmp     .Lnpl_next
.Lnpl_sort:
    call    j_parse_u64
    mov     edi, [r15 + rax * 4 + LEVEL_MAP]
    call    expr_mk_sort
    mov     r14d, eax
    jmp     .Lnpl_next
.Lnpl_const:
    call    parse_obj_const
    mov     r14d, eax
    jmp     .Lnpl_next
.Lnpl_app:
    call    parse_obj_app
    mov     r14d, eax
    jmp     .Lnpl_next
.Lnpl_lam:
    xor     edi, edi
    call    parse_obj_binder
    mov     r14d, eax
    jmp     .Lnpl_next
.Lnpl_forall:
    mov     edi, 1
    call    parse_obj_binder
    mov     r14d, eax
    jmp     .Lnpl_next
.Lnpl_let:
    call    parse_obj_let
    mov     r14d, eax
    jmp     .Lnpl_next
.Lnpl_proj:
    call    parse_obj_proj
    mov     r14d, eax
    jmp     .Lnpl_next
.Lnpl_natVal:
    call    j_parse_nat_val
    mov     r14d, eax
    jmp     .Lnpl_next
.Lnpl_strVal:
    call    j_parse_str_to_scratch
    lea     rdi, [r15 + STR_SCRATCH]
    mov     esi, eax
    call    str_intern
    mov     edi, eax
    call    expr_mk_lit_str
    mov     r14d, eax
    jmp     .Lnpl_next
.Lnpl_mdata:
    call    parse_obj_mdata
    mov     r14d, eax
    jmp     .Lnpl_next

.Lnpl_axiom:
    mov     edi, 1
    call    parse_decl_common
    mov     ebx, eax
    jmp     .Lnpl_next
.Lnpl_def:
    mov     edi, 2
    call    parse_decl_common
    mov     ebx, eax
    jmp     .Lnpl_next
.Lnpl_thm:
    mov     edi, 3
    call    parse_decl_common
    mov     ebx, eax
    jmp     .Lnpl_next
.Lnpl_opaque:
    mov     edi, 4
    call    parse_decl_common
    mov     ebx, eax
    jmp     .Lnpl_next
.Lnpl_quot:
    mov     edi, 5
    call    parse_decl_common
    mov     ebx, eax
    jmp     .Lnpl_next
.Lnpl_inductive:
    call    parse_decl_inductive
    mov     ebx, eax

.Lnpl_next:
    test    ebx, ebx
    jz      .Lnpl_fail
    call    j_peek
    cmp     eax, ','
    jne     .Lnpl_end
    inc     qword ptr [rip + g_jp]
    jmp     .Lnpl_loop

.Lnpl_end:
    mov     dil, '}'
    call    j_expect
    test    eax, eax
    jz      .Lnpl_malformed

    # Store result_id in NAME_MAP / LEVEL_MAP / EXPR_MAP if target_kind != 0
    cmp     r12d, 1
    je      .Lnpl_st_n
    cmp     r12d, 2
    je      .Lnpl_st_l
    cmp     r12d, 3
    je      .Lnpl_st_e
    jmp     .Lnpl_ok
.Lnpl_st_n:
    mov     [r15 + r13 * 4 + NAME_MAP], r14d
    jmp     .Lnpl_ok
.Lnpl_st_l:
    mov     [r15 + r13 * 4 + LEVEL_MAP], r14d
    jmp     .Lnpl_ok
.Lnpl_st_e:
    mov     [r15 + r13 * 4 + EXPR_MAP], r14d

.Lnpl_ok:
    mov     eax, 1
    jmp     .Lnpl_ret
.Lnpl_malformed:
    mov     edi, 12                                     # ERR_MALFORMED_INPUT
    xor     esi, esi
    xor     edx, edx
    call    set_error
.Lnpl_fail:
    xor     eax, eax
.Lnpl_ret:
    add     rsp, 32
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    pop     rbp
    ret

# =============================================================================
# Parallel Multi-Worker SSE2 Phase 1 NDJSON Pre-Parser & Arena Merge
# (Inspired by gold_lab3.s — 7+ GB/s across N workers, zero-libc fork + mmap)
# =============================================================================

.equ P1_REC_FALLBACK,   0
.equ P1_REC_APP,        1
.equ P1_REC_LAM,        2
.equ P1_REC_FORALL,     3
.equ P1_REC_IN_STR,     4
.equ P1_REC_CONST_0,    5
.equ P1_REC_BVAR,       6
.equ P1_REC_SORT,       7
.equ P1_REC_IL_SUCC,    8
.equ P1_REC_IL_PARAM,   9
.equ P1_REC_CONST_1,    10
.equ P1_REC_CONST_2,    11
.equ P1_REC_IN_NUM,     12

# Helper: SSSE3 pmaddubsw+pmaddwd 8-digit decimal u32 parser for Phase 1 worker
# Input: rsi = ptr (in/out), r12 = end; Output: eax = u32, CF=1 if no digit.
# Uses xmm8..xmm12 preloaded in Phase 1 worker; clobbers ONLY rax, rcx, xmm0, xmm1!
.align 16
p1_parse_u32:
    lea     rax, [rsi + 8]
    cmp     rax, r12
    ja      .Lp1u_short
    movq    xmm0, qword ptr [rsi]
    psubb   xmm0, xmm8
    movdqa  xmm1, xmm0
    pxor    xmm1, xmm9
    pcmpgtb xmm1, xmm10
    pmovmskb eax, xmm1
    or      eax, 0x100
    bsf     ecx, eax
    test    ecx, ecx
    jz      .Lp1u_fail
    add     rsi, rcx
    shl     ecx, 4
    lea     rax, [rip + .Lc_fpu_shuf]
    pshufb  xmm0, [rax + rcx]
    pmaddubsw xmm0, xmm11
    pmaddwd xmm0, xmm12
    movd    eax, xmm0
    imul    eax, eax, 10000
    pshufd  xmm0, xmm0, 1
    cmp     ecx, 128
    movd    ecx, xmm0
    je      .Lp1u_ge8
    add     eax, ecx
    clc
    ret
.Lp1u_ge8:
    add     eax, ecx
.Lp1u_more:
    cmp     rsi, r12
    jae     .Lp1u_ok
    movzx   ecx, byte ptr [rsi]
    sub     ecx, '0'
    cmp     ecx, 9
    ja      .Lp1u_ok
    lea     eax, [rax + rax * 4]
    lea     eax, [rcx + rax * 2]
    inc     rsi
    jmp     .Lp1u_more
.Lp1u_short:
    cmp     rsi, r12
    jae     .Lp1u_fail
    movzx   eax, byte ptr [rsi]
    sub     eax, '0'
    cmp     eax, 9
    ja      .Lp1u_fail
    inc     rsi
    jmp     .Lp1u_more
.Lp1u_ok:
    clc
    ret
.Lp1u_fail:
    stc
    ret

# Helper macro: parse unsigned decimal u32 from [rsi..r12) into eax, advance rsi.
.macro P1_U32 fail
    call    p1_parse_u32
    jc      \fail
.endm

# Helper macro: parse binderInfo after '"binderInfo":"' into r10d, advance rsi past '"'.
.macro P1_BI fail
    lea     rax, [rsi + 15]
    cmp     rax, r12
    ja      \fail
    movzx   eax, byte ptr [rsi]
    cmp     al, 'd'
    jne     93f
    cmp     dword ptr [rsi], 0x61666564         # "defa"
    jne     \fail
    cmp     dword ptr [rsi + 4], 0x22746C75     # "ult\""
    jne     \fail
    xor     r10d, r10d
    add     rsi, 8
    jmp     96f
93:
    cmp     al, 'i'
    jne     95f
    cmp     byte ptr [rsi + 1], 'm'
    jne     94f
    mov     rax, 0x746963696C706D69             # "implicit"
    cmp     [rsi], rax
    jne     \fail
    cmp     byte ptr [rsi + 8], '"'
    jne     \fail
    mov     r10d, 1
    add     rsi, 9
    jmp     96f
94:
    mov     rax, 0x6C706D4974736E69             # "instImpl"
    cmp     [rsi], rax
    jne     \fail
    cmp     dword ptr [rsi + 8], 0x74696369     # "icit"
    jne     \fail
    cmp     byte ptr [rsi + 12], '"'
    jne     \fail
    mov     r10d, 3
    add     rsi, 13
    jmp     96f
95:
    mov     rax, 0x6D49746369727473             # "strictIm"
    cmp     [rsi], rax
    jne     \fail
    cmp     dword ptr [rsi + 8], 0x63696C70     # "plic"
    jne     \fail
    cmp     word ptr [rsi + 12], 0x7469         # "it"
    jne     \fail
    cmp     byte ptr [rsi + 14], '"'
    jne     \fail
    mov     r10d, 2
    add     rsi, 15
96:
.endm

# -----------------------------------------------------------------------------
# p1_parse_chunk_sse2(rdi = P1ChunkDesc*)
# P1ChunkDesc (64B):
#   +0  start_off, +8  end_off, +16 rec_base, +24 rec_cap,
#   +32 n_recs (out), +40 err_flag (out), +48 file_base
# -----------------------------------------------------------------------------
.align 16
p1_parse_chunk_sse2:
    push    rbp
    push    rbx
    push    r12
    push    r13
    push    r14
    push    r15
    sub     rsp, 40
    # [rsp+0]  = desc
    # [rsp+8]  = file_base
    # [rsp+16] = out_end
    mov     [rsp + 0], rdi
    mov     r8,  [rdi + 48]                     # file_base
    mov     [rsp + 8], r8
    mov     rsi, [rdi + 0]
    add     rsi, r8                             # cur
    mov     r12, [rdi + 8]
    add     r12, r8                             # end
    mov     rcx, [rdi + 24]                     # rec_cap
    mov     rdi, [rdi + 16]                     # out_recs cur
    shl     rcx, 5
    add     rcx, rdi
    mov     [rsp + 16], rcx                     # out_end
    xor     r15, r15                            # n_recs = 0

    # Preload SSE2 broadcast constants: xmm5='\n', xmm6='"', xmm7='\\'
    mov     eax, 0x0A0A0A0A
    movd    xmm5, eax
    pshufd  xmm5, xmm5, 0
    mov     eax, 0x22222222
    movd    xmm6, eax
    pshufd  xmm6, xmm6, 0
    mov     eax, 0x5C5C5C5C
    movd    xmm7, eax
    pshufd  xmm7, xmm7, 0
    # Preload SSSE3 decimal parser constants: xmm8..xmm12
    movdqa  xmm8,  [rip + .Lc_fpu_zero]
    movdqa  xmm9,  [rip + .Lc_fpu_sub7f]
    movdqa  xmm10, [rip + .Lc_fpu_bias9]
    movdqa  xmm11, [rip + .Lc_fpu_m10]
    movdqa  xmm12, [rip + .Lc_fpu_m100]

.align 16
.Lp1_line:
    cmp     rsi, r12
    jae     .Lp1_done
    cmp     byte ptr [rsi], 10                  # skip blank line
    jne     .Lp1_nonempty
    inc     rsi
    jmp     .Lp1_line
.Lp1_nonempty:
    cmp     rdi, [rsp + 16]
    jae     .Lp1_overflow

    mov     rbx, rsi                            # line_start
    lea     rax, [rsi + 28]
    cmp     rax, r12
    ja      .Lp1_short_chk

    # HOTTEST PATH: {"app":{"arg":<B>,"fn":<A>},"ie":<ID>}\n
    mov     rax, 0x7B3A22707061227B             # {"app":{
    cmp     [rsi], rax
    jne     .Lp1_disp_other
    cmp     dword ptr [rsi + 8], 0x67726122     # "arg
    jne     .Lp1_fallback
    cmp     word ptr [rsi + 12], 0x3A22         # ":
    jne     .Lp1_fallback
    add     rsi, 14
    P1_U32  .Lp1_fallback
    mov     r9d, eax                            # arg (b)
    lea     rax, [rsi + 16]
    cmp     rax, r12
    ja      .Lp1_fallback
    cmp     dword ptr [rsi], 0x6E66222C         # ,"fn
    jne     .Lp1_fallback
    cmp     word ptr [rsi + 4], 0x3A22          # ":
    jne     .Lp1_fallback
    add     rsi, 6
    P1_U32  .Lp1_fallback
    mov     r8d, eax                            # fn (a)
    lea     rax, [rsi + 9]
    cmp     rax, r12
    ja      .Lp1_fallback
    cmp     dword ptr [rsi], 0x69222C7D         # },"i
    jne     .Lp1_fallback
    cmp     word ptr [rsi + 4], 0x2265          # e"
    jne     .Lp1_fallback
    cmp     byte ptr [rsi + 6], ':'
    jne     .Lp1_fallback
    add     rsi, 7
    P1_U32  .Lp1_fallback
    mov     ebp, eax                            # ie (id)
    cmp     rsi, r12
    jae     .Lp1_fallback
    cmp     byte ptr [rsi], '}'
    jne     .Lp1_fallback
    inc     rsi
    cmp     rsi, r12
    je      .Lp1_app_emit
    cmp     byte ptr [rsi], 10
    jne     .Lp1_fallback
    inc     rsi
.Lp1_app_emit:
    mov     byte ptr [rdi + 0], P1_REC_APP
    mov     dword ptr [rdi + 4], ebp
    mov     dword ptr [rdi + 8], r8d
    mov     dword ptr [rdi + 12], r9d
    add     rdi, 32
    inc     r15
    jmp     .Lp1_line

.Lp1_disp_other:
    cmp     byte ptr [rbx], '{'
    jne     .Lp1_fallback
    cmp     byte ptr [rbx + 1], '"'
    jne     .Lp1_fallback
    movzx   eax, byte ptr [rbx + 2]
    cmp     al, 'l'
    je      .Lp1_try_lam
    cmp     al, 'f'
    je      .Lp1_try_forall
    cmp     al, 'i'
    je      .Lp1_try_i
    cmp     al, 'c'
    je      .Lp1_try_const
    cmp     al, 'b'
    je      .Lp1_try_bvar
    cmp     al, 's'
    je      .Lp1_try_sort
    jmp     .Lp1_fallback

.Lp1_short_chk:
    lea     rax, [rsi + 14]
    cmp     rax, r12
    ja      .Lp1_fallback
    cmp     byte ptr [rbx], '{'
    jne     .Lp1_fallback
    cmp     byte ptr [rbx + 1], '"'
    jne     .Lp1_fallback
    movzx   eax, byte ptr [rbx + 2]
    cmp     al, 'b'
    je      .Lp1_try_bvar
    cmp     al, 's'
    je      .Lp1_try_sort
    cmp     al, 'i'
    je      .Lp1_try_i
    jmp     .Lp1_fallback

.Lp1_try_lam:
    # {"lam":{"binderInfo":"...","body":<C>,"name":<A>,"type":<B>},"ie":<ID>}
    lea     rax, [rbx + 52]
    cmp     rax, r12
    ja      .Lp1_fallback
    mov     rax, 0x7B3A226D616C227B             # {"lam":{
    cmp     [rbx], rax
    jne     .Lp1_fallback
    mov     r11d, P1_REC_LAM
    lea     rsi, [rbx + 8]
    jmp     .Lp1_binder_common

.Lp1_try_forall:
    lea     rax, [rbx + 56]
    cmp     rax, r12
    ja      .Lp1_fallback
    mov     rax, 0x6C6C61726F66227B             # {"forall
    cmp     [rbx], rax
    jne     .Lp1_fallback
    cmp     dword ptr [rbx + 8], 0x7B3A2245     # E":{
    jne     .Lp1_fallback
    mov     r11d, P1_REC_FORALL
    lea     rsi, [rbx + 12]

.Lp1_binder_common:
    mov     rax, 0x497265646E696222             # "binderI
    cmp     [rsi], rax
    jne     .Lp1_fallback
    cmp     dword ptr [rsi + 8], 0x226F666E     # nfo"
    jne     .Lp1_fallback
    cmp     word ptr [rsi + 12], 0x223A         # :"
    jne     .Lp1_fallback
    add     rsi, 14
    P1_BI   .Lp1_fallback                       # r10d = binfo
    lea     rax, [rsi + 26]
    cmp     rax, r12
    ja      .Lp1_fallback
    mov     rax, 0x3A2279646F62222C             # ,"body":
    cmp     [rsi], rax
    jne     .Lp1_fallback
    add     rsi, 8
    P1_U32  .Lp1_fallback
    mov     r14d, eax                           # body (c)
    lea     rax, [rsi + 18]
    cmp     rax, r12
    ja      .Lp1_fallback
    mov     rax, 0x3A22656D616E222C             # ,"name":
    cmp     [rsi], rax
    jne     .Lp1_fallback
    add     rsi, 8
    P1_U32  .Lp1_fallback
    mov     r8d, eax                            # name (a)
    lea     rax, [rsi + 18]
    cmp     rax, r12
    ja      .Lp1_fallback
    mov     rax, 0x3A2265707974222C             # ,"type":
    cmp     [rsi], rax
    jne     .Lp1_fallback
    add     rsi, 8
    P1_U32  .Lp1_fallback
    mov     r9d, eax                            # type (b)
    lea     rax, [rsi + 9]
    cmp     rax, r12
    ja      .Lp1_fallback
    cmp     dword ptr [rsi], 0x69222C7D         # },"i
    jne     .Lp1_fallback
    cmp     word ptr [rsi + 4], 0x2265          # e"
    jne     .Lp1_fallback
    cmp     byte ptr [rsi + 6], ':'
    jne     .Lp1_fallback
    add     rsi, 7
    P1_U32  .Lp1_fallback
    mov     ebp, eax                            # ie (id)
    cmp     rsi, r12
    jae     .Lp1_fallback
    cmp     byte ptr [rsi], '}'
    jne     .Lp1_fallback
    inc     rsi
    cmp     rsi, r12
    je      .Lp1_bind_emit
    cmp     byte ptr [rsi], 10
    jne     .Lp1_fallback
    inc     rsi
.Lp1_bind_emit:
    mov     byte ptr [rdi + 0], r11b
    mov     byte ptr [rdi + 1], r10b
    mov     dword ptr [rdi + 4], ebp
    mov     dword ptr [rdi + 8], r8d
    mov     dword ptr [rdi + 12], r9d
    mov     dword ptr [rdi + 16], r14d
    add     rdi, 32
    inc     r15
    jmp     .Lp1_line

.Lp1_try_i:
    movzx   eax, byte ptr [rbx + 3]
    cmp     al, 'n'
    je      .Lp1_try_in
    cmp     al, 'l'
    je      .Lp1_try_il
    jmp     .Lp1_fallback

.Lp1_try_in:
    # {"in":<ID>,"str":{"pre":<A>,"str":"<S>"}}  or  {"in":<ID>,"num":{"i":<B>,"pre":<A>}}
    cmp     word ptr [rbx + 4], 0x3A22          # ":
    jne     .Lp1_fallback
    lea     rsi, [rbx + 6]
    P1_U32  .Lp1_fallback
    mov     ebp, eax                            # in (id)
    lea     rax, [rsi + 22]
    cmp     rax, r12
    ja      .Lp1_fallback
    mov     rax, 0x7B3A22727473222C             # ,"str":{
    cmp     [rsi], rax
    jne     .Lp1_try_in_num
    cmp     dword ptr [rsi + 8], 0x65727022     # "pre
    jne     .Lp1_fallback
    cmp     word ptr [rsi + 12], 0x3A22         # ":
    jne     .Lp1_fallback
    add     rsi, 14
    P1_U32  .Lp1_fallback
    mov     r8d, eax                            # pre (a)
    lea     rax, [rsi + 11]
    cmp     rax, r12
    ja      .Lp1_fallback
    mov     rax, 0x223A22727473222C             # ,"str":"
    cmp     [rsi], rax
    jne     .Lp1_fallback
    add     rsi, 8
    mov     r10, rsi                            # str_start
.Lp1_str_vec:
    lea     rax, [rsi + 16]
    cmp     rax, r12
    ja      .Lp1_str_tail
    movdqu  xmm0, [rsi]
    movdqa  xmm1, xmm0
    pcmpeqb xmm0, xmm6                          # '"'
    pcmpeqb xmm1, xmm7                          # '\\'
    por     xmm0, xmm1
    pmovmskb eax, xmm0
    test    eax, eax
    jnz     .Lp1_str_hit
    add     rsi, 16
    jmp     .Lp1_str_vec
.Lp1_str_hit:
    bsf     eax, eax
    add     rsi, rax
    cmp     byte ptr [rsi], '"'
    jne     .Lp1_fallback
    jmp     .Lp1_str_end
.Lp1_str_tail:
    cmp     rsi, r12
    jae     .Lp1_fallback
    movzx   eax, byte ptr [rsi]
    cmp     al, '"'
    je      .Lp1_str_end
    cmp     al, '\\'
    je      .Lp1_fallback
    inc     rsi
    jmp     .Lp1_str_tail
.Lp1_str_end:
    mov     r9, rsi
    sub     r9, r10                             # str_len
    cmp     r9, 65535
    ja      .Lp1_fallback
    lea     rax, [rsi + 3]
    cmp     rax, r12
    ja      .Lp1_fallback
    cmp     word ptr [rsi + 1], 0x7D7D          # }}
    jne     .Lp1_fallback
    add     rsi, 3
    cmp     rsi, r12
    je      .Lp1_str_emit
    cmp     byte ptr [rsi], 10
    jne     .Lp1_fallback
    inc     rsi
.Lp1_str_emit:
    sub     r10, [rsp + 8]                      # raw_off
    mov     byte ptr [rdi + 0], P1_REC_IN_STR
    mov     word ptr [rdi + 2], r9w
    mov     dword ptr [rdi + 4], ebp
    mov     dword ptr [rdi + 8], r8d
    mov     qword ptr [rdi + 24], r10
    add     rdi, 32
    inc     r15
    jmp     .Lp1_line

.Lp1_try_in_num:
    # ,"num":{"i":<B>,"pre":<A>}}
    mov     rax, 0x7B3A226D756E222C             # ,"num":{
    cmp     [rsi], rax
    jne     .Lp1_fallback
    cmp     dword ptr [rsi + 8], 0x3A226922     # "i":
    jne     .Lp1_fallback
    add     rsi, 12
    P1_U32  .Lp1_fallback
    mov     r9d, eax                            # num (b)
    lea     rax, [rsi + 10]
    cmp     rax, r12
    ja      .Lp1_fallback
    cmp     dword ptr [rsi], 0x7270222C         # ,"pr
    jne     .Lp1_fallback
    cmp     word ptr [rsi + 4], 0x2265          # e"
    jne     .Lp1_fallback
    cmp     byte ptr [rsi + 6], ':'
    jne     .Lp1_fallback
    add     rsi, 7
    P1_U32  .Lp1_fallback
    mov     r8d, eax                            # pre (a)
    lea     rax, [rsi + 2]
    cmp     rax, r12
    ja      .Lp1_fallback
    cmp     word ptr [rsi], 0x7D7D              # }}
    jne     .Lp1_fallback
    add     rsi, 2
    cmp     rsi, r12
    je      .Lp1_num_emit
    cmp     byte ptr [rsi], 10
    jne     .Lp1_fallback
    inc     rsi
.Lp1_num_emit:
    mov     byte ptr [rdi + 0], P1_REC_IN_NUM
    mov     dword ptr [rdi + 4], ebp
    mov     dword ptr [rdi + 8], r8d
    mov     dword ptr [rdi + 12], r9d
    add     rdi, 32
    inc     r15
    jmp     .Lp1_line

.Lp1_try_const:
    # {"const":{"name":<A>,"us":[...]},"ie":<ID>} (0, 1, or 2 levels fast path!)
    lea     rax, [rbx + 28]
    cmp     rax, r12
    ja      .Lp1_fallback
    mov     rax, 0x2274736E6F63227B             # {"const"
    cmp     [rbx], rax
    jne     .Lp1_fallback
    mov     rax, 0x22656D616E227B3A             # :{"name"
    cmp     [rbx + 8], rax
    jne     .Lp1_fallback
    cmp     byte ptr [rbx + 16], ':'
    jne     .Lp1_fallback
    lea     rsi, [rbx + 17]
    P1_U32  .Lp1_fallback
    mov     r8d, eax                            # name (a)
    lea     rax, [rsi + 16]
    cmp     rax, r12
    ja      .Lp1_fallback
    cmp     dword ptr [rsi], 0x7375222C         # ,"us
    jne     .Lp1_fallback
    cmp     word ptr [rsi + 4], 0x3A22          # ":
    jne     .Lp1_fallback
    cmp     byte ptr [rsi + 6], '['
    jne     .Lp1_fallback
    add     rsi, 7
    mov     r11d, P1_REC_CONST_0
    cmp     byte ptr [rsi], ']'
    je      .Lp1_const_us_end
    # 1st level
    P1_U32  .Lp1_fallback
    mov     r9d, eax                            # us0 (b)
    cmp     rsi, r12
    jae     .Lp1_fallback
    mov     r11d, P1_REC_CONST_1
    cmp     byte ptr [rsi], ']'
    je      .Lp1_const_us_end
    cmp     byte ptr [rsi], ','
    jne     .Lp1_fallback
    inc     rsi
    # 2nd level
    P1_U32  .Lp1_fallback
    mov     r14d, eax                           # us1 (c)
    cmp     rsi, r12
    jae     .Lp1_fallback
    cmp     byte ptr [rsi], ']'
    jne     .Lp1_fallback
    mov     r11d, P1_REC_CONST_2
.Lp1_const_us_end:
    inc     rsi                                 # skip ']'
    lea     rax, [rsi + 9]
    cmp     rax, r12
    ja      .Lp1_fallback
    cmp     dword ptr [rsi], 0x69222C7D         # },"i
    jne     .Lp1_fallback
    cmp     word ptr [rsi + 4], 0x2265          # e"
    jne     .Lp1_fallback
    cmp     byte ptr [rsi + 6], ':'
    jne     .Lp1_fallback
    add     rsi, 7
    P1_U32  .Lp1_fallback
    mov     ebp, eax                            # ie (id)
    cmp     rsi, r12
    jae     .Lp1_fallback
    cmp     byte ptr [rsi], '}'
    jne     .Lp1_fallback
    inc     rsi
    cmp     rsi, r12
    je      .Lp1_const_emit
    cmp     byte ptr [rsi], 10
    jne     .Lp1_fallback
    inc     rsi
.Lp1_const_emit:
    mov     byte ptr [rdi + 0], r11b
    mov     dword ptr [rdi + 4], ebp
    mov     dword ptr [rdi + 8], r8d
    mov     dword ptr [rdi + 12], r9d
    mov     dword ptr [rdi + 16], r14d
    add     rdi, 32
    inc     r15
    jmp     .Lp1_line

.Lp1_try_bvar:
    # {"bvar":<A>,"ie":<ID>}
    mov     rax, 0x3A2272617662227B             # {"bvar":
    cmp     [rbx], rax
    jne     .Lp1_fallback
    lea     rsi, [rbx + 8]
    P1_U32  .Lp1_fallback
    mov     r8d, eax
    lea     rax, [rsi + 8]
    cmp     rax, r12
    ja      .Lp1_fallback
    cmp     dword ptr [rsi], 0x6569222C         # ,"ie
    jne     .Lp1_fallback
    cmp     word ptr [rsi + 4], 0x3A22          # ":
    jne     .Lp1_fallback
    add     rsi, 6
    P1_U32  .Lp1_fallback
    mov     ebp, eax
    cmp     rsi, r12
    jae     .Lp1_fallback
    cmp     byte ptr [rsi], '}'
    jne     .Lp1_fallback
    inc     rsi
    cmp     rsi, r12
    je      .Lp1_bvar_emit
    cmp     byte ptr [rsi], 10
    jne     .Lp1_fallback
    inc     rsi
.Lp1_bvar_emit:
    mov     byte ptr [rdi + 0], P1_REC_BVAR
    mov     dword ptr [rdi + 4], ebp
    mov     dword ptr [rdi + 8], r8d
    add     rdi, 32
    inc     r15
    jmp     .Lp1_line

.Lp1_try_sort:
    # {"sort":<A>,"ie":<ID>}
    mov     rax, 0x3A2274726F73227B             # {"sort":
    cmp     [rbx], rax
    jne     .Lp1_fallback
    lea     rsi, [rbx + 8]
    P1_U32  .Lp1_fallback
    mov     r8d, eax
    lea     rax, [rsi + 8]
    cmp     rax, r12
    ja      .Lp1_fallback
    cmp     dword ptr [rsi], 0x6569222C         # ,"ie
    jne     .Lp1_fallback
    cmp     word ptr [rsi + 4], 0x3A22          # ":
    jne     .Lp1_fallback
    add     rsi, 6
    P1_U32  .Lp1_fallback
    mov     ebp, eax
    cmp     rsi, r12
    jae     .Lp1_fallback
    cmp     byte ptr [rsi], '}'
    jne     .Lp1_fallback
    inc     rsi
    cmp     rsi, r12
    je      .Lp1_sort_emit
    cmp     byte ptr [rsi], 10
    jne     .Lp1_fallback
    inc     rsi
.Lp1_sort_emit:
    mov     byte ptr [rdi + 0], P1_REC_SORT
    mov     dword ptr [rdi + 4], ebp
    mov     dword ptr [rdi + 8], r8d
    add     rdi, 32
    inc     r15
    jmp     .Lp1_line

.Lp1_try_il:
    # {"il":<ID>,"succ":<A>} or {"il":<ID>,"param":<A>}
    cmp     word ptr [rbx + 4], 0x3A22          # ":
    jne     .Lp1_fallback
    lea     rsi, [rbx + 6]
    P1_U32  .Lp1_fallback
    mov     ebp, eax
    lea     rax, [rsi + 10]
    cmp     rax, r12
    ja      .Lp1_fallback
    mov     rax, 0x3A2263637573222C             # ,"succ":
    cmp     [rsi], rax
    jne     .Lp1_il_param
    add     rsi, 8
    P1_U32  .Lp1_fallback
    mov     r8d, eax
    cmp     rsi, r12
    jae     .Lp1_fallback
    cmp     byte ptr [rsi], '}'
    jne     .Lp1_fallback
    inc     rsi
    cmp     rsi, r12
    je      .Lp1_il_s_emit
    cmp     byte ptr [rsi], 10
    jne     .Lp1_fallback
    inc     rsi
.Lp1_il_s_emit:
    mov     byte ptr [rdi + 0], P1_REC_IL_SUCC
    jmp     .Lp1_il_done
.Lp1_il_param:
    mov     rax, 0x226D61726170222C             # ,"param"
    cmp     [rsi], rax
    jne     .Lp1_fallback
    cmp     byte ptr [rsi + 8], ':'
    jne     .Lp1_fallback
    add     rsi, 9
    P1_U32  .Lp1_fallback
    mov     r8d, eax
    cmp     rsi, r12
    jae     .Lp1_fallback
    cmp     byte ptr [rsi], '}'
    jne     .Lp1_fallback
    inc     rsi
    cmp     rsi, r12
    je      .Lp1_il_p_emit
    cmp     byte ptr [rsi], 10
    jne     .Lp1_fallback
    inc     rsi
.Lp1_il_p_emit:
    mov     byte ptr [rdi + 0], P1_REC_IL_PARAM
.Lp1_il_done:
    mov     dword ptr [rdi + 4], ebp
    mov     dword ptr [rdi + 8], r8d
    add     rdi, 32
    inc     r15
    jmp     .Lp1_line

.Lp1_fallback:
    # SSE2 16-byte '\n' scanner from rbx
    mov     r13, rbx
.Lp1_nl_vec:
    lea     rax, [r13 + 16]
    cmp     rax, r12
    ja      .Lp1_nl_tail
    movdqu  xmm0, [r13]
    pcmpeqb xmm0, xmm5
    pmovmskb eax, xmm0
    test    eax, eax
    jnz     .Lp1_nl_hit
    add     r13, 16
    jmp     .Lp1_nl_vec
.Lp1_nl_hit:
    bsf     eax, eax
    add     r13, rax
    jmp     .Lp1_nl_done
.Lp1_nl_tail:
    cmp     r13, r12
    jae     .Lp1_nl_done
    cmp     byte ptr [r13], 10
    je      .Lp1_nl_done
    inc     r13
    jmp     .Lp1_nl_tail
.Lp1_nl_done:
    mov     r14, r13
    sub     r14, rbx                            # line_len
    mov     rax, rbx
    sub     rax, [rsp + 8]                      # raw_off
    mov     byte ptr [rdi + 0], P1_REC_FALLBACK
    mov     dword ptr [rdi + 8], r14d
    mov     qword ptr [rdi + 24], rax
    add     rdi, 32
    inc     r15
    mov     rsi, r13
    cmp     rsi, r12
    jae     .Lp1_done
    inc     rsi                                 # skip '\n'
    jmp     .Lp1_line

.Lp1_overflow:
    mov     rax, [rsp + 0]
    mov     qword ptr [rax + 40], 1             # err_flag = 1 (overflow -> fallback)
.Lp1_done:
    mov     rax, [rsp + 0]
    mov     [rax + 32], r15                     # n_recs
    add     rsp, 40
    pop     r15
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    pop     rbp
    ret

# -----------------------------------------------------------------------------
# p1_run_parallel() -> eax (1=ok, 0=kernel_err, -1=fallback_to_stream)
# Maps stdin read-only, forks W SSE2 workers to parse chunks into MAP_SHARED
# ChunkRec[], waits, merges in chunk order into arenas, then munmaps both!
# -----------------------------------------------------------------------------
.globl p1_run_parallel
p1_run_parallel:
    push    rbp
    mov     rbp, rsp
    push    rbx
    push    r12
    push    r13
    push    r14
    sub     rsp, 112
    # [rbp - 40] = file_base
    # [rbp - 48] = file_size
    # [rbp - 56] = shm_base
    # [rbp - 64] = shm_size
    # [rbp - 68] = nworkers (W)
    # [rbp - 72] = ret_code
    # [rbp - 112 .. -81] = child pids[8] (32 bytes)

    mov     rax, [rip + g_stdin_size]
    mov     [rbp - 48], rax

    # 1. mmap stdin (fd=0) read-only
    mov     eax, 9                              # SYS_MMAP
    xor     edi, edi
    mov     rsi, [rbp - 48]
    mov     edx, 1                              # PROT_READ
    mov     r10d, 2                             # MAP_PRIVATE
    xor     r8d, r8d                            # fd = 0
    xor     r9d, r9d                            # offset = 0
    syscall
    cmp     rax, -4096
    jae     .Lp1r_fb_nomap
    mov     [rbp - 40], rax                     # file_base

    # W = min(g_num_jobs, 8)
    mov     ecx, [rip + g_num_jobs]
    cmp     ecx, 8
    jbe     .Lp1r_w_ok
    mov     ecx, 8
.Lp1r_w_ok:
    mov     [rbp - 68], ecx

    # Compute total shm_size = 4096 + (file_size / 8 + W * 4096) * 32, aligned to 4096
    mov     rax, [rbp - 48]
    shr     rax, 3
    mov     edx, ecx
    shl     edx, 12
    add     rax, rdx
    add     rax, 4096
    shl     rax, 5
    add     rax, 8191
    and     rax, -4096
    mov     [rbp - 64], rax                     # shm_size

    # 2. mmap shared record buffer (MAP_SHARED | MAP_ANONYMOUS | MAP_NORESERVE)
    mov     eax, 9                              # SYS_MMAP
    xor     edi, edi
    mov     rsi, [rbp - 64]
    mov     edx, 3                              # PROT_READ | PROT_WRITE
    mov     r10d, 0x4021                        # MAP_SHARED | MAP_ANONYMOUS | MAP_NORESERVE
    mov     r8, -1
    xor     r9d, r9d
    syscall
    cmp     rax, -4096
    jae     .Lp1r_fb_unmap_file
    mov     [rbp - 56], rax                     # shm_base

    # 3. Partition [0, file_size) into W newline-aligned chunks & fill P1ChunkDesc[W]
    mov     r12, [rbp - 40]                     # file_base
    mov     r13, [rbp - 48]                     # file_size
    mov     r14, [rbp - 56]                     # shm_base (descriptors at +0)
    lea     r10, [r14 + 4096]                   # cur rec_base ptr
    xor     r11, r11                            # prev_off = 0
    xor     ebx, ebx                            # i = 0
    mov     ecx, [rbp - 68]                     # W
.Lp1r_part:
    cmp     ebx, ecx
    jae     .Lp1r_fork_init
    # Compute end_off for chunk i
    lea     eax, [ebx + 1]
    cmp     eax, ecx
    je      .Lp1r_part_last
    mul     r13                                 # rdx:rax = (i+1) * file_size
    push    rcx
    mov     ecx, [rbp - 68]
    div     rcx                                 # rax = approx boundary
    pop     rcx
    cmp     rax, r11
    jae     .Lp1r_scan_nl
    mov     rax, r11
.Lp1r_scan_nl:
    cmp     rax, r13
    jae     .Lp1r_part_set
    cmp     byte ptr [r12 + rax], 10
    je      .Lp1r_scan_hit
    inc     rax
    jmp     .Lp1r_scan_nl
.Lp1r_scan_hit:
    inc     rax                                 # past '\n'
    jmp     .Lp1r_part_set
.Lp1r_part_last:
    mov     rax, r13
.Lp1r_part_set:
    # Fill P1ChunkDesc[ebx] at r14 + ebx*64
    mov     rdx, rbx
    shl     rdx, 6
    add     rdx, r14
    mov     [rdx + 0], r11                      # start_off
    mov     [rdx + 8], rax                      # end_off
    mov     [rdx + 16], r10                     # rec_base
    mov     r8, rax
    sub     r8, r11                             # chunk_len
    shr     r8, 3
    add     r8, 4096                            # rec_cap
    mov     [rdx + 24], r8
    mov     qword ptr [rdx + 32], 0             # n_recs
    mov     qword ptr [rdx + 40], 0             # err_flag
    mov     [rdx + 48], r12                     # file_base
    shl     r8, 5
    add     r10, r8                             # advance rec_base
    mov     r11, rax                            # prev_off = end_off
    inc     ebx
    jmp     .Lp1r_part

    # 4. Fork W workers to run p1_parse_chunk_sse2 in parallel
.Lp1r_fork_init:
    xor     ebx, ebx                            # spawned = 0
    mov     r12d, [rbp - 68]                    # W
.Lp1r_fork_lp:
    cmp     ebx, r12d
    jae     .Lp1r_wait_init
    mov     eax, 57                             # SYS_FORK
    syscall
    test    rax, rax
    jz      .Lp1r_child
    js      .Lp1r_wait_init                     # partial fork -> wait & fallback
    mov     [rbp - 112 + rbx * 4], eax
    inc     ebx
    jmp     .Lp1r_fork_lp

.Lp1r_child:
    mov     rdi, rbx
    shl     rdi, 6
    add     rdi, [rbp - 56]                     # &desc[ebx]
    call    p1_parse_chunk_sse2
    mov     eax, 231                            # SYS_EXIT_GROUP
    xor     edi, edi
    syscall

    # 5. Wait for all spawned workers
.Lp1r_wait_init:
    mov     r13d, ebx                           # spawned count
    sub     rsp, 16                             # [rsp] = wstatus
    xor     ebx, ebx
    xor     r14d, r14d                          # any_fail = 0
.Lp1r_wait_lp:
    cmp     ebx, r13d
    jae     .Lp1r_wait_done
.Lp1r_wait_retry:
    mov     eax, 61                             # SYS_WAIT4
    mov     edi, [rbp - 112 + rbx * 4]
    mov     rsi, rsp
    xor     edx, edx
    xor     r10d, r10d
    syscall
    cmp     rax, -4                             # EINTR
    je      .Lp1r_wait_retry
    cmp     dword ptr [rsp], 0
    je      .Lp1r_wait_next
    mov     r14d, 1
.Lp1r_wait_next:
    inc     ebx
    jmp     .Lp1r_wait_lp
.Lp1r_wait_done:
    add     rsp, 16

    # Check if all W workers spawned, exited 0, and none overflowed
    cmp     r13d, r12d
    jne     .Lp1r_fb_unmap_both
    test    r14d, r14d
    jnz     .Lp1r_fb_unmap_both
    xor     ebx, ebx
.Lp1r_chk_ovf:
    cmp     ebx, r12d
    jae     .Lp1r_merge_start
    mov     rdx, rbx
    shl     rdx, 6
    add     rdx, [rbp - 56]
    cmp     qword ptr [rdx + 40], 0
    jne     .Lp1r_fb_unmap_both
    inc     ebx
    jmp     .Lp1r_chk_ovf

    # 6. Merge chunks 0 .. W-1 in order into arenas (Direct Arena Populate: zero EXPR_HT misses!)
.Lp1r_merge_start:
    mov     dword ptr [rip + g_p1_direct], 1
    xor     ebx, ebx                            # chunk idx
.Lp1r_chunk_lp:
    cmp     ebx, [rbp - 68]
    jae     .Lp1r_ok
    mov     rax, rbx
    shl     rax, 6
    add     rax, [rbp - 56]                     # desc
    mov     r12, [rax + 16]                     # cur rec ptr
    mov     r13, [rax + 32]                     # n_recs
    shl     r13, 5
    add     r13, r12                            # rec_end

.align 16
.Lp1m_loop:
    cmp     r12, r13
    jae     .Lp1r_chunk_next
    movzx   eax, byte ptr [r12 + 0]             # tag
    cmp     al, P1_REC_APP
    je      .Lp1m_app
    cmp     al, P1_REC_LAM
    je      .Lp1m_lam
    cmp     al, P1_REC_FORALL
    je      .Lp1m_forall
    cmp     al, P1_REC_IN_STR
    je      .Lp1m_in_str
    cmp     al, P1_REC_CONST_0
    je      .Lp1m_const0
    cmp     al, P1_REC_FALLBACK
    je      .Lp1m_fallback
    cmp     al, P1_REC_CONST_1
    je      .Lp1m_const1
    cmp     al, P1_REC_CONST_2
    je      .Lp1m_const2
    cmp     al, P1_REC_BVAR
    je      .Lp1m_bvar
    cmp     al, P1_REC_SORT
    je      .Lp1m_sort
    cmp     al, P1_REC_IL_SUCC
    je      .Lp1m_il_succ
    cmp     al, P1_REC_IL_PARAM
    je      .Lp1m_il_param
    cmp     al, P1_REC_IN_NUM
    je      .Lp1m_in_num
    add     r12, 32
    jmp     .Lp1m_loop

.Lp1m_app:
    prefetcht0 [r12 + 512]
    mov     r14d, [r12 + 4]                     # ie
    mov     eax, [r12 + 8]                      # fn_idx
    mov     ecx, [r12 + 12]                     # arg_idx
    mov     edi, [r15 + rax * 4 + EXPR_MAP]     # fn
    mov     esi, [r15 + rcx * 4 + EXPR_MAP]     # arg
    # Inline direct-arena App insert (g_p1_direct == 1 guaranteed here!)
    imul    r10d, edi, 0x85EBCA6B
    imul    eax, esi, 0xC2B2AE35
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
    xor     r10d, eax                           # r10d = hash
    mov     eax, [rip + g_expr_cnt]
    cmp     eax, 23068670
    jne     .Lp1m_app_nogap
    mov     eax, 0x04000000
.Lp1m_app_nogap:
    cmp     eax, 0x07BFFFFE
    jae     .Lp1m_app_oom
    lea     edx, [eax + 1]
    mov     [rip + g_expr_cnt], edx
    mov     r8, rax
    shl     r8, 5
    mov     dword ptr [r15 + r8 + 0x06800000],      4
    mov     [r15 + r8 + 0x06800000 + 4],            edi
    mov     [r15 + r8 + 0x06800000 + 8],            esi
    mov     qword ptr [r15 + r8 + 0x06800000 + 12], 0
    mov     [r15 + r8 + 0x06800000 + 20],           r10d
    mov     r9, rdi
    shl     r9, 5
    mov     r11, rsi
    shl     r11, 5
    mov     ecx, [r15 + r9 + 0x06800000 + 24]
    mov     edx, [r15 + r11 + 0x06800000 + 24]
    cmp     ecx, edx
    cmovb   ecx, edx
    mov     [r15 + r8 + 0x06800000 + 24],           ecx
    mov     ecx, [r15 + r9 + 0x06800000 + 28]
    or      ecx, [r15 + r11 + 0x06800000 + 28]
    mov     [r15 + r8 + 0x06800000 + 28],           ecx
    mov     [r15 + r14 * 4 + EXPR_MAP], eax
    add     r12, 32
    jmp     .Lp1m_loop
.Lp1m_app_oom:
    call    expr_mk_app
    jmp     .Lp1r_err

.Lp1m_lam:
    mov     r10d, 5                             # EXPR_LAM
    jmp     .Lp1m_binder
.Lp1m_forall:
    mov     r10d, 6                             # EXPR_FORALL
.Lp1m_binder:
    prefetcht0 [r12 + 512]
    mov     r14d, [r12 + 4]                     # ie
    mov     eax, [r12 + 8]                      # name_idx
    mov     edx, [r12 + 12]                     # type_idx
    mov     r8d, [r12 + 16]                     # body_idx
    movzx   ecx, byte ptr [r12 + 1]             # binfo
    mov     edi, [r15 + rax * 4 + NAME_MAP]     # name
    mov     esi, [r15 + rdx * 4 + EXPR_MAP]     # dom
    mov     edx, [r15 + r8 * 4 + EXPR_MAP]      # body
    # Inline Murmur3 hash matching expr_mk_binder
    imul    r9d, r10d, 0x9E3779B9
    imul    eax, edi, 0x85EBCA6B
    xor     r9d, eax
    imul    eax, esi, 0xC2B2AE35
    xor     r9d, eax
    imul    eax, edx, 0x27D4EB2D
    xor     r9d, eax
    xor     r9d, ecx
    mov     eax, r9d
    shr     eax, 16
    xor     r9d, eax
    imul    r9d, r9d, 0x85EBCA6B
    mov     eax, r9d
    shr     eax, 13
    xor     r9d, eax
    imul    r9d, r9d, 0xC2B2AE35
    mov     eax, r9d
    shr     eax, 16
    xor     r9d, eax                            # r9d = hash
    mov     eax, [rip + g_expr_cnt]
    cmp     eax, 23068670
    jne     .Lp1m_bind_nogap
    mov     eax, 0x04000000
.Lp1m_bind_nogap:
    cmp     eax, 0x07BFFFFE
    jae     .Lp1m_bind_oom
    lea     r11d, [eax + 1]
    mov     [rip + g_expr_cnt], r11d
    mov     r8, rax
    shl     r8, 5
    mov     [r15 + r8 + 0x06800000],      r10d  # tag
    mov     [r15 + r8 + 0x06800000 + 4],  edi   # name
    mov     [r15 + r8 + 0x06800000 + 8],  esi   # dom
    mov     [r15 + r8 + 0x06800000 + 12], edx   # body
    mov     [r15 + r8 + 0x06800000 + 16], ecx   # binfo
    mov     [r15 + r8 + 0x06800000 + 20], r9d   # hash
    mov     r9, rsi
    shl     r9, 5
    mov     r11, rdx
    shl     r11, 5
    mov     ecx, [r15 + r11 + 0x06800000 + 24]  # body.lbr
    test    ecx, ecx
    jz      .Lp1m_bind_lbr1
    dec     ecx
.Lp1m_bind_lbr1:
    mov     edx, [r15 + r9 + 0x06800000 + 24]   # dom.lbr
    cmp     ecx, edx
    cmovb   ecx, edx
    mov     [r15 + r8 + 0x06800000 + 24], ecx
    mov     ecx, [r15 + r9 + 0x06800000 + 28]
    or      ecx, [r15 + r11 + 0x06800000 + 28]
    mov     [r15 + r8 + 0x06800000 + 28], ecx
    mov     [r15 + r14 * 4 + EXPR_MAP], eax
    add     r12, 32
    jmp     .Lp1m_loop
.Lp1m_bind_oom:
    call    expr_mk_lam
    jmp     .Lp1r_err

.Lp1m_in_str:
    mov     r14d, [r12 + 4]                     # in
    mov     rdi, [r12 + 24]                     # raw_off
    add     rdi, [rbp - 40]                     # str_ptr
    movzx   esi, word ptr [r12 + 2]             # str_len
    call    str_intern
    mov     ecx, [r12 + 8]                      # pre_idx
    mov     edi, [r15 + rcx * 4 + NAME_MAP]
    mov     esi, eax
    call    name_mk_str
    mov     [r15 + r14 * 4 + NAME_MAP], eax
    add     r12, 32
    jmp     .Lp1m_loop

.Lp1m_in_num:
    mov     r14d, [r12 + 4]                     # in
    mov     ecx, [r12 + 8]                      # pre_idx
    mov     edi, [r15 + rcx * 4 + NAME_MAP]
    mov     esi, [r12 + 12]                     # num
    call    name_mk_num
    mov     [r15 + r14 * 4 + NAME_MAP], eax
    add     r12, 32
    jmp     .Lp1m_loop

.Lp1m_const0:
    mov     r14d, [r12 + 4]                     # ie
    mov     ecx, [r12 + 8]                      # name_idx
    mov     edi, [r15 + rcx * 4 + NAME_MAP]
    xor     esi, esi
    xor     edx, edx
    call    expr_mk_const
    mov     [r15 + r14 * 4 + EXPR_MAP], eax
    add     r12, 32
    jmp     .Lp1m_loop

.Lp1m_const1:
    mov     edi, 1
    call    aux_alloc
    mov     esi, eax                            # us_off
    mov     ecx, [r12 + 12]                     # us0_idx
    mov     edx, [r15 + rcx * 4 + LEVEL_MAP]
    mov     [r15 + rsi], edx
    mov     r14d, [r12 + 4]                     # ie
    mov     ecx, [r12 + 8]                      # name_idx
    mov     edi, [r15 + rcx * 4 + NAME_MAP]
    mov     edx, 1
    call    expr_mk_const
    mov     [r15 + r14 * 4 + EXPR_MAP], eax
    add     r12, 32
    jmp     .Lp1m_loop

.Lp1m_const2:
    mov     edi, 2
    call    aux_alloc
    mov     esi, eax                            # us_off
    mov     ecx, [r12 + 12]                     # us0_idx
    mov     edx, [r15 + rcx * 4 + LEVEL_MAP]
    mov     [r15 + rsi], edx
    mov     ecx, [r12 + 16]                     # us1_idx
    mov     edx, [r15 + rcx * 4 + LEVEL_MAP]
    mov     [r15 + rsi + 4], edx
    mov     r14d, [r12 + 4]                     # ie
    mov     ecx, [r12 + 8]                      # name_idx
    mov     edi, [r15 + rcx * 4 + NAME_MAP]
    mov     edx, 2
    call    expr_mk_const
    mov     [r15 + r14 * 4 + EXPR_MAP], eax
    add     r12, 32
    jmp     .Lp1m_loop

.Lp1m_bvar:
    mov     r14d, [r12 + 4]
    mov     edi, [r12 + 8]
    call    expr_mk_bvar
    mov     [r15 + r14 * 4 + EXPR_MAP], eax
    add     r12, 32
    jmp     .Lp1m_loop

.Lp1m_sort:
    mov     r14d, [r12 + 4]
    mov     ecx, [r12 + 8]
    mov     edi, [r15 + rcx * 4 + LEVEL_MAP]
    call    expr_mk_sort
    mov     [r15 + r14 * 4 + EXPR_MAP], eax
    add     r12, 32
    jmp     .Lp1m_loop

.Lp1m_il_succ:
    mov     r14d, [r12 + 4]
    mov     ecx, [r12 + 8]
    mov     edi, [r15 + rcx * 4 + LEVEL_MAP]
    call    level_mk_succ
    mov     [r15 + r14 * 4 + LEVEL_MAP], eax
    add     r12, 32
    jmp     .Lp1m_loop

.Lp1m_il_param:
    mov     r14d, [r12 + 4]
    mov     ecx, [r12 + 8]
    mov     edi, [r15 + rcx * 4 + NAME_MAP]
    call    level_mk_param
    mov     [r15 + r14 * 4 + LEVEL_MAP], eax
    add     r12, 32
    jmp     .Lp1m_loop

.Lp1m_fallback:
    mov     rdi, [r12 + 24]                     # raw_off
    add     rdi, [rbp - 40]                     # line_ptr
    mov     esi, [r12 + 8]                      # line_len
    call    ndj_process_line
    test    eax, eax
    jz      .Lp1r_err
    add     r12, 32
    jmp     .Lp1m_loop

.Lp1r_chunk_next:
    inc     ebx
    jmp     .Lp1r_chunk_lp

.Lp1r_ok:
    mov     dword ptr [rip + g_p1_direct], 0
    mov     rdi, [rbp - 56]                     # shm_base (free now -> reuse for shard overflow)
    mov     esi, [rbp - 68]                     # W
    call    p1_build_expr_ht_sharded
    mov     dword ptr [rbp - 72], 1
    jmp     .Lp1r_cleanup_both
.Lp1r_err:
    mov     dword ptr [rip + g_p1_direct], 0
    mov     dword ptr [rbp - 72], 0
    jmp     .Lp1r_cleanup_both
.Lp1r_fb_unmap_both:
    mov     dword ptr [rbp - 72], -1
.Lp1r_cleanup_both:
    mov     eax, 11                             # SYS_MUNMAP
    mov     rdi, [rbp - 56]
    mov     rsi, [rbp - 64]
    syscall
    mov     eax, 11                             # SYS_MUNMAP
    mov     rdi, [rbp - 40]
    mov     rsi, [rbp - 48]
    syscall
    mov     eax, [rbp - 72]
    jmp     .Lp1r_ret
.Lp1r_fb_unmap_file:
    mov     eax, 11                             # SYS_MUNMAP
    mov     rdi, [rbp - 40]
    mov     rsi, [rbp - 48]
    syscall
.Lp1r_fb_nomap:
    mov     eax, -1
.Lp1r_ret:
    add     rsp, 112
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    pop     rbp
    ret

# -----------------------------------------------------------------------------
# p1_build_expr_ht_sharded(rdi = shm_base, esi = W)
# Builds 256 MiB MAP_SHARED EXPR_HT in parallel across S = 2/4/8 disjoint shards.
# -----------------------------------------------------------------------------
p1_build_expr_ht_sharded:
    push    rbp
    mov     rbp, rsp
    push    rbx
    push    r12
    push    r13
    push    r14
    sub     rsp, 96
    # [rbp-40] = shm_base
    # [rbp-44] = nshards (S)
    # [rbp-48] = mask
    # [rbp-52] = shard_slots
    # [rbp-56] = shard_shift
    # [rbp-60] = expr_cnt
    # [rbp-96..-65] = pids[8]
    mov     [rbp - 40], rdi
    mov     eax, [rip + g_expr_cnt]
    cmp     eax, 1
    jbe     .Lp1ht_ret
    mov     [rbp - 60], eax

    # Compute actual_cnt (excluding gap [23068670 .. 0x04000000))
    mov     ecx, eax
    cmp     ecx, 0x04000000
    jb      .Lp1ht_ac_ok
    sub     ecx, (0x04000000 - 23068670)
.Lp1ht_ac_ok:
    # Choose mask in [0x3FFFF .. 0x3FFFFFF] with <= 75% load factor
    mov     edx, 0x3FFFF
.Lp1ht_m_lp:
    cmp     edx, 0x3FFFFFF
    jae     .Lp1ht_m_done
    mov     eax, edx
    shr     eax, 2
    mov     r8d, edx
    sub     r8d, eax                            # mask - (mask >> 2)
    cmp     r8d, ecx
    ja      .Lp1ht_m_done
    lea     edx, [edx * 2 + 1]
    jmp     .Lp1ht_m_lp
.Lp1ht_m_done:
    mov     [rip + g_expr_ht_mask], edx
    mov     [rbp - 48], edx                     # mask

    # S = 8 if W >= 8, 4 if W >= 4, else 2
    mov     eax, 2
    cmp     esi, 4
    jb      .Lp1ht_s_ok
    mov     eax, 4
    cmp     esi, 8
    jb      .Lp1ht_s_ok
    mov     eax, 8
.Lp1ht_s_ok:
    mov     [rbp - 44], eax                     # S
    # shard_slots = (mask + 1) / S
    mov     eax, [rbp - 48]
    inc     eax
    xor     edx, edx
    div     dword ptr [rbp - 44]
    mov     [rbp - 52], eax                     # shard_slots
    bsf     ecx, eax
    mov     [rbp - 56], ecx                     # shard_shift

    # Zero overflow counters [shm_base + 0 .. +64)
    mov     rdi, [rbp - 40]
    xor     eax, eax
    mov     ecx, 8
.Lp1ht_zovf:
    mov     qword ptr [rdi + rcx * 8 - 8], 0
    dec     ecx
    jnz     .Lp1ht_zovf

    # Fork S shard workers
    xor     ebx, ebx                            # s = 0
    mov     r12d, [rbp - 44]                    # S
.Lp1ht_fork:
    cmp     ebx, r12d
    jae     .Lp1ht_wait
    mov     eax, 57                             # SYS_FORK
    syscall
    test    rax, rax
    jz      .Lp1ht_worker
    js      .Lp1ht_wait
    mov     [rbp - 96 + rbx * 4], eax
    inc     ebx
    jmp     .Lp1ht_fork

.Lp1ht_worker:
    # Worker for shard ebx (0..S-1)
    mov     r12d, [rbp - 48]                    # mask
    mov     ecx, [rbp - 56]                     # shard_shift
    mov     r13d, [rbp - 60]                    # expr_cnt
    mov     eax, ebx
    inc     eax
    imul    eax, [rbp - 52]                     # shard_end = (s + 1) * shard_slots
    mov     edx, [rbp - 44]
    dec     edx
    cmp     ebx, edx
    jne     .Lp1ht_se_ok
    cmp     r12d, 0x3FFFFFF
    jne     .Lp1ht_se_ok
    mov     eax, 0x3FFFFFF                      # protect canary at 0x53FFFFFC
.Lp1ht_se_ok:
    mov     r14d, eax                           # shard_end
    mov     rsi, rbx
    shl     rsi, 16                             # s * 65536
    add     rsi, [rbp - 40]
    add     rsi, 4096                           # ovf_ptr
    xor     r11d, r11d                          # ovf_cnt = 0
    sub     rsp, 128                            # 8-way prefetch batch: 8 x (slot, packed, h, id)
    xor     edi, edi                            # b = 0
    mov     edx, 1                              # id = 1
.Lp1ht_wlp:
    cmp     edx, r13d
    jae     .Lp1ht_wflush_final
    cmp     edx, 23068670
    jne     .Lp1ht_wid_ok
    mov     edx, 0x04000000
    cmp     edx, r13d
    jae     .Lp1ht_wflush_final
.Lp1ht_wid_ok:
    mov     rax, rdx
    shl     rax, 5
    mov     r8d, [r15 + rax + 0x06800000 + 20]  # h
    mov     r9d, r8d
    and     r9d, r12d                           # slot = h & mask
    cmp     r9d, 0x3FFFFFF
    jne     .Lp1ht_s0
    xor     r9d, r9d
.Lp1ht_s0:
    mov     eax, r9d
    shr     eax, cl                             # slot >> shard_shift
    cmp     eax, ebx
    jne     .Lp1ht_wnext
    # Issue prefetcht0 immediately and buffer in 8-way batch (Lab 4 Exp B)
    prefetcht0 [r15 + r9 * 4 + 0x44000000]
    mov     r10d, r8d
    and     r10d, 0xF8000000
    or      r10d, edx                           # packed = fp5 | id27
    mov     rax, rdi
    shl     rax, 4
    mov     [rsp + rax],      r9d               # slot
    mov     [rsp + rax + 4],  r10d              # packed
    mov     [rsp + rax + 8],  r8d               # h
    mov     [rsp + rax + 12], edx               # id
    inc     edi
    cmp     edi, 8
    jb      .Lp1ht_wnext
    # Flush 8 prefetched entries
    xor     eax, eax
.Lp1ht_fl_lp:
    mov     r9d,  [rsp + rax]                   # slot
    mov     r10d, [rsp + rax + 4]               # packed
.Lp1ht_probe:
    cmp     dword ptr [r15 + r9 * 4 + 0x44000000], 0
    je      .Lp1ht_put
    inc     r9d
    cmp     r9d, r14d
    jb      .Lp1ht_probe
    # Boundary overflow -> record (h, id) for parent global wrap
    cmp     r11d, 8192
    jae     .Lp1ht_fl_next
    mov     r8d, [rsp + rax + 8]
    mov     r9d, [rsp + rax + 12]
    mov     [rsi + r11 * 8], r8d
    mov     [rsi + r11 * 8 + 4], r9d
    inc     r11d
    jmp     .Lp1ht_fl_next
.Lp1ht_put:
    mov     [r15 + r9 * 4 + 0x44000000], r10d
.Lp1ht_fl_next:
    add     eax, 16
    cmp     eax, 128
    jb      .Lp1ht_fl_lp
    xor     edi, edi
.Lp1ht_wnext:
    inc     edx
    jmp     .Lp1ht_wlp
.Lp1ht_wflush_final:
    shl     edi, 4
    xor     eax, eax
.Lp1ht_ff_lp:
    cmp     eax, edi
    jae     .Lp1ht_wdone
    mov     r9d,  [rsp + rax]
    mov     r10d, [rsp + rax + 4]
.Lp1ht_fprobe:
    cmp     dword ptr [r15 + r9 * 4 + 0x44000000], 0
    je      .Lp1ht_fput
    inc     r9d
    cmp     r9d, r14d
    jb      .Lp1ht_fprobe
    cmp     r11d, 8192
    jae     .Lp1ht_ff_next
    mov     r8d, [rsp + rax + 8]
    mov     r9d, [rsp + rax + 12]
    mov     [rsi + r11 * 8], r8d
    mov     [rsi + r11 * 8 + 4], r9d
    inc     r11d
    jmp     .Lp1ht_ff_next
.Lp1ht_fput:
    mov     [r15 + r9 * 4 + 0x44000000], r10d
.Lp1ht_ff_next:
    add     eax, 16
    jmp     .Lp1ht_ff_lp
.Lp1ht_wdone:
    add     rsp, 128
    mov     rdi, [rbp - 40]
    mov     [rdi + rbx * 8], r11
    mov     eax, 231                            # SYS_EXIT_GROUP
    xor     edi, edi
    syscall

.Lp1ht_wait:
    mov     r13d, ebx                           # spawned
    # Overlap read-only NAME_MAP + max_dep[] acyclicity precheck in parent
    # while the S shard workers build MAP_SHARED EXPR_HT in parallel!
    call    par_precheck_decls_lt
    sub     rsp, 16
    xor     ebx, ebx
.Lp1ht_wait_lp:
    cmp     ebx, r13d
    jae     .Lp1ht_wait_done
.Lp1ht_wait_retry:
    mov     eax, 61                             # SYS_WAIT4
    mov     edi, [rbp - 96 + rbx * 4]
    mov     rsi, rsp
    xor     edx, edx
    xor     r10d, r10d
    syscall
    cmp     rax, -4
    je      .Lp1ht_wait_retry
    inc     ebx
    jmp     .Lp1ht_wait_lp
.Lp1ht_wait_done:
    add     rsp, 16

    # Insert any tiny shard-boundary overflow entries with global wrap
    mov     r12d, [rbp - 48]                    # mask
    xor     ebx, ebx                            # s = 0
.Lp1ht_ovf_s:
    cmp     ebx, [rbp - 44]
    jae     .Lp1ht_ret
    mov     rdi, [rbp - 40]
    mov     rcx, [rdi + rbx * 8]                # ovf_cnt
    test    rcx, rcx
    jz      .Lp1ht_ovf_nexts
    mov     rsi, rbx
    shl     rsi, 16
    add     rsi, rdi
    add     rsi, 4096                           # ovf_ptr
    xor     r13d, r13d                          # k = 0
.Lp1ht_ovf_k:
    cmp     r13, rcx
    jae     .Lp1ht_ovf_nexts
    mov     r8d, [rsi + r13 * 8]                # h
    mov     edx, [rsi + r13 * 8 + 4]            # id
    mov     r10d, r8d
    and     r10d, 0xF8000000
    or      r10d, edx
    mov     r9d, r8d
    and     r9d, r12d
.Lp1ht_ovf_p:
    cmp     r9d, 0x3FFFFFF
    jne     .Lp1ht_ovf_p2
    xor     r9d, r9d
.Lp1ht_ovf_p2:
    cmp     dword ptr [r15 + r9 * 4 + 0x44000000], 0
    je      .Lp1ht_ovf_put
    inc     r9d
    and     r9d, r12d
    jmp     .Lp1ht_ovf_p
.Lp1ht_ovf_put:
    mov     [r15 + r9 * 4 + 0x44000000], r10d
    inc     r13
    jmp     .Lp1ht_ovf_k
.Lp1ht_ovf_nexts:
    inc     ebx
    jmp     .Lp1ht_ovf_s

.Lp1ht_ret:
    add     rsp, 96
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    pop     rbp
    ret
