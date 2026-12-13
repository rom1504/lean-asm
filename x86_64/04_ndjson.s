.intel_syntax noprefix

# =============================================================================
# 04_ndjson.s — Streaming lean4export v3.0/v3.1 NDJSON Parser in x86_64 Assembly
# =============================================================================

.equ NAME_MAP,          0x7E000000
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

# j_dispatch_key(rdi = table, edx = key_len) -> rax (target ptr or 0)
# Table entries (12B each): .long (key - .), key_len, (target - .); terminated by .long 0
j_dispatch_key:
    lea     r8, [r15 + STR_SCRATCH]
.Ljdk_lp:
    movsxd  rax, dword ptr [rdi]
    test    rax, rax
    jz      .Ljdk_miss
    cmp     [rdi + 4], edx
    jne     .Ljdk_next
    add     rax, rdi
    xor     ecx, ecx
.Ljdk_cmp:
    cmp     ecx, edx
    jae     .Ljdk_hit
    movzx   esi, byte ptr [rax + rcx]
    cmp     sil, [r8 + rcx]
    jne     .Ljdk_next
    inc     ecx
    jmp     .Ljdk_cmp
.Ljdk_next:
    add     rdi, 12
    jmp     .Ljdk_lp
.Ljdk_hit:
    movsxd  rax, dword ptr [rdi + 8]
    lea     rax, [rdi + 8 + rax]
    ret
.Ljdk_miss:
    xor     eax, eax
    ret

# j_obj_next() -> eax = 1 if ',' consumed, 0 otherwise
j_obj_next:
    call    j_peek
    cmp     eax, ','
    jne     .Ljon_no
    inc     qword ptr [rip + g_jp]
    mov     eax, 1
    ret
.Ljon_no:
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
    call    j_obj_next
    test    eax, eax
    jnz     .Ljsv_oloop
    jmp     .Ljsv_close
.Ljsv_arr:
    inc     qword ptr [rip + g_jp]
    call    j_peek
    cmp     eax, ']'
    je      .Ljsv_close
.Ljsv_aloop:
    call    j_skip_value
    call    j_obj_next
    test    eax, eax
    jnz     .Ljsv_aloop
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
    call    j_obj_next
    test    eax, eax
    jnz     .Lpma_loop
    jmp     .Lpma_end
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
    call    j_obj_next
    test    eax, eax
    jnz     .Lpos_loop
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
    call    j_obj_next
    test    eax, eax
    jnz     .Lpon_loop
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
    call    j_obj_next
    test    eax, eax
    jnz     .Lpoc_loop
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
    call    j_obj_next
    test    eax, eax
    jnz     .Lpoa_loop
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
    lea     rdi, [rip + .Lpob_ktab]
    call    j_dispatch_key
    test    rax, rax
    jz      .Lpob_skip
    jmp     rax
.Lpob_skip:
    call    j_skip_value
    jmp     .Lpob_next
.section .rodata
.Lpob_ktab:
    .long k_name - .,       4, .Lpob_name - .
    .long k_type - .,       4, .Lpob_type - .
    .long k_body - .,       4, .Lpob_body - .
    .long k_binderInfo - ., 10, .Lpob_binfo - .
    .long 0
.section .text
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
    call    j_obj_next
    test    eax, eax
    jnz     .Lpob_loop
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
    lea     rdi, [rip + .Lpol_ktab]
    call    j_dispatch_key
    test    rax, rax
    jz      .Lpol_skip
    jmp     rax
.Lpol_skip:
    call    j_skip_value
    jmp     .Lpol_next
.section .rodata
.Lpol_ktab:
    .long k_name - .,  4, .Lpol_name - .
    .long k_type - .,  4, .Lpol_type - .
    .long k_value - ., 5, .Lpol_val - .
    .long k_body - .,  4, .Lpol_body - .
    .long 0
.section .text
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
    call    j_obj_next
    test    eax, eax
    jnz     .Lpol_loop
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
    lea     rdi, [rip + .Lpop_ktab]
    call    j_dispatch_key
    test    rax, rax
    jz      .Lpop_skip
    jmp     rax
.Lpop_skip:
    call    j_skip_value
    jmp     .Lpop_next
.section .rodata
.Lpop_ktab:
    .long k_typeName - ., 8, .Lpop_tn - .
    .long k_idx - .,      3, .Lpop_idx - .
    .long k_struct - .,   6, .Lpop_st - .
    .long 0
.section .text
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
    call    j_obj_next
    test    eax, eax
    jnz     .Lpop_loop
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
    call    j_obj_next
    test    eax, eax
    jnz     .Lpom_loop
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
    call    j_obj_next
    test    eax, eax
    jnz     .Lpdc_arr_loop
    jmp     .Lpdc_arr_end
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
    lea     rdi, [rip + .Lpdc_ktab]
    call    j_dispatch_key
    test    rax, rax
    jz      .Lpdc_skip
    jmp     rax
.Lpdc_skip:
    call    j_skip_value
    jmp     .Lpdc_next
.section .rodata
.Lpdc_ktab:
    .long k_name - .,        4, .Lpdc_name - .
    .long k_levelParams - ., 11, .Lpdc_lp - .
    .long k_type - .,        4, .Lpdc_type - .
    .long k_value - .,       5, .Lpdc_val - .
    .long k_hints - .,       5, .Lpdc_hints - .
    .long k_kind - .,        4, .Lpdc_qkind - .
    .long 0
.section .text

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
    call    j_obj_next
    test    eax, eax
    jnz     .Lpdc_loop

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
    lea     rdi, [rip + .Lpit_ktab]
    call    j_dispatch_key
    test    rax, rax
    jz      .Lpit_skip
    jmp     rax
.Lpit_skip:
    call    j_skip_value
    jmp     .Lpit_next
.section .rodata
.Lpit_ktab:
    .long k_name - .,        4, .Lpit_name - .
    .long k_levelParams - ., 11, .Lpit_lp - .
    .long k_type - .,        4, .Lpit_type - .
    .long k_numParams - .,   9, .Lpit_np - .
    .long k_numIndices - ., 10, .Lpit_ni - .
    .long k_ctors - .,       5, .Lpit_ctors - .
    .long k_isRec - .,       5, .Lpit_isrec - .
    .long k_all - .,         3, .Lpit_all - .
    .long 0
.section .text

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
    call    j_obj_next
    test    eax, eax
    jnz     .Lpit_loop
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
    lea     rdi, [rip + .Lpic_ktab]
    call    j_dispatch_key
    test    rax, rax
    jz      .Lpic_skip
    jmp     rax
.Lpic_skip:
    call    j_skip_value
    jmp     .Lpic_next
.section .rodata
.Lpic_ktab:
    .long k_name - .,        4, .Lpic_name - .
    .long k_levelParams - ., 11, .Lpic_lp - .
    .long k_type - .,        4, .Lpic_type - .
    .long k_induct - .,      6, .Lpic_ind - .
    .long k_cidx - .,        4, .Lpic_cidx - .
    .long k_numParams - .,   9, .Lpic_np - .
    .long k_numFields - .,   9, .Lpic_nf - .
    .long 0
.section .text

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
    call    j_obj_next
    test    eax, eax
    jnz     .Lpic_loop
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
    call    j_obj_next
    test    eax, eax
    jnz     .Lprr_obj
.Lprr_oend:
    mov     dil, '}'
    call    j_expect
    inc     ebx
    call    j_obj_next
    test    eax, eax
    jnz     .Lprr_arr
    jmp     .Lprr_aend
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
    lea     rdi, [rip + .Lpir_ktab]
    call    j_dispatch_key
    test    rax, rax
    jz      .Lpir_skip
    jmp     rax
.Lpir_skip:
    call    j_skip_value
    jmp     .Lpir_next
.section .rodata
.Lpir_ktab:
    .long k_name - .,        4, .Lpir_name - .
    .long k_levelParams - ., 11, .Lpir_lp - .
    .long k_type - .,        4, .Lpir_type - .
    .long k_numParams - .,   9, .Lpir_np - .
    .long k_numIndices - ., 10, .Lpir_ni - .
    .long k_numMotives - ., 10, .Lpir_nmot - .
    .long k_numMinors - .,   9, .Lpir_nmin - .
    .long k_rules - .,       5, .Lpir_rules - .
    .long k_k - .,           1, .Lpir_k - .
    .long 0
.section .text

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
    call    j_obj_next
    test    eax, eax
    jnz     .Lpir_loop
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
    lea     rdi, [rip + .Lpdi_ktab]
    call    j_dispatch_key
    test    rax, rax
    jz      .Lpdi_skip
    jmp     rax
.Lpdi_skip:
    call    j_skip_value
    jmp     .Lpdi_next
.section .rodata
.Lpdi_ktab:
    .long k_types - .,           5, .Lpdi_types - .
    .long k_inductiveVals - .,  13, .Lpdi_types - .
    .long k_ctors - .,           5, .Lpdi_ctors - .
    .long k_constructorVals - ., 15, .Lpdi_ctors - .
    .long k_recs - .,            4, .Lpdi_recs - .
    .long k_recursorVals - .,   12, .Lpdi_recs - .
    .long 0
.section .text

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
    call    j_obj_next
    test    eax, eax
    jnz     .Lpdi_tloop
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
    call    j_obj_next
    test    eax, eax
    jnz     .Lpdi_cloop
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
    call    j_obj_next
    test    eax, eax
    jnz     .Lpdi_rloop
.Lpdi_rclose:
    mov     dil, ']'
    call    j_expect

.Lpdi_next:
    call    j_obj_next
    test    eax, eax
    jnz     .Lpdi_loop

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

    lea     rdi, [rip + .Lnpl_ktab]
    call    j_dispatch_key
    test    rax, rax
    jz      .Lnpl_skip
    jmp     rax

.section .rodata
.Lnpl_ktab:
    .long k_in - .,        2, .Lnpl_in - .
    .long k_il - .,        2, .Lnpl_il - .
    .long k_ie - .,        2, .Lnpl_ie - .
    .long k_meta - .,      4, .Lnpl_skip - .
    .long k_str - .,       3, .Lnpl_str - .
    .long k_num - .,       3, .Lnpl_num - .
    .long k_succ - .,      4, .Lnpl_succ - .
    .long k_max - .,       3, .Lnpl_max - .
    .long k_imax - .,      4, .Lnpl_imax - .
    .long k_param - .,     5, .Lnpl_param - .
    .long k_bvar - .,      4, .Lnpl_bvar - .
    .long k_sort - .,      4, .Lnpl_sort - .
    .long k_const - .,     5, .Lnpl_const - .
    .long k_app - .,       3, .Lnpl_app - .
    .long k_lam - .,       3, .Lnpl_lam - .
    .long k_forallE - .,   7, .Lnpl_forall - .
    .long k_letE - .,      4, .Lnpl_let - .
    .long k_proj - .,      4, .Lnpl_proj - .
    .long k_natVal - .,    6, .Lnpl_natVal - .
    .long k_strVal - .,    6, .Lnpl_strVal - .
    .long k_mdata - .,     5, .Lnpl_mdata - .
    .long k_axiom - .,     5, .Lnpl_axiom - .
    .long k_def - .,       3, .Lnpl_def - .
    .long k_thm - .,       3, .Lnpl_thm - .
    .long k_opaque - .,    6, .Lnpl_opaque - .
    .long k_quot - .,      4, .Lnpl_quot - .
    .long k_inductive - ., 9, .Lnpl_inductive - .
    .long 0
.section .text

.Lnpl_skip:
    call    j_skip_value
    jmp     .Lnpl_next

.Lnpl_in:
    mov     r12d, 1
    jmp     .Lnpl_read_id
.Lnpl_il:
    mov     r12d, 2
    jmp     .Lnpl_read_id
.Lnpl_ie:
    mov     r12d, 3
.Lnpl_read_id:
    call    j_parse_u64
    mov     r13d, eax
    jmp     .Lnpl_next

.Lnpl_str:
    call    parse_obj_str
    jmp     .Lnpl_set_res
.Lnpl_num:
    call    parse_obj_num
    jmp     .Lnpl_set_res
.Lnpl_succ:
    call    j_parse_u64
    mov     edi, [r15 + rax * 4 + LEVEL_MAP]
    call    level_mk_succ
    jmp     .Lnpl_set_res
.Lnpl_max:
    call    parse_pair_lvl
    mov     edi, eax
    mov     esi, edx
    call    level_mk_max
    jmp     .Lnpl_set_res
.Lnpl_imax:
    call    parse_pair_lvl
    mov     edi, eax
    mov     esi, edx
    call    level_mk_imax
    jmp     .Lnpl_set_res
.Lnpl_param:
    call    j_parse_u64
    mov     edi, [r15 + rax * 4 + NAME_MAP]
    call    level_mk_param
    jmp     .Lnpl_set_res
.Lnpl_bvar:
    call    j_parse_u64
    mov     edi, eax
    call    expr_mk_bvar
    jmp     .Lnpl_set_res
.Lnpl_sort:
    call    j_parse_u64
    mov     edi, [r15 + rax * 4 + LEVEL_MAP]
    call    expr_mk_sort
    jmp     .Lnpl_set_res
.Lnpl_const:
    call    parse_obj_const
    jmp     .Lnpl_set_res
.Lnpl_app:
    call    parse_obj_app
    jmp     .Lnpl_set_res
.Lnpl_lam:
    xor     edi, edi
    call    parse_obj_binder
    jmp     .Lnpl_set_res
.Lnpl_forall:
    mov     edi, 1
    call    parse_obj_binder
    jmp     .Lnpl_set_res
.Lnpl_let:
    call    parse_obj_let
    jmp     .Lnpl_set_res
.Lnpl_proj:
    call    parse_obj_proj
    jmp     .Lnpl_set_res
.Lnpl_natVal:
    call    j_parse_nat_val
    jmp     .Lnpl_set_res
.Lnpl_strVal:
    call    j_parse_str_to_scratch
    lea     rdi, [r15 + STR_SCRATCH]
    mov     esi, eax
    call    str_intern
    mov     edi, eax
    call    expr_mk_lit_str
    jmp     .Lnpl_set_res
.Lnpl_mdata:
    call    parse_obj_mdata
.Lnpl_set_res:
    mov     r14d, eax
    jmp     .Lnpl_next

.Lnpl_axiom:
    mov     edi, 1
    jmp     .Lnpl_decl_common
.Lnpl_def:
    mov     edi, 2
    jmp     .Lnpl_decl_common
.Lnpl_thm:
    mov     edi, 3
    jmp     .Lnpl_decl_common
.Lnpl_opaque:
    mov     edi, 4
    jmp     .Lnpl_decl_common
.Lnpl_quot:
    mov     edi, 5
.Lnpl_decl_common:
    call    parse_decl_common
    mov     ebx, eax
    jmp     .Lnpl_next
.Lnpl_inductive:
    call    parse_decl_inductive
    mov     ebx, eax

.Lnpl_next:
    test    ebx, ebx
    jz      .Lnpl_fail
    call    j_obj_next
    test    eax, eax
    jnz     .Lnpl_loop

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
.equ P1_REC_THM_01,     13
.equ P1_REC_DEF_01,     14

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

# Compact callable u32 parser for colder P1 fast paths (sets CF=1 on fail, CF=0 & eax=val on ok)
p1_u32_fn:
    P1_U32  .Lp1u32_fail
    clc
    ret
.Lp1u32_fail:
    stc
    ret

.macro P1_U32_C fail
    call    p1_u32_fn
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
    # [rsp+8]  = chunk_start (file_base + start_off)
    # [rsp+16] = out_end
    mov     [rsp + 0], rdi
    mov     r8,  [rdi + 48]                     # file_base
    mov     rsi, [rdi + 0]
    add     rsi, r8                             # cur = chunk_start
    mov     [rsp + 8], rsi
    mov     r12, [rdi + 8]
    add     r12, r8                             # end
    mov     rcx, [rdi + 24]                     # rec_cap
    mov     rdi, [rdi + 16]                     # out_recs cur
    shl     rcx, 4                              # 16B per P1ChunkRec!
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
    or      ebp, (P1_REC_APP << 28)
    mov     dword ptr [rdi + 0], ebp
    mov     dword ptr [rdi + 4], r8d
    mov     dword ptr [rdi + 8], r9d
    add     rdi, 16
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
    cmp     al, 't'
    je      .Lp1_try_thm
    cmp     al, 'd'
    je      .Lp1_try_def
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
    jmp     .Lp1_ie_close_emit                  # },"ie":<ebp>}\n + emit

.Lp1_try_i:
    movzx   eax, byte ptr [rbx + 3]
    cmp     al, 'e'
    je      .Lp1_try_ie
    cmp     al, 'n'
    je      .Lp1_try_in
    cmp     al, 'l'
    je      .Lp1_try_il
    jmp     .Lp1_fallback

.Lp1_try_ie:
    # {"ie":<ID>,"lam":{"binderInfo":"...","body":<C>,"name":<A>,"type":<B>}}
    # or {"ie":<ID>,"sort":<L>}
    cmp     word ptr [rbx + 4], 0x3A22          # ":
    jne     .Lp1_fallback
    lea     rsi, [rbx + 6]
    P1_U32_C .Lp1_fallback
    mov     ebp, eax                            # ie (id)
    lea     rax, [rsi + 12]
    cmp     rax, r12
    ja      .Lp1_fallback
    mov     rax, 0x7B3A226D616C222C             # ,"lam":{
    cmp     [rsi], rax
    jne     .Lp1_try_ie_sort
    lea     rax, [rsi + 48]
    cmp     rax, r12
    ja      .Lp1_fallback
    add     rsi, 8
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
    lea     rax, [rsi + 12]
    cmp     rax, r12
    ja      .Lp1_fallback
    mov     rax, 0x3A2265707974222C             # ,"type":
    cmp     [rsi], rax
    jne     .Lp1_fallback
    add     rsi, 8
    P1_U32  .Lp1_fallback
    mov     r9d, eax                            # type (b)
    cmp     rsi, r12
    jae     .Lp1_fallback
    cmp     byte ptr [rsi], '}'                 # inner '}'
    jne     .Lp1_fallback
    inc     rsi
    mov     r11d, P1_REC_LAM
    jmp     .Lp1_close_emit
.Lp1_try_ie_sort:
    mov     rax, 0x3A2274726F73222C             # ,"sort":
    cmp     [rsi], rax
    jne     .Lp1_fallback
    add     rsi, 8
    P1_U32_C .Lp1_fallback
    mov     r8d, eax
    mov     r11d, P1_REC_SORT
    jmp     .Lp1_close_emit

.Lp1_try_in:
    # {"in":<ID>,"str":{"pre":<A>,"str":"<S>"}}  or  {"in":<ID>,"num":{"i":<B>,"pre":<A>}}
    cmp     word ptr [rbx + 4], 0x3A22          # ":
    jne     .Lp1_fallback
    lea     rsi, [rbx + 6]
    P1_U32_C .Lp1_fallback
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
    P1_U32_C .Lp1_fallback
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
    sub     r10, [rsp + 8]                      # rel_off from chunk_start
    or      ebp, (P1_REC_IN_STR << 28)
    mov     dword ptr [rdi + 0], ebp
    mov     dword ptr [rdi + 4], r8d
    mov     dword ptr [rdi + 8], r10d
    mov     dword ptr [rdi + 12], r9d
    add     rdi, 16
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
    P1_U32_C .Lp1_fallback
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
    P1_U32_C .Lp1_fallback
    mov     r8d, eax                            # pre (a)
    cmp     rsi, r12
    jae     .Lp1_fallback
    cmp     byte ptr [rsi], '}'                 # inner '}'
    jne     .Lp1_fallback
    inc     rsi
    mov     r11d, P1_REC_IN_NUM
    jmp     .Lp1_close_emit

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
    P1_U32_C .Lp1_fallback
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
    P1_U32_C .Lp1_fallback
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
    P1_U32_C .Lp1_fallback
    mov     r14d, eax                           # us1 (c)
    cmp     rsi, r12
    jae     .Lp1_fallback
    cmp     byte ptr [rsi], ']'
    jne     .Lp1_fallback
    mov     r11d, P1_REC_CONST_2
.Lp1_const_us_end:
    inc     rsi                                 # skip ']'
.Lp1_ie_close_emit:
    # Shared tail: },"ie":<ebp>}\n + emit (r11b, r10b, ebp, r8d, r9d, r14d)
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
    P1_U32_C .Lp1_fallback
    mov     ebp, eax                            # ie (id)
.Lp1_close_emit:
    # Shared tail: }\n + emit (r11b, r10b, ebp, r8d, r9d, r14d)
    cmp     rsi, r12
    jae     .Lp1_fallback
    cmp     byte ptr [rsi], '}'
    jne     .Lp1_fallback
    inc     rsi
    cmp     rsi, r12
    je      .Lp1_do_emit
    cmp     byte ptr [rsi], 10
    jne     .Lp1_fallback
    inc     rsi
.Lp1_do_emit:
    shl     r11d, 28
    or      ebp, r11d
    cmp     r11d, (P1_REC_LAM << 28)
    je      .Lp1_do_emit_bind
    cmp     r11d, (P1_REC_FORALL << 28)
    jne     .Lp1_do_emit_plain
.Lp1_do_emit_bind:
    shl     r10d, 29
    or      r8d, r10d
.Lp1_do_emit_plain:
    mov     dword ptr [rdi + 0], ebp
    mov     dword ptr [rdi + 4], r8d
    mov     dword ptr [rdi + 8], r9d
    mov     dword ptr [rdi + 12], r14d
    add     rdi, 16
    inc     r15
    jmp     .Lp1_line

.Lp1_try_thm:
    # {"thm":{"all":[...],"levelParams":[...],"name":<N>,"type":<T>,"value":<V>}}
    lea     rax, [rbx + 56]
    cmp     rax, r12
    ja      .Lp1_fallback
    mov     rax, 0x7B3A226D6874227B             # {"thm":{
    cmp     [rbx], rax
    jne     .Lp1_fallback
    cmp     dword ptr [rbx + 8], 0x6C6C6122     # "all
    jne     .Lp1_fallback
    cmp     word ptr [rbx + 12], 0x3A22         # ":
    jne     .Lp1_fallback
    cmp     byte ptr [rbx + 14], '['
    jne     .Lp1_fallback
    lea     rsi, [rbx + 15]
    # Skip "all":[...] up to ']'
.Lp1_thm_all:
    cmp     rsi, r12
    jae     .Lp1_fallback
    movzx   eax, byte ptr [rsi]
    inc     rsi
    cmp     al, ']'
    jne     .Lp1_thm_all
    lea     rax, [rsi + 24]
    cmp     rax, r12
    ja      .Lp1_fallback
    mov     rax, 0x506C6576656C222C             # ,"levelP
    cmp     [rsi], rax
    jne     .Lp1_fallback
    mov     rax, 0x5B3A22736D617261             # arams":[
    cmp     [rsi + 8], rax
    jne     .Lp1_fallback
    add     rsi, 16
    mov     r14d, 0xFFFFFFFF                    # lp0 = none
    cmp     byte ptr [rsi], ']'
    je      .Lp1_thm_lp_end
    P1_U32_C .Lp1_fallback
    mov     r14d, eax                           # lp0
    cmp     rsi, r12
    jae     .Lp1_fallback
    cmp     byte ptr [rsi], ']'
    jne     .Lp1_fallback                       # >1 levelParam -> fallback
.Lp1_thm_lp_end:
    inc     rsi                                 # skip ']'
    lea     rax, [rsi + 26]
    cmp     rax, r12
    ja      .Lp1_fallback
    mov     rax, 0x3A22656D616E222C             # ,"name":
    cmp     [rsi], rax
    jne     .Lp1_fallback
    add     rsi, 8
    P1_U32_C .Lp1_fallback
    mov     ebp, eax                            # name_idx
    lea     rax, [rsi + 18]
    cmp     rax, r12
    ja      .Lp1_fallback
    mov     rax, 0x3A2265707974222C             # ,"type":
    cmp     [rsi], rax
    jne     .Lp1_fallback
    add     rsi, 8
    P1_U32_C .Lp1_fallback
    mov     r8d, eax                            # type_idx
    lea     rax, [rsi + 14]
    cmp     rax, r12
    ja      .Lp1_fallback
    mov     rax, 0x2265756C6176222C             # ,"value"
    cmp     [rsi], rax
    jne     .Lp1_fallback
    cmp     byte ptr [rsi + 8], ':'
    jne     .Lp1_fallback
    add     rsi, 9
    P1_U32_C .Lp1_fallback
    mov     r9d, eax                            # val_idx
    lea     rax, [rsi + 2]
    cmp     rax, r12
    ja      .Lp1_fallback
    cmp     word ptr [rsi], 0x7D7D              # }}
    jne     .Lp1_fallback
    add     rsi, 2
    cmp     rsi, r12
    je      .Lp1_thm_emit
    cmp     byte ptr [rsi], 10
    jne     .Lp1_fallback
    inc     rsi
.Lp1_thm_emit:
    or      ebp, (P1_REC_THM_01 << 28)
    mov     dword ptr [rdi + 0], ebp
    mov     dword ptr [rdi + 4], r8d
    mov     dword ptr [rdi + 8], r9d
    mov     dword ptr [rdi + 12], r14d
    add     rdi, 16
    inc     r15
    jmp     .Lp1_line

.Lp1_try_def:
    # {"def":{"all":[...],"hints":...,"levelParams":[...],"name":<N>,"safety":"...","type":<T>,"value":<V>}}
    lea     rax, [rbx + 64]
    cmp     rax, r12
    ja      .Lp1_fallback
    mov     rax, 0x7B3A22666564227B             # {"def":{
    cmp     [rbx], rax
    jne     .Lp1_fallback
    cmp     dword ptr [rbx + 8], 0x6C6C6122     # "all
    jne     .Lp1_fallback
    cmp     word ptr [rbx + 12], 0x3A22         # ":
    jne     .Lp1_fallback
    cmp     byte ptr [rbx + 14], '['
    jne     .Lp1_fallback
    lea     rsi, [rbx + 15]
.Lp1_def_all:
    cmp     rsi, r12
    jae     .Lp1_fallback
    movzx   eax, byte ptr [rsi]
    inc     rsi
    cmp     al, ']'
    jne     .Lp1_def_all
    lea     rax, [rsi + 24]
    cmp     rax, r12
    ja      .Lp1_fallback
    mov     rax, 0x2273746E6968222C             # ,"hints"
    cmp     [rsi], rax
    jne     .Lp1_fallback
    cmp     byte ptr [rsi + 8], ':'
    jne     .Lp1_fallback
    add     rsi, 9
    # Parse hints: "opaque"(0), "abbrev"(1), or {"regular":<H>}(H+2)
    movzx   eax, byte ptr [rsi]
    cmp     al, '{'
    je      .Lp1_def_hreg
    cmp     al, '"'
    jne     .Lp1_fallback
    cmp     byte ptr [rsi + 1], 'a'
    je      .Lp1_def_habb
    cmp     byte ptr [rsi + 1], 'o'
    jne     .Lp1_fallback
    mov     rax, 0x2265757161706F22             # "opaque"
    cmp     [rsi], rax
    jne     .Lp1_fallback
    xor     r10d, r10d                          # hints = 0
    add     rsi, 8
    jmp     .Lp1_def_lp
.Lp1_def_habb:
    mov     rax, 0x2276657262626122             # "abbrev"
    cmp     [rsi], rax
    jne     .Lp1_fallback
    mov     r10d, 1                             # hints = 1
    add     rsi, 8
    jmp     .Lp1_def_lp
.Lp1_def_hreg:
    mov     rax, 0x616C75676572227B             # {"regula
    cmp     [rsi], rax
    jne     .Lp1_fallback
    cmp     dword ptr [rsi + 8], 0x3A2272       # r": (3 bytes)
    jne     .Lp1_def_hreg2
.Lp1_def_hreg2:
    cmp     word ptr [rsi + 8], 0x2272          # r"
    jne     .Lp1_fallback
    cmp     byte ptr [rsi + 10], ':'
    jne     .Lp1_fallback
    add     rsi, 11
    P1_U32_C .Lp1_fallback
    cmp     eax, 65530
    jae     .Lp1_fallback
    lea     r10d, [eax + 2]                     # hints = H + 2
    cmp     rsi, r12
    jae     .Lp1_fallback
    cmp     byte ptr [rsi], '}'
    jne     .Lp1_fallback
    inc     rsi
.Lp1_def_lp:
    lea     rax, [rsi + 24]
    cmp     rax, r12
    ja      .Lp1_fallback
    mov     rax, 0x506C6576656C222C             # ,"levelP
    cmp     [rsi], rax
    jne     .Lp1_fallback
    mov     rax, 0x5B3A22736D617261             # arams":[
    cmp     [rsi + 8], rax
    jne     .Lp1_fallback
    add     rsi, 16
    xor     r14d, r14d                          # lp0_plus1 = 0
    cmp     byte ptr [rsi], ']'
    je      .Lp1_def_lp_end
    P1_U32_C .Lp1_fallback
    cmp     eax, 65534
    jae     .Lp1_fallback
    lea     r14d, [eax + 1]
    shl     r14d, 16
    cmp     rsi, r12
    jae     .Lp1_fallback
    cmp     byte ptr [rsi], ']'
    jne     .Lp1_fallback
.Lp1_def_lp_end:
    inc     rsi                                 # skip ']'
    or      r14d, r10d                          # w3 = (lp0_plus1 << 16) | hints
    lea     rax, [rsi + 28]
    cmp     rax, r12
    ja      .Lp1_fallback
    mov     rax, 0x3A22656D616E222C             # ,"name":
    cmp     [rsi], rax
    jne     .Lp1_fallback
    add     rsi, 8
    P1_U32_C .Lp1_fallback
    mov     ebp, eax                            # name_idx
    # Skip ,"safety":"..."
    lea     rax, [rsi + 16]
    cmp     rax, r12
    ja      .Lp1_fallback
    mov     rax, 0x797465666173222C             # ,"safety
    cmp     [rsi], rax
    jne     .Lp1_fallback
    cmp     word ptr [rsi + 8], 0x3A22          # ":
    jne     .Lp1_fallback
    cmp     byte ptr [rsi + 10], '"'
    jne     .Lp1_fallback
    add     rsi, 11
.Lp1_def_saf:
    cmp     rsi, r12
    jae     .Lp1_fallback
    movzx   eax, byte ptr [rsi]
    inc     rsi
    cmp     al, '"'
    jne     .Lp1_def_saf
    lea     rax, [rsi + 18]
    cmp     rax, r12
    ja      .Lp1_fallback
    mov     rax, 0x3A2265707974222C             # ,"type":
    cmp     [rsi], rax
    jne     .Lp1_fallback
    add     rsi, 8
    P1_U32_C .Lp1_fallback
    mov     r8d, eax                            # type_idx
    lea     rax, [rsi + 14]
    cmp     rax, r12
    ja      .Lp1_fallback
    mov     rax, 0x2265756C6176222C             # ,"value"
    cmp     [rsi], rax
    jne     .Lp1_fallback
    cmp     byte ptr [rsi + 8], ':'
    jne     .Lp1_fallback
    add     rsi, 9
    P1_U32_C .Lp1_fallback
    mov     r9d, eax                            # val_idx
    lea     rax, [rsi + 2]
    cmp     rax, r12
    ja      .Lp1_fallback
    cmp     word ptr [rsi], 0x7D7D              # }}
    jne     .Lp1_fallback
    add     rsi, 2
    cmp     rsi, r12
    je      .Lp1_def_emit
    cmp     byte ptr [rsi], 10
    jne     .Lp1_fallback
    inc     rsi
.Lp1_def_emit:
    or      ebp, (P1_REC_DEF_01 << 28)
    mov     dword ptr [rdi + 0], ebp
    mov     dword ptr [rdi + 4], r8d
    mov     dword ptr [rdi + 8], r9d
    mov     dword ptr [rdi + 12], r14d
    add     rdi, 16
    inc     r15
    jmp     .Lp1_line

.Lp1_try_bvar:
    mov     rax, 0x3A2272617662227B             # {"bvar":
    mov     r11d, P1_REC_BVAR
    jmp     .Lp1_try_u32_ie
.Lp1_try_sort:
    mov     rax, 0x3A2274726F73227B             # {"sort":
    mov     r11d, P1_REC_SORT
.Lp1_try_u32_ie:
    cmp     [rbx], rax
    jne     .Lp1_fallback
    lea     rsi, [rbx + 8]
    P1_U32_C .Lp1_fallback
    mov     r8d, eax
    lea     rax, [rsi + 8]
    cmp     rax, r12
    ja      .Lp1_fallback
    cmp     dword ptr [rsi], 0x6569222C         # ,"ie
    jne     .Lp1_fallback
    cmp     word ptr [rsi + 4], 0x3A22          # ":
    jne     .Lp1_fallback
    add     rsi, 6
    P1_U32_C .Lp1_fallback
    mov     ebp, eax
    jmp     .Lp1_close_emit

.Lp1_try_il:
    # {"il":<ID>,"succ":<A>} or {"il":<ID>,"param":<A>}
    cmp     word ptr [rbx + 4], 0x3A22          # ":
    jne     .Lp1_fallback
    lea     rsi, [rbx + 6]
    P1_U32_C .Lp1_fallback
    mov     ebp, eax
    lea     rax, [rsi + 10]
    cmp     rax, r12
    ja      .Lp1_fallback
    mov     rax, 0x3A2263637573222C             # ,"succ":
    cmp     [rsi], rax
    jne     .Lp1_il_param
    add     rsi, 8
    mov     r11d, P1_REC_IL_SUCC
    jmp     .Lp1_il_val
.Lp1_il_param:
    mov     rax, 0x226D61726170222C             # ,"param"
    cmp     [rsi], rax
    jne     .Lp1_fallback
    cmp     byte ptr [rsi + 8], ':'
    jne     .Lp1_fallback
    add     rsi, 9
    mov     r11d, P1_REC_IL_PARAM
.Lp1_il_val:
    P1_U32_C .Lp1_fallback
    mov     r8d, eax
    jmp     .Lp1_close_emit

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
    sub     rax, [rsp + 8]                      # rel_off from chunk_start
    mov     dword ptr [rdi + 0], P1_REC_FALLBACK
    mov     dword ptr [rdi + 4], r14d
    mov     dword ptr [rdi + 8], eax
    add     rdi, 16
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

    # Compute total shm_size = 4096 + (file_size / 8 + W * 4096) * 16, aligned to 4096
    mov     rax, [rbp - 48]
    shr     rax, 3
    mov     edx, ecx
    shl     edx, 12
    add     rax, rdx
    add     rax, 4096
    shl     rax, 4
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
    shl     r8, 4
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
    # Ensure all JIT built-in names are interned (< 256) before skipping NAME_HT for parent >= 256!
    call    jit_ensure_names
    # Allocate temporary Phase-1 aux buffer (MAP_NORESERVE):
    #   +0x00000000: u16 META[64M x 2B] (128 MiB)   +0x20000000: NON_APP_LIST[16M x 8B]
    mov     eax, 9                              # SYS_MMAP
    xor     edi, edi
    mov     esi, 0x2A000000
    mov     edx, 3                              # PROT_READ | PROT_WRITE
    mov     r10d, 0x4022                        # MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE
    mov     r8, -1
    xor     r9d, r9d
    syscall
    cmp     rax, -4096
    jae     .Lp1r_fb_unmap_both
    mov     [rip + g_p1_aux_base], rax
    mov     dword ptr [rip + g_p1_nonapp_cnt], 0
    mov     dword ptr [rip + g_p1_direct], 1
    mov     dword ptr [rip + g_p1_app_cnt], 0
    xor     ebx, ebx                            # chunk idx
.Lp1r_chunk_lp:
    cmp     ebx, [rbp - 68]
    jae     .Lp1r_ok
    mov     rax, rbx
    shl     rax, 6
    add     rax, [rbp - 56]                     # desc
    mov     rcx, [rax + 0]                      # start_off
    add     rcx, [rbp - 40]                     # chunk_base = file_base + start_off
    mov     [rbp - 80], rcx
    mov     r12, [rax + 16]                     # cur rec ptr
    mov     r13, [rax + 32]                     # n_recs
    shl     r13, 4                              # 16B per P1ChunkRec
    add     r13, r12                            # rec_end

.align 16
.Lp1m_loop:
    cmp     r12, r13
    jae     .Lp1r_chunk_next
    mov     r14d, [r12 + 0]                     # w0 = (tag << 28) | id
    mov     eax, r14d
    shr     eax, 28                             # tag
    and     r14d, 0x0FFFFFFF                    # id
    cmp     eax, P1_REC_APP
    je      .Lp1m_app
    cmp     eax, P1_REC_LAM
    je      .Lp1m_lam
    cmp     eax, P1_REC_FORALL
    je      .Lp1m_forall
    cmp     eax, P1_REC_IN_STR
    je      .Lp1m_in_str
    cmp     eax, P1_REC_CONST_0
    je      .Lp1m_const0
    cmp     eax, P1_REC_THM_01
    je      .Lp1m_thm01
    cmp     eax, P1_REC_DEF_01
    je      .Lp1m_def01
    cmp     eax, P1_REC_FALLBACK
    je      .Lp1m_fallback
    cmp     eax, P1_REC_CONST_1
    je      .Lp1m_const1
    cmp     eax, P1_REC_CONST_2
    je      .Lp1m_const2
    cmp     eax, P1_REC_BVAR
    je      .Lp1m_bvar
    cmp     eax, P1_REC_SORT
    je      .Lp1m_sort
    cmp     eax, P1_REC_IL_SUCC
    je      .Lp1m_il_succ
    cmp     eax, P1_REC_IL_PARAM
    je      .Lp1m_il_param
    cmp     eax, P1_REC_IN_NUM
    je      .Lp1m_in_num
    add     r12, 16
    jmp     .Lp1m_loop

.Lp1m_app:
    # 2-stage software prefetch: i+12 -> EXPR_MAP, i+4 -> 8B METADEP (16B stride!)
    lea     rax, [r12 + 192]
    cmp     rax, r13
    jae     .Lp1m_app_npf12
    mov     ecx, [rax]
    shr     ecx, 28
    cmp     ecx, P1_REC_APP
    jne     .Lp1m_app_npf12
    mov     ecx, [rax + 4]
    mov     edx, [rax + 8]
    prefetcht0 [r15 + rcx * 4 + EXPR_MAP]
    prefetcht0 [r15 + rdx * 4 + EXPR_MAP]
.Lp1m_app_npf12:
    mov     r10, [rip + g_p1_aux_base]
    lea     rax, [r12 + 64]
    cmp     rax, r13
    jae     .Lp1m_app_npf4
    mov     ecx, [rax]
    shr     ecx, 28
    cmp     ecx, P1_REC_APP
    jne     .Lp1m_app_npf4
    mov     ecx, [rax + 4]
    mov     edx, [rax + 8]
    mov     ecx, [r15 + rcx * 4 + EXPR_MAP]
    mov     edx, [r15 + rdx * 4 + EXPR_MAP]
    prefetcht0 [r10 + rcx * 2]
    prefetcht0 [r10 + rdx * 2]
.Lp1m_app_npf4:
    mov     eax, [r12 + 4]                      # fn_idx
    mov     ecx, [r12 + 8]                      # arg_idx
    mov     edi, [r15 + rax * 4 + EXPR_MAP]     # fn
    mov     esi, [r15 + rcx * 4 + EXPR_MAP]     # arg
    # Inline 16B Hot App insert (zero EXPR_ARENA reads, zero EXPR_COLD writes, compact u16 META!)
    mov     eax, [rip + g_expr_cnt]
    cmp     eax, 46137340
    jae     .Lp1m_app_oom
    lea     edx, [eax + 1]
    mov     [rip + g_expr_cnt], edx
    inc     dword ptr [rip + g_p1_app_cnt]
    mov     r8, rax
    shl     r8, 4
    mov     [r15 + r8 + 0x06800000 + 4],            edi
    mov     [r15 + r8 + 0x06800000 + 8],            esi
    mov     dword ptr [r15 + r8 + 0x06800000 + 12], 0
    # Load u16 META[fn] and META[arg]: lo=flags&3, hi=small_lbr
    movzx   ecx, word ptr [r10 + rdi * 2]
    movzx   edx, word ptr [r10 + rsi * 2]
    mov     r9d, ecx
    or      r9d, edx
    and     r9d, 3                              # merged flags
    shr     ecx, 8                              # fn.lbr
    shr     edx, 8                              # arg.lbr
    cmp     ecx, edx
    cmovb   ecx, edx                            # max_lbr
    cmp     ecx, 255
    jne     .Lp1m_app_lbr_ok
    push    rbx
    mov     rbx, [rip + g_expr_cold]
    movzx   ecx, byte ptr [r10 + rdi * 2 + 1]
    cmp     ecx, 255
    jne     .Lp1m_app_lbr1
    mov     rcx, rdi
    shl     rcx, 4
    mov     ecx, [rbx + rcx + 12]
.Lp1m_app_lbr1:
    movzx   edx, byte ptr [r10 + rsi * 2 + 1]
    cmp     edx, 255
    jne     .Lp1m_app_lbr2
    mov     rdx, rsi
    shl     rdx, 4
    mov     edx, [rbx + rdx + 12]
.Lp1m_app_lbr2:
    cmp     ecx, edx
    cmovb   ecx, edx
    mov     [rbx + r8 + 12], ecx
    pop     rbx
    mov     ecx, 255
.Lp1m_app_lbr_ok:
    shl     ecx, 8
    or      ecx, r9d                            # u16 (max_lbr << 8) | flags
    mov     [r10 + rax * 2], cx
    shl     ecx, 8
    or      ecx, 4                              # (max_lbr << 16) | (flags << 8) | EXPR_APP
    mov     [r15 + r8 + 0x06800000], ecx
    mov     [r15 + r14 * 4 + EXPR_MAP], eax
    add     r12, 16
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
    prefetcht0 [r12 + 256]
    mov     eax, [r12 + 4]                      # (binfo << 29) | name_idx
    mov     ecx, eax
    shr     ecx, 29                             # binfo
    and     eax, 0x1FFFFFFF                     # name_idx
    mov     edx, [r12 + 8]                      # type_idx
    mov     r8d, [r12 + 12]                     # body_idx
    mov     edi, [r15 + rax * 4 + NAME_MAP]     # name
    mov     esi, [r15 + rdx * 4 + EXPR_MAP]     # dom
    mov     edx, [r15 + r8 * 4 + EXPR_MAP]      # body
    # 1-stream SSE4.2 crc32q hash matching expr_mk_binder (Lab 5 Exp B)
    mov     eax, r10d
    shl     rax, 32
    or      rax, rdi                    # (tag << 32) | name
    mov     r9d, 0x9E3779B9
    crc32   r9, rax
    mov     eax, esi
    shl     rax, 32
    or      rax, rdx                    # (dom << 32) | body
    crc32   r9, rax
    crc32   r9d, ecx                    # binfo -> r9d = hash
    mov     eax, [rip + g_expr_cnt]
    cmp     eax, 46137340
    jae     .Lp1m_bind_oom
    lea     r11d, [eax + 1]
    mov     [rip + g_expr_cnt], r11d
    mov     r8, rax
    shl     r8, 4
    mov     [r15 + r8 + 0x06800000 + 4],  edi   # name
    mov     [r15 + r8 + 0x06800000 + 8],  esi   # dom
    mov     [r15 + r8 + 0x06800000 + 12], edx   # body
    # Write binfo (d) + hash to EXPR_COLD +0..+4
    mov     r11, [rip + g_expr_cold]
    mov     [r11 + r8],     ecx
    mov     [r11 + r8 + 4], r9d
    # Combine tag | (binfo << 10) into r10d for header dword
    shl     ecx, 10                             # binfo << (8 + 2)
    or      r10d, ecx
    # Record (hash, id) in NON_APP_LIST
    mov     r11, [rip + g_p1_aux_base]
    mov     ecx, [rip + g_p1_nonapp_cnt]
    cmp     ecx, 0x1000000
    jae     .Lp1m_bind_noapp
    mov     [r11 + rcx * 8 + 0x20000000],     r9d
    mov     [r11 + rcx * 8 + 0x20000000 + 4], eax
    inc     ecx
    mov     [rip + g_p1_nonapp_cnt], ecx
.Lp1m_bind_noapp:
    # Load u16 META[dom] and META[body]: lo=flags&3, hi=small_lbr
    movzx   ecx, word ptr [r11 + rsi * 2]       # dom meta
    movzx   edx, word ptr [r11 + rdx * 2]       # body meta
    mov     r9d, ecx
    or      r9d, edx
    and     r9d, 3                              # merged flags
    shr     ecx, 8                              # dom.lbr
    shr     edx, 8                              # body.lbr
    mov     edi, ecx
    cmp     edi, edx
    cmovb   edi, edx
    cmp     edi, 255
    je      .Lp1m_bind_lbr_cold
    test    edx, edx
    jz      .Lp1m_bind_lbr1
    dec     edx
.Lp1m_bind_lbr1:
    cmp     ecx, edx
    cmovb   ecx, edx                            # max_lbr
    jmp     .Lp1m_bind_lbr_ok
.Lp1m_bind_lbr_cold:
    push    rbx
    mov     rbx, [rip + g_expr_cold]
    cmp     ecx, 255
    jne     .Lp1m_blc_d
    mov     rcx, rsi
    shl     rcx, 4
    mov     ecx, [rbx + rcx + 12]
.Lp1m_blc_d:
    cmp     edx, 255
    jne     .Lp1m_blc_b
    mov     edx, [r15 + r8 + 0x06800000 + 12]   # body id
    shl     rdx, 4
    mov     edx, [rbx + rdx + 12]
.Lp1m_blc_b:
    test    edx, edx
    jz      .Lp1m_blc_dec
    dec     edx
.Lp1m_blc_dec:
    cmp     ecx, edx
    cmovb   ecx, edx
    mov     [rbx + r8 + 12], ecx
    pop     rbx
    cmp     ecx, 255
    jb      .Lp1m_bind_lbr_ok
    mov     ecx, 255
.Lp1m_bind_lbr_ok:
    shl     ecx, 8
    or      ecx, r9d                            # u16 (max_lbr << 8) | flags
    mov     [r11 + rax * 2], cx
    shl     ecx, 8
    or      ecx, r10d                           # (max_lbr << 16) | (flags << 8) | (binfo << 10) | tag
    mov     [r15 + r8 + 0x06800000], ecx
    mov     [r15 + r14 * 4 + EXPR_MAP], eax
    add     r12, 16
    jmp     .Lp1m_loop
.Lp1m_bind_oom:
    call    expr_mk_lam
    jmp     .Lp1r_err

.Lp1m_in_str:
    mov     ecx, [r12 + 4]                      # pre_idx
    mov     edi, [r15 + rcx * 4 + NAME_MAP]     # parent NameId
    cmp     edi, 256
    jb      .Lp1m_in_str_ht
    # Fast direct NAME_ARENA populate: lean4export Names are already unique, and all
    # built-in/JIT names have id < 256! Skips NAME_HT L3 misses & STR_POOL copies!
    mov     eax, [rip + g_name_cnt]
    cmp     eax, 4194302
    jae     .Lp1m_in_str_ht
    lea     edx, [eax + 1]
    mov     [rip + g_name_cnt], edx
    mov     ecx, eax
    shl     ecx, 4
    mov     dword ptr [r15 + rcx + 0x78000000],     1
    mov     [r15 + rcx + 0x78000000 + 4],           edi
    mov     dword ptr [r15 + rcx + 0x78000000 + 8], 0
    mov     dword ptr [r15 + rcx + 0x78000000 + 12], 0
    mov     [r15 + r14 * 4 + NAME_MAP], eax
    add     r12, 16
    jmp     .Lp1m_loop
.Lp1m_in_str_ht:
    mov     edi, [r12 + 8]                      # rel_off
    add     rdi, [rbp - 80]                     # str_ptr = chunk_base + rel_off
    mov     esi, [r12 + 12]                     # str_len
    call    str_intern
    mov     ecx, [r12 + 4]                      # pre_idx
    mov     edi, [r15 + rcx * 4 + NAME_MAP]
    mov     esi, eax
    call    name_mk_str
    mov     [r15 + r14 * 4 + NAME_MAP], eax
    add     r12, 16
    jmp     .Lp1m_loop

.Lp1m_in_num:
    mov     ecx, [r12 + 4]                      # pre_idx
    mov     edi, [r15 + rcx * 4 + NAME_MAP]     # parent NameId
    cmp     edi, 256
    jb      .Lp1m_in_num_ht
    mov     eax, [rip + g_name_cnt]
    cmp     eax, 4194302
    jae     .Lp1m_in_num_ht
    lea     edx, [eax + 1]
    mov     [rip + g_name_cnt], edx
    mov     ecx, eax
    shl     ecx, 4
    mov     edx, [r12 + 8]                      # num
    mov     dword ptr [r15 + rcx + 0x78000000],     2
    mov     [r15 + rcx + 0x78000000 + 4],           edi
    mov     [r15 + rcx + 0x78000000 + 8],           edx
    mov     dword ptr [r15 + rcx + 0x78000000 + 12], 0
    mov     [r15 + r14 * 4 + NAME_MAP], eax
    add     r12, 16
    jmp     .Lp1m_loop
.Lp1m_in_num_ht:
    mov     esi, [r12 + 8]                      # num
    call    name_mk_num
    mov     [r15 + r14 * 4 + NAME_MAP], eax
    add     r12, 16
    jmp     .Lp1m_loop

.Lp1m_const0:
    # Inline direct-arena Const(name, []) insert (zero call overhead!)
    mov     ecx, [r12 + 4]                      # name_idx
    mov     edi, [r15 + rcx * 4 + NAME_MAP]     # name
    imul    esi, edi, 0x85EBCA6B
    xor     esi, 0x44444444
    mov     r9d, 0x9E3779B9
    crc32   r9d, esi
    mov     ecx, r9d
    ror     ecx, 16
    crc32   r9d, ecx                            # r9d = mix32(name*P1 ^ 0x44444444)
    mov     eax, [rip + g_expr_cnt]
    cmp     eax, 46137340
    jae     .Lp1m_c0_oom
    lea     edx, [eax + 1]
    mov     [rip + g_expr_cnt], edx
    mov     r8, rax
    shl     r8, 4
    mov     dword ptr [r15 + r8 + 0x06800000],      3
    mov     [r15 + r8 + 0x06800000 + 4],            edi
    mov     qword ptr [r15 + r8 + 0x06800000 + 8],  0
    mov     r11, [rip + g_expr_cold]
    mov     dword ptr [r11 + r8], 0
    mov     [r11 + r8 + 4], r9d
    mov     r10, [rip + g_p1_aux_base]
    mov     ecx, [rip + g_p1_nonapp_cnt]
    cmp     ecx, 0x1000000
    jae     .Lp1m_c0_noapp
    mov     [r10 + rcx * 8 + 0x20000000],     r9d
    mov     [r10 + rcx * 8 + 0x20000000 + 4], eax
    inc     ecx
    mov     [rip + g_p1_nonapp_cnt], ecx
.Lp1m_c0_noapp:
    # u16 META[eax] is already 0 from anonymous mmap!
    mov     [r15 + r14 * 4 + EXPR_MAP], eax
    add     r12, 16
    jmp     .Lp1m_loop
.Lp1m_c0_oom:
    xor     esi, esi
    xor     edx, edx
    call    expr_mk_const
    jmp     .Lp1r_err

.Lp1m_const1:
    mov     edi, 1
    call    aux_alloc
    mov     esi, eax                            # us_off
    mov     ecx, [r12 + 8]                      # us0_idx
    mov     edx, [r15 + rcx * 4 + LEVEL_MAP]
    mov     [r15 + rsi], edx
    mov     ecx, [r12 + 4]                      # name_idx
    mov     edi, [r15 + rcx * 4 + NAME_MAP]
    mov     edx, 1
    call    expr_mk_const
    mov     [r15 + r14 * 4 + EXPR_MAP], eax
    add     r12, 16
    jmp     .Lp1m_loop

.Lp1m_const2:
    mov     edi, 2
    call    aux_alloc
    mov     esi, eax                            # us_off
    mov     ecx, [r12 + 8]                      # us0_idx
    mov     edx, [r15 + rcx * 4 + LEVEL_MAP]
    mov     [r15 + rsi], edx
    mov     ecx, [r12 + 12]                     # us1_idx
    mov     edx, [r15 + rcx * 4 + LEVEL_MAP]
    mov     [r15 + rsi + 4], edx
    mov     ecx, [r12 + 4]                      # name_idx
    mov     edi, [r15 + rcx * 4 + NAME_MAP]
    mov     edx, 2
    call    expr_mk_const
    mov     [r15 + r14 * 4 + EXPR_MAP], eax
    add     r12, 16
    jmp     .Lp1m_loop

.Lp1m_bvar:
    mov     edi, [r12 + 4]
    call    expr_mk_bvar
    mov     [r15 + r14 * 4 + EXPR_MAP], eax
    add     r12, 16
    jmp     .Lp1m_loop

.Lp1m_sort:
    mov     ecx, [r12 + 4]
    mov     edi, [r15 + rcx * 4 + LEVEL_MAP]
    call    expr_mk_sort
    mov     [r15 + r14 * 4 + EXPR_MAP], eax
    add     r12, 16
    jmp     .Lp1m_loop

.Lp1m_il_succ:
    mov     ecx, [r12 + 4]
    mov     edi, [r15 + rcx * 4 + LEVEL_MAP]
    call    level_mk_succ
    mov     [r15 + r14 * 4 + LEVEL_MAP], eax
    add     r12, 16
    jmp     .Lp1m_loop

.Lp1m_il_param:
    mov     ecx, [r12 + 4]
    mov     edi, [r15 + rcx * 4 + NAME_MAP]
    call    level_mk_param
    mov     [r15 + r14 * 4 + LEVEL_MAP], eax
    add     r12, 16
    jmp     .Lp1m_loop

.Lp1m_thm01:
    # r14d = name_idx, w1 = type_idx, w2 = val_idx, w3 = lp0_idx (0xFFFFFFFF if 0)
    mov     eax, [r12 + 12]
    cmp     eax, 0xFFFFFFFF
    je      .Lp1m_thm_lp0
    mov     edi, 1
    call    aux_alloc
    mov     esi, eax                            # lp_off
    mov     ecx, [r12 + 12]
    mov     edx, [r15 + rcx * 4 + NAME_MAP]
    mov     [r15 + rsi], edx
    mov     edx, 1                              # lp_len = 1
    jmp     .Lp1m_thm_call
.Lp1m_thm_lp0:
    xor     esi, esi
    xor     edx, edx
.Lp1m_thm_call:
    mov     edi, [r15 + r14 * 4 + NAME_MAP]     # name
    mov     eax, [r12 + 4]
    mov     ecx, [r15 + rax * 4 + EXPR_MAP]     # type
    mov     eax, [r12 + 8]
    mov     r8d, [r15 + rax * 4 + EXPR_MAP]     # val
    call    par_register_thm
    test    eax, eax
    jz      .Lp1r_err
    add     r12, 16
    jmp     .Lp1m_loop

.Lp1m_def01:
    # r14d = name_idx, w1 = type_idx, w2 = val_idx, w3 = (lp0_plus1 << 16) | hints
    mov     eax, [r12 + 12]
    shr     eax, 16                             # lp0_plus1
    test    eax, eax
    jz      .Lp1m_def_lp0
    mov     edi, 1
    call    aux_alloc
    mov     esi, eax                            # lp_off
    mov     ecx, [r12 + 12]
    shr     ecx, 16
    dec     ecx                                 # lp0_idx
    mov     edx, [r15 + rcx * 4 + NAME_MAP]
    mov     [r15 + rsi], edx
    mov     edx, 1                              # lp_len = 1
    jmp     .Lp1m_def_call
.Lp1m_def_lp0:
    xor     esi, esi
    xor     edx, edx
.Lp1m_def_call:
    mov     edi, [r15 + r14 * 4 + NAME_MAP]     # name
    mov     eax, [r12 + 4]
    mov     ecx, [r15 + rax * 4 + EXPR_MAP]     # type
    mov     eax, [r12 + 8]
    mov     r8d, [r15 + rax * 4 + EXPR_MAP]     # val
    movzx   r9d, word ptr [r12 + 12]            # hints
    call    par_register_def
    test    eax, eax
    jz      .Lp1r_err
    add     r12, 16
    jmp     .Lp1m_loop

.Lp1m_fallback:
    mov     edi, [r12 + 8]                      # rel_off
    add     rdi, [rbp - 80]                     # line_ptr = chunk_base + rel_off
    mov     esi, [r12 + 4]                      # line_len
    call    ndj_process_line
    test    eax, eax
    jz      .Lp1r_err
    add     r12, 16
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
    mov     rdi, [rip + g_p1_aux_base]
    test    rdi, rdi
    jz      .Lp1r_no_aux_unmap
    mov     qword ptr [rip + g_p1_aux_base], 0
    mov     eax, 11                             # SYS_MUNMAP
    mov     esi, 0x2A000000
    syscall
.Lp1r_no_aux_unmap:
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

    # Compute non_app_cnt = actual_cnt - g_p1_app_cnt (compact 4-8x smaller global EXPR_HT!)
    mov     ecx, eax
    cmp     ecx, 0x04000000
    jb      .Lp1ht_ac_ok
    sub     ecx, (0x04000000 - 23068670)
.Lp1ht_ac_ok:
    mov     edx, [rip + g_p1_app_cnt]
    cmp     ecx, edx
    ja      .Lp1ht_na_sub
    mov     ecx, 1
    jmp     .Lp1ht_na_ok
.Lp1ht_na_sub:
    sub     ecx, edx
.Lp1ht_na_ok:
    # Choose mask in [0x3FFFF .. 0x3FFFFFF] with <= 50% load factor (short probes + low fp misses!)
    mov     edx, 0x3FFFF
.Lp1ht_m_lp:
    cmp     edx, 0x3FFFFFF
    jae     .Lp1ht_m_done
    mov     r8d, edx
    shr     r8d, 1                              # mask >> 1 (50% capacity)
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
    # Fast path: iterate compact 8B NON_APP_LIST (~48 MiB) instead of 1+ GiB EXPR_ARENA!
    mov     rax, [rip + g_p1_aux_base]
    test    rax, rax
    jz      .Lp1ht_wscan_arena
    mov     edx, [rip + g_p1_nonapp_cnt]
    cmp     edx, 0x1000000
    jae     .Lp1ht_wscan_arena
    lea     r13, [rax + 0x20000000]             # list ptr
    lea     rax, [r13 + rdx * 8]                # list end
    push    rax                                 # [rsp+0] = list_end, batch at [rsp+8..135]
.Lp1ht_wlist_lp:
    cmp     r13, [rsp]
    jae     .Lp1ht_wlist_fin
    mov     r8d, [r13]                          # h
    mov     edx, [r13 + 4]                      # id
    add     r13, 8
    mov     r9d, r8d
    and     r9d, r12d                           # slot = h & mask
    cmp     r9d, 0x3FFFFFF
    jne     .Lp1ht_ls0
    xor     r9d, r9d
.Lp1ht_ls0:
    mov     eax, r9d
    shr     eax, cl
    cmp     eax, ebx
    jne     .Lp1ht_wlist_lp
    prefetcht0 [r15 + r9 * 4 + 0x44000000]
    mov     r10d, r8d
    and     r10d, 0xFC000000
    or      r10d, edx
    mov     rax, rdi
    shl     rax, 4
    mov     [rsp + 8 + rax],      r9d
    mov     [rsp + 8 + rax + 4],  r10d
    mov     [rsp + 8 + rax + 8],  r8d
    mov     [rsp + 8 + rax + 12], edx
    inc     edi
    cmp     edi, 8
    jb      .Lp1ht_wlist_lp
    xor     eax, eax
.Lp1ht_lfl_lp:
    mov     r9d,  [rsp + 8 + rax]
    mov     r10d, [rsp + 8 + rax + 4]
.Lp1ht_lprobe:
    cmp     dword ptr [r15 + r9 * 4 + 0x44000000], 0
    je      .Lp1ht_lput
    inc     r9d
    cmp     r9d, r14d
    jb      .Lp1ht_lprobe
    cmp     r11d, 8192
    jae     .Lp1ht_lfl_next
    mov     r8d, [rsp + 8 + rax + 8]
    mov     r9d, [rsp + 8 + rax + 12]
    mov     [rsi + r11 * 8], r8d
    mov     [rsi + r11 * 8 + 4], r9d
    inc     r11d
    jmp     .Lp1ht_lfl_next
.Lp1ht_lput:
    mov     [r15 + r9 * 4 + 0x44000000], r10d
.Lp1ht_lfl_next:
    add     eax, 16
    cmp     eax, 128
    jb      .Lp1ht_lfl_lp
    xor     edi, edi
    jmp     .Lp1ht_wlist_lp
.Lp1ht_wlist_fin:
    add     rsp, 8                              # pop list_end; batch now at [rsp..rsp+127]
    jmp     .Lp1ht_wflush_final

.Lp1ht_wscan_arena:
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
    shl     rax, 4
    cmp     byte ptr [r15 + rax + 0x06800000], 4    # skip EXPR_APP (~85% of nodes!)
    je      .Lp1ht_wnext
    mov     r8, [rip + g_expr_cold]
    mov     r8d, [r8 + rax + 4]                     # h in Cold +4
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
    and     r10d, 0xFC000000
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
    and     r10d, 0xFC000000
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
