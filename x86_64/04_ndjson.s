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
k_regular:          .ascii "regular"
k_abbrev:           .ascii "abbrev"
k_default:          .ascii "default"
k_implicit:         .ascii "implicit"
k_strictImplicit:   .ascii "strictImplicit"
k_instImplicit:     .ascii "instImplicit"
k_lift:             .ascii "lift"
k_ind:              .ascii "ind"

.align 16
.Lc_ndj_quote:      .fill 16, 1, 0x22
.Lc_ndj_bslash:     .fill 16, 1, 0x5C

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
# H4C Gold 4-digit SWAR decimal parser (zero XMM-to-GPR crossings!)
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
    lea     rax, [rsi + 4]
    cmp     rax, rcx
    ja      .Ljpu_short
    mov     eax, [rsi]
    mov     edx, eax
    sub     edx, 0x30303030
    mov     r8d, 0x39393939
    sub     r8d, eax
    or      r8d, edx
    test    r8d, 0x80808080
    jnz     .Ljpu_short
    # 4 digits in parallel!
    and     eax, 0x0F0F0F0F
    mov     edx, eax
    and     edx, 0x00FF00FF             # [d0, d2]
    shr     eax, 8
    and     eax, 0x00FF00FF             # [d1, d3]
    imul    edx, edx, 10
    add     eax, edx                    # [d0*10+d1, d2*10+d3]
    movzx   edx, ax
    shr     eax, 16
    imul    edx, edx, 100
    add     rax, rdx                    # 4-digit value
    add     rsi, 4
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
    cmp     rsi, rcx
    jae     .Ljpu_done
    movzx   edx, byte ptr [rsi]
    sub     edx, '0'
    cmp     edx, 9
    ja      .Ljpu_done
    mov     eax, edx
    inc     rsi
    cmp     rsi, rcx
    jae     .Ljpu_done
    movzx   edx, byte ptr [rsi]
    sub     edx, '0'
    cmp     edx, 9
    ja      .Ljpu_done
    lea     eax, [eax + eax * 4]
    lea     eax, [edx + eax * 2]
    inc     rsi
    cmp     rsi, rcx
    jae     .Ljpu_done
    movzx   edx, byte ptr [rsi]
    sub     edx, '0'
    cmp     edx, 9
    ja      .Ljpu_done
    lea     eax, [eax + eax * 4]
    lea     eax, [edx + eax * 2]
    inc     rsi
.Ljpu_done:
    mov     [rip + g_jp], rsi
    ret
.Ljpu_zero:
    xor     eax, eax
    ret

# fast_parse_u32: r12 = ptr (in/out), r13 = end -> eax = u32, CF=1 if no digit
# Pure-GPR 4-digit SWAR decimal parser with zero g_jp memory traffic.
.align 16
fast_parse_u32:
    lea     rax, [r12 + 4]
    cmp     rax, r13
    ja      .Lfpu_short
    mov     eax, [r12]
    mov     ecx, eax
    sub     ecx, 0x30303030
    mov     edx, 0x39393939
    sub     edx, eax
    or      edx, ecx
    test    edx, 0x80808080
    jnz     .Lfpu_short
    and     eax, 0x0F0F0F0F
    mov     ecx, eax
    and     ecx, 0x00FF00FF
    shr     eax, 8
    and     eax, 0x00FF00FF
    imul    ecx, ecx, 10
    add     eax, ecx
    movzx   ecx, ax
    shr     eax, 16
    imul    ecx, ecx, 100
    add     eax, ecx
    add     r12, 4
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
    cmp     r12, r13
    jae     .Lfpu_ok
    movzx   ecx, byte ptr [r12]
    sub     ecx, '0'
    cmp     ecx, 9
    ja      .Lfpu_ok
    lea     eax, [eax + eax * 4]
    lea     eax, [ecx + eax * 2]
    inc     r12
    cmp     r12, r13
    jae     .Lfpu_ok
    movzx   ecx, byte ptr [r12]
    sub     ecx, '0'
    cmp     ecx, 9
    ja      .Lfpu_ok
    lea     eax, [eax + eax * 4]
    lea     eax, [ecx + eax * 2]
    inc     r12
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
    call    j_parse_str_to_scratch
    mov     edx, eax
    mov     dil, ':'
    push    rdx
    call    j_expect
    pop     rdx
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
    call    j_parse_str_to_scratch
    mov     edx, eax
    mov     dil, ':'
    push    rdx
    call    j_expect
    pop     rdx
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
    call    j_parse_str_to_scratch
    mov     edx, eax
    mov     dil, ':'
    push    rdx
    call    j_expect
    pop     rdx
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
    call    j_parse_str_to_scratch
    mov     edx, eax
    mov     dil, ':'
    push    rdx
    call    j_expect
    pop     rdx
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
    call    j_parse_str_to_scratch
    mov     edx, eax
    mov     dil, ':'
    push    rdx
    call    j_expect
    pop     rdx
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
    call    j_parse_str_to_scratch
    mov     edx, eax
    mov     dil, ':'
    push    rdx
    call    j_expect
    pop     rdx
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
    call    j_parse_str_to_scratch
    mov     edx, eax
    mov     dil, ':'
    push    rdx
    call    j_expect
    pop     rdx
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
    call    j_parse_str_to_scratch
    mov     edx, eax
    mov     dil, ':'
    push    rdx
    call    j_expect
    pop     rdx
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
    call    j_parse_str_to_scratch
    mov     edx, eax
    mov     dil, ':'
    push    rdx
    call    j_expect
    pop     rdx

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
    call    j_parse_str_to_scratch
    mov     edx, eax
    mov     dil, ':'
    push    rdx
    call    j_expect
    pop     rdx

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
    call    j_parse_str_to_scratch
    mov     edx, eax
    mov     dil, ':'
    push    rdx
    call    j_expect
    pop     rdx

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
    call    j_parse_str_to_scratch
    mov     edx, eax
    mov     dil, ':'
    push    rdx
    call    j_expect
    pop     rdx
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
    call    j_parse_str_to_scratch
    mov     edx, eax
    mov     dil, ':'
    push    rdx
    call    j_expect
    pop     rdx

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
    call    j_parse_str_to_scratch
    mov     edx, eax
    mov     dil, ':'
    push    rdx
    call    j_expect
    pop     rdx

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
    mov     edi, IND_TYPES_BUF
    mov     esi, r12d
    mov     edx, IND_CTORS_BUF
    mov     ecx, r13d
    mov     r8d, IND_RECS_BUF
    mov     r9d, r14d
    call    add_inductive_group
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
