.intel_syntax noprefix

# =============================================================================
# gold_lab3.s — Wave 15 Track 5: Opportunity Lab Round 3
# Multi-Threaded Phase 1 NDJSON Chunk Parsing & Lock-Free Arena/HT Merge
#
# Baseline x86_64 + SSE2 (100% portable, Ivy Bridge Xeon E3-1245 V2 safe,
# zero libc, PIC-safe for shared library loading via ctypes):
#
#   Timing:
#     lab3_now_ns() -> rax (CLOCK_MONOTONIC nanoseconds)
#
#   Experiment A — Parallel Chunked NDJSON Pre-Parser:
#     lab3_parse_chunk_scalar(rdi = ChunkCtx*) -> rax (records emitted)
#     lab3_parse_chunk_sse2(rdi = ChunkCtx*)   -> rax (records emitted)
#
#   Experiment A — Arena & Hash-Table Merge Benchmarks:
#     lab3_merge_serial_direct(rdi = MergeCtx*) -> rax (checksum)
#     lab3_merge_serial_ht(rdi = MergeCtx*)     -> rax (checksum)
#     lab3_merge_ht_shard(rdi = ShardCtx*)      -> rax (inserted count)
# =============================================================================

.equ REC_FALLBACK,      0
.equ REC_APP,           1
.equ REC_LAM,           2
.equ REC_FORALL,        3
.equ REC_IN_STR,        4
.equ REC_CONST_EMPTY,   5
.equ REC_BVAR,          6
.equ REC_SORT,          7
.equ REC_IL_SUCC,       8
.equ REC_IL_PARAM,      9

.equ EXPR_BVAR,         0
.equ EXPR_SORT,         2
.equ EXPR_CONST,        3
.equ EXPR_APP,          4
.equ EXPR_LAM,          5
.equ EXPR_FORALL,       6

# ChunkRec layout (32 bytes, 2 per cache line):
#   +0:  u8  tag
#   +1:  u8  flags       (binderInfo for lam/forall)
#   +2:  u16 aux_len     (str_len for in.str, or line_len for fallback)
#   +4:  u32 id          (ie / in / il ID)
#   +8:  u32 a           (fn / name / pre / bvar / sort / succ / param)
#   +12: u32 b           (arg / type)
#   +16: u32 c           (body)
#   +20: u32 d           (reserved / 0)
#   +24: u64 raw_off     (file offset of string bytes or fallback line)

# ChunkCtx layout (80 bytes):
#   +0:  uint8_t  *buf_base    (start of full mmap'd file)
#   +8:  uint64_t  start_off   (chunk start byte offset, newline-aligned)
#   +16: uint64_t  end_off     (chunk end byte offset, newline-aligned)
#   +24: ChunkRec *out_recs    (output record array)
#   +32: uint64_t  out_cap     (max records)
#   +40: uint64_t  n_recs      (out: total records emitted)
#   +48: uint64_t  n_fast      (out: fast-path typed records)
#   +56: uint64_t  n_fallback  (out: fallback/decl records)
#   +64: uint64_t  u32_sum     (out: verification checksum of parsed fields)
#   +72: uint64_t  str_bytes   (out: total fast-path in.str string bytes)

.section .text

# =============================================================================
# lab3_now_ns() -> rax (CLOCK_MONOTONIC nanoseconds)
# =============================================================================
.globl lab3_now_ns
.type  lab3_now_ns, @function
.align 16
lab3_now_ns:
    sub     rsp, 24
    mov     eax, 228                    # __NR_clock_gettime
    mov     edi, 1                      # CLOCK_MONOTONIC
    mov     rsi, rsp
    syscall
    mov     rax, [rsp]
    imul    rax, rax, 1000000000
    add     rax, [rsp + 8]
    add     rsp, 24
    ret
.size lab3_now_ns, . - lab3_now_ns

# =============================================================================
# Helper macro: parse unsigned decimal u32 from [rsi] into eax, advance rsi.
# Clobbers: eax, ecx. Jumps to \fail if first byte is not '0'..'9' or rsi>=r12.
# =============================================================================
.macro PARSE_U32 fail
    cmp     rsi, r12
    jae     \fail
    movzx   eax, byte ptr [rsi]
    sub     eax, '0'
    cmp     eax, 9
    ja      \fail
    inc     rsi
91:
    cmp     rsi, r12
    jae     92f
    movzx   ecx, byte ptr [rsi]
    sub     ecx, '0'
    cmp     ecx, 9
    ja      92f
    lea     eax, [rax + rax * 4]
    lea     eax, [rcx + rax * 2]
    inc     rsi
    jmp     91b
92:
.endm

# =============================================================================
# Helper macro: parse binderInfo string after '"binderInfo":"' into r10d.
# Advances rsi past closing '"'. Jumps to \fail on mismatch.
# =============================================================================
.macro PARSE_BI fail
    lea     rax, [rsi + 15]
    cmp     rax, r12
    ja      \fail
    movzx   eax, byte ptr [rsi]
    cmp     al, 'd'
    jne     93f
    # "default" (7 bytes + closing ")
    cmp     dword ptr [rsi], 0x61666564     # "defa"
    jne     \fail
    cmp     dword ptr [rsi + 4], 0x22746C75 # "ult\""
    jne     \fail
    xor     r10d, r10d
    add     rsi, 8
    jmp     96f
93:
    cmp     al, 'i'
    jne     95f
    cmp     byte ptr [rsi + 1], 'm'
    jne     94f
    # "implicit" (8 bytes + closing ")
    mov     rax, 0x746963696C706D69         # "implicit"
    cmp     [rsi], rax
    jne     \fail
    cmp     byte ptr [rsi + 8], '"'
    jne     \fail
    mov     r10d, 1
    add     rsi, 9
    jmp     96f
94:
    # "instImplicit" (12 bytes + closing ")
    mov     rax, 0x6C706D4974736E69         # "instImpl"
    cmp     [rsi], rax
    jne     \fail
    cmp     dword ptr [rsi + 8], 0x74696369 # "icit"
    jne     \fail
    cmp     byte ptr [rsi + 12], '"'
    jne     \fail
    mov     r10d, 3
    add     rsi, 13
    jmp     96f
95:
    # "strictImplicit" (14 bytes + closing ")
    mov     rax, 0x6D49746369727473         # "strictIm"
    cmp     [rsi], rax
    jne     \fail
    cmp     dword ptr [rsi + 8], 0x63696C70 # "plic"
    jne     \fail
    cmp     word ptr [rsi + 12], 0x7469     # "it"
    jne     \fail
    cmp     byte ptr [rsi + 14], '"'
    jne     \fail
    mov     r10d, 2
    add     rsi, 15
96:
.endm

# =============================================================================
# lab3_parse_chunk_scalar(rdi = ChunkCtx*) -> rax (n_recs)
# Scalar byte-by-byte baseline producing identical ChunkRec[] to SSE2 version.
# =============================================================================
.globl lab3_parse_chunk_scalar
.type  lab3_parse_chunk_scalar, @function
.align 16
lab3_parse_chunk_scalar:
    push    rbp
    push    rbx
    push    r12
    push    r13
    push    r14
    push    r15
    sub     rsp, 56
    # [rsp+0]  = ctx
    # [rsp+8]  = buf_base
    # [rsp+16] = out_end
    # [rsp+24] = n_fast
    # [rsp+32] = n_fallback
    # [rsp+40] = u32_sum
    # [rsp+48] = str_bytes
    mov     [rsp + 0], rdi
    mov     r8,  [rdi + 0]              # r8  = buf_base
    mov     [rsp + 8], r8
    mov     rsi, [rdi + 8]
    add     rsi, r8                     # rsi = cur ptr
    mov     r12, [rdi + 16]
    add     r12, r8                     # r12 = end ptr
    mov     rdi, [rdi + 24]             # rdi = out_recs cur ptr
    mov     rax, [rsp + 0]
    mov     rcx, [rax + 32]             # out_cap
    shl     rcx, 5
    add     rcx, rdi
    mov     [rsp + 16], rcx             # out_end
    mov     qword ptr [rsp + 24], 0
    mov     qword ptr [rsp + 32], 0
    mov     qword ptr [rsp + 40], 0
    mov     qword ptr [rsp + 48], 0
    xor     r15, r15                    # r15 = n_recs

.align 16
.Lsc_line:
    cmp     rsi, r12
    jae     .Lsc_done
    cmp     rdi, [rsp + 16]
    jae     .Lsc_done

    mov     rbx, rsi                    # rbx = line_start
    # Find '\n' with scalar byte-by-byte loop
    mov     r13, rsi
.Lsc_find_nl:
    cmp     r13, r12
    jae     .Lsc_nl_found
    cmp     byte ptr [r13], 10
    je      .Lsc_nl_found
    inc     r13
    jmp     .Lsc_find_nl
.Lsc_nl_found:
    # r13 = line_end (points to '\n' or r12)
    mov     r14, r13
    sub     r14, rbx                    # r14 = line_len
    cmp     r14, 10
    jb      .Lsc_fallback

    # Dispatch by byte[2]
    cmp     byte ptr [rbx], '{'
    jne     .Lsc_fallback
    cmp     byte ptr [rbx + 1], '"'
    jne     .Lsc_fallback
    movzx   eax, byte ptr [rbx + 2]

    cmp     al, 'a'
    je      .Lsc_try_app
    cmp     al, 'i'
    je      .Lsc_try_i
    cmp     al, 'f'
    je      .Lsc_try_forall
    cmp     al, 'c'
    je      .Lsc_try_const
    cmp     al, 'b'
    je      .Lsc_try_bvar
    jmp     .Lsc_fallback

.Lsc_try_app:
    # {"app":{"arg":<B>,"fn":<A>},"ie":<ID>}
    cmp     r14, 28
    jb      .Lsc_fallback
    mov     rax, 0x7B3A22707061227B     # {"app":{
    cmp     [rbx], rax
    jne     .Lsc_fallback
    cmp     dword ptr [rbx + 8], 0x67726122  # "arg
    jne     .Lsc_fallback
    cmp     word ptr [rbx + 12], 0x3A22      # ":
    jne     .Lsc_fallback
    lea     rsi, [rbx + 14]
    PARSE_U32 .Lsc_fallback
    mov     r9d, eax                    # r9d = arg (b)
    lea     rax, [rsi + 6]
    cmp     rax, r13
    jae     .Lsc_fallback
    cmp     dword ptr [rsi], 0x6E66222C # ,"fn
    jne     .Lsc_fallback
    cmp     word ptr [rsi + 4], 0x3A22  # ":
    jne     .Lsc_fallback
    add     rsi, 6
    PARSE_U32 .Lsc_fallback
    mov     r8d, eax                    # r8d = fn (a)
    lea     rax, [rsi + 7]
    cmp     rax, r13
    jae     .Lsc_fallback
    cmp     dword ptr [rsi], 0x69222C7D # },"i
    jne     .Lsc_fallback
    cmp     word ptr [rsi + 4], 0x2265  # e"
    jne     .Lsc_fallback
    cmp     byte ptr [rsi + 6], ':'
    jne     .Lsc_fallback
    add     rsi, 7
    PARSE_U32 .Lsc_fallback
    mov     ebp, eax                    # ebp = ie (id)
    cmp     rsi, r13
    jae     .Lsc_fallback
    cmp     byte ptr [rsi], '}'
    jne     .Lsc_fallback
    inc     rsi
    cmp     rsi, r13
    jne     .Lsc_fallback

    mov     byte ptr [rdi + 0], REC_APP
    mov     byte ptr [rdi + 1], 0
    mov     word ptr [rdi + 2], 0
    mov     dword ptr [rdi + 4], ebp
    mov     dword ptr [rdi + 8], r8d
    mov     dword ptr [rdi + 12], r9d
    mov     dword ptr [rdi + 16], 0
    mov     dword ptr [rdi + 20], 0
    mov     qword ptr [rdi + 24], 0
    mov     eax, ebp
    add     eax, r8d
    add     eax, r9d
    add     [rsp + 40], rax
    inc     qword ptr [rsp + 24]
    jmp     .Lsc_next

.Lsc_try_i:
    movzx   eax, byte ptr [rbx + 3]
    cmp     al, 'e'
    je      .Lsc_try_ie
    cmp     al, 'n'
    je      .Lsc_try_in
    cmp     al, 'l'
    je      .Lsc_try_il
    jmp     .Lsc_fallback

.Lsc_try_ie:
    cmp     word ptr [rbx + 4], 0x3A22  # ":
    jne     .Lsc_fallback
    lea     rsi, [rbx + 6]
    PARSE_U32 .Lsc_fallback
    mov     ebp, eax                    # ebp = ie (id)
    lea     rax, [rsi + 8]
    cmp     rax, r13
    jae     .Lsc_fallback
    mov     rax, 0x7B3A226D616C222C     # ,"lam":{
    cmp     [rsi], rax
    je      .Lsc_ie_lam
    mov     rax, 0x3A2274726F73222C     # ,"sort":
    cmp     [rsi], rax
    jne     .Lsc_fallback
    # REC_SORT
    add     rsi, 8
    PARSE_U32 .Lsc_fallback
    mov     r8d, eax
    cmp     rsi, r13
    jae     .Lsc_fallback
    cmp     byte ptr [rsi], '}'
    jne     .Lsc_fallback
    inc     rsi
    cmp     rsi, r13
    jne     .Lsc_fallback
    mov     byte ptr [rdi + 0], REC_SORT
    mov     byte ptr [rdi + 1], 0
    mov     word ptr [rdi + 2], 0
    mov     dword ptr [rdi + 4], ebp
    mov     dword ptr [rdi + 8], r8d
    mov     dword ptr [rdi + 12], 0
    mov     dword ptr [rdi + 16], 0
    mov     dword ptr [rdi + 20], 0
    mov     qword ptr [rdi + 24], 0
    mov     eax, ebp
    add     eax, r8d
    add     [rsp + 40], rax
    inc     qword ptr [rsp + 24]
    jmp     .Lsc_next

.Lsc_ie_lam:
    # ,"lam":{"binderInfo":"<bi>","body":<C>,"name":<A>,"type":<B>}}
    lea     rax, [rsi + 22]
    cmp     rax, r13
    jae     .Lsc_fallback
    mov     rax, 0x497265646E696222     # "binderI
    cmp     [rsi + 8], rax
    jne     .Lsc_fallback
    cmp     dword ptr [rsi + 16], 0x226F666E # nfo"
    jne     .Lsc_fallback
    cmp     word ptr [rsi + 20], 0x223A      # :"
    jne     .Lsc_fallback
    add     rsi, 22
    PARSE_BI .Lsc_fallback              # r10d = bi
    lea     rax, [rsi + 8]
    cmp     rax, r13
    jae     .Lsc_fallback
    mov     rax, 0x3A2279646F62222C     # ,"body":
    cmp     [rsi], rax
    jne     .Lsc_fallback
    add     rsi, 8
    PARSE_U32 .Lsc_fallback
    mov     r11d, eax                   # r11d = body (c)
    lea     rax, [rsi + 8]
    cmp     rax, r13
    jae     .Lsc_fallback
    mov     rax, 0x3A22656D616E222C     # ,"name":
    cmp     [rsi], rax
    jne     .Lsc_fallback
    add     rsi, 8
    PARSE_U32 .Lsc_fallback
    mov     r8d, eax                    # r8d = name (a)
    lea     rax, [rsi + 8]
    cmp     rax, r13
    jae     .Lsc_fallback
    mov     rax, 0x3A2265707974222C     # ,"type":
    cmp     [rsi], rax
    jne     .Lsc_fallback
    add     rsi, 8
    PARSE_U32 .Lsc_fallback
    mov     r9d, eax                    # r9d = type (b)
    lea     rax, [rsi + 2]
    cmp     rax, r13
    jne     .Lsc_fallback
    cmp     word ptr [rsi], 0x7D7D      # }}
    jne     .Lsc_fallback

    mov     byte ptr [rdi + 0], REC_LAM
    mov     byte ptr [rdi + 1], r10b
    mov     word ptr [rdi + 2], 0
    mov     dword ptr [rdi + 4], ebp
    mov     dword ptr [rdi + 8], r8d
    mov     dword ptr [rdi + 12], r9d
    mov     dword ptr [rdi + 16], r11d
    mov     dword ptr [rdi + 20], 0
    mov     qword ptr [rdi + 24], 0
    mov     eax, ebp
    add     eax, r8d
    add     eax, r9d
    add     eax, r11d
    add     eax, r10d
    add     [rsp + 40], rax
    inc     qword ptr [rsp + 24]
    jmp     .Lsc_next

.Lsc_try_forall:
    # {"forallE":{"binderInfo":"<bi>","body":<C>,"name":<A>,"type":<B>},"ie":<ID>}
    cmp     r14, 52
    jb      .Lsc_fallback
    mov     rax, 0x6C6C61726F66227B     # {"forall
    cmp     [rbx], rax
    jne     .Lsc_fallback
    mov     rax, 0x6E6962227B3A2245     # E":{"bin
    cmp     [rbx + 8], rax
    jne     .Lsc_fallback
    mov     rax, 0x226F666E49726564     # derInfo"
    cmp     [rbx + 16], rax
    jne     .Lsc_fallback
    cmp     word ptr [rbx + 24], 0x223A # :"
    jne     .Lsc_fallback
    lea     rsi, [rbx + 26]
    PARSE_BI .Lsc_fallback              # r10d = bi
    lea     rax, [rsi + 8]
    cmp     rax, r13
    jae     .Lsc_fallback
    mov     rax, 0x3A2279646F62222C     # ,"body":
    cmp     [rsi], rax
    jne     .Lsc_fallback
    add     rsi, 8
    PARSE_U32 .Lsc_fallback
    mov     r11d, eax                   # r11d = body (c)
    lea     rax, [rsi + 8]
    cmp     rax, r13
    jae     .Lsc_fallback
    mov     rax, 0x3A22656D616E222C     # ,"name":
    cmp     [rsi], rax
    jne     .Lsc_fallback
    add     rsi, 8
    PARSE_U32 .Lsc_fallback
    mov     r8d, eax                    # r8d = name (a)
    lea     rax, [rsi + 8]
    cmp     rax, r13
    jae     .Lsc_fallback
    mov     rax, 0x3A2265707974222C     # ,"type":
    cmp     [rsi], rax
    jne     .Lsc_fallback
    add     rsi, 8
    PARSE_U32 .Lsc_fallback
    mov     r9d, eax                    # r9d = type (b)
    lea     rax, [rsi + 7]
    cmp     rax, r13
    jae     .Lsc_fallback
    cmp     dword ptr [rsi], 0x69222C7D # },"i
    jne     .Lsc_fallback
    cmp     word ptr [rsi + 4], 0x2265  # e"
    jne     .Lsc_fallback
    cmp     byte ptr [rsi + 6], ':'
    jne     .Lsc_fallback
    add     rsi, 7
    PARSE_U32 .Lsc_fallback
    mov     ebp, eax                    # ebp = ie (id)
    cmp     rsi, r13
    jae     .Lsc_fallback
    cmp     byte ptr [rsi], '}'
    jne     .Lsc_fallback
    inc     rsi
    cmp     rsi, r13
    jne     .Lsc_fallback

    mov     byte ptr [rdi + 0], REC_FORALL
    mov     byte ptr [rdi + 1], r10b
    mov     word ptr [rdi + 2], 0
    mov     dword ptr [rdi + 4], ebp
    mov     dword ptr [rdi + 8], r8d
    mov     dword ptr [rdi + 12], r9d
    mov     dword ptr [rdi + 16], r11d
    mov     dword ptr [rdi + 20], 0
    mov     qword ptr [rdi + 24], 0
    mov     eax, ebp
    add     eax, r8d
    add     eax, r9d
    add     eax, r11d
    add     eax, r10d
    add     [rsp + 40], rax
    inc     qword ptr [rsp + 24]
    jmp     .Lsc_next

.Lsc_try_in:
    # {"in":<ID>,"str":{"pre":<A>,"str":"<S>"}}
    cmp     word ptr [rbx + 4], 0x3A22  # ":
    jne     .Lsc_fallback
    lea     rsi, [rbx + 6]
    PARSE_U32 .Lsc_fallback
    mov     ebp, eax                    # ebp = in (id)
    lea     rax, [rsi + 14]
    cmp     rax, r13
    jae     .Lsc_fallback
    mov     rax, 0x7B3A22727473222C     # ,"str":{
    cmp     [rsi], rax
    jne     .Lsc_fallback
    cmp     dword ptr [rsi + 8], 0x65727022 # "pre
    jne     .Lsc_fallback
    cmp     word ptr [rsi + 12], 0x3A22     # ":
    jne     .Lsc_fallback
    add     rsi, 14
    PARSE_U32 .Lsc_fallback
    mov     r8d, eax                    # r8d = pre (a)
    lea     rax, [rsi + 8]
    cmp     rax, r13
    jae     .Lsc_fallback
    mov     rax, 0x223A22727473222C     # ,"str":"
    cmp     [rsi], rax
    jne     .Lsc_fallback
    add     rsi, 8
    mov     r10, rsi                    # r10 = str_start
.Lsc_str_scan:
    cmp     rsi, r13
    jae     .Lsc_fallback
    movzx   eax, byte ptr [rsi]
    cmp     al, '"'
    je      .Lsc_str_done
    cmp     al, '\\'
    je      .Lsc_fallback
    inc     rsi
    jmp     .Lsc_str_scan
.Lsc_str_done:
    mov     r11, rsi
    sub     r11, r10                    # r11 = str_len
    cmp     r11, 65535
    ja      .Lsc_fallback
    lea     rax, [rsi + 3]
    cmp     rax, r13
    jne     .Lsc_fallback
    cmp     word ptr [rsi + 1], 0x7D7D  # }}
    jne     .Lsc_fallback

    sub     r10, [rsp + 8]              # str file offset
    mov     byte ptr [rdi + 0], REC_IN_STR
    mov     byte ptr [rdi + 1], 0
    mov     word ptr [rdi + 2], r11w
    mov     dword ptr [rdi + 4], ebp
    mov     dword ptr [rdi + 8], r8d
    mov     dword ptr [rdi + 12], 0
    mov     dword ptr [rdi + 16], 0
    mov     dword ptr [rdi + 20], 0
    mov     qword ptr [rdi + 24], r10
    mov     eax, ebp
    add     eax, r8d
    add     eax, r11d
    add     [rsp + 40], rax
    add     [rsp + 48], r11
    inc     qword ptr [rsp + 24]
    jmp     .Lsc_next

.Lsc_try_const:
    # {"const":{"name":<A>,"us":[]},"ie":<ID>}
    cmp     r14, 34
    jb      .Lsc_fallback
    mov     rax, 0x2274736E6F63227B     # {"const"
    cmp     [rbx], rax
    jne     .Lsc_fallback
    mov     rax, 0x22656D616E227B3A     # :{"name"
    cmp     [rbx + 8], rax
    jne     .Lsc_fallback
    cmp     byte ptr [rbx + 16], ':'
    jne     .Lsc_fallback
    lea     rsi, [rbx + 17]
    PARSE_U32 .Lsc_fallback
    mov     r8d, eax                    # r8d = name (a)
    lea     rax, [rsi + 15]
    cmp     rax, r13
    jae     .Lsc_fallback
    mov     rax, 0x5D5B3A227375222C     # ,"us":[]
    cmp     [rsi], rax
    jne     .Lsc_fallback
    cmp     dword ptr [rsi + 8], 0x69222C7D # },"i
    jne     .Lsc_fallback
    cmp     word ptr [rsi + 12], 0x2265     # e"
    jne     .Lsc_fallback
    cmp     byte ptr [rsi + 14], ':'
    jne     .Lsc_fallback
    add     rsi, 15
    PARSE_U32 .Lsc_fallback
    mov     ebp, eax                    # ebp = ie (id)
    cmp     rsi, r13
    jae     .Lsc_fallback
    cmp     byte ptr [rsi], '}'
    jne     .Lsc_fallback
    inc     rsi
    cmp     rsi, r13
    jne     .Lsc_fallback

    mov     byte ptr [rdi + 0], REC_CONST_EMPTY
    mov     byte ptr [rdi + 1], 0
    mov     word ptr [rdi + 2], 0
    mov     dword ptr [rdi + 4], ebp
    mov     dword ptr [rdi + 8], r8d
    mov     dword ptr [rdi + 12], 0
    mov     dword ptr [rdi + 16], 0
    mov     dword ptr [rdi + 20], 0
    mov     qword ptr [rdi + 24], 0
    mov     eax, ebp
    add     eax, r8d
    add     [rsp + 40], rax
    inc     qword ptr [rsp + 24]
    jmp     .Lsc_next

.Lsc_try_bvar:
    # {"bvar":<A>,"ie":<ID>}
    cmp     r14, 16
    jb      .Lsc_fallback
    mov     rax, 0x3A2272617662227B     # {"bvar":
    cmp     [rbx], rax
    jne     .Lsc_fallback
    lea     rsi, [rbx + 8]
    PARSE_U32 .Lsc_fallback
    mov     r8d, eax
    lea     rax, [rsi + 6]
    cmp     rax, r13
    jae     .Lsc_fallback
    cmp     dword ptr [rsi], 0x6569222C # ,"ie
    jne     .Lsc_fallback
    cmp     word ptr [rsi + 4], 0x3A22  # ":
    jne     .Lsc_fallback
    add     rsi, 6
    PARSE_U32 .Lsc_fallback
    mov     ebp, eax
    cmp     rsi, r13
    jae     .Lsc_fallback
    cmp     byte ptr [rsi], '}'
    jne     .Lsc_fallback
    inc     rsi
    cmp     rsi, r13
    jne     .Lsc_fallback

    mov     byte ptr [rdi + 0], REC_BVAR
    mov     byte ptr [rdi + 1], 0
    mov     word ptr [rdi + 2], 0
    mov     dword ptr [rdi + 4], ebp
    mov     dword ptr [rdi + 8], r8d
    mov     dword ptr [rdi + 12], 0
    mov     dword ptr [rdi + 16], 0
    mov     dword ptr [rdi + 20], 0
    mov     qword ptr [rdi + 24], 0
    mov     eax, ebp
    add     eax, r8d
    add     [rsp + 40], rax
    inc     qword ptr [rsp + 24]
    jmp     .Lsc_next

.Lsc_try_il:
    # {"il":<ID>,"succ":<A>} or {"il":<ID>,"param":<A>}
    cmp     word ptr [rbx + 4], 0x3A22  # ":
    jne     .Lsc_fallback
    lea     rsi, [rbx + 6]
    PARSE_U32 .Lsc_fallback
    mov     ebp, eax
    lea     rax, [rsi + 8]
    cmp     rax, r13
    jae     .Lsc_fallback
    mov     rax, 0x3A2263637573222C     # ,"succ":
    cmp     [rsi], rax
    jne     .Lsc_il_param
    add     rsi, 8
    PARSE_U32 .Lsc_fallback
    mov     r8d, eax
    cmp     rsi, r13
    jae     .Lsc_fallback
    cmp     byte ptr [rsi], '}'
    jne     .Lsc_fallback
    inc     rsi
    cmp     rsi, r13
    jne     .Lsc_fallback
    mov     byte ptr [rdi + 0], REC_IL_SUCC
    jmp     .Lsc_il_emit
.Lsc_il_param:
    lea     rax, [rsi + 9]
    cmp     rax, r13
    jae     .Lsc_fallback
    mov     rax, 0x226D61726170222C     # ,"param"
    cmp     [rsi], rax
    jne     .Lsc_fallback
    cmp     byte ptr [rsi + 8], ':'
    jne     .Lsc_fallback
    add     rsi, 9
    PARSE_U32 .Lsc_fallback
    mov     r8d, eax
    cmp     rsi, r13
    jae     .Lsc_fallback
    cmp     byte ptr [rsi], '}'
    jne     .Lsc_fallback
    inc     rsi
    cmp     rsi, r13
    jne     .Lsc_fallback
    mov     byte ptr [rdi + 0], REC_IL_PARAM
.Lsc_il_emit:
    mov     byte ptr [rdi + 1], 0
    mov     word ptr [rdi + 2], 0
    mov     dword ptr [rdi + 4], ebp
    mov     dword ptr [rdi + 8], r8d
    mov     dword ptr [rdi + 12], 0
    mov     dword ptr [rdi + 16], 0
    mov     dword ptr [rdi + 20], 0
    mov     qword ptr [rdi + 24], 0
    mov     eax, ebp
    add     eax, r8d
    add     [rsp + 40], rax
    inc     qword ptr [rsp + 24]
    jmp     .Lsc_next

.Lsc_fallback:
    mov     rax, rbx
    sub     rax, [rsp + 8]              # raw_off
    mov     rcx, r14
    cmp     rcx, 65535
    jbe     1f
    mov     rcx, 65535
1:
    mov     byte ptr [rdi + 0], REC_FALLBACK
    mov     byte ptr [rdi + 1], 0
    mov     word ptr [rdi + 2], cx
    mov     dword ptr [rdi + 4], 0
    mov     dword ptr [rdi + 8], r14d   # full 32-bit line_len in a
    mov     dword ptr [rdi + 12], 0
    mov     dword ptr [rdi + 16], 0
    mov     dword ptr [rdi + 20], 0
    mov     qword ptr [rdi + 24], rax
    inc     qword ptr [rsp + 32]

.Lsc_next:
    add     rdi, 32
    inc     r15
    mov     rsi, r13
    cmp     rsi, r12
    jae     .Lsc_done
    inc     rsi                         # skip '\n'
    jmp     .Lsc_line

.Lsc_done:
    mov     rax, [rsp + 0]
    mov     [rax + 40], r15
    mov     rcx, [rsp + 24]
    mov     [rax + 48], rcx
    mov     rcx, [rsp + 32]
    mov     [rax + 56], rcx
    mov     rcx, [rsp + 40]
    mov     [rax + 64], rcx
    mov     rcx, [rsp + 48]
    mov     [rax + 72], rcx
    mov     rax, r15
    add     rsp, 56
    pop     r15
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    pop     rbp
    ret
.size lab3_parse_chunk_scalar, . - lab3_parse_chunk_scalar

# =============================================================================
# lab3_parse_chunk_sse2(rdi = ChunkCtx*) -> rax (n_recs)
# Gold-Standard x86_64 + SSE2 Chunk Parser:
#   - NO upfront newline pre-scan on fast-path lines! Parses directly from rsi
#     and verifies '}\n' in one shot (cuts memory traffic in half on 98%+ lines).
#   - Uses SSE2 16-byte pcmpeqb/pmovmskb/bsf for:
#       (1) in.str string scanning (simultaneous '"' and '\\' detection)
#       (2) fallback/decl line skipping (16-byte '\n' scan)
#   - Produces bit-for-bit identical ChunkRec[] to lab3_parse_chunk_scalar!
# =============================================================================
.globl lab3_parse_chunk_sse2
.type  lab3_parse_chunk_sse2, @function
.align 16
lab3_parse_chunk_sse2:
    push    rbp
    push    rbx
    push    r12
    push    r13
    push    r14
    push    r15
    sub     rsp, 56
    mov     [rsp + 0], rdi
    mov     r8,  [rdi + 0]
    mov     [rsp + 8], r8
    mov     rsi, [rdi + 8]
    add     rsi, r8                     # rsi = cur ptr
    mov     r12, [rdi + 16]
    add     r12, r8                     # r12 = end ptr
    mov     rdi, [rdi + 24]             # rdi = out_recs cur ptr
    mov     rax, [rsp + 0]
    mov     rcx, [rax + 32]
    shl     rcx, 5
    add     rcx, rdi
    mov     [rsp + 16], rcx             # out_end
    mov     qword ptr [rsp + 24], 0     # n_fast
    mov     qword ptr [rsp + 32], 0     # n_fallback
    mov     qword ptr [rsp + 40], 0     # u32_sum
    mov     qword ptr [rsp + 48], 0     # str_bytes
    xor     r15, r15                    # r15 = n_recs

    # Preload SSE2 broadcast constants:
    #   xmm5 = 16 x '\n' (0x0A)
    #   xmm6 = 16 x '"'  (0x22)
    #   xmm7 = 16 x '\\' (0x5C)
    mov     eax, 0x0A0A0A0A
    movd    xmm5, eax
    pshufd  xmm5, xmm5, 0
    mov     eax, 0x22222222
    movd    xmm6, eax
    pshufd  xmm6, xmm6, 0
    mov     eax, 0x5C5C5C5C
    movd    xmm7, eax
    pshufd  xmm7, xmm7, 0

.align 16
.Lsse_line:
    cmp     rsi, r12
    jae     .Lsse_done
    cmp     rdi, [rsp + 16]
    jae     .Lsse_done

    mov     rbx, rsi                    # rbx = line_start
    lea     rax, [rsi + 28]
    cmp     rax, r12
    ja      .Lsse_short_check

    # HOTTEST PATH (80.5% of Init.ndjson): {"app":{"arg":<B>,"fn":<A>},"ie":<ID>}\n
    mov     rax, 0x7B3A22707061227B     # {"app":{
    cmp     [rsi], rax
    jne     .Lsse_dispatch_other
    cmp     dword ptr [rsi + 8], 0x67726122  # "arg
    jne     .Lsse_fallback
    cmp     word ptr [rsi + 12], 0x3A22      # ":
    jne     .Lsse_fallback
    add     rsi, 14
    PARSE_U32 .Lsse_fallback
    mov     r9d, eax                    # r9d = arg (b)
    lea     rax, [rsi + 16]
    cmp     rax, r12
    ja      .Lsse_fallback
    cmp     dword ptr [rsi], 0x6E66222C # ,"fn
    jne     .Lsse_fallback
    cmp     word ptr [rsi + 4], 0x3A22  # ":
    jne     .Lsse_fallback
    add     rsi, 6
    PARSE_U32 .Lsse_fallback
    mov     r8d, eax                    # r8d = fn (a)
    lea     rax, [rsi + 9]
    cmp     rax, r12
    ja      .Lsse_fallback
    cmp     dword ptr [rsi], 0x69222C7D # },"i
    jne     .Lsse_fallback
    cmp     word ptr [rsi + 4], 0x2265  # e"
    jne     .Lsse_fallback
    cmp     byte ptr [rsi + 6], ':'
    jne     .Lsse_fallback
    add     rsi, 7
    PARSE_U32 .Lsse_fallback
    mov     ebp, eax                    # ebp = ie (id)
    cmp     rsi, r12
    jae     .Lsse_fallback
    cmp     byte ptr [rsi], '}'
    jne     .Lsse_fallback
    inc     rsi
    cmp     rsi, r12
    je      .Lsse_app_eof
    cmp     byte ptr [rsi], 10          # '\n'
    jne     .Lsse_fallback
    inc     rsi
.Lsse_app_eof:
    mov     byte ptr [rdi + 0], REC_APP
    mov     byte ptr [rdi + 1], 0
    mov     word ptr [rdi + 2], 0
    mov     dword ptr [rdi + 4], ebp
    mov     dword ptr [rdi + 8], r8d
    mov     dword ptr [rdi + 12], r9d
    mov     dword ptr [rdi + 16], 0
    mov     dword ptr [rdi + 20], 0
    mov     qword ptr [rdi + 24], 0
    mov     eax, ebp
    add     eax, r8d
    add     eax, r9d
    add     [rsp + 40], rax
    inc     qword ptr [rsp + 24]
    add     rdi, 32
    inc     r15
    jmp     .Lsse_line

.Lsse_short_check:
    lea     rax, [rsi + 10]
    cmp     rax, r12
    ja      .Lsse_fallback

.Lsse_dispatch_other:
    cmp     byte ptr [rbx], '{'
    jne     .Lsse_fallback
    cmp     byte ptr [rbx + 1], '"'
    jne     .Lsse_fallback
    movzx   eax, byte ptr [rbx + 2]
    cmp     al, 'i'
    je      .Lsse_try_i
    cmp     al, 'f'
    je      .Lsse_try_forall
    cmp     al, 'c'
    je      .Lsse_try_const
    cmp     al, 'b'
    je      .Lsse_try_bvar
    jmp     .Lsse_fallback

.Lsse_try_i:
    movzx   eax, byte ptr [rbx + 3]
    cmp     al, 'e'
    je      .Lsse_try_ie
    cmp     al, 'n'
    je      .Lsse_try_in
    cmp     al, 'l'
    je      .Lsse_try_il
    jmp     .Lsse_fallback

.Lsse_try_ie:
    cmp     word ptr [rbx + 4], 0x3A22
    jne     .Lsse_fallback
    lea     rsi, [rbx + 6]
    PARSE_U32 .Lsse_fallback
    mov     ebp, eax
    lea     rax, [rsi + 8]
    cmp     rax, r12
    jae     .Lsse_fallback
    mov     rax, 0x7B3A226D616C222C     # ,"lam":{
    cmp     [rsi], rax
    je      .Lsse_ie_lam
    mov     rax, 0x3A2274726F73222C     # ,"sort":
    cmp     [rsi], rax
    jne     .Lsse_fallback
    add     rsi, 8
    PARSE_U32 .Lsse_fallback
    mov     r8d, eax
    cmp     rsi, r12
    jae     .Lsse_fallback
    cmp     byte ptr [rsi], '}'
    jne     .Lsse_fallback
    inc     rsi
    cmp     rsi, r12
    je      .Lsse_sort_eof
    cmp     byte ptr [rsi], 10
    jne     .Lsse_fallback
    inc     rsi
.Lsse_sort_eof:
    mov     byte ptr [rdi + 0], REC_SORT
    mov     byte ptr [rdi + 1], 0
    mov     word ptr [rdi + 2], 0
    mov     dword ptr [rdi + 4], ebp
    mov     dword ptr [rdi + 8], r8d
    mov     dword ptr [rdi + 12], 0
    mov     dword ptr [rdi + 16], 0
    mov     dword ptr [rdi + 20], 0
    mov     qword ptr [rdi + 24], 0
    mov     eax, ebp
    add     eax, r8d
    add     [rsp + 40], rax
    inc     qword ptr [rsp + 24]
    add     rdi, 32
    inc     r15
    jmp     .Lsse_line

.Lsse_ie_lam:
    lea     rax, [rsi + 22]
    cmp     rax, r12
    jae     .Lsse_fallback
    mov     rax, 0x497265646E696222
    cmp     [rsi + 8], rax
    jne     .Lsse_fallback
    cmp     dword ptr [rsi + 16], 0x226F666E
    jne     .Lsse_fallback
    cmp     word ptr [rsi + 20], 0x223A
    jne     .Lsse_fallback
    add     rsi, 22
    PARSE_BI .Lsse_fallback
    lea     rax, [rsi + 8]
    cmp     rax, r12
    jae     .Lsse_fallback
    mov     rax, 0x3A2279646F62222C
    cmp     [rsi], rax
    jne     .Lsse_fallback
    add     rsi, 8
    PARSE_U32 .Lsse_fallback
    mov     r11d, eax
    lea     rax, [rsi + 8]
    cmp     rax, r12
    jae     .Lsse_fallback
    mov     rax, 0x3A22656D616E222C
    cmp     [rsi], rax
    jne     .Lsse_fallback
    add     rsi, 8
    PARSE_U32 .Lsse_fallback
    mov     r8d, eax
    lea     rax, [rsi + 8]
    cmp     rax, r12
    jae     .Lsse_fallback
    mov     rax, 0x3A2265707974222C
    cmp     [rsi], rax
    jne     .Lsse_fallback
    add     rsi, 8
    PARSE_U32 .Lsse_fallback
    mov     r9d, eax
    lea     rax, [rsi + 2]
    cmp     rax, r12
    ja      .Lsse_fallback
    cmp     word ptr [rsi], 0x7D7D
    jne     .Lsse_fallback
    add     rsi, 2
    cmp     rsi, r12
    je      .Lsse_lam_eof
    cmp     byte ptr [rsi], 10
    jne     .Lsse_fallback
    inc     rsi
.Lsse_lam_eof:
    mov     byte ptr [rdi + 0], REC_LAM
    mov     byte ptr [rdi + 1], r10b
    mov     word ptr [rdi + 2], 0
    mov     dword ptr [rdi + 4], ebp
    mov     dword ptr [rdi + 8], r8d
    mov     dword ptr [rdi + 12], r9d
    mov     dword ptr [rdi + 16], r11d
    mov     dword ptr [rdi + 20], 0
    mov     qword ptr [rdi + 24], 0
    mov     eax, ebp
    add     eax, r8d
    add     eax, r9d
    add     eax, r11d
    add     eax, r10d
    add     [rsp + 40], rax
    inc     qword ptr [rsp + 24]
    add     rdi, 32
    inc     r15
    jmp     .Lsse_line

.Lsse_try_forall:
    lea     rax, [rbx + 52]
    cmp     rax, r12
    ja      .Lsse_fallback
    mov     rax, 0x6C6C61726F66227B
    cmp     [rbx], rax
    jne     .Lsse_fallback
    mov     rax, 0x6E6962227B3A2245
    cmp     [rbx + 8], rax
    jne     .Lsse_fallback
    mov     rax, 0x226F666E49726564
    cmp     [rbx + 16], rax
    jne     .Lsse_fallback
    cmp     word ptr [rbx + 24], 0x223A
    jne     .Lsse_fallback
    lea     rsi, [rbx + 26]
    PARSE_BI .Lsse_fallback
    lea     rax, [rsi + 8]
    cmp     rax, r12
    jae     .Lsse_fallback
    mov     rax, 0x3A2279646F62222C
    cmp     [rsi], rax
    jne     .Lsse_fallback
    add     rsi, 8
    PARSE_U32 .Lsse_fallback
    mov     r11d, eax
    lea     rax, [rsi + 8]
    cmp     rax, r12
    jae     .Lsse_fallback
    mov     rax, 0x3A22656D616E222C
    cmp     [rsi], rax
    jne     .Lsse_fallback
    add     rsi, 8
    PARSE_U32 .Lsse_fallback
    mov     r8d, eax
    lea     rax, [rsi + 8]
    cmp     rax, r12
    jae     .Lsse_fallback
    mov     rax, 0x3A2265707974222C
    cmp     [rsi], rax
    jne     .Lsse_fallback
    add     rsi, 8
    PARSE_U32 .Lsse_fallback
    mov     r9d, eax
    lea     rax, [rsi + 7]
    cmp     rax, r12
    jae     .Lsse_fallback
    cmp     dword ptr [rsi], 0x69222C7D
    jne     .Lsse_fallback
    cmp     word ptr [rsi + 4], 0x2265
    jne     .Lsse_fallback
    cmp     byte ptr [rsi + 6], ':'
    jne     .Lsse_fallback
    add     rsi, 7
    PARSE_U32 .Lsse_fallback
    mov     ebp, eax
    cmp     rsi, r12
    jae     .Lsse_fallback
    cmp     byte ptr [rsi], '}'
    jne     .Lsse_fallback
    inc     rsi
    cmp     rsi, r12
    je      .Lsse_for_eof
    cmp     byte ptr [rsi], 10
    jne     .Lsse_fallback
    inc     rsi
.Lsse_for_eof:
    mov     byte ptr [rdi + 0], REC_FORALL
    mov     byte ptr [rdi + 1], r10b
    mov     word ptr [rdi + 2], 0
    mov     dword ptr [rdi + 4], ebp
    mov     dword ptr [rdi + 8], r8d
    mov     dword ptr [rdi + 12], r9d
    mov     dword ptr [rdi + 16], r11d
    mov     dword ptr [rdi + 20], 0
    mov     qword ptr [rdi + 24], 0
    mov     eax, ebp
    add     eax, r8d
    add     eax, r9d
    add     eax, r11d
    add     eax, r10d
    add     [rsp + 40], rax
    inc     qword ptr [rsp + 24]
    add     rdi, 32
    inc     r15
    jmp     .Lsse_line

.Lsse_try_in:
    cmp     word ptr [rbx + 4], 0x3A22
    jne     .Lsse_fallback
    lea     rsi, [rbx + 6]
    PARSE_U32 .Lsse_fallback
    mov     ebp, eax
    lea     rax, [rsi + 14]
    cmp     rax, r12
    jae     .Lsse_fallback
    mov     rax, 0x7B3A22727473222C
    cmp     [rsi], rax
    jne     .Lsse_fallback
    cmp     dword ptr [rsi + 8], 0x65727022
    jne     .Lsse_fallback
    cmp     word ptr [rsi + 12], 0x3A22
    jne     .Lsse_fallback
    add     rsi, 14
    PARSE_U32 .Lsse_fallback
    mov     r8d, eax
    lea     rax, [rsi + 8]
    cmp     rax, r12
    jae     .Lsse_fallback
    mov     rax, 0x223A22727473222C
    cmp     [rsi], rax
    jne     .Lsse_fallback
    add     rsi, 8
    mov     r10, rsi                    # r10 = str_start

    # SSE2 16-byte simultaneous '"' / '\\' / '\n' string scanner!
.Lsse_str_vec:
    lea     rax, [rsi + 16]
    cmp     rax, r12
    ja      .Lsse_str_tail
    movdqu  xmm0, [rsi]
    movdqa  xmm1, xmm0
    movdqa  xmm2, xmm0
    pcmpeqb xmm0, xmm6                  # '"'
    pcmpeqb xmm1, xmm7                  # '\\'
    pcmpeqb xmm2, xmm5                  # '\n'
    por     xmm0, xmm1
    por     xmm0, xmm2
    pmovmskb eax, xmm0
    test    eax, eax
    jnz     .Lsse_str_hit
    add     rsi, 16
    jmp     .Lsse_str_vec
.Lsse_str_hit:
    bsf     eax, eax
    add     rsi, rax
    cmp     byte ptr [rsi], '"'
    jne     .Lsse_fallback              # hit '\\' or '\n'
    jmp     .Lsse_str_done
.Lsse_str_tail:
    cmp     rsi, r12
    jae     .Lsse_fallback
    movzx   eax, byte ptr [rsi]
    cmp     al, '"'
    je      .Lsse_str_done
    cmp     al, '\\'
    je      .Lsse_fallback
    cmp     al, 10
    je      .Lsse_fallback
    inc     rsi
    jmp     .Lsse_str_tail

.Lsse_str_done:
    mov     r11, rsi
    sub     r11, r10                    # str_len
    cmp     r11, 65535
    ja      .Lsse_fallback
    lea     rax, [rsi + 3]
    cmp     rax, r12
    ja      .Lsse_fallback
    cmp     word ptr [rsi + 1], 0x7D7D  # }}
    jne     .Lsse_fallback
    add     rsi, 3
    cmp     rsi, r12
    je      .Lsse_in_eof
    cmp     byte ptr [rsi], 10
    jne     .Lsse_fallback
    inc     rsi
.Lsse_in_eof:
    sub     r10, [rsp + 8]
    mov     byte ptr [rdi + 0], REC_IN_STR
    mov     byte ptr [rdi + 1], 0
    mov     word ptr [rdi + 2], r11w
    mov     dword ptr [rdi + 4], ebp
    mov     dword ptr [rdi + 8], r8d
    mov     dword ptr [rdi + 12], 0
    mov     dword ptr [rdi + 16], 0
    mov     dword ptr [rdi + 20], 0
    mov     qword ptr [rdi + 24], r10
    mov     eax, ebp
    add     eax, r8d
    add     eax, r11d
    add     [rsp + 40], rax
    add     [rsp + 48], r11
    inc     qword ptr [rsp + 24]
    add     rdi, 32
    inc     r15
    jmp     .Lsse_line

.Lsse_try_const:
    lea     rax, [rbx + 34]
    cmp     rax, r12
    ja      .Lsse_fallback
    mov     rax, 0x2274736E6F63227B
    cmp     [rbx], rax
    jne     .Lsse_fallback
    mov     rax, 0x22656D616E227B3A
    cmp     [rbx + 8], rax
    jne     .Lsse_fallback
    cmp     byte ptr [rbx + 16], ':'
    jne     .Lsse_fallback
    lea     rsi, [rbx + 17]
    PARSE_U32 .Lsse_fallback
    mov     r8d, eax
    lea     rax, [rsi + 15]
    cmp     rax, r12
    jae     .Lsse_fallback
    mov     rax, 0x5D5B3A227375222C
    cmp     [rsi], rax
    jne     .Lsse_fallback
    cmp     dword ptr [rsi + 8], 0x69222C7D
    jne     .Lsse_fallback
    cmp     word ptr [rsi + 12], 0x2265
    jne     .Lsse_fallback
    cmp     byte ptr [rsi + 14], ':'
    jne     .Lsse_fallback
    add     rsi, 15
    PARSE_U32 .Lsse_fallback
    mov     ebp, eax
    cmp     rsi, r12
    jae     .Lsse_fallback
    cmp     byte ptr [rsi], '}'
    jne     .Lsse_fallback
    inc     rsi
    cmp     rsi, r12
    je      .Lsse_const_eof
    cmp     byte ptr [rsi], 10
    jne     .Lsse_fallback
    inc     rsi
.Lsse_const_eof:
    mov     byte ptr [rdi + 0], REC_CONST_EMPTY
    mov     byte ptr [rdi + 1], 0
    mov     word ptr [rdi + 2], 0
    mov     dword ptr [rdi + 4], ebp
    mov     dword ptr [rdi + 8], r8d
    mov     dword ptr [rdi + 12], 0
    mov     dword ptr [rdi + 16], 0
    mov     dword ptr [rdi + 20], 0
    mov     qword ptr [rdi + 24], 0
    mov     eax, ebp
    add     eax, r8d
    add     [rsp + 40], rax
    inc     qword ptr [rsp + 24]
    add     rdi, 32
    inc     r15
    jmp     .Lsse_line

.Lsse_try_bvar:
    lea     rax, [rbx + 16]
    cmp     rax, r12
    ja      .Lsse_fallback
    mov     rax, 0x3A2272617662227B
    cmp     [rbx], rax
    jne     .Lsse_fallback
    lea     rsi, [rbx + 8]
    PARSE_U32 .Lsse_fallback
    mov     r8d, eax
    lea     rax, [rsi + 6]
    cmp     rax, r12
    jae     .Lsse_fallback
    cmp     dword ptr [rsi], 0x6569222C
    jne     .Lsse_fallback
    cmp     word ptr [rsi + 4], 0x3A22
    jne     .Lsse_fallback
    add     rsi, 6
    PARSE_U32 .Lsse_fallback
    mov     ebp, eax
    cmp     rsi, r12
    jae     .Lsse_fallback
    cmp     byte ptr [rsi], '}'
    jne     .Lsse_fallback
    inc     rsi
    cmp     rsi, r12
    je      .Lsse_bvar_eof
    cmp     byte ptr [rsi], 10
    jne     .Lsse_fallback
    inc     rsi
.Lsse_bvar_eof:
    mov     byte ptr [rdi + 0], REC_BVAR
    mov     byte ptr [rdi + 1], 0
    mov     word ptr [rdi + 2], 0
    mov     dword ptr [rdi + 4], ebp
    mov     dword ptr [rdi + 8], r8d
    mov     dword ptr [rdi + 12], 0
    mov     dword ptr [rdi + 16], 0
    mov     dword ptr [rdi + 20], 0
    mov     qword ptr [rdi + 24], 0
    mov     eax, ebp
    add     eax, r8d
    add     [rsp + 40], rax
    inc     qword ptr [rsp + 24]
    add     rdi, 32
    inc     r15
    jmp     .Lsse_line

.Lsse_try_il:
    cmp     word ptr [rbx + 4], 0x3A22
    jne     .Lsse_fallback
    lea     rsi, [rbx + 6]
    PARSE_U32 .Lsse_fallback
    mov     ebp, eax
    lea     rax, [rsi + 8]
    cmp     rax, r12
    jae     .Lsse_fallback
    mov     rax, 0x3A2263637573222C
    cmp     [rsi], rax
    jne     .Lsse_il_param
    add     rsi, 8
    PARSE_U32 .Lsse_fallback
    mov     r8d, eax
    cmp     rsi, r12
    jae     .Lsse_fallback
    cmp     byte ptr [rsi], '}'
    jne     .Lsse_fallback
    inc     rsi
    cmp     rsi, r12
    je      1f
    cmp     byte ptr [rsi], 10
    jne     .Lsse_fallback
    inc     rsi
1:
    mov     byte ptr [rdi + 0], REC_IL_SUCC
    jmp     .Lsse_il_emit
.Lsse_il_param:
    lea     rax, [rsi + 9]
    cmp     rax, r12
    jae     .Lsse_fallback
    mov     rax, 0x226D61726170222C
    cmp     [rsi], rax
    jne     .Lsse_fallback
    cmp     byte ptr [rsi + 8], ':'
    jne     .Lsse_fallback
    add     rsi, 9
    PARSE_U32 .Lsse_fallback
    mov     r8d, eax
    cmp     rsi, r12
    jae     .Lsse_fallback
    cmp     byte ptr [rsi], '}'
    jne     .Lsse_fallback
    inc     rsi
    cmp     rsi, r12
    je      2f
    cmp     byte ptr [rsi], 10
    jne     .Lsse_fallback
    inc     rsi
2:
    mov     byte ptr [rdi + 0], REC_IL_PARAM
.Lsse_il_emit:
    mov     byte ptr [rdi + 1], 0
    mov     word ptr [rdi + 2], 0
    mov     dword ptr [rdi + 4], ebp
    mov     dword ptr [rdi + 8], r8d
    mov     dword ptr [rdi + 12], 0
    mov     dword ptr [rdi + 16], 0
    mov     dword ptr [rdi + 20], 0
    mov     qword ptr [rdi + 24], 0
    mov     eax, ebp
    add     eax, r8d
    add     [rsp + 40], rax
    inc     qword ptr [rsp + 24]
    add     rdi, 32
    inc     r15
    jmp     .Lsse_line

.Lsse_fallback:
    # SSE2 16-byte '\n' scanner from rbx
    mov     r13, rbx
.Lsse_nl_vec:
    lea     rax, [r13 + 16]
    cmp     rax, r12
    ja      .Lsse_nl_tail
    movdqu  xmm0, [r13]
    pcmpeqb xmm0, xmm5
    pmovmskb eax, xmm0
    test    eax, eax
    jnz     .Lsse_nl_hit
    add     r13, 16
    jmp     .Lsse_nl_vec
.Lsse_nl_hit:
    bsf     eax, eax
    add     r13, rax
    jmp     .Lsse_nl_done
.Lsse_nl_tail:
    cmp     r13, r12
    jae     .Lsse_nl_done
    cmp     byte ptr [r13], 10
    je      .Lsse_nl_done
    inc     r13
    jmp     .Lsse_nl_tail
.Lsse_nl_done:
    mov     r14, r13
    sub     r14, rbx                    # line_len
    mov     rax, rbx
    sub     rax, [rsp + 8]              # raw_off
    mov     rcx, r14
    cmp     rcx, 65535
    jbe     3f
    mov     rcx, 65535
3:
    mov     byte ptr [rdi + 0], REC_FALLBACK
    mov     byte ptr [rdi + 1], 0
    mov     word ptr [rdi + 2], cx
    mov     dword ptr [rdi + 4], 0
    mov     dword ptr [rdi + 8], r14d
    mov     dword ptr [rdi + 12], 0
    mov     dword ptr [rdi + 16], 0
    mov     dword ptr [rdi + 20], 0
    mov     qword ptr [rdi + 24], rax
    inc     qword ptr [rsp + 32]
    add     rdi, 32
    inc     r15
    mov     rsi, r13
    cmp     rsi, r12
    jae     .Lsse_done
    inc     rsi                         # skip '\n'
    jmp     .Lsse_line

.Lsse_done:
    mov     rax, [rsp + 0]
    mov     [rax + 40], r15
    mov     rcx, [rsp + 24]
    mov     [rax + 48], rcx
    mov     rcx, [rsp + 32]
    mov     [rax + 56], rcx
    mov     rcx, [rsp + 40]
    mov     [rax + 64], rcx
    mov     rcx, [rsp + 48]
    mov     [rax + 72], rcx
    mov     rax, r15
    add     rsp, 56
    pop     r15
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    pop     rbp
    ret
.size lab3_parse_chunk_sse2, . - lab3_parse_chunk_sse2

# =============================================================================
# Merge Benchmarks:
# struct MergeCtx:
#   +0:  ChunkRec *recs
#   +8:  uint64_t  n_recs
#   +16: uint8_t  *expr_arena   (32B per Expr, indexed by ie + 1)
#   +24: uint32_t *expr_ht      (7-bit fingerprint HT: [31:25]=fp, [24:0]=expr_id)
#   +32: uint64_t  ht_mask
#   +40: uint64_t  exprs_written (out)
#   +48: uint64_t  ht_probes     (out)
# =============================================================================

# -----------------------------------------------------------------------------
# lab3_merge_serial_direct(rdi = MergeCtx*) -> rax (checksum)
# Direct-indexed arena population (no HT probe; exploits dense lean4export ie):
# writes 32-byte Expr node at expr_arena[(ie+1)*32] and computes hash + flags.
# -----------------------------------------------------------------------------
.globl lab3_merge_serial_direct
.type  lab3_merge_serial_direct, @function
.align 16
lab3_merge_serial_direct:
    push    rbp
    push    rbx
    push    r12
    push    r13
    push    r14
    push    r15
    mov     r8,  [rdi + 0]              # recs
    mov     r9,  [rdi + 8]              # n_recs
    mov     r10, [rdi + 16]             # expr_arena
    xor     r11, r11                    # i = 0
    xor     r12, r12                    # exprs_written
    xor     r13, r13                    # checksum

.align 16
.Lmd_loop:
    cmp     r11, r9
    jae     .Lmd_done
    mov     rax, r11
    shl     rax, 5
    lea     rsi, [r8 + rax]             # rec = &recs[i]
    movzx   eax, byte ptr [rsi]         # tag
    cmp     al, REC_APP
    je      .Lmd_app
    cmp     al, REC_LAM
    je      .Lmd_binder
    cmp     al, REC_FORALL
    je      .Lmd_binder
    cmp     al, REC_CONST_EMPTY
    je      .Lmd_const
    cmp     al, REC_BVAR
    je      .Lmd_bvar
    cmp     al, REC_SORT
    je      .Lmd_sort
    inc     r11
    jmp     .Lmd_loop

.Lmd_app:
    mov     ecx, [rsi + 4]              # ie
    inc     ecx                         # expr_id = ie + 1
    mov     edx, [rsi + 8]              # fn
    inc     edx
    mov     ebx, [rsi + 12]             # arg
    inc     ebx
    # mix32(fn*0x85EBCA6B ^ arg*0xC2B2AE35 ^ 0x55555555)
    imul    eax, edx, 0x85EBCA6B
    imul    r14d, ebx, 0xC2B2AE35
    xor     eax, r14d
    xor     eax, 0x55555555
    mov     r14d, eax
    shr     r14d, 16
    xor     eax, r14d
    imul    eax, eax, 0x85EBCA6B
    mov     r14d, eax
    shr     r14d, 13
    xor     eax, r14d
    imul    eax, eax, 0xC2B2AE35
    mov     r14d, eax
    shr     r14d, 16
    xor     eax, r14d
    # write 32B Expr node
    mov     r14d, ecx
    shl     r14, 5
    add     r14, r10
    mov     dword ptr [r14 + 0], EXPR_APP
    mov     dword ptr [r14 + 4], eax    # hash
    mov     dword ptr [r14 + 8], edx    # fn
    mov     dword ptr [r14 + 12], ebx   # arg
    mov     dword ptr [r14 + 16], 0
    mov     dword ptr [r14 + 20], 0
    add     r13, rax
    inc     r12
    inc     r11
    jmp     .Lmd_loop

.Lmd_binder:
    mov     ecx, [rsi + 4]
    inc     ecx
    mov     edx, [rsi + 8]              # name
    mov     ebx, [rsi + 12]             # type
    inc     ebx
    mov     r15d, [rsi + 16]            # body
    inc     r15d
    imul    eax, ebx, 0x85EBCA6B
    imul    r14d, r15d, 0xC2B2AE35
    xor     eax, r14d
    xor     eax, edx
    mov     r14d, ecx
    shl     r14, 5
    add     r14, r10
    movzx   ebp, byte ptr [rsi]
    add     ebp, 3                      # REC_LAM(2)->5, REC_FORALL(3)->6
    mov     dword ptr [r14 + 0], ebp
    mov     dword ptr [r14 + 4], eax
    mov     dword ptr [r14 + 8], edx
    mov     dword ptr [r14 + 12], ebx
    mov     dword ptr [r14 + 16], r15d
    movzx   ebp, byte ptr [rsi + 1]
    mov     dword ptr [r14 + 20], ebp
    add     r13, rax
    inc     r12
    inc     r11
    jmp     .Lmd_loop

.Lmd_const:
    mov     ecx, [rsi + 4]
    inc     ecx
    mov     edx, [rsi + 8]
    imul    eax, edx, 0x85EBCA6B
    mov     r14d, ecx
    shl     r14, 5
    add     r14, r10
    mov     dword ptr [r14 + 0], EXPR_CONST
    mov     dword ptr [r14 + 4], eax
    mov     dword ptr [r14 + 8], edx
    mov     dword ptr [r14 + 12], 0
    add     r13, rax
    inc     r12
    inc     r11
    jmp     .Lmd_loop

.Lmd_bvar:
    mov     ecx, [rsi + 4]
    inc     ecx
    mov     edx, [rsi + 8]
    mov     eax, edx
    xor     eax, 0x9E3779B9
    mov     r14d, ecx
    shl     r14, 5
    add     r14, r10
    mov     dword ptr [r14 + 0], EXPR_BVAR
    mov     dword ptr [r14 + 4], eax
    mov     dword ptr [r14 + 8], edx
    add     r13, rax
    inc     r12
    inc     r11
    jmp     .Lmd_loop

.Lmd_sort:
    mov     ecx, [rsi + 4]
    inc     ecx
    mov     edx, [rsi + 8]
    mov     eax, edx
    xor     eax, 0x243F6A88
    mov     r14d, ecx
    shl     r14, 5
    add     r14, r10
    mov     dword ptr [r14 + 0], EXPR_SORT
    mov     dword ptr [r14 + 4], eax
    mov     dword ptr [r14 + 8], edx
    add     r13, rax
    inc     r12
    inc     r11
    jmp     .Lmd_loop

.Lmd_done:
    mov     [rdi + 40], r12
    mov     qword ptr [rdi + 48], 0
    mov     rax, r13
    pop     r15
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    pop     rbp
    ret
.size lab3_merge_serial_direct, . - lab3_merge_serial_direct

# -----------------------------------------------------------------------------
# lab3_merge_serial_ht(rdi = MergeCtx*) -> rax (checksum)
# Inserts already-populated expr_arena[1..n] (or from recs) into 7-bit fp HT.
# -----------------------------------------------------------------------------
.globl lab3_merge_serial_ht
.type  lab3_merge_serial_ht, @function
.align 16
lab3_merge_serial_ht:
    push    rbx
    push    r12
    push    r13
    push    r14
    push    r15
    mov     r8,  [rdi + 0]              # recs
    mov     r9,  [rdi + 8]              # n_recs
    mov     r10, [rdi + 16]             # expr_arena
    mov     r11, [rdi + 24]             # expr_ht
    mov     r12, [rdi + 32]             # ht_mask
    xor     rbx, rbx                    # i = 0
    xor     r13, r13                    # inserted
    xor     r14, r14                    # probes
    xor     r15, r15                    # checksum

.align 16
.Lmht_loop:
    cmp     rbx, r9
    jae     .Lmht_done
    mov     rax, rbx
    shl     rax, 5
    lea     rsi, [r8 + rax]
    movzx   eax, byte ptr [rsi]
    cmp     al, REC_APP
    jb      .Lmht_skip
    cmp     al, REC_SORT
    ja      .Lmht_skip
    cmp     al, REC_IN_STR
    je      .Lmht_skip

    mov     ecx, [rsi + 4]
    inc     ecx                         # expr_id = ie + 1
    mov     rdx, rcx
    shl     rdx, 5
    mov     eax, [r10 + rdx + 4]        # hash from expr_arena
    mov     edx, eax
    and     edx, r12d                   # slot
    mov     esi, eax
    and     esi, 0xFE000000             # 7-bit fp
    or      esi, ecx                    # packed = fp | expr_id
.Lmht_probe:
    inc     r14
    mov     ecx, [r11 + rdx * 4]
    test    ecx, ecx
    jz      .Lmht_store
    inc     edx
    and     edx, r12d
    jmp     .Lmht_probe
.Lmht_store:
    mov     [r11 + rdx * 4], esi
    add     r15, rax
    inc     r13
.Lmht_skip:
    inc     rbx
    jmp     .Lmht_loop

.Lmht_done:
    mov     [rdi + 40], r13
    mov     [rdi + 48], r14
    mov     rax, r15
    pop     r15
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    ret
.size lab3_merge_serial_ht, . - lab3_merge_serial_ht

# -----------------------------------------------------------------------------
# lab3_merge_ht_shard(rdi = ShardCtx*) -> rax (inserted count)
# Lock-free parallel HT builder!
# Each thread owns shard_id in [0, n_shards) of a power-of-2 HT:
#   shard_size = (ht_mask + 1) / n_shards
#   Only inserts Exprs where ((hash & ht_mask) >> shard_shift) == shard_id,
#   and probes within its own shard [shard_base, shard_base + shard_mask]
#   -> 100% ZERO locks, ZERO atomics, ZERO false sharing across threads!
#
# struct ShardCtx:
#   +0:  uint8_t  *expr_arena
#   +8:  uint32_t  max_expr_id
#   +12: uint32_t  shard_id
#   +16: uint32_t *expr_ht
#   +24: uint32_t  ht_mask
#   +28: uint32_t  shard_shift    (log2(shard_size))
#   +32: uint32_t  shard_mask     (shard_size - 1)
#   +36: uint32_t  pad
#   +40: uint64_t  inserted       (out)
#   +48: uint64_t  probes         (out)
# -----------------------------------------------------------------------------
.globl lab3_merge_ht_shard
.type  lab3_merge_ht_shard, @function
.align 16
lab3_merge_ht_shard:
    push    rbx
    push    r12
    push    r13
    push    r14
    push    r15
    mov     r8,  [rdi + 0]              # expr_arena
    mov     r9d, [rdi + 8]              # max_expr_id
    mov     r10d,[rdi + 12]             # shard_id
    mov     r11, [rdi + 16]             # expr_ht
    mov     r12d,[rdi + 24]             # ht_mask
    mov     ecx, [rdi + 28]             # shard_shift (in cl)
    mov     r13d,[rdi + 32]             # shard_mask
    # shard_base_ptr = expr_ht + (shard_id << shard_shift) * 4
    mov     rax, r10
    shl     rax, cl
    lea     r11, [r11 + rax * 4]        # r11 = shard_ht_base

    mov     ebx, 1                      # expr_id = 1..max_expr_id
    xor     r14, r14                    # inserted
    xor     r15, r15                    # probes

.align 16
.Lshd_loop:
    cmp     ebx, r9d
    ja      .Lshd_done
    mov     rdx, rbx
    shl     rdx, 5
    mov     eax, [r8 + rdx + 4]         # hash
    test    eax, eax
    jz      .Lshd_next                  # unused slot (hash==0)
    mov     edx, eax
    and     edx, r12d
    shr     edx, cl                     # target shard
    cmp     edx, r10d
    jne     .Lshd_next

    # Belongs to our shard! Probe within [0..shard_mask]
    mov     edx, eax
    and     edx, r13d                   # local slot
    mov     esi, eax
    and     esi, 0xFE000000
    or      esi, ebx                    # fp | expr_id
.Lshd_probe:
    inc     r15
    mov     eax, [r11 + rdx * 4]
    test    eax, eax
    jz      .Lshd_store
    inc     edx
    and     edx, r13d
    jmp     .Lshd_probe
.Lshd_store:
    mov     [r11 + rdx * 4], esi
    inc     r14
.Lshd_next:
    inc     ebx
    jmp     .Lshd_loop

.Lshd_done:
    mov     [rdi + 40], r14
    mov     [rdi + 48], r15
    mov     rax, r14
    pop     r15
    pop     r14
    pop     r13
    pop     r12
    pop     rbx
    ret
.size lab3_merge_ht_shard, . - lab3_merge_ht_shard
