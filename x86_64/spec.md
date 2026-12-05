# `lean-asm` Dedicated Linux `x86_64` Assembly Kernel Specification

This directory (`/home/ai/lean_asm_kernel/x86_64/`) contains a **completely self-contained, zero-libc, hand-written Linux `x86_64` assembly** implementation of the Lean 4 type-checking kernel. It is assembled directly with GNU `as` (`.intel_syntax noprefix`) and linked into a static ELF64 executable with `ld` (`x86_64/build/lean-asm-x86`).

---

## 1. Register & Calling Convention

- **ABI**: Standard System V AMD64 ABI across all 5 assembly modules (`00_runtime.s` .. `04_ndjson.s`):
  - Integer arguments: `rdi, rsi, rdx, rcx, r8, r9` (32-bit `edi, esi, edx, ecx, r8d, r9d` for `u32` handles/offsets).
  - Return value: `rax` (`eax` for `u32` handles/booleans).
  - Caller-saved: `rax, rcx, rdx, rsi, rdi, r8, r9, r10, r11`.
  - Callee-saved: `rbx, rbp, r12, r13, r14, r15`.
  - Stack pointer `rsp` is 16-byte aligned before every `call`.
- **Global Arena Base Register (`r15`)**:
  - `_start` allocates a 2 GiB contiguous virtual arena via `mmap` and stores its 64-bit base pointer in `r15`.
  - `r15` is **never clobbered** by any kernel function, so every arena load/store is a single indexed instruction (e.g., `mov eax, [r15 + rbx + 16]`).
- **Globals**: Stored in `.bss` and addressed RIP-relatively (`[rip + g_expr_cnt]`).

---

## 2. Linux `x86_64` Syscalls (Zero libc)

| Syscall | `rax` | Arguments | Purpose |
| :--- | :--- | :--- | :--- |
| `read` | `0` | `rdi=fd, rsi=buf, rdx=count` | Stream NDJSON chunks from `stdin` (fd 0) |
| `write` | `1` | `rdi=fd, rsi=buf, rdx=count` | Write `OK <decls> (<ms> ms)\n` (fd 1) or `ERR <code>\n` (fd 2) |
| `mmap` | `9` | `rdi=0, rsi=len, rdx=PROT_RW, r10=MAP_PRIV\|ANON\|NORESERVE, r8=-1, r9=0` | Allocate 2 GiB demand-paged virtual arena |
| `clock_gettime` | `228` | `rdi=CLOCK_MONOTONIC (1), rsi=&timespec` | Self-timing in milliseconds |
| `exit_group` | `231` | `rdi=status` | Exit `0` (OK) or `1` (ERR) |

---

## 3. 64-Bit Flat `mmap` Arena Layout (2 GiB Virtual, Demand-Paged)

Unlike Wasm32 (hard 4 GiB ceiling), the `x86_64` kernel allocates a 2 GiB (`0x8000_0000` bytes) virtual reservation with `MAP_NORESERVE` (expandable to multi-GiB on 64-bit Linux without changing handles) while keeping compact `u32` handles (`NameId`, `LevelId`, `ExprId`, `DeclId`) for cache density. Linux demand-paging ensures small inputs fault in only a few MiB of RSS.

Every major region is preceded by a 4-byte canary (`0xDEADBEEF`) at `region_base - 4`. `check_canaries()` verifies all 16 canaries before printing `OK`.

| Region | Offset from `r15` | Size | Capacity / Notes |
| :--- | :--- | :--- | :--- |
| Reserved / Error / Stats / Scratch | `0x0000_0000` | 64 KiB | `+0x00`: err_code, `+0x04`: err_a, `+0x08`: err_b, `+0x10..0x3F`: stats, `+0x100..`: I/O scratch |
| String Arena | `0x0001_0000` | ~32 MiB | 4B-aligned `[u32 len][utf8...]`, OOM guard `0x01FF_FFF0` |
| Name Arena | `0x0200_0000` | 32 MiB | 16 B/node (`id << 4`), max 2,097,151 (`0` = `Name.anonymous`) |
| Name Hash Table | `0x0400_0000` | 16 MiB | Open-addressing `u32` slots, dynamic mask `0xFFFF`..`0x3FFFFF` |
| Level Arena | `0x0500_0000` | 16 MiB | 16 B/node (`id << 4`), max 1,048,575 (`0` = `Level.zero`) |
| Level Hash Table | `0x0600_0000` | 8 MiB | Open-addressing `u32` slots, dynamic mask `0xFFFF`..`0x1FFFFF` |
| Expr Arena | `0x0680_0000` | 512 MiB | 32 B/node (`id << 5`), max 16,777,215 (`0` = NULL, valid `>= 1`) |
| Expr Hash Table | `0x2680_0000` | 128 MiB | Open-addressing `u32` slots, dynamic mask `0x3FFFF`..`0x1FFFFFF` |
| Aux List Arena | `0x2E80_0000` | 64 MiB | Bump-allocated `u32` arrays, OOM guard `0x327F_FFF0` |
| Decl Arena | `0x3280_0000` | 32 MiB | 64 B/decl (`id << 6`), max 524,287 (`0` = NULL, valid `>= 1`) |
| Env Hash Table | `0x3480_0000` | 8 MiB | Open-addressing `u32` slots (`NameId -> DeclId`), mask `0xFFFF`..`0x1FFFFF` |
| WHNF Cache | `0x3500_0000` | 16 MiB | 2-way, 524,288 sets × 2 × 16 B (`epoch, key, val, flags`) |
| InferType Cache | `0x3600_0000` | 16 MiB | 1,048,576 entries × 16 B (`lctx_gen, expr, type, epoch`) |
| IsDefEq Cache | `0x3700_0000` | 16 MiB | 2-way, 524,288 sets × 2 × 16 B (`epoch, e1, e2, res`) |
| Subst Cache | `0x3800_0000` | 16 MiB | 1,048,576 entries × 16 B (`tag_epoch, e, arg, res`) |
| Local Context (`lctx`) | `0x3900_0000` | 16 MiB | 16 B/entry (`fvar_id << 4`: `+0 type, +4 val, +8 name, +12 binfo`) |
| Work Stack A | `0x3A00_0000` | 16 MiB | Iterative stack for `instantiate`/`lift`/`abstract` & `whnf` spine |
| Work Stack B | `0x3B00_0000` | 16 MiB | Iterative stack for `is_def_eq` & `infer_type` |
| IO ID Maps & Scratch | `0x3C00_0000` | 96 MiB | Name map (`0x3C00_0000`), Level map (`0x3C80_0000`), Expr map (`0x3CC0_0000`), NDJSON scratch (`0x40C0_0000`) |
| Stream Input Buffer | `0x4200_0000` | 32 MiB | `0x4200_0000..0x43FF_FFF0` streaming stdin line buffer |
| 64-Bit Expansion Headroom | `0x4400_0000` | 960 MiB | Unmapped until touched; zero Wasm32 ceiling |

---

## 4. Node Binary Layouts

### Name Node (16 B, `r15 + 0x02000000 + (id << 4)`)
- `+0`: `tag` (`0=Anon, 1=Str, 2=Num`)
- `+4`: `parent` (`NameId`)
- `+8`: `payload` (`str_off` for `Str`, `num` for `Num`)
- `+12`: `hash`

### Level Node (16 B, `r15 + 0x05000000 + (id << 4)`)
- `+0`: `tag` (`0=Zero, 1=Succ, 2=Max, 3=IMax, 4=Param`)
- `+4`: `a` (`l` / `l1` / `name`)
- `+8`: `b` (`l2` for `Max`/`IMax`)
- `+12`: `hash`

### Expr Node (32 B, `r15 + 0x06800000 + (id << 5)`)
- `+0`: `tag` (`0=BVar, 1=FVar, 2=Sort, 3=Const, 4=App, 5=Lam, 6=Forall, 7=Let, 8=LitNat, 9=LitStr, 10=Proj, 11=MData`)
- `+4`: `a`, `+8`: `b`, `+12`: `c`, `+16`: `d`
- `+20`: `hash`
- `+24`: `loose_bvar_range` (`0` = closed)
- `+28`: `flags` (bit 0: `has_fvar`, bit 1: `has_level_param`)

### Decl Node (64 B, `r15 + 0x32800000 + (id << 6)`)
- `+0`: `kind` (`1=Axiom, 2=Def, 3=Thm, 4=Opaque, 5=Quot, 6=Inductive, 7=Constructor, 8=Recursor`)
- `+4`: `name` (`NameId`)
- `+8`: `lparams_off` (Aux byte offset), `+12`: `lparams_len`
- `+16`: `type` (`ExprId`), `+20`: `value` (`ExprId`), `+24`: `hints` (`0=Opaque, 1=Abbrev, >=2=Regular(h=hints-1)`)
- `+28..+60`: `extra1..extra8` (inductive/constructor/recursor/quot metadata)

---

## 5. Error Codes

| Code | Name | Meaning |
| :--- | :--- | :--- |
| `0` | `ERR_OK` | Success |
| `1` | `ERR_OOM` | Arena / buffer full |
| `2` | `ERR_UNKNOWN_CONST` | Constant not found in environment |
| `3` | `ERR_TYPE_MISMATCH` | Expected type not def-eq to inferred type |
| `4` | `ERR_NOT_A_FUNCTION` | Application head does not have `Forall` type |
| `5` | `ERR_NOT_A_SORT` | Expected a `Sort` |
| `6` | `ERR_LEVEL_MISMATCH` | Universe level arity or constraint mismatch |
| `7` | `ERR_LOOSE_BVAR` | Unbound de Bruijn variable |
| `8` | `ERR_DUPLICATE_DECL` | Constant already in environment |
| `9` | `ERR_INVALID_IND` | Inductive positivity, universe, or recursor error |
| `10` | `ERR_INVALID_PROJ` | Invalid projection (incl. `Proj`-from-`Prop` soundness rejection) |
| `11` | `ERR_INVALID_QUOT` | Invalid quotient declaration |
| `12` | `ERR_MALFORMED_INPUT` | Malformed NDJSON input |
| `13` | `ERR_STACK_OVERFLOW` | Explicit work stack overflow |
| `99` | `ERR_CANARY` | Memory canary corruption detected |
