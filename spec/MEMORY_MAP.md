# Linear Memory Map (`lean-asm` — Wave 5 Mathlib-Scale 1.06 GiB Wasm32 Layout)

Total initial Wasm32 linear memory: **1,088 MiB** (`17,408` pages of 64 KiB, `0x0000_0000` .. `0x43FF_FFFF`).
Linux demand-paging only faults in pages actually written, so small exports (`Init.Prelude`) stay ~50 MiB RSS while full `Init` (332 MiB) and Mathlib slices scale seamlessly up to **16.7M `Expr`s** and **524k `Decl`s**.

## 1. Region Layout & Canaries

Every major region is preceded by a 4-byte canary word (`0xDEADBEEF`) at `region_base - 4` (for regions `>= 0x0001_0000`).
`$check_canaries() -> i32` returns `1` if all 16 canaries are intact, `0` if any was overwritten.

| Region | Base | End (excl.) | Size | Capacity / Mask (strictly below canary at `end - 4`) |
| :--- | :--- | :--- | :--- | :--- |
| Reserved / Error / Stats / WASI | `0x0000_0000` | `0x0001_0000` | 64 KiB | `0x0000`: err, `0x0010..0x003F`: stats/flags, `0x0100..`: WASI iov/buf |
| String Arena | `0x0001_0000` | `0x0200_0000` | ~32 MiB | 4B-aligned `[u32 len][utf8...]`, OOM guard `0x01FF_FFF0` |
| Name Arena | `0x0200_0000` | `0x0400_0000` | 32 MiB | 16 B/node, max **2,097,151** (`NameId = 0` is `anonymous`) |
| Name Hash Table | `0x0400_0000` | `0x0500_0000` | 16 MiB | **4,194,303** `u32` slots (`0..0x3FFFFE`, empty = `0`) |
| Level Arena | `0x0500_0000` | `0x0600_0000` | 16 MiB | 16 B/node, max **1,048,575** (`LevelId = 0` is `zero`) |
| Level Hash Table | `0x0600_0000` | `0x0680_0000` | 8 MiB | **2,097,151** `u32` slots (`0..0x1FFFFE`, empty = `0`) |
| Expr Arena | `0x0680_0000` | `0x2680_0000` | 512 MiB | 32 B/node, max **16,777,215** (`ExprId = 0` is NULL; valid `>= 1`) |
| Expr Hash Table | `0x2680_0000` | `0x2E80_0000` | 128 MiB | **33,554,431** `u32` slots (`0..0x1FFFFFE`, empty = `0`) |
| Aux List Arena | `0x2E80_0000` | `0x3280_0000` | 64 MiB | Bump-allocated `u32` arrays, OOM guard `0x327F_FFF0` |
| Decl Arena | `0x3280_0000` | `0x3480_0000` | 32 MiB | 64 B/decl, max **524,287** (`DeclId = 0` is NULL; valid `>= 1`) |
| Env Hash Table | `0x3480_0000` | `0x3500_0000` | 8 MiB | **2,097,151** `u32` slots (`NameId -> DeclId`, `0..0x1FFFFE`, empty = `0`) |
| WHNF Cache | `0x3500_0000` | `0x3600_0000` | 16 MiB | 2-way, **524,287** sets × 2 ways × 16 B (`set 0..0x7FFFE`) |
| InferType Cache | `0x3600_0000` | `0x3700_0000` | 16 MiB | **1,048,575** entries × 16 B (`0..0xFFFFE`) |
| IsDefEq Cache | `0x3700_0000` | `0x3800_0000` | 16 MiB | 2-way, **524,287** sets × 2 ways × 16 B (`set 0..0x7FFFE`) |
| Subst Cache | `0x3800_0000` | `0x3900_0000` | 16 MiB | **1,048,575** entries × 16 B (`0..0xFFFFE`) |
| Local Context (`lctx`) | `0x3900_0000` | `0x3A00_0000` | 16 MiB | 16 B/entry, max **1,048,574** locals (`fvar_id >= 1`) |
| Work Stack A | `0x3A00_0000` | `0x3B00_0000` | 16 MiB | Explicit stack for `instantiate`/`lift`/`abstract` & `whnf` spine (guard `0x3AFF_FFF0`) |
| Work Stack B | `0x3B00_0000` | `0x3C00_0000` | 16 MiB | Explicit stack for `is_def_eq` & `infer_type` (guard `0x3BFF_FFF0`) |
| IO Scratch / ID Maps | `0x3C00_0000` | `0x4200_0000` | 96 MiB | Name map (`0x3C00_0000`, 2M `u32`s), Level map (`0x3C80_0000`, 1M `u32`s), Expr map (`0x3CC0_0000`, 16M `u32`s), Temp scratch (`0x40C0_0000..0x41FF_FFF0`, 20 MiB) |
| Input / Stream Buffer | `0x4200_0000` | `0x4400_0000` | 32 MiB | Binary payload (`04_io.wat`) or streaming NDJSON line buffer (`06_wasi.wat` / `05_ndjson.wat`) |

## 2. Node Binary Layouts (Unchanged from Wave 1–4)

- **Name Node (16 B)**: `addr = 0x0200_0000 + (id << 4)` (`+0 tag, +4 parent, +8 payload, +12 hash`)
- **Level Node (16 B)**: `addr = 0x0500_0000 + (id << 4)` (`+0 tag, +4 a, +8 b, +12 hash`)
- **Expr Node (32 B)**: `addr = 0x0680_0000 + (id << 5)` (`+0 tag, +4 a, +8 b, +12 c, +16 d, +20 hash, +24 loose_bvar_range, +28 flags`)
- **Decl Node (64 B)**: `addr = 0x3280_0000 + (id << 6)` (`+0 kind, +4 name, +8 lparams_off, +12 lparams_len, +16 type, +20 value, +24 hints, +28..+48 extra1..6`)
- **Local Context Entry (16 B)**: `addr = 0x3900_0000 + (fvar_id << 4)` (`+0 type, +4 value, +8 name, +12 binder_info`)
