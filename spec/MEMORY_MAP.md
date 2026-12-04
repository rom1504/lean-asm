# Linear Memory Map (`lean-asm`)

Total initial Wasm linear memory: **64 MiB** (`1024` pages of 64 KiB, `0x0000_0000` .. `0x03FF_FFFF`).
All multi-byte integers are little-endian `u32` (`i32` in WAT).

## 1. Region Layout & Canaries

Every major region is preceded by a 4-byte canary word (`0xDEADBEEF`) at `region_base - 4` (for regions `>= 0x0001_0000`).
`$check_canaries() -> i32` returns `1` if all canaries are intact, `0` if any was overwritten.

| Region | Base | End (excl.) | Size | Notes |
| :--- | :--- | :--- | :--- | :--- |
| Reserved / Error / Stats | `0x0000_0000` | `0x0001_0000` | 64 KiB | `0x0000`: err_code, `0x0004`: err_a, `0x0008`: err_b, `0x0010..0x003F`: stats |
| String Arena | `0x0001_0000` | `0x0020_0000` | ~2 MiB | 4-byte aligned `[u32 len][utf8 bytes...]` |
| Name Arena | `0x0020_0000` | `0x0040_0000` | 2 MiB | 16 B/node, max 131,072 (`NameId = 0` is `anonymous`) |
| Name Hash Table | `0x0040_0000` | `0x0060_0000` | 2 MiB | 524,288 `u32` slots (mask `0x7FFFF`, empty = `0`; interned `NameId >= 1`) |
| Level Arena | `0x0060_0000` | `0x0080_0000` | 2 MiB | 16 B/node, max 131,072 (`LevelId = 0` is `zero`) |
| Level Hash Table | `0x0080_0000` | `0x00A0_0000` | 2 MiB | 524,288 `u32` slots (mask `0x7FFFF`, empty = `0`; interned `LevelId >= 1`) |
| Expr Arena | `0x00A0_0000` | `0x01A0_0000` | 16 MiB | 32 B/node, max 524,288 (`ExprId = 0` is NULL; valid `>= 1`) |
| Expr Hash Table | `0x01A0_0000` | `0x01E0_0000` | 4 MiB | 1,048,576 `u32` slots (mask `0xFFFFF`, empty = `0`) |
| Aux List Arena | `0x01E0_0000` | `0x0200_0000` | 2 MiB | Bump-allocated `u32` arrays (level lists, lparams, ctor/rec lists) |
| Decl Arena | `0x0200_0000` | `0x0220_0000` | 2 MiB | 64 B/decl, max 32,768 (`DeclId = 0` is NULL; valid `>= 1`) |
| Env Hash Table | `0x0220_0000` | `0x0240_0000` | 2 MiB | 524,288 `u32` slots (`NameId -> DeclId`, mask `0x7FFFF`, empty = `0`) |
| WHNF Cache | `0x0240_0000` | `0x0250_0000` | 1 MiB | 65,536 entries × 16 B: `[expr_id, result_id, epoch, 0]` (mask `0xFFFF`) |
| InferType Cache | `0x0250_0000` | `0x0260_0000` | 1 MiB | 65,536 entries × 16 B: `[expr_id, lctx_sp, type_id, epoch]` (mask `0xFFFF`) |
| IsDefEq Cache | `0x0260_0000` | `0x0270_0000` | 1 MiB | 65,536 entries × 16 B: `[e1, e2, res_plus_1, epoch]` (mask `0xFFFF`) |
| Subst Cache | `0x0270_0000` | `0x0280_0000` | 1 MiB | 65,536 entries × 16 B: `[expr_id, offset, result_id, epoch]` (mask `0xFFFF`) |
| Local Context (`lctx`) | `0x0280_0000` | `0x02A0_0000` | 2 MiB | 16 B/entry (`fvar_id >= 1`, `addr = LCTX_BASE + (fvar_id << 4)`) |
| Work Stack A | `0x02A0_0000` | `0x02C0_0000` | 2 MiB | Explicit stack for `instantiate`/`lift`/`abstract` & `whnf` spine |
| Work Stack B | `0x02C0_0000` | `0x02E0_0000` | 2 MiB | Explicit stack for `is_def_eq` & `infer_type` |
| IO Scratch / ID Maps | `0x02E0_0000` | `0x0300_0000` | 2 MiB | Export file index -> internal `NameId`/`LevelId`/`ExprId` maps |
| Input Buffer | `0x0300_0000` | `0x0400_0000` | 16 MiB | Host writes binary export payload here before calling `$check_binary` |

## 2. Node Binary Layouts

### Name Node (16 bytes, `addr = 0x0020_0000 + (id << 4)`)
- `+0`: `tag` (`0 = Anon`, `1 = Str`, `2 = Num`)
- `+4`: `parent` (`NameId`)
- `+8`: `payload` (String Arena byte offset for `Str`; `u32` value for `Num`; `0` for `Anon`)
- `+12`: `hash` (`u32`)

### Level Node (16 bytes, `addr = 0x0060_0000 + (id << 4)`)
- `+0`: `tag` (`0 = Zero`, `1 = Succ`, `2 = Max`, `3 = IMax`, `4 = Param`)
- `+4`: `a` (child `LevelId` for `Succ`/`Max`/`IMax`; `NameId` for `Param`; `0` for `Zero`)
- `+8`: `b` (second child `LevelId` for `Max`/`IMax`; `0` otherwise)
- `+12`: `hash` (`u32`)

### Expr Node (32 bytes, `addr = 0x00A0_0000 + (id << 5)`, `id >= 1`)
- `+0`: `tag`:
  - `0 = BVar` (`a = index`)
  - `1 = FVar` (`a = fvar_id` in `lctx`)
  - `2 = Sort` (`a = LevelId`)
  - `3 = Const` (`a = NameId`, `b = aux_levels_off`, `c = levels_len`)
  - `4 = App` (`a = fn ExprId`, `b = arg ExprId`)
  - `5 = Lam` (`a = binder_name`, `b = domain ExprId`, `c = body ExprId`, `d = binder_info`)
  - `6 = ForallE` (`a = binder_name`, `b = domain ExprId`, `c = body ExprId`, `d = binder_info`)
  - `7 = LetE` (`a = decl_name`, `b = type ExprId`, `c = value ExprId`, `d = body ExprId`)
  - `8 = LitNat` (`a = u32 low`, `b = u32 high`)
  - `9 = LitStr` (`a = string_offset`)
  - `10 = Proj` (`a = struct_name`, `b = field_idx`, `c = struct_expr ExprId`)
  - `11 = MData` (`a = inner ExprId`)
- `+4`: `a` (`u32`)
- `+8`: `b` (`u32`)
- `+12`: `c` (`u32`)
- `+16`: `d` (`u32`)
- `+20`: `hash` (`u32`)
- `+24`: `loose_bvar_range` (`u32`: `0` = closed; else strictly `> max_loose_bvar`)
- `+28`: `flags` (`u32`: bit 0 = `has_fvar`)

### Decl Node (64 bytes, `addr = 0x0200_0000 + (id << 6)`, `id >= 1`)
- `+0`: `kind` (`1=Axiom, 2=Def, 3=Thm, 4=Opaque, 5=Quot, 6=Induct, 7=Ctor, 8=Rec`)
- `+4`: `name` (`NameId`)
- `+8`: `lparams_off` (byte offset in Aux List Arena)
- `+12`: `lparams_len` (`u32`)
- `+16`: `type` (`ExprId`)
- `+20`: `value` (`ExprId` for Def/Thm/Opaque; `ind_name NameId` for Ctor/Rec)
- `+24`: `hints` (Def: height `u32`, `0`=opaque, `0xFFFFFFFF`=abbrev; Induct: `num_params`; Ctor: `ctor_idx`; Rec: `num_params`)
- `+28`: `extra1` (Induct: `num_indices`; Ctor: `num_params`; Rec: `num_indices`)
- `+32`: `extra2` (Induct: `num_ctors`; Ctor: `num_fields`; Rec: `num_motives`)
- `+36`: `extra3` (Induct: `ctors_off` in Aux; Rec: `num_minors`)
- `+40`: `extra4` (Induct: `flags` bit0=rec, bit1=refl, bit2=unsafe, bit3=k_rule; Rec: `rules_off` in Aux)
- `+44`: `extra5` (Rec: `num_rules`; Ctor: `ind_decl_id`)
- `+48`: `extra6` (Rec: `k_rule` flag)
- `+52..+63`: reserved

### Recursor Rule Entry (in Aux List Arena, 12 bytes each = 3 `u32`s)
- `+0`: `ctor_name` (`NameId`)
- `+4`: `num_fields` (`u32`)
- `+8`: `rhs` (`ExprId`)

### Local Context Entry (16 bytes, `addr = 0x0280_0000 + (fvar_id << 4)`, `fvar_id >= 1`)
- `+0`: `type` (`ExprId`)
- `+4`: `value` (`ExprId`, `0` if local binder without value, non-zero for `let` local)
- `+8`: `name` (`NameId`)
- `+12`: `binder_info` (`u32`)
