# Internal WAT ABI & Binary Export Format (`lean-asm`)

All 4 tracks compile into a single Wasm module. Functions below are the exact cross-track contract.

## Error Codes (stored at `0x0000`, returned as `0` or `-1` where specified)
- `0` = `ERR_OK`
- `1` = `ERR_OOM` (arena full)
- `2` = `ERR_UNKNOWN_CONST`
- `3` = `ERR_TYPE_MISMATCH`
- `4` = `ERR_NOT_A_FUNCTION`
- `5` = `ERR_NOT_A_SORT`
- `6` = `ERR_LEVEL_MISMATCH`
- `7` = `ERR_LOOSE_BVAR`
- `8` = `ERR_DUPLICATE_DECL`
- `9` = `ERR_INVALID_IND` (positivity, universe, or recursor error)
- `10` = `ERR_INVALID_PROJ`
- `11` = `ERR_INVALID_QUOT`
- `12` = `ERR_MALFORMED_INPUT`
- `13` = `ERR_STACK_OVERFLOW`

---

## Track 0 (`wat/00_header.wat`) — Shared Helpers & Globals
- `(export "memory" (memory 0))`
- `$kernel_init()` — resets all arena pointers, zeroes hash tables, initializes `Name.anonymous` (0) and `Level.zero` (0), writes all region canaries.
- `$check_canaries() -> i32` — returns `1` if all canaries intact, `0` otherwise.
- `$set_error(code: i32, a: i32, b: i32)`
- `$get_error() -> i32`
- `$aux_alloc(count_u32: i32) -> i32` — allocates `count_u32` `u32` slots in Aux List Arena, returns byte offset.
- `$str_intern(src_ptr: i32, len: i32) -> i32` — copies UTF-8 bytes into String Arena, returns byte offset.
- `$bump_cache_epoch()` — increments `$g_cache_epoch` (invalidates epoch-tagged caches in O(1)).
- `$lctx_push(name: i32, type: i32, val: i32, binfo: i32) -> i32` — pushes local entry, returns `fvar_id`.
- `$lctx_pop()` — pops top local entry.

---

## Track 1 (`wat/01_core.wat`) — Arenas, Hash-Consing, Levels, Substitution
- **Names**:
  - `$name_mk_str(parent: i32, str_off: i32) -> i32` (`NameId`)
  - `$name_mk_num(parent: i32, num: i32) -> i32` (`NameId`)
- **Levels**:
  - `$level_mk_succ(l: i32) -> i32`
  - `$level_mk_max(l1: i32, l2: i32) -> i32`
  - `$level_mk_imax(l1: i32, l2: i32) -> i32`
  - `$level_mk_param(name: i32) -> i32`
  - `$level_normalize(l: i32) -> i32`
  - `$level_is_zero(l: i32) -> i32` (0/1)
  - `$level_is_nonzero(l: i32) -> i32` (0/1)
  - `$level_is_geq(l1: i32, l2: i32) -> i32` (0/1: is `l1 >= l2` for all assignments?)
  - `$level_is_equiv(l1: i32, l2: i32) -> i32` (0/1)
  - `$level_subst(l: i32, params_off: i32, args_off: i32, len: i32) -> i32`
- **Exprs (hash-consed, `ExprId >= 1`)**:
  - `$expr_mk_bvar(idx: i32) -> i32`
  - `$expr_mk_fvar(fvar_id: i32) -> i32`
  - `$expr_mk_sort(lvl: i32) -> i32`
  - `$expr_mk_const(name: i32, lvls_off: i32, lvls_len: i32) -> i32`
  - `$expr_mk_app(fn: i32, arg: i32) -> i32`
  - `$expr_mk_lam(name: i32, dom: i32, body: i32, binfo: i32) -> i32`
  - `$expr_mk_forall(name: i32, dom: i32, body: i32, binfo: i32) -> i32`
  - `$expr_mk_let(name: i32, ty: i32, val: i32, body: i32) -> i32`
  - `$expr_mk_lit_nat(lo: i32, hi: i32) -> i32`
  - `$expr_mk_lit_nat_big(limbs_off: i32, num_limbs: i32) -> i32` (normalizes to inline 64-bit if `<= 2` limbs; else stores `a=limbs_off, c=num_limbs`)
  - `$expr_mk_lit_str(str_off: i32) -> i32`
  - `$expr_mk_proj(sname: i32, idx: i32, expr: i32) -> i32`
  - `$expr_mk_mdata(inner: i32) -> i32`
- **Arbitrary-Precision `Nat` Arithmetic (on `LitNat` `ExprId`s, returning `LitNat` `ExprId` or `0`/`1` for predicates)**:
  - `$nat_is_zero(e: i32) -> i32`
  - `$nat_succ(e: i32) -> i32`
  - `$nat_pred(e: i32) -> i32`
  - `$nat_add(e1: i32, e2: i32) -> i32`
  - `$nat_sub(e1: i32, e2: i32) -> i32` (saturating at 0)
  - `$nat_mul(e1: i32, e2: i32) -> i32`
  - `$nat_div(e1: i32, e2: i32) -> i32` (`div(_, 0) = 0`)
  - `$nat_mod(e1: i32, e2: i32) -> i32` (`mod(a, 0) = a`)
  - `$nat_pow(e1: i32, e2: i32) -> i32` (returns `0` if exponent > 65536)
  - `$nat_gcd(e1: i32, e2: i32) -> i32`
  - `$nat_beq(e1: i32, e2: i32) -> i32`
  - `$nat_ble(e1: i32, e2: i32) -> i32`
  - `$nat_land(e1: i32, e2: i32) -> i32`
  - `$nat_lor(e1: i32, e2: i32) -> i32`
  - `$nat_xor(e1: i32, e2: i32) -> i32`
  - `$nat_shift_left(e1: i32, e2: i32) -> i32`
  - `$nat_shift_right(e1: i32, e2: i32) -> i32`
- **Expr Operations**:
  - `$expr_instantiate1(e: i32, subst: i32) -> i32` (substitutes `BVar(0) -> subst` and shifts down)
  - `$expr_instantiate_rev(e: i32, args_ptr: i32, n: i32) -> i32` (substitutes `BVar(0)..BVar(n-1)` from `args[n-1]..args[0]`)
  - `$expr_abstract1(e: i32, fvar_id: i32) -> i32` (replaces `FVar(fvar_id)` with `BVar(0)`, lifting loose bvars)
  - `$expr_lift_bvars(e: i32, start: i32, delta: i32) -> i32`
  - `$expr_subst_levels(e: i32, params_off: i32, args_off: i32, len: i32) -> i32`

---

## Track 2 (`wat/02_reduce.wat`) — Reduction & Definitional Equality
- `$whnf(e: i32) -> i32` — full WHNF (beta, zeta, delta, iota/recursor, Nat lit, proj, Quot.lift, mdata)
- `$whnf_core(e: i32) -> i32` — WHNF without delta unfolding (beta, zeta, iota, proj, Quot.lift, mdata)
- `$is_def_eq(e1: i32, e2: i32) -> i32` — returns `1` if definitionally equal, `0` otherwise (includes lazy delta, proof irrelevance, eta, K-like reduction, memoization)
- `$is_prop(e: i32) -> i32` — returns `1` if `type_of(e)` reduces to `Sort(0)`

---

## Track 3 (`wat/03_checker.wat`) — Type Checker & Environment
- `$env_find(name: i32) -> i32` — returns `DeclId` (`0` if not found)
- `$env_insert(decl_id: i32) -> i32` — returns `1` on success, `0` if duplicate
- `$infer_type(e: i32) -> i32` — returns `ExprId` of inferred type, or `0` on error (sets error code)
- `$ensure_sort(e: i32) -> i32` — reduces `e` to `Sort(u)` and returns `LevelId` (`-1` on error)
- `$add_axiom(name: i32, lparams_off: i32, lparams_len: i32, type: i32) -> i32` (`1`=ok, `0`=err)
- `$add_def(name: i32, lparams_off: i32, lparams_len: i32, type: i32, val: i32, hints: i32) -> i32`
- `$add_thm(name: i32, lparams_off: i32, lparams_len: i32, type: i32, val: i32) -> i32`
- `$add_opaque(name: i32, lparams_off: i32, lparams_len: i32, type: i32, val: i32) -> i32`
- `$add_quot() -> i32` — registers `Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`
- `$add_inductive(name: i32, lparams_off: i32, lparams_len: i32, num_params: i32, type: i32, ctors_off: i32, num_ctors: i32, is_rec: i32) -> i32`
  - `ctors_off` points to `num_ctors` pairs `[ctor_name: u32, ctor_type: ExprId]` in Aux List Arena.
  - Validates strict positivity, universe constraints, registers Inductive, Constructors, and Recursor (with iota rules and K-rule flag).
- `$add_mutual_inductive(lparams_off: i32, lparams_len: i32, num_params: i32, inds_off: i32, num_inds: i32, is_rec: i32) -> i32`
  - `inds_off` points to `num_inds` 16-byte records `[ind_name: u32, ind_type: ExprId, ctors_off: u32, num_ctors: u32]` in Aux List Arena.
  - Validates mutual strict positivity, universe constraints, large-elimination rules (`Prop` subsingletons), and registers all Inductives, Constructors, and Recursors.

---

## Track 4 (`wat/04_io.wat`) — Binary Format & Public Wasm Exports

### Compact Binary Export Format (written by host at `0x0300_0000`)
Header: `[magic: u32 = 0x4C45414E ("LEAN")][version: u32 = 1][num_cmds: u32]`
Followed by `num_cmds` records, each starting with `[opcode: u32]`:
- `1 = NAME_STR`: `[idx: u32][parent_idx: u32][str_len: u32][utf8 bytes padded to 4B]`
- `2 = NAME_NUM`: `[idx: u32][parent_idx: u32][num: u32]`
- `3 = LVL_SUCC`: `[idx: u32][l: u32]`
- `4 = LVL_MAX`: `[idx: u32][l1: u32][l2: u32]`
- `5 = LVL_IMAX`: `[idx: u32][l1: u32][l2: u32]`
- `6 = LVL_PARAM`: `[idx: u32][name_idx: u32]`
- `10 = EXPR_BVAR`: `[idx: u32][de_bruijn: u32]`
- `11 = EXPR_SORT`: `[idx: u32][lvl_idx: u32]`
- `12 = EXPR_CONST`: `[idx: u32][name_idx: u32][n_lvls: u32][lvl_idx_0 ...]`
- `13 = EXPR_APP`: `[idx: u32][fn_idx: u32][arg_idx: u32]`
- `14 = EXPR_LAM`: `[idx: u32][name_idx: u32][binfo: u32][dom_idx: u32][body_idx: u32]`
- `15 = EXPR_FORALL`: `[idx: u32][name_idx: u32][binfo: u32][dom_idx: u32][body_idx: u32]`
- `16 = EXPR_LET`: `[idx: u32][name_idx: u32][ty_idx: u32][val_idx: u32][body_idx: u32]`
- `17 = EXPR_LIT_NAT`: `[idx: u32][lo: u32][hi: u32]`
- `18 = EXPR_LIT_STR`: `[idx: u32][str_len: u32][utf8 bytes padded to 4B]`
- `19 = EXPR_PROJ`: `[idx: u32][sname_idx: u32][field_idx: u32][expr_idx: u32]`
- `20 = EXPR_MDATA`: `[idx: u32][inner_idx: u32]`
- `21 = EXPR_LIT_NAT_BIG`: `[idx: u32][num_limbs: u32][limb_0 ... limb_{n-1}]`
- `30 = DECL_AXIOM`: `[name_idx: u32][ty_idx: u32][n_lp: u32][lp_name_idx_0 ...]`
- `31 = DECL_DEF`: `[name_idx: u32][ty_idx: u32][val_idx: u32][hints: u32][n_lp: u32][lp_0 ...]`
- `32 = DECL_THM`: `[name_idx: u32][ty_idx: u32][val_idx: u32][n_lp: u32][lp_0 ...]`
- `33 = DECL_OPAQUE`: `[name_idx: u32][ty_idx: u32][val_idx: u32][n_lp: u32][lp_0 ...]`
- `34 = DECL_QUOT`: (no payload)
- `35 = DECL_IND`: `[name_idx: u32][ty_idx: u32][num_params: u32][is_rec: u32][n_lp: u32][lp_0 ...][n_ctors: u32][(ctor_name_idx, ctor_ty_idx) ...]`
- `36 = DECL_MUTUAL_IND`: `[num_params: u32][is_rec: u32][n_lp: u32][lp_0 ...][num_inds: u32]` followed by `num_inds` records of `[ind_name_idx: u32][ind_ty_idx: u32][n_ctors: u32][(ctor_name_idx, ctor_ty_idx) ...]`
- `37 = DECL_VERIFY_EXISTS`: `[name_idx: u32]` (verifies `$env_find(name) != 0`, used for redundant `#CTOR`/`#REC` in `lean4export`)

### Public Exports (in `wat/04_io.wat`)
- `(export "kernel_init" (func $kernel_init))`
- `(export "check_binary" (func $check_binary))` — `(param $byte_len i32) (result i32)` (`1`=all decls valid, `0`=error)
- `(export "check_canaries" (func $check_canaries))`
- `(export "get_error" (func $get_error))`
- Plus debug/unit-test exports for Track 1–3 entry points (`name_mk_str`, `level_mk_*`, `level_is_geq`, `expr_mk_*`, `expr_instantiate1`, `whnf`, `is_def_eq`, `infer_type`, `add_axiom`, `add_def`, `add_inductive`, etc.).
