import Wasm.Eval
import Generated.KernelBytes

/-!
  `Kernel` — Mechanical binding of `build/lean_kernel_wasi.wasm` raw bytecode
  to `Wasm.Decode` and `Wasm.Eval`, plus arena/canary layout constants.
-/

namespace Kernel

open Wasm Generated

/-- Linear memory size declared in `wat/00_header.wat`: 32,768 pages = 2,048 MiB = `0x80000000`. -/
def memSizeBytes : Nat := 32768 * 65536

/-- String Arena bounds (`wat/00_header.wat`): `[0x00010000 .. 0x01FFFFF0]`, canaries at `0x0000FFFC` & `0x01FFFFFC`. -/
def strArenaStart : Nat := 0x00010000
def strArenaLimit : Nat := 0x01FFFFF0

/-- Level Arena bounds (`wat/01_core.wat`): `[0x05000000 .. 0x05FFFFF0]`, 16 bytes/node (`id < 1048574`). -/
def levelArenaStart : Nat := 0x05000000
def levelMaxEntries : Nat := 1048574

/-- Aux List Arena bounds (`wat/00_header.wat`): `[0x5C000000 .. 0x61FFFFF0]`, canaries at `0x5BFFFFFC` & `0x61FFFFFC`. -/
def auxArenaStart : Nat := 0x5C000000
def auxArenaLimit : Nat := 0x61FFFFF0
def auxCanaryPre  : UInt32 := 0x5BFFFFFC
def auxCanaryPost : UInt32 := 0x61FFFFFC

/-- `expr_has_lp` 1-bit-per-ExprId bitset (`wat/01_core.wat`): `[0x62000000 .. 0x627FFFFB]` (strictly below canary `0x627FFFFC`). -/
def exprHasLpStart : Nat := 0x62000000
def exprHasLpEnd   : Nat := 0x627FFFFC
def exprHasLpMaxId : Nat := 67108832

/-- Local Context (lctx) Arena bounds (`wat/00_header.wat`): `[0x39000000 .. 0x39FFFFF0]`, canaries at `0x38FFFFFC` & `0x39FFFFFC`. -/
def lctxArenaStart : Nat := 0x39000000
def lctxMaxEntries : Nat := 786430
def lctxCanaryPre  : UInt32 := 0x38FFFFFC
def lctxCanaryPost : UInt32 := 0x39FFFFFC

/-- Error record region `[0x0000 .. 0x000B]` (3 `u32` words: code, a, b). -/
def errorRegionEnd : Nat := 0x0000000C

/-- Magic sentinel value written to all 19 canary words (`0xDEADBEEF`). -/
def canaryMagic : UInt32 := 0xDEADBEEF

/-- All 19 canary word addresses written by `$write_canaries` in `wat/00_header.wat`. -/
def canaryAddrs : List UInt32 := [
  0x0000FFFC, 0x01FFFFFC, 0x03FFFFFC, 0x04FFFFFC,
  0x05FFFFFC, 0x067FFFFC, 0x327FFFFC, 0x347FFFFC,
  0x34FFFFFC, 0x38FFFFFC, 0x39FFFFFC, 0x3AFFFFFC,
  0x3BFFFFFC, 0x41FFFFFC, 0x53FFFFFC, 0x5BFFFFFC,
  0x61FFFFFC, 0x627FFFFC, 0x7FFFFFFC
]

/-- A byte-range write `[start, start + len)` is disjoint from all 17 canary words `[c, c + 4)`. -/
def rangeNotCanary (start len : Nat) : Prop :=
  ∀ c ∈ canaryAddrs, start + len ≤ c.toNat ∨ c.toNat + 4 ≤ start

/-- Unchecked 32-bit little-endian byte write helper (exact payload of `ByteMem.store32`). -/
def write32 (m : ByteMem) (addr val : UInt32) : ByteMem :=
  let b0 : UInt8 := (val &&& 0xFF).toUInt8
  let b1 : UInt8 := ((val >>> 8) &&& 0xFF).toUInt8
  let b2 : UInt8 := ((val >>> 16) &&& 0xFF).toUInt8
  let b3 : UInt8 := ((val >>> 24) &&& 0xFF).toUInt8
  { m with
    read8 := fun a =>
      if a == addr then b0
      else if a == addr + 1 then b1
      else if a == addr + 2 then b2
      else if a == addr + 3 then b3
      else m.read8 a
    writeLog := (addr.toNat, 4) :: m.writeLog
  }

/-- Unchecked 8-bit byte write helper (exact payload of `ByteMem.store8`). -/
def write8 (m : ByteMem) (addr val : UInt32) : ByteMem :=
  let b : UInt8 := (val &&& 0xFF).toUInt8
  { m with
    read8 := fun a => if a == addr then b else m.read8 a
    writeLog := (addr.toNat, 1) :: m.writeLog
  }

theorem load32_of_le (m : ByteMem) (addr : UInt32) (h : addr.toNat + 4 ≤ m.sizeBytes) :
    m.load32 addr = some (m.read32 addr) := by
  unfold ByteMem.load32 ByteMem.inBounds32; simp [h]

theorem load8U_of_le (m : ByteMem) (addr : UInt32) (h : addr.toNat + 1 ≤ m.sizeBytes) :
    m.load8U addr = some (m.read8 addr).toUInt32 := by
  unfold ByteMem.load8U ByteMem.inBounds8; simp [h]

theorem store32_of_le (m : ByteMem) (addr val : UInt32) (h : addr.toNat + 4 ≤ m.sizeBytes) :
    m.store32 addr val = some (write32 m addr val) := by
  unfold ByteMem.store32 ByteMem.inBounds32 write32; simp [h]

theorem store8_of_le (m : ByteMem) (addr val : UInt32) (h : addr.toNat + 1 ≤ m.sizeBytes) :
    m.store8 addr val = some (write8 m addr val) := by
  unfold ByteMem.store8 ByteMem.inBounds8 write8; simp [h]

theorem write32_sizeBytes (m : ByteMem) (addr val : UInt32) :
    (write32 m addr val).sizeBytes = m.sizeBytes := rfl

theorem write8_sizeBytes (m : ByteMem) (addr val : UInt32) :
    (write8 m addr val).sizeBytes = m.sizeBytes := rfl

theorem read32_write32_same (m : ByteMem) (addr val : UInt32)
    (hnoWrap : addr.toNat + 4 ≤ 2 ^ 32) :
    (write32 m addr val).read32 addr = val := by
  let m' : ByteMem := { m with sizeBytes := addr.toNat + 4 }
  have hs : m'.store32 addr val = some (write32 m' addr val) :=
    store32_of_le m' addr val (Nat.le_refl _)
  change (write32 m' addr val).read32 addr = val
  exact ByteMem.read32_store32_same hs hnoWrap

theorem read32_write32_disjoint (m : ByteMem) (addr val c : UInt32)
    (hnoWrapA : addr.toNat + 4 ≤ 2 ^ 32)
    (hnoWrapC : c.toNat + 4 ≤ 2 ^ 32)
    (hdisj : addr.toNat + 4 ≤ c.toNat ∨ c.toNat + 4 ≤ addr.toNat) :
    (write32 m addr val).read32 c = m.read32 c := by
  let m' : ByteMem := { m with sizeBytes := addr.toNat + 4 }
  have hs : m'.store32 addr val = some (write32 m' addr val) :=
    store32_of_le m' addr val (Nat.le_refl _)
  change (write32 m' addr val).read32 c = m'.read32 c
  exact ByteMem.read32_store32_disjoint hs hnoWrapA hnoWrapC hdisj

/-- Module environment populated with the exact raw bytecode from `build/lean_kernel_wasi.wasm`. -/
def kernelEnv : ModuleEnv := fun fidx =>
  if fidx == FuncId.set_error then
    some { numParams := 3, numResults := 0, rawBytes := rawBody_set_error }
  else if fidx == FuncId.get_error then
    some { numParams := 0, numResults := 1, rawBytes := rawBody_get_error }
  else if fidx == FuncId.clear_error then
    some { numParams := 0, numResults := 0, rawBytes := rawBody_clear_error }
  else if fidx == FuncId.write_canaries then
    some { numParams := 0, numResults := 0, rawBytes := rawBody_write_canaries }
  else if fidx == FuncId.check_canaries then
    some { numParams := 0, numResults := 1, rawBytes := rawBody_check_canaries }
  else if fidx == FuncId.bump_cache_epoch then
    some { numParams := 0, numResults := 0, rawBytes := rawBody_bump_cache_epoch }
  else if fidx == FuncId.cache_epoch_for then
    some { numParams := 2, numResults := 1, rawBytes := rawBody_cache_epoch_for }
  else if fidx == FuncId.cache_epoch_valid then
    some { numParams := 1, numResults := 1, rawBytes := rawBody_cache_epoch_valid }
  else if fidx == FuncId.aux_alloc then
    some { numParams := 1, numResults := 1, rawBytes := rawBody_aux_alloc }
  else if fidx == FuncId.aux_mark then
    some { numParams := 0, numResults := 1, rawBytes := rawBody_aux_mark }
  else if fidx == FuncId.aux_reclaim then
    some { numParams := 1, numResults := 0, rawBytes := rawBody_aux_reclaim }
  else if fidx == FuncId.str_intern then
    some { numParams := 2, numResults := 1, rawBytes := rawBody_str_intern }
  else if fidx == FuncId.lctx_push then
    some { numParams := 4, numResults := 1, rawBytes := rawBody_lctx_push }
  else if fidx == FuncId.lctx_pop then
    some { numParams := 0, numResults := 0, rawBytes := rawBody_lctx_pop }
  else if fidx == FuncId.lctx_get_type then
    some { numParams := 1, numResults := 1, rawBytes := rawBody_lctx_get_type }
  else if fidx == FuncId.lctx_get_val then
    some { numParams := 1, numResults := 1, rawBytes := rawBody_lctx_get_val }
  else if fidx == FuncId.expr_get_has_lp then
    some { numParams := 1, numResults := 1, rawBytes := rawBody_expr_get_has_lp }
  else if fidx == FuncId.expr_set_has_lp then
    some { numParams := 2, numResults := 0, rawBytes := rawBody_expr_set_has_lp }
  else if fidx == FuncId.level_is_zero then
    some { numParams := 1, numResults := 1, rawBytes := rawBody_level_is_zero }
  else if fidx == FuncId.level_is_nonzero then
    some { numParams := 1, numResults := 1, rawBytes := rawBody_level_is_nonzero }
  else if fidx == FuncId.level_mk_max then
    some { numParams := 2, numResults := 1, rawBytes := rawBody_level_mk_max }
  else if fidx == FuncId.level_mk_imax then
    some { numParams := 2, numResults := 1, rawBytes := rawBody_level_mk_imax }
  else if fidx == FuncId.level_get_base then
    some { numParams := 1, numResults := 1, rawBytes := rawBody_level_get_base }
  else if fidx == FuncId.level_get_offset then
    some { numParams := 1, numResults := 1, rawBytes := rawBody_level_get_offset }
  else if fidx == FuncId.lvl_list_eq then
    some { numParams := 3, numResults := 1, rawBytes := rawBody_lvl_list_eq }
  else if fidx == FuncId.hash_mix then
    some { numParams := 2, numResults := 1, rawBytes := rawBody_hash_mix }
  else if fidx == FuncId.u32_max then
    some { numParams := 2, numResults := 1, rawBytes := rawBody_u32_max }
  else
    none

/-- Sanity check: `Wasm.Decode.decodeBody` succeeds on every extracted function body. -/
theorem decode_set_error_isSome : (Decode.decodeBody rawBody_set_error).isSome = true := by rfl
theorem decode_get_error_isSome : (Decode.decodeBody rawBody_get_error).isSome = true := by rfl
theorem decode_clear_error_isSome : (Decode.decodeBody rawBody_clear_error).isSome = true := by rfl
set_option maxRecDepth 2048 in
theorem decode_write_canaries_isSome : (Decode.decodeBody rawBody_write_canaries).isSome = true := by rfl
set_option maxRecDepth 2048 in
theorem decode_check_canaries_isSome : (Decode.decodeBody rawBody_check_canaries).isSome = true := by rfl
theorem decode_bump_cache_epoch_isSome : (Decode.decodeBody rawBody_bump_cache_epoch).isSome = true := by rfl
theorem decode_cache_epoch_for_isSome : (Decode.decodeBody rawBody_cache_epoch_for).isSome = true := by rfl
theorem decode_cache_epoch_valid_isSome : (Decode.decodeBody rawBody_cache_epoch_valid).isSome = true := by rfl
theorem decode_aux_alloc_isSome : (Decode.decodeBody rawBody_aux_alloc).isSome = true := by rfl
theorem decode_aux_mark_isSome : (Decode.decodeBody rawBody_aux_mark).isSome = true := by rfl
theorem decode_aux_reclaim_isSome : (Decode.decodeBody rawBody_aux_reclaim).isSome = true := by rfl
theorem decode_str_intern_isSome : (Decode.decodeBody rawBody_str_intern).isSome = true := by rfl
set_option maxRecDepth 2048 in
theorem decode_lctx_push_isSome : (Decode.decodeBody rawBody_lctx_push).isSome = true := by rfl
theorem decode_lctx_pop_isSome : (Decode.decodeBody rawBody_lctx_pop).isSome = true := by rfl
theorem decode_lctx_get_type_isSome : (Decode.decodeBody rawBody_lctx_get_type).isSome = true := by rfl
theorem decode_lctx_get_val_isSome : (Decode.decodeBody rawBody_lctx_get_val).isSome = true := by rfl
theorem decode_expr_get_has_lp_isSome : (Decode.decodeBody rawBody_expr_get_has_lp).isSome = true := by rfl
theorem decode_expr_set_has_lp_isSome : (Decode.decodeBody rawBody_expr_set_has_lp).isSome = true := by rfl
theorem decode_level_is_zero_isSome : (Decode.decodeBody rawBody_level_is_zero).isSome = true := by rfl
theorem decode_level_is_nonzero_isSome : (Decode.decodeBody rawBody_level_is_nonzero).isSome = true := by rfl
theorem decode_level_mk_max_isSome : (Decode.decodeBody rawBody_level_mk_max).isSome = true := by rfl
theorem decode_level_mk_imax_isSome : (Decode.decodeBody rawBody_level_mk_imax).isSome = true := by rfl
theorem decode_level_get_base_isSome : (Decode.decodeBody rawBody_level_get_base).isSome = true := by rfl
theorem decode_level_get_offset_isSome : (Decode.decodeBody rawBody_level_get_offset).isSome = true := by rfl
theorem decode_lvl_list_eq_isSome : (Decode.decodeBody rawBody_lvl_list_eq).isSome = true := by rfl
theorem decode_hash_mix_isSome : (Decode.decodeBody rawBody_hash_mix).isSome = true := by rfl
theorem decode_u32_max_isSome : (Decode.decodeBody rawBody_u32_max).isSome = true := by rfl

end Kernel
