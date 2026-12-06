import Wasm.Eval
import Generated.KernelBytes

/-!
  `Kernel` — Mechanical binding of `build/lean_kernel_wasi.wasm` raw bytecode
  to `Wasm.Decode` and `Wasm.Eval`, plus arena/canary layout constants.
-/

namespace Kernel

open Wasm Generated

/-- Linear memory size declared in `wat/00_header.wat`: 23,552 pages = 1,472 MiB = `0x5C000000`. -/
def memSizeBytes : Nat := 23552 * 65536

/-- Aux List Arena bounds (`wat/00_header.wat`): `[0x2E800000 .. 0x327FFFF0]`, canary at `0x327FFFFC`. -/
def auxArenaStart : Nat := 0x2E800000
def auxArenaLimit : Nat := 0x327FFFF0
def auxCanaryPre  : UInt32 := 0x2E7FFFFC
def auxCanaryPost : UInt32 := 0x327FFFFC

/-- Local Context (lctx) Arena bounds (`wat/00_header.wat`): `[0x39000000 .. 0x39FFFFF0]`, canaries at `0x38FFFFFC` & `0x39FFFFFC`. -/
def lctxArenaStart : Nat := 0x39000000
def lctxMaxEntries : Nat := 1048570
def lctxCanaryPre  : UInt32 := 0x38FFFFFC
def lctxCanaryPost : UInt32 := 0x39FFFFFC

/-- Error record region `[0x0000 .. 0x000B]` (3 `u32` words: code, a, b). -/
def errorRegionEnd : Nat := 0x0000000C

/-- All 17 canary word addresses written by `$write_canaries` in `wat/00_header.wat`. -/
def canaryAddrs : List UInt32 := [
  0x0000FFFC, 0x01FFFFFC, 0x03FFFFFC, 0x04FFFFFC,
  0x05FFFFFC, 0x067FFFFC, 0x2E7FFFFC, 0x327FFFFC,
  0x347FFFFC, 0x34FFFFFC, 0x38FFFFFC, 0x39FFFFFC,
  0x3AFFFFFC, 0x3BFFFFFC, 0x41FFFFFC, 0x53FFFFFC,
  0x5BFFFFFC
]

/-- Module environment populated with the exact raw bytecode from `build/lean_kernel_wasi.wasm`. -/
def kernelEnv : ModuleEnv := fun fidx =>
  if fidx == FuncId.set_error then
    some { numParams := 3, numResults := 0, rawBytes := rawBody_set_error }
  else if fidx == FuncId.cache_epoch_for then
    some { numParams := 2, numResults := 1, rawBytes := rawBody_cache_epoch_for }
  else if fidx == FuncId.cache_epoch_valid then
    some { numParams := 1, numResults := 1, rawBytes := rawBody_cache_epoch_valid }
  else if fidx == FuncId.aux_alloc then
    some { numParams := 1, numResults := 1, rawBytes := rawBody_aux_alloc }
  else if fidx == FuncId.lctx_push then
    some { numParams := 4, numResults := 1, rawBytes := rawBody_lctx_push }
  else if fidx == FuncId.lctx_pop then
    some { numParams := 0, numResults := 0, rawBytes := rawBody_lctx_pop }
  else if fidx == FuncId.level_is_zero then
    some { numParams := 1, numResults := 1, rawBytes := rawBody_level_is_zero }
  else if fidx == FuncId.hash_mix then
    some { numParams := 2, numResults := 1, rawBytes := rawBody_hash_mix }
  else if fidx == FuncId.u32_max then
    some { numParams := 2, numResults := 1, rawBytes := rawBody_u32_max }
  else
    none

/-- Sanity check: `Wasm.Decode.decodeBody` succeeds on every extracted function body. -/
theorem decode_set_error_isSome : (Decode.decodeBody rawBody_set_error).isSome = true := by rfl
theorem decode_cache_epoch_for_isSome : (Decode.decodeBody rawBody_cache_epoch_for).isSome = true := by rfl
theorem decode_cache_epoch_valid_isSome : (Decode.decodeBody rawBody_cache_epoch_valid).isSome = true := by rfl
theorem decode_aux_alloc_isSome : (Decode.decodeBody rawBody_aux_alloc).isSome = true := by rfl
theorem decode_lctx_push_isSome : (Decode.decodeBody rawBody_lctx_push).isSome = true := by rfl
theorem decode_lctx_pop_isSome : (Decode.decodeBody rawBody_lctx_pop).isSome = true := by rfl
theorem decode_level_is_zero_isSome : (Decode.decodeBody rawBody_level_is_zero).isSome = true := by rfl
theorem decode_hash_mix_isSome : (Decode.decodeBody rawBody_hash_mix).isSome = true := by rfl
theorem decode_u32_max_isSome : (Decode.decodeBody rawBody_u32_max).isSome = true := by rfl

end Kernel
