import Proofs.NdjsonEntry.VerifySkipWs

/-!
  `Proofs.NdjsonEntry.WasiStartDecode` — Wave 28 Track A4:
  Exact Zero-Axiom Real-Bytecode Decode of WASI Preview 1 `_start`
  (`GeneratedVerify.spec_362`, 591 B) into structured `List Wasm.TInstr` phases.
-/

namespace Proofs.NdjsonEntry

open Wasm Wasm.TypedDecode Generated.Vertical GeneratedVerify

-- =============================================================================
-- 1. WASI Import Function Indices (`wat/06_wasi.wat`)
-- =============================================================================

namespace WasiImportId
  def fd_read        : Nat := 0
  def fd_write       : Nat := 1
  def clock_time_get : Nat := 2
  def proc_exit      : Nat := 3
end WasiImportId

-- =============================================================================
-- 2. Exact Decoded `TInstr` Body of `_start` (`GeneratedVerify.spec_362`, 591 B)
-- =============================================================================

/-- Local variable types of `_start`: 11 × `i32`, 2 × `i64`, 2 × `i32`. -/
def wasiStartLocalTypes : List ValType :=
  [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32,
   .i64, .i64, .i32, .i32]

/-- Inner `\n`-scan loop body inside `_start` (calls `$ndj_process_line`, func 342). -/
def wasiStartScanLoopTInstrs : List TInstr :=
  [ .localGet 6, .localGet 7, .i32GeU, .brIf 1,
    .localGet 6, .i32Load8U 0 0, .i32Const 10, .i32Eq,
    .ifElse .empty
      [ .localGet 5, .localGet 6, .localGet 5, .i32Sub,
        .call FuncId.ndj_process_line, .localSet 9,
        .localGet 9, .i32Eqz,
        .ifElse .empty
          [ .call FuncId.check_canaries, .i32Eqz,
            .ifElse .empty
              [ .i32Const 99, .call VerifyFuncId.wasi_fail ]
              [ .call FuncId.get_error, .call VerifyFuncId.wasi_fail ],
            .ret ]
          [],
        .localGet 6, .i32Const 1, .i32Add, .localSet 6,
        .localGet 6, .localSet 5,
        .br 1 ]
      [],
    .localGet 6, .i32Const 1, .i32Add, .localSet 6,
    .br 0 ]

/-- Main 256 KiB WASI `fd_read` + `\n`-scan + `memory.copy` tail-shift loop body. -/
def wasiStartReadLoopTInstrs : List TInstr :=
  [ .i32Const 0x01FFFFF0, .localGet 0, .i32Sub, .localSet 1,
    .localGet 1, .i32Eqz,
    .ifElse .empty
      [ .i32Const 1, .localGet 0, .i32Const 0x01FFFFF0,
        .call FuncId.set_error, .i32Const 1, .call VerifyFuncId.wasi_fail, .ret ]
      [],
    .i32Const 262144, .localSet 2,
    .localGet 1, .localGet 2, .i32LtU,
    .ifElse .empty [ .localGet 1, .localSet 2 ] [],
    .i32Const 0x00000100, .i32Const 0x42000000, .localGet 0, .i32Add, .i32Store 2 0,
    .i32Const 0x00000104, .localGet 2, .i32Store 2 0,
    .i32Const 0x00000108, .i32Const 0, .i32Store 2 0,
    .i32Const 0, .i32Const 0x00000100, .i32Const 1, .i32Const 0x00000108,
    .call WasiImportId.fd_read, .localSet 3,
    .localGet 3, .i32Const 0, .i32Ne,
    .ifElse .empty
      [ .i32Const 98, .localGet 3, .localGet 0,
        .call FuncId.set_error, .i32Const 98, .call VerifyFuncId.wasi_fail, .ret ]
      [],
    .i32Const 0x00000108, .i32Load 2 0, .localSet 4,
    .localGet 4, .i32Eqz, .brIf 1,
    .i32Const 0x42000000, .localSet 5,
    .i32Const 0x42000000, .localGet 0, .i32Add, .localSet 6,
    .localGet 6, .localGet 4, .i32Add, .localSet 7,
    .block .empty [ .loop .empty wasiStartScanLoopTInstrs ],
    .localGet 7, .localGet 5, .i32Sub, .localSet 8,
    .localGet 8, .i32Const 0, .i32GtU,
    .localGet 5, .i32Const 0x42000000, .i32Ne, .i32And,
    .ifElse .empty
      [ .i32Const 0x42000000, .localGet 5, .localGet 8, .memoryCopy ]
      [],
    .localGet 8, .localSet 0,
    .br 0 ]

/-- Post-EOF phase of `_start`: final partial line, elapsed ms, canary check, stdout, `proc_exit`. -/
def wasiStartPostEofTInstrs : List TInstr :=
  [ .localGet 0, .i32Const 0, .i32GtU,
    .ifElse .empty
      [ .i32Const 0x42000000, .localGet 0, .call FuncId.ndj_process_line, .localSet 9,
        .localGet 9, .i32Eqz,
        .ifElse .empty
          [ .call FuncId.check_canaries, .i32Eqz,
            .ifElse .empty
              [ .i32Const 99, .call VerifyFuncId.wasi_fail ]
              [ .call FuncId.get_error, .call VerifyFuncId.wasi_fail ],
            .ret ]
          [] ]
      [],
    .i32Const 1, .i64Const 0, .i32Const 0x00000188, .call WasiImportId.clock_time_get, .drop,
    .i32Const 0x00000180, .i64Load 3 0, .localSet 11,
    .i32Const 0x00000188, .i64Load 3 0, .localSet 12,
    .localGet 12, .localGet 11, .i64GeU,
    .ifElse .empty
      [ .localGet 12, .localGet 11, .i64Sub, .i64Const 1000000, .i64DivU, .i32WrapI64, .localSet 13 ]
      [ .i32Const 0, .localSet 13 ],
    .call FuncId.check_canaries, .localSet 10,
    .localGet 10, .i32Const 1, .i32Eq,
    .ifElse .empty
      [ .i32Const 0x00000120, .i32Const 79, .i32Store8 0 0,
        .i32Const 0x00000121, .i32Const 75, .i32Store8 0 0,
        .i32Const 0x00000122, .i32Const 32, .i32Store8 0 0,
        .i32Const 0x00000123, .localSet 14,
        .localGet 14, .call FuncId.get_ndjson_decls_checked, .localGet 14,
        .call VerifyFuncId.wasi_fmt_u32, .i32Add, .localSet 14,
        .localGet 14, .i32Const 32, .i32Store8 0 0,
        .localGet 14, .i32Const 1, .i32Add, .i32Const 40, .i32Store8 0 0,
        .localGet 14, .i32Const 2, .i32Add, .localSet 14,
        .localGet 14, .localGet 13, .localGet 14,
        .call VerifyFuncId.wasi_fmt_u32, .i32Add, .localSet 14,
        .localGet 14, .i32Const 32, .i32Store8 0 0,
        .localGet 14, .i32Const 1, .i32Add, .i32Const 109, .i32Store8 0 0,
        .localGet 14, .i32Const 2, .i32Add, .i32Const 115, .i32Store8 0 0,
        .localGet 14, .i32Const 3, .i32Add, .i32Const 41, .i32Store8 0 0,
        .localGet 14, .i32Const 4, .i32Add, .i32Const 10, .i32Store8 0 0,
        .localGet 14, .i32Const 5, .i32Add, .localSet 14,
        .i32Const 1, .i32Const 0x00000120, .localGet 14, .i32Const 0x00000120, .i32Sub,
        .call VerifyFuncId.wasi_write_all,
        .i32Const 0, .call WasiImportId.proc_exit ]
      [ .i32Const 99, .call VerifyFuncId.wasi_fail ] ]

/-- Complete decoded `TInstr` body of WASI Preview 1 `_start` (`GeneratedVerify.spec_362`). -/
def verifyWasiStartTInstrs : List TInstr :=
  [ .i32Const 1, .i64Const 0, .i32Const 0x00000180, .call WasiImportId.clock_time_get, .drop,
    .call FuncId.kernel_init,
    .call FuncId.ndj_stream_init,
    .i32Const 0, .localSet 0,
    .block .empty [ .loop .empty wasiStartReadLoopTInstrs ] ] ++
  wasiStartPostEofTInstrs

set_option maxRecDepth 8192 in
/-- **Zero-Axiom Exact Real-Bytecode Decode of WASI `_start` (`GeneratedVerify.spec_362`, 591 B)**. -/
theorem decode_verify_wasi_start :
    TypedDecode.decodeTypedBody GeneratedVerify.spec_362.rawBytes =
      some ⟨wasiStartLocalTypes, verifyWasiStartTInstrs⟩ := by
  rw [← decodeTypedBodyFast_eq]
  rfl

end Proofs.NdjsonEntry
