import Kernel
import Generated.DeepKernelBytes
import Generated.VerticalBytes

namespace Proofs.LevelOrder

open Wasm Kernel Generated Generated.Deep

-- =============================================================================
-- 2. Exact Decoded ASTs from Real Extracted Wasm32 Bytecode (Proved by `rfl`!)
-- =============================================================================

/-- Decoded instruction chunks of `$level_is_geq_core` (511 bytes, func idx 40). -/
def geqCoreChunk1 : List Instr := [
  .localGet 0, .localGet 1, .i32Eq,
  .ifElse .empty [.i32Const 1, .ret] [],
  .localGet 1, .i32Eqz,
  .ifElse .empty [.i32Const 1, .ret] [],
  .i32Const 0x05000000, .localGet 0, .i32Const 4, .i32Shl, .i32Add, .localSet 2,
  .i32Const 0x05000000, .localGet 1, .i32Const 4, .i32Shl, .i32Add, .localSet 3,
  .localGet 2, .i32Load 2 0, .localSet 4,
  .localGet 3, .i32Load 2 0, .localSet 5
]

/-- Chunk 2: Succ/Succ stripping + Max right-split. -/
def geqCoreChunk2 : List Instr := [
  .localGet 4, .i32Const 1, .i32Eq, .localGet 5, .i32Const 1, .i32Eq, .i32And,
  .ifElse .empty [
    .localGet 2, .i32Const 4, .i32Add, .i32Load 2 0,
    .localGet 3, .i32Const 4, .i32Add, .i32Load 2 0,
    .call Deep.FuncId.level_is_geq_core, .ret
  ] [],
  .localGet 5, .i32Const 2, .i32Eq,
  .ifElse .empty [
    .localGet 0, .localGet 3, .i32Const 4, .i32Add, .i32Load 2 0,
    .call Deep.FuncId.level_is_geq_core, .i32Eqz,
    .ifElse .empty [.i32Const 0, .ret] [],
    .localGet 0, .localGet 3, .i32Const 8, .i32Add, .i32Load 2 0,
    .call Deep.FuncId.level_is_geq_core, .ret
  ] []
]

/-- Chunk 3: Wave 13 `Succ^o2(max(a, b))` right-distribution rule. -/
def geqCoreChunk3 : List Instr := [
  .localGet 5, .i32Const 1, .i32Eq,
  .ifElse .empty [
    .localGet 1, .call Generated.FuncId.level_get_base, .localSet 7,
    .i32Const 0x05000000, .localGet 7, .i32Const 4, .i32Shl, .i32Add, .localSet 10,
    .localGet 10, .i32Load 2 0, .i32Const 2, .i32Eq,
    .ifElse .empty [
      .localGet 1, .call Generated.FuncId.level_get_offset, .localSet 9,
      .localGet 0,
      .localGet 10, .i32Const 4, .i32Add, .i32Load 2 0, .localGet 9, .call Deep.FuncId.level_mk_succ_n,
      .call Deep.FuncId.level_is_geq_core, .i32Eqz,
      .ifElse .empty [.i32Const 0, .ret] [],
      .localGet 0,
      .localGet 10, .i32Const 8, .i32Add, .i32Load 2 0, .localGet 9, .call Deep.FuncId.level_mk_succ_n,
      .call Deep.FuncId.level_is_geq_core, .ret
    ] []
  ] []
]

/-- Chunk 4: `IMax` right-rules (`IMax/IMax` + `l1 ≥ x2 ∧ l1 ≥ y2`). -/
def geqCoreChunk4 : List Instr := [
  .localGet 5, .i32Const 3, .i32Eq,
  .ifElse .empty [
    .localGet 4, .i32Const 3, .i32Eq,
    .ifElse .empty [
      .localGet 2, .i32Const 4, .i32Add, .i32Load 2 0,
      .localGet 3, .i32Const 4, .i32Add, .i32Load 2 0,
      .call Deep.FuncId.level_is_geq_core,
      .localGet 2, .i32Const 8, .i32Add, .i32Load 2 0,
      .localGet 3, .i32Const 8, .i32Add, .i32Load 2 0,
      .call Deep.FuncId.level_is_geq_core,
      .i32And,
      .ifElse .empty [.i32Const 1, .ret] []
    ] [],
    .localGet 0, .localGet 3, .i32Const 4, .i32Add, .i32Load 2 0,
    .call Deep.FuncId.level_is_geq_core,
    .localGet 0, .localGet 3, .i32Const 8, .i32Add, .i32Load 2 0,
    .call Deep.FuncId.level_is_geq_core,
    .i32And,
    .ifElse .empty [.i32Const 1, .ret] []
  ] []
]

/-- Chunk 5: `Max` left-split and `IMax` left-reduction. -/
def geqCoreChunk5 : List Instr := [
  .localGet 4, .i32Const 2, .i32Eq,
  .ifElse .empty [
    .localGet 2, .i32Const 4, .i32Add, .i32Load 2 0, .localGet 1,
    .call Deep.FuncId.level_is_geq_core,
    .ifElse .empty [.i32Const 1, .ret] [],
    .localGet 2, .i32Const 8, .i32Add, .i32Load 2 0, .localGet 1,
    .call Deep.FuncId.level_is_geq_core, .ret
  ] [],
  .localGet 4, .i32Const 3, .i32Eq,
  .ifElse .empty [
    .localGet 2, .i32Const 8, .i32Add, .i32Load 2 0, .localGet 1,
    .call Deep.FuncId.level_is_geq_core, .ret
  ] []
]

/-- Chunk 6: Base/offset comparison + `o1 > 0` base & left `Succ^o1(max)` distribution + fallback `0`. -/
def geqCoreChunk6 : List Instr := [
  .localGet 0, .call Generated.FuncId.level_get_base, .localSet 6,
  .localGet 0, .call Generated.FuncId.level_get_offset, .localSet 8,
  .localGet 1, .call Generated.FuncId.level_get_base, .localSet 7,
  .localGet 1, .call Generated.FuncId.level_get_offset, .localSet 9,
  .localGet 6, .localGet 7, .i32Eq,
  .ifElse .empty [.localGet 8, .localGet 9, .i32GeU, .ret] [],
  .localGet 7, .i32Eqz,
  .ifElse .empty [
    .localGet 8, .localGet 9, .i32GeU,
    .ifElse .empty [.i32Const 1, .ret] []
  ] [],
  .localGet 8, .i32Const 0, .i32GtU,
  .ifElse .empty [
    .localGet 6, .localGet 1, .call Deep.FuncId.level_is_geq_core,
    .ifElse .empty [.i32Const 1, .ret] [],
    .i32Const 0x05000000, .localGet 6, .i32Const 4, .i32Shl, .i32Add, .localSet 10,
    .localGet 10, .i32Load 2 0, .i32Const 2, .i32Eq,
    .ifElse .empty [
      .localGet 10, .i32Const 4, .i32Add, .i32Load 2 0, .localGet 8, .call Deep.FuncId.level_mk_succ_n,
      .localGet 1, .call Deep.FuncId.level_is_geq_core,
      .ifElse .empty [.i32Const 1, .ret] [],
      .localGet 10, .i32Const 8, .i32Add, .i32Load 2 0, .localGet 8, .call Deep.FuncId.level_mk_succ_n,
      .localGet 1, .call Deep.FuncId.level_is_geq_core, .ret
    ] []
  ] [],
  .i32Const 0
]

def levelIsGeqCoreInstrs : List Instr :=
  geqCoreChunk1 ++ geqCoreChunk2 ++ geqCoreChunk3 ++ geqCoreChunk4 ++ geqCoreChunk5 ++ geqCoreChunk6

set_option maxRecDepth 4096 in
/-- Exact decoded AST of `$level_is_geq_core` (511 bytes) from `build/lean_kernel_wasi.wasm` (proved by `rfl`). -/
theorem decode_level_is_geq_core :
    Decode.decodeBody rawBody_level_is_geq_core = some {
      numLocals := 9
      instrs := levelIsGeqCoreInstrs
    } := by rfl

def levelIsGeqInstrs : List Instr := [
  .localGet 0, .localGet 1, .i32Eq,
  .ifElse .empty [.i32Const 1, .ret] [],
  .localGet 1, .i32Eqz,
  .ifElse .empty [.i32Const 1, .ret] [],
  .localGet 0, .call Deep.FuncId.level_normalize,
  .localGet 1, .call Deep.FuncId.level_normalize,
  .call Deep.FuncId.level_is_geq_core
]

/-- Exact decoded AST of `$level_is_geq` (32 bytes) from `build/lean_kernel_wasi.wasm` (proved by `rfl`). -/
theorem decode_level_is_geq :
    Decode.decodeBody rawBody_level_is_geq = some {
      numLocals := 0
      instrs := levelIsGeqInstrs
    } := by rfl

def levelIsEquivInstrs : List Instr := [
  .localGet 0, .localGet 1, .i32Eq,
  .ifElse .empty [.i32Const 1, .ret] [],
  .localGet 0, .call Deep.FuncId.level_normalize, .localSet 2,
  .localGet 1, .call Deep.FuncId.level_normalize, .localSet 3,
  .localGet 2, .localGet 3, .i32Eq,
  .ifElse .empty [.i32Const 1, .ret] [],
  .localGet 2, .localGet 3, .call Deep.FuncId.level_is_geq_core, .i32Eqz,
  .ifElse .empty [.i32Const 0, .ret] [],
  .localGet 3, .localGet 2, .call Deep.FuncId.level_is_geq_core
]

/-- Exact decoded AST of `$level_is_equiv` (57 bytes) from `build/lean_kernel_wasi.wasm` (proved by `rfl`). -/
theorem decode_level_is_equiv :
    Decode.decodeBody rawBody_level_is_equiv = some {
      numLocals := 2
      instrs := levelIsEquivInstrs
    } := by rfl


def levelMkSuccNLoopBody : List Instr := [
  .localGet 1, .i32Eqz, .brIf 1,
  .localGet 0, .call Deep.FuncId.level_mk_succ, .localSet 0,
  .localGet 1, .i32Const 1, .i32Sub, .localSet 1,
  .br 0
]

def levelMkSuccNInstrs : List Instr := [
  .block .empty [.loop .empty levelMkSuccNLoopBody],
  .localGet 0
]

theorem decode_level_mk_succ_n :
    Decode.decodeBody rawBody_level_mk_succ_n = some {
      numLocals := 0
      instrs := levelMkSuccNInstrs
    } := by rfl


-- =============================================================================
-- 8. Wave 20 Track 1 (L0): Direct Real-Bytecode Discharge of `$level_mk_succ`
--    (func 30, 10 bytes) & `$level_normalize` (func 39, 242 bytes) over `ByteMem`
-- =============================================================================

/-- Exact decoded AST of `$level_mk_succ` (func 30, 10 bytes, proved by `rfl`). -/
def levelMkSuccInstrs : List Instr :=
  [.i32Const 1, .localGet 0, .i32Const 0, .call Generated.Vertical.FuncId.level_intern]

theorem decode_level_mk_succ :
    Decode.decodeBody Generated.Vertical.rawBody_level_mk_succ = some ⟨0, levelMkSuccInstrs⟩ := rfl

/-- Exact decoded AST of `$level_normalize` (func 39, 242 bytes, proved by `rfl`). -/
def levelNormalizeInstrs : List Instr := [
  .localGet 0, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
  .i32Const 0x05000000, .localGet 0, .i32Const 4, .i32Shl, .i32Add, .localSet 1,
  .localGet 1, .i32Load 2 0, .localSet 2,
  .localGet 2, .i32Const 4, .i32Eq, .ifElse .empty [.localGet 0, .ret] [],
  .localGet 1, .i32Const 4, .i32Add, .i32Load 2 0, .localSet 3,
  .localGet 2, .i32Const 1, .i32Eq, .ifElse .empty [
    .localGet 3, .call Deep.FuncId.level_normalize, .localSet 5,
    .localGet 5, .localGet 3, .i32Eq, .ifElse .empty [.localGet 0, .ret] [],
    .localGet 5, .call Generated.Vertical.FuncId.level_mk_succ, .ret
  ] [],
  .localGet 1, .i32Const 8, .i32Add, .i32Load 2 0, .localSet 4,
  .localGet 2, .i32Const 2, .i32Eq, .ifElse .empty [
    .localGet 3, .call Deep.FuncId.level_normalize, .localGet 4, .call Deep.FuncId.level_normalize, .call Generated.Vertical.FuncId.level_mk_max, .ret
  ] [],
  .localGet 4, .call Deep.FuncId.level_normalize, .localSet 6,
  .localGet 6, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
  .localGet 6, .call Generated.Vertical.FuncId.level_is_nonzero, .ifElse .empty [
    .localGet 3, .call Deep.FuncId.level_normalize, .localGet 6, .call Generated.Vertical.FuncId.level_mk_max, .ret
  ] [],
  .localGet 3, .call Deep.FuncId.level_normalize, .localSet 5,
  .i32Const 0x05000000, .localGet 6, .i32Const 4, .i32Shl, .i32Add, .localSet 7,
  .localGet 7, .i32Load 2 0, .localSet 8,
  .localGet 8, .i32Const 2, .i32Eq, .ifElse .empty [
    .localGet 5, .localGet 7, .i32Const 4, .i32Add, .i32Load 2 0, .call Generated.Vertical.FuncId.level_mk_imax, .call Deep.FuncId.level_normalize,
    .localGet 5, .localGet 7, .i32Const 8, .i32Add, .i32Load 2 0, .call Generated.Vertical.FuncId.level_mk_imax, .call Deep.FuncId.level_normalize,
    .call Generated.Vertical.FuncId.level_mk_max, .ret
  ] [],
  .localGet 8, .i32Const 3, .i32Eq, .ifElse .empty [
    .localGet 5, .localGet 7, .i32Const 8, .i32Add, .i32Load 2 0, .call Generated.Vertical.FuncId.level_mk_imax, .call Deep.FuncId.level_normalize,
    .localGet 6, .call Generated.Vertical.FuncId.level_mk_max, .ret
  ] [],
  .localGet 5, .localGet 6, .call Generated.Vertical.FuncId.level_mk_imax
]

set_option maxRecDepth 8192 in
theorem decode_level_normalize :
    Decode.decodeBody rawBody_level_normalize = some ⟨8, levelNormalizeInstrs⟩ := rfl


end Proofs.LevelOrder
