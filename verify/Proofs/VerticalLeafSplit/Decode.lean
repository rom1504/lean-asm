import Proofs.VerticalCore
import Proofs.ByteSteps

namespace Proofs.VerticalLeaf

open Wasm Kernel Spec Generated.Vertical Proofs.VerticalCore Proofs.ByteSteps

-- =============================================================================
-- 1. Exact Decoded ASTs (Proved by `rfl`!)
-- =============================================================================

theorem decode_stat_inc : Decode.decodeBody rawBody_stat_inc = some {
    numLocals := 0,
    instrs := [.localGet 0, .localGet 0, .i32Load 2 0, .i32Const 1, .i32Add, .i32Store 2 0] } := rfl

theorem decode_lctx_get_type : Decode.decodeBody rawBody_lctx_get_type = some {
    numLocals := 0,
    instrs := [.i32Const 0x39000000, .localGet 0, .i32Const 4, .i32Shl, .i32Add, .i32Load 2 0] } := rfl

theorem decode_chk_decl_addr : Decode.decodeBody rawBody_chk_decl_addr = some {
    numLocals := 0,
    instrs := [.i32Const 0x32800000, .localGet 0, .i32Const 6, .i32Shl, .i32Add] } := rfl

theorem decode_chk_name_hash : Decode.decodeBody rawBody_chk_name_hash = some {
    numLocals := 1,
    instrs := [.i32Const 0x0200000C, .localGet 0, .i32Const 4, .i32Shl, .i32Add, .i32Load 2 0,
               .localSet 1, .localGet 1, .localGet 0, .i32Xor, .i32Const 0x9E3779B1, .i32Mul] } := rfl

def ctxGetInstrs : List Instr :=
  [.globalGet 6, .i32Eqz,
   .ifElse .empty [.i32Const 0, .ret] [],
   .i32Const 48, .i32Load 2 0, .globalGet 6, .i32Eq,
   .i32Const 52, .i32Load 2 0, .globalGet 11, .i32Eq, .i32And,
   .ifElse .empty [.i32Const 44, .i32Load 2 0, .ret] [],
   .globalGet 7]

theorem decode_r2_ctx_get : Decode.decodeBody rawBody_r2_ctx_get = some ⟨0, ctxGetInstrs⟩ := rfl

def r2CtxForInstrs : List Instr :=
  [.globalGet 6, .i32Eqz,
   .ifElse .empty [.i32Const 0, .ret] [],
   .localGet 0, .call FuncId.r2_expr_flags, .i32Const 1, .i32ShrU, .localSet 1,
   .localGet 1,
   .ifElse .empty
     [.localGet 1, .globalGet 6, .i32LeU,
      .ifElse .empty [.localGet 1, .i32Const 2, .i32Shl, .i32Load 2 0x39C00000, .ret] [],
      .globalGet 7, .ret]
     [],
   .i32Const 0x06800014, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0, .i32Eqz,
   .ifElse .empty [.call FuncId.r2_ctx_get, .ret] [],
   .i32Const 0]

theorem decode_r2_ctx_for : Decode.decodeBody rawBody_r2_ctx_for = some ⟨1, r2CtxForInstrs⟩ := rfl

theorem decode_expr_get_has_lp : Decode.decodeBody rawBody_expr_get_has_lp = some {
    numLocals := 0,
    instrs := [.localGet 0, .i32Const 3, .i32ShrU, .i32Load8U 0 0x62000000,
               .localGet 0, .i32Const 7, .i32And, .i32ShrU, .i32Const 1, .i32And] } := rfl

theorem decode_cache_epoch_valid : Decode.decodeBody rawBody_cache_epoch_valid = some {
    numLocals := 0,
    instrs := [.localGet 0, .globalGet 11, .i32Const 1, .i32Shl, .i32Eq,
               .localGet 0, .globalGet 12, .i32Const 1, .i32Shl, .i32Const 1, .i32Or, .i32Eq,
               .i32Or] } := rfl

theorem decode_cache_epoch_for : Decode.decodeBody rawBody_cache_epoch_for = some {
    numLocals := 1,
    instrs := [.globalGet 13, .localSet 2,
               .localGet 0, .localGet 2, .i32LtU,
               .localGet 1, .localGet 2, .i32LtU, .i32And,
               .ifElse .empty [.globalGet 11, .i32Const 1, .i32Shl, .ret] [],
               .globalGet 12, .i32Const 1, .i32Shl, .i32Const 1, .i32Or] } := rfl

def exprFieldInstrs (base : UInt32) : List Instr :=
  [.i32Const base, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]

theorem decode_r2_expr_flags : Decode.decodeBody rawBody_r2_expr_flags = some ⟨0, exprFieldInstrs 0x0680001C⟩ := rfl

theorem decode_chk_expr_tag : Decode.decodeBody rawBody_chk_expr_tag = some ⟨0, exprFieldInstrs 0x06800000⟩ := rfl
theorem decode_chk_expr_a : Decode.decodeBody rawBody_chk_expr_a = some ⟨0, exprFieldInstrs 0x06800004⟩ := rfl
theorem decode_chk_expr_b : Decode.decodeBody rawBody_chk_expr_b = some ⟨0, exprFieldInstrs 0x06800008⟩ := rfl
theorem decode_chk_expr_c : Decode.decodeBody rawBody_chk_expr_c = some ⟨0, exprFieldInstrs 0x0680000C⟩ := rfl
theorem decode_chk_expr_d : Decode.decodeBody rawBody_chk_expr_d = some ⟨0, exprFieldInstrs 0x06800010⟩ := rfl
theorem decode_chk_expr_loose_bvar : Decode.decodeBody rawBody_chk_expr_loose_bvar = some ⟨0, exprFieldInstrs 0x06800018⟩ := rfl
theorem decode_chk_expr_flags : Decode.decodeBody rawBody_chk_expr_flags = some ⟨0, exprFieldInstrs 0x0680001C⟩ := rfl

def setErrorInstrs : List Instr :=
  [.i32Const 0, .i32Load 2 0, .i32Eqz, .localGet 0, .i32Eqz, .i32Or,
   .ifElse .empty [.i32Const 0, .localGet 0, .i32Store 2 0,
                   .i32Const 4, .localGet 1, .i32Store 2 0,
                   .i32Const 8, .localGet 2, .i32Store 2 0] []]

theorem decode_set_error : Decode.decodeBody rawBody_set_error = some ⟨0, setErrorInstrs⟩ := rfl

def chkIsClosedInstrs : List Instr :=
  [.localGet 0, .i32Eqz,
   .ifElse .empty [.i32Const 12, .i32Const 0, .i32Const 0, .call FuncId.set_error, .i32Const 0, .ret] [],
   .localGet 0, .call FuncId.chk_expr_loose_bvar,
   .ifElse .empty [.i32Const 7, .localGet 0, .localGet 0, .call FuncId.chk_expr_loose_bvar, .call FuncId.set_error, .i32Const 0, .ret] [],
   .localGet 0, .call FuncId.chk_expr_flags, .i32Const 1, .i32And,
   .ifElse .empty [.i32Const 7, .localGet 0, .i32Const 1, .call FuncId.set_error, .i32Const 0, .ret] [],
   .i32Const 1]

theorem decode_chk_is_closed : Decode.decodeBody rawBody_chk_is_closed = some ⟨0, chkIsClosedInstrs⟩ := rfl

def chkInferCacheGetInstrs : List Instr :=
  [.localGet 0, .i32Const 0x9E3779B1, .i32Mul,
   .localGet 1, .i32Const 0x85EBCA6B, .i32Mul, .i32Xor, .localSet 2,
   .i32Const 0x36000000,
   .localGet 2, .localGet 2, .i32Const 16, .i32ShrU, .i32Xor,
   .i32Const 0x3FFF, .i32And, .i32Const 4, .i32Shl, .i32Add, .localSet 3,
   .localGet 3, .i32Load 2 0, .localGet 0, .i32Eq,
   .ifElse .empty
     [.localGet 3, .i32Load 2 4, .localGet 1, .i32Eq,
      .localGet 3, .i32Load 2 12, .call FuncId.cache_epoch_valid, .i32And,
      .ifElse .empty
        [.localGet 3, .i32Load 2 8, .localSet 4,
         .localGet 4, .i32Const 0, .i32GeS, .globalGet 41, .i32Or,
         .ifElse .empty [.localGet 4, .i32Const 0x7FFFFFFF, .i32And, .ret] []]
        []]
     [],
   .i32Const 0]

theorem decode_chk_infer_cache_get :
    Decode.decodeBody rawBody_chk_infer_cache_get = some ⟨3, chkInferCacheGetInstrs⟩ := rfl

def chkInferCachePutInstrs : List Instr :=
  [.localGet 0, .i32Const 0x9E3779B1, .i32Mul,
   .localGet 1, .i32Const 0x85EBCA6B, .i32Mul, .i32Xor, .localSet 3,
   .i32Const 0x36000000,
   .localGet 3, .localGet 3, .i32Const 16, .i32ShrU, .i32Xor,
   .i32Const 0x3FFF, .i32And, .i32Const 4, .i32Shl, .i32Add, .localSet 4,
   .localGet 4, .localGet 0, .i32Store 2 0,
   .localGet 4, .localGet 1, .i32Store 2 4,
   .localGet 4, .localGet 2, .globalGet 41, .i32Const 31, .i32Shl, .i32Or, .i32Store 2 8,
   .localGet 4, .localGet 0, .localGet 2, .call FuncId.cache_epoch_for, .i32Store 2 12]

theorem decode_chk_infer_cache_put :
    Decode.decodeBody rawBody_chk_infer_cache_put = some ⟨2, chkInferCachePutInstrs⟩ := rfl


end Proofs.VerticalLeaf
