import Proofs.VerticalLeafSplit.Basic

namespace Proofs.VerticalMid

open Wasm Kernel Spec Generated.Vertical Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf

-- =============================================================================
-- 1. Exact Decoded ASTs (Proved by `rfl`!)
-- =============================================================================

def hashMixInstrs : List Instr :=
  [.localGet 0, .localGet 1, .i32Const 0x9E3779B1, .i32Mul, .i32Xor, .localSet 2,
   .localGet 2, .localGet 2, .i32Const 16, .i32ShrU, .i32Xor, .i32Const 0x85EBCA6B, .i32Mul, .localSet 2,
   .localGet 2, .localGet 2, .i32Const 13, .i32ShrU, .i32Xor]

theorem decode_hash_mix : Decode.decodeBody rawBody_hash_mix = some ⟨1, hashMixInstrs⟩ := rfl

def envFindLoopBody : List Instr :=
  [.localGet 3, .localGet 1, .i32GtU, .brIf 1,
   .i32Const 0x34800000, .localGet 2, .i32Const 2, .i32Shl, .i32Add, .i32Load 2 0, .localSet 4,
   .localGet 4, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
   .localGet 4, .call FuncId.chk_decl_addr, .i32Const 4, .i32Add, .i32Load 2 0, .localSet 5,
   .localGet 5, .localGet 0, .i32Eq, .ifElse .empty [.localGet 4, .ret] [],
   .localGet 2, .i32Const 1, .i32Add, .localGet 1, .i32And, .localSet 2,
   .localGet 3, .i32Const 1, .i32Add, .localSet 3,
   .br 0]

def envFindInstrs : List Instr :=
  [.globalGet 5, .i32Const 1, .i32LeU,
   .ifElse .empty [.i32Const 0xFFFF, .globalSet 40, .i32Const 0, .ret] [],
   .globalGet 40, .localSet 1,
   .localGet 0, .call FuncId.chk_name_hash, .localGet 1, .i32And, .localSet 2,
   .i32Const 0, .localSet 3,
   .block .empty [.loop .empty envFindLoopBody],
   .i32Const 0]

theorem decode_env_find : Decode.decodeBody rawBody_env_find = some ⟨5, envFindInstrs⟩ := rfl

def lparamsInnerBody : List Instr :=
  [.localGet 3, .localGet 1, .i32GeU, .brIf 1,
   .localGet 4, .localGet 0, .localGet 3, .i32Const 2, .i32Shl, .i32Add, .i32Load 2 0, .i32Eq,
   .ifElse .empty [.i32Const 6, .localGet 4, .localGet 3, .call FuncId.set_error, .i32Const 0, .ret] [],
   .localGet 3, .i32Const 1, .i32Add, .localSet 3,
   .br 0]

def lparamsOuterBody : List Instr :=
  [.localGet 2, .localGet 1, .i32GeU, .brIf 1,
   .localGet 0, .localGet 2, .i32Const 2, .i32Shl, .i32Add, .i32Load 2 0, .localSet 4,
   .localGet 2, .i32Const 1, .i32Add, .localSet 3,
   .block .empty [.loop .empty lparamsInnerBody],
   .localGet 2, .i32Const 1, .i32Add, .localSet 2,
   .br 0]

def chkLparamsUniqueInstrs : List Instr :=
  [.i32Const 0, .localSet 2,
   .block .empty [.loop .empty lparamsOuterBody],
   .i32Const 1]

theorem decode_chk_lparams_unique :
    Decode.decodeBody rawBody_chk_lparams_unique = some ⟨3, chkLparamsUniqueInstrs⟩ := rfl

set_option maxRecDepth 8192 in
theorem decode_chk_expr_lparams_ok_prefix :
    ∃ rest, Decode.decodeBody rawBody_chk_expr_lparams_ok = some ⟨8,
      [.localGet 0, .i32Eqz, .ifElse .empty [.i32Const 1, .ret] [],
       .localGet 0, .call FuncId.expr_get_has_lp, .i32Eqz, .ifElse .empty [.i32Const 1, .ret] []] ++ rest⟩ :=
  ⟨_, rfl⟩

def r2SubstLevelsInstrs : List Instr :=
  [.globalGet 3, .localSet 4,
   .globalGet 4, .localSet 5,
   .localGet 0, .localGet 1, .localGet 2, .localGet 3, .call FuncId.expr_subst_levels, .localSet 6,
   .globalGet 3, .localGet 4, .i32Eq,
   .ifElse .empty [.localGet 5, .globalSet 4] [],
   .localGet 6]

theorem decode_r2_subst_levels :
    Decode.decodeBody rawBody_r2_subst_levels = some ⟨3, r2SubstLevelsInstrs⟩ := rfl

set_option maxRecDepth 8192 in
theorem decode_expr_subst_levels_prefix :
    ∃ rest, Decode.decodeBody rawBody_expr_subst_levels = some ⟨16,
      [.localGet 3, .i32Eqz, .ifElse .empty [.localGet 0, .ret] [],
       .i32Const 0x06800000, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .localSet 4,
       .localGet 0, .call FuncId.expr_get_has_lp, .i32Eqz, .ifElse .empty [.localGet 0, .ret] []] ++ rest⟩ :=
  ⟨_, rfl⟩

theorem decode_level_mk_succ :
    Decode.decodeBody rawBody_level_mk_succ = some ⟨0, [.i32Const 1, .localGet 0, .i32Const 0, .call FuncId.level_intern]⟩ := rfl

set_option maxRecDepth 8192 in
theorem decode_level_intern_struct :
    ∃ allocBranch, Decode.decodeBody rawBody_level_intern = some ⟨7,
      [.localGet 0, .localGet 1, .call FuncId.hash_mix, .localSet 3,
       .localGet 3, .localGet 2, .call FuncId.hash_mix, .localSet 3,
       .globalGet 18, .localSet 4,
       .localGet 3, .localGet 4, .i32And, .localSet 5,
       .localGet 5, .i32Const 0x1FFFFF, .i32Eq,
       .ifElse .empty [.i32Const 0, .localSet 5] [],
       .loop .empty
         [.i32Const 0x06000000, .localGet 5, .i32Const 2, .i32Shl, .i32Add, .localSet 6,
          .localGet 6, .i32Load 2 0, .localSet 7,
          .localGet 7, .i32Eqz, .ifElse .empty allocBranch [],
          .i32Const 0x05000000, .localGet 7, .i32Const 4, .i32Shl, .i32Add, .localSet 8,
          .localGet 8, .i32Load 2 0, .localGet 0, .i32Eq,
          .localGet 8, .i32Const 4, .i32Add, .i32Load 2 0, .localGet 1, .i32Eq,
          .localGet 8, .i32Const 8, .i32Add, .i32Load 2 0, .localGet 2, .i32Eq,
          .i32And, .i32And,
          .ifElse .empty [.localGet 7, .ret] [],
          .localGet 5, .i32Const 1, .i32Add, .localGet 4, .i32And, .localSet 5,
          .localGet 5, .i32Const 0x1FFFFF, .i32Eq,
          .ifElse .empty [.i32Const 0, .localSet 5] [],
          .br 0],
       .i32Const 0]⟩ :=
  ⟨_, rfl⟩

def exprMkSortInstrs : List Instr :=
  [.i32Const 2, .localGet 0, .i32Const 0,
   .localGet 0, .i32Load8U 0 0x37400000, .i32Const 1, .i32Shl,
   .i32Const 0x35201800, .i32Const 256, .call FuncId.expr_mk_unary_cached]

theorem decode_expr_mk_sort :
    Decode.decodeBody rawBody_expr_mk_sort = some ⟨0, exprMkSortInstrs⟩ := rfl

set_option maxRecDepth 8192 in
theorem decode_expr_mk_unary_cached_l1_struct :
    ∃ missBranch tail, Decode.decodeBody rawBody_expr_mk_unary_cached = some ⟨5,
      [.localGet 1, .localGet 5, .i32LtU,
       .ifElse .empty
         ([.localGet 4, .localGet 1, .i32Const 3, .i32Shl, .i32Add, .localSet 7,
           .globalGet 14, .i32Const 1, .i32Shl, .localSet 8,
           .localGet 7, .i32Load 2 0, .localSet 9,
           .localGet 9, .i32Const 1, .i32Eq,
           .localGet 9, .localGet 8, .i32Eq, .i32Or,
           .ifElse .empty [.localGet 7, .i32Load 2 4, .ret] []] ++ missBranch)
         []] ++ tail⟩ :=
  ⟨_, _, rfl⟩

def levelIsNonzeroInstrs : List Instr :=
  [.i32Const 0x05000000, .localGet 0, .i32Const 4, .i32Shl, .i32Add, .localSet 1,
   .localGet 1, .i32Load 2 0, .localSet 2,
   .localGet 2, .i32Const 1, .i32Eq, .ifElse .empty [.i32Const 1, .ret] [],
   .localGet 2, .i32Const 2, .i32Eq,
   .ifElse .empty
     [.localGet 1, .i32Const 4, .i32Add, .i32Load 2 0, .call FuncId.level_is_nonzero,
      .ifElse .empty [.i32Const 1, .ret] [],
      .localGet 1, .i32Const 8, .i32Add, .i32Load 2 0, .call FuncId.level_is_nonzero, .ret] [],
   .localGet 2, .i32Const 3, .i32Eq,
   .ifElse .empty [.localGet 1, .i32Const 8, .i32Add, .i32Load 2 0, .call FuncId.level_is_nonzero, .ret] [],
   .i32Const 0]

theorem decode_level_is_nonzero :
    Decode.decodeBody rawBody_level_is_nonzero = some ⟨2, levelIsNonzeroInstrs⟩ := rfl

def levelMkImaxInstrs : List Instr :=
  [.localGet 1, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
   .localGet 1, .call FuncId.level_is_nonzero,
   .ifElse .empty [.localGet 0, .localGet 1, .call FuncId.level_mk_max, .ret] [],
   .localGet 0, .i32Eqz, .ifElse .empty [.localGet 1, .ret] [],
   .i32Const 0x05000000, .localGet 0, .i32Const 4, .i32Shl, .i32Add, .localSet 2,
   .localGet 2, .i32Load 2 0, .i32Const 1, .i32Eq,
   .localGet 2, .i32Const 4, .i32Add, .i32Load 2 0, .i32Eqz, .i32And,
   .ifElse .empty [.localGet 1, .ret] [],
   .localGet 0, .localGet 1, .i32Eq, .ifElse .empty [.localGet 0, .ret] [],
   .i32Const 3, .localGet 0, .localGet 1, .call FuncId.level_intern]

theorem decode_level_mk_imax :
    Decode.decodeBody rawBody_level_mk_imax = some ⟨1, levelMkImaxInstrs⟩ := rfl

-- =============================================================================
-- 2. `$hash_mix` (func 20): Pure Arithmetic
-- =============================================================================

theorem eval_hash_mix_pure {fuel : Nat} {a b : UInt32} {g : Nat → UInt32} {m : ByteMem}
    {c : Control} {st' : ByteState}
    (h : byteEvalInstrs verticalEnv fuel hashMixInstrs
          { locals := initLocals [a, b], globals := g, mem := m, stack := [] } = .ok c st') :
    c = .normal ∧ st'.globals = g ∧ st'.mem = m ∧ ∃ r : UInt32, st'.stack = [r] := by
  unfold hashMixInstrs at h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  obtain ⟨fuel, _, h⟩ := step_i32Const h
  obtain ⟨fuel, _, h⟩ := step_i32Mul h
  obtain ⟨fuel, _, h⟩ := step_i32Xor h
  obtain ⟨fuel, _, h⟩ := step_localSet h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  obtain ⟨fuel, _, h⟩ := step_i32Const h
  obtain ⟨fuel, _, h⟩ := step_i32ShrU h
  obtain ⟨fuel, _, h⟩ := step_i32Xor h
  obtain ⟨fuel, _, h⟩ := step_i32Const h
  obtain ⟨fuel, _, h⟩ := step_i32Mul h
  obtain ⟨fuel, _, h⟩ := step_localSet h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  obtain ⟨fuel, _, h⟩ := step_i32Const h
  obtain ⟨fuel, _, h⟩ := step_i32ShrU h
  obtain ⟨fuel, _, h⟩ := step_i32Xor h
  obtain ⟨hc, rfl⟩ := step_nil h
  exact ⟨hc, rfl, rfl, _, rfl⟩


end Proofs.VerticalMid
