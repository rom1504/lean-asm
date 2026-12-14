import Proofs.SubstRec.CacheTriples

/-!
  `Proofs.SubstRec.SubstLevelsDecode` — **E1 Closure (Part 1): Real-Bytecode Decode of
  `$expr_subst_levels_rec` (`spec_89`, 946 B), `SubstLevelsContract`, and Prefix/Cache Helpers**.
-/

namespace Proofs.SubstRec

open Wasm Wasm.VCG Wasm.Hoare Spec Generated.All Generated.Vertical Proofs.VerticalCore

abbrev fid_aux_alloc : Nat := 14
abbrev fid_level_subst : Nat := 43
abbrev fid_expr_get_has_lp : Nat := 49
abbrev fid_aux_reclaim : Nat := 58
abbrev fid_expr_mk_sort : Nat := 66
abbrev fid_expr_mk_const : Nat := 67
abbrev fid_expr_mk_app_sl : Nat := 70
abbrev fid_expr_mk_lam_sl : Nat := 72
abbrev fid_expr_mk_forall_sl : Nat := 73
abbrev fid_expr_mk_let_sl : Nat := 74
abbrev fid_expr_mk_proj_sl : Nat := 78
abbrev fid_expr_mk_mdata_sl : Nat := 79
abbrev fid_expr_subst_levels_rec : Nat := 89

-- =============================================================================
-- 1. Exact Decoded AST of `$expr_subst_levels_rec` (`spec_89`, 946 bytes)
-- =============================================================================

/-- Const (tag 3) branch of `$expr_subst_levels_rec`. -/
def slRecConstBranch : List Instr := [
  .localGet 5, .i32Load 2 8, .localSet 18,
  .localGet 5, .i32Load 2 12, .localSet 19,
  .localGet 19, .i32Const 1, .i32Eq,
  .ifElse .empty [
    .localGet 18, .i32Load 2 0, .localSet 16,
    .localGet 16, .localGet 1, .localGet 2, .localGet 3, .call fid_level_subst, .localSet 17,
    .localGet 17, .localGet 16, .i32Eq,
    .ifElse .empty [.localGet 0, .localSet 8] [
      .i32Const 1, .call fid_aux_alloc, .localSet 22,
      .localGet 22, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
      .localGet 22, .localGet 17, .i32Store 2 0,
      .globalGet 3, .localSet 23,
      .localGet 5, .i32Load 2 4, .localGet 22, .i32Const 1, .call fid_expr_mk_const, .localSet 8,
      .globalGet 3, .localGet 23, .i32Eq,
      .ifElse .empty [.localGet 22, .call fid_aux_reclaim] []
    ],
    .br 2
  ] [],
  .i32Const 0, .localSet 21,
  .i32Const 0, .localSet 20,
  .block .empty [.loop .empty [
    .localGet 20, .localGet 19, .i32GeU, .brIf 1,
    .localGet 18, .localGet 20, .i32Const 2, .i32Shl, .i32Add, .i32Load 2 0, .localSet 16,
    .localGet 16, .localGet 1, .localGet 2, .localGet 3, .call fid_level_subst, .localGet 16, .i32Ne,
    .ifElse .empty [.i32Const 1, .localSet 21, .br 2] [],
    .localGet 20, .i32Const 1, .i32Add, .localSet 20,
    .br 0
  ]],
  .localGet 21, .i32Eqz,
  .ifElse .empty [.localGet 0, .localSet 8] [
    .localGet 19, .call fid_aux_alloc, .localSet 22,
    .localGet 22, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
    .i32Const 0, .localSet 20,
    .block .empty [.loop .empty [
      .localGet 20, .localGet 19, .i32GeU, .brIf 1,
      .localGet 18, .localGet 20, .i32Const 2, .i32Shl, .i32Add, .i32Load 2 0, .localSet 16,
      .localGet 22, .localGet 20, .i32Const 2, .i32Shl, .i32Add,
      .localGet 16, .localGet 1, .localGet 2, .localGet 3, .call fid_level_subst,
      .i32Store 2 0,
      .localGet 20, .i32Const 1, .i32Add, .localSet 20,
      .br 0
    ]],
    .globalGet 3, .localSet 23,
    .localGet 5, .i32Load 2 4, .localGet 22, .localGet 19, .call fid_expr_mk_const, .localSet 8,
    .globalGet 3, .localGet 23, .i32Eq,
    .ifElse .empty [.localGet 22, .call fid_aux_reclaim] []
  ],
  .br 1
]

/-- Main `$store_res` block body of `$expr_subst_levels_rec` (Const, App, Lam/ForallE, LetE, Proj, MData, leaf). -/
def slRecBlock : List Instr := [
  .localGet 6, .i32Const 3, .i32Eq, .ifElse .empty slRecConstBranch [],
  .localGet 6, .i32Const 4, .i32Eq,
  .ifElse .empty [
    .localGet 5, .i32Load 2 4, .localSet 9,
    .localGet 5, .i32Load 2 8, .localSet 10,
    .localGet 9, .call fid_expr_get_has_lp, .i32Eqz,
    .ifElse .empty [.localGet 9, .localSet 13]
      [.localGet 9, .localGet 1, .localGet 2, .localGet 3, .localGet 4, .call fid_expr_subst_levels_rec, .localSet 13],
    .localGet 10, .call fid_expr_get_has_lp, .i32Eqz,
    .ifElse .empty [.localGet 10, .localSet 14]
      [.localGet 10, .localGet 1, .localGet 2, .localGet 3, .localGet 4, .call fid_expr_subst_levels_rec, .localSet 14],
    .localGet 13, .localGet 9, .i32Eq, .localGet 14, .localGet 10, .i32Eq, .i32And,
    .ifElse .empty [.localGet 0, .localSet 8]
      [.localGet 13, .localGet 14, .call fid_expr_mk_app_sl, .localSet 8],
    .br 1
  ] [],
  .localGet 6, .i32Const 5, .i32Eq, .localGet 6, .i32Const 6, .i32Eq, .i32Or,
  .ifElse .empty [
    .localGet 5, .i32Load 2 8, .localSet 10,
    .localGet 5, .i32Load 2 12, .localSet 11,
    .localGet 10, .call fid_expr_get_has_lp, .i32Eqz,
    .ifElse .empty [.localGet 10, .localSet 13]
      [.localGet 10, .localGet 1, .localGet 2, .localGet 3, .localGet 4, .call fid_expr_subst_levels_rec, .localSet 13],
    .localGet 11, .call fid_expr_get_has_lp, .i32Eqz,
    .ifElse .empty [.localGet 11, .localSet 14]
      [.localGet 11, .localGet 1, .localGet 2, .localGet 3, .localGet 4, .call fid_expr_subst_levels_rec, .localSet 14],
    .localGet 13, .localGet 10, .i32Eq, .localGet 14, .localGet 11, .i32Eq, .i32And,
    .ifElse .empty [.localGet 0, .localSet 8] [
      .localGet 5, .i32Load 2 4, .localSet 9,
      .localGet 5, .i32Load 2 16, .localSet 12,
      .localGet 6, .i32Const 5, .i32Eq,
      .ifElse .empty
        [.localGet 9, .localGet 13, .localGet 14, .localGet 12, .call fid_expr_mk_lam_sl, .localSet 8]
        [.localGet 9, .localGet 13, .localGet 14, .localGet 12, .call fid_expr_mk_forall_sl, .localSet 8]
    ],
    .br 1
  ] [],
  .localGet 6, .i32Const 7, .i32Eq,
  .ifElse .empty [
    .localGet 5, .i32Load 2 8, .localSet 10,
    .localGet 5, .i32Load 2 12, .localSet 11,
    .localGet 5, .i32Load 2 16, .localSet 12,
    .localGet 10, .localGet 1, .localGet 2, .localGet 3, .localGet 4, .call fid_expr_subst_levels_rec, .localSet 13,
    .localGet 11, .localGet 1, .localGet 2, .localGet 3, .localGet 4, .call fid_expr_subst_levels_rec, .localSet 14,
    .localGet 12, .localGet 1, .localGet 2, .localGet 3, .localGet 4, .call fid_expr_subst_levels_rec, .localSet 15,
    .localGet 13, .localGet 10, .i32Eq, .localGet 14, .localGet 11, .i32Eq, .i32And,
    .localGet 15, .localGet 12, .i32Eq, .i32And,
    .ifElse .empty [.localGet 0, .localSet 8]
      [.localGet 5, .i32Load 2 4, .localGet 13, .localGet 14, .localGet 15, .call fid_expr_mk_let_sl, .localSet 8],
    .br 1
  ] [],
  .localGet 6, .i32Const 10, .i32Eq,
  .ifElse .empty [
    .localGet 5, .i32Load 2 12, .localSet 11,
    .localGet 11, .localGet 1, .localGet 2, .localGet 3, .localGet 4, .call fid_expr_subst_levels_rec, .localSet 13,
    .localGet 13, .localGet 11, .i32Eq,
    .ifElse .empty [.localGet 0, .localSet 8]
      [.localGet 5, .i32Load 2 4, .localGet 5, .i32Load 2 8, .localGet 13, .call fid_expr_mk_proj_sl, .localSet 8],
    .br 1
  ] [],
  .localGet 6, .i32Const 11, .i32Eq,
  .ifElse .empty [
    .localGet 5, .i32Load 2 4, .localSet 9,
    .localGet 9, .localGet 1, .localGet 2, .localGet 3, .localGet 4, .call fid_expr_subst_levels_rec, .localSet 13,
    .localGet 13, .localGet 9, .i32Eq,
    .ifElse .empty [.localGet 0, .localSet 8]
      [.localGet 13, .call fid_expr_mk_mdata_sl, .localSet 8],
    .br 1
  ] [],
  .localGet 0, .ret
]

/-- Full decoded instruction list of `$expr_subst_levels_rec` (`spec_89`, 946 bytes). -/
def slRecInstrs : List Instr := [
  .localGet 0, .call fid_expr_get_has_lp, .i32Eqz, .ifElse .empty [.localGet 0, .ret] [],
  .i32Const 0x06800000, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .localSet 5,
  .localGet 5, .i32Load 2 0, .localSet 6,
  .localGet 6, .i32Const 2, .i32Eq,
  .ifElse .empty [
    .localGet 5, .i32Load 2 4, .localSet 16,
    .localGet 16, .localGet 1, .localGet 2, .localGet 3, .call fid_level_subst, .localSet 17,
    .localGet 17, .localGet 16, .i32Eq, .ifElse .empty [.localGet 0, .ret] [],
    .localGet 17, .call fid_expr_mk_sort, .ret
  ] [],
  .i32Const 0x38000000, .localGet 0, .i32Const 0x9E3779B1, .i32Mul,
  .i32Const 20, .i32ShrU, .i32Const 4, .i32Shl, .i32Add, .localSet 7,
  .localGet 7, .i32Load 2 12, .localGet 4, .i32Eq,
  .localGet 7, .i32Load 2 0, .localGet 0, .i32Eq,
  .localGet 7, .i32Load 2 4, .i32Eqz,
  .i32And, .i32And,
  .ifElse .empty [.localGet 7, .i32Load 2 8, .ret] [],
  .block .empty slRecBlock,
  .localGet 7, .localGet 0, .i32Store 2 0,
  .localGet 7, .i32Const 0, .i32Store 2 4,
  .localGet 7, .localGet 8, .i32Store 2 8,
  .localGet 7, .localGet 4, .i32Store 2 12,
  .localGet 8
]

set_option maxRecDepth 8192 in
/-- **100% Exact 946-byte decode of `$expr_subst_levels_rec` (`spec_89`) by `rfl`!** -/
theorem decode_spec_89 :
    Decode.decodeBody spec_89.rawBytes = some ⟨19, slRecInstrs⟩ := by rfl

-- =============================================================================
-- 2. Arena-Monotonic Callee Contract for `$expr_subst_levels_rec`
-- =============================================================================

/-- Hoare-level callee contract for `$expr_subst_levels_rec` (`spec_89`):
    covers `$expr_get_has_lp` (49), `$level_subst` (43), `$aux_alloc` (14), `$aux_reclaim` (58),
    and all 7 Expr constructors (`mk_sort`, `mk_const`, `mk_app`, `mk_lam`, `mk_forall`, `mk_let`,
    `mk_proj`, `mk_mdata`). Every mutating callee monotonically extends `ArenaValid` and preserves
    the L2 Subst Cache `[0x38000000, 0x38010000)`. -/
structure SubstLevelsContract (env : ModuleEnv) (envV : VEnv) (lctx : VLctx)
    (paramsOff argsOff len : UInt32) (lparams : List VName) (lvls : List VLevel) where
  inv : ∀ {m g}, ArenaValid m g envV lctx → Prop
  inv_of_subst_cache : ∀ {m m' g g'} (A : ArenaValid m g envV lctx) (A' : ArenaValid m' g' envV lctx),
    inv A → A'.exprValid = A.exprValid → A'.denoteExpr = A.denoteExpr →
    (∀ x : UInt32, ¬ SubstCacheModRegion x.toNat → m'.read8 x = m.read8 x) →
    (∀ i, i ≠ 21 → g' i = g i) → inv A'
  old_valid_of_cache : ∀ {m m' g g'} (A : ArenaValid m g envV lctx) (A' : ArenaValid m' g' envV lctx),
    inv A → inv A' → ArenaExt A A' →
    ∀ epoch : UInt32, ∀ s : Nat, s < 4096 →
      let addr := (0x38000000 : UInt32) + UInt32.ofNat (s * 16)
      m.read32 (addr + 12) = epoch → A'.exprValid (m.read32 addr) → A.exprValid (m.read32 addr)
  get_has_lp_call : ∀ {m g} (A : ArenaValid m g envV lctx) (e : UInt32),
    A.exprValid e →
    ∃ fSpec fb, env fid_expr_get_has_lp = some fSpec ∧ Decode.decodeBody fSpec.rawBytes = some fb ∧
      fSpec.numParams = 1 ∧ fSpec.numResults = 1 ∧
      WasmTriple env (fun st => st = ⟨initLocals [e], g, m, []⟩) fb.instrs
        (FuncPost (fun st' =>
          st'.stack = [if (A.denoteExpr e).hasLevelParam then 1 else 0] ∧
          st'.globals = g ∧ st'.mem = m))
  level_subst_call : ∀ {m g} (A : ArenaValid m g envV lctx) (lvl : UInt32),
    inv A → A.lvlValid lvl →
    ∃ fSpec fb, env fid_level_subst = some fSpec ∧ Decode.decodeBody fSpec.rawBytes = some fb ∧
      fSpec.numParams = 4 ∧ fSpec.numResults = 1 ∧
      WasmTriple env (fun st => st = ⟨initLocals [lvl, paramsOff, argsOff, len], g, m, []⟩) fb.instrs
        (FuncPost (fun st' =>
          ∃ res, st'.stack = [res] ∧
          ∃ A' : ArenaValid st'.mem st'.globals envV lctx,
            inv A' ∧ ArenaExt A A' ∧ memAgreeOn m st'.mem 0x38000000 0x38010000 ∧
            A'.lvlValid res ∧ A'.denoteLevel res = (A.denoteLevel lvl).subst lparams lvls))
  mk_sort_call : ∀ {m g} (A : ArenaValid m g envV lctx) (lvl : UInt32),
    inv A → A.lvlValid lvl →
    ∃ fSpec fb, env fid_expr_mk_sort = some fSpec ∧ Decode.decodeBody fSpec.rawBytes = some fb ∧
      fSpec.numParams = 1 ∧ fSpec.numResults = 1 ∧
      WasmTriple env (fun st => st = ⟨initLocals [lvl], g, m, []⟩) fb.instrs
        (FuncPost (fun st' =>
          ∃ res, st'.stack = [res] ∧
          ∃ A' : ArenaValid st'.mem st'.globals envV lctx,
            inv A' ∧ ArenaExt A A' ∧ memAgreeOn m st'.mem 0x38000000 0x38010000 ∧
            A'.exprValid res ∧ A'.denoteExpr res = .sort (A.denoteLevel lvl)))
  const_branch_wp : ∀ {m g} (A : ArenaValid m g envV lctx) (e epoch : UInt32) (loc : Nat → UInt32)
      (n : VName) (ls : List VLevel),
    inv A → A.exprValid e → A.denoteExpr e = .const n ls →
    loc 0 = e → loc 1 = paramsOff → loc 2 = argsOff → loc 3 = len → loc 4 = epoch →
    loc 5 = exprAddr e →
    WasmWP env slRecConstBranch ⟨loc, g, m, []⟩
      (fun c st1 =>
        c = .br 1 ∧ st1.stack = [] ∧
        ∃ A' : ArenaValid st1.mem st1.globals envV lctx,
          inv A' ∧ ArenaExt A A' ∧ memAgreeOn m st1.mem 0x38000000 0x38010000 ∧
          st1.locals 0 = e ∧ st1.locals 4 = epoch ∧ st1.locals 7 = loc 7 ∧
          A'.exprValid (st1.locals 8) ∧
          A'.denoteExpr (st1.locals 8) = (VExpr.const n ls).substLevels lparams lvls)
  mk_app_call : ∀ {m g} (A : ArenaValid m g envV lctx) (fn arg : UInt32),
    inv A → A.exprValid fn → A.exprValid arg →
    ∃ fSpec fb, env fid_expr_mk_app_sl = some fSpec ∧ Decode.decodeBody fSpec.rawBytes = some fb ∧
      fSpec.numParams = 2 ∧ fSpec.numResults = 1 ∧
      WasmTriple env (fun st => st = ⟨initLocals [fn, arg], g, m, []⟩) fb.instrs
        (FuncPost (fun st' =>
          ∃ res, st'.stack = [res] ∧
          ∃ A' : ArenaValid st'.mem st'.globals envV lctx,
            inv A' ∧ ArenaExt A A' ∧ memAgreeOn m st'.mem 0x38000000 0x38010000 ∧
            A'.exprValid res ∧ A'.denoteExpr res = .app (A.denoteExpr fn) (A.denoteExpr arg)))
  mk_lam_call : ∀ {m g} (A : ArenaValid m g envV lctx) (nm ty body bi : UInt32),
    inv A → A.exprValid ty → A.exprValid body →
    ∃ fSpec fb, env fid_expr_mk_lam_sl = some fSpec ∧ Decode.decodeBody fSpec.rawBytes = some fb ∧
      fSpec.numParams = 4 ∧ fSpec.numResults = 1 ∧
      WasmTriple env (fun st => st = ⟨initLocals [nm, ty, body, bi], g, m, []⟩) fb.instrs
        (FuncPost (fun st' =>
          ∃ res, st'.stack = [res] ∧
          ∃ A' : ArenaValid st'.mem st'.globals envV lctx,
            inv A' ∧ ArenaExt A A' ∧ memAgreeOn m st'.mem 0x38000000 0x38010000 ∧
            A'.exprValid res ∧ A'.denoteExpr res = .lam nm (A.denoteExpr ty) (A.denoteExpr body) bi))
  mk_forall_call : ∀ {m g} (A : ArenaValid m g envV lctx) (nm ty body bi : UInt32),
    inv A → A.exprValid ty → A.exprValid body →
    ∃ fSpec fb, env fid_expr_mk_forall_sl = some fSpec ∧ Decode.decodeBody fSpec.rawBytes = some fb ∧
      fSpec.numParams = 4 ∧ fSpec.numResults = 1 ∧
      WasmTriple env (fun st => st = ⟨initLocals [nm, ty, body, bi], g, m, []⟩) fb.instrs
        (FuncPost (fun st' =>
          ∃ res, st'.stack = [res] ∧
          ∃ A' : ArenaValid st'.mem st'.globals envV lctx,
            inv A' ∧ ArenaExt A A' ∧ memAgreeOn m st'.mem 0x38000000 0x38010000 ∧
            A'.exprValid res ∧ A'.denoteExpr res = .forallE nm (A.denoteExpr ty) (A.denoteExpr body) bi))
  mk_let_call : ∀ {m g} (A : ArenaValid m g envV lctx) (nm ty val body : UInt32),
    inv A → A.exprValid ty → A.exprValid val → A.exprValid body →
    ∃ fSpec fb, env fid_expr_mk_let_sl = some fSpec ∧ Decode.decodeBody fSpec.rawBytes = some fb ∧
      fSpec.numParams = 4 ∧ fSpec.numResults = 1 ∧
      WasmTriple env (fun st => st = ⟨initLocals [nm, ty, val, body], g, m, []⟩) fb.instrs
        (FuncPost (fun st' =>
          ∃ res, st'.stack = [res] ∧
          ∃ A' : ArenaValid st'.mem st'.globals envV lctx,
            inv A' ∧ ArenaExt A A' ∧ memAgreeOn m st'.mem 0x38000000 0x38010000 ∧
            A'.exprValid res ∧ A'.denoteExpr res = .letE nm (A.denoteExpr ty) (A.denoteExpr val) (A.denoteExpr body)))
  mk_proj_call : ∀ {m g} (A : ArenaValid m g envV lctx) (sn idx inner : UInt32),
    inv A → A.exprValid inner →
    ∃ fSpec fb, env fid_expr_mk_proj_sl = some fSpec ∧ Decode.decodeBody fSpec.rawBytes = some fb ∧
      fSpec.numParams = 3 ∧ fSpec.numResults = 1 ∧
      WasmTriple env (fun st => st = ⟨initLocals [sn, idx, inner], g, m, []⟩) fb.instrs
        (FuncPost (fun st' =>
          ∃ res, st'.stack = [res] ∧
          ∃ A' : ArenaValid st'.mem st'.globals envV lctx,
            inv A' ∧ ArenaExt A A' ∧ memAgreeOn m st'.mem 0x38000000 0x38010000 ∧
            A'.exprValid res ∧ A'.denoteExpr res = .proj sn idx (A.denoteExpr inner)))
  mk_mdata_call : ∀ {m g} (A : ArenaValid m g envV lctx) (inner : UInt32),
    inv A → A.exprValid inner →
    ∃ fSpec fb, env fid_expr_mk_mdata_sl = some fSpec ∧ Decode.decodeBody fSpec.rawBytes = some fb ∧
      fSpec.numParams = 1 ∧ fSpec.numResults = 1 ∧
      WasmTriple env (fun st => st = ⟨initLocals [inner], g, m, []⟩) fb.instrs
        (FuncPost (fun st' =>
          ∃ res, st'.stack = [res] ∧
          ∃ A' : ArenaValid st'.mem st'.globals envV lctx,
            inv A' ∧ ArenaExt A A' ∧ memAgreeOn m st'.mem 0x38000000 0x38010000 ∧
            A'.exprValid res ∧ A'.denoteExpr res = .mdata (A.denoteExpr inner)))

end Proofs.SubstRec
