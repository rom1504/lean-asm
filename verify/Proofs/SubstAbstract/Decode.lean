import Proofs.SubstAbstract.Spec

/-!
  `Proofs.SubstAbstract.Decode` — Exact Decoded Bytecode & Prefix/Child Helpers for
  `$r2_abstract_range_rec` (func 135) and `$r2_abstract_range` (func 136).
-/

namespace Proofs.SubstAbstract

open Wasm Wasm.VCG Wasm.Hoare Spec Generated.All Generated.Vertical
open Proofs.VerticalCore Proofs.SubstRec

/-- Decoded block body of `$r2_abstract_range_rec` (func 135). -/
def r2AbstractRangeRecBlock : List Instr :=
  [.localGet 6, .i32Const 4, .i32Eq,
   .ifElse .empty
     [.localGet 5, .i32Load 2 4, .localSet 7,
      .localGet 5, .i32Load 2 8, .localSet 8,
      .localGet 7, .i32Const 5, .i32Shl, .i32Load 2 109051932, .i32Eqz,
      .ifElse .i32 [.localGet 7]
        [.localGet 7, .localGet 1, .localGet 2, .localGet 3, .localGet 4, .call FuncId.r2_abstract_range_rec],
      .localSet 11,
      .localGet 8, .i32Const 5, .i32Shl, .i32Load 2 109051932, .i32Eqz,
      .ifElse .i32 [.localGet 8]
        [.localGet 8, .localGet 1, .localGet 2, .localGet 3, .localGet 4, .call FuncId.r2_abstract_range_rec],
      .localSet 12,
      .localGet 11, .localGet 7, .i32Eq, .localGet 12, .localGet 8, .i32Eq, .i32And,
      .ifElse .i32 [.localGet 0] [.localGet 11, .localGet 12, .call FuncId.expr_mk_app],
      .localSet 15, .br 1] [],
   .localGet 6, .i32Const 5, .i32Eq, .localGet 6, .i32Const 6, .i32Eq, .i32Or,
   .ifElse .empty
     [.localGet 5, .i32Load 2 8, .localSet 8,
      .localGet 5, .i32Load 2 12, .localSet 9,
      .localGet 3, .i32Const 1, .i32Add, .localSet 14,
      .localGet 8, .i32Const 5, .i32Shl, .i32Load 2 109051932, .i32Eqz,
      .ifElse .i32 [.localGet 8]
        [.localGet 8, .localGet 1, .localGet 2, .localGet 3, .localGet 4, .call FuncId.r2_abstract_range_rec],
      .localSet 11,
      .localGet 9, .i32Const 5, .i32Shl, .i32Load 2 109051932, .i32Eqz,
      .ifElse .i32 [.localGet 9]
        [.localGet 9, .localGet 1, .localGet 2, .localGet 14, .localGet 4, .call FuncId.r2_abstract_range_rec],
      .localSet 12,
      .localGet 11, .localGet 8, .i32Eq, .localGet 12, .localGet 9, .i32Eq, .i32And,
      .ifElse .empty
        [.localGet 0, .localSet 15]
        [.localGet 5, .i32Load 2 4, .localSet 7,
         .localGet 5, .i32Load 2 16, .localSet 10,
         .localGet 6, .i32Const 5, .i32Eq,
         .ifElse .i32
           [.localGet 7, .localGet 11, .localGet 12, .localGet 10, .call FuncId.expr_mk_lam]
           [.localGet 7, .localGet 11, .localGet 12, .localGet 10, .call FuncId.expr_mk_forall],
         .localSet 15],
      .br 1] [],
   .localGet 6, .i32Const 7, .i32Eq,
   .ifElse .empty
     [.localGet 5, .i32Load 2 8, .localSet 8,
      .localGet 5, .i32Load 2 12, .localSet 9,
      .localGet 5, .i32Load 2 16, .localSet 10,
      .localGet 8, .localGet 1, .localGet 2, .localGet 3, .localGet 4, .call FuncId.r2_abstract_range_rec, .localSet 11,
      .localGet 9, .localGet 1, .localGet 2, .localGet 3, .localGet 4, .call FuncId.r2_abstract_range_rec, .localSet 12,
      .localGet 10, .localGet 1, .localGet 2, .localGet 3, .i32Const 1, .i32Add, .localGet 4, .call FuncId.r2_abstract_range_rec, .localSet 13,
      .localGet 11, .localGet 8, .i32Eq, .localGet 12, .localGet 9, .i32Eq, .i32And,
      .localGet 13, .localGet 10, .i32Eq, .i32And,
      .ifElse .i32 [.localGet 0] [.localGet 5, .i32Load 2 4, .localGet 11, .localGet 12, .localGet 13, .call FuncId.expr_mk_let],
      .localSet 15, .br 1] [],
   .localGet 6, .i32Const 10, .i32Eq,
   .ifElse .empty
     [.localGet 5, .i32Load 2 12, .localSet 9,
      .localGet 9, .localGet 1, .localGet 2, .localGet 3, .localGet 4, .call FuncId.r2_abstract_range_rec, .localSet 11,
      .localGet 11, .localGet 9, .i32Eq,
      .ifElse .i32 [.localGet 0] [.localGet 5, .i32Load 2 4, .localGet 5, .i32Load 2 8, .localGet 11, .call FuncId.expr_mk_proj],
      .localSet 15, .br 1] [],
   .localGet 6, .i32Const 11, .i32Eq,
   .ifElse .empty
     [.localGet 5, .i32Load 2 4, .localSet 7,
      .localGet 7, .localGet 1, .localGet 2, .localGet 3, .localGet 4, .call FuncId.r2_abstract_range_rec, .localSet 11,
      .localGet 11, .localGet 7, .i32Eq,
      .ifElse .i32 [.localGet 0] [.localGet 11, .call FuncId.expr_mk_mdata],
      .localSet 15, .br 1] [],
   .localGet 0, .ret]

/-- Full decoded instruction list of `$r2_abstract_range_rec` (func 135). -/
def r2AbstractRangeRecInstrs : List Instr :=
  [.i32Const 109051904, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .localSet 5,
   .localGet 5, .i32Load 2 28, .i32Eqz,
   .ifElse .empty [.localGet 0, .ret] [],
   .localGet 5, .i32Load 2 0, .localSet 6,
   .localGet 6, .i32Const 1, .i32Eq,
   .ifElse .empty
     [.localGet 5, .i32Load 2 4, .localSet 7,
      .localGet 1, .localGet 2, .i32Add, .localSet 17,
      .localGet 7, .localGet 1, .i32GtU, .localGet 7, .localGet 17, .i32LeU, .i32And,
      .ifElse .empty
        [.localGet 3, .localGet 17, .localGet 7, .i32Sub, .i32Add, .call FuncId.expr_mk_bvar, .ret] [],
      .localGet 0, .ret] [],
   .i32Const 939524096, .localGet 0, .i32Const 2654435761, .i32Mul,
   .localGet 3, .i32Const 2246822507, .i32Mul, .i32Xor,
   .i32Const 20, .i32ShrU, .i32Const 4, .i32Shl, .i32Add, .localSet 16,
   .localGet 16, .i32Load 2 12, .localGet 4, .i32Eq,
   .localGet 16, .i32Load 2 0, .localGet 0, .i32Eq,
   .localGet 16, .i32Load 2 4, .localGet 3, .i32Eq,
   .i32And, .i32And,
   .ifElse .empty [.localGet 16, .i32Load 2 8, .ret] [],
   .block .empty r2AbstractRangeRecBlock,
   .localGet 16, .localGet 0, .i32Store 2 0,
   .localGet 16, .localGet 3, .i32Store 2 4,
   .localGet 16, .localGet 15, .i32Store 2 8,
   .localGet 16, .localGet 4, .i32Store 2 12,
   .localGet 15]

set_option maxRecDepth 8192 in
theorem decode_spec_135 :
    Decode.decodeBody spec_135.rawBytes = some ⟨13, r2AbstractRangeRecInstrs⟩ := rfl

/-- Full decoded instruction list of `$r2_abstract_range` (func 136). -/
def r2AbstractRangeInstrs : List Instr :=
  [.localGet 2, .i32Eqz,
   .ifElse .empty [.localGet 0, .ret] [],
   .i32Const 109051904, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .localSet 3,
   .localGet 3, .i32Load 2 28, .i32Eqz,
   .ifElse .empty [.localGet 0, .ret] [],
   .localGet 3, .i32Load 2 0, .i32Const 1, .i32Eq,
   .ifElse .empty
     [.localGet 3, .i32Load 2 4, .localSet 4,
      .localGet 1, .localGet 2, .i32Add, .localSet 5,
      .localGet 4, .localGet 1, .i32GtU, .localGet 4, .localGet 5, .i32LeU, .i32And,
      .ifElse .empty
        [.localGet 5, .localGet 4, .i32Sub, .call FuncId.expr_mk_bvar, .ret] [],
      .localGet 0, .ret] [],
   .localGet 0, .localGet 1, .localGet 2, .i32Const 0, .call FuncId.subst_next_epoch,
   .call FuncId.r2_abstract_range_rec]

theorem decode_spec_136 :
    Decode.decodeBody spec_136.rawBytes = some ⟨3, r2AbstractRangeInstrs⟩ := rfl

/-- Postcondition for `$r2_abstract_range_rec` (func 135). -/
abbrev R2AbsPost {env : ModuleEnv} {envV : VEnv} {lctx : VLctx}
    {roBase : UInt32} {roLen : Nat}
    (C : SubstCtorContract env envV lctx roBase roLen)
    {m g} (A : ArenaValid m g envV lctx)
    (e fvarBase n depth epoch : UInt32) : Control → ByteState → Prop :=
  FuncPost (fun st' =>
    ∃ res, st'.stack = [res] ∧
    ∃ A' : ArenaValid st'.mem st'.globals envV lctx,
      C.inv A' ∧ ArenaExt A A' ∧
      SubstCacheValid A' epoch (fun ex d => abstractRangeAt fvarBase.toNat n.toNat d ex) ∧
      BufPreserved m st'.mem roBase roLen ∧
      A'.exprValid res ∧
      A'.denoteExpr res = abstractRangeAt fvarBase.toNat n.toNat depth.toNat (A.denoteExpr e))

/-- Continuation after `r2AbstractRangeRecBlock`: writes `(e, depth, res, epoch)` into L2 Subst Cache. -/
abbrev R2AbsBlockCont {env : ModuleEnv} {envV : VEnv} {lctx : VLctx}
    {roBase : UInt32} {roLen : Nat}
    (C : SubstCtorContract env envV lctx roBase roLen)
    {m g} (A : ArenaValid m g envV lctx)
    (e fvarBase n depth epoch : UInt32) : Control → ByteState → Prop :=
  fun c st1 =>
    match c with
    | .normal | .br 0 =>
      WasmWP env
        [.localGet 16, .localGet 0, .i32Store 2 0,
         .localGet 16, .localGet 3, .i32Store 2 4,
         .localGet 16, .localGet 15, .i32Store 2 8,
         .localGet 16, .localGet 4, .i32Store 2 12,
         .localGet 15] st1 (R2AbsPost C A e fvarBase n depth epoch)
    | .br (d + 1) => R2AbsPost C A e fvarBase n depth epoch (.br d) st1
    | .ret => R2AbsPost C A e fvarBase n depth epoch .ret st1

/-- Helper: if `m.read32 (exprAddr e + 28) = 0`, then `(A.denoteExpr e).containsFVar = false`. -/
theorem containsFVar_false_of_flags_zero {m g envV lctx} (A : ArenaValid m g envV lctx)
    {e : UInt32} (heV : A.exprValid e) (h0 : m.read32 (exprAddr e + 28) = 0) :
    (A.denoteExpr e).containsFVar = false := by
  have hf := A.expr_fvar_sound e heV
  rw [h0] at hf
  simpa using hf.symm

/-- Shared prefix for `$r2_abstract_range_rec`: handles `has_fvar == 0`, `tag == 1` (`FVar` leaf),
    and inline L2 Subst Cache hit; passes opaque `loc` into the `block` + cache-store tail. -/
theorem wp_r2_abstract_prefix {env : ModuleEnv} {envV : VEnv} {lctx : VLctx}
    {roBase : UInt32} {roLen : Nat}
    (C : SubstCtorContract env envV lctx roBase roLen)
    {m g} (A : ArenaValid m g envV lctx) (e fvarBase n depth epoch : UInt32)
    (hHiNoWrap : fvarBase.toNat + n.toNat < 2 ^ 32)
    (hDepthN : depth.toNat + n.toNat < 2 ^ 32)
    (hInv : C.inv A)
    (hSC : SubstCacheValid A epoch (fun ex d => abstractRangeAt fvarBase.toNat n.toNat d ex))
    (heV : A.exprValid e)
    (hRest : ∀ loc : Nat → UInt32,
      loc 0 = e → loc 1 = fvarBase → loc 2 = n → loc 3 = depth → loc 4 = epoch →
      loc 5 = exprAddr e → loc 6 = m.read32 (exprAddr e) → loc 16 = r2CacheAddr e depth →
      m.read32 (exprAddr e) ≠ 1 →
      WasmWP env
        [.block .empty r2AbstractRangeRecBlock,
         .localGet 16, .localGet 0, .i32Store 2 0,
         .localGet 16, .localGet 3, .i32Store 2 4,
         .localGet 16, .localGet 15, .i32Store 2 8,
         .localGet 16, .localGet 4, .i32Store 2 12,
         .localGet 15]
        ⟨loc, g, m, []⟩
        (R2AbsPost C A e fvarBase n depth epoch)) :
    WasmWP env r2AbstractRangeRecInstrs ⟨initLocals [e, fvarBase, n, depth, epoch], g, m, []⟩
      (R2AbsPost C A e fvarBase n depth epoch) := by
  have heLt := A.expr_valid_lt e heV
  have hmem := A.mem_size
  have h5 : (5 : UInt32) &&& 31 = 5 := by decide
  have h20 : (20 : UInt32) &&& 31 = 20 := by decide
  have h4 : (4 : UInt32) &&& 31 = 4 := by decide
  have hEA : (109051904 : UInt32) + (e <<< 5) = exprAddr e := rfl
  have hBnd28 := exprAddr_off_bnd hmem heLt 28 (by decide)
  have hBnd0 := exprAddr_off_bnd hmem heLt 0 (by decide)
  have hBnd4 := exprAddr_off_bnd hmem heLt 4 (by decide)
  unfold r2AbstractRangeRecInstrs R2AbsPost FuncPost
  apply wp_i32Const; apply wp_localGet; apply wp_i32Const; apply wp_i32Shl; apply wp_i32Add; apply wp_localSet
  have hLoc5 : setAt (initLocals [e, fvarBase, n, depth, epoch]) 5
      ((109051904 : UInt32) + (initLocals [e, fvarBase, n, depth, epoch] 0 <<< (5 &&& 31))) 5 = exprAddr e := by
    simp [setAt, initLocals, h5, hEA]
  apply wp_localGet
  apply Wasm.VCG.wp_i32Load_add (by rw [hLoc5]; exact hBnd28.1) (by rw [hLoc5]; exact hBnd28.2)
  apply wp_i32Eqz
  by_cases hFv0 : m.read32 (exprAddr e + 28) = 0
  · apply wp_ifElse_true
    · rw [hLoc5, hFv0]; simp [Wasm.boolToU32]
    apply wp_localGet; apply wp_ret
    have hCf := containsFVar_false_of_flags_zero A heV hFv0
    refine ⟨Or.inr rfl, e, by simp [setAt, initLocals], A, hInv, ArenaExt.refl A, hSC, fun _ _ _ => rfl, heV, ?_⟩
    exact (abstractRangeAt_of_containsFVar_false fvarBase.toNat n.toNat (A.denoteExpr e) depth.toNat hCf).symm
  · apply wp_ifElse_false
    · rw [hLoc5]; simp [hFv0, Wasm.boolToU32]
    apply wp_nil; apply wp_localGet
    apply Wasm.VCG.wp_i32Load_add (by rw [hLoc5]; exact hBnd0.1) (by rw [hLoc5]; exact hBnd0.2)
    apply wp_localSet; apply wp_localGet; apply wp_i32Const; apply wp_i32Eq
    have hLoc5' : setAt (setAt (initLocals [e, fvarBase, n, depth, epoch]) 5
        ((109051904 : UInt32) + (initLocals [e, fvarBase, n, depth, epoch] 0 <<< (5 &&& 31)))) 6
        (m.read32 (exprAddr e + 0)) 5 = exprAddr e := by
      simp [setAt, initLocals, h5, hEA]
    by_cases hTag1 : m.read32 (exprAddr e) = 1
    · apply wp_ifElse_true
      · rw [hLoc5]; simp [setAt, hTag1, Wasm.boolToU32]
      -- FVar leaf branch
      apply wp_localGet
      apply Wasm.VCG.wp_i32Load_add (by rw [hLoc5, hLoc5']; exact hBnd4.1) (by rw [hLoc5, hLoc5']; exact hBnd4.2)
      apply wp_localSet
      apply wp_localGet; apply wp_localGet; apply wp_i32Add; apply wp_localSet
      apply wp_localGet; apply wp_localGet; apply wp_i32GtU
      apply wp_localGet; apply wp_localGet; apply wp_i32LeU; apply wp_i32And
      have hns := A.expr_node_spec e heV
      have hFvarDen : A.denoteExpr e = .fvar (m.read32 (exprAddr e + 4)) := by
        cases hd : A.denoteExpr e <;> simp [hd] at hns <;> try (rw [hns.1] at hTag1; cases hTag1)
        exact congrArg VExpr.fvar hns.2.symm
      let fvId := m.read32 (exprAddr e + 4)
      have hHiVal : (fvarBase + n).toNat = fvarBase.toNat + n.toNat := by
        rw [UInt32.toNat_add]; exact Nat.mod_eq_of_lt hHiNoWrap
      by_cases hIn : fvarBase < fvId ∧ fvId ≤ fvarBase + n
      · have hInNat : fvarBase.toNat < fvId.toNat ∧ fvId.toNat ≤ fvarBase.toNat + n.toNat :=
          ⟨UInt32.lt_iff_toNat_lt.mp hIn.1, by rw [← hHiVal]; exact UInt32.le_iff_toNat_le.mp hIn.2⟩
        apply wp_ifElse_true
        · simp [setAt, initLocals, h5, hEA, fvId, hIn.1, hIn.2, Wasm.boolToU32]
        apply wp_localGet; apply wp_localGet; apply wp_localGet; apply wp_i32Sub; apply wp_i32Add
        let idx := depth + ((fvarBase + n) - fvId)
        obtain ⟨fSpec, fb, hEnv64, hDec64, hPar64, hRes64, hTr64⟩ := C.mk_bvar_call A idx hInv
        apply wp_call hEnv64 hDec64 (by rw [hPar64]; rfl)
          (hTr64 _ (by simp [setAt, initLocals, h5, hEA, fvId, idx]))
        intro st1 ⟨res, hstk1, A1, hInv1, hExt1, hAgreeSC1, hBuf1, hresV, hresD⟩
        refine ⟨[res], by rw [hstk1, hRes64]; rfl, ?_⟩
        apply wp_ret
        have hSC1 : SubstCacheValid A1 epoch (fun ex d => abstractRangeAt fvarBase.toNat n.toNat d ex) :=
          SubstCacheValid.of_disjoint_ext hExt1 hSC hAgreeSC1 (C.old_valid_of_cache A A1 hInv hInv1 hExt1 epoch)
        have hSubToNat : ((fvarBase + n) - fvId).toNat = fvarBase.toNat + n.toNat - fvId.toNat := by
          rw [UInt32.toNat_sub_of_le _ _ hIn.2, hHiVal]
        have hIdxToNat : idx.toNat = depth.toNat + (fvarBase.toNat + n.toNat - fvId.toNat) := by
          change (depth + ((fvarBase + n) - fvId)).toNat = _
          rw [UInt32.toNat_add, hSubToNat]; exact Nat.mod_eq_of_lt (by omega)
        refine ⟨Or.inr rfl, res, rfl, A1, hInv1, hExt1, hSC1, hBuf1, hresV, ?_⟩
        rw [hresD, hFvarDen, abstractRangeAt]
        simp [fvId, hInNat, hIdxToNat]
      · have hOutNat : ¬ (fvarBase.toNat < fvId.toNat ∧ fvId.toNat ≤ fvarBase.toNat + n.toNat) := by
          intro h; apply hIn
          exact ⟨UInt32.lt_iff_toNat_lt.mpr h.1, UInt32.le_iff_toNat_le.mpr (by rw [hHiVal]; exact h.2)⟩
        have hCondF : (Wasm.boolToU32 (fvarBase < fvId) &&& Wasm.boolToU32 (fvId ≤ fvarBase + n) != 0) = false := by
          by_cases h1 : fvarBase < fvId <;> by_cases h2 : fvId ≤ fvarBase + n <;> simp [h1, h2, Wasm.boolToU32] at hIn ⊢
        apply wp_ifElse_false
        · simpa [setAt, initLocals, h5, hEA, fvId] using hCondF
        apply wp_nil; apply wp_localGet; apply wp_ret
        refine ⟨Or.inr rfl, e, by simp [setAt, initLocals], A, hInv, ArenaExt.refl A, hSC, fun _ _ _ => rfl, heV, ?_⟩
        rw [hFvarDen, abstractRangeAt]; simp [fvId, hOutNat]
    · apply wp_ifElse_false
      · rw [hLoc5]; simp [setAt, hTag1, Wasm.boolToU32]
      apply wp_nil
      -- Inline L2 Subst Cache lookup
      apply wp_i32Const; apply wp_localGet; apply wp_i32Const; apply wp_i32Mul
      apply wp_localGet; apply wp_i32Const; apply wp_i32Mul; apply wp_i32Xor
      apply wp_i32Const; apply wp_i32ShrU; apply wp_i32Const; apply wp_i32Shl; apply wp_i32Add; apply wp_localSet
      have ⟨hSlotLt, hAddrN, hAddrEq⟩ := r2CacheAddr_spec e depth
      have hCA_bnd : ∀ off : UInt32, off.toNat ≤ 12 →
          (r2CacheAddr e depth).toNat + off.toNat < 2 ^ 32 ∧
          (r2CacheAddr e depth).toNat + off.toNat + 4 ≤ m.sizeBytes := by
        intro off hoff; unfold Kernel.memSizeBytes at hmem; omega
      have hCA_bnd12 := hCA_bnd 12 (by decide)
      have hCA_bnd0 := hCA_bnd 0 (by decide)
      have hCA_bnd4 := hCA_bnd 4 (by decide)
      have hCA_bnd8 := hCA_bnd 8 (by decide)
      have hL16Eq : ∀ (loc16 : Nat → UInt32),
          loc16 0 = e → loc16 1 = fvarBase → loc16 2 = n → loc16 3 = depth → loc16 4 = epoch →
          loc16 5 = exprAddr e → loc16 6 = m.read32 (exprAddr e) → loc16 16 = r2CacheAddr e depth →
          WasmWP env
            [.localGet 16, .i32Load 2 12, .localGet 4, .i32Eq,
             .localGet 16, .i32Load 2 0, .localGet 0, .i32Eq,
             .localGet 16, .i32Load 2 4, .localGet 3, .i32Eq,
             .i32And, .i32And,
             .ifElse .empty [.localGet 16, .i32Load 2 8, .ret] [],
             .block .empty r2AbstractRangeRecBlock,
             .localGet 16, .localGet 0, .i32Store 2 0,
             .localGet 16, .localGet 3, .i32Store 2 4,
             .localGet 16, .localGet 15, .i32Store 2 8,
             .localGet 16, .localGet 4, .i32Store 2 12,
             .localGet 15]
            ⟨loc16, g, m, []⟩
            (FuncPost (fun st' =>
              ∃ res, st'.stack = [res] ∧
              ∃ A' : ArenaValid st'.mem st'.globals envV lctx,
                C.inv A' ∧ ArenaExt A A' ∧
                SubstCacheValid A' epoch (fun ex d => abstractRangeAt fvarBase.toNat n.toNat d ex) ∧
                BufPreserved m st'.mem roBase roLen ∧
                A'.exprValid res ∧
                A'.denoteExpr res = abstractRangeAt fvarBase.toNat n.toNat depth.toNat (A.denoteExpr e))) := by
        intro loc16 h16_0 h16_1 h16_2 h16_3 h16_4 h16_5 h16_6 h16_16
        apply wp_localGet
        apply Wasm.VCG.wp_i32Load_add (by rw [h16_16]; exact hCA_bnd12.1) (by rw [h16_16]; exact hCA_bnd12.2)
        apply wp_localGet; apply wp_i32Eq
        apply wp_localGet
        apply Wasm.VCG.wp_i32Load_add (by rw [h16_16]; exact hCA_bnd0.1) (by rw [h16_16]; exact hCA_bnd0.2)
        apply wp_localGet; apply wp_i32Eq
        apply wp_localGet
        apply Wasm.VCG.wp_i32Load_add (by rw [h16_16]; exact hCA_bnd4.1) (by rw [h16_16]; exact hCA_bnd4.2)
        apply wp_localGet; apply wp_i32Eq
        apply wp_i32And; apply wp_i32And
        by_cases hHit : m.read32 (r2CacheAddr e depth + 12) = epoch ∧
            m.read32 (r2CacheAddr e depth) = e ∧ m.read32 (r2CacheAddr e depth + 4) = depth
        · obtain ⟨hEp, hKey, hDep⟩ := hHit
          apply wp_ifElse_true
          · rw [h16_16, h16_0, h16_3, h16_4]; simp [hEp, hKey, hDep, Wasm.boolToU32]
          apply wp_localGet
          apply Wasm.VCG.wp_i32Load_add (by rw [h16_16]; exact hCA_bnd8.1) (by rw [h16_16]; exact hCA_bnd8.2)
          apply wp_ret
          have hSCslot := hSC _ hSlotLt
          rw [← hAddrEq] at hSCslot
          have ⟨hResV, hResD⟩ := hSCslot hEp (by rw [hKey]; exact heV)
          rw [hKey, hDep] at hResD
          refine ⟨Or.inr rfl, m.read32 (r2CacheAddr e depth + 8), by rw [h16_16],
            A, hInv, ArenaExt.refl A, hSC, fun _ _ _ => rfl, hResV, hResD⟩
        · have hMiss : ((Wasm.boolToU32 (m.read32 (r2CacheAddr e depth + 12) == epoch) &&&
              (Wasm.boolToU32 (m.read32 (r2CacheAddr e depth) == e) &&&
               Wasm.boolToU32 (m.read32 (r2CacheAddr e depth + 4) == depth))) != 0) = false := by
            by_cases h1 : m.read32 (r2CacheAddr e depth + 12) = epoch <;>
            by_cases h2 : m.read32 (r2CacheAddr e depth) = e <;>
            by_cases h3 : m.read32 (r2CacheAddr e depth + 4) = depth <;>
            simp [h1, h2, h3, Wasm.boolToU32] at hHit ⊢
          apply wp_ifElse_false
          · rw [h16_16, h16_0, h16_3, h16_4]; simpa using hMiss
          apply wp_nil
          exact hRest loc16 h16_0 h16_1 h16_2 h16_3 h16_4 h16_5 h16_6 h16_16 hTag1
      exact hL16Eq _
        (by simp [setAt, initLocals]) (by simp [setAt, initLocals])
        (by simp [setAt, initLocals]) (by simp [setAt, initLocals])
        (by simp [setAt, initLocals])
        (by simp [setAt, initLocals, h5, hEA])
        (by simp [setAt, initLocals, h5, hEA])
        (by simp [setAt, initLocals, h20, h4, r2CacheAddr])

/-- Helper for the pruned child call pattern used in `App`, `Lam`, `ForallE` of `$r2_abstract_range_rec`:
    checks `m.read32 (exprAddr child + 28) == 0`; if 0 returns `child`, else recurses. -/
theorem wp_r2_abstract_pruned_child
    {env : ModuleEnv} {envV : VEnv} {lctx : VLctx}
    {roBase : UInt32} {roLen : Nat}
    (C : SubstCtorContract env envV lctx roBase roLen)
    (hEnv135 : env FuncId.r2_abstract_range_rec = some spec_135)
    {m g} (A : ArenaValid m g envV lctx)
    {child fvarBase n depth epoch : UInt32}
    {loc : Nat → UInt32} {cIdx dIdx : Nat} {tail : List Instr} {Q}
    (hl1 : loc 1 = fvarBase) (hl2 : loc 2 = n) (hlD : loc dIdx = depth) (hl4 : loc 4 = epoch)
    (hlC : loc cIdx = child)
    (hInv : C.inv A)
    (hSC : SubstCacheValid A epoch (fun ex d => abstractRangeAt fvarBase.toNat n.toNat d ex))
    (hcV : A.exprValid child)
    (hRec : WasmTriple env
      (fun st => st = ⟨initLocals [child, fvarBase, n, depth, epoch], g, m, []⟩)
      r2AbstractRangeRecInstrs
      (R2AbsPost C A child fvarBase n depth epoch))
    (hCont : ∀ (res : UInt32) (g' : Nat → UInt32) (m' : ByteMem)
      (A' : ArenaValid m' g' envV lctx),
      C.inv A' → ArenaExt A A' →
      SubstCacheValid A' epoch (fun ex d => abstractRangeAt fvarBase.toNat n.toNat d ex) →
      BufPreserved m m' roBase roLen →
      A'.exprValid res →
      A'.denoteExpr res = abstractRangeAt fvarBase.toNat n.toNat depth.toNat (A.denoteExpr child) →
      WasmWP env tail ⟨loc, g', m', [res]⟩ Q) :
    WasmWP env
      (.localGet cIdx :: .i32Const 5 :: .i32Shl :: .i32Load 2 109051932 :: .i32Eqz ::
       .ifElse .i32 [.localGet cIdx]
         [.localGet cIdx, .localGet 1, .localGet 2, .localGet dIdx, .localGet 4, .call FuncId.r2_abstract_range_rec] ::
       tail)
      ⟨loc, g, m, []⟩ Q := by
  have hcLt := A.expr_valid_lt child hcV
  have hmem := A.mem_size
  have h5 : (5 : UInt32) &&& 31 = 5 := by decide
  have hShl : (child <<< (5 &&& 31)).toNat = child.toNat * 32 := by
    rw [h5, UInt32.toNat_shiftLeft]
    have : (5 : UInt32).toNat % 32 = 5 := by decide
    rw [this, Nat.shiftLeft_eq]; unfold exprMaxEntries at hcLt; omega
  have hBnd : (child <<< (5 &&& 31)).toNat + (109051932 : UInt32).toNat < 2 ^ 32 ∧
      (child <<< (5 &&& 31)).toNat + (109051932 : UInt32).toNat + 4 ≤ m.sizeBytes := by
    rw [hShl]; unfold exprMaxEntries at hcLt; unfold Kernel.memSizeBytes at hmem
    have hO : (109051932 : UInt32).toNat = 0x06800000 + 28 := by decide
    omega
  have hAddrEq : (child <<< (5 &&& 31)) + (109051932 : UInt32) = exprAddr child + 28 := by
    apply UInt32.toNat_inj.mp
    have h1 := exprAddr_off_bnd hmem hcLt 28 (by decide)
    have h2 := exprAddr_toNat child hcLt
    have hO : (109051932 : UInt32).toNat = 0x06800000 + 28 := by decide
    have h28 : (28 : UInt32).toNat = 28 := rfl
    rw [UInt32.toNat_add, UInt32.toNat_add, hShl, h2, hO, h28]
    rw [Nat.mod_eq_of_lt (by unfold exprMaxEntries at hcLt; omega),
        Nat.mod_eq_of_lt (by unfold exprMaxEntries at hcLt; omega)]
    omega
  apply wp_localGet; apply wp_i32Const; apply wp_i32Shl
  apply Wasm.VCG.wp_i32Load_add (by rw [hlC]; exact hBnd.1) (by rw [hlC]; exact hBnd.2)
  apply wp_i32Eqz
  by_cases hFv0 : m.read32 (exprAddr child + 28) = 0
  · apply wp_ifElse_true
    · rw [hlC, hAddrEq, hFv0]; simp [Wasm.boolToU32]
    apply wp_localGet; apply wp_nil
    rw [hlC]
    have hCf := containsFVar_false_of_flags_zero A hcV hFv0
    exact hCont child g m A hInv (ArenaExt.refl A) hSC (fun _ _ _ => rfl) hcV
      (abstractRangeAt_of_containsFVar_false fvarBase.toNat n.toNat (A.denoteExpr child) depth.toNat hCf).symm
  · apply wp_ifElse_false
    · rw [hlC, hAddrEq]; simp [hFv0, Wasm.boolToU32]
    apply wp_localGet; apply wp_localGet; apply wp_localGet; apply wp_localGet; apply wp_localGet
    apply wp_call hEnv135 decode_spec_135 rfl
      (hRec _ (by simp [hlC, hl1, hl2, hlD, hl4]))
    intro st1 ⟨res, hstk1, A1, hInv1, hExt1, hSC1, hBuf1, hresV, hresD⟩
    refine ⟨[res], by rw [hstk1]; rfl, ?_⟩
    apply wp_nil
    exact hCont res st1.globals st1.mem A1 hInv1 hExt1 hSC1 hBuf1 hresV hresD

end Proofs.SubstAbstract
