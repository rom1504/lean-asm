import Proofs.SubstRec.Common

namespace Proofs.SubstRec

open Wasm Wasm.VCG Wasm.Hoare Spec Generated.All Generated.Vertical Proofs.VerticalCore

/-! ### Section 3B: Full Recursive Instantiation (`$r2_inst_rev_closed_rec` 131 & `$r2_inst_rev_closed` 132) -/

/-- Decoded instruction list for `$r2_inst_rev_closed_rec` (func 131). -/
def r2InstRevClosedRecBlock : List Instr :=
  [.localGet 6, .i32Const 4, .i32Eq,
   .ifElse .empty
     [.localGet 5, .i32Load 2 4, .localSet 7,
      .localGet 5, .i32Load 2 8, .localSet 8,
      .localGet 7, .i32Const 5, .i32Shl, .localSet 10,
      .localGet 10, .i32Load 2 109051928, .localGet 3, .i32LeU,
      .ifElse .i32 [.localGet 7]
        [.localGet 10, .i32Load 2 109051904, .i32Eqz,
         .ifElse .i32
           [.localGet 7, .localGet 10, .i32Load 2 109051908, .localGet 1, .localGet 2, .localGet 3, .call FuncId.r2_subst_bvar_leaf]
           [.localGet 7, .localGet 1, .localGet 2, .localGet 3, .localGet 4, .call FuncId.r2_inst_rev_closed_rec]],
      .localSet 11,
      .localGet 8, .i32Const 5, .i32Shl, .localSet 10,
      .localGet 10, .i32Load 2 109051928, .localGet 3, .i32LeU,
      .ifElse .i32 [.localGet 8]
        [.localGet 10, .i32Load 2 109051904, .i32Eqz,
         .ifElse .i32
           [.localGet 8, .localGet 10, .i32Load 2 109051908, .localGet 1, .localGet 2, .localGet 3, .call FuncId.r2_subst_bvar_leaf]
           [.localGet 8, .localGet 1, .localGet 2, .localGet 3, .localGet 4, .call FuncId.r2_inst_rev_closed_rec]],
      .localSet 12,
      .localGet 11, .localGet 7, .i32Eq, .localGet 12, .localGet 8, .i32Eq, .i32And,
      .ifElse .i32 [.localGet 0] [.localGet 11, .localGet 12, .call fid_expr_mk_app],
      .localSet 15, .br 1] [],
   .localGet 6, .i32Const 5, .i32Eq, .localGet 6, .i32Const 6, .i32Eq, .i32Or,
   .ifElse .empty
     [.localGet 5, .i32Load 2 8, .localSet 8,
      .localGet 5, .i32Load 2 12, .localSet 9,
      .localGet 3, .i32Const 1, .i32Add, .localSet 14,
      .localGet 8, .i32Const 5, .i32Shl, .i32Load 2 109051928, .localGet 3, .i32LeU,
      .ifElse .i32 [.localGet 8] [.localGet 8, .localGet 1, .localGet 2, .localGet 3, .localGet 4, .call FuncId.r2_inst_rev_closed_rec],
      .localSet 11,
      .localGet 9, .i32Const 5, .i32Shl, .i32Load 2 109051928, .localGet 14, .i32LeU,
      .ifElse .i32 [.localGet 9] [.localGet 9, .localGet 1, .localGet 2, .localGet 14, .localGet 4, .call FuncId.r2_inst_rev_closed_rec],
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
      .localGet 8, .localGet 1, .localGet 2, .localGet 3, .localGet 4, .call FuncId.r2_inst_rev_closed_rec, .localSet 11,
      .localGet 9, .localGet 1, .localGet 2, .localGet 3, .localGet 4, .call FuncId.r2_inst_rev_closed_rec, .localSet 12,
      .localGet 10, .localGet 1, .localGet 2, .localGet 3, .i32Const 1, .i32Add, .localGet 4, .call FuncId.r2_inst_rev_closed_rec, .localSet 13,
      .localGet 11, .localGet 8, .i32Eq, .localGet 12, .localGet 9, .i32Eq, .i32And,
      .localGet 13, .localGet 10, .i32Eq, .i32And,
      .ifElse .i32 [.localGet 0] [.localGet 5, .i32Load 2 4, .localGet 11, .localGet 12, .localGet 13, .call fid_expr_mk_let],
      .localSet 15, .br 1] [],
   .localGet 6, .i32Const 10, .i32Eq,
   .ifElse .empty
     [.localGet 5, .i32Load 2 12, .localSet 9,
      .localGet 9, .localGet 1, .localGet 2, .localGet 3, .localGet 4, .call FuncId.r2_inst_rev_closed_rec, .localSet 11,
      .localGet 11, .localGet 9, .i32Eq,
      .ifElse .i32 [.localGet 0] [.localGet 5, .i32Load 2 4, .localGet 5, .i32Load 2 8, .localGet 11, .call fid_expr_mk_proj],
      .localSet 15, .br 1] [],
   .localGet 6, .i32Const 11, .i32Eq,
   .ifElse .empty
     [.localGet 5, .i32Load 2 4, .localSet 7,
      .localGet 7, .localGet 1, .localGet 2, .localGet 3, .localGet 4, .call FuncId.r2_inst_rev_closed_rec, .localSet 11,
      .localGet 11, .localGet 7, .i32Eq,
      .ifElse .i32 [.localGet 0] [.localGet 11, .call FuncId.expr_mk_mdata],
      .localSet 15, .br 1] [],
   .localGet 0, .ret]

def r2InstRevClosedRecInstrs : List Instr :=
  [.i32Const 109051904, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .localSet 5,
   .localGet 5, .i32Load 2 24, .localGet 3, .i32LeU,
   .ifElse .empty [.localGet 0, .ret] [],
   .localGet 5, .i32Load 2 0, .localSet 6,
   .localGet 6, .i32Eqz,
   .ifElse .empty
     [.localGet 0, .localGet 5, .i32Load 2 4, .localGet 1, .localGet 2, .localGet 3, .call FuncId.r2_subst_bvar_leaf, .ret] [],
   .i32Const 939524096, .localGet 0, .i32Const 2654435761, .i32Mul,
   .localGet 3, .i32Const 2246822507, .i32Mul, .i32Xor,
   .i32Const 20, .i32ShrU, .i32Const 4, .i32Shl, .i32Add, .localSet 16,
   .localGet 16, .i32Load 2 12, .localGet 4, .i32Eq,
   .localGet 16, .i32Load 2 0, .localGet 0, .i32Eq,
   .localGet 16, .i32Load 2 4, .localGet 3, .i32Eq,
   .i32And, .i32And,
   .ifElse .empty [.localGet 16, .i32Load 2 8, .ret] [],
   .block .empty r2InstRevClosedRecBlock,
   .localGet 16, .localGet 0, .i32Store 2 0,
   .localGet 16, .localGet 3, .i32Store 2 4,
   .localGet 16, .localGet 15, .i32Store 2 8,
   .localGet 16, .localGet 4, .i32Store 2 12,
   .localGet 15]

set_option maxRecDepth 8192 in
theorem decode_spec_131 :
    Decode.decodeBody spec_131.rawBytes = some ⟨12, r2InstRevClosedRecInstrs⟩ := rfl

/-- Shared prefix for `$r2_inst_rev_closed_rec`: handles `lbr ≤ depth`, `tag == 0` (`call 130`),
    and inline L2 Subst Cache hit; passes opaque `loc` into the `block` + cache-store tail. -/
theorem wp_r2_inst_prefix {env : ModuleEnv} {envV : VEnv} {lctx : VLctx}
    {argsPtr n : UInt32} {args : List VExpr}
    (C : SubstCtorContract env envV lctx argsPtr n.toNat)
    (hEnv130 : env 130 = some spec_130)
    {m g} (A : ArenaValid m g envV lctx) (e depth epoch : UInt32)
    (hInv : C.inv A) (hArgs : ArgsValid A argsPtr n.toNat args)
    (hSC : SubstCacheValid A epoch (fun ex d => VExpr.instantiateRevClosed args d ex))
    (heV : A.exprValid e)
    (hRest : ∀ loc : Nat → UInt32,
      loc 0 = e → loc 1 = argsPtr → loc 2 = n → loc 3 = depth → loc 4 = epoch →
      loc 5 = exprAddr e → loc 6 = m.read32 (exprAddr e) → loc 16 = r2CacheAddr e depth →
      m.read32 (exprAddr e) ≠ 0 →
      WasmWP env
        [.block .empty r2InstRevClosedRecBlock,
         .localGet 16, .localGet 0, .i32Store 2 0,
         .localGet 16, .localGet 3, .i32Store 2 4,
         .localGet 16, .localGet 15, .i32Store 2 8,
         .localGet 16, .localGet 4, .i32Store 2 12,
         .localGet 15]
        ⟨loc, g, m, []⟩
        (FuncPost (fun st' =>
          ∃ res, st'.stack = [res] ∧
          ∃ A' : ArenaValid st'.mem st'.globals envV lctx,
            C.inv A' ∧ ArenaExt A A' ∧
            SubstCacheValid A' epoch (fun ex d => VExpr.instantiateRevClosed args d ex) ∧
            BufPreserved m st'.mem argsPtr n.toNat ∧
            A'.exprValid res ∧
            A'.denoteExpr res = VExpr.instantiateRevClosed args depth.toNat (A.denoteExpr e)))) :
    WasmWP env r2InstRevClosedRecInstrs ⟨initLocals [e, argsPtr, n, depth, epoch], g, m, []⟩
      (FuncPost (fun st' =>
        ∃ res, st'.stack = [res] ∧
        ∃ A' : ArenaValid st'.mem st'.globals envV lctx,
          C.inv A' ∧ ArenaExt A A' ∧
          SubstCacheValid A' epoch (fun ex d => VExpr.instantiateRevClosed args d ex) ∧
          BufPreserved m st'.mem argsPtr n.toNat ∧
          A'.exprValid res ∧
          A'.denoteExpr res = VExpr.instantiateRevClosed args depth.toNat (A.denoteExpr e))) := by
  have heLt := A.expr_valid_lt e heV
  have hmem := A.mem_size
  have h5 : (5 : UInt32) &&& 31 = 5 := by decide
  have h20 : (20 : UInt32) &&& 31 = 20 := by decide
  have h4 : (4 : UInt32) &&& 31 = 4 := by decide
  have hEA : (109051904 : UInt32) + (e <<< 5) = exprAddr e := rfl
  have hBnd24 := exprAddr_off_bnd hmem heLt 24 (by decide)
  have hBnd0 := exprAddr_off_bnd hmem heLt 0 (by decide)
  have hBnd4 := exprAddr_off_bnd hmem heLt 4 (by decide)
  unfold r2InstRevClosedRecInstrs FuncPost
  apply wp_i32Const; apply wp_localGet; apply wp_i32Const; apply wp_i32Shl; apply wp_i32Add; apply wp_localSet
  have hLoc5 : setAt (initLocals [e, argsPtr, n, depth, epoch]) 5
      ((109051904 : UInt32) + (initLocals [e, argsPtr, n, depth, epoch] 0 <<< (5 &&& 31))) 5 = exprAddr e := by
    simp [setAt, initLocals, h5, hEA]
  apply wp_localGet
  apply Wasm.VCG.wp_i32Load_add (by rw [hLoc5]; exact hBnd24.1) (by rw [hLoc5]; exact hBnd24.2)
  apply wp_localGet; apply wp_i32LeU
  by_cases hLbr : m.read32 (exprAddr e + 24) ≤ depth
  · apply wp_ifElse_true
    · rw [hLoc5]; simp [setAt, initLocals, hLbr, Wasm.boolToU32]
    apply wp_localGet; apply wp_ret
    have hLbrNat : (A.denoteExpr e).looseBVarRange ≤ depth.toNat := by
      rw [← A.expr_lbr_sound e heV]; exact UInt32.le_iff_toNat_le.mp hLbr
    refine ⟨Or.inr rfl, e, by simp [setAt, initLocals], A, hInv, ArenaExt.refl A, hSC, fun _ _ _ => rfl, heV, ?_⟩
    exact (VExpr.instantiateRevClosed_of_lbr_le args (A.denoteExpr e) depth.toNat hLbrNat).symm
  · apply wp_ifElse_false
    · rw [hLoc5]; simp [setAt, initLocals, hLbr, Wasm.boolToU32]
    apply wp_nil; apply wp_localGet
    apply Wasm.VCG.wp_i32Load_add (by rw [hLoc5]; exact hBnd0.1) (by rw [hLoc5]; exact hBnd0.2)
    apply wp_localSet; apply wp_localGet; apply wp_i32Eqz
    have hLoc5' : setAt (setAt (initLocals [e, argsPtr, n, depth, epoch]) 5
        ((109051904 : UInt32) + (initLocals [e, argsPtr, n, depth, epoch] 0 <<< (5 &&& 31)))) 6
        (m.read32 (setAt (initLocals [e, argsPtr, n, depth, epoch]) 5
          ((109051904 : UInt32) + (initLocals [e, argsPtr, n, depth, epoch] 0 <<< (5 &&& 31))) 5 + 0)) 5 = exprAddr e := by
      simp only [setAt, show ((5 : Nat) == 6) = false by decide, Bool.false_eq_true, ↓reduceIte]; exact hLoc5
    by_cases hTag0 : m.read32 (exprAddr e) = 0
    · apply wp_ifElse_true
      · rw [hLoc5]; simp [setAt, hTag0, Wasm.boolToU32, UInt32.add_zero]
      apply wp_localGet; apply wp_localGet
      apply Wasm.VCG.wp_i32Load_add (by rw [hLoc5']; exact hBnd4.1) (by rw [hLoc5']; exact hBnd4.2)
      apply wp_localGet; apply wp_localGet; apply wp_localGet
      have hDenBv : A.denoteExpr e = .bvar (m.read32 (exprAddr e + 4)).toNat := by
        have hns := A.expr_node_spec e heV
        cases hde : A.denoteExpr e <;> simp only [hde] at hns
        · rw [hns.2]
        all_goals simp [hTag0] at hns
      apply wp_call hEnv130 decode_spec_130 rfl
        (r2_subst_bvar_leaf_triple A argsPtr n args C hInv hArgs e (m.read32 (exprAddr e + 4)) depth heV hDenBv
          _ (by rw [hLoc5']; simp [setAt, initLocals]))
      intro st1 ⟨res, hstk1, A', hInv', hExt', hAgreeSC, hBuf', hresV, hresDen⟩
      refine ⟨[res], by rw [hstk1]; rfl, ?_⟩
      apply wp_ret
      have hSC' : SubstCacheValid A' epoch (fun ex d => VExpr.instantiateRevClosed args d ex) :=
        SubstCacheValid.of_disjoint_ext hExt' hSC hAgreeSC (C.old_valid_of_cache A A' hInv hInv' hExt' epoch)
      exact ⟨Or.inr rfl, res, rfl, A', hInv', hExt', hSC', hBuf', hresV, by rw [hDenBv]; exact hresDen⟩
    · apply wp_ifElse_false
      · rw [hLoc5]; simp [setAt, hTag0, Wasm.boolToU32, UInt32.add_zero]
      apply wp_nil
      apply wp_i32Const; apply wp_localGet; apply wp_i32Const; apply wp_i32Mul
      apply wp_localGet; apply wp_i32Const; apply wp_i32Mul; apply wp_i32Xor
      apply wp_i32Const; apply wp_i32ShrU; apply wp_i32Const; apply wp_i32Shl
      apply wp_i32Add; apply wp_localSet
      have ⟨hSlotLt, hAddrN, hSlotEq⟩ := r2CacheAddr_spec e depth
      have hCBnd : ∀ off : UInt32, off.toNat ≤ 12 →
          (r2CacheAddr e depth).toNat + off.toNat < 2 ^ 32 ∧
          (r2CacheAddr e depth).toNat + off.toNat + 4 ≤ m.sizeBytes := by
        intro off hoff; rw [hAddrN]; unfold Kernel.memSizeBytes at hmem; omega
      have hStep16 : ∀ loc16 : Nat → UInt32,
          loc16 0 = e → loc16 1 = argsPtr → loc16 2 = n → loc16 3 = depth → loc16 4 = epoch →
          loc16 5 = exprAddr e → loc16 6 = m.read32 (exprAddr e) → loc16 16 = r2CacheAddr e depth →
          WasmWP env
            [.localGet 16, .i32Load 2 12, .localGet 4, .i32Eq,
             .localGet 16, .i32Load 2 0, .localGet 0, .i32Eq,
             .localGet 16, .i32Load 2 4, .localGet 3, .i32Eq,
             .i32And, .i32And,
             .ifElse .empty [.localGet 16, .i32Load 2 8, .ret] [],
             .block .empty r2InstRevClosedRecBlock,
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
                SubstCacheValid A' epoch (fun ex d => VExpr.instantiateRevClosed args d ex) ∧
                BufPreserved m st'.mem argsPtr n.toNat ∧
                A'.exprValid res ∧
                A'.denoteExpr res = VExpr.instantiateRevClosed args depth.toNat (A.denoteExpr e))) := by
        intro loc16 h16_0 h16_1 h16_2 h16_3 h16_4 h16_5 h16_6 h16_16
        apply wp_localGet
        apply Wasm.VCG.wp_i32Load_add (by rw [h16_16]; exact (hCBnd 12 (by decide)).1) (by rw [h16_16]; exact (hCBnd 12 (by decide)).2)
        apply wp_localGet; apply wp_i32Eq
        apply wp_localGet
        apply Wasm.VCG.wp_i32Load_add (by rw [h16_16]; exact (hCBnd 0 (by decide)).1) (by rw [h16_16]; exact (hCBnd 0 (by decide)).2)
        apply wp_localGet; apply wp_i32Eq
        apply wp_localGet
        apply Wasm.VCG.wp_i32Load_add (by rw [h16_16]; exact (hCBnd 4 (by decide)).1) (by rw [h16_16]; exact (hCBnd 4 (by decide)).2)
        apply wp_localGet; apply wp_i32Eq
        apply wp_i32And; apply wp_i32And
        by_cases hHit : ((m.read32 (r2CacheAddr e depth + 12) == epoch) &&
            (m.read32 (r2CacheAddr e depth) == e) &&
            (m.read32 (r2CacheAddr e depth + 4) == depth)) = true
        · simp only [Bool.and_eq_true, beq_iff_eq] at hHit
          obtain ⟨⟨hEpEq, hEEq⟩, hDEq⟩ := hHit
          apply wp_ifElse_true
          · simp [h16_16, h16_0, h16_3, h16_4, hEpEq, hEEq, hDEq, Wasm.boolToU32, UInt32.add_zero]
          apply wp_localGet
          apply Wasm.VCG.wp_i32Load_add (by rw [h16_16]; exact (hCBnd 8 (by decide)).1) (by rw [h16_16]; exact (hCBnd 8 (by decide)).2)
          apply wp_ret
          rw [hSlotEq] at hEpEq hEEq hDEq
          have ⟨hresV, hresDen⟩ := hSC _ hSlotLt hEpEq (by rw [hEEq]; exact heV)
          rw [hEEq, hDEq] at hresDen
          refine ⟨Or.inr rfl, m.read32 (r2CacheAddr e depth + 8), by simp [h16_16], A, hInv, ArenaExt.refl A, hSC,
                  fun _ _ _ => rfl, by simpa [hSlotEq] using hresV, by simpa [hSlotEq] using hresDen⟩
        · have hMiss : ((m.read32 (r2CacheAddr e depth + 12) == epoch) &&
              (m.read32 (r2CacheAddr e depth) == e) &&
              (m.read32 (r2CacheAddr e depth + 4) == depth)) = false :=
            Bool.eq_false_iff.mpr hHit
          apply wp_ifElse_false
          · cases h1 : (m.read32 (r2CacheAddr e depth + 12) == epoch) <;>
            cases h2 : (m.read32 (r2CacheAddr e depth) == e) <;>
            cases h3 : (m.read32 (r2CacheAddr e depth + 4) == depth) <;>
            simp [h16_16, h16_0, h16_3, h16_4, Wasm.boolToU32, UInt32.add_zero, h1, h2, h3] at hMiss ⊢
          apply wp_nil
          exact hRest loc16 h16_0 h16_1 h16_2 h16_3 h16_4 h16_5 h16_6 h16_16 hTag0
      exact hStep16 _
        (by simp [setAt, initLocals]) (by simp [setAt, initLocals])
        (by simp [setAt, initLocals]) (by simp [setAt, initLocals])
        (by simp [setAt, initLocals]) (by simp only [setAt, show ((5 : Nat) == 16) = false by decide, Bool.false_eq_true, ↓reduceIte]; exact hLoc5')
        (by simp [setAt, initLocals, h5, hEA, UInt32.add_zero])
        (by simp [setAt, initLocals, h20, h4, r2CacheAddr])

/-- Shared child fast-path helper for `App` in `$r2_inst_rev_closed_rec`:
    handles `lbr ≤ depth`, `tag == 0` (`call 130`), else `call 131` via IH. -/
theorem wp_r2_inst_app_child {env : ModuleEnv} {envV : VEnv} {lctx : VLctx}
    {argsPtr n : UInt32} {args : List VExpr}
    (C : SubstCtorContract env envV lctx argsPtr n.toNat)
    (hEnv130 : env 130 = some spec_130) (hEnv131 : env 131 = some spec_131)
    {m g} (A : ArenaValid m g envV lctx)
    {child depth epoch : UInt32} {cIdx : Nat} {loc : Nat → UInt32} {tail : List Instr} {Q}
    (hcIdx : cIdx = 7 ∨ cIdx = 8)
    (hl1 : loc 1 = argsPtr) (hl2 : loc 2 = n) (hl3 : loc 3 = depth) (hl4 : loc 4 = epoch)
    (hlc : loc cIdx = child)
    (hInv : C.inv A) (hArgs : ArgsValid A argsPtr n.toNat args)
    (hSC : SubstCacheValid A epoch (fun ex d => VExpr.instantiateRevClosed args d ex))
    (hcV : A.exprValid child)
    (hRec : WasmTriple env
      (fun st => st = ⟨initLocals [child, argsPtr, n, depth, epoch], g, m, []⟩)
      r2InstRevClosedRecInstrs
      (FuncPost (fun st' =>
        ∃ res, st'.stack = [res] ∧
        ∃ A' : ArenaValid st'.mem st'.globals envV lctx,
          C.inv A' ∧ ArenaExt A A' ∧
          SubstCacheValid A' epoch (fun ex d => VExpr.instantiateRevClosed args d ex) ∧
          BufPreserved m st'.mem argsPtr n.toNat ∧
          A'.exprValid res ∧
          A'.denoteExpr res = VExpr.instantiateRevClosed args depth.toNat (A.denoteExpr child))))
    (hCont : ∀ (res : UInt32) (g' : Nat → UInt32) (m' : ByteMem) (A' : ArenaValid m' g' envV lctx),
      C.inv A' → ArenaExt A A' →
      SubstCacheValid A' epoch (fun ex d => VExpr.instantiateRevClosed args d ex) →
      BufPreserved m m' argsPtr n.toNat →
      A'.exprValid res →
      A'.denoteExpr res = VExpr.instantiateRevClosed args depth.toNat (A.denoteExpr child) →
      WasmWP env tail ⟨setAt loc 10 (child <<< 5), g', m', [res]⟩ Q) :
    WasmWP env
      ([.localGet cIdx, .i32Const 5, .i32Shl, .localSet 10,
        .localGet 10, .i32Load 2 109051928, .localGet 3, .i32LeU,
        .ifElse .i32 [.localGet cIdx]
          [.localGet 10, .i32Load 2 109051904, .i32Eqz,
           .ifElse .i32
             [.localGet cIdx, .localGet 10, .i32Load 2 109051908, .localGet 1, .localGet 2, .localGet 3, .call FuncId.r2_subst_bvar_leaf]
             [.localGet cIdx, .localGet 1, .localGet 2, .localGet 3, .localGet 4, .call FuncId.r2_inst_rev_closed_rec]]] ++ tail)
      ⟨loc, g, m, []⟩ Q := by
  have hcLt := A.expr_valid_lt child hcV
  have hmem := A.mem_size
  have h5 : (5 : UInt32) &&& 31 = 5 := by decide
  have hS24 := exprShl5_add_spec hcLt 24 (by decide)
  have hS0 := exprShl5_add_spec hcLt 0 (by decide)
  have hS4 := exprShl5_add_spec hcLt 4 (by decide)
  have h10ne : cIdx ≠ 10 := by omega
  dsimp only [List.cons_append, List.nil_append]
  apply wp_localGet; apply wp_i32Const; apply wp_i32Shl; apply wp_localSet
  rw [hlc, h5]
  apply wp_localGet
  apply Wasm.VCG.wp_i32Load_add (by simp [setAt]; exact hS24.2.1) (by simp [setAt]; exact Nat.le_trans hS24.2.2 hmem)
  apply wp_localGet; apply wp_i32LeU
  have hRd24 : m.read32 (child <<< 5 + 109051928) = m.read32 (exprAddr child + 24) := congrArg m.read32 hS24.1
  by_cases hLbr : m.read32 (exprAddr child + 24) ≤ depth
  · apply wp_ifElse_true
    · simp [setAt, hl3, hRd24, hLbr, Wasm.boolToU32]
    apply wp_localGet; apply wp_nil
    have hLbrNat : (A.denoteExpr child).looseBVarRange ≤ depth.toNat := by
      rw [← A.expr_lbr_sound child hcV]; exact UInt32.le_iff_toNat_le.mp hLbr
    rw [show setAt loc 10 (child <<< 5) cIdx = child by simp [setAt, h10ne, hlc]]
    exact hCont child g m A hInv (ArenaExt.refl A) hSC (fun _ _ _ => rfl) hcV
      (VExpr.instantiateRevClosed_of_lbr_le args (A.denoteExpr child) depth.toNat hLbrNat).symm
  · apply wp_ifElse_false
    · simp [setAt, hl3, hRd24, hLbr, Wasm.boolToU32]
    apply wp_localGet
    apply Wasm.VCG.wp_i32Load_add (by simp [setAt]; exact hS0.2.1) (by simp [setAt]; exact Nat.le_trans hS0.2.2 hmem)
    apply wp_i32Eqz
    have hRd0 : m.read32 (child <<< 5 + 109051904) = m.read32 (exprAddr child) := by
      simpa using congrArg m.read32 hS0.1
    by_cases hTag0 : m.read32 (exprAddr child) = 0
    · apply wp_ifElse_true
      · simp [setAt, hRd0, hTag0, Wasm.boolToU32]
      apply wp_localGet; apply wp_localGet
      apply Wasm.VCG.wp_i32Load_add (by simp [setAt]; exact hS4.2.1) (by simp [setAt]; exact Nat.le_trans hS4.2.2 hmem)
      apply wp_localGet; apply wp_localGet; apply wp_localGet
      have hRd4 : m.read32 (child <<< 5 + 109051908) = m.read32 (exprAddr child + 4) := congrArg m.read32 hS4.1
      have hDenBv : A.denoteExpr child = .bvar (m.read32 (exprAddr child + 4)).toNat := by
        have hns := A.expr_node_spec child hcV
        cases hde : A.denoteExpr child <;> simp only [hde] at hns
        · rw [hns.2]
        all_goals simp [hTag0] at hns
      apply wp_call hEnv130 decode_spec_130 rfl
        (r2_subst_bvar_leaf_triple A argsPtr n args C hInv hArgs child (m.read32 (exprAddr child + 4)) depth hcV hDenBv
          _ (by simp [setAt, h10ne, hlc, hl1, hl2, hl3, hRd4]))
      intro st1 ⟨res, hstk1, A', hInv', hExt', hAgreeSC, hBuf', hresV, hresDen⟩
      refine ⟨[res], by rw [hstk1]; rfl, ?_⟩
      apply wp_nil; apply wp_nil
      have hSC' : SubstCacheValid A' epoch (fun ex d => VExpr.instantiateRevClosed args d ex) :=
        SubstCacheValid.of_disjoint_ext hExt' hSC hAgreeSC (C.old_valid_of_cache A A' hInv hInv' hExt' epoch)
      exact hCont res st1.globals st1.mem A' hInv' hExt' hSC' hBuf' hresV (by rw [hDenBv]; exact hresDen)
    · apply wp_ifElse_false
      · simp [setAt, hRd0, hTag0, Wasm.boolToU32]
      apply wp_localGet; apply wp_localGet; apply wp_localGet; apply wp_localGet; apply wp_localGet
      apply wp_call hEnv131 decode_spec_131 rfl
        (hRec _ (by simp [setAt, h10ne, hlc, hl1, hl2, hl3, hl4]))
      intro st1 ⟨res, hstk1, A', hInv', hExt', hSC', hBuf', hresV, hresDen⟩
      refine ⟨[res], by rw [hstk1]; rfl, ?_⟩
      apply wp_nil; apply wp_nil
      exact hCont res st1.globals st1.mem A' hInv' hExt' hSC' hBuf' hresV hresDen

/-- Shared child fast-path helper for `Lam` / `ForallE` in `$r2_inst_rev_closed_rec`:
    handles `lbr ≤ depth`, else `call 131` via IH. -/
theorem wp_r2_inst_binder_child {env : ModuleEnv} {envV : VEnv} {lctx : VLctx}
    {argsPtr n : UInt32} {args : List VExpr}
    (C : SubstCtorContract env envV lctx argsPtr n.toNat)
    (hEnv131 : env 131 = some spec_131)
    {m g} (A : ArenaValid m g envV lctx)
    {child dVal epoch : UInt32} {cIdx dIdx : Nat} {loc : Nat → UInt32} {tail : List Instr} {Q}
    (hl1 : loc 1 = argsPtr) (hl2 : loc 2 = n) (hld : loc dIdx = dVal) (hl4 : loc 4 = epoch)
    (hlc : loc cIdx = child)
    (hInv : C.inv A)
    (hSC : SubstCacheValid A epoch (fun ex d => VExpr.instantiateRevClosed args d ex))
    (hcV : A.exprValid child)
    (hRec : WasmTriple env
      (fun st => st = ⟨initLocals [child, argsPtr, n, dVal, epoch], g, m, []⟩)
      r2InstRevClosedRecInstrs
      (FuncPost (fun st' =>
        ∃ res, st'.stack = [res] ∧
        ∃ A' : ArenaValid st'.mem st'.globals envV lctx,
          C.inv A' ∧ ArenaExt A A' ∧
          SubstCacheValid A' epoch (fun ex d => VExpr.instantiateRevClosed args d ex) ∧
          BufPreserved m st'.mem argsPtr n.toNat ∧
          A'.exprValid res ∧
          A'.denoteExpr res = VExpr.instantiateRevClosed args dVal.toNat (A.denoteExpr child))))
    (hCont : ∀ (res : UInt32) (g' : Nat → UInt32) (m' : ByteMem) (A' : ArenaValid m' g' envV lctx),
      C.inv A' → ArenaExt A A' →
      SubstCacheValid A' epoch (fun ex d => VExpr.instantiateRevClosed args d ex) →
      BufPreserved m m' argsPtr n.toNat →
      A'.exprValid res →
      A'.denoteExpr res = VExpr.instantiateRevClosed args dVal.toNat (A.denoteExpr child) →
      WasmWP env tail ⟨loc, g', m', [res]⟩ Q) :
    WasmWP env
      ([.localGet cIdx, .i32Const 5, .i32Shl, .i32Load 2 109051928, .localGet dIdx, .i32LeU,
        .ifElse .i32 [.localGet cIdx]
          [.localGet cIdx, .localGet 1, .localGet 2, .localGet dIdx, .localGet 4, .call FuncId.r2_inst_rev_closed_rec]] ++ tail)
      ⟨loc, g, m, []⟩ Q := by
  have hcLt := A.expr_valid_lt child hcV
  have hmem := A.mem_size
  have h5 : (5 : UInt32) &&& 31 = 5 := by decide
  have hS24 := exprShl5_add_spec hcLt 24 (by decide)
  dsimp only [List.cons_append, List.nil_append]
  apply wp_localGet; apply wp_i32Const; apply wp_i32Shl
  rw [hlc, h5]
  apply Wasm.VCG.wp_i32Load_add hS24.2.1 (Nat.le_trans hS24.2.2 hmem)
  apply wp_localGet; apply wp_i32LeU
  have hRd24 : m.read32 (child <<< 5 + 109051928) = m.read32 (exprAddr child + 24) := congrArg m.read32 hS24.1
  by_cases hLbr : m.read32 (exprAddr child + 24) ≤ dVal
  · apply wp_ifElse_true
    · simp [hld, hRd24, hLbr, Wasm.boolToU32]
    apply wp_localGet; apply wp_nil
    have hLbrNat : (A.denoteExpr child).looseBVarRange ≤ dVal.toNat := by
      rw [← A.expr_lbr_sound child hcV]; exact UInt32.le_iff_toNat_le.mp hLbr
    rw [hlc]
    exact hCont child g m A hInv (ArenaExt.refl A) hSC (fun _ _ _ => rfl) hcV
      (VExpr.instantiateRevClosed_of_lbr_le args (A.denoteExpr child) dVal.toNat hLbrNat).symm
  · apply wp_ifElse_false
    · simp [hld, hRd24, hLbr, Wasm.boolToU32]
    apply wp_localGet; apply wp_localGet; apply wp_localGet; apply wp_localGet; apply wp_localGet
    apply wp_call hEnv131 decode_spec_131 rfl
      (hRec _ (by simp [hlc, hl1, hl2, hld, hl4]))
    intro st1 ⟨res, hstk1, A', hInv', hExt', hSC', hBuf', hresV, hresDen⟩
    refine ⟨[res], by rw [hstk1]; rfl, ?_⟩
    apply wp_nil
    exact hCont res st1.globals st1.mem A' hInv' hExt' hSC' hBuf' hresV hresDen


/-- Postcondition for `$r2_inst_rev_closed_rec` (func 131). -/
abbrev R2InstPost {env : ModuleEnv} {envV : VEnv} {lctx : VLctx}
    {argsPtr n : UInt32} (C : SubstCtorContract env envV lctx argsPtr n.toNat)
    (args : List VExpr) {m g} (A : ArenaValid m g envV lctx)
    (e depth epoch : UInt32) : Control → ByteState → Prop :=
  FuncPost (fun st' =>
    ∃ res, st'.stack = [res] ∧
    ∃ A' : ArenaValid st'.mem st'.globals envV lctx,
      C.inv A' ∧ ArenaExt A A' ∧
      SubstCacheValid A' epoch (fun ex d => VExpr.instantiateRevClosed args d ex) ∧
      BufPreserved m st'.mem argsPtr n.toNat ∧
      A'.exprValid res ∧
      A'.denoteExpr res = VExpr.instantiateRevClosed args depth.toNat (A.denoteExpr e))

/-- Continuation after exiting `r2InstRevClosedRecBlock`. -/
abbrev R2InstBlockCont {env : ModuleEnv} {envV : VEnv} {lctx : VLctx}
    {argsPtr n : UInt32} (C : SubstCtorContract env envV lctx argsPtr n.toNat)
    (args : List VExpr) {m g} (A : ArenaValid m g envV lctx)
    (e depth epoch : UInt32) : Control → ByteState → Prop :=
  fun cb st1 =>
    match cb with
    | .normal | .br 0 =>
      WasmWP env
        [.localGet 16, .localGet 0, .i32Store 2 0,
         .localGet 16, .localGet 3, .i32Store 2 4,
         .localGet 16, .localGet 15, .i32Store 2 8,
         .localGet 16, .localGet 4, .i32Store 2 12,
         .localGet 15] st1
        (R2InstPost C args A e depth epoch)
    | .br (d + 1) => R2InstPost C args A e depth epoch (.br d) st1
    | .ret => R2InstPost C args A e depth epoch .ret st1

end Proofs.SubstRec
