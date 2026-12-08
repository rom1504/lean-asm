import Proofs.SubstAbstract.AppLamForall
import Proofs.SubstAbstract.LetMData
import Proofs.SubstRec.CacheTriples

/-!
  `Proofs.SubstAbstract.RecMain` — Flagship Bytecode Soundness Theorems for
  `$r2_abstract_range_rec` (func 135) and `$r2_abstract_range` (func 136).
-/

namespace Proofs.SubstAbstract

open Wasm Wasm.VCG Wasm.Hoare Spec Generated.All Generated.Vertical
open Proofs.VerticalCore Proofs.SubstRec

/-- **Flagship Theorem (`$r2_abstract_range_rec` 135 — Full Recursive Range Abstraction)**:
    For ANY `VExpr` DAG `e` in `ArenaValid`, FVar range `(fvarBase, fvarBase + n]`,
    arbitrary depth `depth`, and valid L2 Subst Cache at `epoch`, real compiled `spec_135`
    bytecode over `ByteMem` monotonically extends `ArenaValid`, preserves `SubstCacheValid`,
    and returns a valid node denoting `abstractRangeAt fvarBase.toNat n.toNat depth.toNat (A.denoteExpr e)`. -/
theorem r2_abstract_range_rec_triple
    (env : ModuleEnv) (envV : VEnv) (lctx : VLctx)
    (roBase : UInt32) (roLen : Nat)
    (C : SubstCtorContract env envV lctx roBase roLen)
    (hEnv135 : env FuncId.r2_abstract_range_rec = some spec_135)
    (hRoDisj : roBase.toNat + roLen * 4 ≤ 0x38000000 ∨ 0x38010000 ≤ roBase.toNat)
    (fvarBase n epoch : UInt32)
    (hHiNoWrap : fvarBase.toNat + n.toNat < 2 ^ 32) :
    ∀ (bound : Nat) {m g} (A : ArenaValid m g envV lctx) (e depth : UInt32),
      sizeOf (A.denoteExpr e) ≤ bound →
      depth.toNat + sizeOf (A.denoteExpr e) + n.toNat < 2 ^ 32 →
      C.inv A →
      SubstCacheValid A epoch (fun ex d => abstractRangeAt fvarBase.toNat n.toNat d ex) →
      A.exprValid e →
      WasmTriple env
        (fun st => st = ⟨initLocals [e, fvarBase, n, depth, epoch], g, m, []⟩)
        r2AbstractRangeRecInstrs
        (R2AbsPost C A e fvarBase n depth epoch)
  | 0, _, _, A, e, _, hBnd, _, _, _, _ => by
    exfalso; cases h : A.denoteExpr e <;> simp [h] at hBnd
  | bound + 1, m, g, A, e, depth, hBnd, hDepthBnd, hInv, hSC, heV => by
    have ih := fun {m' g'} =>
      r2_abstract_range_rec_triple env envV lctx roBase roLen C hEnv135 hRoDisj fvarBase n epoch hHiNoWrap
        bound (m := m') (g := g')
    rintro _ rfl
    apply wp_r2_abstract_prefix C A e fvarBase n depth epoch hHiNoWrap (by omega) hInv hSC heV
    intro loc hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl16 hTagNe1
    have hns := A.expr_node_spec e heV
    apply wp_block
    cases hDen : A.denoteExpr e with
    | fvar _ =>
      simp only [hDen] at hns; exact absurd hns.1 hTagNe1
    | bvar _ | sort _ | const _ _ | litNat _ _ _ | litStr _ =>
      simp only [hDen] at hns
      have hTagVal : m.read32 (exprAddr e) = 0 ∨ m.read32 (exprAddr e) = 2 ∨ m.read32 (exprAddr e) = 3 ∨
                     m.read32 (exprAddr e) = 8 ∨ m.read32 (exprAddr e) = 9 := by
        first
        | exact Or.inl hns.1
        | exact Or.inr (Or.inl hns.1)
        | exact Or.inr (Or.inr (Or.inl hns.1))
        | exact Or.inr (Or.inr (Or.inr (Or.inl hns.1)))
        | exact Or.inr (Or.inr (Or.inr (Or.inr hns.1)))
      exact r2_abs_case_leaf C A e fvarBase n depth epoch loc hl0 hl6 hInv hSC heV hTagVal
        (by simp [abstractRangeAt, hDen])
    | app fnV argV =>
      exact r2_abs_case_app C hEnv135 hRoDisj A e fvarBase n depth epoch loc hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl16
        hDen hBnd hDepthBnd hInv hSC heV ih
    | lam nm tyV bdV bi =>
      exact r2_abs_case_lam C hEnv135 hRoDisj A e fvarBase n depth epoch loc hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl16
        hDen hBnd hDepthBnd hInv hSC heV ih
    | forallE nm tyV bdV bi =>
      exact r2_abs_case_forallE C hEnv135 hRoDisj A e fvarBase n depth epoch loc hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl16
        hDen hBnd hDepthBnd hInv hSC heV ih
    | letE nm tyV valV bdV =>
      exact r2_abs_case_letE C hEnv135 hRoDisj A e fvarBase n depth epoch loc hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl16
        hDen hBnd hDepthBnd hInv hSC heV ih
    | proj sn idx sV =>
      exact r2_abs_case_proj C hEnv135 hRoDisj A e fvarBase n depth epoch loc hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl16
        hDen hBnd hDepthBnd hInv hSC heV ih
    | mdata innV =>
      exact r2_abs_case_mdata C hEnv135 hRoDisj A e fvarBase n depth epoch loc hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl16
        hDen hBnd hDepthBnd hInv hSC heV ih

/-- **Flagship Wrapper Theorem (`$r2_abstract_range` 136)**:
    Combines `$subst_next_epoch` (func 80) and `$r2_abstract_range_rec` (func 135) with the
    `n == 0`, `has_fvar == 0`, and FVar leaf fast paths. When the fresh epoch `nextEpochVal (g 21)`
    is unused in the L2 Subst Cache `[0x38000000, 0x38010000)`, returns a valid node denoting
    `abstractRange fvarBase.toNat n.toNat (A.denoteExpr e)`. -/
theorem r2_abstract_range_triple
    (env : ModuleEnv) (envV : VEnv) (lctx : VLctx)
    (roBase : UInt32) (roLen : Nat)
    (C : SubstCtorContract env envV lctx roBase roLen)
    (hEnv80 : env FuncId.subst_next_epoch = some spec_80)
    (hEnv135 : env FuncId.r2_abstract_range_rec = some spec_135)
    (hRoDisj : roBase.toNat + roLen * 4 ≤ 0x38000000 ∨ 0x38010000 ≤ roBase.toNat)
    {m g} (A : ArenaValid m g envV lctx) (e fvarBase n : UInt32)
    (hHiNoWrap : fvarBase.toNat + n.toNat < 2 ^ 32)
    (hSzBnd : sizeOf (A.denoteExpr e) + n.toNat < 2 ^ 32)
    (hInv : C.inv A)
    (hFreshEp : ∀ s : Nat, s < 4096 →
      m.read32 ((0x38000000 : UInt32) + UInt32.ofNat (s * 16) + 12) ≠ nextEpochVal (g 21))
    (heV : A.exprValid e) :
    WasmTriple env
      (fun st => st = ⟨initLocals [e, fvarBase, n], g, m, []⟩)
      r2AbstractRangeInstrs
      (FuncPost (fun st' =>
        ∃ res, st'.stack = [res] ∧
        ∃ A' : ArenaValid st'.mem st'.globals envV lctx,
          C.inv A' ∧ ArenaExt A A' ∧
          BufPreserved m st'.mem roBase roLen ∧
          A'.exprValid res ∧
          A'.denoteExpr res = abstractRange fvarBase.toNat n.toNat (A.denoteExpr e))) := by
  rintro _ rfl
  have heLt := A.expr_valid_lt e heV
  have hmem := A.mem_size
  have h5 : (5 : UInt32) &&& 31 = 5 := by decide
  have hEA : (109051904 : UInt32) + (e <<< 5) = exprAddr e := rfl
  have hBnd28 := exprAddr_off_bnd hmem heLt 28 (by decide)
  have hBnd0 := exprAddr_off_bnd hmem heLt 0 (by decide)
  have hBnd4 := exprAddr_off_bnd hmem heLt 4 (by decide)
  unfold r2AbstractRangeInstrs FuncPost abstractRange
  apply wp_localGet; apply wp_i32Eqz
  by_cases hn0 : n = 0
  · subst hn0
    apply wp_ifElse_true (by simp [initLocals, Wasm.boolToU32])
    apply wp_localGet; apply wp_ret
    refine ⟨Or.inr rfl, e, by simp [initLocals], A, hInv, ArenaExt.refl A, fun _ _ _ => rfl, heV, ?_⟩
    exact (abstractRangeAt_zero fvarBase.toNat (A.denoteExpr e) 0).symm
  · apply wp_ifElse_false (by simp [initLocals, hn0, Wasm.boolToU32])
    apply wp_nil
    apply wp_i32Const; apply wp_localGet; apply wp_i32Const; apply wp_i32Shl; apply wp_i32Add; apply wp_localSet
    have hLoc3 : setAt (initLocals [e, fvarBase, n]) 3
        ((109051904 : UInt32) + (initLocals [e, fvarBase, n] 0 <<< (5 &&& 31))) 3 = exprAddr e := by
      simp [setAt, initLocals, h5, hEA]
    apply wp_localGet
    apply Wasm.VCG.wp_i32Load_add (by rw [hLoc3]; exact hBnd28.1) (by rw [hLoc3]; exact hBnd28.2)
    apply wp_i32Eqz
    by_cases hFv0 : m.read32 (exprAddr e + 28) = 0
    · apply wp_ifElse_true (by rw [hLoc3, hFv0]; simp [Wasm.boolToU32])
      apply wp_localGet; apply wp_ret
      have hCf := containsFVar_false_of_flags_zero A heV hFv0
      refine ⟨Or.inr rfl, e, by simp [setAt, initLocals], A, hInv, ArenaExt.refl A, fun _ _ _ => rfl, heV, ?_⟩
      exact (abstractRangeAt_of_containsFVar_false fvarBase.toNat n.toNat (A.denoteExpr e) 0 hCf).symm
    · apply wp_ifElse_false (by rw [hLoc3]; simp [hFv0, Wasm.boolToU32])
      apply wp_nil; apply wp_localGet
      apply Wasm.VCG.wp_i32Load_add (by rw [hLoc3]; exact hBnd0.1) (by rw [hLoc3]; exact hBnd0.2)
      apply wp_i32Const; apply wp_i32Eq
      by_cases hTag1 : m.read32 (exprAddr e) = 1
      · apply wp_ifElse_true (by rw [hLoc3]; simp [hTag1, Wasm.boolToU32])
        apply wp_localGet
        apply Wasm.VCG.wp_i32Load_add (by rw [hLoc3]; exact hBnd4.1) (by rw [hLoc3]; exact hBnd4.2)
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
          apply wp_localGet; apply wp_localGet; apply wp_i32Sub
          let idx := (fvarBase + n) - fvId
          obtain ⟨fSpec, fb, hEnv64, hDec64, hPar64, hRes64, hTr64⟩ := C.mk_bvar_call A idx hInv
          apply wp_call hEnv64 hDec64 (by rw [hPar64]; rfl)
            (hTr64 _ (by simp [setAt, initLocals, h5, hEA, fvId, idx]))
          intro st1 ⟨res, hstk1, A1, hInv1, hExt1, _, hBuf1, hresV, hresD⟩
          refine ⟨[res], by rw [hstk1, hRes64]; rfl, ?_⟩
          apply wp_ret
          have hIdxToNat : idx.toNat = fvarBase.toNat + n.toNat - fvId.toNat := by
            change ((fvarBase + n) - fvId).toNat = _
            rw [UInt32.toNat_sub_of_le _ _ hIn.2, hHiVal]
          refine ⟨Or.inr rfl, res, rfl, A1, hInv1, hExt1, hBuf1, hresV, ?_⟩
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
          refine ⟨Or.inr rfl, e, by simp [setAt, initLocals], A, hInv, ArenaExt.refl A, fun _ _ _ => rfl, heV, ?_⟩
          rw [hFvarDen, abstractRangeAt]; simp [fvId, hOutNat]
      · apply wp_ifElse_false (by rw [hLoc3]; simp [hTag1, Wasm.boolToU32])
        apply wp_nil
        apply wp_localGet; apply wp_localGet; apply wp_localGet; apply wp_i32Const
        -- Call $subst_next_epoch (func 80)
        apply wp_call hEnv80 decode_spec_80 rfl (subst_next_epoch_triple env g m _ rfl)
        intro stEp ⟨hstkEp, hgEp, hmEp⟩
        refine ⟨[nextEpochVal (g 21)], by rw [hstkEp]; rfl, ?_⟩
        -- Build ArenaValid at bumped epoch g 21
        have hGlobEp : ∀ i : Nat, i ≠ 21 → stEp.globals i = g i := by
          intro i hi; rw [hgEp]; simp [setAt, hi]
        let Aep : ArenaValid stEp.mem stEp.globals envV lctx :=
          ArenaValid.of_subst_cache_mod A (by rw [hmEp]) (fun x _ => by rw [hmEp]) hGlobEp
        have hInvEp : C.inv Aep :=
          C.inv_of_subst_cache A Aep hInv rfl rfl (fun x _ => by rw [hmEp]) hGlobEp
        have hSCEp : SubstCacheValid Aep (nextEpochVal (g 21))
            (fun ex d => abstractRangeAt fvarBase.toNat n.toNat d ex) := by
          intro s hs; dsimp only; intro hEq
          rw [hmEp] at hEq
          exact absurd hEq (hFreshEp s hs)
        -- Call $r2_abstract_range_rec (func 135)
        apply wp_call hEnv135 decode_spec_135 rfl
          (r2_abstract_range_rec_triple env envV lctx roBase roLen C hEnv135 hRoDisj fvarBase n
            (nextEpochVal (g 21)) hHiNoWrap (sizeOf (A.denoteExpr e)) Aep e 0
            (Nat.le_refl _) (by change (0 : UInt32).toNat + sizeOf (A.denoteExpr e) + n.toNat < 2 ^ 32; simpa using hSzBnd) hInvEp hSCEp heV
            _ (by simp [setAt, initLocals]))
        intro st1 ⟨res, hstk1, A1, hInv1, hExt1, _, hBuf1, hresV, hresD⟩
        refine ⟨[res], by rw [hstk1]; rfl, ?_⟩
        apply wp_nil
        refine ⟨Or.inl rfl, res, rfl, A1, hInv1, hExt1, ?_, hresV, hresD⟩
        intro a ha1 ha2; rw [← hmEp]; exact hBuf1 a ha1 ha2

end Proofs.SubstAbstract
