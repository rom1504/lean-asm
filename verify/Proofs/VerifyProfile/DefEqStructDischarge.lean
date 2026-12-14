import Proofs.VerifyProfile.DefEqSpineHelpers
import Proofs.WhnfDefEqSound.DefEqStruct

/-!
  `Proofs.VerifyProfile.DefEqStructDischarge` — Wave 28 Track A2:
  Real-bytecode `PWPn` discharge of **`$r2_is_def_eq_spine`** (`spec_192`, 301B)
  on `GeneratedVerify.verifyKernelEnv`, using ONLY `ih.isDefEq` and `hLevelsEquiv`!
-/

namespace Proofs.VerifyProfile

open Wasm Wasm.Hoare Kernel Spec Generated.All Generated.Vertical Generated.Decoded
open Proofs.VerticalCore Proofs.VerticalLeaf Proofs.DeclAlloc Proofs.VerticalF2 Proofs.SubstRec Proofs.VerticalF3
open Proofs.CoreDttSound
open Proofs.WhnfDefEqSound (r2SpinePart1 r2SpinePart2 r2SpinePart3 r2IsDefEqSpineInstrs decode_r2_is_def_eq_spine
  pwpn_denote_tag3 pwpn_eq_of_bool_true pwpn_defEqPost_single)

set_option maxRecDepth 8192 in
theorem v_h192 : GeneratedVerify.verifyKernelEnv FuncId.r2_is_def_eq_spine = some spec_192 := rfl

/-- **Discharged `hSpine` (`$r2_is_def_eq_spine`, func 192, 301B)** directly from real
    `GeneratedVerify.verifyKernelEnv` bytecode using ONLY `ih.isDefEq` and `hLevelsEquiv`! -/
theorem v_call_r2_is_def_eq_spine {env : VEnv} {Inv : KnotInv env} {n : Nat}
    (ih : VerifyDefEqCoreKnotCallees env Inv n)
    (hLvlEq : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A →
      ∀ {e1 e2 : UInt32} (_ : A.exprValid e1) (_ : A.exprValid e2) {n1 n2 ls1 ls2},
        A.denoteExpr e1 = .const n1 ls1 → A.denoteExpr e2 = .const n2 ls2 → ∀ {locs rest is Q},
        (∀ r, (r ≠ 0 → VLevel.listEquiv ls1 ls2) →
          PWPn GeneratedVerify.verifyKernelEnv n is ⟨locs, g, m, r :: rest⟩ Q) →
        PWPn GeneratedVerify.verifyKernelEnv n (.call FuncId.r2_levels_equiv :: is)
          ⟨locs, g, m, m.read32 (exprAddr e2 + 12) :: m.read32 (exprAddr e2 + 8) :: m.read32 (exprAddr e1 + 12) :: m.read32 (exprAddr e1 + 8) :: rest⟩ Q) :
    VDefEqBin3Pwpn env Inv n FuncId.r2_is_def_eq_spine := by
  intro m g lctx A hI e1 e2 a3 h1V h2V locs rest is Q hk
  let Qcal : CtrlPred := DefEqPost Inv A e1 e2
  refine pwpn_call_step_le (Qcallee := Qcal) v_h192 (fun b hb => decode_r2_is_def_eq_spine hb) rfl ?_ ?_
  · unfold r2IsDefEqSpineInstrs r2SpinePart1 r2SpinePart2 r2SpinePart3
    simp only [List.cons_append, List.nil_append]
    apply pwpn_localGet; refine v_call_r2_strip_mdata_sem A h1V fun s1 hs1V hs1D => ?_; apply pwpn_localSet
    apply pwpn_localGet; simp only [setAt, initLocals, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    refine v_call_r2_strip_mdata_sem A h2V fun s2 hs2V hs2D => ?_; apply pwpn_localSet
    have hs1Eq : Spec.IsDefEq env lctx (A.denoteExpr e1) (A.denoteExpr s1) := by rw [hs1D]; exact stripMdataExpr_defEq _
    have hs2Eq : Spec.IsDefEq env lctx (A.denoteExpr e2) (A.denoteExpr s2) := by rw [hs2D]; exact stripMdataExpr_defEq _
    -- Part 3 helper: given head1 ≡ head2 and `peelAppN k` reaching them, compare args and return 1
    have hPart3 : ∀ {m2 g2} (A2 : ArenaValid m2 g2 env lctx), KnotFrame A A2 → Inv A2 →
        ∀ (hd1V hd2V : VExpr) (k : UInt32) (l2 : Nat → UInt32),
        l2 0 = e1 → l2 1 = e2 → l2 9 = k →
        peelAppN k.toNat (A.denoteExpr s1) = some hd1V → peelAppN k.toNat (A.denoteExpr s2) = some hd2V →
        Spec.IsDefEq env lctx hd1V hd2V →
        PWPn GeneratedVerify.verifyKernelEnv n
          ([.localGet 0, .call FuncId.r2_strip_mdata, .localSet 3,
            .localGet 1, .call FuncId.r2_strip_mdata, .localSet 4,
            .block .empty [.loop .empty [
              .localGet 9, .i32Eqz, .brIf 1,
              .localGet 3, .call FuncId.r2_expr_b, .localSet 7,
              .localGet 4, .call FuncId.r2_expr_b, .localSet 8,
              .localGet 7, .localGet 8, .i32Ne,
              .ifElse .empty [.localGet 7, .localGet 8, .call FuncId.is_def_eq, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] []] [],
              .localGet 3, .call FuncId.r2_expr_a, .call FuncId.r2_strip_mdata, .localSet 3,
              .localGet 4, .call FuncId.r2_expr_a, .call FuncId.r2_strip_mdata, .localSet 4,
              .localGet 9, .i32Const 1, .i32Sub, .localSet 9, .br 0]],
            .i32Const 1]) ⟨l2, g2, m2, []⟩ Qcal := by
      intro m2 g2 A2 hF2 hI2 hd1V hd2V k l2 hl0 hl1 hl9 hp1 hp2 hHeadEq
      have ⟨h1V2, h1D2⟩ := hF2.1.1 e1 h1V; have ⟨h2V2, h2D2⟩ := hF2.1.1 e2 h2V
      apply pwpn_localGet; rw [hl0]; refine v_call_r2_strip_mdata_sem A2 h1V2 fun s1' hs1'V hs1'D => ?_; apply pwpn_localSet
      apply pwpn_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl1]
      refine v_call_r2_strip_mdata_sem A2 h2V2 fun s2' hs2'V hs2'D => ?_; apply pwpn_localSet
      rw [h1D2, ← hs1D] at hs1'D; rw [h2D2, ← hs2D] at hs2'D
      apply pwpn_block
      let ArgInv : StatePred := fun s =>
        ∃ (AC : ArenaValid s.mem s.globals env lctx), KnotFrame A2 AC ∧ Inv AC ∧ s.stack = [] ∧
          AC.exprValid (s.locals 3) ∧ AC.exprValid (s.locals 4) ∧
          peelAppN (s.locals 9).toNat (AC.denoteExpr (s.locals 3)) = some hd1V ∧
          peelAppN (s.locals 9).toNat (AC.denoteExpr (s.locals 4)) = some hd2V ∧
          (Spec.IsDefEq env lctx (AC.denoteExpr (s.locals 3)) (AC.denoteExpr (s.locals 4)) →
            Spec.IsDefEq env lctx (A.denoteExpr e1) (A.denoteExpr e2))
      have hInitImp : Spec.IsDefEq env lctx (A2.denoteExpr s1') (A2.denoteExpr s2') → Spec.IsDefEq env lctx (A.denoteExpr e1) (A.denoteExpr e2) := fun h => by
        rw [hs1'D, hs2'D] at h; exact Spec.IsDefEq.trans hs1Eq (Spec.IsDefEq.trans h (Spec.IsDefEq.symm hs2Eq))
      refine pwpn_loop ArgInv ⟨A2, KnotFrame.refl A2, hI2, rfl, by simp [setAt, hs1'V], by simp [setAt, hs2'V],
        by simp [setAt, hl9, hs1'D, hp1], by simp [setAt, hl9, hs2'D, hp2], by simp [setAt]; exact hInitImp⟩ fun sA hIA => ?_
      obtain ⟨AC, hFC, hIC, hstkC, hc1V, hc2V, hp1C, hp2C, hImpC⟩ := hIA
      rcases sA with ⟨lC, gC, mC, stkC⟩; dsimp only at hstkC hc1V hc2V hp1C hp2C hImpC; subst hstkC
      apply pwpn_localGet; apply pwpn_i32Eqz; apply pwpn_brIf
      · intro hz
        have h9z : (lC 9).toNat = 0 := by
          have h0 : lC 9 = 0 := beq_iff_eq.mp (by cases hb : (lC 9 == 0) <;> simp [hb, boolToU32] at hz ⊢)
          rw [h0]; rfl
        rw [h9z, peelAppN, Option.some.injEq] at hp1C hp2C
        apply pwpn_i32Const; apply pwpn_nil
        exact pwpn_defEqPost_single AC (KnotFrame.trans hF2 hFC) hIC (fun _ => hImpC (by rw [hp1C, hp2C]; exact hHeadEq))
      · intro hnz
        have h9ne : lC 9 ≠ 0 := fun h0 => by rw [h0] at hnz; simp [boolToU32] at hnz
        have h9pos : 0 < (lC 9).toNat := Nat.pos_of_ne_zero (fun h0 => h9ne (UInt32.toNat_inj.mp h0))
        obtain ⟨k', hk'⟩ : ∃ k', (lC 9).toNat = k' + 1 := ⟨(lC 9).toNat - 1, by omega⟩
        rw [hk'] at hp1C hp2C
        have ht4_1 : (AC.denoteExpr (lC 3)).tag = 4 := by cases hd : AC.denoteExpr (lC 3) <;> simp [hd, peelAppN] at hp1C; rfl
        have ht4_2 : (AC.denoteExpr (lC 4)).tag = 4 := by cases hd : AC.denoteExpr (lC 4) <;> simp [hd, peelAppN] at hp2C; rfl
        obtain ⟨hfn1V, harg1V, hdApp1⟩ := denote_tag4_app AC hc1V ht4_1
        obtain ⟨hfn2V, harg2V, hdApp2⟩ := denote_tag4_app AC hc2V ht4_2
        rw [hdApp1, peelAppN] at hp1C; rw [hdApp2, peelAppN] at hp2C
        apply pwpn_localGet; refine v_call_expr_b AC hc1V ?_; apply pwpn_localSet
        apply pwpn_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
        refine v_call_expr_b AC hc2V ?_; apply pwpn_localSet
        let BlockQ3 : CtrlPred := fun c1 st1 => match c1 with
          | .normal | .br 0 => PWPn GeneratedVerify.verifyKernelEnv n [.i32Const 1] st1 Qcal
          | .br (d + 1) => Qcal (.br d) st1 | .ret => Qcal .ret st1
        have hStepNext : ∀ {mD gD} (AD : ArenaValid mD gD env lctx), KnotFrame AC AD → Inv AD →
            Spec.IsDefEq env lctx (AC.denoteExpr (mC.read32 (exprAddr (lC 3) + 8))) (AC.denoteExpr (mC.read32 (exprAddr (lC 4) + 8))) →
            PWPn GeneratedVerify.verifyKernelEnv n
              [.localGet 3, .call FuncId.r2_expr_a, .call FuncId.r2_strip_mdata, .localSet 3,
               .localGet 4, .call FuncId.r2_expr_a, .call FuncId.r2_strip_mdata, .localSet 4,
               .localGet 9, .i32Const 1, .i32Sub, .localSet 9, .br 0]
              ⟨setAt (setAt lC 7 (mC.read32 (exprAddr (lC 3) + 8))) 8 (mC.read32 (exprAddr (lC 4) + 8)), gD, mD, []⟩
              (fun c st' => match c with
                | .normal => PWPn GeneratedVerify.verifyKernelEnv n [] st' BlockQ3
                | .br 0 => ArgInv st' | .br (d + 1) => BlockQ3 (.br d) st' | .ret => Qcal .ret st') := by
          intro mD gD AD hFD hID hArgEq
          have ⟨hc1VD, hc1DD⟩ := hFD.1.1 (lC 3) hc1V; have ⟨hc2VD, hc2DD⟩ := hFD.1.1 (lC 4) hc2V
          have hns1D := AD.expr_node_spec (lC 3) hc1VD; rw [hc1DD, hdApp1] at hns1D
          have hns2D := AD.expr_node_spec (lC 4) hc2VD; rw [hc2DD, hdApp2] at hns2D
          apply pwpn_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
          refine v_call_expr_a AD hc1VD ?_; refine v_call_r2_strip_mdata_sem AD hns1D.2.1 fun r1 hr1V hr1D => ?_; apply pwpn_localSet
          apply pwpn_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
          refine v_call_expr_a AD hc2VD ?_; refine v_call_r2_strip_mdata_sem AD hns2D.2.1 fun r2 hr2V hr2D => ?_; apply pwpn_localSet
          apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Sub; apply pwpn_localSet; apply pwpn_br
          rw [hns1D.2.2.1] at hr1D; rw [hns2D.2.2.1] at hr2D
          have hSub : (lC 9 - 1).toNat = k' := by
            rw [UInt32.toNat_sub_of_le (lC 9) 1 (UInt32.le_iff_toNat_le.mpr (by rw [show (1 : UInt32).toNat = 1 from rfl]; omega)), show (1 : UInt32).toNat = 1 from rfl]; omega
          refine ⟨AD, KnotFrame.trans hFC hFD, hID, rfl, by simp [setAt, hr1V], by simp [setAt, hr2V],
            by simp [setAt, hSub, hr1D, hp1C], by simp [setAt, hSub, hr2D, hp2C], fun hNextEq => ?_⟩
          simp only [setAt, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hr1D, hr2D] at hNextEq
          have hfnEq := Spec.IsDefEq.trans (stripMdataExpr_defEq _) (Spec.IsDefEq.trans hNextEq (Spec.IsDefEq.symm (stripMdataExpr_defEq _)))
          exact hImpC (by rw [hdApp1, hdApp2]; exact Spec.IsDefEq.app hfnEq hArgEq)
        apply pwpn_localGet; apply pwpn_localGet; apply pwpn_i32Ne; apply pwpn_ifElse
        · intro _; apply pwpn_localGet; apply pwpn_localGet
          simp only [setAt, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
          refine v_call_is_def_eq_knot ih AC hIC harg1V harg2V fun mD gD AD rD hFD hID hrD => ?_
          apply pwpn_i32Eqz; apply pwpn_ifElse
          · intro _; apply pwpn_i32Const; apply pwpn_ret
            exact pwpn_defEqPost_single AD (KnotFrame.trans hF2 (KnotFrame.trans hFC hFD)) hID (fun h => absurd rfl h)
          · intro hnzD; apply pwpn_nil; apply pwpn_nil
            exact hStepNext AD hFD hID (hrD (fun h0 => by rw [h0] at hnzD; simp [boolToU32] at hnzD))
        · intro heqF; apply pwpn_nil
          have hArgId : mC.read32 (exprAddr (lC 3) + 8) = mC.read32 (exprAddr (lC 4) + 8) :=
            Classical.byContradiction fun hne => by
              simp only [setAt, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at heqF
              have hbt : (mC.read32 (exprAddr (lC 3) + 8) != mC.read32 (exprAddr (lC 4) + 8)) = true := bne_iff_ne.mpr hne
              simp [hbt, boolToU32] at heqF
          exact hStepNext AC (KnotFrame.refl AC) hIC (by rw [hArgId]; exact Spec.IsDefEq.refl _)
    -- Part 2 helper: head compatibility check after Part 1 loop
    have hPart2 : ∀ (l1 : Nat → UInt32),
        l1 0 = e1 → l1 1 = e2 → A.exprValid (l1 3) → A.exprValid (l1 4) →
        peelAppN (l1 9).toNat (A.denoteExpr s1) = some (A.denoteExpr (l1 3)) →
        peelAppN (l1 9).toNat (A.denoteExpr s2) = some (A.denoteExpr (l1 4)) →
        PWPn GeneratedVerify.verifyKernelEnv n
          ([.localGet 3, .localGet 4, .i32Ne,
            .ifElse .empty [
              .localGet 3, .call FuncId.r2_expr_tag, .localSet 5,
              .localGet 4, .call FuncId.r2_expr_tag, .localSet 6,
              .localGet 2,
              .ifElse .empty [
                .localGet 5, .i32Const 3, .i32Ne, .localGet 6, .i32Const 3, .i32Ne, .i32Or, .ifElse .empty [.i32Const 0, .ret] [],
                .localGet 3, .call FuncId.r2_expr_a, .localGet 4, .call FuncId.r2_expr_a, .i32Ne, .ifElse .empty [.i32Const 0, .ret] [],
                .localGet 3, .call FuncId.r2_expr_b, .localGet 3, .call FuncId.r2_expr_c,
                .localGet 4, .call FuncId.r2_expr_b, .localGet 4, .call FuncId.r2_expr_c,
                .call FuncId.r2_levels_equiv, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] []]
              [.localGet 5, .i32Const 4, .i32Eq, .localGet 6, .i32Const 4, .i32Eq, .i32Or, .ifElse .empty [.i32Const 0, .ret] [],
               .localGet 3, .localGet 4, .call FuncId.is_def_eq, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] []]] [],
            .localGet 0, .call FuncId.r2_strip_mdata, .localSet 3,
            .localGet 1, .call FuncId.r2_strip_mdata, .localSet 4,
            .block .empty [.loop .empty [
              .localGet 9, .i32Eqz, .brIf 1,
              .localGet 3, .call FuncId.r2_expr_b, .localSet 7,
              .localGet 4, .call FuncId.r2_expr_b, .localSet 8,
              .localGet 7, .localGet 8, .i32Ne,
              .ifElse .empty [.localGet 7, .localGet 8, .call FuncId.is_def_eq, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] []] [],
              .localGet 3, .call FuncId.r2_expr_a, .call FuncId.r2_strip_mdata, .localSet 3,
              .localGet 4, .call FuncId.r2_expr_a, .call FuncId.r2_strip_mdata, .localSet 4,
              .localGet 9, .i32Const 1, .i32Sub, .localSet 9, .br 0]],
            .i32Const 1]) ⟨l1, g, m, []⟩ Qcal := by
      intro l1 hl0 hl1 hh1V hh2V hp1 hp2
      apply pwpn_localGet; apply pwpn_localGet; apply pwpn_i32Ne; apply pwpn_ifElse
      · intro _
        apply pwpn_localGet; refine v_call_expr_tag A hh1V ?_; apply pwpn_localSet
        apply pwpn_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
        refine v_call_expr_tag A hh2V ?_; apply pwpn_localSet
        apply pwpn_localGet; apply pwpn_ifElse
        · intro _
          apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Ne; apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Ne; apply pwpn_i32Or; apply pwpn_ifElse
          · intro _; apply pwpn_i32Const; apply pwpn_ret; exact pwpn_defEqPost_single A (KnotFrame.refl A) hI (fun h => absurd rfl h)
          · intro ht3F; apply pwpn_nil
            have ht3_1 : (A.denoteExpr (l1 3)).tag = 3 := Classical.byContradiction fun hne => by
              simp only [setAt, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at ht3F
              have h1 : ((A.denoteExpr (l1 3)).tag != 3) = true := bne_iff_ne.mpr hne
              cases ((A.denoteExpr (l1 4)).tag != 3) <;> simp [h1, boolToU32] at ht3F
            have ht3_2 : (A.denoteExpr (l1 4)).tag = 3 := Classical.byContradiction fun hne => by
              simp only [setAt, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at ht3F
              have h2 : ((A.denoteExpr (l1 4)).tag != 3) = true := bne_iff_ne.mpr hne
              cases ((A.denoteExpr (l1 3)).tag != 3) <;> simp [h2, boolToU32] at ht3F
            obtain ⟨_, ls1, hd1C⟩ := pwpn_denote_tag3 A hh1V ht3_1; obtain ⟨_, ls2, hd2C⟩ := pwpn_denote_tag3 A hh2V ht3_2
            apply pwpn_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; refine v_call_expr_a A hh1V ?_
            apply pwpn_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; refine v_call_expr_a A hh2V ?_
            apply pwpn_i32Ne; apply pwpn_ifElse
            · intro _; apply pwpn_i32Const; apply pwpn_ret; exact pwpn_defEqPost_single A (KnotFrame.refl A) hI (fun h => absurd rfl h)
            · intro hnmF; apply pwpn_nil
              have hnmEq : m.read32 (exprAddr (l1 3) + 4) = m.read32 (exprAddr (l1 4) + 4) := Classical.byContradiction fun hne => by
                have hb : (m.read32 (exprAddr (l1 3) + 4) != m.read32 (exprAddr (l1 4) + 4)) = true := bne_iff_ne.mpr hne; simp [hb, boolToU32] at hnmF
              apply pwpn_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; refine v_call_expr_b A hh1V ?_
              apply pwpn_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; refine v_call_expr_c A hh1V ?_
              apply pwpn_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; refine v_call_expr_b A hh2V ?_
              apply pwpn_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; refine v_call_expr_c A hh2V ?_
              refine hLvlEq A hI hh1V hh2V hd1C hd2C fun rL hrL => ?_; apply pwpn_i32Eqz; apply pwpn_ifElse
              · intro _; apply pwpn_i32Const; apply pwpn_ret; exact pwpn_defEqPost_single A (KnotFrame.refl A) hI (fun h => absurd rfl h)
              · intro hrLnz; (repeat apply pwpn_nil)
                exact hPart3 A (KnotFrame.refl A) hI _ _ (l1 9) _ (by simp [setAt, hl0]) (by simp [setAt, hl1]) (by simp [setAt]) hp1 hp2
                  (by rw [hd1C, hd2C, hnmEq]; exact Spec.IsDefEq.const (hrL (fun h0 => by rw [h0] at hrLnz; simp [boolToU32] at hrLnz)))
        · intro _
          apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Eq; apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Eq; apply pwpn_i32Or; apply pwpn_ifElse
          · intro _; apply pwpn_i32Const; apply pwpn_ret; exact pwpn_defEqPost_single A (KnotFrame.refl A) hI (fun h => absurd rfl h)
          · intro _; apply pwpn_nil; apply pwpn_localGet; apply pwpn_localGet
            simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
            refine v_call_is_def_eq_knot ih A hI hh1V hh2V fun m2 g2 A2 r2 hF2 hI2 hr2 => ?_
            apply pwpn_i32Eqz; apply pwpn_ifElse
            · intro _; apply pwpn_i32Const; apply pwpn_ret; exact pwpn_defEqPost_single A2 hF2 hI2 (fun h => absurd rfl h)
            · intro hr2nz; (repeat apply pwpn_nil)
              exact hPart3 A2 hF2 hI2 _ _ (l1 9) _ (by simp [setAt, hl0]) (by simp [setAt, hl1]) (by simp [setAt]) hp1 hp2
                (hr2 (fun h0 => by rw [h0] at hr2nz; simp [boolToU32] at hr2nz))
      · intro heqF; apply pwpn_nil
        have hEqH : l1 3 = l1 4 := Classical.byContradiction fun hne => by
          have hb : (l1 3 != l1 4) = true := bne_iff_ne.mpr hne; simp [hb, boolToU32] at heqF
        exact hPart3 A (KnotFrame.refl A) hI _ _ (l1 9) l1 hl0 hl1 rfl hp1 hp2 (by rw [hEqH]; exact Spec.IsDefEq.refl _)
    -- Part 1: quick equality check + head/arity loop (tracking visited chain for Pigeonhole no-wrap!)
    apply pwpn_localGet; apply pwpn_localGet; apply pwpn_i32Eq; apply pwpn_ifElse
    · intro heq; apply pwpn_i32Const; apply pwpn_ret
      have hsEq : s1 = s2 := pwpn_eq_of_bool_true (by simpa [setAt] using heq)
      exact pwpn_defEqPost_single A (KnotFrame.refl A) hI (fun _ => Spec.IsDefEq.trans hs1Eq (by rw [hsEq]; exact Spec.IsDefEq.symm hs2Eq))
    · intro _; apply pwpn_nil; apply pwpn_i32Const; apply pwpn_localSet; apply pwpn_block
      let P1Inv : StatePred := fun s =>
        s.mem = m ∧ s.globals = g ∧ s.stack = [] ∧ s.locals 0 = e1 ∧ s.locals 1 = e2 ∧
        A.exprValid (s.locals 3) ∧ A.exprValid (s.locals 4) ∧
        peelAppN (s.locals 9).toNat (A.denoteExpr s1) = some (A.denoteExpr (s.locals 3)) ∧
        peelAppN (s.locals 9).toNat (A.denoteExpr s2) = some (A.denoteExpr (s.locals 4)) ∧
        ∃ L : List UInt32, L.length = (s.locals 9).toNat ∧ (∀ x ∈ L, A.exprValid x) ∧
          (∀ x ∈ L, sizeOf (A.denoteExpr (s.locals 3)) < sizeOf (A.denoteExpr x)) ∧ L.Nodup
      refine pwpn_loop P1Inv ⟨rfl, rfl, rfl, by simp [setAt, initLocals], by simp [setAt, initLocals],
        by simp [setAt, hs1V], by simp [setAt, hs2V], by simp [setAt, peelAppN], by simp [setAt, peelAppN],
        [], by simp [setAt], by simp, by simp, by simp⟩ fun sP hIP => ?_
      rcases sP with ⟨lP, gP, mP, stkP⟩; obtain ⟨hmP, hgP, hstkP, h0P, h1P, h3V, h4V, hp1P, hp2P, L, hLlen, hLval, hLsz, hLnd⟩ := hIP
      dsimp only at hmP hgP hstkP h0P h1P h3V h4V hp1P hp2P hLlen hLval hLsz hLnd; subst mP gP stkP
      apply pwpn_localGet; refine v_call_expr_tag A h3V ?_; apply pwpn_localSet
      apply pwpn_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
      refine v_call_expr_tag A h4V ?_; apply pwpn_localSet
      apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Ne; apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Ne; apply pwpn_i32Or; apply pwpn_brIf
      · intro _; exact hPart2 _ (by simp [setAt, h0P]) (by simp [setAt, h1P]) (by simp [setAt, h3V]) (by simp [setAt, h4V]) (by simp [setAt, hp1P]) (by simp [setAt, hp2P])
      · intro ht4F
        have ht4_1 : (A.denoteExpr (lP 3)).tag = 4 := Classical.byContradiction fun hne => by
          simp only [setAt, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at ht4F
          have h1 : ((A.denoteExpr (lP 3)).tag != 4) = true := bne_iff_ne.mpr hne
          cases ((A.denoteExpr (lP 4)).tag != 4) <;> simp [h1, boolToU32] at ht4F
        have ht4_2 : (A.denoteExpr (lP 4)).tag = 4 := Classical.byContradiction fun hne => by
          simp only [setAt, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at ht4F
          have h2 : ((A.denoteExpr (lP 4)).tag != 4) = true := bne_iff_ne.mpr hne
          cases ((A.denoteExpr (lP 3)).tag != 4) <;> simp [h2, boolToU32] at ht4F
        obtain ⟨hfn1V, _, hdApp1⟩ := denote_tag4_app A h3V ht4_1; obtain ⟨hfn2V, _, hdApp2⟩ := denote_tag4_app A h4V ht4_2
        apply pwpn_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
        refine v_call_expr_a A h3V ?_; refine v_call_r2_strip_mdata_sem A hfn1V fun ns1 hns1V hns1D => ?_; apply pwpn_localSet
        apply pwpn_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
        refine v_call_expr_a A h4V ?_; refine v_call_r2_strip_mdata_sem A hfn2V fun ns2 hns2V hns2D => ?_; apply pwpn_localSet
        apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Add; apply pwpn_localSet
        have hNewNd : (lP 3 :: L).Nodup := List.nodup_cons.mpr ⟨fun hmem => by have := hLsz (lP 3) hmem; omega, hLnd⟩
        have hNewVal : ∀ x ∈ lP 3 :: L, A.exprValid x := fun x hx => by rcases List.mem_cons.mp hx with rfl | hL; exact h3V; exact hLval x hL
        have hLenLe : (lP 3 :: L).length ≤ exprMaxEntries := valid_chain_lt_max A _ hNewVal hNewNd
        have hAdd : (lP 9 + 1).toNat = (lP 9).toNat + 1 := by
          simp only [List.length_cons, hLlen] at hLenLe; unfold exprMaxEntries at hLenLe
          rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl]; omega
        have hnp1 : peelAppN ((lP 9).toNat + 1) (A.denoteExpr s1) = some (A.denoteExpr ns1) := by
          rw [hns1D]; exact peelAppN_append_one (hdApp1 ▸ hp1P)
        have hnp2 : peelAppN ((lP 9).toNat + 1) (A.denoteExpr s2) = some (A.denoteExpr ns2) := by
          rw [hns2D]; exact peelAppN_append_one (hdApp2 ▸ hp2P)
        have hSzDrop : sizeOf (A.denoteExpr ns1) < sizeOf (A.denoteExpr (lP 3)) := by
          rw [hns1D, hdApp1]; have := stripMdataExpr_size_le (A.denoteExpr (m.read32 (exprAddr (lP 3) + 4)))
          simp only [VExpr.app.sizeOf_spec]; omega
        apply pwpn_localGet; apply pwpn_localGet; apply pwpn_i32Eq; apply pwpn_brIf
        · intro _
          exact hPart2 _ (by simp [setAt, h0P]) (by simp [setAt, h1P]) (by simp [setAt, hns1V]) (by simp [setAt, hns2V])
            (by simp [setAt, hAdd, hnp1]) (by simp [setAt, hAdd, hnp2])
        · intro _; apply pwpn_br
          refine ⟨rfl, rfl, rfl, by simp [setAt, h0P], by simp [setAt, h1P], by simp [setAt, hns1V], by simp [setAt, hns2V],
            by simp [setAt, hAdd, hnp1], by simp [setAt, hAdd, hnp2], lP 3 :: L, by simp [setAt, hAdd, hLlen], hNewVal,
            fun x hx => ?_, hNewNd⟩
          simp only [setAt, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
          rcases List.mem_cons.mp hx with rfl | hL
          · exact hSzDrop
          · have := hLsz x hL; omega
  · intro cb resSt hcb hPost rv hrv
    cases hstk : resSt.stack with | nil => rw [hstk] at hrv; cases hrv | cons r _ =>
      rw [hstk, show spec_192.numResults = 1 from rfl] at hrv; simp only [takeResults, Option.some.injEq] at hrv; subst hrv
      obtain ⟨A', hF, hI', hDeq⟩ := hPost hcb r (by simp [hstk, takeResults])
      exact hk resSt.mem resSt.globals A' r hF hI' hDeq

end Proofs.VerifyProfile
