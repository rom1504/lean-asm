import Proofs.VerifyProfile.AuxLeafVerify

/-!
  `Proofs.VerifyProfile.AuxSpOverflow` — Wave 28 Track A1:
  Zero-assumption real-bytecode Work-Stack-B overflow discharge (`spOverflow_all_pwpn_real`)
  for `$chk_infer_lam`, `$chk_infer_forall` (`spec_240`), and `$chk_infer_let` (`spec_243`)
  when `0x3BFFFFF0 < (g 10).toNat ≤ 0x3C000000`, discharging `InferTypeAuxOps.spOverflow_binder`!
-/

namespace Proofs.VerifyProfile

open Wasm Wasm.Hoare Kernel Spec Generated.All Generated.Vertical Generated.Decoded
open Proofs.VerticalCore Proofs.VerticalLeaf Proofs.VerticalF3 Proofs.CoreDttSound
open Proofs.InferAppBinder (chkInferBinderInstrs chkInferLamInstrs chkInferForallInstrs
  r2LctxSaveInstrs decode_spec_118 decode_spec_206 decode_spec_209 decode_spec_240
  chk_infer_binder_count_loop_pwp wrapForall wrapLam)

private theorem spOverflow_arith {sp n : UInt32}
    (hSpGt : 0x3BFFFFF0 < sp.toNat) (hSpLe : sp.toNat ≤ 0x3C000000) (hnLt : n.toNat < 2 ^ 28) :
    (boolToU32 (decide (sp + (n <<< ((2 : UInt32) &&& 31)) + (n <<< ((2 : UInt32) &&& 31)) > 0x3BFFFFF0)) != 0) = true := by
  have hsh : (n <<< ((2 : UInt32) &&& 31)).toNat = n.toNat * 4 := by
    rw [show ((2 : UInt32) &&& 31) = 2 by decide, UInt32.toNat_shiftLeft,
      show (2 : UInt32).toNat % 32 = 2 by decide, Nat.shiftLeft_eq]
    have : n.toNat * 2 ^ 2 < 2 ^ 32 := by omega
    rw [Nat.mod_eq_of_lt this]
  have h1 : (sp + (n <<< ((2 : UInt32) &&& 31))).toNat = sp.toNat + n.toNat * 4 := by
    rw [UInt32.toNat_add, hsh]; omega
  have h2 : (sp + (n <<< ((2 : UInt32) &&& 31)) + (n <<< ((2 : UInt32) &&& 31))).toNat =
      sp.toNat + n.toNat * 4 + n.toNat * 4 := by
    rw [UInt32.toNat_add, h1, hsh]; omega
  have hgt : sp + (n <<< ((2 : UInt32) &&& 31)) + (n <<< ((2 : UInt32) &&& 31)) > 0x3BFFFFF0 := by
    rw [gt_iff_lt, UInt32.lt_iff_toNat_lt, h2, show (0x3BFFFFF0 : UInt32).toNat = 0x3BFFFFF0 from rfl]; omega
  have hgt' : (0x3BFFFFF0 : UInt32) < sp + (n <<< 2) + (n <<< 2) := by
    rw [show (2 : UInt32) = (2 &&& 31 : UInt32) by decide]; exact gt_iff_lt.mp hgt
  simp [boolToU32, hgt']

/-- Zero-assumption Work-Stack-B overflow discharge for `$chk_infer_binder` (`spec_240`). -/
theorem spOverflow_binder_body_pwpn_real {envM : ModuleEnv} {env : VEnv} {Inv : KnotInv env}
    (hsub : SubInferHelperEnv envM)
    (h4 : envM FuncId.set_error = some spec_4)
    (h118 : envM FuncId.r2_lctx_save = some spec_118)
    (h206 : envM FuncId.chk_expr_tag = some spec_206)
    (h209 : envM FuncId.chk_expr_c = some spec_209)
    {n : Nat} {m g lctx} (A : ArenaValid m g env lctx) (e isForall : UInt32)
    (heV : A.exprValid e) (hSpGt : 0x3BFFFFF0 < (g 10).toNat) (heR : InferReady0 g (A.denoteExpr e)) :
    PWPn envM n chkInferBinderInstrs ⟨initLocals [e, isForall], g, m, []⟩ (InferPost Inv A e) := by
  unfold chkInferBinderInstrs
  apply pwpn_globalGet; apply pwpn_localSet
  apply pwpn_globalGet; apply pwpn_localSet
  refine pwpn_call_step_le (Qcallee := fun _ st => st.globals = g ∧ st.mem = m ∧ ∃ r, st.stack = [r])
    h118 (fun b h => Option.some.inj (h.symm.trans decode_spec_118)) rfl ?_ ?_
  · unfold r2LctxSaveInstrs
    obtain ⟨spG, bdG, hEG, hDG, hPG, hRG, hPwpG⟩ := r2CtxGet_pwp_real hsub m g
    refine pwpn_call_step_le hEG (fun b h => Option.some.inj (h.symm.trans hDG)) (by rw [hPG]; rfl) (fun f _ => hPwpG f) ?_
    intro cbG stG hcbG hPostG rvG hrvG
    cases hstkG : stG.stack with | nil => rw [hstkG, hRG] at hrvG; cases hrvG | cons rG _ =>
      rw [hstkG, hRG] at hrvG; simp only [takeResults, Option.some.injEq] at hrvG; subst hrvG
      obtain ⟨_, hmG, hgG⟩ := hPostG hcbG rG (by simp [hstkG, takeResults]); rw [hmG, hgG]
      apply pwpn_nil; exact ⟨rfl, rfl, rG, rfl⟩
  · intro _ stS _ ⟨hgS, hmS, savedCtx, hstkS⟩ rvS hrvS
    rw [hstkS] at hrvS; simp only [spec_118, takeResults, Option.some.injEq] at hrvS; subst hrvS; rw [hgS, hmS]
    apply pwpn_localSet; apply pwpn_i32Const; apply pwpn_i32Const; apply pwpn_localGet; apply pwpn_select; apply pwpn_localSet
    apply pwpn_localGet; apply pwpn_localSet; apply pwpn_i32Const; apply pwpn_localSet
    let loc0 := setAt (setAt (setAt (setAt (setAt (setAt (initLocals [e, isForall]) 2 (g 10)) 4 (g 6)) 15 savedCtx)
      8 (if isForall != 0 then 6 else 5)) 5 e) 6 0
    let cntInstr : Instr :=
      .block .empty
        [.loop .empty
          [.localGet 5, .call FuncId.chk_expr_tag, .localGet 8, .i32Ne, .brIf 1,
           .localGet 6, .i32Const 1, .i32Add, .localSet 6,
           .localGet 5, .call FuncId.chk_expr_c, .localSet 5, .br 0]]
    refine pwpn_seq (is1 := [cntInstr]) ?_
    have hCnt : Proofs.InferAppBinder.PWP envM [cntInstr] ⟨loc0, g, m, []⟩
        (fun c st1 => c = .normal ∧ st1.globals = g ∧ st1.mem = m ∧ st1.stack = [] ∧
          ∃ bs : List (VName × VExpr × UInt32),
            (∀ k, k ≠ 5 → k ≠ 6 → st1.locals k = loc0 k) ∧
            bs.length = (st1.locals 6).toNat ∧ A.exprValid (st1.locals 5) ∧
            A.denoteExpr e = (if isForall != 0 then wrapForall bs (A.denoteExpr (st1.locals 5))
              else wrapLam bs (A.denoteExpr (st1.locals 5)))) := by
      refine chk_infer_binder_count_loop_pwp A h206 h209 e isForall loc0
        (by simp [loc0, setAt]) (by simp [loc0, setAt]) (by simp [loc0, setAt]) heV (by have := heR.2.1; omega) ?_
      intro locC bs hlocCK hbsLen hbodyV0 hWrap
      exact Proofs.InferAppBinder.pwp_nil ⟨rfl, rfl, rfl, rfl, bs, hlocCK, hbsLen, hbodyV0, hWrap⟩
    refine (hCnt.to_pwpn n).weaken ?_
    intro c1 st1 ⟨hc1, hg1, hm1, hstk1, bs, hlocCK, hbsLen, _, hWrap⟩
    subst hc1; rcases st1 with ⟨locC, g1, m1, stk1⟩
    dsimp only at hg1 hm1 hstk1 hlocCK hbsLen hWrap; cases hg1; cases hm1; cases hstk1
    have hl2C : locC 2 = g 10 := by rw [hlocCK 2 (by decide) (by decide)]; simp [loc0, setAt]
    have hnLeSz : (locC 6).toNat ≤ sizeOf (A.denoteExpr e) := by
      have hW : ∀ (xs : List (VName × VExpr × UInt32)) (b : VExpr),
          xs.length ≤ sizeOf (if isForall != 0 then wrapForall xs b else wrapLam xs b) := by
        intro xs b; induction xs with
        | nil => simp
        | cons p ps ihp =>
          rcases p with ⟨nm, dm, bi⟩
          by_cases hF : (isForall != 0) = true <;> simp [hF, wrapForall, wrapLam] at ihp ⊢ <;> omega
      rw [← hbsLen, hWrap]; exact hW bs (A.denoteExpr (locC 5))
    apply pwpn_localGet; apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Shl; apply pwpn_i32Add; apply pwpn_localSet
    apply pwpn_localGet; apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Shl; apply pwpn_i32Add
    apply pwpn_i32Const; apply pwpn_i32GtU; apply pwpn_ifElse
    · intro _
      apply pwpn_i32Const; apply pwpn_localGet; apply pwpn_localGet
      refine pwpn_call_step_le h4 (fun b h => Option.some.inj (h.symm.trans (by rfl : Decode.decodeBody spec_4.rawBytes = some ⟨0, Proofs.DeclAlloc.setErrorInstrs⟩))) rfl (fun _ _ _ _ _ => trivial) ?_
      intro _ _ _ _ rv0 hrv0; simp only [spec_4, takeResults, Option.some.injEq] at hrv0; subst hrv0
      apply pwpn_i32Const; apply pwpn_ret
      intro _ ty htk hne; simp only [takeResults, Option.some.injEq, List.cons.injEq, and_true] at htk; exact absurd htk.symm hne
    · intro hFalse
      have hT := spOverflow_arith hSpGt heR.2.2.2.1 (Nat.lt_of_le_of_lt hnLeSz heR.2.1)
      simp only [setAt, beq_self_eq_true, show (6 == 3) = false by decide, Bool.false_eq_true, ↓reduceIte, hl2C] at hFalse
      rw [hT] at hFalse; cases hFalse

/-- Zero-assumption Work-Stack-B overflow discharge for `$chk_infer_let` (`spec_243`). -/
theorem spOverflow_let_pwpn_real {envM : ModuleEnv} {env : VEnv} {Inv : KnotInv env}
    (hsub : SubInferHelperEnv envM)
    (h4 : envM FuncId.set_error = some spec_4)
    (h118 : envM FuncId.r2_lctx_save = some spec_118)
    (h206 : envM FuncId.chk_expr_tag = some spec_206)
    (h210 : envM FuncId.chk_expr_d = some spec_210)
    {n : Nat} {m g lctx} (A : ArenaValid m g env lctx) (e : UInt32)
    (heV : A.exprValid e) (hSpGt : 0x3BFFFFF0 < (g 10).toNat) (heR : InferReady0 g (A.denoteExpr e)) :
    PWPn envM n body_chk_infer_let.instrs ⟨initLocals [e], g, m, []⟩ (InferPost Inv A e) := by
  unfold body_chk_infer_let
  apply pwpn_globalGet; apply pwpn_localSet
  apply pwpn_globalGet; apply pwpn_localSet
  refine pwpn_call_step_le (Qcallee := fun _ st => st.globals = g ∧ st.mem = m ∧ ∃ r, st.stack = [r])
    h118 (fun b h => Option.some.inj (h.symm.trans decode_spec_118)) rfl ?_ ?_
  · unfold r2LctxSaveInstrs
    obtain ⟨spG, bdG, hEG, hDG, hPG, hRG, hPwpG⟩ := r2CtxGet_pwp_real hsub m g
    refine pwpn_call_step_le hEG (fun b h => Option.some.inj (h.symm.trans hDG)) (by rw [hPG]; rfl) (fun f _ => hPwpG f) ?_
    intro cbG stG hcbG hPostG rvG hrvG
    cases hstkG : stG.stack with | nil => rw [hstkG, hRG] at hrvG; cases hrvG | cons rG _ =>
      rw [hstkG, hRG] at hrvG; simp only [takeResults, Option.some.injEq] at hrvG; subst hrvG
      obtain ⟨_, hmG, hgG⟩ := hPostG hcbG rG (by simp [hstkG, takeResults]); rw [hmG, hgG]
      apply pwpn_nil; exact ⟨rfl, rfl, rG, rfl⟩
  · intro _ stS _ ⟨hgS, hmS, savedCtx, hstkS⟩ rvS hrvS
    rw [hstkS] at hrvS; simp only [spec_118, takeResults, Option.some.injEq] at hrvS; subst hrvS; rw [hgS, hmS]
    apply pwpn_localSet; apply pwpn_localGet; apply pwpn_localSet; apply pwpn_i32Const; apply pwpn_localSet
    let loc0 := setAt (setAt (setAt (setAt (setAt (initLocals [e]) 1 (g 10)) 3 (g 6)) 13 savedCtx) 4 e) 5 0
    let cntInstr : Instr :=
      .block .empty
        [.loop .empty
          [.localGet 4, .call FuncId.chk_expr_tag, .i32Const 7, .i32Ne, .brIf 1,
           .localGet 5, .i32Const 1, .i32Add, .localSet 5,
           .localGet 4, .call FuncId.chk_expr_d, .localSet 4, .br 0]]
    refine pwpn_seq (is1 := [cntInstr]) ?_
    have hCnt : Proofs.InferAppBinder.PWP envM [cntInstr] ⟨loc0, g, m, []⟩
        (fun c st1 => c = .normal ∧ st1.globals = g ∧ st1.mem = m ∧ st1.stack = [] ∧
          (∀ k, k ≠ 4 → k ≠ 5 → st1.locals k = loc0 k) ∧ (st1.locals 5).toNat ≤ sizeOf (A.denoteExpr e)) := by
      let CInv : StatePred := fun s =>
        s.stack = [] ∧ s.globals = g ∧ s.mem = m ∧
        (∀ k, k ≠ 4 → k ≠ 5 → s.locals k = loc0 k) ∧
        A.exprValid (s.locals 4) ∧
        (s.locals 5).toNat + sizeOf (A.denoteExpr (s.locals 4)) ≤ sizeOf (A.denoteExpr e)
      apply Proofs.InferAppBinder.pwp_block
      refine Proofs.InferAppBinder.pwp_loop CInv ⟨rfl, rfl, rfl, fun _ _ _ => rfl, by simp [loc0, setAt]; exact heV, by simp [loc0, setAt]⟩ ?_
      intro s ⟨hstk, hgE, hmE, hlocK, hcurV, hSzI⟩
      rcases s with ⟨sl, sg, sm, ss⟩; dsimp only at hstk hgE hmE hlocK hcurV hSzI; cases hstk; cases hgE; cases hmE
      apply Proofs.InferAppBinder.pwp_localGet
      refine Proofs.InferAppBinder.pwp_call h206 decode_spec_206 rfl ?_
      refine Proofs.InferAppBinder.exprField_pwp A hcurV 0 (by decide) ?_
      intro _ resT htrT; simp only [spec_206, takeResults, Option.some.injEq] at htrT; rw [← htrT]
      simp only [List.cons_append, List.nil_append, UInt32.add_zero]
      apply Proofs.InferAppBinder.pwp_i32Const; apply Proofs.InferAppBinder.pwp_i32Ne; apply Proofs.InferAppBinder.pwp_brIf
      · intro _; exact Proofs.InferAppBinder.pwp_nil ⟨rfl, rfl, rfl, rfl, hlocK, by dsimp only; omega⟩
      · intro hIs7
        have hTag7 : m.read32 (exprAddr (sl 4)) = 7 := by
          simp only [boolToU32] at hIs7; by_cases h : m.read32 (exprAddr (sl 4)) = 7
          · exact h
          · simp [h] at hIs7
        have hns := A.expr_node_spec (sl 4) hcurV
        cases hden : A.denoteExpr (sl 4) with
        | letE nm ty val bd =>
          rw [hden] at hns hSzI; obtain ⟨_, _, _, _, _, _, hdV, hdD⟩ := hns
          apply Proofs.InferAppBinder.pwp_localGet; apply Proofs.InferAppBinder.pwp_i32Const
          apply Proofs.InferAppBinder.pwp_i32Add; apply Proofs.InferAppBinder.pwp_localSet
          apply Proofs.InferAppBinder.pwp_localGet
          simp only [setAt, show (4 == 5) = false by decide, Bool.false_eq_true, ↓reduceIte]
          have hdec210 : Decode.decodeBody spec_210.rawBytes =
              some ⟨0, [.i32Const (0x06800000 + 16), .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]⟩ := rfl
          refine Proofs.InferAppBinder.pwp_call h210 hdec210 rfl ?_
          refine Proofs.InferAppBinder.exprField_pwp A hcurV 16 (by decide) ?_
          intro _ resD htrD; simp only [spec_210, takeResults, Option.some.injEq] at htrD; rw [← htrD]
          simp only [List.cons_append, List.nil_append]
          apply Proofs.InferAppBinder.pwp_localSet; apply Proofs.InferAppBinder.pwp_br
          have hszBd : sizeOf bd + 1 ≤ sizeOf (VExpr.letE nm ty val bd) := by simp [VExpr.letE.sizeOf_spec]; omega
          have hadd1 : (sl 5 + 1).toNat = (sl 5).toNat + 1 := by
            rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl]; have := heR.2.1; omega
          refine ⟨rfl, rfl, rfl, fun k hk4 hk5 => by simp [setAt, beq_false_of_ne hk4, beq_false_of_ne hk5, hlocK k hk4 hk5],
            by simp [setAt]; exact hdV, ?_⟩
          simp only [setAt, beq_self_eq_true, show (5 == 4) = false by decide, Bool.false_eq_true, ↓reduceIte, hadd1, hdD]
          omega
        | bvar _ | fvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _ | litNat _ _ _ | litStr _ | proj _ _ _ | mdata _ =>
          rw [hden] at hns; simp [hTag7] at hns
    refine (hCnt.to_pwpn n).weaken ?_
    intro c1 st1 ⟨hc1, hg1, hm1, hstk1, hlocK, hnLeSz⟩
    subst hc1; rcases st1 with ⟨locC, g1, m1, stk1⟩
    dsimp only at hg1 hm1 hstk1 hlocK hnLeSz; cases hg1; cases hm1; cases hstk1
    have hl1C : locC 1 = g 10 := by rw [hlocK 1 (by decide) (by decide)]; simp [loc0, setAt]
    apply pwpn_localGet; apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Shl; apply pwpn_i32Add; apply pwpn_localSet
    apply pwpn_localGet; apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Shl; apply pwpn_i32Add
    apply pwpn_i32Const; apply pwpn_i32GtU; apply pwpn_ifElse
    · intro _
      apply pwpn_i32Const; apply pwpn_localGet; apply pwpn_localGet
      refine pwpn_call_step_le h4 (fun b h => Option.some.inj (h.symm.trans (by rfl : Decode.decodeBody spec_4.rawBytes = some ⟨0, Proofs.DeclAlloc.setErrorInstrs⟩))) rfl (fun _ _ _ _ _ => trivial) ?_
      intro _ _ _ _ rv0 hrv0; simp only [spec_4, takeResults, Option.some.injEq] at hrv0; subst hrv0
      apply pwpn_i32Const; apply pwpn_ret
      intro _ ty htk hne; simp only [takeResults, Option.some.injEq, List.cons.injEq, and_true] at htk; exact absurd htk.symm hne
    · intro hFalse
      have hT := spOverflow_arith hSpGt heR.2.2.2.1 (Nat.lt_of_le_of_lt hnLeSz heR.2.1)
      simp only [setAt, beq_self_eq_true, show (5 == 2) = false by decide, Bool.false_eq_true, ↓reduceIte, hl1C] at hFalse
      rw [hT] at hFalse; cases hFalse

/-- Combined zero-assumption Work-Stack-B overflow discharge for `$chk_infer_{lam,forall,let}`. -/
theorem spOverflow_all_pwpn_real {envM : ModuleEnv} {env : VEnv} {Inv : KnotInv env}
    (hsub : SubInferHelperEnv envM)
    (h4 : envM FuncId.set_error = some spec_4)
    (h118 : envM FuncId.r2_lctx_save = some spec_118)
    (h206 : envM FuncId.chk_expr_tag = some spec_206)
    (h209 : envM FuncId.chk_expr_c = some spec_209)
    (h210 : envM FuncId.chk_expr_d = some spec_210)
    (h240 : envM FuncId.chk_infer_binder = some spec_240)
    {n : Nat} {m g lctx} (A : ArenaValid m g env lctx) (e : UInt32)
    (heV : A.exprValid e) (hSpGt : 0x3BFFFFF0 < (g 10).toNat) (heR : InferReady0 g (A.denoteExpr e)) :
    PWPn envM n Proofs.InferAppBinder.chkInferLamInstrs ⟨initLocals [e], g, m, []⟩ (InferPost Inv A e) ∧
    PWPn envM n Proofs.InferAppBinder.chkInferForallInstrs ⟨initLocals [e], g, m, []⟩ (InferPost Inv A e) ∧
    PWPn envM n body_chk_infer_let.instrs ⟨initLocals [e], g, m, []⟩ (InferPost Inv A e) := by
  have hWrap : ∀ isF : UInt32,
      PWPn envM n [.localGet 0, .i32Const isF, .call FuncId.chk_infer_binder] ⟨initLocals [e], g, m, []⟩ (InferPost Inv A e) := by
    intro isF; apply pwpn_localGet; apply pwpn_i32Const
    refine pwpn_call_step_le h240 (fun b h => Option.some.inj (h.symm.trans decode_spec_240)) rfl
      (spOverflow_binder_body_pwpn_real (Inv := Inv) hsub h4 h118 h206 h209 A e isF heV hSpGt heR) ?_
    intro cb st' hcb hPost rv hrv
    cases hstk : st'.stack with | nil => rw [hstk, show spec_240.numResults = 1 from rfl] at hrv; cases hrv | cons ty _ =>
      rw [hstk, show spec_240.numResults = 1 from rfl] at hrv; simp only [takeResults, Option.some.injEq] at hrv; subst hrv
      apply pwpn_nil; intro _ ty' htk hne
      simp only [List.cons_append, List.nil_append, takeResults, Option.some.injEq, List.cons.injEq, and_true] at htk; subst htk
      exact hPost hcb ty (by simp [hstk, takeResults]) hne
  exact ⟨hWrap 0, hWrap 1, spOverflow_let_pwpn_real hsub h4 h118 h206 h210 A e heV hSpGt heR⟩

end Proofs.VerifyProfile
