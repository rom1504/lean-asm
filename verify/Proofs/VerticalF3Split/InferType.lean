import Proofs.VerticalF3Split.InferTypeHelpers
import Proofs.VerticalF2Split.InferTypeExt

namespace VerticalSoundnessF3

open Wasm Kernel Spec Generated.Vertical
open Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf Proofs.VerticalMid
open VerticalSoundness Proofs.VerticalF2 VerticalSoundnessF2
open Proofs.VerticalF3

set_option maxRecDepth 16384 in
/--
  Core evaluation soundness of real Wasm32 `$infer_type` (func 253) for **ALL 8 Core DTT
  constructors (`FragmentF3`)**: `FVar`, `Sort`, `Const` (mono & poly), `App`, `Lam`,
  `ForallE`, `LetE`, `MData`!
-/
theorem eval_infer_type_f3
    {envM : ModuleEnv} (hext : ExtendsVerticalEnv envM) (hc : F3Contracts envM)
    {litNatB litStrB projB : List Instr}
    (hdec : Decode.decodeBody rawBody_infer_type = some ⟨9,
      inferTypePrefix ++
      [.block .empty (inferTypeDispatch
        inferTypeAppBranch inferTypeLamBranch inferTypePiBranch inferTypeLetBranch
        litNatB litStrB projB)] ++
      inferTypeEpilogue⟩)
    {f : Nat} {m : ByteMem} {g : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx) {e ty : UInt32} {cc : Control} {st' : ByteState}
    (heV : A.exprValid e) (heF3 : FragmentF3 A e)
    (h : byteEvalInstrs envM f
          (inferTypePrefix ++
           [.block .empty (inferTypeDispatch
             inferTypeAppBranch inferTypeLamBranch inferTypePiBranch inferTypeLetBranch
             litNatB litStrB projB)] ++
           inferTypeEpilogue)
          { locals := initLocals [e], globals := g, mem := m, stack := [] } = .ok cc st')
    (htake : takeResults 1 st'.stack = some [ty])
    (hty : ty ≠ 0) :
    st'.globals = g ∧
    memAgreeOn m st'.mem 0x2C 0x35000000 ∧
    memAgreeOn m st'.mem 0x35201800 0x35202000 ∧
    (∃ A' : ArenaValid st'.mem g env lctx,
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr ∧
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel) ∧
    A.exprValid ty ∧
    Spec.HasType env lctx (A.denoteExpr e) (A.denoteExpr ty) := by
  induction f using Nat.strongRecOn generalizing m st' cc ty e with
  | ind f ih =>
  cases heF3 with
  | @fvar _ fid hv hd =>
    exact eval_infer_type_f1_ext hext hdec A hv (FragmentF1.fvar hv hd)
      (Or.inl (by rw [hd]; rfl)) h htake hty
  | @sort _ u hv hd hcached hsl1 =>
    exact eval_infer_type_f1_ext hext hdec A hv (FragmentF1.sort hv hd hcached hsl1)
      (Or.inr (Or.inl (by rw [hd]; rfl))) h htake hty
  | @const_mono _ c hv hd =>
    exact eval_infer_type_f1_ext hext hdec A hv (FragmentF1.const_mono hv hd)
      (Or.inr (Or.inr (by rw [hd]; rfl))) h htake hty
  | @const_poly _ c ls hv hd hnlp =>
    exact eval_infer_type_f1_ext hext hdec A hv (FragmentF1.const_poly hv hd hnlp)
      (Or.inr (Or.inr (by rw [hd]; rfl))) h htake hty
  | @app _ fn arg hv hd =>
    have htag4 : (A.denoteExpr e).tag = 4 := by rw [hd]; rfl
    rw [List.append_assoc] at h
    obtain ⟨f1, f2, cp, stP, _, _, hp, hrest⟩ := byteEvalInstrs_append_inv h
    obtain ⟨hgP, hm1P, hm2P, ⟨AP, hAPeV, hAPeD, hAPlV, hAPlD⟩, hPcase⟩ :=
      eval_infer_type_prefix_gt1 hext A hv (by rw [htag4]; decide) hp
    rcases hPcase with ⟨rfl, r, hstkP, hr0, hrV, hTyp⟩ | ⟨rfl, hstkP, hl0, hl1, hl2, hl3, hl4, _, _, _⟩
    · rcases hrest with ⟨h1, _⟩ | ⟨_, rfl, rfl⟩ | ⟨_, h1, _⟩
      · cases h1
      · rw [hstkP] at htake; simp only [takeResults] at htake
        have hreq : r = ty := (List.cons.inj (Option.some.inj htake)).1; subst hreq
        exact ⟨hgP, hm1P, hm2P, ⟨AP, hAPeV, hAPeD, hAPlV, hAPlD⟩, hrV, hTyp⟩
      · cases h1
    · rcases hrest with ⟨_, hblk⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩
      · obtain ⟨fb, _, cb, stB, _, _, hdisp, hblkCont⟩ := step_block hblk
        unfold inferTypeDispatch at hdisp
        rcases stP with ⟨locP, gP, mP, stkP⟩
        dsimp only at hstkP hl0 hl1 hl2 hl3 hl4 hgP hm1P hm2P AP hdisp ⊢
        subst hstkP; rw [hgP] at hdisp
        obtain ⟨_, _, hdisp⟩ := step_localGet hdisp; rw [hl2, htag4] at hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Const hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Eq hdisp
        obtain ⟨_, _, hdisp⟩ := step_ifElse_false_empty (by decide) hdisp
        obtain ⟨_, _, hdisp⟩ := step_localGet hdisp; rw [hl2, htag4] at hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Const hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Eq hdisp
        obtain ⟨_, _, hdisp⟩ := step_ifElse_false_empty (by decide) hdisp
        obtain ⟨_, _, hdisp⟩ := step_localGet hdisp; rw [hl2, htag4] at hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Const hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Eq hdisp
        obtain ⟨_, _, _, _, _, _, hth, hrest4⟩ := step_ifElse_true (by decide) hdisp
        unfold inferTypeAppBranch at hth
        obtain ⟨_, _, hth⟩ := step_localGet hth; rw [hl0] at hth
        obtain ⟨spec, body, henv243, hdec243⟩ := call_inv_spec_body hth
        obtain ⟨fcA, _, argsA, _, resStA, retA, ccA, _, _, hpA, _, hcA, htA, hth⟩ :=
          step_call henv243 hdec243 hth
        have ⟨hnpA, hnrA⟩ := hc.inferApp.1 spec henv243
        rw [hnpA] at hpA; simp only [popArgs] at hpA
        obtain ⟨hargsA, hcsA⟩ := Prod.mk.inj (Option.some.inj hpA)
        rw [← hargsA] at hcA; rw [← hcsA] at hth
        rw [hnrA] at htA
        obtain ⟨rA, rfl⟩ := takeResults_one_eq_some htA
        obtain ⟨rfl, rfl⟩ := step_ret hth
        rcases hrest4 with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
        · cases h1
        · cases h1
        · cases h1
        · rcases hblkCont with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
          · cases h1
          · cases h1
          · cases h1
          · simp only [List.append_nil, takeResults] at htake
            have hreq : rA = ty := (List.cons.inj (Option.some.inj htake)).1; subst hreq
            simp only [List.nil_append] at hcA
            obtain ⟨hgA, hm1A, hm2A, _, ⟨AA, hAAeV, hAAeD, hAAlV, hAAlD⟩, htyV, hTyp⟩ :=
              hc.inferApp.2 fcA mP g env lctx AP e rA spec body ccA resStA
                henv243 hdec243 (by rw [hAPeV]; exact hv) (by rw [hAPeD]; exact htag4) hcA
                (by rw [hnrA]; exact htA) hty
            rw [hAPeV] at htyV; rw [hAPeD] at hTyp
            let AA' : ArenaValid resStA.mem g env lctx := hgA ▸ AA
            exact ⟨hgA, memAgreeOn_trans hm1P hm1A, memAgreeOn_trans hm2P hm2A,
              ⟨AA', by cases hgA; exact hAAeV.trans hAPeV,
               by cases hgA; exact hAAeD.trans hAPeD,
               by cases hgA; exact hAAlV.trans hAPlV,
               by cases hgA; exact hAAlD.trans hAPlD⟩,
              htyV, hTyp⟩
      · cases h1
      · cases h1
  | @lam _ n dom body bi hv hd =>
    have htag5 : (A.denoteExpr e).tag = 5 := by rw [hd]; rfl
    rw [List.append_assoc] at h
    obtain ⟨f1, f2, cp, stP, _, _, hp, hrest⟩ := byteEvalInstrs_append_inv h
    obtain ⟨hgP, hm1P, hm2P, ⟨AP, hAPeV, hAPeD, hAPlV, hAPlD⟩, hPcase⟩ :=
      eval_infer_type_prefix_gt1 hext A hv (by rw [htag5]; decide) hp
    rcases hPcase with ⟨rfl, r, hstkP, hr0, hrV, hTyp⟩ | ⟨rfl, hstkP, hl0, hl1, hl2, hl3, hl4, _, _, _⟩
    · rcases hrest with ⟨h1, _⟩ | ⟨_, rfl, rfl⟩ | ⟨_, h1, _⟩
      · cases h1
      · rw [hstkP] at htake; simp only [takeResults] at htake
        have hreq : r = ty := (List.cons.inj (Option.some.inj htake)).1; subst hreq
        exact ⟨hgP, hm1P, hm2P, ⟨AP, hAPeV, hAPeD, hAPlV, hAPlD⟩, hrV, hTyp⟩
      · cases h1
    · rcases hrest with ⟨_, hblk⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩
      · obtain ⟨fb, _, cb, stB, _, _, hdisp, hblkCont⟩ := step_block hblk
        unfold inferTypeDispatch at hdisp
        rcases stP with ⟨locP, gP, mP, stkP⟩
        dsimp only at hstkP hl0 hl1 hl2 hl3 hl4 hgP hm1P hm2P AP hdisp ⊢
        subst hstkP; rw [hgP] at hdisp
        obtain ⟨_, _, hdisp⟩ := step_localGet hdisp; rw [hl2, htag5] at hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Const hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Eq hdisp
        obtain ⟨_, _, hdisp⟩ := step_ifElse_false_empty (by decide) hdisp
        obtain ⟨_, _, hdisp⟩ := step_localGet hdisp; rw [hl2, htag5] at hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Const hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Eq hdisp
        obtain ⟨_, _, hdisp⟩ := step_ifElse_false_empty (by decide) hdisp
        obtain ⟨_, _, hdisp⟩ := step_localGet hdisp; rw [hl2, htag5] at hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Const hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Eq hdisp
        obtain ⟨_, _, hdisp⟩ := step_ifElse_false_empty (by decide) hdisp
        obtain ⟨_, _, hdisp⟩ := step_localGet hdisp; rw [hl2, htag5] at hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Const hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Eq hdisp
        obtain ⟨_, _, _, _, _, _, hth, hrest5⟩ := step_ifElse_true (by decide) hdisp
        unfold inferTypeLamBranch at hth
        obtain ⟨_, _, hth⟩ := step_localGet hth; rw [hl0] at hth
        have henv250 : envM 241 = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_infer_lam } := by
          rw [hext 241 (by decide) (by decide)]; rfl
        obtain ⟨fcL, _, argsL, _, resStL, retL, ccL, _, _, hpL, _, hcL, htL, hth⟩ :=
          step_call henv250 decode_chk_infer_lam hth
        simp only [popArgs] at hpL
        obtain ⟨hargsL, hcsL⟩ := Prod.mk.inj (Option.some.inj hpL)
        rw [← hargsL] at hcL; rw [← hcsL] at hth
        obtain ⟨rL, rfl⟩ := takeResults_one_eq_some htL
        obtain ⟨_, _, hth⟩ := step_localSet hth
        obtain ⟨_, _, hth⟩ := step_localGet hth
        simp only [setAt, beq_self_eq_true, ↓reduceIte] at hth
        obtain ⟨_, _, hth⟩ := step_i32Eqz hth
        by_cases hrL : rL = 0
        · subst hrL
          obtain ⟨_, _, _, _, _, _, hthZ, hrestZ⟩ := step_ifElse_true (by decide) hth
          obtain ⟨_, _, hthZ⟩ := step_i32Const hthZ
          obtain ⟨rfl, rfl⟩ := step_ret hthZ
          rcases hrestZ with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
          · cases h1
          · cases h1
          · cases h1
          · rcases hrest5 with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
            · cases h1
            · cases h1
            · cases h1
            · rcases hblkCont with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
              · cases h1
              · cases h1
              · cases h1
              · simp only [takeResults] at htake
                have h01 : (0 : UInt32) = ty := (List.cons.inj (Option.some.inj htake)).1
                exact absurd h01.symm hty
        · have hrLF : (boolToU32 (rL == 0) != 0) = false := by rw [beq_false_of_ne hrL]; decide
          obtain ⟨_, _, hth⟩ := step_ifElse_false_empty hrLF hth
          obtain ⟨rfl, rfl⟩ := step_br hth
          rcases hrest5 with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, rfl, rfl⟩ | ⟨h1, _⟩
          · cases h1
          · cases h1
          · cases h1
            rcases hblkCont with ⟨h1, _⟩ | ⟨_, hepi⟩ | ⟨_, h1, _⟩ | ⟨h1, _⟩
            · cases h1
            · simp only [List.nil_append] at hcL hepi
              obtain ⟨hgL, hm1L, hm2L, _, ⟨AL, hALeV, hALeD, hALlV, hALlD⟩, hrLV, hTypL⟩ :=
                eval_chk_infer_lam_f3 hc.inferBinder AP (by rw [hAPeV]; exact hv) (by rw [hAPeD]; exact htag5) hcL htL hrL
              rw [hgL] at hepi
              let AL' : ArenaValid resStL.mem g env lctx := hgL ▸ AL
              have hAL'eV : AL'.exprValid = AP.exprValid := by cases hgL; exact hALeV
              have hAL'eD : AL'.denoteExpr = AP.denoteExpr := by cases hgL; exact hALeD
              have hAL'lV : AL'.lvlValid = AP.lvlValid := by cases hgL; exact hALlV
              have hAL'lD : AL'.denoteLevel = AP.denoteLevel := by cases hgL; exact hALlD
              obtain ⟨_, hstkE, hgE, hm1E, hm2E, ⟨AE, hAEeV, hAEeD, hAElV, hAElD⟩⟩ :=
                eval_infer_type_epilogue_ext hext AL' (e := e) (res := rL) (loc := setAt locP 3 rL) (lk := r2CtxForKey mP g e)
                  (by simp [setAt, hl0]) (by simp [setAt, hl1]) (by simp [setAt])
                  (by rw [hAL'eV, hAPeV]; exact hv) (by rw [hAL'eV]; exact hrLV)
                  (by rw [hAL'eD]; exact hTypL) (by simpa [List.append_eq] using hepi)
              rw [hstkE] at htake; simp only [takeResults] at htake
              have hreq : rL = ty := (List.cons.inj (Option.some.inj htake)).1; subst hreq
              rw [hAPeV] at hrLV; rw [hAPeD] at hTypL
              exact ⟨hgE, memAgreeOn_trans hm1P (memAgreeOn_trans hm1L hm1E),
                memAgreeOn_trans hm2P (memAgreeOn_trans hm2L hm2E),
                ⟨AE, hAEeV.trans (hAL'eV.trans hAPeV), hAEeD.trans (hAL'eD.trans hAPeD),
                     hAElV.trans (hAL'lV.trans hAPlV), hAElD.trans (hAL'lD.trans hAPlD)⟩,
                hrLV, hTypL⟩
            · cases h1
            · cases h1
          · cases h1
      · cases h1
      · cases h1
  | @forallE _ n dom body bi hv hd =>
    have htag6 : (A.denoteExpr e).tag = 6 := by rw [hd]; rfl
    rw [List.append_assoc] at h
    obtain ⟨f1, f2, cp, stP, _, _, hp, hrest⟩ := byteEvalInstrs_append_inv h
    obtain ⟨hgP, hm1P, hm2P, ⟨AP, hAPeV, hAPeD, hAPlV, hAPlD⟩, hPcase⟩ :=
      eval_infer_type_prefix_gt1 hext A hv (by rw [htag6]; decide) hp
    rcases hPcase with ⟨rfl, r, hstkP, hr0, hrV, hTyp⟩ | ⟨rfl, hstkP, hl0, hl1, hl2, hl3, hl4, _, _, _⟩
    · rcases hrest with ⟨h1, _⟩ | ⟨_, rfl, rfl⟩ | ⟨_, h1, _⟩
      · cases h1
      · rw [hstkP] at htake; simp only [takeResults] at htake
        have hreq : r = ty := (List.cons.inj (Option.some.inj htake)).1; subst hreq
        exact ⟨hgP, hm1P, hm2P, ⟨AP, hAPeV, hAPeD, hAPlV, hAPlD⟩, hrV, hTyp⟩
      · cases h1
    · rcases hrest with ⟨_, hblk⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩
      · obtain ⟨fb, _, cb, stB, _, _, hdisp, hblkCont⟩ := step_block hblk
        unfold inferTypeDispatch at hdisp
        rcases stP with ⟨locP, gP, mP, stkP⟩
        dsimp only at hstkP hl0 hl1 hl2 hl3 hl4 hgP hm1P hm2P AP hdisp ⊢
        subst hstkP; rw [hgP] at hdisp
        obtain ⟨_, _, hdisp⟩ := step_localGet hdisp; rw [hl2, htag6] at hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Const hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Eq hdisp
        obtain ⟨_, _, hdisp⟩ := step_ifElse_false_empty (by decide) hdisp
        obtain ⟨_, _, hdisp⟩ := step_localGet hdisp; rw [hl2, htag6] at hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Const hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Eq hdisp
        obtain ⟨_, _, hdisp⟩ := step_ifElse_false_empty (by decide) hdisp
        obtain ⟨_, _, hdisp⟩ := step_localGet hdisp; rw [hl2, htag6] at hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Const hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Eq hdisp
        obtain ⟨_, _, hdisp⟩ := step_ifElse_false_empty (by decide) hdisp
        obtain ⟨_, _, hdisp⟩ := step_localGet hdisp; rw [hl2, htag6] at hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Const hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Eq hdisp
        obtain ⟨_, _, hdisp⟩ := step_ifElse_false_empty (by decide) hdisp
        obtain ⟨_, _, hdisp⟩ := step_localGet hdisp; rw [hl2, htag6] at hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Const hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Eq hdisp
        obtain ⟨_, _, _, _, _, _, hth, hrest6⟩ := step_ifElse_true (by decide) hdisp
        unfold inferTypePiBranch at hth
        obtain ⟨_, _, hth⟩ := step_localGet hth; rw [hl0] at hth
        have henv251 : envM 242 = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_infer_forall } := by
          rw [hext 242 (by decide) (by decide)]; rfl
        obtain ⟨fcP, _, argsP, _, resStP, retP, ccP, _, _, hpP, _, hcP, htP, hth⟩ :=
          step_call henv251 decode_chk_infer_forall hth
        simp only [popArgs] at hpP
        obtain ⟨hargsP, hcsP⟩ := Prod.mk.inj (Option.some.inj hpP)
        rw [← hargsP] at hcP; rw [← hcsP] at hth
        obtain ⟨rP, rfl⟩ := takeResults_one_eq_some htP
        obtain ⟨_, _, hth⟩ := step_localSet hth
        obtain ⟨_, _, hth⟩ := step_localGet hth
        simp only [setAt, beq_self_eq_true, ↓reduceIte] at hth
        obtain ⟨_, _, hth⟩ := step_i32Eqz hth
        by_cases hrP : rP = 0
        · subst hrP
          obtain ⟨_, _, _, _, _, _, hthZ, hrestZ⟩ := step_ifElse_true (by decide) hth
          obtain ⟨_, _, hthZ⟩ := step_i32Const hthZ
          obtain ⟨rfl, rfl⟩ := step_ret hthZ
          rcases hrestZ with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
          · cases h1
          · cases h1
          · cases h1
          · rcases hrest6 with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
            · cases h1
            · cases h1
            · cases h1
            · rcases hblkCont with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
              · cases h1
              · cases h1
              · cases h1
              · simp only [takeResults] at htake
                have h01 : (0 : UInt32) = ty := (List.cons.inj (Option.some.inj htake)).1
                exact absurd h01.symm hty
        · have hrPF : (boolToU32 (rP == 0) != 0) = false := by rw [beq_false_of_ne hrP]; decide
          obtain ⟨_, _, hth⟩ := step_ifElse_false_empty hrPF hth
          obtain ⟨rfl, rfl⟩ := step_br hth
          rcases hrest6 with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, rfl, rfl⟩ | ⟨h1, _⟩
          · cases h1
          · cases h1
          · cases h1
            rcases hblkCont with ⟨h1, _⟩ | ⟨_, hepi⟩ | ⟨_, h1, _⟩ | ⟨h1, _⟩
            · cases h1
            · simp only [List.nil_append] at hcP hepi
              obtain ⟨hgPi, hm1Pi, hm2Pi, _, ⟨APi, hAPieV, hAPieD, hAPilV, hAPilD⟩, hrPV, hTypPi⟩ :=
                eval_chk_infer_forall_f3 hc.inferBinder AP (by rw [hAPeV]; exact hv) (by rw [hAPeD]; exact htag6) hcP htP hrP
              rw [hgPi] at hepi
              let APi' : ArenaValid resStP.mem g env lctx := hgPi ▸ APi
              have hAPi'eV : APi'.exprValid = AP.exprValid := by cases hgPi; exact hAPieV
              have hAPi'eD : APi'.denoteExpr = AP.denoteExpr := by cases hgPi; exact hAPieD
              have hAPi'lV : APi'.lvlValid = AP.lvlValid := by cases hgPi; exact hAPilV
              have hAPi'lD : APi'.denoteLevel = AP.denoteLevel := by cases hgPi; exact hAPilD
              obtain ⟨_, hstkE, hgE, hm1E, hm2E, ⟨AE, hAEeV, hAEeD, hAElV, hAElD⟩⟩ :=
                eval_infer_type_epilogue_ext hext APi' (e := e) (res := rP) (loc := setAt locP 3 rP) (lk := r2CtxForKey mP g e)
                  (by simp [setAt, hl0]) (by simp [setAt, hl1]) (by simp [setAt])
                  (by rw [hAPi'eV, hAPeV]; exact hv) (by rw [hAPi'eV]; exact hrPV)
                  (by rw [hAPi'eD]; exact hTypPi) (by simpa [List.append_eq] using hepi)
              rw [hstkE] at htake; simp only [takeResults] at htake
              have hreq : rP = ty := (List.cons.inj (Option.some.inj htake)).1; subst hreq
              rw [hAPeV] at hrPV; rw [hAPeD] at hTypPi
              exact ⟨hgE, memAgreeOn_trans hm1P (memAgreeOn_trans hm1Pi hm1E),
                memAgreeOn_trans hm2P (memAgreeOn_trans hm2Pi hm2E),
                ⟨AE, hAEeV.trans (hAPi'eV.trans hAPeV), hAEeD.trans (hAPi'eD.trans hAPeD),
                     hAElV.trans (hAPi'lV.trans hAPlV), hAElD.trans (hAPi'lD.trans hAPlD)⟩,
                hrPV, hTypPi⟩
            · cases h1
            · cases h1
          · cases h1
      · cases h1
      · cases h1
  | @letE _ n tyV valV bodyV hv hd =>
    have htag7 : (A.denoteExpr e).tag = 7 := by rw [hd]; rfl
    rw [List.append_assoc] at h
    obtain ⟨f1, f2, cp, stP, _, _, hp, hrest⟩ := byteEvalInstrs_append_inv h
    obtain ⟨hgP, hm1P, hm2P, ⟨AP, hAPeV, hAPeD, hAPlV, hAPlD⟩, hPcase⟩ :=
      eval_infer_type_prefix_gt1 hext A hv (by rw [htag7]; decide) hp
    rcases hPcase with ⟨rfl, r, hstkP, hr0, hrV, hTyp⟩ | ⟨rfl, hstkP, hl0, hl1, hl2, hl3, hl4, _, _, _⟩
    · rcases hrest with ⟨h1, _⟩ | ⟨_, rfl, rfl⟩ | ⟨_, h1, _⟩
      · cases h1
      · rw [hstkP] at htake; simp only [takeResults] at htake
        have hreq : r = ty := (List.cons.inj (Option.some.inj htake)).1; subst hreq
        exact ⟨hgP, hm1P, hm2P, ⟨AP, hAPeV, hAPeD, hAPlV, hAPlD⟩, hrV, hTyp⟩
      · cases h1
    · rcases hrest with ⟨_, hblk⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩
      · obtain ⟨fb, _, cb, stB, _, _, hdisp, hblkCont⟩ := step_block hblk
        unfold inferTypeDispatch at hdisp
        rcases stP with ⟨locP, gP, mP, stkP⟩
        dsimp only at hstkP hl0 hl1 hl2 hl3 hl4 hgP hm1P hm2P AP hdisp ⊢
        subst hstkP; rw [hgP] at hdisp
        obtain ⟨_, _, hdisp⟩ := step_localGet hdisp; rw [hl2, htag7] at hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Const hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Eq hdisp
        obtain ⟨_, _, hdisp⟩ := step_ifElse_false_empty (by decide) hdisp
        obtain ⟨_, _, hdisp⟩ := step_localGet hdisp; rw [hl2, htag7] at hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Const hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Eq hdisp
        obtain ⟨_, _, hdisp⟩ := step_ifElse_false_empty (by decide) hdisp
        obtain ⟨_, _, hdisp⟩ := step_localGet hdisp; rw [hl2, htag7] at hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Const hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Eq hdisp
        obtain ⟨_, _, hdisp⟩ := step_ifElse_false_empty (by decide) hdisp
        obtain ⟨_, _, hdisp⟩ := step_localGet hdisp; rw [hl2, htag7] at hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Const hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Eq hdisp
        obtain ⟨_, _, hdisp⟩ := step_ifElse_false_empty (by decide) hdisp
        obtain ⟨_, _, hdisp⟩ := step_localGet hdisp; rw [hl2, htag7] at hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Const hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Eq hdisp
        obtain ⟨_, _, hdisp⟩ := step_ifElse_false_empty (by decide) hdisp
        obtain ⟨_, _, hdisp⟩ := step_localGet hdisp; rw [hl2, htag7] at hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Const hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Eq hdisp
        obtain ⟨_, _, _, _, _, _, hth, hrest7⟩ := step_ifElse_true (by decide) hdisp
        unfold inferTypeLetBranch at hth
        obtain ⟨_, _, hth⟩ := step_localGet hth; rw [hl0] at hth
        obtain ⟨spec, body, henv252, hdec252⟩ := call_inv_spec_body hth
        obtain ⟨fcLt, _, argsLt, _, resStLt, retLt, ccLt, _, _, hpLt, _, hcLt, htLt, hth⟩ :=
          step_call henv252 hdec252 hth
        have ⟨hnpLt, hnrLt⟩ := hc.inferLet.1 spec henv252
        rw [hnpLt] at hpLt; simp only [popArgs] at hpLt
        obtain ⟨hargsLt, hcsLt⟩ := Prod.mk.inj (Option.some.inj hpLt)
        rw [← hargsLt] at hcLt; rw [← hcsLt] at hth
        rw [hnrLt] at htLt
        obtain ⟨rLt, rfl⟩ := takeResults_one_eq_some htLt
        obtain ⟨_, _, hth⟩ := step_localSet hth
        obtain ⟨_, _, hth⟩ := step_localGet hth
        simp only [setAt, beq_self_eq_true, ↓reduceIte] at hth
        obtain ⟨_, _, hth⟩ := step_i32Eqz hth
        by_cases hrLt : rLt = 0
        · subst hrLt
          obtain ⟨_, _, _, _, _, _, hthZ, hrestZ⟩ := step_ifElse_true (by decide) hth
          obtain ⟨_, _, hthZ⟩ := step_i32Const hthZ
          obtain ⟨rfl, rfl⟩ := step_ret hthZ
          rcases hrestZ with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
          · cases h1
          · cases h1
          · cases h1
          · rcases hrest7 with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
            · cases h1
            · cases h1
            · cases h1
            · rcases hblkCont with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
              · cases h1
              · cases h1
              · cases h1
              · simp only [takeResults] at htake
                have h01 : (0 : UInt32) = ty := (List.cons.inj (Option.some.inj htake)).1
                exact absurd h01.symm hty
        · have hrLtF : (boolToU32 (rLt == 0) != 0) = false := by rw [beq_false_of_ne hrLt]; decide
          obtain ⟨_, _, hth⟩ := step_ifElse_false_empty hrLtF hth
          obtain ⟨rfl, rfl⟩ := step_br hth
          rcases hrest7 with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, rfl, rfl⟩ | ⟨h1, _⟩
          · cases h1
          · cases h1
          · cases h1
            rcases hblkCont with ⟨h1, _⟩ | ⟨_, hepi⟩ | ⟨_, h1, _⟩ | ⟨h1, _⟩
            · cases h1
            · simp only [List.nil_append] at hcLt hepi
              obtain ⟨hgLt, hm1Lt, hm2Lt, _, ⟨ALt, hALteV, hALteD, hALtlV, hALtlD⟩, hrLtV, hTypLt⟩ :=
                hc.inferLet.2 fcLt mP g env lctx AP e rLt spec body ccLt resStLt
                  henv252 hdec252 (by rw [hAPeV]; exact hv) (by rw [hAPeD]; exact htag7) hcLt
                  (by rw [hnrLt]; exact htLt) hrLt
              rw [hgLt] at hepi
              let ALt' : ArenaValid resStLt.mem g env lctx := hgLt ▸ ALt
              have hALt'eV : ALt'.exprValid = AP.exprValid := by cases hgLt; exact hALteV
              have hALt'eD : ALt'.denoteExpr = AP.denoteExpr := by cases hgLt; exact hALteD
              have hALt'lV : ALt'.lvlValid = AP.lvlValid := by cases hgLt; exact hALtlV
              have hALt'lD : ALt'.denoteLevel = AP.denoteLevel := by cases hgLt; exact hALtlD
              obtain ⟨_, hstkE, hgE, hm1E, hm2E, ⟨AE, hAEeV, hAEeD, hAElV, hAElD⟩⟩ :=
                eval_infer_type_epilogue_ext hext ALt' (e := e) (res := rLt) (loc := setAt locP 3 rLt) (lk := r2CtxForKey mP g e)
                  (by simp [setAt, hl0]) (by simp [setAt, hl1]) (by simp [setAt])
                  (by rw [hALt'eV, hAPeV]; exact hv) (by rw [hALt'eV]; exact hrLtV)
                  (by rw [hALt'eD]; exact hTypLt) (by simpa [List.append_eq] using hepi)
              rw [hstkE] at htake; simp only [takeResults] at htake
              have hreq : rLt = ty := (List.cons.inj (Option.some.inj htake)).1; subst hreq
              rw [hAPeV] at hrLtV; rw [hAPeD] at hTypLt
              exact ⟨hgE, memAgreeOn_trans hm1P (memAgreeOn_trans hm1Lt hm1E),
                memAgreeOn_trans hm2P (memAgreeOn_trans hm2Lt hm2E),
                ⟨AE, hAEeV.trans (hALt'eV.trans hAPeV), hAEeD.trans (hALt'eD.trans hAPeD),
                     hAElV.trans (hALt'lV.trans hAPlV), hAElD.trans (hALt'lD.trans hAPlD)⟩,
                hrLtV, hTypLt⟩
            · cases h1
            · cases h1
          · cases h1
      · cases h1
      · cases h1
  | @mdata _ inner hv hd hinnerF3 =>
    have htag11 : (A.denoteExpr e).tag = 11 := by rw [hd]; rfl
    rw [List.append_assoc] at h
    obtain ⟨f1, f2, cp, stP, _, hf2le, hp, hrest⟩ := byteEvalInstrs_append_inv h
    obtain ⟨hgP, hm1P, hm2P, ⟨AP, hAPeV, hAPeD, hAPlV, hAPlD⟩, hPcase⟩ :=
      eval_infer_type_prefix_gt1 hext A hv (by rw [htag11]; decide) hp
    rcases hPcase with ⟨rfl, r, hstkP, hr0, hrV, hTyp⟩ | ⟨rfl, hstkP, hl0, hl1, hl2, hl3, hl4, _, _, _⟩
    · rcases hrest with ⟨h1, _⟩ | ⟨_, rfl, rfl⟩ | ⟨_, h1, _⟩
      · cases h1
      · rw [hstkP] at htake; simp only [takeResults] at htake
        have hreq : r = ty := (List.cons.inj (Option.some.inj htake)).1; subst hreq
        exact ⟨hgP, hm1P, hm2P, ⟨AP, hAPeV, hAPeD, hAPlV, hAPlD⟩, hrV, hTyp⟩
      · cases h1
    · rcases hrest with ⟨_, hblk⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩
      · obtain ⟨fb, _, cb, stB, hfbLt, _, hdisp, hblkCont⟩ := step_block hblk
        unfold inferTypeDispatch at hdisp
        rcases stP with ⟨locP, gP, mP, stkP⟩
        dsimp only at hstkP hl0 hl1 hl2 hl3 hl4 hgP hm1P hm2P AP hdisp ⊢
        subst hstkP; rw [hgP] at hdisp
        obtain ⟨fd1, hfd1, hdisp⟩ := step_localGet hdisp; rw [hl2, htag11] at hdisp
        obtain ⟨fd2, hfd2, hdisp⟩ := step_i32Const hdisp; obtain ⟨fd3, hfd3, hdisp⟩ := step_i32Eq hdisp
        obtain ⟨fd4, hfd4, hdisp⟩ := step_ifElse_false_empty (by decide) hdisp
        obtain ⟨fd5, hfd5, hdisp⟩ := step_localGet hdisp; rw [hl2, htag11] at hdisp
        obtain ⟨fd6, hfd6, hdisp⟩ := step_i32Const hdisp; obtain ⟨fd7, hfd7, hdisp⟩ := step_i32Eq hdisp
        obtain ⟨fd8, hfd8, hdisp⟩ := step_ifElse_false_empty (by decide) hdisp
        obtain ⟨fd9, hfd9, hdisp⟩ := step_localGet hdisp; rw [hl2, htag11] at hdisp
        obtain ⟨fd10, hfd10, hdisp⟩ := step_i32Const hdisp; obtain ⟨fd11, hfd11, hdisp⟩ := step_i32Eq hdisp
        obtain ⟨fd12, hfd12, hdisp⟩ := step_ifElse_false_empty (by decide) hdisp
        obtain ⟨fd13, hfd13, hdisp⟩ := step_localGet hdisp; rw [hl2, htag11] at hdisp
        obtain ⟨fd14, hfd14, hdisp⟩ := step_i32Const hdisp; obtain ⟨fd15, hfd15, hdisp⟩ := step_i32Eq hdisp
        obtain ⟨fd16, hfd16, hdisp⟩ := step_ifElse_false_empty (by decide) hdisp
        obtain ⟨fd17, hfd17, hdisp⟩ := step_localGet hdisp; rw [hl2, htag11] at hdisp
        obtain ⟨fd18, hfd18, hdisp⟩ := step_i32Const hdisp; obtain ⟨fd19, hfd19, hdisp⟩ := step_i32Eq hdisp
        obtain ⟨fd20, hfd20, hdisp⟩ := step_ifElse_false_empty (by decide) hdisp
        obtain ⟨fd21, hfd21, hdisp⟩ := step_localGet hdisp; rw [hl2, htag11] at hdisp
        obtain ⟨fd22, hfd22, hdisp⟩ := step_i32Const hdisp; obtain ⟨fd23, hfd23, hdisp⟩ := step_i32Eq hdisp
        obtain ⟨fd24, hfd24, hdisp⟩ := step_ifElse_false_empty (by decide) hdisp
        obtain ⟨fd25, hfd25, hdisp⟩ := step_localGet hdisp; rw [hl2, htag11] at hdisp
        obtain ⟨fd26, hfd26, hdisp⟩ := step_i32Const hdisp; obtain ⟨fd27, hfd27, hdisp⟩ := step_i32Eq hdisp
        obtain ⟨fd28, hfd28, hdisp⟩ := step_ifElse_false_empty (by decide) hdisp
        obtain ⟨fd29, hfd29, hdisp⟩ := step_localGet hdisp; rw [hl2, htag11] at hdisp
        obtain ⟨fd30, hfd30, hdisp⟩ := step_i32Const hdisp; obtain ⟨fd31, hfd31, hdisp⟩ := step_i32Eq hdisp
        obtain ⟨fd32, hfd32, hdisp⟩ := step_ifElse_false_empty (by decide) hdisp
        obtain ⟨fd33, hfd33, hdisp⟩ := step_localGet hdisp; rw [hl2, htag11] at hdisp
        obtain ⟨fd34, hfd34, hdisp⟩ := step_i32Const hdisp; obtain ⟨fd35, hfd35, hdisp⟩ := step_i32Eq hdisp
        obtain ⟨fd36, hfd36, hdisp⟩ := step_ifElse_false_empty (by decide) hdisp
        obtain ⟨fd37, hfd37, hdisp⟩ := step_localGet hdisp; rw [hl2, htag11] at hdisp
        obtain ⟨fd38, hfd38, hdisp⟩ := step_i32Const hdisp; obtain ⟨fd39, hfd39, hdisp⟩ := step_i32Eq hdisp
        obtain ⟨ft1, _, _, _, hft1, _, hth, hrest11⟩ := step_ifElse_true (by decide) hdisp
        unfold inferTypeMdataBranch at hth
        obtain ⟨ft2, hft2, hth⟩ := step_localGet hth; rw [hl4] at hth
        have henv253 : envM 244 = some { numParams := 1, numResults := 1, rawBytes := rawBody_infer_type } := by
          rw [hext 244 (by decide) (by decide)]; rfl
        obtain ⟨fcM, _, argsM, _, resStM, retM, ccM, hfcMLt, _, hpM, _, hcM, htM, hth⟩ :=
          step_call henv253 hdec hth
        simp only [popArgs] at hpM
        obtain ⟨hargsM, hcsM⟩ := Prod.mk.inj (Option.some.inj hpM)
        rw [← hargsM] at hcM; rw [← hcsM] at hth
        obtain ⟨rM, rfl⟩ := takeResults_one_eq_some htM
        obtain ⟨_, _, hth⟩ := step_localSet hth
        obtain ⟨_, _, hth⟩ := step_localGet hth
        simp only [setAt, beq_self_eq_true, ↓reduceIte] at hth
        obtain ⟨_, _, hth⟩ := step_i32Eqz hth
        by_cases hrM : rM = 0
        · subst hrM
          obtain ⟨_, _, _, _, _, _, hthZ, hrestZ⟩ := step_ifElse_true (by decide) hth
          obtain ⟨_, _, hthZ⟩ := step_i32Const hthZ
          obtain ⟨rfl, rfl⟩ := step_ret hthZ
          rcases hrestZ with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
          · cases h1
          · cases h1
          · cases h1
          · rcases hrest11 with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
            · cases h1
            · cases h1
            · cases h1
            · rcases hblkCont with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
              · cases h1
              · cases h1
              · cases h1
              · simp only [takeResults] at htake
                have h01 : (0 : UInt32) = ty := (List.cons.inj (Option.some.inj htake)).1
                exact absurd h01.symm hty
        · have hrMF : (boolToU32 (rM == 0) != 0) = false := by rw [beq_false_of_ne hrM]; decide
          obtain ⟨_, _, hth⟩ := step_ifElse_false_empty hrMF hth
          obtain ⟨rfl, rfl⟩ := step_br hth
          rcases hrest11 with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, rfl, rfl⟩ | ⟨h1, _⟩
          · cases h1
          · cases h1
          · cases h1
            rcases hblkCont with ⟨h1, _⟩ | ⟨_, hepi⟩ | ⟨_, h1, _⟩ | ⟨h1, _⟩
            · cases h1
            · have hnodeM := A.expr_node_spec e hv; rw [hd] at hnodeM
              obtain ⟨_, hinnerV, hinnerD⟩ := hnodeM
              have hreadEq : mP.read32 (exprAddr e + 4) = m.read32 (exprAddr e + 4) := by
                have hlt := A.expr_valid_lt e hv
                have ha := exprAddr_toNat e hlt
                have hmax : exprMaxEntries = 20971519 := rfl
                have h4a : (exprAddr e + 4).toNat = (exprAddr e).toNat + 4 := by
                  rw [UInt32.toNat_add]; have : (4 : UInt32).toNat = 4 := rfl; omega
                exact (read32_eq_of_memAgreeOn hm1P (by omega) (by omega) (by omega)).symm
              rw [hreadEq] at hcM
              simp only [List.nil_append] at hcM hepi
              have hinnerF3P : FragmentF3 AP (m.read32 (exprAddr e + 4)) :=
                hinnerF3.preserveCore hAPeV hAPeD hAPlV hAPlD hm1P hm2P
              have hfcM_lt : fcM < f := by omega
              obtain ⟨hgM, hm1M, hm2M, ⟨AM, hAMeV, hAMeD, hAMlV, hAMlD⟩, hrMV, hTypInner⟩ :=
                ih fcM hfcM_lt AP (by rw [hAPeV]; exact hinnerV) hinnerF3P hcM htM hrM
              rw [hgM] at hepi
              have hTypE : Spec.HasType env lctx (AM.denoteExpr e) (AM.denoteExpr rM) := by
                rw [hAMeD, hAPeD, hd]
                rw [hAPeD, hinnerD] at hTypInner
                exact Spec.HasType.mdata hTypInner
              obtain ⟨_, hstkE, hgE, hm1E, hm2E, ⟨AE, hAEeV, hAEeD, hAElV, hAElD⟩⟩ :=
                eval_infer_type_epilogue_ext hext AM (e := e) (res := rM) (loc := setAt locP 3 rM) (lk := r2CtxForKey mP g e)
                  (by simp [setAt, hl0]) (by simp [setAt, hl1]) (by simp [setAt])
                  (by rw [hAMeV, hAPeV]; exact hv) (by rw [hAMeV]; exact hrMV) hTypE
                  (by simpa [List.append_eq] using hepi)
              rw [hstkE] at htake; simp only [takeResults] at htake
              have hreq : rM = ty := (List.cons.inj (Option.some.inj htake)).1; subst hreq
              rw [hAPeV] at hrMV
              rw [hAMeD, hAPeD] at hTypE
              exact ⟨hgE, memAgreeOn_trans hm1P (memAgreeOn_trans hm1M hm1E),
                memAgreeOn_trans hm2P (memAgreeOn_trans hm2M hm2E),
                ⟨AE, hAEeV.trans (hAMeV.trans hAPeV), hAEeD.trans (hAMeD.trans hAPeD),
                     hAElV.trans (hAMlV.trans hAPlV), hAElD.trans (hAMlD.trans hAPlD)⟩,
                hrMV, hTypE⟩
            · cases h1
            · cases h1
          · cases h1
      · cases h1
      · cases h1

/--
  **Flagship Theorem F3-5 (`infer_type_f3_sound`)**:
  Executing the **ACTUAL Wasm32 `$infer_type` (func 253)** bytecode (`rawBody_infer_type`)
  over `ByteMem` on ANY `FragmentF3` expression (`FVar`, `Sort`, `Const` mono/poly, `App`,
  `Lam`, `ForallE`, `LetE`, `MData`):
  1. Preserves `ArenaValid m' g' env lctx`, AND
  2. Proves **`Spec.HasType env lctx (A.denoteExpr e) (A.denoteExpr ty)`**!
-/
theorem infer_type_f3_sound
    {envM : ModuleEnv} (hext : ExtendsVerticalEnv envM) (hc : F3Contracts envM)
    {f : Nat} {m m' : ByteMem} {g g' : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx) {e ty : UInt32}
    (heV : A.exprValid e) (heF3 : FragmentF3 A e) (hty : ty ≠ 0)
    (hExec : byteExecRaw envM f rawBody_infer_type [e] g m = some ([ty], g', m')) :
    g' = g ∧
    memAgreeOn m m' 0x2C 0x35000000 ∧
    memAgreeOn m m' 0x35201800 0x35202000 ∧
    (∃ A' : ArenaValid m' g' env lctx,
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr ∧
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel) ∧
    A.exprValid ty ∧
    Spec.HasType env lctx (A.denoteExpr e) (A.denoteExpr ty) := by
  obtain ⟨litNatB, litStrB, projB, hdec⟩ := decode_infer_type_f3
  obtain ⟨_, st', _, hev, hstk, hg', hm'⟩ := byteExecRaw_inv hdec hExec
  rw [← hg', ← hm']
  obtain ⟨hg, hm1, hm2, hA', htyV, hTyp⟩ :=
    eval_infer_type_f3 hext hc hdec A heV heF3 hev (by simp [hstk, takeResults]) hty
  rw [hg]
  exact ⟨rfl, hm1, hm2, hA', htyV, hTyp⟩


end VerticalSoundnessF3
