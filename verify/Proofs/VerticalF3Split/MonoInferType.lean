import Proofs.VerticalF3Split.MonoInferHelpers

/-!
  `Proofs.VerticalF3Split.MonoInferType` — Wave 25 Monotone-Arena `$infer_type` (func 244)
  Soundness under `SubEnv verticalEnvCore envM` + `F3MonoContractsFor`.

  Allows level and expression arenas (`g 2`, `g 3`, `[0x05000000, 0x32800000)`) to grow
  monotonically (`ArenaMono A A'`) during type inference for `App`, `Lam`, `ForallE`,
  `LetE`, and `MData`.
-/

namespace Proofs.VerticalF3

open Wasm Kernel Spec Generated.Vertical
open Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf Proofs.VerticalMid
open VerticalSoundness Proofs.VerticalF2 VerticalSoundnessF2 VerticalSoundnessF3
open Proofs.InferAppBinder (ArenaMono)

-- =============================================================================
-- Monotone `$infer_type` (func 244) Soundness under `SubEnv` + `F3MonoContractsFor`
-- =============================================================================

/--
  **Monotone `$infer_type` (func 244) Soundness**:
  Under `SubEnv verticalEnv envM` and `F3MonoContractsFor envM env (DeclMonoInv m0 g0)`,
  executing real Wasm32 `$infer_type(e)` on ANY `IsMonoF3Expr` expression (`App`, `Lam`,
  `ForallE`, `LetE`, `MData`) returning `ty ≠ 0` yields:
  - `g' 6 = g 6 ∧ g' 10 = g 10 ∧ g' 41 = g 41`,
  - `A' : ArenaValid st'.mem st'.globals env []` with **`ArenaMono A A'`** and `DeclMonoInv m0 g0 A'`,
  - `A'.exprValid ty` and **`Spec.HasType env [] (A.denoteExpr e) (A'.denoteExpr ty)`**!
-/
theorem eval_infer_type_f3_mono
    {envM : ModuleEnv} (hsub : SubEnv verticalEnvCore envM)
    {env : VEnv} {m0 : ByteMem} {g0 : Nat → UInt32}
    (hc : F3MonoContractsFor envM env (DeclMonoInv m0 g0))
    {litNatB litStrB projB : List Instr}
    (hdec : Decode.decodeBody rawBody_infer_type = some ⟨9,
      inferTypePrefix ++
      [.block .empty (inferTypeDispatch
        inferTypeAppBranch inferTypeLamBranch inferTypePiBranch inferTypeLetBranch
        litNatB litStrB projB)] ++
      inferTypeEpilogue⟩)
    {f : Nat} {m : ByteMem} {g : Nat → UInt32}
    (A : ArenaValid m g env []) (hInv : DeclMonoInv m0 g0 A)
    {e ty : UInt32} {cc : Control} {st' : ByteState}
    (heV : A.exprValid e)
    (heF3 : IsMonoF3Expr (A.denoteExpr e))
    (heReady : InferReady g (A.denoteExpr e))
    (h : byteEvalInstrs envM f
          (inferTypePrefix ++
           [.block .empty (inferTypeDispatch
             inferTypeAppBranch inferTypeLamBranch inferTypePiBranch inferTypeLetBranch
             litNatB litStrB projB)] ++
           inferTypeEpilogue)
          { locals := initLocals [e], globals := g, mem := m, stack := [] } = .ok cc st')
    (htake : takeResults 1 st'.stack = some [ty])
    (hty : ty ≠ 0) :
    st'.globals 6 = g 6 ∧ st'.globals 10 = g 10 ∧ st'.globals 41 = g 41 ∧
    ∃ A' : ArenaValid st'.mem st'.globals env [],
      ArenaMono A A' ∧ DeclMonoInv m0 g0 A' ∧ A'.exprValid ty ∧
      Spec.HasType env [] (A.denoteExpr e) (A'.denoteExpr ty) := by
  obtain ⟨de, hden⟩ : ∃ de, A.denoteExpr e = de := ⟨_, rfl⟩
  rw [hden] at heF3 heReady
  induction de generalizing f m g e ty cc st' with
  | bvar _ | fvar _ | sort _ | const _ _ | litNat _ | litStr _ | proj _ _ _ =>
    cases heF3
  | app fn arg =>
    have htag4 : (A.denoteExpr e).tag = 4 := by rw [hden]; rfl
    rw [List.append_assoc] at h
    obtain ⟨_, _, _, stP, _, _, hp, hrest⟩ := byteEvalInstrs_append_inv h
    obtain ⟨hgP, hm1P, _, ⟨AP, hAPeV, hAPeD, hAPlV, hAPlD⟩, hPcase⟩ :=
      eval_infer_type_prefix_gt1_sub hsub A heV (by rw [htag4]; decide) hp
    have hMonoP : ArenaMono A AP :=
      ⟨fun x hx => ⟨by rw [hAPeV]; exact hx, by rw [hAPeD]⟩,
       fun l hl => ⟨by rw [hAPlV]; exact hl, by rw [hAPlD]⟩⟩
    have hInvP : DeclMonoInv m0 g0 AP := DeclMonoInv.of_coreFrame hInv hm1P hAPeV hAPeD
    rcases hPcase with ⟨rfl, r, hstkP, _, hrV, hTyp⟩ | ⟨rfl, hstkP, hl0, _, hl2, _, _, _, _, _⟩
    · rcases hrest with ⟨h1, _⟩ | ⟨_, rfl, rfl⟩ | ⟨_, h1, _⟩
      · cases h1
      · rw [hstkP] at htake; simp only [takeResults] at htake
        have hreq : r = ty := (List.cons.inj (Option.some.inj htake)).1; subst hreq
        refine ⟨by rw [hgP], by rw [hgP], by rw [hgP], hgP ▸ AP,
          by cases hgP; exact hMonoP, by cases hgP; exact hInvP,
          by cases hgP; rw [hAPeV]; exact hrV, by cases hgP; rw [hAPeD]; exact hTyp⟩
      · cases h1
    · rcases hrest with ⟨_, hblk⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩
      · obtain ⟨_, _, _, _, _, _, hdisp, hblkCont⟩ := step_block hblk
        unfold inferTypeDispatch at hdisp
        rcases stP with ⟨locP, gP, mP, stkP⟩
        dsimp only at hstkP hl0 hl2 hgP hm1P AP hMonoP hInvP hdisp ⊢
        subst hstkP; rw [hgP] at hdisp
        obtain ⟨_, _, hdisp⟩ := step_localGet hdisp; rw [hl2, htag4] at hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Const hdisp; obtain ⟨_, _, hdisp⟩ := step_i32Eq hdisp
        obtain ⟨_, _, hdisp⟩ := step_ifElse_false_empty (by decide) hdisp
        obtain ⟨_, _, hdisp⟩ := step_localGet hdisp; rw [hl2, htag4] at hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Const hdisp; obtain ⟨_, _, hdisp⟩ := step_i32Eq hdisp
        obtain ⟨_, _, hdisp⟩ := step_ifElse_false_empty (by decide) hdisp
        obtain ⟨_, _, hdisp⟩ := step_localGet hdisp; rw [hl2, htag4] at hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Const hdisp; obtain ⟨_, _, hdisp⟩ := step_i32Eq hdisp
        obtain ⟨_, _, _, _, _, _, hth, hrest4⟩ := step_ifElse_true (by decide) hdisp
        unfold inferTypeAppBranch at hth
        obtain ⟨_, _, hth⟩ := step_localGet hth; rw [hl0] at hth
        obtain ⟨spec, body, henv234, hdec234⟩ := call_inv_spec_body hth
        obtain ⟨fcA, _, argsA, _, resStA, retA, ccA, _, _, hpA, hccA, hcA, htA, hth⟩ :=
          step_call henv234 hdec234 hth
        have ⟨hnpA, hnrA⟩ := hc.inferApp.1 spec henv234
        rw [hnpA] at hpA; simp only [popArgs] at hpA
        obtain ⟨hargsA, hcsA⟩ := Prod.mk.inj (Option.some.inj hpA)
        rw [← hargsA] at hcA; rw [← hcsA] at hth; rw [hnrA] at htA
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
            obtain ⟨hg6, hg10, hg41, AA, hMonoA, hInvA, htyV, hTyp⟩ :=
              hc.inferApp.2 fcA mP g AP e rA spec body ccA resStA henv234 hdec234 hInvP
                (by rw [hAPeV]; exact heV) (by rw [hAPeD]; exact htag4)
                (by rw [hAPeD, hden]; exact heReady) hccA hcA (by rw [hnrA]; exact htA) hty
            rw [hAPeD] at hTyp
            exact ⟨hg6, hg10, hg41, AA, ArenaMono.trans hMonoP hMonoA, hInvA, htyV, hTyp⟩
      · cases h1
      · cases h1
  | lam n dom body bi =>
    have htag5 : (A.denoteExpr e).tag = 5 := by rw [hden]; rfl
    rw [List.append_assoc] at h
    obtain ⟨_, _, _, stP, _, _, hp, hrest⟩ := byteEvalInstrs_append_inv h
    obtain ⟨hgP, hm1P, _, ⟨AP, hAPeV, hAPeD, hAPlV, hAPlD⟩, hPcase⟩ :=
      eval_infer_type_prefix_gt1_sub hsub A heV (by rw [htag5]; decide) hp
    have hMonoP : ArenaMono A AP :=
      ⟨fun x hx => ⟨by rw [hAPeV]; exact hx, by rw [hAPeD]⟩,
       fun l hl => ⟨by rw [hAPlV]; exact hl, by rw [hAPlD]⟩⟩
    have hInvP : DeclMonoInv m0 g0 AP := DeclMonoInv.of_coreFrame hInv hm1P hAPeV hAPeD
    rcases hPcase with ⟨rfl, r, hstkP, _, hrV, hTyp⟩ | ⟨rfl, hstkP, hl0, hl1, hl2, _, _, _, _, _⟩
    · rcases hrest with ⟨h1, _⟩ | ⟨_, rfl, rfl⟩ | ⟨_, h1, _⟩
      · cases h1
      · rw [hstkP] at htake; simp only [takeResults] at htake
        have hreq : r = ty := (List.cons.inj (Option.some.inj htake)).1; subst hreq
        refine ⟨by rw [hgP], by rw [hgP], by rw [hgP], hgP ▸ AP,
          by cases hgP; exact hMonoP, by cases hgP; exact hInvP,
          by cases hgP; rw [hAPeV]; exact hrV, by cases hgP; rw [hAPeD]; exact hTyp⟩
      · cases h1
    · rcases hrest with ⟨_, hblk⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩
      · obtain ⟨_, _, _, _, _, _, hdisp, hblkCont⟩ := step_block hblk
        unfold inferTypeDispatch at hdisp
        rcases stP with ⟨locP, gP, mP, stkP⟩
        dsimp only at hstkP hl0 hl1 hl2 hgP hm1P AP hMonoP hInvP hdisp ⊢
        subst hstkP; rw [hgP] at hdisp
        obtain ⟨_, _, hdisp⟩ := step_localGet hdisp; rw [hl2, htag5] at hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Const hdisp; obtain ⟨_, _, hdisp⟩ := step_i32Eq hdisp
        obtain ⟨_, _, hdisp⟩ := step_ifElse_false_empty (by decide) hdisp
        obtain ⟨_, _, hdisp⟩ := step_localGet hdisp; rw [hl2, htag5] at hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Const hdisp; obtain ⟨_, _, hdisp⟩ := step_i32Eq hdisp
        obtain ⟨_, _, hdisp⟩ := step_ifElse_false_empty (by decide) hdisp
        obtain ⟨_, _, hdisp⟩ := step_localGet hdisp; rw [hl2, htag5] at hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Const hdisp; obtain ⟨_, _, hdisp⟩ := step_i32Eq hdisp
        obtain ⟨_, _, hdisp⟩ := step_ifElse_false_empty (by decide) hdisp
        obtain ⟨_, _, hdisp⟩ := step_localGet hdisp; rw [hl2, htag5] at hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Const hdisp; obtain ⟨_, _, hdisp⟩ := step_i32Eq hdisp
        obtain ⟨_, _, _, _, _, _, hth, hrest5⟩ := step_ifElse_true (by decide) hdisp
        unfold inferTypeLamBranch at hth
        obtain ⟨_, _, hth⟩ := step_localGet hth; rw [hl0] at hth
        have henv241 : envM 241 = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_infer_lam } :=
          hsub 241 _ rfl
        obtain ⟨_, _, argsL, _, resStL, _, _, _, _, hpL, _, hcL, htL, hth⟩ :=
          step_call henv241 decode_chk_infer_lam hth
        simp only [popArgs] at hpL
        obtain ⟨hargsL, hcsL⟩ := Prod.mk.inj (Option.some.inj hpL)
        rw [← hargsL] at hcL; rw [← hcsL] at hth
        obtain ⟨rL, rfl⟩ := takeResults_one_eq_some htL
        obtain ⟨_, _, hth⟩ := step_localSet hth
        by_cases hrL : rL = 0
        · subst hrL
          exact absurd (elim_infer_zero_return hth hrest5 hblkCont htake hty) id
        · unfold chkInferLamInstrs at hcL; simp only [List.nil_append] at hcL
          obtain ⟨_, _, hcL⟩ := step_localGet hcL
          have hl0c : initLocals [e] 0 = e := rfl; rw [hl0c] at hcL
          obtain ⟨_, _, hcL⟩ := step_i32Const hcL
          obtain ⟨specB, bodyB, henv240, hdec240⟩ := call_inv_spec_body hcL
          obtain ⟨fcB, _, argsB, _, resStB, _, ccB, _, _, hpB, hccB, hcB, htB, hcL⟩ :=
            step_call henv240 hdec240 hcL
          have ⟨hnpB, hnrB⟩ := hc.inferBinder.1 specB henv240
          rw [hnpB] at hpB; simp only [popArgs] at hpB
          obtain ⟨hargsB, hcsB⟩ := Prod.mk.inj (Option.some.inj hpB)
          rw [← hargsB] at hcB; rw [← hcsB] at hcL; rw [hnrB] at htB
          obtain ⟨rB, rfl⟩ := takeResults_one_eq_some htB
          obtain ⟨_, rfl⟩ := step_nil hcL
          have hrEq : rB = rL := by simpa [takeResults] using htL
          subst hrEq; simp only [List.nil_append, List.cons_append] at hcB
          obtain ⟨hg6, hg10, hg41, AL, hMonoL, hInvL, hrLV, hTypL⟩ :=
            hc.inferBinder.2 fcB mP g AP e 0 rB specB bodyB ccB resStB henv240 hdec240 hInvP
              (by rw [hAPeV]; exact heV) (Or.inl ⟨rfl, by rw [hAPeD]; exact htag5⟩)
              (by rw [hAPeD, hden]; exact heReady) hccB hcB (by rw [hnrB]; exact htB) hrL
          obtain ⟨hg6', hg10', hg41', AE, hMonoE, hInvE, htyVE, hTypE⟩ :=
            finish_infer_branch_epilogue hsub hMonoL hInvL hl0 hl1
              (by rw [hAPeV]; exact heV) hrLV hTypL hg6 hg10 hg41 hrL hth hrest5 hblkCont htake
          rw [hAPeD] at hTypE
          exact ⟨hg6', hg10', hg41', AE, ArenaMono.trans hMonoP hMonoE, hInvE, htyVE, hTypE⟩
      · cases h1
      · cases h1
  | forallE n dom body bi =>
    have htag6 : (A.denoteExpr e).tag = 6 := by rw [hden]; rfl
    rw [List.append_assoc] at h
    obtain ⟨_, _, _, stP, _, _, hp, hrest⟩ := byteEvalInstrs_append_inv h
    obtain ⟨hgP, hm1P, _, ⟨AP, hAPeV, hAPeD, hAPlV, hAPlD⟩, hPcase⟩ :=
      eval_infer_type_prefix_gt1_sub hsub A heV (by rw [htag6]; decide) hp
    have hMonoP : ArenaMono A AP :=
      ⟨fun x hx => ⟨by rw [hAPeV]; exact hx, by rw [hAPeD]⟩,
       fun l hl => ⟨by rw [hAPlV]; exact hl, by rw [hAPlD]⟩⟩
    have hInvP : DeclMonoInv m0 g0 AP := DeclMonoInv.of_coreFrame hInv hm1P hAPeV hAPeD
    rcases hPcase with ⟨rfl, r, hstkP, _, hrV, hTyp⟩ | ⟨rfl, hstkP, hl0, hl1, hl2, _, _, _, _, _⟩
    · rcases hrest with ⟨h1, _⟩ | ⟨_, rfl, rfl⟩ | ⟨_, h1, _⟩
      · cases h1
      · rw [hstkP] at htake; simp only [takeResults] at htake
        have hreq : r = ty := (List.cons.inj (Option.some.inj htake)).1; subst hreq
        refine ⟨by rw [hgP], by rw [hgP], by rw [hgP], hgP ▸ AP,
          by cases hgP; exact hMonoP, by cases hgP; exact hInvP,
          by cases hgP; rw [hAPeV]; exact hrV, by cases hgP; rw [hAPeD]; exact hTyp⟩
      · cases h1
    · rcases hrest with ⟨_, hblk⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩
      · obtain ⟨_, _, _, _, _, _, hdisp, hblkCont⟩ := step_block hblk
        unfold inferTypeDispatch at hdisp
        rcases stP with ⟨locP, gP, mP, stkP⟩
        dsimp only at hstkP hl0 hl1 hl2 hgP hm1P AP hMonoP hInvP hdisp ⊢
        subst hstkP; rw [hgP] at hdisp
        obtain ⟨_, _, hdisp⟩ := step_localGet hdisp; rw [hl2, htag6] at hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Const hdisp; obtain ⟨_, _, hdisp⟩ := step_i32Eq hdisp
        obtain ⟨_, _, hdisp⟩ := step_ifElse_false_empty (by decide) hdisp
        obtain ⟨_, _, hdisp⟩ := step_localGet hdisp; rw [hl2, htag6] at hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Const hdisp; obtain ⟨_, _, hdisp⟩ := step_i32Eq hdisp
        obtain ⟨_, _, hdisp⟩ := step_ifElse_false_empty (by decide) hdisp
        obtain ⟨_, _, hdisp⟩ := step_localGet hdisp; rw [hl2, htag6] at hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Const hdisp; obtain ⟨_, _, hdisp⟩ := step_i32Eq hdisp
        obtain ⟨_, _, hdisp⟩ := step_ifElse_false_empty (by decide) hdisp
        obtain ⟨_, _, hdisp⟩ := step_localGet hdisp; rw [hl2, htag6] at hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Const hdisp; obtain ⟨_, _, hdisp⟩ := step_i32Eq hdisp
        obtain ⟨_, _, hdisp⟩ := step_ifElse_false_empty (by decide) hdisp
        obtain ⟨_, _, hdisp⟩ := step_localGet hdisp; rw [hl2, htag6] at hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Const hdisp; obtain ⟨_, _, hdisp⟩ := step_i32Eq hdisp
        obtain ⟨_, _, _, _, _, _, hth, hrest6⟩ := step_ifElse_true (by decide) hdisp
        unfold inferTypePiBranch at hth
        obtain ⟨_, _, hth⟩ := step_localGet hth; rw [hl0] at hth
        have henv242 : envM 242 = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_infer_forall } :=
          hsub 242 _ rfl
        obtain ⟨_, _, argsP, _, resStP, _, _, _, _, hpP, _, hcP, htP, hth⟩ :=
          step_call henv242 decode_chk_infer_forall hth
        simp only [popArgs] at hpP
        obtain ⟨hargsP, hcsP⟩ := Prod.mk.inj (Option.some.inj hpP)
        rw [← hargsP] at hcP; rw [← hcsP] at hth
        obtain ⟨rP, rfl⟩ := takeResults_one_eq_some htP
        obtain ⟨_, _, hth⟩ := step_localSet hth
        by_cases hrP : rP = 0
        · subst hrP
          exact absurd (elim_infer_zero_return hth hrest6 hblkCont htake hty) id
        · unfold chkInferForallInstrs at hcP; simp only [List.nil_append] at hcP
          obtain ⟨_, _, hcP⟩ := step_localGet hcP
          have hl0c : initLocals [e] 0 = e := rfl; rw [hl0c] at hcP
          obtain ⟨_, _, hcP⟩ := step_i32Const hcP
          obtain ⟨specB, bodyB, henv240, hdec240⟩ := call_inv_spec_body hcP
          obtain ⟨fcB, _, argsB, _, resStB, _, ccB, _, _, hpB, hccB, hcB, htB, hcP⟩ :=
            step_call henv240 hdec240 hcP
          have ⟨hnpB, hnrB⟩ := hc.inferBinder.1 specB henv240
          rw [hnpB] at hpB; simp only [popArgs] at hpB
          obtain ⟨hargsB, hcsB⟩ := Prod.mk.inj (Option.some.inj hpB)
          rw [← hargsB] at hcB; rw [← hcsB] at hcP; rw [hnrB] at htB
          obtain ⟨rB, rfl⟩ := takeResults_one_eq_some htB
          obtain ⟨_, rfl⟩ := step_nil hcP
          have hrEq : rB = rP := by simpa [takeResults] using htP
          subst hrEq; simp only [List.nil_append, List.cons_append] at hcB
          obtain ⟨hg6, hg10, hg41, APi, hMonoPi, hInvPi, hrPV, hTypP⟩ :=
            hc.inferBinder.2 fcB mP g AP e 1 rB specB bodyB ccB resStB henv240 hdec240 hInvP
              (by rw [hAPeV]; exact heV) (Or.inr ⟨rfl, by rw [hAPeD]; exact htag6⟩)
              (by rw [hAPeD, hden]; exact heReady) hccB hcB (by rw [hnrB]; exact htB) hrP
          obtain ⟨hg6', hg10', hg41', AE, hMonoE, hInvE, htyVE, hTypE⟩ :=
            finish_infer_branch_epilogue hsub hMonoPi hInvPi hl0 hl1
              (by rw [hAPeV]; exact heV) hrPV hTypP hg6 hg10 hg41 hrP hth hrest6 hblkCont htake
          rw [hAPeD] at hTypE
          exact ⟨hg6', hg10', hg41', AE, ArenaMono.trans hMonoP hMonoE, hInvE, htyVE, hTypE⟩
      · cases h1
      · cases h1
  | letE n tyV val body =>
    have htag7 : (A.denoteExpr e).tag = 7 := by rw [hden]; rfl
    rw [List.append_assoc] at h
    obtain ⟨_, _, _, stP, _, _, hp, hrest⟩ := byteEvalInstrs_append_inv h
    obtain ⟨hgP, hm1P, _, ⟨AP, hAPeV, hAPeD, hAPlV, hAPlD⟩, hPcase⟩ :=
      eval_infer_type_prefix_gt1_sub hsub A heV (by rw [htag7]; decide) hp
    have hMonoP : ArenaMono A AP :=
      ⟨fun x hx => ⟨by rw [hAPeV]; exact hx, by rw [hAPeD]⟩,
       fun l hl => ⟨by rw [hAPlV]; exact hl, by rw [hAPlD]⟩⟩
    have hInvP : DeclMonoInv m0 g0 AP := DeclMonoInv.of_coreFrame hInv hm1P hAPeV hAPeD
    rcases hPcase with ⟨rfl, r, hstkP, _, hrV, hTyp⟩ | ⟨rfl, hstkP, hl0, hl1, hl2, _, _, _, _, _⟩
    · rcases hrest with ⟨h1, _⟩ | ⟨_, rfl, rfl⟩ | ⟨_, h1, _⟩
      · cases h1
      · rw [hstkP] at htake; simp only [takeResults] at htake
        have hreq : r = ty := (List.cons.inj (Option.some.inj htake)).1; subst hreq
        refine ⟨by rw [hgP], by rw [hgP], by rw [hgP], hgP ▸ AP,
          by cases hgP; exact hMonoP, by cases hgP; exact hInvP,
          by cases hgP; rw [hAPeV]; exact hrV, by cases hgP; rw [hAPeD]; exact hTyp⟩
      · cases h1
    · rcases hrest with ⟨_, hblk⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩
      · obtain ⟨_, _, _, _, _, _, hdisp, hblkCont⟩ := step_block hblk
        unfold inferTypeDispatch at hdisp
        rcases stP with ⟨locP, gP, mP, stkP⟩
        dsimp only at hstkP hl0 hl1 hl2 hgP hm1P AP hMonoP hInvP hdisp ⊢
        subst hstkP; rw [hgP] at hdisp
        obtain ⟨_, _, hdisp⟩ := step_localGet hdisp; rw [hl2, htag7] at hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Const hdisp; obtain ⟨_, _, hdisp⟩ := step_i32Eq hdisp
        obtain ⟨_, _, hdisp⟩ := step_ifElse_false_empty (by decide) hdisp
        obtain ⟨_, _, hdisp⟩ := step_localGet hdisp; rw [hl2, htag7] at hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Const hdisp; obtain ⟨_, _, hdisp⟩ := step_i32Eq hdisp
        obtain ⟨_, _, hdisp⟩ := step_ifElse_false_empty (by decide) hdisp
        obtain ⟨_, _, hdisp⟩ := step_localGet hdisp; rw [hl2, htag7] at hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Const hdisp; obtain ⟨_, _, hdisp⟩ := step_i32Eq hdisp
        obtain ⟨_, _, hdisp⟩ := step_ifElse_false_empty (by decide) hdisp
        obtain ⟨_, _, hdisp⟩ := step_localGet hdisp; rw [hl2, htag7] at hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Const hdisp; obtain ⟨_, _, hdisp⟩ := step_i32Eq hdisp
        obtain ⟨_, _, hdisp⟩ := step_ifElse_false_empty (by decide) hdisp
        obtain ⟨_, _, hdisp⟩ := step_localGet hdisp; rw [hl2, htag7] at hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Const hdisp; obtain ⟨_, _, hdisp⟩ := step_i32Eq hdisp
        obtain ⟨_, _, hdisp⟩ := step_ifElse_false_empty (by decide) hdisp
        obtain ⟨_, _, hdisp⟩ := step_localGet hdisp; rw [hl2, htag7] at hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Const hdisp; obtain ⟨_, _, hdisp⟩ := step_i32Eq hdisp
        obtain ⟨_, _, _, _, _, _, hth, hrest7⟩ := step_ifElse_true (by decide) hdisp
        unfold inferTypeLetBranch at hth
        obtain ⟨_, _, hth⟩ := step_localGet hth; rw [hl0] at hth
        obtain ⟨specLt, bodyLt, henv243, hdec243⟩ := call_inv_spec_body hth
        obtain ⟨fcLt, _, argsLt, _, resStLt, _, ccLt, _, _, hpLt, hccLt, hcLt, htLt, hth⟩ :=
          step_call henv243 hdec243 hth
        have ⟨hnpLt, hnrLt⟩ := hc.inferLet.1 specLt henv243
        rw [hnpLt] at hpLt; simp only [popArgs] at hpLt
        obtain ⟨hargsLt, hcsLt⟩ := Prod.mk.inj (Option.some.inj hpLt)
        rw [← hargsLt] at hcLt; rw [← hcsLt] at hth; rw [hnrLt] at htLt
        obtain ⟨rLt, rfl⟩ := takeResults_one_eq_some htLt
        obtain ⟨_, _, hth⟩ := step_localSet hth
        by_cases hrLt : rLt = 0
        · subst hrLt
          exact absurd (elim_infer_zero_return hth hrest7 hblkCont htake hty) id
        · simp only [List.nil_append] at hcLt
          obtain ⟨hg6, hg10, hg41, ALt, hMonoLt, hInvLt, hrLtV, hTypLt⟩ :=
            hc.inferLet.2 fcLt mP g AP e rLt specLt bodyLt ccLt resStLt henv243 hdec243 hInvP
              (by rw [hAPeV]; exact heV) (by rw [hAPeD]; exact htag7)
              (by rw [hAPeD, hden]; exact heReady) hccLt hcLt (by rw [hnrLt]; exact htLt) hrLt
          obtain ⟨hg6', hg10', hg41', AE, hMonoE, hInvE, htyVE, hTypE⟩ :=
            finish_infer_branch_epilogue hsub hMonoLt hInvLt hl0 hl1
              (by rw [hAPeV]; exact heV) hrLtV hTypLt hg6 hg10 hg41 hrLt hth hrest7 hblkCont htake
          rw [hAPeD] at hTypE
          exact ⟨hg6', hg10', hg41', AE, ArenaMono.trans hMonoP hMonoE, hInvE, htyVE, hTypE⟩
      · cases h1
      · cases h1
  | mdata inner ih =>
    have htag11 : (A.denoteExpr e).tag = 11 := by rw [hden]; rfl
    rw [List.append_assoc] at h
    obtain ⟨_, _, _, stP, _, _, hp, hrest⟩ := byteEvalInstrs_append_inv h
    obtain ⟨hgP, hm1P, _, ⟨AP, hAPeV, hAPeD, hAPlV, hAPlD⟩, hPcase⟩ :=
      eval_infer_type_prefix_gt1_sub hsub A heV (by rw [htag11]; decide) hp
    have hMonoP : ArenaMono A AP :=
      ⟨fun x hx => ⟨by rw [hAPeV]; exact hx, by rw [hAPeD]⟩,
       fun l hl => ⟨by rw [hAPlV]; exact hl, by rw [hAPlD]⟩⟩
    have hInvP : DeclMonoInv m0 g0 AP := DeclMonoInv.of_coreFrame hInv hm1P hAPeV hAPeD
    rcases hPcase with ⟨rfl, r, hstkP, _, hrV, hTyp⟩ | ⟨rfl, hstkP, hl0, hl1, hl2, _, hl4, _, _, _⟩
    · rcases hrest with ⟨h1, _⟩ | ⟨_, rfl, rfl⟩ | ⟨_, h1, _⟩
      · cases h1
      · rw [hstkP] at htake; simp only [takeResults] at htake
        have hreq : r = ty := (List.cons.inj (Option.some.inj htake)).1; subst hreq
        refine ⟨by rw [hgP], by rw [hgP], by rw [hgP], hgP ▸ AP,
          by cases hgP; exact hMonoP, by cases hgP; exact hInvP,
          by cases hgP; rw [hAPeV]; exact hrV, by cases hgP; rw [hAPeD]; exact hTyp⟩
      · cases h1
    · rcases hrest with ⟨_, hblk⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩
      · obtain ⟨_, _, _, _, _, _, hdisp, hblkCont⟩ := step_block hblk
        unfold inferTypeDispatch at hdisp
        rcases stP with ⟨locP, gP, mP, stkP⟩
        dsimp only at hstkP hl0 hl1 hl2 hl4 hgP hm1P AP hMonoP hInvP hdisp ⊢
        subst hstkP; rw [hgP] at hdisp
        -- Step past tags 2, 3, 4, 5, 6, 7, 8, 9, 10 to reach tag 11 (`MData`)
        obtain ⟨_, _, hdisp⟩ := step_localGet hdisp; rw [hl2, htag11] at hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Const hdisp; obtain ⟨_, _, hdisp⟩ := step_i32Eq hdisp
        obtain ⟨_, _, hdisp⟩ := step_ifElse_false_empty (by decide) hdisp
        obtain ⟨_, _, hdisp⟩ := step_localGet hdisp; rw [hl2, htag11] at hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Const hdisp; obtain ⟨_, _, hdisp⟩ := step_i32Eq hdisp
        obtain ⟨_, _, hdisp⟩ := step_ifElse_false_empty (by decide) hdisp
        obtain ⟨_, _, hdisp⟩ := step_localGet hdisp; rw [hl2, htag11] at hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Const hdisp; obtain ⟨_, _, hdisp⟩ := step_i32Eq hdisp
        obtain ⟨_, _, hdisp⟩ := step_ifElse_false_empty (by decide) hdisp
        obtain ⟨_, _, hdisp⟩ := step_localGet hdisp; rw [hl2, htag11] at hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Const hdisp; obtain ⟨_, _, hdisp⟩ := step_i32Eq hdisp
        obtain ⟨_, _, hdisp⟩ := step_ifElse_false_empty (by decide) hdisp
        obtain ⟨_, _, hdisp⟩ := step_localGet hdisp; rw [hl2, htag11] at hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Const hdisp; obtain ⟨_, _, hdisp⟩ := step_i32Eq hdisp
        obtain ⟨_, _, hdisp⟩ := step_ifElse_false_empty (by decide) hdisp
        obtain ⟨_, _, hdisp⟩ := step_localGet hdisp; rw [hl2, htag11] at hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Const hdisp; obtain ⟨_, _, hdisp⟩ := step_i32Eq hdisp
        obtain ⟨_, _, hdisp⟩ := step_ifElse_false_empty (by decide) hdisp
        obtain ⟨_, _, hdisp⟩ := step_localGet hdisp; rw [hl2, htag11] at hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Const hdisp; obtain ⟨_, _, hdisp⟩ := step_i32Eq hdisp
        obtain ⟨_, _, hdisp⟩ := step_ifElse_false_empty (by decide) hdisp
        obtain ⟨_, _, hdisp⟩ := step_localGet hdisp; rw [hl2, htag11] at hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Const hdisp; obtain ⟨_, _, hdisp⟩ := step_i32Eq hdisp
        obtain ⟨_, _, hdisp⟩ := step_ifElse_false_empty (by decide) hdisp
        obtain ⟨_, _, hdisp⟩ := step_localGet hdisp; rw [hl2, htag11] at hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Const hdisp; obtain ⟨_, _, hdisp⟩ := step_i32Eq hdisp
        obtain ⟨_, _, hdisp⟩ := step_ifElse_false_empty (by decide) hdisp
        obtain ⟨_, _, hdisp⟩ := step_localGet hdisp; rw [hl2, htag11] at hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Const hdisp; obtain ⟨_, _, hdisp⟩ := step_i32Eq hdisp
        obtain ⟨_, _, _, _, _, _, hth, hrest11⟩ := step_ifElse_true (by decide) hdisp
        unfold inferTypeMdataBranch at hth
        obtain ⟨_, _, hth⟩ := step_localGet hth; rw [hl4] at hth
        have henv244 : envM 244 = some { numParams := 1, numResults := 1, rawBytes := rawBody_infer_type } :=
          hsub 244 _ rfl
        obtain ⟨_, _, argsM, _, resStM, _, _, _, _, hpM, _, hcM, htM, hth⟩ :=
          step_call henv244 hdec hth
        simp only [popArgs] at hpM
        obtain ⟨hargsM, hcsM⟩ := Prod.mk.inj (Option.some.inj hpM)
        rw [← hargsM] at hcM; rw [← hcsM] at hth
        obtain ⟨rM, rfl⟩ := takeResults_one_eq_some htM
        obtain ⟨_, _, hth⟩ := step_localSet hth
        by_cases hrM : rM = 0
        · subst hrM
          exact absurd (elim_infer_zero_return hth hrest11 hblkCont htake hty) id
        · have hsM := AP.expr_node_spec e (by rw [hAPeV]; exact heV)
          rw [hAPeD, hden] at hsM
          obtain ⟨_, hInnV, hInnD⟩ := hsM
          have hInnD' : AP.denoteExpr (mP.read32 (exprAddr e + 4)) = inner := by rw [hAPeD]; exact hInnD
          simp only [List.nil_append] at hcM
          obtain ⟨hg6, hg10, hg41, AM, hMonoM, hInvM, hrMV, hTypInn⟩ :=
            ih AP hInvP hInnV hcM htM hrM (mdata_inferReady heReady) heF3 hInnD'
          have hTypM : Spec.HasType env [] (AP.denoteExpr e) (AM.denoteExpr rM) := by
            rw [hAPeD, hden]
            exact Spec.HasType.mdata (by rw [hInnD'] at hTypInn; exact hTypInn)
          obtain ⟨hg6', hg10', hg41', AE, hMonoE, hInvE, htyVE, hTypE⟩ :=
            finish_infer_branch_epilogue hsub hMonoM hInvM hl0 hl1
              (by rw [hAPeV]; exact heV) hrMV hTypM hg6 hg10 hg41 hrM hth hrest11 hblkCont htake
          rw [hAPeD] at hTypE
          exact ⟨hg6', hg10', hg41', AE, ArenaMono.trans hMonoP hMonoE, hInvE, htyVE, hTypE⟩
      · cases h1
      · cases h1

end Proofs.VerticalF3
