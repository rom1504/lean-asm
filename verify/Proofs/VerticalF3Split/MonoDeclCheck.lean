import Proofs.VerticalF3Split.MonoSortDefEq

/-!
  `Proofs.VerticalF3Split.MonoDeclCheck` — Wave 25 Monotone-Arena Declaration Checking
  (`$chk_check_type`, `$chk_verify_decl_pair`) under `SubEnv verticalEnvCore envM` + `F3MonoContractsFor`.
-/

namespace Proofs.VerticalF3

open Wasm Kernel Spec Generated.Vertical
open Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf Proofs.VerticalMid
open VerticalSoundness Proofs.VerticalF2 VerticalSoundnessF2 VerticalSoundnessF3
open Proofs.InferAppBinder (ArenaMono)

-- =============================================================================
-- Monotone `$chk_check_type` (246) & `$chk_verify_decl_pair` (247)
-- =============================================================================

/-- Monotone `$chk_check_type(valE, typeE)` soundness. -/
theorem eval_chk_check_type_mono
    {envM : ModuleEnv} (hsub : SubEnv verticalEnvCore envM)
    {env : VEnv} {m0 : ByteMem} {g0 : Nat → UInt32}
    (hc : F3MonoContractsFor envM env (DeclMonoInv m0 g0))
    {f : Nat} {m : ByteMem} {g : Nat → UInt32}
    (A : ArenaValid m g env []) (hInv : DeclMonoInv m0 g0 A)
    {valE typeE res : UInt32} {rest : List Instr} {cc : Control} {st' : ByteState}
    (_hdec : Decode.decodeBody rawBody_chk_check_type = some ⟨12, chkCheckTypePrefix ++ rest⟩)
    (hvV : A.exprValid valE) (hvF3 : IsMonoF3Expr (A.denoteExpr valE))
    (hvReady : InferReady g (A.denoteExpr valE))
    (htV : A.exprValid typeE)
    (htSort : ∃ u : VLevel, Spec.HasType env [] (A.denoteExpr typeE) (.sort u))
    (hnotPair : (A.denoteExpr valE).tag ≠ 5 ∨ (A.denoteExpr typeE).tag ≠ 6)
    (hev : byteEvalInstrs envM f (chkCheckTypePrefix ++ rest)
      { locals := initLocals [valE, typeE], globals := g, mem := m, stack := [] } = .ok cc st')
    (hresNe0 : res ≠ 0) (htake : takeResults 1 st'.stack = some [res]) :
    st'.globals 6 = g 6 ∧ st'.globals 10 = g 10 ∧ st'.globals 41 = g 41 ∧
    (∃ A' : ArenaValid st'.mem st'.globals env [], ArenaMono A A' ∧ DeclMonoInv m0 g0 A') ∧
    Spec.HasType env [] (A.denoteExpr valE) (A.denoteExpr typeE) := by
  unfold chkCheckTypePrefix at hev; simp only [List.cons_append] at hev
  have hl0 : initLocals [valE, typeE] 0 = valE := rfl
  have hl1 : initLocals [valE, typeE] 1 = typeE := rfl
  have henv238 : envM 238 = some { numParams := 2, numResults := 1, rawBytes := rawBody_chk_count_lam_forall } := hsub 238 _ rfl
  have h206 : envM 206 = verticalEnv 206 := hsub 206 _ rfl
  obtain ⟨_, _, hev⟩ := step_localGet hev; rw [hl0] at hev
  obtain ⟨_, _, hev⟩ := step_localGet hev; rw [hl1] at hev
  obtain ⟨_, _, args1, _, _, _, _, _, _, hp1, _, hc1, ht1, hev⟩ :=
    step_call henv238 decode_chk_count_lam_forall hev
  simp only [popArgs] at hp1
  obtain ⟨hargs1, hcs1⟩ := Prod.mk.inj (Option.some.inj hp1)
  rw [← hargs1] at hc1; rw [← hcs1] at hev
  simp only [List.nil_append, List.cons_append] at hc1
  obtain ⟨_, hstk1, hg1, hm1⟩ := eval_chk_count_lam_forall_zero h206 A hvV htV hnotPair hc1
  rw [hstk1] at ht1; simp only [takeResults] at ht1; cases ht1
  rw [hg1, hm1] at hev; dsimp only at hev
  obtain ⟨_, _, hev⟩ := step_localSet hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  simp only [setAt, beq_self_eq_true, ↓reduceIte] at hev
  obtain ⟨_, _, hev⟩ := step_i32Eqz hev
  obtain ⟨_, _, _, _, _, _, hth, hrest⟩ := step_ifElse_true (by decide) hev
  obtain ⟨_, _, hth⟩ := step_localGet hth
  simp only [setAt, beq_iff_eq, show (0 : Nat) ≠ 7 by decide, ↓reduceIte] at hth; rw [hl0] at hth
  obtain ⟨litNatB, litStrB, projB, hdecInf⟩ := decode_infer_type_f3
  have henv244 : envM 244 = some { numParams := 1, numResults := 1, rawBytes := rawBody_infer_type } := hsub 244 _ rfl
  obtain ⟨_, _, _, _, resI, _, _, _, _, hpI, _, hcI, htI, hth⟩ := step_call henv244 hdecInf hth
  simp only [popArgs] at hpI; cases hpI; simp only [List.nil_append] at hcI
  obtain ⟨ty0, rfl⟩ := takeResults_one_eq_some htI
  obtain ⟨_, _, hth⟩ := step_localSet hth
  obtain ⟨_, _, hth⟩ := step_localGet hth
  simp only [setAt, beq_self_eq_true, ↓reduceIte] at hth
  obtain ⟨_, _, hth⟩ := step_i32Eqz hth
  by_cases hty0 : ty0 = 0
  · subst hty0
    obtain ⟨_, _, _, _, _, _, hthZ, hrestZ⟩ := step_ifElse_true (by decide) hth
    obtain ⟨_, _, hthZ⟩ := step_i32Const hthZ; obtain ⟨rfl, rfl⟩ := step_ret hthZ
    rcases hrestZ with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
    · cases h1
    · cases h1
    · cases h1
    · rcases hrest with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
      · cases h1
      · cases h1
      · cases h1
      · have h0r : (0 : UInt32) = res := by simpa [takeResults] using htake
        exact absurd h0r.symm hresNe0
  · have hty0F : (boolToU32 (ty0 == 0) != 0) = false := by rw [beq_false_of_ne hty0]; decide
    obtain ⟨_, _, hth⟩ := step_ifElse_false_empty hty0F hth
    obtain ⟨hg6I, hg10I, hg41I, AI, hMonoI, hInvI, htyV, hTyp⟩ :=
      eval_infer_type_f3_mono hsub hc hdecInf A hInv hvV hvF3 hvReady hcI htI hty0
    obtain ⟨_, _, hth⟩ := step_localGet hth
    simp only [setAt, beq_self_eq_true, ↓reduceIte] at hth
    obtain ⟨_, _, hth⟩ := step_localGet hth
    simp only [setAt, beq_iff_eq, show (1 : Nat) ≠ 13 by decide, show (1 : Nat) ≠ 7 by decide, ↓reduceIte] at hth
    rw [hl1] at hth
    have henv237 : envM 237 = some { numParams := 2, numResults := 1, rawBytes := rawBody_chk_require_def_eq_types } :=
      hsub 237 _ rfl
    obtain ⟨_, _, argsD, _, resStD, _, _, _, _, hpD, _, hcD, htD, hth⟩ :=
      step_call henv237 decode_chk_require_def_eq_types hth
    simp only [popArgs] at hpD
    obtain ⟨hargsD, hcsD⟩ := Prod.mk.inj (Option.some.inj hpD)
    rw [← hargsD] at hcD; rw [← hcsD] at hth
    obtain ⟨rD, rfl⟩ := takeResults_one_eq_some htD
    obtain ⟨rfl, rfl⟩ := step_ret hth
    rcases hrest with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
    · cases h1
    · cases h1
    · cases h1
    · have hrEq : rD = res := by simpa [takeResults] using htake
      subst hrEq; simp only [List.nil_append, List.cons_append] at hcD
      obtain ⟨htVI, htDI⟩ := hMonoI.1 typeE htV
      obtain ⟨hg6D, hg10D, hg41D, ⟨AD, hMonoD, hInvD⟩, hDeq⟩ :=
        eval_chk_require_def_eq_types_mono hsub hc.defEqCached AI hInvI htyV htVI hcD hresNe0 htD
      rw [htDI] at hDeq
      obtain ⟨u, hSort⟩ := htSort
      exact ⟨hg6D.trans hg6I, hg10D.trans hg10I, hg41D.trans hg41I,
             ⟨AD, ArenaMono.trans hMonoI hMonoD, hInvD⟩, Spec.HasType.conv hTyp hDeq hSort⟩

/-- Monotone `$chk_verify_decl_pair(valE, typeE, reqProp)` soundness. -/
theorem chk_verify_decl_pair_mono_sound
    {envM : ModuleEnv} (hsub : SubEnv verticalEnvCore envM)
    {env : VEnv} {m0 : ByteMem} {g0 : Nat → UInt32}
    (hc : F3MonoContractsFor envM env (DeclMonoInv m0 g0))
    {f : Nat} {m : ByteMem} {g : Nat → UInt32}
    (A : ArenaValid m g env []) (hInv : DeclMonoInv m0 g0 A)
    {valE typeE reqProp res : UInt32} {rest : List Instr} {cc : Control} {st' : ByteState}
    (_hdec : Decode.decodeBody rawBody_chk_verify_decl_pair = some ⟨12, chkVerifyDeclPairPrefix ++ rest⟩)
    (htV : A.exprValid typeE) (htF3 : IsMonoF3Expr (A.denoteExpr typeE))
    (htReady : InferReady g (A.denoteExpr typeE))
    (hvV : A.exprValid valE) (hvF3 : IsMonoF3Expr (A.denoteExpr valE))
    (hvReady : InferReady g (A.denoteExpr valE))
    (hnotPair : (A.denoteExpr valE).tag ≠ 5 ∨ (A.denoteExpr typeE).tag ≠ 6)
    (hev : byteEvalInstrs envM f (chkVerifyDeclPairPrefix ++ rest)
      { locals := initLocals [valE, typeE, reqProp], globals := g, mem := m, stack := [] } = .ok cc st')
    (hresNe0 : res ≠ 0) (htake : takeResults 1 st'.stack = some [res]) :
    st'.globals 6 = g 6 ∧ st'.globals 10 = g 10 ∧ st'.globals 41 = g 41 ∧
    (∃ A' : ArenaValid st'.mem st'.globals env [], ArenaMono A A' ∧ DeclMonoInv m0 g0 A') ∧
    (∃ u : VLevel, Spec.HasType env [] (A.denoteExpr typeE) (.sort u) ∧ (reqProp = 1 → u = .zero)) ∧
    Spec.HasType env [] (A.denoteExpr valE) (A.denoteExpr typeE) := by
  unfold chkVerifyDeclPairPrefix at hev; simp only [List.cons_append] at hev
  have hl0 : initLocals [valE, typeE, reqProp] 0 = valE := rfl
  have hl1 : initLocals [valE, typeE, reqProp] 1 = typeE := rfl
  have hl2 : initLocals [valE, typeE, reqProp] 2 = reqProp := rfl
  have henv238 : envM 238 = some { numParams := 2, numResults := 1, rawBytes := rawBody_chk_count_lam_forall } := hsub 238 _ rfl
  have h206 : envM 206 = verticalEnv 206 := hsub 206 _ rfl
  obtain ⟨_, _, hev⟩ := step_localGet hev; rw [hl0] at hev
  obtain ⟨_, _, hev⟩ := step_localGet hev; rw [hl1] at hev
  obtain ⟨_, _, args1, _, _, _, _, _, _, hp1, _, hc1, ht1, hev⟩ :=
    step_call henv238 decode_chk_count_lam_forall hev
  simp only [popArgs] at hp1
  obtain ⟨hargs1, hcs1⟩ := Prod.mk.inj (Option.some.inj hp1)
  rw [← hargs1] at hc1; rw [← hcs1] at hev
  simp only [List.nil_append, List.cons_append] at hc1
  obtain ⟨_, hstk1, hg1, hm1⟩ := eval_chk_count_lam_forall_zero h206 A hvV htV hnotPair hc1
  rw [hstk1] at ht1; simp only [takeResults] at ht1; cases ht1
  rw [hg1, hm1] at hev; dsimp only at hev
  obtain ⟨_, _, hev⟩ := step_localSet hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  simp only [setAt, beq_self_eq_true, ↓reduceIte] at hev
  obtain ⟨_, _, hev⟩ := step_i32Eqz hev
  obtain ⟨_, _, _, _, _, _, hth, hrest⟩ := step_ifElse_true (by decide) hev
  obtain ⟨_, _, hth⟩ := step_localGet hth
  simp only [setAt, beq_iff_eq, show (1 : Nat) ≠ 8 by decide, ↓reduceIte] at hth; rw [hl1] at hth
  have henv235 : envM 235 = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_infer_sort } := hsub 235 _ rfl
  obtain ⟨_, _, _, _, resS, _, _, _, _, hpS, _, hcS, htS, hth⟩ := step_call henv235 decode_chk_infer_sort hth
  simp only [popArgs] at hpS; cases hpS; simp only [List.nil_append] at hcS
  obtain ⟨lvl, rfl⟩ := takeResults_one_eq_some htS
  obtain ⟨_, _, hth⟩ := step_localSet hth
  obtain ⟨_, _, hth⟩ := step_localGet hth
  simp only [setAt, beq_self_eq_true, ↓reduceIte] at hth
  obtain ⟨_, _, hth⟩ := step_i32Const hth
  obtain ⟨_, _, hth⟩ := step_i32LtS hth
  by_cases hneg : toInt32 lvl < 0
  · have hltT : (boolToU32 (decide (toInt32 lvl < toInt32 (0 : UInt32))) != 0) = true := by
      have hz : toInt32 (0 : UInt32) = 0 := rfl; simp [hz, hneg, boolToU32]
    obtain ⟨_, _, _, _, _, _, hthZ, hrestZ⟩ := step_ifElse_true hltT hth
    obtain ⟨_, _, hthZ⟩ := step_i32Const hthZ; obtain ⟨rfl, rfl⟩ := step_ret hthZ
    rcases hrestZ with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
    · cases h1
    · cases h1
    · cases h1
    · rcases hrest with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
      · cases h1
      · cases h1
      · cases h1
      · have h0r : (0 : UInt32) = res := by simpa [takeResults] using htake
        exact absurd h0r.symm hresNe0
  · have hnonneg : 0 ≤ toInt32 lvl := by omega
    have hltF : (boolToU32 (decide (toInt32 lvl < toInt32 (0 : UInt32))) != 0) = false := by
      have hz : toInt32 (0 : UInt32) = 0 := rfl; simp [hz, hneg, boolToU32]
    obtain ⟨_, _, hth⟩ := step_ifElse_false_empty hltF hth
    obtain ⟨hg6S, hg10S, hg41S, AS, hMonoS, hInvS, hlvlV, hTySort⟩ :=
      chk_infer_sort_mono_sound hsub hc A hInv htV htF3 htReady hcS htS hnonneg
    obtain ⟨_, _, hth⟩ := step_localGet hth
    simp only [setAt, beq_iff_eq, show (2 : Nat) ≠ 13 by decide, show (2 : Nat) ≠ 8 by decide, ↓reduceIte] at hth
    rw [hl2] at hth
    obtain ⟨_, _, hth⟩ := step_localGet hth
    simp only [setAt, beq_self_eq_true, ↓reduceIte] at hth
    have henv32 : envM 32 = some { numParams := 1, numResults := 1, rawBytes := rawBody_level_is_zero } := hsub 32 _ rfl
    have henv4 : envM 4 = some { numParams := 3, numResults := 0, rawBytes := rawBody_set_error } := hsub 4 _ rfl
    have hdecZ : Decode.decodeBody rawBody_level_is_zero = some ⟨0, [.localGet 0, .i32Eqz]⟩ := rfl
    obtain ⟨_, _, _, _, _, _, _, _, _, hpZ, _, hcZ, htZ, hth⟩ := step_call henv32 hdecZ hth
    simp only [popArgs] at hpZ; cases hpZ; simp only [List.nil_append] at hcZ
    obtain ⟨_, _, hcZ⟩ := step_localGet hcZ; obtain ⟨_, _, hcZ⟩ := step_i32Eqz hcZ
    obtain ⟨_, rfl⟩ := step_nil hcZ
    have hzl0 : initLocals [lvl] 0 = lvl := rfl
    rw [hzl0] at htZ; simp only [takeResults] at htZ; cases htZ
    obtain ⟨_, _, hth⟩ := step_i32Eqz hth; obtain ⟨_, _, hth⟩ := step_i32And hth
    have hpropOk : reqProp = 1 → lvl = 0 := by
      intro hreq; refine Decidable.byContradiction fun hne0 => ?_
      have hcondT : ((reqProp &&& boolToU32 (boolToU32 (lvl == 0) == 0)) != 0) = true := by
        rw [hreq, beq_false_of_ne hne0]; decide
      obtain ⟨_, _, _, _, _, _, hthE, hrestE⟩ := step_ifElse_true hcondT hth
      obtain ⟨_, _, hthE⟩ := step_i32Const hthE; obtain ⟨_, _, hthE⟩ := step_localGet hthE
      obtain ⟨_, _, hthE⟩ := step_localGet hthE
      obtain ⟨_, _, _, _, _, _, _, _, _, hpE, _, _, htE, hthE⟩ := step_call henv4 decode_set_error hthE
      simp only [popArgs] at hpE; obtain ⟨_, hcsE⟩ := Prod.mk.inj (Option.some.inj hpE)
      rw [← hcsE] at hthE; simp only [takeResults] at htE; cases htE
      obtain ⟨_, _, hthE⟩ := step_i32Const hthE; obtain ⟨rfl, rfl⟩ := step_ret hthE
      rcases hrestE with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
      · cases h1
      · cases h1
      · cases h1
      · rcases hrest with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
        · cases h1
        · cases h1
        · cases h1
        · have h0r : (0 : UInt32) = res := by simpa [takeResults] using htake
          exact absurd h0r.symm hresNe0
    by_cases hcondB : ((reqProp &&& boolToU32 (boolToU32 (lvl == 0) == 0)) != 0) = true
    · obtain ⟨_, _, _, _, _, _, hthE, hrestE⟩ := step_ifElse_true hcondB hth
      obtain ⟨_, _, hthE⟩ := step_i32Const hthE; obtain ⟨_, _, hthE⟩ := step_localGet hthE
      obtain ⟨_, _, hthE⟩ := step_localGet hthE
      obtain ⟨_, _, _, _, _, _, _, _, _, hpE, _, _, htE, hthE⟩ := step_call henv4 decode_set_error hthE
      simp only [popArgs] at hpE; obtain ⟨_, hcsE⟩ := Prod.mk.inj (Option.some.inj hpE)
      rw [← hcsE] at hthE; simp only [takeResults] at htE; cases htE
      obtain ⟨_, _, hthE⟩ := step_i32Const hthE; obtain ⟨rfl, rfl⟩ := step_ret hthE
      rcases hrestE with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
      · cases h1
      · cases h1
      · cases h1
      · rcases hrest with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
        · cases h1
        · cases h1
        · cases h1
        · have h0r : (0 : UInt32) = res := by simpa [takeResults] using htake
          exact absurd h0r.symm hresNe0
    · have hcondF : ((reqProp &&& boolToU32 (boolToU32 (lvl == 0) == 0)) != 0) = false := by
        cases h0 : ((reqProp &&& boolToU32 (boolToU32 (lvl == 0) == 0)) != 0)
        · rfl
        · exact absurd h0 hcondB
      obtain ⟨_, _, hth⟩ := step_ifElse_false_empty hcondF hth
      obtain ⟨_, _, hth⟩ := step_localGet hth
      simp only [setAt, beq_iff_eq, show (0 : Nat) ≠ 13 by decide, show (0 : Nat) ≠ 8 by decide, ↓reduceIte] at hth
      rw [hl0] at hth
      obtain ⟨_, _, hth⟩ := step_localGet hth
      simp only [setAt, beq_iff_eq, show (1 : Nat) ≠ 13 by decide, show (1 : Nat) ≠ 8 by decide, ↓reduceIte] at hth
      rw [hl1] at hth
      obtain ⟨restC, hdecC⟩ := decode_chk_check_type_prefix
      have henv246 : envM 246 = some { numParams := 2, numResults := 1, rawBytes := rawBody_chk_check_type } := hsub 246 _ rfl
      obtain ⟨_, _, argsC, _, resStC, _, _, _, _, hpC, _, hcC, htC, hth⟩ := step_call henv246 hdecC hth
      simp only [popArgs] at hpC
      obtain ⟨hargsC, hcsC⟩ := Prod.mk.inj (Option.some.inj hpC)
      rw [← hargsC] at hcC; rw [← hcsC] at hth
      obtain ⟨rC, rfl⟩ := takeResults_one_eq_some htC
      obtain ⟨rfl, rfl⟩ := step_ret hth
      rcases hrest with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
      · cases h1
      · cases h1
      · cases h1
      · have hrEq : rC = res := by simpa [takeResults] using htake
        subst hrEq; simp only [List.nil_append, List.cons_append] at hcC
        obtain ⟨hvVS, hvDS⟩ := hMonoS.1 valE hvV
        obtain ⟨htVS, htDS⟩ := hMonoS.1 typeE htV
        obtain ⟨hg6C, hg10C, hg41C, ⟨AC, hMonoC, hInvC⟩, hValTyp⟩ :=
          eval_chk_check_type_mono hsub hc AS hInvS hdecC hvVS (by rw [hvDS]; exact hvF3)
            (by rw [hvDS]; exact InferReady.of_globals_eq hg6S hg10S hg41S hvReady)
            htVS ⟨AS.denoteLevel lvl, by rw [htDS]; exact hTySort⟩
            (by rw [hvDS, htDS]; exact hnotPair) hcC hresNe0 htC
        rw [hvDS, htDS] at hValTyp
        have hPropSort : reqProp = 1 → AS.denoteLevel lvl = .zero := fun hreq => by
          rw [hpropOk hreq]; exact AS.lvl_zero_eq
        exact ⟨hg6C.trans hg6S, hg10C.trans hg10S, hg41C.trans hg41S,
               ⟨AC, ArenaMono.trans hMonoS hMonoC, hInvC⟩,
               ⟨AS.denoteLevel lvl, hTySort, hPropSort⟩, hValTyp⟩

end Proofs.VerticalF3
