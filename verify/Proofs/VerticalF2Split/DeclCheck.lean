import Proofs.VerticalF2Split.EnsureSort
import Proofs.VerticalF2Split.InferTypeExt

namespace VerticalSoundnessF2

open Wasm Kernel Spec Generated.Vertical Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf Proofs.VerticalMid VerticalSoundness Proofs.VerticalF2
open Proofs.DeclAlloc (WhnfFastPath)

-- =============================================================================
-- 7. `$chk_infer_sort` (244), `$chk_check_type` (255), & `$chk_verify_decl_pair` (256)
-- =============================================================================

/--
  Real Wasm32 `$chk_infer_sort(e)` (func 244) soundness:
  Calls `$infer_type(e)` -> `$ensure_sort(ty)` ⇒ `Spec.HasType env lctx (denoteExpr e) (.sort (denoteLevel lvl))`!
-/
theorem chk_infer_sort_f2_sound
    {envM : ModuleEnv} (hext : ExtendsVerticalEnv envM) (hwhnf : WhnfEvalContract envM)
    {f : Nat} {m : ByteMem} {g : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx)
    {e lvl : UInt32} {c : Control} {st' : ByteState}
    (heV : A.exprValid e) (heF1 : FragmentF1 A e)
    (htagLe3 : (A.denoteExpr e).tag = 1 ∨ (A.denoteExpr e).tag = 2 ∨ (A.denoteExpr e).tag = 3)
    (heTyWhnf : ∀ ty, Spec.HasType env lctx (A.denoteExpr e) (A.denoteExpr ty) →
      A.exprValid ty → WhnfFastPath (A.denoteExpr ty))
    (h : byteEvalInstrs envM f chkInferSortInstrs
          { locals := initLocals [e], globals := g, mem := m, stack := [] } = .ok c st')
    (htake : takeResults 1 st'.stack = some [lvl])
    (hnonNeg : ¬(toInt32 lvl < 0)) :
    st'.globals = g ∧
    memAgreeOn m st'.mem 0x2C 0x35000000 ∧
    memAgreeOn m st'.mem 0x35201800 0x35202000 ∧
    (∃ A' : ArenaValid st'.mem st'.globals env lctx,
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr ∧
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel) ∧
    A.lvlValid lvl ∧
    Spec.HasType env lctx (A.denoteExpr e) (.sort (A.denoteLevel lvl)) := by
  unfold chkInferSortInstrs at h
  have hl0 : initLocals [e] 0 = e := rfl
  have henv253 : envM 244 = some { numParams := 1, numResults := 1, rawBytes := rawBody_infer_type } := by
    rw [hext 244 (by decide) (by decide)]; rfl
  have henv235 : envM 226 = some { numParams := 1, numResults := 1, rawBytes := rawBody_ensure_sort } := by
    rw [hext 226 (by decide) (by decide)]; rfl
  obtain ⟨_, _, h⟩ := step_localGet h; rw [hl0] at h
  obtain ⟨appB, lamB, piB, letB, litNatB, litStrB, projB, hdecInf⟩ := decode_infer_type
  obtain ⟨_, _, _, _, resI, _, _, _, _, hpI, _, hcI, htI, h⟩ := step_call henv253 hdecInf h
  simp only [popArgs] at hpI; cases hpI
  simp only [List.nil_append] at hcI
  obtain ⟨ty0, rfl⟩ := takeResults_one_eq_some htI
  obtain ⟨_, _, h⟩ := step_localSet h
  obtain ⟨_, _, h⟩ := step_localGet h
  simp only [setAt, beq_self_eq_true, ↓reduceIte] at h
  obtain ⟨_, _, h⟩ := step_i32Eqz h
  by_cases hty0 : ty0 = 0
  · subst hty0
    obtain ⟨_, _, _, _, _, _, hth, hrest⟩ := step_ifElse_true (by decide) h
    obtain ⟨_, _, hth⟩ := step_i32Const hth
    obtain ⟨rfl, rfl⟩ := step_ret hth
    rcases hrest with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
    · cases h1
    · cases h1
    · cases h1
    · simp only [takeResults] at htake
      have hlvl : lvl = 4294967295 := (List.cons.inj (Option.some.inj htake)).1.symm
      subst hlvl; exact absurd (by decide) hnonNeg
  · obtain ⟨hgI, hmagI, hmagI2, ⟨AI, hAIeV, hAIeD, hAIlV, hAIlD⟩, htyV, hTyp⟩ :=
      eval_infer_type_f1_ext hext hdecInf A heV heF1 htagLe3 hcI htI hty0
    have htyF : (boolToU32 (ty0 == 0) != 0) = false := by rw [beq_false_of_ne hty0]; decide
    obtain ⟨_, _, h⟩ := step_ifElse_false_empty htyF h
    obtain ⟨_, _, h⟩ := step_localGet h
    simp only [setAt, beq_self_eq_true, ↓reduceIte] at h
    obtain ⟨_, _, _, _, resS, _, _, _, _, hpS, _, hcS, htS, h⟩ := step_call henv235 decode_ensure_sort h
    simp only [popArgs] at hpS; cases hpS
    simp only [List.nil_append] at hcS
    obtain ⟨lvlS, rfl⟩ := takeResults_one_eq_some htS
    obtain ⟨_, rfl⟩ := step_nil h
    have hlvlEq : lvlS = lvl := by simpa [takeResults] using htake
    subst hlvlEq
    have htyV' : AI.exprValid ty0 := by rw [hAIeV]; exact htyV
    have htyFast : WhnfFastPath (AI.denoteExpr ty0) := by rw [hAIeD]; exact heTyWhnf ty0 hTyp htyV
    rw [hgI] at hcS
    obtain ⟨hgS, hmagS, hmagS2, ⟨AS, hASeV, hASeD, hASlV, hASlD⟩, hlvlV, hDefEq⟩ :=
      ensure_sort_f2_sound hext hwhnf AI htyV' htyFast hcS htS hnonNeg
    rw [hAIlV] at hlvlV
    rw [hAIeD, hAIlD] at hDefEq
    exact ⟨hgS, memAgreeOn_trans hmagI hmagS, memAgreeOn_trans hmagI2 hmagS2,
      ⟨AS, hASeV.trans hAIeV, hASeD.trans hAIeD, hASlV.trans hAIlV, hASlD.trans hAIlD⟩, hlvlV,
      Spec.HasType.conv hTyp hDefEq (Spec.HasType.sort (A.denoteLevel lvlS))⟩

/--
  Real Wasm32 `$chk_check_type(val, expTy)` (func 255) in `envM` (lifted version of `chk_check_type_f2_sound`).
-/
theorem chk_check_type_f2_sound_ext
    {envM : ModuleEnv} (hext : ExtendsVerticalEnv envM)
    {rest : List Instr}
    (hdec : Decode.decodeBody rawBody_chk_check_type = some ⟨12, chkCheckTypePrefix ++ rest⟩)
    {f : Nat} {m : ByteMem} {g : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx)
    {val expTy : UInt32} {c : Control} {st' : ByteState}
    (hvV : A.exprValid val) (hvF1 : FragmentF1 A val)
    (htagLe3 : (A.denoteExpr val).tag = 1 ∨ (A.denoteExpr val).tag = 2 ∨ (A.denoteExpr val).tag = 3)
    (htV : A.exprValid expTy)
    (hnotPair : (A.denoteExpr val).tag ≠ 5 ∨ (A.denoteExpr expTy).tag ≠ 6)
    (hinferEq : ∀ ty', Spec.HasType env lctx (A.denoteExpr val) (A.denoteExpr ty') →
      A.exprValid ty' → ty' = expTy)
    (h : byteEvalInstrs envM f (chkCheckTypePrefix ++ rest)
          { locals := initLocals [val, expTy], globals := g, mem := m, stack := [] } = .ok c st')
    {res : UInt32} (hresNe0 : res ≠ 0)
    (htake : takeResults 1 st'.stack = some [res]) :
    st'.globals = g ∧
    memAgreeOn m st'.mem 0x2C 0x35000000 ∧
    (∃ A' : ArenaValid st'.mem st'.globals env lctx,
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr ∧
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel) ∧
    Spec.HasType env lctx (A.denoteExpr val) (A.denoteExpr expTy) := by
  have henv247 : envM 238 = some { numParams := 2, numResults := 1, rawBytes := rawBody_chk_count_lam_forall } := by
    rw [hext 238 (by decide) (by decide)]; rfl
  have henv253 : envM 244 = some { numParams := 1, numResults := 1, rawBytes := rawBody_infer_type } := by
    rw [hext 244 (by decide) (by decide)]; rfl
  have henv246 : envM 237 = some { numParams := 2, numResults := 1, rawBytes := rawBody_chk_require_def_eq_types } := by
    rw [hext 237 (by decide) (by decide)]; rfl
  unfold chkCheckTypePrefix at h
  simp only [List.cons_append, List.nil_append] at h
  have hl0 : initLocals [val, expTy] 0 = val := rfl
  have hl1 : initLocals [val, expTy] 1 = expTy := rfl
  obtain ⟨_, _, h⟩ := step_localGet h; rw [hl0] at h
  obtain ⟨_, _, h⟩ := step_localGet h; rw [hl1] at h
  obtain ⟨_, _, args1, _, resSt1, ret1, _, _, _, hp1, _, hc1, ht1, h⟩ :=
    step_call henv247 decode_chk_count_lam_forall h
  simp only [popArgs] at hp1
  obtain ⟨hargs1, hcs1⟩ := Prod.mk.inj (Option.some.inj hp1)
  rw [← hargs1] at hc1; rw [← hcs1] at h
  simp only [List.nil_append, List.cons_append] at hc1
  obtain ⟨_, hstk1, hg1, hm1⟩ := eval_chk_count_lam_forall_zero (hext 206 (by decide) (by decide)) A hvV htV hnotPair hc1
  rw [hstk1] at ht1; simp only [takeResults] at ht1; cases ht1
  rw [hg1, hm1] at h; dsimp only at h
  obtain ⟨_, _, h⟩ := step_localSet h
  obtain ⟨_, _, h⟩ := step_localGet h
  simp only [setAt, beq_self_eq_true, ↓reduceIte] at h
  obtain ⟨_, _, h⟩ := step_i32Eqz h
  obtain ⟨_, _, _, _, _, _, hth, hrest⟩ := step_ifElse_true (by decide) h
  obtain ⟨_, _, hth⟩ := step_localGet hth
  simp only [setAt, beq_iff_eq, show (0 : Nat) ≠ 7 by decide, ↓reduceIte] at hth; rw [hl0] at hth
  obtain ⟨appB, lamB, piB, letB, litNatB, litStrB, projB, hdecInf⟩ := decode_infer_type
  obtain ⟨_, _, _, _, resStI, _, _, _, _, hpI, _, hcI, htI, hth⟩ := step_call henv253 hdecInf hth
  simp only [popArgs] at hpI; cases hpI
  simp only [List.nil_append] at hcI
  obtain ⟨ty0, rfl⟩ := takeResults_one_eq_some htI
  obtain ⟨_, _, hth⟩ := step_localSet hth
  obtain ⟨_, _, hth⟩ := step_localGet hth
  simp only [setAt, beq_self_eq_true, ↓reduceIte] at hth
  obtain ⟨_, _, hth⟩ := step_i32Eqz hth
  by_cases hty0 : ty0 = 0
  · subst hty0
    obtain ⟨_, _, _, _, _, _, hthZ, hrestZ⟩ := step_ifElse_true (by decide) hth
    obtain ⟨_, _, hthZ⟩ := step_i32Const hthZ
    obtain ⟨rfl, rfl⟩ := step_ret hthZ
    rcases hrestZ with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
    · cases h1
    · cases h1
    · cases h1
    · rcases hrest with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
      · cases h1
      · cases h1
      · cases h1
      · simp only [takeResults] at htake
        have h0r : (0 : UInt32) = res := (List.cons.inj (Option.some.inj htake)).1
        exact absurd h0r.symm hresNe0
  · obtain ⟨hgI, hmagI, _, ⟨AI, hAIeV, hAIeD, hAIlV, hAIlD⟩, htyV, hTyp⟩ :=
      eval_infer_type_f1_ext hext hdecInf A hvV hvF1 htagLe3 hcI htI hty0
    have htyEq : ty0 = expTy := hinferEq ty0 hTyp htyV
    have hty0F : (boolToU32 (ty0 == 0) != 0) = false := by rw [beq_false_of_ne hty0]; decide
    obtain ⟨_, _, hth⟩ := step_ifElse_false_empty hty0F hth
    obtain ⟨_, _, hth⟩ := step_localGet hth
    simp only [setAt, beq_self_eq_true, ↓reduceIte] at hth
    obtain ⟨_, _, hth⟩ := step_localGet hth
    simp only [setAt, beq_iff_eq, show (1 : Nat) ≠ 13 by decide, show (1 : Nat) ≠ 7 by decide, ↓reduceIte] at hth
    rw [hl1, htyEq] at hth
    obtain ⟨_, _, argsD, _, resStD, retD, _, _, _, hpD, _, hcD, htD, hth⟩ :=
      step_call henv246 decode_chk_require_def_eq_types hth
    simp only [popArgs] at hpD
    obtain ⟨hargsD, hcsD⟩ := Prod.mk.inj (Option.some.inj hpD)
    rw [← hargsD] at hcD; rw [← hcsD] at hth
    simp only [List.nil_append, List.cons_append] at hcD
    unfold chkRequireDefEqTypesInstrs at hcD
    obtain ⟨_, _, hcD⟩ := step_localGet hcD
    obtain ⟨_, _, hcD⟩ := step_localGet hcD
    obtain ⟨_, _, hcD⟩ := step_i32Ne hcD
    have hdl0 : initLocals [expTy, expTy] 0 = expTy := rfl
    have hdl1 : initLocals [expTy, expTy] 1 = expTy := rfl
    rw [hdl0, hdl1] at hcD
    obtain ⟨_, _, hcD⟩ := step_ifElse_false_empty (by simp [boolToU32]) hcD
    obtain ⟨_, _, hcD⟩ := step_i32Const hcD
    obtain ⟨_, rfl⟩ := step_nil hcD
    obtain ⟨rfl, rfl⟩ := step_ret hth
    rcases hrest with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
    · cases h1
    · cases h1
    · cases h1
    · dsimp only
      rw [htyEq] at hTyp
      rw [hgI]
      exact ⟨rfl, hmagI, ⟨AI, hAIeV, hAIeD, hAIlV, hAIlD⟩, hTyp⟩

/--
  Real Wasm32 `$chk_verify_decl_pair(val, ty, requireProp)` (func 256) soundness:
  Proves:
  1. `∃ u, Spec.HasType env [] (denoteExpr ty) (.sort u)`,
  2. `requireProp = 1 → Spec.HasType env [] (denoteExpr ty) (.sort .zero)`,
  3. `Spec.HasType env [] (denoteExpr val) (denoteExpr ty)`, AND
  4. `ArenaValid` + `memAgreeOn 0x2C 0x35000000` preserved!
-/
private theorem decode_level_is_zero_local :
    Decode.decodeBody rawBody_level_is_zero = some ⟨0, [.localGet 0, .i32Eqz]⟩ := rfl

theorem chk_verify_decl_pair_f2_sound
    {envM : ModuleEnv} (hext : ExtendsVerticalEnv envM) (hwhnf : WhnfEvalContract envM)
    {rest : List Instr}
    (hdec : Decode.decodeBody rawBody_chk_verify_decl_pair = some ⟨12, chkVerifyDeclPairPrefix ++ rest⟩)
    {f : Nat} {m : ByteMem} {g : Nat → UInt32} {env : VEnv}
    (A : ArenaValid m g env [])
    {val ty reqProp : UInt32} {c : Control} {st' : ByteState}
    (hvV : A.exprValid val) (hvF1 : FragmentF1 A val)
    (hvTag : (A.denoteExpr val).tag = 1 ∨ (A.denoteExpr val).tag = 2 ∨ (A.denoteExpr val).tag = 3)
    (htV : A.exprValid ty) (htF1 : FragmentF1 A ty)
    (htTag : (A.denoteExpr ty).tag = 1 ∨ (A.denoteExpr ty).tag = 2 ∨ (A.denoteExpr ty).tag = 3)
    (htTyWhnf : ∀ t, Spec.HasType env [] (A.denoteExpr ty) (A.denoteExpr t) →
      A.exprValid t → WhnfFastPath (A.denoteExpr t))
    (hinferEq : ∀ ty', Spec.HasType env [] (A.denoteExpr val) (A.denoteExpr ty') →
      A.exprValid ty' → ty' = ty)
    (h : byteEvalInstrs envM f (chkVerifyDeclPairPrefix ++ rest)
          { locals := initLocals [val, ty, reqProp], globals := g, mem := m, stack := [] } = .ok c st')
    {res : UInt32} (hresNe0 : res ≠ 0)
    (htake : takeResults 1 st'.stack = some [res]) :
    st'.globals = g ∧
    memAgreeOn m st'.mem 0x2C 0x35000000 ∧
    (∃ A' : ArenaValid st'.mem st'.globals env [],
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr ∧
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel) ∧
    (∃ u : VLevel, Spec.HasType env [] (A.denoteExpr ty) (.sort u)) ∧
    (reqProp = 1 → Spec.HasType env [] (A.denoteExpr ty) (.sort .zero)) ∧
    Spec.HasType env [] (A.denoteExpr val) (A.denoteExpr ty) := by
  have henv4 : envM 4 = some { numParams := 3, numResults := 0, rawBytes := rawBody_set_error } := by
    rw [hext 4 (by decide) (by decide)]; rfl
  have henv32 : envM 32 = some { numParams := 1, numResults := 1, rawBytes := rawBody_level_is_zero } := by
    rw [hext 32 (by decide) (by decide)]; rfl
  have henv244 : envM 235 = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_infer_sort } := by
    rw [hext 235 (by decide) (by decide)]; rfl
  have henv247 : envM 238 = some { numParams := 2, numResults := 1, rawBytes := rawBody_chk_count_lam_forall } := by
    rw [hext 238 (by decide) (by decide)]; rfl
  have henv255 : envM 246 = some { numParams := 2, numResults := 1, rawBytes := rawBody_chk_check_type } := by
    rw [hext 246 (by decide) (by decide)]; rfl
  have hnotPair : (A.denoteExpr val).tag ≠ 5 ∨ (A.denoteExpr ty).tag ≠ 6 := by
    left; rcases hvTag with h1 | h1 | h1 <;> simp [h1]
  unfold chkVerifyDeclPairPrefix at h
  simp only [List.cons_append, List.nil_append] at h
  have hl0 : initLocals [val, ty, reqProp] 0 = val := rfl
  have hl1 : initLocals [val, ty, reqProp] 1 = ty := rfl
  have hl2 : initLocals [val, ty, reqProp] 2 = reqProp := rfl
  obtain ⟨_, _, h⟩ := step_localGet h; rw [hl0] at h
  obtain ⟨_, _, h⟩ := step_localGet h; rw [hl1] at h
  obtain ⟨_, _, args1, _, resSt1, ret1, _, _, _, hp1, _, hc1, ht1, h⟩ :=
    step_call henv247 decode_chk_count_lam_forall h
  simp only [popArgs] at hp1
  obtain ⟨hargs1, hcs1⟩ := Prod.mk.inj (Option.some.inj hp1)
  rw [← hargs1] at hc1; rw [← hcs1] at h
  simp only [List.nil_append, List.cons_append] at hc1
  obtain ⟨_, hstk1, hg1, hm1⟩ := eval_chk_count_lam_forall_zero (hext 206 (by decide) (by decide)) A hvV htV hnotPair hc1
  rw [hstk1] at ht1; simp only [takeResults] at ht1; cases ht1
  rw [hg1, hm1] at h; dsimp only at h
  obtain ⟨_, _, h⟩ := step_localSet h
  obtain ⟨_, _, h⟩ := step_localGet h
  simp only [setAt, beq_self_eq_true, ↓reduceIte] at h
  obtain ⟨_, _, h⟩ := step_i32Eqz h
  obtain ⟨_, _, _, _, _, _, hth, hrest⟩ := step_ifElse_true (by decide) h
  -- Call `$chk_infer_sort(ty)` (244)
  obtain ⟨_, _, hth⟩ := step_localGet hth
  simp only [setAt, beq_iff_eq, show (1 : Nat) ≠ 8 by decide, ↓reduceIte] at hth; rw [hl1] at hth
  obtain ⟨_, _, _, _, resS, _, _, _, _, hpS, _, hcS, htS, hth⟩ :=
    step_call henv244 decode_chk_infer_sort hth
  simp only [popArgs] at hpS; cases hpS
  simp only [List.nil_append] at hcS
  obtain ⟨lvl, rfl⟩ := takeResults_one_eq_some htS
  obtain ⟨_, _, hth⟩ := step_localSet hth
  obtain ⟨_, _, hth⟩ := step_localGet hth
  simp only [setAt, beq_self_eq_true, ↓reduceIte] at hth
  obtain ⟨_, _, hth⟩ := step_i32Const hth
  obtain ⟨_, _, hth⟩ := step_i32LtS hth
  by_cases hneg : toInt32 lvl < 0
  · have hltT : (boolToU32 (decide (toInt32 lvl < toInt32 0)) != 0) = true := by
      have : toInt32 0 = 0 := rfl
      rw [this]; simp [hneg, boolToU32]
    obtain ⟨_, _, _, _, _, _, hthZ, hrestZ⟩ := step_ifElse_true hltT hth
    obtain ⟨_, _, hthZ⟩ := step_i32Const hthZ
    obtain ⟨rfl, rfl⟩ := step_ret hthZ
    rcases hrestZ with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
    · cases h1
    · cases h1
    · cases h1
    · rcases hrest with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
      · cases h1
      · cases h1
      · cases h1
      · simp only [takeResults] at htake
        have h0r : (0 : UInt32) = res := (List.cons.inj (Option.some.inj htake)).1
        exact absurd h0r.symm hresNe0
  · have hltF : (boolToU32 (decide (toInt32 lvl < toInt32 0)) != 0) = false := by
      have : toInt32 0 = 0 := rfl
      rw [this]; simp [hneg, boolToU32]
    obtain ⟨_, _, hth⟩ := step_ifElse_false_empty hltF hth
    obtain ⟨hgS, hmagS, hmagS2, ⟨AS, hASeV, hASeD, hASlV, hASlD⟩, hlvlV, hTySort⟩ :=
      chk_infer_sort_f2_sound hext hwhnf A htV htF1 htTag htTyWhnf hcS htS hneg
    -- Check `reqProp && (level_is_zero(lvl) == 0)`
    obtain ⟨_, _, hth⟩ := step_localGet hth
    simp only [setAt, beq_iff_eq, show (2 : Nat) ≠ 13 by decide, show (2 : Nat) ≠ 8 by decide, ↓reduceIte] at hth
    rw [hl2] at hth
    obtain ⟨_, _, hth⟩ := step_localGet hth
    simp only [setAt, beq_self_eq_true, ↓reduceIte] at hth
    obtain ⟨_, _, _, _, resZ, _, _, _, _, hpZ, _, hcZ, htZ, hth⟩ :=
      step_call henv32 decode_level_is_zero_local hth
    simp only [popArgs] at hpZ; cases hpZ
    simp only [List.nil_append] at hcZ
    obtain ⟨_, _, hcZ⟩ := step_localGet hcZ
    obtain ⟨_, _, hcZ⟩ := step_i32Eqz hcZ
    obtain ⟨_, rfl⟩ := step_nil hcZ
    have hzl0 : initLocals [lvl] 0 = lvl := rfl
    rw [hzl0] at htZ; simp only [takeResults] at htZ; cases htZ
    obtain ⟨_, _, hth⟩ := step_i32Eqz hth
    obtain ⟨_, _, hth⟩ := step_i32And hth
    have hpropOk : reqProp = 1 → lvl = 0 := by
      intro hreq
      refine Decidable.byContradiction fun hne0 => ?_
      have hcondT : ((reqProp &&& boolToU32 (boolToU32 (lvl == 0) == 0)) != 0) = true := by
        rw [hreq, beq_false_of_ne hne0]; decide
      obtain ⟨_, _, _, _, _, _, hthE, hrestE⟩ := step_ifElse_true hcondT hth
      obtain ⟨_, _, hthE⟩ := step_i32Const hthE
      obtain ⟨_, _, hthE⟩ := step_localGet hthE
      obtain ⟨_, _, hthE⟩ := step_localGet hthE
      obtain ⟨_, _, _, _, _, _, _, _, _, hpE, _, _, htE, hthE⟩ := step_call henv4 decode_set_error hthE
      simp only [popArgs] at hpE
      obtain ⟨_, hcsE⟩ := Prod.mk.inj (Option.some.inj hpE)
      rw [← hcsE] at hthE
      simp only [takeResults] at htE; cases htE
      obtain ⟨_, _, hthE⟩ := step_i32Const hthE
      obtain ⟨rfl, rfl⟩ := step_ret hthE
      rcases hrestE with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
      · cases h1
      · cases h1
      · cases h1
      · rcases hrest with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
        · cases h1
        · cases h1
        · cases h1
        · simp only [takeResults] at htake
          have h0r : (0 : UInt32) = res := (List.cons.inj (Option.some.inj htake)).1
          exact absurd h0r.symm hresNe0
    by_cases hcondB : ((reqProp &&& boolToU32 (boolToU32 (lvl == 0) == 0)) != 0) = true
    · obtain ⟨_, _, _, _, _, _, hthE, hrestE⟩ := step_ifElse_true hcondB hth
      obtain ⟨_, _, hthE⟩ := step_i32Const hthE
      obtain ⟨_, _, hthE⟩ := step_localGet hthE
      obtain ⟨_, _, hthE⟩ := step_localGet hthE
      obtain ⟨_, _, _, _, _, _, _, _, _, hpE, _, _, htE, hthE⟩ := step_call henv4 decode_set_error hthE
      simp only [popArgs] at hpE
      obtain ⟨_, hcsE⟩ := Prod.mk.inj (Option.some.inj hpE)
      rw [← hcsE] at hthE
      simp only [takeResults] at htE; cases htE
      obtain ⟨_, _, hthE⟩ := step_i32Const hthE
      obtain ⟨rfl, rfl⟩ := step_ret hthE
      rcases hrestE with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
      · cases h1
      · cases h1
      · cases h1
      · rcases hrest with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
        · cases h1
        · cases h1
        · cases h1
        · simp only [takeResults] at htake
          have h0r : (0 : UInt32) = res := (List.cons.inj (Option.some.inj htake)).1
          exact absurd h0r.symm hresNe0
    · have hcondF : ((reqProp &&& boolToU32 (boolToU32 (lvl == 0) == 0)) != 0) = false := by
        cases h0 : ((reqProp &&& boolToU32 (boolToU32 (lvl == 0) == 0)) != 0)
        · rfl
        · exact absurd h0 hcondB
      obtain ⟨_, _, hth⟩ := step_ifElse_false_empty hcondF hth
      -- Call `$chk_check_type(val, ty)` (255)
      obtain ⟨_, _, hth⟩ := step_localGet hth
      simp only [setAt, beq_iff_eq, show (0 : Nat) ≠ 13 by decide, show (0 : Nat) ≠ 8 by decide, ↓reduceIte] at hth
      rw [hl0] at hth
      obtain ⟨_, _, hth⟩ := step_localGet hth
      simp only [setAt, beq_iff_eq, show (1 : Nat) ≠ 13 by decide, show (1 : Nat) ≠ 8 by decide, ↓reduceIte] at hth
      rw [hl1] at hth
      obtain ⟨restC, hdecC⟩ := decode_chk_check_type_prefix
      obtain ⟨_, _, argsC, _, resC, retC, _, _, _, hpC, _, hcC, htC, hth⟩ :=
        step_call henv255 hdecC hth
      simp only [popArgs] at hpC
      obtain ⟨hargsC, hcsC⟩ := Prod.mk.inj (Option.some.inj hpC)
      rw [← hargsC] at hcC; rw [← hcsC] at hth
      simp only [List.nil_append, List.cons_append] at hcC
      obtain ⟨rfl, rfl⟩ := step_ret hth
      rcases hrest with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
      · cases h1
      · cases h1
      · cases h1
      · obtain ⟨rC, rfl⟩ := takeResults_one_eq_some htC
        have hrCEq : rC = res := by simpa [takeResults] using htake
        subst hrCEq
        have hvV' : AS.exprValid val := by rw [hASeV]; exact hvV
        have htV' : AS.exprValid ty := by rw [hASeV]; exact htV
        have hvF1' : FragmentF1 AS val := by
          cases hgS
          exact FragmentF1.preserveCore hASeV hASeD hASlV hASlD hmagS hmagS2 hvF1
        have hvTag' : (AS.denoteExpr val).tag = 1 ∨ (AS.denoteExpr val).tag = 2 ∨ (AS.denoteExpr val).tag = 3 := by
          rw [hASeD]; exact hvTag
        have hnotPair' : (AS.denoteExpr val).tag ≠ 5 ∨ (AS.denoteExpr ty).tag ≠ 6 := by
          rw [hASeD]; exact hnotPair
        have hinferEq' : ∀ ty', Spec.HasType env [] (AS.denoteExpr val) (AS.denoteExpr ty') →
            AS.exprValid ty' → ty' = ty := by
          intro ty' hT hV; rw [hASeD] at hT; rw [hASeV] at hV; exact hinferEq ty' hT hV
        obtain ⟨hgC, hmagC, ⟨AC, hACeV, hACeD, hAClV, hAClD⟩, hValTyp⟩ :=
          chk_check_type_f2_sound_ext hext hdecC AS hvV' hvF1' hvTag' htV' hnotPair' hinferEq' hcC hresNe0 htC
        rw [hASeD] at hValTyp
        refine ⟨hgC.trans hgS, memAgreeOn_trans hmagS hmagC,
          ⟨AC, hACeV.trans hASeV, hACeD.trans hASeD, hAClV.trans hASlV, hAClD.trans hASlD⟩,
          ⟨A.denoteLevel lvl, hTySort⟩, ?_, hValTyp⟩
        intro hreq
        have hlvl0 := hpropOk hreq
        rw [hlvl0, A.lvl_zero_eq] at hTySort
        exact hTySort


end VerticalSoundnessF2
