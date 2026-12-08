import Proofs.VerticalF3Split.InferType
import Proofs.VerticalF2Split.EnsureSort

namespace VerticalSoundnessF3

open Wasm Kernel Spec Generated.Vertical
open Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf Proofs.VerticalMid
open VerticalSoundness Proofs.VerticalF2 VerticalSoundnessF2
open Proofs.VerticalF3

-- =============================================================================
-- 2. Real Wasm32 `$chk_infer_sort` (244), `$chk_check_type` (255),
--    and `$chk_verify_decl_pair` (256) for Fragment F3
-- =============================================================================

/--
  **Flagship Theorem F3-7 (`chk_infer_sort_f3_sound`)**:
  Executing real Wasm32 `$chk_infer_sort(e)` (func 244) on ANY `FragmentF3` expression `e`:
  calls `$infer_type(e)` → `$ensure_sort(ty)` ⇒ `Spec.HasType env lctx (denoteExpr e) (.sort (denoteLevel lvl))`!
-/
theorem chk_infer_sort_f3_sound
    {envM : ModuleEnv} (hext : ExtendsVerticalEnv envM) (hc : F3Contracts envM)
    {f : Nat} {m : ByteMem} {g : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx) {e lvl : UInt32} {cc : Control} {st' : ByteState}
    (heV : A.exprValid e) (heF3 : FragmentF3 A e)
    (heTyWhnf : ∀ ty, Spec.HasType env lctx (A.denoteExpr e) (A.denoteExpr ty) →
      A.exprValid ty → Proofs.DeclAlloc.WhnfFastPath (A.denoteExpr ty))
    (h : byteEvalInstrs envM f chkInferSortInstrs
          { locals := initLocals [e], globals := g, mem := m, stack := [] } = .ok cc st')
    (htake : takeResults 1 st'.stack = some [lvl])
    (hnonneg : 0 ≤ toInt32 lvl) :
    st'.globals = g ∧
    memAgreeOn m st'.mem 0x2C 0x35000000 ∧
    memAgreeOn m st'.mem 0x35201800 0x35202000 ∧
    (∃ A' : ArenaValid st'.mem g env lctx,
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr ∧
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel) ∧
    A.lvlValid lvl ∧
    Spec.HasType env lctx (A.denoteExpr e) (.sort (A.denoteLevel lvl)) := by
  unfold chkInferSortInstrs at h
  obtain ⟨_, _, h⟩ := step_localGet h
  have hl0 : initLocals [e] 0 = e := rfl
  rw [hl0] at h
  obtain ⟨litNatB, litStrB, projB, hdecInf⟩ := decode_infer_type_f3
  have henv253 : envM 244 = some { numParams := 1, numResults := 1, rawBytes := rawBody_infer_type } := by
    rw [hext 244 (by decide) (by decide)]; rfl
  obtain ⟨fcI, _, argsI, _, resStI, retI, ccI, _, _, hpI, _, hcI, htI, h⟩ :=
    step_call henv253 hdecInf h
  simp only [popArgs] at hpI; cases hpI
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
      have hneg : lvl = 4294967295 := (List.cons.inj (Option.some.inj htake)).1.symm
      subst hneg
      have hlt : toInt32 (4294967295 : UInt32) < 0 := by decide
      omega
  · have hty0F : (boolToU32 (ty0 == 0) != 0) = false := by rw [beq_false_of_ne hty0]; decide
    obtain ⟨_, _, h⟩ := step_ifElse_false_empty hty0F h
    obtain ⟨_, _, h⟩ := step_localGet h
    simp only [setAt, beq_self_eq_true, ↓reduceIte] at h
    have henv235 : envM 226 = some { numParams := 1, numResults := 1, rawBytes := rawBody_ensure_sort } := by
      rw [hext 226 (by decide) (by decide)]; rfl
    obtain ⟨fcE, _, argsE, _, resStE, retE, ccE, _, _, hpE, _, hcE, htE, h⟩ :=
      step_call henv235 decode_ensure_sort h
    simp only [popArgs] at hpE; cases hpE
    obtain ⟨rE, rfl⟩ := takeResults_one_eq_some htE
    obtain ⟨_, rfl⟩ := step_nil h
    simp only [List.append_nil] at htake
    have hreq : rE = lvl := (List.cons.inj (Option.some.inj htake)).1; subst hreq
    simp only [List.nil_append] at hcI hcE
    obtain ⟨hgI, hm1I, hm2I, ⟨AI, hAIeV, hAIeD, hAIlV, hAIlD⟩, htyV, hTyp⟩ :=
      eval_infer_type_f3 hext hc hdecInf A heV heF3 hcI htI hty0
    rw [hgI] at hcE
    obtain ⟨hgE, hm1E, hm2E, ⟨AE, hAEeV, hAEeD, hAElV, hAElD⟩, hlvlV, hDeq⟩ :=
      ensure_sort_f2_sound hext hc.whnfEval AI (by rw [hAIeV]; exact htyV)
        (by rw [hAIeD]; exact heTyWhnf ty0 hTyp htyV) hcE htE (by omega)
    rw [hAIlV] at hlvlV
    rw [hAIeD, hAIlD] at hDeq
    have hSortTyp : Spec.HasType env lctx (.sort (A.denoteLevel rE)) (.sort (.succ (A.denoteLevel rE))) :=
      Spec.HasType.sort _
    let AE' : ArenaValid resStE.mem g env lctx := hgE ▸ AE
    exact ⟨hgE, memAgreeOn_trans hm1I hm1E, memAgreeOn_trans hm2I hm2E,
      ⟨AE', by cases hgE; exact hAEeV.trans hAIeV,
       by cases hgE; exact hAEeD.trans hAIeD,
       by cases hgE; exact hAElV.trans hAIlV,
       by cases hgE; exact hAElD.trans hAIlD⟩,
      hlvlV, Spec.HasType.conv hTyp hDeq hSortTyp⟩

set_option maxRecDepth 8192 in
/--
  **Flagship Theorem F3-8 (`chk_check_type_f3_sound`)**:
  Executing real Wasm32 `$chk_check_type(val, expTy)` (func 255) on ANY `FragmentF3` expression `val`
  and well-typed type `expTy` (with `HasType env lctx (denoteExpr expTy) (.sort u)` and
  non-`(Lam, ForallE)` pair):
  calls `$infer_type(val)` → `$chk_require_def_eq_types(val_ty, expTy)` (allowing arbitrary
  definitional equality via `$is_def_eq_types` 213 — beta/zeta/delta/eta/proofIrrel!)
  ⇒ **`Spec.HasType env lctx (denoteExpr val) (denoteExpr expTy)`** via `Spec.HasType.conv`!
-/
theorem eval_chk_check_type_f3_sound
    {envM : ModuleEnv} (hext : ExtendsVerticalEnv envM) (hc : F3Contracts envM)
    {f : Nat} {m : ByteMem} {g : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx) {val expTy res : UInt32} {u : VLevel}
    {cc : Control} {st' : ByteState} {rest : List Instr}
    (_hdec : Decode.decodeBody rawBody_chk_check_type = some ⟨12, chkCheckTypePrefix ++ rest⟩)
    (hvV : A.exprValid val) (hvF3 : FragmentF3 A val)
    (htV : A.exprValid expTy)
    (htSort : Spec.HasType env lctx (A.denoteExpr expTy) (.sort u))
    (hnotPair : (A.denoteExpr val).tag ≠ 5 ∨ (A.denoteExpr expTy).tag ≠ 6)
    (hev : byteEvalInstrs envM f (chkCheckTypePrefix ++ rest)
      { locals := initLocals [val, expTy], globals := g, mem := m, stack := [] } = .ok cc st')
    (hresNe0 : res ≠ 0) (htake : takeResults 1 st'.stack = some [res]) :
    st'.globals = g ∧
    memAgreeOn m st'.mem 0x2C 0x35000000 ∧
    memAgreeOn m st'.mem 0x35201800 0x35202000 ∧
    (∃ A' : ArenaValid st'.mem g env lctx,
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr ∧
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel) ∧
    Spec.HasType env lctx (A.denoteExpr val) (A.denoteExpr expTy) := by
  unfold chkCheckTypePrefix at hev
  simp only [List.cons_append, List.nil_append] at hev
  have hl0 : initLocals [val, expTy] 0 = val := rfl
  have hl1 : initLocals [val, expTy] 1 = expTy := rfl
  obtain ⟨_, _, hev⟩ := step_localGet hev; rw [hl0] at hev
  obtain ⟨_, _, hev⟩ := step_localGet hev; rw [hl1] at hev
  have henv247 : envM 238 = some { numParams := 2, numResults := 1, rawBytes := rawBody_chk_count_lam_forall } := by
    rw [hext 238 (by decide) (by decide)]; rfl
  obtain ⟨_, _, args1, _, resSt1, _, _, _, _, hp1, _, hc1, ht1, hev⟩ :=
    step_call henv247 decode_chk_count_lam_forall hev
  simp only [popArgs] at hp1
  obtain ⟨hargs1, hcs1⟩ := Prod.mk.inj (Option.some.inj hp1)
  rw [← hargs1] at hc1; rw [← hcs1] at hev
  simp only [List.nil_append, List.cons_append] at hc1
  have h215 : envM 206 = verticalEnv 206 := hext 206 (by decide) (by decide)
  obtain ⟨_, hstk1, hg1, hm1⟩ := eval_chk_count_lam_forall_zero h215 A hvV htV hnotPair hc1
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
  have henv253 : envM 244 = some { numParams := 1, numResults := 1, rawBytes := rawBody_infer_type } := by
    rw [hext 244 (by decide) (by decide)]; rfl
  obtain ⟨fcI, _, argsI, _, resStI, retI, ccI, _, _, hpI, _, hcI, htI, hth⟩ :=
    step_call henv253 hdecInf hth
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
      · have h0r : (0 : UInt32) = res := by simpa [takeResults] using htake
        exact absurd h0r.symm hresNe0
  · obtain ⟨hgI, hm1I, hm2I, ⟨AI, hAIeV, hAIeD, hAIlV, hAIlD⟩, htyV, hTyp⟩ :=
      eval_infer_type_f3 hext hc hdecInf A hvV hvF3 hcI htI hty0
    have hty0F : (boolToU32 (ty0 == 0) != 0) = false := by rw [beq_false_of_ne hty0]; decide
    obtain ⟨_, _, hth⟩ := step_ifElse_false_empty hty0F hth
    obtain ⟨_, _, hth⟩ := step_localGet hth
    simp only [setAt, beq_self_eq_true, ↓reduceIte] at hth
    obtain ⟨_, _, hth⟩ := step_localGet hth
    simp only [setAt, beq_iff_eq, show (1 : Nat) ≠ 13 by decide, show (1 : Nat) ≠ 7 by decide, ↓reduceIte] at hth
    rw [hl1] at hth
    have henv246 : envM 237 = some { numParams := 2, numResults := 1, rawBytes := rawBody_chk_require_def_eq_types } := by
      rw [hext 237 (by decide) (by decide)]; rfl
    obtain ⟨fcD, _, argsD, _, resStD, retD, ccD, _, _, hpD, _, hcD, htD, hth⟩ :=
      step_call henv246 decode_chk_require_def_eq_types hth
    simp only [popArgs] at hpD
    obtain ⟨hargsD, hcsD⟩ := Prod.mk.inj (Option.some.inj hpD)
    rw [← hargsD] at hcD; rw [← hcsD] at hth
    obtain ⟨rD, rfl⟩ := takeResults_one_eq_some htD
    obtain ⟨rfl, rfl⟩ := step_ret hth
    rcases hrest with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
    · cases h1
    · cases h1
    · cases h1
    · have hrD1 : rD = res := (List.cons.inj (Option.some.inj htake)).1; subst hrD1
      simp only [List.nil_append, List.cons_append] at hcD
      rw [hgI] at hcD
      obtain ⟨hgD, hm1D, hm2D, ⟨AD, hADeV, hADeD, hADlV, hADlD⟩, hDeq⟩ :=
        eval_chk_require_def_eq_types_f3 hext hc.defEqCached AI
          (by rw [hAIeV]; exact htyV) (by rw [hAIeV]; exact htV) hcD hresNe0 htD
      rw [hAIeD] at hDeq
      let AD' : ArenaValid resStD.mem g env lctx := hgD ▸ AD
      exact ⟨hgD, memAgreeOn_trans hm1I hm1D, memAgreeOn_trans hm2I hm2D,
        ⟨AD', by cases hgD; exact hADeV.trans hAIeV,
         by cases hgD; exact hADeD.trans hAIeD,
         by cases hgD; exact hADlV.trans hAIlV,
         by cases hgD; exact hADlD.trans hAIlD⟩,
        Spec.HasType.conv hTyp hDeq htSort⟩

/-- Top-level `byteExecRaw` wrapper for `eval_chk_check_type_f3_sound`. -/
theorem chk_check_type_f3_sound
    {envM : ModuleEnv} (hext : ExtendsVerticalEnv envM) (hc : F3Contracts envM)
    {f : Nat} {m m' : ByteMem} {g g' : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx) {val expTy : UInt32} {u : VLevel}
    (hvV : A.exprValid val) (hvF3 : FragmentF3 A val)
    (htV : A.exprValid expTy)
    (htSort : Spec.HasType env lctx (A.denoteExpr expTy) (.sort u))
    (hnotPair : (A.denoteExpr val).tag ≠ 5 ∨ (A.denoteExpr expTy).tag ≠ 6)
    (hExec : byteExecRaw envM f rawBody_chk_check_type [val, expTy] g m = some ([1], g', m')) :
    g' = g ∧
    memAgreeOn m m' 0x2C 0x35000000 ∧
    memAgreeOn m m' 0x35201800 0x35202000 ∧
    (∃ A' : ArenaValid m' g' env lctx,
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr ∧
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel) ∧
    Spec.HasType env lctx (A.denoteExpr val) (A.denoteExpr expTy) := by
  obtain ⟨rest, hdec⟩ := decode_chk_check_type_prefix
  obtain ⟨_, st', _, hev, hstk, hg', hm'⟩ := byteExecRaw_inv hdec hExec
  rw [← hg', ← hm']
  obtain ⟨hg, hm1, hm2, hA', hTyp⟩ :=
    eval_chk_check_type_f3_sound hext hc A (res := 1) hdec hvV hvF3 htV htSort hnotPair hev (by decide) (by simp [hstk, takeResults])
  rw [hg]
  exact ⟨rfl, hm1, hm2, hA', hTyp⟩

private theorem decode_level_is_zero_f3 :
    Decode.decodeBody rawBody_level_is_zero = some ⟨0, [.localGet 0, .i32Eqz]⟩ := rfl

/--
  **Flagship Theorem F3-9 (`chk_verify_decl_pair_f3_sound`)**:
  Executing real Wasm32 `$chk_verify_decl_pair(val, type, reqProp)` (func 256) on ANY `FragmentF3`
  pair `(val, type)` (non-`(Lam, ForallE)`):
  1. Proves `∃ lvl, A.lvlValid lvl ∧ Spec.HasType env lctx (denoteExpr type) (.sort (denoteLevel lvl))`
     (with `A.denoteLevel lvl = .zero` when `reqProp = 1`),
  2. Proves **`Spec.HasType env lctx (denoteExpr val) (denoteExpr type)`** (with full definitional
     equality conversion!), AND
  3. Preserves **`ArenaValid`**!
-/
theorem chk_verify_decl_pair_f3_sound
    {envM : ModuleEnv} (hext : ExtendsVerticalEnv envM) (hc : F3Contracts envM)
    {f : Nat} {m : ByteMem} {g : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx) {valE typeE reqProp res : UInt32}
    {cc : Control} {st' : ByteState} {rest : List Instr}
    (_hdec : Decode.decodeBody rawBody_chk_verify_decl_pair = some ⟨12, chkVerifyDeclPairPrefix ++ rest⟩)
    (htV : A.exprValid typeE) (htF3 : FragmentF3 A typeE)
    (htTyWhnf : ∀ ty, Spec.HasType env lctx (A.denoteExpr typeE) (A.denoteExpr ty) →
      A.exprValid ty → Proofs.DeclAlloc.WhnfFastPath (A.denoteExpr ty))
    (hvV : A.exprValid valE) (hvF3 : FragmentF3 A valE)
    (hnotPair : (A.denoteExpr valE).tag ≠ 5 ∨ (A.denoteExpr typeE).tag ≠ 6)
    (hev : byteEvalInstrs envM f (chkVerifyDeclPairPrefix ++ rest)
      { locals := initLocals [valE, typeE, reqProp], globals := g, mem := m, stack := [] } = .ok cc st')
    (hresNe0 : res ≠ 0) (htake : takeResults 1 st'.stack = some [res]) :
    st'.globals = g ∧
    memAgreeOn m st'.mem 0x2C 0x35000000 ∧
    memAgreeOn m st'.mem 0x35201800 0x35202000 ∧
    (∃ A' : ArenaValid st'.mem g env lctx,
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr ∧
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel) ∧
    (∃ lvl : UInt32, A.lvlValid lvl ∧
      Spec.HasType env lctx (A.denoteExpr typeE) (.sort (A.denoteLevel lvl)) ∧
      (reqProp = 1 → A.denoteLevel lvl = .zero)) ∧
    Spec.HasType env lctx (A.denoteExpr valE) (A.denoteExpr typeE) := by
  unfold chkVerifyDeclPairPrefix at hev
  simp only [List.cons_append, List.nil_append] at hev
  have hl0 : initLocals [valE, typeE, reqProp] 0 = valE := rfl
  have hl1 : initLocals [valE, typeE, reqProp] 1 = typeE := rfl
  have hl2 : initLocals [valE, typeE, reqProp] 2 = reqProp := rfl
  obtain ⟨_, _, hev⟩ := step_localGet hev; rw [hl0] at hev
  obtain ⟨_, _, hev⟩ := step_localGet hev; rw [hl1] at hev
  have henv247 : envM 238 = some { numParams := 2, numResults := 1, rawBytes := rawBody_chk_count_lam_forall } := by
    rw [hext 238 (by decide) (by decide)]; rfl
  obtain ⟨_, _, args1, _, resSt1, _, _, _, _, hp1, _, hc1, ht1, hev⟩ :=
    step_call henv247 decode_chk_count_lam_forall hev
  simp only [popArgs] at hp1
  obtain ⟨hargs1, hcs1⟩ := Prod.mk.inj (Option.some.inj hp1)
  rw [← hargs1] at hc1; rw [← hcs1] at hev
  simp only [List.nil_append, List.cons_append] at hc1
  have h215 : envM 206 = verticalEnv 206 := hext 206 (by decide) (by decide)
  obtain ⟨_, hstk1, hg1, hm1⟩ := eval_chk_count_lam_forall_zero h215 A hvV htV hnotPair hc1
  rw [hstk1] at ht1; simp only [takeResults] at ht1; cases ht1
  rw [hg1, hm1] at hev; dsimp only at hev
  obtain ⟨_, _, hev⟩ := step_localSet hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  simp only [setAt, beq_self_eq_true, ↓reduceIte] at hev
  obtain ⟨_, _, hev⟩ := step_i32Eqz hev
  obtain ⟨_, _, _, _, _, _, hth, hrest⟩ := step_ifElse_true (by decide) hev
  obtain ⟨_, _, hth⟩ := step_localGet hth
  simp only [setAt, beq_iff_eq, show (1 : Nat) ≠ 8 by decide, ↓reduceIte] at hth; rw [hl1] at hth
  have henv244 : envM 235 = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_infer_sort } := by
    rw [hext 235 (by decide) (by decide)]; rfl
  obtain ⟨fcS, _, argsS, _, resStS, retS, ccS, _, _, hpS, _, hcS, htS, hth⟩ :=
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
  · have hltT : (boolToU32 (decide (toInt32 lvl < toInt32 (0 : UInt32))) != 0) = true := by
      have hz : toInt32 (0 : UInt32) = 0 := rfl; simp [hz, hneg, boolToU32]
    obtain ⟨_, _, _, _, _, _, hthN, hrestN⟩ := step_ifElse_true hltT hth
    obtain ⟨_, _, hthN⟩ := step_i32Const hthN
    obtain ⟨rfl, rfl⟩ := step_ret hthN
    rcases hrestN with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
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
    obtain ⟨hgS, hm1S, hm2S, ⟨AS, hASeV, hASeD, hASlV, hASlD⟩, hlvlV, hTySort⟩ :=
      chk_infer_sort_f3_sound hext hc A htV htF3 htTyWhnf hcS htS hnonneg
    obtain ⟨_, _, hth⟩ := step_localGet hth
    simp only [setAt, beq_iff_eq, show (2 : Nat) ≠ 13 by decide, show (2 : Nat) ≠ 8 by decide, ↓reduceIte] at hth
    rw [hl2] at hth
    obtain ⟨_, _, hth⟩ := step_localGet hth
    simp only [setAt, beq_self_eq_true, ↓reduceIte] at hth
    have henv32 : envM 32 = some { numParams := 1, numResults := 1, rawBytes := rawBody_level_is_zero } := by
      rw [hext 32 (by decide) (by decide)]; rfl
    have henv4 : envM 4 = some { numParams := 3, numResults := 0, rawBytes := rawBody_set_error } := by
      rw [hext 4 (by decide) (by decide)]; rfl
    obtain ⟨_, _, _, _, resZ, _, _, _, _, hpZ, _, hcZ, htZ, hth⟩ :=
      step_call henv32 decode_level_is_zero_f3 hth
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
        · have h0r : (0 : UInt32) = res := by simpa [takeResults] using htake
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
      have henv255 : envM 246 = some { numParams := 2, numResults := 1, rawBytes := rawBody_chk_check_type } := by
        rw [hext 246 (by decide) (by decide)]; rfl
      obtain ⟨fcC, _, argsC, _, resStC, retC, ccC, _, _, hpC, _, hcC, htC, hth⟩ :=
        step_call henv255 hdecC hth
      simp only [popArgs] at hpC
      obtain ⟨hargsC, hcsC⟩ := Prod.mk.inj (Option.some.inj hpC)
      rw [← hargsC] at hcC; rw [← hcsC] at hth
      obtain ⟨rC, rfl⟩ := takeResults_one_eq_some htC
      obtain ⟨rfl, rfl⟩ := step_ret hth
      rcases hrest with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
      · cases h1
      · cases h1
      · cases h1
      · have hrC1 : rC = res := (List.cons.inj (Option.some.inj htake)).1; subst hrC1
        simp only [List.nil_append, List.cons_append] at hcC
        rw [hgS] at hcC
        have hvF3S : FragmentF3 AS valE := hvF3.preserveCore hASeV hASeD hASlV hASlD hm1S hm2S
        obtain ⟨hgC, hm1C, hm2C, ⟨AC, hACeV, hACeD, hAClV, hAClD⟩, hValTyp⟩ :=
          eval_chk_check_type_f3_sound hext hc AS hdecC
            (by rw [hASeV]; exact hvV) hvF3S
            (by rw [hASeV]; exact htV)
            (by rw [hASeD]; exact hTySort)
            (by rw [hASeD]; exact hnotPair) hcC hresNe0 htC
        rw [hASeD] at hValTyp
        refine ⟨hgC, memAgreeOn_trans hm1S hm1C, memAgreeOn_trans hm2S hm2C,
          ⟨AC, hACeV.trans hASeV, hACeD.trans hASeD, hAClV.trans hASlV, hAClD.trans hASlD⟩,
          ⟨lvl, hlvlV, hTySort, fun hreq => by rw [hpropOk hreq, A.lvl_zero_eq]⟩, hValTyp⟩


end VerticalSoundnessF3
