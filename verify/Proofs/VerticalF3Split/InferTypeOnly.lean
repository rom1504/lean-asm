import Proofs.VerticalF3Split.InferType

namespace VerticalSoundnessF3

open Wasm Kernel Spec Generated.Vertical
open Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf Proofs.VerticalMid
open VerticalSoundness Proofs.VerticalF2 VerticalSoundnessF2
open Proofs.VerticalF3

/-- `FragmentF3` is invariant under toggling global 41 (`g_chk_infer_only`). -/
theorem fragmentF3_of_setAt_41 {m : ByteMem} {g : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    {A : ArenaValid m g env lctx} {A1 : ArenaValid m (setAt g 41 1) env lctx}
    (heV : A1.exprValid = A.exprValid) (heD : A1.denoteExpr = A.denoteExpr)
    (hlV : A1.lvlValid = A.lvlValid) (hlD : A1.denoteLevel = A.denoteLevel)
    {e : UInt32} (hf : FragmentF3 A e) :
    FragmentF3 A1 e := by
  induction hf with
  | fvar hv hd => exact .fvar (by rw [heV]; exact hv) (by rw [heD]; exact hd)
  | sort hv hd hcached hsl1 =>
    refine .sort (by rw [heV]; exact hv) (by rw [heD]; exact hd) ?_ ?_
    · unfold levelInternCached at hcached ⊢
      obtain ⟨k, h1, h2, h3, h4⟩ := hcached
      refine ⟨k, fun j hj => ?_, ?_, ?_, ?_⟩
      · rw [levelProbeChain_setAt_41]; exact h1 j hj
      · rw [levelProbeChain_setAt_41]; exact h2
      · rw [levelProbeChain_setAt_41]; exact h3
      · rw [levelProbeChain_setAt_41]; exact h4
    · intro r hrV hrD
      rw [hlV] at hrV; rw [hlD] at hrD
      have h14 : setAt g 41 1 14 = g 14 := by simp [setAt]
      rw [h14]
      exact hsl1 r hrV hrD
  | const_mono hv hd => exact .const_mono (by rw [heV]; exact hv) (by rw [heD]; exact hd)
  | const_poly hv hd hnlp => exact .const_poly (by rw [heV]; exact hv) (by rw [heD]; exact hd) hnlp
  | app hv hd => exact .app (by rw [heV]; exact hv) (by rw [heD]; exact hd)
  | lam hv hd => exact .lam (by rw [heV]; exact hv) (by rw [heD]; exact hd)
  | forallE hv hd => exact .forallE (by rw [heV]; exact hv) (by rw [heD]; exact hd)
  | letE hv hd => exact .letE (by rw [heV]; exact hv) (by rw [heD]; exact hd)
  | mdata hv hd _ ih => exact .mdata (by rw [heV]; exact hv) (by rw [heD]; exact hd) ih

/--
  **Flagship Theorem F3-6 (`infer_type_only_f3_sound`)**:
  Executing the **ACTUAL Wasm32 `$infer_type_only` (func 254)** bytecode on ANY `FragmentF3`
  expression preserves `ArenaValid` AND proves `Spec.HasType env lctx (denoteExpr e) (denoteExpr ty)`.
-/
theorem infer_type_only_f3_sound
    {envM : ModuleEnv} (hext : ExtendsVerticalEnv envM) (hc : F3Contracts envM)
    {f : Nat} {m m' : ByteMem} {g g' : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx) (hg41 : g 41 ≠ 0) {e ty : UInt32}
    (heV : A.exprValid e) (heF3 : FragmentF3 A e) (hty : ty ≠ 0)
    (hExec : byteExecRaw envM f rawBody_infer_type_only [e] g m = some ([ty], g', m')) :
    g' = g ∧
    memAgreeOn m m' 0x2C 0x35000000 ∧
    memAgreeOn m m' 0x35201800 0x35202000 ∧
    (∃ A' : ArenaValid m' g' env lctx,
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr ∧
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel) ∧
    A.exprValid ty ∧
    Spec.HasType env lctx (A.denoteExpr e) (A.denoteExpr ty) := by
  obtain ⟨_, st', _, hev, hstk, hg', hm'⟩ := byteExecRaw_inv decode_infer_type_only hExec
  unfold inferTypeOnlyInstrs at hev
  obtain ⟨_, _, hev⟩ := step_globalGet hev
  obtain ⟨_, _, hev⟩ := step_localSet hev
  obtain ⟨_, _, hev⟩ := step_i32Const hev
  obtain ⟨_, _, hev⟩ := step_globalSet hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  have hl0 : setAt (initLocals [e]) 1 (g 41) 0 = e := by simp [setAt, initLocals]
  rw [hl0] at hev
  obtain ⟨litNatB, litStrB, projB, hdecInf⟩ := decode_infer_type_f3
  have henv253 : envM 244 = some { numParams := 1, numResults := 1, rawBytes := rawBody_infer_type } := by
    rw [hext 244 (by decide) (by decide)]; rfl
  obtain ⟨fcI, _, argsI, _, resStI, retI, ccI, _, _, hpI, _, hcI, htI, hev⟩ :=
    step_call henv253 hdecInf hev
  simp only [popArgs] at hpI; cases hpI
  obtain ⟨rI, rfl⟩ := takeResults_one_eq_some htI
  obtain ⟨_, _, hev⟩ := step_localSet hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  have hl1 : setAt (setAt (initLocals [e]) 1 (g 41)) 2 rI 1 = g 41 := by simp [setAt]
  rw [hl1] at hev
  obtain ⟨_, _, hev⟩ := step_globalSet hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  have hl2 : setAt (setAt (initLocals [e]) 1 (g 41)) 2 rI 2 = rI := by simp [setAt]
  rw [hl2] at hev
  obtain ⟨_, rfl⟩ := step_nil hev
  have hreq : rI = ty := (List.cons.inj hstk).1; subst hreq
  let hA1 : ArenaValid m (setAt g 41 1) env lctx :=
    { A with
      lvl_cnt_bound := A.lvl_cnt_bound
      lvl_valid_lt := A.lvl_valid_lt
      lvl_ht_mask_le := A.lvl_ht_mask_le
      lvl_ht_sound := A.lvl_ht_sound
      sort_l1_sound := A.sort_l1_sound
      lctx_sp_bound := A.lctx_sp_bound
      lctx_sound := A.lctx_sound
      decl_cnt_bound := A.decl_cnt_bound
      env_mask_bound := A.env_mask_bound
      env_ht_sound := A.env_ht_sound
      env_ht_complete := A.env_ht_complete
      infer_cache_sound := fun s hs he' hep hlk _ hne =>
        A.infer_cache_sound s hs he' hep hlk (Or.inr hg41) hne }
  have heF3_1 : FragmentF3 hA1 e := fragmentF3_of_setAt_41 (A := A) (A1 := hA1) rfl rfl rfl rfl heF3
  simp only [List.nil_append] at hcI
  obtain ⟨hgI, hm1I, hm2I, ⟨AI, hAIeV, hAIeD, hAIlV, hAIlD⟩, htyV, hTyp⟩ :=
    eval_infer_type_f3 hext hc hdecInf hA1 heV heF3_1 hcI htI hty
  have hgRestore : setAt resStI.globals 41 (g 41) = g := by
    rw [hgI]; funext idx; by_cases h41 : idx = 41 <;> simp [setAt, h41]
  have hg'Eq : g' = g := by rw [← hg']; exact hgRestore
  rw [hg'Eq, ← hm']
  let hA' : ArenaValid resStI.mem g env lctx :=
    { AI with
      lvl_cnt_bound := AI.lvl_cnt_bound
      lvl_valid_lt := AI.lvl_valid_lt
      lvl_ht_mask_le := AI.lvl_ht_mask_le
      lvl_ht_sound := AI.lvl_ht_sound
      sort_l1_sound := AI.sort_l1_sound
      lctx_sp_bound := AI.lctx_sp_bound
      lctx_sound := AI.lctx_sound
      decl_cnt_bound := AI.decl_cnt_bound
      env_mask_bound := AI.env_mask_bound
      env_ht_sound := AI.env_ht_sound
      env_ht_complete := AI.env_ht_complete
      infer_cache_sound := fun s hs he' hep hlk _ hne =>
        AI.infer_cache_sound s hs he' hep hlk (Or.inr (by simp [setAt])) hne }
  exact ⟨rfl, hm1I, hm2I, ⟨hA', hAIeV, hAIeD, hAIlV, hAIlD⟩, htyV, hTyp⟩


end VerticalSoundnessF3
