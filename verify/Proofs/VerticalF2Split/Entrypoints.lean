import Proofs.VerticalF2Split.AddDecl

namespace VerticalSoundnessF2

open Wasm Kernel Spec Generated.Vertical Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf Proofs.VerticalMid VerticalSoundness Proofs.VerticalF2 Proofs.VerticalF2Entry
open Proofs.DeclAlloc (WhnfFastPath)

-- =============================================================================
-- 9. Top-Level Wasm32 Kernel APIs: `$add_axiom` (258), `$add_def` (259), `$add_thm` (260)
-- =============================================================================

/--
  **Flagship Theorem F2-4 (`add_axiom_f2_sound`)**:
  Executing the **ACTUAL Wasm32 `$add_axiom` (func 258)** bytecode (`rawBody_add_axiom`)
  directly over `ByteMem` ⇒ `Spec.ValidDecl env (.axiom ...)`, `Spec.ValidEnv (ax :: env)`,
  AND **`ArenaValid` preserved** on `ax :: env`!
-/
theorem add_axiom_f2_sound
    {envM : ModuleEnv} (hext : ExtendsVerticalEnv envM)
    (hwhnf : WhnfEvalContract envM) (halloc : DeclAllocContract envM)
    {f : Nat} {m m' : ByteMem} {g g' : Nat → UInt32} {env : VEnv}
    (A : ArenaValid m g env [])
    {name lpsOff lpsLen typeE : UInt32}
    (hnameLt : name.toNat < 2097151)
    (hgInit : 1 < (g 5).toNat ∨ g 40 = 65535)
    (hclean60 : m.read32 60 = 0)
    (htV : A.exprValid typeE) (htF1 : FragmentF1 A typeE)
    (htTag : (A.denoteExpr typeE).tag = 1 ∨ (A.denoteExpr typeE).tag = 2 ∨ (A.denoteExpr typeE).tag = 3)
    (htNoLp : exprHasLpBit m typeE = false)
    (htTyWhnf : ∀ t, Spec.HasType env [] (A.denoteExpr typeE) (A.denoteExpr t) →
      A.exprValid t → WhnfFastPath (A.denoteExpr t))
    (hlpBuf : lpsLen.toNat = 0 ∨ (0x2C ≤ lpsOff.toNat ∧ lpsOff.toNat + lpsLen.toNat * 4 ≤ 0x32800000))
    (hAuxDisjExpr : ∀ e : UInt32, A.exprValid e → ∀ n ls, A.denoteExpr e = .const n ls →
      (m.read32 (exprAddr e + 12)).toNat = 0 ∨
      (m.read32 (exprAddr e + 8)).toNat + (m.read32 (exprAddr e + 12)).toNat * 4 ≤ 0x32800000)
    (hAuxDisjDecl : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat →
      let did' := m.read32 (envHtAddr slot)
      did' ≠ 0 →
        (m.read32 (declAddr did' + 12)).toNat = 0 ∨
        (m.read32 (declAddr did' + 8)).toNat + (m.read32 (declAddr did' + 12)).toNat * 4 ≤ 0x32800000)
    (hdidFreshSlot : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat → m.read32 (envHtAddr slot) ≠ g 5)
    (hgCntGt1 : ¬(g 5 + 1 ≤ 1))
    (hgCntBound : (g 5 + 1).toNat ≤ declMaxEntries)
    (hnoGrow : ¬(g 40 < 0xFFFFF ∧ g 40 >>> 1 < g 5 + 1))
    (hExec : byteExecRaw envM f rawBody_add_axiom [name, lpsOff, lpsLen, typeE] g m = some ([1], g', m')) :
    let lps := readU32ListFrom m lpsOff 0 lpsLen.toNat
    let d := VDecl.axiom name lps (A.denoteExpr typeE)
    Spec.ValidDecl env d ∧
    (Spec.ValidEnv env → Spec.ValidEnv (d :: env)) ∧
    g' = setAt g 5 (g 5 + 1) ∧
    ∃ A' : ArenaValid m' g' (d :: env) [],
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel ∧
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr := by
  obtain ⟨_, st', _, hev, hstk, hg', hm'⟩ := byteExecRaw_inv decode_add_axiom hExec
  unfold addAxiomInstrs at hev
  obtain ⟨_, _, hev⟩ := step_i32Const hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  obtain ⟨_, _, hev⟩ := step_i32Const hev
  obtain ⟨_, _, hev⟩ := step_i32Const hev
  obtain ⟨_, _, hev⟩ := step_i32Const hev
  have henv257 : envM 248 = some { numParams := 8, numResults := 1, rawBytes := rawBody_chk_add_decl } := by
    rw [hext 248 (by decide) (by decide)]; rfl
  obtain ⟨fc, _, args, _, resC, retC, ccC, _, _, hpC, hccC, hcC, htC, hev⟩ :=
    step_call henv257 decode_chk_add_decl hev
  simp only [popArgs] at hpC
  obtain ⟨hargs, hcs⟩ := Prod.mk.inj (Option.some.inj hpC)
  rw [← hargs] at hcC; rw [← hcs] at hev
  obtain ⟨_, rfl⟩ := step_nil hev
  simp only [List.append_nil] at hstk; subst hstk
  have hl : initLocals [name, lpsOff, lpsLen, typeE] 0 = name ∧
      initLocals [name, lpsOff, lpsLen, typeE] 1 = lpsOff ∧
      initLocals [name, lpsOff, lpsLen, typeE] 2 = lpsLen ∧
      initLocals [name, lpsOff, lpsLen, typeE] 3 = typeE := ⟨rfl, rfl, rfl, rfl⟩
  simp only [List.nil_append, List.cons_append, hl] at hcC
  rw [← hg', ← hm']; dsimp only
  exact eval_chk_add_decl_f2_sound hext hwhnf halloc A (Or.inl rfl) hnameLt hgInit hclean60
    htV htF1 htTag htNoLp htTyWhnf (fun h => absurd rfl h) hlpBuf hAuxDisjExpr hAuxDisjDecl
    hdidFreshSlot hgCntGt1 hgCntBound hnoGrow hcC htC

/--
  **Flagship Theorem F2-5 (`add_def_f2_sound`)**:
  Executing the **ACTUAL Wasm32 `$add_def` (func 259)** bytecode (`rawBody_add_def`)
  directly over `ByteMem` ⇒ `Spec.ValidDecl env (.defn ...)`, `Spec.ValidEnv (d :: env)`,
  AND **`ArenaValid` preserved** on `d :: env`!
-/
theorem add_def_f2_sound
    {envM : ModuleEnv} (hext : ExtendsVerticalEnv envM)
    (hwhnf : WhnfEvalContract envM) (halloc : DeclAllocContract envM)
    {f : Nat} {m m' : ByteMem} {g g' : Nat → UInt32} {env : VEnv}
    (A : ArenaValid m g env [])
    {name lpsOff lpsLen typeE valE hints : UInt32}
    (hnameLt : name.toNat < 2097151)
    (hgInit : 1 < (g 5).toNat ∨ g 40 = 65535)
    (hclean60 : m.read32 60 = 0)
    (htV : A.exprValid typeE) (htF1 : FragmentF1 A typeE)
    (htTag : (A.denoteExpr typeE).tag = 1 ∨ (A.denoteExpr typeE).tag = 2 ∨ (A.denoteExpr typeE).tag = 3)
    (htNoLp : exprHasLpBit m typeE = false)
    (htTyWhnf : ∀ t, Spec.HasType env [] (A.denoteExpr typeE) (A.denoteExpr t) →
      A.exprValid t → WhnfFastPath (A.denoteExpr t))
    (hvV : A.exprValid valE) (hvF1 : FragmentF1 A valE)
    (hvTag : (A.denoteExpr valE).tag = 1 ∨ (A.denoteExpr valE).tag = 2 ∨ (A.denoteExpr valE).tag = 3)
    (hvNoLp : exprHasLpBit m valE = false)
    (hvalInferEq : ∀ ty', Spec.HasType env [] (A.denoteExpr valE) (A.denoteExpr ty') → A.exprValid ty' → ty' = typeE)
    (hlpBuf : lpsLen.toNat = 0 ∨ (0x2C ≤ lpsOff.toNat ∧ lpsOff.toNat + lpsLen.toNat * 4 ≤ 0x32800000))
    (hAuxDisjExpr : ∀ e : UInt32, A.exprValid e → ∀ n ls, A.denoteExpr e = .const n ls →
      (m.read32 (exprAddr e + 12)).toNat = 0 ∨
      (m.read32 (exprAddr e + 8)).toNat + (m.read32 (exprAddr e + 12)).toNat * 4 ≤ 0x32800000)
    (hAuxDisjDecl : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat →
      let did' := m.read32 (envHtAddr slot)
      did' ≠ 0 →
        (m.read32 (declAddr did' + 12)).toNat = 0 ∨
        (m.read32 (declAddr did' + 8)).toNat + (m.read32 (declAddr did' + 12)).toNat * 4 ≤ 0x32800000)
    (hdidFreshSlot : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat → m.read32 (envHtAddr slot) ≠ g 5)
    (hgCntGt1 : ¬(g 5 + 1 ≤ 1))
    (hgCntBound : (g 5 + 1).toNat ≤ declMaxEntries)
    (hnoGrow : ¬(g 40 < 0xFFFFF ∧ g 40 >>> 1 < g 5 + 1))
    (hExec : byteExecRaw envM f rawBody_add_def [name, lpsOff, lpsLen, typeE, valE, hints] g m = some ([1], g', m')) :
    let lps := readU32ListFrom m lpsOff 0 lpsLen.toNat
    let d := VDecl.defn name lps (A.denoteExpr typeE) (A.denoteExpr valE) hints
    Spec.ValidDecl env d ∧
    (Spec.ValidEnv env → Spec.ValidEnv (d :: env)) ∧
    g' = setAt g 5 (g 5 + 1) ∧
    ∃ A' : ArenaValid m' g' (d :: env) [],
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel ∧
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr := by
  obtain ⟨_, st', _, hev, hstk, hg', hm'⟩ := byteExecRaw_inv decode_add_def hExec
  unfold addDefInstrs at hev
  obtain ⟨_, _, hev⟩ := step_i32Const hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  obtain ⟨_, _, hev⟩ := step_i32Const hev
  have henv257 : envM 248 = some { numParams := 8, numResults := 1, rawBytes := rawBody_chk_add_decl } := by
    rw [hext 248 (by decide) (by decide)]; rfl
  obtain ⟨fc, _, args, _, resC, retC, ccC, _, _, hpC, hccC, hcC, htC, hev⟩ :=
    step_call henv257 decode_chk_add_decl hev
  simp only [popArgs] at hpC
  obtain ⟨hargs, hcs⟩ := Prod.mk.inj (Option.some.inj hpC)
  rw [← hargs] at hcC; rw [← hcs] at hev
  obtain ⟨_, rfl⟩ := step_nil hev
  simp only [List.append_nil] at hstk; subst hstk
  have hl : initLocals [name, lpsOff, lpsLen, typeE, valE, hints] 0 = name ∧
      initLocals [name, lpsOff, lpsLen, typeE, valE, hints] 1 = lpsOff ∧
      initLocals [name, lpsOff, lpsLen, typeE, valE, hints] 2 = lpsLen ∧
      initLocals [name, lpsOff, lpsLen, typeE, valE, hints] 3 = typeE ∧
      initLocals [name, lpsOff, lpsLen, typeE, valE, hints] 4 = valE ∧
      initLocals [name, lpsOff, lpsLen, typeE, valE, hints] 5 = hints := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp only [List.nil_append, List.cons_append, hl] at hcC
  rw [← hg', ← hm']; dsimp only
  exact eval_chk_add_decl_f2_sound hext hwhnf halloc A (Or.inr (Or.inl rfl)) hnameLt hgInit hclean60
    htV htF1 htTag htNoLp htTyWhnf (fun _ => ⟨hvV, hvF1, hvTag, hvNoLp, hvalInferEq⟩) hlpBuf hAuxDisjExpr hAuxDisjDecl
    hdidFreshSlot hgCntGt1 hgCntBound hnoGrow hcC htC

/--
  **Flagship Theorem F2-6 (`add_thm_f2_sound`)**:
  Executing the **ACTUAL Wasm32 `$add_thm` (func 260)** bytecode (`rawBody_add_thm`)
  directly over `ByteMem` ⇒ `Spec.ValidDecl env (.thm ...)` (including `Prop` check `HasType env [] type (.sort .zero)`!),
  `Spec.ValidEnv (d :: env)`, AND **`ArenaValid` preserved** on `d :: env`!
-/
theorem add_thm_f2_sound
    {envM : ModuleEnv} (hext : ExtendsVerticalEnv envM)
    (hwhnf : WhnfEvalContract envM) (halloc : DeclAllocContract envM)
    {f : Nat} {m m' : ByteMem} {g g' : Nat → UInt32} {env : VEnv}
    (A : ArenaValid m g env [])
    {name lpsOff lpsLen typeE valE : UInt32}
    (hnameLt : name.toNat < 2097151)
    (hgInit : 1 < (g 5).toNat ∨ g 40 = 65535)
    (hclean60 : m.read32 60 = 0)
    (htV : A.exprValid typeE) (htF1 : FragmentF1 A typeE)
    (htTag : (A.denoteExpr typeE).tag = 1 ∨ (A.denoteExpr typeE).tag = 2 ∨ (A.denoteExpr typeE).tag = 3)
    (htNoLp : exprHasLpBit m typeE = false)
    (htTyWhnf : ∀ t, Spec.HasType env [] (A.denoteExpr typeE) (A.denoteExpr t) →
      A.exprValid t → WhnfFastPath (A.denoteExpr t))
    (hvV : A.exprValid valE) (hvF1 : FragmentF1 A valE)
    (hvTag : (A.denoteExpr valE).tag = 1 ∨ (A.denoteExpr valE).tag = 2 ∨ (A.denoteExpr valE).tag = 3)
    (hvNoLp : exprHasLpBit m valE = false)
    (hvalInferEq : ∀ ty', Spec.HasType env [] (A.denoteExpr valE) (A.denoteExpr ty') → A.exprValid ty' → ty' = typeE)
    (hlpBuf : lpsLen.toNat = 0 ∨ (0x2C ≤ lpsOff.toNat ∧ lpsOff.toNat + lpsLen.toNat * 4 ≤ 0x32800000))
    (hAuxDisjExpr : ∀ e : UInt32, A.exprValid e → ∀ n ls, A.denoteExpr e = .const n ls →
      (m.read32 (exprAddr e + 12)).toNat = 0 ∨
      (m.read32 (exprAddr e + 8)).toNat + (m.read32 (exprAddr e + 12)).toNat * 4 ≤ 0x32800000)
    (hAuxDisjDecl : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat →
      let did' := m.read32 (envHtAddr slot)
      did' ≠ 0 →
        (m.read32 (declAddr did' + 12)).toNat = 0 ∨
        (m.read32 (declAddr did' + 8)).toNat + (m.read32 (declAddr did' + 12)).toNat * 4 ≤ 0x32800000)
    (hdidFreshSlot : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat → m.read32 (envHtAddr slot) ≠ g 5)
    (hgCntGt1 : ¬(g 5 + 1 ≤ 1))
    (hgCntBound : (g 5 + 1).toNat ≤ declMaxEntries)
    (hnoGrow : ¬(g 40 < 0xFFFFF ∧ g 40 >>> 1 < g 5 + 1))
    (hExec : byteExecRaw envM f rawBody_add_thm [name, lpsOff, lpsLen, typeE, valE] g m = some ([1], g', m')) :
    let lps := readU32ListFrom m lpsOff 0 lpsLen.toNat
    let d := VDecl.thm name lps (A.denoteExpr typeE) (A.denoteExpr valE)
    Spec.ValidDecl env d ∧
    (Spec.ValidEnv env → Spec.ValidEnv (d :: env)) ∧
    g' = setAt g 5 (g 5 + 1) ∧
    ∃ A' : ArenaValid m' g' (d :: env) [],
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel ∧
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr := by
  obtain ⟨_, st', _, hev, hstk, hg', hm'⟩ := byteExecRaw_inv decode_add_thm hExec
  unfold addThmInstrs at hev
  obtain ⟨_, _, hev⟩ := step_i32Const hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  obtain ⟨_, _, hev⟩ := step_i32Const hev
  obtain ⟨_, _, hev⟩ := step_i32Const hev
  have henv257 : envM 248 = some { numParams := 8, numResults := 1, rawBytes := rawBody_chk_add_decl } := by
    rw [hext 248 (by decide) (by decide)]; rfl
  obtain ⟨fc, _, args, _, resC, retC, ccC, _, _, hpC, hccC, hcC, htC, hev⟩ :=
    step_call henv257 decode_chk_add_decl hev
  simp only [popArgs] at hpC
  obtain ⟨hargs, hcs⟩ := Prod.mk.inj (Option.some.inj hpC)
  rw [← hargs] at hcC; rw [← hcs] at hev
  obtain ⟨_, rfl⟩ := step_nil hev
  simp only [List.append_nil] at hstk; subst hstk
  have hl : initLocals [name, lpsOff, lpsLen, typeE, valE] 0 = name ∧
      initLocals [name, lpsOff, lpsLen, typeE, valE] 1 = lpsOff ∧
      initLocals [name, lpsOff, lpsLen, typeE, valE] 2 = lpsLen ∧
      initLocals [name, lpsOff, lpsLen, typeE, valE] 3 = typeE ∧
      initLocals [name, lpsOff, lpsLen, typeE, valE] 4 = valE := ⟨rfl, rfl, rfl, rfl, rfl⟩
  simp only [List.nil_append, List.cons_append, hl] at hcC
  rw [← hg', ← hm']; dsimp only
  exact eval_chk_add_decl_f2_sound hext hwhnf halloc A (Or.inr (Or.inr ⟨rfl, rfl⟩)) hnameLt hgInit hclean60
    htV htF1 htTag htNoLp htTyWhnf (fun _ => ⟨hvV, hvF1, hvTag, hvNoLp, hvalInferEq⟩) hlpBuf hAuxDisjExpr hAuxDisjDecl
    hdidFreshSlot hgCntGt1 hgCntBound hnoGrow hcC htC

-- =============================================================================
-- 10. Zero-Contract Top-Level Entry Points Directly on `verticalEnv`
-- =============================================================================

/-- `verticalEnv` trivially satisfies `ExtendsVerticalEnv`. -/
theorem verticalEnv_extends : ExtendsVerticalEnv verticalEnv :=
  fun _ _ _ => rfl

/--
  **ZERO-CONTRACT `$add_axiom` (func 258)** directly on `verticalEnv` with
  ZERO unproven callee hypotheses (`whnf_eval_contract_discharged` + `chk_decl_alloc_contract_discharged`)!
-/
theorem add_axiom_f2_sound_zero_contract
    {f : Nat} {m m' : ByteMem} {g g' : Nat → UInt32} {env : VEnv}
    (A : ArenaValid m g env [])
    {name lpsOff lpsLen typeE : UInt32}
    (hnameLt : name.toNat < 2097151)
    (hgInit : 1 < (g 5).toNat ∨ g 40 = 65535)
    (hclean60 : m.read32 60 = 0)
    (htV : A.exprValid typeE) (htF1 : FragmentF1 A typeE)
    (htTag : (A.denoteExpr typeE).tag = 1 ∨ (A.denoteExpr typeE).tag = 2 ∨ (A.denoteExpr typeE).tag = 3)
    (htNoLp : exprHasLpBit m typeE = false)
    (htTyWhnf : ∀ t, Spec.HasType env [] (A.denoteExpr typeE) (A.denoteExpr t) →
      A.exprValid t → WhnfFastPath (A.denoteExpr t))
    (hlpBuf : lpsLen.toNat = 0 ∨ (0x2C ≤ lpsOff.toNat ∧ lpsOff.toNat + lpsLen.toNat * 4 ≤ 0x32800000))
    (hAuxDisjExpr : ∀ e : UInt32, A.exprValid e → ∀ n ls, A.denoteExpr e = .const n ls →
      (m.read32 (exprAddr e + 12)).toNat = 0 ∨
      (m.read32 (exprAddr e + 8)).toNat + (m.read32 (exprAddr e + 12)).toNat * 4 ≤ 0x32800000)
    (hAuxDisjDecl : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat →
      let did' := m.read32 (envHtAddr slot)
      did' ≠ 0 →
        (m.read32 (declAddr did' + 12)).toNat = 0 ∨
        (m.read32 (declAddr did' + 8)).toNat + (m.read32 (declAddr did' + 12)).toNat * 4 ≤ 0x32800000)
    (hdidFreshSlot : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat → m.read32 (envHtAddr slot) ≠ g 5)
    (hgCntGt1 : ¬(g 5 + 1 ≤ 1))
    (hgCntBound : (g 5 + 1).toNat ≤ declMaxEntries)
    (hnoGrow : ¬(g 40 < 0xFFFFF ∧ g 40 >>> 1 < g 5 + 1))
    (hExec : byteExecRaw verticalEnv f rawBody_add_axiom [name, lpsOff, lpsLen, typeE] g m = some ([1], g', m')) :
    let lps := readU32ListFrom m lpsOff 0 lpsLen.toNat
    let d := VDecl.axiom name lps (A.denoteExpr typeE)
    Spec.ValidDecl env d ∧
    (Spec.ValidEnv env → Spec.ValidEnv (d :: env)) ∧
    g' = setAt g 5 (g 5 + 1) ∧
    ∃ A' : ArenaValid m' g' (d :: env) [],
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel ∧
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr :=
  add_axiom_f2_sound verticalEnv_extends whnf_eval_contract_discharged chk_decl_alloc_contract_discharged
    A hnameLt hgInit hclean60 htV htF1 htTag htNoLp htTyWhnf hlpBuf hAuxDisjExpr hAuxDisjDecl
    hdidFreshSlot hgCntGt1 hgCntBound hnoGrow hExec

/--
  **ZERO-CONTRACT `$add_def` (func 259)** directly on `verticalEnv` with
  ZERO unproven callee hypotheses (`whnf_eval_contract_discharged` + `chk_decl_alloc_contract_discharged`)!
-/
theorem add_def_f2_sound_zero_contract
    {f : Nat} {m m' : ByteMem} {g g' : Nat → UInt32} {env : VEnv}
    (A : ArenaValid m g env [])
    {name lpsOff lpsLen typeE valE hints : UInt32}
    (hnameLt : name.toNat < 2097151)
    (hgInit : 1 < (g 5).toNat ∨ g 40 = 65535)
    (hclean60 : m.read32 60 = 0)
    (htV : A.exprValid typeE) (htF1 : FragmentF1 A typeE)
    (htTag : (A.denoteExpr typeE).tag = 1 ∨ (A.denoteExpr typeE).tag = 2 ∨ (A.denoteExpr typeE).tag = 3)
    (htNoLp : exprHasLpBit m typeE = false)
    (htTyWhnf : ∀ t, Spec.HasType env [] (A.denoteExpr typeE) (A.denoteExpr t) →
      A.exprValid t → WhnfFastPath (A.denoteExpr t))
    (hvV : A.exprValid valE) (hvF1 : FragmentF1 A valE)
    (hvTag : (A.denoteExpr valE).tag = 1 ∨ (A.denoteExpr valE).tag = 2 ∨ (A.denoteExpr valE).tag = 3)
    (hvNoLp : exprHasLpBit m valE = false)
    (hvalInferEq : ∀ ty', Spec.HasType env [] (A.denoteExpr valE) (A.denoteExpr ty') → A.exprValid ty' → ty' = typeE)
    (hlpBuf : lpsLen.toNat = 0 ∨ (0x2C ≤ lpsOff.toNat ∧ lpsOff.toNat + lpsLen.toNat * 4 ≤ 0x32800000))
    (hAuxDisjExpr : ∀ e : UInt32, A.exprValid e → ∀ n ls, A.denoteExpr e = .const n ls →
      (m.read32 (exprAddr e + 12)).toNat = 0 ∨
      (m.read32 (exprAddr e + 8)).toNat + (m.read32 (exprAddr e + 12)).toNat * 4 ≤ 0x32800000)
    (hAuxDisjDecl : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat →
      let did' := m.read32 (envHtAddr slot)
      did' ≠ 0 →
        (m.read32 (declAddr did' + 12)).toNat = 0 ∨
        (m.read32 (declAddr did' + 8)).toNat + (m.read32 (declAddr did' + 12)).toNat * 4 ≤ 0x32800000)
    (hdidFreshSlot : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat → m.read32 (envHtAddr slot) ≠ g 5)
    (hgCntGt1 : ¬(g 5 + 1 ≤ 1))
    (hgCntBound : (g 5 + 1).toNat ≤ declMaxEntries)
    (hnoGrow : ¬(g 40 < 0xFFFFF ∧ g 40 >>> 1 < g 5 + 1))
    (hExec : byteExecRaw verticalEnv f rawBody_add_def [name, lpsOff, lpsLen, typeE, valE, hints] g m = some ([1], g', m')) :
    let lps := readU32ListFrom m lpsOff 0 lpsLen.toNat
    let d := VDecl.defn name lps (A.denoteExpr typeE) (A.denoteExpr valE) hints
    Spec.ValidDecl env d ∧
    (Spec.ValidEnv env → Spec.ValidEnv (d :: env)) ∧
    g' = setAt g 5 (g 5 + 1) ∧
    ∃ A' : ArenaValid m' g' (d :: env) [],
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel ∧
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr :=
  add_def_f2_sound verticalEnv_extends whnf_eval_contract_discharged chk_decl_alloc_contract_discharged
    A hnameLt hgInit hclean60 htV htF1 htTag htNoLp htTyWhnf hvV hvF1 hvTag hvNoLp hvalInferEq
    hlpBuf hAuxDisjExpr hAuxDisjDecl hdidFreshSlot hgCntGt1 hgCntBound hnoGrow hExec

/--
  **ZERO-CONTRACT `$add_thm` (func 260)** directly on `verticalEnv` with
  ZERO unproven callee hypotheses (`whnf_eval_contract_discharged` + `chk_decl_alloc_contract_discharged`)!
-/
theorem add_thm_f2_sound_zero_contract
    {f : Nat} {m m' : ByteMem} {g g' : Nat → UInt32} {env : VEnv}
    (A : ArenaValid m g env [])
    {name lpsOff lpsLen typeE valE : UInt32}
    (hnameLt : name.toNat < 2097151)
    (hgInit : 1 < (g 5).toNat ∨ g 40 = 65535)
    (hclean60 : m.read32 60 = 0)
    (htV : A.exprValid typeE) (htF1 : FragmentF1 A typeE)
    (htTag : (A.denoteExpr typeE).tag = 1 ∨ (A.denoteExpr typeE).tag = 2 ∨ (A.denoteExpr typeE).tag = 3)
    (htNoLp : exprHasLpBit m typeE = false)
    (htTyWhnf : ∀ t, Spec.HasType env [] (A.denoteExpr typeE) (A.denoteExpr t) →
      A.exprValid t → WhnfFastPath (A.denoteExpr t))
    (hvV : A.exprValid valE) (hvF1 : FragmentF1 A valE)
    (hvTag : (A.denoteExpr valE).tag = 1 ∨ (A.denoteExpr valE).tag = 2 ∨ (A.denoteExpr valE).tag = 3)
    (hvNoLp : exprHasLpBit m valE = false)
    (hvalInferEq : ∀ ty', Spec.HasType env [] (A.denoteExpr valE) (A.denoteExpr ty') → A.exprValid ty' → ty' = typeE)
    (hlpBuf : lpsLen.toNat = 0 ∨ (0x2C ≤ lpsOff.toNat ∧ lpsOff.toNat + lpsLen.toNat * 4 ≤ 0x32800000))
    (hAuxDisjExpr : ∀ e : UInt32, A.exprValid e → ∀ n ls, A.denoteExpr e = .const n ls →
      (m.read32 (exprAddr e + 12)).toNat = 0 ∨
      (m.read32 (exprAddr e + 8)).toNat + (m.read32 (exprAddr e + 12)).toNat * 4 ≤ 0x32800000)
    (hAuxDisjDecl : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat →
      let did' := m.read32 (envHtAddr slot)
      did' ≠ 0 →
        (m.read32 (declAddr did' + 12)).toNat = 0 ∨
        (m.read32 (declAddr did' + 8)).toNat + (m.read32 (declAddr did' + 12)).toNat * 4 ≤ 0x32800000)
    (hdidFreshSlot : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat → m.read32 (envHtAddr slot) ≠ g 5)
    (hgCntGt1 : ¬(g 5 + 1 ≤ 1))
    (hgCntBound : (g 5 + 1).toNat ≤ declMaxEntries)
    (hnoGrow : ¬(g 40 < 0xFFFFF ∧ g 40 >>> 1 < g 5 + 1))
    (hExec : byteExecRaw verticalEnv f rawBody_add_thm [name, lpsOff, lpsLen, typeE, valE] g m = some ([1], g', m')) :
    let lps := readU32ListFrom m lpsOff 0 lpsLen.toNat
    let d := VDecl.thm name lps (A.denoteExpr typeE) (A.denoteExpr valE)
    Spec.ValidDecl env d ∧
    (Spec.ValidEnv env → Spec.ValidEnv (d :: env)) ∧
    g' = setAt g 5 (g 5 + 1) ∧
    ∃ A' : ArenaValid m' g' (d :: env) [],
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel ∧
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr :=
  add_thm_f2_sound verticalEnv_extends whnf_eval_contract_discharged chk_decl_alloc_contract_discharged
    A hnameLt hgInit hclean60 htV htF1 htTag htNoLp htTyWhnf hvV hvF1 hvTag hvNoLp hvalInferEq
    hlpBuf hAuxDisjExpr hAuxDisjDecl hdidFreshSlot hgCntGt1 hgCntBound hnoGrow hExec


end VerticalSoundnessF2
