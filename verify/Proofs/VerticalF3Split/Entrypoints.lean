import Proofs.VerticalF3Split.AddDecl

namespace VerticalSoundnessF3

open Wasm Kernel Spec Generated.Vertical
open Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf Proofs.VerticalMid
open VerticalSoundness Proofs.VerticalF2 VerticalSoundnessF2
open Proofs.VerticalF3

/--
  **Flagship Theorem F3-11 (`add_axiom_f3_sound`)**:
  Executing real Wasm32 `$add_axiom` (func 258) on ANY Fragment F3 axiom type
  ⇒ `Spec.ValidDecl env (.axiom ...)`, `Spec.ValidEnv (ax :: env)`, AND `ArenaValid` preserved!
-/
theorem add_axiom_f3_sound
    {envM : ModuleEnv} (hext : ExtendsVerticalEnv envM) (hc : F3Contracts envM)
    {f : Nat} {m m' : ByteMem} {g g' : Nat → UInt32} {env : VEnv}
    (A : ArenaValid m g env [])
    {name lpsOff lpsLen typeE : UInt32}
    (hnameLt : name.toNat < 2097151)
    (hgInit : 1 < (g 5).toNat ∨ g 40 = 65535)
    (hclean60 : m.read32 60 = 0)
    (htV : A.exprValid typeE) (htF3 : FragmentF3 A typeE)
    (htTyWhnf : ∀ ty, Spec.HasType env [] (A.denoteExpr typeE) (A.denoteExpr ty) →
      A.exprValid ty → Proofs.DeclAlloc.WhnfFastPath (A.denoteExpr ty))
    (htNoLp : exprHasLpBit m typeE = false)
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
  obtain ⟨hV, hVE, hgE, _, _, _, _, _, hA'⟩ :=
    eval_chk_add_decl_f3_sound hext hc A (Or.inl rfl) hnameLt hgInit hclean60
      htV htF3 htTyWhnf htNoLp (fun h => absurd rfl h) hlpBuf hAuxDisjExpr hAuxDisjDecl
      hdidFreshSlot hgCntGt1 hgCntBound hnoGrow hcC htC
  exact ⟨hV, hVE, hgE, hA'⟩

/--
  **Flagship Theorem F3-12 (`add_def_f3_sound`)**:
  Executing real Wasm32 `$add_def` (func 259) on ANY Fragment F3 definition
  ⇒ `Spec.ValidDecl env (.defn ...)`, `Spec.ValidEnv (d :: env)`, AND `ArenaValid` preserved!
-/
theorem add_def_f3_sound
    {envM : ModuleEnv} (hext : ExtendsVerticalEnv envM) (hc : F3Contracts envM)
    {f : Nat} {m m' : ByteMem} {g g' : Nat → UInt32} {env : VEnv}
    (A : ArenaValid m g env [])
    {name lpsOff lpsLen typeE valE hints : UInt32}
    (hnameLt : name.toNat < 2097151)
    (hgInit : 1 < (g 5).toNat ∨ g 40 = 65535)
    (hclean60 : m.read32 60 = 0)
    (htV : A.exprValid typeE) (htF3 : FragmentF3 A typeE)
    (htTyWhnf : ∀ ty, Spec.HasType env [] (A.denoteExpr typeE) (A.denoteExpr ty) →
      A.exprValid ty → Proofs.DeclAlloc.WhnfFastPath (A.denoteExpr ty))
    (htNoLp : exprHasLpBit m typeE = false)
    (hvV : A.exprValid valE) (hvF3 : FragmentF3 A valE)
    (hvNoLp : exprHasLpBit m valE = false)
    (hnotPair : (A.denoteExpr valE).tag ≠ 5 ∨ (A.denoteExpr typeE).tag ≠ 6)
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
  obtain ⟨hV, hVE, hgE, _, _, _, _, _, hA'⟩ :=
    eval_chk_add_decl_f3_sound hext hc A (Or.inr (Or.inl rfl)) hnameLt hgInit hclean60
      htV htF3 htTyWhnf htNoLp (fun _ => ⟨hvV, hvF3, hvNoLp, hnotPair⟩) hlpBuf hAuxDisjExpr hAuxDisjDecl
      hdidFreshSlot hgCntGt1 hgCntBound hnoGrow hcC htC
  exact ⟨hV, hVE, hgE, hA'⟩

/--
  **Flagship Theorem F3-13 (`add_thm_f3_sound`)**:
  Executing real Wasm32 `$add_thm` (func 260) on ANY Fragment F3 theorem
  ⇒ `Spec.ValidDecl env (.thm ...)` (including `Prop` check!), `Spec.ValidEnv (d :: env)`,
  AND `ArenaValid` preserved!
-/
theorem add_thm_f3_sound
    {envM : ModuleEnv} (hext : ExtendsVerticalEnv envM) (hc : F3Contracts envM)
    {f : Nat} {m m' : ByteMem} {g g' : Nat → UInt32} {env : VEnv}
    (A : ArenaValid m g env [])
    {name lpsOff lpsLen typeE valE : UInt32}
    (hnameLt : name.toNat < 2097151)
    (hgInit : 1 < (g 5).toNat ∨ g 40 = 65535)
    (hclean60 : m.read32 60 = 0)
    (htV : A.exprValid typeE) (htF3 : FragmentF3 A typeE)
    (htTyWhnf : ∀ ty, Spec.HasType env [] (A.denoteExpr typeE) (A.denoteExpr ty) →
      A.exprValid ty → Proofs.DeclAlloc.WhnfFastPath (A.denoteExpr ty))
    (htNoLp : exprHasLpBit m typeE = false)
    (hvV : A.exprValid valE) (hvF3 : FragmentF3 A valE)
    (hvNoLp : exprHasLpBit m valE = false)
    (hnotPair : (A.denoteExpr valE).tag ≠ 5 ∨ (A.denoteExpr typeE).tag ≠ 6)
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
  obtain ⟨hV, hVE, hgE, _, _, _, _, _, hA'⟩ :=
    eval_chk_add_decl_f3_sound hext hc A (Or.inr (Or.inr ⟨rfl, rfl⟩)) hnameLt hgInit hclean60
      htV htF3 htTyWhnf htNoLp (fun _ => ⟨hvV, hvF3, hvNoLp, hnotPair⟩) hlpBuf hAuxDisjExpr hAuxDisjDecl
      hdidFreshSlot hgCntGt1 hgCntBound hnoGrow hcC htC
  exact ⟨hV, hVE, hgE, hA'⟩


end VerticalSoundnessF3
