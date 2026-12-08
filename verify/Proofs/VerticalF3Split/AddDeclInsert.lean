import Proofs.VerticalF3Split.AddDeclPhases

namespace VerticalSoundnessF3

open Wasm Kernel Spec Generated.Vertical
open Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf Proofs.VerticalMid
open VerticalSoundness Proofs.VerticalF2 Proofs.VerticalF2Entry VerticalSoundnessF2

/-- Phase 4 of `$chk_add_decl`: `$env_insert(did)` + `mem[60] == 0` + full post-state preservation (Steps 9-10). -/
theorem eval_chk_add_decl_insert_finish_f3
    {envM : ModuleEnv} (hext : ExtendsVerticalEnv envM)
    {f8 : Nat} {loc6 : Nat → UInt32} {m m6 mS6 : ByteMem} {g gA : Nat → UInt32} {env : VEnv}
    (A : ArenaValid m g env []) (A6 : ArenaValid m6 g env [])
    {kind name lpsOff lpsLen typeE valE hints did : UInt32}
    {c : Control} {st' : ByteState}
    (hnameLt : name.toNat < 2097151)
    (hclean60 : m.read32 60 = 0)
    (htV : A.exprValid typeE)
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
    (hfreshName : VEnv.find? env name = none)
    (hA6eV : A6.exprValid = A.exprValid) (hA6eD : A6.denoteExpr = A.denoteExpr)
    (hA6lV : A6.lvlValid = A.lvlValid) (hA6lD : A6.denoteLevel = A.denoteLevel)
    (hmag6 : memAgreeOn m m6 0x2C 0x35000000)
    (hValid : Spec.ValidDecl env (mkDeclOfKind kind name (readU32ListFrom m lpsOff 0 lpsLen.toNat) (A.denoteExpr typeE) (A.denoteExpr valE) hints))
    (hdid0 : did ≠ 0) (hdidEq : did = g 5) (hdidLt : did.toNat < declMaxEntries)
    (hgA : gA = setAt g 5 (did + 1))
    (hm1Size : mS6.sizeBytes = m6.sizeBytes)
    (hm1Agree : ∀ a : UInt32, a.toNat < (declAddr did).toNat ∨ (declAddr did).toNat + 64 ≤ a.toNat →
      mS6.read8 a = m6.read8 a)
    (hdName : mS6.read32 (declAddr did + 4) = (mkDeclOfKind kind name (readU32ListFrom m lpsOff 0 lpsLen.toNat) (A.denoteExpr typeE) (A.denoteExpr valE) hints).name)
    (hdLpOff : mS6.read32 (declAddr did + 8) = lpsOff)
    (hdLpLen : mS6.read32 (declAddr did + 12) = lpsLen)
    (hdTy : mS6.read32 (declAddr did + 16) = typeE)
    (hdLpsEq : (mkDeclOfKind kind name (readU32ListFrom m lpsOff 0 lpsLen.toNat) (A.denoteExpr typeE) (A.denoteExpr valE) hints).lparams = readU32ListFrom m lpsOff 0 lpsLen.toNat)
    (hdTyEq : (mkDeclOfKind kind name (readU32ListFrom m lpsOff 0 lpsLen.toNat) (A.denoteExpr typeE) (A.denoteExpr valE) hints).type = A.denoteExpr typeE)
    (hdNameEq : (mkDeclOfKind kind name (readU32ListFrom m lpsOff 0 lpsLen.toNat) (A.denoteExpr typeE) (A.denoteExpr valE) hints).name = name)
    (hev : byteEvalInstrs envM f8 chkAddDeclInsertTailInstrs
      { locals := setAt (setAt loc6 9 did) 10 (declAddr did), globals := gA, mem := mS6, stack := [] } = .ok c st')
    (hstk : takeResults 1 st'.stack = some [1]) :
    let lps := readU32ListFrom m lpsOff 0 lpsLen.toNat
    let d := mkDeclOfKind kind name lps (A.denoteExpr typeE) (A.denoteExpr valE) hints
    Spec.ValidDecl env d ∧
    (Spec.ValidEnv env → Spec.ValidEnv (d :: env)) ∧
    st'.globals = setAt g 5 (g 5 + 1) ∧
    memAgreeOn m st'.mem 0x2C 0x32800000 ∧
    (∀ slot : UInt32, slot.toNat ≤ (g 40).toNat →
      st'.mem.read32 (envHtAddr slot) = m.read32 (envHtAddr slot) ∨
      st'.mem.read32 (envHtAddr slot) = g 5) ∧
    (∀ d' : UInt32, d'.toNat < declMaxEntries → d' ≠ g 5 → ∀ off : UInt32, off.toNat ≤ 28 →
      st'.mem.read32 (declAddr d' + off) = m.read32 (declAddr d' + off)) ∧
    st'.mem.read32 (declAddr (g 5) + 8) = lpsOff ∧
    st'.mem.read32 (declAddr (g 5) + 12) = lpsLen ∧
    ∃ A' : ArenaValid st'.mem st'.globals (d :: env) [],
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel ∧
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr := by
  intro lps d
  unfold chkAddDeclInsertTailInstrs at hev
  have henv233 : envM 224 = some { numParams := 1, numResults := 1, rawBytes := rawBody_env_insert } := by
    rw [hext 224 (by decide) (by decide)]; rfl
  have hda := declAddr_toNat did hdidLt
  have h8n : (8 : UInt32).toNat = 8 := rfl
  have h12n : (12 : UInt32).toNat = 12 := rfl
  -- Step 9: Call `$env_insert(did)` (233) -> `ArenaValid m2 g2 (d :: env) []` + slot/memory facts!
  obtain ⟨_, _, hev⟩ := step_localGet hev
  simp only [setAt, beq_iff_eq, show (9 : Nat) ≠ 10 by decide, beq_self_eq_true, ↓reduceIte] at hev
  obtain ⟨fcIns, _, _, _, resIns, _, ccIns, _, _, hpIns, hccIns, hcIns, htIns, hev⟩ :=
    step_call henv233 decode_env_insert hev
  simp only [popArgs] at hpIns; cases hpIns
  simp only [List.nil_append] at hcIns
  obtain ⟨insRes, rfl⟩ := takeResults_one_eq_some htIns
  obtain ⟨_, _, hev⟩ := step_i32Eqz hev
  by_cases hins0 : insRes = 0
  · subst hins0
    obtain ⟨_, _, _, _, _, _, hthZ, hrestZ⟩ := step_ifElse_true (by decide) hev
    obtain ⟨_, _, hthZ⟩ := step_i32Const hthZ
    obtain ⟨rfl, rfl⟩ := step_ret hthZ
    rcases hrestZ with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
    · cases h1
    · cases h1
    · cases h1
    · have h01 : (0 : UInt32) = 1 := (by simpa [takeResults] using hstk); cases h01
  · have hinsF : (boolToU32 (insRes == 0) != 0) = false := by rw [beq_false_of_ne hins0]; decide
    obtain ⟨_, _, hev⟩ := step_ifElse_false_empty hinsF hev
    have hdidFresh6 : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat → m6.read32 (envHtAddr slot) ≠ did := by
      intro slot hs
      have hlt := Nat.le_trans hs A.env_mask_bound
      have hea := envHtAddr_toNat slot hlt
      have heq := (read32_eq_of_memAgreeOn hmag6 (c := envHtAddr slot) (by omega) (by omega) (by omega)).symm
      rw [heq, hdidEq]; exact hdidFreshSlot slot hs
    have hAuxE6 : ∀ e : UInt32, A6.exprValid e → ∀ n ls, A6.denoteExpr e = .const n ls →
        (m6.read32 (exprAddr e + 12)).toNat = 0 ∨
        (m6.read32 (exprAddr e + 8)).toNat + (m6.read32 (exprAddr e + 12)).toNat * 4 ≤ 0x32800000 := by
      intro e he n ls hde
      rw [hA6eV] at he; rw [hA6eD] at hde
      have hlt := A.expr_valid_lt e he
      have hea := exprAddr_toNat e hlt
      have h8eq : (exprAddr e + 8).toNat = (exprAddr e).toNat + 8 := by
        rw [UInt32.toNat_add, hea, h8n]; unfold exprMaxEntries at hlt; exact Nat.mod_eq_of_lt (by omega)
      have h12eq : (exprAddr e + 12).toNat = (exprAddr e).toNat + 12 := by
        rw [UInt32.toNat_add, hea, h12n]; unfold exprMaxEntries at hlt; exact Nat.mod_eq_of_lt (by omega)
      have hr8 : m6.read32 (exprAddr e + 8) = m.read32 (exprAddr e + 8) :=
        (read32_eq_of_memAgreeOn hmag6 (c := exprAddr e + 8) (by omega) (by unfold exprMaxEntries at hlt; omega) (by unfold exprMaxEntries at hlt; omega)).symm
      have hr12 : m6.read32 (exprAddr e + 12) = m.read32 (exprAddr e + 12) :=
        (read32_eq_of_memAgreeOn hmag6 (c := exprAddr e + 12) (by omega) (by unfold exprMaxEntries at hlt; omega) (by unfold exprMaxEntries at hlt; omega)).symm
      rw [hr8, hr12]; exact hAuxDisjExpr e he n ls hde
    have hAuxD6 : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat →
        let did' := m6.read32 (envHtAddr slot)
        did' ≠ 0 →
          (m6.read32 (declAddr did' + 12)).toNat = 0 ∨
          (m6.read32 (declAddr did' + 8)).toNat + (m6.read32 (declAddr did' + 12)).toNat * 4 ≤ 0x32800000 := by
      intro slot hs
      have hlt := Nat.le_trans hs A.env_mask_bound
      have hea := envHtAddr_toNat slot hlt
      have heq := (read32_eq_of_memAgreeOn hmag6 (c := envHtAddr slot) (by omega) (by omega) (by omega)).symm
      dsimp only; rw [heq]; intro hne
      have hdlt := (A.env_ht_sound slot hs hne).1
      have hda' := declAddr_toNat _ hdlt
      have h8eq : (declAddr (m.read32 (envHtAddr slot)) + 8).toNat = (declAddr (m.read32 (envHtAddr slot))).toNat + 8 := by
        rw [UInt32.toNat_add, hda', h8n]; unfold declMaxEntries at hdlt; exact Nat.mod_eq_of_lt (by omega)
      have h12eq : (declAddr (m.read32 (envHtAddr slot)) + 12).toNat = (declAddr (m.read32 (envHtAddr slot))).toNat + 12 := by
        rw [UInt32.toNat_add, hda', h12n]; unfold declMaxEntries at hdlt; exact Nat.mod_eq_of_lt (by omega)
      have hr8 : m6.read32 (declAddr (m.read32 (envHtAddr slot)) + 8) = m.read32 (declAddr (m.read32 (envHtAddr slot)) + 8) :=
        (read32_eq_of_memAgreeOn hmag6 (c := declAddr _ + 8) (by omega) (by unfold declMaxEntries at hdlt; omega) (by unfold declMaxEntries at hdlt; omega)).symm
      have hr12 : m6.read32 (declAddr (m.read32 (envHtAddr slot)) + 12) = m.read32 (declAddr (m.read32 (envHtAddr slot)) + 12) :=
        (read32_eq_of_memAgreeOn hmag6 (c := declAddr _ + 12) (by omega) (by unfold declMaxEntries at hdlt; omega) (by unfold declMaxEntries at hdlt; omega)).symm
      rw [hr8, hr12]; exact hAuxDisjDecl slot hs hne
    have hdLpList : d.lparams.length = 0 ∨
        (0x2C ≤ (mS6.read32 (declAddr did + 8)).toNat ∧
         (mS6.read32 (declAddr did + 8)).toNat + d.lparams.length * 4 ≤ 0x32800000 ∧
         readU32ListFrom mS6 (mS6.read32 (declAddr did + 8)) 0 d.lparams.length = d.lparams) := by
      rw [hdLpOff, hdLpsEq]
      have hlenEq : lps.length = lpsLen.toNat := readU32ListFrom_length m lpsOff 0 lpsLen.toNat
      rw [hlenEq]
      rcases hlpBuf with h0 | ⟨hlo, hhi⟩
      · exact Or.inl h0
      · refine Or.inr ⟨hlo, hhi, ?_⟩
        have hagBuf : memAgreeOn mS6 m 0x2C 0x32800000 := fun a ha1 ha2 => by
          have h1 := hm1Agree a (Or.inl (by omega))
          have h2 := (hmag6 a ha1 (by omega)).symm
          exact h1.trans h2
        exact readU32ListFrom_eq_of_memAgreeOn hagBuf 0 lpsLen.toNat hlo hhi (by decide)
    obtain ⟨hgIns, hmagIns, A2, hA2lV, hA2lD, hA2eV, hA2eD⟩ :=
      eval_env_insert_preserves_arena
        (hext 4 (by decide) (by decide)) (hext 213 (by decide) (by decide)) (hext 214 (by decide) (by decide))
        A6 hdid0 hdidLt hdidFresh6 (by rw [hdNameEq]; exact hfreshName) (by rw [hdNameEq]; exact hnameLt)
        hm1Size hm1Agree hdName
        (by rw [hdLpLen, hdLpsEq]; exact (readU32ListFrom_length m lpsOff 0 lpsLen.toNat).symm)
        hdLpList hAuxE6 hAuxD6
        (by rw [hdTy, hA6eV]; exact htV)
        (by rw [hdTy, hA6eD, hdTyEq])
        hgA (by rw [hgA, hdidEq]; simp only [setAt, beq_self_eq_true, ↓reduceIte]; exact hgCntGt1)
        (by rw [hgA, hdidEq]; simp only [setAt, beq_self_eq_true, ↓reduceIte]; exact hgCntBound)
        (by rw [hgA, hdidEq]; simp only [setAt, beq_self_eq_true, beq_iff_eq, show (40 : Nat) ≠ 5 by decide, ↓reduceIte]; exact hnoGrow)
        hccIns hins0 hcIns htIns
    -- Also extract the exact `store32` slot from `$env_insert` for inductive state preservation!
    obtain ⟨slotStar, hslotStarLe, hstSlotStar⟩ :=
      eval_env_insert_store_slot
        (hext 4 (by decide) (by decide)) (hext 213 (by decide) (by decide)) (hext 214 (by decide) (by decide))
        (by rw [hgA]; simp only [setAt, beq_iff_eq, show (40 : Nat) ≠ 5 by decide, ↓reduceIte]; exact A.env_mask_bound)
        hdName
        (by rw [hgA, hdidEq]; simp only [setAt, beq_self_eq_true, ↓reduceIte]; exact hgCntGt1)
        (by rw [hgA, hdidEq]; simp only [setAt, beq_self_eq_true, beq_iff_eq, show (40 : Nat) ≠ 5 by decide, ↓reduceIte]; exact hnoGrow)
        hccIns hins0 hcIns htIns
    have hslotStarBound : slotStar.toNat ≤ 0x1FFFFF := Nat.le_trans hslotStarLe
      (by rw [hgA]; simp only [setAt, beq_iff_eq, show (40 : Nat) ≠ 5 by decide, ↓reduceIte]; exact A.env_mask_bound)
    have hslotStarAddr := envHtAddr_toNat slotStar hslotStarBound
    have hnwStar : (envHtAddr slotStar).toNat + 4 ≤ 2 ^ 32 := by omega
    -- Step 10: Check `mem[60] == 0` -> returns `[1]`!
    obtain ⟨_, _, hev⟩ := step_i32Const hev
    obtain ⟨_, ea60, _, hea60, hev⟩ := step_i32Load hev
    have hea60Eq : ea60 = 60 := by rw [effectiveAddr_zero] at hea60; exact Option.some.inj hea60.symm
    rw [hea60Eq] at hev
    have h60_0 : resIns.mem.read32 60 = 0 := by
      have h60_6 : m6.read32 60 = m.read32 60 :=
        (read32_eq_of_memAgreeOn hmag6 (c := 60) (by decide) (by decide) (by decide)).symm
      have h60_ins : resIns.mem.read32 60 = m6.read32 60 :=
        (read32_eq_of_memAgreeOn hmagIns (c := 60) (by decide) (by decide) (by decide)).symm
      rw [h60_ins, h60_6, hclean60]
    rw [h60_0] at hev
    obtain ⟨_, _, hev⟩ := step_ifElse_false_empty (by decide) hev
    obtain ⟨_, _, hev⟩ := step_i32Const hev
    obtain ⟨_, rfl⟩ := step_nil hev
    -- Derive the exact post-state slot & decl-arena preservation facts!
    have hmagDecl : memAgreeOn mS6 resIns.mem 0x32800000 0x34800000 := fun a ha1 ha2 =>
      (ByteMem.read8_store32_disjoint hstSlotStar hnwStar (Or.inl (by omega))).symm
    have hslotPres : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat →
        resIns.mem.read32 (envHtAddr slot) = m.read32 (envHtAddr slot) ∨
        resIns.mem.read32 (envHtAddr slot) = g 5 := by
      intro slot hs
      by_cases hse : slot = slotStar
      · subst hse
        exact Or.inr (by rw [ByteMem.read32_store32_same hstSlotStar hnwStar, hdidEq])
      · left
        have hslt := Nat.le_trans hs A.env_mask_bound
        have hsa := envHtAddr_toNat slot hslt
        have hneNat : slot.toNat ≠ slotStar.toNat := fun h => hse (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))
        have hdisj : (envHtAddr slot).toNat + 4 ≤ (envHtAddr slotStar).toNat ∨
            (envHtAddr slotStar).toNat + 4 ≤ (envHtAddr slot).toNat := by omega
        have hs1 : (envHtAddr slot + 1).toNat = (envHtAddr slot).toNat + 1 := by
          rw [UInt32.toNat_add]; have : (1 : UInt32).toNat = 1 := rfl; omega
        have hs2 : (envHtAddr slot + 2).toNat = (envHtAddr slot).toNat + 2 := by
          rw [UInt32.toNat_add]; have : (2 : UInt32).toNat = 2 := rfl; omega
        have hs3 : (envHtAddr slot + 3).toNat = (envHtAddr slot).toNat + 3 := by
          rw [UInt32.toNat_add]; have : (3 : UInt32).toNat = 3 := rfl; omega
        have h1 : resIns.mem.read32 (envHtAddr slot) = mS6.read32 (envHtAddr slot) := by
          apply ByteMem.read32_eq_of_read8_eq <;>
            exact ByteMem.read8_store32_disjoint hstSlotStar hnwStar (by omega)
        have h2 : mS6.read32 (envHtAddr slot) = m6.read32 (envHtAddr slot) := by
          apply ByteMem.read32_eq_of_read8_eq <;>
            exact hm1Agree _ (Or.inr (by unfold declMaxEntries at hdidLt; omega))
        have h3 : m6.read32 (envHtAddr slot) = m.read32 (envHtAddr slot) :=
          (read32_eq_of_memAgreeOn hmag6 (c := envHtAddr slot) (by omega) (by omega) (by omega)).symm
        rw [h1, h2, h3]
    have hdeclOther : ∀ d' : UInt32, d'.toNat < declMaxEntries → d' ≠ g 5 → ∀ off : UInt32, off.toNat ≤ 28 →
        resIns.mem.read32 (declAddr d' + off) = m.read32 (declAddr d' + off) := by
      intro d' hd' hne off hoff
      have hda' := declAddr_toNat d' hd'
      have hsum : (declAddr d' + off).toNat = 0x32800000 + d'.toNat * 64 + off.toNat := by
        rw [UInt32.toNat_add, hda']; unfold declMaxEntries at hd'; omega
      have h1 : resIns.mem.read32 (declAddr d' + off) = mS6.read32 (declAddr d' + off) :=
        (read32_eq_of_memAgreeOn hmagDecl (by omega) (by unfold declMaxEntries at hd'; omega)
          (by unfold declMaxEntries at hd'; omega)).symm
      have hneNat : d'.toNat ≠ did.toNat := fun h => by
        rw [hdidEq] at h; exact hne (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))
      have hd1 : (declAddr d' + off + 1).toNat = (declAddr d' + off).toNat + 1 := by
        rw [UInt32.toNat_add]; have : (1 : UInt32).toNat = 1 := rfl; unfold declMaxEntries at hd'; omega
      have hd2 : (declAddr d' + off + 2).toNat = (declAddr d' + off).toNat + 2 := by
        rw [UInt32.toNat_add]; have : (2 : UInt32).toNat = 2 := rfl; unfold declMaxEntries at hd'; omega
      have hd3 : (declAddr d' + off + 3).toNat = (declAddr d' + off).toNat + 3 := by
        rw [UInt32.toNat_add]; have : (3 : UInt32).toNat = 3 := rfl; unfold declMaxEntries at hd'; omega
      have h2 : mS6.read32 (declAddr d' + off) = m6.read32 (declAddr d' + off) := by
        apply ByteMem.read32_eq_of_read8_eq <;> exact hm1Agree _ (by omega)
      have h3 : m6.read32 (declAddr d' + off) = m.read32 (declAddr d' + off) :=
        (read32_eq_of_memAgreeOn hmag6 (by omega) (by unfold declMaxEntries at hd'; omega)
          (by unfold declMaxEntries at hd'; omega)).symm
      rw [h1, h2, h3]
    have hnewLpOff : resIns.mem.read32 (declAddr (g 5) + 8) = lpsOff := by
      rw [← hdidEq]
      have h8eq : (declAddr did + 8).toNat = (declAddr did).toNat + 8 := by
        rw [UInt32.toNat_add, hda, h8n]; unfold declMaxEntries at hdidLt; exact Nat.mod_eq_of_lt (by omega)
      rw [(read32_eq_of_memAgreeOn hmagDecl (by omega) (by unfold declMaxEntries at hdidLt; omega)
        (by unfold declMaxEntries at hdidLt; omega)).symm, hdLpOff]
    have hnewLpLen : resIns.mem.read32 (declAddr (g 5) + 12) = lpsLen := by
      rw [← hdidEq]
      have h12eq : (declAddr did + 12).toNat = (declAddr did).toNat + 12 := by
        rw [UInt32.toNat_add, hda, h12n]; unfold declMaxEntries at hdidLt; exact Nat.mod_eq_of_lt (by omega)
      rw [(read32_eq_of_memAgreeOn hmagDecl (by omega) (by unfold declMaxEntries at hdidLt; omega)
        (by unfold declMaxEntries at hdidLt; omega)).symm, hdLpLen]
    exact ⟨hValid, fun hEnv => Spec.ValidEnv.cons hEnv hValid,
      hgIns.trans (by rw [hgA, hdidEq]),
      memAgreeOn_trans (fun a h1 h2 => hmag6 a h1 (by omega)) hmagIns,
      hslotPres, hdeclOther, hnewLpOff, hnewLpLen,
      A2, hA2lV.trans hA6lV, hA2lD.trans hA6lD, hA2eV.trans hA6eV, hA2eD.trans hA6eD⟩

end VerticalSoundnessF3
