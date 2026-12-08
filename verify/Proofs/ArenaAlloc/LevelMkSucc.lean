import Proofs.ArenaAlloc.LevelIntern

namespace Proofs.ArenaAlloc

open Wasm Kernel Spec Generated.Vertical Proofs.ByteSteps Proofs.VerticalCore Proofs.VerticalMid

theorem level_intern_miss_sound {fuel : Nat} {m m' : ByteMem} {g g' : Nat → UInt32}
    {env : VEnv} {lctx : VLctx} (A : ArenaValid m g env lctx)
    {tag a b : UInt32} {rets : List UInt32} {newLvl : VLevel}
    (hspec : ValidNewLevel A tag a b newLvl)
    (hmiss : levelInternMiss m g tag a b)
    (hidLt : (g 2).toNat < Kernel.levelMaxEntries)
    (hnoRehash : ((g 2 + 1) <<< 1) < g 18)
    (hconstList : ∀ e, A.exprValid e → ∀ n ls, A.denoteExpr e = .const n ls →
      let bOff := m.read32 (exprAddr e + 8)
      let cLen := m.read32 (exprAddr e + 12)
      cLen.toNat = 0 ∨
        (0x06800000 ≤ bOff.toNat ∧ bOff.toNat + cLen.toNat * 4 ≤ 0x36000000 ∧
         ∀ l ∈ readU32ListFrom m bOff 0 cLen.toNat, l ≠ g 2))
    (hdeclList : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat →
      let did := m.read32 (envHtAddr slot)
      did ≠ 0 →
        let daddr := declAddr did
        let off := m.read32 (daddr + 8)
        let len := (m.read32 (daddr + 12)).toNat
        len = 0 ∨ (0x06800000 ≤ off.toNat ∧ off.toNat + len * 4 ≤ 0x36000000))
    (hSortL1Fresh : (g 2).toNat < 256 →
      (m.read32 (sortL1Addr (g 2)) == 1 || m.read32 (sortL1Addr (g 2)) == (g 14 <<< 1)) = false)
    (hExec : byteExecRaw verticalEnv fuel rawBody_level_intern [tag, a, b] g m =
               some (rets, g', m')) :
    rets = [g 2] ∧ g' = setAt g 2 (g 2 + 1) ∧
    ∃ A' : ArenaValid m' g' env lctx,
      A'.lvlValid (g 2) ∧ A'.denoteLevel (g 2) = newLvl ∧
      (∀ l, A.lvlValid l → A'.lvlValid l ∧ A'.denoteLevel l = A.denoteLevel l) ∧
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr := by
  obtain ⟨k, hpre, hzeroK⟩ := hmiss
  obtain ⟨c, st', hc, heval, hstk, hglb, hmem⟩ := byteExecRaw_inv decode_level_intern_full hExec
  -- Step 1: two calls to `$hash_mix` (func 20)
  obtain ⟨fuel, _, heval⟩ := step_localGet heval
  obtain ⟨fuel, _, heval⟩ := step_localGet heval
  have hhmEnv : verticalEnv 20 = some { numParams := 2, numResults := 1, rawBytes := rawBody_hash_mix } := rfl
  obtain ⟨fc1, f1, args1, cs1, resSt1, ret1, cc1, _, _, hpop1, _, hcall1, htake1, heval⟩ :=
    step_call hhmEnv decode_hash_mix heval
  simp only [popArgs, initLocals, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hpop1
  cases hpop1
  obtain ⟨_, hstk1, hglb1, hmem1⟩ := eval_hash_mix_exact hcall1
  rw [hstk1] at htake1; simp only [takeResults] at htake1; cases htake1
  rw [hglb1, hmem1] at heval; dsimp only [List.append] at heval
  obtain ⟨f1, _, heval⟩ := step_localSet heval
  generalize hlocs1 : setAt (initLocals [tag, a, b]) 3 (hashMixVal tag a) = locs1 at heval
  obtain ⟨f1, _, heval⟩ := step_localGet heval
  obtain ⟨f1, _, heval⟩ := step_localGet heval
  have hl1_3 : locs1 3 = hashMixVal tag a := by rw [← hlocs1]; simp [setAt]
  have hl1_2 : locs1 2 = b := by rw [← hlocs1]; simp [setAt, initLocals]
  rw [hl1_3, hl1_2] at heval
  obtain ⟨fc2, f2, args2, cs2, resSt2, ret2, cc2, _, _, hpop2, _, hcall2, htake2, heval⟩ :=
    step_call hhmEnv decode_hash_mix heval
  simp only [popArgs] at hpop2; cases hpop2
  obtain ⟨_, hstk2, hglb2, hmem2⟩ := eval_hash_mix_exact hcall2
  rw [hstk2] at htake2; simp only [takeResults] at htake2; cases htake2
  rw [hglb2, hmem2] at heval; dsimp only [List.append] at heval
  obtain ⟨f2, _, heval⟩ := step_localSet heval
  let hval := hashMixVal (hashMixVal tag a) b
  generalize hlocs2 : setAt locs1 3 hval = locs2 at heval
  obtain ⟨f2, _, heval⟩ := step_globalGet heval
  obtain ⟨f2, _, heval⟩ := step_localSet heval
  generalize hlocs3 : setAt locs2 4 (g 18) = locs3 at heval
  obtain ⟨f2, _, heval⟩ := step_localGet heval
  obtain ⟨f2, _, heval⟩ := step_localGet heval
  have hl3_3 : locs3 3 = hval := by rw [← hlocs3, ← hlocs2]; simp [setAt]
  have hl3_4 : locs3 4 = g 18 := by rw [← hlocs3]; simp [setAt]
  rw [hl3_3, hl3_4] at heval
  obtain ⟨f2, _, heval⟩ := step_i32And heval
  obtain ⟨f2, _, heval⟩ := step_localSet heval
  let s0 := hval &&& g 18
  generalize hlocs4 : setAt locs3 5 s0 = locs4 at heval
  obtain ⟨f2, _, heval⟩ := step_localGet heval
  have hl4_5 : locs4 5 = s0 := by rw [← hlocs4]; simp [setAt]
  rw [hl4_5] at heval
  obtain ⟨f2, _, heval⟩ := step_i32Const heval
  obtain ⟨f2, _, heval⟩ := step_i32Eq heval
  obtain ⟨fw, fLoop, cw, stW, _, _, hbrW, hcontW⟩ := step_ifElse heval
  have hInitSlot : ∃ locs5 : Nat → UInt32,
      cw = .normal ∧ stW = { locals := locs5, globals := g, mem := m, stack := [] } ∧
      locs5 0 = tag ∧ locs5 1 = a ∧ locs5 2 = b ∧
      locs5 4 = g 18 ∧ locs5 5 = levelProbeChain g tag a b 0 := by
    by_cases hwrap : (s0 == 0x1FFFFF) = true
    · simp only [hwrap, boolToU32, show ((1 : UInt32) != 0) = true by decide, ↓reduceIte] at hbrW
      obtain ⟨fw, _, hbrW⟩ := step_i32Const hbrW
      obtain ⟨fw, _, hbrW⟩ := step_localSet hbrW
      obtain ⟨hcw, hstWEq⟩ := step_nil hbrW
      refine ⟨setAt locs4 5 0, hcw, hstWEq, ?_, ?_, ?_, ?_, ?_⟩
      · rw [← hlocs4, ← hlocs3, ← hlocs2, ← hlocs1]; simp [setAt, initLocals]
      · rw [← hlocs4, ← hlocs3, ← hlocs2, ← hlocs1]; simp [setAt, initLocals]
      · rw [← hlocs4, ← hlocs3, ← hlocs2, ← hlocs1]; simp [setAt, initLocals]
      · rw [← hlocs4]; simp [setAt, hl3_4]
      · simp [setAt, levelProbeChain, levelHashSlot, s0, hval, hwrap]
    · have hwf : (s0 == 0x1FFFFF) = false := Bool.eq_false_iff.mpr hwrap
      simp only [hwf, boolToU32] at hbrW
      obtain ⟨hcw, hstWEq⟩ := step_nil hbrW
      refine ⟨locs4, hcw, hstWEq, ?_, ?_, ?_, ?_, ?_⟩
      · rw [← hlocs4, ← hlocs3, ← hlocs2, ← hlocs1]; simp [setAt, initLocals]
      · rw [← hlocs4, ← hlocs3, ← hlocs2, ← hlocs1]; simp [setAt, initLocals]
      · rw [← hlocs4, ← hlocs3, ← hlocs2, ← hlocs1]; simp [setAt, initLocals]
      · rw [← hlocs4]; simp [setAt, hl3_4]
      · rw [← hlocs4]; simp [setAt, levelProbeChain, levelHashSlot, s0, hval, hwf]
  obtain ⟨locs5, hcw, hstWEq, h5_0, h5_1, h5_2, h5_4, h5_5⟩ := hInitSlot
  have heval := ifElse_normal hcw hcontW
  rw [hstWEq] at heval
  obtain ⟨fL, fAfter, cL, stL, _, _, hloop, hcontL⟩ := step_loop_head heval
  obtain ⟨hcL, hstkL, hglbL, m1, m2, m3, m4, m5, hpVal, hVal, h1, h2, h3, h4, h5, h6, hhp⟩ :=
    eval_level_intern_miss_loop A tag a b hspec k hpre hzeroK hidLt hnoRehash
      fL 0 (Nat.zero_le k) locs5 cL stL h5_0 h5_1 h5_2 h5_4 h5_5 hloop
  rcases hcontL with ⟨hnorm, _⟩ | ⟨_, hcEq, hstEq⟩
  · cases hcL ▸ hnorm
  · subst hcEq; subst hstEq
    rw [hstkL] at hstk; subst hstk
    rw [hglbL] at hglb; subst hglb
    rw [hmem] at h6
    -- Now establish all disjointness & postcondition properties for `ArenaValid.extendLevel`!
    have hidLt' : (g 2).toNat < 1048574 := hidLt
    have hslotLe : (levelProbeChain g tag a b k).toNat ≤ (g 18).toNat := levelProbeChain_le g tag a b k
    have hslotMax : (levelProbeChain g tag a b k).toNat ≤ 0x1FFFFF := Nat.le_trans hslotLe A.lvl_ht_mask_le
    have hidAddr := levelAddr_toNat (g 2) hidLt
    have hhtAddr := lvlHtAddr_toNat (levelProbeChain g tag a b k) hslotMax
    have hid4 : (levelAddr (g 2) + 4).toNat = 0x05000000 + (g 2).toNat * 16 + 4 := by
      rw [UInt32.toNat_add, hidAddr]; have : (4 : UInt32).toNat = 4 := rfl; omega
    have hid8 : (levelAddr (g 2) + 8).toNat = 0x05000000 + (g 2).toNat * 16 + 8 := by
      rw [UInt32.toNat_add, hidAddr]; have : (8 : UInt32).toNat = 8 := rfl; omega
    have hid12 : (levelAddr (g 2) + 12).toNat = 0x05000000 + (g 2).toNat * 16 + 12 := by
      rw [UInt32.toNat_add, hidAddr]; have : (12 : UInt32).toNat = 12 := rfl; omega
    have hidHp : ((0x37400000 : UInt32) + g 2).toNat = 0x37400000 + (g 2).toNat := by
      rw [UInt32.toNat_add]; have hb : (0x37400000 : UInt32).toNat = 0x37400000 := by decide
      rw [hb]; omega
    have hagreeDisj : ∀ lo hi : Nat,
        ((levelAddr (g 2)).toNat + 16 ≤ lo ∨ hi ≤ (levelAddr (g 2)).toNat) →
        (0x37400000 + (g 2).toNat < lo ∨ hi ≤ 0x37400000 + (g 2).toNat) →
        ((lvlHtAddr (levelProbeChain g tag a b k)).toNat + 4 ≤ lo ∨ hi ≤ (lvlHtAddr (levelProbeChain g tag a b k)).toNat) →
        memAgreeOn m m' lo hi := by
      intro lo hi hdL hdHp hdHt
      have h01 := memAgreeOn_store32_disjoint (lo := lo) (hi := hi) h1 (by omega) (by omega)
      have h12 := memAgreeOn_store32_disjoint (lo := lo) (hi := hi) h2 (by omega) (by omega)
      have h23 := memAgreeOn_store32_disjoint (lo := lo) (hi := hi) h3 (by omega) (by omega)
      have h34 := memAgreeOn_store32_disjoint (lo := lo) (hi := hi) h4 (by omega) (by omega)
      have h45 := memAgreeOn_store8_disjoint (lo := lo) (hi := hi) h5 (by omega)
      have h56 := memAgreeOn_store32_disjoint (lo := lo) (hi := hi) h6 (by omega) (by omega)
      exact memAgreeOn_trans h01 (memAgreeOn_trans h12 (memAgreeOn_trans h23
        (memAgreeOn_trans h34 (memAgreeOn_trans h45 h56))))
    have hpostHt : memAgreeOn m m' 0x06800000 0x37400000 :=
      hagreeDisj 0x06800000 0x37400000 (by omega) (by omega) (by omega)
    have hsz : m'.sizeBytes = m.sizeBytes := by
      rw [store32_sizeBytes h6, store8_sizeBytes h5, store32_sizeBytes h4,
          store32_sizeBytes h3, store32_sizeBytes h2, store32_sizeBytes h1]
    have hNewTag : m'.read32 (levelAddr (g 2)) = tag := by
      have hdisj : memAgreeOn m1 m' (levelAddr (g 2)).toNat ((levelAddr (g 2)).toNat + 4) := by
        have h12 := memAgreeOn_store32_disjoint (lo := (levelAddr (g 2)).toNat) (hi := (levelAddr (g 2)).toNat + 4) h2 (by omega) (by omega)
        have h23 := memAgreeOn_store32_disjoint (lo := (levelAddr (g 2)).toNat) (hi := (levelAddr (g 2)).toNat + 4) h3 (by omega) (by omega)
        have h34 := memAgreeOn_store32_disjoint (lo := (levelAddr (g 2)).toNat) (hi := (levelAddr (g 2)).toNat + 4) h4 (by omega) (by omega)
        have h45 := memAgreeOn_store8_disjoint (lo := (levelAddr (g 2)).toNat) (hi := (levelAddr (g 2)).toNat + 4) h5 (by omega)
        have h56 := memAgreeOn_store32_disjoint (lo := (levelAddr (g 2)).toNat) (hi := (levelAddr (g 2)).toNat + 4) h6 (by omega) (by omega)
        exact memAgreeOn_trans h12 (memAgreeOn_trans h23 (memAgreeOn_trans h34 (memAgreeOn_trans h45 h56)))
      rw [← read32_eq_of_memAgreeOn hdisj (Nat.le_refl _) (Nat.le_refl _) (by omega)]
      exact read32_store32_self' h1 (by omega)
    have hNewA : m'.read32 (levelAddr (g 2) + 4) = a := by
      have hdisj : memAgreeOn m2 m' (levelAddr (g 2) + 4).toNat ((levelAddr (g 2) + 4).toNat + 4) := by
        have h23 := memAgreeOn_store32_disjoint (lo := (levelAddr (g 2) + 4).toNat) (hi := (levelAddr (g 2) + 4).toNat + 4) h3 (by omega) (by omega)
        have h34 := memAgreeOn_store32_disjoint (lo := (levelAddr (g 2) + 4).toNat) (hi := (levelAddr (g 2) + 4).toNat + 4) h4 (by omega) (by omega)
        have h45 := memAgreeOn_store8_disjoint (lo := (levelAddr (g 2) + 4).toNat) (hi := (levelAddr (g 2) + 4).toNat + 4) h5 (by omega)
        have h56 := memAgreeOn_store32_disjoint (lo := (levelAddr (g 2) + 4).toNat) (hi := (levelAddr (g 2) + 4).toNat + 4) h6 (by omega) (by omega)
        exact memAgreeOn_trans h23 (memAgreeOn_trans h34 (memAgreeOn_trans h45 h56))
      rw [← read32_eq_of_memAgreeOn hdisj (Nat.le_refl _) (Nat.le_refl _) (by omega)]
      exact read32_store32_self' h2 (by omega)
    have hNewB : m'.read32 (levelAddr (g 2) + 8) = b := by
      have hdisj : memAgreeOn m3 m' (levelAddr (g 2) + 8).toNat ((levelAddr (g 2) + 8).toNat + 4) := by
        have h34 := memAgreeOn_store32_disjoint (lo := (levelAddr (g 2) + 8).toNat) (hi := (levelAddr (g 2) + 8).toNat + 4) h4 (by omega) (by omega)
        have h45 := memAgreeOn_store8_disjoint (lo := (levelAddr (g 2) + 8).toNat) (hi := (levelAddr (g 2) + 8).toNat + 4) h5 (by omega)
        have h56 := memAgreeOn_store32_disjoint (lo := (levelAddr (g 2) + 8).toNat) (hi := (levelAddr (g 2) + 8).toNat + 4) h6 (by omega) (by omega)
        exact memAgreeOn_trans h34 (memAgreeOn_trans h45 h56)
      rw [← read32_eq_of_memAgreeOn hdisj (Nat.le_refl _) (Nat.le_refl _) (by omega)]
      exact read32_store32_self' h3 (by omega)
    have hNewHp : (m'.read8 ((0x37400000 : UInt32) + g 2) != 0) = newLvl.hasParam := by
      have h56 := ByteMem.read8_store32_disjoint (a := (0x37400000 : UInt32) + g 2) h6 (by omega) (by omega)
      rw [h56, read8_store8_self' h5]; exact hhp
    have hNewHt : ∀ slot : UInt32, slot.toNat ≤ (g 18).toNat →
        let cur := m'.read32 (lvlHtAddr slot)
        cur ≠ 0 → A.lvlValid cur ∨ cur = g 2 := by
      intro slot hs
      dsimp only
      by_cases hEq : slot = levelProbeChain g tag a b k
      · subst hEq
        rw [read32_store32_self' h6 (by omega)]
        intro _; exact Or.inr rfl
      · have hsMax : slot.toNat ≤ 0x1FFFFF := Nat.le_trans hs A.lvl_ht_mask_le
        have hsa := lvlHtAddr_toNat slot hsMax
        have hneNat : slot.toNat ≠ (levelProbeChain g tag a b k).toNat :=
          fun h => hEq (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))
        have hdisj := hagreeDisj (lvlHtAddr slot).toNat ((lvlHtAddr slot).toNat + 4)
          (by omega) (by omega) (by omega)
        rw [← read32_eq_of_memAgreeOn hdisj (Nat.le_refl _) (Nat.le_refl _) (by omega)]
        intro hne0; exact Or.inl (A.lvl_ht_sound slot hs hne0)
    let A' : ArenaValid m' (setAt g 2 (g 2 + 1)) env lctx :=
      ArenaValid.extendLevel A rfl hidLt hspec hsz
        (hagreeDisj 0x2C (levelAddr (g 2)).toNat (by omega) (by omega) (by omega))
        hpostHt
        (hagreeDisj 0x37400000 (0x37400000 + (g 2).toNat) (by omega) (by omega) (by omega))
        (hagreeDisj (0x37400000 + (g 2).toNat + 1) 0x5C000000 (by omega) (by omega) (by omega))
        (hagreeDisj 0x62000000 0x62800000 (by omega) (by omega) (by omega))
        (fun e he n ls hd => by
          rcases hconstList e he n ls hd with h0 | ⟨hlo, hhi, hneAll⟩
          · exact Or.inl h0
          · exact Or.inr ⟨(readU32ListFrom_eq_of_memAgreeOn hpostHt 0 _ hlo (by omega) (by decide)).symm, hneAll⟩)
        (fun slot hs hne => by
          rcases hdeclList slot hs hne with h0 | ⟨hlo, hhi⟩
          · exact Or.inl h0
          · exact Or.inr (readU32ListFrom_eq_of_memAgreeOn hpostHt 0 _ hlo (by omega) (by decide)).symm)
        hSortL1Fresh hNewTag hNewA hNewB hNewHp hNewHt
    refine ⟨rfl, rfl, A', Or.inr rfl, by simp [A', ArenaValid.extendLevel], ?_, rfl, rfl⟩
    intro l hl
    have hne : l ≠ g 2 := by
      have := A.lvl_valid_lt l hl; intro heq; rw [heq] at this; omega
    exact ⟨Or.inl hl, by simp [A', ArenaValid.extendLevel, hne]⟩

/--
  **Flagship Theorem (`level_mk_succ_miss_sound`)**:
  On a cache MISS in the Level Hash Table, real compiled Wasm32 `$level_mk_succ(l)` (func 30)
  over `Wasm.ByteMem` allocates `id = g 2`, returns `[id]`, and preserves `ArenaValid`
  with `denoteLevel' id = .succ (A.denoteLevel l)`!
-/
theorem level_mk_succ_miss_sound {fuel : Nat} {m m' : ByteMem} {g g' : Nat → UInt32}
    {env : VEnv} {lctx : VLctx} (A : ArenaValid m g env lctx)
    {l res : UInt32}
    (hlV : A.lvlValid l)
    (hmiss : levelInternMiss m g 1 l 0)
    (hidLt : (g 2).toNat < Kernel.levelMaxEntries)
    (hnoRehash : ((g 2 + 1) <<< 1) < g 18)
    (hconstList : ∀ e, A.exprValid e → ∀ n ls, A.denoteExpr e = .const n ls →
      let bOff := m.read32 (exprAddr e + 8)
      let cLen := m.read32 (exprAddr e + 12)
      cLen.toNat = 0 ∨
        (0x06800000 ≤ bOff.toNat ∧ bOff.toNat + cLen.toNat * 4 ≤ 0x36000000 ∧
         ∀ x ∈ readU32ListFrom m bOff 0 cLen.toNat, x ≠ g 2))
    (hdeclList : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat →
      let did := m.read32 (envHtAddr slot)
      did ≠ 0 →
        let daddr := declAddr did
        let off := m.read32 (daddr + 8)
        let len := (m.read32 (daddr + 12)).toNat
        len = 0 ∨ (0x06800000 ≤ off.toNat ∧ off.toNat + len * 4 ≤ 0x36000000))
    (hSortL1Fresh : (g 2).toNat < 256 →
      (m.read32 (sortL1Addr (g 2)) == 1 || m.read32 (sortL1Addr (g 2)) == (g 14 <<< 1)) = false)
    (hExec : byteExecRaw verticalEnv fuel rawBody_level_mk_succ [l] g m =
               some ([res], g', m')) :
    res = g 2 ∧ g' = setAt g 2 (g 2 + 1) ∧
    ∃ A' : ArenaValid m' g' env lctx,
      A'.lvlValid res ∧ A'.denoteLevel res = .succ (A.denoteLevel l) ∧
      (∀ x, A.lvlValid x → A'.lvlValid x ∧ A'.denoteLevel x = A.denoteLevel x) ∧
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr := by
  obtain ⟨c, st', _, heval, hstk, hglb, hmem⟩ := byteExecRaw_inv decode_level_mk_succ hExec
  obtain ⟨fuel, _, heval⟩ := step_i32Const heval
  obtain ⟨fuel, _, heval⟩ := step_localGet heval
  obtain ⟨fuel, _, heval⟩ := step_i32Const heval
  have hliEnv : verticalEnv 29 = some { numParams := 3, numResults := 1, rawBytes := rawBody_level_intern } := rfl
  obtain ⟨fc, f', args, cs, resSt, retVals, cc, _, _, hpop, hcc, hcall, htake, heval⟩ :=
    step_call hliEnv decode_level_intern_full heval
  simp only [popArgs, initLocals, List.getD, List.getElem?_cons_zero, Option.getD_some] at hpop
  cases hpop
  obtain ⟨_, hstEq⟩ := step_nil heval
  rw [hstEq] at hstk hglb hmem
  dsimp only at hstk hglb hmem
  dsimp only [List.nil_append, List.cons_append] at hcall
  have hLiExec : byteExecRaw verticalEnv fc rawBody_level_intern [1, l, 0] g m =
      some (resSt.stack, g', m') := by
    unfold byteExecRaw
    rw [decode_level_intern_full]; dsimp only
    rw [hcall]
    rcases hcc with rfl | rfl <;> simp [hglb, hmem]
  obtain ⟨hrets, hg', A', hlv, hdl, hpres, hexV, hexD⟩ :=
    level_intern_miss_sound A (Or.inl ⟨rfl, hlV, rfl⟩) hmiss hidLt hnoRehash
      hconstList hdeclList hSortL1Fresh hLiExec
  rw [hrets] at htake
  simp only [takeResults] at htake
  cases htake
  simp only [List.append_nil] at hstk
  cases hstk
  exact ⟨rfl, hg', A', hlv, hdl, hpres, hexV, hexD⟩


end Proofs.ArenaAlloc
