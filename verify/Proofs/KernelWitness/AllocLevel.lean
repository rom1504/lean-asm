import Proofs.KernelWitness.AllocUnary

/-!
  `Proofs.KernelWitness.AllocLevel` — Single-Step `KernelExecState` Preservation
  for `$level_mk_succ` (func 30).
-/

namespace Proofs.KernelWitness

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated.Vertical Generated.All
open Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf Proofs.VerticalMid
open VerticalSoundness Proofs.VerticalF2 VerticalSoundnessF2
open Proofs.VerticalF3 VerticalSoundnessF3 Proofs.InitValid Proofs.ArenaAlloc

private theorem read8_eq_of_levelStores {m m1 m2 m3 m4 m5 m' : ByteMem}
    {id slot : UInt32} {tag a b hVal hpVal : UInt32}
    (hidLt : id.toNat < Kernel.levelMaxEntries)
    (hslotLe : slot.toNat ≤ 0x1FFFFF)
    (h1 : m.store32 (levelAddr id) tag = some m1)
    (h2 : m1.store32 (levelAddr id + 4) a = some m2)
    (h3 : m2.store32 (levelAddr id + 8) b = some m3)
    (h4 : m3.store32 (levelAddr id + 12) hVal = some m4)
    (h5 : m4.store8 ((0x37400000 : UInt32) + id) hpVal = some m5)
    (h6 : m5.store32 (lvlHtAddr slot) id = some m')
    {x : UInt32}
    (hxNotLvl : x.toNat < 0x05000000 ∨ 0x06800000 ≤ x.toNat)
    (hxNotLp : x.toNat < 0x37400000 ∨ 0x37800000 ≤ x.toNat) :
    m'.read8 x = m.read8 x := by
  have hla := levelAddr_toNat id hidLt
  have hht := lvlHtAddr_toNat slot hslotLe
  have hlp : ((0x37400000 : UInt32) + id).toNat = 0x37400000 + id.toNat := by
    rw [UInt32.toNat_add]; have : (0x37400000 : UInt32).toNat = 0x37400000 := by decide
    unfold Kernel.levelMaxEntries at hidLt; rw [this, Nat.mod_eq_of_lt (by omega)]
  have h4n : (levelAddr id + 4).toNat = (levelAddr id).toNat + 4 := by
    rw [UInt32.toNat_add, hla]; have : (4 : UInt32).toNat = 4 := rfl
    unfold Kernel.levelMaxEntries at hidLt; exact Nat.mod_eq_of_lt (by omega)
  have h8n : (levelAddr id + 8).toNat = (levelAddr id).toNat + 8 := by
    rw [UInt32.toNat_add, hla]; have : (8 : UInt32).toNat = 8 := rfl
    unfold Kernel.levelMaxEntries at hidLt; exact Nat.mod_eq_of_lt (by omega)
  have h12n : (levelAddr id + 12).toNat = (levelAddr id).toNat + 12 := by
    rw [UInt32.toNat_add, hla]; have : (12 : UInt32).toNat = 12 := rfl
    unfold Kernel.levelMaxEntries at hidLt; exact Nat.mod_eq_of_lt (by omega)
  have r6 := ByteMem.read8_store32_disjoint (a := x) h6 (by omega) (by omega)
  have r5 : m5.read8 x = m4.read8 x := by
    unfold ByteMem.store8 at h5
    split at h5
    · have hm5 := Option.some.inj h5; subst hm5
      have hne : (x == (0x37400000 : UInt32) + id) = false := beq_false_of_ne (fun h => by
        have := congrArg UInt32.toNat h; unfold Kernel.levelMaxEntries at hidLt; omega)
      simp [hne]
    · cases h5
  have r4 := ByteMem.read8_store32_disjoint (a := x) h4 (by unfold Kernel.levelMaxEntries at hidLt; omega)
    (by unfold Kernel.levelMaxEntries at hidLt; omega)
  have r3 := ByteMem.read8_store32_disjoint (a := x) h3 (by unfold Kernel.levelMaxEntries at hidLt; omega)
    (by unfold Kernel.levelMaxEntries at hidLt; omega)
  have r2 := ByteMem.read8_store32_disjoint (a := x) h2 (by unfold Kernel.levelMaxEntries at hidLt; omega)
    (by unfold Kernel.levelMaxEntries at hidLt; omega)
  have r1 := ByteMem.read8_store32_disjoint (a := x) h1 (by unfold Kernel.levelMaxEntries at hidLt; omega)
    (by unfold Kernel.levelMaxEntries at hidLt; omega)
  rw [r6, r5, r4, r3, r2, r1]

/-- Real Wasm32 `$level_mk_succ` (func 30) miss/alloc preserves `KernelExecState`. -/
theorem kernelExecState_level_mk_succ
    {m m' : ByteMem} {g g' : Nat → UInt32} {env : VEnv} {lvls : List VLevel} {exprs : List VExpr}
    (S : KernelExecState m g env lvls exprs) {l res : UInt32} {fuel : Nat}
    (hlV : S.f3.arena.lvlValid l)
    (hmiss : levelInternMiss m g 1 l 0)
    (hidLt : (g 2).toNat < Kernel.levelMaxEntries)
    (hnoRehash : ((g 2 + 1) <<< 1) < g 18)
    (hconstList : ∀ e, S.f3.arena.exprValid e → ∀ n ls, S.f3.arena.denoteExpr e = .const n ls →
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
    (hExec : byteExecRaw verticalEnv fuel rawBody_level_mk_succ [l] g m = some ([res], g', m')) :
    res = g 2 ∧ g' = setAt g 2 (g 2 + 1) ∧
    Nonempty (KernelExecState m' g' env (lvls ++ [.succ (S.f3.arena.denoteLevel l)]) exprs) := by
  obtain ⟨hres, hg', A', hlvNew, hdlNew, hlvPres, hexV, hexD⟩ :=
    level_mk_succ_miss_sound S.f3.arena hlV hmiss hidLt hnoRehash hconstList hdeclList hSortL1Fresh hExec
  subst hres; subst hg'
  obtain ⟨c, st', _, heval, _, _, hmem⟩ := byteExecRaw_inv decode_level_mk_succ hExec
  obtain ⟨fuel, _, heval⟩ := step_i32Const heval
  obtain ⟨fuel, _, heval⟩ := step_localGet heval
  obtain ⟨fuel, _, heval⟩ := step_i32Const heval
  have hliEnv : verticalEnv FuncId.level_intern =
      some { numParams := 3, numResults := 1, rawBytes := rawBody_level_intern } := rfl
  obtain ⟨fc, _, _, _, resSt, _, cc, _, _, hpop, hcc, hcall, _, heval⟩ :=
    step_call hliEnv decode_level_intern_full heval
  simp only [popArgs, initLocals, List.getD, List.getElem?_cons_zero, Option.getD_some] at hpop
  cases hpop
  obtain ⟨_, hstEq⟩ := step_nil heval
  rw [hstEq] at hmem; dsimp only at hmem
  dsimp only [List.nil_append, List.cons_append] at hcall
  obtain ⟨k, hpre, hzeroK⟩ := hmiss
  obtain ⟨fc, _, hcall⟩ := step_localGet hcall
  obtain ⟨fc, _, hcall⟩ := step_localGet hcall
  have hhmEnv : verticalEnv FuncId.hash_mix =
      some { numParams := 2, numResults := 1, rawBytes := rawBody_hash_mix } := rfl
  obtain ⟨_, fc, _, _, _, _, _, _, _, hpop1, hcc1, hhm1, htake1, hcall⟩ :=
    step_call hhmEnv decode_hash_mix hcall
  simp only [popArgs, initLocals, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some] at hpop1
  cases hpop1
  have ⟨_, hstk1, hg1, hm1⟩ := eval_hash_mix_exact hhm1
  rw [hstk1] at htake1; simp only [takeResults] at htake1; cases htake1
  rw [hg1, hm1] at hcall; dsimp only [List.append] at hcall
  obtain ⟨fc, _, hcall⟩ := step_localSet hcall
  generalize hlocs1 : setAt (initLocals [1, l, 0]) 3 (hashMixVal 1 l) = locs1 at hcall
  obtain ⟨fc, _, hcall⟩ := step_localGet hcall
  obtain ⟨fc, _, hcall⟩ := step_localGet hcall
  have hl1_3 : locs1 3 = hashMixVal 1 l := by rw [← hlocs1]; simp [setAt]
  have hl1_2 : locs1 2 = 0 := by rw [← hlocs1]; simp [setAt, initLocals]
  rw [hl1_3, hl1_2] at hcall
  obtain ⟨_, fc, _, _, _, _, _, _, _, hpop2, _, hhm2, htake2, hcall⟩ :=
    step_call hhmEnv decode_hash_mix hcall
  simp only [popArgs] at hpop2; cases hpop2
  have ⟨_, hstk2, hg2, hm2⟩ := eval_hash_mix_exact hhm2
  rw [hstk2] at htake2; simp only [takeResults] at htake2; cases htake2
  rw [hg2, hm2] at hcall; dsimp only [List.append] at hcall
  obtain ⟨fc, _, hcall⟩ := step_localSet hcall
  let hval := hashMixVal (hashMixVal 1 l) 0
  generalize hlocs2 : setAt locs1 3 hval = locs2 at hcall
  obtain ⟨fc, _, hcall⟩ := step_globalGet hcall
  obtain ⟨fc, _, hcall⟩ := step_localSet hcall
  generalize hlocs3 : setAt locs2 4 (g 18) = locs3 at hcall
  obtain ⟨fc, _, hcall⟩ := step_localGet hcall
  obtain ⟨fc, _, hcall⟩ := step_localGet hcall
  have hl3_3 : locs3 3 = hval := by rw [← hlocs3, ← hlocs2]; simp [setAt]
  have hl3_4 : locs3 4 = g 18 := by rw [← hlocs3]; simp [setAt]
  rw [hl3_3, hl3_4] at hcall
  obtain ⟨fc, _, hcall⟩ := step_i32And hcall
  obtain ⟨fc, _, hcall⟩ := step_localSet hcall
  let s0 := hval &&& g 18
  generalize hlocs4 : setAt locs3 5 s0 = locs4 at hcall
  obtain ⟨fc, _, hcall⟩ := step_localGet hcall
  have hl4_5 : locs4 5 = s0 := by rw [← hlocs4]; simp [setAt]
  rw [hl4_5] at hcall
  obtain ⟨fc, _, hcall⟩ := step_i32Const hcall
  obtain ⟨fc, _, hcall⟩ := step_i32Eq hcall
  obtain ⟨fw, _, cw, stW, _, _, hbrW, hcontW⟩ := step_ifElse hcall
  have hInitSlot : ∃ locs5 : Nat → UInt32,
      cw = .normal ∧ stW = { locals := locs5, globals := g, mem := m, stack := [] } ∧
      locs5 0 = 1 ∧ locs5 1 = l ∧ locs5 2 = 0 ∧
      locs5 4 = g 18 ∧ locs5 5 = levelProbeChain g 1 l 0 0 := by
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
  have hcall := ifElse_normal hcw hcontW
  rw [hstWEq] at hcall
  obtain ⟨fl, _, cbL, stL, _, _, hloop, hcontL⟩ := step_loop_head hcall
  have hspec : ValidNewLevel S.f3.arena 1 l 0 (.succ (S.f3.arena.denoteLevel l)) := Or.inl ⟨rfl, hlV, rfl⟩
  have ⟨hcbRet, _, _, m1, m2, m3, m4, m5, hpVal, hVal, hs1, hs2, hs3, hs4, hs5, hs6, _⟩ :=
    eval_level_intern_miss_loop S.f3.arena 1 l 0 hspec k hpre hzeroK hidLt hnoRehash
      fl 0 (Nat.zero_le k) locs5 cbL stL h5_0 h5_1 h5_2 h5_4 h5_5 hloop
  rcases hcontL with ⟨hnorm, _⟩ | ⟨_, _, hstEqL⟩
  · cases hcbRet ▸ hnorm
  subst hstEqL
  subst hmem
  have hslotLe : (levelProbeChain g 1 l 0 k).toNat ≤ 0x1FFFFF :=
    Nat.le_trans (levelProbeChain_le g 1 l 0 k) S.f3.arena.lvl_ht_mask_le
  have hread32Eq : ∀ a : UInt32, a.toNat + 4 ≤ 2 ^ 32 →
      (a.toNat + 4 ≤ 0x05000000 ∨ 0x06800000 ≤ a.toNat) →
      (a.toNat + 4 ≤ 0x37400000 ∨ 0x37800000 ≤ a.toNat) →
      resSt.mem.read32 a = m.read32 a := by
    intro a hnw hnl hnlp
    have hb : ∀ i : Nat, i < 4 → resSt.mem.read8 (a + UInt32.ofNat i) = m.read8 (a + UInt32.ofNat i) := by
      intro i hi
      have hsum : (a + UInt32.ofNat i).toNat = a.toNat + i := by
        rw [UInt32.toNat_add, UInt32.toNat_ofNat']
        have : i % 2 ^ 32 = i := Nat.mod_eq_of_lt (by omega)
        rw [this]; exact Nat.mod_eq_of_lt (by omega)
      exact read8_eq_of_levelStores hidLt hslotLe hs1 hs2 hs3 hs4 hs5 hs6 (by omega) (by omega)
    simp only [ByteMem.read32]
    have b0 : resSt.mem.read8 a = m.read8 a := by simpa using hb 0 (by omega)
    have b1 : resSt.mem.read8 (a + 1) = m.read8 (a + 1) := hb 1 (by omega)
    have b2 : resSt.mem.read8 (a + 2) = m.read8 (a + 2) := hb 2 (by omega)
    have b3 : resSt.mem.read8 (a + 3) = m.read8 (a + 3) := hb 3 (by omega)
    rw [b0, b1, b2, b3]
  have hhtEq : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat →
      resSt.mem.read32 (envHtAddr slot) = m.read32 (envHtAddr slot) := by
    intro slot hs
    have hmask : (g 40).toNat ≤ 0x1FFFFF := S.f3.arena.env_mask_bound
    have ha := envHtAddr_toNat slot (by omega)
    exact hread32Eq (envHtAddr slot) (by omega) (by omega) (by omega)
  refine ⟨rfl, rfl, ⟨{
    f3 := {
      arena := A'
      validEnv := S.f3.validEnv
      hgInit := by simpa [setAt] using S.f3.hgInit
      hclean60 := by
        have h60n : (60 : UInt32).toNat = 60 := rfl
        rw [hread32Eq 60 (by omega) (by omega) (by omega)]; exact S.f3.hclean60
      hdidLtCnt := fun slot hs => by
        simp only [setAt] at hs ⊢
        rw [hhtEq slot hs]; exact S.f3.hdidLtCnt slot hs
      hAuxDisjExpr := fun e he n ls hde => by
        rw [hexV] at he; rw [hexD] at hde
        have hlt := S.f3.arena.expr_valid_lt e he
        have hea := exprAddr_toNat e hlt
        have h8 : (exprAddr e + 8).toNat = (exprAddr e).toNat + 8 := by
          rw [UInt32.toNat_add, hea]; have : (8 : UInt32).toNat = 8 := rfl
          unfold exprMaxEntries at hlt; exact Nat.mod_eq_of_lt (by omega)
        have h12 : (exprAddr e + 12).toNat = (exprAddr e).toNat + 12 := by
          rw [UInt32.toNat_add, hea]; have : (12 : UInt32).toNat = 12 := rfl
          unfold exprMaxEntries at hlt; exact Nat.mod_eq_of_lt (by omega)
        rw [hread32Eq (exprAddr e + 8) (by unfold exprMaxEntries at hlt; omega) (by omega) (by unfold exprMaxEntries at hlt; omega),
            hread32Eq (exprAddr e + 12) (by unfold exprMaxEntries at hlt; omega) (by omega) (by unfold exprMaxEntries at hlt; omega)]
        exact S.f3.hAuxDisjExpr e he n ls hde
      hAuxDisjDecl := fun slot hs => by
        simp only [setAt] at hs ⊢
        rw [hhtEq slot hs]; intro hne
        have hdlt := (S.f3.arena.env_ht_sound slot hs hne).1
        have hda := declAddr_toNat (m.read32 (envHtAddr slot)) hdlt
        have h8 : (declAddr (m.read32 (envHtAddr slot)) + 8).toNat =
            (declAddr (m.read32 (envHtAddr slot))).toNat + 8 := by
          rw [UInt32.toNat_add, hda]; have : (8 : UInt32).toNat = 8 := rfl
          unfold declMaxEntries at hdlt; exact Nat.mod_eq_of_lt (by omega)
        have h12 : (declAddr (m.read32 (envHtAddr slot)) + 12).toNat =
            (declAddr (m.read32 (envHtAddr slot))).toNat + 12 := by
          rw [UInt32.toNat_add, hda]; have : (12 : UInt32).toNat = 12 := rfl
          unfold declMaxEntries at hdlt; exact Nat.mod_eq_of_lt (by omega)
        rw [hread32Eq (declAddr (m.read32 (envHtAddr slot)) + 8)
              (by unfold declMaxEntries at hdlt; omega) (by omega) (by unfold declMaxEntries at hdlt; omega),
            hread32Eq (declAddr (m.read32 (envHtAddr slot)) + 12)
              (by unfold declMaxEntries at hdlt; omega) (by omega) (by unfold declMaxEntries at hdlt; omega)]
        exact S.f3.hAuxDisjDecl slot hs hne
    }
    hMatch := {
      hLvlLen := by
        simp only [setAt, beq_self_eq_true, ↓reduceIte, List.length_append, List.length_singleton]
        rw [UInt32.toNat_add]; have h1 : (1 : UInt32).toNat = 1 := rfl
        have hlen := S.hMatch.hLvlLen
        unfold Kernel.levelMaxEntries at hidLt
        rw [h1, Nat.mod_eq_of_lt (by omega)]; omega
      hLvlV := fun x => by
        have hlen := S.hMatch.hLvlLen
        have hg2inc : (g 2 + 1).toNat = (g 2).toNat + 1 := by
          rw [UInt32.toNat_add]; have h1 : (1 : UInt32).toNat = 1 := rfl
          unfold Kernel.levelMaxEntries at hidLt; rw [h1, Nat.mod_eq_of_lt (by omega)]
        simp only [List.length_append, List.length_singleton]
        constructor
        · intro hx
          have hlt := A'.lvl_valid_lt x hx
          simp only [setAt, beq_self_eq_true, ↓reduceIte] at hlt
          omega
        · intro hx
          by_cases hlt : x.toNat < lvls.length
          · exact (hlvPres x ((S.hMatch.hLvlV x).mpr hlt)).1
          · have hxEq : x = g 2 := u32_eq_of_toNat (by omega)
            subst hxEq; exact hlvNew
      hLvlD := fun x hx => by
        have hlen := S.hMatch.hLvlLen
        simp only [List.length_append, List.length_singleton] at hx
        by_cases hlt : x.toNat < lvls.length
        · have hx0 := (S.hMatch.hLvlV x).mpr hlt
          rw [(hlvPres x hx0).2, S.hMatch.hLvlD x hlt, List.getElem_append_left hlt]
        · have hxEq : x = g 2 := u32_eq_of_toNat (by omega)
          subst hxEq; rw [hdlNew, List.getElem_append_right (by omega)]
          simp [show (g 2).toNat - lvls.length = 0 by omega]
      hExprLen := by simpa [setAt] using S.hMatch.hExprLen
      hExprV   := by rw [hexV]; exact S.hMatch.hExprV
      hExprD   := by rw [hexD]; exact S.hMatch.hExprD
    }
    hfmaxAll := fun e he => by
      rw [hexV] at he
      have hlt := S.f3.arena.expr_valid_lt e he
      have hea := exprAddr_toNat e hlt
      have h28 : (exprAddr e + 28).toNat = (exprAddr e).toNat + 28 := by
        rw [UInt32.toNat_add, hea]; have : (28 : UInt32).toNat = 28 := rfl
        unfold exprMaxEntries at hlt; exact Nat.mod_eq_of_lt (by omega)
      unfold FmaxBitInv
      rw [hread32Eq (exprAddr e + 28) (by unfold exprMaxEntries at hlt; omega)
            (by omega) (by unfold exprMaxEntries at hlt; omega)]
      exact S.hfmaxAll e he
    hidNe0 := by simpa [setAt] using S.hidNe0
    hidLt  := by simpa [setAt] using S.hidLt
    hfresh := fun e he => by rw [hexV] at he; simpa [setAt] using S.hfresh e he
    hg13       := by simpa [setAt] using S.hg13
    hg19       := by simpa [setAt] using S.hg19
    hInferZero := fun henv x hx => by
      rw [read8_eq_of_levelStores hidLt hslotLe hs1 hs2 hs3 hs4 hs5 hs6 (by omega) (by omega)]
      exact S.hInferZero henv x hx
  }⟩⟩

end Proofs.KernelWitness
