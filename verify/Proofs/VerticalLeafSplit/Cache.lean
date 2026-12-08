import Proofs.VerticalLeafSplit.Basic

namespace Proofs.VerticalLeaf

open Wasm Kernel Spec Generated.Vertical Proofs.VerticalCore Proofs.ByteSteps

theorem mask_infer_cache_val (res flag : UInt32) (hlt : res.toNat < 2 ^ 31) :
    (res ||| (flag <<< 31)) &&& (0x7FFFFFFF : UInt32) = res := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt32.toBitVec_and, UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft,
    BitVec.getLsbD_and, BitVec.getLsbD_or]
  have hval : (0x7FFFFFFF : UInt32).toBitVec.toNat = 2 ^ 31 - 1 := by
    have : (0x7FFFFFFF : UInt32).toBitVec.toNat = 2147483647 := rfl
    omega
  by_cases h31 : i = 31
  · have hm31 : (0x7FFFFFFF : UInt32).toBitVec.getLsbD i = false := by
      rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat, hval,
          Nat.testBit_two_pow_sub_one]; exact decide_eq_false (by omega)
    have hr31 : res.toBitVec.getLsbD i = false := by
      rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat,
          Nat.testBit_eq_decide_div_mod_eq]
      have hdiv : res.toBitVec.toNat / 2 ^ i = 0 := by rw [h31]; exact Nat.div_eq_of_lt hlt
      rw [hdiv]; rfl
    rw [hm31, hr31, Bool.and_false]
  · have hlt31 : i < 31 := by omega
    have hm : (0x7FFFFFFF : UInt32).toBitVec.getLsbD i = true := by
      rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat, hval,
          Nat.testBit_two_pow_sub_one]; exact decide_eq_true hlt31
    have hsh : (flag.toBitVec <<< (UInt32.toBitVec 31 % 32)).getLsbD i = false := by
      have h31m : (UInt32.toBitVec 31 % 32) = 31#32 := by decide
      rw [h31m]
      change (flag.toBitVec <<< (31 : Nat)).getLsbD i = false
      rw [BitVec.getLsbD_shiftLeft]
      simp [hlt31]
    rw [hm, hsh, Bool.or_false, Bool.and_true]

theorem preserveInferCachePut_cache {m m1 m2 m3 m4 : ByteMem} {g : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx) {slot e lk res ep : UInt32}
    (hslot : slot.toNat < 16384)
    (hres : A.exprValid res)
    (hty : HasType env lctx (A.denoteExpr e) (A.denoteExpr res))
    (hs1 : m.store32 ((0x36000000 : UInt32) + (slot <<< 4)) e = some m1)
    (hs2 : m1.store32 (((0x36000000 : UInt32) + (slot <<< 4)) + 4) lk = some m2)
    (hs3 : m2.store32 (((0x36000000 : UInt32) + (slot <<< 4)) + 8) (res ||| (g 41 <<< 31)) = some m3)
    (hs4 : m3.store32 (((0x36000000 : UInt32) + (slot <<< 4)) + 12) ep = some m4)
    (hlo : memAgreeOn m m4 0x2C 0x36000000)
    (hhi : memAgreeOn m m4 0x36200000 0x5C000000) :
    ∀ s : UInt32, s.toNat < 16384 →
      let caddr := (0x36000000 : UInt32) + (s <<< 4)
      let e'  := m4.read32 caddr
      let lk' := m4.read32 (caddr + 4)
      let val := m4.read32 (caddr + 8)
      let ep' := m4.read32 (caddr + 12)
      A.exprValid e' →
      cacheEpochValid g ep' = true →
      lk' = r2CtxForKey m4 g e' →
      (toInt32 val ≥ 0 ∨ g 41 ≠ 0) →
      let ty := val &&& 0x7FFFFFFF
      ty ≠ 0 →
      A.exprValid ty ∧ HasType env lctx (A.denoteExpr e') (A.denoteExpr ty) := by
  have hc0 : ((0x36000000 : UInt32) + (slot <<< 4)).toNat = 0x36000000 + slot.toNat * 16 := by
    rw [UInt32.toNat_add, UInt32.toNat_shiftLeft]
    have h4 : (4 : UInt32).toNat % 32 = 4 := rfl
    have hb : (0x36000000 : UInt32).toNat = 0x36000000 := rfl
    rw [h4, hb]; omega
  have hc4 : (((0x36000000 : UInt32) + (slot <<< 4)) + 4).toNat = 0x36000000 + slot.toNat * 16 + 4 := by
    rw [UInt32.toNat_add, hc0]; have : (4 : UInt32).toNat = 4 := rfl; omega
  have hc8 : (((0x36000000 : UInt32) + (slot <<< 4)) + 8).toNat = 0x36000000 + slot.toNat * 16 + 8 := by
    rw [UInt32.toNat_add, hc0]; have : (8 : UInt32).toNat = 8 := rfl; omega
  have hc12 : (((0x36000000 : UInt32) + (slot <<< 4)) + 12).toNat = 0x36000000 + slot.toNat * 16 + 12 := by
    rw [UInt32.toNat_add, hc0]; have : (12 : UInt32).toNat = 12 := rfl; omega
  intro s hlt
  dsimp only
  by_cases hseq : s = slot
  · subst hseq
    have he_read : m4.read32 ((0x36000000 : UInt32) + (s <<< 4)) = e := by
      rw [ByteMem.read32_store32_disjoint hs4 (by omega) (by omega) (Or.inr (by omega))]
      rw [ByteMem.read32_store32_disjoint hs3 (by omega) (by omega) (Or.inr (by omega))]
      rw [ByteMem.read32_store32_disjoint hs2 (by omega) (by omega) (Or.inr (by omega))]
      exact ByteMem.read32_store32_same hs1 (by omega)
    have hval_read : m4.read32 (((0x36000000 : UInt32) + (s <<< 4)) + 8) = res ||| (g 41 <<< 31) := by
      rw [ByteMem.read32_store32_disjoint hs4 (by omega) (by omega) (Or.inr (by omega))]
      exact ByteMem.read32_store32_same hs3 (by omega)
    have hmask : (res ||| (g 41 <<< 31)) &&& (0x7FFFFFFF : UInt32) = res :=
      mask_infer_cache_val res (g 41) (by have := A.expr_valid_lt res hres; unfold exprMaxEntries at this; omega)
    rw [he_read, hval_read, hmask]
    intro _ _ _ _ _
    exact ⟨hres, hty⟩
  · have hsne : s.toNat ≠ slot.toNat := fun h => hseq (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))
    have hs0 : ((0x36000000 : UInt32) + (s <<< 4)).toNat = 0x36000000 + s.toNat * 16 := by
      rw [UInt32.toNat_add, UInt32.toNat_shiftLeft]
      have h4 : (4 : UInt32).toNat % 32 = 4 := rfl
      have hb : (0x36000000 : UInt32).toNat = 0x36000000 := rfl
      rw [h4, hb]; omega
    have hread : ∀ off : UInt32, off.toNat ≤ 12 →
        m4.read32 (((0x36000000 : UInt32) + (s <<< 4)) + off) =
        m.read32 (((0x36000000 : UInt32) + (s <<< 4)) + off) := by
      intro off hoff
      have ha : (((0x36000000 : UInt32) + (s <<< 4)) + off).toNat = 0x36000000 + s.toNat * 16 + off.toNat := by
        rw [UInt32.toNat_add, hs0]; omega
      have hdisj : ∀ k : Nat, k ≤ 12 →
          (0x36000000 + slot.toNat * 16 + k) + 4 ≤ 0x36000000 + s.toNat * 16 + off.toNat ∨
          (0x36000000 + s.toNat * 16 + off.toNat) + 4 ≤ 0x36000000 + slot.toNat * 16 + k := by
        intro k hk; omega
      rw [ByteMem.read32_store32_disjoint hs4 (by omega) (by omega) (by rw [hc12, ha]; exact hdisj 12 (by omega))]
      rw [ByteMem.read32_store32_disjoint hs3 (by omega) (by omega) (by rw [hc8, ha]; exact hdisj 8 (by omega))]
      rw [ByteMem.read32_store32_disjoint hs2 (by omega) (by omega) (by rw [hc4, ha]; exact hdisj 4 (by omega))]
      rw [ByteMem.read32_store32_disjoint hs1 (by omega) (by omega) (by rw [hc0, ha]; exact hdisj 0 (by omega))]
    have h0 : m4.read32 ((0x36000000 : UInt32) + (s <<< 4)) = m.read32 ((0x36000000 : UInt32) + (s <<< 4)) := by
      simpa using hread 0 (by decide)
    have h4 := hread 4 (by decide)
    have h8 := hread 8 (by decide)
    have h12 := hread 12 (by decide)
    rw [h0, h4, h8, h12]
    intro hev hep hlk hmode hne
    rw [r2CtxForKey_eq_of_memAgreeOn (A.expr_valid_lt _ hev) A.lctx_sp_bound
    (fun a h1 h2 => hlo a h1 (by omega)) (fun a h1 h2 => hhi a (by omega) h2)] at hlk
    exact A.infer_cache_sound s hlt hev hep hlk hmode hne

/-- Writing a valid typing entry `(e, lk, res | (g 41 <<< 31), ep)` into the InferType Cache
    preserves `ArenaValid` completely! -/
def ArenaValid.preserveInferCachePut {m m1 m2 m3 m4 : ByteMem} {g : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx) {e lk res ep : UInt32}
    (hres : A.exprValid res)
    (hty : HasType env lctx (A.denoteExpr e) (A.denoteExpr res))
    (hs1 : m.store32 (inferCacheAddr e lk) e = some m1)
    (hs2 : m1.store32 (inferCacheAddr e lk + 4) lk = some m2)
    (hs3 : m2.store32 (inferCacheAddr e lk + 8) (res ||| (g 41 <<< 31)) = some m3)
    (hs4 : m3.store32 (inferCacheAddr e lk + 12) ep = some m4) :
    ArenaValid m4 g env lctx := by
  have hslot := inferCacheSlot_lt e lk
  have hc0 := inferCacheAddr_toNat e lk
  have hc4 : (inferCacheAddr e lk + 4).toNat = 0x36000000 + (inferCacheSlot e lk).toNat * 16 + 4 := by
    rw [UInt32.toNat_add, hc0]; have : (4 : UInt32).toNat = 4 := rfl; omega
  have hc8 : (inferCacheAddr e lk + 8).toNat = 0x36000000 + (inferCacheSlot e lk).toNat * 16 + 8 := by
    rw [UInt32.toNat_add, hc0]; have : (8 : UInt32).toNat = 8 := rfl; omega
  have hc12 : (inferCacheAddr e lk + 12).toNat = 0x36000000 + (inferCacheSlot e lk).toNat * 16 + 12 := by
    rw [UInt32.toNat_add, hc0]; have : (12 : UInt32).toNat = 12 := rfl; omega
  have hsize : m4.sizeBytes = m.sizeBytes := by
    have h1 : m1.sizeBytes = m.sizeBytes := by unfold ByteMem.store32 at hs1; split at hs1 <;> cases hs1; rfl
    have h2 : m2.sizeBytes = m1.sizeBytes := by unfold ByteMem.store32 at hs2; split at hs2 <;> cases hs2; rfl
    have h3 : m3.sizeBytes = m2.sizeBytes := by unfold ByteMem.store32 at hs3; split at hs3 <;> cases hs3; rfl
    have h4 : m4.sizeBytes = m3.sizeBytes := by unfold ByteMem.store32 at hs4; split at hs4 <;> cases hs4; rfl
    omega
  have hlo : memAgreeOn m m4 0x2C 0x36000000 :=
    memAgreeOn_trans (memAgreeOn_store32_disjoint hs1 (by omega) (Or.inr (by omega)))
      (memAgreeOn_trans (memAgreeOn_store32_disjoint hs2 (by omega) (Or.inr (by omega)))
        (memAgreeOn_trans (memAgreeOn_store32_disjoint hs3 (by omega) (Or.inr (by omega)))
          (memAgreeOn_store32_disjoint hs4 (by omega) (Or.inr (by omega)))))
  have hhi : memAgreeOn m m4 0x36200000 0x5C000000 :=
    memAgreeOn_trans (memAgreeOn_store32_disjoint hs1 (by omega) (Or.inl (by omega)))
      (memAgreeOn_trans (memAgreeOn_store32_disjoint hs2 (by omega) (Or.inl (by omega)))
        (memAgreeOn_trans (memAgreeOn_store32_disjoint hs3 (by omega) (Or.inl (by omega)))
          (memAgreeOn_store32_disjoint hs4 (by omega) (Or.inl (by omega)))))
  have hlp : memAgreeOn m m4 0x62000000 0x62800000 :=
    memAgreeOn_trans (memAgreeOn_store32_disjoint hs1 (by omega) (Or.inl (by omega)))
      (memAgreeOn_trans (memAgreeOn_store32_disjoint hs2 (by omega) (Or.inl (by omega)))
        (memAgreeOn_trans (memAgreeOn_store32_disjoint hs3 (by omega) (Or.inl (by omega)))
          (memAgreeOn_store32_disjoint hs4 (by omega) (Or.inl (by omega)))))
  exact A.preserveDisjoint hsize hlo hhi hlp (preserveInferCachePut_cache A hslot hres hty hs1 hs2 hs3 hs4 hlo hhi)

theorem eval_chk_infer_cache_get_sound {fuel : Nat} {m : ByteMem} {g : Nat → UInt32}
    {env : VEnv} {lctx : VLctx} (A : ArenaValid m g env lctx)
    {e lk : UInt32} (he : A.exprValid e)
    (hlk : lk = r2CtxForKey m g e)
    {c : Control} {st' : ByteState}
    (h : byteEvalInstrs verticalEnv fuel chkInferCacheGetInstrs
          { locals := initLocals [e, lk], globals := g, mem := m, stack := [] } = .ok c st') :
    (c = .normal ∨ c = .ret) ∧ st'.globals = g ∧ st'.mem = m ∧
    ∃ ty : UInt32, st'.stack = [ty] ∧
      (ty ≠ 0 → A.exprValid ty ∧ HasType env lctx (A.denoteExpr e) (A.denoteExpr ty)) := by
  unfold chkInferCacheGetInstrs at h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  have hi0 : initLocals [e, lk] 0 = e := rfl
  have hi1 : initLocals [e, lk] 1 = lk := rfl
  rw [hi0] at h
  obtain ⟨fuel, _, h⟩ := step_i32Const h
  obtain ⟨fuel, _, h⟩ := step_i32Mul h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  rw [hi1] at h
  obtain ⟨fuel, _, h⟩ := step_i32Const h
  obtain ⟨fuel, _, h⟩ := step_i32Mul h
  obtain ⟨fuel, _, h⟩ := step_i32Xor h
  obtain ⟨fuel, _, h⟩ := step_localSet h
  let hval : UInt32 := (e * 0x9E3779B1) ^^^ (lk * 0x85EBCA6B)
  let loc2 := setAt (initLocals [e, lk]) 2 hval
  have hl2 : loc2 2 = hval := rfl
  obtain ⟨fuel, _, h⟩ := step_i32Const h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  change byteEvalInstrs verticalEnv fuel _ ⟨loc2, g, m, loc2 2 :: loc2 2 :: 0x36000000 :: []⟩ = _ at h
  rw [hl2] at h
  obtain ⟨fuel, _, h⟩ := step_i32Const h
  obtain ⟨fuel, _, h⟩ := step_i32ShrU h
  obtain ⟨fuel, _, h⟩ := step_i32Xor h
  obtain ⟨fuel, _, h⟩ := step_i32Const h
  obtain ⟨fuel, _, h⟩ := step_i32And h
  obtain ⟨fuel, _, h⟩ := step_i32Const h
  obtain ⟨fuel, _, h⟩ := step_i32Shl h
  obtain ⟨fuel, _, h⟩ := step_i32Add h
  have h16 : (16 &&& 31 : UInt32) = 16 := rfl
  have h4  : (4 &&& 31 : UInt32) = 4 := rfl
  rw [h16, h4] at h
  let caddr : UInt32 := inferCacheAddr e lk
  have hcaddr_eq : (0x36000000 : UInt32) +
      (((hval ^^^ (hval >>> 16)) &&& 0x3FFF) <<< 4) = caddr := rfl
  rw [hcaddr_eq] at h
  obtain ⟨fuel, _, h⟩ := step_localSet h
  let loc3 := setAt loc2 3 caddr
  have hl3_0 : loc3 0 = e := rfl
  have hl3_1 : loc3 1 = lk := rfl
  have hl3_3 : loc3 3 = caddr := rfl
  obtain ⟨fuel, _, h⟩ := step_localGet h
  change byteEvalInstrs verticalEnv fuel _ ⟨loc3, g, m, loc3 3 :: []⟩ = _ at h
  rw [hl3_3] at h
  obtain ⟨fuel, _, h⟩ := step_i32Load0 h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  rw [hl3_0] at h
  obtain ⟨fuel, _, h⟩ := step_i32Eq h
  obtain ⟨fb1, fuel, cb1, st1, _, _, hb1, hcont1⟩ := step_ifElse h
  rw [boolToU32_ne_zero] at hb1
  by_cases heqE : (m.read32 caddr == e) = true
  · rw [heqE] at hb1; simp only [↓reduceIte] at hb1
    have he_eq : m.read32 caddr = e := eq_of_beq heqE
    obtain ⟨fb1, _, hb1⟩ := step_localGet hb1
    rw [hl3_3] at hb1
    obtain ⟨fb1, ea4, _, hea4, hb1⟩ := step_i32Load hb1
    obtain ⟨fb1, _, hb1⟩ := step_localGet hb1
    rw [hl3_1] at hb1
    obtain ⟨fb1, _, hb1⟩ := step_i32Eq hb1
    obtain ⟨fb1, _, hb1⟩ := step_localGet hb1
    rw [hl3_3] at hb1
    obtain ⟨fb1, ea12, _, hea12, hb1⟩ := step_i32Load hb1
    have hea4_eq : ea4 = caddr + 4 := by
      unfold effectiveAddr at hea4; split at hea4 <;> cases hea4; exact UInt32.add_comm _ _
    have hea12_eq : ea12 = caddr + 12 := by
      unfold effectiveAddr at hea12; split at hea12 <;> cases hea12; exact UInt32.add_comm _ _
    subst hea4_eq; subst hea12_eq
    obtain ⟨fc, fb1, args, cs, resSt, rv, cc, _, _, hpop, _, hev13, htake, hb1⟩ :=
      step_call (show verticalEnv 13 = some _ from rfl) decode_cache_epoch_valid hb1
    simp only [popArgs] at hpop; cases hpop
    obtain ⟨_, hs13, hg13, hm13⟩ := eval_cache_epoch_valid hev13
    rw [hs13] at htake; simp only [takeResults] at htake; cases htake
    rw [hg13, hm13] at hb1; simp only [List.cons_append] at hb1
    obtain ⟨fb1, _, hb1⟩ := step_i32And hb1
    rw [boolToU32_and] at hb1
    obtain ⟨fb2, fb1, cb2, st2, _, _, hb2, hcont2⟩ := step_ifElse hb1
    rw [boolToU32_ne_zero] at hb2
    by_cases hcond2 : ((m.read32 (caddr + 4) == lk) && cacheEpochValid g (m.read32 (caddr + 12))) = true
    · rw [hcond2] at hb2; simp only [↓reduceIte] at hb2
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond2
      obtain ⟨hlk_eq, hep_valid⟩ := hcond2
      obtain ⟨fb2, _, hb2⟩ := step_localGet hb2
      rw [hl3_3] at hb2
      obtain ⟨fb2, ea8, _, hea8, hb2⟩ := step_i32Load hb2
      have hea8_eq : ea8 = caddr + 8 := by
        unfold effectiveAddr at hea8; split at hea8 <;> cases hea8; exact UInt32.add_comm _ _
      subst hea8_eq
      obtain ⟨fb2, _, hb2⟩ := step_localSet hb2
      let loc4 := setAt loc3 4 (m.read32 (caddr + 8))
      have hl4_4 : loc4 4 = m.read32 (caddr + 8) := rfl
      obtain ⟨fb2, _, hb2⟩ := step_localGet hb2
      change byteEvalInstrs verticalEnv fb2 _ ⟨loc4, g, m, loc4 4 :: []⟩ = _ at hb2
      rw [hl4_4] at hb2
      obtain ⟨fb2, _, hb2⟩ := step_i32Const hb2
      obtain ⟨fb2, _, hb2⟩ := step_i32GeS hb2
      obtain ⟨fb2, _, hb2⟩ := step_globalGet hb2
      obtain ⟨fb2, _, hb2⟩ := step_i32Or hb2
      obtain ⟨fb3, fb2, cb3, st3, _, _, hb3, hcont3⟩ := step_ifElse hb2
      by_cases hcond3 : ((boolToU32 (decide (toInt32 0 ≤ toInt32 (m.read32 (caddr + 8)))) ||| g 41) != 0) = true
      · rw [hcond3] at hb3; simp only [↓reduceIte] at hb3
        obtain ⟨fb3, _, hb3⟩ := step_localGet hb3
        rw [hl4_4] at hb3
        obtain ⟨fb3, _, hb3⟩ := step_i32Const hb3
        obtain ⟨fb3, _, hb3⟩ := step_i32And hb3
        obtain ⟨hcb3, rfl⟩ := step_ret hb3
        rcases hcont3 with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, rfl, rfl⟩
        · cases hcb3.symm.trans h0
        · cases hcb3.symm.trans h0
        · cases hcb3.symm.trans h0
        · rcases hcont2 with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, rfl, rfl⟩
          · cases h0
          · cases h0
          · cases h0
          · rcases hcont1 with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, rfl, rfl⟩
            · cases h0
            · cases h0
            · cases h0
            · refine ⟨Or.inr rfl, rfl, rfl, m.read32 (caddr + 8) &&& 0x7FFFFFFF, rfl, fun htyNe => ?_⟩
              have hmode : toInt32 (m.read32 (caddr + 8)) ≥ 0 ∨ g 41 ≠ 0 := by
                by_cases hg41 : g 41 = 0
                · left
                  rw [hg41, UInt32.or_zero, boolToU32_ne_zero, decide_eq_true_eq] at hcond3
                  exact hcond3
                · exact Or.inr hg41
              have hcs := A.infer_cache_sound (inferCacheSlot e lk) (inferCacheSlot_lt e lk)
              have hres_ty := hcs (by change A.exprValid (m.read32 caddr); rw [he_eq]; exact he)
                hep_valid
                (by change m.read32 (caddr + 4) = r2CtxForKey m g (m.read32 caddr)
                    rw [hlk_eq, he_eq]; exact hlk)
                hmode htyNe
              change A.exprValid (m.read32 (caddr + 8) &&& 0x7FFFFFFF) ∧
                     HasType env lctx (A.denoteExpr (m.read32 caddr)) (A.denoteExpr (m.read32 (caddr + 8) &&& 0x7FFFFFFF)) at hres_ty
              rw [he_eq] at hres_ty
              exact hres_ty
      · simp only [Bool.not_eq_true] at hcond3
        rw [hcond3] at hb3; simp only [Bool.false_eq_true, ↓reduceIte] at hb3
        obtain ⟨hcb3, rfl⟩ := step_nil hb3
        rcases hcont3 with ⟨_, h3⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _⟩
        · obtain ⟨hcb2, rfl⟩ := step_nil h3
          rcases hcont2 with ⟨_, h2⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _⟩
          · obtain ⟨hcb1, rfl⟩ := step_nil h2
            rcases hcont1 with ⟨_, h1⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _⟩
            · obtain ⟨fuel, _, h1⟩ := step_i32Const h1
              obtain ⟨hc, rfl⟩ := step_nil h1
              exact ⟨Or.inl hc, rfl, rfl, 0, rfl, fun h => absurd rfl h⟩
            · cases hcb1.symm.trans h0
            · cases hcb1.symm.trans h0
            · cases hcb1.symm.trans h0
          · cases hcb2.symm.trans h0
          · cases hcb2.symm.trans h0
          · cases hcb2.symm.trans h0
        · cases hcb3.symm.trans h0
        · cases hcb3.symm.trans h0
        · cases hcb3.symm.trans h0
    · simp only [Bool.not_eq_true] at hcond2
      rw [hcond2] at hb2; simp only [Bool.false_eq_true, ↓reduceIte] at hb2
      obtain ⟨hcb2, rfl⟩ := step_nil hb2
      rcases hcont2 with ⟨_, h2⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _⟩
      · obtain ⟨hcb1, rfl⟩ := step_nil h2
        rcases hcont1 with ⟨_, h1⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _⟩
        · obtain ⟨fuel, _, h1⟩ := step_i32Const h1
          obtain ⟨hc, rfl⟩ := step_nil h1
          exact ⟨Or.inl hc, rfl, rfl, 0, rfl, fun h => absurd rfl h⟩
        · cases hcb1.symm.trans h0
        · cases hcb1.symm.trans h0
        · cases hcb1.symm.trans h0
      · cases hcb2.symm.trans h0
      · cases hcb2.symm.trans h0
      · cases hcb2.symm.trans h0
  · simp only [Bool.not_eq_true] at heqE
    rw [heqE] at hb1; simp only [Bool.false_eq_true, ↓reduceIte] at hb1
    obtain ⟨hcb1, rfl⟩ := step_nil hb1
    rcases hcont1 with ⟨_, h1⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _⟩
    · obtain ⟨fuel, _, h1⟩ := step_i32Const h1
      obtain ⟨hc, rfl⟩ := step_nil h1
      exact ⟨Or.inl hc, rfl, rfl, 0, rfl, fun h => absurd rfl h⟩
    · cases hcb1.symm.trans h0
    · cases hcb1.symm.trans h0
    · cases hcb1.symm.trans h0

/-- `$chk_infer_cache_put` (func 232) over `ByteMem`: preserves `ArenaValid` whenever
    `HasType env lctx (A.denoteExpr e) (A.denoteExpr res)`! -/
theorem eval_chk_infer_cache_put_sound {fuel : Nat} {m : ByteMem} {g : Nat → UInt32}
    {env : VEnv} {lctx : VLctx} (A : ArenaValid m g env lctx)
    {e lk res : UInt32} (hres : A.exprValid res)
    (hty : HasType env lctx (A.denoteExpr e) (A.denoteExpr res))
    {c : Control} {st' : ByteState}
    (h : byteEvalInstrs verticalEnv fuel chkInferCachePutInstrs
          { locals := initLocals [e, lk, res], globals := g, mem := m, stack := [] } = .ok c st') :
    c = .normal ∧ st'.stack = [] ∧ st'.globals = g ∧
    memAgreeOn m st'.mem 0x2C 0x36000000 ∧
    memAgreeOn m st'.mem 0x37400000 Kernel.memSizeBytes ∧
    ∃ A' : ArenaValid st'.mem g env lctx,
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr ∧
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel := by
  unfold chkInferCachePutInstrs at h
  have hi0 : initLocals [e, lk, res] 0 = e := rfl
  have hi1 : initLocals [e, lk, res] 1 = lk := rfl
  obtain ⟨fuel, _, h⟩ := step_localGet h; rw [hi0] at h
  obtain ⟨fuel, _, h⟩ := step_i32Const h
  obtain ⟨fuel, _, h⟩ := step_i32Mul h
  obtain ⟨fuel, _, h⟩ := step_localGet h; rw [hi1] at h
  obtain ⟨fuel, _, h⟩ := step_i32Const h
  obtain ⟨fuel, _, h⟩ := step_i32Mul h
  obtain ⟨fuel, _, h⟩ := step_i32Xor h
  obtain ⟨fuel, _, h⟩ := step_localSet h
  let hval : UInt32 := (e * 0x9E3779B1) ^^^ (lk * 0x85EBCA6B)
  let loc3 := setAt (initLocals [e, lk, res]) 3 hval
  have hl3 : loc3 3 = hval := rfl
  obtain ⟨fuel, _, h⟩ := step_i32Const h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  change byteEvalInstrs verticalEnv fuel _ ⟨loc3, g, m, loc3 3 :: loc3 3 :: 0x36000000 :: []⟩ = _ at h
  rw [hl3] at h
  obtain ⟨fuel, _, h⟩ := step_i32Const h
  obtain ⟨fuel, _, h⟩ := step_i32ShrU h
  obtain ⟨fuel, _, h⟩ := step_i32Xor h
  obtain ⟨fuel, _, h⟩ := step_i32Const h
  obtain ⟨fuel, _, h⟩ := step_i32And h
  obtain ⟨fuel, _, h⟩ := step_i32Const h
  obtain ⟨fuel, _, h⟩ := step_i32Shl h
  obtain ⟨fuel, _, h⟩ := step_i32Add h
  have h16 : (16 &&& 31 : UInt32) = 16 := rfl
  have h4  : (4 &&& 31 : UInt32) = 4 := rfl
  have h31 : (31 &&& 31 : UInt32) = 31 := rfl
  rw [h16, h4] at h
  let caddr : UInt32 := inferCacheAddr e lk
  have hcaddr_eq : (0x36000000 : UInt32) +
      (((hval ^^^ (hval >>> 16)) &&& 0x3FFF) <<< 4) = caddr := rfl
  rw [hcaddr_eq] at h
  obtain ⟨fuel, _, h⟩ := step_localSet h
  let loc4 := setAt loc3 4 caddr
  have hl4_0 : loc4 0 = e := rfl
  have hl4_1 : loc4 1 = lk := rfl
  have hl4_2 : loc4 2 = res := rfl
  have hl4_4 : loc4 4 = caddr := rfl
  obtain ⟨fuel, _, h⟩ := step_localGet h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  change byteEvalInstrs verticalEnv fuel _ ⟨loc4, g, m, loc4 0 :: loc4 4 :: []⟩ = _ at h
  rw [hl4_0, hl4_4] at h
  obtain ⟨fuel, ea0, m1, _, hea0, hs1, h⟩ := step_i32Store h
  rw [effectiveAddr_zero] at hea0; cases hea0
  obtain ⟨fuel, _, h⟩ := step_localGet h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  rw [hl4_1, hl4_4] at h
  obtain ⟨fuel, ea4, m2, _, hea4, hs2, h⟩ := step_i32Store h
  have hea4_eq : ea4 = caddr + 4 := by
    unfold effectiveAddr at hea4; split at hea4 <;> cases hea4; exact UInt32.add_comm _ _
  subst hea4_eq
  obtain ⟨fuel, _, h⟩ := step_localGet h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  rw [hl4_2, hl4_4] at h
  obtain ⟨fuel, _, h⟩ := step_globalGet h
  obtain ⟨fuel, _, h⟩ := step_i32Const h
  obtain ⟨fuel, _, h⟩ := step_i32Shl h
  obtain ⟨fuel, _, h⟩ := step_i32Or h
  rw [h31] at h
  obtain ⟨fuel, ea8, m3, _, hea8, hs3, h⟩ := step_i32Store h
  have hea8_eq : ea8 = caddr + 8 := by
    unfold effectiveAddr at hea8; split at hea8 <;> cases hea8; exact UInt32.add_comm _ _
  subst hea8_eq
  obtain ⟨fuel, _, h⟩ := step_localGet h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  rw [hl4_0, hl4_2, hl4_4] at h
  obtain ⟨fc, fuel, args, cs, resSt, rv, cc, _, _, hpop, _, hev12, htake, h⟩ :=
    step_call (show verticalEnv 12 = some _ from rfl) decode_cache_epoch_for h
  simp only [popArgs] at hpop; cases hpop
  obtain ⟨_, hs12, hg12, hm12⟩ := eval_cache_epoch_for hev12
  rw [hs12] at htake; simp only [takeResults] at htake; cases htake
  rw [hg12, hm12] at h; simp only [List.cons_append] at h
  obtain ⟨fuel, ea12, m4, _, hea12, hs4, h⟩ := step_i32Store h
  have hea12_eq : ea12 = caddr + 12 := by
    unfold effectiveAddr at hea12; split at hea12 <;> cases hea12; exact UInt32.add_comm _ _
  subst hea12_eq
  obtain ⟨hc, rfl⟩ := step_nil h
  let A' := ArenaValid.preserveInferCachePut A hres hty hs1 hs2 hs3 hs4
  have hslotLt : (inferCacheSlot e lk).toNat < 16384 := by
    unfold inferCacheSlot
    rw [UInt32.toNat_and]
    have hm : (0x3FFF : UInt32).toNat = 16383 := by decide
    rw [hm]; exact Nat.lt_succ_of_le Nat.and_le_right
  have hc0 : caddr.toNat = 0x36000000 + (inferCacheSlot e lk).toNat * 16 := by
    unfold caddr inferCacheAddr
    rw [UInt32.toNat_add, UInt32.toNat_shiftLeft]
    have h4m : (4 : UInt32).toNat % 32 = 4 := by decide
    rw [h4m]; simp only [Nat.shiftLeft_eq]
    have hb : (0x36000000 : UInt32).toNat = 0x36000000 := rfl
    rw [hb, Nat.mod_eq_of_lt (by omega)]; omega
  have hc4 : (caddr + 4).toNat = caddr.toNat + 4 := by
    rw [UInt32.toNat_add]; have h4 : (4 : UInt32).toNat = 4 := rfl; rw [h4, Nat.mod_eq_of_lt (by omega)]
  have hc8 : (caddr + 8).toNat = caddr.toNat + 8 := by
    rw [UInt32.toNat_add]; have h8 : (8 : UInt32).toNat = 8 := rfl; rw [h8, Nat.mod_eq_of_lt (by omega)]
  have hc12 : (caddr + 12).toNat = caddr.toNat + 12 := by
    rw [UInt32.toNat_add]; have h12 : (12 : UInt32).toNat = 12 := rfl; rw [h12, Nat.mod_eq_of_lt (by omega)]
  have hlo : memAgreeOn m m4 0x2C 0x36000000 :=
    memAgreeOn_trans (memAgreeOn_store32_disjoint hs1 (by omega) (Or.inr (by omega)))
      (memAgreeOn_trans (memAgreeOn_store32_disjoint hs2 (by omega) (Or.inr (by omega)))
        (memAgreeOn_trans (memAgreeOn_store32_disjoint hs3 (by omega) (Or.inr (by omega)))
          (memAgreeOn_store32_disjoint hs4 (by omega) (Or.inr (by omega)))))
  have hhi : memAgreeOn m m4 0x37400000 Kernel.memSizeBytes :=
    memAgreeOn_trans (memAgreeOn_store32_disjoint hs1 (by omega) (Or.inl (by omega)))
      (memAgreeOn_trans (memAgreeOn_store32_disjoint hs2 (by omega) (Or.inl (by omega)))
        (memAgreeOn_trans (memAgreeOn_store32_disjoint hs3 (by omega) (Or.inl (by omega)))
          (memAgreeOn_store32_disjoint hs4 (by omega) (Or.inl (by omega)))))
  exact ⟨hc, rfl, rfl, hlo, hhi, A', rfl, rfl, rfl, rfl⟩


end Proofs.VerticalLeaf
