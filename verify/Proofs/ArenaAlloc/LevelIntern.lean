import Proofs.ArenaAlloc.LevelExtend

namespace Proofs.ArenaAlloc

open Wasm Kernel Spec Generated.Vertical Proofs.ByteSteps Proofs.VerticalCore Proofs.VerticalMid

-- =============================================================================
-- 3. `$level_intern` & `$level_mk_succ` Cache-Miss / Allocation Soundness
-- =============================================================================

/-- Exact decoded `allocBranch` of `$level_intern` (func 29, `rawBody_level_intern`). -/
def levelInternAllocBranch : List Instr :=
  [.globalGet 2, .localSet 9,
   .localGet 9, .i32Const 1048574, .i32GeU,
   .ifElse .empty
     [.i32Const 1, .localGet 9, .i32Const 3, .call FuncId.set_error, .i32Const 0, .ret]
     [],
   .localGet 9, .i32Const 1, .i32Add, .globalSet 2,
   .i32Const 0x05000000, .localGet 9, .i32Const 4, .i32Shl, .i32Add, .localSet 8,
   .localGet 8, .localGet 0, .i32Store 2 0,
   .localGet 8, .i32Const 4, .i32Add, .localGet 1, .i32Store 2 0,
   .localGet 8, .i32Const 8, .i32Add, .localGet 2, .i32Store 2 0,
   .localGet 8, .i32Const 12, .i32Add, .localGet 3, .i32Store 2 0,
   .localGet 9,
   .localGet 0, .i32Const 4, .i32Eq,
   .ifElse .i32
     [.i32Const 1]
     [.localGet 0, .i32Const 1, .i32Eq,
      .ifElse .i32
        [.localGet 1, .i32Load8U 0 0x37400000]
        [.localGet 0, .i32Const 2, .i32Eq,
         .localGet 0, .i32Const 3, .i32Eq, .i32Or,
         .ifElse .i32
           [.localGet 1, .i32Load8U 0 0x37400000,
            .localGet 2, .i32Load8U 0 0x37400000, .i32Or]
           [.i32Const 0]]],
   .i32Store8 0 0x37400000,
   .globalGet 2, .i32Const 1, .i32Shl, .localGet 4, .i32GeU,
   .localGet 4, .i32Const 0x1FFFFF, .i32LtU, .i32And,
   .ifElse .empty
     [.call FuncId.rehash_level_ht]
     [.localGet 6, .localGet 9, .i32Store 2 0],
   .localGet 9, .ret]

/-- Exact decoded loop body of `$level_intern` (func 29). -/
def levelInternLoopBody : List Instr :=
  [.i32Const 0x06000000, .localGet 5, .i32Const 2, .i32Shl, .i32Add, .localSet 6,
   .localGet 6, .i32Load 2 0, .localSet 7,
   .localGet 7, .i32Eqz, .ifElse .empty levelInternAllocBranch [],
   .i32Const 0x05000000, .localGet 7, .i32Const 4, .i32Shl, .i32Add, .localSet 8,
   .localGet 8, .i32Load 2 0, .localGet 0, .i32Eq,
   .localGet 8, .i32Const 4, .i32Add, .i32Load 2 0, .localGet 1, .i32Eq,
   .localGet 8, .i32Const 8, .i32Add, .i32Load 2 0, .localGet 2, .i32Eq,
   .i32And, .i32And,
   .ifElse .empty [.localGet 7, .ret] [],
   .localGet 5, .i32Const 1, .i32Add, .localGet 4, .i32And, .localSet 5,
   .localGet 5, .i32Const 0x1FFFFF, .i32Eq,
   .ifElse .empty [.i32Const 0, .localSet 5] [],
   .br 0]

set_option maxRecDepth 8192 in
theorem decode_level_intern_full :
    Decode.decodeBody rawBody_level_intern = some ⟨7,
      [.localGet 0, .localGet 1, .call FuncId.hash_mix, .localSet 3,
       .localGet 3, .localGet 2, .call FuncId.hash_mix, .localSet 3,
       .globalGet 18, .localSet 4,
       .localGet 3, .localGet 4, .i32And, .localSet 5,
       .localGet 5, .i32Const 0x1FFFFF, .i32Eq,
       .ifElse .empty [.i32Const 0, .localSet 5] [],
       .loop .empty levelInternLoopBody,
       .i32Const 0]⟩ := rfl

/-- `levelInternMiss m g tag a b`: `(tag, a, b)` is NOT in the level hash table —
    its probe chain hits an empty (`0`) slot at step `k` without matching any earlier entry. -/
def levelInternMiss (m : ByteMem) (g : Nat → UInt32) (tag a b : UInt32) : Prop :=
  ∃ k : Nat,
    (∀ j : Nat, j < k →
      let r := m.read32 (lvlHtAddr (levelProbeChain g tag a b j))
      r ≠ 0 ∧ ¬(m.read32 (levelAddr r) = tag ∧ m.read32 (levelAddr r + 4) = a ∧ m.read32 (levelAddr r + 8) = b)) ∧
    m.read32 (lvlHtAddr (levelProbeChain g tag a b k)) = 0

/-- Helper: `effectiveAddr base off = some (off + base)` when `off.toNat + base.toNat < 2^32`. -/
private theorem effectiveAddr_of_lt (base off : UInt32) (h : base.toNat + off.toNat < 2 ^ 32) :
    effectiveAddr base off = some (off + base) := by
  unfold effectiveAddr
  have hlt : off.toNat + base.toNat < 2 ^ 32 := by omega
  simp [hlt]

/-- Helper: `read32` after `store32` at the same address returns the stored value. -/
theorem read32_store32_self' {m m' : ByteMem} {a v : UInt32}
    (hs : m.store32 a v = some m') (hnw : a.toNat + 4 ≤ 2 ^ 32) :
    m'.read32 a = v :=
  ByteMem.read32_store32_same hs hnw

/-- Helper: `read8` after `store8` at the same address returns `(v &&& 0xFF).toUInt8`. -/
theorem read8_store8_self' {m m' : ByteMem} {a v : UInt32}
    (hs : m.store8 a v = some m') :
    m'.read8 a = (v &&& 0xFF).toUInt8 := by
  unfold ByteMem.store8 at hs
  split at hs
  · cases hs; simp
  · cases hs

/-- Helper: `store32` preserves `sizeBytes`. -/
theorem store32_sizeBytes {m m' : ByteMem} {a v : UInt32}
    (hs : m.store32 a v = some m') : m'.sizeBytes = m.sizeBytes := by
  unfold ByteMem.store32 at hs; split at hs <;> cases hs; rfl

/-- Helper: `store8` preserves `sizeBytes`. -/
theorem store8_sizeBytes {m m' : ByteMem} {a v : UInt32}
    (hs : m.store8 a v = some m') : m'.sizeBytes = m.sizeBytes := by
  unfold ByteMem.store8 at hs; split at hs <;> cases hs; rfl

theorem ifElse_normal {env f' is st1 c st'} {cb : Control} (hcb : cb = .normal)
    (hcont : (cb = .normal ∧ byteEvalInstrs env f' is st1 = .ok c st') ∨
             (cb = .br 0 ∧ byteEvalInstrs env f' is st1 = .ok c st') ∨
             (∃ d, cb = .br (d + 1) ∧ c = .br d ∧ st' = st1) ∨
             (cb = .ret ∧ c = .ret ∧ st' = st1)) :
    byteEvalInstrs env f' is st1 = .ok c st' := by
  subst hcb
  rcases hcont with ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨h, _⟩ <;> first | exact h | cases h

theorem ifElse_ret {env f' is st1 c st'} {cb : Control} (hcb : cb = .ret)
    (hcont : (cb = .normal ∧ byteEvalInstrs env f' is st1 = .ok c st') ∨
             (cb = .br 0 ∧ byteEvalInstrs env f' is st1 = .ok c st') ∨
             (∃ d, cb = .br (d + 1) ∧ c = .br d ∧ st' = st1) ∨
             (cb = .ret ∧ c = .ret ∧ st' = st1)) :
    c = .ret ∧ st' = st1 := by
  subst hcb
  rcases hcont with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨_, h⟩ <;> first | exact h | cases h

private theorem u8_toUInt32_and_ff (b : UInt8) :
    (b.toUInt32 &&& 0xFF).toUInt8 = b := by
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  have hlt : b.toNat < 256 := UInt8.toNat_lt b
  have hff : (0xFF : UInt32).toNat = 255 := by decide
  have hand : (b.toUInt32 &&& 0xFF).toNat = b.toNat := by
    rw [UInt32.toNat_and, UInt8.toNat_toUInt32, hff]
    have h255 : (255 : Nat) = 2 ^ 8 - 1 := by decide
    rw [h255, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt]
  change (b.toUInt32 &&& 0xFF).toNat % 256 = b.toNat
  rw [hand, Nat.mod_eq_of_lt hlt]

private theorem u8_or_bne_zero (ba bb : UInt8) :
    (((ba.toUInt32 ||| bb.toUInt32) &&& 0xFF).toUInt8 != 0) = ((ba != 0) || (bb != 0)) := by
  have ha : ba.toNat < 2 ^ 8 := UInt8.toNat_lt ba
  have hb : bb.toNat < 2 ^ 8 := UInt8.toNat_lt bb
  have hor_lt : (ba.toNat ||| bb.toNat) < 256 := Nat.or_lt_two_pow ha hb
  have hval : ((ba.toUInt32 ||| bb.toUInt32) &&& 0xFF).toUInt8.toNat = ba.toNat ||| bb.toNat := by
    have hff : (0xFF : UInt32).toNat = 255 := by decide
    have h1 : (ba.toUInt32 ||| bb.toUInt32).toNat = ba.toNat ||| bb.toNat := by
      rw [UInt32.toNat_or, UInt8.toNat_toUInt32, UInt8.toNat_toUInt32]
    have h2 : ((ba.toUInt32 ||| bb.toUInt32) &&& 0xFF).toNat = ba.toNat ||| bb.toNat := by
      rw [UInt32.toNat_and, h1, hff]
      have h255 : (255 : Nat) = 2 ^ 8 - 1 := by decide
      rw [h255, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hor_lt]
    change ((ba.toUInt32 ||| bb.toUInt32) &&& 0xFF).toNat % 256 = ba.toNat ||| bb.toNat
    rw [h2, Nat.mod_eq_of_lt hor_lt]
  by_cases hba : ba = 0 <;> by_cases hbb : bb = 0
  · subst hba; subst hbb; decide
  · have hnb : bb.toNat ≠ 0 := fun h => hbb (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))
    have hne : ((ba.toUInt32 ||| bb.toUInt32) &&& 0xFF).toUInt8 ≠ 0 := by
      intro h0; have := congrArg UInt8.toNat h0; rw [hval, hba] at this
      simp at this; exact hnb this
    rw [bne_iff_ne.mpr hne, bne_iff_ne.mpr hbb]; simp [hba]
  · have hna : ba.toNat ≠ 0 := fun h => hba (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))
    have hne : ((ba.toUInt32 ||| bb.toUInt32) &&& 0xFF).toUInt8 ≠ 0 := by
      intro h0; have := congrArg UInt8.toNat h0; rw [hval, hbb] at this
      simp at this; exact hna this
    rw [bne_iff_ne.mpr hne, bne_iff_ne.mpr hba]; simp [hbb]
  · have hna : ba.toNat ≠ 0 := fun h => hba (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))
    have hne : ((ba.toUInt32 ||| bb.toUInt32) &&& 0xFF).toUInt8 ≠ 0 := by
      intro h0; have := congrArg UInt8.toNat h0; rw [hval] at this
      have h0' : ba.toNat ||| bb.toNat = 0 := this
      exact hna (Nat.or_eq_zero_iff.mp h0').1
    rw [bne_iff_ne.mpr hne, bne_iff_ne.mpr hba]; rfl

/-- Stepping through `levelInternAllocBranch` when `id = g 2 < 1048574` and no rehash is triggered. -/
theorem eval_level_intern_alloc_branch {fuel : Nat} {m : ByteMem} {g : Nat → UInt32}
    {env : VEnv} {lctx : VLctx} (A : ArenaValid m g env lctx)
    {locs : Nat → UInt32} {tag a b h htSlot : UInt32} {newLvl : VLevel}
    (hspec : ValidNewLevel A tag a b newLvl)
    (hl0 : locs 0 = tag) (hl1 : locs 1 = a) (hl2 : locs 2 = b) (hl3 : locs 3 = h)
    (hl4 : locs 4 = g 18) (hl6 : locs 6 = lvlHtAddr htSlot)
    (_hslotLe : htSlot.toNat ≤ (g 18).toNat)
    (hidLt : (g 2).toNat < Kernel.levelMaxEntries)
    (hnoRehash : ((g 2 + 1) <<< 1) < g 18)
    {c : Control} {st' : ByteState}
    (heval : byteEvalInstrs verticalEnv fuel levelInternAllocBranch
               { locals := locs, globals := g, mem := m, stack := [] } = .ok c st') :
    c = .ret ∧ st'.stack = [g 2] ∧ st'.globals = setAt g 2 (g 2 + 1) ∧
    ∃ m1 m2 m3 m4 m5 hpVal,
      m.store32 (levelAddr (g 2)) tag = some m1 ∧
      m1.store32 (levelAddr (g 2) + 4) a = some m2 ∧
      m2.store32 (levelAddr (g 2) + 8) b = some m3 ∧
      m3.store32 (levelAddr (g 2) + 12) h = some m4 ∧
      m4.store8 ((0x37400000 : UInt32) + g 2) hpVal = some m5 ∧
      m5.store32 (lvlHtAddr htSlot) (g 2) = some st'.mem ∧
      (((hpVal &&& 0xFF).toUInt8) != 0) = newLvl.hasParam := by
  let id := g 2
  obtain ⟨fuel, _, heval⟩ := step_globalGet heval
  obtain ⟨fuel, _, heval⟩ := step_localSet heval
  generalize hlocs1 : setAt locs 9 id = locs1 at heval
  have h1_9 : locs1 9 = id := by rw [← hlocs1]; simp [setAt]
  have h1_0 : locs1 0 = tag := by rw [← hlocs1]; simp [setAt, hl0]
  have h1_1 : locs1 1 = a := by rw [← hlocs1]; simp [setAt, hl1]
  have h1_2 : locs1 2 = b := by rw [← hlocs1]; simp [setAt, hl2]
  have h1_3 : locs1 3 = h := by rw [← hlocs1]; simp [setAt, hl3]
  have h1_4 : locs1 4 = g 18 := by rw [← hlocs1]; simp [setAt, hl4]
  have h1_6 : locs1 6 = lvlHtAddr htSlot := by rw [← hlocs1]; simp [setAt, hl6]
  obtain ⟨fuel, _, heval⟩ := step_localGet heval; rw [h1_9] at heval
  obtain ⟨fuel, _, heval⟩ := step_i32Const heval
  obtain ⟨fuel, _, heval⟩ := step_i32GeU heval
  have hnotOom : decide (id ≥ 1048574) = false := by
    rw [decide_eq_false_iff_not]; unfold Kernel.levelMaxEntries at hidLt
    intro hge; have hle := UInt32.le_iff_toNat_le.mp hge
    have hc : (1048574 : UInt32).toNat = 1048574 := by decide
    change 1048574 ≤ (g 2).toNat at hle
    omega
  rw [hnotOom] at heval
  obtain ⟨fb, f', cb, st1, _, _, hbr, hcont⟩ := step_ifElse heval
  have hfb : cb = .normal ∧ st1 = { locals := locs1, globals := g, mem := m, stack := [] } := by
    simp [boolToU32] at hbr; exact step_nil hbr
  have heval := ifElse_normal hfb.1 hcont
  rw [hfb.2] at heval
  obtain ⟨fuel, _, heval⟩ := step_localGet heval; rw [h1_9] at heval
  obtain ⟨fuel, _, heval⟩ := step_i32Const heval
  obtain ⟨fuel, _, heval⟩ := step_i32Add heval
  obtain ⟨fuel, _, heval⟩ := step_globalSet heval
  let g1 := setAt g 2 (id + 1)
  obtain ⟨fuel, _, heval⟩ := step_i32Const heval
  obtain ⟨fuel, _, heval⟩ := step_localGet heval; rw [h1_9] at heval
  obtain ⟨fuel, _, heval⟩ := step_i32Const heval
  obtain ⟨fuel, _, heval⟩ := step_i32Shl heval
  obtain ⟨fuel, _, heval⟩ := step_i32Add heval
  obtain ⟨fuel, _, heval⟩ := step_localSet heval
  have hsh4 : ((4 : UInt32) &&& 31) = 4 := rfl
  try rw [hsh4] at heval
  generalize hlocs2 : setAt locs1 8 ((0x05000000 : UInt32) + (id <<< 4)) = locs2 at heval
  have h2_8 : locs2 8 = levelAddr id := by rw [← hlocs2]; simp [setAt, levelAddr]
  have h2_9 : locs2 9 = id := by rw [← hlocs2]; simp [setAt, h1_9]
  have h2_0 : locs2 0 = tag := by rw [← hlocs2]; simp [setAt, h1_0]
  have h2_1 : locs2 1 = a := by rw [← hlocs2]; simp [setAt, h1_1]
  have h2_2 : locs2 2 = b := by rw [← hlocs2]; simp [setAt, h1_2]
  have h2_3 : locs2 3 = h := by rw [← hlocs2]; simp [setAt, h1_3]
  have h2_4 : locs2 4 = g 18 := by rw [← hlocs2]; simp [setAt, h1_4]
  have h2_6 : locs2 6 = lvlHtAddr htSlot := by rw [← hlocs2]; simp [setAt, h1_6]
  -- Store 1: tag at levelAddr id
  obtain ⟨fuel, _, heval⟩ := step_localGet heval; rw [h2_8] at heval
  obtain ⟨fuel, _, heval⟩ := step_localGet heval; rw [h2_0] at heval
  obtain ⟨fuel, ea1, m1, _, hea1, hst1, heval⟩ := step_i32Store heval
  rw [effectiveAddr_zero] at hea1; cases hea1
  -- Store 2: a at levelAddr id + 4
  obtain ⟨fuel, _, heval⟩ := step_localGet heval; rw [h2_8] at heval
  obtain ⟨fuel, _, heval⟩ := step_i32Const heval
  obtain ⟨fuel, _, heval⟩ := step_i32Add heval
  obtain ⟨fuel, _, heval⟩ := step_localGet heval; rw [h2_1] at heval
  obtain ⟨fuel, ea2, m2, _, hea2, hst2, heval⟩ := step_i32Store heval
  rw [effectiveAddr_zero] at hea2; cases hea2
  -- Store 3: b at levelAddr id + 8
  obtain ⟨fuel, _, heval⟩ := step_localGet heval; rw [h2_8] at heval
  obtain ⟨fuel, _, heval⟩ := step_i32Const heval
  obtain ⟨fuel, _, heval⟩ := step_i32Add heval
  obtain ⟨fuel, _, heval⟩ := step_localGet heval; rw [h2_2] at heval
  obtain ⟨fuel, ea3, m3, _, hea3, hst3, heval⟩ := step_i32Store heval
  rw [effectiveAddr_zero] at hea3; cases hea3
  -- Store 4: h at levelAddr id + 12
  obtain ⟨fuel, _, heval⟩ := step_localGet heval; rw [h2_8] at heval
  obtain ⟨fuel, _, heval⟩ := step_i32Const heval
  obtain ⟨fuel, _, heval⟩ := step_i32Add heval
  obtain ⟨fuel, _, heval⟩ := step_localGet heval; rw [h2_3] at heval
  obtain ⟨fuel, ea4, m4, _, hea4, hst4, heval⟩ := step_i32Store heval
  rw [effectiveAddr_zero] at hea4; cases hea4
  -- Helper: m4 agrees with m on `0x37400000..0x37500000` (level_has_param)
  have hidLt' : id.toNat < 1048574 := hidLt
  have hidAddr := levelAddr_toNat id hidLt
  have hid4 : (levelAddr id + 4).toNat = 0x05000000 + id.toNat * 16 + 4 := by
    rw [UInt32.toNat_add, hidAddr]; have : (4 : UInt32).toNat = 4 := rfl; omega
  have hid8 : (levelAddr id + 8).toNat = 0x05000000 + id.toNat * 16 + 8 := by
    rw [UInt32.toNat_add, hidAddr]; have : (8 : UInt32).toNat = 8 := rfl; omega
  have hid12 : (levelAddr id + 12).toNat = 0x05000000 + id.toNat * 16 + 12 := by
    rw [UInt32.toNat_add, hidAddr]; have : (12 : UInt32).toNat = 12 := rfl; omega
  have hm4Hp : ∀ x : UInt32, x.toNat < Kernel.levelMaxEntries →
      m4.read8 ((0x37400000 : UInt32) + x) = m.read8 ((0x37400000 : UInt32) + x) := by
    intro x hx
    have hxa : ((0x37400000 : UInt32) + x).toNat = 0x37400000 + x.toNat := by
      rw [UInt32.toNat_add]; have hb : (0x37400000 : UInt32).toNat = 0x37400000 := by decide
      rw [hb]; unfold Kernel.levelMaxEntries at hx; omega
    have h4 := ByteMem.read8_store32_disjoint (a := (0x37400000 : UInt32) + x) hst4 (by omega) (by omega)
    have h3 := ByteMem.read8_store32_disjoint (a := (0x37400000 : UInt32) + x) hst3 (by omega) (by omega)
    have h2 := ByteMem.read8_store32_disjoint (a := (0x37400000 : UInt32) + x) hst2 (by omega) (by omega)
    have h1 := ByteMem.read8_store32_disjoint (a := (0x37400000 : UInt32) + x) hst1 (by omega) (by omega)
    rw [h4, h3, h2, h1]
  -- Compute `has_param` via nested `ifElse .i32`
  obtain ⟨fuel, _, heval⟩ := step_localGet heval; rw [h2_9] at heval
  obtain ⟨fuel, _, heval⟩ := step_localGet heval; rw [h2_0] at heval
  obtain ⟨fuel, _, heval⟩ := step_i32Const heval
  obtain ⟨fuel, _, heval⟩ := step_i32Eq heval
  obtain ⟨fb1, f1, cb1, stHp, _, _, hbr1, hcont1⟩ := step_ifElse heval
  -- Regardless of which tag ∈ {1,2,3,4}, compute `hpVal` and prove `stHp` is `.normal` with `hpVal :: id :: []`
  have hHpRes : ∃ hpVal : UInt32,
      cb1 = .normal ∧
      stHp = { locals := locs2, globals := g1, mem := m4, stack := [hpVal, id] } ∧
      (((hpVal &&& 0xFF).toUInt8) != 0) = newLvl.hasParam := by
    rcases hspec with ⟨rfl, haV, rfl⟩ | ⟨rfl, haV, hbV, rfl⟩ | ⟨rfl, haV, hbV, rfl⟩ | ⟨rfl, rfl⟩
    · -- tag = 1 (succ)
      simp only [show ((1 : UInt32) == 4) = false by decide, boolToU32] at hbr1
      obtain ⟨fb1, _, hbr1⟩ := step_localGet hbr1; rw [h2_0] at hbr1
      obtain ⟨fb1, _, hbr1⟩ := step_i32Const hbr1
      obtain ⟨fb1, _, hbr1⟩ := step_i32Eq hbr1
      obtain ⟨fb2, f2, cb2, stHp2, _, _, hbr2, hcont2⟩ := step_ifElse hbr1
      simp only [beq_self_eq_true, boolToU32, show ((1 : UInt32) != 0) = true by decide, ↓reduceIte] at hbr2
      obtain ⟨fb2, _, hbr2⟩ := step_localGet hbr2; rw [h2_1] at hbr2
      obtain ⟨fb2, eaA, _, heaA, hbr2⟩ := step_i32Load8U hbr2
      have haLt : a.toNat < Kernel.levelMaxEntries := Nat.lt_of_lt_of_le (A.lvl_valid_lt a haV) A.lvl_cnt_bound
      have heaA' : eaA = (0x37400000 : UInt32) + a := by
        have := effectiveAddr_of_lt a 0x37400000 (by
          have : (0x37400000 : UInt32).toNat = 0x37400000 := by decide
          unfold Kernel.levelMaxEntries at haLt; omega)
        rw [this] at heaA; injection heaA with heaA; exact heaA.symm
      subst heaA'
      obtain ⟨hcb2, rfl⟩ := step_nil hbr2
      have hbr1 := ifElse_normal hcb2 hcont2
      obtain ⟨hcb1, rfl⟩ := step_nil hbr1
      refine ⟨(m4.read8 ((0x37400000 : UInt32) + a)).toUInt32, hcb1, rfl, ?_⟩
      rw [hm4Hp a haLt, u8_toUInt32_and_ff]
      exact A.lvl_has_param a haV
    · -- tag = 2 (max)
      simp only [show ((2 : UInt32) == 4) = false by decide, boolToU32] at hbr1
      obtain ⟨fb1, _, hbr1⟩ := step_localGet hbr1; rw [h2_0] at hbr1
      obtain ⟨fb1, _, hbr1⟩ := step_i32Const hbr1
      obtain ⟨fb1, _, hbr1⟩ := step_i32Eq hbr1
      obtain ⟨fb2, f2, cb2, stHp2, _, _, hbr2, hcont2⟩ := step_ifElse hbr1
      simp only [show ((2 : UInt32) == 1) = false by decide, boolToU32] at hbr2
      obtain ⟨fb2, _, hbr2⟩ := step_localGet hbr2; rw [h2_0] at hbr2
      obtain ⟨fb2, _, hbr2⟩ := step_i32Const hbr2
      obtain ⟨fb2, _, hbr2⟩ := step_i32Eq hbr2
      obtain ⟨fb2, _, hbr2⟩ := step_localGet hbr2; rw [h2_0] at hbr2
      obtain ⟨fb2, _, hbr2⟩ := step_i32Const hbr2
      obtain ⟨fb2, _, hbr2⟩ := step_i32Eq hbr2
      obtain ⟨fb2, _, hbr2⟩ := step_i32Or hbr2
      obtain ⟨fb3, f3, cb3, stHp3, _, _, hbr3, hcont3⟩ := step_ifElse hbr2
      simp only [beq_self_eq_true, show ((2 : UInt32) == 3) = false by decide, boolToU32,
        ↓reduceIte] at hbr3
      obtain ⟨fb3, _, hbr3⟩ := step_localGet hbr3; rw [h2_1] at hbr3
      obtain ⟨fb3, eaA, _, heaA, hbr3⟩ := step_i32Load8U hbr3
      obtain ⟨fb3, _, hbr3⟩ := step_localGet hbr3; rw [h2_2] at hbr3
      obtain ⟨fb3, eaB, _, heaB, hbr3⟩ := step_i32Load8U hbr3
      obtain ⟨fb3, _, hbr3⟩ := step_i32Or hbr3
      obtain ⟨hcb3, rfl⟩ := step_nil hbr3
      have haLt : a.toNat < Kernel.levelMaxEntries := Nat.lt_of_lt_of_le (A.lvl_valid_lt a haV) A.lvl_cnt_bound
      have hbLt : b.toNat < Kernel.levelMaxEntries := Nat.lt_of_lt_of_le (A.lvl_valid_lt b hbV) A.lvl_cnt_bound
      have heaA' : eaA = (0x37400000 : UInt32) + a := by
        have := effectiveAddr_of_lt a 0x37400000 (by
          have : (0x37400000 : UInt32).toNat = 0x37400000 := by decide
          unfold Kernel.levelMaxEntries at haLt; omega)
        rw [this] at heaA; injection heaA with heaA; exact heaA.symm
      have heaB' : eaB = (0x37400000 : UInt32) + b := by
        have := effectiveAddr_of_lt b 0x37400000 (by
          have : (0x37400000 : UInt32).toNat = 0x37400000 := by decide
          unfold Kernel.levelMaxEntries at hbLt; omega)
        rw [this] at heaB; injection heaB with heaB; exact heaB.symm
      subst heaA'; subst heaB'
      have hbr2 := ifElse_normal hcb3 hcont3
      obtain ⟨hcb2, rfl⟩ := step_nil hbr2
      have hbr1 := ifElse_normal hcb2 hcont2
      obtain ⟨hcb1, rfl⟩ := step_nil hbr1
      refine ⟨(m4.read8 ((0x37400000 : UInt32) + a)).toUInt32 ||| (m4.read8 ((0x37400000 : UInt32) + b)).toUInt32,
        hcb1, rfl, ?_⟩
      rw [hm4Hp a haLt, hm4Hp b hbLt, u8_or_bne_zero, A.lvl_has_param a haV, A.lvl_has_param b hbV]; rfl
    · -- tag = 3 (imax)
      simp only [show ((3 : UInt32) == 4) = false by decide, boolToU32] at hbr1
      obtain ⟨fb1, _, hbr1⟩ := step_localGet hbr1; rw [h2_0] at hbr1
      obtain ⟨fb1, _, hbr1⟩ := step_i32Const hbr1
      obtain ⟨fb1, _, hbr1⟩ := step_i32Eq hbr1
      obtain ⟨fb2, f2, cb2, stHp2, _, _, hbr2, hcont2⟩ := step_ifElse hbr1
      simp only [show ((3 : UInt32) == 1) = false by decide, boolToU32] at hbr2
      obtain ⟨fb2, _, hbr2⟩ := step_localGet hbr2; rw [h2_0] at hbr2
      obtain ⟨fb2, _, hbr2⟩ := step_i32Const hbr2
      obtain ⟨fb2, _, hbr2⟩ := step_i32Eq hbr2
      obtain ⟨fb2, _, hbr2⟩ := step_localGet hbr2; rw [h2_0] at hbr2
      obtain ⟨fb2, _, hbr2⟩ := step_i32Const hbr2
      obtain ⟨fb2, _, hbr2⟩ := step_i32Eq hbr2
      obtain ⟨fb2, _, hbr2⟩ := step_i32Or hbr2
      obtain ⟨fb3, f3, cb3, stHp3, _, _, hbr3, hcont3⟩ := step_ifElse hbr2
      simp only [show ((3 : UInt32) == 2) = false by decide, beq_self_eq_true, boolToU32,
        ↓reduceIte] at hbr3
      obtain ⟨fb3, _, hbr3⟩ := step_localGet hbr3; rw [h2_1] at hbr3
      obtain ⟨fb3, eaA, _, heaA, hbr3⟩ := step_i32Load8U hbr3
      obtain ⟨fb3, _, hbr3⟩ := step_localGet hbr3; rw [h2_2] at hbr3
      obtain ⟨fb3, eaB, _, heaB, hbr3⟩ := step_i32Load8U hbr3
      obtain ⟨fb3, _, hbr3⟩ := step_i32Or hbr3
      obtain ⟨hcb3, rfl⟩ := step_nil hbr3
      have haLt : a.toNat < Kernel.levelMaxEntries := Nat.lt_of_lt_of_le (A.lvl_valid_lt a haV) A.lvl_cnt_bound
      have hbLt : b.toNat < Kernel.levelMaxEntries := Nat.lt_of_lt_of_le (A.lvl_valid_lt b hbV) A.lvl_cnt_bound
      have heaA' : eaA = (0x37400000 : UInt32) + a := by
        have := effectiveAddr_of_lt a 0x37400000 (by
          have : (0x37400000 : UInt32).toNat = 0x37400000 := by decide
          unfold Kernel.levelMaxEntries at haLt; omega)
        rw [this] at heaA; injection heaA with heaA; exact heaA.symm
      have heaB' : eaB = (0x37400000 : UInt32) + b := by
        have := effectiveAddr_of_lt b 0x37400000 (by
          have : (0x37400000 : UInt32).toNat = 0x37400000 := by decide
          unfold Kernel.levelMaxEntries at hbLt; omega)
        rw [this] at heaB; injection heaB with heaB; exact heaB.symm
      subst heaA'; subst heaB'
      have hbr2 := ifElse_normal hcb3 hcont3
      obtain ⟨hcb2, rfl⟩ := step_nil hbr2
      have hbr1 := ifElse_normal hcb2 hcont2
      obtain ⟨hcb1, rfl⟩ := step_nil hbr1
      refine ⟨(m4.read8 ((0x37400000 : UInt32) + a)).toUInt32 ||| (m4.read8 ((0x37400000 : UInt32) + b)).toUInt32,
        hcb1, rfl, ?_⟩
      rw [hm4Hp a haLt, hm4Hp b hbLt, u8_or_bne_zero, A.lvl_has_param a haV, A.lvl_has_param b hbV]; rfl
    · -- tag = 4 (param)
      simp only [beq_self_eq_true, boolToU32, show ((1 : UInt32) != 0) = true by decide, ↓reduceIte] at hbr1
      obtain ⟨fb1, _, hbr1⟩ := step_i32Const hbr1
      obtain ⟨hcb1, rfl⟩ := step_nil hbr1
      exact ⟨1, hcb1, rfl, by simp [VLevel.hasParam]⟩
  obtain ⟨hpVal, hcb1, hstHpEq, hhpSpec⟩ := hHpRes
  have heval := ifElse_normal hcb1 hcont1
  rw [hstHpEq] at heval
  -- Store 5: `store8 (0x37400000 + id) hpVal`
  obtain ⟨f1, ea5, m5, _, hea5, hst5, heval⟩ := step_i32Store8 heval
  have hea5' : ea5 = (0x37400000 : UInt32) + id := by
    have := effectiveAddr_of_lt id 0x37400000 (by
      have hb : (0x37400000 : UInt32).toNat = 0x37400000 := by decide
      rw [hb]; omega)
    rw [this] at hea5; injection hea5 with hea5; exact hea5.symm
  subst hea5'
  -- Check rehash condition: `((id + 1) <<< 1) >= g 18 && g 18 < 0x1FFFFF` is false!
  obtain ⟨f1, _, heval⟩ := step_globalGet heval
  have hg1_2 : g1 2 = id + 1 := by simp [g1, setAt]
  rw [hg1_2] at heval
  obtain ⟨f1, _, heval⟩ := step_i32Const heval
  obtain ⟨f1, _, heval⟩ := step_i32Shl heval
  have hsh1 : ((1 : UInt32) &&& 31) = 1 := rfl
  try rw [hsh1] at heval
  obtain ⟨f1, _, heval⟩ := step_localGet heval; rw [h2_4] at heval
  obtain ⟨f1, _, heval⟩ := step_i32GeU heval
  obtain ⟨f1, _, heval⟩ := step_localGet heval; rw [h2_4] at heval
  obtain ⟨f1, _, heval⟩ := step_i32Const heval
  obtain ⟨f1, _, heval⟩ := step_i32LtU heval
  obtain ⟨f1, _, heval⟩ := step_i32And heval
  have hgeFalse : decide ((id + 1) <<< 1 ≥ g 18) = false := by
    rw [decide_eq_false_iff_not]
    intro hge
    have h1 := UInt32.le_iff_toNat_le.mp hge
    have h2 := UInt32.lt_iff_toNat_lt.mp hnoRehash
    change (g 18).toNat ≤ ((g 2 + 1) <<< 1).toNat at h1
    omega
  rw [hgeFalse] at heval
  have hzeroAnd : (boolToU32 false &&& boolToU32 (decide (g 18 < 0x1FFFFF))) = 0 := by
    simp [boolToU32]
  rw [hzeroAnd] at heval
  obtain ⟨fbR, fR, cbR, stR, _, _, hbrR, hcontR⟩ := step_ifElse heval
  simp only [bne_self_eq_false] at hbrR
  -- Else branch: `store32 (lvlHtAddr htSlot) id`
  obtain ⟨fbR, _, hbrR⟩ := step_localGet hbrR; rw [h2_6] at hbrR
  obtain ⟨fbR, _, hbrR⟩ := step_localGet hbrR; rw [h2_9] at hbrR
  obtain ⟨fbR, ea6, m6, _, hea6, hst6, hbrR⟩ := step_i32Store hbrR
  rw [effectiveAddr_zero] at hea6; cases hea6
  obtain ⟨hcbR, rfl⟩ := step_nil hbrR
  have heval := ifElse_normal hcbR hcontR
  obtain ⟨fR, _, heval⟩ := step_localGet heval; rw [h2_9] at heval
  obtain ⟨hcRet, rfl⟩ := step_ret heval
  exact ⟨hcRet, rfl, rfl, m1, m2, m3, m4, m5, hpVal, hst1, hst2, hst3, hst4, hst5, hst6, hhpSpec⟩

/-- Loop induction for `$level_intern` MISS path: probes `j, j+1, ..., k`, hitting `0` at `k`
  and executing `levelInternAllocBranch`. -/
theorem eval_level_intern_miss_loop {m : ByteMem} {g : Nat → UInt32}
    {env : VEnv} {lctx : VLctx} (A : ArenaValid m g env lctx)
    (tag a b : UInt32) {newLvl : VLevel} (hspec : ValidNewLevel A tag a b newLvl)
    (k : Nat)
    (hpre : ∀ j : Nat, j < k →
      let r := m.read32 (lvlHtAddr (levelProbeChain g tag a b j))
      r ≠ 0 ∧ ¬(m.read32 (levelAddr r) = tag ∧ m.read32 (levelAddr r + 4) = a ∧ m.read32 (levelAddr r + 8) = b))
    (hzeroK : m.read32 (lvlHtAddr (levelProbeChain g tag a b k)) = 0)
    (hidLt : (g 2).toNat < Kernel.levelMaxEntries)
    (hnoRehash : ((g 2 + 1) <<< 1) < g 18) :
    ∀ (fuel : Nat) (j : Nat), j ≤ k →
    ∀ (locs : Nat → UInt32) (c : Control) (st' : ByteState),
      locs 0 = tag → locs 1 = a → locs 2 = b →
      locs 4 = g 18 → locs 5 = levelProbeChain g tag a b j →
      byteEvalInstr verticalEnv fuel (.loop .empty levelInternLoopBody)
        { locals := locs, globals := g, mem := m, stack := [] } = .ok c st' →
      c = .ret ∧ st'.stack = [g 2] ∧ st'.globals = setAt g 2 (g 2 + 1) ∧
      ∃ m1 m2 m3 m4 m5 hpVal hVal,
        m.store32 (levelAddr (g 2)) tag = some m1 ∧
        m1.store32 (levelAddr (g 2) + 4) a = some m2 ∧
        m2.store32 (levelAddr (g 2) + 8) b = some m3 ∧
        m3.store32 (levelAddr (g 2) + 12) hVal = some m4 ∧
        m4.store8 ((0x37400000 : UInt32) + g 2) hpVal = some m5 ∧
        m5.store32 (lvlHtAddr (levelProbeChain g tag a b k)) (g 2) = some st'.mem ∧
        (((hpVal &&& 0xFF).toUInt8) != 0) = newLvl.hasParam := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro j hjk locs c st' hl0 hl1 hl2 hl4 hl5 heval
    obtain ⟨fb, cb, st1, hlt1, hbody, hpost⟩ := step_loop_instr heval
    obtain ⟨fb, _, hbody⟩ := step_i32Const hbody
    obtain ⟨fb, _, hbody⟩ := step_localGet hbody; rw [hl5] at hbody
    obtain ⟨fb, _, hbody⟩ := step_i32Const hbody
    obtain ⟨fb, _, hbody⟩ := step_i32Shl hbody
    obtain ⟨fb, _, hbody⟩ := step_i32Add hbody
    obtain ⟨fb, _, hbody⟩ := step_localSet hbody
    let slot := levelProbeChain g tag a b j
    have hsh2 : ((2 : UInt32) &&& 31) = 2 := rfl
    try rw [hsh2] at hbody
    generalize hlocs1 : setAt locs 6 ((0x06000000 : UInt32) + (levelProbeChain g tag a b j <<< 2)) = locs1 at hbody
    have h1_6 : locs1 6 = lvlHtAddr slot := by rw [← hlocs1]; simp [setAt, lvlHtAddr, slot]
    have h1_0 : locs1 0 = tag := by rw [← hlocs1]; simp [setAt, hl0]
    have h1_1 : locs1 1 = a := by rw [← hlocs1]; simp [setAt, hl1]
    have h1_2 : locs1 2 = b := by rw [← hlocs1]; simp [setAt, hl2]
    have h1_4 : locs1 4 = g 18 := by rw [← hlocs1]; simp [setAt, hl4]
    have h1_5 : locs1 5 = slot := by rw [← hlocs1]; simp [setAt, hl5, slot]
    obtain ⟨fb, _, hbody⟩ := step_localGet hbody; rw [h1_6] at hbody
    obtain ⟨fb, _, hbody⟩ := step_i32Load0 hbody
    obtain ⟨fb, _, hbody⟩ := step_localSet hbody
    generalize hlocs2 : setAt locs1 7 (m.read32 (lvlHtAddr slot)) = locs2 at hbody
    have h2_7 : locs2 7 = m.read32 (lvlHtAddr slot) := by rw [← hlocs2]; simp [setAt]
    have h2_6 : locs2 6 = lvlHtAddr slot := by rw [← hlocs2]; simp [setAt, h1_6]
    have h2_0 : locs2 0 = tag := by rw [← hlocs2]; simp [setAt, h1_0]
    have h2_1 : locs2 1 = a := by rw [← hlocs2]; simp [setAt, h1_1]
    have h2_2 : locs2 2 = b := by rw [← hlocs2]; simp [setAt, h1_2]
    have h2_4 : locs2 4 = g 18 := by rw [← hlocs2]; simp [setAt, h1_4]
    have h2_5 : locs2 5 = slot := by rw [← hlocs2]; simp [setAt, h1_5]
    obtain ⟨fb, _, hbody⟩ := step_localGet hbody; rw [h2_7] at hbody
    obtain ⟨fb, _, hbody⟩ := step_i32Eqz hbody
    obtain ⟨fa, fRest, ca, stA, _, _, hbrA, hcontA⟩ := step_ifElse hbody
    by_cases hjkEq : j = k
    · -- At step `k`: `cur = 0`, enter `levelInternAllocBranch`!
      subst hjkEq
      have hz : m.read32 (lvlHtAddr slot) = 0 := hzeroK
      simp only [hz, beq_self_eq_true, boolToU32, show ((1 : UInt32) != 0) = true by decide, ↓reduceIte] at hbrA
      obtain ⟨hca, hstAStk, hstAGlb, m1, m2, m3, m4, m5, hpVal, h1, h2, h3, h4, h5, h6, hhp⟩ :=
        eval_level_intern_alloc_branch A hspec h2_0 h2_1 h2_2 rfl h2_4 h2_6
          (levelProbeChain_le g tag a b j) hidLt hnoRehash hbrA
      obtain ⟨hcbEq, hst1Eq⟩ := ifElse_ret hca hcontA
      subst hcbEq; subst hst1Eq
      rcases hpost with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _⟩ | ⟨_, hcEq, hstEq⟩
      · cases h0
      · cases h0
      · cases h0
      · subst hcEq; subst hstEq
        exact ⟨rfl, hstAStk, hstAGlb, m1, m2, m3, m4, m5, hpVal, locs2 3, h1, h2, h3, h4, h5, h6, hhp⟩
    · -- `j < k`: `cur ≠ 0` and `(tag, a, b)` does NOT match `cur`, advance to `j + 1`!
      have hlt : j < k := Nat.lt_of_le_of_ne hjk hjkEq
      have ⟨hne0, hnomatch⟩ := hpre j hlt
      have hbeqz : (m.read32 (lvlHtAddr slot) == 0) = false := beq_false_of_ne hne0
      simp only [hbeqz, boolToU32] at hbrA
      obtain ⟨hca, hstAEq⟩ := step_nil hbrA
      have hbody := ifElse_normal hca hcontA
      rw [hstAEq] at hbody
      obtain ⟨fRest, _, hbody⟩ := step_i32Const hbody
      obtain ⟨fRest, _, hbody⟩ := step_localGet hbody; rw [h2_7] at hbody
      obtain ⟨fRest, _, hbody⟩ := step_i32Const hbody
      obtain ⟨fRest, _, hbody⟩ := step_i32Shl hbody
      obtain ⟨fRest, _, hbody⟩ := step_i32Add hbody
      obtain ⟨fRest, _, hbody⟩ := step_localSet hbody
      let r := m.read32 (lvlHtAddr slot)
      have hsh4 : ((4 : UInt32) &&& 31) = 4 := rfl
      try rw [hsh4] at hbody
      generalize hlocs3 : setAt locs2 8 ((0x05000000 : UInt32) + (r <<< 4)) = locs3 at hbody
      have h3_8 : locs3 8 = levelAddr r := by rw [← hlocs3]; simp [setAt, levelAddr]
      have h3_0 : locs3 0 = tag := by rw [← hlocs3]; simp [setAt, h2_0]
      have h3_1 : locs3 1 = a := by rw [← hlocs3]; simp [setAt, h2_1]
      have h3_2 : locs3 2 = b := by rw [← hlocs3]; simp [setAt, h2_2]
      have h3_4 : locs3 4 = g 18 := by rw [← hlocs3]; simp [setAt, h2_4]
      have h3_5 : locs3 5 = slot := by rw [← hlocs3]; simp [setAt, h2_5]
      obtain ⟨fRest, _, hbody⟩ := step_localGet hbody; rw [h3_8] at hbody
      obtain ⟨fRest, _, hbody⟩ := step_i32Load0 hbody
      obtain ⟨fRest, _, hbody⟩ := step_localGet hbody; rw [h3_0] at hbody
      obtain ⟨fRest, _, hbody⟩ := step_i32Eq hbody
      obtain ⟨fRest, _, hbody⟩ := step_localGet hbody; rw [h3_8] at hbody
      obtain ⟨fRest, _, hbody⟩ := step_i32Const hbody
      obtain ⟨fRest, _, hbody⟩ := step_i32Add hbody
      obtain ⟨fRest, _, hbody⟩ := step_i32Load0 hbody
      obtain ⟨fRest, _, hbody⟩ := step_localGet hbody; rw [h3_1] at hbody
      obtain ⟨fRest, _, hbody⟩ := step_i32Eq hbody
      obtain ⟨fRest, _, hbody⟩ := step_localGet hbody; rw [h3_8] at hbody
      obtain ⟨fRest, _, hbody⟩ := step_i32Const hbody
      obtain ⟨fRest, _, hbody⟩ := step_i32Add hbody
      obtain ⟨fRest, _, hbody⟩ := step_i32Load0 hbody
      obtain ⟨fRest, _, hbody⟩ := step_localGet hbody; rw [h3_2] at hbody
      obtain ⟨fRest, _, hbody⟩ := step_i32Eq hbody
      obtain ⟨fRest, _, hbody⟩ := step_i32And hbody
      obtain ⟨fRest, _, hbody⟩ := step_i32And hbody
      rw [boolToU32_and, boolToU32_and] at hbody
      have hcondFalse : ((m.read32 (levelAddr r) == tag) &&
          ((m.read32 (levelAddr r + 4) == a) && (m.read32 (levelAddr r + 8) == b))) = false := by
        cases hcond : ((m.read32 (levelAddr r) == tag) &&
            ((m.read32 (levelAddr r + 4) == a) && (m.read32 (levelAddr r + 8) == b)))
        · rfl
        · simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          exact absurd ⟨hcond.1, hcond.2.1, hcond.2.2⟩ hnomatch
      rw [hcondFalse] at hbody
      obtain ⟨fm, fNext, cm, stM, _, _, hbrM, hcontM⟩ := step_ifElse hbody
      simp only [boolToU32] at hbrM
      obtain ⟨hcm, hstMEq⟩ := step_nil hbrM
      have hbody := ifElse_normal hcm hcontM
      rw [hstMEq] at hbody
      obtain ⟨fNext, _, hbody⟩ := step_localGet hbody; rw [h3_5] at hbody
      obtain ⟨fNext, _, hbody⟩ := step_i32Const hbody
      obtain ⟨fNext, _, hbody⟩ := step_i32Add hbody
      obtain ⟨fNext, _, hbody⟩ := step_localGet hbody; rw [h3_4] at hbody
      obtain ⟨fNext, _, hbody⟩ := step_i32And hbody
      obtain ⟨fNext, _, hbody⟩ := step_localSet hbody
      let nextRaw := (slot + 1) &&& g 18
      generalize hlocs4 : setAt locs3 5 nextRaw = locs4 at hbody
      have h4_5 : locs4 5 = nextRaw := by rw [← hlocs4]; simp [setAt]
      obtain ⟨fNext, _, hbody⟩ := step_localGet hbody; rw [h4_5] at hbody
      obtain ⟨fNext, _, hbody⟩ := step_i32Const hbody
      obtain ⟨fNext, _, hbody⟩ := step_i32Eq hbody
      obtain ⟨fw, fBr, cw, stW, _, _, hbrW, hcontW⟩ := step_ifElse hbody
      have hWrap : ∃ locs5 : Nat → UInt32,
          cw = .normal ∧ stW = { locals := locs5, globals := g, mem := m, stack := [] } ∧
          locs5 0 = tag ∧ locs5 1 = a ∧ locs5 2 = b ∧
          locs5 4 = g 18 ∧ locs5 5 = levelProbeChain g tag a b (j + 1) := by
        by_cases hwrap : (nextRaw == 0x1FFFFF) = true
        · simp only [hwrap, boolToU32, show ((1 : UInt32) != 0) = true by decide, ↓reduceIte] at hbrW
          obtain ⟨fw, _, hbrW⟩ := step_i32Const hbrW
          obtain ⟨fw, _, hbrW⟩ := step_localSet hbrW
          obtain ⟨hcw, hstWEq⟩ := step_nil hbrW
          refine ⟨setAt locs4 5 0, hcw, hstWEq, ?_, ?_, ?_, ?_, ?_⟩
          · rw [← hlocs4]; simp [setAt, h3_0]
          · rw [← hlocs4]; simp [setAt, h3_1]
          · rw [← hlocs4]; simp [setAt, h3_2]
          · rw [← hlocs4]; simp [setAt, h3_4]
          · simp [setAt, levelProbeChain, levelNextSlot, nextRaw, slot, hwrap]
        · have hwf : (nextRaw == 0x1FFFFF) = false := Bool.eq_false_iff.mpr hwrap
          simp only [hwf, boolToU32] at hbrW
          obtain ⟨hcw, hstWEq⟩ := step_nil hbrW
          refine ⟨locs4, hcw, hstWEq, ?_, ?_, ?_, ?_, ?_⟩
          · rw [← hlocs4]; simp [setAt, h3_0]
          · rw [← hlocs4]; simp [setAt, h3_1]
          · rw [← hlocs4]; simp [setAt, h3_2]
          · rw [← hlocs4]; simp [setAt, h3_4]
          · rw [← hlocs4]; simp [setAt, levelProbeChain, levelNextSlot, nextRaw, slot, hwf]
      obtain ⟨locs5, hcw, hstWEq, h5_0, h5_1, h5_2, h5_4, h5_5⟩ := hWrap
      have hbody := ifElse_normal hcw hcontW
      rw [hstWEq] at hbody
      obtain ⟨hcbBr, hst1Eq⟩ := step_br hbody
      rcases hpost with ⟨h0, _⟩ | ⟨_, hre⟩ | ⟨_, h0, _⟩ | ⟨h0, _⟩
      · cases hcbBr ▸ h0
      · rw [hst1Eq] at hre
        exact ih _ (by omega) (j + 1) (by omega) locs5 c st' h5_0 h5_1 h5_2 h5_4 h5_5 hre
      · cases hcbBr ▸ h0
      · cases hcbBr ▸ h0

end Proofs.ArenaAlloc
