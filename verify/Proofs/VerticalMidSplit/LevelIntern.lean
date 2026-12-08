import Proofs.VerticalMidSplit.Decode

namespace Proofs.VerticalMid

open Wasm Kernel Spec Generated.Vertical Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf

-- =============================================================================
-- 7. `$level_mk_succ` (func 30) → `$level_intern` (func 29): Cache-Hit Soundness
-- =============================================================================

/-- Exact mirror of `$hash_mix` (func 20). -/
def hashMixVal (a b : UInt32) : UInt32 :=
  let h := a ^^^ (b * (0x9E3779B1 : UInt32))
  let h := (h ^^^ (h >>> 16)) * (0x85EBCA6B : UInt32)
  h ^^^ (h >>> 13)

theorem eval_hash_mix_exact {fuel : Nat} {a b : UInt32} {g : Nat → UInt32} {m : ByteMem}
    {c : Control} {st' : ByteState}
    (h : byteEvalInstrs verticalEnv fuel hashMixInstrs
          { locals := initLocals [a, b], globals := g, mem := m, stack := [] } = .ok c st') :
    c = .normal ∧ st'.stack = [hashMixVal a b] ∧ st'.globals = g ∧ st'.mem = m := by
  unfold hashMixInstrs at h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  obtain ⟨fuel, _, h⟩ := step_i32Const h
  obtain ⟨fuel, _, h⟩ := step_i32Mul h
  obtain ⟨fuel, _, h⟩ := step_i32Xor h
  obtain ⟨fuel, _, h⟩ := step_localSet h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  obtain ⟨fuel, _, h⟩ := step_i32Const h
  obtain ⟨fuel, _, h⟩ := step_i32ShrU h
  obtain ⟨fuel, _, h⟩ := step_i32Xor h
  obtain ⟨fuel, _, h⟩ := step_i32Const h
  obtain ⟨fuel, _, h⟩ := step_i32Mul h
  obtain ⟨fuel, _, h⟩ := step_localSet h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  obtain ⟨fuel, _, h⟩ := step_i32Const h
  obtain ⟨fuel, _, h⟩ := step_i32ShrU h
  obtain ⟨fuel, _, h⟩ := step_i32Xor h
  obtain ⟨hc, rfl⟩ := step_nil h
  have h16 : (16 &&& 31 : UInt32) = 16 := rfl
  have h13 : (13 &&& 31 : UInt32) = 13 := rfl
  refine ⟨hc, ?_, rfl, rfl⟩
  rw [h16, h13]; rfl

def levelHashSlot (g : Nat → UInt32) (tag a b : UInt32) : UInt32 :=
  let s := hashMixVal (hashMixVal tag a) b &&& g 18
  if s == 0x1FFFFF then 0 else s

def levelNextSlot (g : Nat → UInt32) (s : UInt32) : UInt32 :=
  let s' := (s + 1) &&& g 18
  if s' == 0x1FFFFF then 0 else s'

def levelProbeChain (g : Nat → UInt32) (tag a b : UInt32) : Nat → UInt32
  | 0     => levelHashSlot g tag a b
  | k + 1 => levelNextSlot g (levelProbeChain g tag a b k)

theorem levelProbeChain_le (g : Nat → UInt32) (tag a b : UInt32) :
    ∀ k : Nat, (levelProbeChain g tag a b k).toNat ≤ (g 18).toNat
  | 0 => by
    dsimp only [levelProbeChain, levelHashSlot]
    split
    · exact Nat.zero_le _
    · rw [UInt32.toNat_and]; exact Nat.and_le_right
  | k + 1 => by
    dsimp only [levelProbeChain, levelNextSlot]
    split
    · exact Nat.zero_le _
    · rw [UInt32.toNat_and]; exact Nat.and_le_right

/-- `levelInternCached m g tag a b`: `(tag, a, b)` is already interned in the level
    hash table along its probe chain before any empty (`0`) slot. -/
def levelInternCached (m : ByteMem) (g : Nat → UInt32) (tag a b : UInt32) : Prop :=
  ∃ k : Nat,
    (∀ j : Nat, j ≤ k → m.read32 (lvlHtAddr (levelProbeChain g tag a b j)) ≠ 0) ∧
    let r := m.read32 (lvlHtAddr (levelProbeChain g tag a b k))
    m.read32 (levelAddr r) = tag ∧
    m.read32 (levelAddr r + 4) = a ∧
    m.read32 (levelAddr r + 8) = b

theorem eval_level_intern_loop_cached {m : ByteMem} {g : Nat → UInt32} (tag a b : UInt32)
    (allocBranch : List Instr) (k : Nat)
    (hnoZero : ∀ j : Nat, j ≤ k → m.read32 (lvlHtAddr (levelProbeChain g tag a b j)) ≠ 0)
    (hmatchK : let r := m.read32 (lvlHtAddr (levelProbeChain g tag a b k))
               m.read32 (levelAddr r) = tag ∧
               m.read32 (levelAddr r + 4) = a ∧
               m.read32 (levelAddr r + 8) = b) :
    ∀ (fuel : Nat) (p : Nat) (loc : Nat → UInt32) (c : Control) (st' : ByteState),
      p ≤ k →
      loc 0 = tag → loc 1 = a → loc 2 = b → loc 4 = g 18 →
      loc 5 = levelProbeChain g tag a b p →
      byteEvalInstr verticalEnv fuel
        (.loop .empty
          [.i32Const 0x06000000, .localGet 5, .i32Const 2, .i32Shl, .i32Add, .localSet 6,
           .localGet 6, .i32Load 2 0, .localSet 7,
           .localGet 7, .i32Eqz, .ifElse .empty allocBranch [],
           .i32Const 0x05000000, .localGet 7, .i32Const 4, .i32Shl, .i32Add, .localSet 8,
           .localGet 8, .i32Load 2 0, .localGet 0, .i32Eq,
           .localGet 8, .i32Const 4, .i32Add, .i32Load 2 0, .localGet 1, .i32Eq,
           .localGet 8, .i32Const 8, .i32Add, .i32Load 2 0, .localGet 2, .i32Eq,
           .i32And, .i32And,
           .ifElse .empty [.localGet 7, .ret] [],
           .localGet 5, .i32Const 1, .i32Add, .localGet 4, .i32And, .localSet 5,
           .localGet 5, .i32Const 0x1FFFFF, .i32Eq,
           .ifElse .empty [.i32Const 0, .localSet 5] [],
           .br 0])
        ⟨loc, g, m, []⟩ = .ok c st' →
      c = .ret ∧ st'.globals = g ∧ st'.mem = m ∧
      ∃ r : UInt32, st'.stack = [r] ∧ r ≠ 0 ∧
        (∃ s : UInt32, s.toNat ≤ (g 18).toNat ∧ m.read32 (lvlHtAddr s) = r) ∧
        m.read32 (levelAddr r) = tag ∧
        m.read32 (levelAddr r + 4) = a ∧
        m.read32 (levelAddr r + 8) = b := by
  intro fuel
  refine Nat.strongRecOn fuel ?_
  intro fuel ih p loc c st' hpLe hl0 hl1 hl2 hl4 hl5 hloop
  obtain ⟨fb, cb, st1, hlt, hb, hcont⟩ := step_loop_instr hloop
  obtain ⟨fb, _, hb⟩ := step_i32Const hb
  obtain ⟨fb, _, hb⟩ := step_localGet hb; rw [hl5] at hb
  obtain ⟨fb, _, hb⟩ := step_i32Const hb
  obtain ⟨fb, _, hb⟩ := step_i32Shl hb
  obtain ⟨fb, _, hb⟩ := step_i32Add hb
  have h2 : (2 &&& 31 : UInt32) = 2 := rfl
  rw [h2] at hb
  obtain ⟨fb, _, hb⟩ := step_localSet hb
  obtain ⟨fb, _, hb⟩ := step_localGet hb
  obtain ⟨fb, _, hb⟩ := step_i32Load0 hb
  obtain ⟨fb, _, hb⟩ := step_localSet hb
  let curSlot := levelProbeChain g tag a b p
  let r : UInt32 := m.read32 (lvlHtAddr curSlot)
  have hrNe0 : r ≠ 0 := hnoZero p hpLe
  let loc7 := setAt (setAt loc 6 (lvlHtAddr curSlot)) 7 r
  have hl7_7 : loc7 7 = r := rfl
  have hl7_0 : loc7 0 = tag := by simp only [loc7, setAt, hl0]; rfl
  have hl7_1 : loc7 1 = a := by simp only [loc7, setAt, hl1]; rfl
  have hl7_2 : loc7 2 = b := by simp only [loc7, setAt, hl2]; rfl
  have hl7_4 : loc7 4 = g 18 := by simp only [loc7, setAt, hl4]; rfl
  have hl7_5 : loc7 5 = curSlot := hl5
  obtain ⟨fb, _, hb⟩ := step_localGet hb
  change byteEvalInstrs verticalEnv fb _ ⟨loc7, g, m, loc7 7 :: []⟩ = _ at hb
  rw [hl7_7] at hb
  obtain ⟨fb, _, hb⟩ := step_i32Eqz hb
  obtain ⟨fb1, fb, cb1, st2, _, _, hb1, hcont1⟩ := step_ifElse hb
  rw [boolToU32_ne_zero] at hb1
  have hr0F : (r == 0) = false := beq_false_of_ne hrNe0
  rw [hr0F] at hb1; simp only [Bool.false_eq_true, ↓reduceIte] at hb1
  obtain ⟨hcb1, rfl⟩ := step_nil hb1
  rcases hcont1 with ⟨_, hb⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _⟩
  · obtain ⟨fb, _, hb⟩ := step_i32Const hb
    obtain ⟨fb, _, hb⟩ := step_localGet hb; rw [hl7_7] at hb
    obtain ⟨fb, _, hb⟩ := step_i32Const hb
    obtain ⟨fb, _, hb⟩ := step_i32Shl hb
    obtain ⟨fb, _, hb⟩ := step_i32Add hb
    have h4 : (4 &&& 31 : UInt32) = 4 := rfl
    rw [h4] at hb
    obtain ⟨fb, _, hb⟩ := step_localSet hb
    let loc8 := setAt loc7 8 (levelAddr r)
    have hl8_8 : loc8 8 = levelAddr r := rfl
    have hl8_0 : loc8 0 = tag := by simp only [loc8, setAt, hl7_0]; rfl
    have hl8_1 : loc8 1 = a := by simp only [loc8, setAt, hl7_1]; rfl
    have hl8_2 : loc8 2 = b := by simp only [loc8, setAt, hl7_2]; rfl
    have hl8_4 : loc8 4 = g 18 := by simp only [loc8, setAt, hl7_4]; rfl
    have hl8_5 : loc8 5 = curSlot := hl7_5
    have hl8_7 : loc8 7 = r := hl7_7
    obtain ⟨fb, _, hb⟩ := step_localGet hb
    change byteEvalInstrs verticalEnv fb _ ⟨loc8, g, m, loc8 8 :: []⟩ = _ at hb
    rw [hl8_8] at hb
    obtain ⟨fb, _, hb⟩ := step_i32Load0 hb
    obtain ⟨fb, _, hb⟩ := step_localGet hb; rw [hl8_0] at hb
    obtain ⟨fb, _, hb⟩ := step_i32Eq hb
    obtain ⟨fb, _, hb⟩ := step_localGet hb; rw [hl8_8] at hb
    obtain ⟨fb, _, hb⟩ := step_i32Const hb
    obtain ⟨fb, _, hb⟩ := step_i32Add hb
    obtain ⟨fb, _, hb⟩ := step_i32Load0 hb
    obtain ⟨fb, _, hb⟩ := step_localGet hb; rw [hl8_1] at hb
    obtain ⟨fb, _, hb⟩ := step_i32Eq hb
    obtain ⟨fb, _, hb⟩ := step_localGet hb; rw [hl8_8] at hb
    obtain ⟨fb, _, hb⟩ := step_i32Const hb
    obtain ⟨fb, _, hb⟩ := step_i32Add hb
    obtain ⟨fb, _, hb⟩ := step_i32Load0 hb
    obtain ⟨fb, _, hb⟩ := step_localGet hb; rw [hl8_2] at hb
    obtain ⟨fb, _, hb⟩ := step_i32Eq hb
    obtain ⟨fb, _, hb⟩ := step_i32And hb
    obtain ⟨fb, _, hb⟩ := step_i32And hb
    obtain ⟨fb2, fb, cb2, st3, _, _, hb2, hcont2⟩ := step_ifElse hb
    let c0 := m.read32 (levelAddr r) == tag
    let c1 := m.read32 (levelAddr r + 4) == a
    let c2 := m.read32 (levelAddr r + 8) == b
    by_cases hmatch : (boolToU32 c0 &&& (boolToU32 c1 &&& boolToU32 c2)) != 0
    · rw [if_pos hmatch] at hb2
      obtain ⟨fb2, _, hb2⟩ := step_localGet hb2; rw [hl8_7] at hb2
      obtain ⟨hcb2, rfl⟩ := step_ret hb2
      have hc012 : c0 = true ∧ c1 = true ∧ c2 = true := by
        cases hc0 : c0 <;> cases hc1 : c1 <;> cases hc2 : c2 <;>
          simp [hc0, hc1, hc2, boolToU32] at hmatch ⊢
      rcases hcont2 with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, rfl, rfl⟩
      · cases hcb2.symm.trans h0
      · cases hcb2.symm.trans h0
      · cases hcb2.symm.trans h0
      · rcases hcont with ⟨h0, _, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, rfl, rfl⟩
        · cases h0
        · cases h0
        · cases h0
        · exact ⟨rfl, rfl, rfl, r, rfl, hrNe0,
            ⟨curSlot, levelProbeChain_le g tag a b p, rfl⟩,
            eq_of_beq hc012.1, eq_of_beq hc012.2.1, eq_of_beq hc012.2.2⟩
    · have hpLt : p < k := Decidable.byContradiction fun hge => by
        have hpEq : p = k := by omega
        subst hpEq
        apply hmatch
        obtain ⟨hm0, hm1, hm2⟩ := hmatchK
        simp [c0, c1, c2, r, curSlot, hm0, hm1, hm2, boolToU32]
      rw [if_neg hmatch] at hb2
      obtain ⟨hcb2, rfl⟩ := step_nil hb2
      rcases hcont2 with ⟨_, hb⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _⟩
      · obtain ⟨fb, _, hb⟩ := step_localGet hb; rw [hl8_5] at hb
        obtain ⟨fb, _, hb⟩ := step_i32Const hb
        obtain ⟨fb, _, hb⟩ := step_i32Add hb
        obtain ⟨fb, _, hb⟩ := step_localGet hb; rw [hl8_4] at hb
        obtain ⟨fb, _, hb⟩ := step_i32And hb
        obtain ⟨fb, _, hb⟩ := step_localSet hb
        let nxt := (curSlot + 1) &&& g 18
        let locN := setAt loc8 5 nxt
        obtain ⟨fb, _, hb⟩ := step_localGet hb
        obtain ⟨fb, _, hb⟩ := step_i32Const hb
        obtain ⟨fb, _, hb⟩ := step_i32Eq hb
        obtain ⟨fb3, fb, cb3, st4, _, _, hb3, hcont3⟩ := step_ifElse hb
        rw [boolToU32_ne_zero] at hb3
        change byteEvalInstrs verticalEnv fb3 (if (nxt == 0x1FFFFF) = true then _ else _) _ = _ at hb3
        by_cases hwrap : (nxt == 0x1FFFFF) = true
        · rw [hwrap] at hb3; simp only [↓reduceIte] at hb3
          obtain ⟨fb3, _, hb3⟩ := step_i32Const hb3
          obtain ⟨fb3, _, hb3⟩ := step_localSet hb3
          obtain ⟨hcb3, rfl⟩ := step_nil hb3
          rcases hcont3 with ⟨_, hb⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _⟩
          · obtain ⟨hcb, rfl⟩ := step_br hb
            rcases hcont with ⟨h0, _, _⟩ | ⟨_, hrec⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _⟩
            · cases hcb.symm.trans h0
            · exact ih _ hlt (p + 1) _ c st' (by omega)
                (by simp only [setAt, locN, hl8_0]; rfl)
                (by simp only [setAt, locN, hl8_1]; rfl)
                (by simp only [setAt, locN, hl8_2]; rfl)
                (by simp only [setAt, locN, hl8_4]; rfl)
                (by show (0 : UInt32) = levelProbeChain g tag a b (p + 1)
                    simp only [levelProbeChain, levelNextSlot]; rw [if_pos hwrap])
                hrec
            · cases hcb.symm.trans h0
            · cases hcb.symm.trans h0
          · cases hcb3.symm.trans h0
          · cases hcb3.symm.trans h0
          · cases hcb3.symm.trans h0
        · simp only [Bool.not_eq_true] at hwrap
          rw [hwrap] at hb3; simp only [Bool.false_eq_true, ↓reduceIte] at hb3
          obtain ⟨hcb3, rfl⟩ := step_nil hb3
          rcases hcont3 with ⟨_, hb⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _⟩
          · obtain ⟨hcb, rfl⟩ := step_br hb
            rcases hcont with ⟨h0, _, _⟩ | ⟨_, hrec⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _⟩
            · cases hcb.symm.trans h0
            · exact ih _ hlt (p + 1) _ c st' (by omega)
                (by simp only [locN, setAt, hl8_0]; rfl)
                (by simp only [locN, setAt, hl8_1]; rfl)
                (by simp only [locN, setAt, hl8_2]; rfl)
                (by simp only [locN, setAt, hl8_4]; rfl)
                (by show nxt = levelProbeChain g tag a b (p + 1)
                    simp only [levelProbeChain, levelNextSlot]; rw [if_neg (by rw [hwrap]; decide)])
                hrec
            · cases hcb.symm.trans h0
            · cases hcb.symm.trans h0
          · cases hcb3.symm.trans h0
          · cases hcb3.symm.trans h0
          · cases hcb3.symm.trans h0
      · cases hcb2.symm.trans h0
      · cases hcb2.symm.trans h0
      · cases hcb2.symm.trans h0
  · cases hcb1.symm.trans h0
  · cases hcb1.symm.trans h0
  · cases hcb1.symm.trans h0

/-- `$level_intern` (func 29) on a cached `(tag, a, b)`: returns `[r]` with exact
    fields `(tag, a, b)`, `A.levelValid r`, and unchanged `g, m`! -/
theorem eval_level_intern_cached {fuel : Nat} {m : ByteMem} {g : Nat → UInt32}
    {env : VEnv} {lctx : VLctx} (A : ArenaValid m g env lctx)
    {tag a b : UInt32} (hcached : levelInternCached m g tag a b)
    {allocBranch : List Instr} {c : Control} {st' : ByteState}
    (h : byteEvalInstrs verticalEnv fuel
          [.localGet 0, .localGet 1, .call FuncId.hash_mix, .localSet 3,
           .localGet 3, .localGet 2, .call FuncId.hash_mix, .localSet 3,
           .globalGet 18, .localSet 4,
           .localGet 3, .localGet 4, .i32And, .localSet 5,
           .localGet 5, .i32Const 0x1FFFFF, .i32Eq,
           .ifElse .empty [.i32Const 0, .localSet 5] [],
           .loop .empty
             [.i32Const 0x06000000, .localGet 5, .i32Const 2, .i32Shl, .i32Add, .localSet 6,
              .localGet 6, .i32Load 2 0, .localSet 7,
              .localGet 7, .i32Eqz, .ifElse .empty allocBranch [],
              .i32Const 0x05000000, .localGet 7, .i32Const 4, .i32Shl, .i32Add, .localSet 8,
              .localGet 8, .i32Load 2 0, .localGet 0, .i32Eq,
              .localGet 8, .i32Const 4, .i32Add, .i32Load 2 0, .localGet 1, .i32Eq,
              .localGet 8, .i32Const 8, .i32Add, .i32Load 2 0, .localGet 2, .i32Eq,
              .i32And, .i32And,
              .ifElse .empty [.localGet 7, .ret] [],
              .localGet 5, .i32Const 1, .i32Add, .localGet 4, .i32And, .localSet 5,
              .localGet 5, .i32Const 0x1FFFFF, .i32Eq,
              .ifElse .empty [.i32Const 0, .localSet 5] [],
              .br 0],
           .i32Const 0]
          { locals := initLocals [tag, a, b], globals := g, mem := m, stack := [] } = .ok c st') :
    c = .ret ∧ st'.globals = g ∧ st'.mem = m ∧
    ∃ r : UInt32, st'.stack = [r] ∧ r ≠ 0 ∧ A.lvlValid r ∧
      m.read32 (levelAddr r) = tag ∧
      m.read32 (levelAddr r + 4) = a ∧
      m.read32 (levelAddr r + 8) = b := by
  obtain ⟨k, hnoZero, hmatchK⟩ := hcached
  obtain ⟨fuel, _, h⟩ := step_localGet h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  obtain ⟨_, fuel, _, _, _, _, _, _, _, hpop1, _, hev1, htake1, h⟩ :=
    step_call (show verticalEnv 20 = some _ from rfl) decode_hash_mix h
  simp only [popArgs] at hpop1; cases hpop1
  obtain ⟨_, hs1, hg1, hm1⟩ := eval_hash_mix_exact hev1
  rw [hs1] at htake1; simp only [takeResults] at htake1; cases htake1
  rw [hg1, hm1] at h; simp only [List.cons_append, List.nil_append] at h
  obtain ⟨fuel, _, h⟩ := step_localSet h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  obtain ⟨_, fuel, _, _, _, _, _, _, _, hpop2, _, hev2, htake2, h⟩ :=
    step_call (show verticalEnv 20 = some _ from rfl) decode_hash_mix h
  simp only [popArgs] at hpop2; cases hpop2
  obtain ⟨_, hs2, hg2, hm2⟩ := eval_hash_mix_exact hev2
  rw [hs2] at htake2; simp only [takeResults] at htake2; cases htake2
  rw [hg2, hm2] at h; simp only [List.cons_append, List.nil_append] at h
  obtain ⟨fuel, _, h⟩ := step_localSet h
  obtain ⟨fuel, _, h⟩ := step_globalGet h
  obtain ⟨fuel, _, h⟩ := step_localSet h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  obtain ⟨fuel, _, h⟩ := step_i32And h
  obtain ⟨fuel, _, h⟩ := step_localSet h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  obtain ⟨fuel, _, h⟩ := step_i32Const h
  obtain ⟨fuel, _, h⟩ := step_i32Eq h
  obtain ⟨fb0, fuel, cb0, st0, _, _, hb0, hcont0⟩ := step_ifElse h
  rw [boolToU32_ne_zero] at hb0
  let s0 := hashMixVal (hashMixVal tag a) b &&& g 18
  change byteEvalInstrs verticalEnv fb0 (if (s0 == 0x1FFFFF) = true then _ else _) _ = _ at hb0
  have hrunLoop : ∀ locF : Nat → UInt32,
      locF 0 = tag → locF 1 = a → locF 2 = b → locF 4 = g 18 →
      locF 5 = levelProbeChain g tag a b 0 →
      byteEvalInstrs verticalEnv fuel
        [.loop .empty
           [.i32Const 0x06000000, .localGet 5, .i32Const 2, .i32Shl, .i32Add, .localSet 6,
            .localGet 6, .i32Load 2 0, .localSet 7,
            .localGet 7, .i32Eqz, .ifElse .empty allocBranch [],
            .i32Const 0x05000000, .localGet 7, .i32Const 4, .i32Shl, .i32Add, .localSet 8,
            .localGet 8, .i32Load 2 0, .localGet 0, .i32Eq,
            .localGet 8, .i32Const 4, .i32Add, .i32Load 2 0, .localGet 1, .i32Eq,
            .localGet 8, .i32Const 8, .i32Add, .i32Load 2 0, .localGet 2, .i32Eq,
            .i32And, .i32And,
            .ifElse .empty [.localGet 7, .ret] [],
            .localGet 5, .i32Const 1, .i32Add, .localGet 4, .i32And, .localSet 5,
            .localGet 5, .i32Const 0x1FFFFF, .i32Eq,
            .ifElse .empty [.i32Const 0, .localSet 5] [],
            .br 0],
         .i32Const 0]
        ⟨locF, g, m, []⟩ = .ok c st' →
      c = .ret ∧ st'.globals = g ∧ st'.mem = m ∧
      ∃ r : UInt32, st'.stack = [r] ∧ r ≠ 0 ∧ A.lvlValid r ∧
        m.read32 (levelAddr r) = tag ∧
        m.read32 (levelAddr r + 4) = a ∧
        m.read32 (levelAddr r + 8) = b := by
    intro locF hf0 hf1 hf2 hf4 hf5 htail
    obtain ⟨fl, _, cl, stl, _, _, hlp, hcontl⟩ := step_loop_head htail
    obtain ⟨rfl, hgl, hml, r, hstkr, hrNe0, ⟨s, hsLe, hsr⟩, hrt, hra, hrb⟩ :=
      eval_level_intern_loop_cached tag a b allocBranch k hnoZero hmatchK fl 0 locF cl stl
        (Nat.zero_le _) hf0 hf1 hf2 hf4 hf5 hlp
    rcases hcontl with ⟨h0, _⟩ | ⟨_, rfl, rfl⟩
    · cases h0
    · have hvr : A.lvlValid r := by
        have hlv := A.lvl_ht_sound s hsLe (by rw [hsr]; exact hrNe0)
        rw [hsr] at hlv; exact hlv
      exact ⟨rfl, hgl, hml, r, hstkr, hrNe0, hvr, hrt, hra, hrb⟩
  by_cases hwrap : (s0 == 0x1FFFFF) = true
  · rw [if_pos hwrap] at hb0
    obtain ⟨fb0, _, hb0⟩ := step_i32Const hb0
    obtain ⟨fb0, _, hb0⟩ := step_localSet hb0
    obtain ⟨hcb0, rfl⟩ := step_nil hb0
    rcases hcont0 with ⟨_, h⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _⟩
    · exact hrunLoop _ rfl rfl rfl rfl
        (by show (0 : UInt32) = levelProbeChain g tag a b 0
            simp only [levelProbeChain, levelHashSlot]; rw [if_pos hwrap]) h
    · cases hcb0.symm.trans h0
    · cases hcb0.symm.trans h0
    · cases hcb0.symm.trans h0
  · simp only [Bool.not_eq_true] at hwrap
    rw [hwrap] at hb0; simp only [Bool.false_eq_true, ↓reduceIte] at hb0
    obtain ⟨hcb0, rfl⟩ := step_nil hb0
    rcases hcont0 with ⟨_, h⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _⟩
    · exact hrunLoop _ rfl rfl rfl rfl
        (by show s0 = levelProbeChain g tag a b 0
            simp only [levelProbeChain, levelHashSlot]; rw [if_neg (by rw [hwrap]; decide)]) h
    · cases hcb0.symm.trans h0
    · cases hcb0.symm.trans h0
    · cases hcb0.symm.trans h0

/-- `$level_mk_succ` (func 30 → 29) on a cached `Succ u`: returns `[r]` with
    `A.lvlValid r`, `A.denoteLevel r = .succ (A.denoteLevel u)`, and unchanged `g, m`! -/
theorem eval_level_mk_succ_cached {fuel : Nat} {m : ByteMem} {g : Nat → UInt32}
    {env : VEnv} {lctx : VLctx} (A : ArenaValid m g env lctx)
    {u : UInt32} (hcached : levelInternCached m g 1 u 0)
    {c : Control} {st' : ByteState}
    (h : byteEvalInstrs verticalEnv fuel [.i32Const 1, .localGet 0, .i32Const 0, .call FuncId.level_intern]
          { locals := initLocals [u], globals := g, mem := m, stack := [] } = .ok c st') :
    c = .normal ∧ st'.globals = g ∧ st'.mem = m ∧
    ∃ r : UInt32, st'.stack = [r] ∧ A.lvlValid r ∧ A.denoteLevel r = .succ (A.denoteLevel u) := by
  obtain ⟨fuel, _, h⟩ := step_i32Const h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  obtain ⟨fuel, _, h⟩ := step_i32Const h
  obtain ⟨allocBranch, hdec29⟩ := decode_level_intern_struct
  obtain ⟨_, fuel, _, _, _, _, _, _, _, hpop, _, hev29, htake29, h⟩ :=
    step_call (show verticalEnv 29 = some _ from rfl) hdec29 h
  simp only [popArgs] at hpop; cases hpop
  obtain ⟨_, hg29, hm29, r, hs29, hrNe0, hvr, hrt, hra, _⟩ := eval_level_intern_cached A hcached hev29
  rw [hs29] at htake29; simp only [takeResults] at htake29; cases htake29
  rw [hg29, hm29] at h; simp only [List.cons_append, List.nil_append] at h
  obtain ⟨hc, rfl⟩ := step_nil h
  have hden : A.denoteLevel r = .succ (A.denoteLevel u) := by
    have hns := A.lvl_node_spec r hvr
    dsimp only at hns
    cases hd : A.denoteLevel r with
    | zero => rw [hd] at hns; exact absurd hns hrNe0
    | succ sub =>
      rw [hd] at hns
      obtain ⟨_, _, _, hsub⟩ := hns
      rw [hra] at hsub; rw [hsub]
    | max _ _ => rw [hd] at hns; rw [hrt] at hns; cases hns.2.1
    | imax _ _ => rw [hd] at hns; rw [hrt] at hns; cases hns.2.1
    | param _ => rw [hd] at hns; rw [hrt] at hns; cases hns.2.1
  exact ⟨hc, rfl, rfl, r, rfl, hvr, hden⟩


end Proofs.VerticalMid
