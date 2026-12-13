import Proofs.KernelWitness.Trace

/-!
  `Proofs.KernelWitness.WordMem` — Sparse 32-Bit Aligned Word Memory (`WordMap`)
  and Soundness Equivalence (`MemAgrees`) Against `Wasm.ByteMem`.
-/

namespace Proofs.KernelWitness

open Wasm Kernel Generated.Vertical Generated.All Proofs.InitValid

/-- Sparse 32-bit aligned word map representing a `ByteMem` of size `Kernel.memSizeBytes`. -/
abbrev WordMap := List (UInt32 × UInt32)

def wLookup : WordMap → UInt32 → UInt32
  | [], _ => 0
  | (k, v) :: rest, base => if k == base then v else wLookup rest base

def wUpdate : WordMap → UInt32 → UInt32 → WordMap
  | [], base, val => [(base, val)]
  | (k, old) :: rest, base, val =>
    if k == base then (k, val) :: rest else (k, old) :: wUpdate rest base val

def wGet8 (wm : WordMap) (a : UInt32) : UInt8 :=
  (wLookup wm (a &&& 0xFFFFFFFC) >>> ((a &&& 3) <<< 3)).toUInt8

def wSet8 (wm : WordMap) (a : UInt32) (b : UInt8) : WordMap :=
  wUpdate wm (a &&& 0xFFFFFFFC)
    ((wLookup wm (a &&& 0xFFFFFFFC) &&& ~~~((0xFF : UInt32) <<< ((a &&& 3) <<< 3))) |||
     (b.toUInt32 <<< ((a &&& 3) <<< 3)))

def wGet32 (wm : WordMap) (a : UInt32) : UInt32 :=
  if (a &&& 3) == 0 then wLookup wm a
  else
    (wGet8 wm a).toUInt32 ||| ((wGet8 wm (a + 1)).toUInt32 <<< 8) |||
    ((wGet8 wm (a + 2)).toUInt32 <<< 16) ||| ((wGet8 wm (a + 3)).toUInt32 <<< 24)

def wSet32 (wm : WordMap) (a : UInt32) (v : UInt32) : WordMap :=
  if (a &&& 3) == 0 then wUpdate wm a v
  else
    wSet8 (wSet8 (wSet8 (wSet8 wm a v.toUInt8) (a + 1) (v >>> 8).toUInt8)
      (a + 2) (v >>> 16).toUInt8) (a + 3) (v >>> 24).toUInt8

def wFill (wm : WordMap) (dst : UInt32) (val : UInt8) : Nat → Nat → WordMap
  | _, 0 => wm
  | i, k + 1 => wFill (wSet8 wm (dst + UInt32.ofNat i) val) dst val (i + 1) k

/-- Extensional agreement between a `WordMap` and a `Wasm.ByteMem` (independent of `writeLog`). -/
def MemAgrees (wm : WordMap) (m : ByteMem) : Prop :=
  m.sizeBytes = Kernel.memSizeBytes ∧ ∀ a : UInt32, m.read8 a = wGet8 wm a

private theorem wLookup_wUpdate (wm : WordMap) (base val x : UInt32) :
    wLookup (wUpdate wm base val) x = if x == base then val else wLookup wm x := by
  induction wm with
  | nil =>
    simp only [wUpdate, wLookup]
    by_cases h : base = x
    · subst h; simp
    · simp [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]
  | cons hd tl ih =>
    rcases hd with ⟨k, old⟩
    simp only [wUpdate]
    split
    · next hk =>
      have hkEq : k = base := eq_of_beq hk
      subst hkEq
      simp only [wLookup]
      by_cases hx : k = x
      · subst hx; simp
      · simp [beq_false_of_ne hx, beq_false_of_ne (Ne.symm hx)]
    · next hk =>
      simp only [wLookup]
      by_cases hkx : k = x
      · subst hkx
        have hxb : (k == base) = false := by
          cases h : (k == base)
          · rfl
          · exact absurd h hk
        simp [hxb]
      · simp [beq_false_of_ne hkx, ih]

private theorem u32_and3_lt4 (x : UInt32) : (x &&& 3).toNat < 4 := by
  rw [UInt32.toNat_and]; have h3 : (3 : UInt32).toNat = 3 := rfl
  rw [h3]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by omega)

private theorem u32_decomp (x : UInt32) :
    (x &&& 0xFFFFFFFC).toNat = (x.toNat / 4) * 4 ∧
    (x &&& 3).toNat = x.toNat % 4 := by
  have hlt := x.toNat_lt
  constructor
  · have hmask : (0xFFFFFFFC : UInt32).toNat = 2 ^ 32 - 4 := by decide
    rw [UInt32.toNat_and, hmask]
    apply Nat.eq_of_testBit_eq; intro i
    by_cases hi : i < 32
    · rw [Nat.testBit_and]
      have hmul : (x.toNat / 4) * 4 = (x.toNat >>> 2) <<< 2 := by
        rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
      rw [hmul, Nat.testBit_shiftLeft]
      by_cases hi2 : i < 2
      · have h0 : (2 ^ 32 - 4).testBit i = false := by
          match i with | 0 => decide | 1 => decide | _ + 2 => omega
        simp [h0, show ¬(2 ≤ i) by omega]
      · have h1 : (2 ^ 32 - 4).testBit i = true := by
          have hsub : 2 ^ 32 - 4 = (2 ^ 30 - 1) <<< 2 := by decide
          rw [hsub, Nat.testBit_shiftLeft, decide_eq_true (by omega), Bool.true_and,
            Nat.testBit_two_pow_sub_one]
          exact decide_eq_true (by omega)
        rw [h1, Bool.and_true, decide_eq_true (by omega), Bool.true_and,
          Nat.testBit_shiftRight, show 2 + (i - 2) = i by omega]
    · have hle : x.toNat &&& (2 ^ 32 - 4) < 2 ^ i :=
        Nat.lt_of_le_of_lt Nat.and_le_left (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega)))
      have hle2 : (x.toNat / 4) * 4 < 2 ^ i :=
        Nat.lt_of_le_of_lt (by omega) (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega)))
      rw [Nat.testBit_lt_two_pow hle, Nat.testBit_lt_two_pow hle2]
  · rw [UInt32.toNat_and]; have h3 : (3 : UInt32).toNat = 2 ^ 2 - 1 := rfl
    rw [h3, Nat.and_two_pow_sub_one_eq_mod]

private theorem u32_eq_of_base_and_lo {a x : UInt32}
    (hb : (x &&& 0xFFFFFFFC) = (a &&& 0xFFFFFFFC))
    (hl : (x &&& 3) = (a &&& 3)) : x = a := by
  have hx := u32_decomp x; have ha := u32_decomp a
  have hbN := congrArg UInt32.toNat hb; have hlN := congrArg UInt32.toNat hl
  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  change x.toNat = a.toNat; omega

private theorem sh_eq_ofNat (a : UInt32) :
    ((a &&& 3) <<< 3) = UInt32.ofNat ((a &&& 3).toNat * 8) := by
  have hlt := u32_and3_lt4 a
  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  change ((a &&& 3) <<< 3).toNat = (UInt32.ofNat ((a &&& 3).toNat * 8)).toNat
  rw [UInt32.toNat_shiftLeft, UInt32.toNat_ofNat']
  have h3 : (3 : UInt32).toNat % 32 = 3 := rfl
  rw [h3, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]

private theorem byte_lane_same_aux (v : UInt32) (b : UInt8) (sh : UInt32)
    (hsh : sh = 0 ∨ sh = 8 ∨ sh = 16 ∨ sh = 24) :
    (((v &&& ~~~((0xFF : UInt32) <<< sh)) ||| (b.toUInt32 <<< sh)) >>> sh).toUInt8 = b := by
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  have hb := b.toNat_lt
  rcases hsh with rfl | rfl | rfl | rfl
  all_goals
    change (((v &&& _) ||| (b.toUInt32 <<< _)) >>> _).toNat % 2 ^ 8 = b.toNat
    apply Nat.eq_of_testBit_eq; intro i
    by_cases hi : i < 8
    · rw [Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and]
      simp only [UInt32.toNat_shiftRight, UInt32.toNat_or, UInt32.toNat_and, UInt32.toNat_shiftLeft,
        UInt8.toNat_toUInt32, show (0 : UInt32).toNat % 32 = 0 from rfl,
        show (8 : UInt32).toNat % 32 = 8 from rfl, show (16 : UInt32).toNat % 32 = 16 from rfl,
        show (24 : UInt32).toNat % 32 = 24 from rfl,
        show (~~~((0xFF : UInt32) <<< 0)).toNat = 0xFFFFFF00 by decide,
        show (~~~((0xFF : UInt32) <<< 8)).toNat = 0xFFFF00FF by decide,
        show (~~~((0xFF : UInt32) <<< 16)).toNat = 0xFF00FFFF by decide,
        show (~~~((0xFF : UInt32) <<< 24)).toNat = 0x00FFFFFF by decide,
        Nat.mod_eq_of_lt (show b.toNat <<< 0 < 2 ^ 32 by rw [Nat.shiftLeft_eq]; omega),
        Nat.mod_eq_of_lt (show b.toNat <<< 8 < 2 ^ 32 by rw [Nat.shiftLeft_eq]; omega),
        Nat.mod_eq_of_lt (show b.toNat <<< 16 < 2 ^ 32 by rw [Nat.shiftLeft_eq]; omega),
        Nat.mod_eq_of_lt (show b.toNat <<< 24 < 2 ^ 32 by rw [Nat.shiftLeft_eq]; omega),
        Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft]
      have hm0 : ∀ j < 8, (0xFFFFFF00 : Nat).testBit (0 + j) = false := by decide
      have hm8 : ∀ j < 8, (0xFFFF00FF : Nat).testBit (8 + j) = false := by decide
      have hm16 : ∀ j < 8, (0xFF00FFFF : Nat).testBit (16 + j) = false := by decide
      have hm24 : ∀ j < 8, (0x00FFFFFF : Nat).testBit (24 + j) = false := by decide
      try rw [hm0 i hi]
      try rw [hm8 i hi]
      try rw [hm16 i hi]
      try rw [hm24 i hi]
      simp
    · have h8le : 8 ≤ i := by omega
      have h2le : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega : 0 < 2) h8le
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega : 0 < 2 ^ 8)) h2le)]
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb h2le)]

private theorem byte_lane_diff_aux (v : UInt32) (b : UInt8) (sha shx : UInt32)
    (ha : sha = 0 ∨ sha = 8 ∨ sha = 16 ∨ sha = 24)
    (hx : shx = 0 ∨ shx = 8 ∨ shx = 16 ∨ shx = 24) (hne : sha ≠ shx) :
    (((v &&& ~~~((0xFF : UInt32) <<< sha)) ||| (b.toUInt32 <<< sha)) >>> shx).toUInt8 = (v >>> shx).toUInt8 := by
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  have hb := b.toNat_lt
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hx with rfl | rfl | rfl | rfl
  all_goals first | exact absurd rfl hne | (
    change (((v &&& _) ||| (b.toUInt32 <<< _)) >>> _).toNat % 2 ^ 8 = (v >>> _).toNat % 2 ^ 8
    apply Nat.eq_of_testBit_eq; intro i
    by_cases hi : i < 8
    · rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and, Bool.true_and]
      simp only [UInt32.toNat_shiftRight, UInt32.toNat_or, UInt32.toNat_and, UInt32.toNat_shiftLeft,
        UInt8.toNat_toUInt32, show (0 : UInt32).toNat % 32 = 0 from rfl,
        show (8 : UInt32).toNat % 32 = 8 from rfl, show (16 : UInt32).toNat % 32 = 16 from rfl,
        show (24 : UInt32).toNat % 32 = 24 from rfl,
        show (~~~((0xFF : UInt32) <<< 0)).toNat = 0xFFFFFF00 by decide,
        show (~~~((0xFF : UInt32) <<< 8)).toNat = 0xFFFF00FF by decide,
        show (~~~((0xFF : UInt32) <<< 16)).toNat = 0xFF00FFFF by decide,
        show (~~~((0xFF : UInt32) <<< 24)).toNat = 0x00FFFFFF by decide,
        Nat.mod_eq_of_lt (show b.toNat <<< 0 < 2 ^ 32 by rw [Nat.shiftLeft_eq]; omega),
        Nat.mod_eq_of_lt (show b.toNat <<< 8 < 2 ^ 32 by rw [Nat.shiftLeft_eq]; omega),
        Nat.mod_eq_of_lt (show b.toNat <<< 16 < 2 ^ 32 by rw [Nat.shiftLeft_eq]; omega),
        Nat.mod_eq_of_lt (show b.toNat <<< 24 < 2 ^ 32 by rw [Nat.shiftLeft_eq]; omega),
        Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft]
      have h0_8  : ∀ j < 8, (0xFFFFFF00 : Nat).testBit (8 + j)  = true := by decide
      have h0_16 : ∀ j < 8, (0xFFFFFF00 : Nat).testBit (16 + j) = true := by decide
      have h0_24 : ∀ j < 8, (0xFFFFFF00 : Nat).testBit (24 + j) = true := by decide
      have h8_0  : ∀ j < 8, (0xFFFF00FF : Nat).testBit (0 + j)  = true := by decide
      have h8_16 : ∀ j < 8, (0xFFFF00FF : Nat).testBit (16 + j) = true := by decide
      have h8_24 : ∀ j < 8, (0xFFFF00FF : Nat).testBit (24 + j) = true := by decide
      have h16_0 : ∀ j < 8, (0xFF00FFFF : Nat).testBit (0 + j)  = true := by decide
      have h16_8 : ∀ j < 8, (0xFF00FFFF : Nat).testBit (8 + j)  = true := by decide
      have h16_24: ∀ j < 8, (0xFF00FFFF : Nat).testBit (24 + j) = true := by decide
      have h24_0 : ∀ j < 8, (0x00FFFFFF : Nat).testBit (0 + j)  = true := by decide
      have h24_8 : ∀ j < 8, (0x00FFFFFF : Nat).testBit (8 + j)  = true := by decide
      have h24_16: ∀ j < 8, (0x00FFFFFF : Nat).testBit (16 + j) = true := by decide
      try rw [h0_8 i hi]
      try rw [h0_16 i hi]
      try rw [h0_24 i hi]
      try rw [h8_0 i hi]
      try rw [h8_16 i hi]
      try rw [h8_24 i hi]
      try rw [h16_0 i hi]
      try rw [h16_8 i hi]
      try rw [h16_24 i hi]
      try rw [h24_0 i hi]
      try rw [h24_8 i hi]
      try rw [h24_16 i hi]
      have hbl : ∀ d, 8 ≤ d → b.toNat.testBit d = false := fun d hd =>
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega : 0 < 2) hd))
      simp [show ¬(8 ≤ i) by omega, show ¬(16 ≤ i) by omega, show ¬(24 ≤ i) by omega,
        show ¬(16 ≤ 8 + i) by omega, show ¬(24 ≤ 8 + i) by omega, show ¬(24 ≤ 16 + i) by omega,
        hbl (8 + i) (by omega), hbl (16 + i) (by omega), hbl (24 + i) (by omega),
        hbl (16 + i - 8) (by omega), hbl (24 + i - 8) (by omega), hbl (24 + i - 16) (by omega)]
    · have h8le : 8 ≤ i := by omega
      have h2le : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega : 0 < 2) h8le
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega : 0 < 2 ^ 8)) h2le)]
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega : 0 < 2 ^ 8)) h2le)])

private theorem sh_cases (a : UInt32) :
    ((a &&& 3) <<< 3) = 0 ∨ ((a &&& 3) <<< 3) = 8 ∨ ((a &&& 3) <<< 3) = 16 ∨ ((a &&& 3) <<< 3) = 24 := by
  rw [sh_eq_ofNat]
  have hlt := u32_and3_lt4 a
  match h : (a &&& 3).toNat, hlt with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact Or.inr (Or.inl rfl)
  | 2, _ => exact Or.inr (Or.inr (Or.inl rfl))
  | 3, _ => exact Or.inr (Or.inr (Or.inr rfl))
  | _ + 4, hlt => omega

theorem wGet8_wSet8 (wm : WordMap) (a : UInt32) (b : UInt8) (x : UInt32) :
    wGet8 (wSet8 wm a b) x = if x == a then b else wGet8 wm x := by
  unfold wGet8 wSet8
  rw [wLookup_wUpdate]
  by_cases hb : (x &&& 0xFFFFFFFC) = (a &&& 0xFFFFFFFC)
  · simp only [beq_iff_eq.mpr hb, ↓reduceIte]
    by_cases hl : (x &&& 3) = (a &&& 3)
    · have hxa : x = a := u32_eq_of_base_and_lo hb hl
      subst hxa; simp only [beq_self_eq_true, ↓reduceIte]
      exact byte_lane_same_aux (wLookup wm (x &&& 0xFFFFFFFC)) b _ (sh_cases x)
    · have hne : x ≠ a := fun h => hl (by rw [h])
      simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte, hb]
      have hshNe : ((a &&& 3) <<< 3) ≠ ((x &&& 3) <<< 3) := by
        rw [sh_eq_ofNat a, sh_eq_ofNat x]
        intro hEq
        have hN := congrArg UInt32.toNat hEq
        have ha := u32_and3_lt4 a; have hx := u32_and3_lt4 x
        rw [UInt32.toNat_ofNat', UInt32.toNat_ofNat',
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hN
        exact hl (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by change (x &&& 3).toNat = (a &&& 3).toNat; omega)))
      exact byte_lane_diff_aux (wLookup wm (a &&& 0xFFFFFFFC)) b _ _ (sh_cases a) (sh_cases x) hshNe
  · have hne : x ≠ a := fun h => hb (by rw [h])
    simp only [beq_false_of_ne hb, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]

theorem wGet32_eq_read32 {wm : WordMap} {m : ByteMem} (hA : MemAgrees wm m)
    (a : UInt32) (hnw : a.toNat + 4 ≤ 2 ^ 32) :
    wGet32 wm a = m.read32 a := by
  have hread : m.read32 a =
      (wGet8 wm a).toUInt32 ||| ((wGet8 wm (a + 1)).toUInt32 <<< 8) |||
      ((wGet8 wm (a + 2)).toUInt32 <<< 16) ||| ((wGet8 wm (a + 3)).toUInt32 <<< 24) := by
    simp only [ByteMem.read32, hA.2]
  rw [hread]; unfold wGet32
  split
  · next hal =>
    have hal0 : (a &&& 3).toNat = 0 := by rw [eq_of_beq hal]; rfl
    have haD := u32_decomp a
    have haBase : a &&& 0xFFFFFFFC = a :=
      UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by change (a &&& 0xFFFFFFFC).toNat = a.toNat; omega))
    have hlane : ∀ k : Nat, k < 4 →
        (a + UInt32.ofNat k) &&& 0xFFFFFFFC = a ∧ ((a + UInt32.ofNat k) &&& 3) <<< 3 = UInt32.ofNat (k * 8) := by
      intro k hk
      have hak : (a + UInt32.ofNat k).toNat = a.toNat + k := by
        rw [UInt32.toNat_add, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      have hd := u32_decomp (a + UInt32.ofNat k)
      exact ⟨UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by change ((a + UInt32.ofNat k) &&& 0xFFFFFFFC).toNat = a.toNat; omega)),
        by rw [sh_eq_ofNat]; congr 1; omega⟩
    have h1 := hlane 1 (by omega); have h2 := hlane 2 (by omega); have h3 := hlane 3 (by omega)
    unfold wGet8
    rw [haBase, show a + 1 = a + UInt32.ofNat 1 from rfl, show a + 2 = a + UInt32.ofNat 2 from rfl,
      show a + 3 = a + UInt32.ofNat 3 from rfl, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2,
      show (a &&& 3) <<< 3 = 0 by rw [eq_of_beq hal]; rfl]
    generalize wLookup wm a = v
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    have hlt := v.toNat_lt
    apply Nat.eq_of_testBit_eq; intro i
    by_cases hi : i < 32
    · change v.toNat.testBit i = (((v >>> 0).toUInt8.toUInt32 ||| (v >>> UInt32.ofNat (1 * 8)).toUInt8.toUInt32 <<< 8 |||
        (v >>> UInt32.ofNat (2 * 8)).toUInt8.toUInt32 <<< 16 |||
        (v >>> UInt32.ofNat (3 * 8)).toUInt8.toUInt32 <<< 24).toNat).testBit i
      simp only [UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32,
        UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
        show (0 : UInt32).toNat % 32 = 0 from rfl, show (8 : UInt32).toNat % 32 = 8 from rfl,
        show (16 : UInt32).toNat % 32 = 16 from rfl, show (24 : UInt32).toNat % 32 = 24 from rfl,
        show (UInt32.ofNat (1 * 8)).toNat % 32 = 8 from rfl, show (UInt32.ofNat (2 * 8)).toNat % 32 = 16 from rfl,
        show (UInt32.ofNat (3 * 8)).toNat % 32 = 24 from rfl,
        decide_eq_true hi, Bool.true_and]
      by_cases h8 : i < 8
      · simp [show i < 8 by omega, show ¬(8 ≤ i) by omega, show ¬(16 ≤ i) by omega, show ¬(24 ≤ i) by omega]
      · by_cases h16 : i < 16
        · simp [show ¬(i < 8) by omega, show 8 ≤ i by omega, show i - 8 < 8 by omega,
            show ¬(16 ≤ i) by omega, show ¬(24 ≤ i) by omega, show 8 + (i - 8) = i by omega]
        · by_cases h24 : i < 24
          · simp [show ¬(i < 8) by omega, show 8 ≤ i by omega, show ¬(i - 8 < 8) by omega,
              show 16 ≤ i by omega, show i - 16 < 8 by omega, show ¬(24 ≤ i) by omega,
              show 16 + (i - 16) = i by omega]
          · simp [show ¬(i < 8) by omega, show 8 ≤ i by omega, show ¬(i - 8 < 8) by omega,
              show 16 ≤ i by omega, show ¬(i - 16 < 8) by omega, show 24 ≤ i by omega,
              show i - 24 < 8 by omega, show 24 + (i - 24) = i by omega]
    · have h32 : 32 ≤ i := by omega
      change v.toNat.testBit i = (((v >>> 0).toUInt8.toUInt32 ||| (v >>> UInt32.ofNat (1 * 8)).toUInt8.toUInt32 <<< 8 |||
        (v >>> UInt32.ofNat (2 * 8)).toUInt8.toUInt32 <<< 16 |||
        (v >>> UInt32.ofNat (3 * 8)).toUInt8.toUInt32 <<< 24).toNat).testBit i
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) h32))]
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (UInt32.toNat_lt _) (Nat.pow_le_pow_right (by omega) h32))]
  · rfl

theorem memAgrees_store8 {wm : WordMap} {m : ByteMem} (hA : MemAgrees wm m)
    (a val : UInt32) (hb : a.toNat + 1 ≤ Kernel.memSizeBytes) :
    ∃ m', m.store8 a val = some m' ∧ MemAgrees (wSet8 wm a val.toUInt8) m' := by
  have hb' : m.inBounds8 a = true := decide_eq_true (by rw [hA.1]; exact hb)
  unfold ByteMem.store8
  simp only [hb', ↓reduceIte, Option.some.injEq, exists_eq_left']
  refine ⟨hA.1, fun x => ?_⟩
  dsimp only; rw [wGet8_wSet8, hA.2]
  have hv : (val &&& 0xFF).toUInt8 = val.toUInt8 := by
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (val &&& 0xFF).toNat % 256 = val.toNat % 256
    rw [UInt32.toNat_and, show (0xFF : UInt32).toNat = 2 ^ 8 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]
  rw [hv]

theorem memAgrees_store32 {wm : WordMap} {m : ByteMem} (hA : MemAgrees wm m)
    (a val : UInt32) (hb : a.toNat + 4 ≤ Kernel.memSizeBytes) :
    ∃ m', m.store32 a val = some m' ∧ MemAgrees (wSet32 wm a val) m' := by
  have hb' : m.inBounds32 a = true := decide_eq_true (by rw [hA.1]; exact hb)
  have hnw : a.toNat + 4 ≤ 2 ^ 32 := by unfold Kernel.memSizeBytes at hb; omega
  have hbyte : ∀ s : UInt32, ((val >>> s) &&& 0xFF).toUInt8 = (val >>> s).toUInt8 := fun s => by
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change ((val >>> s) &&& 0xFF).toNat % 256 = (val >>> s).toNat % 256
    rw [UInt32.toNat_and, show (0xFF : UInt32).toNat = 2 ^ 8 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]
  unfold ByteMem.store32
  simp only [hb', ↓reduceIte, Option.some.injEq, exists_eq_left']
  refine ⟨hA.1, fun x => ?_⟩
  dsimp only; rw [show (val &&& 0xFF).toUInt8 = val.toUInt8 by simpa using hbyte 0, hbyte 8, hbyte 16, hbyte 24, hA.2]
  unfold wSet32
  by_cases hal : (a &&& 3 == 0) = true
  · simp only [hal, ↓reduceIte]
    have hal0 : (a &&& 3).toNat = 0 := by rw [eq_of_beq hal]; rfl
    have haD := u32_decomp a
    unfold wGet8; rw [wLookup_wUpdate]
    have h1 : (a + 1).toNat = a.toNat + 1 := by rw [UInt32.toNat_add]; have : (1 : UInt32).toNat = 1 := rfl; omega
    have h2 : (a + 2).toNat = a.toNat + 2 := by rw [UInt32.toNat_add]; have : (2 : UInt32).toNat = 2 := rfl; omega
    have h3 : (a + 3).toNat = a.toNat + 3 := by rw [UInt32.toNat_add]; have : (3 : UInt32).toNat = 3 := rfl; omega
    by_cases hxb : (x &&& 0xFFFFFFFC) = a
    · simp only [beq_iff_eq.mpr hxb, ↓reduceIte]
      have hxD := u32_decomp x; have hxbN := congrArg UInt32.toNat hxb; have hloLt := u32_and3_lt4 x
      match hlo : (x &&& 3).toNat, hloLt with
      | 0, _ =>
        have hxa : x = a := UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by change x.toNat = a.toNat; omega))
        rw [hxa]
        simp only [beq_self_eq_true, ↓reduceIte,
          beq_false_of_ne (show a ≠ a + 3 from fun he => by have := congrArg UInt32.toNat he; omega),
          beq_false_of_ne (show a ≠ a + 2 from fun he => by have := congrArg UInt32.toNat he; omega),
          beq_false_of_ne (show a ≠ a + 1 from fun he => by have := congrArg UInt32.toNat he; omega),
          Bool.false_eq_true]
        rw [sh_eq_ofNat, ← hxa, hlo]; simp
      | 1, _ =>
        have hxa : x = a + 1 := UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by change x.toNat = (a + 1).toNat; omega))
        simp only [beq_false_of_ne (show x ≠ a from fun he => by have := congrArg UInt32.toNat he; omega),
          beq_iff_eq.mpr hxa, Bool.false_eq_true, ↓reduceIte]
        rw [sh_eq_ofNat, hlo]; rfl
      | 2, _ =>
        have hxa : x = a + 2 := UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by change x.toNat = (a + 2).toNat; omega))
        simp only [beq_false_of_ne (show x ≠ a from fun he => by have := congrArg UInt32.toNat he; omega),
          beq_false_of_ne (show x ≠ a + 1 from fun he => by have := congrArg UInt32.toNat he; omega),
          beq_iff_eq.mpr hxa, Bool.false_eq_true, ↓reduceIte]
        rw [sh_eq_ofNat, hlo]; rfl
      | 3, _ =>
        have hxa : x = a + 3 := UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by change x.toNat = (a + 3).toNat; omega))
        simp only [beq_false_of_ne (show x ≠ a from fun he => by have := congrArg UInt32.toNat he; omega),
          beq_false_of_ne (show x ≠ a + 1 from fun he => by have := congrArg UInt32.toNat he; omega),
          beq_false_of_ne (show x ≠ a + 2 from fun he => by have := congrArg UInt32.toNat he; omega),
          beq_iff_eq.mpr hxa, Bool.false_eq_true, ↓reduceIte]
        rw [sh_eq_ofNat, hlo]; rfl
      | _ + 4, hloLt => omega
    · simp only [beq_false_of_ne hxb, Bool.false_eq_true, ↓reduceIte]
      have hxD := u32_decomp x
      have hneBase : (x.toNat / 4) * 4 ≠ a.toNat := fun he =>
        hxb (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by change (x &&& 0xFFFFFFFC).toNat = a.toNat; omega)))
      simp [beq_false_of_ne (show x ≠ a from fun he => by subst he; omega),
        beq_false_of_ne (show x ≠ a + 1 from fun he => by have := congrArg UInt32.toNat he; omega),
        beq_false_of_ne (show x ≠ a + 2 from fun he => by have := congrArg UInt32.toNat he; omega),
        beq_false_of_ne (show x ≠ a + 3 from fun he => by have := congrArg UInt32.toNat he; omega)]
  · rw [ite_eq_right (fun h => absurd h hal)]
    simp only [wGet8_wSet8]
    have h1 : (a + 1).toNat = a.toNat + 1 := by rw [UInt32.toNat_add]; have : (1 : UInt32).toNat = 1 := rfl; omega
    have h2 : (a + 2).toNat = a.toNat + 2 := by rw [UInt32.toNat_add]; have : (2 : UInt32).toNat = 2 := rfl; omega
    have h3 : (a + 3).toNat = a.toNat + 3 := by rw [UInt32.toNat_add]; have : (3 : UInt32).toNat = 3 := rfl; omega
    by_cases hx0 : x = a
    · rw [hx0]; simp [beq_false_of_ne (show a ≠ a + 1 from fun h => by have := congrArg UInt32.toNat h; omega),
        beq_false_of_ne (show a ≠ a + 2 from fun h => by have := congrArg UInt32.toNat h; omega),
        beq_false_of_ne (show a ≠ a + 3 from fun h => by have := congrArg UInt32.toNat h; omega)]
    · by_cases hx1 : x = a + 1
      · rw [hx1]; simp [beq_false_of_ne (show a + 1 ≠ a from fun h => by have := congrArg UInt32.toNat h; omega),
          beq_false_of_ne (show a + 1 ≠ a + 2 from fun h => by have := congrArg UInt32.toNat h; omega),
          beq_false_of_ne (show a + 1 ≠ a + 3 from fun h => by have := congrArg UInt32.toNat h; omega)]
      · by_cases hx2 : x = a + 2
        · rw [hx2]; simp [beq_false_of_ne (show a + 2 ≠ a from fun h => by have := congrArg UInt32.toNat h; omega),
            beq_false_of_ne (show a + 2 ≠ a + 1 from fun h => by have := congrArg UInt32.toNat h; omega),
            beq_false_of_ne (show a + 2 ≠ a + 3 from fun h => by have := congrArg UInt32.toNat h; omega)]
        · by_cases hx3 : x = a + 3
          · rw [hx3]; simp [beq_false_of_ne (show a + 3 ≠ a from fun h => by have := congrArg UInt32.toNat h; omega),
              beq_false_of_ne (show a + 3 ≠ a + 1 from fun h => by have := congrArg UInt32.toNat h; omega),
              beq_false_of_ne (show a + 3 ≠ a + 2 from fun h => by have := congrArg UInt32.toNat h; omega)]
          · simp [beq_false_of_ne hx0, beq_false_of_ne hx1, beq_false_of_ne hx2, beq_false_of_ne hx3]

theorem wGet8_wFill (wm : WordMap) (dst : UInt32) (val : UInt8) :
    ∀ (k i : Nat) (x : UInt32), dst.toNat + i + k ≤ Kernel.memSizeBytes →
      wGet8 (wFill wm dst val i k) x =
        if dst.toNat + i ≤ x.toNat ∧ x.toNat < dst.toNat + i + k then val else wGet8 wm x
  | 0, i, x, _ => by simp only [wFill, Nat.add_zero, show ¬(dst.toNat + i ≤ x.toNat ∧ x.toNat < dst.toNat + i) by omega, ite_false]
  | k + 1, i, x, hb => by
    unfold wFill
    rw [wGet8_wFill _ dst val k (i + 1) x (by omega), wGet8_wSet8]
    have hdi : (dst + UInt32.ofNat i).toNat = dst.toNat + i := by
      unfold Kernel.memSizeBytes at hb
      rw [UInt32.toNat_add, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    by_cases h1 : dst.toNat + (i + 1) ≤ x.toNat ∧ x.toNat < dst.toNat + (i + 1) + k
    · simp [h1, show dst.toNat + i ≤ x.toNat ∧ x.toNat < dst.toNat + i + (k + 1) by omega]
    · simp only [h1, ite_false]
      by_cases h2 : x = dst + UInt32.ofNat i
      · subst h2; simp [hdi]
      · have hne : x.toNat ≠ dst.toNat + i := fun he =>
          h2 (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by change x.toNat = (dst + UInt32.ofNat i).toNat; omega)))
        rw [beq_false_of_ne h2]
        simp [show ¬(dst.toNat + i ≤ x.toNat ∧ x.toNat < dst.toNat + i + (k + 1)) by omega]

theorem memAgrees_fillBytes {wm : WordMap} {m : ByteMem} (hA : MemAgrees wm m)
    (dst val len : UInt32) (hb : dst.toNat + len.toNat ≤ Kernel.memSizeBytes) :
    ∃ m', m.fillBytes dst val len = some m' ∧
      MemAgrees (wFill wm dst (val &&& 0xFF).toUInt8 0 len.toNat) m' := by
  have hb' : dst.toNat + len.toNat ≤ m.sizeBytes := by rw [hA.1]; exact hb
  unfold ByteMem.fillBytes
  simp only [show decide (dst.toNat + len.toNat ≤ m.sizeBytes) = true from decide_eq_true hb',
    ↓reduceIte, Option.some.injEq, exists_eq_left']
  refine ⟨hA.1, fun x => ?_⟩
  dsimp only; rw [wGet8_wFill wm dst (val &&& 0xFF).toUInt8 len.toNat 0 x (by omega), hA.2]
  simp only [Nat.add_zero, decide_eq_true_eq]

/-- Initial post-`write_canaries` `WordMap` (2 init words + 19 canary words). -/
def initWM : WordMap :=
  (0x0500000C, 0x9E3779B9) :: (0x0200000C, 0x811C9DC5) ::
  Kernel.canaryAddrs.map (fun c => (c, Kernel.canaryMagic))

set_option maxRecDepth 8192 in
private theorem initWM_fold_eq :
    Kernel.canaryAddrs.foldl (fun acc c => wSet32 acc c Kernel.canaryMagic)
      (wSet32 (wSet32 [] 0x0200000C 0x811C9DC5) 0x0500000C 0x9E3779B9) =
    [(0x0200000C, 0x811C9DC5), (0x0500000C, 0x9E3779B9)] ++
    Kernel.canaryAddrs.map (fun c => (c, Kernel.canaryMagic)) := rfl

private theorem canaryAddrs_inBounds :
    ∀ c ∈ Kernel.canaryAddrs, c.toNat + 4 ≤ Kernel.memSizeBytes := by
  have hall : Kernel.canaryAddrs.all (fun c => decide (c.toNat + 4 ≤ Kernel.memSizeBytes)) = true := rfl
  intro c hc
  rw [List.all_eq_true] at hall
  exact of_decide_eq_true (hall c hc)

theorem memAgrees_initWM : MemAgrees initWM postInitMem := by
  have h0 : MemAgrees [] initMem := ⟨rfl, fun _ => by simp [initMem, wGet8, wLookup]⟩
  have hstep : ∀ (addrs : List UInt32) (wm : WordMap) (m : ByteMem),
      MemAgrees wm m → (∀ c ∈ addrs, c.toNat + 4 ≤ Kernel.memSizeBytes) →
      MemAgrees (addrs.foldl (fun acc c => wSet32 acc c Kernel.canaryMagic) wm)
        (Proofs.MemorySafety.writeCanariesMem addrs m) := by
    intro addrs
    induction addrs with
    | nil => intro _ _ hA _; exact hA
    | cons c rest ih =>
      intro wm m hA hbounds
      rw [List.foldl_cons, Proofs.MemorySafety.writeCanariesMem, List.foldl_cons]
      have hc := hbounds c List.mem_cons_self
      obtain ⟨m', hst, hA'⟩ := memAgrees_store32 hA c Kernel.canaryMagic hc
      unfold ByteMem.store32 at hst
      have hc' : m.inBounds32 c = true := decide_eq_true (by rw [hA.1]; exact hc)
      simp only [hc', ↓reduceIte, Option.some.injEq] at hst
      have hwr : MemAgrees (wSet32 wm c Kernel.canaryMagic) (Kernel.write32 m c Kernel.canaryMagic) := by
        refine ⟨by simp [Kernel.write32, hA.1], fun x => ?_⟩
        rw [← hA'.2 x, ← hst]; rfl
      exact ih _ _ hwr (fun c' hc' => hbounds c' (List.mem_cons_of_mem c hc'))
  obtain ⟨m1', hm1', hA1⟩ := memAgrees_store32 h0 0x0200000C 0x811C9DC5 (by decide)
  have hm1Eq : MemAgrees (wSet32 [] 0x0200000C 0x811C9DC5) mInit1 := by
    unfold ByteMem.store32 at hm1'
    have hb1 : initMem.inBounds32 0x0200000C = true := by decide
    simp only [hb1, ↓reduceIte, Option.some.injEq] at hm1'
    exact ⟨by simp [mInit1, Kernel.write32, initMem], fun x => by rw [← hA1.2 x, ← hm1']; rfl⟩
  obtain ⟨m2', hm2', hA2⟩ := memAgrees_store32 hm1Eq 0x0500000C 0x9E3779B9 (by decide)
  have hm2Eq : MemAgrees (wSet32 (wSet32 [] 0x0200000C 0x811C9DC5) 0x0500000C 0x9E3779B9) mInit2 := by
    unfold ByteMem.store32 at hm2'
    have hb2 : mInit1.inBounds32 0x0500000C = true := by
      unfold ByteMem.inBounds32; rw [hm1Eq.1]; decide
    simp only [hb2, ↓reduceIte, Option.some.injEq] at hm2'
    exact ⟨by simp [mInit2, Kernel.write32, hm1Eq.1], fun x => by rw [← hA2.2 x, ← hm2']; rfl⟩
  have hcan := hstep Kernel.canaryAddrs _ mInit2 hm2Eq canaryAddrs_inBounds
  refine ⟨hcan.1, fun x => ?_⟩
  unfold postInitMem; rw [hcan.2 x, initWM_fold_eq]; unfold wGet8
  suffices h : wLookup ([(0x0200000C, 0x811C9DC5), (0x0500000C, 0x9E3779B9)] ++
      Kernel.canaryAddrs.map (fun c => (c, Kernel.canaryMagic))) (x &&& 0xFFFFFFFC) =
      wLookup initWM (x &&& 0xFFFFFFFC) by rw [h]
  generalize (x &&& 0xFFFFFFFC) = b
  unfold initWM
  simp only [List.cons_append, List.nil_append, wLookup]
  by_cases h1 : (0x0500000C : UInt32) = b
  · subst h1; simp
  · by_cases h2 : (0x0200000C : UInt32) = b
    · subst h2; simp
    · simp [beq_false_of_ne h1, beq_false_of_ne h2]

end Proofs.KernelWitness
