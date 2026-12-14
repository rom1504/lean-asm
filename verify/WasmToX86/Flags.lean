import WasmToX86.X86Syntax
import WasmToX86.Compiler

/-!
  `WasmToX86.Flags` — Code embedding (`CodeAt`), multi-step execution lemmas,
  and zero-axiom x86-64 `CMP`/`TEST`/`SETcc` flag correspondence proofs.
-/

namespace WasmToX86

/-- `code` is embedded contiguously in `prog` starting at `base`. -/
def CodeAt (prog : List X86Instr) (base : Nat) (code : List X86Instr) : Prop :=
  ∀ i, i < code.length → prog[base + i]? = code[i]?

theorem CodeAt_self (code : List X86Instr) : CodeAt code 0 code := by
  intro i _; simp

theorem CodeAt_append_left {prog c1 c2 : List X86Instr} {base : Nat}
    (h : CodeAt prog base (c1 ++ c2)) : CodeAt prog base c1 := by
  intro i hi
  have h1 := h i (by simp; omega)
  simpa [List.getElem?_append_left hi] using h1

theorem CodeAt_append_right {prog c1 c2 : List X86Instr} {base : Nat}
    (h : CodeAt prog base (c1 ++ c2)) : CodeAt prog (base + c1.length) c2 := by
  intro i hi
  have h1 := h (c1.length + i) (by simp; omega)
  rw [← Nat.add_assoc] at h1
  have hge : c1.length ≤ c1.length + i := Nat.le_add_right _ _
  rw [List.getElem?_append_right hge, Nat.add_sub_cancel_left] at h1
  exact h1

-- =============================================================================
-- Multi-Step Composition & Bridge to `x86EvalProg`
-- =============================================================================

theorem x86StepN_add (prog : List X86Instr) (n1 n2 : Nat) (st st1 : X86State)
    (h1 : x86StepN prog n1 st = .ok st1) :
    x86StepN prog (n1 + n2) st = x86StepN prog n2 st1 := by
  induction n1 generalizing st with
  | zero =>
    simp only [x86StepN, X86StepResult.ok.injEq] at h1; subst h1; simp
  | succ k ih =>
    rw [Nat.succ_add]
    unfold x86StepN at h1
    by_cases hh : st.halted = true
    · simp only [hh, ↓reduceIte, X86StepResult.ok.injEq] at h1; subst h1
      simp only [x86StepN, hh, ↓reduceIte]
      cases n2 with
      | zero => rfl
      | succ _ => simp only [x86StepN, hh, ↓reduceIte]
    · simp only [hh] at h1
      cases hget : prog[st.pc]? with
      | none => simp [hget] at h1
      | some instr =>
        simp only [hget] at h1
        cases hstep : x86Step st instr with
        | trap _ => simp [hstep] at h1
        | ok st' =>
          simp only [hstep] at h1
          simp only [x86StepN, hh, hget, hstep]
          exact ih st' h1

theorem x86EvalProg_of_stepN (prog : List X86Instr) (n fuel : Nat) (st st' : X86State)
    (hrun : x86StepN prog n st = .ok st')
    (hdone : st'.halted = true ∨ prog[st'.pc]? = none)
    (hfuel : n ≤ fuel) :
    x86EvalProg prog fuel st = .ok st' := by
  induction n generalizing st fuel with
  | zero =>
    simp only [x86StepN, X86StepResult.ok.injEq] at hrun; subst hrun
    cases fuel with
    | zero => rfl
    | succ f =>
      unfold x86EvalProg
      rcases hdone with hh | hnone
      · simp [hh]
      · by_cases hh : st.halted = true <;> simp [hh, hnone]
  | succ k ih =>
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    unfold x86StepN at hrun; unfold x86EvalProg
    by_cases hh : st.halted = true
    · simp only [hh, ↓reduceIte, X86StepResult.ok.injEq] at hrun ⊢; exact hrun
    · simp only [hh] at hrun ⊢
      cases hget : prog[st.pc]? with
      | none => simp [hget] at hrun
      | some instr =>
        simp only [hget] at hrun ⊢
        cases hstep : x86Step st instr with
        | trap _ => simp [hstep] at hrun
        | ok st1 =>
          simp only [hstep] at hrun ⊢
          exact ih f st1 hrun (by omega)

-- =============================================================================
-- Register & Bitwise Helpers (Zero Custom Axioms)
-- =============================================================================

theorem u32_toUInt64_toUInt32 (v : UInt32) : v.toUInt64.toUInt32 = v := by
  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; simp

theorem u32_and_self (a : UInt32) : (a &&& a) = a := by
  apply UInt32.eq_of_toBitVec_eq
  exact BitVec.and_self

theorem u32_setcc_movzx (cur : UInt32) (b : Bool) :
    (((cur &&& 0xFFFFFF00) ||| (if b then 1 else 0)) &&& 0xFF) = Wasm.boolToU32 b := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  apply Nat.eq_of_testBit_eq
  intro i
  cases b <;> (
    simp only [Wasm.boolToU32, ↓reduceIte, Bool.false_eq_true, UInt32.toNat_toBitVec,
      UInt32.toNat_and, UInt32.toNat_or, Nat.testBit_and, Nat.testBit_or]
    by_cases h8 : i < 8
    · have hhi : Nat.testBit 4294967040 i = false := by
        have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hlo : Nat.testBit 255 i = true := by
        have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      change ((cur.toNat.testBit i && Nat.testBit 4294967040 i || _) && Nat.testBit 255 i) = _
      simp [hhi, hlo]
    · have hlo : Nat.testBit 255 i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 255 < 2 ^ 8)
          (Nat.pow_le_pow_right (by omega) (by omega)))
      have h1 : Nat.testBit 1 i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 8)
          (Nat.pow_le_pow_right (by omega) (by omega)))
      change ((cur.toNat.testBit i && Nat.testBit 4294967040 i || _) && Nat.testBit 255 i) = _
      simp [hlo, h1])

-- =============================================================================
-- x86-64 `CMP` Flag Correspondence Lemmas
-- =============================================================================

private theorem u32_sub_toNat (a b : UInt32) :
    (a - b).toNat = if b.toNat ≤ a.toNat then a.toNat - b.toNat else 2 ^ 32 + a.toNat - b.toNat := by
  have ha := a.toNat_lt; have hb := b.toNat_lt
  rw [UInt32.toNat_sub]
  split <;> omega

theorem cmp32_sf_ne_of (a b : UInt32) :
    ((cmp32Flags a b).sf != (cmp32Flags a b).of) = decide (Wasm.toInt32 a < Wasm.toInt32 b) := by
  simp only [cmp32Flags, Wasm.toInt32]
  have ha := a.toNat_lt; have hb := b.toNat_lt; have hd := u32_sub_toNat a b
  by_cases hle : b.toNat ≤ a.toNat <;> simp only [hle, ↓reduceIte] at hd <;>
    by_cases hsa : 2 ^ 31 ≤ a.toNat <;> by_cases hsb : 2 ^ 31 ≤ b.toNat <;>
    by_cases hsd : 2 ^ 31 ≤ (a - b).toNat <;>
    (simp only [hsa, hsb, hsd, decide_true, decide_false, bne_self_eq_false,
      Bool.false_and, Bool.true_and, Bool.bne_false, Bool.bne_true, Bool.not_false]
     split <;> split <;>
       first | omega
             | (rw [eq_comm, decide_eq_true_iff]; omega)
             | (rw [eq_comm, decide_eq_false_iff_not]; omega))

theorem cmp32_zf (a b : UInt32) : (cmp32Flags a b).zf = (a == b) := rfl

private theorem cmp32_eq_iff (a b : UInt32) : (a == b) = true ↔ a.toNat = b.toNat := by
  constructor
  · intro h; exact congrArg UInt32.toNat (eq_of_beq h)
  · intro h; exact beq_iff_eq.mpr (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))

private theorem toInt32_eq_iff (a b : UInt32) :
    Wasm.toInt32 a = Wasm.toInt32 b ↔ a.toNat = b.toNat := by
  simp only [Wasm.toInt32]
  have ha := a.toNat_lt; have hb := b.toNat_lt
  split <;> split <;> omega

theorem evalCond_cmp32_e (a b : UInt32) :
    evalCond .e (cmp32Flags a b) = (a == b) := rfl

theorem evalCond_cmp32_l (a b : UInt32) :
    evalCond .l (cmp32Flags a b) = decide (Wasm.toInt32 a < Wasm.toInt32 b) :=
  cmp32_sf_ne_of a b

theorem evalCond_cmp32_ne (a b : UInt32) :
    evalCond .ne (cmp32Flags a b) = (a != b) := by
  simp [evalCond, cmp32Flags, bne]

theorem evalCond_cmp32_b (a b : UInt32) :
    evalCond .b (cmp32Flags a b) = decide (a < b) := rfl

theorem evalCond_cmp32_be (a b : UInt32) :
    evalCond .be (cmp32Flags a b) = decide (a ≤ b) := by
  simp only [evalCond, cmp32Flags]
  by_cases h : a.toNat ≤ b.toNat
  · have h1 : a ≤ b := h
    by_cases heq : a.toNat = b.toNat
    · have h2 : (a == b) = true := (cmp32_eq_iff a b).mpr heq; simp [h2, h1]
    · have h2 : a.toNat < b.toNat := by omega
      simp [h2, h1]
  · have h1 : ¬(a ≤ b) := h
    have hlt : ¬(a.toNat < b.toNat) := by omega
    have hne : (a == b) = false := by
      cases hb : (a == b) with
      | false => rfl
      | true => exact absurd ((cmp32_eq_iff a b).mp hb) (by omega)
    simp [hlt, hne, h1]

theorem evalCond_cmp32_a (a b : UInt32) :
    evalCond .a (cmp32Flags a b) = decide (b < a) := by
  simp only [evalCond, cmp32Flags]
  by_cases h : b.toNat < a.toNat
  · have h1 : b < a := h
    have hlt : ¬(a.toNat < b.toNat) := by omega
    have hne : (a == b) = false := by
      cases hb : (a == b) with
      | false => rfl
      | true => exact absurd ((cmp32_eq_iff a b).mp hb) (by omega)
    simp [hlt, hne, h1]
  · have h1 : ¬(b < a) := h
    by_cases heq : a.toNat = b.toNat
    · have h2 : (a == b) = true := (cmp32_eq_iff a b).mpr heq; simp [h2, h1]
    · have h2 : a.toNat < b.toNat := by omega
      simp [h2, h1]

theorem evalCond_cmp32_ae (a b : UInt32) :
    evalCond .ae (cmp32Flags a b) = decide (b ≤ a) := by
  simp only [evalCond, cmp32Flags]
  by_cases h : b.toNat ≤ a.toNat
  · have h1 : b ≤ a := h
    have h2 : ¬(a.toNat < b.toNat) := by omega
    simp [h1, h2]
  · have h1 : ¬(b ≤ a) := h
    have h2 : a.toNat < b.toNat := by omega
    simp [h1, h2]

theorem evalCond_cmp32_le (a b : UInt32) :
    evalCond .le (cmp32Flags a b) = decide (Wasm.toInt32 a ≤ Wasm.toInt32 b) := by
  simp only [evalCond, cmp32_sf_ne_of, cmp32_zf]
  by_cases heq : a.toNat = b.toNat
  · have h1 : (a == b) = true := (cmp32_eq_iff a b).mpr heq
    have h2 : Wasm.toInt32 a = Wasm.toInt32 b := (toInt32_eq_iff a b).mpr heq
    simp [h1, h2]
  · have h1 : (a == b) = false := by
      cases hb : (a == b) with | false => rfl | true => exact absurd ((cmp32_eq_iff a b).mp hb) heq
    have h2 : Wasm.toInt32 a ≠ Wasm.toInt32 b := fun h => heq ((toInt32_eq_iff a b).mp h)
    simp only [h1, Bool.false_or]
    by_cases hlt : Wasm.toInt32 a < Wasm.toInt32 b
    · have h3 : Wasm.toInt32 a ≤ Wasm.toInt32 b := by omega
      simp [hlt, h3]
    · have h3 : ¬(Wasm.toInt32 a ≤ Wasm.toInt32 b) := by omega
      simp [hlt, h3]

theorem evalCond_cmp32_ge (a b : UInt32) :
    evalCond .ge (cmp32Flags a b) = decide (Wasm.toInt32 b ≤ Wasm.toInt32 a) := by
  have h := cmp32_sf_ne_of a b
  simp only [evalCond]
  have hbeq : ((cmp32Flags a b).sf == (cmp32Flags a b).of) = !((cmp32Flags a b).sf != (cmp32Flags a b).of) := by
    cases (cmp32Flags a b).sf <;> cases (cmp32Flags a b).of <;> rfl
  rw [hbeq, h]
  by_cases hlt : Wasm.toInt32 a < Wasm.toInt32 b
  · have h3 : ¬(Wasm.toInt32 b ≤ Wasm.toInt32 a) := by omega
    simp [hlt, h3]
  · have h3 : Wasm.toInt32 b ≤ Wasm.toInt32 a := by omega
    simp [hlt, h3]

theorem evalCond_cmp32_g (a b : UInt32) :
    evalCond .g (cmp32Flags a b) = decide (Wasm.toInt32 b < Wasm.toInt32 a) := by
  have hge := evalCond_cmp32_ge a b
  simp only [evalCond] at hge ⊢
  rw [hge, cmp32_zf]
  by_cases heq : a.toNat = b.toNat
  · have h1 : (a == b) = true := (cmp32_eq_iff a b).mpr heq
    have h2 : Wasm.toInt32 a = Wasm.toInt32 b := (toInt32_eq_iff a b).mpr heq
    simp [h1, h2]
  · have h1 : (a == b) = false := by
      cases hb : (a == b) with | false => rfl | true => exact absurd ((cmp32_eq_iff a b).mp hb) heq
    have h2 : Wasm.toInt32 a ≠ Wasm.toInt32 b := fun h => heq ((toInt32_eq_iff a b).mp h)
    simp only [h1, Bool.not_false, Bool.true_and]
    by_cases hle : Wasm.toInt32 b ≤ Wasm.toInt32 a
    · have h3 : Wasm.toInt32 b < Wasm.toInt32 a := by omega
      simp [hle, h3]
    · have h3 : ¬(Wasm.toInt32 b < Wasm.toInt32 a) := by omega
      simp [hle, h3]

-- =============================================================================
-- 64-bit `CMP` Flag & `u64OfHalves` Bit-Level Correspondence Lemmas
-- =============================================================================

theorem evalCond_cmp64_e (a b : UInt64) :
    evalCond .e (cmp64Flags a b) = (a == b) := rfl

theorem evalCond_cmp64_ne (a b : UInt64) :
    evalCond .ne (cmp64Flags a b) = (a != b) := by
  simp [evalCond, cmp64Flags, bne]

theorem u64OfHalves_lo (lo hi : UInt32) :
    Wasm.u64Lo (Wasm.u64OfHalves lo hi) = lo := by
  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  simp only [Wasm.u64Lo, Wasm.u64OfHalves, UInt32.toNat_toBitVec]
  apply Nat.eq_of_testBit_eq; intro i
  by_cases h32 : i < 32
  · have hhi : (hi.toUInt64 <<< 32).toNat.testBit i = false := by
      simp only [UInt64.toNat_shiftLeft, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
      have h32m : (32 : UInt64).toNat % 64 = 32 := by decide
      rw [h32m]; simp [show ¬(32 ≤ i) by omega]
    simp only [UInt64.toNat_toUInt32, UInt64.toNat_or, Nat.testBit_mod_two_pow,
      Nat.testBit_or, h32, decide_true, Bool.true_and, hhi, Bool.or_false]
    simp [UInt32.toNat_toUInt64]
  · have hlt : lo.toNat < 2 ^ 32 := lo.toNat_lt
    have h1 : lo.toNat.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [UInt64.toNat_toUInt32, Nat.testBit_mod_two_pow, h32, decide_false, Bool.false_and, h1]

theorem u64OfHalves_hi (lo hi : UInt32) :
    Wasm.u64Hi (Wasm.u64OfHalves lo hi) = hi := by
  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  simp only [Wasm.u64Hi, Wasm.u64OfHalves, UInt32.toNat_toBitVec]
  apply Nat.eq_of_testBit_eq; intro i
  by_cases h32 : i < 32
  · have h32m : (32 : UInt64).toNat % 64 = 32 := by decide
    have hlo : lo.toNat.testBit (32 + i) = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le lo.toNat_lt (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, UInt64.toNat_or,
      UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64, h32m,
      Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft,
      h32, decide_true, Bool.true_and, hlo, Bool.false_or]
    have hlt64 : 32 + i < 64 := by omega
    have hge32 : 32 ≤ 32 + i := by omega
    simp [hlt64, hge32]
  · have h1 : hi.toNat.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hi.toNat_lt (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [UInt64.toNat_toUInt32, Nat.testBit_mod_two_pow, h32, decide_false, Bool.false_and, h1]

theorem u64OfHalves_eq (aLo aHi bLo bHi : UInt32) :
    (Wasm.u64OfHalves aLo aHi == Wasm.u64OfHalves bLo bHi) = (aLo == bLo && aHi == bHi) := by
  cases h : (Wasm.u64OfHalves aLo aHi == Wasm.u64OfHalves bLo bHi)
  · symm
    cases heq : (aLo == bLo && aHi == bHi) with
    | false => rfl
    | true =>
      simp only [Bool.and_eq_true, beq_iff_eq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      simp at h
  · have heq := eq_of_beq h
    have hlo : aLo = bLo := by
      have := congrArg Wasm.u64Lo heq
      simpa [u64OfHalves_lo] using this
    have hhi : aHi = bHi := by
      have := congrArg Wasm.u64Hi heq
      simpa [u64OfHalves_hi] using this
    subst hlo; subst hhi; simp

theorem u64OfHalves_ne (aLo aHi bLo bHi : UInt32) :
    (Wasm.u64OfHalves aLo aHi != Wasm.u64OfHalves bLo bHi) = (aLo != bLo || aHi != bHi) := by
  simp only [bne, u64OfHalves_eq]
  cases (aLo == bLo) <;> cases (aHi == bHi) <;> rfl

theorem u64OfHalves_or (aLo aHi bLo bHi : UInt32) :
    (Wasm.u64OfHalves aLo aHi ||| Wasm.u64OfHalves bLo bHi) =
      Wasm.u64OfHalves (aLo ||| bLo) (aHi ||| bHi) := by
  apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  simp only [Wasm.u64OfHalves, UInt64.toNat_toBitVec, UInt64.toNat_or,
    UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64, UInt32.toNat_or]
  apply Nat.eq_of_testBit_eq; intro i
  have h32m : (32 : UInt64).toNat % 64 = 32 := by decide
  simp only [h32m, Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
  by_cases h64 : i < 64 <;> by_cases h32 : 32 ≤ i <;>
    simp [h64, h32, Bool.or_assoc, Bool.or_left_comm]

end WasmToX86
