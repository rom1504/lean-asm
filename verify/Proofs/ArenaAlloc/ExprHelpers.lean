import Proofs.ArenaAlloc.Common

namespace Proofs.ArenaAlloc

open Wasm Kernel Spec Generated.Vertical Proofs.ByteSteps Proofs.VerticalCore Proofs.VerticalMid
open Wasm.Hoare Wasm.VCG Generated.All

-- =============================================================================
-- 4. Pure-Lean Bitset Lemmas & Helper `WasmTriple`s (`Generated.All`)
-- =============================================================================

private theorem u32_and7_and31 (e : UInt32) : ((e &&& 7) &&& 31) = (e &&& 7) := by
  have hlt : (e &&& 7).toNat < 8 := by
    rw [UInt32.toNat_and]
    have h7 : (7 : UInt32).toNat = 7 := by decide
    have := Nat.and_le_right (n := e.toNat) (m := (7 : UInt32).toNat)
    omega
  have heq : e &&& 7 = UInt32.ofNat (e &&& 7).toNat := by
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; simp
  rw [heq]
  have : (e &&& 7).toNat = 0 ∨ (e &&& 7).toNat = 1 ∨ (e &&& 7).toNat = 2 ∨ (e &&& 7).toNat = 3 ∨
         (e &&& 7).toNat = 4 ∨ (e &&& 7).toNat = 5 ∨ (e &&& 7).toNat = 6 ∨ (e &&& 7).toNat = 7 := by omega
  rcases this with h | h | h | h | h | h | h | h <;> rw [h] <;> decide

private theorem bit8_nat_test (x : UInt32) (j : Nat) (hj : j < 8) :
    (((x >>> UInt32.ofNat j) &&& 1) != 0) = Nat.testBit x.toNat j := by
  have hsh : (x >>> UInt32.ofNat j).toNat = x.toNat / 2 ^ j := by
    rw [UInt32.toNat_shiftRight]
    have hj32 : (UInt32.ofNat j).toNat % 32 = j := by simp; omega
    rw [hj32, Nat.shiftRight_eq_div_pow]
  have hand : ((x >>> UInt32.ofNat j) &&& 1).toNat = (x.toNat / 2 ^ j) % 2 := by
    rw [UInt32.toNat_and, hsh]
    have h1 : (1 : UInt32).toNat = 1 := rfl
    rw [h1, Nat.and_one_is_mod]
  rw [Nat.testBit_eq_decide_div_mod_eq]
  cases h : decide ((x.toNat / 2 ^ j) % 2 = 1)
  · simp only [decide_eq_false_iff_not] at h
    have hm : (x.toNat / 2 ^ j) % 2 = 0 := by omega
    simp only [bne_eq_false_iff_eq]
    exact UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by
      change ((x >>> UInt32.ofNat j) &&& 1).toNat = (0 : UInt32).toNat
      rw [hand, hm]; rfl))
  · simp only [decide_eq_true_eq] at h
    simp only [bne_iff_ne, ne_eq]
    intro heq
    have := congrArg UInt32.toNat heq
    simp [hand, h] at this

private theorem bit8_set_self (old : UInt8) (k : UInt32) (hk : k.toNat < 8) (val : UInt32) :
    let mask : UInt32 := (1 : UInt32) <<< k
    let nb : UInt32 := if val != 0 then old.toUInt32 ||| mask else old.toUInt32 &&& (mask ^^^ 255)
    (((((nb &&& 0xFF).toUInt8).toUInt32 >>> k) &&& 1) != 0) = (val != 0) := by
  dsimp only
  have hkEq : k = UInt32.ofNat k.toNat := by
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; simp
  rw [hkEq, bit8_nat_test _ k.toNat hk]
  have htrunc : ∀ u : UInt32, (((u &&& 0xFF).toUInt8).toUInt32).toNat = u.toNat % 256 := by
    intro u
    rw [UInt8.toNat_toUInt32, UInt32.toNat_toUInt8, UInt32.toNat_and]
    have h255 : (255 : UInt32).toNat = 2 ^ 8 - 1 := by decide
    rw [h255, Nat.and_two_pow_sub_one_eq_mod]; omega
  have hmod256 : ∀ n : Nat, Nat.testBit (n % 256) k.toNat = Nat.testBit n k.toNat := by
    intro n; exact Nat.testBit_mod_two_pow n 8 k.toNat ▸ (by simp [hk])
  have hmask : ((1 : UInt32) <<< UInt32.ofNat k.toNat).toNat = 2 ^ k.toNat := by
    rw [UInt32.toNat_shiftLeft]
    have hk32 : (UInt32.ofNat k.toNat).toNat % 32 = k.toNat := by simp; omega
    have h1 : (1 : UInt32).toNat = 1 := rfl
    rw [hk32, h1, Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.pow_lt_pow_right (by omega) hk) (by decide : 2 ^ 8 ≤ 2 ^ 32))
  have hval : (val != 0) = true ∨ (val != 0) = false := Bool.eq_false_or_eq_true _
  rcases hval with hv | hv <;> simp only [hv, Bool.false_eq_true, ↓reduceIte, htrunc, hmod256]
  · rw [UInt32.toNat_or, hmask, Nat.testBit_or, Nat.testBit_two_pow_self]; simp
  · rw [UInt32.toNat_and, UInt32.toNat_xor, hmask, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow_self]
    have h255 : Nat.testBit 255 k.toNat = true := by
      have : k.toNat = 0 ∨ k.toNat = 1 ∨ k.toNat = 2 ∨ k.toNat = 3 ∨
             k.toNat = 4 ∨ k.toNat = 5 ∨ k.toNat = 6 ∨ k.toNat = 7 := by omega
      rcases this with h | h | h | h | h | h | h | h <;> rw [h] <;> decide
    change (old.toUInt32.toNat.testBit k.toNat && (true ^^ Nat.testBit 255 k.toNat)) = false
    simp [h255]

private theorem bit8_set_other (old : UInt8) (k j : UInt32) (hk : k.toNat < 8) (hj : j.toNat < 8)
    (hne : j ≠ k) (val : UInt32) :
    let mask : UInt32 := (1 : UInt32) <<< k
    let nb : UInt32 := if val != 0 then old.toUInt32 ||| mask else old.toUInt32 &&& (mask ^^^ 255)
    (((((nb &&& 0xFF).toUInt8).toUInt32 >>> j) &&& 1) != 0) = (((old.toUInt32 >>> j) &&& 1) != 0) := by
  dsimp only
  have hneNat : k.toNat ≠ j.toNat := fun h => hne (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h.symm))
  have hkEq : k = UInt32.ofNat k.toNat := by
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; simp
  have hjEq : j = UInt32.ofNat j.toNat := by
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; simp
  rw [hjEq, hkEq, bit8_nat_test _ j.toNat hj, bit8_nat_test _ j.toNat hj]
  have htrunc : ∀ u : UInt32, (((u &&& 0xFF).toUInt8).toUInt32).toNat = u.toNat % 256 := by
    intro u
    rw [UInt8.toNat_toUInt32, UInt32.toNat_toUInt8, UInt32.toNat_and]
    have h255 : (255 : UInt32).toNat = 2 ^ 8 - 1 := by decide
    rw [h255, Nat.and_two_pow_sub_one_eq_mod]; omega
  have hmod256 : ∀ n : Nat, Nat.testBit (n % 256) j.toNat = Nat.testBit n j.toNat := by
    intro n; exact Nat.testBit_mod_two_pow n 8 j.toNat ▸ (by simp [hj])
  have hmask : ((1 : UInt32) <<< UInt32.ofNat k.toNat).toNat = 2 ^ k.toNat := by
    rw [UInt32.toNat_shiftLeft]
    have hk32 : (UInt32.ofNat k.toNat).toNat % 32 = k.toNat := by simp; omega
    have h1 : (1 : UInt32).toNat = 1 := rfl
    rw [hk32, h1, Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.pow_lt_pow_right (by omega) hk) (by decide : 2 ^ 8 ≤ 2 ^ 32))
  have hpowFalse : Nat.testBit (2 ^ k.toNat) j.toNat = false := by
    rw [Nat.testBit_two_pow]; exact decide_eq_false hneNat
  have hval : (val != 0) = true ∨ (val != 0) = false := Bool.eq_false_or_eq_true _
  rcases hval with hv | hv <;> simp only [hv, Bool.false_eq_true, ↓reduceIte, htrunc, hmod256]
  · rw [UInt32.toNat_or, hmask, Nat.testBit_or, hpowFalse]; simp
  · rw [UInt32.toNat_and, UInt32.toNat_xor, hmask, Nat.testBit_and, Nat.testBit_xor, hpowFalse]
    have h255 : Nat.testBit 255 j.toNat = true := by
      have : j.toNat = 0 ∨ j.toNat = 1 ∨ j.toNat = 2 ∨ j.toNat = 3 ∨
             j.toNat = 4 ∨ j.toNat = 5 ∨ j.toNat = 6 ∨ j.toNat = 7 := by omega
      rcases this with h | h | h | h | h | h | h | h <;> rw [h] <;> decide
    change (old.toUInt32.toNat.testBit j.toNat && (false ^^ Nat.testBit 255 j.toNat)) = old.toUInt32.toNat.testBit j.toNat
    simp [h255]

/-- Exact Hoare triple for `$hash_mix` (func 20, `Generated.All.spec_20`). -/
theorem decode_spec_20 :
    Decode.decodeBody spec_20.rawBytes = some ⟨1,
      [.localGet 0, .localGet 1, .i32Const 0x9E3779B1, .i32Mul, .i32Xor, .localSet 2,
       .localGet 2, .localGet 2, .i32Const 16, .i32ShrU, .i32Xor, .i32Const 0x85EBCA6B, .i32Mul, .localSet 2,
       .localGet 2, .localGet 2, .i32Const 13, .i32ShrU, .i32Xor]⟩ := rfl

theorem hash_mix_triple (env : ModuleEnv) (a b : UInt32) (g : Nat → UInt32) (m : ByteMem) :
    WasmTriple env
      (fun st => st = ⟨initLocals [a, b], g, m, []⟩)
      [.localGet 0, .localGet 1, .i32Const 0x9E3779B1, .i32Mul, .i32Xor, .localSet 2,
       .localGet 2, .localGet 2, .i32Const 16, .i32ShrU, .i32Xor, .i32Const 0x85EBCA6B, .i32Mul, .localSet 2,
       .localGet 2, .localGet 2, .i32Const 13, .i32ShrU, .i32Xor]
      (FuncPost (fun st' => st'.stack = [hashMixVal a b] ∧ st'.globals = g ∧ st'.mem = m)) := by
  rintro _ rfl; unfold FuncPost hashMixVal; wasm_vcg

/-- Exact Hoare triple for `$u32_max` (func 21, `Generated.All.spec_21`). -/
theorem decode_spec_21 :
    Decode.decodeBody spec_21.rawBytes = some ⟨0,
      [.localGet 0, .localGet 1, .localGet 0, .localGet 1, .i32GeU, .select]⟩ := rfl

theorem u32_max_triple (env : ModuleEnv) (a b : UInt32) (g : Nat → UInt32) (m : ByteMem) :
    WasmTriple env
      (fun st => st = ⟨initLocals [a, b], g, m, []⟩)
      [.localGet 0, .localGet 1, .localGet 0, .localGet 1, .i32GeU, .select]
      (FuncPost (fun st' =>
        st'.stack = [if a ≥ b then a else b] ∧ st'.globals = g ∧ st'.mem = m)) := by
  rintro _ rfl; unfold FuncPost; wasm_vcg; simp [UInt32.le_iff_toNat_le]

/-- Exact Hoare triple for `$expr_live_count` (func 44, `Generated.All.spec_44`). -/
theorem decode_spec_44 :
    Decode.decodeBody spec_44.rawBytes = some ⟨0,
      [.localGet 0, .i32Const 0x02E00000, .i32GeU,
       .ifElse .i32 [.localGet 0, .i32Const 0x01280020, .i32Sub]
         [.localGet 0, .i32Const 0x02140000, .i32GeU,
          .ifElse .i32 [.localGet 0, .i32Const 0x00B40010, .i32Sub] [.localGet 0]]]⟩ := rfl

theorem expr_live_count_triple (env : ModuleEnv) (cnt : UInt32) (g : Nat → UInt32) (m : ByteMem) :
    WasmTriple env
      (fun st => st = ⟨initLocals [cnt], g, m, []⟩)
      [.localGet 0, .i32Const 0x02E00000, .i32GeU,
       .ifElse .i32 [.localGet 0, .i32Const 0x01280020, .i32Sub]
         [.localGet 0, .i32Const 0x02140000, .i32GeU,
          .ifElse .i32 [.localGet 0, .i32Const 0x00B40010, .i32Sub] [.localGet 0]]]
      (FuncPost (fun st' =>
        st'.stack = [if (0x02E00000 : UInt32) ≤ cnt then cnt - 0x01280020
                     else if (0x02140000 : UInt32) ≤ cnt then cnt - 0x00B40010 else cnt] ∧
        st'.globals = g ∧ st'.mem = m)) := by
  rintro _ rfl; unfold FuncPost; wasm_vcg
  · rename_i h; simp at h; simp [h]
  · rename_i h1 h2; simp at h1 h2; simp [UInt32.not_le.mpr h1, h2]
  · rename_i h1 h2; simp at h1 h2; simp [UInt32.not_le.mpr h1, UInt32.not_le.mpr h2]

/-- Exact Hoare triple for `$expr_span_count` (func 45, `Generated.All.spec_45`). -/
theorem decode_spec_45 :
    Decode.decodeBody spec_45.rawBytes = some ⟨0,
      [.localGet 1, .call fid_expr_live_count, .localGet 0, .call fid_expr_live_count, .i32Sub]⟩ := rfl

theorem expr_span_count_triple (env : ModuleEnv) (h44 : env 44 = some spec_44)
    (mark cnt : UInt32) (g : Nat → UInt32) (m : ByteMem)
    (hmark : mark.toNat < 0x02140000) (hcnt : cnt.toNat < 0x02140000) :
    WasmTriple env
      (fun st => st = ⟨initLocals [mark, cnt], g, m, []⟩)
      [.localGet 1, .call fid_expr_live_count, .localGet 0, .call fid_expr_live_count, .i32Sub]
      (FuncPost (fun st' => st'.stack = [cnt - mark] ∧ st'.globals = g ∧ st'.mem = m)) := by
  have h1 : ¬ ((0x02E00000 : UInt32) ≤ cnt) := by rw [UInt32.le_iff_toNat_le]; simp; omega
  have h2 : ¬ ((0x02140000 : UInt32) ≤ cnt) := by rw [UInt32.le_iff_toNat_le]; simp; omega
  have h3 : ¬ ((0x02E00000 : UInt32) ≤ mark) := by rw [UInt32.le_iff_toNat_le]; simp; omega
  have h4 : ¬ ((0x02140000 : UInt32) ≤ mark) := by rw [UInt32.le_iff_toNat_le]; simp; omega
  rintro _ rfl; unfold FuncPost
  apply wp_localGet
  wasm_call h44 decode_spec_44 (expr_live_count_triple env cnt g m)
  · simp [initLocals]
  · intro st1 ⟨hstk1, hg1, hm1⟩
    simp only [h1, h2, ↓reduceIte] at hstk1
    refine ⟨[cnt], by rw [hstk1]; rfl, ?_⟩
    rw [hg1, hm1]; apply wp_localGet
    wasm_call h44 decode_spec_44 (expr_live_count_triple env mark g m)
    · simp [initLocals]
    · intro st2 ⟨hstk2, hg2, hm2⟩
      simp only [h3, h4, ↓reduceIte] at hstk2
      refine ⟨[mark], by rw [hstk2]; rfl, ?_⟩
      rw [hg2, hm2]; wasm_vcg

/-- Exact Hoare triple for `$expr_get_has_lp` (func 49, `Generated.All.spec_49`). -/
theorem decode_spec_49 :
    Decode.decodeBody spec_49.rawBytes = some ⟨0,
      [.localGet 0, .i32Const 3, .i32ShrU, .i32Load8U 0 0x62000000,
       .localGet 0, .i32Const 7, .i32And, .i32ShrU, .i32Const 1, .i32And]⟩ := rfl

theorem expr_get_has_lp_triple (env : ModuleEnv) (e : UInt32) (g : Nat → UInt32) (m : ByteMem)
    (he : e.toNat < exprMaxEntries) (hmem : Kernel.memSizeBytes ≤ m.sizeBytes) :
    WasmTriple env
      (fun st => st = ⟨initLocals [e], g, m, []⟩)
      [.localGet 0, .i32Const 3, .i32ShrU, .i32Load8U 0 0x62000000,
       .localGet 0, .i32Const 7, .i32And, .i32ShrU, .i32Const 1, .i32And]
      (FuncPost (fun st' =>
        st'.stack = [if exprHasLpBit m e then 1 else 0] ∧ st'.globals = g ∧ st'.mem = m)) := by
  have hsh : (e >>> (3 &&& 31)).toNat = e.toNat / 8 := by
    rw [UInt32.toNat_shiftRight]; have h3 : ((3 : UInt32) &&& 31).toNat % 32 = 3 := by decide
    rw [h3]; simp [Nat.shiftRight_eq_div_pow]
  have hnw : (e >>> (3 &&& 31)).toNat + (0x62000000 : UInt32).toNat < 2 ^ 32 := by
    rw [hsh]; have hb : (0x62000000 : UInt32).toNat = 0x62000000 := by decide
    rw [hb]; unfold exprMaxEntries at he; omega
  have hbd : (e >>> (3 &&& 31)).toNat + (0x62000000 : UInt32).toNat + 1 ≤ m.sizeBytes := by
    rw [hsh]; have hb : (0x62000000 : UInt32).toNat = 0x62000000 := by decide
    rw [hb]; unfold exprMaxEntries Kernel.memSizeBytes at *; omega
  rintro _ rfl; unfold FuncPost; wasm_vcg
  have hcomm : (e >>> (3 &&& 31)) + (0x62000000 : UInt32) = (0x62000000 : UInt32) + (e >>> 3) := by
    have h3 : (3 : UInt32) &&& 31 = 3 := by decide
    rw [h3, UInt32.add_comm]
  rw [hcomm, u32_and7_and31]
  unfold exprHasLpBit
  let v := ((m.read8 ((0x62000000 : UInt32) + (e >>> 3))).toUInt32 >>> (e &&& 7)) &&& 1
  change [v] = [if (v != 0) = true then 1 else 0]
  have hvLe : v.toNat ≤ 1 := by
    change (((m.read8 ((0x62000000 : UInt32) + (e >>> 3))).toUInt32 >>> (e &&& 7)) &&& 1).toNat ≤ 1
    rw [UInt32.toNat_and]; exact Nat.and_le_right
  by_cases hv0 : v = 0
  · simp [hv0]
  · have hv1 : v = 1 := by
      apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      have : v.toNat ≠ 0 := fun h => hv0 (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))
      change v.toNat = 1; omega
    simp [hv1]

/-- Exact Hoare triple for `$expr_set_has_lp` (func 50, `Generated.All.spec_50`). -/
def exprSetHasLpInstrs : List Instr :=
  [.localGet 0, .i32Const 3, .i32ShrU, .localSet 2,
   .i32Const 1, .localGet 0, .i32Const 7, .i32And, .i32Shl, .localSet 3,
   .localGet 2, .i32Load8U 0 0x62000000, .localSet 4,
   .localGet 2, .localGet 4, .localGet 3, .i32Or,
   .localGet 4, .localGet 3, .i32Const 255, .i32Xor, .i32And,
   .localGet 1, .select, .i32Store8 0 0x62000000]

theorem decode_spec_50 :
    Decode.decodeBody spec_50.rawBytes = some ⟨3, exprSetHasLpInstrs⟩ := rfl

theorem expr_set_has_lp_triple (env : ModuleEnv) (id val : UInt32) (g : Nat → UInt32) (m : ByteMem)
    (hid : id.toNat < exprMaxEntries) (hmem : Kernel.memSizeBytes ≤ m.sizeBytes) :
    WasmTriple env
      (fun st => st = ⟨initLocals [id, val], g, m, []⟩)
      exprSetHasLpInstrs
      (FuncPost (fun st' =>
        st'.stack = [] ∧ st'.globals = g ∧
        Modifies (fun a => a = 0x62000000 + (id >>> 3).toNat) (fun _ => False) ⟨initLocals [id, val], g, m, []⟩ st' ∧
        exprHasLpBit st'.mem id = (val != 0) ∧
        (∀ e : UInt32, e.toNat < exprMaxEntries → e ≠ id → exprHasLpBit st'.mem e = exprHasLpBit m e))) := by
  have hsh : (id >>> (3 &&& 31)).toNat = id.toNat / 8 := by
    rw [UInt32.toNat_shiftRight]; have h3 : ((3 : UInt32) &&& 31).toNat % 32 = 3 := by decide
    rw [h3]; simp [Nat.shiftRight_eq_div_pow]
  have hsh' : (id >>> 3).toNat = id.toNat / 8 := by
    rw [UInt32.toNat_shiftRight]; have h3 : (3 : UInt32).toNat % 32 = 3 := by decide
    rw [h3]; simp [Nat.shiftRight_eq_div_pow]
  have hnw : (id >>> (3 &&& 31)).toNat + (0x62000000 : UInt32).toNat < 2 ^ 32 := by
    rw [hsh]; have hb : (0x62000000 : UInt32).toNat = 0x62000000 := by decide
    rw [hb]; unfold exprMaxEntries at hid; omega
  have hbd : (id >>> (3 &&& 31)).toNat + (0x62000000 : UInt32).toNat + 1 ≤ m.sizeBytes := by
    rw [hsh]; have hb : (0x62000000 : UInt32).toNat = 0x62000000 := by decide
    rw [hb]; unfold exprMaxEntries Kernel.memSizeBytes at *; omega
  rintro _ rfl; unfold exprSetHasLpInstrs FuncPost; wasm_vcg
  rename_i m' hm' hsz'
  simp only [show ((0 : Nat) == 2) = false by decide, show ((1 : Nat) == 2) = false by decide,
             show ((1 : Nat) == 3) = false by decide, show ((1 : Nat) == 4) = false by decide,
             show ((2 : Nat) == 3) = false by decide, show ((2 : Nat) == 4) = false by decide,
             show ((3 : Nat) == 4) = false by decide, Bool.false_eq_true, ↓reduceIte] at hm'
  have hcomm : (id >>> (3 &&& 31)) + (0x62000000 : UInt32) = (0x62000000 : UInt32) + (id >>> 3) := by
    have h3 : (3 : UInt32) &&& 31 = 3 := by decide
    rw [h3, UInt32.add_comm]
  have haddrToNat : ((id >>> (3 &&& 31)) + (0x62000000 : UInt32)).toNat = 0x62000000 + (id >>> 3).toNat := by
    rw [UInt32.toNat_add, hsh, hsh']; have hb : (0x62000000 : UInt32).toNat = 0x62000000 := by decide
    rw [hb]; unfold exprMaxEntries at hid; omega
  have hkLt : (id &&& 7).toNat < 8 := by
    rw [UInt32.toNat_and]; have : (7 : UInt32).toNat = 7 := by decide
    have := Nat.and_le_right (n := id.toNat) (m := (7 : UInt32).toNat); omega
  refine ⟨?_, ?_, ?_⟩
  · exact Modifies.store8 hm' (by rw [haddrToNat])
  · unfold exprHasLpBit
    rw [← hcomm, ByteMem.read8_store8_same hm', u32_and7_and31]
    exact bit8_set_self (m.read8 ((id >>> (3 &&& 31)) + 0x62000000)) (id &&& 7) hkLt val
  · intro e he hne
    unfold exprHasLpBit
    by_cases hbyte : (e >>> 3) = (id >>> 3)
    · have hbitNe : (e &&& 7) ≠ (id &&& 7) := by
        intro heq
        apply hne
        have heq1 : e.toNat / 8 = id.toNat / 8 := by
          have := congrArg UInt32.toNat hbyte
          simp only [UInt32.toNat_shiftRight, show (3 : UInt32).toNat % 32 = 3 by decide, Nat.shiftRight_eq_div_pow] at this
          exact this
        have heq2 : e.toNat % 8 = id.toNat % 8 := by
          have := congrArg UInt32.toNat heq
          have h7 : (7 : UInt32).toNat = 2 ^ 3 - 1 := by decide
          rw [UInt32.toNat_and, UInt32.toNat_and, h7, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod] at this
          exact this
        exact UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by
          change e.toNat = id.toNat; omega))
      have hjLt : (e &&& 7).toNat < 8 := by
        rw [UInt32.toNat_and]; have : (7 : UInt32).toNat = 7 := by decide
        have := Nat.and_le_right (n := e.toNat) (m := (7 : UInt32).toNat); omega
      rw [hbyte, ← hcomm, ByteMem.read8_store8_same hm', u32_and7_and31]
      exact bit8_set_other (m.read8 ((id >>> (3 &&& 31)) + 0x62000000)) (id &&& 7) (e &&& 7) hkLt hjLt hbitNe val
    · have haddrNe : (0x62000000 : UInt32) + (e >>> 3) ≠ (id >>> (3 &&& 31)) + 0x62000000 := by
        rw [hcomm]; intro heq
        apply hbyte
        have := congrArg (fun u : UInt32 => u - 0x62000000) heq
        simpa using this
      rw [ByteMem.read8_store8_disjoint hm' haddrNe]

-- =============================================================================
-- 5. `$expr_node_eq` (func 51) & `$expr_alloc_node` (func 52) via `Wasm.Hoare` + `wasm_vcg`
-- =============================================================================

private theorem u32_or_eq_zero {x y : UInt32} (h : (x ||| y) = 0) : x = 0 ∧ y = 0 := by
  constructor <;> apply UInt32.eq_of_toBitVec_eq <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi
  · have h0 := congrArg (fun u : UInt32 => u.toBitVec.getLsbD i) h
    simp only [UInt32.toBitVec_or, BitVec.getLsbD_or, UInt32.toBitVec_ofNat, BitVec.getLsbD_zero] at h0 ⊢
    cases hx : x.toBitVec.getLsbD i <;> simp_all
  · have h0 := congrArg (fun u : UInt32 => u.toBitVec.getLsbD i) h
    simp only [UInt32.toBitVec_or, BitVec.getLsbD_or, UInt32.toBitVec_ofNat, BitVec.getLsbD_zero] at h0 ⊢
    cases hy : y.toBitVec.getLsbD i <;> simp_all

private theorem u32_xor_eq_zero {x y : UInt32} (h : (x ^^^ y) = 0) : x = y := by
  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h0 := congrArg (fun u : UInt32 => u.toBitVec.getLsbD i) h
  simp only [UInt32.toBitVec_xor, BitVec.getLsbD_xor, UInt32.toBitVec_ofNat, BitVec.getLsbD_zero] at h0
  cases hx : x.toBitVec.getLsbD i <;> cases hy : y.toBitVec.getLsbD i <;> simp_all

/-- If `A.exprValid cur` and `cur` has the same `(tag, a, b, c, d)` fields as a
    `ValidNewExpr A tag a b c d lbr flags newExpr`, then `A.denoteExpr cur = newExpr`. -/
theorem denoteExpr_eq_of_fields {m g env lctx} (A : ArenaValid m g env lctx)
    {cur tag a b c d lbr flags : UInt32} {newExpr : VExpr}
    (hcur : A.exprValid cur)
    (hspec : ValidNewExpr A tag a b c d lbr flags newExpr)
    (htag : m.read32 (exprAddr cur) = tag)
    (ha : m.read32 (exprAddr cur + 4) = a)
    (hb : m.read32 (exprAddr cur + 8) = b)
    (hc : m.read32 (exprAddr cur + 12) = c)
    (hd : m.read32 (exprAddr cur + 16) = d) :
    A.denoteExpr cur = newExpr := by
  have hns := A.expr_node_spec cur hcur
  dsimp only at hns
  rw [htag, ha, hb, hc, hd] at hns
  rcases hspec with
    ⟨rfl, _, _, _, _, _, _, rfl⟩ |
    ⟨rfl, _, _, _, _, rfl⟩ |
    ⟨rfl, _, _, _, _, _, _, rfl⟩ |
    ⟨rfl, _, _, _, _, rfl⟩ |
    ⟨rfl, _, _, rfl⟩ |
    ⟨rfl, _, _, rfl⟩ |
    ⟨rfl, _, _, _, rfl⟩ |
    ⟨rfl, _, _, rfl⟩ |
    ⟨rfl, _, _, _, _, rfl⟩
  all_goals
    cases hde : A.denoteExpr cur <;> simp only [hde] at hns
    all_goals first
      | (rcases hns with ⟨h0, _⟩; exact absurd h0 (by decide))
      | (rcases hns with ⟨_, rfl⟩; rfl)
      | (rcases hns with ⟨_, _, rfl⟩; rfl)
      | (rcases hns with ⟨_, _, rfl, _, rfl⟩; rfl)
      | (rcases hns with ⟨_, rfl, _, rfl, _, rfl, rfl⟩; rfl)
      | (rcases hns with ⟨_, rfl, _, rfl, _, rfl, _, rfl⟩; rfl)
      | (rcases hns with ⟨_, rfl, rfl, _, rfl⟩; rfl)

/-- Exact decoded AST of `$expr_node_eq` (func 51, `Generated.All.spec_51`). -/
def exprNodeEqInstrs : List Instr :=
  [.localGet 0, .i32Const 5, .i32Shl, .localSet 7,
   .localGet 7, .i32Load 2 0x06800014, .localGet 6, .i32Ne,
   .ifElse .empty [.i32Const 0, .ret] [],
   .localGet 7, .i32Load 2 0x06800000, .localGet 1, .i32Ne,
   .ifElse .empty [.i32Const 0, .ret] [],
   .i32Const 1, .localGet 1, .i32Shl, .i32Const 0x308, .i32And, .i32Eqz,
   .ifElse .empty [
     .localGet 7, .i32Load 2 0x06800004, .localGet 2, .i32Xor,
     .localGet 7, .i32Load 2 0x06800008, .localGet 3, .i32Xor, .i32Or,
     .localGet 7, .i32Load 2 0x0680000C, .localGet 4, .i32Xor,
     .localGet 7, .i32Load 2 0x06800010, .localGet 5, .i32Xor, .i32Or,
     .i32Or, .i32Eqz, .ret
   ] [],
   .localGet 1, .i32Const 3, .i32Eq,
   .ifElse .empty [
     .localGet 7, .i32Load 2 0x06800004, .localGet 2, .i32Eq,
     .localGet 7, .i32Load 2 0x0680000C, .localGet 4, .i32Eq, .i32And,
     .ifElse .empty [
       .localGet 7, .i32Load 2 0x06800008, .localGet 3, .localGet 4, .call fid_lvl_list_eq, .ret
     ] [],
     .i32Const 0, .ret
   ] [],
   .localGet 1, .i32Const 8, .i32Eq,
   .ifElse .empty [
     .localGet 7, .i32Load 2 0x0680000C, .localGet 4, .i32Eq,
     .ifElse .empty [
       .localGet 4, .i32Eqz,
       .ifElse .empty [
         .localGet 7, .i32Load 2 0x06800004, .localGet 2, .i32Eq,
         .localGet 7, .i32Load 2 0x06800008, .localGet 3, .i32Eq, .i32And, .ret
       ] [
         .localGet 7, .i32Load 2 0x06800004, .localGet 2, .localGet 4, .call fid_lvl_list_eq, .ret
       ]
     ] [],
     .i32Const 0, .ret
   ] [],
   .localGet 7, .i32Load 2 0x06800004, .localGet 2, .call fid_str_eq]

set_option maxRecDepth 2048 in
theorem decode_spec_51 :
    Decode.decodeBody spec_51.rawBytes = some ⟨1, exprNodeEqInstrs⟩ := rfl


theorem expr_node_eq_triple (env : ModuleEnv) {m g envV lctx} (A : ArenaValid m g envV lctx)
    (cur tag a b c d h lbr flags : UInt32) {newExpr : VExpr}
    (hcur : A.exprValid cur) (hspec : ValidNewExpr A tag a b c d lbr flags newExpr) :
    WasmTriple env
      (fun st => st = ⟨initLocals [cur, tag, a, b, c, d, h], g, m, []⟩)
      exprNodeEqInstrs
      (FuncPost (fun st' =>
        st'.globals = g ∧ st'.mem = m ∧
        ∃ r : UInt32, st'.stack = [r] ∧ (r ≠ 0 → A.denoteExpr cur = newExpr))) := by
  have hlt := A.expr_valid_lt cur hcur
  have hmem := A.mem_size
  have hsh := expr_shl5_toNat cur hlt
  have hmaskZero : (((1 : UInt32) <<< (tag &&& 31)) &&& 0x308) = 0 := by
    rcases hspec with
      ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
      ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have hbd : ∀ off : UInt32, off.toNat ≤ 0x0680001C →
      (cur <<< (5 &&& 31)).toNat + off.toNat < 2 ^ 32 ∧
      (cur <<< (5 &&& 31)).toNat + off.toNat + 4 ≤ m.sizeBytes := by
    intro off hoff
    rw [hsh]; unfold exprMaxEntries Kernel.memSizeBytes at *; omega
  have hnw14 := (hbd 0x06800014 (by decide)).1; have hbd14 := (hbd 0x06800014 (by decide)).2
  have hnw00 := (hbd 0x06800000 (by decide)).1; have hbd00 := (hbd 0x06800000 (by decide)).2
  have hnw04 := (hbd 0x06800004 (by decide)).1; have hbd04 := (hbd 0x06800004 (by decide)).2
  have hnw08 := (hbd 0x06800008 (by decide)).1; have hbd08 := (hbd 0x06800008 (by decide)).2
  have hnw0C := (hbd 0x0680000C (by decide)).1; have hbd0C := (hbd 0x0680000C (by decide)).2
  have hnw10 := (hbd 0x06800010 (by decide)).1; have hbd10 := (hbd 0x06800010 (by decide)).2
  rintro _ rfl; unfold exprNodeEqInstrs FuncPost
  apply wp_localGet; wasm_norm
  apply wp_i32Const; apply wp_i32Shl; apply wp_localSet
  apply wp_localGet; wasm_norm
  apply wp_i32Load_add hnw14 hbd14
  apply wp_localGet; wasm_norm
  apply wp_i32Ne; wasm_norm
  apply wp_ifElse
  · intro _; wasm_vcg; exact ⟨0, rfl, fun h0 => absurd rfl h0⟩
  · intro _
    apply wp_nil; dsimp only
    apply wp_localGet; wasm_norm
    apply wp_i32Load_add hnw00 hbd00
    apply wp_localGet; wasm_norm
    apply wp_i32Ne; wasm_norm
    apply wp_ifElse
    · intro _; wasm_vcg; exact ⟨0, rfl, fun h0 => absurd rfl h0⟩
    · intro htagEq
      apply wp_nil; dsimp only
      simp only [Wasm.VCG.boolToU32_ne_zero, show ((1 : Nat) == 7) = false by decide, Bool.false_eq_true, ↓reduceIte] at htagEq
      apply wp_i32Const; apply wp_localGet; wasm_norm
      apply wp_i32Shl; apply wp_i32Const; apply wp_i32And; apply wp_i32Eqz; wasm_norm
      apply wp_ifElse
      · intro _
        wasm_vcg
        simp only [show ((2 : Nat) == 7) = false by decide, show ((3 : Nat) == 7) = false by decide,
                   show ((4 : Nat) == 7) = false by decide, show ((5 : Nat) == 7) = false by decide,
                   Bool.false_eq_true, ↓reduceIte]
        refine ⟨_, rfl, fun hne => ?_⟩
        have hdiff0 : (((m.read32 ((cur <<< (5 &&& 31)) + 0x06800004) ^^^ a) |||
                        (m.read32 ((cur <<< (5 &&& 31)) + 0x06800008) ^^^ b)) |||
                       ((m.read32 ((cur <<< (5 &&& 31)) + 0x0680000C) ^^^ c) |||
                        (m.read32 ((cur <<< (5 &&& 31)) + 0x06800010) ^^^ d))) = 0 :=
          Classical.byContradiction fun hnz => by
            have : boolToU32 ((((m.read32 ((cur <<< (5 &&& 31)) + 0x06800004) ^^^ a) |||
                                (m.read32 ((cur <<< (5 &&& 31)) + 0x06800008) ^^^ b)) |||
                               ((m.read32 ((cur <<< (5 &&& 31)) + 0x0680000C) ^^^ c) |||
                                (m.read32 ((cur <<< (5 &&& 31)) + 0x06800010) ^^^ d))) == 0) = 0 := by
              rw [beq_false_of_ne hnz]; rfl
            exact hne this
        obtain ⟨hab, hcd⟩ := u32_or_eq_zero hdiff0
        obtain ⟨ha0, hb0⟩ := u32_or_eq_zero hab
        obtain ⟨hc0, hd0⟩ := u32_or_eq_zero hcd
        have ht0 : m.read32 (exprAddr cur) = tag := by
          have hc0' : (cur <<< (5 &&& 31)) + 0x06800000 = exprAddr cur := by
            simpa using expr_off_comm cur 0 hlt (by decide)
          rw [← hc0']
          exact bne_eq_false_iff_eq.mp htagEq
        have ha1 : m.read32 (exprAddr cur + 4) = a := by
          rw [← expr_off_comm cur 4 hlt (by decide)]; exact u32_xor_eq_zero ha0
        have hb1 : m.read32 (exprAddr cur + 8) = b := by
          rw [← expr_off_comm cur 8 hlt (by decide)]; exact u32_xor_eq_zero hb0
        have hc1 : m.read32 (exprAddr cur + 12) = c := by
          rw [← expr_off_comm cur 12 hlt (by decide)]; exact u32_xor_eq_zero hc0
        have hd1 : m.read32 (exprAddr cur + 16) = d := by
          rw [← expr_off_comm cur 16 hlt (by decide)]; exact u32_xor_eq_zero hd0
        exact denoteExpr_eq_of_fields A hcur hspec ht0 ha1 hb1 hc1 hd1
      · intro hbad
        simp only [Wasm.VCG.boolToU32_ne_zero, show ((1 : Nat) == 7) = false by decide, Bool.false_eq_true, ↓reduceIte] at hbad
        have hbad' : ((((1 : UInt32) <<< (tag &&& 31)) &&& 0x308) == 0) = false := hbad
        rw [hmaskZero] at hbad'; exact absurd hbad' (by decide)


end Proofs.ArenaAlloc
