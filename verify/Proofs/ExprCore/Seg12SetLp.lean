import Proofs.ExprCore.Seg12Layout

/-!
  `Proofs.ExprCore.Seg12SetLp` — **E1 Closure (Part 1b): 3-Segment `$expr_set_has_lp` (`spec_50`)**
  valid across ALL 3 Expr Arena segments (`id < 0x03CBFFF0 < exprHasLpMaxId`).
-/

namespace Proofs.ExprSeg12

open Wasm Kernel Wasm.Hoare Wasm.VCG Proofs.ArenaAlloc Proofs.VerticalCore

private theorem bit8_nat_test_seg (u : UInt32) (k : Nat) (hk : k < 8) :
    (((u >>> UInt32.ofNat k) &&& 1) != 0) = Nat.testBit u.toNat k := by
  have hk32 : (UInt32.ofNat k).toNat % 32 = k := by simp; omega
  have hshr : (u >>> UInt32.ofNat k).toNat = u.toNat / 2 ^ k := by
    rw [UInt32.toNat_shiftRight, hk32, Nat.shiftRight_eq_div_pow]
  have hand : ((u >>> UInt32.ofNat k) &&& 1).toNat = (u.toNat / 2 ^ k) % 2 := by
    rw [UInt32.toNat_and, hshr]; have h1 : (1 : UInt32).toNat = 2 ^ 1 - 1 := rfl
    rw [h1, Nat.and_two_pow_sub_one_eq_mod]
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
  have hmod2 : (u.toNat / 2 ^ k) % 2 = 0 ∨ (u.toNat / 2 ^ k) % 2 = 1 := by omega
  rcases hmod2 with hm | hm
  · have hz : ((u >>> UInt32.ofNat k) &&& 1) = 0 :=
      UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by
        change ((u >>> UInt32.ofNat k) &&& 1).toNat = 0; rw [hand]; exact hm))
    simp [hz, hm]
  · have hnz : ((u >>> UInt32.ofNat k) &&& 1) ≠ 0 := fun h => by
      have := congrArg UInt32.toNat h; rw [hand] at this; simp at this; omega
    simp [bne_iff_ne.mpr hnz, hm]

private theorem bit8_set_self_seg (b : UInt8) (k : UInt32) (hk : k.toNat < 8) (val : UInt32) :
    ((((if (val != 0) = true then b.toUInt32 ||| (1 <<< k) else b.toUInt32 &&& ((1 <<< k) ^^^ 255)) &&& 255).toUInt8.toUInt32 >>> k) &&& 1 != 0) = (val != 0) := by
  have hkEq : k = UInt32.ofNat k.toNat := UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by simp))
  rw [hkEq, bit8_nat_test_seg _ k.toNat hk]
  have htrunc : ∀ u : UInt32, ((u &&& 255).toUInt8.toUInt32).toNat = u.toNat % 256 := fun u => by
    rw [UInt8.toNat_toUInt32, UInt32.toNat_toUInt8, UInt32.toNat_and]
    have h255 : (255 : UInt32).toNat = 2 ^ 8 - 1 := by decide
    rw [h255, Nat.and_two_pow_sub_one_eq_mod]; omega
  have hmod256 : ∀ n : Nat, Nat.testBit (n % 256) k.toNat = Nat.testBit n k.toNat := fun n =>
    Nat.testBit_mod_two_pow n 8 k.toNat ▸ (by simp [hk])
  have hmask : ((1 : UInt32) <<< UInt32.ofNat k.toNat).toNat = 2 ^ k.toNat := by
    rw [UInt32.toNat_shiftLeft]; have hk32 : (UInt32.ofNat k.toNat).toNat % 32 = k.toNat := by simp; omega
    rw [hk32, show (1 : UInt32).toNat = 1 from rfl, Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.pow_lt_pow_right (by omega) hk) (by decide : 2 ^ 8 ≤ 2 ^ 32))
  rcases Bool.eq_false_or_eq_true (val != 0) with hv | hv <;> simp only [hv, Bool.false_eq_true, ↓reduceIte, htrunc, hmod256]
  · rw [UInt32.toNat_or, hmask, Nat.testBit_or, Nat.testBit_two_pow_self]; simp
  · rw [UInt32.toNat_and, UInt32.toNat_xor, hmask, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow_self]
    have h255 : Nat.testBit 255 k.toNat = true := by
      have : k.toNat = 0 ∨ k.toNat = 1 ∨ k.toNat = 2 ∨ k.toNat = 3 ∨
             k.toNat = 4 ∨ k.toNat = 5 ∨ k.toNat = 6 ∨ k.toNat = 7 := by omega
      rcases this with h | h | h | h | h | h | h | h <;> rw [h] <;> decide
    change (b.toUInt32.toNat.testBit k.toNat && (true ^^ Nat.testBit 255 k.toNat)) = false; simp [h255]

private theorem bit8_set_other_seg (b : UInt8) (k j : UInt32) (hk : k.toNat < 8) (hj : j.toNat < 8)
    (hne : j ≠ k) (val : UInt32) :
    ((((if (val != 0) = true then b.toUInt32 ||| (1 <<< k) else b.toUInt32 &&& ((1 <<< k) ^^^ 255)) &&& 255).toUInt8.toUInt32 >>> j) &&& 1 != 0) =
    ((b.toUInt32 >>> j) &&& 1 != 0) := by
  have hneNat : k.toNat ≠ j.toNat := fun h => hne (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h.symm))
  have hkEq : k = UInt32.ofNat k.toNat := UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by simp))
  have hjEq : j = UInt32.ofNat j.toNat := UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by simp))
  rw [hjEq, hkEq, bit8_nat_test_seg _ j.toNat hj, bit8_nat_test_seg _ j.toNat hj]
  have htrunc : ∀ u : UInt32, ((u &&& 255).toUInt8.toUInt32).toNat = u.toNat % 256 := fun u => by
    rw [UInt8.toNat_toUInt32, UInt32.toNat_toUInt8, UInt32.toNat_and]
    have h255 : (255 : UInt32).toNat = 2 ^ 8 - 1 := by decide
    rw [h255, Nat.and_two_pow_sub_one_eq_mod]; omega
  have hmod256 : ∀ n : Nat, Nat.testBit (n % 256) j.toNat = Nat.testBit n j.toNat := fun n =>
    Nat.testBit_mod_two_pow n 8 j.toNat ▸ (by simp [hj])
  have hmask : ((1 : UInt32) <<< UInt32.ofNat k.toNat).toNat = 2 ^ k.toNat := by
    rw [UInt32.toNat_shiftLeft]; have hk32 : (UInt32.ofNat k.toNat).toNat % 32 = k.toNat := by simp; omega
    rw [hk32, show (1 : UInt32).toNat = 1 from rfl, Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.pow_lt_pow_right (by omega) hk) (by decide : 2 ^ 8 ≤ 2 ^ 32))
  have hpowF : Nat.testBit (2 ^ k.toNat) j.toNat = false := by rw [Nat.testBit_two_pow]; exact decide_eq_false hneNat
  rcases Bool.eq_false_or_eq_true (val != 0) with hv | hv <;> simp only [hv, Bool.false_eq_true, ↓reduceIte, htrunc, hmod256]
  · rw [UInt32.toNat_or, hmask, Nat.testBit_or, hpowF]; simp
  · rw [UInt32.toNat_and, UInt32.toNat_xor, hmask, Nat.testBit_and, Nat.testBit_xor, hpowF]
    have h255 : Nat.testBit 255 j.toNat = true := by
      have : j.toNat = 0 ∨ j.toNat = 1 ∨ j.toNat = 2 ∨ j.toNat = 3 ∨
             j.toNat = 4 ∨ j.toNat = 5 ∨ j.toNat = 6 ∨ j.toNat = 7 := by omega
      rcases this with h | h | h | h | h | h | h | h <;> rw [h] <;> decide
    change (b.toUInt32.toNat.testBit j.toNat && (false ^^ Nat.testBit 255 j.toNat)) = b.toUInt32.toNat.testBit j.toNat; simp [h255]

/-- `$expr_set_has_lp` (`spec_50`) `WasmTriple` valid across ALL 3 segments (`id < 0x03CBFFF0`). -/
theorem expr_set_has_lp_seg12_triple (env : ModuleEnv) (id val : UInt32) (g : Nat → UInt32) (m : ByteMem)
    (hid : id.toNat < exprSeg2Limit) (hmem : Kernel.memSizeBytes ≤ m.sizeBytes) :
    WasmTriple env
      (fun st => st = ⟨initLocals [id, val], g, m, []⟩)
      exprSetHasLpInstrs
      (FuncPost (fun st' =>
        st'.stack = [] ∧ st'.globals = g ∧
        Modifies (fun a => a = 0x62000000 + (id >>> 3).toNat) (fun _ => False) ⟨initLocals [id, val], g, m, []⟩ st' ∧
        exprHasLpBit st'.mem id = (val != 0) ∧
        (∀ e : UInt32, e.toNat < exprSeg2Limit → e ≠ id → exprHasLpBit st'.mem e = exprHasLpBit m e))) := by
  have hsh : (id >>> (3 &&& 31)).toNat = id.toNat / 8 := by
    rw [UInt32.toNat_shiftRight]; have h3 : ((3 : UInt32) &&& 31).toNat % 32 = 3 := by decide
    rw [h3]; simp [Nat.shiftRight_eq_div_pow]
  have hsh' : (id >>> 3).toNat = id.toNat / 8 := by
    rw [UInt32.toNat_shiftRight]; have h3 : (3 : UInt32).toNat % 32 = 3 := by decide
    rw [h3]; simp [Nat.shiftRight_eq_div_pow]
  have hnw : (id >>> (3 &&& 31)).toNat + (0x62000000 : UInt32).toNat < 2 ^ 32 := by
    rw [hsh]; have hb : (0x62000000 : UInt32).toNat = 0x62000000 := by decide
    rw [hb]; unfold exprSeg2Limit at hid; omega
  have hbd : (id >>> (3 &&& 31)).toNat + (0x62000000 : UInt32).toNat + 1 ≤ m.sizeBytes := by
    rw [hsh]; have hb : (0x62000000 : UInt32).toNat = 0x62000000 := by decide
    rw [hb]; unfold exprSeg2Limit Kernel.memSizeBytes at *; omega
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
    rw [hb]; unfold exprSeg2Limit at hid; omega
  have hkLt : (id &&& 7).toNat < 8 := by
    rw [UInt32.toNat_and]; have : (7 : UInt32).toNat = 7 := by decide
    have := Nat.and_le_right (n := id.toNat) (m := (7 : UInt32).toNat); omega
  have hand7 : (id &&& 7) &&& 31 = id &&& 7 := by
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change ((id &&& 7) &&& 31).toNat = (id &&& 7).toNat
    rw [UInt32.toNat_and, UInt32.toNat_and]
    have h7 : (7 : UInt32).toNat = 2 ^ 3 - 1 := by decide
    have h31 : (31 : UInt32).toNat = 2 ^ 5 - 1 := by decide
    rw [h7, h31, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]; omega
  refine ⟨Modifies.store8 hm' (by rw [haddrToNat]), ?_, ?_⟩
  · unfold exprHasLpBit
    rw [← hcomm, ByteMem.read8_store8_same hm', hand7]
    exact bit8_set_self_seg (m.read8 ((id >>> (3 &&& 31)) + 0x62000000)) (id &&& 7) hkLt val
  · intro e he hne; unfold exprHasLpBit
    by_cases hbyte : (e >>> 3) = (id >>> 3)
    · have hbitNe : (e &&& 7) ≠ (id &&& 7) := by
        intro heq; apply hne
        have heq1 : e.toNat / 8 = id.toNat / 8 := by
          have := congrArg UInt32.toNat hbyte
          simp only [UInt32.toNat_shiftRight, show (3 : UInt32).toNat % 32 = 3 by decide, Nat.shiftRight_eq_div_pow] at this
          exact this
        have heq2 : e.toNat % 8 = id.toNat % 8 := by
          have := congrArg UInt32.toNat heq
          have h7 : (7 : UInt32).toNat = 2 ^ 3 - 1 := by decide
          rw [UInt32.toNat_and, UInt32.toNat_and, h7, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod] at this
          exact this
        exact UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by change e.toNat = id.toNat; omega))
      have hjLt : (e &&& 7).toNat < 8 := by
        rw [UInt32.toNat_and]; have : (7 : UInt32).toNat = 7 := by decide
        have := Nat.and_le_right (n := e.toNat) (m := (7 : UInt32).toNat); omega
      rw [hbyte, ← hcomm, ByteMem.read8_store8_same hm', hand7]
      exact bit8_set_other_seg (m.read8 ((id >>> (3 &&& 31)) + 0x62000000)) (id &&& 7) (e &&& 7) hkLt hjLt hbitNe val
    · have hneAddr : (0x62000000 : UInt32) + (e >>> 3) ≠ (id >>> (3 &&& 31)) + 0x62000000 := by
        rw [hcomm]; intro heq; apply hbyte
        have := congrArg (fun u : UInt32 => u - 0x62000000) heq
        simpa using this
      rw [ByteMem.read8_store8_disjoint hm' hneAddr]

end Proofs.ExprSeg12
