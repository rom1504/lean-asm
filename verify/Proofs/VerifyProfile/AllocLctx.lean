import Proofs.VerifyProfile.LeafBundleDischarge
import Proofs.Lctx

/-!
  `Proofs.VerifyProfile.AllocLctx` — Wave 29 Track A2:
  Zero-bytecode-assumption real-bytecode `PWP` discharge for `$r2_lctx_push` (`spec_119`)
  and `$lctx_push` (`spec_16`) on `GeneratedVerify.verifyKernelEnv`, discharging BOTH
  `lctxPush_pwp` (`val = 0`) and `lctxPushLet_pwp` (`val ≠ 0`).
-/

namespace Proofs.VerifyProfile

open Wasm Wasm.Hoare Kernel Spec Generated.All Generated.Vertical Generated.Decoded
open Proofs.VerticalCore Proofs.VerticalLeaf Proofs.DeclAlloc Proofs.VerticalF2 Proofs.VerticalF3
open Proofs.CoreDttSound Proofs.WhnfDefEqSound

set_option maxRecDepth 8192 in
theorem v_h16 : GeneratedVerify.verifyKernelEnv 16 = some spec_16 := rfl

set_option maxRecDepth 8192 in
theorem v_h119 : GeneratedVerify.verifyKernelEnv FuncId.r2_lctx_push = some spec_119 := rfl

private theorem v_spec16_raw : spec_16.rawBytes = Generated.rawBody_lctx_push := rfl

def r2LctxPushInstrs : List Instr :=
  [.localGet 0, .localGet 1, .localGet 2, .localGet 3, .call 16, .localSet 4,
   .localGet 4,
   .ifElse .empty
     [.i32Const 44, .globalGet 7, .i32Store 2 0,
      .i32Const 48, .globalGet 6, .i32Store 2 0,
      .i32Const 52, .globalGet 11, .i32Store 2 0] [],
   .localGet 4]

theorem v_dec_119 :
    Decode.decodeBody spec_119.rawBytes = some ⟨1, r2LctxPushInstrs⟩ := rfl

private theorem read32_eq_of_read8_range {m1 m2 : ByteMem} {b : UInt32} (hb : b.toNat + 4 ≤ 2 ^ 32)
    (h : ∀ a : UInt32, b.toNat ≤ a.toNat → a.toNat < b.toNat + 4 → m1.read8 a = m2.read8 a) :
    m1.read32 b = m2.read32 b :=
  ByteMem.read32_eq_of_read8_eq (h b (Nat.le_refl _) (by omega))
    (h (b + 1) (by rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl]; omega)
      (by rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl]; omega))
    (h (b + 2) (by rw [UInt32.toNat_add, show (2 : UInt32).toNat = 2 from rfl]; omega)
      (by rw [UInt32.toNat_add, show (2 : UInt32).toNat = 2 from rfl]; omega))
    (h (b + 3) (by rw [UInt32.toNat_add, show (3 : UInt32).toNat = 3 from rfl]; omega)
      (by rw [UInt32.toNat_add, show (3 : UInt32).toNat = 3 from rfl]; omega))

private theorem read32_store32_disjoint {mA mB : ByteMem} {ea v b : UInt32}
    (hst : mA.store32 ea v = some mB) (hea : ea.toNat + 4 ≤ 2 ^ 32) (hb : b.toNat + 4 ≤ 2 ^ 32)
    (hsep : b.toNat + 4 ≤ ea.toNat ∨ ea.toNat + 4 ≤ b.toNat) : mB.read32 b = mA.read32 b :=
  read32_eq_of_read8_range hb fun a hlo hhi => ByteMem.read8_store32_disjoint hst hea (by omega)

private theorem set_error_pwp_disj (m : ByteMem) (g : Nat → UInt32) (a b c : UInt32) :
    PWP GeneratedVerify.verifyKernelEnv Proofs.DeclAlloc.setErrorInstrs ⟨initLocals [a, b, c], g, m, []⟩
      (fun cc st1 => (cc = .normal ∨ cc = .ret) → st1.stack = [] ∧ st1.globals = g ∧
        st1.mem.sizeBytes = m.sizeBytes ∧ ∀ x : UInt32, 0x2C ≤ x.toNat → st1.mem.read8 x = m.read8 x) := by
  unfold Proofs.DeclAlloc.setErrorInstrs
  apply pwp_i32Const; apply pwp_i32Load; intro _ _ _
  apply pwp_i32Eqz; apply pwp_localGet; apply pwp_i32Eqz; apply pwp_i32Or; apply pwp_ifElse
  · intro _
    apply pwp_i32Const; apply pwp_localGet; apply pwp_i32Store; intro ea1 hea1 _ m1 hm1
    have h1 : ea1 = 0 := by simp [effectiveAddr] at hea1; exact hea1.symm
    subst h1
    apply pwp_i32Const; apply pwp_localGet; apply pwp_i32Store; intro ea2 hea2 _ m2 hm2
    have h2 : ea2 = 4 := by simp [effectiveAddr] at hea2; exact hea2.symm
    subst h2
    apply pwp_i32Const; apply pwp_localGet; apply pwp_i32Store; intro ea3 hea3 _ m3 hm3
    have h3 : ea3 = 8 := by simp [effectiveAddr] at hea3; exact hea3.symm
    subst h3
    apply pwp_nil; apply pwp_nil
    refine fun _ => ⟨rfl, rfl,
      (ByteMem.store32_sizeBytes hm3).trans ((ByteMem.store32_sizeBytes hm2).trans (ByteMem.store32_sizeBytes hm1)),
      fun x hx => (ByteMem.read8_store32_disjoint hm3 (a := x) (by decide) (Or.inr (by rw [show (8 : UInt32).toNat = 8 from rfl]; omega))).trans
        ((ByteMem.read8_store32_disjoint hm2 (a := x) (by decide) (Or.inr (by rw [show (4 : UInt32).toNat = 4 from rfl]; omega))).trans
         (ByteMem.read8_store32_disjoint hm1 (a := x) (by decide) (Or.inr (by rw [show (0 : UInt32).toNat = 0 from rfl]; omega))))⟩
  · intro _; apply pwp_nil; apply pwp_nil; exact fun _ => ⟨rfl, rfl, rfl, fun _ _ => rfl⟩

private theorem lctxPush_pwp_core {m : ByteMem} {g : Nat → UInt32}
    (hsp : (g 6).toNat ≤ Kernel.lctxMaxEntries)
    (nm ty val bi : UInt32) :
    PWP GeneratedVerify.verifyKernelEnv
      (Decode.decodeBody Generated.rawBody_lctx_push |>.getD ⟨0, []⟩).instrs
      ⟨initLocals [nm, ty, val, bi], g, m, []⟩
      (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
        st1.mem.sizeBytes = m.sizeBytes ∧
        (∀ a : UInt32, (a.toNat < 0x39000000 ∨ 0x3A000000 ≤ a.toNat) → (r ≠ 0 → st1.mem.read8 a = m.read8 a)) ∧
        (∀ a : UInt32, 0x2C ≤ a.toNat → (r = 0 → st1.mem.read8 a = m.read8 a)) ∧
        (∀ k, k ≠ 6 → k ≠ 7 → st1.globals k = g k) ∧
        (r = 0 → st1.globals = g) ∧
        (r ≠ 0 → r = g 6 + 1 ∧ st1.globals 6 = r ∧ r.toNat < Kernel.lctxMaxEntries ∧
          st1.mem.read32 (lctxAddr r) = ty ∧ st1.mem.read32 (lctxAddr r + 4) = val)) := by
  rw [Proofs.Lctx.decode_lctx_push]; dsimp only [Option.getD]
  change PWP GeneratedVerify.verifyKernelEnv _ ⟨initLocals [nm, ty, val, bi], g, m, []⟩ _
  simp only [Generated.GlobalId.g_lctx_sp, Generated.GlobalId.g_lctx_gen]
  apply pwp_globalGet; apply pwp_i32Const; apply pwp_i32Add; apply pwp_localSet
  apply pwp_localGet; apply pwp_i32Const; apply pwp_i32GeU
  simp only [setAt, beq_self_eq_true, ↓reduceIte]
  have hidNat : (g 6 + 1).toNat = (g 6).toNat + 1 := by
    rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl]; unfold Kernel.lctxMaxEntries at hsp; omega
  apply pwp_ifElse
  · intro _
    apply pwp_i32Const; apply pwp_localGet; apply pwp_i32Const
    refine pwp_call_raw v_h4 v_dec_4' rfl
      ((set_error_pwp_disj m g 13 (setAt (initLocals [nm, ty, val, bi]) 4 (g 6 + 1) 4) 0).weaken
        fun cbE stE hPostE hcbE rvE hrvE => ?_)
    obtain ⟨_, hgE, hszE, hdisjE⟩ := hPostE hcbE
    simp only [spec_4, takeResults, Option.some.injEq] at hrvE; subst hrvE
    apply pwp_i32Const; apply pwp_ret
    intro _ r htk
    simp only [takeResults, Option.some.injEq, List.cons.injEq, and_true] at htk; subst htk
    exact ⟨hszE, fun _ _ h => absurd rfl h, fun a ha _ => hdisjE a ha,
      fun k _ _ => by rw [hgE], fun _ => hgE, fun h => absurd rfl h⟩
  · intro hNotGe
    have hidLt : (g 6 + 1).toNat < Kernel.lctxMaxEntries := by
      unfold Kernel.lctxMaxEntries
      cases hle : decide ((786430 : UInt32) ≤ g 6 + 1) with
      | false =>
        have : ¬ ((786430 : UInt32) ≤ g 6 + 1) := of_decide_eq_false hle
        have : ¬ (786430 ≤ (g 6 + 1).toNat) := fun h => this (UInt32.le_iff_toNat_le.mpr h)
        omega
      | true =>
        have hle' : (786430 : UInt32) ≤ g 6 + 1 := of_decide_eq_true hle
        simp [hle', boolToU32] at hNotGe
    have hAddrNat : (lctxAddr (g 6 + 1)).toNat = 0x39000000 + (g 6 + 1).toNat * 16 := by
      unfold lctxAddr Kernel.lctxMaxEntries at *
      rw [UInt32.toNat_add, UInt32.toNat_shiftLeft, show (4 : UInt32).toNat % 32 = 4 by decide,
        Nat.shiftLeft_eq, show (0x39000000 : UInt32).toNat = 0x39000000 from rfl]; omega
    have hGenAddrNat : ((g 6 + 1) <<< (2 &&& 31) + (0x39C00000 : UInt32)).toNat = 0x39C00000 + (g 6 + 1).toNat * 4 := by
      unfold Kernel.lctxMaxEntries at hidLt
      rw [UInt32.toNat_add, UInt32.toNat_shiftLeft, show ((2 : UInt32) &&& 31).toNat % 32 = 2 by decide,
        Nat.shiftLeft_eq, show (0x39C00000 : UInt32).toNat = 0x39C00000 from rfl]; omega
    have h4Nat : (lctxAddr (g 6 + 1) + 4).toNat = (lctxAddr (g 6 + 1)).toNat + 4 := by
      rw [UInt32.toNat_add, show (4 : UInt32).toNat = 4 from rfl]; unfold Kernel.lctxMaxEntries at hidLt; omega
    have h8Nat : (lctxAddr (g 6 + 1) + 8).toNat = (lctxAddr (g 6 + 1)).toNat + 8 := by
      rw [UInt32.toNat_add, show (8 : UInt32).toNat = 8 from rfl]; unfold Kernel.lctxMaxEntries at hidLt; omega
    have h12Nat : (lctxAddr (g 6 + 1) + 12).toNat = (lctxAddr (g 6 + 1)).toNat + 12 := by
      rw [UInt32.toNat_add, show (12 : UInt32).toNat = 12 from rfl]; unfold Kernel.lctxMaxEntries at hidLt; omega
    have hNe0 : g 6 + 1 ≠ 0 := fun h0 => by have := congrArg UInt32.toNat h0; simp only [show (0 : UInt32).toNat = 0 from rfl] at this; omega
    apply pwp_nil; apply pwp_localGet; apply pwp_globalSet
    apply pwp_i32Const; apply pwp_localGet; apply pwp_i32Const; apply pwp_i32Shl; apply pwp_i32Add; apply pwp_localSet
    apply pwp_localGet; apply pwp_i32Const; apply pwp_i32Shl; apply pwp_i32Load; intro _ _ _
    apply pwp_localSet
    apply pwp_localGet; apply pwp_i32Const; apply pwp_i32Sub; apply pwp_i32Const; apply pwp_i32Shl; apply pwp_i32Load; intro _ _ _
    apply pwp_localSet
    apply pwp_localGet; apply pwp_globalGet; apply pwp_i32GtU
    apply pwp_localGet; apply pwp_localGet; apply pwp_i32GtU; apply pwp_i32And
    apply pwp_localGet; apply pwp_i32Load; intro eaTy heaTy _
    apply pwp_localGet; apply pwp_i32Eq
    apply pwp_localGet; apply pwp_i32Load; intro eaVal heaVal _
    apply pwp_localGet; apply pwp_i32Eq; apply pwp_i32And; apply pwp_i32And
    apply pwp_ifElse
    · intro hReuse
      have hEaTy : eaTy = lctxAddr (g 6 + 1) := by
        simp only [effectiveAddr, setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at heaTy
        split at heaTy <;> cases heaTy; simp [lctxAddr, show ((4 : UInt32) &&& 31) = 4 from rfl]
      have hEaVal : eaVal = lctxAddr (g 6 + 1) + 4 := by
        simp only [effectiveAddr, setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at heaVal
        split at heaVal <;> cases heaVal; rw [UInt32.add_comm]; simp [lctxAddr, show ((4 : UInt32) &&& 31) = 4 from rfl]
      have ⟨hTyEq, hValEq⟩ : m.read32 (lctxAddr (g 6 + 1)) = ty ∧ m.read32 (lctxAddr (g 6 + 1) + 4) = val := by
        rw [hEaTy, hEaVal] at hReuse
        simp only [setAt, initLocals, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hReuse
        have hAnd4 : ∀ b1 b2 b3 b4 : Bool,
            (((boolToU32 b1 &&& boolToU32 b2) &&& (boolToU32 b3 &&& boolToU32 b4)) != 0) = true → b3 = true ∧ b4 = true := by
          intro b1 b2 b3 b4 h; cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> simp [boolToU32] at h ⊢
        obtain ⟨h3, h4⟩ := hAnd4 _ _ _ _ hReuse
        exact ⟨beq_iff_eq.mp h3, beq_iff_eq.mp h4⟩
      apply pwp_localGet; apply pwp_localGet; apply pwp_i32Store; intro ea8 hea8 _ m1 hm1
      have h8 : ea8 = lctxAddr (g 6 + 1) + 8 := by
        simp only [effectiveAddr, setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hea8
        split at hea8 <;> cases hea8; rw [UInt32.add_comm]; simp [lctxAddr, show ((4 : UInt32) &&& 31) = 4 from rfl]
      subst h8
      apply pwp_localGet; apply pwp_localGet; apply pwp_i32Store; intro ea12 hea12 _ m2 hm2
      have h12 : ea12 = lctxAddr (g 6 + 1) + 12 := by
        simp only [effectiveAddr, setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hea12
        split at hea12 <;> cases hea12; rw [UInt32.add_comm]; simp [lctxAddr, show ((4 : UInt32) &&& 31) = 4 from rfl]
      subst h12
      apply pwp_localGet; apply pwp_ret
      intro _ r htk
      simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
        takeResults, Option.some.injEq, List.cons.injEq, and_true] at htk; subst htk
      have hDisjSlot : ∀ a : UInt32, (a.toNat < (lctxAddr (g 6 + 1)).toNat + 8 ∨ (lctxAddr (g 6 + 1)).toNat + 16 ≤ a.toNat) →
          m2.read8 a = m.read8 a := fun a ha =>
        (ByteMem.read8_store32_disjoint hm2 (a := a) (by unfold Kernel.lctxMaxEntries at hidLt; omega) (by omega)).trans
          (ByteMem.read8_store32_disjoint hm1 (a := a) (by unfold Kernel.lctxMaxEntries at hidLt; omega) (by omega))
      refine ⟨(ByteMem.store32_sizeBytes hm2).trans (ByteMem.store32_sizeBytes hm1),
        fun a ha _ => hDisjSlot a (by unfold Kernel.lctxMaxEntries at hidLt; omega),
        fun _ _ h0 => absurd h0 hNe0, fun k hk6 _ => by simp [setAt, beq_false_of_ne hk6],
        fun h0 => absurd h0 hNe0,
        fun _ => ⟨rfl, by simp [setAt], hidLt,
          (read32_eq_of_read8_range (by unfold Kernel.lctxMaxEntries at hidLt; omega) fun a _ hhi => hDisjSlot a (Or.inl (by omega))).trans hTyEq,
          (read32_eq_of_read8_range (by unfold Kernel.lctxMaxEntries at hidLt; omega) fun a _ hhi => hDisjSlot a (Or.inl (by omega))).trans hValEq⟩⟩
    · intro _; apply pwp_nil
      apply pwp_globalGet; apply pwp_i32Const; apply pwp_i32Add; apply pwp_localSet
      apply pwp_localGet; apply pwp_globalSet
      apply pwp_localGet; apply pwp_i32Const; apply pwp_i32Shl; apply pwp_localGet; apply pwp_i32Store; intro eaG heaG _ m0 hm0
      have hEaG : eaG = ((g 6 + 1) <<< (2 &&& 31)) + (0x39C00000 : UInt32) := by
        simp only [effectiveAddr, setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at heaG
        split at heaG <;> cases heaG; rw [UInt32.add_comm]
      subst hEaG
      apply pwp_localGet; apply pwp_localGet; apply pwp_i32Store; intro ea0 hea0 _ m1 hm1
      have h0 : ea0 = lctxAddr (g 6 + 1) := by
        simp only [effectiveAddr, setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hea0
        split at hea0 <;> cases hea0; simp [lctxAddr, show ((4 : UInt32) &&& 31) = 4 from rfl]
      subst h0
      apply pwp_localGet; apply pwp_i32Const; apply pwp_i32Add; apply pwp_localGet; apply pwp_i32Store; intro ea4 hea4 _ m2 hm2
      have h4 : ea4 = lctxAddr (g 6 + 1) + 4 := by
        simp only [effectiveAddr, setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hea4
        split at hea4 <;> cases hea4; simp [lctxAddr, show ((4 : UInt32) &&& 31) = 4 from rfl]
      subst h4
      apply pwp_localGet; apply pwp_i32Const; apply pwp_i32Add; apply pwp_localGet; apply pwp_i32Store; intro ea8 hea8 _ m3 hm3
      have h8 : ea8 = lctxAddr (g 6 + 1) + 8 := by
        simp only [effectiveAddr, setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hea8
        split at hea8 <;> cases hea8; simp [lctxAddr, show ((4 : UInt32) &&& 31) = 4 from rfl]
      subst h8
      apply pwp_localGet; apply pwp_i32Const; apply pwp_i32Add; apply pwp_localGet; apply pwp_i32Store; intro ea12 hea12 _ m4 hm4
      have h12 : ea12 = lctxAddr (g 6 + 1) + 12 := by
        simp only [effectiveAddr, setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hea12
        split at hea12 <;> cases hea12; simp [lctxAddr, show ((4 : UInt32) &&& 31) = 4 from rfl]
      subst h12
      apply pwp_localGet; apply pwp_nil
      intro _ r htk
      simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
        takeResults, Option.some.injEq, List.cons.injEq, and_true] at htk; subst htk
      have hBnd : (g 6 + 1).toNat < 786430 := hidLt
      refine ⟨(ByteMem.store32_sizeBytes hm4).trans ((ByteMem.store32_sizeBytes hm3).trans
          ((ByteMem.store32_sizeBytes hm2).trans ((ByteMem.store32_sizeBytes hm1).trans (ByteMem.store32_sizeBytes hm0)))),
        fun a ha _ =>
          (ByteMem.read8_store32_disjoint hm4 (a := a) (by omega) (by omega)).trans
          ((ByteMem.read8_store32_disjoint hm3 (a := a) (by omega) (by omega)).trans
          ((ByteMem.read8_store32_disjoint hm2 (a := a) (by omega) (by omega)).trans
          ((ByteMem.read8_store32_disjoint hm1 (a := a) (by omega) (by omega)).trans
           (ByteMem.read8_store32_disjoint hm0 (a := a) (by omega) (by omega))))),
        fun _ _ h0 => absurd h0 hNe0,
        fun k hk6 hk7 => by simp [setAt, beq_false_of_ne hk6, beq_false_of_ne hk7],
        fun h0 => absurd h0 hNe0,
        fun _ => ⟨rfl, by simp [setAt], hidLt, ?_, ?_⟩⟩
      · rw [read32_store32_disjoint hm4 (by omega) (by omega) (Or.inl (by omega)),
            read32_store32_disjoint hm3 (by omega) (by omega) (Or.inl (by omega)),
            read32_store32_disjoint hm2 (by omega) (by omega) (Or.inl (by omega))]
        exact ByteMem.read32_store32_same hm1 (by omega)
      · rw [read32_store32_disjoint hm4 (by omega) (by omega) (Or.inl (by omega)),
            read32_store32_disjoint hm3 (by omega) (by omega) (Or.inl (by omega))]
        exact ByteMem.read32_store32_same hm2 (by omega)

/-- Real-bytecode `PWP` for `$r2_lctx_push` (`spec_119`) on `GeneratedVerify.verifyKernelEnv`.
    Discharges BOTH `lctxPush_pwp` (`val = 0`) and `lctxPushLet_pwp` (`val ≠ 0`). -/
theorem v_r2_lctx_push_pwp {env : VEnv} {Inv : KnotInv env}
    {m : ByteMem} {g : Nat → UInt32} {lctx : VLctx}
    (A : ArenaValid m g env lctx) (nm ty val bi : UInt32) (valOpt : Option VExpr)
    (hExtend : ∀ {m1 : ByteMem} {g1 : Nat → UInt32} (r : UInt32),
      r = g 6 + 1 → g1 6 = r → r.toNat < Kernel.lctxMaxEntries →
      (∀ k, k ≠ 6 → k ≠ 7 → g1 k = g k) → m1.sizeBytes = m.sizeBytes →
      m1.read32 (lctxAddr r) = ty → m1.read32 (lctxAddr r + 4) = val →
      (∀ a : UInt32, (a.toNat < 0x2C ∨ (0x38 ≤ a.toNat ∧ a.toNat < 0x39000000) ∨ 0x3A000000 ≤ a.toNat) →
        m1.read8 a = m.read8 a) →
      VLctx.find? lctx r = none ∧
      ∃ A1 : ArenaValid m1 g1 env ({ fvarId := r, type := A.denoteExpr ty, val? := valOpt } :: lctx),
        KnotFrameCore A A1 ∧ Inv A1) :
    ∃ spec body, GeneratedVerify.verifyKernelEnv FuncId.r2_lctx_push = some spec ∧
      Decode.decodeBody spec.rawBytes = some body ∧
      spec.numParams = 4 ∧ spec.numResults = 1 ∧
      PWP GeneratedVerify.verifyKernelEnv body.instrs ⟨initLocals [nm, ty, val, bi], g, m, []⟩
        (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
          st1.mem.sizeBytes = m.sizeBytes ∧ memAgreeOn m st1.mem 0x3B000000 (g 10).toNat ∧
          st1.globals 10 = g 10 ∧ st1.globals 41 = g 41 ∧
          (r ≠ 0 → r = g 6 + 1 ∧ st1.globals 6 = r ∧ (g 6).toNat + 1 < 2 ^ 32 ∧ VLctx.find? lctx r = none ∧
            ∃ A1 : ArenaValid st1.mem st1.globals env ({ fvarId := r, type := A.denoteExpr ty, val? := valOpt } :: lctx),
              KnotFrameCore A A1 ∧ Inv A1)) := by
  refine ⟨spec_119, ⟨1, r2LctxPushInstrs⟩, v_h119, v_dec_119, rfl, rfl, ?_⟩
  unfold r2LctxPushInstrs
  apply pwp_localGet; apply pwp_localGet; apply pwp_localGet; apply pwp_localGet
  have hDec16 : Decode.decodeBody spec_16.rawBytes =
      some (Decode.decodeBody Generated.rawBody_lctx_push |>.getD ⟨0, []⟩) := by
    rw [v_spec16_raw, Proofs.Lctx.decode_lctx_push]; rfl
  refine pwp_call_raw v_h16 hDec16 rfl
    ((lctxPush_pwp_core A.lctx_sp_bound nm ty val bi).weaken fun cbP stP hPostP hcbP rvP hrvP => ?_)
  cases hstkP : stP.stack with
  | nil => rw [hstkP] at hrvP; cases hrvP
  | cons id _ =>
    rw [hstkP, show spec_16.numResults = 1 from rfl] at hrvP
    simp only [takeResults, Option.some.injEq] at hrvP; subst hrvP
    obtain ⟨hszP, hDisjNz, hDisjZ, hGlobsP, hGlobsZ, hOkP⟩ := hPostP hcbP id (by simp [hstkP, takeResults])
    apply pwp_localSet; apply pwp_localGet
    simp only [setAt, beq_self_eq_true, ↓reduceIte]
    apply pwp_ifElse
    · intro hIdNz
      have hidNe : id ≠ 0 := bne_iff_ne.mp hIdNz
      obtain ⟨hidEq, hg6P, hidLt, htyP, hvalP⟩ := hOkP hidNe
      apply pwp_i32Const; apply pwp_globalGet; apply pwp_i32Store; intro ea1 hea1 _ m1 hm1
      have h1 : ea1 = 44 := by simp [effectiveAddr] at hea1; exact hea1.symm
      subst h1
      apply pwp_i32Const; apply pwp_globalGet; apply pwp_i32Store; intro ea2 hea2 _ m2 hm2
      have h2 : ea2 = 48 := by simp [effectiveAddr] at hea2; exact hea2.symm
      subst h2
      apply pwp_i32Const; apply pwp_globalGet; apply pwp_i32Store; intro ea3 hea3 _ m3 hm3
      have h3 : ea3 = 52 := by simp [effectiveAddr] at hea3; exact hea3.symm
      subst h3
      apply pwp_nil; apply pwp_localGet; apply pwp_nil
      intro _ r htk
      simp only [setAt, beq_self_eq_true, ↓reduceIte, takeResults, Option.some.injEq, List.cons.injEq, and_true] at htk
      subst htk
      have hDisjHdr : ∀ a : UInt32, (a.toNat < 44 ∨ 56 ≤ a.toNat) → m3.read8 a = stP.mem.read8 a := fun a ha =>
        (ByteMem.read8_store32_disjoint hm3 (a := a) (by decide) (by rw [show (52 : UInt32).toNat = 52 from rfl]; omega)).trans
        ((ByteMem.read8_store32_disjoint hm2 (a := a) (by decide) (by rw [show (48 : UInt32).toNat = 48 from rfl]; omega)).trans
         (ByteMem.read8_store32_disjoint hm1 (a := a) (by decide) (by rw [show (44 : UInt32).toNat = 44 from rfl]; omega)))
      have hAddrNat : (lctxAddr id).toNat = 0x39000000 + id.toNat * 16 := by
        unfold lctxAddr Kernel.lctxMaxEntries at *
        rw [UInt32.toNat_add, UInt32.toNat_shiftLeft, show (4 : UInt32).toNat % 32 = 4 by decide,
          Nat.shiftLeft_eq, show (0x39000000 : UInt32).toNat = 0x39000000 from rfl]; omega
      have h4Nat : (lctxAddr id + 4).toNat = (lctxAddr id).toNat + 4 := by
        rw [UInt32.toNat_add, show (4 : UInt32).toNat = 4 from rfl]; unfold Kernel.lctxMaxEntries at hidLt; omega
      have hsz3 : m3.sizeBytes = m.sizeBytes :=
        (ByteMem.store32_sizeBytes hm3).trans ((ByteMem.store32_sizeBytes hm2).trans ((ByteMem.store32_sizeBytes hm1).trans hszP))
      have hty3 : m3.read32 (lctxAddr id) = ty :=
        (read32_eq_of_read8_range (by unfold Kernel.lctxMaxEntries at hidLt; omega) fun a hlo _ => hDisjHdr a (Or.inr (by omega))).trans htyP
      have hval3 : m3.read32 (lctxAddr id + 4) = val :=
        (read32_eq_of_read8_range (by unfold Kernel.lctxMaxEntries at hidLt; omega) fun a hlo _ => hDisjHdr a (Or.inr (by omega))).trans hvalP
      have hDisj3 : ∀ a : UInt32, (a.toNat < 0x2C ∨ (0x38 ≤ a.toNat ∧ a.toNat < 0x39000000) ∨ 0x3A000000 ≤ a.toNat) →
          m3.read8 a = m.read8 a := fun a ha => (hDisjHdr a (by omega)).trans (hDisjNz a (by omega) hidNe)
      obtain ⟨hFindNone, A1, hKFC, hI1⟩ := hExtend id hidEq hg6P hidLt hGlobsP hsz3 hty3 hval3 hDisj3
      refine ⟨hsz3, fun a ha _ => (hDisj3 a (Or.inr (Or.inr (by omega)))).symm,
        hGlobsP 10 (by decide) (by decide), hGlobsP 41 (by decide) (by decide),
        fun _ => ⟨hidEq, hg6P, by have := A.lctx_sp_bound; unfold Kernel.lctxMaxEntries at this; omega, hFindNone, A1, hKFC, hI1⟩⟩
    · intro hIdZ
      have hid0 : id = 0 := by
        cases h : (id == 0) with
        | true => exact beq_iff_eq.mp h
        | false => simp [bne, h] at hIdZ
      subst hid0
      apply pwp_nil; apply pwp_localGet; apply pwp_nil
      intro _ r htk
      simp only [setAt, beq_self_eq_true, ↓reduceIte, takeResults, Option.some.injEq, List.cons.injEq, and_true] at htk
      subst htk
      have hgEq := hGlobsZ rfl
      refine ⟨hszP, fun a ha _ => (hDisjZ a (by omega) rfl).symm,
        by rw [hgEq], by rw [hgEq], fun h => absurd rfl h⟩

end Proofs.VerifyProfile
