import Proofs.ExprCore.Seg12SetLp
import Proofs.ArenaAlloc.ExprAllocCompute

/-!
  `Proofs.ExprSeg12` — **E1 Closure (Part 2): 3-Segment `$expr_alloc_node` Phase 3
  (`Seg 0 / Seg 1 / Seg 2` + Segment Jumps) on `allKernelEnv` & `verifyKernelEnv`**.
-/

namespace Proofs.ExprSeg12

open Wasm Kernel Spec Wasm.Hoare Wasm.VCG
open Proofs.ExprCore Proofs.ArenaAlloc Proofs.VerticalCore
open Generated.All GeneratedVerify

private theorem expr_off_comm_seg12 (id off : UInt32) :
    (id <<< (5 &&& 31 : UInt32)) + ((0x06800000 : UInt32) + off) = Proofs.ExprCore.exprAddr id + off := by
  rw [UInt32.add_comm, exprField_addr_eq id off]

/-- Helper: write 8 words + call `$expr_set_has_lp` for any resolved 3-segment `dst` (`ExprIdValid3 dst`). -/
private theorem expr_alloc_write_tail_seg12 (env : ModuleEnv)
    (henv50 : env 50 = some Generated.All.spec_50)
    (tag a b c d h lbr' fmax' hasLp' dst : UInt32)
    (g : Nat → UInt32) (m0 : ByteMem) (l1 : Nat → UInt32)
    (hl1 : l1 0 = tag ∧ l1 1 = a ∧ l1 2 = b ∧ l1 3 = c ∧ l1 4 = d ∧
           l1 5 = h ∧ l1 6 = lbr' ∧ l1 8 = dst ∧ l1 16 = fmax' ∧ l1 17 = hasLp')
    (hdst : ExprIdValid3 dst) (hmem : Kernel.memSizeBytes ≤ m0.sizeBytes) :
    WasmTriple env
      (fun st => st = ⟨l1, g, m0, []⟩)
      [.localGet 8, .i32Const 1, .i32Add, .globalSet 3,
       .localGet 8, .i32Const 5, .i32Shl, .localSet 9,
       .localGet 9, .localGet 0, .i32Store 2 0x06800000,
       .localGet 9, .localGet 1, .i32Store 2 0x06800004,
       .localGet 9, .localGet 2, .i32Store 2 0x06800008,
       .localGet 9, .localGet 3, .i32Store 2 0x0680000C,
       .localGet 9, .localGet 4, .i32Store 2 0x06800010,
       .localGet 9, .localGet 5, .i32Store 2 0x06800014,
       .localGet 9, .localGet 6, .i32Store 2 0x06800018,
       .localGet 9, .localGet 16, .i32Store 2 0x0680001C,
       .localGet 8, .localGet 17, .call fid_expr_set_has_lp,
       .localGet 8]
      (FuncPost (fun st' =>
        ExprIdValid3 dst ∧ st'.stack = [dst] ∧ st'.globals = setAt g 3 (dst + 1) ∧
        st'.mem.read32 (Proofs.ExprCore.exprAddr dst) = tag ∧
        st'.mem.read32 (Proofs.ExprCore.exprAddr dst + 4) = a ∧
        st'.mem.read32 (Proofs.ExprCore.exprAddr dst + 8) = b ∧
        st'.mem.read32 (Proofs.ExprCore.exprAddr dst + 12) = c ∧
        st'.mem.read32 (Proofs.ExprCore.exprAddr dst + 16) = d ∧
        st'.mem.read32 (Proofs.ExprCore.exprAddr dst + 24) = lbr' ∧
        st'.mem.read32 (Proofs.ExprCore.exprAddr dst + 28) = fmax' ∧
        exprHasLpBit st'.mem dst = (hasLp' != 0))) := by
  have hlt := hdst.lt_seg2Limit
  have hsh := exprShift5_mask_toNat_seg12 dst hlt
  have hbd : ∀ off : UInt32, off.toNat ≤ 0x0680001C →
      (dst <<< (5 &&& 31)).toNat + off.toNat < 2 ^ 32 ∧
      (dst <<< (5 &&& 31)).toNat + off.toNat + 4 ≤ m0.sizeBytes := by
    intro off hoff; rw [hsh]; unfold exprSeg2Limit Kernel.memSizeBytes at *; omega
  rintro _ rfl; unfold FuncPost
  apply wp_localGet; wasm_norm; rw [hl1.2.2.2.2.2.2.2.1]; apply wp_i32Const; apply wp_i32Add; apply wp_globalSet
  apply wp_localGet; wasm_norm; rw [hl1.2.2.2.2.2.2.2.1]; apply wp_i32Const; apply wp_i32Shl; apply wp_localSet
  apply wp_localGet; wasm_norm; apply wp_localGet; wasm_norm
  apply wp_i32Store_add (hbd 0x06800000 (by decide)).1 (hbd 0x06800000 (by decide)).2; intro m1 hm1; have hs1 := ByteMem.store32_sizeBytes hm1
  apply wp_localGet; wasm_norm; apply wp_localGet; wasm_norm
  apply wp_i32Store_add (hbd 0x06800004 (by decide)).1 (by rw [hs1]; exact (hbd 0x06800004 (by decide)).2); intro m2 hm2; have hs2 := ByteMem.store32_sizeBytes hm2
  apply wp_localGet; wasm_norm; apply wp_localGet; wasm_norm
  apply wp_i32Store_add (hbd 0x06800008 (by decide)).1 (by rw [hs2, hs1]; exact (hbd 0x06800008 (by decide)).2); intro m3 hm3; have hs3 := ByteMem.store32_sizeBytes hm3
  apply wp_localGet; wasm_norm; apply wp_localGet; wasm_norm
  apply wp_i32Store_add (hbd 0x0680000C (by decide)).1 (by rw [hs3, hs2, hs1]; exact (hbd 0x0680000C (by decide)).2); intro m4 hm4; have hs4 := ByteMem.store32_sizeBytes hm4
  apply wp_localGet; wasm_norm; apply wp_localGet; wasm_norm
  apply wp_i32Store_add (hbd 0x06800010 (by decide)).1 (by rw [hs4, hs3, hs2, hs1]; exact (hbd 0x06800010 (by decide)).2); intro m5 hm5; have hs5 := ByteMem.store32_sizeBytes hm5
  apply wp_localGet; wasm_norm; apply wp_localGet; wasm_norm
  apply wp_i32Store_add (hbd 0x06800014 (by decide)).1 (by rw [hs5, hs4, hs3, hs2, hs1]; exact (hbd 0x06800014 (by decide)).2); intro m6 hm6; have hs6 := ByteMem.store32_sizeBytes hm6
  apply wp_localGet; wasm_norm; apply wp_localGet; wasm_norm
  apply wp_i32Store_add (hbd 0x06800018 (by decide)).1 (by rw [hs6, hs5, hs4, hs3, hs2, hs1]; exact (hbd 0x06800018 (by decide)).2); intro m7 hm7; have hs7 := ByteMem.store32_sizeBytes hm7
  apply wp_localGet; wasm_norm; apply wp_localGet; wasm_norm
  apply wp_i32Store_add (hbd 0x0680001C (by decide)).1 (by rw [hs7, hs6, hs5, hs4, hs3, hs2, hs1]; exact (hbd 0x0680001C (by decide)).2); intro m8 hm8; have hs8 := ByteMem.store32_sizeBytes hm8
  apply wp_localGet; wasm_norm; apply wp_localGet; wasm_norm
  have hm8sz : Kernel.memSizeBytes ≤ m8.sizeBytes := by rw [hs8, hs7, hs6, hs5, hs4, hs3, hs2, hs1]; exact hmem
  wasm_call henv50 decode_spec_50 (expr_set_has_lp_seg12_triple env dst hasLp' (setAt g 3 (dst + 1)) m8 hlt hm8sz)
  · simp [hl1.2.2.2.2.2.2.2.1, hl1.2.2.2.2.2.2.2.2.2]
  · intro stF ⟨hstkF, hgF, hmodF, hlpSelf, _⟩
    refine ⟨[], by rw [hstkF]; rfl, ?_⟩
    apply wp_localGet; wasm_norm; apply wp_nil
    have hcomm : ∀ off : UInt32, (dst <<< (5 &&& 31)) + ((0x06800000 : UInt32) + off) = Proofs.ExprCore.exprAddr dst + off :=
      fun off => expr_off_comm_seg12 dst off
    have hdisjLp : ∀ off : UInt32, off.toNat ≤ 28 →
        stF.mem.read32 (Proofs.ExprCore.exprAddr dst + off) = m8.read32 (Proofs.ExprCore.exprAddr dst + off) := by
      intro off hoff
      have hlo := exprNode_disjoint_other_arenas hdst
      have hft := exprField_toNat_seg12 dst off hlt hoff
      have hsh3 : (dst >>> 3).toNat = dst.toNat / 8 := by
        rw [UInt32.toNat_shiftRight]; have h3 : (3 : UInt32).toNat % 32 = 3 := by decide
        rw [h3]; simp [Nat.shiftRight_eq_div_pow]
      have hlpRg : 0x62000000 + (dst >>> 3).toNat < 0x62800000 := by rw [hsh3]; unfold exprSeg2Limit at hlt; omega
      have hAg : memAgreeOn m8 stF.mem (Proofs.ExprCore.exprAddr dst + off).toNat ((Proofs.ExprCore.exprAddr dst + off).toNat + 4) :=
        memAgreeOn_of_modifies hmodF (fun x hx1 hx2 hW => by
          rw [hW] at hx1 hx2
          have ha := exprAddr_toNat_seg12 dst hlt; omega)
      exact (read32_eq_of_memAgreeOn hAg (Nat.le_refl _) (Nat.le_refl _) (by unfold exprSeg2Limit at hlt; omega)).symm
    have htoN : ∀ off : UInt32, off.toNat ≤ 28 → (Proofs.ExprCore.exprAddr dst + off).toNat = (Proofs.ExprCore.exprAddr dst).toNat + off.toNat := by
      intro off hoff; rw [exprField_toNat_seg12 dst off hlt hoff, exprAddr_toNat_seg12 dst hlt]
    have hnw : ∀ off : UInt32, off.toNat ≤ 28 → (Proofs.ExprCore.exprAddr dst + off).toNat + 4 ≤ 2 ^ 32 := by
      intro off hoff; rw [exprField_toNat_seg12 dst off hlt hoff]; unfold exprSeg2Limit at hlt; omega
    simp only [show ((0 : Nat) == 9) = false by decide, show ((1 : Nat) == 9) = false by decide,
               show ((2 : Nat) == 9) = false by decide, show ((3 : Nat) == 9) = false by decide,
               show ((4 : Nat) == 9) = false by decide, show ((5 : Nat) == 9) = false by decide,
               show ((6 : Nat) == 9) = false by decide, show ((16 : Nat) == 9) = false by decide,
               Bool.false_eq_true, ↓reduceIte,
               hl1.1, hl1.2.1, hl1.2.2.1, hl1.2.2.2.1, hl1.2.2.2.2.1,
               hl1.2.2.2.2.2.1, hl1.2.2.2.2.2.2.1, hl1.2.2.2.2.2.2.2.2.1] at hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8
    rw [show (dst <<< (5 &&& 31)) + (0x06800000 : UInt32) = Proofs.ExprCore.exprAddr dst by simpa using hcomm 0] at hm1
    rw [show (dst <<< (5 &&& 31)) + (0x06800004 : UInt32) = Proofs.ExprCore.exprAddr dst + 4 from hcomm 4] at hm2
    rw [show (dst <<< (5 &&& 31)) + (0x06800008 : UInt32) = Proofs.ExprCore.exprAddr dst + 8 from hcomm 8] at hm3
    rw [show (dst <<< (5 &&& 31)) + (0x0680000C : UInt32) = Proofs.ExprCore.exprAddr dst + 12 from hcomm 12] at hm4
    rw [show (dst <<< (5 &&& 31)) + (0x06800010 : UInt32) = Proofs.ExprCore.exprAddr dst + 16 from hcomm 16] at hm5
    rw [show (dst <<< (5 &&& 31)) + (0x06800014 : UInt32) = Proofs.ExprCore.exprAddr dst + 20 from hcomm 20] at hm6
    rw [show (dst <<< (5 &&& 31)) + (0x06800018 : UInt32) = Proofs.ExprCore.exprAddr dst + 24 from hcomm 24] at hm7
    rw [show (dst <<< (5 &&& 31)) + (0x0680001C : UInt32) = Proofs.ExprCore.exprAddr dst + 28 from hcomm 28] at hm8
    have hdisj : ∀ o1 o2 : UInt32, o1.toNat ≤ 28 → o2.toNat ≤ 28 → o1.toNat + 4 ≤ o2.toNat →
        (Proofs.ExprCore.exprAddr dst + o2).toNat + 4 ≤ (Proofs.ExprCore.exprAddr dst + o1).toNat ∨
        (Proofs.ExprCore.exprAddr dst + o1).toNat + 4 ≤ (Proofs.ExprCore.exprAddr dst + o2).toNat :=
      fun o1 o2 ho1 ho2 hle => Or.inr (by rw [htoN o1 ho1, htoN o2 ho2]; omega)
    refine ⟨Or.inl rfl, hdst, by simp [hl1.2.2.2.2.2.2.2.1], hgF, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hlpSelf⟩
    · rw [show Proofs.ExprCore.exprAddr dst = Proofs.ExprCore.exprAddr dst + 0 by simp, hdisjLp 0 (by decide)]
      rw [ByteMem.read32_store32_disjoint hm8 (hnw 28 (by decide)) (hnw 0 (by decide)) (hdisj 0 28 (by decide) (by decide) (by decide)),
          ByteMem.read32_store32_disjoint hm7 (hnw 24 (by decide)) (hnw 0 (by decide)) (hdisj 0 24 (by decide) (by decide) (by decide)),
          ByteMem.read32_store32_disjoint hm6 (hnw 20 (by decide)) (hnw 0 (by decide)) (hdisj 0 20 (by decide) (by decide) (by decide)),
          ByteMem.read32_store32_disjoint hm5 (hnw 16 (by decide)) (hnw 0 (by decide)) (hdisj 0 16 (by decide) (by decide) (by decide)),
          ByteMem.read32_store32_disjoint hm4 (hnw 12 (by decide)) (hnw 0 (by decide)) (hdisj 0 12 (by decide) (by decide) (by decide)),
          ByteMem.read32_store32_disjoint hm3 (hnw 8 (by decide)) (hnw 0 (by decide)) (hdisj 0 8 (by decide) (by decide) (by decide)),
          ByteMem.read32_store32_disjoint hm2 (hnw 4 (by decide)) (hnw 0 (by decide)) (hdisj 0 4 (by decide) (by decide) (by decide))]
      simp only [UInt32.add_zero]
      exact ByteMem.read32_store32_same hm1 (by simpa using hnw 0 (by decide))
    · rw [hdisjLp 4 (by decide),
          ByteMem.read32_store32_disjoint hm8 (hnw 28 (by decide)) (hnw 4 (by decide)) (hdisj 4 28 (by decide) (by decide) (by decide)),
          ByteMem.read32_store32_disjoint hm7 (hnw 24 (by decide)) (hnw 4 (by decide)) (hdisj 4 24 (by decide) (by decide) (by decide)),
          ByteMem.read32_store32_disjoint hm6 (hnw 20 (by decide)) (hnw 4 (by decide)) (hdisj 4 20 (by decide) (by decide) (by decide)),
          ByteMem.read32_store32_disjoint hm5 (hnw 16 (by decide)) (hnw 4 (by decide)) (hdisj 4 16 (by decide) (by decide) (by decide)),
          ByteMem.read32_store32_disjoint hm4 (hnw 12 (by decide)) (hnw 4 (by decide)) (hdisj 4 12 (by decide) (by decide) (by decide)),
          ByteMem.read32_store32_disjoint hm3 (hnw 8 (by decide)) (hnw 4 (by decide)) (hdisj 4 8 (by decide) (by decide) (by decide)),
          ByteMem.read32_store32_same hm2 (hnw 4 (by decide))]
    · rw [hdisjLp 8 (by decide),
          ByteMem.read32_store32_disjoint hm8 (hnw 28 (by decide)) (hnw 8 (by decide)) (hdisj 8 28 (by decide) (by decide) (by decide)),
          ByteMem.read32_store32_disjoint hm7 (hnw 24 (by decide)) (hnw 8 (by decide)) (hdisj 8 24 (by decide) (by decide) (by decide)),
          ByteMem.read32_store32_disjoint hm6 (hnw 20 (by decide)) (hnw 8 (by decide)) (hdisj 8 20 (by decide) (by decide) (by decide)),
          ByteMem.read32_store32_disjoint hm5 (hnw 16 (by decide)) (hnw 8 (by decide)) (hdisj 8 16 (by decide) (by decide) (by decide)),
          ByteMem.read32_store32_disjoint hm4 (hnw 12 (by decide)) (hnw 8 (by decide)) (hdisj 8 12 (by decide) (by decide) (by decide)),
          ByteMem.read32_store32_same hm3 (hnw 8 (by decide))]
    · rw [hdisjLp 12 (by decide),
          ByteMem.read32_store32_disjoint hm8 (hnw 28 (by decide)) (hnw 12 (by decide)) (hdisj 12 28 (by decide) (by decide) (by decide)),
          ByteMem.read32_store32_disjoint hm7 (hnw 24 (by decide)) (hnw 12 (by decide)) (hdisj 12 24 (by decide) (by decide) (by decide)),
          ByteMem.read32_store32_disjoint hm6 (hnw 20 (by decide)) (hnw 12 (by decide)) (hdisj 12 20 (by decide) (by decide) (by decide)),
          ByteMem.read32_store32_disjoint hm5 (hnw 16 (by decide)) (hnw 12 (by decide)) (hdisj 12 16 (by decide) (by decide) (by decide)),
          ByteMem.read32_store32_same hm4 (hnw 12 (by decide))]
    · rw [hdisjLp 16 (by decide),
          ByteMem.read32_store32_disjoint hm8 (hnw 28 (by decide)) (hnw 16 (by decide)) (hdisj 16 28 (by decide) (by decide) (by decide)),
          ByteMem.read32_store32_disjoint hm7 (hnw 24 (by decide)) (hnw 16 (by decide)) (hdisj 16 24 (by decide) (by decide) (by decide)),
          ByteMem.read32_store32_disjoint hm6 (hnw 20 (by decide)) (hnw 16 (by decide)) (hdisj 16 20 (by decide) (by decide) (by decide)),
          ByteMem.read32_store32_same hm5 (hnw 16 (by decide))]
    · rw [hdisjLp 24 (by decide),
          ByteMem.read32_store32_disjoint hm8 (hnw 28 (by decide)) (hnw 24 (by decide)) (hdisj 24 28 (by decide) (by decide) (by decide)),
          ByteMem.read32_store32_same hm7 (hnw 24 (by decide))]
    · rw [hdisjLp 28 (by decide), ByteMem.read32_store32_same hm8 (hnw 28 (by decide))]

/-- **3-Segment `$expr_alloc_node` Phase 3 (`exprAllocWriteInstrs`) Soundness**:
    Covers ALL 3 segments (Seg 0, Seg 1, Seg 2) PLUS the two segment-boundary jumps
    (`0x015FFFF0 → 0x02140000` and `0x026BFFF0 → 0x02E00000`) on ANY `env` with `env 50 = some spec_50`
    (instantiated below for BOTH `allKernelEnv` AND `verifyKernelEnv`)! -/
theorem expr_alloc_write_seg12_triple (env : ModuleEnv)
    (henv50 : env 50 = some Generated.All.spec_50)
    (tag a b c d h lbr' fmax' hasLp' dst : UInt32)
    (g : Nat → UInt32) (m : ByteMem) (l0 : Nat → UInt32)
    (hl0 : l0 0 = tag ∧ l0 1 = a ∧ l0 2 = b ∧ l0 3 = c ∧ l0 4 = d ∧
           l0 5 = h ∧ l0 6 = lbr' ∧ l0 16 = fmax' ∧ l0 17 = hasLp')
    (halloc : ExprCntAllocable (g 3)) (hnext : exprSegNext (g 3) = some dst)
    (hmem : Kernel.memSizeBytes ≤ m.sizeBytes) :
    WasmTriple env
      (fun st => st = ⟨l0, g, m, []⟩)
      exprAllocWriteInstrs
      (FuncPost (fun st' =>
        ExprIdValid3 dst ∧
        st'.stack = [dst] ∧ st'.globals = setAt g 3 (dst + 1) ∧
        st'.mem.read32 (Proofs.ExprCore.exprAddr dst) = tag ∧
        st'.mem.read32 (Proofs.ExprCore.exprAddr dst + 4) = a ∧
        st'.mem.read32 (Proofs.ExprCore.exprAddr dst + 8) = b ∧
        st'.mem.read32 (Proofs.ExprCore.exprAddr dst + 12) = c ∧
        st'.mem.read32 (Proofs.ExprCore.exprAddr dst + 16) = d ∧
        st'.mem.read32 (Proofs.ExprCore.exprAddr dst + 24) = lbr' ∧
        st'.mem.read32 (Proofs.ExprCore.exprAddr dst + 28) = fmax' ∧
        exprHasLpBit st'.mem dst = (hasLp' != 0))) := by
  have hdst := exprSegNext_valid halloc hnext
  have h20 : (20 : UInt32).toNat + 4 ≤ m.sizeBytes := by
    have : (20 : UInt32).toNat = 20 := rfl; unfold Kernel.memSizeBytes at hmem; omega
  rintro _ rfl; unfold exprAllocWriteInstrs
  apply wp_i32Const; apply wp_i32Const; apply wp_i32Load0 h20
  apply wp_i32Const; apply wp_i32Add; apply wp_i32Store0 h20; intro m0 hm0
  have hsz0 : Kernel.memSizeBytes ≤ m0.sizeBytes := by rw [ByteMem.store32_sizeBytes hm0]; exact hmem
  apply wp_globalGet; wasm_norm; apply wp_localSet
  apply wp_localGet; wasm_norm; apply wp_i32Const; apply wp_i32Eq; wasm_norm
  apply wp_ifElse
  · intro h1
    simp only [Wasm.VCG.boolToU32_ne_zero] at h1
    have hdstEq : dst = 0x02140000 := by unfold exprSegNext at hnext; simp [h1] at hnext; exact hnext.symm
    apply wp_i32Const; apply wp_localSet; apply wp_nil; dsimp only
    exact expr_alloc_write_tail_seg12 env henv50 tag a b c d h lbr' fmax' hasLp' dst g m0 _
      ⟨by simp [setAt, hl0.1], by simp [setAt, hl0.2.1], by simp [setAt, hl0.2.2.1],
       by simp [setAt, hl0.2.2.2.1], by simp [setAt, hl0.2.2.2.2.1], by simp [setAt, hl0.2.2.2.2.2.1],
       by simp [setAt, hl0.2.2.2.2.2.2.1], by simp [setAt, hdstEq],
       by simp [setAt, hl0.2.2.2.2.2.2.2.1], by simp [setAt, hl0.2.2.2.2.2.2.2.2]⟩ hdst hsz0 _ rfl
  · intro h1
    have h1F : (g 3 == 0x015FFFF0) = false := by
      cases hb : (g 3 == 0x015FFFF0) with | false => rfl | true => simp [hb, boolToU32] at h1
    apply wp_localGet; wasm_norm; apply wp_i32Const; apply wp_i32Eq; wasm_norm
    apply wp_ifElse
    · intro h2
      simp only [Wasm.VCG.boolToU32_ne_zero] at h2
      have hdstEq : dst = 0x02E00000 := by unfold exprSegNext at hnext; simp [h1F, h2] at hnext; exact hnext.symm
      apply wp_i32Const; apply wp_localSet; apply wp_nil; dsimp only; apply wp_nil; dsimp only
      exact expr_alloc_write_tail_seg12 env henv50 tag a b c d h lbr' fmax' hasLp' dst g m0 _
        ⟨by simp [setAt, hl0.1], by simp [setAt, hl0.2.1], by simp [setAt, hl0.2.2.1],
         by simp [setAt, hl0.2.2.2.1], by simp [setAt, hl0.2.2.2.2.1], by simp [setAt, hl0.2.2.2.2.2.1],
         by simp [setAt, hl0.2.2.2.2.2.2.1], by simp [setAt, hdstEq],
         by simp [setAt, hl0.2.2.2.2.2.2.2.1], by simp [setAt, hl0.2.2.2.2.2.2.2.2]⟩ hdst hsz0 _ rfl
    · intro h2
      have h2F : (g 3 == 0x026BFFF0) = false := by
        cases hb : (g 3 == 0x026BFFF0) with | false => rfl | true => simp [hb, boolToU32] at h2
      have hlt3 : ¬((0x03CBFFF0 : UInt32) ≤ g 3) ∧ dst = g 3 := by
        unfold exprSegNext at hnext; simp [h1F, h2F] at hnext; exact ⟨UInt32.not_le.mpr hnext.1, hnext.2.symm⟩
      apply wp_localGet; wasm_norm; apply wp_i32Const; apply wp_i32GeU; wasm_norm
      apply wp_ifElse_false (by simp [Wasm.VCG.boolToU32_ne_zero, hlt3.1])
      apply wp_nil; dsimp only; apply wp_nil; dsimp only; apply wp_nil; dsimp only
      exact expr_alloc_write_tail_seg12 env henv50 tag a b c d h lbr' fmax' hasLp' dst g m0 _
        ⟨by simp [setAt, hl0.1], by simp [setAt, hl0.2.1], by simp [setAt, hl0.2.2.1],
         by simp [setAt, hl0.2.2.2.1], by simp [setAt, hl0.2.2.2.2.1], by simp [setAt, hl0.2.2.2.2.2.1],
         by simp [setAt, hl0.2.2.2.2.2.2.1], by simp [setAt, hlt3.2],
         by simp [setAt, hl0.2.2.2.2.2.2.2.1], by simp [setAt, hl0.2.2.2.2.2.2.2.2]⟩ hdst hsz0 _ rfl

set_option maxRecDepth 8192 in
/-- Instantiation of 3-segment `$expr_alloc_node` Phase 3 on `allKernelEnv`. -/
abbrev expr_alloc_write_seg12_all :=
  expr_alloc_write_seg12_triple allKernelEnv rfl

set_option maxRecDepth 8192 in
/-- Instantiation of 3-segment `$expr_alloc_node` Phase 3 on `verifyKernelEnv`. -/
abbrev expr_alloc_write_seg12_verify :=
  expr_alloc_write_seg12_triple verifyKernelEnv rfl

end Proofs.ExprSeg12
