import Proofs.ArenaAlloc.ExprAllocCompute

namespace Proofs.ArenaAlloc

open Wasm Kernel Spec Generated.Vertical Proofs.ByteSteps Proofs.VerticalCore Proofs.VerticalMid
open Wasm.Hoare Wasm.VCG Generated.All

set_option maxRecDepth 4096 in
/-- Phase 3 Hoare triple for `$expr_alloc_node`: writes 8-word node at `exprAddr (g 3)`,
    sets `expr_has_lp`, bumps `g 3`, and proves `Modifies (ExprNodeModRegion (g 3)) {3}`. -/
theorem expr_alloc_write_triple (tag a b c d h lbr' fmax' hasLp' : UInt32)
    (g : Nat → UInt32) (m : ByteMem) (l0 : Nat → UInt32)
    (hl0 : l0 0 = tag ∧ l0 1 = a ∧ l0 2 = b ∧ l0 3 = c ∧ l0 4 = d ∧
           l0 5 = h ∧ l0 6 = lbr' ∧ l0 16 = fmax' ∧ l0 17 = hasLp')
    (hidLt : (g 3).toNat < exprMaxEntries) (hmem : Kernel.memSizeBytes ≤ m.sizeBytes) :
    let id := g 3
    WasmTriple allKernelEnv
      (fun st => st = ⟨l0, g, m, []⟩)
      exprAllocWriteInstrs
      (FuncPost (fun st' =>
        st'.stack = [id] ∧ st'.globals = setAt g 3 (id + 1) ∧
        Modifies (ExprNodeModRegion id) (fun i => i = 3) ⟨l0, g, m, []⟩ st' ∧
        st'.mem.read32 (exprAddr id) = tag ∧
        st'.mem.read32 (exprAddr id + 4) = a ∧
        st'.mem.read32 (exprAddr id + 8) = b ∧
        st'.mem.read32 (exprAddr id + 12) = c ∧
        st'.mem.read32 (exprAddr id + 16) = d ∧
        st'.mem.read32 (exprAddr id + 24) = lbr' ∧
        st'.mem.read32 (exprAddr id + 28) = fmax' ∧
        exprHasLpBit st'.mem id = (hasLp' != 0) ∧
        (∀ e : UInt32, e.toNat < exprMaxEntries → e ≠ id → exprHasLpBit st'.mem e = exprHasLpBit m e))) := by
  intro id
  have hcall50 : allKernelEnv 50 = some spec_50 := rfl
  have hidLt' : id.toNat < exprMaxEntries := hidLt
  have hidSh := expr_shl5_toNat id hidLt'
  have hidAddr := exprAddr_toNat id hidLt'
  have hmem24 : 20 + 4 ≤ m.sizeBytes := by unfold Kernel.memSizeBytes at hmem; omega
  have hbd : ∀ off : UInt32, off.toNat ≤ 0x0680001C →
      (id <<< (5 &&& 31)).toNat + off.toNat < 2 ^ 32 ∧
      (id <<< (5 &&& 31)).toNat + off.toNat + 4 ≤ m.sizeBytes := by
    intro off hoff; rw [hidSh]; unfold exprMaxEntries Kernel.memSizeBytes at *; omega
  have hnw00 : (g 3 <<< (5 &&& 31)).toNat + (0x06800000 : UInt32).toNat < 2 ^ 32 := (hbd 0x06800000 (by decide)).1
  have hbd00 : (g 3 <<< (5 &&& 31)).toNat + (0x06800000 : UInt32).toNat + 4 ≤ m.sizeBytes := (hbd 0x06800000 (by decide)).2
  have hnw04 : (g 3 <<< (5 &&& 31)).toNat + (0x06800004 : UInt32).toNat < 2 ^ 32 := (hbd 0x06800004 (by decide)).1
  have hbd04 : (g 3 <<< (5 &&& 31)).toNat + (0x06800004 : UInt32).toNat + 4 ≤ m.sizeBytes := (hbd 0x06800004 (by decide)).2
  have hnw08 : (g 3 <<< (5 &&& 31)).toNat + (0x06800008 : UInt32).toNat < 2 ^ 32 := (hbd 0x06800008 (by decide)).1
  have hbd08 : (g 3 <<< (5 &&& 31)).toNat + (0x06800008 : UInt32).toNat + 4 ≤ m.sizeBytes := (hbd 0x06800008 (by decide)).2
  have hnw0C : (g 3 <<< (5 &&& 31)).toNat + (0x0680000C : UInt32).toNat < 2 ^ 32 := (hbd 0x0680000C (by decide)).1
  have hbd0C : (g 3 <<< (5 &&& 31)).toNat + (0x0680000C : UInt32).toNat + 4 ≤ m.sizeBytes := (hbd 0x0680000C (by decide)).2
  have hnw10 : (g 3 <<< (5 &&& 31)).toNat + (0x06800010 : UInt32).toNat < 2 ^ 32 := (hbd 0x06800010 (by decide)).1
  have hbd10 : (g 3 <<< (5 &&& 31)).toNat + (0x06800010 : UInt32).toNat + 4 ≤ m.sizeBytes := (hbd 0x06800010 (by decide)).2
  have hnw14 : (g 3 <<< (5 &&& 31)).toNat + (0x06800014 : UInt32).toNat < 2 ^ 32 := (hbd 0x06800014 (by decide)).1
  have hbd14 : (g 3 <<< (5 &&& 31)).toNat + (0x06800014 : UInt32).toNat + 4 ≤ m.sizeBytes := (hbd 0x06800014 (by decide)).2
  have hnw18 : (g 3 <<< (5 &&& 31)).toNat + (0x06800018 : UInt32).toNat < 2 ^ 32 := (hbd 0x06800018 (by decide)).1
  have hbd18 : (g 3 <<< (5 &&& 31)).toNat + (0x06800018 : UInt32).toNat + 4 ≤ m.sizeBytes := (hbd 0x06800018 (by decide)).2
  have hnw1C : (g 3 <<< (5 &&& 31)).toNat + (0x0680001C : UInt32).toNat < 2 ^ 32 := (hbd 0x0680001C (by decide)).1
  have hbd1C : (g 3 <<< (5 &&& 31)).toNat + (0x0680001C : UInt32).toNat + 4 ≤ m.sizeBytes := (hbd 0x0680001C (by decide)).2
  have hneSeg : (id == 0x015FFFF0) = false := by
    apply beq_false_of_ne; intro h0
    have h1 := congrArg UInt32.toNat h0
    have h2 : (0x015FFFF0 : UInt32).toNat = 0x015FFFF0 := by decide
    unfold exprMaxEntries at hidLt'; omega
  have hneSeg1 : (id == 0x026BFFF0) = false := by
    apply beq_false_of_ne; intro h0
    have h1 := congrArg UInt32.toNat h0
    have h2 : (0x026BFFF0 : UInt32).toNat = 0x026BFFF0 := by decide
    unfold exprMaxEntries at hidLt'; omega
  have hltOom : decide ((0x03CBFFF0 : UInt32) ≤ id) = false := by
    apply decide_eq_false; rw [UInt32.le_iff_toNat_le]
    have h2 : (0x03CBFFF0 : UInt32).toNat = 0x03CBFFF0 := by decide
    unfold exprMaxEntries at hidLt'; omega
  rintro _ rfl; unfold exprAllocWriteInstrs FuncPost
  have h20 : (20 : UInt32).toNat + 4 ≤ m.sizeBytes := by
    have : (20 : UInt32).toNat = 20 := rfl; omega
  apply wp_i32Const; apply wp_i32Const; apply wp_i32Load0 h20
  apply wp_i32Const; apply wp_i32Add
  apply wp_i32Store0 h20; intro m0 hm0; have hsz0 := ByteMem.store32_sizeBytes hm0
  apply wp_globalGet; wasm_norm; apply wp_localSet
  apply wp_localGet; wasm_norm; apply wp_i32Const; apply wp_i32Eq; wasm_norm
  apply wp_ifElse
  · intro hEq; simp only [Wasm.VCG.boolToU32_ne_zero] at hEq; rw [hneSeg] at hEq; cases hEq
  · intro _
    apply wp_localGet; wasm_norm; apply wp_i32Const; apply wp_i32Eq; wasm_norm
    apply wp_ifElse_false (by simp only [Wasm.VCG.boolToU32_ne_zero]; rw [hneSeg1])
    apply wp_localGet; wasm_norm; apply wp_i32Const; apply wp_i32GeU; wasm_norm
    apply wp_ifElse
    · intro hGe; simp only [Wasm.VCG.boolToU32_ne_zero] at hGe; rw [hltOom] at hGe; cases hGe
    · intro _
      apply wp_nil; dsimp only
      apply wp_nil; dsimp only
      apply wp_nil; dsimp only
      apply wp_localGet; wasm_norm; apply wp_i32Const; apply wp_i32Add; apply wp_globalSet
      apply wp_localGet; wasm_norm; apply wp_i32Const; apply wp_i32Shl; apply wp_localSet
      apply wp_localGet; wasm_norm; apply wp_localGet; wasm_norm
      apply wp_i32Store_add hnw00 (by rw [hsz0]; exact hbd00); intro m1 hm1; have hsz1 := ByteMem.store32_sizeBytes hm1
      apply wp_localGet; wasm_norm; apply wp_localGet; wasm_norm
      apply wp_i32Store_add hnw04 (by rw [hsz1, hsz0]; exact hbd04); intro m2 hm2; have hsz2 := ByteMem.store32_sizeBytes hm2
      apply wp_localGet; wasm_norm; apply wp_localGet; wasm_norm
      apply wp_i32Store_add hnw08 (by rw [hsz2, hsz1, hsz0]; exact hbd08); intro m3 hm3; have hsz3 := ByteMem.store32_sizeBytes hm3
      apply wp_localGet; wasm_norm; apply wp_localGet; wasm_norm
      apply wp_i32Store_add hnw0C (by rw [hsz3, hsz2, hsz1, hsz0]; exact hbd0C); intro m4 hm4; have hsz4 := ByteMem.store32_sizeBytes hm4
      apply wp_localGet; wasm_norm; apply wp_localGet; wasm_norm
      apply wp_i32Store_add hnw10 (by rw [hsz4, hsz3, hsz2, hsz1, hsz0]; exact hbd10); intro m5 hm5; have hsz5 := ByteMem.store32_sizeBytes hm5
      apply wp_localGet; wasm_norm; apply wp_localGet; wasm_norm
      apply wp_i32Store_add hnw14 (by rw [hsz5, hsz4, hsz3, hsz2, hsz1, hsz0]; exact hbd14); intro m6 hm6; have hsz6 := ByteMem.store32_sizeBytes hm6
      apply wp_localGet; wasm_norm; apply wp_localGet; wasm_norm
      apply wp_i32Store_add hnw18 (by rw [hsz6, hsz5, hsz4, hsz3, hsz2, hsz1, hsz0]; exact hbd18); intro m7 hm7; have hsz7 := ByteMem.store32_sizeBytes hm7
      apply wp_localGet; wasm_norm; apply wp_localGet; wasm_norm
      apply wp_i32Store_add hnw1C (by rw [hsz7, hsz6, hsz5, hsz4, hsz3, hsz2, hsz1, hsz0]; exact hbd1C); intro m8 hm8; have hsz8 := ByteMem.store32_sizeBytes hm8
      apply wp_localGet; wasm_norm; apply wp_localGet; wasm_norm
      have hm8sz : Kernel.memSizeBytes ≤ m8.sizeBytes := by
        rw [hsz8, hsz7, hsz6, hsz5, hsz4, hsz3, hsz2, hsz1, hsz0]; exact hmem
      have hloc17 : setAt (setAt l0 8 id) 9 (id <<< (5 &&& 31)) 17 = hasLp' := by
        simp [setAt, hl0.2.2.2.2.2.2.2.2]
      wasm_call hcall50 decode_spec_50 (expr_set_has_lp_triple allKernelEnv id hasLp' (setAt g 3 (id + 1)) m8 hidLt hm8sz)
      · simp [setAt, hl0.2.2.2.2.2.2.2.2, id]
      · intro stF ⟨hstkF, hgF, hmodF, hlpSelf, hlpOther⟩
        refine ⟨[], by rw [hstkF]; rfl, ?_⟩
        wasm_vcg
        have heq0 : (id <<< (5 &&& 31)) + 0x06800000 = exprAddr id := by simpa using expr_off_comm id 0 hidLt' (by decide)
        have heq4 : (id <<< (5 &&& 31)) + 0x06800004 = exprAddr id + 4 := expr_off_comm id 4 hidLt' (by decide)
        have heq8 : (id <<< (5 &&& 31)) + 0x06800008 = exprAddr id + 8 := expr_off_comm id 8 hidLt' (by decide)
        have heq12 : (id <<< (5 &&& 31)) + 0x0680000C = exprAddr id + 12 := expr_off_comm id 12 hidLt' (by decide)
        have heq16 : (id <<< (5 &&& 31)) + 0x06800010 = exprAddr id + 16 := expr_off_comm id 16 hidLt' (by decide)
        have heq20 : (id <<< (5 &&& 31)) + 0x06800014 = exprAddr id + 20 := expr_off_comm id 20 hidLt' (by decide)
        have heq24 : (id <<< (5 &&& 31)) + 0x06800018 = exprAddr id + 24 := expr_off_comm id 24 hidLt' (by decide)
        have heq28 : (id <<< (5 &&& 31)) + 0x0680001C = exprAddr id + 28 := expr_off_comm id 28 hidLt' (by decide)
        simp only [show ((0 : Nat) == 9) = false by decide, show ((0 : Nat) == 8) = false by decide,
                   show ((1 : Nat) == 9) = false by decide, show ((1 : Nat) == 8) = false by decide,
                   show ((2 : Nat) == 9) = false by decide, show ((2 : Nat) == 8) = false by decide,
                   show ((3 : Nat) == 9) = false by decide, show ((3 : Nat) == 8) = false by decide,
                   show ((4 : Nat) == 9) = false by decide, show ((4 : Nat) == 8) = false by decide,
                   show ((5 : Nat) == 9) = false by decide, show ((5 : Nat) == 8) = false by decide,
                   show ((6 : Nat) == 9) = false by decide, show ((6 : Nat) == 8) = false by decide,
                   show ((16 : Nat) == 9) = false by decide, show ((16 : Nat) == 8) = false by decide,
                   Bool.false_eq_true, ↓reduceIte,
                   hl0.1, hl0.2.1, hl0.2.2.1, hl0.2.2.2.1, hl0.2.2.2.2.1,
                   hl0.2.2.2.2.2.1, hl0.2.2.2.2.2.2.1, hl0.2.2.2.2.2.2.2.1] at hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8
        rw [heq0] at hm1; rw [heq4] at hm2; rw [heq8] at hm3; rw [heq12] at hm4
        rw [heq16] at hm5; rw [heq20] at hm6; rw [heq24] at hm7; rw [heq28] at hm8
        have htoN : ∀ off : UInt32, off.toNat ≤ 28 → (exprAddr id + off).toNat = (exprAddr id).toNat + off.toNat := by
          intro off hoff; rw [UInt32.toNat_add, hidAddr]; unfold exprMaxEntries at hidLt'; omega
        have hnwId : ∀ off : UInt32, off.toNat ≤ 28 → (exprAddr id + off).toNat + 4 ≤ 2 ^ 32 := by
          intro off hoff; rw [htoN off hoff]; unfold exprMaxEntries at hidLt'; omega
        have hW_stat : ∀ k, k < 4 → ExprNodeModRegion id ((20 : UInt32).toNat + k) := by
          intro k hk; have : (20 : UInt32).toNat = 20 := rfl; exact Or.inl ⟨by omega, by omega⟩
        have hW_node : ∀ (off : UInt32), off.toNat ≤ 28 →
            ∀ k, k < 4 → ExprNodeModRegion id ((exprAddr id + off).toNat + k) := by
          intro off hoff k hk
          rw [htoN off hoff]
          exact Or.inr (Or.inl ⟨by omega, by omega⟩)
        have hmod0 : Modifies (ExprNodeModRegion id) (fun i => i = 3) ⟨l0, g, m, []⟩ ⟨l0, g, m0, []⟩ :=
          Modifies.store32 hm0 (by decide) hW_stat
        have hmodG : Modifies (ExprNodeModRegion id) (fun i => i = 3) ⟨l0, g, m0, []⟩ ⟨l0, setAt g 3 (id + 1), m0, []⟩ :=
          Modifies.globalSet rfl
        have hmod1 : Modifies (ExprNodeModRegion id) (fun i => i = 3) ⟨l0, setAt g 3 (id + 1), m0, []⟩ ⟨l0, setAt g 3 (id + 1), m1, []⟩ :=
          Modifies.store32 hm1 (by unfold exprMaxEntries at hidLt'; omega) (fun k hk => Or.inr (Or.inl ⟨by omega, by omega⟩))
        have hmod2 : Modifies (ExprNodeModRegion id) (fun i => i = 3) ⟨l0, setAt g 3 (id + 1), m1, []⟩ ⟨l0, setAt g 3 (id + 1), m2, []⟩ :=
          Modifies.store32 hm2 (hnwId 4 (by decide)) (hW_node 4 (by decide))
        have hmod3 : Modifies (ExprNodeModRegion id) (fun i => i = 3) ⟨l0, setAt g 3 (id + 1), m2, []⟩ ⟨l0, setAt g 3 (id + 1), m3, []⟩ :=
          Modifies.store32 hm3 (hnwId 8 (by decide)) (hW_node 8 (by decide))
        have hmod4 : Modifies (ExprNodeModRegion id) (fun i => i = 3) ⟨l0, setAt g 3 (id + 1), m3, []⟩ ⟨l0, setAt g 3 (id + 1), m4, []⟩ :=
          Modifies.store32 hm4 (hnwId 12 (by decide)) (hW_node 12 (by decide))
        have hmod5 : Modifies (ExprNodeModRegion id) (fun i => i = 3) ⟨l0, setAt g 3 (id + 1), m4, []⟩ ⟨l0, setAt g 3 (id + 1), m5, []⟩ :=
          Modifies.store32 hm5 (hnwId 16 (by decide)) (hW_node 16 (by decide))
        have hmod6 : Modifies (ExprNodeModRegion id) (fun i => i = 3) ⟨l0, setAt g 3 (id + 1), m5, []⟩ ⟨l0, setAt g 3 (id + 1), m6, []⟩ :=
          Modifies.store32 hm6 (hnwId 20 (by decide)) (hW_node 20 (by decide))
        have hmod7 : Modifies (ExprNodeModRegion id) (fun i => i = 3) ⟨l0, setAt g 3 (id + 1), m6, []⟩ ⟨l0, setAt g 3 (id + 1), m7, []⟩ :=
          Modifies.store32 hm7 (hnwId 24 (by decide)) (hW_node 24 (by decide))
        have hmod8 : Modifies (ExprNodeModRegion id) (fun i => i = 3) ⟨l0, setAt g 3 (id + 1), m7, []⟩ ⟨l0, setAt g 3 (id + 1), m8, []⟩ :=
          Modifies.store32 hm8 (hnwId 28 (by decide)) (hW_node 28 (by decide))
        have hmod9 : Modifies (ExprNodeModRegion id) (fun i => i = 3) ⟨l0, setAt g 3 (id + 1), m8, []⟩ ⟨setAt (setAt l0 8 id) 9 (id <<< (5 &&& 31)), stF.globals, stF.mem, [id]⟩ :=
          ⟨hmodF.1, fun x hx => hmodF.2.1 x (fun heq => hx (Or.inr (Or.inr (Or.inr (Or.inr heq))))),
           fun i hi => by rw [hgF]⟩
        have hmodAll : Modifies (ExprNodeModRegion id) (fun i => i = 3) ⟨l0, g, m, []⟩ ⟨setAt (setAt l0 8 id) 9 (id <<< (5 &&& 31)), stF.globals, stF.mem, [id]⟩ :=
          Modifies.trans hmod0 (Modifies.trans hmodG (Modifies.trans hmod1 (Modifies.trans hmod2
            (Modifies.trans hmod3 (Modifies.trans hmod4 (Modifies.trans hmod5 (Modifies.trans hmod6
              (Modifies.trans hmod7 (Modifies.trans hmod8 hmod9)))))))))
        have hF_m8 : memAgreeOn m8 stF.mem (exprAddr id).toNat ((exprAddr id).toNat + 32) := by
          intro x hx1 hx2
          have hne : x.toNat ≠ 0x62000000 + (id >>> 3).toNat := by
            unfold exprMaxEntries at hidLt'; omega
          exact (hmodF.2.1 x hne).symm
        have hrNode : ∀ off : UInt32, off.toNat ≤ 28 →
            stF.mem.read32 (exprAddr id + off) = m8.read32 (exprAddr id + off) := by
          intro off hoff
          have hsum : (exprAddr id + off).toNat = (exprAddr id).toNat + off.toNat := by
            rw [UInt32.toNat_add, hidAddr]; unfold exprMaxEntries at hidLt'; omega
          exact (read32_eq_of_memAgreeOn hF_m8 (by omega) (by omega) (by unfold exprMaxEntries at hidLt'; omega)).symm
        have hdisjOff : ∀ o1 o2 : UInt32, o1.toNat ≤ 28 → o2.toNat ≤ 28 → (o1.toNat + 4 ≤ o2.toNat ∨ o2.toNat + 4 ≤ o1.toNat) →
            (exprAddr id + o1).toNat + 4 ≤ (exprAddr id + o2).toNat ∨ (exprAddr id + o2).toNat + 4 ≤ (exprAddr id + o1).toNat := by
          intro o1 o2 h1 h2 ho; rw [htoN o1 h1, htoN o2 h2]; omega
        have hlpM8 : ∀ e : UInt32, e.toNat < exprMaxEntries → exprHasLpBit m8 e = exprHasLpBit m e := by
          intro e he
          unfold exprHasLpBit
          have hshE : (e >>> 3).toNat = e.toNat / 8 := by
            rw [UInt32.toNat_shiftRight]; have : (3 : UInt32).toNat % 32 = 3 := by decide
            rw [this, Nat.shiftRight_eq_div_pow]
          have haE : ((0x62000000 : UInt32) + (e >>> 3)).toNat = 0x62000000 + e.toNat / 8 := by
            rw [UInt32.toNat_add, hshE]; have : (0x62000000 : UInt32).toNat = 0x62000000 := by decide
            rw [this]; unfold exprMaxEntries at he; omega
          have hdisjLp : ∀ addr : UInt32, addr.toNat + 4 ≤ 0x62000000 →
              ∀ (mA mB : ByteMem) (val : UInt32), mA.store32 addr val = some mB → mB.read8 ((0x62000000 : UInt32) + (e >>> 3)) = mA.read8 ((0x62000000 : UInt32) + (e >>> 3)) :=
            fun addr haddr mA mB val hs => ByteMem.read8_store32_disjoint hs (by omega) (by omega)
          rw [hdisjLp _ (by rw [htoN 28 (by decide)]; simp only [UInt32.toNat_ofNat]; unfold exprMaxEntries at hidLt'; omega) _ _ _ hm8,
              hdisjLp _ (by rw [htoN 24 (by decide)]; simp only [UInt32.toNat_ofNat]; unfold exprMaxEntries at hidLt'; omega) _ _ _ hm7,
              hdisjLp _ (by rw [htoN 20 (by decide)]; simp only [UInt32.toNat_ofNat]; unfold exprMaxEntries at hidLt'; omega) _ _ _ hm6,
              hdisjLp _ (by rw [htoN 16 (by decide)]; simp only [UInt32.toNat_ofNat]; unfold exprMaxEntries at hidLt'; omega) _ _ _ hm5,
              hdisjLp _ (by rw [htoN 12 (by decide)]; simp only [UInt32.toNat_ofNat]; unfold exprMaxEntries at hidLt'; omega) _ _ _ hm4,
              hdisjLp _ (by rw [htoN 8 (by decide)]; simp only [UInt32.toNat_ofNat]; unfold exprMaxEntries at hidLt'; omega) _ _ _ hm3,
              hdisjLp _ (by rw [htoN 4 (by decide)]; simp only [UInt32.toNat_ofNat]; unfold exprMaxEntries at hidLt'; omega) _ _ _ hm2,
              hdisjLp _ (by unfold exprMaxEntries at hidLt'; omega) _ _ _ hm1,
              hdisjLp _ (by decide) _ _ _ hm0]
        refine ⟨by simp [id], hgF, hmodAll, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hlpSelf, fun e he hne => (hlpOther e he hne).trans (hlpM8 e he)⟩
        · have hr0 : stF.mem.read32 (exprAddr id) = m8.read32 (exprAddr id) := by simpa using hrNode 0 (by decide)
          rw [hr0]
          rw [ByteMem.read32_store32_disjoint hm8 (hnwId 28 (by decide)) (by unfold exprMaxEntries at hidLt'; omega) (by rw [htoN 28 (by decide)]; simp only [UInt32.toNat_ofNat]; exact Or.inr (by omega)),
              ByteMem.read32_store32_disjoint hm7 (hnwId 24 (by decide)) (by unfold exprMaxEntries at hidLt'; omega) (by rw [htoN 24 (by decide)]; simp only [UInt32.toNat_ofNat]; exact Or.inr (by omega)),
              ByteMem.read32_store32_disjoint hm6 (hnwId 20 (by decide)) (by unfold exprMaxEntries at hidLt'; omega) (by rw [htoN 20 (by decide)]; simp only [UInt32.toNat_ofNat]; exact Or.inr (by omega)),
              ByteMem.read32_store32_disjoint hm5 (hnwId 16 (by decide)) (by unfold exprMaxEntries at hidLt'; omega) (by rw [htoN 16 (by decide)]; simp only [UInt32.toNat_ofNat]; exact Or.inr (by omega)),
              ByteMem.read32_store32_disjoint hm4 (hnwId 12 (by decide)) (by unfold exprMaxEntries at hidLt'; omega) (by rw [htoN 12 (by decide)]; simp only [UInt32.toNat_ofNat]; exact Or.inr (by omega)),
              ByteMem.read32_store32_disjoint hm3 (hnwId 8 (by decide)) (by unfold exprMaxEntries at hidLt'; omega) (by rw [htoN 8 (by decide)]; simp only [UInt32.toNat_ofNat]; exact Or.inr (by omega)),
              ByteMem.read32_store32_disjoint hm2 (hnwId 4 (by decide)) (by unfold exprMaxEntries at hidLt'; omega) (by rw [htoN 4 (by decide)]; simp only [UInt32.toNat_ofNat]; exact Or.inr (by omega)),
              ByteMem.read32_store32_same hm1 (by unfold exprMaxEntries at hidLt'; omega)]
        · rw [hrNode 4 (by decide),
              ByteMem.read32_store32_disjoint hm8 (hnwId 28 (by decide)) (hnwId 4 (by decide)) (hdisjOff 28 4 (by decide) (by decide) (by decide)),
              ByteMem.read32_store32_disjoint hm7 (hnwId 24 (by decide)) (hnwId 4 (by decide)) (hdisjOff 24 4 (by decide) (by decide) (by decide)),
              ByteMem.read32_store32_disjoint hm6 (hnwId 20 (by decide)) (hnwId 4 (by decide)) (hdisjOff 20 4 (by decide) (by decide) (by decide)),
              ByteMem.read32_store32_disjoint hm5 (hnwId 16 (by decide)) (hnwId 4 (by decide)) (hdisjOff 16 4 (by decide) (by decide) (by decide)),
              ByteMem.read32_store32_disjoint hm4 (hnwId 12 (by decide)) (hnwId 4 (by decide)) (hdisjOff 12 4 (by decide) (by decide) (by decide)),
              ByteMem.read32_store32_disjoint hm3 (hnwId 8 (by decide)) (hnwId 4 (by decide)) (hdisjOff 8 4 (by decide) (by decide) (by decide)),
              ByteMem.read32_store32_same hm2 (hnwId 4 (by decide))]
        · rw [hrNode 8 (by decide),
              ByteMem.read32_store32_disjoint hm8 (hnwId 28 (by decide)) (hnwId 8 (by decide)) (hdisjOff 28 8 (by decide) (by decide) (by decide)),
              ByteMem.read32_store32_disjoint hm7 (hnwId 24 (by decide)) (hnwId 8 (by decide)) (hdisjOff 24 8 (by decide) (by decide) (by decide)),
              ByteMem.read32_store32_disjoint hm6 (hnwId 20 (by decide)) (hnwId 8 (by decide)) (hdisjOff 20 8 (by decide) (by decide) (by decide)),
              ByteMem.read32_store32_disjoint hm5 (hnwId 16 (by decide)) (hnwId 8 (by decide)) (hdisjOff 16 8 (by decide) (by decide) (by decide)),
              ByteMem.read32_store32_disjoint hm4 (hnwId 12 (by decide)) (hnwId 8 (by decide)) (hdisjOff 12 8 (by decide) (by decide) (by decide)),
              ByteMem.read32_store32_same hm3 (hnwId 8 (by decide))]
        · rw [hrNode 12 (by decide),
              ByteMem.read32_store32_disjoint hm8 (hnwId 28 (by decide)) (hnwId 12 (by decide)) (hdisjOff 28 12 (by decide) (by decide) (by decide)),
              ByteMem.read32_store32_disjoint hm7 (hnwId 24 (by decide)) (hnwId 12 (by decide)) (hdisjOff 24 12 (by decide) (by decide) (by decide)),
              ByteMem.read32_store32_disjoint hm6 (hnwId 20 (by decide)) (hnwId 12 (by decide)) (hdisjOff 20 12 (by decide) (by decide) (by decide)),
              ByteMem.read32_store32_disjoint hm5 (hnwId 16 (by decide)) (hnwId 12 (by decide)) (hdisjOff 16 12 (by decide) (by decide) (by decide)),
              ByteMem.read32_store32_same hm4 (hnwId 12 (by decide))]
        · rw [hrNode 16 (by decide),
              ByteMem.read32_store32_disjoint hm8 (hnwId 28 (by decide)) (hnwId 16 (by decide)) (hdisjOff 28 16 (by decide) (by decide) (by decide)),
              ByteMem.read32_store32_disjoint hm7 (hnwId 24 (by decide)) (hnwId 16 (by decide)) (hdisjOff 24 16 (by decide) (by decide) (by decide)),
              ByteMem.read32_store32_disjoint hm6 (hnwId 20 (by decide)) (hnwId 16 (by decide)) (hdisjOff 20 16 (by decide) (by decide) (by decide)),
              ByteMem.read32_store32_same hm5 (hnwId 16 (by decide))]
        · rw [hrNode 24 (by decide),
              ByteMem.read32_store32_disjoint hm8 (hnwId 28 (by decide)) (hnwId 24 (by decide)) (hdisjOff 28 24 (by decide) (by decide) (by decide)),
              ByteMem.read32_store32_same hm7 (hnwId 24 (by decide))]
        · rw [hrNode 28 (by decide), ByteMem.read32_store32_same hm8 (hnwId 28 (by decide))]

/-- Complete Hoare triple for `$expr_alloc_node` (func 52, `Generated.All.spec_52`)
    for all 9 core expression constructors (`BVar`, `FVar`, `Sort`, `App`, `Lam`, `ForallE`, `LetE`, `Proj`, `MData`). -/
theorem expr_alloc_node_triple {m g envV lctx} (A : ArenaValid m g envV lctx)
    (tag a b c d h lbr flags : UInt32) {newExpr : VExpr}
    (hspec : ValidNewExpr A tag a b c d lbr flags newExpr)
    (hfmaxAll : ∀ e, A.exprValid e → FmaxBitInv m e)
    (hidLt : (g 3).toNat < exprMaxEntries) :
    let id := g 3
    WasmTriple allKernelEnv
      (fun st => st = ⟨initLocals [tag, a, b, c, d, h, lbr, flags], g, m, []⟩)
      exprAllocNodeInstrs
      (FuncPost (fun st' =>
        st'.stack = [id] ∧ st'.globals = setAt g 3 (id + 1) ∧
        Modifies (ExprNodeModRegion id) (fun i => i = 3)
          ⟨initLocals [tag, a, b, c, d, h, lbr, flags], g, m, []⟩ st' ∧
        st'.mem.read32 (exprAddr id) = tag ∧
        st'.mem.read32 (exprAddr id + 4) = a ∧
        st'.mem.read32 (exprAddr id + 8) = b ∧
        st'.mem.read32 (exprAddr id + 12) = c ∧
        st'.mem.read32 (exprAddr id + 16) = d ∧
        (st'.mem.read32 (exprAddr id + 24)).toNat = newExpr.looseBVarRange ∧
        FmaxBitInv st'.mem id ∧
        ((st'.mem.read32 (exprAddr id + 28) &&& 1) != 0) = newExpr.containsFVar ∧
        exprHasLpBit st'.mem id = newExpr.hasLevelParam ∧
        (∀ e : UInt32, e.toNat < exprMaxEntries → e ≠ id → exprHasLpBit st'.mem e = exprHasLpBit m e))) := by
  intro id
  have hne8 : (tag == 8) = false := by
    rcases hspec with
      ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
      ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  unfold exprAllocNodeInstrs
  let midP : StatePred := fun st1 =>
    st1.stack = [] ∧ st1.globals = g ∧ st1.mem = m ∧
    st1.locals 0 = tag ∧ st1.locals 1 = a ∧ st1.locals 2 = b ∧
    st1.locals 3 = c ∧ st1.locals 4 = d ∧ st1.locals 5 = h ∧
    (st1.locals 6).toNat = newExpr.looseBVarRange ∧
    ((st1.locals 16) = 0 ∨ (st1.locals 16 &&& 1) = 1) ∧
    (((st1.locals 16) &&& 1) != 0) = newExpr.containsFVar ∧
    ((st1.locals 17) != 0) = newExpr.hasLevelParam
  apply hoare_seq (Q1 := NormalPost midP)
  · apply hoare_seq (Q1 := NormalPost midP)
    · exact expr_alloc_compute_triple A tag a b c d h lbr flags hspec hfmaxAll
    · rintro ⟨l1, g1, m1, stk1⟩ ⟨_, hstk1, hg1, hm1, h0, h1, h2, h3, h4, h5, h6, h16a, h16b, h17⟩
      dsimp only at hstk1 hg1 hm1 h0 h1 h2 h3 h4 h5 h6 h16a h16b h17
      subst hstk1; rw [hg1, hm1]
      unfold exprAllocLitNatInstrs NormalPost midP
      apply wp_localGet; wasm_norm
      apply wp_i32Const; apply wp_i32Eq; wasm_norm
      apply wp_ifElse
      · intro hEq; simp only [Wasm.VCG.boolToU32_ne_zero] at hEq; rw [h0, hne8] at hEq; cases hEq
      · intro _; apply wp_nil; dsimp only; apply wp_nil
        exact ⟨rfl, rfl, rfl, rfl, h0, h1, h2, h3, h4, h5, h6, h16a, h16b, h17⟩
    · intro c _ hc h; exact absurd h.1 hc
  · rintro ⟨l1, g1, m1, stk1⟩ ⟨_, hstk1, hg1, hm1, h0, h1, h2, h3, h4, h5, h6, h16a, h16b, h17⟩
    dsimp only at hstk1 hg1 hm1 h0 h1 h2 h3 h4 h5 h6 h16a h16b h17
    subst hstk1; rw [hg1, hm1]
    have hw := expr_alloc_write_triple tag a b c d h (l1 6) (l1 16) (l1 17) g m l1
      ⟨h0, h1, h2, h3, h4, h5, rfl, rfl, rfl⟩ hidLt A.mem_size ⟨l1, g, m, []⟩ rfl
    exact wp_conseq hw (fun c st' hpost => by
      rcases hpost with ⟨hc, hstk, hg, hmod, ht, ha', hb', hc', hd', hlbr, hfmax, hlp, hlpO⟩
      exact ⟨hc, hstk, hg, ⟨hmod.1, hmod.2.1, hmod.2.2⟩, ht, ha', hb', hc', hd',
              by rw [hlbr]; exact h6, by unfold FmaxBitInv; rw [hfmax]; exact h16a,
              by rw [hfmax]; exact h16b, by rw [hlp, h17], hlpO⟩)
  · intro c _ hc h; exact absurd h.1 hc

/--
  **Flagship Theorem (`expr_alloc_node_sound`)**:
  Real compiled Wasm32 `$expr_alloc_node` (func 52, `Generated.All.spec_52`) over `Wasm.ByteMem`
  allocates `id = g 3` for ALL 9 core expression constructors (`BVar`, `FVar`, `Sort`, `App`,
  `Lam`, `ForallE`, `LetE`, `Proj`, `MData`), returns `[id]`, updates `g 3 := id + 1`,
  and preserves `ArenaValid` with `A'.exprValid id ∧ A'.denoteExpr id = newExpr`!
-/
theorem expr_alloc_node_sound {fuel : Nat} {m m' : ByteMem} {g g' : Nat → UInt32}
    {envV : VEnv} {lctx : VLctx} (A : ArenaValid m g envV lctx)
    {tag a b c d h lbr flags res : UInt32} {newExpr : VExpr}
    (hspec : ValidNewExpr A tag a b c d lbr flags newExpr)
    (hfmaxAll : ∀ e, A.exprValid e → FmaxBitInv m e)
    (hidNe0 : g 3 ≠ 0)
    (hidLt : (g 3).toNat < exprMaxEntries)
    (hfresh : ∀ e, A.exprValid e → e.toNat < (g 3).toNat)
    (hconstList : ∀ e, A.exprValid e → ∀ n ls, A.denoteExpr e = .const n ls →
      let bOff := m.read32 (exprAddr e + 8)
      let cLen := m.read32 (exprAddr e + 12)
      cLen.toNat = 0 ∨
        (0x2C ≤ bOff.toNat ∧ bOff.toNat + cLen.toNat * 4 ≤ (exprAddr (g 3)).toNat))
    (hdeclList : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat →
      let did := m.read32 (envHtAddr slot)
      did ≠ 0 →
        let daddr := declAddr did
        let off := m.read32 (daddr + 8)
        let len := (m.read32 (daddr + 12)).toNat
        len = 0 ∨ (0x2C ≤ off.toNat ∧ off.toNat + len * 4 ≤ (exprAddr (g 3)).toNat))
    (hInferFresh : ∀ s : UInt32, s.toNat < 16384 →
      let caddr := (0x36000000 : UInt32) + (s <<< 4)
      cacheEpochValid g (m.read32 (caddr + 12)) = true →
      m.read32 caddr ≠ g 3)
    (hExec : byteExecRaw allKernelEnv fuel spec_52.rawBytes
               [tag, a, b, c, d, h, lbr, flags] g m = some ([res], g', m')) :
    res = g 3 ∧ g' = setAt g 3 (g 3 + 1) ∧
    ∃ A' : ArenaValid m' g' envV lctx,
      A'.exprValid res ∧ A'.denoteExpr res = newExpr ∧
      (∀ e, A.exprValid e → A'.exprValid e ∧ A'.denoteExpr e = A.denoteExpr e) ∧
      (∀ e, A'.exprValid e → FmaxBitInv m' e) ∧
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel := by
  have ⟨st', hstk, hg, hm, hst0, hg0, hmod, ht, ha', hb', hc', hd', hlbr, hfmax, hfv, hlp, hlpO⟩ :=
    byteExecRaw_partial_of_triple decode_spec_52
      (expr_alloc_node_triple A tag a b c d h lbr flags hspec hfmaxAll hidLt) rfl hExec
  rw [hst0] at hstk; cases hstk
  rw [hg0] at hg; subst hg; subst hm
  have hidAddr := exprAddr_toNat (g 3) hidLt
  have hpreId : memAgreeOn m st'.mem 0x2C (exprAddr (g 3)).toNat :=
    memAgreeOn_of_modifies hmod (fun x hx1 hx2 hW => by
      simp only [ExprNodeModRegion] at hW; unfold exprMaxEntries at hidLt; omega)
  have hSortL1Agree : memAgreeOn m st'.mem 0x35201800 0x35202000 :=
    memAgreeOn_of_modifies hmod (fun x hx1 hx2 hW => by
      simp only [ExprNodeModRegion] at hW; unfold exprMaxEntries at hidLt; omega)
  have hSortL1 : ∀ lvl : UInt32, lvl.toNat < 256 → A.lvlValid lvl →
      let caddr := sortL1Addr lvl
      let cep := st'.mem.read32 caddr
      let res' := st'.mem.read32 (caddr + 4)
      (cep == 1 || cep == (g 14 <<< 1)) = true →
      (A.exprValid res' ∨ res' = g 3) ∧
      (if res' = g 3 then newExpr else A.denoteExpr res') = .sort (A.denoteLevel lvl) := by
    intro lvl hl hlv
    have ha := sortL1Addr_toNat lvl hl
    have h0 : st'.mem.read32 (sortL1Addr lvl) = m.read32 (sortL1Addr lvl) :=
      (read32_eq_of_memAgreeOn hSortL1Agree (by omega) (by omega) (by omega)).symm
    have h4 : st'.mem.read32 (sortL1Addr lvl + 4) = m.read32 (sortL1Addr lvl + 4) := by
      have hsum : (sortL1Addr lvl + 4).toNat = 0x35201800 + lvl.toNat * 8 + 4 := by
        rw [UInt32.toNat_add, ha]; have : (4 : UInt32).toNat = 4 := rfl; omega
      exact (read32_eq_of_memAgreeOn hSortL1Agree (by omega) (by omega) (by omega)).symm
    dsimp only; rw [h0, h4]
    intro hlive
    obtain ⟨hv, hd⟩ := A.sort_l1_sound lvl hl hlv hlive
    have hne : m.read32 (sortL1Addr lvl + 4) ≠ g 3 := fun heq => by
      have := hfresh _ hv; rw [heq] at this; omega
    exact ⟨Or.inl hv, by simp [hne, hd]⟩
  have hmodAlloc : Modifies (ExprAllocModRegion (g 3)) (fun i => i = 3)
      ⟨fun _ => 0, g, m, []⟩ ⟨fun _ => 0, setAt g 3 (g 3 + 1), st'.mem, []⟩ :=
    ⟨hmod.1, fun x hx => hmod.2.1 x (fun hN => hx (exprNodeMod_sub_allocMod (g 3) x.toNat hN)),
     fun i hi => by rw [← hg0]; exact hmod.2.2 i hi⟩
  let A' : ArenaValid st'.mem (setAt g 3 (g 3 + 1)) envV lctx :=
    ArenaValid.extendExpr A rfl hidNe0 hidLt hfresh hspec hmodAlloc
      (fun e he n ls hd => by
        rcases hconstList e he n ls hd with h0 | ⟨hlo, hhi⟩
        · exact Or.inl h0
        · exact Or.inr (readU32ListFrom_eq_of_memAgreeOn hpreId 0 _ hlo hhi (by unfold exprMaxEntries at hidLt; omega)).symm)
      (fun slot hs hne => by
        rcases hdeclList slot hs hne with h0 | ⟨hlo, hhi⟩
        · exact Or.inl h0
        · exact Or.inr (readU32ListFrom_eq_of_memAgreeOn hpreId 0 _ hlo hhi (by unfold exprMaxEntries at hidLt; omega)).symm)
      hSortL1 hInferFresh ht ha' hb' hc' hd' rfl rfl hlbr hfv hlp
      (fun e he => hlpO e (A.expr_valid_lt e he) (fun heq => by have := hfresh e he; rw [heq] at this; omega))
  refine ⟨rfl, rfl, A', Or.inr rfl, by simp [A', ArenaValid.extendExpr], ?_, ?_, rfl, rfl⟩
  · intro e he
    have hne : e ≠ g 3 := fun heq => by have := hfresh e he; rw [heq] at this; omega
    exact ⟨Or.inl he, by simp [A', ArenaValid.extendExpr, hne]⟩
  · intro e he
    rcases he with he | rfl
    · have hlt := hfresh e he
      have hea := exprAddr_toNat e (Nat.lt_trans hlt hidLt)
      have h28 : (exprAddr e + 28).toNat = 0x06800000 + e.toNat * 32 + 28 := by
        rw [UInt32.toNat_add, hea]; have : (28 : UInt32).toNat = 28 := rfl; unfold exprMaxEntries at hidLt; omega
      have hr28 : st'.mem.read32 (exprAddr e + 28) = m.read32 (exprAddr e + 28) :=
        (read32_eq_of_memAgreeOn hpreId (by omega) (by omega) (by unfold exprMaxEntries at hidLt; omega)).symm
      unfold FmaxBitInv; rw [hr28]; exact hfmaxAll e he
    · exact hfmax


end Proofs.ArenaAlloc
