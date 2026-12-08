import Proofs.ArenaAlloc.ExprIntern

namespace Proofs.ArenaAlloc

open Wasm Kernel Spec Generated.Vertical Proofs.ByteSteps Proofs.VerticalCore Proofs.VerticalMid
open Wasm.Hoare Wasm.VCG Generated.All

/-! ### `$expr_mk_unary_cached` (func 63) -/

def exprMkUnaryCachedInstrs : List Instr :=
  [.localGet 1, .localGet 5, .i32LtU,
   .ifElse .empty
     [.localGet 4, .localGet 1, .i32Const 3, .i32Shl, .i32Add, .localSet 7,
      .globalGet 14, .i32Const 1, .i32Shl, .localSet 8,
      .localGet 7, .i32Load 2 0, .localSet 9,
      .localGet 9, .i32Const 1, .i32Eq, .localGet 9, .localGet 8, .i32Eq, .i32Or,
      .ifElse .empty [.localGet 7, .i32Load 2 4, .ret] [],
      .i32Const 256, .localGet 0, .i32Add, .localGet 1, .call FuncId.hash_mix, .localSet 6,
      .localGet 0, .localGet 1, .i32Const 0, .i32Const 0, .i32Const 0,
      .localGet 6, .localGet 2, .localGet 3, .call FuncId.expr_intern, .localSet 10,
      .localGet 10,
      .ifElse .empty
        [.localGet 7, .i32Const 1, .localGet 8, .localGet 10, .globalGet 13, .i32LtU, .select,
         .i32Store 2 0, .localGet 7, .localGet 10, .i32Store 2 4] [],
      .localGet 10, .ret] [],
   .i32Const 256, .localGet 0, .i32Add, .localGet 1, .call FuncId.hash_mix, .localSet 6,
   .localGet 0, .localGet 1, .i32Const 0, .i32Const 0, .i32Const 0,
   .localGet 6, .localGet 2, .localGet 3, .call FuncId.expr_intern]

set_option maxRecDepth 8192 in
theorem decode_spec_63 :
    Decode.decodeBody spec_63.rawBytes = some ⟨5, exprMkUnaryCachedInstrs⟩ := rfl

def unaryHash (tag a0 : UInt32) : UInt32 :=
  hashMixVal (256 + tag) a0

private abbrev UnaryCachedPost (tag a0 lbr flags l1Base cap : UInt32) (g : Nat → UInt32)
    (m : ByteMem) (newExpr : VExpr) : Control → ByteState → Prop :=
  let id := g 3
  FuncPost (fun st' =>
    st'.stack = [id] ∧ st'.globals = setAt g 3 (id + 1) ∧
    Modifies (ExprAllocModRegion id) (fun i => i = 3)
      ⟨initLocals [tag, a0, lbr, flags, l1Base, cap], g, m, []⟩ st' ∧
    (∀ x : UInt32, (0x35201800 ≤ x.toNat ∧ x.toNat < 0x35202000) →
      (¬ (a0 < cap ∧ l1Base.toNat = 0x35201800 ∧
          (l1Base + (a0 <<< 3)).toNat ≤ x.toNat ∧ x.toNat < (l1Base + (a0 <<< 3)).toNat + 8)) →
      st'.mem.read8 x = m.read8 x) ∧
    (a0 < cap →
      st'.mem.read32 (l1Base + (a0 <<< 3)) = 1 ∧
      st'.mem.read32 ((l1Base + (a0 <<< 3)) + 4) = id) ∧
    st'.mem.read32 (exprAddr id) = tag ∧
    st'.mem.read32 (exprAddr id + 4) = a0 ∧
    st'.mem.read32 (exprAddr id + 8) = 0 ∧
    st'.mem.read32 (exprAddr id + 12) = 0 ∧
    st'.mem.read32 (exprAddr id + 16) = 0 ∧
    (st'.mem.read32 (exprAddr id + 24)).toNat = newExpr.looseBVarRange ∧
    FmaxBitInv st'.mem id ∧
    ((st'.mem.read32 (exprAddr id + 28) &&& 1) != 0) = newExpr.containsFVar ∧
    exprHasLpBit st'.mem id = newExpr.hasLevelParam ∧
    (∀ e : UInt32, e.toNat < exprMaxEntries → e ≠ id → exprHasLpBit st'.mem e = exprHasLpBit m e))

/-- Pure ByteMem postcondition helper after the two L1 stores `[1, id]` at `caddr` and `caddr + 4`. -/
private theorem unary_cached_l1_stores_post
    {m m2 st2m m1 : ByteMem} {g : Nat → UInt32}
    {tag a0 lbr flags l1Base cap : UInt32} {newExpr : VExpr}
    (hidLt : (g 3).toNat < exprMaxEntries)
    (hL1Range : l1Base.toNat = 0x35201000 ∨ l1Base.toNat = 0x35201800)
    (hLtCap : a0 < cap) (ha0Lt : a0.toNat < 256)
    (hCAddr : (l1Base + (a0 <<< 3)).toNat = l1Base.toNat + a0.toNat * 8)
    (hCAddr4 : ((l1Base + (a0 <<< 3)) + 4).toNat = l1Base.toNat + a0.toNat * 8 + 4)
    (hmod2sz : st2m.sizeBytes = m.sizeBytes)
    (hmod2mem : ∀ x : UInt32, ¬ ExprInternModRegion (g 3) x.toNat → st2m.read8 x = m.read8 x)
    (hm1s : st2m.store32 (l1Base + (a0 <<< 3)) 1 = some m1)
    (hm2s : m1.store32 ((l1Base + (a0 <<< 3)) + 4) (g 3) = some m2)
    (ht2 : st2m.read32 (exprAddr (g 3)) = tag)
    (ha2 : st2m.read32 (exprAddr (g 3) + 4) = a0)
    (hb2 : st2m.read32 (exprAddr (g 3) + 8) = 0)
    (hc2 : st2m.read32 (exprAddr (g 3) + 12) = 0)
    (hd2 : st2m.read32 (exprAddr (g 3) + 16) = 0)
    (hlbr2 : (st2m.read32 (exprAddr (g 3) + 24)).toNat = newExpr.looseBVarRange)
    (hf2 : FmaxBitInv st2m (g 3))
    (hfv2 : ((st2m.read32 (exprAddr (g 3) + 28) &&& 1) != 0) = newExpr.containsFVar)
    (hlp2 : exprHasLpBit st2m (g 3) = newExpr.hasLevelParam)
    (hlpO2 : ∀ e : UInt32, e.toNat < exprMaxEntries → e ≠ g 3 → exprHasLpBit st2m e = exprHasLpBit m e) :
    m2.sizeBytes = m.sizeBytes ∧
    (∀ x : UInt32, ¬ ExprAllocModRegion (g 3) x.toNat → m2.read8 x = m.read8 x) ∧
    (∀ x : UInt32, (0x35201800 ≤ x.toNat ∧ x.toNat < 0x35202000) →
      (¬ (a0 < cap ∧ l1Base.toNat = 0x35201800 ∧
          (l1Base + (a0 <<< 3)).toNat ≤ x.toNat ∧ x.toNat < (l1Base + (a0 <<< 3)).toNat + 8)) →
      m2.read8 x = m.read8 x) ∧
    (a0 < cap →
      m2.read32 (l1Base + (a0 <<< 3)) = 1 ∧
      m2.read32 ((l1Base + (a0 <<< 3)) + 4) = g 3) ∧
    m2.read32 (exprAddr (g 3)) = tag ∧
    m2.read32 (exprAddr (g 3) + 4) = a0 ∧
    m2.read32 (exprAddr (g 3) + 8) = 0 ∧
    m2.read32 (exprAddr (g 3) + 12) = 0 ∧
    m2.read32 (exprAddr (g 3) + 16) = 0 ∧
    (m2.read32 (exprAddr (g 3) + 24)).toNat = newExpr.looseBVarRange ∧
    FmaxBitInv m2 (g 3) ∧
    ((m2.read32 (exprAddr (g 3) + 28) &&& 1) != 0) = newExpr.containsFVar ∧
    exprHasLpBit m2 (g 3) = newExpr.hasLevelParam ∧
    (∀ e : UInt32, e.toNat < exprMaxEntries → e ≠ g 3 → exprHasLpBit m2 e = exprHasLpBit m e) := by
  let caddr := l1Base + (a0 <<< 3)
  have hIdAddr := exprAddr_toNat (g 3) hidLt
  have hm1Sz : m1.sizeBytes = m.sizeBytes := by rw [ByteMem.store32_sizeBytes hm1s, hmod2sz]
  have hDisjNode : ∀ off : UInt32, off.toNat ≤ 28 →
      m2.read32 (exprAddr (g 3) + off) = st2m.read32 (exprAddr (g 3) + off) := by
    intro off hoff
    have hA : (exprAddr (g 3) + off).toNat = 0x06800000 + (g 3).toNat * 32 + off.toNat := by
      rw [UInt32.toNat_add, hIdAddr]; unfold exprMaxEntries at hidLt; omega
    rw [ByteMem.read32_store32_disjoint hm2s (by rw [hCAddr4]; omega)
          (by rw [hA]; unfold exprMaxEntries at hidLt; omega)
          (Or.inr (by rw [hA, hCAddr4]; unfold exprMaxEntries at hidLt; omega))]
    exact ByteMem.read32_store32_disjoint hm1s (by rw [hCAddr]; omega)
      (by rw [hA]; unfold exprMaxEntries at hidLt; omega)
      (Or.inr (by rw [hA, hCAddr]; unfold exprMaxEntries at hidLt; omega))
  have hDisjLp : ∀ e : UInt32, e.toNat < exprMaxEntries →
      exprHasLpBit m2 e = exprHasLpBit st2m e := by
    intro e he; unfold exprHasLpBit
    have hLpA : ((0x62000000 : UInt32) + (e >>> 3)).toNat = 0x62000000 + e.toNat / 8 := by
      rw [UInt32.toNat_add, UInt32.toNat_shiftRight]
      have h3' : (3 : UInt32).toNat % 32 = 3 := by decide
      have hbase : (0x62000000 : UInt32).toNat = 0x62000000 := rfl
      rw [h3', hbase, Nat.shiftRight_eq_div_pow]; unfold exprMaxEntries at he; omega
    have hr1 : m2.read8 ((0x62000000 : UInt32) + (e >>> 3)) = m1.read8 ((0x62000000 : UInt32) + (e >>> 3)) :=
      ByteMem.read8_store32_disjoint hm2s (by rw [hCAddr4]; omega) (by rw [hLpA, hCAddr4]; omega)
    have hr2 : m1.read8 ((0x62000000 : UInt32) + (e >>> 3)) = st2m.read8 ((0x62000000 : UInt32) + (e >>> 3)) :=
      ByteMem.read8_store32_disjoint hm1s (by rw [hCAddr]; omega) (by rw [hLpA, hCAddr]; omega)
    rw [hr1, hr2]
  refine ⟨by rw [ByteMem.store32_sizeBytes hm2s, hm1Sz], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hD2 : x.toNat < (caddr + 4).toNat ∨ (caddr + 4).toNat + 4 ≤ x.toNat := by
      by_cases h1 : x.toNat < (caddr + 4).toNat
      · exact Or.inl h1
      · right; by_cases h2 : (caddr + 4).toNat + 4 ≤ x.toNat
        · exact h2
        · exfalso; apply hx; unfold ExprAllocModRegion; rw [hCAddr4] at *; omega
    have hD1 : x.toNat < caddr.toNat ∨ caddr.toNat + 4 ≤ x.toNat := by
      by_cases h1 : x.toNat < caddr.toNat
      · exact Or.inl h1
      · right; by_cases h2 : caddr.toNat + 4 ≤ x.toNat
        · exact h2
        · exfalso; apply hx; unfold ExprAllocModRegion; rw [hCAddr] at *; omega
    rw [ByteMem.read8_store32_disjoint (a := x) hm2s (by rw [hCAddr4]; omega) hD2]
    rw [ByteMem.read8_store32_disjoint (a := x) hm1s (by rw [hCAddr]; omega) hD1]
    exact hmod2mem x (fun hI => hx (exprInternMod_sub_allocMod (g 3) x.toNat hI))
  · intro x hx hNotSlot
    have hD2 : x.toNat < (caddr + 4).toNat ∨ (caddr + 4).toNat + 4 ≤ x.toNat := by
      by_cases h1 : x.toNat < (caddr + 4).toNat
      · exact Or.inl h1
      · right; by_cases h2 : (caddr + 4).toNat + 4 ≤ x.toNat
        · exact h2
        · exfalso; apply hNotSlot; refine ⟨hLtCap, ?_, ?_, ?_⟩
          · rw [hCAddr4] at *; omega
          · rw [hCAddr, hCAddr4] at *; omega
          · rw [hCAddr, hCAddr4] at *; omega
    have hD1 : x.toNat < caddr.toNat ∨ caddr.toNat + 4 ≤ x.toNat := by
      by_cases h1 : x.toNat < caddr.toNat
      · exact Or.inl h1
      · right; by_cases h2 : caddr.toNat + 4 ≤ x.toNat
        · exact h2
        · exfalso; apply hNotSlot; refine ⟨hLtCap, ?_, ?_, ?_⟩
          · rw [hCAddr] at *; omega
          · rw [hCAddr] at *; omega
          · rw [hCAddr] at *; omega
    rw [ByteMem.read8_store32_disjoint (a := x) hm2s (by rw [hCAddr4]; omega) hD2]
    rw [ByteMem.read8_store32_disjoint (a := x) hm1s (by rw [hCAddr]; omega) hD1]
    exact hmod2mem x (fun hI => by
      rcases hI with hN | hHT
      · simp only [ExprNodeModRegion] at hN; unfold exprMaxEntries at hidLt; omega
      · omega)
  · intro _
    refine ⟨?_, ?_⟩
    · rw [ByteMem.read32_store32_disjoint hm2s (by rw [hCAddr4]; omega)
            (by rw [hCAddr]; omega) (Or.inr (by rw [hCAddr, hCAddr4]; omega))]
      exact ByteMem.read32_store32_same hm1s (by rw [hCAddr]; omega)
    · exact ByteMem.read32_store32_same hm2s (by rw [hCAddr4]; omega)
  · rw [← UInt32.add_zero (exprAddr (g 3)), hDisjNode 0 (by decide)]; simpa using ht2
  · rw [hDisjNode 4 (by decide)]; exact ha2
  · rw [hDisjNode 8 (by decide)]; exact hb2
  · rw [hDisjNode 12 (by decide)]; exact hc2
  · rw [hDisjNode 16 (by decide)]; exact hd2
  · rw [hDisjNode 24 (by decide)]; exact hlbr2
  · unfold FmaxBitInv; rw [hDisjNode 28 (by decide)]; exact hf2
  · rw [hDisjNode 28 (by decide)]; exact hfv2
  · rw [hDisjLp (g 3) hidLt]; exact hlp2
  · intro e he hne; rw [hDisjLp e he]; exact hlpO2 e he hne

set_option maxRecDepth 8192 in
private theorem expr_mk_unary_cached_miss_cached {m g envV lctx} (A : ArenaValid m g envV lctx)
    (tag a0 lbr flags l1Base cap : UInt32) {newExpr : VExpr}
    (hspec : ValidNewExpr A tag a0 0 0 0 lbr flags newExpr)
    (hReady : ExprAllocReady A)
    (hPers : g 13 = 2147483647)
    (hMask : (g 19).toNat ≤ 16777215)
    (hEmpty : m.read32 (((exprHtSlotIdx (unaryHash tag a0) (g 19)) <<< 2) + 0x44000000) = 0)
    (hNoRehash : (g 19).toNat = 16777215 ∨ (g 3 + 1).toNat < (g 19 - (g 19 >>> 2)).toNat)
    (hL1Range : l1Base.toNat = 0x35201000 ∨ l1Base.toNat = 0x35201800)
    (hCap : cap = 256)
    (hLtCap : a0 < cap)
    (hL1Miss : let caddr := l1Base + (a0 <<< 3); m.read32 caddr ≠ 1 ∧ m.read32 caddr ≠ (g 14 <<< 1)) :
    WasmWP allKernelEnv exprMkUnaryCachedInstrs
      ⟨initLocals [tag, a0, lbr, flags, l1Base, cap], g, m, []⟩
      (UnaryCachedPost tag a0 lbr flags l1Base cap g m newExpr) := by
  have hmem := A.mem_size
  have hcall20 : allKernelEnv FuncId.hash_mix = some spec_20 := rfl
  have hcall55 : allKernelEnv FuncId.expr_intern = some spec_55 := rfl
  have hidLt := hReady.hidLt
  have hidLtPers : g 3 < g 13 := by
    rw [hPers, UInt32.lt_iff_toNat_lt]
    unfold exprMaxEntries at hidLt; simp only [UInt32.toNat_ofNat]; omega
  have ha0Lt : a0.toNat < 256 := by
    rw [hCap, UInt32.lt_iff_toNat_lt] at hLtCap; simpa using hLtCap
  have h3 : (3 : UInt32) &&& 31 = 3 := by decide
  have hSh3 : (a0 <<< 3).toNat = a0.toNat * 8 := by
    rw [UInt32.toNat_shiftLeft]; have : (3 : UInt32).toNat % 32 = 3 := by decide
    rw [this, Nat.shiftLeft_eq]; simp only [Nat.pow_succ, Nat.pow_zero]; omega
  have hCAddr : (l1Base + (a0 <<< 3)).toNat = l1Base.toNat + a0.toNat * 8 := by
    rw [UInt32.toNat_add, hSh3]; omega
  have hCAddr4 : ((l1Base + (a0 <<< 3)) + 4).toNat = l1Base.toNat + a0.toNat * 8 + 4 := by
    rw [UInt32.toNat_add, hCAddr]; have : (4 : UInt32).toNat = 4 := rfl; omega
  have hCBnd0 : (l1Base + (a0 <<< 3)).toNat + (0 : UInt32).toNat < 2 ^ 32 ∧
      (l1Base + (a0 <<< 3)).toNat + (0 : UInt32).toNat + 4 ≤ m.sizeBytes := by
    rw [hCAddr]; unfold Kernel.memSizeBytes at hmem; simp only [UInt32.toNat_ofNat]; omega
  have hCBnd4 : (l1Base + (a0 <<< 3)).toNat + (4 : UInt32).toNat < 2 ^ 32 ∧
      (l1Base + (a0 <<< 3)).toNat + (4 : UInt32).toNat + 4 ≤ m.sizeBytes := by
    rw [hCAddr]; unfold Kernel.memSizeBytes at hmem; simp only [UInt32.toNat_ofNat]; omega
  obtain ⟨hNe1, hNeEp⟩ := hL1Miss
  have hMissCond : (Wasm.boolToU32 (m.read32 (l1Base + (a0 <<< 3)) == 1) |||
      Wasm.boolToU32 (m.read32 (l1Base + (a0 <<< 3)) == (g 14 <<< 1))) = 0 := by
    have h1 : (m.read32 (l1Base + (a0 <<< 3)) == 1) = false := beq_false_of_ne hNe1
    have h2 : (m.read32 (l1Base + (a0 <<< 3)) == (g 14 <<< 1)) = false := beq_false_of_ne hNeEp
    simp [h1, h2, Wasm.boolToU32]
  unfold exprMkUnaryCachedInstrs UnaryCachedPost FuncPost
  apply wp_localGet; apply wp_localGet; apply wp_i32LtU
  apply wp_ifElse_true (by simp [initLocals, hLtCap, Wasm.boolToU32])
  apply wp_localGet; apply wp_localGet; apply wp_i32Const; apply wp_i32Shl; apply wp_i32Add; apply wp_localSet
  apply wp_globalGet; apply wp_i32Const; apply wp_i32Shl; apply wp_localSet
  apply wp_localGet
  apply Wasm.VCG.wp_i32Load_add (by simpa [setAt, initLocals, h3] using hCBnd0.1)
    (by simpa [setAt, initLocals, h3] using hCBnd0.2)
  apply wp_localSet
  apply wp_localGet; apply wp_i32Const; apply wp_i32Eq
  apply wp_localGet; apply wp_localGet; apply wp_i32Eq; apply wp_i32Or
  apply wp_ifElse_false (by simp [setAt, initLocals, h3, show (1 : UInt32) &&& 31 = 1 by decide, hMissCond])
  apply wp_nil
  apply wp_i32Const; apply wp_localGet; apply wp_i32Add; apply wp_localGet
  wasm_call hcall20 decode_spec_20 (hash_mix_triple allKernelEnv (256 + tag) a0 g m)
  · simp [setAt, initLocals]
  · intro st1 ⟨hstk1, hg1, hm1⟩
    refine ⟨[hashMixVal (256 + tag) a0], by rw [hstk1]; rfl, ?_⟩
    rw [hg1, hm1]
    apply wp_localSet; apply wp_localGet; apply wp_localGet
    apply wp_i32Const; apply wp_i32Const; apply wp_i32Const
    apply wp_localGet; apply wp_localGet; apply wp_localGet
    wasm_call hcall55 decode_spec_55
      (expr_intern_miss_triple A tag a0 0 0 0 (unaryHash tag a0) lbr flags hspec hReady hPers hMask hEmpty hNoRehash)
    · simp [setAt, initLocals, unaryHash]
    · intro st2 ⟨hstk2, hg2, hmod2, ht2, ha2, hb2, hc2, hd2, hlbr2, hf2, hfv2, hlp2, hlpO2⟩
      refine ⟨[g 3], by rw [hstk2]; rfl, ?_⟩
      rw [hg2]
      apply wp_localSet; apply wp_localGet
      apply wp_ifElse_true (by simp [setAt, hReady.hidNe0])
      apply wp_localGet; apply wp_i32Const; apply wp_localGet; apply wp_localGet
      apply wp_globalGet; apply wp_i32LtU; apply wp_select
      apply Wasm.VCG.wp_i32Store0 (by
        rw [show setAt _ 10 _ 7 = l1Base + (a0 <<< 3) by simp [setAt, initLocals, h3]]
        rw [hmod2.1]; simpa using hCBnd0.2)
      intro m1 hm1s
      rw [show setAt _ 10 _ 7 = l1Base + (a0 <<< 3) by simp [setAt, initLocals, h3]] at hm1s
      have hm1Sz : m1.sizeBytes = m.sizeBytes := by rw [ByteMem.store32_sizeBytes hm1s]; exact hmod2.1
      apply wp_localGet; apply wp_localGet
      apply Wasm.VCG.wp_i32Store_add
        (by rw [show setAt _ 10 _ 7 = l1Base + (a0 <<< 3) by simp [setAt, initLocals, h3]]; exact hCBnd4.1)
        (by rw [show setAt _ 10 _ 7 = l1Base + (a0 <<< 3) by simp [setAt, initLocals, h3], hm1Sz]; exact hCBnd4.2)
      intro m2 hm2s
      rw [show setAt _ 10 _ 7 = l1Base + (a0 <<< 3) by simp [setAt, initLocals, h3]] at hm2s
      apply wp_nil; apply wp_localGet; apply wp_ret
      have h13 : setAt g 3 (g 3 + 1) 13 = g 13 := by simp [setAt]
      have hSel1 : (if decide (g 3 < setAt g 3 (g 3 + 1) 13) then (1 : UInt32) else g 14 <<< (1 &&& 31)) = 1 := by
        rw [h13]; simp [hidLtPers]
      simp only [setAt, initLocals, h3, hSel1, h13, hidLtPers, Wasm.boolToU32] at hm1s hm2s
      have hpost := unary_cached_l1_stores_post (tag := tag) (lbr := lbr) (flags := flags)
        hidLt hL1Range hLtCap ha0Lt hCAddr hCAddr4 hmod2.1 hmod2.2.1
        (by simpa [hidLtPers] using hm1s) (by simpa using hm2s)
        ht2 ha2 hb2 hc2 hd2 hlbr2 hf2 hfv2 hlp2 hlpO2
      obtain ⟨hsz2, hmem2, hl1o, hl1w, ht', ha', hb', hc', hd', hlbr', hf', hfv', hlp', hlpO'⟩ := hpost
      refine ⟨Or.inr rfl, by simp [setAt], rfl,
        ⟨hsz2, hmem2, fun i hi => by rw [← hg2]; exact hmod2.2.2 i hi⟩,
        hl1o, hl1w, ht', ha', hb', hc', hd', hlbr', hf', hfv', hlp', hlpO'⟩

set_option maxRecDepth 8192 in
private theorem expr_mk_unary_cached_miss_uncached {m g envV lctx} (A : ArenaValid m g envV lctx)
    (tag a0 lbr flags l1Base cap : UInt32) {newExpr : VExpr}
    (hspec : ValidNewExpr A tag a0 0 0 0 lbr flags newExpr)
    (hReady : ExprAllocReady A)
    (hPers : g 13 = 2147483647)
    (hMask : (g 19).toNat ≤ 16777215)
    (hEmpty : m.read32 (((exprHtSlotIdx (unaryHash tag a0) (g 19)) <<< 2) + 0x44000000) = 0)
    (hNoRehash : (g 19).toNat = 16777215 ∨ (g 3 + 1).toNat < (g 19 - (g 19 >>> 2)).toNat)
    (hLtCap : ¬ a0 < cap) :
    WasmWP allKernelEnv exprMkUnaryCachedInstrs
      ⟨initLocals [tag, a0, lbr, flags, l1Base, cap], g, m, []⟩
      (UnaryCachedPost tag a0 lbr flags l1Base cap g m newExpr) := by
  have hcall20 : allKernelEnv FuncId.hash_mix = some spec_20 := rfl
  have hcall55 : allKernelEnv FuncId.expr_intern = some spec_55 := rfl
  have hidLt := hReady.hidLt
  have hIdAddr := exprAddr_toNat (g 3) hidLt
  unfold exprMkUnaryCachedInstrs UnaryCachedPost FuncPost
  apply wp_localGet; apply wp_localGet; apply wp_i32LtU
  apply wp_ifElse_false (by simp [initLocals, hLtCap, Wasm.boolToU32])
  apply wp_nil
  dsimp only
  wasm_vcg
  wasm_call hcall20 decode_spec_20 (hash_mix_triple allKernelEnv (256 + tag) a0 g m)
  · simp [setAt, initLocals]
  · intro st1 ⟨hstk1, hg1, hm1⟩
    refine ⟨[hashMixVal (256 + tag) a0], by rw [hstk1]; rfl, ?_⟩
    rw [hg1, hm1]; wasm_vcg
    wasm_call hcall55 decode_spec_55
      (expr_intern_miss_triple A tag a0 0 0 0 (unaryHash tag a0) lbr flags hspec hReady hPers hMask hEmpty hNoRehash)
    · simp [setAt, initLocals, unaryHash]
    · intro st2 ⟨hstk2, hg2, hmod2, ht2, ha2, hb2, hc2, hd2, hlbr2, hf2, hfv2, hlp2, hlpO2⟩
      refine ⟨[g 3], by rw [hstk2]; rfl, ?_⟩
      rw [hg2]; wasm_vcg
      refine ⟨rfl, ?_, ?_, fun h => absurd h hLtCap, ht2, ha2, hb2, hc2, hd2, hlbr2, hf2, hfv2, hlp2, hlpO2⟩
      · exact ⟨hmod2.1, fun x hx => hmod2.2.1 x (fun hI => hx (exprInternMod_sub_allocMod (g 3) x.toNat hI)),
               fun i hi => by rw [← hg2]; exact hmod2.2.2 i hi⟩
      · intro x hx _
        exact hmod2.2.1 x (fun hI => by
          rcases hI with hN | hHT
          · simp only [ExprNodeModRegion] at hN; unfold exprMaxEntries at hidLt; omega
          · omega)

/-- **Hoare Triple (`$expr_mk_unary_cached` MISS/ALLOC)**:
    Handles BOTH the L1-cached miss path (`a0 < cap`, writing L1 cache `[1, g 3]`)
    AND the uncached miss path (`cap ≤ a0`), calling `$hash_mix` and `$expr_intern` (miss). -/
theorem expr_mk_unary_cached_miss_triple {m g envV lctx} (A : ArenaValid m g envV lctx)
    (tag a0 lbr flags l1Base cap : UInt32) {newExpr : VExpr}
    (hspec : ValidNewExpr A tag a0 0 0 0 lbr flags newExpr)
    (hReady : ExprAllocReady A)
    (hPers : g 13 = 2147483647)
    (hMask : (g 19).toNat ≤ 16777215)
    (hEmpty : m.read32 (((exprHtSlotIdx (unaryHash tag a0) (g 19)) <<< 2) + 0x44000000) = 0)
    (hNoRehash : (g 19).toNat = 16777215 ∨ (g 3 + 1).toNat < (g 19 - (g 19 >>> 2)).toNat)
    (hL1Range : l1Base.toNat = 0x35201000 ∨ l1Base.toNat = 0x35201800)
    (hCap : cap = 256)
    (hL1Miss : a0 < cap →
      let caddr := l1Base + (a0 <<< 3)
      m.read32 caddr ≠ 1 ∧ m.read32 caddr ≠ (g 14 <<< 1)) :
    let id := g 3
    WasmTriple allKernelEnv
      (fun st => st = ⟨initLocals [tag, a0, lbr, flags, l1Base, cap], g, m, []⟩)
      exprMkUnaryCachedInstrs
      (FuncPost (fun st' =>
        st'.stack = [id] ∧ st'.globals = setAt g 3 (id + 1) ∧
        Modifies (ExprAllocModRegion id) (fun i => i = 3)
          ⟨initLocals [tag, a0, lbr, flags, l1Base, cap], g, m, []⟩ st' ∧
        (∀ x : UInt32, (0x35201800 ≤ x.toNat ∧ x.toNat < 0x35202000) →
          (¬ (a0 < cap ∧ l1Base.toNat = 0x35201800 ∧
              (l1Base + (a0 <<< 3)).toNat ≤ x.toNat ∧ x.toNat < (l1Base + (a0 <<< 3)).toNat + 8)) →
          st'.mem.read8 x = m.read8 x) ∧
        (a0 < cap →
          st'.mem.read32 (l1Base + (a0 <<< 3)) = 1 ∧
          st'.mem.read32 ((l1Base + (a0 <<< 3)) + 4) = id) ∧
        st'.mem.read32 (exprAddr id) = tag ∧
        st'.mem.read32 (exprAddr id + 4) = a0 ∧
        st'.mem.read32 (exprAddr id + 8) = 0 ∧
        st'.mem.read32 (exprAddr id + 12) = 0 ∧
        st'.mem.read32 (exprAddr id + 16) = 0 ∧
        (st'.mem.read32 (exprAddr id + 24)).toNat = newExpr.looseBVarRange ∧
        FmaxBitInv st'.mem id ∧
        ((st'.mem.read32 (exprAddr id + 28) &&& 1) != 0) = newExpr.containsFVar ∧
        exprHasLpBit st'.mem id = newExpr.hasLevelParam ∧
        (∀ e : UInt32, e.toNat < exprMaxEntries → e ≠ id → exprHasLpBit st'.mem e = exprHasLpBit m e))) := by
  dsimp only; rintro _ rfl
  by_cases hLtCap : a0 < cap
  · exact expr_mk_unary_cached_miss_cached A tag a0 lbr flags l1Base cap hspec hReady hPers hMask hEmpty hNoRehash
      hL1Range hCap hLtCap (hL1Miss hLtCap)
  · exact expr_mk_unary_cached_miss_uncached A tag a0 lbr flags l1Base cap hspec hReady hPers hMask hEmpty hNoRehash hLtCap

end Proofs.ArenaAlloc
