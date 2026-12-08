import Proofs.SubstRec.Cache

namespace Proofs.SubstRec

open Wasm Wasm.VCG Wasm.Hoare Spec Generated.All Generated.Vertical Proofs.VerticalCore

/-! ### Decoded Bytecode & Hoare Triples for `$subst_next_epoch` (80), `$subst_cache_get` (81), `$subst_cache_put` (82) -/

theorem decode_spec_80 :
    Decode.decodeBody spec_80.rawBytes = some ⟨1,
      [.globalGet 21, .i32Const 1, .i32Add, .localSet 0,
       .localGet 0, .i32Eqz, .ifElse .empty [.i32Const 1, .localSet 0] [],
       .localGet 0, .globalSet 21, .localGet 0]⟩ := rfl

def nextEpochVal (cur : UInt32) : UInt32 :=
  if cur + 1 == 0 then 1 else cur + 1

/-- **Hoare Triple (`$subst_next_epoch` 80)**: Bumps `g 21` (skipping 0) with zero memory writes. -/
theorem subst_next_epoch_triple (env : ModuleEnv) (g : Nat → UInt32) (m : ByteMem) :
    WasmTriple env
      (fun st => st = ⟨initLocals [], g, m, []⟩)
      [.globalGet 21, .i32Const 1, .i32Add, .localSet 0,
       .localGet 0, .i32Eqz, .ifElse .empty [.i32Const 1, .localSet 0] [],
       .localGet 0, .globalSet 21, .localGet 0]
      (FuncPost (fun st' =>
        st'.stack = [nextEpochVal (g 21)] ∧
        st'.globals = setAt g 21 (nextEpochVal (g 21)) ∧
        st'.mem = m)) := by
  rintro _ rfl; unfold FuncPost nextEpochVal
  by_cases hz : g 21 + 1 == 0
  · apply wp_globalGet; apply wp_i32Const; apply wp_i32Add; apply wp_localSet
    apply wp_localGet; apply wp_i32Eqz
    apply wp_ifElse_true (by simp [setAt, hz, Wasm.boolToU32])
    wasm_vcg; simp [setAt, hz]
  · apply wp_globalGet; apply wp_i32Const; apply wp_i32Add; apply wp_localSet
    apply wp_localGet; apply wp_i32Eqz
    apply wp_ifElse_false (by simp [setAt, hz, Wasm.boolToU32])
    wasm_vcg; simp [setAt, hz]

/-- Hash function used by `$subst_cache_get` (81) and `$subst_cache_put` (82). -/
def substCacheHash (e depth : UInt32) : UInt32 :=
  let h0 := e ^^^ (depth * 2654435761)
  let h1 := (h0 ^^^ (h0 >>> 16)) * 2246822507
  h1 ^^^ (h1 >>> 13)

def substCacheSlotAddr (e depth : UInt32) : UInt32 :=
  (939524096 : UInt32) + (((substCacheHash e depth) &&& 4095) <<< 4)

private theorem substCacheSlotAddr_toNat (e depth : UInt32) :
    (substCacheSlotAddr e depth).toNat = 0x38000000 + ((substCacheHash e depth) &&& 4095).toNat * 16 ∧
    ((substCacheHash e depth) &&& 4095).toNat < 4096 := by
  have hlt : ((substCacheHash e depth) &&& 4095).toNat < 4096 := by
    rw [UInt32.toNat_and]
    have hle := Nat.and_le_right (n := (substCacheHash e depth).toNat) (m := (4095 : UInt32).toNat)
    have h4095 : (4095 : UInt32).toNat = 4095 := rfl; omega
  have hsh : (((substCacheHash e depth) &&& 4095) <<< 4).toNat = ((substCacheHash e depth) &&& 4095).toNat * 16 := by
    rw [UInt32.toNat_shiftLeft]; have : (4 : UInt32).toNat % 32 = 4 := by decide
    rw [this, Nat.shiftLeft_eq]; omega
  refine ⟨?_, hlt⟩
  unfold substCacheSlotAddr
  rw [UInt32.toNat_add, hsh]; simp only [UInt32.toNat_ofNat]; omega

theorem decode_spec_81 :
    Decode.decodeBody spec_81.rawBytes = some ⟨2,
      [.localGet 0, .localGet 1, .i32Const 2654435761, .i32Mul, .i32Xor, .localSet 3,
       .localGet 3, .localGet 3, .i32Const 16, .i32ShrU, .i32Xor, .i32Const 2246822507, .i32Mul, .localSet 3,
       .localGet 3, .localGet 3, .i32Const 13, .i32ShrU, .i32Xor, .localSet 3,
       .i32Const 939524096, .localGet 3, .i32Const 4095, .i32And, .i32Const 4, .i32Shl, .i32Add, .localSet 4,
       .localGet 4, .i32Load 2 12, .localGet 2, .i32Eq,
       .localGet 4, .i32Load 2 0, .localGet 0, .i32Eq,
       .localGet 4, .i32Load 2 4, .localGet 1, .i32Eq,
       .i32And, .i32And,
       .ifElse .empty [.localGet 4, .i32Load 2 8, .ret] [],
       .i32Const 0]⟩ := rfl

theorem decode_spec_82 :
    Decode.decodeBody spec_82.rawBytes = some ⟨2,
      [.localGet 0, .localGet 1, .i32Const 2654435761, .i32Mul, .i32Xor, .localSet 4,
       .localGet 4, .localGet 4, .i32Const 16, .i32ShrU, .i32Xor, .i32Const 2246822507, .i32Mul, .localSet 4,
       .localGet 4, .localGet 4, .i32Const 13, .i32ShrU, .i32Xor, .localSet 4,
       .i32Const 939524096, .localGet 4, .i32Const 4095, .i32And, .i32Const 4, .i32Shl, .i32Add, .localSet 5,
       .localGet 5, .localGet 0, .i32Store 2 0,
       .localGet 5, .localGet 1, .i32Store 2 4,
       .localGet 5, .localGet 2, .i32Store 2 8,
       .localGet 5, .localGet 3, .i32Store 2 12]⟩ := rfl

private theorem wp_subst_cache_hash_step {env : ModuleEnv} {Q}
    {loc : Nat → UInt32} {g : Nat → UInt32} {m : ByteMem} {idx : Nat} {e depth : UInt32} {tail : List Instr}
    (h0 : loc 0 = e) (h1 : loc 1 = depth) (hidx0 : idx ≠ 0) (hidx1 : idx ≠ 1)
    (hRest : ∀ loc' : Nat → UInt32,
      (∀ k, k ≠ idx → loc' k = loc k) →
      loc' idx = substCacheHash e depth →
      WasmWP env tail ⟨loc', g, m, []⟩ Q) :
    WasmWP env
      ([.localGet 0, .localGet 1, .i32Const 2654435761, .i32Mul, .i32Xor, .localSet idx,
        .localGet idx, .localGet idx, .i32Const 16, .i32ShrU, .i32Xor, .i32Const 2246822507, .i32Mul, .localSet idx,
        .localGet idx, .localGet idx, .i32Const 13, .i32ShrU, .i32Xor, .localSet idx] ++ tail)
      ⟨loc, g, m, []⟩ Q := by
  have h16 : (16 : UInt32) &&& 31 = 16 := by decide
  have h13 : (13 : UInt32) &&& 31 = 13 := by decide
  have step1 : ∀ (loc1 : Nat → UInt32), (∀ k, k ≠ idx → loc1 k = loc k) →
      loc1 idx = e ^^^ (depth * 2654435761) →
      WasmWP env
        ([.localGet idx, .localGet idx, .i32Const 16, .i32ShrU, .i32Xor, .i32Const 2246822507, .i32Mul, .localSet idx,
          .localGet idx, .localGet idx, .i32Const 13, .i32ShrU, .i32Xor, .localSet idx] ++ tail)
        ⟨loc1, g, m, []⟩ Q := by
    intro loc1 h1k h1v
    have step2 : ∀ (loc2 : Nat → UInt32), (∀ k, k ≠ idx → loc2 k = loc k) →
        loc2 idx = ((e ^^^ (depth * 2654435761)) ^^^ ((e ^^^ (depth * 2654435761)) >>> (16 : UInt32))) * (2246822507 : UInt32) →
        WasmWP env
          ([.localGet idx, .localGet idx, .i32Const 13, .i32ShrU, .i32Xor, .localSet idx] ++ tail)
          ⟨loc2, g, m, []⟩ Q := by
      intro loc2 h2k h2v
      dsimp only [List.cons_append, List.nil_append]
      apply wp_localGet; apply wp_localGet; apply wp_i32Const; apply wp_i32ShrU; apply wp_i32Xor; apply wp_localSet
      exact hRest _ (fun k hk => by simp [setAt, hk, h2k k hk]) (by simp [setAt, h2v, h13, substCacheHash])
    dsimp only [List.cons_append, List.nil_append]
    apply wp_localGet; apply wp_localGet; apply wp_i32Const; apply wp_i32ShrU; apply wp_i32Xor
    apply wp_i32Const; apply wp_i32Mul; apply wp_localSet
    exact step2 _ (fun k hk => by simp [setAt, hk, h1k k hk]) (by simp [setAt, h1v, h16])
  dsimp only [List.cons_append, List.nil_append]
  apply wp_localGet; apply wp_localGet; apply wp_i32Const; apply wp_i32Mul; apply wp_i32Xor; apply wp_localSet
  exact step1 _ (fun k hk => by simp [setAt, hk]) (by simp [setAt, h0, h1])

/-- **Hoare Triple (`$subst_cache_get` 81)**: Reads L2 Subst Cache slot; on hit under `SubstCacheValid`,
    returns a valid `res` denoting `f (A.denoteExpr e) depth.toNat` with zero memory writes. -/
theorem subst_cache_get_triple {m g envV lctx} (A : ArenaValid m g envV lctx)
    (e depth epoch : UInt32) {f : VExpr → Nat → VExpr}
    (heV : A.exprValid e) (hSC : SubstCacheValid A epoch f) :
    let addr := substCacheSlotAddr e depth
    let hit := (m.read32 (addr + 12) == epoch) && (m.read32 addr == e) && (m.read32 (addr + 4) == depth)
    let out := if hit then m.read32 (addr + 8) else 0
    WasmTriple allKernelEnv
      (fun st => st = ⟨initLocals [e, depth, epoch], g, m, []⟩)
      [.localGet 0, .localGet 1, .i32Const 2654435761, .i32Mul, .i32Xor, .localSet 3,
       .localGet 3, .localGet 3, .i32Const 16, .i32ShrU, .i32Xor, .i32Const 2246822507, .i32Mul, .localSet 3,
       .localGet 3, .localGet 3, .i32Const 13, .i32ShrU, .i32Xor, .localSet 3,
       .i32Const 939524096, .localGet 3, .i32Const 4095, .i32And, .i32Const 4, .i32Shl, .i32Add, .localSet 4,
       .localGet 4, .i32Load 2 12, .localGet 2, .i32Eq,
       .localGet 4, .i32Load 2 0, .localGet 0, .i32Eq,
       .localGet 4, .i32Load 2 4, .localGet 1, .i32Eq,
       .i32And, .i32And,
       .ifElse .empty [.localGet 4, .i32Load 2 8, .ret] [],
       .i32Const 0]
      (FuncPost (fun st' =>
        st'.stack = [out] ∧ st'.globals = g ∧ st'.mem = m ∧
        (out ≠ 0 → A.exprValid out ∧ A.denoteExpr out = f (A.denoteExpr e) depth.toNat))) := by
  have hmem := A.mem_size
  have ⟨hAddr, hSlotLt⟩ := substCacheSlotAddr_toNat e depth
  have hBnd : ∀ off : UInt32, off.toNat ≤ 12 →
      (substCacheSlotAddr e depth).toNat + off.toNat < 2 ^ 32 ∧
      (substCacheSlotAddr e depth).toNat + off.toNat + 4 ≤ m.sizeBytes := by
    intro off hoff; rw [hAddr]; unfold Kernel.memSizeBytes at hmem; omega
  have h4 : (4 : UInt32) &&& 31 = 4 := by decide
  have hSlotEq : substCacheSlotAddr e depth =
      (0x38000000 : UInt32) + UInt32.ofNat (((substCacheHash e depth) &&& 4095).toNat * 16) := by
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (substCacheSlotAddr e depth).toNat = ((0x38000000 : UInt32) + UInt32.ofNat (((substCacheHash e depth) &&& 4095).toNat * 16)).toNat
    have hOf : (UInt32.ofNat (((substCacheHash e depth) &&& 4095).toNat * 16)).toNat = ((substCacheHash e depth) &&& 4095).toNat * 16 := by
      simp only [UInt32.toNat_ofNat']; omega
    rw [hAddr, UInt32.toNat_add, hOf]
    have : (0x38000000 : UInt32).toNat = 0x38000000 := rfl; rw [this]; omega
  dsimp only; rintro _ rfl; unfold FuncPost
  apply wp_subst_cache_hash_step (idx := 3) (e := e) (depth := depth) (by simp [initLocals]) (by simp [initLocals]) (by decide) (by decide)
  intro loc1 h1k h1v
  have hl0 : loc1 0 = e := by rw [h1k 0 (by decide)]; rfl
  have hl1 : loc1 1 = depth := by rw [h1k 1 (by decide)]; rfl
  have hl2 : loc1 2 = epoch := by rw [h1k 2 (by decide)]; rfl
  apply wp_i32Const; apply wp_localGet; apply wp_i32Const; apply wp_i32And; apply wp_i32Const; apply wp_i32Shl
  apply wp_i32Add; apply wp_localSet
  have hLoc4 : setAt loc1 4 ((939524096 : UInt32) + ((loc1 3 &&& 4095) <<< (4 &&& 31))) 4 = substCacheSlotAddr e depth := by
    simp [setAt, h1v, h4, substCacheSlotAddr]
  apply wp_localGet
  apply Wasm.VCG.wp_i32Load_add (by rw [hLoc4]; exact (hBnd 12 (by decide)).1) (by rw [hLoc4]; exact (hBnd 12 (by decide)).2)
  apply wp_localGet; apply wp_i32Eq
  apply wp_localGet
  apply Wasm.VCG.wp_i32Load_add (by rw [hLoc4]; exact (hBnd 0 (by decide)).1) (by rw [hLoc4]; exact (hBnd 0 (by decide)).2)
  apply wp_localGet; apply wp_i32Eq
  apply wp_localGet
  apply Wasm.VCG.wp_i32Load_add (by rw [hLoc4]; exact (hBnd 4 (by decide)).1) (by rw [hLoc4]; exact (hBnd 4 (by decide)).2)
  apply wp_localGet; apply wp_i32Eq
  apply wp_i32And; apply wp_i32And
  by_cases hHit : ((m.read32 (substCacheSlotAddr e depth + 12) == epoch) &&
      (m.read32 (substCacheSlotAddr e depth) == e) &&
      (m.read32 (substCacheSlotAddr e depth + 4) == depth)) = true
  · simp only [Bool.and_eq_true, beq_iff_eq] at hHit
    obtain ⟨⟨hEpEq, hEEq⟩, hDEq⟩ := hHit
    apply wp_ifElse_true
    · rw [hLoc4]; simp [setAt, hl0, hl1, hl2, hEpEq, hEEq, hDEq, Wasm.boolToU32, UInt32.add_zero]
    apply wp_localGet
    apply Wasm.VCG.wp_i32Load_add (by rw [hLoc4]; exact (hBnd 8 (by decide)).1) (by rw [hLoc4]; exact (hBnd 8 (by decide)).2)
    apply wp_ret
    refine ⟨Or.inr rfl, by rw [hLoc4]; simp [hEpEq, hEEq, hDEq], rfl, rfl, fun _ => ?_⟩
    have hHitTrue : ((m.read32 (substCacheSlotAddr e depth + 12) == epoch) &&
        (m.read32 (substCacheSlotAddr e depth) == e) &&
        (m.read32 (substCacheSlotAddr e depth + 4) == depth)) = true := by
      simp [hEpEq, hEEq, hDEq]
    simp only [hHitTrue, ↓reduceIte]
    rw [hSlotEq] at hEpEq hEEq hDEq ⊢
    have hres := hSC _ hSlotLt hEpEq (by rw [hEEq]; exact heV)
    rw [hEEq, hDEq] at hres
    exact hres
  · have hMiss : ((m.read32 (substCacheSlotAddr e depth + 12) == epoch) &&
        (m.read32 (substCacheSlotAddr e depth) == e) &&
        (m.read32 (substCacheSlotAddr e depth + 4) == depth)) = false :=
      Bool.eq_false_iff.mpr hHit
    apply wp_ifElse_false
    · rw [hLoc4]
      cases h1 : (m.read32 (substCacheSlotAddr e depth + 12) == epoch) <;>
      cases h2 : (m.read32 (substCacheSlotAddr e depth) == e) <;>
      cases h3 : (m.read32 (substCacheSlotAddr e depth + 4) == depth) <;>
      simp [setAt, hl0, hl1, hl2, Wasm.boolToU32, UInt32.add_zero, h1, h2, h3] at hMiss ⊢
    apply wp_nil; apply wp_i32Const; apply wp_nil
    simp [hMiss]

private theorem wp_subst_cache_put_addr {env : ModuleEnv} {Q}
    (e depth res epoch : UInt32) (g : Nat → UInt32) (m : ByteMem)
    (hRest : ∀ loc : Nat → UInt32,
      loc 0 = e → loc 1 = depth → loc 2 = res → loc 3 = epoch →
      loc 5 = substCacheSlotAddr e depth →
      WasmWP env
        [.localGet 5, .localGet 0, .i32Store 2 0,
         .localGet 5, .localGet 1, .i32Store 2 4,
         .localGet 5, .localGet 2, .i32Store 2 8,
         .localGet 5, .localGet 3, .i32Store 2 12]
        ⟨loc, g, m, []⟩ Q) :
    WasmWP env
      [.localGet 0, .localGet 1, .i32Const 2654435761, .i32Mul, .i32Xor, .localSet 4,
       .localGet 4, .localGet 4, .i32Const 16, .i32ShrU, .i32Xor, .i32Const 2246822507, .i32Mul, .localSet 4,
       .localGet 4, .localGet 4, .i32Const 13, .i32ShrU, .i32Xor, .localSet 4,
       .i32Const 939524096, .localGet 4, .i32Const 4095, .i32And, .i32Const 4, .i32Shl, .i32Add, .localSet 5,
       .localGet 5, .localGet 0, .i32Store 2 0,
       .localGet 5, .localGet 1, .i32Store 2 4,
       .localGet 5, .localGet 2, .i32Store 2 8,
       .localGet 5, .localGet 3, .i32Store 2 12]
      ⟨initLocals [e, depth, res, epoch], g, m, []⟩ Q := by
  have h4 : (4 : UInt32) &&& 31 = 4 := by decide
  apply wp_subst_cache_hash_step (idx := 4) (e := e) (depth := depth) (by simp [initLocals]) (by simp [initLocals]) (by decide) (by decide)
  intro loc1 h1k h1v
  apply wp_i32Const; apply wp_localGet; apply wp_i32Const; apply wp_i32And; apply wp_i32Const; apply wp_i32Shl
  apply wp_i32Add; apply wp_localSet
  exact hRest _
    (by simp [setAt, h1k 0 (by decide), initLocals])
    (by simp [setAt, h1k 1 (by decide), initLocals])
    (by simp [setAt, h1k 2 (by decide), initLocals])
    (by simp [setAt, h1k 3 (by decide), initLocals])
    (by simp [setAt, h1v, h4, substCacheSlotAddr])

/-- **Hoare Triple (`$subst_cache_put` 82)**: Writes `[e, depth, res, epoch]` to L2 Subst Cache,
    modifies ONLY `SubstCacheModRegion`, and preserves `SubstCacheValid`. -/
theorem subst_cache_put_triple {m g envV lctx} (A : ArenaValid m g envV lctx)
    (e depth res epoch : UInt32) {f : VExpr → Nat → VExpr}
    (heV : A.exprValid e) (hresV : A.exprValid res)
    (hresDen : A.denoteExpr res = f (A.denoteExpr e) depth.toNat)
    (hSC : SubstCacheValid A epoch f) :
    WasmTriple allKernelEnv
      (fun st => st = ⟨initLocals [e, depth, res, epoch], g, m, []⟩)
      [.localGet 0, .localGet 1, .i32Const 2654435761, .i32Mul, .i32Xor, .localSet 4,
       .localGet 4, .localGet 4, .i32Const 16, .i32ShrU, .i32Xor, .i32Const 2246822507, .i32Mul, .localSet 4,
       .localGet 4, .localGet 4, .i32Const 13, .i32ShrU, .i32Xor, .localSet 4,
       .i32Const 939524096, .localGet 4, .i32Const 4095, .i32And, .i32Const 4, .i32Shl, .i32Add, .localSet 5,
       .localGet 5, .localGet 0, .i32Store 2 0,
       .localGet 5, .localGet 1, .i32Store 2 4,
       .localGet 5, .localGet 2, .i32Store 2 8,
       .localGet 5, .localGet 3, .i32Store 2 12]
      (FuncPost (fun st' =>
        st'.stack = [] ∧ st'.globals = g ∧
        Modifies SubstCacheModRegion (fun _ => False) ⟨initLocals [e, depth, res, epoch], g, m, []⟩ st' ∧
        (∀ A' : ArenaValid st'.mem g envV lctx,
          A'.exprValid = A.exprValid → A'.denoteExpr = A.denoteExpr →
          A'.lvlValid = A.lvlValid → A'.denoteLevel = A.denoteLevel →
          SubstCacheValid A' epoch f))) := by
  have hmem := A.mem_size
  have ⟨hAddr, hSlotLt⟩ := substCacheSlotAddr_toNat e depth
  let slot := ((substCacheHash e depth) &&& 4095).toNat
  have hSlotEq : substCacheSlotAddr e depth =
      (0x38000000 : UInt32) + UInt32.ofNat (slot * 16) := by
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (substCacheSlotAddr e depth).toNat = ((0x38000000 : UInt32) + UInt32.ofNat (slot * 16)).toNat
    have hOf : (UInt32.ofNat (slot * 16)).toNat = slot * 16 := by
      simp only [UInt32.toNat_ofNat']; omega
    rw [hAddr, UInt32.toNat_add, hOf]
    have : (0x38000000 : UInt32).toNat = 0x38000000 := rfl; rw [this]; omega
  rintro _ rfl; unfold FuncPost
  apply wp_subst_cache_put_addr e depth res epoch g m
  intro loc hl0 hl1 hl2 hl3 hl5
  refine wp_four_stores_32 (tail := []) hl5 hl0 hl1 hl2 hl3
    (by rw [hAddr]; unfold Kernel.memSizeBytes at hmem; omega)
    (by rw [hAddr]; omega) (by rw [hAddr]; unfold Kernel.memSizeBytes at hmem; omega)
    (by rw [hAddr]; omega) (by rw [hAddr]; unfold Kernel.memSizeBytes at hmem; omega)
    (by rw [hAddr]; omega) (by rw [hAddr]; unfold Kernel.memSizeBytes at hmem; omega) ?_
  intro m1 m2 m3 m4 hm1 hm2 hm3 hm4
  apply wp_nil
  obtain ⟨hsz4, hNotSC, hSlot0, hSlot4, hSlot8, hOther⟩ :=
    four_stores_subst_cache hmem hSlotLt hAddr hSlotEq hm1 hm2 hm3 hm4
  refine ⟨Or.inl rfl, rfl, rfl, ⟨hsz4, hNotSC, fun _ _ => rfl⟩, ?_⟩
  intro A' hVeq hDeq hLveq hLdeq
  exact SubstCacheValid.of_write
    ⟨fun x hx => ⟨by rw [hVeq]; exact hx, by rw [hDeq]⟩, hLveq, hLdeq⟩
    hSC hSlotLt (by rw [hVeq]; exact heV) (by rw [hVeq]; exact hresV)
    (by rw [hDeq]; exact hresDen)
    hSlot0 hSlot4 hSlot8 hOther
    (fun _ _ _ _ h => by rw [← hVeq]; exact h)


end Proofs.SubstRec
