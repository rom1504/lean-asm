import Proofs.SubstAbstract.Decode

/-!
  `Proofs.SubstAbstract.AppLamForall` — Constructor Case Proofs for `$r2_abstract_range_rec` (func 135):
  non-FVar leaf nodes, `App` (4), `Lam` (5), and `ForallE` (6).
-/

namespace Proofs.SubstAbstract

open Wasm Wasm.VCG Wasm.Hoare Spec Generated.All Generated.Vertical
open Proofs.VerticalCore Proofs.SubstRec

/-- Case helper for non-FVar leaf nodes (`bvar`, `sort`, `const`, `litNat`, `litStr`). -/
theorem r2_abs_case_leaf
    {env : ModuleEnv} {envV : VEnv} {lctx : VLctx}
    {roBase : UInt32} {roLen : Nat}
    (C : SubstCtorContract env envV lctx roBase roLen)
    {m g} (A : ArenaValid m g envV lctx) (e fvarBase n depth epoch : UInt32)
    (loc : Nat → UInt32)
    (hl0 : loc 0 = e) (hl6 : loc 6 = m.read32 (exprAddr e))
    (hInv : C.inv A)
    (hSC : SubstCacheValid A epoch (fun ex d => abstractRangeAt fvarBase.toNat n.toNat d ex))
    (heV : A.exprValid e)
    (hTagVal : m.read32 (exprAddr e) = 0 ∨ m.read32 (exprAddr e) = 2 ∨ m.read32 (exprAddr e) = 3 ∨
               m.read32 (exprAddr e) = 8 ∨ m.read32 (exprAddr e) = 9)
    (hId : abstractRangeAt fvarBase.toNat n.toNat depth.toNat (A.denoteExpr e) = A.denoteExpr e) :
    WasmWP env r2AbstractRangeRecBlock ⟨loc, g, m, []⟩ (R2AbsBlockCont C A e fvarBase n depth epoch) := by
  unfold r2AbstractRangeRecBlock
  apply wp_localGet; apply wp_i32Const; apply wp_i32Eq
  apply wp_ifElse_false (by rcases hTagVal with h | h | h | h | h <;> simp [hl6, h, Wasm.boolToU32])
  apply wp_nil; apply wp_localGet; apply wp_i32Const; apply wp_i32Eq
  apply wp_localGet; apply wp_i32Const; apply wp_i32Eq; apply wp_i32Or
  apply wp_ifElse_false (by rcases hTagVal with h | h | h | h | h <;> simp [hl6, h, Wasm.boolToU32])
  apply wp_nil; apply wp_localGet; apply wp_i32Const; apply wp_i32Eq
  apply wp_ifElse_false (by rcases hTagVal with h | h | h | h | h <;> simp [hl6, h, Wasm.boolToU32])
  apply wp_nil; apply wp_localGet; apply wp_i32Const; apply wp_i32Eq
  apply wp_ifElse_false (by rcases hTagVal with h | h | h | h | h <;> simp [hl6, h, Wasm.boolToU32])
  apply wp_nil; apply wp_localGet; apply wp_i32Const; apply wp_i32Eq
  apply wp_ifElse_false (by rcases hTagVal with h | h | h | h | h <;> simp [hl6, h, Wasm.boolToU32])
  apply wp_nil; apply wp_localGet; apply wp_ret
  refine ⟨Or.inr rfl, e, by simp [hl0], A, hInv, ArenaExt.refl A, hSC, fun _ _ _ => rfl, heV, hId.symm⟩

set_option maxRecDepth 8192 in
/-- Case helper for `VExpr.app`. -/
theorem r2_abs_case_app
    {env : ModuleEnv} {envV : VEnv} {lctx : VLctx}
    {roBase : UInt32} {roLen : Nat}
    (C : SubstCtorContract env envV lctx roBase roLen)
    (hEnv135 : env FuncId.r2_abstract_range_rec = some spec_135)
    (hRoDisj : roBase.toNat + roLen * 4 ≤ 0x38000000 ∨ 0x38010000 ≤ roBase.toNat)
    {bound : Nat} {m g} (A : ArenaValid m g envV lctx) (e fvarBase n depth epoch : UInt32)
    (loc : Nat → UInt32)
    (hl0 : loc 0 = e) (hl1 : loc 1 = fvarBase) (hl2 : loc 2 = n) (hl3 : loc 3 = depth)
    (hl4 : loc 4 = epoch) (hl5 : loc 5 = exprAddr e) (hl6 : loc 6 = m.read32 (exprAddr e))
    (hl16 : loc 16 = r2CacheAddr e depth)
    {fnV argV : VExpr} (hDen : A.denoteExpr e = .app fnV argV)
    (hBnd : sizeOf (A.denoteExpr e) ≤ bound + 1)
    (hDepthBnd : depth.toNat + sizeOf (A.denoteExpr e) + n.toNat < 2 ^ 32)
    (hInv : C.inv A)
    (hSC : SubstCacheValid A epoch (fun ex d => abstractRangeAt fvarBase.toNat n.toNat d ex))
    (heV : A.exprValid e)
    (ih : ∀ {m' g'} (A' : ArenaValid m' g' envV lctx) (e' depth' : UInt32),
      sizeOf (A'.denoteExpr e') ≤ bound →
      depth'.toNat + sizeOf (A'.denoteExpr e') + n.toNat < 2 ^ 32 →
      C.inv A' →
      SubstCacheValid A' epoch (fun ex d => abstractRangeAt fvarBase.toNat n.toNat d ex) →
      A'.exprValid e' →
      WasmTriple env
        (fun st => st = ⟨initLocals [e', fvarBase, n, depth', epoch], g', m', []⟩)
        r2AbstractRangeRecInstrs
        (R2AbsPost C A' e' fvarBase n depth' epoch)) :
    WasmWP env r2AbstractRangeRecBlock ⟨loc, g, m, []⟩ (R2AbsBlockCont C A e fvarBase n depth epoch) := by
  have heLt := A.expr_valid_lt e heV
  have hmem := A.mem_size
  have hns := A.expr_node_spec e heV
  simp only [hDen] at hns hBnd hDepthBnd
  obtain ⟨hTag4, hfnV, hfnD, hargV, hargD⟩ := hns
  have ⟨hszF, hszA⟩ := sizeOf_app_lt fnV argV
  let fnId := m.read32 (exprAddr e + 4)
  let argId := m.read32 (exprAddr e + 8)
  unfold r2AbstractRangeRecBlock
  apply wp_localGet; apply wp_i32Const; apply wp_i32Eq
  apply wp_ifElse_true (by simp [hl6, hTag4, Wasm.boolToU32])
  apply wp_localGet
  apply Wasm.VCG.wp_i32Load_add (by rw [hl5]; exact (exprAddr_off_bnd hmem heLt 4 (by decide)).1)
    (by rw [hl5]; exact (exprAddr_off_bnd hmem heLt 4 (by decide)).2)
  apply wp_localSet; apply wp_localGet
  apply Wasm.VCG.wp_i32Load_add (by simp [setAt, hl5]; exact (exprAddr_off_bnd hmem heLt 8 (by decide)).1)
    (by simp [setAt, hl5]; exact (exprAddr_off_bnd hmem heLt 8 (by decide)).2)
  apply wp_localSet
  -- Child 1: fnId
  apply wp_r2_abstract_pruned_child C hEnv135 A (child := fnId) (fvarBase := fvarBase) (n := n)
    (depth := depth) (epoch := epoch) (cIdx := 7) (dIdx := 3)
    (by simp [setAt, hl1]) (by simp [setAt, hl2]) (by simp [setAt, hl3]) (by simp [setAt, hl4])
    (by simp [setAt, hl5, fnId]) hInv hSC hfnV
    (ih A fnId depth (by rw [hfnD]; omega) (by rw [hfnD]; omega) hInv hSC hfnV)
  intro fn' g1 m1 A1 hInv1 hExt1 hSC1 hBuf1 hfn'V hfn'D
  have ⟨hargV1, hargD1⟩ := hExt1.1 argId hargV
  apply wp_localSet
  -- Child 2: argId
  apply wp_r2_abstract_pruned_child C hEnv135 A1 (child := argId) (fvarBase := fvarBase) (n := n)
    (depth := depth) (epoch := epoch) (cIdx := 8) (dIdx := 3)
    (by simp [setAt, hl1]) (by simp [setAt, hl2]) (by simp [setAt, hl3]) (by simp [setAt, hl4])
    (by simp [setAt, hl5, argId]) hInv1 hSC1 hargV1
    (ih A1 argId depth (by rw [hargD1, hargD]; omega) (by rw [hargD1, hargD]; omega) hInv1 hSC1 hargV1)
  intro arg' g2 m2 A2 hInv2 hExt12 hSC2 hBuf12 harg'V harg'D
  have hExt2 : ArenaExt A A2 := ArenaExt.trans hExt1 hExt12
  have hBuf2 : BufPreserved m m2 roBase roLen := fun a ha1 ha2 => (hBuf1 a ha1 ha2).trans (hBuf12 a ha1 ha2)
  have ⟨heV2, heD2⟩ := hExt2.1 e heV
  have ⟨hfn'V2, hfn'D2⟩ := hExt12.1 fn' hfn'V
  apply wp_localSet; apply wp_localGet; apply wp_localGet; apply wp_i32Eq
  apply wp_localGet; apply wp_localGet; apply wp_i32Eq; apply wp_i32And
  by_cases hUnch : fn' = fnId ∧ arg' = argId
  · obtain ⟨rfl, rfl⟩ := hUnch
    apply wp_ifElse_true (by simp [setAt, hl5, fnId, argId, Wasm.boolToU32])
    apply wp_localGet; apply wp_nil; apply wp_localSet; apply wp_br
    have hDenEq : A2.denoteExpr e = abstractRangeAt fvarBase.toNat n.toNat depth.toNat (A2.denoteExpr e) := by
      rw [heD2, hDen, abstractRangeAt]
      have h1 : abstractRangeAt fvarBase.toNat n.toNat depth.toNat fnV = fnV := by
        rw [← hfnD, ← hfn'D]; exact (hExt1.1 fnId hfnV).2
      have h2 : abstractRangeAt fvarBase.toNat n.toNat depth.toNat argV = argV := by
        rw [← hargD, ← hargD1, ← harg'D]; exact (hExt12.1 argId hargV1).2
      rw [h1, h2]
    unfold R2AbsBlockCont R2AbsPost; dsimp only; rw [← heD2]
    exact wp_r2_cache_put C hRoDisj (A0 := A) (A := A2) (e := e) (depth := depth) (res := e) (epoch := epoch)
      (f := fun ex d => abstractRangeAt fvarBase.toNat n.toNat d ex)
      (by simp [setAt, hl0]) (by simp [setAt, hl3]) (by simp [setAt, hl4])
      (by simp [setAt, hl0]) (by simp [setAt, hl16])
      hInv2 hExt2 hSC2 hBuf2 heV2 heV2 hDenEq
  · have hChg : (Wasm.boolToU32 (fn' == fnId) &&& Wasm.boolToU32 (arg' == argId) != 0) = false := by
      by_cases h1 : fn' = fnId <;> by_cases h2 : arg' = argId <;> simp [h1, h2, Wasm.boolToU32] at hUnch ⊢
    apply wp_ifElse_false (by simpa [setAt, hl5, fnId, argId] using hChg)
    apply wp_localGet; apply wp_localGet
    obtain ⟨fSpec, fb, hEnv70, hDec70, hPar70, hRes70, hTr70⟩ := C.mk_app_call A2 fn' arg' hInv2 hfn'V2 harg'V
    apply wp_call hEnv70 hDec70 (by rw [hPar70]; rfl) (hTr70 _ (by simp [setAt]))
    intro st3 ⟨res, hstk3, A3, hInv3, hExt23, hAgreeSC3, hBuf23, hresV, hresDen⟩
    refine ⟨[res], by rw [hstk3, hRes70]; rfl, ?_⟩
    apply wp_nil; apply wp_localSet; apply wp_br
    have hExt3 : ArenaExt A A3 := ArenaExt.trans hExt2 hExt23
    have hSC3 : SubstCacheValid A3 epoch (fun ex d => abstractRangeAt fvarBase.toNat n.toNat d ex) :=
      SubstCacheValid.of_disjoint_ext hExt23 hSC2 hAgreeSC3 (C.old_valid_of_cache A2 A3 hInv2 hInv3 hExt23 epoch)
    have hBuf3 : BufPreserved m st3.mem roBase roLen := fun a ha1 ha2 => (hBuf2 a ha1 ha2).trans (hBuf23 a ha1 ha2)
    have ⟨heV3, heD3⟩ := hExt3.1 e heV
    have hDenEq : A3.denoteExpr res = abstractRangeAt fvarBase.toNat n.toNat depth.toNat (A3.denoteExpr e) := by
      rw [hresDen, heD3, hDen, abstractRangeAt, hfn'D2, hfn'D, hfnD, harg'D, hargD1, hargD]
    unfold R2AbsBlockCont R2AbsPost; dsimp only; rw [← heD3]
    exact wp_r2_cache_put C hRoDisj (A0 := A) (A := A3) (e := e) (depth := depth) (res := res) (epoch := epoch)
      (f := fun ex d => abstractRangeAt fvarBase.toNat n.toNat d ex)
      (by simp [setAt, hl0]) (by simp [setAt, hl3]) (by simp [setAt, hl4])
      (by simp [setAt]) (by simp [setAt, hl16])
      hInv3 hExt3 hSC3 hBuf3 heV3 hresV hDenEq

set_option maxRecDepth 8192 in
/-- Case helper for `VExpr.lam`. -/
theorem r2_abs_case_lam
    {env : ModuleEnv} {envV : VEnv} {lctx : VLctx}
    {roBase : UInt32} {roLen : Nat}
    (C : SubstCtorContract env envV lctx roBase roLen)
    (hEnv135 : env FuncId.r2_abstract_range_rec = some spec_135)
    (hRoDisj : roBase.toNat + roLen * 4 ≤ 0x38000000 ∨ 0x38010000 ≤ roBase.toNat)
    {bound : Nat} {m g} (A : ArenaValid m g envV lctx) (e fvarBase n depth epoch : UInt32)
    (loc : Nat → UInt32)
    (hl0 : loc 0 = e) (hl1 : loc 1 = fvarBase) (hl2 : loc 2 = n) (hl3 : loc 3 = depth)
    (hl4 : loc 4 = epoch) (hl5 : loc 5 = exprAddr e) (hl6 : loc 6 = m.read32 (exprAddr e))
    (hl16 : loc 16 = r2CacheAddr e depth)
    {nm : UInt32} {tyV bdV : VExpr} {bi : UInt32} (hDen : A.denoteExpr e = .lam nm tyV bdV bi)
    (hBnd : sizeOf (A.denoteExpr e) ≤ bound + 1)
    (hDepthBnd : depth.toNat + sizeOf (A.denoteExpr e) + n.toNat < 2 ^ 32)
    (hInv : C.inv A)
    (hSC : SubstCacheValid A epoch (fun ex d => abstractRangeAt fvarBase.toNat n.toNat d ex))
    (heV : A.exprValid e)
    (ih : ∀ {m' g'} (A' : ArenaValid m' g' envV lctx) (e' depth' : UInt32),
      sizeOf (A'.denoteExpr e') ≤ bound →
      depth'.toNat + sizeOf (A'.denoteExpr e') + n.toNat < 2 ^ 32 →
      C.inv A' →
      SubstCacheValid A' epoch (fun ex d => abstractRangeAt fvarBase.toNat n.toNat d ex) →
      A'.exprValid e' →
      WasmTriple env
        (fun st => st = ⟨initLocals [e', fvarBase, n, depth', epoch], g', m', []⟩)
        r2AbstractRangeRecInstrs
        (R2AbsPost C A' e' fvarBase n depth' epoch)) :
    WasmWP env r2AbstractRangeRecBlock ⟨loc, g, m, []⟩ (R2AbsBlockCont C A e fvarBase n depth epoch) := by
  have heLt := A.expr_valid_lt e heV
  have hmem := A.mem_size
  have hns := A.expr_node_spec e heV
  simp only [hDen] at hns hBnd hDepthBnd
  obtain ⟨hTag5, hNmEq, htyV, htyD, hbdV, hbdD, hBiEq⟩ := hns
  have ⟨hszT, hszB⟩ := sizeOf_lam_lt nm tyV bdV bi
  let tyId := m.read32 (exprAddr e + 8)
  let bdId := m.read32 (exprAddr e + 12)
  have hD1 : (depth + 1).toNat = depth.toNat + 1 := by
    rw [UInt32.toNat_add]; have : (1 : UInt32).toNat = 1 := rfl; rw [this]; omega
  unfold r2AbstractRangeRecBlock
  apply wp_localGet; apply wp_i32Const; apply wp_i32Eq
  apply wp_ifElse_false (by simp [hl6, hTag5, Wasm.boolToU32])
  apply wp_nil; apply wp_localGet; apply wp_i32Const; apply wp_i32Eq
  apply wp_localGet; apply wp_i32Const; apply wp_i32Eq; apply wp_i32Or
  apply wp_ifElse_true (by simp [hl6, hTag5, Wasm.boolToU32])
  apply wp_localGet
  apply Wasm.VCG.wp_i32Load_add (by rw [hl5]; exact (exprAddr_off_bnd hmem heLt 8 (by decide)).1)
    (by rw [hl5]; exact (exprAddr_off_bnd hmem heLt 8 (by decide)).2)
  apply wp_localSet; apply wp_localGet
  apply Wasm.VCG.wp_i32Load_add (by simp [setAt, hl5]; exact (exprAddr_off_bnd hmem heLt 12 (by decide)).1)
    (by simp [setAt, hl5]; exact (exprAddr_off_bnd hmem heLt 12 (by decide)).2)
  apply wp_localSet
  apply wp_localGet; apply wp_i32Const; apply wp_i32Add; apply wp_localSet
  -- Child 1: tyId at depth
  apply wp_r2_abstract_pruned_child C hEnv135 A (child := tyId) (fvarBase := fvarBase) (n := n)
    (depth := depth) (epoch := epoch) (cIdx := 8) (dIdx := 3)
    (by simp [setAt, hl1]) (by simp [setAt, hl2]) (by simp [setAt, hl3]) (by simp [setAt, hl4])
    (by simp [setAt, hl5, tyId]) hInv hSC htyV
    (ih A tyId depth (by rw [htyD]; omega) (by rw [htyD]; omega) hInv hSC htyV)
  intro ty' g1 m1 A1 hInv1 hExt1 hSC1 hBuf1 hty'V hty'D
  have ⟨hbdV1, hbdD1⟩ := hExt1.1 bdId hbdV
  apply wp_localSet
  -- Child 2: bdId at depth + 1
  apply wp_r2_abstract_pruned_child C hEnv135 A1 (child := bdId) (fvarBase := fvarBase) (n := n)
    (depth := depth + 1) (epoch := epoch) (cIdx := 9) (dIdx := 14)
    (by simp [setAt, hl1]) (by simp [setAt, hl2]) (by simp [setAt, hl3]) (by simp [setAt, hl4])
    (by simp [setAt, hl5, bdId]) hInv1 hSC1 hbdV1
    (ih A1 bdId (depth + 1) (by rw [hbdD1, hbdD]; omega) (by rw [hbdD1, hbdD, hD1]; omega) hInv1 hSC1 hbdV1)
  intro bd' g2 m2 A2 hInv2 hExt12 hSC2 hBuf12 hbd'V hbd'D
  have hExt2 : ArenaExt A A2 := ArenaExt.trans hExt1 hExt12
  have hBuf2 : BufPreserved m m2 roBase roLen := fun a ha1 ha2 => (hBuf1 a ha1 ha2).trans (hBuf12 a ha1 ha2)
  have ⟨heV2, heD2⟩ := hExt2.1 e heV
  have ⟨hty'V2, hty'D2⟩ := hExt12.1 ty' hty'V
  apply wp_localSet; apply wp_localGet; apply wp_localGet; apply wp_i32Eq
  apply wp_localGet; apply wp_localGet; apply wp_i32Eq; apply wp_i32And
  by_cases hUnch : ty' = tyId ∧ bd' = bdId
  · obtain ⟨rfl, rfl⟩ := hUnch
    apply wp_ifElse_true (by simp [setAt, hl5, tyId, bdId, Wasm.boolToU32])
    apply wp_localGet; apply wp_localSet; apply wp_nil; apply wp_br
    have hDenEq : A2.denoteExpr e = abstractRangeAt fvarBase.toNat n.toNat depth.toNat (A2.denoteExpr e) := by
      rw [heD2, hDen, abstractRangeAt]
      have h1 : abstractRangeAt fvarBase.toNat n.toNat depth.toNat tyV = tyV := by
        rw [← htyD, ← hty'D]; exact (hExt1.1 tyId htyV).2
      have h2 : abstractRangeAt fvarBase.toNat n.toNat (depth.toNat + 1) bdV = bdV := by
        rw [← hD1, ← hbdD, ← hbdD1, ← hbd'D]; exact (hExt12.1 bdId hbdV1).2
      rw [h1, h2]
    unfold R2AbsBlockCont R2AbsPost; dsimp only; rw [← heD2]
    exact wp_r2_cache_put C hRoDisj (A0 := A) (A := A2) (e := e) (depth := depth) (res := e) (epoch := epoch)
      (f := fun ex d => abstractRangeAt fvarBase.toNat n.toNat d ex)
      (by simp [setAt, hl0]) (by simp [setAt, hl3]) (by simp [setAt, hl4])
      (by simp [setAt, hl0]) (by simp [setAt, hl16])
      hInv2 hExt2 hSC2 hBuf2 heV2 heV2 hDenEq
  · have hChg : (Wasm.boolToU32 (ty' == tyId) &&& Wasm.boolToU32 (bd' == bdId) != 0) = false := by
      by_cases h1 : ty' = tyId <;> by_cases h2 : bd' = bdId <;> simp [h1, h2, Wasm.boolToU32] at hUnch ⊢
    apply wp_ifElse_false (by simpa [setAt, hl5, tyId, bdId] using hChg)
    have hns2 := A2.expr_node_spec e heV2
    rw [heD2, hDen] at hns2
    obtain ⟨_, hNm2, _, _, _, _, hBi2⟩ := hns2
    have hmem2 := A2.mem_size
    apply wp_localGet
    apply Wasm.VCG.wp_i32Load_add (by simp [setAt, hl5]; exact (exprAddr_off_bnd hmem2 heLt 4 (by decide)).1)
      (by simp [setAt, hl5]; exact (exprAddr_off_bnd hmem2 heLt 4 (by decide)).2)
    apply wp_localSet; apply wp_localGet
    apply Wasm.VCG.wp_i32Load_add (by simp [setAt, hl5]; exact (exprAddr_off_bnd hmem2 heLt 16 (by decide)).1)
      (by simp [setAt, hl5]; exact (exprAddr_off_bnd hmem2 heLt 16 (by decide)).2)
    apply wp_localSet; apply wp_localGet; apply wp_i32Const; apply wp_i32Eq
    apply wp_ifElse_true (by simp [setAt, hl6, hTag5, Wasm.boolToU32])
    apply wp_localGet; apply wp_localGet; apply wp_localGet; apply wp_localGet
    obtain ⟨fSpec, fb, hEnv72, hDec72, hPar72, hRes72, hTr72⟩ := C.mk_lam_call A2 nm ty' bd' bi hInv2 hty'V2 hbd'V
    apply wp_call hEnv72 hDec72 (by rw [hPar72]; rfl) (hTr72 _ (by simp [setAt, hl5, hNm2, hBi2]))
    intro st3 ⟨res, hstk3, A3, hInv3, hExt23, hAgreeSC3, hBuf23, hresV, hresDen⟩
    refine ⟨[res], by rw [hstk3, hRes72]; rfl, ?_⟩
    apply wp_nil; apply wp_localSet; apply wp_nil; apply wp_br
    have hExt3 : ArenaExt A A3 := ArenaExt.trans hExt2 hExt23
    have hSC3 : SubstCacheValid A3 epoch (fun ex d => abstractRangeAt fvarBase.toNat n.toNat d ex) :=
      SubstCacheValid.of_disjoint_ext hExt23 hSC2 hAgreeSC3 (C.old_valid_of_cache A2 A3 hInv2 hInv3 hExt23 epoch)
    have hBuf3 : BufPreserved m st3.mem roBase roLen := fun a ha1 ha2 => (hBuf2 a ha1 ha2).trans (hBuf23 a ha1 ha2)
    have ⟨heV3, heD3⟩ := hExt3.1 e heV
    have hDenEq : A3.denoteExpr res = abstractRangeAt fvarBase.toNat n.toNat depth.toNat (A3.denoteExpr e) := by
      rw [hresDen, heD3, hDen, abstractRangeAt, hty'D2, hty'D, htyD, hbd'D, hbdD1, hbdD, hD1]
    unfold R2AbsBlockCont R2AbsPost; dsimp only; rw [← heD3]
    exact wp_r2_cache_put C hRoDisj (A0 := A) (A := A3) (e := e) (depth := depth) (res := res) (epoch := epoch)
      (f := fun ex d => abstractRangeAt fvarBase.toNat n.toNat d ex)
      (by simp [setAt, hl0]) (by simp [setAt, hl3]) (by simp [setAt, hl4])
      (by simp [setAt]) (by simp [setAt, hl16])
      hInv3 hExt3 hSC3 hBuf3 heV3 hresV hDenEq

set_option maxRecDepth 8192 in
/-- Case helper for `VExpr.forallE`. -/
theorem r2_abs_case_forallE
    {env : ModuleEnv} {envV : VEnv} {lctx : VLctx}
    {roBase : UInt32} {roLen : Nat}
    (C : SubstCtorContract env envV lctx roBase roLen)
    (hEnv135 : env FuncId.r2_abstract_range_rec = some spec_135)
    (hRoDisj : roBase.toNat + roLen * 4 ≤ 0x38000000 ∨ 0x38010000 ≤ roBase.toNat)
    {bound : Nat} {m g} (A : ArenaValid m g envV lctx) (e fvarBase n depth epoch : UInt32)
    (loc : Nat → UInt32)
    (hl0 : loc 0 = e) (hl1 : loc 1 = fvarBase) (hl2 : loc 2 = n) (hl3 : loc 3 = depth)
    (hl4 : loc 4 = epoch) (hl5 : loc 5 = exprAddr e) (hl6 : loc 6 = m.read32 (exprAddr e))
    (hl16 : loc 16 = r2CacheAddr e depth)
    {nm : UInt32} {tyV bdV : VExpr} {bi : UInt32} (hDen : A.denoteExpr e = .forallE nm tyV bdV bi)
    (hBnd : sizeOf (A.denoteExpr e) ≤ bound + 1)
    (hDepthBnd : depth.toNat + sizeOf (A.denoteExpr e) + n.toNat < 2 ^ 32)
    (hInv : C.inv A)
    (hSC : SubstCacheValid A epoch (fun ex d => abstractRangeAt fvarBase.toNat n.toNat d ex))
    (heV : A.exprValid e)
    (ih : ∀ {m' g'} (A' : ArenaValid m' g' envV lctx) (e' depth' : UInt32),
      sizeOf (A'.denoteExpr e') ≤ bound →
      depth'.toNat + sizeOf (A'.denoteExpr e') + n.toNat < 2 ^ 32 →
      C.inv A' →
      SubstCacheValid A' epoch (fun ex d => abstractRangeAt fvarBase.toNat n.toNat d ex) →
      A'.exprValid e' →
      WasmTriple env
        (fun st => st = ⟨initLocals [e', fvarBase, n, depth', epoch], g', m', []⟩)
        r2AbstractRangeRecInstrs
        (R2AbsPost C A' e' fvarBase n depth' epoch)) :
    WasmWP env r2AbstractRangeRecBlock ⟨loc, g, m, []⟩ (R2AbsBlockCont C A e fvarBase n depth epoch) := by
  have heLt := A.expr_valid_lt e heV
  have hmem := A.mem_size
  have hns := A.expr_node_spec e heV
  simp only [hDen] at hns hBnd hDepthBnd
  obtain ⟨hTag6, hNmEq, htyV, htyD, hbdV, hbdD, hBiEq⟩ := hns
  have ⟨hszT, hszB⟩ := sizeOf_forall_lt nm tyV bdV bi
  let tyId := m.read32 (exprAddr e + 8)
  let bdId := m.read32 (exprAddr e + 12)
  have hD1 : (depth + 1).toNat = depth.toNat + 1 := by
    rw [UInt32.toNat_add]; have : (1 : UInt32).toNat = 1 := rfl; rw [this]; omega
  unfold r2AbstractRangeRecBlock
  apply wp_localGet; apply wp_i32Const; apply wp_i32Eq
  apply wp_ifElse_false (by simp [hl6, hTag6, Wasm.boolToU32])
  apply wp_nil; apply wp_localGet; apply wp_i32Const; apply wp_i32Eq
  apply wp_localGet; apply wp_i32Const; apply wp_i32Eq; apply wp_i32Or
  apply wp_ifElse_true (by simp [hl6, hTag6, Wasm.boolToU32])
  apply wp_localGet
  apply Wasm.VCG.wp_i32Load_add (by rw [hl5]; exact (exprAddr_off_bnd hmem heLt 8 (by decide)).1)
    (by rw [hl5]; exact (exprAddr_off_bnd hmem heLt 8 (by decide)).2)
  apply wp_localSet; apply wp_localGet
  apply Wasm.VCG.wp_i32Load_add (by simp [setAt, hl5]; exact (exprAddr_off_bnd hmem heLt 12 (by decide)).1)
    (by simp [setAt, hl5]; exact (exprAddr_off_bnd hmem heLt 12 (by decide)).2)
  apply wp_localSet
  apply wp_localGet; apply wp_i32Const; apply wp_i32Add; apply wp_localSet
  -- Child 1: tyId at depth
  apply wp_r2_abstract_pruned_child C hEnv135 A (child := tyId) (fvarBase := fvarBase) (n := n)
    (depth := depth) (epoch := epoch) (cIdx := 8) (dIdx := 3)
    (by simp [setAt, hl1]) (by simp [setAt, hl2]) (by simp [setAt, hl3]) (by simp [setAt, hl4])
    (by simp [setAt, hl5, tyId]) hInv hSC htyV
    (ih A tyId depth (by rw [htyD]; omega) (by rw [htyD]; omega) hInv hSC htyV)
  intro ty' g1 m1 A1 hInv1 hExt1 hSC1 hBuf1 hty'V hty'D
  have ⟨hbdV1, hbdD1⟩ := hExt1.1 bdId hbdV
  apply wp_localSet
  -- Child 2: bdId at depth + 1
  apply wp_r2_abstract_pruned_child C hEnv135 A1 (child := bdId) (fvarBase := fvarBase) (n := n)
    (depth := depth + 1) (epoch := epoch) (cIdx := 9) (dIdx := 14)
    (by simp [setAt, hl1]) (by simp [setAt, hl2]) (by simp [setAt, hl3]) (by simp [setAt, hl4])
    (by simp [setAt, hl5, bdId]) hInv1 hSC1 hbdV1
    (ih A1 bdId (depth + 1) (by rw [hbdD1, hbdD]; omega) (by rw [hbdD1, hbdD, hD1]; omega) hInv1 hSC1 hbdV1)
  intro bd' g2 m2 A2 hInv2 hExt12 hSC2 hBuf12 hbd'V hbd'D
  have hExt2 : ArenaExt A A2 := ArenaExt.trans hExt1 hExt12
  have hBuf2 : BufPreserved m m2 roBase roLen := fun a ha1 ha2 => (hBuf1 a ha1 ha2).trans (hBuf12 a ha1 ha2)
  have ⟨heV2, heD2⟩ := hExt2.1 e heV
  have ⟨hty'V2, hty'D2⟩ := hExt12.1 ty' hty'V
  apply wp_localSet; apply wp_localGet; apply wp_localGet; apply wp_i32Eq
  apply wp_localGet; apply wp_localGet; apply wp_i32Eq; apply wp_i32And
  by_cases hUnch : ty' = tyId ∧ bd' = bdId
  · obtain ⟨rfl, rfl⟩ := hUnch
    apply wp_ifElse_true (by simp [setAt, hl5, tyId, bdId, Wasm.boolToU32])
    apply wp_localGet; apply wp_localSet; apply wp_nil; apply wp_br
    have hDenEq : A2.denoteExpr e = abstractRangeAt fvarBase.toNat n.toNat depth.toNat (A2.denoteExpr e) := by
      rw [heD2, hDen, abstractRangeAt]
      have h1 : abstractRangeAt fvarBase.toNat n.toNat depth.toNat tyV = tyV := by
        rw [← htyD, ← hty'D]; exact (hExt1.1 tyId htyV).2
      have h2 : abstractRangeAt fvarBase.toNat n.toNat (depth.toNat + 1) bdV = bdV := by
        rw [← hD1, ← hbdD, ← hbdD1, ← hbd'D]; exact (hExt12.1 bdId hbdV1).2
      rw [h1, h2]
    unfold R2AbsBlockCont R2AbsPost; dsimp only; rw [← heD2]
    exact wp_r2_cache_put C hRoDisj (A0 := A) (A := A2) (e := e) (depth := depth) (res := e) (epoch := epoch)
      (f := fun ex d => abstractRangeAt fvarBase.toNat n.toNat d ex)
      (by simp [setAt, hl0]) (by simp [setAt, hl3]) (by simp [setAt, hl4])
      (by simp [setAt, hl0]) (by simp [setAt, hl16])
      hInv2 hExt2 hSC2 hBuf2 heV2 heV2 hDenEq
  · have hChg : (Wasm.boolToU32 (ty' == tyId) &&& Wasm.boolToU32 (bd' == bdId) != 0) = false := by
      by_cases h1 : ty' = tyId <;> by_cases h2 : bd' = bdId <;> simp [h1, h2, Wasm.boolToU32] at hUnch ⊢
    apply wp_ifElse_false (by simpa [setAt, hl5, tyId, bdId] using hChg)
    have hns2 := A2.expr_node_spec e heV2
    rw [heD2, hDen] at hns2
    obtain ⟨_, hNm2, _, _, _, _, hBi2⟩ := hns2
    have hmem2 := A2.mem_size
    apply wp_localGet
    apply Wasm.VCG.wp_i32Load_add (by simp [setAt, hl5]; exact (exprAddr_off_bnd hmem2 heLt 4 (by decide)).1)
      (by simp [setAt, hl5]; exact (exprAddr_off_bnd hmem2 heLt 4 (by decide)).2)
    apply wp_localSet; apply wp_localGet
    apply Wasm.VCG.wp_i32Load_add (by simp [setAt, hl5]; exact (exprAddr_off_bnd hmem2 heLt 16 (by decide)).1)
      (by simp [setAt, hl5]; exact (exprAddr_off_bnd hmem2 heLt 16 (by decide)).2)
    apply wp_localSet; apply wp_localGet; apply wp_i32Const; apply wp_i32Eq
    apply wp_ifElse_false (by simp [setAt, hl6, hTag6, Wasm.boolToU32])
    apply wp_localGet; apply wp_localGet; apply wp_localGet; apply wp_localGet
    obtain ⟨fSpec, fb, hEnv73, hDec73, hPar73, hRes73, hTr73⟩ := C.mk_forall_call A2 nm ty' bd' bi hInv2 hty'V2 hbd'V
    apply wp_call hEnv73 hDec73 (by rw [hPar73]; rfl) (hTr73 _ (by simp [setAt, hl5, hNm2, hBi2]))
    intro st3 ⟨res, hstk3, A3, hInv3, hExt23, hAgreeSC3, hBuf23, hresV, hresDen⟩
    refine ⟨[res], by rw [hstk3, hRes73]; rfl, ?_⟩
    apply wp_nil; apply wp_localSet; apply wp_nil; apply wp_br
    have hExt3 : ArenaExt A A3 := ArenaExt.trans hExt2 hExt23
    have hSC3 : SubstCacheValid A3 epoch (fun ex d => abstractRangeAt fvarBase.toNat n.toNat d ex) :=
      SubstCacheValid.of_disjoint_ext hExt23 hSC2 hAgreeSC3 (C.old_valid_of_cache A2 A3 hInv2 hInv3 hExt23 epoch)
    have hBuf3 : BufPreserved m st3.mem roBase roLen := fun a ha1 ha2 => (hBuf2 a ha1 ha2).trans (hBuf23 a ha1 ha2)
    have ⟨heV3, heD3⟩ := hExt3.1 e heV
    have hDenEq : A3.denoteExpr res = abstractRangeAt fvarBase.toNat n.toNat depth.toNat (A3.denoteExpr e) := by
      rw [hresDen, heD3, hDen, abstractRangeAt, hty'D2, hty'D, htyD, hbd'D, hbdD1, hbdD, hD1]
    unfold R2AbsBlockCont R2AbsPost; dsimp only; rw [← heD3]
    exact wp_r2_cache_put C hRoDisj (A0 := A) (A := A3) (e := e) (depth := depth) (res := res) (epoch := epoch)
      (f := fun ex d => abstractRangeAt fvarBase.toNat n.toNat d ex)
      (by simp [setAt, hl0]) (by simp [setAt, hl3]) (by simp [setAt, hl4])
      (by simp [setAt]) (by simp [setAt, hl16])
      hInv3 hExt3 hSC3 hBuf3 heV3 hresV hDenEq

end Proofs.SubstAbstract
