import Proofs.SubstAbstract.Decode

/-!
  `Proofs.SubstAbstract.LetMData` — Constructor Case Proofs for `$r2_abstract_range_rec` (func 135):
  `LetE` (7), `Proj` (10), and `MData` (11).
-/

namespace Proofs.SubstAbstract

open Wasm Wasm.VCG Wasm.Hoare Spec Generated.All Generated.Vertical
open Proofs.VerticalCore Proofs.SubstRec

set_option maxRecDepth 8192 in
/-- Case helper for `VExpr.letE`. -/
theorem r2_abs_case_letE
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
    {nm : UInt32} {tyV valV bdV : VExpr} (hDen : A.denoteExpr e = .letE nm tyV valV bdV)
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
  obtain ⟨hTag7, hNmEq, htyV, htyD, hvalV, hvalD, hbdV, hbdD⟩ := hns
  have ⟨hszT, hszV, hszB⟩ := sizeOf_let_lt nm tyV valV bdV
  let tyId := m.read32 (exprAddr e + 8)
  let valId := m.read32 (exprAddr e + 12)
  let bdId := m.read32 (exprAddr e + 16)
  have hD1 : (depth + 1).toNat = depth.toNat + 1 := by
    rw [UInt32.toNat_add]; have : (1 : UInt32).toNat = 1 := rfl; rw [this]; omega
  unfold r2AbstractRangeRecBlock
  apply wp_localGet; apply wp_i32Const; apply wp_i32Eq
  apply wp_ifElse_false (by simp [hl6, hTag7, Wasm.boolToU32])
  apply wp_nil; apply wp_localGet; apply wp_i32Const; apply wp_i32Eq
  apply wp_localGet; apply wp_i32Const; apply wp_i32Eq; apply wp_i32Or
  apply wp_ifElse_false (by simp [hl6, hTag7, Wasm.boolToU32])
  apply wp_nil; apply wp_localGet; apply wp_i32Const; apply wp_i32Eq
  apply wp_ifElse_true (by simp [hl6, hTag7, Wasm.boolToU32])
  apply wp_localGet
  apply Wasm.VCG.wp_i32Load_add (by rw [hl5]; exact (exprAddr_off_bnd hmem heLt 8 (by decide)).1)
    (by rw [hl5]; exact (exprAddr_off_bnd hmem heLt 8 (by decide)).2)
  apply wp_localSet; apply wp_localGet
  apply Wasm.VCG.wp_i32Load_add (by simp [setAt, hl5]; exact (exprAddr_off_bnd hmem heLt 12 (by decide)).1)
    (by simp [setAt, hl5]; exact (exprAddr_off_bnd hmem heLt 12 (by decide)).2)
  apply wp_localSet; apply wp_localGet
  apply Wasm.VCG.wp_i32Load_add (by simp [setAt, hl5]; exact (exprAddr_off_bnd hmem heLt 16 (by decide)).1)
    (by simp [setAt, hl5]; exact (exprAddr_off_bnd hmem heLt 16 (by decide)).2)
  apply wp_localSet
  -- Rec 1: tyId
  apply wp_localGet; apply wp_localGet; apply wp_localGet; apply wp_localGet; apply wp_localGet
  apply wp_call hEnv135 decode_spec_135 rfl
    (ih A tyId depth (by rw [htyD]; omega) (by rw [htyD]; omega) hInv hSC htyV
      _ (by simp [setAt, hl1, hl2, hl3, hl4, hl5, tyId]))
  intro st1 ⟨ty', hstk1, A1, hInv1, hExt1, hSC1, hBuf1, hty'V, hty'D⟩
  refine ⟨[ty'], by rw [hstk1]; rfl, ?_⟩
  have ⟨hvalV1, hvalD1⟩ := hExt1.1 valId hvalV
  have ⟨hbdV1, hbdD1⟩ := hExt1.1 bdId hbdV
  apply wp_localSet
  -- Rec 2: valId
  apply wp_localGet; apply wp_localGet; apply wp_localGet; apply wp_localGet; apply wp_localGet
  apply wp_call hEnv135 decode_spec_135 rfl
    (ih A1 valId depth (by rw [hvalD1, hvalD]; omega) (by rw [hvalD1, hvalD]; omega) hInv1 hSC1 hvalV1
      _ (by simp [setAt, hl1, hl2, hl3, hl4, hl5, valId]))
  intro st2 ⟨val', hstk2, A2, hInv2, hExt12, hSC2, hBuf12, hval'V, hval'D⟩
  refine ⟨[val'], by rw [hstk2]; rfl, ?_⟩
  have hExt2 : ArenaExt A A2 := ArenaExt.trans hExt1 hExt12
  have hBuf2 : BufPreserved m st2.mem roBase roLen := fun a ha1 ha2 => (hBuf1 a ha1 ha2).trans (hBuf12 a ha1 ha2)
  have ⟨hbdV2, hbdD2⟩ := hExt12.1 bdId hbdV1
  apply wp_localSet
  -- Rec 3: bdId at depth + 1
  apply wp_localGet; apply wp_localGet; apply wp_localGet; apply wp_localGet; apply wp_i32Const; apply wp_i32Add; apply wp_localGet
  apply wp_call hEnv135 decode_spec_135 rfl
    (ih A2 bdId (depth + 1) (by rw [hbdD2, hbdD1, hbdD]; omega) (by rw [hbdD2, hbdD1, hbdD, hD1]; omega) hInv2 hSC2 hbdV2
      _ (by simp [setAt, hl1, hl2, hl3, hl4, hl5, bdId]))
  intro st3 ⟨bd', hstk3, A3, hInv3, hExt23, hSC3, hBuf23, hbd'V, hbd'D⟩
  refine ⟨[bd'], by rw [hstk3]; rfl, ?_⟩
  have hExt3 : ArenaExt A A3 := ArenaExt.trans hExt2 hExt23
  have hBuf3 : BufPreserved m st3.mem roBase roLen := fun a ha1 ha2 => (hBuf2 a ha1 ha2).trans (hBuf23 a ha1 ha2)
  have ⟨heV3, heD3⟩ := hExt3.1 e heV
  have ⟨hty'V3, hty'D3⟩ := (ArenaExt.trans hExt12 hExt23).1 ty' hty'V
  have ⟨hval'V3, hval'D3⟩ := hExt23.1 val' hval'V
  apply wp_localSet
  apply wp_localGet; apply wp_localGet; apply wp_i32Eq
  apply wp_localGet; apply wp_localGet; apply wp_i32Eq; apply wp_i32And
  apply wp_localGet; apply wp_localGet; apply wp_i32Eq; apply wp_i32And
  by_cases hUnch : ty' = tyId ∧ val' = valId ∧ bd' = bdId
  · obtain ⟨rfl, rfl, rfl⟩ := hUnch
    apply wp_ifElse_true (by simp [setAt, hl5, tyId, valId, bdId, Wasm.boolToU32])
    apply wp_localGet; apply wp_nil; apply wp_localSet; apply wp_br
    have hDenEq : A3.denoteExpr e = abstractRangeAt fvarBase.toNat n.toNat depth.toNat (A3.denoteExpr e) := by
      rw [heD3, hDen, abstractRangeAt]
      have h1 : abstractRangeAt fvarBase.toNat n.toNat depth.toNat tyV = tyV := by
        rw [← htyD, ← hty'D]; exact (hExt1.1 tyId htyV).2
      have h2 : abstractRangeAt fvarBase.toNat n.toNat depth.toNat valV = valV := by
        rw [← hvalD, ← hvalD1, ← hval'D]; exact (hExt12.1 valId hvalV1).2
      have h3 : abstractRangeAt fvarBase.toNat n.toNat (depth.toNat + 1) bdV = bdV := by
        rw [← hD1, ← hbdD, ← hbdD1, ← hbdD2, ← hbd'D]; exact (hExt23.1 bdId hbdV2).2
      rw [h1, h2, h3]
    unfold R2AbsBlockCont R2AbsPost; dsimp only; rw [← heD3]
    exact wp_r2_cache_put C hRoDisj (A0 := A) (A := A3) (e := e) (depth := depth) (res := e) (epoch := epoch)
      (f := fun ex d => abstractRangeAt fvarBase.toNat n.toNat d ex)
      (by simp [setAt, hl0]) (by simp [setAt, hl3]) (by simp [setAt, hl4])
      (by simp [setAt, hl0]) (by simp [setAt, hl16])
      hInv3 hExt3 hSC3 hBuf3 heV3 heV3 hDenEq
  · have hChg : (((Wasm.boolToU32 (ty' == tyId) &&& Wasm.boolToU32 (val' == valId)) &&&
        Wasm.boolToU32 (bd' == bdId)) != 0) = false := by
      by_cases h1 : ty' = tyId <;> by_cases h2 : val' = valId <;> by_cases h3 : bd' = bdId <;>
        simp [h1, h2, h3, Wasm.boolToU32] at hUnch ⊢
    apply wp_ifElse_false (by simpa [setAt, hl5, tyId, valId, bdId] using hChg)
    have hns3 := A3.expr_node_spec e heV3
    rw [heD3, hDen] at hns3
    obtain ⟨_, hNm3, _⟩ := hns3
    have hmem3 := A3.mem_size
    apply wp_localGet
    apply Wasm.VCG.wp_i32Load_add (by simp [setAt, hl5]; exact (exprAddr_off_bnd hmem3 heLt 4 (by decide)).1)
      (by simp [setAt, hl5]; exact (exprAddr_off_bnd hmem3 heLt 4 (by decide)).2)
    apply wp_localGet; apply wp_localGet; apply wp_localGet
    obtain ⟨fSpec, fb, hEnv74, hDec74, hPar74, hRes74, hTr74⟩ := C.mk_let_call A3 nm ty' val' bd' hInv3 hty'V3 hval'V3 hbd'V
    apply wp_call hEnv74 hDec74 (by rw [hPar74]; rfl) (hTr74 _ (by simp [setAt, hl5, hNm3]))
    intro st4 ⟨res, hstk4, A4, hInv4, hExt34, hAgreeSC4, hBuf34, hresV, hresDen⟩
    refine ⟨[res], by rw [hstk4, hRes74]; rfl, ?_⟩
    apply wp_nil; apply wp_localSet; apply wp_br
    have hExt4 : ArenaExt A A4 := ArenaExt.trans hExt3 hExt34
    have hSC4 : SubstCacheValid A4 epoch (fun ex d => abstractRangeAt fvarBase.toNat n.toNat d ex) :=
      SubstCacheValid.of_disjoint_ext hExt34 hSC3 hAgreeSC4 (C.old_valid_of_cache A3 A4 hInv3 hInv4 hExt34 epoch)
    have hBuf4 : BufPreserved m st4.mem roBase roLen := fun a ha1 ha2 => (hBuf3 a ha1 ha2).trans (hBuf34 a ha1 ha2)
    have ⟨heV4, heD4⟩ := hExt4.1 e heV
    have hDenEq : A4.denoteExpr res = abstractRangeAt fvarBase.toNat n.toNat depth.toNat (A4.denoteExpr e) := by
      rw [hresDen, heD4, hDen, abstractRangeAt, hty'D3, hty'D, htyD, hval'D3, hval'D, hvalD1, hvalD,
        hbd'D, hbdD2, hbdD1, hbdD, hD1]
    unfold R2AbsBlockCont R2AbsPost; dsimp only; rw [← heD4]
    exact wp_r2_cache_put C hRoDisj (A0 := A) (A := A4) (e := e) (depth := depth) (res := res) (epoch := epoch)
      (f := fun ex d => abstractRangeAt fvarBase.toNat n.toNat d ex)
      (by simp [setAt, hl0]) (by simp [setAt, hl3]) (by simp [setAt, hl4])
      (by simp [setAt]) (by simp [setAt, hl16])
      hInv4 hExt4 hSC4 hBuf4 heV4 hresV hDenEq

set_option maxRecDepth 8192 in
/-- Case helper for `VExpr.proj`. -/
theorem r2_abs_case_proj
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
    {sn idx : UInt32} {sV : VExpr} (hDen : A.denoteExpr e = .proj sn idx sV)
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
  obtain ⟨hTag10, hSnEq, hIdxEq, hsV, hsD⟩ := hns
  have hszS := sizeOf_proj_lt sn idx sV
  let sId := m.read32 (exprAddr e + 12)
  unfold r2AbstractRangeRecBlock
  apply wp_localGet; apply wp_i32Const; apply wp_i32Eq
  apply wp_ifElse_false (by simp [hl6, hTag10, Wasm.boolToU32])
  apply wp_nil; apply wp_localGet; apply wp_i32Const; apply wp_i32Eq
  apply wp_localGet; apply wp_i32Const; apply wp_i32Eq; apply wp_i32Or
  apply wp_ifElse_false (by simp [hl6, hTag10, Wasm.boolToU32])
  apply wp_nil; apply wp_localGet; apply wp_i32Const; apply wp_i32Eq
  apply wp_ifElse_false (by simp [hl6, hTag10, Wasm.boolToU32])
  apply wp_nil; apply wp_localGet; apply wp_i32Const; apply wp_i32Eq
  apply wp_ifElse_true (by simp [hl6, hTag10, Wasm.boolToU32])
  apply wp_localGet
  apply Wasm.VCG.wp_i32Load_add (by rw [hl5]; exact (exprAddr_off_bnd hmem heLt 12 (by decide)).1)
    (by rw [hl5]; exact (exprAddr_off_bnd hmem heLt 12 (by decide)).2)
  apply wp_localSet
  apply wp_localGet; apply wp_localGet; apply wp_localGet; apply wp_localGet; apply wp_localGet
  apply wp_call hEnv135 decode_spec_135 rfl
    (ih A sId depth (by rw [hsD]; omega) (by rw [hsD]; omega) hInv hSC hsV
      _ (by simp [setAt, hl1, hl2, hl3, hl4, hl5, sId]))
  intro st1 ⟨s', hstk1, A1, hInv1, hExt1, hSC1, hBuf1, hs'V, hs'D⟩
  refine ⟨[s'], by rw [hstk1]; rfl, ?_⟩
  have ⟨heV1, heD1⟩ := hExt1.1 e heV
  apply wp_localSet; apply wp_localGet; apply wp_localGet; apply wp_i32Eq
  by_cases hUnch : s' = sId
  · subst hUnch
    apply wp_ifElse_true (by simp [setAt, hl5, sId, Wasm.boolToU32])
    apply wp_localGet; apply wp_nil; apply wp_localSet; apply wp_br
    have hDenEq : A1.denoteExpr e = abstractRangeAt fvarBase.toNat n.toNat depth.toNat (A1.denoteExpr e) := by
      rw [heD1, hDen, abstractRangeAt]
      have h1 : abstractRangeAt fvarBase.toNat n.toNat depth.toNat sV = sV := by
        rw [← hsD, ← hs'D]; exact (hExt1.1 sId hsV).2
      rw [h1]
    unfold R2AbsBlockCont R2AbsPost; dsimp only; rw [← heD1]
    exact wp_r2_cache_put C hRoDisj (A0 := A) (A := A1) (e := e) (depth := depth) (res := e) (epoch := epoch)
      (f := fun ex d => abstractRangeAt fvarBase.toNat n.toNat d ex)
      (by simp [setAt, hl0]) (by simp [setAt, hl3]) (by simp [setAt, hl4])
      (by simp [setAt, hl0]) (by simp [setAt, hl16])
      hInv1 hExt1 hSC1 hBuf1 heV1 heV1 hDenEq
  · apply wp_ifElse_false (by simp [setAt, hl5, sId, hUnch, Wasm.boolToU32])
    have hns1 := A1.expr_node_spec e heV1
    rw [heD1, hDen] at hns1
    obtain ⟨_, hSn1, hIdx1, _⟩ := hns1
    have hmem1 := A1.mem_size
    apply wp_localGet
    apply Wasm.VCG.wp_i32Load_add (by simp [setAt, hl5]; exact (exprAddr_off_bnd hmem1 heLt 4 (by decide)).1)
      (by simp [setAt, hl5]; exact (exprAddr_off_bnd hmem1 heLt 4 (by decide)).2)
    apply wp_localGet
    apply Wasm.VCG.wp_i32Load_add (by simp [setAt, hl5]; exact (exprAddr_off_bnd hmem1 heLt 8 (by decide)).1)
      (by simp [setAt, hl5]; exact (exprAddr_off_bnd hmem1 heLt 8 (by decide)).2)
    apply wp_localGet
    obtain ⟨fSpec, fb, hEnv78, hDec78, hPar78, hRes78, hTr78⟩ := C.mk_proj_call A1 sn idx s' hInv1 hs'V
    apply wp_call hEnv78 hDec78 (by rw [hPar78]; rfl) (hTr78 _ (by simp [setAt, hl5, hSn1, hIdx1]))
    intro st2 ⟨res, hstk2, A2, hInv2, hExt12, hAgreeSC2, hBuf12, hresV, hresDen⟩
    refine ⟨[res], by rw [hstk2, hRes78]; rfl, ?_⟩
    apply wp_nil; apply wp_localSet; apply wp_br
    have hExt2 : ArenaExt A A2 := ArenaExt.trans hExt1 hExt12
    have hSC2 : SubstCacheValid A2 epoch (fun ex d => abstractRangeAt fvarBase.toNat n.toNat d ex) :=
      SubstCacheValid.of_disjoint_ext hExt12 hSC1 hAgreeSC2 (C.old_valid_of_cache A1 A2 hInv1 hInv2 hExt12 epoch)
    have hBuf2 : BufPreserved m st2.mem roBase roLen := fun a ha1 ha2 => (hBuf1 a ha1 ha2).trans (hBuf12 a ha1 ha2)
    have ⟨heV2, heD2⟩ := hExt2.1 e heV
    have hDenEq : A2.denoteExpr res = abstractRangeAt fvarBase.toNat n.toNat depth.toNat (A2.denoteExpr e) := by
      rw [hresDen, heD2, hDen, abstractRangeAt, hs'D, hsD]
    unfold R2AbsBlockCont R2AbsPost; dsimp only; rw [← heD2]
    exact wp_r2_cache_put C hRoDisj (A0 := A) (A := A2) (e := e) (depth := depth) (res := res) (epoch := epoch)
      (f := fun ex d => abstractRangeAt fvarBase.toNat n.toNat d ex)
      (by simp [setAt, hl0]) (by simp [setAt, hl3]) (by simp [setAt, hl4])
      (by simp [setAt]) (by simp [setAt, hl16])
      hInv2 hExt2 hSC2 hBuf2 heV2 hresV hDenEq

set_option maxRecDepth 8192 in
/-- Case helper for `VExpr.mdata`. -/
theorem r2_abs_case_mdata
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
    {innV : VExpr} (hDen : A.denoteExpr e = .mdata innV)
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
  obtain ⟨hTag11, hinnV, hinnD⟩ := hns
  have hszI := sizeOf_mdata_lt innV
  let innId := m.read32 (exprAddr e + 4)
  unfold r2AbstractRangeRecBlock
  apply wp_localGet; apply wp_i32Const; apply wp_i32Eq
  apply wp_ifElse_false (by simp [hl6, hTag11, Wasm.boolToU32])
  apply wp_nil; apply wp_localGet; apply wp_i32Const; apply wp_i32Eq
  apply wp_localGet; apply wp_i32Const; apply wp_i32Eq; apply wp_i32Or
  apply wp_ifElse_false (by simp [hl6, hTag11, Wasm.boolToU32])
  apply wp_nil; apply wp_localGet; apply wp_i32Const; apply wp_i32Eq
  apply wp_ifElse_false (by simp [hl6, hTag11, Wasm.boolToU32])
  apply wp_nil; apply wp_localGet; apply wp_i32Const; apply wp_i32Eq
  apply wp_ifElse_false (by simp [hl6, hTag11, Wasm.boolToU32])
  apply wp_nil; apply wp_localGet; apply wp_i32Const; apply wp_i32Eq
  apply wp_ifElse_true (by simp [hl6, hTag11, Wasm.boolToU32])
  apply wp_localGet
  apply Wasm.VCG.wp_i32Load_add (by rw [hl5]; exact (exprAddr_off_bnd hmem heLt 4 (by decide)).1)
    (by rw [hl5]; exact (exprAddr_off_bnd hmem heLt 4 (by decide)).2)
  apply wp_localSet
  apply wp_localGet; apply wp_localGet; apply wp_localGet; apply wp_localGet; apply wp_localGet
  apply wp_call hEnv135 decode_spec_135 rfl
    (ih A innId depth (by rw [hinnD]; omega) (by rw [hinnD]; omega) hInv hSC hinnV
      _ (by simp [setAt, hl1, hl2, hl3, hl4, hl5, innId]))
  intro st1 ⟨inn', hstk1, A1, hInv1, hExt1, hSC1, hBuf1, hinn'V, hinn'D⟩
  refine ⟨[inn'], by rw [hstk1]; rfl, ?_⟩
  have ⟨heV1, heD1⟩ := hExt1.1 e heV
  apply wp_localSet; apply wp_localGet; apply wp_localGet; apply wp_i32Eq
  by_cases hUnch : inn' = innId
  · subst hUnch
    apply wp_ifElse_true (by simp [setAt, hl5, innId, Wasm.boolToU32])
    apply wp_localGet; apply wp_nil; apply wp_localSet; apply wp_br
    have hDenEq : A1.denoteExpr e = abstractRangeAt fvarBase.toNat n.toNat depth.toNat (A1.denoteExpr e) := by
      rw [heD1, hDen, abstractRangeAt]
      have h1 : abstractRangeAt fvarBase.toNat n.toNat depth.toNat innV = innV := by
        rw [← hinnD, ← hinn'D]; exact (hExt1.1 innId hinnV).2
      rw [h1]
    unfold R2AbsBlockCont R2AbsPost; dsimp only; rw [← heD1]
    exact wp_r2_cache_put C hRoDisj (A0 := A) (A := A1) (e := e) (depth := depth) (res := e) (epoch := epoch)
      (f := fun ex d => abstractRangeAt fvarBase.toNat n.toNat d ex)
      (by simp [setAt, hl0]) (by simp [setAt, hl3]) (by simp [setAt, hl4])
      (by simp [setAt, hl0]) (by simp [setAt, hl16])
      hInv1 hExt1 hSC1 hBuf1 heV1 heV1 hDenEq
  · apply wp_ifElse_false (by simp [setAt, hl5, innId, hUnch, Wasm.boolToU32])
    apply wp_localGet
    obtain ⟨fSpec, fb, hEnv79, hDec79, hPar79, hRes79, hTr79⟩ := C.mk_mdata_call A1 inn' hInv1 hinn'V
    apply wp_call hEnv79 hDec79 (by rw [hPar79]; rfl) (hTr79 _ (by simp [setAt]))
    intro st2 ⟨res, hstk2, A2, hInv2, hExt12, hAgreeSC2, hBuf12, hresV, hresDen⟩
    refine ⟨[res], by rw [hstk2, hRes79]; rfl, ?_⟩
    apply wp_nil; apply wp_localSet; apply wp_br
    have hExt2 : ArenaExt A A2 := ArenaExt.trans hExt1 hExt12
    have hSC2 : SubstCacheValid A2 epoch (fun ex d => abstractRangeAt fvarBase.toNat n.toNat d ex) :=
      SubstCacheValid.of_disjoint_ext hExt12 hSC1 hAgreeSC2 (C.old_valid_of_cache A1 A2 hInv1 hInv2 hExt12 epoch)
    have hBuf2 : BufPreserved m st2.mem roBase roLen := fun a ha1 ha2 => (hBuf1 a ha1 ha2).trans (hBuf12 a ha1 ha2)
    have ⟨heV2, heD2⟩ := hExt2.1 e heV
    have hDenEq : A2.denoteExpr res = abstractRangeAt fvarBase.toNat n.toNat depth.toNat (A2.denoteExpr e) := by
      rw [hresDen, heD2, hDen, abstractRangeAt, hinn'D, hinnD]
    unfold R2AbsBlockCont R2AbsPost; dsimp only; rw [← heD2]
    exact wp_r2_cache_put C hRoDisj (A0 := A) (A := A2) (e := e) (depth := depth) (res := res) (epoch := epoch)
      (f := fun ex d => abstractRangeAt fvarBase.toNat n.toNat d ex)
      (by simp [setAt, hl0]) (by simp [setAt, hl3]) (by simp [setAt, hl4])
      (by simp [setAt]) (by simp [setAt, hl16])
      hInv2 hExt2 hSC2 hBuf2 heV2 hresV hDenEq

end Proofs.SubstAbstract
