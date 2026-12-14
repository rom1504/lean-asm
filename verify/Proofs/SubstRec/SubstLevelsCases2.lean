import Proofs.SubstRec.SubstLevelsCases

/-!
  `Proofs.SubstRec.SubstLevelsCases2` — **E1 Closure (Part 4): `Const`, `LetE`, `Proj`, `MData`,
  and Leaf Branch Lemmas for `$expr_subst_levels_rec` (`spec_89`)**.
-/

namespace Proofs.SubstRec

open Wasm Wasm.VCG Wasm.Hoare Spec Generated.All Generated.Vertical Proofs.VerticalCore

/-- Case 3: `Const` (tag 3). -/
theorem sl_case_const {env : ModuleEnv} {envV : VEnv} {lctx : VLctx}
    {paramsOff argsOff len : UInt32} {lparams : List VName} {lvls : List VLevel}
    (C : SubstLevelsContract env envV lctx paramsOff argsOff len lparams lvls)
    {m g} (A : ArenaValid m g envV lctx) (e epoch : UInt32) (loc : Nat → UInt32)
    (hl0 : loc 0 = e) (hl1 : loc 1 = paramsOff) (hl2 : loc 2 = argsOff) (hl3 : loc 3 = len)
    (hl4 : loc 4 = epoch) (hl5 : loc 5 = exprAddr e) (hl6 : loc 6 = m.read32 (exprAddr e))
    (hl7 : loc 7 = slCacheAddr e)
    {n : VName} {ls : List VLevel} (hDen : A.denoteExpr e = .const n ls)
    (hInv : C.inv A) (hSC : SubstCacheValid A epoch (fun ex _ => ex.substLevels lparams lvls))
    (heV : A.exprValid e) :
    WasmWP env slRecBlock ⟨loc, g, m, []⟩
      (SlBlockPost env paramsOff argsOff len lparams lvls C A e epoch) := by
  have hns := A.expr_node_spec e heV; rw [hDen] at hns
  have hTag : m.read32 (exprAddr e) = 3 := hns.1
  unfold slRecBlock
  apply wp_localGet; apply wp_i32Const; apply wp_i32Eq
  apply wp_ifElse_true (by rw [hl6, hTag]; decide)
  have hcb := C.const_branch_wp A e epoch loc n ls hInv heV hDen hl0 hl1 hl2 hl3 hl4 hl5
  refine wp_conseq hcb (fun c st1 h => ?_)
  rcases h with ⟨rfl, hstk, A1, hInv1, hExt1, hAg1, hl0', hl4', hl7', hresV, hresD⟩
  have hSC1 := substCacheValid_of_sl_ext C hInv hInv1 hExt1 hAg1 hSC
  have hCache := wp_sl_cache_put C A A1 e (st1.locals 8) epoch st1.locals
    hl0' hl4' (hl7'.trans hl7) rfl hInv1 hExt1 hSC1 heV hresV (by rw [hresD, hDen])
  have hst : ({ locals := st1.locals, globals := st1.globals, mem := st1.mem, stack := [] } : ByteState) = st1 := by
    cases st1; simp_all
  simpa [SlBlockPost, hst] using hCache

/-- Case 4: `LetE` (tag 7). -/
theorem sl_case_let {env : ModuleEnv} {envV : VEnv} {lctx : VLctx}
    {paramsOff argsOff len : UInt32} {lparams : List VName} {lvls : List VLevel}
    (C : SubstLevelsContract env envV lctx paramsOff argsOff len lparams lvls)
    (hEnv89 : env fid_expr_subst_levels_rec = some spec_89)
    {m g} (A : ArenaValid m g envV lctx) (e epoch : UInt32) (loc : Nat → UInt32)
    (hl0 : loc 0 = e) (hl1 : loc 1 = paramsOff) (hl2 : loc 2 = argsOff) (hl3 : loc 3 = len)
    (hl4 : loc 4 = epoch) (hl5 : loc 5 = exprAddr e) (hl6 : loc 6 = m.read32 (exprAddr e))
    (hl7 : loc 7 = slCacheAddr e)
    {nm : UInt32} {tyV valV bdV : VExpr} {bound : Nat}
    (hDen : A.denoteExpr e = .letE nm tyV valV bdV) (hBnd : sizeOf (A.denoteExpr e) ≤ bound + 1)
    (hInv : C.inv A) (hSC : SubstCacheValid A epoch (fun ex _ => ex.substLevels lparams lvls))
    (heV : A.exprValid e)
    (ih : SlRecIH env envV lctx paramsOff argsOff len lparams lvls C epoch bound) :
    WasmWP env slRecBlock ⟨loc, g, m, []⟩
      (SlBlockPost env paramsOff argsOff len lparams lvls C A e epoch) := by
  have heLt := A.expr_valid_lt e heV
  have hns := A.expr_node_spec e heV; rw [hDen] at hns hBnd
  obtain ⟨hTag, hNmEq, htyV, htyD, hvalV, hvalD, hbdV, hbdD⟩ := hns
  have hszT : sizeOf tyV < sizeOf (VExpr.letE nm tyV valV bdV) := by simp only [VExpr.letE.sizeOf_spec]; omega
  have hszV : sizeOf valV < sizeOf (VExpr.letE nm tyV valV bdV) := by simp only [VExpr.letE.sizeOf_spec]; omega
  have hszB : sizeOf bdV < sizeOf (VExpr.letE nm tyV valV bdV) := by simp only [VExpr.letE.sizeOf_spec]; omega
  let ty := m.read32 (exprAddr e + 8)
  let val := m.read32 (exprAddr e + 12)
  let bd := m.read32 (exprAddr e + 16)
  have hB8 := exprAddr_off_bnd_sl A.mem_size heLt 8 (by decide)
  have hB12 := exprAddr_off_bnd_sl A.mem_size heLt 12 (by decide)
  have hB16 := exprAddr_off_bnd_sl A.mem_size heLt 16 (by decide)
  unfold slRecBlock
  apply wp_sl_skip_tag (hl6.trans hTag) (by decide)
  apply wp_sl_skip_tag (hl6.trans hTag) (by decide)
  apply wp_sl_skip_lam_forall (hl6.trans hTag) (by decide) (by decide)
  apply wp_localGet; apply wp_i32Const; apply wp_i32Eq
  apply wp_ifElse_true (by rw [hl6, hTag]; decide)
  apply wp_localGet; apply Wasm.VCG.wp_i32Load_add (by rw [hl5]; exact hB8.1) (by rw [hl5]; exact hB8.2); apply wp_localSet
  apply wp_localGet; apply Wasm.VCG.wp_i32Load_add (by simp [setAt, hl5]; exact hB12.1) (by simp [setAt, hl5]; exact hB12.2); apply wp_localSet
  apply wp_localGet; apply Wasm.VCG.wp_i32Load_add (by simp [setAt, hl5]; exact hB16.1) (by simp [setAt, hl5]; exact hB16.2); apply wp_localSet
  refine wp_sl_child_rec C hEnv89 ih A ty 10 13 _ _ (by simp [setAt, hl5, ty])
    (by simp [setAt, hl1]) (by simp [setAt, hl2]) (by simp [setAt, hl3]) (by simp [setAt, hl4])
    (by dsimp only [ty]; rw [htyD]; omega) hInv hSC htyV ?_
  intro r1 m1 g1 A1 hInv1 hExt1 hSC1 hr1V hr1D
  refine wp_sl_child_rec C hEnv89 ih A1 val 11 14 _ _ (by simp [setAt, hl5, val])
    (by simp [setAt, hl1]) (by simp [setAt, hl2]) (by simp [setAt, hl3]) (by simp [setAt, hl4])
    (by rw [(hExt1.1 val hvalV).2]; dsimp only [val]; rw [hvalD]; omega) hInv1 hSC1 (hExt1.1 val hvalV).1 ?_
  intro r2 m2 g2 A2 hInv2 hExt2 hSC2 hr2V hr2D
  have hExt12 := hExt1.trans hExt2
  refine wp_sl_child_rec C hEnv89 ih A2 bd 12 15 _ _ (by simp [setAt, hl5, bd])
    (by simp [setAt, hl1]) (by simp [setAt, hl2]) (by simp [setAt, hl3]) (by simp [setAt, hl4])
    (by rw [(hExt12.1 bd hbdV).2]; dsimp only [bd]; rw [hbdD]; omega) hInv2 hSC2 (hExt12.1 bd hbdV).1 ?_
  intro r3 m3 g3 A3 hInv3 hExt3 hSC3 hr3V hr3D
  have hExt123 := hExt12.trans hExt3
  apply wp_localGet; apply wp_localGet; apply wp_i32Eq
  apply wp_localGet; apply wp_localGet; apply wp_i32Eq; apply wp_i32And
  apply wp_localGet; apply wp_localGet; apply wp_i32Eq; apply wp_i32And
  by_cases hUnch : r1 = ty ∧ r2 = val ∧ r3 = bd
  · obtain ⟨rfl, rfl, rfl⟩ := hUnch
    apply wp_ifElse_true (by simp [setAt, hl5, ty, val, bd, boolToU32])
    apply wp_localGet; apply wp_localSet; apply wp_nil; dsimp only; apply wp_br
    exact wp_sl_cache_put C A A3 e e epoch _ (by simp [setAt, hl0]) (by simp [setAt, hl4])
      (by simp [setAt, hl7]) (by simp [setAt, hl0]) hInv3 hExt123 hSC3 heV (hExt123.1 e heV).1 (by
        have h1 : (A.denoteExpr ty).substLevels lparams lvls = A.denoteExpr ty := by
          rw [← hr1D, (hExt1.1 ty htyV).2]
        have h2 : (A.denoteExpr val).substLevels lparams lvls = A.denoteExpr val := by
          rw [← (hExt1.1 val hvalV).2, ← hr2D, (hExt2.1 val (hExt1.1 val hvalV).1).2]
        have h3 : (A.denoteExpr bd).substLevels lparams lvls = A.denoteExpr bd := by
          rw [← (hExt12.1 bd hbdV).2, ← hr3D, (hExt3.1 bd (hExt12.1 bd hbdV).1).2]
        rw [(hExt123.1 e heV).2, hDen, VExpr.substLevels]
        dsimp only [ty, val, bd] at h1 h2 h3; rw [htyD] at h1; rw [hvalD] at h2; rw [hbdD] at h3
        rw [h1, h2, h3])
  · have hCond0 : ((boolToU32 (r1 == ty) &&& boolToU32 (r2 == val)) &&& boolToU32 (r3 == bd)) = 0 := by
      by_cases h1 : r1 = ty <;> by_cases h2 : r2 = val <;> by_cases h3 : r3 = bd
      · exact absurd ⟨h1, h2, h3⟩ hUnch
      all_goals simp [h1, h2, h3, boolToU32]
    apply wp_ifElse_false (by simpa [setAt, hl5, ty, val, bd] using hCond0)
    have hB4_3 := exprAddr_off_bnd_sl A3.mem_size heLt 4 (by decide)
    have hNm3 : m3.read32 (exprAddr e + 4) = nm := by
      have hns3 := A3.expr_node_spec e (hExt123.1 e heV).1
      rw [(hExt123.1 e heV).2, hDen] at hns3; exact hns3.2.1
    apply wp_localGet; apply Wasm.VCG.wp_i32Load_add (by simp [setAt, hl5]; exact hB4_3.1) (by simp [setAt, hl5]; exact hB4_3.2)
    apply wp_localGet; apply wp_localGet; apply wp_localGet
    obtain ⟨fM, fbM, hEnvM, hDecM, hNpM, hNrM, hTrM⟩ :=
      C.mk_let_call A3 nm r1 r2 r3 hInv3 ((hExt2.trans hExt3).1 r1 hr1V).1 (hExt3.1 r2 hr2V).1 hr3V
    refine wp_call hEnvM hDecM (by simp [hNpM, popArgs, setAt, hl5, hNm3] : popArgs fM.numParams _ = some ([nm, r1, r2, r3], [])) (hTrM _ rfl) ?_
    rintro stM ⟨res, hsM, A4, hInv4, hExt4, hAg4, hresV, hresD⟩
    refine ⟨[res], by simp [hNrM, hsM, takeResults], ?_⟩
    apply wp_localSet; apply wp_nil; dsimp only; apply wp_br
    have hSC4 := substCacheValid_of_sl_ext C hInv3 hInv4 hExt4 hAg4 hSC3
    exact wp_sl_cache_put C A A4 e res epoch _ (by simp [setAt, hl0]) (by simp [setAt, hl4])
      (by simp [setAt, hl7]) (by simp [setAt]) hInv4 (hExt123.trans hExt4) hSC4 heV hresV (by
        rw [hresD, ((hExt2.trans hExt3).1 r1 hr1V).2, hr1D, (hExt3.1 r2 hr2V).2, hr2D,
          (hExt1.1 val hvalV).2, hr3D, (hExt12.1 bd hbdV).2, hDen, VExpr.substLevels]
        dsimp only [ty, val, bd]; rw [htyD, hvalD, hbdD])

/-- Case 5: `Proj` (tag 10). -/
theorem sl_case_proj {env : ModuleEnv} {envV : VEnv} {lctx : VLctx}
    {paramsOff argsOff len : UInt32} {lparams : List VName} {lvls : List VLevel}
    (C : SubstLevelsContract env envV lctx paramsOff argsOff len lparams lvls)
    (hEnv89 : env fid_expr_subst_levels_rec = some spec_89)
    {m g} (A : ArenaValid m g envV lctx) (e epoch : UInt32) (loc : Nat → UInt32)
    (hl0 : loc 0 = e) (hl1 : loc 1 = paramsOff) (hl2 : loc 2 = argsOff) (hl3 : loc 3 = len)
    (hl4 : loc 4 = epoch) (hl5 : loc 5 = exprAddr e) (hl6 : loc 6 = m.read32 (exprAddr e))
    (hl7 : loc 7 = slCacheAddr e)
    {sn idx : UInt32} {sV : VExpr} {bound : Nat}
    (hDen : A.denoteExpr e = .proj sn idx sV) (hBnd : sizeOf (A.denoteExpr e) ≤ bound + 1)
    (hInv : C.inv A) (hSC : SubstCacheValid A epoch (fun ex _ => ex.substLevels lparams lvls))
    (heV : A.exprValid e)
    (ih : SlRecIH env envV lctx paramsOff argsOff len lparams lvls C epoch bound) :
    WasmWP env slRecBlock ⟨loc, g, m, []⟩
      (SlBlockPost env paramsOff argsOff len lparams lvls C A e epoch) := by
  have heLt := A.expr_valid_lt e heV
  have hns := A.expr_node_spec e heV; rw [hDen] at hns hBnd
  obtain ⟨hTag, hSnEq, hIdxEq, hsV, hsD⟩ := hns
  have hszS : sizeOf sV < sizeOf (VExpr.proj sn idx sV) := by simp only [VExpr.proj.sizeOf_spec]; omega
  let s := m.read32 (exprAddr e + 12)
  have hB12 := exprAddr_off_bnd_sl A.mem_size heLt 12 (by decide)
  unfold slRecBlock
  apply wp_sl_skip_tag (hl6.trans hTag) (by decide)
  apply wp_sl_skip_tag (hl6.trans hTag) (by decide)
  apply wp_sl_skip_lam_forall (hl6.trans hTag) (by decide) (by decide)
  apply wp_sl_skip_tag (hl6.trans hTag) (by decide)
  apply wp_localGet; apply wp_i32Const; apply wp_i32Eq
  apply wp_ifElse_true (by rw [hl6, hTag]; decide)
  apply wp_localGet; apply Wasm.VCG.wp_i32Load_add (by rw [hl5]; exact hB12.1) (by rw [hl5]; exact hB12.2); apply wp_localSet
  refine wp_sl_child_rec C hEnv89 ih A s 11 13 _ _ (by simp [setAt, hl5, s])
    (by simp [setAt, hl1]) (by simp [setAt, hl2]) (by simp [setAt, hl3]) (by simp [setAt, hl4])
    (by dsimp only [s]; rw [hsD]; omega) hInv hSC hsV ?_
  intro r1 m1 g1 A1 hInv1 hExt1 hSC1 hr1V hr1D
  apply wp_localGet; apply wp_localGet; apply wp_i32Eq
  by_cases hUnch : r1 = s
  · subst hUnch
    apply wp_ifElse_true (by simp [setAt, hl5, s, boolToU32])
    apply wp_localGet; apply wp_localSet; apply wp_nil; dsimp only; apply wp_br
    exact wp_sl_cache_put C A A1 e e epoch _ (by simp [setAt, hl0]) (by simp [setAt, hl4])
      (by simp [setAt, hl7]) (by simp [setAt, hl0]) hInv1 hExt1 hSC1 heV (hExt1.1 e heV).1 (by
        have h1 : (A.denoteExpr s).substLevels lparams lvls = A.denoteExpr s := by
          rw [← hr1D, (hExt1.1 s hsV).2]
        rw [(hExt1.1 e heV).2, hDen, VExpr.substLevels]
        dsimp only [s] at h1; rw [hsD] at h1; rw [h1])
  · apply wp_ifElse_false (by simp [setAt, hl5, s, hUnch, boolToU32])
    have hB4_1 := exprAddr_off_bnd_sl A1.mem_size heLt 4 (by decide)
    have hB8_1 := exprAddr_off_bnd_sl A1.mem_size heLt 8 (by decide)
    have hns1 := A1.expr_node_spec e (hExt1.1 e heV).1; rw [(hExt1.1 e heV).2, hDen] at hns1
    apply wp_localGet; apply Wasm.VCG.wp_i32Load_add (by simp [setAt, hl5]; exact hB4_1.1) (by simp [setAt, hl5]; exact hB4_1.2)
    apply wp_localGet; apply Wasm.VCG.wp_i32Load_add (by simp [setAt, hl5]; exact hB8_1.1) (by simp [setAt, hl5]; exact hB8_1.2)
    apply wp_localGet
    obtain ⟨fM, fbM, hEnvM, hDecM, hNpM, hNrM, hTrM⟩ := C.mk_proj_call A1 sn idx r1 hInv1 hr1V
    refine wp_call hEnvM hDecM (by simp [hNpM, popArgs, setAt, hl5, hns1.2.1, hns1.2.2.1] : popArgs fM.numParams _ = some ([sn, idx, r1], [])) (hTrM _ rfl) ?_
    rintro stM ⟨res, hsM, A2, hInv2, hExt2, hAg2, hresV, hresD⟩
    refine ⟨[res], by simp [hNrM, hsM, takeResults], ?_⟩
    apply wp_localSet; apply wp_nil; dsimp only; apply wp_br
    have hSC2 := substCacheValid_of_sl_ext C hInv1 hInv2 hExt2 hAg2 hSC1
    exact wp_sl_cache_put C A A2 e res epoch _ (by simp [setAt, hl0]) (by simp [setAt, hl4])
      (by simp [setAt, hl7]) (by simp [setAt]) hInv2 (hExt1.trans hExt2) hSC2 heV hresV (by
        rw [hresD, hr1D, hDen, VExpr.substLevels]; dsimp only [s]; rw [hsD])

/-- Case 6: `MData` (tag 11). -/
theorem sl_case_mdata {env : ModuleEnv} {envV : VEnv} {lctx : VLctx}
    {paramsOff argsOff len : UInt32} {lparams : List VName} {lvls : List VLevel}
    (C : SubstLevelsContract env envV lctx paramsOff argsOff len lparams lvls)
    (hEnv89 : env fid_expr_subst_levels_rec = some spec_89)
    {m g} (A : ArenaValid m g envV lctx) (e epoch : UInt32) (loc : Nat → UInt32)
    (hl0 : loc 0 = e) (hl1 : loc 1 = paramsOff) (hl2 : loc 2 = argsOff) (hl3 : loc 3 = len)
    (hl4 : loc 4 = epoch) (hl5 : loc 5 = exprAddr e) (hl6 : loc 6 = m.read32 (exprAddr e))
    (hl7 : loc 7 = slCacheAddr e)
    {innV : VExpr} {bound : Nat}
    (hDen : A.denoteExpr e = .mdata innV) (hBnd : sizeOf (A.denoteExpr e) ≤ bound + 1)
    (hInv : C.inv A) (hSC : SubstCacheValid A epoch (fun ex _ => ex.substLevels lparams lvls))
    (heV : A.exprValid e)
    (ih : SlRecIH env envV lctx paramsOff argsOff len lparams lvls C epoch bound) :
    WasmWP env slRecBlock ⟨loc, g, m, []⟩
      (SlBlockPost env paramsOff argsOff len lparams lvls C A e epoch) := by
  have heLt := A.expr_valid_lt e heV
  have hns := A.expr_node_spec e heV; rw [hDen] at hns hBnd
  obtain ⟨hTag, hinnV, hinnD⟩ := hns
  have hszI : sizeOf innV < sizeOf (VExpr.mdata innV) := by simp only [VExpr.mdata.sizeOf_spec]; omega
  let inn := m.read32 (exprAddr e + 4)
  have hB4 := exprAddr_off_bnd_sl A.mem_size heLt 4 (by decide)
  unfold slRecBlock
  apply wp_sl_skip_tag (hl6.trans hTag) (by decide)
  apply wp_sl_skip_tag (hl6.trans hTag) (by decide)
  apply wp_sl_skip_lam_forall (hl6.trans hTag) (by decide) (by decide)
  apply wp_sl_skip_tag (hl6.trans hTag) (by decide)
  apply wp_sl_skip_tag (hl6.trans hTag) (by decide)
  apply wp_localGet; apply wp_i32Const; apply wp_i32Eq
  apply wp_ifElse_true (by rw [hl6, hTag]; decide)
  apply wp_localGet; apply Wasm.VCG.wp_i32Load_add (by rw [hl5]; exact hB4.1) (by rw [hl5]; exact hB4.2); apply wp_localSet
  refine wp_sl_child_rec C hEnv89 ih A inn 9 13 _ _ (by simp [setAt, hl5, inn])
    (by simp [setAt, hl1]) (by simp [setAt, hl2]) (by simp [setAt, hl3]) (by simp [setAt, hl4])
    (by dsimp only [inn]; rw [hinnD]; omega) hInv hSC hinnV ?_
  intro r1 m1 g1 A1 hInv1 hExt1 hSC1 hr1V hr1D
  apply wp_localGet; apply wp_localGet; apply wp_i32Eq
  by_cases hUnch : r1 = inn
  · subst hUnch
    apply wp_ifElse_true (by simp [setAt, hl5, inn, boolToU32])
    apply wp_localGet; apply wp_localSet; apply wp_nil; dsimp only; apply wp_br
    exact wp_sl_cache_put C A A1 e e epoch _ (by simp [setAt, hl0]) (by simp [setAt, hl4])
      (by simp [setAt, hl7]) (by simp [setAt, hl0]) hInv1 hExt1 hSC1 heV (hExt1.1 e heV).1 (by
        have h1 : (A.denoteExpr inn).substLevels lparams lvls = A.denoteExpr inn := by
          rw [← hr1D, (hExt1.1 inn hinnV).2]
        rw [(hExt1.1 e heV).2, hDen, VExpr.substLevels]
        dsimp only [inn] at h1; rw [hinnD] at h1; rw [h1])
  · apply wp_ifElse_false (by simp [setAt, hl5, inn, hUnch, boolToU32])
    apply wp_localGet
    obtain ⟨fM, fbM, hEnvM, hDecM, hNpM, hNrM, hTrM⟩ := C.mk_mdata_call A1 r1 hInv1 hr1V
    refine wp_call hEnvM hDecM (by simp [hNpM, popArgs, setAt] : popArgs fM.numParams _ = some ([r1], [])) (hTrM _ rfl) ?_
    rintro stM ⟨res, hsM, A2, hInv2, hExt2, hAg2, hresV, hresD⟩
    refine ⟨[res], by simp [hNrM, hsM, takeResults], ?_⟩
    apply wp_localSet; apply wp_nil; dsimp only; apply wp_br
    have hSC2 := substCacheValid_of_sl_ext C hInv1 hInv2 hExt2 hAg2 hSC1
    exact wp_sl_cache_put C A A2 e res epoch _ (by simp [setAt, hl0]) (by simp [setAt, hl4])
      (by simp [setAt, hl7]) (by simp [setAt]) hInv2 (hExt1.trans hExt2) hSC2 heV hresV (by
        rw [hresD, hr1D, hDen, VExpr.substLevels]; dsimp only [inn]; rw [hinnD])

/-- Case 7: Leaf fallback (`BVar`, `FVar`, `LitNat`, `LitStr` — tags 0, 1, 8, 9). -/
theorem sl_case_leaf {env : ModuleEnv} {envV : VEnv} {lctx : VLctx}
    {paramsOff argsOff len : UInt32} {lparams : List VName} {lvls : List VLevel}
    (C : SubstLevelsContract env envV lctx paramsOff argsOff len lparams lvls)
    {m g} (A : ArenaValid m g envV lctx) (e epoch : UInt32) (loc : Nat → UInt32)
    (hl0 : loc 0 = e) (hl6 : loc 6 = m.read32 (exprAddr e))
    (hne3 : m.read32 (exprAddr e) ≠ 3) (hne4 : m.read32 (exprAddr e) ≠ 4)
    (hne5 : m.read32 (exprAddr e) ≠ 5) (hne6 : m.read32 (exprAddr e) ≠ 6)
    (hne7 : m.read32 (exprAddr e) ≠ 7) (hne10 : m.read32 (exprAddr e) ≠ 10)
    (hne11 : m.read32 (exprAddr e) ≠ 11)
    (hFix : (A.denoteExpr e).substLevels lparams lvls = A.denoteExpr e)
    (hInv : C.inv A) (hSC : SubstCacheValid A epoch (fun ex _ => ex.substLevels lparams lvls))
    (heV : A.exprValid e) :
    WasmWP env slRecBlock ⟨loc, g, m, []⟩
      (SlBlockPost env paramsOff argsOff len lparams lvls C A e epoch) := by
  unfold slRecBlock
  apply wp_sl_skip_tag hl6 hne3
  apply wp_sl_skip_tag hl6 hne4
  apply wp_sl_skip_lam_forall hl6 hne5 hne6
  apply wp_sl_skip_tag hl6 hne7
  apply wp_sl_skip_tag hl6 hne10
  apply wp_sl_skip_tag hl6 hne11
  apply wp_localGet; apply wp_ret
  exact ⟨Or.inr rfl, e, by simp [hl0], A, hInv, ArenaExt.refl A, hSC, heV, hFix.symm⟩

end Proofs.SubstRec
