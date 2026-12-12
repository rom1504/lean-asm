import Proofs.CoreDttSound.LetDownLoop

/-!
  `Proofs.CoreDttSound.InferLet` — Up-Loop (`$up`) and Flagship Real-Bytecode PWP Soundness
  for `$chk_infer_let` (func 243, `Generated.Decoded.decode_chk_infer_let`).
-/

namespace Proofs.CoreDttSound

open Wasm Spec Generated.All Generated.Vertical Generated.Decoded
open Wasm.Hoare (StatePred CtrlPred write32Raw ByteMem.store32_sizeBytes)
open Wasm.VCG hiding takeResults_one_eq
open Proofs.VerticalCore Proofs.SubstRec Proofs.SubstAbstract Proofs.InferAppBinder

/-- Up loop (`$up`) of `$chk_infer_let`: abstracts & instantiates each let-bound fvar in reverse
    order, or exits early via `let_spine_early_exit` when `chk_expr_flags res &&& 1 == 0`. -/
private theorem let_up_loop_pwp {env : ModuleEnv} {envV : VEnv} {lctx0 : VLctx}
    (O : LetOps env envV) {m g} (A : ArenaValid m g envV lctx0) (hInv : O.inv A)
    (loc : Nat → UInt32) (spBase spVals lctxBase n : UInt32)
    (lets : List (VName × VExpr × VExpr)) (bodyExpr : VExpr)
    (hl1 : loc 1 = spBase) (hl2 : loc 2 = spVals) (hl6 : loc 6 = n)
    (hLen : lets.length = n.toNat)
    (hBaseLo : 0x3B000000 ≤ spBase.toNat)
    (hValsEq : spVals.toNat = spBase.toNat + n.toNat * 4)
    (hValsHi : spVals.toNat + n.toNat * 4 ≤ 0x3C000000)
    (hLctxBnd : lctxBase.toNat + n.toNat < 2 ^ 32)
    (hFreshRoot : ∀ id : VName, lctxBase.toNat < id.toNat → (wrapLet lets bodyExpr).occursFVar id = false)
    (hResV : A.exprValid (loc 11))
    (hResCl : (A.denoteExpr (loc 11)).looseBVarRange = 0)
    (hBodyTy :
      let fvsN := (List.range n.toNat).map (fun j => VExpr.fvar (UInt32.ofNat (lctxBase.toNat + 1 + j)))
      HasType envV (letSpineLctx lctx0 lctxBase.toNat lets n.toNat)
        (VExpr.instantiateRevClosed fvsN 0 bodyExpr) (A.denoteExpr (loc 11)))
    (hSlots : ∀ (j : Nat) (hj : j < n.toNat),
      let fvE := m.read32 (spBase + (UInt32.ofNat j <<< (2 &&& 31)))
      let valE := m.read32 (spVals + (UInt32.ofNat j <<< (2 &&& 31)))
      let fvs := (List.range j).map (fun l => VExpr.fvar (UInt32.ofNat (lctxBase.toNat + 1 + l)))
      A.exprValid fvE ∧ A.denoteExpr fvE = .fvar (UInt32.ofNat (lctxBase.toNat + 1 + j)) ∧
      A.exprValid valE ∧ A.denoteExpr valE = VExpr.instantiateRevClosed fvs 0 (lets[j]'(by omega)).2.2 ∧
      (A.denoteExpr valE).looseBVarRange = 0)
    (hSteps : ∀ (j : Nat) (hj : j < lets.length),
      let fid := UInt32.ofNat (lctxBase.toNat + 1 + j)
      let fvs := (List.range j).map (fun l => VExpr.fvar (UInt32.ofNat (lctxBase.toNat + 1 + l)))
      let tyI := VExpr.instantiateRevClosed fvs 0 (lets[j]'hj).2.1
      let valI := VExpr.instantiateRevClosed fvs 0 (lets[j]'hj).2.2
      VLctx.find? (letSpineLctx lctx0 lctxBase.toNat lets j) fid = none ∧
      (∃ u : VLevel, HasType envV (letSpineLctx lctx0 lctxBase.toNat lets j) tyI (.sort u)) ∧
      HasType envV (letSpineLctx lctx0 lctxBase.toNat lets j) valI tyI)
    {tail : List Instr} {Q : CtrlPred}
    (hCont : ∀ {m' g'} (A' : ArenaValid m' g' envV lctx0) (loc' : Nat → UInt32),
      ArenaMono A A' → O.inv A' →
      g' 6 = g 6 → g' 10 = g 10 → g' 41 = g 41 →
      (∀ k, k ≠ 6 → k ≠ 8 → k ≠ 11 → k ≠ 12 → loc' k = loc k) →
      A'.exprValid (loc' 11) →
      HasType envV lctx0 (wrapLet lets bodyExpr) (A'.denoteExpr (loc' 11)) →
      PWP env tail ⟨loc', g', m', []⟩ Q) :
    PWP env
      (.block .empty
        [.loop .empty
          [.localGet 6, .i32Eqz, .brIf 1,
           .localGet 11, .call FuncId.chk_expr_flags, .i32Const 1, .i32And, .i32Eqz, .brIf 1,
           .localGet 6, .i32Const 1, .i32Sub, .localSet 6,
           .localGet 1, .localGet 6, .i32Const 2, .i32Shl, .i32Add, .i32Load 2 0,
           .call FuncId.chk_expr_a, .localSet 12,
           .localGet 2, .localGet 6, .i32Const 2, .i32Shl, .i32Add, .i32Load 2 0, .localSet 8,
           .localGet 11, .localGet 12, .call FuncId.expr_abstract1,
           .localGet 8, .call FuncId.expr_instantiate1, .localSet 11, .br 0]] :: tail)
      ⟨loc, g, m, []⟩ Q := by
  let Inv : StatePred := fun s =>
    s.stack = [] ∧ s.globals 6 = g 6 ∧ s.globals 10 = g 10 ∧ s.globals 41 = g 41 ∧
    workStackBAgree m s.mem ∧
    (∀ k, k ≠ 6 → k ≠ 8 → k ≠ 11 → k ≠ 12 → s.locals k = loc k) ∧
    (s.locals 6).toNat ≤ n.toNat ∧
    ∃ A1 : ArenaValid s.mem s.globals envV lctx0,
      ArenaMono A A1 ∧ O.inv A1 ∧ A1.exprValid (s.locals 11) ∧
      (A1.denoteExpr (s.locals 11)).looseBVarRange = 0 ∧
      let fvsK := (List.range (s.locals 6).toNat).map (fun j => VExpr.fvar (UInt32.ofNat (lctxBase.toNat + 1 + j)))
      HasType envV (letSpineLctx lctx0 lctxBase.toNat lets (s.locals 6).toNat)
        (VExpr.instantiateRevClosed fvsK 0 (wrapLet (lets.drop (s.locals 6).toNat) bodyExpr))
        (A1.denoteExpr (s.locals 11))
  apply pwp_block
  refine pwp_loop Inv ?_ ?_
  · refine ⟨rfl, rfl, rfl, rfl, workStackBAgree_refl m, fun _ _ _ _ _ => rfl, by dsimp only; rw [hl6]; exact Nat.le_refl _,
      A, ArenaMono.refl A, hInv, hResV, hResCl, ?_⟩
    dsimp only; rw [hl6, List.drop_eq_nil_of_le (by omega)]; exact hBodyTy
  · intro s ⟨hstk, hg6, hg10, hg41, hws, hlocK, hiLe, A1, hMono1, hInv1, hresV1, hresCl1, hTy1⟩
    rcases s with ⟨sloc, sglob, smem, sstk⟩
    dsimp only at hstk hg6 hg10 hg41 hws hlocK hiLe hresV1 hresCl1 hTy1
    subst hstk
    have hl1' : sloc 1 = spBase := by rw [hlocK 1 (by decide) (by decide) (by decide) (by decide), hl1]
    have hl2' : sloc 2 = spVals := by rw [hlocK 2 (by decide) (by decide) (by decide) (by decide), hl2]
    apply pwp_localGet; apply pwp_i32Eqz
    apply pwp_brIf
    · intro hiZ
      have hi0 : (sloc 6).toNat = 0 := by
        simp only [Wasm.boolToU32] at hiZ
        by_cases h : sloc 6 = 0
        · rw [h]; rfl
        · simp [h] at hiZ
      rw [hi0, List.range_zero, List.map_nil, List.drop_zero, letSpineLctx,
          VExpr.instantiateRevClosed_nil] at hTy1
      exact hCont A1 sloc hMono1 hInv1 hg6 hg10 hg41 hlocK hresV1 hTy1
    · intro hiNz
      have hiPos : 0 < (sloc 6).toNat := by
        simp only [Wasm.boolToU32] at hiNz
        have : sloc 6 ≠ 0 := by intro h; rw [h] at hiNz; simp at hiNz
        exact Nat.pos_of_ne_zero (fun h => this (UInt32.toNat_inj.mp h))
      apply pwp_localGet
      refine pwp_call O.hEnv212 decode_spec_212 rfl ?_
      refine exprField_pwp A1 hresV1 28 (by decide) ?_
      intro _ resFl htrFl
      simp only [spec_212, takeResults, Option.some.injEq] at htrFl; rw [← htrFl]
      simp only [List.cons_append, List.nil_append]
      apply pwp_i32Const; apply pwp_i32And; apply pwp_i32Eqz
      apply pwp_brIf
      · intro hNoFv
        have hBit0 : (smem.read32 (exprAddr (sloc 11) + 28) &&& 1) = 0 := by
          simp only [Wasm.boolToU32] at hNoFv
          by_cases h : (smem.read32 (exprAddr (sloc 11) + 28) &&& 1) = 0
          · exact h
          · simp [h] at hNoFv
        have hCfF : (A1.denoteExpr (sloc 11)).containsFVar = false :=
          (A1.fvar_eq_zero_iff (sloc 11) hresV1).mp hBit0
        have hFinalTy := let_spine_early_exit (by omega) hFreshRoot hresCl1 hCfF hSteps
          (sloc 6).toNat (by omega) hTy1
        exact hCont A1 sloc hMono1 hInv1 hg6 hg10 hg41 hlocK hresV1 hFinalTy
      · intro _
        apply pwp_localGet; apply pwp_i32Const; apply pwp_i32Sub; apply pwp_localSet
        have hSubNat : (sloc 6 - 1).toNat = (sloc 6).toNat - 1 := u32_sub1_toNat hiPos
        have hSubLt : (sloc 6 - 1).toNat < n.toNat := by omega
        have ⟨hA1Eq, hA1Lo, hA1Hi⟩ := wsB_slot_addr (base := spBase) (idx := sloc 6 - 1) hBaseLo (by omega)
        have ⟨hA2Eq, hA2Lo, hA2Hi⟩ := wsB_slot_addr (base := spVals) (idx := sloc 6 - 1) (by omega) (by omega)
        apply pwp_localGet; apply pwp_localGet; apply pwp_i32Const; apply pwp_i32Shl; apply pwp_i32Add
        simp only [setAt, show (1 == 6) = false by decide, Bool.false_eq_true, beq_self_eq_true,
          ↓reduceIte, hl1']
        apply pwp_i32Load
        intro addr1 hEff1 _
        have haddr1 : addr1 = spBase + ((sloc 6 - 1) <<< (2 &&& 31)) := by
          simp [effectiveAddr] at hEff1; exact hEff1.2.symm
        subst haddr1
        have hOfSub : UInt32.ofNat (sloc 6 - 1).toNat = sloc 6 - 1 := UInt32.ofNat_toNat
        have hFvRead : smem.read32 (spBase + ((sloc 6 - 1) <<< (2 &&& 31))) =
            m.read32 (spBase + (UInt32.ofNat (sloc 6 - 1).toNat <<< (2 &&& 31))) := by
          rw [hOfSub]; exact read32_eq_of_workStackBAgree hws hA1Lo hA1Hi
        have hValRead : smem.read32 (spVals + ((sloc 6 - 1) <<< (2 &&& 31))) =
            m.read32 (spVals + (UInt32.ofNat (sloc 6 - 1).toNat <<< (2 &&& 31))) := by
          rw [hOfSub]; exact read32_eq_of_workStackBAgree hws hA2Lo hA2Hi
        obtain ⟨hfvV0, hfvD0, hvalV0, hvalD0, hvalCl0⟩ := hSlots (sloc 6 - 1).toNat hSubLt
        let fvNode := smem.read32 (spBase + ((sloc 6 - 1) <<< (2 &&& 31)))
        let valNode := smem.read32 (spVals + ((sloc 6 - 1) <<< (2 &&& 31)))
        have hfvV1 : A1.exprValid fvNode := by dsimp only [fvNode]; rw [hFvRead]; exact (hMono1.1 _ hfvV0).1
        have hfvD1 : A1.denoteExpr fvNode = .fvar (UInt32.ofNat (lctxBase.toNat + 1 + (sloc 6 - 1).toNat)) := by
          dsimp only [fvNode]; rw [hFvRead]; exact (hMono1.1 _ hfvV0).2.trans hfvD0
        refine pwp_call O.hEnv207 decode_spec_207 rfl ?_
        refine exprField_pwp A1 hfvV1 4 (by decide) ?_
        intro _ resFv htrFv
        simp only [spec_207, takeResults, Option.some.injEq] at htrFv; rw [← htrFv]
        simp only [List.cons_append, List.nil_append]
        let rFvId := smem.read32 (exprAddr fvNode + 4)
        have hFvIdEq : rFvId = UInt32.ofNat (lctxBase.toNat + 1 + (sloc 6 - 1).toNat) := by
          have hns := A1.expr_node_spec fvNode hfvV1
          rw [hfvD1] at hns; exact hns.2
        apply pwp_localSet
        apply pwp_localGet; apply pwp_localGet; apply pwp_i32Const; apply pwp_i32Shl; apply pwp_i32Add
        simp only [setAt, show (2 == 12) = false by decide, show (2 == 6) = false by decide,
          show (6 == 12) = false by decide, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, hl2']
        apply pwp_i32Load
        intro addr2 hEff2 _
        have haddr2 : addr2 = spVals + ((sloc 6 - 1) <<< (2 &&& 31)) := by
          simp [effectiveAddr] at hEff2; exact hEff2.2.symm
        subst haddr2
        apply pwp_localSet
        apply pwp_localGet; apply pwp_localGet
        obtain ⟨spA, bA, hEA, hDA, hPA, hRA, hAbs⟩ := O.abstract1_pwp A1 hInv1 (sloc 11) rFvId hresV1
        refine pwp_call hEA hDA (by rw [hPA]; rfl) ?_
        simp only [setAt, show (11 == 8) = false by decide, show (11 == 12) = false by decide,
          show (11 == 6) = false by decide, show (12 == 8) = false by decide,
          Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, List.nil_append, List.cons_append]
        refine hAbs.weaken ?_
        intro cA stA hA hokA resA htrA
        rw [hRA] at htrA; obtain ⟨rAbs, rfl⟩ := takeResults_one_eq htrA
        obtain ⟨_, hwsA, hg6A, hg10A, hg41A, AA, hMonoA, hInvA, hrAbsV, hrAbsD⟩ := hA hokA rAbs htrA
        simp only [List.cons_append, List.nil_append]
        apply pwp_localGet
        have hvalVA : AA.exprValid valNode := by
          dsimp only [valNode]; rw [hValRead]
          exact (hMonoA.1 _ (hMono1.1 _ hvalV0).1).1
        have hvalDA : AA.denoteExpr valNode =
            VExpr.instantiateRevClosed
              ((List.range (sloc 6 - 1).toNat).map (fun l => VExpr.fvar (UInt32.ofNat (lctxBase.toNat + 1 + l))))
              0 (lets[(sloc 6 - 1).toNat]'(by omega)).2.2 := by
          dsimp only [valNode]; rw [hValRead]
          exact (hMonoA.1 _ (hMono1.1 _ hvalV0).1).2.trans ((hMono1.1 _ hvalV0).2.trans hvalD0)
        obtain ⟨spIn, bIn, hEIn, hDIn, hPIn, hRIn, hInst⟩ := O.instantiate1_pwp AA hInvA rAbs valNode hrAbsV hvalVA
        refine pwp_call hEIn hDIn (by rw [hPIn]; rfl) ?_
        simp only [setAt, beq_self_eq_true, ↓reduceIte, List.nil_append, List.cons_append]
        refine hInst.weaken ?_
        intro cIn stIn hIn hokIn resIn htrIn
        rw [hRIn] at htrIn; obtain ⟨rNew, rfl⟩ := takeResults_one_eq htrIn
        obtain ⟨_, hwsIn, hg6In, hg10In, hg41In, AIn, hMonoIn, hInvIn, hrNewV, hrNewD⟩ := hIn hokIn rNew htrIn
        simp only [List.cons_append, List.nil_append]
        apply pwp_localSet; apply pwp_br
        have hkSucc : (sloc 6 - 1).toNat + 1 = (sloc 6).toNat := by omega
        rw [← hkSucc] at hTy1
        have hStepTy := let_spine_step (show (sloc 6 - 1).toNat < lets.length by omega)
          (by omega) hFreshRoot hresCl1 (hSteps (sloc 6 - 1).toNat (by omega)) hTy1
        dsimp only at hStepTy
        have hrNewDEq : AIn.denoteExpr rNew =
            ((A1.denoteExpr (sloc 11)).abstract1 (UInt32.ofNat (lctxBase.toNat + 1 + (sloc 6 - 1).toNat))).instantiate1
              (VExpr.instantiateRevClosed
                ((List.range (sloc 6 - 1).toNat).map (fun l => VExpr.fvar (UInt32.ofNat (lctxBase.toNat + 1 + l))))
                0 (lets[(sloc 6 - 1).toNat]'(by omega)).2.2) := by
          rw [hrNewD, hrAbsD, hFvIdEq, hvalDA]
        have hrNewCl : (AIn.denoteExpr rNew).looseBVarRange = 0 := by
          rw [hrNewDEq]
          exact lbr_inst_abs_zero hresCl1 (by rw [← hvalD0]; exact hvalCl0)
        refine ⟨rfl, hg6In.trans (hg6A.trans hg6), hg10In.trans (hg10A.trans hg10),
          hg41In.trans (hg41A.trans hg41),
          workStackBAgree_trans hws (workStackBAgree_trans hwsA hwsIn),
          fun k hk6 hk8 hk11 hk12 => by
            simp [setAt, hk6, hk8, hk11, hk12, hlocK k hk6 hk8 hk11 hk12],
          by simp [setAt]; omega,
          AIn, ArenaMono.trans hMono1 (ArenaMono.trans hMonoA hMonoIn), hInvIn,
          by simp [setAt]; exact hrNewV,
          by simp only [setAt, beq_self_eq_true, ↓reduceIte]; exact hrNewCl,
          by simp only [setAt, show (6 == 11) = false by decide, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, hrNewDEq]; exact hStepTy⟩

/-- **Flagship Real-Bytecode Theorem for `$chk_infer_let` (func 243, `Generated.Decoded.decode_chk_infer_let`)**:
    Directly proves partial correctness of the 403-byte compiled Wasm32 `$chk_infer_let`
    over `ByteMem`! -/
theorem chk_infer_let_pwp {env : ModuleEnv} {envV : VEnv} {lctx : VLctx}
    (O : LetOps env envV) {m g} (A : ArenaValid m g envV lctx) (hInv : O.inv A)
    (e : UInt32) (heV : A.exprValid e) (heCl : (A.denoteExpr e).looseBVarRange = 0)
    (hSz : sizeOf (A.denoteExpr e) < 2 ^ 28)
    (hSpLo : 0x3B000000 ≤ (g 10).toNat) (hSpHi : (g 10).toNat ≤ 0x3BFFFFF0)
    (hLctxRoom : (g 6).toNat + sizeOf (A.denoteExpr e) < 2 ^ 32)
    (hg41 : g 41 = 0)
    (hFreshFVar : ∀ id : VName, (g 6).toNat < id.toNat → (A.denoteExpr e).occursFVar id = false) :
    PWP env body_chk_infer_let.instrs ⟨initLocals [e], g, m, []⟩
      (fun c st' => (c = .normal ∨ c = .ret) →
        ∀ ty, takeResults 1 st'.stack = some [ty] → ty ≠ 0 →
          st'.globals 6 = g 6 ∧ st'.globals 10 = g 10 ∧ st'.globals 41 = 0 ∧
          ∃ A' : ArenaValid st'.mem st'.globals envV lctx,
            ArenaMono A A' ∧ O.inv A' ∧ A'.exprValid ty ∧
            HasType envV lctx (A.denoteExpr e) (A'.denoteExpr ty)) := by
  unfold body_chk_infer_let
  dsimp only
  apply pwp_globalGet; apply pwp_localSet
  apply pwp_globalGet; apply pwp_localSet
  -- `$r2_lctx_save`
  obtain ⟨spG, bG, hEG, hDG, hPG, hRG, hGet⟩ := O.r2CtxGet_pwp m g
  refine pwp_call O.hEnv118 decode_spec_118 rfl ?_
  unfold r2LctxSaveInstrs
  refine pwp_call hEG hDG (by rw [hPG]; rfl) ?_
  refine hGet.weaken ?_
  intro cG stG hG hokG resG htrG
  rw [hRG] at htrG; obtain ⟨savedCtx, rfl⟩ := takeResults_one_eq htrG
  obtain ⟨hmG, hgG⟩ := hG hokG savedCtx htrG
  rw [hmG, hgG]
  simp only [List.cons_append, List.nil_append]
  apply pwp_nil
  intro _ resS htrS
  simp only [spec_118, takeResults, Option.some.injEq] at htrS; rw [← htrS]
  simp only [List.cons_append, List.nil_append]
  apply pwp_localSet; apply pwp_localGet; apply pwp_localSet; apply pwp_i32Const; apply pwp_localSet
  -- Count loop
  refine let_count_loop_pwp O A _ e (by simp [setAt, Wasm.VCG.initLocals_zero]) (by simp [setAt]) heV hSz ?_
  intro locC lets bodyExpr hlocC hLenC hNC hWrap
  have hl1C : locC 1 = g 10 := by rw [hlocC 1 (by decide) (by decide)]; simp [setAt]
  have hl3C : locC 3 = g 6 := by rw [hlocC 3 (by decide) (by decide)]; simp [setAt]
  have hl0C : locC 0 = e := by rw [hlocC 0 (by decide) (by decide)]; simp [setAt, Wasm.VCG.initLocals_zero]
  have hl13C : locC 13 = savedCtx := by rw [hlocC 13 (by decide) (by decide)]; simp [setAt]
  let spVals := g 10 + (locC 5 <<< (2 &&& 31))
  -- Compute `sp_vals` and bounds check
  apply pwp_localGet; apply pwp_localGet; apply pwp_i32Const; apply pwp_i32Shl; apply pwp_i32Add
  rw [hl1C]
  apply pwp_localSet; apply pwp_localGet; apply pwp_localGet; apply pwp_i32Const; apply pwp_i32Shl
  apply pwp_i32Add; apply pwp_i32Const; apply pwp_i32GtU
  apply pwp_ifElse
  · intro _
    obtain ⟨spE, bE, hEE, hDE, hPE, hRE, hErr⟩ := O.setError_pwp m g 13 e (locC 5)
    apply pwp_i32Const; apply pwp_localGet; apply pwp_localGet
    refine pwp_call hEE hDE (by rw [hPE]; rfl) ?_
    simp only [setAt, show (0 == 2) = false by decide, show (5 == 2) = false by decide,
      Bool.false_eq_true, ↓reduceIte, hl0C, List.nil_append, List.cons_append]
    refine hErr.weaken ?_
    intro _ stE hE hokE resE htrE
    rw [hRE] at htrE; obtain ⟨hstkE, _⟩ := hE hokE
    rw [hstkE] at htrE; simp [takeResults] at htrE; subst htrE
    apply pwp_i32Const; apply pwp_ret
    intro _ ty htr hne; simp [takeResults] at htr; exact absurd htr.symm hne
  · intro hNoOvf
    have hValsLe : (spVals + (locC 5 <<< (2 &&& 31))).toNat ≤ 0x3BFFFFF0 := by
      simp only [setAt, beq_self_eq_true, show (5 == 2) = false by decide, Bool.false_eq_true,
        ↓reduceIte, Wasm.boolToU32] at hNoOvf
      have hnot : ¬ (spVals + (locC 5 <<< (2 &&& 31)) > (0x3BFFFFF0 : UInt32)) := by
        intro hlt
        change ((if decide (spVals + (locC 5 <<< (2 &&& 31)) > (0x3BFFFFF0 : UInt32)) = true then (1 : UInt32) else 0) != 0) = false at hNoOvf
        rw [decide_eq_true hlt] at hNoOvf
        exact absurd hNoOvf (by decide)
      have hC : (0x3BFFFFF0 : UInt32).toNat = 0x3BFFFFF0 := by decide
      have hnot' : ¬ (0x3BFFFFF0 : UInt32).toNat < (spVals + (locC 5 <<< (2 &&& 31))).toNat :=
        fun h => hnot (UInt32.lt_iff_toNat_lt.mpr h)
      omega
    have hShN : (locC 5 <<< (2 &&& 31)).toNat = (locC 5).toNat * 4 := by
      rw [UInt32.toNat_shiftLeft]
      have : ((2 : UInt32) &&& 31).toNat % 32 = 2 := by decide
      rw [this, Nat.shiftLeft_eq]; omega
    have hValsEq : spVals.toNat = (g 10).toNat + (locC 5).toNat * 4 := by
      show (g 10 + (locC 5 <<< (2 &&& 31))).toNat = (g 10).toNat + (locC 5).toNat * 4
      rw [UInt32.toNat_add, hShN]; omega
    have hValsHi : spVals.toNat + (locC 5).toNat * 4 ≤ 0x3C000000 := by
      have : (spVals + (locC 5 <<< (2 &&& 31))).toNat = spVals.toNat + (locC 5).toNat * 4 := by
        rw [UInt32.toNat_add, hShN]; omega
      omega
    apply pwp_nil
    apply pwp_localGet; apply pwp_localGet; apply pwp_i32Const; apply pwp_i32Shl; apply pwp_i32Add
    apply pwp_globalSet
    let gB := setAt g 10 (spVals + (locC 5 <<< (2 &&& 31)))
    have hgB : ∀ k, k ≠ 10 → gB k = g k := fun k hk => by simp [gB, setAt, hk]
    let AB := Proofs.InferAppBinder.ArenaValid.of_workStackB_mod A rfl hgB (fun _ _ => rfl)
    have hInvB : O.inv AB := O.inv_wsB A rfl hgB (fun _ _ => rfl) hInv
    have hFailCleanup : ∀ (s : ByteState), s.stack = [] → Kernel.memSizeBytes ≤ s.mem.sizeBytes →
        PWP env [.localGet 3, .localGet 13, .localGet 1, .call FuncId.chk_lctx_cleanup, .i32Const 0] s
          (fun c st' => (c = .normal ∨ c = .ret) →
            ∀ ty, takeResults 1 st'.stack = some [ty] → ty ≠ 0 →
              st'.globals 6 = g 6 ∧ st'.globals 10 = g 10 ∧ st'.globals 41 = 0 ∧
              ∃ A' : ArenaValid st'.mem st'.globals envV lctx,
                ArenaMono A A' ∧ O.inv A' ∧ A'.exprValid ty ∧
                HasType envV lctx (A.denoteExpr e) (A'.denoteExpr ty)) := by
      intro s hstk hsz
      rcases s with ⟨sl, sg, sm, ss⟩; subst hstk
      apply pwp_localGet; apply pwp_localGet; apply pwp_localGet
      refine pwp_call O.hEnv239 decode_spec_239 rfl ?_
      refine (PWP.of_wp (chk_lctx_cleanup_triple env O.hEnv120 sg sm hsz (sl 3) (sl 13) (sl 1) _ rfl)).weaken ?_
      intro _ stCl ⟨_, hstkCl, _, _, _⟩ _ resCl htrCl
      rw [hstkCl] at htrCl; simp only [spec_239, takeResults, Option.some.injEq] at htrCl; rw [← htrCl]
      apply pwp_i32Const; apply pwp_nil
      intro _ ty htr hne; simp [takeResults] at htr; exact absurd htr.symm hne
    -- Enter `$fail` block
    apply pwp_block
    apply pwp_localGet; apply pwp_localSet; apply pwp_i32Const; apply pwp_localSet
    -- Down loop
    refine let_down_loop_pwp O AB hInvB _ e (g 10) spVals (g 6) (locC 5) lets bodyExpr
      (by simp [setAt, hl1C]) (by simp [setAt]; rfl) (by simp [setAt, hl0C])
      (by simp [setAt]) (by simp [setAt]) (by simp [gB, setAt]) (by simp [gB, setAt, hg41])
      hLenC hSpLo hValsEq hValsHi (by omega) heV heCl (by change sizeOf (A.denoteExpr e) < 2 ^ 32; omega) hWrap hFailCleanup ?_
    intro mD gD AD locD hMonoD hInvD hg6D hg10D hg41D hlocD hBdV hBdD hBdSz hArgsD hSlotsD hStepsD
    have hl1D : locD 1 = g 10 := by rw [hlocD 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [setAt, hl1C]
    have hl2D : locD 2 = spVals := by rw [hlocD 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [setAt]; rfl
    have hl3D : locD 3 = g 6 := by rw [hlocD 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [setAt, hl3C]
    have hl5D : locD 5 = locC 5 := by rw [hlocD 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [setAt]
    have hl13D : locD 13 = savedCtx := by rw [hlocD 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [setAt, hl13C]
    -- Instantiate body `cur := chk_inst_if_loose cur (g 10) (locC 5)`
    apply pwp_localGet; apply pwp_localGet; apply pwp_localGet
    let lctxN := letSpineLctx lctx (g 6).toNat lets (locC 5).toNat
    let fvsN := (List.range (locC 5).toNat).map (fun j => VExpr.fvar (UInt32.ofNat ((g 6).toNat + 1 + j)))
    let CBd := O.substCtor lctxN mD gD (g 10) (locC 5).toNat
    refine pwp_call O.hEnv236 decode_spec_236 rfl ?_
    rw [hl1D, hl5D]; simp only [List.nil_append, List.cons_append]
    refine (PWP.of_wp (chk_inst_if_loose_triple env envV lctxN (g 10) (locC 5) fvsN CBd
      O.hEnv80 O.hEnv130 O.hEnv131 O.hEnv132 O.hEnv211 (Or.inr (by omega)) AD (locD 4)
      (by rw [hBdD]; change sizeOf bodyExpr < 2 ^ 32; change sizeOf bodyExpr ≤ sizeOf (A.denoteExpr e) at hBdSz; omega)
      (O.substCtor_init AD (g 10) (locC 5).toNat hInvD) hArgsD
      (O.freshEpoch AD hInvD) hBdV _ rfl)).weaken ?_
    intro cIB stIB ⟨_, rBd, hstkIB, AIB, hCIB, hExtIB, _, hBdVIB, hBdDIB⟩ hokIB resIB htrIB
    rw [hstkIB] at htrIB; simp only [spec_236, takeResults, Option.some.injEq] at htrIB; rw [← htrIB]
    obtain ⟨hInvIB, hwsIB, hg6IB, hg10IB, hg41IB⟩ := O.substCtor_out AIB (g 10) (locC 5).toNat hCIB
    have hMonoIB := ArenaMono.of_arenaExt hExtIB
    rw [hBdD] at hBdDIB
    apply pwp_localSet; apply pwp_localGet; apply pwp_i32Eqz
    apply pwp_brIf
    · intro _; exact hFailCleanup _ rfl AIB.mem_size
    · intro _
      -- Infer body type `res := infer_type cur`
      apply pwp_localGet
      obtain ⟨spInf, bInf, hEInf, hDInf, hPInf, hRInf, hInfB⟩ := O.infer_pwp AIB hInvIB rBd hBdVIB
      refine pwp_call hEInf hDInf (by rw [hPInf]; rfl) ?_
      simp only [setAt, beq_self_eq_true, ↓reduceIte, List.nil_append]
      refine hInfB.weaken ?_
      intro cInf stInf hInf hokInf resInf htrInf
      rw [hRInf] at htrInf; obtain ⟨bodyTy, rfl⟩ := takeResults_one_eq htrInf
      obtain ⟨hszInf, hwsInf, hg6Inf, hg10Inf, hg41Inf, hInfOk⟩ := hInf hokInf bodyTy htrInf
      simp only [List.cons_append, List.nil_append]
      apply pwp_localSet
      -- Restore `g 6 := lctx_base` and `$r2_lctx_restore saved_ctx`
      apply pwp_localGet; apply pwp_globalSet
      apply pwp_localGet
      have hszR0 : Kernel.memSizeBytes ≤ stInf.mem.sizeBytes := by rw [hszInf]; exact AIB.mem_size
      refine pwp_call O.hEnv120 decode_spec_120 rfl ?_
      simp only [setAt, show (3 == 11) = false by decide, show (3 == 4) = false by decide,
        show (13 == 11) = false by decide, show (13 == 4) = false by decide,
        Bool.false_eq_true, ↓reduceIte, hl3D, hl13D, List.nil_append]
      refine (PWP.of_wp (r2_lctx_restore_triple env (setAt stInf.globals 6 (g 6)) stInf.mem hszR0 savedCtx _ rfl)).weaken ?_
      intro _ stR ⟨_, hstkR, hgR, hszR, hmemR⟩ _ resR htrR
      rw [hstkR] at htrR; simp only [spec_120, takeResults, Option.some.injEq] at htrR; rw [← htrR]
      apply pwp_localGet; apply pwp_i32Eqz
      apply pwp_brIf
      · intro _; exact hFailCleanup _ rfl (by rw [hszR]; exact hszR0)
      · intro hResNe
        have hResNe0 : bodyTy ≠ 0 := by
          simp only [setAt, beq_self_eq_true, ↓reduceIte, Wasm.boolToU32] at hResNe
          intro h; subst h; simp at hResNe
        obtain ⟨AInf, hMonoInf, hInvInf, hBodyTyV, hBodyTyCl, hBodyHasTy⟩ := hInfOk hResNe0
        rw [hBdDIB] at hBodyHasTy
        -- Lift `AInf` across `g 6 := g 6` and `$r2_lctx_restore` (which only writes `[44, 56)`)
        have hgR6 : stR.globals 6 = g 6 := by rw [hgR]; simp [setAt]
        have hgR10 : stR.globals 10 = gD 10 := by rw [hgR]; simp [setAt, hg10Inf, hg10IB]
        have hgR41 : stR.globals 41 = 0 := by rw [hgR]; simp [setAt, hg41Inf, hg41IB, hg41D]
        have hwsDR : workStackBAgree mD stR.mem :=
          workStackBAgree_trans (workStackBAgree_trans hwsIB hwsInf)
            (fun x hx1 _ => hmemR x (Or.inr (by omega)))
        -- Restore `ArenaValid` back to `lctx` via `O.lctxRestore_arena`
        have hFindAgree : ∀ id : UInt32, id ≠ 0 → id ≤ g 6 → VLctx.find? lctx id = VLctx.find? lctxN id := by
          intro id _ hle
          exact (letSpineLctx_find_old lctx (g 6).toNat lets (locC 5).toNat (by omega) id hle).symm
        obtain ⟨AR0, hAR0eV, hAR0eD, hAR0lV, hAR0lD, hInvR0⟩ :=
          O.lctxRestore_arena AInf stR.mem (g 6) hszR hmemR hFindAgree A.lctx_sp_bound
        have hAR : ∃ AR : ArenaValid stR.mem stR.globals envV lctx,
            AR.exprValid = AInf.exprValid ∧ AR.denoteExpr = AInf.denoteExpr ∧
            AR.lvlValid = AInf.lvlValid ∧ AR.denoteLevel = AInf.denoteLevel ∧ O.inv AR := by
          rw [hgR]; exact ⟨AR0, hAR0eV, hAR0eD, hAR0lV, hAR0lD, hInvR0⟩
        obtain ⟨AR, hAReV, hAReD, hARlV, hARlD, hInvR⟩ := hAR
        have hMonoInfR : ArenaMono AInf AR :=
          ⟨fun _ h => ⟨by rw [hAReV]; exact h, by rw [hAReD]⟩,
           fun _ h => ⟨by rw [hARlV]; exact h, by rw [hARlD]⟩⟩
        have hMonoDR : ArenaMono AD AR := ArenaMono.trans hMonoIB (ArenaMono.trans hMonoInf hMonoInfR)
        have hMono0R : ArenaMono A AR := ArenaMono.trans ⟨fun _ h => ⟨h, rfl⟩, fun _ h => ⟨h, rfl⟩⟩ (ArenaMono.trans hMonoD hMonoDR)
        have hSlotsR : ∀ (j : Nat) (hj : j < (locC 5).toNat),
            let fvE := stR.mem.read32 (g 10 + (UInt32.ofNat j <<< (2 &&& 31)))
            let valE := stR.mem.read32 (spVals + (UInt32.ofNat j <<< (2 &&& 31)))
            let fvs := (List.range j).map (fun l => VExpr.fvar (UInt32.ofNat ((g 6).toNat + 1 + l)))
            AR.exprValid fvE ∧ AR.denoteExpr fvE = .fvar (UInt32.ofNat ((g 6).toNat + 1 + j)) ∧
            AR.exprValid valE ∧ AR.denoteExpr valE = VExpr.instantiateRevClosed fvs 0 (lets[j]'(by omega)).2.2 ∧
            (AR.denoteExpr valE).looseBVarRange = 0 := by
          intro j hj
          have hjN : (UInt32.ofNat j).toNat = j := ofNat_toNat_lt (by omega)
          have ⟨_, h1lo, h1hi⟩ := wsB_slot_addr (base := g 10) (idx := UInt32.ofNat j) hSpLo (by omega)
          have ⟨_, h2lo, h2hi⟩ := wsB_slot_addr (base := spVals) (idx := UInt32.ofNat j) (by omega) (by omega)
          rw [read32_eq_of_workStackBAgree hwsDR h1lo h1hi, read32_eq_of_workStackBAgree hwsDR h2lo h2hi]
          obtain ⟨hfvV, hfvD, hvvV, hvvD, hvvCl⟩ := hSlotsD j hj
          exact ⟨(hMonoDR.1 _ hfvV).1, (hMonoDR.1 _ hfvV).2.trans hfvD,
            (hMonoDR.1 _ hvvV).1, (hMonoDR.1 _ hvvV).2.trans hvvD,
            by rw [(hMonoDR.1 _ hvvV).2]; exact hvvCl⟩
        -- Up loop (`$up`)
        have hfvsNEq : List.map (fun j => VExpr.fvar (g 6 + 1 + UInt32.ofNat j)) (List.range (locC 5).toNat) = fvsN :=
          List.map_congr_left (fun j hj => by
            simp only [List.mem_range] at hj
            congr 1; apply UInt32.toNat_inj.mp
            rw [UInt32.toNat_add, UInt32.toNat_add, ofNat_toNat_lt (by omega), ofNat_toNat_lt (by omega)]
            have : (1 : UInt32).toNat = 1 := rfl; omega)
        apply pwp_localGet; apply pwp_localSet
        refine let_up_loop_pwp O AR hInvR _ (g 10) spVals (g 6) (locC 5) lets bodyExpr
          (by simp [setAt, hl1D]) (by simp [setAt, hl2D]) (by simp [setAt, hl5D])
          hLenC hSpLo hValsEq hValsHi (by omega)
          (fun id hid => by rw [← hWrap]; exact hFreshFVar id hid)
          (by simp [setAt, hAReV]; exact hBodyTyV)
          (by simp [setAt, hAReD]; exact hBodyTyCl)
          (by simp [setAt, hAReD]; rw [hfvsNEq]; exact hBodyHasTy) hSlotsR hStepsD ?_
        intro mU gU AU locU hMonoU hInvU hg6U hg10U hg41U hlocUK hresVU hLetTy
        -- Final `$r2_lctx_restore saved_ctx`, `g 10 := g 10`, `return res`
        apply pwp_localGet
        have hl13U : locU 13 = savedCtx := by
          rw [hlocUK 13 (by decide) (by decide) (by decide) (by decide)]; simp [setAt, hl13D]
        have hl1U : locU 1 = g 10 := by
          rw [hlocUK 1 (by decide) (by decide) (by decide) (by decide)]; simp [setAt, hl1D]
        rw [hl13U]
        refine pwp_call O.hEnv120 decode_spec_120 rfl ?_
        refine (PWP.of_wp (r2_lctx_restore_triple env gU mU AU.mem_size savedCtx _ rfl)).weaken ?_
        intro _ stR2 ⟨_, hstkR2, hgR2, hszR2, hmemR2⟩ _ resR2 htrR2
        rw [hstkR2] at htrR2; simp only [spec_120, takeResults, Option.some.injEq] at htrR2; rw [← htrR2]
        apply pwp_localGet; rw [hl1U]; apply pwp_globalSet
        apply pwp_localGet; apply pwp_ret
        intro _ ty htr _
        simp only [takeResults, Option.some.injEq, List.cons.injEq, and_true] at htr; subst htr
        have hFindId : ∀ id : UInt32, id ≠ 0 → id ≤ g 6 → VLctx.find? lctx id = VLctx.find? lctx id := fun _ _ _ => rfl
        obtain ⟨AF0, hAF0eV, hAF0eD, hAF0lV, hAF0lD, hInvF0⟩ :=
          O.lctxRestore_arena AU stR2.mem (g 6) hszR2 hmemR2 hFindId A.lctx_sp_bound
        have hgU6 : gU 6 = g 6 := hg6U.trans hgR6
        have hgEq : setAt gU 6 (g 6) = gU := by funext k; unfold setAt; split <;> simp_all
        have hAF1Aux : ∀ g' : Nat → UInt32, setAt gU 6 (g 6) = g' →
            ∃ AF1 : ArenaValid stR2.mem g' envV lctx,
              AF1.exprValid = AU.exprValid ∧ AF1.denoteExpr = AU.denoteExpr ∧
              AF1.lvlValid = AU.lvlValid ∧ AF1.denoteLevel = AU.denoteLevel ∧ O.inv AF1 := by
          rintro _ rfl; exact ⟨AF0, hAF0eV, hAF0eD, hAF0lV, hAF0lD, hInvF0⟩
        obtain ⟨AF1, hAF1eV, hAF1eD, hAF1lV, hAF1lD, hInvF1⟩ := hAF1Aux gU hgEq
        let gFinal := setAt stR2.globals 10 (g 10)
        have hgFinal : ∀ k, k ≠ 10 → gFinal k = gU k := fun k hk => by simp [gFinal, setAt, hk, hgR2]
        let AFinal := Proofs.InferAppBinder.ArenaValid.of_workStackB_mod AF1 rfl hgFinal (fun _ _ => rfl)
        have hInvFinal : O.inv AFinal := O.inv_wsB AF1 rfl hgFinal (fun _ _ => rfl) hInvF1
        have hMonoUF : ArenaMono AU AFinal :=
          ⟨fun _ h => ⟨by change AF1.exprValid _; rw [hAF1eV]; exact h,
                       by change AF1.denoteExpr _ = _; rw [hAF1eD]⟩,
           fun _ h => ⟨by change AF1.lvlValid _; rw [hAF1lV]; exact h,
                       by change AF1.denoteLevel _ = _; rw [hAF1lD]⟩⟩
        have hMono0F : ArenaMono A AFinal :=
          ArenaMono.trans hMono0R (ArenaMono.trans hMonoU hMonoUF)
        refine ⟨by simp [setAt, hgR2, hgU6], by simp [setAt],
          by simp [setAt, hgR2, hg41U, hgR41], AFinal, hMono0F, hInvFinal,
          by change AF1.exprValid _; rw [hAF1eV]; exact hresVU, ?_⟩
        change HasType envV lctx (A.denoteExpr e) (AF1.denoteExpr (locU 11))
        rw [hWrap, hAF1eD]; exact hLetTy

/-- **Real-Bytecode Soundness of `$chk_infer_let` directly on `rawBody_chk_infer_let`** (func 243):
    Uses `Generated.Decoded.decode_chk_infer_let` with ZERO hand-transcribed Wasm opcodes! -/
theorem chk_infer_let_sound {env : ModuleEnv} {envV : VEnv} {lctx : VLctx}
    (O : LetOps env envV) {f : Nat} {m m' : ByteMem} {g g' : Nat → UInt32}
    (A : ArenaValid m g envV lctx) (hInv : O.inv A)
    {e ty : UInt32} (heV : A.exprValid e) (heCl : (A.denoteExpr e).looseBVarRange = 0)
    (hSz : sizeOf (A.denoteExpr e) < 2 ^ 28)
    (hSpLo : 0x3B000000 ≤ (g 10).toNat) (hSpHi : (g 10).toNat ≤ 0x3BFFFFF0)
    (hLctxRoom : (g 6).toNat + sizeOf (A.denoteExpr e) < 2 ^ 32)
    (hg41 : g 41 = 0)
    (hFreshFVar : ∀ id : VName, (g 6).toNat < id.toNat → (A.denoteExpr e).occursFVar id = false)
    (hty : ty ≠ 0)
    (hExec : byteExecRaw env f rawBody_chk_infer_let [e] g m = some ([ty], g', m')) :
    g' 6 = g 6 ∧ g' 10 = g 10 ∧ g' 41 = 0 ∧
    ∃ A' : ArenaValid m' g' envV lctx,
      ArenaMono A A' ∧ O.inv A' ∧ A'.exprValid ty ∧
      HasType envV lctx (A.denoteExpr e) (A'.denoteExpr ty) := by
  unfold byteExecRaw at hExec
  rw [Generated.Decoded.decode_chk_infer_let] at hExec
  dsimp only at hExec
  cases hev : byteEvalInstrs env f body_chk_infer_let.instrs ⟨initLocals [e], g, m, []⟩ with
  | trap _ => rw [hev] at hExec; cases hExec
  | ok cc st' =>
    rw [hev] at hExec
    cases cc with
    | br _ => cases hExec
    | normal | ret =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hExec
      obtain ⟨hstk, hg', hm'⟩ := hExec
      subst hg' hm'
      have hp := chk_infer_let_pwp O A hInv e heV heCl hSz hSpLo hSpHi hLctxRoom hg41 hFreshFVar
        f _ st' hev (by simp) ty (by rw [hstk]; rfl) hty
      exact hp

end Proofs.CoreDttSound
