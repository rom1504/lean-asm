import Proofs.CoreDttSound.LetLoops

/-!
  `Proofs.CoreDttSound.LetDownPush` — Push & Work-Stack-B Store Helper (`let_down_push_pwp`)
  for the `$chk_infer_let` down-loop (`$down`), factoring the lctx push + `expr_mk_fvar` +
  two `i32.store`s + `chk_expr_d` advance into a standalone fast-elaborating PWP lemma.
-/

namespace Proofs.CoreDttSound

open Wasm Spec Generated.All Generated.Vertical Generated.Decoded
open Wasm.Hoare (StatePred CtrlPred write32Raw ByteMem.store32_sizeBytes)
open Wasm.VCG hiding takeResults_one_eq
open Proofs.VerticalCore Proofs.SubstRec Proofs.SubstAbstract Proofs.InferAppBinder

/-- Second half of the `$chk_infer_let` down-loop body: pushes the let-binder to `lctx`,
    stores `expr_mk_fvar fvar` at `spBase + i*4` and `val` at `spVals + i*4`, advances
    `cur := chk_expr_d cur` and `i := i + 1`, and invokes `hCont`. -/
theorem let_down_push_pwp {env : ModuleEnv} {envV : VEnv} {lctx0 : VLctx}
    (O : LetOps env envV) {m g} {lets : List (VName × VExpr × VExpr)} {bodyExpr : VExpr}
    {spBase spVals lctxBase n cur rTy rVal i : UInt32}
    (hiStrict : i.toNat < n.toNat) (hLen : lets.length = n.toNat)
    (hBaseLo : 0x3B000000 ≤ spBase.toNat)
    (hValsEq : spVals.toNat = spBase.toNat + n.toNat * 4)
    (hValsHi : spVals.toNat + n.toNat * 4 ≤ 0x3C000000)
    (hLctxBnd : lctxBase.toNat + n.toNat < 2 ^ 32)
    (A : ArenaValid m g envV (letSpineLctx lctx0 lctxBase.toNat lets i.toNat)) (hInv : O.inv A)
    (hg6 : g 6 = UInt32.ofNat (lctxBase.toNat + i.toNat))
    (loc : Nat → UInt32) (hl1 : loc 1 = spBase) (hl2 : loc 2 = spVals)
    (hl4 : loc 4 = cur) (hl6 : loc 6 = i) (hl7 : loc 7 = rTy) (hl8 : loc 8 = rVal)
    (hcurV : A.exprValid cur) (hcurD : A.denoteExpr cur = wrapLet (lets.drop i.toNat) bodyExpr)
    (hTyV : A.exprValid rTy)
    (hTyD : A.denoteExpr rTy = VExpr.instantiateRevClosed
      ((List.range i.toNat).map (fun j => VExpr.fvar (UInt32.ofNat (lctxBase.toNat + 1 + j))))
      0 (lets[i.toNat]'(by omega)).2.1)
    (hValV : A.exprValid rVal)
    (hValD : A.denoteExpr rVal = VExpr.instantiateRevClosed
      ((List.range i.toNat).map (fun j => VExpr.fvar (UInt32.ofNat (lctxBase.toNat + 1 + j))))
      0 (lets[i.toNat]'(by omega)).2.2)
    (hArgs : ArgsValid A spBase i.toNat
      ((List.range i.toNat).map (fun j => VExpr.fvar (UInt32.ofNat (lctxBase.toNat + 1 + j)))))
    {tail : List Instr} {Q : CtrlPred}
    (hFail : ∀ s : ByteState, s.stack = [] → Kernel.memSizeBytes ≤ s.mem.sizeBytes → Q (.br 2) s)
    (hCont : ∀ {m' g'} (A' : ArenaValid m' g' envV (letSpineLctx lctx0 lctxBase.toNat lets (i.toNat + 1)))
      (rFv fvNode rNext : UInt32),
      ArenaMono A A' → O.inv A' →
      g' 6 = UInt32.ofNat (lctxBase.toNat + (i.toNat + 1)) →
      g' 10 = g 10 → g' 41 = g 41 →
      rFv = UInt32.ofNat (lctxBase.toNat + 1 + i.toNat) →
      VLctx.find? (letSpineLctx lctx0 lctxBase.toNat lets i.toNat) rFv = none →
      A'.exprValid rNext → A'.denoteExpr rNext = wrapLet (lets.drop (i.toNat + 1)) bodyExpr →
      A'.exprValid fvNode → A'.denoteExpr fvNode = .fvar rFv →
      ArgsValid A' spBase (i.toNat + 1)
        ((List.range (i.toNat + 1)).map (fun j => VExpr.fvar (UInt32.ofNat (lctxBase.toNat + 1 + j)))) →
      (∀ (j : Nat), j < i.toNat →
        m'.read32 (spBase + (UInt32.ofNat j <<< (2 &&& 31))) = m.read32 (spBase + (UInt32.ofNat j <<< (2 &&& 31))) ∧
        m'.read32 (spVals + (UInt32.ofNat j <<< (2 &&& 31))) = m.read32 (spVals + (UInt32.ofNat j <<< (2 &&& 31)))) →
      m'.read32 (spBase + (i <<< (2 &&& 31))) = fvNode →
      m'.read32 (spVals + (i <<< (2 &&& 31))) = rVal →
      PWP env tail ⟨setAt (setAt (setAt loc 10 rFv) 4 rNext) 6 (i + 1), g', m', []⟩ Q) :
    PWP env
      (.localGet 4 :: .call FuncId.chk_expr_a :: .localGet 7 :: .localGet 8 :: .i32Const 0 ::
       .call FuncId.r2_lctx_push :: .localSet 10 :: .localGet 10 :: .i32Eqz :: .brIf 2 ::
       .localGet 1 :: .localGet 6 :: .i32Const 2 :: .i32Shl :: .i32Add ::
       .localGet 10 :: .call FuncId.expr_mk_fvar :: .i32Store 2 0 ::
       .localGet 2 :: .localGet 6 :: .i32Const 2 :: .i32Shl :: .i32Add ::
       .localGet 8 :: .i32Store 2 0 ::
       .localGet 4 :: .call FuncId.chk_expr_d :: .localSet 4 ::
       .localGet 6 :: .i32Const 1 :: .i32Add :: .localSet 6 :: tail)
      ⟨loc, g, m, []⟩ Q := by
  let lctxK := letSpineLctx lctx0 lctxBase.toNat lets i.toNat
  let fvsK := (List.range i.toNat).map (fun j => VExpr.fvar (UInt32.ofNat (lctxBase.toNat + 1 + j)))
  apply pwp_localGet; rw [hl4]
  refine pwp_call O.hEnv207 decode_spec_207 rfl ?_
  refine exprField_pwp A hcurV 4 (by decide) ?_
  intro _ resA htrA
  simp only [spec_207, takeResults, Option.some.injEq] at htrA; rw [← htrA]
  simp only [List.cons_append, List.nil_append]
  let rNm := m.read32 (exprAddr cur + 4)
  apply pwp_localGet; apply pwp_localGet; apply pwp_i32Const
  rw [hl7, hl8]
  obtain ⟨spP, bP, hEP, hDP, hPP, hRP, hPush⟩ := O.lctxPushLet_pwp A hInv rNm rTy rVal 0 hTyV hValV
  refine pwp_call hEP hDP (by rw [hPP]; rfl) ?_
  simp only [List.nil_append]
  refine hPush.weaken ?_
  intro _ stP hP hokP resP htrP
  rw [hRP] at htrP; obtain ⟨rFv, rfl⟩ := takeResults_one_eq htrP
  obtain ⟨hszP, hwsP, hg10P, hg41P, hPushOk⟩ := hP hokP rFv htrP
  simp only [List.cons_append, List.nil_append]
  apply pwp_localSet; apply pwp_localGet; apply pwp_i32Eqz
  apply pwp_brIf
  · intro _; exact hFail _ rfl (by rw [hszP]; exact A.mem_size)
  · intro hfvNe
    have hfvNe0 : rFv ≠ 0 := by
      simp only [setAt, beq_self_eq_true, ↓reduceIte, Wasm.boolToU32] at hfvNe
      intro h; subst h; simp at hfvNe
    obtain ⟨hrFvEq, hg6P, _, hFreshK, AP0, hMonoP0, hInvP0⟩ := hPushOk hfvNe0
    have hrFvVal : rFv = UInt32.ofNat (lctxBase.toNat + 1 + i.toNat) := by
      rw [hrFvEq, hg6]
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_add, ofNat_toNat_lt (by omega), ofNat_toNat_lt (by omega)]
      have : (1 : UInt32).toNat = 1 := rfl; omega
    have hLctxEq : { fvarId := rFv, type := A.denoteExpr rTy, val? := some (A.denoteExpr rVal) } :: lctxK =
        letSpineLctx lctx0 lctxBase.toNat lets (i.toNat + 1) := by
      rw [hrFvVal, hTyD, hValD]
      simp only [letSpineLctx, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (show i.toNat < lets.length by omega), Option.getD_some, lctxK, fvsK]
    obtain ⟨AP, hMonoP, hInvP⟩ : ∃ AP : ArenaValid stP.mem stP.globals envV
        (letSpineLctx lctx0 lctxBase.toNat lets (i.toNat + 1)),
        ArenaMono A AP ∧ O.inv AP := by
      rw [← hLctxEq]; exact ⟨AP0, hMonoP0, hInvP0⟩
    -- Store `expr_mk_fvar rFv` at `spBase + i*4`
    apply pwp_localGet; apply pwp_localGet; apply pwp_i32Const; apply pwp_i32Shl; apply pwp_i32Add
    apply pwp_localGet
    obtain ⟨spF, bF, hEF, hDF, hPF, hRF, hMkFv⟩ := O.mkFVar_pwp AP hInvP rFv
    refine pwp_call hEF hDF (by rw [hPF]; rfl) ?_
    simp only [setAt, beq_self_eq_true, show (1 == 10) = false by decide,
      show (6 == 10) = false by decide, Bool.false_eq_true, ↓reduceIte, hl1, hl6, List.nil_append]
    refine hMkFv.weaken ?_
    intro _ stF hF hokF resF htrF
    rw [hRF] at htrF; obtain ⟨fvNode, rfl⟩ := takeResults_one_eq htrF
    obtain ⟨_, hwsF, hg6F, hg10F, hg41F, AF, hMonoF, hInvF, hfvNodeV, hfvNodeD⟩ := hF hokF fvNode htrF
    simp only [List.cons_append, List.nil_append]
    have ⟨hAddr1Eq, hAddr1Lo, hAddr1Hi⟩ := wsB_slot_addr (base := spBase) (idx := i) hBaseLo (by omega)
    apply pwp_i32Store
    intro addr1 hEff1 hLt1
    have haddr1 : addr1 = spBase + (i <<< (2 &&& 31)) := by
      simp [effectiveAddr] at hEff1; exact hEff1.2.symm
    subst haddr1
    let mS1 := write32Raw stF.mem (spBase + (i <<< (2 &&& 31))) fvNode
    have hmS1 : stF.mem.store32 (spBase + (i <<< (2 &&& 31))) fvNode = some mS1 := by
      have hIb : stF.mem.inBounds32 (spBase + (i <<< (2 &&& 31))) = true :=
        decide_eq_true hLt1
      unfold ByteMem.store32; rw [hIb]; rfl
    -- Store `val` at `spVals + i*4`
    apply pwp_localGet; apply pwp_localGet; apply pwp_i32Const; apply pwp_i32Shl; apply pwp_i32Add
    apply pwp_localGet
    have ⟨hAddr2Eq, hAddr2Lo, hAddr2Hi⟩ := wsB_slot_addr (base := spVals) (idx := i) (by omega) (by omega)
    simp only [setAt, show (2 == 10) = false by decide, show (6 == 10) = false by decide,
      show (8 == 10) = false by decide, Bool.false_eq_true, ↓reduceIte, hl2, hl6, hl8]
    apply pwp_i32Store
    intro addr2 hEff2 hLt2
    have haddr2 : addr2 = spVals + (i <<< (2 &&& 31)) := by
      simp [effectiveAddr] at hEff2; exact hEff2.2.symm
    subst haddr2
    let mS2 := write32Raw mS1 (spVals + (i <<< (2 &&& 31))) rVal
    have hmS2 : mS1.store32 (spVals + (i <<< (2 &&& 31))) rVal = some mS2 := by
      have hIb : mS1.inBounds32 (spVals + (i <<< (2 &&& 31))) = true :=
        decide_eq_true hLt2
      unfold ByteMem.store32; rw [hIb]; rfl
    have hDisjS : ∀ x : UInt32, (x.toNat < 0x3B000000 ∨ 0x3C000000 ≤ x.toNat) → mS2.read8 x = stF.mem.read8 x := by
      intro x hx
      exact (ByteMem.read8_store32_disjoint hmS2 (by omega) (by omega)).trans
        (ByteMem.read8_store32_disjoint hmS1 (by omega) (by omega))
    have hSzS2 : mS2.sizeBytes = stF.mem.sizeBytes :=
      (ByteMem.store32_sizeBytes hmS2).trans (ByteMem.store32_sizeBytes hmS1)
    let AS2 := Proofs.InferAppBinder.ArenaValid.of_workStackB_mod AF hSzS2 (fun _ _ => rfl) hDisjS
    have hInvS2 : O.inv AS2 := O.inv_wsB AF hSzS2 (fun _ _ => rfl) hDisjS hInvF
    have hMonoAS2 : ArenaMono A AS2 :=
      ArenaMono.trans hMonoP (ArenaMono.trans hMonoF ⟨fun _ h => ⟨h, rfl⟩, fun _ h => ⟨h, rfl⟩⟩)
    -- Advance `cur := chk_expr_d cur` and `i := i + 1`
    apply pwp_localGet
    simp only [setAt, show (4 == 10) = false by decide, Bool.false_eq_true, ↓reduceIte, hl4]
    have hcurVS2 : AS2.exprValid cur := (hMonoAS2.1 _ hcurV).1
    refine pwp_call O.hEnv210 decode_spec_210 rfl ?_
    refine exprField_pwp AS2 hcurVS2 16 (by decide) ?_
    intro _ resD htrD
    simp only [spec_210, takeResults, Option.some.injEq] at htrD; rw [← htrD]
    simp only [List.cons_append, List.nil_append]
    let rNext := mS2.read32 (exprAddr cur + 16)
    apply pwp_localSet; apply pwp_localGet; apply pwp_i32Const; apply pwp_i32Add; apply pwp_localSet
    simp only [setAt, show (6 == 4) = false by decide, show (6 == 10) = false by decide,
      Bool.false_eq_true, ↓reduceIte, hl6]
    have hwsAll : workStackBAgree m stF.mem := workStackBAgree_trans hwsP hwsF
    have hDrop : lets.drop i.toNat = lets[i.toNat]'(by omega) :: lets.drop (i.toNat + 1) :=
      List.drop_eq_getElem_cons (by omega)
    have hnsS2 := AS2.expr_node_spec cur hcurVS2
    rw [(hMonoAS2.1 _ hcurV).2, hcurD, hDrop] at hnsS2
    simp only [wrapLet] at hnsS2
    obtain ⟨_, _, _, _, _, _, hNextV, hNextD⟩ := hnsS2
    have hArgsNext : ArgsValid AS2 spBase (i.toNat + 1)
        ((List.range (i.toNat + 1)).map (fun j => VExpr.fvar (UInt32.ofNat (lctxBase.toNat + 1 + j)))) := by
      have hArgsF : ArgsValid AF spBase i.toNat fvsK :=
        argsValid_of_mono_wsB (ArenaMono.trans hMonoP hMonoF) hwsAll hBaseLo (by omega) hArgs
      refine ⟨by simp, by omega, by have := AS2.mem_size; have : Kernel.memSizeBytes = 2147483648 := rfl; omega, fun j hj => ?_⟩
      have hjLt : j < i.toNat + 1 := by simpa using hj
      have hSlotEq : spBase + UInt32.ofNat (j * 4) = spBase + (UInt32.ofNat j <<< (2 &&& 31)) := by
        congr 1; apply UInt32.toNat_inj.mp
        rw [ofNat_toNat_lt (by omega), UInt32.toNat_shiftLeft, ofNat_toNat_lt (by omega)]
        have : ((2 : UInt32) &&& 31).toNat % 32 = 2 := by decide
        rw [this, Nat.shiftLeft_eq]; omega
      have hjN : (UInt32.ofNat j).toNat = j := ofNat_toNat_lt (by omega)
      have ⟨hjeq, _, _⟩ := wsB_slot_addr (base := spBase) (idx := UInt32.ofNat j) hBaseLo (by omega)
      rw [hSlotEq]
      by_cases hlt : j < i.toNat
      · rw [ByteMem.read32_store32_disjoint hmS2 (by omega) (by omega) (Or.inr (by omega)),
            ByteMem.read32_store32_disjoint hmS1 (by omega) (by omega) (Or.inr (by omega)), ← hSlotEq]
        have ⟨hv, hd⟩ := hArgsF.2.2.2 j (by simp [fvsK]; omega)
        refine ⟨hv, ?_⟩
        change AF.denoteExpr _ = _
        simpa [fvsK, List.getElem_map, List.getElem_range] using hd
      · have hjeq' : j = i.toNat := by omega
        subst hjeq'
        rw [UInt32.ofNat_toNat, ByteMem.read32_store32_disjoint hmS2 (by omega) (by omega) (Or.inr (by omega)),
            ByteMem.read32_store32_same hmS1 (by omega)]
        refine ⟨hfvNodeV, ?_⟩
        change AF.denoteExpr _ = _
        simpa [hrFvVal, List.getElem_map, List.getElem_range] using hfvNodeD
    have hOldSlots : ∀ j, j < i.toNat →
        mS2.read32 (spBase + (UInt32.ofNat j <<< (2 &&& 31))) = m.read32 (spBase + (UInt32.ofNat j <<< (2 &&& 31))) ∧
        mS2.read32 (spVals + (UInt32.ofNat j <<< (2 &&& 31))) = m.read32 (spVals + (UInt32.ofNat j <<< (2 &&& 31))) := by
      intro j hj
      have hjN : (UInt32.ofNat j).toNat = j := ofNat_toNat_lt (by omega)
      have ⟨h1e, h1lo, h1hi⟩ := wsB_slot_addr (base := spBase) (idx := UInt32.ofNat j) hBaseLo (by omega)
      have ⟨h2e, h2lo, h2hi⟩ := wsB_slot_addr (base := spVals) (idx := UInt32.ofNat j) (by omega) (by omega)
      exact ⟨by rw [ByteMem.read32_store32_disjoint hmS2 (by omega) (by omega) (Or.inr (by omega)),
                    ByteMem.read32_store32_disjoint hmS1 (by omega) (by omega) (Or.inr (by omega)),
                    read32_eq_of_workStackBAgree hwsAll h1lo h1hi],
             by rw [ByteMem.read32_store32_disjoint hmS2 (by omega) (by omega) (Or.inr (by omega)),
                    ByteMem.read32_store32_disjoint hmS1 (by omega) (by omega) (Or.inl (by omega)),
                    read32_eq_of_workStackBAgree hwsAll h2lo h2hi]⟩
    exact hCont AS2 rFv fvNode rNext hMonoAS2 hInvS2
      (by rw [hg6F, hg6P, hrFvVal]; congr 1; omega)
      (hg10F.trans hg10P) (hg41F.trans hg41P) hrFvVal hFreshK
      hNextV hNextD hfvNodeV hfvNodeD hArgsNext hOldSlots
      (by rw [ByteMem.read32_store32_disjoint hmS2 (by omega) (by omega) (Or.inr (by omega)),
              ByteMem.read32_store32_same hmS1 (by omega)])
      (ByteMem.read32_store32_same hmS2 (by omega))

end Proofs.CoreDttSound
