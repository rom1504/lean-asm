import Proofs.InferAppBinder.BinderOpsN

/-!
  `Proofs.InferAppBinder.BinderDownPwpn` — Fuel-Indexed `Wasm.Hoare.PWPn` Proof for
  the `$down` Loop of `$chk_infer_binder` (func 240, `spec_240`).
-/

namespace Proofs.InferAppBinder

open Wasm Spec Generated.All Generated.Vertical
open Wasm.Hoare (PWPn StatePred CtrlPred write32Raw
  pwpn_nil pwpn_localGet pwpn_localSet pwpn_globalGet pwpn_globalSet
  pwpn_i32Const pwpn_i32Eqz pwpn_i32GeU pwpn_i32LtS pwpn_i32Add pwpn_i32Shl
  pwpn_i32Store_raw pwpn_br pwpn_brIf pwpn_block pwpn_ifElse pwpn_loop pwpn_call_raw)
open Wasm.VCG hiding takeResults_one_eq
open Proofs.VerticalCore Proofs.SubstRec Proofs.SubstAbstract

/-- Fuel-indexed down-loop (`$down`) of `$chk_infer_binder` in `Wasm.Hoare.PWPn`. -/
theorem chk_infer_binder_down_loop_pwpn
    {env : ModuleEnv} {envV : VEnv} {lctx0 : VLctx} {fuelN : Nat}
    (O : BinderOpsN env envV fuelN)
    {m g} (A : ArenaValid m g envV lctx0) (hInv : O.inv A)
    (loc : Nat → UInt32) (root isForall spBase spAux lctxBase n : UInt32)
    (bs : List (VName × VExpr × UInt32)) (bodyExpr : VExpr)
    (hl1 : loc 1 = isForall) (hl2 : loc 2 = spBase) (hl3 : loc 3 = spAux)
    (hl5 : loc 5 = root) (hl6 : loc 6 = n) (hl7 : loc 7 = 0)
    (hg6Init : g 6 = lctxBase) (hg41Init : g 41 = 0)
    (hFloorEq : O.spFloor = spBase)
    (hbsLen : bs.length = n.toNat)
    (hBaseLo : 0x3B000000 ≤ spBase.toNat)
    (hAuxEq : spAux.toNat = spBase.toNat + n.toNat * 4)
    (hAuxHi : spAux.toNat + n.toNat * 4 ≤ 0x3BFFFFF0)
    (hg10Eq : (g 10).toNat = spAux.toNat + n.toNat * 4)
    (hLctxBnd : lctxBase.toNat + n.toNat < 2 ^ 32)
    (hRootV : A.exprValid root) (hRootCl : (A.denoteExpr root).looseBVarRange = 0)
    (hSzRoot : sizeOf (A.denoteExpr root) < 2 ^ 32)
    (hWrap : A.denoteExpr root =
      if isForall != 0 then wrapForall bs bodyExpr else wrapLam bs bodyExpr)
    (hFreshRoot : ∀ id : VName, lctxBase.toNat < id.toNat → (A.denoteExpr root).occursFVar id = false)
    {tail : List Instr} {Q : CtrlPred}
    (hFail : ∀ s : ByteState, s.stack = [] → Q (.br 0) s)
    (hCont : ∀ {m' g'} (A' : ArenaValid m' g' envV (spineLctx lctx0 lctxBase.toNat bs n.toNat))
      (loc' : Nat → UInt32),
      ArenaMono A A' → O.inv A' →
      g' 6 = UInt32.ofNat (lctxBase.toNat + n.toNat) → g' 10 = g 10 → g' 41 = 0 →
      (∀ k, k ≠ 5 → k ≠ 7 → k ≠ 9 → k ≠ 10 → k ≠ 12 → loc' k = loc k) →
      A'.exprValid (loc' 5) → A'.denoteExpr (loc' 5) = bodyExpr →
      sizeOf bodyExpr ≤ sizeOf (A.denoteExpr root) →
      ArgsValid A' spBase n.toNat
        ((List.range n.toNat).map (fun j => VExpr.fvar (UInt32.ofNat (lctxBase.toNat + 1 + j)))) →
      (∀ (j : Nat) (hj : j < bs.length),
        let fid := UInt32.ofNat (lctxBase.toNat + 1 + j)
        let fvs := (List.range j).map (fun k => VExpr.fvar (UInt32.ofNat (lctxBase.toNat + 1 + k)))
        VLctx.find? (spineLctx lctx0 lctxBase.toNat bs j) fid = none ∧
        ∃ u : VLevel, HasType envV (spineLctx lctx0 lctxBase.toNat bs j)
          (VExpr.instantiateRevClosed fvs 0 (bs[j]'hj).2.1) (.sort u)) →
      ((isForall != 0) = true → ∃ us : List VLevel, ∃ husL : us.length = n.toNat,
        (∀ (j : Nat) (hj : j < n.toNat),
          let uId := m'.read32 (spAux + (UInt32.ofNat j <<< (2 &&& 31)))
          A'.lvlValid uId ∧ A'.denoteLevel uId = us[j]'(by omega)) ∧
        (∀ (j : Nat) (hj : j < bs.length) (hju : j < us.length),
          let fid := UInt32.ofNat (lctxBase.toNat + 1 + j)
          let fvs := (List.range j).map (fun k => VExpr.fvar (UInt32.ofNat (lctxBase.toNat + 1 + k)))
          VLctx.find? (spineLctx lctx0 lctxBase.toNat bs j) fid = none ∧
          HasType envV (spineLctx lctx0 lctxBase.toNat bs j)
            (VExpr.instantiateRevClosed fvs 0 (bs[j]'hj).2.1) (.sort (us[j]'hju)))) →
      (isForall = 0 → ∀ (j : Nat) (hj : j < n.toNat),
        let bId := m'.read32 (spAux + (UInt32.ofNat j <<< (2 &&& 31)))
        A'.exprValid bId ∧
        ∃ bd, A'.denoteExpr bId = .lam (bs[j]'(by omega)).1 (bs[j]'(by omega)).2.1 bd (bs[j]'(by omega)).2.2) →
      PWPn env (fuelN + 1) tail ⟨loc', g', m', []⟩ Q) :
    PWPn env (fuelN + 1)
      (.block .empty
        [.loop .empty
          [.localGet 7, .localGet 6, .i32GeU, .brIf 1,
           .localGet 5, .call FuncId.chk_expr_b, .localGet 2, .localGet 7,
           .call FuncId.chk_inst_if_loose, .localSet 9,
           .localGet 9, .i32Eqz, .brIf 2,
           .localGet 1,
           .ifElse .empty
             [.localGet 9, .call FuncId.chk_infer_sort, .localSet 10,
              .localGet 10, .i32Const 0, .i32LtS, .brIf 3,
              .localGet 3, .localGet 7, .i32Const 2, .i32Shl, .i32Add,
              .localGet 10, .i32Store 2 0]
             [.localGet 3, .localGet 7, .i32Const 2, .i32Shl, .i32Add,
              .localGet 5, .i32Store 2 0,
              .globalGet 41, .i32Eqz,
              .ifElse .empty
                [.localGet 9, .call FuncId.chk_infer_sort, .i32Const 0, .i32LtS, .brIf 4] []],
           .localGet 5, .call FuncId.chk_expr_a,
           .localGet 9, .i32Const 0,
           .localGet 5, .call FuncId.chk_expr_d,
           .call FuncId.r2_lctx_push, .localSet 12,
           .localGet 12, .i32Eqz, .brIf 2,
           .localGet 2, .localGet 7, .i32Const 2, .i32Shl, .i32Add,
           .localGet 12, .call FuncId.expr_mk_fvar, .i32Store 2 0,
           .localGet 5, .call FuncId.chk_expr_c, .localSet 5,
           .localGet 7, .i32Const 1, .i32Add, .localSet 7,
           .br 0]] :: tail)
      ⟨loc, g, m, []⟩ Q := by
  have hLbrSub := lbr_wrapBinder_sub (by rw [← hWrap]; exact hRootCl)
  let Inv : StatePred := fun s =>
    s.stack = [] ∧ s.globals 10 = g 10 ∧ s.globals 41 = 0 ∧
    (∀ k, k ≠ 5 → k ≠ 7 → k ≠ 9 → k ≠ 10 → k ≠ 12 → s.locals k = loc k) ∧
    (s.locals 7).toNat ≤ n.toNat ∧
    s.globals 6 = UInt32.ofNat (lctxBase.toNat + (s.locals 7).toNat) ∧
    ∃ A1 : ArenaValid s.mem s.globals envV (spineLctx lctx0 lctxBase.toNat bs (s.locals 7).toNat),
      ArenaMono A A1 ∧ O.inv A1 ∧ A1.exprValid (s.locals 5) ∧
      sizeOf (A1.denoteExpr (s.locals 5)) ≤ sizeOf (A.denoteExpr root) ∧
      A1.denoteExpr (s.locals 5) =
        (if isForall != 0 then wrapForall (bs.drop (s.locals 7).toNat) bodyExpr
         else wrapLam (bs.drop (s.locals 7).toNat) bodyExpr) ∧
      ArgsValid A1 spBase (s.locals 7).toNat
        ((List.range (s.locals 7).toNat).map (fun j => VExpr.fvar (UInt32.ofNat (lctxBase.toNat + 1 + j)))) ∧
      (∀ (j : Nat) (hj : j < (s.locals 7).toNat) (hjL : j < bs.length),
        let fid := UInt32.ofNat (lctxBase.toNat + 1 + j)
        let fvs := (List.range j).map (fun k => VExpr.fvar (UInt32.ofNat (lctxBase.toNat + 1 + k)))
        VLctx.find? (spineLctx lctx0 lctxBase.toNat bs j) fid = none ∧
        ∃ u : VLevel, HasType envV (spineLctx lctx0 lctxBase.toNat bs j)
          (VExpr.instantiateRevClosed fvs 0 (bs[j]'hjL).2.1) (.sort u)) ∧
      ((isForall != 0) = true → ∃ us : List VLevel, ∃ husL : us.length = (s.locals 7).toNat,
        (∀ (j : Nat) (hj : j < (s.locals 7).toNat),
          let uId := s.mem.read32 (spAux + (UInt32.ofNat j <<< (2 &&& 31)))
          A1.lvlValid uId ∧ A1.denoteLevel uId = us[j]'(by omega)) ∧
        (∀ (j : Nat) (hj : j < (s.locals 7).toNat) (hjL : j < bs.length) (hju : j < us.length),
          let fid := UInt32.ofNat (lctxBase.toNat + 1 + j)
          let fvs := (List.range j).map (fun k => VExpr.fvar (UInt32.ofNat (lctxBase.toNat + 1 + k)))
          VLctx.find? (spineLctx lctx0 lctxBase.toNat bs j) fid = none ∧
          HasType envV (spineLctx lctx0 lctxBase.toNat bs j)
            (VExpr.instantiateRevClosed fvs 0 (bs[j]'hjL).2.1) (.sort (us[j]'hju)))) ∧
      (isForall = 0 → ∀ (j : Nat) (hj : j < (s.locals 7).toNat) (hjN : j < n.toNat),
        let bId := s.mem.read32 (spAux + (UInt32.ofNat j <<< (2 &&& 31)))
        A1.exprValid bId ∧
        ∃ bd, A1.denoteExpr bId = .lam (bs[j]'(by omega)).1 (bs[j]'(by omega)).2.1 bd (bs[j]'(by omega)).2.2)
  apply pwpn_block
  refine pwpn_loop Inv ?_ ?_
  · have hl70 : (loc 7).toNat = 0 := by rw [hl7]; rfl
    refine ⟨rfl, rfl, hg41Init, fun _ _ _ _ _ _ => rfl, by rw [hl70]; exact Nat.zero_le _,
      by rw [hl70, Nat.add_zero, UInt32.ofNat_toNat]; exact hg6Init, ?_⟩
    have hEq0 : spineLctx lctx0 lctxBase.toNat bs (loc 7).toNat = lctx0 := by rw [hl70]; rfl
    dsimp only; rw [hEq0]
    refine ⟨A, ArenaMono.refl A, hInv, by rw [hl5]; exact hRootV, by rw [hl5]; exact Nat.le_refl _,
      by rw [hl5, hl70, List.drop_zero]; exact hWrap,
      ⟨by rw [hl70]; rfl, by omega, by unfold Kernel.memSizeBytes; omega, fun _ hj => by rw [hl70] at hj; cases hj⟩,
      fun _ hj => by rw [hl70] at hj; omega,
      fun _ => ⟨[], by rw [hl70]; rfl, fun _ hj => by rw [hl70] at hj; omega, fun _ hj => by rw [hl70] at hj; omega⟩,
      fun _ _ hj => by rw [hl70] at hj; omega⟩
  · intro s ⟨hstk, hg10, hg41, hlocK, hiLe, hg6, A1, hExt1, hInv1, hcurV, hcurSz, hcurD, hArgs, hDoms, hForall, hLam⟩
    rcases s with ⟨sloc, sglob, smem, sstk⟩
    dsimp only at hstk hg10 hg41 hlocK hiLe hg6 hcurV hcurSz hcurD hArgs hDoms hForall hLam; subst hstk
    have hl1' : sloc 1 = isForall := by rw [hlocK 1 (by decide) (by decide) (by decide) (by decide) (by decide), hl1]
    have hl2' : sloc 2 = spBase := by rw [hlocK 2 (by decide) (by decide) (by decide) (by decide) (by decide), hl2]
    have hl3' : sloc 3 = spAux := by rw [hlocK 3 (by decide) (by decide) (by decide) (by decide) (by decide), hl3]
    have hl6' : sloc 6 = n := by rw [hlocK 6 (by decide) (by decide) (by decide) (by decide) (by decide), hl6]
    apply pwpn_localGet; apply pwpn_localGet; apply pwpn_i32GeU; apply pwpn_brIf
    · intro hGe
      have hiEq : (sloc 7).toNat = n.toNat := by
        rw [hl6'] at hGe; simp [Wasm.boolToU32] at hGe
        have := UInt32.le_iff_toNat_le.mp hGe; omega
      have hDone : ∀ (k : Nat) (_ : k = (sloc 7).toNat) (_ : k = n.toNat)
          (A1' : ArenaValid smem sglob envV (spineLctx lctx0 lctxBase.toNat bs k)),
          ArenaMono A A1' → O.inv A1' → A1'.exprValid (sloc 5) →
          sizeOf (A1'.denoteExpr (sloc 5)) ≤ sizeOf (A.denoteExpr root) →
          A1'.denoteExpr (sloc 5) = (if isForall != 0 then wrapForall (bs.drop k) bodyExpr else wrapLam (bs.drop k) bodyExpr) →
          ArgsValid A1' spBase k ((List.range k).map (fun j => VExpr.fvar (UInt32.ofNat (lctxBase.toNat + 1 + j)))) →
          (∀ (j : Nat) (hj : j < k) (hjL : j < bs.length),
            let fid := UInt32.ofNat (lctxBase.toNat + 1 + j)
            let fvs := (List.range j).map (fun l => VExpr.fvar (UInt32.ofNat (lctxBase.toNat + 1 + l)))
            VLctx.find? (spineLctx lctx0 lctxBase.toNat bs j) fid = none ∧
            ∃ u : VLevel, HasType envV (spineLctx lctx0 lctxBase.toNat bs j)
              (VExpr.instantiateRevClosed fvs 0 (bs[j]'hjL).2.1) (.sort u)) →
          ((isForall != 0) = true → ∃ us : List VLevel, ∃ husL : us.length = k,
            (∀ (j : Nat) (hj : j < k),
              let uId := smem.read32 (spAux + (UInt32.ofNat j <<< (2 &&& 31)))
              A1'.lvlValid uId ∧ A1'.denoteLevel uId = us[j]'(by omega)) ∧
            (∀ (j : Nat) (hj : j < k) (hjL : j < bs.length) (hju : j < us.length),
              let fid := UInt32.ofNat (lctxBase.toNat + 1 + j)
              let fvs := (List.range j).map (fun l => VExpr.fvar (UInt32.ofNat (lctxBase.toNat + 1 + l)))
              VLctx.find? (spineLctx lctx0 lctxBase.toNat bs j) fid = none ∧
              HasType envV (spineLctx lctx0 lctxBase.toNat bs j)
                (VExpr.instantiateRevClosed fvs 0 (bs[j]'hjL).2.1) (.sort (us[j]'hju)))) →
          (isForall = 0 → ∀ (j : Nat) (hj : j < k) (hjN : j < n.toNat),
            let bId := smem.read32 (spAux + (UInt32.ofNat j <<< (2 &&& 31)))
            A1'.exprValid bId ∧
            ∃ bd, A1'.denoteExpr bId = .lam (bs[j]'(by omega)).1 (bs[j]'(by omega)).2.1 bd (bs[j]'(by omega)).2.2) →
          PWPn env (fuelN + 1) tail ⟨sloc, sglob, smem, []⟩ Q := by
        intro k _ hkEq A1' hE1' hI1' hV1' hSz1' hD1' hAr1' hDm1' hFo1' hLa1'
        subst hkEq; rw [List.drop_eq_nil_of_le (by omega)] at hD1'
        have hBd : A1'.denoteExpr (sloc 5) = bodyExpr := by
          by_cases hF : (isForall != 0) = true <;> simp [hF, wrapForall, wrapLam] at hD1' <;> exact hD1'
        exact hCont A1' sloc hE1' hI1' (by rw [← hiEq]; exact hg6) hg10 hg41 hlocK hV1' hBd
          (by rw [← hBd]; exact hSz1') hAr1' (fun j hj => hDm1' j (by omega) hj)
          (fun hF => let ⟨us, husL, h1, h2⟩ := hFo1' hF; ⟨us, husL, h1, fun j hj hju => h2 j (by omega) hj hju⟩)
          (fun hF0 j hj => hLa1' hF0 j hj hj)
      exact hDone (sloc 7).toNat rfl hiEq A1 hExt1 hInv1 hcurV hcurSz hcurD hArgs hDoms hForall hLam
    · intro hLt
      have hiStrict : (sloc 7).toNat < n.toNat := by rw [hl6'] at hLt; simp [Wasm.boolToU32] at hLt; exact hLt
      have hDrop : bs.drop (sloc 7).toNat = bs[(sloc 7).toNat]'(by omega) :: bs.drop ((sloc 7).toNat + 1) :=
        List.drop_eq_getElem_cons (by omega)
      let lctxK := spineLctx lctx0 lctxBase.toNat bs (sloc 7).toNat
      let fvsK := (List.range (sloc 7).toNat).map (fun j => VExpr.fvar (UInt32.ofNat (lctxBase.toNat + 1 + j)))
      have hfvsCl : ∀ x ∈ fvsK, x.looseBVarRange = 0 := by
        intro x hx; simp only [fvsK, List.mem_map] at hx; rcases hx with ⟨_, _, rfl⟩; rfl
      have hns := A1.expr_node_spec (sloc 5) hcurV
      have hDomInfo : A1.exprValid (smem.read32 (exprAddr (sloc 5) + 8)) ∧
          A1.denoteExpr (smem.read32 (exprAddr (sloc 5) + 8)) = (bs[(sloc 7).toNat]'(by omega)).2.1 ∧
          sizeOf (bs[(sloc 7).toNat]'(by omega)).2.1 < sizeOf (A1.denoteExpr (sloc 5)) := by
        by_cases hF : (isForall != 0) = true
        · rw [hcurD, if_pos hF, hDrop] at hns; simp only [wrapForall] at hns
          exact ⟨hns.2.2.1, hns.2.2.2.1, by rw [hcurD, if_pos hF, hDrop]; rcases bs[(sloc 7).toNat]'(by omega) with ⟨_, _, _⟩; simp [wrapForall]; omega⟩
        · rw [hcurD, if_neg hF, hDrop] at hns; simp only [wrapLam] at hns
          exact ⟨hns.2.2.1, hns.2.2.2.1, by rw [hcurD, if_neg hF, hDrop]; rcases bs[(sloc 7).toNat]'(by omega) with ⟨_, _, _⟩; simp [wrapLam]; omega⟩
      obtain ⟨hbV, hbD, hbSzLt⟩ := hDomInfo
      -- 1. `dom := chk_inst_if_loose (chk_expr_b cur) spBase i`
      apply pwpn_localGet
      refine pwpn_call_raw O.hEnv208 decode_spec_208 rfl ?_
      refine (exprField_pwp A1 hcurV 8 (by decide) ?_).to_pwpn fuelN
      intro _ resB htrB; simp only [spec_208, takeResults, Option.some.injEq] at htrB; rw [← htrB]
      simp only [List.cons_append, List.nil_append]
      let rB := smem.read32 (exprAddr (sloc 5) + 8)
      apply pwpn_localGet; apply pwpn_localGet
      let CB := O.substCtor lctxK smem sglob spBase (sloc 7).toNat
      refine pwpn_call_raw O.hEnv236 decode_spec_236 rfl ?_
      rw [hl2']; simp only [List.nil_append, List.cons_append]
      refine ((PWP.of_wp (chk_inst_if_loose_triple env envV lctxK spBase (sloc 7) fvsK CB
        O.hEnv80 O.hEnv130 O.hEnv131 O.hEnv132 O.hEnv211 (Or.inr (by omega)) A1 rB
        (by rw [hbD]; omega) (O.substCtor_init A1 spBase (sloc 7).toNat hInv1) hArgs
        (O.freshEpoch A1 hInv1) hbV _ rfl)).to_pwpn fuelN).weaken ?_
      intro cD stD ⟨_, rDom, hstkD, AD, hCD, hExtD, _, hDomV, hDomD⟩ hokD resD htrD
      rw [hstkD] at htrD; simp only [spec_236, takeResults, Option.some.injEq] at htrD; rw [← htrD]
      obtain ⟨hInvD, hwsD, hg6D, hg10D, hg41D⟩ := O.substCtor_out AD spBase (sloc 7).toNat hCD
      have hMonoD := ArenaMono.of_arenaExt hExtD; rw [hbD] at hDomD
      apply pwpn_localSet; apply pwpn_localGet; apply pwpn_i32Eqz; apply pwpn_brIf
      · intro _; exact hFail _ rfl
      · intro _
        have hg10D' : stD.globals 10 = g 10 := hg10D.trans hg10
        have hg6D' : stD.globals 6 = UInt32.ofNat (lctxBase.toNat + (sloc 7).toNat) := hg6D.trans hg6
        have hg41D' : stD.globals 41 = 0 := hg41D.trans hg41
        have hDomCl : (AD.denoteExpr rDom).looseBVarRange = 0 := by
          rw [hDomD]; have h1 := binder_lbr_inst_le fvsK hfvsCl (bs[(sloc 7).toNat]'(by omega)).2.1 0
          have h2 := hLbrSub.1 (sloc 7).toNat (by omega)
          simp only [fvsK, List.length_map, List.length_range] at h1
          rw [Nat.sub_eq_zero_of_le h2] at h1; exact Nat.eq_zero_of_le_zero h1
        have hDomFresh : ∀ id : VName, (stD.globals 6).toNat < id.toNat → (AD.denoteExpr rDom).occursFVar id = false := by
          intro id hid; rw [hDomD]
          have hid0 : lctxBase.toNat < id.toNat := by rw [hg6D', ofNat_toNat_lt (by omega)] at hid; omega
          have hfvsF : ∀ x ∈ fvsK, x.occursFVar id = false := by
            intro x hx; simp only [fvsK, List.mem_map, List.mem_range] at hx
            rcases hx with ⟨j, hj, rfl⟩; simp only [VExpr.occursFVar, beq_eq_false_iff_ne]
            intro heq; have h1 := congrArg UInt32.toNat heq
            rw [hg6D', ofNat_toNat_lt (by omega)] at hid; rw [ofNat_toNat_lt (by omega)] at h1; omega
          exact binder_occursFVar_inst id fvsK hfvsF _ 0
            ((occursFVar_wrapBinder_sub (by rw [← hWrap]; exact hFreshRoot id hid0)).1 (sloc 7).toNat (by omega))
        -- Shared push-and-advance continuation after the `if isForall` branch
        have hPushCont : ∀ {m2 g2} (A2 : ArenaValid m2 g2 envV lctxK) (loc2 : Nat → UInt32) (uDom : VLevel),
            ArenaMono A1 A2 → O.inv A2 →
            g2 6 = UInt32.ofNat (lctxBase.toNat + (sloc 7).toNat) → g2 10 = g 10 → g2 41 = 0 →
            (∀ k, k ≠ 5 → k ≠ 7 → k ≠ 9 → k ≠ 10 → k ≠ 12 → loc2 k = loc k) →
            loc2 5 = sloc 5 → loc2 7 = sloc 7 → loc2 9 = rDom →
            A2.exprValid rDom → A2.denoteExpr rDom = VExpr.instantiateRevClosed fvsK 0 (bs[(sloc 7).toNat]'(by omega)).2.1 →
            HasType envV lctxK (VExpr.instantiateRevClosed fvsK 0 (bs[(sloc 7).toNat]'(by omega)).2.1) (.sort uDom) →
            memAgreeOn smem m2 0x3B000000 spAux.toNat →
            ((isForall != 0) = true → ∃ us : List VLevel, ∃ husL : us.length = (sloc 7).toNat + 1,
              (∀ (j : Nat) (hj : j < (sloc 7).toNat + 1),
                let uId := m2.read32 (spAux + (UInt32.ofNat j <<< (2 &&& 31)))
                A2.lvlValid uId ∧ A2.denoteLevel uId = us[j]'(by omega)) ∧
              (∀ (j : Nat) (hj : j < (sloc 7).toNat + 1) (hjL : j < bs.length) (hju : j < us.length),
                let fid := UInt32.ofNat (lctxBase.toNat + 1 + j)
                let fvs := (List.range j).map (fun l => VExpr.fvar (UInt32.ofNat (lctxBase.toNat + 1 + l)))
                (j < (sloc 7).toNat → VLctx.find? (spineLctx lctx0 lctxBase.toNat bs j) fid = none) ∧
                HasType envV (spineLctx lctx0 lctxBase.toNat bs j)
                  (VExpr.instantiateRevClosed fvs 0 (bs[j]'hjL).2.1) (.sort (us[j]'hju)))) →
            (isForall = 0 → ∀ (j : Nat) (hj : j < (sloc 7).toNat + 1) (hjN : j < n.toNat),
              let bId := m2.read32 (spAux + (UInt32.ofNat j <<< (2 &&& 31)))
              A2.exprValid bId ∧
              ∃ bd, A2.denoteExpr bId = .lam (bs[j]'(by omega)).1 (bs[j]'(by omega)).2.1 bd (bs[j]'(by omega)).2.2) →
            PWPn env (fuelN + 1)
              [.localGet 5, .call FuncId.chk_expr_a, .localGet 9, .i32Const 0,
               .localGet 5, .call FuncId.chk_expr_d, .call FuncId.r2_lctx_push, .localSet 12,
               .localGet 12, .i32Eqz, .brIf 2,
               .localGet 2, .localGet 7, .i32Const 2, .i32Shl, .i32Add,
               .localGet 12, .call FuncId.expr_mk_fvar, .i32Store 2 0,
               .localGet 5, .call FuncId.chk_expr_c, .localSet 5,
               .localGet 7, .i32Const 1, .i32Add, .localSet 7, .br 0]
              ⟨loc2, g2, m2, []⟩
              (fun c s' => match c with
                | .normal => PWPn env (fuelN + 1) [] s' (fun c st1 => match c with
                    | .normal | .br 0 => PWPn env (fuelN + 1) tail st1 Q
                    | .br (d + 1) => Q (.br d) st1 | .ret => Q .ret st1)
                | .br 0 => Inv s'
                | .br (d + 1) => match Control.br d with
                    | .normal | .br 0 => PWPn env (fuelN + 1) tail s' Q
                    | .br (d' + 1) => Q (.br d') s' | .ret => Q .ret s'
                | .ret => Q .ret s') := by
          intro m2 g2 A2 loc2 uDom hMono12 hInv2 hg6_2 hg10_2 hg41_2 hloc2K hl5_2 hl7_2 hl9_2
            hDomV2 hDomD2 hDomSort2 hAg2 hFor2 hLam2
          have hl2_2 : loc2 2 = spBase := by rw [hloc2K 2 (by decide) (by decide) (by decide) (by decide) (by decide), hl2]
          have hcurV2 : A2.exprValid (sloc 5) := (hMono12.1 _ hcurV).1
          apply pwpn_localGet; rw [hl5_2]
          refine pwpn_call_raw O.hEnv207 decode_spec_207 rfl ?_
          refine (exprField_pwp A2 hcurV2 4 (by decide) ?_).to_pwpn fuelN
          intro _ resA htrA; simp only [spec_207, takeResults, Option.some.injEq] at htrA; rw [← htrA]
          simp only [List.cons_append, List.nil_append]
          apply pwpn_localGet; rw [hl9_2]; apply pwpn_i32Const; apply pwpn_localGet; rw [hl5_2]
          refine pwpn_call_raw O.hEnv210 decode_spec_210 rfl ?_
          refine (exprField_pwp A2 hcurV2 16 (by decide) ?_).to_pwpn fuelN
          intro _ resD2 htrD2; simp only [spec_210, takeResults, Option.some.injEq] at htrD2; rw [← htrD2]
          simp only [List.cons_append, List.nil_append]
          obtain ⟨spP, bP, hEP, hDP, hPP, hRP, hPush⟩ := O.lctxPush_pwp A2 hInv2
            (m2.read32 (exprAddr (sloc 5) + 4)) rDom 0 (m2.read32 (exprAddr (sloc 5) + 16)) hDomV2 rfl
          refine pwpn_call_raw hEP hDP (by rw [hPP]; rfl) ?_
          refine (hPush.to_pwpn fuelN).weaken ?_
          intro cP stP hP hokP resP htrP
          rw [hRP] at htrP; obtain ⟨fid, rfl⟩ := takeResults_one_eq htrP
          obtain ⟨hszP, hwsP, hg10P, hg41P, hPOk⟩ := hP hokP fid htrP
          simp only [List.cons_append, List.nil_append]
          apply pwpn_localSet; apply pwpn_localGet; apply pwpn_i32Eqz; apply pwpn_brIf
          · intro _; exact hFail _ rfl
          · intro hfidNz
            have hfidNe : fid ≠ 0 := by
              simp only [setAt, beq_self_eq_true, ↓reduceIte, Wasm.boolToU32] at hfidNz
              intro h; subst h; simp at hfidNz
            obtain ⟨hfidEq, hg6P, _, hFreshP, AP, hMonoP, hInvP⟩ := hPOk hfidNe
            have hfidVal : fid = UInt32.ofNat (lctxBase.toNat + 1 + (sloc 7).toNat) := by
              rw [hfidEq, hg6_2]; apply UInt32.toNat_inj.mp
              rw [UInt32.toNat_add, ofNat_toNat_lt (by omega), ofNat_toNat_lt (by omega)]
              have : (1 : UInt32).toNat = 1 := rfl; omega
            have hlctxNext : { fvarId := fid, type := A2.denoteExpr rDom, val? := none } :: lctxK =
                spineLctx lctx0 lctxBase.toNat bs ((sloc 7).toNat + 1) := by
              rw [spineLctx_step lctx0 lctxBase.toNat bs (sloc 7).toNat (by omega), hfidVal, hDomD2]
            have hPushLctx : ∀ lctx' : VLctx,
                { fvarId := fid, type := A2.denoteExpr rDom, val? := none } :: lctxK = lctx' →
                ∃ AP' : ArenaValid stP.mem stP.globals envV lctx', ArenaMono A2 AP' ∧ O.inv AP' := by
              rintro _ rfl; exact ⟨AP, hMonoP, hInvP⟩
            obtain ⟨AP', hMono2P', hInvP'⟩ := hPushLctx _ hlctxNext
            apply pwpn_localGet; apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Shl; apply pwpn_i32Add
            apply pwpn_localGet
            simp only [setAt, show (2 == 12) = false by decide, show (7 == 12) = false by decide,
              Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, hl2_2, hl7_2]
            obtain ⟨spF, bF, hEF, hDF, hPF, hRF, hMkFv⟩ := O.mkFVar_pwp AP' hInvP' fid
            refine pwpn_call_raw hEF hDF (by rw [hPF]; rfl) ?_
            refine (hMkFv.to_pwpn fuelN).weaken ?_
            intro cF stF hF hokF resF htrF
            rw [hRF] at htrF; obtain ⟨fvNode, rfl⟩ := takeResults_one_eq htrF
            obtain ⟨_, hwsF, hg6F, hg10F, hg41F, AF, hMonoF, hInvF, hfvV, hfvD⟩ := hF hokF fvNode htrF
            simp only [List.cons_append, List.nil_append]
            have ⟨hAddr1Eq, hAddr1Lo, hAddr1Hi⟩ := wsB_slot_addr (base := spBase) (idx := sloc 7) hBaseLo (by omega)
            apply pwpn_i32Store_raw; intro ea1 hea1 _
            have hea1Eq : ea1 = spBase + (sloc 7 <<< (2 &&& 31)) := by simp [effectiveAddr] at hea1; exact hea1.2.symm
            subst hea1Eq
            let m3 := write32Raw stF.mem (spBase + (sloc 7 <<< (2 &&& 31))) fvNode
            have hm3Disj : ∀ x : UInt32, (x.toNat < O.spFloor.toNat ∨ 0x3C000000 ≤ x.toNat) → m3.read8 x = stF.mem.read8 x := by
              intro x hx; rw [hFloorEq] at hx
              exact Wasm.Hoare.write32Raw_read8_disjoint (by omega)
                (Or.elim hx (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
            let AM3 := Proofs.InferAppBinder.ArenaValid.of_workStackB_mod (m' := m3) AF rfl (fun _ _ => rfl)
              (fun x hx => hm3Disj x (Or.elim hx (fun h => Or.inl (by rw [hFloorEq]; omega)) Or.inr))
            have hInvM3 : O.inv AM3 := O.inv_wsB (m' := m3) AF rfl (fun _ _ => rfl) (by rw [hFloorEq, hg10F, hg10P, hg10_2]; omega) hm3Disj hInvF
            have hMono2M3 : ArenaMono A2 AM3 := ArenaMono.trans hMono2P' (ArenaMono.trans hMonoF ⟨fun _ h => ⟨h, rfl⟩, fun _ h => ⟨h, rfl⟩⟩)
            have hMono1M3 : ArenaMono A1 AM3 := ArenaMono.trans hMono12 hMono2M3
            have hcurVM3 : AM3.exprValid (sloc 5) := (hMono1M3.1 _ hcurV).1
            apply pwpn_localGet
            simp only [setAt, show (5 == 12) = false by decide, Bool.false_eq_true, ↓reduceIte, hl5_2]
            refine pwpn_call_raw O.hEnv209 decode_spec_209 rfl ?_
            refine (exprField_pwp AM3 hcurVM3 12 (by decide) ?_).to_pwpn fuelN
            intro _ resC htrC; simp only [spec_209, takeResults, Option.some.injEq] at htrC; rw [← htrC]
            simp only [List.cons_append, List.nil_append]
            let rNext := m3.read32 (exprAddr (sloc 5) + 12)
            have hNextInfo : AM3.exprValid rNext ∧
                AM3.denoteExpr rNext = (if isForall != 0 then wrapForall (bs.drop ((sloc 7).toNat + 1)) bodyExpr
                  else wrapLam (bs.drop ((sloc 7).toNat + 1)) bodyExpr) ∧
                sizeOf (AM3.denoteExpr rNext) ≤ sizeOf (A.denoteExpr root) := by
              have hns3 := AM3.expr_node_spec (sloc 5) hcurVM3
              rw [(hMono1M3.1 _ hcurV).2] at hns3
              by_cases hF : (isForall != 0) = true
              · rw [hcurD, if_pos hF, hDrop] at hns3; simp only [wrapForall] at hns3
                refine ⟨hns3.2.2.2.2.1, by rw [if_pos hF]; exact hns3.2.2.2.2.2.1, ?_⟩
                rw [hns3.2.2.2.2.2.1]
                have hlt : sizeOf (wrapForall (bs.drop ((sloc 7).toNat + 1)) bodyExpr) < sizeOf (A1.denoteExpr (sloc 5)) := by
                  rw [hcurD, if_pos hF, hDrop]; rcases bs[(sloc 7).toNat]'(by omega) with ⟨_, _, _⟩; simp [wrapForall]; omega
                omega
              · rw [hcurD, if_neg hF, hDrop] at hns3; simp only [wrapLam] at hns3
                refine ⟨hns3.2.2.2.2.1, by rw [if_neg hF]; exact hns3.2.2.2.2.2.1, ?_⟩
                rw [hns3.2.2.2.2.2.1]
                have hlt : sizeOf (wrapLam (bs.drop ((sloc 7).toNat + 1)) bodyExpr) < sizeOf (A1.denoteExpr (sloc 5)) := by
                  rw [hcurD, if_neg hF, hDrop]; rcases bs[(sloc 7).toNat]'(by omega) with ⟨_, _, _⟩; simp [wrapLam]; omega
                omega
            obtain ⟨hNextV, hNextD, hNextSz⟩ := hNextInfo
            apply pwpn_localSet; apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Add; apply pwpn_localSet
            apply pwpn_br
            have hiAddNat : (sloc 7 + 1).toNat = (sloc 7).toNat + 1 := by
              rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl]; omega
            have hws2F : memAgreeOn m2 stF.mem 0x3B000000 (g 10).toNat := by
              have h1 : memAgreeOn m2 stP.mem 0x3B000000 (g 10).toNat := by rw [← hg10_2]; exact hwsP
              have hg10P' : stP.globals 10 = g 10 := hg10P.trans hg10_2
              have h2 : memAgreeOn stP.mem stF.mem 0x3B000000 (g 10).toNat := by rw [← hg10P']; exact hwsF
              exact memAgreeOn_trans h1 h2
            have hAuxRead : ∀ (j : Nat), j < n.toNat →
                m3.read32 (spAux + (UInt32.ofNat j <<< (2 &&& 31))) = m2.read32 (spAux + (UInt32.ofNat j <<< (2 &&& 31))) := by
              intro j hj
              have ⟨hEqJ, hLoJ, _⟩ := wsB_slot_addr (base := spAux) (idx := UInt32.ofNat j) (by omega) (by rw [ofNat_toNat_lt (by omega)]; omega)
              rw [ofNat_toNat_lt (by omega)] at hEqJ
              have h1 : m3.read32 (spAux + (UInt32.ofNat j <<< (2 &&& 31))) = stF.mem.read32 (spAux + (UInt32.ofNat j <<< (2 &&& 31))) :=
                Wasm.Hoare.write32Raw_read32_disjoint (by omega) (by omega) (Or.inr (by omega))
              rw [h1]; exact (read32_eq_of_memAgreeOn hws2F hLoJ (by omega) (by omega)).symm
            have hArgsNext : ArgsValid AM3 spBase ((sloc 7).toNat + 1)
                ((List.range ((sloc 7).toNat + 1)).map (fun j => VExpr.fvar (UInt32.ofNat (lctxBase.toNat + 1 + j)))) := by
              refine ⟨by simp, by omega, by unfold Kernel.memSizeBytes; omega, fun j hj => ?_⟩
              have hjLt : j < (sloc 7).toNat + 1 := by simpa using hj
              simp only [List.getElem_map, List.getElem_range]
              by_cases hjeq : j = (sloc 7).toNat
              · subst hjeq
                have hEqAddr : spBase + UInt32.ofNat ((sloc 7).toNat * 4) = spBase + (sloc 7 <<< (2 &&& 31)) := by
                  apply UInt32.toNat_inj.mp; rw [UInt32.toNat_add, ofNat_toNat_lt (by omega), hAddr1Eq]; omega
                rw [hEqAddr, Wasm.Hoare.write32Raw_read32_same (by omega)]
                exact ⟨hfvV, hfvD.trans (by rw [hfidVal])⟩
              · have hAddrJ : (spBase + UInt32.ofNat (j * 4)).toNat = spBase.toNat + j * 4 := by
                  rw [UInt32.toNat_add, ofNat_toNat_lt (by omega)]; omega
                have h1 : m3.read32 (spBase + UInt32.ofNat (j * 4)) = stF.mem.read32 (spBase + UInt32.ofNat (j * 4)) :=
                  Wasm.Hoare.write32Raw_read32_disjoint (by omega) (by omega) (Or.inl (by omega))
                have h2 : stF.mem.read32 (spBase + UInt32.ofNat (j * 4)) = m2.read32 (spBase + UInt32.ofNat (j * 4)) :=
                  (read32_eq_of_memAgreeOn hws2F (by omega) (by omega) (by omega)).symm
                have h3 : m2.read32 (spBase + UInt32.ofNat (j * 4)) = smem.read32 (spBase + UInt32.ofNat (j * 4)) :=
                  (read32_eq_of_memAgreeOn hAg2 (by omega) (by omega) (by omega)).symm
                rw [h1, h2, h3]
                have ⟨hv, hd⟩ := hArgs.2.2.2 j (by simp; omega)
                simp only [List.getElem_map, List.getElem_range] at hd
                exact ⟨(hMono1M3.1 _ hv).1, (hMono1M3.1 _ hv).2.trans hd⟩
            have hLoc7Set : (setAt (setAt (setAt loc2 12 fid) 5 rNext) 7 ((setAt (setAt loc2 12 fid) 5 rNext) 7 + 1)) 7 = sloc 7 + 1 := by
              simp [setAt, hl7_2]
            have hLoc5Set : (setAt (setAt (setAt loc2 12 fid) 5 rNext) 7 ((setAt (setAt loc2 12 fid) 5 rNext) 7 + 1)) 5 = rNext := by
              simp [setAt]
            refine ⟨rfl, hg10F.trans (hg10P.trans hg10_2), hg41F.trans (hg41P.trans hg41_2),
              fun k hk5 hk7 hk9 hk10 hk12 => by simp [setAt, hk5, hk7, hk12, hloc2K k hk5 hk7 hk9 hk10 hk12],
              by dsimp only; rw [hLoc7Set, hiAddNat]; omega,
              by dsimp only; rw [hLoc7Set, hiAddNat, hg6F, hg6P, hfidVal]; congr 1; omega, ?_⟩
            have hEqLctx : spineLctx lctx0 lctxBase.toNat bs
                ((setAt (setAt (setAt loc2 12 fid) 5 rNext) 7 ((setAt (setAt loc2 12 fid) 5 rNext) 7 + 1)) 7).toNat =
                spineLctx lctx0 lctxBase.toNat bs ((sloc 7).toNat + 1) := by rw [hLoc7Set, hiAddNat]
            dsimp only; rw [hEqLctx]
            refine ⟨AM3, ArenaMono.trans hExt1 hMono1M3, hInvM3,
              by rw [hLoc5Set]; exact hNextV,
              by rw [hLoc5Set]; exact hNextSz,
              by rw [hLoc5Set, hLoc7Set, hiAddNat]; exact hNextD,
              by rw [hLoc7Set, hiAddNat]; exact hArgsNext,
              fun j hj hjL => by
                rw [hLoc7Set, hiAddNat] at hj
                by_cases hjeq : j = (sloc 7).toNat
                · subst hjeq; exact ⟨by rw [← hfidVal]; exact hFreshP, uDom, hDomSort2⟩
                · exact hDoms j (by omega) hjL,
              fun hF => by
                obtain ⟨us, husL, huAux, huTy⟩ := hFor2 hF
                refine ⟨us, by rw [hLoc7Set, hiAddNat]; exact husL, fun j hj => ?_, fun j hj hjL hju => ?_⟩
                · rw [hLoc7Set, hiAddNat] at hj
                  rw [hAuxRead j (by omega)]
                  obtain ⟨hv, hd⟩ := huAux j hj
                  exact ⟨(hMono2M3.2 _ hv).1, (hMono2M3.2 _ hv).2.trans hd⟩
                · rw [hLoc7Set, hiAddNat] at hj
                  obtain ⟨hFr, hTy⟩ := huTy j hj hjL hju
                  by_cases hjeq : j = (sloc 7).toNat
                  · subst hjeq; exact ⟨by rw [← hfidVal]; exact hFreshP, hTy⟩
                  · exact ⟨hFr (by omega), hTy⟩,
              fun hF0 j hj hjN => by
                rw [hLoc7Set, hiAddNat] at hj
                rw [hAuxRead j hjN]
                obtain ⟨hv, bd, hd⟩ := hLam2 hF0 j hj hjN
                exact ⟨(hMono2M3.1 _ hv).1, bd, (hMono2M3.1 _ hv).2.trans hd⟩⟩
        -- 2. Branch on `isForall` (`loc 1`)
        apply pwpn_localGet
        simp only [setAt, show (1 == 9) = false by decide, Bool.false_eq_true, ↓reduceIte, hl1']
        apply pwpn_ifElse
        · intro hFTrue
          apply pwpn_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
          refine pwpn_call_raw O.hEnv235 decode_spec_235 rfl ?_
          refine (O.inferSort_pwpn AD hInvD rDom hDomV hDomCl (by rw [hg10D']; omega) (by rw [hg10D']; omega)
            hg41D' hDomFresh).weaken ?_
          intro cS stS hS hokS resS htrS
          simp only [spec_235] at htrS; obtain ⟨uId, rfl⟩ := takeResults_one_eq htrS
          have hSOk := hS hokS uId htrS
          simp only [List.cons_append, List.nil_append]
          apply pwpn_localSet; apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32LtS; apply pwpn_brIf
          · intro _; exact hFail _ rfl
          · intro huGe0
            have huNonneg : toInt32 uId ≥ 0 := by
              simp only [setAt, beq_self_eq_true, ↓reduceIte, Wasm.boolToU32] at huGe0
              by_cases hlt : toInt32 uId < toInt32 0
              · simp [hlt] at huGe0
              · have hz : toInt32 0 = 0 := rfl; omega
            obtain ⟨hwsS, hg6S, hg10S, hg41S, AS, hMonoS, hInvS, huV, hDomSort⟩ := hSOk huNonneg
            have ⟨hAddrAuxEq, hAddrAuxLo, hAddrAuxHi⟩ := wsB_slot_addr (base := spAux) (idx := sloc 7) (by omega) (by omega)
            apply pwpn_localGet; apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Shl; apply pwpn_i32Add
            apply pwpn_localGet
            simp only [setAt, show (3 == 10) = false by decide, show (3 == 9) = false by decide,
              show (7 == 10) = false by decide, show (7 == 9) = false by decide,
              Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, hl3']
            apply pwpn_i32Store_raw; intro eaA heaA _
            have heaAEq : eaA = spAux + (sloc 7 <<< (2 &&& 31)) := by simp [effectiveAddr] at heaA; exact heaA.2.symm
            subst heaAEq
            let mA := write32Raw stS.mem (spAux + (sloc 7 <<< (2 &&& 31))) uId
            have hmADisj : ∀ x : UInt32, (x.toNat < O.spFloor.toNat ∨ 0x3C000000 ≤ x.toNat) → mA.read8 x = stS.mem.read8 x := by
              intro x hx; rw [hFloorEq] at hx
              exact Wasm.Hoare.write32Raw_read8_disjoint (by omega)
                (Or.elim hx (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
            let AA := Proofs.InferAppBinder.ArenaValid.of_workStackB_mod (m' := mA) AS rfl (fun _ _ => rfl)
              (fun x hx => hmADisj x (Or.elim hx (fun h => Or.inl (by rw [hFloorEq]; omega)) Or.inr))
            have hInvA : O.inv AA := O.inv_wsB (m' := mA) AS rfl (fun _ _ => rfl) (by rw [hFloorEq, hg10S, hg10D']; omega) hmADisj hInvS
            have hMono1A : ArenaMono A1 AA := ArenaMono.trans hMonoD (ArenaMono.trans hMonoS ⟨fun _ h => ⟨h, rfl⟩, fun _ h => ⟨h, rfl⟩⟩)
            have hws1S : memAgreeOn smem stS.mem 0x3B000000 (g 10).toNat := by
              have h1 : memAgreeOn smem stD.mem 0x3B000000 (g 10).toNat := by rw [← hg10]; exact hwsD
              have h2 : memAgreeOn stD.mem stS.mem 0x3B000000 (g 10).toNat := by rw [← hg10D']; exact hwsS
              exact memAgreeOn_trans h1 h2
            have hAgA : memAgreeOn smem mA 0x3B000000 spAux.toNat := fun x hx1 hx2 => by
              have h1 : mA.read8 x = stS.mem.read8 x :=
                Wasm.Hoare.write32Raw_read8_disjoint (by omega) (Or.inl (by omega))
              rw [h1]; exact hws1S x hx1 (by omega)
            apply pwpn_nil
            refine hPushCont AA (setAt (setAt sloc 9 rDom) 10 uId) (AS.denoteLevel uId) hMono1A hInvA
              (hg6S.trans hg6D') (hg10S.trans hg10D') (hg41S.trans hg41D')
              (fun k hk5 hk7 hk9 hk10 hk12 => by simp [setAt, hk9, hk10, hlocK k hk5 hk7 hk9 hk10 hk12])
              (by simp [setAt]) (by simp [setAt]) (by simp [setAt])
              (hMonoS.1 _ hDomV).1 ((hMonoS.1 _ hDomV).2.trans hDomD)
              (by rw [← hDomD]; exact hDomSort) hAgA ?_ (fun hF0 => by simp [hF0] at hFTrue)
            intro _
            obtain ⟨us, husL, huAux, huTy⟩ := hForall hFTrue
            refine ⟨us ++ [AS.denoteLevel uId], by simp [husL], fun j hj => ?_, fun j hj hjL hju => ?_⟩
            · by_cases hjeq : j = (sloc 7).toNat
              · subst hjeq; rw [UInt32.ofNat_toNat, Wasm.Hoare.write32Raw_read32_same (by omega)]
                refine ⟨huV, ?_⟩
                rw [List.getElem_append_right (Nat.le_of_eq husL)]
                simp only [husL, Nat.sub_self, List.getElem_cons_zero]; rfl
              · have ⟨hEqJ, hLoJ, _⟩ := wsB_slot_addr (base := spAux) (idx := UInt32.ofNat j) (by omega) (by rw [ofNat_toNat_lt (by omega)]; omega)
                rw [ofNat_toNat_lt (by omega)] at hEqJ
                have h1 : mA.read32 (spAux + (UInt32.ofNat j <<< (2 &&& 31))) = stS.mem.read32 (spAux + (UInt32.ofNat j <<< (2 &&& 31))) :=
                  Wasm.Hoare.write32Raw_read32_disjoint (by omega) (by omega) (Or.inl (by omega))
                rw [h1, (read32_eq_of_memAgreeOn hws1S hLoJ (by omega) (by omega)).symm]
                obtain ⟨hv, hd⟩ := huAux j (by omega)
                exact ⟨(hMono1A.2 _ hv).1, (hMono1A.2 _ hv).2.trans (hd.trans (by rw [List.getElem_append_left (by omega)]))⟩
            · by_cases hjeq : j = (sloc 7).toNat
              · subst hjeq
                refine ⟨fun hlt => absurd hlt (Nat.lt_irrefl _), ?_⟩
                rw [List.getElem_append_right (Nat.le_of_eq husL)]
                simp only [husL, Nat.sub_self, List.getElem_cons_zero]
                rw [← hDomD]; exact hDomSort
              · have := huTy j (by omega) hjL (by omega)
                exact ⟨fun _ => this.1, by rw [List.getElem_append_left (by omega)]; exact this.2⟩
        · intro hFFalse
          have hF0 : isForall = 0 := by
            by_cases h : isForall = 0
            · exact h
            · simp [h] at hFFalse
          have ⟨hAddrAuxEq, hAddrAuxLo, hAddrAuxHi⟩ := wsB_slot_addr (base := spAux) (idx := sloc 7) (by omega) (by omega)
          apply pwpn_localGet; apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Shl; apply pwpn_i32Add
          apply pwpn_localGet
          simp only [setAt, show (3 == 9) = false by decide, show (7 == 9) = false by decide,
            show (5 == 9) = false by decide, Bool.false_eq_true, ↓reduceIte, hl3']
          apply pwpn_i32Store_raw; intro eaL heaL _
          have heaLEq : eaL = spAux + (sloc 7 <<< (2 &&& 31)) := by simp [effectiveAddr] at heaL; exact heaL.2.symm
          subst heaLEq
          let mL := write32Raw stD.mem (spAux + (sloc 7 <<< (2 &&& 31))) (sloc 5)
          have hmLDisj : ∀ x : UInt32, (x.toNat < O.spFloor.toNat ∨ 0x3C000000 ≤ x.toNat) → mL.read8 x = stD.mem.read8 x := by
            intro x hx; rw [hFloorEq] at hx
            exact Wasm.Hoare.write32Raw_read8_disjoint (by omega)
              (Or.elim hx (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
          let AL := Proofs.InferAppBinder.ArenaValid.of_workStackB_mod (m' := mL) AD rfl (fun _ _ => rfl)
            (fun x hx => hmLDisj x (Or.elim hx (fun h => Or.inl (by rw [hFloorEq]; omega)) Or.inr))
          have hInvL : O.inv AL := O.inv_wsB (m' := mL) AD rfl (fun _ _ => rfl) (by rw [hFloorEq, hg10D']; omega) hmLDisj hInvD
          apply pwpn_globalGet; apply pwpn_i32Eqz; apply pwpn_ifElse
          · intro _
            apply pwpn_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
            refine pwpn_call_raw O.hEnv235 decode_spec_235 rfl ?_
            refine (O.inferSort_pwpn AL hInvL rDom hDomV hDomCl (by rw [hg10D']; omega) (by rw [hg10D']; omega)
              hg41D' hDomFresh).weaken ?_
            intro cS stS hS hokS resS htrS
            simp only [spec_235] at htrS; obtain ⟨uId, rfl⟩ := takeResults_one_eq htrS
            have hSOk := hS hokS uId htrS
            simp only [List.cons_append, List.nil_append]
            apply pwpn_i32Const; apply pwpn_i32LtS; apply pwpn_brIf
            · intro _; exact hFail _ rfl
            · intro huGe0
              have huNonneg : toInt32 uId ≥ 0 := by
                simp only [Wasm.boolToU32] at huGe0
                by_cases hlt : toInt32 uId < toInt32 0
                · simp [hlt] at huGe0
                · have hz : toInt32 0 = 0 := rfl; omega
              obtain ⟨hwsS, hg6S, hg10S, hg41S, AS, hMonoS, hInvS, _, hDomSort⟩ := hSOk huNonneg
              have hMono1S : ArenaMono A1 AS := ArenaMono.trans hMonoD (ArenaMono.trans ⟨fun _ h => ⟨h, rfl⟩, fun _ h => ⟨h, rfl⟩⟩ hMonoS)
              have hAgS : memAgreeOn smem stS.mem 0x3B000000 spAux.toNat := fun x hx1 hx2 => by
                have h1 : stS.mem.read8 x = mL.read8 x := (hwsS x hx1 (by rw [hg10D']; omega)).symm
                have h2 : mL.read8 x = stD.mem.read8 x :=
                  Wasm.Hoare.write32Raw_read8_disjoint (by omega) (Or.inl (by omega))
                rw [h1, h2]; exact hwsD x hx1 (by rw [hg10]; omega)
              apply pwpn_nil; apply pwpn_nil
              refine hPushCont AS (setAt sloc 9 rDom) (AS.denoteLevel uId) hMono1S hInvS
                (hg6S.trans hg6D') (hg10S.trans hg10D') (hg41S.trans hg41D')
                (fun k hk5 hk7 hk9 hk10 hk12 => by simp [setAt, hk9, hlocK k hk5 hk7 hk9 hk10 hk12])
                (by simp [setAt]) (by simp [setAt]) (by simp [setAt])
                (hMonoS.1 _ hDomV).1 ((hMonoS.1 _ hDomV).2.trans hDomD)
                (by rw [← hDomD]; exact hDomSort) hAgS (fun hF => by simp [hF0] at hF) ?_
              intro _ j hj hjN
              have ⟨hEqJ, hLoJ, _⟩ := wsB_slot_addr (base := spAux) (idx := UInt32.ofNat j) (by omega) (by rw [ofNat_toNat_lt (by omega)]; omega)
              rw [ofNat_toNat_lt (by omega)] at hEqJ
              rw [(read32_eq_of_memAgreeOn hwsS hLoJ (by rw [hg10D']; omega) (by omega)).symm]
              by_cases hjeq : j = (sloc 7).toNat
              · subst hjeq; rw [UInt32.ofNat_toNat, Wasm.Hoare.write32Raw_read32_same (by omega)]
                refine ⟨(hMono1S.1 _ hcurV).1, wrapLam (bs.drop ((sloc 7).toNat + 1)) bodyExpr, ?_⟩
                rw [(hMono1S.1 _ hcurV).2, hcurD]; simp only [hFFalse, Bool.false_eq_true, ↓reduceIte]; rw [hDrop]; rfl
              · have h1 : mL.read32 (spAux + (UInt32.ofNat j <<< (2 &&& 31))) = stD.mem.read32 (spAux + (UInt32.ofNat j <<< (2 &&& 31))) :=
                  Wasm.Hoare.write32Raw_read32_disjoint (by omega) (by omega) (Or.inl (by omega))
                rw [h1, (read32_eq_of_memAgreeOn hwsD hLoJ (by rw [hg10]; omega) (by omega)).symm]
                obtain ⟨hv, bd, hd⟩ := hLam hF0 j (by omega) hjN
                exact ⟨(hMono1S.1 _ hv).1, bd, (hMono1S.1 _ hv).2.trans hd⟩
          · intro hg41Nz; simp [hg41D', Wasm.boolToU32] at hg41Nz

end Proofs.InferAppBinder
