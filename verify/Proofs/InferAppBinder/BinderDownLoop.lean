import Proofs.InferAppBinder.BinderDownHelpers

/-!
  `Proofs.InferAppBinder.BinderDownLoop` — Real Wasm32 Bytecode Proof for the Binder Down-Loop
  (`$down`, lines 44–70 of `spec_240`), composing `chk_inst_if_loose_triple` (func 236 -> func 132 ->
  `Proofs.SubstRec`, ZERO assumed substitution!), `chk_infer_sort_ops_pwp`, and `chk_infer_binder_down_push_pwp`.
-/

namespace Proofs.InferAppBinder

open Wasm Wasm.Hoare Wasm.VCG Spec Generated.All Generated.Vertical
open Proofs.VerticalCore Proofs.SubstRec Proofs.SubstAbstract

/-- **Down-Loop Bytecode Theorem (`$down`, lines 44–70 of `spec_240`)**:
    Directly verifies the real Wasm32 bytecode of the binder down-loop over `ByteMem`,
    composing `chk_inst_if_loose_triple` (func 236 -> func 132 -> `Proofs.SubstRec`, ZERO
    assumed substitution!), `chk_infer_sort_ops_pwp` (func 235), `r2_lctx_push`, and `expr_mk_fvar`. -/
theorem chk_infer_binder_down_loop_pwp
    {env : ModuleEnv} {envV : VEnv} {lctx0 : VLctx}
    (O : BinderOps env envV)
    {m g} (A : ArenaValid m g envV lctx0) (hInv : O.inv A)
    (loc : Nat → UInt32) (root isForall spBase spAux lctxBase n : UInt32)
    (bs : List (VName × VExpr × UInt32)) (bodyExpr : VExpr)
    (hl1 : loc 1 = isForall) (hl2 : loc 2 = spBase) (hl3 : loc 3 = spAux)
    (hl5 : loc 5 = root) (hl6 : loc 6 = n) (hl7 : loc 7 = 0)
    (hg6Init : g 6 = lctxBase)
    (hInferOnly : isForall = 0 → g 41 = 0)
    (hbsLen : bs.length = n.toNat)
    (hBaseLo : 0x3B000000 ≤ spBase.toNat)
    (hAuxEq : spAux.toNat = spBase.toNat + n.toNat * 4)
    (hAuxHi : spAux.toNat + n.toNat * 4 ≤ 0x3C000000)
    (hLctxBnd : lctxBase.toNat + n.toNat < 2 ^ 32)
    (hRootV : A.exprValid root) (hSzRoot : sizeOf (A.denoteExpr root) < 2 ^ 32)
    (hWrap : A.denoteExpr root =
      if isForall != 0 then wrapForall bs bodyExpr else wrapLam bs bodyExpr)
    {tail : List Instr} {Q : CtrlPred}
    (hFail : ∀ s : ByteState, s.stack = [] → Kernel.memSizeBytes ≤ s.mem.sizeBytes → Q (.br 0) s)
    (hCont : ∀ {m' g'} (A' : ArenaValid m' g' envV (spineLctx lctx0 lctxBase.toNat bs n.toNat))
      (loc' : Nat → UInt32),
      ArenaMono A A' → O.inv A' →
      g' 6 = UInt32.ofNat (lctxBase.toNat + n.toNat) → g' 10 = g 10 → g' 41 = g 41 →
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
      PWP env tail ⟨loc', g', m', []⟩ Q) :
    PWP env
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
  let Inv := BinderDownInv O A loc root isForall spBase spAux lctxBase n bs bodyExpr hbsLen
  apply pwp_block
  refine pwp_loop Inv ?_ ?_
  · have hl7Nat : (loc 7).toNat = 0 := by rw [hl7]; rfl
    refine ⟨rfl, rfl, rfl, fun _ _ _ _ _ _ => rfl, by dsimp only; omega,
      by dsimp only; rw [hl7Nat, hg6Init]; simp [UInt32.ofNat_toNat], ?_⟩
    dsimp only
    have hInit : ∀ (k : Nat) (hk : k = 0),
        ∃ A1 : ArenaValid m g envV (spineLctx lctx0 lctxBase.toNat bs k),
          ArenaMono A A1 ∧ O.inv A1 ∧ A1.exprValid (loc 5) ∧
          sizeOf (A1.denoteExpr (loc 5)) ≤ sizeOf (A.denoteExpr root) ∧
          A1.denoteExpr (loc 5) =
            (if isForall != 0 then wrapForall (bs.drop k) bodyExpr else wrapLam (bs.drop k) bodyExpr) ∧
          ArgsValid A1 spBase k ((List.range k).map (fun j => VExpr.fvar (UInt32.ofNat (lctxBase.toNat + 1 + j)))) ∧
          (∀ (j : Nat) (hj : j < k),
            let fid := UInt32.ofNat (lctxBase.toNat + 1 + j)
            let fvs := (List.range j).map (fun k => VExpr.fvar (UInt32.ofNat (lctxBase.toNat + 1 + k)))
            VLctx.find? (spineLctx lctx0 lctxBase.toNat bs j) fid = none ∧
            ∃ u : VLevel, HasType envV (spineLctx lctx0 lctxBase.toNat bs j)
              (VExpr.instantiateRevClosed fvs 0 (bs[j]'(by omega)).2.1) (.sort u)) ∧
          ((isForall != 0) = true → ∃ us : List VLevel, ∃ husL : us.length = k,
            (∀ (j : Nat) (hj : j < k),
              let uId := m.read32 (spAux + (UInt32.ofNat j <<< (2 &&& 31)))
              A1.lvlValid uId ∧ A1.denoteLevel uId = us[j]'(by omega)) ∧
            (∀ (j : Nat) (hj : j < k),
              let fid := UInt32.ofNat (lctxBase.toNat + 1 + j)
              let fvs := (List.range j).map (fun k => VExpr.fvar (UInt32.ofNat (lctxBase.toNat + 1 + k)))
              VLctx.find? (spineLctx lctx0 lctxBase.toNat bs j) fid = none ∧
              HasType envV (spineLctx lctx0 lctxBase.toNat bs j)
                (VExpr.instantiateRevClosed fvs 0 (bs[j]'(by omega)).2.1) (.sort (us[j]'(by omega))))) ∧
          (isForall = 0 → ∀ (j : Nat) (hj : j < k),
            let bId := m.read32 (spAux + (UInt32.ofNat j <<< (2 &&& 31)))
            A1.exprValid bId ∧
            ∃ bd, A1.denoteExpr bId = .lam (bs[j]'(by omega)).1 (bs[j]'(by omega)).2.1 bd (bs[j]'(by omega)).2.2) := by
      rintro _ rfl
      exact ⟨A, ArenaMono.refl A, hInv, by rw [hl5]; exact hRootV, by rw [hl5]; exact Nat.le_refl _,
        by rw [hl5, List.drop_zero]; exact hWrap,
        ⟨rfl, by omega, by unfold Kernel.memSizeBytes; omega, fun j hj => by simp at hj⟩,
        fun j hj => by omega,
        fun _ => ⟨[], rfl, fun j hj => by omega, fun j hj => by omega⟩,
        fun _ j hj => by omega⟩
    exact hInit (loc 7).toNat hl7Nat
  · intro s ⟨hstk, hg10, hg41, hlocK, hiLe, hg6, A1, hExt1, hInv1, hcurV, hcurSz, hcurD, hArgs, hDoms, hForallAux, hLamAux⟩
    cases s with | mk sloc sglob smem sstk =>
    dsimp only at hstk hg10 hg41 hlocK hiLe hg6 hcurV hcurSz hcurD hArgs hDoms hForallAux hLamAux
    subst hstk
    have hl1' : sloc 1 = isForall := by rw [hlocK 1 (by decide) (by decide) (by decide) (by decide) (by decide), hl1]
    have hl2' : sloc 2 = spBase := by rw [hlocK 2 (by decide) (by decide) (by decide) (by decide) (by decide), hl2]
    have hl3' : sloc 3 = spAux := by rw [hlocK 3 (by decide) (by decide) (by decide) (by decide) (by decide), hl3]
    have hl6' : sloc 6 = n := by rw [hlocK 6 (by decide) (by decide) (by decide) (by decide) (by decide), hl6]
    apply pwp_localGet; apply pwp_localGet; apply pwp_i32GeU
    apply pwp_brIf
    · intro hGe
      have hiEq : (sloc 7).toNat = n.toNat := by
        rw [hl6'] at hGe; simp [Wasm.boolToU32] at hGe
        have : n.toNat ≤ (sloc 7).toNat := hGe; omega
      have hDone : ∀ (k : Nat) (_hk7 : k = (sloc 7).toNat) (hkEq : k = n.toNat),
          ∀ (A1 : ArenaValid smem sglob envV (spineLctx lctx0 lctxBase.toNat bs k)),
          ArenaMono A A1 → O.inv A1 → A1.exprValid (sloc 5) →
          sizeOf (A1.denoteExpr (sloc 5)) ≤ sizeOf (A.denoteExpr root) →
          A1.denoteExpr (sloc 5) = (if isForall != 0 then wrapForall (bs.drop k) bodyExpr else wrapLam (bs.drop k) bodyExpr) →
          ArgsValid A1 spBase k ((List.range k).map (fun j => VExpr.fvar (UInt32.ofNat (lctxBase.toNat + 1 + j)))) →
          (∀ (j : Nat) (hj : j < k),
            let fid := UInt32.ofNat (lctxBase.toNat + 1 + j)
            let fvs := (List.range j).map (fun k => VExpr.fvar (UInt32.ofNat (lctxBase.toNat + 1 + k)))
            VLctx.find? (spineLctx lctx0 lctxBase.toNat bs j) fid = none ∧
            ∃ u : VLevel, HasType envV (spineLctx lctx0 lctxBase.toNat bs j)
              (VExpr.instantiateRevClosed fvs 0 (bs[j]'(by omega)).2.1) (.sort u)) →
          ((isForall != 0) = true → ∃ us : List VLevel, ∃ husL : us.length = k,
            (∀ (j : Nat) (hj : j < k),
              let uId := smem.read32 (spAux + (UInt32.ofNat j <<< (2 &&& 31)))
              A1.lvlValid uId ∧ A1.denoteLevel uId = us[j]'(by omega)) ∧
            (∀ (j : Nat) (hj : j < k),
              let fid := UInt32.ofNat (lctxBase.toNat + 1 + j)
              let fvs := (List.range j).map (fun k => VExpr.fvar (UInt32.ofNat (lctxBase.toNat + 1 + k)))
              VLctx.find? (spineLctx lctx0 lctxBase.toNat bs j) fid = none ∧
              HasType envV (spineLctx lctx0 lctxBase.toNat bs j)
                (VExpr.instantiateRevClosed fvs 0 (bs[j]'(by omega)).2.1) (.sort (us[j]'(by omega))))) →
          (isForall = 0 → ∀ (j : Nat) (hj : j < k),
            let bId := smem.read32 (spAux + (UInt32.ofNat j <<< (2 &&& 31)))
            A1.exprValid bId ∧
            ∃ bd, A1.denoteExpr bId = .lam (bs[j]'(by omega)).1 (bs[j]'(by omega)).2.1 bd (bs[j]'(by omega)).2.2) →
          PWP env tail ⟨sloc, sglob, smem, []⟩ Q := by
        intro k _ hkEq A1' hE1' hI1' hV1' hSz1' hD1' hAr1' hDo1' hFo1' hLa1'
        subst hkEq
        have hDropNil : bs.drop n.toNat = [] := List.drop_eq_nil_of_le (by omega)
        rw [hDropNil] at hD1'
        have hcurBody : A1'.denoteExpr (sloc 5) = bodyExpr := by
          by_cases hF : (isForall != 0) = true <;> simp [hF, wrapForall, wrapLam] at hD1' <;> exact hD1'
        exact hCont A1' sloc hE1' hI1' (by rw [← hiEq]; exact hg6) hg10 hg41 hlocK hV1' hcurBody
          (by rw [← hcurBody]; exact hSz1') hAr1' (fun j hj => hDo1' j (by omega))
          (fun hF => let ⟨us, husL, h1, h2⟩ := hFo1' hF; ⟨us, husL, h1, fun j hj _ => h2 j (by omega)⟩)
          hLa1'
      exact hDone (sloc 7).toNat rfl hiEq A1 hExt1 hInv1 hcurV hcurSz hcurD hArgs hDoms hForallAux hLamAux
    · intro hLt
      have hiStrict : (sloc 7).toNat < n.toNat := by
        rw [hl6'] at hLt; simp [Wasm.boolToU32] at hLt; exact hLt
      have hDrop : bs.drop (sloc 7).toNat = bs[(sloc 7).toNat]'(by omega) :: bs.drop ((sloc 7).toNat + 1) :=
        List.drop_eq_getElem_cons (by omega)
      have hns := A1.expr_node_spec (sloc 5) hcurV
      have hDomB : A1.exprValid (smem.read32 (exprAddr (sloc 5) + 8)) ∧
          A1.denoteExpr (smem.read32 (exprAddr (sloc 5) + 8)) = (bs[(sloc 7).toNat]'(by omega)).2.1 ∧
          sizeOf (bs[(sloc 7).toNat]'(by omega)).2.1 < sizeOf (A1.denoteExpr (sloc 5)) := by
        by_cases hF : (isForall != 0) = true
        · simp only [hF, ↓reduceIte] at hcurD; rw [hDrop, wrapForall] at hcurD; rw [hcurD] at hns
          exact ⟨hns.2.2.1, hns.2.2.2.1, by rw [hcurD]; cases bs[(sloc 7).toNat]'(by omega); simp only [VExpr.forallE.sizeOf_spec]; omega⟩
        · simp only [hF, Bool.false_eq_true, ↓reduceIte] at hcurD; rw [hDrop, wrapLam] at hcurD; rw [hcurD] at hns
          exact ⟨hns.2.2.1, hns.2.2.2.1, by rw [hcurD]; cases bs[(sloc 7).toNat]'(by omega); simp only [VExpr.lam.sizeOf_spec]; omega⟩
      obtain ⟨hdomBV, hdomBD, hdomSz⟩ := hDomB
      apply pwp_localGet
      refine pwp_call O.hEnv208 decode_spec_208 rfl ?_
      simp only [List.nil_append]
      refine exprField_pwp A1 hcurV 8 (by decide) ?_
      intro _ resB htrB
      obtain ⟨bVal, rfl⟩ := takeResults_one_eq htrB
      change takeResults 1 [smem.read32 (exprAddr (sloc 5) + 8)] = some [bVal] at htrB
      simp [takeResults] at htrB; subst htrB
      simp only [List.cons_append, List.nil_append]
      apply pwp_localGet; apply pwp_localGet
      refine pwp_call O.hEnv236 decode_spec_236 rfl ?_
      simp only [hl2', List.nil_append]
      let lctxI := spineLctx lctx0 lctxBase.toNat bs (sloc 7).toNat
      let fvsI := (List.range (sloc 7).toNat).map (fun j => VExpr.fvar (UInt32.ofNat (lctxBase.toNat + 1 + j)))
      have hInstWP := chk_inst_if_loose_triple env envV lctxI spBase (sloc 7) fvsI
        (O.substCtor lctxI smem sglob spBase (sloc 7).toNat)
        O.hEnv80 O.hEnv130 O.hEnv131 O.hEnv132 O.hEnv211
        (Or.inr (by omega)) A1 (smem.read32 (exprAddr (sloc 5) + 8))
        (by rw [hdomBD]; omega) (O.substCtor_init A1 spBase (sloc 7).toNat hInv1) hArgs
        (O.freshEpoch A1 hInv1) hdomBV _ rfl
      refine (PWP.of_wp hInstWP).weaken ?_
      intro cI stI ⟨_, domId, hstkI, A2, hCInv2, hExt2, _, hdomV2, hdomD2⟩ _ resI htrI
      obtain ⟨rI, rfl⟩ := takeResults_one_eq htrI
      change takeResults 1 stI.stack = some [rI] at htrI
      rw [hstkI] at htrI; simp [takeResults] at htrI; subst htrI
      obtain ⟨hInv2, hws2, hg62, hg102, hg412⟩ := O.substCtor_out A2 spBase (sloc 7).toNat hCInv2
      have hExt12 : ArenaMono A1 A2 := ArenaMono.of_arenaExt hExt2
      simp only [List.cons_append, List.nil_append]
      apply pwp_localSet; apply pwp_localGet; apply pwp_i32Eqz
      apply pwp_brIf
      · intro _; exact hFail _ rfl A2.mem_size
      · intro _
        apply pwp_localGet
        apply pwp_ifElse
        · intro hIsF
          have hFTrue : (isForall != 0) = true := by simpa [setAt, hl1'] using hIsF
          apply pwp_localGet
          refine pwp_call O.hEnv235 decode_spec_235 rfl ?_
          simp only [setAt, beq_self_eq_true, ↓reduceIte, List.nil_append]
          refine (chk_infer_sort_ops_pwp O A2 hInv2 domId hdomV2).weaken ?_
          intro cS stS hS hokS resS htrS
          obtain ⟨uId, rfl⟩ := takeResults_one_eq htrS
          obtain ⟨hszS, hSOk⟩ := hS hokS uId htrS
          simp only [List.cons_append, List.nil_append]
          apply pwp_localSet; apply pwp_localGet; apply pwp_i32Const; apply pwp_i32LtS
          apply pwp_brIf
          · intro _; exact hFail _ rfl (by rw [hszS]; exact A2.mem_size)
          · intro huGe
            have huNonneg : toInt32 uId ≥ 0 := by simp [setAt, Wasm.boolToU32] at huGe; exact huGe
            obtain ⟨hwsS, hg6S, hg10S, hg41S, A3, hExt23, hInv3, huV3, huTy3⟩ := hSOk huNonneg
            apply pwp_localGet; apply pwp_localGet; apply pwp_i32Const; apply pwp_i32Shl; apply pwp_i32Add
            apply pwp_localGet; apply pwp_i32Store
            intro addrU heffU hBndU
            have hloc3' : setAt (setAt sloc 9 domId) 10 uId 3 = spAux := by simp [setAt, hl3']
            have hloc7' : setAt (setAt sloc 9 domId) 10 uId 7 = sloc 7 := by simp [setAt]
            rw [hloc3', hloc7'] at heffU
            have hAuxLo : 0x3B000000 ≤ spAux.toNat := by omega
            have ⟨hAddrU, hAddrULo, hAddrUHi⟩ := wsB_slot_addr (base := spAux) (idx := sloc 7) hAuxLo (by omega)
            have h0U : effectiveAddr (spAux + ((sloc 7) <<< (2 &&& 31))) 0 = some (spAux + ((sloc 7) <<< (2 &&& 31))) := by
              unfold effectiveAddr; simp; omega
            rw [h0U] at heffU; cases heffU
            let mU := write32Raw stS.mem (spAux + ((sloc 7) <<< (2 &&& 31))) (setAt (setAt sloc 9 domId) 10 uId 10)
            have hStoreU : stS.mem.store32 (spAux + ((sloc 7) <<< (2 &&& 31))) uId = some mU := by
              simpa [mU, setAt] using store32_eq_some_write32Raw hBndU
            have hszMU : mU.sizeBytes = stS.mem.sizeBytes := ByteMem.store32_sizeBytes hStoreU
            have hOutMU : ∀ x : UInt32, (x.toNat < 0x3B000000 ∨ 0x3C000000 ≤ x.toNat) → mU.read8 x = stS.mem.read8 x := by
              intro x hx; exact ByteMem.read8_store32_disjoint hStoreU (by omega) (by omega)
            let A3' := Proofs.InferAppBinder.ArenaValid.of_workStackB_mod A3 hszMU (fun _ _ => rfl) hOutMU
            have hInv3' : O.inv A3' := O.inv_wsB A3 hszMU (fun _ _ => rfl) hOutMU hInv3
            have hExt33' : ArenaMono A3 A3' := ⟨fun _ h => ⟨h, rfl⟩, fun _ h => ⟨h, rfl⟩⟩
            have hExt23' := ArenaMono.trans hExt23 hExt33'
            have hExt13' := ArenaMono.trans hExt12 hExt23'
            have hArgs3' : ArgsValid A3' spBase (sloc 7).toNat fvsI := by
              have hArgs3 := argsValid_of_mono_wsB (ArenaMono.trans hExt12 hExt23) (workStackBAgree_trans hws2 hwsS)
                hBaseLo (by omega) hArgs
              refine ⟨hArgs3.1, hArgs3.2.1, hArgs3.2.2.1, fun j hj => ?_⟩
              have hjLt : j < (sloc 7).toNat := by rw [← hArgs3.1]; exact hj
              have hSlot : (spBase + UInt32.ofNat (j * 4)).toNat = spBase.toNat + j * 4 := by
                rw [UInt32.toNat_add, ofNat_toNat_lt (by omega)]; omega
              rw [ByteMem.read32_store32_disjoint hStoreU (by omega) (by omega) (Or.inr (by omega))]
              exact hArgs3.2.2.2 j hj
            apply pwp_nil
            refine chk_infer_binder_down_push_pwp O A loc root isForall spBase spAux lctxBase n bs bodyExpr hbsLen
              hl2 hBaseLo hAuxEq hAuxHi hLctxBnd hFail hiStrict A3' (setAt (setAt sloc 9 domId) 10 uId)
              (ArenaMono.trans hExt1 hExt13') hInv3' (hg6S.trans (hg62.trans hg6))
              (hg10S.trans (hg102.trans hg10)) (hg41S.trans (hg412.trans hg41))
              (fun k hk5 hk7 hk9 hk10 hk12 => by simp [setAt, hk9, hk10, hlocK k hk5 hk7 hk9 hk10 hk12])
              (by simp [setAt]) (by simp [setAt]) (by simp [setAt])
              (hExt13'.1 _ hcurV).1 (by rw [(hExt13'.1 _ hcurV).2]; exact hcurSz)
              ((hExt13'.1 _ hcurV).2.trans hcurD) (hExt23'.1 _ hdomV2).1
              ((hExt23'.1 _ hdomV2).2.trans (by rw [hdomD2, hdomBD]))
              hArgs3' hDoms ⟨A3.denoteLevel uId, by rw [hdomD2, hdomBD] at huTy3; exact huTy3⟩ ?_
              (fun h0 => by simp [h0] at hFTrue)
            intro _
            obtain ⟨us, husL, hAuxOld, hDomOld⟩ := hForallAux hFTrue
            refine ⟨us ++ [A3.denoteLevel uId], by simp [husL], fun j hj => ?_, fun j hj => ?_⟩
            · by_cases hji : j < (sloc 7).toNat
              · have hjNat : (UInt32.ofNat j).toNat = j := ofNat_toNat_lt (by omega)
                have ⟨hAuxJ, hAuxJLo, hAuxJHi⟩ := wsB_slot_addr (base := spAux) (idx := UInt32.ofNat j) hAuxLo (by omega)
                rw [ByteMem.read32_store32_disjoint hStoreU (by omega) (by omega) (Or.inr (by omega)),
                  read32_eq_of_workStackBAgree (workStackBAgree_trans hws2 hwsS) hAuxJLo hAuxJHi]
                have ⟨hv, hd⟩ := hAuxOld j hji
                simp only [List.getElem_append_left (show j < us.length by omega)]
                exact ⟨(hExt13'.2 _ hv).1, (hExt13'.2 _ hv).2.trans hd⟩
              · have hjeq : j = (sloc 7).toNat := by omega
                subst hjeq
                rw [UInt32.ofNat_toNat, ByteMem.read32_store32_same hStoreU (by omega)]
                have hGet : (us ++ [A3.denoteLevel uId])[(sloc 7).toNat]'(by simp [husL]) = A3.denoteLevel uId := by
                  rw [List.getElem_append_right (by omega)]; simp [husL]
                rw [hGet]; exact ⟨huV3, rfl⟩
            · by_cases hji : j < (sloc 7).toNat
              · simp only [List.getElem_append_left (show j < us.length by omega)]
                exact ⟨fun _ => (hDomOld j hji).1, (hDomOld j hji).2⟩
              · have hjeq : j = (sloc 7).toNat := by omega
                subst hjeq
                have hGet : (us ++ [A3.denoteLevel uId])[(sloc 7).toNat]'(by simp [husL]) = A3.denoteLevel uId := by
                  rw [List.getElem_append_right (by omega)]; simp [husL]
                rw [hGet]; rw [hdomD2, hdomBD] at huTy3
                exact ⟨fun h => absurd h (Nat.lt_irrefl _), huTy3⟩
        · intro hNotF
          have hF0 : isForall = 0 := by simp [setAt, hl1'] at hNotF; exact hNotF
          have hF0b : (isForall != 0) = false := by simp [hF0]
          apply pwp_localGet; apply pwp_localGet; apply pwp_i32Const; apply pwp_i32Shl; apply pwp_i32Add
          apply pwp_localGet; apply pwp_i32Store
          intro addrB heffB hBndB
          have hloc3' : setAt sloc 9 domId 3 = spAux := by simp [setAt, hl3']
          have hloc7' : setAt sloc 9 domId 7 = sloc 7 := by simp [setAt]
          have hloc5' : setAt sloc 9 domId 5 = sloc 5 := by simp [setAt]
          rw [hloc3', hloc7'] at heffB
          have hAuxLo : 0x3B000000 ≤ spAux.toNat := by omega
          have ⟨hAddrB, hAddrBLo, hAddrBHi⟩ := wsB_slot_addr (base := spAux) (idx := sloc 7) hAuxLo (by omega)
          have h0B : effectiveAddr (spAux + ((sloc 7) <<< (2 &&& 31))) 0 = some (spAux + ((sloc 7) <<< (2 &&& 31))) := by
            unfold effectiveAddr; simp; omega
          rw [h0B] at heffB; cases heffB
          let mB := write32Raw stI.mem (spAux + ((sloc 7) <<< (2 &&& 31))) (setAt sloc 9 domId 5)
          have hStoreB : stI.mem.store32 (spAux + ((sloc 7) <<< (2 &&& 31))) (sloc 5) = some mB := by
            simpa [mB, hloc5'] using store32_eq_some_write32Raw hBndB
          have hszMB : mB.sizeBytes = stI.mem.sizeBytes := ByteMem.store32_sizeBytes hStoreB
          have hOutMB : ∀ x : UInt32, (x.toNat < 0x3B000000 ∨ 0x3C000000 ≤ x.toNat) → mB.read8 x = stI.mem.read8 x := by
            intro x hx; exact ByteMem.read8_store32_disjoint hStoreB (by omega) (by omega)
          let A2' := Proofs.InferAppBinder.ArenaValid.of_workStackB_mod A2 hszMB (fun _ _ => rfl) hOutMB
          have hInv2' : O.inv A2' := O.inv_wsB A2 hszMB (fun _ _ => rfl) hOutMB hInv2
          have hExt22' : ArenaMono A2 A2' := ⟨fun _ h => ⟨h, rfl⟩, fun _ h => ⟨h, rfl⟩⟩
          apply pwp_globalGet; apply pwp_i32Eqz
          apply pwp_ifElse
          · intro _
            apply pwp_localGet
            refine pwp_call O.hEnv235 decode_spec_235 rfl ?_
            simp only [setAt, beq_self_eq_true, ↓reduceIte, List.nil_append]
            refine (chk_infer_sort_ops_pwp O A2' hInv2' domId hdomV2).weaken ?_
            intro cS stS hS hokS resS htrS
            obtain ⟨uId, rfl⟩ := takeResults_one_eq htrS
            obtain ⟨hszS, hSOk⟩ := hS hokS uId htrS
            simp only [List.cons_append, List.nil_append]
            apply pwp_i32Const; apply pwp_i32LtS
            apply pwp_brIf
            · intro _; exact hFail _ rfl (by rw [hszS]; exact A2'.mem_size)
            · intro huGe
              have huNonneg : toInt32 uId ≥ 0 := by simp [Wasm.boolToU32] at huGe; exact huGe
              obtain ⟨hwsS, hg6S, hg10S, hg41S, A3, hExt2'3, hInv3, _, huTy3⟩ := hSOk huNonneg
              have hExt23 := ArenaMono.trans hExt22' hExt2'3
              have hExt13 := ArenaMono.trans hExt12 hExt23
              have hArgs3 : ArgsValid A3 spBase (sloc 7).toNat fvsI := by
                have hArgs2' : ArgsValid A2' spBase (sloc 7).toNat fvsI := by
                  have hArgs2 := argsValid_of_mono_wsB hExt12 hws2 hBaseLo (by omega) hArgs
                  refine ⟨hArgs2.1, hArgs2.2.1, hArgs2.2.2.1, fun j hj => ?_⟩
                  have hjLt : j < (sloc 7).toNat := by rw [← hArgs2.1]; exact hj
                  have hSlot : (spBase + UInt32.ofNat (j * 4)).toNat = spBase.toNat + j * 4 := by
                    rw [UInt32.toNat_add, ofNat_toNat_lt (by omega)]; omega
                  rw [ByteMem.read32_store32_disjoint hStoreB (by omega) (by omega) (Or.inr (by omega))]
                  exact hArgs2.2.2.2 j hj
                exact argsValid_of_mono_wsB hExt2'3 hwsS hBaseLo (by omega) hArgs2'
              apply pwp_nil; apply pwp_nil
              refine chk_infer_binder_down_push_pwp O A loc root isForall spBase spAux lctxBase n bs bodyExpr hbsLen
                hl2 hBaseLo hAuxEq hAuxHi hLctxBnd hFail hiStrict A3 (setAt sloc 9 domId)
                (ArenaMono.trans hExt1 hExt13) hInv3 (hg6S.trans (hg62.trans hg6))
                (hg10S.trans (hg102.trans hg10)) (hg41S.trans (hg412.trans hg41))
                (fun k hk5 hk7 hk9 hk10 hk12 => by simp [setAt, hk9, hlocK k hk5 hk7 hk9 hk10 hk12])
                (by simp [setAt]) (by simp [setAt]) (by simp [setAt])
                (hExt13.1 _ hcurV).1 (by rw [(hExt13.1 _ hcurV).2]; exact hcurSz)
                ((hExt13.1 _ hcurV).2.trans hcurD) (hExt23.1 _ hdomV2).1
                ((hExt23.1 _ hdomV2).2.trans (by rw [hdomD2, hdomBD]))
                hArgs3 hDoms
                ⟨A3.denoteLevel uId, by change HasType envV lctxI (A2.denoteExpr domId) _ at huTy3; rw [hdomD2, hdomBD] at huTy3; exact huTy3⟩
                (fun hT => by simp [hF0b] at hT) ?_
              intro _ j hj
              have hjNat : (UInt32.ofNat j).toNat = j := ofNat_toNat_lt (by omega)
              have ⟨hAuxJ, hAuxJLo, hAuxJHi⟩ := wsB_slot_addr (base := spAux) (idx := UInt32.ofNat j) hAuxLo (by omega)
              rw [read32_eq_of_workStackBAgree hwsS hAuxJLo hAuxJHi]
              by_cases hji : j < (sloc 7).toNat
              · rw [ByteMem.read32_store32_disjoint hStoreB (by omega) (by omega) (Or.inr (by omega)),
                  read32_eq_of_workStackBAgree hws2 hAuxJLo hAuxJHi]
                obtain ⟨hbV, bd, hbD⟩ := hLamAux hF0 j hji
                exact ⟨(hExt13.1 _ hbV).1, bd, (hExt13.1 _ hbV).2.trans hbD⟩
              · have hjeq : j = (sloc 7).toNat := by omega
                subst hjeq
                rw [UInt32.ofNat_toNat, ByteMem.read32_store32_same hStoreB (by omega)]
                simp only [hF0b, Bool.false_eq_true, ↓reduceIte] at hcurD
                rw [hDrop, wrapLam] at hcurD
                exact ⟨(hExt13.1 _ hcurV).1, wrapLam (bs.drop ((sloc 7).toNat + 1)) bodyExpr,
                  (hExt13.1 _ hcurV).2.trans hcurD⟩
          · intro hg41Nz
            have hg41Eq0 : stI.globals 41 = 0 := hg412.trans (hg41.trans (hInferOnly hF0))
            simp [hg41Eq0, Wasm.boolToU32] at hg41Nz

end Proofs.InferAppBinder
