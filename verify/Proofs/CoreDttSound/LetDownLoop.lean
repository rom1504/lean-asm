import Proofs.CoreDttSound.LetDownPush

/-!
  `Proofs.CoreDttSound.LetDownLoop` — Down-Loop (`$down`) Real-Bytecode PWP Proof
  for `$chk_infer_let` (func 243).
-/

namespace Proofs.CoreDttSound

open Wasm Spec Generated.All Generated.Vertical Generated.Decoded
open Wasm.Hoare (StatePred CtrlPred write32Raw ByteMem.store32_sizeBytes)
open Wasm.VCG hiding takeResults_one_eq
open Proofs.VerticalCore Proofs.SubstRec Proofs.SubstAbstract Proofs.InferAppBinder

/-- Down loop (`$down`) of `$chk_infer_let`: instantiates & checks each let-binder's type and
    value, pushes to `lctx`, and stores `(fvar, val)` into Work Stack B. -/
theorem let_down_loop_pwp {env : ModuleEnv} {envV : VEnv} {lctx0 : VLctx}
    (O : LetOps env envV) {m g} (A : ArenaValid m g envV lctx0) (hInv : O.inv A)
    (loc : Nat → UInt32) (root spBase spVals lctxBase n : UInt32)
    (lets : List (VName × VExpr × VExpr)) (bodyExpr : VExpr)
    (hl1 : loc 1 = spBase) (hl2 : loc 2 = spVals) (hl4 : loc 4 = root)
    (hl5 : loc 5 = n) (hl6 : loc 6 = 0)
    (hg6Init : g 6 = lctxBase) (hg41Init : g 41 = 0)
    (hLen : lets.length = n.toNat)
    (hBaseLo : 0x3B000000 ≤ spBase.toNat)
    (hValsEq : spVals.toNat = spBase.toNat + n.toNat * 4)
    (hValsHi : spVals.toNat + n.toNat * 4 ≤ 0x3C000000)
    (hLctxBnd : lctxBase.toNat + n.toNat < 2 ^ 32)
    (hRootV : A.exprValid root) (hRootCl : (A.denoteExpr root).looseBVarRange = 0)
    (hSzRoot : sizeOf (A.denoteExpr root) < 2 ^ 32)
    (hWrap : A.denoteExpr root = wrapLet lets bodyExpr)
    {tail : List Instr} {Q : CtrlPred}
    (hFail : ∀ s : ByteState, s.stack = [] → Kernel.memSizeBytes ≤ s.mem.sizeBytes → Q (.br 0) s)
    (hCont : ∀ {m' g'} (A' : ArenaValid m' g' envV (letSpineLctx lctx0 lctxBase.toNat lets n.toNat))
      (loc' : Nat → UInt32),
      ArenaMono A A' → O.inv A' →
      g' 6 = UInt32.ofNat (lctxBase.toNat + n.toNat) → g' 10 = g 10 → g' 41 = 0 →
      (∀ k, k ≠ 4 → k ≠ 6 → k ≠ 7 → k ≠ 8 → k ≠ 9 → k ≠ 10 → loc' k = loc k) →
      A'.exprValid (loc' 4) → A'.denoteExpr (loc' 4) = bodyExpr →
      sizeOf bodyExpr ≤ sizeOf (A.denoteExpr root) →
      ArgsValid A' spBase n.toNat
        ((List.range n.toNat).map (fun j => VExpr.fvar (UInt32.ofNat (lctxBase.toNat + 1 + j)))) →
      (∀ (j : Nat) (hj : j < n.toNat),
        let fvE := m'.read32 (spBase + (UInt32.ofNat j <<< (2 &&& 31)))
        let valE := m'.read32 (spVals + (UInt32.ofNat j <<< (2 &&& 31)))
        let fvs := (List.range j).map (fun l => VExpr.fvar (UInt32.ofNat (lctxBase.toNat + 1 + l)))
        A'.exprValid fvE ∧ A'.denoteExpr fvE = .fvar (UInt32.ofNat (lctxBase.toNat + 1 + j)) ∧
        A'.exprValid valE ∧ A'.denoteExpr valE = VExpr.instantiateRevClosed fvs 0 (lets[j]'(by omega)).2.2 ∧
        (A'.denoteExpr valE).looseBVarRange = 0) →
      (∀ (j : Nat) (hj : j < lets.length),
        let fid := UInt32.ofNat (lctxBase.toNat + 1 + j)
        let fvs := (List.range j).map (fun l => VExpr.fvar (UInt32.ofNat (lctxBase.toNat + 1 + l)))
        let tyI := VExpr.instantiateRevClosed fvs 0 (lets[j]'hj).2.1
        let valI := VExpr.instantiateRevClosed fvs 0 (lets[j]'hj).2.2
        VLctx.find? (letSpineLctx lctx0 lctxBase.toNat lets j) fid = none ∧
        (∃ u : VLevel, HasType envV (letSpineLctx lctx0 lctxBase.toNat lets j) tyI (.sort u)) ∧
        HasType envV (letSpineLctx lctx0 lctxBase.toNat lets j) valI tyI) →
      PWP env tail ⟨loc', g', m', []⟩ Q) :
    PWP env
      (.block .empty
        [.loop .empty
          [.localGet 6, .localGet 5, .i32GeU, .brIf 1,
           .localGet 4, .call FuncId.chk_expr_b, .localGet 1, .localGet 6,
           .call FuncId.chk_inst_if_loose, .localSet 7, .localGet 7, .i32Eqz, .brIf 2,
           .localGet 4, .call FuncId.chk_expr_c, .localGet 1, .localGet 6,
           .call FuncId.chk_inst_if_loose, .localSet 8, .localGet 8, .i32Eqz, .brIf 2,
           .globalGet 41, .i32Eqz,
           .ifElse .empty
             [.localGet 7, .call FuncId.chk_infer_sort, .i32Const 0, .i32LtS, .brIf 3,
              .localGet 8, .call FuncId.infer_type, .localSet 9, .localGet 9, .i32Eqz, .brIf 3,
              .localGet 9, .localGet 7, .call FuncId.chk_require_def_eq_types, .i32Eqz, .brIf 3] [],
           .localGet 4, .call FuncId.chk_expr_a, .localGet 7, .localGet 8, .i32Const 0,
           .call FuncId.r2_lctx_push, .localSet 10, .localGet 10, .i32Eqz, .brIf 2,
           .localGet 1, .localGet 6, .i32Const 2, .i32Shl, .i32Add,
           .localGet 10, .call FuncId.expr_mk_fvar, .i32Store 2 0,
           .localGet 2, .localGet 6, .i32Const 2, .i32Shl, .i32Add,
           .localGet 8, .i32Store 2 0,
           .localGet 4, .call FuncId.chk_expr_d, .localSet 4,
           .localGet 6, .i32Const 1, .i32Add, .localSet 6, .br 0]] :: tail)
      ⟨loc, g, m, []⟩ Q := by
  let Inv : StatePred := fun s =>
    s.stack = [] ∧ s.globals 10 = g 10 ∧ s.globals 41 = 0 ∧
    (∀ k, k ≠ 4 → k ≠ 6 → k ≠ 7 → k ≠ 8 → k ≠ 9 → k ≠ 10 → s.locals k = loc k) ∧
    (s.locals 6).toNat ≤ n.toNat ∧
    s.globals 6 = UInt32.ofNat (lctxBase.toNat + (s.locals 6).toNat) ∧
    ∃ A1 : ArenaValid s.mem s.globals envV (letSpineLctx lctx0 lctxBase.toNat lets (s.locals 6).toNat),
      ArenaMono A A1 ∧ O.inv A1 ∧ A1.exprValid (s.locals 4) ∧
      sizeOf (A1.denoteExpr (s.locals 4)) ≤ sizeOf (A.denoteExpr root) ∧
      A1.denoteExpr (s.locals 4) = wrapLet (lets.drop (s.locals 6).toNat) bodyExpr ∧
      ArgsValid A1 spBase (s.locals 6).toNat
        ((List.range (s.locals 6).toNat).map (fun j => VExpr.fvar (UInt32.ofNat (lctxBase.toNat + 1 + j)))) ∧
      (∀ (j : Nat) (hj : j < (s.locals 6).toNat) (hjL : j < lets.length),
        let fvE := s.mem.read32 (spBase + (UInt32.ofNat j <<< (2 &&& 31)))
        let valE := s.mem.read32 (spVals + (UInt32.ofNat j <<< (2 &&& 31)))
        let fvs := (List.range j).map (fun l => VExpr.fvar (UInt32.ofNat (lctxBase.toNat + 1 + l)))
        A1.exprValid fvE ∧ A1.denoteExpr fvE = .fvar (UInt32.ofNat (lctxBase.toNat + 1 + j)) ∧
        A1.exprValid valE ∧ A1.denoteExpr valE = VExpr.instantiateRevClosed fvs 0 (lets[j]'hjL).2.2 ∧
        (A1.denoteExpr valE).looseBVarRange = 0) ∧
      (∀ (j : Nat) (hj : j < (s.locals 6).toNat) (hjL : j < lets.length),
        let fid := UInt32.ofNat (lctxBase.toNat + 1 + j)
        let fvs := (List.range j).map (fun l => VExpr.fvar (UInt32.ofNat (lctxBase.toNat + 1 + l)))
        let tyI := VExpr.instantiateRevClosed fvs 0 (lets[j]'hjL).2.1
        let valI := VExpr.instantiateRevClosed fvs 0 (lets[j]'hjL).2.2
        VLctx.find? (letSpineLctx lctx0 lctxBase.toNat lets j) fid = none ∧
        (∃ u : VLevel, HasType envV (letSpineLctx lctx0 lctxBase.toNat lets j) tyI (.sort u)) ∧
        HasType envV (letSpineLctx lctx0 lctxBase.toNat lets j) valI tyI)
  apply pwp_block
  refine pwp_loop Inv ?_ ?_
  · have hl6Nat : (loc 6).toNat = 0 := by rw [hl6]; rfl
    refine ⟨rfl, rfl, hg41Init, fun _ _ _ _ _ _ _ => rfl, by dsimp only; omega,
      by dsimp only; rw [hl6Nat, hg6Init]; simp [UInt32.ofNat_toNat], ?_⟩
    have hInit : ∀ k : Nat, k = 0 →
        ∃ A1 : ArenaValid m g envV (letSpineLctx lctx0 lctxBase.toNat lets k),
          ArenaMono A A1 ∧ O.inv A1 ∧ A1.exprValid (loc 4) ∧
          sizeOf (A1.denoteExpr (loc 4)) ≤ sizeOf (A.denoteExpr root) ∧
          A1.denoteExpr (loc 4) = wrapLet (lets.drop k) bodyExpr ∧
          ArgsValid A1 spBase k ((List.range k).map (fun j => VExpr.fvar (UInt32.ofNat (lctxBase.toNat + 1 + j)))) ∧
          (∀ j (hj : j < k) (hjL : j < lets.length),
            let fvE := m.read32 (spBase + (UInt32.ofNat j <<< (2 &&& 31)))
            let valE := m.read32 (spVals + (UInt32.ofNat j <<< (2 &&& 31)))
            let fvs := (List.range j).map (fun l => VExpr.fvar (UInt32.ofNat (lctxBase.toNat + 1 + l)))
            A1.exprValid fvE ∧ A1.denoteExpr fvE = .fvar (UInt32.ofNat (lctxBase.toNat + 1 + j)) ∧
            A1.exprValid valE ∧ A1.denoteExpr valE = VExpr.instantiateRevClosed fvs 0 (lets[j]'hjL).2.2 ∧
            (A1.denoteExpr valE).looseBVarRange = 0) ∧
          (∀ j (hj : j < k) (hjL : j < lets.length),
            let fid := UInt32.ofNat (lctxBase.toNat + 1 + j)
            let fvs := (List.range j).map (fun l => VExpr.fvar (UInt32.ofNat (lctxBase.toNat + 1 + l)))
            let tyI := VExpr.instantiateRevClosed fvs 0 (lets[j]'hjL).2.1
            let valI := VExpr.instantiateRevClosed fvs 0 (lets[j]'hjL).2.2
            VLctx.find? (letSpineLctx lctx0 lctxBase.toNat lets j) fid = none ∧
            (∃ u : VLevel, HasType envV (letSpineLctx lctx0 lctxBase.toNat lets j) tyI (.sort u)) ∧
            HasType envV (letSpineLctx lctx0 lctxBase.toNat lets j) valI tyI) := by
      rintro _ rfl
      exact ⟨A, ArenaMono.refl A, hInv, by rw [hl4]; exact hRootV, by rw [hl4]; exact Nat.le_refl _,
        by rw [hl4, List.drop_zero]; exact hWrap,
        ⟨rfl, by omega, by unfold Kernel.memSizeBytes; omega, fun _ hj => by simp at hj⟩,
        fun _ hj _ => by omega, fun _ hj _ => by omega⟩
    exact hInit (loc 6).toNat hl6Nat
  · intro s ⟨hstk, hg10, hg41, hlocK, hiLe, hg6, A1, hExt1, hInv1, hcurV, hcurSz, hcurD, hArgs, hSlots, hSteps⟩
    rcases s with ⟨sloc, sglob, smem, sstk⟩
    dsimp only at hstk hg10 hg41 hlocK hiLe hg6 hcurV hcurSz hcurD hArgs hSlots hSteps
    subst hstk
    have hl1' : sloc 1 = spBase := by rw [hlocK 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hl1]
    have hl2' : sloc 2 = spVals := by rw [hlocK 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hl2]
    have hl5' : sloc 5 = n := by rw [hlocK 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hl5]
    apply pwp_localGet; apply pwp_localGet; apply pwp_i32GeU
    apply pwp_brIf
    · intro hGe
      have hiEq : (sloc 6).toNat = n.toNat := by
        rw [hl5'] at hGe; simp [Wasm.boolToU32] at hGe
        have : n.toNat ≤ (sloc 6).toNat := hGe; omega
      have hDone : ∀ k (_hk : k = (sloc 6).toNat) (hkEq : k = n.toNat),
          ∀ (A1 : ArenaValid smem sglob envV (letSpineLctx lctx0 lctxBase.toNat lets k)),
          ArenaMono A A1 → O.inv A1 → A1.exprValid (sloc 4) →
          sizeOf (A1.denoteExpr (sloc 4)) ≤ sizeOf (A.denoteExpr root) →
          A1.denoteExpr (sloc 4) = wrapLet (lets.drop k) bodyExpr →
          ArgsValid A1 spBase k ((List.range k).map (fun j => VExpr.fvar (UInt32.ofNat (lctxBase.toNat + 1 + j)))) →
          (∀ j (hj : j < k) (hjL : j < lets.length),
            let fvE := smem.read32 (spBase + (UInt32.ofNat j <<< (2 &&& 31)))
            let valE := smem.read32 (spVals + (UInt32.ofNat j <<< (2 &&& 31)))
            let fvs := (List.range j).map (fun l => VExpr.fvar (UInt32.ofNat (lctxBase.toNat + 1 + l)))
            A1.exprValid fvE ∧ A1.denoteExpr fvE = .fvar (UInt32.ofNat (lctxBase.toNat + 1 + j)) ∧
            A1.exprValid valE ∧ A1.denoteExpr valE = VExpr.instantiateRevClosed fvs 0 (lets[j]'hjL).2.2 ∧
            (A1.denoteExpr valE).looseBVarRange = 0) →
          (∀ j (hj : j < k) (hjL : j < lets.length),
            let fid := UInt32.ofNat (lctxBase.toNat + 1 + j)
            let fvs := (List.range j).map (fun l => VExpr.fvar (UInt32.ofNat (lctxBase.toNat + 1 + l)))
            let tyI := VExpr.instantiateRevClosed fvs 0 (lets[j]'hjL).2.1
            let valI := VExpr.instantiateRevClosed fvs 0 (lets[j]'hjL).2.2
            VLctx.find? (letSpineLctx lctx0 lctxBase.toNat lets j) fid = none ∧
            (∃ u : VLevel, HasType envV (letSpineLctx lctx0 lctxBase.toNat lets j) tyI (.sort u)) ∧
            HasType envV (letSpineLctx lctx0 lctxBase.toNat lets j) valI tyI) →
          PWP env tail ⟨sloc, sglob, smem, []⟩ Q := by
        intro k _ hkEq A1' hE1' hI1' hV1' hSz1' hD1' hAr1' hSl1' hSt1'
        subst hkEq
        rw [List.drop_eq_nil_of_le (by omega)] at hD1'
        simp only [wrapLet] at hD1'
        exact hCont A1' sloc hE1' hI1' (by rw [← hiEq]; exact hg6) hg10 hg41 hlocK hV1' hD1'
          (by rw [← hD1']; exact hSz1') hAr1' (fun j hj => hSl1' j hj (by omega))
          (fun j hj => hSt1' j (by omega) hj)
      exact hDone (sloc 6).toNat rfl hiEq A1 hExt1 hInv1 hcurV hcurSz hcurD hArgs hSlots hSteps
    · intro hLt
      have hiStrict : (sloc 6).toNat < n.toNat := by
        rw [hl5'] at hLt; simp [Wasm.boolToU32] at hLt; exact hLt
      have hDrop : lets.drop (sloc 6).toNat = lets[(sloc 6).toNat]'(by omega) :: lets.drop ((sloc 6).toNat + 1) :=
        List.drop_eq_getElem_cons (by omega)
      have hns := A1.expr_node_spec (sloc 4) hcurV
      rw [hcurD, hDrop] at hns
      simp only [wrapLet] at hns
      obtain ⟨_, haD, hbV, hbD, hcV, hcD, hdV, hdD⟩ := hns
      have hSzB : sizeOf (A1.denoteExpr (smem.read32 (exprAddr (sloc 4) + 8))) < 2 ^ 32 := by
        rw [hbD]
        have hlt : sizeOf (lets[(sloc 6).toNat]'(by omega)).2.1 < sizeOf (A1.denoteExpr (sloc 4)) := by
          rw [hcurD, hDrop]; rcases lets[(sloc 6).toNat]'(by omega) with ⟨_, _, _⟩; simp [wrapLet]; omega
        exact Nat.lt_of_lt_of_le hlt (Nat.le_trans hcurSz (Nat.le_of_lt hSzRoot))
      have hSzC : sizeOf (A1.denoteExpr (smem.read32 (exprAddr (sloc 4) + 12))) < 2 ^ 32 := by
        rw [hcD]
        have hlt : sizeOf (lets[(sloc 6).toNat]'(by omega)).2.2 < sizeOf (A1.denoteExpr (sloc 4)) := by
          rw [hcurD, hDrop]; rcases lets[(sloc 6).toNat]'(by omega) with ⟨_, _, _⟩; simp [wrapLet]; omega
        exact Nat.lt_of_lt_of_le hlt (Nat.le_trans hcurSz (Nat.le_of_lt hSzRoot))
      -- 1. Instantiate `ty := chk_inst_if_loose (chk_expr_b cur) spBase i`
      apply pwp_localGet
      refine pwp_call O.hEnv208 decode_spec_208 rfl ?_
      refine exprField_pwp A1 hcurV 8 (by decide) ?_
      intro _ resB htrB
      simp only [spec_208, takeResults, Option.some.injEq] at htrB; rw [← htrB]
      simp only [List.cons_append, List.nil_append]
      let rB := smem.read32 (exprAddr (sloc 4) + 8)
      apply pwp_localGet; apply pwp_localGet
      have hDisjB : spBase.toNat + (sloc 6).toNat * 4 ≤ 0x38000000 ∨ 0x38010000 ≤ spBase.toNat :=
        Or.inr (by omega)
      let lctxK := letSpineLctx lctx0 lctxBase.toNat lets (sloc 6).toNat
      let fvsK := (List.range (sloc 6).toNat).map (fun j => VExpr.fvar (UInt32.ofNat (lctxBase.toNat + 1 + j)))
      let CB := O.substCtor lctxK smem sglob spBase (sloc 6).toNat
      refine pwp_call O.hEnv236 decode_spec_236 rfl ?_
      rw [hl1']; simp only [List.nil_append, List.cons_append]
      refine (PWP.of_wp (chk_inst_if_loose_triple env envV lctxK spBase (sloc 6) fvsK CB
        O.hEnv80 O.hEnv130 O.hEnv131 O.hEnv132 O.hEnv211 hDisjB A1 rB
        hSzB (O.substCtor_init A1 spBase (sloc 6).toNat hInv1) hArgs
        (O.freshEpoch A1 hInv1) hbV _ rfl)).weaken ?_
      intro cTy stTy ⟨_, rTy, hstkTy, ATy, hCTy, hExtTy, _, hTyV, hTyD⟩ hokTy resTy htrTy
      rw [hstkTy] at htrTy; simp only [spec_236, takeResults, Option.some.injEq] at htrTy; rw [← htrTy]
      obtain ⟨hInvTy, hwsTy, hg6Ty, hg10Ty, hg41Ty⟩ := O.substCtor_out ATy spBase (sloc 6).toNat hCTy
      have hMonoTy := ArenaMono.of_arenaExt hExtTy
      rw [hbD] at hTyD
      apply pwp_localSet; apply pwp_localGet; apply pwp_i32Eqz
      apply pwp_brIf
      · intro _; exact hFail _ rfl ATy.mem_size
      · intro _
        -- 2. Instantiate `val := chk_inst_if_loose (chk_expr_c cur) spBase i`
        apply pwp_localGet
        refine pwp_call O.hEnv209 decode_spec_209 rfl ?_
        simp only [setAt, show (4 == 7) = false by decide, Bool.false_eq_true, ↓reduceIte, List.nil_append]
        have hcurVTy : ATy.exprValid (sloc 4) := (hMonoTy.1 _ hcurV).1
        refine exprField_pwp ATy hcurVTy 12 (by decide) ?_
        intro _ resC htrC
        simp only [spec_209, takeResults, Option.some.injEq] at htrC; rw [← htrC]
        simp only [List.cons_append, List.nil_append]
        let rC := stTy.mem.read32 (exprAddr (sloc 4) + 12)
        have hnsTy := ATy.expr_node_spec (sloc 4) hcurVTy
        rw [(hMonoTy.1 _ hcurV).2, hcurD, hDrop] at hnsTy
        simp only [wrapLet] at hnsTy
        obtain ⟨_, _, _, _, hrCV, hrCD, _, _⟩ := hnsTy
        apply pwp_localGet; apply pwp_localGet
        let CC := O.substCtor lctxK stTy.mem stTy.globals spBase (sloc 6).toNat
        have hArgsTy : ArgsValid ATy spBase (sloc 6).toNat fvsK :=
          argsValid_of_mono_wsB hMonoTy hwsTy hBaseLo (by omega) hArgs
        refine pwp_call O.hEnv236 decode_spec_236 rfl ?_
        simp only [setAt, show (1 == 7) = false by decide, show (6 == 7) = false by decide,
          Bool.false_eq_true, ↓reduceIte, hl1', List.nil_append, List.cons_append]
        refine (PWP.of_wp (chk_inst_if_loose_triple env envV lctxK spBase (sloc 6) fvsK CC
          O.hEnv80 O.hEnv130 O.hEnv131 O.hEnv132 O.hEnv211 hDisjB ATy rC
          (by rw [hrCD, ← hcD]; exact hSzC) (O.substCtor_init ATy spBase (sloc 6).toNat hInvTy) hArgsTy
          (O.freshEpoch ATy hInvTy) hrCV _ rfl)).weaken ?_
        intro cVal stVal ⟨_, rVal, hstkVal, AVal, hCVal, hExtVal, _, hValV, hValD⟩ hokVal resVal htrVal
        rw [hstkVal] at htrVal; simp only [spec_236, takeResults, Option.some.injEq] at htrVal; rw [← htrVal]
        obtain ⟨hInvVal, hwsVal, hg6Val, hg10Val, hg41Val⟩ := O.substCtor_out AVal spBase (sloc 6).toNat hCVal
        have hMonoVal := ArenaMono.of_arenaExt hExtVal
        rw [hrCD] at hValD
        apply pwp_localSet; apply pwp_localGet; apply pwp_i32Eqz
        apply pwp_brIf
        · intro _; exact hFail _ rfl AVal.mem_size
        · intro _
          -- 3. `g 41 == 0`: check `ty : Sort u`, `t2 := infer_type val`, `is_def_eq_types t2 ty`
          apply pwp_globalGet; apply pwp_i32Eqz
          apply pwp_ifElse
          · intro _
            apply pwp_localGet
            refine pwp_call O.hEnv235 decode_spec_235 rfl ?_
            simp only [setAt, show (7 == 8) = false by decide, Bool.false_eq_true, beq_self_eq_true,
              ↓reduceIte, List.nil_append]
            have hTyVVal : AVal.exprValid rTy := (hMonoVal.1 _ hTyV).1
            refine (let_infer_sort_pwp O AVal hInvVal rTy hTyVVal).weaken ?_
            intro cS stS hS hokS resS htrS
            obtain ⟨rU, rfl⟩ := takeResults_one_eq htrS
            obtain ⟨hszS, hSOk⟩ := hS hokS rU htrS
            simp only [List.cons_append, List.nil_append]
            apply pwp_i32Const; apply pwp_i32LtS
            apply pwp_brIf
            · intro _; exact hFail _ rfl hszS
            · intro huGe
              have huNonneg : toInt32 rU ≥ 0 := by simp [Wasm.boolToU32] at huGe; exact huGe
              obtain ⟨hwsS, hg6S, hg10S, hg41S, AS, hMonoS, hInvS, _, hTySort⟩ := hSOk huNonneg
              rw [(hMonoVal.1 _ hTyV).2, hTyD] at hTySort
              apply pwp_localGet
              have hValVS : AS.exprValid rVal := (hMonoS.1 _ hValV).1
              obtain ⟨spIv, bIv, hEIv, hDIv, hPIv, hRIv, hInfV⟩ := O.infer_pwp AS hInvS rVal hValVS
              refine pwp_call hEIv hDIv (by rw [hPIv]; rfl) ?_
              simp only [setAt, beq_self_eq_true, ↓reduceIte, List.nil_append, List.cons_append]
              refine hInfV.weaken ?_
              intro cIv stIv hIv hokIv resIv htrIv
              rw [hRIv] at htrIv; obtain ⟨t2, rfl⟩ := takeResults_one_eq htrIv
              obtain ⟨hszIv, hwsIv, hg6Iv, hg10Iv, hg41Iv, hIvOk⟩ := hIv hokIv t2 htrIv
              simp only [List.cons_append, List.nil_append]
              apply pwp_localSet; apply pwp_localGet; apply pwp_i32Eqz
              apply pwp_brIf
              · intro _; exact hFail _ rfl (by rw [hszIv]; exact AS.mem_size)
              · intro ht2Ne
                have ht2Ne0 : t2 ≠ 0 := by
                  simp only [setAt, beq_self_eq_true, ↓reduceIte, Wasm.boolToU32] at ht2Ne
                  intro h; subst h; simp at ht2Ne
                obtain ⟨AIv, hMonoIv, hInvIv, ht2V, _, hValT2⟩ := hIvOk ht2Ne0
                rw [(hMonoS.1 _ hValV).2, hValD] at hValT2
                apply pwp_localGet; apply pwp_localGet
                have hTyVIv : AIv.exprValid rTy := (hMonoIv.1 _ (hMonoS.1 _ hTyVVal).1).1
                refine pwp_call O.hEnv237 decode_spec_237 rfl ?_
                simp only [setAt, beq_self_eq_true, show (7 == 9) = false by decide,
                  show (7 == 8) = false by decide, Bool.false_eq_true, ↓reduceIte,
                  List.nil_append, List.cons_append]
                refine (let_require_def_eq_pwp O AIv hInvIv t2 rTy ht2V hTyVIv).weaken ?_
                intro cDq stDq hDq hokDq resDq htrDq
                obtain ⟨rDq, rfl⟩ := takeResults_one_eq htrDq
                obtain ⟨hszDq, hDqOk⟩ := hDq hokDq rDq htrDq
                simp only [List.cons_append, List.nil_append]
                apply pwp_i32Eqz
                apply pwp_brIf
                · intro _; exact hFail _ rfl hszDq
                · intro hdqNe
                  have hdqNe0 : rDq ≠ 0 := by
                    simp only [Wasm.boolToU32] at hdqNe; intro h; subst h; simp at hdqNe
                  obtain ⟨hwsDq, hg6Dq, hg10Dq, hg41Dq, ADq, hMonoDq, hInvDq, hT2EqTy⟩ := hDqOk hdqNe0
                  have hTyDDq : AIv.denoteExpr rTy = VExpr.instantiateRevClosed fvsK 0 (lets[(sloc 6).toNat]'(by omega)).2.1 := by
                    rw [(hMonoIv.1 _ (hMonoS.1 _ hTyVVal).1).2, (hMonoS.1 _ hTyVVal).2, (hMonoVal.1 _ hTyV).2, hTyD]
                  rw [hTyDDq] at hT2EqTy
                  have hValHasTy : HasType envV lctxK
                      (VExpr.instantiateRevClosed fvsK 0 (lets[(sloc 6).toNat]'(by omega)).2.2)
                      (VExpr.instantiateRevClosed fvsK 0 (lets[(sloc 6).toNat]'(by omega)).2.1) :=
                    HasType.conv hValT2 hT2EqTy hTySort
                  -- 4. Push let-binder to lctx, store fvar & val, advance cur & i via `let_down_push_pwp`
                  apply pwp_nil
                  have hMono1Dq := ArenaMono.trans hMonoTy (ArenaMono.trans hMonoVal (ArenaMono.trans hMonoS (ArenaMono.trans hMonoIv hMonoDq)))
                  have hws1Dq : workStackBAgree smem stDq.mem :=
                    workStackBAgree_trans hwsTy (workStackBAgree_trans hwsVal
                      (workStackBAgree_trans hwsS (workStackBAgree_trans hwsIv hwsDq)))
                  have hg6DqEq : stDq.globals 6 = UInt32.ofNat (lctxBase.toNat + (sloc 6).toNat) :=
                    hg6Dq.trans (hg6Iv.trans (hg6S.trans (hg6Val.trans (hg6Ty.trans hg6))))
                  have hg10DqEq : stDq.globals 10 = g 10 :=
                    hg10Dq.trans (hg10Iv.trans (hg10S.trans (hg10Val.trans (hg10Ty.trans hg10))))
                  have hg41DqEq : stDq.globals 41 = 0 :=
                    hg41Dq.trans (hg41Iv.trans (hg41S.trans (hg41Val.trans (hg41Ty.trans hg41))))
                  have hcurVDq : ADq.exprValid (sloc 4) := (hMono1Dq.1 _ hcurV).1
                  have hcurDDq : ADq.denoteExpr (sloc 4) = wrapLet (lets.drop (sloc 6).toNat) bodyExpr :=
                    (hMono1Dq.1 _ hcurV).2.trans hcurD
                  have hTyVDq : ADq.exprValid rTy := (hMonoDq.1 _ hTyVIv).1
                  have hTyDDq' : ADq.denoteExpr rTy = VExpr.instantiateRevClosed fvsK 0 (lets[(sloc 6).toNat]'(by omega)).2.1 :=
                    (hMonoDq.1 _ hTyVIv).2.trans hTyDDq
                  have hValVDq : ADq.exprValid rVal := (hMonoDq.1 _ (hMonoIv.1 _ hValVS).1).1
                  have hValDDq : ADq.denoteExpr rVal = VExpr.instantiateRevClosed fvsK 0 (lets[(sloc 6).toNat]'(by omega)).2.2 :=
                    (hMonoDq.1 _ (hMonoIv.1 _ hValVS).1).2.trans
                      ((hMonoIv.1 _ hValVS).2.trans ((hMonoS.1 _ hValV).2.trans hValD))
                  have hArgsDq : ArgsValid ADq spBase (sloc 6).toNat fvsK :=
                    argsValid_of_mono_wsB hMono1Dq hws1Dq hBaseLo (by omega) hArgs
                  refine let_down_push_pwp O hiStrict hLen hBaseLo hValsEq hValsHi hLctxBnd
                    ADq hInvDq hg6DqEq _ (by simp [setAt, hl1']) (by simp [setAt, hl2'])
                    (by simp [setAt]) (by simp [setAt]) (by simp [setAt]) (by simp [setAt])
                    hcurVDq hcurDDq hTyVDq hTyDDq' hValVDq hValDDq hArgsDq hFail ?_
                  intro m2 g2 A2 rFv fvNode rNext hMono2 hInv2 hg6_2 hg10_2 hg41_2 hrFvVal hFreshK
                    hNextV hNextD hfvNodeV hfvNodeD hArgsNext hOldSlots hNewFv hNewVal
                  apply pwp_br
                  have hi1Nat : (sloc 6 + 1).toNat = (sloc 6).toNat + 1 := by
                    rw [UInt32.toNat_add]; have : (1 : UInt32).toNat = 1 := rfl; omega
                  have hMono12 : ArenaMono A1 A2 := ArenaMono.trans hMono1Dq hMono2
                  have hNextSz : sizeOf (wrapLet (lets.drop ((sloc 6).toNat + 1)) bodyExpr) ≤ sizeOf (A.denoteExpr root) := by
                    have hlt : sizeOf (wrapLet (lets.drop ((sloc 6).toNat + 1)) bodyExpr) < sizeOf (A1.denoteExpr (sloc 4)) := by
                      rw [hcurD, hDrop]; rcases lets[(sloc 6).toNat]'(by omega) with ⟨_, _, _⟩; simp [wrapLet]; omega
                    omega
                  refine ⟨rfl, hg10_2.trans hg10DqEq, hg41_2.trans hg41DqEq,
                    fun k hk4 hk6 hk7 hk8 hk9 hk10 => by
                      simp [setAt, hk4, hk6, hk7, hk8, hk9, hk10, hlocK k hk4 hk6 hk7 hk8 hk9 hk10],
                    by simp [setAt, hi1Nat]; omega,
                    by simp [setAt, hi1Nat, hg6_2], ?_⟩
                  have hFin : ∀ k : Nat, k = (sloc 6).toNat + 1 →
                      ∃ A2' : ArenaValid m2 g2 envV (letSpineLctx lctx0 lctxBase.toNat lets k),
                        ArenaMono A A2' ∧ O.inv A2' ∧ A2'.exprValid rNext ∧
                        sizeOf (A2'.denoteExpr rNext) ≤ sizeOf (A.denoteExpr root) ∧
                        A2'.denoteExpr rNext = wrapLet (lets.drop k) bodyExpr ∧
                        ArgsValid A2' spBase k ((List.range k).map (fun j => VExpr.fvar (UInt32.ofNat (lctxBase.toNat + 1 + j)))) ∧
                        (∀ j (hj : j < k) (hjL : j < lets.length),
                          let fvE := m2.read32 (spBase + (UInt32.ofNat j <<< (2 &&& 31)))
                          let valE := m2.read32 (spVals + (UInt32.ofNat j <<< (2 &&& 31)))
                          let fvs := (List.range j).map (fun l => VExpr.fvar (UInt32.ofNat (lctxBase.toNat + 1 + l)))
                          A2'.exprValid fvE ∧ A2'.denoteExpr fvE = .fvar (UInt32.ofNat (lctxBase.toNat + 1 + j)) ∧
                          A2'.exprValid valE ∧ A2'.denoteExpr valE = VExpr.instantiateRevClosed fvs 0 (lets[j]'hjL).2.2 ∧
                          (A2'.denoteExpr valE).looseBVarRange = 0) ∧
                        (∀ j (hj : j < k) (hjL : j < lets.length),
                          let fid := UInt32.ofNat (lctxBase.toNat + 1 + j)
                          let fvs := (List.range j).map (fun l => VExpr.fvar (UInt32.ofNat (lctxBase.toNat + 1 + l)))
                          let tyI := VExpr.instantiateRevClosed fvs 0 (lets[j]'hjL).2.1
                          let valI := VExpr.instantiateRevClosed fvs 0 (lets[j]'hjL).2.2
                          VLctx.find? (letSpineLctx lctx0 lctxBase.toNat lets j) fid = none ∧
                          (∃ u : VLevel, HasType envV (letSpineLctx lctx0 lctxBase.toNat lets j) tyI (.sort u)) ∧
                          HasType envV (letSpineLctx lctx0 lctxBase.toNat lets j) valI tyI) := by
                    rintro _ rfl
                    refine ⟨A2, ArenaMono.trans hExt1 hMono12, hInv2, hNextV,
                      by rw [hNextD]; exact hNextSz, hNextD, hArgsNext, ?_, ?_⟩
                    · intro j hj hjL
                      by_cases hltj : j < (sloc 6).toNat
                      · have hjN : (UInt32.ofNat j).toNat = j := ofNat_toNat_lt (by omega)
                        have ⟨_, h1lo, h1hi⟩ := wsB_slot_addr (base := spBase) (idx := UInt32.ofNat j) hBaseLo (by omega)
                        have ⟨_, h2lo, h2hi⟩ := wsB_slot_addr (base := spVals) (idx := UInt32.ofNat j) (by omega) (by omega)
                        obtain ⟨hOld1, hOld2⟩ := hOldSlots j hltj
                        rw [hOld1, hOld2, read32_eq_of_workStackBAgree hws1Dq h1lo h1hi,
                            read32_eq_of_workStackBAgree hws1Dq h2lo h2hi]
                        obtain ⟨hfvV, hfvD, hvvV, hvvD, hvvCl⟩ := hSlots j hltj hjL
                        exact ⟨(hMono12.1 _ hfvV).1, (hMono12.1 _ hfvV).2.trans hfvD,
                          (hMono12.1 _ hvvV).1, (hMono12.1 _ hvvV).2.trans hvvD,
                          by rw [(hMono12.1 _ hvvV).2]; exact hvvCl⟩
                      · have hjeq : j = (sloc 6).toNat := by omega
                        subst hjeq
                        rw [UInt32.ofNat_toNat, hNewFv, hNewVal]
                        have hValD2 : A2.denoteExpr rVal = VExpr.instantiateRevClosed fvsK 0 (lets[(sloc 6).toNat]'(by omega)).2.2 :=
                          (hMono2.1 _ hValVDq).2.trans hValDDq
                        have hValCl : (A2.denoteExpr rVal).looseBVarRange = 0 := by
                          rw [hValD2]
                          have hfvsCl : ∀ x ∈ fvsK, x.looseBVarRange = 0 := by
                            intro x hx; simp only [fvsK, List.mem_map, List.mem_range] at hx
                            rcases hx with ⟨_, _, rfl⟩; rfl
                          have h1 := lbr_instantiateRevClosed_le fvsK hfvsCl (lets[(sloc 6).toNat]'(by omega)).2.2 0
                          have h2 := lbr_wrapLet_val_le lets bodyExpr 0 (by rw [← hWrap]; omega) (sloc 6).toNat (by omega)
                          have hlenF : fvsK.length = (sloc 6).toNat := by simp [fvsK]
                          have h0 : Nat.max 0 ((lets[(sloc 6).toNat]'(by omega)).2.2.looseBVarRange - fvsK.length) = 0 := by
                            simp only [Nat.max_def]; split <;> omega
                          omega
                        exact ⟨hfvNodeV, by rw [hfvNodeD, hrFvVal], (hMono2.1 _ hValVDq).1, hValD2, hValCl⟩
                    · intro j hj hjL
                      by_cases hltj : j < (sloc 6).toNat
                      · exact hSteps j hltj hjL
                      · have hjeq : j = (sloc 6).toNat := by omega
                        subst hjeq
                        exact ⟨by rw [← hrFvVal]; exact hFreshK, ⟨_, hTySort⟩, hValHasTy⟩
                  have hFin' := hFin (sloc 6 + 1).toNat hi1Nat
                  simpa [setAt] using hFin'
          · intro hg41Ne
            have h41 : stVal.globals 41 = 0 := hg41Val.trans (hg41Ty.trans hg41)
            rw [h41] at hg41Ne; simp [Wasm.boolToU32] at hg41Ne


end Proofs.CoreDttSound
