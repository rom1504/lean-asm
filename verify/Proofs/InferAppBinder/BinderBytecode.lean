import Proofs.InferAppBinder.BinderDownLoop

/-!
  `Proofs.InferAppBinder.BinderBytecode` — End-to-End Real Wasm32 Bytecode Soundness for
  `$chk_infer_binder` (func 240), `$chk_infer_lam` (func 241), and `$chk_infer_forall` (func 242).

  Directly steps through `chkInferBinderInstrs` (`decode_spec_240`), `chkInferLamInstrs`
  (`decode_spec_241`), and `chkInferForallInstrs` (`decode_spec_242`) over `ByteMem`, composing:
  - `chk_infer_binder_count_loop_pwp` (count loop)
  - `chk_infer_binder_down_loop_pwp` (down loop + `chk_inst_if_loose_triple` -> `Proofs.SubstRec`)
  - `r2_lctx_restore_triple` & `chk_lctx_cleanup_triple` (context restore & fail cleanup)
  - `chk_infer_binder_up_forall_pwp` + `HasType.forallE_spine_sound`
  - `chk_infer_binder_up_lam_pwp` (`Proofs.SubstAbstract.r2_abstract_range_triple`) + `HasType.lam_spine_sound`
-/

namespace Proofs.InferAppBinder

open Wasm Wasm.Hoare Wasm.VCG Spec Generated.All Generated.Vertical
open Proofs.VerticalCore Proofs.SubstRec Proofs.SubstAbstract

/-- Fail-exit cleanup tail (lines 107–108 of `spec_240`): calls `$chk_lctx_cleanup` and returns `0`,
    vacuously discharging any postcondition guarded by `ty ≠ 0`. -/
private theorem pwp_binder_fail_tail {env : ModuleEnv} {envV : VEnv}
    (O : BinderOps env envV) {s : ByteState}
    (hstk : s.stack = []) (hmem : Kernel.memSizeBytes ≤ s.mem.sizeBytes)
    {P : ByteState → UInt32 → Prop} :
    PWP env [.localGet 4, .localGet 15, .localGet 2, .call FuncId.chk_lctx_cleanup, .i32Const 0] s
      (fun c st' => (c = .normal ∨ c = .ret) → ∀ ty, takeResults 1 st'.stack = some [ty] → ty ≠ 0 → P st' ty) := by
  cases s with | mk sloc sglob smem sstk =>
  dsimp only at hstk hmem; subst hstk
  apply pwp_localGet; apply pwp_localGet; apply pwp_localGet
  refine pwp_call O.hEnv239 decode_spec_239 rfl ?_
  simp only [List.nil_append]
  have hCleanWP := chk_lctx_cleanup_triple env O.hEnv120 sglob smem hmem (sloc 4) (sloc 15) (sloc 2) _ rfl
  refine (PWP.of_wp hCleanWP).weaken ?_
  intro c1 st1 ⟨_, hstk1, _, _, _⟩ _ res1 htr1
  have hEmp : res1 = [] := by
    change takeResults 0 st1.stack = some res1 at htr1
    rw [hstk1] at htr1; simp [takeResults] at htr1; exact htr1
  subst hEmp; simp only [List.nil_append]
  apply pwp_i32Const; apply pwp_nil
  intro _ ty htr hne; simp [takeResults] at htr; subst htr; exact absurd rfl hne

/-- **Flagship Real-Bytecode Theorem for `$chk_infer_binder` (func 240, `spec_240`)**:
    Whenever `$chk_infer_binder(e, isForall)` executes on real Wasm32 bytecode over `ByteMem`
    and returns a nonzero type `ty ≠ 0`:
    - `ArenaValid` is monotonically extended (`ArenaMono A A'`),
    - `$g_lctx_sp` (`g 6`), `$g_sp_b` (`g 10`), and `$g_chk_infer_only` (`g 41`) are restored,
    - `A'.exprValid ty`, and
    - `Spec.HasType envV lctx (A.denoteExpr e) (A'.denoteExpr ty)`.
    Parameterized ONLY on `BinderOps` (arena/level/lctx constructors + recursive `infer_type`/`whnf`);
    ZERO assumed substitution or abstraction contracts (`SubstRec` and `SubstAbstract` are composed directly!). -/
theorem chk_infer_binder_pwp
    {env : ModuleEnv} {envV : VEnv} {lctx : VLctx}
    (O : BinderOps env envV)
    {m g} (A : ArenaValid m g envV lctx) (hInv : O.inv A)
    (e isForall : UInt32)
    (heV : A.exprValid e)
    (hSz : sizeOf (A.denoteExpr e) < 2 ^ 28)
    (hSpLo : 0x3B000000 ≤ (g 10).toNat)
    (hSpHi : (g 10).toNat ≤ 0x3BFFFFF0)
    (hLctxRoom : (g 6).toNat + sizeOf (A.denoteExpr e) < 2 ^ 32)
    (hInferOnly : isForall = 0 → g 41 = 0)
    (hFreshFVar : ∀ id : VName, (g 6).toNat < id.toNat → (A.denoteExpr e).occursFVar id = false) :
    PWP env chkInferBinderInstrs ⟨initLocals [e, isForall], g, m, []⟩
      (fun c st' => (c = .normal ∨ c = .ret) →
        ∀ ty, takeResults 1 st'.stack = some [ty] → ty ≠ 0 →
          st'.globals 6 = g 6 ∧ st'.globals 10 = g 10 ∧ st'.globals 41 = g 41 ∧
          ∃ A' : ArenaValid st'.mem st'.globals envV lctx,
            ArenaMono A A' ∧ O.inv A' ∧ A'.exprValid ty ∧
            HasType envV lctx (A.denoteExpr e) (A'.denoteExpr ty)) := by
  let Post : CtrlPred := fun c st' => (c = .normal ∨ c = .ret) →
    ∀ ty, takeResults 1 st'.stack = some [ty] → ty ≠ 0 →
      st'.globals 6 = g 6 ∧ st'.globals 10 = g 10 ∧ st'.globals 41 = g 41 ∧
      ∃ A' : ArenaValid st'.mem st'.globals envV lctx,
        ArenaMono A A' ∧ O.inv A' ∧ A'.exprValid ty ∧
        HasType envV lctx (A.denoteExpr e) (A'.denoteExpr ty)
  unfold chkInferBinderInstrs
  -- Prologue: save `g 10` (loc 2), `g 6` (loc 4), `r2_lctx_save()` (loc 15), `tag` (loc 8), `cur := e` (loc 5), `n := 0` (loc 6)
  apply pwp_globalGet; apply pwp_localSet
  apply pwp_globalGet; apply pwp_localSet
  refine pwp_call O.hEnv118 decode_spec_118 rfl ?_
  · unfold r2LctxSaveInstrs
    obtain ⟨spG, bdG, hEG, hDG, hPG, hRG, hPwpG⟩ := O.r2CtxGet_pwp m g
    refine pwp_call hEG hDG (by rw [hPG]; rfl) ?_
    refine hPwpG.weaken ?_
    intro cG stG hG hokG resG htrG
    rw [hRG] at htrG
    obtain ⟨savedCtx, rfl⟩ := takeResults_one_eq htrG
    obtain ⟨hmG, hgG⟩ := hG hokG savedCtx htrG
    rw [hmG, hgG]
    simp only [List.cons_append, List.nil_append]
    apply pwp_nil
    intro _ resS htrS
    obtain ⟨savedCtx', rfl⟩ := takeResults_one_eq htrS
    change takeResults 1 [savedCtx] = some [savedCtx'] at htrS
    simp [takeResults] at htrS; subst htrS
    simp only [List.cons_append, List.nil_append]
    apply pwp_localSet
    apply pwp_i32Const; apply pwp_i32Const; apply pwp_localGet; apply pwp_select; apply pwp_localSet
    apply pwp_localGet; apply pwp_localSet
    apply pwp_i32Const; apply pwp_localSet
    -- Count loop (`$cnt_lp`)
    refine chk_infer_binder_count_loop_pwp A O.hEnv206 O.hEnv209 e isForall _
      (by simp [setAt, initLocals]) (by simp [setAt]) (by simp [setAt, initLocals]) heV (by omega) ?_
    intro locC bs hlocCK hbsLen hbodyV0 hWrap
    have hl0C : locC 0 = e := by rw [hlocCK 0 (by decide) (by decide)]; simp [setAt, initLocals]
    have hl1C : locC 1 = isForall := by rw [hlocCK 1 (by decide) (by decide)]; simp [setAt, initLocals]
    have hl2C : locC 2 = g 10 := by rw [hlocCK 2 (by decide) (by decide)]; simp [setAt]
    have hl4C : locC 4 = g 6 := by rw [hlocCK 4 (by decide) (by decide)]; simp [setAt]
    let n := locC 6
    -- Note `n.toNat ≤ sizeOf (A.denoteExpr e)` because each wrapper adds ≥ 1 to sizeOf!
    have hnLeSz : n.toNat ≤ sizeOf (A.denoteExpr e) := by
      have hW : ∀ (xs : List (VName × VExpr × UInt32)) (b : VExpr),
          xs.length ≤ sizeOf (if isForall != 0 then wrapForall xs b else wrapLam xs b) := by
        intro xs b; induction xs with
        | nil => simp
        | cons p ps ihp =>
          rcases p with ⟨nm, dm, bi⟩
          by_cases hF : (isForall != 0) = true <;> simp [hF, wrapForall, wrapLam] at ihp ⊢ <;> omega
      rw [← hbsLen, hWrap]; exact hW bs (A.denoteExpr (locC 5))
    -- Stack B allocation + overflow guard
    apply pwp_localGet; apply pwp_localGet; apply pwp_i32Const; apply pwp_i32Shl; apply pwp_i32Add; apply pwp_localSet
    apply pwp_localGet; apply pwp_localGet; apply pwp_i32Const; apply pwp_i32Shl; apply pwp_i32Add
    apply pwp_i32Const; apply pwp_i32GtU
    apply pwp_ifElse
    · -- Overflow: `set_error(13, e, n); return 0`
      intro _
      apply pwp_i32Const; apply pwp_localGet; apply pwp_localGet
      obtain ⟨spE, bdE, hEE, hDE, hPE, hRE, hPwpE⟩ := O.setError_pwp m g 13 e n
      refine pwp_call hEE hDE (by rw [hPE]; rfl) ?_
      simp only [setAt, show (0 == 3) = false by decide, show (6 == 3) = false by decide,
        Bool.false_eq_true, ↓reduceIte, hl0C, List.nil_append]
      refine hPwpE.weaken ?_
      intro cE stE hE hokE resE htrE
      have hEmp : resE = [] := by rw [hRE] at htrE; simp [takeResults] at htrE; exact htrE
      subst hEmp; simp only [List.nil_append]
      apply pwp_i32Const; apply pwp_ret
      intro _ ty htr hne; simp [takeResults] at htr; subst htr; exact absurd rfl hne
    · -- No overflow: `spAux = g 10 + n*4`, `spAux + n*4 ≤ 0x3BFFFFF0 < 0x3C000000`
      intro hNoOvf
      have hshN : (n <<< (2 &&& 31)).toNat = n.toNat * 4 := by
        rw [UInt32.toNat_shiftLeft]
        have h2 : ((2 : UInt32) &&& 31).toNat % 32 = 2 := by decide
        rw [h2, Nat.shiftLeft_eq]; omega
      let spBase := g 10
      let spAux := spBase + (n <<< (2 &&& 31))
      have hspBaseLo : 0x3B000000 ≤ spBase.toNat := hSpLo
      have hspBaseHi : spBase.toNat ≤ 0x3BFFFFF0 := hSpHi
      have hNoOvfLe : (spAux + (n <<< (2 &&& 31))).toNat ≤ 1006632944 := by
        simp only [setAt, show (6 == 3) = false by decide, beq_self_eq_true, Bool.false_eq_true,
          ↓reduceIte, hl2C, Wasm.boolToU32] at hNoOvf
        have hNotGt : ¬ (spAux + (n <<< (2 &&& 31)) > (1006632944 : UInt32)) := by
          simpa [spAux, spBase, n] using hNoOvf
        exact UInt32.not_lt.mp hNotGt
      apply pwp_nil
      apply pwp_localGet; apply pwp_localGet; apply pwp_i32Const; apply pwp_i32Shl; apply pwp_i32Add; apply pwp_globalSet
      let gB := setAt g 10 (spAux + (n <<< (2 &&& 31)))
      have hgB : ∀ k, k ≠ 10 → gB k = g k := fun k hk => by simp [gB, setAt, hk]
      let AB := Proofs.InferAppBinder.ArenaValid.of_workStackB_mod A rfl hgB (fun _ _ => rfl)
      have hInvB : O.inv AB := O.inv_wsB A rfl hgB (fun _ _ => rfl) hInv
      have hExt0B : ArenaMono A AB := ⟨fun _ h => ⟨h, rfl⟩, fun _ h => ⟨h, rfl⟩⟩
      apply pwp_block
      apply pwp_localGet; apply pwp_localSet
      apply pwp_i32Const; apply pwp_localSet
      have hAuxEq : spAux.toNat = spBase.toNat + n.toNat * 4 := by
        simp only [spAux, UInt32.toNat_add, hshN]; omega
      have hAuxHi : spAux.toNat + n.toNat * 4 ≤ 0x3C000000 := by
        have hsum : (spAux + (n <<< (2 &&& 31))).toNat = spAux.toNat + n.toNat * 4 := by
          rw [UInt32.toNat_add, hshN]; omega
        omega
      let locD0 := setAt (setAt (setAt locC 3 spAux) 5 e) 7 0
      have hLocD0Eq : setAt (setAt (setAt locC 3 (locC 2 + locC 6 <<< (2 &&& 31))) 5
          (setAt locC 3 (locC 2 + locC 6 <<< (2 &&& 31)) 0)) 7 0 = locD0 := by
        simp [locD0, spAux, spBase, n, hl2C, hl0C, setAt]
      have hGlobBEq : setAt g 10 (setAt locC 3 (locC 2 + locC 6 <<< (2 &&& 31)) 3 +
          setAt locC 3 (locC 2 + locC 6 <<< (2 &&& 31)) 6 <<< (2 &&& 31)) = gB := by
        simp [gB, spAux, spBase, n, hl2C, setAt]
      rw [hLocD0Eq, hGlobBEq]
      refine chk_infer_binder_down_loop_pwp O AB hInvB locD0 e isForall spBase spAux (g 6) n bs
        (A.denoteExpr (locC 5))
        (by simp [locD0, setAt, hl1C]) (by simp [locD0, setAt, hl2C]; rfl) (by simp [locD0, setAt])
        (by simp [locD0, setAt]) (by simp [locD0, setAt]; rfl) (by simp [locD0, setAt])
        (by simp [gB, setAt]) (by intro h0; simp [gB, setAt, hInferOnly h0])
        hbsLen hSpLo hAuxEq hAuxHi (by omega) heV (by change sizeOf (A.denoteExpr e) < 2 ^ 32; omega) hWrap
        ?_ ?_
      · intro s hstkS hmemS; exact pwp_binder_fail_tail O hstkS hmemS
      intro mD gD AD locD hExtBD hInvD hg6D hg10D hg41D hlocDK hbodyVD hbodyDD hbodySzD hArgsD hDomsD hForallD hLamD
      have hl1D : locD 1 = isForall := by rw [hlocDK 1 (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [locD0, setAt, hl1C]
      have hl2D : locD 2 = spBase := by rw [hlocDK 2 (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [locD0, setAt, hl2C]; rfl
      have hl3D : locD 3 = spAux := by rw [hlocDK 3 (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [locD0, setAt]
      have hl4D : locD 4 = g 6 := by rw [hlocDK 4 (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [locD0, setAt, hl4C]
      have hl6D : locD 6 = n := by rw [hlocDK 6 (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [locD0, setAt]; rfl
      -- Body instantiation: `loc 5 := chk_inst_if_loose(cur, spBase, n)`
      let lctxN := spineLctx lctx (g 6).toNat bs n.toNat
      let fvsN := (List.range n.toNat).map (fun j => VExpr.fvar (UInt32.ofNat ((g 6).toNat + 1 + j)))
      apply pwp_localGet; apply pwp_localGet; apply pwp_localGet
      refine pwp_call O.hEnv236 decode_spec_236 rfl ?_
      simp only [hl2D, hl6D, List.nil_append]
      have hbodySz0 : sizeOf (A.denoteExpr (locC 5)) ≤ sizeOf (A.denoteExpr e) := hbodySzD
      have hInstBody := chk_inst_if_loose_triple env envV lctxN spBase n fvsN
        (O.substCtor lctxN mD gD spBase n.toNat)
        O.hEnv80 O.hEnv130 O.hEnv131 O.hEnv132 O.hEnv211
        (Or.inr (by omega)) AD (locD 5) (by rw [hbodyDD]; omega)
        (O.substCtor_init AD spBase n.toNat hInvD) hArgsD (O.freshEpoch AD hInvD) hbodyVD _ rfl
      refine (PWP.of_wp hInstBody).weaken ?_
      intro cIB stIB ⟨_, bodyInst, hstkIB, AIB, hCInvIB, hExtIB, _, hbodyInstV, hbodyInstD⟩ _ resIB htrIB
      obtain ⟨rIB, rfl⟩ := takeResults_one_eq htrIB
      change takeResults 1 stIB.stack = some [rIB] at htrIB
      rw [hstkIB] at htrIB; simp [takeResults] at htrIB; subst htrIB
      obtain ⟨hInvIB, hwsIB, hg6IB, hg10IB, hg41IB⟩ := O.substCtor_out AIB spBase n.toNat hCInvIB
      have hExtDIB : ArenaMono AD AIB := ArenaMono.of_arenaExt hExtIB
      simp only [List.cons_append, List.nil_append]
      apply pwp_localSet; apply pwp_localGet; apply pwp_i32Eqz
      apply pwp_brIf
      · intro h0; exact absurd (by simp [setAt, Wasm.boolToU32] at h0; exact h0) (AIB.expr_valid_ne0 bodyInst hbodyInstV)
      · intro _
        -- Body inference: `loc 13 := infer_type(bodyInst)`
        apply pwp_localGet
        obtain ⟨spInf, bdInf, hEInf, hDInf, hPInf, hRInf, hPwpInf⟩ := O.infer_pwp AIB hInvIB bodyInst hbodyInstV
        refine pwp_call hEInf hDInf (by rw [hPInf]; rfl) ?_
        simp only [setAt, beq_self_eq_true, ↓reduceIte, List.nil_append]
        refine hPwpInf.weaken ?_
        intro cInf stInf hInf hokInf resInf htrInf
        rw [hRInf] at htrInf
        obtain ⟨bodyTy, rfl⟩ := takeResults_one_eq htrInf
        obtain ⟨hszInf, hwsInf, hg6Inf, hg10Inf, hg41Inf, hInfOk⟩ := hInf hokInf bodyTy htrInf
        simp only [List.cons_append, List.nil_append]
        -- Context restore: `g 6 := lctxBase; r2_lctx_restore(savedCtx)`
        apply pwp_localSet; apply pwp_localGet; apply pwp_globalSet; apply pwp_localGet
        refine pwp_call O.hEnv120 decode_spec_120 rfl ?_
        simp only [List.nil_append]
        have hMemInf : Kernel.memSizeBytes ≤ stInf.mem.sizeBytes := by rw [hszInf]; exact AIB.mem_size
        have hRestWP := r2_lctx_restore_triple env (setAt stInf.globals 6 (setAt (setAt locD 5 bodyInst) 13 bodyTy 4))
          stInf.mem hMemInf (setAt (setAt locD 5 bodyInst) 13 bodyTy 15) _ rfl
        refine (PWP.of_wp hRestWP).weaken ?_
        intro cR stR ⟨_, hstkR, hgR, hszR, hmemR⟩ _ resR htrR
        have hEmpR : resR = [] := by
          change takeResults 0 stR.stack = some resR at htrR
          rw [hstkR] at htrR; simp [takeResults] at htrR; exact htrR
        subst hEmpR; simp only [List.nil_append]
        apply pwp_localGet; apply pwp_i32Eqz
        apply pwp_brIf
        · intro _; exact pwp_binder_fail_tail O rfl (by rw [hszR]; exact hMemInf)
        · intro htyNz
          have htyNe0 : bodyTy ≠ 0 := by intro h; subst h; simp [setAt, Wasm.boolToU32] at htyNz
          obtain ⟨AInf, hExtIBInf, hInvInf, hbodyTyV, hbodyTyLbr, hbodyTySz, hBodyHasTy⟩ := hInfOk htyNe0
          rw [hbodyInstD, hbodyDD] at hBodyHasTy
          have hloc4Eq : setAt (setAt locD 5 bodyInst) 13 bodyTy 4 = g 6 := by simp [setAt, hl4D]
          have hFindAgree : ∀ id : UInt32, id ≠ 0 → id ≤ g 6 → VLctx.find? lctx id = VLctx.find? lctxN id := by
            intro id _ hle; exact (spineLctx_find_old lctx (g 6).toNat bs n.toNat (by omega) id hle).symm
          obtain ⟨AR0, hAR0eV, hAR0eD, hAR0lV, hAR0lD, hInvR0⟩ :=
            O.lctxRestore_arena AInf stR.mem (g 6) hszR hmemR hFindAgree A.lctx_sp_bound
          have hAR : ∃ AR : ArenaValid stR.mem stR.globals envV lctx,
              AR.exprValid = AInf.exprValid ∧ AR.denoteExpr = AInf.denoteExpr ∧
              AR.lvlValid = AInf.lvlValid ∧ AR.denoteLevel = AInf.denoteLevel ∧ O.inv AR := by
            rw [hgR, hloc4Eq]; exact ⟨AR0, hAR0eV, hAR0eD, hAR0lV, hAR0lD, hInvR0⟩
          obtain ⟨AR, hAReV, hAReD, hARlV, hARlD, hInvR⟩ := hAR
          have hExtInfR : ArenaMono AInf AR :=
            ⟨fun _ h => ⟨by rw [hAReV]; exact h, by rw [hAReD]⟩,
             fun _ h => ⟨by rw [hARlV]; exact h, by rw [hARlD]⟩⟩
          have hExtDR := ArenaMono.trans hExtDIB (ArenaMono.trans hExtIBInf hExtInfR)
          have hExt0R := ArenaMono.trans hExt0B (ArenaMono.trans hExtBD hExtDR)
          have hwsDR : workStackBAgree mD stR.mem :=
            workStackBAgree_trans (workStackBAgree_trans hwsIB hwsInf)
              (fun x hx1 _ => hmemR x (Or.inr (by omega)))
          have hg6R : stR.globals 6 = g 6 := by rw [hgR, hloc4Eq]; simp [setAt]
          have hg10R : stR.globals 10 = gD 10 := by
            rw [hgR]; simp [setAt, hg10Inf, hg10IB]
          have hg41R : stR.globals 41 = g 41 := by
            rw [hgR]; simp [setAt, hg41Inf, hg41IB, hg41D, gB]
          -- Up-loop dispatch on `isForall` (`loc 1`)
          apply pwp_localGet
          apply pwp_ifElse
          · -- ForallE branch (lines 79–91)
            intro hIsF
            have hFTrue : (isForall != 0) = true := by simpa [setAt, hl1D] using hIsF
            apply pwp_localGet
            refine pwp_call O.hEnv226 decode_spec_226 rfl ?_
            simp only [setAt, beq_self_eq_true, ↓reduceIte, List.nil_append]
            refine (ensure_sort_ops_pwp O AR hInvR bodyTy (by rw [hAReV]; exact hbodyTyV)).weaken ?_
            intro cES stES hES hokES resES htrES
            obtain ⟨vId, rfl⟩ := takeResults_one_eq htrES
            obtain ⟨hszES, hESOk⟩ := hES hokES vId htrES
            simp only [List.cons_append, List.nil_append]
            apply pwp_localSet; apply pwp_localGet; apply pwp_i32Const; apply pwp_i32LtS
            apply pwp_brIf
            · intro _; exact pwp_binder_fail_tail O rfl (by rw [hszES]; exact AR.mem_size)
            · intro hvGe
              have hvNonneg : toInt32 vId ≥ 0 := by simp [setAt, Wasm.boolToU32] at hvGe; exact hvGe
              obtain ⟨hwsES, hg6ES, hg10ES, hg41ES, AES, hExtRES, hInvES, hvV, hBodySortEq⟩ := hESOk hvNonneg
              apply pwp_localGet; apply pwp_localSet
              obtain ⟨us, husL, hAuxU, hDomU⟩ := hForallD hFTrue
              have hAuxES : ∀ (j : Nat) (hj : j < n.toNat),
                  let uId := stES.mem.read32 (spAux + (UInt32.ofNat j <<< (2 &&& 31)))
                  AES.lvlValid uId ∧ AES.denoteLevel uId = us[j]'(by omega) := by
                intro j hj
                have hjNat : (UInt32.ofNat j).toNat = j := ofNat_toNat_lt (by omega)
                have ⟨_, hLoJ, hHiJ⟩ := wsB_slot_addr (base := spAux) (idx := UInt32.ofNat j) (by omega) (by omega)
                rw [read32_eq_of_workStackBAgree (workStackBAgree_trans hwsDR hwsES) hLoJ hHiJ]
                have ⟨hv, hd⟩ := hAuxU j hj
                have hExtDES := ArenaMono.trans hExtDR hExtRES
                exact ⟨(hExtDES.2 _ hv).1, (hExtDES.2 _ hv).2.trans hd⟩
              refine chk_infer_binder_up_forall_pwp O AES hInvES _ spAux n us (AES.denoteLevel vId)
                (by simp [setAt, hl3D]) (by simp [setAt, hl6D]) husL (by omega) hAuxHi hAuxES
                (by simp [setAt, hvV]) (by simp [setAt]; intro _; rfl) ?_
              intro mU gU AU locU hExtESU hInvU _ hg6U _ hg41U hlocUK hresVU ⟨vOut, hresDU, hImEqv⟩
              apply pwp_nil; apply pwp_localGet; apply pwp_globalSet; apply pwp_localGet; apply pwp_ret
              intro _ ty htr _
              simp [takeResults] at htr; subst htr
              have hloc2U : locU 2 = spBase := by
                rw [hlocUK 2 (by decide) (by decide) (by decide) (by decide)]; simp [setAt, hl2D]
              let gFinal := setAt gU 10 spBase
              have hgFinal : ∀ k, k ≠ 10 → gFinal k = gU k := fun k hk => by simp [gFinal, setAt, hk]
              let AFinal := Proofs.InferAppBinder.ArenaValid.of_workStackB_mod AU rfl hgFinal (fun _ _ => rfl)
              have hInvFinal : O.inv AFinal := O.inv_wsB AU rfl hgFinal (fun _ _ => rfl) hInvU
              have hExt0F : ArenaMono A AFinal :=
                ArenaMono.trans hExt0R (ArenaMono.trans hExtRES (ArenaMono.trans hExtESU
                  ⟨fun _ h => ⟨h, rfl⟩, fun _ h => ⟨h, rfl⟩⟩))
              dsimp only; rw [hloc2U]
              refine ⟨by simp [setAt, hg6U, hg6ES, hg6R], by simp [setAt]; rfl,
                by simp [setAt, hg41U, hg41ES, hg41R], AFinal, hExt0F, hInvFinal, hresVU, ?_⟩
              rw [hWrap]; simp only [hFTrue, ↓reduceIte]
              change HasType envV lctx (wrapForall bs (A.denoteExpr (locC 5))) (AU.denoteExpr (locU 13))
              rw [hresDU]
              have hBodySort : HasType envV lctxN (VExpr.instantiateRevClosed fvsN 0 (A.denoteExpr (locC 5)))
                  (.sort (AES.denoteLevel vId)) := by
                have hSub : ∀ id d, VLctx.find? lctx id = some d → VLctx.find? lctxN id = some d := by
                  have hbsLen' : bs.length = n.toNat := hbsLen
                  intro id d hid
                  have hInd : ∀ k, k ≤ n.toNat → VLctx.find? (spineLctx lctx (g 6).toNat bs k) id = some d := by
                    intro k hk; induction k with
                    | zero => exact hid
                    | succ j ih =>
                      have hPrev := ih (by omega)
                      have hFresh := (hDomsD j (by omega)).1
                      rw [spineLctx_step lctx (g 6).toNat bs j (by omega)]
                      have hne : (UInt32.ofNat ((g 6).toNat + 1 + j) == id) = false := by
                        apply beq_eq_false_iff_ne.mpr; intro heq; subst heq; rw [hFresh] at hPrev; cases hPrev
                      unfold VLctx.find?; simp only [List.find?_cons, hne]; exact hPrev
                  exact hInd n.toNat (Nat.le_refl _)
                have hEqN := hBodySortEq lctxN hSub
                rw [hAReD] at hEqN
                exact HasType.conv hBodyHasTy hEqN (HasType.sort _)
              exact HasType.forallE_spine_sound n.toNat (g 6).toNat bs lctx (A.denoteExpr (locC 5))
                us (AES.denoteLevel vId) vOut hbsLen husL (by omega)
                (fun k hk => by
                  have hF := hFreshFVar (UInt32.ofNat ((g 6).toNat + 1 + k)) (by rw [ofNat_toNat_lt (by omega)]; omega)
                  rw [hWrap] at hF; simpa [hFTrue] using hF)
                hDomU hBodySort hImEqv
          · -- Lam branch (lines 92–104)
            intro hNotF
            have hF0 : isForall = 0 := by simp [setAt, hl1D] at hNotF; exact hNotF
            have hF0b : (isForall != 0) = false := by simp [hF0]
            have hbsLen' : bs.length = n.toNat := hbsLen
            have hAuxLam : ∀ (j : Nat) (hj : j < n.toNat),
                let bId := stR.mem.read32 (spAux + (UInt32.ofNat j <<< (2 &&& 31)))
                AR.exprValid bId ∧
                ∃ bd, AR.denoteExpr bId = .lam (bs[j]'(by omega)).1 (bs[j]'(by omega)).2.1 bd (bs[j]'(by omega)).2.2 := by
              intro j hj
              have hjNat : (UInt32.ofNat j).toNat = j := ofNat_toNat_lt (by omega)
              have ⟨_, hLoJ, hHiJ⟩ := wsB_slot_addr (base := spAux) (idx := UInt32.ofNat j) (by omega) (by omega)
              rw [read32_eq_of_workStackBAgree hwsDR hLoJ hHiJ]
              obtain ⟨hbV, bd, hbD⟩ := hLamD hF0 j hj
              exact ⟨(hExtDR.1 _ hbV).1, bd, (hExtDR.1 _ hbV).2.trans hbD⟩
            refine chk_infer_binder_up_lam_pwp O AR hInvR _ spAux (g 6) n bs
              (by simp [setAt, hl3D]) (by simp [setAt, hl4D]) (by simp [setAt, hl6D])
              hbsLen (by omega) hAuxHi (by omega)
              (by simp [setAt, hAReD]; omega) hAuxLam (by simp [setAt, hAReV, hbodyTyV]) ?_
            intro mU gU AU locU hExtRU hInvU _ hg6U _ hg41U hlocUK hresVU hresDU
            apply pwp_nil; apply pwp_localGet; apply pwp_globalSet; apply pwp_localGet; apply pwp_ret
            intro _ ty htr _
            simp [takeResults] at htr; subst htr
            have hloc2U : locU 2 = spBase := by
              rw [hlocUK 2 (by decide) (by decide) (by decide)]; simp [setAt, hl2D]
            let gFinal := setAt gU 10 spBase
            have hgFinal : ∀ k, k ≠ 10 → gFinal k = gU k := fun k hk => by simp [gFinal, setAt, hk]
            let AFinal := Proofs.InferAppBinder.ArenaValid.of_workStackB_mod AU rfl hgFinal (fun _ _ => rfl)
            have hInvFinal : O.inv AFinal := O.inv_wsB AU rfl hgFinal (fun _ _ => rfl) hInvU
            have hExt0F : ArenaMono A AFinal :=
              ArenaMono.trans hExt0R (ArenaMono.trans hExtRU ⟨fun _ h => ⟨h, rfl⟩, fun _ h => ⟨h, rfl⟩⟩)
            dsimp only; rw [hloc2U]
            refine ⟨by simp [setAt, hg6U, hg6R], by simp [setAt]; rfl,
              by simp [setAt, hg41U, hg41R], AFinal, hExt0F, hInvFinal, hresVU, ?_⟩
            rw [hWrap]; simp only [hF0b, Bool.false_eq_true, ↓reduceIte]
            change HasType envV lctx (wrapLam bs (A.denoteExpr (locC 5))) (AU.denoteExpr (locU 13))
            simp only [setAt, beq_self_eq_true, ↓reduceIte, hAReD] at hresDU
            rw [hresDU]
            exact HasType.lam_spine_sound n.toNat (g 6).toNat bs lctx (A.denoteExpr (locC 5))
              (AInf.denoteExpr bodyTy) hbsLen (by omega) hbodyTyLbr
              (fun k hk => by
                have hF := hFreshFVar (UInt32.ofNat ((g 6).toNat + 1 + k)) (by rw [ofNat_toNat_lt (by omega)]; omega)
                rw [hWrap] at hF; simpa [hF0b] using hF)
              hDomsD hBodyHasTy

/-- **Flagship Real-Bytecode Theorem for `$chk_infer_lam` (func 241, `spec_241`)**:
    Discharges `$chk_infer_lam` directly from `decode_spec_241` via `chk_infer_binder_pwp`. -/
theorem chk_infer_lam_pwp
    {env : ModuleEnv} {envV : VEnv} {lctx : VLctx}
    (O : BinderOps env envV) (hEnv240 : env FuncId.chk_infer_binder = some spec_240)
    {m g} (A : ArenaValid m g envV lctx) (hInv : O.inv A) (e : UInt32)
    (heV : A.exprValid e) (hSz : sizeOf (A.denoteExpr e) < 2 ^ 28)
    (hSpLo : 0x3B000000 ≤ (g 10).toNat) (hSpHi : (g 10).toNat ≤ 0x3BFFFFF0)
    (hLctxRoom : (g 6).toNat + sizeOf (A.denoteExpr e) < 2 ^ 32)
    (hInferOnly : g 41 = 0)
    (hFreshFVar : ∀ id : VName, (g 6).toNat < id.toNat → (A.denoteExpr e).occursFVar id = false) :
    PWP env chkInferLamInstrs ⟨initLocals [e], g, m, []⟩
      (fun c st' => (c = .normal ∨ c = .ret) →
        ∀ ty, takeResults 1 st'.stack = some [ty] → ty ≠ 0 →
          st'.globals 6 = g 6 ∧ st'.globals 10 = g 10 ∧ st'.globals 41 = g 41 ∧
          ∃ A' : ArenaValid st'.mem st'.globals envV lctx,
            ArenaMono A A' ∧ O.inv A' ∧ A'.exprValid ty ∧
            HasType envV lctx (A.denoteExpr e) (A'.denoteExpr ty)) := by
  exact chk_infer_lam_of_binder
    (Q := fun ty g' m' => g' 6 = g 6 ∧ g' 10 = g 10 ∧ g' 41 = g 41 ∧
      ∃ A' : ArenaValid m' g' envV lctx, ArenaMono A A' ∧ O.inv A' ∧ A'.exprValid ty ∧
        HasType envV lctx (A.denoteExpr e) (A'.denoteExpr ty)) e
    ⟨spec_240, ⟨14, chkInferBinderInstrs⟩, hEnv240, decode_spec_240, rfl, rfl,
      chk_infer_binder_pwp O A hInv e 0 heV hSz hSpLo hSpHi hLctxRoom (fun _ => hInferOnly) hFreshFVar⟩

/-- **Flagship Real-Bytecode Theorem for `$chk_infer_forall` (func 242, `spec_242`)**:
    Discharges `$chk_infer_forall` directly from `decode_spec_242` via `chk_infer_binder_pwp`. -/
theorem chk_infer_forall_pwp
    {env : ModuleEnv} {envV : VEnv} {lctx : VLctx}
    (O : BinderOps env envV) (hEnv240 : env FuncId.chk_infer_binder = some spec_240)
    {m g} (A : ArenaValid m g envV lctx) (hInv : O.inv A) (e : UInt32)
    (heV : A.exprValid e) (hSz : sizeOf (A.denoteExpr e) < 2 ^ 28)
    (hSpLo : 0x3B000000 ≤ (g 10).toNat) (hSpHi : (g 10).toNat ≤ 0x3BFFFFF0)
    (hLctxRoom : (g 6).toNat + sizeOf (A.denoteExpr e) < 2 ^ 32)
    (hFreshFVar : ∀ id : VName, (g 6).toNat < id.toNat → (A.denoteExpr e).occursFVar id = false) :
    PWP env chkInferForallInstrs ⟨initLocals [e], g, m, []⟩
      (fun c st' => (c = .normal ∨ c = .ret) →
        ∀ ty, takeResults 1 st'.stack = some [ty] → ty ≠ 0 →
          st'.globals 6 = g 6 ∧ st'.globals 10 = g 10 ∧ st'.globals 41 = g 41 ∧
          ∃ A' : ArenaValid st'.mem st'.globals envV lctx,
            ArenaMono A A' ∧ O.inv A' ∧ A'.exprValid ty ∧
            HasType envV lctx (A.denoteExpr e) (A'.denoteExpr ty)) := by
  exact chk_infer_forall_of_binder
    (Q := fun ty g' m' => g' 6 = g 6 ∧ g' 10 = g 10 ∧ g' 41 = g 41 ∧
      ∃ A' : ArenaValid m' g' envV lctx, ArenaMono A A' ∧ O.inv A' ∧ A'.exprValid ty ∧
        HasType envV lctx (A.denoteExpr e) (A'.denoteExpr ty)) e
    ⟨spec_240, ⟨14, chkInferBinderInstrs⟩, hEnv240, decode_spec_240, rfl, rfl,
      chk_infer_binder_pwp O A hInv e 1 heV hSz hSpLo hSpHi hLctxRoom (fun h => by cases h) hFreshFVar⟩

end Proofs.InferAppBinder
