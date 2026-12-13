import Proofs.InferAppBinder.BinderDownPwpn

/-!
  `Proofs.InferAppBinder.BinderPwpn` — Flagship Fuel-Indexed `Wasm.Hoare.PWPn` Soundness
  for `$chk_infer_binder` (func 240, `spec_240`, `decode_spec_240`).
-/

namespace Proofs.InferAppBinder

open Wasm Spec Generated.All Generated.Vertical
open Wasm.Hoare (PWPn StatePred CtrlPred
  pwpn_nil pwpn_seq pwpn_localGet pwpn_localSet pwpn_globalGet pwpn_globalSet pwpn_select
  pwpn_i32Const pwpn_i32Eqz pwpn_i32GtU pwpn_i32LtS pwpn_i32Add pwpn_i32Sub pwpn_i32Shl
  pwpn_i32Load pwpn_ret pwpn_br pwpn_brIf pwpn_block pwpn_ifElse pwpn_loop pwpn_call_raw pwpn_call_same_raw)
open Wasm.VCG hiding takeResults_one_eq
open Proofs.VerticalCore Proofs.SubstRec Proofs.SubstAbstract

private theorem pwpn_binder_fail_tail {env : ModuleEnv} {envV : VEnv} {fuelN : Nat}
    (O : BinderOpsN env envV fuelN) {s : ByteState}
    (hstk : s.stack = [])
    {P : ByteState → UInt32 → Prop} :
    PWPn env (fuelN + 1) [.localGet 4, .localGet 15, .localGet 2, .call FuncId.chk_lctx_cleanup, .i32Const 0] s
      (fun c st' => (c = .normal ∨ c = .ret) → ∀ ty, takeResults 1 st'.stack = some [ty] → ty ≠ 0 → P st' ty) := by
  cases s with | mk sloc sglob smem sstk =>
  dsimp only at hstk; subst hstk
  apply pwpn_localGet; apply pwpn_localGet; apply pwpn_localGet
  refine pwpn_call_raw O.hEnv239 decode_spec_239 rfl (fun _ _ _ _ _ => ?_)
  intro _ res1 htr1
  have hEmp : res1 = [] := by
    change takeResults 0 _ = some res1 at htr1; simp [takeResults] at htr1; exact htr1
  subst hEmp; simp only [List.nil_append]
  apply pwpn_i32Const; apply pwpn_nil
  intro _ ty htr hne; simp [takeResults] at htr; subst htr; exact absurd rfl hne

/-- **Flagship Fuel-Indexed Real-Bytecode Theorem for `$chk_infer_binder` (`spec_240`)**:
    Proves `Wasm.Hoare.PWPn env (fuelN + 1)` directly on `chkInferBinderInstrs` with
    recursive callees (`infer_type`, `chk_infer_sort`, `ensure_sort`) bound at fuel `fuelN`
    and realistic below-SP Work Stack B framing. -/
theorem chk_infer_binder_pwpn
    {env : ModuleEnv} {envV : VEnv} {lctx : VLctx} {fuelN : Nat}
    (O : BinderOpsN env envV fuelN)
    {m g} (A : ArenaValid m g envV lctx) (hInv : O.inv A)
    (e isForall : UInt32)
    (heV : A.exprValid e) (heCl : (A.denoteExpr e).looseBVarRange = 0)
    (hSz : sizeOf (A.denoteExpr e) < 2 ^ 28)
    (hSpLo : 0x3B000000 ≤ (g 10).toNat) (hSpHi : (g 10).toNat ≤ 0x3BFFFFF0)
    (hFloorEq : O.spFloor = g 10)
    (hLctxRoom : (g 6).toNat + sizeOf (A.denoteExpr e) < 2 ^ 32)
    (hg41 : g 41 = 0)
    (hFreshFVar : ∀ id : VName, (g 6).toNat < id.toNat → (A.denoteExpr e).occursFVar id = false) :
    PWPn env (fuelN + 1) chkInferBinderInstrs ⟨initLocals [e, isForall], g, m, []⟩
      (fun c st' => (c = .normal ∨ c = .ret) →
        ∀ ty, takeResults 1 st'.stack = some [ty] → ty ≠ 0 →
          st'.globals 6 = g 6 ∧ st'.globals 10 = g 10 ∧ st'.globals 41 = 0 ∧
          ∃ A' : ArenaValid st'.mem st'.globals envV lctx,
            ArenaMono A A' ∧ O.inv A' ∧ A'.exprValid ty ∧
            HasType envV lctx (A.denoteExpr e) (A'.denoteExpr ty)) := by
  unfold chkInferBinderInstrs
  apply pwpn_globalGet; apply pwpn_localSet
  apply pwpn_globalGet; apply pwpn_localSet
  refine pwpn_call_raw O.hEnv118 decode_spec_118 rfl ?_
  unfold r2LctxSaveInstrs
  obtain ⟨spG, bdG, hEG, hDG, hPG, hRG, hPwpG⟩ := O.r2CtxGet_pwp m g
  refine pwpn_call_same_raw hEG hDG (by rw [hPG]; rfl) ?_
  refine (hPwpG.to_pwpn fuelN).weaken ?_
  intro cG stG hG hokG resG htrG
  rw [hRG] at htrG; obtain ⟨savedCtx, rfl⟩ := takeResults_one_eq htrG
  obtain ⟨hmG, hgG⟩ := hG hokG savedCtx htrG; rw [hmG, hgG]
  simp only [List.cons_append, List.nil_append]
  apply pwpn_nil; intro _ resS htrS
  obtain ⟨savedCtx', rfl⟩ := takeResults_one_eq htrS
  change takeResults 1 [savedCtx] = some [savedCtx'] at htrS; simp [takeResults] at htrS; subst htrS
  simp only [List.cons_append, List.nil_append]
  apply pwpn_localSet; apply pwpn_i32Const; apply pwpn_i32Const; apply pwpn_localGet; apply pwpn_select; apply pwpn_localSet
  apply pwpn_localGet; apply pwpn_localSet; apply pwpn_i32Const; apply pwpn_localSet
  -- Count loop (`$cnt_lp`) — non-recursive, lifted via `pwpn_seq` + `PWP.to_pwpn`!
  let loc0 := setAt (setAt (setAt (setAt (setAt (setAt (initLocals [e, isForall]) 2 (g 10)) 4 (g 6)) 15 savedCtx)
    8 (if isForall != 0 then 6 else 5)) 5 e) 6 0
  let cntInstr : Instr :=
    .block .empty
      [.loop .empty
        [.localGet 5, .call FuncId.chk_expr_tag, .localGet 8, .i32Ne, .brIf 1,
         .localGet 6, .i32Const 1, .i32Add, .localSet 6,
         .localGet 5, .call FuncId.chk_expr_c, .localSet 5, .br 0]]
  refine pwpn_seq (is1 := [cntInstr]) ?_
  have hCnt : PWP env [cntInstr] ⟨loc0, g, m, []⟩
      (fun c st1 => c = .normal ∧ st1.globals = g ∧ st1.mem = m ∧ st1.stack = [] ∧
        ∃ bs : List (VName × VExpr × UInt32),
          (∀ k, k ≠ 5 → k ≠ 6 → st1.locals k = loc0 k) ∧
          bs.length = (st1.locals 6).toNat ∧ A.exprValid (st1.locals 5) ∧
          A.denoteExpr e = (if isForall != 0 then wrapForall bs (A.denoteExpr (st1.locals 5))
            else wrapLam bs (A.denoteExpr (st1.locals 5)))) := by
    refine chk_infer_binder_count_loop_pwp A O.hEnv206 O.hEnv209 e isForall loc0
      (by simp [loc0, setAt]) (by simp [loc0, setAt]) (by simp [loc0, setAt]) heV (by omega) ?_
    intro locC bs hlocCK hbsLen hbodyV0 hWrap
    exact pwp_nil ⟨rfl, rfl, rfl, rfl, bs, hlocCK, hbsLen, hbodyV0, hWrap⟩
  refine (hCnt.to_pwpn (fuelN + 1)).weaken ?_
  intro c1 st1 ⟨hc1, hg1, hm1, hstk1, bs, hlocCK, hbsLen, hbodyV0, hWrap⟩
  subst hc1; rcases st1 with ⟨locC, g1, m1, stk1⟩
  dsimp only at hg1 hm1 hstk1 hlocCK hbsLen hbodyV0 hWrap; cases hg1; cases hm1; cases hstk1
  have hl0C : locC 0 = e := by rw [hlocCK 0 (by decide) (by decide)]; simp [loc0, setAt, initLocals]
  have hl1C : locC 1 = isForall := by rw [hlocCK 1 (by decide) (by decide)]; simp [loc0, setAt, initLocals]
  have hl2C : locC 2 = g 10 := by rw [hlocCK 2 (by decide) (by decide)]; simp [loc0, setAt]
  have hl4C : locC 4 = g 6 := by rw [hlocCK 4 (by decide) (by decide)]; simp [loc0, setAt]
  let n := locC 6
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
  apply pwpn_localGet; apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Shl; apply pwpn_i32Add; apply pwpn_localSet
  apply pwpn_localGet; apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Shl; apply pwpn_i32Add
  apply pwpn_i32Const; apply pwpn_i32GtU; apply pwpn_ifElse
  · intro _
    apply pwpn_i32Const; apply pwpn_localGet; apply pwpn_localGet
    obtain ⟨spE, bdE, hEE, hDE, hPE, hRE, hPwpE⟩ := O.setError_pwp m g 13 e n
    refine pwpn_call_raw hEE hDE (by rw [hPE]; rfl) ?_
    simp only [setAt, show (0 == 3) = false by decide, show (6 == 3) = false by decide,
      Bool.false_eq_true, ↓reduceIte, hl0C, List.nil_append]
    refine (hPwpE.to_pwpn fuelN).weaken ?_
    intro cE stE hE hokE resE htrE
    have hEmp : resE = [] := by rw [hRE] at htrE; simp [takeResults] at htrE; exact htrE
    subst hEmp; simp only [List.nil_append]
    apply pwpn_i32Const; apply pwpn_ret
    intro _ ty htr hne; simp [takeResults] at htr; subst htr; exact absurd rfl hne
  · intro hNoOvf
    have hshN : (n <<< (2 &&& 31)).toNat = n.toNat * 4 := by
      rw [UInt32.toNat_shiftLeft]; have h2 : ((2 : UInt32) &&& 31).toNat % 32 = 2 := by decide
      rw [h2, Nat.shiftLeft_eq]; omega
    let spBase := g 10
    let spAux := spBase + (n <<< (2 &&& 31))
    have hspBaseLo : 0x3B000000 ≤ spBase.toNat := hSpLo
    have hspBaseHi : spBase.toNat ≤ 0x3BFFFFF0 := hSpHi
    have hNoOvfLe : (spAux + (n <<< (2 &&& 31))).toNat ≤ 0x3BFFFFF0 := by
      simp only [setAt, show (6 == 3) = false by decide, beq_self_eq_true, Bool.false_eq_true,
        ↓reduceIte, hl2C, Wasm.boolToU32] at hNoOvf
      have hNotGt : ¬ (spAux + (n <<< (2 &&& 31)) > (1006632944 : UInt32)) := by
        intro h
        have h' : g 10 + locC 6 <<< (2 &&& 31) + locC 6 <<< (2 &&& 31) > 1006632944 := h
        simp only [h', ↓reduceIte] at hNoOvf; exact absurd hNoOvf (by decide)
      exact UInt32.not_lt.mp hNotGt
    have hAuxEq : spAux.toNat = spBase.toNat + n.toNat * 4 := by simp only [spAux, UInt32.toNat_add, hshN]; omega
    have hAuxHi : spAux.toNat + n.toNat * 4 ≤ 0x3BFFFFF0 := by
      have hsum : (spAux + (n <<< (2 &&& 31))).toNat = spAux.toNat + n.toNat * 4 := by rw [UInt32.toNat_add, hshN]; omega
      omega
    apply pwpn_nil
    apply pwpn_localGet; apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Shl; apply pwpn_i32Add; apply pwpn_globalSet
    let gB := setAt g 10 (spAux + (n <<< (2 &&& 31)))
    have hgB : ∀ k, k ≠ 10 → gB k = g k := fun k hk => by simp [gB, setAt, hk]
    have hgB10 : (gB 10).toNat = spAux.toNat + n.toNat * 4 := by
      simp only [gB, setAt, beq_self_eq_true, ↓reduceIte]; rw [UInt32.toNat_add, hshN]; omega
    let AB := Proofs.InferAppBinder.ArenaValid.of_workStackB_mod A rfl hgB (fun _ _ => rfl)
    have hInvB : O.inv AB := O.inv_wsB A rfl hgB (by have hspB : (g 10).toNat = spBase.toNat := rfl; rw [hFloorEq, hgB10, hspB]; omega) (fun _ _ => rfl) hInv
    have hExt0B : ArenaMono A AB := ⟨fun _ h => ⟨h, rfl⟩, fun _ h => ⟨h, rfl⟩⟩
    apply pwpn_block; apply pwpn_localGet; apply pwpn_localSet; apply pwpn_i32Const; apply pwpn_localSet
    let locD0 := setAt (setAt (setAt locC 3 spAux) 5 e) 7 0
    have hLocD0Eq : setAt (setAt (setAt locC 3 (locC 2 + locC 6 <<< (2 &&& 31))) 5
        (setAt locC 3 (locC 2 + locC 6 <<< (2 &&& 31)) 0)) 7 0 = locD0 := by
      simp [locD0, spAux, spBase, n, hl2C, hl0C, setAt]
    have hGlobBEq : setAt g 10 (setAt locC 3 (locC 2 + locC 6 <<< (2 &&& 31)) 3 +
        setAt locC 3 (locC 2 + locC 6 <<< (2 &&& 31)) 6 <<< (2 &&& 31)) = gB := by
      simp [gB, spAux, spBase, n, hl2C, setAt]
    rw [hLocD0Eq, hGlobBEq]
    refine chk_infer_binder_down_loop_pwpn O AB hInvB locD0 e isForall spBase spAux (g 6) n bs
      (A.denoteExpr (locC 5))
      (by simp [locD0, setAt, hl1C]) (by simp [locD0, setAt, hl2C]; rfl) (by simp [locD0, setAt])
      (by simp [locD0, setAt]) (by simp [locD0, setAt]; rfl) (by simp [locD0, setAt])
      (by simp [gB, setAt]) (by simp [gB, setAt, hg41]) hFloorEq
      hbsLen hSpLo hAuxEq hAuxHi hgB10 (by omega) heV heCl
      (by change sizeOf (A.denoteExpr e) < 2 ^ 32; omega) hWrap hFreshFVar ?_ ?_
    · intro s hstkS; exact pwpn_binder_fail_tail O hstkS
    intro mD gD AD locD hExtBD hInvD hg6D hg10D hg41D hlocDK hbodyVD hbodyDD hbodySzD hArgsD hDomsD hForallD hLamD
    have hl1D : locD 1 = isForall := by rw [hlocDK 1 (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [locD0, setAt, hl1C]
    have hl2D : locD 2 = spBase := by rw [hlocDK 2 (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [locD0, setAt, hl2C]; rfl
    have hl3D : locD 3 = spAux := by rw [hlocDK 3 (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [locD0, setAt]
    have hl4D : locD 4 = g 6 := by rw [hlocDK 4 (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [locD0, setAt, hl4C]
    have hl6D : locD 6 = n := by rw [hlocDK 6 (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [locD0, setAt]; rfl
    -- Body instantiation: `loc 5 := chk_inst_if_loose(cur, spBase, n)`
    let lctxN := spineLctx lctx (g 6).toNat bs n.toNat
    let fvsN := (List.range n.toNat).map (fun j => VExpr.fvar (UInt32.ofNat ((g 6).toNat + 1 + j)))
    apply pwpn_localGet; apply pwpn_localGet; apply pwpn_localGet
    refine pwpn_call_raw O.hEnv236 decode_spec_236 rfl ?_
    simp only [hl2D, hl6D, List.nil_append]
    have hbodySz0 : sizeOf (A.denoteExpr (locC 5)) ≤ sizeOf (A.denoteExpr e) := hbodySzD
    have hInstBody := chk_inst_if_loose_triple env envV lctxN spBase n fvsN
      (O.substCtor lctxN mD gD spBase n.toNat)
      O.hEnv80 O.hEnv130 O.hEnv131 O.hEnv132 O.hEnv211
      (Or.inr (by omega)) AD (locD 5) (by rw [hbodyDD]; omega)
      (O.substCtor_init AD spBase n.toNat hInvD) hArgsD (O.freshEpoch AD hInvD) hbodyVD _ rfl
    refine ((PWP.of_wp hInstBody).to_pwpn fuelN).weaken ?_
    intro cIB stIB ⟨_, bodyInst, hstkIB, AIB, hCInvIB, hExtIB, _, hbodyInstV, hbodyInstD⟩ _ resIB htrIB
    obtain ⟨rIB, rfl⟩ := takeResults_one_eq htrIB
    change takeResults 1 stIB.stack = some [rIB] at htrIB; rw [hstkIB] at htrIB; simp [takeResults] at htrIB; subst htrIB
    obtain ⟨hInvIB, hwsIB, hg6IB, hg10IB, hg41IB⟩ := O.substCtor_out AIB spBase n.toNat hCInvIB
    have hExtDIB : ArenaMono AD AIB := ArenaMono.of_arenaExt hExtIB
    simp only [List.cons_append, List.nil_append]
    apply pwpn_localSet; apply pwpn_localGet; apply pwpn_i32Eqz; apply pwpn_brIf
    · intro h0; exact absurd (by simp [setAt, Wasm.boolToU32] at h0; exact h0) (AIB.expr_valid_ne0 bodyInst hbodyInstV)
    · intro _
      have hg10IB' : (stIB.globals 10).toNat = spAux.toNat + n.toNat * 4 := by rw [hg10IB, hg10D]; exact hgB10
      have hg6IB' : stIB.globals 6 = UInt32.ofNat ((g 6).toNat + n.toNat) := hg6IB.trans hg6D
      have hBdCl : (AIB.denoteExpr bodyInst).looseBVarRange = 0 := by
        rw [hbodyInstD, hbodyDD]
        have hfvsCl : ∀ x ∈ fvsN, x.looseBVarRange = 0 := by
          intro x hx; simp only [fvsN, List.mem_map] at hx; rcases hx with ⟨_, _, rfl⟩; rfl
        have h1 := binder_lbr_inst_le fvsN hfvsCl (A.denoteExpr (locC 5)) 0
        have h2 : (A.denoteExpr (locC 5)).looseBVarRange ≤ n.toNat := hbsLen ▸ (lbr_wrapBinder_sub (by rw [← hWrap]; exact heCl)).2
        simp only [fvsN, List.length_map, List.length_range] at h1
        rw [Nat.sub_eq_zero_of_le h2] at h1; exact Nat.eq_zero_of_le_zero h1
      have hBdFresh : ∀ id : VName, (stIB.globals 6).toNat < id.toNat → (AIB.denoteExpr bodyInst).occursFVar id = false := by
        intro id hid; rw [hbodyInstD, hbodyDD]
        have hid0 : (g 6).toNat < id.toNat := by rw [hg6IB', ofNat_toNat_lt (by omega)] at hid; omega
        have hfvsF : ∀ x ∈ fvsN, x.occursFVar id = false := by
          intro x hx; simp only [fvsN, List.mem_map, List.mem_range] at hx
          rcases hx with ⟨j, hj, rfl⟩; simp only [VExpr.occursFVar, beq_eq_false_iff_ne]
          intro heq; have h1 := congrArg UInt32.toNat heq
          rw [hg6IB', ofNat_toNat_lt (by omega)] at hid; rw [ofNat_toNat_lt (by omega)] at h1; omega
        exact binder_occursFVar_inst id fvsN hfvsF _ 0
          (occursFVar_wrapBinder_sub (by rw [← hWrap]; exact hFreshFVar id hid0)).2
      apply pwpn_localGet
      obtain ⟨spInf, bdInf, hEInf, hDInf, hPInf, hRInf, hPwpInf⟩ := O.infer_pwpn AIB hInvIB bodyInst hbodyInstV
        hBdCl (by omega) (by omega) (Or.inl (hg41IB.trans hg41D)) hBdFresh
      refine pwpn_call_raw hEInf hDInf (by rw [hPInf]; rfl) ?_
      simp only [setAt, beq_self_eq_true, ↓reduceIte, List.nil_append]
      refine hPwpInf.weaken ?_
      intro cInf stInf hInf hokInf resInf htrInf
      rw [hRInf] at htrInf; obtain ⟨bodyTy, rfl⟩ := takeResults_one_eq htrInf
      have hInfOk := hInf hokInf bodyTy htrInf
      simp only [List.cons_append, List.nil_append]
      apply pwpn_localSet; apply pwpn_localGet; apply pwpn_globalSet; apply pwpn_localGet
      by_cases hty0 : bodyTy = 0
      · subst hty0
        refine pwpn_call_raw O.hEnv120 decode_spec_120 rfl (fun _ _ _ _ _ => ?_)
        intro _ resR htrR
        have hEmpR : resR = [] := by change takeResults 0 _ = some resR at htrR; simp [takeResults] at htrR; exact htrR
        subst hEmpR; simp only [List.nil_append]
        apply pwpn_localGet; apply pwpn_i32Eqz; apply pwpn_brIf
        · intro _; exact pwpn_binder_fail_tail O rfl
        · intro hF; simp [setAt, Wasm.boolToU32] at hF
      obtain ⟨hwsInf, hg6Inf, hg10Inf, hg41Inf, AInf, hExtIBInf, hInvInf, hbodyTyV, hbodyTyLbr, hbodyTySz, hBodyHasTy⟩ := hInfOk hty0
      refine pwpn_call_raw O.hEnv120 decode_spec_120 rfl ?_
      simp only [List.nil_append]
      have hRestWP := r2_lctx_restore_triple env (setAt stInf.globals 6 (setAt (setAt locD 5 bodyInst) 13 bodyTy 4))
        stInf.mem AInf.mem_size (setAt (setAt locD 5 bodyInst) 13 bodyTy 15) _ rfl
      refine ((PWP.of_wp hRestWP).to_pwpn fuelN).weaken ?_
      intro cR stR ⟨_, hstkR, hgR, hszR, hmemR⟩ _ resR htrR
      have hEmpR : resR = [] := by change takeResults 0 stR.stack = some resR at htrR; rw [hstkR] at htrR; simp [takeResults] at htrR; exact htrR
      subst hEmpR; simp only [List.nil_append]
      apply pwpn_localGet; apply pwpn_i32Eqz; apply pwpn_brIf
      · intro _; exact pwpn_binder_fail_tail O rfl
      · intro htyNz
        have htyNe0 : bodyTy ≠ 0 := hty0
        rw [hbodyInstD, hbodyDD] at hBodyHasTy
        have hloc4Eq : setAt (setAt locD 5 bodyInst) 13 bodyTy 4 = g 6 := by simp [setAt, hl4D]
        have hFindAgree : ∀ id : UInt32, id ≠ 0 → id ≤ g 6 → VLctx.find? lctx id = VLctx.find? lctxN id := by
          intro id _ hle; exact (spineLctx_find_old lctx (g 6).toNat bs n.toNat (by omega) id hle).symm
        obtain ⟨AR0, hAR0eV, hAR0eD, hAR0lV, hAR0lD, hInvR0⟩ :=
          O.lctxRestore_arena AInf stR.mem (g 6) hInvInf hszR hmemR hFindAgree A.lctx_sp_bound
        have hAR : ∃ AR : ArenaValid stR.mem stR.globals envV lctx,
            AR.exprValid = AInf.exprValid ∧ AR.denoteExpr = AInf.denoteExpr ∧
            AR.lvlValid = AInf.lvlValid ∧ AR.denoteLevel = AInf.denoteLevel ∧ O.inv AR := by
          rw [hgR, hloc4Eq]; exact ⟨AR0, hAR0eV, hAR0eD, hAR0lV, hAR0lD, hInvR0⟩
        obtain ⟨AR, hAReV, hAReD, hARlV, hARlD, hInvR⟩ := hAR
        have hExtInfR : ArenaMono AInf AR :=
          ⟨fun _ h => ⟨by rw [hAReV]; exact h, by rw [hAReD]⟩, fun _ h => ⟨by rw [hARlV]; exact h, by rw [hARlD]⟩⟩
        have hExtDR := ArenaMono.trans hExtDIB (ArenaMono.trans hExtIBInf hExtInfR)
        have hExt0R := ArenaMono.trans hExt0B (ArenaMono.trans hExtBD hExtDR)
        have hgD10Nat : (gD 10).toNat = spAux.toNat + n.toNat * 4 := by rw [hg10D]; exact hgB10
        have hwsDR : memAgreeOn mD stR.mem 0x3B000000 (gD 10).toNat := by
          have h1 : memAgreeOn stIB.mem stInf.mem 0x3B000000 (gD 10).toNat := by rw [← hg10IB]; exact hwsInf
          have h2 : memAgreeOn stInf.mem stR.mem 0x3B000000 (gD 10).toNat := fun x hx _ => (hmemR x (Or.inr (by omega))).symm
          exact memAgreeOn_trans hwsIB (memAgreeOn_trans h1 h2)
        have hg6R : stR.globals 6 = g 6 := by rw [hgR, hloc4Eq]; simp [setAt]
        have hg10R : stR.globals 10 = gD 10 := by rw [hgR]; simp [setAt, hg10Inf, hg10IB]
        have hg41R : stR.globals 41 = 0 := by rw [hgR]; simp [setAt, hg41Inf, hg41IB, hg41D]
        -- Up-loop dispatch on `isForall` (`loc 1`)
        apply pwpn_localGet; apply pwpn_ifElse
        · -- ForallE branch
          intro hIsF
          have hFTrue : (isForall != 0) = true := by simpa [setAt, hl1D] using hIsF
          apply pwpn_localGet
          refine pwpn_call_raw O.hEnv226 decode_spec_226 rfl ?_
          simp only [setAt, beq_self_eq_true, ↓reduceIte, List.nil_append]
          refine (O.ensureSort_pwpn AR hInvR bodyTy (by rw [hAReV]; exact hbodyTyV)).weaken ?_
          intro cES stES hES hokES resES htrES
          obtain ⟨vId, rfl⟩ := takeResults_one_eq htrES
          have hESOk := hES hokES vId htrES
          simp only [List.cons_append, List.nil_append]
          apply pwpn_localSet; apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32LtS; apply pwpn_brIf
          · intro _; exact pwpn_binder_fail_tail O rfl
          · intro hvGe
            have hvNonneg : toInt32 vId ≥ 0 := by
              simp only [setAt, beq_self_eq_true, ↓reduceIte, Wasm.boolToU32] at hvGe
              by_cases hlt : toInt32 vId < toInt32 0
              · simp [hlt] at hvGe
              · have hz : toInt32 0 = 0 := rfl; omega
            obtain ⟨hwsES, hg6ES, hg10ES, hg41ES, AES, hExtRES, hInvES, hvV, hBodySortEq⟩ := hESOk hvNonneg
            apply pwpn_localGet; apply pwpn_localSet
            obtain ⟨us, husL, hAuxU, hDomU⟩ := hForallD hFTrue
            have hwsDES : memAgreeOn mD stES.mem 0x3B000000 (gD 10).toNat :=
              memAgreeOn_trans hwsDR (by rw [← hg10R]; exact hwsES)
            have hAuxES : ∀ (j : Nat) (hj : j < n.toNat),
                let uId := stES.mem.read32 (spAux + (UInt32.ofNat j <<< (2 &&& 31)))
                AES.lvlValid uId ∧ AES.denoteLevel uId = us[j]'(by omega) := by
              intro j hj
              have ⟨hEqJ, hLoJ, _⟩ := wsB_slot_addr (base := spAux) (idx := UInt32.ofNat j) (by omega) (by rw [ofNat_toNat_lt (by omega)]; omega)
              rw [ofNat_toNat_lt (by omega)] at hEqJ
              rw [(read32_eq_of_memAgreeOn hwsDES hLoJ (by omega) (by omega)).symm]
              have ⟨hv, hd⟩ := hAuxU j hj
              have hExtDES := ArenaMono.trans hExtDR hExtRES
              exact ⟨(hExtDES.2 _ hv).1, (hExtDES.2 _ hv).2.trans hd⟩
            -- Up-forall loop (`$up_f`) in `PWPn`
            let locUF0 := setAt (setAt (setAt (setAt locD 5 bodyInst) 13 bodyTy) 11 vId) 7 n
            let UFInv : StatePred := fun s =>
              s.stack = [] ∧ s.globals 6 = g 6 ∧ s.globals 10 = gD 10 ∧ s.globals 41 = 0 ∧
              memAgreeOn stES.mem s.mem 0x3B000000 (gD 10).toNat ∧
              (∀ k, k ≠ 7 → k ≠ 10 → k ≠ 11 → k ≠ 13 → s.locals k = locUF0 k) ∧
              (s.locals 7).toNat ≤ n.toNat ∧
              ∃ A1 : ArenaValid s.mem s.globals envV lctx,
                ArenaMono AES A1 ∧ O.inv A1 ∧ A1.lvlValid (s.locals 11) ∧
                ((us.drop (s.locals 7).toNat).foldr VLevel.imax (AES.denoteLevel vId)).isEquiv (A1.denoteLevel (s.locals 11))
            apply pwpn_block
            refine pwpn_loop UFInv ?_ ?_
            · refine ⟨rfl, hg6ES.trans hg6R, hg10ES.trans hg10R, hg41ES.trans hg41R, memAgreeOn_refl _ _ _,
                fun k hk7 _ _ _ => by simp only [locUF0, setAt, beq_false_of_ne hk7, Bool.false_eq_true, ↓reduceIte],
                by dsimp only; simp only [setAt, show (6 == 11) = false by decide, show (6 == 13) = false by decide,
                  show (6 == 5) = false by decide, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, hl6D]; exact Nat.le_refl _,
                AES, ArenaMono.refl AES, hInvES,
                by dsimp only; simp only [setAt, show (11 == 7) = false by decide, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]; exact hvV, ?_⟩
              dsimp only
              simp only [setAt, show (6 == 11) = false by decide, show (6 == 13) = false by decide,
                show (6 == 5) = false by decide, show (11 == 7) = false by decide,
                Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, hl6D]
              rw [List.drop_eq_nil_of_le (by rw [husL]; exact Nat.le_refl _)]
              exact fun _ => rfl
            · intro s ⟨hstk, hg6U, hg10U, hg41U, hwsU, hlocK, hiLe, A1, hMono1, hInv1, hv1V, hv1Eqv⟩
              rcases s with ⟨sloc, sglob, smem, sstk⟩
              dsimp only at hstk hg6U hg10U hg41U hwsU hlocK hiLe hv1V hv1Eqv; subst hstk
              have hl3U : sloc 3 = spAux := by rw [hlocK 3 (by decide) (by decide) (by decide) (by decide)]; simp [locUF0, setAt, hl3D]
              have hl2U : sloc 2 = spBase := by rw [hlocK 2 (by decide) (by decide) (by decide) (by decide)]; simp [locUF0, setAt, hl2D]
              apply pwpn_localGet; apply pwpn_i32Eqz; apply pwpn_brIf
              · intro hiZ
                have hi0 : (sloc 7).toNat = 0 := by
                  simp only [Wasm.boolToU32] at hiZ; by_cases h : sloc 7 = 0
                  · rw [h]; rfl
                  · simp [h] at hiZ
                rw [hi0, List.drop_zero] at hv1Eqv
                -- Exit `$up_f`: `mkSort`, restore `g 10`, return!
                apply pwpn_localGet
                obtain ⟨spMk, bMk, hEMk, hDMk, hPMk, hRMk, hMk⟩ := O.mkSort_pwp A1 hInv1 (sloc 11) hv1V
                refine pwpn_call_raw hEMk hDMk (by rw [hPMk]; rfl) ?_
                refine (hMk.to_pwpn fuelN).weaken ?_
                intro cMk stMk hMkPost hokMk resMk htrMk
                rw [hRMk] at htrMk; obtain ⟨resTy, rfl⟩ := takeResults_one_eq htrMk
                obtain ⟨_, _, hg6Mk, hg10Mk, hg41Mk, AMk, hMonoMk, hInvMk, hresV, hresD⟩ := hMkPost hokMk resTy htrMk
                simp only [List.cons_append, List.nil_append]
                apply pwpn_localSet; apply pwpn_nil; apply pwpn_localGet; apply pwpn_globalSet; apply pwpn_localGet; apply pwpn_ret
                intro _ ty htr _; simp only [takeResults, Option.some.injEq, List.cons.injEq, and_true] at htr; subst htr
                have hloc2F : setAt sloc 13 resTy 2 = spBase := by simp [setAt, hl2U]
                let gFinal := setAt stMk.globals 10 spBase
                have hgFinal : ∀ k, k ≠ 10 → gFinal k = stMk.globals k := fun k hk => by simp [gFinal, setAt, hk]
                let AFinal := Proofs.InferAppBinder.ArenaValid.of_workStackB_mod AMk rfl hgFinal (fun _ _ => rfl)
                have hInvFinal : O.inv AFinal := O.inv_wsB AMk rfl hgFinal (by simp [gFinal, setAt, hFloorEq, spBase]) (fun _ _ => rfl) hInvMk
                have hExt0F : ArenaMono A AFinal :=
                  ArenaMono.trans hExt0R (ArenaMono.trans hExtRES (ArenaMono.trans hMono1
                    (ArenaMono.trans hMonoMk ⟨fun _ h => ⟨h, rfl⟩, fun _ h => ⟨h, rfl⟩⟩)))
                dsimp only; rw [hloc2F]
                refine ⟨by simp [setAt, hg6Mk, hg6U], by simp [setAt]; rfl,
                  by simp [setAt, hg41Mk, hg41U], AFinal, hExt0F, hInvFinal,
                  by simp [setAt]; exact hresV, ?_⟩
                rw [hWrap]; simp only [hFTrue, ↓reduceIte]
                change HasType envV lctx (wrapForall bs (A.denoteExpr (locC 5))) (AMk.denoteExpr (setAt sloc 13 resTy 13))
                simp only [setAt, beq_self_eq_true, ↓reduceIte, hresD]
                have hBodySort : HasType envV lctxN (VExpr.instantiateRevClosed fvsN 0 (A.denoteExpr (locC 5)))
                    (.sort (AES.denoteLevel vId)) := by
                  have hbsLen' : bs.length = n.toNat := hbsLen
                  have hSub : ∀ id d, VLctx.find? lctx id = some d → VLctx.find? lctxN id = some d := by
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
                  have hEqN := hBodySortEq lctxN hSub; rw [hAReD] at hEqN
                  exact HasType.conv hBodyHasTy hEqN (HasType.sort _)
                exact HasType.forallE_spine_sound n.toNat (g 6).toNat bs lctx (A.denoteExpr (locC 5))
                  us (AES.denoteLevel vId) (A1.denoteLevel (sloc 11)) hbsLen husL (by omega)
                  (fun k hk => by
                    have hF := hFreshFVar (UInt32.ofNat ((g 6).toNat + 1 + k)) (by rw [ofNat_toNat_lt (by omega)]; omega)
                    rw [hWrap] at hF; simpa [hFTrue] using hF)
                  hDomU hBodySort hv1Eqv
              · intro hiNz
                have hiPos : 0 < (sloc 7).toNat := by
                  simp only [Wasm.boolToU32] at hiNz
                  have : sloc 7 ≠ 0 := by intro h; rw [h] at hiNz; simp at hiNz
                  exact Nat.pos_of_ne_zero (fun h => this (UInt32.toNat_inj.mp h))
                apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Sub; apply pwpn_localSet
                have hSubNat : (sloc 7 - 1).toNat = (sloc 7).toNat - 1 := u32_sub1_toNat hiPos
                have ⟨hA1Eq, hA1Lo, _⟩ := wsB_slot_addr (base := spAux) (idx := sloc 7 - 1) (by omega) (by omega)
                apply pwpn_localGet; apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Shl; apply pwpn_i32Add
                simp only [setAt, show (3 == 7) = false by decide, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, hl3U]
                apply pwpn_i32Load; intro addrU hEffU _
                have haddrU : addrU = spAux + ((sloc 7 - 1) <<< (2 &&& 31)) := by simp [effectiveAddr] at hEffU; exact hEffU.2.symm
                subst haddrU
                let uNode := smem.read32 (spAux + ((sloc 7 - 1) <<< (2 &&& 31)))
                have huRead : uNode = stES.mem.read32 (spAux + (UInt32.ofNat (sloc 7 - 1).toNat <<< (2 &&& 31))) := by
                  dsimp only [uNode]; rw [UInt32.ofNat_toNat]; exact (read32_eq_of_memAgreeOn hwsU hA1Lo (by omega) (by omega)).symm
                obtain ⟨huV0, huD0⟩ := hAuxES (sloc 7 - 1).toNat (by omega)
                have huV1 : A1.lvlValid uNode := by rw [huRead]; exact (hMono1.2 _ huV0).1
                have huD1 : A1.denoteLevel uNode = us[(sloc 7 - 1).toNat]'(by omega) := by rw [huRead]; exact (hMono1.2 _ huV0).2.trans huD0
                apply pwpn_localSet; apply pwpn_localGet; apply pwpn_i32Const
                obtain ⟨sp1, bd1, hE1, hD1, hP1, hR1, hPwp1⟩ := O.lvlSucc_pwp A1 hInv1 0 A1.lvl_zero_valid
                refine pwpn_call_raw hE1 hD1 (by rw [hP1]; rfl) ?_
                simp only [List.nil_append]
                refine (hPwp1.to_pwpn fuelN).weaken ?_
                intro c1 st1 h1 hok1 res1 htr1
                rw [hR1] at htr1; obtain ⟨lOne, rfl⟩ := takeResults_one_eq htr1
                obtain ⟨_, hws1, hg61, hg101, hg411, A2, hExt2, hInv2, hlOneV, hlOneD⟩ := h1 hok1 lOne htr1
                simp only [List.cons_append, List.nil_append]
                have huV2 : A2.lvlValid uNode := (hExt2.2 _ huV1).1
                have huD2 : A2.denoteLevel uNode = us[(sloc 7 - 1).toNat]'(by omega) := (hExt2.2 _ huV1).2.trans huD1
                obtain ⟨spEq, bEq, hEEq, hDEq, hPEq, hREq, hEqv⟩ := O.lvlEquiv_pwp A2 hInv2 uNode lOne huV2 hlOneV
                refine pwpn_call_raw hEEq hDEq (by rw [hPEq]; rfl) ?_
                simp only [setAt, beq_self_eq_true, ↓reduceIte, List.nil_append]
                refine (hEqv.to_pwpn fuelN).weaken ?_
                intro cEq stEq hEq hokEq resEq htrEq
                rw [hREq] at htrEq; obtain ⟨rEq, rfl⟩ := takeResults_one_eq htrEq
                obtain ⟨_, hwsEq, hg6Eq, hg10Eq, hg41Eq, AEq, hMonoEq, hInvEq, hEqSound⟩ := hEq hokEq rEq htrEq
                simp only [List.cons_append, List.nil_append]
                have hg101' : st1.globals 10 = gD 10 := hg101.trans hg10U
                have hws1Eq : memAgreeOn stES.mem stEq.mem 0x3B000000 (gD 10).toNat :=
                  memAgreeOn_trans hwsU (memAgreeOn_trans (by rw [← hg10U]; exact hws1) (by rw [← hg101']; exact hwsEq))
                have hDropStep : us.drop (sloc 7 - 1).toNat = us[(sloc 7 - 1).toNat]'(by omega) :: us.drop (sloc 7).toNat := by
                  have h1 := List.drop_eq_getElem_cons (l := us) (i := (sloc 7 - 1).toNat) (by omega)
                  rw [show (sloc 7 - 1).toNat + 1 = (sloc 7).toNat by omega] at h1; exact h1
                have hvV2 : A2.lvlValid (sloc 11) := (hExt2.2 _ hv1V).1
                have hvVEq : AEq.lvlValid (sloc 11) := (hMonoEq.2 _ hvV2).1
                have hvDEq : AEq.denoteLevel (sloc 11) = A1.denoteLevel (sloc 11) := ((hMonoEq.2 _ hvV2).2).trans (hExt2.2 _ hv1V).2
                apply pwpn_i32Eqz; apply pwpn_ifElse
                · intro _
                  apply pwpn_localGet; apply pwpn_localGet
                  simp only [setAt, show (10 == 7) = false by decide, show (11 == 10) = false by decide,
                    show (11 == 7) = false by decide, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
                  have huVEq : AEq.lvlValid uNode := (hMonoEq.2 _ huV2).1
                  obtain ⟨spIm, bIm, hEIm, hDIm, hPIm, hRIm, hIm⟩ := O.lvlImax_pwp AEq hInvEq uNode (sloc 11) huVEq hvVEq
                  refine pwpn_call_raw hEIm hDIm (by rw [hPIm]; rfl) ?_
                  refine (hIm.to_pwpn fuelN).weaken ?_
                  intro cIm stIm hImP hokIm resIm htrIm
                  rw [hRIm] at htrIm; obtain ⟨vNew, rfl⟩ := takeResults_one_eq htrIm
                  obtain ⟨_, hwsIm, hg6Im, hg10Im, hg41Im, AIm, hMonoIm, hInvIm, hvNewV, hvNewD⟩ := hImP hokIm vNew htrIm
                  simp only [List.cons_append, List.nil_append]
                  apply pwpn_localSet; apply pwpn_nil; apply pwpn_br
                  have hg10Eq' : stEq.globals 10 = gD 10 := hg10Eq.trans hg101'
                  refine ⟨rfl, hg6Im.trans (hg6Eq.trans (hg61.trans hg6U)), hg10Im.trans hg10Eq',
                    hg41Im.trans (hg41Eq.trans (hg411.trans hg41U)),
                    memAgreeOn_trans hws1Eq (by rw [← hg10Eq']; exact hwsIm),
                    fun k hk7 hk10 hk11 hk13 => by simp [setAt, hk7, hk10, hk11, hlocK k hk7 hk10 hk11 hk13],
                    by simp [setAt]; omega,
                    AIm, ArenaMono.trans hMono1 (ArenaMono.trans hExt2 (ArenaMono.trans hMonoEq hMonoIm)), hInvIm,
                    by simp [setAt]; exact hvNewV, ?_⟩
                  dsimp only; simp only [setAt, show (7 == 11) = false by decide, show (7 == 10) = false by decide,
                    Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
                  rw [hvNewD, (hMonoEq.2 _ huV2).2, huD2, hvDEq, hDropStep, List.foldr_cons]
                  exact level_fold_imax_step hv1Eqv (Or.inr rfl)
                · intro hrEqNz
                  have hrEqNe : rEq ≠ 0 := by simp only [Wasm.boolToU32] at hrEqNz; intro h; subst h; simp at hrEqNz
                  have huIsOne : (us[(sloc 7 - 1).toNat]'(by omega)).isEquiv (.succ .zero) := by
                    have h := hEqSound hrEqNe; rw [huD2, hlOneD, A1.lvl_zero_eq] at h; exact h
                  apply pwpn_nil; apply pwpn_br
                  refine ⟨rfl, hg6Eq.trans (hg61.trans hg6U), hg10Eq.trans hg101', hg41Eq.trans (hg411.trans hg41U),
                    hws1Eq,
                    fun k hk7 hk10 hk11 hk13 => by simp [setAt, hk7, hk10, hk11, hlocK k hk7 hk10 hk11 hk13],
                    by simp [setAt]; omega,
                    AEq, ArenaMono.trans hMono1 (ArenaMono.trans hExt2 hMonoEq), hInvEq,
                    by simp [setAt]; exact hvVEq, ?_⟩
                  dsimp only; simp only [setAt, show (11 == 10) = false by decide, show (11 == 7) = false by decide,
                    show (7 == 10) = false by decide, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
                  rw [hvDEq, hDropStep, List.foldr_cons]
                  intro val; simp only [VLevel.eval]; rw [huIsOne val, hv1Eqv val]
                  simp only [VLevel.eval]; cases ((A1.denoteLevel (sloc 11)).eval val) <;> simp
        · -- Lam branch
          intro hNotF
          have hF0 : isForall = 0 := by simp [setAt, hl1D] at hNotF; exact hNotF
          have hF0b : (isForall != 0) = false := by simp [hF0]
          have hbsLen' : bs.length = n.toNat := hbsLen
          have hAuxLam : ∀ (j : Nat) (hj : j < n.toNat),
              let bId := stR.mem.read32 (spAux + (UInt32.ofNat j <<< (2 &&& 31)))
              AR.exprValid bId ∧
              ∃ bd, AR.denoteExpr bId = .lam (bs[j]'(by omega)).1 (bs[j]'(by omega)).2.1 bd (bs[j]'(by omega)).2.2 := by
            intro j hj
            have ⟨hEqJ, hLoJ, _⟩ := wsB_slot_addr (base := spAux) (idx := UInt32.ofNat j) (by omega) (by rw [ofNat_toNat_lt (by omega)]; omega)
            rw [ofNat_toNat_lt (by omega)] at hEqJ
            rw [(read32_eq_of_memAgreeOn hwsDR hLoJ (by omega) (by omega)).symm]
            obtain ⟨hbV, bd, hbD⟩ := hLamD hF0 j hj
            exact ⟨(hExtDR.1 _ hbV).1, bd, (hExtDR.1 _ hbV).2.trans hbD⟩
          -- `r2_abstract_range(bodyTy, g 6, n)` + up-lam loop (`$up_l`)
          apply pwpn_localGet; apply pwpn_localGet; apply pwpn_localGet
          simp only [setAt, show (4 == 13) = false by decide, show (4 == 5) = false by decide,
            show (6 == 13) = false by decide, show (6 == 5) = false by decide,
            Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, hl4D, hl6D]
          refine pwpn_call_raw O.hEnv136 decode_spec_136 rfl ?_
          have hAbsTr := r2_abstract_range_triple env envV lctx spAux n.toNat
            (O.substCtor lctx stR.mem stR.globals spAux n.toNat)
            O.hEnv80 O.hEnv135 (Or.inr (by omega)) AR bodyTy (g 6) n (by omega) (by rw [hAReD]; omega)
            (O.substCtor_init AR spAux n.toNat hInvR) (O.freshEpoch AR hInvR) (by rw [hAReV]; exact hbodyTyV) _ rfl
          refine ((PWP.of_wp hAbsTr).to_pwpn fuelN).weaken ?_
          intro cAb stAb ⟨_, rAb, hstkAb, AAb, hCAb, hExtAb, _, hrAbV, hrAbD⟩ _ resAb htrAb
          obtain ⟨rAb', rfl⟩ := takeResults_one_eq htrAb
          change takeResults 1 stAb.stack = some [rAb'] at htrAb; rw [hstkAb] at htrAb; simp [takeResults] at htrAb; subst htrAb
          obtain ⟨hInvAb, hwsAb, hg6Ab, hg10Ab, hg41Ab⟩ := O.substCtor_out AAb spAux n.toNat hCAb
          have hMonoRAb := ArenaMono.of_arenaExt hExtAb
          simp only [List.cons_append, List.nil_append]
          apply pwpn_localSet; apply pwpn_localGet; apply pwpn_localSet
          let ULInv : StatePred := fun s =>
            s.stack = [] ∧ s.globals 6 = g 6 ∧ s.globals 10 = gD 10 ∧ s.globals 41 = 0 ∧
            memAgreeOn stAb.mem s.mem 0x3B000000 (gD 10).toNat ∧
            (∀ k, k ≠ 7 → k ≠ 13 → k ≠ 14 → s.locals k = (setAt (setAt locD 5 bodyInst) 13 rAb) k) ∧
            (s.locals 7).toNat ≤ n.toNat ∧
            ∃ A1 : ArenaValid s.mem s.globals envV lctx,
              ArenaMono AAb A1 ∧ O.inv A1 ∧ A1.exprValid (s.locals 13) ∧
              A1.denoteExpr (s.locals 13) =
                wrapForall (bs.drop (s.locals 7).toNat)
                  (abstractRange (g 6).toNat n.toNat (AInf.denoteExpr bodyTy))
          apply pwpn_block
          refine pwpn_loop ULInv ?_ ?_
          · refine ⟨rfl, hg6Ab.trans hg6R, hg10Ab.trans hg10R, hg41Ab.trans hg41R, memAgreeOn_refl _ _ _,
              fun k hk7 hk13 _ => by simp only [setAt, beq_false_of_ne hk7, beq_false_of_ne hk13, Bool.false_eq_true, ↓reduceIte],
              by dsimp only; simp only [setAt, show (6 == 13) = false by decide, show (6 == 5) = false by decide,
                Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, hl6D]; exact Nat.le_refl _,
              AAb, ArenaMono.refl AAb, hInvAb,
              by dsimp only; simp only [setAt, show (13 == 7) = false by decide, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]; exact hrAbV, ?_⟩
            dsimp only; simp only [setAt, show (6 == 13) = false by decide, show (6 == 5) = false by decide,
              show (13 == 7) = false by decide, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, hl6D]
            rw [hrAbD, hAReD, List.drop_eq_nil_of_le (by rw [hbsLen]; exact Nat.le_refl _), wrapForall]
          · intro s ⟨hstk, hg6U, hg10U, hg41U, hwsU, hlocK, hiLe, A1, hMono1, hInv1, hresV1, hresD1⟩
            rcases s with ⟨sloc, sglob, smem, sstk⟩
            dsimp only at hstk hg6U hg10U hg41U hwsU hlocK hiLe hresV1 hresD1; subst hstk
            have hl3U : sloc 3 = spAux := by rw [hlocK 3 (by decide) (by decide) (by decide)]; simp [setAt, hl3D]
            have hl2U : sloc 2 = spBase := by rw [hlocK 2 (by decide) (by decide) (by decide)]; simp [setAt, hl2D]
            apply pwpn_localGet; apply pwpn_i32Eqz; apply pwpn_brIf
            · intro hiZ
              have hi0 : (sloc 7).toNat = 0 := by
                simp only [Wasm.boolToU32] at hiZ; by_cases h : sloc 7 = 0
                · rw [h]; rfl
                · simp [h] at hiZ
              rw [hi0, List.drop_zero] at hresD1
              apply pwpn_nil; apply pwpn_localGet; apply pwpn_globalSet; apply pwpn_localGet; apply pwpn_ret
              intro _ ty htr _; simp only [takeResults, Option.some.injEq, List.cons.injEq, and_true] at htr; subst htr
              let gFinal := setAt sglob 10 spBase
              have hgFinal : ∀ k, k ≠ 10 → gFinal k = sglob k := fun k hk => by simp [gFinal, setAt, hk]
              let AFinal := Proofs.InferAppBinder.ArenaValid.of_workStackB_mod A1 rfl hgFinal (fun _ _ => rfl)
              have hInvFinal : O.inv AFinal := O.inv_wsB A1 rfl hgFinal (by simp [gFinal, setAt, hFloorEq, spBase]) (fun _ _ => rfl) hInv1
              have hExt0F : ArenaMono A AFinal :=
                ArenaMono.trans hExt0R (ArenaMono.trans hMonoRAb (ArenaMono.trans hMono1 ⟨fun _ h => ⟨h, rfl⟩, fun _ h => ⟨h, rfl⟩⟩))
              dsimp only; rw [hl2U]
              refine ⟨by simp [setAt, hg6U], by simp [setAt]; rfl, by simp [setAt, hg41U],
                AFinal, hExt0F, hInvFinal, hresV1, ?_⟩
              rw [hWrap]; simp only [hF0b, Bool.false_eq_true, ↓reduceIte]
              change HasType envV lctx (wrapLam bs (A.denoteExpr (locC 5))) (A1.denoteExpr (sloc 13))
              rw [hresD1]
              exact HasType.lam_spine_sound n.toNat (g 6).toNat bs lctx (A.denoteExpr (locC 5))
                (AInf.denoteExpr bodyTy) hbsLen (by omega) hbodyTyLbr
                (fun k hk => by
                  have hF := hFreshFVar (UInt32.ofNat ((g 6).toNat + 1 + k)) (by rw [ofNat_toNat_lt (by omega)]; omega)
                  rw [hWrap] at hF; simpa [hF0b] using hF)
                hDomsD hBodyHasTy
            · intro hiNz
              have hiPos : 0 < (sloc 7).toNat := by
                simp only [Wasm.boolToU32] at hiNz
                have : sloc 7 ≠ 0 := by intro h; rw [h] at hiNz; simp at hiNz
                exact Nat.pos_of_ne_zero (fun h => this (UInt32.toNat_inj.mp h))
              apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Sub; apply pwpn_localSet
              have hSubNat : (sloc 7 - 1).toNat = (sloc 7).toNat - 1 := u32_sub1_toNat hiPos
              have ⟨hA1Eq, hA1Lo, _⟩ := wsB_slot_addr (base := spAux) (idx := sloc 7 - 1) (by omega) (by omega)
              apply pwpn_localGet; apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Shl; apply pwpn_i32Add
              simp only [setAt, show (3 == 7) = false by decide, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, hl3U]
              apply pwpn_i32Load; intro addrL hEffL _
              have haddrL : addrL = spAux + ((sloc 7 - 1) <<< (2 &&& 31)) := by simp [effectiveAddr] at hEffL; exact hEffL.2.symm
              subst haddrL
              let bNode := smem.read32 (spAux + ((sloc 7 - 1) <<< (2 &&& 31)))
              have hwsRAb1 : memAgreeOn stR.mem smem 0x3B000000 (gD 10).toNat :=
                memAgreeOn_trans (by rw [← hg10R]; exact hwsAb) hwsU
              have hbRead : bNode = stR.mem.read32 (spAux + (UInt32.ofNat (sloc 7 - 1).toNat <<< (2 &&& 31))) := by
                dsimp only [bNode]; rw [UInt32.ofNat_toNat]; exact (read32_eq_of_memAgreeOn hwsRAb1 hA1Lo (by omega) (by omega)).symm
              obtain ⟨hbV0, bd0, hbD0⟩ := hAuxLam (sloc 7 - 1).toNat (by omega)
              have hMonoR1 : ArenaMono AR A1 := ArenaMono.trans hMonoRAb hMono1
              have hbV1 : A1.exprValid bNode := by rw [hbRead]; exact (hMonoR1.1 _ hbV0).1
              have hbD1 : A1.denoteExpr bNode = .lam (bs[(sloc 7 - 1).toNat]'(by omega)).1 (bs[(sloc 7 - 1).toNat]'(by omega)).2.1 bd0 (bs[(sloc 7 - 1).toNat]'(by omega)).2.2 := by
                rw [hbRead]; exact (hMonoR1.1 _ hbV0).2.trans hbD0
              have hnsB := A1.expr_node_spec bNode hbV1; rw [hbD1] at hnsB
              obtain ⟨_, hnmB, hdomBV, hdomBD, _, _, hbiB⟩ := hnsB
              apply pwpn_localSet; apply pwpn_localGet
              simp only [setAt, beq_self_eq_true, ↓reduceIte]
              refine pwpn_call_raw O.hEnv207 decode_spec_207 rfl ?_
              refine (exprField_pwp A1 hbV1 4 (by decide) ?_).to_pwpn fuelN
              intro _ resNm htrNm; simp only [spec_207, takeResults, Option.some.injEq] at htrNm; rw [← htrNm]
              simp only [List.cons_append, List.nil_append]
              apply pwpn_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
              refine pwpn_call_raw O.hEnv208 decode_spec_208 rfl ?_
              refine (exprField_pwp A1 hbV1 8 (by decide) ?_).to_pwpn fuelN
              intro _ resDm htrDm; simp only [spec_208, takeResults, Option.some.injEq] at htrDm; rw [← htrDm]
              simp only [List.cons_append, List.nil_append]
              apply pwpn_localGet; apply pwpn_localGet
              simp only [setAt, show (13 == 14) = false by decide, show (13 == 7) = false by decide,
                Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
              refine pwpn_call_raw O.hEnv210 decode_spec_210 rfl ?_
              refine (exprField_pwp A1 hbV1 16 (by decide) ?_).to_pwpn fuelN
              intro _ resBi htrBi; simp only [spec_210, takeResults, Option.some.injEq] at htrBi; rw [← htrBi]
              simp only [List.cons_append, List.nil_append]
              obtain ⟨spFo, bFo, hEFo, hDFo, hPFo, hRFo, hFo⟩ := O.mkForall_pwp A1 hInv1
                (smem.read32 (exprAddr bNode + 4)) (smem.read32 (exprAddr bNode + 8)) (sloc 13)
                (smem.read32 (exprAddr bNode + 16)) hdomBV hresV1
              refine pwpn_call_raw hEFo hDFo (by rw [hPFo]; rfl) ?_
              refine (hFo.to_pwpn fuelN).weaken ?_
              intro cFo stFo hFoP hokFo resFo htrFo
              rw [hRFo] at htrFo; obtain ⟨rNew, rfl⟩ := takeResults_one_eq htrFo
              obtain ⟨_, hwsFo, hg6Fo, hg10Fo, hg41Fo, AFo, hMonoFo, hInvFo, hrNewV, hrNewD⟩ := hFoP hokFo rNew htrFo
              simp only [List.cons_append, List.nil_append]
              apply pwpn_localSet; apply pwpn_br
              have hDropStep : bs.drop (sloc 7 - 1).toNat = bs[(sloc 7 - 1).toNat]'(by omega) :: bs.drop (sloc 7).toNat := by
                have h1 := List.drop_eq_getElem_cons (l := bs) (i := (sloc 7 - 1).toNat) (by omega)
                rw [show (sloc 7 - 1).toNat + 1 = (sloc 7).toNat by omega] at h1; exact h1
              refine ⟨rfl, hg6Fo.trans hg6U, hg10Fo.trans hg10U, hg41Fo.trans hg41U,
                memAgreeOn_trans hwsU (by rw [← hg10U]; exact hwsFo),
                fun k hk7 hk13 hk14 => by simp [setAt, hk7, hk13, hk14, hlocK k hk7 hk13 hk14],
                by simp [setAt]; omega,
                AFo, ArenaMono.trans hMono1 hMonoFo, hInvFo,
                by simp [setAt]; exact hrNewV, ?_⟩
              dsimp only; simp only [setAt, show (7 == 13) = false by decide, show (7 == 14) = false by decide,
                Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
              rw [hrNewD, hnmB, hdomBD, hbiB, hresD1, hDropStep]; rfl

end Proofs.InferAppBinder
