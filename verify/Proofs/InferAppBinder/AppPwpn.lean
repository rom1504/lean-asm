import Proofs.InferAppBinder.AppArgCheckPwpn

/-!
  `Proofs.InferAppBinder.AppPwpn` — Flagship Fuel-Indexed `PWPn` Soundness Proof for
  `$chk_infer_app` (func 234, `spec_234`, `decode_spec_234`, 847 bytes) with realistic
  below-SP Work Stack B preservation `memAgreeOn m0 st.mem 0x3B000000 (g0 10).toNat`.
-/

namespace Proofs.InferAppBinder

open Wasm Wasm.Hoare Wasm.VCG Spec Generated.All Generated.Vertical
open Proofs.VerticalCore Proofs.SubstRec

/-- Real-bytecode `PWPn` for the inner `$arg_loop` of `$chk_infer_app` (func 234). -/
theorem chk_infer_app_arg_loop_pwpn {env : ModuleEnv} {envV : VEnv} {lctx : VLctx} {fuelN : Nat}
    (O : AppOpsN env envV lctx fuelN) {m0 g0} (A0 : ArenaValid m0 g0 envV lctx)
    {origRoot spBase : UInt32} {s0 : ByteState} {Q : CtrlPred}
    (hFloorEq : O.spFloor = spBase)
    (hBaseLo : 0x3B000000 ≤ spBase.toNat)
    (hOrigV : A0.exprValid origRoot)
    (hOrigSz : sizeOf (A0.denoteExpr origRoot) < 2 ^ 28)
    (hG6Bnd : (g0 6).toNat + sizeOf (A0.denoteExpr origRoot) < 2 ^ 32)
    (hInit : AppArgInvN O A0 origRoot spBase s0)
    (hOuter : ∀ st, AppOuterInvN O A0 origRoot spBase st → Q (.br 0) st)
    (hRetOk : ∀ st ty, takeResults 1 st.stack = some [ty] →
      (ty ≠ 0 → st.globals 10 = spBase ∧ st.globals 6 = g0 6 ∧ st.globals 41 = 0 ∧
        memAgreeOn m0 st.mem 0x3B000000 spBase.toNat ∧
        ∃ A1 : ArenaValid st.mem st.globals envV lctx,
          ArenaMono A0 A1 ∧ O.inv A1 ∧ A1.exprValid ty ∧
          HasType envV lctx (A0.denoteExpr origRoot) (A1.denoteExpr ty)) →
      Q .ret st) :
    PWPn env (fuelN + 1) [.loop .empty chkInferAppArgLoopBody] s0 Q := by
  let AInv := AppArgInvN O A0 origRoot spBase
  refine pwpn_loop AInv hInit ?_
  intro s hI
  cases s with | mk locals globals mem stack =>
  dsimp only [AInv, AppArgInvN] at hI
  rcases hI with ⟨hSt, hL1, hG6, hG41, hAgBase, A, hMono, hInv, hSpLo, hSpHi, hG10,
    hji, hiLe, hRtV, hRtSz, hRtFresh, hfV, hfSz, frames, head, args, hFr, hFrFresh, hRtD, hArgs, hArgsCl, hTy⟩
  subst hSt
  have hBaseLeSp : spBase.toNat ≤ (locals 2).toNat := hFr.spBase_le
  have hG10Nat : (globals 10).toNat = (locals 2).toNat + (locals 4).toNat * 4 := by
    rw [hG10]; exact wsB_shl2_toNat hSpHi
  unfold chkInferAppArgLoopBody
  apply pwpn_localGet; apply pwpn_localGet; apply pwpn_i32GeU
  apply pwpn_ifElse
  · intro hGe
    have hiEq : (locals 5).toNat = (locals 4).toNat := by
      simp only [boolToU32] at hGe
      by_cases h : locals 5 ≥ locals 4
      · have := UInt32.le_iff_toNat_le.mp h; omega
      · simp [h] at hGe
    exact app_arg_done_pwpn O A0 hFloorEq hL1 hBaseLo hOrigV hG6 hG41 hAgBase hSpLo hSpHi hG10 hji hiEq
      hMono hInv hFr hFrFresh hRtV hRtD hArgs hfV hfSz hTy (fun st h => h) hRetOk
  · intro hLt
    have hiLt : (locals 5).toNat < (locals 4).toNat := by
      simp only [boolToU32] at hLt
      by_cases h : locals 5 ≥ locals 4
      · simp [h] at hLt
      · have : ¬ ((locals 4).toNat ≤ (locals 5).toNat) := fun h' => h (UInt32.le_iff_toNat_le.mpr h')
        omega
    apply pwpn_nil
    apply pwpn_localGet
    refine pwpn_call_exprField A O.hEnv206 decode_spec_206 rfl rfl hfV (by decide) ?_
    apply pwpn_i32Const; apply pwpn_i32Ne
    apply pwpn_ifElse
    · intro _
      have hCallWhnf : ∀ (mW : ByteMem) (gW : Nat → UInt32) (AW : ArenaValid mW gW envV lctx)
          (locW : Nat → UInt32) {Q' : CtrlPred},
          locW 0 = locals 0 → locW 1 = spBase → locW 2 = locals 2 → locW 4 = locals 4 →
          locW 5 = locals 5 → locW 6 = locals 5 →
          gW 6 = g0 6 → gW 10 = locals 2 + (locals 4 <<< ((2 : UInt32) &&& 31)) → gW 41 = 0 →
          memAgreeOn m0 mW 0x3B000000 spBase.toNat →
          ArenaMono A0 AW → O.inv AW →
          FramesValid AW origRoot spBase frames (locals 2) (locals 0) →
          AW.exprValid (locals 0) → sizeOf (AW.denoteExpr (locals 0)) ≤ sizeOf (A0.denoteExpr origRoot) →
          (∀ id : VName, (g0 6).toNat < id.toNat → (AW.denoteExpr (locals 0)).occursFVar id = false) →
          AW.denoteExpr (locals 0) = mkAppSpine head args →
          ArgsValid AW (locals 2) (locals 4).toNat args →
          AW.exprValid (locW 10) →
          HasType envV lctx (mkAppSpine head (args.take (locals 5).toNat)) (AW.denoteExpr (locW 10)) →
          (∀ s', PWPn env (fuelN + 1)
            [.globalGet 41,
             .ifElse .empty [.localGet 10, .call FuncId.chk_expr_c, .localSet 10, .localGet 5, .i32Const 1, .i32Add, .localSet 5, .br 1] [],
             .localGet 10, .call FuncId.chk_expr_b, .localSet 11,
             .localGet 2, .localGet 5, .i32Const 2, .i32Shl, .i32Add, .i32Load 2 0, .localSet 12,
             .localGet 12, .call FuncId.chk_expr_tag, .i32Const 4, .i32Eq,
             .ifElse .empty
               [.localGet 12, .call FuncId.chk_infer_cache_lookup, .localSet 13,
                .localGet 13, .i32Eqz,
                .ifElse .empty
                  [.globalGet 10, .localSet 17,
                   .localGet 17, .i32Const 28, .i32Add, .i32Const 1006632944, .i32GtU,
                   .ifElse .empty [.localGet 1, .globalSet 10, .i32Const 13, .localGet 12, .i32Const 0, .call FuncId.set_error, .i32Const 0, .ret] [],
                   .localGet 17, .localGet 0, .i32Store 2 0, .localGet 17, .localGet 2, .i32Store 2 4,
                   .localGet 17, .localGet 4, .i32Store 2 8, .localGet 17, .localGet 5, .i32Store 2 12,
                   .localGet 17, .localGet 6, .i32Store 2 16, .localGet 17, .localGet 10, .i32Store 2 20,
                   .localGet 17, .localGet 11, .i32Store 2 24, .localGet 17, .i32Const 28, .i32Add, .globalSet 10,
                   .localGet 12, .localSet 0, .br 3] []]
               [.localGet 12, .call FuncId.chk_expr_tag, .i32Const 5, .i32Eq,
                .localGet 11, .call FuncId.chk_expr_tag, .i32Const 6, .i32Eq, .i32And,
                .ifElse .empty
                  [.localGet 12, .call FuncId.chk_infer_cache_lookup, .localSet 13,
                   .localGet 13, .i32Eqz,
                   .ifElse .empty
                     [.localGet 5, .localGet 6, .i32GtU,
                      .localGet 11, .call FuncId.chk_expr_loose_bvar, .i32Const 0, .i32GtU, .i32And,
                      .ifElse .empty [.localGet 11, .localGet 2, .localGet 6, .i32Const 2, .i32Shl, .i32Add, .localGet 5, .localGet 6, .i32Sub, .i32Const 0, .call FuncId.r2_inst_rev_closed, .localSet 11] [],
                      .localGet 12, .localGet 11, .call FuncId.chk_check_type, .i32Eqz,
                      .ifElse .empty [.localGet 1, .globalSet 10, .i32Const 0, .ret] [],
                      .globalGet 11, .localSet 15, .localGet 10, .call FuncId.chk_expr_c, .localSet 10,
                      .localGet 5, .i32Const 1, .i32Add, .localSet 5, .br 3] []]
                  [.localGet 12, .call FuncId.infer_type, .localSet 13,
                   .localGet 13, .i32Eqz, .ifElse .empty [.localGet 1, .globalSet 10, .i32Const 0, .ret] [],
                   .globalGet 11, .localSet 15]],
             .localGet 13, .localGet 11, .localGet 2, .localGet 5, .localGet 6,
             .call FuncId.chk_app_check_dom, .i32Eqz,
             .ifElse .empty [.localGet 1, .globalSet 10, .i32Const 0, .ret] [],
             .localGet 10, .call FuncId.chk_expr_c, .localSet 10,
             .localGet 5, .i32Const 1, .i32Add, .localSet 5, .br 0] s'
            (fun c1 s1 => match c1 with
              | .normal => PWPn env (fuelN + 1) [] s1 Q | .br 0 => AInv s1
              | .br (d + 1) => Q (.br d) s1 | .ret => Q .ret s1) →
            Q' .normal s') →
          (∀ st, takeResults 1 st.stack = some [0] → Q' .ret st) →
          PWPn env (fuelN + 1)
            [.localGet 10, .call FuncId.whnf, .localSet 10,
             .localGet 10, .call FuncId.chk_expr_tag, .i32Const 6, .i32Ne,
             .ifElse .empty
               [.localGet 1, .globalSet 10,
                .i32Const 4, .localGet 0, .localGet 10, .call FuncId.set_error,
                .i32Const 0, .ret] []]
            ⟨locW, gW, mW, []⟩ Q' := by
        intro mW gW AW locW Q' hw0 hw1 hw2 hw4 hw5 hw6 hg6W hg10W hg41W hAgW
          hMW hIW hFrW hRtVW hRtSzW hRtFreshW hRtDW hArgsW hfVW hTyW hNormW hRet0W
        have hg10WNat : (gW 10).toNat = (locals 2).toNat + (locals 4).toNat * 4 := by
          rw [hg10W]; exact wsB_shl2_toNat hSpHi
        apply pwpn_localGet
        obtain ⟨spW, bW, hspW, hbW, hpW, hrW, hPwpW⟩ := O.whnf_pwpn AW hIW (locW 10) hfVW
        refine pwpn_call_raw (stack := [locW 10]) (args := [locW 10]) (callerStack := []) hspW hbW (by rw [hpW]; rfl) ?_
        refine hPwpW.weaken (fun cW stW hW hccW resW hresW => ?_)
        obtain ⟨w, rfl⟩ := takeResults_one_eq (by simpa [hrW] using hresW)
        obtain ⟨_, hWsBW, hG6W, hG10W, hG41W, AW2, hMW2, hIW2, hwV, hwSz, hwDeq⟩ :=
          hW hccW w (by simpa [hrW] using hresW)
        apply pwpn_localSet; apply pwpn_localGet
        simp only [setAt, beq_self_eq_true, ↓reduceIte]
        refine pwpn_call_exprField AW2 O.hEnv206 decode_spec_206 rfl rfl hwV (by decide) ?_
        apply pwpn_i32Const; apply pwpn_i32Ne
        apply pwpn_ifElse
        · intro _
          apply pwpn_localGet; apply pwpn_globalSet
          apply pwpn_i32Const; apply pwpn_localGet; apply pwpn_localGet
          obtain ⟨spE, bE, hspE, hbE, hpE, hrE, hPwpE⟩ :=
            O.setError_pwp stW.mem (setAt stW.globals 10 (setAt locW 10 w 1)) 4
              (setAt locW 10 w 0) (setAt locW 10 w 10)
          refine pwpn_call_raw (stack := [setAt locW 10 w 10, setAt locW 10 w 0, 4])
            (args := [4, setAt locW 10 w 0, setAt locW 10 w 10]) (callerStack := [])
            hspE hbE (by rw [hpE]; rfl) ?_
          refine (hPwpE.to_pwpn fuelN).weaken (fun cE stE hE hccE resE hresE => ?_)
          have _ := hE hccE; simp only [hrE, takeResults] at hresE; cases hresE
          apply pwpn_i32Const; apply pwpn_ret
          exact hRet0W _ (by simp [takeResults])
        · intro hTag6Eq
          have hTag6 : stW.mem.read32 (exprAddr w) = 6 := by
            rw [show exprAddr w + 0 = exprAddr w by simp] at hTag6Eq
            simp only [boolToU32] at hTag6Eq
            by_cases h : (stW.mem.read32 (exprAddr w) != 6) = true
            · simp [h] at hTag6Eq
            · exact beq_iff_eq.mp (by simpa using h)
          have hSpecW := AW2.expr_node_spec w hwV
          have hForallEx : ∃ nm domExpr body bi, AW2.denoteExpr w = .forallE nm domExpr body bi := by
            cases hd : AW2.denoteExpr w with
            | forallE nm d b bi => exact ⟨nm, d, b, bi, rfl⟩
            | bvar _ | fvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _
            | letE _ _ _ _ | litNat _ _ _ | litStr _ | proj _ _ _ | mdata _ =>
              simp only [hd] at hSpecW; rcases hSpecW with ⟨ht, _⟩; rw [hTag6] at ht; cases ht
          rcases hForallEx with ⟨nm, domExpr, body, bi, hwForall⟩
          have ⟨uW, hWSort⟩ := O.whnf_type_sort hTyW hwDeq
          have hTyW2 := HasType.app_spine_whnf hTyW hwDeq hWSort
          apply pwpn_nil; apply pwpn_nil
          apply hNormW
          exact app_arg_after_forall_pwpn O A0 hFloorEq hBaseLo hOrigSz hG6Bnd (by simp [setAt, hw1])
            (by simp [setAt, hw2]; exact hSpLo) (by simp [setAt, hw2, hw4]; exact hSpHi)
            (by simp [setAt, hw5, hw6]) (by simp [setAt, hw4, hw5]; exact hiLt)
            (hG6W.trans hg6W) (by simp [setAt, hw2, hw4, hG10W, hg10W]) (hG41W.trans hg41W)
            (memAgreeOn_trans hAgW (fun x hx1 hx2 => hWsBW x hx1 (by omega)))
            (ArenaMono.trans hMW hMW2) hIW2
            (by simp [setAt, hw0, hw2]; exact hFrW.of_mono_below hMW2 hWsBW hBaseLo (by omega)) hFrFresh
            (by simp [setAt, hw0]; exact (hMW2.1 _ hRtVW).1)
            (by simp [setAt, hw0, (hMW2.1 _ hRtVW).2]; exact hRtSzW)
            (by simp [setAt, hw0, (hMW2.1 _ hRtVW).2]; exact hRtFreshW)
            (by simp [setAt, hw0, (hMW2.1 _ hRtVW).2]; exact hRtDW)
            (by simp [setAt, hw2, hw4]; exact ArgsValid.of_mono_below hMW2 hWsBW hSpLo (by omega) (by omega) hArgsW) hArgsCl
            (by simp [setAt]; exact hwV) (by simp [setAt]; exact hwSz)
            (by simp [setAt]; exact hwForall)
            (by simp only [setAt, show (5 == 10) = false by decide, show (6 == 10) = false by decide,
                  Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, hw5, hw6, Nat.sub_self, List.take_zero]
                exact hTyW2)
            hOuter (fun st hr => hRetOk st 0 hr (fun h => absurd rfl h))
      apply pwpn_localGet; apply pwpn_localGet; apply pwpn_i32GtU
      apply pwpn_ifElse
      · intro _
        apply pwpn_localGet; apply pwpn_localGet; apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Shl; apply pwpn_i32Add
        apply pwpn_localGet; apply pwpn_localGet; apply pwpn_i32Sub; apply pwpn_i32Const
        refine pwpn_call_inst_rev_closed O A hInv hfV hfSz hSpLo hSpHi hji (by omega) hArgs ?_
        intro m1 g1 A1 res hM1 hI1 hWsB1 hG6_1 hG10_1 hG41_1 hresV hresD
        apply pwpn_localSet; apply pwpn_localGet; apply pwpn_localSet; apply pwpn_nil
        exact hCallWhnf m1 g1 A1 (setAt (setAt locals 10 res) 6 (setAt locals 10 res 5))
          (by simp [setAt]) (by simp [setAt, hL1]) (by simp [setAt])
          (by simp [setAt]) (by simp [setAt]) (by simp [setAt])
          (hG6_1.trans hG6) (hG10_1.trans hG10) (hG41_1.trans hG41)
          (memAgreeOn_trans hAgBase (fun x hx1 hx2 => hWsB1 x hx1 (by omega)))
          (ArenaMono.trans hMono hM1) hI1
          (hFr.of_mono_below hM1 hWsB1 hBaseLo (by omega))
          (hM1.1 _ hRtV).1 (by rw [(hM1.1 _ hRtV).2]; exact hRtSz)
          (by rw [(hM1.1 _ hRtV).2]; exact hRtFresh) ((hM1.1 _ hRtV).2.trans hRtD)
          (ArgsValid.of_mono_below hM1 hWsB1 hSpLo (by omega) (by omega) hArgs)
          (by simp [setAt]; exact hresV) (by simp [setAt, hresD]; exact hTy)
          (fun _ h => h) (fun st hr => hRetOk st 0 hr (fun h => absurd rfl h))
      · intro hNotGt
        have hEqIJ : locals 6 = locals 5 := by
          simp only [boolToU32] at hNotGt
          have : ¬ (locals 6).toNat < (locals 5).toNat := fun h => by
            have hgt : locals 5 > locals 6 := UInt32.lt_iff_toNat_lt.mpr h
            simp [hgt] at hNotGt
          exact u32_eq_of_toNat (by omega)
        apply pwpn_nil
        exact hCallWhnf mem globals A locals rfl hL1 rfl rfl rfl hEqIJ
          hG6 hG10 hG41 hAgBase hMono hInv hFr hRtV hRtSz hRtFresh hRtD hArgs hfV
          (by rw [hEqIJ, Nat.sub_self, List.take_zero, VExpr.instantiateRevClosed_nil] at hTy; exact hTy)
          (fun _ h => h) (fun st hr => hRetOk st 0 hr (fun h => absurd rfl h))
    · intro hTag6Eq
      have hTag6 : mem.read32 (exprAddr (locals 10)) = 6 := by
        rw [show exprAddr (locals 10) + 0 = exprAddr (locals 10) by simp] at hTag6Eq
        simp only [boolToU32] at hTag6Eq
        by_cases h : (mem.read32 (exprAddr (locals 10)) != 6) = true
        · simp [h] at hTag6Eq
        · exact beq_iff_eq.mp (by simpa using h)
      have hSpecF := A.expr_node_spec (locals 10) hfV
      have hForallEx : ∃ nm domExpr body bi, A.denoteExpr (locals 10) = .forallE nm domExpr body bi := by
        cases hd : A.denoteExpr (locals 10) with
        | forallE nm d b bi => exact ⟨nm, d, b, bi, rfl⟩
        | bvar _ | fvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _
        | letE _ _ _ _ | litNat _ _ _ | litStr _ | proj _ _ _ | mdata _ =>
          simp only [hd] at hSpecF; rcases hSpecF with ⟨ht, _⟩; rw [hTag6] at ht; cases ht
      rcases hForallEx with ⟨nm, domExpr, body, bi, hfForall⟩
      apply pwpn_nil
      exact app_arg_after_forall_pwpn O A0 hFloorEq hBaseLo hOrigSz hG6Bnd hL1 hSpLo hSpHi hji hiLt
        hG6 hG10 hG41 hAgBase hMono hInv hFr hFrFresh hRtV hRtSz hRtFresh hRtD hArgs hArgsCl hfV hfSz hfForall hTy
        hOuter (fun st hr => hRetOk st 0 hr (fun h => absurd rfl h))

/-- **Flagship Fuel-Indexed Theorem (`$chk_infer_app`, func 234, `spec_234`)**:
    Proved directly on real extracted Wasm32 bytecode `chkInferAppInstrs` in `PWPn env (fuelN + 1)`,
    with realistic below-SP Work Stack B preservation `memAgreeOn m0 st.mem 0x3B000000 (g0 10).toNat`. -/
theorem chk_infer_app_pwpn {env : ModuleEnv} {envV : VEnv} {lctx : VLctx} {fuelN : Nat}
    (O : AppOpsN env envV lctx fuelN) {m0 g0} (A0 : ArenaValid m0 g0 envV lctx)
    (e : UInt32)
    (hFloorEq : O.spFloor = g0 10)
    (hInv0 : O.inv A0) (heV : A0.exprValid e)
    (heCl : (A0.denoteExpr e).looseBVarRange = 0)
    (heSz : sizeOf (A0.denoteExpr e) < 2 ^ 28)
    (hG6Bnd : (g0 6).toNat + sizeOf (A0.denoteExpr e) < 2 ^ 32)
    (hG41 : g0 41 = 0)
    (hSpLo : 0x3B000000 ≤ (g0 10).toNat) (hSpHi : (g0 10).toNat ≤ 0x3C000000)
    (hFresh : ∀ id : VName, (g0 6).toNat < id.toNat → (A0.denoteExpr e).occursFVar id = false) :
    PWPn env (fuelN + 1) chkInferAppInstrs ⟨initLocals [e], g0, m0, []⟩
      (fun c st => (c = .normal ∨ c = .ret) → ∀ ty, takeResults 1 st.stack = some [ty] →
        ty ≠ 0 → st.globals 10 = g0 10 ∧ st.globals 6 = g0 6 ∧ st.globals 41 = 0 ∧
          memAgreeOn m0 st.mem 0x3B000000 (g0 10).toNat ∧
          ∃ A1 : ArenaValid st.mem st.globals envV lctx,
            ArenaMono A0 A1 ∧ O.inv A1 ∧ A1.exprValid ty ∧
            HasType envV lctx (A0.denoteExpr e) (A1.denoteExpr ty)) := by
  let spBase := g0 10
  unfold chkInferAppInstrs
  apply pwpn_globalGet; apply pwpn_localSet
  apply pwpn_globalGet; apply pwpn_localSet
  let OInv := AppOuterInvN O A0 e spBase
  have hOInit : OInv ⟨setAt (setAt (initLocals [e]) 1 (g0 10)) 15 (g0 11), g0, m0, []⟩ := by
    refine ⟨rfl, by simp [setAt, spBase], rfl, hG41, memAgreeOn_refl _ _ _, A0, ArenaMono.refl A0, hInv0,
      by simp [setAt, initLocals]; exact heV,
      by simp [setAt, initLocals]; exact heCl,
      by simp [setAt, initLocals],
      by simp [setAt, initLocals]; exact hFresh,
      [], by simp [setAt, initLocals, spBase]; exact .nil, trivial⟩
  refine pwpn_loop OInv hOInit ?_
  intro s hOI
  cases s with | mk locals globals mem stack =>
  dsimp only [OInv, AppOuterInvN] at hOI
  rcases hOI with ⟨hSt, hL1, hG6, hG41S, hAgBase, A, hMono, hInv, hCurV, hCurCl, hCurSz, hCurFresh, frames, hFr, hFrFresh⟩
  subst hSt
  have hSpBounds := hFr.bounds hSpHi
  have hSpCurLo : 0x3B000000 ≤ (globals 10).toNat := by omega
  apply pwpn_globalGet; apply pwpn_localSet
  apply pwpn_localGet; apply pwpn_localSet
  apply pwpn_i32Const; apply pwpn_localSet
  apply pwpn_i32Const; apply pwpn_localSet
  obtain ⟨spCG, bCG, hspCG, hbCG, hpCG, hrCG, hPwpCG⟩ := O.r2CtxGet_pwp mem globals
  refine pwpn_call_raw (stack := []) (args := []) (callerStack := []) hspCG hbCG (by rw [hpCG]; rfl) ?_
  refine (hPwpCG.to_pwpn fuelN).weaken (fun cCG stCG hCG hccCG resCG hresCG => ?_)
  obtain ⟨ctxG, rfl⟩ := takeResults_one_eq (by simpa [hrCG] using hresCG)
  obtain ⟨hMemCG, hGlobCG⟩ := hCG hccCG ctxG (by simpa [hrCG] using hresCG)
  rw [hMemCG, hGlobCG]
  apply pwpn_localSet
  have hSpineInit : AppSpineInvN O A e spBase (locals 0) (globals 10) frames
      ⟨setAt (setAt (setAt (setAt (setAt locals 2 (globals 10)) 3 (locals 0)) 4 0) 10 0) 16 ctxG, globals, mem, []⟩ := by
    have hSpCurHi : (globals 10).toNat ≤ 0x3C000000 := hSpBounds.2
    refine ⟨rfl, by simp [setAt], by simp [setAt, hL1], by simp [setAt], by simp [setAt],
      rfl, hG41S, memAgreeOn_refl _ _ _, hSpCurLo, by simp [setAt]; exact hSpCurHi, by simp [setAt],
      A, [], ArenaMono.refl A, hInv, hFr, hCurV, by simp [setAt]; exact hCurV,
      by simp [setAt]; exact hCurCl, by simp [setAt]; omega,
      by simp [setAt, mkAppSpine],
      ⟨rfl, by dsimp only; simp [setAt]; omega,
        by dsimp only; simp [setAt]; unfold Kernel.memSizeBytes; omega,
        fun _ hk => by cases hk⟩,
      fun _ hx => by cases hx⟩
  refine chk_infer_app_spine_loop_pwpn O A hFloorEq hSpineInit ?_
    (fun st hr _ ty hty hne => by rw [hr] at hty; cases hty; exact absurd rfl hne)
  intro s1 hSpinePost
  refine chk_infer_app_rev_pwpn O A hFloorEq hSpinePost ?_
  intro s2 hRevPost
  cases s2 with | mk loc2 glob2 mem2 stk2 =>
  dsimp only at hRevPost
  rcases hRevPost with ⟨hSt2, hL0_2, hL1_2, hL2_2, _, _, _, hG6_2, hG41_2, hAgBase2, hSpLo2, hSpHi2, hG10_2,
    A2, args, hMono2, hInv2, hFr2, hRtV2, hHeadV2, hHeadCl2, _, hSpine2, hArgs2, hArgsCl2, hHit2⟩
  subst hSt2
  have hG6_2' : glob2 6 = g0 6 := hG6_2.trans hG6
  have hAgBase02 : memAgreeOn m0 mem2 0x3B000000 spBase.toNat := memAgreeOn_trans hAgBase hAgBase2
  have hMono02 : ArenaMono A0 A2 := ArenaMono.trans hMono hMono2
  have hRtSz2 : sizeOf (A2.denoteExpr (locals 0)) ≤ sizeOf (A0.denoteExpr e) := by
    have h1 : A2.denoteExpr (locals 0) = A.denoteExpr (locals 0) := (hMono2.1 _ hCurV).2
    rw [h1]; exact hCurSz
  have hRtFresh2 : ∀ id : VName, (g0 6).toNat < id.toNat → (A2.denoteExpr (locals 0)).occursFVar id = false := by
    intro id hid
    have h1 : A2.denoteExpr (locals 0) = A.denoteExpr (locals 0) := (hMono2.1 _ hCurV).2
    rw [h1]; exact hCurFresh id hid
  have hG10_2Nat : (glob2 10).toNat = (globals 10).toNat + (loc2 4).toNat * 4 := by
    rw [hG10_2]; exact wsB_shl2_toNat hSpHi2
  have hHeadSz2 : sizeOf (A2.denoteExpr (loc2 3)) < 2 ^ 28 := by
    have h1 := sizeOf_head_le_mkAppSpine (A2.denoteExpr (loc2 3)) args
    rw [hSpine2] at h1; omega
  have hHeadFresh2 : ∀ id : VName, (glob2 6).toNat < id.toNat → (A2.denoteExpr (loc2 3)).occursFVar id = false := by
    intro id hid; rw [hG6_2'] at hid
    have hF := hRtFresh2 id hid; rw [← hSpine2] at hF
    exact (occursFVar_mkAppSpine hF).1
  have hEnterArgLoop : ∀ (m3 : ByteMem) (g3 : Nat → UInt32) (A3 : ArenaValid m3 g3 envV lctx)
      (loc3 : Nat → UInt32),
      loc3 0 = locals 0 → loc3 1 = spBase → loc3 2 = globals 10 → loc3 4 = loc2 4 →
      g3 6 = g0 6 → g3 10 = globals 10 + (loc2 4 <<< ((2 : UInt32) &&& 31)) → g3 41 = 0 →
      memAgreeOn m0 m3 0x3B000000 spBase.toNat →
      ArenaMono A0 A3 → O.inv A3 →
      FramesValid A3 e spBase frames (globals 10) (locals 0) →
      A3.exprValid (locals 0) → sizeOf (A3.denoteExpr (locals 0)) ≤ sizeOf (A0.denoteExpr e) →
      (∀ id : VName, (g0 6).toNat < id.toNat → (A3.denoteExpr (locals 0)).occursFVar id = false) →
      mkAppSpine (A2.denoteExpr (loc2 3)) args = A3.denoteExpr (locals 0) →
      ArgsValid A3 (globals 10) (loc2 4).toNat args →
      A3.exprValid (loc3 10) → sizeOf (A3.denoteExpr (loc3 10)) < 2 ^ 31 →
      HasType envV lctx (A2.denoteExpr (loc2 3)) (A3.denoteExpr (loc3 10)) →
      PWPn env (fuelN + 1) [.i32Const 0, .localSet 5, .i32Const 0, .localSet 6, .loop .empty chkInferAppArgLoopBody]
        ⟨loc3, g3, m3, []⟩
        (fun c s' => match c with
          | .normal => PWPn env (fuelN + 1) [.i32Const 0] s' (fun c1 st1 => (c1 = .normal ∨ c1 = .ret) →
              ∀ ty, takeResults 1 st1.stack = some [ty] → ty ≠ 0 →
                st1.globals 10 = spBase ∧ st1.globals 6 = g0 6 ∧ st1.globals 41 = 0 ∧
                memAgreeOn m0 st1.mem 0x3B000000 spBase.toNat ∧
                ∃ A1 : ArenaValid st1.mem st1.globals envV lctx, ArenaMono A0 A1 ∧ O.inv A1 ∧
                  A1.exprValid ty ∧ HasType envV lctx (A0.denoteExpr e) (A1.denoteExpr ty))
          | .br 0 => OInv s'
          | .br (d + 1) => (Control.br d = .normal ∨ Control.br d = .ret) →
              ∀ ty, takeResults 1 s'.stack = some [ty] → ty ≠ 0 →
                s'.globals 10 = spBase ∧ s'.globals 6 = g0 6 ∧ s'.globals 41 = 0 ∧
                memAgreeOn m0 s'.mem 0x3B000000 spBase.toNat ∧
                ∃ A1 : ArenaValid s'.mem s'.globals envV lctx, ArenaMono A0 A1 ∧ O.inv A1 ∧
                  A1.exprValid ty ∧ HasType envV lctx (A0.denoteExpr e) (A1.denoteExpr ty)
          | .ret => (Control.ret = .normal ∨ Control.ret = .ret) →
              ∀ ty, takeResults 1 s'.stack = some [ty] → ty ≠ 0 →
                s'.globals 10 = spBase ∧ s'.globals 6 = g0 6 ∧ s'.globals 41 = 0 ∧
                memAgreeOn m0 s'.mem 0x3B000000 spBase.toNat ∧
                ∃ A1 : ArenaValid s'.mem s'.globals envV lctx, ArenaMono A0 A1 ∧ O.inv A1 ∧
                  A1.exprValid ty ∧ HasType envV lctx (A0.denoteExpr e) (A1.denoteExpr ty)) := by
    intro m3 g3 A3 loc3 h3_0 h3_1 h3_2 h3_4 hg6_3 hg10_3 hg41_3 hAg3
      hM3 hI3 hFr3 hRtV3 hRtSz3 hRtFresh3 hSpine3 hArgs3 hfV3 hfSz3 hTy3
    apply pwpn_i32Const; apply pwpn_localSet; apply pwpn_i32Const; apply pwpn_localSet
    have hArgInit : AppArgInvN O A0 e spBase ⟨setAt (setAt loc3 5 0) 6 0, g3, m3, []⟩ := by
      refine ⟨rfl, by simp [setAt, h3_1], hg6_3, hg41_3, hAg3, A3, hM3, hI3,
        by simp [setAt, h3_2]; exact hSpLo2, by simp [setAt, h3_2, h3_4]; exact hSpHi2,
        by simp [setAt, h3_2, h3_4]; exact hg10_3, by simp [setAt], by simp [setAt],
        by simp [setAt, h3_0]; exact hRtV3, by simp [setAt, h3_0]; exact hRtSz3,
        by simp [setAt, h3_0]; exact hRtFresh3,
        by simp [setAt]; exact hfV3, by simp [setAt]; exact hfSz3,
        frames, A2.denoteExpr (loc2 3), args,
        by simp [setAt, h3_0, h3_2]; exact hFr3, hFrFresh,
        by simp [setAt, h3_0]; exact hSpine3.symm,
        by simp [setAt, h3_2, h3_4]; exact hArgs3, hArgsCl2, ?_⟩
      simp only [setAt, show (5 == 6) = false by decide, show (10 == 6) = false by decide,
        show (10 == 5) = false by decide, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte,
        show (0 : UInt32).toNat = 0 from rfl, Nat.sub_zero, List.take_zero, mkAppSpine_nil,
        VExpr.instantiateRevClosed_nil]
      exact hTy3
    exact chk_infer_app_arg_loop_pwpn O A0 hFloorEq hSpLo heV heSz hG6Bnd hArgInit (fun st h => h)
      (fun st ty hty hOk _ ty' hty' hne' => by rw [hty] at hty'; cases hty'; exact hOk hne')
  apply pwpn_localGet; apply pwpn_i32Eqz
  apply pwpn_ifElse
  · intro _
    apply pwpn_localGet
    obtain ⟨spIn, bIn, hspIn, hbIn, hpIn, hrIn, hPwpIn⟩ :=
      O.infer_pwpn A2 hInv2 (loc2 3) hHeadV2 hHeadCl2 hHeadSz2
        (by omega) (by omega) (by rw [hG6_2']; have := sizeOf_head_le_mkAppSpine (A2.denoteExpr (loc2 3)) args; rw [hSpine2] at this; omega)
        (Or.inl hG41_2) hHeadFresh2
    refine pwpn_call_raw (stack := [loc2 3]) (args := [loc2 3]) (callerStack := []) hspIn hbIn (by rw [hpIn]; rfl) ?_
    refine hPwpIn.weaken (fun cIn stIn hIn hccIn resIn hresIn => ?_)
    obtain ⟨rIn, rfl⟩ := takeResults_one_eq (by simpa [hrIn] using hresIn)
    apply pwpn_localSet; apply pwpn_localGet; apply pwpn_i32Eqz
    apply pwpn_ifElse
    · intro _
      apply pwpn_localGet; apply pwpn_globalSet; apply pwpn_i32Const; apply pwpn_ret
      intro _ ty hty hne; simp [takeResults] at hty; exact absurd hty.symm hne
    · intro hOk
      have hrNe : rIn ≠ 0 := by
        simp only [setAt, beq_self_eq_true, ↓reduceIte, boolToU32] at hOk
        intro h; subst h; simp at hOk
      obtain ⟨_, hWsBIn, hG6In, hG10In, hG41In, A3, hM23, hI3, hrV3, hrSz3, hrTy3⟩ :=
        hIn hccIn rIn (by simpa [hrIn] using hresIn) hrNe
      have hSpBaseEq : spBase.toNat = (g0 10).toNat := rfl
      apply pwpn_nil; apply pwpn_globalGet; apply pwpn_localSet; apply pwpn_nil
      exact hEnterArgLoop stIn.mem stIn.globals A3 (setAt (setAt loc2 10 rIn) 15 (stIn.globals 11))
        (by simp [setAt]; exact hL0_2) (by simp [setAt]; exact hL1_2)
        (by simp [setAt]; exact hL2_2) (by simp [setAt])
        (hG6In.trans hG6_2') (hG10In.trans hG10_2) (hG41In.trans hG41_2)
        (memAgreeOn_trans hAgBase02 (fun x hx1 hx2 => hWsBIn x hx1 (by have := hFr2.spBase_le; omega)))
        (ArenaMono.trans hMono02 hM23) hI3
        (hFr2.of_mono_below hM23 hWsBIn hSpLo (by omega))
        (hM23.1 _ hRtV2).1 (by rw [(hM23.1 _ hRtV2).2]; exact hRtSz2)
        (by rw [(hM23.1 _ hRtV2).2]; exact hRtFresh2)
        (by rw [(hM23.1 _ hRtV2).2]; exact hSpine2)
        (ArgsValid.of_mono_below hM23 hWsBIn hSpLo2 (by omega) (by omega) hArgs2)
        (by simp [setAt]; exact hrV3) (by simp [setAt]; exact hrSz3)
        (by simp [setAt]; exact hrTy3)
  · intro hHitNe
    have h10Ne : loc2 10 ≠ 0 := by
      simp only [boolToU32] at hHitNe; intro h; rw [h] at hHitNe; simp at hHitNe
    obtain ⟨h10V, h10Sz, h10Ty⟩ := hHit2 h10Ne
    apply pwpn_nil
    exact hEnterArgLoop mem2 glob2 A2 loc2 hL0_2 hL1_2 hL2_2 rfl
      hG6_2' hG10_2 hG41_2 hAgBase02 hMono02 hInv2 hFr2 hRtV2 hRtSz2 hRtFresh2 hSpine2 hArgs2 h10V h10Sz h10Ty

end Proofs.InferAppBinder
