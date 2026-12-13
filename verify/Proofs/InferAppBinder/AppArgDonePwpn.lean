import Proofs.InferAppBinder.AppArgHelpersPwpn

/-!
  `Proofs.InferAppBinder.AppArgDonePwpn` — Fuel-Indexed `PWPn` Proofs for the Two
  Frame-Stack Transitions of `$chk_infer_app` (func 234):
  - `app_arg_done_pwpn`: `i ≥ argc` completion (flush, `cache_put`, top-level return
    OR 28-byte parent frame pop + `app_step_advance_pwpn`)
  - `app_frame_push_pwpn`: 28-byte frame push on Work Stack B (`br 3` to `AppOuterInvN`)
-/

namespace Proofs.InferAppBinder

open Wasm Wasm.Hoare Wasm.VCG Spec Generated.All Generated.Vertical
open Proofs.VerticalCore Proofs.SubstRec

/-- Real-bytecode `PWPn` for the `i ≥ argc` completion & 28-byte frame-pop branch
    (lines 23–49 of `chkInferAppArgLoopBody`). -/
theorem app_arg_done_pwpn {env : ModuleEnv} {envV : VEnv} {lctx : VLctx} {fuelN : Nat}
    (O : AppOpsN env envV lctx fuelN) {m0 g0} (A0 : ArenaValid m0 g0 envV lctx)
    {origRoot spBase : UInt32} {locals globals : Nat → UInt32} {mem : ByteMem}
    {A : ArenaValid mem globals envV lctx}
    {frames : List AppFrame} {head : VExpr} {args : List VExpr}
    {Q : CtrlPred}
    (hFloorEq : O.spFloor = spBase)
    (hL1 : locals 1 = spBase) (hBaseLo : 0x3B000000 ≤ spBase.toNat)
    (hOrigV : A0.exprValid origRoot)
    (hG6 : globals 6 = g0 6) (hG41 : globals 41 = 0)
    (hAgBase : memAgreeOn m0 mem 0x3B000000 spBase.toNat)
    (hSpLo : 0x3B000000 ≤ (locals 2).toNat)
    (hSpHi : (locals 2).toNat + (locals 4).toNat * 4 ≤ 0x3C000000)
    (hG10 : globals 10 = locals 2 + (locals 4 <<< ((2 : UInt32) &&& 31)))
    (hji : (locals 6).toNat ≤ (locals 5).toNat) (hiEq : (locals 5).toNat = (locals 4).toNat)
    (hMono : ArenaMono A0 A) (hInv : O.inv A)
    (hFr : FramesValid A origRoot spBase frames (locals 2) (locals 0))
    (hFrFresh : FramesFresh (sizeOf (A0.denoteExpr origRoot)) (g0 6) frames)
    (hRtV : A.exprValid (locals 0))
    (hRtD : A.denoteExpr (locals 0) = mkAppSpine head args)
    (hArgs : ArgsValid A (locals 2) (locals 4).toNat args)
    (hfV : A.exprValid (locals 10)) (hfSz : sizeOf (A.denoteExpr (locals 10)) < 2 ^ 31)
    (hTy : HasType envV lctx (mkAppSpine head (args.take (locals 5).toNat))
      (VExpr.instantiateRevClosed ((args.drop (locals 6).toNat).take ((locals 5).toNat - (locals 6).toNat)) 0
        (A.denoteExpr (locals 10))))
    (hBr1 : ∀ st, AppArgInvN O A0 origRoot spBase st → Q (.br 1) st)
    (hRetOk : ∀ st ty, takeResults 1 st.stack = some [ty] →
      (ty ≠ 0 → st.globals 10 = spBase ∧ st.globals 6 = g0 6 ∧ st.globals 41 = 0 ∧
        memAgreeOn m0 st.mem 0x3B000000 spBase.toNat ∧
        ∃ A1 : ArenaValid st.mem st.globals envV lctx,
          ArenaMono A0 A1 ∧ O.inv A1 ∧ A1.exprValid ty ∧
          HasType envV lctx (A0.denoteExpr origRoot) (A1.denoteExpr ty)) →
      Q .ret st) :
    PWPn env (fuelN + 1)
      [.localGet 4, .localGet 6, .i32GtU,
       .ifElse .empty
         [.localGet 10,
          .localGet 2, .localGet 6, .i32Const 2, .i32Shl, .i32Add,
          .localGet 4, .localGet 6, .i32Sub, .i32Const 0,
          .call FuncId.r2_inst_rev_closed, .localSet 10] [],
       .localGet 2, .globalSet 10,
       .localGet 0, .call FuncId.r2_ctx_for, .localSet 14,
       .localGet 0, .localGet 14, .localGet 10, .call FuncId.chk_infer_cache_put,
       .globalGet 10, .localGet 1, .i32Eq,
       .ifElse .empty [.localGet 10, .ret] [],
       .localGet 10, .localSet 13,
       .globalGet 10, .i32Const 28, .i32Sub, .localSet 17,
       .localGet 17, .globalSet 10,
       .localGet 17, .i32Load 2 0, .localSet 0,
       .localGet 17, .i32Load 2 4, .localSet 2,
       .localGet 17, .i32Load 2 8, .localSet 4,
       .localGet 17, .i32Load 2 12, .localSet 5,
       .localGet 17, .i32Load 2 16, .localSet 6,
       .localGet 17, .i32Load 2 20, .localSet 10,
       .localGet 17, .i32Load 2 24, .localSet 11,
       .localGet 13, .localGet 11, .localGet 2, .localGet 5, .localGet 6,
       .call FuncId.chk_app_check_dom, .i32Eqz,
       .ifElse .empty [.localGet 1, .globalSet 10, .i32Const 0, .ret] [],
       .localGet 10, .call FuncId.chk_expr_c, .localSet 10,
       .localGet 5, .i32Const 1, .i32Add, .localSet 5,
       .br 1]
      ⟨locals, globals, mem, []⟩ Q := by
  have hTakeAll : args.take (locals 5).toNat = args :=
    List.take_of_length_le (by rw [hArgs.1, hiEq]; exact Nat.le_refl _)
  have hBaseLeSp : spBase.toNat ≤ (locals 2).toNat := hFr.spBase_le
  have hG10Nat : (globals 10).toNat = (locals 2).toNat + (locals 4).toNat * 4 := by
    rw [hG10]; exact wsB_shl2_toNat hSpHi
  have hAfterFlush : ∀ (m1 : ByteMem) (g1 : Nat → UInt32) (A1 : ArenaValid m1 g1 envV lctx)
      (loc1 : Nat → UInt32),
      loc1 0 = locals 0 → loc1 1 = spBase → loc1 2 = locals 2 →
      g1 6 = g0 6 → g1 41 = 0 →
      memAgreeOn m0 m1 0x3B000000 spBase.toNat →
      ArenaMono A0 A1 → O.inv A1 →
      FramesValid A1 origRoot spBase frames (locals 2) (locals 0) →
      A1.exprValid (locals 0) → A1.exprValid (loc1 10) →
      HasType envV lctx (A1.denoteExpr (locals 0)) (A1.denoteExpr (loc1 10)) →
      PWPn env (fuelN + 1)
        [.localGet 2, .globalSet 10,
         .localGet 0, .call FuncId.r2_ctx_for, .localSet 14,
         .localGet 0, .localGet 14, .localGet 10, .call FuncId.chk_infer_cache_put,
         .globalGet 10, .localGet 1, .i32Eq,
         .ifElse .empty [.localGet 10, .ret] [],
         .localGet 10, .localSet 13,
         .globalGet 10, .i32Const 28, .i32Sub, .localSet 17,
         .localGet 17, .globalSet 10,
         .localGet 17, .i32Load 2 0, .localSet 0,
         .localGet 17, .i32Load 2 4, .localSet 2,
         .localGet 17, .i32Load 2 8, .localSet 4,
         .localGet 17, .i32Load 2 12, .localSet 5,
         .localGet 17, .i32Load 2 16, .localSet 6,
         .localGet 17, .i32Load 2 20, .localSet 10,
         .localGet 17, .i32Load 2 24, .localSet 11,
         .localGet 13, .localGet 11, .localGet 2, .localGet 5, .localGet 6,
         .call FuncId.chk_app_check_dom, .i32Eqz,
         .ifElse .empty [.localGet 1, .globalSet 10, .i32Const 0, .ret] [],
         .localGet 10, .call FuncId.chk_expr_c, .localSet 10,
         .localGet 5, .i32Const 1, .i32Add, .localSet 5,
         .br 1]
        ⟨loc1, g1, m1, []⟩ Q := by
    intro m1 g1 A1 loc1 hl0 hl1 hl2 hg6 hg41 hAg1 hM1 hI1 hFr1 hRt1 hf1 hTy1
    apply pwpn_localGet; apply pwpn_globalSet
    let g2 := setAt g1 10 (loc1 2)
    have hg12 : ∀ k, k ≠ 10 → g2 k = g1 k := fun k hk => by simp [g2, setAt, hk]
    let A2 : ArenaValid m1 g2 envV lctx := ArenaValid.of_workStackB_mod A1 rfl hg12 (fun _ _ => rfl)
    have hM12 : ArenaMono A1 A2 := ⟨fun _ hv => ⟨hv, rfl⟩, fun _ hv => ⟨hv, rfl⟩⟩
    have hI2 : O.inv A2 := O.inv_wsB A1 rfl hg12 (fun _ _ => rfl) hI1
    apply pwpn_localGet
    obtain ⟨spC, bC, hspC, hbC, hpC, hrC, hPwpC⟩ := O.r2CtxFor_pwp m1 g2 (loc1 0)
    refine pwpn_call_raw (stack := [loc1 0]) (args := [loc1 0]) (callerStack := []) hspC hbC (by rw [hpC]; rfl) ?_
    refine (hPwpC.to_pwpn fuelN).weaken (fun cC stC hC hccC resC hresC => ?_)
    obtain ⟨ctxKey, rfl⟩ := takeResults_one_eq (by simpa [hrC] using hresC)
    obtain ⟨hMemC, hGlobC⟩ := hC hccC ctxKey (by simpa [hrC] using hresC)
    rw [hMemC, hGlobC]
    apply pwpn_localSet; apply pwpn_localGet; apply pwpn_localGet; apply pwpn_localGet
    simp only [setAt, show (0 == 14) = false by decide, show (10 == 14) = false by decide,
      Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
    obtain ⟨spP, bP, hspP, hbP, hpP, hrP, hPwpP⟩ :=
      O.cachePut_pwp A2 hI2 (loc1 0) ctxKey (loc1 10) (by rw [hl0]; exact hRt1) hf1 (by rw [hl0]; exact hTy1)
    refine pwpn_call_raw (stack := [loc1 10, ctxKey, loc1 0]) (args := [loc1 0, ctxKey, loc1 10]) (callerStack := [])
      hspP hbP (by rw [hpP]; rfl) ?_
    refine (hPwpP.to_pwpn fuelN).weaken (fun cP stP hP hccP resP hresP => ?_)
    obtain ⟨_, _, hWsBP, hGlobP, A3, hM23, hI3⟩ := hP hccP
    simp only [hrP, takeResults] at hresP; cases hresP
    have hg2_10 : g2 10 = locals 2 := by simp [g2, setAt, hl2]
    have hWsBP' : memAgreeOn m1 stP.mem 0x3B000000 (locals 2).toNat := by rw [← hg2_10]; exact hWsBP
    have hAg3 : memAgreeOn m0 stP.mem 0x3B000000 spBase.toNat :=
      memAgreeOn_trans hAg1 (fun x hx1 hx2 => hWsBP' x hx1 (by omega))
    have hM03 : ArenaMono A0 A3 := ArenaMono.trans hM1 (ArenaMono.trans hM12 hM23)
    have hFr3 : FramesValid A3 origRoot spBase frames (locals 2) (locals 0) :=
      hFr1.of_mono_below (ArenaMono.trans hM12 hM23) hWsBP' hBaseLo (Nat.le_refl _)
    have hG2_10 : stP.globals 10 = locals 2 := by rw [hGlobP]; exact hg2_10
    have hG3_6 : stP.globals 6 = g0 6 := by rw [hGlobP]; simp [g2, setAt, hg6]
    have hG3_41 : stP.globals 41 = 0 := by rw [hGlobP]; simp [g2, setAt, hg41]
    apply pwpn_globalGet; apply pwpn_localGet; apply pwpn_i32Eq
    apply pwpn_ifElse
    · intro hEqB
      have hEqSp : locals 2 = spBase := by
        simp only [setAt, show (1 == 14) = false by decide, Bool.false_eq_true, ↓reduceIte,
          hl1, hG2_10, boolToU32] at hEqB
        by_cases h : (locals 2 == spBase) = true
        · exact beq_iff_eq.mp h
        · simp [h] at hEqB
      have ⟨_, hRtOrig⟩ := hFr3.eq_base_nil hEqSp
      apply pwpn_localGet; apply pwpn_ret
      apply hRetOk _ (setAt loc1 14 ctxKey 10) (by simp [takeResults])
      intro _
      simp only [setAt, show (10 == 14) = false by decide, Bool.false_eq_true, ↓reduceIte]
      refine ⟨hG2_10.trans hEqSp, hG3_6, hG3_41, hAg3, A3, hM03, hI3, (hM23.1 _ hf1).1, ?_⟩
      have hDenOrig : A3.denoteExpr origRoot = A0.denoteExpr origRoot := (hM03.1 _ hOrigV).2
      rw [← hDenOrig, ← hRtOrig, (hM23.1 _ hRt1).2, (hM23.1 _ hf1).2]
      exact hTy1
    · intro hNeB
      have hNeSp : locals 2 ≠ spBase := by
        simp only [setAt, show (1 == 14) = false by decide, Bool.false_eq_true, ↓reduceIte,
          hl1, hG2_10, boolToU32] at hNeB
        intro h; subst h; simp at hNeB
      generalize hSpEq : locals 2 = spTop at hFr3 hNeSp hG2_10
      cases hFr3 with
      | nil => exact absurd rfl hNeSp
      | @cons fr rest _ hRest hFrLo hFrHi hFrJI hFrILt hFrRtV _ hFrRtD hFrArgs hFrCl
          hFrFV hFrFSz hFrFD hFrDomV hFrDomSz hFrTy hCurV3 hCurD3
          hr0 hr4 hr8 hr12 hr16 hr20 hr24 =>
        rcases hFrFresh with ⟨hFrSzLe, hFrFreshRt, hRestFresh⟩
        have hfrPtrNat := fr.frPtr_toNat (by omega)
        have hSub28 : stP.globals 10 - 28 = fr.frPtr := by
          rw [hG2_10]
          apply u32_eq_of_toNat
          have hTop : (fr.frPtr + 28).toNat = fr.frPtr.toNat + 28 := by
            rw [UInt32.toNat_add]; have : (28 : UInt32).toNat = 28 := rfl; rw [this]; omega
          rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by have : (28 : UInt32).toNat = 28 := rfl; omega)), hTop]
          have : (28 : UInt32).toNat = 28 := rfl; omega
        apply pwpn_nil
        apply pwpn_localGet; apply pwpn_localSet
        apply pwpn_globalGet; apply pwpn_i32Const; apply pwpn_i32Sub; apply pwpn_localSet
        apply pwpn_localGet; apply pwpn_globalSet
        have hLoc17 : setAt (setAt (setAt loc1 14 ctxKey) 13 (setAt loc1 14 ctxKey 10)) 17
            (stP.globals 10 - 28) 17 = fr.frPtr := by simp [setAt, hSub28]
        apply pwpn_localGet; apply pwpn_i32Load
        intro a0 he0 _; rw [hLoc17, effectiveAddr_add_lt (by have : (0 : UInt32).toNat = 0 := rfl; omega)] at he0; cases he0; apply pwpn_localSet
        apply pwpn_localGet; apply pwpn_i32Load
        intro a4 he4 _; rw [Wasm.VCG.setAt_ne _ _ (by decide), hLoc17, effectiveAddr_add_lt (by have : (4 : UInt32).toNat = 4 := rfl; omega)] at he4; cases he4; apply pwpn_localSet
        apply pwpn_localGet; apply pwpn_i32Load
        intro a8 he8 _; rw [Wasm.VCG.setAt_ne _ _ (by decide), Wasm.VCG.setAt_ne _ _ (by decide), hLoc17, effectiveAddr_add_lt (by have : (8 : UInt32).toNat = 8 := rfl; omega)] at he8; cases he8; apply pwpn_localSet
        apply pwpn_localGet; apply pwpn_i32Load
        intro a12 he12 _; rw [Wasm.VCG.setAt_ne _ _ (by decide), Wasm.VCG.setAt_ne _ _ (by decide), Wasm.VCG.setAt_ne _ _ (by decide), hLoc17, effectiveAddr_add_lt (by have : (12 : UInt32).toNat = 12 := rfl; omega)] at he12; cases he12; apply pwpn_localSet
        apply pwpn_localGet; apply pwpn_i32Load
        intro a16 he16 _; rw [Wasm.VCG.setAt_ne _ _ (by decide), Wasm.VCG.setAt_ne _ _ (by decide), Wasm.VCG.setAt_ne _ _ (by decide), Wasm.VCG.setAt_ne _ _ (by decide), hLoc17, effectiveAddr_add_lt (by have : (16 : UInt32).toNat = 16 := rfl; omega)] at he16; cases he16; apply pwpn_localSet
        apply pwpn_localGet; apply pwpn_i32Load
        intro a20 he20 _; rw [Wasm.VCG.setAt_ne _ _ (by decide), Wasm.VCG.setAt_ne _ _ (by decide), Wasm.VCG.setAt_ne _ _ (by decide), Wasm.VCG.setAt_ne _ _ (by decide), Wasm.VCG.setAt_ne _ _ (by decide), hLoc17, effectiveAddr_add_lt (by have : (20 : UInt32).toNat = 20 := rfl; omega)] at he20; cases he20; apply pwpn_localSet
        apply pwpn_localGet; apply pwpn_i32Load
        intro a24 he24 _; rw [Wasm.VCG.setAt_ne _ _ (by decide), Wasm.VCG.setAt_ne _ _ (by decide), Wasm.VCG.setAt_ne _ _ (by decide), Wasm.VCG.setAt_ne _ _ (by decide), Wasm.VCG.setAt_ne _ _ (by decide), Wasm.VCG.setAt_ne _ _ (by decide), hLoc17, effectiveAddr_add_lt (by have : (24 : UInt32).toNat = 24 := rfl; omega)] at he24; cases he24; apply pwpn_localSet
        let g4 := setAt stP.globals 10 fr.frPtr
        have hg34 : ∀ k, k ≠ 10 → g4 k = stP.globals k := fun k hk => by simp [g4, setAt, hk]
        let A4 : ArenaValid stP.mem g4 envV lctx := ArenaValid.of_workStackB_mod A3 rfl hg34 (fun _ _ => rfl)
        have hM34 : ArenaMono A3 A4 := ⟨fun _ hv => ⟨hv, rfl⟩, fun _ hv => ⟨hv, rfl⟩⟩
        have hI4 : O.inv A4 := O.inv_wsB A3 rfl hg34 (fun _ _ => rfl) hI3
        have hRead0 : stP.mem.read32 (fr.frPtr + 0) = fr.root := by simpa using hr0
        have hRead4 : stP.mem.read32 (fr.frPtr + 4) = fr.spArgs := hr4
        have hRead8 : stP.mem.read32 (fr.frPtr + 8) = fr.argc := hr8
        have hRead12 : stP.mem.read32 (fr.frPtr + 12) = fr.idxI := hr12
        have hRead16 : stP.mem.read32 (fr.frPtr + 16) = fr.idxJ := hr16
        have hRead20 : stP.mem.read32 (fr.frPtr + 20) = fr.fTy := hr20
        have hRead24 : stP.mem.read32 (fr.frPtr + 24) = fr.dom := hr24
        have hG4Eq : setAt stP.globals 10 (setAt (setAt (setAt loc1 14 ctxKey) 13
            (setAt loc1 14 ctxKey 10)) 17 (stP.globals 10 - 28) 17) = g4 := by
          rw [hLoc17]
        rw [hG4Eq]
        refine app_step_advance_pwpn O A0 (A := A4) (frames := rest) (head := fr.head) (args := fr.args)
          (nm := fr.nm) (body := fr.body) (bi := fr.bi)
          (by simp [setAt, hl1]) hBaseLo (by simp [g4, setAt, hG3_6]) (by simp [g4, setAt, hG3_41]) hAg3
          (by simp [setAt, hRead4]; exact hFrLo)
          (by simp [setAt, hRead4, hRead8]; omega)
          (by simp [g4, setAt, hRead4, hRead8]; rfl)
          (by simp [setAt, hRead12, hRead16]; exact hFrJI)
          (by simp [setAt, hRead12, hRead8]; exact hFrILt)
          (ArenaMono.trans hM03 hM34) hI4
          (by simp [setAt, hr0, hRead4]; exact hRest.of_mono_slice hM34 (fun _ _ _ => rfl)) hRestFresh
          (by simp [setAt, hr0]; exact hFrRtV)
          (by simp [setAt, hr0]; change sizeOf (A3.denoteExpr fr.root) ≤ _; rw [hFrRtD]; exact hFrSzLe)
          (by simp [setAt, hr0]; intro id hid; change (A3.denoteExpr fr.root).occursFVar id = false; rw [hFrRtD]; exact hFrFreshRt id hid)
          (by simp [setAt, hr0]; exact hFrRtD)
          (by simp [setAt, hRead4, hRead8]; exact hFrArgs) hFrCl
          (by simp [setAt, hRead20]; exact hFrFV) (by simp [setAt, hRead20]; exact hFrFSz)
          (by simp [setAt, hRead20, hRead24]; exact hFrFD)
          (by simp [setAt, hRead24]; exact hFrDomV) (by simp [setAt, hRead24]; exact hFrDomSz)
          (by simp [setAt]; exact (hM23.1 _ hf1).1)
          (by simp [setAt, hRead12, hRead16, hRead20]; exact hFrTy)
          (by simp only [setAt, show (5 == 11) = false by decide, show (5 == 10) = false by decide,
                show (5 == 6) = false by decide, show (13 == 11) = false by decide,
                show (13 == 10) = false by decide, show (13 == 6) = false by decide,
                show (13 == 5) = false by decide, show (13 == 4) = false by decide,
                show (13 == 2) = false by decide, show (13 == 0) = false by decide,
                show (13 == 17) = false by decide, show (10 == 14) = false by decide,
                Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, hRead12]
              change HasType envV lctx (fr.args[fr.idxI.toNat]'(by have := hFrArgs.1; omega))
                (A3.denoteExpr (loc1 10))
              rw [← hCurD3, (hM23.1 _ hRt1).2, (hM23.1 _ hf1).2]; exact hTy1)
          hBr1 (fun st hr => hRetOk st 0 hr (fun h => absurd rfl h))
  apply pwpn_localGet; apply pwpn_localGet; apply pwpn_i32GtU
  apply pwpn_ifElse
  · intro _
    apply pwpn_localGet; apply pwpn_localGet; apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Shl; apply pwpn_i32Add
    apply pwpn_localGet; apply pwpn_localGet; apply pwpn_i32Sub; apply pwpn_i32Const
    refine pwpn_call_inst_rev_closed O A hInv hfV hfSz hSpLo hSpHi (by omega) (by omega) hArgs ?_
    intro m1 g1 A1 res hM1 hI1 hWsB1 hG6_1 hG10_1 hG41_1 hresV hresD
    apply pwpn_localSet; apply pwpn_nil
    refine hAfterFlush m1 g1 A1 _ (by simp [setAt]) (by simp [setAt, hL1]) (by simp [setAt])
      (hG6_1.trans hG6) (hG41_1.trans hG41)
      (memAgreeOn_trans hAgBase (fun x hx1 hx2 => hWsB1 x hx1 (by omega)))
      (ArenaMono.trans hMono hM1) hI1
      (hFr.of_mono_below hM1 hWsB1 hBaseLo (by omega))
      (hM1.1 _ hRtV).1 (by simp [setAt]; exact hresV) ?_
    simp only [setAt, beq_self_eq_true, ↓reduceIte, hresD, (hM1.1 _ hRtV).2, hRtD]
    rw [hTakeAll, hiEq] at hTy; exact hTy
  · intro hNotGt
    have hEqJ : (locals 5).toNat - (locals 6).toNat = 0 := by
      simp only [boolToU32] at hNotGt
      have : ¬ (locals 6).toNat < (locals 4).toNat := fun h => by
        have hgt : locals 4 > locals 6 := UInt32.lt_iff_toNat_lt.mpr h
        simp [hgt] at hNotGt
      omega
    apply pwpn_nil
    refine hAfterFlush mem globals A locals rfl hL1 rfl hG6 hG41 hAgBase hMono hInv hFr hRtV hfV ?_
    rw [hRtD]; rw [hTakeAll, hEqJ] at hTy
    simpa [VExpr.instantiateRevClosed_nil] using hTy

/-- Real-bytecode `PWPn` for pushing a 28-byte parent frame onto Work Stack B
    and jumping via `br 3` to `AppOuterInvN`. -/
theorem app_frame_push_pwpn {env : ModuleEnv} {envV : VEnv} {lctx : VLctx} {fuelN : Nat}
    (O : AppOpsN env envV lctx fuelN) {m0 g0} (A0 : ArenaValid m0 g0 envV lctx)
    {origRoot spBase : UInt32} {locals globals : Nat → UInt32} {mem : ByteMem}
    {A : ArenaValid mem globals envV lctx}
    {frames : List AppFrame} {head : VExpr} {args : List VExpr} {nm : VName} {body : VExpr} {bi : UInt32}
    {Q : CtrlPred}
    (hFloorEq : O.spFloor = spBase)
    (hL1 : locals 1 = spBase)
    (hOrigSz : sizeOf (A0.denoteExpr origRoot) < 2 ^ 28)
    (hG6 : globals 6 = g0 6) (hG41 : globals 41 = 0)
    (hAgBase : memAgreeOn m0 mem 0x3B000000 spBase.toNat)
    (hSpLo : 0x3B000000 ≤ (locals 2).toNat)
    (hSpHi : (locals 2).toNat + (locals 4).toNat * 4 ≤ 0x3C000000)
    (hG10 : globals 10 = locals 2 + (locals 4 <<< ((2 : UInt32) &&& 31)))
    (hji : (locals 6).toNat ≤ (locals 5).toNat) (hiLt : (locals 5).toNat < (locals 4).toNat)
    (hMono : ArenaMono A0 A) (hInv : O.inv A)
    (hFr : FramesValid A origRoot spBase frames (locals 2) (locals 0))
    (hFrFresh : FramesFresh (sizeOf (A0.denoteExpr origRoot)) (g0 6) frames)
    (hRtV : A.exprValid (locals 0))
    (hRtSz : sizeOf (A.denoteExpr (locals 0)) ≤ sizeOf (A0.denoteExpr origRoot))
    (hRtFresh : ∀ id : VName, (g0 6).toNat < id.toNat → (A.denoteExpr (locals 0)).occursFVar id = false)
    (hRtD : A.denoteExpr (locals 0) = mkAppSpine head args)
    (hArgs : ArgsValid A (locals 2) (locals 4).toNat args)
    (hArgsCl : ∀ x ∈ args, x.looseBVarRange = 0)
    (hfV : A.exprValid (locals 10)) (hfSz : sizeOf (A.denoteExpr (locals 10)) < 2 ^ 31)
    (hfD : A.denoteExpr (locals 10) = .forallE nm (A.denoteExpr (locals 11)) body bi)
    (hdomV : A.exprValid (locals 11)) (hdomSz : sizeOf (A.denoteExpr (locals 11)) < 2 ^ 31)
    (hTy : HasType envV lctx (mkAppSpine head (args.take (locals 5).toNat))
      (VExpr.instantiateRevClosed ((args.drop (locals 6).toNat).take ((locals 5).toNat - (locals 6).toNat)) 0
        (A.denoteExpr (locals 10))))
    (hArgV : A.exprValid (locals 12))
    (hArgD : A.denoteExpr (locals 12) = args[(locals 5).toNat]'(by have := hArgs.1; omega))
    (hBr3 : ∀ st, AppOuterInvN O A0 origRoot spBase st → Q (.br 3) st)
    (hRet0 : ∀ st, takeResults 1 st.stack = some [0] → Q .ret st) :
    PWPn env (fuelN + 1)
      [.globalGet 10, .localSet 17,
       .localGet 17, .i32Const 28, .i32Add, .i32Const 1006632944, .i32GtU,
       .ifElse .empty
         [.localGet 1, .globalSet 10,
          .i32Const 13, .localGet 12, .i32Const 0, .call FuncId.set_error,
          .i32Const 0, .ret] [],
       .localGet 17, .localGet 0, .i32Store 2 0,
       .localGet 17, .localGet 2, .i32Store 2 4,
       .localGet 17, .localGet 4, .i32Store 2 8,
       .localGet 17, .localGet 5, .i32Store 2 12,
       .localGet 17, .localGet 6, .i32Store 2 16,
       .localGet 17, .localGet 10, .i32Store 2 20,
       .localGet 17, .localGet 11, .i32Store 2 24,
       .localGet 17, .i32Const 28, .i32Add, .globalSet 10,
       .localGet 12, .localSet 0,
       .br 3]
      ⟨locals, globals, mem, []⟩ Q := by
  let fr : AppFrame :=
    { root := locals 0, spArgs := locals 2, argc := locals 4, idxI := locals 5, idxJ := locals 6,
      fTy := locals 10, dom := locals 11, head := head, args := args, nm := nm, body := body, bi := bi }
  have hBaseLeSp : spBase.toNat ≤ (locals 2).toNat := hFr.spBase_le
  have hFrPtrEq : globals 10 = fr.frPtr := hG10
  have hFrPtrNat : fr.frPtr.toNat = (locals 2).toNat + (locals 4).toNat * 4 := fr.frPtr_toNat hSpHi
  apply pwpn_globalGet; apply pwpn_localSet
  apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Add; apply pwpn_i32Const; apply pwpn_i32GtU
  apply pwpn_ifElse
  · intro _
    apply pwpn_localGet; apply pwpn_globalSet
    apply pwpn_i32Const; apply pwpn_localGet; apply pwpn_i32Const
    obtain ⟨spE, bE, hspE, hbE, hpE, hrE, hPwpE⟩ :=
      O.setError_pwp mem (setAt globals 10 (setAt locals 17 (globals 10) 1)) 13
        (setAt locals 17 (globals 10) 12) 0
    refine pwpn_call_raw (stack := [0, setAt locals 17 (globals 10) 12, 13])
      (args := [13, setAt locals 17 (globals 10) 12, 0]) (callerStack := []) hspE hbE (by rw [hpE]; rfl) ?_
    refine (hPwpE.to_pwpn fuelN).weaken (fun cE stE hE hccE resE hresE => ?_)
    have _ := hE hccE; simp only [hrE, takeResults] at hresE; cases hresE
    apply pwpn_i32Const; apply pwpn_ret
    exact hRet0 _ (by simp [takeResults])
  · intro hNoOv
    apply pwpn_nil
    have hFrEndLe : fr.frPtr.toNat + 28 ≤ 1006632944 := by
      simp only [setAt, beq_self_eq_true, ↓reduceIte, hFrPtrEq, boolToU32] at hNoOv
      have hAdd28 : (fr.frPtr + 28).toNat = fr.frPtr.toNat + 28 := by
        rw [UInt32.toNat_add]; have : (28 : UInt32).toNat = 28 := rfl; rw [this]; omega
      by_cases h : fr.frPtr + 28 > 1006632944
      · simp [h] at hNoOv
      · have : ¬ (1006632944 < (fr.frPtr + 28).toNat) := fun h' => h (UInt32.lt_iff_toNat_lt.mpr h')
        omega
    have hLoc17 : setAt locals 17 (globals 10) 17 = fr.frPtr := by simp [setAt, hFrPtrEq]
    apply pwpn_localGet; apply pwpn_localGet; apply pwpn_i32Store_raw
    intro a0 he0 hB0; rw [hLoc17, effectiveAddr_add_lt (by have : (0 : UInt32).toNat = 0 := rfl; omega)] at he0; cases he0
    have hS0 := store32_eq_some_write32Raw (m := mem) (addr := fr.frPtr + 0)
      (val := setAt locals 17 (globals 10) 0) hB0
    apply pwpn_localGet; apply pwpn_localGet; apply pwpn_i32Store_raw
    intro a4 he4 hB4; rw [hLoc17, effectiveAddr_add_lt (by have : (4 : UInt32).toNat = 4 := rfl; omega)] at he4; cases he4
    have hS4 := store32_eq_some_write32Raw (addr := fr.frPtr + 4)
      (val := setAt locals 17 (globals 10) 2) hB4
    apply pwpn_localGet; apply pwpn_localGet; apply pwpn_i32Store_raw
    intro a8 he8 hB8; rw [hLoc17, effectiveAddr_add_lt (by have : (8 : UInt32).toNat = 8 := rfl; omega)] at he8; cases he8
    have hS8 := store32_eq_some_write32Raw (addr := fr.frPtr + 8)
      (val := setAt locals 17 (globals 10) 4) hB8
    apply pwpn_localGet; apply pwpn_localGet; apply pwpn_i32Store_raw
    intro a12 he12 hB12; rw [hLoc17, effectiveAddr_add_lt (by have : (12 : UInt32).toNat = 12 := rfl; omega)] at he12; cases he12
    have hS12 := store32_eq_some_write32Raw (addr := fr.frPtr + 12)
      (val := setAt locals 17 (globals 10) 5) hB12
    apply pwpn_localGet; apply pwpn_localGet; apply pwpn_i32Store_raw
    intro a16 he16 hB16; rw [hLoc17, effectiveAddr_add_lt (by have : (16 : UInt32).toNat = 16 := rfl; omega)] at he16; cases he16
    have hS16 := store32_eq_some_write32Raw (addr := fr.frPtr + 16)
      (val := setAt locals 17 (globals 10) 6) hB16
    apply pwpn_localGet; apply pwpn_localGet; apply pwpn_i32Store_raw
    intro a20 he20 hB20; rw [hLoc17, effectiveAddr_add_lt (by have : (20 : UInt32).toNat = 20 := rfl; omega)] at he20; cases he20
    have hS20 := store32_eq_some_write32Raw (addr := fr.frPtr + 20)
      (val := setAt locals 17 (globals 10) 10) hB20
    apply pwpn_localGet; apply pwpn_localGet; apply pwpn_i32Store_raw
    intro a24 he24 hB24; rw [hLoc17, effectiveAddr_add_lt (by have : (24 : UInt32).toNat = 24 := rfl; omega)] at he24; cases he24
    have hS24 := store32_eq_some_write32Raw (addr := fr.frPtr + 24)
      (val := setAt locals 17 (globals 10) 11) hB24
    apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Add; apply pwpn_globalSet
    apply pwpn_localGet; apply pwpn_localSet; apply pwpn_br
    have h0 : (0 : UInt32).toNat = 0 := rfl
    have h4 : (4 : UInt32).toNat = 4 := rfl
    have h8 : (8 : UInt32).toNat = 8 := rfl
    have h12 : (12 : UInt32).toNat = 12 := rfl
    have h16 : (16 : UInt32).toNat = 16 := rfl
    have h20 : (20 : UInt32).toNat = 20 := rfl
    have h24 : (24 : UInt32).toNat = 24 := rfl
    have hOffNat : ∀ k : UInt32, k.toNat ≤ 24 → (fr.frPtr + k).toNat = fr.frPtr.toNat + k.toNat := by
      intro k hk; rw [UInt32.toNat_add]; omega
    have hFrSp : fr.spArgs = locals 2 := rfl
    have hFrArgc : fr.argc = locals 4 := rfl
    let m7 := write32Raw (write32Raw (write32Raw (write32Raw (write32Raw (write32Raw (write32Raw mem
      (fr.frPtr + 0) (setAt locals 17 (globals 10) 0)) (fr.frPtr + 4) (setAt locals 17 (globals 10) 2))
      (fr.frPtr + 8) (setAt locals 17 (globals 10) 4)) (fr.frPtr + 12) (setAt locals 17 (globals 10) 5))
      (fr.frPtr + 16) (setAt locals 17 (globals 10) 6)) (fr.frPtr + 20) (setAt locals 17 (globals 10) 10))
      (fr.frPtr + 24) (setAt locals 17 (globals 10) 11)
    have hSz7 : m7.sizeBytes = mem.sizeBytes :=
      (ByteMem.store32_sizeBytes hS24).trans <| (ByteMem.store32_sizeBytes hS20).trans <|
      (ByteMem.store32_sizeBytes hS16).trans <| (ByteMem.store32_sizeBytes hS12).trans <|
      (ByteMem.store32_sizeBytes hS8).trans <| (ByteMem.store32_sizeBytes hS4).trans <|
      ByteMem.store32_sizeBytes hS0
    have hDisj7 : ∀ x : UInt32, (x.toNat < fr.frPtr.toNat ∨ fr.frPtr.toNat + 28 ≤ x.toNat) →
        m7.read8 x = mem.read8 x := fun x hx =>
      (ByteMem.read8_store32_disjoint hS24 (by rw [hOffNat 24 (by decide)]; omega) (by rw [hOffNat 24 (by decide)]; omega)).trans <|
      (ByteMem.read8_store32_disjoint hS20 (by rw [hOffNat 20 (by decide)]; omega) (by rw [hOffNat 20 (by decide)]; omega)).trans <|
      (ByteMem.read8_store32_disjoint hS16 (by rw [hOffNat 16 (by decide)]; omega) (by rw [hOffNat 16 (by decide)]; omega)).trans <|
      (ByteMem.read8_store32_disjoint hS12 (by rw [hOffNat 12 (by decide)]; omega) (by rw [hOffNat 12 (by decide)]; omega)).trans <|
      (ByteMem.read8_store32_disjoint hS8  (by rw [hOffNat 8  (by decide)]; omega) (by rw [hOffNat 8  (by decide)]; omega)).trans <|
      (ByteMem.read8_store32_disjoint hS4  (by rw [hOffNat 4  (by decide)]; omega) (by rw [hOffNat 4  (by decide)]; omega)).trans <|
      ByteMem.read8_store32_disjoint hS0   (by rw [hOffNat 0  (by decide)]; omega) (by rw [hOffNat 0  (by decide)]; omega)
    have hMemOutFloor : ∀ x : UInt32, (x.toNat < O.spFloor.toNat ∨ 0x3C000000 ≤ x.toNat) →
        m7.read8 x = mem.read8 x := fun x hx => by
      rw [hFloorEq] at hx; exact hDisj7 x (Or.elim hx (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
    let g' := setAt globals 10 (setAt locals 17 (globals 10) 17 + 28)
    have hGOut : ∀ k, k ≠ 10 → g' k = globals k := fun k hk => by simp [g', setAt, hk]
    let A' : ArenaValid m7 g' envV lctx := ArenaValid.of_workStackB_mod (m' := m7) A hSz7 hGOut
      (fun x hx => hMemOutFloor x (Or.elim hx (fun h => Or.inl (by have := O.hFloorLo; omega)) Or.inr))
    have hM' : ArenaMono A A' := ⟨fun _ hv => ⟨hv, rfl⟩, fun _ hv => ⟨hv, rfl⟩⟩
    have hI' : O.inv A' := O.inv_wsB (m' := m7) A hSz7 hGOut hMemOutFloor hInv
    have hAgBase' : memAgreeOn m0 m7 0x3B000000 spBase.toNat :=
      memAgreeOn_trans hAgBase (fun x _ hx2 => (hMemOutFloor x (Or.inl (by rw [hFloorEq]; omega))).symm)
    have hFrRest' : FramesValid A' origRoot spBase frames fr.spArgs fr.root :=
      hFr.of_mono_slice hM' (fun x hx1 hx2 => hDisj7 x (by rw [hFrSp] at hx2; omega))
    have hArgs' : ArgsValid A' fr.spArgs fr.argc.toNat fr.args := by
      refine ⟨hArgs.1, hArgs.2.1, hArgs.2.2.1, fun k hk => ?_⟩
      have hkLt : k < fr.argc.toNat := by rw [← hArgs.1]; exact hk
      have hSlot : (fr.spArgs + UInt32.ofNat (k * 4)).toNat = fr.spArgs.toNat + k * 4 := by
        rw [UInt32.toNat_add, ofNat_toNat_lt (by rw [hFrSp, hFrArgc] at *; omega)]; rw [hFrSp, hFrArgc] at *; omega
      have hSl : memSliceAgree mem m7 fr.spArgs.toNat fr.frPtr.toNat := fun x hx1 hx2 => hDisj7 x (by omega)
      rw [read32_eq_of_memSliceAgree hSl (by omega) (by rw [hFrSp, hFrArgc] at *; omega) (by rw [hFrSp, hFrArgc] at *; omega)]
      exact hArgs.2.2.2 k hk
    have hR24 : m7.read32 (fr.frPtr + 24) = fr.dom := by
      simpa [m7, setAt, fr] using ByteMem.read32_store32_same hS24 (by rw [hOffNat 24 (by decide)]; omega)
    have hR20 : m7.read32 (fr.frPtr + 20) = fr.fTy := by
      simpa [m7, setAt, fr] using
        (ByteMem.read32_store32_disjoint hS24 (by rw [hOffNat 24 (by decide)]; omega) (by rw [hOffNat 20 (by decide)]; omega) (by rw [hOffNat 24 (by decide), hOffNat 20 (by decide)]; omega)).trans
        (ByteMem.read32_store32_same hS20 (by rw [hOffNat 20 (by decide)]; omega))
    have hR16 : m7.read32 (fr.frPtr + 16) = fr.idxJ := by
      simpa [m7, setAt, fr] using
        (ByteMem.read32_store32_disjoint hS24 (by rw [hOffNat 24 (by decide)]; omega) (by rw [hOffNat 16 (by decide)]; omega) (by rw [hOffNat 24 (by decide), hOffNat 16 (by decide)]; omega)).trans <|
        (ByteMem.read32_store32_disjoint hS20 (by rw [hOffNat 20 (by decide)]; omega) (by rw [hOffNat 16 (by decide)]; omega) (by rw [hOffNat 20 (by decide), hOffNat 16 (by decide)]; omega)).trans <|
        ByteMem.read32_store32_same hS16 (by rw [hOffNat 16 (by decide)]; omega)
    have hR12 : m7.read32 (fr.frPtr + 12) = fr.idxI := by
      simpa [m7, setAt, fr] using
        (ByteMem.read32_store32_disjoint hS24 (by rw [hOffNat 24 (by decide)]; omega) (by rw [hOffNat 12 (by decide)]; omega) (by rw [hOffNat 24 (by decide), hOffNat 12 (by decide)]; omega)).trans <|
        (ByteMem.read32_store32_disjoint hS20 (by rw [hOffNat 20 (by decide)]; omega) (by rw [hOffNat 12 (by decide)]; omega) (by rw [hOffNat 20 (by decide), hOffNat 12 (by decide)]; omega)).trans <|
        (ByteMem.read32_store32_disjoint hS16 (by rw [hOffNat 16 (by decide)]; omega) (by rw [hOffNat 12 (by decide)]; omega) (by rw [hOffNat 16 (by decide), hOffNat 12 (by decide)]; omega)).trans <|
        ByteMem.read32_store32_same hS12 (by rw [hOffNat 12 (by decide)]; omega)
    have hR8 : m7.read32 (fr.frPtr + 8) = fr.argc := by
      simpa [m7, setAt, fr] using
        (ByteMem.read32_store32_disjoint hS24 (by rw [hOffNat 24 (by decide)]; omega) (by rw [hOffNat 8 (by decide)]; omega) (by rw [hOffNat 24 (by decide), hOffNat 8 (by decide)]; omega)).trans <|
        (ByteMem.read32_store32_disjoint hS20 (by rw [hOffNat 20 (by decide)]; omega) (by rw [hOffNat 8 (by decide)]; omega) (by rw [hOffNat 20 (by decide), hOffNat 8 (by decide)]; omega)).trans <|
        (ByteMem.read32_store32_disjoint hS16 (by rw [hOffNat 16 (by decide)]; omega) (by rw [hOffNat 8 (by decide)]; omega) (by rw [hOffNat 16 (by decide), hOffNat 8 (by decide)]; omega)).trans <|
        (ByteMem.read32_store32_disjoint hS12 (by rw [hOffNat 12 (by decide)]; omega) (by rw [hOffNat 8 (by decide)]; omega) (by rw [hOffNat 12 (by decide), hOffNat 8 (by decide)]; omega)).trans <|
        ByteMem.read32_store32_same hS8 (by rw [hOffNat 8 (by decide)]; omega)
    have hR4 : m7.read32 (fr.frPtr + 4) = fr.spArgs := by
      simpa [m7, setAt, fr] using
        (ByteMem.read32_store32_disjoint hS24 (by rw [hOffNat 24 (by decide)]; omega) (by rw [hOffNat 4 (by decide)]; omega) (by rw [hOffNat 24 (by decide), hOffNat 4 (by decide)]; omega)).trans <|
        (ByteMem.read32_store32_disjoint hS20 (by rw [hOffNat 20 (by decide)]; omega) (by rw [hOffNat 4 (by decide)]; omega) (by rw [hOffNat 20 (by decide), hOffNat 4 (by decide)]; omega)).trans <|
        (ByteMem.read32_store32_disjoint hS16 (by rw [hOffNat 16 (by decide)]; omega) (by rw [hOffNat 4 (by decide)]; omega) (by rw [hOffNat 16 (by decide), hOffNat 4 (by decide)]; omega)).trans <|
        (ByteMem.read32_store32_disjoint hS12 (by rw [hOffNat 12 (by decide)]; omega) (by rw [hOffNat 4 (by decide)]; omega) (by rw [hOffNat 12 (by decide), hOffNat 4 (by decide)]; omega)).trans <|
        (ByteMem.read32_store32_disjoint hS8  (by rw [hOffNat 8 (by decide)]; omega) (by rw [hOffNat 4 (by decide)]; omega) (by rw [hOffNat 8 (by decide), hOffNat 4 (by decide)]; omega)).trans <|
        ByteMem.read32_store32_same hS4 (by rw [hOffNat 4 (by decide)]; omega)
    have hR0 : m7.read32 fr.frPtr = fr.root := by
      simpa [m7, setAt, fr] using
        (ByteMem.read32_store32_disjoint hS24 (by rw [hOffNat 24 (by decide)]; omega) (by rw [hOffNat 0 (by decide)]; omega) (by rw [hOffNat 24 (by decide), hOffNat 0 (by decide)]; omega)).trans <|
        (ByteMem.read32_store32_disjoint hS20 (by rw [hOffNat 20 (by decide)]; omega) (by rw [hOffNat 0 (by decide)]; omega) (by rw [hOffNat 20 (by decide), hOffNat 0 (by decide)]; omega)).trans <|
        (ByteMem.read32_store32_disjoint hS16 (by rw [hOffNat 16 (by decide)]; omega) (by rw [hOffNat 0 (by decide)]; omega) (by rw [hOffNat 16 (by decide), hOffNat 0 (by decide)]; omega)).trans <|
        (ByteMem.read32_store32_disjoint hS12 (by rw [hOffNat 12 (by decide)]; omega) (by rw [hOffNat 0 (by decide)]; omega) (by rw [hOffNat 12 (by decide), hOffNat 0 (by decide)]; omega)).trans <|
        (ByteMem.read32_store32_disjoint hS8  (by rw [hOffNat 8 (by decide)]; omega) (by rw [hOffNat 0 (by decide)]; omega) (by rw [hOffNat 8 (by decide), hOffNat 0 (by decide)]; omega)).trans <|
        (ByteMem.read32_store32_disjoint hS4  (by rw [hOffNat 4 (by decide)]; omega) (by rw [hOffNat 0 (by decide)]; omega) (by rw [hOffNat 4 (by decide), hOffNat 0 (by decide)]; omega)).trans <|
        ByteMem.read32_store32_same hS0 (by rw [hOffNat 0 (by decide)]; omega)
    have hFrPush : FramesValid A' origRoot spBase (fr :: frames) (fr.frPtr + 28) (locals 12) :=
      .cons fr frames (locals 12) hFrRest' hSpLo (by rw [hFrSp, hFrArgc]; omega) hji hiLt
        hRtV (by change sizeOf (A.denoteExpr (locals 0)) < 2 ^ 31; omega) hRtD hArgs' hArgsCl hfV hfSz hfD hdomV hdomSz hTy hArgV hArgD
        hR0 hR4 hR8 hR12 hR16 hR20 hR24
    have hArgSzLe : sizeOf (A'.denoteExpr (locals 12)) ≤ sizeOf (A0.denoteExpr origRoot) := by
      have h1 : sizeOf (args[(locals 5).toNat]'(by have := hArgs.1; omega)) < sizeOf (mkAppSpine head args) :=
        sizeOf_mem_mkAppSpine (List.getElem_mem _)
      rw [(hM'.1 _ hArgV).2, hArgD]; rw [hRtD] at hRtSz; omega
    have hArgFresh : ∀ id : VName, (g0 6).toNat < id.toNat → (A'.denoteExpr (locals 12)).occursFVar id = false := by
      intro id hid; rw [(hM'.1 _ hArgV).2, hArgD]
      have hF := hRtFresh id hid; rw [hRtD] at hF
      exact (occursFVar_mkAppSpine hF).2 _ (List.getElem_mem _)
    have hFrFresh' : FramesFresh (sizeOf (A0.denoteExpr origRoot)) (g0 6) (fr :: frames) :=
      ⟨by rw [← hRtD]; exact hRtSz, fun id hid => by rw [← hRtD]; exact hRtFresh id hid, hFrFresh⟩
    have hL0' : setAt (setAt locals 17 (globals 10)) 0 (setAt locals 17 (globals 10) 12) 0 = locals 12 := by
      simp [setAt]
    have hG10' : g' 10 = fr.frPtr + 28 := by simp [g', setAt, hFrPtrEq]
    apply hBr3
    refine ⟨rfl, by simp [setAt, hL1], by simp [setAt, hG6], by simp [setAt, hG41], hAgBase',
      A', ArenaMono.trans hMono hM', hI',
      by dsimp only; rw [hL0']; exact hArgV,
      by dsimp only; rw [hL0', (hM'.1 _ hArgV).2, hArgD]; exact hArgsCl _ (List.getElem_mem _),
      by dsimp only; rw [hL0']; exact hArgSzLe,
      by dsimp only; rw [hL0']; exact hArgFresh,
      fr :: frames, ?_, hFrFresh'⟩
    dsimp only; rw [hL0']; change FramesValid A' origRoot spBase (fr :: frames) (g' 10) (locals 12)
    rw [hG10']; exact hFrPush

end Proofs.InferAppBinder
