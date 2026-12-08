import Proofs.InferAppBinder.AppArgHelpers

/-!
  `Proofs.InferAppBinder.AppArgDone` — Real-Bytecode `PWP` Proofs for the Two
  Frame-Stack Transitions of `$chk_infer_app` (func 234):
  - `app_arg_done_pwp`: `i ≥ argc` completion (flush via `$r2_inst_rev_closed`, `cache_put`,
    top-level return when `spArgs == spBase`, or 28-byte parent frame pop + `app_step_advance_pwp`)
  - `app_frame_push_pwp`: 28-byte frame push on Work Stack B (`br 3` to `AppOuterInv`)
-/

namespace Proofs.InferAppBinder

open Wasm Wasm.Hoare Wasm.VCG Spec Generated.All Generated.Vertical
open Proofs.VerticalCore Proofs.SubstRec

/-- Helper: `effectiveAddr base off = some (base + off)` when `base.toNat + off.toNat < 2^32`. -/
theorem effectiveAddr_add_lt {base off : UInt32} (h : base.toNat + off.toNat < 2 ^ 32) :
    effectiveAddr base off = some (base + off) := by
  unfold effectiveAddr
  have hlt : off.toNat + base.toNat < 2 ^ 32 := by omega
  simp only [hlt, ↓reduceIte, UInt32.add_comm]

/-- Helper: if `spArgs = spBase`, then `FramesValid` forces `frames = []` and `curRoot = origRoot`. -/
theorem FramesValid.eq_base_nil {m g envV lctx} {A : ArenaValid m g envV lctx}
    {origRoot spBase spTop curRoot : UInt32} {frames : List AppFrame}
    (hF : FramesValid A origRoot spBase frames spTop curRoot)
    (hEq : spTop = spBase) : frames = [] ∧ curRoot = origRoot := by
  cases hF with
  | nil => exact ⟨rfl, rfl⟩
  | cons fr rest curRoot hRest hSpLo hSpHi =>
    have hle := hRest.spBase_le
    have hfr := fr.frPtr_toNat (by omega)
    have hTop : (fr.frPtr + 28).toNat = fr.spArgs.toNat + fr.argc.toNat * 4 + 28 := by
      rw [UInt32.toNat_add, hfr]; have : (28 : UInt32).toNat = 28 := rfl; rw [this]; omega
    rw [hEq] at hTop
    omega

/-- Real-bytecode `PWP` for the `i ≥ argc` completion & 28-byte frame-pop branch
    (lines 23–49 of `chkInferAppArgLoopBody`). -/
theorem app_arg_done_pwp {env : ModuleEnv} {envV : VEnv} {lctx : VLctx}
    (O : AppOps env envV lctx) {m0 g0} (A0 : ArenaValid m0 g0 envV lctx)
    {origRoot spBase : UInt32} {locals globals : Nat → UInt32} {mem : ByteMem}
    {A : ArenaValid mem globals envV lctx}
    {frames : List AppFrame} {head : VExpr} {args : List VExpr}
    {Q : CtrlPred}
    (hL1 : locals 1 = spBase) (hBaseLo : 0x3B000000 ≤ spBase.toNat)
    (hOrigV : A0.exprValid origRoot)
    (hG6 : globals 6 = g0 6) (hG41 : globals 41 = 0)
    (hSpLo : 0x3B000000 ≤ (locals 2).toNat)
    (hSpHi : (locals 2).toNat + (locals 4).toNat * 4 ≤ 0x3C000000)
    (hji : (locals 6).toNat ≤ (locals 5).toNat) (hiEq : (locals 5).toNat = (locals 4).toNat)
    (hMono : ArenaMono A0 A) (hInv : O.inv A)
    (hFr : FramesValid A origRoot spBase frames (locals 2) (locals 0))
    (hRtV : A.exprValid (locals 0)) (hRtSz : sizeOf (A.denoteExpr (locals 0)) < 2 ^ 31)
    (hRtD : A.denoteExpr (locals 0) = mkAppSpine head args)
    (hArgs : ArgsValid A (locals 2) (locals 4).toNat args)
    (hfV : A.exprValid (locals 10)) (hfSz : sizeOf (A.denoteExpr (locals 10)) < 2 ^ 31)
    (hTy : HasType envV lctx (mkAppSpine head (args.take (locals 5).toNat))
      (VExpr.instantiateRevClosed ((args.drop (locals 6).toNat).take ((locals 5).toNat - (locals 6).toNat)) 0
        (A.denoteExpr (locals 10))))
    (hBr1 : ∀ st, AppArgInv O A0 origRoot spBase st → Q (.br 1) st)
    (hRetOk : ∀ st ty, takeResults 1 st.stack = some [ty] →
      (ty ≠ 0 → st.globals 10 = spBase ∧ st.globals 6 = g0 6 ∧ st.globals 41 = 0 ∧
        ∃ A1 : ArenaValid st.mem st.globals envV lctx,
          ArenaMono A0 A1 ∧ O.inv A1 ∧ A1.exprValid ty ∧
          HasType envV lctx (A0.denoteExpr origRoot) (A1.denoteExpr ty)) →
      Q .ret st) :
    PWP env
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
  -- Shared continuation after the optional flush (`loc 10 = fTy1` has `HasType curRoot fTy1`)
  have hAfterFlush : ∀ (m1 : ByteMem) (g1 : Nat → UInt32) (A1 : ArenaValid m1 g1 envV lctx)
      (loc1 : Nat → UInt32),
      loc1 0 = locals 0 → loc1 1 = spBase → loc1 2 = locals 2 →
      g1 6 = g0 6 → g1 41 = 0 →
      ArenaMono A0 A1 → O.inv A1 →
      FramesValid A1 origRoot spBase frames (locals 2) (locals 0) →
      A1.exprValid (locals 0) → A1.exprValid (loc1 10) →
      HasType envV lctx (A1.denoteExpr (locals 0)) (A1.denoteExpr (loc1 10)) →
      PWP env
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
    intro m1 g1 A1 loc1 hl0 hl1 hl2 hg6 hg41 hM1 hI1 hFr1 hRt1 hf1 hTy1
    apply pwp_localGet; apply pwp_globalSet
    let g2 := setAt g1 10 (loc1 2)
    have hg12 : ∀ k, k ≠ 10 → g2 k = g1 k := fun k hk => by simp [g2, setAt, hk]
    let A2 : ArenaValid m1 g2 envV lctx := ArenaValid.of_workStackB_mod A1 rfl hg12 (fun _ _ => rfl)
    have hM12 : ArenaMono A1 A2 := ⟨fun _ hv => ⟨hv, rfl⟩, fun _ hv => ⟨hv, rfl⟩⟩
    have hI2 : O.inv A2 := O.inv_wsB A1 rfl hg12 (fun _ _ => rfl) hI1
    apply pwp_localGet
    obtain ⟨spC, bC, hspC, hbC, hpC, hrC, hPwpC⟩ := O.r2CtxFor_pwp m1 g2 (loc1 0)
    refine pwp_call (stack := [loc1 0]) (args := [loc1 0]) (rest := []) hspC hbC (by rw [hpC]; rfl) ?_
    refine hPwpC.weaken (fun cC stC hC hccC resC hresC => ?_)
    obtain ⟨ctxKey, rfl⟩ := takeResults_one_eq (by simpa [hrC] using hresC)
    obtain ⟨hMemC, hGlobC⟩ := hC hccC ctxKey (by simpa [hrC] using hresC)
    rw [hMemC, hGlobC]
    apply pwp_localSet; apply pwp_localGet; apply pwp_localGet; apply pwp_localGet
    simp only [setAt, show (0 == 14) = false by decide, show (10 == 14) = false by decide,
      Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
    obtain ⟨spP, bP, hspP, hbP, hpP, hrP, hPwpP⟩ :=
      O.cachePut_pwp A2 hI2 (loc1 0) ctxKey (loc1 10) (by rw [hl0]; exact hRt1) hf1 (by rw [hl0]; exact hTy1)
    refine pwp_call (stack := [loc1 10, ctxKey, loc1 0]) (args := [loc1 0, ctxKey, loc1 10]) (rest := [])
      hspP hbP (by rw [hpP]; rfl) ?_
    refine hPwpP.weaken (fun cP stP hP hccP resP hresP => ?_)
    obtain ⟨_, _, hWsBP, hGlobP, A3, hM23, hI3⟩ := hP hccP
    simp only [hrP, takeResults] at hresP; cases hresP
    have hM03 : ArenaMono A0 A3 := ArenaMono.trans hM1 (ArenaMono.trans hM12 hM23)
    have hFr3 : FramesValid A3 origRoot spBase frames (locals 2) (locals 0) :=
      hFr1.of_mono_slice (ArenaMono.trans hM12 hM23) (memSliceAgree_of_wsB hWsBP hBaseLo (by omega))
    have hG2_10 : stP.globals 10 = locals 2 := by rw [hGlobP]; simp [g2, setAt, hl2]
    have hG3_6 : stP.globals 6 = g0 6 := by rw [hGlobP]; simp [g2, setAt, hg6]
    have hG3_41 : stP.globals 41 = 0 := by rw [hGlobP]; simp [g2, setAt, hg41]
    apply pwp_globalGet; apply pwp_localGet; apply pwp_i32Eq
    apply pwp_ifElse
    · -- Top-level return: `stP.globals 10 == spBase` -> `frames = []`, `locals 0 = origRoot`!
      intro hEqB
      have hEqSp : locals 2 = spBase := by
        simp only [setAt, show (1 == 14) = false by decide, Bool.false_eq_true, ↓reduceIte,
          hl1, hG2_10, boolToU32] at hEqB
        by_cases h : (locals 2 == spBase) = true
        · exact beq_iff_eq.mp h
        · simp [h] at hEqB
      have ⟨_, hRtOrig⟩ := hFr3.eq_base_nil hEqSp
      apply pwp_localGet; apply pwp_ret
      apply hRetOk _ (setAt loc1 14 ctxKey 10) (by simp [takeResults])
      intro _
      simp only [setAt, show (10 == 14) = false by decide, Bool.false_eq_true, ↓reduceIte]
      refine ⟨hG2_10.trans hEqSp, hG3_6, hG3_41, A3, hM03, hI3, (hM23.1 _ hf1).1, ?_⟩
      have hDenOrig : A3.denoteExpr origRoot = A0.denoteExpr origRoot := (hM03.1 _ hOrigV).2
      rw [← hDenOrig, ← hRtOrig, (hM23.1 _ hRt1).2, (hM23.1 _ hf1).2]
      exact hTy1
    · -- Pop 28-byte parent frame: `locals 2 ≠ spBase` -> `frames = fr :: rest`!
      intro hNeB
      have hNeSp : locals 2 ≠ spBase := by
        simp only [setAt, show (1 == 14) = false by decide, Bool.false_eq_true, ↓reduceIte,
          hl1, hG2_10, boolToU32] at hNeB
        intro h; subst h; simp at hNeB
      generalize hSpEq : locals 2 = spTop at hFr3 hNeSp hG2_10
      cases hFr3 with
      | nil => exact absurd rfl hNeSp
      | @cons fr rest _ hRest hFrLo hFrHi hFrJI hFrILt hFrRtV hFrRtSz hFrRtD hFrArgs hFrCl
          hFrFV hFrFSz hFrFD hFrDomV hFrDomSz hFrTy hCurV3 hCurD3
          hr0 hr4 hr8 hr12 hr16 hr20 hr24 =>
        have hfrPtrNat := fr.frPtr_toNat (by omega)
        have hSub28 : stP.globals 10 - 28 = fr.frPtr := by
          rw [hG2_10]
          apply u32_eq_of_toNat
          have hTop : (fr.frPtr + 28).toNat = fr.frPtr.toNat + 28 := by
            rw [UInt32.toNat_add]; have : (28 : UInt32).toNat = 28 := rfl; rw [this]; omega
          rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by have : (28 : UInt32).toNat = 28 := rfl; omega)), hTop]
          have : (28 : UInt32).toNat = 28 := rfl; omega
        apply pwp_nil
        apply pwp_localGet; apply pwp_localSet
        apply pwp_globalGet; apply pwp_i32Const; apply pwp_i32Sub; apply pwp_localSet
        apply pwp_localGet; apply pwp_globalSet
        -- 7 loads at `fr.frPtr + {0,4,8,12,16,20,24}`
        have hLoc17 : setAt (setAt (setAt loc1 14 ctxKey) 13 (setAt loc1 14 ctxKey 10)) 17
            (stP.globals 10 - 28) 17 = fr.frPtr := by simp [setAt, hSub28]
        apply pwp_localGet; apply pwp_i32Load
        intro a0 he0 _; rw [hLoc17, effectiveAddr_add_lt (by have : (0 : UInt32).toNat = 0 := rfl; omega)] at he0; cases he0; apply pwp_localSet
        apply pwp_localGet; apply pwp_i32Load
        intro a4 he4 _; rw [Wasm.VCG.setAt_ne _ _ (by decide), hLoc17, effectiveAddr_add_lt (by have : (4 : UInt32).toNat = 4 := rfl; omega)] at he4; cases he4; apply pwp_localSet
        apply pwp_localGet; apply pwp_i32Load
        intro a8 he8 _; rw [Wasm.VCG.setAt_ne _ _ (by decide), Wasm.VCG.setAt_ne _ _ (by decide), hLoc17, effectiveAddr_add_lt (by have : (8 : UInt32).toNat = 8 := rfl; omega)] at he8; cases he8; apply pwp_localSet
        apply pwp_localGet; apply pwp_i32Load
        intro a12 he12 _; rw [Wasm.VCG.setAt_ne _ _ (by decide), Wasm.VCG.setAt_ne _ _ (by decide), Wasm.VCG.setAt_ne _ _ (by decide), hLoc17, effectiveAddr_add_lt (by have : (12 : UInt32).toNat = 12 := rfl; omega)] at he12; cases he12; apply pwp_localSet
        apply pwp_localGet; apply pwp_i32Load
        intro a16 he16 _; rw [Wasm.VCG.setAt_ne _ _ (by decide), Wasm.VCG.setAt_ne _ _ (by decide), Wasm.VCG.setAt_ne _ _ (by decide), Wasm.VCG.setAt_ne _ _ (by decide), hLoc17, effectiveAddr_add_lt (by have : (16 : UInt32).toNat = 16 := rfl; omega)] at he16; cases he16; apply pwp_localSet
        apply pwp_localGet; apply pwp_i32Load
        intro a20 he20 _; rw [Wasm.VCG.setAt_ne _ _ (by decide), Wasm.VCG.setAt_ne _ _ (by decide), Wasm.VCG.setAt_ne _ _ (by decide), Wasm.VCG.setAt_ne _ _ (by decide), Wasm.VCG.setAt_ne _ _ (by decide), hLoc17, effectiveAddr_add_lt (by have : (20 : UInt32).toNat = 20 := rfl; omega)] at he20; cases he20; apply pwp_localSet
        apply pwp_localGet; apply pwp_i32Load
        intro a24 he24 _; rw [Wasm.VCG.setAt_ne _ _ (by decide), Wasm.VCG.setAt_ne _ _ (by decide), Wasm.VCG.setAt_ne _ _ (by decide), Wasm.VCG.setAt_ne _ _ (by decide), Wasm.VCG.setAt_ne _ _ (by decide), Wasm.VCG.setAt_ne _ _ (by decide), hLoc17, effectiveAddr_add_lt (by have : (24 : UInt32).toNat = 24 := rfl; omega)] at he24; cases he24; apply pwp_localSet
        -- Lift `A3` across `g 10 := fr.frPtr` and call `app_step_advance_pwp`!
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
        refine app_step_advance_pwp O A0 (A := A4) (frames := rest) (head := fr.head) (args := fr.args)
          (nm := fr.nm) (body := fr.body) (bi := fr.bi)
          (by simp [setAt, hl1]) hBaseLo (by simp [g4, setAt, hG3_6]) (by simp [g4, setAt, hG3_41])
          (by simp [setAt, hRead4]; exact hFrLo)
          (by simp [setAt, hRead4, hRead8]; omega)
          (by simp [g4, setAt, hRead4, hRead8]; rfl)
          (by simp [setAt, hRead12, hRead16]; exact hFrJI)
          (by simp [setAt, hRead12, hRead8]; exact hFrILt)
          (ArenaMono.trans hM03 hM34) hI4
          (by simp [setAt, hr0, hRead4]; exact hRest.of_mono_slice hM34 (fun _ _ _ => rfl))
          (by simp [setAt, hr0]; exact hFrRtV) (by simp [setAt, hr0]; exact hFrRtSz)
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
  -- Now run the initial `if (argc > j)` flush
  apply pwp_localGet; apply pwp_localGet; apply pwp_i32GtU
  apply pwp_ifElse
  · intro _
    apply pwp_localGet; apply pwp_localGet; apply pwp_localGet; apply pwp_i32Const; apply pwp_i32Shl; apply pwp_i32Add
    apply pwp_localGet; apply pwp_localGet; apply pwp_i32Sub; apply pwp_i32Const
    refine pwp_call_inst_rev_closed O A hInv hfV hfSz hSpLo hSpHi (by omega) (by omega) hArgs ?_
    intro m1 g1 A1 res hM1 hI1 hWsB1 hG6_1 hG10_1 hG41_1 hresV hresD
    apply pwp_localSet; apply pwp_nil
    refine hAfterFlush m1 g1 A1 _ (by simp [setAt]) (by simp [setAt, hL1]) (by simp [setAt])
      (hG6_1.trans hG6) (hG41_1.trans hG41) (ArenaMono.trans hMono hM1) hI1
      (hFr.of_mono_slice hM1 (memSliceAgree_of_wsB hWsB1 hBaseLo (by omega)))
      (hM1.1 _ hRtV).1 (by simp [setAt]; exact hresV) ?_
    simp only [setAt, beq_self_eq_true, ↓reduceIte, hresD, (hM1.1 _ hRtV).2, hRtD]
    rw [hTakeAll, hiEq] at hTy
    exact hTy
  · intro hNotGt
    have hEqJ : (locals 5).toNat - (locals 6).toNat = 0 := by
      simp only [boolToU32] at hNotGt
      have : ¬ (locals 6).toNat < (locals 4).toNat := fun h => by
        have hgt : locals 4 > locals 6 := UInt32.lt_iff_toNat_lt.mpr h
        simp [hgt] at hNotGt
      omega
    apply pwp_nil
    refine hAfterFlush mem globals A locals rfl hL1 rfl hG6 hG41 hMono hInv hFr hRtV hfV ?_
    rw [hRtD]
    rw [hTakeAll, hEqJ] at hTy
    simpa [VExpr.instantiateRevClosed_nil] using hTy

/-- Real-bytecode `PWP` for pushing a 28-byte parent frame onto Work Stack B
    and jumping via `br 3` to `AppOuterInv` (lines 77–92 of `chkInferAppArgLoopBody`). -/
theorem app_frame_push_pwp {env : ModuleEnv} {envV : VEnv} {lctx : VLctx}
    (O : AppOps env envV lctx) {m0 g0} (A0 : ArenaValid m0 g0 envV lctx)
    {origRoot spBase : UInt32} {locals globals : Nat → UInt32} {mem : ByteMem}
    {A : ArenaValid mem globals envV lctx}
    {frames : List AppFrame} {head : VExpr} {args : List VExpr} {nm : VName} {body : VExpr} {bi : UInt32}
    {Q : CtrlPred}
    (hL1 : locals 1 = spBase)
    (hG6 : globals 6 = g0 6) (hG41 : globals 41 = 0)
    (hSpLo : 0x3B000000 ≤ (locals 2).toNat)
    (hSpHi : (locals 2).toNat + (locals 4).toNat * 4 ≤ 0x3C000000)
    (hG10 : globals 10 = locals 2 + (locals 4 <<< ((2 : UInt32) &&& 31)))
    (hji : (locals 6).toNat ≤ (locals 5).toNat) (hiLt : (locals 5).toNat < (locals 4).toNat)
    (hMono : ArenaMono A0 A) (hInv : O.inv A)
    (hFr : FramesValid A origRoot spBase frames (locals 2) (locals 0))
    (hRtV : A.exprValid (locals 0)) (hRtSz : sizeOf (A.denoteExpr (locals 0)) < 2 ^ 31)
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
    (hArgSz : sizeOf (A.denoteExpr (locals 12)) < 2 ^ 31)
    (hBr3 : ∀ st, AppOuterInv O A0 origRoot spBase st → Q (.br 3) st)
    (hRet0 : ∀ st, takeResults 1 st.stack = some [0] → Q .ret st) :
    PWP env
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
  have hFrPtrEq : globals 10 = fr.frPtr := hG10
  have hFrPtrNat : fr.frPtr.toNat = (locals 2).toNat + (locals 4).toNat * 4 := fr.frPtr_toNat hSpHi
  apply pwp_globalGet; apply pwp_localSet
  apply pwp_localGet; apply pwp_i32Const; apply pwp_i32Add; apply pwp_i32Const; apply pwp_i32GtU
  apply pwp_ifElse
  · intro _
    apply pwp_localGet; apply pwp_globalSet
    apply pwp_i32Const; apply pwp_localGet; apply pwp_i32Const
    obtain ⟨spE, bE, hspE, hbE, hpE, hrE, hPwpE⟩ :=
      O.setError_pwp mem (setAt globals 10 (setAt locals 17 (globals 10) 1)) 13
        (setAt locals 17 (globals 10) 12) 0
    refine pwp_call (stack := [0, setAt locals 17 (globals 10) 12, 13])
      (args := [13, setAt locals 17 (globals 10) 12, 0]) (rest := []) hspE hbE (by rw [hpE]; rfl) ?_
    refine hPwpE.weaken (fun cE stE hE hccE resE hresE => ?_)
    have _ := hE hccE; simp only [hrE, takeResults] at hresE; cases hresE
    apply pwp_i32Const; apply pwp_ret
    exact hRet0 _ (by simp [takeResults])
  · intro hNoOv
    apply pwp_nil
    have hFrEndLe : fr.frPtr.toNat + 28 ≤ 1006632944 := by
      simp only [setAt, beq_self_eq_true, ↓reduceIte, hFrPtrEq, boolToU32] at hNoOv
      have hAdd28 : (fr.frPtr + 28).toNat = fr.frPtr.toNat + 28 := by
        rw [UInt32.toNat_add]; have : (28 : UInt32).toNat = 28 := rfl; rw [this]; omega
      by_cases h : fr.frPtr + 28 > 1006632944
      · simp [h] at hNoOv
      · have : ¬ (1006632944 < (fr.frPtr + 28).toNat) := fun h' => h (UInt32.lt_iff_toNat_lt.mpr h')
        omega
    -- 7 sequential stores at `fr.frPtr + {0,4,8,12,16,20,24}`
    have hLoc17 : setAt locals 17 (globals 10) 17 = fr.frPtr := by simp [setAt, hFrPtrEq]
    apply pwp_localGet; apply pwp_localGet; apply pwp_i32Store
    intro a0 he0 hB0; rw [hLoc17, effectiveAddr_add_lt (by have : (0 : UInt32).toNat = 0 := rfl; omega)] at he0; cases he0
    have hS0 := store32_eq_some_write32Raw (m := mem) (addr := fr.frPtr + 0)
      (val := setAt locals 17 (globals 10) 0) hB0
    apply pwp_localGet; apply pwp_localGet; apply pwp_i32Store
    intro a4 he4 hB4; rw [hLoc17, effectiveAddr_add_lt (by have : (4 : UInt32).toNat = 4 := rfl; omega)] at he4; cases he4
    have hS4 := store32_eq_some_write32Raw (addr := fr.frPtr + 4)
      (val := setAt locals 17 (globals 10) 2) hB4
    apply pwp_localGet; apply pwp_localGet; apply pwp_i32Store
    intro a8 he8 hB8; rw [hLoc17, effectiveAddr_add_lt (by have : (8 : UInt32).toNat = 8 := rfl; omega)] at he8; cases he8
    have hS8 := store32_eq_some_write32Raw (addr := fr.frPtr + 8)
      (val := setAt locals 17 (globals 10) 4) hB8
    apply pwp_localGet; apply pwp_localGet; apply pwp_i32Store
    intro a12 he12 hB12; rw [hLoc17, effectiveAddr_add_lt (by have : (12 : UInt32).toNat = 12 := rfl; omega)] at he12; cases he12
    have hS12 := store32_eq_some_write32Raw (addr := fr.frPtr + 12)
      (val := setAt locals 17 (globals 10) 5) hB12
    apply pwp_localGet; apply pwp_localGet; apply pwp_i32Store
    intro a16 he16 hB16; rw [hLoc17, effectiveAddr_add_lt (by have : (16 : UInt32).toNat = 16 := rfl; omega)] at he16; cases he16
    have hS16 := store32_eq_some_write32Raw (addr := fr.frPtr + 16)
      (val := setAt locals 17 (globals 10) 6) hB16
    apply pwp_localGet; apply pwp_localGet; apply pwp_i32Store
    intro a20 he20 hB20; rw [hLoc17, effectiveAddr_add_lt (by have : (20 : UInt32).toNat = 20 := rfl; omega)] at he20; cases he20
    have hS20 := store32_eq_some_write32Raw (addr := fr.frPtr + 20)
      (val := setAt locals 17 (globals 10) 10) hB20
    apply pwp_localGet; apply pwp_localGet; apply pwp_i32Store
    intro a24 he24 hB24; rw [hLoc17, effectiveAddr_add_lt (by have : (24 : UInt32).toNat = 24 := rfl; omega)] at he24; cases he24
    have hS24 := store32_eq_some_write32Raw (addr := fr.frPtr + 24)
      (val := setAt locals 17 (globals 10) 11) hB24
    apply pwp_localGet; apply pwp_i32Const; apply pwp_i32Add; apply pwp_globalSet
    apply pwp_localGet; apply pwp_localSet; apply pwp_br
    -- All 7 addresses have `fr.frPtr + k` in `[fr.frPtr, fr.frPtr + 28) ⊆ [0x3B000000, 0x3C000000)`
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
    have hSz7 : _ = mem.sizeBytes :=
      (ByteMem.store32_sizeBytes hS24).trans <| (ByteMem.store32_sizeBytes hS20).trans <|
      (ByteMem.store32_sizeBytes hS16).trans <| (ByteMem.store32_sizeBytes hS12).trans <|
      (ByteMem.store32_sizeBytes hS8).trans <| (ByteMem.store32_sizeBytes hS4).trans <|
      ByteMem.store32_sizeBytes hS0
    have hDisj7 : ∀ x : UInt32, (x.toNat < fr.frPtr.toNat ∨ fr.frPtr.toNat + 28 ≤ x.toNat) →
        _ = mem.read8 x := fun x hx =>
      (ByteMem.read8_store32_disjoint hS24 (by rw [hOffNat 24 (by decide)]; omega) (by rw [hOffNat 24 (by decide)]; omega)).trans <|
      (ByteMem.read8_store32_disjoint hS20 (by rw [hOffNat 20 (by decide)]; omega) (by rw [hOffNat 20 (by decide)]; omega)).trans <|
      (ByteMem.read8_store32_disjoint hS16 (by rw [hOffNat 16 (by decide)]; omega) (by rw [hOffNat 16 (by decide)]; omega)).trans <|
      (ByteMem.read8_store32_disjoint hS12 (by rw [hOffNat 12 (by decide)]; omega) (by rw [hOffNat 12 (by decide)]; omega)).trans <|
      (ByteMem.read8_store32_disjoint hS8  (by rw [hOffNat 8  (by decide)]; omega) (by rw [hOffNat 8  (by decide)]; omega)).trans <|
      (ByteMem.read8_store32_disjoint hS4  (by rw [hOffNat 4  (by decide)]; omega) (by rw [hOffNat 4  (by decide)]; omega)).trans <|
      ByteMem.read8_store32_disjoint hS0   (by rw [hOffNat 0  (by decide)]; omega) (by rw [hOffNat 0  (by decide)]; omega)
    have hMemOut : ∀ x : UInt32, (x.toNat < 0x3B000000 ∨ 0x3C000000 ≤ x.toNat) → _ = mem.read8 x :=
      fun x hx => hDisj7 x (by omega)
    let g' := setAt globals 10 (setAt locals 17 (globals 10) 17 + 28)
    have hGOut : ∀ k, k ≠ 10 → g' k = globals k := fun k hk => by simp [g', setAt, hk]
    let A' : ArenaValid _ g' envV lctx := ArenaValid.of_workStackB_mod A hSz7 hGOut hMemOut
    have hM' : ArenaMono A A' := ⟨fun _ hv => ⟨hv, rfl⟩, fun _ hv => ⟨hv, rfl⟩⟩
    have hI' : O.inv A' := O.inv_wsB A hSz7 hGOut hMemOut hInv
    have hFrRest' : FramesValid A' origRoot spBase frames fr.spArgs fr.root :=
      hFr.of_mono_slice hM' (fun x hx1 hx2 => hDisj7 x (by rw [hFrSp] at hx2; omega))
    have hArgs' : ArgsValid A' fr.spArgs fr.argc.toNat fr.args := by
      refine ⟨hArgs.1, hArgs.2.1, hArgs.2.2.1, fun k hk => ?_⟩
      have hkLt : k < fr.argc.toNat := by rw [← hArgs.1]; exact hk
      have hSlot : (fr.spArgs + UInt32.ofNat (k * 4)).toNat = fr.spArgs.toNat + k * 4 := by
        rw [UInt32.toNat_add, ofNat_toNat_lt (by rw [hFrSp, hFrArgc] at *; omega)]; rw [hFrSp, hFrArgc] at *; omega
      have hSl : memSliceAgree mem _ fr.spArgs.toNat fr.frPtr.toNat := fun x hx1 hx2 => hDisj7 x (by omega)
      rw [read32_eq_of_memSliceAgree hSl (by omega) (by rw [hFrSp, hFrArgc] at *; omega) (by rw [hFrSp, hFrArgc] at *; omega)]
      exact hArgs.2.2.2 k hk
    let m7 := write32Raw (write32Raw (write32Raw (write32Raw (write32Raw (write32Raw (write32Raw mem
      (fr.frPtr + 0) (setAt locals 17 (globals 10) 0)) (fr.frPtr + 4) (setAt locals 17 (globals 10) 2))
      (fr.frPtr + 8) (setAt locals 17 (globals 10) 4)) (fr.frPtr + 12) (setAt locals 17 (globals 10) 5))
      (fr.frPtr + 16) (setAt locals 17 (globals 10) 6)) (fr.frPtr + 20) (setAt locals 17 (globals 10) 10))
      (fr.frPtr + 24) (setAt locals 17 (globals 10) 11)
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
        hRtV hRtSz hRtD hArgs' hArgsCl hfV hfSz hfD hdomV hdomSz hTy hArgV hArgD
        hR0 hR4 hR8 hR12 hR16 hR20 hR24
    have hL0' : setAt (setAt locals 17 (globals 10)) 0 (setAt locals 17 (globals 10) 12) 0 = locals 12 := by
      simp [setAt]
    have hG10' : g' 10 = fr.frPtr + 28 := by simp [g', setAt, hFrPtrEq]
    apply hBr3
    refine ⟨rfl, by simp [setAt, hL1], by simp [setAt, hG6], by simp [setAt, hG41],
      A', ArenaMono.trans hMono hM', hI',
      by dsimp only; rw [hL0']; exact hArgV,
      by dsimp only; rw [hL0', (hM'.1 _ hArgV).2, hArgD]; exact hArgsCl _ (List.getElem_mem _),
      by dsimp only; rw [hL0']; exact hArgSz,
      fr :: frames, ?_⟩
    dsimp only; rw [hL0']; change FramesValid A' origRoot spBase (fr :: frames) (g' 10) (locals 12)
    rw [hG10']; exact hFrPush

end Proofs.InferAppBinder
