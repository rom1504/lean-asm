import Proofs.InferAppBinder.AppArgCheck

/-!
  `Proofs.InferAppBinder.AppBytecode` — Flagship Real-Bytecode `PWP` Soundness Proof for
  `$chk_infer_app` (func 234, `spec_234`, `decode_spec_234`, 847 bytes).

  Composes:
  - `chk_infer_app_spine_loop_pwp` (`AppSpineLoops.lean`)
  - `chk_infer_app_rev_pwp` (`AppRevLoop.lean`)
  - `pwp_call_inst_rev_closed` -> `r2_inst_rev_closed_triple` -> `Proofs.SubstRec` (ZERO assumed substitution!)
  - `chk_app_check_dom_ops_pwp` & `app_step_advance_pwp` (`AppArgHelpers.lean`)
  - `app_arg_done_pwp` & `app_frame_push_pwp` (`AppArgDone.lean`)
  - `app_arg_after_forall_pwp` (`AppArgCheck.lean`)
-/

namespace Proofs.InferAppBinder

open Wasm Wasm.Hoare Wasm.VCG Spec Generated.All Generated.Vertical
open Proofs.VerticalCore Proofs.SubstRec

/-- Real-bytecode `PWP` for the inner `$arg_loop` of `$chk_infer_app` (lines 20–123 of `InferApp.lean`). -/
theorem chk_infer_app_arg_loop_pwp {env : ModuleEnv} {envV : VEnv} {lctx : VLctx}
    (O : AppOps env envV lctx) {m0 g0} (A0 : ArenaValid m0 g0 envV lctx)
    {origRoot spBase : UInt32} {s0 : ByteState} {Q : CtrlPred}
    (hBaseLo : 0x3B000000 ≤ spBase.toNat)
    (hOrigV : A0.exprValid origRoot)
    (hInit : AppArgInv O A0 origRoot spBase s0)
    (hOuter : ∀ st, AppOuterInv O A0 origRoot spBase st → Q (.br 0) st)
    (hRetOk : ∀ st ty, takeResults 1 st.stack = some [ty] →
      (ty ≠ 0 → st.globals 10 = spBase ∧ st.globals 6 = g0 6 ∧ st.globals 41 = 0 ∧
        ∃ A1 : ArenaValid st.mem st.globals envV lctx,
          ArenaMono A0 A1 ∧ O.inv A1 ∧ A1.exprValid ty ∧
          HasType envV lctx (A0.denoteExpr origRoot) (A1.denoteExpr ty)) →
      Q .ret st) :
    PWP env [.loop .empty chkInferAppArgLoopBody] s0 Q := by
  let AInv := AppArgInv O A0 origRoot spBase
  refine pwp_loop AInv hInit ?_
  intro s hI
  cases s with | mk locals globals mem stack =>
  dsimp only [AInv, AppArgInv] at hI
  rcases hI with ⟨hSt, hL1, hG6, hG41, A, hMono, hInv, hSpLo, hSpHi, hG10,
    hji, hiLe, hRtV, hRtSz, hfV, hfSz, frames, head, args, hFr, hRtD, hArgs, hArgsCl, hTy⟩
  subst hSt
  unfold chkInferAppArgLoopBody
  -- Branch 1: `i >= argc` (done with current spine!)
  apply pwp_localGet; apply pwp_localGet; apply pwp_i32GeU
  apply pwp_ifElse
  · intro hGe
    have hiEq : (locals 5).toNat = (locals 4).toNat := by
      simp only [boolToU32] at hGe
      by_cases h : locals 5 ≥ locals 4
      · have := UInt32.le_iff_toNat_le.mp h; omega
      · simp [h] at hGe
    exact app_arg_done_pwp O A0 hL1 hBaseLo hOrigV hG6 hG41 hSpLo hSpHi hji hiEq
      hMono hInv hFr hRtV hRtSz hRtD hArgs hfV hfSz hTy (fun st h => h) hRetOk
  · -- `i < argc`: ensure `fTy` has tag 6 (`ForallE`), then dispatch via `app_arg_after_forall_pwp`
    intro hLt
    have hiLt : (locals 5).toNat < (locals 4).toNat := by
      simp only [boolToU32] at hLt
      by_cases h : locals 5 ≥ locals 4
      · simp [h] at hLt
      · have : ¬ ((locals 4).toNat ≤ (locals 5).toNat) := fun h' => h (UInt32.le_iff_toNat_le.mpr h')
        omega
    apply pwp_nil
    apply pwp_localGet
    refine pwp_call_exprField A O.hEnv206 decode_spec_206 rfl rfl hfV (by decide) ?_
    apply pwp_i32Const; apply pwp_i32Ne
    apply pwp_ifElse
    · intro _
      have hCallWhnf : ∀ (mW : ByteMem) (gW : Nat → UInt32) (AW : ArenaValid mW gW envV lctx)
          (locW : Nat → UInt32) {Q' : CtrlPred},
          locW 0 = locals 0 → locW 1 = spBase → locW 2 = locals 2 → locW 4 = locals 4 →
          locW 5 = locals 5 → locW 6 = locals 5 →
          gW 6 = g0 6 → gW 10 = locals 2 + (locals 4 <<< ((2 : UInt32) &&& 31)) → gW 41 = 0 →
          ArenaMono A0 AW → O.inv AW →
          FramesValid AW origRoot spBase frames (locals 2) (locals 0) →
          AW.exprValid (locals 0) → sizeOf (AW.denoteExpr (locals 0)) < 2 ^ 31 →
          AW.denoteExpr (locals 0) = mkAppSpine head args →
          ArgsValid AW (locals 2) (locals 4).toNat args →
          AW.exprValid (locW 10) →
          HasType envV lctx (mkAppSpine head (args.take (locals 5).toNat)) (AW.denoteExpr (locW 10)) →
          (∀ s', PWP env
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
              | .normal => PWP env [] s1 Q | .br 0 => AInv s1
              | .br (d + 1) => Q (.br d) s1 | .ret => Q .ret s1) →
            Q' .normal s') →
          (∀ st, takeResults 1 st.stack = some [0] → Q' .ret st) →
          PWP env
            [.localGet 10, .call FuncId.whnf, .localSet 10,
             .localGet 10, .call FuncId.chk_expr_tag, .i32Const 6, .i32Ne,
             .ifElse .empty
               [.localGet 1, .globalSet 10,
                .i32Const 4, .localGet 0, .localGet 10, .call FuncId.set_error,
                .i32Const 0, .ret] []]
            ⟨locW, gW, mW, []⟩ Q' := by
        intro mW gW AW locW Q' hw0 hw1 hw2 hw4 hw5 hw6 hg6W hg10W hg41W
          hMW hIW hFrW hRtVW hRtSzW hRtDW hArgsW hfVW hTyW hNormW hRet0W
        apply pwp_localGet
        obtain ⟨spW, bW, hspW, hbW, hpW, hrW, hPwpW⟩ := O.whnf_pwp AW hIW (locW 10) hfVW
        refine pwp_call (stack := [locW 10]) (args := [locW 10]) (rest := []) hspW hbW (by rw [hpW]; rfl) ?_
        refine hPwpW.weaken (fun cW stW hW hccW resW hresW => ?_)
        obtain ⟨w, rfl⟩ := takeResults_one_eq (by simpa [hrW] using hresW)
        obtain ⟨_, hWsBW, hG6W, hG10W, hG41W, AW2, hMW2, hIW2, hwV, hwSz, hwDeq⟩ :=
          hW hccW w (by simpa [hrW] using hresW)
        apply pwp_localSet; apply pwp_localGet
        simp only [setAt, beq_self_eq_true, ↓reduceIte]
        refine pwp_call_exprField AW2 O.hEnv206 decode_spec_206 rfl rfl hwV (by decide) ?_
        apply pwp_i32Const; apply pwp_i32Ne
        apply pwp_ifElse
        · intro _
          apply pwp_localGet; apply pwp_globalSet
          apply pwp_i32Const; apply pwp_localGet; apply pwp_localGet
          obtain ⟨spE, bE, hspE, hbE, hpE, hrE, hPwpE⟩ :=
            O.setError_pwp stW.mem (setAt stW.globals 10 (setAt locW 10 w 1)) 4
              (setAt locW 10 w 0) (setAt locW 10 w 10)
          refine pwp_call (stack := [setAt locW 10 w 10, setAt locW 10 w 0, 4])
            (args := [4, setAt locW 10 w 0, setAt locW 10 w 10]) (rest := [])
            hspE hbE (by rw [hpE]; rfl) ?_
          refine hPwpE.weaken (fun cE stE hE hccE resE hresE => ?_)
          have _ := hE hccE; simp only [hrE, takeResults] at hresE; cases hresE
          apply pwp_i32Const; apply pwp_ret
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
          apply pwp_nil; apply pwp_nil
          apply hNormW
          exact app_arg_after_forall_pwp O A0 hBaseLo (by simp [setAt, hw1])
            (by simp [setAt, hw2]; exact hSpLo) (by simp [setAt, hw2, hw4]; exact hSpHi)
            (by simp [setAt, hw5, hw6]) (by simp [setAt, hw4, hw5]; exact hiLt)
            (hG6W.trans hg6W) (by simp [setAt, hw2, hw4, hG10W, hg10W]) (hG41W.trans hg41W)
            (ArenaMono.trans hMW hMW2) hIW2
            (by simp [setAt, hw0, hw2]; exact hFrW.of_mono_slice hMW2 (memSliceAgree_of_wsB hWsBW hBaseLo (by omega)))
            (by simp [setAt, hw0]; exact (hMW2.1 _ hRtVW).1)
            (by simp [setAt, hw0, (hMW2.1 _ hRtVW).2]; exact hRtSzW)
            (by simp [setAt, hw0, (hMW2.1 _ hRtVW).2]; exact hRtDW)
            (by simp [setAt, hw2, hw4]; exact ArgsValid.of_mono_wsB hMW2 hWsBW hSpLo hSpHi hArgsW) hArgsCl
            (by simp [setAt]; exact hwV) (by simp [setAt]; exact hwSz)
            (by simp [setAt]; exact hwForall)
            (by simp only [setAt, show (5 == 10) = false by decide, show (6 == 10) = false by decide,
                  Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, hw5, hw6, Nat.sub_self, List.take_zero]
                exact hTyW2)
            hOuter (fun st hr => hRetOk st 0 hr (fun h => absurd rfl h))
      -- Optional flush `[j..i)` before `whnf`
      apply pwp_localGet; apply pwp_localGet; apply pwp_i32GtU
      apply pwp_ifElse
      · intro _
        apply pwp_localGet; apply pwp_localGet; apply pwp_localGet; apply pwp_i32Const; apply pwp_i32Shl; apply pwp_i32Add
        apply pwp_localGet; apply pwp_localGet; apply pwp_i32Sub; apply pwp_i32Const
        refine pwp_call_inst_rev_closed O A hInv hfV hfSz hSpLo hSpHi hji (by omega) hArgs ?_
        intro m1 g1 A1 res hM1 hI1 hWsB1 hG6_1 hG10_1 hG41_1 hresV hresD
        apply pwp_localSet; apply pwp_localGet; apply pwp_localSet; apply pwp_nil
        exact hCallWhnf m1 g1 A1 (setAt (setAt locals 10 res) 6 (setAt locals 10 res 5))
          (by simp [setAt]) (by simp [setAt, hL1]) (by simp [setAt])
          (by simp [setAt]) (by simp [setAt]) (by simp [setAt])
          (hG6_1.trans hG6) (hG10_1.trans hG10) (hG41_1.trans hG41)
          (ArenaMono.trans hMono hM1) hI1
          (hFr.of_mono_slice hM1 (memSliceAgree_of_wsB hWsB1 hBaseLo (by omega)))
          (hM1.1 _ hRtV).1 (by rw [(hM1.1 _ hRtV).2]; exact hRtSz) ((hM1.1 _ hRtV).2.trans hRtD)
          (ArgsValid.of_mono_wsB hM1 hWsB1 hSpLo hSpHi hArgs)
          (by simp [setAt]; exact hresV) (by simp [setAt, hresD]; exact hTy)
          (fun _ h => h) (fun st hr => hRetOk st 0 hr (fun h => absurd rfl h))
      · intro hNotGt
        have hEqIJ : locals 6 = locals 5 := by
          simp only [boolToU32] at hNotGt
          have : ¬ (locals 6).toNat < (locals 5).toNat := fun h => by
            have hgt : locals 5 > locals 6 := UInt32.lt_iff_toNat_lt.mpr h
            simp [hgt] at hNotGt
          exact u32_eq_of_toNat (by omega)
        apply pwp_nil
        exact hCallWhnf mem globals A locals rfl hL1 rfl rfl rfl hEqIJ
          hG6 hG10 hG41 hMono hInv hFr hRtV hRtSz hRtD hArgs hfV
          (by rw [hEqIJ, Nat.sub_self, List.take_zero, VExpr.instantiateRevClosed_nil] at hTy; exact hTy)
          (fun _ h => h) (fun st hr => hRetOk st 0 hr (fun h => absurd rfl h))
    · -- `tag(fTy) == 6` already!
      intro hTag6Eq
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
      apply pwp_nil
      exact app_arg_after_forall_pwp O A0 hBaseLo hL1 hSpLo hSpHi hji hiLt hG6 hG10 hG41
        hMono hInv hFr hRtV hRtSz hRtD hArgs hArgsCl hfV hfSz hfForall hTy
        hOuter (fun st hr => hRetOk st 0 hr (fun h => absurd rfl h))

/-- **Flagship Theorem (`$chk_infer_app`, func 234, `spec_234`, `decode_spec_234`, 847 bytes)**:
    Proved directly from real extracted Wasm32 bytecode over `ByteMem`, composing:
    - `Proofs.SubstRec` (`$r2_inst_rev_closed` 132) — ZERO assumed substitution!
    - `$chk_app_check_dom` (233) & `$chk_require_def_eq_types` (237) — ZERO assumed domain-check!
    - Iterative 28-byte frame stack on Work Stack B (`FramesValid`), in-place spine reversal,
      cache lookup/put, `whnf` reduction, and `chk_check_type` fast path. -/
theorem chk_infer_app_pwp {env : ModuleEnv} {envV : VEnv} {lctx : VLctx}
    (O : AppOps env envV lctx) {m0 g0} (A0 : ArenaValid m0 g0 envV lctx)
    (e : UInt32)
    (hInv0 : O.inv A0) (heV : A0.exprValid e)
    (heCl : (A0.denoteExpr e).looseBVarRange = 0)
    (heSz : sizeOf (A0.denoteExpr e) < 2 ^ 31)
    (hG41 : g0 41 = 0)
    (hSpLo : 0x3B000000 ≤ (g0 10).toNat) (hSpHi : (g0 10).toNat ≤ 0x3C000000) :
    PWP env chkInferAppInstrs ⟨initLocals [e], g0, m0, []⟩
      (fun c st => (c = .normal ∨ c = .ret) → ∀ ty, takeResults 1 st.stack = some [ty] →
        ty ≠ 0 → st.globals 10 = g0 10 ∧ st.globals 6 = g0 6 ∧ st.globals 41 = 0 ∧
          ∃ A1 : ArenaValid st.mem st.globals envV lctx,
            ArenaMono A0 A1 ∧ O.inv A1 ∧ A1.exprValid ty ∧
            HasType envV lctx (A0.denoteExpr e) (A1.denoteExpr ty)) := by
  let spBase := g0 10
  unfold chkInferAppInstrs
  apply pwp_globalGet; apply pwp_localSet
  apply pwp_globalGet; apply pwp_localSet
  let OInv := AppOuterInv O A0 e spBase
  have hOInit : OInv ⟨setAt (setAt (initLocals [e]) 1 (g0 10)) 15 (g0 11), g0, m0, []⟩ := by
    refine ⟨rfl, by simp [setAt, spBase], rfl, hG41, A0, ArenaMono.refl A0, hInv0,
      by simp [setAt, initLocals]; exact heV,
      by simp [setAt, initLocals]; exact heCl,
      by simp [setAt, initLocals]; exact heSz,
      [], by simp [setAt, initLocals, spBase]; exact .nil⟩
  refine pwp_loop OInv hOInit ?_
  intro s hOI
  cases s with | mk locals globals mem stack =>
  dsimp only [OInv, AppOuterInv] at hOI
  rcases hOI with ⟨hSt, hL1, hG6, hG41S, A, hMono, hInv, hCurV, hCurCl, hCurSz, frames, hFr⟩
  subst hSt
  have hSpBounds := hFr.bounds hSpHi
  have hSpCurLo : 0x3B000000 ≤ (globals 10).toNat := by omega
  apply pwp_globalGet; apply pwp_localSet
  apply pwp_localGet; apply pwp_localSet
  apply pwp_i32Const; apply pwp_localSet
  apply pwp_i32Const; apply pwp_localSet
  obtain ⟨spCG, bCG, hspCG, hbCG, hpCG, hrCG, hPwpCG⟩ := O.r2CtxGet_pwp mem globals
  refine pwp_call (stack := []) (args := []) (rest := []) hspCG hbCG (by rw [hpCG]; rfl) ?_
  refine hPwpCG.weaken (fun cCG stCG hCG hccCG resCG hresCG => ?_)
  obtain ⟨ctxG, rfl⟩ := takeResults_one_eq (by simpa [hrCG] using hresCG)
  obtain ⟨hMemCG, hGlobCG⟩ := hCG hccCG ctxG (by simpa [hrCG] using hresCG)
  rw [hMemCG, hGlobCG]
  apply pwp_localSet
  -- Step 1: Spine walk loop (`chk_infer_app_spine_loop_pwp`, anchored at `A`)
  have hSpineInit : AppSpineInv O A e spBase (locals 0) (globals 10) frames
      ⟨setAt (setAt (setAt (setAt (setAt locals 2 (globals 10)) 3 (locals 0)) 4 0) 10 0) 16 ctxG, globals, mem, []⟩ := by
    have hSpCurHi : (globals 10).toNat ≤ 0x3C000000 := hSpBounds.2
    refine ⟨rfl, by simp [setAt], by simp [setAt, hL1], by simp [setAt], by simp [setAt],
      rfl, hG41S, hSpCurLo, by simp [setAt]; exact hSpCurHi, by simp [setAt],
      A, [], ArenaMono.refl A, hInv, hFr, hCurV, by simp [setAt]; exact hCurV,
      by simp [setAt]; exact hCurCl, by simp [setAt]; exact hCurSz,
      by simp [setAt, mkAppSpine],
      ⟨rfl, by dsimp only; simp [setAt]; omega,
        by dsimp only; simp [setAt]; unfold Kernel.memSizeBytes; omega,
        fun _ hk => by cases hk⟩,
      fun _ hx => by cases hx⟩
  refine chk_infer_app_spine_loop_pwp O A hSpineInit ?_
    (fun st hr _ ty hty hne => by rw [hr] at hty; cases hty; exact absurd rfl hne)
  intro s1 hSpinePost
  -- Step 2: In-place reversal loop (`chk_infer_app_rev_pwp`)
  refine chk_infer_app_rev_pwp O A hSpinePost ?_
  intro s2 hRevPost
  cases s2 with | mk loc2 glob2 mem2 stk2 =>
  rcases hRevPost with ⟨hSt2, hL0_2, hL1_2, hL2_2, _, _, _, hG6_2, hG41_2, hSpLo2, hSpHi2, hG10_2,
    A2, args, hMono2, hInv2, hFr2, hRtV2, hHeadV2, _, _, hSpine2, hArgs2, hArgsCl2, hHit2⟩
  subst hSt2
  have hG6_2' : glob2 6 = g0 6 := hG6_2.trans hG6
  have hMono02 : ArenaMono A0 A2 := ArenaMono.trans hMono hMono2
  have hRtSz2 : sizeOf (A2.denoteExpr (locals 0)) < 2 ^ 31 := by
    rw [(hMono2.1 _ hCurV).2]; exact hCurSz
  -- Continuation once head type `loc 10` is known (`HasType head (denote (loc 10))`)
  have hEnterArgLoop : ∀ (m3 : ByteMem) (g3 : Nat → UInt32) (A3 : ArenaValid m3 g3 envV lctx)
      (loc3 : Nat → UInt32),
      loc3 0 = locals 0 → loc3 1 = spBase → loc3 2 = globals 10 → loc3 4 = loc2 4 →
      g3 6 = g0 6 → g3 10 = globals 10 + (loc2 4 <<< ((2 : UInt32) &&& 31)) → g3 41 = 0 →
      ArenaMono A0 A3 → O.inv A3 →
      FramesValid A3 e spBase frames (globals 10) (locals 0) →
      A3.exprValid (locals 0) → sizeOf (A3.denoteExpr (locals 0)) < 2 ^ 31 →
      mkAppSpine (A2.denoteExpr (loc2 3)) args = A3.denoteExpr (locals 0) →
      ArgsValid A3 (globals 10) (loc2 4).toNat args →
      A3.exprValid (loc3 10) → sizeOf (A3.denoteExpr (loc3 10)) < 2 ^ 31 →
      HasType envV lctx (A2.denoteExpr (loc2 3)) (A3.denoteExpr (loc3 10)) →
      PWP env [.i32Const 0, .localSet 5, .i32Const 0, .localSet 6, .loop .empty chkInferAppArgLoopBody]
        ⟨loc3, g3, m3, []⟩
        (fun c s' => match c with
          | .normal => PWP env [.i32Const 0] s' (fun c1 st1 => (c1 = .normal ∨ c1 = .ret) →
              ∀ ty, takeResults 1 st1.stack = some [ty] → ty ≠ 0 →
                st1.globals 10 = spBase ∧ st1.globals 6 = g0 6 ∧ st1.globals 41 = 0 ∧
                ∃ A1 : ArenaValid st1.mem st1.globals envV lctx, ArenaMono A0 A1 ∧ O.inv A1 ∧
                  A1.exprValid ty ∧ HasType envV lctx (A0.denoteExpr e) (A1.denoteExpr ty))
          | .br 0 => OInv s'
          | .br (d + 1) => (Control.br d = .normal ∨ Control.br d = .ret) →
              ∀ ty, takeResults 1 s'.stack = some [ty] → ty ≠ 0 →
                s'.globals 10 = spBase ∧ s'.globals 6 = g0 6 ∧ s'.globals 41 = 0 ∧
                ∃ A1 : ArenaValid s'.mem s'.globals envV lctx, ArenaMono A0 A1 ∧ O.inv A1 ∧
                  A1.exprValid ty ∧ HasType envV lctx (A0.denoteExpr e) (A1.denoteExpr ty)
          | .ret => (Control.ret = .normal ∨ Control.ret = .ret) →
              ∀ ty, takeResults 1 s'.stack = some [ty] → ty ≠ 0 →
                s'.globals 10 = spBase ∧ s'.globals 6 = g0 6 ∧ s'.globals 41 = 0 ∧
                ∃ A1 : ArenaValid s'.mem s'.globals envV lctx, ArenaMono A0 A1 ∧ O.inv A1 ∧
                  A1.exprValid ty ∧ HasType envV lctx (A0.denoteExpr e) (A1.denoteExpr ty)) := by
    intro m3 g3 A3 loc3 h3_0 h3_1 h3_2 h3_4 hg6_3 hg10_3 hg41_3
      hM3 hI3 hFr3 hRtV3 hRtSz3 hSpine3 hArgs3 hfV3 hfSz3 hTy3
    apply pwp_i32Const; apply pwp_localSet; apply pwp_i32Const; apply pwp_localSet
    have hArgInit : AppArgInv O A0 e spBase ⟨setAt (setAt loc3 5 0) 6 0, g3, m3, []⟩ := by
      refine ⟨rfl, by simp [setAt, h3_1], hg6_3, hg41_3, A3, hM3, hI3,
        by simp [setAt, h3_2]; exact hSpLo2, by simp [setAt, h3_2, h3_4]; exact hSpHi2,
        by simp [setAt, h3_2, h3_4]; exact hg10_3, by simp [setAt], by simp [setAt],
        by simp [setAt, h3_0]; exact hRtV3, by simp [setAt, h3_0]; exact hRtSz3,
        by simp [setAt]; exact hfV3, by simp [setAt]; exact hfSz3,
        frames, A2.denoteExpr (loc2 3), args,
        by simp [setAt, h3_0, h3_2]; exact hFr3,
        by simp [setAt, h3_0]; exact hSpine3.symm,
        by simp [setAt, h3_2, h3_4]; exact hArgs3, hArgsCl2, ?_⟩
      simp only [setAt, show (5 == 6) = false by decide, show (10 == 6) = false by decide,
        show (10 == 5) = false by decide, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte,
        show (0 : UInt32).toNat = 0 from rfl, Nat.sub_zero, List.take_zero, mkAppSpine_nil,
        VExpr.instantiateRevClosed_nil]
      exact hTy3
    exact chk_infer_app_arg_loop_pwp O A0 hSpLo heV hArgInit (fun st h => h)
      (fun st ty hty hOk _ ty' hty' hne' => by
        rw [hty] at hty'; cases hty'; exact hOk hne')
  -- Step 3: If `loc 10 == 0` (no cache hit on spine), call `O.infer_pwp(head)`
  apply pwp_localGet; apply pwp_i32Eqz
  apply pwp_ifElse
  · intro _
    apply pwp_localGet
    obtain ⟨spIn, bIn, hspIn, hbIn, hpIn, hrIn, hPwpIn⟩ := O.infer_pwp A2 hInv2 (loc2 3) hHeadV2
    refine pwp_call (stack := [loc2 3]) (args := [loc2 3]) (rest := []) hspIn hbIn (by rw [hpIn]; rfl) ?_
    refine hPwpIn.weaken (fun cIn stIn hIn hccIn resIn hresIn => ?_)
    obtain ⟨rIn, rfl⟩ := takeResults_one_eq (by simpa [hrIn] using hresIn)
    obtain ⟨_, hWsBIn, hG6In, hG10In, hG41In, hInSound⟩ := hIn hccIn rIn (by simpa [hrIn] using hresIn)
    apply pwp_localSet; apply pwp_localGet; apply pwp_i32Eqz
    apply pwp_ifElse
    · intro _
      apply pwp_localGet; apply pwp_globalSet; apply pwp_i32Const; apply pwp_ret
      intro _ ty hty hne; simp [takeResults] at hty; exact absurd hty.symm hne
    · intro hOk
      have hrNe : rIn ≠ 0 := by
        simp only [setAt, beq_self_eq_true, ↓reduceIte, boolToU32] at hOk
        intro h; subst h; simp at hOk
      obtain ⟨A3, hM23, hI3, hrV3, hrSz3, hrTy3⟩ := hInSound hrNe
      apply pwp_nil; apply pwp_globalGet; apply pwp_localSet; apply pwp_nil
      exact hEnterArgLoop stIn.mem stIn.globals A3 (setAt (setAt loc2 10 rIn) 15 (stIn.globals 11))
        (by simp [setAt]; exact hL0_2) (by simp [setAt]; exact hL1_2)
        (by simp [setAt]; exact hL2_2) (by simp [setAt])
        (hG6In.trans hG6_2') (hG10In.trans hG10_2) (hG41In.trans hG41_2)
        (ArenaMono.trans hMono02 hM23) hI3
        (hFr2.of_mono_slice hM23 (memSliceAgree_of_wsB hWsBIn hSpLo (by omega)))
        (hM23.1 _ hRtV2).1 (by rw [(hM23.1 _ hRtV2).2]; exact hRtSz2)
        (by rw [(hM23.1 _ hRtV2).2]; exact hSpine2)
        (ArgsValid.of_mono_wsB hM23 hWsBIn hSpLo2 hSpHi2 hArgs2)
        (by simp [setAt]; exact hrV3) (by simp [setAt]; exact hrSz3)
        (by simp [setAt]; exact hrTy3)
  · intro hHitNe
    have h10Ne : loc2 10 ≠ 0 := by
      simp only [boolToU32] at hHitNe
      intro h; rw [h] at hHitNe; simp at hHitNe
    obtain ⟨h10V, h10Sz, h10Ty⟩ := hHit2 h10Ne
    apply pwp_nil
    exact hEnterArgLoop mem2 glob2 A2 loc2 hL0_2 hL1_2 hL2_2 rfl
      hG6_2' hG10_2 hG41_2 hMono02 hInv2 hFr2 hRtV2 hRtSz2 hSpine2 hArgs2 h10V h10Sz h10Ty

end Proofs.InferAppBinder
