import Proofs.InferAppBinder.AppArgDone

/-!
  `Proofs.InferAppBinder.AppArgCheck` — Real-Bytecode `PWP` Proof for the
  Per-Argument Dispatch Body of `$chk_infer_app` (func 234, lines 65–123 of `InferApp.lean`):
  - `sizeOf_mem_mkAppSpine`: sub-expression size bound for spine arguments
  - `app_arg_after_forall_pwp`: handles `g 41 == 0`, loads `dom` & `arg`, dispatches on:
    1. `tag(arg) == 4`: `cache_lookup` hit -> `app_step_advance_pwp`, miss -> `app_frame_push_pwp` (`br 3`)
    2. `tag(arg) == 5 ∧ tag(dom) == 6`: `cache_lookup` hit -> `app_step_advance_pwp`,
       miss -> optional `$r2_inst_rev_closed` + `$chk_check_type` + advance (`br 3`)
    3. general fallback: `$infer_type` -> `app_step_advance_pwp` (`br 0`)
-/

namespace Proofs.InferAppBinder

open Wasm Wasm.Hoare Wasm.VCG Spec Generated.All Generated.Vertical
open Proofs.VerticalCore Proofs.SubstRec

/-- Any argument `x ∈ args` has strictly smaller `sizeOf` than `mkAppSpine head args`. -/
theorem sizeOf_mem_mkAppSpine {head : VExpr} {args : List VExpr} {x : VExpr}
    (hx : x ∈ args) : sizeOf x < sizeOf (mkAppSpine head args) := by
  induction args generalizing head with
  | nil => cases hx
  | cons a tl ih =>
    have hStep : mkAppSpine head (a :: tl) = mkAppSpine (.app head a) tl := rfl
    rw [hStep]
    simp only [List.mem_cons] at hx
    rcases hx with rfl | htl
    · have hMono : ∀ (h : VExpr) (l : List VExpr), sizeOf h ≤ sizeOf (mkAppSpine h l) := by
        intro h l
        induction l generalizing h with
        | nil => exact Nat.le_refl _
        | cons b bs ih2 =>
          have h1 : sizeOf h < sizeOf (VExpr.app h b) := by simp [VExpr.app.sizeOf_spec]; omega
          exact Nat.le_trans (Nat.le_of_lt h1) (ih2 (.app h b))
      have hApp : sizeOf x < sizeOf (VExpr.app head x) := by simp [VExpr.app.sizeOf_spec]; omega
      exact Nat.lt_of_lt_of_le hApp (hMono (.app head x) tl)
    · exact ih htl

/-- Real-bytecode `PWP` for lines 65–123 of `chkInferAppArgLoopBody` once `fTy` is a `ForallE`. -/
theorem app_arg_after_forall_pwp {env : ModuleEnv} {envV : VEnv} {lctx : VLctx}
    (O : AppOps env envV lctx) {m0 g0} (A0 : ArenaValid m0 g0 envV lctx)
    {origRoot spBase : UInt32} {mF : ByteMem} {gF : Nat → UInt32}
    {AF : ArenaValid mF gF envV lctx} {locF : Nat → UInt32}
    {frames : List AppFrame} {head : VExpr} {args : List VExpr}
    {nm : VName} {domExpr body : VExpr} {bi : UInt32} {Q : CtrlPred}
    (hBaseLo : 0x3B000000 ≤ spBase.toNat)
    (hl1 : locF 1 = spBase)
    (hSpLo : 0x3B000000 ≤ (locF 2).toNat)
    (hSpHi : (locF 2).toNat + (locF 4).toNat * 4 ≤ 0x3C000000)
    (hjiF : (locF 6).toNat ≤ (locF 5).toNat) (hiLt : (locF 5).toNat < (locF 4).toNat)
    (hg6F : gF 6 = g0 6) (hg10F : gF 10 = locF 2 + (locF 4 <<< ((2 : UInt32) &&& 31))) (hg41F : gF 41 = 0)
    (hMF : ArenaMono A0 AF) (hIF : O.inv AF)
    (hFrF : FramesValid AF origRoot spBase frames (locF 2) (locF 0))
    (hRtVF : AF.exprValid (locF 0)) (hRtSzF : sizeOf (AF.denoteExpr (locF 0)) < 2 ^ 31)
    (hRtDF : AF.denoteExpr (locF 0) = mkAppSpine head args)
    (hArgsF : ArgsValid AF (locF 2) (locF 4).toNat args)
    (hArgsCl : ∀ x ∈ args, x.looseBVarRange = 0)
    (hfVF : AF.exprValid (locF 10)) (hfSzF : sizeOf (AF.denoteExpr (locF 10)) < 2 ^ 31)
    (hfDF : AF.denoteExpr (locF 10) = .forallE nm domExpr body bi)
    (hTyF : HasType envV lctx (mkAppSpine head (args.take (locF 5).toNat))
      (VExpr.instantiateRevClosed ((args.drop (locF 6).toNat).take ((locF 5).toNat - (locF 6).toNat)) 0
        (AF.denoteExpr (locF 10))))
    (hOuter : ∀ st, AppOuterInv O A0 origRoot spBase st → Q (.br 0) st)
    (hRet0 : ∀ st, takeResults 1 st.stack = some [0] → Q .ret st) :
    PWP env
      [.globalGet 41,
       .ifElse .empty
         [.localGet 10, .call FuncId.chk_expr_c, .localSet 10,
          .localGet 5, .i32Const 1, .i32Add, .localSet 5,
          .br 1] [],
       .localGet 10, .call FuncId.chk_expr_b, .localSet 11,
       .localGet 2, .localGet 5, .i32Const 2, .i32Shl, .i32Add, .i32Load 2 0, .localSet 12,
       .localGet 12, .call FuncId.chk_expr_tag, .i32Const 4, .i32Eq,
       .ifElse .empty
         [.localGet 12, .call FuncId.chk_infer_cache_lookup, .localSet 13,
          .localGet 13, .i32Eqz,
          .ifElse .empty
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
             .br 3] []]
         [.localGet 12, .call FuncId.chk_expr_tag, .i32Const 5, .i32Eq,
          .localGet 11, .call FuncId.chk_expr_tag, .i32Const 6, .i32Eq,
          .i32And,
          .ifElse .empty
            [.localGet 12, .call FuncId.chk_infer_cache_lookup, .localSet 13,
             .localGet 13, .i32Eqz,
             .ifElse .empty
               [.localGet 5, .localGet 6, .i32GtU,
                .localGet 11, .call FuncId.chk_expr_loose_bvar, .i32Const 0, .i32GtU,
                .i32And,
                .ifElse .empty
                  [.localGet 11,
                   .localGet 2, .localGet 6, .i32Const 2, .i32Shl, .i32Add,
                   .localGet 5, .localGet 6, .i32Sub, .i32Const 0,
                   .call FuncId.r2_inst_rev_closed, .localSet 11] [],
                .localGet 12, .localGet 11, .call FuncId.chk_check_type, .i32Eqz,
                .ifElse .empty [.localGet 1, .globalSet 10, .i32Const 0, .ret] [],
                .globalGet 11, .localSet 15,
                .localGet 10, .call FuncId.chk_expr_c, .localSet 10,
                .localGet 5, .i32Const 1, .i32Add, .localSet 5,
                .br 3] []]
            [.localGet 12, .call FuncId.infer_type, .localSet 13,
             .localGet 13, .i32Eqz,
             .ifElse .empty [.localGet 1, .globalSet 10, .i32Const 0, .ret] [],
             .globalGet 11, .localSet 15]],
       .localGet 13, .localGet 11, .localGet 2, .localGet 5, .localGet 6,
       .call FuncId.chk_app_check_dom, .i32Eqz,
       .ifElse .empty [.localGet 1, .globalSet 10, .i32Const 0, .ret] [],
       .localGet 10, .call FuncId.chk_expr_c, .localSet 10,
       .localGet 5, .i32Const 1, .i32Add, .localSet 5,
       .br 0]
      ⟨locF, gF, mF, []⟩
      (fun c s' => match c with
        | .normal => PWP env [] s' Q | .br 0 => AppArgInv O A0 origRoot spBase s'
        | .br (d + 1) => Q (.br d) s' | .ret => Q .ret s') := by
  apply pwp_globalGet; apply pwp_ifElse
  · intro hNe; rw [hg41F] at hNe; simp at hNe
  · intro _; apply pwp_nil
    have hSpecF := AF.expr_node_spec (locF 10) hfVF
    simp only [hfDF] at hSpecF
    rcases hSpecF with ⟨_, _, hDomVF, hDomDF, _, _, _⟩
    have hDomSzF : sizeOf domExpr < 2 ^ 31 := by
      rw [hfDF] at hfSzF
      have : sizeOf domExpr < sizeOf (VExpr.forallE nm domExpr body bi) := by
        simp [VExpr.forallE.sizeOf_spec]; omega
      omega
    have hBodySzF : sizeOf body < 2 ^ 31 := by
      rw [hfDF] at hfSzF
      have : sizeOf body < sizeOf (VExpr.forallE nm domExpr body bi) := by
        simp [VExpr.forallE.sizeOf_spec]; omega
      omega
    apply pwp_localGet
    refine pwp_call_exprField AF O.hEnv208 decode_spec_208 rfl rfl hfVF (by decide) ?_
    apply pwp_localSet
    apply pwp_localGet; apply pwp_localGet; apply pwp_i32Const; apply pwp_i32Shl; apply pwp_i32Add
    apply pwp_i32Load
    intro aArg heArg _; rw [effectiveAddr_zero] at heArg; cases heArg
    apply pwp_localSet
    let domId := mF.read32 (exprAddr (locF 10) + 8)
    let locD := setAt locF 11 domId
    have hArgSlot : locD 2 + (locD 5 <<< ((2 : UInt32) &&& 31)) =
        locF 2 + UInt32.ofNat ((locF 5).toNat * 4) := by
      simp only [locD, setAt, show (2 == 11) = false by decide, show (5 == 11) = false by decide,
        Bool.false_eq_true, ↓reduceIte]
      apply u32_eq_of_toNat
      rw [wsB_shl2_toNat (by omega), UInt32.toNat_add, ofNat_toNat_lt (by omega)]; omega
    let argId := mF.read32 (locD 2 + (locD 5 <<< ((2 : UInt32) &&& 31)))
    have ⟨hArgVF, hArgDF⟩ : AF.exprValid argId ∧
        AF.denoteExpr argId = args[(locF 5).toNat]'(by have := hArgsF.1; omega) := by
      change AF.exprValid (mF.read32 _) ∧ AF.denoteExpr (mF.read32 _) = _
      rw [hArgSlot]
      exact hArgsF.2.2.2 (locF 5).toNat (by have := hArgsF.1; omega)
    have hArgSzF : sizeOf (AF.denoteExpr argId) < 2 ^ 31 := by
      rw [hArgDF]
      have h1 := sizeOf_mem_mkAppSpine (head := head)
        (List.getElem_mem (l := args) (n := (locF 5).toNat) (by have := hArgsF.1; omega))
      rw [← hRtDF] at h1; omega
    -- Shared tail helper after setting `loc 13 := argTy` with `HasType arg argTy`
    have hTailAdv : ∀ (mT : ByteMem) (gT : Nat → UInt32) (AT : ArenaValid mT gT envV lctx)
        (locT : Nat → UInt32),
        locT 0 = locF 0 → locT 1 = spBase → locT 2 = locF 2 → locT 4 = locF 4 →
        locT 5 = locF 5 → locT 6 = locF 6 → locT 10 = locF 10 → locT 11 = domId →
        gT 6 = g0 6 → gT 10 = locF 2 + (locF 4 <<< ((2 : UInt32) &&& 31)) → gT 41 = 0 →
        ArenaMono AF AT → O.inv AT → workStackBAgree mF mT →
        AT.exprValid (locT 13) →
        HasType envV lctx (args[(locF 5).toNat]'(by have := hArgsF.1; omega)) (AT.denoteExpr (locT 13)) →
        PWP env
          [.localGet 13, .localGet 11, .localGet 2, .localGet 5, .localGet 6,
           .call FuncId.chk_app_check_dom, .i32Eqz,
           .ifElse .empty [.localGet 1, .globalSet 10, .i32Const 0, .ret] [],
           .localGet 10, .call FuncId.chk_expr_c, .localSet 10,
           .localGet 5, .i32Const 1, .i32Add, .localSet 5,
           .br 0]
          ⟨locT, gT, mT, []⟩
          (fun c s' => match c with
            | .normal => PWP env [] s' Q | .br 0 => AppArgInv O A0 origRoot spBase s'
            | .br (d + 1) => Q (.br d) s' | .ret => Q .ret s') := by
      intro mT gT AT locT ht0 ht1 ht2 ht4 ht5 ht6 ht10 ht11 hg6T hg10T hg41T
        hMT hIT hWsBT h13V h13Ty
      refine app_step_advance_pwp O A0 (A := AT) (frames := frames) (head := head) (args := args)
        (nm := nm) (body := body) (bi := bi)
        ht1 hBaseLo hg6T hg41T (by rw [ht2]; exact hSpLo) (by rw [ht2, ht4]; exact hSpHi)
        (by rw [ht2, ht4]; exact hg10T) (by rw [ht5, ht6]; exact hjiF) (by rw [ht5, ht4]; exact hiLt)
        (ArenaMono.trans hMF hMT) hIT
        (by rw [ht0, ht2]; exact hFrF.of_mono_slice hMT (memSliceAgree_of_wsB hWsBT hBaseLo (by omega)))
        (by rw [ht0]; exact (hMT.1 _ hRtVF).1) (by rw [ht0, (hMT.1 _ hRtVF).2]; exact hRtSzF)
        (by rw [ht0, (hMT.1 _ hRtVF).2]; exact hRtDF)
        (by rw [ht2, ht4]; exact ArgsValid.of_mono_wsB hMT hWsBT hSpLo hSpHi hArgsF) hArgsCl
        (by rw [ht10]; exact (hMT.1 _ hfVF).1) (by rw [ht10, (hMT.1 _ hfVF).2]; exact hfSzF)
        (by rw [ht10, ht11, (hMT.1 _ hfVF).2, (hMT.1 _ hDomVF).2, hDomDF]; exact hfDF)
        (by rw [ht11]; exact (hMT.1 _ hDomVF).1) (by rw [ht11, (hMT.1 _ hDomVF).2, hDomDF]; exact hDomSzF)
        h13V (by rw [ht5, ht6, ht10, (hMT.1 _ hfVF).2]; exact hTyF)
        (by simpa [ht5] using h13Ty)
        (fun st h => h) hRet0
    -- Dispatch on `tag(arg) == 4`
    apply pwp_localGet
    simp only [setAt, beq_self_eq_true, ↓reduceIte]
    refine pwp_call_exprField AF O.hEnv206 decode_spec_206 rfl rfl hArgVF (by decide) ?_
    apply pwp_i32Const; apply pwp_i32Eq
    apply pwp_ifElse
    · -- `tag(arg) == 4`: `cache_lookup`, miss -> `app_frame_push_pwp` (`br 3`), hit -> `hTailAdv`!
      intro _
      apply pwp_localGet
      simp only [setAt, beq_self_eq_true, ↓reduceIte]
      obtain ⟨spL, bL, hspL, hbL, hpL, hrL, hPwpL⟩ := O.cacheLookup_pwp AF hIF argId hArgVF
      refine pwp_call (stack := [argId]) (args := [argId]) (rest := []) hspL hbL (by rw [hpL]; rfl) ?_
      refine hPwpL.weaken (fun cL stL hL hccL resL hresL => ?_)
      obtain ⟨rL, rfl⟩ := takeResults_one_eq (by simpa [hrL] using hresL)
      obtain ⟨hMemL, hGlobL, hHitL⟩ := hL hccL rL (by simpa [hrL] using hresL)
      rw [hMemL, hGlobL]
      apply pwp_localSet; apply pwp_localGet; apply pwp_i32Eqz
      apply pwp_ifElse
      · intro _
        refine app_frame_push_pwp O A0 (A := AF) (frames := frames) (head := head) (args := args)
          (nm := nm) (body := body) (bi := bi)
          (by simp [setAt, locD, hl1]) hg6F hg41F
          (by simp [setAt, locD]; exact hSpLo) (by simp [setAt, locD]; exact hSpHi)
          (by simp [setAt, locD]; exact hg10F)
          (by simp [setAt, locD]; exact hjiF) (by simp [setAt, locD]; exact hiLt)
          hMF hIF (by simp [setAt, locD]; exact hFrF)
          (by simp [setAt, locD]; exact hRtVF) (by simp [setAt, locD]; exact hRtSzF)
          (by simp [setAt, locD]; exact hRtDF)
          (by simp [setAt, locD]; exact hArgsF) hArgsCl
          (by simp [setAt, locD]; exact hfVF) (by simp [setAt, locD]; exact hfSzF)
          (by simp [setAt, locD, hDomDF]; exact hfDF)
          (by simp [setAt, locD]; exact hDomVF) (by simp [setAt, locD, hDomDF]; exact hDomSzF)
          (by simp [setAt, locD]; exact hTyF)
          (by simp [setAt, locD]; exact hArgVF)
          (by simp only [setAt, show (5 == 13) = false by decide, show (5 == 12) = false by decide,
                show (5 == 11) = false by decide, show (12 == 13) = false by decide,
                Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, locD]; exact hArgDF)
          (by simp [setAt, locD]; exact hArgSzF)
          (fun st h => hOuter st h) hRet0
      · intro hHitNe
        have hrLNe : rL ≠ 0 := by
          simp only [setAt, beq_self_eq_true, ↓reduceIte, boolToU32] at hHitNe
          intro h; subst h; simp at hHitNe
        obtain ⟨hrLV, hrLTy⟩ := hHitL hrLNe
        apply pwp_nil; apply pwp_nil
        exact hTailAdv mF gF AF (setAt (setAt locD 12 argId) 13 rL)
          (by simp [setAt, locD]) (by simp [setAt, locD, hl1])
          (by simp [setAt, locD]) (by simp [setAt, locD]) (by simp [setAt, locD])
          (by simp [setAt, locD]) (by simp [setAt, locD]) (by simp [setAt, locD])
          hg6F hg10F hg41F (ArenaMono.refl AF) hIF (fun _ _ _ => rfl)
          (by simp [setAt]; exact hrLV) (by simp [setAt]; rw [← hArgDF]; exact hrLTy)
    · -- `tag(arg) ≠ 4`: check `tag(arg) == 5 ∧ tag(dom) == 6` vs fallback `infer_type(arg)`
      intro _
      apply pwp_localGet
      simp only [setAt, beq_self_eq_true, ↓reduceIte]
      refine pwp_call_exprField AF O.hEnv206 decode_spec_206 rfl rfl hArgVF (by decide) ?_
      apply pwp_i32Const; apply pwp_i32Eq
      apply pwp_localGet
      simp only [setAt, show (11 == 12) = false by decide, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, locD]
      refine pwp_call_exprField AF O.hEnv206 decode_spec_206 rfl rfl hDomVF (by decide) ?_
      apply pwp_i32Const; apply pwp_i32Eq; apply pwp_i32And
      apply pwp_ifElse
      · -- `tag(arg) == 5 ∧ tag(dom) == 6`: `cache_lookup`, miss -> `chk_check_type` + advance (`br 3`)!
        intro _
        apply pwp_localGet
        simp only [setAt, beq_self_eq_true, ↓reduceIte]
        obtain ⟨spL, bL, hspL, hbL, hpL, hrL, hPwpL⟩ := O.cacheLookup_pwp AF hIF argId hArgVF
        refine pwp_call (stack := [argId]) (args := [argId]) (rest := []) hspL hbL (by rw [hpL]; rfl) ?_
        refine hPwpL.weaken (fun cL stL hL hccL resL hresL => ?_)
        obtain ⟨rL, rfl⟩ := takeResults_one_eq (by simpa [hrL] using hresL)
        obtain ⟨hMemL, hGlobL, hHitL⟩ := hL hccL rL (by simpa [hrL] using hresL)
        rw [hMemL, hGlobL]
        apply pwp_localSet; apply pwp_localGet; apply pwp_i32Eqz
        apply pwp_ifElse
        · intro _
          have hAfterDom : ∀ (mD : ByteMem) (gD : Nat → UInt32) (AD : ArenaValid mD gD envV lctx)
              (locD2 : Nat → UInt32) {Q' : CtrlPred},
              locD2 0 = locF 0 → locD2 1 = spBase → locD2 2 = locF 2 → locD2 4 = locF 4 →
              locD2 5 = locF 5 → locD2 6 = locF 6 → locD2 10 = locF 10 → locD2 12 = argId →
              gD 6 = g0 6 → gD 10 = locF 2 + (locF 4 <<< ((2 : UInt32) &&& 31)) → gD 41 = 0 →
              ArenaMono AF AD → O.inv AD → workStackBAgree mF mD →
              AD.exprValid (locD2 11) →
              AD.denoteExpr (locD2 11) =
                VExpr.instantiateRevClosed ((args.drop (locF 6).toNat).take ((locF 5).toNat - (locF 6).toNat)) 0
                  domExpr →
              (∀ st, AppArgInv O A0 origRoot spBase st → Q' (.br 3) st) →
              (∀ st, takeResults 1 st.stack = some [0] → Q' .ret st) →
              PWP env
                [.localGet 12, .localGet 11, .call FuncId.chk_check_type, .i32Eqz,
                 .ifElse .empty [.localGet 1, .globalSet 10, .i32Const 0, .ret] [],
                 .globalGet 11, .localSet 15,
                 .localGet 10, .call FuncId.chk_expr_c, .localSet 10,
                 .localGet 5, .i32Const 1, .i32Add, .localSet 5,
                 .br 3]
                ⟨locD2, gD, mD, []⟩ Q' := by
            intro mD gD AD locD2 Q' hd0 hd1 hd2 hd4 hd5 hd6 hd10 hd12 hg6D hg10D hg41D
              hMD hID hWsBD h11V h11D hBr3' hRet0'
            apply pwp_localGet; apply pwp_localGet
            obtain ⟨spCT, bCT, hspCT, hbCT, hpCT, hrCT, hPwpCT⟩ :=
              O.checkType_pwp AD hID (locD2 12) (locD2 11) (by rw [hd12]; exact (hMD.1 _ hArgVF).1) h11V
            refine pwp_call (stack := [locD2 11, locD2 12]) (args := [locD2 12, locD2 11]) (rest := [])
              hspCT hbCT (by rw [hpCT]; rfl) ?_
            refine hPwpCT.weaken (fun cCT stCT hCT hccCT resCT hresCT => ?_)
            obtain ⟨rCT, rfl⟩ := takeResults_one_eq (by simpa [hrCT] using hresCT)
            obtain ⟨_, hWsBCT, hG6CT, hG10CT, hG41CT, hCTSound⟩ := hCT hccCT rCT (by simpa [hrCT] using hresCT)
            apply pwp_i32Eqz; apply pwp_ifElse
            · intro _
              apply pwp_localGet; apply pwp_globalSet; apply pwp_i32Const; apply pwp_ret
              exact hRet0' _ (by simp [takeResults])
            · intro hCTOk
              have hrCTNe : rCT ≠ 0 := by
                simp only [boolToU32] at hCTOk; intro h; subst h; simp at hCTOk
              obtain ⟨ACT, hMCT, hICT, hArgHasTy⟩ := hCTSound hrCTNe
              have hWsBFCT : workStackBAgree mF stCT.mem :=
                fun x h1 h2 => (hWsBCT x h1 h2).trans (hWsBD x h1 h2)
              have hMFCT : ArenaMono AF ACT := ArenaMono.trans hMD hMCT
              apply pwp_nil; apply pwp_globalGet; apply pwp_localSet
              apply pwp_localGet
              have hloc10 : setAt locD2 15 (stCT.globals 11) 10 = locF 10 := by simp [setAt, hd10]
              rw [hloc10]
              refine pwp_call_exprField ACT O.hEnv209 decode_spec_209 rfl rfl (hMFCT.1 _ hfVF).1 (by decide) ?_
              apply pwp_localSet; apply pwp_localGet; apply pwp_i32Const; apply pwp_i32Add; apply pwp_localSet
              apply pwp_br
              have hSpecCT := ACT.expr_node_spec (locF 10) (hMFCT.1 _ hfVF).1
              have hfDCT : ACT.denoteExpr (locF 10) = .forallE nm domExpr body bi := (hMFCT.1 _ hfVF).2.trans hfDF
              simp only [hfDCT] at hSpecCT
              rcases hSpecCT with ⟨_, _, _, _, hBodyVCT, hBodyDCT, _⟩
              let batch := (args.drop (locF 6).toNat).take ((locF 5).toNat - (locF 6).toNat)
              have hBatchCl : ∀ x ∈ batch, x.looseBVarRange = 0 := fun x hx =>
                hArgsCl x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
              have hLen := hArgsF.1
              have hArgCl : (args[(locF 5).toNat]'(by omega)).looseBVarRange = 0 :=
                hArgsCl _ (List.getElem_mem _)
              rw [hd12, (hMD.1 _ hArgVF).2, hArgDF, h11D] at hArgHasTy
              rw [hfDF] at hTyF
              have hStep := HasType.app_batch_step hBatchCl hArgCl hTyF hArgHasTy
              have hi1Nat : (locF 5 + 1).toNat = (locF 5).toNat + 1 := by
                rw [UInt32.toNat_add]; have : (1 : UInt32).toNat = 1 := rfl; rw [this]; omega
              have hTakeSucc : args.take ((locF 5).toNat + 1) =
                  args.take (locF 5).toNat ++ [args[(locF 5).toNat]'(by omega)] := by
                rw [List.take_succ_eq_append_getElem (by omega)]
              have hBatchSucc : (args.drop (locF 6).toNat).take ((locF 5).toNat + 1 - (locF 6).toNat) =
                  batch ++ [args[(locF 5).toNat]'(by omega)] := by
                have hsub : (locF 5).toNat + 1 - (locF 6).toNat = ((locF 5).toNat - (locF 6).toNat) + 1 := by omega
                rw [hsub, List.take_succ_eq_append_getElem (by simp [hLen]; omega)]
                simp [batch, List.getElem_drop, show (locF 6).toNat + ((locF 5).toNat - (locF 6).toNat) = (locF 5).toNat by omega]
              apply hBr3'
              refine ⟨rfl, by simp [setAt, hd1], hG6CT.trans hg6D, hG41CT.trans hg41D,
                ACT, ArenaMono.trans hMF hMFCT, hICT,
                by simp [setAt, hd2]; exact hSpLo, by simp [setAt, hd2, hd4]; exact hSpHi,
                by simp [setAt, hd2, hd4, hG10CT, hg10D],
                by simp [setAt, hd5, hd6, hi1Nat]; omega, by simp [setAt, hd4, hd5, hi1Nat]; omega,
                by simp [setAt, hd0]; exact (hMFCT.1 _ hRtVF).1,
                by simp [setAt, hd0, (hMFCT.1 _ hRtVF).2]; exact hRtSzF,
                by simp [setAt]; exact hBodyVCT,
                by simp [setAt, hBodyDCT]; exact hBodySzF,
                frames, head, args,
                by simp [setAt, hd0, hd2]; exact hFrF.of_mono_slice hMFCT (memSliceAgree_of_wsB hWsBFCT hBaseLo (by omega)),
                by simp [setAt, hd0, (hMFCT.1 _ hRtVF).2, hRtDF],
                by simp [setAt, hd2, hd4]; exact ArgsValid.of_mono_wsB hMFCT hWsBFCT hSpLo hSpHi hArgsF,
                hArgsCl, ?_⟩
              simp only [setAt, show (5 == 10) = false by decide, show (5 == 15) = false by decide,
                show (6 == 5) = false by decide, show (6 == 10) = false by decide, show (6 == 15) = false by decide,
                show (10 == 5) = false by decide, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte,
                hd5, hd6, hi1Nat, hBodyDCT, hTakeSucc, hBatchSucc, mkAppSpine_snoc]
              exact hStep
          -- Optional instantiate `dom` if `i > j ∧ lbr(dom) > 0`
          apply pwp_localGet; apply pwp_localGet; apply pwp_i32GtU
          apply pwp_localGet
          simp only [setAt, show (11 == 13) = false by decide, show (11 == 12) = false by decide,
            Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
          have hDec211 : Decode.decodeBody spec_211.rawBytes = some ⟨0,
              [.i32Const ((0x06800000 : UInt32) + 24), .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]⟩ :=
            decode_spec_211
          refine pwp_call_exprField AF O.hEnv211 hDec211 rfl rfl hDomVF (by decide) ?_
          apply pwp_i32Const; apply pwp_i32GtU; apply pwp_i32And
          apply pwp_ifElse
          · intro _
            apply pwp_localGet; apply pwp_localGet; apply pwp_localGet; apply pwp_i32Const; apply pwp_i32Shl; apply pwp_i32Add
            apply pwp_localGet; apply pwp_localGet; apply pwp_i32Sub; apply pwp_i32Const
            simp only [setAt, show (11 == 13) = false by decide, show (11 == 12) = false by decide,
              show (2 == 13) = false by decide, show (2 == 12) = false by decide, show (2 == 11) = false by decide,
              show (6 == 13) = false by decide, show (6 == 12) = false by decide, show (6 == 11) = false by decide,
              show (5 == 13) = false by decide, show (5 == 12) = false by decide, show (5 == 11) = false by decide,
              Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
            refine pwp_call_inst_rev_closed O AF hIF hDomVF (by rw [hDomDF]; exact hDomSzF)
              hSpLo hSpHi hjiF (by omega) hArgsF ?_
            intro mD gD AD dom' hMD hID hWsBD hG6D hG10D hG41D hdom'V hdom'D
            apply pwp_localSet; apply pwp_nil
            exact hAfterDom mD gD AD (setAt (setAt (setAt locD 12 argId) 13 rL) 11 dom')
              (by simp [setAt, locD]) (by simp [setAt, locD, hl1])
              (by simp [setAt, locD]) (by simp [setAt, locD]) (by simp [setAt, locD])
              (by simp [setAt, locD]) (by simp [setAt, locD]) (by simp [setAt, locD])
              (hG6D.trans hg6F) (hG10D.trans hg10F) (hG41D.trans hg41F) hMD hID hWsBD
              (by simp [setAt]; exact hdom'V) (by simp [setAt, hdom'D, hDomDF])
              (fun st h => h) hRet0
          · intro hSkipDom
            have hDomEq : VExpr.instantiateRevClosed
                ((args.drop (locF 6).toNat).take ((locF 5).toNat - (locF 6).toNat)) 0 domExpr = domExpr := by
              simp only [setAt, show (5 == 13) = false by decide, show (5 == 12) = false by decide,
                show (5 == 11) = false by decide, show (6 == 13) = false by decide,
                show (6 == 12) = false by decide, show (6 == 11) = false by decide,
                Bool.false_eq_true, ↓reduceIte] at hSkipDom
              by_cases h1 : locF 5 > locF 6
              · have hLbr0 : mF.read32 (exprAddr domId + 24) = 0 := by
                  by_cases h2 : mF.read32 (exprAddr domId + 24) > 0
                  · simp [h1, h2, boolToU32, domId] at hSkipDom
                  · apply u32_eq_of_toNat
                    have : ¬ (0 : UInt32).toNat < (mF.read32 (exprAddr domId + 24)).toNat :=
                      fun h => h2 (UInt32.lt_iff_toNat_lt.mpr h)
                    have h0 : (0 : UInt32).toNat = 0 := rfl; omega
                have hLbrNat : domExpr.looseBVarRange ≤ 0 := by
                  rw [← hDomDF, ← AF.expr_lbr_sound domId hDomVF, hLbr0]; exact Nat.le_refl 0
                exact VExpr.instantiateRevClosed_of_lbr_le _ _ 0 hLbrNat
              · have hEqIJ : (locF 5).toNat - (locF 6).toNat = 0 := by
                  have : ¬ (locF 6).toNat < (locF 5).toNat := fun h => h1 (UInt32.lt_iff_toNat_lt.mpr h)
                  omega
                simp [hEqIJ, VExpr.instantiateRevClosed_nil]
            apply pwp_nil
            exact hAfterDom mF gF AF (setAt (setAt locD 12 argId) 13 rL)
              (by simp [setAt, locD]) (by simp [setAt, locD, hl1])
              (by simp [setAt, locD]) (by simp [setAt, locD]) (by simp [setAt, locD])
              (by simp [setAt, locD]) (by simp [setAt, locD]) (by simp [setAt, locD])
              hg6F hg10F hg41F (ArenaMono.refl AF) hIF (fun _ _ _ => rfl)
              (by simp [setAt, locD]; exact hDomVF) (by simp [setAt, locD]; rw [hDomDF, hDomEq])
              (fun st h => h) hRet0
        · intro hHitNe
          have hrLNe : rL ≠ 0 := by
            simp only [setAt, beq_self_eq_true, ↓reduceIte, boolToU32] at hHitNe
            intro h; subst h; simp at hHitNe
          obtain ⟨hrLV, hrLTy⟩ := hHitL hrLNe
          apply pwp_nil; apply pwp_nil; apply pwp_nil
          exact hTailAdv mF gF AF (setAt (setAt locD 12 argId) 13 rL)
            (by simp [setAt, locD]) (by simp [setAt, locD, hl1])
            (by simp [setAt, locD]) (by simp [setAt, locD]) (by simp [setAt, locD])
            (by simp [setAt, locD]) (by simp [setAt, locD]) (by simp [setAt, locD])
            hg6F hg10F hg41F (ArenaMono.refl AF) hIF (fun _ _ _ => rfl)
            (by simp [setAt]; exact hrLV) (by simp [setAt]; rw [← hArgDF]; exact hrLTy)
      · -- General case: call `O.infer_pwp(arg)`, then fall through to `hTailAdv`!
        intro _
        apply pwp_localGet
        simp only [setAt, beq_self_eq_true, ↓reduceIte]
        obtain ⟨spIn, bIn, hspIn, hbIn, hpIn, hrIn, hPwpIn⟩ := O.infer_pwp AF hIF argId hArgVF
        refine pwp_call (stack := [argId]) (args := [argId]) (rest := []) hspIn hbIn (by rw [hpIn]; rfl) ?_
        refine hPwpIn.weaken (fun cIn stIn hIn hccIn resIn hresIn => ?_)
        obtain ⟨rIn, rfl⟩ := takeResults_one_eq (by simpa [hrIn] using hresIn)
        obtain ⟨_, hWsBIn, hG6In, hG10In, hG41In, hInSound⟩ := hIn hccIn rIn (by simpa [hrIn] using hresIn)
        apply pwp_localSet; apply pwp_localGet; apply pwp_i32Eqz
        apply pwp_ifElse
        · intro _
          apply pwp_localGet; apply pwp_globalSet; apply pwp_i32Const; apply pwp_ret
          exact hRet0 _ (by simp [takeResults])
        · intro hInOk
          have hrInNe : rIn ≠ 0 := by
            simp only [setAt, beq_self_eq_true, ↓reduceIte, boolToU32] at hInOk
            intro h; subst h; simp at hInOk
          obtain ⟨AIn, hMIn, hIIn, hrInV, _, hrInTy⟩ := hInSound hrInNe
          apply pwp_nil; apply pwp_globalGet; apply pwp_localSet
          apply pwp_nil; apply pwp_nil
          exact hTailAdv stIn.mem stIn.globals AIn (setAt (setAt (setAt locD 12 argId) 13 rIn) 15 (stIn.globals 11))
            (by simp [setAt, locD]) (by simp [setAt, locD, hl1])
            (by simp [setAt, locD]) (by simp [setAt, locD]) (by simp [setAt, locD])
            (by simp [setAt, locD]) (by simp [setAt, locD]) (by simp [setAt, locD])
            (hG6In.trans hg6F) (hG10In.trans hg10F) (hG41In.trans hg41F)
            hMIn hIIn hWsBIn (by simp [setAt]; exact hrInV)
            (by simp [setAt]; rw [← hArgDF]; exact hrInTy)

end Proofs.InferAppBinder
