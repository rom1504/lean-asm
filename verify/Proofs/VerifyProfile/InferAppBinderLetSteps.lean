import Proofs.VerifyProfile.InferVerifyKnotAux

/-!
  `Proofs.VerifyProfile.InferAppBinderLetSteps` — Wave 28 Track A1:
  Closes the final 3 open recursive steps on real **`GeneratedVerify.verifyKernelEnv`**
  (`v_step_infer_app` / `spec_234`, `v_step_infer_binder` / `spec_240`, `v_step_infer_let` / `spec_243`),
  bringing `GeneratedVerify.verifyKernelEnv` to **16/16 mutually recursive Core DTT steps closed
  (0 open recursive steps!)**.
-/

namespace Proofs.VerifyProfile

open Wasm Wasm.Hoare Kernel Spec Generated.All Generated.Vertical Generated.Decoded
open Proofs.VerticalCore Proofs.VerticalLeaf Proofs.DeclAlloc Proofs.VerticalF2 Proofs.VerticalF3
open Proofs.CoreDttSound Proofs.WhnfDefEqSound
open Proofs.InferAppBinder (ArenaMono chkInferAppInstrs chkInferBinderInstrs)

/-- **Discharged Step #14 (`$chk_infer_app`, `spec_234`)** directly on `GeneratedVerify.verifyKernelEnv`! -/
theorem v_step_infer_app {env : VEnv} {Inv : KnotInv env} {n : Nat}
    (aux : VerifyKnotAuxOps env Inv) (ih : VerifyKnotState env Inv n) :
    ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ e, A.exprValid e → InferReady0 g (A.denoteExpr e) →
      PWPn GeneratedVerify.verifyKernelEnv (n + 1) chkInferAppInstrs ⟨initLocals [e], g, m, []⟩ (InferPost Inv A e) := by
  intro m0 g0 lctx A0 hInv0 e heV heR
  let ka := verifyKernelEnv_satisfies_knotAuxBytecodeEnv
  let O : Proofs.InferAppBinder.AppOpsN GeneratedVerify.verifyKernelEnv env lctx n :=
    { spFloor := g0 10, hFloorLo := heR.2.2.1
      hEnv80 := ka.h80, hEnv130 := ka.h130, hEnv131 := ka.h131, hEnv132 := ka.h132,
      hEnv206 := v_h206, hEnv207 := v_h207, hEnv208 := ka.h208, hEnv209 := ka.h209,
      hEnv211 := ka.h211, hEnv233 := ka.h233, hEnv237 := v_h237,
      inv := fun A => Inv A ∧ KnotFrameCore A0 A
      inv_wsB := fun A hsz hg hmem ⟨hI, hC⟩ =>
        have hmem0 : ∀ x : UInt32, (x.toNat < 0x3B000000 ∨ 0x3C000000 ≤ x.toNat) → _ = _ :=
          fun x hx => hmem x (Or.elim hx (fun h => Or.inl (by have := heR.2.2.1; omega)) Or.inr)
        ⟨aux.inv_wsB A hsz hg hmem0 hI, KnotFrameCore.trans hC (v_knotFrameCore_of_wsB A hsz hg hmem0)⟩
      substCtor := fun m g roB roL => aux.substCtor A0 0 lctx m g roB roL
      substCtor_init := fun A roB roL ⟨hI, hC⟩ => aux.substCtor_init A0 0 A roB roL hI hC (fun _ h1 h2 => by omega) (Nat.zero_le _)
      substCtor_out := fun A1 roB roL hC1 => by
        obtain ⟨hI1, hC1', _, _, hws1, hg6, hg10, hg41⟩ := aux.substCtor_out A0 0 A1 roB roL hC1
        exact ⟨⟨hI1, hC1'⟩, hws1, hg6, hg10, hg41⟩
      freshEpoch := fun A ⟨hI, _⟩ => aux.freshEpoch A hI
      hasType_sort := aux.hasType_sort, forall_dom_sort := aux.forall_dom_sort, whnf_type_sort := aux.whnf_type_sort
      setError_pwp := fun m g a b c =>
        ⟨spec_4, ⟨0, Proofs.DeclAlloc.setErrorInstrs⟩, v_h4, v_dec_4', rfl, rfl,
          (set_error_pwp_verifyKernelEnv m g a b c).weaken (fun _ _ h hok => (h hok).1)⟩
      statInc_pwp := fun A ⟨hI, hC⟩ idx hidx =>
        ⟨spec_7, ⟨0, [.localGet 0, .localGet 0, .i32Load 2 0, .i32Const 1, .i32Add, .i32Store 2 0]⟩,
          v_h7, v_dec_7', rfl, rfl,
          (stat_inc_pwp_knotFrame_verify A (by omega)).weaken (fun _ _ h hok => by
            obtain ⟨hstk, hg, hdisj, A1, hKF⟩ := h hok
            exact ⟨hstk, hg, hKF.2.1, hdisj, A1, hKF.1, aux.statInc_inv A hI idx hidx hg A1 hKF hdisj, KnotFrameCore.trans hC hKF.toCore⟩)⟩
      r2CtxGet_pwp := fun m g => by
        obtain ⟨sp, bd, h1, h2, h3, h4, hP⟩ := r2CtxGet_pwp_real subInferHelperEnv_verifyKernelEnv m g
        exact ⟨sp, bd, h1, h2, h3, h4, hP.weaken (fun _ _ h hok r hr => let ⟨_, hm, hg⟩ := h hok r hr; ⟨hm, hg⟩)⟩
      r2CtxFor_pwp := fun m g e1 => by
        obtain ⟨sp, bd, h1, h2, h3, h4, hP⟩ := r2CtxFor_pwp_real subInferHelperEnv_verifyKernelEnv m g e1
        exact ⟨sp, bd, h1, h2, h3, h4, hP.weaken (fun _ _ h hok r hr => let ⟨_, hm, hg⟩ := h hok r hr; ⟨hm, hg⟩)⟩
      cacheGet_pwp := fun A ⟨hI, _⟩ e1 ctx he1 => by
        obtain ⟨sp, bd, h1, h2, h3, h4, hP⟩ := aux.cacheGet_pwp A hI e1 ctx he1
        exact ⟨sp, bd, h1, h2, h3, h4, hP.weaken (fun _ _ h hok r hr => by
          obtain ⟨hm, hg, hHit⟩ := h hok r hr
          exact ⟨hm, hg, fun hne => let ⟨hv, ht⟩ := hHit hne; ⟨hv, by have := (aux.inv_expr_ready_bounds A hI r hv).1; omega, ht⟩⟩)⟩
      cacheLookup_pwp := fun A ⟨hI, _⟩ e1 he1 => aux.cacheLookup_pwp A hI e1 he1
      cachePut_pwp := fun A ⟨hI, hC⟩ e1 ctx ty he1 hty hHas => by
        obtain ⟨sp, bd, h1, h2, h3, h4, hP⟩ := aux.cachePut_pwp A hI e1 ctx ty he1 hty hHas
        exact ⟨sp, bd, h1, h2, h3, h4, hP.weaken (fun _ _ h hok => by
          obtain ⟨hstk, hg, A1, hKF, hI1⟩ := h hok
          exact ⟨hstk, hKF.2.1, hKF.2.2.2.2.2.2.2.2.2.1, hg, A1, hKF.1, hI1, KnotFrameCore.trans hC hKF.toCore⟩)⟩
      instEq_pwp := fun A ⟨hI, _⟩ => aux.instEq_pwp A hI
      infer_pwpn := fun A ⟨hI, hC⟩ e1 he1 hCl hSz hSpLo hSpHi hG6 _ hFr =>
        ⟨spec_244, ⟨9, Proofs.KernelWitness.ast_244⟩, v_h244, Proofs.KernelWitness.dec_244, rfl, rfl,
          (ih.inferType A hI e1 he1 ⟨hCl, hSz, hSpLo, hSpHi, hG6, hC.2.2.2.2.1.trans heR.2.2.2.2.2.1, hFr⟩ _ Proofs.KernelWitness.dec_244).weaken
            (fun _ _ h hok ty hty hne => by
              obtain ⟨A1, hKF, hI1, htyV, hHas⟩ := h hok ty hty hne
              exact ⟨hKF.2.1, hKF.2.2.2.2.2.2.2.2.2.1, hKF.2.2.2.1, hKF.2.2.2.2.1, hKF.2.2.2.2.2.2.1,
                A1, hKF.1, ⟨hI1, KnotFrameCore.trans hC hKF.toCore⟩, htyV,
                by have := (aux.inv_expr_ready_bounds A1 hI1 ty htyV).1; omega, hHas⟩)⟩
      whnf_pwpn := fun A ⟨hI, hC⟩ e1 he1 =>
        ⟨spec_187, ⟨0, Proofs.WhnfDefEqSound.whnfInstrs⟩, v_h187, v_dec_187', rfl, rfl,
          (ih.whnf A hI e1 he1).weaken (fun _ _ h hok r hr => by
            obtain ⟨A1, hKF, hI1, hrV, hDeq⟩ := h hok r hr
            exact ⟨hKF.2.1, hKF.2.2.2.2.2.2.2.2.2.1, hKF.2.2.2.1, hKF.2.2.2.2.1, hKF.2.2.2.2.2.2.1,
              A1, hKF.1, ⟨hI1, KnotFrameCore.trans hC hKF.toCore⟩, hrV,
              by have := (aux.inv_expr_ready_bounds A1 hI1 r hrV).1; omega, hDeq⟩)⟩
      checkType_pwpn := fun A ⟨hI, hC⟩ e1 ty he1 hty => by
        obtain ⟨sp, bd, h1, h2, h3, h4, hP⟩ := aux.checkType_pwpn n ih A hI e1 ty he1 hty
        exact ⟨sp, bd, h1, h2, h3, h4, hP.weaken (fun _ _ h hok r hr hne => by
          obtain ⟨A1, hKF, hI1, hHas⟩ := h hok r hr hne
          exact ⟨hKF.2.1, hKF.2.2.2.2.2.2.2.2.2.1, hKF.2.2.2.1, hKF.2.2.2.2.1, hKF.2.2.2.2.2.2.1,
            A1, hKF.1, ⟨hI1, KnotFrameCore.trans hC hKF.toCore⟩, hHas⟩)⟩
      reqDefEqTy_pwpn := fun A ⟨hI, hC⟩ t1 t2 ht1 ht2 =>
        (ih.reqDefEqTy A hI t1 t2 ht1 ht2).weaken (fun _ _ h hok r hr hne => by
          obtain ⟨A1, hKF, hI1, hDeq⟩ := h hok r hr hne
          exact ⟨hKF.2.1, hKF.2.2.2.2.2.2.2.2.2.1, hKF.2.2.2.1, hKF.2.2.2.2.1, hKF.2.2.2.2.2.2.1,
            A1, hKF.1, ⟨hI1, KnotFrameCore.trans hC hKF.toCore⟩, hDeq⟩) }
  exact (Proofs.InferAppBinder.chk_infer_app_pwpn O A0 e rfl ⟨hInv0, KnotFrameCore.refl A0⟩ heV
    heR.1 heR.2.1 heR.2.2.2.2.1 heR.2.2.2.2.2.1 heR.2.2.1 (by have := heR.2.2.2.1; omega) heR.2.2.2.2.2.2).weaken
    (fun _ _ h hok ty hty hne => by
      obtain ⟨hg10, hg6, hg41, hwsB, A1, _, ⟨hI1, hC1⟩, htyV, hHas⟩ := h hok ty hty hne
      exact ⟨A1, KnotFrame.ofCore hC1 hg6 hg10 hwsB, hI1, htyV, hHas⟩)

/-- **Discharged Step #15 (`$chk_infer_binder`, `spec_240`)** directly on `GeneratedVerify.verifyKernelEnv`! -/
theorem v_step_infer_binder {env : VEnv} {Inv : KnotInv env} {n : Nat}
    (aux : VerifyKnotAuxOps env Inv) (ih : VerifyKnotState env Inv n) :
    ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ e isForall, A.exprValid e → InferReady g (A.denoteExpr e) →
      PWPn GeneratedVerify.verifyKernelEnv (n + 1) chkInferBinderInstrs ⟨initLocals [e, isForall], g, m, []⟩ (InferPost Inv A e) := by
  intro m0 g0 lctx0 A0 hInv0 e isF heV heR
  let ka := verifyKernelEnv_satisfies_knotAuxBytecodeEnv
  let BInv : ∀ {m g lctx}, ArenaValid m g env lctx → Prop :=
    fun {m g _} A => Inv A ∧ KnotFrameCore A0 A ∧ memAgreeOn m0 m 0x3B000000 (g0 10).toNat ∧ (g0 10).toNat ≤ (g 10).toNat
  let O : Proofs.InferAppBinder.BinderOpsN GeneratedVerify.verifyKernelEnv env n :=
    { spFloor := g0 10, hFloorLo := heR.2.2.1
      hEnv80 := ka.h80, hEnv118 := ka.h118, hEnv120 := ka.h120,
      hEnv130 := ka.h130, hEnv131 := ka.h131, hEnv132 := ka.h132, hEnv135 := ka.h135, hEnv136 := ka.h136,
      hEnv206 := v_h206, hEnv207 := v_h207, hEnv208 := ka.h208, hEnv209 := ka.h209,
      hEnv210 := ka.h210, hEnv211 := ka.h211, hEnv226 := v_h226, hEnv235 := v_h235, hEnv236 := ka.h236, hEnv239 := ka.h239,
      inv := BInv
      inv_wsB := fun A hsz hg hg10 hmem ⟨hI, hC, hAg, _⟩ =>
        have hmem0 : ∀ x : UInt32, (x.toNat < 0x3B000000 ∨ 0x3C000000 ≤ x.toNat) → _ = _ :=
          fun x hx => hmem x (Or.elim hx (fun h => Or.inl (by have := heR.2.2.1; omega)) Or.inr)
        ⟨aux.inv_wsB A hsz hg hmem0 hI, KnotFrameCore.trans hC (v_knotFrameCore_of_wsB A hsz hg hmem0),
          memAgreeOn_trans hAg (fun x _ hx2 => (hmem x (Or.inl hx2)).symm), hg10⟩
      substCtor := fun lctx m g roB roL => aux.substCtor A0 (g0 10).toNat lctx m g roB roL
      substCtor_init := fun A roB roL ⟨hI, hC, hAg, hSp⟩ => aux.substCtor_init A0 (g0 10).toNat A roB roL hI hC hAg hSp
      substCtor_out := fun A1 roB roL hC1 => by
        obtain ⟨hI1, hC1', hAg1, hSp1, hws1, hg6, hg10, hg41⟩ := aux.substCtor_out A0 (g0 10).toNat A1 roB roL hC1
        exact ⟨⟨hI1, hC1', hAg1, hSp1⟩, hws1, hg6, hg10, hg41⟩
      freshEpoch := fun A ⟨hI, _, _, _⟩ => aux.freshEpoch A hI
      setError_pwp := fun m g a b c =>
        ⟨spec_4, ⟨0, Proofs.DeclAlloc.setErrorInstrs⟩, v_h4, v_dec_4', rfl, rfl, set_error_pwp_verifyKernelEnv m g a b c⟩
      r2CtxGet_pwp := fun m g => by
        obtain ⟨sp, bd, h1, h2, h3, h4, hP⟩ := r2CtxGet_pwp_real subInferHelperEnv_verifyKernelEnv m g
        exact ⟨sp, bd, h1, h2, h3, h4, hP.weaken (fun _ _ h hok r hr => let ⟨_, hm, hg⟩ := h hok r hr; ⟨hm, hg⟩)⟩
      lctxPush_pwp := fun A ⟨hI, hC, hAg, hSp⟩ nm ty val bi hty hval0 => by
        subst hval0
        obtain ⟨sp, bd, h1, h2, h3, h4, hP⟩ := aux.lctxPush_pwp A hI nm ty bi hty
        exact ⟨sp, bd, h1, h2, h3, h4, hP.weaken (fun _ _ h hok r hr => by
          obtain ⟨hsz, hws, hg10, hg41, hOk⟩ := h hok r hr
          exact ⟨hsz, hws, hg10, hg41, fun hne => by
            obtain ⟨hr1, hg6, hlt, hfr, A1, hC1, hI1⟩ := hOk hne
            exact ⟨hr1, hg6, hlt, hfr, A1, hC1.1, hI1, KnotFrameCore.trans hC hC1,
              memAgreeOn_trans hAg (fun x hx1 hx2 => hws x hx1 (by omega)), by rw [hg10]; exact hSp⟩⟩)⟩
      mkFVar_pwp := fun A ⟨hI, hC, hAg, hSp⟩ fid => by
        obtain ⟨sp, bd, h1, h2, h3, h4, hP⟩ := aux.mkFVar_pwp A hI fid
        exact ⟨sp, bd, h1, h2, h3, h4, hP.weaken (fun _ _ h hok r hr => by
          obtain ⟨A1, hKF, hI1, hrV, hrD⟩ := h hok r hr
          exact ⟨hKF.2.1, hKF.2.2.2.2.2.2.2.2.2.1, hKF.2.2.2.1, hKF.2.2.2.2.1, hKF.2.2.2.2.2.2.1,
            A1, hKF.1, ⟨hI1, KnotFrameCore.trans hC hKF.toCore,
              memAgreeOn_trans hAg (fun x hx1 hx2 => hKF.2.2.2.2.2.2.2.2.2.1 x hx1 (by omega)), by rw [hKF.2.2.2.2.1]; exact hSp⟩, hrV, hrD⟩)⟩
      mkSort_pwp := fun A ⟨hI, hC, hAg, hSp⟩ u hu => by
        obtain ⟨sp, bd, h1, h2, h3, h4, hP⟩ := aux.mkSort_pwp A hI u hu
        exact ⟨sp, bd, h1, h2, h3, h4, hP.weaken (fun _ _ h hok r hr => by
          obtain ⟨A1, hKF, hI1, hrV, hrD⟩ := h hok r hr
          exact ⟨hKF.2.1, hKF.2.2.2.2.2.2.2.2.2.1, hKF.2.2.2.1, hKF.2.2.2.2.1, hKF.2.2.2.2.2.2.1,
            A1, hKF.1, ⟨hI1, KnotFrameCore.trans hC hKF.toCore,
              memAgreeOn_trans hAg (fun x hx1 hx2 => hKF.2.2.2.2.2.2.2.2.2.1 x hx1 (by omega)), by rw [hKF.2.2.2.2.1]; exact hSp⟩, hrV, hrD⟩)⟩
      mkForall_pwp := fun A ⟨hI, hC, hAg, hSp⟩ nm dom bd bi hdom hbd => by
        obtain ⟨sp, bd', h1, h2, h3, h4, hP⟩ := aux.mkForall_pwp A hI nm dom bd bi hdom hbd
        exact ⟨sp, bd', h1, h2, h3, h4, hP.weaken (fun _ _ h hok r hr => by
          obtain ⟨A1, hKF, hI1, hrV, hrD⟩ := h hok r hr
          exact ⟨hKF.2.1, hKF.2.2.2.2.2.2.2.2.2.1, hKF.2.2.2.1, hKF.2.2.2.2.1, hKF.2.2.2.2.2.2.1,
            A1, hKF.1, ⟨hI1, KnotFrameCore.trans hC hKF.toCore,
              memAgreeOn_trans hAg (fun x hx1 hx2 => hKF.2.2.2.2.2.2.2.2.2.1 x hx1 (by omega)), by rw [hKF.2.2.2.2.1]; exact hSp⟩, hrV, hrD⟩)⟩
      lvlSucc_pwp := fun A ⟨hI, hC, hAg, hSp⟩ l hl => by
        obtain ⟨sp, bd, h1, h2, h3, h4, hP⟩ := aux.lvlSucc_pwp A hI l hl
        exact ⟨sp, bd, h1, h2, h3, h4, hP.weaken (fun _ _ h hok r hr => by
          obtain ⟨A1, hKF, hI1, hrV, hrD⟩ := h hok r hr
          exact ⟨hKF.2.1, hKF.2.2.2.2.2.2.2.2.2.1, hKF.2.2.2.1, hKF.2.2.2.2.1, hKF.2.2.2.2.2.2.1,
            A1, hKF.1, ⟨hI1, KnotFrameCore.trans hC hKF.toCore,
              memAgreeOn_trans hAg (fun x hx1 hx2 => hKF.2.2.2.2.2.2.2.2.2.1 x hx1 (by omega)), by rw [hKF.2.2.2.2.1]; exact hSp⟩, hrV, hrD⟩)⟩
      lvlEquiv_pwp := fun A ⟨hI, hC, hAg, hSp⟩ l1 l2 hl1 hl2 => by
        obtain ⟨sp, bd, h1, h2, h3, h4, hP⟩ := aux.lvlEquiv_pwp A hI l1 l2 hl1 hl2
        exact ⟨sp, bd, h1, h2, h3, h4, hP.weaken (fun _ _ h hok r hr => by
          obtain ⟨A1, hKF, hI1, hEqv⟩ := h hok r hr
          exact ⟨hKF.2.1, hKF.2.2.2.2.2.2.2.2.2.1, hKF.2.2.2.1, hKF.2.2.2.2.1, hKF.2.2.2.2.2.2.1,
            A1, hKF.1, ⟨hI1, KnotFrameCore.trans hC hKF.toCore,
              memAgreeOn_trans hAg (fun x hx1 hx2 => hKF.2.2.2.2.2.2.2.2.2.1 x hx1 (by omega)), by rw [hKF.2.2.2.2.1]; exact hSp⟩, hEqv⟩)⟩
      lvlImax_pwp := fun A ⟨hI, hC, hAg, hSp⟩ l1 l2 hl1 hl2 => by
        obtain ⟨sp, bd, h1, h2, h3, h4, hP⟩ := aux.lvlImax_pwp A hI l1 l2 hl1 hl2
        exact ⟨sp, bd, h1, h2, h3, h4, hP.weaken (fun _ _ h hok r hr => by
          obtain ⟨A1, hKF, hI1, hrV, hrD⟩ := h hok r hr
          exact ⟨hKF.2.1, hKF.2.2.2.2.2.2.2.2.2.1, hKF.2.2.2.1, hKF.2.2.2.2.1, hKF.2.2.2.2.2.2.1,
            A1, hKF.1, ⟨hI1, KnotFrameCore.trans hC hKF.toCore,
              memAgreeOn_trans hAg (fun x hx1 hx2 => hKF.2.2.2.2.2.2.2.2.2.1 x hx1 (by omega)), by rw [hKF.2.2.2.2.1]; exact hSp⟩, hrV, hrD⟩)⟩
      infer_pwpn := fun A ⟨hI, hC, hAg, hSp⟩ e1 he1 hCl hSpLo hSpHi _ hFr =>
        let hBnd := aux.inv_expr_ready_bounds A hI e1 he1
        ⟨spec_244, ⟨9, Proofs.KernelWitness.ast_244⟩, v_h244, Proofs.KernelWitness.dec_244, rfl, rfl,
          (ih.inferType A hI e1 he1 ⟨hCl, hBnd.1, hSpLo, by omega, hBnd.2, hC.2.2.2.2.1.trans heR.2.2.2.2.2.1, hFr⟩ _ Proofs.KernelWitness.dec_244).weaken
            (fun _ _ h hok ty hty hne => by
              obtain ⟨A1, hKF, hI1, htyV, hHas⟩ := h hok ty hty hne
              exact ⟨hKF.2.2.2.2.2.2.2.2.2.1, hKF.2.2.2.1, hKF.2.2.2.2.1, hKF.2.2.2.2.2.2.1,
                A1, hKF.1, ⟨hI1, KnotFrameCore.trans hC hKF.toCore,
                  memAgreeOn_trans hAg (fun x hx1 hx2 => hKF.2.2.2.2.2.2.2.2.2.1 x hx1 (by omega)), by rw [hKF.2.2.2.2.1]; exact hSp⟩,
                htyV, aux.hasType_closed hHas, by have := (aux.inv_expr_ready_bounds A1 hI1 ty htyV).1; omega, hHas⟩)⟩
      inferSort_pwpn := fun A ⟨hI, hC, hAg, hSp⟩ e1 he1 hCl hSpLo hSpHi hg41 hFr =>
        let hBnd := aux.inv_expr_ready_bounds A hI e1 he1
        (ih.inferSort A hI e1 he1 ⟨hCl, hBnd.1, hSpLo, hSpHi, hBnd.2, hg41, hFr⟩).weaken
          (fun _ _ h hok u hu hGe0 => by
            have hne : u ≠ 4294967295 := by intro heq; subst heq; simp [toInt32] at hGe0
            obtain ⟨A1, hKF, hI1, huV, hHas⟩ := h hok u hu hne
            exact ⟨hKF.2.2.2.2.2.2.2.2.2.1, hKF.2.2.2.1, hKF.2.2.2.2.1, hKF.2.2.2.2.2.2.1,
              A1, hKF.1, ⟨hI1, KnotFrameCore.trans hC hKF.toCore,
                memAgreeOn_trans hAg (fun x hx1 hx2 => hKF.2.2.2.2.2.2.2.2.2.1 x hx1 (by omega)), by rw [hKF.2.2.2.2.1]; exact hSp⟩, huV, hHas⟩)
      ensureSort_pwpn := fun A ⟨hI, hC, hAg, hSp⟩ e1 he1 =>
        (ih.ensureSort A hI e1 he1).weaken (fun _ _ h hok u hu hGe0 => by
          have hne : u ≠ 4294967295 := by intro heq; subst heq; simp [toInt32] at hGe0
          obtain ⟨A1, hKF, hI1, huV, hDeq⟩ := h hok u hu hne
          exact ⟨hKF.2.2.2.2.2.2.2.2.2.1, hKF.2.2.2.1, hKF.2.2.2.2.1, hKF.2.2.2.2.2.2.1,
            A1, hKF.1, ⟨hI1, KnotFrameCore.trans hC hKF.toCore,
              memAgreeOn_trans hAg (fun x hx1 hx2 => hKF.2.2.2.2.2.2.2.2.2.1 x hx1 (by omega)), by rw [hKF.2.2.2.2.1]; exact hSp⟩,
            huV, fun _ hSub => aux.defEq_weaken hSub hDeq⟩)
      lctxRestore_arena := fun Aext m' lctxBase ⟨hI, hC, hAg, hSp⟩ hsz hmem hFind hBnd => by
        obtain ⟨A1, h1, h2, h3, h4, hC1, hI1⟩ := aux.lctxRestore_arena Aext m' lctxBase hI hsz hmem hFind hBnd
        exact ⟨A1, h1, h2, h3, h4, hI1, KnotFrameCore.trans hC hC1,
          memAgreeOn_trans hAg (fun x hx1 _ => (hmem x (Or.inr (by omega))).symm), by simp [setAt]; exact hSp⟩ }
  exact (Proofs.InferAppBinder.chk_infer_binder_pwpn O A0 ⟨hInv0, KnotFrameCore.refl A0, memAgreeOn_refl _ _ _, Nat.le_refl _⟩
    e isF heV heR.1 heR.2.1 heR.2.2.1 heR.2.2.2.1 rfl heR.2.2.2.2.1 heR.2.2.2.2.2.1 heR.2.2.2.2.2.2).weaken
    (fun _ _ h hok ty hty hne => by
      obtain ⟨hg6, hg10, _, A1, _, ⟨hI1, hC1, hAg1, _⟩, htyV, hHas⟩ := h hok ty hty hne
      exact ⟨A1, KnotFrame.ofCore hC1 hg6 hg10 hAg1, hI1, htyV, hHas⟩)

/-- **Discharged Step #16 (`$chk_infer_let`, `spec_243`)** directly on `GeneratedVerify.verifyKernelEnv`! -/
theorem v_step_infer_let {env : VEnv} {Inv : KnotInv env} {n : Nat}
    (aux : VerifyKnotAuxOps env Inv) (ih : VerifyKnotState env Inv n) :
    ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ e, A.exprValid e → InferReady g (A.denoteExpr e) →
      PWPn GeneratedVerify.verifyKernelEnv (n + 1) body_chk_infer_let.instrs ⟨initLocals [e], g, m, []⟩ (InferPost Inv A e) := by
  intro m0 g0 lctx0 A0 hInv0 e heV heR
  let ka := verifyKernelEnv_satisfies_knotAuxBytecodeEnv
  let LInv : ∀ {m g lctx}, ArenaValid m g env lctx → Prop :=
    fun {m g _} A => Inv A ∧ KnotFrameCore A0 A ∧ memAgreeOn m0 m 0x3B000000 (g0 10).toNat ∧ (g0 10).toNat ≤ (g 10).toNat
  let O : LetOpsN GeneratedVerify.verifyKernelEnv env n :=
    { spFloor := g0 10, hFloorLo := heR.2.2.1
      hEnv80 := ka.h80, hEnv118 := ka.h118, hEnv120 := ka.h120,
      hEnv130 := ka.h130, hEnv131 := ka.h131, hEnv132 := ka.h132,
      hEnv206 := v_h206, hEnv207 := v_h207, hEnv208 := ka.h208, hEnv209 := ka.h209,
      hEnv210 := ka.h210, hEnv211 := ka.h211, hEnv212 := ka.h212, hEnv235 := v_h235, hEnv236 := ka.h236,
      hEnv237 := v_h237, hEnv239 := ka.h239,
      inv := LInv
      inv_wsB := fun A hsz hg hg10 hmem ⟨hI, hC, hAg, _⟩ =>
        have hmem0 : ∀ x : UInt32, (x.toNat < 0x3B000000 ∨ 0x3C000000 ≤ x.toNat) → _ = _ :=
          fun x hx => hmem x (Or.elim hx (fun h => Or.inl (by have := heR.2.2.1; omega)) Or.inr)
        ⟨aux.inv_wsB A hsz hg hmem0 hI, KnotFrameCore.trans hC (v_knotFrameCore_of_wsB A hsz hg hmem0),
          memAgreeOn_trans hAg (fun x _ hx2 => (hmem x (Or.inl hx2)).symm), hg10⟩
      substCtor := fun lctx m g roB roL => aux.substCtor A0 (g0 10).toNat lctx m g roB roL
      substCtor_init := fun A roB roL ⟨hI, hC, hAg, hSp⟩ => aux.substCtor_init A0 (g0 10).toNat A roB roL hI hC hAg hSp
      substCtor_out := fun A1 roB roL hC1 => by
        obtain ⟨hI1, hC1', hAg1, hSp1, hws1, hg6, hg10, hg41⟩ := aux.substCtor_out A0 (g0 10).toNat A1 roB roL hC1
        exact ⟨⟨hI1, hC1', hAg1, hSp1⟩, hws1, hg6, hg10, hg41⟩
      freshEpoch := fun A ⟨hI, _, _, _⟩ => aux.freshEpoch A hI
      setError_pwp := fun m g a b c =>
        ⟨spec_4, ⟨0, Proofs.DeclAlloc.setErrorInstrs⟩, v_h4, v_dec_4', rfl, rfl, set_error_pwp_verifyKernelEnv m g a b c⟩
      r2CtxGet_pwp := fun m g => by
        obtain ⟨sp, bd, h1, h2, h3, h4, hP⟩ := r2CtxGet_pwp_real subInferHelperEnv_verifyKernelEnv m g
        exact ⟨sp, bd, h1, h2, h3, h4, hP.weaken (fun _ _ h hok r hr => let ⟨_, hm, hg⟩ := h hok r hr; ⟨hm, hg⟩)⟩
      lctxPushLet_pwp := fun A ⟨hI, hC, hAg, hSp⟩ nm ty val bi hty hval => by
        obtain ⟨sp, bd, h1, h2, h3, h4, hP⟩ := aux.lctxPushLet_pwp A hI nm ty val bi hty hval
        exact ⟨sp, bd, h1, h2, h3, h4, hP.weaken (fun _ _ h hok r hr => by
          obtain ⟨hsz, hws, hg10, hg41, hOk⟩ := h hok r hr
          exact ⟨hsz, hws, hg10, hg41, fun hne => by
            obtain ⟨hr1, hg6, hlt, hfr, A1, hC1, hI1⟩ := hOk hne
            exact ⟨hr1, hg6, hlt, hfr, A1, hC1.1, hI1, KnotFrameCore.trans hC hC1,
              memAgreeOn_trans hAg (fun x hx1 hx2 => hws x hx1 (by omega)), by rw [hg10]; exact hSp⟩⟩)⟩
      mkFVar_pwp := fun A ⟨hI, hC, hAg, hSp⟩ fid => by
        obtain ⟨sp, bd, h1, h2, h3, h4, hP⟩ := aux.mkFVar_pwp A hI fid
        exact ⟨sp, bd, h1, h2, h3, h4, hP.weaken (fun _ _ h hok r hr => by
          obtain ⟨A1, hKF, hI1, hrV, hrD⟩ := h hok r hr
          exact ⟨hKF.2.1, hKF.2.2.2.2.2.2.2.2.2.1, hKF.2.2.2.1, hKF.2.2.2.2.1, hKF.2.2.2.2.2.2.1,
            A1, hKF.1, ⟨hI1, KnotFrameCore.trans hC hKF.toCore,
              memAgreeOn_trans hAg (fun x hx1 hx2 => hKF.2.2.2.2.2.2.2.2.2.1 x hx1 (by omega)), by rw [hKF.2.2.2.2.1]; exact hSp⟩, hrV, hrD⟩)⟩
      abstract1_pwp := fun A ⟨hI, hC, hAg, hSp⟩ e1 fid he1 => by
        obtain ⟨sp, bd, h1, h2, h3, h4, hP⟩ := aux.abstract1_pwp A hI e1 fid he1
        exact ⟨sp, bd, h1, h2, h3, h4, hP.weaken (fun _ _ h hok r hr => by
          obtain ⟨A1, hKF, hI1, hrV, hrD⟩ := h hok r hr
          exact ⟨hKF.2.1, hKF.2.2.2.2.2.2.2.2.2.1, hKF.2.2.2.1, hKF.2.2.2.2.1, hKF.2.2.2.2.2.2.1,
            A1, hKF.1, ⟨hI1, KnotFrameCore.trans hC hKF.toCore,
              memAgreeOn_trans hAg (fun x hx1 hx2 => hKF.2.2.2.2.2.2.2.2.2.1 x hx1 (by omega)), by rw [hKF.2.2.2.2.1]; exact hSp⟩, hrV, hrD⟩)⟩
      instantiate1_pwp := fun A ⟨hI, hC, hAg, hSp⟩ e1 val he1 hval => by
        obtain ⟨sp, bd, h1, h2, h3, h4, hP⟩ := aux.instantiate1_pwp A hI e1 val he1 hval
        exact ⟨sp, bd, h1, h2, h3, h4, hP.weaken (fun _ _ h hok r hr => by
          obtain ⟨A1, hKF, hI1, hrV, hrD⟩ := h hok r hr
          exact ⟨hKF.2.1, hKF.2.2.2.2.2.2.2.2.2.1, hKF.2.2.2.1, hKF.2.2.2.2.1, hKF.2.2.2.2.2.2.1,
            A1, hKF.1, ⟨hI1, KnotFrameCore.trans hC hKF.toCore,
              memAgreeOn_trans hAg (fun x hx1 hx2 => hKF.2.2.2.2.2.2.2.2.2.1 x hx1 (by omega)), by rw [hKF.2.2.2.2.1]; exact hSp⟩, hrV, hrD⟩)⟩
      infer_pwpn := fun A ⟨hI, hC, hAg, hSp⟩ e1 he1 hCl hSpLo hSpHi hg41 hFr =>
        let hBnd := aux.inv_expr_ready_bounds A hI e1 he1
        ⟨spec_244, ⟨9, Proofs.KernelWitness.ast_244⟩, v_h244, Proofs.KernelWitness.dec_244, rfl, rfl,
          (ih.inferType A hI e1 he1 ⟨hCl, hBnd.1, hSpLo, by omega, hBnd.2, hg41, hFr⟩ _ Proofs.KernelWitness.dec_244).weaken
            (fun _ _ h hok ty hty hne => by
              obtain ⟨A1, hKF, hI1, htyV, hHas⟩ := h hok ty hty hne
              exact ⟨hKF.2.2.2.2.2.2.2.2.2.1, hKF.2.2.2.1, hKF.2.2.2.2.1, hKF.2.2.2.2.2.2.1,
                A1, hKF.1, ⟨hI1, KnotFrameCore.trans hC hKF.toCore,
                  memAgreeOn_trans hAg (fun x hx1 hx2 => hKF.2.2.2.2.2.2.2.2.2.1 x hx1 (by omega)), by rw [hKF.2.2.2.2.1]; exact hSp⟩,
                htyV, aux.hasType_closed hHas, hHas⟩)⟩
      inferSort_pwpn := fun A ⟨hI, hC, hAg, hSp⟩ e1 he1 hCl hSpLo hSpHi hg41 hFr =>
        let hBnd := aux.inv_expr_ready_bounds A hI e1 he1
        (ih.inferSort A hI e1 he1 ⟨hCl, hBnd.1, hSpLo, hSpHi, hBnd.2, hg41, hFr⟩).weaken
          (fun _ _ h hok u hu hGe0 => by
            have hne : u ≠ 4294967295 := by intro heq; subst heq; simp [toInt32] at hGe0
            obtain ⟨A1, hKF, hI1, huV, hHas⟩ := h hok u hu hne
            exact ⟨hKF.2.2.2.2.2.2.2.2.2.1, hKF.2.2.2.1, hKF.2.2.2.2.1, hKF.2.2.2.2.2.2.1,
              A1, hKF.1, ⟨hI1, KnotFrameCore.trans hC hKF.toCore,
                memAgreeOn_trans hAg (fun x hx1 hx2 => hKF.2.2.2.2.2.2.2.2.2.1 x hx1 (by omega)), by rw [hKF.2.2.2.2.1]; exact hSp⟩, huV, hHas⟩)
      reqDefEqTy_pwpn := fun A ⟨hI, hC, hAg, hSp⟩ t1 t2 ht1 ht2 =>
        (ih.reqDefEqTy A hI t1 t2 ht1 ht2).weaken (fun _ _ h hok r hr hne => by
          obtain ⟨A1, hKF, hI1, hDeq⟩ := h hok r hr hne
          exact ⟨hKF.2.2.2.2.2.2.2.2.2.1, hKF.2.2.2.1, hKF.2.2.2.2.1, hKF.2.2.2.2.2.2.1,
            A1, hKF.1, ⟨hI1, KnotFrameCore.trans hC hKF.toCore,
              memAgreeOn_trans hAg (fun x hx1 hx2 => hKF.2.2.2.2.2.2.2.2.2.1 x hx1 (by omega)), by rw [hKF.2.2.2.2.1]; exact hSp⟩, hDeq⟩)
      lctxRestore_arena := fun Aext m' lctxBase ⟨hI, hC, hAg, hSp⟩ hsz hmem hFind hBnd => by
        obtain ⟨A1, h1, h2, h3, h4, hC1, hI1⟩ := aux.lctxRestore_arena Aext m' lctxBase hI hsz hmem hFind hBnd
        exact ⟨A1, h1, h2, h3, h4, hI1, KnotFrameCore.trans hC hC1,
          memAgreeOn_trans hAg (fun x hx1 _ => (hmem x (Or.inr (by omega))).symm), by simp [setAt]; exact hSp⟩ }
  exact (chk_infer_let_pwpn O A0 ⟨hInv0, KnotFrameCore.refl A0, memAgreeOn_refl _ _ _, Nat.le_refl _⟩
    e heV heR.1 heR.2.1 heR.2.2.1 heR.2.2.2.1 rfl heR.2.2.2.2.1 heR.2.2.2.2.2.1 heR.2.2.2.2.2.2).weaken
    (fun _ _ h hok ty hty hne => by
      obtain ⟨hg6, hg10, _, A1, _, ⟨hI1, hC1, hAg1, _⟩, htyV, hHas⟩ := h hok ty hty hne
      exact ⟨A1, KnotFrame.ofCore hC1 hg6 hg10 hAg1, hI1, htyV, hHas⟩)

end Proofs.VerifyProfile
