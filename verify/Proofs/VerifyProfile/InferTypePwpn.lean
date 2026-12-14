import Proofs.VerifyProfile.InferTypeOps

/-!
  `Proofs.VerifyProfile.InferTypePwpn` — Fuel-Indexed `PWPn` Soundness of Real `$infer_type`
  (`spec_244`, `ast_244`) over `KnotFrame` on BOTH `allKernelEnv` and `verifyKernelEnv`.
  Discharges ALL 12 expression tags directly from real Wasm32 bytecode + `CoreDttKnotState`.
-/

namespace Proofs.VerifyProfile
open Wasm Wasm.Hoare Kernel Spec Generated.All Generated.Vertical Generated.Decoded
open Proofs.VerticalCore Proofs.VerticalLeaf Proofs.DeclAlloc Proofs.VerticalF2 Proofs.VerticalF3
open Proofs.CoreDttSound Proofs.KernelWitness
open Proofs.WhnfDefEqSound (pwpn_localGet_step)
open Proofs.InferAppBinder (ArenaMono chkInferAppInstrs decode_spec_206 decode_spec_207 decode_spec_241 decode_spec_242)

private theorem ne0_of_bne_it {x : UInt32} (h : (x != 0) = true) : x ≠ 0 := bne_iff_ne.mp h
private theorem eq_of_bool_it {a b : UInt32} (h : (boolToU32 (a == b) != 0) = true) : a = b :=
  beq_iff_eq.mp (by cases hb : (a == b) <;> simp [hb, boolToU32] at h ⊢)

/-- **Flagship Fuel-Indexed `PWPn` Theorem (`infer_type_pwpn`)** on real `ast_244` (`spec_244`). -/
theorem infer_type_pwpn {envM : ModuleEnv} {env : VEnv} {Inv : KnotInv env} {n : Nat}
    (B : InferTypeBytecodeEnv envM) (aux : InferTypeAuxOps envM env Inv) (ih : InferTypeKnotCallees envM env Inv n)
    {m g lctx} (A : ArenaValid m g env lctx) (hI : Inv A) (e : UInt32) (heV : A.exprValid e) (heR : InferReady0 g (A.denoteExpr e)) :
    PWPn envM (n + 1) ast_244 ⟨initLocals [e], g, m, []⟩ (InferPost Inv A e) := by
  unfold ast_244
  apply pwpn_localGet_step; apply pwpn_i32Eqz; apply pwpn_ifElse
  · intro _; apply pwpn_i32Const; apply pwpn_ret; exact inferPost_ret0
  · intro _; apply pwpn_nil; apply pwpn_i32Const
    refine pwpn_call_stat_inc_it B.h7 aux A hI (by decide) (by decide) fun m1 A1 hF1 hI1 => ?_
    have ⟨heV1, heD1⟩ := hF1.1.1 e heV
    apply pwpn_localGet; simp only [initLocals, List.getD, List.getElem?_cons_zero, Option.getD_some]
    refine pwpn_call_exprField_it A1 heV1 (off := 0) (by decide) B.h206 decode_spec_206 rfl rfl ?_
    rw [UInt32.add_zero, A1.expr_tag_eq e heV1, heD1]; apply pwpn_localSet
    apply pwpn_localGet; apply pwpn_i32Const; apply Wasm.Hoare.pwpn_i32LeU; apply pwpn_ifElse
    · intro hle1
      apply pwpn_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, initLocals, List.getD, List.getElem?_cons_zero, Option.getD_some]
      refine pwpn_call_exprField_it A1 heV1 (off := 4) (by decide) B.h207 decode_spec_207 rfl rfl ?_
      apply pwpn_localSet; apply pwpn_localGet; apply pwpn_i32Eqz; apply pwpn_ifElse
      · intro _; apply pwpn_i32Const; apply pwpn_localGet; apply pwpn_localGet
        refine pwpn_call_set_error_it B.h4 fun _ _ => ?_; apply pwpn_i32Const; apply pwpn_ret; exact inferPost_ret0
      · intro htagNe0; apply pwpn_nil
        apply pwpn_localGet; apply pwpn_i32Eqz; apply pwpn_localGet; apply Wasm.Hoare.pwpn_globalGet; apply Wasm.Hoare.pwpn_i32GtU; apply pwpn_i32Or; apply pwpn_ifElse
        · intro _; apply pwpn_i32Const; apply pwpn_localGet; apply pwpn_localGet
          refine pwpn_call_set_error_it B.h4 fun _ _ => ?_; apply pwpn_i32Const; apply pwpn_ret; exact inferPost_ret0
        · intro hInRng; apply pwpn_nil; apply pwpn_localGet
          have htag1 : (A.denoteExpr e).tag = 1 := by
            simp only [setAt, beq_self_eq_true, show (2 == 4) = false by decide, Bool.false_eq_true, ↓reduceIte] at hle1 htagNe0
            have hle : (A.denoteExpr e).tag.toNat ≤ 1 := Classical.byContradiction fun hgt => by
              have h1 : decide ((A.denoteExpr e).tag ≤ 1) = false := decide_eq_false (fun h => hgt h)
              simp [h1, boolToU32] at hle1
            have hne : (A.denoteExpr e).tag ≠ 0 := fun h0 => by rw [h0] at htagNe0; simp [boolToU32] at htagNe0
            have hneN : (A.denoteExpr e).tag.toNat ≠ 0 := fun h => hne (UInt32.toNat_inj.mp h)
            have h1 : (1 : UInt32).toNat = 1 := rfl
            exact UInt32.toNat_inj.mp (by omega)
          have hid : m1.read32 (exprAddr e + 4) ≠ 0 ∧ m1.read32 (exprAddr e + 4) ≤ g 6 := by
            simp only [setAt, beq_self_eq_true, ↓reduceIte] at hInRng
            have hboth : (m1.read32 (exprAddr e + 4) == 0) = false ∧ decide (m1.read32 (exprAddr e + 4) > g 6) = false := by
              cases hb1 : (m1.read32 (exprAddr e + 4) == 0) <;> cases hb2 : decide (m1.read32 (exprAddr e + 4) > g 6) <;>
                simp [hb1, hb2, boolToU32] at hInRng ⊢
            exact ⟨fun h0 => by rw [h0] at hboth; simp at hboth,
              UInt32.le_iff_toNat_le.mpr (Nat.not_lt.mp (of_decide_eq_false hboth.2))⟩
          simp only [setAt, beq_self_eq_true, ↓reduceIte]
          refine pwpn_call_lctx_get_type_it A1 B.h18 (Nat.le_trans (UInt32.le_iff_toNat_le.mp hid.2) A1.lctx_sp_bound) ?_
          apply pwpn_ret
          obtain ⟨ld, hfind, htyV, htyD⟩ := A1.lctx_sound _ hid.1 hid.2
          have hns := A1.expr_node_spec e heV1
          have hfv : A.denoteExpr e = .fvar (m1.read32 (exprAddr e + 4)) := by
            rw [← heD1]; cases hd : A1.denoteExpr e with
            | fvar id => rw [hd] at hns; rw [hns.2]
            | bvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _ | letE _ _ _ _ | litNat _ _ _ | litStr _ | proj _ _ _ | mdata _ =>
              rw [hd] at heD1; rw [← heD1] at htag1; cases htag1
          exact inferPost_single A1 hF1 hI1 (fun _ => ⟨htyV, by rw [hfv, htyD]; exact Spec.HasType.fvar hfind⟩)
    · intro _; apply pwpn_nil; apply pwpn_localGet
      simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, initLocals, List.getD, List.getElem?_cons_zero, Option.getD_some]
      obtain ⟨spC, bdC, hEC, hDC, hPC, hRC, hPwpC⟩ := r2CtxFor_pwp_real B.hSub m1 g e
      refine pwpn_call_step_le hEC (fun b h => Option.some.inj (h.symm.trans hDC)) (by rw [hPC]; rfl) (fun f _ => hPwpC f) ?_
      intro cb stC hcb hPostC rvC hrvC
      cases hstkC : stC.stack with | nil => rw [hstkC, hRC] at hrvC; cases hrvC | cons ctxKey _ =>
        rw [hstkC, hRC] at hrvC; simp only [takeResults, Option.some.injEq] at hrvC; subst hrvC
        obtain ⟨hCtxEq, hmC, hgC⟩ := hPostC hcb ctxKey (by simp [hstkC, takeResults]); rw [hmC, hgC]
        apply pwpn_localSet; apply pwpn_localGet; apply pwpn_localGet
        simp only [setAt, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, initLocals, List.getD, List.getElem?_cons_zero, Option.getD_some]
        obtain ⟨spG, bdG, hEG, hDG, hPG, hRG, hPwpG⟩ := cacheGet_pwp_real B.hSub A1 e ctxKey heV1 hCtxEq
        refine pwpn_call_step_le hEG (fun b h => Option.some.inj (h.symm.trans hDG)) (by rw [hPG]; rfl) (fun f _ => hPwpG f) ?_
        intro cbG stG hcbG hPostG rvG hrvG
        cases hstkG : stG.stack with | nil => rw [hstkG, hRG] at hrvG; cases hrvG | cons cached _ =>
          rw [hstkG, hRG] at hrvG; simp only [takeResults, Option.some.injEq] at hrvG; subst hrvG
          obtain ⟨hmG, hgG, hHitG⟩ := hPostG hcbG cached (by simp [hstkG, takeResults]); rw [hmG, hgG]
          apply pwpn_localSet; apply pwpn_localGet; apply pwpn_ifElse
          · intro hHitNz
            have hne : cached ≠ 0 := ne0_of_bne_it (by simpa [setAt] using hHitNz)
            obtain ⟨hcV, hcHas⟩ := hHitG hne
            apply pwpn_i32Const
            refine pwpn_call_stat_inc_it B.h7 aux A1 hI1 (by decide) (by decide) fun m2 A2 hF2 hI2 => ?_
            apply pwpn_localGet; apply pwpn_ret
            have ⟨hcV2, hcD2⟩ := hF2.1.1 cached hcV
            exact inferPost_single A2 (KnotFrame.trans hF1 hF2) hI2 (fun _ => by
              simp only [setAt, beq_self_eq_true, ↓reduceIte]; exact ⟨hcV2, by rw [hcD2, ← heD1]; exact hcHas⟩)
          · intro _; apply pwpn_nil
            apply pwpn_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, initLocals, List.getD, List.getElem?_cons_zero, Option.getD_some]
            refine pwpn_call_exprField_it A1 heV1 (off := 4) (by decide) B.h207 decode_spec_207 rfl rfl ?_; apply pwpn_localSet
            apply pwpn_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, initLocals, List.getD, List.getElem?_cons_zero, Option.getD_some]
            refine pwpn_call_exprField_it A1 heV1 (off := 8) (by decide) B.h208 dec_208_it rfl rfl ?_; apply pwpn_localSet
            apply pwpn_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, initLocals, List.getD, List.getElem?_cons_zero, Option.getD_some]
            refine pwpn_call_exprField_it A1 heV1 (off := 12) (by decide) B.h209 dec_209_it rfl rfl ?_; apply pwpn_localSet
            apply pwpn_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, initLocals, List.getD, List.getElem?_cons_zero, Option.getD_some]
            refine pwpn_call_exprField_it A1 heV1 (off := 16) (by decide) B.h210 dec_210_it rfl rfl ?_; apply pwpn_localSet
            apply pwpn_i32Const; apply pwpn_localSet
            -- Continuation after `block $store`: cache store + return `loc 3`
            have hStore : ∀ {mS gS} (AS : ArenaValid mS gS env lctx), KnotFrame A1 AS → Inv AS → ∀ (lS : Nat → UInt32) (res : UInt32),
                lS 0 = e → lS 3 = res →
                (res ≠ 0 → AS.exprValid res ∧ Spec.HasType env lctx (A.denoteExpr e) (AS.denoteExpr res)) →
                PWPn envM n [.localGet 3, .i32Const 0, .i32Ne, .localGet 1, .i32Eqz, .call 117, .localGet 1, .i32Eq, .i32Or, .i32And,
                  .ifElse .empty [.localGet 0, .localGet 1, .localGet 3, .call 231] [], .localGet 3]
                  ⟨lS, gS, mS, []⟩ (InferPost Inv A e) := by
              intro mS gS AS hFS hIS lS res hl0 hl3 hResOk
              have hF0S := KnotFrame.trans hF1 hFS; have ⟨heVS, heDS⟩ := hF0S.1.1 e heV
              apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Ne; apply pwpn_localGet; apply pwpn_i32Eqz
              obtain ⟨spCG, bdCG, hECG, hDCG, hPCG, hRCG, hPwpCG⟩ := r2CtxGet_pwp_real B.hSub mS gS
              refine pwpn_call_step_le hECG (fun b h => Option.some.inj (h.symm.trans hDCG)) (by rw [hPCG]; rfl) (fun f _ => hPwpCG f) ?_
              intro cbCG stCG hcbCG hPostCG rvCG hrvCG
              cases hstkCG : stCG.stack with | nil => rw [hstkCG, hRCG] at hrvCG; cases hrvCG | cons rCG _ =>
                rw [hstkCG, hRCG] at hrvCG; simp only [takeResults, Option.some.injEq] at hrvCG; subst hrvCG
                obtain ⟨_, hmCG, hgCG⟩ := hPostCG hcbCG rCG (by simp [hstkCG, takeResults]); rw [hmCG, hgCG]
                apply pwpn_localGet; apply pwpn_i32Eq; apply pwpn_i32Or; apply pwpn_i32And; apply pwpn_ifElse
                · intro hDoPut
                  have hresNz : res ≠ 0 := by rw [hl3] at hDoPut; intro h0; subst h0; simp [boolToU32] at hDoPut
                  obtain ⟨hrV, hrHas⟩ := hResOk hresNz
                  apply pwpn_localGet; apply pwpn_localGet; apply pwpn_localGet; rw [hl0, hl3]
                  have hg10S : (gS 10).toNat ≤ 0x3C000000 := by rw [hF0S.2.2.2.2.1]; exact heR.2.2.2.1
                  obtain ⟨spP, bdP, hEP, hDP, hPP, hRP, hPwpP⟩ :=
                    cachePut_pwp_real B.hSub AS hg10S (aux.cachePut_inv AS hIS) e (lS 1) res hrV (by rw [heDS]; exact hrHas)
                  refine pwpn_call_step_le hEP (fun b h => Option.some.inj (h.symm.trans hDP)) (by rw [hPP]; rfl) (fun f _ => hPwpP f) ?_
                  intro cbP stP hcbP hPostP rvP hrvP
                  obtain ⟨hstkP, _, AP, hFP, hIP⟩ := hPostP hcbP
                  rw [hstkP, hRP] at hrvP; simp only [takeResults, Option.some.injEq] at hrvP; subst hrvP
                  apply pwpn_nil; apply pwpn_localGet; apply pwpn_nil; rw [hl3]
                  have ⟨hrVP, hrDP⟩ := hFP.1.1 res hrV
                  exact inferPost_single AP (KnotFrame.trans hF0S hFP) hIP (fun _ => ⟨hrVP, by rw [hrDP]; exact hrHas⟩)
                · intro _; apply pwpn_nil; apply pwpn_localGet; apply pwpn_nil; rw [hl3]
                  exact inferPost_single AS hF0S hIS hResOk
            -- Helper for delegating a single-arg `call f` returning `ty` into `block $store`
            have hDelegate : ∀ {fidx : Nat} {sp : FuncSpec} {bd : FuncBody} (henv : envM fidx = some sp)
                (hdec : Decode.decodeBody sp.rawBytes = some bd) (hp : sp.numParams = 1) (hr : sp.numResults = 1)
                {lB : Nat → UInt32} {arg : UInt32} {Q_out : CtrlPred},
                lB 0 = e → PWPn envM n bd.instrs ⟨initLocals [arg], g, m1, []⟩ (InferPost Inv A1 e) →
                (∀ st1, PWPn envM n [.localGet 3, .i32Const 0, .i32Ne, .localGet 1, .i32Eqz, .call 117, .localGet 1, .i32Eq, .i32Or, .i32And,
                  .ifElse .empty [.localGet 0, .localGet 1, .localGet 3, .call 231] [], .localGet 3] st1 (InferPost Inv A e) → Q_out (.br 1) st1) →
                (∀ st1, InferPost Inv A e .ret st1 → Q_out .ret st1) →
                PWPn envM n [.call fidx, .localSet 3, .localGet 3, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [], .br 1]
                  ⟨lB, g, m1, [arg]⟩ Q_out := by
              intro fidx sp bd henv hdec hp hr lB arg Q_out hl0B hCall hBr1 hRet
              refine pwpn_call_step_le henv (fun b h => Option.some.inj (h.symm.trans hdec)) (by rw [hp]; rfl) hCall ?_
              intro cb st' hcb hPost rv hrv
              cases hstk : st'.stack with | nil => rw [hstk, hr] at hrv; cases hrv | cons ty _ =>
                rw [hstk, hr] at hrv; simp only [takeResults, Option.some.injEq] at hrv; subst hrv
                apply pwpn_localSet; apply pwpn_localGet; apply pwpn_i32Eqz; apply pwpn_ifElse
                · intro _; apply pwpn_i32Const; apply pwpn_ret; exact hRet _ inferPost_ret0
                · intro hnz; apply pwpn_nil; apply pwpn_br
                  have htyNe0 : ty ≠ 0 := fun h0 => by simp [setAt, h0, boolToU32] at hnz
                  obtain ⟨A2, hF2, hI2, htyV, hHas⟩ := hPost hcb ty (by simp [hstk, takeResults]) htyNe0
                  exact hBr1 _ (hStore A2 hF2 hI2 _ ty (by simp [setAt, hl0B]) (by simp [setAt]) (fun _ => ⟨htyV, by rw [← heD1]; exact hHas⟩))
            -- Helper for LitNat (tag 8) and LitStr (tag 9)
            have hLitBranch : ∀ (aL bL cL dL : UInt32) {lB : Nat → UInt32} {Q_out : CtrlPred}, lB 0 = e →
                (∀ (nm : VName) (d : VDecl), VEnv.find? env nm = some d → d.lparams = [] →
                  Spec.HasType env lctx (A.denoteExpr e) (.const nm [])) →
                (∀ st1, PWPn envM n [.localGet 3, .i32Const 0, .i32Ne, .localGet 1, .i32Eqz, .call 117, .localGet 1, .i32Eq, .i32Or, .i32And,
                  .ifElse .empty [.localGet 0, .localGet 1, .localGet 3, .call 231] [], .localGet 3] st1 (InferPost Inv A e) → Q_out (.br 1) st1) →
                (∀ st1, InferPost Inv A e .ret st1 → Q_out .ret st1) →
                PWPn envM n [.i32Const aL, .i32Const bL, .i32Const cL, .i32Const dL, .call 221, .localSet 8,
                  .localGet 8, .call 223, .i32Eqz, .ifElse .empty [.i32Const 2, .localGet 8, .localGet 0, .call 4, .i32Const 0, .ret] [],
                  .localGet 8, .i32Const 0, .i32Const 0, .call 67, .localSet 3, .br 1]
                  ⟨lB, g, m1, []⟩ Q_out := by
              intro aL bL cL dL lB Q_out hl0B hmkTy hBr1 hRet
              apply pwpn_i32Const; apply pwpn_i32Const; apply pwpn_i32Const; apply pwpn_i32Const
              obtain ⟨spN, bdN, hEN, hDN, hPN, hRN, hPwpN⟩ := aux.mkNameU32x2_pwp A1 hI1 aL bL cL dL
              refine pwpn_call_step_le hEN (fun b h => Option.some.inj (h.symm.trans hDN)) (by rw [hPN]; rfl) (fun f _ => hPwpN f) ?_
              intro cbN stN hcbN hPostN rvN hrvN
              cases hstkN : stN.stack with | nil => rw [hstkN, hRN] at hrvN; cases hrvN | cons nm _ =>
                rw [hstkN, hRN] at hrvN; simp only [takeResults, Option.some.injEq] at hrvN; subst hrvN
                obtain ⟨AN, hFN, hIN, hNoLp⟩ := hPostN hcbN nm (by simp [hstkN, takeResults])
                apply pwpn_localSet; apply pwpn_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
                obtain ⟨spF, bdF, hEF, hDF, hPF, hRF, hPwpF⟩ := envFind_pwp_real B.hSub AN nm
                refine pwpn_call_step_le hEF (fun b h => Option.some.inj (h.symm.trans hDF)) (by rw [hPF]; rfl) (fun f _ => hPwpF f) ?_
                intro cbF stF hcbF hPostF rvF hrvF
                cases hstkF : stF.stack with | nil => rw [hstkF, hRF] at hrvF; cases hrvF | cons did _ =>
                  rw [hstkF, hRF] at hrvF; simp only [takeResults, Option.some.injEq] at hrvF; subst hrvF
                  have hDidOk := hPostF hcbF did (by simp [hstkF, takeResults])
                  apply pwpn_i32Eqz; apply pwpn_ifElse
                  · intro _; apply pwpn_i32Const; apply pwpn_localGet; apply pwpn_localGet
                    refine pwpn_call_set_error_it B.h4 fun _ _ => ?_; apply pwpn_i32Const; apply pwpn_ret; exact hRet _ inferPost_ret0
                  · intro hDidNz; apply pwpn_nil
                    have hdidNe0 : did ≠ 0 := fun h0 => by simp [h0, boolToU32] at hDidNz
                    obtain ⟨hmF, hgF, _, dL, hFindL, _⟩ := hDidOk hdidNe0; rw [hmF, hgF]
                    apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Const; simp only [setAt, beq_self_eq_true, ↓reduceIte]
                    obtain ⟨spC, bdC, hEC, hDC, hPC, hRC, hPwpC⟩ := aux.mkConst_pwp AN hIN nm
                    refine pwpn_call_step_le hEC (fun b h => Option.some.inj (h.symm.trans hDC)) (by rw [hPC]; rfl) (fun f _ => hPwpC f) ?_
                    intro cbC stC hcbC hPostC rvC hrvC
                    cases hstkC : stC.stack with | nil => rw [hstkC, hRC] at hrvC; cases hrvC | cons cRes _ =>
                      rw [hstkC, hRC] at hrvC; simp only [takeResults, Option.some.injEq] at hrvC; subst hrvC
                      obtain ⟨AC, hFC, hIC, hCOk⟩ := hPostC hcbC cRes (by simp [hstkC, takeResults])
                      apply pwpn_localSet; apply pwpn_br
                      exact hBr1 _ (hStore AC (KnotFrame.trans hFN hFC) hIC _ cRes (by simp [setAt, hl0B]) (by simp [setAt])
                        (fun hnz => let ⟨hv, hd⟩ := hCOk hnz; ⟨hv, by rw [hd]; exact hmkTy nm dL hFindL (hNoLp dL hFindL)⟩))
            -- `block $store` dispatch over tags 2..11
            apply pwpn_block
            -- Tag 2: Sort
            apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Eq; apply pwpn_ifElse
            · intro ht2
              have htag2 : (A.denoteExpr e).tag = 2 := eq_of_bool_it (by simpa [setAt] using ht2)
              have hns := A1.expr_node_spec e heV1
              have ⟨huV, heSort⟩ : A1.lvlValid (m1.read32 (exprAddr e + 4)) ∧ A.denoteExpr e = .sort (A1.denoteLevel (m1.read32 (exprAddr e + 4))) := by
                cases hd : A1.denoteExpr e with
                | sort u => rw [hd] at hns heD1; exact ⟨hns.2.1, by rw [← heD1, hns.2.2]⟩
                | bvar _ | fvar _ | const _ _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _ | letE _ _ _ _ | litNat _ _ _ | litStr _ | proj _ _ _ | mdata _ =>
                  rw [hd] at heD1; rw [← heD1] at htag2; cases htag2
              apply pwpn_localGet; simp only [setAt, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
              obtain ⟨spS, bdS, hES, hDS, hPS, hRS, hPwpS⟩ := aux.lvlSucc_pwp A1 hI1 _ huV
              refine pwpn_call_step_le hES (fun b h => Option.some.inj (h.symm.trans hDS)) (by rw [hPS]; rfl) (fun f _ => hPwpS f) ?_
              intro cbS stS hcbS hPostS rvS hrvS
              cases hstkS : stS.stack with | nil => rw [hstkS, hRS] at hrvS; cases hrvS | cons uSucc _ =>
                rw [hstkS, hRS] at hrvS; simp only [takeResults, Option.some.injEq] at hrvS; subst hrvS
                obtain ⟨AS, hFS, hIS, huSV, huSD⟩ := hPostS hcbS uSucc (by simp [hstkS, takeResults])
                obtain ⟨spM, bdM, hEM, hDM, hPM, hRM, hPwpM⟩ := aux.mkSort_pwp AS hIS uSucc huSV
                refine pwpn_call_step_le hEM (fun b h => Option.some.inj (h.symm.trans hDM)) (by rw [hPM]; rfl) (fun f _ => hPwpM f) ?_
                intro cbM stM hcbM hPostM rvM hrvM
                cases hstkM : stM.stack with | nil => rw [hstkM, hRM] at hrvM; cases hrvM | cons sRes _ =>
                  rw [hstkM, hRM] at hrvM; simp only [takeResults, Option.some.injEq] at hrvM; subst hrvM
                  obtain ⟨AM, hFM, hIM, hsV, hsD⟩ := hPostM hcbM sRes (by simp [hstkM, takeResults])
                  apply pwpn_localSet; apply pwpn_br
                  exact hStore AM (KnotFrame.trans hFS hFM) hIM _ sRes (by simp [setAt, initLocals]) (by simp [setAt])
                    (fun _ => ⟨hsV, by rw [heSort, hsD, huSD]; exact Spec.HasType.sort _⟩)
            -- Tag 3: Const
            · intro _; apply pwpn_nil; apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Eq; apply pwpn_ifElse
              · intro ht3
                have htag3 : (A.denoteExpr e).tag = 3 := eq_of_bool_it (by simpa [setAt] using ht3)
                have hns := A1.expr_node_spec e heV1
                have ⟨ls, hLenEq, heConst⟩ : ∃ ls : List VLevel, ls.length = (m1.read32 (exprAddr e + 12)).toNat ∧
                    A.denoteExpr e = .const (m1.read32 (exprAddr e + 4)) ls := by
                  cases hd : A1.denoteExpr e with
                  | const nm ls => rw [hd] at hns heD1; exact ⟨ls, hns.2.2.1, by rw [← heD1, hns.2.1]⟩
                  | bvar _ | fvar _ | sort _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _ | letE _ _ _ _ | litNat _ _ _ | litStr _ | proj _ _ _ | mdata _ =>
                    rw [hd] at heD1; rw [← heD1] at htag3; cases htag3
                apply pwpn_localGet; simp only [setAt, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
                obtain ⟨spF, bdF, hEF, hDF, hPF, hRF, hPwpF⟩ := envFind_pwp_real B.hSub A1 (m1.read32 (exprAddr e + 4))
                refine pwpn_call_step_le hEF (fun b h => Option.some.inj (h.symm.trans hDF)) (by rw [hPF]; rfl) (fun f _ => hPwpF f) ?_
                intro cbF stF hcbF hPostF rvF hrvF
                cases hstkF : stF.stack with | nil => rw [hstkF, hRF] at hrvF; cases hrvF | cons did _ =>
                  rw [hstkF, hRF] at hrvF; simp only [takeResults, Option.some.injEq] at hrvF; subst hrvF
                  have hDidOk := hPostF hcbF did (by simp [hstkF, takeResults])
                  apply pwpn_localSet; apply pwpn_localGet; apply pwpn_i32Eqz; apply pwpn_ifElse
                  · intro _; apply pwpn_i32Const; apply pwpn_localGet; apply pwpn_localGet
                    refine pwpn_call_set_error_it B.h4 fun _ _ => ?_; apply pwpn_i32Const; apply pwpn_ret; exact inferPost_ret0
                  · intro hDidNz; apply pwpn_nil
                    have hdidNe0 : did ≠ 0 := fun h0 => by simp [setAt, h0, boolToU32] at hDidNz
                    obtain ⟨hmF, hgF, _, d, hFind, hLpLen, hLpLt, hdTyV, hdTyD⟩ := hDidOk hdidNe0; rw [hmF, hgF]
                    apply pwpn_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
                    refine pwpn_call_decl_addr_it B.h213 ?_; apply pwpn_localSet
                    apply pwpn_localGet; apply pwpn_localGet; apply pwpn_i32Load; intro ea12 hea12 _
                    have hea12Eq : ea12 = declAddr did + 12 := by
                      unfold effectiveAddr at hea12; simp only [setAt, beq_self_eq_true, ↓reduceIte] at hea12
                      split at hea12 <;> cases hea12; exact UInt32.add_comm _ _
                    subst hea12Eq; apply pwpn_i32Ne; apply pwpn_ifElse
                    · intro _; apply pwpn_i32Const; apply pwpn_localGet; apply pwpn_localGet
                      refine pwpn_call_set_error_it B.h4 fun _ _ => ?_; apply pwpn_i32Const; apply pwpn_ret; exact inferPost_ret0
                    · intro hLenMatch; apply pwpn_nil
                      have hCeq : m1.read32 (exprAddr e + 12) = UInt32.ofNat d.lparams.length := by
                        simp only [setAt, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hLpLen] at hLenMatch
                        exact Classical.byContradiction fun hne => by
                          have h1 : (m1.read32 (exprAddr e + 12) != UInt32.ofNat d.lparams.length) = true := bne_iff_ne.mpr hne
                          simp [h1, boolToU32] at hLenMatch
                      have hLsLen : ls.length = d.lparams.length := by rw [hLenEq, hCeq]; simp [Nat.mod_eq_of_lt hLpLt]
                      apply pwpn_localGet; apply pwpn_ifElse
                      · intro _
                        apply pwpn_localGet; apply pwpn_i32Load; intro ea16 hea16 _
                        apply pwpn_localGet; apply pwpn_i32Load; intro ea8 hea8 _
                        apply pwpn_localGet; apply pwpn_localGet
                        have hea16Eq : ea16 = declAddr did + 16 := by
                          unfold effectiveAddr at hea16; simp only [setAt, beq_self_eq_true, ↓reduceIte] at hea16
                          split at hea16 <;> cases hea16; exact UInt32.add_comm _ _
                        subst hea16Eq
                        simp only [setAt, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
                        obtain ⟨spSL, bdSL, hESL, hDSL, hPSL, hRSL, hPwpSL⟩ :=
                          aux.substLevels_pwp A1 hI1 (m1.read32 (declAddr did + 16)) (m1.read32 ea8)
                            (m1.read32 (exprAddr e + 8)) (m1.read32 (exprAddr e + 12)) d ls hdTyV hdTyD hLsLen hLenEq.symm
                        refine pwpn_call_step_le hESL (fun b h => Option.some.inj (h.symm.trans hDSL)) (by rw [hPSL]; rfl) (fun f _ => hPwpSL f) ?_
                        intro cbSL stSL hcbSL hPostSL rvSL hrvSL
                        cases hstkSL : stSL.stack with | nil => rw [hstkSL, hRSL] at hrvSL; cases hrvSL | cons rSL _ =>
                          rw [hstkSL, hRSL] at hrvSL; simp only [takeResults, Option.some.injEq] at hrvSL; subst hrvSL
                          obtain ⟨ASL, hFSL, hISL, hOkSL⟩ := hPostSL hcbSL rSL (by simp [hstkSL, takeResults])
                          apply pwpn_localSet; apply pwpn_nil; apply pwpn_br
                          exact hStore ASL hFSL hISL _ rSL (by simp [setAt, initLocals]) (by simp [setAt])
                            (fun hnz => let ⟨hv, hd⟩ := hOkSL hnz; ⟨hv, by rw [heConst, hd]; exact Spec.HasType.const hFind hLsLen⟩)
                      · intro hCz
                        have hc0 : m1.read32 (exprAddr e + 12) = 0 := by simpa [setAt] using hCz
                        have hlsNil : ls = [] := List.eq_nil_of_length_eq_zero (by rw [hLenEq, hc0]; rfl)
                        have hlpNil : d.lparams = [] := List.eq_nil_of_length_eq_zero (by rw [← hLsLen, hlsNil]; rfl)
                        apply pwpn_localGet; apply pwpn_i32Load; intro ea16 hea16 _
                        have hea16Eq : ea16 = declAddr did + 16 := by
                          unfold effectiveAddr at hea16; simp only [setAt, beq_self_eq_true, ↓reduceIte] at hea16
                          split at hea16 <;> cases hea16; exact UInt32.add_comm _ _
                        subst hea16Eq; apply pwpn_localSet; apply pwpn_nil; apply pwpn_br
                        exact hStore A1 (KnotFrame.refl A1) hI1 _ (m1.read32 (declAddr did + 16))
                          (by simp [setAt, initLocals]) (by simp [setAt])
                          (fun _ => ⟨hdTyV, by
                            rw [heConst, hdTyD, hlsNil]
                            have hsub : d.type.substLevels d.lparams [] = d.type := by rw [hlpNil]; exact VExpr.substLevels_nil d.type
                            rw [← hsub]; exact Spec.HasType.const hFind (by rw [hlpNil]; rfl)⟩)
              -- Tag 4: App (delegates directly to `ih.inferApp`)
              · intro _; apply pwpn_nil; apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Eq; apply pwpn_ifElse
                · intro _; apply pwpn_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, initLocals, List.getD, List.getElem?_cons_zero, Option.getD_some]
                  refine pwpn_call_step_le B.h234 (fun b h => Option.some.inj (h.symm.trans Proofs.InferAppBinder.decode_spec_234)) rfl
                    (ih.inferApp A1 hI1 e heV1 (by rw [heD1]; exact heR)) ?_
                  intro cb st' hcb hPost rv hrv
                  cases hstk : st'.stack with | nil => rw [hstk, show spec_234.numResults = 1 from rfl] at hrv; cases hrv | cons ty _ =>
                    rw [hstk, show spec_234.numResults = 1 from rfl] at hrv; simp only [takeResults, Option.some.injEq] at hrv; subst hrv
                    apply pwpn_ret; intro _ ty' htk hne; simp [takeResults] at htk; subst htk
                    obtain ⟨A2, hF2, hI2, htyV, hHas⟩ := hPost hcb ty (by simp [hstk, takeResults]) hne
                    exact ⟨A2, KnotFrame.trans hF1 hF2, hI2, htyV, by rw [← heD1]; exact hHas⟩
                -- Tag 5: Lam
                · intro _; apply pwpn_nil; apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Eq; apply pwpn_ifElse
                  · intro _; apply pwpn_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, initLocals, List.getD, List.getElem?_cons_zero, Option.getD_some]
                    refine hDelegate B.h241 decode_spec_241 rfl rfl rfl ?_ (fun _ h => h) (fun _ h => h)
                    by_cases hSp : (g 10).toNat ≤ 0x3BFFFFF0
                    · exact ih.inferLam A1 hI1 e heV1 ⟨by rw [heD1]; exact heR.1, by rw [heD1]; exact heR.2.1, heR.2.2.1, hSp,
                        by rw [heD1]; exact heR.2.2.2.2.1, heR.2.2.2.2.2.1, by rw [heD1]; exact heR.2.2.2.2.2.2⟩
                    · exact (spOverflow_all_pwpn_real (Inv := Inv) B.hSub B.h4 B.h118 B.h206 B.h209 B.h210 B.h240 A1 e heV1 (by omega) (by rw [heD1]; exact heR)).1
                  -- Tag 6: ForallE
                  · intro _; apply pwpn_nil; apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Eq; apply pwpn_ifElse
                    · intro _; apply pwpn_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, initLocals, List.getD, List.getElem?_cons_zero, Option.getD_some]
                      refine hDelegate B.h242 decode_spec_242 rfl rfl rfl ?_ (fun _ h => h) (fun _ h => h)
                      by_cases hSp : (g 10).toNat ≤ 0x3BFFFFF0
                      · exact ih.inferForall A1 hI1 e heV1 ⟨by rw [heD1]; exact heR.1, by rw [heD1]; exact heR.2.1, heR.2.2.1, hSp,
                          by rw [heD1]; exact heR.2.2.2.2.1, heR.2.2.2.2.2.1, by rw [heD1]; exact heR.2.2.2.2.2.2⟩
                      · exact (spOverflow_all_pwpn_real (Inv := Inv) B.hSub B.h4 B.h118 B.h206 B.h209 B.h210 B.h240 A1 e heV1 (by omega) (by rw [heD1]; exact heR)).2.1
                    -- Tag 7: LetE
                    · intro _; apply pwpn_nil; apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Eq; apply pwpn_ifElse
                      · intro _; apply pwpn_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, initLocals, List.getD, List.getElem?_cons_zero, Option.getD_some]
                        refine hDelegate B.h243 decode_chk_infer_let rfl rfl rfl ?_ (fun _ h => h) (fun _ h => h)
                        by_cases hSp : (g 10).toNat ≤ 0x3BFFFFF0
                        · exact ih.inferLet A1 hI1 e heV1 ⟨by rw [heD1]; exact heR.1, by rw [heD1]; exact heR.2.1, heR.2.2.1, hSp,
                            by rw [heD1]; exact heR.2.2.2.2.1, heR.2.2.2.2.2.1, by rw [heD1]; exact heR.2.2.2.2.2.2⟩
                        · exact (spOverflow_all_pwpn_real (Inv := Inv) B.hSub B.h4 B.h118 B.h206 B.h209 B.h210 B.h240 A1 e heV1 (by omega) (by rw [heD1]; exact heR)).2.2
                      -- Tag 8: LitNat
                      · intro _; apply pwpn_nil; apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Eq; apply pwpn_ifElse
                        · intro ht8
                          have htag8 : (A.denoteExpr e).tag = 8 := eq_of_bool_it (by simpa [setAt] using ht8)
                          have ⟨a8, b8, c8, heLit⟩ : ∃ a b c, A.denoteExpr e = .litNat a b c := by
                            cases hd : A.denoteExpr e with
                            | litNat a b c => exact ⟨a, b, c, rfl⟩
                            | bvar _ | fvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _ | letE _ _ _ _ | litStr _ | proj _ _ _ | mdata _ => rw [hd] at htag8; cases htag8
                          exact hLitBranch 0 7627086 0 3 rfl (fun nm d hf hlp => by rw [heLit]; exact Spec.HasType.litNat hf hlp) (fun _ h => h) (fun _ h => h)
                        -- Tag 9: LitStr
                        · intro _; apply pwpn_nil; apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Eq; apply pwpn_ifElse
                          · intro ht9
                            have htag9 : (A.denoteExpr e).tag = 9 := eq_of_bool_it (by simpa [setAt] using ht9)
                            have ⟨so, heStr⟩ : ∃ so, A.denoteExpr e = .litStr so := by
                              cases hd : A.denoteExpr e with
                              | litStr so => exact ⟨so, rfl⟩
                              | bvar _ | fvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _ | letE _ _ _ _ | litNat _ _ _ | proj _ _ _ | mdata _ => rw [hd] at htag9; cases htag9
                            exact hLitBranch 0 1769108563 26478 6 rfl (fun nm d hf hlp => by rw [heStr]; exact Spec.HasType.litStr hf hlp) (fun _ h => h) (fun _ h => h)
                          -- Tag 10: Proj
                          · intro _; apply pwpn_nil; apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Eq; apply pwpn_ifElse
                            · intro ht10
                              have htag10 : (A.denoteExpr e).tag = 10 := eq_of_bool_it (by simpa [setAt] using ht10)
                              apply pwpn_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, initLocals, List.getD, List.getElem?_cons_zero, Option.getD_some]
                              obtain ⟨spP, bdP, hEP, hDP, hPP, hRP, hPwpP⟩ :=
                                aux.inferProj_pwpn n A1 hI1 e heV1 (by rw [heD1]; exact htag10) (by rw [heD1]; exact heR)
                              exact hDelegate hEP hDP hPP hRP rfl hPwpP (fun _ h => h) (fun _ h => h)
                            -- Tag 11: MData (recursive call to `ih.inferType`!)
                            · intro _; apply pwpn_nil; apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Eq; apply pwpn_ifElse
                              · intro ht11
                                have htag11 : (A.denoteExpr e).tag = 11 := eq_of_bool_it (by simpa [setAt] using ht11)
                                have hns := A1.expr_node_spec e heV1
                                have ⟨hinnV, heMd⟩ : A1.exprValid (m1.read32 (exprAddr e + 4)) ∧ A.denoteExpr e = .mdata (A1.denoteExpr (m1.read32 (exprAddr e + 4))) := by
                                  cases hd : A1.denoteExpr e with
                                  | mdata inn => rw [hd] at hns heD1; exact ⟨hns.2.1, by rw [← heD1, hns.2.2]⟩
                                  | bvar _ | fvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _ | letE _ _ _ _ | litNat _ _ _ | litStr _ | proj _ _ _ => rw [hd] at heD1; rw [← heD1] at htag11; cases htag11
                                apply pwpn_localGet; simp only [setAt, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
                                refine hDelegate B.h244 dec_244 rfl rfl rfl ?_ (fun _ h => h) (fun _ h => h)
                                exact (ih.inferType A1 hI1 _ hinnV (inferReady0_mdata (by rw [← heMd]; exact heR))).weaken
                                  (fun _ _ h hok ty htk hne => let ⟨A2, hF2, hI2, htyV, hHas⟩ := h hok ty htk hne
                                    ⟨A2, hF2, hI2, htyV, by rw [heD1, heMd]; exact Spec.HasType.mdata hHas⟩)
                              -- Fallback: invalid tag -> set_error + return 0
                              · intro _; apply pwpn_nil; apply pwpn_i32Const; apply pwpn_localGet; apply pwpn_localGet
                                refine pwpn_call_set_error_it B.h4 fun _ _ => ?_; apply pwpn_i32Const; apply pwpn_ret; exact inferPost_ret0

/-- **Step Transformer matching `CoreDttKnotStepContracts.step_inferType`** on `allKernelEnv`! -/
theorem step_inferType_of_pwpn {env : VEnv} {Inv : KnotInv env}
    (aux : InferTypeAuxOps allKernelEnv env Inv) :
    ∀ n, CoreDttKnotState env Inv n → FuelInferSound env Inv (n + 1) := fun n ih _ _ _ A hI e heV heR body hdec => by
  have hEq : body = ⟨9, ast_244⟩ := Option.some.inj (hdec.symm.trans dec_244); subst hEq
  exact infer_type_pwpn allKernelEnv_inferTypeBytecodeEnv aux
    ⟨fun A hI e heV heR => ih.inferType A hI e heV heR _ dec_244, ih.inferApp, ih.inferLam, ih.inferForall, ih.inferLet⟩
    A hI e heV heR

end Proofs.VerifyProfile
