import Proofs.VerifyProfile.WhnfEvalHelpers

/-!
  `Proofs.VerifyProfile.WhnfEvalPwpn` — Wave 27 Track B1:
  Fuel-Indexed `PWPn` Soundness of Real `$whnf_eval` (`spec_183`) over `KnotFrame`
  on BOTH `Generated.All.allKernelEnv` and `GeneratedVerify.verifyKernelEnv`!

  Discharges directly from real Wasm32 bytecode:
  - Preamble (`top_e`, `outer_sp`, `fp = 0`, `mode = 0`) & outer `$dispatch` loop
  - Phase A: null check, 6-tag WHNF fast-path (`0x365`), 2-way WHNF cache probe (`0x35000000`)
    via `$r2_ctx_for` & `$cache_epoch_valid` (`spec_13`)
  - Phase B: `$unwind` loop (`MData` + `App` spine onto Work Stack A via `$r2_spa_push` +
    overflow bailout), `$whnfBetaInstrs`, `LetE` zeta (`$expr_instantiate1`) + `FVar` local-let
    zeta (`$lctx_get_val`), `Proj`/`Const` dispatch
  - Epilogue: `$r2_rebuild_app` + `g 33` restore + `$r2_whnf_cache_store`
  - Phase C: `fp == 0` return + frame-pop continuation (`loopRest`)
  producing `step_whnfEval_of_pwpn` (closing the 16th and FINAL recursive step of
  `CoreDttKnotStepContracts`!) and `verify_whnf_eval_pwpn` on `verifyKernelEnv`.
-/

namespace Proofs.VerifyProfile

open Wasm Wasm.Hoare Kernel Spec Generated.All Generated.Vertical Generated.Decoded
open Proofs.VerticalCore Proofs.VerticalLeaf Proofs.DeclAlloc Proofs.VerticalF2 Proofs.VerticalF3
open Proofs.CoreDttSound
open Proofs.WhnfDefEqSound (pwpn_localGet_step whnfPhaseAInstrs whnfUnwindInstrs whnfBetaInstrs
  whnfZetaFVarInstrs whnfEpilogueInstrs whnfSlotAddr SpaArgsLayout decode_whnf_eval_core)

/-- **Flagship Fuel-Indexed `PWPn` Theorem (`whnf_eval_pwpn`)**:
    Proves `$whnf_eval` (`spec_183`) soundness at fuel `n + 1` directly on the real decoded
    `whnfEvalStructuredInstrs` AST over `KnotFrame` for ANY `envM` satisfying
    `WhnfEvalBytecodeEnv envM` (BOTH `Generated.All.allKernelEnv` AND `GeneratedVerify.verifyKernelEnv`!). -/
theorem whnf_eval_pwpn {envM : ModuleEnv} {env : VEnv} {Inv : KnotInv env} {n : Nat}
    (B : WhnfEvalBytecodeEnv envM) (aux : WhnfEvalAuxOps envM env Inv)
    {projBody constBody loopRest afterLoop : List Instr}
    {m0 g0 lctx} (A0 : ArenaValid m0 g0 env lctx) (hI0 : Inv A0)
    (e0 mode0 : UInt32) (he0V : A0.exprValid e0)
    (hSpaStat : ∀ {m m' : ByteMem} {g : Nat → UInt32} (A : ArenaValid m g env lctx) (A' : ArenaValid m' g env lctx)
      {spRec spEnd : UInt32} {args : List VExpr},
      SpaArgsLayout A spRec spEnd args → A'.exprValid = A.exprValid → A'.denoteExpr = A.denoteExpr →
      (∀ x : UInt32, 0x2C ≤ x.toNat → m'.read8 x = m.read8 x) → SpaArgsLayout A' spRec spEnd args) :
    PWPn envM (n + 1) (whnfEvalStructuredInstrs projBody constBody loopRest afterLoop)
      ⟨initLocals [e0, mode0], g0, m0, []⟩ (WhnfPost Inv A0 e0) := by
  unfold whnfEvalStructuredInstrs
  apply pwpn_localGet_step; apply pwpn_localSet
  apply pwpn_globalGet; apply pwpn_localSet
  apply pwpn_i32Const; apply pwpn_localSet
  apply pwpn_i32Const; apply pwpn_localSet
  refine pwpn_loop (WhnfDispInv Inv A0 e0)
    ⟨A0, KnotFrame.refl A0, hI0, rfl, rfl, fun _ => ⟨he0V, fun _ => Spec.IsDefEq.refl _⟩, fun h => absurd rfl h⟩
    fun s hD => ?_
  obtain ⟨A, hFA, hIA, hstkA, hl2A, hM0, hMNe0⟩ := hD
  rcases s with ⟨l, g, m, stk⟩; dsimp only at hstkA hl2A hM0 hMNe0; subst hstkA
  -- Continuation after `block $frame_return` (Phase C: `fp == 0` return or `loopRest`)
  let AfterDisp : CtrlPred := fun c2 s2 => match c2 with
    | .normal => PWPn envM n afterLoop s2 (WhnfPost Inv A0 e0)
    | .br 0 => WhnfDispInv Inv A0 e0 s2 | .br (d + 1) => WhnfPost Inv A0 e0 (.br d) s2
    | .ret => WhnfPost Inv A0 e0 .ret s2
  let AfterFR : CtrlPred := fun c s1 => match c with
    | .normal | .br 0 =>
      PWPn envM n (.localGet 4 :: .i32Eqz :: .ifElse .empty [.localGet 14, .ret] [] :: loopRest) s1 AfterDisp
    | .br (d + 1) => AfterDisp (.br d) s1
    | .ret => AfterDisp .ret s1
  have hExitFR : ∀ {mR gR} (AR : ArenaValid mR gR env lctx), KnotFrame A0 AR → Inv AR → ∀ (lR : Nat → UInt32),
      lR 2 = e0 →
      (lR 4 = 0 → AR.exprValid (lR 14) ∧ Spec.IsDefEq env lctx (A0.denoteExpr e0) (AR.denoteExpr (lR 14))) →
      PWPn envM n (.localGet 4 :: .i32Eqz :: .ifElse .empty [.localGet 14, .ret] [] :: loopRest)
        ⟨lR, gR, mR, []⟩
        (fun c2 s2 => match c2 with
          | .normal => PWPn envM n afterLoop s2 (WhnfPost Inv A0 e0)
          | .br 0 => WhnfDispInv Inv A0 e0 s2 | .br (d + 1) => WhnfPost Inv A0 e0 (.br d) s2
          | .ret => WhnfPost Inv A0 e0 .ret s2) := by
    intro mR gR AR hFR hIR lR hl2R hfp0R
    apply pwpn_localGet; apply pwpn_i32Eqz; apply pwpn_ifElse
    · intro hfpZ
      have h4z : lR 4 = 0 := beq_iff_eq.mp (by cases hb : (lR 4 == 0) <;> simp [hb, boolToU32] at hfpZ ⊢)
      obtain ⟨h14V, h14Eq⟩ := hfp0R h4z
      apply pwpn_localGet; apply pwpn_ret; exact whnfPost_single AR hFR hIR h14V h14Eq
    · intro hfpNz; apply pwpn_nil
      have h4ne : lR 4 ≠ 0 := fun h0 => by simp [h0, boolToU32] at hfpNz
      exact aux.hLoopRest n loopRest A0 AR e0 lR _ hFR hIR hl2R h4ne (fun _ h => h) (fun _ h => h)
  -- Helper for Epilogue (`whnfEpilogueInstrs`) exiting `block $frame_return`
  let hEpilogue : ∀ {mE gE} (AE : ArenaValid mE gE env lctx) (lE : Nat → UInt32),
      WhnfMainState Inv A0 AE e0 lE → PWPn envM n whnfEpilogueInstrs ⟨lE, gE, mE, []⟩ AfterFR :=
    fun AE lE hME => whnfEpilogue_pwpn aux A0 e0 hExitFR AE lE hME
  -- Helper for Phase B (`mode != 2`) + Epilogue
  have hAfterPhaseA : ∀ {mP gP} (AP : ArenaValid mP gP env lctx) (lP : Nat → UInt32),
      WhnfMainState Inv A0 AP e0 lP →
      PWPn envM n (.localGet 6 :: .i32Const 2 :: .i32Ne ::
        .ifElse .empty [.block .empty [.loop .empty (whnfUnwindInstrs ++ whnfBetaInstrs ++ whnfZetaFVarInstrs ++
          [.localGet 11, .i32Const 10, .i32Eq, .ifElse .empty projBody [],
           .localGet 11, .i32Const 3, .i32Eq, .ifElse .empty constBody [], .br 1])]] [] ::
        whnfEpilogueInstrs) ⟨lP, gP, mP, []⟩ AfterFR := by
    intro mP gP AP lP hMP
    apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Ne; apply pwpn_ifElse
    · intro _
      apply pwpn_block
      let MainInv : StatePred := fun s =>
        ∃ (AM : ArenaValid s.mem s.globals env lctx), WhnfMainState Inv A0 AM e0 s.locals ∧ s.stack = []
      refine pwpn_loop MainInv ⟨AP, hMP, rfl⟩ fun sM hIM => ?_
      obtain ⟨AM, hMS, hstkM⟩ := hIM
      rcases sM with ⟨lM, gM, mM, stkM⟩; dsimp only at hMS hstkM; subst hstkM
      simp only [whnfUnwindInstrs, List.cons_append, List.nil_append]
      apply pwpn_block
      refine pwpn_loop MainInv ⟨AM, hMS, rfl⟩ fun sU hIU => ?_
      obtain ⟨AU, ⟨hFU, hIU', hl2U, h8VU, h10VU, hfpU, argsU, hSpaU, hAppEqU⟩, hstkU⟩ := hIU
      rcases sU with ⟨lU, gU, mU, stkU⟩; dsimp only at hFU hIU' hl2U h8VU h10VU hfpU hSpaU hAppEqU hstkU; subst hstkU
      apply pwpn_localGet
      refine pwpn_call_exprField_we AU h10VU (off := 0) (by decide) B.h123 dec_123_we rfl rfl ?_
      rw [UInt32.add_zero, AU.expr_tag_eq _ h10VU]; apply pwpn_localSet
      -- Tag 11: MData unwind
      apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Eq; apply pwpn_ifElse
      · intro ht11
        have htag11 : (AU.denoteExpr (lU 10)).tag = 11 := eq_of_bool_we (by simpa [setAt] using ht11)
        have hns := AU.expr_node_spec (lU 10) h10VU
        have ⟨hinnV, heMd⟩ : AU.exprValid (mU.read32 (exprAddr (lU 10) + 4)) ∧
            AU.denoteExpr (lU 10) = .mdata (AU.denoteExpr (mU.read32 (exprAddr (lU 10) + 4))) := by
          cases hd : AU.denoteExpr (lU 10) with
          | mdata inn => rw [hd] at hns; exact ⟨hns.2.1, by rw [hns.2.2]⟩
          | bvar _ | fvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _ | letE _ _ _ _ | litNat _ _ _ | litStr _ | proj _ _ _ =>
            rw [hd] at htag11; cases htag11
        apply pwpn_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
        refine pwpn_call_exprField_we AU h10VU (off := 4) (by decide) B.h124 dec_124_we rfl rfl ?_
        apply pwpn_localSet; apply pwpn_i32Const; apply pwpn_localSet; apply pwpn_br
        refine ⟨AU, ⟨hFU, hIU', by simp [setAt, hl2U], by simp [setAt, h8VU], by simp [setAt, hinnV],
          fun h4z => by simp [setAt]; exact hfpU (by simpa [setAt] using h4z),
          argsU, by simp [setAt]; exact hSpaU, by
            simp only [setAt, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
            exact Spec.IsDefEq.trans hAppEqU (isDefEq_mkAppList_congr (by rw [heMd]; exact Spec.IsDefEq.mdata _))⟩, rfl⟩
      -- Tag 4: App unwind onto Work Stack A
      · intro _; apply pwpn_nil; apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Eq; apply pwpn_ifElse
        · intro ht4
          have htag4 : (AU.denoteExpr (lU 10)).tag = 4 := eq_of_bool_we (by simpa [setAt] using ht4)
          have hns := AU.expr_node_spec (lU 10) h10VU
          have ⟨fnV, argV, hargV, hargD, heApp⟩ : ∃ fnV argV,
              AU.exprValid (mU.read32 (exprAddr (lU 10) + 8)) ∧
              AU.denoteExpr (mU.read32 (exprAddr (lU 10) + 8)) = argV ∧
              AU.denoteExpr (lU 10) = .app fnV argV := by
            cases hd : AU.denoteExpr (lU 10) with
            | app fn arg => rw [hd] at hns; exact ⟨fn, arg, hns.2.2.2.1, hns.2.2.2.2, rfl⟩
            | bvar _ | fvar _ | sort _ | const _ _ | lam _ _ _ _ | forallE _ _ _ _ | letE _ _ _ _ | litNat _ _ _ | litStr _ | proj _ _ _ | mdata _ =>
              rw [hd] at htag4; cases htag4
          apply pwpn_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
          refine pwpn_call_exprField_we AU h10VU (off := 8) (by decide) B.h125 dec_125_we rfl rfl ?_
          obtain ⟨spP, bdP, hEP, hDP, hPP, hRP, hPwpP⟩ := aux.spaPush_pwp AU hIU' (lU 9) _ argsU hargV hSpaU
          refine pwpn_call_step_le hEP (fun b h => Option.some.inj (h.symm.trans hDP)) (by rw [hPP]; rfl) (fun f _ => hPwpP f) ?_
          intro cbP stP hcbP hPostP rvP hrvP
          cases hstkP : stP.stack with | nil => rw [hstkP, hRP] at hrvP; cases hrvP | cons rP _ =>
            rw [hstkP, hRP] at hrvP; simp only [takeResults, Option.some.injEq] at hrvP; subst hrvP
            obtain ⟨AP1, hFP1, hIP1, hPushOk⟩ := hPostP hcbP rP (by simp [hstkP, takeResults])
            have hF0P1 := KnotFrame.trans hFU hFP1
            apply pwpn_i32Eqz; apply pwpn_ifElse
            · intro _
              apply pwpn_localGet; apply pwpn_globalSet
              obtain ⟨AP2, hFP2, hIP2, hEVP2, hDEP2⟩ := aux.hScratchMod (g' := setAt stP.globals 9 (lU 3)) AP1 hIP1 rfl (fun _ _ => rfl)
                (fun i h9 _ _ _ => by dsimp only [setAt]; rw [beq_false_of_ne h9]; rfl) rfl (fun _ _ _ => rfl)
              apply pwpn_localGet; apply pwpn_ret
              have ⟨he0VP1, he0DP1⟩ := hF0P1.1.1 e0 he0V
              exact whnfPost_single AP2 (KnotFrame.trans hF0P1 hFP2) hIP2
                (by simp [setAt, hl2U, hEVP2, he0VP1]) (by simp [setAt, hl2U, hDEP2, he0DP1]; exact Spec.IsDefEq.refl _)
            · intro hPushNz; apply pwpn_nil
              have hrPne : rP ≠ 0 := fun h0 => by simp [h0, boolToU32] at hPushNz
              have hSpa1 := hPushOk hrPne
              have ⟨h10VP1, h10DP1⟩ := hFP1.1.1 (lU 10) h10VU
              have ⟨h8VP1, h8DP1⟩ := hFP1.1.1 (lU 8) h8VU
              have hnsP1 := AP1.expr_node_spec (lU 10) h10VP1
              rw [h10DP1, heApp] at hnsP1
              have hfnVP1 : AP1.exprValid (stP.mem.read32 (exprAddr (lU 10) + 4)) := hnsP1.2.1
              have hfnDP1 : AP1.denoteExpr (stP.mem.read32 (exprAddr (lU 10) + 4)) = fnV := hnsP1.2.2.1
              apply pwpn_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
              refine pwpn_call_exprField_we AP1 h10VP1 (off := 4) (by decide) B.h124 dec_124_we rfl rfl ?_
              apply pwpn_localSet; apply pwpn_br
              refine ⟨AP1, ⟨hF0P1, hIP1, by simp [setAt, hl2U], by simp [setAt, h8VP1], by simp [setAt, hfnVP1],
                fun h4z => by simp [setAt, h8DP1]; exact hfpU (by simpa [setAt] using h4z),
                AU.denoteExpr (mU.read32 (exprAddr (lU 10) + 8)) :: argsU, by simp [setAt]; exact hSpa1, by
                  simp only [setAt, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, h8DP1, hfnDP1, hargD]
                  dsimp only [VExpr.mkAppList]; rw [← heApp]; exact hAppEqU⟩, rfl⟩
        -- Exit `$unwind_done` -> compute `nargs`, `tag`, then Beta -> Zeta/FVar -> Proj/Const -> `.br 1`
        · intro _; apply pwpn_nil; apply pwpn_br
          apply pwpn_globalGet; apply pwpn_localGet; apply pwpn_i32Sub; apply pwpn_i32Const; apply pwpn_i32ShrU; apply pwpn_localSet
          apply pwpn_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
          refine pwpn_call_exprField_we AU h10VU (off := 0) (by decide) B.h123 dec_123_we rfl rfl ?_
          rw [UInt32.add_zero, AU.expr_tag_eq _ h10VU]; apply pwpn_localSet
          rw [List.append_assoc]
          refine pwpn_seq (aux.hBetaBlock n A0 AU e0 _ _
            ⟨hFU, hIU', by simp [setAt, hl2U], by simp [setAt, h8VU], by simp [setAt, h10VU],
             fun h4z => by simp [setAt]; exact hfpU (by simpa [setAt] using h4z),
             argsU, by simp [setAt]; exact hSpaU, by simp [setAt]; exact hAppEqU⟩ (by simp [setAt]) (by simp [setAt, show ((2 : UInt32) &&& 31) = 2 from rfl]) ?_)
          intro stB AB hMB hstkB
          rcases stB with ⟨lB, gB, mB, stkB⟩; dsimp only at hMB hstkB; subst hstkB
          refine ⟨fun hl11 => ?_, ⟨AB, hMB, rfl⟩, pwpn_nil (hEpilogue AB lB hMB)⟩
          obtain ⟨hFB, hIB, hl2B, h8VB, h10VB, hfpB, argsB, hSpaB, hAppEqB⟩ := hMB
          simp only [whnfZetaFVarInstrs, List.cons_append, List.nil_append]
          apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Eq; apply pwpn_ifElse
          · intro ht7
            have htag7 : (AB.denoteExpr (lB 10)).tag = 7 := by rw [← hl11]; exact eq_of_bool_we ht7
            have hns := AB.expr_node_spec (lB 10) h10VB
            have ⟨hvalV, hbdV, hLetEq⟩ : AB.exprValid (mB.read32 (exprAddr (lB 10) + 12)) ∧
                AB.exprValid (mB.read32 (exprAddr (lB 10) + 16)) ∧
                ∃ nm ty, AB.denoteExpr (lB 10) = .letE nm ty (AB.denoteExpr (mB.read32 (exprAddr (lB 10) + 12))) (AB.denoteExpr (mB.read32 (exprAddr (lB 10) + 16))) := by
              cases hd : AB.denoteExpr (lB 10) with
              | letE nm ty val bd => rw [hd] at hns; exact ⟨hns.2.2.2.2.1, hns.2.2.2.2.2.2.1, nm, ty, by rw [hns.2.2.2.2.2.1, hns.2.2.2.2.2.2.2]⟩
              | bvar _ | fvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _ | litNat _ _ _ | litStr _ | proj _ _ _ | mdata _ => rw [hd] at htag7; cases htag7
            apply pwpn_localGet; refine pwpn_call_exprField_we AB h10VB (off := 16) (by decide) B.h127 dec_127_we rfl rfl ?_
            apply pwpn_localGet; refine pwpn_call_exprField_we AB h10VB (off := 12) (by decide) B.h126 dec_126_we rfl rfl ?_
            obtain ⟨spI, bdI, hEI, hDI, hPI, hRI, hPwpI⟩ := aux.inst1_pwp AB hIB _ _ (lB 9) argsB hbdV hvalV hSpaB
            refine pwpn_call_step_le hEI (fun b h => Option.some.inj (h.symm.trans hDI)) (by rw [hPI]; rfl) (fun f _ => hPwpI f) ?_
            intro cbI stI hcbI hPostI rvI hrvI
            cases hstkI : stI.stack with | nil => rw [hstkI, hRI] at hrvI; cases hrvI | cons rI _ =>
              rw [hstkI, hRI] at hrvI; simp only [takeResults, Option.some.injEq] at hrvI; subst hrvI
              obtain ⟨AI, hFI, hII, hSpaI, hrIV, hrID⟩ := hPostI hcbI rI (by simp [hstkI, takeResults])
              apply pwpn_localSet; apply pwpn_i32Const; apply pwpn_localSet; apply pwpn_i32Const
              refine pwpn_call_stat_inc_we B.h7 aux AI hII (by decide) (by decide) fun mS AS hFS hIS hEVS hDES hdisjS => ?_
              apply pwpn_br
              have hF0S := KnotFrame.trans hFB (KnotFrame.trans hFI hFS)
              have ⟨h8VI, h8DI⟩ := hFI.1.1 (lB 8) h8VB
              obtain ⟨nm, ty, hLetD⟩ := hLetEq
              refine ⟨AS, ⟨hF0S, hIS, by simp [setAt, hl2B], by simp [setAt, hEVS, h8VI], by simp [setAt, hEVS, hrIV],
                fun h4z => by simp [setAt, hDES, h8DI]; exact hfpB (by simpa [setAt] using h4z),
                argsB, by simp [setAt]; exact hSpaStat AI AS hSpaI hEVS hDES hdisjS, by
                  simp only [setAt, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hDES, h8DI, hrID]
                  exact Spec.IsDefEq.trans hAppEqB (isDefEq_mkAppList_congr (by rw [hLetD]; exact Spec.IsDefEq.zeta _ _ _ _))⟩, rfl⟩
          · intro _; apply pwpn_nil; apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Eq; apply pwpn_ifElse
            · intro ht1
              have htag1 : (AB.denoteExpr (lB 10)).tag = 1 := by rw [← hl11]; exact eq_of_bool_we ht1
              have hns := AB.expr_node_spec (lB 10) h10VB
              have hfvD : AB.denoteExpr (lB 10) = .fvar (mB.read32 (exprAddr (lB 10) + 4)) := by
                cases hd : AB.denoteExpr (lB 10) with
                | fvar id => rw [hd] at hns; rw [hns.2]
                | bvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _ | letE _ _ _ _ | litNat _ _ _ | litStr _ | proj _ _ _ | mdata _ => rw [hd] at htag1; cases htag1
              apply pwpn_localGet; refine pwpn_call_exprField_we AB h10VB (off := 4) (by decide) B.h124 dec_124_we rfl rfl ?_
              apply pwpn_localSet; apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32GeU
              apply pwpn_localGet; apply pwpn_globalGet; apply pwpn_i32LeU; apply pwpn_i32And; apply pwpn_ifElse
              · intro hRng
                obtain ⟨hge1B, hle6B⟩ := and2_true_we (by simpa [setAt] using hRng)
                have hge1 : 1 ≤ (mB.read32 (exprAddr (lB 10) + 4)).toNat := of_decide_eq_true hge1B
                have hle6 : mB.read32 (exprAddr (lB 10) + 4) ≤ gB 6 := of_decide_eq_true hle6B
                apply pwpn_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
                refine pwpn_call_lctx_get_val_we B.h19 ?_
                apply pwpn_localSet; apply pwpn_localGet; apply pwpn_ifElse
                · intro hValNz
                  have hvNe0 : mB.read32 (lctxAddr (mB.read32 (exprAddr (lB 10) + 4)) + 4) ≠ 0 :=
                    bne_iff_ne.mp (by simpa [setAt] using hValNz)
                  obtain ⟨hvV, hvEq⟩ := aux.lctxVal_sound AB hIB _ hge1 hle6 hvNe0
                  apply pwpn_localGet; apply pwpn_localSet; apply pwpn_i32Const; apply pwpn_localSet; apply pwpn_i32Const
                  refine pwpn_call_stat_inc_we B.h7 aux AB hIB (by decide) (by decide) fun mS AS hFS hIS hEVS hDES hdisjS => ?_
                  apply pwpn_br
                  refine ⟨AS, ⟨KnotFrame.trans hFB hFS, hIS, by simp [setAt, hl2B], by simp [setAt, hEVS, h8VB],
                    by simp [setAt, hEVS, hvV], fun h4z => by simp [setAt, hDES]; exact hfpB (by simpa [setAt] using h4z),
                    argsB, by simp [setAt]; exact hSpaStat AB AS hSpaB hEVS hDES hdisjS, by
                      simp only [setAt, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hDES]
                      exact Spec.IsDefEq.trans hAppEqB (isDefEq_mkAppList_congr (by rw [hfvD]; exact hvEq))⟩, rfl⟩
                · intro _; apply pwpn_nil; apply pwpn_nil; apply pwpn_br
                  exact pwpn_nil (hEpilogue AB _ ⟨hFB, hIB, by simpa [setAt] using hl2B, by simpa [setAt] using h8VB, by simpa [setAt] using h10VB,
                    fun h4z => by simpa [setAt] using hfpB (by simpa [setAt] using h4z), argsB, by simpa [setAt] using hSpaB, by simpa [setAt] using hAppEqB⟩)
              · intro _; apply pwpn_nil; apply pwpn_br
                exact pwpn_nil (hEpilogue AB _ ⟨hFB, hIB, by simpa [setAt] using hl2B, by simpa [setAt] using h8VB, by simpa [setAt] using h10VB,
                  fun h4z => by simpa [setAt] using hfpB (by simpa [setAt] using h4z), argsB, by simpa [setAt] using hSpaB, by simpa [setAt] using hAppEqB⟩)
            · intro _; apply pwpn_nil
              exact aux.hProjConstBlock n projBody constBody A0 AB e0 lB _
                ⟨hFB, hIB, hl2B, h8VB, h10VB, hfpB, argsB, hSpaB, hAppEqB⟩
                (fun st' A' hM' hstk' => by
                  rcases st' with ⟨l', g', m', stk'⟩; dsimp only at hM' hstk'; subst hstk'
                  exact ⟨pwpn_nil (pwpn_nil (hEpilogue A' l' hM')), ⟨A', hM', rfl⟩, pwpn_nil (hEpilogue A' l' hM')⟩)
                (fun _ h => h)
    · intro _; apply pwpn_nil; exact hEpilogue AP lP hMP
  -- Now prove `block $frame_return`: Phase A (`mode == 0`) -> Phase B -> Epilogue
  apply pwpn_block
  apply pwpn_localGet; apply pwpn_i32Eqz; apply pwpn_ifElse
  · intro hm0
    have hl6z : l 6 = 0 := beq_iff_eq.mp (by cases hb : (l 6 == 0) <;> simp [hb, boolToU32] at hm0 ⊢)
    obtain ⟨hl0V, hl0Eq⟩ := hM0 hl6z
    unfold whnfPhaseAInstrs
    apply pwpn_localGet; apply pwpn_i32Eqz; apply pwpn_ifElse
    · intro hl0z; exact absurd (beq_iff_eq.mp (by cases hb : (l 0 == 0) <;> simp [hb, boolToU32] at hl0z ⊢)) (A.expr_valid_ne0 _ hl0V)
    · intro _; apply pwpn_nil
      apply pwpn_i32Const; apply pwpn_i32Const; apply pwpn_localGet
      refine pwpn_call_exprField_we A hl0V (off := 0) (by decide) B.h123 dec_123_we rfl rfl ?_
      apply pwpn_i32Shl; apply pwpn_i32And; apply pwpn_ifElse
      · intro _; apply pwpn_localGet; apply pwpn_localSet; apply pwpn_br
        exact hExitFR A hFA hIA _ (by simp [setAt, hl2A])
          (fun h4z => ⟨by simp [setAt, hl0V], by simp [setAt]; exact hl0Eq (by simpa [setAt] using h4z)⟩)
      · intro _; apply pwpn_nil
        apply pwpn_i32Const; apply pwpn_localSet; apply pwpn_i32Const; apply pwpn_localSet; apply pwpn_i32Const; apply pwpn_localSet
        have hAfterCache : ∀ {mC gC} (AC : ArenaValid mC gC env lctx), KnotFrame A0 AC → Inv AC →
            AC.exprValid (l 0) → (l 4 = 0 → Spec.IsDefEq env lctx (A0.denoteExpr e0) (AC.denoteExpr (l 0))) →
            ∀ (lC : Nat → UInt32), lC 0 = l 0 → lC 2 = e0 → lC 4 = l 4 →
            PWPn envM n [.localGet 0, .localSet 8, .globalGet 9, .localSet 9, .localGet 0, .localSet 10, .i32Const 0, .localSet 13]
              ⟨lC, gC, mC, []⟩ (fun c st1 => match c with
                | .normal | .br 0 => PWPn envM n (.localGet 6 :: .i32Const 2 :: .i32Ne ::
                    .ifElse .empty [.block .empty [.loop .empty (whnfUnwindInstrs ++ whnfBetaInstrs ++ whnfZetaFVarInstrs ++
                      [.localGet 11, .i32Const 10, .i32Eq, .ifElse .empty projBody [],
                       .localGet 11, .i32Const 3, .i32Eq, .ifElse .empty constBody [], .br 1])]] [] ::
                    whnfEpilogueInstrs) st1 AfterFR
                | .br (d + 1) => AfterFR (.br d) st1 | .ret => AfterFR .ret st1) := by
          intro mC gC AC hFC hIC h0VC h0EqC lC hc0 hc2 hc4
          apply pwpn_localGet; apply pwpn_localSet; apply pwpn_globalGet; apply pwpn_localSet
          apply pwpn_localGet; apply pwpn_localSet; apply pwpn_i32Const; apply pwpn_localSet; apply pwpn_nil
          refine hAfterPhaseA AC _ ⟨hFC, hIC, by simp [setAt, hc2], by simp [setAt, hc0, h0VC], by simp [setAt, hc0, h0VC],
            fun h4z => by simp [setAt, hc0]; exact h0EqC (by simpa [setAt, hc4] using h4z),
            [], ⟨Nat.le_refl _, by simp [setAt], by decide, fun _ _ hk => by cases hk⟩,
            by simp [setAt, hc0]; exact Spec.IsDefEq.refl _⟩
        apply pwpn_localGet; apply pwpn_ifElse
        · intro _
          apply pwpn_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨spC, bdC, hEC, hDC, hPC, hRC, hPwpC⟩ := aux.r2CtxFor_pwp A hIA (l 0) hl0V
          refine pwpn_call_step_le hEC (fun b h => Option.some.inj (h.symm.trans hDC)) (by rw [hPC]; rfl) (fun f _ => hPwpC f) ?_
          intro cbC stC hcbC hPostC rvC hrvC
          cases hstkC : stC.stack with | nil => rw [hstkC, hRC] at hrvC; cases hrvC | cons ck _ =>
            rw [hstkC, hRC] at hrvC; simp only [takeResults, Option.some.injEq] at hrvC; subst hrvC
            obtain ⟨hmC, hgC, hckEq⟩ := hPostC hcbC ck (by simp [hstkC, takeResults]); rw [hmC, hgC]
            apply pwpn_localSet
            apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Mul
            apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Mul; apply pwpn_i32Xor; apply pwpn_localSet
            apply pwpn_localGet; apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32ShrU; apply pwpn_i32Xor
            apply pwpn_i32Const; apply pwpn_i32And; apply pwpn_localSet
            apply pwpn_i32Const; apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Shl; apply pwpn_i32Add; apply pwpn_localSet
            apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Add; apply pwpn_localSet
            let hHash := (l 0 * 0x9e3779b1) ^^^ (ck * 0x85ebca6b)
            let setIdx := (hHash ^^^ (hHash >>> 16)) &&& 0x1fff
            have hsetLt : setIdx.toNat < 8192 := setIdx_lt_8192 _
            have hsl0 : (0x35000000 : UInt32) + (setIdx <<< 5) = whnfSlotAddr setIdx 0 := by unfold whnfSlotAddr; simp [UInt32.add_zero]
            have hsl1 : (0x35000000 : UInt32) + (setIdx <<< 5) + 16 = whnfSlotAddr setIdx 1 := by unfold whnfSlotAddr; rfl
            have hProbeWay : ∀ (locSlot : Nat) (way : Nat) (hw : way < 2) (lW : Nat → UInt32) (restIs : List Instr) (QW : CtrlPred),
                lW 0 = l 0 → lW 2 = e0 → lW 4 = l 4 → lW 22 = ck → lW locSlot = whnfSlotAddr setIdx way →
                (∀ st1, AfterFR (.br 0) st1 → QW (.br 2) st1) → PWPn envM n restIs ⟨lW, g, m, []⟩ QW →
                PWPn envM n (.localGet locSlot :: .i32Load 2 0 :: .localGet 0 :: .i32Eq ::
                  .ifElse .empty [.localGet locSlot, .i32Load 2 12, .localGet 22, .i32Eq,
                    .localGet locSlot, .i32Load 2 8, .call FuncId.cache_epoch_valid, .i32And,
                    .ifElse .empty [.localGet locSlot, .i32Load 2 4, .localSet 14, .br 4] []] [] :: restIs)
                  ⟨lW, g, m, []⟩ QW := by
              intro locSlot way hw lW restIs QW hw0 hw2 hw4 hw22 hwS hBr2 hMiss
              apply pwpn_localGet; apply pwpn_i32Load; intro ea0 hea0 _; apply pwpn_localGet; apply pwpn_i32Eq; apply pwpn_ifElse
              · intro heq0
                have hKeyEq : m.read32 (whnfSlotAddr setIdx way) = l 0 := by
                  rw [hwS] at hea0; rw [(effAddr_eq_we hea0).trans (UInt32.add_zero _), hw0] at heq0; exact eq_of_bool_we heq0
                apply pwpn_localGet; apply pwpn_i32Load; intro ea12 hea12 _; apply pwpn_localGet; apply pwpn_i32Eq
                apply pwpn_localGet; apply pwpn_i32Load; intro ea8 hea8 _
                refine pwpn_call_cache_epoch_valid_we B.h13 ?_; apply pwpn_i32And; apply pwpn_ifElse
                · intro hHit
                  rw [hwS] at hea12 hea8; rw [effAddr_eq_we hea12, effAddr_eq_we hea8, hw22] at hHit
                  obtain ⟨hctxB, hepB⟩ := and2_true_we hHit
                  have hctxEq : m.read32 (whnfSlotAddr setIdx way + 12) = r2CtxForKey m g (m.read32 (whnfSlotAddr setIdx way)) := by
                    rw [hKeyEq, ← hckEq]; exact beq_iff_eq.mp hctxB
                  obtain ⟨hresV, hresEq⟩ := aux.hWhnfCache A hIA setIdx way hsetLt hw (hKeyEq.symm ▸ hl0V) hctxEq hepB
                  rw [hKeyEq] at hresEq
                  apply pwpn_localGet; apply pwpn_i32Load; intro ea4 hea4 _; apply pwpn_localSet; apply pwpn_br
                  rw [hwS] at hea4; rw [effAddr_eq_we hea4]
                  exact hBr2 _ (hExitFR A hFA hIA _ (by simp [setAt, hw2])
                    (fun h4z => ⟨by simp [setAt, hresV], by simp [setAt]; exact Spec.IsDefEq.trans (hl0Eq (by simpa [setAt, hw4] using h4z)) hresEq⟩))
                · intro _; apply pwpn_nil; apply pwpn_nil; exact hMiss
              · intro _; apply pwpn_nil; exact hMiss
            refine hProbeWay 25 0 (by decide) _ _ _ (by simp [setAt]) (by simp [setAt, hl2A]) (by simp [setAt]) (by simp [setAt]) (by simp [setAt]; exact hsl0) (fun _ h => h) ?_
            refine hProbeWay 26 1 (by decide) _ _ _ (by simp [setAt]) (by simp [setAt, hl2A]) (by simp [setAt]) (by simp [setAt]) (by simp [setAt]; exact hsl1) (fun _ h => h) ?_
            apply pwpn_globalGet; apply pwpn_localSet; apply pwpn_i32Const; apply pwpn_globalSet
            apply pwpn_i32Const; apply pwpn_localSet; apply pwpn_nil
            obtain ⟨AC, hFC, hIC, hEVC, hDEC⟩ := aux.hScratchMod (g' := setAt g 33 0) A hIA rfl (fun _ _ => rfl)
              (fun i _ _ h33 _ => by dsimp only [setAt]; rw [beq_false_of_ne h33]; rfl) rfl (fun _ _ _ => rfl)
            exact hAfterCache AC (KnotFrame.trans hFA hFC) hIC (by rw [hEVC]; exact hl0V)
              (fun h4z => by rw [hDEC]; exact hl0Eq h4z) _ (by simp [setAt]) (by simp [setAt, hl2A]) (by simp [setAt])
        · intro _; apply pwpn_nil
          exact hAfterCache A hFA hIA hl0V hl0Eq _ (by simp [setAt]) (by simp [setAt, hl2A]) (by simp [setAt])
  · intro hmNe0; apply pwpn_nil
    have hl6ne : l 6 ≠ 0 := fun h0 => by simp [h0, boolToU32] at hmNe0
    obtain ⟨h8V, h10V, ⟨args, hSpa, hAppEq⟩, hfp⟩ := hMNe0 hl6ne
    dsimp only; exact hAfterPhaseA A l ⟨hFA, hIA, hl2A, h8V, h10V, hfp, args, hSpa, hAppEq⟩

/-- **Step Transformer matching `CoreDttKnotStepContracts.step_whnfEval`** on `allKernelEnv`! -/
theorem step_whnfEval_of_pwpn {env : VEnv} {Inv : KnotInv env}
    (aux : WhnfEvalAuxOps allKernelEnv env Inv)
    (hSpaStat : ∀ {m m' : ByteMem} {g : Nat → UInt32} {lctx} (A : ArenaValid m g env lctx) (A' : ArenaValid m' g env lctx)
      {spRec spEnd : UInt32} {args : List VExpr},
      SpaArgsLayout A spRec spEnd args → A'.exprValid = A.exprValid → A'.denoteExpr = A.denoteExpr →
      (∀ x : UInt32, 0x2C ≤ x.toNat → m'.read8 x = m.read8 x) → SpaArgsLayout A' spRec spEnd args) :
    ∀ n, CoreDttKnotState env Inv n → FuelWhnfEvalSound env Inv (n + 1) := fun _ _ _ _ _ A hI e mode heV _ hdec => by
  obtain ⟨projBody, constBody, loopRest, afterLoop, hEq⟩ := decode_whnf_eval_core hdec; subst hEq
  exact whnf_eval_pwpn allKernelEnv_whnfEvalBytecodeEnv aux A hI e mode heV hSpaStat

/-- **Direct `VERIFY_PROFILE=1` `$whnf_eval` (`GeneratedVerify.spec_183`, 0 `call_indirect`)**. -/
theorem verify_whnf_eval_pwpn {env : VEnv} {Inv : KnotInv env} {n : Nat}
    (aux : WhnfEvalAuxOps GeneratedVerify.verifyKernelEnv env Inv)
    (hSpaStat : ∀ {m m' : ByteMem} {g : Nat → UInt32} {lctx} (A : ArenaValid m g env lctx) (A' : ArenaValid m' g env lctx)
      {spRec spEnd : UInt32} {args : List VExpr},
      SpaArgsLayout A spRec spEnd args → A'.exprValid = A.exprValid → A'.denoteExpr = A.denoteExpr →
      (∀ x : UInt32, 0x2C ≤ x.toNat → m'.read8 x = m.read8 x) → SpaArgsLayout A' spRec spEnd args)
    {m g lctx} (A : ArenaValid m g env lctx) (hI : Inv A) (e mode : UInt32) (heV : A.exprValid e)
    {body : FuncBody} (hdec : Decode.decodeBody GeneratedVerify.spec_183.rawBytes = some body) :
    PWPn GeneratedVerify.verifyKernelEnv (n + 1) body.instrs ⟨initLocals [e, mode], g, m, []⟩ (WhnfPost Inv A e) := by
  obtain ⟨projBody, constBody, loopRest, afterLoop, hEq⟩ := decode_verify_whnf_eval_core hdec; subst hEq
  exact whnf_eval_pwpn verifyKernelEnv_whnfEvalBytecodeEnv aux A hI e mode heV hSpaStat

end Proofs.VerifyProfile
