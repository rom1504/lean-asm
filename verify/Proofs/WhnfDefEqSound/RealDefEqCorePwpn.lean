import Proofs.WhnfDefEqSound.RealDefEqCorePwpnPost

/-!
  `Proofs.WhnfDefEqSound.RealDefEqCorePwpn` — Wave 27 Track A3:
  Fuel-Indexed `PWPn` Soundness of Real 1,098-byte **`$r2_is_def_eq_core`** (`spec_202`)
  over `PWPn` and `KnotFrame` directly on `Generated.All.allKernelEnv`.

  Discharges directly from `allKernelEnv` bytecode + `CoreDttKnotState`:
  - `$r2_expr_{tag,a,b,c,flags}` (`spec_123..126, 129`), `$r2_decl_{value,hints}` (`spec_140, 141`)
  - `$r2_levels_equiv` (`spec_178`) & `$r2_def_eq_leaf` (`spec_193`)
  - `$whnf_core` (`spec_184`), `$is_def_eq` (`spec_203`), `$is_def_eq_types` (`spec_204`) via `CoreDttKnotState`!
-/

namespace Proofs.WhnfDefEqSound

open Wasm Wasm.Hoare Kernel Spec Generated.All Generated.Vertical Generated.Decoded
open Proofs.VerticalCore Proofs.VerticalLeaf Proofs.DeclAlloc Proofs.VerticalF2 Proofs.SubstRec Proofs.VerticalF3
open Proofs.CoreDttSound

private def deltaLoopInstrsPwpn : List Instr :=
  match body_r2_is_def_eq_core.instrs.getD 42 .nop with | Instr.block _ [Instr.loop _ is] => is | _ => []

-- =============================================================================
-- 1. Lazy-Delta Unfolding Loop (index 42) + Post-Loop Dispatch in `PWPn`
-- =============================================================================

private theorem r2_def_eq_core_delta_loop_pwpn {env : VEnv} {Inv : KnotInv env} {n : Nat}
    (ih : CoreDttKnotState env Inv n) (C : RealDefEqCorePwpnCallees env Inv n)
    {m0 m : ByteMem} {g0 g : Nat → UInt32} {lctx : VLctx}
    (A0 : ArenaValid m0 g0 env lctx) (A : ArenaValid m g env lctx) (hF0 : KnotFrame A0 A) (hI : Inv A)
    {e1 e2 : UInt32} {locs : Nat → UInt32} (hw1V : A.exprValid (locs 3)) (hw2V : A.exprValid (locs 4))
    (hEq1 : Spec.IsDefEq env lctx (A0.denoteExpr e1) (A.denoteExpr (locs 3)))
    (hEq2 : Spec.IsDefEq env lctx (A0.denoteExpr e2) (A.denoteExpr (locs 4))) :
    PWPn allKernelEnv n (body_r2_is_def_eq_core.instrs.drop 42) ⟨locs, g, m, []⟩ (DefEqPost Inv A0 e1 e2) := by
  let LoopInv : StatePred := fun s =>
    ∃ (AL : ArenaValid s.mem s.globals env lctx), KnotFrame A0 AL ∧ Inv AL ∧ s.stack = [] ∧
      AL.exprValid (s.locals 3) ∧ AL.exprValid (s.locals 4) ∧
      Spec.IsDefEq env lctx (A0.denoteExpr e1) (AL.denoteExpr (s.locals 3)) ∧
      Spec.IsDefEq env lctx (A0.denoteExpr e2) (AL.denoteExpr (s.locals 4))
  let BlockQ : CtrlPred := fun c1 s1 => match c1 with
    | .normal | .br 0 => PWPn allKernelEnv n (body_r2_is_def_eq_core.instrs.drop 43) s1 (DefEqPost Inv A0 e1 e2)
    | .br (d + 1) => DefEqPost Inv A0 e1 e2 (.br d) s1 | .ret => DefEqPost Inv A0 e1 e2 .ret s1
  let LoopQ : CtrlPred := fun c s' => match c with
    | .normal => PWPn allKernelEnv n [] s' BlockQ | .br 0 => LoopInv s'
    | .br (d + 1) => BlockQ (.br d) s' | .ret => DefEqPost Inv A0 e1 e2 .ret s'
  dsimp only [body_r2_is_def_eq_core, List.drop]; apply pwpn_block
  refine pwpn_loop LoopInv ⟨A, hF0, hI, rfl, hw1V, hw2V, hEq1, hEq2⟩ fun s hInv => ?_
  obtain ⟨AL, hFL, hIL, hstkL, h1VL, h2VL, hEq1L, hEq2L⟩ := hInv
  rcases s with ⟨lL, gL, mL, stkL⟩; dsimp only at hstkL h1VL h2VL hEq1L hEq2L; subst hstkL
  have hclL : Spec.IsDefEq env lctx (AL.denoteExpr (lL 3)) (AL.denoteExpr (lL 4)) → Spec.IsDefEq env lctx (A0.denoteExpr e1) (A0.denoteExpr e2) :=
    fun h => Spec.IsDefEq.trans hEq1L (Spec.IsDefEq.trans h (Spec.IsDefEq.symm hEq2L))
  apply pwpn_localGet; apply pwpn_localGet; apply pwpn_i32Eq; apply pwpn_ifElse
  · intro heq; apply pwpn_i32Const; apply pwpn_ret
    exact pwpn_defEqPost_single AL hFL hIL (fun _ => hclL (by rw [pwpn_eq_of_bool_true heq]; exact Spec.IsDefEq.refl _))
  · intro _; apply pwpn_nil; apply pwpn_localGet
    refine C.hGetDefDecl AL hIL h1VL fun m1 g1 A1 d1 hF1 hI1 hd1Lt _ => ?_
    have ⟨h1V1, _⟩ := hF1.1.1 (lL 3) h1VL; have ⟨h2V1, _⟩ := hF1.1.1 (lL 4) h2VL
    apply pwpn_localSet; apply pwpn_localGet; simp only [setAt, show (4 == 11) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    refine C.hGetDefDecl A1 hI1 h2V1 fun m2 g2 A2 d2 hF2 hI2 hd2Lt hd2Val => ?_
    have hF12 := KnotFrame.trans hF1 hF2; have hFL2 := KnotFrame.trans hFL hF12
    have ⟨h1V2, h1D2⟩ := hF12.1.1 (lL 3) h1VL; have ⟨h2V2, h2D2⟩ := hF12.1.1 (lL 4) h2VL
    have hPost : ∀ {mP gP} (AP : ArenaValid mP gP env lctx), KnotFrame A0 AP → Inv AP → ∀ (lP : Nat → UInt32),
        AP.exprValid (lP 3) → AP.exprValid (lP 4) → Spec.IsDefEq env lctx (A0.denoteExpr e1) (AP.denoteExpr (lP 3)) →
        Spec.IsDefEq env lctx (A0.denoteExpr e2) (AP.denoteExpr (lP 4)) →
        PWPn allKernelEnv n (body_r2_is_def_eq_core.instrs.drop 43) ⟨lP, gP, mP, []⟩ (DefEqPost Inv A0 e1 e2) :=
      fun AP hFP hIP _ h1P h2P hq1 hq2 => r2_def_eq_core_post_loop_pwpn ih C A0 AP hFP hIP h1P h2P hq1 hq2
    have hUnfold : ∀ {mU gU} (AU : ArenaValid mU gU env lctx), KnotFrame A2 AU → Inv AU → ∀ (lU : Nat → UInt32),
        lU 3 = lL 3 → lU 4 = lL 4 → lU 11 = d1 → lU 12 = d2 → PWPn allKernelEnv n (deltaLoopInstrsPwpn.drop 69) ⟨lU, gU, mU, []⟩ LoopQ := by
      intro mU gU AU hFU hIU lU hl3 hl4 hl11 hl12
      dsimp only [deltaLoopInstrsPwpn, body_r2_is_def_eq_core, List.getD, List.drop, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
      have hFLU := KnotFrame.trans hFL2 hFU; have ⟨h1VU, h1DU⟩ := hFU.1.1 (lL 3) h1V2; have ⟨h2VU, h2DU⟩ := hFU.1.1 (lL 4) h2V2
      have hEq1U : Spec.IsDefEq env lctx (A0.denoteExpr e1) (AU.denoteExpr (lU 3)) := by rw [hl3, h1DU, h1D2]; exact hEq1L
      have hEq2U : Spec.IsDefEq env lctx (A0.denoteExpr e2) (AU.denoteExpr (lU 4)) := by rw [hl4, h2DU, h2D2]; exact hEq2L
      rw [← hl3] at h1VU; rw [← hl4] at h2VU
      have hSide2 : ∀ {mS gS} (AS : ArenaValid mS gS env lctx), KnotFrame A0 AS → Inv AS → ∀ (lS : Nat → UInt32),
          AS.exprValid (lS 3) → AS.exprValid (lS 4) → Spec.IsDefEq env lctx (A0.denoteExpr e1) (AS.denoteExpr (lS 3)) →
          Spec.IsDefEq env lctx (A0.denoteExpr e2) (AS.denoteExpr (lS 4)) →
          PWPn allKernelEnv n [.localGet 11, .localGet 12, .i32Eq, .localGet 14, .localGet 13, .i32GeU, .i32Or,
            .ifElse .empty [.localGet 4, .call FuncId.r2_unfold_def_step, .localSet 10, .localGet 10,
              .ifElse .empty [.localGet 10, .call FuncId.whnf_core, .localSet 4, .i32Const 1, .localSet 15] []] [],
            .localGet 15, .i32Eqz, .brIf 2, .br 1] ⟨lS, gS, mS, []⟩ (fun c s' => match c with
            | .normal | .br 0 => PWPn allKernelEnv n (deltaLoopInstrsPwpn.drop 77) s' LoopQ
            | .br (d + 1) => LoopQ (.br d) s' | .ret => DefEqPost Inv A0 e1 e2 .ret s') := by
        intro mS gS AS hFS hIS lS h1S h2S hq1S hq2S
        apply pwpn_localGet; apply pwpn_localGet; apply pwpn_i32Eq; apply pwpn_localGet; apply pwpn_localGet; apply pwpn_i32GeU; apply pwpn_i32Or; apply pwpn_ifElse
        · intro _; apply pwpn_localGet
          refine C.hUnfoldDef AS hIS h2S fun mT gT AT u2 hFT hIT hu2 => ?_; apply pwpn_localSet; apply pwpn_localGet; apply pwpn_ifElse
          · intro hu2nz; simp only [setAt, beq_self_eq_true, ↓reduceIte] at hu2nz; obtain ⟨hu2V, hu2Eq⟩ := hu2 (pwpn_ne0_of_bne_true hu2nz)
            apply pwpn_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
            refine pwpn_call_whnf_core_knot ih C AT hIT hu2V fun mW gW AW w2 hFW hIW hw2V hw2Eq => ?_
            apply pwpn_localSet; apply pwpn_i32Const; apply pwpn_localSet; apply pwpn_nil; apply pwpn_nil
            apply pwpn_localGet; apply pwpn_i32Eqz; apply pwpn_brIf
            · intro h0; simp [setAt, boolToU32] at h0
            · intro _; apply pwpn_br; have ⟨h1VW, h1DW⟩ := (KnotFrame.trans hFT hFW).1.1 (lS 3) h1S
              exact ⟨AW, KnotFrame.trans hFS (KnotFrame.trans hFT hFW), hIW, rfl, by simp [setAt, h1VW], by simp [setAt, hw2V],
                by simp [setAt, h1DW, hq1S], by simp [setAt]; exact Spec.IsDefEq.trans hq2S (Spec.IsDefEq.trans hu2Eq hw2Eq)⟩
          · intro _; apply pwpn_nil; apply pwpn_nil; apply pwpn_localGet; apply pwpn_i32Eqz; apply pwpn_brIf
            · intro _; have ⟨h1VT, h1DT⟩ := hFT.1.1 (lS 3) h1S; have ⟨h2VT, h2DT⟩ := hFT.1.1 (lS 4) h2S
              exact hPost AT (KnotFrame.trans hFS hFT) hIT _ (by simp [setAt, h1VT]) (by simp [setAt, h2VT]) (by simp [setAt, h1DT, hq1S]) (by simp [setAt, h2DT, hq2S])
            · intro _; apply pwpn_br; have ⟨h1VT, h1DT⟩ := hFT.1.1 (lS 3) h1S; have ⟨h2VT, h2DT⟩ := hFT.1.1 (lS 4) h2S
              exact ⟨AT, KnotFrame.trans hFS hFT, hIT, rfl, by simp [setAt, h1VT], by simp [setAt, h2VT], by simp [setAt, h1DT, hq1S], by simp [setAt, h2DT, hq2S]⟩
        · intro _; apply pwpn_nil; apply pwpn_localGet; apply pwpn_i32Eqz; apply pwpn_brIf
          · intro _; exact hPost AS hFS hIS lS h1S h2S hq1S hq2S
          · intro _; apply pwpn_br; exact ⟨AS, hFS, hIS, rfl, h1S, h2S, hq1S, hq2S⟩
      apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Ne; apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Ne; apply pwpn_i32And; apply pwpn_ifElse
      · intro _; apply pwpn_localGet; rw [hl11]; refine pwpn_call_decl_hints AU hd1Lt ?_; apply pwpn_localSet
        apply pwpn_localGet; simp only [setAt, show (12 == 13) = false from rfl, Bool.false_eq_true, ↓reduceIte, hl12]; refine pwpn_call_decl_hints AU hd2Lt ?_
        apply pwpn_localSet; apply pwpn_i32Const; apply pwpn_localSet
        apply pwpn_localGet; apply pwpn_localGet; apply pwpn_i32Eq; apply pwpn_localGet; apply pwpn_localGet; apply pwpn_i32GeU; apply pwpn_i32Or; apply pwpn_ifElse
        · intro _; apply pwpn_localGet; simp only [setAt, show (3 == 15) = false from rfl, show (3 == 14) = false from rfl, show (3 == 13) = false from rfl, Bool.false_eq_true, ↓reduceIte]
          refine C.hUnfoldDef AU hIU h1VU fun mT gT AT u1 hFT hIT hu1 => ?_; apply pwpn_localSet; apply pwpn_localGet; apply pwpn_ifElse
          · intro hu1nz; simp only [setAt, beq_self_eq_true, ↓reduceIte] at hu1nz; obtain ⟨hu1V, hu1Eq⟩ := hu1 (pwpn_ne0_of_bne_true hu1nz)
            apply pwpn_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
            refine pwpn_call_whnf_core_knot ih C AT hIT hu1V fun mW gW AW w1 hFW hIW hw1V hw1Eq => ?_
            apply pwpn_localSet; apply pwpn_i32Const; apply pwpn_localSet; apply pwpn_nil; apply pwpn_nil
            have ⟨h2VW, h2DW⟩ := (KnotFrame.trans hFT hFW).1.1 (lU 4) h2VU
            exact hSide2 AW (KnotFrame.trans hFLU (KnotFrame.trans hFT hFW)) hIW _ (by simp [setAt, hw1V]) (by simp [setAt, h2VW])
              (by simp [setAt]; exact Spec.IsDefEq.trans hEq1U (Spec.IsDefEq.trans hu1Eq hw1Eq)) (by simp [setAt, h2DW, hEq2U])
          · intro _; apply pwpn_nil; apply pwpn_nil; have ⟨h1VT, h1DT⟩ := hFT.1.1 (lU 3) h1VU; have ⟨h2VT, h2DT⟩ := hFT.1.1 (lU 4) h2VU
            exact hSide2 AT (KnotFrame.trans hFLU hFT) hIT _ (by simp [setAt, h1VT]) (by simp [setAt, h2VT]) (by simp [setAt, h1DT, hEq1U]) (by simp [setAt, h2DT, hEq2U])
        · intro _; apply pwpn_nil; exact hSide2 AU hFLU hIU _ (by simp [setAt, h1VU]) (by simp [setAt, h2VU]) (by simp [setAt, hEq1U]) (by simp [setAt, hEq2U])
      · intro _; apply pwpn_nil; apply pwpn_localGet; apply pwpn_ifElse
        · intro _; apply pwpn_localGet
          refine C.hUnfoldDef AU hIU h1VU fun mT gT AT u1 hFT hIT hu1 => ?_; apply pwpn_localSet; apply pwpn_localGet; apply pwpn_i32Eqz; apply pwpn_brIf
          · intro _; have ⟨h1VT, h1DT⟩ := hFT.1.1 (lU 3) h1VU; have ⟨h2VT, h2DT⟩ := hFT.1.1 (lU 4) h2VU
            exact hPost AT (KnotFrame.trans hFLU hFT) hIT _ (by simp [setAt, h1VT]) (by simp [setAt, h2VT]) (by simp [setAt, h1DT, hEq1U]) (by simp [setAt, h2DT, hEq2U])
          · intro hu1nz; simp only [setAt, beq_self_eq_true, ↓reduceIte] at hu1nz
            obtain ⟨hu1V, hu1Eq⟩ := hu1 (fun h0 => by rw [h0] at hu1nz; simp [boolToU32] at hu1nz)
            apply pwpn_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
            refine pwpn_call_whnf_core_knot ih C AT hIT hu1V fun mW gW AW w1 hFW hIW hw1V hw1Eq => ?_
            apply pwpn_localSet; apply pwpn_nil; apply pwpn_br; have ⟨h2VW, h2DW⟩ := (KnotFrame.trans hFT hFW).1.1 (lU 4) h2VU
            exact ⟨AW, KnotFrame.trans hFLU (KnotFrame.trans hFT hFW), hIW, rfl, by simp [setAt, hw1V], by simp [setAt, h2VW],
              by simp [setAt]; exact Spec.IsDefEq.trans hEq1U (Spec.IsDefEq.trans hu1Eq hw1Eq), by simp [setAt, h2DW, hEq2U]⟩
        · intro _; apply pwpn_localGet
          refine C.hUnfoldDef AU hIU h2VU fun mT gT AT u2 hFT hIT hu2 => ?_; apply pwpn_localSet; apply pwpn_localGet; apply pwpn_i32Eqz; apply pwpn_brIf
          · intro _; have ⟨h1VT, h1DT⟩ := hFT.1.1 (lU 3) h1VU; have ⟨h2VT, h2DT⟩ := hFT.1.1 (lU 4) h2VU
            exact hPost AT (KnotFrame.trans hFLU hFT) hIT _ (by simp [setAt, h1VT]) (by simp [setAt, h2VT]) (by simp [setAt, h1DT, hEq1U]) (by simp [setAt, h2DT, hEq2U])
          · intro hu2nz; simp only [setAt, beq_self_eq_true, ↓reduceIte] at hu2nz
            obtain ⟨hu2V, hu2Eq⟩ := hu2 (fun h0 => by rw [h0] at hu2nz; simp [boolToU32] at hu2nz)
            apply pwpn_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
            refine pwpn_call_whnf_core_knot ih C AT hIT hu2V fun mW gW AW w2 hFW hIW hw2V hw2Eq => ?_
            apply pwpn_localSet; apply pwpn_nil; apply pwpn_br; have ⟨h1VW, h1DW⟩ := (KnotFrame.trans hFT hFW).1.1 (lU 3) h1VU
            exact ⟨AW, KnotFrame.trans hFLU (KnotFrame.trans hFT hFW), hIW, rfl, by simp [setAt, h1VW], by simp [setAt, hw2V],
              by simp [setAt, h1DW, hEq1U], by simp [setAt]; exact Spec.IsDefEq.trans hEq2U (Spec.IsDefEq.trans hu2Eq hw2Eq)⟩
    have hHook : ∀ {mH gH} (AH : ArenaValid mH gH env lctx), KnotFrame A2 AH → Inv AH → ∀ (lH : Nat → UInt32),
        lH 3 = lL 3 → lH 4 = lL 4 → lH 11 = d1 → lH 12 = d2 → PWPn allKernelEnv n (deltaLoopInstrsPwpn.drop 24) ⟨lH, gH, mH, []⟩ LoopQ := by
      intro mH gH AH hFH hIH lH hl3 hl4 hl11 hl12
      dsimp only [deltaLoopInstrsPwpn, body_r2_is_def_eq_core, List.getD, List.drop, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
      have ⟨h1VH, _⟩ := hFH.1.1 (lL 3) h1V2; have ⟨h2VH, _⟩ := hFH.1.1 (lL 4) h2V2; rw [← hl3] at h1VH; rw [← hl4] at h2VH
      apply pwpn_globalGet; apply pwpn_i32Const; apply pwpn_i32LeU; apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Eq
      apply pwpn_localGet; apply pwpn_i32Eqz; apply pwpn_localGet; refine pwpn_call_expr_tag AH h1VH ?_; apply pwpn_i32Const; apply pwpn_i32Eq
      apply pwpn_localGet; refine pwpn_call_expr_tag AH h2VH ?_; apply pwpn_i32Const; apply pwpn_i32Eq; apply pwpn_i32Or
      apply pwpn_localGet; apply pwpn_i32Eqz; apply pwpn_i32Const; apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Shl; apply pwpn_i32Add
      apply pwpn_i32Load; intro _ _ _; refine C.hMatchNatOp AH hIH fun m3 g3 A3 _ hF3 hI3 => ?_; apply pwpn_i32Eqz; apply pwpn_i32Or
      apply pwpn_localGet; apply pwpn_i32Eqz; apply pwpn_i32Const; apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Shl; apply pwpn_i32Add
      apply pwpn_i32Load; intro _ _ _; refine C.hMatchNatOp A3 hI3 fun m4 g4 A4 _ hF4 hI4 => ?_
      apply pwpn_i32Eqz; apply pwpn_i32Or; apply pwpn_i32And; apply pwpn_i32And; apply pwpn_i32And; apply pwpn_i32Or; apply pwpn_i32And; apply pwpn_ifElse
      · intro _; apply pwpn_i32Const; apply pwpn_localSet
        apply pwpn_localGet; refine pwpn_call_r2_expr_flags fun _ => ?_
        apply pwpn_localGet; refine pwpn_call_r2_expr_flags fun _ => ?_
        apply pwpn_i32Or; apply pwpn_i32Const; apply pwpn_i32And; apply pwpn_i32Eqz; apply pwpn_ifElse
        · intro _; apply pwpn_localGet; apply pwpn_localGet; apply pwpn_i32Const
          have hF34 := KnotFrame.trans hF3 hF4
          have ⟨h1V4, h1D4⟩ := hF34.1.1 (lL 3) (by rw [← hl3]; exact h1VH); have ⟨h2V4, h2D4⟩ := hF34.1.1 (lL 4) (by rw [← hl4]; exact h2VH)
          simp only [setAt, show (3 == 16) = false from rfl, show (4 == 16) = false from rfl, Bool.false_eq_true, ↓reduceIte, hl3, hl4]
          refine C.hNbeTryDefEq A4 hI4 h1V4 h2V4 fun m7 g7 A7 r7 hF7 hI7 hr7 => ?_
          apply pwpn_localSet; apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32GeS; apply pwpn_ifElse
          · intro hge; apply pwpn_localGet; apply pwpn_ret; simp only [setAt, beq_self_eq_true, ↓reduceIte] at hge ⊢
            exact pwpn_defEqPost_single A7 (KnotFrame.trans hFL2 (KnotFrame.trans hFH (KnotFrame.trans hF34 hF7))) hI7
              (fun hnz => hclL (by rw [← h1D2, ← h2D2, ← (hFH.1.1 (lL 3) h1V2).2, ← (hFH.1.1 (lL 4) h2V2).2, ← h1D4, ← h2D4]; exact hr7 (pwpn_toInt32_ge0 hge) hnz))
          · intro _; apply pwpn_nil; apply pwpn_nil; apply pwpn_nil
            exact hUnfold A7 (KnotFrame.trans hFH (KnotFrame.trans hF34 hF7)) hI7 _ (by simp [setAt, hl3]) (by simp [setAt, hl4]) (by simp [setAt, hl11]) (by simp [setAt, hl12])
        · intro _; apply pwpn_nil; apply pwpn_nil
          exact hUnfold A4 (KnotFrame.trans hFH (KnotFrame.trans hF3 hF4)) hI4 _ (by simp [setAt, hl3]) (by simp [setAt, hl4]) (by simp [setAt, hl11]) (by simp [setAt, hl12])
      · intro _; apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Add; apply pwpn_localSet; apply pwpn_nil
        exact hUnfold A4 (KnotFrame.trans hFH (KnotFrame.trans hF3 hF4)) hI4 _ (by simp [setAt, hl3]) (by simp [setAt, hl4]) (by simp [setAt, hl11]) (by simp [setAt, hl12])
    apply pwpn_localSet; apply pwpn_localGet; apply pwpn_i32Eqz; apply pwpn_localGet; apply pwpn_i32Eqz; apply pwpn_i32And; apply pwpn_ifElse
    · intro _; apply pwpn_br; exact hPost A2 hFL2 hI2 _ (by simp [setAt, h1V2]) (by simp [setAt, h2V2]) (by simp [setAt, h1D2, hEq1L]) (by simp [setAt, h2D2, hEq2L])
    · intro _; apply pwpn_nil; apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Ne; apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Ne; apply pwpn_i32And; apply pwpn_ifElse
      · intro hd12nz; apply pwpn_localGet; apply pwpn_localGet; apply pwpn_i32Eq; apply pwpn_localGet
        simp only [setAt, show (11 == 12) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
        refine pwpn_call_decl_hints A2 hd1Lt ?_; apply pwpn_i32Const; apply pwpn_i32Ne; apply pwpn_i32And; apply pwpn_ifElse
        · intro hsameDecl
          have hd1ne : d1 ≠ 0 := fun h0 => by simp [h0, setAt, boolToU32] at hd12nz
          have hd1eq2 : d1 = d2 := beq_iff_eq.mp (by cases hb : (d1 == d2) <;> simp [hb, boolToU32] at hsameDecl ⊢)
          have hd1V2 : A2.exprValid (m2.read32 (declAddr d1 + 20)) := by rw [hd1eq2]; exact hd2Val (hd1eq2 ▸ hd1ne)
          apply pwpn_localGet; simp only [setAt, show (11 == 12) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
          refine pwpn_call_decl_val A2 hd1Lt ?_; apply pwpn_localSet
          let LamInv : StatePred := fun s => s.mem = m2 ∧ s.globals = g2 ∧ s.stack = [] ∧ A2.exprValid (s.locals 9) ∧ s.locals 3 = lL 3 ∧ s.locals 4 = lL 4 ∧ s.locals 11 = d1 ∧ s.locals 12 = d2
          apply pwpn_block
          refine pwpn_loop LamInv ⟨rfl, rfl, rfl, by simp [setAt, hd1V2], by simp [setAt], by simp [setAt], by simp [setAt], by simp [setAt]⟩ fun sI hI => ?_
          rcases sI with ⟨lI, gI, mI, stkI⟩; obtain ⟨hmI, hgI, hstkI, h9V, hl3I, hl4I, hl11I, hl12I⟩ := hI
          dsimp only at hmI hgI hstkI h9V hl3I hl4I hl11I hl12I; rcases hmI with rfl; rcases hgI with rfl; rcases hstkI with rfl
          apply pwpn_localGet; refine pwpn_call_expr_tag A2 h9V ?_; apply pwpn_i32Const; apply pwpn_i32Ne; apply pwpn_brIf
          · intro _; apply pwpn_localGet; refine pwpn_call_expr_tag A2 h9V ?_; apply pwpn_i32Const; apply pwpn_i32Ne; apply pwpn_localSet; apply pwpn_localGet; apply pwpn_ifElse
            · intro _; apply pwpn_i32Const; apply pwpn_i32Load; intro _ _ _; apply pwpn_i32Eqz; apply pwpn_ifElse
              · intro _; apply pwpn_i32Const; apply pwpn_i32Const; apply pwpn_i32Store; intro ea hea _ mS1 hmS1
                have hea56 : ea = 56 := Option.some.inj (hea.symm.trans (by decide)); subst hea56
                obtain ⟨AS1, hFS1, hIS1⟩ := C.hBudget56 A2 hI2 (ByteMem.store32_sizeBytes hmS1)
                  (fun x hx => ByteMem.read8_store32_disjoint hmS1 (by decide) (by have : (56 : UInt32).toNat = 56 := rfl; omega))
                have ⟨h1VS1, h1DS1⟩ := hFS1.1.1 (lL 3) h1V2; have ⟨h2VS1, h2DS1⟩ := hFS1.1.1 (lL 4) h2V2
                apply pwpn_localGet; apply pwpn_localGet; apply pwpn_localGet
                simp only [setAt, show (3 == 15) = false from rfl, show (4 == 15) = false from rfl, show (11 == 15) = false from rfl, Bool.false_eq_true, ↓reduceIte, hl3I, hl4I]
                refine C.hSpine AS1 hIS1 h1VS1 h2VS1 fun mS2 gS2 AS2 rSp hFSp hISp hrSp => ?_
                apply pwpn_localSet; apply pwpn_i32Const; apply pwpn_i32Const; apply pwpn_i32Store; intro ea2 hea2 _ mS3 hmS3
                have hea256 : ea2 = 56 := Option.some.inj (hea2.symm.trans (by decide)); subst hea256
                obtain ⟨AS3, hFS3, hIS3⟩ := C.hBudget56 AS2 hISp (ByteMem.store32_sizeBytes hmS3)
                  (fun x hx => ByteMem.read8_store32_disjoint hmS3 (by decide) (by have : (56 : UInt32).toNat = 56 := rfl; omega))
                have hF23 := KnotFrame.trans hFS1 (KnotFrame.trans hFSp hFS3); apply pwpn_localGet; apply pwpn_ifElse
                · intro hnz; simp only [setAt, beq_self_eq_true, ↓reduceIte] at hnz; apply pwpn_i32Const; apply pwpn_ret
                  exact pwpn_defEqPost_single AS3 (KnotFrame.trans hFL2 hF23) hIS3
                    (fun _ => hclL (by rw [← h1D2, ← h2D2, ← h1DS1, ← h2DS1]; exact hrSp (pwpn_ne0_of_bne_true hnz)))
                · intro _; (repeat apply pwpn_nil); exact hHook AS3 hF23 hIS3 _ (by simp [setAt, hl3I]) (by simp [setAt, hl4I]) (by simp [setAt, hl11I]) (by simp [setAt, hl12I])
              · intro _; apply pwpn_localGet; apply pwpn_localGet; apply pwpn_localGet
                simp only [setAt, show (3 == 15) = false from rfl, show (4 == 15) = false from rfl, show (11 == 15) = false from rfl, Bool.false_eq_true, ↓reduceIte, hl3I, hl4I]
                refine C.hSpine A2 hI2 h1V2 h2V2 fun mS2 gS2 AS2 rSp hFSp hISp hrSp => ?_; apply pwpn_ifElse
                · intro hnz; apply pwpn_i32Const; apply pwpn_ret
                  exact pwpn_defEqPost_single AS2 (KnotFrame.trans hFL2 hFSp) hISp (fun _ => hclL (by rw [← h1D2, ← h2D2]; exact hrSp (pwpn_ne0_of_bne_true hnz)))
                · intro _; (repeat apply pwpn_nil); exact hHook AS2 hFSp hISp _ (by simp [setAt, hl3I]) (by simp [setAt, hl4I]) (by simp [setAt, hl11I]) (by simp [setAt, hl12I])
            · intro _; (repeat apply pwpn_nil); exact hHook A2 (KnotFrame.refl A2) hI2 _ (by simp [setAt, hl3I]) (by simp [setAt, hl4I]) (by simp [setAt, hl11I]) (by simp [setAt, hl12I])
          · intro ht5F
            have ht5 : (A2.denoteExpr (lI 9)).tag = 5 := Classical.byContradiction fun hne => by
              have hbt : ((A2.denoteExpr (lI 9)).tag != 5) = true := bne_iff_ne.mpr hne; simp [hbt, boolToU32] at ht5F
            apply pwpn_localGet; refine pwpn_call_expr_c A2 h9V ?_; apply pwpn_localSet; apply pwpn_br
            exact ⟨rfl, rfl, rfl, by simp [setAt, pwpn_denote_tag5_body A2 h9V ht5], by simp [setAt, hl3I], by simp [setAt, hl4I], by simp [setAt, hl11I], by simp [setAt, hl12I]⟩
        · intro _; (repeat apply pwpn_nil); exact hHook A2 (KnotFrame.refl A2) hI2 _ (by simp [setAt]) (by simp [setAt]) (by simp [setAt]) (by simp [setAt])
      · intro _; (repeat apply pwpn_nil); exact hHook A2 (KnotFrame.refl A2) hI2 _ (by simp [setAt]) (by simp [setAt]) (by simp [setAt]) (by simp [setAt])

-- =============================================================================
-- 2. Flagship Theorem: `r2_is_def_eq_core_pwpn` & `step_defEqCore_of_pwpn`
-- =============================================================================

/-- **Flagship Fuel-Indexed `PWPn` Theorem (`r2_is_def_eq_core_pwpn`)**:
    Proves `FuelDefEqCoreSound env Inv (n + 1)` directly on real 1,098-byte
    `Generated.Decoded.body_r2_is_def_eq_core` (`spec_202`) and `Generated.All.allKernelEnv`,
    taking `CoreDttKnotState env Inv n` and `RealDefEqCorePwpnCallees env Inv n`. -/
theorem r2_is_def_eq_core_pwpn {env : VEnv} {Inv : KnotInv env} {n : Nat}
    (ih : CoreDttKnotState env Inv n) (C : RealDefEqCorePwpnCallees env Inv n) :
    FuelDefEqCoreSound env Inv (n + 1) := by
  intro m g lctx A hI e1 e2 isType h1V h2V
  dsimp only [body_r2_is_def_eq_core]
  apply pwpn_localGet_step
  refine pwpn_call_whnf_core_knot ih C A hI h1V fun m1 g1 A1 w1 hF1 hI1 hw1V hw1Eq => ?_
  apply pwpn_localSet; apply pwpn_localGet; simp only [setAt, initLocals, show (1 == 3) = false from rfl, Bool.false_eq_true, ↓reduceIte, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
  have ⟨h2V1, h2D1⟩ := hF1.1.1 e2 h2V
  refine pwpn_call_whnf_core_knot ih C A1 hI1 h2V1 fun m2 g2 A2 w2 hF2 hI2 hw2V hw2Eq => ?_
  have hF12 := KnotFrame.trans hF1 hF2; have ⟨hw1V2, hw1D2⟩ := hF2.1.1 w1 hw1V
  have hEq1 : Spec.IsDefEq env lctx (A.denoteExpr e1) (A2.denoteExpr w1) := by rw [hw1D2]; exact hw1Eq
  have hEq2 : Spec.IsDefEq env lctx (A.denoteExpr e2) (A2.denoteExpr w2) := by rw [← h2D1]; exact hw2Eq
  have hcl : Spec.IsDefEq env lctx (A2.denoteExpr w1) (A2.denoteExpr w2) → Spec.IsDefEq env lctx (A.denoteExpr e1) (A.denoteExpr e2) :=
    fun h => Spec.IsDefEq.trans hEq1 (Spec.IsDefEq.trans h (Spec.IsDefEq.symm hEq2))
  apply pwpn_localSet; apply pwpn_localGet; apply pwpn_localGet; apply pwpn_i32Eq; apply pwpn_ifElse
  · intro heq; simp only [setAt, show (3 == 4) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at heq
    apply pwpn_i32Const; apply pwpn_ret
    exact pwpn_defEqPost_single A2 hF12 hI2 (fun _ => hcl (by rw [pwpn_eq_of_bool_true heq]; exact Spec.IsDefEq.refl _))
  · intro _; apply pwpn_nil; apply pwpn_localGet; apply pwpn_localSet; apply pwpn_localGet; apply pwpn_localSet
    apply pwpn_localGet; simp only [setAt, show (3 == 6) = false from rfl, show (3 == 5) = false from rfl, show (3 == 4) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    refine pwpn_call_expr_tag A2 hw1V2 ?_; apply pwpn_localSet
    apply pwpn_localGet; simp only [setAt, show (4 == 7) = false from rfl, show (4 == 6) = false from rfl, show (4 == 5) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    refine pwpn_call_expr_tag A2 hw2V ?_; apply pwpn_localSet
    have hProofIrrel : ∀ {mP gP} (AP : ArenaValid mP gP env lctx), KnotFrame A2 AP → Inv AP → ∀ (lP : Nat → UInt32),
        lP 3 = w1 → lP 4 = w2 → lP 5 = w1 → lP 6 = w2 →
        PWPn allKernelEnv n (body_r2_is_def_eq_core.instrs.drop 24) ⟨lP, gP, mP, []⟩ (DefEqPost Inv A e1 e2) := by
      intro mP gP AP hFP hIP lP hl3 hl4 hl5 hl6; have hF0P := KnotFrame.trans hF12 hFP
      have ⟨h1VP, h1DP⟩ := hFP.1.1 w1 hw1V2; have ⟨h2VP, h2DP⟩ := hFP.1.1 w2 hw2V
      have hDelta : ∀ {mD gD} (AD : ArenaValid mD gD env lctx), KnotFrame AP AD → Inv AD → ∀ (lD : Nat → UInt32),
          lD 3 = w1 → lD 4 = w2 → PWPn allKernelEnv n (body_r2_is_def_eq_core.instrs.drop 42) ⟨lD, gD, mD, []⟩ (DefEqPost Inv A e1 e2) := by
        intro mD gD AD hFD hID lD h3D h4D; have ⟨h1VD, h1DD⟩ := hFD.1.1 w1 h1VP; have ⟨h2VD, h2DD⟩ := hFD.1.1 w2 h2VP
        exact r2_def_eq_core_delta_loop_pwpn ih C A AD (KnotFrame.trans hF0P hFD) hID (by rw [h3D]; exact h1VD) (by rw [h4D]; exact h2VD)
          (by rw [h3D, h1DD, h1DP]; exact hEq1) (by rw [h4D, h2DD, h2DP]; exact hEq2)
      dsimp only [body_r2_is_def_eq_core, List.drop]
      apply pwpn_localGet; apply pwpn_i32Eqz; apply pwpn_i32Const; apply pwpn_i32Const; apply pwpn_localGet; apply pwpn_i32Shl
      apply pwpn_i32Const; apply pwpn_localGet; apply pwpn_i32Shl; apply pwpn_i32Or; apply pwpn_i32And; apply pwpn_i32Eqz; apply pwpn_localGet
      refine C.hNotProof AP hIP fun m3 g3 A3 _ hF3 hI3 => ?_
      apply pwpn_i32Eqz; apply pwpn_i32And; apply pwpn_i32And; apply pwpn_ifElse
      · intro _; have ⟨h1V3, h1D3⟩ := hF3.1.1 w1 h1VP; have ⟨h2V3, h2D3⟩ := hF3.1.1 w2 h2VP
        apply pwpn_localGet; rw [hl5]; refine C.hInferOnly A3 hI3 h1V3 fun m4 g4 A4 t1 hF4 hI4 ht1 => ?_; apply pwpn_localSet; apply pwpn_localGet; apply pwpn_ifElse
        · intro ht1nz; simp only [setAt, beq_self_eq_true, ↓reduceIte] at ht1nz; obtain ⟨ht1V, ht1Has⟩ := ht1 (pwpn_ne0_of_bne_true ht1nz)
          apply pwpn_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
          refine C.hIsProp A4 hI4 ht1V fun m5 g5 A5 rp hF5 hI5 hrp => ?_; apply pwpn_ifElse
          · intro hrpnz; have ht1Prop := hrp (pwpn_ne0_of_bne_true hrpnz); have ⟨h2V5, h2D5⟩ := (KnotFrame.trans hF4 hF5).1.1 w2 h2V3
            apply pwpn_localGet; simp only [setAt, show (6 == 9) = false from rfl, Bool.false_eq_true, ↓reduceIte, hl6]
            refine C.hInferOnly A5 hI5 h2V5 fun m6 g6 A6 t2 hF6 hI6 ht2 => ?_; apply pwpn_localSet; apply pwpn_localGet; apply pwpn_ifElse
            · intro ht2nz; simp only [setAt, beq_self_eq_true, ↓reduceIte] at ht2nz; obtain ⟨ht2V, ht2Has⟩ := ht2 (pwpn_ne0_of_bne_true ht2nz)
              have ⟨ht1V6, ht1D6⟩ := (KnotFrame.trans hF5 hF6).1.1 t1 ht1V
              apply pwpn_localGet; apply pwpn_localGet; simp only [setAt, show (9 == 10) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
              refine pwpn_call_is_def_eq_types_knot ih A6 hI6 ht1V6 ht2V fun m7 g7 A7 r7 hF7 hI7 hr7 => ?_; apply pwpn_ret
              refine pwpn_defEqPost_single A7 (KnotFrame.trans hF0P (KnotFrame.trans hF3 (KnotFrame.trans hF4 (KnotFrame.trans hF5 (KnotFrame.trans hF6 hF7))))) hI7 (fun hr7nz => hcl ?_)
              have htEq := hr7 hr7nz; rw [ht1D6] at htEq; rw [h1D3, h1DP] at ht1Has; rw [h2D5, h2D3, h2DP] at ht2Has
              exact Spec.IsDefEq.proofIrrel ht1Prop ht1Has (HasType.conv ht2Has (Spec.IsDefEq.symm htEq) ht1Prop)
            · intro _; (repeat apply pwpn_nil); exact hDelta A6 (KnotFrame.trans hF3 (KnotFrame.trans hF4 (KnotFrame.trans hF5 hF6))) hI6 _ (by simp [setAt, hl3]) (by simp [setAt, hl4])
          · intro _; (repeat apply pwpn_nil); exact hDelta A5 (KnotFrame.trans hF3 (KnotFrame.trans hF4 hF5)) hI5 _ (by simp [setAt, hl3]) (by simp [setAt, hl4])
        · intro _; (repeat apply pwpn_nil); exact hDelta A4 (KnotFrame.trans hF3 hF4) hI4 _ (by simp [setAt, hl3]) (by simp [setAt, hl4])
      · intro _; apply pwpn_nil; exact hDelta A3 hF3 hI3 lP hl3 hl4
    apply pwpn_localGet; apply pwpn_localGet; apply pwpn_i32Eq; apply pwpn_ifElse
    · intro hteqC
      have htagEq : (A2.denoteExpr w1).tag = (A2.denoteExpr w2).tag := by
        simp only [setAt, show (7 == 8) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hteqC
        exact pwpn_eq_of_bool_true hteqC
      apply pwpn_localGet; apply pwpn_localGet; apply pwpn_localGet
      simp only [setAt, show (3 == 8) = false from rfl, show (3 == 7) = false from rfl, show (3 == 6) = false from rfl, show (3 == 5) = false from rfl, show (3 == 4) = false from rfl,
        show (4 == 8) = false from rfl, show (4 == 7) = false from rfl, show (4 == 6) = false from rfl, show (4 == 5) = false from rfl, show (7 == 8) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
      refine pwpn_call_r2_def_eq_leaf C.hLevelEquiv C.hNatBeq C.hStrEq A2 hI2 hw1V2 hw2V htagEq fun m3 g3 A3 r3 hF3 hI3 hr3 => ?_
      have ⟨h1V3, h1D3⟩ := hF3.1.1 w1 hw1V2; have ⟨h2V3, h2D3⟩ := hF3.1.1 w2 hw2V
      apply pwpn_localSet; apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32GeS; apply pwpn_ifElse
      · intro hge; apply pwpn_localGet; apply pwpn_ret; simp only [setAt, beq_self_eq_true, ↓reduceIte] at hge ⊢
        exact pwpn_defEqPost_single A3 (KnotFrame.trans hF12 hF3) hI3 (fun hnz => hcl (hr3 (pwpn_toInt32_ge0 hge) hnz))
      · intro _; apply pwpn_nil; apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Eq; apply pwpn_ifElse
        · intro _; apply pwpn_localGet; apply pwpn_localGet; apply pwpn_i32Const
          have hL3 : setAt (setAt (setAt (setAt (setAt (setAt (setAt (initLocals [e1, e2, isType]) 3 w1) 4 w2) 5 w1) 6 w2) 7 (A2.denoteExpr w1).tag) 8 (A2.denoteExpr w2).tag) 15 r3 3 = w1 := rfl
          have hL4 : setAt (setAt (setAt (setAt (setAt (setAt (setAt (initLocals [e1, e2, isType]) 3 w1) 4 w2) 5 w1) 6 w2) 7 (A2.denoteExpr w1).tag) 8 (A2.denoteExpr w2).tag) 15 r3 4 = w2 := rfl
          rw [hL3, hL4]; refine C.hBinding A3 hI3 h1V3 h2V3 fun m4 g4 A4 r4 hF4 hI4 hr4 => ?_; apply pwpn_ret
          exact pwpn_defEqPost_single A4 (KnotFrame.trans hF12 (KnotFrame.trans hF3 hF4)) hI4 (fun hnz => hcl (by rw [← h1D3, ← h2D3]; exact hr4 hnz))
        · intro _; apply pwpn_nil; apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Eq; apply pwpn_ifElse
          · intro ht3
            have ht3E : (A3.denoteExpr w1).tag = 3 := by
              simp only [setAt, show (7 == 15) = false from rfl, show (7 == 8) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at ht3
              rw [h1D3]; exact pwpn_eq_of_bool_true ht3
            have ht3E2 : (A3.denoteExpr w2).tag = 3 := by rw [h2D3, ← htagEq, ← h1D3, ht3E]
            obtain ⟨ht3m1, ls1, hd1C⟩ := pwpn_denote_tag3 A3 h1V3 ht3E
            obtain ⟨ht3m2, ls2, hd2C⟩ := pwpn_denote_tag3 A3 h2V3 ht3E2
            have hL3 : setAt (setAt (setAt (setAt (setAt (setAt (setAt (initLocals [e1, e2, isType]) 3 w1) 4 w2) 5 w1) 6 w2) 7 (A2.denoteExpr w1).tag) 8 (A2.denoteExpr w2).tag) 15 r3 3 = w1 := rfl
            have hL4 : setAt (setAt (setAt (setAt (setAt (setAt (setAt (initLocals [e1, e2, isType]) 3 w1) 4 w2) 5 w1) 6 w2) 7 (A2.denoteExpr w1).tag) 8 (A2.denoteExpr w2).tag) 15 r3 4 = w2 := rfl
            apply pwpn_localGet; rw [hL3]; refine pwpn_call_expr_a A3 h1V3 ?_
            apply pwpn_localGet; rw [hL4]; refine pwpn_call_expr_a A3 h2V3 ?_; apply pwpn_i32Eq
            apply pwpn_localGet; rw [hL3]; refine pwpn_call_expr_b A3 h1V3 ?_
            apply pwpn_localGet; rw [hL3]; refine pwpn_call_expr_c A3 h1V3 ?_
            apply pwpn_localGet; rw [hL4]; refine pwpn_call_expr_b A3 h2V3 ?_
            apply pwpn_localGet; rw [hL4]; refine pwpn_call_expr_c A3 h2V3 ?_
            refine pwpn_call_r2_levels_equiv C.hLevelEquiv A3 h1V3 h2V3 hd1C hd2C
              (C.hConstLvlValid A3 hI3 w1 h1V3 ht3m1) (C.hConstLvlValid A3 hI3 w2 h2V3 ht3m2) fun r4 hr4 => ?_
            apply pwpn_i32And; apply pwpn_ifElse
            · intro hboth; apply pwpn_i32Const; apply pwpn_ret; obtain ⟨hnmEq, hr4ne⟩ := pwpn_eq_and_ne0 hboth
              exact pwpn_defEqPost_single A3 (KnotFrame.trans hF12 hF3) hI3 (fun _ => hcl (by rw [← h1D3, ← h2D3, hd1C, hd2C, hnmEq]; exact Spec.IsDefEq.const (hr4 hr4ne)))
            · intro _; (repeat apply pwpn_nil); exact hProofIrrel A3 hF3 hI3 _ (by simp [setAt]) (by simp [setAt]) (by simp [setAt]) (by simp [setAt])
          · intro _; (repeat apply pwpn_nil); exact hProofIrrel A3 hF3 hI3 _ (by simp [setAt]) (by simp [setAt]) (by simp [setAt]) (by simp [setAt])
    · intro _; apply pwpn_nil; exact hProofIrrel A2 (KnotFrame.refl A2) hI2 _ (by simp [setAt]) (by simp [setAt]) (by simp [setAt]) (by simp [setAt])

/-- **Step Transformer matching `CoreDttKnotStepContracts.step_defEqCore`**:
    Takes `CoreDttKnotState env Inv n` and produces `FuelDefEqCoreSound env Inv (n + 1)`
    on real `Generated.All.allKernelEnv`. -/
theorem step_defEqCore_of_pwpn {env : VEnv} {Inv : KnotInv env}
    (C : ∀ n, RealDefEqCorePwpnCallees env Inv n) :
    ∀ n, CoreDttKnotState env Inv n → FuelDefEqCoreSound env Inv (n + 1) :=
  fun n ih => r2_is_def_eq_core_pwpn ih (C n)

end Proofs.WhnfDefEqSound
