import Proofs.NdjsonEntry.TypedNoCallSpecs

/-!
  `Proofs.NdjsonEntry.TypedProcessLine` — Wave 28 Track A4:
  Zero-`SkipWsPWP` & Zero-`StreamInitPWP` Real-Bytecode `TPWP` Soundness for
  `$ndj_process_line` (`GeneratedVerify.spec_342`, 144 B) and `$check_ndjson`
  (`GeneratedVerify.spec_343`) directly on `verifyTypedKernelEnv`!

  Every callee (`$set_error` `spec_4`, `$ndj_skip_ws` `spec_305`, `$ndj_stream_init`
  `spec_341`, `$ndj_process_line` `spec_342`) is discharged directly from real
  `build/lean_kernel_verify.wasm` bytecode — only `TypedParseLineStepSound` remains
  for `$ndj_parse_line` (`spec_340`).
-/

namespace Proofs.NdjsonEntry

open Wasm Wasm.Hoare Wasm.TypedDecode Kernel Spec Generated.Vertical GeneratedVerify
open Proofs.VerticalCore Proofs.VerticalF3

-- =============================================================================
-- 1. Universal `TPWP` Atomic-Step Helpers
-- =============================================================================

theorem tpwp_prim {tenv i is st0 st1 Q}
    (hp : evalTypedPrim i st0 = some (.ok .normal st1))
    (h : TPWP tenv is st1 Q) :
    TPWP tenv (i :: is) st0 Q := by
  apply tpwp_cons; intro fuel c1 s1 hev
  cases fuel with | zero => simp [typedEvalInstr] at hev | succ _ =>
    simp only [typedEvalInstr, hp, TypedEvalResult.ok.injEq] at hev
    rcases hev with ⟨rfl, rfl⟩; exact h

local macro "tstep" : tactic => `(tactic| (refine tpwp_prim rfl ?_; dsimp only))

theorem tpwp_load8U {tenv is locals globals mem addr stk Q}
    (h : ∀ v : UInt32, mem.load8U addr = some v →
      TPWP tenv is { locals := locals, globals := globals, mem := mem,
                     stack := .i32 v :: stk } Q) :
    TPWP tenv (.i32Load8U 0 0 :: is)
      { locals := locals, globals := globals, mem := mem, stack := .i32 addr :: stk } Q := by
  apply tpwp_cons; intro fuel c1 st1 hev
  cases fuel with | zero => simp [typedEvalInstr] at hev | succ _ =>
    simp only [typedEvalInstr, evalTypedPrim] at hev
    cases hea : effectiveAddr addr 0 with
    | none => rw [hea] at hev; cases hev
    | some ea =>
      have hEq : ea = addr := by
        unfold effectiveAddr at hea
        split at hea
        · simp only [UInt32.zero_add, Option.some.injEq] at hea; exact hea.symm
        · cases hea
      subst hEq; rw [hea] at hev; dsimp only at hev
      cases hld : mem.load8U ea with
      | none => rw [hld] at hev; cases hev
      | some v =>
        rw [hld] at hev; simp only [TypedEvalResult.ok.injEq] at hev
        rcases hev with ⟨rfl, rfl⟩; exact h v hld

theorem tpwp_br {tenv d is st0 Q} (h : Q (.br d) st0) :
    TPWP tenv (.br d :: is) st0 Q := by
  apply tpwp_cons; intro fuel c1 st1 hev
  cases fuel with | zero => simp [typedEvalInstr] at hev | succ _ =>
    simp only [typedEvalInstr, evalTypedPrim, TypedEvalResult.ok.injEq] at hev
    rcases hev with ⟨rfl, rfl⟩; exact h

theorem tpwp_ret {tenv is st0 Q} (h : Q .ret st0) :
    TPWP tenv (.ret :: is) st0 Q := by
  apply tpwp_cons; intro fuel c1 st1 hev
  cases fuel with | zero => simp [typedEvalInstr] at hev | succ _ =>
    simp only [typedEvalInstr, evalTypedPrim, TypedEvalResult.ok.injEq] at hev
    rcases hev with ⟨rfl, rfl⟩; exact h

theorem tpwp_brIf {tenv d is locals globals mem} {c : UInt32} {stk Q}
    (hT : (c != 0) = true → Q (.br d) { locals := locals, globals := globals, mem := mem, stack := stk })
    (hF : (c != 0) = false → TPWP tenv is { locals := locals, globals := globals, mem := mem, stack := stk } Q) :
    TPWP tenv (.brIf d :: is) { locals := locals, globals := globals, mem := mem, stack := .i32 c :: stk } Q := by
  apply tpwp_cons; intro fuel c1 st1 hev
  cases fuel with | zero => simp [typedEvalInstr] at hev | succ _ =>
    simp only [typedEvalInstr, evalTypedPrim] at hev
    cases hc : (c != 0) with
    | true => simp only [hc, ↓reduceIte, TypedEvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩; exact hT hc
    | false => simp only [hc, Bool.false_eq_true, ↓reduceIte, TypedEvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩; exact hF hc

theorem tpwp_ifElse_void {tenv tb eb is locals globals mem} {c : UInt32} {stk Q}
    (hT : (c != 0) = true →
      TPWP tenv tb { locals := locals, globals := globals, mem := mem, stack := stk }
        (fun cb st' => match cb with
          | .normal => TPWP tenv is st' Q
          | .br 0   => TPWP tenv is { st' with stack := stk } Q
          | .br (d + 1) => Q (.br d) st'
          | .ret    => Q .ret st'))
    (hF : (c != 0) = false →
      TPWP tenv eb { locals := locals, globals := globals, mem := mem, stack := stk }
        (fun cb st' => match cb with
          | .normal => TPWP tenv is st' Q
          | .br 0   => TPWP tenv is { st' with stack := stk } Q
          | .br (d + 1) => Q (.br d) st'
          | .ret    => Q .ret st')) :
    TPWP tenv (.ifElse .empty tb eb :: is)
      { locals := locals, globals := globals, mem := mem, stack := .i32 c :: stk } Q := by
  apply tpwp_cons; intro fuel c1 st1 hev
  cases fuel with | zero => simp [typedEvalInstr] at hev | succ n =>
    simp only [typedEvalInstr, evalTypedPrim] at hev
    cases hc : (c != 0) with
    | true =>
      simp only [hc, ↓reduceIte] at hev
      cases hb : typedEvalInstrs tenv n tb { locals := locals, globals := globals, mem := mem, stack := stk } with
      | trap _ => rw [hb] at hev; cases hev
      | ok cb stb =>
        rw [hb] at hev; have h' := hT hc n cb stb hb
        cases cb with
        | normal | ret => simp only [TypedEvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩; exact h'
        | br d => cases d with
          | zero => simp only [TBlockType.arity, takeTypedVals, List.nil_append, TypedEvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩; exact h'
          | succ _ => simp only [TypedEvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩; exact h'
    | false =>
      simp only [hc, Bool.false_eq_true, ↓reduceIte] at hev
      cases hb : typedEvalInstrs tenv n eb { locals := locals, globals := globals, mem := mem, stack := stk } with
      | trap _ => rw [hb] at hev; cases hev
      | ok cb stb =>
        rw [hb] at hev; have h' := hF hc n cb stb hb
        cases cb with
        | normal | ret => simp only [TypedEvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩; exact h'
        | br d => cases d with
          | zero => simp only [TBlockType.arity, takeTypedVals, List.nil_append, TypedEvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩; exact h'
          | succ _ => simp only [TypedEvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩; exact h'

-- =============================================================================
-- 2. Zero-`SkipWsPWP` Real-Bytecode `TPWP` for `$ndj_process_line` (`spec_342`)
-- =============================================================================

private theorem ndjKernelInv_set_ndj_global {m : ByteMem} {g : Nat → UInt32} {env : VEnv}
    {idx : Nat} {v : UInt32} (hIdx : NdjGlobals idx) (hInv : NdjKernelInv m g env) :
    NdjKernelInv m (setAt g idx v) env := by
  have hMod : Modifies NdjWriteRegion NdjGlobals
      ⟨fun _ => 0, g, m, []⟩ ⟨fun _ => 0, setAt g idx v, m, []⟩ := by
    refine ⟨rfl, fun _ _ => rfl, fun i hi => ?_⟩
    have hne : i ≠ idx := fun h => by subst h; exact hi hIdx
    simp [setAt, beq_false_of_ne hne]
  obtain ⟨A⟩ := hInv.arena
  exact ⟨canariesIntact_of_mem_eq rfl hInv.canaries, hInv.validEnv, ⟨arenaValid_of_modifies_ndj hMod A⟩⟩

/-- **ZERO-`SkipWsPWP`-HYPOTHESIS Real-Bytecode `TPWP` for `$ndj_process_line` (`spec_342`)**:
    executes real `GeneratedVerify.spec_342` calling real scalar `$ndj_skip_ws` (`spec_305`)
    and real `$set_error` (`spec_4`) directly on `verifyTypedKernelEnv`! -/
theorem verify_ndj_process_line_tpwp
    (hStep : TypedParseLineStepSound verifyTypedKernelEnv)
    {env0 : VEnv} (bufPtr byteLen : UInt32) {g0 : Nat → UInt32} {m0 : ByteMem}
    (hInv0 : NdjKernelInv m0 g0 env0) :
    TPWP verifyTypedKernelEnv (verifyNdjProcessLineInstrs.map liftInstr)
      { locals := initTypedLocals [.i32 bufPtr, .i32 byteLen] [.i32, .i32, .i32],
        globals := liftLocals g0, mem := m0, stack := [] }
      (TypedFuncPost (fun st' =>
        (st'.stack = [.i32 0] ∨ st'.stack = [.i32 1]) ∧
        ∃ (g' : Nat → UInt32) (ext : List VDecl),
          st'.globals = liftLocals g' ∧ NdjKernelInv st'.mem g' (ext ++ env0))) := by
  unfold verifyNdjProcessLineInstrs
  simp only [List.map_cons, List.map_nil, liftInstr, liftBlockType]
  have hloc0 : initTypedLocals [.i32 bufPtr, .i32 byteLen] [.i32, .i32, .i32] 0 = .i32 bufPtr := rfl
  have hloc1 : initTypedLocals [.i32 bufPtr, .i32 byteLen] [.i32, .i32, .i32] 1 = .i32 byteLen := rfl
  tstep; tstep
  tstep; simp only [setValAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hloc0]
  tstep; simp only [setValAt, beq_self_eq_true, ↓reduceIte]
  tstep
  tstep; simp only [setValAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hloc1]
  tstep; simp only [setValAt, beq_self_eq_true, ↓reduceIte]
  tstep; simp only [setValAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hloc0]
  tstep; tstep; tstep
  apply tpwp_ifElse_void
  · -- Bounds-check failure branch: calls real `$set_error` (`spec_4`) and returns `[.i32 0]`
    intro _
    tstep; tstep
    tstep; simp only [setValAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hloc1]
    obtain ⟨seBody, hSeDec, hSePwp⟩ := verify_set_error_tpwp 12 200 byteLen g0 m0
    have hSeFn : verifyTypedKernelEnv.funcs FuncId.set_error = some (liftSpec GeneratedVerify.spec_4) := by
      simp [verifyTypedKernelEnv, liftModuleEnv, verifyKernelEnv_set_error]
    refine tpwp_call_spec (args := [.i32 byteLen, .i32 200, .i32 12]) (callerStk := [])
      hSeFn hSeDec rfl rfl (tpwp_conseq hSePwp ?_)
    intro c st' hpost
    cases c with
    | br _ => exact False.elim hpost
    | normal | ret =>
      obtain ⟨hstk, hg, hmod⟩ := hpost
      intro retVals htk _
      have hnr4 : GeneratedVerify.spec_4.numResults = 0 := rfl
      simp only [liftSpec, List.length_replicate, hnr4, takeTypedVals, Option.some.injEq] at htk; subst htk
      tstep; apply tpwp_ret
      have hCan0 : CanariesIntact ⟨initLocals [12, 200, byteLen], g0, m0, []⟩ :=
        canariesIntact_of_mem_eq rfl hInv0.canaries
      obtain ⟨A0⟩ := hInv0.arena
      exact ⟨Or.inl rfl, g0, [], hg,
        ⟨canariesIntact_of_mem_eq rfl (canariesIntact_of_modifies_ndj hmod hCan0),
         hInv0.validEnv, ⟨arenaValid_of_modifies_ndj hmod A0⟩⟩⟩
  · -- Valid bounds: sets `pos`, `endPos`, runs multi-line loop calling real `$ndj_skip_ws` (`spec_305`)
    intro _
    apply tpwp_nil
    tstep; simp only [setValAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hloc0]
    tstep; simp only [setValAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hloc1]
    tstep; tstep
    tstep; simp only [setValAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hloc0]
    tstep; rw [liftLocals_setAt]
    tstep; simp only [setValAt, beq_self_eq_true, ↓reduceIte]
    tstep; rw [liftLocals_setAt]
    let LoopInv : TypedState → Prop := fun st =>
      st.stack = [] ∧ (∃ e : UInt32, st.locals 4 = .i32 e) ∧
      ∃ (g : Nat → UInt32) (ext : List VDecl),
        st.globals = liftLocals g ∧ NdjKernelInv st.mem g (ext ++ env0)
    have hInvStart : LoopInv
        { locals := setValAt (setValAt (initTypedLocals [.i32 bufPtr, .i32 byteLen] [.i32, .i32, .i32]) 2 (.i32 2147483648)) 4 (.i32 (bufPtr + byteLen)),
          globals := liftLocals (setAt (setAt g0 NdjGlobal.pos bufPtr) NdjGlobal.endPos (bufPtr + byteLen)),
          mem := m0, stack := [] } :=
      ⟨rfl, ⟨bufPtr + byteLen, by simp [setValAt]⟩, _, [], rfl,
       ndjKernelInv_set_ndj_global ⟨by decide, by decide⟩
         (ndjKernelInv_set_ndj_global ⟨by decide, by decide⟩ hInv0)⟩
    apply tpwp_block_void
    refine tpwp_loop_void LoopInv hInvStart ?_
    intro st ⟨hstkL, ⟨eVal, he4⟩, gL, extL, hgL, hInvL⟩
    rcases st with ⟨locL, globL, memL, stkL⟩; dsimp only at hstkL he4 hgL hInvL; subst hstkL hgL
    unfold verifyNdjProcessLineLoopBody
    simp only [List.map_cons, List.map_nil, liftInstr, liftBlockType]
    tstep; simp only [liftLocals]; tstep
    tstep; simp only [setValAt, beq_self_eq_true, ↓reduceIte]
    tstep; simp only [setValAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, he4]
    tstep
    apply tpwp_brIf
    · intro _; tstep; apply tpwp_nil
      exact ⟨Or.inr rfl, gL, extL, rfl, hInvL⟩
    · intro _
      tstep; simp only [setValAt, beq_self_eq_true, ↓reduceIte]
      apply tpwp_load8U; intro _ _
      tstep; tstep
      -- Common continuation after `if (b == 10)`
      let QFinal : Control → TypedState → Prop :=
        TypedFuncPost (fun st' =>
          (st'.stack = [.i32 0] ∨ st'.stack = [.i32 1]) ∧
          ∃ (g' : Nat → UInt32) (ext : List VDecl),
            st'.globals = liftLocals g' ∧ NdjKernelInv st'.mem g' (ext ++ env0))
      let QBlk : Control → TypedState → Prop := fun c st' =>
        match c with
        | .normal => TPWP verifyTypedKernelEnv [.i32Const 1] st' QFinal
        | .br 0 => TPWP verifyTypedKernelEnv [.i32Const 1] { st' with stack := [] } QFinal
        | .br (d + 1) => QFinal (.br d) st'
        | .ret => QFinal .ret st'
      let QLoop : Control → TypedState → Prop := fun c st' =>
        match c with
        | .normal => TPWP verifyTypedKernelEnv [] st' QBlk
        | .br 0 => LoopInv { st' with stack := [] }
        | .br (d + 1) => QBlk (.br d) st'
        | .ret => QBlk .ret st'
      have hAfterNl : ∀ (loc1 : Nat → Val) (p1 : UInt32) (g1 : Nat → UInt32),
          loc1 3 = .i32 p1 → loc1 4 = .i32 eVal → NdjKernelInv memL g1 (extL ++ env0) →
          TPWP verifyTypedKernelEnv
            [ .localGet 3, .i32Load8U 0 0, .i32Const 32, .i32LeU,
              .ifElse .empty
                [ .call FuncId.ndj_skip_ws, .globalGet NdjGlobal.pos, .localGet 4, .i32GeU, .brIf 2 ] [],
              .globalGet NdjGlobal.line, .i32Const 1, .i32Add, .globalSet NdjGlobal.line,
              .call FuncId.ndj_parse_line, .i32Eqz,
              .ifElse .empty [.i32Const 0, .ret] [], .br 0 ]
            { locals := loc1, globals := liftLocals g1, mem := memL, stack := [] }
            QLoop := by
        intro loc1 p1 g1 hp1 he1 hInv1
        tstep; rw [hp1]
        apply tpwp_load8U; intro _ _
        tstep; tstep
        have hAfterWs : ∀ (g2 : Nat → UInt32), NdjKernelInv memL g2 (extL ++ env0) →
            TPWP verifyTypedKernelEnv
              [ .globalGet NdjGlobal.line, .i32Const 1, .i32Add, .globalSet NdjGlobal.line,
                .call FuncId.ndj_parse_line, .i32Eqz,
                .ifElse .empty [.i32Const 0, .ret] [], .br 0 ]
              { locals := loc1, globals := liftLocals g2, mem := memL, stack := [] } QLoop := by
          intro g2 hInv2
          tstep; simp only [liftLocals]
          tstep; tstep
          tstep; rw [liftLocals_setAt]
          have hInv3 : NdjKernelInv memL (setAt g2 NdjGlobal.line (g2 NdjGlobal.line + 1)) (extL ++ env0) :=
            ndjKernelInv_set_ndj_global ⟨by decide, by decide⟩ hInv2
          obtain ⟨plSpec, plBody, hPlFn, hPlSig, hPlDec, hPlPwp⟩ := hStep (extL ++ env0) memL _ hInv3
          refine tpwp_call_spec (args := []) (callerStk := []) hPlFn hPlDec
            (by rw [hPlSig]; rfl) (by rw [hPlSig]; rfl) (tpwp_conseq hPlPwp ?_)
          intro cp stp hpostp
          cases cp with
          | br _ => exact False.elim hpostp
          | normal | ret =>
            obtain ⟨hstkp, gp, extp, hgp, hInvp⟩ := hpostp
            intro retVals htk _
            rw [hPlSig] at htk
            rcases hstkp with h0 | h1
            · rw [h0] at htk; simp [takeTypedVals] at htk; subst htk
              tstep; apply tpwp_ifElse_void
              · intro _; tstep; apply tpwp_ret
                exact ⟨Or.inl rfl, gp, extp ++ extL, hgp, by simpa [List.append_assoc] using hInvp⟩
              · intro hne; simp [boolToU32] at hne
            · rw [h1] at htk; simp [takeTypedVals] at htk; subst htk
              tstep; apply tpwp_ifElse_void
              · intro hne; simp [boolToU32] at hne
              · intro _; apply tpwp_nil; apply tpwp_br
                exact ⟨rfl, ⟨eVal, he1⟩, gp, extp ++ extL, hgp, by simpa [List.append_assoc] using hInvp⟩
        apply tpwp_ifElse_void
        · -- `b <= 32`: calls REAL scalar `$ndj_skip_ws` (`GeneratedVerify.spec_305`) via `tpwp_call_skip_ws`!
          intro _
          apply tpwp_call_skip_ws; intro pos'
          have hInvWs : NdjKernelInv memL (setAt g1 NdjGlobal.pos pos') (extL ++ env0) :=
            ndjKernelInv_set_ndj_global ⟨by decide, by decide⟩ hInv1
          tstep; simp only [liftLocals]
          tstep; rw [he1]
          tstep
          apply tpwp_brIf
          · intro _; tstep; apply tpwp_nil
            exact ⟨Or.inr rfl, setAt g1 NdjGlobal.pos pos', extL, rfl, hInvWs⟩
          · intro _; apply tpwp_nil; exact hAfterWs _ hInvWs
        · intro _; apply tpwp_nil; exact hAfterWs g1 hInv1
      apply tpwp_ifElse_void
      · intro _
        tstep; simp only [setValAt, beq_self_eq_true, ↓reduceIte]
        tstep; tstep; tstep
        tstep; simp only [setValAt, beq_self_eq_true, ↓reduceIte]
        tstep; rw [liftLocals_setAt]
        have hInvNl : NdjKernelInv memL (setAt gL NdjGlobal.pos (gL NdjGlobal.pos + 1)) (extL ++ env0) :=
          ndjKernelInv_set_ndj_global ⟨by decide, by decide⟩ hInvL
        tstep; simp only [setValAt, beq_self_eq_true, ↓reduceIte]
        tstep; simp only [setValAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, he4]
        tstep
        apply tpwp_brIf
        · intro _; tstep; apply tpwp_nil
          exact ⟨Or.inr rfl, _, extL, rfl, hInvNl⟩
        · intro _; apply tpwp_nil
          exact hAfterNl _ (gL NdjGlobal.pos + 1) _ (by simp [setValAt]) (by simp [setValAt, he4]) hInvNl
      · intro _; apply tpwp_nil
        exact hAfterNl _ (gL NdjGlobal.pos) gL (by simp [setValAt]) (by simp [setValAt, he4]) hInvL

/-- **ZERO-`SkipWsPWP` & ZERO-`StreamInitPWP` End-to-End Real `$check_ndjson` (`spec_343`)**:
    Calls REAL `$ndj_stream_init` (`spec_341`), REAL `$ndj_process_line` (`spec_342`),
    REAL `$ndj_skip_ws` (`spec_305`), and REAL `$set_error` (`spec_4`) on `verifyTypedKernelEnv`! -/
theorem verify_check_ndjson_tpwp
    (hStep : TypedParseLineStepSound verifyTypedKernelEnv)
    {env0 : VEnv} (bufPtr byteLen : UInt32) {g0 : Nat → UInt32} {m0 : ByteMem}
    (hInv0 : NdjKernelInv m0 g0 env0) :
    TPWP verifyTypedKernelEnv (checkNdjsonInstrs.map liftInstr)
      { locals := initTypedLocals [.i32 bufPtr, .i32 byteLen] [],
        globals := liftLocals g0, mem := m0, stack := [] }
      (TypedFuncPost (fun st' =>
        (st'.stack = [.i32 0] ∨ st'.stack = [.i32 1]) ∧
        ∃ (g' : Nat → UInt32) (ext : List VDecl),
          st'.globals = liftLocals g' ∧
          Spec.ValidEnv (ext ++ env0) ∧
          CanariesIntact ⟨fun _ => 0, g', st'.mem, []⟩ ∧
          Nonempty (ArenaValid st'.mem g' (ext ++ env0) []))) := by
  unfold checkNdjsonInstrs
  simp only [List.map_cons, List.map_nil, liftInstr]
  have hSiFn : verifyTypedKernelEnv.funcs FuncId.ndj_stream_init = some (liftSpec GeneratedVerify.spec_341) := by
    simp [verifyTypedKernelEnv, liftModuleEnv, verifyKernelEnv_ndj_stream_init]
  have hSiDec : TypedDecode.decodeTypedBody GeneratedVerify.spec_341.rawBytes =
      some (liftBody ⟨1, verifyNdjStreamInitInstrs⟩) :=
    TypedDecode.decodeBody_implies_typed decode_verify_ndj_stream_init
  refine tpwp_call_spec (args := []) (callerStk := []) hSiFn hSiDec rfl rfl
    (tpwp_conseq (verify_ndj_stream_init_tpwp env0 m0 g0 hInv0) ?_)
  intro c1 st1 hpost1
  cases c1 with
  | br _ => exact False.elim hpost1
  | normal | ret =>
    obtain ⟨_, g1, hg1, hInv1⟩ := hpost1
    intro retVals1 htk1 _
    have hnr341 : GeneratedVerify.spec_341.numResults = 0 := rfl
    simp only [liftSpec, List.length_replicate, hnr341, takeTypedVals, Option.some.injEq] at htk1; subst htk1
    rw [hg1]
    tstep; tstep
    have hPlFn : verifyTypedKernelEnv.funcs FuncId.ndj_process_line = some (liftSpec GeneratedVerify.spec_342) := by
      simp [verifyTypedKernelEnv, liftModuleEnv, verifyKernelEnv_ndj_process_line]
    have hPlDec : TypedDecode.decodeTypedBody GeneratedVerify.spec_342.rawBytes =
        some (liftBody ⟨3, verifyNdjProcessLineInstrs⟩) :=
      TypedDecode.decodeBody_implies_typed decode_verify_ndj_process_line
    refine tpwp_call_spec (args := [.i32 byteLen, .i32 bufPtr]) (callerStk := []) hPlFn hPlDec rfl rfl
      (tpwp_conseq (verify_ndj_process_line_tpwp hStep bufPtr byteLen hInv1) ?_)
    intro c2 st2 hpost2
    cases c2 with
    | br _ => exact False.elim hpost2
    | normal | ret =>
      obtain ⟨hstk2, g2, ext2, hg2, hInv2⟩ := hpost2
      intro retVals2 htk2 _
      have hnr342 : GeneratedVerify.spec_342.numResults = 1 := rfl
      rcases hstk2 with h0 | h1
      · rw [h0] at htk2; simp [liftSpec, hnr342, takeTypedVals] at htk2; subst htk2
        apply tpwp_nil; exact ⟨Or.inl rfl, g2, ext2, hg2, hInv2.validEnv, hInv2.canaries, hInv2.arena⟩
      · rw [h1] at htk2; simp [liftSpec, hnr342, takeTypedVals] at htk2; subst htk2
        apply tpwp_nil; exact ⟨Or.inr rfl, g2, ext2, hg2, hInv2.validEnv, hInv2.canaries, hInv2.arena⟩

end Proofs.NdjsonEntry
