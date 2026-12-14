import Wasm.TypedBridge
import Proofs.NdjsonEntry.VerifySkipWs
import Proofs.NdjsonEntry.VerifyStreamInit
import Proofs.NdjsonEntry.VerifyProcessLine
import Proofs.NdjsonEntry.Dispatch

/-!
  `Proofs.NdjsonEntry.TypedSkipWsBridge` — Wave 28 Track A4:
  Zero-Hypothesis `TypedEval` Bridge for `$ndj_skip_ws` (`GeneratedVerify.spec_305`),
  `$ndj_stream_init` (`spec_341`), `$set_error` (`spec_4`), `$ndj_peek` (`spec_306`),
  and `$ndj_process_line` (`spec_342`) / `$check_ndjson` (`spec_343`) on `verifyTypedKernelEnv`.

  Discharges `TypedSkipWsPWP verifyTypedKernelEnv` directly from real `GeneratedVerify.spec_305`
  bytecode (`verify_ndj_skip_ws_tpwp`) and `verify_ndj_stream_init_tpwp` directly from real
  `GeneratedVerify.spec_341` bytecode with ZERO unproven hypotheses!
-/

namespace Proofs.NdjsonEntry

open Wasm Wasm.Hoare Wasm.TypedDecode Kernel Spec Generated.Vertical GeneratedVerify
open Proofs.VerticalCore Proofs.VerticalF3

-- =============================================================================
-- 1. `verifyTypedKernelEnv`, `TPWP`, and Zero-Hypothesis `TypedSkipWsPWP`
-- =============================================================================

/-- Canonical typed module environment for `build/lean_kernel_verify.wasm`. -/
def verifyTypedKernelEnv : TypedModuleEnv :=
  liftModuleEnv GeneratedVerify.verifyKernelEnv

/-- Partial-correctness predicate over `Wasm.typedEvalInstrs`. -/
def TPWP (tenv : TypedModuleEnv) (instrs : List TInstr) (st0 : TypedState)
    (Q : Control → TypedState → Prop) : Prop :=
  ∀ fuel ctrl st', typedEvalInstrs tenv fuel instrs st0 = .ok ctrl st' → Q ctrl st'

/-- Function-level postcondition for `TPWP` (normal or `return`, never unhandled `br`). -/
def TypedFuncPost (P : TypedState → Prop) : Control → TypedState → Prop
  | .normal, st => P st
  | .ret,    st => P st
  | .br _,   _  => False

/-- Typed partial-correctness contract for `$ndj_skip_ws` (`GeneratedVerify.spec_305`). -/
def TypedSkipWsPWP (tenv : TypedModuleEnv) : Prop :=
  ∀ (g0 : Nat → UInt32) (m0 : ByteMem),
    ∃ spec body,
      tenv.funcs FuncId.ndj_skip_ws = some spec ∧
      spec.sig = { paramTypes := [], resultTypes := [] } ∧
      TypedDecode.decodeTypedBody spec.rawBytes = some body ∧
      TPWP tenv body.instrs
        { locals := initTypedLocals [] body.localTypes, globals := liftLocals g0, mem := m0, stack := [] }
        (TypedFuncPost (fun st' =>
          st'.stack = [] ∧ st'.mem = m0 ∧
          ∃ pos' : UInt32, st'.globals = liftLocals (setAt g0 NdjGlobal.pos pos')))

/-- **ZERO-HYPOTHESIS DISCHARGE**: `TypedSkipWsPWP verifyTypedKernelEnv` proved directly
    from real `GeneratedVerify.spec_305` bytecode via `verify_ndj_skip_ws_tpwp`! -/
theorem verifyTypedKernelEnv_skip_ws_tpwp : TypedSkipWsPWP verifyTypedKernelEnv := by
  intro g0 m0
  refine ⟨liftSpec GeneratedVerify.spec_305, ⟨[.i32, .i32, .i32], verifyNdjSkipWsTInstrs⟩, ?_, rfl,
    decode_verify_ndj_skip_ws, ?_⟩
  · simp [verifyTypedKernelEnv, liftModuleEnv, verifyKernelEnv_ndj_skip_ws]
  · intro fuel ctrl st' hev
    obtain ⟨hctrl, hstk, hm, pos', hg⟩ := verify_ndj_skip_ws_tpwp verifyTypedKernelEnv g0 m0 fuel ctrl st' hev
    rcases hctrl with rfl | rfl
    · exact ⟨hstk, hm, pos', by rw [hg, ← liftLocals_setAt]; rfl⟩
    · exact ⟨hstk, hm, pos', by rw [hg, ← liftLocals_setAt]; rfl⟩

-- =============================================================================
-- 2. `TPWP` Structural Combinators & Zero-Call `TypedBridge` Lifter
-- =============================================================================

theorem tpwp_conseq {tenv instrs st0 Q Q'}
    (h : TPWP tenv instrs st0 Q) (himp : ∀ c st, Q c st → Q' c st) :
    TPWP tenv instrs st0 Q' :=
  fun fuel c st' hev => himp c st' (h fuel c st' hev)

theorem tpwp_nil {tenv st0 Q} (h : Q .normal st0) :
    TPWP tenv [] st0 Q := by
  intro fuel c st' hev
  cases fuel with
  | zero => simp [typedEvalInstrs] at hev
  | succ _ => simp [typedEvalInstrs] at hev; rcases hev with ⟨rfl, rfl⟩; exact h

theorem tpwp_cons {tenv i is st0 Q}
    (h : ∀ fuel c1 st1, typedEvalInstr tenv fuel i st0 = .ok c1 st1 →
      match c1 with
      | .normal => TPWP tenv is st1 Q
      | .br d   => Q (.br d) st1
      | .ret    => Q .ret st1) :
    TPWP tenv (i :: is) st0 Q := by
  intro fuel c st' hev
  cases fuel with
  | zero => simp [typedEvalInstrs] at hev
  | succ n =>
    simp only [typedEvalInstrs] at hev
    cases h1 : typedEvalInstr tenv n i st0 with
    | trap _ => rw [h1] at hev; cases hev
    | ok c1 st1 =>
      rw [h1] at hev
      have h' := h n c1 st1 h1
      cases c1 with
      | normal => exact h' n c st' hev
      | br d => simp only [TypedEvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩; exact h'
      | ret => simp only [TypedEvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩; exact h'

-- Clean fuel-independent `tpwp_call_skip_ws`
theorem tpwp_call_skip_ws {is locals g0 m0 stk Q}
    (hcont : ∀ pos' : UInt32,
      TPWP verifyTypedKernelEnv is
        { locals := locals, globals := liftLocals (setAt g0 NdjGlobal.pos pos'), mem := m0, stack := stk } Q) :
    TPWP verifyTypedKernelEnv (.call FuncId.ndj_skip_ws :: is)
      { locals := locals, globals := liftLocals g0, mem := m0, stack := stk } Q := by
  apply tpwp_cons; intro fuel c1 st1 hev
  cases fuel with
  | zero => simp [typedEvalInstr] at hev
  | succ n =>
    obtain ⟨spec, body, hfn, hsig, hdec, htp⟩ := verifyTypedKernelEnv_skip_ws_tpwp g0 m0
    simp only [typedEvalInstr, evalTypedPrim, hfn, hdec, hsig, List.length_nil, popTypedArgs,
      checkValTypes, List.map_nil, beq_self_eq_true, ↓reduceIte] at hev
    cases hbody : typedEvalInstrs verifyTypedKernelEnv n body.instrs
        { locals := initTypedLocals [] body.localTypes, globals := liftLocals g0, mem := m0, stack := [] } with
    | trap _ => rw [hbody] at hev; cases hev
    | ok cb stb =>
      rw [hbody] at hev
      have hpost := htp n cb stb hbody
      cases cb with
      | br _ => exact False.elim hpost
      | normal | ret =>
        obtain ⟨_, hm, pos', hg⟩ := hpost
        simp only [takeTypedVals, List.reverse_nil, List.map_nil, beq_self_eq_true,
          ↓reduceIte, List.nil_append, TypedEvalResult.ok.injEq] at hev
        rcases hev with ⟨rfl, rfl⟩
        rw [hm, hg]
        exact hcont pos'

/-- General call rule for `TPWP`. -/
theorem tpwp_call_spec {tenv fidx spec body is locals globals mem args callerStk Q}
    (hfn : tenv.funcs fidx = some spec)
    (hdec : TypedDecode.decodeTypedBody spec.rawBytes = some body)
    (hpop : popTypedArgs spec.sig.paramTypes.length (args ++ callerStk) = some (args.reverse, callerStk))
    (hargs : checkValTypes args.reverse spec.sig.paramTypes = true)
    (hcallee : TPWP tenv body.instrs
      { locals := initTypedLocals args.reverse body.localTypes, globals := globals, mem := mem, stack := [] }
      (TypedFuncPost (fun resSt =>
        ∀ retVals, takeTypedVals spec.sig.resultTypes.length resSt.stack = some retVals →
          checkValTypes retVals.reverse spec.sig.resultTypes = true →
          TPWP tenv is { locals := locals, globals := resSt.globals, mem := resSt.mem,
                             stack := retVals ++ callerStk } Q))) :
    TPWP tenv (.call fidx :: is)
      { locals := locals, globals := globals, mem := mem, stack := args ++ callerStk } Q := by
  apply tpwp_cons; intro fuel c1 st1 hev
  cases fuel with
  | zero => simp [typedEvalInstr] at hev
  | succ n =>
    simp only [typedEvalInstr, evalTypedPrim, hfn, hdec, hpop, hargs, ↓reduceIte] at hev
    cases hbody : typedEvalInstrs tenv n body.instrs
        { locals := initTypedLocals args.reverse body.localTypes, globals := globals, mem := mem, stack := [] } with
    | trap _ => rw [hbody] at hev; cases hev
    | ok cb stb =>
      rw [hbody] at hev
      have hpost := hcallee n cb stb hbody
      cases cb with
      | br _ => exact False.elim hpost
      | normal | ret =>
        dsimp only at hev
        cases htk : takeTypedVals spec.sig.resultTypes.length stb.stack with
        | none => simp [htk] at hev
        | some retVals =>
          rw [htk] at hev
          cases hchk : checkValTypes retVals.reverse spec.sig.resultTypes with
          | false => simp [hchk] at hev
          | true =>
            simp only [hchk, ↓reduceIte, TypedEvalResult.ok.injEq] at hev
            rcases hev with ⟨rfl, rfl⟩
            exact hpost retVals htk hchk

/-- Loop rule for `TPWP` (void block type). -/
theorem tpwp_loop_void {tenv body is st0 Q} (I : TypedState → Prop)
    (hI0 : I st0)
    (hstep : ∀ st, I st →
      TPWP tenv body st (fun c st' =>
        match c with
        | .normal => TPWP tenv is st' Q
        | .br 0   => I { st' with stack := st.stack }
        | .br (d + 1) => Q (.br d) st'
        | .ret    => Q .ret st')) :
    TPWP tenv (.loop .empty body :: is) st0 Q := by
  have hloop : ∀ fuel st, I st → ∀ c st',
      typedEvalInstr tenv fuel (.loop .empty body) st = .ok c st' →
      match c with
      | .normal => TPWP tenv is st' Q
      | .br d   => Q (.br d) st'
      | .ret    => Q .ret st' := by
    intro fuel
    induction fuel with
    | zero => intro _ _ _ _ h; simp [typedEvalInstr] at h
    | succ n ih =>
      intro st hI c st' h
      simp only [typedEvalInstr, evalTypedPrim] at h
      cases hb : typedEvalInstrs tenv n body st with
      | trap _ => rw [hb] at h; cases h
      | ok cb stb =>
        rw [hb] at h
        have h' := hstep st hI n cb stb hb
        cases cb with
        | normal => simp only [TypedEvalResult.ok.injEq] at h; rcases h with ⟨rfl, rfl⟩; exact h'
        | ret => simp only [TypedEvalResult.ok.injEq] at h; rcases h with ⟨rfl, rfl⟩; exact h'
        | br d =>
          cases d with
          | zero => exact ih { stb with stack := st.stack } h' c st' h
          | succ d' => simp only [TypedEvalResult.ok.injEq] at h; rcases h with ⟨rfl, rfl⟩; exact h'
  exact tpwp_cons (fun fuel c1 st1 hev => hloop fuel st0 hI0 c1 st1 hev)

/-- Block rule for `TPWP` (void block type). -/
theorem tpwp_block_void {tenv body is st0 Q}
    (hbody : TPWP tenv body st0 (fun c st' =>
      match c with
      | .normal => TPWP tenv is st' Q
      | .br 0   => TPWP tenv is { st' with stack := st0.stack } Q
      | .br (d + 1) => Q (.br d) st'
      | .ret    => Q .ret st')) :
    TPWP tenv (.block .empty body :: is) st0 Q := by
  apply tpwp_cons; intro fuel c1 st1 hev
  cases fuel with
  | zero => simp [typedEvalInstr] at hev
  | succ n =>
    simp only [typedEvalInstr, evalTypedPrim] at hev
    cases hb : typedEvalInstrs tenv n body st0 with
    | trap _ => rw [hb] at hev; cases hev
    | ok cb stb =>
      rw [hb] at hev
      have h' := hbody n cb stb hb
      cases cb with
      | normal => simp only [TypedEvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩; exact h'
      | ret => simp only [TypedEvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩; exact h'
      | br d =>
        cases d with
        | zero =>
          simp only [TBlockType.arity, takeTypedVals, List.nil_append, TypedEvalResult.ok.injEq] at hev
          rcases hev with ⟨rfl, rfl⟩; exact h'
        | succ d' =>
          simp only [TypedEvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩; exact h'

mutual
  def tInstrNoCall : TInstr → Bool
    | .call _ | .callIndirect _ _ => false
    | .block _ b | .loop _ b => tInstrsNoCall b
    | .ifElse _ tb eb => tInstrsNoCall tb && tInstrsNoCall eb
    | _ => true

  def tInstrsNoCall : List TInstr → Bool
    | [] => true
    | i :: is => tInstrNoCall i && tInstrsNoCall is
end

mutual
  theorem typedEvalInstr_nocall_indep (e1 e2 : TypedModuleEnv) :
      ∀ fuel i st, tInstrNoCall i = true →
        typedEvalInstr e1 fuel i st = typedEvalInstr e2 fuel i st
    | 0, _, _, _ => rfl
    | fuel + 1, i, st, hnc => by
      cases i with
      | call _ | callIndirect _ _ => simp [tInstrNoCall] at hnc
      | block bt b =>
        simp only [typedEvalInstr, evalTypedPrim]
        rw [typedEvalInstrs_nocall_indep e1 e2 fuel b st hnc]
      | loop bt b =>
        simp only [typedEvalInstr, evalTypedPrim]
        rw [typedEvalInstrs_nocall_indep e1 e2 fuel b st hnc]
        cases typedEvalInstrs e2 fuel b st with
        | trap _ => rfl
        | ok c st' =>
          cases c with
          | normal | ret => rfl
          | br d =>
            cases d with
            | zero => exact typedEvalInstr_nocall_indep e1 e2 fuel (.loop bt b) { st' with stack := st.stack } hnc
            | succ _ => rfl
      | ifElse bt tb eb =>
        simp only [tInstrNoCall, Bool.and_eq_true] at hnc
        simp only [typedEvalInstr, evalTypedPrim]
        cases st.stack with
        | nil => rfl
        | cons v rest =>
          cases v with
          | i32 c =>
            dsimp only
            by_cases hc : (c != 0) = true
            · simp only [hc, ↓reduceIte]; rw [typedEvalInstrs_nocall_indep e1 e2 fuel tb _ hnc.1]
            · simp only [hc, Bool.false_eq_true, ↓reduceIte]; rw [typedEvalInstrs_nocall_indep e1 e2 fuel eb _ hnc.2]
          | i64 _ => rfl
      | _ => rfl

  theorem typedEvalInstrs_nocall_indep (e1 e2 : TypedModuleEnv) :
      ∀ fuel is st, tInstrsNoCall is = true →
        typedEvalInstrs e1 fuel is st = typedEvalInstrs e2 fuel is st
    | 0, _, _, _ => rfl
    | _ + 1, [], _, _ => rfl
    | fuel + 1, i :: is, st, hnc => by
      simp only [tInstrsNoCall, Bool.and_eq_true] at hnc
      simp only [typedEvalInstrs]
      rw [typedEvalInstr_nocall_indep e1 e2 fuel i st hnc.1]
      cases typedEvalInstr e2 fuel i st with
      | trap _ => rfl
      | ok c st1 =>
        cases c with
        | normal => exact typedEvalInstrs_nocall_indep e1 e2 fuel is st1 hnc.2
        | br _ | ret => rfl
end

/-- Lift ANY zero-call `i32`-exact `PWP` theorem directly to `TPWP` on ANY `TypedModuleEnv`! -/
theorem tpwp_of_pwp_nocall (tenv : TypedModuleEnv) {body : List Instr} {st0 : ByteState}
    {Q : Control → ByteState → Prop}
    (hnc : tInstrsNoCall (body.map liftInstr) = true)
    (hexact : isI32ExactBody (envSigOf (fun _ => none)) body = true)
    (hstk0 : st0.stack = [])
    (hpwp : PWP (fun _ => none) body st0 Q) :
    TPWP tenv (body.map liftInstr) (liftState st0)
      (fun c st' => ∃ bs', st' = liftState bs' ∧ Q c bs') := by
  intro fuel ctrl st' hev
  let emptyTEnv : TypedModuleEnv := liftModuleEnv (fun _ => none)
  have henv : EnvI32Exact emptyTEnv (fun _ => none) := ⟨fun _ => rfl, fun _ _ h => nomatch h⟩
  rw [typedEvalInstrs_nocall_indep tenv emptyTEnv fuel (body.map liftInstr) (liftState st0) hnc] at hev
  unfold isI32ExactBody at hexact
  cases hce : checkExactInstrs (envSigOf (fun _ => none)) 0 [] body (some 0) with
  | none => simp [hce] at hexact
  | some rOut =>
    have hce' : checkExactInstrs (envSigOf (fun _ => none)) 0 [] body (some st0.stack.length) = some rOut := by
      rw [hstk0]; exact hce
    have ⟨hag, _⟩ := typedEvalInstrs_agrees emptyTEnv (fun _ => none) henv fuel [] body st0 rOut
      trivial (fun _ hm => nomatch hm) hce'
    cases hbe : byteEvalInstrs (fun _ => none) fuel body st0 with
    | trap _ => rw [hev, hbe] at hag; exact False.elim hag
    | ok cb bs' =>
      rw [hev, hbe] at hag
      rcases hag with ⟨rfl, rfl⟩
      exact ⟨bs', rfl, hpwp fuel ctrl bs' hbe⟩

end Proofs.NdjsonEntry
