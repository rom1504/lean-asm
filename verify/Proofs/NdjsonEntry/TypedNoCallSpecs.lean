import Proofs.NdjsonEntry.TypedSkipWsBridge

/-!
  `Proofs.NdjsonEntry.TypedNoCallSpecs` — Wave 28 Track A4:
  Zero-hypothesis `TPWP` lifts for zero-call `i32`-exact helpers on `verifyTypedKernelEnv`:
  - `verify_ndj_stream_init_tpwp` (`GeneratedVerify.spec_341`, 193 B)
  - `verify_set_error_tpwp` (`GeneratedVerify.spec_4`)
  - `TypedParseLineStepSound` (typed single-line `$ndj_parse_line` contract)
-/

namespace Proofs.NdjsonEntry

open Wasm Wasm.Hoare Wasm.TypedDecode Kernel Spec Generated.Vertical GeneratedVerify
open Proofs.VerticalCore Proofs.VerticalF3

/-- Real-bytecode `TPWP` for `$ndj_stream_init` (`GeneratedVerify.spec_341`, 193 B)
    lifted automatically via `tpwp_of_pwp_nocall` — ZERO unproven hypotheses! -/
theorem verify_ndj_stream_init_tpwp (env0 : VEnv) (m0 : ByteMem) (g0 : Nat → UInt32)
    (hInv : NdjKernelInv m0 g0 env0) :
    TPWP verifyTypedKernelEnv (verifyNdjStreamInitInstrs.map liftInstr)
      { locals := initTypedLocals [] [.i32], globals := liftLocals g0, mem := m0, stack := [] }
      (TypedFuncPost (fun st' =>
        st'.stack = [] ∧ ∃ g' : Nat → UInt32,
          st'.globals = liftLocals g' ∧ NdjKernelInv st'.mem g' env0)) := by
  have hnc : tInstrsNoCall (verifyNdjStreamInitInstrs.map liftInstr) = true := by
    simp [verifyNdjStreamInitInstrs, liftInstr, tInstrsNoCall, tInstrNoCall]
  have hexact : isI32ExactBody (envSigOf (fun _ => none)) verifyNdjStreamInitInstrs = true := by decide
  have hst0 : ({ locals := initTypedLocals [] [.i32], globals := liftLocals g0, mem := m0, stack := [] } : TypedState) =
      liftState { locals := initLocals [], globals := g0, mem := m0, stack := [] } := by
    simp only [liftState, liftStack, List.map_nil]
    have hloc := initTypedLocals_lift [] 1
    simpa [List.replicate] using congrArg (fun l => TypedState.mk l (liftLocals g0) m0 []) hloc
  rw [hst0]
  refine tpwp_conseq
    (tpwp_of_pwp_nocall verifyTypedKernelEnv hnc hexact rfl
      (verify_ndj_stream_init_preserves_inv (fun _ => none) env0 m0 g0 hInv)) ?_
  intro ctrl st' ⟨bs', hst, hpost⟩
  subst hst
  cases ctrl with
  | br _ => simp [FuncPost] at hpost
  | normal =>
    simp only [FuncPost] at hpost
    obtain ⟨_, hstk, hinv'⟩ := hpost
    exact ⟨by simp [liftState, liftStack, hstk], bs'.globals, rfl, hinv'⟩
  | ret =>
    simp only [FuncPost] at hpost
    obtain ⟨_, hstk, hinv'⟩ := hpost
    exact ⟨by simp [liftState, liftStack, hstk], bs'.globals, rfl, hinv'⟩

/-- Real-bytecode `TPWP` for `$set_error` (`GeneratedVerify.spec_4`) lifted via `tpwp_of_pwp_nocall`. -/
theorem verify_set_error_tpwp (code a b : UInt32) (g0 : Nat → UInt32) (m0 : ByteMem) :
    ∃ body : TFuncBody,
      TypedDecode.decodeTypedBody GeneratedVerify.spec_4.rawBytes = some body ∧
      TPWP verifyTypedKernelEnv body.instrs
        { locals := initTypedLocals [.i32 code, .i32 a, .i32 b] body.localTypes,
          globals := liftLocals g0, mem := m0, stack := [] }
        (TypedFuncPost (fun st' =>
          st'.stack = [] ∧ st'.globals = liftLocals g0 ∧
          Modifies NdjWriteRegion NdjGlobals ⟨initLocals [code, a, b], g0, m0, []⟩
            ⟨initLocals [code, a, b], g0, st'.mem, []⟩)) := by
  let body0 : FuncBody := ⟨0, [ .i32Const 0, .i32Load 2 0, .i32Eqz,
    .localGet 0, .i32Eqz, .i32Or,
    .ifElse .empty
      [ .i32Const 0, .localGet 0, .i32Store 2 0,
        .i32Const 4, .localGet 1, .i32Store 2 0,
        .i32Const 8, .localGet 2, .i32Store 2 0 ]
      [] ]⟩
  have hdec0 : Decode.decodeBody GeneratedVerify.spec_4.rawBytes = some body0 := rfl
  have hdecT := TypedDecode.decodeBody_implies_typed hdec0
  refine ⟨liftBody body0, hdecT, ?_⟩
  have hnc : tInstrsNoCall (body0.instrs.map liftInstr) = true := by
    simp [body0, liftInstr, tInstrsNoCall, tInstrNoCall]
  have hexact : isI32ExactBody (envSigOf (fun _ => none)) body0.instrs = true := by decide
  have hst0 : ({ locals := initTypedLocals [.i32 code, .i32 a, .i32 b] (liftBody body0).localTypes,
                 globals := liftLocals g0, mem := m0, stack := [] } : TypedState) =
      liftState { locals := initLocals [code, a, b], globals := g0, mem := m0, stack := [] } := by
    simp only [liftBody, body0, List.replicate, liftState, liftStack, List.map_nil]
    have hloc := initTypedLocals_lift [code, a, b] 0
    simpa [List.replicate] using congrArg (fun l => TypedState.mk l (liftLocals g0) m0 []) hloc
  rw [hst0]
  refine tpwp_conseq
    (tpwp_of_pwp_nocall verifyTypedKernelEnv hnc hexact rfl
      (set_error_pwp_ndj (fun _ => none) code a b g0 m0)) ?_
  intro ctrl st' ⟨bs', hst, hpost⟩
  subst hst
  cases ctrl with
  | br _ => simp [FuncPost] at hpost
  | normal =>
    simp only [FuncPost] at hpost
    obtain ⟨_, hstk, hg, hmod⟩ := hpost
    exact ⟨by simp [liftState, liftStack, hstk], by simp [liftState, hg], ⟨hmod.1, hmod.2.1, fun _ _ => rfl⟩⟩
  | ret =>
    simp only [FuncPost] at hpost
    obtain ⟨_, hstk, hg, hmod⟩ := hpost
    exact ⟨by simp [liftState, liftStack, hstk], by simp [liftState, hg], ⟨hmod.1, hmod.2.1, fun _ _ => rfl⟩⟩

/-- Typed single-line `$ndj_parse_line` contract on `verifyTypedKernelEnv`. -/
def TypedParseLineStepSound (tenv : TypedModuleEnv) : Prop :=
  ∀ (env0 : VEnv) (m0 : ByteMem) (g0 : Nat → UInt32),
    NdjKernelInv m0 g0 env0 →
    ∃ spec body,
      tenv.funcs FuncId.ndj_parse_line = some spec ∧
      spec.sig = { paramTypes := [], resultTypes := [.i32] } ∧
      TypedDecode.decodeTypedBody spec.rawBytes = some body ∧
      TPWP tenv body.instrs
        { locals := initTypedLocals [] body.localTypes, globals := liftLocals g0, mem := m0, stack := [] }
        (TypedFuncPost (fun st' =>
          (st'.stack = [.i32 0] ∨ st'.stack = [.i32 1]) ∧
          ∃ (g' : Nat → UInt32) (ext : List VDecl),
            st'.globals = liftLocals g' ∧ NdjKernelInv st'.mem g' (ext ++ env0)))

end Proofs.NdjsonEntry
