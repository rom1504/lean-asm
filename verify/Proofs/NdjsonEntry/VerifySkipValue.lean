import Proofs.NdjsonEntry.VerifySkipWs
import Proofs.NdjsonEntry.ScalarLexer
import Proofs.NdjsonEntry.Lexer

/-!
  `Proofs.NdjsonEntry.VerifySkipValue` — Wave 27 Track B3: Real-Bytecode `PWPn` / `PWP`
  Soundness & Frame Preservation for Scalar `$ndj_skip_value` (`GeneratedVerify.spec_314`, 535 B)
  on `GeneratedVerify.verifyKernelEnv`.

  Unlike `allKernelEnv` (where `$ndj_skip_value` uses `v128` SIMD in its string loop),
  `VERIFY_PROFILE=1` (`GeneratedVerify.verifyKernelEnv`) compiles `$ndj_skip_value` to a
  100% scalar recursive JSON value skipper (`string`, `object`, `array`, `true`/`false`/`null`,
  `number`), calling only `$ndj_err` (295), `$ndj_skip_ws` (305), `$ndj_peek` (306),
  `$ndj_expect` (307), and itself (314).

  Proves with ZERO open recursion hypotheses (via `PWPn` fuel induction):
  1. `ndj_peek_pwp` (`spec_306`) & `ndj_expect_pwp` (`spec_307`): real-bytecode `PWP`
     with `Modifies NdjWriteRegion NdjGlobals`.
  2. `decode_verify_ndj_skip_value`: exact `rfl`-decoded body of `GeneratedVerify.spec_314`.
  3. `verify_ndj_skip_value_pwpn` & `verify_ndj_skip_value_pwp`: real-bytecode frame
     preservation (`Modifies NdjWriteRegion NdjGlobals`, preserving `CanariesIntact` & `ArenaValid`).
-/

namespace Proofs.NdjsonEntry

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated.Vertical GeneratedVerify Proofs.VerticalCore

-- =============================================================================
-- 1. Real-Bytecode `PWP` for `$ndj_peek` (`spec_306`) & `$ndj_expect` (`spec_307`)
-- =============================================================================

private theorem modifies_pos_ndj {l1 l2 : Nat → UInt32} {g : Nat → UInt32} {m : ByteMem}
    {stk1 stk2 : List UInt32} {v : UInt32} :
    Modifies NdjWriteRegion NdjGlobals ⟨l1, g, m, stk1⟩ ⟨l2, setAt g NdjGlobal.pos v, m, stk2⟩ := by
  refine ⟨rfl, fun _ _ => rfl, fun i hi => ?_⟩
  have hne : i ≠ NdjGlobal.pos := fun h => by subst h; exact hi ⟨by decide, by decide⟩
  simp [setAt, beq_false_of_ne hne]

/-- Real-bytecode `PWP` for `$ndj_peek` (`spec_306`): modifies only `NdjWriteRegion`/`NdjGlobals`,
    preserves `endPos`, and returns a single `UInt32` (byte or `-1`). -/
theorem ndj_peek_pwp (env : ModuleEnv) (hSkip : SkipWsPWP env)
    (g0 : Nat → UInt32) (m0 : ByteMem) :
    PWP env ndjPeekInstrs { locals := initLocals [], globals := g0, mem := m0, stack := [] }
      (FuncPost (fun st' =>
        Modifies NdjWriteRegion NdjGlobals ⟨initLocals [], g0, m0, []⟩ st' ∧
        st'.globals NdjGlobal.endPos = g0 NdjGlobal.endPos ∧
        ∃ v : UInt32, st'.stack = [v])) := by
  unfold ndjPeekInstrs FuncPost
  pwp_vcg
  · exact ⟨Modifies.refl _ _ _, _, rfl⟩
  · exact ⟨Modifies.refl _ _ _, _, rfl⟩
  · obtain ⟨swSpec, swBody, hSwEnv, hSwP, hSwR, hSwDec, hSwPwp⟩ := hSkip ⟨initLocals [], g0, m0, []⟩
    refine Wasm.Hoare.pwp_call hSwEnv hSwDec (by rw [hSwP]; rfl) hSwPwp ?_
    intro r ⟨hStk, _, hModSw, hEndSw⟩ retVals hTake
    rw [hStk, hSwR] at hTake; simp [takeResults] at hTake; subst hTake
    pwp_vcg
    · exact ⟨hModSw, hEndSw, _, rfl⟩

/-- Real-bytecode `PWP` for `$ndj_expect` (`spec_307`): modifies only `NdjWriteRegion`/`NdjGlobals`,
    preserves `endPos`, and returns a single `UInt32` (`0` or `1`). -/
theorem ndj_expect_pwp (env : ModuleEnv)
    (hSetErr : env FuncId.set_error = some Generated.All.spec_4)
    (hErr : env FuncId.ndj_err = some Generated.All.spec_295)
    (hSkip : SkipWsPWP env) (ch : UInt32) (g0 : Nat → UInt32) (m0 : ByteMem) :
    PWP env ndjExpectInstrs { locals := initLocals [ch], globals := g0, mem := m0, stack := [] }
      (FuncPost (fun st' =>
        Modifies NdjWriteRegion NdjGlobals ⟨initLocals [ch], g0, m0, []⟩ st' ∧
        st'.globals NdjGlobal.endPos = g0 NdjGlobal.endPos ∧
        ∃ v : UInt32, st'.stack = [v])) := by
  obtain ⟨errBody, hErrDec, hErrPwp⟩ := ndj_err_pwp env hSetErr
  unfold ndjExpectInstrs FuncPost
  pwp_vcg
  · refine Wasm.Hoare.pwp_call hErr hErrDec (by rfl) (hErrPwp 210 g0 m0) ?_
    intro r ⟨hStk, hG, hMod⟩ retVals hTake
    rw [hStk] at hTake; simp [takeResults, Generated.All.spec_295] at hTake; subst hTake
    pwp_vcg; exact ⟨hMod, by rw [hG], _, rfl⟩
  · exact ⟨modifies_pos_ndj, rfl, _, rfl⟩
  · obtain ⟨swSpec, swBody, hSwEnv, hSwP, hSwR, hSwDec, hSwPwp⟩ := hSkip ⟨initLocals [ch], g0, m0, []⟩
    refine Wasm.Hoare.pwp_call hSwEnv hSwDec (by rw [hSwP]; rfl) hSwPwp ?_
    intro r ⟨hStk, _, hModSw, hEndSw⟩ retVals hTake
    rw [hStk, hSwR] at hTake; simp [takeResults] at hTake; subst hTake
    pwp_vcg
    · refine Wasm.Hoare.pwp_call hErr hErrDec (by rfl) (hErrPwp 210 r.globals r.mem) ?_
      intro r2 ⟨hStk2, hG2, hMod2⟩ retVals2 hTake2
      rw [hStk2] at hTake2; simp [takeResults, Generated.All.spec_295] at hTake2; subst hTake2
      pwp_vcg; exact ⟨Modifies.trans hModSw hMod2, by rw [hG2, hEndSw], _, rfl⟩
    · exact ⟨Modifies.trans hModSw modifies_pos_ndj, hEndSw, _, rfl⟩
    · refine Wasm.Hoare.pwp_call hErr hErrDec (by rfl) (hErrPwp 211 r.globals r.mem) ?_
      intro r2 ⟨hStk2, hG2, hMod2⟩ retVals2 hTake2
      rw [hStk2] at hTake2; simp [takeResults, Generated.All.spec_295] at hTake2; subst hTake2
      pwp_vcg; exact ⟨Modifies.trans hModSw hMod2, by rw [hG2, hEndSw], _, rfl⟩
  · refine Wasm.Hoare.pwp_call hErr hErrDec (by rfl) (hErrPwp 211 g0 m0) ?_
    intro r ⟨hStk, hG, hMod⟩ retVals hTake
    rw [hStk] at hTake; simp [takeResults, Generated.All.spec_295] at hTake; subst hTake
    pwp_vcg; exact ⟨hMod, by rw [hG], _, rfl⟩

-- =============================================================================
-- 2. Modular Decoded Body of Scalar `$ndj_skip_value` (`spec_314`, 535 B)
-- =============================================================================

private def skipValStrBranch : List Instr :=
  [ .localGet 1, .i32Const 1, .i32Add, .localSet 1,
    .loop .empty
      [ .localGet 1, .localGet 2, .i32GeU,
        .ifElse .empty [.i32Const 232, .call FuncId.ndj_err, .ret] [],
        .localGet 1, .i32Load8U 0 0, .localSet 3,
        .localGet 3, .i32Const 34, .i32Eq,
        .ifElse .empty
          [ .localGet 1, .i32Const 1, .i32Add, .globalSet NdjGlobal.pos, .i32Const 1, .ret ] [],
        .localGet 3, .i32Const 92, .i32Eq,
        .ifElse .empty
          [ .localGet 1, .i32Const 1, .i32Add, .localGet 2, .i32GeU,
            .ifElse .empty [.i32Const 232, .call FuncId.ndj_err, .ret] [],
            .localGet 1, .i32Const 2, .i32Add, .localSet 1 ]
          [ .localGet 3, .i32Const 32, .i32LtU,
            .ifElse .empty [.i32Const 232, .call FuncId.ndj_err, .ret] [],
            .localGet 1, .i32Const 1, .i32Add, .localSet 1 ],
        .br 0 ] ]

private def skipValObjArrBranch : List Instr :=
  [ .localGet 3, .i32Const 2, .i32Add, .localSet 4,
    .localGet 1, .i32Const 1, .i32Add, .globalSet NdjGlobal.pos,
    .call FuncId.ndj_peek, .localGet 4, .i32Eq,
    .ifElse .empty
      [ .globalGet NdjGlobal.pos, .i32Const 1, .i32Add, .globalSet NdjGlobal.pos, .i32Const 1, .ret ] [],
    .loop .empty
      [ .localGet 4, .i32Const 125, .i32Eq,
        .ifElse .empty
          [ .localGet 0, .i32Const 1, .i32Add, .call FuncId.ndj_skip_value, .i32Eqz,
            .ifElse .empty [.i32Const 0, .ret] [],
            .i32Const 58, .call FuncId.ndj_expect, .i32Eqz,
            .ifElse .empty [.i32Const 0, .ret] [] ]
          [],
        .localGet 0, .i32Const 1, .i32Add, .call FuncId.ndj_skip_value, .i32Eqz,
        .ifElse .empty [.i32Const 0, .ret] [],
        .call FuncId.ndj_peek, .localSet 3,
        .localGet 3, .i32Const 44, .i32Eq,
        .ifElse .empty
          [ .globalGet NdjGlobal.pos, .i32Const 1, .i32Add, .globalSet NdjGlobal.pos, .br 1 ] [],
        .localGet 3, .localGet 4, .i32Eq,
        .ifElse .empty
          [ .globalGet NdjGlobal.pos, .i32Const 1, .i32Add, .globalSet NdjGlobal.pos, .i32Const 1, .ret ] [],
        .i32Const 233, .call FuncId.ndj_err, .ret ] ]

private def skipValLitBranch : List Instr :=
  [ .i32Const 5, .i32Const 4, .localGet 3, .i32Const 102, .i32Eq, .select, .localSet 4,
    .localGet 1, .localGet 4, .i32Add, .localGet 2, .i32GtU,
    .ifElse .empty [.i32Const 235, .call FuncId.ndj_err, .ret] [],
    .localGet 1, .localGet 4, .i32Add, .globalSet NdjGlobal.pos, .i32Const 1, .ret ]

private def skipValNumBranch : List Instr :=
  [ .localGet 1, .i32Const 1, .i32Add, .localSet 1,
    .block .empty
      [ .loop .empty
          [ .localGet 1, .localGet 2, .i32GeU, .brIf 1,
            .localGet 1, .i32Load8U 0 0, .localSet 3,
            .localGet 3, .i32Const 48, .i32GeU, .localGet 3, .i32Const 57, .i32LeU, .i32And,
            .localGet 3, .i32Const 46, .i32Eq,
            .localGet 3, .i32Const 101, .i32Eq, .i32Or,
            .localGet 3, .i32Const 69, .i32Eq,
            .localGet 3, .i32Const 43, .i32Eq,
            .localGet 3, .i32Const 45, .i32Eq, .i32Or, .i32Or, .i32Or, .i32Or,
            .ifElse .empty [.localGet 1, .i32Const 1, .i32Add, .localSet 1, .br 1] [],
            .br 1 ] ],
    .localGet 1, .globalSet NdjGlobal.pos, .i32Const 1, .ret ]

private def skipValNumAndErr : List Instr :=
  [ .localGet 3, .i32Const 45, .i32Eq,
    .localGet 3, .i32Const 48, .i32GeU, .localGet 3, .i32Const 57, .i32LeU, .i32And, .i32Or,
    .ifElse .empty skipValNumBranch [],
    .i32Const 237, .call FuncId.ndj_err ]

private def skipValLitTail : List Instr :=
  [ .localGet 3, .i32Const 116, .i32Eq, .localGet 3, .i32Const 110, .i32Eq,
    .localGet 3, .i32Const 102, .i32Eq, .i32Or, .i32Or,
    .ifElse .empty skipValLitBranch [] ] ++ skipValNumAndErr

private def skipValObjTail : List Instr :=
  [ .localGet 3, .i32Const 123, .i32Eq, .localGet 3, .i32Const 91, .i32Eq, .i32Or,
    .ifElse .empty skipValObjArrBranch [] ] ++ skipValLitTail

private def skipValStrTail : List Instr :=
  [ .localGet 3, .i32Const 34, .i32Eq,
    .ifElse .empty skipValStrBranch [] ] ++ skipValObjTail

/-- Exact decoded `Wasm.Instr` body of scalar `$ndj_skip_value` (`GeneratedVerify.spec_314`). -/
def verifyNdjSkipValueInstrs : List Instr :=
  [ .localGet 0, .i32Const 64, .i32GtU,
    .ifElse .empty [.i32Const 230, .call FuncId.ndj_err, .ret] [],
    .globalGet NdjGlobal.pos, .localSet 1,
    .globalGet NdjGlobal.endPos, .localSet 2,
    .localGet 1, .localGet 2, .i32GeU,
    .ifElse .empty [.i32Const 231, .call FuncId.ndj_err, .ret] [],
    .localGet 1, .i32Load8U 0 0, .localSet 3,
    .localGet 3, .i32Const 32, .i32LeU,
    .ifElse .empty
      [ .call FuncId.ndj_skip_ws,
        .globalGet NdjGlobal.pos, .localSet 1,
        .localGet 1, .localGet 2, .i32GeU,
        .ifElse .empty [.i32Const 231, .call FuncId.ndj_err, .ret] [],
        .localGet 1, .i32Load8U 0 0, .localSet 3 ]
      [] ] ++ skipValStrTail

set_option maxRecDepth 4096 in
theorem decode_verify_ndj_skip_value :
    Decode.decodeBody GeneratedVerify.spec_314.rawBytes =
      some ⟨4, verifyNdjSkipValueInstrs⟩ := rfl

-- =============================================================================
-- 3. Modular Branch Proofs + Fuel-Indexed `PWPn` for `$ndj_skip_value` (`spec_314`)
-- =============================================================================

private abbrev SkipValPost (st0 : ByteState) : CtrlPred :=
  FuncPost (fun st' =>
    Modifies NdjWriteRegion NdjGlobals st0 st' ∧
    st'.globals NdjGlobal.endPos = st0.globals NdjGlobal.endPos ∧
    ∃ v : UInt32, st'.stack = [v])

private theorem skipVal_numAndErr_pwpn (env : ModuleEnv) (n : Nat)
    (hSetErr : env FuncId.set_error = some Generated.All.spec_4)
    (hErr : env FuncId.ndj_err = some Generated.All.spec_295)
    (st0 : ByteState) (l g : Nat → UInt32) (m : ByteMem)
    (hMod0 : Modifies NdjWriteRegion NdjGlobals st0 ⟨l, g, m, []⟩)
    (hEnd0 : g NdjGlobal.endPos = st0.globals NdjGlobal.endPos) :
    PWPn env (n + 1) skipValNumAndErr ⟨l, g, m, []⟩ (SkipValPost st0) := by
  obtain ⟨errBody, hErrDec, hErrPwp⟩ := ndj_err_pwp env hSetErr
  unfold skipValNumAndErr skipValNumBranch SkipValPost FuncPost
  pwpn_vcg
  · pwpn_loop (fun s => s.mem = m ∧ s.globals = g ∧ s.stack = [])
    · exact ⟨rfl, rfl, rfl⟩
    · rintro ⟨l1, g1, m1, stk1⟩ ⟨hm1, hg1, hstk1⟩
      subst hm1; subst hg1; subst hstk1
      pwpn_vcg
      · pwpn_vcg; exact ⟨Modifies.trans hMod0 modifies_pos_ndj, hEnd0, _, rfl⟩
      · pwpn_vcg; exact ⟨Modifies.trans hMod0 modifies_pos_ndj, hEnd0, _, rfl⟩
  · refine Wasm.Hoare.pwpn_call_pwp hErr hErrDec (by rfl) (hErrPwp 237 g m) ?_
    intro r ⟨hStk, hG, hMod⟩ retVals hTake
    rw [hStk] at hTake; simp [takeResults, Generated.All.spec_295] at hTake; subst hTake
    pwpn_vcg; exact ⟨Modifies.trans hMod0 hMod, by rw [hG, hEnd0], _, rfl⟩

private theorem skipVal_litTail_pwpn (env : ModuleEnv) (n : Nat)
    (hSetErr : env FuncId.set_error = some Generated.All.spec_4)
    (hErr : env FuncId.ndj_err = some Generated.All.spec_295)
    (st0 : ByteState) (l g : Nat → UInt32) (m : ByteMem)
    (hMod0 : Modifies NdjWriteRegion NdjGlobals st0 ⟨l, g, m, []⟩)
    (hEnd0 : g NdjGlobal.endPos = st0.globals NdjGlobal.endPos) :
    PWPn env (n + 1) skipValLitTail ⟨l, g, m, []⟩ (SkipValPost st0) := by
  obtain ⟨errBody, hErrDec, hErrPwp⟩ := ndj_err_pwp env hSetErr
  unfold skipValLitTail skipValLitBranch SkipValPost FuncPost
  simp only [List.cons_append, List.nil_append]
  pwpn_vcg
  · refine Wasm.Hoare.pwpn_call_pwp hErr hErrDec (by rfl) (hErrPwp 235 g m) ?_
    intro r ⟨hStk, hG, hMod⟩ retVals hTake
    rw [hStk] at hTake; simp [takeResults, Generated.All.spec_295] at hTake; subst hTake
    pwpn_vcg; exact ⟨Modifies.trans hMod0 hMod, by rw [hG, hEnd0], _, rfl⟩
  · exact ⟨Modifies.trans hMod0 modifies_pos_ndj, hEnd0, _, rfl⟩
  · exact skipVal_numAndErr_pwpn env n hSetErr hErr st0 l g m hMod0 hEnd0

private theorem skipVal_objValStep_pwpn (env : ModuleEnv) (n : Nat)
    (hSetErr : env FuncId.set_error = some Generated.All.spec_4)
    (hErr : env FuncId.ndj_err = some Generated.All.spec_295)
    (hPeek : env FuncId.ndj_peek = some Generated.All.spec_306)
    {spec314 : FuncSpec}
    (hSelf : env FuncId.ndj_skip_value = some spec314)
    (hnp314 : spec314.numParams = 1) (hnr314 : spec314.numResults = 1)
    (hdec314 : Decode.decodeBody spec314.rawBytes = some ⟨4, verifyNdjSkipValueInstrs⟩)
    (hSkip : SkipWsPWP env)
    (hIH : ∀ depth g m, PWPn env n verifyNdjSkipValueInstrs
      { locals := initLocals [depth], globals := g, mem := m, stack := [] }
      (SkipValPost ⟨initLocals [depth], g, m, []⟩))
    (st0 : ByteState) (Q : CtrlPred)
    (hRet : ∀ s', Modifies NdjWriteRegion NdjGlobals st0 s' →
      s'.globals NdjGlobal.endPos = st0.globals NdjGlobal.endPos →
      (∃ v, s'.stack = [v]) → Q .ret s')
    (hBr0 : ∀ s', Modifies NdjWriteRegion NdjGlobals st0 s' →
      s'.globals NdjGlobal.endPos = st0.globals NdjGlobal.endPos →
      s'.stack = [] → Q (.br 0) s')
    (l3 g3 : Nat → UInt32) (m3 : ByteMem)
    (hM3 : Modifies NdjWriteRegion NdjGlobals st0 ⟨l3, g3, m3, []⟩)
    (hE3 : g3 NdjGlobal.endPos = st0.globals NdjGlobal.endPos) :
    PWPn env (n + 1)
      [ .call FuncId.ndj_skip_value, .i32Eqz,
        .ifElse .empty [.i32Const 0, .ret] [],
        .call FuncId.ndj_peek, .localSet 3,
        .localGet 3, .i32Const 44, .i32Eq,
        .ifElse .empty
          [ .globalGet NdjGlobal.pos, .i32Const 1, .i32Add, .globalSet NdjGlobal.pos, .br 1 ] [],
        .localGet 3, .localGet 4, .i32Eq,
        .ifElse .empty
          [ .globalGet NdjGlobal.pos, .i32Const 1, .i32Add, .globalSet NdjGlobal.pos, .i32Const 1, .ret ] [],
        .i32Const 233, .call FuncId.ndj_err, .ret ]
      ⟨l3, g3, m3, [l3 0 + 1]⟩ Q := by
  obtain ⟨errBody, hErrDec, hErrPwp⟩ := ndj_err_pwp env hSetErr
  refine Wasm.Hoare.pwpn_call hSelf hdec314 (by rw [hnp314]; rfl)
    (hIH (l3 0 + 1) g3 m3) ?_
  intro rV ⟨hModV, hEndV, vV, hStkV⟩ retValsV hTakeV
  rw [hStkV, hnr314] at hTakeV; simp [takeResults] at hTakeV; subst hTakeV
  have hMV' := Modifies.trans hM3 hModV
  have hEV' : rV.globals NdjGlobal.endPos = st0.globals NdjGlobal.endPos := by rw [hEndV]; exact hE3
  pwpn_vcg
  · exact hRet _ hMV' hEV' ⟨0, rfl⟩
  · refine Wasm.Hoare.pwpn_call_pwp hPeek decode_ndj_peek (by rfl)
      (ndj_peek_pwp env hSkip rV.globals rV.mem) ?_
    intro rP ⟨hModP, hEndP, vP, hStkP⟩ retValsP hTakeP
    rw [hStkP] at hTakeP; simp [takeResults, Generated.All.spec_306] at hTakeP; subst hTakeP
    have hMP' := Modifies.trans hMV' hModP
    have hEP' : rP.globals NdjGlobal.endPos = st0.globals NdjGlobal.endPos := by rw [hEndP]; exact hEV'
    pwpn_vcg
    · exact hBr0 _ (Modifies.trans hMP' modifies_pos_ndj) hEP' rfl
    · exact hRet _ (Modifies.trans hMP' modifies_pos_ndj) hEP' ⟨1, rfl⟩
    · refine Wasm.Hoare.pwpn_call_pwp hErr hErrDec (by rfl) (hErrPwp 233 rP.globals rP.mem) ?_
      intro rE ⟨hStkE, hGE, hModE⟩ retValsE hTakeE
      rw [hStkE] at hTakeE; simp [takeResults, Generated.All.spec_295] at hTakeE; subst hTakeE
      pwpn_vcg; exact hRet _ (Modifies.trans hMP' hModE) (by rw [hGE]; exact hEP') ⟨0, rfl⟩

private theorem skipVal_objLoopBody_pwpn (env : ModuleEnv) (n : Nat)
    (hSetErr : env FuncId.set_error = some Generated.All.spec_4)
    (hErr : env FuncId.ndj_err = some Generated.All.spec_295)
    (hPeek : env FuncId.ndj_peek = some Generated.All.spec_306)
    (hExp : env FuncId.ndj_expect = some Generated.All.spec_307)
    {spec314 : FuncSpec}
    (hSelf : env FuncId.ndj_skip_value = some spec314)
    (hnp314 : spec314.numParams = 1) (hnr314 : spec314.numResults = 1)
    (hdec314 : Decode.decodeBody spec314.rawBytes = some ⟨4, verifyNdjSkipValueInstrs⟩)
    (hSkip : SkipWsPWP env)
    (hIH : ∀ depth g m, PWPn env n verifyNdjSkipValueInstrs
      { locals := initLocals [depth], globals := g, mem := m, stack := [] }
      (SkipValPost ⟨initLocals [depth], g, m, []⟩))
    (st0 : ByteState) (Q : CtrlPred)
    (hRet : ∀ s', Modifies NdjWriteRegion NdjGlobals st0 s' →
      s'.globals NdjGlobal.endPos = st0.globals NdjGlobal.endPos →
      (∃ v, s'.stack = [v]) → Q .ret s')
    (hBr0 : ∀ s', Modifies NdjWriteRegion NdjGlobals st0 s' →
      s'.globals NdjGlobal.endPos = st0.globals NdjGlobal.endPos →
      s'.stack = [] → Q (.br 0) s')
    (l2 g2 : Nat → UInt32) (m2 : ByteMem)
    (hModL : Modifies NdjWriteRegion NdjGlobals st0 ⟨l2, g2, m2, []⟩)
    (hEndL : g2 NdjGlobal.endPos = st0.globals NdjGlobal.endPos) :
    PWPn env (n + 1)
      [ .localGet 4, .i32Const 125, .i32Eq,
        .ifElse .empty
          [ .localGet 0, .i32Const 1, .i32Add, .call FuncId.ndj_skip_value, .i32Eqz,
            .ifElse .empty [.i32Const 0, .ret] [],
            .i32Const 58, .call FuncId.ndj_expect, .i32Eqz,
            .ifElse .empty [.i32Const 0, .ret] [] ]
          [],
        .localGet 0, .i32Const 1, .i32Add, .call FuncId.ndj_skip_value, .i32Eqz,
        .ifElse .empty [.i32Const 0, .ret] [],
        .call FuncId.ndj_peek, .localSet 3,
        .localGet 3, .i32Const 44, .i32Eq,
        .ifElse .empty
          [ .globalGet NdjGlobal.pos, .i32Const 1, .i32Add, .globalSet NdjGlobal.pos, .br 1 ] [],
        .localGet 3, .localGet 4, .i32Eq,
        .ifElse .empty
          [ .globalGet NdjGlobal.pos, .i32Const 1, .i32Add, .globalSet NdjGlobal.pos, .i32Const 1, .ret ] [],
        .i32Const 233, .call FuncId.ndj_err, .ret ]
      ⟨l2, g2, m2, []⟩ Q := by
  pwpn_vcg
  · refine Wasm.Hoare.pwpn_call hSelf hdec314 (by rw [hnp314]; rfl)
      (hIH (l2 0 + 1) g2 m2) ?_
    intro rK ⟨hModK, hEndK, vK, hStkK⟩ retValsK hTakeK
    rw [hStkK, hnr314] at hTakeK; simp [takeResults] at hTakeK; subst hTakeK
    have hMK' := Modifies.trans hModL hModK
    have hEK' : rK.globals NdjGlobal.endPos = st0.globals NdjGlobal.endPos := by rw [hEndK]; exact hEndL
    pwpn_vcg
    · exact hRet _ hMK' hEK' ⟨0, rfl⟩
    · refine Wasm.Hoare.pwpn_call_pwp hExp decode_ndj_expect (by rfl)
        (ndj_expect_pwp env hSetErr hErr hSkip 58 rK.globals rK.mem) ?_
      intro rC ⟨hModC, hEndC, vC, hStkC⟩ retValsC hTakeC
      rw [hStkC] at hTakeC; simp [takeResults, Generated.All.spec_307] at hTakeC; subst hTakeC
      have hMC' := Modifies.trans hMK' hModC
      have hEC' : rC.globals NdjGlobal.endPos = st0.globals NdjGlobal.endPos := by rw [hEndC]; exact hEK'
      pwpn_vcg
      · exact hRet _ hMC' hEC' ⟨0, rfl⟩
      · exact skipVal_objValStep_pwpn env n hSetErr hErr hPeek hSelf hnp314 hnr314 hdec314 hSkip hIH
          st0 Q hRet hBr0 l2 rC.globals rC.mem hMC' hEC'
  · exact skipVal_objValStep_pwpn env n hSetErr hErr hPeek hSelf hnp314 hnr314 hdec314 hSkip hIH
      st0 Q hRet hBr0 l2 g2 m2 hModL hEndL

private theorem skipVal_objTail_pwpn (env : ModuleEnv) (n : Nat)
    (hSetErr : env FuncId.set_error = some Generated.All.spec_4)
    (hErr : env FuncId.ndj_err = some Generated.All.spec_295)
    (hPeek : env FuncId.ndj_peek = some Generated.All.spec_306)
    (hExp : env FuncId.ndj_expect = some Generated.All.spec_307)
    {spec314 : FuncSpec}
    (hSelf : env FuncId.ndj_skip_value = some spec314)
    (hnp314 : spec314.numParams = 1) (hnr314 : spec314.numResults = 1)
    (hdec314 : Decode.decodeBody spec314.rawBytes = some ⟨4, verifyNdjSkipValueInstrs⟩)
    (hSkip : SkipWsPWP env)
    (hIH : ∀ depth g m, PWPn env n verifyNdjSkipValueInstrs
      { locals := initLocals [depth], globals := g, mem := m, stack := [] }
      (SkipValPost ⟨initLocals [depth], g, m, []⟩))
    (st0 : ByteState) (l g : Nat → UInt32) (m : ByteMem)
    (hMod0 : Modifies NdjWriteRegion NdjGlobals st0 ⟨l, g, m, []⟩)
    (hEnd0 : g NdjGlobal.endPos = st0.globals NdjGlobal.endPos) :
    PWPn env (n + 1) skipValObjTail ⟨l, g, m, []⟩ (SkipValPost st0) := by
  unfold skipValObjTail skipValObjArrBranch SkipValPost FuncPost
  simp only [List.cons_append, List.nil_append]
  pwpn_vcg
  · have hMod1 : Modifies NdjWriteRegion NdjGlobals st0 ⟨setAt l 4 (l 3 + 2), setAt g NdjGlobal.pos (l 1 + 1), m, []⟩ :=
      Modifies.trans hMod0 modifies_pos_ndj
    refine Wasm.Hoare.pwpn_call_pwp hPeek decode_ndj_peek (by rfl)
      (ndj_peek_pwp env hSkip (setAt g NdjGlobal.pos (l 1 + 1)) m) ?_
    intro r1 ⟨hModP1, hEndP1, v1, hStk1⟩ retVals1 hTake1
    rw [hStk1] at hTake1; simp [takeResults, Generated.All.spec_306] at hTake1; subst hTake1
    have hModP1' := Modifies.trans hMod1 hModP1
    have hEndP1' : r1.globals NdjGlobal.endPos = st0.globals NdjGlobal.endPos := by rw [hEndP1]; exact hEnd0
    pwpn_vcg
    · exact ⟨Modifies.trans hModP1' modifies_pos_ndj, hEndP1', _, rfl⟩
    · pwpn_loop (fun s => Modifies NdjWriteRegion NdjGlobals st0 s ∧
          s.globals NdjGlobal.endPos = st0.globals NdjGlobal.endPos ∧ s.stack = [])
      · exact ⟨hModP1', hEndP1', rfl⟩
      · rintro ⟨l2, g2, m2, stk2⟩ ⟨hModL, hEndL, rfl⟩
        exact skipVal_objLoopBody_pwpn env n hSetErr hErr hPeek hExp hSelf hnp314 hnr314 hdec314 hSkip hIH
          st0 _ (fun s' hM hE hS => ⟨hM, hE, hS⟩) (fun s' hM hE hS => ⟨hM, hE, hS⟩)
          l2 g2 m2 hModL hEndL
  · exact skipVal_litTail_pwpn env n hSetErr hErr st0 l g m hMod0 hEnd0

private theorem skipVal_strTail_pwpn (env : ModuleEnv) (n : Nat)
    (hSetErr : env FuncId.set_error = some Generated.All.spec_4)
    (hErr : env FuncId.ndj_err = some Generated.All.spec_295)
    (hPeek : env FuncId.ndj_peek = some Generated.All.spec_306)
    (hExp : env FuncId.ndj_expect = some Generated.All.spec_307)
    {spec314 : FuncSpec}
    (hSelf : env FuncId.ndj_skip_value = some spec314)
    (hnp314 : spec314.numParams = 1) (hnr314 : spec314.numResults = 1)
    (hdec314 : Decode.decodeBody spec314.rawBytes = some ⟨4, verifyNdjSkipValueInstrs⟩)
    (hSkip : SkipWsPWP env)
    (hIH : ∀ depth g m, PWPn env n verifyNdjSkipValueInstrs
      { locals := initLocals [depth], globals := g, mem := m, stack := [] }
      (SkipValPost ⟨initLocals [depth], g, m, []⟩))
    (st0 : ByteState) (l g : Nat → UInt32) (m : ByteMem)
    (hMod0 : Modifies NdjWriteRegion NdjGlobals st0 ⟨l, g, m, []⟩)
    (hEnd0 : g NdjGlobal.endPos = st0.globals NdjGlobal.endPos) :
    PWPn env (n + 1) skipValStrTail ⟨l, g, m, []⟩ (SkipValPost st0) := by
  obtain ⟨errBody, hErrDec, hErrPwp⟩ := ndj_err_pwp env hSetErr
  unfold skipValStrTail skipValStrBranch SkipValPost FuncPost
  simp only [List.cons_append, List.nil_append]
  pwpn_vcg
  · pwpn_loop (fun s => s.mem = m ∧ s.globals = g ∧ s.stack = [])
    · exact ⟨rfl, rfl, rfl⟩
    · rintro ⟨l1, g1, m1, stk1⟩ ⟨hm1, hg1, hstk1⟩
      subst hm1; subst hg1; subst hstk1
      pwpn_vcg
      · refine Wasm.Hoare.pwpn_call_pwp hErr hErrDec (by rfl) (hErrPwp 232 g1 m1) ?_
        intro r ⟨hStk, hG, hMod⟩ retVals hTake
        rw [hStk] at hTake; simp [takeResults, Generated.All.spec_295] at hTake; subst hTake
        pwpn_vcg; exact ⟨Modifies.trans hMod0 hMod, by rw [hG]; exact hEnd0, _, rfl⟩
      · exact ⟨Modifies.trans hMod0 modifies_pos_ndj, hEnd0, _, rfl⟩
      · refine Wasm.Hoare.pwpn_call_pwp hErr hErrDec (by rfl) (hErrPwp 232 g1 m1) ?_
        intro r ⟨hStk, hG, hMod⟩ retVals hTake
        rw [hStk] at hTake; simp [takeResults, Generated.All.spec_295] at hTake; subst hTake
        pwpn_vcg; exact ⟨Modifies.trans hMod0 hMod, by rw [hG]; exact hEnd0, _, rfl⟩
      · refine Wasm.Hoare.pwpn_call_pwp hErr hErrDec (by rfl) (hErrPwp 232 g1 m1) ?_
        intro r ⟨hStk, hG, hMod⟩ retVals hTake
        rw [hStk] at hTake; simp [takeResults, Generated.All.spec_295] at hTake; subst hTake
        pwpn_vcg; exact ⟨Modifies.trans hMod0 hMod, by rw [hG]; exact hEnd0, _, rfl⟩
  · exact skipVal_objTail_pwpn env n hSetErr hErr hPeek hExp hSelf hnp314 hnr314 hdec314 hSkip hIH st0 l g m hMod0 hEnd0

/-- **Real-Bytecode `PWPn` for Scalar `$ndj_skip_value` (`GeneratedVerify.spec_314`, 535 B)**:
    Proved by induction on fuel `n` with ZERO open recursion hypotheses! -/
theorem verify_ndj_skip_value_pwpn (env : ModuleEnv)
    (hSetErr : env FuncId.set_error = some Generated.All.spec_4)
    (hErr : env FuncId.ndj_err = some Generated.All.spec_295)
    (hPeek : env FuncId.ndj_peek = some Generated.All.spec_306)
    (hExp : env FuncId.ndj_expect = some Generated.All.spec_307)
    (hSelf : env FuncId.ndj_skip_value = some GeneratedVerify.spec_314)
    (hSkip : SkipWsPWP env) :
    ∀ (n : Nat) (depth : UInt32) (g0 : Nat → UInt32) (m0 : ByteMem),
      PWPn env n verifyNdjSkipValueInstrs
        { locals := initLocals [depth], globals := g0, mem := m0, stack := [] }
        (SkipValPost ⟨initLocals [depth], g0, m0, []⟩)
  | 0, _, _, _ => fun fuel hle _ _ hev => by
      have hf : fuel = 0 := Nat.eq_zero_of_le_zero hle
      subst hf; cases hev
  | n + 1, depth, g0, m0 => by
    obtain ⟨errBody, hErrDec, hErrPwp⟩ := ndj_err_pwp env hSetErr
    have hIH := verify_ndj_skip_value_pwpn env hSetErr hErr hPeek hExp hSelf hSkip n
    unfold verifyNdjSkipValueInstrs SkipValPost FuncPost
    simp only [List.cons_append, List.nil_append]
    pwpn_vcg
    · refine Wasm.Hoare.pwpn_call_pwp hErr hErrDec (by rfl) (hErrPwp 230 g0 m0) ?_
      intro r ⟨hStk, hG, hMod⟩ retVals hTake
      rw [hStk] at hTake; simp [takeResults, Generated.All.spec_295] at hTake; subst hTake
      pwpn_vcg; exact ⟨hMod, by rw [hG], _, rfl⟩
    · refine Wasm.Hoare.pwpn_call_pwp hErr hErrDec (by rfl) (hErrPwp 231 g0 m0) ?_
      intro r ⟨hStk, hG, hMod⟩ retVals hTake
      rw [hStk] at hTake; simp [takeResults, Generated.All.spec_295] at hTake; subst hTake
      pwpn_vcg; exact ⟨hMod, by rw [hG], _, rfl⟩
    · obtain ⟨swSpec, swBody, hSwEnv, hSwP, hSwR, hSwDec, hSwPwp⟩ := hSkip ⟨initLocals [depth], g0, m0, []⟩
      refine Wasm.Hoare.pwpn_call_pwp hSwEnv hSwDec (by rw [hSwP]; rfl) hSwPwp ?_
      intro r ⟨hStkSw, _, hModSw, hEndSw⟩ retVals hTake
      rw [hStkSw, hSwR] at hTake; simp [takeResults] at hTake; subst hTake
      pwpn_vcg
      · refine Wasm.Hoare.pwpn_call_pwp hErr hErrDec (by rfl) (hErrPwp 231 r.globals r.mem) ?_
        intro r2 ⟨hStk2, hG2, hMod2⟩ retVals2 hTake2
        rw [hStk2] at hTake2; simp [takeResults, Generated.All.spec_295] at hTake2; subst hTake2
        pwpn_vcg; exact ⟨Modifies.trans hModSw hMod2, by rw [hG2, hEndSw], _, rfl⟩
      · exact skipVal_strTail_pwpn env n hSetErr hErr hPeek hExp hSelf rfl rfl decode_verify_ndj_skip_value hSkip hIH
          ⟨initLocals [depth], g0, m0, []⟩ _ r.globals r.mem hModSw hEndSw
    · exact skipVal_strTail_pwpn env n hSetErr hErr hPeek hExp hSelf rfl rfl decode_verify_ndj_skip_value hSkip hIH
        ⟨initLocals [depth], g0, m0, []⟩ _ g0 m0 (Modifies.refl _ _ _) rfl

/-- **Unbounded Real-Bytecode `PWP` for Scalar `$ndj_skip_value` (`GeneratedVerify.spec_314`)**. -/
theorem verify_ndj_skip_value_pwp (env : ModuleEnv)
    (hSetErr : env FuncId.set_error = some Generated.All.spec_4)
    (hErr : env FuncId.ndj_err = some Generated.All.spec_295)
    (hPeek : env FuncId.ndj_peek = some Generated.All.spec_306)
    (hExp : env FuncId.ndj_expect = some Generated.All.spec_307)
    (hSelf : env FuncId.ndj_skip_value = some GeneratedVerify.spec_314)
    (hSkip : SkipWsPWP env) (depth : UInt32) (g0 : Nat → UInt32) (m0 : ByteMem) :
    PWP env verifyNdjSkipValueInstrs
      { locals := initLocals [depth], globals := g0, mem := m0, stack := [] }
      (SkipValPost ⟨initLocals [depth], g0, m0, []⟩) :=
  fun fuel => verify_ndj_skip_value_pwpn env hSetErr hErr hPeek hExp hSelf hSkip fuel depth g0 m0 fuel (Nat.le_refl _)

end Proofs.NdjsonEntry
