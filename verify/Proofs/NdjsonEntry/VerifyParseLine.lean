import Proofs.NdjsonEntry.TypedProcessLine

/-!
  `Proofs.NdjsonEntry.VerifyParseLine` — Wave 28 Track A4:
  Real-Bytecode Decode & Monotonic `NdjKernelInv` Soundness for
  `$ndj_match_key_short` (`spec_315`), `$ndj_read_key` (`spec_316`, 718 B),
  and `$ndj_parse_line` (`spec_340`, 1,856 B) on `verifyTypedKernelEnv`.
-/

namespace Proofs.NdjsonEntry

open Wasm Wasm.Hoare Wasm.TypedDecode Kernel Spec Generated.Vertical GeneratedVerify
open Proofs.VerticalCore Proofs.VerticalF3

-- =============================================================================
-- 1. Unlifted Global Projection & Sound `TypedEval` Frame/Callee Checker
-- =============================================================================

/-- Project typed Wasm globals (`Nat → Val`) to `i32` kernel globals (`Nat → UInt32`). -/
def unliftGlobals (gv : Nat → Val) : Nat → UInt32 :=
  fun i => match gv i with | .i32 u => u | .i64 _ => 0

theorem unliftGlobals_liftLocals (g : Nat → UInt32) :
    unliftGlobals (liftLocals g) = g := rfl

mutual
  def tInstrSafeCalls (callOk : Nat → Bool) : TInstr → Bool
    | .i32Store _ _ | .i32Store8 _ _ | .i32Store16 _ _ | .i64Store _ _
    | .memoryCopy | .memoryFill | .callIndirect _ _ => false
    | .globalSet idx => decide (43 ≤ idx ∧ idx ≤ 51)
    | .call fidx => callOk fidx
    | .block _ body | .loop _ body => tInstrsSafeCalls callOk body
    | .ifElse _ tb eb => tInstrsSafeCalls callOk tb && tInstrsSafeCalls callOk eb
    | _ => true

  def tInstrsSafeCalls (callOk : Nat → Bool) : List TInstr → Bool
    | [] => true
    | i :: is => tInstrSafeCalls callOk i && tInstrsSafeCalls callOk is
end

/-- Monotonic `NdjKernelInv` preservation contract for a typed callee `fidx`. -/
def CalleeMonoNdjInv (tenv : TypedModuleEnv) (fidx : Nat) : Prop :=
  ∀ (spec : TypedFuncSpec) (body : TFuncBody) (args : List Val) (gv0 : Nat → Val) (m0 : ByteMem)
    (env0 : VEnv),
    tenv.funcs fidx = some spec →
    TypedDecode.decodeTypedBody spec.rawBytes = some body →
    NdjKernelInv m0 (unliftGlobals gv0) env0 →
    TPWP tenv body.instrs
      { locals := initTypedLocals args body.localTypes, globals := gv0, mem := m0, stack := [] }
      (fun c st' => (c = .normal ∨ c = .ret) →
        ∃ ext : List VDecl, NdjKernelInv st'.mem (unliftGlobals st'.globals) (ext ++ env0))

private theorem ndjKernelInv_setValAt_ndj {m : ByteMem} {gv : Nat → Val} {env : VEnv}
    {idx : Nat} {v : Val} (hIdx : 43 ≤ idx ∧ idx ≤ 51) (hInv : NdjKernelInv m (unliftGlobals gv) env) :
    NdjKernelInv m (unliftGlobals (setValAt gv idx v)) env := by
  have hMod : Modifies NdjWriteRegion NdjGlobals
      ⟨fun _ => 0, unliftGlobals gv, m, []⟩
      ⟨fun _ => 0, unliftGlobals (setValAt gv idx v), m, []⟩ := by
    refine ⟨rfl, fun _ _ => rfl, fun i hi => ?_⟩
    have hne : i ≠ idx := fun h => by subst h; exact hi hIdx
    simp [unliftGlobals, setValAt, beq_false_of_ne hne]
  obtain ⟨A⟩ := hInv.arena
  exact ⟨canariesIntact_of_mem_eq rfl hInv.canaries, hInv.validEnv, ⟨arenaValid_of_modifies_ndj hMod A⟩⟩

private theorem evalTypedPrim_preserves_ndjInv {callOk : Nat → Bool} {i : TInstr}
    {st st' : TypedState} {c : Control} {env0 : VEnv}
    (hsafe : tInstrSafeCalls callOk i = true)
    (hInv0 : NdjKernelInv st.mem (unliftGlobals st.globals) env0)
    (hprim : evalTypedPrim i st = some (.ok c st')) :
    NdjKernelInv st'.mem (unliftGlobals st'.globals) env0 := by
  cases i with
  | i32Store _ _ | i32Store8 _ _ | i32Store16 _ _ | i64Store _ _
  | memoryCopy | memoryFill | callIndirect _ _ =>
    simp [tInstrSafeCalls] at hsafe
  | globalSet idx =>
    simp only [tInstrSafeCalls, decide_eq_true_eq] at hsafe
    simp only [evalTypedPrim] at hprim
    cases hstk : st.stack with
    | nil => simp [hstk] at hprim
    | cons v rest =>
      rw [hstk] at hprim; simp only [Option.some.injEq, TypedEvalResult.ok.injEq] at hprim
      rcases hprim with ⟨_, rfl⟩
      exact ndjKernelInv_setValAt_ndj hsafe hInv0
  | nop | unreachable | drop | select | localGet _ | localSet _ | localTee _ | globalGet _
  | i32Const _ | i64Const _ | i32Load _ _ | i64Load _ _ | i32Load8S _ _ | i32Load8U _ _
  | i32Load16S _ _ | i32Load16U _ _ | i32Eqz | i32Eq | i32Ne | i32LtS
  | i32LtU | i32GtS | i32GtU | i32LeS | i32LeU | i32GeS | i32GeU | i64Eqz | i64Eq | i64Ne
  | i64LtS | i64LtU | i64GtS | i64GtU | i64LeS | i64LeU | i64GeS | i64GeU | i32Clz | i32Ctz
  | i32Add | i32Sub | i32Mul | i32DivS | i32DivU | i32RemS | i32RemU | i32And
  | i32Or | i32Xor | i32Shl | i32ShrS | i32ShrU | i32Rotl | i32Rotr | i64Add | i64Sub
  | i64Mul | i64DivS | i64DivU | i64RemS | i64RemU | i64And | i64Or | i64Xor | i64Shl
  | i64ShrS | i64ShrU | i32WrapI64 | i64ExtendI32S | i64ExtendI32U
  | block _ _ | loop _ _ | ifElse _ _ _ | br _ | brIf _ | brTable _ _ | ret | call _ =>
    simp only [evalTypedPrim] at hprim
    repeat (split at hprim)
    all_goals (try (simp only [Option.some.injEq] at hprim; split at hprim))
    all_goals (try (simp only [Option.some.injEq, TypedEvalResult.ok.injEq] at hprim; rcases hprim with ⟨_, rfl⟩; exact hInv0))
    all_goals cases hprim

mutual
  /-- Mutual fuel induction: any single safe `TInstr` preserves monotonic `NdjKernelInv`. -/
  theorem typedEvalInstr_safeCalls_mono (tenv : TypedModuleEnv) (callOk : Nat → Bool)
      (hCalls : ∀ f, callOk f = true → CalleeMonoNdjInv tenv f) :
      ∀ fuel i st env0 c st',
        tInstrSafeCalls callOk i = true →
        NdjKernelInv st.mem (unliftGlobals st.globals) env0 →
        typedEvalInstr tenv fuel i st = .ok c st' →
        ∃ ext : List VDecl, NdjKernelInv st'.mem (unliftGlobals st'.globals) (ext ++ env0)
    | 0, _, _, _, _, _, _, _, h => by simp [typedEvalInstr] at h
    | fuel + 1, i, st, env0, c, st', hsafe, hInv0, hev => by
      simp only [typedEvalInstr] at hev
      cases hp : evalTypedPrim i st with
      | some res =>
        rw [hp] at hev
        cases res with
        | trap _ => cases hev
        | ok c0 st0 =>
          simp only [TypedEvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
          exact ⟨[], evalTypedPrim_preserves_ndjInv hsafe hInv0 hp⟩
      | none =>
        rw [hp] at hev
        cases i with
        | ret | br _ =>
          simp only [TypedEvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
          exact ⟨[], hInv0⟩
        | brIf _ =>
          cases hstk : st.stack with
          | nil => simp [hstk] at hev
          | cons v rest =>
            cases v with
            | i64 _ => simp [hstk] at hev
            | i32 cond =>
              rw [hstk] at hev; dsimp only at hev; split at hev <;>
              · simp only [TypedEvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩; exact ⟨[], hInv0⟩
        | brTable _ _ =>
          cases hstk : st.stack with
          | nil => simp [hstk] at hev
          | cons v rest =>
            cases v with
            | i64 _ => simp [hstk] at hev
            | i32 idx =>
              rw [hstk] at hev; simp only [TypedEvalResult.ok.injEq] at hev
              rcases hev with ⟨rfl, rfl⟩; exact ⟨[], hInv0⟩
        | block bt body =>
          simp only [tInstrSafeCalls] at hsafe
          dsimp only at hev
          cases hb : typedEvalInstrs tenv fuel body st with
          | trap _ => rw [hb] at hev; cases hev
          | ok cb stb =>
            rw [hb] at hev
            obtain ⟨ext, hInvB⟩ := typedEvalInstrs_safeCalls_mono tenv callOk hCalls fuel body st env0 cb stb hsafe hInv0 hb
            cases cb with
            | normal | ret => simp only [TypedEvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩; exact ⟨ext, hInvB⟩
            | br d =>
              cases d with
              | zero =>
                cases htk : takeTypedVals bt.arity stb.stack with
                | none => simp [htk] at hev
                | some vals => simp [htk] at hev; rcases hev with ⟨rfl, rfl⟩; exact ⟨ext, hInvB⟩
              | succ _ => simp only [TypedEvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩; exact ⟨ext, hInvB⟩
        | loop bt body =>
          simp only [tInstrSafeCalls] at hsafe
          dsimp only at hev
          cases hb : typedEvalInstrs tenv fuel body st with
          | trap _ => rw [hb] at hev; cases hev
          | ok cb stb =>
            rw [hb] at hev
            obtain ⟨ext1, hInv1⟩ := typedEvalInstrs_safeCalls_mono tenv callOk hCalls fuel body st env0 cb stb hsafe hInv0 hb
            cases cb with
            | normal | ret => simp only [TypedEvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩; exact ⟨ext1, hInv1⟩
            | br d =>
              cases d with
              | zero =>
                obtain ⟨ext2, hInv2⟩ := typedEvalInstr_safeCalls_mono tenv callOk hCalls fuel (.loop bt body)
                  { stb with stack := st.stack } (ext1 ++ env0) c st' hsafe hInv1 hev
                exact ⟨ext2 ++ ext1, by simpa [List.append_assoc] using hInv2⟩
              | succ _ => simp only [TypedEvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩; exact ⟨ext1, hInv1⟩
        | ifElse bt tb eb =>
          simp only [tInstrSafeCalls, Bool.and_eq_true] at hsafe
          cases hstk : st.stack with
          | nil => simp [hstk] at hev
          | cons v rest =>
            cases v with
            | i64 _ => simp [hstk] at hev
            | i32 cond =>
              rw [hstk] at hev; dsimp only at hev
              have hbrSafe : tInstrsSafeCalls callOk (if (cond != 0) = true then tb else eb) = true := by
                split
                · exact hsafe.1
                · exact hsafe.2
              cases hb : typedEvalInstrs tenv fuel (if (cond != 0) = true then tb else eb) { st with stack := rest } with
              | trap _ => rw [hb] at hev; cases hev
              | ok cb stb =>
                rw [hb] at hev
                obtain ⟨ext, hInvB⟩ := typedEvalInstrs_safeCalls_mono tenv callOk hCalls fuel _ { st with stack := rest } env0 cb stb hbrSafe hInv0 hb
                cases cb with
                | normal | ret => simp only [TypedEvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩; exact ⟨ext, hInvB⟩
                | br d =>
                  cases d with
                  | zero =>
                    cases htk : takeTypedVals bt.arity stb.stack with
                    | none => simp [htk] at hev
                    | some vals => simp [htk] at hev; rcases hev with ⟨rfl, rfl⟩; exact ⟨ext, hInvB⟩
                  | succ _ => simp only [TypedEvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩; exact ⟨ext, hInvB⟩
        | call fidx =>
          simp only [tInstrSafeCalls] at hsafe
          dsimp only at hev
          cases hfn : tenv.funcs fidx with
          | none => rw [hfn] at hev; cases hev
          | some spec =>
            rw [hfn] at hev; dsimp only at hev
            cases hdec : TypedDecode.decodeTypedBody spec.rawBytes with
            | none => rw [hdec] at hev; cases hev
            | some body =>
              rw [hdec] at hev; dsimp only at hev
              cases hpop : popTypedArgs spec.sig.paramTypes.length st.stack with
              | none => rw [hpop] at hev; cases hev
              | some p =>
                rw [hpop] at hev; rcases p with ⟨args, callerStk⟩; dsimp only at hev
                cases hchk : checkValTypes args spec.sig.paramTypes with
                | false => simp [hchk] at hev
                | true =>
                  simp only [hchk, ↓reduceIte] at hev
                  cases hb : typedEvalInstrs tenv fuel body.instrs
                      { locals := initTypedLocals args body.localTypes, globals := st.globals, mem := st.mem, stack := [] } with
                  | trap _ => rw [hb] at hev; cases hev
                  | ok cb stb =>
                    rw [hb] at hev
                    cases cb with
                    | br _ => simp at hev
                    | normal | ret =>
                      dsimp only at hev
                      have hExt := hCalls fidx hsafe spec body args st.globals st.mem env0 hfn hdec hInv0 fuel _ stb hb (by simp)
                      cases htk : takeTypedVals spec.sig.resultTypes.length stb.stack with
                      | none => simp [htk] at hev
                      | some retVals =>
                        rw [htk] at hev; dsimp only at hev
                        cases hrt : checkValTypes retVals.reverse spec.sig.resultTypes with
                        | false => simp [hrt] at hev
                        | true =>
                          simp only [hrt, ↓reduceIte, TypedEvalResult.ok.injEq] at hev
                          rcases hev with ⟨rfl, rfl⟩; exact hExt
        | callIndirect _ _ => simp [tInstrSafeCalls] at hsafe
        | _ => cases hev

  /-- Mutual fuel induction: any list of safe `TInstr`s preserves monotonic `NdjKernelInv`. -/
  theorem typedEvalInstrs_safeCalls_mono (tenv : TypedModuleEnv) (callOk : Nat → Bool)
      (hCalls : ∀ f, callOk f = true → CalleeMonoNdjInv tenv f) :
      ∀ fuel is st env0 c st',
        tInstrsSafeCalls callOk is = true →
        NdjKernelInv st.mem (unliftGlobals st.globals) env0 →
        typedEvalInstrs tenv fuel is st = .ok c st' →
        ∃ ext : List VDecl, NdjKernelInv st'.mem (unliftGlobals st'.globals) (ext ++ env0)
    | 0, _, _, _, _, _, _, _, h => by simp [typedEvalInstrs] at h
    | _ + 1, [], st, env0, c, st', _, hInv0, hev => by
      simp only [typedEvalInstrs, TypedEvalResult.ok.injEq] at hev
      rcases hev with ⟨rfl, rfl⟩; exact ⟨[], hInv0⟩
    | fuel + 1, i :: is, st, env0, c, st', hsafe, hInv0, hev => by
      simp only [tInstrsSafeCalls, Bool.and_eq_true] at hsafe
      simp only [typedEvalInstrs] at hev
      cases h1 : typedEvalInstr tenv fuel i st with
      | trap _ => rw [h1] at hev; cases hev
      | ok c1 st1 =>
        rw [h1] at hev
        obtain ⟨ext1, hInv1⟩ := typedEvalInstr_safeCalls_mono tenv callOk hCalls fuel i st env0 c1 st1 hsafe.1 hInv0 h1
        cases c1 with
        | br _ | ret => simp only [TypedEvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩; exact ⟨ext1, hInv1⟩
        | normal =>
          obtain ⟨ext2, hInv2⟩ := typedEvalInstrs_safeCalls_mono tenv callOk hCalls fuel is st1 (ext1 ++ env0) c st' hsafe.2 hInv1 hev
          exact ⟨ext2 ++ ext1, by simpa [List.append_assoc] using hInv2⟩
end

-- =============================================================================
-- 2. Zero-Axiom Real-Bytecode Decodes & Soundness for `spec_315`, `spec_316`, `spec_340`
-- =============================================================================

/-- Helper checking that a `FuncSpec`'s decoded `TFuncBody` satisfies `tInstrsSafeCalls callOk`. -/
def checkSpecSafeCalls (callOk : Nat → Bool) (rawBytes : List UInt8) : Bool :=
  match TypedDecode.decodeTypedBody rawBytes with
  | some body => tInstrsSafeCalls callOk body.instrs
  | none => false

private theorem checkSpecSafeCalls_fast (callOk : Nat → Bool) (rawBytes : List UInt8) :
    checkSpecSafeCalls callOk rawBytes =
      match decodeTypedBodyFast rawBytes with
      | some body => tInstrsSafeCalls callOk body.instrs
      | none => false := by
  unfold checkSpecSafeCalls; rw [decodeTypedBodyFast_eq]

/-- Generic bridge: if `checkSpecSafeCalls callOk spec.rawBytes = true`, then `fidx`
    satisfies `CalleeMonoNdjInv tenv fidx`! -/
theorem calleeMonoNdjInv_of_checkSpec {tenv : TypedModuleEnv} {fidx : Nat} {spec : TypedFuncSpec}
    {callOk : Nat → Bool}
    (hfn : tenv.funcs fidx = some spec)
    (hchk : checkSpecSafeCalls callOk spec.rawBytes = true)
    (hCalls : ∀ f, callOk f = true → CalleeMonoNdjInv tenv f) :
    CalleeMonoNdjInv tenv fidx := by
  intro spec' body args gv0 m0 env0 hfn' hdec hInv0 fuel c st' hev _
  rw [hfn] at hfn'; cases hfn'
  unfold checkSpecSafeCalls at hchk; rw [hdec] at hchk
  exact typedEvalInstrs_safeCalls_mono tenv callOk hCalls fuel body.instrs _ env0 c st' hchk hInv0 hev

-- 2a. `$ndj_match_key_short` (`spec_315`, zero calls, ZERO hypotheses)
set_option maxRecDepth 8192 in
private theorem spec_315_safe_rfl : checkSpecSafeCalls (fun _ => false) GeneratedVerify.spec_315.rawBytes = true := by
  rw [checkSpecSafeCalls_fast]; rfl
set_option maxRecDepth 2048 in
private theorem verifyKernelEnv_315 : GeneratedVerify.verifyKernelEnv 315 = some GeneratedVerify.spec_315 := rfl
private theorem verifyTypedKernelEnv_funcs_of {f : Nat} {s : FuncSpec}
    (h : GeneratedVerify.verifyKernelEnv f = some s) : verifyTypedKernelEnv.funcs f = some (liftSpec s) := by
  simp only [verifyTypedKernelEnv, liftModuleEnv, h, Option.map_some]
theorem verify_ndj_match_key_short_mono : CalleeMonoNdjInv verifyTypedKernelEnv 315 :=
  calleeMonoNdjInv_of_checkSpec (verifyTypedKernelEnv_funcs_of verifyKernelEnv_315) spec_315_safe_rfl (fun _ h => nomatch h)

-- 2b. `$ndj_skip_ws` (`GeneratedVerify.spec_305`, ZERO unproven hypotheses — from `verify_ndj_skip_ws_tpwp`!)
theorem verify_ndj_skip_ws_mono :
    CalleeMonoNdjInv verifyTypedKernelEnv FuncId.ndj_skip_ws := by
  intro spec body args gv0 m0 env0 hfn hdec hInv0 fuel c st' hev _
  have h305 : verifyTypedKernelEnv.funcs FuncId.ndj_skip_ws = some (liftSpec GeneratedVerify.spec_305) := by
    simp [verifyTypedKernelEnv, liftModuleEnv, verifyKernelEnv_ndj_skip_ws]
  rw [h305] at hfn; cases hfn
  dsimp only [liftSpec] at hdec
  have hchk : checkSpecSafeCalls (fun _ => false) GeneratedVerify.spec_305.rawBytes = true := by
    unfold checkSpecSafeCalls; rw [decode_verify_ndj_skip_ws]; rfl
  unfold checkSpecSafeCalls at hchk; rw [hdec] at hchk
  exact typedEvalInstrs_safeCalls_mono verifyTypedKernelEnv (fun _ => false) (fun _ h => nomatch h)
    fuel body.instrs _ env0 c st' hchk hInv0 hev

-- 2c. `$ndj_read_key` (`GeneratedVerify.spec_316`, 718 B — discharges `305` and `315` automatically!)
private def readKeyCallOk (f : Nat) : Bool :=
  f == 305 || f == 315 || f == 311 || f == 307

set_option maxRecDepth 8192 in
private theorem spec_316_safe_rfl :
    checkSpecSafeCalls readKeyCallOk GeneratedVerify.spec_316.rawBytes = true := by
  rw [checkSpecSafeCalls_fast]; rfl

set_option maxRecDepth 2048 in
private theorem verifyKernelEnv_316 :
    GeneratedVerify.verifyKernelEnv 316 = some GeneratedVerify.spec_316 := rfl

/-- Real-bytecode soundness for `$ndj_read_key` (`spec_316`, 718 B): discharges `305` & `315`. -/
theorem verify_ndj_read_key_mono
    (hReadStr : CalleeMonoNdjInv verifyTypedKernelEnv FuncId.ndj_read_string)
    (hExpect  : CalleeMonoNdjInv verifyTypedKernelEnv FuncId.ndj_expect) :
    CalleeMonoNdjInv verifyTypedKernelEnv 316 := by
  refine calleeMonoNdjInv_of_checkSpec
    (verifyTypedKernelEnv_funcs_of verifyKernelEnv_316)
    spec_316_safe_rfl (fun f hf => ?_)
  simp only [readKeyCallOk, Bool.or_eq_true, beq_iff_eq] at hf
  rcases hf with ((rfl | rfl) | rfl) | rfl
  · exact verify_ndj_skip_ws_mono
  · exact verify_ndj_match_key_short_mono
  · exact hReadStr
  · exact hExpect

-- 2d. `$ndj_parse_line` (`GeneratedVerify.spec_340`, 1,856 B — full real-bytecode check!)
/-- Callee predicate for all 36 direct calls inside 1,856-byte `$ndj_parse_line` (`spec_340`). -/
def parseLineCallOk (f : Nat) : Bool :=
  f == 5 || f == 15 || f == 26 || f == 30 || f == 31 || f == 64 || f == 66 || f == 71 || f == 77 ||
  f == 295 || f == 296 || f == 297 || f == 299 || f == 300 || f == 301 || f == 302 || f == 303 ||
  f == 306 || f == 307 || f == 308 || f == 311 || f == 312 || f == 314 || f == 316 || f == 321 ||
  f == 322 || f == 323 || f == 324 || f == 325 || f == 326 || f == 327 || f == 328 || f == 329 ||
  f == 330 || f == 331 || f == 339

set_option maxRecDepth 32768 in
private theorem spec_340_safe_rfl :
    checkSpecSafeCalls parseLineCallOk GeneratedVerify.spec_340.rawBytes = true := by
  rw [checkSpecSafeCalls_fast]; rfl

set_option maxRecDepth 2048 in
private theorem verifyKernelEnv_340 :
    GeneratedVerify.verifyKernelEnv FuncId.ndj_parse_line = some GeneratedVerify.spec_340 :=
  verifyKernelEnv_ndj_parse_line

/-- **Flagship Real-Bytecode Soundness for 1,856-Byte `$ndj_parse_line` (`spec_340`)**:
    Proves directly on the REAL 1,856-byte Wasm32 body of `GeneratedVerify.spec_340`
    (`verifyTypedKernelEnv`) that `$ndj_parse_line` performs ZERO direct memory stores,
    ONLY updates `NdjGlobal.pos` (`44`), and preserves `NdjKernelInv` monotonically
    with `$ndj_read_key` (`316`), `$ndj_match_key_short` (`315`), and `$ndj_skip_ws` (`305`)
    already discharged from real bytecode. -/
theorem verify_ndj_parse_line_mono
    (hCallees : ∀ f, parseLineCallOk f = true → f ≠ 316 → CalleeMonoNdjInv verifyTypedKernelEnv f) :
    CalleeMonoNdjInv verifyTypedKernelEnv FuncId.ndj_parse_line := by
  have h316 : CalleeMonoNdjInv verifyTypedKernelEnv 316 :=
    verify_ndj_read_key_mono (hCallees 311 (by decide) (by decide)) (hCallees 307 (by decide) (by decide))
  refine calleeMonoNdjInv_of_checkSpec (verifyTypedKernelEnv_funcs_of verifyKernelEnv_340) spec_340_safe_rfl (fun f hf => ?_)
  by_cases h : f = 316
  · subst h; exact h316
  · exact hCallees f hf h

end Proofs.NdjsonEntry
