import Proofs.NdjsonEntry.VerifySkipWs
import Proofs.NdjsonEntry.ScalarLexer
import Proofs.NdjsonEntry.LineToAddDecl

/-!
  `Proofs.NdjsonEntry.VerifyProcessLine` — Wave 27 Track B3: Real-Bytecode `PWP`
  Soundness & `Spec.ValidEnv` Extension for Scalar `$ndj_process_line`
  (`GeneratedVerify.spec_342`, 144 B) on `GeneratedVerify.verifyKernelEnv`.

  Unlike `allKernelEnv` (where `$ndj_process_line` uses `memory.size`),
  `VERIFY_PROFILE=1` (`GeneratedVerify.verifyKernelEnv`) replaces `memory.size`
  with the fixed 2 GiB constant (`0x80000000`), making `spec_342` 100% decodable
  by `Wasm.Decode.decodeBody`.

  Proves directly on real `GeneratedVerify.spec_342`:
  1. `decode_verify_ndj_process_line`: exact `rfl`-decoded `Wasm.Instr` body.
  2. `set_error_pwp_ndj`: real-bytecode `PWP` for `$set_error` (`spec_4`) showing
     `Modifies NdjWriteRegion NdjGlobals`.
  3. `verify_ndj_process_line_pwp`: generic invariant-preserving `PWP` for real
     `$ndj_process_line` across the multi-line streaming loop.
  4. `verify_ndj_process_line_env_sound`: end-to-end `E5` line-loop soundness
     connecting real `$ndj_process_line` (`spec_342`) + `CoreDeclLineWitness` to
     `Spec.ValidEnv (ext ++ env0)`, `CanariesIntact`, and `ArenaValid`!
-/

namespace Proofs.NdjsonEntry

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated.Vertical GeneratedVerify
open Proofs.VerticalCore Proofs.VerticalF3

-- =============================================================================
-- 1. Exact `rfl`-Decoded Body of Scalar `$ndj_process_line` (`spec_342`, 144 B)
-- =============================================================================

/-- Exact loop body of scalar `$ndj_process_line` (`GeneratedVerify.spec_342`). -/
def verifyNdjProcessLineLoopBody : List Instr :=
  [ .globalGet NdjGlobal.pos, .localSet 3,
    .localGet 3, .localGet 4, .i32GeU, .brIf 1,
    .localGet 3, .i32Load8U 0 0, .i32Const 10, .i32Eq,
    .ifElse .empty
      [ .localGet 3, .i32Const 1, .i32Add, .localSet 3,
        .localGet 3, .globalSet NdjGlobal.pos,
        .localGet 3, .localGet 4, .i32GeU, .brIf 2 ]
      [],
    .localGet 3, .i32Load8U 0 0, .i32Const 32, .i32LeU,
    .ifElse .empty
      [ .call FuncId.ndj_skip_ws,
        .globalGet NdjGlobal.pos, .localGet 4, .i32GeU, .brIf 2 ]
      [],
    .globalGet NdjGlobal.line, .i32Const 1, .i32Add, .globalSet NdjGlobal.line,
    .call FuncId.ndj_parse_line, .i32Eqz,
    .ifElse .empty [.i32Const 0, .ret] [],
    .br 0 ]

/-- Exact decoded `Wasm.Instr` body of scalar `$ndj_process_line` (`GeneratedVerify.spec_342`). -/
def verifyNdjProcessLineInstrs : List Instr :=
  [ .i32Const 2147483648, .localSet 2,
    .localGet 0, .localGet 2, .i32GtU,
    .localGet 1, .localGet 2, .localGet 0, .i32Sub, .i32GtU, .i32Or,
    .ifElse .empty
      [ .i32Const 12, .i32Const 200, .localGet 1,
        .call FuncId.set_error, .i32Const 0, .ret ]
      [],
    .localGet 0, .localGet 1, .i32Add, .localSet 4,
    .localGet 0, .globalSet NdjGlobal.pos,
    .localGet 4, .globalSet NdjGlobal.endPos,
    .block .empty [.loop .empty verifyNdjProcessLineLoopBody],
    .i32Const 1 ]

set_option maxRecDepth 2048 in
theorem decode_verify_ndj_process_line :
    Decode.decodeBody GeneratedVerify.spec_342.rawBytes =
      some ⟨3, verifyNdjProcessLineInstrs⟩ := rfl

-- =============================================================================
-- 2. Real-Bytecode `PWP` for `$set_error` (`spec_4`) & Global-Update Helpers
-- =============================================================================

private def setErrorInstrs : List Instr :=
  [ .i32Const 0, .i32Load 2 0, .i32Eqz,
    .localGet 0, .i32Eqz, .i32Or,
    .ifElse .empty
      [ .i32Const 0, .localGet 0, .i32Store 2 0,
        .i32Const 4, .localGet 1, .i32Store 2 0,
        .i32Const 8, .localGet 2, .i32Store 2 0 ]
      [] ]

private theorem decode_set_error_verify :
    Decode.decodeBody GeneratedVerify.spec_4.rawBytes = some ⟨0, setErrorInstrs⟩ := rfl

/-- Real-bytecode `PWP` for `$set_error` (`GeneratedVerify.spec_4`): modifies only
    `ErrorRegion ⊆ NdjWriteRegion` and leaves all globals unchanged. -/
theorem set_error_pwp_ndj (env : ModuleEnv) (code a b : UInt32) (g0 : Nat → UInt32) (m0 : ByteMem) :
    PWP env setErrorInstrs { locals := initLocals [code, a, b], globals := g0, mem := m0, stack := [] }
      (FuncPost (fun st' =>
        st'.stack = [] ∧ st'.globals = g0 ∧
        Modifies NdjWriteRegion NdjGlobals ⟨initLocals [code, a, b], g0, m0, []⟩ st')) := by
  unfold setErrorInstrs FuncPost
  pwp_vcg
  · rename_i m1 hst1 _ _ m2 hst2 _ _ m3 hst3 _
    have hM1 : Modifies NdjWriteRegion NdjGlobals ⟨initLocals [code, a, b], g0, m0, []⟩
        ⟨initLocals [code, a, b], g0, m1, []⟩ :=
      Modifies.store32 hst1 (by decide) (fun k hk => Or.inl (by unfold ErrorRegion; simp only [UInt32.toNat_ofNat]; omega))
    have hM2 : Modifies NdjWriteRegion NdjGlobals ⟨initLocals [code, a, b], g0, m1, []⟩
        ⟨initLocals [code, a, b], g0, m2, []⟩ :=
      Modifies.store32 hst2 (by decide) (fun k hk => Or.inl (by unfold ErrorRegion; simp only [UInt32.toNat_ofNat]; omega))
    have hM3 : Modifies NdjWriteRegion NdjGlobals ⟨initLocals [code, a, b], g0, m2, []⟩
        ⟨initLocals [code, a, b], g0, m3, []⟩ :=
      Modifies.store32 hst3 (by decide) (fun k hk => Or.inl (by unfold ErrorRegion; simp only [UInt32.toNat_ofNat]; omega))
    exact Modifies.trans (Modifies.trans hM1 hM2) hM3
  · exact Modifies.refl _ _ _

private theorem modifies_ndj_global {l1 l2 : Nat → UInt32} {g : Nat → UInt32} {m : ByteMem}
    {stk1 stk2 : List UInt32} {idx : Nat} {v : UInt32} (hIdx : NdjGlobals idx) :
    Modifies NdjWriteRegion NdjGlobals ⟨l1, g, m, stk1⟩ ⟨l2, setAt g idx v, m, stk2⟩ := by
  refine ⟨rfl, fun _ _ => rfl, fun i hi => ?_⟩
  have hne : i ≠ idx := fun h => by subst h; exact hi hIdx
  simp [setAt, beq_false_of_ne hne]

-- =============================================================================
-- 3. `ParseLinePWP` Contract & Real-Bytecode `PWP` for `$ndj_process_line`
-- =============================================================================

/-- Partial-correctness contract for `$ndj_parse_line` (`FuncId.ndj_parse_line`) preserving
    an invariant `Inv : ByteMem → (Nat → UInt32) → Prop` (returning `0` or `1`). -/
def ParseLinePWP (env : ModuleEnv) (Inv : ByteMem → (Nat → UInt32) → Prop) : Prop :=
  ∀ (m0 : ByteMem) (g0 : Nat → UInt32), Inv m0 g0 →
    ∃ spec body,
      env FuncId.ndj_parse_line = some spec ∧
      spec.numParams = 0 ∧ spec.numResults = 1 ∧
      Decode.decodeBody spec.rawBytes = some body ∧
      PWP env body.instrs { locals := initLocals [], globals := g0, mem := m0, stack := [] }
        (FuncPost (fun st' =>
          (∃ v : UInt32, st'.stack = [v]) ∧ Inv st'.mem st'.globals))

/-- **Real-Bytecode `PWP` for Scalar `$ndj_process_line` (`GeneratedVerify.spec_342`, 144 B)**:
    For ANY invariant `Inv : ByteMem → (Nat → UInt32) → Prop` closed under
    `Modifies NdjWriteRegion NdjGlobals` and preserved by `$ndj_parse_line`,
    executing real compiled Wasm32 `$ndj_process_line(bufPtr, byteLen)`:
    1. Returns `[0]` or `[1]`,
    2. Preserves `Inv st'.mem st'.globals` across every iteration of the line loop! -/
theorem verify_ndj_process_line_pwp (env : ModuleEnv)
    (Inv : ByteMem → (Nat → UInt32) → Prop)
    (hInvMod : ∀ {st0 st1 : ByteState},
      Modifies NdjWriteRegion NdjGlobals st0 st1 → Inv st0.mem st0.globals → Inv st1.mem st1.globals)
    (hSetErr : env FuncId.set_error = some GeneratedVerify.spec_4)
    (hSkip : SkipWsPWP env)
    (hParseLine : ParseLinePWP env Inv)
    (bufPtr byteLen : UInt32) (g0 : Nat → UInt32) (m0 : ByteMem)
    (hInv0 : Inv m0 g0) :
    PWP env verifyNdjProcessLineInstrs
      { locals := initLocals [bufPtr, byteLen], globals := g0, mem := m0, stack := [] }
      (FuncPost (fun st' =>
        (st'.stack = [0] ∨ st'.stack = [1]) ∧ Inv st'.mem st'.globals)) := by
  unfold verifyNdjProcessLineInstrs FuncPost
  pwp_vcg
  · -- Bounds check failed: calls `$set_error(12, 200, byteLen)` and returns `[0]`
    refine Wasm.Hoare.pwp_call hSetErr decode_set_error_verify (by rfl)
      (set_error_pwp_ndj env 12 200 byteLen g0 m0) ?_
    intro r ⟨hStk, _, hMod⟩ retVals hTake
    rw [hStk] at hTake; simp [takeResults, GeneratedVerify.spec_4] at hTake; subst hTake
    pwp_vcg
    exact ⟨Or.inl rfl, hInvMod hMod hInv0⟩
  · -- Main multi-line streaming loop (`block [loop ...]`, then push `1`)
    have hInvStart : Inv m0 (setAt (setAt g0 NdjGlobal.pos bufPtr) NdjGlobal.endPos (bufPtr + byteLen)) := by
      have hM1 : Modifies NdjWriteRegion NdjGlobals
          ⟨initLocals [bufPtr, byteLen], g0, m0, []⟩
          ⟨initLocals [bufPtr, byteLen], setAt g0 NdjGlobal.pos bufPtr, m0, []⟩ :=
        modifies_ndj_global ⟨by decide, by decide⟩
      have hM2 : Modifies NdjWriteRegion NdjGlobals
          ⟨initLocals [bufPtr, byteLen], setAt g0 NdjGlobal.pos bufPtr, m0, []⟩
          ⟨initLocals [bufPtr, byteLen], setAt (setAt g0 NdjGlobal.pos bufPtr) NdjGlobal.endPos (bufPtr + byteLen), m0, []⟩ :=
        modifies_ndj_global ⟨by decide, by decide⟩
      exact hInvMod (Modifies.trans hM1 hM2) hInv0
    pwp_loop (fun s => Inv s.mem s.globals ∧ s.stack = [])
    · exact ⟨hInvStart, rfl⟩
    · rintro ⟨l, g, m, stk⟩ ⟨hInvL, rfl⟩
      unfold verifyNdjProcessLineLoopBody
      have hInvNl : Inv m (setAt g NdjGlobal.pos (g NdjGlobal.pos + 1)) :=
        hInvMod (modifies_ndj_global (l1 := l) (l2 := l) (stk1 := []) (stk2 := []) ⟨by decide, by decide⟩) hInvL
      have hDoParse : ∀ (l1 g1 : Nat → UInt32) (m1 : ByteMem), Inv m1 g1 →
          PWP env
            [ .call FuncId.ndj_parse_line, .i32Eqz,
              .ifElse .empty [.i32Const 0, .ret] [], .br 0 ]
            ⟨l1, g1, m1, []⟩
            (fun c s' =>
              match c with
              | .normal =>
                PWP env [] s' fun c st1 =>
                  match c with
                  | .normal | .br 0 =>
                    PWP env [.i32Const 1] st1 fun c st =>
                      (c = .normal ∨ c = .ret) ∧ (st.stack = [0] ∨ st.stack = [1]) ∧ Inv st.mem st.globals
                  | .br (_ + 1) => (False ∨ False) ∧ (st1.stack = [0] ∨ st1.stack = [1]) ∧ Inv st1.mem st1.globals
                  | .ret => (st1.stack = [0] ∨ st1.stack = [1]) ∧ Inv st1.mem st1.globals
              | .br 0 => Inv s'.mem s'.globals ∧ s'.stack = []
              | .br (.succ d) =>
                match Control.br d with
                | .normal | .br 0 =>
                  PWP env [.i32Const 1] s' fun c st =>
                    (c = .normal ∨ c = .ret) ∧ (st.stack = [0] ∨ st.stack = [1]) ∧ Inv st.mem st.globals
                | .br (_ + 1) => (False ∨ False) ∧ (s'.stack = [0] ∨ s'.stack = [1]) ∧ Inv s'.mem s'.globals
                | .ret => (s'.stack = [0] ∨ s'.stack = [1]) ∧ Inv s'.mem s'.globals
              | .ret => (s'.stack = [0] ∨ s'.stack = [1]) ∧ Inv s'.mem s'.globals) := by
        intro l1 g1 m1 hInv1
        obtain ⟨plSpec, plBody, hPlEnv, hPlP, hPlR, hPlDec, hPlPwp⟩ := hParseLine m1 g1 hInv1
        refine Wasm.Hoare.pwp_call hPlEnv hPlDec (by rw [hPlP]; rfl) hPlPwp ?_
        intro r ⟨⟨v, hStk⟩, hInvR⟩ retVals hTake
        rw [hStk, hPlR] at hTake; simp [takeResults] at hTake; subst hTake
        pwp_vcg
      have hDoSkip : ∀ (l1 g1 : Nat → UInt32) (m1 : ByteMem), Inv m1 g1 →
          PWP env
            [ .call FuncId.ndj_skip_ws, .globalGet NdjGlobal.pos, .localGet 4, .i32GeU, .brIf 2 ]
            ⟨l1, g1, m1, []⟩
            (fun c s' =>
              match c with
              | .normal | .br 0 =>
                PWP env
                  [ .globalGet NdjGlobal.line, .i32Const 1, .i32Add, .globalSet NdjGlobal.line,
                    .call FuncId.ndj_parse_line, .i32Eqz,
                    .ifElse .empty [.i32Const 0, .ret] [], .br 0 ] s'
                  (fun c s'' =>
                    match c with
                    | .normal =>
                      PWP env [] s'' fun c st1 =>
                        match c with
                        | .normal | .br 0 =>
                          PWP env [.i32Const 1] st1 fun c st =>
                            (c = .normal ∨ c = .ret) ∧ (st.stack = [0] ∨ st.stack = [1]) ∧ Inv st.mem st.globals
                        | .br (_ + 1) => (False ∨ False) ∧ (st1.stack = [0] ∨ st1.stack = [1]) ∧ Inv st1.mem st1.globals
                        | .ret => (st1.stack = [0] ∨ st1.stack = [1]) ∧ Inv st1.mem st1.globals
                    | .br 0 => Inv s''.mem s''.globals ∧ s''.stack = []
                    | .br (.succ d) =>
                      match Control.br d with
                      | .normal | .br 0 =>
                        PWP env [.i32Const 1] s'' fun c st =>
                          (c = .normal ∨ c = .ret) ∧ (st.stack = [0] ∨ st.stack = [1]) ∧ Inv st.mem st.globals
                      | .br (_ + 1) => (False ∨ False) ∧ (s''.stack = [0] ∨ s''.stack = [1]) ∧ Inv s''.mem s''.globals
                      | .ret => (s''.stack = [0] ∨ s''.stack = [1]) ∧ Inv s''.mem s''.globals
                    | .ret => (s''.stack = [0] ∨ s''.stack = [1]) ∧ Inv s''.mem s''.globals)
              | .br (.succ d) =>
                match Control.br d with
                | .normal =>
                  PWP env [] s' fun c st1 =>
                    match c with
                    | .normal | .br 0 =>
                      PWP env [.i32Const 1] st1 fun c st =>
                        (c = .normal ∨ c = .ret) ∧ (st.stack = [0] ∨ st.stack = [1]) ∧ Inv st.mem st.globals
                    | .br (_ + 1) => (False ∨ False) ∧ (st1.stack = [0] ∨ st1.stack = [1]) ∧ Inv st1.mem st1.globals
                    | .ret => (st1.stack = [0] ∨ st1.stack = [1]) ∧ Inv st1.mem st1.globals
                | .br 0 => Inv s'.mem s'.globals ∧ s'.stack = []
                | .br (.succ d') =>
                  match Control.br d' with
                  | .normal | .br 0 =>
                    PWP env [.i32Const 1] s' fun c st =>
                      (c = .normal ∨ c = .ret) ∧ (st.stack = [0] ∨ st.stack = [1]) ∧ Inv st.mem st.globals
                  | .br (_ + 1) => (False ∨ False) ∧ (s'.stack = [0] ∨ s'.stack = [1]) ∧ Inv s'.mem s'.globals
                  | .ret => (s'.stack = [0] ∨ s'.stack = [1]) ∧ Inv s'.mem s'.globals
                | .ret => (s'.stack = [0] ∨ s'.stack = [1]) ∧ Inv s'.mem s'.globals
              | .ret => (s'.stack = [0] ∨ s'.stack = [1]) ∧ Inv s'.mem s'.globals) := by
        intro l1 g1 m1 hInv1
        obtain ⟨swSpec, swBody, hSwEnv, hSwP, hSwR, hSwDec, hSwPwp⟩ := hSkip ⟨initLocals [], g1, m1, []⟩
        refine Wasm.Hoare.pwp_call hSwEnv hSwDec (by rw [hSwP]; rfl) hSwPwp ?_
        intro r ⟨hStkSw, _, hModSw, _⟩ retVals hTake
        rw [hStkSw, hSwR] at hTake; simp [takeResults] at hTake; subst hTake
        have hInvSw : Inv r.mem r.globals := hInvMod hModSw hInv1
        pwp_vcg
        · pwp_vcg
        · exact hDoParse l1 _ r.mem
            (hInvMod (modifies_ndj_global (l1 := l1) (l2 := l1) (stk1 := []) (stk2 := []) ⟨by decide, by decide⟩) hInvSw)
      pwp_vcg
      · pwp_vcg
      · pwp_vcg
      · exact hDoSkip _ _ m hInvNl
      · exact hDoParse _ _ m (hInvMod (modifies_ndj_global (l1 := l) (l2 := l) (stk1 := []) (stk2 := []) ⟨by decide, by decide⟩) hInvNl)
      · exact hDoSkip _ g m hInvL
      · exact hDoParse _ _ m (hInvMod (modifies_ndj_global (l1 := l) (l2 := l) (stk1 := []) (stk2 := []) ⟨by decide, by decide⟩) hInvL)

-- =============================================================================
-- 4. End-to-End `Spec.ValidEnv` Extension for Real `$ndj_process_line` (`spec_342`)
-- =============================================================================

/-- State invariant for multi-line NDJSON stream verification: there exists a valid
    declaration extension `ext : List VDecl` of `env0` such that `NdjKernelInv m g (ext ++ env0)`
    holds (i.e. `Spec.ValidEnv (ext ++ env0)`, `CanariesIntact`, and `ArenaValid`). -/
def ValidEnvExtInv (env0 : VEnv) (m : ByteMem) (g : Nat → UInt32) : Prop :=
  ∃ ext : List VDecl, NdjKernelInv m g (ext ++ env0)

theorem validEnvExtInv_of_modifies_ndj {env0 : VEnv} {st0 st1 : ByteState}
    (hMod : Modifies NdjWriteRegion NdjGlobals st0 st1)
    (hInv : ValidEnvExtInv env0 st0.mem st0.globals) :
    ValidEnvExtInv env0 st1.mem st1.globals := by
  obtain ⟨ext, hK⟩ := hInv
  exact ⟨ext, ndjKernelInv_of_modifies_ndj hMod hK⟩

/-- A single `$ndj_parse_line` step is sound if it either:
    - modifies only `NdjWriteRegion`/`NdjGlobals` (non-decl line: name/level/expr/comment/error), OR
    - witnesses a Core DTT declaration via `CoreDeclLineWitness` (calling real `$chk_add_decl`). -/
def ParseLineCoreStepSound (envM : ModuleEnv) : Prop :=
  ∀ (env : VEnv) (m0 : ByteMem) (g0 : Nat → UInt32),
    NdjKernelInv m0 g0 env →
    ∃ spec body,
      envM FuncId.ndj_parse_line = some spec ∧
      spec.numParams = 0 ∧ spec.numResults = 1 ∧
      Decode.decodeBody spec.rawBytes = some body ∧
      PWP envM body.instrs { locals := initLocals [], globals := g0, mem := m0, stack := [] }
        (FuncPost (fun st' =>
          (∃ v : UInt32, st'.stack = [v]) ∧
          (Modifies NdjWriteRegion NdjGlobals ⟨initLocals [], g0, m0, []⟩ st' ∨
           ∃ d : VDecl, CoreDeclLineWitness envM env m0 g0 st'.mem st'.globals d)))

/-- **Real-Bytecode `E5` Line-Loop Soundness on `GeneratedVerify.spec_342`**:
    Executing real compiled Wasm32 `$ndj_process_line(bufPtr, byteLen)` (`spec_342`, 144 B)
    from `NdjKernelInv m0 g0 env0` guarantees:
    1. Return value is `0` or `1`,
    2. There exists a list of accepted declarations `ext : List VDecl` extending `env0` such that
       `Spec.ValidEnv (ext ++ env0)`, `CanariesIntact`, and `ArenaValid m' g' (ext ++ env0) []`! -/
theorem verify_ndj_process_line_env_sound
    {envM : ModuleEnv} (hsub : SubEnv verticalEnvCore envM) (hc : F3MonoContracts envM)
    (hSetErr : envM FuncId.set_error = some GeneratedVerify.spec_4)
    (hSkip : SkipWsPWP envM)
    (hStep : ParseLineCoreStepSound envM)
    (bufPtr byteLen : UInt32) {env0 : VEnv} {g0 : Nat → UInt32} {m0 : ByteMem}
    (hInv0 : NdjKernelInv m0 g0 env0) :
    PWP envM verifyNdjProcessLineInstrs
      { locals := initLocals [bufPtr, byteLen], globals := g0, mem := m0, stack := [] }
      (FuncPost (fun st' =>
        (st'.stack = [0] ∨ st'.stack = [1]) ∧
        ∃ ext : List VDecl,
          Spec.ValidEnv (ext ++ env0) ∧
          CanariesIntact st' ∧
          Nonempty (ArenaValid st'.mem st'.globals (ext ++ env0) []))) := by
  have hPL : ParseLinePWP envM (ValidEnvExtInv env0) := by
    intro m g ⟨ext, hK⟩
    obtain ⟨spec, body, hE, hP, hR, hD, hPwp⟩ := hStep (ext ++ env0) m g hK
    refine ⟨spec, body, hE, hP, hR, hD, pwp_conseq hPwp ?_⟩
    rintro c st' ⟨hc', hv, hCase⟩
    refine ⟨hc', hv, ?_⟩
    rcases hCase with hMod | ⟨d, W⟩
    · exact ⟨ext, ndjKernelInv_of_modifies_ndj hMod hK⟩
    · obtain ⟨_, _, hK'⟩ := coreDeclLineWitness_sound hsub hc hK W
      exact ⟨d :: ext, hK'⟩
  have hBase := verify_ndj_process_line_pwp envM (ValidEnvExtInv env0)
    (fun hM hI => validEnvExtInv_of_modifies_ndj hM hI)
    hSetErr hSkip hPL bufPtr byteLen g0 m0 ⟨[], hInv0⟩
  refine pwp_conseq hBase ?_
  rintro c st' ⟨hc', hres, ext, hK'⟩
  exact ⟨hc', hres, ext, hK'.validEnv, canariesIntact_of_mem_eq rfl hK'.canaries, hK'.arena⟩

end Proofs.NdjsonEntry
