import Proofs.NdjsonEntry.ScalarLexer

/-!
  `Proofs.NdjsonEntry.ScalarParsers` — Real-Bytecode `PWP` Soundness & Frame
  Preservation for Scalar NDJSON Value Parsers (`wat/05_ndjson.wat`):
  - `$ndj_read_u32`  (func 312, `spec_312`): real-bytecode `PWP` with `pwp_block` + `pwp_loop`
  - `$ndj_read_bool` (func 313, `spec_313`): real-bytecode `PWP` (`0 | 1 | 0xFFFFFFFF`)
  - Combined `CanariesIntact` + `Proofs.VerticalCore.ArenaValid` preservation directly on
    `Generated.All.allKernelEnv` for `$ndj_emit_utf8`, `$ndj_hex4`, `$ndj_read_u32`, `$ndj_read_bool`.
-/

namespace Proofs.NdjsonEntry

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated Generated.All Generated.Vertical Proofs.VerticalCore

-- =============================================================================
-- 1. `$ndj_read_u32` (`spec_312`) — Decimal Digit Loop (`pwp_block` + `pwp_loop`)
-- =============================================================================

def ndjReadU32Instrs : List Instr :=
  [ .globalGet NdjGlobal.pos, .localSet 0,
    .globalGet NdjGlobal.endPos, .localSet 1,
    .localGet 0, .localGet 1, .i32GeU,
    .ifElse .empty [.i32Const 225, .call Generated.Vertical.FuncId.ndj_err, .drop, .i32Const 0xFFFFFFFF, .ret] [],
    .localGet 0, .i32Load8U 0 0, .i32Const 48, .i32Sub, .localSet 2,
    .localGet 2, .i32Const 9, .i32GtU,
    .ifElse .empty
      [ .localGet 0, .i32Load8U 0 0, .i32Const 32, .i32LeU,
        .ifElse .empty
          [ .call Generated.Vertical.FuncId.ndj_skip_ws,
            .globalGet NdjGlobal.pos, .localSet 0,
            .localGet 0, .localGet 1, .i32GeU,
            .ifElse .empty [.i32Const 225, .call Generated.Vertical.FuncId.ndj_err, .drop, .i32Const 0xFFFFFFFF, .ret] [],
            .localGet 0, .i32Load8U 0 0, .i32Const 48, .i32Sub, .localSet 2,
            .localGet 2, .i32Const 9, .i32GtU,
            .ifElse .empty [.i32Const 225, .call Generated.Vertical.FuncId.ndj_err, .drop, .i32Const 0xFFFFFFFF, .ret] [] ]
          [ .i32Const 225, .call Generated.Vertical.FuncId.ndj_err, .drop, .i32Const 0xFFFFFFFF, .ret ] ]
      [],
    .localGet 2, .localSet 3,
    .localGet 0, .i32Const 1, .i32Add, .localSet 0,
    .block .empty
      [ .loop .empty
          [ .localGet 0, .localGet 1, .i32GeU, .brIf 1,
            .localGet 0, .i32Load8U 0 0, .i32Const 48, .i32Sub, .localSet 2,
            .localGet 2, .i32Const 9, .i32GtU, .brIf 1,
            .localGet 3, .i32Const 10, .i32Mul, .localGet 2, .i32Add, .localSet 3,
            .localGet 0, .i32Const 1, .i32Add, .localSet 0,
            .br 0 ] ],
    .localGet 0, .globalSet NdjGlobal.pos,
    .localGet 3 ]

set_option maxRecDepth 2048 in
theorem decode_ndj_read_u32 :
    Decode.decodeBody spec_312.rawBytes = some ⟨4, ndjReadU32Instrs⟩ := rfl

private theorem modifies_pos_global {l1 l2 : Nat → UInt32} {g : Nat → UInt32} {m : ByteMem}
    {stk1 stk2 : List UInt32} {v : UInt32} :
    Modifies NdjWriteRegion NdjGlobals ⟨l1, g, m, stk1⟩ ⟨l2, setAt g NdjGlobal.pos v, m, stk2⟩ := by
  refine ⟨rfl, fun _ _ => rfl, fun i hi => ?_⟩
  have hne : i ≠ NdjGlobal.pos := by
    intro h; subst h; exact hi ⟨by decide, by decide⟩
  simp [setAt, beq_false_of_ne hne]

private theorem ndj_read_u32_loop_tail (env : ModuleEnv) (st0 : ByteState)
    (l : Nat → UInt32) (g : Nat → UInt32) (m : ByteMem)
    (hMod : Modifies NdjWriteRegion NdjGlobals st0 ⟨l, g, m, []⟩)
    (hEnd : g NdjGlobal.endPos = st0.globals NdjGlobal.endPos) :
    PWP env
      [ .loop .empty
          [ .localGet 0, .localGet 1, .i32GeU, .brIf 1,
            .localGet 0, .i32Load8U 0 0, .i32Const 48, .i32Sub, .localSet 2,
            .localGet 2, .i32Const 9, .i32GtU, .brIf 1,
            .localGet 3, .i32Const 10, .i32Mul, .localGet 2, .i32Add, .localSet 3,
            .localGet 0, .i32Const 1, .i32Add, .localSet 0,
            .br 0 ] ]
      ⟨l, g, m, []⟩
      (fun c st1 =>
        match c with
        | .normal | .br 0 =>
          PWP env [.localGet 0, .globalSet NdjGlobal.pos, .localGet 3] st1
            (fun c st =>
              (c = .normal ∨ c = .ret) ∧
              Modifies NdjWriteRegion NdjGlobals st0 st ∧
              st.globals NdjGlobal.endPos = st0.globals NdjGlobal.endPos ∧
              ∃ v : UInt32, st.stack = [v])
        | .br (_ + 1) =>
          (False ∨ False) ∧
          Modifies NdjWriteRegion NdjGlobals st0 st1 ∧
          st1.globals NdjGlobal.endPos = st0.globals NdjGlobal.endPos ∧
          ∃ v : UInt32, st1.stack = [v]
        | .ret =>
          Modifies NdjWriteRegion NdjGlobals st0 st1 ∧
          st1.globals NdjGlobal.endPos = st0.globals NdjGlobal.endPos ∧
          ∃ v : UInt32, st1.stack = [v]) := by
  pwp_loop (fun s => s.mem = m ∧ s.globals = g ∧ s.stack = [])
  · exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨l1, g1, m1, stk1⟩ ⟨rfl, rfl, rfl⟩
    pwp_vcg
    · pwp_vcg
      exact ⟨Modifies.trans hMod modifies_pos_global, hEnd, _, rfl⟩
    · pwp_vcg
      exact ⟨Modifies.trans hMod modifies_pos_global, hEnd, _, rfl⟩

/-- Real-bytecode `PWP` for `$ndj_read_u32` (`spec_312`): modifies only `NdjWriteRegion` /
    `NdjGlobals`, preserves `endPos`, and returns a single `UInt32` (`-1` on error). -/
theorem ndj_read_u32_pwp (env : ModuleEnv)
    (hSetErr : env Generated.Vertical.FuncId.set_error = some spec_4)
    (hErr : env Generated.Vertical.FuncId.ndj_err = some spec_295)
    (hSkip : SkipWsPWP env)
    (g0 : Nat → UInt32) (m0 : ByteMem) :
    PWP env ndjReadU32Instrs { locals := initLocals [], globals := g0, mem := m0, stack := [] }
      (FuncPost (fun st' =>
        Modifies NdjWriteRegion NdjGlobals ⟨initLocals [], g0, m0, []⟩ st' ∧
        st'.globals NdjGlobal.endPos = g0 NdjGlobal.endPos ∧
        ∃ v : UInt32, st'.stack = [v])) := by
  obtain ⟨errBody, hErrDec, hErrPwp⟩ := ndj_err_pwp env hSetErr
  unfold ndjReadU32Instrs FuncPost
  pwp_vcg
  · refine Wasm.Hoare.pwp_call hErr hErrDec (by rfl) (hErrPwp 225 g0 m0) ?_
    intro r ⟨hStk, hG, hMod⟩ retVals hTake
    rw [hStk] at hTake; simp [takeResults, spec_295] at hTake; subst hTake
    pwp_vcg; exact ⟨hMod, by rw [hG], _, rfl⟩
  · obtain ⟨swSpec, swBody, hSwEnv, hSwP, hSwR, hSwDec, hSwPwp⟩ := hSkip ⟨initLocals [], g0, m0, []⟩
    refine Wasm.Hoare.pwp_call hSwEnv hSwDec (by rw [hSwP]; rfl) hSwPwp ?_
    intro r ⟨hStk, _, hModSw, hEndSw⟩ retVals hTake
    rw [hStk, hSwR] at hTake; simp [takeResults] at hTake; subst hTake
    pwp_vcg
    · refine Wasm.Hoare.pwp_call hErr hErrDec (by rfl) (hErrPwp 225 r.globals r.mem) ?_
      intro r2 ⟨hStk2, hG2, hMod2⟩ retVals2 hTake2
      rw [hStk2] at hTake2; simp [takeResults, spec_295] at hTake2; subst hTake2
      pwp_vcg; exact ⟨Modifies.trans hModSw hMod2, by rw [hG2, hEndSw], _, rfl⟩
    · refine Wasm.Hoare.pwp_call hErr hErrDec (by rfl) (hErrPwp 225 r.globals r.mem) ?_
      intro r2 ⟨hStk2, hG2, hMod2⟩ retVals2 hTake2
      rw [hStk2] at hTake2; simp [takeResults, spec_295] at hTake2; subst hTake2
      pwp_vcg; exact ⟨Modifies.trans hModSw hMod2, by rw [hG2, hEndSw], _, rfl⟩
    · exact ndj_read_u32_loop_tail env ⟨initLocals [], g0, m0, []⟩ _ r.globals r.mem hModSw hEndSw
  · refine Wasm.Hoare.pwp_call hErr hErrDec (by rfl) (hErrPwp 225 g0 m0) ?_
    intro r ⟨hStk, hG, hMod⟩ retVals hTake
    rw [hStk] at hTake; simp [takeResults, spec_295] at hTake; subst hTake
    pwp_vcg; exact ⟨hMod, by rw [hG], _, rfl⟩
  · exact ndj_read_u32_loop_tail env ⟨initLocals [], g0, m0, []⟩ _ g0 m0 (Modifies.refl _ _ _) rfl

-- =============================================================================
-- 2. `$ndj_read_bool` (`spec_313`) — Acyclic `"true"` / `"false"` Parser
-- =============================================================================

def ndjReadBoolInstrs : List Instr :=
  [ .call Generated.Vertical.FuncId.ndj_skip_ws,
    .globalGet NdjGlobal.pos, .localSet 0,
    .globalGet NdjGlobal.endPos, .localSet 1,
    .localGet 0, .localGet 1, .i32GeU,
    .ifElse .empty [.i32Const 226, .call Generated.Vertical.FuncId.ndj_err, .drop, .i32Const 0xFFFFFFFF, .ret] [],
    .localGet 0, .i32Load8U 0 0, .i32Const 116, .i32Eq,
    .ifElse .empty
      [ .localGet 0, .i32Const 4, .i32Add, .localGet 1, .i32GtU,
        .ifElse .empty [.i32Const 227, .call Generated.Vertical.FuncId.ndj_err, .drop, .i32Const 0xFFFFFFFF, .ret] [],
        .localGet 0, .i32Load 2 0, .i32Const 0x65757274, .i32Ne,
        .ifElse .empty [.i32Const 227, .call Generated.Vertical.FuncId.ndj_err, .drop, .i32Const 0xFFFFFFFF, .ret] [],
        .localGet 0, .i32Const 4, .i32Add, .globalSet NdjGlobal.pos,
        .i32Const 1, .ret ]
      [],
    .localGet 0, .i32Load8U 0 0, .i32Const 102, .i32Eq,
    .ifElse .empty
      [ .localGet 0, .i32Const 5, .i32Add, .localGet 1, .i32GtU,
        .ifElse .empty [.i32Const 228, .call Generated.Vertical.FuncId.ndj_err, .drop, .i32Const 0xFFFFFFFF, .ret] [],
        .localGet 0, .i32Load 2 0, .i32Const 0x736C6166, .i32Ne,
        .localGet 0, .i32Const 4, .i32Add, .i32Load8U 0 0, .i32Const 101, .i32Ne, .i32Or,
        .ifElse .empty [.i32Const 228, .call Generated.Vertical.FuncId.ndj_err, .drop, .i32Const 0xFFFFFFFF, .ret] [],
        .localGet 0, .i32Const 5, .i32Add, .globalSet NdjGlobal.pos,
        .i32Const 0, .ret ]
      [],
    .i32Const 229, .call Generated.Vertical.FuncId.ndj_err, .drop, .i32Const 0xFFFFFFFF ]

set_option maxRecDepth 2048 in
theorem decode_ndj_read_bool :
    Decode.decodeBody spec_313.rawBytes = some ⟨2, ndjReadBoolInstrs⟩ := rfl

/-- Real-bytecode `PWP` for `$ndj_read_bool` (`spec_313`): modifies only `NdjWriteRegion` /
    `NdjGlobals`, preserves `endPos`, and returns `0` (`false`), `1` (`true`), or `-1` (error). -/
theorem ndj_read_bool_pwp (env : ModuleEnv)
    (hSetErr : env Generated.Vertical.FuncId.set_error = some spec_4)
    (hErr : env Generated.Vertical.FuncId.ndj_err = some spec_295)
    (hSkip : SkipWsPWP env)
    (g0 : Nat → UInt32) (m0 : ByteMem) :
    PWP env ndjReadBoolInstrs { locals := initLocals [], globals := g0, mem := m0, stack := [] }
      (FuncPost (fun st' =>
        Modifies NdjWriteRegion NdjGlobals ⟨initLocals [], g0, m0, []⟩ st' ∧
        st'.globals NdjGlobal.endPos = g0 NdjGlobal.endPos ∧
        ∃ v : UInt32, st'.stack = [v] ∧ (v = 0 ∨ v = 1 ∨ v = 0xFFFFFFFF))) := by
  obtain ⟨errBody, hErrDec, hErrPwp⟩ := ndj_err_pwp env hSetErr
  obtain ⟨swSpec, swBody, hSwEnv, hSwP, hSwR, hSwDec, hSwPwp⟩ := hSkip ⟨initLocals [], g0, m0, []⟩
  unfold ndjReadBoolInstrs FuncPost
  refine Wasm.Hoare.pwp_call hSwEnv hSwDec (by rw [hSwP]; rfl) hSwPwp ?_
  intro r ⟨hStk, _, hModSw, hEndSw⟩ retVals hTake
  rw [hStk, hSwR] at hTake; simp [takeResults] at hTake; subst hTake
  pwp_vcg
  · refine Wasm.Hoare.pwp_call hErr hErrDec (by rfl) (hErrPwp 226 r.globals r.mem) ?_
    intro r2 ⟨hStk2, hG2, hMod2⟩ retVals2 hTake2
    rw [hStk2] at hTake2; simp [takeResults, spec_295] at hTake2; subst hTake2
    pwp_vcg; exact ⟨Modifies.trans hModSw hMod2, by rw [hG2, hEndSw], _, rfl, Or.inr (Or.inr rfl)⟩
  · refine Wasm.Hoare.pwp_call hErr hErrDec (by rfl) (hErrPwp 227 r.globals r.mem) ?_
    intro r2 ⟨hStk2, hG2, hMod2⟩ retVals2 hTake2
    rw [hStk2] at hTake2; simp [takeResults, spec_295] at hTake2; subst hTake2
    pwp_vcg; exact ⟨Modifies.trans hModSw hMod2, by rw [hG2, hEndSw], _, rfl, Or.inr (Or.inr rfl)⟩
  · refine Wasm.Hoare.pwp_call hErr hErrDec (by rfl) (hErrPwp 227 r.globals r.mem) ?_
    intro r2 ⟨hStk2, hG2, hMod2⟩ retVals2 hTake2
    rw [hStk2] at hTake2; simp [takeResults, spec_295] at hTake2; subst hTake2
    pwp_vcg; exact ⟨Modifies.trans hModSw hMod2, by rw [hG2, hEndSw], _, rfl, Or.inr (Or.inr rfl)⟩
  · exact ⟨Modifies.trans hModSw modifies_pos_global, hEndSw, _, rfl, Or.inr (Or.inl rfl)⟩
  · refine Wasm.Hoare.pwp_call hErr hErrDec (by rfl) (hErrPwp 228 r.globals r.mem) ?_
    intro r2 ⟨hStk2, hG2, hMod2⟩ retVals2 hTake2
    rw [hStk2] at hTake2; simp [takeResults, spec_295] at hTake2; subst hTake2
    pwp_vcg; exact ⟨Modifies.trans hModSw hMod2, by rw [hG2, hEndSw], _, rfl, Or.inr (Or.inr rfl)⟩
  · refine Wasm.Hoare.pwp_call hErr hErrDec (by rfl) (hErrPwp 228 r.globals r.mem) ?_
    intro r2 ⟨hStk2, hG2, hMod2⟩ retVals2 hTake2
    rw [hStk2] at hTake2; simp [takeResults, spec_295] at hTake2; subst hTake2
    pwp_vcg; exact ⟨Modifies.trans hModSw hMod2, by rw [hG2, hEndSw], _, rfl, Or.inr (Or.inr rfl)⟩
  · exact ⟨Modifies.trans hModSw modifies_pos_global, hEndSw, _, rfl, Or.inl rfl⟩
  · refine Wasm.Hoare.pwp_call hErr hErrDec (by rfl) (hErrPwp 229 r.globals r.mem) ?_
    intro r2 ⟨hStk2, hG2, hMod2⟩ retVals2 hTake2
    rw [hStk2] at hTake2; simp [takeResults, spec_295] at hTake2; subst hTake2
    pwp_vcg; exact ⟨Modifies.trans hModSw hMod2, by rw [hG2, hEndSw], _, rfl, Or.inr (Or.inr rfl)⟩

-- =============================================================================
-- 3. Combined Frame Preservation on `Generated.All.allKernelEnv`
-- =============================================================================

/-- Every scalar NDJSON lexer/parser primitive proved in `ScalarLexer`/`ScalarParsers`
    (`$ndj_emit_utf8`, `$ndj_hex4`, `$ndj_read_u32`, `$ndj_read_bool`) preserves both
    `CanariesIntact` and `Proofs.VerticalCore.ArenaValid` directly on `Generated.All.allKernelEnv`. -/
theorem ndj_scalar_lexer_preserves_canaries_arena
    (hSkip : SkipWsPWP allKernelEnv) (g0 : Nat → UInt32) (m0 : ByteMem)
    (venv : VEnv) (vlctx : VLctx)
    (hCan : CanariesIntact ⟨initLocals [], g0, m0, []⟩)
    (hArena : Nonempty (ArenaValid m0 g0 venv vlctx)) :
    (∀ dst cp : UInt32, 0x40C00000 ≤ dst.toNat → dst.toNat + 4 ≤ 0x41400000 →
      ∀ fuel res g' m',
        byteExecRaw allKernelEnv fuel spec_310.rawBytes [dst, cp] g0 m0 = some (res, g', m') →
        CanariesIntact ⟨initLocals [], g', m', []⟩ ∧ Nonempty (ArenaValid m' g' venv vlctx)) ∧
    (∀ p : UInt32, ∀ fuel res g' m',
      byteExecRaw allKernelEnv fuel spec_309.rawBytes [p] g0 m0 = some (res, g', m') →
      CanariesIntact ⟨initLocals [], g', m', []⟩ ∧ Nonempty (ArenaValid m' g' venv vlctx)) ∧
    (∀ fuel res g' m',
      byteExecRaw allKernelEnv fuel spec_312.rawBytes [] g0 m0 = some (res, g', m') →
      CanariesIntact ⟨initLocals [], g', m', []⟩ ∧ Nonempty (ArenaValid m' g' venv vlctx)) ∧
    (∀ fuel res g' m',
      byteExecRaw allKernelEnv fuel spec_313.rawBytes [] g0 m0 = some (res, g', m') →
      CanariesIntact ⟨initLocals [], g', m', []⟩ ∧ Nonempty (ArenaValid m' g' venv vlctx)) := by
  obtain ⟨A⟩ := hArena
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro dst cp hLo hHi fuel res g' m' hexec
    obtain ⟨body, hdec, hpwp⟩ := ndj_emit_utf8_pwp allKernelEnv
    obtain ⟨st', _, hg, hm, _, _, hMod⟩ := byteExecRaw_partial_of_pwp hdec (hpwp dst cp g0 m0 hLo hHi) hexec
    have hMod' : Modifies NdjWriteRegion NdjGlobals ⟨initLocals [], g0, m0, []⟩ ⟨initLocals [], g', m', []⟩ :=
      ⟨by rw [← hm]; exact hMod.1, by rw [← hm]; exact hMod.2.1, by rw [← hg]; exact hMod.2.2⟩
    exact ⟨canariesIntact_of_modifies_ndj hMod' hCan, ⟨arenaValid_of_modifies_ndj hMod' A⟩⟩
  · intro p fuel res g' m' hexec
    obtain ⟨st', _, hg, hm, _, _, hMod, _⟩ := byteExecRaw_partial_of_pwp decode_ndj_hex4 (ndj_hex4_pwp allKernelEnv p g0 m0) hexec
    have hMod' : Modifies NdjWriteRegion NdjGlobals ⟨initLocals [], g0, m0, []⟩ ⟨initLocals [], g', m', []⟩ :=
      ⟨by rw [← hm]; exact hMod.1, by rw [← hm]; exact hMod.2.1, by rw [← hg]; exact hMod.2.2⟩
    exact ⟨canariesIntact_of_modifies_ndj hMod' hCan, ⟨arenaValid_of_modifies_ndj hMod' A⟩⟩
  · intro fuel res g' m' hexec
    have hpwp := ndj_read_u32_pwp allKernelEnv allKernelEnv_set_error allKernelEnv_ndj_err_spec hSkip g0 m0
    obtain ⟨st', _, hg, hm, hMod, _, _⟩ := byteExecRaw_partial_of_pwp decode_ndj_read_u32 hpwp hexec
    have hMod' : Modifies NdjWriteRegion NdjGlobals ⟨initLocals [], g0, m0, []⟩ ⟨initLocals [], g', m', []⟩ :=
      ⟨by rw [← hm]; exact hMod.1, by rw [← hm]; exact hMod.2.1, by rw [← hg]; exact hMod.2.2⟩
    exact ⟨canariesIntact_of_modifies_ndj hMod' hCan, ⟨arenaValid_of_modifies_ndj hMod' A⟩⟩
  · intro fuel res g' m' hexec
    have hpwp := ndj_read_bool_pwp allKernelEnv allKernelEnv_set_error allKernelEnv_ndj_err_spec hSkip g0 m0
    obtain ⟨st', _, hg, hm, hMod, _, _⟩ := byteExecRaw_partial_of_pwp decode_ndj_read_bool hpwp hexec
    have hMod' : Modifies NdjWriteRegion NdjGlobals ⟨initLocals [], g0, m0, []⟩ ⟨initLocals [], g', m', []⟩ :=
      ⟨by rw [← hm]; exact hMod.1, by rw [← hm]; exact hMod.2.1, by rw [← hg]; exact hMod.2.2⟩
    exact ⟨canariesIntact_of_modifies_ndj hMod' hCan, ⟨arenaValid_of_modifies_ndj hMod' A⟩⟩

end Proofs.NdjsonEntry
