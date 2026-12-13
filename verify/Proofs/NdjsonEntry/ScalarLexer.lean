import Wasm.SymExecPost
import Proofs.NdjsonEntry.Regions

/-!
  `Proofs.NdjsonEntry.ScalarLexer` — Real-Bytecode `PWP` Soundness & Frame
  Preservation for Scalar NDJSON Lexer Helpers (`wat/05_ndjson.wat`):
  - `$ndj_err`       (func 295, `spec_295`): verified automatically via `Wasm.SymExecPost`
  - `$ndj_emit_utf8` (func 310, `spec_310`): verified automatically via `Wasm.SymExecPost`
  - `$ndj_hex4`      (func 309, `spec_309`): real-bytecode `PWP` with `pwp_loop` (read-only)

  Every theorem is proved directly on real extracted Wasm32 bytecode from
  `Generated.All.allKernelEnv` with zero custom axioms.
-/

namespace Proofs.NdjsonEntry

open Wasm Wasm.Hoare Wasm.VCG Wasm.SymExecPost Kernel Spec Generated Generated.All Generated.Vertical Proofs.VerticalCore

-- =============================================================================
-- 1. `allKernelEnv` Lookups & `SkipWsPWP` Contract
-- =============================================================================

set_option maxRecDepth 2048 in
theorem allKernelEnv_set_error :
    allKernelEnv Generated.Vertical.FuncId.set_error = some spec_4 := rfl

set_option maxRecDepth 2048 in
theorem allKernelEnv_ndj_err_spec :
    allKernelEnv Generated.Vertical.FuncId.ndj_err = some spec_295 := rfl

set_option maxRecDepth 2048 in
theorem allKernelEnv_ndj_hex4 :
    allKernelEnv Generated.Vertical.FuncId.ndj_hex4 = some spec_309 := rfl

set_option maxRecDepth 2048 in
theorem allKernelEnv_ndj_emit_utf8 :
    allKernelEnv Generated.Vertical.FuncId.ndj_emit_utf8 = some spec_310 := rfl

set_option maxRecDepth 2048 in
theorem allKernelEnv_ndj_read_u32 :
    allKernelEnv Generated.Vertical.FuncId.ndj_read_u32 = some spec_312 := rfl

set_option maxRecDepth 2048 in
theorem allKernelEnv_ndj_read_bool :
    allKernelEnv Generated.Vertical.FuncId.ndj_read_bool = some spec_313 := rfl

/-- Partial-correctness bytecode contract for SIMD-accelerated `$ndj_skip_ws` (func 305). -/
def SkipWsPWP (env : ModuleEnv) : Prop :=
  ∀ st0 : ByteState,
    ∃ spec body,
      env Generated.Vertical.FuncId.ndj_skip_ws = some spec ∧
      spec.numParams = 0 ∧ spec.numResults = 0 ∧
      Decode.decodeBody spec.rawBytes = some body ∧
      PWP env body.instrs { locals := initLocals [], globals := st0.globals, mem := st0.mem, stack := [] }
        (FuncPost (fun st' =>
          st'.stack = [] ∧ st'.mem = st0.mem ∧
          Modifies NdjWriteRegion NdjGlobals st0 st' ∧
          st'.globals NdjGlobal.endPos = st0.globals NdjGlobal.endPos))

private def scalarEmptyEnv : ModuleEnv := fun _ => none

private def scalarSetErrEnv : ModuleEnv := fun fidx =>
  if fidx == Generated.Vertical.FuncId.set_error then some spec_4 else none

-- =============================================================================
-- 2. `$ndj_err` (`spec_295`) `PWP` Frame Preservation via `Wasm.SymExecPost`
-- =============================================================================

private def isErrWrite : SWrite → Bool
  | .w32 (.const a) off _ => off == 0 && a.toNat + 4 ≤ 12
  | _ => false

private def checkNdjErr (branches : List SState) : Bool :=
  branches.all (fun ss => ss.globals.isEmpty && ss.stack == [.const 0] && ss.writes.all isErrWrite)

private theorem sym_ndj_err_ok :
    (symExecSpec scalarSetErrEnv 24 spec_295).map checkNdjErr = some true := rfl

private theorem memSat_errWrites {l0 g0 m0} :
    ∀ {ws m'}, ws.all isErrWrite = true → MemSat l0 g0 m0 ws m' →
      Modifies NdjWriteRegion NdjGlobals ⟨l0, g0, m0, []⟩ ⟨l0, g0, m', []⟩
  | [], _, _, hm => by rw [hm]; exact Modifies.refl _ _ _
  | .w8 _ _ _ :: _, _, hw, _ => by simp [isErrWrite] at hw
  | .w32 a off v :: ws, m', hw, hm => by
    simp only [List.all_cons, Bool.and_eq_true] at hw
    obtain ⟨hw1, hws⟩ := hw
    cases a with
    | const c =>
      simp only [isErrWrite, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hw1
      obtain ⟨rfl, hc⟩ := hw1
      obtain ⟨m1, va, vv, ea, hm1, hva, _, hea, hst⟩ := hm
      simp only [SVal.sat] at hva; subst hva
      simp only [effectiveAddr] at hea; split at hea <;> simp at hea; subst hea
      have hMod1 := memSat_errWrites hws hm1
      have hMod2 : Modifies NdjWriteRegion NdjGlobals ⟨l0, g0, m1, []⟩ ⟨l0, g0, m', []⟩ :=
        Modifies.store32 hst (by omega) (fun k hk => Or.inl (by unfold ErrorRegion; omega))
      exact Modifies.trans hMod1 hMod2
    | param _ | initGlobal _ | binop _ _ _ | eqz _ | load32 _ _ | load8U _ _ | any =>
      simp [isErrWrite] at hw1

/-- Real-bytecode `PWP` for `$ndj_err` (`spec_295`) proved automatically via `SymExecPost`. -/
theorem ndj_err_pwp (env : ModuleEnv)
    (hSetErr : env Generated.Vertical.FuncId.set_error = some spec_4) :
    ∃ body, Decode.decodeBody spec_295.rawBytes = some body ∧
      ∀ (code : UInt32) (g0 : Nat → UInt32) (m0 : ByteMem),
        PWP env body.instrs { locals := initLocals [code], globals := g0, mem := m0, stack := [] }
          (FuncPost (fun st' =>
            st'.stack = [0] ∧
            st'.globals = g0 ∧
            Modifies NdjWriteRegion NdjGlobals ⟨initLocals [code], g0, m0, []⟩ st')) := by
  have hSub : ∀ f s, scalarSetErrEnv f = some s → env f = some s := by
    intro f s hf; unfold scalarSetErrEnv at hf
    split at hf
    · rename_i heq; simp only [beq_iff_eq] at heq; subst heq; cases hf; exact hSetErr
    · cases hf
  cases hSym : symExecSpec scalarSetErrEnv 24 spec_295 with
  | none => have := sym_ndj_err_ok; rw [hSym] at this; cases this
  | some branches =>
    have hChk : checkNdjErr branches = true := by
      have := sym_ndj_err_ok; rw [hSym] at this; exact Option.some.inj this
    obtain ⟨body, hdec, hpwp⟩ := symExecSpec_pwp_sound hSub hSym
    refine ⟨body, hdec, fun code g0 m0 => pwp_conseq (hpwp [code] g0 m0 (by simp [spec_295])) ?_⟩
    intro c st' ⟨hc, ss, hmem, hsat⟩
    rcases st' with ⟨l', g', m', stk'⟩
    have hss := List.all_eq_true.mp hChk ss hmem
    simp only [Bool.and_eq_true, beq_iff_eq] at hss
    rcases hss with ⟨⟨hgl, hstk⟩, hwr⟩
    have hgEq : g' = g0 := by
      funext i; have := hsat.2.1 i
      cases hgl' : ss.globals with
      | nil => simp [SState.getGlobal, assocGet, hgl', SVal.sat] at this; exact this
      | cons _ _ => simp [hgl'] at hgl
    have hstkEq : stk' = [0] := by
      have hs := hsat.2.2.2.1; rw [hstk] at hs
      cases hs with | cons h0 hnil => cases hnil; simp [SVal.sat] at h0; subst h0; rfl
    have hM := memSat_errWrites hwr hsat.2.2.1
    exact ⟨hc, hstkEq, hgEq, hM.1, hM.2.1, fun _ _ => by rw [hgEq]⟩

-- =============================================================================
-- 3. `$ndj_emit_utf8` (`spec_310`) via `Wasm.SymExecPost` (Zero Manual VCG!)
-- =============================================================================

private def isDstOff (off : UInt32) : SVal → Bool
  | .param 0 => off.toNat < 4
  | .binop .add (.param 0) (.const k) => off == 0 && k.toNat < 4
  | _ => false

private def isUtf8Write : SWrite → Bool
  | .w8 a off _ => isDstOff off a
  | .w32 _ _ _ => false

private def checkEmitUtf8 (branches : List SState) : Bool :=
  branches.all (fun ss => ss.globals.isEmpty && ss.stack.length == 1 && ss.writes.all isUtf8Write)

set_option maxRecDepth 2048 in
private theorem sym_ndj_emit_utf8_ok :
    (symExecSpec scalarEmptyEnv 120 spec_310).map checkEmitUtf8 = some true := rfl

private theorem memSat_utf8Writes {dst cp : UInt32} {g0 m0}
    (hLo : 0x40C00000 ≤ dst.toNat) (hHi : dst.toNat + 4 ≤ 0x41400000) :
    ∀ {ws m'}, ws.all isUtf8Write = true → MemSat (initLocals [dst, cp]) g0 m0 ws m' →
      Modifies NdjWriteRegion NdjGlobals ⟨initLocals [dst, cp], g0, m0, []⟩ ⟨initLocals [dst, cp], g0, m', []⟩
  | [], _, _, hm => by rw [hm]; exact Modifies.refl _ _ _
  | .w32 _ _ _ :: _, _, hw, _ => by simp [isUtf8Write] at hw
  | .w8 sv off v :: ws, m', hw, hm => by
    simp only [List.all_cons, Bool.and_eq_true] at hw
    obtain ⟨hw1, hws⟩ := hw
    obtain ⟨m1, va, vv, ea, hm1, hva, _, hea, hst⟩ := hm
    have heaIn : 0x40C00000 ≤ ea.toNat ∧ ea.toNat < 0x41400000 := by
      cases sv with
      | param i =>
        cases i with
        | zero =>
          simp only [isUtf8Write, isDstOff, decide_eq_true_eq] at hw1
          simp only [SVal.sat, initLocals] at hva; subst hva
          simp only [effectiveAddr] at hea; split at hea <;> simp at hea; subst hea
          have hadd : (off + va).toNat = off.toNat + va.toNat := by
            rw [UInt32.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
          omega
        | succ _ => simp [isUtf8Write, isDstOff] at hw1
      | binop op a b =>
        simp only [isUtf8Write, isDstOff] at hw1
        cases op <;> try (simp at hw1)
        cases a <;> try (simp at hw1)
        rename_i i; cases i <;> try (simp at hw1)
        cases b with
        | const k =>
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hw1
          obtain ⟨v0, vk, hv0, hvk, rfl⟩ := hva
          simp only [SVal.sat, initLocals] at hv0 hvk; subst hv0; subst hvk; rw [hw1.1] at hea
          simp [evalSBinOp, effectiveAddr] at hea; rcases hea with ⟨_, rfl⟩
          have hadd : (v0 + vk).toNat = v0.toNat + vk.toNat := by
            rw [UInt32.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
          omega
        | _ => simp at hw1
      | const _ | initGlobal _ | eqz _ | load32 _ _ | load8U _ _ | any =>
        simp [isUtf8Write, isDstOff] at hw1
    have hMod1 := memSat_utf8Writes hLo hHi hws hm1
    have hMod2 : Modifies NdjWriteRegion NdjGlobals ⟨initLocals [dst, cp], g0, m1, []⟩ ⟨initLocals [dst, cp], g0, m', []⟩ :=
      Modifies.store8 hst (Or.inr (Or.inl ⟨by omega, by omega⟩))
    exact Modifies.trans hMod1 hMod2

/-- Real-bytecode `PWP` for `$ndj_emit_utf8` (`spec_310`): automatically proved via
    `Wasm.SymExecPost` across all 5 UTF-8 branches (0..4 bytes written in `[dst, dst+4)`). -/
theorem ndj_emit_utf8_pwp (env : ModuleEnv) :
    ∃ body, Decode.decodeBody spec_310.rawBytes = some body ∧
      ∀ (dst cp : UInt32) (g0 : Nat → UInt32) (m0 : ByteMem),
        0x40C00000 ≤ dst.toNat → dst.toNat + 4 ≤ 0x41400000 →
        PWP env body.instrs { locals := initLocals [dst, cp], globals := g0, mem := m0, stack := [] }
          (FuncPost (fun st' =>
            (∃ v : UInt32, st'.stack = [v]) ∧
            st'.globals = g0 ∧
            Modifies NdjWriteRegion NdjGlobals ⟨initLocals [dst, cp], g0, m0, []⟩ st')) := by
  have hSub : ∀ f s, scalarEmptyEnv f = some s → env f = some s := fun _ _ h => by cases h
  cases hSym : symExecSpec scalarEmptyEnv 120 spec_310 with
  | none => have := sym_ndj_emit_utf8_ok; rw [hSym] at this; cases this
  | some branches =>
    have hChk : checkEmitUtf8 branches = true := by
      have := sym_ndj_emit_utf8_ok; rw [hSym] at this; exact Option.some.inj this
    obtain ⟨body, hdec, hpwp⟩ := symExecSpec_pwp_sound hSub hSym
    refine ⟨body, hdec, fun dst cp g0 m0 hLo hHi => pwp_conseq (hpwp [dst, cp] g0 m0 (by simp [spec_310])) ?_⟩
    intro c st' ⟨hc, ss, hmem, hsat⟩
    rcases st' with ⟨l', g', m', stk'⟩
    have hss := List.all_eq_true.mp hChk ss hmem
    simp only [Bool.and_eq_true, beq_iff_eq] at hss
    rcases hss with ⟨⟨hgl, hlen⟩, hwr⟩
    have hgEq : g' = g0 := by
      funext i; have := hsat.2.1 i
      cases hgl' : ss.globals with
      | nil => simp [SState.getGlobal, assocGet, hgl', SVal.sat] at this; exact this
      | cons _ _ => simp [hgl'] at hgl
    have hstk : ∃ v : UInt32, stk' = [v] := by
      have hs := hsat.2.2.2.1
      cases hss' : ss.stack with
      | nil => simp [hss'] at hlen
      | cons _ tl =>
        cases tl with
        | cons _ _ => simp [hss'] at hlen
        | nil =>
          rw [hss'] at hs
          cases hs with | cons _ hnil => cases hnil; exact ⟨_, rfl⟩
    have hM := memSat_utf8Writes hLo hHi hwr hsat.2.2.1
    exact ⟨hc, hstk, hgEq, hM.1, hM.2.1, fun _ _ => by rw [hgEq]⟩

-- =============================================================================
-- 4. `$ndj_hex4` (`spec_309`) — Read-Only 4-Hex-Digit Loop (`pwp_loop`)
-- =============================================================================

def ndjHex4Instrs : List Instr :=
  [ .localGet 0, .i32Const 4, .i32Add, .globalGet NdjGlobal.endPos, .i32GtU,
    .ifElse .empty [.i32Const 0xFFFFFFFF, .ret] [],
    .i32Const 0, .localSet 1,
    .i32Const 0, .localSet 2,
    .loop .empty
      [ .localGet 1, .i32Const 4, .i32LtU,
        .ifElse .empty
          [ .localGet 0, .localGet 1, .i32Add, .i32Load8U 0 0, .localSet 3,
            .localGet 3, .i32Const 48, .i32GeU, .localGet 3, .i32Const 57, .i32LeU, .i32And,
            .ifElse .empty
              [ .localGet 3, .i32Const 48, .i32Sub, .localSet 4 ]
              [ .localGet 3, .i32Const 65, .i32GeU, .localGet 3, .i32Const 70, .i32LeU, .i32And,
                .ifElse .empty
                  [ .localGet 3, .i32Const 55, .i32Sub, .localSet 4 ]
                  [ .localGet 3, .i32Const 97, .i32GeU, .localGet 3, .i32Const 102, .i32LeU, .i32And,
                    .ifElse .empty
                      [ .localGet 3, .i32Const 87, .i32Sub, .localSet 4 ]
                      [ .i32Const 0xFFFFFFFF, .ret ] ] ],
            .localGet 2, .i32Const 4, .i32Shl, .localGet 4, .i32Or, .localSet 2,
            .localGet 1, .i32Const 1, .i32Add, .localSet 1,
            .br 1 ]
          [] ],
    .localGet 2 ]

set_option maxRecDepth 2048 in
theorem decode_ndj_hex4 :
    Decode.decodeBody spec_309.rawBytes = some ⟨4, ndjHex4Instrs⟩ := rfl

/-- Real-bytecode `PWP` for `$ndj_hex4` (`spec_309`): 100% read-only (`mem` and `globals`
    unchanged across the 4-iteration hex digit loop). -/
theorem ndj_hex4_pwp (env : ModuleEnv) (p : UInt32) (g0 : Nat → UInt32) (m0 : ByteMem) :
    PWP env ndjHex4Instrs { locals := initLocals [p], globals := g0, mem := m0, stack := [] }
      (FuncPost (fun st' =>
        st'.mem = m0 ∧ st'.globals = g0 ∧
        Modifies NdjWriteRegion NdjGlobals ⟨initLocals [p], g0, m0, []⟩ st' ∧
        ∃ v : UInt32, st'.stack = [v])) := by
  unfold ndjHex4Instrs FuncPost
  pwp_vcg
  · exact ⟨⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩, _, rfl⟩
  · pwp_loop (fun s => s.mem = m0 ∧ s.globals = g0 ∧ s.stack = [])
    · exact ⟨rfl, rfl, rfl⟩
    · rintro ⟨l, g, m, stk⟩ ⟨rfl, rfl, rfl⟩
      pwp_vcg
      · exact ⟨⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩, _, rfl⟩
      · exact ⟨⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩, _, rfl⟩

end Proofs.NdjsonEntry
