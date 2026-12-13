import Wasm.TypedEval
import Wasm.TypedDecode
import GeneratedVerify.VerifyKernelBytes
import Proofs.NdjsonEntry.Regions

/-!
  `Proofs.NdjsonEntry.VerifySkipWs` — Wave 27 Track B3: Real-Bytecode Soundness
  for Scalar `$ndj_skip_ws` (`GeneratedVerify.spec_305`, 118 B) on `verifyKernelEnv`.

  Unlike `allKernelEnv` (which uses `v128` SIMD in `$ndj_skip_ws`), `VERIFY_PROFILE=1`
  (`GeneratedVerify.verifyKernelEnv`) compiles `$ndj_skip_ws` to a 118-byte scalar
  loop using an `i64` whitespace bitmask (`0x100002600 = (1<<32)|(1<<13)|(1<<10)|(1<<9)`).
  This module:
  1. Certifies exact `rfl` lookups in `GeneratedVerify.verifyKernelEnv` for all NDJSON
     and WASI functions (`set_error`, `check_canaries`, `ndj_*`, `wasi_*`).
  2. Certifies exact decoding of `GeneratedVerify.spec_305.rawBytes` via
     `Wasm.TypedDecode.decodeTypedBody` (with zero custom axioms).
  3. Proves real-bytecode `typedEvalInstrs` & `typedExecRaw` soundness for `$ndj_skip_ws`
     with ZERO function calls, ZERO memory writes (`m' = m0`), and ONLY `NdjGlobal.pos`
     modified — preserving `CanariesIntact` and `Proofs.VerticalCore.ArenaValid`!
-/

namespace Proofs.NdjsonEntry

open Wasm Wasm.Hoare Wasm.TypedDecode Kernel Spec Generated.Vertical GeneratedVerify Proofs.VerticalCore

-- =============================================================================
-- 1. `GeneratedVerify.verifyKernelEnv` Exact `rfl` Function Lookups
-- =============================================================================

-- WASI function indices in `GeneratedVerify.verifyKernelEnv` (359 defined funcs, 4..362).
namespace VerifyFuncId
  def wasi_fmt_u32   : Nat := 359
  def wasi_write_all : Nat := 360
  def wasi_fail      : Nat := 361
  def wasi_start     : Nat := 362
end VerifyFuncId

section VerifyLookups
set_option maxRecDepth 2048

theorem verifyKernelEnv_set_error :
    verifyKernelEnv FuncId.set_error = some GeneratedVerify.spec_4 := rfl

theorem verifyKernelEnv_check_canaries :
    verifyKernelEnv FuncId.check_canaries = some GeneratedVerify.spec_9 := rfl

theorem verifyKernelEnv_ndj_err :
    verifyKernelEnv FuncId.ndj_err = some GeneratedVerify.spec_295 := rfl

theorem verifyKernelEnv_ndj_skip_ws :
    verifyKernelEnv FuncId.ndj_skip_ws = some GeneratedVerify.spec_305 := rfl

theorem verifyKernelEnv_ndj_peek :
    verifyKernelEnv FuncId.ndj_peek = some GeneratedVerify.spec_306 := rfl

theorem verifyKernelEnv_ndj_expect :
    verifyKernelEnv FuncId.ndj_expect = some GeneratedVerify.spec_307 := rfl

theorem verifyKernelEnv_ndj_obj_next :
    verifyKernelEnv FuncId.ndj_obj_next = some GeneratedVerify.spec_308 := rfl

theorem verifyKernelEnv_ndj_hex4 :
    verifyKernelEnv FuncId.ndj_hex4 = some GeneratedVerify.spec_309 := rfl

theorem verifyKernelEnv_ndj_emit_utf8 :
    verifyKernelEnv FuncId.ndj_emit_utf8 = some GeneratedVerify.spec_310 := rfl

theorem verifyKernelEnv_ndj_read_string :
    verifyKernelEnv FuncId.ndj_read_string = some GeneratedVerify.spec_311 := rfl

theorem verifyKernelEnv_ndj_read_u32 :
    verifyKernelEnv FuncId.ndj_read_u32 = some GeneratedVerify.spec_312 := rfl

theorem verifyKernelEnv_ndj_read_bool :
    verifyKernelEnv FuncId.ndj_read_bool = some GeneratedVerify.spec_313 := rfl

theorem verifyKernelEnv_ndj_skip_value :
    verifyKernelEnv FuncId.ndj_skip_value = some GeneratedVerify.spec_314 := rfl

theorem verifyKernelEnv_ndj_parse_decl_one :
    verifyKernelEnv FuncId.ndj_parse_decl_one = some GeneratedVerify.spec_338 := rfl

theorem verifyKernelEnv_ndj_parse_decl :
    verifyKernelEnv FuncId.ndj_parse_decl = some GeneratedVerify.spec_339 := rfl

theorem verifyKernelEnv_ndj_parse_line :
    verifyKernelEnv FuncId.ndj_parse_line = some GeneratedVerify.spec_340 := rfl

theorem verifyKernelEnv_ndj_stream_init :
    verifyKernelEnv FuncId.ndj_stream_init = some GeneratedVerify.spec_341 := rfl

theorem verifyKernelEnv_ndj_process_line :
    verifyKernelEnv FuncId.ndj_process_line = some GeneratedVerify.spec_342 := rfl

theorem verifyKernelEnv_check_ndjson :
    verifyKernelEnv FuncId.check_ndjson = some GeneratedVerify.spec_343 := rfl

theorem verifyKernelEnv_get_ndjson_decls_checked :
    verifyKernelEnv FuncId.get_ndjson_decls_checked = some GeneratedVerify.spec_344 := rfl

theorem verifyKernelEnv_wasi_start :
    verifyKernelEnv VerifyFuncId.wasi_start = some GeneratedVerify.spec_362 := rfl

-- Byte-for-byte identity of shared NDJSON/error specs between `Generated.All` and `GeneratedVerify`
set_option maxRecDepth 2048 in
theorem verify_spec_4_eq   : GeneratedVerify.spec_4   = Generated.All.spec_4   := rfl
set_option maxRecDepth 2048 in
theorem verify_spec_295_eq : GeneratedVerify.spec_295 = Generated.All.spec_295 := rfl
set_option maxRecDepth 2048 in
theorem verify_spec_306_eq : GeneratedVerify.spec_306 = Generated.All.spec_306 := rfl
set_option maxRecDepth 2048 in
theorem verify_spec_307_eq : GeneratedVerify.spec_307 = Generated.All.spec_307 := rfl
set_option maxRecDepth 2048 in
theorem verify_spec_309_eq : GeneratedVerify.spec_309 = Generated.All.spec_309 := rfl
set_option maxRecDepth 2048 in
theorem verify_spec_310_eq : GeneratedVerify.spec_310 = Generated.All.spec_310 := rfl
set_option maxRecDepth 2048 in
theorem verify_spec_312_eq : GeneratedVerify.spec_312 = Generated.All.spec_312 := rfl
set_option maxRecDepth 2048 in
theorem verify_spec_313_eq : GeneratedVerify.spec_313 = Generated.All.spec_313 := rfl
set_option maxRecDepth 2048 in
theorem verify_spec_338_eq : GeneratedVerify.spec_338 = Generated.All.spec_338 := rfl
set_option maxRecDepth 2048 in
theorem verify_spec_339_eq : GeneratedVerify.spec_339 = Generated.All.spec_339 := rfl
theorem verify_spec_343_eq : GeneratedVerify.spec_343 = Generated.All.spec_343 := rfl

end VerifyLookups

-- =============================================================================
-- 2. Kernel-Reducible `TypedDecode` Mirror (Avoids `liftInstr`'s `Acc.rec`)
-- =============================================================================

/-- Non-recursive lift for atomic (non-structured) `Instr` constructors; reduces by `rfl`. -/
private def liftAtom : Instr → TInstr
  | .nop => .nop | .unreachable => .unreachable | .drop => .drop | .select => .select
  | .ret => .ret | .br d => .br d | .brIf d => .brIf d | .call f => .call f
  | .callIndirect t tbl => .callIndirect t tbl
  | .localGet i => .localGet i | .localSet i => .localSet i | .localTee i => .localTee i
  | .globalGet i => .globalGet i | .globalSet i => .globalSet i
  | .i32Load a o => .i32Load a o | .i64Load a o => .i64Load a o | .i32Load8U a o => .i32Load8U a o
  | .i32Store a o => .i32Store a o | .i64Store a o => .i64Store a o | .i32Store8 a o => .i32Store8 a o
  | .memoryCopy => .memoryCopy | .memoryFill => .memoryFill
  | .i32Const n => .i32Const n | .i64Const n => .i64Const n
  | .i32Eqz => .i32Eqz | .i32Eq => .i32Eq | .i32Ne => .i32Ne
  | .i32LtS => .i32LtS | .i32LtU => .i32LtU | .i32GtS => .i32GtS | .i32GtU => .i32GtU
  | .i32LeS => .i32LeS | .i32LeU => .i32LeU | .i32GeS => .i32GeS | .i32GeU => .i32GeU
  | .i64Eq => .i64Eq | .i64Ne => .i64Ne
  | .i32Add => .i32Add | .i32Sub => .i32Sub | .i32Mul => .i32Mul
  | .i32And => .i32And | .i32Or => .i32Or | .i32Xor => .i32Xor
  | .i32Shl => .i32Shl | .i32ShrS => .i32ShrS | .i32ShrU => .i32ShrU
  | .i64Or => .i64Or | .i64Shl => .i64Shl | .i64ExtendI32U => .i64ExtendI32U
  | .block _ _ | .loop _ _ | .ifElse _ _ _ => .unreachable

private theorem ite_some_elim {α : Type} {c : Prop} [Decidable c] {a b : Option α} {x : α}
    (h : (if c then a else b) = some x) :
    (c ∧ a = some x) ∨ (¬c ∧ b = some x) := by
  by_cases hc : c <;> simp [hc] at h ⊢ <;> exact h

private theorem decodeAtom_liftAtom_eq {op : UInt8} {rest r : List UInt8} {i : Instr}
    (h : Decode.decodeAtom op rest = some (i, r)) :
    liftAtom i = liftInstr i := by
  unfold Decode.decodeAtom at h
  repeat
    rcases ite_some_elim h with ⟨_, h⟩ | ⟨_, h⟩
    · first
      | (cases h; simp [liftAtom, liftInstr])
      | (split at h <;> cases h <;> simp [liftAtom, liftInstr])
      | (split at h <;> first | (cases h; done) | (split at h <;> cases h <;> simp [liftAtom, liftInstr]))
  cases h

private def decodeTypedAtomFast (op : UInt8) (rest : List UInt8) : Option (TInstr × List UInt8) :=
  match Decode.decodeAtom op rest with
  | some (i, r) => some (liftAtom i, r)
  | none => decodeExtraAtom op rest

private theorem decodeTypedAtomFast_eq (op : UInt8) (rest : List UInt8) :
    decodeTypedAtomFast op rest = decodeTypedAtom op rest := by
  unfold decodeTypedAtomFast decodeTypedAtom
  cases hd : Decode.decodeAtom op rest with
  | none => rfl
  | some p =>
    rcases p with ⟨i, r⟩
    dsimp only
    rw [decodeAtom_liftAtom_eq hd]

private def decodeTypedInstrsFast (bs : List UInt8) : Nat → Option (List TInstr × UInt8 × List UInt8)
  | 0 => none
  | fuel + 1 =>
    match bs with
    | [] => none
    | op :: rest =>
      if op == 0x0b || op == 0x05 then some ([], op, rest)
      else
        let step : Option (TInstr × List UInt8) :=
          if op == 0x02 then
            match decodeTypedBlockType rest with
            | some (bt, r1) =>
              match decodeTypedInstrsFast r1 fuel with
              | some (body, 0x0b, r2) => some (.block bt body, r2)
              | _ => none
            | none => none
          else if op == 0x03 then
            match decodeTypedBlockType rest with
            | some (bt, r1) =>
              match decodeTypedInstrsFast r1 fuel with
              | some (body, 0x0b, r2) => some (.loop bt body, r2)
              | _ => none
            | none => none
          else if op == 0x04 then
            match decodeTypedBlockType rest with
            | some (bt, r1) =>
              match decodeTypedInstrsFast r1 fuel with
              | some (tb, 0x0b, r2) => some (.ifElse bt tb [], r2)
              | some (tb, 0x05, r2) =>
                match decodeTypedInstrsFast r2 fuel with
                | some (eb, 0x0b, r3) => some (.ifElse bt tb eb, r3)
                | _ => none
              | _ => none
            | none => none
          else decodeTypedAtomFast op rest
        match step with
        | none => none
        | some (i, rNext) =>
          match decodeTypedInstrsFast rNext fuel with
          | some (more, term, rEnd) => some (i :: more, term, rEnd)
          | none => none

private theorem decodeTypedInstrsFast_eq :
    ∀ fuel bs, decodeTypedInstrsFast bs fuel = decodeTypedInstrs bs fuel
  | 0, _ => rfl
  | fuel + 1, [] => rfl
  | fuel + 1, op :: rest => by
    unfold decodeTypedInstrsFast decodeTypedInstrs
    simp only [decodeTypedInstrsFast_eq fuel, decodeTypedAtomFast_eq]
    rfl

private def decodeTypedBodyFast (bs : List UInt8) : Option TFuncBody :=
  match decodeTypedLocals bs with
  | none => none
  | some (localTypes, exprBytes) =>
    match decodeTypedInstrsFast exprBytes (exprBytes.length + 1) with
    | some (instrs, 0x0b, []) => some ⟨localTypes, instrs⟩
    | _ => none

theorem decodeTypedBodyFast_eq (bs : List UInt8) :
    decodeTypedBodyFast bs = decodeTypedBody bs := by
  unfold decodeTypedBodyFast decodeTypedBody
  cases decodeTypedLocals bs with
  | none => rfl
  | some p => simp only [decodeTypedInstrsFast_eq]; rfl

-- =============================================================================
-- 3. Lightweight `TypedPWP` Combinators for `Wasm.TypedEval`
-- =============================================================================

/-- Partial-correctness weakest precondition for `Wasm.TypedEval.typedEvalInstrs`. -/
def TypedPWP (tenv : TypedModuleEnv) (instrs : List TInstr) (st : TypedState)
    (Q : Control → TypedState → Prop) : Prop :=
  ∀ fuel c st', typedEvalInstrs tenv fuel instrs st = .ok c st' → Q c st'

private theorem tpwp_nil {tenv st Q} (h : Q .normal st) : TypedPWP tenv [] st Q := by
  intro fuel c st' hev
  cases fuel with
  | zero => simp [typedEvalInstrs] at hev
  | succ _ => simp [typedEvalInstrs] at hev; rcases hev with ⟨rfl, rfl⟩; exact h

private theorem tpwp_br {tenv d rest st Q} (h : Q (.br d) st) : TypedPWP tenv (.br d :: rest) st Q := by
  intro fuel c st' hev
  cases fuel with | zero => simp [typedEvalInstrs] at hev | succ f =>
  cases f with | zero => simp [typedEvalInstrs, typedEvalInstr] at hev | succ _ =>
  simp [typedEvalInstrs, typedEvalInstr, evalTypedPrim] at hev
  rcases hev with ⟨rfl, rfl⟩; exact h

private theorem tpwp_prim {tenv i rest st st1 Q}
    (hprim : evalTypedPrim i st = some (.ok .normal st1))
    (hnext : TypedPWP tenv rest st1 Q) :
    TypedPWP tenv (i :: rest) st Q := by
  intro fuel c st' hev
  cases fuel with | zero => simp [typedEvalInstrs] at hev | succ f =>
  cases f with | zero => simp [typedEvalInstrs, typedEvalInstr] at hev | succ f' =>
  simp only [typedEvalInstrs, typedEvalInstr, hprim] at hev
  exact hnext (f' + 1) c st' hev

private theorem tpwp_globalGet {tenv idx rest l g m stk Q}
    (hnext : TypedPWP tenv rest ⟨l, g, m, g idx :: stk⟩ Q) :
    TypedPWP tenv (.globalGet idx :: rest) ⟨l, g, m, stk⟩ Q :=
  tpwp_prim rfl hnext

private theorem tpwp_globalSet {tenv idx rest l g m v stk Q}
    (hnext : TypedPWP tenv rest ⟨l, setValAt g idx v, m, stk⟩ Q) :
    TypedPWP tenv (.globalSet idx :: rest) ⟨l, g, m, v :: stk⟩ Q :=
  tpwp_prim rfl hnext

private theorem tpwp_localGet {tenv idx rest l g m stk v Q} (hv : l idx = v)
    (hnext : TypedPWP tenv rest ⟨l, g, m, v :: stk⟩ Q) :
    TypedPWP tenv (.localGet idx :: rest) ⟨l, g, m, stk⟩ Q :=
  tpwp_prim (by simp [evalTypedPrim, hv]) hnext

private theorem tpwp_localSet {tenv idx rest l g m v stk Q}
    (hnext : TypedPWP tenv rest ⟨setValAt l idx v, g, m, stk⟩ Q) :
    TypedPWP tenv (.localSet idx :: rest) ⟨l, g, m, v :: stk⟩ Q :=
  tpwp_prim rfl hnext

private theorem tpwp_i32Const {tenv k rest l g m stk Q}
    (hnext : TypedPWP tenv rest ⟨l, g, m, .i32 k :: stk⟩ Q) :
    TypedPWP tenv (.i32Const k :: rest) ⟨l, g, m, stk⟩ Q :=
  tpwp_prim rfl hnext

private theorem tpwp_i64Const {tenv k rest l g m stk Q}
    (hnext : TypedPWP tenv rest ⟨l, g, m, .i64 k :: stk⟩ Q) :
    TypedPWP tenv (.i64Const k :: rest) ⟨l, g, m, stk⟩ Q :=
  tpwp_prim rfl hnext

private theorem tpwp_i32Add {tenv rest l g m a b stk Q}
    (hnext : TypedPWP tenv rest ⟨l, g, m, .i32 (a + b) :: stk⟩ Q) :
    TypedPWP tenv (.i32Add :: rest) ⟨l, g, m, .i32 b :: .i32 a :: stk⟩ Q :=
  tpwp_prim rfl hnext

private theorem tpwp_i32GeU {tenv rest l g m a b stk Q}
    (hnext : TypedPWP tenv rest ⟨l, g, m, .i32 (boolToU32 (a ≥ b)) :: stk⟩ Q) :
    TypedPWP tenv (.i32GeU :: rest) ⟨l, g, m, .i32 b :: .i32 a :: stk⟩ Q :=
  tpwp_prim rfl hnext

private theorem tpwp_i32GtU {tenv rest l g m a b stk Q}
    (hnext : TypedPWP tenv rest ⟨l, g, m, .i32 (boolToU32 (a > b)) :: stk⟩ Q) :
    TypedPWP tenv (.i32GtU :: rest) ⟨l, g, m, .i32 b :: .i32 a :: stk⟩ Q :=
  tpwp_prim rfl hnext

private theorem tpwp_i64ExtendI32U {tenv rest l g m a stk Q}
    (hnext : TypedPWP tenv rest ⟨l, g, m, .i64 a.toUInt64 :: stk⟩ Q) :
    TypedPWP tenv (.i64ExtendI32U :: rest) ⟨l, g, m, .i32 a :: stk⟩ Q :=
  tpwp_prim rfl hnext

private theorem tpwp_i64ShrU {tenv rest l g m} {a b : UInt64} {stk Q}
    (hnext : TypedPWP tenv rest ⟨l, g, m, .i64 (a >>> (b &&& 63)) :: stk⟩ Q) :
    TypedPWP tenv (.i64ShrU :: rest) ⟨l, g, m, .i64 b :: .i64 a :: stk⟩ Q :=
  tpwp_prim rfl hnext

private theorem tpwp_i64And {tenv rest l g m} {a b : UInt64} {stk Q}
    (hnext : TypedPWP tenv rest ⟨l, g, m, .i64 (a &&& b) :: stk⟩ Q) :
    TypedPWP tenv (.i64And :: rest) ⟨l, g, m, .i64 b :: .i64 a :: stk⟩ Q :=
  tpwp_prim rfl hnext

private theorem tpwp_i64Eqz {tenv rest l g m} {a : UInt64} {stk Q}
    (hnext : TypedPWP tenv rest ⟨l, g, m, .i32 (boolToU32 (a == 0)) :: stk⟩ Q) :
    TypedPWP tenv (.i64Eqz :: rest) ⟨l, g, m, .i64 a :: stk⟩ Q :=
  tpwp_prim rfl hnext

private theorem tpwp_load8U {tenv a o rest l g m addr stk Q}
    (hnext : ∀ v : UInt32, TypedPWP tenv rest ⟨l, g, m, .i32 v :: stk⟩ Q) :
    TypedPWP tenv (.i32Load8U a o :: rest) ⟨l, g, m, .i32 addr :: stk⟩ Q := by
  intro fuel c st' hev
  cases fuel with | zero => simp [typedEvalInstrs] at hev | succ f =>
  cases f with | zero => simp [typedEvalInstrs, typedEvalInstr] at hev | succ f' =>
  simp only [typedEvalInstrs, typedEvalInstr, evalTypedPrim] at hev
  cases hea : effectiveAddr addr o with
  | none => rw [hea] at hev; cases hev
  | some ea =>
    rw [hea] at hev; dsimp only at hev
    cases hm : m.load8U ea with
    | none => rw [hm] at hev; cases hev
    | some v =>
      rw [hm] at hev; dsimp only at hev
      exact hnext v (f' + 1) c st' hev

private theorem tpwp_brIf {tenv d rest l g m cv stk Q}
    (hT : cv ≠ 0 → Q (.br d) ⟨l, g, m, stk⟩)
    (hF : cv = 0 → TypedPWP tenv rest ⟨l, g, m, stk⟩ Q) :
    TypedPWP tenv (.brIf d :: rest) ⟨l, g, m, .i32 cv :: stk⟩ Q := by
  intro fuel c st' hev
  cases fuel with | zero => simp [typedEvalInstrs] at hev | succ f =>
  cases f with | zero => simp [typedEvalInstrs, typedEvalInstr] at hev | succ f' =>
  simp only [typedEvalInstrs, typedEvalInstr, evalTypedPrim] at hev
  by_cases hcv : cv = 0
  · subst hcv; simp at hev; exact hF rfl (f' + 1) c st' hev
  · have hne : (cv != 0) = true := bne_iff_ne.mpr hcv
    simp only [hne, ↓reduceIte, TypedEvalResult.ok.injEq] at hev
    rcases hev with ⟨rfl, rfl⟩; exact hT hcv

private theorem tpwp_ifEmpty_ret {tenv rest l g m cv stk Q}
    (hT : cv ≠ 0 → Q .ret ⟨l, g, m, stk⟩)
    (hF : cv = 0 → TypedPWP tenv rest ⟨l, g, m, stk⟩ Q) :
    TypedPWP tenv (.ifElse .empty [.ret] [] :: rest) ⟨l, g, m, .i32 cv :: stk⟩ Q := by
  intro fuel c st' hev
  cases fuel with | zero => simp [typedEvalInstrs] at hev | succ f =>
  cases f with | zero => simp [typedEvalInstrs, typedEvalInstr] at hev | succ f' =>
  simp only [typedEvalInstrs, typedEvalInstr, evalTypedPrim] at hev
  by_cases hcv : cv = 0
  · subst hcv
    cases f' with
    | zero => simp [typedEvalInstrs] at hev
    | succ f'' => simp [typedEvalInstrs] at hev; exact hF rfl (f'' + 2) c st' hev
  · have hne : (cv != 0) = true := bne_iff_ne.mpr hcv
    simp only [hne, ↓reduceIte] at hev
    cases f' with | zero => simp [typedEvalInstrs] at hev | succ f1 =>
    cases f1 with | zero => simp [typedEvalInstrs, typedEvalInstr] at hev | succ _ =>
    simp [typedEvalInstrs, typedEvalInstr, evalTypedPrim] at hev
    rcases hev with ⟨rfl, rfl⟩; exact hT hcv

private theorem tpwp_block_loop_empty {tenv body rest st Q}
    (Inv : TypedState → Prop)
    (hInit : Inv st)
    (hStep : ∀ s, Inv s → TypedPWP tenv body s (fun c s' =>
      match c with
      | .br 0 => Inv { s' with stack := st.stack }
      | .br 1 => TypedPWP tenv rest { s' with stack := st.stack } Q
      | _ => False)) :
    TypedPWP tenv (.block .empty [.loop .empty body] :: rest) st Q := by
  have hLoop : ∀ fuel s, Inv s → s.stack = st.stack →
      ∀ c s', typedEvalInstr tenv fuel (.loop .empty body) s = .ok c s' →
      c = .br 0 ∧ TypedPWP tenv rest { s' with stack := st.stack } Q := by
    intro fuel
    induction fuel with
    | zero => intro _ _ _ _ _ h; simp [typedEvalInstr] at h
    | succ f ih =>
      intro s hInv hstk c s' h
      simp only [typedEvalInstr, evalTypedPrim] at h
      cases hb : typedEvalInstrs tenv f body s with
      | trap _ => rw [hb] at h; cases h
      | ok c1 s1 =>
        rw [hb] at h
        have h1 := hStep s hInv f c1 s1 hb
        cases c1 with
        | normal => exact False.elim h1
        | ret => exact False.elim h1
        | br d =>
          cases d with
          | zero =>
            dsimp only at h
            rw [hstk] at h
            exact ih { s1 with stack := st.stack } h1 rfl c s' h
          | succ d' =>
            cases d' with
            | zero =>
              simp only [TypedEvalResult.ok.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              exact ⟨rfl, h1⟩
            | succ _ => exact False.elim h1
  intro fuel c st' hev
  cases fuel with | zero => simp [typedEvalInstrs] at hev | succ f =>
  cases f with | zero => simp [typedEvalInstrs, typedEvalInstr] at hev | succ f1 =>
  simp only [typedEvalInstrs, typedEvalInstr, evalTypedPrim] at hev
  cases f1 with | zero => simp [typedEvalInstrs] at hev | succ f2 =>
  simp only [typedEvalInstrs] at hev
  cases hl : typedEvalInstr tenv f2 (.loop .empty body) st with
  | trap _ => rw [hl] at hev; cases hev
  | ok cl stl =>
    rw [hl] at hev
    obtain ⟨rfl, hRest⟩ := hLoop f2 st hInit rfl cl stl hl
    simp only [takeTypedVals, TBlockType.arity, List.nil_append] at hev
    exact hRest (f2 + 2) c st' hev

-- =============================================================================
-- 4. Real-Bytecode `TypedDecode` & `TypedEval` Soundness for `$ndj_skip_ws` (`spec_305`)
-- =============================================================================

/-- Exact loop body of scalar `$ndj_skip_ws` (`GeneratedVerify.spec_305`). -/
def verifyNdjSkipWsLoopBody : List TInstr :=
  [ .localGet 0, .localGet 1, .i32GeU, .brIf 1,
    .localGet 0, .i32Load8U 0 0, .localSet 2,
    .localGet 2, .i32Const 32, .i32GtU, .brIf 1,
    .i64Const 4294977024, .localGet 2, .i64ExtendI32U, .i64ShrU,
    .i64Const 1, .i64And, .i64Eqz, .brIf 1,
    .localGet 0, .i32Const 1, .i32Add, .localSet 0,
    .br 0 ]

/-- Exact decoded `TInstr` body of scalar `$ndj_skip_ws` (`GeneratedVerify.spec_305`, 118 B). -/
def verifyNdjSkipWsTInstrs : List TInstr :=
  [ .globalGet NdjGlobal.pos, .localSet 0,
    .globalGet NdjGlobal.endPos, .localSet 1,
    .localGet 0, .localGet 1, .i32GeU, .ifElse .empty [.ret] [],
    .localGet 0, .i32Load8U 0 0, .localSet 2,
    .localGet 2, .i32Const 32, .i32GtU, .ifElse .empty [.ret] [],
    .i64Const 4294977024, .localGet 2, .i64ExtendI32U, .i64ShrU,
    .i64Const 1, .i64And, .i64Eqz, .ifElse .empty [.ret] [],
    .localGet 0, .i32Const 1, .i32Add, .localSet 0,
    .block .empty [.loop .empty verifyNdjSkipWsLoopBody],
    .localGet 0, .globalSet NdjGlobal.pos ]

set_option maxRecDepth 2048 in
private theorem decode_verify_ndj_skip_ws_fast :
    decodeTypedBodyFast GeneratedVerify.spec_305.rawBytes =
      some ⟨[.i32, .i32, .i32], verifyNdjSkipWsTInstrs⟩ := rfl

theorem decode_verify_ndj_skip_ws :
    decodeTypedBody GeneratedVerify.spec_305.rawBytes =
      some ⟨[.i32, .i32, .i32], verifyNdjSkipWsTInstrs⟩ := by
  rw [← decodeTypedBodyFast_eq]; exact decode_verify_ndj_skip_ws_fast

/-- Real-bytecode `TypedPWP` for scalar `$ndj_skip_ws` (`GeneratedVerify.spec_305`). -/
theorem verify_ndj_skip_ws_tpwp (tenv : TypedModuleEnv) (g0 : Nat → UInt32) (m0 : ByteMem) :
    TypedPWP tenv verifyNdjSkipWsTInstrs
      ⟨initTypedLocals [] [.i32, .i32, .i32], fun i => .i32 (g0 i), m0, []⟩
      (fun c st' =>
        (c = .normal ∨ c = .ret) ∧ st'.stack = [] ∧ st'.mem = m0 ∧
        ∃ pos' : UInt32, st'.globals = setValAt (fun i => .i32 (g0 i)) NdjGlobal.pos (.i32 pos')) := by
  have hUnchanged : (fun i => .i32 (g0 i)) = setValAt (fun i => .i32 (g0 i)) NdjGlobal.pos (.i32 (g0 NdjGlobal.pos)) := by
    funext i; unfold setValAt; split <;> simp_all
  unfold verifyNdjSkipWsTInstrs
  refine tpwp_globalGet (tpwp_localSet (tpwp_globalGet (tpwp_localSet ?_)))
  refine tpwp_localGet (v := .i32 (g0 NdjGlobal.pos)) (by simp [setValAt])
    (tpwp_localGet (v := .i32 (g0 NdjGlobal.endPos)) (by simp [setValAt]) (tpwp_i32GeU ?_))
  refine tpwp_ifEmpty_ret (fun _ => ⟨Or.inr rfl, rfl, rfl, g0 NdjGlobal.pos, hUnchanged⟩) (fun _ => ?_)
  refine tpwp_localGet (v := .i32 (g0 NdjGlobal.pos)) (by simp [setValAt])
    (tpwp_load8U fun b => tpwp_localSet ?_)
  refine tpwp_localGet (v := .i32 b) (by simp [setValAt]) (tpwp_i32Const (tpwp_i32GtU ?_))
  refine tpwp_ifEmpty_ret (fun _ => ⟨Or.inr rfl, rfl, rfl, g0 NdjGlobal.pos, hUnchanged⟩) (fun _ => ?_)
  refine tpwp_i64Const (tpwp_localGet (v := .i32 b) (by simp [setValAt]) (tpwp_i64ExtendI32U (tpwp_i64ShrU ?_)))
  refine tpwp_i64Const (tpwp_i64And (tpwp_i64Eqz ?_))
  refine tpwp_ifEmpty_ret (fun _ => ⟨Or.inr rfl, rfl, rfl, g0 NdjGlobal.pos, hUnchanged⟩) (fun _ => ?_)
  refine tpwp_localGet (v := .i32 (g0 NdjGlobal.pos)) (by simp [setValAt])
    (tpwp_i32Const (tpwp_i32Add (tpwp_localSet ?_)))
  refine tpwp_block_loop_empty
    (fun s => s.mem = m0 ∧ s.globals = (fun i => .i32 (g0 i)) ∧ s.stack = [] ∧
      (∃ p : UInt32, s.locals 0 = .i32 p) ∧ s.locals 1 = .i32 (g0 NdjGlobal.endPos))
    ⟨rfl, rfl, rfl, ⟨g0 NdjGlobal.pos + 1, by simp [setValAt]⟩, by simp [setValAt]⟩
    ?_
  rintro ⟨l, g, m, stk⟩ ⟨rfl, rfl, rfl, ⟨p, hl0⟩, hl1⟩
  have hExit : ∀ l' : Nat → Val, (∃ p' : UInt32, l' 0 = .i32 p') →
      TypedPWP tenv [.localGet 0, .globalSet NdjGlobal.pos]
        ⟨l', fun i => .i32 (g0 i), m, []⟩
        (fun c st' =>
          (c = .normal ∨ c = .ret) ∧ st'.stack = [] ∧ st'.mem = m ∧
          ∃ pos' : UInt32, st'.globals = setValAt (fun i => .i32 (g0 i)) NdjGlobal.pos (.i32 pos')) := by
    rintro l' ⟨p', hl0'⟩
    exact tpwp_localGet hl0' (tpwp_globalSet (tpwp_nil ⟨Or.inl rfl, rfl, rfl, p', rfl⟩))
  unfold verifyNdjSkipWsLoopBody
  refine tpwp_localGet hl0 (tpwp_localGet hl1 (tpwp_i32GeU ?_))
  refine tpwp_brIf (fun _ => hExit l ⟨p, hl0⟩) (fun _ => ?_)
  refine tpwp_localGet hl0 (tpwp_load8U fun b => tpwp_localSet ?_)
  refine tpwp_localGet (v := .i32 b) (by simp [setValAt]) (tpwp_i32Const (tpwp_i32GtU ?_))
  refine tpwp_brIf (fun _ => hExit _ ⟨p, by simp [setValAt]; exact hl0⟩) (fun _ => ?_)
  refine tpwp_i64Const (tpwp_localGet (v := .i32 b) (by simp [setValAt]) (tpwp_i64ExtendI32U (tpwp_i64ShrU ?_)))
  refine tpwp_i64Const (tpwp_i64And (tpwp_i64Eqz ?_))
  refine tpwp_brIf (fun _ => hExit _ ⟨p, by simp [setValAt]; exact hl0⟩) (fun _ => ?_)
  refine tpwp_localGet (v := .i32 p) (by simp [setValAt]; exact hl0) (tpwp_i32Const (tpwp_i32Add (tpwp_localSet ?_)))
  exact tpwp_br ⟨rfl, rfl, rfl, ⟨p + 1, by simp [setValAt]⟩, by simp [setValAt]; exact hl1⟩

/-- **Real-Bytecode `TypedEval` Soundness for Scalar `$ndj_skip_ws` (`GeneratedVerify.spec_305`)**:
    In ANY `TypedModuleEnv`, executing `GeneratedVerify.spec_305.rawBytes`:
    1. Returns `[]`,
    2. Leaves memory completely untouched (`m' = m0`),
    3. Modifies AT MOST global `NdjGlobal.pos` (setting it to some `.i32 pos'`), preserving all
       other globals (including `NdjGlobal.endPos` and all kernel arena globals)! -/
theorem verify_ndj_skip_ws_typedExecRaw_sound (tenv : TypedModuleEnv) (fuel : Nat)
    (g0 : Nat → UInt32) (m0 : ByteMem)
    (res : List Val) (g' : Nat → Val) (m' : ByteMem)
    (hExec : typedExecRaw tenv fuel GeneratedVerify.spec_305.rawBytes [] (fun i => .i32 (g0 i)) m0 =
      some (res, g', m')) :
    res = [] ∧ m' = m0 ∧
    ∃ pos' : UInt32, g' = setValAt (fun i => .i32 (g0 i)) NdjGlobal.pos (.i32 pos') := by
  unfold typedExecRaw at hExec
  rw [decode_verify_ndj_skip_ws] at hExec
  dsimp only at hExec
  cases hev : typedEvalInstrs tenv fuel verifyNdjSkipWsTInstrs
      ⟨initTypedLocals [] [.i32, .i32, .i32], fun i => .i32 (g0 i), m0, []⟩ with
  | trap _ => rw [hev] at hExec; cases hExec
  | ok c st' =>
    rw [hev] at hExec
    obtain ⟨_, hstk, hm, pos', hg⟩ := verify_ndj_skip_ws_tpwp tenv g0 m0 fuel c st' hev
    cases c with
    | normal | ret =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hExec
      rcases hExec with ⟨rfl, rfl, rfl⟩
      exact ⟨hstk, hm, pos', hg⟩
    | br _ => simp at hExec

/-- Corollary: Scalar `$ndj_skip_ws` (`GeneratedVerify.spec_305`) preserves both
    `CanariesIntact` and `Proofs.VerticalCore.ArenaValid` directly under `TypedEval`! -/
theorem verify_ndj_skip_ws_preserves_canaries_arena (tenv : TypedModuleEnv) (fuel : Nat)
    (g0 : Nat → UInt32) (m0 : ByteMem) (venv : VEnv) (vlctx : VLctx)
    (hCan : CanariesIntact ⟨initLocals [], g0, m0, []⟩)
    (hArena : Nonempty (ArenaValid m0 g0 venv vlctx))
    (res : List Val) (g' : Nat → Val) (m' : ByteMem)
    (hExec : typedExecRaw tenv fuel GeneratedVerify.spec_305.rawBytes [] (fun i => .i32 (g0 i)) m0 =
      some (res, g', m')) :
    ∃ pos' : UInt32,
      res = [] ∧ m' = m0 ∧
      g' = setValAt (fun i => .i32 (g0 i)) NdjGlobal.pos (.i32 pos') ∧
      CanariesIntact ⟨initLocals [], setAt g0 NdjGlobal.pos pos', m', []⟩ ∧
      Nonempty (ArenaValid m' (setAt g0 NdjGlobal.pos pos') venv vlctx) := by
  obtain ⟨hres, hm, pos', hg⟩ := verify_ndj_skip_ws_typedExecRaw_sound tenv fuel g0 m0 res g' m' hExec
  have hMod : Modifies NdjWriteRegion NdjGlobals
      ⟨initLocals [], g0, m0, []⟩ ⟨initLocals [], setAt g0 NdjGlobal.pos pos', m', []⟩ := by
    rw [hm]
    refine ⟨rfl, fun _ _ => rfl, fun i hi => ?_⟩
    have hne : i ≠ NdjGlobal.pos := fun h => by subst h; exact hi ⟨by decide, by decide⟩
    simp [setAt, beq_false_of_ne hne]
  obtain ⟨A⟩ := hArena
  exact ⟨pos', hres, hm, hg, canariesIntact_of_modifies_ndj hMod hCan,
         ⟨arenaValid_of_modifies_ndj hMod A⟩⟩

end Proofs.NdjsonEntry
