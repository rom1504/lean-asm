import Proofs.NdjsonEntry.VerifySkipWs
import Proofs.NdjsonEntry.ScalarLexer

/-!
  `Proofs.NdjsonEntry.VerifyReadString` — Wave 27 Track B3: Real-Bytecode `PWP`
  Soundness & Frame Preservation for Scalar `$ndj_read_string`
  (`GeneratedVerify.spec_311`, 753 B) on `GeneratedVerify.verifyKernelEnv`.

  Unlike `allKernelEnv` (where `$ndj_read_string` uses `v128` SIMD in its fast-path
  string scan loop), `VERIFY_PROFILE=1` (`GeneratedVerify.verifyKernelEnv`) compiles
  `$ndj_read_string` to a 100% scalar 2-phase JSON string parser:
  - Phase 1: zero-copy scan loop (`[pos, end)`) for `"` / `\` / control chars.
  - Phase 2: copies prefix to UTF-8 scratch `[0x40C00000, 0x41400000)` (`⊆ NdjScratchRegion`)
    and decodes escapes (`\uXXXX` surrogate pairs via `$ndj_hex4` + `$ndj_emit_utf8`,
    and `\" \\ \/ \b \f \n \r \t`).

  Proves directly on real `GeneratedVerify.spec_311`:
  1. `ndj_emit_utf8_bounds_pwp`: strengthens `$ndj_emit_utf8` (`spec_310`) via `SymExecPost`
     to track `0x40C00000 ≤ dst ≤ 0x41400000` across every UTF-8 branch.
  2. `decode_verify_ndj_read_string`: exact `rfl`-decoded body of `GeneratedVerify.spec_311`.
  3. `verify_ndj_read_string_pwp`: real-bytecode `PWP` establishing
     `Modifies NdjWriteRegion NdjGlobals`, `endPos` preservation, and single-`UInt32` return!
-/

namespace Proofs.NdjsonEntry

open Wasm Wasm.Hoare Wasm.VCG Wasm.SymExecPost Kernel Spec Generated.Vertical GeneratedVerify Proofs.VerticalCore

-- =============================================================================
-- 1. Strengthened `$ndj_emit_utf8` (`spec_310`) Bounds + Frame via `SymExecPost`
-- =============================================================================

private def emitEmptyEnv : ModuleEnv := fun _ => none

private def isEmitDstOff (off : UInt32) : SVal → Bool
  | .param 0 => off.toNat < 4
  | .binop .add (.param 0) (.const k) => off == 0 && k.toNat < 4
  | _ => false

private def isEmitWrite : SWrite → Bool
  | .w8 a off _ => isEmitDstOff off a
  | .w32 _ _ _ => false

private def isEmitRetOk : SVal → Bool
  | .const k => k == 0
  | .binop .add (.param 0) (.const k) => 1 ≤ k.toNat && k.toNat ≤ 4
  | _ => false

private def checkEmitUtf8Bounds (branches : List SState) : Bool :=
  branches.all (fun ss =>
    ss.globals.isEmpty &&
    match ss.stack with
    | [rv] => isEmitRetOk rv && ss.writes.all isEmitWrite &&
      (rv == .const 0 || ss.conds.any (fun (c, b) =>
        b == false && c == .binop .gtU (.binop .add (.param 0) (.const 4)) (.const 0x41400000)))
    | _ => false)

set_option maxRecDepth 2048 in
private theorem sym_ndj_emit_utf8_bounds_ok :
    (symExecSpec emitEmptyEnv 120 Generated.All.spec_310).map checkEmitUtf8Bounds = some true := rfl

private theorem memSat_emitWrites {dst cp : UInt32} {g0 m0}
    (hLo : 0x40C00000 ≤ dst.toNat) (hHi : dst.toNat ≤ 0x41400000) :
    ∀ {ws m'}, ws.all isEmitWrite = true → MemSat (initLocals [dst, cp]) g0 m0 ws m' →
      Modifies NdjWriteRegion NdjGlobals ⟨initLocals [dst, cp], g0, m0, []⟩ ⟨initLocals [dst, cp], g0, m', []⟩
  | [], _, _, hm => by rw [hm]; exact Modifies.refl _ _ _
  | .w32 _ _ _ :: _, _, hw, _ => by simp [isEmitWrite] at hw
  | .w8 sv off v :: ws, m', hw, hm => by
    simp only [List.all_cons, Bool.and_eq_true] at hw
    obtain ⟨hw1, hws⟩ := hw
    obtain ⟨m1, va, vv, ea, hm1, hva, _, hea, hst⟩ := hm
    have heaIn : 0x3C000000 ≤ ea.toNat ∧ ea.toNat < 0x41FFFFF0 := by
      cases sv with
      | param i =>
        cases i with
        | zero =>
          simp only [isEmitWrite, isEmitDstOff, decide_eq_true_eq] at hw1
          simp only [SVal.sat, initLocals] at hva; subst hva
          simp only [effectiveAddr] at hea; split at hea <;> simp at hea; subst hea
          have hadd : (off + va).toNat = off.toNat + va.toNat := by
            rw [UInt32.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
          omega
        | succ _ => simp [isEmitWrite, isEmitDstOff] at hw1
      | binop op a b =>
        simp only [isEmitWrite, isEmitDstOff] at hw1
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
        simp [isEmitWrite, isEmitDstOff] at hw1
    exact Modifies.trans (memSat_emitWrites hLo hHi hws hm1)
      (Modifies.store8 hst (Or.inr (Or.inl heaIn)))

private theorem condsSat_mem {l0 g0 m0} :
    ∀ {cs c b}, CondsSat l0 g0 m0 cs → (c, b) ∈ cs → ∃ cv, c.sat l0 g0 m0 cv ∧ (cv != 0) = b
  | [], _, _, _, hm => nomatch hm
  | (c1, b1) :: rest, c, b, ⟨⟨cv, hcv, hcb⟩, hrest⟩, hm => by
    simp only [List.mem_cons, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | hm'
    · exact ⟨cv, hcv, hcb⟩
    · exact condsSat_mem hrest hm'

/-- Strengthened real-bytecode `PWP` for `$ndj_emit_utf8` (`spec_310`): requires only
    `0x40C00000 ≤ dst ≤ 0x41400000` and guarantees returned pointer is `0` or stays in
    `[0x40C00000, 0x41400000]`. -/
theorem ndj_emit_utf8_bounds_pwp (env : ModuleEnv) :
    ∃ body, Decode.decodeBody Generated.All.spec_310.rawBytes = some body ∧
      ∀ (dst cp : UInt32) (g0 : Nat → UInt32) (m0 : ByteMem),
        0x40C00000 ≤ dst.toNat → dst.toNat ≤ 0x41400000 →
        PWP env body.instrs { locals := initLocals [dst, cp], globals := g0, mem := m0, stack := [] }
          (FuncPost (fun st' =>
            (∃ v : UInt32, st'.stack = [v] ∧ (v = 0 ∨ (0x40C00000 ≤ v.toNat ∧ v.toNat ≤ 0x41400000))) ∧
            st'.globals = g0 ∧
            Modifies NdjWriteRegion NdjGlobals ⟨initLocals [dst, cp], g0, m0, []⟩ st')) := by
  have hSub : ∀ f s, emitEmptyEnv f = some s → env f = some s := fun _ _ h => by cases h
  cases hSym : symExecSpec emitEmptyEnv 120 Generated.All.spec_310 with
  | none => have := sym_ndj_emit_utf8_bounds_ok; rw [hSym] at this; cases this
  | some branches =>
    have hChk : checkEmitUtf8Bounds branches = true := by
      have := sym_ndj_emit_utf8_bounds_ok; rw [hSym] at this; exact Option.some.inj this
    obtain ⟨body, hdec, hpwp⟩ := symExecSpec_pwp_sound hSub hSym
    refine ⟨body, hdec, fun dst cp g0 m0 hLo hHi =>
      pwp_conseq (hpwp [dst, cp] g0 m0 (by simp [Generated.All.spec_310])) ?_⟩
    intro c st' ⟨hc, ss, hmem, hsat⟩
    rcases st' with ⟨l', g', m', stk'⟩
    have hss := List.all_eq_true.mp hChk ss hmem
    simp only [Bool.and_eq_true] at hss
    rcases hss with ⟨hgl, hrest⟩
    have hgEq : g' = g0 := by
      funext i; have := hsat.2.1 i
      cases hgl' : ss.globals with
      | nil => simp [SState.getGlobal, assocGet, hgl', SVal.sat] at this; exact this
      | cons _ _ => simp [hgl'] at hgl
    cases hstkS : ss.stack with
    | nil => simp [hstkS] at hrest
    | cons rv tl =>
      cases tl with
      | cons _ _ => simp [hstkS] at hrest
      | nil =>
        simp only [hstkS, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hrest
        rcases hrest with ⟨⟨hrv, hwr⟩, hcondOr⟩
        have hstkSat := hsat.2.2.2.1; rw [hstkS] at hstkSat
        cases hstkSat with
        | cons hv hnil =>
          cases hnil
          rename_i v
          have hM := memSat_emitWrites hLo hHi hwr hsat.2.2.1
          have hvOk : v = 0 ∨ (0x40C00000 ≤ v.toNat ∧ v.toNat ≤ 0x41400000) := by
            rcases hcondOr with rfl | hAny
            · simp [SVal.sat] at hv; exact Or.inl hv
            · obtain ⟨⟨cs, bs⟩, hcmem, hcb⟩ := List.any_eq_true.mp hAny
              simp only [Bool.and_eq_true, beq_iff_eq] at hcb
              rcases hcb with ⟨rfl, rfl⟩
              have hcs := condsSat_mem hsat.2.2.2.2 hcmem
              rcases hcs with ⟨cv, hcv, hcv0⟩
              rcases hcv with ⟨v1, v2, hv1, hv2, rfl⟩
              rcases hv1 with ⟨v3, v4, hv3, hv4, rfl⟩
              simp only [SVal.sat, initLocals] at hv2 hv3 hv4
              subst hv2; subst hv3; subst hv4
              have hle : (v3 + 4).toNat ≤ 0x41400000 := by
                simp only [evalSBinOp, boolToU32] at hcv0
                split at hcv0
                · simp at hcv0
                · rename_i hng
                  simp only [decide_eq_true_eq, UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat] at hng
                  omega
              have hdst4 : v3.toNat + 4 ≤ 0x41400000 := by
                have hadd : (v3 + 4).toNat = v3.toNat + 4 := by
                  rw [UInt32.toNat_add]; simp only [UInt32.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
                omega
              cases rv with
              | const k =>
                simp only [isEmitRetOk, beq_iff_eq] at hrv
                subst hrv; simp [SVal.sat] at hv; exact Or.inl hv
              | binop op a b =>
                simp only [isEmitRetOk] at hrv
                cases op <;> try (simp at hrv)
                cases a <;> try (simp at hrv)
                rename_i i; cases i <;> try (simp at hrv)
                cases b with
                | const k =>
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hrv
                  rcases hv with ⟨va, vb, hva, hvb, rfl⟩
                  simp only [SVal.sat, initLocals] at hva hvb; subst hva; subst hvb
                  have hadd : (va + vb).toNat = va.toNat + vb.toNat := by
                    rw [UInt32.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
                  exact Or.inr ⟨by simp [evalSBinOp]; omega, by simp [evalSBinOp]; omega⟩
                | _ => simp at hrv
              | param _ | initGlobal _ | eqz _ | load32 _ _ | load8U _ _ | any =>
                simp [isEmitRetOk] at hrv
          exact ⟨hc, ⟨v, rfl, hvOk⟩, hgEq, hM.1, hM.2.1, fun _ _ => by rw [hgEq]⟩

-- =============================================================================
-- 2. Modular Decoded Body of Scalar `$ndj_read_string` (`spec_311`, 753 B)
-- =============================================================================

private def readStrUnicodeBranch : List Instr :=
  [ .localGet 0, .call FuncId.ndj_hex4, .localSet 6,
    .localGet 6, .i32Const 4294967295, .i32Eq,
    .ifElse .empty [.i32Const 218, .call FuncId.ndj_err, .ret] [],
    .localGet 0, .i32Const 4, .i32Add, .localSet 0,
    .localGet 6, .i32Const 55296, .i32GeU, .localGet 6, .i32Const 56319, .i32LeU, .i32And,
    .ifElse .empty
      [ .localGet 0, .i32Const 6, .i32Add, .localGet 1, .i32LeU,
        .ifElse .empty
          [ .localGet 0, .i32Load8U 0 0, .i32Const 92, .i32Eq,
            .localGet 0, .i32Const 1, .i32Add, .i32Load8U 0 0, .i32Const 117, .i32Eq, .i32And,
            .ifElse .empty
              [ .localGet 0, .i32Const 2, .i32Add, .call FuncId.ndj_hex4, .localSet 7,
                .localGet 7, .i32Const 56320, .i32GeU, .localGet 7, .i32Const 57343, .i32LeU, .i32And,
                .ifElse .empty
                  [ .i32Const 65536, .localGet 6, .i32Const 55296, .i32Sub, .i32Const 10, .i32Shl,
                    .localGet 7, .i32Const 56320, .i32Sub, .i32Or, .i32Add, .localSet 6,
                    .localGet 0, .i32Const 6, .i32Add, .localSet 0 ] [] ] [] ] [] ] [],
    .localGet 4, .localGet 6, .call FuncId.ndj_emit_utf8, .localSet 4,
    .localGet 4, .i32Eqz,
    .ifElse .empty [.i32Const 219, .call FuncId.ndj_err, .ret] [],
    .br 2 ]

private def readStrSimpleEscBranch : List Instr :=
  [ .localGet 4, .i32Const 1094713344, .i32GeU,
    .ifElse .empty [.i32Const 220, .call FuncId.ndj_err, .ret] [],
    .localGet 3, .i32Const 34, .i32Eq,
    .ifElse .empty [.localGet 4, .i32Const 34, .i32Store8 0 0]
      [ .localGet 3, .i32Const 92, .i32Eq,
        .ifElse .empty [.localGet 4, .i32Const 92, .i32Store8 0 0]
          [ .localGet 3, .i32Const 47, .i32Eq,
            .ifElse .empty [.localGet 4, .i32Const 47, .i32Store8 0 0]
              [ .localGet 3, .i32Const 98, .i32Eq,
                .ifElse .empty [.localGet 4, .i32Const 8, .i32Store8 0 0]
                  [ .localGet 3, .i32Const 102, .i32Eq,
                    .ifElse .empty [.localGet 4, .i32Const 12, .i32Store8 0 0]
                      [ .localGet 3, .i32Const 110, .i32Eq,
                        .ifElse .empty [.localGet 4, .i32Const 10, .i32Store8 0 0]
                          [ .localGet 3, .i32Const 114, .i32Eq,
                            .ifElse .empty [.localGet 4, .i32Const 13, .i32Store8 0 0]
                              [ .localGet 3, .i32Const 116, .i32Eq,
                                .ifElse .empty [.localGet 4, .i32Const 9, .i32Store8 0 0]
                                  [.i32Const 221, .call FuncId.ndj_err, .ret] ] ] ] ] ] ] ],
    .localGet 4, .i32Const 1, .i32Add, .localSet 4,
    .br 1 ]

private def readStrEscLoopBody : List Instr :=
  [ .localGet 0, .localGet 1, .i32GeU,
    .ifElse .empty [.i32Const 216, .call FuncId.ndj_err, .ret] [],
    .localGet 0, .i32Load8U 0 0, .localSet 3,
    .localGet 3, .i32Const 34, .i32Eq,
    .ifElse .empty
      [ .i32Const 1086324736, .globalSet NdjGlobal.strPtr,
        .localGet 4, .i32Const 1086324736, .i32Sub, .globalSet NdjGlobal.strLen,
        .localGet 0, .i32Const 1, .i32Add, .globalSet NdjGlobal.pos,
        .i32Const 1, .ret ] [],
    .localGet 3, .i32Const 92, .i32Eq,
    .ifElse .empty
      ([ .localGet 0, .i32Const 1, .i32Add, .localSet 0,
         .localGet 0, .localGet 1, .i32GeU,
         .ifElse .empty [.i32Const 217, .call FuncId.ndj_err, .ret] [],
         .localGet 0, .i32Load8U 0 0, .localSet 3,
         .localGet 0, .i32Const 1, .i32Add, .localSet 0,
         .localGet 3, .i32Const 117, .i32Eq,
         .ifElse .empty readStrUnicodeBranch [] ] ++ readStrSimpleEscBranch)
      [],
    .localGet 3, .i32Const 32, .i32LtU,
    .ifElse .empty [.i32Const 216, .call FuncId.ndj_err, .ret] [],
    .localGet 4, .i32Const 1094713344, .i32GeU,
    .ifElse .empty [.i32Const 222, .call FuncId.ndj_err, .ret] [],
    .localGet 4, .localGet 3, .i32Store8 0 0,
    .localGet 4, .i32Const 1, .i32Add, .localSet 4,
    .localGet 0, .i32Const 1, .i32Add, .localSet 0,
    .br 0 ]

private def readStrPhase2 : List Instr :=
  [ .localGet 0, .localGet 2, .i32Sub, .localSet 5,
    .localGet 5, .i32Const 8388592, .i32GtU,
    .ifElse .empty [.i32Const 215, .call FuncId.ndj_err, .ret] [],
    .localGet 5,
    .ifElse .empty [.i32Const 1086324736, .localGet 2, .localGet 5, .memoryCopy] [],
    .i32Const 1086324736, .localGet 5, .i32Add, .localSet 4,
    .loop .empty readStrEscLoopBody,
    .i32Const 0 ]

private def readStrScanAndPhase2 : List Instr :=
  [ .localGet 3, .i32Const 34, .i32Ne,
    .ifElse .empty [.i32Const 213, .call FuncId.ndj_err, .ret] [],
    .localGet 0, .i32Const 1, .i32Add, .localSet 0,
    .localGet 0, .localSet 2,
    .block .empty
      [ .loop .empty
          [ .localGet 0, .localGet 1, .i32GeU,
            .ifElse .empty [.i32Const 214, .call FuncId.ndj_err, .ret] [],
            .localGet 0, .i32Load8U 0 0, .localSet 3,
            .localGet 3, .i32Const 34, .i32Eq,
            .ifElse .empty
              [ .localGet 2, .globalSet NdjGlobal.strPtr,
                .localGet 0, .localGet 2, .i32Sub, .globalSet NdjGlobal.strLen,
                .localGet 0, .i32Const 1, .i32Add, .globalSet NdjGlobal.pos,
                .i32Const 1, .ret ] [],
            .localGet 3, .i32Const 92, .i32Eq, .brIf 1,
            .localGet 3, .i32Const 32, .i32LtU,
            .ifElse .empty [.i32Const 214, .call FuncId.ndj_err, .ret] [],
            .localGet 0, .i32Const 1, .i32Add, .localSet 0,
            .br 0 ] ] ] ++ readStrPhase2

/-- Exact decoded `Wasm.Instr` body of scalar `$ndj_read_string` (`GeneratedVerify.spec_311`). -/
def verifyNdjReadStringInstrs : List Instr :=
  [ .globalGet NdjGlobal.pos, .localSet 0,
    .globalGet NdjGlobal.endPos, .localSet 1,
    .localGet 0, .localGet 1, .i32GeU,
    .ifElse .empty [.i32Const 212, .call FuncId.ndj_err, .ret] [],
    .localGet 0, .i32Load8U 0 0, .localSet 3,
    .localGet 3, .i32Const 32, .i32LeU,
    .ifElse .empty
      [ .call FuncId.ndj_skip_ws,
        .globalGet NdjGlobal.pos, .localSet 0,
        .localGet 0, .localGet 1, .i32GeU,
        .ifElse .empty [.i32Const 212, .call FuncId.ndj_err, .ret] [],
        .localGet 0, .i32Load8U 0 0, .localSet 3 ] [] ] ++ readStrScanAndPhase2

set_option maxRecDepth 8192 in
theorem decode_verify_ndj_read_string :
    Decode.decodeBody GeneratedVerify.spec_311.rawBytes =
      some ⟨8, verifyNdjReadStringInstrs⟩ := rfl

-- =============================================================================
-- 3. Modular `PWP` Proof for Scalar `$ndj_read_string` (`spec_311`, 753 B)
-- =============================================================================

private abbrev ReadStrPost (st0 : ByteState) : CtrlPred :=
  FuncPost (fun st' =>
    Modifies NdjWriteRegion NdjGlobals st0 st' ∧
    st'.globals NdjGlobal.endPos = st0.globals NdjGlobal.endPos ∧
    ∃ v : UInt32, st'.stack = [v])

private theorem mod_ndj_g {l1 l2 : Nat → UInt32} {g : Nat → UInt32} {m : ByteMem}
    {stk1 stk2 : List UInt32} {idx : Nat} {v : UInt32} (hIdx : NdjGlobals idx) :
    Modifies NdjWriteRegion NdjGlobals ⟨l1, g, m, stk1⟩ ⟨l2, setAt g idx v, m, stk2⟩ := by
  refine ⟨rfl, fun _ _ => rfl, fun i hi => ?_⟩
  have hne : i ≠ idx := fun h => by subst h; exact hi hIdx
  simp [setAt, beq_false_of_ne hne]

private theorem mod_ndj_3g {l1 l2 : Nat → UInt32} {g : Nat → UInt32} {m : ByteMem}
    {stk1 stk2 : List UInt32} {v1 v2 v3 : UInt32} :
    Modifies NdjWriteRegion NdjGlobals ⟨l1, g, m, stk1⟩
      ⟨l2, setAt (setAt (setAt g NdjGlobal.strPtr v1) NdjGlobal.strLen v2) NdjGlobal.pos v3, m, stk2⟩ := by
  refine ⟨rfl, fun _ _ => rfl, fun i hi => ?_⟩
  have h1 : i ≠ NdjGlobal.pos := fun h => by subst h; exact hi ⟨by decide, by decide⟩
  have h2 : i ≠ NdjGlobal.strLen := fun h => by subst h; exact hi ⟨by decide, by decide⟩
  have h3 : i ≠ NdjGlobal.strPtr := fun h => by subst h; exact hi ⟨by decide, by decide⟩
  simp [setAt, beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3]

private theorem u32_lt_of_decide_le_false {a b : UInt32} (h : decide (b ≤ a) = false) :
    a.toNat < b.toNat := by
  have hnl : ¬(b ≤ a) := of_decide_eq_false h
  rw [UInt32.le_iff_toNat_le] at hnl
  omega

private theorem u32_le_of_decide_lt_false {a b : UInt32} (h : decide (b < a) = false) :
    a.toNat ≤ b.toNat := by
  have hnl : ¬(b < a) := of_decide_eq_false h
  rw [UInt32.lt_iff_toNat_lt] at hnl
  omega

private theorem readStr_simpleEsc_pwp (env : ModuleEnv)
    (hSetErr : env FuncId.set_error = some Generated.All.spec_4)
    (hErr : env FuncId.ndj_err = some Generated.All.spec_295)
    (st0 : ByteState) (Q : CtrlPred)
    (hRet : ∀ s', Modifies NdjWriteRegion NdjGlobals st0 s' →
      s'.globals NdjGlobal.endPos = st0.globals NdjGlobal.endPos → (∃ v, s'.stack = [v]) → Q .ret s')
    (hBr1 : ∀ s', Modifies NdjWriteRegion NdjGlobals st0 s' →
      s'.globals NdjGlobal.endPos = st0.globals NdjGlobal.endPos →
      0x40C00000 ≤ (s'.locals 4).toNat ∧ (s'.locals 4).toNat ≤ 0x41400000 →
      s'.stack = [] → Q (.br 1) s')
    (l g : Nat → UInt32) (m : ByteMem)
    (hM : Modifies NdjWriteRegion NdjGlobals st0 ⟨l, g, m, []⟩)
    (hE : g NdjGlobal.endPos = st0.globals NdjGlobal.endPos)
    (hLo : 0x40C00000 ≤ (l 4).toNat) :
    PWP env readStrSimpleEscBranch ⟨l, g, m, []⟩ Q := by
  obtain ⟨errBody, hErrDec, hErrPwp⟩ := ndj_err_pwp env hSetErr
  have hStoreBr : ∀ (b : UInt32) (m' : ByteMem),
      decide ((1094713344 : UInt32) ≤ l 4) = false →
      m.store8 (l 4) b = some m' →
      Q (.br 1) ⟨setAt l 4 (l 4 + 1), g, m', []⟩ := by
    intro b m' hlt hst
    have hLt : (l 4).toNat < 0x41400000 := by
      have := u32_lt_of_decide_le_false hlt; simpa only [UInt32.toNat_ofNat] using this
    have hM' : Modifies NdjWriteRegion NdjGlobals st0 ⟨setAt l 4 (l 4 + 1), g, m', []⟩ :=
      Modifies.trans hM (Modifies.store8 hst (Or.inr (Or.inl ⟨by omega, by omega⟩)))
    have hAdd : (l 4 + 1).toNat = (l 4).toNat + 1 := by
      rw [UInt32.toNat_add]; simp only [UInt32.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    exact hBr1 _ hM' hE ⟨by simp [setAt]; omega, by simp [setAt]; omega⟩ rfl
  unfold readStrSimpleEscBranch
  pwp_vcg
  · refine Wasm.Hoare.pwp_call hErr hErrDec (by rfl) (hErrPwp 220 g m) ?_
    intro r ⟨hStk, hG, hMod⟩ retVals hTake
    rw [hStk] at hTake; simp [takeResults, Generated.All.spec_295] at hTake; subst hTake
    pwp_vcg; exact hRet _ (Modifies.trans hM hMod) (by rw [hG]; exact hE) ⟨0, rfl⟩
  · exact hStoreBr _ _ (by assumption) (by assumption)
  · exact hStoreBr _ _ (by assumption) (by assumption)
  · exact hStoreBr _ _ (by assumption) (by assumption)
  · exact hStoreBr _ _ (by assumption) (by assumption)
  · exact hStoreBr _ _ (by assumption) (by assumption)
  · exact hStoreBr _ _ (by assumption) (by assumption)
  · exact hStoreBr _ _ (by assumption) (by assumption)
  · exact hStoreBr _ _ (by assumption) (by assumption)
  · refine Wasm.Hoare.pwp_call hErr hErrDec (by rfl) (hErrPwp 221 g m) ?_
    intro r ⟨hStk, hG, hMod⟩ retVals hTake
    rw [hStk] at hTake; simp [takeResults, Generated.All.spec_295] at hTake; subst hTake
    pwp_vcg; exact hRet _ (Modifies.trans hM hMod) (by rw [hG]; exact hE) ⟨0, rfl⟩

private theorem readStr_unicode_pwp (env : ModuleEnv)
    (hSetErr : env FuncId.set_error = some Generated.All.spec_4)
    (hErr : env FuncId.ndj_err = some Generated.All.spec_295)
    {spec309 spec310 : FuncSpec}
    (hHex4 : env FuncId.ndj_hex4 = some spec309)
    (hnp309 : spec309.numParams = 1) (hnr309 : spec309.numResults = 1)
    (hdec309 : Decode.decodeBody spec309.rawBytes = some ⟨4, ndjHex4Instrs⟩)
    (hEmit : env FuncId.ndj_emit_utf8 = some spec310)
    (hnp310 : spec310.numParams = 2) (hnr310 : spec310.numResults = 1)
    (hEmitBody : ∃ emitBody, Decode.decodeBody spec310.rawBytes = some emitBody ∧
      ∀ (dst cp : UInt32) (g0 : Nat → UInt32) (m0 : ByteMem),
        0x40C00000 ≤ dst.toNat → dst.toNat ≤ 0x41400000 →
        PWP env emitBody.instrs { locals := initLocals [dst, cp], globals := g0, mem := m0, stack := [] }
          (FuncPost (fun st' =>
            (∃ v : UInt32, st'.stack = [v] ∧ (v = 0 ∨ (0x40C00000 ≤ v.toNat ∧ v.toNat ≤ 0x41400000))) ∧
            st'.globals = g0 ∧
            Modifies NdjWriteRegion NdjGlobals ⟨initLocals [dst, cp], g0, m0, []⟩ st')))
    (st0 : ByteState) (Q : CtrlPred)
    (hRet : ∀ s', Modifies NdjWriteRegion NdjGlobals st0 s' →
      s'.globals NdjGlobal.endPos = st0.globals NdjGlobal.endPos → (∃ v, s'.stack = [v]) → Q .ret s')
    (hBr2 : ∀ s', Modifies NdjWriteRegion NdjGlobals st0 s' →
      s'.globals NdjGlobal.endPos = st0.globals NdjGlobal.endPos →
      0x40C00000 ≤ (s'.locals 4).toNat ∧ (s'.locals 4).toNat ≤ 0x41400000 →
      s'.stack = [] → Q (.br 2) s')
    (l g : Nat → UInt32) (m : ByteMem)
    (hM : Modifies NdjWriteRegion NdjGlobals st0 ⟨l, g, m, []⟩)
    (hE : g NdjGlobal.endPos = st0.globals NdjGlobal.endPos)
    (hLo : 0x40C00000 ≤ (l 4).toNat) (hHi : (l 4).toNat ≤ 0x41400000) :
    PWP env readStrUnicodeBranch ⟨l, g, m, []⟩ Q := by
  obtain ⟨errBody, hErrDec, hErrPwp⟩ := ndj_err_pwp env hSetErr
  obtain ⟨emitBody, hEmitDec, hEmitPwp⟩ := hEmitBody
  have hEmitTail : ∀ (l1 : Nat → UInt32) (cp : UInt32),
      PWP env
        [ .call FuncId.ndj_emit_utf8, .localSet 4,
          .localGet 4, .i32Eqz,
          .ifElse .empty [.i32Const 219, .call FuncId.ndj_err, .ret] [], .br 2 ]
        ⟨l1, g, m, [cp, l 4]⟩ Q := by
    intro l1 cp
    refine Wasm.Hoare.pwp_call hEmit hEmitDec (by rw [hnp310]; rfl)
      (hEmitPwp (l 4) cp g m hLo hHi) ?_
    intro rE ⟨⟨vE, hStkE, hvOk⟩, hGE, hModE⟩ retValsE hTakeE
    rw [hStkE, hnr310] at hTakeE; simp [takeResults] at hTakeE; subst hTakeE
    have hME' := Modifies.trans hM hModE
    have hEE' : rE.globals NdjGlobal.endPos = st0.globals NdjGlobal.endPos := by rw [hGE]; exact hE
    pwp_vcg
    · refine Wasm.Hoare.pwp_call hErr hErrDec (by rfl) (hErrPwp 219 rE.globals rE.mem) ?_
      intro r2 ⟨hStk2, hG2, hMod2⟩ retVals2 hTake2
      rw [hStk2] at hTake2; simp [takeResults, Generated.All.spec_295] at hTake2; subst hTake2
      pwp_vcg; exact hRet _ (Modifies.trans hME' hMod2) (by rw [hG2]; exact hEE') ⟨0, rfl⟩
    · rename_i hne0
      have hvNe : vE ≠ 0 := fun h0 => by subst h0; simp at hne0
      rcases hvOk with h0 | hB
      · exact absurd h0 hvNe
      · exact hBr2 _ hME' hEE' (by simp [setAt]; exact hB) rfl
  unfold readStrUnicodeBranch
  pwp_vcg
  refine Wasm.Hoare.pwp_call hHex4 hdec309 (by rw [hnp309]; rfl) (ndj_hex4_pwp env (l 0) g m) ?_
  intro r1 ⟨hm1, hg1, _, v1, hStk1⟩ retVals1 hTake1
  rw [hStk1, hnr309] at hTake1; simp [takeResults] at hTake1; subst hTake1
  rw [hm1, hg1]
  pwp_vcg
  · refine Wasm.Hoare.pwp_call hErr hErrDec (by rfl) (hErrPwp 218 g m) ?_
    intro r2 ⟨hStk2, hG2, hMod2⟩ retVals2 hTake2
    rw [hStk2] at hTake2; simp [takeResults, Generated.All.spec_295] at hTake2; subst hTake2
    pwp_vcg; exact hRet _ (Modifies.trans hM hMod2) (by rw [hG2]; exact hE) ⟨0, rfl⟩
  · refine Wasm.Hoare.pwp_call hHex4 hdec309 (by rw [hnp309]; rfl) (ndj_hex4_pwp env _ g m) ?_
    intro r2 ⟨hm2, hg2, _, v2, hStk2⟩ retVals2 hTake2
    rw [hStk2, hnr309] at hTake2; simp [takeResults] at hTake2; subst hTake2
    rw [hm2, hg2]
    pwp_vcg
    · exact hEmitTail _ _
    · exact hEmitTail _ _
  · exact hEmitTail _ _
  · exact hEmitTail _ _
  · exact hEmitTail _ _

private theorem readStr_phase2_pwp (env : ModuleEnv)
    (hSetErr : env FuncId.set_error = some Generated.All.spec_4)
    (hErr : env FuncId.ndj_err = some Generated.All.spec_295)
    (hHex4 : env FuncId.ndj_hex4 = some Generated.All.spec_309)
    (hEmit : env FuncId.ndj_emit_utf8 = some Generated.All.spec_310)
    (st0 : ByteState) (l g : Nat → UInt32) (m : ByteMem)
    (hMod0 : Modifies NdjWriteRegion NdjGlobals st0 ⟨l, g, m, []⟩)
    (hEnd0 : g NdjGlobal.endPos = st0.globals NdjGlobal.endPos) :
    PWP env readStrPhase2 ⟨l, g, m, []⟩ (ReadStrPost st0) := by
  obtain ⟨errBody, hErrDec, hErrPwp⟩ := ndj_err_pwp env hSetErr
  have hEscLoop : ∀ (l1 : Nat → UInt32) (m1 : ByteMem),
      Modifies NdjWriteRegion NdjGlobals st0 ⟨l1, g, m1, []⟩ →
      0x40C00000 ≤ (l1 4).toNat → (l1 4).toNat ≤ 0x41400000 →
      PWP env [.loop .empty readStrEscLoopBody, .i32Const 0] ⟨l1, g, m1, []⟩ (ReadStrPost st0) := by
    intro l1 m1 hM1 hLo1 hHi1
    unfold ReadStrPost FuncPost
    pwp_loop (fun s => Modifies NdjWriteRegion NdjGlobals st0 s ∧
        s.globals NdjGlobal.endPos = st0.globals NdjGlobal.endPos ∧
        0x40C00000 ≤ (s.locals 4).toNat ∧ (s.locals 4).toNat ≤ 0x41400000 ∧ s.stack = [])
    · exact ⟨hM1, hEnd0, hLo1, hHi1, rfl⟩
    · rintro ⟨l2, g2, m2, stk2⟩ ⟨hML, hEL, hLoL, hHiL, rfl⟩
      unfold readStrEscLoopBody
      simp only [List.cons_append, List.nil_append]
      pwp_vcg
      · refine Wasm.Hoare.pwp_call hErr hErrDec (by rfl) (hErrPwp 216 g2 m2) ?_
        intro r ⟨hStk, hG, hMod⟩ retVals hTake
        rw [hStk] at hTake; simp [takeResults, Generated.All.spec_295] at hTake; subst hTake
        pwp_vcg; exact ⟨Modifies.trans hML hMod, by rw [hG]; exact hEL, _, rfl⟩
      · exact ⟨Modifies.trans hML mod_ndj_3g, hEL, _, rfl⟩
      · refine Wasm.Hoare.pwp_call hErr hErrDec (by rfl) (hErrPwp 217 g2 m2) ?_
        intro r ⟨hStk, hG, hMod⟩ retVals hTake
        rw [hStk] at hTake; simp [takeResults, Generated.All.spec_295] at hTake; subst hTake
        pwp_vcg; exact ⟨Modifies.trans hML hMod, by rw [hG]; exact hEL, _, rfl⟩
      · exact readStr_unicode_pwp env hSetErr hErr hHex4 rfl rfl decode_ndj_hex4 hEmit rfl rfl
          (ndj_emit_utf8_bounds_pwp env) st0 _
          (fun _ hM hE hS => ⟨hM, hE, hS⟩)
          (fun _ hM hE hB hS => ⟨hM, hE, hB.1, hB.2, hS⟩)
          _ g2 m2 hML hEL (by simp [setAt]; exact hLoL) (by simp [setAt]; exact hHiL)
      · exact readStr_simpleEsc_pwp env hSetErr hErr st0 _
          (fun _ hM hE hS => ⟨hM, hE, hS⟩)
          (fun _ hM hE hB hS => ⟨hM, hE, hB.1, hB.2, hS⟩)
          _ g2 m2 hML hEL (by simp [setAt]; exact hLoL)
      · refine Wasm.Hoare.pwp_call hErr hErrDec (by rfl) (hErrPwp 216 g2 m2) ?_
        intro r ⟨hStk, hG, hMod⟩ retVals hTake
        rw [hStk] at hTake; simp [takeResults, Generated.All.spec_295] at hTake; subst hTake
        pwp_vcg; exact ⟨Modifies.trans hML hMod, by rw [hG]; exact hEL, _, rfl⟩
      · refine Wasm.Hoare.pwp_call hErr hErrDec (by rfl) (hErrPwp 222 g2 m2) ?_
        intro r ⟨hStk, hG, hMod⟩ retVals hTake
        rw [hStk] at hTake; simp [takeResults, Generated.All.spec_295] at hTake; subst hTake
        pwp_vcg; exact ⟨Modifies.trans hML hMod, by rw [hG]; exact hEL, _, rfl⟩
      · rename_i hlt _ m3 hst _
        dsimp only at hLoL hHiL
        have hLt : (l2 4).toNat < 0x41400000 := by
          have := u32_lt_of_decide_le_false hlt; simpa only [UInt32.toNat_ofNat] using this
        have hAdd : (l2 4 + 1).toNat = (l2 4).toNat + 1 := by
          rw [UInt32.toNat_add]; simp only [UInt32.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        exact ⟨Modifies.trans hML (Modifies.store8 hst (Or.inr (Or.inl ⟨by omega, by omega⟩))),
               by omega, by omega⟩
  unfold readStrPhase2 ReadStrPost FuncPost
  pwp_vcg
  · refine Wasm.Hoare.pwp_call hErr hErrDec (by rfl) (hErrPwp 215 g m) ?_
    intro r ⟨hStk, hG, hMod⟩ retVals hTake
    rw [hStk] at hTake; simp [takeResults, Generated.All.spec_295] at hTake; subst hTake
    pwp_vcg; exact ⟨Modifies.trans hMod0 hMod, by rw [hG]; exact hEnd0, _, rfl⟩
  · rename_i hle _ _ _ m1 hcp _
    have hLenLe : (l 0 - l 2).toNat ≤ 8388592 := by
      have := u32_le_of_decide_lt_false hle; simpa only [UInt32.toNat_ofNat] using this
    have hM1 : Modifies NdjWriteRegion NdjGlobals st0 ⟨l, g, m1, []⟩ :=
      Modifies.trans hMod0 (Modifies.copyBytes hcp
        (fun a hlo hhi => Or.inr (Or.inl ⟨by simp only [UInt32.toNat_ofNat] at hlo; omega,
                                          by simp only [UInt32.toNat_ofNat] at hhi; omega⟩)))
    have hAdd : ((1086324736 : UInt32) + (l 0 - l 2)).toNat = 1086324736 + (l 0 - l 2).toNat := by
      rw [UInt32.toNat_add]; simp only [UInt32.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    exact hEscLoop _ m1 ⟨hM1.1, hM1.2.1, hM1.2.2⟩ (by simp [setAt]; omega) (by simp [setAt]; omega)
  · rename_i hle _
    have hLenLe : (l 0 - l 2).toNat ≤ 8388592 := by
      have := u32_le_of_decide_lt_false hle; simpa only [UInt32.toNat_ofNat] using this
    have hAdd : ((1086324736 : UInt32) + (l 0 - l 2)).toNat = 1086324736 + (l 0 - l 2).toNat := by
      rw [UInt32.toNat_add]; simp only [UInt32.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    exact hEscLoop _ m hMod0 (by simp [setAt]; omega) (by simp [setAt]; omega)

private theorem readStr_scan_pwp (env : ModuleEnv)
    (hSetErr : env FuncId.set_error = some Generated.All.spec_4)
    (hErr : env FuncId.ndj_err = some Generated.All.spec_295)
    (hHex4 : env FuncId.ndj_hex4 = some Generated.All.spec_309)
    (hEmit : env FuncId.ndj_emit_utf8 = some Generated.All.spec_310)
    (st0 : ByteState) (l g : Nat → UInt32) (m : ByteMem)
    (hMod0 : Modifies NdjWriteRegion NdjGlobals st0 ⟨l, g, m, []⟩)
    (hEnd0 : g NdjGlobal.endPos = st0.globals NdjGlobal.endPos) :
    PWP env readStrScanAndPhase2 ⟨l, g, m, []⟩ (ReadStrPost st0) := by
  obtain ⟨errBody, hErrDec, hErrPwp⟩ := ndj_err_pwp env hSetErr
  unfold readStrScanAndPhase2 ReadStrPost FuncPost
  simp only [List.cons_append, List.nil_append]
  pwp_vcg
  · refine Wasm.Hoare.pwp_call hErr hErrDec (by rfl) (hErrPwp 213 g m) ?_
    intro r ⟨hStk, hG, hMod⟩ retVals hTake
    rw [hStk] at hTake; simp [takeResults, Generated.All.spec_295] at hTake; subst hTake
    pwp_vcg; exact ⟨Modifies.trans hMod0 hMod, by rw [hG]; exact hEnd0, _, rfl⟩
  · pwp_loop (fun s => s.mem = m ∧ s.globals = g ∧ s.stack = [])
    · exact ⟨rfl, rfl, rfl⟩
    · rintro ⟨l1, g1, m1, stk1⟩ ⟨hm1, hg1, hstk1⟩
      subst hm1; subst hg1; subst hstk1
      pwp_vcg
      · refine Wasm.Hoare.pwp_call hErr hErrDec (by rfl) (hErrPwp 214 g1 m1) ?_
        intro r ⟨hStk, hG, hMod⟩ retVals hTake
        rw [hStk] at hTake; simp [takeResults, Generated.All.spec_295] at hTake; subst hTake
        pwp_vcg; exact ⟨Modifies.trans hMod0 hMod, by rw [hG]; exact hEnd0, _, rfl⟩
      · exact ⟨Modifies.trans hMod0 mod_ndj_3g, hEnd0, _, rfl⟩
      · exact readStr_phase2_pwp env hSetErr hErr hHex4 hEmit st0 _ g1 m1 hMod0 hEnd0
      · refine Wasm.Hoare.pwp_call hErr hErrDec (by rfl) (hErrPwp 214 g1 m1) ?_
        intro r ⟨hStk, hG, hMod⟩ retVals hTake
        rw [hStk] at hTake; simp [takeResults, Generated.All.spec_295] at hTake; subst hTake
        pwp_vcg; exact ⟨Modifies.trans hMod0 hMod, by rw [hG]; exact hEnd0, _, rfl⟩

/-- **Real-Bytecode `PWP` for Scalar `$ndj_read_string` (`GeneratedVerify.spec_311`, 753 B)**:
    Modifies only `NdjWriteRegion`/`NdjGlobals` (UTF-8 scratch `[0x40C00000, 0x41400000)` +
    `ErrorRegion`), preserves `endPos`, and returns a single `UInt32` (`0` or `1`)! -/
theorem verify_ndj_read_string_pwp (env : ModuleEnv)
    (hSetErr : env FuncId.set_error = some Generated.All.spec_4)
    (hErr : env FuncId.ndj_err = some Generated.All.spec_295)
    (hHex4 : env FuncId.ndj_hex4 = some Generated.All.spec_309)
    (hEmit : env FuncId.ndj_emit_utf8 = some Generated.All.spec_310)
    (hSkip : SkipWsPWP env) (g0 : Nat → UInt32) (m0 : ByteMem) :
    PWP env verifyNdjReadStringInstrs
      { locals := initLocals [], globals := g0, mem := m0, stack := [] }
      (ReadStrPost ⟨initLocals [], g0, m0, []⟩) := by
  obtain ⟨errBody, hErrDec, hErrPwp⟩ := ndj_err_pwp env hSetErr
  unfold verifyNdjReadStringInstrs ReadStrPost FuncPost
  simp only [List.cons_append, List.nil_append]
  pwp_vcg
  · refine Wasm.Hoare.pwp_call hErr hErrDec (by rfl) (hErrPwp 212 g0 m0) ?_
    intro r ⟨hStk, hG, hMod⟩ retVals hTake
    rw [hStk] at hTake; simp [takeResults, Generated.All.spec_295] at hTake; subst hTake
    pwp_vcg; exact ⟨hMod, by rw [hG], _, rfl⟩
  · obtain ⟨swSpec, swBody, hSwEnv, hSwP, hSwR, hSwDec, hSwPwp⟩ := hSkip ⟨initLocals [], g0, m0, []⟩
    refine Wasm.Hoare.pwp_call hSwEnv hSwDec (by rw [hSwP]; rfl) hSwPwp ?_
    intro r ⟨hStkSw, _, hModSw, hEndSw⟩ retVals hTake
    rw [hStkSw, hSwR] at hTake; simp [takeResults] at hTake; subst hTake
    pwp_vcg
    · refine Wasm.Hoare.pwp_call hErr hErrDec (by rfl) (hErrPwp 212 r.globals r.mem) ?_
      intro r2 ⟨hStk2, hG2, hMod2⟩ retVals2 hTake2
      rw [hStk2] at hTake2; simp [takeResults, Generated.All.spec_295] at hTake2; subst hTake2
      pwp_vcg; exact ⟨Modifies.trans hModSw hMod2, by rw [hG2, hEndSw], _, rfl⟩
    · exact readStr_scan_pwp env hSetErr hErr hHex4 hEmit ⟨initLocals [], g0, m0, []⟩ _ r.globals r.mem hModSw hEndSw
  · exact readStr_scan_pwp env hSetErr hErr hHex4 hEmit ⟨initLocals [], g0, m0, []⟩ _ g0 m0 (Modifies.refl _ _ _) rfl

end Proofs.NdjsonEntry
