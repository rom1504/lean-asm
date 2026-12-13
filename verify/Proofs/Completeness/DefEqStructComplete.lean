import Proofs.Completeness.DefEqComplete
import Proofs.WhnfDefEqSound.WhnfCore

/-!
  `Proofs.Completeness.DefEqStructComplete` — Real-Bytecode `$r2_is_def_eq_core` (`spec_202`,
  1,098 bytes) Structural Equivalence Completeness on `Generated.All.allKernelEnv` for
  syntactic `Sort`, `Const`, `App`, `Lam`, and `ForallE` under `ArenaBudget` + `ArenaMono`.
-/

namespace Proofs.Completeness

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated.Vertical Generated.All Generated.Decoded
open Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf Proofs.VerticalMid
open VerticalSoundness Proofs.VerticalF2 VerticalSoundnessF2
open Proofs.VerticalF3 VerticalSoundnessF3 Proofs.DeclAlloc Proofs.ArenaAlloc
open Proofs.InitValid Proofs.WhnfDefEqSound

set_option maxRecDepth 65536 in
theorem decode_r2_is_def_eq_core_eq : Decode.decodeBody spec_202.rawBytes = some body_r2_is_def_eq_core := rfl

/-- Structural equivalence callee contract for `$r2_is_def_eq_core(w1, w2, 1)` on `allKernelEnv`
    covering `Sort` (`tag = 2`), `Const` (`tag = 3`), `App` (`tag = 4`), `Lam` (`tag = 5`),
    and `ForallE` (`tag = 6`) under `ArenaBudget` + `ArenaMono`. -/
inductive DefEqStructContract {m g env lRem eRem dRem} (S : CompleteState m g env) (w1 w2 : UInt32) : UInt32 → Prop
  | sort (hLeaf : ∃ bL : FuncBody, Decode.decodeBody spec_193.rawBytes = some bL ∧
      WasmTriple allKernelEnv (fun st => st = ⟨initLocals [w1, w2, 2], g, m, []⟩) bL.instrs
        (FuncPost (fun st' => st'.stack = [1] ∧ ArenaBudget st'.mem st'.globals lRem eRem dRem ∧
          ∃ S2 : CompleteState st'.mem st'.globals env, ArenaMono S.f3.arena S2.f3.arena))) :
      DefEqStructContract S w1 w2 2
  | const (hLeafNeg : ∃ bL : FuncBody, Decode.decodeBody spec_193.rawBytes = some bL ∧
      WasmTriple allKernelEnv (fun st => st = ⟨initLocals [w1, w2, 3], g, m, []⟩) bL.instrs
        (FuncPost (fun st' => st'.stack = [0xFFFFFFFF] ∧ st'.globals = g ∧ st'.mem = m)))
      (hNameEq : m.read32 (exprAddr w1 + 4) = m.read32 (exprAddr w2 + 4))
      (hLvls : ∃ bLv : FuncBody, Decode.decodeBody spec_178.rawBytes = some bLv ∧
        WasmTriple allKernelEnv (fun st => st = ⟨initLocals [m.read32 (exprAddr w1 + 8), m.read32 (exprAddr w1 + 12),
            m.read32 (exprAddr w2 + 8), m.read32 (exprAddr w2 + 12)], g, m, []⟩) bLv.instrs
          (FuncPost (fun st' => st'.stack = [1] ∧ ArenaBudget st'.mem st'.globals lRem eRem dRem ∧
            ∃ S2 : CompleteState st'.mem st'.globals env, ArenaMono S.f3.arena S2.f3.arena))) :
      DefEqStructContract S w1 w2 3
  | forallE (hLeafNeg : ∃ bL : FuncBody, Decode.decodeBody spec_193.rawBytes = some bL ∧
      WasmTriple allKernelEnv (fun st => st = ⟨initLocals [w1, w2, 6], g, m, []⟩) bL.instrs
        (FuncPost (fun st' => st'.stack = [0xFFFFFFFF] ∧ st'.globals = g ∧ st'.mem = m)))
      (hBind : ∃ bB : FuncBody, Decode.decodeBody spec_200.rawBytes = some bB ∧
        WasmTriple allKernelEnv (fun st => st = ⟨initLocals [w1, w2, 6], g, m, []⟩) bB.instrs
          (FuncPost (fun st' => st'.stack = [1] ∧ ArenaBudget st'.mem st'.globals lRem eRem dRem ∧
            ∃ S2 : CompleteState st'.mem st'.globals env, ArenaMono S.f3.arena S2.f3.arena))) :
      DefEqStructContract S w1 w2 6
  | app (hLeafNeg : ∃ bL : FuncBody, Decode.decodeBody spec_193.rawBytes = some bL ∧
      WasmTriple allKernelEnv (fun st => st = ⟨initLocals [w1, w2, 4], g, m, []⟩) bL.instrs
        (FuncPost (fun st' => st'.stack = [0xFFFFFFFF] ∧ st'.globals = g ∧ st'.mem = m)))
      (hNotProof : ∃ bNP : FuncBody, Decode.decodeBody spec_191.rawBytes = some bNP ∧
        ∃ r : UInt32, WasmTriple allKernelEnv (fun st => st = ⟨initLocals [w1], g, m, []⟩) bNP.instrs
          (FuncPost (fun st' => st'.stack = [r] ∧ st'.globals = g ∧ st'.mem = m)))
      (hNoDef : ∃ bD : FuncBody, Decode.decodeBody spec_185.rawBytes = some bD ∧
        WasmTriple allKernelEnv (fun st => st = ⟨initLocals [w1], g, m, []⟩) bD.instrs
          (FuncPost (fun st' => st'.stack = [0] ∧ st'.globals = g ∧ st'.mem = m)) ∧
        WasmTriple allKernelEnv (fun st => st = ⟨initLocals [w2], g, m, []⟩) bD.instrs
          (FuncPost (fun st' => st'.stack = [0] ∧ st'.globals = g ∧ st'.mem = m)))
      (hSpine : ∃ bSp : FuncBody, Decode.decodeBody spec_192.rawBytes = some bSp ∧
        WasmTriple allKernelEnv (fun st => st = ⟨initLocals [w1, w2, 0], g, m, []⟩) bSp.instrs
          (FuncPost (fun st' => st'.stack = [1] ∧ ArenaBudget st'.mem st'.globals lRem eRem dRem ∧
            ∃ S2 : CompleteState st'.mem st'.globals env, ArenaMono S.f3.arena S2.f3.arena))) :
      DefEqStructContract S w1 w2 4
  | lam (hLeafNeg : ∃ bL : FuncBody, Decode.decodeBody spec_193.rawBytes = some bL ∧
      WasmTriple allKernelEnv (fun st => st = ⟨initLocals [w1, w2, 5], g, m, []⟩) bL.instrs
        (FuncPost (fun st' => st'.stack = [0xFFFFFFFF] ∧ st'.globals = g ∧ st'.mem = m)))
      (hNotProof : ∃ bNP : FuncBody, Decode.decodeBody spec_191.rawBytes = some bNP ∧
        ∃ r : UInt32, WasmTriple allKernelEnv (fun st => st = ⟨initLocals [w1], g, m, []⟩) bNP.instrs
          (FuncPost (fun st' => st'.stack = [r] ∧ st'.globals = g ∧ st'.mem = m)))
      (hNoDef : ∃ bD : FuncBody, Decode.decodeBody spec_185.rawBytes = some bD ∧
        WasmTriple allKernelEnv (fun st => st = ⟨initLocals [w1], g, m, []⟩) bD.instrs
          (FuncPost (fun st' => st'.stack = [0] ∧ st'.globals = g ∧ st'.mem = m)) ∧
        WasmTriple allKernelEnv (fun st => st = ⟨initLocals [w2], g, m, []⟩) bD.instrs
          (FuncPost (fun st' => st'.stack = [0] ∧ st'.globals = g ∧ st'.mem = m)))
      (hBind : ∃ bB : FuncBody, Decode.decodeBody spec_200.rawBytes = some bB ∧
        WasmTriple allKernelEnv (fun st => st = ⟨initLocals [w1, w2, 5], g, m, []⟩) bB.instrs
          (FuncPost (fun st' => st'.stack = [1] ∧ ArenaBudget st'.mem st'.globals lRem eRem dRem ∧
            ∃ S2 : CompleteState st'.mem st'.globals env, ArenaMono S.f3.arena S2.f3.arena))) :
      DefEqStructContract S w1 w2 5

set_option maxRecDepth 8192 in
/-- **Real-Bytecode `$r2_is_def_eq_core` (`spec_202`, 1,098 bytes) Structural Equivalence Completeness**
    on `allKernelEnv` for `Sort`, `Const`, `App`, `Lam`, and `ForallE` (`is_types = 1`)
    under `ArenaBudget` + `ArenaMono` + `CompleteState`. -/
theorem r2_is_def_eq_core_struct_allKernelEnv
    {m g env lRem eRem dRem} (S : CompleteState m g env) {e1 e2 w1 w2 tag : UInt32}
    (hw1V : S.f3.arena.exprValid w1) (hw2V : S.f3.arena.exprValid w2) (hwNe : w1 ≠ w2)
    (ht1 : m.read32 (exprAddr w1) = tag) (ht2 : m.read32 (exprAddr w2) = tag)
    (hWhnf1 : WasmTriple allKernelEnv (fun st => st = ⟨initLocals [e1], g, m, []⟩) whnfCoreInstrs
      (FuncPost (fun st' => st'.stack = [w1] ∧ st'.globals = g ∧ st'.mem = m)))
    (hWhnf2 : WasmTriple allKernelEnv (fun st => st = ⟨initLocals [e2], g, m, []⟩) whnfCoreInstrs
      (FuncPost (fun st' => st'.stack = [w2] ∧ st'.globals = g ∧ st'.mem = m)))
    (hStruct : DefEqStructContract (lRem := lRem) (eRem := eRem) (dRem := dRem) S w1 w2 tag) :
    WasmTriple allKernelEnv (fun st => st = ⟨initLocals [e1, e2, 1], g, m, []⟩)
      body_r2_is_def_eq_core.instrs
      (FuncPost (fun st' => st'.stack = [1] ∧ ArenaBudget st'.mem st'.globals lRem eRem dRem ∧
        ∃ S2 : CompleteState st'.mem st'.globals env, ArenaMono S.f3.arena S2.f3.arena)) := by
  have h123 : allKernelEnv FuncId.r2_expr_tag = some { numParams := 1, numResults := 1, rawBytes := rawBody_r2_expr_tag } := rfl
  have h124 : allKernelEnv FuncId.r2_expr_a = some spec_124 := rfl
  have h125 : allKernelEnv FuncId.r2_expr_b = some spec_125 := rfl
  have h126 : allKernelEnv FuncId.r2_expr_c = some spec_126 := rfl
  have h178 : allKernelEnv FuncId.r2_levels_equiv = some spec_178 := rfl
  have h184 : allKernelEnv FuncId.whnf_core = some { numParams := 1, numResults := 1, rawBytes := rawBody_whnf_core } := rfl
  have h185 : allKernelEnv FuncId.r2_get_def_decl = some spec_185 := rfl
  have h191 : allKernelEnv FuncId.r2_statically_not_proof = some spec_191 := rfl
  have h192 : allKernelEnv FuncId.r2_is_def_eq_spine = some spec_192 := rfl
  have h193 : allKernelEnv FuncId.r2_def_eq_leaf = some spec_193 := rfl
  have h200 : allKernelEnv FuncId.r2_is_def_eq_binding = some spec_200 := rfl
  have hDec123 : Decode.decodeBody rawBody_r2_expr_tag = some ⟨0, [.i32Const 0x06800000, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]⟩ := rfl
  have hDec124 : Decode.decodeBody spec_124.rawBytes = some ⟨0, [.i32Const 0x06800004, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]⟩ := rfl
  rintro _ rfl; unfold body_r2_is_def_eq_core FuncPost; dsimp only
  apply wp_localGet; wasm_norm
  refine wp_call h184 decode_whnf_core (by rfl) (hWhnf1 _ rfl) ?_
  rintro stW1 ⟨hstkW1, hgW1, hmW1⟩; rw [hgW1, hmW1]; refine ⟨[w1], by simp [hstkW1, takeResults], ?_⟩
  apply wp_localSet; apply wp_localGet; wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  refine wp_call h184 decode_whnf_core (by rfl) (hWhnf2 _ rfl) ?_
  rintro stW2 ⟨hstkW2, hgW2, hmW2⟩; rw [hgW2, hmW2]; refine ⟨[w2], by simp [hstkW2, takeResults], ?_⟩
  apply wp_localSet; apply wp_localGet; apply wp_localGet; simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  apply wp_i32Eq; apply wp_ifElse_false (by simp [beq_false_of_ne hwNe, boolToU32]); apply wp_nil
  apply wp_localGet; apply wp_localSet; apply wp_localGet; apply wp_localSet
  apply wp_localGet; simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  refine wp_call h123 hDec123 (by rfl) (r2_expr_field_triple allKernelEnv S.f3.arena (off := 0) rfl (by decide) hw1V _ rfl) ?_
  rintro stT1 ⟨hstkT1, hgT1, hmT1⟩; rw [hgT1, hmT1]; refine ⟨[tag], by simp [hstkT1, takeResults, ht1], ?_⟩
  apply wp_localSet; apply wp_localGet; simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  refine wp_call h123 hDec123 (by rfl) (r2_expr_field_triple allKernelEnv S.f3.arena (off := 0) rfl (by decide) hw2V _ rfl) ?_
  rintro stT2 ⟨hstkT2, hgT2, hmT2⟩; rw [hgT2, hmT2]; refine ⟨[tag], by simp [hstkT2, takeResults, ht2], ?_⟩
  apply wp_localSet; apply wp_localGet; apply wp_localGet; simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  apply wp_i32Eq; apply wp_ifElse_true (by simp [boolToU32])
  cases hStruct with
  | sort hLeaf =>
    obtain ⟨bL, hDecL, hLeafTr⟩ := hLeaf
    apply wp_localGet; apply wp_localGet; apply wp_localGet; simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    refine wp_call h193 hDecL (by rfl) (hLeafTr _ rfl) ?_
    rintro stL ⟨hstkL, hB2, S2, hMono2⟩; refine ⟨[1], by simp [hstkL, spec_193, takeResults], ?_⟩
    apply wp_localSet; apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]; apply wp_i32Const; apply wp_i32GeS
    apply wp_ifElse_true (by decide); apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]; apply wp_ret
    exact ⟨Or.inr trivial, rfl, hB2, S2, hMono2⟩
  | const hLeafNeg hNameEq hLvls =>
    obtain ⟨bL, hDecL, hLeafTr⟩ := hLeafNeg; obtain ⟨bLv, hDecLv, hLvTr⟩ := hLvls
    apply wp_localGet; apply wp_localGet; apply wp_localGet; simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    refine wp_call h193 hDecL (by rfl) (hLeafTr _ rfl) ?_
    rintro stL ⟨hstkL, hgL, hmL⟩; rw [hgL, hmL]; refine ⟨[0xFFFFFFFF], by simp [hstkL, spec_193, takeResults], ?_⟩
    apply wp_localSet; apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]; apply wp_i32Const; apply wp_i32GeS
    apply wp_ifElse_false (by decide); apply wp_nil
    apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; apply wp_i32Const; apply wp_i32Eq; apply wp_ifElse_false (by decide); apply wp_nil
    apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; apply wp_i32Const; apply wp_i32Eq; apply wp_ifElse_true (by decide)
    apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    refine wp_call h124 hDec124 (by rfl) (r2_expr_field_triple allKernelEnv S.f3.arena (off := 4) rfl (by decide) hw1V _ rfl) ?_
    rintro stA1 ⟨hstkA1, hgA1, hmA1⟩; rw [hgA1, hmA1]; refine ⟨[m.read32 (exprAddr w1 + 4)], by simp [hstkA1, spec_124, takeResults], ?_⟩
    apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    refine wp_call h124 hDec124 (by rfl) (r2_expr_field_triple allKernelEnv S.f3.arena (off := 4) rfl (by decide) hw2V _ rfl) ?_
    rintro stA2 ⟨hstkA2, hgA2, hmA2⟩; rw [hgA2, hmA2]; refine ⟨[m.read32 (exprAddr w2 + 4)], by simp [hstkA2, spec_124, takeResults], ?_⟩
    apply wp_i32Eq; rw [hNameEq]
    apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    refine wp_call h125 decode_r2_expr_b (by rfl) (r2_expr_field_triple allKernelEnv S.f3.arena (off := 8) rfl (by decide) hw1V _ rfl) ?_
    rintro stB1 ⟨hstkB1, hgB1, hmB1⟩; rw [hgB1, hmB1]; refine ⟨[m.read32 (exprAddr w1 + 8)], by simp [hstkB1, spec_125, takeResults], ?_⟩
    apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    refine wp_call h126 decode_r2_expr_c (by rfl) (r2_expr_field_triple allKernelEnv S.f3.arena (off := 12) rfl (by decide) hw1V _ rfl) ?_
    rintro stC1 ⟨hstkC1, hgC1, hmC1⟩; rw [hgC1, hmC1]; refine ⟨[m.read32 (exprAddr w1 + 12)], by simp [hstkC1, spec_126, takeResults], ?_⟩
    apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    refine wp_call h125 decode_r2_expr_b (by rfl) (r2_expr_field_triple allKernelEnv S.f3.arena (off := 8) rfl (by decide) hw2V _ rfl) ?_
    rintro stB2 ⟨hstkB2, hgB2, hmB2⟩; rw [hgB2, hmB2]; refine ⟨[m.read32 (exprAddr w2 + 8)], by simp [hstkB2, spec_125, takeResults], ?_⟩
    apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    refine wp_call h126 decode_r2_expr_c (by rfl) (r2_expr_field_triple allKernelEnv S.f3.arena (off := 12) rfl (by decide) hw2V _ rfl) ?_
    rintro stC2 ⟨hstkC2, hgC2, hmC2⟩; rw [hgC2, hmC2]; refine ⟨[m.read32 (exprAddr w2 + 12)], by simp [hstkC2, spec_126, takeResults], ?_⟩
    refine wp_call h178 hDecLv (by rfl) (hLvTr _ rfl) ?_
    rintro stLv ⟨hstkLv, hB2, S2, hMono2⟩; refine ⟨[1], by simp [hstkLv, spec_178, takeResults], ?_⟩
    apply wp_i32And; apply wp_ifElse_true (by simp [boolToU32]); apply wp_i32Const; apply wp_ret
    exact ⟨Or.inr trivial, rfl, hB2, S2, hMono2⟩
  | forallE hLeafNeg hBind =>
    obtain ⟨bL, hDecL, hLeafTr⟩ := hLeafNeg; obtain ⟨bB, hDecB, hBindTr⟩ := hBind
    apply wp_localGet; apply wp_localGet; apply wp_localGet; simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    refine wp_call h193 hDecL (by rfl) (hLeafTr _ rfl) ?_
    rintro stL ⟨hstkL, hgL, hmL⟩; rw [hgL, hmL]; refine ⟨[0xFFFFFFFF], by simp [hstkL, spec_193, takeResults], ?_⟩
    apply wp_localSet; apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]; apply wp_i32Const; apply wp_i32GeS
    apply wp_ifElse_false (by decide); apply wp_nil
    apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; apply wp_i32Const; apply wp_i32Eq; apply wp_ifElse_true (by decide)
    apply wp_localGet; apply wp_localGet; apply wp_i32Const; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    refine wp_call h200 hDecB (by rfl) (hBindTr _ rfl) ?_
    rintro stB ⟨hstkB, hB2, S2, hMono2⟩; refine ⟨[1], by simp [hstkB, spec_200, takeResults], ?_⟩
    apply wp_ret; exact ⟨Or.inr trivial, rfl, hB2, S2, hMono2⟩
  | app hLeafNeg hNotProof hNoDef hSpine =>
    obtain ⟨bL, hDecL, hLeafTr⟩ := hLeafNeg; obtain ⟨bNP, hDecNP, rNP, hNPTr⟩ := hNotProof
    obtain ⟨bD, hDecD, hD1, hD2⟩ := hNoDef; obtain ⟨bSp, hDecSp, hSpTr⟩ := hSpine
    apply wp_localGet; apply wp_localGet; apply wp_localGet; simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    refine wp_call h193 hDecL (by rfl) (hLeafTr _ rfl) ?_
    rintro stL ⟨hstkL, hgL, hmL⟩; rw [hgL, hmL]; refine ⟨[0xFFFFFFFF], by simp [hstkL, spec_193, takeResults], ?_⟩
    apply wp_localSet; apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]; apply wp_i32Const; apply wp_i32GeS
    apply wp_ifElse_false (by decide); apply wp_nil
    apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; apply wp_i32Const; apply wp_i32Eq; apply wp_ifElse_false (by decide); apply wp_nil
    apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; apply wp_i32Const; apply wp_i32Eq; apply wp_ifElse_false (by decide); apply wp_nil; apply wp_nil
    apply wp_localGet; wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; apply wp_i32Eqz
    apply wp_i32Const; apply wp_i32Const; apply wp_localGet; apply wp_i32Shl; apply wp_i32Const; apply wp_localGet; apply wp_i32Shl
    apply wp_i32Or; apply wp_i32And; apply wp_i32Eqz; apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    refine wp_call h191 hDecNP (by rfl) (hNPTr _ rfl) ?_
    rintro stNP ⟨hstkNP, hgNP, hmNP⟩; rw [hgNP, hmNP]; refine ⟨[rNP], by simp [hstkNP, spec_191, takeResults], ?_⟩
    apply wp_i32Eqz; apply wp_i32And; apply wp_i32And
    have hpiF : ((0 : UInt32) &&& (boolToU32 ((836 : UInt32) &&& ((1 : UInt32) <<< ((4 : UInt32) &&& 31) ||| (1 : UInt32) <<< ((4 : UInt32) &&& 31)) == 0) &&& boolToU32 (rNP == 0)) != 0) = false := by cases (rNP == 0) <;> decide
    apply wp_ifElse_false hpiF; apply wp_nil
    apply wp_block; refine wp_loop (fun s => s = ⟨_, g, m, []⟩) (fun _ => 0) rfl ?_
    intro k; rintro _ ⟨rfl, _⟩
    apply wp_localGet; apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    apply wp_i32Eq; apply wp_ifElse_false (by simp [beq_false_of_ne hwNe, boolToU32]); apply wp_nil
    apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    refine wp_call h185 hDecD (by rfl) (hD1 _ rfl) ?_
    rintro stD1 ⟨hstkD1, hgD1, hmD1⟩; rw [hgD1, hmD1]; refine ⟨[0], by simp [hstkD1, spec_185, takeResults], ?_⟩
    apply wp_localSet; apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    refine wp_call h185 hDecD (by rfl) (hD2 _ rfl) ?_
    rintro stD2 ⟨hstkD2, hgD2, hmD2⟩; rw [hgD2, hmD2]; refine ⟨[0], by simp [hstkD2, spec_185, takeResults], ?_⟩
    apply wp_localSet; apply wp_localGet; apply wp_i32Eqz; apply wp_localGet; apply wp_i32Eqz; apply wp_i32And
    simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; apply wp_ifElse_true (by decide); apply wp_br
    apply wp_localGet; apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    apply wp_i32Eq; apply wp_ifElse_false (by simp [beq_false_of_ne hwNe, boolToU32]); apply wp_nil
    apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    refine wp_call h123 hDec123 (by rfl) (r2_expr_field_triple allKernelEnv S.f3.arena (off := 0) rfl (by decide) hw1V _ rfl) ?_
    rintro stT3 ⟨hstkT3, hgT3, hmT3⟩; rw [hgT3, hmT3]; refine ⟨[4], by simp [hstkT3, takeResults, ht1], ?_⟩
    apply wp_localSet; apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    refine wp_call h123 hDec123 (by rfl) (r2_expr_field_triple allKernelEnv S.f3.arena (off := 0) rfl (by decide) hw2V _ rfl) ?_
    rintro stT4 ⟨hstkT4, hgT4, hmT4⟩; rw [hgT4, hmT4]; refine ⟨[4], by simp [hstkT4, takeResults, ht2], ?_⟩
    apply wp_localSet
    apply wp_localGet; apply wp_i32Const; apply wp_i32Eq; apply wp_localGet; apply wp_i32Const; apply wp_i32Ne; apply wp_i32And; simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; apply wp_ifElse_false (by decide); apply wp_nil
    apply wp_localGet; apply wp_i32Const; apply wp_i32Ne; apply wp_localGet; apply wp_i32Const; apply wp_i32Eq; apply wp_i32And; simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; apply wp_ifElse_false (by decide); apply wp_nil
    apply wp_localGet; apply wp_i32Const; apply wp_i32Eq; apply wp_localGet; apply wp_i32Const; apply wp_i32Ne; apply wp_i32And; simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; apply wp_ifElse_false (by decide); apply wp_nil
    apply wp_localGet; apply wp_i32Const; apply wp_i32Ne; apply wp_localGet; apply wp_i32Const; apply wp_i32Eq; apply wp_i32And; simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; apply wp_ifElse_false (by decide); apply wp_nil
    apply wp_localGet; apply wp_i32Const; apply wp_i32Eq; apply wp_localGet; apply wp_i32Const; apply wp_i32Ne; apply wp_i32And; simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; apply wp_ifElse_false (by decide); apply wp_nil
    apply wp_localGet; apply wp_i32Const; apply wp_i32Ne; apply wp_localGet; apply wp_i32Const; apply wp_i32Eq; apply wp_i32And; simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; apply wp_ifElse_false (by decide); apply wp_nil
    apply wp_localGet; apply wp_localGet; simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; apply wp_i32Eq; apply wp_ifElse_true (by decide)
    apply wp_localGet; apply wp_localGet; apply wp_localGet; simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    refine wp_call h193 hDecL (by rfl) (hLeafTr _ rfl) ?_
    rintro stL2 ⟨hstkL2, hgL2, hmL2⟩; rw [hgL2, hmL2]; refine ⟨[0xFFFFFFFF], by simp [hstkL2, spec_193, takeResults], ?_⟩
    apply wp_localSet; apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]; apply wp_i32Const; apply wp_i32GeS; apply wp_ifElse_false (by decide); apply wp_nil
    apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; apply wp_i32Const; apply wp_i32Eq; apply wp_ifElse_false (by decide); apply wp_nil
    apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; apply wp_i32Const; apply wp_i32Eq; apply wp_ifElse_false (by decide); apply wp_nil
    apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; apply wp_i32Const; apply wp_i32Eq; apply wp_ifElse_true (by decide)
    apply wp_localGet; apply wp_localGet; apply wp_i32Const; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    refine wp_call h192 hDecSp (by rfl) (hSpTr _ rfl) ?_
    rintro stSp ⟨hstkSp, hB2, S2, hMono2⟩; refine ⟨[1], by simp [hstkSp, spec_192, takeResults], ?_⟩
    apply wp_ifElse_true (by decide); apply wp_i32Const; apply wp_ret; exact ⟨Or.inr trivial, rfl, hB2, S2, hMono2⟩
  | lam hLeafNeg hNotProof hNoDef hBind =>
    obtain ⟨bL, hDecL, hLeafTr⟩ := hLeafNeg; obtain ⟨bNP, hDecNP, rNP, hNPTr⟩ := hNotProof
    obtain ⟨bD, hDecD, hD1, hD2⟩ := hNoDef; obtain ⟨bB, hDecB, hBindTr⟩ := hBind
    apply wp_localGet; apply wp_localGet; apply wp_localGet; simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    refine wp_call h193 hDecL (by rfl) (hLeafTr _ rfl) ?_
    rintro stL ⟨hstkL, hgL, hmL⟩; rw [hgL, hmL]; refine ⟨[0xFFFFFFFF], by simp [hstkL, spec_193, takeResults], ?_⟩
    apply wp_localSet; apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]; apply wp_i32Const; apply wp_i32GeS
    apply wp_ifElse_false (by decide); apply wp_nil
    apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; apply wp_i32Const; apply wp_i32Eq; apply wp_ifElse_false (by decide); apply wp_nil
    apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; apply wp_i32Const; apply wp_i32Eq; apply wp_ifElse_false (by decide); apply wp_nil; apply wp_nil
    apply wp_localGet; wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; apply wp_i32Eqz
    apply wp_i32Const; apply wp_i32Const; apply wp_localGet; apply wp_i32Shl; apply wp_i32Const; apply wp_localGet; apply wp_i32Shl
    apply wp_i32Or; apply wp_i32And; apply wp_i32Eqz; apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    refine wp_call h191 hDecNP (by rfl) (hNPTr _ rfl) ?_
    rintro stNP ⟨hstkNP, hgNP, hmNP⟩; rw [hgNP, hmNP]; refine ⟨[rNP], by simp [hstkNP, spec_191, takeResults], ?_⟩
    apply wp_i32Eqz; apply wp_i32And; apply wp_i32And
    have hpiF : ((0 : UInt32) &&& (boolToU32 ((836 : UInt32) &&& ((1 : UInt32) <<< ((5 : UInt32) &&& 31) ||| (1 : UInt32) <<< ((5 : UInt32) &&& 31)) == 0) &&& boolToU32 (rNP == 0)) != 0) = false := by cases (rNP == 0) <;> decide
    apply wp_ifElse_false hpiF; apply wp_nil
    apply wp_block; refine wp_loop (fun s => s = ⟨_, g, m, []⟩) (fun _ => 0) rfl ?_
    intro k; rintro _ ⟨rfl, _⟩
    apply wp_localGet; apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    apply wp_i32Eq; apply wp_ifElse_false (by simp [beq_false_of_ne hwNe, boolToU32]); apply wp_nil
    apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    refine wp_call h185 hDecD (by rfl) (hD1 _ rfl) ?_
    rintro stD1 ⟨hstkD1, hgD1, hmD1⟩; rw [hgD1, hmD1]; refine ⟨[0], by simp [hstkD1, spec_185, takeResults], ?_⟩
    apply wp_localSet; apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    refine wp_call h185 hDecD (by rfl) (hD2 _ rfl) ?_
    rintro stD2 ⟨hstkD2, hgD2, hmD2⟩; rw [hgD2, hmD2]; refine ⟨[0], by simp [hstkD2, spec_185, takeResults], ?_⟩
    apply wp_localSet; apply wp_localGet; apply wp_i32Eqz; apply wp_localGet; apply wp_i32Eqz; apply wp_i32And
    simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; apply wp_ifElse_true (by decide); apply wp_br
    apply wp_localGet; apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    apply wp_i32Eq; apply wp_ifElse_false (by simp [beq_false_of_ne hwNe, boolToU32]); apply wp_nil
    apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    refine wp_call h123 hDec123 (by rfl) (r2_expr_field_triple allKernelEnv S.f3.arena (off := 0) rfl (by decide) hw1V _ rfl) ?_
    rintro stT3 ⟨hstkT3, hgT3, hmT3⟩; rw [hgT3, hmT3]; refine ⟨[5], by simp [hstkT3, takeResults, ht1], ?_⟩
    apply wp_localSet; apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    refine wp_call h123 hDec123 (by rfl) (r2_expr_field_triple allKernelEnv S.f3.arena (off := 0) rfl (by decide) hw2V _ rfl) ?_
    rintro stT4 ⟨hstkT4, hgT4, hmT4⟩; rw [hgT4, hmT4]; refine ⟨[5], by simp [hstkT4, takeResults, ht2], ?_⟩
    apply wp_localSet
    apply wp_localGet; apply wp_i32Const; apply wp_i32Eq; apply wp_localGet; apply wp_i32Const; apply wp_i32Ne; apply wp_i32And; simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; apply wp_ifElse_false (by decide); apply wp_nil
    apply wp_localGet; apply wp_i32Const; apply wp_i32Ne; apply wp_localGet; apply wp_i32Const; apply wp_i32Eq; apply wp_i32And; simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; apply wp_ifElse_false (by decide); apply wp_nil
    apply wp_localGet; apply wp_i32Const; apply wp_i32Eq; apply wp_localGet; apply wp_i32Const; apply wp_i32Ne; apply wp_i32And; simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; apply wp_ifElse_false (by decide); apply wp_nil
    apply wp_localGet; apply wp_i32Const; apply wp_i32Ne; apply wp_localGet; apply wp_i32Const; apply wp_i32Eq; apply wp_i32And; simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; apply wp_ifElse_false (by decide); apply wp_nil
    apply wp_localGet; apply wp_i32Const; apply wp_i32Eq; apply wp_localGet; apply wp_i32Const; apply wp_i32Ne; apply wp_i32And; simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; apply wp_ifElse_false (by decide); apply wp_nil
    apply wp_localGet; apply wp_i32Const; apply wp_i32Ne; apply wp_localGet; apply wp_i32Const; apply wp_i32Eq; apply wp_i32And; simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; apply wp_ifElse_false (by decide); apply wp_nil
    apply wp_localGet; apply wp_localGet; simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; apply wp_i32Eq; apply wp_ifElse_true (by decide)
    apply wp_localGet; apply wp_localGet; apply wp_localGet; simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    refine wp_call h193 hDecL (by rfl) (hLeafTr _ rfl) ?_
    rintro stL2 ⟨hstkL2, hgL2, hmL2⟩; rw [hgL2, hmL2]; refine ⟨[0xFFFFFFFF], by simp [hstkL2, spec_193, takeResults], ?_⟩
    apply wp_localSet; apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]; apply wp_i32Const; apply wp_i32GeS; apply wp_ifElse_false (by decide); apply wp_nil
    apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; apply wp_i32Const; apply wp_i32Eq; apply wp_ifElse_false (by decide); apply wp_nil
    apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; apply wp_i32Const; apply wp_i32Eq; apply wp_ifElse_false (by decide); apply wp_nil
    apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; apply wp_i32Const; apply wp_i32Eq; apply wp_ifElse_false (by decide); apply wp_nil
    apply wp_localGet; apply wp_i32Const; apply wp_i32Eq; apply wp_localGet; apply wp_i32Const; apply wp_i32Eq; apply wp_i32Or
    simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; apply wp_ifElse_true (by decide)
    apply wp_localGet; apply wp_localGet; apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    refine wp_call h200 hDecB (by rfl) (hBindTr _ rfl) ?_
    rintro stB ⟨hstkB, hB2, S2, hMono2⟩; refine ⟨[1], by simp [hstkB, spec_200, takeResults], ?_⟩
    apply wp_ifElse_true (by decide); apply wp_i32Const; apply wp_ret; exact ⟨Or.inr trivial, rfl, hB2, S2, hMono2⟩

end Proofs.Completeness
