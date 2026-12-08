import Wasm.Hoare
import Wasm.VCG
import Proofs.VerticalF2Split.Env
import Proofs.VerticalF2Split.CoreSubst
import VerticalSoundness

namespace Proofs.VerticalF3

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated.Vertical
open Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf Proofs.VerticalMid
open VerticalSoundness Proofs.VerticalF2 VerticalSoundnessF2

private def fnId_is_def_eq_core : Nat := 205
private def fnId_chk_infer_let : Nat := 243

-- =============================================================================
-- 1. Exact Decoded Wasm32 Bytecode ASTs for F3 Functions
-- =============================================================================

def isDefEqInstrs : List Instr :=
  [.localGet 0, .localGet 1, .i32Const 0, .call fnId_is_def_eq_core]

theorem decode_is_def_eq :
    Decode.decodeBody rawBody_is_def_eq = some ⟨0, isDefEqInstrs⟩ := rfl

def isDefEqTypesInstrs : List Instr :=
  [.localGet 0, .localGet 1, .i32Const 1, .call fnId_is_def_eq_core]

theorem decode_is_def_eq_types :
    Decode.decodeBody rawBody_is_def_eq_types = some ⟨0, isDefEqTypesInstrs⟩ := rfl

def chkInferLamInstrs : List Instr :=
  [.localGet 0, .i32Const 0, .call FuncId.chk_infer_binder]

theorem decode_chk_infer_lam :
    Decode.decodeBody rawBody_chk_infer_lam = some ⟨0, chkInferLamInstrs⟩ := rfl

def chkInferForallInstrs : List Instr :=
  [.localGet 0, .i32Const 1, .call FuncId.chk_infer_binder]

theorem decode_chk_infer_forall :
    Decode.decodeBody rawBody_chk_infer_forall = some ⟨0, chkInferForallInstrs⟩ := rfl

def inferTypeAppBranch : List Instr :=
  [.localGet 0, .call FuncId.chk_infer_app, .ret]

def inferTypeLamBranch : List Instr :=
  [.localGet 0, .call FuncId.chk_infer_lam, .localSet 3,
   .localGet 3, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
   .br 1]

def inferTypePiBranch : List Instr :=
  [.localGet 0, .call FuncId.chk_infer_forall, .localSet 3,
   .localGet 3, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
   .br 1]

def inferTypeLetBranch : List Instr :=
  [.localGet 0, .call fnId_chk_infer_let, .localSet 3,
   .localGet 3, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
   .br 1]

set_option maxRecDepth 16384 in
theorem decode_infer_type_f3 :
    ∃ litNatB litStrB projB,
      Decode.decodeBody rawBody_infer_type = some ⟨9,
        inferTypePrefix ++
        [.block .empty (inferTypeDispatch
          inferTypeAppBranch inferTypeLamBranch inferTypePiBranch inferTypeLetBranch
          litNatB litStrB projB)] ++
        inferTypeEpilogue⟩ :=
  ⟨_, _, _, rfl⟩

-- =============================================================================
-- 2. `Wasm.Hoare` + `wasm_vcg` Triples on Real Extracted Wasm32 Bytecode
-- =============================================================================

/-- `Wasm.Hoare` + `wasm_vcg` total-correctness triple for `$chk_require_def_eq_types` (246)
    on pointer-equal types (`t1 = t2`): zero memory writes, zero global writes, returns `[1]`. -/
theorem chk_require_def_eq_types_refl_triple (envM : ModuleEnv) (t : UInt32)
    (g : Nat → UInt32) (m : ByteMem) :
    WasmTriple envM
      (fun st => st = ⟨initLocals [t, t], g, m, []⟩)
      chkRequireDefEqTypesInstrs
      (FuncPost (fun st' => st'.globals = g ∧ st'.mem = m ∧ st'.stack = [1])) := by
  rintro _ rfl
  unfold chkRequireDefEqTypesInstrs FuncPost
  wasm_vcg
  rename_i h; simp at h

/-- `Wasm.Hoare` + `wasm_vcg` total-correctness triple for `$chk_inst_if_loose` (245)
    when `n = 0`: calls `$chk_expr_loose_bvar` (220) and returns `[e]` with zero writes. -/
theorem chk_inst_if_loose_zero_triple (envM : ModuleEnv)
    (hext : ExtendsVerticalEnv envM)
    (e spBase : UInt32) (g : Nat → UInt32) (m : ByteMem)
    (heLt : e.toNat < exprMaxEntries) (hsize : Kernel.memSizeBytes ≤ m.sizeBytes) :
    WasmTriple envM
      (fun st => st = ⟨initLocals [e, spBase, 0], g, m, []⟩)
      chkInstIfLooseInstrs
      (FuncPost (fun st' => st'.globals = g ∧ st'.mem = m ∧ st'.stack = [e])) := by
  rintro _ rfl
  have hspec220 : envM 211 = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_loose_bvar } := by
    rw [hext 211 (by decide) (by decide)]; rfl
  have htriple220 : WasmTriple envM
      (fun st => st = ⟨initLocals [e], g, m, []⟩)
      (exprFieldInstrs 0x06800018)
      (FuncPost (fun st' => st'.globals = g ∧ st'.mem = m ∧ st'.stack = [m.read32 (exprAddr e + 24)])) := by
    rintro _ rfl; unfold exprFieldInstrs FuncPost
    have hae := exprAddr_toNat e heLt
    have hmax : exprMaxEntries = 20971519 := rfl
    have haddEq : (0x06800018 : UInt32) + (e <<< 5) = exprAddr e + 24 := by
      unfold exprAddr
      have h24 : (0x06800018 : UInt32) = 0x06800000 + 24 := rfl
      rw [h24, UInt32.add_assoc, UInt32.add_comm 24 (e <<< 5), ← UInt32.add_assoc]
    have h5 : (5 : UInt32) &&& 31 = 5 := by decide
    have hbd : ((0x06800018 : UInt32) + (e <<< (5 &&& 31))).toNat + 4 ≤ m.sizeBytes := by
      rw [h5, haddEq]
      have h24 : (exprAddr e + 24).toNat = (exprAddr e).toNat + 24 := by
        rw [UInt32.toNat_add]; have : (24 : UInt32).toNat = 24 := rfl; omega
      have : Kernel.memSizeBytes = 2147483648 := rfl; omega
    wasm_vcg
    · rw [h5, haddEq]
  unfold chkInstIfLooseInstrs FuncPost
  wasm_vcg
  refine wp_call hspec220 decode_chk_expr_loose_bvar (by rfl) (htriple220 _ rfl) ?_
  rintro st1 ⟨hg1, hm1, hstk1⟩
  refine ⟨[m.read32 (exprAddr e + 24)], by simp [hstk1, takeResults], ?_⟩
  rw [hg1, hm1]
  wasm_vcg

/-- `Wasm.Hoare` + `wasm_vcg` total-correctness triple for `$r2_def_eq_leaf` (202)
    on `BVar` (`tag = 0`): checks `a.a == b.a` with zero memory/global writes. -/
theorem r2_def_eq_leaf_bvar_triple (envM : ModuleEnv)
    (hext : ExtendsVerticalEnv envM)
    (a b : UInt32) (g : Nat → UInt32) (m : ByteMem)
    (haLt : a.toNat < exprMaxEntries) (hbLt : b.toNat < exprMaxEntries)
    (hsize : Kernel.memSizeBytes ≤ m.sizeBytes) :
    WasmTriple envM
      (fun st => st = ⟨initLocals [a, b, 0], g, m, []⟩)
      r2DefEqLeafInstrs
      (FuncPost (fun st' =>
        st'.globals = g ∧ st'.mem = m ∧
        st'.stack = [boolToU32 (m.read32 (exprAddr a + 4) == m.read32 (exprAddr b + 4))])) := by
  rintro _ rfl
  have hspec124 : envM 124 = some { numParams := 1, numResults := 1, rawBytes := rawBody_r2_expr_a } := by
    rw [hext 124 (by decide) (by decide)]; rfl
  have htriple124 : ∀ x : UInt32, x.toNat < exprMaxEntries →
      WasmTriple envM
        (fun st => st = ⟨initLocals [x], g, m, []⟩)
        [.i32Const 0x06800004, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]
        (FuncPost (fun st' => st'.globals = g ∧ st'.mem = m ∧ st'.stack = [m.read32 (exprAddr x + 4)])) := by
    intro x hx
    rintro _ rfl; unfold FuncPost
    have hax := exprAddr_toNat x hx
    have hmax : exprMaxEntries = 20971519 := rfl
    have haddEq : (0x06800004 : UInt32) + (x <<< 5) = exprAddr x + 4 := by
      unfold exprAddr
      have h4 : (0x06800004 : UInt32) = 0x06800000 + 4 := rfl
      rw [h4, UInt32.add_assoc, UInt32.add_comm 4 (x <<< 5), ← UInt32.add_assoc]
    have h5 : (5 : UInt32) &&& 31 = 5 := by decide
    have hbd : ((0x06800004 : UInt32) + (x <<< (5 &&& 31))).toNat + 4 ≤ m.sizeBytes := by
      rw [h5, haddEq]
      have h4 : (exprAddr x + 4).toNat = (exprAddr x).toNat + 4 := by
        rw [UInt32.toNat_add]; have : (4 : UInt32).toNat = 4 := rfl; omega
      have : Kernel.memSizeBytes = 2147483648 := rfl; omega
    wasm_vcg
    · rw [h5, haddEq]
  unfold r2DefEqLeafInstrs FuncPost
  wasm_vcg
  refine wp_call hspec124 decode_r2_expr_a (by rfl) (htriple124 a haLt _ rfl) ?_
  rintro st1 ⟨hg1, hm1, hstk1⟩
  refine ⟨[m.read32 (exprAddr a + 4)], by simp [hstk1, takeResults], ?_⟩
  rw [hg1, hm1]
  wasm_vcg
  refine wp_call hspec124 decode_r2_expr_a (by rfl) (htriple124 b hbLt _ rfl) ?_
  rintro st2 ⟨hg2, hm2, hstk2⟩
  refine ⟨[m.read32 (exprAddr b + 4)], by simp [hstk2, takeResults], ?_⟩
  rw [hg2, hm2]
  wasm_vcg

/-- Corollary of `r2_def_eq_leaf_bvar_triple` on arbitrary-fuel `byteExecRaw`:
    if `$r2_def_eq_leaf(a, b, 0)` returns `[1]` on valid `BVar` expressions,
    their de Bruijn indices are equal and `Spec.IsDefEq env lctx (denoteExpr a) (denoteExpr b)`. -/
theorem r2_def_eq_leaf_bvar_vcg_sound {envM : ModuleEnv} (hext : ExtendsVerticalEnv envM)
    {f : Nat} {m m' : ByteMem} {g g' : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx) {a b : UInt32} {ia ib : Nat}
    (haV : A.exprValid a) (hbV : A.exprValid b)
    (haD : A.denoteExpr a = .bvar ia) (hbD : A.denoteExpr b = .bvar ib)
    (hExec : byteExecRaw envM f rawBody_r2_def_eq_leaf [a, b, 0] g m = some ([1], g', m')) :
    g' = g ∧ m' = m ∧ ia = ib ∧ Spec.IsDefEq env lctx (A.denoteExpr a) (A.denoteExpr b) := by
  have ⟨st', hstk, hg, hm, hg0, hm0, hstk0⟩ :=
    byteExecRaw_partial_of_triple decode_r2_def_eq_leaf
      (r2_def_eq_leaf_bvar_triple envM hext a b g m
        (A.expr_valid_lt a haV) (A.expr_valid_lt b hbV) A.mem_size)
      rfl hExec
  have haS := A.expr_node_spec a haV; rw [haD] at haS
  have hbS := A.expr_node_spec b hbV; rw [hbD] at hbS
  have h1 : boolToU32 (m.read32 (exprAddr a + 4) == m.read32 (exprAddr b + 4)) = 1 :=
    (List.cons.inj (hstk0.symm.trans hstk)).1
  have heq : m.read32 (exprAddr a + 4) = m.read32 (exprAddr b + 4) := by
    by_cases h : (m.read32 (exprAddr a + 4) == m.read32 (exprAddr b + 4)) = true
    · exact eq_of_beq h
    · simp [boolToU32, h] at h1
  have hiaib : ia = ib := by rw [← haS.2, ← hbS.2, heq]
  refine ⟨hg.symm.trans hg0, hm.symm.trans hm0, hiaib, ?_⟩
  rw [haD, hbD, hiaib]
  exact Spec.IsDefEq.refl _


end Proofs.VerticalF3
