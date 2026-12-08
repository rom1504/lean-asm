import Proofs.VerticalLeafSplit.Decode
import Proofs.VerticalF2Split.CoreSubst

namespace Proofs.VerticalF2Entry

open Wasm Kernel Spec Generated.Vertical Proofs.VerticalCore Proofs.ByteSteps
open Proofs.VerticalLeaf Proofs.VerticalF2

theorem step_i32Sub {env f is locals globals mem a b rest c st'}
    (h : byteEvalInstrs env f (.i32Sub :: is) ⟨locals, globals, mem, b :: a :: rest⟩ = .ok c st') :
    ∃ f', f' < f ∧ byteEvalInstrs env f' is ⟨locals, globals, mem, (a - b) :: rest⟩ = .ok c st' := by
  rcases f with _ | _ | f
  · simp [byteEvalInstrs] at h
  · simp [byteEvalInstrs, byteEvalInstr] at h
  · simp only [byteEvalInstrs, byteEvalInstr] at h; exact ⟨f + 1, by omega, h⟩

theorem eval_chk_decl_addr_any {envM : ModuleEnv} {fuel : Nat} {d : UInt32} {g : Nat → UInt32} {m : ByteMem}
    {c : Control} {st' : ByteState}
    (h : byteEvalInstrs envM fuel
          [.i32Const 0x32800000, .localGet 0, .i32Const 6, .i32Shl, .i32Add]
          { locals := initLocals [d], globals := g, mem := m, stack := [] } = .ok c st') :
    c = .normal ∧ st'.stack = [declAddr d] ∧ st'.globals = g ∧ st'.mem = m := by
  obtain ⟨_, _, h⟩ := step_i32Const h
  obtain ⟨_, _, h⟩ := step_localGet h
  obtain ⟨_, _, h⟩ := step_i32Const h
  obtain ⟨_, _, h⟩ := step_i32Shl h
  obtain ⟨_, _, h⟩ := step_i32Add h
  obtain ⟨rfl, rfl⟩ := step_nil h
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem eval_chk_name_hash_any {envM : ModuleEnv} {fuel : Nat} {name : UInt32} {g : Nat → UInt32} {m : ByteMem}
    {c : Control} {st' : ByteState}
    (h : byteEvalInstrs envM fuel
          [.i32Const 0x0200000C, .localGet 0, .i32Const 4, .i32Shl, .i32Add, .i32Load 2 0,
           .localSet 1, .localGet 1, .localGet 0, .i32Xor, .i32Const 0x9E3779B1, .i32Mul]
          { locals := initLocals [name], globals := g, mem := m, stack := [] } = .ok c st') :
    c = .normal ∧ st'.stack = [chkNameHash m name] ∧ st'.globals = g ∧ st'.mem = m := by
  have hl0 : initLocals [name] 0 = name := rfl
  obtain ⟨_, _, h⟩ := step_i32Const h
  obtain ⟨_, _, h⟩ := step_localGet h; rw [hl0] at h
  obtain ⟨_, _, h⟩ := step_i32Const h
  obtain ⟨_, _, h⟩ := step_i32Shl h
  obtain ⟨_, _, h⟩ := step_i32Add h
  obtain ⟨_, ea, _, hea, h⟩ := step_i32Load h
  have heaEq : ea = (0x0200000C : UInt32) + (name <<< (4 &&& 31)) := by
    rw [effectiveAddr_zero] at hea; exact Option.some.inj hea.symm
  rw [heaEq] at h
  obtain ⟨_, _, h⟩ := step_localSet h
  obtain ⟨_, _, h⟩ := step_localGet h
  simp only [setAt, beq_self_eq_true, ↓reduceIte] at h
  obtain ⟨_, _, h⟩ := step_localGet h
  simp only [setAt, beq_iff_eq, show (0 : Nat) ≠ 1 by decide, ↓reduceIte] at h; rw [hl0] at h
  obtain ⟨_, _, h⟩ := step_i32Xor h
  obtain ⟨_, _, h⟩ := step_i32Const h
  obtain ⟨_, _, h⟩ := step_i32Mul h
  obtain ⟨rfl, rfl⟩ := step_nil h
  exact ⟨rfl, rfl, rfl, rfl⟩

-- =============================================================================
-- 1. Dependent `BVar 0` Substitution (`$r2_subst_bvar_leaf`, 130 & `$r2_inst_rev_closed`, 132)
-- =============================================================================

def r2SubstBvarLeafInstrs : List Instr :=
  [.localGet 1, .localGet 4, .i32LtU, .ifElse .empty [.localGet 0, .ret] [],
   .localGet 1, .localGet 4, .i32Sub, .localSet 5,
   .localGet 5, .localGet 3, .i32LtU,
   .ifElse .empty
     [.localGet 2, .localGet 3, .i32Const 1, .i32Sub, .localGet 5, .i32Sub,
      .i32Const 2, .i32Shl, .i32Add, .i32Load 2 0, .ret]
     [],
   .localGet 1, .localGet 3, .i32Sub, .call FuncId.expr_mk_bvar]

theorem decode_r2_subst_bvar_leaf :
    Decode.decodeBody rawBody_r2_subst_bvar_leaf = some ⟨1, r2SubstBvarLeafInstrs⟩ := rfl

/--
  `$r2_subst_bvar_leaf(e, 0, sp, 1, 0)` returns `[m.read32 sp]` with ZERO writes and ZERO calls!
-/
theorem eval_r2_subst_bvar_leaf_zero {envM : ModuleEnv} {f : Nat}
    {e sp : UInt32} {g : Nat → UInt32} {m : ByteMem} {c : Control} {st' : ByteState}
    (h : byteEvalInstrs envM f r2SubstBvarLeafInstrs
          { locals := initLocals [e, 0, sp, 1, 0], globals := g, mem := m, stack := [] } = .ok c st') :
    c = .ret ∧ st'.stack = [m.read32 sp] ∧ st'.globals = g ∧ st'.mem = m := by
  unfold r2SubstBvarLeafInstrs at h
  have hl1 : initLocals [e, 0, sp, 1, 0] 1 = 0 := rfl
  have hl2 : initLocals [e, 0, sp, 1, 0] 2 = sp := rfl
  have hl3 : initLocals [e, 0, sp, 1, 0] 3 = 1 := rfl
  have hl4 : initLocals [e, 0, sp, 1, 0] 4 = 0 := rfl
  obtain ⟨_, _, h⟩ := step_localGet h; rw [hl1] at h
  obtain ⟨_, _, h⟩ := step_localGet h; rw [hl4] at h
  obtain ⟨_, _, h⟩ := step_i32LtU h
  obtain ⟨_, _, h⟩ := step_ifElse_false_empty (by decide) h
  obtain ⟨_, _, h⟩ := step_localGet h; rw [hl1] at h
  obtain ⟨_, _, h⟩ := step_localGet h; rw [hl4] at h
  obtain ⟨_, _, h⟩ := step_i32Sub h
  obtain ⟨_, _, h⟩ := step_localSet h
  obtain ⟨_, _, h⟩ := step_localGet h
  simp only [setAt, beq_self_eq_true, ↓reduceIte] at h
  obtain ⟨_, _, h⟩ := step_localGet h
  simp only [setAt, beq_iff_eq, show (3 : Nat) ≠ 5 by decide, ↓reduceIte] at h; rw [hl3] at h
  obtain ⟨_, _, h⟩ := step_i32LtU h
  obtain ⟨_, _, _, _, _, _, hth, hrest⟩ := step_ifElse_true (by decide) h
  obtain ⟨_, _, hth⟩ := step_localGet hth
  simp only [setAt, beq_iff_eq, show (2 : Nat) ≠ 5 by decide, ↓reduceIte] at hth; rw [hl2] at hth
  obtain ⟨_, _, hth⟩ := step_localGet hth
  simp only [setAt, beq_iff_eq, show (3 : Nat) ≠ 5 by decide, ↓reduceIte] at hth; rw [hl3] at hth
  obtain ⟨_, _, hth⟩ := step_i32Const hth
  obtain ⟨_, _, hth⟩ := step_i32Sub hth
  obtain ⟨_, _, hth⟩ := step_localGet hth
  simp only [setAt, beq_self_eq_true, ↓reduceIte] at hth
  obtain ⟨_, _, hth⟩ := step_i32Sub hth
  obtain ⟨_, _, hth⟩ := step_i32Const hth
  obtain ⟨_, _, hth⟩ := step_i32Shl hth
  obtain ⟨_, _, hth⟩ := step_i32Add hth
  have hzero : sp + (((((1 : UInt32) - 1) - ((0 : UInt32) - 0)) <<< (2 &&& 31))) = sp := by
    have h0 : (((((1 : UInt32) - 1) - ((0 : UInt32) - 0)) <<< (2 &&& 31))) = 0 := by decide
    rw [h0, UInt32.add_zero]
  rw [hzero] at hth
  obtain ⟨_, ea, _, hea, hth⟩ := step_i32Load hth
  have heaEq : ea = sp := by rw [effectiveAddr_zero] at hea; exact Option.some.inj hea.symm
  rw [heaEq] at hth
  obtain ⟨rfl, rfl⟩ := step_ret hth
  rcases hrest with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
  · cases h1
  · cases h1
  · cases h1
  · exact ⟨rfl, rfl, rfl, rfl⟩

/--
  `$r2_inst_rev_closed(BVar 0, sp, 1, 0)` on any `envM` with `envM 130 = verticalEnv 130`:
  Returns `[m.read32 sp]` with ZERO writes, matching `(.bvar 0).instantiate1 (denoteExpr (m.read32 sp))`!
-/
theorem r2_inst_rev_closed_bvar0_sound
    {envM : ModuleEnv} (h130 : envM 130 = verticalEnv 130)
    {f : Nat} {m m' : ByteMem} {g g' : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx)
    {e sp res : UInt32}
    (heV : A.exprValid e) (heBvar : A.denoteExpr e = .bvar 0)
    (hExec : byteExecRaw envM f rawBody_r2_inst_rev_closed [e, sp, 1, 0] g m = some ([res], g', m')) :
    res = m.read32 sp ∧ g' = g ∧ m' = m ∧
    A.denoteExpr res = (A.denoteExpr e).instantiate1 (A.denoteExpr (m.read32 sp)) := by
  obtain ⟨rest, hdec⟩ := decode_r2_inst_rev_closed_prefix
  obtain ⟨c, st', hc, hev, hstk, hg', hm'⟩ := byteExecRaw_inv hdec hExec
  unfold r2InstRevClosedPrefix at hev
  simp only [List.cons_append, List.nil_append] at hev
  have hl0 : initLocals [e, sp, 1, 0] 0 = e := rfl
  have hl1 : initLocals [e, sp, 1, 0] 1 = sp := rfl
  have hl2 : initLocals [e, sp, 1, 0] 2 = 1 := rfl
  have hl3 : initLocals [e, sp, 1, 0] 3 = 0 := rfl
  have hbase : (109051904 : UInt32) + (e <<< (5 &&& 31)) = exprAddr e := rfl
  obtain ⟨_, _, hev⟩ := step_i32Const hev
  obtain ⟨_, _, hev⟩ := step_localGet hev; rw [hl0] at hev
  obtain ⟨_, _, hev⟩ := step_i32Const hev
  obtain ⟨_, _, hev⟩ := step_i32Shl hev
  obtain ⟨_, _, hev⟩ := step_i32Add hev; rw [hbase] at hev
  obtain ⟨_, _, hev⟩ := step_localSet hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  simp only [setAt, beq_self_eq_true, ↓reduceIte] at hev
  obtain ⟨_, ea1, _, hea1, hev⟩ := step_i32Load hev
  have hea1Eq : ea1 = exprAddr e + 24 := by
    rw [effectiveAddr_exprOffset (A.expr_valid_lt e heV) (by decide)] at hea1
    exact Option.some.inj hea1.symm
  have hlbr1 : m.read32 (exprAddr e + 24) = 1 := by
    have h := A.expr_lbr_sound e heV
    rw [heBvar] at h; simp only [VExpr.looseBVarRange] at h
    have h1 : (1 : UInt32).toBitVec.toNat = 1 := rfl
    exact UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by rw [h1]; exact h))
  rw [hea1Eq, hlbr1] at hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  simp only [setAt, beq_iff_eq, show (3 : Nat) ≠ 4 by decide, ↓reduceIte] at hev; rw [hl3] at hev
  obtain ⟨_, _, hev⟩ := step_i32LeU hev
  obtain ⟨_, _, hev⟩ := step_ifElse_false_empty (by decide) hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  simp only [setAt, beq_self_eq_true, ↓reduceIte] at hev
  obtain ⟨_, ea2, _, hea2, hev⟩ := step_i32Load hev
  have hea2Eq : ea2 = exprAddr e := by rw [effectiveAddr_zero] at hea2; exact Option.some.inj hea2.symm
  have hspec := A.expr_node_spec e heV; rw [heBvar] at hspec; rcases hspec with ⟨htag0, ha0⟩
  rw [hea2Eq, htag0] at hev
  obtain ⟨_, _, hev⟩ := step_localSet hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  simp only [setAt, beq_self_eq_true, ↓reduceIte] at hev
  obtain ⟨_, _, hev⟩ := step_i32Eqz hev
  obtain ⟨_, _, _, _, _, _, hth, hrest⟩ := step_ifElse_true (by decide) hev
  obtain ⟨_, _, hth⟩ := step_localGet hth
  simp only [setAt, beq_iff_eq, show (0 : Nat) ≠ 5 by decide, show (0 : Nat) ≠ 4 by decide, ↓reduceIte] at hth
  rw [hl0] at hth
  obtain ⟨_, _, hth⟩ := step_localGet hth
  simp only [setAt, beq_iff_eq, show (4 : Nat) ≠ 5 by decide, beq_self_eq_true, ↓reduceIte] at hth
  obtain ⟨_, ea3, _, hea3, hth⟩ := step_i32Load hth
  have hea3Eq : ea3 = exprAddr e + 4 := by
    rw [effectiveAddr_exprOffset (A.expr_valid_lt e heV) (by decide)] at hea3
    exact Option.some.inj hea3.symm
  have haEq0 : m.read32 (exprAddr e + 4) = 0 := UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq ha0)
  rw [hea3Eq, haEq0] at hth
  obtain ⟨_, _, hth⟩ := step_localGet hth
  simp only [setAt, beq_iff_eq, show (1 : Nat) ≠ 5 by decide, show (1 : Nat) ≠ 4 by decide, ↓reduceIte] at hth
  rw [hl1] at hth
  obtain ⟨_, _, hth⟩ := step_localGet hth
  simp only [setAt, beq_iff_eq, show (2 : Nat) ≠ 5 by decide, show (2 : Nat) ≠ 4 by decide, ↓reduceIte] at hth
  rw [hl2] at hth
  obtain ⟨_, _, hth⟩ := step_localGet hth
  simp only [setAt, beq_iff_eq, show (3 : Nat) ≠ 5 by decide, show (3 : Nat) ≠ 4 by decide, ↓reduceIte] at hth
  rw [hl3] at hth
  have henv130 : envM 130 = some { numParams := 5, numResults := 1, rawBytes := rawBody_r2_subst_bvar_leaf } := by
    rw [h130]; rfl
  obtain ⟨_, _, argsL, _, resStL, retValsL, _, _, _, hpopL, _, hcallL, htakeL, hth⟩ :=
    step_call henv130 decode_r2_subst_bvar_leaf hth
  simp only [popArgs] at hpopL
  obtain ⟨hargsL, hcsL⟩ := Prod.mk.inj (Option.some.inj hpopL)
  rw [← hargsL] at hcallL; rw [← hcsL] at hth
  simp only [List.nil_append, List.cons_append] at hcallL
  obtain ⟨_, hstkL, hgL, hmL⟩ := eval_r2_subst_bvar_leaf_zero hcallL
  rw [hstkL] at htakeL; simp only [takeResults] at htakeL; cases htakeL
  obtain ⟨rfl, rfl⟩ := step_ret hth
  rcases hrest with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
  · cases h1
  · cases h1
  · cases h1
  · simp only [List.append_nil] at hstk
    have hres : res = m.read32 sp := (List.cons.inj hstk).1.symm
    rw [hres]
    refine ⟨rfl, hg'.symm.trans hgL, hm'.symm.trans hmL, ?_⟩
    rw [heBvar]
    simp only [VExpr.instantiate1, VExpr.instantiate1At, Nat.not_lt_zero, ↓reduceIte]
    exact (VExpr.liftBVars_zero 0 (A.denoteExpr (m.read32 sp))).symm


end Proofs.VerticalF2Entry
