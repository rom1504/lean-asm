import Proofs.Completeness.DefEqStructComplete
import Proofs.WhnfDefEqSound.DefEqLeaf
import Proofs.WhnfDefEqSound.DefEqStruct

/-!
  `Proofs.Completeness.DefEqHelpersComplete` — Real-Bytecode DefEq Sub-Helper Completeness
  on `Generated.All.allKernelEnv` under size-indexed `ArenaBudget` + `ArenaMono` + `CompleteState`:
  1. `$r2_def_eq_leaf` (`spec_193`, 75 B): non-leaf `-1` (zero-contract), `Sort` (equal-ptr zero-contract
     + general `$r2_level_is_equiv`), and `BVar` (zero-contract).
  2. `$r2_levels_equiv` (`spec_178`, 91 B): equal-pointer (zero-contract) + general `$r2_level_is_equiv`.
  3. `$r2_is_def_eq_spine` (`spec_192`, 301 B): `App`-spine congruence.
-/

namespace Proofs.Completeness

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated.Vertical Generated.All Generated.Decoded
open Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf Proofs.VerticalMid
open VerticalSoundness Proofs.VerticalF2 VerticalSoundnessF2
open Proofs.VerticalF3 VerticalSoundnessF3 Proofs.DeclAlloc Proofs.ArenaAlloc
open Proofs.InitValid Proofs.WhnfDefEqSound

set_option maxRecDepth 8192 in
/-- `DefEqLeafEnv` witness for real `Generated.All.allKernelEnv`. -/
theorem defEqLeafEnv_allKernelEnv : DefEqLeafEnv allKernelEnv :=
  { h123 := rfl, h124 := rfl, h177 := rfl, h178 := rfl, h189 := rfl, h193 := rfl }

-- =============================================================================
-- 1. `$r2_def_eq_leaf` (`spec_193`, 75 B)
-- =============================================================================

/-- **Zero-Contract `$r2_def_eq_leaf` (`spec_193`, 75 B) Non-Leaf Discharge on `allKernelEnv`**:
    for any non-leaf tag (`tag ∉ {0, 2, 8, 9}`, e.g. `Const = 3`, `App = 4`, `Lam = 5`, `ForallE = 6`),
    returns `[0xFFFFFFFF]` with zero memory/global writes. Discharges `hLeafNeg` in `DefEqStructContract`. -/
theorem r2_def_eq_leaf_nonleaf_allKernelEnv
    {m : ByteMem} {g : Nat → UInt32} (e1 e2 tag : UInt32)
    (ht0 : tag ≠ 0) (ht2 : tag ≠ 2) (ht8 : tag ≠ 8) (ht9 : tag ≠ 9) :
    ∃ bL : FuncBody, Decode.decodeBody spec_193.rawBytes = some bL ∧
      WasmTriple allKernelEnv (fun st => st = ⟨initLocals [e1, e2, tag], g, m, []⟩) bL.instrs
        (FuncPost (fun st' => st'.stack = [0xFFFFFFFF] ∧ st'.globals = g ∧ st'.mem = m)) := by
  refine ⟨⟨0, WhnfDefEqSound.r2DefEqLeafInstrs⟩, WhnfDefEqSound.decode_r2_def_eq_leaf, ?_⟩
  rintro _ rfl; unfold WhnfDefEqSound.r2DefEqLeafInstrs FuncPost
  apply wp_localGet; apply wp_i32Const; apply wp_i32Eq; wasm_norm
  apply wp_ifElse_false (by simp [beq_false_of_ne ht2, boolToU32]); apply wp_nil
  apply wp_localGet; apply wp_i32Const; apply wp_i32Eq; wasm_norm
  apply wp_ifElse_false (by simp [beq_false_of_ne ht8, boolToU32]); apply wp_nil
  apply wp_localGet; apply wp_i32Const; apply wp_i32Eq; wasm_norm
  apply wp_ifElse_false (by simp [beq_false_of_ne ht9, boolToU32]); apply wp_nil
  apply wp_localGet; apply wp_i32Eqz; wasm_norm
  apply wp_ifElse_false (by simp [beq_false_of_ne ht0, boolToU32]); apply wp_nil
  apply wp_i32Const; apply wp_nil; exact ⟨Or.inl rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 8192 in
/-- **Zero-Contract `$r2_def_eq_leaf` (`spec_193`, 75 B) `Sort` Equal-Level-Pointer Discharge**
    on `allKernelEnv` under `ArenaBudget` + `ArenaMono` + `CompleteState`. -/
theorem r2_def_eq_leaf_sort_eq_allKernelEnv
    {m g env lRem eRem dRem} (S : CompleteState m g env) (B : ArenaBudget m g lRem eRem dRem)
    {e1 e2 : UInt32} (h1V : S.f3.arena.exprValid e1) (h2V : S.f3.arena.exprValid e2)
    (hlEq : m.read32 (exprAddr e1 + 4) = m.read32 (exprAddr e2 + 4)) :
    ∃ bL : FuncBody, Decode.decodeBody spec_193.rawBytes = some bL ∧
      WasmTriple allKernelEnv (fun st => st = ⟨initLocals [e1, e2, 2], g, m, []⟩) bL.instrs
        (FuncPost (fun st' => st'.stack = [1] ∧ ArenaBudget st'.mem st'.globals lRem eRem dRem ∧
          ∃ S2 : CompleteState st'.mem st'.globals env, ArenaMono S.f3.arena S2.f3.arena)) := by
  have h124 : allKernelEnv FuncId.r2_expr_a = some spec_124 := rfl
  have h177 : allKernelEnv FuncId.r2_level_is_equiv = some spec_177 := rfl
  have hDec124 : Decode.decodeBody spec_124.rawBytes = some ⟨0, [.i32Const 0x06800004, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]⟩ := rfl
  refine ⟨⟨0, WhnfDefEqSound.r2DefEqLeafInstrs⟩, WhnfDefEqSound.decode_r2_def_eq_leaf, ?_⟩
  rintro _ rfl; unfold WhnfDefEqSound.r2DefEqLeafInstrs FuncPost
  apply wp_localGet; apply wp_i32Const; apply wp_i32Eq; wasm_norm
  apply wp_ifElse_true (by decide); apply wp_localGet; wasm_norm
  refine wp_call h124 hDec124 (by rfl) (r2_expr_field_triple allKernelEnv S.f3.arena (off := 4) rfl (by decide) h1V _ rfl) ?_
  rintro st1 ⟨hstk1, hg1, hm1⟩; rw [hg1, hm1]; refine ⟨[m.read32 (exprAddr e1 + 4)], by simp [hstk1, spec_124, takeResults], ?_⟩
  apply wp_localGet; wasm_norm
  refine wp_call h124 hDec124 (by rfl) (r2_expr_field_triple allKernelEnv S.f3.arena (off := 4) rfl (by decide) h2V _ rfl) ?_
  rintro st2 ⟨hstk2, hg2, hm2⟩; rw [hg2, hm2]; refine ⟨[m.read32 (exprAddr e1 + 4)], by simp [hstk2, spec_124, takeResults, hlEq], ?_⟩
  refine wp_call h177 decode_r2_level_is_equiv (by rfl) (r2_level_is_equiv_refl_triple allKernelEnv S.f3.arena _ _ rfl) ?_
  rintro st3 ⟨hstk3, hg3, hm3, _⟩; rw [hg3, hm3]; refine ⟨[1], by simp [hstk3, spec_177, takeResults], ?_⟩
  apply wp_ret; exact ⟨Or.inr trivial, rfl, B, S, ArenaMono.refl S.f3.arena⟩

set_option maxRecDepth 8192 in
/-- **General `$r2_def_eq_leaf` (`spec_193`, 75 B) `Sort` Completeness on `allKernelEnv`**. -/
theorem r2_def_eq_leaf_sort_complete_allKernelEnv
    {m g env lRem eRem dRem} (S : CompleteState m g env)
    {e1 e2 : UInt32} (h1V : S.f3.arena.exprValid e1) (h2V : S.f3.arena.exprValid e2)
    (hLvlEq : WasmTriple allKernelEnv
      (fun st => st = ⟨initLocals [m.read32 (exprAddr e1 + 4), m.read32 (exprAddr e2 + 4)], g, m, []⟩)
      r2LevelIsEquivInstrs
      (FuncPost (fun st' => st'.stack = [1] ∧ ArenaBudget st'.mem st'.globals lRem eRem dRem ∧
        ∃ S2 : CompleteState st'.mem st'.globals env, ArenaMono S.f3.arena S2.f3.arena))) :
    ∃ bL : FuncBody, Decode.decodeBody spec_193.rawBytes = some bL ∧
      WasmTriple allKernelEnv (fun st => st = ⟨initLocals [e1, e2, 2], g, m, []⟩) bL.instrs
        (FuncPost (fun st' => st'.stack = [1] ∧ ArenaBudget st'.mem st'.globals lRem eRem dRem ∧
          ∃ S2 : CompleteState st'.mem st'.globals env, ArenaMono S.f3.arena S2.f3.arena)) := by
  have h124 : allKernelEnv FuncId.r2_expr_a = some spec_124 := rfl
  have h177 : allKernelEnv FuncId.r2_level_is_equiv = some spec_177 := rfl
  have hDec124 : Decode.decodeBody spec_124.rawBytes = some ⟨0, [.i32Const 0x06800004, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]⟩ := rfl
  refine ⟨⟨0, WhnfDefEqSound.r2DefEqLeafInstrs⟩, WhnfDefEqSound.decode_r2_def_eq_leaf, ?_⟩
  rintro _ rfl; unfold WhnfDefEqSound.r2DefEqLeafInstrs FuncPost
  apply wp_localGet; apply wp_i32Const; apply wp_i32Eq; wasm_norm
  apply wp_ifElse_true (by decide); apply wp_localGet; wasm_norm
  refine wp_call h124 hDec124 (by rfl) (r2_expr_field_triple allKernelEnv S.f3.arena (off := 4) rfl (by decide) h1V _ rfl) ?_
  rintro st1 ⟨hstk1, hg1, hm1⟩; rw [hg1, hm1]; refine ⟨[m.read32 (exprAddr e1 + 4)], by simp [hstk1, spec_124, takeResults], ?_⟩
  apply wp_localGet; wasm_norm
  refine wp_call h124 hDec124 (by rfl) (r2_expr_field_triple allKernelEnv S.f3.arena (off := 4) rfl (by decide) h2V _ rfl) ?_
  rintro st2 ⟨hstk2, hg2, hm2⟩; rw [hg2, hm2]; refine ⟨[m.read32 (exprAddr e2 + 4)], by simp [hstk2, spec_124, takeResults], ?_⟩
  refine wp_call h177 decode_r2_level_is_equiv (by rfl) (hLvlEq _ rfl) ?_
  rintro st3 ⟨hstk3, B2, S2, hMono2⟩; refine ⟨[1], by simp [hstk3, spec_177, takeResults], ?_⟩
  apply wp_ret; exact ⟨Or.inr trivial, rfl, B2, S2, hMono2⟩

/-- **Zero-Contract `$r2_def_eq_leaf` (`spec_193`, 75 B) `BVar` Discharge on `allKernelEnv`**. -/
theorem r2_def_eq_leaf_bvar_eq_allKernelEnv
    {m g env lRem eRem dRem} (S : CompleteState m g env) (B : ArenaBudget m g lRem eRem dRem)
    {e1 e2 : UInt32} {idx : Nat}
    (h1V : S.f3.arena.exprValid e1) (h2V : S.f3.arena.exprValid e2)
    (h1D : S.f3.arena.denoteExpr e1 = .bvar idx) (h2D : S.f3.arena.denoteExpr e2 = .bvar idx) :
    ∃ bL : FuncBody, Decode.decodeBody spec_193.rawBytes = some bL ∧
      WasmTriple allKernelEnv (fun st => st = ⟨initLocals [e1, e2, 0], g, m, []⟩) bL.instrs
        (FuncPost (fun st' => st'.stack = [1] ∧ ArenaBudget st'.mem st'.globals lRem eRem dRem ∧
          ∃ S2 : CompleteState st'.mem st'.globals env, ArenaMono S.f3.arena S2.f3.arena)) := by
  refine ⟨⟨0, WhnfDefEqSound.r2DefEqLeafInstrs⟩, WhnfDefEqSound.decode_r2_def_eq_leaf, ?_⟩
  exact hoare_conseq_post (r2_def_eq_leaf_bvar_triple defEqLeafEnv_allKernelEnv S.f3.arena h1V h2V h1D h2D)
    (fun _ _ ⟨hc, hstk, hg, hm, _⟩ => ⟨hc, hstk, by rw [hg, hm]; exact B, by rw [hg, hm]; exact ⟨S, ArenaMono.refl _⟩⟩)

-- =============================================================================
-- 2. `$r2_levels_equiv` (`spec_178`, 91 B)
-- =============================================================================

/-- **Zero-Contract `$r2_levels_equiv` (`spec_178`, 91 B) Equal-Pointer Discharge** on `allKernelEnv`. -/
theorem r2_levels_equiv_eq_allKernelEnv
    {m g env lRem eRem dRem} (S : CompleteState m g env) (B : ArenaBudget m g lRem eRem dRem)
    {off1 off2 len : UInt32}
    (hbd1 : len.toNat = 0 ∨ (0x2C ≤ off1.toNat ∧ off1.toNat + len.toNat * 4 ≤ 0x36000000))
    (hbd2 : len.toNat = 0 ∨ (0x2C ≤ off2.toNat ∧ off2.toNat + len.toNat * 4 ≤ 0x36000000))
    (hpw : ∀ j : Nat, j < len.toNat →
      m.read32 (off1 + (UInt32.ofNat j <<< 2)) = m.read32 (off2 + (UInt32.ofNat j <<< 2))) :
    ∃ bLv : FuncBody, Decode.decodeBody spec_178.rawBytes = some bLv ∧
      WasmTriple allKernelEnv (fun st => st = ⟨initLocals [off1, len, off2, len], g, m, []⟩) bLv.instrs
        (FuncPost (fun st' => st'.stack = [1] ∧ ArenaBudget st'.mem st'.globals lRem eRem dRem ∧
          ∃ S2 : CompleteState st'.mem st'.globals env, ArenaMono S.f3.arena S2.f3.arena)) := by
  refine ⟨⟨3, r2LevelsEquivInstrs⟩, decode_r2_levels_equiv, ?_⟩
  exact hoare_conseq_post (r2_levels_equiv_eq_triple S.f3.arena hbd1 hbd2 hpw)
    (fun _ _ ⟨hc, hstk, hg, hm, _⟩ => ⟨hc, hstk, by rw [hg, hm]; exact B, by rw [hg, hm]; exact ⟨S, ArenaMono.refl _⟩⟩)

set_option maxRecDepth 8192 in
/-- **General `$r2_levels_equiv` (`spec_178`, 91 B) Completeness on `allKernelEnv`**. -/
theorem r2_levels_equiv_complete_allKernelEnv
    {m g env lRem eRem dRem} (S : CompleteState m g env) (B : ArenaBudget m g lRem eRem dRem)
    {off1 off2 len : UInt32}
    (hbd1 : len.toNat = 0 ∨ (0x2C ≤ off1.toNat ∧ off1.toNat + len.toNat * 4 ≤ 0x36000000))
    (hbd2 : len.toNat = 0 ∨ (0x2C ≤ off2.toNat ∧ off2.toNat + len.toNat * 4 ≤ 0x36000000))
    (hpw : ∀ j : Nat, j < len.toNat →
      let l1 := m.read32 (off1 + (UInt32.ofNat j <<< 2))
      let l2 := m.read32 (off2 + (UInt32.ofNat j <<< 2))
      l1 = l2 ∨ WasmTriple allKernelEnv (fun st => st = ⟨initLocals [l1, l2], g, m, []⟩) r2LevelIsEquivInstrs
        (FuncPost (fun st' => st'.stack = [1] ∧ st'.globals = g ∧ st'.mem = m))) :
    ∃ bLv : FuncBody, Decode.decodeBody spec_178.rawBytes = some bLv ∧
      WasmTriple allKernelEnv (fun st => st = ⟨initLocals [off1, len, off2, len], g, m, []⟩) bLv.instrs
        (FuncPost (fun st' => st'.stack = [1] ∧ ArenaBudget st'.mem st'.globals lRem eRem dRem ∧
          ∃ S2 : CompleteState st'.mem st'.globals env, ArenaMono S.f3.arena S2.f3.arena)) := by
  have h177 : allKernelEnv FuncId.r2_level_is_equiv = some spec_177 := rfl
  have hsz := S.f3.arena.mem_size; have hms : Kernel.memSizeBytes = 2147483648 := rfl
  refine ⟨⟨3, r2LevelsEquivInstrs⟩, decode_r2_levels_equiv, ?_⟩
  rintro _ rfl; unfold r2LevelsEquivInstrs FuncPost
  apply wp_localGet; apply wp_localGet; apply wp_i32Ne; wasm_norm
  apply wp_ifElse_false (by simp [boolToU32]); apply wp_nil
  apply wp_i32Const; apply wp_localSet; apply wp_block
  let Inv : StatePred := fun s => s.globals = g ∧ s.mem = m ∧ s.stack = [] ∧
    s.locals 0 = off1 ∧ s.locals 1 = len ∧ s.locals 2 = off2 ∧ (s.locals 4).toNat ≤ len.toNat
  refine wp_loop Inv (fun s => len.toNat - (s.locals 4).toNat)
    ⟨rfl, rfl, rfl, by simp [setAt, initLocals], by simp [setAt, initLocals], by simp [setAt, initLocals], by simp [setAt]⟩ ?_
  intro k s ⟨⟨hgs, hmS, hstkS, hl0, hl1, hl2, hl4⟩, hmeas⟩
  rcases s with ⟨loc, gs, ms, stks⟩; dsimp only at hgs hmS hstkS hl0 hl1 hl2 hl4 hmeas; cases hgs; cases hmS; cases hstkS
  apply wp_localGet; apply wp_localGet; rw [hl1]; apply wp_i32GeU
  by_cases hdone : len.toNat ≤ (loc 4).toNat
  · have hgeT : (boolToU32 (decide (len ≤ loc 4)) != 0) = true := by
      have : len ≤ loc 4 := by rw [UInt32.le_iff_toNat_le]; exact hdone
      simp [this, boolToU32]
    refine wp_brIf (fun _ => by apply wp_i32Const; apply wp_nil; exact ⟨Or.inl rfl, rfl, B, S, ArenaMono.refl _⟩)
      (fun h => by rw [hgeT] at h; cases h)
  · have hlt : (loc 4).toNat < len.toNat := by omega
    have hgeF : (boolToU32 (decide (len ≤ loc 4)) != 0) = false := by
      have : ¬(len ≤ loc 4) := by rw [UInt32.le_iff_toNat_le]; omega
      simp [this, boolToU32]
    refine wp_brIf (fun h => by rw [hgeF] at h; cases h) (fun _ => ?_)
    have hlenNe0 : len.toNat ≠ 0 := by omega
    rcases hbd1 with h0 | ⟨ho1Lo, ho1Hi⟩; · exact absurd h0 hlenNe0
    rcases hbd2 with h0 | ⟨ho2Lo, ho2Hi⟩; · exact absurd h0 hlenNe0
    have h2s : (2 : UInt32) &&& 31 = 2 := by decide
    have hsh : (loc 4 <<< (2 : UInt32)).toNat = (loc 4).toNat * 4 := by
      rw [UInt32.toNat_shiftLeft]; have : (2 : UInt32).toNat % 32 = 2 := by decide
      rw [this, Nat.shiftLeft_eq]; simp only [Nat.pow_succ, Nat.pow_zero]; omega
    have ha1 : (off1 + (loc 4 <<< 2)).toNat = off1.toNat + (loc 4).toNat * 4 := by
      rw [UInt32.toNat_add, hsh, Nat.mod_eq_of_lt (by omega)]
    have ha2 : (off2 + (loc 4 <<< 2)).toNat = off2.toNat + (loc 4).toNat * 4 := by
      rw [UInt32.toNat_add, hsh, Nat.mod_eq_of_lt (by omega)]
    apply wp_localGet; rw [hl0]; apply wp_localGet; apply wp_i32Const; apply wp_i32Shl; apply wp_i32Add
    rw [h2s]; apply wp_i32Load0 (by omega); apply wp_localSet
    apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl2]
    apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    apply wp_i32Const; apply wp_i32Shl; apply wp_i32Add; rw [h2s]; apply wp_i32Load0 (by omega); apply wp_localSet
    apply wp_localGet; apply wp_localGet; simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    apply wp_i32Ne
    have hU : UInt32.ofNat (loc 4).toNat = loc 4 := UInt32.ofNat_toNat
    have hp := hpw (loc 4).toNat hlt; dsimp only at hp; rw [hU] at hp
    have hNext : WasmWP allKernelEnv [.localGet 4, .i32Const 1, .i32Add, .localSet 4, .br 0]
        ⟨setAt (setAt loc 5 (m.read32 (off1 + (loc 4 <<< 2)))) 6 (m.read32 (off2 + (loc 4 <<< 2))), g, m, []⟩
        (fun c st' => c = .br 0 ∧ Inv st' ∧ len.toNat - (st'.locals 4).toNat < k) := by
      apply wp_localGet; apply wp_i32Const; apply wp_i32Add; apply wp_localSet; apply wp_br
      have h4p1 : (loc 4 + 1).toNat = (loc 4).toNat + 1 := by
        rw [UInt32.toNat_add]; have : (1 : UInt32).toNat = 1 := rfl; omega
      refine ⟨rfl, ⟨rfl, rfl, rfl, by simp [setAt, hl0], by simp [setAt, hl1], by simp [setAt, hl2],
        by simp [setAt, h4p1]; omega⟩, by simp [setAt, h4p1]; omega⟩
    rcases hp with hEq | hTr
    · apply wp_ifElse_false (by simp [hEq, boolToU32]); apply wp_nil
      exact wp_conseq hNext (fun c st' h => by rcases h with ⟨rfl, hInv, hlt⟩; exact ⟨hInv, hlt⟩)
    · by_cases hEq : m.read32 (off1 + (loc 4 <<< 2)) = m.read32 (off2 + (loc 4 <<< 2))
      · apply wp_ifElse_false (by simp [hEq, boolToU32]); apply wp_nil
        exact wp_conseq hNext (fun c st' h => by rcases h with ⟨rfl, hInv, hlt⟩; exact ⟨hInv, hlt⟩)
      · apply wp_ifElse_true (by simp [bne_iff_ne, hEq, boolToU32])
        apply wp_localGet; apply wp_localGet; simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
        refine wp_call h177 decode_r2_level_is_equiv (by rfl) (hTr _ rfl) ?_
        rintro stL ⟨hstkL, hgL, hmL⟩; rw [hgL, hmL]; refine ⟨[1], by simp [hstkL, spec_177, takeResults], ?_⟩
        apply wp_i32Eqz; apply wp_ifElse_false (by decide); apply wp_nil; apply wp_nil
        exact wp_conseq hNext (fun c st' h => by rcases h with ⟨rfl, hInv, hlt⟩; exact ⟨hInv, hlt⟩)

-- =============================================================================
-- 3. `$r2_is_def_eq_spine` (`spec_192`, 301 B)
-- =============================================================================

set_option maxRecDepth 8192 in
private theorem r2_strip_mdata_nomd_triple {m g env} (A : ArenaValid m g env []) {e : UInt32}
    (heV : A.exprValid e) (hNoMd : (A.denoteExpr e).tag ≠ 11) :
    WasmTriple allKernelEnv (fun st => st = ⟨initLocals [e], g, m, []⟩) r2StripMdataInstrs
      (FuncPost (fun st' => st'.stack = [e] ∧ st'.globals = g ∧ st'.mem = m)) := by
  rintro _ rfl; unfold r2StripMdataInstrs FuncPost
  apply wp_block; refine wp_loop (fun s => s = ⟨initLocals [e], g, m, []⟩) (fun _ => 0) rfl ?_
  intro k; rintro _ ⟨rfl, _⟩; apply wp_localGet; wasm_norm
  refine wp_call (show allKernelEnv FuncId.r2_expr_tag = some { numParams := 1, numResults := 1, rawBytes := rawBody_r2_expr_tag } from rfl)
    DeclAlloc.decode_r2_expr_tag (by rfl) (r2_expr_tag_triple allKernelEnv A heV _ rfl) ?_
  rintro st1 ⟨hstk1, hg1, hm1⟩; rw [hg1, hm1]; refine ⟨[(A.denoteExpr e).tag], by simp [hstk1, takeResults], ?_⟩
  apply wp_i32Const; apply wp_i32Ne
  refine wp_brIf (fun _ => by apply wp_localGet; wasm_norm; apply wp_nil; exact ⟨Or.inl rfl, rfl, rfl, rfl⟩)
    (fun h => by simp [bne_iff_ne, hNoMd, boolToU32] at h)

set_option maxRecDepth 8192 in
/-- **Real-Bytecode `$r2_is_def_eq_spine` (`spec_192`, 301 B) Completeness on `allKernelEnv`**
    for `App(f, a1)` vs `App(f, a2)` (same head `f`, non-MData) under `ArenaBudget` + `ArenaMono`
    + `CompleteState`. Directly discharges `hSpine` in `DefEqStructContract.app`. -/
theorem r2_is_def_eq_spine_app1_complete_allKernelEnv
    {m g env lRem eRem dRem} (S : CompleteState m g env) (B : ArenaBudget m g lRem eRem dRem)
    {e1 e2 headIsConst : UInt32}
    (h1V : S.f3.arena.exprValid e1) (h2V : S.f3.arena.exprValid e2) (hne : e1 ≠ e2)
    (ht1 : (S.f3.arena.denoteExpr e1).tag = 4) (ht2 : (S.f3.arena.denoteExpr e2).tag = 4)
    (hfV : S.f3.arena.exprValid (m.read32 (exprAddr e1 + 4)))
    (hfEq : m.read32 (exprAddr e1 + 4) = m.read32 (exprAddr e2 + 4))
    (hfNoMd : (S.f3.arena.denoteExpr (m.read32 (exprAddr e1 + 4))).tag ≠ 11)
    (hArg : m.read32 (exprAddr e1 + 8) = m.read32 (exprAddr e2 + 8) ∨
      ∃ bDeq : FuncBody, Decode.decodeBody spec_203.rawBytes = some bDeq ∧
        WasmTriple allKernelEnv
          (fun st => st = ⟨initLocals [m.read32 (exprAddr e1 + 8), m.read32 (exprAddr e2 + 8)], g, m, []⟩)
          bDeq.instrs
          (FuncPost (fun st' => st'.stack = [1] ∧ ArenaBudget st'.mem st'.globals lRem eRem dRem ∧
            ∃ S2 : CompleteState st'.mem st'.globals env, ArenaMono S.f3.arena S2.f3.arena ∧
              st'.mem.read32 (exprAddr e1 + 4) = m.read32 (exprAddr e1 + 4) ∧
              st'.mem.read32 (exprAddr e2 + 4) = m.read32 (exprAddr e2 + 4)))) :
    ∃ bSp : FuncBody, Decode.decodeBody spec_192.rawBytes = some bSp ∧
      WasmTriple allKernelEnv (fun st => st = ⟨initLocals [e1, e2, headIsConst], g, m, []⟩) bSp.instrs
        (FuncPost (fun st' => st'.stack = [1] ∧ ArenaBudget st'.mem st'.globals lRem eRem dRem ∧
          ∃ S2 : CompleteState st'.mem st'.globals env, ArenaMono S.f3.arena S2.f3.arena)) := by
  have h123 : allKernelEnv FuncId.r2_expr_tag = some { numParams := 1, numResults := 1, rawBytes := rawBody_r2_expr_tag } := rfl
  have h124 : allKernelEnv FuncId.r2_expr_a = some spec_124 := rfl
  have h125 : allKernelEnv FuncId.r2_expr_b = some spec_125 := rfl
  have h189 : allKernelEnv FuncId.r2_strip_mdata = some spec_189 := rfl
  have h203 : allKernelEnv FuncId.is_def_eq = some spec_203 := rfl
  have hDec124 : Decode.decodeBody spec_124.rawBytes = some ⟨0, [.i32Const 0x06800004, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]⟩ := rfl
  have hDec192 : Decode.decodeBody spec_192.rawBytes = some ⟨7, r2IsDefEqSpineInstrs⟩ := by
    have hEx : ∃ b, Decode.decodeBody spec_192.rawBytes = some b := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ := hEx; rw [decode_r2_is_def_eq_spine hb] at hb; exact hb
  have hNoMd1 : (S.f3.arena.denoteExpr e1).tag ≠ 11 := by rw [ht1]; decide
  have hNoMd2 : (S.f3.arena.denoteExpr e2).tag ≠ 11 := by rw [ht2]; decide
  refine ⟨⟨7, r2IsDefEqSpineInstrs⟩, hDec192, ?_⟩
  rintro _ rfl; unfold r2IsDefEqSpineInstrs r2SpinePart1 r2SpinePart2 r2SpinePart3 FuncPost
  simp only [List.cons_append, List.nil_append]
  apply wp_localGet; wasm_norm
  refine wp_call h189 decode_r2_strip_mdata (by rfl) (r2_strip_mdata_nomd_triple S.f3.arena h1V hNoMd1 _ rfl) ?_
  rintro st1 ⟨hstk1, hg1, hm1⟩; rw [hg1, hm1]; refine ⟨[e1], by simp [hstk1, spec_189, takeResults], ?_⟩; apply wp_localSet
  apply wp_localGet; wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  refine wp_call h189 decode_r2_strip_mdata (by rfl) (r2_strip_mdata_nomd_triple S.f3.arena h2V hNoMd2 _ rfl) ?_
  rintro st2 ⟨hstk2, hg2, hm2⟩; rw [hg2, hm2]; refine ⟨[e2], by simp [hstk2, spec_189, takeResults], ?_⟩; apply wp_localSet
  apply wp_localGet; apply wp_localGet; simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  apply wp_i32Eq; apply wp_ifElse_false (by simp [beq_false_of_ne hne, boolToU32]); apply wp_nil
  apply wp_i32Const; apply wp_localSet; apply wp_block
  refine wp_loop (fun s => s = ⟨_, g, m, []⟩) (fun _ => 0) rfl ?_
  intro k; rintro _ ⟨rfl, _⟩
  apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  refine wp_call h123 DeclAlloc.decode_r2_expr_tag (by rfl) (r2_expr_tag_triple allKernelEnv S.f3.arena h1V _ rfl) ?_
  rintro stT1 ⟨hstkT1, hgT1, hmT1⟩; rw [hgT1, hmT1]; refine ⟨[4], by simp [hstkT1, takeResults, ht1], ?_⟩; apply wp_localSet
  apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  refine wp_call h123 DeclAlloc.decode_r2_expr_tag (by rfl) (r2_expr_tag_triple allKernelEnv S.f3.arena h2V _ rfl) ?_
  rintro stT2 ⟨hstkT2, hgT2, hmT2⟩; rw [hgT2, hmT2]; refine ⟨[4], by simp [hstkT2, takeResults, ht2], ?_⟩; apply wp_localSet
  apply wp_localGet; apply wp_i32Const; apply wp_i32Ne; apply wp_localGet; apply wp_i32Const; apply wp_i32Ne; apply wp_i32Or
  simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  refine wp_brIf (fun h => by simp [boolToU32] at h) (fun _ => ?_)
  apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  refine wp_call h124 hDec124 (by rfl) (r2_expr_field_triple allKernelEnv S.f3.arena (off := 4) rfl (by decide) h1V _ rfl) ?_
  rintro stA1 ⟨hstkA1, hgA1, hmA1⟩; rw [hgA1, hmA1]; refine ⟨[m.read32 (exprAddr e1 + 4)], by simp [hstkA1, spec_124, takeResults], ?_⟩
  refine wp_call h189 decode_r2_strip_mdata (by rfl) (r2_strip_mdata_nomd_triple S.f3.arena hfV hfNoMd _ rfl) ?_
  rintro stS1 ⟨hstkS1, hgS1, hmS1⟩; rw [hgS1, hmS1]; refine ⟨[m.read32 (exprAddr e1 + 4)], by simp [hstkS1, spec_189, takeResults], ?_⟩; apply wp_localSet
  apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  refine wp_call h124 hDec124 (by rfl) (r2_expr_field_triple allKernelEnv S.f3.arena (off := 4) rfl (by decide) h2V _ rfl) ?_
  rintro stA2 ⟨hstkA2, hgA2, hmA2⟩; rw [hgA2, hmA2]; refine ⟨[m.read32 (exprAddr e2 + 4)], by simp [hstkA2, spec_124, takeResults], ?_⟩
  rw [← hfEq]
  refine wp_call h189 decode_r2_strip_mdata (by rfl) (r2_strip_mdata_nomd_triple S.f3.arena hfV hfNoMd _ rfl) ?_
  rintro stS2 ⟨hstkS2, hgS2, hmS2⟩; rw [hgS2, hmS2]; refine ⟨[m.read32 (exprAddr e1 + 4)], by simp [hstkS2, spec_189, takeResults], ?_⟩; apply wp_localSet
  apply wp_localGet; apply wp_i32Const; apply wp_i32Add; apply wp_localSet
  apply wp_localGet; apply wp_localGet; simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  apply wp_i32Eq
  refine wp_brIf (fun _ => ?_) (fun h => by simp [boolToU32] at h)
  apply wp_localGet; apply wp_localGet; simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  apply wp_i32Ne; apply wp_ifElse_false (by simp [boolToU32]); apply wp_nil
  apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, initLocals, List.getD, List.getElem?_cons_zero, Option.getD_some]
  refine wp_call h189 decode_r2_strip_mdata (by rfl) (r2_strip_mdata_nomd_triple S.f3.arena h1V hNoMd1 _ rfl) ?_
  rintro st3 ⟨hstk3, hg3, hm3⟩; rw [hg3, hm3]; refine ⟨[e1], by simp [hstk3, spec_189, takeResults], ?_⟩; apply wp_localSet
  apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, initLocals, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
  refine wp_call h189 decode_r2_strip_mdata (by rfl) (r2_strip_mdata_nomd_triple S.f3.arena h2V hNoMd2 _ rfl) ?_
  rintro st4 ⟨hstk4, hg4, hm4⟩; rw [hg4, hm4]; refine ⟨[e2], by simp [hstk4, spec_189, takeResults], ?_⟩; apply wp_localSet
  apply wp_block
  let Inv3 : StatePred := fun s => s.stack = [] ∧
    ((s.locals 9 = 1 ∧ s.locals 3 = e1 ∧ s.locals 4 = e2 ∧ s.globals = g ∧ s.mem = m) ∨
     (s.locals 9 = 0 ∧ ArenaBudget s.mem s.globals lRem eRem dRem ∧
       ∃ S2 : CompleteState s.mem s.globals env, ArenaMono S.f3.arena S2.f3.arena))
  refine wp_loop Inv3 (fun s => (s.locals 9).toNat) ⟨rfl, Or.inl ⟨by simp [setAt], by simp [setAt], by simp [setAt], rfl, rfl⟩⟩ ?_
  intro k3 s ⟨⟨hstk3, hCase⟩, hmeas3⟩
  rcases s with ⟨loc3, g3, m3, stk3⟩; dsimp only at hstk3 hCase hmeas3; subst hstk3
  rcases hCase with ⟨hl9, hl3, hl4, hg3, hm3⟩ | ⟨hl9, hB2, S2, hMono2⟩
  · cases hg3; cases hm3
    apply wp_localGet; rw [hl9]; apply wp_i32Eqz
    refine wp_brIf (fun h => by simp [boolToU32] at h) (fun _ => ?_)
    apply wp_localGet; rw [hl3]
    refine wp_call h125 decode_r2_expr_b (by rfl) (r2_expr_field_triple allKernelEnv S.f3.arena (off := 8) rfl (by decide) h1V _ rfl) ?_
    rintro stB1 ⟨hstkB1, hgB1, hmB1⟩; rw [hgB1, hmB1]; refine ⟨[m.read32 (exprAddr e1 + 8)], by simp [hstkB1, spec_125, takeResults], ?_⟩; apply wp_localSet
    apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl4]
    refine wp_call h125 decode_r2_expr_b (by rfl) (r2_expr_field_triple allKernelEnv S.f3.arena (off := 8) rfl (by decide) h2V _ rfl) ?_
    rintro stB2 ⟨hstkB2, hgB2, hmB2⟩; rw [hgB2, hmB2]; refine ⟨[m.read32 (exprAddr e2 + 8)], by simp [hstkB2, spec_125, takeResults], ?_⟩; apply wp_localSet
    apply wp_localGet; apply wp_localGet; simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    apply wp_i32Ne
    have hStepTail : ∀ {m' g'} (S' : CompleteState m' g' env) (B' : ArenaBudget m' g' lRem eRem dRem),
        ArenaMono S.f3.arena S'.f3.arena →
        m'.read32 (exprAddr e1 + 4) = m.read32 (exprAddr e1 + 4) →
        m'.read32 (exprAddr e2 + 4) = m.read32 (exprAddr e2 + 4) →
        WasmWP allKernelEnv
          [.localGet 3, .call FuncId.r2_expr_a, .call FuncId.r2_strip_mdata, .localSet 3,
           .localGet 4, .call FuncId.r2_expr_a, .call FuncId.r2_strip_mdata, .localSet 4,
           .localGet 9, .i32Const 1, .i32Sub, .localSet 9, .br 0]
          ⟨setAt (setAt loc3 7 (m.read32 (exprAddr e1 + 8))) 8 (m.read32 (exprAddr e2 + 8)), g', m', []⟩
          (fun c st' => c = .br 0 ∧ Inv3 st' ∧ (st'.locals 9).toNat < k3) := by
      intro m' g' S' B' hM' hm1' hm2'
      obtain ⟨h1V', _⟩ := hM'.1 e1 h1V; obtain ⟨h2V', _⟩ := hM'.1 e2 h2V
      obtain ⟨hfV', hfD'⟩ := hM'.1 _ hfV; have hfNoMd' : (S'.f3.arena.denoteExpr (m.read32 (exprAddr e1 + 4))).tag ≠ 11 := by rw [hfD']; exact hfNoMd
      apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl3]
      refine wp_call h124 hDec124 (by rfl) (r2_expr_field_triple allKernelEnv S'.f3.arena (off := 4) rfl (by decide) h1V' _ rfl) ?_
      rintro stF1 ⟨hstkF1, hgF1, hmF1⟩; rw [hgF1, hmF1]; refine ⟨[m.read32 (exprAddr e1 + 4)], by simp [hstkF1, spec_124, takeResults, hm1'], ?_⟩
      refine wp_call h189 decode_r2_strip_mdata (by rfl) (r2_strip_mdata_nomd_triple S'.f3.arena hfV' hfNoMd' _ rfl) ?_
      rintro stM1 ⟨hstkM1, hgM1, hmM1⟩; rw [hgM1, hmM1]; refine ⟨[m.read32 (exprAddr e1 + 4)], by simp [hstkM1, spec_189, takeResults], ?_⟩; apply wp_localSet
      apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl4]
      refine wp_call h124 hDec124 (by rfl) (r2_expr_field_triple allKernelEnv S'.f3.arena (off := 4) rfl (by decide) h2V' _ rfl) ?_
      rintro stF2 ⟨hstkF2, hgF2, hmF2⟩; rw [hgF2, hmF2]; refine ⟨[m.read32 (exprAddr e1 + 4)], by simp [hstkF2, spec_124, takeResults, hm2', hfEq], ?_⟩
      refine wp_call h189 decode_r2_strip_mdata (by rfl) (r2_strip_mdata_nomd_triple S'.f3.arena hfV' hfNoMd' _ rfl) ?_
      rintro stM2 ⟨hstkM2, hgM2, hmM2⟩; rw [hgM2, hmM2]; refine ⟨[m.read32 (exprAddr e1 + 4)], by simp [hstkM2, spec_189, takeResults], ?_⟩; apply wp_localSet
      apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl9]
      apply wp_i32Const; apply wp_i32Sub; apply wp_localSet; apply wp_br
      refine ⟨rfl, ⟨rfl, Or.inr ⟨by simp [setAt], B', S', hM'⟩⟩, by simp [setAt, hl9] at hmeas3 ⊢; omega⟩
    rcases hArg with hEq | ⟨bDeq, hDecDeq, hDeqTr⟩
    · apply wp_ifElse_false (by simp [hEq, boolToU32]); apply wp_nil
      exact wp_conseq (hStepTail S B (ArenaMono.refl _) rfl rfl) (fun c st' h => by rcases h with ⟨rfl, hInv, hlt⟩; exact ⟨hInv, hlt⟩)
    · by_cases hEq : m.read32 (exprAddr e1 + 8) = m.read32 (exprAddr e2 + 8)
      · apply wp_ifElse_false (by simp [hEq, boolToU32]); apply wp_nil
        exact wp_conseq (hStepTail S B (ArenaMono.refl _) rfl rfl) (fun c st' h => by rcases h with ⟨rfl, hInv, hlt⟩; exact ⟨hInv, hlt⟩)
      · apply wp_ifElse_true (by simp [bne_iff_ne, hEq, boolToU32])
        apply wp_localGet; apply wp_localGet; simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
        refine wp_call h203 hDecDeq (by rfl) (hDeqTr _ rfl) ?_
        rintro stD ⟨hstkD, B', S', hM', hm1', hm2'⟩; refine ⟨[1], by simp [hstkD, spec_203, takeResults], ?_⟩
        apply wp_i32Eqz; apply wp_ifElse_false (by decide); apply wp_nil; apply wp_nil
        exact wp_conseq (hStepTail S' B' hM' hm1' hm2') (fun c st' h => by rcases h with ⟨rfl, hInv, hlt⟩; exact ⟨hInv, hlt⟩)
  · apply wp_localGet; rw [hl9]; apply wp_i32Eqz
    refine wp_brIf (fun _ => by apply wp_i32Const; apply wp_nil; exact ⟨Or.inl rfl, rfl, hB2, S2, hMono2⟩)
      (fun h => by simp [boolToU32] at h)

end Proofs.Completeness
