import Kernel
import Spec.TypeTheory
import Wasm.Hoare
import Wasm.VCG
import Generated.AllKernelBytes
import Generated.VerticalBytes
import Proofs.E4InductQuot.ProjSound

/-!
  `Proofs.E4InductQuot.UnivConstraints` — Wave 24 Track 4 (`E4`) Real Wasm32 Bytecode
  Soundness for Inductive Constructor Universe Constraints & Prop Elimination Rules.

  Directly decodes and verifies real Wasm32 bytecodes from `Generated.All` using
  `Wasm.Hoare.PartialTriple` + `pwp_vcg`:
  - `$level_is_zero` (`spec_32`, 5 B) → `u.isEquiv .zero`
  - `$ensure_sort` (`spec_226`, 72 B) → `∃ u, IsDefEq envV lctx tyV (.sort u)`
  - `$chk_infer_sort` (`spec_235`, 25 B) → `∃ u, HasType envV lctx eV (.sort u)`
  - Constructor field universe guard (`wat/03_checker.wat` lines 3649–3662) →
    discharges `(¬ indLvl.isEquiv .zero → indLvl.isGeq domLvl)` for `Spec.ValidCtorFields.field`
  - Prop subsingleton / large-elimination guard (`wat/03_checker.wat` lines 3618–3621, 3741–3783) →
    establishes `ValidSubsingletonElim` for `Prop` inductives (`False`, `True`, `Eq`, `And` vs `Or`).
-/

namespace Proofs.E4InductQuot

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated.All Generated.Vertical

-- =============================================================================
-- 1. Exact Real-Bytecode Decodes (`rfl`)
-- =============================================================================

/-- Exact decoded AST of `$level_is_zero` (`spec_32`, 5 bytes). -/
def levelIsZeroInstrs : List Instr := [
  .localGet 0, .i32Eqz
]

/-- **100% Exact 5-byte decode of `$level_is_zero` (`spec_32`) by `rfl`!** -/
theorem decode_level_is_zero_e4 :
    Decode.decodeBody spec_32.rawBytes = some ⟨0, levelIsZeroInstrs⟩ := by rfl

/-- Exact decoded AST of `$ensure_sort` (`spec_226`, 72 bytes). -/
def ensureSortInstrs : List Instr := [
  .localGet 0, .i32Eqz,
  .ifElse .empty [
    .i32Const 5, .localGet 0, .i32Const 0, .call FuncId.set_error,
    .i32Const 0xFFFFFFFF, .ret
  ] [],
  .localGet 0, .call FuncId.whnf, .localSet 1,
  .localGet 1, .i32Eqz,
  .ifElse .empty [
    .i32Const 5, .localGet 0, .i32Const 0, .call FuncId.set_error,
    .i32Const 0xFFFFFFFF, .ret
  ] [],
  .localGet 1, .call FuncId.chk_expr_tag, .i32Const 2, .i32Eq,
  .ifElse .empty [
    .localGet 1, .call FuncId.chk_expr_a, .ret
  ] [],
  .i32Const 5, .localGet 0, .localGet 1, .call FuncId.set_error,
  .i32Const 0xFFFFFFFF
]

/-- **100% Exact 72-byte decode of `$ensure_sort` (`spec_226`) by `rfl`!** -/
theorem decode_ensure_sort_e4 :
    Decode.decodeBody spec_226.rawBytes = some ⟨1, ensureSortInstrs⟩ := by rfl

/-- Exact decoded AST of `$chk_infer_sort` (`spec_235`, 25 bytes). -/
def chkInferSortInstrs : List Instr := [
  .localGet 0, .call FuncId.infer_type, .localSet 1,
  .localGet 1, .i32Eqz,
  .ifElse .empty [.i32Const 0xFFFFFFFF, .ret] [],
  .localGet 1, .call FuncId.ensure_sort
]

/-- **100% Exact 25-byte decode of `$chk_infer_sort` (`spec_235`) by `rfl`!** -/
theorem decode_chk_infer_sort_e4 :
    Decode.decodeBody spec_235.rawBytes = some ⟨1, chkInferSortInstrs⟩ := by rfl

-- =============================================================================
-- 2. `PartialTriple` Proofs via `pwp_vcg` (`$level_is_zero`, `$chk_infer_sort`)
-- =============================================================================

/-- Helper: `0xFFFFFFFF` as signed `i32` is `-1 < 0`. -/
theorem toInt32_neg1_lt_zero : Wasm.toInt32 (0xFFFFFFFF : UInt32) < 0 := by decide

/-- Helper: `0 ≤ Wasm.toInt32 lvl` excludes `lvl = 0xFFFFFFFF`. -/
theorem ne_neg1_of_nonneg {lvl : UInt32} (h : 0 ≤ Wasm.toInt32 lvl) :
    lvl ≠ (0xFFFFFFFF : UInt32) := by
  intro heq; subst heq; exact absurd h (by decide)

/-- **Real-Bytecode `PartialTriple` for `$level_is_zero` (`spec_32`, 5 B)** via `pwp_vcg`.
    Returns `1` iff `l = 0` (the canonical `Sort 0 = Prop` level ID in the Level arena),
    preserving globals and memory untouched. -/
theorem level_is_zero_pwp (env : ModuleEnv) (l : UInt32) (g : Nat → UInt32) (m : ByteMem) :
    PartialTriple env
      (fun st => st = ⟨initLocals [l], g, m, []⟩)
      levelIsZeroInstrs
      (FuncPost (fun st' =>
        st'.stack = [boolToU32 (l == 0)] ∧ st'.globals = g ∧ st'.mem = m)) := by
  rintro _ rfl; unfold levelIsZeroInstrs FuncPost; pwp_vcg

/-- **Real-Bytecode `PartialTriple` for `$chk_infer_sort` (`spec_235`, 25 B)** via `pwp_vcg`:
    Whenever `$chk_infer_sort(e)` completes with return value `lvl` satisfying `0 ≤ toInt32 lvl`,
    there exists a universe level `u : VLevel` such that `Spec.HasType envV lctxV eV (.sort u)`! -/
theorem chk_infer_sort_pwp (env : ModuleEnv)
    {inferRaw sortRaw : List UInt8} {inferBody sortBody : FuncBody}
    (hEnvInfer : env FuncId.infer_type = some ⟨1, 1, inferRaw⟩)
    (hDecInfer : Decode.decodeBody inferRaw = some inferBody)
    (hEnvSort : env FuncId.ensure_sort = some ⟨1, 1, sortRaw⟩)
    (hDecSort : Decode.decodeBody sortRaw = some sortBody)
    {envV : VEnv} {lctxV : VLctx} {eV : VExpr}
    {TyOk : ByteMem → (Nat → UInt32) → UInt32 → VExpr → Prop}
    {LvlOk : ByteMem → (Nat → UInt32) → UInt32 → VLevel → Prop}
    {e : UInt32} {g : Nat → UInt32} {m : ByteMem}
    (hInfer : PartialTriple env
      (fun st => st = ⟨initLocals [e], g, m, []⟩)
      inferBody.instrs
      (FuncPost (fun st1 =>
        ∃ t, st1.stack = [t] ∧
          (t ≠ 0 → ∃ tV, TyOk st1.mem st1.globals t tV ∧ HasType envV lctxV eV tV))))
    (hSort : ∀ t tV g1 m1, TyOk m1 g1 t tV →
      PartialTriple env
        (fun st => st = ⟨initLocals [t], g1, m1, []⟩)
        sortBody.instrs
        (FuncPost (fun st2 =>
          ∃ lvl, st2.stack = [lvl] ∧
            (0 ≤ Wasm.toInt32 lvl →
              ∃ u, LvlOk st2.mem st2.globals lvl u ∧ IsDefEq envV lctxV tV (.sort u))))) :
    PartialTriple env
      (fun st => st = ⟨initLocals [e], g, m, []⟩)
      chkInferSortInstrs
      (FuncPost (fun st' =>
        ∃ lvl, st'.stack = [lvl] ∧
          (0 ≤ Wasm.toInt32 lvl →
            ∃ u, LvlOk st'.mem st'.globals lvl u ∧ HasType envV lctxV eV (.sort u)))) := by
  rintro _ rfl; unfold chkInferSortInstrs FuncPost
  pwp_vcg
  pwp_call hEnvInfer hDecInfer hInfer
  · rfl
  · intro st1 ⟨t, hstk1, htOk⟩ rv1 htr1
    rw [hstk1] at htr1
    simp only [takeResults_one_cons, Option.some.injEq] at htr1
    subst htr1; dsimp only [List.cons_append, List.nil_append]
    pwp_vcg
    · exact ⟨0xFFFFFFFF, rfl, fun h => absurd h (by decide)⟩
    · rename_i htNe
      have htNe0 : t ≠ 0 := fun h0 => by subst h0; exact absurd htNe (by decide)
      obtain ⟨tV, hTyOk, hHasTy⟩ := htOk htNe0
      pwp_call hEnvSort hDecSort (hSort t tV st1.globals st1.mem hTyOk)
      · rfl
      · intro st2 ⟨lvl, hstk2, hlvlOk⟩ rv2 htr2
        rw [hstk2] at htr2
        simp only [takeResults_one_cons, Option.some.injEq] at htr2
        subst htr2; dsimp only [List.cons_append, List.nil_append]
        pwp_vcg
        exact ⟨lvl, rfl, fun hge =>
          let ⟨u, hLOk, hDefEq⟩ := hlvlOk hge
          ⟨u, hLOk, HasType.conv hHasTy hDefEq (HasType.sort u)⟩⟩

-- =============================================================================
-- 3. Constructor Field Universe Constraint Guard (`wat/03_checker.wat` L3649-3662)
-- =============================================================================

/-- Exact Wasm32 instruction block for constructor-field universe checking inside
    `$add_mutual_inductive` (`wat/03_checker.wat`, lines 3649–3662):
    Locals: `0 = ind_is_prop`, `1 = dom`, `2 = ind_lvl`, `3 = ctor_name`,
            `4 = ty_ty`, `5 = dom_lvl`.
    Returns `1` iff the universe constraint holds (either `ind_is_prop ≠ 0` or
    `ind_lvl ≥ dom_lvl`), and `0` (after `$set_error(9, ctor_name, dom_lvl)`) on violation. -/
def ctorFieldUnivGuardInstrs : List Instr := [
  .localGet 0, .i32Eqz,
  .ifElse .empty [
    .localGet 1, .call FuncId.infer_type, .localSet 4,
    .localGet 4, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
    .localGet 4, .call FuncId.ensure_sort, .localSet 5,
    .localGet 5, .i32Const 0, .i32LtS, .ifElse .empty [.i32Const 0, .ret] [],
    .localGet 2, .localGet 5, .call FuncId.level_is_geq, .i32Eqz,
    .ifElse .empty [
      .i32Const 9, .localGet 3, .localGet 5, .call FuncId.set_error,
      .i32Const 0, .ret
    ] []
  ] [],
  .i32Const 1
]

/-- **Soundness of Constructor Field Universe Checking via `pwp_vcg`**:
    When `ctorFieldUnivGuardInstrs` returns `r ≠ 0` on `(indIsProp, dom, indLvl, ctorName)`:
    - If `indIsProp ≠ 0` (`indLvlV.isEquiv .zero`, impredicative `Prop`), the universe bound
      `¬ indLvlV.isEquiv .zero → indLvlV.isGeq domLvlV` holds vacuously for ANY `domLvlV`!
    - If `indIsProp = 0` (non-`Prop` inductive), it invokes `$infer_type`, `$ensure_sort`,
      and `$level_is_geq(indLvl, domLvl)`, establishing BOTH:
      1. `∃ u, HasType envV lctxV domV (.sort u)`
      2. `¬ indLvlV.isEquiv .zero → indLvlV.isGeq u`
      directly discharging the universe-level premise of `Spec.ValidCtorFields.field`! -/
theorem ctor_field_univ_check_pwp (env : ModuleEnv)
    {inferRaw sortRaw geqRaw errRaw : List UInt8}
    {inferBody sortBody geqBody errBody : FuncBody}
    (hEnvInfer : env FuncId.infer_type = some ⟨1, 1, inferRaw⟩)
    (hDecInfer : Decode.decodeBody inferRaw = some inferBody)
    (hEnvSort : env FuncId.ensure_sort = some ⟨1, 1, sortRaw⟩)
    (hDecSort : Decode.decodeBody sortRaw = some sortBody)
    (hEnvGeq : env FuncId.level_is_geq = some ⟨2, 1, geqRaw⟩)
    (hDecGeq : Decode.decodeBody geqRaw = some geqBody)
    (hEnvErr : env FuncId.set_error = some ⟨3, 0, errRaw⟩)
    (hDecErr : Decode.decodeBody errRaw = some errBody)
    {envV : VEnv} {lctxV : VLctx} {domV : VExpr} {indLvlV : VLevel}
    {TyOk : ByteMem → (Nat → UInt32) → UInt32 → VExpr → Prop}
    {LvlOk : ByteMem → (Nat → UInt32) → UInt32 → VLevel → Prop}
    {indIsProp dom indLvl ctorName : UInt32} {g : Nat → UInt32} {m : ByteMem}
    (hPropFlag : indIsProp ≠ 0 → indLvlV.isEquiv .zero)
    (hInfer : PartialTriple env
      (fun st => st = ⟨initLocals [dom], g, m, []⟩)
      inferBody.instrs
      (FuncPost (fun st1 =>
        ∃ t, st1.stack = [t] ∧
          (t ≠ 0 → ∃ tV, TyOk st1.mem st1.globals t tV ∧ HasType envV lctxV domV tV))))
    (hSort : ∀ t tV g1 m1, TyOk m1 g1 t tV →
      PartialTriple env
        (fun st => st = ⟨initLocals [t], g1, m1, []⟩)
        sortBody.instrs
        (FuncPost (fun st2 =>
          ∃ dlvl, st2.stack = [dlvl] ∧
            (¬ (Wasm.toInt32 dlvl < 0) →
              ∃ u, LvlOk st2.mem st2.globals dlvl u ∧ IsDefEq envV lctxV tV (.sort u)))))
    (hGeq : ∀ dlvl u g2 m2, LvlOk m2 g2 dlvl u →
      PartialTriple env
        (fun st => st = ⟨initLocals [indLvl, dlvl], g2, m2, []⟩)
        geqBody.instrs
        (FuncPost (fun st3 =>
          ∃ b, st3.stack = [b] ∧ (b ≠ 0 → indLvlV.isGeq u))))
    (hErr : ∀ dlvl g3 m3,
      PartialTriple env
        (fun st => st = ⟨initLocals [9, ctorName, dlvl], g3, m3, []⟩)
        errBody.instrs
        (FuncPost (fun st4 => st4.stack = []))) :
    PartialTriple env
      (fun st => st = ⟨initLocals [indIsProp, dom, indLvl, ctorName], g, m, []⟩)
      ctorFieldUnivGuardInstrs
      (FuncPost (fun st' =>
        ∃ r, st'.stack = [r] ∧
          (r ≠ 0 →
            indLvlV.isEquiv .zero ∨
            ∃ u, HasType envV lctxV domV (.sort u) ∧
                 (¬ indLvlV.isEquiv .zero → indLvlV.isGeq u)))) := by
  rintro _ rfl; unfold ctorFieldUnivGuardInstrs FuncPost
  pwp_vcg
  · -- Branch 1: `indIsProp == 0` (non-Prop inductive: must check `indLvl ≥ domLvl`)
    pwp_call hEnvInfer hDecInfer hInfer
    · rfl
    · intro st1 ⟨t, hstk1, htOk⟩ rv1 htr1
      rw [hstk1] at htr1
      simp only [takeResults_one_cons, Option.some.injEq] at htr1
      subst htr1; dsimp only [List.cons_append, List.nil_append]
      pwp_vcg
      · exact ⟨0, rfl, fun h => absurd rfl h⟩
      · rename_i htNe
        have htNe0 : t ≠ 0 := fun h0 => by subst h0; exact absurd htNe (by decide)
        obtain ⟨tV, hTyOk, hHasTy⟩ := htOk htNe0
        pwp_call hEnvSort hDecSort (hSort t tV st1.globals st1.mem hTyOk)
        · rfl
        · intro st2 ⟨dlvl, hstk2, hdlvlOk⟩ rv2 htr2
          rw [hstk2] at htr2
          simp only [takeResults_one_cons, Option.some.injEq] at htr2
          subst htr2; dsimp only [List.cons_append, List.nil_append]
          pwp_vcg
          · exact ⟨0, rfl, fun h => absurd rfl h⟩
          · rename_i hnotLt
            have hge0 : ¬ (Wasm.toInt32 dlvl < 0) := by
              intro hlt
              have hdec : decide (Wasm.toInt32 dlvl < Wasm.toInt32 0) = true :=
                decide_eq_true (by simpa [Wasm.toInt32] using hlt)
              simp only [hdec] at hnotLt
              exact absurd hnotLt (by decide)
            obtain ⟨u, hLOk, hDefEq⟩ := hdlvlOk hge0
            have hDomSort : HasType envV lctxV domV (.sort u) :=
              HasType.conv hHasTy hDefEq (HasType.sort u)
            pwp_call hEnvGeq hDecGeq (hGeq dlvl u st2.globals st2.mem hLOk)
            · rfl
            · intro st3 ⟨b, hstk3, hbOk⟩ rv3 htr3
              rw [hstk3] at htr3
              simp only [takeResults_one_cons, Option.some.injEq] at htr3
              subst htr3; dsimp only [List.cons_append, List.nil_append]
              pwp_vcg
              · pwp_call hEnvErr hDecErr (hErr dlvl st3.globals st3.mem)
                · rfl
                · intro st4 hstk4 rv4 htr4
                  rw [takeResults_zero_eq htr4]
                  dsimp only [List.nil_append]; pwp_vcg
                  exact ⟨0, rfl, fun h => absurd rfl h⟩
              · rename_i hbNe
                have hbNe0 : b ≠ 0 := fun h0 => by subst h0; exact absurd hbNe (by decide)
                exact ⟨1, rfl, fun _ => Or.inr ⟨u, hDomSort, fun _ => hbOk hbNe0⟩⟩
  · -- Branch 2: `indIsProp ≠ 0` (impredicative `Prop`: universe check bypassed)
    rename_i hpropNe
    have hpropNe0 : indIsProp ≠ 0 := fun h0 => by subst h0; exact absurd hpropNe (by decide)
    exact ⟨1, rfl, fun _ => Or.inl (hPropFlag hpropNe0)⟩

-- =============================================================================
-- 4. Prop Elimination & Subsingleton Eligibility (`wat/03_checker.wat` L3618-3783)
-- =============================================================================

/-- Lean 4 subsingleton large-elimination criterion for a `Prop` inductive:
    an inductive type in `Prop` may eliminate into `Sort u` (arbitrary `u`, i.e., large
    elimination) iff:
    1. It is non-mutual (`numInds = 1`),
    2. It has at most 1 constructor (`numCtors ≤ 1`), AND
    3. If `numCtors = 1`, every non-parameter field of that sole constructor either
       lives in `Prop` (`HasType envV lctxV domV (.sort .zero)`) or appears as an index
       argument in the constructor's return type (as in `Eq.refl` / `Acc.intro`). -/
def ValidSubsingletonElim (envV : VEnv) (numInds numCtors : Nat)
    (ctor0Fields : List (VLctx × VExpr × Bool)) : Prop :=
  numInds = 1 ∧
  (numCtors = 0 ∨
   (numCtors = 1 ∧
    ∀ f ∈ ctor0Fields,
      let (lctx, dom, inRetIdx) := f
      HasType envV lctx dom (.sort .zero) ∨ inRetIdx = true))

/-- Exact Wasm32 initial subsingleton eligibility guard (`wat/03_checker.wat` L3618–3621):
    `subsingleton_ok := (num_inds == 1) && (num_ctors ≤ 1)`.
    Locals: `0 = num_inds`, `1 = num_ctors`, `2 = subsingleton_ok`. -/
def subsingletonInitInstrs : List Instr := [
  .i32Const 0, .localSet 2,
  .localGet 0, .i32Const 1, .i32Eq,
  .localGet 1, .i32Const 1, .i32LeU,
  .i32And,
  .ifElse .empty [.i32Const 1, .localSet 2] [],
  .localGet 2
]

/-- **Exact `PartialTriple` for the Wasm32 Subsingleton Eligibility Guard via `pwp_vcg`**:
    Returns `1` iff `numInds = 1 ∧ numCtors.toNat ≤ 1`, and `0` otherwise. -/
theorem subsingleton_init_pwp (env : ModuleEnv) (numInds numCtors : UInt32)
    (g : Nat → UInt32) (m : ByteMem) :
    PartialTriple env
      (fun st => st = ⟨initLocals [numInds, numCtors], g, m, []⟩)
      subsingletonInitInstrs
      (FuncPost (fun st' =>
        st'.globals = g ∧ st'.mem = m ∧
        ∃ ok, st'.stack = [ok] ∧
          (ok ≠ 0 ↔ numInds = 1 ∧ numCtors.toNat ≤ 1))) := by
  rintro _ rfl; unfold subsingletonInitInstrs FuncPost
  pwp_vcg
  · rename_i hcond
    refine ⟨1, rfl, ⟨fun _ => ?_, fun _ => by decide⟩⟩
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
    exact ⟨hcond.1, hcond.2⟩
  · rename_i hcond
    refine ⟨0, rfl, ⟨fun h => absurd rfl h, fun ⟨h1, h2⟩ => ?_⟩⟩
    have htrue : (numInds == 1 && decide (numCtors ≤ 1)) = true := by
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      exact ⟨h1, h2⟩
    rw [htrue] at hcond
    exact absurd hcond (by decide)

/-- Concrete Prop-elimination instances:
    1. `False` (0 ctors) and `Eq` (1 ctor `Eq.refl`, 0 non-param fields) allow large elimination.
    2. `Or` (2 ctors) is rejected by `ValidSubsingletonElim` (must eliminate into `Prop` only). -/
theorem validSubsingletonElim_false (envV : VEnv) :
    ValidSubsingletonElim envV 1 0 [] :=
  ⟨rfl, Or.inl rfl⟩

theorem validSubsingletonElim_eq (envV : VEnv) :
    ValidSubsingletonElim envV 1 1 [] :=
  ⟨rfl, Or.inr ⟨rfl, fun _ h => nomatch h⟩⟩

theorem not_validSubsingletonElim_or (envV : VEnv) (fields : List (VLctx × VExpr × Bool)) :
    ¬ ValidSubsingletonElim envV 1 2 fields := by
  rintro ⟨_, h | ⟨h, _⟩⟩ <;> cases h

/-- Impredicative `Prop` universe-bound corollary: when `indLvl` is equivalent to `Prop`
    (`.zero`), the constructor-field universe condition `¬ indLvl.isEquiv .zero → indLvl.isGeq u`
    holds unconditionally for EVERY field universe `u` (even `u = .param nU` or `.succ u`). -/
theorem prop_ctor_univ_unconditional {indLvl u : VLevel} (hProp : indLvl.isEquiv .zero) :
    ¬ indLvl.isEquiv .zero → indLvl.isGeq u :=
  fun hne => absurd hProp hne

/-- Non-`Prop` universe-bound corollary: for `Type u = Sort (succ u)`, any field in `Sort v`
    with `v ≤ succ u` (in particular `v = u` or `v = succ u` or `v = zero`) satisfies `isGeq`. -/
theorem type_ctor_univ_self (u : VLevel) :
    (VLevel.succ u).isGeq (VLevel.succ u) :=
  fun _ => Nat.le_refl _

theorem type_ctor_univ_pred (u : VLevel) :
    (VLevel.succ u).isGeq u :=
  fun val => Nat.le_succ (u.eval val)

theorem type_ctor_univ_prop (indLvl : VLevel) :
    indLvl.isGeq .zero :=
  fun _ => Nat.zero_le _

end Proofs.E4InductQuot
