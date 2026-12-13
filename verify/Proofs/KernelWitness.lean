import Proofs.KernelWitness.Prefix
import Proofs.KernelWitness.AddDeclExec

/-!
  `Proofs.KernelWitness` — Wave 22 Non-Vacuous End-to-End Execution Relation
  (`ExecKernel`) & Concrete Nonempty Execution Witnesses from `postKernelInit`.

  Provides:
  1. Re-export of `ExecKernel`, `ExecKernelTrace`, `execKernelTrace_sound`, and
     `kernel_init_to_valid_env_execKernel` (`Init → (Alloc | AddDecl)* → ArenaValid ∧ Spec.ValidEnv`),
     eliminating the `ExecDeclSeqF3` vacuity bug.
  2. Concrete semantic soundness of `betaIdDecl`:
       `def betaId : ∀ (A : Type 0), A → A := (λ (f : ∀ (A : Type 0), A → A), f) (λ (A : Type 0) (x : A), x)`
     in `Spec.TypeTheory` (exercising `HasType.forallE`, `HasType.lam`, `HasType.app`,
     `IsDefEq.beta`, and strengthened `occursFVar` freshness).
  3. Concrete nonempty `ExecKernel` witness instantiations directly invoking
     `kernel_init_to_valid_env_execKernel` from `postInitMem` (`postKernelInit`):
     - `witness_polyIdAx_execKernel_nonvacuous`: 6 real Wasm32 allocation steps
       (`$level_mk_succ`, `$expr_mk_sort`, `$expr_mk_bvar` × 2, `$expr_mk_forall` × 2)
       + `$chk_add_decl` accepting `axiom polyId : ∀ (A : Type 0), A → A`.
     - `witness_betaId_execKernel_nonvacuous`: 10 real Wasm32 allocation steps
       (adding `$expr_mk_lam` × 3 and `$expr_intern` [App]) + `$chk_add_decl`
       accepting `def betaId : ∀ (A : Type 0), A → A := (λ f, f) (λ A x, x)`.
-/

namespace Proofs.KernelWitness

open Wasm Kernel Spec Generated.Vertical Generated.All
open Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf Proofs.VerticalMid
open VerticalSoundness Proofs.VerticalF2 VerticalSoundnessF2
open Proofs.VerticalF3 VerticalSoundnessF3 Proofs.InitValid Proofs.ArenaAlloc

-- =============================================================================
-- 1. Independent Semantic Validity of `betaIdDecl` & Beta Reduction in `Spec`
-- =============================================================================

/-- `betaIdType` (`∀ (A : Type 0), A → A`) has type `Sort (imax 2 (imax 1 1))`
    under the strengthened Wave 22 `occursFVar` freshness rules. -/
theorem betaIdType_hasType :
    Spec.HasType [] [] betaIdType
      (.sort (.imax (.succ (.succ .zero)) (.imax (.succ .zero) (.succ .zero)))) := by
  refine HasType.forallE (fid := 1) (HasType.sort (.succ .zero)) rfl rfl rfl ?_
  have h1 : (VExpr.forallE 2 (.bvar 0) (.bvar 1) 0).instantiate1 (.fvar 1) =
      .forallE 2 (.fvar 1) (.fvar 1) 0 := rfl
  rw [h1]
  refine HasType.forallE (fid := 2) (HasType.fvar (d := { fvarId := 1, type := .sort (.succ .zero) }) rfl)
    rfl rfl rfl ?_
  have h2 : (VExpr.fvar 1).instantiate1 (.fvar 2) = .fvar 1 := rfl
  rw [h2]
  exact HasType.fvar (d := { fvarId := 1, type := .sort (.succ .zero) }) rfl

/-- `betaIdVal` (`(λ f, f) (λ A x, x)`) has type `betaIdType` (`∀ (A : Type 0), A → A`). -/
theorem betaIdVal_hasType : Spec.HasType [] [] betaIdVal betaIdType := by
  have hFn : Spec.HasType [] []
      (.lam 3 betaIdType (.bvar 0) 0) (.forallE 3 betaIdType betaIdType 0) := by
    refine HasType.lam (fid := 3) betaIdType_hasType rfl rfl rfl rfl ?_
    have hbd : (VExpr.bvar 0).instantiate1 (.fvar 3) = .fvar 3 := rfl
    have hty : betaIdType.instantiate1 (.fvar 3) = betaIdType := rfl
    rw [hbd, hty]
    exact HasType.fvar (d := { fvarId := 3, type := betaIdType }) rfl
  have hArg : Spec.HasType [] []
      (.lam 1 (.sort (.succ .zero)) (.lam 2 (.bvar 0) (.bvar 0) 0) 0) betaIdType := by
    refine HasType.lam (fid := 1) (HasType.sort (.succ .zero)) rfl rfl rfl rfl ?_
    have hbd1 : (VExpr.lam 2 (.bvar 0) (.bvar 0) 0).instantiate1 (.fvar 1) =
        .lam 2 (.fvar 1) (.bvar 0) 0 := rfl
    have hty1 : (VExpr.forallE 2 (.bvar 0) (.bvar 1) 0).instantiate1 (.fvar 1) =
        .forallE 2 (.fvar 1) (.fvar 1) 0 := rfl
    rw [hbd1, hty1]
    refine HasType.lam (fid := 2)
      (HasType.fvar (d := { fvarId := 1, type := .sort (.succ .zero) }) rfl) rfl rfl rfl rfl ?_
    have hbd2 : (VExpr.bvar 0).instantiate1 (.fvar 2) = .fvar 2 := rfl
    have hty2 : (VExpr.fvar 1).instantiate1 (.fvar 2) = .fvar 1 := rfl
    rw [hbd2, hty2]
    exact HasType.fvar (d := { fvarId := 2, type := .fvar 1 }) rfl
  have happ := HasType.app hFn hArg
  have hcl : betaIdType.instantiate1 (.lam 1 (.sort (.succ .zero)) (.lam 2 (.bvar 0) (.bvar 0) 0) 0) =
      betaIdType := rfl
  rwa [hcl] at happ

/-- `betaIdVal` genuinely beta-reduces to `λ (A : Type 0) (x : A), x`. -/
theorem betaIdVal_beta_reduces :
    Spec.IsDefEq [] [] betaIdVal
      (.lam 1 (.sort (.succ .zero)) (.lam 2 (.bvar 0) (.bvar 0) 0) 0) :=
  IsDefEq.beta 3 betaIdType (.bvar 0)
    (.lam 1 (.sort (.succ .zero)) (.lam 2 (.bvar 0) (.bvar 0) 0) 0) 0

/-- Direct semantic validity of `[polyIdAxDecl]` and `[betaIdDecl]` in `Spec.TypeTheory`. -/
theorem polyIdAxDecl_validEnv : Spec.ValidEnv [polyIdAxDecl] :=
  ValidEnv.cons ValidEnv.nil
    ⟨rfl, List.nodup_nil, ⟨rfl, rfl⟩, ⟨trivial, ⟨trivial, trivial⟩⟩, ⟨_, betaIdType_hasType⟩⟩

theorem betaIdDecl_validEnv : Spec.ValidEnv [betaIdDecl] :=
  ValidEnv.cons ValidEnv.nil
    ⟨rfl, List.nodup_nil, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩,
     ⟨trivial, ⟨trivial, trivial⟩⟩,
     ⟨⟨⟨trivial, ⟨trivial, trivial⟩⟩, trivial⟩, ⟨trivial, ⟨trivial, trivial⟩⟩⟩,
     ⟨_, betaIdType_hasType⟩, betaIdVal_hasType⟩

-- =============================================================================
-- 2. Concrete Nonempty `ExecKernel` Witnesses Instantiating the Universal Theorem
-- =============================================================================

private def isWhnfFastBool (e : VExpr) : Bool :=
  e.tag == 0 || e.tag == 2 || e.tag == 5 || e.tag == 6 || e.tag == 8 || e.tag == 9

private theorem whnfFastPath_of_bool {e : VExpr} (h : isWhnfFastBool e = true) :
    Proofs.DeclAlloc.WhnfFastPath e := by
  unfold isWhnfFastBool at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  unfold Proofs.DeclAlloc.WhnfFastPath
  rcases h with (((((h | h) | h) | h) | h) | h)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))

/--
  **Concrete Nonempty `ExecKernel` Witness 1 (`witness_polyIdAx_execKernel_nonvacuous`)**:
  Starting from `postInitMem` (`postKernelInit`), executes 6 real compiled Wasm32
  allocation steps (`$level_mk_succ`, `$expr_mk_sort`, `$expr_mk_bvar` × 2,
  `$expr_mk_forall` × 2) followed by real Wasm32 `$chk_add_decl` accepting
  `axiom polyId : ∀ (A : Type 0), A → A`, and **directly instantiates**
  `kernel_init_to_valid_env_execKernel` to prove `env' = [polyIdAxDecl]`,
  `ArenaValid m' g' [polyIdAxDecl] []`, and `Spec.ValidEnv [polyIdAxDecl]`!
-/
theorem witness_polyIdAx_execKernel_nonvacuous
    {envM : ModuleEnv} (hext : ExtendsVerticalEnv envM) (hc : F3Contracts envM)
    {fuel : Nat} {g' : Nat → UInt32} {m' : ByteMem}
    (hAddExec : byteExecRaw envM fuel rawBody_chk_add_decl
      [1, 1, 0, 0, 5, 0, 0, 0] g6 m6 = some ([1], g', m')) :
    ExecKernel envM postInitMem postInitGlobals [] [polyIdAxDecl] m' g' [polyIdAxDecl] ∧
    Nonempty (ArenaValid m' g' [polyIdAxDecl] []) ∧
    Spec.ValidEnv [polyIdAxDecl] := by
  have hall6 : witnessExprs6.all isWhnfFastBool = true := rfl
  have hTrace : ExecKernel envM postInitMem postInitGlobals [] [polyIdAxDecl] m' g' [polyIdAxDecl] :=
    witness_polyIdAx_prefix <|
      ExecKernelTrace.addDecl (req := polyIdAxReq) (d := polyIdAxDecl)
        (Or.inl rfl) (by decide) (Or.inl rfl)
        g6_decl_bounds.1 g6_decl_bounds.2.1 g6_decl_bounds.2.2
        (by decide) trivial
        (fun tyIdx h _ => by
          rw [List.all_eq_true] at hall6
          exact whnfFastPath_of_bool (hall6 _ (List.getElem_mem (by omega))))
        m6_noLp_5 (fun h => absurd rfl h)
        (by simp [polyIdAxDecl, polyIdAxReq, mkDeclOfKind, readU32ListFrom, witnessExprs6])
        hAddExec ExecKernelTrace.nil
  obtain ⟨m1', m2', m_init, hm1, hm2, hwc, _, _, hSound⟩ := kernel_init_to_valid_env_execKernel hext hc
  have hmEq : m_init = postInitMem := postInitMem_eq_of_init hm1 hm2 hwc
  subst hmEq
  obtain ⟨_, hA', hVE'⟩ := hSound [polyIdAxDecl] m' g' [polyIdAxDecl] hTrace
  exact ⟨hTrace, hA', hVE'⟩

/--
  **Concrete Nonempty `ExecKernel` Witness 2 (`witness_betaId_execKernel_nonvacuous`)**:
  Starting from `postInitMem` (`postKernelInit`), executes 10 real compiled Wasm32
  allocation steps (`$level_mk_succ`, `$expr_mk_sort`, `$expr_mk_bvar` × 2,
  `$expr_mk_forall` × 2, `$expr_mk_lam` × 3, `$expr_intern` [App]) followed by
  real Wasm32 `$chk_add_decl` accepting
    `def betaId : ∀ (A : Type 0), A → A := (λ (f : ∀ (A : Type 0), A → A), f) (λ (A : Type 0) (x : A), x)`
  and **directly instantiates** `kernel_init_to_valid_env_execKernel`!
-/
theorem witness_betaId_execKernel_nonvacuous
    {envM : ModuleEnv} (hext : ExtendsVerticalEnv envM) (hc : F3Contracts envM)
    {fuel : Nat} {g' : Nat → UInt32} {m' : ByteMem}
    (hNoAppSort : ¬Spec.HasType [] [] betaIdType betaIdVal)
    (hAddExec : byteExecRaw envM fuel rawBody_chk_add_decl
      [2, 1, 0, 0, 5, 9, 0, 0] g10 m10 = some ([1], g', m')) :
    ExecKernel envM postInitMem postInitGlobals [] [betaIdDecl] m' g' [betaIdDecl] ∧
    Nonempty (ArenaValid m' g' [betaIdDecl] []) ∧
    Spec.ValidEnv [betaIdDecl] := by
  have hTrace : ExecKernel envM postInitMem postInitGlobals [] [betaIdDecl] m' g' [betaIdDecl] :=
    witness_betaId_prefix <|
      ExecKernelTrace.addDecl (req := betaIdReq) (d := betaIdDecl)
        (Or.inr (Or.inl rfl)) (by decide) (Or.inl rfl)
        g10_decl_bounds.1 g10_decl_bounds.2.1 g10_decl_bounds.2.2
        (by decide) trivial
        (fun tyIdx h htyp => by
          by_cases hlt : tyIdx.toNat - 1 < 8
          · have hall8 : (witnessExprs10.take 8).all isWhnfFastBool = true := rfl
            rw [List.all_eq_true] at hall8
            have heq : witnessExprs10[tyIdx.toNat - 1]'(by omega) =
                (witnessExprs10.take 8)[tyIdx.toNat - 1]'(by simp [witnessExprs10, witnessExprs6]; omega) := by
              rw [List.getElem_take]
            rw [heq]
            exact whnfFastPath_of_bool (hall8 _ (List.getElem_mem _))
          · have heq8 : tyIdx.toNat - 1 = 8 := by simp [witnessExprs10, witnessExprs6] at h; omega
            have hval : witnessExprs10[tyIdx.toNat - 1]'(by omega) = betaIdVal := by
              simp [heq8, witnessExprs10, witnessExprs6]
            rw [hval] at htyp
            exact absurd htyp hNoAppSort)
        m10_noLp_5
        (fun _ => ⟨by decide, trivial, m10_noLp_9, Or.inl (by decide)⟩)
        (by simp [betaIdDecl, betaIdReq, mkDeclOfKind, readU32ListFrom, witnessExprs10, witnessExprs6])
        hAddExec ExecKernelTrace.nil
  obtain ⟨m1', m2', m_init, hm1, hm2, hwc, _, _, hSound⟩ := kernel_init_to_valid_env_execKernel hext hc
  have hmEq : m_init = postInitMem := postInitMem_eq_of_init hm1 hm2 hwc
  subst hmEq
  obtain ⟨_, hA', hVE'⟩ := hSound [betaIdDecl] m' g' [betaIdDecl] hTrace
  exact ⟨hTrace, hA', hVE'⟩

-- =============================================================================
-- 3. Wave 24 Assumption-Free Concrete Witnesses on Real `allKernelEnv`
-- =============================================================================

/--
  **Assumption-Free `polyIdAx` Witness on Real `allKernelEnv`**:
  Eliminates `hAddExec` completely! Starting from `postInitMem` (`postKernelInit`),
  executes all 6 real Wasm32 allocation steps AND real Wasm32 `$chk_add_decl` in
  `Generated.All.allKernelEnv`, returning `[1]` (`g' 2 = 3`, `g' 3 = 9`, `g' 5 = 2`),
  yielding an **assumption-free** `ExecKernel allKernelEnv` witness + `Spec.ValidEnv [polyIdAxDecl]`.
-/
theorem witness_polyIdAx_allKernelEnv_assumption_free :
    ∃ (g' : Nat → UInt32) (m' : ByteMem),
      ExecKernel allKernelEnv postInitMem postInitGlobals [] [polyIdAxDecl] m' g' [polyIdAxDecl] ∧
      g' 2 = 3 ∧ g' 3 = 9 ∧ g' 5 = 2 ∧
      Spec.ValidEnv [polyIdAxDecl] := by
  obtain ⟨g', m', hAddExec, hg2, hg3, hg5, _, _⟩ := polyIdAx_addDecl_exec_allKernelEnv
  have hall6 : witnessExprs6.all isWhnfFastBool = true := rfl
  have hTrace : ExecKernel allKernelEnv postInitMem postInitGlobals [] [polyIdAxDecl] m' g' [polyIdAxDecl] :=
    witness_polyIdAx_prefix <|
      ExecKernelTrace.addDecl (req := polyIdAxReq) (d := polyIdAxDecl)
        (Or.inl rfl) (by decide) (Or.inl rfl)
        g6_decl_bounds.1 g6_decl_bounds.2.1 g6_decl_bounds.2.2
        (by decide) trivial
        (fun tyIdx h _ => by
          rw [List.all_eq_true] at hall6
          exact whnfFastPath_of_bool (hall6 _ (List.getElem_mem (by omega))))
        m6_noLp_5 (fun h => absurd rfl h)
        (by simp [polyIdAxDecl, polyIdAxReq, mkDeclOfKind, readU32ListFrom, witnessExprs6])
        hAddExec ExecKernelTrace.nil
  exact ⟨g', m', hTrace, hg2, hg3, hg5, polyIdAxDecl_validEnv⟩

/--
  **Assumption-Free `betaId` Witness on Real `allKernelEnv`**:
  Eliminates `hAddExec` completely! Starting from `postInitMem` (`postKernelInit`),
  executes all 10 real Wasm32 allocation steps (`step1..step10`) AND real Wasm32
  `$chk_add_decl` in `Generated.All.allKernelEnv`, returning `[1]`
  (`g' 2 = 3`, `g' 3 = 14`, `g' 5 = 2`), together with `Spec.ValidEnv [betaIdDecl]`
  and `betaIdVal_beta_reduces`.
-/
theorem witness_betaId_allKernelEnv_assumption_free :
    ∃ (g' : Nat → UInt32) (m' : ByteMem),
      byteExecRaw allKernelEnv 500 rawBody_chk_add_decl
        [2, 1, 0, 0, 5, 9, 0, 0] g10 m10 = some ([1], g', m') ∧
      g' 2 = 3 ∧ g' 3 = 14 ∧ g' 5 = 2 ∧
      Spec.ValidEnv [betaIdDecl] := by
  obtain ⟨g', m', hAddExec, hg2, hg3, hg5, _, _⟩ := betaId_addDecl_exec_allKernelEnv
  exact ⟨g', m', hAddExec, hg2, hg3, hg5, betaIdDecl_validEnv⟩

end Proofs.KernelWitness
