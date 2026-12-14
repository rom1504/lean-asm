import Spec.TypeTheory

/-!
  `Spec.SpecTests` — Semantic Regression Tests & Metatheoretic Sanity Lemmas
  for `Spec.TypeTheory`.

  Guards against specification bugs (such as swapped argument order in
  `VExpr.instantiate1`, binder depth errors in `liftBVars`/`abstract1At`,
  or malformed typing/definitional-equality rules).
-/

namespace Spec.SpecTests

open Spec

-- =============================================================================
-- 1. Metatheoretic Sanity Lemmas
-- =============================================================================

/-- Lifting by `0` is the identity on all expressions. -/
theorem liftBVars_zero_delta (start : Nat) : ∀ e : VExpr, e.liftBVars start 0 = e
  | .bvar idx => by simp [VExpr.liftBVars]
  | .fvar _ | .sort _ | .const _ _ | .litNat _ _ _ | .litStr _ => rfl
  | .app fn arg => by
    simp [VExpr.liftBVars, liftBVars_zero_delta start fn, liftBVars_zero_delta start arg]
  | .lam _ d b _ => by
    simp [VExpr.liftBVars, liftBVars_zero_delta start d, liftBVars_zero_delta (start + 1) b]
  | .forallE _ d b _ => by
    simp [VExpr.liftBVars, liftBVars_zero_delta start d, liftBVars_zero_delta (start + 1) b]
  | .letE _ ty v b => by
    simp [VExpr.liftBVars, liftBVars_zero_delta start ty, liftBVars_zero_delta start v,
      liftBVars_zero_delta (start + 1) b]
  | .proj _ _ inner => by
    simp [VExpr.liftBVars, liftBVars_zero_delta start inner]
  | .mdata inner => by
    simp [VExpr.liftBVars, liftBVars_zero_delta start inner]

/-- Substituting `val` for `bvar 0` yields `val` (guards against swapped `instantiate1` args). -/
theorem instantiate1_bvar0 (val : VExpr) :
    (VExpr.bvar 0).instantiate1 val = val := by
  simp [VExpr.instantiate1, VExpr.instantiate1At, liftBVars_zero_delta]

/-- Substituting `val` for `bvar (k + 1)` shifts it down to `bvar k`. -/
theorem instantiate1_bvar_succ (k : Nat) (val : VExpr) :
    (VExpr.bvar (k + 1)).instantiate1 val = .bvar k := by
  simp [VExpr.instantiate1, VExpr.instantiate1At]

/-- Substituting into a term with no loose BVars (`looseBVarRange = 0`) leaves it unchanged. -/
theorem instantiate1_closed {e : VExpr} (h : e.looseBVarRange = 0) (val : VExpr) :
    e.instantiate1 val = e :=
  VExpr.instantiate1At_of_lbr_le val e 0 (by omega)

/-- Abstracting `fvar fid` at `depth` then instantiating back with `fvar fid` is the identity
    whenever `e.looseBVarRange ≤ depth`. -/
theorem abstract1At_instantiate1At_roundtrip (fid : VName) :
    ∀ (e : VExpr) (depth : Nat), e.looseBVarRange ≤ depth →
      VExpr.instantiate1At (.fvar fid) depth (e.abstract1At fid depth) = e
  | .bvar idx, depth, h => by
    simp only [VExpr.looseBVarRange] at h
    have hlt : idx < depth := by omega
    simp [VExpr.abstract1At, VExpr.instantiate1At, hlt]
  | .fvar id, depth, _ => by
    by_cases heq : id = fid
    · subst heq
      simp [VExpr.abstract1At, VExpr.instantiate1At, VExpr.liftBVars]
    · simp [VExpr.abstract1At, VExpr.instantiate1At, heq]
  | .sort _, _, _ | .const _ _, _, _ | .litNat _ _ _, _, _ | .litStr _, _, _ => rfl
  | .app fn arg, depth, h => by
    simp only [VExpr.looseBVarRange, Nat.max_le] at h
    simp [VExpr.abstract1At, VExpr.instantiate1At,
      abstract1At_instantiate1At_roundtrip fid fn depth h.1,
      abstract1At_instantiate1At_roundtrip fid arg depth h.2]
  | .lam _ d b _, depth, h => by
    simp only [VExpr.looseBVarRange, Nat.max_le] at h
    simp [VExpr.abstract1At, VExpr.instantiate1At,
      abstract1At_instantiate1At_roundtrip fid d depth h.1,
      abstract1At_instantiate1At_roundtrip fid b (depth + 1) (by omega)]
  | .forallE _ d b _, depth, h => by
    simp only [VExpr.looseBVarRange, Nat.max_le] at h
    simp [VExpr.abstract1At, VExpr.instantiate1At,
      abstract1At_instantiate1At_roundtrip fid d depth h.1,
      abstract1At_instantiate1At_roundtrip fid b (depth + 1) (by omega)]
  | .letE _ ty v b, depth, h => by
    simp only [VExpr.looseBVarRange, Nat.max_le] at h
    simp [VExpr.abstract1At, VExpr.instantiate1At,
      abstract1At_instantiate1At_roundtrip fid ty depth h.1.1,
      abstract1At_instantiate1At_roundtrip fid v depth h.1.2,
      abstract1At_instantiate1At_roundtrip fid b (depth + 1) (by omega)]
  | .proj _ _ inner, depth, h => by
    simp only [VExpr.looseBVarRange] at h
    simp [VExpr.abstract1At, VExpr.instantiate1At,
      abstract1At_instantiate1At_roundtrip fid inner depth h]
  | .mdata inner, depth, h => by
    simp only [VExpr.looseBVarRange] at h
    simp [VExpr.abstract1At, VExpr.instantiate1At,
      abstract1At_instantiate1At_roundtrip fid inner depth h]

/-- Top-level `abstract1` / `instantiate1` roundtrip on terms with no loose BVars. -/
theorem abstract1_instantiate1_roundtrip (fid : VName) {e : VExpr} (h : e.looseBVarRange = 0) :
    (e.abstract1 fid).instantiate1 (.fvar fid) = e :=
  abstract1At_instantiate1At_roundtrip fid e 0 (by omega)

/-- Predicate: `fvar fid` does not occur anywhere in `e`. -/
def notOccursFVar (fid : VName) : VExpr → Prop
  | .bvar _          => True
  | .fvar id         => id ≠ fid
  | .sort _          => True
  | .const _ _       => True
  | .app fn arg      => notOccursFVar fid fn ∧ notOccursFVar fid arg
  | .lam _ d b _     => notOccursFVar fid d ∧ notOccursFVar fid b
  | .forallE _ d b _ => notOccursFVar fid d ∧ notOccursFVar fid b
  | .letE _ ty v b   => notOccursFVar fid ty ∧ notOccursFVar fid v ∧ notOccursFVar fid b
  | .litNat _ _ _    => True
  | .litStr _        => True
  | .proj _ _ inner  => notOccursFVar fid inner
  | .mdata inner     => notOccursFVar fid inner

/-- Instantiating `bvar depth` with `fvar fid` (when `fid` does not occur in `e`) then abstracting
    `fvar fid` at `depth` recovers `e` when `e.looseBVarRange ≤ depth + 1`. -/
theorem instantiate1At_abstract1At_roundtrip (fid : VName) :
    ∀ (e : VExpr) (depth : Nat), e.looseBVarRange ≤ depth + 1 → notOccursFVar fid e →
      (VExpr.instantiate1At (.fvar fid) depth e).abstract1At fid depth = e
  | .bvar idx, depth, h, _ => by
    simp only [VExpr.looseBVarRange] at h
    by_cases hlt : idx < depth
    · simp [VExpr.instantiate1At, VExpr.abstract1At, hlt]
    · have heq : idx = depth := by omega
      subst heq
      simp [VExpr.instantiate1At, VExpr.abstract1At, VExpr.liftBVars]
  | .fvar id, depth, _, hne => by
    simp only [notOccursFVar] at hne
    simp [VExpr.instantiate1At, VExpr.abstract1At, hne]
  | .sort _, _, _, _ | .const _ _, _, _, _ | .litNat _ _ _, _, _, _ | .litStr _, _, _, _ => rfl
  | .app fn arg, depth, h, hno => by
    simp only [VExpr.looseBVarRange, Nat.max_le] at h
    simp only [notOccursFVar] at hno
    simp [VExpr.instantiate1At, VExpr.abstract1At,
      instantiate1At_abstract1At_roundtrip fid fn depth h.1 hno.1,
      instantiate1At_abstract1At_roundtrip fid arg depth h.2 hno.2]
  | .lam _ d b _, depth, h, hno => by
    simp only [VExpr.looseBVarRange, Nat.max_le] at h
    simp only [notOccursFVar] at hno
    simp [VExpr.instantiate1At, VExpr.abstract1At,
      instantiate1At_abstract1At_roundtrip fid d depth h.1 hno.1,
      instantiate1At_abstract1At_roundtrip fid b (depth + 1) (by omega) hno.2]
  | .forallE _ d b _, depth, h, hno => by
    simp only [VExpr.looseBVarRange, Nat.max_le] at h
    simp only [notOccursFVar] at hno
    simp [VExpr.instantiate1At, VExpr.abstract1At,
      instantiate1At_abstract1At_roundtrip fid d depth h.1 hno.1,
      instantiate1At_abstract1At_roundtrip fid b (depth + 1) (by omega) hno.2]
  | .letE _ ty v b, depth, h, hno => by
    simp only [VExpr.looseBVarRange, Nat.max_le] at h
    simp only [notOccursFVar] at hno
    simp [VExpr.instantiate1At, VExpr.abstract1At,
      instantiate1At_abstract1At_roundtrip fid ty depth h.1.1 hno.1,
      instantiate1At_abstract1At_roundtrip fid v depth h.1.2 hno.2.1,
      instantiate1At_abstract1At_roundtrip fid b (depth + 1) (by omega) hno.2.2]
  | .proj _ _ inner, depth, h, hno => by
    simp only [VExpr.looseBVarRange] at h
    simp only [notOccursFVar] at hno
    simp [VExpr.instantiate1At, VExpr.abstract1At,
      instantiate1At_abstract1At_roundtrip fid inner depth h hno]
  | .mdata inner, depth, h, hno => by
    simp only [VExpr.looseBVarRange] at h
    simp only [notOccursFVar] at hno
    simp [VExpr.instantiate1At, VExpr.abstract1At,
      instantiate1At_abstract1At_roundtrip fid inner depth h hno]

-- =============================================================================
-- 2. Concrete Nested Open-Term Substitution / Lifting / Abstraction Tests
-- =============================================================================

/-- `(bvar 0)[0 := sort 0] = sort 0`. -/
example : (VExpr.bvar 0).instantiate1 (.sort .zero) = .sort .zero := rfl

/-- `(bvar 1)[0 := sort 0] = bvar 0`. -/
example : (VExpr.bvar 1).instantiate1 (.sort .zero) = .bvar 0 := rfl

/-- `(λ _ : Prop, bvar 1)[0 := bvar 0] = λ _ : Prop, bvar 1` (lifting under binder!). -/
example :
    (VExpr.lam 1 (.sort .zero) (.bvar 1) 0).instantiate1 (.bvar 0) =
    VExpr.lam 1 (.sort .zero) (.bvar 1) 0 := rfl

/-- `(λ _ : Prop, bvar 0)[0 := sort 0] = λ _ : Prop, bvar 0` (bound var 0 is shielded). -/
example :
    (VExpr.lam 1 (.sort .zero) (.bvar 0) 0).instantiate1 (.sort .zero) =
    VExpr.lam 1 (.sort .zero) (.bvar 0) 0 := rfl

/-- `(λ _ : Prop, app (bvar 1) (bvar 0))[0 := fvar 7] = λ _ : Prop, app (fvar 7) (bvar 0)`. -/
example :
    (VExpr.lam 1 (.sort .zero) (.app (.bvar 1) (.bvar 0)) 0).instantiate1 (.fvar 7) =
    VExpr.lam 1 (.sort .zero) (.app (.fvar 7) (.bvar 0)) 0 := rfl

/-- Lifting `bvar 0` at start 0 by delta 2 gives `bvar 2`; under a `lam` binder, `bvar 0` stays `0`
    while `bvar 1` becomes `bvar 3`. -/
example :
    (VExpr.lam 1 (.bvar 0) (.app (.bvar 1) (.bvar 0)) 0).liftBVars 0 2 =
    VExpr.lam 1 (.bvar 2) (.app (.bvar 3) (.bvar 0)) 0 := rfl

/-- Abstracting `fvar 5` inside `λ _ : fvar 5, app (fvar 5) (bvar 0)` gives
    `λ _ : bvar 0, app (bvar 1) (bvar 0)`. -/
example :
    (VExpr.lam 1 (.fvar 5) (.app (.fvar 5) (.bvar 0)) 0).abstract1 5 =
    VExpr.lam 1 (.bvar 0) (.app (.bvar 1) (.bvar 0)) 0 := rfl

-- =============================================================================
-- 3. Concrete Semantic Regression Tests for `IsDefEq`, `HasType`, `ValidDecl`
-- =============================================================================

/-- `(λ x : A, x) a ≡ a` via `IsDefEq.beta`. -/
theorem test_beta_id (env : VEnv) (lctx : VLctx) (A a : VExpr) :
    IsDefEq env lctx (.app (.lam 1 A (.bvar 0) 0) a) a := by
  have h := IsDefEq.beta (env := env) (lctx := lctx) 1 A (.bvar 0) a 0
  rwa [instantiate1_bvar0] at h

/-- `(λ x : A, b) a ≡ b` when `b` does not mention `x` (`b.looseBVarRange = 0`). -/
theorem test_beta_const (env : VEnv) (lctx : VLctx) (A b a : VExpr)
    (hb : b.looseBVarRange = 0) :
    IsDefEq env lctx (.app (.lam 1 A b 0) a) b := by
  have h := IsDefEq.beta (env := env) (lctx := lctx) 1 A b a 0
  rwa [instantiate1_closed hb] at h

/-- Dependent function application typing:
    if `f : Π (x : A), B x` and `a : A`, then `f a : B[0 := a]`. -/
theorem test_dep_app_typing (env : VEnv) (lctx : VLctx) (f a A B : VExpr)
    (hf : HasType env lctx f (.forallE 1 A B 0))
    (ha : HasType env lctx a A) :
    HasType env lctx (.app f a) (B.instantiate1 a) :=
  HasType.app hf ha

/-- Concrete dependent application: applying `f : Π (x : Type 0), x` to `Prop` has type `Prop`. -/
theorem test_dep_app_concrete (env : VEnv) (lctx : VLctx) (f : VExpr)
    (hf : HasType env lctx f (.forallE 1 (.sort (.succ .zero)) (.bvar 0) 0)) :
    HasType env lctx (.app f (.sort .zero)) (.sort .zero) := by
  have ha : HasType env lctx (.sort .zero) (.sort (.succ .zero)) := HasType.sort .zero
  have h := HasType.app hf ha
  rwa [instantiate1_bvar0] at h

/-- `let x : A := v in b` zeta-reduces to `b[0 := v]`. -/
theorem test_zeta_reduce (env : VEnv) (lctx : VLctx) (A v b : VExpr) :
    IsDefEq env lctx (.letE 1 A v b) (b.instantiate1 v) :=
  IsDefEq.zeta 1 A v b

/-- Concrete `let x : Type 0 := Prop in x` zeta-reduces to `Prop` and has type `Type 0`. -/
theorem test_let_concrete_zeta :
    IsDefEq [] [] (.letE 1 (.sort (.succ .zero)) (.sort .zero) (.bvar 0)) (.sort .zero) := by
  have h := IsDefEq.zeta (env := []) (lctx := []) 1 (.sort (.succ .zero)) (.sort .zero) (.bvar 0)
  rwa [instantiate1_bvar0] at h

theorem test_let_concrete_typing :
    HasType [] [] (.letE 1 (.sort (.succ .zero)) (.sort .zero) (.bvar 0)) (.sort (.succ .zero)) := by
  have hty : HasType [] [] (.sort (.succ .zero)) (.sort (.succ (.succ .zero))) := HasType.sort _
  have hval : HasType [] [] (.sort .zero) (.sort (.succ .zero)) := HasType.sort _
  have hfresh : VLctx.find? [] 1 = none := rfl
  have hbd : HasType [] [{ fvarId := 1, type := .sort (.succ .zero), val? := some (.sort .zero) }]
      ((VExpr.bvar 0).instantiate1 (.fvar 1))
      ((VExpr.sort (.succ .zero)).instantiate1 (.fvar 1)) := by
    rw [instantiate1_bvar0, instantiate1_closed rfl]
    exact HasType.fvar (d := { fvarId := 1, type := .sort (.succ .zero), val? := some (.sort .zero) }) rfl
  have h := HasType.letE (n := 1) hty hval hfresh rfl rfl rfl rfl hbd
  rwa [instantiate1_closed rfl] at h

/-- Concrete valid environment:
    1. `axiom MyProp : Prop`
    2. `def idType.{u} : Sort u → Sort u := λ (x : Sort u), x`
    Tests `ValidEnv`, `ValidDecl`, `HasType.forallE`, `HasType.lam`, `HasType.sort`, `HasType.fvar`. -/
theorem test_valid_env_polymorphic_id :
    ValidEnv [
      .defn 2 [10]
        (.forallE 1 (.sort (.param 10)) (.sort (.param 10)) 0)
        (.lam 1 (.sort (.param 10)) (.bvar 0) 0)
        0,
      .axiom 1 [] (.sort .zero)
    ] := by
  -- Step 1: `axiom 1 [] Prop` in `[]`
  have hEnv1 : ValidEnv [.axiom 1 [] (.sort .zero)] :=
    ValidEnv.cons ValidEnv.nil
      ⟨rfl, List.nodup_nil, ⟨rfl, rfl⟩, trivial, ⟨.succ .zero, HasType.sort .zero⟩⟩
  -- Step 2: `defn 2 [10] (Sort u → Sort u) (λ x : Sort u, x)` in `[axiom 1]`
  refine ValidEnv.cons hEnv1 ?_
  refine ⟨rfl, by simp, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩,
    ⟨by simp [VExpr.lparamsOk, VLevel.paramsOk], by simp [VExpr.lparamsOk, VLevel.paramsOk]⟩,
    ⟨by simp [VExpr.lparamsOk, VLevel.paramsOk], trivial⟩, ?_, ?_⟩
  · -- Type `Sort u → Sort u` has type `Sort (imax (u+1) (u+1))`
    refine ⟨.imax (.succ (.param 10)) (.succ (.param 10)), ?_⟩
    exact HasType.forallE (fid := 1)
      (HasType.sort (.param 10))
      rfl rfl rfl
      (by rw [instantiate1_closed rfl]; exact HasType.sort (.param 10))
  · -- Value `λ x : Sort u, x` has type `Sort u → Sort u`
    exact HasType.lam (fid := 1)
      (HasType.sort (.param 10))
      rfl rfl rfl rfl
      (by
        rw [instantiate1_bvar0, instantiate1_closed rfl]
        exact HasType.fvar (d := { fvarId := 1, type := .sort (.param 10), val? := none }) rfl)

-- =============================================================================
-- 4. S0 Lean4Lean Parity Regression Tests: `eta`, `proofIrrel`, `litNat`, `litStr`
-- =============================================================================

/-- Sanity lemma for `IsDefEq.eta`: any well-typed function `f : Π (x : A), B` is
    definitionally equal to its eta-expansion `λ (x : A), (f↑1) x`. -/
theorem test_eta_expand (env : VEnv) (lctx : VLctx) (n : VName) (A B f : VExpr) (bi : UInt32)
    (hf : HasType env lctx f (.forallE n A B bi)) :
    IsDefEq env lctx f (.lam n A (.app (f.liftBVars 0 1) (.bvar 0)) bi) :=
  IsDefEq.eta hf

/-- Derived kernel eta-equivalence rule (matching `$r2_def_eq_eta`):
    if `f : Π (x : dom), bodyTy` has no loose BVars, `fid` is fresh in `lctx`, and
    `b[0 := fvar fid] ≡ f (fvar fid)` in the extended context, then `(λ x : dom, b) ≡ f`. -/
theorem test_eta_lam_vs_other (env : VEnv) (lctx : VLctx)
    (n1 n2 fid : VName) (dom bodyTy b f : VExpr) (bi1 bi2 : UInt32)
    (hf : HasType env lctx f (.forallE n2 dom bodyTy bi2))
    (hflbr : f.looseBVarRange = 0)
    (hfresh : VLctx.find? lctx fid = none)
    (hbFresh : b.occursFVar fid = false)
    (hfFresh : f.occursFVar fid = false)
    (hbody : IsDefEq env ({ fvarId := fid, type := dom, val? := none } :: lctx)
      (b.instantiate1 (.fvar fid)) (.app f (.fvar fid))) :
    IsDefEq env lctx (.lam n1 dom b bi1) f := by
  have heta : IsDefEq env lctx f (.lam n2 dom (.app (f.liftBVars 0 1) (.bvar 0)) bi2) :=
    IsDefEq.eta hf
  have hlift : f.liftBVars 0 1 = f := VExpr.liftBVars_of_lbr_le 1 f 0 (by omega)
  rw [hlift] at heta
  have hlam : IsDefEq env lctx (.lam n1 dom b bi1) (.lam n2 dom (.app f (.bvar 0)) bi2) := by
    refine IsDefEq.lam (IsDefEq.refl dom) hfresh hbFresh (by simp [VExpr.occursFVar, hfFresh]) ?_
    have happ : (VExpr.app f (.bvar 0)).instantiate1 (.fvar fid) = .app f (.fvar fid) := by
      simp [VExpr.instantiate1, VExpr.instantiate1At,
        VExpr.instantiate1At_of_lbr_le (.fvar fid) f 0 (by omega), liftBVars_zero_delta]
    rw [happ]
    exact hbody
  exact IsDefEq.trans hlam (IsDefEq.symm heta)

/-- Concrete function-eta test: `axiom f : Prop → Prop ⊢ f ≡ λ (x : Prop), f x`. -/
theorem test_eta_concrete_const :
    let env : VEnv := [.axiom 1 [] (.forallE 2 (.sort .zero) (.sort .zero) 0)]
    IsDefEq env [] (.const 1 []) (.lam 2 (.sort .zero) (.app (.const 1 []) (.bvar 0)) 0) := by
  intro env
  have hf : HasType env [] (.const 1 []) (.forallE 2 (.sort .zero) (.sort .zero) 0) := by
    have h := HasType.const (env := env) (lctx := []) (c := 1)
      (d := .axiom 1 [] (.forallE 2 (.sort .zero) (.sort .zero) 0)) (ls := []) rfl rfl
    simpa [VDecl.type, VDecl.lparams, VExpr.substLevels_nil] using h
  exact IsDefEq.eta hf

/-- Concrete proof-irrelevance test in `Prop` (`Sort .zero`):
    given `axiom P : Prop`, `axiom h1 : P`, `axiom h2 : P`, we have `h1 ≡ h2`. -/
theorem test_proofIrrel_concrete :
    let env : VEnv := [
      .axiom 3 [] (.const 1 []),
      .axiom 2 [] (.const 1 []),
      .axiom 1 [] (.sort .zero)
    ]
    IsDefEq env [] (.const 2 []) (.const 3 []) := by
  intro env
  have hp : HasType env [] (.const 1 []) (.sort .zero) := by
    have h := HasType.const (env := env) (lctx := []) (c := 1)
      (d := .axiom 1 [] (.sort .zero)) (ls := []) rfl rfl
    simpa [VDecl.type, VDecl.lparams, VExpr.substLevels_nil] using h
  have h1 : HasType env [] (.const 2 []) (.const 1 []) := by
    have h := HasType.const (env := env) (lctx := []) (c := 2)
      (d := .axiom 2 [] (.const 1 [])) (ls := []) rfl rfl
    simpa [VDecl.type, VDecl.lparams, VExpr.substLevels_nil] using h
  have h2 : HasType env [] (.const 3 []) (.const 1 []) := by
    have h := HasType.const (env := env) (lctx := []) (c := 3)
      (d := .axiom 3 [] (.const 1 [])) (ls := []) rfl rfl
    simpa [VDecl.type, VDecl.lparams, VExpr.substLevels_nil] using h
  exact IsDefEq.proofIrrel hp h1 h2

/-- Concrete `HasType.litNat` regression test: `42 : Nat` when `Nat` is declared in `env`. -/
theorem test_litNat_typing :
    let env : VEnv := [.induct 100 [] (.sort (.succ .zero)) 0 0]
    HasType env [] (.litNat 42 0 0) (.const 100 []) :=
  HasType.litNat (d := .induct 100 [] (.sort (.succ .zero)) 0 0) rfl rfl

/-- Concrete `HasType.litStr` regression test: `"hello" : String` when `String` is declared in `env`. -/
theorem test_litStr_typing :
    let env : VEnv := [.induct 200 [] (.sort (.succ .zero)) 0 0]
    HasType env [] (.litStr 0x100) (.const 200 []) :=
  HasType.litStr (d := .induct 200 [] (.sort (.succ .zero)) 0 0) rfl rfl

-- =============================================================================
-- 5. Wave 22 S0 Regression Tests: `occursFVar` Freshness & `HasType.proj`
-- =============================================================================

/-- `occursFVar` detects an unbound `fvar fid` inside a binder body. -/
example : (VExpr.app (.bvar 0) (.fvar 7)).occursFVar 7 = true := rfl
example : (VExpr.app (.bvar 0) (.fvar 7)).occursFVar 8 = false := rfl

/-- Closed expressions contain no `fvar`, so `occursFVar fid = false` for every `fid`. -/
theorem test_closed_not_occursFVar (e : VExpr) (fid : VName) (hc : e.isClosed) :
    e.occursFVar fid = false :=
  VExpr.occursFVar_of_containsFVar_false fid e hc.2

/-- Concrete `HasType.proj` regression test for a 2-parameter structure `Pair A B`
    with constructor `Pair.mk : ∀ (A : Prop) (B : Prop), A → B → Pair A B`. -/
theorem test_proj_typing_pair :
    let pairTy := VExpr.forallE 1 (.sort .zero) (.forallE 2 (.sort .zero) (.sort .zero) 0) 0
    let ctorTy :=
      VExpr.forallE 1 (.sort .zero)
        (.forallE 2 (.sort .zero)
          (.forallE 3 (.bvar 1)
            (.forallE 4 (.bvar 1)
              (.app (.app (.const 300 []) (.bvar 3)) (.bvar 2)) 0) 0) 0) 0
    let env : VEnv := [
      .axiom 304 [] (.app (.app (.const 300 []) (.const 302 [])) (.const 303 [])),
      .axiom 303 [] (.sort .zero),
      .axiom 302 [] (.sort .zero),
      .ctor 301 [] ctorTy 300 0 2 2,
      .induct 300 [] pairTy 2 0
    ]
    HasType env [] (.proj 300 0 (.const 304 [])) (.const 302 []) ∧
    HasType env [] (.proj 300 1 (.const 304 [])) (.const 303 []) := by
  intro pairTy ctorTy env
  have hp : HasType env [] (.const 304 []) (VExpr.mkAppList (.const 300 []) [.const 302 [], .const 303 []]) := by
    have h := HasType.const (env := env) (lctx := []) (c := 304)
      (d := .axiom 304 [] (.app (.app (.const 300 []) (.const 302 [])) (.const 303 []))) (ls := []) rfl rfl
    simpa [VDecl.type, VDecl.lparams, VExpr.substLevels_nil, VExpr.mkAppList] using h
  constructor
  · exact HasType.proj (sname := 300) (ctorName := 301) (idx := 0)
      (indLparams := []) (indTy := pairTy) (ctorTy := ctorTy)
      (numParams := 2) (numFields := 2) (ls := []) (params := [.const 302 [], .const 303 []])
      rfl rfl rfl rfl (by decide) hp rfl
  · exact HasType.proj (sname := 300) (ctorName := 301) (idx := 1)
      (indLparams := []) (indTy := pairTy) (ctorTy := ctorTy)
      (numParams := 2) (numFields := 2) (ls := []) (params := [.const 302 [], .const 303 []])
      rfl rfl rfl rfl (by decide) hp rfl

-- =============================================================================
-- 6. Wave 23 S0 Full Parity Tests: `proj`, `quot`, `iota`, `natLit`, `StrictlyPositive`
-- =============================================================================

/-- Concrete `IsDefEq.proj` reduction: `.proj Pair 0 (Pair.mk A B a b) ≡ a` and `.1 ≡ b`. -/
theorem test_proj_reduce_pair (A B a b : VExpr) :
    let pairTy := VExpr.forallE 1 (.sort .zero) (.forallE 2 (.sort .zero) (.sort .zero) 0) 0
    let ctorTy := VExpr.sort .zero
    let env : VEnv := [.ctor 301 [] ctorTy 300 0 2 2, .induct 300 [] pairTy 2 0]
    let mk := VExpr.mkAppList (.const 301 []) [A, B, a, b]
    IsDefEq env [] (.proj 300 0 mk) a ∧ IsDefEq env [] (.proj 300 1 mk) b := by
  intro pairTy ctorTy env mk
  exact ⟨IsDefEq.proj (ctorName := 301) (indLparams := []) (indTy := pairTy) (ctorTy := ctorTy)
           (numParams := 2) (numFields := 2) (ctorLs := []) (args := [A, B, a, b])
           rfl rfl (by decide) rfl rfl,
         IsDefEq.proj (ctorName := 301) (indLparams := []) (indTy := pairTy) (ctorTy := ctorTy)
           (numParams := 2) (numFields := 2) (ctorLs := []) (args := [A, B, a, b])
           rfl rfl (by decide) rfl rfl⟩

/-- Concrete `IsDefEq.quot` reduction: `Quot.lift.{u, v} α r β f h (Quot.mk.{u} α r a) ≡ f a`. -/
theorem test_quot_reduce (u v : VLevel) (α r β f h a : VExpr) :
    let env : VEnv := [
      .quot 402 [10, 11] (quotLiftType 400 403 10 11),
      .quot 401 [10] (quotMkType 400 10),
      .quot 400 [10] (quotType 10)
    ]
    IsDefEq env []
      (VExpr.mkAppList (.const 402 [u, v])
        [α, r, β, f, h, VExpr.mkAppList (.const 401 [u]) [α, r, a]])
      (.app f a) :=
  IsDefEq.quot (nQuot := 400) (nMk := 401) (nLift := 402) rfl rfl rfl

/-- Concrete `IsDefEq.iota` reduction for `Nat.rec` on `Nat.zero` and `Nat.succ n`. -/
theorem test_iota_reduce_nat (m hz hs n : VExpr) :
    let env : VEnv := [
      .recursor 503 [10] (.sort .zero) 0 0 1 2,
      .ctor 502 [] (.forallE 0 (.const 500 []) (.const 500 []) 0) 500 1 0 1,
      .ctor 501 [] (.const 500 []) 500 0 0 0,
      .induct 500 [] (.sort (.succ .zero)) 0 0
    ]
    IsDefEq env []
      (VExpr.mkAppList (.const 503 [.zero]) [m, hz, hs, .const 501 []]) hz ∧
    IsDefEq env []
      (VExpr.mkAppList (.const 503 [.zero]) [m, hz, hs, .app (.const 502 []) n])
      (.app (.app hs n) (VExpr.mkAppList (.const 503 [.zero]) [m, hz, hs, n])) := by
  intro env
  constructor
  · exact IsDefEq.iota (recName := 503) (ctorName := 501) (indName := 500)
      (params := []) (motives := [m]) (minors := [hz, hs]) (indices := [])
      (ctorParams := []) (fields := []) (minor := hz) (argSpecs := []) (minorArgs := [])
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · exact IsDefEq.iota (recName := 503) (ctorName := 502) (indName := 500)
      (params := []) (motives := [m]) (minors := [hz, hs]) (indices := [])
      (ctorParams := []) (fields := [n]) (minor := hs)
      (argSpecs := [.field 0, .ih 0 []])
      (minorArgs := [n, VExpr.mkAppList (.const 503 [.zero]) [m, hz, hs, n]])
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- Concrete `IsDefEq.natLitZero` and `IsDefEq.natLitSucc` reduction: `1 ≡ Nat.succ Nat.zero`. -/
theorem test_natLit_reduce :
    let env : VEnv := [
      .ctor 502 [] (.forallE 0 (.const 500 []) (.const 500 []) 0) 500 1 0 1,
      .ctor 501 [] (.const 500 []) 500 0 0 0,
      .induct 500 [] (.sort (.succ .zero)) 0 0
    ]
    IsDefEq env [] (.litNat 0 0 0) (.const 501 []) ∧
    IsDefEq env [] (.litNat 1 0 0) (.app (.const 502 []) (.const 501 [])) := by
  intro env
  have h0 : IsDefEq env [] (.litNat 0 0 0) (.const 501 []) :=
    IsDefEq.natLitZero (natZeroName := 501) (d := .ctor 501 [] (.const 500 []) 500 0 0 0) rfl rfl
  have h1 : IsDefEq env [] (.litNat 1 0 0) (.app (.const 502 []) (.litNat 0 0 0)) :=
    IsDefEq.natLitSucc (a := 0) (natSuccName := 502)
      (d := .ctor 502 [] (.forallE 0 (.const 500 []) (.const 500 []) 0) 500 1 0 1)
      rfl rfl (by decide)
  exact ⟨h0, IsDefEq.trans h1 (IsDefEq.app (IsDefEq.refl _) h0)⟩

/-- Strict positivity sanity test: `Nat` is strictly positive in `[Nat]`, and `Prop → Nat` is too. -/
theorem test_strictly_positive_nat :
    StrictlyPositive [500] (.const 500 []) ∧
    StrictlyPositive [500] (.forallE 0 (.sort .zero) (.const 500 []) 0) :=
  ⟨StrictlyPositive.recApp (args := []) (by simp) (by simp),
   StrictlyPositive.arrow rfl (StrictlyPositive.recApp (args := []) (by simp) (by simp))⟩

-- =============================================================================
-- 7. Wave 24 S0 Parity Tests: `IsDefEq.strLit`, `ValidDeclStrict`, `ValidEnvStrict`
-- =============================================================================

/-- Concrete `IsDefEq.strLit` reduction: string literal reduces to `String.mk charList`. -/
theorem test_strLit_reduce (strOff : UInt32) (charList : VExpr) :
    let env : VEnv := [
      .ctor 601 [] (.forallE 0 (.const 602 []) (.const 600 []) 0) 600 0 0 1,
      .induct 600 [] (.sort (.succ .zero)) 0 0
    ]
    IsDefEq env [] (.litStr strOff) (.app (.const 601 []) charList) :=
  IsDefEq.strLit (strMkName := 601)
    (d := .ctor 601 [] (.forallE 0 (.const 602 []) (.const 600 []) 0) 600 0 0 1) rfl rfl

/-- Concrete `ValidDeclStrict` & `ValidEnvStrict` for `Nat`, `Nat.zero`, and `Nat.succ`
    (checking `ValidCtorFields`, strict positivity, and universe bound `Type 0 ≤ Type 0`). -/
theorem test_validEnvStrict_nat :
    let dNat  : VDecl := .induct 500 [] (.sort (.succ .zero)) 0 0
    let dZero : VDecl := .ctor 501 [] (.const 500 []) 500 0 0 0
    let dSucc : VDecl := .ctor 502 [] (.forallE 0 (.const 500 []) (.const 500 []) 0) 500 1 0 1
    ValidEnvStrict [dSucc, dZero, dNat] ∧ ValidEnv [dSucc, dZero, dNat] := by
  intro dNat dZero dSucc
  have hNat : ValidDeclStrict [] dNat :=
    ⟨rfl, List.nodup_nil, ⟨rfl, rfl⟩, by simp [VExpr.lparamsOk, VLevel.paramsOk],
      .succ (.succ .zero), HasType.sort (.succ .zero)⟩
  have hEnv1 : ValidEnvStrict [dNat] := .cons .nil hNat
  have hZeroTy : HasType [dNat] [] (.const 500 []) (.sort (.succ .zero)) :=
    HasType.const (d := dNat) rfl rfl
  have hZero : ValidDeclStrict [dNat] dZero := by
    refine ⟨⟨rfl, rfl, List.nodup_nil, ⟨rfl, rfl⟩, by simp [VExpr.lparamsOk], .succ .zero, hZeroTy⟩,
      [], .sort (.succ .zero), 0, 0, .succ .zero, rfl, rfl, rfl,
      ValidCtorFields.result (ls := []) (args := []) (by simp)⟩
  have hEnv2 : ValidEnvStrict [dZero, dNat] := .cons hEnv1 hZero
  have hSuccTy : HasType [dZero, dNat] []
      (.forallE 0 (.const 500 []) (.const 500 []) 0) (.sort (.imax (.succ .zero) (.succ .zero))) :=
    HasType.forallE (fid := 900)
      (HasType.const (d := dNat) rfl rfl) rfl rfl rfl
      (HasType.const (d := dNat) rfl rfl)
  have hSucc : ValidDeclStrict [dZero, dNat] dSucc := by
    refine ⟨⟨rfl, rfl, List.nodup_nil, ⟨rfl, rfl⟩, by simp [VExpr.lparamsOk], .imax (.succ .zero) (.succ .zero), hSuccTy⟩,
      [], .sort (.succ .zero), 0, 0, .succ .zero, rfl, rfl, rfl, ?_⟩
    exact ValidCtorFields.field (fid := 900) (u := .succ .zero)
      (HasType.const (d := dNat) rfl rfl)
      (StrictlyPositive.recApp (args := []) (by simp) (by simp))
      (fun _ _ => Nat.le_refl 1) rfl rfl rfl
      (ValidCtorFields.result (ls := []) (args := []) (by simp))
  have hEnv3 : ValidEnvStrict [dSucc, dZero, dNat] := .cons hEnv2 hSucc
  exact ⟨hEnv3, hEnv3.toValidEnv⟩

/-- Concrete `ValidDeclStrict` for `axiom`, `defn`, and `recursor` (with motive arity `≥ 1`). -/
theorem test_validDeclStrict_core_and_rec :
    let dAx  : VDecl := .axiom 700 [] (.sort .zero)
    let dDef : VDecl := .defn 701 [] (.sort (.succ .zero)) (.sort .zero) 0
    let dRec : VDecl := .recursor 702 [10] (.sort (.param 10)) 0 0 1 0
    ValidEnvStrict [dRec, dDef, dAx] := by
  intro dAx dDef dRec
  have hAx : ValidDeclStrict [] dAx :=
    ⟨rfl, List.nodup_nil, ⟨rfl, rfl⟩, by simp [VExpr.lparamsOk, VLevel.paramsOk],
      .succ .zero, HasType.sort .zero⟩
  have hDef : ValidDeclStrict [dAx] dDef :=
    ⟨rfl, List.nodup_nil, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩,
      by simp [VExpr.lparamsOk, VLevel.paramsOk], by simp [VExpr.lparamsOk, VLevel.paramsOk],
      ⟨.succ (.succ .zero), HasType.sort (.succ .zero)⟩, HasType.sort .zero⟩
  have hRec : ValidDeclStrict [dDef, dAx] dRec :=
    ⟨⟨rfl, by simp, ⟨rfl, rfl⟩, by simp [VExpr.lparamsOk, VLevel.paramsOk],
      .succ (.param 10), HasType.sort (.param 10)⟩, Nat.le_refl 1⟩
  exact .cons (.cons (.cons .nil hAx) hDef) hRec

-- =============================================================================
-- 8. Wave 28 S0 Mutual-Inductive & Mutual-Recursor Parity Regression Tests
-- =============================================================================

/-- Mutual inductive `Even`/`Odd` strict positivity, `ValidCtorFields`, and full
    `ValidEnvStrict` including BOTH mutual recursors (`Even.rec`, `Odd.rec`) with
    `numMotives = 2 ≥ 1` and `numMinors = 3`. -/
theorem test_validEnvStrict_mutual_even_odd :
    let dEven     : VDecl := .induct 800 [] (.sort (.succ .zero)) 0 0
    let dOdd      : VDecl := .induct 801 [] (.sort (.succ .zero)) 0 0
    let dEvenZero : VDecl := .ctor 802 [] (.const 800 []) 800 0 0 0
    let dEvenSucc : VDecl := .ctor 803 [] (.forallE 0 (.const 801 []) (.const 800 []) 0) 800 1 0 1
    let dOddSucc  : VDecl := .ctor 804 [] (.forallE 0 (.const 800 []) (.const 801 []) 0) 801 0 0 1
    let recTy (target : VName) : VExpr :=
      .forallE 0 (.forallE 0 (.const 800 []) (.sort (.param 10)) 0)
        (.forallE 0 (.forallE 0 (.const 801 []) (.sort (.param 10)) 0)
          (.forallE 0 (.const target []) (.sort (.param 10)) 0) 0) 0
    let dEvenRec  : VDecl := .recursor 805 [10] (recTy 800) 0 0 2 3
    let dOddRec   : VDecl := .recursor 806 [10] (recTy 801) 0 0 2 3
    let envBase   : VEnv  := [dOdd, dEven]
    StrictlyPositive [800, 801] (.const 801 []) ∧
    StrictlyPositive [800, 801] (.const 800 []) ∧
    ValidCtorFields envBase [800, 801] 800 (.succ .zero) [] (.forallE 0 (.const 801 []) (.const 800 []) 0) ∧
    ValidCtorFields envBase [800, 801] 801 (.succ .zero) [] (.forallE 0 (.const 800 []) (.const 801 []) 0) ∧
    ValidEnvStrict [dOddRec, dEvenRec, dOddSucc, dEvenSucc, dEvenZero, dOdd, dEven] := by
  intro dEven dOdd dEvenZero dEvenSucc dOddSucc recTy dEvenRec dOddRec envBase
  have hSpOdd : StrictlyPositive [800, 801] (.const 801 []) :=
    StrictlyPositive.recApp (args := []) (by simp) (by simp)
  have hSpEven : StrictlyPositive [800, 801] (.const 800 []) :=
    StrictlyPositive.recApp (args := []) (by simp) (by simp)
  have hEven : ValidDeclStrict [] dEven :=
    ⟨rfl, List.nodup_nil, ⟨rfl, rfl⟩, by simp [VExpr.lparamsOk, VLevel.paramsOk],
      .succ (.succ .zero), HasType.sort (.succ .zero)⟩
  have hEnv1 : ValidEnvStrict [dEven] := .cons .nil hEven
  have hOdd : ValidDeclStrict [dEven] dOdd :=
    ⟨rfl, List.nodup_nil, ⟨rfl, rfl⟩, by simp [VExpr.lparamsOk, VLevel.paramsOk],
      .succ (.succ .zero), HasType.sort (.succ .zero)⟩
  have hEnv2 : ValidEnvStrict envBase := .cons hEnv1 hOdd
  have hCtorMutEven : ValidCtorFields envBase [800, 801] 800 (.succ .zero) []
      (.forallE 0 (.const 801 []) (.const 800 []) 0) :=
    ValidCtorFields.field (fid := 910) (u := .succ .zero)
      (HasType.const (d := dOdd) rfl rfl) hSpOdd (fun _ _ => Nat.le_refl 1) rfl rfl rfl
      (ValidCtorFields.result (ls := []) (args := []) (by simp))
  have hCtorMutOdd : ValidCtorFields envBase [800, 801] 801 (.succ .zero) []
      (.forallE 0 (.const 800 []) (.const 801 []) 0) :=
    ValidCtorFields.field (fid := 911) (u := .succ .zero)
      (HasType.const (d := dEven) rfl rfl) hSpEven (fun _ _ => Nat.le_refl 1) rfl rfl rfl
      (ValidCtorFields.result (ls := []) (args := []) (by simp))
  have hEvenZero : ValidDeclStrict envBase dEvenZero := by
    refine ⟨⟨rfl, rfl, List.nodup_nil, ⟨rfl, rfl⟩, by simp [VExpr.lparamsOk], .succ .zero,
      HasType.const (d := dEven) rfl rfl⟩,
      [], .sort (.succ .zero), 0, 0, .succ .zero, rfl, rfl, rfl,
      ValidCtorFields.result (ls := []) (args := []) (by simp)⟩
  have hEnv3 : ValidEnvStrict (dEvenZero :: envBase) := .cons hEnv2 hEvenZero
  have hEvenSucc : ValidDeclStrict (dEvenZero :: envBase) dEvenSucc := by
    refine ⟨⟨rfl, rfl, List.nodup_nil, ⟨rfl, rfl⟩, by simp [VExpr.lparamsOk],
      .imax (.succ .zero) (.succ .zero),
      HasType.forallE (fid := 912) (HasType.const (d := dOdd) rfl rfl) rfl rfl rfl
        (HasType.const (d := dEven) rfl rfl)⟩,
      [], .sort (.succ .zero), 0, 0, .succ .zero, rfl, rfl, rfl,
      ValidCtorFields.field (fid := 912) (u := .succ .zero)
        (HasType.const (d := dOdd) rfl rfl)
        (StrictlyPositive.nonRec rfl)
        (fun _ _ => Nat.le_refl 1) rfl rfl rfl
        (ValidCtorFields.result (ls := []) (args := []) (by simp))⟩
  have hEnv4 : ValidEnvStrict (dEvenSucc :: dEvenZero :: envBase) := .cons hEnv3 hEvenSucc
  have hOddSucc : ValidDeclStrict (dEvenSucc :: dEvenZero :: envBase) dOddSucc := by
    refine ⟨⟨rfl, rfl, List.nodup_nil, ⟨rfl, rfl⟩, by simp [VExpr.lparamsOk],
      .imax (.succ .zero) (.succ .zero),
      HasType.forallE (fid := 913) (HasType.const (d := dEven) rfl rfl) rfl rfl rfl
        (HasType.const (d := dOdd) rfl rfl)⟩,
      [], .sort (.succ .zero), 0, 0, .succ .zero, rfl, rfl, rfl,
      ValidCtorFields.field (fid := 913) (u := .succ .zero)
        (HasType.const (d := dEven) rfl rfl)
        (StrictlyPositive.nonRec rfl)
        (fun _ _ => Nat.le_refl 1) rfl rfl rfl
        (ValidCtorFields.result (ls := []) (args := []) (by simp))⟩
  have hEnv5 : ValidEnvStrict (dOddSucc :: dEvenSucc :: dEvenZero :: envBase) := .cons hEnv4 hOddSucc
  have hRecTy : ∀ (E : VEnv) (tgt : VName) (hEvenF : E.find? 800 = some dEven)
      (hOddF : E.find? 801 = some dOdd) (hTgtF : E.find? tgt = some (.induct tgt [] (.sort (.succ .zero)) 0 0)),
      ∃ u, HasType E [] (recTy tgt) (.sort u) := by
    intro E tgt hEvenF hOddF hTgtF
    refine ⟨_, HasType.forallE (fid := 920)
      (HasType.forallE (fid := 921) (HasType.const (d := dEven) hEvenF rfl) rfl rfl rfl (HasType.sort (.param 10)))
      rfl rfl rfl
      (HasType.forallE (fid := 922)
        (HasType.forallE (fid := 923) (HasType.const (d := dOdd) hOddF rfl) rfl rfl rfl (HasType.sort (.param 10)))
        rfl rfl rfl
        (HasType.forallE (fid := 924)
          (HasType.const (d := .induct tgt [] (.sort (.succ .zero)) 0 0) hTgtF rfl)
          rfl rfl rfl (HasType.sort (.param 10))))⟩
  have hEvenRec : ValidDeclStrict (dOddSucc :: dEvenSucc :: dEvenZero :: envBase) dEvenRec :=
    ⟨⟨rfl, by simp, ⟨rfl, rfl⟩, by simp [recTy, VExpr.lparamsOk, VLevel.paramsOk],
      hRecTy _ 800 rfl rfl rfl⟩, by decide⟩
  have hEnv6 : ValidEnvStrict (dEvenRec :: dOddSucc :: dEvenSucc :: dEvenZero :: envBase) :=
    .cons hEnv5 hEvenRec
  have hOddRec : ValidDeclStrict (dEvenRec :: dOddSucc :: dEvenSucc :: dEvenZero :: envBase) dOddRec :=
    ⟨⟨rfl, by simp, ⟨rfl, rfl⟩, by simp [recTy, VExpr.lparamsOk, VLevel.paramsOk],
      hRecTy _ 801 rfl rfl rfl⟩, by decide⟩
  exact ⟨hSpOdd, hSpEven, hCtorMutEven, hCtorMutOdd, .cons hEnv6 hOddRec⟩

end Spec.SpecTests
