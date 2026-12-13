/-!
  `Spec.TypeTheory` — Single Canonical Independent Specification of Lean 4's Type Theory.

  Lean4Lean-style mathematical specification, completely independent of Wasm32 linear
  memory, arenas, hash tables, caches, and bytecode execution. All formal soundness
  theorems in `verify/` (including `Proofs.ExprCore` and `VerticalSoundness`) denote
  into this single canonical AST and typing judgment.
-/

namespace Spec

/-- Canonical interned identifier for names (independent of memory representation). -/
abbrev VName := UInt32

-- =============================================================================
-- 1. Universe Levels (`VLevel`) & Valuation Semantics
-- =============================================================================

/-- Mathematical universe level AST. -/
inductive VLevel where
  | zero
  | succ  (u : VLevel)
  | max   (u v : VLevel)
  | imax  (u v : VLevel)
  | param (name : VName)
  deriving Repr, DecidableEq

/-- Valuation semantics of `VLevel` into `Nat`. -/
def VLevel.eval (val : VName → Nat) : VLevel → Nat
  | .zero     => 0
  | .succ u   => u.eval val + 1
  | .max u v  => Nat.max (u.eval val) (v.eval val)
  | .imax u v => if v.eval val = 0 then 0 else Nat.max (u.eval val) (v.eval val)
  | .param n  => val n

/-- Semantic universe ordering: `u ≥ v` under all valuations. -/
def VLevel.isGeq (u v : VLevel) : Prop :=
  ∀ val : VName → Nat, v.eval val ≤ u.eval val

/-- Semantic universe equivalence: `u ≡ v` under all valuations. -/
def VLevel.isEquiv (u v : VLevel) : Prop :=
  ∀ val : VName → Nat, u.eval val = v.eval val

theorem VLevel.isEquiv_refl (u : VLevel) : u.isEquiv u :=
  fun _ => rfl

theorem VLevel.isEquiv_symm {u v : VLevel} (h : u.isEquiv v) : v.isEquiv u :=
  fun val => (h val).symm

theorem VLevel.isEquiv_trans {u v w : VLevel} (h1 : u.isEquiv v) (h2 : v.isEquiv w) :
    u.isEquiv w :=
  fun val => (h1 val).trans (h2 val)

theorem VLevel.isEquiv_iff_isGeq (u v : VLevel) :
    u.isEquiv v ↔ u.isGeq v ∧ v.isGeq u := by
  constructor
  · intro h; exact ⟨fun val => Nat.le_of_eq (h val).symm, fun val => Nat.le_of_eq (h val)⟩
  · intro ⟨h1, h2⟩ val; exact Nat.le_antisymm (h2 val) (h1 val)

theorem VLevel.imax_zero_right (u : VLevel) : (VLevel.imax u .zero).isEquiv .zero := by
  intro val; simp [VLevel.eval]

theorem VLevel.imax_zero_left (v : VLevel) : (VLevel.imax .zero v).isEquiv v := by
  intro val
  simp only [VLevel.eval]
  split
  · next h => exact h.symm
  · exact Nat.zero_max _

theorem VLevel.imax_one_left (v : VLevel) : (VLevel.imax (.succ .zero) v).isEquiv v := by
  intro val
  simp only [VLevel.eval]
  split
  · next h => exact h.symm
  · next h => simp only [Nat.max_def]; split <;> omega

theorem VLevel.max_zero_left (v : VLevel) : (VLevel.max .zero v).isEquiv v := by
  intro val; simp [VLevel.eval]

theorem VLevel.max_zero_right (u : VLevel) : (VLevel.max u .zero).isEquiv u := by
  intro val; simp [VLevel.eval]

theorem VLevel.max_idem (u : VLevel) : (VLevel.max u u).isEquiv u := by
  intro val; simp [VLevel.eval]

/-- Whether `u` contains any universe parameter (`VLevel.param`). -/
def VLevel.hasParam : VLevel → Bool
  | .zero     => false
  | .succ u   => u.hasParam
  | .max u v  => u.hasParam || v.hasParam
  | .imax u v => u.hasParam || v.hasParam
  | .param _  => true

/-- All universe parameters occurring in `u` are declared in `params`. -/
def VLevel.paramsOk (params : List VName) : VLevel → Prop
  | .zero     => True
  | .succ u   => u.paramsOk params
  | .max u v  => u.paramsOk params ∧ v.paramsOk params
  | .imax u v => u.paramsOk params ∧ v.paramsOk params
  | .param n  => n ∈ params

theorem VLevel.paramsOk_of_no_param (params : List VName) :
    ∀ u : VLevel, u.hasParam = false → u.paramsOk params
  | .zero, _ => trivial
  | .succ u, h => VLevel.paramsOk_of_no_param params u h
  | .max u v, h => by
    simp only [VLevel.hasParam, Bool.or_eq_false_iff] at h
    exact ⟨VLevel.paramsOk_of_no_param params u h.1, VLevel.paramsOk_of_no_param params v h.2⟩
  | .imax u v, h => by
    simp only [VLevel.hasParam, Bool.or_eq_false_iff] at h
    exact ⟨VLevel.paramsOk_of_no_param params u h.1, VLevel.paramsOk_of_no_param params v h.2⟩
  | .param _, h => by simp [VLevel.hasParam] at h

/-- Look up a universe parameter name in parallel `(params, args)` lists. -/
def lookupLevelParam (name : VName) : List VName → List VLevel → Option VLevel
  | p :: ps, a :: as => if name == p then some a else lookupLevelParam name ps as
  | _, _ => none

/-- Pure mathematical universe level substitution. -/
def VLevel.subst (params : List VName) (args : List VLevel) : VLevel → VLevel
  | .zero     => .zero
  | .succ u   => .succ (u.subst params args)
  | .max u v  => .max (u.subst params args) (v.subst params args)
  | .imax u v => .imax (u.subst params args) (v.subst params args)
  | .param n  => (lookupLevelParam n params args).getD (.param n)

theorem VLevel.subst_of_no_param (params : List VName) (args : List VLevel) :
    ∀ u : VLevel, u.hasParam = false → u.subst params args = u
  | .zero, _ => rfl
  | .succ u, h => by simp [VLevel.subst, VLevel.subst_of_no_param params args u h]
  | .max u v, h => by
    simp only [VLevel.hasParam, Bool.or_eq_false_iff] at h
    simp [VLevel.subst, VLevel.subst_of_no_param params args u h.1,
      VLevel.subst_of_no_param params args v h.2]
  | .imax u v, h => by
    simp only [VLevel.hasParam, Bool.or_eq_false_iff] at h
    simp [VLevel.subst, VLevel.subst_of_no_param params args u h.1,
      VLevel.subst_of_no_param params args v h.2]
  | .param _, h => by simp [VLevel.hasParam] at h

theorem VLevel.subst_nil : ∀ u : VLevel, u.subst [] [] = u
  | .zero     => rfl
  | .succ u   => by simp [VLevel.subst, VLevel.subst_nil u]
  | .max u v  => by simp [VLevel.subst, VLevel.subst_nil u, VLevel.subst_nil v]
  | .imax u v => by simp [VLevel.subst, VLevel.subst_nil u, VLevel.subst_nil v]
  | .param n  => rfl

-- =============================================================================
-- 2. Expressions (`VExpr`), BVar/FVar Operations & Level Substitution
-- =============================================================================

/-- Single canonical mathematical Lean 4 expression AST (12 constructors matching tags 0..11). -/
inductive VExpr where
  | bvar    (idx : Nat)                                          -- tag 0
  | fvar    (id : VName)                                         -- tag 1
  | sort    (lvl : VLevel)                                       -- tag 2
  | const   (name : VName) (lvls : List VLevel)                  -- tag 3
  | app     (fn arg : VExpr)                                     -- tag 4
  | lam     (name : VName) (dom body : VExpr) (binfo : UInt32)   -- tag 5
  | forallE (name : VName) (dom body : VExpr) (binfo : UInt32)   -- tag 6
  | letE    (name : VName) (ty val body : VExpr)                 -- tag 7
  | litNat  (a b c : UInt32)                                     -- tag 8
  | litStr  (strOff : UInt32)                                    -- tag 9
  | proj    (sname idx : UInt32) (inner : VExpr)                 -- tag 10
  | mdata   (inner : VExpr)                                      -- tag 11
  deriving Repr, DecidableEq

/-- Canonical constructor tag code (0..11). -/
def VExpr.tag : VExpr → UInt32
  | .bvar _          => 0
  | .fvar _          => 1
  | .sort _          => 2
  | .const _ _       => 3
  | .app _ _         => 4
  | .lam _ _ _ _     => 5
  | .forallE _ _ _ _ => 6
  | .letE _ _ _ _    => 7
  | .litNat _ _ _    => 8
  | .litStr _        => 9
  | .proj _ _ _      => 10
  | .mdata _         => 11

/-- Strict upper bound on loose de Bruijn indices occurring in `e` (`lbr`). -/
def VExpr.looseBVarRange : VExpr → Nat
  | .bvar idx        => idx + 1
  | .fvar _          => 0
  | .sort _          => 0
  | .const _ _       => 0
  | .app fn arg      => Nat.max fn.looseBVarRange arg.looseBVarRange
  | .lam _ d b _     => Nat.max d.looseBVarRange (b.looseBVarRange - 1)
  | .forallE _ d b _ => Nat.max d.looseBVarRange (b.looseBVarRange - 1)
  | .letE _ ty v b   => Nat.max (Nat.max ty.looseBVarRange v.looseBVarRange) (b.looseBVarRange - 1)
  | .litNat _ _ _    => 0
  | .litStr _        => 0
  | .proj _ _ inner  => inner.looseBVarRange
  | .mdata inner     => inner.looseBVarRange

/-- Boolean predicate: does `e` contain any free variable (`fvar`)? -/
def VExpr.containsFVar : VExpr → Bool
  | .bvar _          => false
  | .fvar _          => true
  | .sort _          => false
  | .const _ _       => false
  | .app fn arg      => fn.containsFVar || arg.containsFVar
  | .lam _ d b _     => d.containsFVar || b.containsFVar
  | .forallE _ d b _ => d.containsFVar || b.containsFVar
  | .letE _ ty v b   => ty.containsFVar || v.containsFVar || b.containsFVar
  | .litNat _ _ _    => false
  | .litStr _        => false
  | .proj _ _ inner  => inner.containsFVar
  | .mdata inner     => inner.containsFVar

/-- Boolean predicate: does free variable `fvar fid` occur anywhere in `e`? -/
def VExpr.occursFVar (fid : VName) : VExpr → Bool
  | .bvar _          => false
  | .fvar id         => id == fid
  | .sort _          => false
  | .const _ _       => false
  | .app fn arg      => fn.occursFVar fid || arg.occursFVar fid
  | .lam _ d b _     => d.occursFVar fid || b.occursFVar fid
  | .forallE _ d b _ => d.occursFVar fid || b.occursFVar fid
  | .letE _ ty v b   => ty.occursFVar fid || v.occursFVar fid || b.occursFVar fid
  | .litNat _ _ _    => false
  | .litStr _        => false
  | .proj _ _ inner  => inner.occursFVar fid
  | .mdata inner     => inner.occursFVar fid

theorem VExpr.occursFVar_of_containsFVar_false (fid : VName) :
    ∀ e : VExpr, e.containsFVar = false → e.occursFVar fid = false
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .litNat _ _ _, _ | .litStr _, _ => rfl
  | .fvar _, h => by simp [containsFVar] at h
  | .app fn arg, h => by
    simp only [containsFVar, Bool.or_eq_false_iff] at h
    simp [occursFVar, occursFVar_of_containsFVar_false fid fn h.1,
      occursFVar_of_containsFVar_false fid arg h.2]
  | .lam _ d b _, h => by
    simp only [containsFVar, Bool.or_eq_false_iff] at h
    simp [occursFVar, occursFVar_of_containsFVar_false fid d h.1,
      occursFVar_of_containsFVar_false fid b h.2]
  | .forallE _ d b _, h => by
    simp only [containsFVar, Bool.or_eq_false_iff] at h
    simp [occursFVar, occursFVar_of_containsFVar_false fid d h.1,
      occursFVar_of_containsFVar_false fid b h.2]
  | .letE _ ty v b, h => by
    simp only [containsFVar, Bool.or_eq_false_iff] at h
    simp [occursFVar, occursFVar_of_containsFVar_false fid ty h.1.1,
      occursFVar_of_containsFVar_false fid v h.1.2,
      occursFVar_of_containsFVar_false fid b h.2]
  | .proj _ _ inner, h => occursFVar_of_containsFVar_false fid inner h
  | .mdata inner, h => occursFVar_of_containsFVar_false fid inner h

/-- A `VExpr` is closed iff it has no loose BVars and no FVars. -/
def VExpr.isClosed (e : VExpr) : Prop :=
  e.looseBVarRange = 0 ∧ e.containsFVar = false

/-- Whether `e` contains any universe parameter (`VLevel.param`). -/
def VExpr.hasLevelParam : VExpr → Bool
  | .bvar _          => false
  | .fvar _          => false
  | .sort u          => u.hasParam
  | .const _ ls      => ls.any VLevel.hasParam
  | .app fn arg      => fn.hasLevelParam || arg.hasLevelParam
  | .lam _ d b _     => d.hasLevelParam || b.hasLevelParam
  | .forallE _ d b _ => d.hasLevelParam || b.hasLevelParam
  | .letE _ ty v b   => ty.hasLevelParam || v.hasLevelParam || b.hasLevelParam
  | .litNat _ _ _    => false
  | .litStr _        => false
  | .proj _ _ inner  => inner.hasLevelParam
  | .mdata inner     => inner.hasLevelParam

/-- All universe parameters occurring in `e` are declared in `params`. -/
def VExpr.lparamsOk (params : List VName) : VExpr → Prop
  | .bvar _          => True
  | .fvar _          => True
  | .sort u          => u.paramsOk params
  | .const _ ls      => ∀ u ∈ ls, u.paramsOk params
  | .app fn arg      => fn.lparamsOk params ∧ arg.lparamsOk params
  | .lam _ d b _     => d.lparamsOk params ∧ b.lparamsOk params
  | .forallE _ d b _ => d.lparamsOk params ∧ b.lparamsOk params
  | .letE _ ty v b   => ty.lparamsOk params ∧ v.lparamsOk params ∧ b.lparamsOk params
  | .litNat _ _ _    => True
  | .litStr _        => True
  | .proj _ _ inner  => inner.lparamsOk params
  | .mdata inner     => inner.lparamsOk params

theorem VExpr.lparamsOk_of_no_lp (params : List VName) :
    ∀ e : VExpr, e.hasLevelParam = false → e.lparamsOk params
  | .bvar _, _ | .fvar _, _ | .litNat _ _ _, _ | .litStr _, _ => trivial
  | .sort u, h => VLevel.paramsOk_of_no_param params u h
  | .const _ ls, h => by
    intro u hu
    simp only [VExpr.hasLevelParam, List.any_eq_false] at h
    exact VLevel.paramsOk_of_no_param params u (by
      have hne := h u hu
      cases hp : u.hasParam <;> simp_all)
  | .app fn arg, h => by
    simp only [VExpr.hasLevelParam, Bool.or_eq_false_iff] at h
    exact ⟨VExpr.lparamsOk_of_no_lp params fn h.1, VExpr.lparamsOk_of_no_lp params arg h.2⟩
  | .lam _ d b _, h => by
    simp only [VExpr.hasLevelParam, Bool.or_eq_false_iff] at h
    exact ⟨VExpr.lparamsOk_of_no_lp params d h.1, VExpr.lparamsOk_of_no_lp params b h.2⟩
  | .forallE _ d b _, h => by
    simp only [VExpr.hasLevelParam, Bool.or_eq_false_iff] at h
    exact ⟨VExpr.lparamsOk_of_no_lp params d h.1, VExpr.lparamsOk_of_no_lp params b h.2⟩
  | .letE _ ty v b, h => by
    simp only [VExpr.hasLevelParam, Bool.or_eq_false_iff] at h
    exact ⟨VExpr.lparamsOk_of_no_lp params ty h.1.1,
           VExpr.lparamsOk_of_no_lp params v h.1.2,
           VExpr.lparamsOk_of_no_lp params b h.2⟩
  | .proj _ _ inner, h => VExpr.lparamsOk_of_no_lp params inner h
  | .mdata inner, h => VExpr.lparamsOk_of_no_lp params inner h

/-- Pure mathematical lifting of loose de Bruijn indices `≥ start` by `delta`. -/
def VExpr.liftBVars (start delta : Nat) : VExpr → VExpr
  | .bvar idx        => if idx < start then .bvar idx else .bvar (idx + delta)
  | .fvar id         => .fvar id
  | .sort lvl        => .sort lvl
  | .const n ls      => .const n ls
  | .app fn arg      => .app (fn.liftBVars start delta) (arg.liftBVars start delta)
  | .lam n d b bi    => .lam n (d.liftBVars start delta) (b.liftBVars (start + 1) delta) bi
  | .forallE n d b bi => .forallE n (d.liftBVars start delta) (b.liftBVars (start + 1) delta) bi
  | .letE n ty v b   => .letE n (ty.liftBVars start delta) (v.liftBVars start delta) (b.liftBVars (start + 1) delta)
  | .litNat a b c    => .litNat a b c
  | .litStr s        => .litStr s
  | .proj s i inner  => .proj s i (inner.liftBVars start delta)
  | .mdata inner     => .mdata (inner.liftBVars start delta)

/-- Pure mathematical single-variable substitution at `depth`. -/
def VExpr.instantiate1At (val : VExpr) (depth : Nat) : VExpr → VExpr
  | .bvar idx        =>
    if idx < depth then .bvar idx
    else if idx = depth then val.liftBVars 0 depth
    else .bvar (idx - 1)
  | .fvar id         => .fvar id
  | .sort lvl        => .sort lvl
  | .const n ls      => .const n ls
  | .app fn arg      => .app (VExpr.instantiate1At val depth fn) (VExpr.instantiate1At val depth arg)
  | .lam n d b bi    => .lam n (VExpr.instantiate1At val depth d) (VExpr.instantiate1At val (depth + 1) b) bi
  | .forallE n d b bi => .forallE n (VExpr.instantiate1At val depth d) (VExpr.instantiate1At val (depth + 1) b) bi
  | .letE n ty v b   => .letE n (VExpr.instantiate1At val depth ty) (VExpr.instantiate1At val depth v) (VExpr.instantiate1At val (depth + 1) b)
  | .litNat a b c    => .litNat a b c
  | .litStr s        => .litStr s
  | .proj s i inner  => .proj s i (VExpr.instantiate1At val depth inner)
  | .mdata inner     => .mdata (VExpr.instantiate1At val depth inner)

/-- Top-level single-variable substitution (`depth = 0`): `e.instantiate1 val = e[0 := val]`. -/
def VExpr.instantiate1 (e : VExpr) (val : VExpr) : VExpr :=
  VExpr.instantiate1At val 0 e

/-- Pure mathematical reverse-list batch substitution for closed `args` at `depth`. -/
def VExpr.instantiateRevClosed (args : List VExpr) (depth : Nat) : VExpr → VExpr
  | .bvar idx        =>
    if idx < depth then .bvar idx
    else
      let k := idx - depth
      if h : k < args.length then args[args.length - 1 - k]'(by omega)
      else .bvar (idx - args.length)
  | .fvar id         => .fvar id
  | .sort lvl        => .sort lvl
  | .const n ls      => .const n ls
  | .app fn arg      => .app (VExpr.instantiateRevClosed args depth fn) (VExpr.instantiateRevClosed args depth arg)
  | .lam n d b bi    => .lam n (VExpr.instantiateRevClosed args depth d) (VExpr.instantiateRevClosed args (depth + 1) b) bi
  | .forallE n d b bi => .forallE n (VExpr.instantiateRevClosed args depth d) (VExpr.instantiateRevClosed args (depth + 1) b) bi
  | .letE n ty v b   => .letE n (VExpr.instantiateRevClosed args depth ty) (VExpr.instantiateRevClosed args depth v) (VExpr.instantiateRevClosed args (depth + 1) b)
  | .litNat a b c    => .litNat a b c
  | .litStr s        => .litStr s
  | .proj s i inner  => .proj s i (VExpr.instantiateRevClosed args depth inner)
  | .mdata inner     => .mdata (VExpr.instantiateRevClosed args depth inner)

/-- Pure mathematical single-FVar abstraction at `depth`. -/
def VExpr.abstract1At (fvarId : VName) (depth : Nat) : VExpr → VExpr
  | .bvar idx        => .bvar idx
  | .fvar id         => if id = fvarId then .bvar depth else .fvar id
  | .sort lvl        => .sort lvl
  | .const n ls      => .const n ls
  | .app fn arg      => .app (fn.abstract1At fvarId depth) (arg.abstract1At fvarId depth)
  | .lam n d b bi    => .lam n (d.abstract1At fvarId depth) (b.abstract1At fvarId (depth + 1)) bi
  | .forallE n d b bi => .forallE n (d.abstract1At fvarId depth) (b.abstract1At fvarId (depth + 1)) bi
  | .letE n ty v b   => .letE n (ty.abstract1At fvarId depth) (v.abstract1At fvarId depth) (b.abstract1At fvarId (depth + 1))
  | .litNat a b c    => .litNat a b c
  | .litStr s        => .litStr s
  | .proj s i inner  => .proj s i (inner.abstract1At fvarId depth)
  | .mdata inner     => .mdata (inner.abstract1At fvarId depth)

/-- Top-level single-FVar abstraction (`depth = 0`): `e.abstract1 fvarId` replaces `fvar fvarId` with `bvar 0`. -/
def VExpr.abstract1 (e : VExpr) (fvarId : VName) : VExpr :=
  e.abstract1At fvarId 0

/-- Pure mathematical universe level substitution over an expression. -/
def VExpr.substLevels (params : List VName) (args : List VLevel) : VExpr → VExpr
  | .bvar idx        => .bvar idx
  | .fvar id         => .fvar id
  | .sort u          => .sort (u.subst params args)
  | .const n ls      => .const n (ls.map (VLevel.subst params args))
  | .app fn arg      => .app (fn.substLevels params args) (arg.substLevels params args)
  | .lam n d b bi    => .lam n (d.substLevels params args) (b.substLevels params args) bi
  | .forallE n d b bi => .forallE n (d.substLevels params args) (b.substLevels params args) bi
  | .letE n ty v b   => .letE n (ty.substLevels params args) (v.substLevels params args) (b.substLevels params args)
  | .litNat a b c    => .litNat a b c
  | .litStr s        => .litStr s
  | .proj s i inner  => .proj s i (inner.substLevels params args)
  | .mdata inner     => .mdata (inner.substLevels params args)

/-- Mathematical invariance: `lbr(e) ≤ start → liftBVars start delta e = e`. -/
theorem VExpr.liftBVars_of_lbr_le (delta : Nat) :
    ∀ (e : VExpr) (start : Nat), e.looseBVarRange ≤ start → e.liftBVars start delta = e
  | .bvar idx, start, h => by
    simp only [looseBVarRange] at h
    have hlt : idx < start := by omega
    simp [liftBVars, hlt]
  | .fvar _, _, _ | .sort _, _, _ | .const _ _, _, _ | .litNat _ _ _, _, _ | .litStr _, _, _ => rfl
  | .app fn arg, start, h => by
    simp only [looseBVarRange, Nat.max_le] at h
    simp [liftBVars, liftBVars_of_lbr_le delta fn start h.1, liftBVars_of_lbr_le delta arg start h.2]
  | .lam n d b bi, start, h => by
    simp only [looseBVarRange, Nat.max_le] at h
    simp [liftBVars, liftBVars_of_lbr_le delta d start h.1, liftBVars_of_lbr_le delta b (start + 1) (by omega)]
  | .forallE n d b bi, start, h => by
    simp only [looseBVarRange, Nat.max_le] at h
    simp [liftBVars, liftBVars_of_lbr_le delta d start h.1, liftBVars_of_lbr_le delta b (start + 1) (by omega)]
  | .letE n ty v b, start, h => by
    simp only [looseBVarRange, Nat.max_le] at h
    simp [liftBVars, liftBVars_of_lbr_le delta ty start h.1.1, liftBVars_of_lbr_le delta v start h.1.2,
      liftBVars_of_lbr_le delta b (start + 1) (by omega)]
  | .proj s i inner, start, h => by
    simp only [looseBVarRange] at h
    simp [liftBVars, liftBVars_of_lbr_le delta inner start h]
  | .mdata inner, start, h => by
    simp only [looseBVarRange] at h
    simp [liftBVars, liftBVars_of_lbr_le delta inner start h]

/-- Mathematical invariance: `lbr(e) ≤ depth → instantiate1At val depth e = e`. -/
theorem VExpr.instantiate1At_of_lbr_le (val : VExpr) :
    ∀ (e : VExpr) (depth : Nat), e.looseBVarRange ≤ depth → VExpr.instantiate1At val depth e = e
  | .bvar idx, depth, h => by
    simp only [looseBVarRange] at h
    have hlt : idx < depth := by omega
    simp [instantiate1At, hlt]
  | .fvar _, _, _ | .sort _, _, _ | .const _ _, _, _ | .litNat _ _ _, _, _ | .litStr _, _, _ => rfl
  | .app fn arg, depth, h => by
    simp only [looseBVarRange, Nat.max_le] at h
    simp [instantiate1At, instantiate1At_of_lbr_le val fn depth h.1, instantiate1At_of_lbr_le val arg depth h.2]
  | .lam n d b bi, depth, h => by
    simp only [looseBVarRange, Nat.max_le] at h
    simp [instantiate1At, instantiate1At_of_lbr_le val d depth h.1, instantiate1At_of_lbr_le val b (depth + 1) (by omega)]
  | .forallE n d b bi, depth, h => by
    simp only [looseBVarRange, Nat.max_le] at h
    simp [instantiate1At, instantiate1At_of_lbr_le val d depth h.1, instantiate1At_of_lbr_le val b (depth + 1) (by omega)]
  | .letE n ty v b, depth, h => by
    simp only [looseBVarRange, Nat.max_le] at h
    simp [instantiate1At, instantiate1At_of_lbr_le val ty depth h.1.1, instantiate1At_of_lbr_le val v depth h.1.2,
      instantiate1At_of_lbr_le val b (depth + 1) (by omega)]
  | .proj s i inner, depth, h => by
    simp only [looseBVarRange] at h
    simp [instantiate1At, instantiate1At_of_lbr_le val inner depth h]
  | .mdata inner, depth, h => by
    simp only [looseBVarRange] at h
    simp [instantiate1At, instantiate1At_of_lbr_le val inner depth h]

/-- Mathematical invariance: `lbr(e) ≤ depth → instantiateRevClosed args depth e = e`. -/
theorem VExpr.instantiateRevClosed_of_lbr_le (args : List VExpr) :
    ∀ (e : VExpr) (depth : Nat), e.looseBVarRange ≤ depth → VExpr.instantiateRevClosed args depth e = e
  | .bvar idx, depth, h => by
    simp only [looseBVarRange] at h
    have hlt : idx < depth := by omega
    simp [instantiateRevClosed, hlt]
  | .fvar _, _, _ | .sort _, _, _ | .const _ _, _, _ | .litNat _ _ _, _, _ | .litStr _, _, _ => rfl
  | .app fn arg, depth, h => by
    simp only [looseBVarRange, Nat.max_le] at h
    simp [instantiateRevClosed, instantiateRevClosed_of_lbr_le args fn depth h.1,
      instantiateRevClosed_of_lbr_le args arg depth h.2]
  | .lam n d b bi, depth, h => by
    simp only [looseBVarRange, Nat.max_le] at h
    simp [instantiateRevClosed, instantiateRevClosed_of_lbr_le args d depth h.1,
      instantiateRevClosed_of_lbr_le args b (depth + 1) (by omega)]
  | .forallE n d b bi, depth, h => by
    simp only [looseBVarRange, Nat.max_le] at h
    simp [instantiateRevClosed, instantiateRevClosed_of_lbr_le args d depth h.1,
      instantiateRevClosed_of_lbr_le args b (depth + 1) (by omega)]
  | .letE n ty v b, depth, h => by
    simp only [looseBVarRange, Nat.max_le] at h
    simp [instantiateRevClosed, instantiateRevClosed_of_lbr_le args ty depth h.1.1,
      instantiateRevClosed_of_lbr_le args v depth h.1.2,
      instantiateRevClosed_of_lbr_le args b (depth + 1) (by omega)]
  | .proj s i inner, depth, h => by
    simp only [looseBVarRange] at h
    simp [instantiateRevClosed, instantiateRevClosed_of_lbr_le args inner depth h]
  | .mdata inner, depth, h => by
    simp only [looseBVarRange] at h
    simp [instantiateRevClosed, instantiateRevClosed_of_lbr_le args inner depth h]

/-- Mathematical invariance: `¬containsFVar e → abstract1At fvarId depth e = e`. -/
theorem VExpr.abstract1At_of_no_fvar (fvarId : VName) :
    ∀ (e : VExpr) (depth : Nat), e.containsFVar = false → e.abstract1At fvarId depth = e
  | .bvar _, _, _ | .sort _, _, _ | .const _ _, _, _ | .litNat _ _ _, _, _ | .litStr _, _, _ => rfl
  | .fvar _, _, h => by simp [containsFVar] at h
  | .app fn arg, depth, h => by
    simp only [containsFVar, Bool.or_eq_false_iff] at h
    simp [abstract1At, abstract1At_of_no_fvar fvarId fn depth h.1, abstract1At_of_no_fvar fvarId arg depth h.2]
  | .lam n d b bi, depth, h => by
    simp only [containsFVar, Bool.or_eq_false_iff] at h
    simp [abstract1At, abstract1At_of_no_fvar fvarId d depth h.1, abstract1At_of_no_fvar fvarId b (depth + 1) h.2]
  | .forallE n d b bi, depth, h => by
    simp only [containsFVar, Bool.or_eq_false_iff] at h
    simp [abstract1At, abstract1At_of_no_fvar fvarId d depth h.1, abstract1At_of_no_fvar fvarId b (depth + 1) h.2]
  | .letE n ty v b, depth, h => by
    simp only [containsFVar, Bool.or_eq_false_iff] at h
    simp [abstract1At, abstract1At_of_no_fvar fvarId ty depth h.1.1,
      abstract1At_of_no_fvar fvarId v depth h.1.2, abstract1At_of_no_fvar fvarId b (depth + 1) h.2]
  | .proj s i inner, depth, h => by
    simp only [containsFVar] at h
    simp [abstract1At, abstract1At_of_no_fvar fvarId inner depth h]
  | .mdata inner, depth, h => by
    simp only [containsFVar] at h
    simp [abstract1At, abstract1At_of_no_fvar fvarId inner depth h]

private theorem map_subst_of_any_false (params : List VName) (args : List VLevel) :
    ∀ ls : List VLevel, ls.any VLevel.hasParam = false →
      ls.map (VLevel.subst params args) = ls
  | [], _ => rfl
  | u :: us, h => by
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    simp [List.map, VLevel.subst_of_no_param params args u h.1,
      map_subst_of_any_false params args us h.2]

/-- Mathematical invariance: `hasLevelParam e = false → substLevels params args e = e`. -/
theorem VExpr.substLevels_of_no_lp (params : List VName) (args : List VLevel) :
    ∀ e : VExpr, e.hasLevelParam = false → e.substLevels params args = e
  | .bvar _, _ | .fvar _, _ | .litNat _ _ _, _ | .litStr _, _ => rfl
  | .sort u, h => by simp [substLevels, VLevel.subst_of_no_param params args u h]
  | .const n ls, h => by simp [substLevels, map_subst_of_any_false params args ls h]
  | .app fn arg, h => by
    simp only [hasLevelParam, Bool.or_eq_false_iff] at h
    simp [substLevels, substLevels_of_no_lp params args fn h.1, substLevels_of_no_lp params args arg h.2]
  | .lam n d b bi, h => by
    simp only [hasLevelParam, Bool.or_eq_false_iff] at h
    simp [substLevels, substLevels_of_no_lp params args d h.1, substLevels_of_no_lp params args b h.2]
  | .forallE n d b bi, h => by
    simp only [hasLevelParam, Bool.or_eq_false_iff] at h
    simp [substLevels, substLevels_of_no_lp params args d h.1, substLevels_of_no_lp params args b h.2]
  | .letE n ty v b, h => by
    simp only [hasLevelParam, Bool.or_eq_false_iff] at h
    simp [substLevels, substLevels_of_no_lp params args ty h.1.1,
      substLevels_of_no_lp params args v h.1.2, substLevels_of_no_lp params args b h.2]
  | .proj s i inner, h => by
    simp [substLevels, substLevels_of_no_lp params args inner h]
  | .mdata inner, h => by
    simp [substLevels, substLevels_of_no_lp params args inner h]

private theorem map_subst_nil : ∀ ls : List VLevel, ls.map (VLevel.subst [] []) = ls
  | [] => rfl
  | u :: us => by simp [List.map, VLevel.subst_nil u, map_subst_nil us]

theorem VExpr.substLevels_nil : ∀ e : VExpr, e.substLevels [] [] = e
  | .bvar _ | .fvar _ | .litNat _ _ _ | .litStr _ => rfl
  | .sort u => by simp [substLevels, VLevel.subst_nil u]
  | .const n ls => by simp [substLevels, map_subst_nil ls]
  | .app fn arg => by simp [substLevels, substLevels_nil fn, substLevels_nil arg]
  | .lam n d b bi => by simp [substLevels, substLevels_nil d, substLevels_nil b]
  | .forallE n d b bi => by simp [substLevels, substLevels_nil d, substLevels_nil b]
  | .letE n ty v b => by simp [substLevels, substLevels_nil ty, substLevels_nil v, substLevels_nil b]
  | .proj s i inner => by simp [substLevels, substLevels_nil inner]
  | .mdata inner => by simp [substLevels, substLevels_nil inner]

-- =============================================================================
-- 3. Declarations (`VDecl`), Environments (`VEnv`), and Local Contexts (`VLctx`)
-- =============================================================================

/-- Mathematical Lean 4 kernel declaration (all 8 declaration kinds). -/
inductive VDecl where
  | axiom    (name : VName) (lparams : List VName) (type : VExpr)
  | defn     (name : VName) (lparams : List VName) (type val : VExpr) (hints : UInt32)
  | thm      (name : VName) (lparams : List VName) (type val : VExpr)
  | opaque   (name : VName) (lparams : List VName) (type val : VExpr)
  | quot     (name : VName) (lparams : List VName) (type : VExpr)
  | induct   (name : VName) (lparams : List VName) (type : VExpr)
             (numParams numIndices : Nat)
  | ctor     (name : VName) (lparams : List VName) (type : VExpr)
             (inductName : VName) (cidx numParams numFields : Nat)
  | recursor (name : VName) (lparams : List VName) (type : VExpr)
             (numParams numIndices numMotives numMinors : Nat)
  deriving Repr, DecidableEq

def VDecl.name : VDecl → VName
  | .axiom n _ _             => n
  | .defn n _ _ _ _          => n
  | .thm n _ _ _             => n
  | .opaque n _ _ _          => n
  | .quot n _ _              => n
  | .induct n _ _ _ _        => n
  | .ctor n _ _ _ _ _ _      => n
  | .recursor n _ _ _ _ _ _  => n

def VDecl.lparams : VDecl → List VName
  | .axiom _ lp _            => lp
  | .defn _ lp _ _ _         => lp
  | .thm _ lp _ _            => lp
  | .opaque _ lp _ _         => lp
  | .quot _ lp _             => lp
  | .induct _ lp _ _ _       => lp
  | .ctor _ lp _ _ _ _ _     => lp
  | .recursor _ lp _ _ _ _ _ => lp

def VDecl.type : VDecl → VExpr
  | .axiom _ _ t             => t
  | .defn _ _ t _ _          => t
  | .thm _ _ t _             => t
  | .opaque _ _ t _          => t
  | .quot _ _ t              => t
  | .induct _ _ t _ _        => t
  | .ctor _ _ t _ _ _ _      => t
  | .recursor _ _ t _ _ _ _  => t

def VDecl.val? : VDecl → Option VExpr
  | .defn _ _ _ v _ => some v
  | .thm _ _ _ v    => some v
  | .opaque _ _ _ v => some v
  | _               => none

/-- Mathematical environment: list of accepted declarations (head = most recent). -/
abbrev VEnv := List VDecl

/-- Lookup a declaration by name in `VEnv`. -/
def VEnv.find? (env : VEnv) (name : VName) : Option VDecl :=
  List.find? (fun d => d.name == name) env

/-- Local context entry binding a free variable `fvarId` to its type and optional let-value. -/
structure LocalDecl where
  fvarId : VName
  type   : VExpr
  val?   : Option VExpr := none
  deriving Repr, DecidableEq

/-- Mathematical local context. -/
abbrev VLctx := List LocalDecl

/-- Lookup a free variable in `VLctx`. -/
def VLctx.find? (lctx : VLctx) (id : VName) : Option LocalDecl :=
  List.find? (fun d => d.fvarId == id) lctx

-- =============================================================================
-- 4. Independent Definitional Equality (`IsDefEq`) & Typing (`HasType`)
-- =============================================================================

/-- Pointwise universe equivalence on level lists. -/
def VLevel.listEquiv : List VLevel → List VLevel → Prop
  | [], [] => True
  | u :: us, v :: vs => u.isEquiv v ∧ VLevel.listEquiv us vs
  | _, _ => False

/-- Left-associated application `f a₁ ... aₙ`. -/
def VExpr.mkAppList (f : VExpr) : List VExpr → VExpr
  | [] => f
  | a :: as => VExpr.mkAppList (.app f a) as

/-- Peel `∀` binders and instantiate each with the corresponding argument. -/
def VExpr.instForallArgs : VExpr → List VExpr → Option VExpr
  | ty, [] => some ty
  | .forallE _ _ body _, a :: as => VExpr.instForallArgs (body.instantiate1 a) as
  | _, _ :: _ => none

/-- Peel `k` prior structure fields starting at index `i`, substituting `.proj sname j inner`. -/
def VExpr.instProjFields (sname : VName) (inner : VExpr) : VExpr → Nat → Nat → Option VExpr
  | ty, _, 0 => some ty
  | .forallE _ _ body _, i, k + 1 =>
      VExpr.instProjFields sname inner (body.instantiate1 (.proj sname (UInt32.ofNat i) inner)) (i + 1) k
  | _, _, _ + 1 => none

/-- Compute the field type of `.proj sname idx inner` from constructor type `ctorTy` and `params`. -/
def VExpr.projFieldType (sname : VName) (inner ctorTy : VExpr) (params : List VExpr) (idx : Nat) :
    Option VExpr := do
  let ty1 ← VExpr.instForallArgs ctorTy params
  let ty2 ← VExpr.instProjFields sname inner ty1 0 idx
  match ty2 with
  | .forallE _ fieldTy _ _ => some fieldTy
  | _ => none

/-- Boolean predicate: does constant `c` occur syntactically anywhere in `e`? -/
def VExpr.occursConst (c : VName) : VExpr → Bool
  | .bvar _          => false
  | .fvar _          => false
  | .sort _          => false
  | .const n _       => n == c
  | .app fn arg      => fn.occursConst c || arg.occursConst c
  | .lam _ d b _     => d.occursConst c || b.occursConst c
  | .forallE _ d b _ => d.occursConst c || b.occursConst c
  | .letE _ ty v b   => ty.occursConst c || v.occursConst c || b.occursConst c
  | .litNat _ _ _    => false
  | .litStr _        => false
  | .proj _ _ inner  => inner.occursConst c
  | .mdata inner     => inner.occursConst c

/-- Whether any constant in `names` occurs syntactically in `e`. -/
def VExpr.occursAnyConst (names : List VName) (e : VExpr) : Bool :=
  names.any (fun c => e.occursConst c)

/-- Lean4Lean-style strict positivity predicate for inductive constructor argument types:
    a type `e` is strictly positive in `indNames` if either no `c ∈ indNames` occurs in `e`,
    or `e` is a function type whose domain has no `indNames` occurrences and whose codomain is
    strictly positive, or `e` is an application `c args` (`c ∈ indNames`) with no `indNames`
    occurrences inside `args`. -/
inductive StrictlyPositive (indNames : List VName) : VExpr → Prop where
  | nonRec {e : VExpr} :
      e.occursAnyConst indNames = false →
      StrictlyPositive indNames e
  | arrow {n : VName} {dom body : VExpr} {bi : UInt32} :
      dom.occursAnyConst indNames = false →
      StrictlyPositive indNames body →
      StrictlyPositive indNames (.forallE n dom body bi)
  | recApp {c : VName} {ls : List VLevel} {args : List VExpr} :
      c ∈ indNames →
      (∀ a ∈ args, a.occursAnyConst indNames = false) →
      StrictlyPositive indNames (VExpr.mkAppList (.const c ls) args)

/-- Specification of a single minor-premise argument during iota (recursor) reduction:
    either a direct constructor field `fields[idx]` or a recursive inductive-hypothesis call
    `rec params motives minors idxArgs (fields[idx])`. -/
inductive RecArgSpec where
  | field (idx : Nat)
  | ih    (idx : Nat) (idxArgs : List VExpr)
  deriving Repr, DecidableEq

/-- Evaluate a `RecArgSpec` list to concrete minor-premise arguments for iota reduction. -/
def evalRecArgSpecs (recApp : VExpr) (fields : List VExpr) : List RecArgSpec → Option (List VExpr)
  | [] => some []
  | .field idx :: rest => do
      let f ← fields[idx]?
      let rs ← evalRecArgSpecs recApp fields rest
      some (f :: rs)
  | .ih idx idxArgs :: rest => do
      let f ← fields[idx]?
      let rs ← evalRecArgSpecs recApp fields rest
      some (VExpr.mkAppList recApp (idxArgs ++ [f]) :: rs)

mutual
  /-- Independent mathematical definitional equality judgment `env ; lctx ⊢ e1 ≡ e2`. -/
  inductive IsDefEq (env : VEnv) : VLctx → VExpr → VExpr → Prop where
    | refl {lctx : VLctx} (e : VExpr) :
        IsDefEq env lctx e e
    | symm {lctx : VLctx} {e1 e2 : VExpr} :
        IsDefEq env lctx e1 e2 → IsDefEq env lctx e2 e1
    | trans {lctx : VLctx} {e1 e2 e3 : VExpr} :
        IsDefEq env lctx e1 e2 → IsDefEq env lctx e2 e3 → IsDefEq env lctx e1 e3
    | sort {lctx : VLctx} {u v : VLevel} :
        u.isEquiv v → IsDefEq env lctx (.sort u) (.sort v)
    | const {lctx : VLctx} {c : VName} {ls1 ls2 : List VLevel} :
        VLevel.listEquiv ls1 ls2 →
        IsDefEq env lctx (.const c ls1) (.const c ls2)
    | beta {lctx : VLctx} (n : VName) (dom body arg : VExpr) (bi : UInt32) :
        IsDefEq env lctx (.app (.lam n dom body bi) arg) (body.instantiate1 arg)
    | zeta {lctx : VLctx} (n : VName) (ty val body : VExpr) :
        IsDefEq env lctx (.letE n ty val body) (body.instantiate1 val)
    | delta {lctx : VLctx} {c : VName} {lp : List VName} {ty val : VExpr} {hints : UInt32} {ls : List VLevel} :
        VEnv.find? env c = some (.defn c lp ty val hints) →
        ls.length = lp.length →
        IsDefEq env lctx (.const c ls) (val.substLevels lp ls)
    | fvarDelta {lctx : VLctx} {id : VName} {d : LocalDecl} {val : VExpr} :
        VLctx.find? lctx id = some d →
        d.val? = some val →
        IsDefEq env lctx (.fvar id) val
    | mdata {lctx : VLctx} (e : VExpr) :
        IsDefEq env lctx (.mdata e) e
    | app {lctx : VLctx} {f1 f2 a1 a2 : VExpr} :
        IsDefEq env lctx f1 f2 →
        IsDefEq env lctx a1 a2 →
        IsDefEq env lctx (.app f1 a1) (.app f2 a2)
    | lam {lctx : VLctx} {n1 n2 : VName} {d1 d2 b1 b2 : VExpr} {bi1 bi2 : UInt32} {fid : VName} :
        IsDefEq env lctx d1 d2 →
        VLctx.find? lctx fid = none →
        b1.occursFVar fid = false →
        b2.occursFVar fid = false →
        IsDefEq env ({ fvarId := fid, type := d1, val? := none } :: lctx)
          (b1.instantiate1 (.fvar fid)) (b2.instantiate1 (.fvar fid)) →
        IsDefEq env lctx (.lam n1 d1 b1 bi1) (.lam n2 d2 b2 bi2)
    | forallE {lctx : VLctx} {n1 n2 : VName} {d1 d2 b1 b2 : VExpr} {bi1 bi2 : UInt32} {fid : VName} :
        IsDefEq env lctx d1 d2 →
        VLctx.find? lctx fid = none →
        b1.occursFVar fid = false →
        b2.occursFVar fid = false →
        IsDefEq env ({ fvarId := fid, type := d1, val? := none } :: lctx)
          (b1.instantiate1 (.fvar fid)) (b2.instantiate1 (.fvar fid)) →
        IsDefEq env lctx (.forallE n1 d1 b1 bi1) (.forallE n2 d2 b2 bi2)
    | proofIrrel {lctx : VLctx} {p h1 h2 : VExpr} :
        HasType env lctx p (.sort .zero) →
        HasType env lctx h1 p →
        HasType env lctx h2 p →
        IsDefEq env lctx h1 h2
    | eta {lctx : VLctx} {n : VName} {dom bodyTy f : VExpr} {bi : UInt32} :
        HasType env lctx f (.forallE n dom bodyTy bi) →
        IsDefEq env lctx f (.lam n dom (.app (f.liftBVars 0 1) (.bvar 0)) bi)
    | proj {lctx : VLctx} {sname ctorName : VName} {idx : UInt32}
        {indLparams : List VName} {indTy ctorTy : VExpr}
        {numParams numFields : Nat} {ctorLs : List VLevel}
        {args : List VExpr} {val : VExpr} :
        VEnv.find? env sname = some (.induct sname indLparams indTy numParams 0) →
        VEnv.find? env ctorName = some (.ctor ctorName indLparams ctorTy sname 0 numParams numFields) →
        idx.toNat < numFields →
        args.length = numParams + numFields →
        args[numParams + idx.toNat]? = some val →
        IsDefEq env lctx (.proj sname idx (VExpr.mkAppList (.const ctorName ctorLs) args)) val
    | quot {lctx : VLctx} {nQuot nMk nLift : VName} {u v : VLevel}
        {α r β f h a : VExpr} {lpQ lpM lpL : List VName} {tQ tM tL : VExpr} :
        VEnv.find? env nQuot = some (.quot nQuot lpQ tQ) →
        VEnv.find? env nMk = some (.quot nMk lpM tM) →
        VEnv.find? env nLift = some (.quot nLift lpL tL) →
        IsDefEq env lctx
          (VExpr.mkAppList (.const nLift [u, v])
            [α, r, β, f, h, VExpr.mkAppList (.const nMk [u]) [α, r, a]])
          (.app f a)
    | iota {lctx : VLctx} {recName ctorName indName : VName}
        {recLp ctorLp : List VName} {recTy ctorTy : VExpr}
        {numParams numIndices numMotives numMinors cidx numFields : Nat}
        {recLs ctorLs : List VLevel}
        {params motives minors indices ctorParams fields : List VExpr}
        {minor : VExpr} {argSpecs : List RecArgSpec} {minorArgs : List VExpr} :
        VEnv.find? env recName =
          some (.recursor recName recLp recTy numParams numIndices numMotives numMinors) →
        VEnv.find? env ctorName =
          some (.ctor ctorName ctorLp ctorTy indName cidx numParams numFields) →
        recLs.length = recLp.length →
        params.length = numParams →
        motives.length = numMotives →
        minors.length = numMinors →
        indices.length = numIndices →
        ctorParams.length = numParams →
        fields.length = numFields →
        minors[cidx]? = some minor →
        evalRecArgSpecs
          (VExpr.mkAppList (.const recName recLs) (params ++ motives ++ minors))
          fields argSpecs = some minorArgs →
        IsDefEq env lctx
          (VExpr.mkAppList (.const recName recLs)
            (params ++ motives ++ minors ++ indices ++
              [VExpr.mkAppList (.const ctorName ctorLs) (ctorParams ++ fields)]))
          (VExpr.mkAppList minor minorArgs)
    | natLitZero {lctx : VLctx} {natZeroName : VName} {d : VDecl} :
        VEnv.find? env natZeroName = some d →
        d.lparams = [] →
        IsDefEq env lctx (.litNat 0 0 0) (.const natZeroName [])
    | natLitSucc {lctx : VLctx} {a : UInt32} {natSuccName : VName} {d : VDecl} :
        VEnv.find? env natSuccName = some d →
        d.lparams = [] →
        a.toNat + 1 < 2 ^ 32 →
        IsDefEq env lctx (.litNat (a + 1) 0 0) (.app (.const natSuccName []) (.litNat a 0 0))
    | strLit {lctx : VLctx} {strOff : UInt32} {strMkName : VName} {charList : VExpr} {d : VDecl} :
        VEnv.find? env strMkName = some d →
        d.lparams = [] →
        IsDefEq env lctx (.litStr strOff) (.app (.const strMkName []) charList)

  /-- Independent mathematical typing judgment `env ; lctx ⊢ e : ty`. -/
  inductive HasType (env : VEnv) : VLctx → VExpr → VExpr → Prop where
    | sort {lctx : VLctx} (u : VLevel) :
        HasType env lctx (.sort u) (.sort (.succ u))
    | fvar {lctx : VLctx} {id : VName} {d : LocalDecl} :
        VLctx.find? lctx id = some d →
        HasType env lctx (.fvar id) d.type
    | const {lctx : VLctx} {c : VName} {d : VDecl} {ls : List VLevel} :
        VEnv.find? env c = some d →
        ls.length = d.lparams.length →
        HasType env lctx (.const c ls) (d.type.substLevels d.lparams ls)
    | forallE {lctx : VLctx} {n : VName} {dom body : VExpr} {bi : UInt32} {u v : VLevel} {fid : VName} :
        HasType env lctx dom (.sort u) →
        VLctx.find? lctx fid = none →
        dom.occursFVar fid = false →
        body.occursFVar fid = false →
        HasType env ({ fvarId := fid, type := dom, val? := none } :: lctx)
          (body.instantiate1 (.fvar fid)) (.sort v) →
        HasType env lctx (.forallE n dom body bi) (.sort (.imax u v))
    | lam {lctx : VLctx} {n : VName} {dom body bodyTy : VExpr} {bi : UInt32} {u : VLevel} {fid : VName} :
        HasType env lctx dom (.sort u) →
        VLctx.find? lctx fid = none →
        dom.occursFVar fid = false →
        body.occursFVar fid = false →
        bodyTy.occursFVar fid = false →
        HasType env ({ fvarId := fid, type := dom, val? := none } :: lctx)
          (body.instantiate1 (.fvar fid)) (bodyTy.instantiate1 (.fvar fid)) →
        HasType env lctx (.lam n dom body bi) (.forallE n dom bodyTy bi)
    | app {lctx : VLctx} {fn arg : VExpr} {n : VName} {dom body : VExpr} {bi : UInt32} :
        HasType env lctx fn (.forallE n dom body bi) →
        HasType env lctx arg dom →
        HasType env lctx (.app fn arg) (body.instantiate1 arg)
    | letE {lctx : VLctx} {n : VName} {ty val body bodyTy : VExpr} {u : VLevel} {fid : VName} :
        HasType env lctx ty (.sort u) →
        HasType env lctx val ty →
        VLctx.find? lctx fid = none →
        ty.occursFVar fid = false →
        val.occursFVar fid = false →
        body.occursFVar fid = false →
        bodyTy.occursFVar fid = false →
        HasType env ({ fvarId := fid, type := ty, val? := some val } :: lctx)
          (body.instantiate1 (.fvar fid)) (bodyTy.instantiate1 (.fvar fid)) →
        HasType env lctx (.letE n ty val body) (bodyTy.instantiate1 val)
    | litNat {lctx : VLctx} {a b c : UInt32} {natName : VName} {d : VDecl} :
        VEnv.find? env natName = some d →
        d.lparams = [] →
        HasType env lctx (.litNat a b c) (.const natName [])
    | litStr {lctx : VLctx} {strOff : UInt32} {strName : VName} {d : VDecl} :
        VEnv.find? env strName = some d →
        d.lparams = [] →
        HasType env lctx (.litStr strOff) (.const strName [])
    | proj {lctx : VLctx} {sname ctorName : VName} {idx : UInt32} {inner fieldTy : VExpr}
        {indLparams : List VName} {indTy ctorTy : VExpr}
        {numParams numFields : Nat} {ls : List VLevel} {params : List VExpr} :
        VEnv.find? env sname = some (.induct sname indLparams indTy numParams 0) →
        VEnv.find? env ctorName = some (.ctor ctorName indLparams ctorTy sname 0 numParams numFields) →
        ls.length = indLparams.length →
        params.length = numParams →
        idx.toNat < numFields →
        HasType env lctx inner (VExpr.mkAppList (.const sname ls) params) →
        VExpr.projFieldType sname inner (ctorTy.substLevels indLparams ls) params idx.toNat = some fieldTy →
        HasType env lctx (.proj sname idx inner) fieldTy
    | mdata {lctx : VLctx} {e ty : VExpr} :
        HasType env lctx e ty →
        HasType env lctx (.mdata e) ty
    | conv {lctx : VLctx} {e ty1 ty2 : VExpr} {u : VLevel} :
        HasType env lctx e ty1 →
        IsDefEq env lctx ty1 ty2 →
        HasType env lctx ty2 (.sort u) →
        HasType env lctx e ty2
end

-- =============================================================================
-- 5. Declaration & Environment Validity (`ValidDecl`, `ValidEnv`)
-- =============================================================================

/-- Independent mathematical validity of a declaration `d` in environment `env`. -/
def ValidDecl (env : VEnv) : VDecl → Prop
  | .axiom name lparams type =>
      env.find? name = none ∧
      lparams.Nodup ∧
      type.isClosed ∧
      type.lparamsOk lparams ∧
      ∃ u : VLevel, HasType env [] type (.sort u)
  | .defn name lparams type val _ =>
      env.find? name = none ∧
      lparams.Nodup ∧
      type.isClosed ∧ val.isClosed ∧
      type.lparamsOk lparams ∧ val.lparamsOk lparams ∧
      (∃ u : VLevel, HasType env [] type (.sort u)) ∧
      HasType env [] val type
  | .thm name lparams type val =>
      env.find? name = none ∧
      lparams.Nodup ∧
      type.isClosed ∧ val.isClosed ∧
      type.lparamsOk lparams ∧ val.lparamsOk lparams ∧
      HasType env [] type (.sort .zero) ∧
      HasType env [] val type
  | .opaque name lparams type val =>
      env.find? name = none ∧
      lparams.Nodup ∧
      type.isClosed ∧ val.isClosed ∧
      type.lparamsOk lparams ∧ val.lparamsOk lparams ∧
      (∃ u : VLevel, HasType env [] type (.sort u)) ∧
      HasType env [] val type
  | .quot name lparams type =>
      env.find? name = none ∧
      lparams.Nodup ∧
      type.isClosed ∧
      type.lparamsOk lparams ∧
      ∃ u : VLevel, HasType env [] type (.sort u)
  | .induct name lparams type _ _ =>
      env.find? name = none ∧
      lparams.Nodup ∧
      type.isClosed ∧
      type.lparamsOk lparams ∧
      ∃ u : VLevel, HasType env [] type (.sort u)
  | .ctor name lparams type indName _ _ _ =>
      env.find? name = none ∧
      (env.find? indName).isSome ∧
      lparams.Nodup ∧
      type.isClosed ∧
      type.lparamsOk lparams ∧
      ∃ u : VLevel, HasType env [] type (.sort u)
  | .recursor name lparams type _ _ _ _ =>
      env.find? name = none ∧
      lparams.Nodup ∧
      type.isClosed ∧
      type.lparamsOk lparams ∧
      ∃ u : VLevel, HasType env [] type (.sort u)

/-- Independent mathematical validity of an entire environment `VEnv`. -/
inductive ValidEnv : VEnv → Prop where
  | nil : ValidEnv []
  | cons {env : VEnv} {d : VDecl} :
      ValidEnv env → ValidDecl env d → ValidEnv (d :: env)

-- =============================================================================
-- 6. Strengthened Lean4Lean Parity Predicates (`Quot`, `Proj`, `Induct`/`Ctor`/`Rec`)
-- =============================================================================

/-- Canonical binary relation type `α → α → Prop` under binder `α` (`bvar 0`). -/
def quotRelTy : VExpr :=
  .forallE 0 (.bvar 0) (.forallE 0 (.bvar 1) (.sort .zero) 0) 0

/-- Canonical type of `Quot.{u} : {α : Sort u} → (α → α → Prop) → Sort u`. -/
def quotType (nU : VName) : VExpr :=
  .forallE 0 (.sort (.param nU)) (.forallE 0 quotRelTy (.sort (.param nU)) 0) 1

/-- Canonical type of `Quot.mk.{u} : {α : Sort u} → (r : α → α → Prop) → α → Quot.{u} α r`. -/
def quotMkType (nQuot nU : VName) : VExpr :=
  let q := VExpr.app (.app (.const nQuot [.param nU]) (.bvar 2)) (.bvar 1)
  .forallE 0 (.sort (.param nU))
    (.forallE 0 quotRelTy (.forallE 0 (.bvar 1) q 0) 0) 1

/-- Canonical type of `Quot.lift.{u, v}` matching Lean 4's quotient axioms. -/
def quotLiftType (nQuot nEq nU nV : VName) : VExpr :=
  let cQuot := VExpr.const nQuot [.param nU]
  let cEq   := VExpr.const nEq [.param nV]
  let eqApp := VExpr.app (.app (.app cEq (.bvar 4)) (.app (.bvar 3) (.bvar 2)))
                         (.app (.bvar 3) (.bvar 1))
  let hTy   := VExpr.forallE 0 (.bvar 3)
                 (.forallE 0 (.bvar 4)
                   (.forallE 0 (.app (.app (.bvar 4) (.bvar 1)) (.bvar 0)) eqApp 0) 0) 0
  let retTy := VExpr.forallE 0 (.app (.app cQuot (.bvar 4)) (.bvar 3)) (.bvar 3) 0
  .forallE 0 (.sort (.param nU))
    (.forallE 0 quotRelTy
      (.forallE 0 (.sort (.param nV))
        (.forallE 0 (.forallE 0 (.bvar 2) (.bvar 1) 0)
          (.forallE 0 hTy retTy 0) 0) 1) 1) 1

/-- Canonical type of `Quot.ind.{u}` matching Lean 4's quotient induction principle. -/
def quotIndType (nQuot nMk nU : VName) : VExpr :=
  let cQuot := VExpr.const nQuot [.param nU]
  let cMk   := VExpr.const nMk [.param nU]
  let hTy   := VExpr.forallE 0 (.bvar 2)
                 (.app (.bvar 1) (.app (.app (.app cMk (.bvar 3)) (.bvar 2)) (.bvar 0))) 0
  let retTy := VExpr.forallE 0 (.app (.app cQuot (.bvar 3)) (.bvar 2))
                 (.app (.bvar 2) (.bvar 0)) 0
  let motTy := VExpr.forallE 0 (.app (.app cQuot (.bvar 1)) (.bvar 0)) (.sort .zero) 0
  .forallE 0 (.sort (.param nU))
    (.forallE 0 quotRelTy
      (.forallE 0 motTy (.forallE 0 hTy retTy 0) 1) 1) 1

/-- Strengthened Lean4Lean validity for the 4 quotient declarations (`Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`). -/
def ValidQuotBlock (env : VEnv) (nQuot nMk nLift nInd nEq nU nV : VName) : Prop :=
  nU ≠ nV ∧
  (env.find? nEq).isSome ∧
  let dQuot := VDecl.quot nQuot [nU] (quotType nU)
  let dMk   := VDecl.quot nMk [nU] (quotMkType nQuot nU)
  let dLift := VDecl.quot nLift [nU, nV] (quotLiftType nQuot nEq nU nV)
  let dInd  := VDecl.quot nInd [nU] (quotIndType nQuot nMk nU)
  ValidDecl env dQuot ∧
  ValidDecl (dQuot :: env) dMk ∧
  ValidDecl (dMk :: dQuot :: env) dLift ∧
  ValidDecl (dLift :: dMk :: dQuot :: env) dInd

/-- Lean 4 Prop-elimination soundness condition for structure projections:
    if the structure type lives in `Prop` (`Sort 0`), the projected field must also live in `Prop`. -/
def ValidProjPropElim (env : VEnv) (lctx : VLctx) (sTy fieldTy : VExpr) : Prop :=
  HasType env lctx sTy (.sort .zero) → HasType env lctx fieldTy (.sort .zero)

/-- Strengthened constructor field validity: every field domain is strictly positive in `indNames`
    and its universe `u` is bounded by `indLvl` whenever `indLvl` is not `Prop` (`Sort 0`). -/
inductive ValidCtorFields (env : VEnv) (indNames : List VName) (indName : VName) (indLvl : VLevel) :
    VLctx → VExpr → Prop where
  | result {lctx : VLctx} {ls : List VLevel} {args : List VExpr} :
      (∀ a ∈ args, a.occursAnyConst indNames = false) →
      ValidCtorFields env indNames indName indLvl lctx (VExpr.mkAppList (.const indName ls) args)
  | field {lctx : VLctx} {n fid : VName} {dom body : VExpr} {bi : UInt32} {u : VLevel} :
      HasType env lctx dom (.sort u) →
      StrictlyPositive indNames dom →
      (¬ indLvl.isEquiv .zero → indLvl.isGeq u) →
      VLctx.find? lctx fid = none →
      dom.occursFVar fid = false →
      body.occursFVar fid = false →
      ValidCtorFields env indNames indName indLvl
        ({ fvarId := fid, type := dom, val? := none } :: lctx)
        (body.instantiate1 (.fvar fid)) →
      ValidCtorFields env indNames indName indLvl lctx (.forallE n dom body bi)

/-- Strengthened Lean4Lean validity for an inductive type declaration and its constructors:
    combines `ValidDecl`, strict positivity, and universe-level bounding (`u ≤ indLvl`). -/
def ValidInductStrict (env : VEnv) (indName : VName) (lparams : List VName)
    (indTy : VExpr) (indLvl : VLevel) (numParams numIndices : Nat)
    (ctors : List (VName × VExpr × Nat)) : Prop :=
  let dInd := VDecl.induct indName lparams indTy numParams numIndices
  ValidDecl env dInd ∧
  ∀ c ∈ ctors,
    let (cName, cTy, nFields) := c
    ValidDecl (dInd :: env) (.ctor cName lparams cTy indName 0 numParams nFields) ∧
    ValidCtorFields (dInd :: env) [indName] indName indLvl [] cTy

/-- Strengthened Lean4Lean declaration validity (`S0` parity):
    extends `ValidDecl` with strict positivity + universe-level bounding (`ValidCtorFields`)
    on constructors, motive arity on recursors, and universe-parameter arity on quotients. -/
def ValidDeclStrict (env : VEnv) : VDecl → Prop
  | d@(.axiom _ _ _) => ValidDecl env d
  | d@(.defn _ _ _ _ _) => ValidDecl env d
  | d@(.thm _ _ _ _) => ValidDecl env d
  | d@(.opaque _ _ _ _) => ValidDecl env d
  | d@(.quot _ lparams _) =>
      ValidDecl env d ∧ (lparams.length = 1 ∨ lparams.length = 2)
  | d@(.induct _ _ _ _ _) => ValidDecl env d
  | d@(.ctor _ lparams type indName _ numParams _) =>
      ValidDecl env d ∧
      ∃ indLp indTy indNp indNi indLvl,
        env.find? indName = some (.induct indName indLp indTy indNp indNi) ∧
        lparams = indLp ∧ numParams = indNp ∧
        ValidCtorFields env [indName] indName indLvl [] type
  | d@(.recursor _ _ _ _ _ numMotives _) =>
      ValidDecl env d ∧ 1 ≤ numMotives

/-- Every strictly valid declaration is a valid declaration (`ValidDeclStrict → ValidDecl`). -/
theorem ValidDeclStrict.toValidDecl {env : VEnv} {d : VDecl} (h : ValidDeclStrict env d) :
    ValidDecl env d := by
  cases d <;> first | exact h | exact h.1

/-- Strengthened environment validity (`ValidEnvStrict`) integrating `ValidDeclStrict`,
    `ValidQuotBlock`, and `ValidInductStrict`. -/
inductive ValidEnvStrict : VEnv → Prop where
  | nil : ValidEnvStrict []
  | cons {env : VEnv} {d : VDecl} :
      ValidEnvStrict env → ValidDeclStrict env d → ValidEnvStrict (d :: env)
  | quotBlock {env : VEnv} {nQuot nMk nLift nInd nEq nU nV : VName} :
      ValidEnvStrict env →
      ValidQuotBlock env nQuot nMk nLift nInd nEq nU nV →
      ValidEnvStrict
        (.quot nInd [nU] (quotIndType nQuot nMk nU) ::
         .quot nLift [nU, nV] (quotLiftType nQuot nEq nU nV) ::
         .quot nMk [nU] (quotMkType nQuot nU) ::
         .quot nQuot [nU] (quotType nU) :: env)
  | inductBlock {env : VEnv} {indName : VName} {lparams : List VName}
      {indTy : VExpr} {indLvl : VLevel} {numParams numIndices : Nat}
      {ctors : List (VName × VExpr × Nat)} :
      ValidEnvStrict env →
      ValidInductStrict env indName lparams indTy indLvl numParams numIndices ctors →
      ValidEnvStrict (.induct indName lparams indTy numParams numIndices :: env)

/-- Every strictly valid environment is a valid environment (`ValidEnvStrict → ValidEnv`). -/
theorem ValidEnvStrict.toValidEnv {env : VEnv} (h : ValidEnvStrict env) : ValidEnv env := by
  induction h with
  | nil => exact .nil
  | cons _ hd ih => exact .cons ih hd.toValidDecl
  | quotBlock _ hq ih =>
    obtain ⟨_, _, hQ, hM, hL, hI⟩ := hq
    exact .cons (.cons (.cons (.cons ih hQ) hM) hL) hI
  | inductBlock _ hi ih => exact .cons ih hi.1

end Spec
