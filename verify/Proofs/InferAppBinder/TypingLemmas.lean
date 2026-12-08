import Spec.TypeTheory
import Proofs.SubstAbstract.Spec

/-!
  `Proofs.InferAppBinder.TypingLemmas` — Pure Mathematical Typing Lemmas for
  Multi-Argument `App` Spines and Multi-Binder `Lam` / `ForallE` Spines.

  Connects `VExpr.instantiateRevClosed` batching and `SubstAbstract.abstractRangeAt`
  directly to `Spec.HasType.app`, `Spec.HasType.lam`, and `Spec.HasType.forallE`.
-/

namespace Proofs.InferAppBinder

open Spec Proofs.SubstAbstract

/-- `VLevel.imax l1 l2` is equivalent to `l2` whenever `l1` is equivalent to `succ zero`. -/
theorem VLevel.imax_equiv_right_of_one {l1 l2 : VLevel} (h1 : l1.isEquiv (.succ .zero)) :
    (VLevel.imax l1 l2).isEquiv l2 := by
  intro val
  have hv := h1 val
  simp only [VLevel.eval] at hv ⊢
  rw [hv]
  by_cases hz : l2.eval val = 0
  · simp [hz]
  · simp only [hz, ↓reduceIte, Nat.max_def]; split <;> omega

/-- Typing rule for `ForallE` when the domain lives in `Sort l1` with `l1 ≡ 1`:
    the resulting type is `Sort l2` directly (justifying `$chk_infer_binder`'s `imax` skip). -/
theorem HasType.forallE_of_equiv_one {env : VEnv} {lctx : VLctx}
    {n : VName} {dom body : VExpr} {bi : UInt32} {l1 l2 : VLevel} {fid : VName}
    (hdom : HasType env lctx dom (.sort l1))
    (hfresh : VLctx.find? lctx fid = none)
    (hdomF : dom.occursFVar fid = false)
    (hbodyF : body.occursFVar fid = false)
    (hbody : HasType env ({ fvarId := fid, type := dom, val? := none } :: lctx)
      (body.instantiate1 (.fvar fid)) (.sort l2))
    (h1 : l1.isEquiv (.succ .zero)) :
    HasType env lctx (.forallE n dom body bi) (.sort l2) :=
  HasType.conv
    (HasType.forallE hdom hfresh hdomF hbodyF hbody)
    (IsDefEq.sort (VLevel.imax_equiv_right_of_one h1))
    (HasType.sort l2)

/-- Instantiating with an empty argument list is the identity. -/
theorem VExpr.instantiateRevClosed_nil :
    ∀ (e : VExpr) (depth : Nat), VExpr.instantiateRevClosed [] depth e = e
  | .bvar idx, depth => by
    simp only [VExpr.instantiateRevClosed, List.length_nil, Nat.not_lt_zero, ↓reduceDIte, Nat.sub_zero]
    split <;> rfl
  | .fvar _, _ | .sort _, _ | .const _ _, _ | .litNat _ _ _, _ | .litStr _, _ => rfl
  | .app fn arg, depth => by
    simp only [VExpr.instantiateRevClosed, instantiateRevClosed_nil fn depth, instantiateRevClosed_nil arg depth]
  | .lam nm d b bi, depth => by
    simp only [VExpr.instantiateRevClosed, instantiateRevClosed_nil d depth, instantiateRevClosed_nil b (depth + 1)]
  | .forallE nm d b bi, depth => by
    simp only [VExpr.instantiateRevClosed, instantiateRevClosed_nil d depth, instantiateRevClosed_nil b (depth + 1)]
  | .letE nm ty v b, depth => by
    simp only [VExpr.instantiateRevClosed, instantiateRevClosed_nil ty depth, instantiateRevClosed_nil v depth,
      instantiateRevClosed_nil b (depth + 1)]
  | .proj s i inn, depth => by
    simp only [VExpr.instantiateRevClosed, instantiateRevClosed_nil inn depth]
  | .mdata inn, depth => by
    simp only [VExpr.instantiateRevClosed, instantiateRevClosed_nil inn depth]

/-- Batch-instantiation decomposition: instantiating `e` with `args ++ [a]` (all closed, `lbr = 0`)
    at `depth` equals instantiating `e` with `args` at `depth + 1` and then instantiating `a` at `depth`. -/
theorem VExpr.instantiateRevClosed_snoc (args : List VExpr) (a : VExpr)
    (hClosed : ∀ x ∈ args, x.looseBVarRange = 0) (haClosed : a.looseBVarRange = 0) :
    ∀ (e : VExpr) (depth : Nat),
      VExpr.instantiateRevClosed (args ++ [a]) depth e =
      VExpr.instantiate1At a depth (VExpr.instantiateRevClosed args (depth + 1) e)
  | .bvar idx, depth => by
    simp only [VExpr.instantiateRevClosed]
    by_cases hlt : idx < depth
    · have hlt1 : idx < depth + 1 := by omega
      simp [hlt, hlt1, VExpr.instantiate1At]
    · by_cases heq : idx = depth
      · subst heq
        have hlt1 : idx < idx + 1 := by omega
        have h0 : idx - idx = 0 := Nat.sub_self idx
        have hlen : 0 < (args ++ [a]).length := by simp
        have hget : (args ++ [a])[(args ++ [a]).length - 1 - 0]'(by omega) = a := by simp
        simp only [Nat.lt_irrefl, ↓reduceIte, h0, hlen, ↓reduceDIte, hget, hlt1,
          VExpr.instantiate1At, VExpr.liftBVars_of_lbr_le idx a 0 (by omega)]
      · have hge1 : ¬ (idx < depth + 1) := by omega
        simp only [hlt, hge1, ↓reduceIte]
        by_cases hk : idx - (depth + 1) < args.length
        · have hk' : idx - depth < (args ++ [a]).length := by simp; omega
          have hget : (args ++ [a])[(args ++ [a]).length - 1 - (idx - depth)]'(by omega) =
              args[args.length - 1 - (idx - (depth + 1))]'(by omega) := by
            have hidx : (args ++ [a]).length - 1 - (idx - depth) =
                args.length - 1 - (idx - (depth + 1)) := by simp; omega
            simp only [hidx]
            exact List.getElem_append_left (by omega)
          have hmem : args[args.length - 1 - (idx - (depth + 1))]'(by omega) ∈ args :=
            List.getElem_mem _
          have hlbr : (args[args.length - 1 - (idx - (depth + 1))]'(by omega)).looseBVarRange ≤ depth := by
            rw [hClosed _ hmem]; exact Nat.zero_le _
          simp only [hk, hk', ↓reduceDIte, hget, VExpr.instantiate1At_of_lbr_le a _ depth hlbr]
        · have hk' : ¬ (idx - depth < (args ++ [a]).length) := by simp; omega
          have hgt : ¬ (idx - args.length < depth) := by omega
          have hne : idx - args.length ≠ depth := by omega
          have hsub : idx - args.length - 1 = idx - (args ++ [a]).length := by simp; omega
          simp only [hk, hk', ↓reduceDIte, VExpr.instantiate1At, hgt, hne, ↓reduceIte, hsub]
  | .fvar _, _ | .sort _, _ | .const _ _, _ | .litNat _ _ _, _ | .litStr _, _ => rfl
  | .app fn arg, depth => by
    simp only [VExpr.instantiateRevClosed, VExpr.instantiate1At,
      instantiateRevClosed_snoc args a hClosed haClosed fn depth,
      instantiateRevClosed_snoc args a hClosed haClosed arg depth]
  | .lam nm d b bi, depth => by
    simp only [VExpr.instantiateRevClosed, VExpr.instantiate1At,
      instantiateRevClosed_snoc args a hClosed haClosed d depth,
      instantiateRevClosed_snoc args a hClosed haClosed b (depth + 1)]
  | .forallE nm d b bi, depth => by
    simp only [VExpr.instantiateRevClosed, VExpr.instantiate1At,
      instantiateRevClosed_snoc args a hClosed haClosed d depth,
      instantiateRevClosed_snoc args a hClosed haClosed b (depth + 1)]
  | .letE nm ty v b, depth => by
    simp only [VExpr.instantiateRevClosed, VExpr.instantiate1At,
      instantiateRevClosed_snoc args a hClosed haClosed ty depth,
      instantiateRevClosed_snoc args a hClosed haClosed v depth,
      instantiateRevClosed_snoc args a hClosed haClosed b (depth + 1)]
  | .proj s i inn, depth => by
    simp only [VExpr.instantiateRevClosed, VExpr.instantiate1At,
      instantiateRevClosed_snoc args a hClosed haClosed inn depth]
  | .mdata inn, depth => by
    simp only [VExpr.instantiateRevClosed, VExpr.instantiate1At,
      instantiateRevClosed_snoc args a hClosed haClosed inn depth]

/-- Single step of batched `App` spine typing: if `f : instantiateRevClosed batch 0 (∀ x : dom, body)`
    and `arg : instantiateRevClosed batch 0 dom`, then `App f arg : instantiateRevClosed (batch ++ [arg]) 0 body`. -/
theorem HasType.app_batch_step {env : VEnv} {lctx : VLctx}
    {f arg : VExpr} {nm : VName} {dom body : VExpr} {bi : UInt32}
    {batch : List VExpr}
    (hClosed : ∀ x ∈ batch, x.looseBVarRange = 0)
    (haClosed : arg.looseBVarRange = 0)
    (hf : HasType env lctx f (VExpr.instantiateRevClosed batch 0 (.forallE nm dom body bi)))
    (ha : HasType env lctx arg (VExpr.instantiateRevClosed batch 0 dom)) :
    HasType env lctx (.app f arg) (VExpr.instantiateRevClosed (batch ++ [arg]) 0 body) := by
  simp only [VExpr.instantiateRevClosed] at hf
  have happ := HasType.app hf ha
  rw [VExpr.instantiate1, ← VExpr.instantiateRevClosed_snoc batch arg hClosed haClosed body 0] at happ
  exact happ

/-- Helper: wrapping a list of `(nm, dom, bi)` binders as nested `ForallE` around `inner`. -/
def wrapForall : List (VName × VExpr × UInt32) → VExpr → VExpr
  | [], inner => inner
  | (nm, dom, bi) :: rest, inner => .forallE nm dom (wrapForall rest inner) bi

/-- Helper: wrapping a list of `(nm, dom, bi)` binders as nested `Lam` around `inner`. -/
def wrapLam : List (VName × VExpr × UInt32) → VExpr → VExpr
  | [], inner => inner
  | (nm, dom, bi) :: rest, inner => .lam nm dom (wrapLam rest inner) bi

/-- Instantiating `wrapForall bs inner` at `depth` pushes `depth` by `bs.length` into `inner`. -/
theorem wrapForall_instantiate1At (val : VExpr) :
    ∀ (bs : List (VName × VExpr × UInt32)) (inner : VExpr) (depth : Nat),
      VExpr.instantiate1At val depth (wrapForall bs inner) =
      wrapForall (bs.mapIdx fun i (nm, dom, bi) => (nm, VExpr.instantiate1At val (depth + i) dom, bi))
        (VExpr.instantiate1At val (depth + bs.length) inner)
  | [], inner, depth => by simp [wrapForall]
  | (nm, dom, bi) :: rest, inner, depth => by
    simp only [wrapForall, VExpr.instantiate1At, List.length_cons, List.mapIdx_cons, Nat.add_zero]
    have ih := wrapForall_instantiate1At val rest inner (depth + 1)
    rw [ih]
    congr 1; congr 1
    · apply List.ext_getElem (by simp)
      intro i h1 h2; simp [Nat.add_assoc, Nat.add_comm 1 i]
    · congr 1; omega

/-- Instantiating `wrapLam bs inner` at `depth` pushes `depth` by `bs.length` into `inner`. -/
theorem wrapLam_instantiate1At (val : VExpr) :
    ∀ (bs : List (VName × VExpr × UInt32)) (inner : VExpr) (depth : Nat),
      VExpr.instantiate1At val depth (wrapLam bs inner) =
      wrapLam (bs.mapIdx fun i (nm, dom, bi) => (nm, VExpr.instantiate1At val (depth + i) dom, bi))
        (VExpr.instantiate1At val (depth + bs.length) inner)
  | [], inner, depth => by simp [wrapLam]
  | (nm, dom, bi) :: rest, inner, depth => by
    simp only [wrapLam, VExpr.instantiate1At, List.length_cons, List.mapIdx_cons, Nat.add_zero]
    have ih := wrapLam_instantiate1At val rest inner (depth + 1)
    rw [ih]
    congr 1; congr 1
    · apply List.ext_getElem (by simp)
      intro i h1 h2; simp [Nat.add_assoc, Nat.add_comm 1 i]
    · congr 1; omega

end Proofs.InferAppBinder
