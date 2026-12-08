import Spec.TypeTheory
import Proofs.SubstRec.RecHelpers

/-!
  `Proofs.SubstAbstract.Spec` — Pure Mathematical Specification of Range Abstraction.

  Defines `abstractRangeAt` and `abstractRange` matching `$r2_abstract_range_rec` (func 135)
  and `$r2_abstract_range` (func 136), together with the algebraic lemmas connecting
  range abstraction to single-variable abstraction (`VExpr.abstract1At`), FVar-free
  invariance, and multi-binder instantiation/abstraction inversion for `Spec.HasType.lam`.
-/

namespace Proofs.SubstAbstract

open Spec

/-- Pure mathematical FVar-range abstraction at `depth`: replaces every `.fvar id`
    with `fvarBase < id.toNat ≤ fvarBase + n` by `.bvar (depth + (fvarBase + n - id.toNat))`. -/
def abstractRangeAt (fvarBase n depth : Nat) : VExpr → VExpr
  | .bvar idx          => .bvar idx
  | .fvar id           =>
      if fvarBase < id.toNat ∧ id.toNat ≤ fvarBase + n then
        .bvar (depth + (fvarBase + n - id.toNat))
      else .fvar id
  | .sort lvl          => .sort lvl
  | .const c ls        => .const c ls
  | .app fn arg        => .app (abstractRangeAt fvarBase n depth fn) (abstractRangeAt fvarBase n depth arg)
  | .lam nm d b bi     => .lam nm (abstractRangeAt fvarBase n depth d) (abstractRangeAt fvarBase n (depth + 1) b) bi
  | .forallE nm d b bi => .forallE nm (abstractRangeAt fvarBase n depth d) (abstractRangeAt fvarBase n (depth + 1) b) bi
  | .letE nm ty v b    => .letE nm (abstractRangeAt fvarBase n depth ty) (abstractRangeAt fvarBase n depth v) (abstractRangeAt fvarBase n (depth + 1) b)
  | .litNat a b c      => .litNat a b c
  | .litStr s          => .litStr s
  | .proj s i inner    => .proj s i (abstractRangeAt fvarBase n depth inner)
  | .mdata inner       => .mdata (abstractRangeAt fvarBase n depth inner)

/-- Top-level FVar-range abstraction (`depth = 0`). -/
def abstractRange (fvarBase n : Nat) (e : VExpr) : VExpr :=
  abstractRangeAt fvarBase n 0 e

/-- When `e` contains no free variables, `abstractRangeAt` is the identity. -/
theorem abstractRangeAt_of_containsFVar_false (fvarBase n : Nat) :
    ∀ (e : VExpr) (depth : Nat), e.containsFVar = false →
      abstractRangeAt fvarBase n depth e = e
  | .bvar _, _, _ | .sort _, _, _ | .const _ _, _, _ | .litNat _ _ _, _, _ | .litStr _, _, _ => rfl
  | .fvar _, _, h => by simp [VExpr.containsFVar] at h
  | .app fn arg, depth, h => by
    simp only [VExpr.containsFVar, Bool.or_eq_false_iff] at h
    simp [abstractRangeAt, abstractRangeAt_of_containsFVar_false fvarBase n fn depth h.1,
      abstractRangeAt_of_containsFVar_false fvarBase n arg depth h.2]
  | .lam nm d b bi, depth, h => by
    simp only [VExpr.containsFVar, Bool.or_eq_false_iff] at h
    simp [abstractRangeAt, abstractRangeAt_of_containsFVar_false fvarBase n d depth h.1,
      abstractRangeAt_of_containsFVar_false fvarBase n b (depth + 1) h.2]
  | .forallE nm d b bi, depth, h => by
    simp only [VExpr.containsFVar, Bool.or_eq_false_iff] at h
    simp [abstractRangeAt, abstractRangeAt_of_containsFVar_false fvarBase n d depth h.1,
      abstractRangeAt_of_containsFVar_false fvarBase n b (depth + 1) h.2]
  | .letE nm ty v b, depth, h => by
    simp only [VExpr.containsFVar, Bool.or_eq_false_iff] at h
    simp [abstractRangeAt, abstractRangeAt_of_containsFVar_false fvarBase n ty depth h.1.1,
      abstractRangeAt_of_containsFVar_false fvarBase n v depth h.1.2,
      abstractRangeAt_of_containsFVar_false fvarBase n b (depth + 1) h.2]
  | .proj s i inner, depth, h => by
    simp only [VExpr.containsFVar] at h
    simp [abstractRangeAt, abstractRangeAt_of_containsFVar_false fvarBase n inner depth h]
  | .mdata inner, depth, h => by
    simp only [VExpr.containsFVar] at h
    simp [abstractRangeAt, abstractRangeAt_of_containsFVar_false fvarBase n inner depth h]

/-- Abstracting an empty range (`n = 0`) is the identity. -/
theorem abstractRangeAt_zero (fvarBase : Nat) :
    ∀ (e : VExpr) (depth : Nat), abstractRangeAt fvarBase 0 depth e = e
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .litNat _ _ _, _ | .litStr _, _ => rfl
  | .fvar id, depth => by
    simp only [abstractRangeAt, Nat.add_zero]
    have hnot : ¬ (fvarBase < id.toNat ∧ id.toNat ≤ fvarBase) := by omega
    simp [hnot]
  | .app fn arg, depth => by
    simp [abstractRangeAt, abstractRangeAt_zero fvarBase fn depth, abstractRangeAt_zero fvarBase arg depth]
  | .lam nm d b bi, depth => by
    simp [abstractRangeAt, abstractRangeAt_zero fvarBase d depth, abstractRangeAt_zero fvarBase b (depth + 1)]
  | .forallE nm d b bi, depth => by
    simp [abstractRangeAt, abstractRangeAt_zero fvarBase d depth, abstractRangeAt_zero fvarBase b (depth + 1)]
  | .letE nm ty v b, depth => by
    simp [abstractRangeAt, abstractRangeAt_zero fvarBase ty depth, abstractRangeAt_zero fvarBase v depth,
      abstractRangeAt_zero fvarBase b (depth + 1)]
  | .proj s i inner, depth => by
    simp [abstractRangeAt, abstractRangeAt_zero fvarBase inner depth]
  | .mdata inner, depth => by
    simp [abstractRangeAt, abstractRangeAt_zero fvarBase inner depth]

/-- Abstracting a singleton range (`n = 1`) agrees with `VExpr.abstract1At`. -/
theorem abstractRangeAt_one_eq_abstract1At (fvarBase : Nat) (hLt : fvarBase + 1 < 2 ^ 32) :
    ∀ (e : VExpr) (depth : Nat),
      abstractRangeAt fvarBase 1 depth e = e.abstract1At (UInt32.ofNat (fvarBase + 1)) depth
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .litNat _ _ _, _ | .litStr _, _ => rfl
  | .fvar id, depth => by
    have hOf : (UInt32.ofNat (fvarBase + 1)).toNat = fvarBase + 1 := by
      rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hLt]
    by_cases heq : id = UInt32.ofNat (fvarBase + 1)
    · subst heq
      simp only [abstractRangeAt, VExpr.abstract1At, ↓reduceIte, hOf, Nat.sub_self, Nat.add_zero]
      split
      · rfl
      · omega
    · have hne : id.toNat ≠ fvarBase + 1 := by
        intro h; apply heq; exact UInt32.toNat_inj.mp (by rw [h, hOf])
      have hnot : ¬ (fvarBase < id.toNat ∧ id.toNat ≤ fvarBase + 1) := by omega
      simp only [abstractRangeAt, VExpr.abstract1At, heq, hnot, ↓reduceIte]
  | .app fn arg, depth => by
    simp [abstractRangeAt, VExpr.abstract1At,
      abstractRangeAt_one_eq_abstract1At fvarBase hLt fn depth,
      abstractRangeAt_one_eq_abstract1At fvarBase hLt arg depth]
  | .lam nm d b bi, depth => by
    simp [abstractRangeAt, VExpr.abstract1At,
      abstractRangeAt_one_eq_abstract1At fvarBase hLt d depth,
      abstractRangeAt_one_eq_abstract1At fvarBase hLt b (depth + 1)]
  | .forallE nm d b bi, depth => by
    simp [abstractRangeAt, VExpr.abstract1At,
      abstractRangeAt_one_eq_abstract1At fvarBase hLt d depth,
      abstractRangeAt_one_eq_abstract1At fvarBase hLt b (depth + 1)]
  | .letE nm ty v b, depth => by
    simp [abstractRangeAt, VExpr.abstract1At,
      abstractRangeAt_one_eq_abstract1At fvarBase hLt ty depth,
      abstractRangeAt_one_eq_abstract1At fvarBase hLt v depth,
      abstractRangeAt_one_eq_abstract1At fvarBase hLt b (depth + 1)]
  | .proj s i inner, depth => by
    simp [abstractRangeAt, VExpr.abstract1At,
      abstractRangeAt_one_eq_abstract1At fvarBase hLt inner depth]
  | .mdata inner, depth => by
    simp [abstractRangeAt, VExpr.abstract1At,
      abstractRangeAt_one_eq_abstract1At fvarBase hLt inner depth]

/-- Core algebraic inversion law for multi-binder `Lam` inference:
    instantiating the outermost binder of `abstractRangeAt fvarBase (n + 1) depth e`
    (at index `depth + n`) with `.fvar (fvarBase + 1)` peels off `fvarBase + 1` and
    yields `abstractRangeAt (fvarBase + 1) n depth e`, provided `e.looseBVarRange ≤ depth`. -/
theorem instantiate1At_abstractRangeAt_succ (fvarBase n : Nat)
    (hLt : fvarBase + n + 1 < 2 ^ 32) :
    ∀ (e : VExpr) (depth : Nat), e.looseBVarRange ≤ depth →
      VExpr.instantiate1At (.fvar (UInt32.ofNat (fvarBase + 1))) (depth + n)
        (abstractRangeAt fvarBase (n + 1) depth e) =
      abstractRangeAt (fvarBase + 1) n depth e
  | .bvar idx, depth, hLbr => by
    simp only [VExpr.looseBVarRange] at hLbr
    have hlt : idx < depth + n := by omega
    simp [abstractRangeAt, VExpr.instantiate1At, hlt]
  | .fvar id, depth, _ => by
    have hOf : (UInt32.ofNat (fvarBase + 1)).toNat = fvarBase + 1 := by
      rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    by_cases h1 : id.toNat = fvarBase + 1
    · have hidx : depth + (fvarBase + (n + 1) - id.toNat) = depth + n := by omega
      have hidEq : UInt32.ofNat (fvarBase + 1) = id :=
        UInt32.toNat_inj.mp (by rw [hOf, h1])
      simp only [abstractRangeAt]
      split
      · split
        · omega
        · simp only [hidx, VExpr.instantiate1At, Nat.lt_irrefl, ↓reduceIte, VExpr.liftBVars, hidEq]
      · omega
    · by_cases h2 : fvarBase + 1 < id.toNat ∧ id.toNat ≤ fvarBase + 1 + n
      · have heq : depth + (fvarBase + (n + 1) - id.toNat) = depth + (fvarBase + 1 + n - id.toNat) := by omega
        simp only [abstractRangeAt, h2]
        split
        · simp only [VExpr.instantiate1At, heq]
          split
          · rfl
          · omega
        · omega
      · simp only [abstractRangeAt, h2, ↓reduceIte]
        split
        · omega
        · rfl
  | .sort _, _, _ | .const _ _, _, _ | .litNat _ _ _, _, _ | .litStr _, _, _ => rfl
  | .app fn arg, depth, hLbr => by
    simp only [VExpr.looseBVarRange, Nat.max_le] at hLbr
    simp only [abstractRangeAt, VExpr.instantiate1At,
      instantiate1At_abstractRangeAt_succ fvarBase n hLt fn depth hLbr.1,
      instantiate1At_abstractRangeAt_succ fvarBase n hLt arg depth hLbr.2]
  | .lam nm d b bi, depth, hLbr => by
    simp only [VExpr.looseBVarRange, Nat.max_le] at hLbr
    have hD := instantiate1At_abstractRangeAt_succ fvarBase n hLt d depth hLbr.1
    have hB := instantiate1At_abstractRangeAt_succ fvarBase n hLt b (depth + 1) (by omega)
    have hadd : depth + 1 + n = depth + n + 1 := by omega
    rw [hadd] at hB
    simp only [abstractRangeAt, VExpr.instantiate1At, hD, hB]
  | .forallE nm d b bi, depth, hLbr => by
    simp only [VExpr.looseBVarRange, Nat.max_le] at hLbr
    have hD := instantiate1At_abstractRangeAt_succ fvarBase n hLt d depth hLbr.1
    have hB := instantiate1At_abstractRangeAt_succ fvarBase n hLt b (depth + 1) (by omega)
    have hadd : depth + 1 + n = depth + n + 1 := by omega
    rw [hadd] at hB
    simp only [abstractRangeAt, VExpr.instantiate1At, hD, hB]
  | .letE nm ty v b, depth, hLbr => by
    simp only [VExpr.looseBVarRange, Nat.max_le] at hLbr
    have hT := instantiate1At_abstractRangeAt_succ fvarBase n hLt ty depth hLbr.1.1
    have hV := instantiate1At_abstractRangeAt_succ fvarBase n hLt v depth hLbr.1.2
    have hB := instantiate1At_abstractRangeAt_succ fvarBase n hLt b (depth + 1) (by omega)
    have hadd : depth + 1 + n = depth + n + 1 := by omega
    rw [hadd] at hB
    simp only [abstractRangeAt, VExpr.instantiate1At, hT, hV, hB]
  | .proj s i inner, depth, hLbr => by
    simp only [VExpr.looseBVarRange] at hLbr
    simp only [abstractRangeAt, VExpr.instantiate1At,
      instantiate1At_abstractRangeAt_succ fvarBase n hLt inner depth hLbr]
  | .mdata inner, depth, hLbr => by
    simp only [VExpr.looseBVarRange] at hLbr
    simp only [abstractRangeAt, VExpr.instantiate1At,
      instantiate1At_abstractRangeAt_succ fvarBase n hLt inner depth hLbr]

end Proofs.SubstAbstract
