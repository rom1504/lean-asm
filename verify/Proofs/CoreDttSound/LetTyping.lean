import Proofs.InferAppBinder.BinderOps
import Proofs.InferAppBinder.CheckerHelpers
import Generated.Decoded.InferLet

/-!
  `Proofs.CoreDttSound.LetTyping` — Pure Mathematical Typing Lemmas & Callee Interface
  (`LetOps`) for Multi-Binder `LetE` Spines (`$chk_infer_let`, func 243).

  Connects `VExpr.instantiateRevClosed` batching and `abstract1`/`instantiate1`
  elimination directly to `Spec.HasType.letE`, including the `containsFVar = false`
  early-exit optimization in `$chk_infer_let`'s upward loop.
-/

namespace Proofs.CoreDttSound

open Wasm Wasm.VCG Spec Generated.All Generated.Vertical Generated.Decoded
open Wasm.Hoare hiding PWP
open Proofs.VerticalCore Proofs.SubstRec Proofs.SubstAbstract Proofs.InferAppBinder

-- =============================================================================
-- 1. Pure Mathematical `LetE` Spine Definitions & `occursFVar` / `abstract1` Lemmas
-- =============================================================================

/-- Wrap a list of `(name, ty, val)` let-binders around `inner`. -/
def wrapLet : List (VName × VExpr × VExpr) → VExpr → VExpr
  | [], inner => inner
  | (nm, ty, val) :: rest, inner => .letE nm ty val (wrapLet rest inner)

/-- Local context after pushing the first `k` let-binders with sequential fvar IDs
    `base + 1, ..., base + k` and instantiated types & values. -/
def letSpineLctx (lctx0 : VLctx) (base : Nat) (lets : List (VName × VExpr × VExpr)) : Nat → VLctx
  | 0 => lctx0
  | k + 1 =>
    let fvs := (List.range k).map (fun j => VExpr.fvar (UInt32.ofNat (base + 1 + j)))
    let entry := lets.getD k (0, .sort .zero, .sort .zero)
    let tyI := VExpr.instantiateRevClosed fvs 0 entry.2.1
    let valI := VExpr.instantiateRevClosed fvs 0 entry.2.2
    { fvarId := UInt32.ofNat (base + 1 + k), type := tyI, val? := some valI } ::
      letSpineLctx lctx0 base lets k

/-- If `e.containsFVar = false`, then `e.occursFVar fid = false` for every `fid`. -/
theorem occursFVar_of_containsFVar_false (fid : VName) :
    ∀ e : VExpr, e.containsFVar = false → e.occursFVar fid = false
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .litNat _ _ _, _ | .litStr _, _ => rfl
  | .fvar _, h => by simp [VExpr.containsFVar] at h
  | .app f a, h => by
    simp only [VExpr.containsFVar, Bool.or_eq_false_iff] at h
    simp [VExpr.occursFVar, occursFVar_of_containsFVar_false fid f h.1,
      occursFVar_of_containsFVar_false fid a h.2]
  | .lam _ d b _, h => by
    simp only [VExpr.containsFVar, Bool.or_eq_false_iff] at h
    simp [VExpr.occursFVar, occursFVar_of_containsFVar_false fid d h.1,
      occursFVar_of_containsFVar_false fid b h.2]
  | .forallE _ d b _, h => by
    simp only [VExpr.containsFVar, Bool.or_eq_false_iff] at h
    simp [VExpr.occursFVar, occursFVar_of_containsFVar_false fid d h.1,
      occursFVar_of_containsFVar_false fid b h.2]
  | .letE _ t v b, h => by
    simp only [VExpr.containsFVar, Bool.or_eq_false_iff] at h
    simp [VExpr.occursFVar, occursFVar_of_containsFVar_false fid t h.1.1,
      occursFVar_of_containsFVar_false fid v h.1.2,
      occursFVar_of_containsFVar_false fid b h.2]
  | .proj _ _ inn, h => by
    simp [VExpr.occursFVar, occursFVar_of_containsFVar_false fid inn h]
  | .mdata inn, h => by
    simp [VExpr.occursFVar, occursFVar_of_containsFVar_false fid inn h]

/-- `e.abstract1At fid d` never contains `fid`. -/
theorem occursFVar_abstract1At_self (fid : VName) :
    ∀ (e : VExpr) (d : Nat), (VExpr.abstract1At fid d e).occursFVar fid = false
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .litNat _ _ _, _ | .litStr _, _ => rfl
  | .fvar id, d => by
    simp only [VExpr.abstract1At]
    by_cases h : id = fid
    · simp [h, VExpr.occursFVar]
    · simp [h, VExpr.occursFVar]
  | .app f a, d => by
    simp [VExpr.abstract1At, VExpr.occursFVar,
      occursFVar_abstract1At_self fid f d, occursFVar_abstract1At_self fid a d]
  | .lam _ dm b _, d => by
    simp [VExpr.abstract1At, VExpr.occursFVar,
      occursFVar_abstract1At_self fid dm d, occursFVar_abstract1At_self fid b (d + 1)]
  | .forallE _ dm b _, d => by
    simp [VExpr.abstract1At, VExpr.occursFVar,
      occursFVar_abstract1At_self fid dm d, occursFVar_abstract1At_self fid b (d + 1)]
  | .letE _ t v b, d => by
    simp [VExpr.abstract1At, VExpr.occursFVar,
      occursFVar_abstract1At_self fid t d, occursFVar_abstract1At_self fid v d,
      occursFVar_abstract1At_self fid b (d + 1)]
  | .proj _ _ inn, d => by
    simp [VExpr.abstract1At, VExpr.occursFVar, occursFVar_abstract1At_self fid inn d]
  | .mdata inn, d => by
    simp [VExpr.abstract1At, VExpr.occursFVar, occursFVar_abstract1At_self fid inn d]

/-- Roundtrip: instantiating `e.abstract1At fid d` with `.fvar fid` at `d` recovers `e`
    whenever `e.looseBVarRange ≤ d`. -/
theorem instantiate1At_abstract1At_fvar (fid : VName) :
    ∀ (e : VExpr) (d : Nat), e.looseBVarRange ≤ d →
      VExpr.instantiate1At (.fvar fid) d (VExpr.abstract1At fid d e) = e
  | .bvar idx, d, h => by
    simp only [VExpr.looseBVarRange] at h
    have hlt : idx < d := by omega
    simp [VExpr.abstract1At, VExpr.instantiate1At, hlt]
  | .fvar id, d, _ => by
    simp only [VExpr.abstract1At]
    by_cases h : id = fid
    · subst h; simp [VExpr.instantiate1At, VExpr.liftBVars]
    · simp [h, VExpr.instantiate1At]
  | .sort _, _, _ | .const _ _, _, _ | .litNat _ _ _, _, _ | .litStr _, _, _ => rfl
  | .app f a, d, h => by
    simp only [VExpr.looseBVarRange] at h
    simp [VExpr.abstract1At, VExpr.instantiate1At,
      instantiate1At_abstract1At_fvar fid f d (Nat.le_trans (Nat.le_max_left _ _) h),
      instantiate1At_abstract1At_fvar fid a d (Nat.le_trans (Nat.le_max_right _ _) h)]
  | .lam _ dm b _, d, h => by
    simp only [VExpr.looseBVarRange] at h
    have h1 := Nat.le_trans (Nat.le_max_left _ _) h
    have h2 : b.looseBVarRange ≤ d + 1 := by have := Nat.le_trans (Nat.le_max_right _ _) h; omega
    simp [VExpr.abstract1At, VExpr.instantiate1At,
      instantiate1At_abstract1At_fvar fid dm d h1,
      instantiate1At_abstract1At_fvar fid b (d + 1) h2]
  | .forallE _ dm b _, d, h => by
    simp only [VExpr.looseBVarRange] at h
    have h1 := Nat.le_trans (Nat.le_max_left _ _) h
    have h2 : b.looseBVarRange ≤ d + 1 := by have := Nat.le_trans (Nat.le_max_right _ _) h; omega
    simp [VExpr.abstract1At, VExpr.instantiate1At,
      instantiate1At_abstract1At_fvar fid dm d h1,
      instantiate1At_abstract1At_fvar fid b (d + 1) h2]
  | .letE _ t v b, d, h => by
    simp only [VExpr.looseBVarRange] at h
    have ht := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_left _ _) h)
    have hv := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_left _ _) h)
    have hb : b.looseBVarRange ≤ d + 1 := by have := Nat.le_trans (Nat.le_max_right _ _) h; omega
    simp [VExpr.abstract1At, VExpr.instantiate1At,
      instantiate1At_abstract1At_fvar fid t d ht,
      instantiate1At_abstract1At_fvar fid v d hv,
      instantiate1At_abstract1At_fvar fid b (d + 1) hb]
  | .proj _ _ inn, d, h => by
    simp [VExpr.abstract1At, VExpr.instantiate1At,
      instantiate1At_abstract1At_fvar fid inn d h]
  | .mdata inn, d, h => by
    simp [VExpr.abstract1At, VExpr.instantiate1At,
      instantiate1At_abstract1At_fvar fid inn d h]

/-- `VExpr.instantiateRevClosed` with a list of `.fvar`s preserves `occursFVar fid = false`
    whenever `fid` is distinct from all fvars in the list. -/
theorem occursFVar_instantiateRevClosed_fvars (fid : VName) (fvs : List VExpr)
    (hfvs : ∀ x ∈ fvs, x.occursFVar fid = false) :
    ∀ (e : VExpr) (d : Nat), e.occursFVar fid = false →
      (VExpr.instantiateRevClosed fvs d e).occursFVar fid = false
  | .bvar idx, d, _ => by
    simp only [VExpr.instantiateRevClosed]
    split
    · rfl
    · split
      · exact hfvs _ (List.getElem_mem _)
      · rfl
  | .fvar _, _, h => h
  | .sort _, _, _ | .const _ _, _, _ | .litNat _ _ _, _, _ | .litStr _, _, _ => rfl
  | .app f a, d, h => by
    simp only [VExpr.occursFVar, Bool.or_eq_false_iff] at h
    simp [VExpr.instantiateRevClosed, VExpr.occursFVar,
      occursFVar_instantiateRevClosed_fvars fid fvs hfvs f d h.1,
      occursFVar_instantiateRevClosed_fvars fid fvs hfvs a d h.2]
  | .lam _ dm b _, d, h => by
    simp only [VExpr.occursFVar, Bool.or_eq_false_iff] at h
    simp [VExpr.instantiateRevClosed, VExpr.occursFVar,
      occursFVar_instantiateRevClosed_fvars fid fvs hfvs dm d h.1,
      occursFVar_instantiateRevClosed_fvars fid fvs hfvs b (d + 1) h.2]
  | .forallE _ dm b _, d, h => by
    simp only [VExpr.occursFVar, Bool.or_eq_false_iff] at h
    simp [VExpr.instantiateRevClosed, VExpr.occursFVar,
      occursFVar_instantiateRevClosed_fvars fid fvs hfvs dm d h.1,
      occursFVar_instantiateRevClosed_fvars fid fvs hfvs b (d + 1) h.2]
  | .letE _ t v b, d, h => by
    simp only [VExpr.occursFVar, Bool.or_eq_false_iff] at h
    simp [VExpr.instantiateRevClosed, VExpr.occursFVar,
      occursFVar_instantiateRevClosed_fvars fid fvs hfvs t d h.1.1,
      occursFVar_instantiateRevClosed_fvars fid fvs hfvs v d h.1.2,
      occursFVar_instantiateRevClosed_fvars fid fvs hfvs b (d + 1) h.2]
  | .proj _ _ inn, d, h => by
    simp [VExpr.instantiateRevClosed, VExpr.occursFVar,
      occursFVar_instantiateRevClosed_fvars fid fvs hfvs inn d h]
  | .mdata inn, d, h => by
    simp [VExpr.instantiateRevClosed, VExpr.occursFVar,
      occursFVar_instantiateRevClosed_fvars fid fvs hfvs inn d h]

/-- `wrapLet` occurrence lemma: if `(wrapLet lets body).occursFVar fid = false`, then
    every binder type/value and every tail `wrapLet (lets.drop k) body` avoids `fid`. -/
theorem occursFVar_wrapLet_drop (fid : VName) :
    ∀ (lets : List (VName × VExpr × VExpr)) (body : VExpr) (k : Nat),
      (wrapLet lets body).occursFVar fid = false →
      (wrapLet (lets.drop k) body).occursFVar fid = false
  | _, _, 0, h => h
  | [], _, _ + 1, h => h
  | (_, _, _) :: rest, body, k + 1, h => by
    simp only [wrapLet, VExpr.occursFVar, Bool.or_eq_false_iff] at h
    exact occursFVar_wrapLet_drop fid rest body k h.2

/-- Single step of `letE` spine typing from depth `k + 1` down to `k`. -/
theorem let_spine_step {env : VEnv} {lctx0 : VLctx} {base : Nat}
    {lets : List (VName × VExpr × VExpr)} {body res : VExpr} {k : Nat}
    (hk : k < lets.length)
    (hBnd : base + lets.length < 2 ^ 32)
    (hFreshRoot : ∀ id : VName, base < id.toNat → (wrapLet lets body).occursFVar id = false)
    (hResCl : res.looseBVarRange = 0)
    (hStep :
      let fid := UInt32.ofNat (base + 1 + k)
      let fvs := (List.range k).map (fun j => VExpr.fvar (UInt32.ofNat (base + 1 + j)))
      let tyI := VExpr.instantiateRevClosed fvs 0 (lets[k]'hk).2.1
      let valI := VExpr.instantiateRevClosed fvs 0 (lets[k]'hk).2.2
      VLctx.find? (letSpineLctx lctx0 base lets k) fid = none ∧
      (∃ u : VLevel, HasType env (letSpineLctx lctx0 base lets k) tyI (.sort u)) ∧
      HasType env (letSpineLctx lctx0 base lets k) valI tyI)
    (hBody :
      let fvs1 := (List.range (k + 1)).map (fun j => VExpr.fvar (UInt32.ofNat (base + 1 + j)))
      HasType env (letSpineLctx lctx0 base lets (k + 1))
        (VExpr.instantiateRevClosed fvs1 0 (wrapLet (lets.drop (k + 1)) body)) res) :
    let fid := UInt32.ofNat (base + 1 + k)
    let fvs := (List.range k).map (fun j => VExpr.fvar (UInt32.ofNat (base + 1 + j)))
    let valI := VExpr.instantiateRevClosed fvs 0 (lets[k]'hk).2.2
    HasType env (letSpineLctx lctx0 base lets k)
      (VExpr.instantiateRevClosed fvs 0 (wrapLet (lets.drop k) body))
      ((res.abstract1 fid).instantiate1 valI) := by
  dsimp only at hStep hBody ⊢
  obtain ⟨hFresh, ⟨u, hTySort⟩, hValTy⟩ := hStep
  let fid := UInt32.ofNat (base + 1 + k)
  let fvs := (List.range k).map (fun j => VExpr.fvar (UInt32.ofNat (base + 1 + j)))
  let entry := lets[k]'hk
  have hDrop : lets.drop k = entry :: lets.drop (k + 1) := List.drop_eq_getElem_cons hk
  rw [hDrop]; simp only [wrapLet, VExpr.instantiateRevClosed]
  have hfidNat : fid.toNat = base + 1 + k := ofNat_toNat_lt (by omega)
  have hfvsCl : ∀ x ∈ fvs, x.looseBVarRange = 0 := by
    intro x hx; simp only [fvs, List.mem_map, List.mem_range] at hx
    rcases hx with ⟨_, _, rfl⟩; rfl
  have hfvsNotFid : ∀ x ∈ fvs, x.occursFVar fid = false := by
    intro x hx; simp only [fvs, List.mem_map, List.mem_range] at hx
    rcases hx with ⟨j, hj, rfl⟩
    simp only [VExpr.occursFVar, beq_eq_false_iff_ne]
    intro heq
    have h1 := congrArg UInt32.toNat heq
    rw [ofNat_toNat_lt (by omega), hfidNat] at h1; omega
  have hDropNotFid : (wrapLet (lets.drop k) body).occursFVar fid = false :=
    occursFVar_wrapLet_drop fid lets body k (hFreshRoot fid (by omega))
  rw [hDrop] at hDropNotFid
  simp only [wrapLet, VExpr.occursFVar, Bool.or_eq_false_iff] at hDropNotFid
  have hTyNotFid : (VExpr.instantiateRevClosed fvs 0 entry.2.1).occursFVar fid = false :=
    occursFVar_instantiateRevClosed_fvars fid fvs hfvsNotFid entry.2.1 0 hDropNotFid.1.1
  have hValNotFid : (VExpr.instantiateRevClosed fvs 0 entry.2.2).occursFVar fid = false :=
    occursFVar_instantiateRevClosed_fvars fid fvs hfvsNotFid entry.2.2 0 hDropNotFid.1.2
  have hBdNotFid : (VExpr.instantiateRevClosed fvs 1 (wrapLet (lets.drop (k + 1)) body)).occursFVar fid = false :=
    occursFVar_instantiateRevClosed_fvars fid fvs hfvsNotFid _ 1 hDropNotFid.2
  have hSnoc :
      VExpr.instantiateRevClosed ((List.range (k + 1)).map (fun j => VExpr.fvar (UInt32.ofNat (base + 1 + j)))) 0
        (wrapLet (lets.drop (k + 1)) body) =
      (VExpr.instantiateRevClosed fvs 1 (wrapLet (lets.drop (k + 1)) body)).instantiate1 (.fvar fid) := by
    rw [List.range_succ, List.map_append, List.map_singleton]
    exact VExpr.instantiateRevClosed_snoc fvs (.fvar fid) hfvsCl rfl _ 0
  have hLctxEq : letSpineLctx lctx0 base lets (k + 1) =
      { fvarId := fid,
        type := VExpr.instantiateRevClosed fvs 0 entry.2.1,
        val? := some (VExpr.instantiateRevClosed fvs 0 entry.2.2) } ::
        letSpineLctx lctx0 base lets k := by
    simp only [letSpineLctx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some,
      fid, fvs, entry]
  rw [hSnoc, hLctxEq] at hBody
  have hAbsRound : (res.abstract1 fid).instantiate1 (.fvar fid) = res :=
    instantiate1At_abstract1At_fvar fid res 0 (by omega)
  rw [← hAbsRound] at hBody
  exact HasType.letE hTySort hValTy hFresh hTyNotFid hValNotFid hBdNotFid
    (occursFVar_abstract1At_self fid res 0) hBody

/-- Early-exit closure: when `res.containsFVar = false` and `res.looseBVarRange = 0`,
    peeling all remaining `k` let-binders leaves `res` unchanged! -/
theorem let_spine_early_exit {env : VEnv} {lctx0 : VLctx} {base : Nat}
    {lets : List (VName × VExpr × VExpr)} {body res : VExpr}
    (hBnd : base + lets.length < 2 ^ 32)
    (hFreshRoot : ∀ id : VName, base < id.toNat → (wrapLet lets body).occursFVar id = false)
    (hResCl : res.looseBVarRange = 0)
    (hNoFVar : res.containsFVar = false)
    (hSteps : ∀ (j : Nat) (hj : j < lets.length),
      let fid := UInt32.ofNat (base + 1 + j)
      let fvs := (List.range j).map (fun l => VExpr.fvar (UInt32.ofNat (base + 1 + l)))
      let tyI := VExpr.instantiateRevClosed fvs 0 (lets[j]'hj).2.1
      let valI := VExpr.instantiateRevClosed fvs 0 (lets[j]'hj).2.2
      VLctx.find? (letSpineLctx lctx0 base lets j) fid = none ∧
      (∃ u : VLevel, HasType env (letSpineLctx lctx0 base lets j) tyI (.sort u)) ∧
      HasType env (letSpineLctx lctx0 base lets j) valI tyI) :
    ∀ (k : Nat) (_hk : k ≤ lets.length),
      let fvs := (List.range k).map (fun j => VExpr.fvar (UInt32.ofNat (base + 1 + j)))
      HasType env (letSpineLctx lctx0 base lets k)
        (VExpr.instantiateRevClosed fvs 0 (wrapLet (lets.drop k) body)) res →
      HasType env lctx0 (wrapLet lets body) res
  | 0, _, h => by
    simp only [List.range_zero, List.map_nil, List.drop_zero, letSpineLctx,
      VExpr.instantiateRevClosed_nil] at h
    exact h
  | k + 1, hk, h => by
    have hkLt : k < lets.length := by omega
    have hStep := let_spine_step hkLt hBnd hFreshRoot hResCl (hSteps k hkLt) h
    dsimp only at hStep
    have hAbsId : ∀ (e : VExpr) (fid : VName) (d : Nat),
        e.occursFVar fid = false → e.abstract1At fid d = e := by
      intro e fid
      induction e with
      | bvar _ | sort _ | const _ _ | litNat _ _ _ | litStr _ => intro _ _; rfl
      | fvar id =>
        intro d ho; simp only [VExpr.occursFVar, beq_eq_false_iff_ne] at ho
        simp [VExpr.abstract1At, ho]
      | app f a ihf iha =>
        intro d ho; simp only [VExpr.occursFVar, Bool.or_eq_false_iff] at ho
        simp [VExpr.abstract1At, ihf d ho.1, iha d ho.2]
      | lam _ dm b _ ihd ihb =>
        intro d ho; simp only [VExpr.occursFVar, Bool.or_eq_false_iff] at ho
        simp [VExpr.abstract1At, ihd d ho.1, ihb (d + 1) ho.2]
      | forallE _ dm b _ ihd ihb =>
        intro d ho; simp only [VExpr.occursFVar, Bool.or_eq_false_iff] at ho
        simp [VExpr.abstract1At, ihd d ho.1, ihb (d + 1) ho.2]
      | letE _ t v b iht ihv ihb =>
        intro d ho; simp only [VExpr.occursFVar, Bool.or_eq_false_iff] at ho
        simp [VExpr.abstract1At, iht d ho.1.1, ihv d ho.1.2, ihb (d + 1) ho.2]
      | proj _ _ inn ihi =>
        intro d ho; simp [VExpr.abstract1At, ihi d ho]
      | mdata inn ihi =>
        intro d ho; simp [VExpr.abstract1At, ihi d ho]
    have hEq1 : res.abstract1 (UInt32.ofNat (base + 1 + k)) = res :=
      hAbsId res _ 0 (occursFVar_of_containsFVar_false _ res hNoFVar)
    have hEq2 : res.instantiate1 (VExpr.instantiateRevClosed
        ((List.range k).map (fun j => VExpr.fvar (UInt32.ofNat (base + 1 + j)))) 0 (lets[k]'hkLt).2.2) = res :=
      VExpr.instantiate1At_of_lbr_le _ res 0 (by omega)
    rw [hEq1, hEq2] at hStep
    exact let_spine_early_exit hBnd hFreshRoot hResCl hNoFVar hSteps k (by omega) hStep

-- =============================================================================
-- 2. Modular Callee Interface (`LetOps`) for `$chk_infer_let` (func 243)
-- =============================================================================

/-- Modular callee interface for `$chk_infer_let` (func 243):
    - Checker helpers (`chk_expr_*`, `r2_lctx_save`, `r2_lctx_restore`, `chk_lctx_cleanup`,
      `chk_inst_if_loose` -> `r2_inst_rev_closed` -> `SubstRec`, `chk_infer_sort` -> `ensure_sort`,
      `chk_require_def_eq_types`) are verified directly from their real Wasm32 bytecodes!
    - Arena/lctx constructors and recursive checker steps (`infer_type`, `whnf`, `is_def_eq_types`,
      `expr_abstract1`, `expr_instantiate1`) are provided cleanly here. -/
structure LetOps (env : ModuleEnv) (envV : VEnv) where
  hEnv80  : env FuncId.subst_next_epoch = some spec_80
  hEnv118 : env FuncId.r2_lctx_save = some spec_118
  hEnv120 : env FuncId.r2_lctx_restore = some spec_120
  hEnv130 : env FuncId.r2_subst_bvar_leaf = some spec_130
  hEnv131 : env FuncId.r2_inst_rev_closed_rec = some spec_131
  hEnv132 : env FuncId.r2_inst_rev_closed = some spec_132
  hEnv206 : env FuncId.chk_expr_tag = some spec_206
  hEnv207 : env FuncId.chk_expr_a = some spec_207
  hEnv208 : env FuncId.chk_expr_b = some spec_208
  hEnv209 : env FuncId.chk_expr_c = some spec_209
  hEnv210 : env FuncId.chk_expr_d = some spec_210
  hEnv211 : env FuncId.chk_expr_loose_bvar = some spec_211
  hEnv212 : env FuncId.chk_expr_flags = some spec_212
  hEnv226 : env FuncId.ensure_sort = some spec_226
  hEnv235 : env FuncId.chk_infer_sort = some spec_235
  hEnv236 : env FuncId.chk_inst_if_loose = some spec_236
  hEnv237 : env FuncId.chk_require_def_eq_types = some spec_237
  hEnv239 : env FuncId.chk_lctx_cleanup = some spec_239
  inv : ∀ {m g lctx}, ArenaValid m g envV lctx → Prop
  inv_wsB : ∀ {m m' : ByteMem} {g g' : Nat → UInt32} {lctx : VLctx} (A : ArenaValid m g envV lctx)
    (hsz : m'.sizeBytes = m.sizeBytes) (hg : ∀ k, k ≠ 10 → g' k = g k)
    (hmem : ∀ x : UInt32, (x.toNat < 0x3B000000 ∨ 0x3C000000 ≤ x.toNat) → m'.read8 x = m.read8 x),
    inv A → inv (Proofs.InferAppBinder.ArenaValid.of_workStackB_mod A hsz hg hmem)
  substCtor : ∀ (lctx : VLctx) (_m0 : ByteMem) (_g0 : Nat → UInt32) (roBase : UInt32) (roLen : Nat),
    SubstCtorContract env envV lctx roBase roLen
  substCtor_init : ∀ {m g lctx} (A : ArenaValid m g envV lctx) (roBase : UInt32) (roLen : Nat),
    inv A → (substCtor lctx m g roBase roLen).inv A
  substCtor_out : ∀ {m0 g0 m1 g1 lctx} (A1 : ArenaValid m1 g1 envV lctx) (roBase : UInt32) (roLen : Nat),
    (substCtor lctx m0 g0 roBase roLen).inv A1 →
    inv A1 ∧ workStackBAgree m0 m1 ∧ g1 6 = g0 6 ∧ g1 10 = g0 10 ∧ g1 41 = g0 41
  freshEpoch : ∀ {m g lctx} (A : ArenaValid m g envV lctx), inv A →
    ∀ s : Nat, s < 4096 →
      m.read32 ((0x38000000 : UInt32) + UInt32.ofNat (s * 16) + 12) ≠ nextEpochVal (g 21)
  setError_pwp : ∀ (m : ByteMem) (g : Nat → UInt32) (a b c : UInt32),
    ∃ spec body, env FuncId.set_error = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
      spec.numParams = 3 ∧ spec.numResults = 0 ∧
      PWP env body.instrs ⟨initLocals [a, b, c], g, m, []⟩
        (fun cc st1 => (cc = .normal ∨ cc = .ret) → st1.stack = [] ∧ st1.mem.sizeBytes = m.sizeBytes)
  r2CtxGet_pwp : ∀ (m : ByteMem) (g : Nat → UInt32),
    ∃ spec body, env FuncId.r2_ctx_get = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
      spec.numParams = 0 ∧ spec.numResults = 1 ∧
      PWP env body.instrs ⟨initLocals [], g, m, []⟩
        (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
          st1.mem = m ∧ st1.globals = g)
  lctxPushLet_pwp : ∀ {m g lctx} (A : ArenaValid m g envV lctx), inv A →
    ∀ (nm ty val bi : UInt32), A.exprValid ty → A.exprValid val →
      ∃ spec body, env FuncId.r2_lctx_push = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
        spec.numParams = 4 ∧ spec.numResults = 1 ∧
        PWP env body.instrs ⟨initLocals [nm, ty, val, bi], g, m, []⟩
          (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
            st1.mem.sizeBytes = m.sizeBytes ∧ workStackBAgree m st1.mem ∧
            st1.globals 10 = g 10 ∧ st1.globals 41 = g 41 ∧
            (r ≠ 0 →
              r = g 6 + 1 ∧ st1.globals 6 = r ∧ (g 6).toNat + 1 < 2 ^ 32 ∧
              VLctx.find? lctx r = none ∧
              ∃ A1 : ArenaValid st1.mem st1.globals envV
                ({ fvarId := r, type := A.denoteExpr ty, val? := some (A.denoteExpr val) } :: lctx),
                ArenaMono A A1 ∧ inv A1))
  mkFVar_pwp : ∀ {m g lctx} (A : ArenaValid m g envV lctx), inv A → ∀ (fid : UInt32),
    ∃ spec body, env FuncId.expr_mk_fvar = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
      spec.numParams = 1 ∧ spec.numResults = 1 ∧
      PWP env body.instrs ⟨initLocals [fid], g, m, []⟩
        (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
          st1.mem.sizeBytes = m.sizeBytes ∧ workStackBAgree m st1.mem ∧
          st1.globals 6 = g 6 ∧ st1.globals 10 = g 10 ∧ st1.globals 41 = g 41 ∧
          ∃ A1 : ArenaValid st1.mem st1.globals envV lctx,
            ArenaMono A A1 ∧ inv A1 ∧ A1.exprValid r ∧ A1.denoteExpr r = .fvar fid)
  abstract1_pwp : ∀ {m g lctx} (A : ArenaValid m g envV lctx), inv A →
    ∀ (e fid : UInt32), A.exprValid e →
      ∃ spec body, env FuncId.expr_abstract1 = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
        spec.numParams = 2 ∧ spec.numResults = 1 ∧
        PWP env body.instrs ⟨initLocals [e, fid], g, m, []⟩
          (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
            st1.mem.sizeBytes = m.sizeBytes ∧ workStackBAgree m st1.mem ∧
            st1.globals 6 = g 6 ∧ st1.globals 10 = g 10 ∧ st1.globals 41 = g 41 ∧
            ∃ A1 : ArenaValid st1.mem st1.globals envV lctx,
              ArenaMono A A1 ∧ inv A1 ∧ A1.exprValid r ∧
              A1.denoteExpr r = (A.denoteExpr e).abstract1 fid)
  instantiate1_pwp : ∀ {m g lctx} (A : ArenaValid m g envV lctx), inv A →
    ∀ (e val : UInt32), A.exprValid e → A.exprValid val →
      ∃ spec body, env FuncId.expr_instantiate1 = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
        spec.numParams = 2 ∧ spec.numResults = 1 ∧
        PWP env body.instrs ⟨initLocals [e, val], g, m, []⟩
          (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
            st1.mem.sizeBytes = m.sizeBytes ∧ workStackBAgree m st1.mem ∧
            st1.globals 6 = g 6 ∧ st1.globals 10 = g 10 ∧ st1.globals 41 = g 41 ∧
            ∃ A1 : ArenaValid st1.mem st1.globals envV lctx,
              ArenaMono A A1 ∧ inv A1 ∧ A1.exprValid r ∧
              A1.denoteExpr r = (A.denoteExpr e).instantiate1 (A.denoteExpr val))
  infer_pwp : ∀ {m g lctx} (A : ArenaValid m g envV lctx), inv A →
    ∀ (e : UInt32), A.exprValid e →
      ∃ spec body, env FuncId.infer_type = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
        spec.numParams = 1 ∧ spec.numResults = 1 ∧
        PWP env body.instrs ⟨initLocals [e], g, m, []⟩
          (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
            st1.mem.sizeBytes = m.sizeBytes ∧ workStackBAgree m st1.mem ∧
            st1.globals 6 = g 6 ∧ st1.globals 10 = g 10 ∧ st1.globals 41 = g 41 ∧
            (r ≠ 0 → ∃ A1 : ArenaValid st1.mem st1.globals envV lctx,
              ArenaMono A A1 ∧ inv A1 ∧ A1.exprValid r ∧ (A1.denoteExpr r).looseBVarRange = 0 ∧
              HasType envV lctx (A.denoteExpr e) (A1.denoteExpr r)))
  whnf_pwp : ∀ {m g lctx} (A : ArenaValid m g envV lctx), inv A →
    ∀ (e : UInt32), A.exprValid e →
      ∃ spec body, env FuncId.whnf = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
        spec.numParams = 1 ∧ spec.numResults = 1 ∧
        PWP env body.instrs ⟨initLocals [e], g, m, []⟩
          (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
            st1.mem.sizeBytes = m.sizeBytes ∧ workStackBAgree m st1.mem ∧
            st1.globals 6 = g 6 ∧ st1.globals 10 = g 10 ∧ st1.globals 41 = g 41 ∧
            (r ≠ 0 → ∃ A1 : ArenaValid st1.mem st1.globals envV lctx,
              ArenaMono A A1 ∧ inv A1 ∧ A1.exprValid r ∧
              IsDefEq envV lctx (A.denoteExpr e) (A1.denoteExpr r)))
  defEqTypes_pwp : ∀ {m g lctx} (A : ArenaValid m g envV lctx), inv A →
    ∀ (t1 t2 : UInt32), A.exprValid t1 → A.exprValid t2 →
      ∃ spec body, env FuncId.is_def_eq_types = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
        spec.numParams = 2 ∧ spec.numResults = 1 ∧
        PWP env body.instrs ⟨initLocals [t1, t2], g, m, []⟩
          (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
            st1.mem.sizeBytes = m.sizeBytes ∧ workStackBAgree m st1.mem ∧
            st1.globals 6 = g 6 ∧ st1.globals 10 = g 10 ∧ st1.globals 41 = g 41 ∧
            ∃ A1 : ArenaValid st1.mem st1.globals envV lctx,
              ArenaMono A A1 ∧ inv A1 ∧
              (r ≠ 0 → IsDefEq envV lctx (A.denoteExpr t1) (A.denoteExpr t2)))
  lctxRestore_arena : ∀ {m g lctx0 lctxExt} (Aext : ArenaValid m g envV lctxExt) (m' : ByteMem)
    (lctxBase : UInt32),
    m'.sizeBytes = m.sizeBytes →
    (∀ x : UInt32, (x.toNat < 0x2C ∨ 0x38 ≤ x.toNat) → m'.read8 x = m.read8 x) →
    (∀ id : UInt32, id ≠ 0 → id ≤ lctxBase → VLctx.find? lctx0 id = VLctx.find? lctxExt id) →
    lctxBase.toNat ≤ Kernel.lctxMaxEntries →
    ∃ A0 : ArenaValid m' (setAt g 6 lctxBase) envV lctx0,
      A0.exprValid = Aext.exprValid ∧ A0.denoteExpr = Aext.denoteExpr ∧
      A0.lvlValid = Aext.lvlValid ∧ A0.denoteLevel = Aext.denoteLevel ∧
      inv A0

/-- `letSpineLctx` agrees with `lctx0` on all old fvar IDs `id ≤ base`. -/
theorem letSpineLctx_find_old (lctx0 : VLctx) (base : Nat) (lets : List (VName × VExpr × VExpr)) :
    ∀ (k : Nat), base + k < 2 ^ 32 →
      ∀ (id : UInt32), id.toNat ≤ base →
        VLctx.find? (letSpineLctx lctx0 base lets k) id = VLctx.find? lctx0 id
  | 0, _, _, _ => rfl
  | k + 1, hbnd, id, hle => by
    simp only [letSpineLctx, VLctx.find?, List.find?_cons]
    have hne : (UInt32.ofNat (base + 1 + k) == id) = false := by
      apply beq_eq_false_iff_ne.mpr; intro heq
      have h1 := congrArg UInt32.toNat heq
      rw [ofNat_toNat_lt (by omega)] at h1; omega
    rw [hne]
    exact letSpineLctx_find_old lctx0 base lets k (by omega) id hle

end Proofs.CoreDttSound
