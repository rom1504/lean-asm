import Proofs.CoreDttSound.LetTyping
import Proofs.InferAppBinder.BinderDownHelpers

/-!
  `Proofs.CoreDttSound.LetLoops` — Helper PWP Lemmas (`$cnt_lp`, `$chk_infer_sort`,
  `$chk_require_def_eq_types`) for `$chk_infer_let` (func 243).
-/

namespace Proofs.CoreDttSound

open Wasm Spec Generated.All Generated.Vertical Generated.Decoded
open Wasm.Hoare (StatePred CtrlPred)
open Wasm.VCG hiding takeResults_one_eq
open Proofs.VerticalCore Proofs.SubstRec Proofs.SubstAbstract Proofs.InferAppBinder

private theorem nat_le_max_or {a b c : Nat} (h : a ≤ Nat.max b c) : a ≤ b ∨ a ≤ c := by
  simp only [Nat.max_def] at h
  split at h
  · exact Or.inr h
  · exact Or.inl h

private theorem nat_le_max_l (a b : Nat) : a ≤ Nat.max a b := by
  simp only [Nat.max_def]; split <;> omega

private theorem nat_le_max_r (a b : Nat) : b ≤ Nat.max a b := by
  simp only [Nat.max_def]; split <;> omega

private theorem nat_max_le_mpr {a b c : Nat} (h1 : a ≤ c) (h2 : b ≤ c) : Nat.max a b ≤ c := by
  simp only [Nat.max_def]; split <;> omega

/-- `instantiateRevClosed` with closed args lowers `looseBVarRange` by `args.length`. -/
theorem lbr_instantiateRevClosed_le (args : List VExpr)
    (hCl : ∀ x ∈ args, x.looseBVarRange = 0) :
    ∀ (e : VExpr) (d : Nat),
      (VExpr.instantiateRevClosed args d e).looseBVarRange ≤ Nat.max d (e.looseBVarRange - args.length)
  | .bvar idx, d => by
    simp only [VExpr.instantiateRevClosed, VExpr.looseBVarRange]
    by_cases hlt : idx < d
    · simp only [hlt, ↓reduceIte, VExpr.looseBVarRange]; have := nat_le_max_l d (idx + 1 - args.length); omega
    · simp only [hlt, ↓reduceIte]
      by_cases hk : idx - d < args.length
      · simp only [hk, ↓reduceDIte, hCl _ (List.getElem_mem _)]; omega
      · simp only [hk, ↓reduceDIte, VExpr.looseBVarRange]; have := nat_le_max_r d (idx + 1 - args.length); omega
  | .fvar _, _ | .sort _, _ | .const _ _, _ | .litNat _ _ _, _ | .litStr _, _ => by
    simp [VExpr.instantiateRevClosed, VExpr.looseBVarRange]
  | .app f a, d => by
    have hf := lbr_instantiateRevClosed_le args hCl f d
    have ha := lbr_instantiateRevClosed_le args hCl a d
    simp only [VExpr.instantiateRevClosed, VExpr.looseBVarRange]
    have h1 := nat_le_max_l d (Nat.max f.looseBVarRange a.looseBVarRange - args.length)
    have h2 := nat_le_max_r d (Nat.max f.looseBVarRange a.looseBVarRange - args.length)
    have h3 := nat_le_max_l f.looseBVarRange a.looseBVarRange
    have h4 := nat_le_max_r f.looseBVarRange a.looseBVarRange
    refine nat_max_le_mpr ?_ ?_
    · rcases nat_le_max_or hf with h | h <;> omega
    · rcases nat_le_max_or ha with h | h <;> omega
  | .lam _ dm b _, d => by
    have hd := lbr_instantiateRevClosed_le args hCl dm d
    have hb := lbr_instantiateRevClosed_le args hCl b (d + 1)
    simp only [VExpr.instantiateRevClosed, VExpr.looseBVarRange]
    have h1 := nat_le_max_l d (Nat.max dm.looseBVarRange (b.looseBVarRange - 1) - args.length)
    have h2 := nat_le_max_r d (Nat.max dm.looseBVarRange (b.looseBVarRange - 1) - args.length)
    have h3 := nat_le_max_l dm.looseBVarRange (b.looseBVarRange - 1)
    have h4 := nat_le_max_r dm.looseBVarRange (b.looseBVarRange - 1)
    refine nat_max_le_mpr ?_ ?_
    · rcases nat_le_max_or hd with h | h <;> omega
    · rcases nat_le_max_or hb with h | h <;> omega
  | .forallE _ dm b _, d => by
    have hd := lbr_instantiateRevClosed_le args hCl dm d
    have hb := lbr_instantiateRevClosed_le args hCl b (d + 1)
    simp only [VExpr.instantiateRevClosed, VExpr.looseBVarRange]
    have h1 := nat_le_max_l d (Nat.max dm.looseBVarRange (b.looseBVarRange - 1) - args.length)
    have h2 := nat_le_max_r d (Nat.max dm.looseBVarRange (b.looseBVarRange - 1) - args.length)
    have h3 := nat_le_max_l dm.looseBVarRange (b.looseBVarRange - 1)
    have h4 := nat_le_max_r dm.looseBVarRange (b.looseBVarRange - 1)
    refine nat_max_le_mpr ?_ ?_
    · rcases nat_le_max_or hd with h | h <;> omega
    · rcases nat_le_max_or hb with h | h <;> omega
  | .letE _ t v b, d => by
    have ht := lbr_instantiateRevClosed_le args hCl t d
    have hv := lbr_instantiateRevClosed_le args hCl v d
    have hb := lbr_instantiateRevClosed_le args hCl b (d + 1)
    simp only [VExpr.instantiateRevClosed, VExpr.looseBVarRange]
    have h1 := nat_le_max_l d (Nat.max (Nat.max t.looseBVarRange v.looseBVarRange) (b.looseBVarRange - 1) - args.length)
    have h2 := nat_le_max_r d (Nat.max (Nat.max t.looseBVarRange v.looseBVarRange) (b.looseBVarRange - 1) - args.length)
    have h3 := nat_le_max_l (Nat.max t.looseBVarRange v.looseBVarRange) (b.looseBVarRange - 1)
    have h4 := nat_le_max_r (Nat.max t.looseBVarRange v.looseBVarRange) (b.looseBVarRange - 1)
    have h5 := nat_le_max_l t.looseBVarRange v.looseBVarRange
    have h6 := nat_le_max_r t.looseBVarRange v.looseBVarRange
    refine nat_max_le_mpr (nat_max_le_mpr ?_ ?_) ?_
    · rcases nat_le_max_or ht with h | h <;> omega
    · rcases nat_le_max_or hv with h | h <;> omega
    · rcases nat_le_max_or hb with h | h <;> omega
  | .proj _ _ inn, d => by
    have hi := lbr_instantiateRevClosed_le args hCl inn d
    simp only [VExpr.instantiateRevClosed, VExpr.looseBVarRange]; exact hi
  | .mdata inn, d => by
    have hi := lbr_instantiateRevClosed_le args hCl inn d
    simp only [VExpr.instantiateRevClosed, VExpr.looseBVarRange]; exact hi

/-- If `(wrapLet lets body).looseBVarRange ≤ d`, then `lets[j].2.2.looseBVarRange ≤ d + j`. -/
theorem lbr_wrapLet_val_le :
    ∀ (lets : List (VName × VExpr × VExpr)) (body : VExpr) (d : Nat),
      (wrapLet lets body).looseBVarRange ≤ d →
      ∀ (j : Nat) (hj : j < lets.length), (lets[j]'hj).2.2.looseBVarRange ≤ d + j
  | [], _, _, _, _, hj => by simp at hj
  | (_, _, _) :: rest, body, d, h, 0, _ => by
    simp only [wrapLet, VExpr.looseBVarRange, Nat.max_le] at h
    simp only [List.getElem_cons_zero, Nat.add_zero]; exact h.1.2
  | (_, _, _) :: rest, body, d, h, j + 1, hj => by
    simp only [wrapLet, VExpr.looseBVarRange, Nat.max_le] at h
    have ih := lbr_wrapLet_val_le rest body (d + 1) (by omega) j (by simpa using hj)
    simp only [List.getElem_cons_succ]; omega

theorem decode_spec_212 :
    Decode.decodeBody spec_212.rawBytes =
      some ⟨0, [.i32Const 109051932, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]⟩ := rfl

theorem lbr_abstract1At_le (fid : VName) :
    ∀ (e : VExpr) (d : Nat), (VExpr.abstract1At fid d e).looseBVarRange ≤ Nat.max e.looseBVarRange (d + 1)
  | .bvar idx, d => by simp only [VExpr.abstract1At, VExpr.looseBVarRange]; exact nat_le_max_l _ _
  | .fvar id, d => by
    simp only [VExpr.abstract1At]
    by_cases h : id = fid
    · simp only [h, ↓reduceIte, VExpr.looseBVarRange]; exact nat_le_max_r _ _
    · simp only [h, ↓reduceIte, VExpr.looseBVarRange]; omega
  | .sort _, _ | .const _ _, _ | .litNat _ _ _, _ | .litStr _, _ => by
    simp only [VExpr.abstract1At, VExpr.looseBVarRange]; omega
  | .app f a, d => by
    have hf := lbr_abstract1At_le fid f d; have ha := lbr_abstract1At_le fid a d
    simp only [VExpr.abstract1At, VExpr.looseBVarRange]
    have h1 := nat_le_max_l (Nat.max f.looseBVarRange a.looseBVarRange) (d + 1)
    have h2 := nat_le_max_r (Nat.max f.looseBVarRange a.looseBVarRange) (d + 1)
    have h3 := nat_le_max_l f.looseBVarRange a.looseBVarRange
    have h4 := nat_le_max_r f.looseBVarRange a.looseBVarRange
    refine nat_max_le_mpr ?_ ?_
    · rcases nat_le_max_or hf with h | h <;> omega
    · rcases nat_le_max_or ha with h | h <;> omega
  | .lam _ dm b _, d => by
    have hd := lbr_abstract1At_le fid dm d; have hb := lbr_abstract1At_le fid b (d + 1)
    simp only [VExpr.abstract1At, VExpr.looseBVarRange]
    have h1 := nat_le_max_l (Nat.max dm.looseBVarRange (b.looseBVarRange - 1)) (d + 1)
    have h2 := nat_le_max_r (Nat.max dm.looseBVarRange (b.looseBVarRange - 1)) (d + 1)
    have h3 := nat_le_max_l dm.looseBVarRange (b.looseBVarRange - 1)
    have h4 := nat_le_max_r dm.looseBVarRange (b.looseBVarRange - 1)
    refine nat_max_le_mpr ?_ ?_
    · rcases nat_le_max_or hd with h | h <;> omega
    · rcases nat_le_max_or hb with h | h <;> omega
  | .forallE _ dm b _, d => by
    have hd := lbr_abstract1At_le fid dm d; have hb := lbr_abstract1At_le fid b (d + 1)
    simp only [VExpr.abstract1At, VExpr.looseBVarRange]
    have h1 := nat_le_max_l (Nat.max dm.looseBVarRange (b.looseBVarRange - 1)) (d + 1)
    have h2 := nat_le_max_r (Nat.max dm.looseBVarRange (b.looseBVarRange - 1)) (d + 1)
    have h3 := nat_le_max_l dm.looseBVarRange (b.looseBVarRange - 1)
    have h4 := nat_le_max_r dm.looseBVarRange (b.looseBVarRange - 1)
    refine nat_max_le_mpr ?_ ?_
    · rcases nat_le_max_or hd with h | h <;> omega
    · rcases nat_le_max_or hb with h | h <;> omega
  | .letE _ t v b, d => by
    have ht := lbr_abstract1At_le fid t d; have hv := lbr_abstract1At_le fid v d
    have hb := lbr_abstract1At_le fid b (d + 1)
    simp only [VExpr.abstract1At, VExpr.looseBVarRange]
    have h1 := nat_le_max_l (Nat.max (Nat.max t.looseBVarRange v.looseBVarRange) (b.looseBVarRange - 1)) (d + 1)
    have h2 := nat_le_max_r (Nat.max (Nat.max t.looseBVarRange v.looseBVarRange) (b.looseBVarRange - 1)) (d + 1)
    have h3 := nat_le_max_l (Nat.max t.looseBVarRange v.looseBVarRange) (b.looseBVarRange - 1)
    have h4 := nat_le_max_r (Nat.max t.looseBVarRange v.looseBVarRange) (b.looseBVarRange - 1)
    have h5 := nat_le_max_l t.looseBVarRange v.looseBVarRange
    have h6 := nat_le_max_r t.looseBVarRange v.looseBVarRange
    refine nat_max_le_mpr (nat_max_le_mpr ?_ ?_) ?_
    · rcases nat_le_max_or ht with h | h <;> omega
    · rcases nat_le_max_or hv with h | h <;> omega
    · rcases nat_le_max_or hb with h | h <;> omega
  | .proj _ _ inn, d => by
    have hi := lbr_abstract1At_le fid inn d
    simp only [VExpr.abstract1At, VExpr.looseBVarRange]; exact hi
  | .mdata inn, d => by
    have hi := lbr_abstract1At_le fid inn d
    simp only [VExpr.abstract1At, VExpr.looseBVarRange]; exact hi

theorem lbr_instantiate1At_le (val : VExpr) (hval : val.looseBVarRange = 0) :
    ∀ (e : VExpr) (d : Nat), (VExpr.instantiate1At val d e).looseBVarRange ≤ Nat.max d (e.looseBVarRange - 1)
  | .bvar idx, d => by
    simp only [VExpr.instantiate1At, VExpr.looseBVarRange]
    by_cases hlt : idx < d
    · simp only [hlt, ↓reduceIte, VExpr.looseBVarRange]; have := nat_le_max_l d (idx + 1 - 1); omega
    · by_cases heq : idx = d
      · subst heq; simp only [Nat.lt_irrefl, ↓reduceIte, VExpr.liftBVars_of_lbr_le idx val 0 (by omega), hval]; omega
      · simp only [hlt, heq, ↓reduceIte, VExpr.looseBVarRange]; have := nat_le_max_r d (idx + 1 - 1); omega
  | .fvar _, _ | .sort _, _ | .const _ _, _ | .litNat _ _ _, _ | .litStr _, _ => by
    simp only [VExpr.instantiate1At, VExpr.looseBVarRange]; omega
  | .app f a, d => by
    have hf := lbr_instantiate1At_le val hval f d; have ha := lbr_instantiate1At_le val hval a d
    simp only [VExpr.instantiate1At, VExpr.looseBVarRange]
    have h1 := nat_le_max_l d (Nat.max f.looseBVarRange a.looseBVarRange - 1)
    have h2 := nat_le_max_r d (Nat.max f.looseBVarRange a.looseBVarRange - 1)
    have h3 := nat_le_max_l f.looseBVarRange a.looseBVarRange
    have h4 := nat_le_max_r f.looseBVarRange a.looseBVarRange
    refine nat_max_le_mpr ?_ ?_
    · rcases nat_le_max_or hf with h | h <;> omega
    · rcases nat_le_max_or ha with h | h <;> omega
  | .lam _ dm b _, d => by
    have hd := lbr_instantiate1At_le val hval dm d; have hb := lbr_instantiate1At_le val hval b (d + 1)
    simp only [VExpr.instantiate1At, VExpr.looseBVarRange]
    have h1 := nat_le_max_l d (Nat.max dm.looseBVarRange (b.looseBVarRange - 1) - 1)
    have h2 := nat_le_max_r d (Nat.max dm.looseBVarRange (b.looseBVarRange - 1) - 1)
    have h3 := nat_le_max_l dm.looseBVarRange (b.looseBVarRange - 1)
    have h4 := nat_le_max_r dm.looseBVarRange (b.looseBVarRange - 1)
    refine nat_max_le_mpr ?_ ?_
    · rcases nat_le_max_or hd with h | h <;> omega
    · rcases nat_le_max_or hb with h | h <;> omega
  | .forallE _ dm b _, d => by
    have hd := lbr_instantiate1At_le val hval dm d; have hb := lbr_instantiate1At_le val hval b (d + 1)
    simp only [VExpr.instantiate1At, VExpr.looseBVarRange]
    have h1 := nat_le_max_l d (Nat.max dm.looseBVarRange (b.looseBVarRange - 1) - 1)
    have h2 := nat_le_max_r d (Nat.max dm.looseBVarRange (b.looseBVarRange - 1) - 1)
    have h3 := nat_le_max_l dm.looseBVarRange (b.looseBVarRange - 1)
    have h4 := nat_le_max_r dm.looseBVarRange (b.looseBVarRange - 1)
    refine nat_max_le_mpr ?_ ?_
    · rcases nat_le_max_or hd with h | h <;> omega
    · rcases nat_le_max_or hb with h | h <;> omega
  | .letE _ t v b, d => by
    have ht := lbr_instantiate1At_le val hval t d; have hv := lbr_instantiate1At_le val hval v d
    have hb := lbr_instantiate1At_le val hval b (d + 1)
    simp only [VExpr.instantiate1At, VExpr.looseBVarRange]
    have h1 := nat_le_max_l d (Nat.max (Nat.max t.looseBVarRange v.looseBVarRange) (b.looseBVarRange - 1) - 1)
    have h2 := nat_le_max_r d (Nat.max (Nat.max t.looseBVarRange v.looseBVarRange) (b.looseBVarRange - 1) - 1)
    have h3 := nat_le_max_l (Nat.max t.looseBVarRange v.looseBVarRange) (b.looseBVarRange - 1)
    have h4 := nat_le_max_r (Nat.max t.looseBVarRange v.looseBVarRange) (b.looseBVarRange - 1)
    have h5 := nat_le_max_l t.looseBVarRange v.looseBVarRange
    have h6 := nat_le_max_r t.looseBVarRange v.looseBVarRange
    refine nat_max_le_mpr (nat_max_le_mpr ?_ ?_) ?_
    · rcases nat_le_max_or ht with h | h <;> omega
    · rcases nat_le_max_or hv with h | h <;> omega
    · rcases nat_le_max_or hb with h | h <;> omega
  | .proj _ _ inn, d => by
    have hi := lbr_instantiate1At_le val hval inn d
    simp only [VExpr.instantiate1At, VExpr.looseBVarRange]; exact hi
  | .mdata inn, d => by
    have hi := lbr_instantiate1At_le val hval inn d
    simp only [VExpr.instantiate1At, VExpr.looseBVarRange]; exact hi

theorem lbr_inst_abs_zero {res val : VExpr} {fid : VName}
    (hres : res.looseBVarRange = 0) (hval : val.looseBVarRange = 0) :
    ((res.abstract1 fid).instantiate1 val).looseBVarRange = 0 := by
  have h1 := lbr_abstract1At_le fid res 0
  have h2 := lbr_instantiate1At_le val hval (VExpr.abstract1At fid 0 res) 0
  rw [hres] at h1
  change (VExpr.instantiate1At val 0 (VExpr.abstract1At fid 0 res)).looseBVarRange = 0
  have h1' : (VExpr.abstract1At fid 0 res).looseBVarRange ≤ 1 := by
    rcases nat_le_max_or h1 with h | h <;> omega
  rcases nat_le_max_or h2 with h | h <;> omega

-- =============================================================================
-- 2. Sub-Loop PWP Lemmas (`$cnt_lp`, `$down`, `$up`)
-- =============================================================================

/-- Count loop (`$cnt_lp`) of `$chk_infer_let`: decomposes `root` into `wrapLet lets bodyExpr`. -/
theorem let_count_loop_pwp {env : ModuleEnv} {envV : VEnv} {lctx : VLctx}
    (O : LetOps env envV) {m g} (A : ArenaValid m g envV lctx)
    (loc : Nat → UInt32) (root : UInt32)
    (hl4 : loc 4 = root) (hl5 : loc 5 = 0)
    (hRootV : A.exprValid root) (hSz : sizeOf (A.denoteExpr root) < 2 ^ 28)
    {tail : List Instr} {Q : CtrlPred}
    (hCont : ∀ (loc' : Nat → UInt32) (lets : List (VName × VExpr × VExpr)) (bodyExpr : VExpr),
      (∀ k, k ≠ 4 → k ≠ 5 → loc' k = loc k) →
      lets.length = (loc' 5).toNat →
      (loc' 5).toNat ≤ sizeOf (A.denoteExpr root) →
      A.denoteExpr root = wrapLet lets bodyExpr →
      PWP env tail ⟨loc', g, m, []⟩ Q) :
    PWP env
      (.block .empty
        [.loop .empty
          [.localGet 4, .call FuncId.chk_expr_tag, .i32Const 7, .i32Ne, .brIf 1,
           .localGet 5, .i32Const 1, .i32Add, .localSet 5,
           .localGet 4, .call FuncId.chk_expr_d, .localSet 4, .br 0]] :: tail)
      ⟨loc, g, m, []⟩ Q := by
  let Inv : StatePred := fun s =>
    s.mem = m ∧ s.globals = g ∧ s.stack = [] ∧
    (∀ k, k ≠ 4 → k ≠ 5 → s.locals k = loc k) ∧
    A.exprValid (s.locals 4) ∧
    (s.locals 5).toNat + sizeOf (A.denoteExpr (s.locals 4)) ≤ sizeOf (A.denoteExpr root) ∧
    ∃ lets : List (VName × VExpr × VExpr),
      lets.length = (s.locals 5).toNat ∧
      A.denoteExpr root = wrapLet lets (A.denoteExpr (s.locals 4))
  apply pwp_block
  refine pwp_loop Inv ?_ ?_
  · refine ⟨rfl, rfl, rfl, fun _ _ _ => rfl, by dsimp only; rw [hl4]; exact hRootV,
      by dsimp only; rw [hl4, hl5]; simp, [], by dsimp only; rw [hl5]; rfl, by dsimp only; rw [hl4]; rfl⟩
  · intro s ⟨hm, hg, hstk, hloc, hcurV, hszLe, lets, hlen, hwrap⟩
    rcases s with ⟨sloc, sglob, smem, sstk⟩
    dsimp only at hm hg hstk hloc hcurV hszLe hlen hwrap
    subst hm hg hstk
    apply pwp_localGet
    refine pwp_call O.hEnv206 decode_spec_206 rfl ?_
    refine exprField_pwp A hcurV 0 (by decide) ?_
    intro _ res1 htr1
    simp only [spec_206, takeResults, Option.some.injEq] at htr1; rw [← htr1]
    simp only [List.cons_append, List.nil_append]
    have hns := A.expr_node_spec (sloc 4) hcurV
    have hrTagEq : smem.read32 (exprAddr (sloc 4) + 0) = (A.denoteExpr (sloc 4)).tag := by
      rw [UInt32.add_zero]; exact A.expr_tag_eq (sloc 4) hcurV
    apply pwp_i32Const; apply pwp_i32Ne
    apply pwp_brIf
    · intro _
      exact hCont sloc lets (A.denoteExpr (sloc 4)) hloc hlen (by omega) hwrap
    · intro hEq7
      have hTag7 : (A.denoteExpr (sloc 4)).tag = 7 := by
        rw [hrTagEq] at hEq7; simp [Wasm.boolToU32] at hEq7; exact hEq7
      cases hcurD : A.denoteExpr (sloc 4) with
      | letE nm ty val bd =>
        rw [hcurD] at hns hszLe hwrap
        obtain ⟨_, _, _, _, _, _, hdV, hdD⟩ := hns
        have hSzBd : sizeOf bd < sizeOf (VExpr.letE nm ty val bd) := by simp; omega
        apply pwp_localGet; apply pwp_i32Const; apply pwp_i32Add; apply pwp_localSet
        apply pwp_localGet
        refine pwp_call O.hEnv210 decode_spec_210 rfl ?_
        simp only [setAt, show (4 == 5) = false by decide, Bool.false_eq_true, ↓reduceIte, List.nil_append]
        refine exprField_pwp A hcurV 16 (by decide) ?_
        intro _ res2 htr2
        simp only [spec_210, takeResults, Option.some.injEq] at htr2; rw [← htr2]
        simp only [List.cons_append, List.nil_append]
        apply pwp_localSet; apply pwp_br
        have hAddNat : (sloc 5 + 1).toNat = (sloc 5).toNat + 1 := by
          rw [UInt32.toNat_add]; have : (1 : UInt32).toNat = 1 := rfl; omega
        have hWrapApp : ∀ (ls : List (VName × VExpr × VExpr)) (e0 : VExpr),
            wrapLet (ls ++ [(nm, ty, val)]) e0 = wrapLet ls (.letE nm ty val e0) := by
          intro ls e0; induction ls with
          | nil => rfl
          | cons hd tl ih => simp [wrapLet, ih]
        refine ⟨rfl, rfl, rfl, fun k hk4 hk5 => by simp [setAt, hk4, hk5, hloc k hk4 hk5],
          by simp [setAt]; exact hdV,
          by simp [setAt, hdD, hAddNat]; omega,
          lets ++ [(nm, ty, val)], by simp [setAt, hlen, hAddNat],
          by simp [setAt, hdD, hWrapApp, hwrap]⟩
      | bvar _ | fvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _
      | litNat _ _ _ | litStr _ | proj _ _ _ | mdata _ =>
        rw [hcurD] at hTag7; cases hTag7

/-- Wrapper for `$chk_infer_sort` (func 235) using `LetOps`. -/
theorem let_infer_sort_pwp {env : ModuleEnv} {envV : VEnv} {lctx : VLctx}
    (O : LetOps env envV) {m g} (A : ArenaValid m g envV lctx) (hInv : O.inv A)
    (e : UInt32) (heV : A.exprValid e) :
    PWP env chkInferSortInstrs ⟨initLocals [e], g, m, []⟩
      (fun c st' => (c = .normal ∨ c = .ret) →
        ∀ lvl, takeResults 1 st'.stack = some [lvl] →
          Kernel.memSizeBytes ≤ st'.mem.sizeBytes ∧
          (toInt32 lvl ≥ 0 →
            workStackBAgree m st'.mem ∧
            st'.globals 6 = g 6 ∧ st'.globals 10 = g 10 ∧ st'.globals 41 = g 41 ∧
            ∃ A' : ArenaValid st'.mem st'.globals envV lctx,
              ArenaMono A A' ∧ O.inv A' ∧ A'.lvlValid lvl ∧
              HasType envV lctx (A.denoteExpr e) (.sort (A'.denoteLevel lvl)))) := by
  have hNeg1 : ¬ toInt32 (4294967295 : UInt32) ≥ 0 := by decide
  obtain ⟨spI, bI, hEI, hDI, hPI, hRI, hInf⟩ := O.infer_pwp A hInv e heV
  unfold chkInferSortInstrs
  apply pwp_localGet
  refine pwp_call hEI hDI (by rw [hPI]; rfl) ?_
  simp only [List.nil_append, List.cons_append, Wasm.VCG.initLocals_zero]
  refine hInf.weaken ?_
  intro c1 st1 h1 hok1 res1 htr1
  rw [hRI] at htr1; obtain ⟨t, rfl⟩ := takeResults_one_eq htr1
  obtain ⟨hsz1, hws1, hg6_1, hg10_1, hg41_1, hInfOk⟩ := h1 hok1 t htr1
  simp only [List.cons_append, List.nil_append]
  apply pwp_localSet; apply pwp_localGet; apply pwp_i32Eqz
  apply pwp_ifElse
  · intro _; apply pwp_i32Const; apply pwp_ret
    intro _ lvl htr; simp [takeResults] at htr; subst htr
    exact ⟨by rw [hsz1]; exact A.mem_size, fun h => absurd h hNeg1⟩
  · intro htNe
    have htNe0 : t ≠ 0 := by
      simp only [setAt, beq_self_eq_true, ↓reduceIte, Wasm.boolToU32] at htNe
      intro h; subst h; simp at htNe
    obtain ⟨A1, hExt1, hInv1, htV1, _, hHasTy⟩ := hInfOk htNe0
    apply pwp_nil; apply pwp_localGet
    refine pwp_call O.hEnv226 decode_spec_226 rfl ?_
    simp only [setAt, beq_self_eq_true, ↓reduceIte, List.nil_append]
    -- Inline `$ensure_sort` on `t`
    unfold ensureSortInstrs
    apply pwp_localGet; apply pwp_i32Eqz
    apply pwp_ifElse
    · intro h0; simp [Wasm.VCG.initLocals_zero, Wasm.boolToU32, htNe0] at h0
    · intro _; apply pwp_nil; apply pwp_localGet
      obtain ⟨spW, bW, hEW, hDW, hPW, hRW, hWhnf⟩ := O.whnf_pwp A1 hInv1 t htV1
      refine pwp_call hEW hDW (by rw [hPW]; rfl) ?_
      simp only [List.nil_append, List.cons_append, Wasm.VCG.initLocals_zero]
      refine hWhnf.weaken ?_
      intro c2 st2 h2 hok2 res2 htr2
      rw [hRW] at htr2; obtain ⟨w, rfl⟩ := takeResults_one_eq htr2
      obtain ⟨hsz2, hws2, hg6_2, hg10_2, hg41_2, hWhnfOk⟩ := h2 hok2 w htr2
      simp only [List.cons_append, List.nil_append]
      apply pwp_localSet; apply pwp_localGet; apply pwp_i32Eqz
      apply pwp_ifElse
      · intro _
        obtain ⟨spE, bE, hEE, hDE, hPE, hRE, hErr⟩ := O.setError_pwp st2.mem st2.globals 5 t 0
        apply pwp_i32Const; apply pwp_localGet; apply pwp_i32Const
        refine pwp_call hEE hDE (by rw [hPE]; rfl) ?_
        simp only [setAt, show (0 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte,
          Wasm.VCG.initLocals_zero, List.nil_append, List.cons_append]
        refine hErr.weaken ?_
        intro _ stE hE hokE resE htrE
        rw [hRE] at htrE; obtain ⟨hstkE, hszE⟩ := hE hokE
        rw [hstkE] at htrE; simp [takeResults] at htrE; subst htrE
        apply pwp_i32Const; apply pwp_ret
        intro _ resF htrF
        simp only [spec_226, takeResults, Option.some.injEq] at htrF; rw [← htrF]
        apply pwp_nil
        intro _ lvl htr; simp [takeResults] at htr; subst htr
        exact ⟨by rw [hszE, hsz2, hsz1]; exact A.mem_size, fun h => absurd h hNeg1⟩
      · intro hwNe
        have hwNe0 : w ≠ 0 := by
          simp only [setAt, beq_self_eq_true, ↓reduceIte, Wasm.boolToU32] at hwNe
          intro h; subst h; simp at hwNe
        obtain ⟨A2, hExt2, hInv2, hwV2, hDefEq⟩ := hWhnfOk hwNe0
        apply pwp_nil; apply pwp_localGet
        refine pwp_call O.hEnv206 decode_spec_206 rfl ?_
        simp only [setAt, beq_self_eq_true, ↓reduceIte, List.nil_append]
        refine exprField_pwp A2 hwV2 0 (by decide) ?_
        intro _ resT htrT
        simp only [spec_206, takeResults, Option.some.injEq] at htrT; rw [← htrT]
        simp only [List.cons_append, List.nil_append]
        apply pwp_i32Const; apply pwp_i32Eq
        apply pwp_ifElse
        · intro hEq2
          have hns := A2.expr_node_spec w hwV2
          have hTag2 : (A2.denoteExpr w).tag = 2 := by
            simp only [Wasm.boolToU32, UInt32.add_zero] at hEq2
            rw [← A2.expr_tag_eq w hwV2]
            by_cases hne : st2.mem.read32 (exprAddr w) = 2
            · exact hne
            · simp [hne] at hEq2
          apply pwp_localGet
          refine pwp_call O.hEnv207 decode_spec_207 rfl ?_
          simp only [setAt, beq_self_eq_true, ↓reduceIte, List.nil_append]
          refine exprField_pwp A2 hwV2 4 (by decide) ?_
          intro _ resA htrA
          simp only [spec_207, takeResults, Option.some.injEq] at htrA; rw [← htrA]
          simp only [List.cons_append, List.nil_append]
          apply pwp_ret
          intro _ resF htrF
          simp only [spec_226, takeResults, Option.some.injEq] at htrF; rw [← htrF]
          apply pwp_nil
          intro _ lvl htr; simp [takeResults] at htr; subst htr
          refine ⟨A2.mem_size, fun _ => ⟨workStackBAgree_trans hws1 hws2,
            hg6_2.trans hg6_1, hg10_2.trans hg10_1, hg41_2.trans hg41_1,
            A2, ArenaMono.trans hExt1 hExt2, hInv2, ?_, ?_⟩⟩
          · cases hwD : A2.denoteExpr w with
            | sort u => rw [hwD] at hns; exact hns.2.1
            | bvar _ | fvar _ | const _ _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _
            | letE _ _ _ _ | litNat _ _ _ | litStr _ | proj _ _ _ | mdata _ =>
              rw [hwD] at hTag2; cases hTag2
          · cases hwD : A2.denoteExpr w with
            | sort u =>
              rw [hwD] at hns hDefEq
              rw [hns.2.2]
              exact HasType.conv hHasTy hDefEq (HasType.sort u)
            | bvar _ | fvar _ | const _ _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _
            | letE _ _ _ _ | litNat _ _ _ | litStr _ | proj _ _ _ | mdata _ =>
              rw [hwD] at hTag2; cases hTag2
        · intro _
          obtain ⟨spE, bE, hEE, hDE, hPE, hRE, hErr⟩ := O.setError_pwp st2.mem st2.globals 5 t w
          apply pwp_nil; apply pwp_i32Const; apply pwp_localGet; apply pwp_localGet
          refine pwp_call hEE hDE (by rw [hPE]; rfl) ?_
          simp only [setAt, show (0 == 1) = false by decide, Bool.false_eq_true, beq_self_eq_true,
            ↓reduceIte, Wasm.VCG.initLocals_zero, List.nil_append, List.cons_append]
          refine hErr.weaken ?_
          intro _ stE hE hokE resE htrE
          rw [hRE] at htrE; obtain ⟨hstkE, hszE⟩ := hE hokE
          rw [hstkE] at htrE; simp [takeResults] at htrE; subst htrE
          apply pwp_i32Const; apply pwp_nil
          intro _ resF htrF
          simp only [spec_226, takeResults, Option.some.injEq] at htrF; rw [← htrF]
          apply pwp_nil
          intro _ lvl htr; simp [takeResults] at htr; subst htr
          exact ⟨by rw [hszE]; exact A2.mem_size, fun h => absurd h hNeg1⟩

/-- Wrapper for `$chk_require_def_eq_types` (func 237) using `LetOps`. -/
theorem let_require_def_eq_pwp {env : ModuleEnv} {envV : VEnv} {lctx : VLctx}
    (O : LetOps env envV) {m g} (A : ArenaValid m g envV lctx) (hInv : O.inv A)
    (t1 t2 : UInt32) (ht1V : A.exprValid t1) (ht2V : A.exprValid t2) :
    PWP env chkRequireDefEqTypesInstrs ⟨initLocals [t1, t2], g, m, []⟩
      (fun c st' => (c = .normal ∨ c = .ret) →
        ∀ r, takeResults 1 st'.stack = some [r] →
          Kernel.memSizeBytes ≤ st'.mem.sizeBytes ∧
          (r ≠ 0 →
            workStackBAgree m st'.mem ∧
            st'.globals 6 = g 6 ∧ st'.globals 10 = g 10 ∧ st'.globals 41 = g 41 ∧
            ∃ A' : ArenaValid st'.mem st'.globals envV lctx,
              ArenaMono A A' ∧ O.inv A' ∧
              IsDefEq envV lctx (A.denoteExpr t1) (A.denoteExpr t2))) := by
  unfold chkRequireDefEqTypesInstrs
  apply pwp_localGet; apply pwp_localGet; apply pwp_i32Ne
  apply pwp_ifElse
  · intro _
    obtain ⟨spD, bD, hED, hDD, hPD, hRD, hDefEq⟩ := O.defEqTypes_pwp A hInv t1 t2 ht1V ht2V
    apply pwp_localGet; apply pwp_localGet
    refine pwp_call hED hDD (by rw [hPD]; rfl) ?_
    simp only [Wasm.VCG.initLocals_zero, Wasm.VCG.initLocals_one, List.nil_append, List.cons_append]
    refine hDefEq.weaken ?_
    intro c1 st1 h1 hok1 res1 htr1
    rw [hRD] at htr1; obtain ⟨rD, rfl⟩ := takeResults_one_eq htr1
    obtain ⟨hsz1, hws1, hg6_1, hg10_1, hg41_1, A1, hExt1, hInv1, hDEq⟩ := h1 hok1 rD htr1
    simp only [List.cons_append, List.nil_append]
    apply pwp_i32Eqz
    apply pwp_ifElse
    · intro _
      obtain ⟨spE, bE, hEE, hDE, hPE, hRE, hErr⟩ := O.setError_pwp st1.mem st1.globals 3 t1 t2
      apply pwp_i32Const; apply pwp_localGet; apply pwp_localGet
      refine pwp_call hEE hDE (by rw [hPE]; rfl) ?_
      simp only [Wasm.VCG.initLocals_zero, Wasm.VCG.initLocals_one, List.nil_append, List.cons_append]
      refine hErr.weaken ?_
      intro _ stE hE hokE resE htrE
      rw [hRE] at htrE; obtain ⟨hstkE, hszE⟩ := hE hokE
      rw [hstkE] at htrE; simp [takeResults] at htrE; subst htrE
      apply pwp_i32Const; apply pwp_ret
      intro _ r htr; simp [takeResults] at htr; subst htr
      exact ⟨by rw [hszE]; exact A1.mem_size, fun h => absurd rfl h⟩
    · intro hrNe
      have hrNe0 : rD ≠ 0 := by
        simp only [Wasm.boolToU32] at hrNe; intro h; subst h; simp at hrNe
      apply pwp_nil; apply pwp_nil; apply pwp_i32Const; apply pwp_nil
      intro _ r htr; simp [takeResults] at htr; subst htr
      exact ⟨A1.mem_size, fun _ => ⟨hws1, hg6_1, hg10_1, hg41_1, A1, hExt1, hInv1, hDEq hrNe0⟩⟩
  · intro hEq
    have htEq : t1 = t2 := by
      simp only [Wasm.VCG.initLocals_zero, Wasm.VCG.initLocals_one, Wasm.boolToU32] at hEq
      by_cases h : t1 = t2
      · exact h
      · have h1 : (t1 != t2) = true := bne_iff_ne.mpr h
        simp [h1] at hEq
    subst htEq
    apply pwp_nil; apply pwp_i32Const; apply pwp_nil
    intro _ r htr; simp [takeResults] at htr; subst htr
    exact ⟨A.mem_size, fun _ => ⟨workStackBAgree_refl m, rfl, rfl, rfl, A, ArenaMono.refl A, hInv,
      IsDefEq.refl _⟩⟩

end Proofs.CoreDttSound
