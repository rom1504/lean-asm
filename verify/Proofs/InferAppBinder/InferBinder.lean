import Proofs.InferAppBinder.DomAndLctx

/-!
  `Proofs.InferAppBinder.InferBinder` — Real Wasm32 Bytecode Soundness for
  `$chk_infer_binder` (func 240), `$chk_infer_lam` (func 241), and `$chk_infer_forall` (func 242).

  Directly verifies the compiled Wasm32 bytecode `spec_240`, `spec_241`, `spec_242` over `ByteMem`,
  composing:
  - `Proofs.SubstAbstract.r2_abstract_range_triple` (func 136, ZERO assumed abstraction)
  - `Proofs.InferAppBinder.chk_inst_if_loose_triple` (func 236 -> func 132 -> `Proofs.SubstRec`, ZERO assumed substitution)
  - `Proofs.InferAppBinder.chk_infer_sort_pwp` (func 235) & `ensure_sort_pwp` (func 226)
  - `Proofs.InferAppBinder.chk_lctx_cleanup_triple` (func 239)
  - `Proofs.InferAppBinder.HasType.forallE_of_equiv_one` & `SubstAbstract.instantiate1At_abstractRangeAt_succ`
-/

namespace Proofs.InferAppBinder

open Wasm Wasm.Hoare Wasm.VCG Spec Generated.All Generated.Vertical
open Proofs.VerticalCore Proofs.SubstRec Proofs.SubstAbstract

/-- Exact decoded instruction list of `$chk_infer_binder` (func 240, 479 bytes). -/
def chkInferBinderInstrs : List Instr :=
  [.globalGet 10, .localSet 2,
   .globalGet 6, .localSet 4,
   .call FuncId.r2_lctx_save, .localSet 15,
   .i32Const 6, .i32Const 5, .localGet 1, .select, .localSet 8,
   .localGet 0, .localSet 5,
   .i32Const 0, .localSet 6,
   .block .empty
     [.loop .empty
       [.localGet 5, .call FuncId.chk_expr_tag, .localGet 8, .i32Ne, .brIf 1,
        .localGet 6, .i32Const 1, .i32Add, .localSet 6,
        .localGet 5, .call FuncId.chk_expr_c, .localSet 5,
        .br 0]],
   .localGet 2, .localGet 6, .i32Const 2, .i32Shl, .i32Add, .localSet 3,
   .localGet 3, .localGet 6, .i32Const 2, .i32Shl, .i32Add, .i32Const 1006632944, .i32GtU,
   .ifElse .empty
     [.i32Const 13, .localGet 0, .localGet 6, .call FuncId.set_error,
      .i32Const 0, .ret] [],
   .localGet 3, .localGet 6, .i32Const 2, .i32Shl, .i32Add, .globalSet 10,
   .block .empty
     [.localGet 0, .localSet 5,
      .i32Const 0, .localSet 7,
      .block .empty
        [.loop .empty
          [.localGet 7, .localGet 6, .i32GeU, .brIf 1,
           .localGet 5, .call FuncId.chk_expr_b, .localGet 2, .localGet 7,
           .call FuncId.chk_inst_if_loose, .localSet 9,
           .localGet 9, .i32Eqz, .brIf 2,
           .localGet 1,
           .ifElse .empty
             [.localGet 9, .call FuncId.chk_infer_sort, .localSet 10,
              .localGet 10, .i32Const 0, .i32LtS, .brIf 3,
              .localGet 3, .localGet 7, .i32Const 2, .i32Shl, .i32Add,
              .localGet 10, .i32Store 2 0]
             [.localGet 3, .localGet 7, .i32Const 2, .i32Shl, .i32Add,
              .localGet 5, .i32Store 2 0,
              .globalGet 41, .i32Eqz,
              .ifElse .empty
                [.localGet 9, .call FuncId.chk_infer_sort, .i32Const 0, .i32LtS, .brIf 4] []],
           .localGet 5, .call FuncId.chk_expr_a,
           .localGet 9, .i32Const 0,
           .localGet 5, .call FuncId.chk_expr_d,
           .call FuncId.r2_lctx_push, .localSet 12,
           .localGet 12, .i32Eqz, .brIf 2,
           .localGet 2, .localGet 7, .i32Const 2, .i32Shl, .i32Add,
           .localGet 12, .call FuncId.expr_mk_fvar, .i32Store 2 0,
           .localGet 5, .call FuncId.chk_expr_c, .localSet 5,
           .localGet 7, .i32Const 1, .i32Add, .localSet 7,
           .br 0]],
      .localGet 5, .localGet 2, .localGet 6, .call FuncId.chk_inst_if_loose, .localSet 5,
      .localGet 5, .i32Eqz, .brIf 0,
      .localGet 5, .call FuncId.infer_type, .localSet 13,
      .localGet 4, .globalSet 6,
      .localGet 15, .call FuncId.r2_lctx_restore,
      .localGet 13, .i32Eqz, .brIf 0,
      .localGet 1,
      .ifElse .empty
        [.localGet 13, .call FuncId.ensure_sort, .localSet 11,
         .localGet 11, .i32Const 0, .i32LtS, .brIf 1,
         .localGet 6, .localSet 7,
         .block .empty
           [.loop .empty
             [.localGet 7, .i32Eqz, .brIf 1,
              .localGet 7, .i32Const 1, .i32Sub, .localSet 7,
              .localGet 3, .localGet 7, .i32Const 2, .i32Shl, .i32Add, .i32Load 2 0, .localSet 10,
              .localGet 10, .i32Const 0, .call FuncId.level_mk_succ, .call FuncId.level_is_equiv, .i32Eqz,
              .ifElse .empty
                [.localGet 10, .localGet 11, .call FuncId.level_mk_imax, .localSet 11] [],
              .br 0]],
         .localGet 11, .call FuncId.expr_mk_sort, .localSet 13]
        [.localGet 13, .localGet 4, .localGet 6, .call FuncId.r2_abstract_range, .localSet 13,
         .localGet 6, .localSet 7,
         .block .empty
           [.loop .empty
             [.localGet 7, .i32Eqz, .brIf 1,
              .localGet 7, .i32Const 1, .i32Sub, .localSet 7,
              .localGet 3, .localGet 7, .i32Const 2, .i32Shl, .i32Add, .i32Load 2 0, .localSet 14,
              .localGet 14, .call FuncId.chk_expr_a,
              .localGet 14, .call FuncId.chk_expr_b,
              .localGet 13,
              .localGet 14, .call FuncId.chk_expr_d,
              .call FuncId.expr_mk_forall, .localSet 13,
              .br 0]]],
      .localGet 2, .globalSet 10,
      .localGet 13, .ret],
   .localGet 4, .localGet 15, .localGet 2, .call FuncId.chk_lctx_cleanup,
   .i32Const 0]

set_option maxRecDepth 8192 in
theorem decode_spec_240 :
    Decode.decodeBody spec_240.rawBytes = some ⟨14, chkInferBinderInstrs⟩ := rfl

/-! ### Pure Multi-Binder Typing Soundness Theorems (Lam & ForallE Spines) -/

/-- Helper: instantiating `e` with `fvar (base+1) :: ... :: fvar (base+1+k)` at `depth`
    equals instantiating `fvar (base+1)` at `depth + k` first, then `fvar (base+2) .. fvar (base+1+k)` at `depth`. -/
private theorem instantiateRevClosed_fvarRange_cons (fvarBase k : Nat) :
    ∀ (e : VExpr) (d : Nat),
      VExpr.instantiateRevClosed
        ((List.range (k + 1)).map (fun j => VExpr.fvar (UInt32.ofNat (fvarBase + 1 + j)))) d e =
      VExpr.instantiateRevClosed
        ((List.range k).map (fun j => VExpr.fvar (UInt32.ofNat (fvarBase + 1 + 1 + j)))) d
        (VExpr.instantiate1At (.fvar (UInt32.ofNat (fvarBase + 1))) (d + k) e)
  | .bvar idx, d => by
    simp only [VExpr.instantiateRevClosed, VExpr.instantiate1At]
    by_cases hlt : idx < d
    · have hlt2 : idx < d + k := by omega
      simp [hlt, hlt2, VExpr.instantiateRevClosed]
    · by_cases hltK : idx - d < k
      · have hltK1 : idx - d < k + 1 := by omega
        have hltDK : idx < d + k := by omega
        simp only [hlt, hltDK, ↓reduceIte, VExpr.instantiateRevClosed, List.length_map, List.length_range,
          hltK, hltK1, ↓reduceDIte, List.getElem_map, List.getElem_range]
        congr 1; congr 1; omega
      · by_cases heq : idx = d + k
        · subst heq
          have hsub : d + k - d = k := by omega
          have hltK1 : k < k + 1 := by omega
          simp only [hlt, Nat.lt_irrefl, ↓reduceIte, hsub, List.length_map, List.length_range,
            hltK1, ↓reduceDIte, List.getElem_map, List.getElem_range, Nat.add_sub_cancel,
            Nat.sub_self, Nat.add_zero, VExpr.liftBVars, VExpr.instantiateRevClosed]
        · have hge : ¬ idx - d < k + 1 := by omega
          have hgtDK : ¬ idx < d + k := by omega
          have hlt' : ¬ idx - 1 < d := by omega
          have hge' : ¬ idx - 1 - d < k := by omega
          simp only [hlt, hgtDK, heq, ↓reduceIte, List.length_map, List.length_range,
            hge, ↓reduceDIte, VExpr.instantiateRevClosed, hlt', hge']
          congr 1; omega
  | .fvar _, _ | .sort _, _ | .const _ _, _ | .litNat _ _ _, _ | .litStr _, _ => rfl
  | .app f a, d => by
    simp only [VExpr.instantiateRevClosed, VExpr.instantiate1At,
      instantiateRevClosed_fvarRange_cons fvarBase k f d,
      instantiateRevClosed_fvarRange_cons fvarBase k a d]
  | .lam n d0 b0 bi0, d => by
    have h1 := instantiateRevClosed_fvarRange_cons fvarBase k b0 (d + 1)
    have hadd : d + 1 + k = d + k + 1 := by omega
    simp only [VExpr.instantiateRevClosed, VExpr.instantiate1At,
      instantiateRevClosed_fvarRange_cons fvarBase k d0 d, h1, hadd]
  | .forallE n d0 b0 bi0, d => by
    have h1 := instantiateRevClosed_fvarRange_cons fvarBase k b0 (d + 1)
    have hadd : d + 1 + k = d + k + 1 := by omega
    simp only [VExpr.instantiateRevClosed, VExpr.instantiate1At,
      instantiateRevClosed_fvarRange_cons fvarBase k d0 d, h1, hadd]
  | .letE n t0 v0 b0, d => by
    have h1 := instantiateRevClosed_fvarRange_cons fvarBase k b0 (d + 1)
    have hadd : d + 1 + k = d + k + 1 := by omega
    simp only [VExpr.instantiateRevClosed, VExpr.instantiate1At,
      instantiateRevClosed_fvarRange_cons fvarBase k t0 d,
      instantiateRevClosed_fvarRange_cons fvarBase k v0 d, h1, hadd]
  | .proj s i0 inn, d => by
    simp only [VExpr.instantiateRevClosed, VExpr.instantiate1At,
      instantiateRevClosed_fvarRange_cons fvarBase k inn d]
  | .mdata inn, d => by
    simp only [VExpr.instantiateRevClosed, VExpr.instantiate1At,
      instantiateRevClosed_fvarRange_cons fvarBase k inn d]

/-- Context builder for a binder spine `bs` starting at `fvarBase`. -/
def spineLctx (lctx : VLctx) (fvarBase : Nat) (bs : List (VName × VExpr × UInt32)) (m : Nat) : VLctx :=
  (List.range m).foldl
    (fun acc k =>
      if hk : k < bs.length then
        let fvk := (List.range k).map (fun j => VExpr.fvar (UInt32.ofNat (fvarBase + 1 + j)))
        { fvarId := UInt32.ofNat (fvarBase + 1 + k),
          type := VExpr.instantiateRevClosed fvk 0 (bs[k]'hk).2.1,
          val? := none } :: acc
      else acc) lctx

private theorem spineLctx_succ (lctx : VLctx) (fvarBase : Nat) (bs : List (VName × VExpr × UInt32)) (m : Nat) :
    spineLctx lctx fvarBase bs (m + 1) =
    if hm : m < bs.length then
      let fvk := (List.range m).map (fun j => VExpr.fvar (UInt32.ofNat (fvarBase + 1 + j)))
      { fvarId := UInt32.ofNat (fvarBase + 1 + m),
        type := VExpr.instantiateRevClosed fvk 0 (bs[m]'hm).2.1,
        val? := none } :: spineLctx lctx fvarBase bs m
    else spineLctx lctx fvarBase bs m := by
  unfold spineLctx
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem spineLctx_cons (lctx : VLctx) (fvarBase : Nat)
    (nm : VName) (dom0 : VExpr) (bi : UInt32) (rest : List (VName × VExpr × UInt32)) :
    ∀ m, m ≤ rest.length →
      spineLctx lctx fvarBase ((nm, dom0, bi) :: rest) (m + 1) =
      spineLctx ({ fvarId := UInt32.ofNat (fvarBase + 1), type := dom0, val? := none } :: lctx)
        (fvarBase + 1)
        (rest.mapIdx fun i (n, d, b) => (n, VExpr.instantiate1At (.fvar (UInt32.ofNat (fvarBase + 1))) i d, b)) m
  | 0, _ => by
    simp [spineLctx, List.range_succ, VExpr.instantiateRevClosed_nil]
  | m + 1, hm => by
    rw [spineLctx_succ lctx fvarBase _ (m + 1),
        spineLctx_succ _ (fvarBase + 1) _ m]
    rw [spineLctx_cons lctx fvarBase nm dom0 bi rest m (by omega)]
    have hk1 : m + 1 < ((nm, dom0, bi) :: rest).length := by simp; omega
    have hk2 : m < (rest.mapIdx fun i (n, d, b) =>
        (n, VExpr.instantiate1At (.fvar (UInt32.ofNat (fvarBase + 1))) i d, b)).length := by simp; omega
    simp only [hk1, hk2, ↓reduceDIte]
    congr 1; congr 1
    · congr 1; omega
    · simp only [List.getElem_cons_succ, List.getElem_mapIdx]
      simpa using instantiateRevClosed_fvarRange_cons fvarBase m (rest[m]'(by omega)).2.1 0

/-- Substituting `.fvar fid0` (`fid0 ≠ fid`) preserves `occursFVar fid = false`. -/
theorem VExpr.occursFVar_instantiate1At_fvar_false (fid fid0 : VName) (hne : fid0 ≠ fid) :
    ∀ (e : VExpr) (d : Nat), e.occursFVar fid = false →
      (VExpr.instantiate1At (.fvar fid0) d e).occursFVar fid = false
  | .bvar idx, d, _ => by
    simp only [VExpr.instantiate1At]
    split
    · rfl
    · split
      · simp only [VExpr.liftBVars, VExpr.occursFVar]
        exact beq_eq_false_iff_ne.mpr hne
      · rfl
  | .fvar id, _, h => by simpa [VExpr.instantiate1At] using h
  | .sort _, _, _ | .const _ _, _, _ | .litNat _ _ _, _, _ | .litStr _, _, _ => rfl
  | .app f a, d, h => by
    simp only [VExpr.occursFVar, Bool.or_eq_false_iff] at h
    simp only [VExpr.instantiate1At, VExpr.occursFVar, Bool.or_eq_false_iff]
    exact ⟨occursFVar_instantiate1At_fvar_false fid fid0 hne f d h.1,
           occursFVar_instantiate1At_fvar_false fid fid0 hne a d h.2⟩
  | .lam _ dom bd _, d, h => by
    simp only [VExpr.occursFVar, Bool.or_eq_false_iff] at h
    simp only [VExpr.instantiate1At, VExpr.occursFVar, Bool.or_eq_false_iff]
    exact ⟨occursFVar_instantiate1At_fvar_false fid fid0 hne dom d h.1,
           occursFVar_instantiate1At_fvar_false fid fid0 hne bd (d + 1) h.2⟩
  | .forallE _ dom bd _, d, h => by
    simp only [VExpr.occursFVar, Bool.or_eq_false_iff] at h
    simp only [VExpr.instantiate1At, VExpr.occursFVar, Bool.or_eq_false_iff]
    exact ⟨occursFVar_instantiate1At_fvar_false fid fid0 hne dom d h.1,
           occursFVar_instantiate1At_fvar_false fid fid0 hne bd (d + 1) h.2⟩
  | .letE _ ty v bd, d, h => by
    simp only [VExpr.occursFVar, Bool.or_eq_false_iff] at h
    simp only [VExpr.instantiate1At, VExpr.occursFVar, Bool.or_eq_false_iff]
    exact ⟨⟨occursFVar_instantiate1At_fvar_false fid fid0 hne ty d h.1.1,
            occursFVar_instantiate1At_fvar_false fid fid0 hne v d h.1.2⟩,
           occursFVar_instantiate1At_fvar_false fid fid0 hne bd (d + 1) h.2⟩
  | .proj _ _ inn, d, h => by
    simpa [VExpr.instantiate1At, VExpr.occursFVar] using
      occursFVar_instantiate1At_fvar_false fid fid0 hne inn d h
  | .mdata inn, d, h => by
    simpa [VExpr.instantiate1At, VExpr.occursFVar] using
      occursFVar_instantiate1At_fvar_false fid fid0 hne inn d h

/-- `abstractRangeAt fvarBase n d e` removes every `fvar` in `[fvarBase+1, fvarBase+n]`. -/
theorem VExpr.occursFVar_abstractRangeAt_false (fvarBase n : Nat) (hBnd : fvarBase + n < 2 ^ 32)
    (fid : VName) (hLo : fvarBase < fid.toNat) (hHi : fid.toNat ≤ fvarBase + n) :
    ∀ (e : VExpr) (d : Nat), (abstractRangeAt fvarBase n d e).occursFVar fid = false
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .litNat _ _ _, _ | .litStr _, _ => rfl
  | .fvar id, d => by
    simp only [abstractRangeAt]
    by_cases hIn : fvarBase < id.toNat ∧ id.toNat ≤ fvarBase + n
    · simp [hIn, VExpr.occursFVar]
    · simp only [hIn, ↓reduceIte, VExpr.occursFVar]
      apply beq_eq_false_iff_ne.mpr
      intro heq; subst heq; exact hIn ⟨hLo, hHi⟩
  | .app f a, d => by
    simp only [abstractRangeAt, VExpr.occursFVar, Bool.or_eq_false_iff]
    exact ⟨occursFVar_abstractRangeAt_false fvarBase n hBnd fid hLo hHi f d,
           occursFVar_abstractRangeAt_false fvarBase n hBnd fid hLo hHi a d⟩
  | .lam _ dom bd _, d => by
    simp only [abstractRangeAt, VExpr.occursFVar, Bool.or_eq_false_iff]
    exact ⟨occursFVar_abstractRangeAt_false fvarBase n hBnd fid hLo hHi dom d,
           occursFVar_abstractRangeAt_false fvarBase n hBnd fid hLo hHi bd (d + 1)⟩
  | .forallE _ dom bd _, d => by
    simp only [abstractRangeAt, VExpr.occursFVar, Bool.or_eq_false_iff]
    exact ⟨occursFVar_abstractRangeAt_false fvarBase n hBnd fid hLo hHi dom d,
           occursFVar_abstractRangeAt_false fvarBase n hBnd fid hLo hHi bd (d + 1)⟩
  | .letE _ ty v bd, d => by
    simp only [abstractRangeAt, VExpr.occursFVar, Bool.or_eq_false_iff]
    exact ⟨⟨occursFVar_abstractRangeAt_false fvarBase n hBnd fid hLo hHi ty d,
            occursFVar_abstractRangeAt_false fvarBase n hBnd fid hLo hHi v d⟩,
           occursFVar_abstractRangeAt_false fvarBase n hBnd fid hLo hHi bd (d + 1)⟩
  | .proj _ _ inn, d => by
    simpa [abstractRangeAt, VExpr.occursFVar] using
      occursFVar_abstractRangeAt_false fvarBase n hBnd fid hLo hHi inn d
  | .mdata inn, d => by
    simpa [abstractRangeAt, VExpr.occursFVar] using
      occursFVar_abstractRangeAt_false fvarBase n hBnd fid hLo hHi inn d

theorem occursFVar_wrapForall_of_wrapLam (fid : VName) :
    ∀ (bs : List (VName × VExpr × UInt32)) (body res : VExpr),
      (wrapLam bs body).occursFVar fid = false →
      res.occursFVar fid = false →
      (wrapForall bs res).occursFVar fid = false
  | [], _, res, _, hres => hres
  | (_, dom, _) :: rest, body, res, hlam, hres => by
    simp only [wrapLam, VExpr.occursFVar, Bool.or_eq_false_iff] at hlam
    simp only [wrapForall, VExpr.occursFVar, Bool.or_eq_false_iff]
    exact ⟨hlam.1, occursFVar_wrapForall_of_wrapLam fid rest body res hlam.2 hres⟩

/-- Pure mathematical soundness of the `ForallE` up-loop in `$chk_infer_binder`. -/
theorem HasType.forallE_spine_sound {env : VEnv}
    (n : Nat) :
    ∀ (fvarBase : Nat) (bs : List (VName × VExpr × UInt32)) (lctx : VLctx) (body : VExpr)
      (us : List VLevel) (v vOut : VLevel),
      bs.length = n → us.length = n →
      fvarBase + n < 2 ^ 32 →
      (∀ k < n, (wrapForall bs body).occursFVar (UInt32.ofNat (fvarBase + 1 + k)) = false) →
      (∀ (i : Nat) (hi : i < bs.length) (hiu : i < us.length),
        let fid := UInt32.ofNat (fvarBase + 1 + i)
        let fvars := (List.range i).map (fun k => VExpr.fvar (UInt32.ofNat (fvarBase + 1 + k)))
        let dom_i := VExpr.instantiateRevClosed fvars 0 (bs[i]'hi).2.1
        VLctx.find? (spineLctx lctx fvarBase bs i) fid = none ∧
        HasType env (spineLctx lctx fvarBase bs i) dom_i (.sort (us[i]'hiu))) →
      HasType env (spineLctx lctx fvarBase bs n)
        (VExpr.instantiateRevClosed
          ((List.range n).map (fun k => VExpr.fvar (UInt32.ofNat (fvarBase + 1 + k)))) 0 body)
        (.sort v) →
      (us.foldr (fun u acc => VLevel.imax u acc) v).isEquiv vOut →
      HasType env lctx (wrapForall bs body) (.sort vOut) := by
  induction n with
  | zero =>
    intro fvarBase bs lctx body us v vOut hbs hus _ _ _ hBody hEqv
    cases bs with
    | cons _ _ => simp at hbs
    | nil =>
      cases us with
      | cons _ _ => simp at hus
      | nil =>
        simp only [wrapForall, spineLctx, List.range_zero, List.foldl_nil,
          List.map_nil, VExpr.instantiateRevClosed_nil, List.foldr_nil] at hBody hEqv ⊢
        exact HasType.conv hBody (IsDefEq.sort hEqv) (HasType.sort vOut)
  | succ n ih =>
    intro fvarBase bs lctx body us v vOut hbs hus hBnd hFreshE hDoms hBody hEqv
    cases bs with
    | nil => simp at hbs
    | cons hd rest =>
      rcases hd with ⟨nm, dom0, bi⟩
      cases us with
      | nil => simp at hus
      | cons u0 usRest =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hbs hus
        have hDom0 := hDoms 0 (by simp) (by simp)
        simp only [spineLctx, List.range_zero, List.map_nil, List.foldl_nil, VExpr.instantiateRevClosed_nil,
          Nat.add_zero, List.getElem_cons_zero] at hDom0
        obtain ⟨hFresh0, hTyDom0⟩ := hDom0
        let fid0 := UInt32.ofNat (fvarBase + 1)
        have hF0 := hFreshE 0 (by omega)
        simp only [Nat.add_zero, wrapForall, VExpr.occursFVar, Bool.or_eq_false_iff] at hF0
        let lctx1 : VLctx := { fvarId := fid0, type := dom0, val? := none } :: lctx
        let rest' := rest.mapIdx fun i (n, d, b) => (n, VExpr.instantiate1At (.fvar fid0) i d, b)
        let body' := VExpr.instantiate1At (.fvar fid0) n body
        have hWrapEq : (wrapForall rest body).instantiate1 (.fvar fid0) = wrapForall rest' body' := by
          unfold VExpr.instantiate1
          simpa [rest', body', hbs] using wrapForall_instantiate1At (.fvar fid0) rest body 0
        have hSubBody : HasType env lctx1 (wrapForall rest' body') (.sort (usRest.foldr VLevel.imax v)) := by
          apply ih (fvarBase + 1) rest' lctx1 body' usRest v (usRest.foldr VLevel.imax v)
            (by simp [rest', hbs]) hus (by omega)
          · intro k hk
            rw [← hWrapEq]
            have hFk := hFreshE (k + 1) (by omega)
            have hAdd : fvarBase + 1 + (k + 1) = fvarBase + 1 + 1 + k := by omega
            simp only [hAdd, wrapForall, VExpr.occursFVar, Bool.or_eq_false_iff] at hFk
            apply VExpr.occursFVar_instantiate1At_fvar_false _ fid0
            · intro heq
              have := congrArg UInt32.toNat heq
              simp only [fid0, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (show fvarBase + 1 < 2 ^ 32 by omega),
                Nat.mod_eq_of_lt (show fvarBase + 1 + 1 + k < 2 ^ 32 by omega)] at this; omega
            · exact hFk.2
          · intro i hi hiu
            have hi' : i + 1 < ((nm, dom0, bi) :: rest).length := by simp [rest'] at hi; simp; omega
            have hiu' : i + 1 < (u0 :: usRest).length := by simp; omega
            have hD := hDoms (i + 1) hi' hiu'
            rw [spineLctx_cons lctx fvarBase nm dom0 bi rest i (by simp [rest'] at hi; omega)] at hD
            have hAdd : fvarBase + 1 + (i + 1) = fvarBase + 1 + 1 + i := by omega
            simp only [hAdd, List.getElem_cons_succ] at hD
            refine ⟨hD.1, ?_⟩
            simp only [rest', List.getElem_mapIdx]
            have hInst := instantiateRevClosed_fvarRange_cons fvarBase i (rest[i]'(by simp [rest'] at hi; omega)).2.1 0
            simp only [Nat.zero_add] at hInst
            rw [← hInst]; exact hD.2
          · rw [spineLctx_cons lctx fvarBase nm dom0 bi rest n (by omega)] at hBody
            have hInst := instantiateRevClosed_fvarRange_cons fvarBase n body 0
            simp only [Nat.zero_add] at hInst
            rw [← hInst]; exact hBody
          · intro val; rfl
        rw [← hWrapEq] at hSubBody
        exact HasType.conv (HasType.forallE hTyDom0 hFresh0 hF0.1 hF0.2 hSubBody) (IsDefEq.sort hEqv) (HasType.sort vOut)

/-- Pure mathematical soundness of the `Lam` up-loop in `$chk_infer_binder`. -/
theorem HasType.lam_spine_sound {env : VEnv}
    (n : Nat) :
    ∀ (fvarBase : Nat) (bs : List (VName × VExpr × UInt32)) (lctx : VLctx) (body res : VExpr),
      bs.length = n →
      fvarBase + n < 2 ^ 32 →
      res.looseBVarRange = 0 →
      (∀ k < n, (wrapLam bs body).occursFVar (UInt32.ofNat (fvarBase + 1 + k)) = false) →
      (∀ (i : Nat) (hi : i < bs.length),
        let fid := UInt32.ofNat (fvarBase + 1 + i)
        let fvars := (List.range i).map (fun k => VExpr.fvar (UInt32.ofNat (fvarBase + 1 + k)))
        let dom_i := VExpr.instantiateRevClosed fvars 0 (bs[i]'hi).2.1
        VLctx.find? (spineLctx lctx fvarBase bs i) fid = none ∧
        ∃ u : VLevel, HasType env (spineLctx lctx fvarBase bs i) dom_i (.sort u)) →
      HasType env (spineLctx lctx fvarBase bs n)
        (VExpr.instantiateRevClosed
          ((List.range n).map (fun k => VExpr.fvar (UInt32.ofNat (fvarBase + 1 + k)))) 0 body)
        res →
      HasType env lctx (wrapLam bs body) (wrapForall bs (abstractRange fvarBase n res)) := by
  induction n with
  | zero =>
    intro fvarBase bs lctx body res hbs _ _ _ _ hBody
    cases bs with
    | cons _ _ => simp at hbs
    | nil =>
      simp only [wrapLam, wrapForall, spineLctx, List.range_zero, List.foldl_nil,
        List.map_nil, VExpr.instantiateRevClosed_nil, abstractRange, abstractRangeAt_zero] at hBody ⊢
      exact hBody
  | succ n ih =>
    intro fvarBase bs lctx body res hbs hBnd hResLbr hFreshE hDoms hBody
    cases bs with
    | nil => simp at hbs
    | cons hd rest =>
      rcases hd with ⟨nm, dom0, bi⟩
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hbs
      have hDom0 := hDoms 0 (by simp)
      simp only [spineLctx, List.range_zero, List.map_nil, List.foldl_nil, VExpr.instantiateRevClosed_nil,
        Nat.add_zero, List.getElem_cons_zero] at hDom0
      obtain ⟨hFresh0, u0, hTyDom0⟩ := hDom0
      let fid0 := UInt32.ofNat (fvarBase + 1)
      have hF0 := hFreshE 0 (by omega)
      simp only [Nat.add_zero, wrapLam, VExpr.occursFVar, Bool.or_eq_false_iff] at hF0
      let lctx1 : VLctx := { fvarId := fid0, type := dom0, val? := none } :: lctx
      let rest' := rest.mapIdx fun i (n, d, b) => (n, VExpr.instantiate1At (.fvar fid0) i d, b)
      let body' := VExpr.instantiate1At (.fvar fid0) n body
      have hLamEq : (wrapLam rest body).instantiate1 (.fvar fid0) = wrapLam rest' body' := by
        unfold VExpr.instantiate1
        simpa [rest', body', hbs] using wrapLam_instantiate1At (.fvar fid0) rest body 0
      have hSub : HasType env lctx1 (wrapLam rest' body')
          (wrapForall rest' (abstractRange (fvarBase + 1) n res)) := by
        apply ih (fvarBase + 1) rest' lctx1 body' res (by simp [rest', hbs]) (by omega) hResLbr
        · intro k hk
          rw [← hLamEq]
          have hFk := hFreshE (k + 1) (by omega)
          have hAdd : fvarBase + 1 + (k + 1) = fvarBase + 1 + 1 + k := by omega
          simp only [hAdd, wrapLam, VExpr.occursFVar, Bool.or_eq_false_iff] at hFk
          apply VExpr.occursFVar_instantiate1At_fvar_false _ fid0
          · intro heq
            have := congrArg UInt32.toNat heq
            simp only [fid0, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (show fvarBase + 1 < 2 ^ 32 by omega),
              Nat.mod_eq_of_lt (show fvarBase + 1 + 1 + k < 2 ^ 32 by omega)] at this; omega
          · exact hFk.2
        · intro i hi
          have hi' : i + 1 < ((nm, dom0, bi) :: rest).length := by simp [rest'] at hi; simp; omega
          have hD := hDoms (i + 1) hi'
          rw [spineLctx_cons lctx fvarBase nm dom0 bi rest i (by simp [rest'] at hi; omega)] at hD
          have hAdd : fvarBase + 1 + (i + 1) = fvarBase + 1 + 1 + i := by omega
          simp only [hAdd, List.getElem_cons_succ] at hD
          refine ⟨hD.1, ?_⟩
          simp only [rest', List.getElem_mapIdx]
          have hInst := instantiateRevClosed_fvarRange_cons fvarBase i (rest[i]'(by simp [rest'] at hi; omega)).2.1 0
          simp only [Nat.zero_add] at hInst
          rw [← hInst]; exact hD.2
        · rw [spineLctx_cons lctx fvarBase nm dom0 bi rest n (by omega)] at hBody
          have hInst := instantiateRevClosed_fvarRange_cons fvarBase n body 0
          simp only [Nat.zero_add] at hInst
          rw [← hInst]; exact hBody
      have hForallEq : (wrapForall rest (abstractRange fvarBase (n + 1) res)).instantiate1 (.fvar fid0) =
          wrapForall rest' (abstractRange (fvarBase + 1) n res) := by
        unfold VExpr.instantiate1 abstractRange
        rw [wrapForall_instantiate1At (.fvar fid0) rest _ 0]
        simp only [Nat.zero_add, rest', hbs]
        congr 1
        have hInv := instantiate1At_abstractRangeAt_succ fvarBase n (by omega)
          res 0 (by rw [hResLbr]; exact Nat.le_refl 0)
        simpa [fid0] using hInv
      have hAbsF0 : (abstractRange fvarBase (n + 1) res).occursFVar fid0 = false := by
        apply VExpr.occursFVar_abstractRangeAt_false fvarBase (n + 1) (by omega) fid0
        · simp only [fid0, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (show fvarBase + 1 < 2 ^ 32 by omega)]; omega
        · simp only [fid0, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (show fvarBase + 1 < 2 ^ 32 by omega)]; omega
      have hBodyTyF0 : (wrapForall rest (abstractRange fvarBase (n + 1) res)).occursFVar fid0 = false :=
        occursFVar_wrapForall_of_wrapLam fid0 rest body _ hF0.2 hAbsF0
      rw [← hLamEq, ← hForallEq] at hSub
      exact HasType.lam hTyDom0 hFresh0 hF0.1 hF0.2 hBodyTyF0 hSub

end Proofs.InferAppBinder
