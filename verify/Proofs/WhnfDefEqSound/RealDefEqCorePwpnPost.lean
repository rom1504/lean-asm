import Proofs.WhnfDefEqSound.DefEqLeafPwpn

/-!
  `Proofs.WhnfDefEqSound.RealDefEqCorePwpnPost` — Wave 27 Track A3:
  Callee contract bundle (`RealDefEqCorePwpnCallees`), post-loop structural dispatch
  (`r2_def_eq_core_post_loop_pwpn`), and lazy-delta loop (`r2_def_eq_core_delta_loop_pwpn`)
  for real 1,098-byte `$r2_is_def_eq_core` (`spec_202`) over `PWPn` and `KnotFrame` on `allKernelEnv`.

  Discharged directly from `allKernelEnv` bytecode + `CoreDttKnotState`:
  - `$r2_expr_{tag,a,b,c,flags}` (`spec_123..126, 129`), `$r2_decl_{value,hints}` (`spec_140, 141`)
  - `$r2_levels_equiv` (`spec_178`) & `$r2_def_eq_leaf` (`spec_193`)
  - `$whnf_core` (`spec_184`), `$is_def_eq` (`spec_203`), `$is_def_eq_types` (`spec_204`) via `CoreDttKnotState`!
-/

namespace Proofs.WhnfDefEqSound

open Wasm Wasm.Hoare Kernel Spec Generated.All Generated.Vertical Generated.Decoded
open Proofs.VerticalCore Proofs.VerticalLeaf Proofs.DeclAlloc Proofs.VerticalF2 Proofs.SubstRec Proofs.VerticalF3
open Proofs.CoreDttSound

-- =============================================================================
-- 1. Fuel-Indexed `PWPn` Callee Bundle for `$r2_is_def_eq_core` (`spec_202`)
-- =============================================================================

abbrev DefEqBinPwpn (env : VEnv) (Inv : KnotInv env) (n fid : Nat) : Prop :=
  ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A →
    ∀ {e1 e2 : UInt32} (_ : A.exprValid e1) (_ : A.exprValid e2) {locs rest is Q},
      (∀ m' g' (A' : ArenaValid m' g' env lctx) r, KnotFrame A A' → Inv A' →
        (r ≠ 0 → Spec.IsDefEq env lctx (A.denoteExpr e1) (A.denoteExpr e2)) →
        PWPn allKernelEnv n is ⟨locs, g', m', r :: rest⟩ Q) →
      PWPn allKernelEnv n (.call fid :: is) ⟨locs, g, m, e2 :: e1 :: rest⟩ Q

abbrev DefEqBin3Pwpn (env : VEnv) (Inv : KnotInv env) (n fid : Nat) : Prop :=
  ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A →
    ∀ {e1 e2 a3 : UInt32} (_ : A.exprValid e1) (_ : A.exprValid e2) {locs rest is Q},
      (∀ m' g' (A' : ArenaValid m' g' env lctx) r, KnotFrame A A' → Inv A' →
        (r ≠ 0 → Spec.IsDefEq env lctx (A.denoteExpr e1) (A.denoteExpr e2)) →
        PWPn allKernelEnv n is ⟨locs, g', m', r :: rest⟩ Q) →
      PWPn allKernelEnv n (.call fid :: is) ⟨locs, g, m, a3 :: e2 :: e1 :: rest⟩ Q

abbrev DefEqPure1Pwpn (env : VEnv) (Inv : KnotInv env) (n fid : Nat) : Prop :=
  ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ {a0 : UInt32} {locs rest is Q},
    (∀ m' g' (A' : ArenaValid m' g' env lctx) r, KnotFrame A A' → Inv A' →
      PWPn allKernelEnv n is ⟨locs, g', m', r :: rest⟩ Q) →
    PWPn allKernelEnv n (.call fid :: is) ⟨locs, g, m, a0 :: rest⟩ Q

/-- Remaining explicit fuel-indexed `PWPn` callee hypotheses for `$r2_is_def_eq_core` (`spec_202`)
    after discharging `$r2_expr_{tag,a,b,c,flags}`, `$r2_decl_{value,hints}`, `$r2_levels_equiv`,
    `$r2_def_eq_leaf` from `allKernelEnv` bytecode and `$whnf_core`, `$is_def_eq`, `$is_def_eq_types`
    from `CoreDttKnotState`. -/
structure RealDefEqCorePwpnCallees (env : VEnv) (Inv : KnotInv env) (n : Nat) : Prop where
  hBudget56 : ∀ {m m' g lctx} (A : ArenaValid m g env lctx), Inv A → m'.sizeBytes = m.sizeBytes →
    (∀ x : UInt32, ¬ (56 ≤ x.toNat ∧ x.toNat < 60) → m'.read8 x = m.read8 x) →
    ∃ A' : ArenaValid m' g env lctx, KnotFrame A A' ∧ Inv A'
  hWhnfCoreNonZero : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ e, A.exprValid e →
    PWPn allKernelEnv n whnfCoreInstrs ⟨initLocals [e], g, m, []⟩
      (fun c st' => (c = .normal ∨ c = .ret) → ∀ w, takeResults 1 st'.stack = some [w] → w ≠ 0)
  hConstLvlValid : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ e, A.exprValid e →
    m.read32 (exprAddr e) = 3 →
    ∀ l ∈ readU32ListFrom m (m.read32 (exprAddr e + 8)) 0 (m.read32 (exprAddr e + 12)).toNat, A.lvlValid l
  hLevelEquiv : LevelIsEquivPwpn env n
  hNatBeq     : NatBeqPwpn env Inv n
  hStrEq      : StrEqPwpn env Inv n
  hBinding    : DefEqBin3Pwpn env Inv n FuncId.r2_is_def_eq_binding
  hSpine      : DefEqBin3Pwpn env Inv n FuncId.r2_is_def_eq_spine
  hNotProof   : DefEqPure1Pwpn env Inv n FuncId.r2_statically_not_proof
  hMatchNatOp : DefEqPure1Pwpn env Inv n FuncId.red_match_nat_op
  hInferOnly  : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ {e : UInt32} (_ : A.exprValid e) {locs rest is Q},
    (∀ m' g' (A' : ArenaValid m' g' env lctx) ty, KnotFrame A A' → Inv A' →
      (ty ≠ 0 → A'.exprValid ty ∧ HasType env lctx (A.denoteExpr e) (A'.denoteExpr ty)) →
      PWPn allKernelEnv n is ⟨locs, g', m', ty :: rest⟩ Q) →
    PWPn allKernelEnv n (.call FuncId.infer_type_only :: is) ⟨locs, g, m, e :: rest⟩ Q
  hIsProp     : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ {ty : UInt32} (_ : A.exprValid ty) {locs rest is Q},
    (∀ m' g' (A' : ArenaValid m' g' env lctx) r, KnotFrame A A' → Inv A' →
      (r ≠ 0 → HasType env lctx (A.denoteExpr ty) (.sort .zero)) →
      PWPn allKernelEnv n is ⟨locs, g', m', r :: rest⟩ Q) →
    PWPn allKernelEnv n (.call FuncId.is_prop :: is) ⟨locs, g, m, ty :: rest⟩ Q
  hGetDefDecl : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ {e : UInt32} (_ : A.exprValid e) {locs rest is Q},
    (∀ m' g' (A' : ArenaValid m' g' env lctx) did, KnotFrame A A' → Inv A' → did.toNat < declMaxEntries →
      (did ≠ 0 → A'.exprValid (m'.read32 (declAddr did + 20))) →
      PWPn allKernelEnv n is ⟨locs, g', m', did :: rest⟩ Q) →
    PWPn allKernelEnv n (.call FuncId.r2_get_def_decl :: is) ⟨locs, g, m, e :: rest⟩ Q
  hUnfoldDef  : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ {e : UInt32} (_ : A.exprValid e) {locs rest is Q},
    (∀ m' g' (A' : ArenaValid m' g' env lctx) u, KnotFrame A A' → Inv A' →
      (u ≠ 0 → A'.exprValid u ∧ Spec.IsDefEq env lctx (A.denoteExpr e) (A'.denoteExpr u)) →
      PWPn allKernelEnv n is ⟨locs, g', m', u :: rest⟩ Q) →
    PWPn allKernelEnv n (.call FuncId.r2_unfold_def_step :: is) ⟨locs, g, m, e :: rest⟩ Q
  hEta        : DefEqBinPwpn env Inv n FuncId.r2_def_eq_eta
  hLitNat     : DefEqBinPwpn env Inv n FuncId.r2_def_eq_lit_nat
  hLitStr     : DefEqBinPwpn env Inv n FuncId.r2_def_eq_lit_str
  hStructEta  : DefEqBinPwpn env Inv n FuncId.r2_try_struct_eta
  hUnit       : DefEqBinPwpn env Inv n FuncId.r2_try_def_eq_unit
  hNbeTryDefEq : NbeTryDefEqPwpn env Inv n
  hProjCong   : ∀ {lctx : VLctx} {s idx : UInt32} {i1 i2 : VExpr},
    Spec.IsDefEq env lctx i1 i2 → Spec.IsDefEq env lctx (.proj s idx i1) (.proj s idx i2)

-- =============================================================================
-- 2. Knot Call Adapters (`whnf_core`, `is_def_eq`, `is_def_eq_types`) & Helpers
-- =============================================================================

private theorem decode_spec_184_pwpn : Decode.decodeBody spec_184.rawBytes = some ⟨0, whnfCoreInstrs⟩ := rfl
private theorem decode_spec_203_pwpn :
    Decode.decodeBody spec_203.rawBytes = some ⟨0, [.localGet 0, .localGet 1, .i32Const 0, .call FuncId.r2_is_def_eq_cached]⟩ := rfl
private theorem decode_spec_204_pwpn :
    Decode.decodeBody spec_204.rawBytes = some ⟨0, [.localGet 0, .localGet 1, .i32Const 1, .call FuncId.r2_is_def_eq_cached]⟩ := rfl

theorem pwpn_call_whnf_core_knot {env Inv n} (ih : CoreDttKnotState env Inv n) (C : RealDefEqCorePwpnCallees env Inv n)
    {m g lctx} (A : ArenaValid m g env lctx) (hI : Inv A) {e : UInt32} (heV : A.exprValid e) {locs rest is Q}
    (hk : ∀ m' g' (A' : ArenaValid m' g' env lctx) w, KnotFrame A A' → Inv A' → A'.exprValid w →
      Spec.IsDefEq env lctx (A.denoteExpr e) (A'.denoteExpr w) →
      PWPn allKernelEnv n is ⟨locs, g', m', w :: rest⟩ Q) :
    PWPn allKernelEnv n (.call FuncId.whnf_core :: is) ⟨locs, g, m, e :: rest⟩ Q := by
  have hboth : PWPn allKernelEnv n whnfCoreInstrs ⟨initLocals [e], g, m, []⟩
      (fun c st' => WhnfPost Inv A e c st' ∧ ((c = .normal ∨ c = .ret) → ∀ w, takeResults 1 st'.stack = some [w] → w ≠ 0)) :=
    fun f hf c st' hev => ⟨ih.whnfCore A hI e heV f hf c st' hev, C.hWhnfCoreNonZero A hI e heV f hf c st' hev⟩
  refine pwpn_call_step_le allKernelEnv_satisfies_knotBytecodeEnv.h184
    (fun b hb => Option.some.inj (hb.symm.trans decode_spec_184_pwpn)) rfl hboth ?_
  intro cb resSt hcb ⟨hPost, hNz⟩ rv hrv
  cases hstk : resSt.stack with
  | nil => rw [hstk] at hrv; cases hrv
  | cons w _ =>
    rw [hstk, show spec_184.numResults = 1 from rfl] at hrv; simp only [takeResults, Option.some.injEq] at hrv; subst hrv
    have hw : w ≠ 0 := hNz hcb w (by simp [hstk, takeResults])
    obtain ⟨A', hF, hI', hwV, hDeq⟩ := hPost hcb w (by simp [hstk, takeResults]) hw
    exact hk resSt.mem resSt.globals A' w hF hI' hwV hDeq

theorem pwpn_call_is_def_eq_knot {env Inv n} (ih : CoreDttKnotState env Inv n)
    {m g lctx} (A : ArenaValid m g env lctx) (hI : Inv A) {e1 e2 : UInt32} (h1V : A.exprValid e1) (h2V : A.exprValid e2) {locs rest is Q}
    (hk : ∀ m' g' (A' : ArenaValid m' g' env lctx) r, KnotFrame A A' → Inv A' →
      (r ≠ 0 → Spec.IsDefEq env lctx (A.denoteExpr e1) (A.denoteExpr e2)) →
      PWPn allKernelEnv n is ⟨locs, g', m', r :: rest⟩ Q) :
    PWPn allKernelEnv n (.call FuncId.is_def_eq :: is) ⟨locs, g, m, e2 :: e1 :: rest⟩ Q := by
  refine pwpn_call_step_le allKernelEnv_satisfies_knotBytecodeEnv.h203
    (fun b hb => Option.some.inj (hb.symm.trans decode_spec_203_pwpn)) rfl (ih.isDefEq A hI e1 e2 h1V h2V) ?_
  intro cb resSt hcb hPost rv hrv
  cases hstk : resSt.stack with
  | nil => rw [hstk] at hrv; cases hrv
  | cons r _ =>
    rw [hstk, show spec_203.numResults = 1 from rfl] at hrv; simp only [takeResults, Option.some.injEq] at hrv; subst hrv
    obtain ⟨A', hF, hI', hDeq⟩ := hPost hcb r (by simp [hstk, takeResults])
    exact hk resSt.mem resSt.globals A' r hF hI' hDeq

theorem pwpn_call_is_def_eq_types_knot {env Inv n} (ih : CoreDttKnotState env Inv n)
    {m g lctx} (A : ArenaValid m g env lctx) (hI : Inv A) {e1 e2 : UInt32} (h1V : A.exprValid e1) (h2V : A.exprValid e2) {locs rest is Q}
    (hk : ∀ m' g' (A' : ArenaValid m' g' env lctx) r, KnotFrame A A' → Inv A' →
      (r ≠ 0 → Spec.IsDefEq env lctx (A.denoteExpr e1) (A.denoteExpr e2)) →
      PWPn allKernelEnv n is ⟨locs, g', m', r :: rest⟩ Q) :
    PWPn allKernelEnv n (.call FuncId.is_def_eq_types :: is) ⟨locs, g, m, e2 :: e1 :: rest⟩ Q := by
  refine pwpn_call_step_le allKernelEnv_satisfies_knotBytecodeEnv.h204
    (fun b hb => Option.some.inj (hb.symm.trans decode_spec_204_pwpn)) rfl (ih.isDefEqTypes A hI e1 e2 h1V h2V) ?_
  intro cb resSt hcb hPost rv hrv
  cases hstk : resSt.stack with
  | nil => rw [hstk] at hrv; cases hrv
  | cons r _ =>
    rw [hstk, show spec_204.numResults = 1 from rfl] at hrv; simp only [takeResults, Option.some.injEq] at hrv; subst hrv
    obtain ⟨A', hF, hI', hDeq⟩ := hPost hcb r (by simp [hstk, takeResults])
    exact hk resSt.mem resSt.globals A' r hF hI' hDeq

theorem pwpn_denote_tag1 {m g env lctx} (A : ArenaValid m g env lctx) {e} (hV : A.exprValid e) (ht : (A.denoteExpr e).tag = 1) :
    A.denoteExpr e = .fvar (m.read32 (exprAddr e + 4)) := by
  have hns := A.expr_node_spec e hV; cases hd : A.denoteExpr e <;> simp only [hd, VExpr.tag] at ht hns
  all_goals first | (exfalso; revert ht; decide) | (rw [hns.2])

theorem pwpn_denote_tag3 {m g env lctx} (A : ArenaValid m g env lctx) {e} (hV : A.exprValid e) (ht : (A.denoteExpr e).tag = 3) :
    m.read32 (exprAddr e) = 3 ∧ ∃ ls, A.denoteExpr e = .const (m.read32 (exprAddr e + 4)) ls := by
  have hns := A.expr_node_spec e hV; cases hd : A.denoteExpr e <;> simp only [hd, VExpr.tag] at ht hns
  all_goals first | (exfalso; revert ht; decide) | exact ⟨hns.1, _, by rw [hns.2.1]⟩

theorem pwpn_denote_tag5_body {m g env lctx} (A : ArenaValid m g env lctx) {e} (hV : A.exprValid e) (ht : (A.denoteExpr e).tag = 5) :
    A.exprValid (m.read32 (exprAddr e + 12)) := by
  have hns := A.expr_node_spec e hV; cases hd : A.denoteExpr e <;> simp only [hd, VExpr.tag] at ht hns
  all_goals first | (exfalso; revert ht; decide) | exact hns.2.2.2.2.1

theorem pwpn_denote_tag10 {m g env lctx} (A : ArenaValid m g env lctx) {e} (hV : A.exprValid e) (ht : (A.denoteExpr e).tag = 10) :
    A.exprValid (m.read32 (exprAddr e + 12)) ∧
    A.denoteExpr e = .proj (m.read32 (exprAddr e + 4)) (m.read32 (exprAddr e + 8)) (A.denoteExpr (m.read32 (exprAddr e + 12))) := by
  have hns := A.expr_node_spec e hV; cases hd : A.denoteExpr e <;> simp only [hd, VExpr.tag] at ht hns
  all_goals first | (exfalso; revert ht; decide) | exact ⟨hns.2.2.2.1, by rw [hns.2.1, hns.2.2.1, hns.2.2.2.2]⟩

theorem pwpn_eq_of_bool_true {a b : UInt32} (h : (boolToU32 (a == b) != 0) = true) : a = b :=
  beq_iff_eq.mp (by cases hb : (a == b) <;> simp [hb, boolToU32] at h ⊢)

theorem pwpn_ne0_of_bne_true {x : UInt32} (h : (x != 0) = true) : x ≠ 0 := fun h0 => by rw [h0] at h; cases h

theorem pwpn_eq_and_ne0 {a b r : UInt32} (h : ((boolToU32 (a == b) &&& r) != 0) = true) : a = b ∧ r ≠ 0 :=
  ⟨beq_iff_eq.mp (by cases hb : (a == b) <;> simp [hb, boolToU32] at h ⊢), fun h0 => by rw [h0] at h; simp [boolToU32] at h⟩

theorem pwpn_toInt32_ge0 {r : UInt32} (h : (boolToU32 (decide (toInt32 r ≥ toInt32 0)) != 0) = true) : toInt32 r ≥ 0 := by
  have h0 : toInt32 0 = 0 := rfl; rw [← h0]; exact of_decide_eq_true (by cases hb : decide (toInt32 r ≥ toInt32 0) <;> simp [hb, boolToU32] at h ⊢)

theorem pwpn_defEqPost_single {env Inv m g lctx} {A : ArenaValid m g env lctx} {e1 e2 r : UInt32}
    {m' : ByteMem} {g' : Nat → UInt32} {locs : Nat → UInt32} {c : Control}
    (A' : ArenaValid m' g' env lctx) (hF : KnotFrame A A') (hInv : Inv A')
    (hDeq : r ≠ 0 → Spec.IsDefEq env lctx (A.denoteExpr e1) (A.denoteExpr e2)) :
    DefEqPost Inv A e1 e2 c ⟨locs, g', m', [r]⟩ := by
  intro _ r' htk; simp only [takeResults, Option.some.injEq, List.cons.injEq, and_true] at htk; subst htk
  exact ⟨A', hF, hInv, hDeq⟩

-- =============================================================================
-- 3. Post-Loop Structural Dispatch of `body_r2_is_def_eq_core` (indices 43..109)
-- =============================================================================

private abbrev suInstrsPwpn : List Instr :=
  [.call FuncId.r2_try_struct_eta, .ifElse .empty [.i32Const 1, .ret] [],
   .localGet 4, .localGet 3, .call FuncId.r2_try_struct_eta, .ifElse .empty [.i32Const 1, .ret] [],
   .localGet 3, .localGet 4, .call FuncId.r2_try_def_eq_unit, .ifElse .empty [.i32Const 1, .ret] []]

/-- Post-loop structural dispatch of `body_r2_is_def_eq_core` (indices 43..109) in `PWPn`. -/
theorem r2_def_eq_core_post_loop_pwpn {env : VEnv} {Inv : KnotInv env} {n : Nat}
    (ih : CoreDttKnotState env Inv n) (C : RealDefEqCorePwpnCallees env Inv n)
    {m0 m : ByteMem} {g0 g : Nat → UInt32} {lctx : VLctx}
    (A0 : ArenaValid m0 g0 env lctx) (A : ArenaValid m g env lctx) (hF0 : KnotFrame A0 A) (hI : Inv A)
    {e1 e2 : UInt32} {locs : Nat → UInt32} (hw1V : A.exprValid (locs 3)) (hw2V : A.exprValid (locs 4))
    (hEq1 : Spec.IsDefEq env lctx (A0.denoteExpr e1) (A.denoteExpr (locs 3)))
    (hEq2 : Spec.IsDefEq env lctx (A0.denoteExpr e2) (A.denoteExpr (locs 4))) :
    PWPn allKernelEnv n (body_r2_is_def_eq_core.instrs.drop 43) ⟨locs, g, m, []⟩ (DefEqPost Inv A0 e1 e2) := by
  have hcl : Spec.IsDefEq env lctx (A.denoteExpr (locs 3)) (A.denoteExpr (locs 4)) → Spec.IsDefEq env lctx (A0.denoteExpr e1) (A0.denoteExpr e2) :=
    fun h => Spec.IsDefEq.trans hEq1 (Spec.IsDefEq.trans h (Spec.IsDefEq.symm hEq2))
  let suQ : CtrlPred := fun c st1 => match c with
    | .normal | .br 0 => PWPn allKernelEnv n [.i32Const 0] st1 (DefEqPost Inv A0 e1 e2)
    | .br (d + 1) => DefEqPost Inv A0 e1 e2 (.br d) st1 | .ret => DefEqPost Inv A0 e1 e2 .ret st1
  have hStructUnit : ∀ {mT gT} (AT : ArenaValid mT gT env lctx), KnotFrame A AT → Inv AT → ∀ (lT : Nat → UInt32),
      lT 3 = locs 3 → lT 4 = locs 4 → PWPn allKernelEnv n suInstrsPwpn ⟨lT, gT, mT, [lT 4, lT 3]⟩ suQ := by
    intro mT gT AT hFT hIT lT hl3 hl4; dsimp only [suInstrsPwpn, suQ]
    have ⟨h1V, h1D⟩ := hFT.1.1 (locs 3) hw1V; have ⟨h2V, h2D⟩ := hFT.1.1 (locs 4) hw2V
    rw [hl3, hl4]; refine C.hStructEta AT hIT h1V h2V fun m1 g1 A1 r1 hF1 hI1 hr1 => ?_
    apply pwpn_ifElse
    · intro hnz; apply pwpn_i32Const; apply pwpn_ret
      exact pwpn_defEqPost_single A1 (KnotFrame.trans hF0 (KnotFrame.trans hFT hF1)) hI1
        (fun _ => hcl (by rw [← h1D, ← h2D]; exact hr1 (pwpn_ne0_of_bne_true hnz)))
    · intro _; apply pwpn_nil; apply pwpn_localGet; apply pwpn_localGet; rw [hl3, hl4]
      have ⟨h1V1, h1D1⟩ := hF1.1.1 (locs 3) h1V; have ⟨h2V1, h2D1⟩ := hF1.1.1 (locs 4) h2V
      refine C.hStructEta A1 hI1 h2V1 h1V1 fun m2 g2 A2 r2 hF2 hI2 hr2 => ?_; apply pwpn_ifElse
      · intro hnz; apply pwpn_i32Const; apply pwpn_ret
        exact pwpn_defEqPost_single A2 (KnotFrame.trans hF0 (KnotFrame.trans hFT (KnotFrame.trans hF1 hF2))) hI2
          (fun _ => hcl (Spec.IsDefEq.symm (by rw [← h1D, ← h2D, ← h1D1, ← h2D1]; exact hr2 (pwpn_ne0_of_bne_true hnz))))
      · intro _; apply pwpn_nil; apply pwpn_localGet; apply pwpn_localGet; rw [hl3, hl4]
        have ⟨h1V2, h1D2⟩ := hF2.1.1 (locs 3) h1V1; have ⟨h2V2, h2D2⟩ := hF2.1.1 (locs 4) h2V1
        refine C.hUnit A2 hI2 h1V2 h2V2 fun m3 g3 A3 r3 hF3 hI3 hr3 => ?_; apply pwpn_ifElse
        · intro hnz; apply pwpn_i32Const; apply pwpn_ret
          exact pwpn_defEqPost_single A3 (KnotFrame.trans hF0 (KnotFrame.trans hFT (KnotFrame.trans hF1 (KnotFrame.trans hF2 hF3)))) hI3
            (fun _ => hcl (by rw [← h1D, ← h2D, ← h1D1, ← h2D1, ← h1D2, ← h2D2]; exact hr3 (pwpn_ne0_of_bne_true hnz)))
        · intro _; apply pwpn_nil; apply pwpn_nil; apply pwpn_i32Const; apply pwpn_nil
          exact pwpn_defEqPost_single A3 (KnotFrame.trans hF0 (KnotFrame.trans hFT (KnotFrame.trans hF1 (KnotFrame.trans hF2 hF3)))) hI3 (fun h => absurd rfl h)
  have hSameBody : ∀ {mS gS} (AS : ArenaValid mS gS env lctx), KnotFrame A AS → Inv AS → ∀ (lS : Nat → UInt32),
      lS 3 = locs 3 → lS 4 = locs 4 → lS 7 = (A.denoteExpr (locs 3)).tag → (A.denoteExpr (locs 3)).tag = (A.denoteExpr (locs 4)).tag →
      PWPn allKernelEnv n ((match body_r2_is_def_eq_core.instrs.getD 104 .nop with | Instr.ifElse _ tb _ => tb | _ => []).drop 3)
        ⟨lS, gS, mS, [lS 7, lS 4, lS 3]⟩ (fun c st1 => match c with
          | .normal | .br 0 => PWPn allKernelEnv n (body_r2_is_def_eq_core.instrs.drop 105) st1 (DefEqPost Inv A0 e1 e2)
          | .br (d + 1) => DefEqPost Inv A0 e1 e2 (.br d) st1 | .ret => DefEqPost Inv A0 e1 e2 .ret st1) := by
    intro mS gS AS hFS hIS lS hl3 hl4 hl7 htagEq0
    dsimp only [body_r2_is_def_eq_core, List.getD, List.drop, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    have ⟨h1VS, h1DS⟩ := hFS.1.1 (locs 3) hw1V; have ⟨h2VS, h2DS⟩ := hFS.1.1 (locs 4) hw2V
    have htagEq : (AS.denoteExpr (locs 3)).tag = (AS.denoteExpr (locs 4)).tag := by rw [h1DS, h2DS, htagEq0]
    rw [hl3, hl4, hl7, ← h1DS]
    refine pwpn_call_r2_def_eq_leaf C.hLevelEquiv C.hNatBeq C.hStrEq AS hIS h1VS h2VS htagEq fun m1 g1 A1 r1 hF1 hI1 hr1 => ?_
    have ⟨h1V1, h1D1⟩ := hF1.1.1 (locs 3) h1VS; have ⟨h2V1, h2D1⟩ := hF1.1.1 (locs 4) h2VS
    have hSU1 : ∀ {mF gF} (AF : ArenaValid mF gF env lctx), KnotFrame A1 AF → Inv AF →
        PWPn allKernelEnv n (body_r2_is_def_eq_core.instrs.drop 105) ⟨setAt lS 15 r1, gF, mF, []⟩ (DefEqPost Inv A0 e1 e2) := by
      intro mF gF AF hFF hIF; dsimp only [body_r2_is_def_eq_core, List.drop]
      apply pwpn_localGet; apply pwpn_i32Eqz; apply pwpn_ifElse
      · intro _; apply pwpn_localGet; apply pwpn_localGet
        exact hStructUnit AF (KnotFrame.trans hFS (KnotFrame.trans hF1 hFF)) hIF _ (by simp [setAt, hl3]) (by simp [setAt, hl4])
      · intro _; apply pwpn_nil; apply pwpn_i32Const; apply pwpn_nil
        exact pwpn_defEqPost_single AF (KnotFrame.trans hF0 (KnotFrame.trans hFS (KnotFrame.trans hF1 hFF))) hIF (fun h => absurd rfl h)
    let tb104 : List Instr := match body_r2_is_def_eq_core.instrs.getD 104 .nop with | Instr.ifElse _ tb _ => tb | _ => []
    let sameQ : CtrlPred := fun c st1 => match c with
      | .normal | .br 0 => PWPn allKernelEnv n (body_r2_is_def_eq_core.instrs.drop 105) st1 (DefEqPost Inv A0 e1 e2)
      | .br (d + 1) => DefEqPost Inv A0 e1 e2 (.br d) st1 | .ret => DefEqPost Inv A0 e1 e2 .ret st1
    have hTag10 : ∀ {mF gF} (AF : ArenaValid mF gF env lctx), KnotFrame A1 AF → Inv AF →
        PWPn allKernelEnv n (tb104.drop 29) ⟨setAt lS 15 r1, gF, mF, []⟩ sameQ := by
      intro mF gF AF hFF hIF; dsimp only [tb104, body_r2_is_def_eq_core, List.getD, List.drop, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, sameQ]
      have ⟨h1VF, h1DF⟩ := hFF.1.1 (locs 3) h1V1; have ⟨h2VF, h2DF⟩ := hFF.1.1 (locs 4) h2V1
      apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Eq; apply pwpn_ifElse
      · intro ht10; simp only [setAt, show (7 == 15) = false from rfl, Bool.false_eq_true, ↓reduceIte] at ht10
        have ht10E : (AF.denoteExpr (locs 3)).tag = 10 := by rw [h1DF, h1D1, h1DS, ← hl7]; exact pwpn_eq_of_bool_true ht10
        have ht10E2 : (AF.denoteExpr (locs 4)).tag = 10 := by rw [h2DF, h2D1, ← htagEq, ← h1D1, ← h1DF, ht10E]
        obtain ⟨hc1V, hd1P⟩ := pwpn_denote_tag10 AF h1VF ht10E; obtain ⟨hc2V, hd2P⟩ := pwpn_denote_tag10 AF h2VF ht10E2
        apply pwpn_localGet; simp only [setAt, show (3 == 15) = false from rfl, Bool.false_eq_true, ↓reduceIte, hl3]; refine pwpn_call_expr_a AF h1VF ?_
        apply pwpn_localGet; simp only [setAt, show (4 == 15) = false from rfl, Bool.false_eq_true, ↓reduceIte, hl4]; refine pwpn_call_expr_a AF h2VF ?_; apply pwpn_i32Eq
        apply pwpn_localGet; simp only [setAt, show (3 == 15) = false from rfl, Bool.false_eq_true, ↓reduceIte, hl3]; refine pwpn_call_expr_b AF h1VF ?_
        apply pwpn_localGet; simp only [setAt, show (4 == 15) = false from rfl, Bool.false_eq_true, ↓reduceIte, hl4]; refine pwpn_call_expr_b AF h2VF ?_; apply pwpn_i32Eq
        apply pwpn_i32And; apply pwpn_ifElse
        · intro hab
          have ⟨haB, hbB⟩ : mF.read32 (exprAddr (locs 3) + 4) = mF.read32 (exprAddr (locs 4) + 4) ∧
              mF.read32 (exprAddr (locs 3) + 8) = mF.read32 (exprAddr (locs 4) + 8) := by
            cases ha : (mF.read32 (exprAddr (locs 3) + 4) == mF.read32 (exprAddr (locs 4) + 4)) <;>
            cases hb : (mF.read32 (exprAddr (locs 3) + 8) == mF.read32 (exprAddr (locs 4) + 8)) <;>
            simp [ha, hb, boolToU32] at hab ⊢
            exact ⟨beq_iff_eq.mp ha, beq_iff_eq.mp hb⟩
          apply pwpn_localGet; simp only [setAt, show (3 == 15) = false from rfl, Bool.false_eq_true, ↓reduceIte, hl3]; refine pwpn_call_expr_c AF h1VF ?_
          apply pwpn_localGet; simp only [setAt, show (4 == 15) = false from rfl, Bool.false_eq_true, ↓reduceIte, hl4]; refine pwpn_call_expr_c AF h2VF ?_
          refine pwpn_call_is_def_eq_knot ih AF hIF hc1V hc2V fun m2 g2 A2 r2 hF2 hI2 hr2 => ?_; apply pwpn_ifElse
          · intro hnz; apply pwpn_i32Const; apply pwpn_ret
            exact pwpn_defEqPost_single A2 (KnotFrame.trans hF0 (KnotFrame.trans hFS (KnotFrame.trans hF1 (KnotFrame.trans hFF hF2)))) hI2
              (fun _ => hcl (by rw [← h1DS, ← h2DS, ← h1D1, ← h2D1, ← h1DF, ← h2DF, hd1P, hd2P, haB, hbB]; exact C.hProjCong (hr2 (pwpn_ne0_of_bne_true hnz))))
          · intro _; apply pwpn_nil; apply pwpn_nil; apply pwpn_nil; apply pwpn_nil; exact hSU1 A2 (KnotFrame.trans hFF hF2) hI2
        · intro _; apply pwpn_nil; apply pwpn_nil; apply pwpn_nil; exact hSU1 AF hFF hIF
      · intro _; apply pwpn_nil; apply pwpn_nil; exact hSU1 AF hFF hIF
    have hTag56 : ∀ {mF gF} (AF : ArenaValid mF gF env lctx), KnotFrame A1 AF → Inv AF →
        PWPn allKernelEnv n (tb104.drop 21) ⟨setAt lS 15 r1, gF, mF, []⟩ sameQ := by
      intro mF gF AF hFF hIF; dsimp only [tb104, body_r2_is_def_eq_core, List.getD, List.drop, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
      have ⟨h1VF, h1DF⟩ := hFF.1.1 (locs 3) h1V1; have ⟨h2VF, h2DF⟩ := hFF.1.1 (locs 4) h2V1
      apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Eq; apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Eq; apply pwpn_i32Or; apply pwpn_ifElse
      · intro _; apply pwpn_localGet; apply pwpn_localGet; apply pwpn_localGet
        simp only [setAt, show (3 == 15) = false from rfl, show (4 == 15) = false from rfl, Bool.false_eq_true, ↓reduceIte, hl3, hl4]
        refine C.hBinding AF hIF h1VF h2VF fun m2 g2 A2 r2 hF2 hI2 hr2 => ?_; apply pwpn_ifElse
        · intro hnz; apply pwpn_i32Const; apply pwpn_ret
          exact pwpn_defEqPost_single A2 (KnotFrame.trans hF0 (KnotFrame.trans hFS (KnotFrame.trans hF1 (KnotFrame.trans hFF hF2)))) hI2
            (fun _ => hcl (by rw [← h1DS, ← h2DS, ← h1D1, ← h2D1, ← h1DF, ← h2DF]; exact hr2 (pwpn_ne0_of_bne_true hnz)))
        · intro _; apply pwpn_nil; apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Eq; apply pwpn_ifElse
          · intro _; apply pwpn_i32Const; apply pwpn_ret
            exact pwpn_defEqPost_single A2 (KnotFrame.trans hF0 (KnotFrame.trans hFS (KnotFrame.trans hF1 (KnotFrame.trans hFF hF2)))) hI2 (fun h => absurd rfl h)
          · intro _; apply pwpn_nil; apply pwpn_nil; exact hTag10 A2 (KnotFrame.trans hFF hF2) hI2
      · intro _; apply pwpn_nil; exact hTag10 AF hFF hIF
    have hTag4 : ∀ {mF gF} (AF : ArenaValid mF gF env lctx), KnotFrame A1 AF → Inv AF →
        PWPn allKernelEnv n (tb104.drop 17) ⟨setAt lS 15 r1, gF, mF, []⟩ sameQ := by
      intro mF gF AF hFF hIF; dsimp only [tb104, body_r2_is_def_eq_core, List.getD, List.drop, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
      have ⟨h1VF, h1DF⟩ := hFF.1.1 (locs 3) h1V1; have ⟨h2VF, h2DF⟩ := hFF.1.1 (locs 4) h2V1
      apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Eq; apply pwpn_ifElse
      · intro _; apply pwpn_localGet; apply pwpn_localGet; apply pwpn_i32Const
        simp only [setAt, show (3 == 15) = false from rfl, show (4 == 15) = false from rfl, Bool.false_eq_true, ↓reduceIte, hl3, hl4]
        refine C.hSpine AF hIF h1VF h2VF fun m2 g2 A2 r2 hF2 hI2 hr2 => ?_; apply pwpn_ifElse
        · intro hnz; apply pwpn_i32Const; apply pwpn_ret
          exact pwpn_defEqPost_single A2 (KnotFrame.trans hF0 (KnotFrame.trans hFS (KnotFrame.trans hF1 (KnotFrame.trans hFF hF2)))) hI2
            (fun _ => hcl (by rw [← h1DS, ← h2DS, ← h1D1, ← h2D1, ← h1DF, ← h2DF]; exact hr2 (pwpn_ne0_of_bne_true hnz)))
        · intro _; apply pwpn_nil; apply pwpn_nil; exact hTag56 A2 (KnotFrame.trans hFF hF2) hI2
      · intro _; apply pwpn_nil; exact hTag56 AF hFF hIF
    have hTag3 : ∀ {mF gF} (AF : ArenaValid mF gF env lctx), KnotFrame A1 AF → Inv AF →
        PWPn allKernelEnv n (tb104.drop 13) ⟨setAt lS 15 r1, gF, mF, []⟩ sameQ := by
      intro mF gF AF hFF hIF; dsimp only [tb104, body_r2_is_def_eq_core, List.getD, List.drop, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
      have ⟨h1VF, h1DF⟩ := hFF.1.1 (locs 3) h1V1; have ⟨h2VF, h2DF⟩ := hFF.1.1 (locs 4) h2V1
      apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Eq; apply pwpn_ifElse
      · intro ht3; simp only [setAt, show (7 == 15) = false from rfl, Bool.false_eq_true, ↓reduceIte] at ht3
        have ht3E : (AF.denoteExpr (locs 3)).tag = 3 := by rw [h1DF, h1D1, h1DS, ← hl7]; exact pwpn_eq_of_bool_true ht3
        have ht3E2 : (AF.denoteExpr (locs 4)).tag = 3 := by rw [h2DF, h2D1, ← htagEq, ← h1D1, ← h1DF, ht3E]
        obtain ⟨ht3m1, ls1, hd1C⟩ := pwpn_denote_tag3 AF h1VF ht3E
        obtain ⟨ht3m2, ls2, hd2C⟩ := pwpn_denote_tag3 AF h2VF ht3E2
        apply pwpn_localGet; simp only [setAt, show (3 == 15) = false from rfl, Bool.false_eq_true, ↓reduceIte, hl3]; refine pwpn_call_expr_a AF h1VF ?_
        apply pwpn_localGet; simp only [setAt, show (4 == 15) = false from rfl, Bool.false_eq_true, ↓reduceIte, hl4]; refine pwpn_call_expr_a AF h2VF ?_; apply pwpn_i32Eq
        apply pwpn_localGet; simp only [setAt, show (3 == 15) = false from rfl, Bool.false_eq_true, ↓reduceIte, hl3]; refine pwpn_call_expr_b AF h1VF ?_
        apply pwpn_localGet; simp only [setAt, show (3 == 15) = false from rfl, Bool.false_eq_true, ↓reduceIte, hl3]; refine pwpn_call_expr_c AF h1VF ?_
        apply pwpn_localGet; simp only [setAt, show (4 == 15) = false from rfl, Bool.false_eq_true, ↓reduceIte, hl4]; refine pwpn_call_expr_b AF h2VF ?_
        apply pwpn_localGet; simp only [setAt, show (4 == 15) = false from rfl, Bool.false_eq_true, ↓reduceIte, hl4]; refine pwpn_call_expr_c AF h2VF ?_
        refine pwpn_call_r2_levels_equiv C.hLevelEquiv AF h1VF h2VF hd1C hd2C
          (C.hConstLvlValid AF hIF _ h1VF ht3m1) (C.hConstLvlValid AF hIF _ h2VF ht3m2) fun r2 hr2 => ?_
        apply pwpn_i32And; apply pwpn_ifElse
        · intro hboth; obtain ⟨hnmEq, hr2ne⟩ := pwpn_eq_and_ne0 hboth; apply pwpn_i32Const; apply pwpn_ret
          exact pwpn_defEqPost_single AF (KnotFrame.trans hF0 (KnotFrame.trans hFS (KnotFrame.trans hF1 hFF))) hIF
            (fun _ => hcl (by rw [← h1DS, ← h2DS, ← h1D1, ← h2D1, ← h1DF, ← h2DF, hd1C, hd2C, hnmEq]; exact Spec.IsDefEq.const (hr2 hr2ne)))
        · intro _; apply pwpn_nil; apply pwpn_nil; exact hTag4 AF hFF hIF
      · intro _; apply pwpn_nil; exact hTag4 AF hFF hIF
    apply pwpn_localSet; apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32GeS; apply pwpn_ifElse
    · intro hge; simp only [setAt, beq_self_eq_true, ↓reduceIte] at hge
      apply pwpn_localGet; apply pwpn_ret; simp only [setAt, beq_self_eq_true, ↓reduceIte]
      exact pwpn_defEqPost_single A1 (KnotFrame.trans hF0 (KnotFrame.trans hFS hF1)) hI1
        (fun hnz => hcl (by rw [← h1DS, ← h2DS]; exact hr1 (pwpn_toInt32_ge0 hge) hnz))
    · intro _; apply pwpn_nil; apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Eq; apply pwpn_ifElse
      · intro ht1; simp only [setAt, show (7 == 15) = false from rfl, Bool.false_eq_true, ↓reduceIte] at ht1
        have ht1E : (A1.denoteExpr (locs 3)).tag = 1 := by rw [h1D1, h1DS, ← hl7]; exact pwpn_eq_of_bool_true ht1
        have ht1E2 : (A1.denoteExpr (locs 4)).tag = 1 := by rw [h2D1, ← htagEq, ← h1D1, ht1E]
        apply pwpn_localGet; simp only [setAt, show (3 == 15) = false from rfl, Bool.false_eq_true, ↓reduceIte, hl3]
        refine pwpn_call_expr_a A1 h1V1 ?_
        apply pwpn_localGet; simp only [setAt, show (4 == 15) = false from rfl, Bool.false_eq_true, ↓reduceIte, hl4]
        refine pwpn_call_expr_a A1 h2V1 ?_; apply pwpn_i32Eq; apply pwpn_ifElse
        · intro haq; apply pwpn_i32Const; apply pwpn_ret
          exact pwpn_defEqPost_single A1 (KnotFrame.trans hF0 (KnotFrame.trans hFS hF1)) hI1
            (fun _ => hcl (by rw [← h1DS, ← h2DS, ← h1D1, ← h2D1, pwpn_denote_tag1 A1 h1V1 ht1E, pwpn_denote_tag1 A1 h2V1 ht1E2, pwpn_eq_of_bool_true haq]; exact Spec.IsDefEq.refl _))
        · intro _; apply pwpn_nil; apply pwpn_nil; exact hTag3 A1 (KnotFrame.refl A1) hI1
      · intro _; apply pwpn_nil; exact hTag3 A1 (KnotFrame.refl A1) hI1
  have hAfterEta : ∀ {mE gE} (AE : ArenaValid mE gE env lctx), KnotFrame A AE → Inv AE →
      PWPn allKernelEnv n (body_r2_is_def_eq_core.instrs.drop 69)
        ⟨setAt (setAt locs 7 (A.denoteExpr (locs 3)).tag) 8 (A.denoteExpr (locs 4)).tag, gE, mE, []⟩ (DefEqPost Inv A0 e1 e2) := by
    intro mE gE AE hFE hIE; dsimp only [body_r2_is_def_eq_core, List.drop]
    have ⟨h1VE, h1DE⟩ := hFE.1.1 (locs 3) hw1V; have ⟨h2VE, h2DE⟩ := hFE.1.1 (locs 4) hw2V
    apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Eq; apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Ne; apply pwpn_i32And; apply pwpn_ifElse
    · intro _; apply pwpn_localGet; apply pwpn_localGet
      simp only [setAt, show (3 == 8) = false from rfl, show (3 == 7) = false from rfl, show (4 == 8) = false from rfl, show (4 == 7) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      refine C.hLitNat AE hIE h1VE h2VE fun m1 g1 A1 r1 hF1 hI1 hr1 => ?_; apply pwpn_ret
      exact pwpn_defEqPost_single A1 (KnotFrame.trans hF0 (KnotFrame.trans hFE hF1)) hI1 (fun hnz => hcl (by rw [← h1DE, ← h2DE]; exact hr1 hnz))
    · intro _; apply pwpn_nil; apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Ne; apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Eq; apply pwpn_i32And; apply pwpn_ifElse
      · intro _; apply pwpn_localGet; apply pwpn_localGet
        simp only [setAt, show (3 == 8) = false from rfl, show (3 == 7) = false from rfl, show (4 == 8) = false from rfl, show (4 == 7) = false from rfl, Bool.false_eq_true, ↓reduceIte]
        refine C.hLitNat AE hIE h2VE h1VE fun m1 g1 A1 r1 hF1 hI1 hr1 => ?_; apply pwpn_ret
        exact pwpn_defEqPost_single A1 (KnotFrame.trans hF0 (KnotFrame.trans hFE hF1)) hI1 (fun hnz => hcl (Spec.IsDefEq.symm (by rw [← h1DE, ← h2DE]; exact hr1 hnz)))
      · intro _; apply pwpn_nil; apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Eq; apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Ne; apply pwpn_i32And; apply pwpn_ifElse
        · intro _; apply pwpn_localGet; apply pwpn_localGet
          simp only [setAt, show (3 == 8) = false from rfl, show (3 == 7) = false from rfl, show (4 == 8) = false from rfl, show (4 == 7) = false from rfl, Bool.false_eq_true, ↓reduceIte]
          refine C.hLitStr AE hIE h1VE h2VE fun m1 g1 A1 r1 hF1 hI1 hr1 => ?_; apply pwpn_ret
          exact pwpn_defEqPost_single A1 (KnotFrame.trans hF0 (KnotFrame.trans hFE hF1)) hI1 (fun hnz => hcl (by rw [← h1DE, ← h2DE]; exact hr1 hnz))
        · intro _; apply pwpn_nil; apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Ne; apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Eq; apply pwpn_i32And; apply pwpn_ifElse
          · intro _; apply pwpn_localGet; apply pwpn_localGet
            simp only [setAt, show (3 == 8) = false from rfl, show (3 == 7) = false from rfl, show (4 == 8) = false from rfl, show (4 == 7) = false from rfl, Bool.false_eq_true, ↓reduceIte]
            refine C.hLitStr AE hIE h2VE h1VE fun m1 g1 A1 r1 hF1 hI1 hr1 => ?_; apply pwpn_ret
            exact pwpn_defEqPost_single A1 (KnotFrame.trans hF0 (KnotFrame.trans hFE hF1)) hI1 (fun hnz => hcl (Spec.IsDefEq.symm (by rw [← h1DE, ← h2DE]; exact hr1 hnz)))
          · intro _; apply pwpn_nil; apply pwpn_localGet; apply pwpn_localGet; apply pwpn_i32Eq; apply pwpn_ifElse
            · intro hteq; simp only [setAt, show (7 == 8) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hteq
              apply pwpn_localGet; apply pwpn_localGet; apply pwpn_localGet
              exact hSameBody AE hFE hIE _ (by simp [setAt]) (by simp [setAt]) (by simp [setAt]) (pwpn_eq_of_bool_true hteq)
            · intro _; apply pwpn_nil; apply pwpn_localGet; apply pwpn_i32Eqz; apply pwpn_ifElse
              · intro _; apply pwpn_localGet; apply pwpn_localGet
                exact hStructUnit AE hFE hIE _ (by simp [setAt]) (by simp [setAt])
              · intro _; apply pwpn_nil; apply pwpn_i32Const; apply pwpn_nil
                exact pwpn_defEqPost_single AE (KnotFrame.trans hF0 hFE) hIE (fun h => absurd rfl h)
  dsimp only [body_r2_is_def_eq_core, List.drop]
  apply pwpn_localGet; apply pwpn_localGet; apply pwpn_i32Eq; apply pwpn_ifElse
  · intro heq; apply pwpn_i32Const; apply pwpn_ret
    exact pwpn_defEqPost_single A hF0 hI (fun _ => hcl (by rw [pwpn_eq_of_bool_true heq]; exact Spec.IsDefEq.refl _))
  · intro _; apply pwpn_nil; apply pwpn_localGet; refine pwpn_call_expr_tag A hw1V ?_; apply pwpn_localSet
    apply pwpn_localGet; simp only [setAt, show (4 == 7) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    refine pwpn_call_expr_tag A hw2V ?_; apply pwpn_localSet
    have hEta2 : ∀ {m1 g1} (A1 : ArenaValid m1 g1 env lctx), KnotFrame A A1 → Inv A1 →
        PWPn allKernelEnv n (body_r2_is_def_eq_core.instrs.drop 61)
          ⟨setAt (setAt locs 7 (A.denoteExpr (locs 3)).tag) 8 (A.denoteExpr (locs 4)).tag, g1, m1, []⟩ (DefEqPost Inv A0 e1 e2) := by
      intro m1 g1 A1 hF1 hI1; dsimp only [body_r2_is_def_eq_core, List.drop]
      have ⟨h1V1, h1D1⟩ := hF1.1.1 (locs 3) hw1V; have ⟨h2V1, h2D1⟩ := hF1.1.1 (locs 4) hw2V
      apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Ne; apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Eq; apply pwpn_i32And; apply pwpn_ifElse
      · intro _; apply pwpn_localGet; apply pwpn_localGet
        simp only [setAt, show (3 == 8) = false from rfl, show (3 == 7) = false from rfl, show (4 == 8) = false from rfl, show (4 == 7) = false from rfl, Bool.false_eq_true, ↓reduceIte]
        refine C.hEta A1 hI1 h2V1 h1V1 fun m2 g2 A2 r2 hF2 hI2 hr2 => ?_; apply pwpn_ifElse
        · intro hnz; apply pwpn_i32Const; apply pwpn_ret
          exact pwpn_defEqPost_single A2 (KnotFrame.trans hF0 (KnotFrame.trans hF1 hF2)) hI2
            (fun _ => hcl (Spec.IsDefEq.symm (by rw [← h1D1, ← h2D1]; exact hr2 (pwpn_ne0_of_bne_true hnz))))
        · intro _; apply pwpn_nil; apply pwpn_nil; exact hAfterEta A2 (KnotFrame.trans hF1 hF2) hI2
      · intro _; apply pwpn_nil; exact hAfterEta A1 hF1 hI1
    apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Eq; apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Ne; apply pwpn_i32And; apply pwpn_ifElse
    · intro _; apply pwpn_localGet; apply pwpn_localGet
      simp only [setAt, show (3 == 8) = false from rfl, show (3 == 7) = false from rfl, show (4 == 8) = false from rfl, show (4 == 7) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      refine C.hEta A hI hw1V hw2V fun m1 g1 A1 r1 hF1 hI1 hr1 => ?_; apply pwpn_ifElse
      · intro hnz; apply pwpn_i32Const; apply pwpn_ret
        exact pwpn_defEqPost_single A1 (KnotFrame.trans hF0 hF1) hI1 (fun _ => hcl (hr1 (pwpn_ne0_of_bne_true hnz)))
      · intro _; apply pwpn_nil; apply pwpn_nil; exact hEta2 A1 hF1 hI1
    · intro _; apply pwpn_nil; exact hEta2 A (KnotFrame.refl A) hI

end Proofs.WhnfDefEqSound
