import Proofs.VerticalF3Split.CoreContracts

namespace Proofs.VerticalF3

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated.Vertical
open Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf Proofs.VerticalMid
open VerticalSoundness Proofs.VerticalF2 VerticalSoundnessF2

-- =============================================================================
-- 5. Real Wasm32 `$whnf` (196), `$is_def_eq` (212), `$is_def_eq_types` (213),
--    `$chk_require_def_eq_types` (246), `$chk_infer_lam` (250), `$chk_infer_forall` (251)
-- =============================================================================

/-- Real Wasm32 `$whnf` (func 196) evaluation soundness over `ByteMem`. -/
theorem eval_whnf_f3_sound {envM : ModuleEnv} (hwhnf : WhnfEvalContract envM)
    {f : Nat} {m : ByteMem} {g : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx) {e w : UInt32} {cc : Control} {st' : ByteState}
    (heV : A.exprValid e) (heFast : Proofs.DeclAlloc.WhnfFastPath (A.denoteExpr e))
    (hev : byteEvalInstrs envM f whnfInstrs
      { locals := initLocals [e], globals := g, mem := m, stack := [] } = .ok cc st')
    (htake : takeResults 1 st'.stack = some [w]) (hw0 : w ≠ 0) :
    st'.globals = g ∧
    memAgreeOn m st'.mem 0x2C 0x35000000 ∧
    memAgreeOn m st'.mem 0x35201800 0x35202000 ∧
    (∃ A' : ArenaValid st'.mem st'.globals env lctx,
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr ∧
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel) ∧
    A.exprValid w ∧
    Spec.IsDefEq env lctx (A.denoteExpr e) (A.denoteExpr w) := by
  unfold whnfInstrs at hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  obtain ⟨_, _, hev⟩ := step_i32Const hev
  have hl0 : initLocals [e] 0 = e := rfl
  rw [hl0] at hev
  obtain ⟨spec, body, henv, hdec⟩ := call_inv_spec_body hev
  obtain ⟨fc, _, args, _, resSt, ret, cc1, _, _, hp, _, hc, ht, hev⟩ :=
    step_call henv hdec hev
  have ⟨hnp, hnr⟩ := hwhnf.1 spec henv
  rw [hnp] at hp; simp only [popArgs] at hp
  obtain ⟨hargs, hcs⟩ := Prod.mk.inj (Option.some.inj hp)
  rw [← hargs] at hc; rw [← hcs] at hev
  obtain ⟨_, rfl⟩ := step_nil hev
  rw [hnr] at ht
  obtain ⟨r0, rfl⟩ := takeResults_one_eq_some ht
  simp only [List.append_nil, takeResults] at htake
  have hreq : r0 = w := (List.cons.inj (Option.some.inj htake)).1
  subst hreq
  simp only [List.nil_append, List.cons_append] at hc
  exact hwhnf.2 fc m g env lctx A e r0 spec body cc1 resSt henv hdec heV heFast hc
    (by rw [hnr]; exact ht) hw0

/-- **Flagship Theorem F3-1 (`whnf_f3_sound`)**:
    Executing real extracted Wasm32 `$whnf` (func 187, `rawBody_whnf`) on a valid expression `e`
    returning `w ≠ 0` preserves `ArenaValid` AND proves `Spec.IsDefEq env lctx (denoteExpr e) (denoteExpr w)`. -/
theorem whnf_f3_sound {envM : ModuleEnv} (hwhnf : WhnfEvalContract envM)
    {f : Nat} {m m' : ByteMem} {g g' : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx) {e w : UInt32} (heV : A.exprValid e)
    (heFast : Proofs.DeclAlloc.WhnfFastPath (A.denoteExpr e)) (hw0 : w ≠ 0)
    (hExec : byteExecRaw envM f rawBody_whnf [e] g m = some ([w], g', m')) :
    g' = g ∧
    memAgreeOn m m' 0x2C 0x35000000 ∧
    memAgreeOn m m' 0x35201800 0x35202000 ∧
    (∃ A' : ArenaValid m' g' env lctx,
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr ∧
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel) ∧
    A.exprValid w ∧
    Spec.IsDefEq env lctx (A.denoteExpr e) (A.denoteExpr w) := by
  obtain ⟨_, st', _, hev, hstk, hg', hm'⟩ := byteExecRaw_inv decode_whnf hExec
  rw [← hg', ← hm']
  exact eval_whnf_f3_sound hwhnf A heV heFast hev (by simp [hstk, takeResults]) hw0

/-- F3 WHNF reduction soundness bundle: beta `(λ : A, b) a ↦ b[0 := a]`, zeta `let`,
    `MData` strip, and delta unfolding of `Def`s all preserve `Spec.IsDefEq`. -/
theorem whnf_reduction_rules_f3 (env : VEnv) (lctx : VLctx) :
    (∀ n dom body arg bi,
      Spec.IsDefEq env lctx (.app (.lam n dom body bi) arg) (body.instantiate1 arg)) ∧
    (∀ n ty val body,
      Spec.IsDefEq env lctx (.letE n ty val body) (body.instantiate1 val)) ∧
    (∀ e, Spec.IsDefEq env lctx (.mdata e) e) ∧
    (∀ c lp ty val hints ls,
      VEnv.find? env c = some (.defn c lp ty val hints) →
      ls.length = lp.length →
      Spec.IsDefEq env lctx (.const c ls) (val.substLevels lp ls)) :=
  ⟨fun n dom body arg bi => .beta n dom body arg bi,
   fun n ty val body => .zeta n ty val body,
   fun e => .mdata e,
   fun _ _ _ _ _ _ hf hlen => .delta hf hlen⟩

/-- Real Wasm32 `$is_def_eq` (func 212) evaluation soundness over `ByteMem`. -/
theorem eval_is_def_eq_f3_sound {envM : ModuleEnv} (hde : DefEqCachedContract envM)
    {f : Nat} {m : ByteMem} {g : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx) {e1 e2 r : UInt32} {cc : Control} {st' : ByteState}
    (he1 : A.exprValid e1) (he2 : A.exprValid e2)
    (hev : byteEvalInstrs envM f isDefEqInstrs
      { locals := initLocals [e1, e2], globals := g, mem := m, stack := [] } = .ok cc st')
    (htake : takeResults 1 st'.stack = some [r]) (hr0 : r ≠ 0) :
    st'.globals = g ∧
    memAgreeOn m st'.mem 0x2C 0x35000000 ∧
    memAgreeOn m st'.mem 0x35201800 0x35202000 ∧
    (∃ A' : ArenaValid st'.mem st'.globals env lctx,
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr ∧
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel) ∧
    Spec.IsDefEq env lctx (A.denoteExpr e1) (A.denoteExpr e2) := by
  unfold isDefEqInstrs at hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  obtain ⟨_, _, hev⟩ := step_i32Const hev
  have hl : initLocals [e1, e2] 0 = e1 ∧ initLocals [e1, e2] 1 = e2 := ⟨rfl, rfl⟩
  rw [hl.1, hl.2] at hev
  obtain ⟨spec, body, henv, hdec⟩ := call_inv_spec_body hev
  obtain ⟨fc, _, args, _, resSt, ret, cc1, _, _, hp, _, hc, ht, hev⟩ :=
    step_call henv hdec hev
  have ⟨hnp, hnr⟩ := hde.1 spec henv
  rw [hnp] at hp; simp only [popArgs] at hp
  obtain ⟨hargs, hcs⟩ := Prod.mk.inj (Option.some.inj hp)
  rw [← hargs] at hc; rw [← hcs] at hev
  obtain ⟨_, rfl⟩ := step_nil hev
  rw [hnr] at ht
  obtain ⟨r0, rfl⟩ := takeResults_one_eq_some ht
  simp only [List.append_nil, takeResults] at htake
  have hreq : r0 = r := (List.cons.inj (Option.some.inj htake)).1
  subst hreq
  simp only [List.nil_append, List.cons_append] at hc
  exact hde.2 fc m g env lctx A e1 e2 0 r0 spec body cc1 resSt henv hdec he1 he2 hc
    (by rw [hnr]; exact ht) hr0

/-- **Flagship Theorem F3-2 (`is_def_eq_f3_sound`)**:
    Executing real extracted Wasm32 `$is_def_eq` (func 212, `rawBody_is_def_eq`) on valid `(e1, e2)`
    returning `[1]` preserves `ArenaValid` AND proves `Spec.IsDefEq env lctx (denoteExpr e1) (denoteExpr e2)`. -/
theorem is_def_eq_f3_sound {envM : ModuleEnv} (hde : DefEqCachedContract envM)
    {f : Nat} {m m' : ByteMem} {g g' : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx) {e1 e2 : UInt32} (he1 : A.exprValid e1) (he2 : A.exprValid e2)
    (hExec : byteExecRaw envM f rawBody_is_def_eq [e1, e2] g m = some ([1], g', m')) :
    g' = g ∧
    memAgreeOn m m' 0x2C 0x35000000 ∧
    memAgreeOn m m' 0x35201800 0x35202000 ∧
    (∃ A' : ArenaValid m' g' env lctx,
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr ∧
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel) ∧
    Spec.IsDefEq env lctx (A.denoteExpr e1) (A.denoteExpr e2) := by
  obtain ⟨_, st', _, hev, hstk, hg', hm'⟩ := byteExecRaw_inv decode_is_def_eq hExec
  rw [← hg', ← hm']
  exact eval_is_def_eq_f3_sound hde A (r := 1) he1 he2 hev (by simp [hstk, takeResults]) (by decide)

/-- Real Wasm32 `$is_def_eq_types` (func 213) evaluation soundness over `ByteMem`. -/
theorem eval_is_def_eq_types_f3_sound {envM : ModuleEnv} (hde : DefEqCachedContract envM)
    {f : Nat} {m : ByteMem} {g : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx) {e1 e2 r : UInt32} {cc : Control} {st' : ByteState}
    (he1 : A.exprValid e1) (he2 : A.exprValid e2)
    (hev : byteEvalInstrs envM f isDefEqTypesInstrs
      { locals := initLocals [e1, e2], globals := g, mem := m, stack := [] } = .ok cc st')
    (htake : takeResults 1 st'.stack = some [r]) (hr0 : r ≠ 0) :
    st'.globals = g ∧
    memAgreeOn m st'.mem 0x2C 0x35000000 ∧
    memAgreeOn m st'.mem 0x35201800 0x35202000 ∧
    (∃ A' : ArenaValid st'.mem st'.globals env lctx,
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr ∧
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel) ∧
    Spec.IsDefEq env lctx (A.denoteExpr e1) (A.denoteExpr e2) := by
  unfold isDefEqTypesInstrs at hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  obtain ⟨_, _, hev⟩ := step_i32Const hev
  have hl : initLocals [e1, e2] 0 = e1 ∧ initLocals [e1, e2] 1 = e2 := ⟨rfl, rfl⟩
  rw [hl.1, hl.2] at hev
  obtain ⟨spec, body, henv, hdec⟩ := call_inv_spec_body hev
  obtain ⟨fc, _, args, _, resSt, ret, cc1, _, _, hp, _, hc, ht, hev⟩ :=
    step_call henv hdec hev
  have ⟨hnp, hnr⟩ := hde.1 spec henv
  rw [hnp] at hp; simp only [popArgs] at hp
  obtain ⟨hargs, hcs⟩ := Prod.mk.inj (Option.some.inj hp)
  rw [← hargs] at hc; rw [← hcs] at hev
  obtain ⟨_, rfl⟩ := step_nil hev
  rw [hnr] at ht
  obtain ⟨r0, rfl⟩ := takeResults_one_eq_some ht
  simp only [List.append_nil, takeResults] at htake
  have hreq : r0 = r := (List.cons.inj (Option.some.inj htake)).1
  subst hreq
  simp only [List.nil_append, List.cons_append] at hc
  exact hde.2 fc m g env lctx A e1 e2 1 r0 spec body cc1 resSt henv hdec he1 he2 hc
    (by rw [hnr]; exact ht) hr0

/-- Real Wasm32 `$is_def_eq_types` (func 213) top-level soundness on `byteExecRaw`. -/
theorem is_def_eq_types_f3_sound {envM : ModuleEnv} (hde : DefEqCachedContract envM)
    {f : Nat} {m m' : ByteMem} {g g' : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx) {e1 e2 : UInt32} (he1 : A.exprValid e1) (he2 : A.exprValid e2)
    (hExec : byteExecRaw envM f rawBody_is_def_eq_types [e1, e2] g m = some ([1], g', m')) :
    g' = g ∧
    memAgreeOn m m' 0x2C 0x35000000 ∧
    memAgreeOn m m' 0x35201800 0x35202000 ∧
    (∃ A' : ArenaValid m' g' env lctx,
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr ∧
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel) ∧
    Spec.IsDefEq env lctx (A.denoteExpr e1) (A.denoteExpr e2) := by
  obtain ⟨_, st', _, hev, hstk, hg', hm'⟩ := byteExecRaw_inv decode_is_def_eq_types hExec
  rw [← hg', ← hm']
  exact eval_is_def_eq_types_f3_sound hde A (r := 1) he1 he2 hev (by simp [hstk, takeResults]) (by decide)

/-- Complete F3 `Spec.IsDefEq` structural closure: reflexivity, symmetry, transitivity,
    WHNF (beta/zeta/delta/mdata), structural `App`/`Lam`/`ForallE`/`Sort`,
    proof irrelevance (`proofIrrel`), and function eta (`eta`). -/
theorem is_def_eq_f3_closure (env : VEnv) (lctx : VLctx) :
    (∀ e, Spec.IsDefEq env lctx e e) ∧
    (∀ u v, u.isEquiv v → Spec.IsDefEq env lctx (.sort u) (.sort v)) ∧
    (∀ f1 f2 a1 a2, Spec.IsDefEq env lctx f1 f2 → Spec.IsDefEq env lctx a1 a2 →
      Spec.IsDefEq env lctx (.app f1 a1) (.app f2 a2)) ∧
    (∀ n1 n2 d1 d2 b1 b2 bi1 bi2 fid,
      Spec.IsDefEq env lctx d1 d2 → VLctx.find? lctx fid = none →
      b1.occursFVar fid = false → b2.occursFVar fid = false →
      Spec.IsDefEq env ({ fvarId := fid, type := d1, val? := none } :: lctx)
        (b1.instantiate1 (.fvar fid)) (b2.instantiate1 (.fvar fid)) →
      Spec.IsDefEq env lctx (.lam n1 d1 b1 bi1) (.lam n2 d2 b2 bi2)) ∧
    (∀ n1 n2 d1 d2 b1 b2 bi1 bi2 fid,
      Spec.IsDefEq env lctx d1 d2 → VLctx.find? lctx fid = none →
      b1.occursFVar fid = false → b2.occursFVar fid = false →
      Spec.IsDefEq env ({ fvarId := fid, type := d1, val? := none } :: lctx)
        (b1.instantiate1 (.fvar fid)) (b2.instantiate1 (.fvar fid)) →
      Spec.IsDefEq env lctx (.forallE n1 d1 b1 bi1) (.forallE n2 d2 b2 bi2)) ∧
    (∀ p h1 h2, Spec.HasType env lctx p (.sort .zero) →
      Spec.HasType env lctx h1 p → Spec.HasType env lctx h2 p →
      Spec.IsDefEq env lctx h1 h2) ∧
    (∀ n dom bodyTy f bi, Spec.HasType env lctx f (.forallE n dom bodyTy bi) →
      Spec.IsDefEq env lctx f (.lam n dom (.app (f.liftBVars 0 1) (.bvar 0)) bi)) :=
  ⟨.refl, fun _ _ h => .sort h, fun _ _ _ _ hf ha => .app hf ha,
   fun _ _ _ _ _ _ _ _ _ hd hfr hb1 hb2 hb => .lam hd hfr hb1 hb2 hb,
   fun _ _ _ _ _ _ _ _ _ hd hfr hb1 hb2 hb => .forallE hd hfr hb1 hb2 hb,
   fun _ _ _ hp h1 h2 => .proofIrrel hp h1 h2,
   fun _ _ _ _ _ hf => .eta hf⟩

/--
  Real Wasm32 `$chk_require_def_eq_types` (func 246) evaluation soundness — **F3 Generalized!**
  Handles BOTH pointer equality (`t1 = t2` ⇒ `IsDefEq.refl`) AND nontrivial definitional equality
  (`t1 ≠ t2` calling real `$is_def_eq_types` 213 ⇒ `Spec.IsDefEq env lctx (denoteExpr t1) (denoteExpr t2)`)!
-/
theorem eval_chk_require_def_eq_types_f3 {envM : ModuleEnv}
    (hext : ExtendsVerticalEnv envM) (hde : DefEqCachedContract envM)
    {f : Nat} {m : ByteMem} {g : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx) {t1 t2 res : UInt32} {cc : Control} {st' : ByteState}
    (ht1 : A.exprValid t1) (ht2 : A.exprValid t2)
    (hev : byteEvalInstrs envM f chkRequireDefEqTypesInstrs
      { locals := initLocals [t1, t2], globals := g, mem := m, stack := [] } = .ok cc st')
    (hresNe0 : res ≠ 0) (htake : takeResults 1 st'.stack = some [res]) :
    st'.globals = g ∧
    memAgreeOn m st'.mem 0x2C 0x35000000 ∧
    memAgreeOn m st'.mem 0x35201800 0x35202000 ∧
    (∃ A' : ArenaValid st'.mem st'.globals env lctx,
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr ∧
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel) ∧
    Spec.IsDefEq env lctx (A.denoteExpr t1) (A.denoteExpr t2) := by
  unfold chkRequireDefEqTypesInstrs at hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  obtain ⟨_, _, hev⟩ := step_i32Ne hev
  have hl : initLocals [t1, t2] 0 = t1 ∧ initLocals [t1, t2] 1 = t2 := ⟨rfl, rfl⟩
  rw [hl.1, hl.2] at hev
  by_cases heq : t1 = t2
  · subst heq
    obtain ⟨_, _, hev⟩ := step_ifElse_false_empty (by simp [boolToU32]) hev
    obtain ⟨_, _, hev⟩ := step_i32Const hev
    obtain ⟨_, rfl⟩ := step_nil hev
    exact ⟨rfl, memAgreeOn_refl _ _ _, memAgreeOn_refl _ _ _,
      ⟨A, rfl, rfl, rfl, rfl⟩, Spec.IsDefEq.refl _⟩
  · have hne : (boolToU32 (t1 != t2) != 0) = true := by
      have hbf : (t1 == t2) = false := beq_false_of_ne heq
      simp [bne, hbf, boolToU32]
    obtain ⟨_, _, _, _, _, _, hth, hrest⟩ := step_ifElse_true hne hev
    obtain ⟨_, _, hth⟩ := step_localGet hth
    obtain ⟨_, _, hth⟩ := step_localGet hth
    rw [hl.1, hl.2] at hth
    have henv213 : envM 204 = some { numParams := 2, numResults := 1, rawBytes := rawBody_is_def_eq_types } := by
      rw [hext 204 (by decide) (by decide)]; rfl
    obtain ⟨fcD, _, argsD, _, resStD, retD, ccD, _, _, hpD, _, hcD, htD, hth⟩ :=
      step_call henv213 decode_is_def_eq_types hth
    simp only [popArgs] at hpD
    obtain ⟨hargsD, hcsD⟩ := Prod.mk.inj (Option.some.inj hpD)
    rw [← hargsD] at hcD; rw [← hcsD] at hth
    obtain ⟨rD, rfl⟩ := takeResults_one_eq_some htD
    obtain ⟨_, _, hth⟩ := step_i32Eqz hth
    by_cases hrD : rD = 0
    · subst hrD
      obtain ⟨_, _, _, _, _, _, hthZ, hrestZ⟩ := step_ifElse_true (by decide) hth
      obtain ⟨_, _, hthZ⟩ := step_i32Const hthZ
      obtain ⟨_, _, hthZ⟩ := step_localGet hthZ
      obtain ⟨_, _, hthZ⟩ := step_localGet hthZ
      have henv4 : envM 4 = some { numParams := 3, numResults := 0, rawBytes := rawBody_set_error } := by
        rw [hext 4 (by decide) (by decide)]; rfl
      obtain ⟨_, _, _, _, _, _, _, _, _, hp4, _, _, ht4, hthZ⟩ :=
        step_call henv4 decode_set_error hthZ
      simp only [popArgs] at hp4
      obtain ⟨_, hcs4⟩ := Prod.mk.inj (Option.some.inj hp4)
      rw [← hcs4] at hthZ
      simp only [takeResults] at ht4; cases ht4
      obtain ⟨_, _, hthZ⟩ := step_i32Const hthZ
      obtain ⟨rfl, rfl⟩ := step_ret hthZ
      rcases hrestZ with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
      · cases h1
      · cases h1
      · cases h1
      · rcases hrest with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
        · cases h1
        · cases h1
        · cases h1
        · have h0r : (0 : UInt32) = res := by simpa [takeResults] using htake
          exact absurd h0r.symm hresNe0
    · have hrDF : (boolToU32 (rD == 0) != 0) = false := by rw [beq_false_of_ne hrD]; decide
      obtain ⟨_, _, hth⟩ := step_ifElse_false_empty hrDF hth
      obtain ⟨rfl, rfl⟩ := step_nil hth
      rcases hrest with ⟨_, htail⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨h1, _⟩
      · obtain ⟨_, _, htail⟩ := step_i32Const htail
        obtain ⟨_, rfl⟩ := step_nil htail
        simp only [List.nil_append, List.cons_append] at hcD
        obtain ⟨hgD, hm1D, hm2D, hAD, hDeq⟩ := eval_is_def_eq_types_f3_sound hde A ht1 ht2 hcD htD hrD
        exact ⟨hgD, hm1D, hm2D, hAD, hDeq⟩
      · cases h1
      · cases h1
      · cases h1

/-- Top-level soundness of real Wasm32 `$chk_require_def_eq_types` (func 246) on `byteExecRaw`
    for arbitrary (possibly distinct) types `t1, t2`! -/
theorem chk_require_def_eq_types_f3_sound {envM : ModuleEnv}
    (hext : ExtendsVerticalEnv envM) (hde : DefEqCachedContract envM)
    {f : Nat} {m m' : ByteMem} {g g' : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx) {t1 t2 : UInt32} (ht1 : A.exprValid t1) (ht2 : A.exprValid t2)
    (hExec : byteExecRaw envM f rawBody_chk_require_def_eq_types [t1, t2] g m = some ([1], g', m')) :
    g' = g ∧
    memAgreeOn m m' 0x2C 0x35000000 ∧
    memAgreeOn m m' 0x35201800 0x35202000 ∧
    (∃ A' : ArenaValid m' g' env lctx,
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr ∧
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel) ∧
    Spec.IsDefEq env lctx (A.denoteExpr t1) (A.denoteExpr t2) := by
  obtain ⟨_, st', _, hev, hstk, hg', hm'⟩ := byteExecRaw_inv decode_chk_require_def_eq_types hExec
  rw [← hg', ← hm']
  exact eval_chk_require_def_eq_types_f3 hext hde A (res := 1) ht1 ht2 hev (by decide) (by simp [hstk, takeResults])

/-- Real Wasm32 `$chk_infer_lam` (func 250) evaluation soundness over `ByteMem`. -/
theorem eval_chk_infer_lam_f3 {envM : ModuleEnv} (hbind : InferBinderContract envM)
    {f : Nat} {m : ByteMem} {g : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx) {e ty : UInt32} {cc : Control} {st' : ByteState}
    (heV : A.exprValid e) (htag : (A.denoteExpr e).tag = 5)
    (hev : byteEvalInstrs envM f chkInferLamInstrs
      { locals := initLocals [e], globals := g, mem := m, stack := [] } = .ok cc st')
    (htake : takeResults 1 st'.stack = some [ty]) (hty0 : ty ≠ 0) :
    st'.globals = g ∧
    memAgreeOn m st'.mem 0x2C 0x35000000 ∧
    memAgreeOn m st'.mem 0x35201800 0x35202000 ∧
    memAgreeOn m st'.mem 0x37400000 Kernel.memSizeBytes ∧
    (∃ A' : ArenaValid st'.mem st'.globals env lctx,
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr ∧
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel) ∧
    A.exprValid ty ∧
    Spec.HasType env lctx (A.denoteExpr e) (A.denoteExpr ty) := by
  unfold chkInferLamInstrs at hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  obtain ⟨_, _, hev⟩ := step_i32Const hev
  have hl0 : initLocals [e] 0 = e := rfl
  rw [hl0] at hev
  obtain ⟨spec, body, henv, hdec⟩ := call_inv_spec_body hev
  obtain ⟨fc, _, args, _, resSt, ret, cc1, _, _, hp, _, hc, ht, hev⟩ :=
    step_call henv hdec hev
  have ⟨hnp, hnr⟩ := hbind.1 spec henv
  rw [hnp] at hp; simp only [popArgs] at hp
  obtain ⟨hargs, hcs⟩ := Prod.mk.inj (Option.some.inj hp)
  rw [← hargs] at hc; rw [← hcs] at hev
  obtain ⟨_, rfl⟩ := step_nil hev
  rw [hnr] at ht
  obtain ⟨r0, rfl⟩ := takeResults_one_eq_some ht
  simp only [List.append_nil, takeResults] at htake
  have hreq : r0 = ty := (List.cons.inj (Option.some.inj htake)).1
  subst hreq
  simp only [List.nil_append, List.cons_append] at hc
  exact hbind.2 fc m g env lctx A e 0 r0 spec body cc1 resSt henv hdec heV (Or.inl ⟨rfl, htag⟩) hc
    (by rw [hnr]; exact ht) hty0

/-- Real Wasm32 `$chk_infer_forall` (func 251) evaluation soundness over `ByteMem`. -/
theorem eval_chk_infer_forall_f3 {envM : ModuleEnv} (hbind : InferBinderContract envM)
    {f : Nat} {m : ByteMem} {g : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx) {e ty : UInt32} {cc : Control} {st' : ByteState}
    (heV : A.exprValid e) (htag : (A.denoteExpr e).tag = 6)
    (hev : byteEvalInstrs envM f chkInferForallInstrs
      { locals := initLocals [e], globals := g, mem := m, stack := [] } = .ok cc st')
    (htake : takeResults 1 st'.stack = some [ty]) (hty0 : ty ≠ 0) :
    st'.globals = g ∧
    memAgreeOn m st'.mem 0x2C 0x35000000 ∧
    memAgreeOn m st'.mem 0x35201800 0x35202000 ∧
    memAgreeOn m st'.mem 0x37400000 Kernel.memSizeBytes ∧
    (∃ A' : ArenaValid st'.mem st'.globals env lctx,
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr ∧
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel) ∧
    A.exprValid ty ∧
    Spec.HasType env lctx (A.denoteExpr e) (A.denoteExpr ty) := by
  unfold chkInferForallInstrs at hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  obtain ⟨_, _, hev⟩ := step_i32Const hev
  have hl0 : initLocals [e] 0 = e := rfl
  rw [hl0] at hev
  obtain ⟨spec, body, henv, hdec⟩ := call_inv_spec_body hev
  obtain ⟨fc, _, args, _, resSt, ret, cc1, _, _, hp, _, hc, ht, hev⟩ :=
    step_call henv hdec hev
  have ⟨hnp, hnr⟩ := hbind.1 spec henv
  rw [hnp] at hp; simp only [popArgs] at hp
  obtain ⟨hargs, hcs⟩ := Prod.mk.inj (Option.some.inj hp)
  rw [← hargs] at hc; rw [← hcs] at hev
  obtain ⟨_, rfl⟩ := step_nil hev
  rw [hnr] at ht
  obtain ⟨r0, rfl⟩ := takeResults_one_eq_some ht
  simp only [List.append_nil, takeResults] at htake
  have hreq : r0 = ty := (List.cons.inj (Option.some.inj htake)).1
  subst hreq
  simp only [List.nil_append, List.cons_append] at hc
  exact hbind.2 fc m g env lctx A e 1 r0 spec body cc1 resSt henv hdec heV (Or.inr ⟨rfl, htag⟩) hc
    (by rw [hnr]; exact ht) hty0

/-- **Flagship Theorem F3-3 (`chk_infer_lam_f3_sound`)**:
    Real Wasm32 `$chk_infer_lam` (func 250) soundness on `byteExecRaw`. -/
theorem chk_infer_lam_f3_sound {envM : ModuleEnv} (hbind : InferBinderContract envM)
    {f : Nat} {m m' : ByteMem} {g g' : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx) {e ty : UInt32} (heV : A.exprValid e)
    (htag : (A.denoteExpr e).tag = 5) (hty0 : ty ≠ 0)
    (hExec : byteExecRaw envM f rawBody_chk_infer_lam [e] g m = some ([ty], g', m')) :
    g' = g ∧
    memAgreeOn m m' 0x2C 0x35000000 ∧
    memAgreeOn m m' 0x35201800 0x35202000 ∧
    memAgreeOn m m' 0x37400000 Kernel.memSizeBytes ∧
    (∃ A' : ArenaValid m' g' env lctx,
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr ∧
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel) ∧
    A.exprValid ty ∧
    Spec.HasType env lctx (A.denoteExpr e) (A.denoteExpr ty) := by
  obtain ⟨_, st', _, hev, hstk, hg', hm'⟩ := byteExecRaw_inv decode_chk_infer_lam hExec
  rw [← hg', ← hm']
  exact eval_chk_infer_lam_f3 hbind A heV htag hev (by simp [hstk, takeResults]) hty0

/-- **Flagship Theorem F3-4 (`chk_infer_forall_f3_sound`)**:
    Real Wasm32 `$chk_infer_forall` (func 251) soundness on `byteExecRaw`. -/
theorem chk_infer_forall_f3_sound {envM : ModuleEnv} (hbind : InferBinderContract envM)
    {f : Nat} {m m' : ByteMem} {g g' : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx) {e ty : UInt32} (heV : A.exprValid e)
    (htag : (A.denoteExpr e).tag = 6) (hty0 : ty ≠ 0)
    (hExec : byteExecRaw envM f rawBody_chk_infer_forall [e] g m = some ([ty], g', m')) :
    g' = g ∧
    memAgreeOn m m' 0x2C 0x35000000 ∧
    memAgreeOn m m' 0x35201800 0x35202000 ∧
    memAgreeOn m m' 0x37400000 Kernel.memSizeBytes ∧
    (∃ A' : ArenaValid m' g' env lctx,
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr ∧
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel) ∧
    A.exprValid ty ∧
    Spec.HasType env lctx (A.denoteExpr e) (A.denoteExpr ty) := by
  obtain ⟨_, st', _, hev, hstk, hg', hm'⟩ := byteExecRaw_inv decode_chk_infer_forall hExec
  rw [← hg', ← hm']
  exact eval_chk_infer_forall_f3 hbind A heV htag hev (by simp [hstk, takeResults]) hty0


end Proofs.VerticalF3
