import Proofs.VerticalF3Split.MonoInferType
import Proofs.VerticalF3Split.DeclCheck

/-!
  `Proofs.VerticalF3Split.MonoSortDefEq` — Wave 25 Monotone-Arena Sort & DefEq Checking
  (`$ensure_sort`, `$chk_infer_sort`, `$is_def_eq_types`, `$chk_require_def_eq_types`)
  under `SubEnv verticalEnvCore envM` + `F3MonoContractsFor`.
-/

namespace Proofs.VerticalF3

open Wasm Kernel Spec Generated.Vertical
open Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf Proofs.VerticalMid
open VerticalSoundness Proofs.VerticalF2 VerticalSoundnessF2 VerticalSoundnessF3
open Proofs.InferAppBinder (ArenaMono)

-- =============================================================================
-- 1. Monotone `$ensure_sort` (func 226)
-- =============================================================================

/-- Monotone `$ensure_sort(e)` soundness under `SubEnv verticalEnvCore envM` + `WhnfEvalMonoContractFor`. -/
theorem ensure_sort_mono_sound
    {envM : ModuleEnv} (hsub : SubEnv verticalEnvCore envM)
    {env : VEnv} {m0 : ByteMem} {g0 : Nat → UInt32}
    (hwhnf : WhnfEvalMonoContractFor envM env (DeclMonoInv m0 g0))
    {f : Nat} {m : ByteMem} {g : Nat → UInt32}
    (A : ArenaValid m g env []) (hInv : DeclMonoInv m0 g0 A)
    {e lvl : UInt32} {c : Control} {st' : ByteState}
    (heV : A.exprValid e)
    (h : byteEvalInstrs envM f ensureSortInstrs
          { locals := initLocals [e], globals := g, mem := m, stack := [] } = .ok c st')
    (htake : takeResults 1 st'.stack = some [lvl])
    (hnonNeg : ¬(toInt32 lvl < 0)) :
    st'.globals 6 = g 6 ∧ st'.globals 10 = g 10 ∧ st'.globals 41 = g 41 ∧
    ∃ A' : ArenaValid st'.mem st'.globals env [],
      ArenaMono A A' ∧ DeclMonoInv m0 g0 A' ∧ A'.lvlValid lvl ∧
      Spec.IsDefEq env [] (A.denoteExpr e) (.sort (A'.denoteLevel lvl)) := by
  unfold ensureSortInstrs at h
  have hl0 : initLocals [e] 0 = e := rfl
  have henv4 : envM 4 = some { numParams := 3, numResults := 0, rawBytes := rawBody_set_error } := hsub 4 _ rfl
  have henv187 : envM 187 = some { numParams := 1, numResults := 1, rawBytes := rawBody_whnf } := hsub 187 _ rfl
  have henv206 : envM 206 = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_tag } := hsub 206 _ rfl
  have henv207 : envM 207 = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_a } := hsub 207 _ rfl
  obtain ⟨_, _, h⟩ := step_localGet h; rw [hl0] at h
  obtain ⟨_, _, h⟩ := step_i32Eqz h
  have heNe0 : (boolToU32 (e == 0) != 0) = false := by rw [beq_false_of_ne (A.expr_valid_ne0 e heV)]; decide
  obtain ⟨_, _, h⟩ := step_ifElse_false_empty heNe0 h
  obtain ⟨_, _, h⟩ := step_localGet h; rw [hl0] at h
  obtain ⟨_, _, _, _, stW, _, _, _, _, hpW, _, hcW, htW, h⟩ := step_call henv187 decode_whnf h
  simp only [popArgs] at hpW; cases hpW; simp only [List.nil_append] at hcW
  obtain ⟨w, rfl⟩ := takeResults_one_eq_some htW
  unfold whnfInstrs at hcW
  obtain ⟨_, _, hcW⟩ := step_localGet hcW
  have hw0 : initLocals [e] 0 = e := rfl; rw [hw0] at hcW
  obtain ⟨_, _, hcW⟩ := step_i32Const hcW
  obtain ⟨spec183, body183, hsp183, hdec183⟩ := call_inv_spec_body hcW
  obtain ⟨hnp2, hnr1⟩ := hwhnf.1 spec183 hsp183
  obtain ⟨fc183, _, args183, _, resSt183, _, cc183, _, _, hp183, _, hc183, ht183, hcW⟩ :=
    step_call hsp183 hdec183 hcW
  rw [hnp2] at hp183; simp only [popArgs] at hp183
  obtain ⟨hargs183, hcs183⟩ := Prod.mk.inj (Option.some.inj hp183)
  rw [← hargs183] at hc183; rw [← hcs183] at hcW; simp only [List.nil_append, List.cons_append] at hc183
  obtain ⟨_, rfl⟩ := step_nil hcW; rw [hnr1] at ht183
  obtain ⟨w183, rfl⟩ := takeResults_one_eq_some ht183
  have hwEq : w183 = w := by simpa [takeResults] using htW
  subst w183
  obtain ⟨_, _, h⟩ := step_localSet h
  obtain ⟨_, _, h⟩ := step_localGet h
  simp only [setAt, beq_self_eq_true, ↓reduceIte] at h
  obtain ⟨_, _, h⟩ := step_i32Eqz h
  by_cases hw0 : w = 0
  · subst hw0
    obtain ⟨_, _, _, _, _, _, hth, hrest⟩ := step_ifElse_true (by decide) h
    obtain ⟨_, _, hth⟩ := step_i32Const hth; obtain ⟨_, _, hth⟩ := step_localGet hth
    obtain ⟨_, _, hth⟩ := step_i32Const hth
    obtain ⟨_, _, _, _, _, _, _, _, _, hpE, _, _, htE, hth⟩ := step_call henv4 decode_set_error hth
    simp only [popArgs] at hpE; obtain ⟨_, hcsE⟩ := Prod.mk.inj (Option.some.inj hpE)
    rw [← hcsE] at hth; simp only [takeResults] at htE; cases htE
    obtain ⟨_, _, hth⟩ := step_i32Const hth; obtain ⟨rfl, rfl⟩ := step_ret hth
    rcases hrest with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
    · cases h1
    · cases h1
    · cases h1
    · simp only [takeResults] at htake
      have hlvl : lvl = 4294967295 := (List.cons.inj (Option.some.inj htake)).1.symm
      subst hlvl; exact absurd (by decide) hnonNeg
  · have ht183' : takeResults spec183.numResults resSt183.stack = some [w] := by rw [hnr1]; exact ht183
    obtain ⟨hg6, hg10, hg41, AW, hMonoW, hInvW, hwV, hDefEq⟩ :=
      hwhnf.2 fc183 m g A e w spec183 body183 cc183 resSt183 hsp183 hdec183 hInv heV hc183 ht183' hw0
    have hwF : (boolToU32 (w == 0) != 0) = false := by rw [beq_false_of_ne hw0]; decide
    obtain ⟨_, _, h⟩ := step_ifElse_false_empty hwF h
    obtain ⟨_, _, h⟩ := step_localGet h
    simp only [setAt, beq_self_eq_true, ↓reduceIte] at h
    obtain ⟨_, _, _, _, _, _, _, _, _, hpT, _, hcT, htT, h⟩ := step_call henv206 decode_chk_expr_tag h
    simp only [popArgs] at hpT; cases hpT; simp only [List.nil_append] at hcT
    obtain ⟨_, hsT, hgT, hmT⟩ := eval_r2_expr_field (off := 0) rfl hcT
    have hwt0 : initLocals [w] 0 = w := rfl
    rw [hsT, hwt0] at htT; simp only [takeResults] at htT; cases htT
    rw [hgT, hmT] at h; dsimp only at h
    obtain ⟨_, _, h⟩ := step_i32Const h; obtain ⟨_, _, h⟩ := step_i32Eq h
    have htagEq : resSt183.mem.read32 (exprAddr w + 0) = (AW.denoteExpr w).tag := by
      rw [UInt32.add_zero, AW.expr_tag_eq w hwV]
    by_cases htag2 : (AW.denoteExpr w).tag = 2
    · have hcondT : (boolToU32 (resSt183.mem.read32 (exprAddr w + 0) == 2) != 0) = true := by
        rw [htagEq, htag2]; decide
      obtain ⟨_, _, _, _, _, _, hth, hrest⟩ := step_ifElse_true hcondT h
      obtain ⟨_, _, hth⟩ := step_localGet hth
      simp only [setAt, beq_self_eq_true, ↓reduceIte] at hth
      obtain ⟨_, _, _, _, _, _, _, _, _, hpA, _, hcA, htA, hth⟩ := step_call henv207 decode_chk_expr_a hth
      simp only [popArgs] at hpA; cases hpA; simp only [List.nil_append] at hcA
      obtain ⟨_, hsA, hgA, hmA⟩ := eval_r2_expr_field (off := 4) rfl hcA
      rw [hsA, hwt0] at htA; simp only [takeResults] at htA; cases htA
      rw [hgA, hmA] at hth; dsimp only at hth
      obtain ⟨rfl, rfl⟩ := step_ret hth
      rcases hrest with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
      · cases h1
      · cases h1
      · cases h1
      · have hlvlEq : resSt183.mem.read32 (exprAddr w + 4) = lvl :=
          (List.cons.inj (Option.some.inj htake)).1
        have hspec := AW.expr_node_spec w hwV
        cases hdw : AW.denoteExpr w with
        | sort u =>
          rw [hdw] at hspec; obtain ⟨_, hlv, hlu⟩ := hspec
          rw [hlvlEq] at hlv hlu; rw [hdw, ← hlu] at hDefEq
          exact ⟨hg6, hg10, hg41, AW, hMonoW, hInvW, hlv, hDefEq⟩
        | bvar _ | fvar _ | const _ _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _
        | letE _ _ _ _ | litNat _ | litStr _ | proj _ _ _ | mdata _ =>
          rw [hdw] at htag2; simp [VExpr.tag] at htag2
    · have hcondF : (boolToU32 (resSt183.mem.read32 (exprAddr w + 0) == 2) != 0) = false := by
        rw [htagEq, beq_false_of_ne htag2]; decide
      obtain ⟨_, _, h⟩ := step_ifElse_false_empty hcondF h
      obtain ⟨_, _, h⟩ := step_i32Const h; obtain ⟨_, _, h⟩ := step_localGet h
      obtain ⟨_, _, h⟩ := step_localGet h
      obtain ⟨_, _, _, _, _, _, _, _, _, hpE, _, _, htE, h⟩ := step_call henv4 decode_set_error h
      simp only [popArgs] at hpE; obtain ⟨_, hcsE⟩ := Prod.mk.inj (Option.some.inj hpE)
      rw [← hcsE] at h; simp only [takeResults] at htE; cases htE
      obtain ⟨_, _, h⟩ := step_i32Const h; obtain ⟨_, rfl⟩ := step_nil h
      simp only [takeResults] at htake
      have hlvl : lvl = 4294967295 := (List.cons.inj (Option.some.inj htake)).1.symm
      subst hlvl; exact absurd (by decide) hnonNeg

-- =============================================================================
-- 2. Monotone `$chk_infer_sort` (func 235)
-- =============================================================================

/-- Monotone `$chk_infer_sort(e)` soundness. -/
theorem chk_infer_sort_mono_sound
    {envM : ModuleEnv} (hsub : SubEnv verticalEnvCore envM)
    {env : VEnv} {m0 : ByteMem} {g0 : Nat → UInt32}
    (hc : F3MonoContractsFor envM env (DeclMonoInv m0 g0))
    {f : Nat} {m : ByteMem} {g : Nat → UInt32}
    (A : ArenaValid m g env []) (hInv : DeclMonoInv m0 g0 A)
    {e lvl : UInt32} {c : Control} {st' : ByteState}
    (heV : A.exprValid e) (heF3 : IsMonoF3Expr (A.denoteExpr e))
    (heReady : InferReady g (A.denoteExpr e))
    (h : byteEvalInstrs envM f chkInferSortInstrs
          { locals := initLocals [e], globals := g, mem := m, stack := [] } = .ok c st')
    (htake : takeResults 1 st'.stack = some [lvl])
    (hnonNeg : 0 ≤ toInt32 lvl) :
    st'.globals 6 = g 6 ∧ st'.globals 10 = g 10 ∧ st'.globals 41 = g 41 ∧
    ∃ A' : ArenaValid st'.mem st'.globals env [],
      ArenaMono A A' ∧ DeclMonoInv m0 g0 A' ∧ A'.lvlValid lvl ∧
      Spec.HasType env [] (A.denoteExpr e) (.sort (A'.denoteLevel lvl)) := by
  unfold chkInferSortInstrs at h
  have hl0 : initLocals [e] 0 = e := rfl
  have henv244 : envM 244 = some { numParams := 1, numResults := 1, rawBytes := rawBody_infer_type } := hsub 244 _ rfl
  have henv226 : envM 226 = some { numParams := 1, numResults := 1, rawBytes := rawBody_ensure_sort } := hsub 226 _ rfl
  obtain ⟨_, _, h⟩ := step_localGet h; rw [hl0] at h
  obtain ⟨litNatB, litStrB, projB, hdecInf⟩ := decode_infer_type_f3
  obtain ⟨_, _, _, _, resI, _, _, _, _, hpI, _, hcI, htI, h⟩ := step_call henv244 hdecInf h
  simp only [popArgs] at hpI; cases hpI; simp only [List.nil_append] at hcI
  obtain ⟨ty0, rfl⟩ := takeResults_one_eq_some htI
  obtain ⟨_, _, h⟩ := step_localSet h
  obtain ⟨_, _, h⟩ := step_localGet h
  simp only [setAt, beq_self_eq_true, ↓reduceIte] at h
  obtain ⟨_, _, h⟩ := step_i32Eqz h
  by_cases hty0 : ty0 = 0
  · subst hty0
    obtain ⟨_, _, _, _, _, _, hth, hrest⟩ := step_ifElse_true (by decide) h
    obtain ⟨_, _, hth⟩ := step_i32Const hth; obtain ⟨rfl, rfl⟩ := step_ret hth
    rcases hrest with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
    · cases h1
    · cases h1
    · cases h1
    · simp only [takeResults] at htake
      have hlvl : lvl = 4294967295 := (List.cons.inj (Option.some.inj htake)).1.symm
      subst hlvl; exact absurd (by decide : toInt32 4294967295 < 0) (by omega)
  · have hty0F : (boolToU32 (ty0 == 0) != 0) = false := by rw [beq_false_of_ne hty0]; decide
    obtain ⟨_, _, h⟩ := step_ifElse_false_empty hty0F h
    obtain ⟨_, _, h⟩ := step_localGet h
    simp only [setAt, beq_self_eq_true, ↓reduceIte] at h
    obtain ⟨_, _, _, _, resS, _, _, _, _, hpS, _, hcS, htS, h⟩ := step_call henv226 decode_ensure_sort h
    simp only [popArgs] at hpS; cases hpS; simp only [List.nil_append] at hcS
    obtain ⟨lvl0, rfl⟩ := takeResults_one_eq_some htS
    obtain ⟨_, rfl⟩ := step_nil h
    have hlvlEq : lvl0 = lvl := by simpa [takeResults] using htake
    subst hlvlEq
    obtain ⟨hg6I, hg10I, hg41I, AI, hMonoI, hInvI, htyV, hTyp⟩ :=
      eval_infer_type_f3_mono hsub hc hdecInf A hInv heV heF3 heReady hcI htI hty0
    obtain ⟨hg6S, hg10S, hg41S, AS, hMonoS, hInvS, hlvlV, hDefEq⟩ :=
      ensure_sort_mono_sound hsub hc.whnfEval AI hInvI htyV hcS htS (by omega)
    exact ⟨hg6S.trans hg6I, hg10S.trans hg10I, hg41S.trans hg41I, AS,
           ArenaMono.trans hMonoI hMonoS, hInvS, hlvlV,
           Spec.HasType.conv hTyp hDefEq (Spec.HasType.sort _)⟩

-- =============================================================================
-- 3. Monotone `$is_def_eq_types` (204) & `$chk_require_def_eq_types` (237)
-- =============================================================================

/-- Monotone `$is_def_eq_types(t1, t2)` soundness. -/
theorem eval_is_def_eq_types_mono
    {envM : ModuleEnv} {env : VEnv} {m0 : ByteMem} {g0 : Nat → UInt32}
    (hde : DefEqCachedMonoContractFor envM env (DeclMonoInv m0 g0))
    {f : Nat} {m : ByteMem} {g : Nat → UInt32}
    (A : ArenaValid m g env []) (hInv : DeclMonoInv m0 g0 A)
    {t1 t2 r : UInt32} {cc : Control} {st' : ByteState}
    (ht1 : A.exprValid t1) (ht2 : A.exprValid t2)
    (hev : byteEvalInstrs envM f isDefEqTypesInstrs
      { locals := initLocals [t1, t2], globals := g, mem := m, stack := [] } = .ok cc st')
    (htake : takeResults 1 st'.stack = some [r]) (hr : r ≠ 0) :
    st'.globals 6 = g 6 ∧ st'.globals 10 = g 10 ∧ st'.globals 41 = g 41 ∧
    (∃ A' : ArenaValid st'.mem st'.globals env [], ArenaMono A A' ∧ DeclMonoInv m0 g0 A') ∧
    Spec.IsDefEq env [] (A.denoteExpr t1) (A.denoteExpr t2) := by
  unfold isDefEqTypesInstrs at hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  obtain ⟨_, _, hev⟩ := step_i32Const hev
  have hl : initLocals [t1, t2] 0 = t1 ∧ initLocals [t1, t2] 1 = t2 := ⟨rfl, rfl⟩
  rw [hl.1, hl.2] at hev
  obtain ⟨spec, body, henv, hdec⟩ := call_inv_spec_body hev
  obtain ⟨fc, _, args, _, resSt, _, cc1, _, _, hp, _, hc, ht, hev⟩ := step_call henv hdec hev
  have ⟨hnp, hnr⟩ := hde.1 spec henv
  rw [hnp] at hp; simp only [popArgs] at hp
  obtain ⟨hargs, hcs⟩ := Prod.mk.inj (Option.some.inj hp)
  rw [← hargs] at hc; rw [← hcs] at hev
  obtain ⟨_, rfl⟩ := step_nil hev
  rw [hnr] at ht
  obtain ⟨r0, rfl⟩ := takeResults_one_eq_some ht
  simp only [List.append_nil, takeResults] at htake
  have hreq : r0 = r := (List.cons.inj (Option.some.inj htake)).1; subst hreq
  simp only [List.nil_append, List.cons_append] at hc
  exact hde.2 fc m g A t1 t2 1 r0 spec body cc1 resSt henv hdec hInv ht1 ht2 hc (by rw [hnr]; exact ht) hr

/-- Monotone `$chk_require_def_eq_types(t1, t2)` soundness. -/
theorem eval_chk_require_def_eq_types_mono
    {envM : ModuleEnv} (hsub : SubEnv verticalEnvCore envM)
    {env : VEnv} {m0 : ByteMem} {g0 : Nat → UInt32}
    (hde : DefEqCachedMonoContractFor envM env (DeclMonoInv m0 g0))
    {f : Nat} {m : ByteMem} {g : Nat → UInt32}
    (A : ArenaValid m g env []) (hInv : DeclMonoInv m0 g0 A)
    {t1 t2 res : UInt32} {c : Control} {st' : ByteState}
    (ht1 : A.exprValid t1) (ht2 : A.exprValid t2)
    (hev : byteEvalInstrs envM f chkRequireDefEqTypesInstrs
      { locals := initLocals [t1, t2], globals := g, mem := m, stack := [] } = .ok c st')
    (hresNe0 : res ≠ 0) (htake : takeResults 1 st'.stack = some [res]) :
    st'.globals 6 = g 6 ∧ st'.globals 10 = g 10 ∧ st'.globals 41 = g 41 ∧
    (∃ A' : ArenaValid st'.mem st'.globals env [], ArenaMono A A' ∧ DeclMonoInv m0 g0 A') ∧
    Spec.IsDefEq env [] (A.denoteExpr t1) (A.denoteExpr t2) := by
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
    exact ⟨rfl, rfl, rfl, ⟨A, ArenaMono.refl A, hInv⟩, Spec.IsDefEq.refl _⟩
  · have hne : (boolToU32 (t1 != t2) != 0) = true := by
      have hbf : (t1 == t2) = false := beq_false_of_ne heq
      simp [bne, hbf, boolToU32]
    obtain ⟨_, _, _, _, _, _, hth, hrest⟩ := step_ifElse_true hne hev
    obtain ⟨_, _, hth⟩ := step_localGet hth; obtain ⟨_, _, hth⟩ := step_localGet hth
    rw [hl.1, hl.2] at hth
    have henv204 : envM 204 = some { numParams := 2, numResults := 1, rawBytes := rawBody_is_def_eq_types } :=
      hsub 204 _ rfl
    obtain ⟨_, _, argsD, _, resStD, _, _, _, _, hpD, _, hcD, htD, hth⟩ :=
      step_call henv204 decode_is_def_eq_types hth
    simp only [popArgs] at hpD
    obtain ⟨hargsD, hcsD⟩ := Prod.mk.inj (Option.some.inj hpD)
    rw [← hargsD] at hcD; rw [← hcsD] at hth
    obtain ⟨rD, rfl⟩ := takeResults_one_eq_some htD
    obtain ⟨_, _, hth⟩ := step_i32Eqz hth
    by_cases hrD : rD = 0
    · subst hrD
      obtain ⟨_, _, _, _, _, _, hthZ, hrestZ⟩ := step_ifElse_true (by decide) hth
      obtain ⟨_, _, hthZ⟩ := step_i32Const hthZ; obtain ⟨_, _, hthZ⟩ := step_localGet hthZ
      obtain ⟨_, _, hthZ⟩ := step_localGet hthZ
      have henv4 : envM 4 = some { numParams := 3, numResults := 0, rawBytes := rawBody_set_error } := hsub 4 _ rfl
      obtain ⟨_, _, _, _, _, _, _, _, _, hp4, _, _, ht4, hthZ⟩ := step_call henv4 decode_set_error hthZ
      simp only [popArgs] at hp4; obtain ⟨_, hcs4⟩ := Prod.mk.inj (Option.some.inj hp4)
      rw [← hcs4] at hthZ; simp only [takeResults] at ht4; cases ht4
      obtain ⟨_, _, hthZ⟩ := step_i32Const hthZ; obtain ⟨rfl, rfl⟩ := step_ret hthZ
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
        obtain ⟨hg6, hg10, hg41, hA, hDeq⟩ := eval_is_def_eq_types_mono hde A hInv ht1 ht2 hcD htD hrD
        exact ⟨hg6, hg10, hg41, hA, hDeq⟩
      · cases h1
      · cases h1
      · cases h1

end Proofs.VerticalF3
