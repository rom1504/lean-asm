import Proofs.VerticalF2Split.Contracts
import Proofs.VerticalF2Split.CoreSubst
import Proofs.VerticalLeafSplit.Basic
import VerticalSoundness

namespace VerticalSoundnessF2

open Wasm Kernel Spec Generated.Vertical Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf VerticalSoundness Proofs.VerticalF2
open Proofs.DeclAlloc (WhnfFastPath)

-- =============================================================================
-- 3. `$chk_count_lam_forall` (247) & `$chk_check_type` (255) — Pure `verticalEnv`!
-- =============================================================================

/--
  `$chk_count_lam_forall(val, ty)` on any `envM` agreeing with `verticalEnv` on `215` (`$chk_expr_tag`):
  When `¬(val is Lam ∧ ty is ForallE)`, returns `[0]` with ZERO writes and ZERO global mutations!
-/
theorem eval_chk_count_lam_forall_zero
    {envM : ModuleEnv} (h215 : envM 206 = verticalEnv 206)
    {f : Nat} {m : ByteMem} {g : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx)
    {val ty : UInt32} {c : Control} {st' : ByteState}
    (hvV : A.exprValid val) (htV : A.exprValid ty)
    (hnotPair : (A.denoteExpr val).tag ≠ 5 ∨ (A.denoteExpr ty).tag ≠ 6)
    (h : byteEvalInstrs envM f chkCountLamForallInstrs
          { locals := initLocals [val, ty], globals := g, mem := m, stack := [] } = .ok c st') :
    c = .normal ∧ st'.stack = [0] ∧ st'.globals = g ∧ st'.mem = m := by
  unfold chkCountLamForallInstrs at h
  obtain ⟨_, _, cb, stB, _, _, hblk, hrestB⟩ := step_block h
  obtain ⟨fl, _, cl, stL, _, _, hloop, hrestL⟩ := step_loop_head hblk
  obtain ⟨fb, cbL, st1, _, hbody, hcont⟩ := step_loop_instr hloop
  unfold chkCountLamForallLoop at hbody
  have hl0 : initLocals [val, ty] 0 = val := rfl
  have hl1 : initLocals [val, ty] 1 = ty := rfl
  have hl2 : initLocals [val, ty] 2 = 0 := rfl
  have henv215 : envM 206 = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_tag } := by
    rw [h215]; rfl
  obtain ⟨_, _, hbody⟩ := step_localGet hbody; rw [hl0] at hbody
  obtain ⟨_, _, _, _, _, _, _, _, _, hp1, _, hc1, ht1, hbody⟩ := step_call henv215 decode_chk_expr_tag hbody
  simp only [popArgs] at hp1; cases hp1
  simp only [List.nil_append] at hc1
  obtain ⟨_, hs1, hg1, hm1⟩ := eval_r2_expr_field (off := 0) rfl hc1
  have hv0 : initLocals [val] 0 = val := rfl
  rw [hs1, hv0] at ht1; simp only [takeResults] at ht1; cases ht1
  rw [hg1, hm1] at hbody; dsimp only at hbody
  obtain ⟨_, _, hbody⟩ := step_i32Const hbody
  obtain ⟨_, _, hbody⟩ := step_i32Ne hbody
  obtain ⟨_, _, hbody⟩ := step_localGet hbody; rw [hl1] at hbody
  obtain ⟨_, _, _, _, _, _, _, _, _, hp2, _, hc2, ht2, hbody⟩ := step_call henv215 decode_chk_expr_tag hbody
  simp only [popArgs] at hp2; cases hp2
  simp only [List.nil_append] at hc2
  obtain ⟨_, hs2, hg2, hm2⟩ := eval_r2_expr_field (off := 0) rfl hc2
  have ht0 : initLocals [ty] 0 = ty := rfl
  rw [hs2, ht0] at ht2; simp only [takeResults] at ht2; cases ht2
  rw [hg2, hm2] at hbody; dsimp only at hbody
  obtain ⟨_, _, hbody⟩ := step_i32Const hbody
  obtain ⟨_, _, hbody⟩ := step_i32Ne hbody
  obtain ⟨_, _, hbody⟩ := step_i32Or hbody
  have hcond : ((boolToU32 (m.read32 (exprAddr val + 0) != 5) |||
      boolToU32 (m.read32 (exprAddr ty + 0) != 6)) != 0) = true := by
    rw [boolToU32_or, boolToU32_ne_zero, UInt32.add_zero, UInt32.add_zero,
        A.expr_tag_eq val hvV, A.expr_tag_eq ty htV]
    rcases hnotPair with h5 | h6
    · simp [bne_iff_ne.mpr h5]
    · simp [bne_iff_ne.mpr h6]
  rcases step_brIf hbody with ⟨_, rfl, rfl⟩ | ⟨hf, _, _, _⟩
  · rcases hcont with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, rfl, rfl⟩ | ⟨h1, _⟩
    · cases h1
    · cases h1
    · rcases hrestL with ⟨h2, _⟩ | ⟨_, rfl, rfl⟩
      · cases h2
      · rcases hrestB with ⟨h2, _⟩ | ⟨_, htail⟩ | ⟨_, h2, _⟩ | ⟨h2, _⟩
        · cases h2
        · obtain ⟨_, _, htail⟩ := step_localGet htail
          obtain ⟨rfl, rfl⟩ := step_nil htail
          rw [hl2]
          exact ⟨rfl, rfl, rfl, rfl⟩
        · injection h1 with h1; injection h2 with h2; omega
        · cases h2
    · cases h1
  · rw [hcond] at hf; cases hf

set_option maxRecDepth 8192 in
/--
  **Flagship Theorem F2-1 (`chk_check_type_f2_sound`)** — **100% pure `verticalEnv`, ZERO unproven callees!**
  Executing the **ACTUAL Wasm32 bidirectional type-checking entry point `$chk_check_type` (func 255)**
  on `(val, expTy)` where `val` is in `FragmentF1` (non-`(Lam, ForallE)` pair) and `infer_type(val)`
  returns `expTy`:
  1. Proves **`Spec.HasType env lctx (A.denoteExpr val) (A.denoteExpr expTy)`**, AND
  2. Preserves **`ArenaValid m' g' env lctx`**!
-/
theorem chk_check_type_f2_sound
    {f : Nat} {m m' : ByteMem} {g g' : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx)
    {val expTy : UInt32}
    (hvV : A.exprValid val) (hvF1 : FragmentF1 A val)
    (htV : A.exprValid expTy)
    (hnotPair : (A.denoteExpr val).tag ≠ 5 ∨ (A.denoteExpr expTy).tag ≠ 6)
    (hinferEq : ∀ ty', Spec.HasType env lctx (A.denoteExpr val) (A.denoteExpr ty') →
      A.exprValid ty' → ty' = expTy)
    (hExec : byteExecRaw verticalEnv f rawBody_chk_check_type [val, expTy] g m = some ([1], g', m')) :
    g' = g ∧
    (∃ A' : ArenaValid m' g' env lctx,
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr ∧
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel) ∧
    Spec.HasType env lctx (A.denoteExpr val) (A.denoteExpr expTy) := by
  obtain ⟨rest, hdec⟩ := decode_chk_check_type_prefix
  obtain ⟨c, st', hc, hev, hstk, hg', hm'⟩ := byteExecRaw_inv hdec hExec
  unfold chkCheckTypePrefix at hev
  simp only [List.cons_append, List.nil_append] at hev
  have hl0 : initLocals [val, expTy] 0 = val := rfl
  have hl1 : initLocals [val, expTy] 1 = expTy := rfl
  obtain ⟨_, _, hev⟩ := step_localGet hev; rw [hl0] at hev
  obtain ⟨_, _, hev⟩ := step_localGet hev; rw [hl1] at hev
  obtain ⟨_, _, args1, _, resSt1, ret1, _, _, _, hp1, _, hc1, ht1, hev⟩ :=
    step_call (by rfl : verticalEnv 238 = some _) decode_chk_count_lam_forall hev
  simp only [popArgs] at hp1
  obtain ⟨hargs1, hcs1⟩ := Prod.mk.inj (Option.some.inj hp1)
  rw [← hargs1] at hc1; rw [← hcs1] at hev
  simp only [List.nil_append, List.cons_append] at hc1
  obtain ⟨_, hstk1, hg1, hm1⟩ := eval_chk_count_lam_forall_zero rfl A hvV htV hnotPair hc1
  rw [hstk1] at ht1; simp only [takeResults] at ht1; cases ht1
  rw [hg1, hm1] at hev; dsimp only at hev
  obtain ⟨_, _, hev⟩ := step_localSet hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  simp only [setAt, beq_self_eq_true, ↓reduceIte] at hev
  obtain ⟨_, _, hev⟩ := step_i32Eqz hev
  obtain ⟨_, _, _, _, _, _, hth, hrest⟩ := step_ifElse_true (by decide) hev
  obtain ⟨_, _, hth⟩ := step_localGet hth
  simp only [setAt, beq_iff_eq, show (0 : Nat) ≠ 7 by decide, ↓reduceIte] at hth; rw [hl0] at hth
  -- Call `$infer_type(val)`
  obtain ⟨appB, lamB, piB, letB, litNatB, litStrB, projB, hdecInf⟩ := decode_infer_type
  obtain ⟨fcI, _, argsI, _, resStI, retI, ccI, _, _, hpI, hccI, hcI, htI, hth⟩ :=
    step_call (by rfl : verticalEnv 244 = some _) hdecInf hth
  simp only [popArgs] at hpI; cases hpI
  simp only [List.nil_append] at hcI
  obtain ⟨ty0, rfl⟩ := takeResults_one_eq_some htI
  obtain ⟨_, _, hth⟩ := step_localSet hth
  obtain ⟨_, _, hth⟩ := step_localGet hth
  simp only [setAt, beq_self_eq_true, ↓reduceIte] at hth
  obtain ⟨_, _, hth⟩ := step_i32Eqz hth
  by_cases hty0 : ty0 = 0
  · subst hty0
    obtain ⟨_, _, _, _, _, _, hthZ, hrestZ⟩ := step_ifElse_true (by decide) hth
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
      · have h01 : (0 : UInt32) = 1 := (List.cons.inj hstk).1
        cases h01
  · -- `ty0 ≠ 0`: apply `eval_infer_type_f1`!
    obtain ⟨hgI, _, _, _, ⟨AI, hAIeV, hAIeD, hAIlV, hAIlD⟩, htyV, hTyp⟩ :=
      eval_infer_type_f1 hdecInf fcI m g env lctx A val ty0 ccI resStI hvV hvF1 hcI htI hty0
    have htyEq : ty0 = expTy := hinferEq ty0 hTyp htyV
    have hty0F : (boolToU32 (ty0 == 0) != 0) = false := by rw [beq_false_of_ne hty0]; decide
    obtain ⟨_, _, hth⟩ := step_ifElse_false_empty hty0F hth
    obtain ⟨_, _, hth⟩ := step_localGet hth
    simp only [setAt, beq_self_eq_true, ↓reduceIte] at hth
    obtain ⟨_, _, hth⟩ := step_localGet hth
    simp only [setAt, beq_iff_eq, show (1 : Nat) ≠ 13 by decide, show (1 : Nat) ≠ 7 by decide, ↓reduceIte] at hth
    rw [hl1, htyEq] at hth
    -- Call `$chk_require_def_eq_types(expTy, expTy)` -> returns `[1]`, zero writes!
    obtain ⟨fcD, _, argsD, _, resStD, retD, ccD, _, _, hpD, hccD, hcD, htD, hth⟩ :=
      step_call (by rfl : verticalEnv 237 = some _) decode_chk_require_def_eq_types hth
    simp only [popArgs] at hpD
    obtain ⟨hargsD, hcsD⟩ := Prod.mk.inj (Option.some.inj hpD)
    rw [← hargsD] at hcD; rw [← hcsD] at hth
    simp only [List.nil_append, List.cons_append] at hcD
    unfold chkRequireDefEqTypesInstrs at hcD
    obtain ⟨_, _, hcD⟩ := step_localGet hcD
    obtain ⟨_, _, hcD⟩ := step_localGet hcD
    obtain ⟨_, _, hcD⟩ := step_i32Ne hcD
    have hdl0 : initLocals [expTy, expTy] 0 = expTy := rfl
    have hdl1 : initLocals [expTy, expTy] 1 = expTy := rfl
    rw [hdl0, hdl1] at hcD
    obtain ⟨_, _, hcD⟩ := step_ifElse_false_empty (by simp [boolToU32]) hcD
    obtain ⟨_, _, hcD⟩ := step_i32Const hcD
    obtain ⟨_, rfl⟩ := step_nil hcD
    obtain ⟨rfl, rfl⟩ := step_ret hth
    rcases hrest with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
    · cases h1
    · cases h1
    · cases h1
    · rw [← hg', ← hm']
      dsimp only
      rw [htyEq] at hTyp
      rw [hgI]
      exact ⟨rfl, ⟨AI, hAIeV, hAIeD, hAIlV, hAIlD⟩, hTyp⟩


/--
  **Flagship Theorem F2-2 (`ensure_sort_f2_sound`)**:
  Executing real Wasm32 `$ensure_sort(e)` (func 235) -> `$whnf(e)` (196) -> `$whnf_eval(e, 1)` ->
  `$chk_expr_tag` (215) -> `$chk_expr_a` (216):
  If `$ensure_sort(e)` returns `lvl` with `toInt32 lvl ≥ 0`, then:
  1. `A.lvlValid lvl`,
  2. **`Spec.IsDefEq env lctx (A.denoteExpr e) (.sort (A.denoteLevel lvl))`**, AND
  3. **`ArenaValid` is preserved**!
-/
theorem ensure_sort_f2_sound
    {envM : ModuleEnv} (hext : ExtendsVerticalEnv envM) (hwhnf : WhnfEvalContract envM)
    {f : Nat} {m : ByteMem} {g : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx)
    {e lvl : UInt32} {c : Control} {st' : ByteState}
    (heV : A.exprValid e)
    (heFast : WhnfFastPath (A.denoteExpr e))
    (h : byteEvalInstrs envM f ensureSortInstrs
          { locals := initLocals [e], globals := g, mem := m, stack := [] } = .ok c st')
    (htake : takeResults 1 st'.stack = some [lvl])
    (hnonNeg : ¬(toInt32 lvl < 0)) :
    st'.globals = g ∧
    memAgreeOn m st'.mem 0x2C 0x35000000 ∧
    memAgreeOn m st'.mem 0x35201800 0x35202000 ∧
    (∃ A' : ArenaValid st'.mem st'.globals env lctx,
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr ∧
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel) ∧
    A.lvlValid lvl ∧
    Spec.IsDefEq env lctx (A.denoteExpr e) (.sort (A.denoteLevel lvl)) := by
  unfold ensureSortInstrs at h
  have hl0 : initLocals [e] 0 = e := rfl
  have henv4 : envM 4 = some { numParams := 3, numResults := 0, rawBytes := rawBody_set_error } := by
    rw [hext 4 (by decide) (by decide)]; rfl
  have henv196 : envM 187 = some { numParams := 1, numResults := 1, rawBytes := rawBody_whnf } := by
    rw [hext 187 (by decide) (by decide)]; rfl
  have henv215 : envM 206 = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_tag } := by
    rw [hext 206 (by decide) (by decide)]; rfl
  have henv216 : envM 207 = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_a } := by
    rw [hext 207 (by decide) (by decide)]; rfl
  -- `e ≠ 0`
  obtain ⟨_, _, h⟩ := step_localGet h; rw [hl0] at h
  obtain ⟨_, _, h⟩ := step_i32Eqz h
  have heNe0 : (boolToU32 (e == 0) != 0) = false := by rw [beq_false_of_ne (A.expr_valid_ne0 e heV)]; decide
  obtain ⟨_, _, h⟩ := step_ifElse_false_empty heNe0 h
  -- Call `$whnf(e)` (196) -> `$whnf_eval(e, 1)` (192)
  obtain ⟨_, _, h⟩ := step_localGet h; rw [hl0] at h
  obtain ⟨_, _, _, _, stW, retW, _, _, _, hpW, _, hcW, htW, h⟩ := step_call henv196 decode_whnf h
  simp only [popArgs] at hpW; cases hpW
  simp only [List.nil_append] at hcW
  obtain ⟨w, rfl⟩ := takeResults_one_eq_some htW
  -- Unpack `$whnf(e)` -> `.call FuncId.whnf_eval`
  unfold whnfInstrs at hcW
  obtain ⟨_, _, hcW⟩ := step_localGet hcW
  have hw0 : initLocals [e] 0 = e := rfl
  rw [hw0] at hcW
  obtain ⟨_, _, hcW⟩ := step_i32Const hcW
  obtain ⟨spec192, body192, hsp192, hdec192⟩ := call_inv_spec_body hcW
  obtain ⟨hnp2, hnr1⟩ := hwhnf.1 spec192 hsp192
  obtain ⟨fc192, _, args192, _, resSt192, ret192, cc192, _, _, hp192, _, hc192, ht192, hcW⟩ :=
    step_call hsp192 hdec192 hcW
  rw [hnp2] at hp192; simp only [popArgs] at hp192
  obtain ⟨hargs192, hcs192⟩ := Prod.mk.inj (Option.some.inj hp192)
  rw [← hargs192] at hc192; rw [← hcs192] at hcW
  simp only [List.nil_append, List.cons_append] at hc192
  obtain ⟨_, rfl⟩ := step_nil hcW
  rw [hnr1] at ht192
  obtain ⟨w192, rfl⟩ := takeResults_one_eq_some ht192
  have hwEq : w192 = w := by simpa [takeResults] using htW
  subst w192
  -- Store `w` in local 1 and check `w == 0`
  obtain ⟨_, _, h⟩ := step_localSet h
  obtain ⟨_, _, h⟩ := step_localGet h
  simp only [setAt, beq_self_eq_true, ↓reduceIte] at h
  obtain ⟨_, _, h⟩ := step_i32Eqz h
  by_cases hw0 : w = 0
  · subst hw0
    obtain ⟨_, _, _, _, _, _, hth, hrest⟩ := step_ifElse_true (by decide) h
    obtain ⟨_, _, hth⟩ := step_i32Const hth
    obtain ⟨_, _, hth⟩ := step_localGet hth
    obtain ⟨_, _, hth⟩ := step_i32Const hth
    obtain ⟨_, _, _, _, _, _, _, _, _, hpE, _, hcE, htE, hth⟩ := step_call henv4 decode_set_error hth
    simp only [popArgs] at hpE
    obtain ⟨_, hcsE⟩ := Prod.mk.inj (Option.some.inj hpE)
    rw [← hcsE] at hth
    simp only [takeResults] at htE; cases htE
    obtain ⟨_, _, hth⟩ := step_i32Const hth
    obtain ⟨rfl, rfl⟩ := step_ret hth
    rcases hrest with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
    · cases h1
    · cases h1
    · cases h1
    · simp only [takeResults] at htake
      have hlvl : lvl = 4294967295 := (List.cons.inj (Option.some.inj htake)).1.symm
      subst hlvl; exact absurd (by decide) hnonNeg
  · -- `w ≠ 0`: apply `WhnfEvalContract`!
    have ht192' : takeResults spec192.numResults resSt192.stack = some [w] := by
      rw [hnr1]; exact ht192
    obtain ⟨hgW, hmagW, hmagW2, ⟨AW, hAWeV, hAWeD, hAWlV, hAWlD⟩, hwV, hDefEq⟩ :=
      hwhnf.2 fc192 m g env lctx A e w spec192 body192 cc192 resSt192 hsp192 hdec192 heV heFast hc192 ht192' hw0
    have hwF : (boolToU32 (w == 0) != 0) = false := by rw [beq_false_of_ne hw0]; decide
    obtain ⟨_, _, h⟩ := step_ifElse_false_empty hwF h
    -- Call `$chk_expr_tag(w)` (215)
    obtain ⟨_, _, h⟩ := step_localGet h
    simp only [setAt, beq_self_eq_true, ↓reduceIte] at h
    obtain ⟨_, _, _, _, _, _, _, _, _, hpT, _, hcT, htT, h⟩ := step_call henv215 decode_chk_expr_tag h
    simp only [popArgs] at hpT; cases hpT
    simp only [List.nil_append] at hcT
    obtain ⟨_, hsT, hgT, hmT⟩ := eval_r2_expr_field (off := 0) rfl hcT
    have hwt0 : initLocals [w] 0 = w := rfl
    rw [hsT, hwt0] at htT; simp only [takeResults] at htT; cases htT
    rw [hgT, hmT] at h; dsimp only at h
    obtain ⟨_, _, h⟩ := step_i32Const h
    obtain ⟨_, _, h⟩ := step_i32Eq h
    have hwV' : AW.exprValid w := by rw [hAWeV]; exact hwV
    have htagEq : resSt192.mem.read32 (exprAddr w + 0) = (A.denoteExpr w).tag := by
      rw [UInt32.add_zero, AW.expr_tag_eq w hwV', hAWeD]
    by_cases htag2 : (A.denoteExpr w).tag = 2
    · have hcondT : (boolToU32 (resSt192.mem.read32 (exprAddr w + 0) == 2) != 0) = true := by
        rw [htagEq, htag2]; decide
      obtain ⟨_, _, _, _, _, _, hth, hrest⟩ := step_ifElse_true hcondT h
      obtain ⟨_, _, hth⟩ := step_localGet hth
      simp only [setAt, beq_self_eq_true, ↓reduceIte] at hth
      obtain ⟨_, _, _, _, _, _, _, _, _, hpA, _, hcA, htA, hth⟩ := step_call henv216 decode_chk_expr_a hth
      simp only [popArgs] at hpA; cases hpA
      simp only [List.nil_append] at hcA
      obtain ⟨_, hsA, hgA, hmA⟩ := eval_r2_expr_field (off := 4) rfl hcA
      rw [hsA, hwt0] at htA; simp only [takeResults] at htA; cases htA
      rw [hgA, hmA] at hth; dsimp only at hth
      obtain ⟨rfl, rfl⟩ := step_ret hth
      rcases hrest with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
      · cases h1
      · cases h1
      · cases h1
      · have hlvlEq : resSt192.mem.read32 (exprAddr w + 4) = lvl :=
          (List.cons.inj (Option.some.inj htake)).1
        -- From `AW.expr_node_spec w`, since `(A.denoteExpr w).tag = 2`, `A.denoteExpr w = .sort ...`
        have hspec := AW.expr_node_spec w hwV'
        rw [hAWeD] at hspec
        cases hdw : A.denoteExpr w with
        | sort u =>
          rw [hdw] at hspec
          obtain ⟨_, hlv, hlu⟩ := hspec
          rw [hlvlEq, hAWlV] at hlv
          rw [hlvlEq, hAWlD] at hlu
          rw [hdw, ← hlu] at hDefEq
          exact ⟨hgW, hmagW, hmagW2, ⟨AW, hAWeV, hAWeD, hAWlV, hAWlD⟩, hlv, hDefEq⟩
        | bvar _ | fvar _ | const _ _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _
        | letE _ _ _ _ | litNat _ | litStr _ | proj _ _ _ | mdata _ =>
          rw [hdw] at htag2; simp [VExpr.tag] at htag2
    · -- `tag ≠ 2` -> falls through to `set_error`, returns `-1`, contradicting `hnonNeg`
      have hcondF : (boolToU32 (resSt192.mem.read32 (exprAddr w + 0) == 2) != 0) = false := by
        rw [htagEq, beq_false_of_ne htag2]; decide
      obtain ⟨_, _, h⟩ := step_ifElse_false_empty hcondF h
      obtain ⟨_, _, h⟩ := step_i32Const h
      obtain ⟨_, _, h⟩ := step_localGet h
      obtain ⟨_, _, h⟩ := step_localGet h
      obtain ⟨_, _, _, _, _, _, _, _, _, hpE, _, hcE, htE, h⟩ := step_call henv4 decode_set_error h
      simp only [popArgs] at hpE
      obtain ⟨_, hcsE⟩ := Prod.mk.inj (Option.some.inj hpE)
      rw [← hcsE] at h
      simp only [takeResults] at htE; cases htE
      obtain ⟨_, _, h⟩ := step_i32Const h
      obtain ⟨_, rfl⟩ := step_nil h
      simp only [takeResults] at htake
      have hlvl : lvl = 4294967295 := (List.cons.inj (Option.some.inj htake)).1.symm
      subst hlvl; exact absurd (by decide) hnonNeg


end VerticalSoundnessF2
