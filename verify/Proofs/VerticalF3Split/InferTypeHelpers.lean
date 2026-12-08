import Proofs.VerticalF3Split.CoreWhnfDefEq
import Proofs.VerticalF2Split.F1Lift

namespace VerticalSoundnessF3

open Wasm Kernel Spec Generated.Vertical
open Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf Proofs.VerticalMid
open VerticalSoundness Proofs.VerticalF2 VerticalSoundnessF2
open Proofs.VerticalF3

-- =============================================================================
-- 1. Real Wasm32 `$infer_type` (253) & `$infer_type_only` (254) for Fragment F3
-- =============================================================================

/-- Inversion lemma for `byteEvalInstrs env f (xs ++ ys) st = .ok c st'` with fuel bounds. -/
theorem byteEvalInstrs_append_inv {env : ModuleEnv} :
    ∀ {f : Nat} {xs ys : List Instr} {st st' : ByteState} {c : Control},
      byteEvalInstrs env f (xs ++ ys) st = .ok c st' →
      ∃ f1 f2 c1 st1, f1 ≤ f ∧ f2 ≤ f ∧
        byteEvalInstrs env f1 xs st = .ok c1 st1 ∧
        ((c1 = .normal ∧ byteEvalInstrs env f2 ys st1 = .ok c st') ∨
         (c1 = .ret ∧ c = .ret ∧ st' = st1) ∨
         (∃ d, c1 = .br d ∧ c = .br d ∧ st' = st1))
  | 0, _, _, _, _, _, h => by simp [byteEvalInstrs] at h
  | f + 1, [], ys, st, st', c, h =>
    ⟨1, f + 1, .normal, st, Nat.succ_le_succ (Nat.zero_le _), Nat.le_refl _, rfl, Or.inl ⟨rfl, h⟩⟩
  | f + 1, x :: xs, ys, st, st', c, h => by
    simp only [List.cons_append, byteEvalInstrs] at h
    cases hx : byteEvalInstr env f x st with
    | trap _ => rw [hx] at h; cases h
    | ok c0 st0 =>
      rw [hx] at h
      cases c0 with
      | normal =>
        obtain ⟨f1, f2, c1, st1, hf1, hf2, hxs, hrest⟩ := byteEvalInstrs_append_inv h
        refine ⟨max f f1 + 1, f2, c1, st1, by omega, by omega, ?_, hrest⟩
        simp only [byteEvalInstrs]
        rw [Wasm.Hoare.byteEvalInstr_mono hx (Nat.le_max_left f f1)]
        exact Wasm.Hoare.byteEvalInstrs_mono hxs (Nat.le_max_right f f1)
      | br d =>
        cases h
        exact ⟨f + 1, f, .br d, st', Nat.le_refl _, by omega, by simp [byteEvalInstrs, hx], Or.inr (Or.inr ⟨d, rfl, rfl, rfl⟩)⟩
      | ret =>
        cases h
        exact ⟨f + 1, f, .ret, st', Nat.le_refl _, by omega, by simp [byteEvalInstrs, hx], Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩

/-- Helper: a `stat_inc` store in `[0, 0x2C)` preserves `ArenaValid` with identical denotations. -/
def preserveStatStore {m m' : ByteMem} {g : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx) {addr val : UInt32}
    (haddr : addr.toNat + 4 ≤ 0x2C) (hs : m.store32 addr val = some m') :
    ArenaValid m' g env lctx :=
  have hsz : m'.sizeBytes = m.sizeBytes := by
    unfold ByteMem.store32 at hs
    by_cases hb : m.inBounds32 addr = true <;> simp [hb] at hs
    rw [← hs]
  have hlo : memAgreeOn m m' 0x2C 0x36000000 :=
    memAgreeOn_store32_disjoint hs (by omega) (Or.inl (by omega))
  have hhi : memAgreeOn m m' 0x36200000 0x5C000000 :=
    memAgreeOn_store32_disjoint hs (by omega) (Or.inl (by omega))
  have haux : memAgreeOn m m' 0x62000000 0x62800000 :=
    memAgreeOn_store32_disjoint hs (by omega) (Or.inl (by omega))
  have hcache : memAgreeOn m m' 0x36000000 0x36200000 :=
    memAgreeOn_store32_disjoint hs (by omega) (Or.inl (by omega))
  A.preserveDisjoint hsz hlo hhi haux (fun s hsLt => by
    have hcaddr : ((0x36000000 : UInt32) + (s <<< 4)).toNat = 0x36000000 + s.toNat * 16 := by
      have hsh : (s <<< 4).toNat = s.toNat * 16 := by
        rw [UInt32.toNat_shiftLeft]; have : (4 : UInt32).toNat % 32 = 4 := rfl
        rw [this, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by omega)
      rw [UInt32.toNat_add, hsh]; have : (0x36000000 : UInt32).toNat = 0x36000000 := rfl
      exact Nat.mod_eq_of_lt (by omega)
    have h4 : (((0x36000000 : UInt32) + (s <<< 4)) + 4).toNat = 0x36000000 + s.toNat * 16 + 4 := by
      rw [UInt32.toNat_add, hcaddr]; have : (4 : UInt32).toNat = 4 := rfl; exact Nat.mod_eq_of_lt (by omega)
    have h8 : (((0x36000000 : UInt32) + (s <<< 4)) + 8).toNat = 0x36000000 + s.toNat * 16 + 8 := by
      rw [UInt32.toNat_add, hcaddr]; have : (8 : UInt32).toNat = 8 := rfl; exact Nat.mod_eq_of_lt (by omega)
    have h12 : (((0x36000000 : UInt32) + (s <<< 4)) + 12).toNat = 0x36000000 + s.toNat * 16 + 12 := by
      rw [UInt32.toNat_add, hcaddr]; have : (12 : UInt32).toNat = 12 := rfl; exact Nat.mod_eq_of_lt (by omega)
    have hr0 : m'.read32 ((0x36000000 : UInt32) + (s <<< 4)) = m.read32 ((0x36000000 : UInt32) + (s <<< 4)) :=
      (read32_eq_of_memAgreeOn hcache (by omega) (by omega) (by omega)).symm
    have hr4 : m'.read32 (((0x36000000 : UInt32) + (s <<< 4)) + 4) = m.read32 (((0x36000000 : UInt32) + (s <<< 4)) + 4) :=
      (read32_eq_of_memAgreeOn hcache (by omega) (by omega) (by omega)).symm
    have hr8 : m'.read32 (((0x36000000 : UInt32) + (s <<< 4)) + 8) = m.read32 (((0x36000000 : UInt32) + (s <<< 4)) + 8) :=
      (read32_eq_of_memAgreeOn hcache (by omega) (by omega) (by omega)).symm
    have hr12 : m'.read32 (((0x36000000 : UInt32) + (s <<< 4)) + 12) = m.read32 (((0x36000000 : UInt32) + (s <<< 4)) + 12) :=
      (read32_eq_of_memAgreeOn hcache (by omega) (by omega) (by omega)).symm
    dsimp only; rw [hr0, hr4, hr8, hr12]
    intro heV hep hlk hmode hne
    have hlk' : m.read32 (((0x36000000 : UInt32) + (s <<< 4)) + 4) =
        r2CtxForKey m g (m.read32 ((0x36000000 : UInt32) + (s <<< 4))) := by
      rw [hlk]
      exact r2CtxForKey_eq_of_memAgreeOn (A.expr_valid_lt _ heV) A.lctx_sp_bound
        (fun a h1 h2 => hlo a h1 (by omega))
        (fun a h1 h2 => hhi a (by omega) h2)
    exact A.infer_cache_sound s hsLt heV hep hlk' hmode hne)

/-- Helper: execute `inferTypePrefix` on `envM` when `tag ≥ 2`.
    Either returns early on an InferType Cache hit (`Spec.HasType` from `A.infer_cache_sound`),
    or falls through to the dispatch block with locals `0..7` populated and `ArenaValid` preserved. -/
theorem eval_infer_type_prefix_gt1
    {envM : ModuleEnv} (hext : ExtendsVerticalEnv envM)
    {f : Nat} {m : ByteMem} {g : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx) {e : UInt32} {cc : Control} {st' : ByteState}
    (heV : A.exprValid e) (htagGt1 : 1 < (A.denoteExpr e).tag.toNat)
    (h : byteEvalInstrs envM f inferTypePrefix
          { locals := initLocals [e], globals := g, mem := m, stack := [] } = .ok cc st') :
    st'.globals = g ∧
    memAgreeOn m st'.mem 0x2C 0x35000000 ∧
    memAgreeOn m st'.mem 0x35201800 0x35202000 ∧
    (∃ A' : ArenaValid st'.mem g env lctx,
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr ∧
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel) ∧
    ((cc = .ret ∧
      ∃ r : UInt32, st'.stack = [r] ∧ r ≠ 0 ∧ A.exprValid r ∧
        Spec.HasType env lctx (A.denoteExpr e) (A.denoteExpr r)) ∨
     (cc = .normal ∧ st'.stack = [] ∧
      st'.locals 0 = e ∧
      st'.locals 1 = r2CtxForKey st'.mem g e ∧
      st'.locals 2 = (A.denoteExpr e).tag ∧
      st'.locals 3 = 0 ∧
      st'.locals 4 = st'.mem.read32 (exprAddr e + 4) ∧
      st'.locals 5 = st'.mem.read32 (exprAddr e + 8) ∧
      st'.locals 6 = st'.mem.read32 (exprAddr e + 12) ∧
      st'.locals 7 = st'.mem.read32 (exprAddr e + 16))) := by
  have hprefOk : instrsCallsOnly isF1HelperFn inferTypePrefix = true := rfl
  rw [byteEvalInstrs_f1Helper_to_vertical hext hprefOk] at h
  unfold inferTypePrefix at h
  have hl0 : initLocals [e] 0 = e := rfl
  have heNe0 : A.exprValid e → e ≠ 0 := A.expr_valid_ne0 e
  have heq0F : (boolToU32 (e == 0) != 0) = false := by rw [beq_false_of_ne (heNe0 heV)]; decide
  obtain ⟨_, _, h⟩ := step_localGet h; rw [hl0] at h
  obtain ⟨_, _, h⟩ := step_i32Eqz h
  obtain ⟨_, _, h⟩ := step_ifElse_false_empty heq0F h
  obtain ⟨_, _, h⟩ := step_i32Const h
  obtain ⟨_, _, _, _, st1, _, _, _, _, hp7, _, hc7, ht7, h⟩ :=
    step_call (by rfl : verticalEnv 7 = some _) decode_stat_inc h
  simp only [popArgs] at hp7; cases hp7
  obtain ⟨_, hs7, hg7, hm7st⟩ := eval_stat_inc hc7
  obtain ⟨hm7a1, hm7a2, _⟩ := stat_store_agrees (by decide : (36 : UInt32).toNat + 4 ≤ 0x2C) hm7st
  rw [hs7] at ht7; simp only [takeResults] at ht7; cases ht7
  rw [hg7] at h; dsimp only at h
  let hA1 : ArenaValid st1.mem g env lctx :=
    preserveStatStore A (by decide : (36 : UInt32).toNat + 4 ≤ 0x2C) hm7st
  -- `$chk_expr_tag(e)`
  obtain ⟨_, _, h⟩ := step_localGet h; rw [hl0] at h
  obtain ⟨_, _, _, _, st2, _, _, _, _, hp215, _, hc215, ht215, h⟩ :=
    step_call (by rfl : verticalEnv 206 = some _) decode_chk_expr_tag h
  simp only [popArgs] at hp215; cases hp215
  obtain ⟨_, hs215, hg215, hm215⟩ := eval_exprField (off := 0) (by decide) hc215
  rw [hs215] at ht215; simp only [takeResults] at ht215; cases ht215
  rw [hg215, hm215] at h; dsimp only at h
  have htagEq : st1.mem.read32 (exprAddr e + 0) = (A.denoteExpr e).tag := by
    rw [UInt32.add_zero]
    exact hA1.expr_tag_eq e heV
  obtain ⟨_, _, h⟩ := step_localSet h
  obtain ⟨_, _, h⟩ := step_localGet h
  simp only [setAt, beq_self_eq_true, ↓reduceIte] at h
  rw [htagEq] at h
  obtain ⟨_, _, h⟩ := step_i32Const h
  obtain ⟨_, _, h⟩ := step_i32LeU h
  have hleF : (boolToU32 ((A.denoteExpr e).tag ≤ 1) != 0) = false := by
    have hnot : ¬((A.denoteExpr e).tag ≤ 1) := by
      rw [UInt32.le_iff_toNat_le]; have : (1 : UInt32).toNat = 1 := rfl; omega
    simp [hnot, boolToU32]
  obtain ⟨_, _, h⟩ := step_ifElse_false_empty hleF h
  -- `$r2_ctx_for(e)`
  obtain ⟨_, _, h⟩ := step_localGet h
  simp only [setAt, beq_iff_eq, show (0 : Nat) ≠ 2 by decide, ↓reduceIte, hl0] at h
  obtain ⟨_, _, _, _, st3, _, _, _, _, hp121, _, hc121, ht121, h⟩ :=
    step_call (by rfl : verticalEnv 121 = some _) decode_r2_ctx_for h
  simp only [popArgs] at hp121; cases hp121
  obtain ⟨_, hs121, hg121, hm121⟩ := eval_r2_ctx_for hc121
  rw [hs121] at ht121; simp only [takeResults] at ht121; cases ht121
  rw [hg121, hm121] at h; dsimp only at h
  obtain ⟨_, _, h⟩ := step_localSet h
  -- `$chk_infer_cache_get(e, lk)`
  obtain ⟨_, _, h⟩ := step_localGet h
  simp only [setAt, beq_iff_eq, show (0 : Nat) ≠ 1 by decide, show (0 : Nat) ≠ 2 by decide, ↓reduceIte, hl0] at h
  obtain ⟨_, _, h⟩ := step_localGet h
  simp only [setAt, beq_self_eq_true, ↓reduceIte] at h
  obtain ⟨_, _, args239, _, st4, _, _, _, _, hp239, _, hc239, ht239, h⟩ :=
    step_call (by rfl : verticalEnv 230 = some _) decode_chk_infer_cache_get h
  simp only [popArgs] at hp239
  obtain ⟨hargs239, hcs239⟩ := Prod.mk.inj (Option.some.inj hp239)
  rw [← hargs239] at hc239; rw [← hcs239] at h
  simp only [List.nil_append, List.cons_append] at hc239
  obtain ⟨_, hg239, hm239, res0, hs239, hhit239⟩ := eval_chk_infer_cache_get_sound hA1 heV rfl hc239
  rw [hs239] at ht239; simp only [takeResults] at ht239; cases ht239
  rw [hg239, hm239] at h; dsimp only at h
  obtain ⟨_, _, h⟩ := step_localSet h
  obtain ⟨_, _, h⟩ := step_localGet h
  simp only [setAt, beq_self_eq_true, ↓reduceIte] at h
  by_cases hres0 : res0 = 0
  · subst hres0
    obtain ⟨_, _, h⟩ := step_ifElse_false_empty (by decide) h
    -- Load a, b, c, d (`216, 217, 218, 219`) and set local 3 := 0
    obtain ⟨_, _, h⟩ := step_localGet h
    simp only [setAt, beq_iff_eq, show (0 : Nat) ≠ 3 by decide, show (0 : Nat) ≠ 1 by decide,
      show (0 : Nat) ≠ 2 by decide, ↓reduceIte, hl0] at h
    obtain ⟨_, _, _, _, stA, _, _, _, _, hpA, _, hcA, htA, h⟩ :=
      step_call (by rfl : verticalEnv 207 = some _) decode_chk_expr_a h
    simp only [popArgs] at hpA; cases hpA
    obtain ⟨_, hsA, hgA, hmA⟩ := eval_exprField (off := 4) (by decide) hcA
    rw [hsA] at htA; simp only [takeResults] at htA; cases htA
    rw [hgA, hmA] at h; dsimp only at h
    obtain ⟨_, _, h⟩ := step_localSet h
    obtain ⟨_, _, h⟩ := step_localGet h
    simp only [setAt, beq_iff_eq, show (0 : Nat) ≠ 4 by decide, show (0 : Nat) ≠ 3 by decide,
      show (0 : Nat) ≠ 1 by decide, show (0 : Nat) ≠ 2 by decide, ↓reduceIte, hl0] at h
    obtain ⟨_, _, _, _, stB, _, _, _, _, hpB, _, hcB, htB, h⟩ :=
      step_call (by rfl : verticalEnv 208 = some _) decode_chk_expr_b h
    simp only [popArgs] at hpB; cases hpB
    obtain ⟨_, hsB, hgB, hmB⟩ := eval_exprField (off := 8) (by decide) hcB
    rw [hsB] at htB; simp only [takeResults] at htB; cases htB
    rw [hgB, hmB] at h; dsimp only at h
    obtain ⟨_, _, h⟩ := step_localSet h
    obtain ⟨_, _, h⟩ := step_localGet h
    simp only [setAt, beq_iff_eq, show (0 : Nat) ≠ 5 by decide, show (0 : Nat) ≠ 4 by decide,
      show (0 : Nat) ≠ 3 by decide, show (0 : Nat) ≠ 1 by decide, show (0 : Nat) ≠ 2 by decide, ↓reduceIte, hl0] at h
    obtain ⟨_, _, _, _, stC, _, _, _, _, hpC, _, hcC, htC, h⟩ :=
      step_call (by rfl : verticalEnv 209 = some _) decode_chk_expr_c h
    simp only [popArgs] at hpC; cases hpC
    obtain ⟨_, hsC, hgC, hmC⟩ := eval_exprField (off := 12) (by decide) hcC
    rw [hsC] at htC; simp only [takeResults] at htC; cases htC
    rw [hgC, hmC] at h; dsimp only at h
    obtain ⟨_, _, h⟩ := step_localSet h
    obtain ⟨_, _, h⟩ := step_localGet h
    simp only [setAt, beq_iff_eq, show (0 : Nat) ≠ 6 by decide, show (0 : Nat) ≠ 5 by decide,
      show (0 : Nat) ≠ 4 by decide, show (0 : Nat) ≠ 3 by decide, show (0 : Nat) ≠ 1 by decide,
      show (0 : Nat) ≠ 2 by decide, ↓reduceIte, hl0] at h
    obtain ⟨_, _, _, _, stD, _, _, _, _, hpD, _, hcD, htD, h⟩ :=
      step_call (by rfl : verticalEnv 210 = some _) decode_chk_expr_d h
    simp only [popArgs] at hpD; cases hpD
    obtain ⟨_, hsD, hgD, hmD⟩ := eval_exprField (off := 16) (by decide) hcD
    rw [hsD] at htD; simp only [takeResults] at htD; cases htD
    rw [hgD, hmD] at h; dsimp only at h
    obtain ⟨_, _, h⟩ := step_localSet h
    obtain ⟨_, _, h⟩ := step_i32Const h
    obtain ⟨_, _, h⟩ := step_localSet h
    obtain ⟨rfl, rfl⟩ := step_nil h
    refine ⟨rfl, hm7a1, hm7a2, ⟨hA1, rfl, rfl, rfl, rfl⟩, Or.inr ?_⟩
    refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [setAt, hl0]
  · -- Cache hit!
    have hneT : (res0 != 0) = true := by simp [bne, beq_false_of_ne hres0]
    obtain ⟨_, _, _, _, _, _, hth, hrest⟩ := step_ifElse_true hneT h
    obtain ⟨_, _, hth⟩ := step_i32Const hth
    obtain ⟨_, _, _, _, stH, _, _, _, _, hpH, _, hcH, htH, hth⟩ :=
      step_call (by rfl : verticalEnv 7 = some _) decode_stat_inc hth
    simp only [popArgs] at hpH; cases hpH
    obtain ⟨_, hsH, hgH, hmHst⟩ := eval_stat_inc hcH
    obtain ⟨hmHa1, hmHa2, _⟩ := stat_store_agrees (by decide : (40 : UInt32).toNat + 4 ≤ 0x2C) hmHst
    rw [hsH] at htH; simp only [takeResults] at htH; cases htH
    rw [hgH] at hth; dsimp only at hth
    obtain ⟨_, _, hth⟩ := step_localGet hth
    simp only [setAt, beq_self_eq_true, ↓reduceIte] at hth
    obtain ⟨rfl, rfl⟩ := step_ret hth
    rcases hrest with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
    · cases h1
    · cases h1
    · cases h1
    · obtain ⟨hresV, hTyp⟩ := hhit239 hres0
      let hA2 : ArenaValid stH.mem g env lctx :=
        preserveStatStore hA1 (by decide : (40 : UInt32).toNat + 4 ≤ 0x2C) hmHst
      exact ⟨rfl, memAgreeOn_trans hm7a1 hmHa1, memAgreeOn_trans hm7a2 hmHa2,
        ⟨hA2, rfl, rfl, rfl, rfl⟩, Or.inl ⟨rfl, res0, rfl, hres0, hresV, hTyp⟩⟩

/-- Helper: execute `inferTypeEpilogue` on `envM` after a branch produced `res ≠ 0`. -/
theorem eval_infer_type_epilogue_ext
    {envM : ModuleEnv} (hext : ExtendsVerticalEnv envM)
    {f : Nat} {m : ByteMem} {g : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx) {e lk res : UInt32} {loc : Nat → UInt32}
    {c : Control} {st' : ByteState}
    (hl0 : loc 0 = e) (hl1 : loc 1 = lk) (hl3 : loc 3 = res)
    (_heV : A.exprValid e) (hresV : A.exprValid res)
    (htyp : Spec.HasType env lctx (A.denoteExpr e) (A.denoteExpr res))
    (h : byteEvalInstrs envM f inferTypeEpilogue ⟨loc, g, m, []⟩ = .ok c st') :
    c = .normal ∧ st'.stack = [res] ∧ st'.globals = g ∧
    memAgreeOn m st'.mem 0x2C 0x35000000 ∧
    memAgreeOn m st'.mem 0x35201800 0x35202000 ∧
    (∃ A' : ArenaValid st'.mem g env lctx,
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr ∧
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel) := by
  have hepiOk : instrsCallsOnly isF1HelperFn inferTypeEpilogue = true := rfl
  rw [byteEvalInstrs_f1Helper_to_vertical hext hepiOk] at h
  unfold inferTypeEpilogue at h
  obtain ⟨_, _, h⟩ := step_localGet h; rw [hl3] at h
  obtain ⟨_, _, h⟩ := step_i32Const h
  obtain ⟨_, _, h⟩ := step_i32Ne h
  obtain ⟨_, _, h⟩ := step_localGet h; rw [hl1] at h
  obtain ⟨_, _, h⟩ := step_i32Eqz h
  obtain ⟨_, _, _, _, _, _, _, _, _, hpop117, _, hev117, htake117, h⟩ :=
    step_call (show verticalEnv 117 = some _ from rfl) decode_r2_ctx_get h
  simp only [popArgs] at hpop117; cases hpop117
  obtain ⟨_, hs117, hg117, hm117⟩ := eval_ctx_get hev117
  rw [hs117] at htake117; simp only [takeResults] at htake117; cases htake117
  rw [hg117, hm117] at h; simp only [List.cons_append, List.nil_append] at h
  obtain ⟨_, _, h⟩ := step_localGet h; rw [hl1] at h
  obtain ⟨_, _, h⟩ := step_i32Eq h
  obtain ⟨_, _, h⟩ := step_i32Or h
  obtain ⟨_, _, h⟩ := step_i32And h
  obtain ⟨_, _, cb0, st0, _, _, hb0, hcont0⟩ := step_ifElse h
  by_cases hcond : ((boolToU32 (res != 0) &&&
      (boolToU32 (lk == 0) ||| boolToU32 (r2CtxKey m g == lk))) != 0) = true
  · rw [hcond] at hb0; simp only [↓reduceIte] at hb0
    obtain ⟨_, _, hb0⟩ := step_localGet hb0; rw [hl0] at hb0
    obtain ⟨_, _, hb0⟩ := step_localGet hb0; rw [hl1] at hb0
    obtain ⟨_, _, hb0⟩ := step_localGet hb0; rw [hl3] at hb0
    obtain ⟨_, _, _, _, _, _, _, _, _, hpop240, _, hev240, htake240, hb0⟩ :=
      step_call (show verticalEnv 231 = some _ from rfl) decode_chk_infer_cache_put hb0
    simp only [popArgs] at hpop240; cases hpop240
    obtain ⟨_, hs240, hg240, hagLo, _, A', hA'eV, hA'eD, hA'lV, hA'lD⟩ :=
      eval_chk_infer_cache_put_sound A hresV htyp hev240
    rw [hs240] at htake240; simp only [takeResults] at htake240; cases htake240
    rw [hg240] at hb0; simp only [List.nil_append] at hb0
    obtain ⟨hcb0, rfl⟩ := step_nil hb0
    rcases hcont0 with ⟨_, h⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _⟩
    · obtain ⟨_, _, h⟩ := step_localGet h; rw [hl3] at h
      obtain ⟨hc, rfl⟩ := step_nil h
      exact ⟨hc, rfl, rfl,
        fun a hlo hhi => hagLo a (by omega) (by omega),
        fun a hlo hhi => hagLo a (by omega) (by omega),
        ⟨A', hA'eV, hA'eD, hA'lV, hA'lD⟩⟩
    · cases hcb0.symm.trans h0
    · cases hcb0.symm.trans h0
    · cases hcb0.symm.trans h0
  · simp only [Bool.not_eq_true] at hcond
    rw [hcond] at hb0; simp only [Bool.false_eq_true, ↓reduceIte] at hb0
    obtain ⟨hcb0, rfl⟩ := step_nil hb0
    rcases hcont0 with ⟨_, h⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _⟩
    · obtain ⟨_, _, h⟩ := step_localGet h; rw [hl3] at h
      obtain ⟨hc, rfl⟩ := step_nil h
      exact ⟨hc, rfl, rfl, memAgreeOn_refl m _ _, memAgreeOn_refl m _ _, ⟨A, rfl, rfl, rfl, rfl⟩⟩
    · cases hcb0.symm.trans h0
    · cases hcb0.symm.trans h0
    · cases hcb0.symm.trans h0


end VerticalSoundnessF3
