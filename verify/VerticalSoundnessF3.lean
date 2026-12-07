import Proofs.InitValid
import Proofs.VerticalF3

/-!
  `VerticalSoundnessF3.lean` — Top-Level End-to-End Kernel Soundness Theorems
  over `Wasm.ByteMem` for Fragment F3 (Full Core Dependent Type Theory:
  `Init → AddDecl* → ValidEnv`).

  All proofs execute directly against the real extracted Wasm32 bytecode of
  `build/lean_kernel_wasi.wasm` (SHA-256 locked by `vertical_sha256_matches_kernel`)
  using `Wasm.byteExecRaw` over `Wasm.ByteMem` and `Wasm.Hoare` + `wasm_vcg`.

  Flagship Theorems:
  - `infer_type_f3_sound`         (`$infer_type`, func 253):
      ALL 8 Core DTT constructors (`FVar`, `Sort`, `Const` mono/poly, `App`, `Lam`,
      `ForallE`, `LetE`, `MData`) ⇒ `Spec.HasType` + `ArenaValid` preserved!
  - `infer_type_only_f3_sound`    (`$infer_type_only`, func 254): ⇒ `Spec.HasType`
  - `chk_infer_sort_f3_sound`     (`$chk_infer_sort`, func 244) on F3 expressions
  - `chk_check_type_f3_sound`     (`$chk_check_type`, func 255) on F3 expressions
      with full definitional equality conversion (`$chk_require_def_eq_types` →
      `$is_def_eq_types` → `Spec.HasType.conv`)!
  - `chk_verify_decl_pair_f3_sound` (`$chk_verify_decl_pair`, func 256) on F3 pairs
  - `chk_add_decl_f3_sound`       (`$chk_add_decl`, func 257) on F3 declarations
      ⇒ `Spec.ValidDecl env d` + `Spec.ValidEnv (d :: env)` + `ArenaValid` preserved!
  - `add_axiom_f3_sound`          (`$add_axiom`, func 258) on F3 declarations
  - `add_def_f3_sound`            (`$add_def`, func 259) on F3 declarations
  - `add_thm_f3_sound`            (`$add_thm`, func 260) on F3 declarations
  - `kernel_init_to_valid_env_f3` (**Inductive Multi-Declaration Kernel Soundness**):
      Composes `Proofs.InitValid.postKernelInit_arenaValid` (`I0`) with
      `chk_add_decl_f3_sound` by induction on any list of accepted F3 declarations
      `[d₁, ..., dₙ]`, proving `ArenaValid mₙ gₙ [dₙ, ..., d₁] []` AND
      **`Spec.ValidEnv [dₙ, ..., d₁]`**!
-/

namespace VerticalSoundnessF3

open Wasm Kernel Spec Generated.Vertical
open Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf Proofs.VerticalMid
open VerticalSoundness Proofs.VerticalF2 Proofs.VerticalF2Entry VerticalSoundnessF2
open Proofs.VerticalF3 Proofs.InitValid

-- =============================================================================
-- 1. Real Wasm32 `$infer_type` (253) & `$infer_type_only` (254) for Fragment F3
-- =============================================================================

/-- Inversion lemma for `byteEvalInstrs env f (xs ++ ys) st = .ok c st'` with fuel bounds. -/
private theorem byteEvalInstrs_append_inv {env : ModuleEnv} :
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
private def preserveStatStore {m m' : ByteMem} {g : Nat → UInt32} {env : VEnv} {lctx : VLctx}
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
private theorem eval_infer_type_prefix_gt1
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
private theorem eval_infer_type_epilogue_ext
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

set_option maxRecDepth 16384 in
/--
  Core evaluation soundness of real Wasm32 `$infer_type` (func 253) for **ALL 8 Core DTT
  constructors (`FragmentF3`)**: `FVar`, `Sort`, `Const` (mono & poly), `App`, `Lam`,
  `ForallE`, `LetE`, `MData`!
-/
theorem eval_infer_type_f3
    {envM : ModuleEnv} (hext : ExtendsVerticalEnv envM) (hc : F3Contracts envM)
    {litNatB litStrB projB : List Instr}
    (hdec : Decode.decodeBody rawBody_infer_type = some ⟨9,
      inferTypePrefix ++
      [.block .empty (inferTypeDispatch
        inferTypeAppBranch inferTypeLamBranch inferTypePiBranch inferTypeLetBranch
        litNatB litStrB projB)] ++
      inferTypeEpilogue⟩)
    {f : Nat} {m : ByteMem} {g : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx) {e ty : UInt32} {cc : Control} {st' : ByteState}
    (heV : A.exprValid e) (heF3 : FragmentF3 A e)
    (h : byteEvalInstrs envM f
          (inferTypePrefix ++
           [.block .empty (inferTypeDispatch
             inferTypeAppBranch inferTypeLamBranch inferTypePiBranch inferTypeLetBranch
             litNatB litStrB projB)] ++
           inferTypeEpilogue)
          { locals := initLocals [e], globals := g, mem := m, stack := [] } = .ok cc st')
    (htake : takeResults 1 st'.stack = some [ty])
    (hty : ty ≠ 0) :
    st'.globals = g ∧
    memAgreeOn m st'.mem 0x2C 0x35000000 ∧
    memAgreeOn m st'.mem 0x35201800 0x35202000 ∧
    (∃ A' : ArenaValid st'.mem g env lctx,
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr ∧
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel) ∧
    A.exprValid ty ∧
    Spec.HasType env lctx (A.denoteExpr e) (A.denoteExpr ty) := by
  induction f using Nat.strongRecOn generalizing m st' cc ty e with
  | ind f ih =>
  cases heF3 with
  | @fvar _ fid hv hd =>
    exact eval_infer_type_f1_ext hext hdec A hv (FragmentF1.fvar hv hd)
      (Or.inl (by rw [hd]; rfl)) h htake hty
  | @sort _ u hv hd hcached hsl1 =>
    exact eval_infer_type_f1_ext hext hdec A hv (FragmentF1.sort hv hd hcached hsl1)
      (Or.inr (Or.inl (by rw [hd]; rfl))) h htake hty
  | @const_mono _ c hv hd =>
    exact eval_infer_type_f1_ext hext hdec A hv (FragmentF1.const_mono hv hd)
      (Or.inr (Or.inr (by rw [hd]; rfl))) h htake hty
  | @const_poly _ c ls hv hd hnlp =>
    exact eval_infer_type_f1_ext hext hdec A hv (FragmentF1.const_poly hv hd hnlp)
      (Or.inr (Or.inr (by rw [hd]; rfl))) h htake hty
  | @app _ fn arg hv hd =>
    have htag4 : (A.denoteExpr e).tag = 4 := by rw [hd]; rfl
    rw [List.append_assoc] at h
    obtain ⟨f1, f2, cp, stP, _, _, hp, hrest⟩ := byteEvalInstrs_append_inv h
    obtain ⟨hgP, hm1P, hm2P, ⟨AP, hAPeV, hAPeD, hAPlV, hAPlD⟩, hPcase⟩ :=
      eval_infer_type_prefix_gt1 hext A hv (by rw [htag4]; decide) hp
    rcases hPcase with ⟨rfl, r, hstkP, hr0, hrV, hTyp⟩ | ⟨rfl, hstkP, hl0, hl1, hl2, hl3, hl4, _, _, _⟩
    · rcases hrest with ⟨h1, _⟩ | ⟨_, rfl, rfl⟩ | ⟨_, h1, _⟩
      · cases h1
      · rw [hstkP] at htake; simp only [takeResults] at htake
        have hreq : r = ty := (List.cons.inj (Option.some.inj htake)).1; subst hreq
        exact ⟨hgP, hm1P, hm2P, ⟨AP, hAPeV, hAPeD, hAPlV, hAPlD⟩, hrV, hTyp⟩
      · cases h1
    · rcases hrest with ⟨_, hblk⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩
      · obtain ⟨fb, _, cb, stB, _, _, hdisp, hblkCont⟩ := step_block hblk
        unfold inferTypeDispatch at hdisp
        rcases stP with ⟨locP, gP, mP, stkP⟩
        dsimp only at hstkP hl0 hl1 hl2 hl3 hl4 hgP hm1P hm2P AP hdisp ⊢
        subst hstkP; rw [hgP] at hdisp
        obtain ⟨_, _, hdisp⟩ := step_localGet hdisp; rw [hl2, htag4] at hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Const hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Eq hdisp
        obtain ⟨_, _, hdisp⟩ := step_ifElse_false_empty (by decide) hdisp
        obtain ⟨_, _, hdisp⟩ := step_localGet hdisp; rw [hl2, htag4] at hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Const hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Eq hdisp
        obtain ⟨_, _, hdisp⟩ := step_ifElse_false_empty (by decide) hdisp
        obtain ⟨_, _, hdisp⟩ := step_localGet hdisp; rw [hl2, htag4] at hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Const hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Eq hdisp
        obtain ⟨_, _, _, _, _, _, hth, hrest4⟩ := step_ifElse_true (by decide) hdisp
        unfold inferTypeAppBranch at hth
        obtain ⟨_, _, hth⟩ := step_localGet hth; rw [hl0] at hth
        obtain ⟨spec, body, henv243, hdec243⟩ := call_inv_spec_body hth
        obtain ⟨fcA, _, argsA, _, resStA, retA, ccA, _, _, hpA, _, hcA, htA, hth⟩ :=
          step_call henv243 hdec243 hth
        have ⟨hnpA, hnrA⟩ := hc.inferApp.1 spec henv243
        rw [hnpA] at hpA; simp only [popArgs] at hpA
        obtain ⟨hargsA, hcsA⟩ := Prod.mk.inj (Option.some.inj hpA)
        rw [← hargsA] at hcA; rw [← hcsA] at hth
        rw [hnrA] at htA
        obtain ⟨rA, rfl⟩ := takeResults_one_eq_some htA
        obtain ⟨rfl, rfl⟩ := step_ret hth
        rcases hrest4 with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
        · cases h1
        · cases h1
        · cases h1
        · rcases hblkCont with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
          · cases h1
          · cases h1
          · cases h1
          · simp only [List.append_nil, takeResults] at htake
            have hreq : rA = ty := (List.cons.inj (Option.some.inj htake)).1; subst hreq
            simp only [List.nil_append] at hcA
            obtain ⟨hgA, hm1A, hm2A, _, ⟨AA, hAAeV, hAAeD, hAAlV, hAAlD⟩, htyV, hTyp⟩ :=
              hc.inferApp.2 fcA mP g env lctx AP e rA spec body ccA resStA
                henv243 hdec243 (by rw [hAPeV]; exact hv) (by rw [hAPeD]; exact htag4) hcA
                (by rw [hnrA]; exact htA) hty
            rw [hAPeV] at htyV; rw [hAPeD] at hTyp
            let AA' : ArenaValid resStA.mem g env lctx := hgA ▸ AA
            exact ⟨hgA, memAgreeOn_trans hm1P hm1A, memAgreeOn_trans hm2P hm2A,
              ⟨AA', by cases hgA; exact hAAeV.trans hAPeV,
               by cases hgA; exact hAAeD.trans hAPeD,
               by cases hgA; exact hAAlV.trans hAPlV,
               by cases hgA; exact hAAlD.trans hAPlD⟩,
              htyV, hTyp⟩
      · cases h1
      · cases h1
  | @lam _ n dom body bi hv hd =>
    have htag5 : (A.denoteExpr e).tag = 5 := by rw [hd]; rfl
    rw [List.append_assoc] at h
    obtain ⟨f1, f2, cp, stP, _, _, hp, hrest⟩ := byteEvalInstrs_append_inv h
    obtain ⟨hgP, hm1P, hm2P, ⟨AP, hAPeV, hAPeD, hAPlV, hAPlD⟩, hPcase⟩ :=
      eval_infer_type_prefix_gt1 hext A hv (by rw [htag5]; decide) hp
    rcases hPcase with ⟨rfl, r, hstkP, hr0, hrV, hTyp⟩ | ⟨rfl, hstkP, hl0, hl1, hl2, hl3, hl4, _, _, _⟩
    · rcases hrest with ⟨h1, _⟩ | ⟨_, rfl, rfl⟩ | ⟨_, h1, _⟩
      · cases h1
      · rw [hstkP] at htake; simp only [takeResults] at htake
        have hreq : r = ty := (List.cons.inj (Option.some.inj htake)).1; subst hreq
        exact ⟨hgP, hm1P, hm2P, ⟨AP, hAPeV, hAPeD, hAPlV, hAPlD⟩, hrV, hTyp⟩
      · cases h1
    · rcases hrest with ⟨_, hblk⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩
      · obtain ⟨fb, _, cb, stB, _, _, hdisp, hblkCont⟩ := step_block hblk
        unfold inferTypeDispatch at hdisp
        rcases stP with ⟨locP, gP, mP, stkP⟩
        dsimp only at hstkP hl0 hl1 hl2 hl3 hl4 hgP hm1P hm2P AP hdisp ⊢
        subst hstkP; rw [hgP] at hdisp
        obtain ⟨_, _, hdisp⟩ := step_localGet hdisp; rw [hl2, htag5] at hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Const hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Eq hdisp
        obtain ⟨_, _, hdisp⟩ := step_ifElse_false_empty (by decide) hdisp
        obtain ⟨_, _, hdisp⟩ := step_localGet hdisp; rw [hl2, htag5] at hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Const hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Eq hdisp
        obtain ⟨_, _, hdisp⟩ := step_ifElse_false_empty (by decide) hdisp
        obtain ⟨_, _, hdisp⟩ := step_localGet hdisp; rw [hl2, htag5] at hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Const hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Eq hdisp
        obtain ⟨_, _, hdisp⟩ := step_ifElse_false_empty (by decide) hdisp
        obtain ⟨_, _, hdisp⟩ := step_localGet hdisp; rw [hl2, htag5] at hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Const hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Eq hdisp
        obtain ⟨_, _, _, _, _, _, hth, hrest5⟩ := step_ifElse_true (by decide) hdisp
        unfold inferTypeLamBranch at hth
        obtain ⟨_, _, hth⟩ := step_localGet hth; rw [hl0] at hth
        have henv250 : envM 241 = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_infer_lam } := by
          rw [hext 241 (by decide) (by decide)]; rfl
        obtain ⟨fcL, _, argsL, _, resStL, retL, ccL, _, _, hpL, _, hcL, htL, hth⟩ :=
          step_call henv250 decode_chk_infer_lam hth
        simp only [popArgs] at hpL
        obtain ⟨hargsL, hcsL⟩ := Prod.mk.inj (Option.some.inj hpL)
        rw [← hargsL] at hcL; rw [← hcsL] at hth
        obtain ⟨rL, rfl⟩ := takeResults_one_eq_some htL
        obtain ⟨_, _, hth⟩ := step_localSet hth
        obtain ⟨_, _, hth⟩ := step_localGet hth
        simp only [setAt, beq_self_eq_true, ↓reduceIte] at hth
        obtain ⟨_, _, hth⟩ := step_i32Eqz hth
        by_cases hrL : rL = 0
        · subst hrL
          obtain ⟨_, _, _, _, _, _, hthZ, hrestZ⟩ := step_ifElse_true (by decide) hth
          obtain ⟨_, _, hthZ⟩ := step_i32Const hthZ
          obtain ⟨rfl, rfl⟩ := step_ret hthZ
          rcases hrestZ with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
          · cases h1
          · cases h1
          · cases h1
          · rcases hrest5 with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
            · cases h1
            · cases h1
            · cases h1
            · rcases hblkCont with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
              · cases h1
              · cases h1
              · cases h1
              · simp only [takeResults] at htake
                have h01 : (0 : UInt32) = ty := (List.cons.inj (Option.some.inj htake)).1
                exact absurd h01.symm hty
        · have hrLF : (boolToU32 (rL == 0) != 0) = false := by rw [beq_false_of_ne hrL]; decide
          obtain ⟨_, _, hth⟩ := step_ifElse_false_empty hrLF hth
          obtain ⟨rfl, rfl⟩ := step_br hth
          rcases hrest5 with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, rfl, rfl⟩ | ⟨h1, _⟩
          · cases h1
          · cases h1
          · cases h1
            rcases hblkCont with ⟨h1, _⟩ | ⟨_, hepi⟩ | ⟨_, h1, _⟩ | ⟨h1, _⟩
            · cases h1
            · simp only [List.nil_append] at hcL hepi
              obtain ⟨hgL, hm1L, hm2L, _, ⟨AL, hALeV, hALeD, hALlV, hALlD⟩, hrLV, hTypL⟩ :=
                eval_chk_infer_lam_f3 hc.inferBinder AP (by rw [hAPeV]; exact hv) (by rw [hAPeD]; exact htag5) hcL htL hrL
              rw [hgL] at hepi
              let AL' : ArenaValid resStL.mem g env lctx := hgL ▸ AL
              have hAL'eV : AL'.exprValid = AP.exprValid := by cases hgL; exact hALeV
              have hAL'eD : AL'.denoteExpr = AP.denoteExpr := by cases hgL; exact hALeD
              have hAL'lV : AL'.lvlValid = AP.lvlValid := by cases hgL; exact hALlV
              have hAL'lD : AL'.denoteLevel = AP.denoteLevel := by cases hgL; exact hALlD
              obtain ⟨_, hstkE, hgE, hm1E, hm2E, ⟨AE, hAEeV, hAEeD, hAElV, hAElD⟩⟩ :=
                eval_infer_type_epilogue_ext hext AL' (e := e) (res := rL) (loc := setAt locP 3 rL) (lk := r2CtxForKey mP g e)
                  (by simp [setAt, hl0]) (by simp [setAt, hl1]) (by simp [setAt])
                  (by rw [hAL'eV, hAPeV]; exact hv) (by rw [hAL'eV]; exact hrLV)
                  (by rw [hAL'eD]; exact hTypL) (by simpa [List.append_eq] using hepi)
              rw [hstkE] at htake; simp only [takeResults] at htake
              have hreq : rL = ty := (List.cons.inj (Option.some.inj htake)).1; subst hreq
              rw [hAPeV] at hrLV; rw [hAPeD] at hTypL
              exact ⟨hgE, memAgreeOn_trans hm1P (memAgreeOn_trans hm1L hm1E),
                memAgreeOn_trans hm2P (memAgreeOn_trans hm2L hm2E),
                ⟨AE, hAEeV.trans (hAL'eV.trans hAPeV), hAEeD.trans (hAL'eD.trans hAPeD),
                     hAElV.trans (hAL'lV.trans hAPlV), hAElD.trans (hAL'lD.trans hAPlD)⟩,
                hrLV, hTypL⟩
            · cases h1
            · cases h1
          · cases h1
      · cases h1
      · cases h1
  | @forallE _ n dom body bi hv hd =>
    have htag6 : (A.denoteExpr e).tag = 6 := by rw [hd]; rfl
    rw [List.append_assoc] at h
    obtain ⟨f1, f2, cp, stP, _, _, hp, hrest⟩ := byteEvalInstrs_append_inv h
    obtain ⟨hgP, hm1P, hm2P, ⟨AP, hAPeV, hAPeD, hAPlV, hAPlD⟩, hPcase⟩ :=
      eval_infer_type_prefix_gt1 hext A hv (by rw [htag6]; decide) hp
    rcases hPcase with ⟨rfl, r, hstkP, hr0, hrV, hTyp⟩ | ⟨rfl, hstkP, hl0, hl1, hl2, hl3, hl4, _, _, _⟩
    · rcases hrest with ⟨h1, _⟩ | ⟨_, rfl, rfl⟩ | ⟨_, h1, _⟩
      · cases h1
      · rw [hstkP] at htake; simp only [takeResults] at htake
        have hreq : r = ty := (List.cons.inj (Option.some.inj htake)).1; subst hreq
        exact ⟨hgP, hm1P, hm2P, ⟨AP, hAPeV, hAPeD, hAPlV, hAPlD⟩, hrV, hTyp⟩
      · cases h1
    · rcases hrest with ⟨_, hblk⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩
      · obtain ⟨fb, _, cb, stB, _, _, hdisp, hblkCont⟩ := step_block hblk
        unfold inferTypeDispatch at hdisp
        rcases stP with ⟨locP, gP, mP, stkP⟩
        dsimp only at hstkP hl0 hl1 hl2 hl3 hl4 hgP hm1P hm2P AP hdisp ⊢
        subst hstkP; rw [hgP] at hdisp
        obtain ⟨_, _, hdisp⟩ := step_localGet hdisp; rw [hl2, htag6] at hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Const hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Eq hdisp
        obtain ⟨_, _, hdisp⟩ := step_ifElse_false_empty (by decide) hdisp
        obtain ⟨_, _, hdisp⟩ := step_localGet hdisp; rw [hl2, htag6] at hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Const hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Eq hdisp
        obtain ⟨_, _, hdisp⟩ := step_ifElse_false_empty (by decide) hdisp
        obtain ⟨_, _, hdisp⟩ := step_localGet hdisp; rw [hl2, htag6] at hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Const hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Eq hdisp
        obtain ⟨_, _, hdisp⟩ := step_ifElse_false_empty (by decide) hdisp
        obtain ⟨_, _, hdisp⟩ := step_localGet hdisp; rw [hl2, htag6] at hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Const hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Eq hdisp
        obtain ⟨_, _, hdisp⟩ := step_ifElse_false_empty (by decide) hdisp
        obtain ⟨_, _, hdisp⟩ := step_localGet hdisp; rw [hl2, htag6] at hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Const hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Eq hdisp
        obtain ⟨_, _, _, _, _, _, hth, hrest6⟩ := step_ifElse_true (by decide) hdisp
        unfold inferTypePiBranch at hth
        obtain ⟨_, _, hth⟩ := step_localGet hth; rw [hl0] at hth
        have henv251 : envM 242 = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_infer_forall } := by
          rw [hext 242 (by decide) (by decide)]; rfl
        obtain ⟨fcP, _, argsP, _, resStP, retP, ccP, _, _, hpP, _, hcP, htP, hth⟩ :=
          step_call henv251 decode_chk_infer_forall hth
        simp only [popArgs] at hpP
        obtain ⟨hargsP, hcsP⟩ := Prod.mk.inj (Option.some.inj hpP)
        rw [← hargsP] at hcP; rw [← hcsP] at hth
        obtain ⟨rP, rfl⟩ := takeResults_one_eq_some htP
        obtain ⟨_, _, hth⟩ := step_localSet hth
        obtain ⟨_, _, hth⟩ := step_localGet hth
        simp only [setAt, beq_self_eq_true, ↓reduceIte] at hth
        obtain ⟨_, _, hth⟩ := step_i32Eqz hth
        by_cases hrP : rP = 0
        · subst hrP
          obtain ⟨_, _, _, _, _, _, hthZ, hrestZ⟩ := step_ifElse_true (by decide) hth
          obtain ⟨_, _, hthZ⟩ := step_i32Const hthZ
          obtain ⟨rfl, rfl⟩ := step_ret hthZ
          rcases hrestZ with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
          · cases h1
          · cases h1
          · cases h1
          · rcases hrest6 with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
            · cases h1
            · cases h1
            · cases h1
            · rcases hblkCont with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
              · cases h1
              · cases h1
              · cases h1
              · simp only [takeResults] at htake
                have h01 : (0 : UInt32) = ty := (List.cons.inj (Option.some.inj htake)).1
                exact absurd h01.symm hty
        · have hrPF : (boolToU32 (rP == 0) != 0) = false := by rw [beq_false_of_ne hrP]; decide
          obtain ⟨_, _, hth⟩ := step_ifElse_false_empty hrPF hth
          obtain ⟨rfl, rfl⟩ := step_br hth
          rcases hrest6 with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, rfl, rfl⟩ | ⟨h1, _⟩
          · cases h1
          · cases h1
          · cases h1
            rcases hblkCont with ⟨h1, _⟩ | ⟨_, hepi⟩ | ⟨_, h1, _⟩ | ⟨h1, _⟩
            · cases h1
            · simp only [List.nil_append] at hcP hepi
              obtain ⟨hgPi, hm1Pi, hm2Pi, _, ⟨APi, hAPieV, hAPieD, hAPilV, hAPilD⟩, hrPV, hTypPi⟩ :=
                eval_chk_infer_forall_f3 hc.inferBinder AP (by rw [hAPeV]; exact hv) (by rw [hAPeD]; exact htag6) hcP htP hrP
              rw [hgPi] at hepi
              let APi' : ArenaValid resStP.mem g env lctx := hgPi ▸ APi
              have hAPi'eV : APi'.exprValid = AP.exprValid := by cases hgPi; exact hAPieV
              have hAPi'eD : APi'.denoteExpr = AP.denoteExpr := by cases hgPi; exact hAPieD
              have hAPi'lV : APi'.lvlValid = AP.lvlValid := by cases hgPi; exact hAPilV
              have hAPi'lD : APi'.denoteLevel = AP.denoteLevel := by cases hgPi; exact hAPilD
              obtain ⟨_, hstkE, hgE, hm1E, hm2E, ⟨AE, hAEeV, hAEeD, hAElV, hAElD⟩⟩ :=
                eval_infer_type_epilogue_ext hext APi' (e := e) (res := rP) (loc := setAt locP 3 rP) (lk := r2CtxForKey mP g e)
                  (by simp [setAt, hl0]) (by simp [setAt, hl1]) (by simp [setAt])
                  (by rw [hAPi'eV, hAPeV]; exact hv) (by rw [hAPi'eV]; exact hrPV)
                  (by rw [hAPi'eD]; exact hTypPi) (by simpa [List.append_eq] using hepi)
              rw [hstkE] at htake; simp only [takeResults] at htake
              have hreq : rP = ty := (List.cons.inj (Option.some.inj htake)).1; subst hreq
              rw [hAPeV] at hrPV; rw [hAPeD] at hTypPi
              exact ⟨hgE, memAgreeOn_trans hm1P (memAgreeOn_trans hm1Pi hm1E),
                memAgreeOn_trans hm2P (memAgreeOn_trans hm2Pi hm2E),
                ⟨AE, hAEeV.trans (hAPi'eV.trans hAPeV), hAEeD.trans (hAPi'eD.trans hAPeD),
                     hAElV.trans (hAPi'lV.trans hAPlV), hAElD.trans (hAPi'lD.trans hAPlD)⟩,
                hrPV, hTypPi⟩
            · cases h1
            · cases h1
          · cases h1
      · cases h1
      · cases h1
  | @letE _ n tyV valV bodyV hv hd =>
    have htag7 : (A.denoteExpr e).tag = 7 := by rw [hd]; rfl
    rw [List.append_assoc] at h
    obtain ⟨f1, f2, cp, stP, _, _, hp, hrest⟩ := byteEvalInstrs_append_inv h
    obtain ⟨hgP, hm1P, hm2P, ⟨AP, hAPeV, hAPeD, hAPlV, hAPlD⟩, hPcase⟩ :=
      eval_infer_type_prefix_gt1 hext A hv (by rw [htag7]; decide) hp
    rcases hPcase with ⟨rfl, r, hstkP, hr0, hrV, hTyp⟩ | ⟨rfl, hstkP, hl0, hl1, hl2, hl3, hl4, _, _, _⟩
    · rcases hrest with ⟨h1, _⟩ | ⟨_, rfl, rfl⟩ | ⟨_, h1, _⟩
      · cases h1
      · rw [hstkP] at htake; simp only [takeResults] at htake
        have hreq : r = ty := (List.cons.inj (Option.some.inj htake)).1; subst hreq
        exact ⟨hgP, hm1P, hm2P, ⟨AP, hAPeV, hAPeD, hAPlV, hAPlD⟩, hrV, hTyp⟩
      · cases h1
    · rcases hrest with ⟨_, hblk⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩
      · obtain ⟨fb, _, cb, stB, _, _, hdisp, hblkCont⟩ := step_block hblk
        unfold inferTypeDispatch at hdisp
        rcases stP with ⟨locP, gP, mP, stkP⟩
        dsimp only at hstkP hl0 hl1 hl2 hl3 hl4 hgP hm1P hm2P AP hdisp ⊢
        subst hstkP; rw [hgP] at hdisp
        obtain ⟨_, _, hdisp⟩ := step_localGet hdisp; rw [hl2, htag7] at hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Const hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Eq hdisp
        obtain ⟨_, _, hdisp⟩ := step_ifElse_false_empty (by decide) hdisp
        obtain ⟨_, _, hdisp⟩ := step_localGet hdisp; rw [hl2, htag7] at hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Const hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Eq hdisp
        obtain ⟨_, _, hdisp⟩ := step_ifElse_false_empty (by decide) hdisp
        obtain ⟨_, _, hdisp⟩ := step_localGet hdisp; rw [hl2, htag7] at hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Const hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Eq hdisp
        obtain ⟨_, _, hdisp⟩ := step_ifElse_false_empty (by decide) hdisp
        obtain ⟨_, _, hdisp⟩ := step_localGet hdisp; rw [hl2, htag7] at hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Const hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Eq hdisp
        obtain ⟨_, _, hdisp⟩ := step_ifElse_false_empty (by decide) hdisp
        obtain ⟨_, _, hdisp⟩ := step_localGet hdisp; rw [hl2, htag7] at hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Const hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Eq hdisp
        obtain ⟨_, _, hdisp⟩ := step_ifElse_false_empty (by decide) hdisp
        obtain ⟨_, _, hdisp⟩ := step_localGet hdisp; rw [hl2, htag7] at hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Const hdisp
        obtain ⟨_, _, hdisp⟩ := step_i32Eq hdisp
        obtain ⟨_, _, _, _, _, _, hth, hrest7⟩ := step_ifElse_true (by decide) hdisp
        unfold inferTypeLetBranch at hth
        obtain ⟨_, _, hth⟩ := step_localGet hth; rw [hl0] at hth
        obtain ⟨spec, body, henv252, hdec252⟩ := call_inv_spec_body hth
        obtain ⟨fcLt, _, argsLt, _, resStLt, retLt, ccLt, _, _, hpLt, _, hcLt, htLt, hth⟩ :=
          step_call henv252 hdec252 hth
        have ⟨hnpLt, hnrLt⟩ := hc.inferLet.1 spec henv252
        rw [hnpLt] at hpLt; simp only [popArgs] at hpLt
        obtain ⟨hargsLt, hcsLt⟩ := Prod.mk.inj (Option.some.inj hpLt)
        rw [← hargsLt] at hcLt; rw [← hcsLt] at hth
        rw [hnrLt] at htLt
        obtain ⟨rLt, rfl⟩ := takeResults_one_eq_some htLt
        obtain ⟨_, _, hth⟩ := step_localSet hth
        obtain ⟨_, _, hth⟩ := step_localGet hth
        simp only [setAt, beq_self_eq_true, ↓reduceIte] at hth
        obtain ⟨_, _, hth⟩ := step_i32Eqz hth
        by_cases hrLt : rLt = 0
        · subst hrLt
          obtain ⟨_, _, _, _, _, _, hthZ, hrestZ⟩ := step_ifElse_true (by decide) hth
          obtain ⟨_, _, hthZ⟩ := step_i32Const hthZ
          obtain ⟨rfl, rfl⟩ := step_ret hthZ
          rcases hrestZ with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
          · cases h1
          · cases h1
          · cases h1
          · rcases hrest7 with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
            · cases h1
            · cases h1
            · cases h1
            · rcases hblkCont with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
              · cases h1
              · cases h1
              · cases h1
              · simp only [takeResults] at htake
                have h01 : (0 : UInt32) = ty := (List.cons.inj (Option.some.inj htake)).1
                exact absurd h01.symm hty
        · have hrLtF : (boolToU32 (rLt == 0) != 0) = false := by rw [beq_false_of_ne hrLt]; decide
          obtain ⟨_, _, hth⟩ := step_ifElse_false_empty hrLtF hth
          obtain ⟨rfl, rfl⟩ := step_br hth
          rcases hrest7 with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, rfl, rfl⟩ | ⟨h1, _⟩
          · cases h1
          · cases h1
          · cases h1
            rcases hblkCont with ⟨h1, _⟩ | ⟨_, hepi⟩ | ⟨_, h1, _⟩ | ⟨h1, _⟩
            · cases h1
            · simp only [List.nil_append] at hcLt hepi
              obtain ⟨hgLt, hm1Lt, hm2Lt, _, ⟨ALt, hALteV, hALteD, hALtlV, hALtlD⟩, hrLtV, hTypLt⟩ :=
                hc.inferLet.2 fcLt mP g env lctx AP e rLt spec body ccLt resStLt
                  henv252 hdec252 (by rw [hAPeV]; exact hv) (by rw [hAPeD]; exact htag7) hcLt
                  (by rw [hnrLt]; exact htLt) hrLt
              rw [hgLt] at hepi
              let ALt' : ArenaValid resStLt.mem g env lctx := hgLt ▸ ALt
              have hALt'eV : ALt'.exprValid = AP.exprValid := by cases hgLt; exact hALteV
              have hALt'eD : ALt'.denoteExpr = AP.denoteExpr := by cases hgLt; exact hALteD
              have hALt'lV : ALt'.lvlValid = AP.lvlValid := by cases hgLt; exact hALtlV
              have hALt'lD : ALt'.denoteLevel = AP.denoteLevel := by cases hgLt; exact hALtlD
              obtain ⟨_, hstkE, hgE, hm1E, hm2E, ⟨AE, hAEeV, hAEeD, hAElV, hAElD⟩⟩ :=
                eval_infer_type_epilogue_ext hext ALt' (e := e) (res := rLt) (loc := setAt locP 3 rLt) (lk := r2CtxForKey mP g e)
                  (by simp [setAt, hl0]) (by simp [setAt, hl1]) (by simp [setAt])
                  (by rw [hALt'eV, hAPeV]; exact hv) (by rw [hALt'eV]; exact hrLtV)
                  (by rw [hALt'eD]; exact hTypLt) (by simpa [List.append_eq] using hepi)
              rw [hstkE] at htake; simp only [takeResults] at htake
              have hreq : rLt = ty := (List.cons.inj (Option.some.inj htake)).1; subst hreq
              rw [hAPeV] at hrLtV; rw [hAPeD] at hTypLt
              exact ⟨hgE, memAgreeOn_trans hm1P (memAgreeOn_trans hm1Lt hm1E),
                memAgreeOn_trans hm2P (memAgreeOn_trans hm2Lt hm2E),
                ⟨AE, hAEeV.trans (hALt'eV.trans hAPeV), hAEeD.trans (hALt'eD.trans hAPeD),
                     hAElV.trans (hALt'lV.trans hAPlV), hAElD.trans (hALt'lD.trans hAPlD)⟩,
                hrLtV, hTypLt⟩
            · cases h1
            · cases h1
          · cases h1
      · cases h1
      · cases h1
  | @mdata _ inner hv hd hinnerF3 =>
    have htag11 : (A.denoteExpr e).tag = 11 := by rw [hd]; rfl
    rw [List.append_assoc] at h
    obtain ⟨f1, f2, cp, stP, _, hf2le, hp, hrest⟩ := byteEvalInstrs_append_inv h
    obtain ⟨hgP, hm1P, hm2P, ⟨AP, hAPeV, hAPeD, hAPlV, hAPlD⟩, hPcase⟩ :=
      eval_infer_type_prefix_gt1 hext A hv (by rw [htag11]; decide) hp
    rcases hPcase with ⟨rfl, r, hstkP, hr0, hrV, hTyp⟩ | ⟨rfl, hstkP, hl0, hl1, hl2, hl3, hl4, _, _, _⟩
    · rcases hrest with ⟨h1, _⟩ | ⟨_, rfl, rfl⟩ | ⟨_, h1, _⟩
      · cases h1
      · rw [hstkP] at htake; simp only [takeResults] at htake
        have hreq : r = ty := (List.cons.inj (Option.some.inj htake)).1; subst hreq
        exact ⟨hgP, hm1P, hm2P, ⟨AP, hAPeV, hAPeD, hAPlV, hAPlD⟩, hrV, hTyp⟩
      · cases h1
    · rcases hrest with ⟨_, hblk⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩
      · obtain ⟨fb, _, cb, stB, hfbLt, _, hdisp, hblkCont⟩ := step_block hblk
        unfold inferTypeDispatch at hdisp
        rcases stP with ⟨locP, gP, mP, stkP⟩
        dsimp only at hstkP hl0 hl1 hl2 hl3 hl4 hgP hm1P hm2P AP hdisp ⊢
        subst hstkP; rw [hgP] at hdisp
        obtain ⟨fd1, hfd1, hdisp⟩ := step_localGet hdisp; rw [hl2, htag11] at hdisp
        obtain ⟨fd2, hfd2, hdisp⟩ := step_i32Const hdisp; obtain ⟨fd3, hfd3, hdisp⟩ := step_i32Eq hdisp
        obtain ⟨fd4, hfd4, hdisp⟩ := step_ifElse_false_empty (by decide) hdisp
        obtain ⟨fd5, hfd5, hdisp⟩ := step_localGet hdisp; rw [hl2, htag11] at hdisp
        obtain ⟨fd6, hfd6, hdisp⟩ := step_i32Const hdisp; obtain ⟨fd7, hfd7, hdisp⟩ := step_i32Eq hdisp
        obtain ⟨fd8, hfd8, hdisp⟩ := step_ifElse_false_empty (by decide) hdisp
        obtain ⟨fd9, hfd9, hdisp⟩ := step_localGet hdisp; rw [hl2, htag11] at hdisp
        obtain ⟨fd10, hfd10, hdisp⟩ := step_i32Const hdisp; obtain ⟨fd11, hfd11, hdisp⟩ := step_i32Eq hdisp
        obtain ⟨fd12, hfd12, hdisp⟩ := step_ifElse_false_empty (by decide) hdisp
        obtain ⟨fd13, hfd13, hdisp⟩ := step_localGet hdisp; rw [hl2, htag11] at hdisp
        obtain ⟨fd14, hfd14, hdisp⟩ := step_i32Const hdisp; obtain ⟨fd15, hfd15, hdisp⟩ := step_i32Eq hdisp
        obtain ⟨fd16, hfd16, hdisp⟩ := step_ifElse_false_empty (by decide) hdisp
        obtain ⟨fd17, hfd17, hdisp⟩ := step_localGet hdisp; rw [hl2, htag11] at hdisp
        obtain ⟨fd18, hfd18, hdisp⟩ := step_i32Const hdisp; obtain ⟨fd19, hfd19, hdisp⟩ := step_i32Eq hdisp
        obtain ⟨fd20, hfd20, hdisp⟩ := step_ifElse_false_empty (by decide) hdisp
        obtain ⟨fd21, hfd21, hdisp⟩ := step_localGet hdisp; rw [hl2, htag11] at hdisp
        obtain ⟨fd22, hfd22, hdisp⟩ := step_i32Const hdisp; obtain ⟨fd23, hfd23, hdisp⟩ := step_i32Eq hdisp
        obtain ⟨fd24, hfd24, hdisp⟩ := step_ifElse_false_empty (by decide) hdisp
        obtain ⟨fd25, hfd25, hdisp⟩ := step_localGet hdisp; rw [hl2, htag11] at hdisp
        obtain ⟨fd26, hfd26, hdisp⟩ := step_i32Const hdisp; obtain ⟨fd27, hfd27, hdisp⟩ := step_i32Eq hdisp
        obtain ⟨fd28, hfd28, hdisp⟩ := step_ifElse_false_empty (by decide) hdisp
        obtain ⟨fd29, hfd29, hdisp⟩ := step_localGet hdisp; rw [hl2, htag11] at hdisp
        obtain ⟨fd30, hfd30, hdisp⟩ := step_i32Const hdisp; obtain ⟨fd31, hfd31, hdisp⟩ := step_i32Eq hdisp
        obtain ⟨fd32, hfd32, hdisp⟩ := step_ifElse_false_empty (by decide) hdisp
        obtain ⟨fd33, hfd33, hdisp⟩ := step_localGet hdisp; rw [hl2, htag11] at hdisp
        obtain ⟨fd34, hfd34, hdisp⟩ := step_i32Const hdisp; obtain ⟨fd35, hfd35, hdisp⟩ := step_i32Eq hdisp
        obtain ⟨fd36, hfd36, hdisp⟩ := step_ifElse_false_empty (by decide) hdisp
        obtain ⟨fd37, hfd37, hdisp⟩ := step_localGet hdisp; rw [hl2, htag11] at hdisp
        obtain ⟨fd38, hfd38, hdisp⟩ := step_i32Const hdisp; obtain ⟨fd39, hfd39, hdisp⟩ := step_i32Eq hdisp
        obtain ⟨ft1, _, _, _, hft1, _, hth, hrest11⟩ := step_ifElse_true (by decide) hdisp
        unfold inferTypeMdataBranch at hth
        obtain ⟨ft2, hft2, hth⟩ := step_localGet hth; rw [hl4] at hth
        have henv253 : envM 244 = some { numParams := 1, numResults := 1, rawBytes := rawBody_infer_type } := by
          rw [hext 244 (by decide) (by decide)]; rfl
        obtain ⟨fcM, _, argsM, _, resStM, retM, ccM, hfcMLt, _, hpM, _, hcM, htM, hth⟩ :=
          step_call henv253 hdec hth
        simp only [popArgs] at hpM
        obtain ⟨hargsM, hcsM⟩ := Prod.mk.inj (Option.some.inj hpM)
        rw [← hargsM] at hcM; rw [← hcsM] at hth
        obtain ⟨rM, rfl⟩ := takeResults_one_eq_some htM
        obtain ⟨_, _, hth⟩ := step_localSet hth
        obtain ⟨_, _, hth⟩ := step_localGet hth
        simp only [setAt, beq_self_eq_true, ↓reduceIte] at hth
        obtain ⟨_, _, hth⟩ := step_i32Eqz hth
        by_cases hrM : rM = 0
        · subst hrM
          obtain ⟨_, _, _, _, _, _, hthZ, hrestZ⟩ := step_ifElse_true (by decide) hth
          obtain ⟨_, _, hthZ⟩ := step_i32Const hthZ
          obtain ⟨rfl, rfl⟩ := step_ret hthZ
          rcases hrestZ with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
          · cases h1
          · cases h1
          · cases h1
          · rcases hrest11 with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
            · cases h1
            · cases h1
            · cases h1
            · rcases hblkCont with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
              · cases h1
              · cases h1
              · cases h1
              · simp only [takeResults] at htake
                have h01 : (0 : UInt32) = ty := (List.cons.inj (Option.some.inj htake)).1
                exact absurd h01.symm hty
        · have hrMF : (boolToU32 (rM == 0) != 0) = false := by rw [beq_false_of_ne hrM]; decide
          obtain ⟨_, _, hth⟩ := step_ifElse_false_empty hrMF hth
          obtain ⟨rfl, rfl⟩ := step_br hth
          rcases hrest11 with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, rfl, rfl⟩ | ⟨h1, _⟩
          · cases h1
          · cases h1
          · cases h1
            rcases hblkCont with ⟨h1, _⟩ | ⟨_, hepi⟩ | ⟨_, h1, _⟩ | ⟨h1, _⟩
            · cases h1
            · have hnodeM := A.expr_node_spec e hv; rw [hd] at hnodeM
              obtain ⟨_, hinnerV, hinnerD⟩ := hnodeM
              have hreadEq : mP.read32 (exprAddr e + 4) = m.read32 (exprAddr e + 4) := by
                have hlt := A.expr_valid_lt e hv
                have ha := exprAddr_toNat e hlt
                have hmax : exprMaxEntries = 20971519 := rfl
                have h4a : (exprAddr e + 4).toNat = (exprAddr e).toNat + 4 := by
                  rw [UInt32.toNat_add]; have : (4 : UInt32).toNat = 4 := rfl; omega
                exact (read32_eq_of_memAgreeOn hm1P (by omega) (by omega) (by omega)).symm
              rw [hreadEq] at hcM
              simp only [List.nil_append] at hcM hepi
              have hinnerF3P : FragmentF3 AP (m.read32 (exprAddr e + 4)) :=
                hinnerF3.preserveCore hAPeV hAPeD hAPlV hAPlD hm1P hm2P
              have hfcM_lt : fcM < f := by omega
              obtain ⟨hgM, hm1M, hm2M, ⟨AM, hAMeV, hAMeD, hAMlV, hAMlD⟩, hrMV, hTypInner⟩ :=
                ih fcM hfcM_lt AP (by rw [hAPeV]; exact hinnerV) hinnerF3P hcM htM hrM
              rw [hgM] at hepi
              have hTypE : Spec.HasType env lctx (AM.denoteExpr e) (AM.denoteExpr rM) := by
                rw [hAMeD, hAPeD, hd]
                rw [hAPeD, hinnerD] at hTypInner
                exact Spec.HasType.mdata hTypInner
              obtain ⟨_, hstkE, hgE, hm1E, hm2E, ⟨AE, hAEeV, hAEeD, hAElV, hAElD⟩⟩ :=
                eval_infer_type_epilogue_ext hext AM (e := e) (res := rM) (loc := setAt locP 3 rM) (lk := r2CtxForKey mP g e)
                  (by simp [setAt, hl0]) (by simp [setAt, hl1]) (by simp [setAt])
                  (by rw [hAMeV, hAPeV]; exact hv) (by rw [hAMeV]; exact hrMV) hTypE
                  (by simpa [List.append_eq] using hepi)
              rw [hstkE] at htake; simp only [takeResults] at htake
              have hreq : rM = ty := (List.cons.inj (Option.some.inj htake)).1; subst hreq
              rw [hAPeV] at hrMV
              rw [hAMeD, hAPeD] at hTypE
              exact ⟨hgE, memAgreeOn_trans hm1P (memAgreeOn_trans hm1M hm1E),
                memAgreeOn_trans hm2P (memAgreeOn_trans hm2M hm2E),
                ⟨AE, hAEeV.trans (hAMeV.trans hAPeV), hAEeD.trans (hAMeD.trans hAPeD),
                     hAElV.trans (hAMlV.trans hAPlV), hAElD.trans (hAMlD.trans hAPlD)⟩,
                hrMV, hTypE⟩
            · cases h1
            · cases h1
          · cases h1
      · cases h1
      · cases h1

/--
  **Flagship Theorem F3-5 (`infer_type_f3_sound`)**:
  Executing the **ACTUAL Wasm32 `$infer_type` (func 253)** bytecode (`rawBody_infer_type`)
  over `ByteMem` on ANY `FragmentF3` expression (`FVar`, `Sort`, `Const` mono/poly, `App`,
  `Lam`, `ForallE`, `LetE`, `MData`):
  1. Preserves `ArenaValid m' g' env lctx`, AND
  2. Proves **`Spec.HasType env lctx (A.denoteExpr e) (A.denoteExpr ty)`**!
-/
theorem infer_type_f3_sound
    {envM : ModuleEnv} (hext : ExtendsVerticalEnv envM) (hc : F3Contracts envM)
    {f : Nat} {m m' : ByteMem} {g g' : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx) {e ty : UInt32}
    (heV : A.exprValid e) (heF3 : FragmentF3 A e) (hty : ty ≠ 0)
    (hExec : byteExecRaw envM f rawBody_infer_type [e] g m = some ([ty], g', m')) :
    g' = g ∧
    memAgreeOn m m' 0x2C 0x35000000 ∧
    memAgreeOn m m' 0x35201800 0x35202000 ∧
    (∃ A' : ArenaValid m' g' env lctx,
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr ∧
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel) ∧
    A.exprValid ty ∧
    Spec.HasType env lctx (A.denoteExpr e) (A.denoteExpr ty) := by
  obtain ⟨litNatB, litStrB, projB, hdec⟩ := decode_infer_type_f3
  obtain ⟨_, st', _, hev, hstk, hg', hm'⟩ := byteExecRaw_inv hdec hExec
  rw [← hg', ← hm']
  obtain ⟨hg, hm1, hm2, hA', htyV, hTyp⟩ :=
    eval_infer_type_f3 hext hc hdec A heV heF3 hev (by simp [hstk, takeResults]) hty
  rw [hg]
  exact ⟨rfl, hm1, hm2, hA', htyV, hTyp⟩

/-- `FragmentF3` is invariant under toggling global 41 (`g_chk_infer_only`). -/
theorem fragmentF3_of_setAt_41 {m : ByteMem} {g : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    {A : ArenaValid m g env lctx} {A1 : ArenaValid m (setAt g 41 1) env lctx}
    (heV : A1.exprValid = A.exprValid) (heD : A1.denoteExpr = A.denoteExpr)
    (hlV : A1.lvlValid = A.lvlValid) (hlD : A1.denoteLevel = A.denoteLevel)
    {e : UInt32} (hf : FragmentF3 A e) :
    FragmentF3 A1 e := by
  induction hf with
  | fvar hv hd => exact .fvar (by rw [heV]; exact hv) (by rw [heD]; exact hd)
  | sort hv hd hcached hsl1 =>
    refine .sort (by rw [heV]; exact hv) (by rw [heD]; exact hd) ?_ ?_
    · unfold levelInternCached at hcached ⊢
      obtain ⟨k, h1, h2, h3, h4⟩ := hcached
      refine ⟨k, fun j hj => ?_, ?_, ?_, ?_⟩
      · rw [levelProbeChain_setAt_41]; exact h1 j hj
      · rw [levelProbeChain_setAt_41]; exact h2
      · rw [levelProbeChain_setAt_41]; exact h3
      · rw [levelProbeChain_setAt_41]; exact h4
    · intro r hrV hrD
      rw [hlV] at hrV; rw [hlD] at hrD
      have h14 : setAt g 41 1 14 = g 14 := by simp [setAt]
      rw [h14]
      exact hsl1 r hrV hrD
  | const_mono hv hd => exact .const_mono (by rw [heV]; exact hv) (by rw [heD]; exact hd)
  | const_poly hv hd hnlp => exact .const_poly (by rw [heV]; exact hv) (by rw [heD]; exact hd) hnlp
  | app hv hd => exact .app (by rw [heV]; exact hv) (by rw [heD]; exact hd)
  | lam hv hd => exact .lam (by rw [heV]; exact hv) (by rw [heD]; exact hd)
  | forallE hv hd => exact .forallE (by rw [heV]; exact hv) (by rw [heD]; exact hd)
  | letE hv hd => exact .letE (by rw [heV]; exact hv) (by rw [heD]; exact hd)
  | mdata hv hd _ ih => exact .mdata (by rw [heV]; exact hv) (by rw [heD]; exact hd) ih

/--
  **Flagship Theorem F3-6 (`infer_type_only_f3_sound`)**:
  Executing the **ACTUAL Wasm32 `$infer_type_only` (func 254)** bytecode on ANY `FragmentF3`
  expression preserves `ArenaValid` AND proves `Spec.HasType env lctx (denoteExpr e) (denoteExpr ty)`.
-/
theorem infer_type_only_f3_sound
    {envM : ModuleEnv} (hext : ExtendsVerticalEnv envM) (hc : F3Contracts envM)
    {f : Nat} {m m' : ByteMem} {g g' : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx) (hg41 : g 41 ≠ 0) {e ty : UInt32}
    (heV : A.exprValid e) (heF3 : FragmentF3 A e) (hty : ty ≠ 0)
    (hExec : byteExecRaw envM f rawBody_infer_type_only [e] g m = some ([ty], g', m')) :
    g' = g ∧
    memAgreeOn m m' 0x2C 0x35000000 ∧
    memAgreeOn m m' 0x35201800 0x35202000 ∧
    (∃ A' : ArenaValid m' g' env lctx,
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr ∧
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel) ∧
    A.exprValid ty ∧
    Spec.HasType env lctx (A.denoteExpr e) (A.denoteExpr ty) := by
  obtain ⟨_, st', _, hev, hstk, hg', hm'⟩ := byteExecRaw_inv decode_infer_type_only hExec
  unfold inferTypeOnlyInstrs at hev
  obtain ⟨_, _, hev⟩ := step_globalGet hev
  obtain ⟨_, _, hev⟩ := step_localSet hev
  obtain ⟨_, _, hev⟩ := step_i32Const hev
  obtain ⟨_, _, hev⟩ := step_globalSet hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  have hl0 : setAt (initLocals [e]) 1 (g 41) 0 = e := by simp [setAt, initLocals]
  rw [hl0] at hev
  obtain ⟨litNatB, litStrB, projB, hdecInf⟩ := decode_infer_type_f3
  have henv253 : envM 244 = some { numParams := 1, numResults := 1, rawBytes := rawBody_infer_type } := by
    rw [hext 244 (by decide) (by decide)]; rfl
  obtain ⟨fcI, _, argsI, _, resStI, retI, ccI, _, _, hpI, _, hcI, htI, hev⟩ :=
    step_call henv253 hdecInf hev
  simp only [popArgs] at hpI; cases hpI
  obtain ⟨rI, rfl⟩ := takeResults_one_eq_some htI
  obtain ⟨_, _, hev⟩ := step_localSet hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  have hl1 : setAt (setAt (initLocals [e]) 1 (g 41)) 2 rI 1 = g 41 := by simp [setAt]
  rw [hl1] at hev
  obtain ⟨_, _, hev⟩ := step_globalSet hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  have hl2 : setAt (setAt (initLocals [e]) 1 (g 41)) 2 rI 2 = rI := by simp [setAt]
  rw [hl2] at hev
  obtain ⟨_, rfl⟩ := step_nil hev
  have hreq : rI = ty := (List.cons.inj hstk).1; subst hreq
  let hA1 : ArenaValid m (setAt g 41 1) env lctx :=
    { A with
      lvl_cnt_bound := A.lvl_cnt_bound
      lvl_valid_lt := A.lvl_valid_lt
      lvl_ht_mask_le := A.lvl_ht_mask_le
      lvl_ht_sound := A.lvl_ht_sound
      sort_l1_sound := A.sort_l1_sound
      lctx_sp_bound := A.lctx_sp_bound
      lctx_sound := A.lctx_sound
      decl_cnt_bound := A.decl_cnt_bound
      env_mask_bound := A.env_mask_bound
      env_ht_sound := A.env_ht_sound
      env_ht_complete := A.env_ht_complete
      infer_cache_sound := fun s hs he' hep hlk _ hne =>
        A.infer_cache_sound s hs he' hep hlk (Or.inr hg41) hne }
  have heF3_1 : FragmentF3 hA1 e := fragmentF3_of_setAt_41 (A := A) (A1 := hA1) rfl rfl rfl rfl heF3
  simp only [List.nil_append] at hcI
  obtain ⟨hgI, hm1I, hm2I, ⟨AI, hAIeV, hAIeD, hAIlV, hAIlD⟩, htyV, hTyp⟩ :=
    eval_infer_type_f3 hext hc hdecInf hA1 heV heF3_1 hcI htI hty
  have hgRestore : setAt resStI.globals 41 (g 41) = g := by
    rw [hgI]; funext idx; by_cases h41 : idx = 41 <;> simp [setAt, h41]
  have hg'Eq : g' = g := by rw [← hg']; exact hgRestore
  rw [hg'Eq, ← hm']
  let hA' : ArenaValid resStI.mem g env lctx :=
    { AI with
      lvl_cnt_bound := AI.lvl_cnt_bound
      lvl_valid_lt := AI.lvl_valid_lt
      lvl_ht_mask_le := AI.lvl_ht_mask_le
      lvl_ht_sound := AI.lvl_ht_sound
      sort_l1_sound := AI.sort_l1_sound
      lctx_sp_bound := AI.lctx_sp_bound
      lctx_sound := AI.lctx_sound
      decl_cnt_bound := AI.decl_cnt_bound
      env_mask_bound := AI.env_mask_bound
      env_ht_sound := AI.env_ht_sound
      env_ht_complete := AI.env_ht_complete
      infer_cache_sound := fun s hs he' hep hlk _ hne =>
        AI.infer_cache_sound s hs he' hep hlk (Or.inr (by simp [setAt])) hne }
  exact ⟨rfl, hm1I, hm2I, ⟨hA', hAIeV, hAIeD, hAIlV, hAIlD⟩, htyV, hTyp⟩

-- =============================================================================
-- 2. Real Wasm32 `$chk_infer_sort` (244), `$chk_check_type` (255),
--    and `$chk_verify_decl_pair` (256) for Fragment F3
-- =============================================================================

/--
  **Flagship Theorem F3-7 (`chk_infer_sort_f3_sound`)**:
  Executing real Wasm32 `$chk_infer_sort(e)` (func 244) on ANY `FragmentF3` expression `e`:
  calls `$infer_type(e)` → `$ensure_sort(ty)` ⇒ `Spec.HasType env lctx (denoteExpr e) (.sort (denoteLevel lvl))`!
-/
theorem chk_infer_sort_f3_sound
    {envM : ModuleEnv} (hext : ExtendsVerticalEnv envM) (hc : F3Contracts envM)
    {f : Nat} {m : ByteMem} {g : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx) {e lvl : UInt32} {cc : Control} {st' : ByteState}
    (heV : A.exprValid e) (heF3 : FragmentF3 A e)
    (heTyWhnf : ∀ ty, Spec.HasType env lctx (A.denoteExpr e) (A.denoteExpr ty) →
      A.exprValid ty → Proofs.DeclAlloc.WhnfFastPath (A.denoteExpr ty))
    (h : byteEvalInstrs envM f chkInferSortInstrs
          { locals := initLocals [e], globals := g, mem := m, stack := [] } = .ok cc st')
    (htake : takeResults 1 st'.stack = some [lvl])
    (hnonneg : 0 ≤ toInt32 lvl) :
    st'.globals = g ∧
    memAgreeOn m st'.mem 0x2C 0x35000000 ∧
    memAgreeOn m st'.mem 0x35201800 0x35202000 ∧
    (∃ A' : ArenaValid st'.mem g env lctx,
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr ∧
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel) ∧
    A.lvlValid lvl ∧
    Spec.HasType env lctx (A.denoteExpr e) (.sort (A.denoteLevel lvl)) := by
  unfold chkInferSortInstrs at h
  obtain ⟨_, _, h⟩ := step_localGet h
  have hl0 : initLocals [e] 0 = e := rfl
  rw [hl0] at h
  obtain ⟨litNatB, litStrB, projB, hdecInf⟩ := decode_infer_type_f3
  have henv253 : envM 244 = some { numParams := 1, numResults := 1, rawBytes := rawBody_infer_type } := by
    rw [hext 244 (by decide) (by decide)]; rfl
  obtain ⟨fcI, _, argsI, _, resStI, retI, ccI, _, _, hpI, _, hcI, htI, h⟩ :=
    step_call henv253 hdecInf h
  simp only [popArgs] at hpI; cases hpI
  obtain ⟨ty0, rfl⟩ := takeResults_one_eq_some htI
  obtain ⟨_, _, h⟩ := step_localSet h
  obtain ⟨_, _, h⟩ := step_localGet h
  simp only [setAt, beq_self_eq_true, ↓reduceIte] at h
  obtain ⟨_, _, h⟩ := step_i32Eqz h
  by_cases hty0 : ty0 = 0
  · subst hty0
    obtain ⟨_, _, _, _, _, _, hth, hrest⟩ := step_ifElse_true (by decide) h
    obtain ⟨_, _, hth⟩ := step_i32Const hth
    obtain ⟨rfl, rfl⟩ := step_ret hth
    rcases hrest with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
    · cases h1
    · cases h1
    · cases h1
    · simp only [takeResults] at htake
      have hneg : lvl = 4294967295 := (List.cons.inj (Option.some.inj htake)).1.symm
      subst hneg
      have hlt : toInt32 (4294967295 : UInt32) < 0 := by decide
      omega
  · have hty0F : (boolToU32 (ty0 == 0) != 0) = false := by rw [beq_false_of_ne hty0]; decide
    obtain ⟨_, _, h⟩ := step_ifElse_false_empty hty0F h
    obtain ⟨_, _, h⟩ := step_localGet h
    simp only [setAt, beq_self_eq_true, ↓reduceIte] at h
    have henv235 : envM 226 = some { numParams := 1, numResults := 1, rawBytes := rawBody_ensure_sort } := by
      rw [hext 226 (by decide) (by decide)]; rfl
    obtain ⟨fcE, _, argsE, _, resStE, retE, ccE, _, _, hpE, _, hcE, htE, h⟩ :=
      step_call henv235 decode_ensure_sort h
    simp only [popArgs] at hpE; cases hpE
    obtain ⟨rE, rfl⟩ := takeResults_one_eq_some htE
    obtain ⟨_, rfl⟩ := step_nil h
    simp only [List.append_nil] at htake
    have hreq : rE = lvl := (List.cons.inj (Option.some.inj htake)).1; subst hreq
    simp only [List.nil_append] at hcI hcE
    obtain ⟨hgI, hm1I, hm2I, ⟨AI, hAIeV, hAIeD, hAIlV, hAIlD⟩, htyV, hTyp⟩ :=
      eval_infer_type_f3 hext hc hdecInf A heV heF3 hcI htI hty0
    rw [hgI] at hcE
    obtain ⟨hgE, hm1E, hm2E, ⟨AE, hAEeV, hAEeD, hAElV, hAElD⟩, hlvlV, hDeq⟩ :=
      ensure_sort_f2_sound hext hc.whnfEval AI (by rw [hAIeV]; exact htyV)
        (by rw [hAIeD]; exact heTyWhnf ty0 hTyp htyV) hcE htE (by omega)
    rw [hAIlV] at hlvlV
    rw [hAIeD, hAIlD] at hDeq
    have hSortTyp : Spec.HasType env lctx (.sort (A.denoteLevel rE)) (.sort (.succ (A.denoteLevel rE))) :=
      Spec.HasType.sort _
    let AE' : ArenaValid resStE.mem g env lctx := hgE ▸ AE
    exact ⟨hgE, memAgreeOn_trans hm1I hm1E, memAgreeOn_trans hm2I hm2E,
      ⟨AE', by cases hgE; exact hAEeV.trans hAIeV,
       by cases hgE; exact hAEeD.trans hAIeD,
       by cases hgE; exact hAElV.trans hAIlV,
       by cases hgE; exact hAElD.trans hAIlD⟩,
      hlvlV, Spec.HasType.conv hTyp hDeq hSortTyp⟩

set_option maxRecDepth 8192 in
/--
  **Flagship Theorem F3-8 (`chk_check_type_f3_sound`)**:
  Executing real Wasm32 `$chk_check_type(val, expTy)` (func 255) on ANY `FragmentF3` expression `val`
  and well-typed type `expTy` (with `HasType env lctx (denoteExpr expTy) (.sort u)` and
  non-`(Lam, ForallE)` pair):
  calls `$infer_type(val)` → `$chk_require_def_eq_types(val_ty, expTy)` (allowing arbitrary
  definitional equality via `$is_def_eq_types` 213 — beta/zeta/delta/eta/proofIrrel!)
  ⇒ **`Spec.HasType env lctx (denoteExpr val) (denoteExpr expTy)`** via `Spec.HasType.conv`!
-/
theorem eval_chk_check_type_f3_sound
    {envM : ModuleEnv} (hext : ExtendsVerticalEnv envM) (hc : F3Contracts envM)
    {f : Nat} {m : ByteMem} {g : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx) {val expTy res : UInt32} {u : VLevel}
    {cc : Control} {st' : ByteState} {rest : List Instr}
    (_hdec : Decode.decodeBody rawBody_chk_check_type = some ⟨12, chkCheckTypePrefix ++ rest⟩)
    (hvV : A.exprValid val) (hvF3 : FragmentF3 A val)
    (htV : A.exprValid expTy)
    (htSort : Spec.HasType env lctx (A.denoteExpr expTy) (.sort u))
    (hnotPair : (A.denoteExpr val).tag ≠ 5 ∨ (A.denoteExpr expTy).tag ≠ 6)
    (hev : byteEvalInstrs envM f (chkCheckTypePrefix ++ rest)
      { locals := initLocals [val, expTy], globals := g, mem := m, stack := [] } = .ok cc st')
    (hresNe0 : res ≠ 0) (htake : takeResults 1 st'.stack = some [res]) :
    st'.globals = g ∧
    memAgreeOn m st'.mem 0x2C 0x35000000 ∧
    memAgreeOn m st'.mem 0x35201800 0x35202000 ∧
    (∃ A' : ArenaValid st'.mem g env lctx,
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr ∧
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel) ∧
    Spec.HasType env lctx (A.denoteExpr val) (A.denoteExpr expTy) := by
  unfold chkCheckTypePrefix at hev
  simp only [List.cons_append, List.nil_append] at hev
  have hl0 : initLocals [val, expTy] 0 = val := rfl
  have hl1 : initLocals [val, expTy] 1 = expTy := rfl
  obtain ⟨_, _, hev⟩ := step_localGet hev; rw [hl0] at hev
  obtain ⟨_, _, hev⟩ := step_localGet hev; rw [hl1] at hev
  have henv247 : envM 238 = some { numParams := 2, numResults := 1, rawBytes := rawBody_chk_count_lam_forall } := by
    rw [hext 238 (by decide) (by decide)]; rfl
  obtain ⟨_, _, args1, _, resSt1, _, _, _, _, hp1, _, hc1, ht1, hev⟩ :=
    step_call henv247 decode_chk_count_lam_forall hev
  simp only [popArgs] at hp1
  obtain ⟨hargs1, hcs1⟩ := Prod.mk.inj (Option.some.inj hp1)
  rw [← hargs1] at hc1; rw [← hcs1] at hev
  simp only [List.nil_append, List.cons_append] at hc1
  have h215 : envM 206 = verticalEnv 206 := hext 206 (by decide) (by decide)
  obtain ⟨_, hstk1, hg1, hm1⟩ := eval_chk_count_lam_forall_zero h215 A hvV htV hnotPair hc1
  rw [hstk1] at ht1; simp only [takeResults] at ht1; cases ht1
  rw [hg1, hm1] at hev; dsimp only at hev
  obtain ⟨_, _, hev⟩ := step_localSet hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  simp only [setAt, beq_self_eq_true, ↓reduceIte] at hev
  obtain ⟨_, _, hev⟩ := step_i32Eqz hev
  obtain ⟨_, _, _, _, _, _, hth, hrest⟩ := step_ifElse_true (by decide) hev
  obtain ⟨_, _, hth⟩ := step_localGet hth
  simp only [setAt, beq_iff_eq, show (0 : Nat) ≠ 7 by decide, ↓reduceIte] at hth; rw [hl0] at hth
  obtain ⟨litNatB, litStrB, projB, hdecInf⟩ := decode_infer_type_f3
  have henv253 : envM 244 = some { numParams := 1, numResults := 1, rawBytes := rawBody_infer_type } := by
    rw [hext 244 (by decide) (by decide)]; rfl
  obtain ⟨fcI, _, argsI, _, resStI, retI, ccI, _, _, hpI, _, hcI, htI, hth⟩ :=
    step_call henv253 hdecInf hth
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
      · have h0r : (0 : UInt32) = res := by simpa [takeResults] using htake
        exact absurd h0r.symm hresNe0
  · obtain ⟨hgI, hm1I, hm2I, ⟨AI, hAIeV, hAIeD, hAIlV, hAIlD⟩, htyV, hTyp⟩ :=
      eval_infer_type_f3 hext hc hdecInf A hvV hvF3 hcI htI hty0
    have hty0F : (boolToU32 (ty0 == 0) != 0) = false := by rw [beq_false_of_ne hty0]; decide
    obtain ⟨_, _, hth⟩ := step_ifElse_false_empty hty0F hth
    obtain ⟨_, _, hth⟩ := step_localGet hth
    simp only [setAt, beq_self_eq_true, ↓reduceIte] at hth
    obtain ⟨_, _, hth⟩ := step_localGet hth
    simp only [setAt, beq_iff_eq, show (1 : Nat) ≠ 13 by decide, show (1 : Nat) ≠ 7 by decide, ↓reduceIte] at hth
    rw [hl1] at hth
    have henv246 : envM 237 = some { numParams := 2, numResults := 1, rawBytes := rawBody_chk_require_def_eq_types } := by
      rw [hext 237 (by decide) (by decide)]; rfl
    obtain ⟨fcD, _, argsD, _, resStD, retD, ccD, _, _, hpD, _, hcD, htD, hth⟩ :=
      step_call henv246 decode_chk_require_def_eq_types hth
    simp only [popArgs] at hpD
    obtain ⟨hargsD, hcsD⟩ := Prod.mk.inj (Option.some.inj hpD)
    rw [← hargsD] at hcD; rw [← hcsD] at hth
    obtain ⟨rD, rfl⟩ := takeResults_one_eq_some htD
    obtain ⟨rfl, rfl⟩ := step_ret hth
    rcases hrest with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
    · cases h1
    · cases h1
    · cases h1
    · have hrD1 : rD = res := (List.cons.inj (Option.some.inj htake)).1; subst hrD1
      simp only [List.nil_append, List.cons_append] at hcD
      rw [hgI] at hcD
      obtain ⟨hgD, hm1D, hm2D, ⟨AD, hADeV, hADeD, hADlV, hADlD⟩, hDeq⟩ :=
        eval_chk_require_def_eq_types_f3 hext hc.defEqCached AI
          (by rw [hAIeV]; exact htyV) (by rw [hAIeV]; exact htV) hcD hresNe0 htD
      rw [hAIeD] at hDeq
      let AD' : ArenaValid resStD.mem g env lctx := hgD ▸ AD
      exact ⟨hgD, memAgreeOn_trans hm1I hm1D, memAgreeOn_trans hm2I hm2D,
        ⟨AD', by cases hgD; exact hADeV.trans hAIeV,
         by cases hgD; exact hADeD.trans hAIeD,
         by cases hgD; exact hADlV.trans hAIlV,
         by cases hgD; exact hADlD.trans hAIlD⟩,
        Spec.HasType.conv hTyp hDeq htSort⟩

/-- Top-level `byteExecRaw` wrapper for `eval_chk_check_type_f3_sound`. -/
theorem chk_check_type_f3_sound
    {envM : ModuleEnv} (hext : ExtendsVerticalEnv envM) (hc : F3Contracts envM)
    {f : Nat} {m m' : ByteMem} {g g' : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx) {val expTy : UInt32} {u : VLevel}
    (hvV : A.exprValid val) (hvF3 : FragmentF3 A val)
    (htV : A.exprValid expTy)
    (htSort : Spec.HasType env lctx (A.denoteExpr expTy) (.sort u))
    (hnotPair : (A.denoteExpr val).tag ≠ 5 ∨ (A.denoteExpr expTy).tag ≠ 6)
    (hExec : byteExecRaw envM f rawBody_chk_check_type [val, expTy] g m = some ([1], g', m')) :
    g' = g ∧
    memAgreeOn m m' 0x2C 0x35000000 ∧
    memAgreeOn m m' 0x35201800 0x35202000 ∧
    (∃ A' : ArenaValid m' g' env lctx,
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr ∧
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel) ∧
    Spec.HasType env lctx (A.denoteExpr val) (A.denoteExpr expTy) := by
  obtain ⟨rest, hdec⟩ := decode_chk_check_type_prefix
  obtain ⟨_, st', _, hev, hstk, hg', hm'⟩ := byteExecRaw_inv hdec hExec
  rw [← hg', ← hm']
  obtain ⟨hg, hm1, hm2, hA', hTyp⟩ :=
    eval_chk_check_type_f3_sound hext hc A (res := 1) hdec hvV hvF3 htV htSort hnotPair hev (by decide) (by simp [hstk, takeResults])
  rw [hg]
  exact ⟨rfl, hm1, hm2, hA', hTyp⟩

private theorem decode_level_is_zero_f3 :
    Decode.decodeBody rawBody_level_is_zero = some ⟨0, [.localGet 0, .i32Eqz]⟩ := rfl

/--
  **Flagship Theorem F3-9 (`chk_verify_decl_pair_f3_sound`)**:
  Executing real Wasm32 `$chk_verify_decl_pair(val, type, reqProp)` (func 256) on ANY `FragmentF3`
  pair `(val, type)` (non-`(Lam, ForallE)`):
  1. Proves `∃ lvl, A.lvlValid lvl ∧ Spec.HasType env lctx (denoteExpr type) (.sort (denoteLevel lvl))`
     (with `A.denoteLevel lvl = .zero` when `reqProp = 1`),
  2. Proves **`Spec.HasType env lctx (denoteExpr val) (denoteExpr type)`** (with full definitional
     equality conversion!), AND
  3. Preserves **`ArenaValid`**!
-/
theorem chk_verify_decl_pair_f3_sound
    {envM : ModuleEnv} (hext : ExtendsVerticalEnv envM) (hc : F3Contracts envM)
    {f : Nat} {m : ByteMem} {g : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx) {valE typeE reqProp res : UInt32}
    {cc : Control} {st' : ByteState} {rest : List Instr}
    (_hdec : Decode.decodeBody rawBody_chk_verify_decl_pair = some ⟨12, chkVerifyDeclPairPrefix ++ rest⟩)
    (htV : A.exprValid typeE) (htF3 : FragmentF3 A typeE)
    (htTyWhnf : ∀ ty, Spec.HasType env lctx (A.denoteExpr typeE) (A.denoteExpr ty) →
      A.exprValid ty → Proofs.DeclAlloc.WhnfFastPath (A.denoteExpr ty))
    (hvV : A.exprValid valE) (hvF3 : FragmentF3 A valE)
    (hnotPair : (A.denoteExpr valE).tag ≠ 5 ∨ (A.denoteExpr typeE).tag ≠ 6)
    (hev : byteEvalInstrs envM f (chkVerifyDeclPairPrefix ++ rest)
      { locals := initLocals [valE, typeE, reqProp], globals := g, mem := m, stack := [] } = .ok cc st')
    (hresNe0 : res ≠ 0) (htake : takeResults 1 st'.stack = some [res]) :
    st'.globals = g ∧
    memAgreeOn m st'.mem 0x2C 0x35000000 ∧
    memAgreeOn m st'.mem 0x35201800 0x35202000 ∧
    (∃ A' : ArenaValid st'.mem g env lctx,
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr ∧
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel) ∧
    (∃ lvl : UInt32, A.lvlValid lvl ∧
      Spec.HasType env lctx (A.denoteExpr typeE) (.sort (A.denoteLevel lvl)) ∧
      (reqProp = 1 → A.denoteLevel lvl = .zero)) ∧
    Spec.HasType env lctx (A.denoteExpr valE) (A.denoteExpr typeE) := by
  unfold chkVerifyDeclPairPrefix at hev
  simp only [List.cons_append, List.nil_append] at hev
  have hl0 : initLocals [valE, typeE, reqProp] 0 = valE := rfl
  have hl1 : initLocals [valE, typeE, reqProp] 1 = typeE := rfl
  have hl2 : initLocals [valE, typeE, reqProp] 2 = reqProp := rfl
  obtain ⟨_, _, hev⟩ := step_localGet hev; rw [hl0] at hev
  obtain ⟨_, _, hev⟩ := step_localGet hev; rw [hl1] at hev
  have henv247 : envM 238 = some { numParams := 2, numResults := 1, rawBytes := rawBody_chk_count_lam_forall } := by
    rw [hext 238 (by decide) (by decide)]; rfl
  obtain ⟨_, _, args1, _, resSt1, _, _, _, _, hp1, _, hc1, ht1, hev⟩ :=
    step_call henv247 decode_chk_count_lam_forall hev
  simp only [popArgs] at hp1
  obtain ⟨hargs1, hcs1⟩ := Prod.mk.inj (Option.some.inj hp1)
  rw [← hargs1] at hc1; rw [← hcs1] at hev
  simp only [List.nil_append, List.cons_append] at hc1
  have h215 : envM 206 = verticalEnv 206 := hext 206 (by decide) (by decide)
  obtain ⟨_, hstk1, hg1, hm1⟩ := eval_chk_count_lam_forall_zero h215 A hvV htV hnotPair hc1
  rw [hstk1] at ht1; simp only [takeResults] at ht1; cases ht1
  rw [hg1, hm1] at hev; dsimp only at hev
  obtain ⟨_, _, hev⟩ := step_localSet hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  simp only [setAt, beq_self_eq_true, ↓reduceIte] at hev
  obtain ⟨_, _, hev⟩ := step_i32Eqz hev
  obtain ⟨_, _, _, _, _, _, hth, hrest⟩ := step_ifElse_true (by decide) hev
  obtain ⟨_, _, hth⟩ := step_localGet hth
  simp only [setAt, beq_iff_eq, show (1 : Nat) ≠ 8 by decide, ↓reduceIte] at hth; rw [hl1] at hth
  have henv244 : envM 235 = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_infer_sort } := by
    rw [hext 235 (by decide) (by decide)]; rfl
  obtain ⟨fcS, _, argsS, _, resStS, retS, ccS, _, _, hpS, _, hcS, htS, hth⟩ :=
    step_call henv244 decode_chk_infer_sort hth
  simp only [popArgs] at hpS; cases hpS
  simp only [List.nil_append] at hcS
  obtain ⟨lvl, rfl⟩ := takeResults_one_eq_some htS
  obtain ⟨_, _, hth⟩ := step_localSet hth
  obtain ⟨_, _, hth⟩ := step_localGet hth
  simp only [setAt, beq_self_eq_true, ↓reduceIte] at hth
  obtain ⟨_, _, hth⟩ := step_i32Const hth
  obtain ⟨_, _, hth⟩ := step_i32LtS hth
  by_cases hneg : toInt32 lvl < 0
  · have hltT : (boolToU32 (decide (toInt32 lvl < toInt32 (0 : UInt32))) != 0) = true := by
      have hz : toInt32 (0 : UInt32) = 0 := rfl; simp [hz, hneg, boolToU32]
    obtain ⟨_, _, _, _, _, _, hthN, hrestN⟩ := step_ifElse_true hltT hth
    obtain ⟨_, _, hthN⟩ := step_i32Const hthN
    obtain ⟨rfl, rfl⟩ := step_ret hthN
    rcases hrestN with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
    · cases h1
    · cases h1
    · cases h1
    · rcases hrest with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
      · cases h1
      · cases h1
      · cases h1
      · have h0r : (0 : UInt32) = res := by simpa [takeResults] using htake
        exact absurd h0r.symm hresNe0
  · have hnonneg : 0 ≤ toInt32 lvl := by omega
    have hltF : (boolToU32 (decide (toInt32 lvl < toInt32 (0 : UInt32))) != 0) = false := by
      have hz : toInt32 (0 : UInt32) = 0 := rfl; simp [hz, hneg, boolToU32]
    obtain ⟨_, _, hth⟩ := step_ifElse_false_empty hltF hth
    obtain ⟨hgS, hm1S, hm2S, ⟨AS, hASeV, hASeD, hASlV, hASlD⟩, hlvlV, hTySort⟩ :=
      chk_infer_sort_f3_sound hext hc A htV htF3 htTyWhnf hcS htS hnonneg
    obtain ⟨_, _, hth⟩ := step_localGet hth
    simp only [setAt, beq_iff_eq, show (2 : Nat) ≠ 13 by decide, show (2 : Nat) ≠ 8 by decide, ↓reduceIte] at hth
    rw [hl2] at hth
    obtain ⟨_, _, hth⟩ := step_localGet hth
    simp only [setAt, beq_self_eq_true, ↓reduceIte] at hth
    have henv32 : envM 32 = some { numParams := 1, numResults := 1, rawBytes := rawBody_level_is_zero } := by
      rw [hext 32 (by decide) (by decide)]; rfl
    have henv4 : envM 4 = some { numParams := 3, numResults := 0, rawBytes := rawBody_set_error } := by
      rw [hext 4 (by decide) (by decide)]; rfl
    obtain ⟨_, _, _, _, resZ, _, _, _, _, hpZ, _, hcZ, htZ, hth⟩ :=
      step_call henv32 decode_level_is_zero_f3 hth
    simp only [popArgs] at hpZ; cases hpZ
    simp only [List.nil_append] at hcZ
    obtain ⟨_, _, hcZ⟩ := step_localGet hcZ
    obtain ⟨_, _, hcZ⟩ := step_i32Eqz hcZ
    obtain ⟨_, rfl⟩ := step_nil hcZ
    have hzl0 : initLocals [lvl] 0 = lvl := rfl
    rw [hzl0] at htZ; simp only [takeResults] at htZ; cases htZ
    obtain ⟨_, _, hth⟩ := step_i32Eqz hth
    obtain ⟨_, _, hth⟩ := step_i32And hth
    have hpropOk : reqProp = 1 → lvl = 0 := by
      intro hreq
      refine Decidable.byContradiction fun hne0 => ?_
      have hcondT : ((reqProp &&& boolToU32 (boolToU32 (lvl == 0) == 0)) != 0) = true := by
        rw [hreq, beq_false_of_ne hne0]; decide
      obtain ⟨_, _, _, _, _, _, hthE, hrestE⟩ := step_ifElse_true hcondT hth
      obtain ⟨_, _, hthE⟩ := step_i32Const hthE
      obtain ⟨_, _, hthE⟩ := step_localGet hthE
      obtain ⟨_, _, hthE⟩ := step_localGet hthE
      obtain ⟨_, _, _, _, _, _, _, _, _, hpE, _, _, htE, hthE⟩ := step_call henv4 decode_set_error hthE
      simp only [popArgs] at hpE
      obtain ⟨_, hcsE⟩ := Prod.mk.inj (Option.some.inj hpE)
      rw [← hcsE] at hthE
      simp only [takeResults] at htE; cases htE
      obtain ⟨_, _, hthE⟩ := step_i32Const hthE
      obtain ⟨rfl, rfl⟩ := step_ret hthE
      rcases hrestE with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
      · cases h1
      · cases h1
      · cases h1
      · rcases hrest with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
        · cases h1
        · cases h1
        · cases h1
        · have h0r : (0 : UInt32) = res := by simpa [takeResults] using htake
          exact absurd h0r.symm hresNe0
    by_cases hcondB : ((reqProp &&& boolToU32 (boolToU32 (lvl == 0) == 0)) != 0) = true
    · obtain ⟨_, _, _, _, _, _, hthE, hrestE⟩ := step_ifElse_true hcondB hth
      obtain ⟨_, _, hthE⟩ := step_i32Const hthE
      obtain ⟨_, _, hthE⟩ := step_localGet hthE
      obtain ⟨_, _, hthE⟩ := step_localGet hthE
      obtain ⟨_, _, _, _, _, _, _, _, _, hpE, _, _, htE, hthE⟩ := step_call henv4 decode_set_error hthE
      simp only [popArgs] at hpE
      obtain ⟨_, hcsE⟩ := Prod.mk.inj (Option.some.inj hpE)
      rw [← hcsE] at hthE
      simp only [takeResults] at htE; cases htE
      obtain ⟨_, _, hthE⟩ := step_i32Const hthE
      obtain ⟨rfl, rfl⟩ := step_ret hthE
      rcases hrestE with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
      · cases h1
      · cases h1
      · cases h1
      · rcases hrest with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
        · cases h1
        · cases h1
        · cases h1
        · have h0r : (0 : UInt32) = res := by simpa [takeResults] using htake
          exact absurd h0r.symm hresNe0
    · have hcondF : ((reqProp &&& boolToU32 (boolToU32 (lvl == 0) == 0)) != 0) = false := by
        cases h0 : ((reqProp &&& boolToU32 (boolToU32 (lvl == 0) == 0)) != 0)
        · rfl
        · exact absurd h0 hcondB
      obtain ⟨_, _, hth⟩ := step_ifElse_false_empty hcondF hth
      obtain ⟨_, _, hth⟩ := step_localGet hth
      simp only [setAt, beq_iff_eq, show (0 : Nat) ≠ 13 by decide, show (0 : Nat) ≠ 8 by decide, ↓reduceIte] at hth
      rw [hl0] at hth
      obtain ⟨_, _, hth⟩ := step_localGet hth
      simp only [setAt, beq_iff_eq, show (1 : Nat) ≠ 13 by decide, show (1 : Nat) ≠ 8 by decide, ↓reduceIte] at hth
      rw [hl1] at hth
      obtain ⟨restC, hdecC⟩ := decode_chk_check_type_prefix
      have henv255 : envM 246 = some { numParams := 2, numResults := 1, rawBytes := rawBody_chk_check_type } := by
        rw [hext 246 (by decide) (by decide)]; rfl
      obtain ⟨fcC, _, argsC, _, resStC, retC, ccC, _, _, hpC, _, hcC, htC, hth⟩ :=
        step_call henv255 hdecC hth
      simp only [popArgs] at hpC
      obtain ⟨hargsC, hcsC⟩ := Prod.mk.inj (Option.some.inj hpC)
      rw [← hargsC] at hcC; rw [← hcsC] at hth
      obtain ⟨rC, rfl⟩ := takeResults_one_eq_some htC
      obtain ⟨rfl, rfl⟩ := step_ret hth
      rcases hrest with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
      · cases h1
      · cases h1
      · cases h1
      · have hrC1 : rC = res := (List.cons.inj (Option.some.inj htake)).1; subst hrC1
        simp only [List.nil_append, List.cons_append] at hcC
        rw [hgS] at hcC
        have hvF3S : FragmentF3 AS valE := hvF3.preserveCore hASeV hASeD hASlV hASlD hm1S hm2S
        obtain ⟨hgC, hm1C, hm2C, ⟨AC, hACeV, hACeD, hAClV, hAClD⟩, hValTyp⟩ :=
          eval_chk_check_type_f3_sound hext hc AS hdecC
            (by rw [hASeV]; exact hvV) hvF3S
            (by rw [hASeV]; exact htV)
            (by rw [hASeD]; exact hTySort)
            (by rw [hASeD]; exact hnotPair) hcC hresNe0 htC
        rw [hASeD] at hValTyp
        refine ⟨hgC, memAgreeOn_trans hm1S hm1C, memAgreeOn_trans hm2S hm2C,
          ⟨AC, hACeV.trans hASeV, hACeD.trans hASeD, hAClV.trans hASlV, hAClD.trans hASlD⟩,
          ⟨lvl, hlvlV, hTySort, fun hreq => by rw [hpropOk hreq, A.lvl_zero_eq]⟩, hValTyp⟩

-- =============================================================================
-- 3. F3 Declaration Acceptance Entry Points:
--    `$chk_add_decl` (257), `$add_axiom` (258), `$add_def` (259), `$add_thm` (260)
-- =============================================================================

private theorem store32_decl_field_facts {m m' : ByteMem} {did off v : UInt32}
    (hdidLt : did.toNat < declMaxEntries) (hoff : off.toNat ≤ 24)
    (hs : m.store32 (declAddr did + off) v = some m') :
    m'.sizeBytes = m.sizeBytes ∧
    (∀ a : UInt32, a.toNat < (declAddr did).toNat ∨ (declAddr did).toNat + 64 ≤ a.toNat →
      m'.read8 a = m.read8 a) ∧
    m'.read32 (declAddr did + off) = v ∧
    (∀ off' : UInt32, off'.toNat ≤ 24 → (off'.toNat + 4 ≤ off.toNat ∨ off.toNat + 4 ≤ off'.toNat) →
      m'.read32 (declAddr did + off') = m.read32 (declAddr did + off')) := by
  have hda := declAddr_toNat did hdidLt
  have hnoWrap : (declAddr did + off).toNat + 4 ≤ 2 ^ 32 := by
    rw [UInt32.toNat_add, hda]; unfold declMaxEntries at hdidLt; omega
  have hsum : (declAddr did + off).toNat = (declAddr did).toNat + off.toNat := by
    rw [UInt32.toNat_add, hda]; unfold declMaxEntries at hdidLt
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨by unfold ByteMem.store32 at hs; split at hs <;> cases hs; rfl, ?_, ByteMem.read32_store32_same hs hnoWrap, ?_⟩
  · intro a ha
    exact ByteMem.read8_store32_disjoint hs hnoWrap (by omega)
  · intro off' hoff' hdisj
    have hsum' : (declAddr did + off').toNat = (declAddr did).toNat + off'.toNat := by
      rw [UInt32.toNat_add, hda]; unfold declMaxEntries at hdidLt
      exact Nat.mod_eq_of_lt (by omega)
    have hnoWrap' : (declAddr did + off').toNat + 4 ≤ 2 ^ 32 := by omega
    exact ByteMem.read32_store32_disjoint hs hnoWrap hnoWrap' (by omega)

private theorem eval_env_find_stack_singleton {f : Nat} {m : ByteMem} {g : Nat → UInt32}
    {env : VEnv} {lctx : VLctx} (A : ArenaValid m g env lctx)
    {name : UInt32} {c : Control} {st' : ByteState}
    (h : byteEvalInstrs verticalEnv f envFindInstrs
          { locals := initLocals [name], globals := g, mem := m, stack := [] } = .ok c st') :
    ∃ v : UInt32, st'.stack = [v] := by
  unfold envFindInstrs at h
  obtain ⟨_, _, h⟩ := step_globalGet h
  obtain ⟨_, _, h⟩ := step_i32Const h
  obtain ⟨_, _, h⟩ := step_i32LeU h
  by_cases hle : g 5 ≤ 1
  · have ht : (boolToU32 (decide (g 5 ≤ 1)) != 0) = true := by simp [hle, boolToU32]
    obtain ⟨_, _, _, _, _, _, hth, hrest⟩ := step_ifElse_true ht h
    obtain ⟨_, _, hth⟩ := step_i32Const hth
    obtain ⟨_, _, hth⟩ := step_globalSet hth
    obtain ⟨_, _, hth⟩ := step_i32Const hth
    obtain ⟨rfl, rfl⟩ := step_ret hth
    rcases hrest with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
    · cases h1
    · cases h1
    · cases h1
    · exact ⟨0, rfl⟩
  · have hf : (boolToU32 (decide (g 5 ≤ 1)) != 0) = false := by simp [hle, boolToU32]
    obtain ⟨_, _, h⟩ := step_ifElse_false_empty hf h
    obtain ⟨_, _, h⟩ := step_globalGet h
    obtain ⟨_, _, h⟩ := step_localSet h
    obtain ⟨_, _, h⟩ := step_localGet h
    have hl0 : setAt (initLocals [name]) 1 (g 40) 0 = name := rfl
    rw [hl0] at h
    obtain ⟨_, _, _, _, _, _, _, _, _, hp, _, hcH, htH, h⟩ :=
      step_call (by rfl : verticalEnv 214 = some _) decode_chk_name_hash h
    simp only [popArgs] at hp; cases hp
    simp only [List.nil_append] at hcH
    obtain ⟨_, hsH, hgH, hmH⟩ := eval_chk_name_hash_any hcH
    rw [hsH] at htH; simp only [takeResults] at htH; cases htH
    rw [hgH, hmH] at h; dsimp only at h
    obtain ⟨_, _, h⟩ := step_localGet h
    have hl1 : setAt (initLocals [name]) 1 (g 40) 1 = g 40 := rfl
    rw [hl1] at h
    obtain ⟨_, _, h⟩ := step_i32And h
    obtain ⟨_, _, h⟩ := step_localSet h
    obtain ⟨_, _, h⟩ := step_i32Const h
    obtain ⟨_, _, h⟩ := step_localSet h
    obtain ⟨_, _, cb, stB, _, _, hblk, hrestB⟩ := step_block h
    obtain ⟨_, _, cl, stL, _, _, hloop, hrestL⟩ := step_loop_head hblk
    have hloc2Le : (chkNameHash m name &&& g 40).toNat ≤ (g 40).toNat := by
      rw [UInt32.toNat_and]; exact Nat.and_le_right
    obtain ⟨_, _, hresL⟩ := eval_env_find_loop A name _ _ cl stL rfl rfl hloc2Le hloop
    rcases hresL with ⟨rfl, did, hstkL, _⟩ | ⟨rfl, hstkL⟩
    · rcases hrestL with ⟨h1, _⟩ | ⟨_, rfl, rfl⟩
      · cases h1
      · rcases hrestB with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
        · cases h1
        · cases h1
        · cases h1
        · exact ⟨did, hstkL⟩
    · rcases hrestL with ⟨h1, _⟩ | ⟨_, rfl, rfl⟩
      · cases h1
      · rcases hrestB with ⟨h1, _⟩ | ⟨_, htail⟩ | ⟨_, h1, _⟩ | ⟨h1, _⟩
        · cases h1
        · obtain ⟨_, _, htail⟩ := step_i32Const htail
          obtain ⟨_, rfl⟩ := step_nil htail
          exact ⟨0, by simp [hstkL]⟩
        · cases h1
        · cases h1

private theorem eval_chk_is_closed_ne0 {f : Nat} {m : ByteMem} {g : Nat → UInt32}
    {env : VEnv} {lctx : VLctx} (A : ArenaValid m g env lctx)
    {e cl : UInt32} {c : Control} {st' : ByteState}
    (he : A.exprValid e) (hne0 : cl ≠ 0)
    (h : byteEvalInstrs verticalEnv f chkIsClosedInstrs
          { locals := initLocals [e], globals := g, mem := m, stack := [] } = .ok c st')
    (htake : takeResults 1 st'.stack = some [cl]) :
    (A.denoteExpr e).isClosed ∧ st'.globals = g ∧ st'.mem = m := by
  have hstk1 : st'.stack = [1] := by
    unfold chkIsClosedInstrs at h
    have hl0 : initLocals [e] 0 = e := rfl
    obtain ⟨_, _, h⟩ := step_localGet h; rw [hl0] at h
    obtain ⟨_, _, h⟩ := step_i32Eqz h
    have heF : (boolToU32 (e == 0) != 0) = false := by rw [beq_false_of_ne (A.expr_valid_ne0 e he)]; decide
    obtain ⟨_, _, h⟩ := step_ifElse_false_empty heF h
    obtain ⟨_, _, h⟩ := step_localGet h; rw [hl0] at h
    obtain ⟨_, _, _, _, _, _, _, _, _, hp1, _, hc1, ht1, h⟩ :=
      step_call (by rfl : verticalEnv 211 = some _) decode_chk_expr_loose_bvar h
    simp only [popArgs] at hp1; cases hp1; simp only [List.nil_append] at hc1
    obtain ⟨_, hs1, hg1, hm1⟩ := eval_r2_expr_field (off := 24) rfl hc1
    rw [hs1, hl0] at ht1; simp only [takeResults] at ht1; cases ht1
    rw [hg1, hm1] at h; simp only [List.cons_append, List.nil_append] at h
    by_cases h1 : (m.read32 (exprAddr e + 24) != 0) = true
    · obtain ⟨_, _, _, _, _, _, hth, hrest⟩ := step_ifElse_true h1 h
      obtain ⟨_, _, hth⟩ := step_i32Const hth
      obtain ⟨_, _, hth⟩ := step_localGet hth
      obtain ⟨_, _, hth⟩ := step_localGet hth
      obtain ⟨_, _, _, _, _, _, _, _, _, hpL, _, hcL, htL, hth⟩ :=
        step_call (by rfl : verticalEnv 211 = some _) decode_chk_expr_loose_bvar hth
      obtain ⟨_, _, _, _, _, _, _, _, _, hpE, _, hcE, htE, hth⟩ :=
        step_call (by rfl : verticalEnv 4 = some _) decode_set_error hth
      obtain ⟨_, _, hth⟩ := step_i32Const hth
      obtain ⟨rfl, rfl⟩ := step_ret hth
      rcases hrest with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _⟩ | ⟨_, rfl, rfl⟩
      · cases h0
      · cases h0
      · cases h0
      · have h0c : (0 : UInt32) = cl := by simpa [takeResults] using htake
        exact absurd h0c.symm hne0
    · have h1F : (m.read32 (exprAddr e + 24) != 0) = false := by
        cases hb : (m.read32 (exprAddr e + 24) != 0) with
        | false => rfl
        | true => exact absurd hb h1
      obtain ⟨_, _, h⟩ := step_ifElse_false_empty h1F h
      obtain ⟨_, _, h⟩ := step_localGet h; rw [hl0] at h
      obtain ⟨_, _, _, _, _, _, _, _, _, hp2, _, hc2, ht2, h⟩ :=
        step_call (by rfl : verticalEnv 212 = some _) decode_chk_expr_flags h
      simp only [popArgs] at hp2; cases hp2; simp only [List.nil_append] at hc2
      obtain ⟨_, hs2, hg2, hm2⟩ := eval_r2_expr_field (off := 28) rfl hc2
      rw [hs2, hl0] at ht2; simp only [takeResults] at ht2; cases ht2
      rw [hg2, hm2] at h; simp only [List.cons_append, List.nil_append] at h
      obtain ⟨_, _, h⟩ := step_i32Const h
      obtain ⟨_, _, h⟩ := step_i32And h
      by_cases h2 : ((m.read32 (exprAddr e + 28) &&& 1) != 0) = true
      · obtain ⟨_, _, _, _, _, _, hth, hrest⟩ := step_ifElse_true h2 h
        obtain ⟨_, _, hth⟩ := step_i32Const hth
        obtain ⟨_, _, hth⟩ := step_localGet hth
        obtain ⟨_, _, hth⟩ := step_i32Const hth
        obtain ⟨_, _, _, _, _, _, _, _, _, hpE, _, hcE, htE, hth⟩ :=
          step_call (by rfl : verticalEnv 4 = some _) decode_set_error hth
        obtain ⟨_, _, hth⟩ := step_i32Const hth
        obtain ⟨rfl, rfl⟩ := step_ret hth
        rcases hrest with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _⟩ | ⟨_, rfl, rfl⟩
        · cases h0
        · cases h0
        · cases h0
        · have h0c : (0 : UInt32) = cl := by simpa [takeResults] using htake
          exact absurd h0c.symm hne0
      · have h2F : ((m.read32 (exprAddr e + 28) &&& 1) != 0) = false := by
          cases hb : ((m.read32 (exprAddr e + 28) &&& 1) != 0) with
          | false => rfl
          | true => exact absurd hb h2
        obtain ⟨_, _, h⟩ := step_ifElse_false_empty h2F h
        obtain ⟨_, _, h⟩ := step_i32Const h
        obtain ⟨_, rfl⟩ := step_nil h
        rfl
  exact eval_chk_is_closed_sound A he h hstk1

/--
  Helper: extract the exact `store32` slot written by `$env_insert` (func 233)
  via `eval_env_insert_loop`, enabling inductive preservation of `hdidLtCnt`,
  `hAuxDisjDecl`, `hAuxDisjExpr`, and `mem[60] = 0` across multi-declaration runs.
-/
private theorem eval_env_insert_store_slot
    {envM : ModuleEnv} (h4 : envM 4 = verticalEnv 4)
    (h222 : envM 213 = verticalEnv 213) (h223 : envM 214 = verticalEnv 214)
    {f : Nat} {m1 : ByteMem} {g1 : Nat → UInt32} {did dname res : UInt32}
    {c : Control} {st' : ByteState}
    (hmaskLe : (g1 40).toNat ≤ 0x1FFFFF)
    (hdName : m1.read32 (declAddr did + 4) = dname)
    (hg1CntGt1 : ¬(g1 5 ≤ 1))
    (hnoGrow : ¬(g1 40 < 0xFFFFF ∧ g1 5 > g1 40 >>> 1))
    (hc : c = .normal ∨ c = .ret) (hresNe0 : res ≠ 0)
    (hev : byteEvalInstrs envM f envInsertInstrs ⟨initLocals [did], g1, m1, []⟩ = .ok c st')
    (hstk : takeResults 1 st'.stack = some [res]) :
    ∃ slotStar : UInt32, slotStar.toNat ≤ (g1 40).toNat ∧
      m1.store32 (envHtAddr slotStar) did = some st'.mem := by
  unfold envInsertInstrs at hev
  have hl0 : initLocals [did] 0 = did := rfl
  obtain ⟨_, _, hev⟩ := step_globalGet hev
  obtain ⟨_, _, hev⟩ := step_i32Const hev
  obtain ⟨_, _, hev⟩ := step_i32LeU hev
  have hf1 : (boolToU32 (decide (g1 5 ≤ 1)) != 0) = false := by simp [hg1CntGt1, boolToU32]
  obtain ⟨_, _, hev⟩ := step_ifElse_false_empty hf1 hev
  obtain ⟨_, _, hev⟩ := step_globalGet hev
  obtain ⟨_, _, hev⟩ := step_i32Const hev
  obtain ⟨_, _, hev⟩ := step_i32LtU hev
  obtain ⟨_, _, hev⟩ := step_globalGet hev
  obtain ⟨_, _, hev⟩ := step_globalGet hev
  obtain ⟨_, _, hev⟩ := step_i32Const hev
  obtain ⟨_, _, hev⟩ := step_i32ShrU hev
  obtain ⟨_, _, hev⟩ := step_i32GtU hev
  obtain ⟨_, _, hev⟩ := step_i32And hev
  have hf2 : ((boolToU32 (decide (g1 40 < 1048575)) &&&
      boolToU32 (decide (g1 40 >>> (1 &&& 31) < g1 5))) != 0) = false := by
    rw [boolToU32_and, boolToU32_ne_zero]
    have h1 : (1 : UInt32) &&& 31 = 1 := by decide
    have h2 : (1048575 : UInt32) = 0xFFFFF := by decide
    rw [h1, h2]
    cases hb1 : decide (g1 40 < 0xFFFFF)
    · rfl
    · cases hb2 : decide (g1 40 >>> 1 < g1 5)
      · rfl
      · exfalso; exact hnoGrow ⟨of_decide_eq_true hb1, of_decide_eq_true hb2⟩
  obtain ⟨_, _, hev⟩ := step_ifElse_false_empty hf2 hev
  obtain ⟨_, _, hev⟩ := step_globalGet hev
  obtain ⟨_, _, hev⟩ := step_localSet hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  simp only [setAt, beq_iff_eq, show (0 : Nat) ≠ 2 by decide, ↓reduceIte] at hev; rw [hl0] at hev
  have henv222 : envM 213 = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_decl_addr } := by
    rw [h222]; rfl
  obtain ⟨_, _, _, _, _, _, _, _, _, hp222, _, hc222, ht222, hev⟩ :=
    step_call henv222 decode_chk_decl_addr hev
  simp only [popArgs] at hp222; cases hp222
  simp only [List.nil_append] at hc222
  obtain ⟨_, hs222, hg222, hm222⟩ := eval_chk_decl_addr_any hc222
  rw [hs222] at ht222; simp only [takeResults] at ht222; cases ht222
  rw [hg222, hm222] at hev; dsimp only at hev
  obtain ⟨_, _, hev⟩ := step_i32Const hev
  obtain ⟨_, _, hev⟩ := step_i32Add hev
  obtain ⟨_, eaN, _, heaN, hev⟩ := step_i32Load hev
  have heaNEq : eaN = declAddr did + 4 := by rw [effectiveAddr_zero] at heaN; exact Option.some.inj heaN.symm
  rw [heaNEq, hdName] at hev
  obtain ⟨_, _, hev⟩ := step_localSet hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  simp only [setAt, beq_self_eq_true, ↓reduceIte] at hev
  have henv223 : envM 214 = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_name_hash } := by
    rw [h223]; rfl
  obtain ⟨_, _, _, _, _, _, _, _, _, hp223, _, hc223, ht223, hev⟩ :=
    step_call henv223 decode_chk_name_hash hev
  simp only [popArgs] at hp223; cases hp223
  simp only [List.nil_append] at hc223
  obtain ⟨_, hs223, hg223, hm223⟩ := eval_chk_name_hash_any hc223
  rw [hs223] at ht223; simp only [takeResults] at ht223; cases ht223
  rw [hg223, hm223] at hev; dsimp only at hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  simp only [setAt, beq_iff_eq, show (2 : Nat) ≠ 1 by decide, beq_self_eq_true, ↓reduceIte] at hev
  obtain ⟨_, _, hev⟩ := step_i32And hev
  obtain ⟨_, _, hev⟩ := step_localSet hev
  obtain ⟨_, _, hev⟩ := step_i32Const hev
  obtain ⟨_, _, hev⟩ := step_localSet hev
  obtain ⟨_, _, cb, stB, _, _, hblk, hrestB⟩ := step_block hev
  obtain ⟨fl, _, cl, stL, _, _, hloop, hrestL⟩ := step_loop_head hblk
  have henv4 : envM 4 = some { numParams := 3, numResults := 0, rawBytes := rawBody_set_error } := by
    rw [h4]; rfl
  have hretL : cl = .ret ∧ takeResults 1 stL.stack = some [res] ∧ stL = st' := by
    rcases hrestL with ⟨rfl, hnil⟩ | ⟨hne, rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := step_nil hnil
      rcases hrestB with ⟨_, htail⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨h1, _⟩
      · exfalso
        obtain ⟨_, _, htail⟩ := step_i32Const htail
        obtain ⟨_, _, htail⟩ := step_localGet htail
        obtain ⟨_, _, htail⟩ := step_localGet htail
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, htail⟩ := step_call henv4 decode_set_error htail
        obtain ⟨_, _, htail⟩ := step_i32Const htail
        obtain ⟨rfl, rfl⟩ := step_nil htail
        have h0r : (0 : UInt32) = res := by simpa [takeResults] using hstk
        exact absurd h0r.symm hresNe0
      · cases h1
      · cases h1
      · cases h1
    · rcases hrestB with ⟨h1, _⟩ | ⟨rfl, htail⟩ | ⟨_, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact absurd h1 hne
      · exfalso
        obtain ⟨_, _, htail⟩ := step_i32Const htail
        obtain ⟨_, _, htail⟩ := step_localGet htail
        obtain ⟨_, _, htail⟩ := step_localGet htail
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, htail⟩ := step_call henv4 decode_set_error htail
        obtain ⟨_, _, htail⟩ := step_i32Const htail
        obtain ⟨rfl, rfl⟩ := step_nil htail
        have h0r : (0 : UInt32) = res := by simpa [takeResults] using hstk
        exact absurd h0r.symm hresNe0
      · cases hc <;> cases ‹_›
      · exact ⟨rfl, hstk, rfl⟩
  obtain ⟨hcl, hstkL, hstEq⟩ := hretL
  have hstartLe : (chkNameHash m1 dname &&& g1 40).toNat ≤ (g1 40).toNat := by
    rw [UInt32.toNat_and]; exact Nat.and_le_right
  obtain ⟨j, _, _, _, _, hstM2, _⟩ := eval_env_insert_loop h4 h222 hstartLe hmaskLe
    (did := did) (dname := dname) (mask := g1 40) (startSlot := chkNameHash m1 dname &&& g1 40) (k := 0)
    rfl rfl rfl rfl rfl (Nat.zero_le _) hloop ⟨hcl, hstkL, hresNe0⟩
  rw [hstEq] at hstM2
  exact ⟨probeSlot (chkNameHash m1 dname &&& g1 40) (g1 40) j,
    probeSlot_le _ _ hstartLe j, hstM2⟩

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8192 in
/--
  Core evaluator theorem for `$chk_add_decl` (func 257) on **Fragment F3** declarations
  (containing arbitrary lambdas, dependent Pis, applications, let-expressions, beta/zeta/delta
  definitional equality, proof irrelevance, and function eta!).
  Returns `Spec.ValidDecl env d`, `Spec.ValidEnv env → Spec.ValidEnv (d :: env)`,
  preserved `ArenaValid st'.mem st'.globals (d :: env) []`, AND the exact memory/slot
  preservation facts needed for inductive multi-declaration composition (`kernel_init_to_valid_env_f3`).
-/
theorem eval_chk_add_decl_f3_sound
    {envM : ModuleEnv} (hext : ExtendsVerticalEnv envM) (hc : F3Contracts envM)
    {f : Nat} {m : ByteMem} {g : Nat → UInt32} {env : VEnv}
    (A : ArenaValid m g env [])
    {kind name lpsOff lpsLen typeE valE hints reqProp : UInt32}
    {c : Control} {st' : ByteState}
    (hkind : kind = 1 ∨ kind = 2 ∨ (kind = 3 ∧ reqProp = 1))
    (hnameLt : name.toNat < 2097151)
    (hgInit : 1 < (g 5).toNat ∨ g 40 = 65535)
    (hclean60 : m.read32 60 = 0)
    (htV : A.exprValid typeE) (htF3 : FragmentF3 A typeE)
    (htTyWhnf : ∀ ty, Spec.HasType env [] (A.denoteExpr typeE) (A.denoteExpr ty) →
      A.exprValid ty → Proofs.DeclAlloc.WhnfFastPath (A.denoteExpr ty))
    (htNoLp : exprHasLpBit m typeE = false)
    (hvInfo : kind ≠ 1 →
      A.exprValid valE ∧ FragmentF3 A valE ∧ exprHasLpBit m valE = false ∧
      ((A.denoteExpr valE).tag ≠ 5 ∨ (A.denoteExpr typeE).tag ≠ 6))
    (hlpBuf : lpsLen.toNat = 0 ∨ (0x2C ≤ lpsOff.toNat ∧ lpsOff.toNat + lpsLen.toNat * 4 ≤ 0x32800000))
    (hAuxDisjExpr : ∀ e : UInt32, A.exprValid e → ∀ n ls, A.denoteExpr e = .const n ls →
      (m.read32 (exprAddr e + 12)).toNat = 0 ∨
      (m.read32 (exprAddr e + 8)).toNat + (m.read32 (exprAddr e + 12)).toNat * 4 ≤ 0x32800000)
    (hAuxDisjDecl : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat →
      let did' := m.read32 (envHtAddr slot)
      did' ≠ 0 →
        (m.read32 (declAddr did' + 12)).toNat = 0 ∨
        (m.read32 (declAddr did' + 8)).toNat + (m.read32 (declAddr did' + 12)).toNat * 4 ≤ 0x32800000)
    (hdidFreshSlot : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat → m.read32 (envHtAddr slot) ≠ g 5)
    (hgCntGt1 : ¬(g 5 + 1 ≤ 1))
    (hgCntBound : (g 5 + 1).toNat ≤ declMaxEntries)
    (hnoGrow : ¬(g 40 < 0xFFFFF ∧ g 40 >>> 1 < g 5 + 1))
    (hev : byteEvalInstrs envM f chkAddDeclInstrs
      ⟨initLocals [kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp], g, m, []⟩ = .ok c st')
    (hstk : takeResults 1 st'.stack = some [1]) :
    let lps := readU32ListFrom m lpsOff 0 lpsLen.toNat
    let d := mkDeclOfKind kind name lps (A.denoteExpr typeE) (A.denoteExpr valE) hints
    Spec.ValidDecl env d ∧
    (Spec.ValidEnv env → Spec.ValidEnv (d :: env)) ∧
    st'.globals = setAt g 5 (g 5 + 1) ∧
    memAgreeOn m st'.mem 0x2C 0x32800000 ∧
    (∀ slot : UInt32, slot.toNat ≤ (g 40).toNat →
      st'.mem.read32 (envHtAddr slot) = m.read32 (envHtAddr slot) ∨
      st'.mem.read32 (envHtAddr slot) = g 5) ∧
    (∀ d' : UInt32, d'.toNat < declMaxEntries → d' ≠ g 5 → ∀ off : UInt32, off.toNat ≤ 28 →
      st'.mem.read32 (declAddr d' + off) = m.read32 (declAddr d' + off)) ∧
    st'.mem.read32 (declAddr (g 5) + 8) = lpsOff ∧
    st'.mem.read32 (declAddr (g 5) + 12) = lpsLen ∧
    ∃ A' : ArenaValid st'.mem st'.globals (d :: env) [],
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel ∧
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr := by
  intro lps d
  unfold chkAddDeclInstrs at hev
  have hl0 : initLocals [kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp] 0 = kind := rfl
  have hl1 : initLocals [kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp] 1 = name := rfl
  have hl2 : initLocals [kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp] 2 = lpsOff := rfl
  have hl3 : initLocals [kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp] 3 = lpsLen := rfl
  have hl4 : initLocals [kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp] 4 = typeE := rfl
  have hl5 : initLocals [kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp] 5 = valE := rfl
  have hl6 : initLocals [kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp] 6 = hints := rfl
  have hl7 : initLocals [kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp] 7 = reqProp := rfl
  have henv4 : envM 4 = some { numParams := 3, numResults := 0, rawBytes := rawBody_set_error } := by
    rw [hext 4 (by decide) (by decide)]; rfl
  have henv222 : envM 213 = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_decl_addr } := by
    rw [hext 213 (by decide) (by decide)]; rfl
  have henv226 : envM 217 = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_is_closed } := by
    rw [hext 217 (by decide) (by decide)]; rfl
  have henv227 : envM 218 = some { numParams := 2, numResults := 1, rawBytes := rawBody_chk_lparams_unique } := by
    rw [hext 218 (by decide) (by decide)]; rfl
  have henv229 : envM 220 = some { numParams := 3, numResults := 1, rawBytes := rawBody_chk_expr_lparams_ok } := by
    rw [hext 220 (by decide) (by decide)]; rfl
  have henv232 : envM 223 = some { numParams := 1, numResults := 1, rawBytes := rawBody_env_find } := by
    rw [hext 223 (by decide) (by decide)]; rfl
  have henv233 : envM 224 = some { numParams := 1, numResults := 1, rawBytes := rawBody_env_insert } := by
    rw [hext 224 (by decide) (by decide)]; rfl
  have henv235 : envM 226 = some { numParams := 1, numResults := 1, rawBytes := rawBody_ensure_sort } := by
    rw [hext 226 (by decide) (by decide)]; rfl
  have henv253 : envM 244 = some { numParams := 1, numResults := 1, rawBytes := rawBody_infer_type } := by
    rw [hext 244 (by decide) (by decide)]; rfl
  have henv256 : envM 247 = some { numParams := 3, numResults := 1, rawBytes := rawBody_chk_verify_decl_pair } := by
    rw [hext 247 (by decide) (by decide)]; rfl
  -- Step 1: `$env_find(name)` == 0 -> `VEnv.find? env name = none`
  obtain ⟨_, _, hev⟩ := step_localGet hev; rw [hl1] at hev
  obtain ⟨fcF, _, _, _, resF, _, ccF, _, _, hpF, hccF, hcF, htF, hev⟩ :=
    step_call henv232 decode_env_find hev
  simp only [popArgs] at hpF; cases hpF
  simp only [List.nil_append] at hcF
  obtain ⟨found, rfl⟩ := takeResults_one_eq_some htF
  obtain ⟨hgF, hmF⟩ := eval_env_find_readOnly hext hgInit hcF
  rw [hgF, hmF] at hev; dsimp only at hev
  have hfound0 : found = 0 := by
    refine Decidable.byContradiction fun hne => ?_
    have hcondT : (found != 0) = true := bne_iff_ne.mpr hne
    obtain ⟨_, _, _, _, _, _, hth, hrest⟩ := step_ifElse_true hcondT hev
    obtain ⟨_, _, hth⟩ := step_i32Const hth
    obtain ⟨_, _, hth⟩ := step_localGet hth
    obtain ⟨_, _, hth⟩ := step_i32Const hth
    obtain ⟨_, _, _, _, _, _, _, _, _, hpE, _, _, htE, hth⟩ := step_call henv4 decode_set_error hth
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
    · have h01 : (0 : UInt32) = 1 := (by simpa [takeResults] using hstk); cases h01
  subst hfound0
  have hfreshName : VEnv.find? env name = none := by
    rw [byteEvalInstrs_f1Helper_to_vertical hext (by rfl)] at hcF
    obtain ⟨vf, hstkF⟩ := eval_env_find_stack_singleton A hcF
    rw [hstkF] at htF
    have hv0 : vf = 0 := by simpa [takeResults] using htF
    subst hv0
    have hExecF : byteExecRaw verticalEnv fcF rawBody_env_find [name] g m = some ([0], g, m) := by
      unfold byteExecRaw; rw [decode_env_find]; dsimp only
      rw [hcF]; rcases hccF with rfl | rfl <;> simp [hstkF, hgF, hmF]
    exact env_find_zero_fresh A hnameLt hExecF
  obtain ⟨_, _, hev⟩ := step_ifElse_false_empty (by decide) hev
  -- Step 2: `$chk_is_closed(typeE)` == 1 -> `(A.denoteExpr typeE).isClosed`
  obtain ⟨_, _, hev⟩ := step_localGet hev; rw [hl4] at hev
  obtain ⟨fcClT, _, _, _, resClT, _, ccClT, _, _, hpClT, hccClT, hcClT, htClT, hev⟩ :=
    step_call henv226 decode_chk_is_closed hev
  simp only [popArgs] at hpClT; cases hpClT
  simp only [List.nil_append] at hcClT
  obtain ⟨clT, rfl⟩ := takeResults_one_eq_some htClT
  obtain ⟨_, _, hev⟩ := step_i32Eqz hev
  have hclTNe0 : clT ≠ 0 := by
    intro h0; subst h0
    obtain ⟨_, _, _, _, _, _, hth, hrest⟩ := step_ifElse_true (by decide) hev
    obtain ⟨_, _, hth⟩ := step_i32Const hth
    obtain ⟨rfl, rfl⟩ := step_ret hth
    rcases hrest with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
    · cases h1
    · cases h1
    · cases h1
    · have h01 : (0 : UInt32) = 1 := (by simpa [takeResults] using hstk); cases h01
  have htypeClosed : (A.denoteExpr typeE).isClosed ∧ resClT.globals = g ∧ resClT.mem = m := by
    rw [byteEvalInstrs_f1Helper_to_vertical hext (by rfl)] at hcClT
    exact eval_chk_is_closed_ne0 A htV hclTNe0 hcClT htClT
  rw [htypeClosed.2.1, htypeClosed.2.2] at hev; dsimp only at hev
  have hclTF : (boolToU32 (clT == 0) != 0) = false := by rw [beq_false_of_ne hclTNe0]; decide
  obtain ⟨_, _, hev⟩ := step_ifElse_false_empty hclTF hev
  -- Step 3: if `kind ≠ 1`, `$chk_is_closed(valE)` == 1 -> `(A.denoteExpr valE).isClosed`
  obtain ⟨_, _, hev⟩ := step_localGet hev; rw [hl0] at hev
  obtain ⟨_, _, hev⟩ := step_i32Const hev
  obtain ⟨_, _, hev⟩ := step_i32Ne hev
  have hstep3 : (kind ≠ 1 → (A.denoteExpr valE).isClosed) ∧
      ∃ f3, byteEvalInstrs envM f3
        [.localGet 2, .localGet 3, .call 218, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
         .localGet 4, .localGet 2, .localGet 3, .call 220, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
         .localGet 0, .i32Const 1, .i32Eq,
         .ifElse .empty
           [.localGet 4, .call 244, .localSet 8,
            .localGet 8, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
            .localGet 8, .call 226, .i32Const 0, .i32LtS, .ifElse .empty [.i32Const 0, .ret] []]
           [.localGet 5, .localGet 2, .localGet 3, .call 220, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
            .localGet 5, .localGet 4, .localGet 7, .call 247, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] []],
         .call 216, .localSet 9,
         .localGet 9, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
         .localGet 9, .call 213, .localSet 10,
         .localGet 10, .localGet 0, .i32Store 2 0,
         .localGet 10, .localGet 1, .i32Store 2 4,
         .localGet 10, .localGet 2, .i32Store 2 8,
         .localGet 10, .localGet 3, .i32Store 2 12,
         .localGet 10, .localGet 4, .i32Store 2 16,
         .localGet 10, .localGet 5, .i32Store 2 20,
         .localGet 10, .localGet 6, .i32Store 2 24,
         .localGet 9, .call 224, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
         .i32Const 60, .i32Load 2 0,
         .ifElse .empty [.i32Const 60, .i32Const 0, .i32Store 2 0, .call 11] [],
         .i32Const 1]
        { locals := initLocals [kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp],
          globals := g, mem := m, stack := [] } = .ok c st' := by
    by_cases hk1 : kind = 1
    · subst hk1
      obtain ⟨f3, _, hev⟩ := step_ifElse_false_empty (by decide) hev
      exact ⟨fun hne => absurd rfl hne, f3, hev⟩
    · have hneT : (boolToU32 (kind != 1) != 0) = true := by rw [bne_iff_ne.mpr hk1]; decide
      obtain ⟨_, _, _, _, _, _, hth, hrest⟩ := step_ifElse_true hneT hev
      obtain ⟨_, _, hth⟩ := step_localGet hth; rw [hl5] at hth
      obtain ⟨fcClV, _, _, _, resClV, _, ccClV, _, _, hpClV, hccClV, hcClV, htClV, hth⟩ :=
        step_call henv226 decode_chk_is_closed hth
      simp only [popArgs] at hpClV; cases hpClV
      simp only [List.nil_append] at hcClV
      obtain ⟨clV, rfl⟩ := takeResults_one_eq_some htClV
      obtain ⟨_, _, hth⟩ := step_i32Eqz hth
      have hclVNe0 : clV ≠ 0 := by
        intro h0; subst h0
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
          · have h01 : (0 : UInt32) = 1 := (by simpa [takeResults] using hstk); cases h01
      have hvalClosed : (A.denoteExpr valE).isClosed ∧ resClV.globals = g ∧ resClV.mem = m := by
        rw [byteEvalInstrs_f1Helper_to_vertical hext (by rfl)] at hcClV
        exact eval_chk_is_closed_ne0 A (hvInfo hk1).1 hclVNe0 hcClV htClV
      rw [hvalClosed.2.1, hvalClosed.2.2] at hth; dsimp only at hth
      have hclVF : (boolToU32 (clV == 0) != 0) = false := by rw [beq_false_of_ne hclVNe0]; decide
      obtain ⟨_, _, hth⟩ := step_ifElse_false_empty hclVF hth
      obtain ⟨hcb, rfl⟩ := step_nil hth
      rcases hrest with ⟨_, hev⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨h1, _⟩
      · exact ⟨fun _ => hvalClosed.1, _, hev⟩
      · cases hcb.symm.trans h1
      · cases hcb.symm.trans h1
      · cases hcb.symm.trans h1
  obtain ⟨hvalClosedFn, f3, hev⟩ := hstep3
  -- Step 4: `$chk_lparams_unique(lpsOff, lpsLen)` == 1 -> `lps.Nodup`
  obtain ⟨_, _, hev⟩ := step_localGet hev; rw [hl2] at hev
  obtain ⟨_, _, hev⟩ := step_localGet hev; rw [hl3] at hev
  obtain ⟨fcU, _, argsU, _, resU, _, ccU, _, _, hpU, hccU, hcU, htU, hev⟩ :=
    step_call henv227 decode_chk_lparams_unique hev
  simp only [popArgs] at hpU
  obtain ⟨hargsU, hcsU⟩ := Prod.mk.inj (Option.some.inj hpU)
  rw [← hargsU] at hcU; rw [← hcsU] at hev
  simp only [List.nil_append, List.cons_append] at hcU
  obtain ⟨uRes, rfl⟩ := takeResults_one_eq_some htU
  obtain ⟨_, _, hev⟩ := step_i32Eqz hev
  have huNe0 : uRes ≠ 0 := by
    intro h0; subst h0
    obtain ⟨_, _, _, _, _, _, hth, hrest⟩ := step_ifElse_true (by decide) hev
    obtain ⟨_, _, hth⟩ := step_i32Const hth
    obtain ⟨rfl, rfl⟩ := step_ret hth
    rcases hrest with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
    · cases h1
    · cases h1
    · cases h1
    · have h01 : (0 : UInt32) = 1 := (by simpa [takeResults] using hstk); cases h01
  have hu1 : uRes = 1 ∧ resU.stack = [1] := by
    rw [byteEvalInstrs_f1Helper_to_vertical hext (by rfl)] at hcU
    unfold chkLparamsUniqueInstrs at hcU
    obtain ⟨_, _, hcU⟩ := step_i32Const hcU
    obtain ⟨_, _, hcU⟩ := step_localSet hcU
    obtain ⟨_, _, _, _, _, _, hbb, hcb⟩ := step_block hcU
    obtain ⟨_, _, _, _, _, _, hlp, hcl⟩ := step_loop_head hbb
    rcases eval_chk_lparams_unique_outer lpsOff lpsLen _ 0 _ _ _ rfl rfl rfl (Nat.zero_le _) hlp with
      ⟨rfl, hst0⟩ | ⟨hcl0, _, _, hstkl, _⟩
    · rcases hcl with ⟨h0, _⟩ | ⟨_, rfl, rfl⟩
      · cases h0
      · rcases hcb with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _⟩ | ⟨_, rfl, rfl⟩
        · cases h0
        · cases h0
        · cases h0
        · rw [hst0] at htU; simp only [takeResults] at htU
          have h0 := (List.cons.inj (Option.some.inj htU)).1
          exact absurd h0.symm huNe0
    · rcases hcl with ⟨h0, _⟩ | ⟨_, rfl, rfl⟩
      · cases hcl0.symm.trans h0
      · rcases hcb with ⟨h0, _⟩ | ⟨_, htail⟩ | ⟨_, h0, _⟩ | ⟨h0, _⟩
        · cases hcl0.symm.trans h0
        · obtain ⟨_, _, htail⟩ := step_i32Const htail
          obtain ⟨_, rfl⟩ := step_nil htail
          simp only [takeResults] at htU
          exact ⟨(List.cons.inj (Option.some.inj htU)).1.symm, by simp [hstkl]⟩
        · cases hcl0.symm.trans h0
        · cases hcl0.symm.trans h0
  obtain ⟨rfl, hstkU⟩ := hu1
  have hlpsNodup : lps.Nodup ∧ resU.globals = g ∧ resU.mem = m := by
    rw [byteEvalInstrs_f1Helper_to_vertical hext (by rfl)] at hcU
    have hExecU : byteExecRaw verticalEnv fcU rawBody_chk_lparams_unique [lpsOff, lpsLen] g m =
        some ([1], resU.globals, resU.mem) := by
      unfold byteExecRaw; rw [decode_chk_lparams_unique]; dsimp only
      rw [hcU]; rcases hccU with rfl | rfl <;> simp [hstkU]
    exact chk_lparams_unique_sound hExecU
  rw [hlpsNodup.2.1, hlpsNodup.2.2] at hev; dsimp only at hev
  obtain ⟨_, _, hev⟩ := step_ifElse_false_empty (by decide) hev
  -- Step 5: `$chk_expr_lparams_ok(typeE, lpsOff, lpsLen)` == 1 -> `(A.denoteExpr typeE).lparamsOk lps`
  obtain ⟨_, _, hev⟩ := step_localGet hev; rw [hl4] at hev
  obtain ⟨_, _, hev⟩ := step_localGet hev; rw [hl2] at hev
  obtain ⟨_, _, hev⟩ := step_localGet hev; rw [hl3] at hev
  obtain ⟨restLpT, hdecLpT⟩ := decode_chk_expr_lparams_ok_prefix
  obtain ⟨fcLpT, _, argsLpT, _, resLpT, _, ccLpT, _, _, hpLpT, hccLpT, hcLpT, htLpT, hev⟩ :=
    step_call henv229 hdecLpT hev
  simp only [popArgs] at hpLpT
  obtain ⟨hargsLpT, hcsLpT⟩ := Prod.mk.inj (Option.some.inj hpLpT)
  rw [← hargsLpT] at hcLpT; rw [← hcsLpT] at hev
  simp only [List.nil_append, List.cons_append] at hcLpT
  obtain ⟨lpTRes, rfl⟩ := takeResults_one_eq_some htLpT
  obtain ⟨_, _, hev⟩ := step_i32Eqz hev
  have hlpT1 : lpTRes = 1 ∧ resLpT.globals = g ∧ resLpT.mem = m := by
    have hok229 : instrsCallsOnly isF1HelperFn
        ([.localGet 0, .i32Eqz, .ifElse .empty [.i32Const 1, .ret] [],
          .localGet 0, .call 49, .i32Eqz, .ifElse .empty [.i32Const 1, .ret] []] ++ restLpT) = true := by
      have hv229 : verticalEnv 220 = some { numParams := 3, numResults := 1, rawBytes := rawBody_chk_expr_lparams_ok } := rfl
      exact f1HelperFn_closed 220 _ _ (by rfl) hv229 hdecLpT
    simp only [List.cons_append, List.nil_append] at hok229
    rw [byteEvalInstrs_f1Helper_to_vertical hext hok229] at hcLpT
    have hl0t : initLocals [typeE, lpsOff, lpsLen] 0 = typeE := rfl
    obtain ⟨_, _, hcLpT⟩ := step_localGet hcLpT; rw [hl0t] at hcLpT
    obtain ⟨_, _, hcLpT⟩ := step_i32Eqz hcLpT
    have htNe0F : (boolToU32 (typeE == 0) != 0) = false := by rw [beq_false_of_ne (A.expr_valid_ne0 typeE htV)]; decide
    obtain ⟨_, _, hcLpT⟩ := step_ifElse_false_empty htNe0F hcLpT
    obtain ⟨_, _, hcLpT⟩ := step_localGet hcLpT; rw [hl0t] at hcLpT
    obtain ⟨_, _, _, _, _, _, _, _, _, hp49, _, hc49, ht49, hcLpT⟩ :=
      step_call (by rfl : verticalEnv 49 = some _) decode_expr_get_has_lp hcLpT
    simp only [popArgs] at hp49; cases hp49
    simp only [List.nil_append] at hc49
    obtain ⟨_, hs49, hg49, hm49⟩ := eval_expr_get_has_lp hc49
    have hbit0 : (((m.read8 ((0x62000000 : UInt32) + (typeE >>> 3))).toUInt32 >>> (typeE &&& 7)) &&& 1) = 0 := by
      unfold exprHasLpBit at htNoLp
      simpa [bne_eq_false_iff_eq] using htNoLp
    rw [hs49, hbit0] at ht49; simp only [takeResults] at ht49; cases ht49
    rw [hg49, hm49] at hcLpT; dsimp only at hcLpT
    obtain ⟨_, _, hcLpT⟩ := step_i32Eqz hcLpT
    obtain ⟨_, _, _, _, _, _, hthL, hrestL⟩ := step_ifElse_true (by decide) hcLpT
    obtain ⟨_, _, hthL⟩ := step_i32Const hthL
    obtain ⟨rfl, rfl⟩ := step_ret hthL
    rcases hrestL with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
    · cases h1
    · cases h1
    · cases h1
    · simp only [takeResults] at htLpT
      exact ⟨(List.cons.inj (Option.some.inj htLpT)).1.symm, rfl, rfl⟩
  obtain ⟨rfl, hglpT, hmlpT⟩ := hlpT1
  have htypeLpOk : (A.denoteExpr typeE).lparamsOk lps :=
    VExpr.lparamsOk_of_no_lp lps (A.denoteExpr typeE) (by rw [← A.expr_lp_sound typeE htV]; exact htNoLp)
  rw [hglpT, hmlpT] at hev; dsimp only at hev
  obtain ⟨_, _, hev⟩ := step_ifElse_false_empty (by decide) hev
  -- Step 6: Branch on `kind == 1` (Axiom) vs `kind ≠ 1` (Def / Thm) — FULL F3 TYPING!
  obtain ⟨_, _, hev⟩ := step_localGet hev; rw [hl0] at hev
  obtain ⟨_, _, hev⟩ := step_i32Const hev
  obtain ⟨_, _, hev⟩ := step_i32Eq hev
  have hstep6 : ∃ (f6 : Nat) (loc6 : Nat → UInt32) (m6 : ByteMem) (A6 : ArenaValid m6 g env []),
      (∀ i < 8, loc6 i = initLocals [kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp] i) ∧
      A6.exprValid = A.exprValid ∧ A6.denoteExpr = A.denoteExpr ∧
      A6.lvlValid = A.lvlValid ∧ A6.denoteLevel = A.denoteLevel ∧
      memAgreeOn m m6 0x2C 0x35000000 ∧
      Spec.ValidDecl env d ∧
      byteEvalInstrs envM f6
        [.call 216, .localSet 9,
         .localGet 9, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
         .localGet 9, .call 213, .localSet 10,
         .localGet 10, .localGet 0, .i32Store 2 0,
         .localGet 10, .localGet 1, .i32Store 2 4,
         .localGet 10, .localGet 2, .i32Store 2 8,
         .localGet 10, .localGet 3, .i32Store 2 12,
         .localGet 10, .localGet 4, .i32Store 2 16,
         .localGet 10, .localGet 5, .i32Store 2 20,
         .localGet 10, .localGet 6, .i32Store 2 24,
         .localGet 9, .call 224, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
         .i32Const 60, .i32Load 2 0,
         .ifElse .empty [.i32Const 60, .i32Const 0, .i32Store 2 0, .call 11] [],
         .i32Const 1]
        { locals := loc6, globals := g, mem := m6, stack := [] } = .ok c st' := by
    by_cases hk1 : kind = 1
    · -- Axiom branch (`kind == 1`): `$infer_type(typeE)` (F3) + `$ensure_sort(ty0)`
      have hcondT : (boolToU32 (kind == 1) != 0) = true := by rw [hk1]; decide
      obtain ⟨_, _, _, _, _, _, hth, hrest⟩ := step_ifElse_true hcondT hev
      obtain ⟨_, _, hth⟩ := step_localGet hth; rw [hl4] at hth
      obtain ⟨litNatB, litStrB, projB, hdecInf⟩ := decode_infer_type_f3
      obtain ⟨_, _, _, _, resI, _, _, _, _, hpI, _, hcI, htI, hth⟩ := step_call henv253 hdecInf hth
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
          · have h01 : (0 : UInt32) = 1 := (by simpa [takeResults] using hstk); cases h01
      · obtain ⟨hgI, hmagI, _, ⟨AI, hAIeV, hAIeD, hAIlV, hAIlD⟩, htyV, hTyp⟩ :=
          eval_infer_type_f3 hext hc hdecInf A htV htF3 hcI htI hty0
        have hty0F : (boolToU32 (ty0 == 0) != 0) = false := by rw [beq_false_of_ne hty0]; decide
        obtain ⟨_, _, hth⟩ := step_ifElse_false_empty hty0F hth
        obtain ⟨_, _, hth⟩ := step_localGet hth
        simp only [setAt, beq_self_eq_true, ↓reduceIte] at hth
        obtain ⟨_, _, _, _, resS, _, _, _, _, hpS, _, hcS, htS, hth⟩ :=
          step_call henv235 decode_ensure_sort hth
        simp only [popArgs] at hpS; cases hpS
        simp only [List.nil_append] at hcS
        obtain ⟨lvl, rfl⟩ := takeResults_one_eq_some htS
        obtain ⟨_, _, hth⟩ := step_i32Const hth
        obtain ⟨_, _, hth⟩ := step_i32LtS hth
        by_cases hneg : toInt32 lvl < 0
        · have hltT : (boolToU32 (decide (toInt32 lvl < toInt32 0)) != 0) = true := by
            have : toInt32 0 = 0 := rfl
            rw [this]; simp [hneg, boolToU32]
          obtain ⟨_, _, _, _, _, _, hthZ, hrestZ⟩ := step_ifElse_true hltT hth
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
            · have h01 : (0 : UInt32) = 1 := (by simpa [takeResults] using hstk); cases h01
        · have hltF : (boolToU32 (decide (toInt32 lvl < toInt32 0)) != 0) = false := by
            have : toInt32 0 = 0 := rfl
            rw [this]; simp [hneg, boolToU32]
          obtain ⟨_, _, hth⟩ := step_ifElse_false_empty hltF hth
          obtain ⟨hcb, rfl⟩ := step_nil hth
          have htyV' : AI.exprValid ty0 := by rw [hAIeV]; exact htyV
          rw [hgI] at hcS
          obtain ⟨hgS, hmagS, _, ⟨AS, hASeV, hASeD, hASlV, hASlD⟩, hlvlV, hDefEq⟩ :=
            ensure_sort_f2_sound hext hc.whnfEval AI htyV'
              (by rw [hAIeD]; exact htTyWhnf ty0 hTyp htyV) hcS htS hneg
          rw [hAIeD, hAIlD] at hDefEq
          have hTySort : Spec.HasType env [] (A.denoteExpr typeE) (.sort (A.denoteLevel lvl)) :=
            Spec.HasType.conv hTyp hDefEq (Spec.HasType.sort (A.denoteLevel lvl))
          have hValid : Spec.ValidDecl env d := by
            dsimp only [d, mkDeclOfKind]
            rw [hk1]; simp only [beq_self_eq_true, ↓reduceIte, Spec.ValidDecl]
            exact ⟨hfreshName, hlpsNodup.1, htypeClosed.1, htypeLpOk, A.denoteLevel lvl, hTySort⟩
          rcases hrest with ⟨_, hev6⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨h1, _⟩
          · have hAS' : ∃ A6 : ArenaValid resS.mem g env [],
                A6.exprValid = A.exprValid ∧ A6.denoteExpr = A.denoteExpr ∧
                A6.lvlValid = A.lvlValid ∧ A6.denoteLevel = A.denoteLevel := by
              cases hgS
              exact ⟨AS, hASeV.trans hAIeV, hASeD.trans hAIeD, hASlV.trans hAIlV, hASlD.trans hAIlD⟩
            obtain ⟨A6, hA6eV, hA6eD, hA6lV, hA6lD⟩ := hAS'
            rw [hgS] at hev6
            refine ⟨_, _, resS.mem, A6, ?_, hA6eV, hA6eD, hA6lV, hA6lD, memAgreeOn_trans hmagI hmagS, hValid, hev6⟩
            intro i hi; simp [setAt, beq_false_of_ne (by omega : i ≠ 8)]
          · cases hcb.symm.trans h1
          · cases hcb.symm.trans h1
          · cases hcb.symm.trans h1
    · -- Def / Thm branch (`kind ≠ 1`): `$chk_expr_lparams_ok(valE, ...)` + `$chk_verify_decl_pair(valE, typeE, reqProp)` (F3!)
      obtain ⟨hvV, hvF3, hvNoLp, hnotPair⟩ := hvInfo hk1
      have hcondF : (boolToU32 (kind == 1) != 0) = false := by rw [beq_false_of_ne hk1]; decide
      obtain ⟨_, _, _, _, _, _, hel, hrest⟩ := step_ifElse hev
      rw [hcondF] at hel; simp only [Bool.false_eq_true, ↓reduceIte] at hel
      obtain ⟨_, _, hel⟩ := step_localGet hel; rw [hl5] at hel
      obtain ⟨_, _, hel⟩ := step_localGet hel; rw [hl2] at hel
      obtain ⟨_, _, hel⟩ := step_localGet hel; rw [hl3] at hel
      obtain ⟨restLpV, hdecLpV⟩ := decode_chk_expr_lparams_ok_prefix
      obtain ⟨_, _, argsLpV, _, resLpV, _, _, _, _, hpLpV, _, hcLpV, htLpV, hel⟩ :=
        step_call henv229 hdecLpV hel
      simp only [popArgs] at hpLpV
      obtain ⟨hargsLpV, hcsLpV⟩ := Prod.mk.inj (Option.some.inj hpLpV)
      rw [← hargsLpV] at hcLpV; rw [← hcsLpV] at hel
      simp only [List.nil_append, List.cons_append] at hcLpV
      obtain ⟨lpVRes, rfl⟩ := takeResults_one_eq_some htLpV
      obtain ⟨_, _, hel⟩ := step_i32Eqz hel
      have hlpV1 : lpVRes = 1 ∧ resLpV.globals = g ∧ resLpV.mem = m := by
        have hok229 : instrsCallsOnly isF1HelperFn
            ([.localGet 0, .i32Eqz, .ifElse .empty [.i32Const 1, .ret] [],
              .localGet 0, .call 49, .i32Eqz, .ifElse .empty [.i32Const 1, .ret] []] ++ restLpV) = true := by
          have hv229 : verticalEnv 220 = some { numParams := 3, numResults := 1, rawBytes := rawBody_chk_expr_lparams_ok } := rfl
          exact f1HelperFn_closed 220 _ _ (by rfl) hv229 hdecLpV
        simp only [List.cons_append, List.nil_append] at hok229
        rw [byteEvalInstrs_f1Helper_to_vertical hext hok229] at hcLpV
        have hl0v : initLocals [valE, lpsOff, lpsLen] 0 = valE := rfl
        obtain ⟨_, _, hcLpV⟩ := step_localGet hcLpV; rw [hl0v] at hcLpV
        obtain ⟨_, _, hcLpV⟩ := step_i32Eqz hcLpV
        have hvNe0F : (boolToU32 (valE == 0) != 0) = false := by rw [beq_false_of_ne (A.expr_valid_ne0 valE hvV)]; decide
        obtain ⟨_, _, hcLpV⟩ := step_ifElse_false_empty hvNe0F hcLpV
        obtain ⟨_, _, hcLpV⟩ := step_localGet hcLpV; rw [hl0v] at hcLpV
        obtain ⟨_, _, _, _, _, _, _, _, _, hp49, _, hc49, ht49, hcLpV⟩ :=
          step_call (by rfl : verticalEnv 49 = some _) decode_expr_get_has_lp hcLpV
        simp only [popArgs] at hp49; cases hp49
        simp only [List.nil_append] at hc49
        obtain ⟨_, hs49, hg49, hm49⟩ := eval_expr_get_has_lp hc49
        have hbit0 : (((m.read8 ((0x62000000 : UInt32) + (valE >>> 3))).toUInt32 >>> (valE &&& 7)) &&& 1) = 0 := by
          unfold exprHasLpBit at hvNoLp
          simpa [bne_eq_false_iff_eq] using hvNoLp
        rw [hs49, hbit0] at ht49; simp only [takeResults] at ht49; cases ht49
        rw [hg49, hm49] at hcLpV; dsimp only at hcLpV
        obtain ⟨_, _, hcLpV⟩ := step_i32Eqz hcLpV
        obtain ⟨_, _, _, _, _, _, hthL, hrestL⟩ := step_ifElse_true (by decide) hcLpV
        obtain ⟨_, _, hthL⟩ := step_i32Const hthL
        obtain ⟨rfl, rfl⟩ := step_ret hthL
        rcases hrestL with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
        · cases h1
        · cases h1
        · cases h1
        · simp only [takeResults] at htLpV
          exact ⟨(List.cons.inj (Option.some.inj htLpV)).1.symm, rfl, rfl⟩
      obtain ⟨rfl, hglpV, hmlpV⟩ := hlpV1
      have hvalLpOk : (A.denoteExpr valE).lparamsOk lps :=
        VExpr.lparamsOk_of_no_lp lps (A.denoteExpr valE) (by rw [← A.expr_lp_sound valE hvV]; exact hvNoLp)
      rw [hglpV, hmlpV] at hel; dsimp only at hel
      obtain ⟨_, _, hel⟩ := step_ifElse_false_empty (by decide) hel
      -- Call `$chk_verify_decl_pair(valE, typeE, reqProp)` (256)
      obtain ⟨_, _, hel⟩ := step_localGet hel; rw [hl5] at hel
      obtain ⟨_, _, hel⟩ := step_localGet hel; rw [hl4] at hel
      obtain ⟨_, _, hel⟩ := step_localGet hel; rw [hl7] at hel
      obtain ⟨restP, hdecP⟩ := decode_chk_verify_decl_pair_prefix
      obtain ⟨_, _, argsP, _, resP, _, _, _, _, hpP, _, hcP, htP, hel⟩ :=
        step_call henv256 hdecP hel
      simp only [popArgs] at hpP
      obtain ⟨hargsP, hcsP⟩ := Prod.mk.inj (Option.some.inj hpP)
      rw [← hargsP] at hcP; rw [← hcsP] at hel
      simp only [List.nil_append, List.cons_append] at hcP
      obtain ⟨pRes, rfl⟩ := takeResults_one_eq_some htP
      obtain ⟨_, _, hel⟩ := step_i32Eqz hel
      by_cases hp0 : pRes = 0
      · subst hp0
        obtain ⟨_, _, _, _, _, _, hthZ, hrestZ⟩ := step_ifElse_true (by decide) hel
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
          · have h01 : (0 : UInt32) = 1 := (by simpa [takeResults] using hstk); cases h01
      · have hpF : (boolToU32 (pRes == 0) != 0) = false := by rw [beq_false_of_ne hp0]; decide
        obtain ⟨_, _, hel⟩ := step_ifElse_false_empty hpF hel
        obtain ⟨hcb, rfl⟩ := step_nil hel
        obtain ⟨hgP, hmagP, _, ⟨AP, hAPeV, hAPeD, hAPlV, hAPlD⟩, ⟨lvl, _, hTySort, hPropSort⟩, hValTyp⟩ :=
          chk_verify_decl_pair_f3_sound hext hc A hdecP htV htF3 htTyWhnf hvV hvF3 hnotPair hcP hp0 htP
        have hValid : Spec.ValidDecl env d := by
          rcases hkind with rfl | rfl | ⟨rfl, rfl⟩
          · exact absurd rfl hk1
          · dsimp only [d, mkDeclOfKind]; simp only [Spec.ValidDecl]
            exact ⟨hfreshName, hlpsNodup.1, htypeClosed.1, hvalClosedFn hk1, htypeLpOk, hvalLpOk,
              ⟨A.denoteLevel lvl, hTySort⟩, hValTyp⟩
          · dsimp only [d, mkDeclOfKind]; simp only [Spec.ValidDecl]
            exact ⟨hfreshName, hlpsNodup.1, htypeClosed.1, hvalClosedFn hk1, htypeLpOk, hvalLpOk,
              by rw [← hPropSort rfl]; exact hTySort, hValTyp⟩
        rcases hrest with ⟨_, hev6⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨h1, _⟩
        · have hAP' : ∃ A6 : ArenaValid resP.mem g env [],
              A6.exprValid = A.exprValid ∧ A6.denoteExpr = A.denoteExpr ∧
              A6.lvlValid = A.lvlValid ∧ A6.denoteLevel = A.denoteLevel := by
            cases hgP; exact ⟨AP, hAPeV, hAPeD, hAPlV, hAPlD⟩
          obtain ⟨A6, hA6eV, hA6eD, hA6lV, hA6lD⟩ := hAP'
          rw [hgP] at hev6
          exact ⟨_, _, resP.mem, A6, fun _ _ => rfl, hA6eV, hA6eD, hA6lV, hA6lD, hmagP, hValid, hev6⟩
        · cases hcb.symm.trans h1
        · cases hcb.symm.trans h1
        · cases hcb.symm.trans h1
  obtain ⟨f6, loc6, m6, A6, hloc6, hA6eV, hA6eD, hA6lV, hA6lD, hmag6, hValid, hev⟩ := hstep6
  -- Step 7: Call `$chk_decl_alloc()` (225) via `DeclAllocContract`
  obtain ⟨spec225, body225, hsp225, hdec225⟩ := call_inv_spec_body hev
  obtain ⟨hnp0, hnr1⟩ := hc.declAlloc.1 spec225 hsp225
  obtain ⟨fc225, _, args225, _, resA, retA, cc225, _, _, hp225, _, hc225, ht225, hev⟩ :=
    step_call hsp225 hdec225 hev
  rw [hnp0] at hp225; simp only [popArgs] at hp225; cases hp225
  rw [hnr1] at ht225
  obtain ⟨did, rfl⟩ := takeResults_one_eq_some ht225
  obtain ⟨_, _, hev⟩ := step_localSet hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  simp only [setAt, beq_self_eq_true, ↓reduceIte] at hev
  obtain ⟨_, _, hev⟩ := step_i32Eqz hev
  by_cases hdid0 : did = 0
  · subst hdid0
    obtain ⟨_, _, _, _, _, _, hthZ, hrestZ⟩ := step_ifElse_true (by decide) hev
    obtain ⟨_, _, hthZ⟩ := step_i32Const hthZ
    obtain ⟨rfl, rfl⟩ := step_ret hthZ
    rcases hrestZ with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
    · cases h1
    · cases h1
    · cases h1
    · have h01 : (0 : UInt32) = 1 := (by simpa [takeResults] using hstk); cases h01
  · have ht225' : takeResults spec225.numResults resA.stack = some [did] := by rw [hnr1]; exact ht225
    obtain ⟨hdidEq, hdidLt, hgA, hmASize, hmAAgree⟩ :=
      hc.declAlloc.2 fc225 m6 g spec225 body225 cc225 resA did hsp225 hdec225 A6.mem_size hgInit hc225 ht225' hdid0
    have hdidF : (boolToU32 (did == 0) != 0) = false := by rw [beq_false_of_ne hdid0]; decide
    obtain ⟨_, _, hev⟩ := step_ifElse_false_empty hdidF hev
    -- Step 8: `addr := $chk_decl_addr(did)` (222) and 7 `i32.store`s at `addr + 0..24`!
    obtain ⟨_, _, hev⟩ := step_localGet hev
    simp only [setAt, beq_self_eq_true, ↓reduceIte] at hev
    obtain ⟨_, _, _, _, _, _, _, _, _, hp222, _, hc222, ht222, hev⟩ :=
      step_call henv222 decode_chk_decl_addr hev
    simp only [popArgs] at hp222; cases hp222
    simp only [List.nil_append] at hc222
    obtain ⟨_, hs222, hg222, hm222⟩ := eval_chk_decl_addr_any hc222
    rw [hs222] at ht222; simp only [takeResults] at ht222; cases ht222
    rw [hg222, hm222] at hev; dsimp only at hev
    obtain ⟨_, _, hev⟩ := step_localSet hev
    have hloc10 : ∀ i < 8, (setAt (setAt loc6 9 did) 10 (declAddr did)) i =
        initLocals [kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp] i := by
      intro i hi; simp [setAt, beq_false_of_ne (by omega : i ≠ 10), beq_false_of_ne (by omega : i ≠ 9), hloc6 i hi]
    have hda := declAddr_toNat did hdidLt
    have h0n : (0 : UInt32).toNat = 0 := rfl
    have h4n : (4 : UInt32).toNat = 4 := rfl
    have h8n : (8 : UInt32).toNat = 8 := rfl
    have h12n : (12 : UInt32).toNat = 12 := rfl
    have h16n : (16 : UInt32).toNat = 16 := rfl
    have h20n : (20 : UInt32).toNat = 20 := rfl
    have h24n : (24 : UInt32).toNat = 24 := rfl
    -- Store 0: `addr + 0 := kind`
    obtain ⟨_, _, hev⟩ := step_localGet hev; simp only [setAt, beq_self_eq_true, ↓reduceIte] at hev
    obtain ⟨_, _, hev⟩ := step_localGet hev; rw [hloc10 0 (by decide), hl0] at hev
    obtain ⟨_, ea0, mS0, _, hea0, hst0, hev⟩ := step_i32Store hev
    have hea0Eq : ea0 = declAddr did + 0 := effectiveAddr_eq_add hea0 (by unfold declMaxEntries at hdidLt; omega)
    rw [hea0Eq] at hst0
    obtain ⟨hsz0, hag0, _, _⟩ := store32_decl_field_facts hdidLt (by decide) hst0
    -- Store 1: `addr + 4 := name`
    obtain ⟨_, _, hev⟩ := step_localGet hev; simp only [setAt, beq_self_eq_true, ↓reduceIte] at hev
    obtain ⟨_, _, hev⟩ := step_localGet hev; rw [hloc10 1 (by decide), hl1] at hev
    obtain ⟨_, ea1, mS1, _, hea1, hst1, hev⟩ := step_i32Store hev
    have hea1Eq : ea1 = declAddr did + 4 := effectiveAddr_eq_add hea1 (by unfold declMaxEntries at hdidLt; omega)
    rw [hea1Eq] at hst1
    obtain ⟨hsz1, hag1, hr1_4, _⟩ := store32_decl_field_facts hdidLt (by decide) hst1
    -- Store 2: `addr + 8 := lpsOff`
    obtain ⟨_, _, hev⟩ := step_localGet hev; simp only [setAt, beq_self_eq_true, ↓reduceIte] at hev
    obtain ⟨_, _, hev⟩ := step_localGet hev; rw [hloc10 2 (by decide), hl2] at hev
    obtain ⟨_, ea2, mS2, _, hea2, hst2, hev⟩ := step_i32Store hev
    have hea2Eq : ea2 = declAddr did + 8 := effectiveAddr_eq_add hea2 (by unfold declMaxEntries at hdidLt; omega)
    rw [hea2Eq] at hst2
    obtain ⟨hsz2, hag2, hr2_8, hpr2⟩ := store32_decl_field_facts hdidLt (by decide) hst2
    -- Store 3: `addr + 12 := lpsLen`
    obtain ⟨_, _, hev⟩ := step_localGet hev; simp only [setAt, beq_self_eq_true, ↓reduceIte] at hev
    obtain ⟨_, _, hev⟩ := step_localGet hev; rw [hloc10 3 (by decide), hl3] at hev
    obtain ⟨_, ea3, mS3, _, hea3, hst3, hev⟩ := step_i32Store hev
    have hea3Eq : ea3 = declAddr did + 12 := effectiveAddr_eq_add hea3 (by unfold declMaxEntries at hdidLt; omega)
    rw [hea3Eq] at hst3
    obtain ⟨hsz3, hag3, hr3_12, hpr3⟩ := store32_decl_field_facts hdidLt (by decide) hst3
    -- Store 4: `addr + 16 := typeE`
    obtain ⟨_, _, hev⟩ := step_localGet hev; simp only [setAt, beq_self_eq_true, ↓reduceIte] at hev
    obtain ⟨_, _, hev⟩ := step_localGet hev; rw [hloc10 4 (by decide), hl4] at hev
    obtain ⟨_, ea4, mS4, _, hea4, hst4, hev⟩ := step_i32Store hev
    have hea4Eq : ea4 = declAddr did + 16 := effectiveAddr_eq_add hea4 (by unfold declMaxEntries at hdidLt; omega)
    rw [hea4Eq] at hst4
    obtain ⟨hsz4, hag4, hr4_16, hpr4⟩ := store32_decl_field_facts hdidLt (by decide) hst4
    -- Store 5: `addr + 20 := valE`
    obtain ⟨_, _, hev⟩ := step_localGet hev; simp only [setAt, beq_self_eq_true, ↓reduceIte] at hev
    obtain ⟨_, _, hev⟩ := step_localGet hev; rw [hloc10 5 (by decide), hl5] at hev
    obtain ⟨_, ea5, mS5, _, hea5, hst5, hev⟩ := step_i32Store hev
    have hea5Eq : ea5 = declAddr did + 20 := effectiveAddr_eq_add hea5 (by unfold declMaxEntries at hdidLt; omega)
    rw [hea5Eq] at hst5
    obtain ⟨hsz5, hag5, _, hpr5⟩ := store32_decl_field_facts hdidLt (by decide) hst5
    -- Store 6: `addr + 24 := hints`
    obtain ⟨_, _, hev⟩ := step_localGet hev; simp only [setAt, beq_self_eq_true, ↓reduceIte] at hev
    obtain ⟨_, _, hev⟩ := step_localGet hev; rw [hloc10 6 (by decide), hl6] at hev
    obtain ⟨_, ea6, mS6, _, hea6, hst6, hev⟩ := step_i32Store hev
    have hea6Eq : ea6 = declAddr did + 24 := effectiveAddr_eq_add hea6 (by unfold declMaxEntries at hdidLt; omega)
    rw [hea6Eq] at hst6
    obtain ⟨hsz6, hag6, _, hpr6⟩ := store32_decl_field_facts hdidLt (by decide) hst6
    have hm1Size : mS6.sizeBytes = m6.sizeBytes := by omega
    have hm1Agree : ∀ a : UInt32, a.toNat < (declAddr did).toNat ∨ (declAddr did).toNat + 64 ≤ a.toNat →
        mS6.read8 a = m6.read8 a := fun a ha => by
      rw [hag6 a ha, hag5 a ha, hag4 a ha, hag3 a ha, hag2 a ha, hag1 a ha, hag0 a ha, hmAAgree a ha]
    have hdName : mS6.read32 (declAddr did + 4) = d.name := by
      rw [hpr6 4 (by decide) (by decide), hpr5 4 (by decide) (by decide),
          hpr4 4 (by decide) (by decide), hpr3 4 (by decide) (by decide),
          hpr2 4 (by decide) (by decide), hr1_4]
      rcases hkind with rfl | rfl | ⟨rfl, _⟩ <;> rfl
    have hdLpOff : mS6.read32 (declAddr did + 8) = lpsOff := by
      rw [hpr6 8 (by decide) (by decide), hpr5 8 (by decide) (by decide),
          hpr4 8 (by decide) (by decide), hpr3 8 (by decide) (by decide), hr2_8]
    have hdLpLen : mS6.read32 (declAddr did + 12) = lpsLen := by
      rw [hpr6 12 (by decide) (by decide), hpr5 12 (by decide) (by decide),
          hpr4 12 (by decide) (by decide), hr3_12]
    have hdTy : mS6.read32 (declAddr did + 16) = typeE := by
      rw [hpr6 16 (by decide) (by decide), hpr5 16 (by decide) (by decide), hr4_16]
    have hdLpsEq : d.lparams = lps := by rcases hkind with rfl | rfl | ⟨rfl, _⟩ <;> rfl
    have hdTyEq : d.type = A.denoteExpr typeE := by rcases hkind with rfl | rfl | ⟨rfl, _⟩ <;> rfl
    have hdNameEq : d.name = name := by rcases hkind with rfl | rfl | ⟨rfl, _⟩ <;> rfl
    -- Step 9: Call `$env_insert(did)` (233) -> `ArenaValid m2 g2 (d :: env) []` + slot/memory facts!
    obtain ⟨_, _, hev⟩ := step_localGet hev
    simp only [setAt, beq_iff_eq, show (9 : Nat) ≠ 10 by decide, beq_self_eq_true, ↓reduceIte] at hev
    obtain ⟨fcIns, _, _, _, resIns, _, ccIns, _, _, hpIns, hccIns, hcIns, htIns, hev⟩ :=
      step_call henv233 decode_env_insert hev
    simp only [popArgs] at hpIns; cases hpIns
    simp only [List.nil_append] at hcIns
    obtain ⟨insRes, rfl⟩ := takeResults_one_eq_some htIns
    obtain ⟨_, _, hev⟩ := step_i32Eqz hev
    by_cases hins0 : insRes = 0
    · subst hins0
      obtain ⟨_, _, _, _, _, _, hthZ, hrestZ⟩ := step_ifElse_true (by decide) hev
      obtain ⟨_, _, hthZ⟩ := step_i32Const hthZ
      obtain ⟨rfl, rfl⟩ := step_ret hthZ
      rcases hrestZ with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
      · cases h1
      · cases h1
      · cases h1
      · have h01 : (0 : UInt32) = 1 := (by simpa [takeResults] using hstk); cases h01
    · have hinsF : (boolToU32 (insRes == 0) != 0) = false := by rw [beq_false_of_ne hins0]; decide
      obtain ⟨_, _, hev⟩ := step_ifElse_false_empty hinsF hev
      have hdidFresh6 : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat → m6.read32 (envHtAddr slot) ≠ did := by
        intro slot hs
        have hlt := Nat.le_trans hs A.env_mask_bound
        have hea := envHtAddr_toNat slot hlt
        have heq := (read32_eq_of_memAgreeOn hmag6 (c := envHtAddr slot) (by omega) (by omega) (by omega)).symm
        rw [heq, hdidEq]; exact hdidFreshSlot slot hs
      have hAuxE6 : ∀ e : UInt32, A6.exprValid e → ∀ n ls, A6.denoteExpr e = .const n ls →
          (m6.read32 (exprAddr e + 12)).toNat = 0 ∨
          (m6.read32 (exprAddr e + 8)).toNat + (m6.read32 (exprAddr e + 12)).toNat * 4 ≤ 0x32800000 := by
        intro e he n ls hde
        rw [hA6eV] at he; rw [hA6eD] at hde
        have hlt := A.expr_valid_lt e he
        have hea := exprAddr_toNat e hlt
        have h8eq : (exprAddr e + 8).toNat = (exprAddr e).toNat + 8 := by
          rw [UInt32.toNat_add, hea, h8n]; unfold exprMaxEntries at hlt; exact Nat.mod_eq_of_lt (by omega)
        have h12eq : (exprAddr e + 12).toNat = (exprAddr e).toNat + 12 := by
          rw [UInt32.toNat_add, hea, h12n]; unfold exprMaxEntries at hlt; exact Nat.mod_eq_of_lt (by omega)
        have hr8 : m6.read32 (exprAddr e + 8) = m.read32 (exprAddr e + 8) :=
          (read32_eq_of_memAgreeOn hmag6 (c := exprAddr e + 8) (by omega) (by unfold exprMaxEntries at hlt; omega) (by unfold exprMaxEntries at hlt; omega)).symm
        have hr12 : m6.read32 (exprAddr e + 12) = m.read32 (exprAddr e + 12) :=
          (read32_eq_of_memAgreeOn hmag6 (c := exprAddr e + 12) (by omega) (by unfold exprMaxEntries at hlt; omega) (by unfold exprMaxEntries at hlt; omega)).symm
        rw [hr8, hr12]; exact hAuxDisjExpr e he n ls hde
      have hAuxD6 : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat →
          let did' := m6.read32 (envHtAddr slot)
          did' ≠ 0 →
            (m6.read32 (declAddr did' + 12)).toNat = 0 ∨
            (m6.read32 (declAddr did' + 8)).toNat + (m6.read32 (declAddr did' + 12)).toNat * 4 ≤ 0x32800000 := by
        intro slot hs
        have hlt := Nat.le_trans hs A.env_mask_bound
        have hea := envHtAddr_toNat slot hlt
        have heq := (read32_eq_of_memAgreeOn hmag6 (c := envHtAddr slot) (by omega) (by omega) (by omega)).symm
        dsimp only; rw [heq]; intro hne
        have hdlt := (A.env_ht_sound slot hs hne).1
        have hda' := declAddr_toNat _ hdlt
        have h8eq : (declAddr (m.read32 (envHtAddr slot)) + 8).toNat = (declAddr (m.read32 (envHtAddr slot))).toNat + 8 := by
          rw [UInt32.toNat_add, hda', h8n]; unfold declMaxEntries at hdlt; exact Nat.mod_eq_of_lt (by omega)
        have h12eq : (declAddr (m.read32 (envHtAddr slot)) + 12).toNat = (declAddr (m.read32 (envHtAddr slot))).toNat + 12 := by
          rw [UInt32.toNat_add, hda', h12n]; unfold declMaxEntries at hdlt; exact Nat.mod_eq_of_lt (by omega)
        have hr8 : m6.read32 (declAddr (m.read32 (envHtAddr slot)) + 8) = m.read32 (declAddr (m.read32 (envHtAddr slot)) + 8) :=
          (read32_eq_of_memAgreeOn hmag6 (c := declAddr _ + 8) (by omega) (by unfold declMaxEntries at hdlt; omega) (by unfold declMaxEntries at hdlt; omega)).symm
        have hr12 : m6.read32 (declAddr (m.read32 (envHtAddr slot)) + 12) = m.read32 (declAddr (m.read32 (envHtAddr slot)) + 12) :=
          (read32_eq_of_memAgreeOn hmag6 (c := declAddr _ + 12) (by omega) (by unfold declMaxEntries at hdlt; omega) (by unfold declMaxEntries at hdlt; omega)).symm
        rw [hr8, hr12]; exact hAuxDisjDecl slot hs hne
      have hdLpList : d.lparams.length = 0 ∨
          (0x2C ≤ (mS6.read32 (declAddr did + 8)).toNat ∧
           (mS6.read32 (declAddr did + 8)).toNat + d.lparams.length * 4 ≤ 0x32800000 ∧
           readU32ListFrom mS6 (mS6.read32 (declAddr did + 8)) 0 d.lparams.length = d.lparams) := by
        rw [hdLpOff, hdLpsEq]
        have hlenEq : lps.length = lpsLen.toNat := readU32ListFrom_length m lpsOff 0 lpsLen.toNat
        rw [hlenEq]
        rcases hlpBuf with h0 | ⟨hlo, hhi⟩
        · exact Or.inl h0
        · refine Or.inr ⟨hlo, hhi, ?_⟩
          have hagBuf : memAgreeOn mS6 m 0x2C 0x32800000 := fun a ha1 ha2 => by
            have h1 := hm1Agree a (Or.inl (by omega))
            have h2 := (hmag6 a ha1 (by omega)).symm
            exact h1.trans h2
          exact readU32ListFrom_eq_of_memAgreeOn hagBuf 0 lpsLen.toNat hlo hhi (by decide)
      obtain ⟨hgIns, hmagIns, A2, hA2lV, hA2lD, hA2eV, hA2eD⟩ :=
        eval_env_insert_preserves_arena
          (hext 4 (by decide) (by decide)) (hext 213 (by decide) (by decide)) (hext 214 (by decide) (by decide))
          A6 hdid0 hdidLt hdidFresh6 (by rw [hdNameEq]; exact hfreshName) (by rw [hdNameEq]; exact hnameLt)
          hm1Size hm1Agree hdName
          (by rw [hdLpLen, hdLpsEq]; exact (readU32ListFrom_length m lpsOff 0 lpsLen.toNat).symm)
          hdLpList hAuxE6 hAuxD6
          (by rw [hdTy, hA6eV]; exact htV)
          (by rw [hdTy, hA6eD, hdTyEq])
          hgA (by rw [hgA, hdidEq]; simp only [setAt, beq_self_eq_true, ↓reduceIte]; exact hgCntGt1)
          (by rw [hgA, hdidEq]; simp only [setAt, beq_self_eq_true, ↓reduceIte]; exact hgCntBound)
          (by rw [hgA, hdidEq]; simp only [setAt, beq_self_eq_true, beq_iff_eq, show (40 : Nat) ≠ 5 by decide, ↓reduceIte]; exact hnoGrow)
          hccIns hins0 hcIns htIns
      -- Also extract the exact `store32` slot from `$env_insert` for inductive state preservation!
      obtain ⟨slotStar, hslotStarLe, hstSlotStar⟩ :=
        eval_env_insert_store_slot
          (hext 4 (by decide) (by decide)) (hext 213 (by decide) (by decide)) (hext 214 (by decide) (by decide))
          (by rw [hgA]; simp only [setAt, beq_iff_eq, show (40 : Nat) ≠ 5 by decide, ↓reduceIte]; exact A.env_mask_bound)
          hdName
          (by rw [hgA, hdidEq]; simp only [setAt, beq_self_eq_true, ↓reduceIte]; exact hgCntGt1)
          (by rw [hgA, hdidEq]; simp only [setAt, beq_self_eq_true, beq_iff_eq, show (40 : Nat) ≠ 5 by decide, ↓reduceIte]; exact hnoGrow)
          hccIns hins0 hcIns htIns
      have hslotStarBound : slotStar.toNat ≤ 0x1FFFFF := Nat.le_trans hslotStarLe
        (by rw [hgA]; simp only [setAt, beq_iff_eq, show (40 : Nat) ≠ 5 by decide, ↓reduceIte]; exact A.env_mask_bound)
      have hslotStarAddr := envHtAddr_toNat slotStar hslotStarBound
      have hnwStar : (envHtAddr slotStar).toNat + 4 ≤ 2 ^ 32 := by omega
      -- Step 10: Check `mem[60] == 0` -> returns `[1]`!
      obtain ⟨_, _, hev⟩ := step_i32Const hev
      obtain ⟨_, ea60, _, hea60, hev⟩ := step_i32Load hev
      have hea60Eq : ea60 = 60 := by rw [effectiveAddr_zero] at hea60; exact Option.some.inj hea60.symm
      rw [hea60Eq] at hev
      have h60_0 : resIns.mem.read32 60 = 0 := by
        have h60_6 : m6.read32 60 = m.read32 60 :=
          (read32_eq_of_memAgreeOn hmag6 (c := 60) (by decide) (by decide) (by decide)).symm
        have h60_ins : resIns.mem.read32 60 = m6.read32 60 :=
          (read32_eq_of_memAgreeOn hmagIns (c := 60) (by decide) (by decide) (by decide)).symm
        rw [h60_ins, h60_6, hclean60]
      rw [h60_0] at hev
      obtain ⟨_, _, hev⟩ := step_ifElse_false_empty (by decide) hev
      obtain ⟨_, _, hev⟩ := step_i32Const hev
      obtain ⟨_, rfl⟩ := step_nil hev
      -- Derive the exact post-state slot & decl-arena preservation facts!
      have hmagDecl : memAgreeOn mS6 resIns.mem 0x32800000 0x34800000 := fun a ha1 ha2 =>
        (ByteMem.read8_store32_disjoint hstSlotStar hnwStar (Or.inl (by omega))).symm
      have hslotPres : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat →
          resIns.mem.read32 (envHtAddr slot) = m.read32 (envHtAddr slot) ∨
          resIns.mem.read32 (envHtAddr slot) = g 5 := by
        intro slot hs
        by_cases hse : slot = slotStar
        · subst hse
          exact Or.inr (by rw [ByteMem.read32_store32_same hstSlotStar hnwStar, hdidEq])
        · left
          have hslt := Nat.le_trans hs A.env_mask_bound
          have hsa := envHtAddr_toNat slot hslt
          have hneNat : slot.toNat ≠ slotStar.toNat := fun h => hse (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))
          have hdisj : (envHtAddr slot).toNat + 4 ≤ (envHtAddr slotStar).toNat ∨
              (envHtAddr slotStar).toNat + 4 ≤ (envHtAddr slot).toNat := by omega
          have hs1 : (envHtAddr slot + 1).toNat = (envHtAddr slot).toNat + 1 := by
            rw [UInt32.toNat_add]; have : (1 : UInt32).toNat = 1 := rfl; omega
          have hs2 : (envHtAddr slot + 2).toNat = (envHtAddr slot).toNat + 2 := by
            rw [UInt32.toNat_add]; have : (2 : UInt32).toNat = 2 := rfl; omega
          have hs3 : (envHtAddr slot + 3).toNat = (envHtAddr slot).toNat + 3 := by
            rw [UInt32.toNat_add]; have : (3 : UInt32).toNat = 3 := rfl; omega
          have h1 : resIns.mem.read32 (envHtAddr slot) = mS6.read32 (envHtAddr slot) := by
            apply ByteMem.read32_eq_of_read8_eq <;>
              exact ByteMem.read8_store32_disjoint hstSlotStar hnwStar (by omega)
          have h2 : mS6.read32 (envHtAddr slot) = m6.read32 (envHtAddr slot) := by
            apply ByteMem.read32_eq_of_read8_eq <;>
              exact hm1Agree _ (Or.inr (by unfold declMaxEntries at hdidLt; omega))
          have h3 : m6.read32 (envHtAddr slot) = m.read32 (envHtAddr slot) :=
            (read32_eq_of_memAgreeOn hmag6 (c := envHtAddr slot) (by omega) (by omega) (by omega)).symm
          rw [h1, h2, h3]
      have hdeclOther : ∀ d' : UInt32, d'.toNat < declMaxEntries → d' ≠ g 5 → ∀ off : UInt32, off.toNat ≤ 28 →
          resIns.mem.read32 (declAddr d' + off) = m.read32 (declAddr d' + off) := by
        intro d' hd' hne off hoff
        have hda' := declAddr_toNat d' hd'
        have hsum : (declAddr d' + off).toNat = 0x32800000 + d'.toNat * 64 + off.toNat := by
          rw [UInt32.toNat_add, hda']; unfold declMaxEntries at hd'; omega
        have h1 : resIns.mem.read32 (declAddr d' + off) = mS6.read32 (declAddr d' + off) :=
          (read32_eq_of_memAgreeOn hmagDecl (by omega) (by unfold declMaxEntries at hd'; omega)
            (by unfold declMaxEntries at hd'; omega)).symm
        have hneNat : d'.toNat ≠ did.toNat := fun h => by
          rw [hdidEq] at h; exact hne (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))
        have hd1 : (declAddr d' + off + 1).toNat = (declAddr d' + off).toNat + 1 := by
          rw [UInt32.toNat_add]; have : (1 : UInt32).toNat = 1 := rfl; unfold declMaxEntries at hd'; omega
        have hd2 : (declAddr d' + off + 2).toNat = (declAddr d' + off).toNat + 2 := by
          rw [UInt32.toNat_add]; have : (2 : UInt32).toNat = 2 := rfl; unfold declMaxEntries at hd'; omega
        have hd3 : (declAddr d' + off + 3).toNat = (declAddr d' + off).toNat + 3 := by
          rw [UInt32.toNat_add]; have : (3 : UInt32).toNat = 3 := rfl; unfold declMaxEntries at hd'; omega
        have h2 : mS6.read32 (declAddr d' + off) = m6.read32 (declAddr d' + off) := by
          apply ByteMem.read32_eq_of_read8_eq <;> exact hm1Agree _ (by omega)
        have h3 : m6.read32 (declAddr d' + off) = m.read32 (declAddr d' + off) :=
          (read32_eq_of_memAgreeOn hmag6 (by omega) (by unfold declMaxEntries at hd'; omega)
            (by unfold declMaxEntries at hd'; omega)).symm
        rw [h1, h2, h3]
      have hnewLpOff : resIns.mem.read32 (declAddr (g 5) + 8) = lpsOff := by
        rw [← hdidEq]
        have h8eq : (declAddr did + 8).toNat = (declAddr did).toNat + 8 := by
          rw [UInt32.toNat_add, hda, h8n]; unfold declMaxEntries at hdidLt; exact Nat.mod_eq_of_lt (by omega)
        rw [(read32_eq_of_memAgreeOn hmagDecl (by omega) (by unfold declMaxEntries at hdidLt; omega)
          (by unfold declMaxEntries at hdidLt; omega)).symm, hdLpOff]
      have hnewLpLen : resIns.mem.read32 (declAddr (g 5) + 12) = lpsLen := by
        rw [← hdidEq]
        have h12eq : (declAddr did + 12).toNat = (declAddr did).toNat + 12 := by
          rw [UInt32.toNat_add, hda, h12n]; unfold declMaxEntries at hdidLt; exact Nat.mod_eq_of_lt (by omega)
        rw [(read32_eq_of_memAgreeOn hmagDecl (by omega) (by unfold declMaxEntries at hdidLt; omega)
          (by unfold declMaxEntries at hdidLt; omega)).symm, hdLpLen]
      exact ⟨hValid, fun hEnv => Spec.ValidEnv.cons hEnv hValid,
        hgIns.trans (by rw [hgA, hdidEq]),
        memAgreeOn_trans (fun a h1 h2 => hmag6 a h1 (by omega)) hmagIns,
        hslotPres, hdeclOther, hnewLpOff, hnewLpLen,
        A2, hA2lV.trans hA6lV, hA2lD.trans hA6lD, hA2eV.trans hA6eV, hA2eD.trans hA6eD⟩

/--
  **Flagship Theorem F3-10 (`chk_add_decl_f3_sound`)**:
  Executing the **ACTUAL Wasm32 `$chk_add_decl` (func 257)** bytecode (`rawBody_chk_add_decl`)
  on ANY Fragment F3 declaration (`kind ∈ {1 (Axiom), 2 (Def), 3 (Thm)}`, with lambdas,
  dependent Pis, applications, let-expressions, beta/zeta/delta/eta/proofIrrel conversion):
  If `$chk_add_decl` returns `[1]`, then:
  1. **`Spec.ValidDecl env d`** AND (`Spec.ValidEnv env → Spec.ValidEnv (d :: env)`), AND
  2. **`ArenaValid m' g' (d :: env) []`** is **PRESERVED** in the post-state `ByteMem`!
-/
theorem chk_add_decl_f3_sound
    {envM : ModuleEnv} (hext : ExtendsVerticalEnv envM) (hc : F3Contracts envM)
    {f : Nat} {m m' : ByteMem} {g g' : Nat → UInt32} {env : VEnv}
    (A : ArenaValid m g env [])
    {kind name lpsOff lpsLen typeE valE hints reqProp : UInt32}
    (hkind : kind = 1 ∨ kind = 2 ∨ (kind = 3 ∧ reqProp = 1))
    (hnameLt : name.toNat < 2097151)
    (hgInit : 1 < (g 5).toNat ∨ g 40 = 65535)
    (hclean60 : m.read32 60 = 0)
    (htV : A.exprValid typeE) (htF3 : FragmentF3 A typeE)
    (htTyWhnf : ∀ ty, Spec.HasType env [] (A.denoteExpr typeE) (A.denoteExpr ty) →
      A.exprValid ty → Proofs.DeclAlloc.WhnfFastPath (A.denoteExpr ty))
    (htNoLp : exprHasLpBit m typeE = false)
    (hvInfo : kind ≠ 1 →
      A.exprValid valE ∧ FragmentF3 A valE ∧ exprHasLpBit m valE = false ∧
      ((A.denoteExpr valE).tag ≠ 5 ∨ (A.denoteExpr typeE).tag ≠ 6))
    (hlpBuf : lpsLen.toNat = 0 ∨ (0x2C ≤ lpsOff.toNat ∧ lpsOff.toNat + lpsLen.toNat * 4 ≤ 0x32800000))
    (hAuxDisjExpr : ∀ e : UInt32, A.exprValid e → ∀ n ls, A.denoteExpr e = .const n ls →
      (m.read32 (exprAddr e + 12)).toNat = 0 ∨
      (m.read32 (exprAddr e + 8)).toNat + (m.read32 (exprAddr e + 12)).toNat * 4 ≤ 0x32800000)
    (hAuxDisjDecl : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat →
      let did' := m.read32 (envHtAddr slot)
      did' ≠ 0 →
        (m.read32 (declAddr did' + 12)).toNat = 0 ∨
        (m.read32 (declAddr did' + 8)).toNat + (m.read32 (declAddr did' + 12)).toNat * 4 ≤ 0x32800000)
    (hdidFreshSlot : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat → m.read32 (envHtAddr slot) ≠ g 5)
    (hgCntGt1 : ¬(g 5 + 1 ≤ 1))
    (hgCntBound : (g 5 + 1).toNat ≤ declMaxEntries)
    (hnoGrow : ¬(g 40 < 0xFFFFF ∧ g 40 >>> 1 < g 5 + 1))
    (hExec : byteExecRaw envM f rawBody_chk_add_decl
      [kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp] g m = some ([1], g', m')) :
    let lps := readU32ListFrom m lpsOff 0 lpsLen.toNat
    let d := mkDeclOfKind kind name lps (A.denoteExpr typeE) (A.denoteExpr valE) hints
    Spec.ValidDecl env d ∧
    (Spec.ValidEnv env → Spec.ValidEnv (d :: env)) ∧
    g' = setAt g 5 (g 5 + 1) ∧
    memAgreeOn m m' 0x2C 0x32800000 ∧
    (∀ slot : UInt32, slot.toNat ≤ (g 40).toNat →
      m'.read32 (envHtAddr slot) = m.read32 (envHtAddr slot) ∨
      m'.read32 (envHtAddr slot) = g 5) ∧
    (∀ d' : UInt32, d'.toNat < declMaxEntries → d' ≠ g 5 → ∀ off : UInt32, off.toNat ≤ 28 →
      m'.read32 (declAddr d' + off) = m.read32 (declAddr d' + off)) ∧
    m'.read32 (declAddr (g 5) + 8) = lpsOff ∧
    m'.read32 (declAddr (g 5) + 12) = lpsLen ∧
    ∃ A' : ArenaValid m' g' (d :: env) [],
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel ∧
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr := by
  obtain ⟨_, st', _, hev, hstk, hg', hm'⟩ := byteExecRaw_inv decode_chk_add_decl hExec
  rw [← hg', ← hm']
  exact eval_chk_add_decl_f3_sound hext hc A hkind hnameLt hgInit hclean60
    htV htF3 htTyWhnf htNoLp hvInfo hlpBuf hAuxDisjExpr hAuxDisjDecl
    hdidFreshSlot hgCntGt1 hgCntBound hnoGrow hev (by simp [hstk, takeResults])

/--
  **Flagship Theorem F3-11 (`add_axiom_f3_sound`)**:
  Executing real Wasm32 `$add_axiom` (func 258) on ANY Fragment F3 axiom type
  ⇒ `Spec.ValidDecl env (.axiom ...)`, `Spec.ValidEnv (ax :: env)`, AND `ArenaValid` preserved!
-/
theorem add_axiom_f3_sound
    {envM : ModuleEnv} (hext : ExtendsVerticalEnv envM) (hc : F3Contracts envM)
    {f : Nat} {m m' : ByteMem} {g g' : Nat → UInt32} {env : VEnv}
    (A : ArenaValid m g env [])
    {name lpsOff lpsLen typeE : UInt32}
    (hnameLt : name.toNat < 2097151)
    (hgInit : 1 < (g 5).toNat ∨ g 40 = 65535)
    (hclean60 : m.read32 60 = 0)
    (htV : A.exprValid typeE) (htF3 : FragmentF3 A typeE)
    (htTyWhnf : ∀ ty, Spec.HasType env [] (A.denoteExpr typeE) (A.denoteExpr ty) →
      A.exprValid ty → Proofs.DeclAlloc.WhnfFastPath (A.denoteExpr ty))
    (htNoLp : exprHasLpBit m typeE = false)
    (hlpBuf : lpsLen.toNat = 0 ∨ (0x2C ≤ lpsOff.toNat ∧ lpsOff.toNat + lpsLen.toNat * 4 ≤ 0x32800000))
    (hAuxDisjExpr : ∀ e : UInt32, A.exprValid e → ∀ n ls, A.denoteExpr e = .const n ls →
      (m.read32 (exprAddr e + 12)).toNat = 0 ∨
      (m.read32 (exprAddr e + 8)).toNat + (m.read32 (exprAddr e + 12)).toNat * 4 ≤ 0x32800000)
    (hAuxDisjDecl : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat →
      let did' := m.read32 (envHtAddr slot)
      did' ≠ 0 →
        (m.read32 (declAddr did' + 12)).toNat = 0 ∨
        (m.read32 (declAddr did' + 8)).toNat + (m.read32 (declAddr did' + 12)).toNat * 4 ≤ 0x32800000)
    (hdidFreshSlot : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat → m.read32 (envHtAddr slot) ≠ g 5)
    (hgCntGt1 : ¬(g 5 + 1 ≤ 1))
    (hgCntBound : (g 5 + 1).toNat ≤ declMaxEntries)
    (hnoGrow : ¬(g 40 < 0xFFFFF ∧ g 40 >>> 1 < g 5 + 1))
    (hExec : byteExecRaw envM f rawBody_add_axiom [name, lpsOff, lpsLen, typeE] g m = some ([1], g', m')) :
    let lps := readU32ListFrom m lpsOff 0 lpsLen.toNat
    let d := VDecl.axiom name lps (A.denoteExpr typeE)
    Spec.ValidDecl env d ∧
    (Spec.ValidEnv env → Spec.ValidEnv (d :: env)) ∧
    g' = setAt g 5 (g 5 + 1) ∧
    ∃ A' : ArenaValid m' g' (d :: env) [],
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel ∧
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr := by
  obtain ⟨_, st', _, hev, hstk, hg', hm'⟩ := byteExecRaw_inv decode_add_axiom hExec
  unfold addAxiomInstrs at hev
  obtain ⟨_, _, hev⟩ := step_i32Const hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  obtain ⟨_, _, hev⟩ := step_i32Const hev
  obtain ⟨_, _, hev⟩ := step_i32Const hev
  obtain ⟨_, _, hev⟩ := step_i32Const hev
  have henv257 : envM 248 = some { numParams := 8, numResults := 1, rawBytes := rawBody_chk_add_decl } := by
    rw [hext 248 (by decide) (by decide)]; rfl
  obtain ⟨fc, _, args, _, resC, retC, ccC, _, _, hpC, hccC, hcC, htC, hev⟩ :=
    step_call henv257 decode_chk_add_decl hev
  simp only [popArgs] at hpC
  obtain ⟨hargs, hcs⟩ := Prod.mk.inj (Option.some.inj hpC)
  rw [← hargs] at hcC; rw [← hcs] at hev
  obtain ⟨_, rfl⟩ := step_nil hev
  simp only [List.append_nil] at hstk; subst hstk
  have hl : initLocals [name, lpsOff, lpsLen, typeE] 0 = name ∧
      initLocals [name, lpsOff, lpsLen, typeE] 1 = lpsOff ∧
      initLocals [name, lpsOff, lpsLen, typeE] 2 = lpsLen ∧
      initLocals [name, lpsOff, lpsLen, typeE] 3 = typeE := ⟨rfl, rfl, rfl, rfl⟩
  simp only [List.nil_append, List.cons_append, hl] at hcC
  rw [← hg', ← hm']; dsimp only
  obtain ⟨hV, hVE, hgE, _, _, _, _, _, hA'⟩ :=
    eval_chk_add_decl_f3_sound hext hc A (Or.inl rfl) hnameLt hgInit hclean60
      htV htF3 htTyWhnf htNoLp (fun h => absurd rfl h) hlpBuf hAuxDisjExpr hAuxDisjDecl
      hdidFreshSlot hgCntGt1 hgCntBound hnoGrow hcC htC
  exact ⟨hV, hVE, hgE, hA'⟩

/--
  **Flagship Theorem F3-12 (`add_def_f3_sound`)**:
  Executing real Wasm32 `$add_def` (func 259) on ANY Fragment F3 definition
  ⇒ `Spec.ValidDecl env (.defn ...)`, `Spec.ValidEnv (d :: env)`, AND `ArenaValid` preserved!
-/
theorem add_def_f3_sound
    {envM : ModuleEnv} (hext : ExtendsVerticalEnv envM) (hc : F3Contracts envM)
    {f : Nat} {m m' : ByteMem} {g g' : Nat → UInt32} {env : VEnv}
    (A : ArenaValid m g env [])
    {name lpsOff lpsLen typeE valE hints : UInt32}
    (hnameLt : name.toNat < 2097151)
    (hgInit : 1 < (g 5).toNat ∨ g 40 = 65535)
    (hclean60 : m.read32 60 = 0)
    (htV : A.exprValid typeE) (htF3 : FragmentF3 A typeE)
    (htTyWhnf : ∀ ty, Spec.HasType env [] (A.denoteExpr typeE) (A.denoteExpr ty) →
      A.exprValid ty → Proofs.DeclAlloc.WhnfFastPath (A.denoteExpr ty))
    (htNoLp : exprHasLpBit m typeE = false)
    (hvV : A.exprValid valE) (hvF3 : FragmentF3 A valE)
    (hvNoLp : exprHasLpBit m valE = false)
    (hnotPair : (A.denoteExpr valE).tag ≠ 5 ∨ (A.denoteExpr typeE).tag ≠ 6)
    (hlpBuf : lpsLen.toNat = 0 ∨ (0x2C ≤ lpsOff.toNat ∧ lpsOff.toNat + lpsLen.toNat * 4 ≤ 0x32800000))
    (hAuxDisjExpr : ∀ e : UInt32, A.exprValid e → ∀ n ls, A.denoteExpr e = .const n ls →
      (m.read32 (exprAddr e + 12)).toNat = 0 ∨
      (m.read32 (exprAddr e + 8)).toNat + (m.read32 (exprAddr e + 12)).toNat * 4 ≤ 0x32800000)
    (hAuxDisjDecl : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat →
      let did' := m.read32 (envHtAddr slot)
      did' ≠ 0 →
        (m.read32 (declAddr did' + 12)).toNat = 0 ∨
        (m.read32 (declAddr did' + 8)).toNat + (m.read32 (declAddr did' + 12)).toNat * 4 ≤ 0x32800000)
    (hdidFreshSlot : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat → m.read32 (envHtAddr slot) ≠ g 5)
    (hgCntGt1 : ¬(g 5 + 1 ≤ 1))
    (hgCntBound : (g 5 + 1).toNat ≤ declMaxEntries)
    (hnoGrow : ¬(g 40 < 0xFFFFF ∧ g 40 >>> 1 < g 5 + 1))
    (hExec : byteExecRaw envM f rawBody_add_def [name, lpsOff, lpsLen, typeE, valE, hints] g m = some ([1], g', m')) :
    let lps := readU32ListFrom m lpsOff 0 lpsLen.toNat
    let d := VDecl.defn name lps (A.denoteExpr typeE) (A.denoteExpr valE) hints
    Spec.ValidDecl env d ∧
    (Spec.ValidEnv env → Spec.ValidEnv (d :: env)) ∧
    g' = setAt g 5 (g 5 + 1) ∧
    ∃ A' : ArenaValid m' g' (d :: env) [],
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel ∧
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr := by
  obtain ⟨_, st', _, hev, hstk, hg', hm'⟩ := byteExecRaw_inv decode_add_def hExec
  unfold addDefInstrs at hev
  obtain ⟨_, _, hev⟩ := step_i32Const hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  obtain ⟨_, _, hev⟩ := step_i32Const hev
  have henv257 : envM 248 = some { numParams := 8, numResults := 1, rawBytes := rawBody_chk_add_decl } := by
    rw [hext 248 (by decide) (by decide)]; rfl
  obtain ⟨fc, _, args, _, resC, retC, ccC, _, _, hpC, hccC, hcC, htC, hev⟩ :=
    step_call henv257 decode_chk_add_decl hev
  simp only [popArgs] at hpC
  obtain ⟨hargs, hcs⟩ := Prod.mk.inj (Option.some.inj hpC)
  rw [← hargs] at hcC; rw [← hcs] at hev
  obtain ⟨_, rfl⟩ := step_nil hev
  simp only [List.append_nil] at hstk; subst hstk
  have hl : initLocals [name, lpsOff, lpsLen, typeE, valE, hints] 0 = name ∧
      initLocals [name, lpsOff, lpsLen, typeE, valE, hints] 1 = lpsOff ∧
      initLocals [name, lpsOff, lpsLen, typeE, valE, hints] 2 = lpsLen ∧
      initLocals [name, lpsOff, lpsLen, typeE, valE, hints] 3 = typeE ∧
      initLocals [name, lpsOff, lpsLen, typeE, valE, hints] 4 = valE ∧
      initLocals [name, lpsOff, lpsLen, typeE, valE, hints] 5 = hints := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp only [List.nil_append, List.cons_append, hl] at hcC
  rw [← hg', ← hm']; dsimp only
  obtain ⟨hV, hVE, hgE, _, _, _, _, _, hA'⟩ :=
    eval_chk_add_decl_f3_sound hext hc A (Or.inr (Or.inl rfl)) hnameLt hgInit hclean60
      htV htF3 htTyWhnf htNoLp (fun _ => ⟨hvV, hvF3, hvNoLp, hnotPair⟩) hlpBuf hAuxDisjExpr hAuxDisjDecl
      hdidFreshSlot hgCntGt1 hgCntBound hnoGrow hcC htC
  exact ⟨hV, hVE, hgE, hA'⟩

/--
  **Flagship Theorem F3-13 (`add_thm_f3_sound`)**:
  Executing real Wasm32 `$add_thm` (func 260) on ANY Fragment F3 theorem
  ⇒ `Spec.ValidDecl env (.thm ...)` (including `Prop` check!), `Spec.ValidEnv (d :: env)`,
  AND `ArenaValid` preserved!
-/
theorem add_thm_f3_sound
    {envM : ModuleEnv} (hext : ExtendsVerticalEnv envM) (hc : F3Contracts envM)
    {f : Nat} {m m' : ByteMem} {g g' : Nat → UInt32} {env : VEnv}
    (A : ArenaValid m g env [])
    {name lpsOff lpsLen typeE valE : UInt32}
    (hnameLt : name.toNat < 2097151)
    (hgInit : 1 < (g 5).toNat ∨ g 40 = 65535)
    (hclean60 : m.read32 60 = 0)
    (htV : A.exprValid typeE) (htF3 : FragmentF3 A typeE)
    (htTyWhnf : ∀ ty, Spec.HasType env [] (A.denoteExpr typeE) (A.denoteExpr ty) →
      A.exprValid ty → Proofs.DeclAlloc.WhnfFastPath (A.denoteExpr ty))
    (htNoLp : exprHasLpBit m typeE = false)
    (hvV : A.exprValid valE) (hvF3 : FragmentF3 A valE)
    (hvNoLp : exprHasLpBit m valE = false)
    (hnotPair : (A.denoteExpr valE).tag ≠ 5 ∨ (A.denoteExpr typeE).tag ≠ 6)
    (hlpBuf : lpsLen.toNat = 0 ∨ (0x2C ≤ lpsOff.toNat ∧ lpsOff.toNat + lpsLen.toNat * 4 ≤ 0x32800000))
    (hAuxDisjExpr : ∀ e : UInt32, A.exprValid e → ∀ n ls, A.denoteExpr e = .const n ls →
      (m.read32 (exprAddr e + 12)).toNat = 0 ∨
      (m.read32 (exprAddr e + 8)).toNat + (m.read32 (exprAddr e + 12)).toNat * 4 ≤ 0x32800000)
    (hAuxDisjDecl : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat →
      let did' := m.read32 (envHtAddr slot)
      did' ≠ 0 →
        (m.read32 (declAddr did' + 12)).toNat = 0 ∨
        (m.read32 (declAddr did' + 8)).toNat + (m.read32 (declAddr did' + 12)).toNat * 4 ≤ 0x32800000)
    (hdidFreshSlot : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat → m.read32 (envHtAddr slot) ≠ g 5)
    (hgCntGt1 : ¬(g 5 + 1 ≤ 1))
    (hgCntBound : (g 5 + 1).toNat ≤ declMaxEntries)
    (hnoGrow : ¬(g 40 < 0xFFFFF ∧ g 40 >>> 1 < g 5 + 1))
    (hExec : byteExecRaw envM f rawBody_add_thm [name, lpsOff, lpsLen, typeE, valE] g m = some ([1], g', m')) :
    let lps := readU32ListFrom m lpsOff 0 lpsLen.toNat
    let d := VDecl.thm name lps (A.denoteExpr typeE) (A.denoteExpr valE)
    Spec.ValidDecl env d ∧
    (Spec.ValidEnv env → Spec.ValidEnv (d :: env)) ∧
    g' = setAt g 5 (g 5 + 1) ∧
    ∃ A' : ArenaValid m' g' (d :: env) [],
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel ∧
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr := by
  obtain ⟨_, st', _, hev, hstk, hg', hm'⟩ := byteExecRaw_inv decode_add_thm hExec
  unfold addThmInstrs at hev
  obtain ⟨_, _, hev⟩ := step_i32Const hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  obtain ⟨_, _, hev⟩ := step_i32Const hev
  obtain ⟨_, _, hev⟩ := step_i32Const hev
  have henv257 : envM 248 = some { numParams := 8, numResults := 1, rawBytes := rawBody_chk_add_decl } := by
    rw [hext 248 (by decide) (by decide)]; rfl
  obtain ⟨fc, _, args, _, resC, retC, ccC, _, _, hpC, hccC, hcC, htC, hev⟩ :=
    step_call henv257 decode_chk_add_decl hev
  simp only [popArgs] at hpC
  obtain ⟨hargs, hcs⟩ := Prod.mk.inj (Option.some.inj hpC)
  rw [← hargs] at hcC; rw [← hcs] at hev
  obtain ⟨_, rfl⟩ := step_nil hev
  simp only [List.append_nil] at hstk; subst hstk
  have hl : initLocals [name, lpsOff, lpsLen, typeE, valE] 0 = name ∧
      initLocals [name, lpsOff, lpsLen, typeE, valE] 1 = lpsOff ∧
      initLocals [name, lpsOff, lpsLen, typeE, valE] 2 = lpsLen ∧
      initLocals [name, lpsOff, lpsLen, typeE, valE] 3 = typeE ∧
      initLocals [name, lpsOff, lpsLen, typeE, valE] 4 = valE := ⟨rfl, rfl, rfl, rfl, rfl⟩
  simp only [List.nil_append, List.cons_append, hl] at hcC
  rw [← hg', ← hm']; dsimp only
  obtain ⟨hV, hVE, hgE, _, _, _, _, _, hA'⟩ :=
    eval_chk_add_decl_f3_sound hext hc A (Or.inr (Or.inr ⟨rfl, rfl⟩)) hnameLt hgInit hclean60
      htV htF3 htTyWhnf htNoLp (fun _ => ⟨hvV, hvF3, hvNoLp, hnotPair⟩) hlpBuf hAuxDisjExpr hAuxDisjDecl
      hdidFreshSlot hgCntGt1 hgCntBound hnoGrow hcC htC
  exact ⟨hV, hVE, hgE, hA'⟩

-- =============================================================================
-- 4. Inductive Multi-Declaration Kernel Soundness: `Init → AddDecl* → ValidEnv`
-- =============================================================================

/--
  Inductive invariant of the Wasm32 kernel state across an arbitrary sequence
  of accepted F3 declarations (`[d₁, ..., dₙ]`).
-/
structure F3KernelState (m : ByteMem) (g : Nat → UInt32) (env : VEnv) where
  arena        : ArenaValid m g env []
  validEnv     : Spec.ValidEnv env
  hgInit       : 1 < (g 5).toNat ∨ g 40 = 65535
  hclean60     : m.read32 60 = 0
  hdidLtCnt    : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat →
                   (m.read32 (envHtAddr slot)).toNat < (g 5).toNat
  hAuxDisjExpr : ∀ e : UInt32, arena.exprValid e → ∀ n ls, arena.denoteExpr e = .const n ls →
                   (m.read32 (exprAddr e + 12)).toNat = 0 ∨
                   (m.read32 (exprAddr e + 8)).toNat + (m.read32 (exprAddr e + 12)).toNat * 4 ≤ 0x32800000
  hAuxDisjDecl : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat →
                   let did' := m.read32 (envHtAddr slot)
                   did' ≠ 0 →
                     (m.read32 (declAddr did' + 12)).toNat = 0 ∨
                     (m.read32 (declAddr did' + 8)).toNat + (m.read32 (declAddr did' + 12)).toNat * 4 ≤ 0x32800000

/-- Parameters for a single Wasm32 `$chk_add_decl` (func 257) invocation. -/
structure F3DeclReq where
  kind    : UInt32
  name    : UInt32
  lpsOff  : UInt32
  lpsLen  : UInt32
  typeE   : UInt32
  valE    : UInt32
  hints   : UInt32
  reqProp : UInt32

/--
  Multi-step execution of the real Wasm32 `$chk_add_decl` (func 257) acceptance
  entry point over an arbitrary list of F3 declarations `ds = [d₁, ..., dₙ]`.
-/
inductive ExecDeclSeqF3 (envM : ModuleEnv) :
    ByteMem → (Nat → UInt32) → VEnv → List VDecl → ByteMem → (Nat → UInt32) → VEnv → Prop
  | nil {m g env} :
      ExecDeclSeqF3 envM m g env [] m g env
  | cons {m m1 m' g g1 g' env env' ds f} {req : F3DeclReq} {d : VDecl}
      (hkind : req.kind = 1 ∨ req.kind = 2 ∨ (req.kind = 3 ∧ req.reqProp = 1))
      (hnameLt : req.name.toNat < 2097151)
      (hlpBuf : req.lpsLen.toNat = 0 ∨
        (0x2C ≤ req.lpsOff.toNat ∧ req.lpsOff.toNat + req.lpsLen.toNat * 4 ≤ 0x32800000))
      (hgCntGt1 : ¬(g 5 + 1 ≤ 1))
      (hgCntBound : (g 5 + 1).toNat ≤ declMaxEntries)
      (hnoGrow : ¬(g 40 < (0xFFFFF : UInt32) ∧ g 40 >>> (1 : UInt32) < g 5 + 1))
      (hWf : ∀ (A : ArenaValid m g env []),
        A.exprValid req.typeE ∧ FragmentF3 A req.typeE ∧
        (∀ ty, Spec.HasType env [] (A.denoteExpr req.typeE) (A.denoteExpr ty) →
          A.exprValid ty → Proofs.DeclAlloc.WhnfFastPath (A.denoteExpr ty)) ∧
        exprHasLpBit m req.typeE = false ∧
        (req.kind ≠ 1 →
          A.exprValid req.valE ∧ FragmentF3 A req.valE ∧ exprHasLpBit m req.valE = false ∧
          ((A.denoteExpr req.valE).tag ≠ 5 ∨ (A.denoteExpr req.typeE).tag ≠ 6)) ∧
        d = mkDeclOfKind req.kind req.name (readU32ListFrom m req.lpsOff 0 req.lpsLen.toNat)
              (A.denoteExpr req.typeE) (A.denoteExpr req.valE) req.hints)
      (hExec : byteExecRaw envM f rawBody_chk_add_decl
        [req.kind, req.name, req.lpsOff, req.lpsLen, req.typeE, req.valE, req.hints, req.reqProp]
        g m = some ([1], g1, m1))
      (hRest : ExecDeclSeqF3 envM m1 g1 (d :: env) ds m' g' env') :
      ExecDeclSeqF3 envM m g env (d :: ds) m' g' env'

/--
  Single-step preservation of `F3KernelState` across `$chk_add_decl` (func 257).
-/
theorem f3KernelState_step
    {envM : ModuleEnv} (hext : ExtendsVerticalEnv envM) (hc : F3Contracts envM)
    {f : Nat} {m m1 : ByteMem} {g g1 : Nat → UInt32} {env : VEnv}
    (S : F3KernelState m g env) {req : F3DeclReq} {d : VDecl}
    (hkind : req.kind = 1 ∨ req.kind = 2 ∨ (req.kind = 3 ∧ req.reqProp = 1))
    (hnameLt : req.name.toNat < 2097151)
    (hlpBuf : req.lpsLen.toNat = 0 ∨
      (0x2C ≤ req.lpsOff.toNat ∧ req.lpsOff.toNat + req.lpsLen.toNat * 4 ≤ 0x32800000))
    (hgCntGt1 : ¬(g 5 + 1 ≤ 1))
    (hgCntBound : (g 5 + 1).toNat ≤ declMaxEntries)
    (hnoGrow : ¬(g 40 < 0xFFFFF ∧ g 40 >>> 1 < g 5 + 1))
    (hWf : ∀ (A : ArenaValid m g env []),
      A.exprValid req.typeE ∧ FragmentF3 A req.typeE ∧
      (∀ ty, Spec.HasType env [] (A.denoteExpr req.typeE) (A.denoteExpr ty) →
        A.exprValid ty → Proofs.DeclAlloc.WhnfFastPath (A.denoteExpr ty)) ∧
      exprHasLpBit m req.typeE = false ∧
      (req.kind ≠ 1 →
        A.exprValid req.valE ∧ FragmentF3 A req.valE ∧ exprHasLpBit m req.valE = false ∧
        ((A.denoteExpr req.valE).tag ≠ 5 ∨ (A.denoteExpr req.typeE).tag ≠ 6)) ∧
      d = mkDeclOfKind req.kind req.name (readU32ListFrom m req.lpsOff 0 req.lpsLen.toNat)
            (A.denoteExpr req.typeE) (A.denoteExpr req.valE) req.hints)
    (hExec : byteExecRaw envM f rawBody_chk_add_decl
      [req.kind, req.name, req.lpsOff, req.lpsLen, req.typeE, req.valE, req.hints, req.reqProp]
      g m = some ([1], g1, m1)) :
    Nonempty (F3KernelState m1 g1 (d :: env)) := by
  obtain ⟨htV, htF3, htTyWhnf, htNoLp, hvInfo, hdEq⟩ := hWf S.arena
  have hdidFreshSlot : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat → m.read32 (envHtAddr slot) ≠ g 5 := by
    intro slot hs heq
    have hlt := S.hdidLtCnt slot hs
    rw [heq] at hlt; exact Nat.lt_irrefl _ hlt
  obtain ⟨hValid, hValidEnv, hg1, hmag, hslotPres, hdeclOther, hnewLpOff, hnewLpLen,
      A1, _, _, hA1eV, hA1eD⟩ :=
    chk_add_decl_f3_sound hext hc S.arena hkind hnameLt S.hgInit S.hclean60
      htV htF3 htTyWhnf htNoLp hvInfo hlpBuf S.hAuxDisjExpr S.hAuxDisjDecl
      hdidFreshSlot hgCntGt1 hgCntBound hnoGrow hExec
  subst hdEq
  have hg1_5 : g1 5 = g 5 + 1 := by rw [hg1]; simp [setAt]
  have hg1_40 : g1 40 = g 40 := by rw [hg1]; simp [setAt]
  have hcntLt : (g 5).toNat < (g 5 + 1).toNat := by
    have hle := S.arena.decl_cnt_bound
    have h1 : (1 : UInt32).toNat = 1 := rfl
    rw [UInt32.toNat_add, h1]
    unfold declMaxEntries at hle hgCntBound
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  refine ⟨{
    arena := A1
    validEnv := hValidEnv S.validEnv
    hgInit := by
      rw [hg1_5, hg1_40]
      rcases S.hgInit with h1 | h2
      · exact Or.inl (by omega)
      · exact Or.inr h2
    hclean60 := by
      have h60 := (read32_eq_of_memAgreeOn hmag (c := 60) (by decide) (by decide) (by decide)).symm
      rw [h60, S.hclean60]
    hdidLtCnt := fun slot hs => by
      rw [hg1_40] at hs
      rw [hg1_5]
      rcases hslotPres slot hs with hsame | hnew
      · rw [hsame]; exact Nat.lt_trans (S.hdidLtCnt slot hs) hcntLt
      · rw [hnew]; exact hcntLt
    hAuxDisjExpr := fun e he n ls hde => by
      rw [hA1eV] at he; rw [hA1eD] at hde
      have hlt := S.arena.expr_valid_lt e he
      have hea := exprAddr_toNat e hlt
      have h8n : (8 : UInt32).toNat = 8 := rfl
      have h12n : (12 : UInt32).toNat = 12 := rfl
      have h8eq : (exprAddr e + 8).toNat = (exprAddr e).toNat + 8 := by
        rw [UInt32.toNat_add, hea, h8n]; unfold exprMaxEntries at hlt; exact Nat.mod_eq_of_lt (by omega)
      have h12eq : (exprAddr e + 12).toNat = (exprAddr e).toNat + 12 := by
        rw [UInt32.toNat_add, hea, h12n]; unfold exprMaxEntries at hlt; exact Nat.mod_eq_of_lt (by omega)
      have hr8 : m1.read32 (exprAddr e + 8) = m.read32 (exprAddr e + 8) :=
        (read32_eq_of_memAgreeOn hmag (c := exprAddr e + 8) (by omega) (by unfold exprMaxEntries at hlt; omega) (by unfold exprMaxEntries at hlt; omega)).symm
      have hr12 : m1.read32 (exprAddr e + 12) = m.read32 (exprAddr e + 12) :=
        (read32_eq_of_memAgreeOn hmag (c := exprAddr e + 12) (by omega) (by unfold exprMaxEntries at hlt; omega) (by unfold exprMaxEntries at hlt; omega)).symm
      rw [hr8, hr12]; exact S.hAuxDisjExpr e he n ls hde
    hAuxDisjDecl := fun slot hs => by
      rw [hg1_40] at hs
      dsimp only
      rcases hslotPres slot hs with hsame | hnew
      · rw [hsame]; intro hne
        have hdlt := (S.arena.env_ht_sound slot hs hne).1
        have hneG5 : m.read32 (envHtAddr slot) ≠ g 5 := hdidFreshSlot slot hs
        rw [hdeclOther _ hdlt hneG5 8 (by decide), hdeclOther _ hdlt hneG5 12 (by decide)]
        exact S.hAuxDisjDecl slot hs hne
      · rw [hnew]; intro _
        rw [hnewLpOff, hnewLpLen]
        rcases hlpBuf with h0 | ⟨_, hhi⟩
        · exact Or.inl h0
        · exact Or.inr hhi
  }⟩

/--
  Inductive soundness over any list of accepted F3 declarations starting from
  any valid `F3KernelState m g env`.
-/
theorem execDeclSeqF3_sound
    {envM : ModuleEnv} (hext : ExtendsVerticalEnv envM) (hc : F3Contracts envM)
    {m m' : ByteMem} {g g' : Nat → UInt32} {env env' : VEnv} {ds : List VDecl}
    (S : F3KernelState m g env)
    (hSeq : ExecDeclSeqF3 envM m g env ds m' g' env') :
    env' = ds.reverse ++ env ∧
    Nonempty (F3KernelState m' g' env') ∧
    Spec.ValidEnv env' := by
  induction hSeq with
  | nil =>
    exact ⟨rfl, ⟨S⟩, S.validEnv⟩
  | @cons m m1 m' g g1 g' env env' ds f req d hkind hnameLt hlpBuf hgCntGt1 hgCntBound hnoGrow hWf hExec hRest ih =>
    obtain ⟨S1⟩ := f3KernelState_step hext hc S hkind hnameLt hlpBuf hgCntGt1 hgCntBound hnoGrow hWf hExec
    obtain ⟨henv', hS', hVE'⟩ := ih S1
    refine ⟨?_, hS', hVE'⟩
    rw [henv', List.reverse_cons, List.append_assoc]; rfl

/--
  Establishes `F3KernelState m_init postInitGlobals []` directly from
  `Proofs.InitValid.postKernelInit_arenaValid` (`I0`).
-/
theorem postKernelInit_f3State :
    ∃ m1 m2 m_init : ByteMem,
      initMem.store32 0x0200000C 0x811C9DC5 = some m1 ∧
      m1.store32 0x0500000C 0x9E3779B9 = some m2 ∧
      byteExecRaw kernelEnv 100 Generated.rawBody_write_canaries [] postInitGlobals m2 =
        some ([], postInitGlobals, m_init) ∧
      byteExecRaw kernelEnv 130 Generated.rawBody_check_canaries [] postInitGlobals m_init =
        some ([1], postInitGlobals, m_init) ∧
      Nonempty (F3KernelState m_init postInitGlobals []) := by
  obtain ⟨m1, m2, m_final, hm1, hm2, hwc, ⟨hAV⟩, hcc⟩ := postKernelInit_arenaValid
  -- Identify `m_final = writeCanariesMem Kernel.canaryAddrs m2` via `write_canaries_spec`
  have hm1sz : m1.sizeBytes = Kernel.memSizeBytes := by
    unfold ByteMem.store32 at hm1; split at hm1
    · simpa [initMem] using congrArg ByteMem.sizeBytes (Option.some.inj hm1).symm
    · cases hm1
  have hm2sz : m2.sizeBytes = Kernel.memSizeBytes := by
    unfold ByteMem.store32 at hm2; split at hm2
    · simpa [hm1sz] using congrArg ByteMem.sizeBytes (Option.some.inj hm2).symm
    · cases hm2
  obtain ⟨hwcSpec, _⟩ := Proofs.MemorySafety.write_canaries_spec postInitGlobals m2 (by rw [hm2sz]; exact Nat.le_refl _)
  have hmfEq : m_final = Proofs.MemorySafety.writeCanariesMem Kernel.canaryAddrs m2 := by
    have heq := Option.some.inj (hwc.symm.trans hwcSpec)
    exact (Prod.mk.inj (Prod.mk.inj heq).2).2
  have hcanDisj : ∀ (addrs : List UInt32) (mem : ByteMem) (x : UInt32),
      (∀ c ∈ addrs, c.toNat + 4 ≤ 2 ^ 32 ∧ (c.toNat + 4 ≤ x.toNat ∨ x.toNat < c.toNat)) →
      (Proofs.MemorySafety.writeCanariesMem addrs mem).read8 x = mem.read8 x := by
    intro addrs
    induction addrs with
    | nil => intro _ _ _; rfl
    | cons c rest ih =>
      intro mem x hdisj
      have hc := hdisj c List.mem_cons_self
      rw [Proofs.MemorySafety.writeCanariesMem, List.foldl_cons]
      have hstep := ih (Kernel.write32 mem c Kernel.canaryMagic) x
        (fun c' hc' => hdisj c' (List.mem_cons_of_mem c hc'))
      change (Proofs.MemorySafety.writeCanariesMem rest (Kernel.write32 mem c Kernel.canaryMagic)).read8 x = mem.read8 x
      rw [hstep]
      unfold Kernel.write32
      have hne0 : (x == c) = false := beq_false_of_ne (fun h => by subst h; omega)
      have hne1 : (x == c + 1) = false := beq_false_of_ne (fun h => by
        have h1 : (c + 1).toNat = c.toNat + 1 := by
          rw [UInt32.toNat_add]; have : (1 : UInt32).toNat = 1 := rfl; omega
        have hx := congrArg UInt32.toNat h; omega)
      have hne2 : (x == c + 2) = false := beq_false_of_ne (fun h => by
        have h2 : (c + 2).toNat = c.toNat + 2 := by
          rw [UInt32.toNat_add]; have : (2 : UInt32).toNat = 2 := rfl; omega
        have hx := congrArg UInt32.toNat h; omega)
      have hne3 : (x == c + 3) = false := beq_false_of_ne (fun h => by
        have h3 : (c + 3).toNat = c.toNat + 3 := by
          rw [UInt32.toNat_add]; have : (3 : UInt32).toNat = 3 := rfl; omega
        have hx := congrArg UInt32.toNat h; omega)
      simp [hne0, hne1, hne2, hne3]
  have hzero32 : ∀ a : UInt32,
      a.toNat + 4 ≤ 2 ^ 32 →
      (0x02000010 ≤ a.toNat ∨ a.toNat + 4 ≤ 0x0200000C) →
      (0x05000010 ≤ a.toNat ∨ a.toNat + 4 ≤ 0x0500000C) →
      (∀ c ∈ Kernel.canaryAddrs, c.toNat + 4 ≤ 2 ^ 32 ∧ (c.toNat + 4 ≤ a.toNat ∨ a.toNat + 4 ≤ c.toNat)) →
      m_final.read32 a = 0 := by
    intro a hnw h1 h2 hc
    have hbyte : ∀ k : Nat, k < 4 → m_final.read8 (a + UInt32.ofNat k) = 0 := by
      intro k hk
      have hak : (a + UInt32.ofNat k).toNat = a.toNat + k := by
        rw [UInt32.toNat_add, UInt32.toNat_ofNat']
        have hk32 : k % 2 ^ 32 = k := Nat.mod_eq_of_lt (by omega)
        rw [hk32]; exact Nat.mod_eq_of_lt (by omega)
      rw [hmfEq, hcanDisj Kernel.canaryAddrs m2 (a + UInt32.ofNat k) (fun c hcm => by
        have ⟨hcnw, hcd⟩ := hc c hcm; exact ⟨hcnw, by omega⟩)]
      have ha2 := ByteMem.read8_store32_disjoint (a := a + UInt32.ofNat k) hm2 (by decide) (by
        have h05 : (0x0500000C : UInt32).toNat = 0x0500000C := by decide
        omega)
      have ha1 := ByteMem.read8_store32_disjoint (a := a + UInt32.ofNat k) hm1 (by decide) (by
        have h02 : (0x0200000C : UInt32).toNat = 0x0200000C := by decide
        omega)
      rw [ha2, ha1]; rfl
    have hb0 : m_final.read8 a = 0 := by simpa using hbyte 0 (by omega)
    have hb1 : m_final.read8 (a + 1) = 0 := hbyte 1 (by omega)
    have hb2 : m_final.read8 (a + 2) = 0 := hbyte 2 (by omega)
    have hb3 : m_final.read8 (a + 3) = 0 := hbyte 3 (by omega)
    simp [ByteMem.read32, hb0, hb1, hb2, hb3]
  have hcanRange : ∀ lo hi : Nat,
      Kernel.canaryAddrs.all (fun c => decide (c.toNat + 4 ≤ 2 ^ 32 ∧ (c.toNat + 4 ≤ lo ∨ hi ≤ c.toNat))) = true →
      ∀ c ∈ Kernel.canaryAddrs, c.toNat + 4 ≤ 2 ^ 32 ∧ (c.toNat + 4 ≤ lo ∨ hi ≤ c.toNat) := by
    intro lo hi hall c hc
    rw [List.all_eq_true] at hall
    exact of_decide_eq_true (hall c hc)
  have hclean60 : m_final.read32 60 = 0 :=
    hzero32 60 (by decide) (by decide) (by decide) (fun c hcm => by
      have ⟨h1, h2⟩ := hcanRange 60 64 (by decide) c hcm
      have h60 : (60 : UInt32).toNat = 60 := rfl
      exact ⟨h1, by omega⟩)
  have heht0 : ∀ slot : UInt32, slot.toNat ≤ (postInitGlobals 40).toNat → m_final.read32 (envHtAddr slot) = 0 := by
    intro slot hs
    have hs' : slot.toNat ≤ 0xFFFF := hs
    have ha := envHtAddr_toNat slot (by omega)
    exact hzero32 (envHtAddr slot) (by omega) (by omega) (by omega) (fun c hcm => by
      have ⟨h1, h2⟩ := hcanRange 0x34800000 0x34840000 (by decide) c hcm
      exact ⟨h1, by omega⟩)
  let hAV0 : ArenaValid m_final postInitGlobals [] [] :=
    mkInitArenaValid hAV.mem_size
      rfl rfl rfl rfl rfl rfl
      (by
        rw [hmfEq, hcanDisj Kernel.canaryAddrs m2 0x37400000 (fun c hcm => by
          have ⟨h1, h2⟩ := hcanRange 0x37400000 0x37400001 (by decide) c hcm
          have haddr : (0x37400000 : UInt32).toNat = 0x37400000 := by decide
          exact ⟨h1, by omega⟩)]
        have ha2 := ByteMem.read8_store32_disjoint (a := 0x37400000) hm2 (by decide) (by decide)
        have ha1 := ByteMem.read8_store32_disjoint (a := 0x37400000) hm1 (by decide) (by decide)
        rw [ha2, ha1]; rfl)
      (fun slot hs => by
        have ha := lvlHtAddr_toNat slot (by omega)
        exact hzero32 (lvlHtAddr slot) (by omega) (by omega) (by omega) (fun c hcm => by
          have ⟨h1, h2⟩ := hcanRange 0x06000000 0x06040000 (by decide) c hcm
          exact ⟨h1, by omega⟩))
      (by
        have ha := sortL1Addr_toNat 0 (by decide)
        have h0 : (0 : UInt32).toNat = 0 := rfl
        exact hzero32 (sortL1Addr 0) (by omega) (by omega) (by omega) (fun c hcm => by
          have ⟨h1, h2⟩ := hcanRange 0x35201800 0x35201804 (by decide) c hcm
          exact ⟨h1, by omega⟩))
      (fun slot hs => heht0 slot hs)
  refine ⟨m1, m2, m_final, hm1, hm2, hwc, hcc, ⟨{
    arena := hAV0
    validEnv := Spec.ValidEnv.nil
    hgInit := Or.inr rfl
    hclean60 := hclean60
    hdidLtCnt := fun slot hs => by rw [heht0 slot hs]; decide
    hAuxDisjExpr := fun _ h => by simp [hAV0, mkInitArenaValid] at h
    hAuxDisjDecl := fun slot hs => by dsimp only; rw [heht0 slot hs]; intro h; exact absurd rfl h
  }⟩⟩

/--
  **Flagship Theorem F3-14 (`kernel_init_to_valid_env_f3`) — End-to-End
  Multi-Declaration Kernel Soundness (`Init → AddDecl* → ValidEnv`)**:

  Composes `Proofs.InitValid.postKernelInit_arenaValid` (`I0`) with
  `chk_add_decl_f3_sound` by induction on any list of accepted F3 declarations
  `ds = [d₁, ..., dₙ]`:
  Starting from fresh initialized Wasm32 memory (`initMem` → `Name.anonymous` +
  `Level.zero` + real Wasm32 `$write_canaries` → verified by real Wasm32
  `$check_canaries`), executing the real Wasm32 `$chk_add_decl` acceptance entry
  point on `[d₁, ..., dₙ]` yields:
  1. `env_n = [dₙ, ..., d₁]` (`ds.reverse`),
  2. **`ArenaValid m_n g_n [dₙ, ..., d₁] []`** in the final Wasm32 `ByteMem`, AND
  3. **`Spec.ValidEnv [dₙ, ..., d₁]`**!
-/
theorem kernel_init_to_valid_env_f3
    {envM : ModuleEnv} (hext : ExtendsVerticalEnv envM) (hc : F3Contracts envM) :
    ∃ m1 m2 m_init : ByteMem,
      initMem.store32 0x0200000C 0x811C9DC5 = some m1 ∧
      m1.store32 0x0500000C 0x9E3779B9 = some m2 ∧
      byteExecRaw kernelEnv 100 Generated.rawBody_write_canaries [] postInitGlobals m2 =
        some ([], postInitGlobals, m_init) ∧
      byteExecRaw kernelEnv 130 Generated.rawBody_check_canaries [] postInitGlobals m_init =
        some ([1], postInitGlobals, m_init) ∧
      Nonempty (ArenaValid m_init postInitGlobals [] []) ∧
      (∀ (ds : List VDecl) (m_n : ByteMem) (g_n : Nat → UInt32) (env_n : VEnv),
        ExecDeclSeqF3 envM m_init postInitGlobals [] ds m_n g_n env_n →
        env_n = ds.reverse ∧
        Nonempty (ArenaValid m_n g_n ds.reverse []) ∧
        Spec.ValidEnv ds.reverse) := by
  obtain ⟨m1, m2, m_init, hm1, hm2, hwc, hcc, ⟨S0⟩⟩ := postKernelInit_f3State
  refine ⟨m1, m2, m_init, hm1, hm2, hwc, hcc, ⟨S0.arena⟩, ?_⟩
  intro ds m_n g_n env_n hSeq
  obtain ⟨henv, ⟨Sn⟩, hVE⟩ := execDeclSeqF3_sound hext hc S0 hSeq
  simp only [List.append_nil] at henv
  subst henv
  exact ⟨rfl, ⟨Sn.arena⟩, hVE⟩

end VerticalSoundnessF3
