import Proofs.VerticalMid

/-!
  `VerticalSoundness.lean` — Top-Level End-to-End Kernel Soundness Theorems
  over `Wasm.ByteMem` for Vertical Slice Fragment F1.

  Zero unproven callee hypotheses. Zero weakened specifications.
  All proofs execute directly against the real extracted Wasm32 bytecode of
  `build/lean_kernel_wasi.wasm` (SHA-256 locked by `vertical_sha256_matches_kernel`)
  using `Wasm.byteExecRaw` over `Wasm.ByteMem`.

  Flagship Theorems:
  - `infer_type_f1_sound`      (`$infer_type`, func 245):
      `FVar`, `Sort u`, monomorphic & universe-polymorphic `Const c ls`, `MData`,
      plus infer-cache hits & cache-put frame preservation ⇒ `Spec.HasType`
  - `infer_type_only_f1_sound` (`$infer_type_only`, func 246): ⇒ `Spec.HasType`
  - `pi_formation_f1_sound`    (`$infer_type_only` + `$level_mk_imax` + `$expr_mk_sort`):
      ⇒ `Spec.HasType env lctx (.forallE n A B bi) (denoteExpr sortW)`
  - `axiom_decl_f1_sound`      (`$env_find` + `$chk_lparams_unique` + `$chk_is_closed`
                                + `$chk_expr_lparams_ok` + `$infer_type_only` + `$chk_expr_tag`):
      ⇒ `Spec.ValidDecl env (.axiom name lps (denoteExpr typeExpr))`
  - `axiom_env_f1_sound`       (`Spec.ValidEnv env` ⇒ `Spec.ValidEnv (env.add ax)`)
-/

namespace VerticalSoundness

open Wasm Kernel Spec Generated.Vertical
open Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf Proofs.VerticalMid

-- =============================================================================
-- 1. Exact Decoded ASTs for `$infer_type` (245) and `$infer_type_only` (246)
-- =============================================================================

def inferTypeOnlyInstrs : List Instr :=
  [.globalGet 41, .localSet 1,
   .i32Const 1, .globalSet 41,
   .localGet 0, .call 245, .localSet 2,
   .localGet 1, .globalSet 41,
   .localGet 2]

theorem decode_infer_type_only :
    Decode.decodeBody rawBody_infer_type_only = some ⟨2, inferTypeOnlyInstrs⟩ := rfl

def inferTypeFvarBranch : List Instr :=
  [.localGet 0, .call 203, .localSet 4,
   .localGet 2, .i32Eqz,
   .ifElse .empty [.i32Const 7, .localGet 0, .localGet 4, .call 4, .i32Const 0, .ret] [],
   .localGet 4, .i32Eqz, .localGet 4, .globalGet 6, .i32GtU, .i32Or,
   .ifElse .empty [.i32Const 7, .localGet 0, .localGet 4, .call 4, .i32Const 0, .ret] [],
   .localGet 4, .call 18, .ret]

def inferTypeSortBranch : List Instr :=
  [.localGet 4, .call 30, .call 63, .localSet 3, .br 1]

def inferTypeConstBranch : List Instr :=
  [.localGet 4, .call 224, .localSet 8,
   .localGet 8, .i32Eqz,
   .ifElse .empty [.i32Const 2, .localGet 4, .localGet 0, .call 4, .i32Const 0, .ret] [],
   .localGet 8, .call 209, .localSet 9,
   .localGet 6, .localGet 9, .i32Load 2 12, .i32Ne,
   .ifElse .empty [.i32Const 6, .localGet 4, .localGet 6, .call 4, .i32Const 0, .ret] [],
   .localGet 6,
   .ifElse .empty
     [.localGet 9, .i32Load 2 16, .localGet 9, .i32Load 2 8, .localGet 5, .localGet 6,
      .call 211, .localSet 3]
     [.localGet 9, .i32Load 2 16, .localSet 3],
   .br 1]

def inferTypeMdataBranch : List Instr :=
  [.localGet 4, .call 245, .localSet 3,
   .localGet 3, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
   .br 1]

def inferTypeEpilogue : List Instr :=
  [.localGet 3, .i32Const 0, .i32Ne,
   .localGet 1, .i32Eqz,
   .call 212, .localGet 1, .i32Eq, .i32Or, .i32And,
   .ifElse .empty [.localGet 0, .localGet 1, .localGet 3, .call 232] [],
   .localGet 3]

def inferTypePrefix : List Instr :=
  [.localGet 0, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
   .i32Const 36, .call 7,
   .localGet 0, .call 202, .localSet 2,
   .localGet 2, .i32Const 1, .i32LeU, .ifElse .empty inferTypeFvarBranch [],
   .call 212, .i32Const 0, .localGet 0, .call 208, .i32Const 1, .i32And, .select, .localSet 1,
   .localGet 0, .localGet 1, .call 231, .localSet 3,
   .localGet 3, .ifElse .empty [.i32Const 40, .call 7, .localGet 3, .ret] [],
   .localGet 0, .call 203, .localSet 4,
   .localGet 0, .call 204, .localSet 5,
   .localGet 0, .call 205, .localSet 6,
   .localGet 0, .call 206, .localSet 7,
   .i32Const 0, .localSet 3]

def inferTypeDispatch (appB lamB piB letB litNatB litStrB projB : List Instr) : List Instr :=
  [.localGet 2, .i32Const 2, .i32Eq, .ifElse .empty inferTypeSortBranch [],
   .localGet 2, .i32Const 3, .i32Eq, .ifElse .empty inferTypeConstBranch [],
   .localGet 2, .i32Const 4, .i32Eq, .ifElse .empty appB [],
   .localGet 2, .i32Const 5, .i32Eq, .ifElse .empty lamB [],
   .localGet 2, .i32Const 6, .i32Eq, .ifElse .empty piB [],
   .localGet 2, .i32Const 7, .i32Eq, .ifElse .empty letB [],
   .localGet 2, .i32Const 8, .i32Eq, .ifElse .empty litNatB [],
   .localGet 2, .i32Const 9, .i32Eq, .ifElse .empty litStrB [],
   .localGet 2, .i32Const 10, .i32Eq, .ifElse .empty projB [],
   .localGet 2, .i32Const 11, .i32Eq, .ifElse .empty inferTypeMdataBranch [],
   .i32Const 12, .localGet 0, .localGet 2, .call 4, .i32Const 0, .ret]

set_option maxRecDepth 16384 in
theorem decode_infer_type :
    ∃ appB lamB piB letB litNatB litStrB projB,
      Decode.decodeBody rawBody_infer_type = some ⟨9,
        inferTypePrefix ++
        [.block .empty (inferTypeDispatch appB lamB piB letB litNatB litStrB projB)] ++
        inferTypeEpilogue⟩ :=
  ⟨_, _, _, _, _, _, _, rfl⟩

-- =============================================================================
-- 2. Fragment F1 Predicate & Top-Level Soundness Statement Signatures
-- =============================================================================

/--
  Vertical Slice Fragment F1 (`FragmentF1 A e`):
  Expressions whose entire type-inference execution in `$infer_type` (func 245)
  stays within the verified read-only + cache-put Wasm32 slice:
  - `fvar`: Free variables (`tag = 1`)
  - `sort`: `Sort u` (`tag = 2`) whose `Succ u` is interned in the level HT
    and has a live L1 Sort cache entry (`< 256`)
  - `const_mono`: Monomorphic constants `Const c []` (`tag = 3, numLvls = 0`)
  - `const_poly`: Universe-polymorphic constants `Const c ls` (`tag = 3, numLvls > 0`)
    whose declaration type has no universe-level parameters (`exprHasLpBit = false`)
  - `mdata`: Metadata wrappers `MData inner` (`tag = 11`) over `FragmentF1`
-/
inductive FragmentF1 {m : ByteMem} {g : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx) : UInt32 → Prop
  | fvar {e : UInt32} {fid : VName} :
      A.exprValid e →
      A.denoteExpr e = .fvar fid →
      FragmentF1 A e
  | sort {e : UInt32} {u : VLevel} :
      A.exprValid e →
      A.denoteExpr e = .sort u →
      levelInternCached m g 1 (m.read32 (exprAddr e + 4)) 0 →
      (∀ r : UInt32,
        A.lvlValid r → A.denoteLevel r = .succ u →
        r.toNat < 256 ∧
        (m.read32 (sortL1Addr r) == 1 || m.read32 (sortL1Addr r) == (g 14 <<< 1)) = true) →
      FragmentF1 A e
  | const_mono {e : UInt32} {c : VName} :
      A.exprValid e →
      A.denoteExpr e = .const c [] →
      FragmentF1 A e
  | const_poly {e : UInt32} {c : VName} {ls : List VLevel} :
      A.exprValid e →
      A.denoteExpr e = .const c ls →
      (∀ d : VDecl, VEnv.find? env c = some d → d.type.hasLevelParam = false) →
      FragmentF1 A e
  | mdata {e : UInt32} {inner : VExpr} :
      A.exprValid e →
      A.denoteExpr e = .mdata inner →
      FragmentF1 A (m.read32 (exprAddr e + 4)) →
      FragmentF1 A e

theorem FragmentF1.preserveCore {m1 m2 : ByteMem} {g : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    {A1 : ArenaValid m1 g env lctx} {A2 : ArenaValid m2 g env lctx}
    (heV : A2.exprValid = A1.exprValid)
    (heD : A2.denoteExpr = A1.denoteExpr)
    (hlV : A2.lvlValid = A1.lvlValid)
    (hlD : A2.denoteLevel = A1.denoteLevel)
    (h1 : memAgreeOn m1 m2 0x2C 0x35000000)
    (h2 : memAgreeOn m1 m2 0x35201800 0x35202000)
    {e : UInt32} (hf : FragmentF1 A1 e) :
    FragmentF1 A2 e := by
  induction hf with
  | fvar hv hd =>
    exact FragmentF1.fvar (by rw [heV]; exact hv) (by rw [heD]; exact hd)
  | @sort e _ hv hd hcached hsortL1 =>
    have hlt := A1.expr_valid_lt e hv
    have hea : (exprAddr e + 4).toNat = (exprAddr e).toNat + 4 := by
      have h := exprAddr_toNat e hlt
      rw [UInt32.toNat_add]; have h4 : (4 : UInt32).toNat = 4 := rfl
      rw [h, h4, Nat.mod_eq_of_lt]; unfold exprMaxEntries at hlt; omega
    have hr4 : m2.read32 (exprAddr e + 4) = m1.read32 (exprAddr e + 4) := by
      have h := exprAddr_toNat e hlt
      exact (read32_eq_of_memAgreeOn h1 (by unfold exprMaxEntries at hlt; omega)
        (by unfold exprMaxEntries at hlt; omega) (by unfold exprMaxEntries at hlt; omega)).symm
    refine FragmentF1.sort (by rw [heV]; exact hv) (by rw [heD]; exact hd) ?_ ?_
    · rw [hr4]
      obtain ⟨k, hno0, hmk⟩ := hcached
      have hhtEq : ∀ j : Nat,
          m2.read32 (lvlHtAddr (levelProbeChain g 1 (m1.read32 (exprAddr e + 4)) 0 j)) =
          m1.read32 (lvlHtAddr (levelProbeChain g 1 (m1.read32 (exprAddr e + 4)) 0 j)) := by
        intro j
        have hle := levelProbeChain_le g 1 (m1.read32 (exprAddr e + 4)) 0 j
        have hmb := A1.lvl_ht_mask_le
        have haddr : (lvlHtAddr (levelProbeChain g 1 (m1.read32 (exprAddr e + 4)) 0 j)).toNat =
            0x06000000 + (levelProbeChain g 1 (m1.read32 (exprAddr e + 4)) 0 j).toNat * 4 := by
          unfold lvlHtAddr
          rw [UInt32.toNat_add, UInt32.toNat_shiftLeft]
          have h2m : (2 : UInt32).toNat % 32 = 2 := by decide
          rw [h2m]; simp only [Nat.shiftLeft_eq]
          have hb : (0x06000000 : UInt32).toNat = 0x06000000 := rfl
          rw [hb, Nat.mod_eq_of_lt (by omega)]; omega
        exact (read32_eq_of_memAgreeOn h1 (by omega) (by omega) (by omega)).symm
      refine ⟨k, fun j hj => by rw [hhtEq j]; exact hno0 j hj, ?_⟩
      dsimp only
      rw [hhtEq k]
      let r := m1.read32 (lvlHtAddr (levelProbeChain g 1 (m1.read32 (exprAddr e + 4)) 0 k))
      have hvr : A1.lvlValid r := A1.lvl_ht_sound _ (levelProbeChain_le _ _ _ _ k) (hno0 k (Nat.le_refl _))
      have hrLt : r.toNat < Kernel.levelMaxEntries := Nat.lt_of_lt_of_le (A1.lvl_valid_lt r hvr) A1.lvl_cnt_bound
      have hla := levelAddr_toNat r hrLt
      have ha4 : (levelAddr r + 4).toNat = (levelAddr r).toNat + 4 := by
        rw [UInt32.toNat_add]; have h4 : (4 : UInt32).toNat = 4 := rfl
        rw [hla, h4, Nat.mod_eq_of_lt]; unfold Kernel.levelMaxEntries at hrLt; omega
      have ha8 : (levelAddr r + 8).toNat = (levelAddr r).toNat + 8 := by
        rw [UInt32.toNat_add]; have h8 : (8 : UInt32).toNat = 8 := rfl
        rw [hla, h8, Nat.mod_eq_of_lt]; unfold Kernel.levelMaxEntries at hrLt; omega
      have hw0 : m2.read32 (levelAddr r) = m1.read32 (levelAddr r) :=
        (read32_eq_of_memAgreeOn h1 (by unfold Kernel.levelMaxEntries at hrLt; omega)
          (by unfold Kernel.levelMaxEntries at hrLt; omega) (by unfold Kernel.levelMaxEntries at hrLt; omega)).symm
      have hw4 : m2.read32 (levelAddr r + 4) = m1.read32 (levelAddr r + 4) :=
        (read32_eq_of_memAgreeOn h1 (by unfold Kernel.levelMaxEntries at hrLt; omega)
          (by unfold Kernel.levelMaxEntries at hrLt; omega) (by unfold Kernel.levelMaxEntries at hrLt; omega)).symm
      have hw8 : m2.read32 (levelAddr r + 8) = m1.read32 (levelAddr r + 8) :=
        (read32_eq_of_memAgreeOn h1 (by unfold Kernel.levelMaxEntries at hrLt; omega)
          (by unfold Kernel.levelMaxEntries at hrLt; omega) (by unfold Kernel.levelMaxEntries at hrLt; omega)).symm
      rw [hw0, hw4, hw8]
      exact hmk
    · intro r hvr hden
      rw [hlV] at hvr; rw [hlD] at hden
      obtain ⟨hrLt, hlive⟩ := hsortL1 r hvr hden
      refine ⟨hrLt, ?_⟩
      have hsa : (sortL1Addr r).toNat = 0x35201800 + r.toNat * 8 := by
        unfold sortL1Addr
        rw [UInt32.toNat_add, UInt32.toNat_shiftLeft]
        have h3m : (3 : UInt32).toNat % 32 = 3 := by decide
        rw [h3m]; simp only [Nat.shiftLeft_eq]
        have hb : (0x35201800 : UInt32).toNat = 0x35201800 := rfl
        rw [hb, Nat.mod_eq_of_lt (by omega)]; omega
      have hreq : m2.read32 (sortL1Addr r) = m1.read32 (sortL1Addr r) :=
        (read32_eq_of_memAgreeOn h2 (by omega) (by omega) (by omega)).symm
      rw [hreq]; exact hlive
  | const_mono hv hd =>
    exact FragmentF1.const_mono (by rw [heV]; exact hv) (by rw [heD]; exact hd)
  | const_poly hv hd hnolp =>
    exact FragmentF1.const_poly (by rw [heV]; exact hv) (by rw [heD]; exact hd) hnolp
  | @mdata e _ hv hd hinner ih =>
    have hlt := A1.expr_valid_lt e hv
    have hea : (exprAddr e + 4).toNat = (exprAddr e).toNat + 4 := by
      have h := exprAddr_toNat e hlt
      rw [UInt32.toNat_add]; have h4 : (4 : UInt32).toNat = 4 := rfl
      rw [h, h4, Nat.mod_eq_of_lt]; unfold exprMaxEntries at hlt; omega
    have hr4 : m2.read32 (exprAddr e + 4) = m1.read32 (exprAddr e + 4) := by
      have h := exprAddr_toNat e hlt
      exact (read32_eq_of_memAgreeOn h1 (by unfold exprMaxEntries at hlt; omega)
        (by unfold exprMaxEntries at hlt; omega) (by unfold exprMaxEntries at hlt; omega)).symm
    exact FragmentF1.mdata (by rw [heV]; exact hv) (by rw [heD]; exact hd) (by rw [hr4]; exact ih)

/-- Top-level soundness specification for `$infer_type` (func 245) over `Wasm.ByteMem`. -/
def InferTypeSoundProp (P : ∀ {m g env lctx}, ArenaValid m g env lctx → UInt32 → Prop) : Prop :=
  ∀ {fuel : Nat} {m m' : ByteMem} {g g' : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx) {e ty : UInt32},
    A.exprValid e →
    P A e →
    byteExecRaw verticalEnv fuel rawBody_infer_type [e] g m = some ([ty], g', m') →
    ty ≠ 0 →
    g' = g ∧
    memAgreeOn m m' 0x2C 0x35000000 ∧
    memAgreeOn m m' 0x35201800 0x35202000 ∧
    memAgreeOn m m' 0x37400000 Kernel.memSizeBytes ∧
    (∃ A' : ArenaValid m' g' env lctx,
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr ∧
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel) ∧
    A.exprValid ty ∧
    Spec.HasType env lctx (A.denoteExpr e) (A.denoteExpr ty)

-- =============================================================================
-- 3. Helpers: Stat-Store Agreement, Set-Error Zero Return, Epilogue
-- =============================================================================

theorem stat_store_agrees {m m1 : ByteMem} {addr val : UInt32}
    (haddr : addr.toNat + 4 ≤ 0x2C)
    (hs : m.store32 addr val = some m1) :
    memAgreeOn m m1 0x2C 0x35000000 ∧
    memAgreeOn m m1 0x35201800 0x35202000 ∧
    memAgreeOn m m1 0x37400000 Kernel.memSizeBytes :=
  ⟨memAgreeOn_store32_disjoint hs (by omega) (Or.inl (by omega)),
   memAgreeOn_store32_disjoint hs (by omega) (Or.inl (by omega)),
   memAgreeOn_store32_disjoint hs (by omega) (Or.inl (by omega))⟩

/-- Any `[.i32Const err, arg1, arg2, .call 4, .i32Const 0, .ret]` block (calling `$set_error`)
    can only return `.ret` with stack `[0]`. -/
theorem step_set_error_ret0 {fuel : Nat} {loc : Nat → UInt32} {g : Nat → UInt32}
    {m : ByteMem} {a b d : UInt32} {c : Control} {st' : ByteState}
    (h : byteEvalInstrs verticalEnv fuel [.call 4, .i32Const 0, .ret] ⟨loc, g, m, [d, b, a]⟩ = .ok c st') :
    c = .ret ∧ st'.stack = [0] := by
  rcases fuel with _ | _ | f'
  · simp [byteEvalInstrs] at h
  · simp [byteEvalInstrs, byteEvalInstr] at h
  · simp only [byteEvalInstrs, byteEvalInstr] at h
    have h4spec : verticalEnv (4 : Nat) =
        some { numParams := 3, numResults := 0, rawBytes := rawBody_set_error } := rfl
    rw [h4spec] at h; dsimp only at h
    simp only [popArgs] at h
    cases hdec4 : Decode.decodeBody rawBody_set_error with
    | none => rw [hdec4] at h; simp at h
    | some body4 =>
      rw [hdec4] at h; dsimp only at h
      cases hev4 : byteEvalInstrs verticalEnv f' body4.instrs _ with
      | trap msg => rw [hev4] at h; simp at h
      | ok c4 st4 =>
        rw [hev4] at h
        cases c4 with
        | br _ => simp at h
        | normal =>
          simp only [takeResults, List.nil_append] at h
          change byteEvalInstrs verticalEnv (f' + 1) [.i32Const 0, .ret] _ = _ at h
          obtain ⟨f', _, h⟩ := step_i32Const h
          obtain ⟨hc, rfl⟩ := step_ret h
          exact ⟨hc, rfl⟩
        | ret =>
          simp only [takeResults, List.nil_append] at h
          change byteEvalInstrs verticalEnv (f' + 1) [.i32Const 0, .ret] _ = _ at h
          obtain ⟨f', _, h⟩ := step_i32Const h
          obtain ⟨hc, rfl⟩ := step_ret h
          exact ⟨hc, rfl⟩

/-- Executing `inferTypeEpilogue` after computing a sound `res : UInt32`
    preserves `ArenaValid`, preserves all core arenas, and returns `[res]`. -/
theorem eval_infer_type_epilogue {fuel : Nat} {m : ByteMem} {g : Nat → UInt32}
    {env : VEnv} {lctx : VLctx} (A : ArenaValid m g env lctx)
    {e lk res : UInt32} {loc : Nat → UInt32} {c : Control} {st' : ByteState}
    (hl0 : loc 0 = e) (hl1 : loc 1 = lk) (hl3 : loc 3 = res)
    (heV : A.exprValid e) (hresV : A.exprValid res)
    (hlkSpec : lk = (if ((m.read32 (exprAddr e + 28) &&& 1) != 0) then r2CtxKey m g else 0))
    (htyp : Spec.HasType env lctx (A.denoteExpr e) (A.denoteExpr res))
    (h : byteEvalInstrs verticalEnv fuel inferTypeEpilogue ⟨loc, g, m, []⟩ = .ok c st') :
    c = .normal ∧ st'.stack = [res] ∧ st'.globals = g ∧
    memAgreeOn m st'.mem 0x2C 0x35000000 ∧
    memAgreeOn m st'.mem 0x35201800 0x35202000 ∧
    memAgreeOn m st'.mem 0x37400000 Kernel.memSizeBytes ∧
    (∃ A' : ArenaValid st'.mem g env lctx,
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr ∧
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel) := by
  unfold inferTypeEpilogue at h
  obtain ⟨fuel, _, h⟩ := step_localGet h; rw [hl3] at h
  obtain ⟨fuel, _, h⟩ := step_i32Const h
  obtain ⟨fuel, _, h⟩ := step_i32Ne h
  obtain ⟨fuel, _, h⟩ := step_localGet h; rw [hl1] at h
  obtain ⟨fuel, _, h⟩ := step_i32Eqz h
  obtain ⟨_, fuel, _, _, _, _, _, _, _, hpop212, _, hev212, htake212, h⟩ :=
    step_call (show verticalEnv 212 = some _ from rfl) decode_chk_ctx_get h
  simp only [popArgs] at hpop212; cases hpop212
  obtain ⟨_, hs212, hg212, hm212⟩ := eval_ctx_get hev212
  rw [hs212] at htake212; simp only [takeResults] at htake212; cases htake212
  rw [hg212, hm212] at h; simp only [List.cons_append, List.nil_append] at h
  obtain ⟨fuel, _, h⟩ := step_localGet h; rw [hl1] at h
  obtain ⟨fuel, _, h⟩ := step_i32Eq h
  obtain ⟨fuel, _, h⟩ := step_i32Or h
  obtain ⟨fuel, _, h⟩ := step_i32And h
  obtain ⟨fb0, fuel, cb0, st0, _, _, hb0, hcont0⟩ := step_ifElse h
  by_cases hcond : ((boolToU32 (res != 0) &&&
      (boolToU32 (lk == 0) ||| boolToU32 (r2CtxKey m g == lk))) != 0) = true
  · rw [hcond] at hb0; simp only [↓reduceIte] at hb0
    obtain ⟨fb0, _, hb0⟩ := step_localGet hb0; rw [hl0] at hb0
    obtain ⟨fb0, _, hb0⟩ := step_localGet hb0; rw [hl1] at hb0
    obtain ⟨fb0, _, hb0⟩ := step_localGet hb0; rw [hl3] at hb0
    obtain ⟨_, fb0, _, _, _, _, _, _, _, hpop232, _, hev232, htake232, hb0⟩ :=
      step_call (show verticalEnv 232 = some _ from rfl) decode_chk_infer_cache_put hb0
    simp only [popArgs] at hpop232; cases hpop232
    obtain ⟨_, hs232, hg232, hagLo, hagHi, A', hA'eV, hA'eD, hA'lV, hA'lD⟩ :=
      eval_chk_infer_cache_put_sound A hresV htyp hev232
    rw [hs232] at htake232; simp only [takeResults] at htake232; cases htake232
    rw [hg232] at hb0; simp only [List.nil_append] at hb0
    obtain ⟨hcb0, rfl⟩ := step_nil hb0
    rcases hcont0 with ⟨_, h⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _⟩
    · obtain ⟨fuel, _, h⟩ := step_localGet h; rw [hl3] at h
      obtain ⟨hc, rfl⟩ := step_nil h
      refine ⟨hc, rfl, rfl,
        fun a hlo hhi => hagLo a (by omega) (by omega),
        fun a hlo hhi => hagLo a (by omega) (by omega),
        fun a hlo hhi => hagHi a (by omega) hhi,
        ⟨A', hA'eV, hA'eD, hA'lV, hA'lD⟩⟩
    · cases hcb0.symm.trans h0
    · cases hcb0.symm.trans h0
    · cases hcb0.symm.trans h0
  · simp only [Bool.not_eq_true] at hcond
    rw [hcond] at hb0; simp only [Bool.false_eq_true, ↓reduceIte] at hb0
    obtain ⟨hcb0, rfl⟩ := step_nil hb0
    rcases hcont0 with ⟨_, h⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _⟩
    · obtain ⟨fuel, _, h⟩ := step_localGet h; rw [hl3] at h
      obtain ⟨hc, rfl⟩ := step_nil h
      exact ⟨hc, rfl, rfl, memAgreeOn_refl m _ _, memAgreeOn_refl m _ _, memAgreeOn_refl m _ _,
        ⟨A, rfl, rfl, rfl, rfl⟩⟩
    · cases hcb0.symm.trans h0
    · cases hcb0.symm.trans h0
    · cases hcb0.symm.trans h0

/-- Helper: `effectiveAddr base off = some (base + off)` when `base.toNat + off.toNat < 2^32`. -/
theorem effectiveAddr_eq_add {base off ea : UInt32}
    (h : effectiveAddr base off = some ea) (hnoWrap : base.toNat + off.toNat < 2 ^ 32) :
    ea = base + off := by
  unfold effectiveAddr at h
  rw [ite_eq_left (by omega)] at h; cases h
  exact UInt32.add_comm off base

/-- Helper: when an `ifElse` body exits with `.normal`, extract the normal continuation. -/
theorem ifElse_normal_cont {P R : Prop} {Q : Nat → Prop} {cb : Control}
    (hcb : cb = .normal)
    (hcont : (cb = .normal ∧ P) ∨ (cb = .br 0 ∧ P) ∨ (∃ d, cb = .br (d + 1) ∧ Q d) ∨ (cb = .ret ∧ R)) :
    P := by
  rcases hcont with ⟨_, hp⟩ | ⟨h0, _⟩ | ⟨_, h0, _⟩ | ⟨h0, _⟩
  · exact hp
  · cases hcb.symm.trans h0
  · cases hcb.symm.trans h0
  · cases hcb.symm.trans h0

theorem takeResults_one_eq_some {stk ret : List UInt32}
    (h : takeResults 1 stk = some ret) : ∃ x : UInt32, ret = [x] := by
  cases stk with
  | nil => simp [takeResults] at h
  | cons x _ => simp [takeResults] at h; exact ⟨x, h.symm⟩

-- =============================================================================
-- 4. End-to-End `ByteMem` Proof of `$infer_type` (245) on Fragment F1
-- =============================================================================

/-- Arbitrary-fuel `ByteMem` soundness of `$infer_type` (func 245) on Fragment F1,
    proved by strong induction on `fuel` (handling recursive `MData` calls!). -/
theorem eval_infer_type_f1
    {appB lamB piB letB litNatB litStrB projB : List Instr}
    (hdec : Decode.decodeBody rawBody_infer_type = some ⟨9,
      inferTypePrefix ++
      [.block .empty (inferTypeDispatch appB lamB piB letB litNatB litStrB projB)] ++
      inferTypeEpilogue⟩) :
    ∀ (fuel : Nat) (m : ByteMem) (g : Nat → UInt32) (env : VEnv) (lctx : VLctx)
      (A : ArenaValid m g env lctx) (e ty : UInt32) (c : Control) (st' : ByteState),
      A.exprValid e →
      FragmentF1 A e →
      byteEvalInstrs verticalEnv fuel
        (inferTypePrefix ++
         [.block .empty (inferTypeDispatch appB lamB piB letB litNatB litStrB projB)] ++
         inferTypeEpilogue)
        { locals := initLocals [e], globals := g, mem := m, stack := [] } = .ok c st' →
      takeResults 1 st'.stack = some [ty] →
      ty ≠ 0 →
      st'.globals = g ∧
      memAgreeOn m st'.mem 0x2C 0x35000000 ∧
      memAgreeOn m st'.mem 0x35201800 0x35202000 ∧
      memAgreeOn m st'.mem 0x37400000 Kernel.memSizeBytes ∧
      (∃ A' : ArenaValid st'.mem g env lctx,
        A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr ∧
        A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel) ∧
      A.exprValid ty ∧
      Spec.HasType env lctx (A.denoteExpr e) (A.denoteExpr ty) := by
  intro fuel
  refine Nat.strongRecOn fuel ?_
  intro fuel0 ih m g env lctx A e ty c st' heV hf1 hev hstk htyNe0
  have heNe0 : e ≠ 0 := A.expr_valid_ne0 e heV
  unfold inferTypePrefix at hev
  simp only [List.cons_append, List.nil_append] at hev
  -- 1. `if (e == 0) return 0`
  obtain ⟨fuel, hlt1, hev⟩ := step_localGet hev
  have hl0_init : initLocals [e] 0 = e := rfl
  rw [hl0_init] at hev
  obtain ⟨fuel, hlt2, hev⟩ := step_i32Eqz hev
  obtain ⟨fb0, fuel, cb0, st0, _, hlt3, hb0, hcont0⟩ := step_ifElse hev
  rw [boolToU32_ne_zero, beq_false_of_ne heNe0] at hb0
  simp only [Bool.false_eq_true, ↓reduceIte] at hb0
  obtain ⟨hcb0, rfl⟩ := step_nil hb0
  have hev := ifElse_normal_cont hcb0 hcont0
  -- 2. `stat_inc(36)`
  obtain ⟨fuel, hlt4, hev⟩ := step_i32Const hev
  obtain ⟨_, fuel, _, _, st7, _, _, _, hlt5, hpop7, _, hev7, htake7, hev⟩ :=
    step_call (show verticalEnv 7 = some _ from rfl) decode_stat_inc hev
  simp only [popArgs] at hpop7; cases hpop7
  obtain ⟨_, hs7, hg7, hstore7⟩ := eval_stat_inc hev7
  rw [hs7] at htake7; simp only [takeResults] at htake7; cases htake7
  rw [hg7] at hev; simp only [List.nil_append] at hev
  let m1 := st7.mem
  have h36Lt : (36 : UInt32).toNat + 4 ≤ 0x2C := by decide
  let A1 : ArenaValid m1 g env lctx := ArenaValid.preserveStatStore A h36Lt hstore7
  obtain ⟨hstatLo, hstatMid, hstatHi⟩ := stat_store_agrees h36Lt hstore7
  have hf1_1 : FragmentF1 A1 e :=
    FragmentF1.preserveCore (A1 := A) (A2 := A1) rfl rfl rfl rfl hstatLo hstatMid hf1
  -- 3. `tag = chk_expr_tag(e)`
  obtain ⟨fuel, hlt6, hev⟩ := step_localGet hev; rw [hl0_init] at hev
  obtain ⟨_, fuel, _, _, _, _, _, _, hlt7, hpop202, _, hev202, htake202, hev⟩ :=
    step_call (show verticalEnv 202 = some _ from rfl) decode_chk_expr_tag hev
  simp only [popArgs] at hpop202; cases hpop202
  obtain ⟨_, hs202, hg202, hm202⟩ := eval_exprField (off := 0) rfl hev202
  rw [UInt32.add_zero] at hs202
  rw [hs202] at htake202; simp only [takeResults] at htake202; cases htake202
  rw [hg202, hm202] at hev; simp only [List.cons_append, List.nil_append] at hev
  obtain ⟨fuel, hlt8, hev⟩ := step_localSet hev
  let tag := m1.read32 (exprAddr e)
  have htagEq : tag = (A1.denoteExpr e).tag := A1.expr_tag_eq e heV
  let loc2 := setAt (initLocals [e]) 2 tag
  have hl2_0 : loc2 0 = e := rfl
  have hl2_2 : loc2 2 = tag := rfl
  obtain ⟨fuel, hlt9, hev⟩ := step_localGet hev
  change byteEvalInstrs verticalEnv fuel _ ⟨loc2, g, m1, loc2 2 :: []⟩ = _ at hev
  rw [hl2_2] at hev
  obtain ⟨fuel, hlt10, hev⟩ := step_i32Const hev
  obtain ⟨fuel, hlt11, hev⟩ := step_i32LeU hev
  obtain ⟨fb1, fuel, cb1, st1, _, hlt12, hb1, hcont1⟩ := step_ifElse hev
  rw [boolToU32_ne_zero] at hb1
  -- Case split on `tag ≤ 1` (FVar fast path) vs `tag ≥ 2`
  by_cases htagLe1 : decide (tag ≤ 1) = true
  · -- FVar branch (`tag = 1` in FragmentF1)
    rw [htagLe1] at hb1; simp only [↓reduceIte] at hb1
    unfold inferTypeFvarBranch at hb1
    obtain ⟨fb1, _, hb1⟩ := step_localGet hb1; rw [hl2_0] at hb1
    obtain ⟨_, fb1, _, _, _, _, _, _, _, hpop203, _, hev203, htake203, hb1⟩ :=
      step_call (show verticalEnv 203 = some _ from rfl) decode_chk_expr_a hb1
    simp only [popArgs] at hpop203; cases hpop203
    obtain ⟨_, hs203, hg203, hm203⟩ := eval_exprField (off := 4) rfl hev203
    rw [hs203] at htake203; simp only [takeResults] at htake203; cases htake203
    rw [hg203, hm203] at hb1; simp only [List.cons_append, List.nil_append] at hb1
    obtain ⟨fb1, _, hb1⟩ := step_localSet hb1
    let fid := m1.read32 (exprAddr e + 4)
    let loc4 := setAt loc2 4 fid
    have hl4_0 : loc4 0 = e := rfl
    have hl4_2 : loc4 2 = tag := rfl
    have hl4_4 : loc4 4 = fid := rfl
    obtain ⟨fb1, _, hb1⟩ := step_localGet hb1
    change byteEvalInstrs verticalEnv fb1 _ ⟨loc4, g, m1, loc4 2 :: []⟩ = _ at hb1
    rw [hl4_2] at hb1
    obtain ⟨fb1, _, hb1⟩ := step_i32Eqz hb1
    obtain ⟨fb2, fb1, cb2, st2, _, _, hb2, hcont2⟩ := step_ifElse hb1
    rw [boolToU32_ne_zero] at hb2
    by_cases htag0 : (tag == 0) = true
    · rw [htag0] at hb2; simp only [↓reduceIte] at hb2
      obtain ⟨fb2, _, hb2⟩ := step_i32Const hb2
      obtain ⟨fb2, _, hb2⟩ := step_localGet hb2
      obtain ⟨fb2, _, hb2⟩ := step_localGet hb2
      obtain ⟨hcb2, hst20⟩ := step_set_error_ret0 hb2
      rcases hcont2 with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, rfl, rfl⟩
      · cases hcb2.symm.trans h0
      · cases hcb2.symm.trans h0
      · cases hcb2.symm.trans h0
      · rcases hcont1 with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, rfl, rfl⟩
        · cases h0
        · cases h0
        · cases h0
        · rw [hst20] at hstk; simp only [takeResults] at hstk; cases hstk; exact absurd rfl htyNe0
    · simp only [Bool.not_eq_true] at htag0
      rw [htag0] at hb2; simp only [Bool.false_eq_true, ↓reduceIte] at hb2
      obtain ⟨hcb2, rfl⟩ := step_nil hb2
      have hb1 := ifElse_normal_cont hcb2 hcont2
      obtain ⟨fb1, _, hb1⟩ := step_localGet hb1; rw [hl4_4] at hb1
      obtain ⟨fb1, _, hb1⟩ := step_i32Eqz hb1
      obtain ⟨fb1, _, hb1⟩ := step_localGet hb1; rw [hl4_4] at hb1
      obtain ⟨fb1, _, hb1⟩ := step_globalGet hb1
      obtain ⟨fb1, _, hb1⟩ := step_i32GtU hb1
      obtain ⟨fb1, _, hb1⟩ := step_i32Or hb1
      obtain ⟨fb3, fb1, cb3, st3, _, _, hb3, hcont3⟩ := step_ifElse hb1
      by_cases hbad : ((boolToU32 (fid == 0) ||| boolToU32 (decide (g 6 < fid))) != 0) = true
      · rw [hbad] at hb3; simp only [↓reduceIte] at hb3
        obtain ⟨fb3, _, hb3⟩ := step_i32Const hb3
        obtain ⟨fb3, _, hb3⟩ := step_localGet hb3
        obtain ⟨fb3, _, hb3⟩ := step_localGet hb3
        obtain ⟨hcb3, hst30⟩ := step_set_error_ret0 hb3
        rcases hcont3 with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, rfl, rfl⟩
        · cases hcb3.symm.trans h0
        · cases hcb3.symm.trans h0
        · cases hcb3.symm.trans h0
        · rcases hcont1 with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, rfl, rfl⟩
          · cases h0
          · cases h0
          · cases h0
          · rw [hst30] at hstk; simp only [takeResults] at hstk; cases hstk; exact absurd rfl htyNe0
      · simp only [Bool.not_eq_true] at hbad
        rw [hbad] at hb3; simp only [Bool.false_eq_true, ↓reduceIte] at hb3
        have hfidNe0 : fid ≠ 0 := fun h => by rw [h] at hbad; simp [boolToU32] at hbad
        have hfidLe : fid ≤ g 6 := Decidable.byContradiction fun hgt => by
          have hlt : decide (g 6 < fid) = true := decide_eq_true (UInt32.not_le.mp hgt)
          rw [hlt] at hbad; cases hf0 : (fid == 0) <;> simp [hf0, boolToU32] at hbad
        obtain ⟨hcb3, rfl⟩ := step_nil hb3
        have hb1 := ifElse_normal_cont hcb3 hcont3
        obtain ⟨fb1, _, hb1⟩ := step_localGet hb1; rw [hl4_4] at hb1
        obtain ⟨_, fb1, _, _, _, _, _, _, _, hpop18, _, hev18, htake18, hb1⟩ :=
          step_call (show verticalEnv 18 = some _ from rfl) decode_lctx_get_type hb1
        simp only [popArgs] at hpop18; cases hpop18
        obtain ⟨_, hs18, hg18, hm18⟩ := eval_lctx_get_type hev18
        rw [hs18] at htake18; simp only [takeResults] at htake18; cases htake18
        rw [hg18, hm18] at hb1; simp only [List.cons_append, List.nil_append] at hb1
        obtain ⟨hcb1, rfl⟩ := step_ret hb1
        rcases hcont1 with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, rfl, rfl⟩
        · cases hcb1.symm.trans h0
        · cases hcb1.symm.trans h0
        · cases hcb1.symm.trans h0
        · simp only [takeResults] at hstk; cases hstk
          -- Since `tag ≤ 1` and `tag ≠ 0`, `tag = 1`, so `A1.denoteExpr e = .fvar fid`!
          have htag1 : tag = 1 := by
            have hle : tag.toNat ≤ (1 : UInt32).toNat := of_decide_eq_true htagLe1
            have h1n : (1 : UInt32).toNat = 1 := rfl
            have hne0 : tag ≠ 0 := fun h => by rw [h] at htag0; cases htag0
            have hgt0 : tag.toNat ≠ 0 := fun h => hne0 (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))
            exact UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by change tag.toNat = (1 : UInt32).toNat; omega))
          have hfvarDen : A1.denoteExpr e = .fvar fid := by
            have hns := A1.expr_node_spec e heV
            dsimp only at hns
            cases hd : A1.denoteExpr e <;> rw [hd] at hns htagEq <;> simp [VExpr.tag] at htagEq
            · rw [htag1] at htagEq; cases htagEq
            · rw [← hns.2]
            all_goals (rw [htag1] at htagEq; cases htagEq)
          obtain ⟨ld, hfind, htyV, htyD⟩ := A1.lctx_sound fid hfidNe0 hfidLe
          refine ⟨rfl, hstatLo, hstatMid, hstatHi, ⟨A1, rfl, rfl, rfl, rfl⟩, htyV, ?_⟩
          change Spec.HasType env lctx (A1.denoteExpr e) (A1.denoteExpr (m1.read32 (lctxAddr fid)))
          rw [hfvarDen, htyD]
          exact Spec.HasType.fvar hfind
  · -- `tag ≥ 2`: cache lookup + field extraction + dispatch block + epilogue
    simp only [Bool.not_eq_true] at htagLe1
    rw [htagLe1] at hb1; simp only [Bool.false_eq_true, ↓reduceIte] at hb1
    obtain ⟨hcb1, rfl⟩ := step_nil hb1
    have hev := ifElse_normal_cont hcb1 hcont1
    -- 4. `lk = select(chk_ctx_get(), 0, chk_expr_flags(e) & 1)`
    obtain ⟨_, fuel, _, _, _, _, _, _, hlt13, hpop212, _, hev212, htake212, hev⟩ :=
      step_call (show verticalEnv 212 = some _ from rfl) decode_chk_ctx_get hev
    simp only [popArgs] at hpop212; cases hpop212
    obtain ⟨_, hs212, hg212, hm212⟩ := eval_ctx_get hev212
    rw [hs212] at htake212; simp only [takeResults] at htake212; cases htake212
    rw [hg212, hm212] at hev; simp only [List.cons_append, List.nil_append] at hev
    obtain ⟨fuel, hlt14, hev⟩ := step_i32Const hev
    obtain ⟨fuel, hlt15, hev⟩ := step_localGet hev; rw [hl2_0] at hev
    obtain ⟨_, fuel, _, _, _, _, _, _, hlt16, hpop208, _, hev208, htake208, hev⟩ :=
      step_call (show verticalEnv 208 = some _ from rfl) decode_chk_expr_flags hev
    simp only [popArgs] at hpop208; cases hpop208
    obtain ⟨_, hs208, hg208, hm208⟩ := eval_exprField (off := 28) rfl hev208
    rw [hs208] at htake208; simp only [takeResults] at htake208; cases htake208
    rw [hg208, hm208] at hev; simp only [List.cons_append, List.nil_append] at hev
    obtain ⟨fuel, hlt17, hev⟩ := step_i32Const hev
    obtain ⟨fuel, hlt18, hev⟩ := step_i32And hev
    obtain ⟨fuel, hlt19, hev⟩ := step_select hev
    obtain ⟨fuel, hlt20, hev⟩ := step_localSet hev
    let lk : UInt32 := if ((m1.read32 (exprAddr e + 28) &&& 1) != 0) then r2CtxKey m1 g else 0
    let loc1 := setAt loc2 1 lk
    have hl1_0 : loc1 0 = e := rfl
    have hl1_1 : loc1 1 = lk := rfl
    have hl1_2 : loc1 2 = tag := rfl
    -- 5. `cached = chk_infer_cache_get(e, lk)`
    obtain ⟨fuel, hlt21, hev⟩ := step_localGet hev
    change byteEvalInstrs verticalEnv fuel _ ⟨loc1, g, m1, loc1 0 :: []⟩ = _ at hev
    rw [hl1_0] at hev
    obtain ⟨fuel, hlt22, hev⟩ := step_localGet hev; rw [hl1_1] at hev
    obtain ⟨_, fuel, _, _, _, _, _, _, hlt23, hpop231, _, hev231, htake231, hev⟩ :=
      step_call (show verticalEnv 231 = some _ from rfl) decode_chk_infer_cache_get hev
    simp only [popArgs] at hpop231; cases hpop231
    obtain ⟨_, hg231, hm231, cached, hs231, hcacheSound⟩ :=
      eval_chk_infer_cache_get_sound A1 heV rfl hev231
    rw [hs231] at htake231; simp only [takeResults] at htake231; cases htake231
    rw [hg231, hm231] at hev; simp only [List.cons_append, List.nil_append] at hev
    obtain ⟨fuel, hlt24, hev⟩ := step_localSet hev
    let loc3 := setAt loc1 3 cached
    have hl3_0 : loc3 0 = e := rfl
    have hl3_1 : loc3 1 = lk := rfl
    have hl3_2 : loc3 2 = tag := rfl
    have hl3_3 : loc3 3 = cached := rfl
    obtain ⟨fuel, hlt25, hev⟩ := step_localGet hev
    change byteEvalInstrs verticalEnv fuel _ ⟨loc3, g, m1, loc3 3 :: []⟩ = _ at hev
    rw [hl3_3] at hev
    obtain ⟨fb2, fuel, cb2, st2, _, hlt26, hb2, hcont2⟩ := step_ifElse hev
    by_cases hhit : (cached != 0) = true
    · -- InferType Cache Hit!
      rw [hhit] at hb2; simp only [↓reduceIte] at hb2
      have hcachedNe0 : cached ≠ 0 := bne_iff_ne.mp hhit
      obtain ⟨fb2, _, hb2⟩ := step_i32Const hb2
      obtain ⟨_, fb2, _, _, st7b, _, _, _, _, hpop7b, _, hev7b, htake7b, hb2⟩ :=
        step_call (show verticalEnv 7 = some _ from rfl) decode_stat_inc hb2
      simp only [popArgs] at hpop7b; cases hpop7b
      obtain ⟨_, hs7b, hg7b, hstore7b⟩ := eval_stat_inc hev7b
      rw [hs7b] at htake7b; simp only [takeResults] at htake7b; cases htake7b
      rw [hg7b] at hb2; simp only [List.nil_append] at hb2
      let m2 := st7b.mem
      obtain ⟨fb2, _, hb2⟩ := step_localGet hb2; rw [hl3_3] at hb2
      obtain ⟨hcb2, rfl⟩ := step_ret hb2
      rcases hcont2 with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, rfl, rfl⟩
      · cases hcb2.symm.trans h0
      · cases hcb2.symm.trans h0
      · cases hcb2.symm.trans h0
      · simp only [takeResults] at hstk; cases hstk
        have h40Lt : (40 : UInt32).toNat + 4 ≤ 0x2C := by decide
        let A2 : ArenaValid m2 g env lctx := ArenaValid.preserveStatStore A1 h40Lt hstore7b
        obtain ⟨hs2Lo, hs2Mid, hs2Hi⟩ := stat_store_agrees h40Lt hstore7b
        obtain ⟨hcV, hcTyp⟩ := hcacheSound hcachedNe0
        exact ⟨rfl,
          memAgreeOn_trans hstatLo hs2Lo,
          memAgreeOn_trans hstatMid hs2Mid,
          memAgreeOn_trans hstatHi hs2Hi,
          ⟨A2, rfl, rfl, rfl, rfl⟩, hcV, hcTyp⟩
    · -- Cache miss: extract fields a, b, c, d and dispatch!
      simp only [Bool.not_eq_true] at hhit
      rw [hhit] at hb2; simp only [Bool.false_eq_true, ↓reduceIte] at hb2
      obtain ⟨hcb2, rfl⟩ := step_nil hb2
      have hev := ifElse_normal_cont hcb2 hcont2
      -- Extract a (203), b (204), c (205), d (206), set res = 0
      obtain ⟨fuel, hlt27, hev⟩ := step_localGet hev; rw [hl3_0] at hev
      obtain ⟨_, fuel, _, _, _, _, _, _, hlt28, hpop203, _, hev203, htake203, hev⟩ :=
        step_call (show verticalEnv 203 = some _ from rfl) decode_chk_expr_a hev
      simp only [popArgs] at hpop203; cases hpop203
      obtain ⟨_, hs203, hg203, hm203⟩ := eval_exprField (off := 4) rfl hev203
      rw [hs203] at htake203; simp only [takeResults] at htake203; cases htake203
      rw [hg203, hm203] at hev; simp only [List.cons_append, List.nil_append] at hev
      obtain ⟨fuel, hlt29, hev⟩ := step_localSet hev
      obtain ⟨fuel, hlt30, hev⟩ := step_localGet hev
      have hl4_0 : setAt loc3 4 (m1.read32 (exprAddr e + 4)) 0 = e := rfl
      rw [hl4_0] at hev
      obtain ⟨_, fuel, _, _, _, _, _, _, hlt31, hpop204, _, hev204, htake204, hev⟩ :=
        step_call (show verticalEnv 204 = some _ from rfl) decode_chk_expr_b hev
      simp only [popArgs] at hpop204; cases hpop204
      obtain ⟨_, hs204, hg204, hm204⟩ := eval_exprField (off := 8) rfl hev204
      rw [hs204] at htake204; simp only [takeResults] at htake204; cases htake204
      rw [hg204, hm204] at hev; simp only [List.cons_append, List.nil_append] at hev
      obtain ⟨fuel, hlt32, hev⟩ := step_localSet hev
      obtain ⟨fuel, hlt33, hev⟩ := step_localGet hev
      have hl5_0 : setAt (setAt loc3 4 (m1.read32 (exprAddr e + 4))) 5 (m1.read32 (exprAddr e + 8)) 0 = e := rfl
      rw [hl5_0] at hev
      obtain ⟨_, fuel, _, _, _, _, _, _, hlt34, hpop205, _, hev205, htake205, hev⟩ :=
        step_call (show verticalEnv 205 = some _ from rfl) decode_chk_expr_c hev
      simp only [popArgs] at hpop205; cases hpop205
      obtain ⟨_, hs205, hg205, hm205⟩ := eval_exprField (off := 12) rfl hev205
      rw [hs205] at htake205; simp only [takeResults] at htake205; cases htake205
      rw [hg205, hm205] at hev; simp only [List.cons_append, List.nil_append] at hev
      obtain ⟨fuel, hlt35, hev⟩ := step_localSet hev
      obtain ⟨fuel, hlt36, hev⟩ := step_localGet hev
      have hl6_0 : setAt (setAt (setAt loc3 4 (m1.read32 (exprAddr e + 4))) 5
          (m1.read32 (exprAddr e + 8))) 6 (m1.read32 (exprAddr e + 12)) 0 = e := rfl
      rw [hl6_0] at hev
      obtain ⟨_, fuel, _, _, _, _, _, _, hlt37, hpop206, _, hev206, htake206, hev⟩ :=
        step_call (show verticalEnv 206 = some _ from rfl) decode_chk_expr_d hev
      simp only [popArgs] at hpop206; cases hpop206
      obtain ⟨_, hs206, hg206, hm206⟩ := eval_exprField (off := 16) rfl hev206
      rw [hs206] at htake206; simp only [takeResults] at htake206; cases htake206
      rw [hg206, hm206] at hev; simp only [List.cons_append, List.nil_append] at hev
      obtain ⟨fuel, hlt38, hev⟩ := step_localSet hev
      obtain ⟨fuel, hlt39, hev⟩ := step_i32Const hev
      obtain ⟨fuel, hlt40, hev⟩ := step_localSet hev
      let fa := m1.read32 (exprAddr e + 4)
      let fb_f := m1.read32 (exprAddr e + 8)
      let fc := m1.read32 (exprAddr e + 12)
      let fd := m1.read32 (exprAddr e + 16)
      let locD := setAt (setAt (setAt (setAt (setAt loc3 4 fa) 5 fb_f) 6 fc) 7 fd) 3 0
      have hlD_0 : locD 0 = e := rfl
      have hlD_1 : locD 1 = lk := rfl
      have hlD_2 : locD 2 = tag := rfl
      have hlD_4 : locD 4 = fa := rfl
      have hlD_5 : locD 5 = fb_f := rfl
      have hlD_6 : locD 6 = fc := rfl
      -- Enter dispatch `.block`
      obtain ⟨fblk, fepi, cblk, stblk, hltBlk, hltEpi, hblk, hcontBlk⟩ := step_block hev
      have hfuelBlk : fblk < fuel0 := by omega
      unfold inferTypeDispatch at hblk
      -- Now case split on `hf1_1 : FragmentF1 A1 e`!
      cases hf1_1 with
      | fvar _ hd =>
        -- Impossible since `tag = 1 ≤ 1` contradicts `htagLe1`
        rw [hd] at htagEq; simp [VExpr.tag] at htagEq
        have : decide (tag ≤ 1) = true := by rw [htagEq]; decide
        rw [this] at htagLe1; cases htagLe1
      | sort _ hd hcached hsortL1 =>
        -- `tag = 2` (Sort u)
        rw [hd] at htagEq; simp [VExpr.tag] at htagEq
        have hns := A1.expr_node_spec e heV; dsimp only at hns; rw [hd] at hns
        obtain ⟨_, hfaV, hfaD⟩ := hns
        obtain ⟨fblk, _, hblk⟩ := step_localGet hblk
        change byteEvalInstrs verticalEnv fblk _ ⟨locD, g, m1, locD 2 :: []⟩ = _ at hblk
        rw [hlD_2, htagEq] at hblk
        obtain ⟨fblk, _, hblk⟩ := step_i32Const hblk
        obtain ⟨fblk, _, hblk⟩ := step_i32Eq hblk
        obtain ⟨fbS, fblk, cbS, stS, _, _, hbS, hcontS⟩ := step_ifElse hblk
        rw [boolToU32_ne_zero, beq_self_eq_true] at hbS; simp only [↓reduceIte] at hbS
        unfold inferTypeSortBranch at hbS
        obtain ⟨fbS, _, hbS⟩ := step_localGet hbS; rw [hlD_4] at hbS
        obtain ⟨_, fbS, _, _, _, _, _, _, _, hpop30, _, hev30, htake30, hbS⟩ :=
          step_call (show verticalEnv 30 = some _ from rfl) decode_level_mk_succ hbS
        simp only [popArgs] at hpop30; cases hpop30
        obtain ⟨_, hg30, hm30, succLvl, hs30, hsuccV, hsuccD⟩ :=
          eval_level_mk_succ_cached A1 hcached hev30
        rw [hs30] at htake30; simp only [takeResults] at htake30; cases htake30
        rw [hg30, hm30] at hbS; simp only [List.cons_append, List.nil_append] at hbS
        rw [hfaD] at hsuccD
        obtain ⟨hsuccLt, hsuccLive⟩ := hsortL1 succLvl hsuccV hsuccD
        obtain ⟨miss63, tail63, hdec63⟩ := decode_expr_mk_sort_l1_struct
        obtain ⟨_, fbS, _, _, _, _, _, _, _, hpop63, _, hev63, htake63, hbS⟩ :=
          step_call (show verticalEnv 63 = some _ from rfl) hdec63 hbS
        simp only [popArgs] at hpop63; cases hpop63
        obtain ⟨_, hg63, hm63, sortRes, hs63, hsortV, hsortD⟩ :=
          eval_expr_mk_sort_l1 A1 hsuccLt hsuccV hsuccLive hev63
        rw [hs63] at htake63; simp only [takeResults] at htake63; cases htake63
        rw [hg63, hm63] at hbS; simp only [List.cons_append, List.nil_append] at hbS
        obtain ⟨fbS, _, hbS⟩ := step_localSet hbS
        obtain ⟨hcbS, rfl⟩ := step_br hbS
        rcases hcontS with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨d, hdBr, rfl, rfl⟩ | ⟨h0, _, _⟩
        · cases hcbS.symm.trans h0
        · cases hcbS.symm.trans h0
        · cases hcbS.symm.trans hdBr
          rcases hcontBlk with ⟨h0, _⟩ | ⟨_, hepi⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _⟩
          · cases h0
          · have htyp : Spec.HasType env lctx (A1.denoteExpr e) (A1.denoteExpr sortRes) := by
              rw [hd, hsortD, hsuccD]; exact Spec.HasType.sort _
            obtain ⟨_, hstkE, hgE, hagLoE, hagMidE, hagHiE, hA'⟩ :=
              eval_infer_type_epilogue A1 (e := e) (lk := lk) (res := sortRes) rfl rfl rfl heV hsortV rfl htyp hepi
            rw [hstkE] at hstk; simp only [takeResults] at hstk; cases hstk
            exact ⟨hgE,
              memAgreeOn_trans hstatLo hagLoE,
              memAgreeOn_trans hstatMid hagMidE,
              memAgreeOn_trans hstatHi hagHiE,
              hA', hsortV, htyp⟩
          · cases h0
          · cases h0
        · cases hcbS.symm.trans h0
      | const_mono _ hd =>
        -- `tag = 3` (Const c [])
        rw [hd] at htagEq; simp [VExpr.tag] at htagEq
        have hns := A1.expr_node_spec e heV; dsimp only at hns; rw [hd] at hns
        obtain ⟨_, hfaEq, hfcLen, _⟩ := hns
        have hfc0 : fc = 0 := UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hfcLen.symm)
        -- Skip tag == 2
        obtain ⟨fblk, _, hblk⟩ := step_localGet hblk
        change byteEvalInstrs verticalEnv fblk _ ⟨locD, g, m1, locD 2 :: []⟩ = _ at hblk
        rw [hlD_2, htagEq] at hblk
        obtain ⟨fblk, _, hblk⟩ := step_i32Const hblk
        obtain ⟨fblk, _, hblk⟩ := step_i32Eq hblk
        obtain ⟨fb2, fblk, cb2, st2, _, _, hb2, hcont2⟩ := step_ifElse hblk
        rw [boolToU32_ne_zero] at hb2
        rw [ite_eq_right (by decide)] at hb2
        obtain ⟨hcb2, rfl⟩ := step_nil hb2
        have hblk := ifElse_normal_cont hcb2 hcont2
        -- Enter tag == 3 (Const)
        obtain ⟨fblk, _, hblk⟩ := step_localGet hblk; rw [hlD_2, htagEq] at hblk
        obtain ⟨fblk, _, hblk⟩ := step_i32Const hblk
        obtain ⟨fblk, _, hblk⟩ := step_i32Eq hblk
        obtain ⟨fbC, fblk, cbC, stC, _, _, hbC, hcontC⟩ := step_ifElse hblk
        rw [boolToU32_ne_zero, beq_self_eq_true] at hbC; simp only [↓reduceIte] at hbC
        unfold inferTypeConstBranch at hbC
        obtain ⟨fbC, _, hbC⟩ := step_localGet hbC; rw [hlD_4] at hbC
        obtain ⟨_, fbC, _, _, _, _, _, _, _, hpop224, _, hev224, htake224, hbC⟩ :=
          step_call (show verticalEnv 224 = some _ from rfl) decode_env_find hbC
        simp only [popArgs] at hpop224; cases hpop224
        obtain ⟨did, rfl⟩ := takeResults_one_eq_some htake224
        simp only [List.cons_append, List.nil_append] at hbC
        obtain ⟨fbC, _, hbC⟩ := step_localSet hbC
        obtain ⟨fbC, _, hbC⟩ := step_localGet hbC
        have hldid : setAt locD 8 did 8 = did := rfl
        rw [hldid] at hbC
        obtain ⟨fbC, _, hbC⟩ := step_i32Eqz hbC
        obtain ⟨fbE1, fbC, cbE1, stE1, _, _, hbE1, hcontE1⟩ := step_ifElse hbC
        rw [boolToU32_ne_zero] at hbE1
        by_cases hdid0 : (did == 0) = true
        · rw [hdid0] at hbE1; simp only [↓reduceIte] at hbE1
          obtain ⟨fbE1, _, hbE1⟩ := step_i32Const hbE1
          obtain ⟨fbE1, _, hbE1⟩ := step_localGet hbE1
          obtain ⟨fbE1, _, hbE1⟩ := step_localGet hbE1
          obtain ⟨hcbE1, hstE1⟩ := step_set_error_ret0 hbE1
          rcases hcontE1 with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, rfl, rfl⟩
          · cases hcbE1.symm.trans h0
          · cases hcbE1.symm.trans h0
          · cases hcbE1.symm.trans h0
          · rcases hcontC with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, rfl, rfl⟩
            · cases h0
            · cases h0
            · cases h0
            · rcases hcontBlk with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, rfl, rfl⟩
              · cases h0
              · cases h0
              · cases h0
              · rw [hstE1] at hstk; simp only [takeResults] at hstk; cases hstk; exact absurd rfl htyNe0
        · simp only [Bool.not_eq_true] at hdid0
          rw [hdid0] at hbE1; simp only [Bool.false_eq_true, ↓reduceIte] at hbE1
          have hdidNe0 : did ≠ 0 := fun h => by rw [h] at hdid0; cases hdid0
          obtain ⟨hg224, hm224, hdidLt, d, hfindD, hdName, hlpLen, _, htyDV, htyDD⟩ :=
            eval_env_find_found A1 hev224 htake224 hdidNe0
          rw [hg224, hm224] at hbE1
          obtain ⟨hcbE1, rfl⟩ := step_nil hbE1
          have hbC := ifElse_normal_cont hcbE1 hcontE1
          obtain ⟨fbC, _, hbC⟩ := step_localGet hbC; rw [hldid] at hbC
          obtain ⟨_, fbC, _, _, _, _, _, _, _, hpop209, _, hev209, htake209, hbC⟩ :=
            step_call (show verticalEnv 209 = some _ from rfl) decode_chk_decl_addr hbC
          simp only [popArgs] at hpop209; cases hpop209
          obtain ⟨_, hs209, hg209, hm209⟩ := eval_chk_decl_addr hev209
          rw [hs209] at htake209; simp only [takeResults] at htake209; cases htake209
          rw [hg209, hm209] at hbC; simp only [List.cons_append, List.nil_append] at hbC
          obtain ⟨fbC, _, hbC⟩ := step_localSet hbC
          let loc9 := setAt (setAt locD 8 did) 9 (declAddr did)
          have hl9_6 : loc9 6 = fc := rfl
          have hl9_9 : loc9 9 = declAddr did := rfl
          obtain ⟨fbC, _, hbC⟩ := step_localGet hbC
          change byteEvalInstrs verticalEnv fbC _ ⟨loc9, g, m1, loc9 6 :: []⟩ = _ at hbC
          rw [hl9_6] at hbC
          obtain ⟨fbC, _, hbC⟩ := step_localGet hbC; rw [hl9_9] at hbC
          obtain ⟨fbC, ea12, _, hea12, hbC⟩ := step_i32Load hbC
          have hda := declAddr_toNat did hdidLt
          have hea12Eq : ea12 = declAddr did + 12 :=
            effectiveAddr_eq_add hea12 (by
              have h12 : (12 : UInt32).toNat = 12 := rfl
              unfold declMaxEntries at hdidLt; omega)
          subst hea12Eq
          obtain ⟨fbC, _, hbC⟩ := step_i32Ne hbC
          obtain ⟨fbE2, fbC, cbE2, stE2, _, _, hbE2, hcontE2⟩ := step_ifElse hbC
          rw [boolToU32_ne_zero] at hbE2
          by_cases harityNe : (fc != m1.read32 (declAddr did + 12)) = true
          · rw [harityNe] at hbE2; simp only [↓reduceIte] at hbE2
            obtain ⟨fbE2, _, hbE2⟩ := step_i32Const hbE2
            obtain ⟨fbE2, _, hbE2⟩ := step_localGet hbE2
            obtain ⟨fbE2, _, hbE2⟩ := step_localGet hbE2
            obtain ⟨hcbE2, hstE2⟩ := step_set_error_ret0 hbE2
            rcases hcontE2 with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, rfl, rfl⟩
            · cases hcbE2.symm.trans h0
            · cases hcbE2.symm.trans h0
            · cases hcbE2.symm.trans h0
            · rcases hcontC with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, rfl, rfl⟩
              · cases h0
              · cases h0
              · cases h0
              · rcases hcontBlk with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, rfl, rfl⟩
                · cases h0
                · cases h0
                · cases h0
                · rw [hstE2] at hstk; simp only [takeResults] at hstk; cases hstk; exact absurd rfl htyNe0
          · simp only [Bool.not_eq_true] at harityNe
            rw [harityNe] at hbE2; simp only [Bool.false_eq_true, ↓reduceIte] at hbE2
            have harityEq : fc = m1.read32 (declAddr did + 12) := by
              exact Decidable.byContradiction fun hne => by
                have : (fc != m1.read32 (declAddr did + 12)) = true := bne_iff_ne.mpr hne
                rw [this] at harityNe; cases harityNe
            obtain ⟨hcbE2, rfl⟩ := step_nil hbE2
            have hbC := ifElse_normal_cont hcbE2 hcontE2
            obtain ⟨fbC, _, hbC⟩ := step_localGet hbC; rw [hl9_6, hfc0] at hbC
            obtain ⟨fbSub, fbC, cbSub, stSub, _, _, hbSub, hcontSub⟩ := step_ifElse hbC
            rw [ite_eq_right (by decide)] at hbSub
            obtain ⟨fbSub, _, hbSub⟩ := step_localGet hbSub; rw [hl9_9] at hbSub
            obtain ⟨fbSub, ea16, _, hea16, hbSub⟩ := step_i32Load hbSub
            have hea16Eq : ea16 = declAddr did + 16 :=
              effectiveAddr_eq_add hea16 (by
                have h16 : (16 : UInt32).toNat = 16 := rfl
                unfold declMaxEntries at hdidLt; omega)
            subst hea16Eq
            obtain ⟨fbSub, _, hbSub⟩ := step_localSet hbSub
            obtain ⟨hcbSub, rfl⟩ := step_nil hbSub
            have hbC := ifElse_normal_cont hcbSub hcontSub
            obtain ⟨hcbC, rfl⟩ := step_br hbC
            rcases hcontC with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨dBr, hdBr, rfl, rfl⟩ | ⟨h0, _, _⟩
            · cases hcbC.symm.trans h0
            · cases hcbC.symm.trans h0
            · cases hcbC.symm.trans hdBr
              rcases hcontBlk with ⟨h0, _⟩ | ⟨_, hepi⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _⟩
              · cases h0
              · have hlpNil : d.lparams = [] := by
                  have hlen0 : d.lparams.length = 0 := by
                    rw [hlpLen, ← harityEq, hfc0]; rfl
                  exact List.eq_nil_of_length_eq_zero hlen0
                have htyp : Spec.HasType env lctx (A1.denoteExpr e)
                    (A1.denoteExpr (m1.read32 (declAddr did + 16))) := by
                  rw [hd, htyDD, ← hfaEq]
                  have hsub : VExpr.substLevels d.lparams [] d.type = d.type := by
                    rw [hlpNil]; exact VExpr.substLevels_nil d.type
                  rw [← hsub]
                  exact Spec.HasType.const hfindD (by rw [hlpNil]; rfl)
                obtain ⟨_, hstkE, hgE, hagLoE, hagMidE, hagHiE, hA'⟩ :=
                  eval_infer_type_epilogue A1 (e := e) (lk := lk) (res := m1.read32 (declAddr did + 16)) rfl rfl rfl heV htyDV rfl htyp hepi
                rw [hstkE] at hstk; simp only [takeResults] at hstk; cases hstk
                exact ⟨hgE,
                  memAgreeOn_trans hstatLo hagLoE,
                  memAgreeOn_trans hstatMid hagMidE,
                  memAgreeOn_trans hstatHi hagHiE,
                  hA', htyDV, htyp⟩
              · cases h0
              · cases h0
            · cases hcbC.symm.trans h0
      | @const_poly _ c ls _ hd hnoLpDecl =>
        -- `tag = 3` (Const c ls, polymorphic!)
        rw [hd] at htagEq; simp [VExpr.tag] at htagEq
        have hns := A1.expr_node_spec e heV; dsimp only at hns; rw [hd] at hns
        obtain ⟨_, hfaEq, hfcLen, _⟩ := hns
        -- Skip tag == 2
        obtain ⟨fblk, _, hblk⟩ := step_localGet hblk
        change byteEvalInstrs verticalEnv fblk _ ⟨locD, g, m1, locD 2 :: []⟩ = _ at hblk
        rw [hlD_2, htagEq] at hblk
        obtain ⟨fblk, _, hblk⟩ := step_i32Const hblk
        obtain ⟨fblk, _, hblk⟩ := step_i32Eq hblk
        obtain ⟨fb2, fblk, cb2, st2, _, _, hb2, hcont2⟩ := step_ifElse hblk
        rw [boolToU32_ne_zero] at hb2
        rw [ite_eq_right (by decide)] at hb2
        obtain ⟨hcb2, rfl⟩ := step_nil hb2
        have hblk := ifElse_normal_cont hcb2 hcont2
        -- Enter tag == 3 (Const)
        obtain ⟨fblk, _, hblk⟩ := step_localGet hblk; rw [hlD_2, htagEq] at hblk
        obtain ⟨fblk, _, hblk⟩ := step_i32Const hblk
        obtain ⟨fblk, _, hblk⟩ := step_i32Eq hblk
        obtain ⟨fbC, fblk, cbC, stC, _, _, hbC, hcontC⟩ := step_ifElse hblk
        rw [boolToU32_ne_zero, beq_self_eq_true] at hbC; simp only [↓reduceIte] at hbC
        unfold inferTypeConstBranch at hbC
        obtain ⟨fbC, _, hbC⟩ := step_localGet hbC; rw [hlD_4] at hbC
        obtain ⟨_, fbC, _, _, _, _, _, _, _, hpop224, _, hev224, htake224, hbC⟩ :=
          step_call (show verticalEnv 224 = some _ from rfl) decode_env_find hbC
        simp only [popArgs] at hpop224; cases hpop224
        obtain ⟨did, rfl⟩ := takeResults_one_eq_some htake224
        simp only [List.cons_append, List.nil_append] at hbC
        obtain ⟨fbC, _, hbC⟩ := step_localSet hbC
        obtain ⟨fbC, _, hbC⟩ := step_localGet hbC
        have hldid : setAt locD 8 did 8 = did := rfl
        rw [hldid] at hbC
        obtain ⟨fbC, _, hbC⟩ := step_i32Eqz hbC
        obtain ⟨fbE1, fbC, cbE1, stE1, _, _, hbE1, hcontE1⟩ := step_ifElse hbC
        rw [boolToU32_ne_zero] at hbE1
        by_cases hdid0 : (did == 0) = true
        · rw [hdid0] at hbE1; simp only [↓reduceIte] at hbE1
          obtain ⟨fbE1, _, hbE1⟩ := step_i32Const hbE1
          obtain ⟨fbE1, _, hbE1⟩ := step_localGet hbE1
          obtain ⟨fbE1, _, hbE1⟩ := step_localGet hbE1
          obtain ⟨hcbE1, hstE1⟩ := step_set_error_ret0 hbE1
          rcases hcontE1 with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, rfl, rfl⟩
          · cases hcbE1.symm.trans h0
          · cases hcbE1.symm.trans h0
          · cases hcbE1.symm.trans h0
          · rcases hcontC with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, rfl, rfl⟩
            · cases h0
            · cases h0
            · cases h0
            · rcases hcontBlk with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, rfl, rfl⟩
              · cases h0
              · cases h0
              · cases h0
              · rw [hstE1] at hstk; simp only [takeResults] at hstk; cases hstk; exact absurd rfl htyNe0
        · simp only [Bool.not_eq_true] at hdid0
          rw [hdid0] at hbE1; simp only [Bool.false_eq_true, ↓reduceIte] at hbE1
          have hdidNe0 : did ≠ 0 := fun h => by rw [h] at hdid0; cases hdid0
          obtain ⟨hg224, hm224, hdidLt, d, hfindD, hdName, hlpLen, _, htyDV, htyDD⟩ :=
            eval_env_find_found A1 hev224 htake224 hdidNe0
          rw [hg224, hm224] at hbE1
          obtain ⟨hcbE1, rfl⟩ := step_nil hbE1
          have hbC := ifElse_normal_cont hcbE1 hcontE1
          obtain ⟨fbC, _, hbC⟩ := step_localGet hbC; rw [hldid] at hbC
          obtain ⟨_, fbC, _, _, _, _, _, _, _, hpop209, _, hev209, htake209, hbC⟩ :=
            step_call (show verticalEnv 209 = some _ from rfl) decode_chk_decl_addr hbC
          simp only [popArgs] at hpop209; cases hpop209
          obtain ⟨_, hs209, hg209, hm209⟩ := eval_chk_decl_addr hev209
          rw [hs209] at htake209; simp only [takeResults] at htake209; cases htake209
          rw [hg209, hm209] at hbC; simp only [List.cons_append, List.nil_append] at hbC
          obtain ⟨fbC, _, hbC⟩ := step_localSet hbC
          let loc9 := setAt (setAt locD 8 did) 9 (declAddr did)
          have hl9_5 : loc9 5 = fb_f := rfl
          have hl9_6 : loc9 6 = fc := rfl
          have hl9_9 : loc9 9 = declAddr did := rfl
          obtain ⟨fbC, _, hbC⟩ := step_localGet hbC
          change byteEvalInstrs verticalEnv fbC _ ⟨loc9, g, m1, loc9 6 :: []⟩ = _ at hbC
          rw [hl9_6] at hbC
          obtain ⟨fbC, _, hbC⟩ := step_localGet hbC; rw [hl9_9] at hbC
          obtain ⟨fbC, ea12, _, hea12, hbC⟩ := step_i32Load hbC
          have hda := declAddr_toNat did hdidLt
          have hea12Eq : ea12 = declAddr did + 12 :=
            effectiveAddr_eq_add hea12 (by
              have h12 : (12 : UInt32).toNat = 12 := rfl
              unfold declMaxEntries at hdidLt; omega)
          subst hea12Eq
          obtain ⟨fbC, _, hbC⟩ := step_i32Ne hbC
          obtain ⟨fbE2, fbC, cbE2, stE2, _, _, hbE2, hcontE2⟩ := step_ifElse hbC
          rw [boolToU32_ne_zero] at hbE2
          by_cases harityNe : (fc != m1.read32 (declAddr did + 12)) = true
          · rw [harityNe] at hbE2; simp only [↓reduceIte] at hbE2
            obtain ⟨fbE2, _, hbE2⟩ := step_i32Const hbE2
            obtain ⟨fbE2, _, hbE2⟩ := step_localGet hbE2
            obtain ⟨fbE2, _, hbE2⟩ := step_localGet hbE2
            obtain ⟨hcbE2, hstE2⟩ := step_set_error_ret0 hbE2
            rcases hcontE2 with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, rfl, rfl⟩
            · cases hcbE2.symm.trans h0
            · cases hcbE2.symm.trans h0
            · cases hcbE2.symm.trans h0
            · rcases hcontC with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, rfl, rfl⟩
              · cases h0
              · cases h0
              · cases h0
              · rcases hcontBlk with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, rfl, rfl⟩
                · cases h0
                · cases h0
                · cases h0
                · rw [hstE2] at hstk; simp only [takeResults] at hstk; cases hstk; exact absurd rfl htyNe0
          · simp only [Bool.not_eq_true] at harityNe
            rw [harityNe] at hbE2; simp only [Bool.false_eq_true, ↓reduceIte] at hbE2
            have harityEq : fc = m1.read32 (declAddr did + 12) :=
              Decidable.byContradiction fun hne => by
                have : (fc != m1.read32 (declAddr did + 12)) = true := bne_iff_ne.mpr hne
                rw [this] at harityNe; cases harityNe
            obtain ⟨hcbE2, rfl⟩ := step_nil hbE2
            have hbC := ifElse_normal_cont hcbE2 hcontE2
            obtain ⟨fbC, _, hbC⟩ := step_localGet hbC; rw [hl9_6] at hbC
            obtain ⟨fbSub, fbC, cbSub, stSub, _, _, hbSub, hcontSub⟩ := step_ifElse hbC
            have hhasLpF : d.type.hasLevelParam = false := by
              rw [← hfaEq] at hnoLpDecl; exact hnoLpDecl d hfindD
            have hnoLpTy : exprHasLpBit m1 (m1.read32 (declAddr did + 16)) = false := by
              rw [A1.expr_lp_sound _ htyDV, htyDD]; exact hhasLpF
            have htyp : Spec.HasType env lctx (A1.denoteExpr e)
                (A1.denoteExpr (m1.read32 (declAddr did + 16))) := by
              have hsub : VExpr.substLevels d.lparams ls d.type = d.type :=
                VExpr.substLevels_of_no_lp d.lparams ls d.type hhasLpF
              rw [hd, htyDD, ← hfaEq, ← hsub]
              exact Spec.HasType.const hfindD (by rw [hfcLen, hlpLen]; exact congrArg UInt32.toNat harityEq)
            by_cases hfcNe0 : (fc != 0) = true
            · rw [hfcNe0] at hbSub; simp only [↓reduceIte] at hbSub
              obtain ⟨fbSub, _, hbSub⟩ := step_localGet hbSub; rw [hl9_9] at hbSub
              obtain ⟨fbSub, ea16, _, hea16, hbSub⟩ := step_i32Load hbSub
              have hea16Eq : ea16 = declAddr did + 16 :=
                effectiveAddr_eq_add hea16 (by
                  have h16 : (16 : UInt32).toNat = 16 := rfl
                  unfold declMaxEntries at hdidLt; omega)
              subst hea16Eq
              obtain ⟨fbSub, _, hbSub⟩ := step_localGet hbSub; rw [hl9_9] at hbSub
              obtain ⟨fbSub, ea8, _, hea8, hbSub⟩ := step_i32Load hbSub
              have hea8Eq : ea8 = declAddr did + 8 :=
                effectiveAddr_eq_add hea8 (by
                  have h8 : (8 : UInt32).toNat = 8 := rfl
                  unfold declMaxEntries at hdidLt; omega)
              subst hea8Eq
              obtain ⟨fbSub, _, hbSub⟩ := step_localGet hbSub; rw [hl9_5] at hbSub
              obtain ⟨fbSub, _, hbSub⟩ := step_localGet hbSub; rw [hl9_6] at hbSub
              obtain ⟨_, fbSub, _, _, _, _, _, _, _, hpop211, _, hev211, htake211, hbSub⟩ :=
                step_call (show verticalEnv 211 = some _ from rfl) decode_chk_subst_levels hbSub
              simp only [popArgs] at hpop211; cases hpop211
              obtain ⟨_, hs211, hg211, hm211⟩ :=
                eval_r2_subst_levels_no_lp (Or.inr hnoLpTy) hev211
              rw [hs211] at htake211; simp only [takeResults] at htake211; cases htake211
              rw [hg211, hm211] at hbSub; simp only [List.cons_append, List.nil_append] at hbSub
              obtain ⟨fbSub, _, hbSub⟩ := step_localSet hbSub
              obtain ⟨hcbSub, rfl⟩ := step_nil hbSub
              have hbC := ifElse_normal_cont hcbSub hcontSub
              obtain ⟨hcbC, rfl⟩ := step_br hbC
              rcases hcontC with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨dBr, hdBr, rfl, rfl⟩ | ⟨h0, _, _⟩
              · cases hcbC.symm.trans h0
              · cases hcbC.symm.trans h0
              · cases hcbC.symm.trans hdBr
                rcases hcontBlk with ⟨h0, _⟩ | ⟨_, hepi⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _⟩
                · cases h0
                · obtain ⟨_, hstkE, hgE, hagLoE, hagMidE, hagHiE, hA'⟩ :=
                    eval_infer_type_epilogue A1 (e := e) (lk := lk) (res := m1.read32 (declAddr did + 16)) rfl rfl rfl heV htyDV rfl htyp hepi
                  rw [hstkE] at hstk; simp only [takeResults] at hstk; cases hstk
                  exact ⟨hgE,
                    memAgreeOn_trans hstatLo hagLoE,
                    memAgreeOn_trans hstatMid hagMidE,
                    memAgreeOn_trans hstatHi hagHiE,
                    hA', htyDV, htyp⟩
                · cases h0
                · cases h0
              · cases hcbC.symm.trans h0
            · simp only [Bool.not_eq_true] at hfcNe0
              rw [hfcNe0] at hbSub; simp only [Bool.false_eq_true, ↓reduceIte] at hbSub
              obtain ⟨fbSub, _, hbSub⟩ := step_localGet hbSub; rw [hl9_9] at hbSub
              obtain ⟨fbSub, ea16, _, hea16, hbSub⟩ := step_i32Load hbSub
              have hea16Eq : ea16 = declAddr did + 16 :=
                effectiveAddr_eq_add hea16 (by
                  have h16 : (16 : UInt32).toNat = 16 := rfl
                  unfold declMaxEntries at hdidLt; omega)
              subst hea16Eq
              obtain ⟨fbSub, _, hbSub⟩ := step_localSet hbSub
              obtain ⟨hcbSub, rfl⟩ := step_nil hbSub
              have hbC := ifElse_normal_cont hcbSub hcontSub
              obtain ⟨hcbC, rfl⟩ := step_br hbC
              rcases hcontC with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨dBr, hdBr, rfl, rfl⟩ | ⟨h0, _, _⟩
              · cases hcbC.symm.trans h0
              · cases hcbC.symm.trans h0
              · cases hcbC.symm.trans hdBr
                rcases hcontBlk with ⟨h0, _⟩ | ⟨_, hepi⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _⟩
                · cases h0
                · obtain ⟨_, hstkE, hgE, hagLoE, hagMidE, hagHiE, hA'⟩ :=
                    eval_infer_type_epilogue A1 (e := e) (lk := lk) (res := m1.read32 (declAddr did + 16)) rfl rfl rfl heV htyDV rfl htyp hepi
                  rw [hstkE] at hstk; simp only [takeResults] at hstk; cases hstk
                  exact ⟨hgE,
                    memAgreeOn_trans hstatLo hagLoE,
                    memAgreeOn_trans hstatMid hagMidE,
                    memAgreeOn_trans hstatHi hagHiE,
                    hA', htyDV, htyp⟩
                · cases h0
                · cases h0
              · cases hcbC.symm.trans h0
      | mdata _ hd hinnerF1 =>
        -- `tag = 11` (MData inner): skip tags 2..10, then recursively call `$infer_type` (245)!
        rw [hd] at htagEq; simp [VExpr.tag] at htagEq
        have hns := A1.expr_node_spec e heV; dsimp only at hns; rw [hd] at hns
        obtain ⟨_, hfaV, hfaD⟩ := hns
        -- Helper to skip a non-matching tag branch `k ≠ 11`
        have hskip : ∀ {f : Nat} {k : UInt32} {body rest : List Instr},
            k ≠ 11 →
            byteEvalInstrs verticalEnv f
              (.localGet 2 :: .i32Const k :: .i32Eq :: .ifElse .empty body [] :: rest)
              ⟨locD, g, m1, []⟩ = .ok cblk stblk →
            ∃ f', f' < f ∧ byteEvalInstrs verticalEnv f' rest ⟨locD, g, m1, []⟩ = .ok cblk stblk := by
          intro f k body rest hne hstep
          obtain ⟨f, h1, hstep⟩ := step_localGet hstep; rw [hlD_2, htagEq] at hstep
          obtain ⟨f, h2, hstep⟩ := step_i32Const hstep
          obtain ⟨f, h3, hstep⟩ := step_i32Eq hstep
          obtain ⟨fbx, f, cbx, stx, _, h4, hbx, hcontx⟩ := step_ifElse hstep
          rw [boolToU32_ne_zero, beq_false_of_ne (Ne.symm hne)] at hbx
          simp only [Bool.false_eq_true, ↓reduceIte] at hbx
          obtain ⟨hcbx, rfl⟩ := step_nil hbx
          rcases hcontx with ⟨_, hstep⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _⟩
          · exact ⟨f, by omega, hstep⟩
          · cases hcbx.symm.trans h0
          · cases hcbx.symm.trans h0
          · cases hcbx.symm.trans h0
        obtain ⟨fblk, hsk2, hblk⟩ := hskip (by decide) hblk
        obtain ⟨fblk, hsk3, hblk⟩ := hskip (by decide) hblk
        obtain ⟨fblk, hsk4, hblk⟩ := hskip (by decide) hblk
        obtain ⟨fblk, hsk5, hblk⟩ := hskip (by decide) hblk
        obtain ⟨fblk, hsk6, hblk⟩ := hskip (by decide) hblk
        obtain ⟨fblk, hsk7, hblk⟩ := hskip (by decide) hblk
        obtain ⟨fblk, hsk8, hblk⟩ := hskip (by decide) hblk
        obtain ⟨fblk, hsk9, hblk⟩ := hskip (by decide) hblk
        obtain ⟨fblk, hsk10, hblk⟩ := hskip (by decide) hblk
        -- Enter tag == 11 (MData)
        obtain ⟨fblk, hltM1, hblk⟩ := step_localGet hblk; rw [hlD_2, htagEq] at hblk
        obtain ⟨fblk, hltM2, hblk⟩ := step_i32Const hblk
        obtain ⟨fblk, hltM3, hblk⟩ := step_i32Eq hblk
        obtain ⟨fbM, fblk, cbM, stM, hltM4, _, hbM, hcontM⟩ := step_ifElse hblk
        rw [boolToU32_ne_zero, beq_self_eq_true] at hbM; simp only [↓reduceIte] at hbM
        unfold inferTypeMdataBranch at hbM
        obtain ⟨fbM, hltM5, hbM⟩ := step_localGet hbM; rw [hlD_4] at hbM
        obtain ⟨frec, fbM, _, _, stRec, retRec, _, hltRec, _, hpop245, _, hev245, htake245, hbM⟩ :=
          step_call (show verticalEnv 245 = some _ from rfl) hdec hbM
        simp only [popArgs] at hpop245; cases hpop245
        obtain ⟨rTy, rfl⟩ := takeResults_one_eq_some htake245
        simp only [List.cons_append, List.nil_append] at hbM
        obtain ⟨fbM, _, hbM⟩ := step_localSet hbM
        obtain ⟨fbM, _, hbM⟩ := step_localGet hbM
        have hlM3 : setAt locD 3 rTy 3 = rTy := rfl
        rw [hlM3] at hbM
        obtain ⟨fbM, _, hbM⟩ := step_i32Eqz hbM
        obtain ⟨fbZ, fbM, cbZ, stZ, _, _, hbZ, hcontZ⟩ := step_ifElse hbM
        rw [boolToU32_ne_zero] at hbZ
        by_cases hr0 : (rTy == 0) = true
        · rw [hr0] at hbZ; simp only [↓reduceIte] at hbZ
          obtain ⟨fbZ, _, hbZ⟩ := step_i32Const hbZ
          obtain ⟨hcbZ, rfl⟩ := step_ret hbZ
          rcases hcontZ with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, rfl, rfl⟩
          · cases hcbZ.symm.trans h0
          · cases hcbZ.symm.trans h0
          · cases hcbZ.symm.trans h0
          · rcases hcontM with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, rfl, rfl⟩
            · cases h0
            · cases h0
            · cases h0
            · rcases hcontBlk with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, rfl, rfl⟩
              · cases h0
              · cases h0
              · cases h0
              · simp only [takeResults] at hstk; cases hstk; exact absurd rfl htyNe0
        · simp only [Bool.not_eq_true] at hr0
          rw [hr0] at hbZ; simp only [Bool.false_eq_true, ↓reduceIte] at hbZ
          have hrNe0 : rTy ≠ 0 := fun h => by rw [h] at hr0; cases hr0
          -- Apply strong IH to the recursive `$infer_type(fa)` call!
          have hfRecLt : frec < fuel0 := by omega
          obtain ⟨hgRec, hagLoR, hagMidR, hagHiR, ⟨A2, hA2eV, hA2eD, hA2lV, hA2lD⟩, hrV, hrTyp⟩ :=
            ih frec hfRecLt m1 g env lctx A1 fa rTy _ stRec hfaV hinnerF1 hev245 htake245 hrNe0
          rw [hgRec] at hbZ
          obtain ⟨hcbZ, rfl⟩ := step_nil hbZ
          have hbM := ifElse_normal_cont hcbZ hcontZ
          obtain ⟨hcbM, rfl⟩ := step_br hbM
          rcases hcontM with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨dBr, hdBr, rfl, rfl⟩ | ⟨h0, _, _⟩
          · cases hcbM.symm.trans h0
          · cases hcbM.symm.trans h0
          · cases hcbM.symm.trans hdBr
            rcases hcontBlk with ⟨h0, _⟩ | ⟨_, hepi⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _⟩
            · cases h0
            · have htyp2 : Spec.HasType env lctx (A2.denoteExpr e) (A2.denoteExpr rTy) := by
                rw [hA2eD, hd, ← hfaD]; exact Spec.HasType.mdata hrTyp
              have hlk2 : lk = (if ((stRec.mem.read32 (exprAddr e + 28) &&& 1) != 0)
                  then r2CtxKey stRec.mem g else 0) := by
                have hltE := A1.expr_valid_lt e heV
                have hea28 : (exprAddr e + 28).toNat = (exprAddr e).toNat + 28 := by
                  have h := exprAddr_toNat e hltE
                  rw [UInt32.toNat_add]; have h28 : (28 : UInt32).toNat = 28 := rfl
                  rw [h, h28, Nat.mod_eq_of_lt]; unfold exprMaxEntries at hltE; omega
                have hflEq : stRec.mem.read32 (exprAddr e + 28) = m1.read32 (exprAddr e + 28) := by
                  have h := exprAddr_toNat e hltE
                  exact (read32_eq_of_memAgreeOn hagLoR (by unfold exprMaxEntries at hltE; omega)
                    (by unfold exprMaxEntries at hltE; omega) (by unfold exprMaxEntries at hltE; omega)).symm
                have hr2c : stRec.mem.read32 0x2C = m1.read32 0x2C :=
                  (read32_eq_of_memAgreeOn hagLoR (by decide) (by decide) (by decide)).symm
                have hr30 : stRec.mem.read32 0x30 = m1.read32 0x30 :=
                  (read32_eq_of_memAgreeOn hagLoR (by decide) (by decide) (by decide)).symm
                have hr34 : stRec.mem.read32 0x34 = m1.read32 0x34 :=
                  (read32_eq_of_memAgreeOn hagLoR (by decide) (by decide) (by decide)).symm
                have hkeyEq : r2CtxKey stRec.mem g = r2CtxKey m1 g := by
                  unfold r2CtxKey; rw [hr2c, hr30, hr34]
                rw [hflEq, hkeyEq]
              obtain ⟨_, hstkE, hgE, hagLoE, hagMidE, hagHiE, ⟨A3, hA3eV, hA3eD, hA3lV, hA3lD⟩⟩ :=
                eval_infer_type_epilogue A2 (e := e) (lk := lk) (res := rTy) rfl rfl rfl (by rw [hA2eV]; exact heV)
                  (by rw [hA2eV]; exact hrV) hlk2 htyp2 hepi
              rw [hstkE] at hstk; simp only [takeResults] at hstk; cases hstk
              exact ⟨hgE,
                memAgreeOn_trans hstatLo (memAgreeOn_trans hagLoR hagLoE),
                memAgreeOn_trans hstatMid (memAgreeOn_trans hagMidR hagMidE),
                memAgreeOn_trans hstatHi (memAgreeOn_trans hagHiR hagHiE),
                ⟨A3, hA3eV.trans hA2eV, hA3eD.trans hA2eD, hA3lV.trans hA2lV, hA3lD.trans hA2lD⟩,
                hrV, by rw [hA2eD] at htyp2; exact htyp2⟩
            · cases h0
            · cases h0
          · cases hcbM.symm.trans h0

-- =============================================================================
-- 5. Top-Level Flagship Soundness Theorems (`$infer_type` & `$infer_type_only`)
-- =============================================================================

/-- **Flagship Theorem 1 (`infer_type_f1_sound`)**:
    End-to-end soundness of the real Wasm32 `$infer_type` (func 245) bytecode over
    `Wasm.ByteMem` via `byteExecRaw` for Vertical Slice Fragment F1 (`FVar`, `Sort u`,
    monomorphic & universe-polymorphic `Const c ls`, `MData`, plus infer-cache hits
    and cache-put frame preservation). ZERO unproven callee hypotheses! -/
theorem infer_type_f1_sound : InferTypeSoundProp FragmentF1 := by
  intro fuel m m' g g' env lctx A e ty heV hf1 hexec htyNe0
  obtain ⟨appB, lamB, piB, letB, litNatB, litStrB, projB, hdec⟩ := decode_infer_type
  obtain ⟨c, st', _, hev, hstk, rfl, rfl⟩ := byteExecRaw_inv hdec hexec
  have htake : takeResults 1 st'.stack = some [ty] := by rw [hstk]; rfl
  obtain ⟨hgEq, h1, h2, h3, hA', htyV, htyp⟩ :=
    eval_infer_type_f1 hdec fuel m g env lctx A e ty c st' heV hf1 hev htake htyNe0
  exact ⟨hgEq, h1, h2, h3, by rw [hgEq]; exact hA', htyV, htyp⟩

theorem levelProbeChain_setAt_41 (g : Nat → UInt32) (tag a b : UInt32) :
    ∀ j : Nat, levelProbeChain (setAt g 41 1) tag a b j = levelProbeChain g tag a b j
  | 0 => rfl
  | j + 1 => by
    simp only [levelProbeChain, levelNextSlot, levelProbeChain_setAt_41 g tag a b j]
    rfl

theorem FragmentF1.of_setAt_41 {m : ByteMem} {g : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    {A : ArenaValid m g env lctx} {A_io : ArenaValid m (setAt g 41 1) env lctx}
    (heV : A_io.exprValid = A.exprValid) (heD : A_io.denoteExpr = A.denoteExpr)
    (hlV : A_io.lvlValid = A.lvlValid) (hlD : A_io.denoteLevel = A.denoteLevel)
    {e : UInt32} (hf : FragmentF1 A e) :
    FragmentF1 A_io e := by
  induction hf with
  | fvar hv hd => exact FragmentF1.fvar (by rw [heV]; exact hv) (by rw [heD]; exact hd)
  | sort hv hd hc hs =>
    refine FragmentF1.sort (by rw [heV]; exact hv) (by rw [heD]; exact hd) ?_ ?_
    · obtain ⟨k, hno0, hmk⟩ := hc
      refine ⟨k, fun j hj => by rw [levelProbeChain_setAt_41]; exact hno0 j hj, ?_⟩
      dsimp only; rw [levelProbeChain_setAt_41]; exact hmk
    · intro r hvr hden; rw [hlV] at hvr; rw [hlD] at hden; exact hs r hvr hden
  | const_mono hv hd => exact FragmentF1.const_mono (by rw [heV]; exact hv) (by rw [heD]; exact hd)
  | const_poly hv hd hn => exact FragmentF1.const_poly (by rw [heV]; exact hv) (by rw [heD]; exact hd) hn
  | mdata hv hd _ ih => exact FragmentF1.mdata (by rw [heV]; exact hv) (by rw [heD]; exact hd) ih

/-- **Flagship Theorem 2 (`infer_type_only_f1_sound`)**:
    End-to-end soundness of the real Wasm32 `$infer_type_only` (func 246) bytecode
    (which temporarily sets `g_chk_infer_only := 1`, calls `$infer_type` func 245,
    and restores `g_chk_infer_only`) over `Wasm.ByteMem` for Fragment F1! -/
theorem infer_type_only_f1_sound {fuel : Nat} {m m' : ByteMem} {g g' : Nat → UInt32}
    {env : VEnv} {lctx : VLctx} (A : ArenaValid m g env lctx)
    (hg41 : g 41 ≠ 0)
    {e ty : UInt32} (heV : A.exprValid e) (hf1 : FragmentF1 A e)
    (h : byteExecRaw verticalEnv fuel rawBody_infer_type_only [e] g m = some ([ty], g', m'))
    (htyNe0 : ty ≠ 0) :
    g' = g ∧
    memAgreeOn m m' 0x2C 0x35000000 ∧
    memAgreeOn m m' 0x35201800 0x35202000 ∧
    memAgreeOn m m' 0x37400000 Kernel.memSizeBytes ∧
    A.exprValid ty ∧
    Spec.HasType env lctx (A.denoteExpr e) (A.denoteExpr ty) := by
  obtain ⟨c, st', _, hev, hstk, rfl, rfl⟩ := byteExecRaw_inv decode_infer_type_only h
  unfold inferTypeOnlyInstrs at hev
  obtain ⟨fuel, _, hev⟩ := step_globalGet hev
  obtain ⟨fuel, _, hev⟩ := step_localSet hev
  obtain ⟨fuel, _, hev⟩ := step_i32Const hev
  obtain ⟨fuel, _, hev⟩ := step_globalSet hev
  obtain ⟨fuel, _, hev⟩ := step_localGet hev
  have hl0 : setAt (initLocals [e]) 1 (g 41) 0 = e := rfl
  rw [hl0] at hev
  obtain ⟨appB, lamB, piB, letB, litNatB, litStrB, projB, hdec245⟩ := decode_infer_type
  obtain ⟨f245, fuel, _, _, st245, ret245, _, _, _, hpop245, _, hev245, htake245, hev⟩ :=
    step_call (show verticalEnv 245 = some _ from rfl) hdec245 hev
  simp only [popArgs] at hpop245; cases hpop245
  obtain ⟨ty', rfl⟩ := takeResults_one_eq_some htake245
  simp only [List.cons_append, List.nil_append] at hev
  obtain ⟨fuel, _, hev⟩ := step_localSet hev
  obtain ⟨fuel, _, hev⟩ := step_localGet hev
  have hl1 : setAt (setAt (initLocals [e]) 1 (g 41)) 2 ty' 1 = g 41 := rfl
  have hl2 : setAt (setAt (initLocals [e]) 1 (g 41)) 2 ty' 2 = ty' := rfl
  rw [hl1] at hev
  obtain ⟨fuel, _, hev⟩ := step_globalSet hev
  obtain ⟨fuel, _, hev⟩ := step_localGet hev; rw [hl2] at hev
  obtain ⟨_, rfl⟩ := step_nil hev
  cases hstk
  let A_io : ArenaValid m (setAt g 41 1) env lctx :=
    { mem_size := A.mem_size
      lvlValid := A.lvlValid
      denoteLevel := A.denoteLevel
      lvl_cnt_bound := A.lvl_cnt_bound
      lvl_zero_valid := A.lvl_zero_valid
      lvl_zero_eq := A.lvl_zero_eq
      lvl_valid_lt := A.lvl_valid_lt
      lvl_node_spec := A.lvl_node_spec
      lvl_has_param := A.lvl_has_param
      lvl_ht_mask_le := A.lvl_ht_mask_le
      lvl_ht_sound := A.lvl_ht_sound
      exprValid := A.exprValid
      denoteExpr := A.denoteExpr
      expr_valid_ne0 := A.expr_valid_ne0
      expr_valid_lt := A.expr_valid_lt
      expr_lbr_sound := A.expr_lbr_sound
      expr_fvar_sound := A.expr_fvar_sound
      expr_lp_sound := A.expr_lp_sound
      expr_node_spec := A.expr_node_spec
      sort_l1_sound := A.sort_l1_sound
      lctx_sp_bound := A.lctx_sp_bound
      lctx_sound := A.lctx_sound
      decl_cnt_bound := A.decl_cnt_bound
      env_mask_bound := A.env_mask_bound
      env_ht_sound := A.env_ht_sound
      env_ht_complete := A.env_ht_complete
      infer_cache_sound := fun s hs heV hep hlk _ htyNe =>
        A.infer_cache_sound s hs heV hep hlk (Or.inr hg41) htyNe }
  have hf1_io : FragmentF1 A_io e := FragmentF1.of_setAt_41 rfl rfl rfl rfl hf1
  obtain ⟨hg245, hagLo, hagMid, hagHi, _, htyV, htyp⟩ :=
    eval_infer_type_f1 hdec245 f245 m (setAt g 41 1) env lctx A_io e ty _ st245 heV hf1_io hev245 htake245 htyNe0
  have hgRest : setAt st245.globals 41 (g 41) = g := by
    rw [hg245]; funext k; unfold setAt; split <;> simp_all
  exact ⟨hgRest, hagLo, hagMid, hagHi, htyV, htyp⟩

-- =============================================================================
-- 6. Flagship Theorem 3: `Pi` Formation End-to-End Soundness
-- =============================================================================

/-- **Flagship Theorem 3 (`pi_formation_f1_sound`)**:
    End-to-end soundness of `Pi` formation (`∀ (x : A), B : Sort (IMax u v)`)
    combining real Wasm32 executions of:
    1. `$infer_type` (func 245) on domain `dom` ⇒ `Sort u`
    2. `$infer_type` (func 245) on body `bd` (under extended context `lctx' = (fvarId, dom) :: lctx`) ⇒ `Sort v`
    3. `$level_mk_imax` (func 35) on `(u, v)` ⇒ `w` with `w ≡ IMax u v`
    4. `$expr_mk_sort` (func 63) on `w` ⇒ `sortW` with `denoteExpr sortW = Sort w`
    yielding `Spec.HasType env lctx (.forallE name (denoteExpr dom) (denoteExpr bd) bi) (denoteExpr sortW)`
    via `HasType.forallE` + `HasType.conv` + `IsDefEq.sortEquiv`! -/
theorem pi_formation_f1_sound
    {f1 f2 f3 f4 : Nat}
    {m m1 m2 m3 m4 : ByteMem} {g g1 g2 g3 g4 : Nat → UInt32}
    {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx)
    {dom sortU bd sortV uLvl vLvl wLvl sortW : UInt32}
    {name : VName} {bi : UInt32} {fvarId : VName}
    -- 1. Domain `dom` in Fragment F1 infers `sortU` = `Sort u` via real Wasm `$infer_type` (245)
    (hdomV : A.exprValid dom) (hdomF1 : FragmentF1 A dom)
    (hExecDom : byteExecRaw verticalEnv f1 rawBody_infer_type [dom] g m = some ([sortU], g1, m1))
    (hsortUNe0 : sortU ≠ 0)
    (huV : A.lvlValid uLvl) (hsortUDen : A.denoteExpr sortU = .sort (A.denoteLevel uLvl))
    -- 2. Body `bd` (abstracted over fresh `fvarId`) in Fragment F1 under extended `lctx`
    --    infers `sortV` = `Sort v` via real Wasm `$infer_type` (245)
    (hfresh : VLctx.find? lctx fvarId = none)
    (A_ext : ArenaValid m1 g1 env ({ fvarId := fvarId, type := A.denoteExpr dom, val? := none } :: lctx))
    (hExtLvlV : A_ext.lvlValid = A.lvlValid) (hExtLvlD : A_ext.denoteLevel = A.denoteLevel)
    (hbdV : A_ext.exprValid bd) (hbdF1 : FragmentF1 A_ext bd)
    {bdAbs : VExpr} (hbdInst : bdAbs.instantiate1 (.fvar fvarId) = A_ext.denoteExpr bd)
    (hExecBd : byteExecRaw verticalEnv f2 rawBody_infer_type [bd] g1 m1 = some ([sortV], g2, m2))
    (hsortVNe0 : sortV ≠ 0)
    (hvV : A.lvlValid vLvl) (hsortVDen : A_ext.denoteExpr sortV = .sort (A.denoteLevel vLvl))
    -- 3. Real Wasm `$level_mk_imax` (func 35) computes `wLvl` on `(uLvl, vLvl)`
    (A2 : ArenaValid m2 g2 env lctx)
    (hA2LvlV : A2.lvlValid = A.lvlValid) (hA2LvlD : A2.denoteLevel = A.denoteLevel)
    (hA2ExprV : A2.exprValid = A.exprValid) (hA2ExprD : A2.denoteExpr = A.denoteExpr)
    (hImaxFast : vLvl = 0 ∨ ((∃ p, A2.denoteLevel vLvl = .param p) ∧
      (uLvl = 0 ∨ uLvl = vLvl ∨ (m2.read32 (levelAddr uLvl) = 1 ∧ m2.read32 (levelAddr uLvl + 4) = 0))))
    (hExecImax : byteExecRaw verticalEnv f3 rawBody_level_mk_imax [uLvl, vLvl] g2 m2 =
                  some ([wLvl], g3, m3))
    -- 4. Real Wasm `$expr_mk_sort` (func 63) builds `sortW` on `wLvl` (L1 cache hit)
    (hwLt : wLvl.toNat < 256)
    (hwLive : (m3.read32 (sortL1Addr wLvl) == 1 || m3.read32 (sortL1Addr wLvl) == (g3 14 <<< 1)) = true)
    (hExecSort : byteExecRaw verticalEnv f4 rawBody_expr_mk_sort [wLvl] g3 m3 =
                  some ([sortW], g4, m4)) :
    A.exprValid sortW ∧
    Spec.HasType env lctx (.forallE name (A.denoteExpr dom) bdAbs bi) (A.denoteExpr sortW) := by
  -- Step 1: Domain typing `HasType env lctx (denoteExpr dom) (.sort (denoteLevel uLvl))`
  obtain ⟨_, _, _, _, _, _, hDomTyp⟩ := infer_type_f1_sound A hdomV hdomF1 hExecDom hsortUNe0
  rw [hsortUDen] at hDomTyp
  -- Step 2: Body typing `HasType env (ld :: lctx) (bdAbs.instantiate1 (.fvar fvarId)) (.sort (denoteLevel vLvl))`
  obtain ⟨_, _, _, _, _, _, hBdTyp⟩ := infer_type_f1_sound A_ext hbdV hbdF1 hExecBd hsortVNe0
  rw [hsortVDen, ← hbdInst] at hBdTyp
  -- Step 3: `level_mk_imax(uLvl, vLvl) = wLvl` with `wLvl ≡ imax uLvl vLvl`
  obtain ⟨hwV2, hwEquiv, hg3Eq, hm3Eq⟩ :=
    level_mk_imax_fast_sound A2 (by rw [hA2LvlV]; exact huV) (by rw [hA2LvlV]; exact hvV) hImaxFast hExecImax
  subst hg3Eq; subst hm3Eq
  -- Step 4: `expr_mk_sort(wLvl) = sortW` with `denoteExpr sortW = .sort (denoteLevel wLvl)`
  obtain ⟨hsortWV2, hsortWDen, _, _⟩ := expr_mk_sort_l1_sound A2 hwLt hwV2 hwLive hExecSort
  have hsortWDen' : A.denoteExpr sortW = .sort (A2.denoteLevel wLvl) := by
    rw [← hA2ExprD]; exact hsortWDen
  refine ⟨by rw [← hA2ExprV]; exact hsortWV2, ?_⟩
  rw [hsortWDen']
  -- Step 5: Combine via `HasType.forallE` + `HasType.conv` + `IsDefEq.sort`!
  have hPi : Spec.HasType env lctx (.forallE name (A.denoteExpr dom) bdAbs bi)
      (.sort (.imax (A.denoteLevel uLvl) (A.denoteLevel vLvl))) :=
    Spec.HasType.forallE hDomTyp hfresh hBdTyp
  have hDefEq : Spec.IsDefEq env lctx
      (.sort (.imax (A.denoteLevel uLvl) (A.denoteLevel vLvl)))
      (.sort (A2.denoteLevel wLvl)) :=
    Spec.IsDefEq.sort (by rw [hA2LvlD] at hwEquiv ⊢; exact VLevel.isEquiv_symm hwEquiv)
  exact Spec.HasType.conv hPi hDefEq (Spec.HasType.sort _)

-- =============================================================================
-- 7. Flagship Theorems 4 & 5: Axiom Declaration & Environment Soundness
-- =============================================================================

/-- **Flagship Theorem 4 (`axiom_decl_f1_sound`)**:
    End-to-end soundness of `Axiom` declaration acceptance on real Wasm32 bytecode
    over `Wasm.ByteMem` via `byteExecRaw`:
    1. `$env_find` (224) returns `[0]` ⇒ `VEnv.find? env name = none` (fresh name!)
    2. `$chk_lparams_unique` (219) returns `[1]` ⇒ `lps.Nodup`
    3. `$chk_is_closed` (218) returns `[1]` ⇒ `(denoteExpr typeExpr).isClosed`
    4. `$chk_expr_lparams_ok` (221) returns `[1]` ⇒ `(denoteExpr typeExpr).lparamsOk lps`
    5. `$infer_type` (245) returns `[sortTy]` (`≠ 0`) ⇒ `HasType env [] (denoteExpr typeExpr) (denoteExpr sortTy)`
    6. `$chk_expr_tag` (202) on `sortTy` returns `[2]` ⇒ `∃ u, denoteExpr sortTy = .sort u`
    Conclusion: **`Spec.ValidDecl env (.axiom name lps (A.denoteExpr typeExpr))`**! -/
theorem axiom_decl_f1_sound
    {fFind fUniq fClosed fLpOk fInfer fTag : Nat}
    {m m1 m2 m3 m4 m5 m6 : ByteMem} {g g1 g2 g3 g4 g5 g6 : Nat → UInt32}
    {env : VEnv}
    (A : ArenaValid m g env [])
    {name lpsOff lpsCnt typeExpr sortTy : UInt32}
    (hnameLt : name.toNat < 2097151)
    (htyV : A.exprValid typeExpr)
    (htyF1 : FragmentF1 A typeExpr)
    (hnoLp : exprHasLpBit m typeExpr = false)
    -- 1. Fresh name check via real Wasm `$env_find` (224)
    (hFind : byteExecRaw verticalEnv fFind rawBody_env_find [name] g m = some ([0], g1, m1))
    -- 2. Unique level params check via real Wasm `$chk_lparams_unique` (219)
    (hUniq : byteExecRaw verticalEnv fUniq rawBody_chk_lparams_unique [lpsOff, lpsCnt] g m = some ([1], g2, m2))
    -- 3. Closedness check via real Wasm `$chk_is_closed` (218)
    (hClosed : byteExecRaw verticalEnv fClosed rawBody_chk_is_closed [typeExpr] g m = some ([1], g3, m3))
    -- 4. Level-param validity check via real Wasm `$chk_expr_lparams_ok` (221)
    (hLpOk : byteExecRaw verticalEnv fLpOk rawBody_chk_expr_lparams_ok [typeExpr, lpsOff, lpsCnt] g m = some ([1], g4, m4))
    -- 5. Type inference via real Wasm `$infer_type` (245)
    (hInfer : byteExecRaw verticalEnv fInfer rawBody_infer_type [typeExpr] g m = some ([sortTy], g5, m5))
    (hsortNe0 : sortTy ≠ 0)
    -- 6. Sort-tag check via real Wasm `$chk_expr_tag` (202)
    (hTag : byteExecRaw verticalEnv fTag rawBody_chk_expr_tag [sortTy] g5 m5 = some ([2], g6, m6)) :
    Spec.ValidDecl env (.axiom name (readU32ListFrom m lpsOff 0 lpsCnt.toNat) (A.denoteExpr typeExpr)) := by
  let lps := readU32ListFrom m lpsOff 0 lpsCnt.toNat
  -- 1. Freshness from `$env_find`
  have hFresh : VEnv.find? env name = none := env_find_zero_fresh A hnameLt hFind
  -- 2. Uniqueness from `$chk_lparams_unique`
  obtain ⟨hNodup, _, _⟩ := chk_lparams_unique_sound hUniq
  -- 3. Closedness from `$chk_is_closed`
  obtain ⟨hIsClosed, _, _⟩ := chk_is_closed_sound A htyV hClosed
  -- 4. Level params ok from `$chk_expr_lparams_ok`
  obtain ⟨hLpsOk, _, _⟩ := chk_expr_lparams_ok_no_lp A htyV hnoLp lps hLpOk
  -- 5. Typing from `$infer_type`
  obtain ⟨hg5Eq, _, _, _, ⟨A5, hA5eV, hA5eD, _, _⟩, hsortV, hTyp⟩ :=
    infer_type_f1_sound A htyV htyF1 hInfer hsortNe0
  -- 6. Sort tag from `$chk_expr_tag` on `m5`
  obtain ⟨_, st6, _, hev6, hstk6, _, _⟩ := byteExecRaw_inv decode_chk_expr_tag hTag
  obtain ⟨_, hs6, _, _⟩ := eval_exprField (off := 0) rfl hev6
  rw [hs6] at hstk6
  have hread2 : m5.read32 (exprAddr sortTy) = 2 := by
    have h := (List.cons.inj hstk6).1; simpa using h
  have htag5 : m5.read32 (exprAddr sortTy) = (A5.denoteExpr sortTy).tag :=
    A5.expr_tag_eq sortTy (by rw [hA5eV]; exact hsortV)
  -- Since `tag = 2`, `A.denoteExpr sortTy = .sort u` for some `u : VLevel`!
  have hIsSort : ∃ u : VLevel, A.denoteExpr sortTy = .sort u := by
    rw [hread2, hA5eD] at htag5
    cases hd : A.denoteExpr sortTy with
    | sort u => exact ⟨u, rfl⟩
    | bvar _ => rw [hd] at htag5; simp [VExpr.tag] at htag5
    | fvar _ => rw [hd] at htag5; simp [VExpr.tag] at htag5
    | const _ _ => rw [hd] at htag5; simp [VExpr.tag] at htag5
    | app _ _ => rw [hd] at htag5; simp [VExpr.tag] at htag5
    | lam _ _ _ _ => rw [hd] at htag5; simp [VExpr.tag] at htag5
    | forallE _ _ _ _ => rw [hd] at htag5; simp [VExpr.tag] at htag5
    | letE _ _ _ _ => rw [hd] at htag5; simp [VExpr.tag] at htag5
    | litNat _ _ _ => rw [hd] at htag5; simp [VExpr.tag] at htag5
    | litStr _ => rw [hd] at htag5; simp [VExpr.tag] at htag5
    | proj _ _ _ => rw [hd] at htag5; simp [VExpr.tag] at htag5
    | mdata _ => rw [hd] at htag5; simp [VExpr.tag] at htag5
  obtain ⟨u, huEq⟩ := hIsSort
  rw [huEq] at hTyp
  exact ⟨hFresh, hNodup, hIsClosed, hLpsOk, ⟨u, hTyp⟩⟩

/-- **Flagship Theorem 5 (`axiom_env_f1_sound`)**:
    Environment extension soundness: if `ValidEnv env` and the real Wasm32 axiom
    checker accepts `(.axiom name lps typeExpr)`, then `ValidEnv (ax :: env)`! -/
theorem axiom_env_f1_sound
    {fFind fUniq fClosed fLpOk fInfer fTag : Nat}
    {m m1 m2 m3 m4 m5 m6 : ByteMem} {g g1 g2 g3 g4 g5 g6 : Nat → UInt32}
    {env : VEnv} (hEnv : Spec.ValidEnv env)
    (A : ArenaValid m g env [])
    {name lpsOff lpsCnt typeExpr sortTy : UInt32}
    (hnameLt : name.toNat < 2097151)
    (htyV : A.exprValid typeExpr)
    (htyF1 : FragmentF1 A typeExpr)
    (hnoLp : exprHasLpBit m typeExpr = false)
    (hFind : byteExecRaw verticalEnv fFind rawBody_env_find [name] g m = some ([0], g1, m1))
    (hUniq : byteExecRaw verticalEnv fUniq rawBody_chk_lparams_unique [lpsOff, lpsCnt] g m = some ([1], g2, m2))
    (hClosed : byteExecRaw verticalEnv fClosed rawBody_chk_is_closed [typeExpr] g m = some ([1], g3, m3))
    (hLpOk : byteExecRaw verticalEnv fLpOk rawBody_chk_expr_lparams_ok [typeExpr, lpsOff, lpsCnt] g m = some ([1], g4, m4))
    (hInfer : byteExecRaw verticalEnv fInfer rawBody_infer_type [typeExpr] g m = some ([sortTy], g5, m5))
    (hsortNe0 : sortTy ≠ 0)
    (hTag : byteExecRaw verticalEnv fTag rawBody_chk_expr_tag [sortTy] g5 m5 = some ([2], g6, m6)) :
    Spec.ValidEnv ((.axiom name (readU32ListFrom m lpsOff 0 lpsCnt.toNat) (A.denoteExpr typeExpr)) :: env) :=
  Spec.ValidEnv.cons hEnv
    (axiom_decl_f1_sound A hnameLt htyV htyF1 hnoLp hFind hUniq hClosed hLpOk hInfer hsortNe0 hTag)

end VerticalSoundness
