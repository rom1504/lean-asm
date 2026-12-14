import Proofs.Completeness.CoreDttAssembly

/-!
  `Proofs.Completeness.CoreDttDischarges` — Wave 29 Real-Bytecode Helper Discharges
  for `CoreDttClosedComplete`:
  1. Zero-contract empty-`lctx` impossibility for `BVar` and `FVar` (`hasType_bvar_empty_false`,
     `hasType_fvar_empty_false`).
  2. `ArenaMono` tag-preservation (`arenaMono_exprTag_eq`) for transferring non-`(Lam, ForallE)`
     guards across `$chk_infer_sort` into `$chk_check_type`.
  3. Automatic `LamForallSpine` extraction (`lamForallSpine_of_pair`) for wiring
     `verifyPairComplete_fused_lam_forall_n_allKernelEnv` directly into `$chk_verify_decl_pair`.
  4. Real-bytecode `$infer_type` cache-miss dispatch for `LetE` (`inferTypeComplete_let_miss_mono_allKernelEnv`)
     and L1-miss `Sort` (`inferTypeComplete_sort_l1_miss_mono_allKernelEnv`).
-/

namespace Proofs.Completeness

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated.Vertical Generated.All Generated.Decoded
open Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf Proofs.VerticalMid
open VerticalSoundness Proofs.VerticalF2 VerticalSoundnessF2
open Proofs.VerticalF3 VerticalSoundnessF3 Proofs.DeclAlloc Proofs.ArenaAlloc
open Proofs.InitValid Proofs.WhnfDefEqSound

-- =============================================================================
-- 1. Zero-Contract Empty-`lctx` Typing Impossibility (`BVar`, `FVar`)
-- =============================================================================

private theorem hasType_bvar_inv {env : VEnv} {lctx : VLctx} {e ty : VExpr}
    (h : Spec.HasType env lctx e ty) : ∀ {i}, e = .bvar i → False :=
  match h with
  | .conv h1 _ _ => fun he => hasType_bvar_inv h1 he
  | .sort .. | .fvar .. | .const .. | .app .. | .lam .. | .forallE .. | .letE .. | .litNat .. | .litStr .. | .proj .. | .mdata .. =>
      fun he => by cases he

/-- `BVar` is never well-typed in any local context (zero-contract discharge in `$infer_type`). -/
theorem hasType_bvar_empty_false {env : VEnv} {i : Nat} {ty : VExpr}
    (h : Spec.HasType env [] (.bvar i) ty) : False :=
  hasType_bvar_inv h rfl

private theorem hasType_fvar_empty_inv {env : VEnv} {lctx : VLctx} {e ty : VExpr}
    (h : Spec.HasType env lctx e ty) : lctx = [] → ∀ {fid}, e = .fvar fid → False :=
  match h with
  | .fvar hfind => fun hl _ _ => by subst hl; simp [VLctx.find?] at hfind
  | .conv h1 _ _ => fun hl _ he => hasType_fvar_empty_inv h1 hl he
  | .sort .. | .const .. | .app .. | .lam .. | .forallE .. | .letE .. | .litNat .. | .litStr .. | .proj .. | .mdata .. =>
      fun _ _ he => by cases he

/-- `FVar` is never well-typed in the empty local context `[]` (zero-contract discharge in `$infer_type`). -/
theorem hasType_fvar_empty_false {env : VEnv} {fid : VName} {ty : VExpr}
    (h : Spec.HasType env [] (.fvar fid) ty) : False :=
  hasType_fvar_empty_inv h rfl rfl

-- =============================================================================
-- 2. `ArenaMono` Tag Preservation & Automatic `LamForallSpine` Extraction
-- =============================================================================

/-- Every valid expression's tag word equals `(denoteExpr e).tag`. -/
theorem expr_read32_tag_eq {m g env lctx} (A : ArenaValid m g env lctx) {e : UInt32}
    (heV : A.exprValid e) : m.read32 (exprAddr e) = (A.denoteExpr e).tag := by
  have hspec := A.expr_node_spec e heV
  cases hd : A.denoteExpr e <;> rw [hd] at hspec <;> exact hspec.1

/-- `ArenaMono` preserves the tag word `read32 (exprAddr e)` of every valid expression. -/
theorem arenaMono_exprTag_eq {m1 m2 g1 g2 env} {A1 : ArenaValid m1 g1 env []}
    {A2 : ArenaValid m2 g2 env []} (hMono : ArenaMono A1 A2) {e : UInt32} (heV : A1.exprValid e) :
    m2.read32 (exprAddr e) = m1.read32 (exprAddr e) := by
  obtain ⟨heV2, heD2⟩ := hMono.1 e heV
  rw [expr_read32_tag_eq A2 heV2, expr_read32_tag_eq A1 heV, heD2]

private theorem lamForallSpine_extract_aux {m g env} (A : ArenaValid m g env []) :
    ∀ (vE : VExpr) (valE typeE : UInt32), A.exprValid valE → A.denoteExpr valE = vE → A.exprValid typeE →
      ∃ (n : Nat) (valAt typeAt : Nat → UInt32),
        valAt 0 = valE ∧ typeAt 0 = typeE ∧ LamForallSpine A n valAt typeAt := by
  intro vE
  induction vE with
  | lam n1 d1 b1 bi1 _ ihB =>
    intro valE typeE hvV hvD htV
    have hvs := A.expr_node_spec valE hvV; rw [hvD] at hvs
    obtain ⟨hvTag, _, _, _, hb1V, hb1D, _⟩ := hvs
    cases htD : A.denoteExpr typeE with
    | forallE n2 d2 b2 bi2 =>
      have hts := A.expr_node_spec typeE htV; rw [htD] at hts
      obtain ⟨htTag, _, _, _, hb2V, _, _⟩ := hts
      obtain ⟨n', valAt', typeAt', h0v', h0t', hsp'⟩ :=
        ihB (m.read32 (exprAddr valE + 12)) (m.read32 (exprAddr typeE + 12)) hb1V hb1D hb2V
      let valAt : Nat → UInt32 := fun k => match k with | 0 => valE | k' + 1 => valAt' k'
      let typeAt : Nat → UInt32 := fun k => match k with | 0 => typeE | k' + 1 => typeAt' k'
      refine ⟨n' + 1, valAt, typeAt, rfl, rfl,
        { valValid := fun k hk => by cases k with | zero => exact hvV | succ k' => exact hsp'.valValid k' (by omega)
          typeValid := fun k hk => by cases k with | zero => exact htV | succ k' => exact hsp'.typeValid k' (by omega)
          valLam := fun k hk => by cases k with | zero => exact hvTag | succ k' => exact hsp'.valLam k' (by omega)
          typeForall := fun k hk => by cases k with | zero => exact htTag | succ k' => exact hsp'.typeForall k' (by omega)
          valStep := fun k hk => by cases k with | zero => exact h0v' | succ k' => exact hsp'.valStep k' (by omega)
          typeStep := fun k hk => by cases k with | zero => exact h0t' | succ k' => exact hsp'.typeStep k' (by omega)
          stopNotPair := hsp'.stopNotPair }⟩
    | _ =>
      have htNe6 : m.read32 (exprAddr typeE) ≠ 6 := by
        rw [expr_read32_tag_eq A htV, htD]; simp [VExpr.tag]
      exact ⟨0, fun _ => valE, fun _ => typeE, rfl, rfl,
        { valValid := fun _ _ => hvV, typeValid := fun _ _ => htV,
          valLam := fun _ h => absurd h (Nat.not_lt_zero _),
          typeForall := fun _ h => absurd h (Nat.not_lt_zero _),
          valStep := fun _ h => absurd h (Nat.not_lt_zero _),
          typeStep := fun _ h => absurd h (Nat.not_lt_zero _),
          stopNotPair := Or.inr htNe6 }⟩
  | _ =>
    intro valE typeE hvV hvD htV
    have hvNe5 : m.read32 (exprAddr valE) ≠ 5 := by
      rw [expr_read32_tag_eq A hvV, hvD]; simp [VExpr.tag]
    exact ⟨0, fun _ => valE, fun _ => typeE, rfl, rfl,
      { valValid := fun _ _ => hvV, typeValid := fun _ _ => htV,
        valLam := fun _ h => absurd h (Nat.not_lt_zero _),
        typeForall := fun _ h => absurd h (Nat.not_lt_zero _),
        valStep := fun _ h => absurd h (Nat.not_lt_zero _),
        typeStep := fun _ h => absurd h (Nat.not_lt_zero _),
        stopNotPair := Or.inl hvNe5 }⟩

/-- Automatic `LamForallSpine` construction for any valid `(Lam, ForallE)` pair `(valE, typeE)`:
    produces the exact peeling depth `n ≥ 1` and spine functions `valAt, typeAt`. -/
theorem lamForallSpine_of_pair {m g env} (A : ArenaValid m g env []) {valE typeE : UInt32}
    (hvV : A.exprValid valE) (htV : A.exprValid typeE)
    (h5 : m.read32 (exprAddr valE) = 5) (h6 : m.read32 (exprAddr typeE) = 6) :
    ∃ (n : Nat) (valAt typeAt : Nat → UInt32),
      1 ≤ n ∧ valAt 0 = valE ∧ typeAt 0 = typeE ∧ LamForallSpine A n valAt typeAt := by
  obtain ⟨n, valAt, typeAt, h0v, h0t, hsp⟩ := lamForallSpine_extract_aux A _ valE typeE hvV rfl htV
  cases n with
  | zero =>
    exfalso; rcases hsp.stopNotPair with h | h
    · rw [h0v] at h; exact h h5
    · rw [h0t] at h; exact h h6
  | succ k =>
    exact ⟨k + 1, valAt, typeAt, Nat.succ_le_succ (Nat.zero_le _), h0v, h0t, hsp⟩

-- =============================================================================
-- 3. Real-Bytecode `$infer_type` Cache-Miss Dispatch for `LetE` & L1-Miss `Sort`
-- =============================================================================

set_option maxRecDepth 8192 in
/-- Real-bytecode `$infer_type` cache-miss dispatch for `LetE` (`tag = 7`),
    wiring `$chk_infer_let` (`FuncId.chk_infer_let`) directly into `infer_type_miss_dispatch_mono`. -/
theorem inferTypeComplete_let_miss_mono_allKernelEnv
    {m g env l1 e1 l2 e2 dRem} (S : CompleteState m g env) (B : ArenaBudget m g l1 e1 dRem)
    {e : UInt32} {nm : VName} {tyE valE bodyE : VExpr}
    (heV : S.f3.arena.exprValid e) (heD : S.f3.arena.denoteExpr e = .letE nm tyE valE bodyE)
    (hMiss : m.read32 (inferCacheSlotAddr e) ≠ e ∨ m.read32 (inferCacheSlotAddr e + 4) ≠ 0 ∨
      cacheEpochValid g (m.read32 (inferCacheSlotAddr e + 12)) = false)
    (hLet : ∀ (m1 : ByteMem) (_B1 : ArenaBudget m1 g l1 e1 dRem) (S1 : CompleteState m1 g env),
      ArenaMono S.f3.arena S1.f3.arena →
      ∃ ty : UInt32, ty ≠ 0 ∧ ∃ body : FuncBody, Decode.decodeBody rawBody_chk_infer_let = some body ∧
        WasmTriple allKernelEnv (fun st => st = ⟨initLocals [e], g, m1, []⟩) body.instrs
          (FuncPost (fun st' => st'.stack = [ty] ∧ ArenaBudget st'.mem st'.globals l2 e2 dRem ∧
            ∃ S2 : CompleteState st'.mem st'.globals env, ArenaMono S1.f3.arena S2.f3.arena ∧
              S2.f3.arena.exprValid ty ∧ Spec.HasType env [] (.letE nm tyE valE bodyE) (S2.f3.arena.denoteExpr ty)))) :
    ∃ body : FuncBody, Decode.decodeBody rawBody_infer_type = some body ∧
      WasmTriple allKernelEnv (fun st => st = ⟨initLocals [e], g, m, []⟩) body.instrs
        (FuncPost (fun st' => ∃ ty : UInt32, ty ≠ 0 ∧ st'.stack = [ty] ∧ ArenaBudget st'.mem st'.globals l2 e2 dRem ∧
          ∃ S2 : CompleteState st'.mem st'.globals env, ArenaMono S.f3.arena S2.f3.arena ∧
            S2.f3.arena.exprValid ty ∧ Spec.HasType env [] (.letE nm tyE valE bodyE) (S2.f3.arena.denoteExpr ty))) := by
  have hspec := S.f3.arena.expr_node_spec e heV; rw [heD] at hspec; obtain ⟨htag, _⟩ := hspec
  have h243 : allKernelEnv FuncId.chk_infer_let = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_infer_let } := rfl
  have htr := infer_type_miss_dispatch_mono subVertical_allKernelEnv S B heV (by rw [htag]; decide) hMiss (l2 := l2) (e2 := e2) ?_
  · obtain ⟨body, hdec, hT⟩ := htr
    exact ⟨body, hdec, fun st hst => wp_conseq (hT st hst) (by
      rintro c st' ⟨hc, ty, hty0, hstk, B2, S2, hM, hV, hTp⟩; rw [heD] at hTp
      exact ⟨hc, ty, hty0, hstk, B2, S2, hM, hV, hTp⟩)⟩
  · intro m1 B1 S1 litNatB litStrB projB hMono1 _ _
    obtain ⟨ty, hty0, bodyL, hdecL, htrL⟩ := hLet m1 B1 S1 hMono1
    unfold inferTypeDispatch inferTypeLetBranch
    repeat (first | apply wp_localGet | apply wp_i32Const | apply wp_i32Eq |
      (wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, htag]; apply wp_ifElse_false (by decide); apply wp_nil))
    wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; apply wp_ifElse_true (by decide)
    apply wp_localGet; wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    refine wp_call h243 hdecL (by rfl) (htrL _ rfl) ?_
    rintro stL ⟨hstkL, BL, SL, hMonoL, htyV, hTypL⟩; refine ⟨[ty], by simp [hstkL, takeResults], ?_⟩
    apply wp_localSet; apply wp_localGet; wasm_norm; apply wp_i32Eqz
    apply wp_ifElse_false (by rw [beq_false_of_ne hty0]; rfl); apply wp_nil; apply wp_br
    exact Or.inr ⟨rfl, by simp [setAt, initLocals], by simp [setAt], rfl, hty0, BL, SL, hMonoL, htyV, by rw [heD]; exact hTypL⟩

/-- Real-bytecode `$infer_type` cache-miss `Sort` (`tag = 2`) L1-miss discharge on `allKernelEnv`,
    wiring `level_mk_succ_complete_allKernelEnv` + `expr_mk_sort_miss_complete_allKernelEnv`
    directly into `infer_type_miss_dispatch_mono` (consuming 1 level + 1 expr from `ArenaBudget`). -/
theorem inferTypeComplete_sort_l1_miss_mono_allKernelEnv
    {m g env lRem eRem dRem} (S : CompleteState m g env) (B : ArenaBudget m g (lRem + 1) (eRem + 1) dRem)
    {e : UInt32} {u : VLevel} (heV : S.f3.arena.exprValid e) (heD : S.f3.arena.denoteExpr e = .sort u)
    (hMiss : m.read32 (inferCacheSlotAddr e) ≠ e ∨ m.read32 (inferCacheSlotAddr e + 4) ≠ 0 ∨
      cacheEpochValid g (m.read32 (inferCacheSlotAddr e + 12)) = false)
    (hL1Miss : ∀ {m' g'} (S' : CompleteState m' g' env) (lid : UInt32), ArenaMono S.f3.arena S'.f3.arena →
      S'.f3.arena.lvlValid lid → S'.f3.arena.denoteLevel lid = .succ u →
      (m'.read8 (0x37400000 + lid)).toNat ≤ 1 ∧
      m'.read32 (((exprHtSlotIdx (unaryHash 2 lid) (g' 19)) <<< 2) + 0x44000000) = 0 ∧
      (lid < 256 → m'.read32 (sortL1Addr lid) ≠ 1 ∧ m'.read32 (sortL1Addr lid) ≠ (g' 14 <<< 1))) :
    ∃ body : FuncBody, Decode.decodeBody rawBody_infer_type = some body ∧
      WasmTriple allKernelEnv (fun st => st = ⟨initLocals [e], g, m, []⟩) body.instrs
        (FuncPost (fun st' => ∃ ty : UInt32, ty ≠ 0 ∧ st'.stack = [ty] ∧ ArenaBudget st'.mem st'.globals lRem eRem dRem ∧
          ∃ S2 : CompleteState st'.mem st'.globals env, ArenaMono S.f3.arena S2.f3.arena ∧
            S2.f3.arena.exprValid ty ∧ Spec.HasType env [] (.sort u) (S2.f3.arena.denoteExpr ty))) := by
  have hspec := S.f3.arena.expr_node_spec e heV; rw [heD] at hspec; obtain ⟨htag, hlvlV, hlvlD⟩ := hspec
  have h30 : allKernelEnv FuncId.level_mk_succ = some { numParams := 1, numResults := 1, rawBytes := rawBody_level_mk_succ } :=
    subVertical_allKernelEnv.get (by decide) rfl
  have h66 : allKernelEnv FuncId.expr_mk_sort = some { numParams := 1, numResults := 1, rawBytes := rawBody_expr_mk_sort } :=
    subVertical_allKernelEnv.get (by decide) rfl
  have htr := infer_type_miss_dispatch_mono subVertical_allKernelEnv S B heV (by rw [htag]; decide) hMiss (l2 := lRem) (e2 := eRem) ?_
  · obtain ⟨body, hdec, hT⟩ := htr
    exact ⟨body, hdec, fun st hst => wp_conseq (hT st hst) (by
      rintro c st' ⟨hc, ty, hty0, hstk, B2, S2, hM, hV, hTp⟩; rw [heD] at hTp
      exact ⟨hc, ty, hty0, hstk, B2, S2, hM, hV, hTp⟩)⟩
  · intro m1 B1 S1 litNatB litStrB projB hMono1 _ _
    unfold inferTypeDispatch inferTypeSortBranch
    apply wp_localGet; apply wp_i32Const; apply wp_i32Eq; wasm_norm
    simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, htag]; apply wp_ifElse_true (by decide)
    apply wp_localGet; wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hlvlV1, hlvlD1⟩ := hMono1.2 _ hlvlV
    refine wp_call h30 decode_level_mk_succ (by rfl) (level_mk_succ_complete_allKernelEnv S1 B1 hlvlV1 _ rfl) ?_
    rintro stL ⟨lid, hstkL, BL, SL, hMonoL, hlidV, hlidD⟩; refine ⟨[lid], by simp [hstkL, takeResults], ?_⟩
    have hlidDu : SL.f3.arena.denoteLevel lid = .succ u := by rw [hlidD, hlvlD1, hlvlD]
    obtain ⟨hlp01, hEmpty, hMissL1⟩ := hL1Miss SL lid (hMono1.trans hMonoL) hlidV hlidDu
    refine wp_call h66 decode_expr_mk_sort (by rfl)
      (expr_mk_sort_miss_complete_allKernelEnv SL BL hlidV hlp01 hEmpty hMissL1 _ rfl) ?_
    rintro stS ⟨ty, hty0, hstkS, BS, SS, hMonoS, htyV, htyD⟩; refine ⟨[ty], by simp [hstkS, takeResults], ?_⟩
    apply wp_localSet; apply wp_br
    refine Or.inr ⟨rfl, by simp [setAt, initLocals], by simp [setAt], rfl, hty0, BS, SS, hMonoL.trans hMonoS, htyV, ?_⟩
    simp only [setAt, beq_self_eq_true, ↓reduceIte]; rw [heD, htyD, hlidDu]; exact Spec.HasType.sort u

end Proofs.Completeness
