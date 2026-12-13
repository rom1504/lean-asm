import Proofs.Completeness.DeclStep
import Proofs.KernelWitness.Trace

/-!
  `Proofs.Completeness.DeclComplete` — General Core DTT Declaration Acceptance
  Completeness & Multi-Declaration Completeness from `postKernelInit` over
  Monotone `ArenaMono` + `ArenaBudget` and `SubVerticalNonTyping` (including
  real `Generated.All.allKernelEnv`).

  Proves:
  1. `chk_add_decl_step_complete_mono` (and backwards-compatible `chk_add_decl_step_complete`):
     total-correctness `$chk_add_decl` acceptance (`ret = 1`) over `ArenaMono` + `ArenaBudget`.
  2. `ExecComplete`: multi-step real Wasm32 kernel execution interleaving real
     `$level_intern` / `$expr_alloc_node` ingestion and real `$chk_add_decl` acceptance.
  3. **`decl_ingest_and_accept_complete_mono`** & **`decl_ingest_and_accept_complete`**.
  4. **`env_completeness_mono`** & **`env_completeness`**.
  5. **`postKernelInit_completeState`**, **`kernel_init_completeness_mono`**, and
     **`kernel_init_completeness`**.
-/

namespace Proofs.Completeness

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated.Vertical
open Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf Proofs.VerticalMid
open VerticalSoundness Proofs.VerticalF2 VerticalSoundnessF2
open Proofs.VerticalF3 VerticalSoundnessF3 Proofs.InitValid Proofs.ArenaAlloc
open Proofs.KernelWitness

-- =============================================================================
-- 1. Single-Step `$chk_add_decl` Acceptance Preserving `CompleteState`
-- =============================================================================

/--
  **Monotone Core Declaration Acceptance Completeness (`chk_add_decl_step_complete_mono`)**:
  For **EVERY** valid Core DTT declaration `d` (`axiom`, `defn`, `thm`) with
  `Spec.ValidDecl env d`, `CoreDttDecl d`, and ingested `typeE` (and `valE` for def/thm),
  on ANY `envM` satisfying `SubVerticalNonTyping envM` (including `Generated.All.allKernelEnv`!)
  and `TypingCompletenessContractsMono envM lStep eStep`, real compiled Wasm32 `$chk_add_decl`
  **terminates and returns `[1]`**, consumes at most `(2 * lStep, 2 * eStep, 1)` from
  `ArenaBudget`, and yields `CompleteState m' g' (d :: env)`!
-/
theorem chk_add_decl_step_complete_mono
    {envM : ModuleEnv} {lStep eStep : VExpr → Nat}
    (hsub : SubVerticalNonTyping envM) (htc : TypingCompletenessContractsMono envM lStep eStep)
    {m : ByteMem} {g : Nat → UInt32} {env : VEnv} {lRem eRem dRem : Nat}
    (S : CompleteState m g env) {d : VDecl}
    (B : ArenaBudget m g (declTypingLvlNeed lStep d + lRem) (declTypingExprNeed eStep d + eRem) (dRem + 1))
    (hCore : CoreDttDecl d) (hValid : Spec.ValidDecl env d)
    {typeE valE : UInt32}
    (htV : S.f3.arena.exprValid typeE) (htD : S.f3.arena.denoteExpr typeE = d.type)
    (hvInfo : declKind d ≠ 1 → S.f3.arena.exprValid valE ∧
      ∀ v, d.val? = some v → S.f3.arena.denoteExpr valE = v) :
    ∃ (fuel : Nat) (m' : ByteMem) (g' : Nat → UInt32),
      byteExecRaw envM fuel rawBody_chk_add_decl
        [declKind d, d.name, 0, 0, typeE, valE, declHints d, declReqProp d] g m =
        some ([1], g', m') ∧
      ArenaBudget m' g' lRem eRem dRem ∧
      Nonempty (CompleteState m' g' (d :: env)) := by
  have hnameLt : d.name.toNat < 2097151 := by
    cases d <;> simp [CoreDttDecl] at hCore ⊢ <;> exact hCore.2.1
  have hlpsNil : d.lparams = [] := by
    cases d <;> simp [CoreDttDecl] at hCore ⊢ <;> exact hCore.1
  have hfresh : VEnv.find? env d.name = none := by
    cases d <;> simp [CoreDttDecl] at hCore <;> simp [Spec.ValidDecl] at hValid <;> exact hValid.1
  have hTr := chk_add_decl_complete_triple hsub htc S B hCore hValid htV htD hvInfo
  obtain ⟨F, hF⟩ := byteExecRaw_of_triple decode_chk_add_decl hTr
    [declKind d, d.name, 0, 0, typeE, valE, declHints d, declReqProp d] g m rfl
  obtain ⟨⟨l', g', m', s'⟩, hExec, hstk', h60', m6, mS6, g6, S6, slot, B6, hg', hsz', hMono6,
    hmS6sz, hmS6ag, hdName, hdLpOff, hdLpLen, hdTy, hslotLe, hmst', hocc', f8, loc6, c8, hev8⟩ :=
    hF F (Nat.le_refl F)
  simp only at hstk' hg' hsz' h60' hmst' hocc' hExec
  subst hg'; rw [hstk'] at hExec
  obtain ⟨htV6, htD6eq⟩ := hMono6.1 typeE htV
  have htD6 : S6.f3.arena.denoteExpr typeE = d.type := htD6eq.trans htD
  have hdEq6 : d = mkDeclOfKind (declKind d) d.name (readU32ListFrom m6 0 0 (0 : UInt32).toNat)
      (S6.f3.arena.denoteExpr typeE) (S6.f3.arena.denoteExpr valE) (declHints d) := by
    cases d with
    | «axiom» n lps ty =>
      simp [CoreDttDecl] at hCore; rcases hCore with ⟨rfl, _⟩
      simp [mkDeclOfKind, declKind, readU32ListFrom, VDecl.name, VDecl.type, htD6]
    | defn n lps ty val hints =>
      simp [CoreDttDecl] at hCore; rcases hCore with ⟨rfl, _⟩
      obtain ⟨hvV, hvDfn⟩ := hvInfo (by simp [declKind])
      have hvD6 : S6.f3.arena.denoteExpr valE = val := (hMono6.1 valE hvV).2.trans (hvDfn val rfl)
      simp [mkDeclOfKind, declKind, declHints, readU32ListFrom, VDecl.name, VDecl.type, htD6, hvD6]
    | thm n lps ty val =>
      simp [CoreDttDecl] at hCore; rcases hCore with ⟨rfl, _⟩
      obtain ⟨hvV, hvDfn⟩ := hvInfo (by simp [declKind])
      have hvD6 : S6.f3.arena.denoteExpr valE = val := (hMono6.1 valE hvV).2.trans (hvDfn val rfl)
      simp [mkDeclOfKind, declKind, readU32ListFrom, VDecl.name, VDecl.type, htD6, hvD6]
    | _ => simp [CoreDttDecl] at hCore
  obtain ⟨hgCntGt1, hgCntBound, hnoGrow⟩ := B6.declStepBounds
  have hdidLt : (g6 5).toNat < declMaxEntries := by have := B6.declCap; omega
  have hdidNe0 : g6 5 ≠ 0 := fun h0 => by have := B6.g5Pos; rw [h0] at this; simp at this
  have hdidFreshSlot : ∀ sl : UInt32, sl.toNat ≤ (g6 40).toNat → m6.read32 (envHtAddr sl) ≠ g6 5 :=
    fun sl hsl hEq => by have := S6.f3.hdidLtCnt sl hsl; rw [hEq] at this; omega
  have hFin := eval_chk_add_decl_insert_finish_f3 extendsVerticalEnv_vertical S6.f3.arena S6.f3.arena
    hnameLt S6.f3.hclean60 htV6 (Or.inl rfl) S6.f3.hAuxDisjExpr S6.f3.hAuxDisjDecl
    hdidFreshSlot hgCntGt1 hgCntBound hnoGrow hfresh
    rfl rfl rfl rfl (fun _ _ _ => rfl) (by rw [← hdEq6]; exact hValid)
    hdidNe0 rfl hdidLt rfl hmS6sz hmS6ag
    (by rw [← hdEq6]; exact hdName) hdLpOff hdLpLen hdTy
    (by rw [← hdEq6, hlpsNil]; simp [readU32ListFrom]) (by rw [← hdEq6, htD6]) (by rw [← hdEq6])
    hev8 (by simp [hstk', takeResults])
  dsimp only at hFin; rw [← hdEq6] at hFin
  obtain ⟨_, hVE', _, hmag', hhtSlot', hdeclOther', hdeclNew8, hdeclNew12, A', hA'lV, hA'lD, hA'eV, hA'eD⟩ := hFin
  have hg5p1 : (g6 5 + 1).toNat = (g6 5).toNat + 1 := by
    rw [UInt32.toNat_add]; have : (1 : UInt32).toNat = 1 := rfl; have := B6.declCap; unfold declMaxEntries at this; omega
  have hda := declAddr_toNat (g6 5) hdidLt; have hdmax : declMaxEntries = 524287 := rfl
  have hml := B6.envMaskLe; have hslotA := envHtAddr_toNat slot (by omega)
  have hpostAgree : memAgreeOn m6 m' 0x35000000 0x62800000 := fun x hx1 hx2 => by
    have hd1 := ByteMem.read8_store32_disjoint hmst' (a := x) (by rw [hslotA]; omega) (Or.inr (by rw [hslotA]; omega))
    have hd2 := hmS6ag x (Or.inr (by omega))
    exact (hd1.trans hd2).symm
  let hF3' : F3KernelState m' (setAt g6 5 (g6 5 + 1)) (d :: env) := {
    arena := A'
    validEnv := hVE' S6.f3.validEnv
    hgInit := Or.inl (by simp only [setAt, beq_self_eq_true, ↓reduceIte, hg5p1]; have := B6.g5Pos; omega)
    hclean60 := h60'
    hdidLtCnt := fun sl hsl => by
      simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hg5p1] at hsl ⊢
      rcases hhtSlot' sl hsl with heq | heq
      · rw [heq]; have := S6.f3.hdidLtCnt sl hsl; omega
      · rw [heq]; omega
    hAuxDisjExpr := fun e he n ls hde => by
      rw [hA'eV] at he; rw [hA'eD] at hde
      have hlt := S6.f3.arena.expr_valid_lt e he; have hea := exprAddr_toNat e hlt; have hmax : exprMaxEntries = 20971519 := rfl
      have h8 : (exprAddr e + 8).toNat = 0x06800000 + e.toNat * 32 + 8 := by
        rw [UInt32.toNat_add, hea]; have : (8 : UInt32).toNat = 8 := rfl; omega
      have h12 : (exprAddr e + 12).toNat = 0x06800000 + e.toNat * 32 + 12 := by
        rw [UInt32.toNat_add, hea]; have : (12 : UInt32).toNat = 12 := rfl; omega
      rw [(read32_eq_of_memAgreeOn hmag' (c := exprAddr e + 8) (by omega) (by omega) (by omega)).symm,
          (read32_eq_of_memAgreeOn hmag' (c := exprAddr e + 12) (by omega) (by omega) (by omega)).symm]
      exact S6.f3.hAuxDisjExpr e he n ls hde
    hAuxDisjDecl := fun sl hsl => by
      simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hsl ⊢
      intro hne
      rcases hhtSlot' sl hsl with heq | heq
      · rw [heq] at hne ⊢
        have hlt := (S6.f3.arena.env_ht_sound sl hsl hne).1
        rw [hdeclOther' _ hlt (hdidFreshSlot sl hsl) 8 (by decide),
            hdeclOther' _ hlt (hdidFreshSlot sl hsl) 12 (by decide)]
        exact S6.f3.hAuxDisjDecl sl hsl hne
      · rw [heq, hdeclNew12]; exact Or.inl rfl
  }
  let hS' : CompleteState m' (setAt g6 5 (g6 5 + 1)) (d :: env) := {
    f3 := hF3'
    hfmaxAll := fun e he => by
      change A'.exprValid e at he; rw [hA'eV] at he
      have hlt := S6.f3.arena.expr_valid_lt e he; have hea := exprAddr_toNat e hlt; have hmax : exprMaxEntries = 20971519 := rfl
      have h28 : (exprAddr e + 28).toNat = 0x06800000 + e.toNat * 32 + 28 := by
        rw [UInt32.toNat_add, hea]; have : (28 : UInt32).toNat = 28 := rfl; omega
      unfold FmaxBitInv
      rw [(read32_eq_of_memAgreeOn hmag' (c := exprAddr e + 28) (by omega) (by omega) (by omega)).symm]
      exact S6.hfmaxAll e he
    hidNe0 := S6.hidNe0
    hidLt := S6.hidLt
    hfresh := fun e he => by change A'.exprValid e at he; rw [hA'eV] at he; exact S6.hfresh e he
    hg18Pow2 := S6.hg18Pow2
    hg40Pow2 := S6.hg40Pow2
    hlvlOcc := by
      simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
      have heq : lvlHtOccupied m' (g6 18) = lvlHtOccupied m6 (g6 18) := by
        unfold lvlHtOccupied; apply List.countP_congr; intro i hi; rw [List.mem_range] at hi
        have hml18 := B6.lvlMaskLe
        have hiu : (UInt32.ofNat i).toNat = i := by change i % 2 ^ 32 = i; exact Nat.mod_eq_of_lt (by omega)
        have ha := lvlHtAddr_toNat (UInt32.ofNat i) (by omega)
        rw [(read32_eq_of_memAgreeOn hmag' (c := lvlHtAddr (UInt32.ofNat i)) (by omega) (by omega) (by omega)).symm]
      rw [heq]; exact S6.hlvlOcc
    henvOcc := by
      simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hg5p1]
      have := S6.henvOcc; omega
    hSortL1Fresh := fun id hid1 hid2 => by
      simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hid1 ⊢
      have ha := sortL1Addr_toNat id hid2
      rw [(read32_eq_of_memAgreeOn hpostAgree (c := sortL1Addr id) (by omega) (by omega) (by omega)).symm]
      exact S6.hSortL1Fresh id hid1 hid2
    hInferFresh := fun id hid s hs => by
      simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hid ⊢
      have hca : ((0x36000000 : UInt32) + (s <<< 4)).toNat = 0x36000000 + s.toNat * 16 := by
        rw [UInt32.toNat_add, UInt32.toNat_shiftLeft]
        have : (4 : UInt32).toNat % 32 = 4 := by decide
        have : (0x36000000 : UInt32).toNat = 0x36000000 := by decide
        rw [‹(4 : UInt32).toNat % 32 = 4›, ‹(0x36000000 : UInt32).toNat = 0x36000000›, Nat.shiftLeft_eq]
        simp only [Nat.pow_succ, Nat.pow_zero]; omega
      have h12 : ((0x36000000 : UInt32) + (s <<< 4) + 12).toNat = 0x36000000 + s.toNat * 16 + 12 := by
        rw [UInt32.toNat_add, hca]; have : (12 : UInt32).toNat = 12 := rfl; omega
      have hep : cacheEpochValid (setAt g6 5 (g6 5 + 1)) (m6.read32 ((0x36000000 : UInt32) + (s <<< 4) + 12)) =
          cacheEpochValid g6 (m6.read32 ((0x36000000 : UInt32) + (s <<< 4) + 12)) := by
        unfold cacheEpochValid; simp [setAt]
      rw [(read32_eq_of_memAgreeOn hpostAgree (c := (0x36000000 : UInt32) + (s <<< 4)) (by omega) (by omega) (by omega)).symm,
          (read32_eq_of_memAgreeOn hpostAgree (c := (0x36000000 : UInt32) + (s <<< 4) + 12) (by omega) (by omega) (by omega)).symm, hep]
      exact S6.hInferFresh id hid s hs
    hConstLo := fun e he n ls hde => by
      change A'.exprValid e at he; change A'.denoteExpr e = .const n ls at hde
      rw [hA'eV] at he; rw [hA'eD] at hde
      have hlt := S6.f3.arena.expr_valid_lt e he; have hea := exprAddr_toNat e hlt; have hmax : exprMaxEntries = 20971519 := rfl
      have h8 : (exprAddr e + 8).toNat = 0x06800000 + e.toNat * 32 + 8 := by
        rw [UInt32.toNat_add, hea]; have : (8 : UInt32).toNat = 8 := rfl; omega
      have h12 : (exprAddr e + 12).toNat = 0x06800000 + e.toNat * 32 + 12 := by
        rw [UInt32.toNat_add, hea]; have : (12 : UInt32).toNat = 12 := rfl; omega
      dsimp only
      rw [(read32_eq_of_memAgreeOn hmag' (c := exprAddr e + 8) (by omega) (by omega) (by omega)).symm,
          (read32_eq_of_memAgreeOn hmag' (c := exprAddr e + 12) (by omega) (by omega) (by omega)).symm]
      simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
      rcases S6.hConstLo e he n ls hde with h0 | ⟨hlo, hhi, hltL⟩
      · exact Or.inl h0
      · refine Or.inr ⟨hlo, hhi, fun l hl => ?_⟩
        have he3 := exprAddr_toNat (g6 3) S6.hidLt; have hidLtN : (g6 3).toNat < 20971519 := S6.hidLt
        rw [← readU32ListFrom_eq_of_memAgreeOn hmag' 0 _ (by omega) (by omega) (by omega)] at hl
        exact hltL l hl
    hDeclLo := fun sl hsl => by
      simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hsl ⊢
      intro hne
      rcases hhtSlot' sl hsl with heq | heq
      · rw [heq] at hne ⊢
        have hlt := (S6.f3.arena.env_ht_sound sl hsl hne).1
        rw [hdeclOther' _ hlt (hdidFreshSlot sl hsl) 8 (by decide),
            hdeclOther' _ hlt (hdidFreshSlot sl hsl) 12 (by decide)]
        exact S6.hDeclLo sl hsl hne
      · rw [heq, hdeclNew12]; exact Or.inl rfl
  }
  exact ⟨F, m', setAt g6 5 (g6 5 + 1), hExec, B6.consumeDecl hsz' (by rw [h60', B6.clean60]), ⟨hS'⟩⟩

/-- Backwards-compatible wrapper for `chk_add_decl_step_complete` over legacy
    `ExtendsVerticalEnv` + `TypingCompletenessContracts`. -/
theorem chk_add_decl_step_complete
    {envM : ModuleEnv} (hext : ExtendsVerticalEnv envM) (htc : TypingCompletenessContracts envM)
    {m : ByteMem} {g : Nat → UInt32} {env : VEnv} {lRem eRem dRem : Nat}
    (S : CompleteState m g env)
    (B : ArenaBudget m g lRem eRem (dRem + 1))
    {d : VDecl} (hCore : CoreDttDecl d) (hValid : Spec.ValidDecl env d)
    {typeE valE : UInt32}
    (htV : S.f3.arena.exprValid typeE) (htD : S.f3.arena.denoteExpr typeE = d.type)
    (hvInfo : declKind d ≠ 1 → S.f3.arena.exprValid valE ∧
      ∀ v, d.val? = some v → S.f3.arena.denoteExpr valE = v) :
    ∃ (fuel : Nat) (m' : ByteMem) (g' : Nat → UInt32),
      byteExecRaw envM fuel rawBody_chk_add_decl
        [declKind d, d.name, 0, 0, typeE, valE, declHints d, declReqProp d] g m =
        some ([1], g', m') ∧
      ArenaBudget m' g' lRem eRem dRem ∧
      Nonempty (CompleteState m' g' (d :: env)) :=
  chk_add_decl_step_complete_mono (subVertical_of_extends hext) htc.toMono S
    (by simpa using B) hCore hValid htV htD hvInfo

-- =============================================================================
-- 2. Multi-Step Real Wasm32 Execution (`ExecComplete`) & Environment Completeness
-- =============================================================================

/-- Multi-step real Wasm32 kernel execution interleaving real level/expr ingestion
    (`IngestExec`: `$level_intern` & `$expr_alloc_node`) and real `$chk_add_decl`
    acceptance (`ret = 1`). -/
inductive ExecComplete (envM : ModuleEnv) :
    ByteMem → (Nat → UInt32) → VEnv → List VDecl → ByteMem → (Nat → UInt32) → VEnv → Prop
  | nil {m g env} : ExecComplete envM m g env [] m g env
  | ingest {m m1 m' g g1 g' env env' ds}
      (hIng : IngestExec m g m1 g1)
      (hRest : ExecComplete envM m1 g1 env ds m' g' env') :
      ExecComplete envM m g env ds m' g' env'
  | addDecl {m m1 m' g g1 g' env env' ds fuel typeE valE} {d : VDecl}
      (hExec : byteExecRaw envM fuel rawBody_chk_add_decl
        [declKind d, d.name, 0, 0, typeE, valE, declHints d, declReqProp d] g m =
        some ([1], g1, m1))
      (hRest : ExecComplete envM m1 g1 (d :: env) ds m' g' env') :
      ExecComplete envM m g env (d :: ds) m' g' env'

theorem ExecComplete.trans {envM m0 m1 m2 g0 g1 g2 env0 env1 env2 ds1 ds2}
    (h1 : ExecComplete envM m0 g0 env0 ds1 m1 g1 env1)
    (h2 : ExecComplete envM m1 g1 env1 ds2 m2 g2 env2) :
    ExecComplete envM m0 g0 env0 (ds1 ++ ds2) m2 g2 env2 := by
  induction h1 with
  | nil => exact h2
  | ingest hI _ ih => exact .ingest hI (ih h2)
  | addDecl hE _ ih => exact .addDecl hE (ih h2)

/-- **Monotone Single-Declaration Completeness (`decl_ingest_and_accept_complete_mono`)**:
    Ingests `d.type` (and `d.val` if def/thm) and accepts `d` via real `$chk_add_decl`
    over `SubVerticalNonTyping envM` + `TypingCompletenessContractsMono envM lStep eStep`. -/
theorem decl_ingest_and_accept_complete_mono
    {envM : ModuleEnv} {lStep eStep : VExpr → Nat}
    (hsub : SubVerticalNonTyping envM) (htc : TypingCompletenessContractsMono envM lStep eStep)
    {m : ByteMem} {g : Nat → UInt32} {env : VEnv} {lRem eRem dRem : Nat} {d : VDecl}
    (S : CompleteState m g env)
    (B : ArenaBudget m g (declLvlNeed d + declTypingLvlNeed lStep d + lRem)
      (declExprNeed d + declTypingExprNeed eStep d + eRem) (dRem + 1))
    (hCore : CoreDttDecl d) (hValid : Spec.ValidDecl env d) :
    ∃ m' g',
      ExecComplete envM m g env [d] m' g' (d :: env) ∧
      ArenaBudget m' g' lRem eRem dRem ∧
      Nonempty (CompleteState m' g' (d :: env)) := by
  cases d with
  | «axiom» n lps ty =>
    obtain ⟨rfl, hn, htyC⟩ := hCore
    have B1 : ArenaBudget m g (exprLvlNeed ty + (declTypingLvlNeed lStep (.axiom n [] ty) + lRem))
        (exprNodeNeed ty + (declTypingExprNeed eStep (.axiom n [] ty) + eRem)) (dRem + 1) :=
      B.mono (by simp [declLvlNeed, VDecl.type, VDecl.val?]; omega) (by simp [declExprNeed, VDecl.type, VDecl.val?]; omega) (Nat.le_refl _)
    obtain ⟨m1, g1, typeE, hIng, B2, S1, htV, htD, _, _⟩ := expr_ingest_complete ty htyC S B1
    obtain ⟨fuel, m2, g2, hAdd, B3, hS2⟩ :=
      chk_add_decl_step_complete_mono hsub htc S1 B2 (d := .axiom n [] ty) ⟨rfl, hn, htyC⟩ hValid htV htD (valE := 0) (fun h => absurd rfl h)
    exact ⟨m2, g2, .ingest hIng (.addDecl hAdd .nil), B3, hS2⟩
  | defn n lps ty val hints =>
    obtain ⟨rfl, hn, htyC, hvalC⟩ := hCore
    have B1 : ArenaBudget m g (exprLvlNeed ty + (exprLvlNeed val + (declTypingLvlNeed lStep (.defn n [] ty val hints) + lRem)))
        (exprNodeNeed ty + (exprNodeNeed val + (declTypingExprNeed eStep (.defn n [] ty val hints) + eRem))) (dRem + 1) :=
      B.mono (by simp [declLvlNeed, VDecl.type, VDecl.val?]; omega)
             (by simp [declExprNeed, VDecl.type, VDecl.val?]; omega) (Nat.le_refl _)
    obtain ⟨m1, g1, typeE, hIng1, B2, S1, htV, htD, _, _⟩ := expr_ingest_complete ty htyC S B1
    obtain ⟨m2, g2, valE, hIng2, B3, S2, hvV, hvD, _, hOld2⟩ := expr_ingest_complete val hvalC S1 B2
    obtain ⟨htV2, htD2⟩ := hOld2 typeE htV
    obtain ⟨fuel, m3, g3, hAdd, B4, hS3⟩ :=
      chk_add_decl_step_complete_mono hsub htc S2 B3 (d := .defn n [] ty val hints) ⟨rfl, hn, htyC, hvalC⟩ hValid htV2 (htD2.trans htD)
        (valE := valE) (fun _ => ⟨hvV, fun v hv => by cases hv; exact hvD⟩)
    exact ⟨m3, g3, .ingest (hIng1.trans hIng2) (.addDecl hAdd .nil), B4, hS3⟩
  | thm n lps ty val =>
    obtain ⟨rfl, hn, htyC, hvalC⟩ := hCore
    have B1 : ArenaBudget m g (exprLvlNeed ty + (exprLvlNeed val + (declTypingLvlNeed lStep (.thm n [] ty val) + lRem)))
        (exprNodeNeed ty + (exprNodeNeed val + (declTypingExprNeed eStep (.thm n [] ty val) + eRem))) (dRem + 1) :=
      B.mono (by simp [declLvlNeed, VDecl.type, VDecl.val?]; omega)
             (by simp [declExprNeed, VDecl.type, VDecl.val?]; omega) (Nat.le_refl _)
    obtain ⟨m1, g1, typeE, hIng1, B2, S1, htV, htD, _, _⟩ := expr_ingest_complete ty htyC S B1
    obtain ⟨m2, g2, valE, hIng2, B3, S2, hvV, hvD, _, hOld2⟩ := expr_ingest_complete val hvalC S1 B2
    obtain ⟨htV2, htD2⟩ := hOld2 typeE htV
    obtain ⟨fuel, m3, g3, hAdd, B4, hS3⟩ :=
      chk_add_decl_step_complete_mono hsub htc S2 B3 (d := .thm n [] ty val) ⟨rfl, hn, htyC, hvalC⟩ hValid htV2 (htD2.trans htD)
        (valE := valE) (fun _ => ⟨hvV, fun v hv => by cases hv; exact hvD⟩)
    exact ⟨m3, g3, .ingest (hIng1.trans hIng2) (.addDecl hAdd .nil), B4, hS3⟩
  | _ => simp [CoreDttDecl] at hCore

/-- Backwards-compatible wrapper for `decl_ingest_and_accept_complete`. -/
theorem decl_ingest_and_accept_complete
    {envM : ModuleEnv} (hext : ExtendsVerticalEnv envM) (htc : TypingCompletenessContracts envM)
    {m : ByteMem} {g : Nat → UInt32} {env : VEnv} {lRem eRem dRem : Nat} {d : VDecl}
    (S : CompleteState m g env)
    (B : ArenaBudget m g (declLvlNeed d + lRem) (declExprNeed d + eRem) (dRem + 1))
    (hCore : CoreDttDecl d) (hValid : Spec.ValidDecl env d) :
    ∃ m' g',
      ExecComplete envM m g env [d] m' g' (d :: env) ∧
      ArenaBudget m' g' lRem eRem dRem ∧
      Nonempty (CompleteState m' g' (d :: env)) :=
  decl_ingest_and_accept_complete_mono (subVertical_of_extends hext) htc.toMono S
    (by simpa using B) hCore hValid

private theorem validEnv_split_head {d : VDecl} {ds : List VDecl} {env : VEnv}
    (hVE : Spec.ValidEnv ((d :: ds).reverse ++ env)) :
    Spec.ValidDecl env d ∧ Spec.ValidEnv (ds.reverse ++ (d :: env)) := by
  have heq : (d :: ds).reverse ++ env = ds.reverse ++ (d :: env) := by
    simp [List.reverse_cons, List.append_assoc]
  rw [heq] at hVE; refine ⟨?_, hVE⟩
  generalize ds.reverse = pref at hVE
  induction pref with
  | nil => cases hVE with | cons _ hd => exact hd
  | cons x xs ih => cases hVE with | cons hrest _ => exact ih hrest

/-- **Monotone Multi-Declaration Completeness (`env_completeness_mono`)** over
    `SubVerticalNonTyping envM` + `TypingCompletenessContractsMono envM lStep eStep`. -/
theorem env_completeness_mono
    {envM : ModuleEnv} {lStep eStep : VExpr → Nat}
    (hsub : SubVerticalNonTyping envM) (htc : TypingCompletenessContractsMono envM lStep eStep) :
    ∀ (ds : List VDecl) {m g env lRem eRem dRem}
      (_ : CompleteState m g env)
      (_ : ArenaBudget m g (declsLvlNeed ds + declsTypingLvlNeed lStep ds + lRem)
             (declsExprNeed ds + declsTypingExprNeed eStep ds + eRem) (ds.length + dRem))
      (_ : ∀ d ∈ ds, CoreDttDecl d)
      (_ : Spec.ValidEnv (ds.reverse ++ env)),
      ∃ m' g',
        ExecComplete envM m g env ds m' g' (ds.reverse ++ env) ∧
        ArenaBudget m' g' lRem eRem dRem ∧
        Nonempty (CompleteState m' g' (ds.reverse ++ env))
  | [], _, _, _, _, _, _, S, B, _, _ =>
      ⟨_, _, .nil, B.mono (by simp [declsLvlNeed, declsTypingLvlNeed]) (by simp [declsExprNeed, declsTypingExprNeed]) (by simp), ⟨S⟩⟩
  | d :: ds, _, _, env, lRem, eRem, dRem, S, B, hCoreAll, hVE => by
      obtain ⟨hValidD, hVErest⟩ := validEnv_split_head hVE
      have hCoreD : CoreDttDecl d := hCoreAll d List.mem_cons_self
      have hCoreRest : ∀ x ∈ ds, CoreDttDecl x := fun x hx => hCoreAll x (List.mem_cons_of_mem d hx)
      have B1 : ArenaBudget _ _
          (declLvlNeed d + declTypingLvlNeed lStep d + (declsLvlNeed ds + declsTypingLvlNeed lStep ds + lRem))
          (declExprNeed d + declTypingExprNeed eStep d + (declsExprNeed ds + declsTypingExprNeed eStep ds + eRem))
          ((ds.length + dRem) + 1) :=
        B.mono (by simp [declsLvlNeed, declsTypingLvlNeed]; omega)
               (by simp [declsExprNeed, declsTypingExprNeed]; omega) (by simp; omega)
      obtain ⟨m1, g1, hExec1, B2, ⟨S1⟩⟩ :=
        decl_ingest_and_accept_complete_mono hsub htc S B1 hCoreD hValidD
      obtain ⟨m2, g2, hExec2, B3, hS2⟩ :=
        env_completeness_mono hsub htc ds S1 B2 hCoreRest hVErest
      have heq : (d :: ds).reverse ++ env = ds.reverse ++ (d :: env) := by
        simp [List.reverse_cons, List.append_assoc]
      rw [heq]; exact ⟨m2, g2, hExec1.trans hExec2, B3, hS2⟩

/-- Backwards-compatible wrapper for `env_completeness`. -/
theorem env_completeness
    {envM : ModuleEnv} (hext : ExtendsVerticalEnv envM) (htc : TypingCompletenessContracts envM)
    (ds : List VDecl) {m g env lRem eRem dRem}
    (S : CompleteState m g env)
    (B : ArenaBudget m g (declsLvlNeed ds + lRem) (declsExprNeed ds + eRem) (ds.length + dRem))
    (hCoreAll : ∀ d ∈ ds, CoreDttDecl d) (hVE : Spec.ValidEnv (ds.reverse ++ env)) :
    ∃ m' g',
      ExecComplete envM m g env ds m' g' (ds.reverse ++ env) ∧
      ArenaBudget m' g' lRem eRem dRem ∧
      Nonempty (CompleteState m' g' (ds.reverse ++ env)) :=
  env_completeness_mono (subVertical_of_extends hext) htc.toMono ds S (by simpa using B) hCoreAll hVE

-- =============================================================================
-- 3. Post-`$kernel_init` CompleteState & Flagship Multi-Declaration Completeness
-- =============================================================================

/-- Establishes `CompleteState postInitMem postInitGlobals []` directly from
    `VerticalSoundnessF3.postKernelInit_f3State_empty` + `postInitMem_read32_zero`. -/
theorem postKernelInit_completeState :
    Nonempty (CompleteState postInitMem postInitGlobals []) ∧
    postInitMem.sizeBytes = Kernel.memSizeBytes ∧
    postInitMem.read32 60 = 0 := by
  obtain ⟨m1, m2, m_init, hm1, hm2, hwc, _, S0, hEmptyExpr, _⟩ := postKernelInit_f3State_empty
  have hmEq : m_init = postInitMem := postInitMem_eq_of_init hm1 hm2 hwc
  subst hmEq
  have hcanDisj : ∀ lo hi : Nat,
      Kernel.canaryAddrs.all (fun c => decide (c.toNat + 4 ≤ 2 ^ 32 ∧ (c.toNat + 4 ≤ lo ∨ hi ≤ c.toNat))) = true →
      ∀ c ∈ Kernel.canaryAddrs, c.toNat + 4 ≤ 2 ^ 32 ∧ (c.toNat + 4 ≤ lo ∨ hi ≤ c.toNat) := fun lo hi hall c hc => by
    rw [List.all_eq_true] at hall; exact of_decide_eq_true (hall c hc)
  have hzeroRange : ∀ {lo hi : Nat} {a : UInt32},
      lo ≤ a.toNat → a.toNat + 4 ≤ hi → hi ≤ 2 ^ 32 →
      (0x02000010 ≤ lo ∨ hi ≤ 0x0200000C) →
      (0x05000010 ≤ lo ∨ hi ≤ 0x0500000C) →
      Kernel.canaryAddrs.all (fun c => decide (c.toNat + 4 ≤ 2 ^ 32 ∧ (c.toNat + 4 ≤ lo ∨ hi ≤ c.toNat))) = true →
      postInitMem.read32 a = 0 := by
    intro lo hi a h1 h2 h3 h4 h5 hall
    exact postInitMem_read32_zero (by omega)
      (by rcases h4 with h | h <;> omega) (by rcases h5 with h | h <;> omega)
      (fun c hc => let ⟨hw, hd⟩ := hcanDisj lo hi hall c hc; ⟨hw, by rcases hd with h | h <;> omega⟩)
  have hS : CompleteState postInitMem postInitGlobals [] := {
    f3 := S0
    hfmaxAll := fun e he => absurd he (hEmptyExpr e)
    hidNe0 := by decide
    hidLt := by decide
    hfresh := fun e he => absurd he (hEmptyExpr e)
    hg18Pow2 := isPow2Mask_65535
    hg40Pow2 := isPow2Mask_65535
    hlvlOcc := by
      have hz : lvlHtOccupied postInitMem (postInitGlobals 18) = 0 := by
        unfold lvlHtOccupied; rw [List.countP_eq_zero]
        intro i hi; rw [List.mem_range] at hi
        have h18 : (postInitGlobals 18).toNat = 65535 := rfl
        have hiu : (UInt32.ofNat i).toNat = i := by change i % 2 ^ 32 = i; exact Nat.mod_eq_of_lt (by omega)
        have ha := lvlHtAddr_toNat (UInt32.ofNat i) (by omega)
        have hr0 : postInitMem.read32 (lvlHtAddr (UInt32.ofNat i)) = 0 :=
          hzeroRange (lo := 0x06000000) (hi := 0x06040000) (by omega) (by omega) (by decide)
            (Or.inl (by decide)) (Or.inl (by decide)) (by decide)
        rw [hr0]; decide
      rw [hz]; exact Nat.zero_le _
    henvOcc := by
      have hz : envHtOccupied postInitMem (postInitGlobals 40) = 0 := by
        unfold envHtOccupied; rw [List.countP_eq_zero]
        intro i hi; rw [List.mem_range] at hi
        have h40 : (postInitGlobals 40).toNat = 65535 := rfl
        have hiu : (UInt32.ofNat i).toNat = i := by change i % 2 ^ 32 = i; exact Nat.mod_eq_of_lt (by omega)
        have ha := envHtAddr_toNat (UInt32.ofNat i) (by omega)
        have hr0 : postInitMem.read32 (envHtAddr (UInt32.ofNat i)) = 0 :=
          hzeroRange (lo := 0x34800000) (hi := 0x34840000) (by omega) (by omega) (by decide)
            (Or.inl (by decide)) (Or.inl (by decide)) (by decide)
        rw [hr0]; decide
      rw [hz]; exact Nat.zero_le _
    hSortL1Fresh := fun id _ hid2 => by
      have ha := sortL1Addr_toNat id hid2
      have hr0 : postInitMem.read32 (sortL1Addr id) = 0 :=
        hzeroRange (lo := 0x35201800) (hi := 0x35202000) (by omega) (by omega) (by decide)
          (Or.inl (by decide)) (Or.inl (by decide)) (by decide)
      rw [hr0]; decide
    hInferFresh := fun id _ s hs => by
      have hca : ((0x36000000 : UInt32) + (s <<< 4)).toNat = 0x36000000 + s.toNat * 16 := by
        rw [UInt32.toNat_add, UInt32.toNat_shiftLeft]
        have : (4 : UInt32).toNat % 32 = 4 := by decide
        have : (0x36000000 : UInt32).toNat = 0x36000000 := by decide
        rw [‹(4 : UInt32).toNat % 32 = 4›, ‹(0x36000000 : UInt32).toNat = 0x36000000›, Nat.shiftLeft_eq]
        simp only [Nat.pow_succ, Nat.pow_zero]; omega
      have h12 : ((0x36000000 : UInt32) + (s <<< 4) + 12).toNat = 0x36000000 + s.toNat * 16 + 12 := by
        rw [UInt32.toNat_add, hca]; have : (12 : UInt32).toNat = 12 := rfl; omega
      have hr12 : postInitMem.read32 ((0x36000000 : UInt32) + (s <<< 4) + 12) = 0 :=
        hzeroRange (lo := 0x36000000) (hi := 0x36040000) (by omega) (by omega) (by decide)
          (Or.inl (by decide)) (Or.inl (by decide)) (by decide)
      dsimp only; rw [hr12]; intro h; simp [cacheEpochValid, postInitGlobals, initGlobals] at h
    hConstLo := fun e he => absurd he (hEmptyExpr e)
    hDeclLo := fun slot hs => by
      have h40 : (postInitGlobals 40).toNat = 65535 := rfl
      have ha := envHtAddr_toNat slot (by omega)
      have hr0 : postInitMem.read32 (envHtAddr slot) = 0 :=
        hzeroRange (lo := 0x34800000) (hi := 0x34840000) (by omega) (by omega) (by decide)
          (Or.inl (by decide)) (Or.inl (by decide)) (by decide)
      dsimp only; rw [hr0]; intro h; exact absurd rfl h
  }
  have hsize : postInitMem.sizeBytes = Kernel.memSizeBytes := by
    unfold postInitMem mInit2 mInit1
    have hwcS : ∀ (addrs : List UInt32) (mem : ByteMem),
        (Proofs.MemorySafety.writeCanariesMem addrs mem).sizeBytes = mem.sizeBytes := by
      intro addrs; induction addrs with
      | nil => intro _; rfl
      | cons _ rest ih => intro mem; exact ih _
    rw [hwcS]; rfl
  exact ⟨⟨hS⟩, hsize, S0.hclean60⟩

/-- **Flagship Wave 25 Monotone Completeness Theorem (`kernel_init_completeness_mono`)**:
    Starting directly from `postKernelInit` over ANY `envM` extending `verticalEnvCore`
    (including real `Generated.All.allKernelEnv`!) and monotone allocating contracts
    `TypingCompletenessContractsMono envM lStep eStep`, accepts ALL declarations in `ds`! -/
theorem kernel_init_completeness_mono
    {envM : ModuleEnv} {lStep eStep : VExpr → Nat}
    (hsub : SubVerticalNonTyping envM) (htc : TypingCompletenessContractsMono envM lStep eStep)
    (ds : List VDecl)
    (hCoreAll : ∀ d ∈ ds, CoreDttDecl d)
    (hValidEnv : Spec.ValidEnv ds.reverse)
    (hLvlBnd : declsLvlNeed ds + declsTypingLvlNeed lStep ds ≤ 32766)
    (hExprBnd : declsExprNeed ds + declsTypingExprNeed eStep ds ≤ 196606)
    (hDeclBnd : ds.length ≤ 32766) :
    ∃ m' g',
      ExecComplete envM postInitMem postInitGlobals [] ds m' g' ds.reverse ∧
      Nonempty (F3KernelState m' g' ds.reverse) := by
  obtain ⟨⟨S0⟩, hsize, h60⟩ := postKernelInit_completeState
  have B0 : ArenaBudget postInitMem postInitGlobals
      (declsLvlNeed ds + declsTypingLvlNeed lStep ds + 0)
      (declsExprNeed ds + declsTypingExprNeed eStep ds + 0) (ds.length + 0) :=
    postInit_arenaBudget hsize h60 (by omega) (by omega) (by omega)
  obtain ⟨m', g', hExec, _, ⟨S'⟩⟩ := env_completeness_mono hsub htc ds S0 B0 hCoreAll (by simpa using hValidEnv)
  simp only [List.append_nil] at hExec S'
  exact ⟨m', g', hExec, ⟨S'.f3⟩⟩

/-- Backwards-compatible wrapper for `kernel_init_completeness`. -/
theorem kernel_init_completeness
    {envM : ModuleEnv} (hext : ExtendsVerticalEnv envM) (htc : TypingCompletenessContracts envM)
    (ds : List VDecl)
    (hCoreAll : ∀ d ∈ ds, CoreDttDecl d)
    (hValidEnv : Spec.ValidEnv ds.reverse)
    (hLvlBnd : declsLvlNeed ds ≤ 32766)
    (hExprBnd : declsExprNeed ds ≤ 196606)
    (hDeclBnd : ds.length ≤ 32766) :
    ∃ m' g',
      ExecComplete envM postInitMem postInitGlobals [] ds m' g' ds.reverse ∧
      Nonempty (F3KernelState m' g' ds.reverse) :=
  kernel_init_completeness_mono (subVertical_of_extends hext) htc.toMono ds hCoreAll hValidEnv
    (by simpa using hLvlBnd) (by simpa using hExprBnd) hDeclBnd

end Proofs.Completeness
