import Proofs.Completeness.LevelAlloc

/-!
  `Proofs.Completeness.AllocState` — Inductive Completeness Kernel State (`CompleteState`),
  Real Wasm32 Allocation Execution Sequence (`IngestExec`), and General `VLevel` Ingestion
  Completeness (`level_ingest_complete`).
-/

namespace Proofs.Completeness

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated.Vertical Generated.All
open Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf Proofs.VerticalMid
open VerticalSoundness Proofs.VerticalF2 VerticalSoundnessF2
open Proofs.VerticalF3 VerticalSoundnessF3 Proofs.InitValid Proofs.ArenaAlloc

-- =============================================================================
-- 1. Inductive Completeness Kernel State (`CompleteState`)
-- =============================================================================

/-- Inductive kernel state invariant preserved across arbitrary interleaved
    Wasm32 `$level_intern`, `$expr_alloc_node`, and `$chk_add_decl` steps. -/
structure CompleteState (m : ByteMem) (g : Nat → UInt32) (env : VEnv) where
  f3           : F3KernelState m g env
  hfmaxAll     : ∀ e, f3.arena.exprValid e → FmaxBitInv m e
  hidNe0       : g 3 ≠ 0
  hidLt        : (g 3).toNat < exprMaxEntries
  hfresh       : ∀ e, f3.arena.exprValid e → e.toNat < (g 3).toNat
  hg18Pow2     : IsPow2Mask (g 18)
  hg40Pow2     : IsPow2Mask (g 40)
  hlvlOcc      : lvlHtOccupied m (g 18) ≤ (g 2).toNat
  henvOcc      : envHtOccupied m (g 40) ≤ (g 5).toNat
  hSortL1Fresh : ∀ id : UInt32, (g 2).toNat ≤ id.toNat → id.toNat < 256 →
                   (m.read32 (sortL1Addr id) == 1 || m.read32 (sortL1Addr id) == (g 14 <<< 1)) = false
  hInferFresh  : ∀ id : UInt32, (g 3).toNat ≤ id.toNat → ∀ s : UInt32, s.toNat < 16384 →
                   let caddr := (0x36000000 : UInt32) + (s <<< 4)
                   cacheEpochValid g (m.read32 (caddr + 12)) = true → m.read32 caddr ≠ id
  hConstLo     : ∀ e, f3.arena.exprValid e → ∀ n ls, f3.arena.denoteExpr e = .const n ls →
                   let bOff := m.read32 (exprAddr e + 8)
                   let cLen := m.read32 (exprAddr e + 12)
                   cLen = 0 ∨ (0x06800000 ≤ bOff.toNat ∧
                     bOff.toNat + cLen.toNat * 4 ≤ (exprAddr (g 3)).toNat ∧
                     ∀ l ∈ readU32ListFrom m bOff 0 cLen.toNat, l.toNat < (g 2).toNat)
  hDeclLo      : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat →
                   let did := m.read32 (envHtAddr slot)
                   did ≠ 0 →
                     let daddr := declAddr did
                     let off := m.read32 (daddr + 8)
                     let len := (m.read32 (daddr + 12)).toNat
                     len = 0 ∨ (0x06800000 ≤ off.toNat ∧
                       off.toNat + len * 4 ≤ (exprAddr (g 3)).toNat)

-- =============================================================================
-- 2. Real Wasm32 Allocation Execution Sequence (`IngestExec`)
-- =============================================================================

/-- Multi-step real Wasm32 allocation sequence executing compiled `$level_intern`
    (`rawBody_level_intern`) and `$expr_alloc_node` (`spec_52.rawBytes`). -/
inductive IngestExec : ByteMem → (Nat → UInt32) → ByteMem → (Nat → UInt32) → Prop
  | nil {m g} : IngestExec m g m g
  | levelIntern {m m1 m' g g1 g' fuel tag a b res}
      (hExec : byteExecRaw verticalEnv fuel rawBody_level_intern [tag, a, b] g m = some ([res], g1, m1))
      (hRest : IngestExec m1 g1 m' g') :
      IngestExec m g m' g'
  | exprAlloc {m m1 m' g g1 g' fuel tag a b c d h lbr flags res}
      (hExec : byteExecRaw allKernelEnv fuel spec_52.rawBytes [tag, a, b, c, d, h, lbr, flags] g m =
        some ([res], g1, m1))
      (hRest : IngestExec m1 g1 m' g') :
      IngestExec m g m' g'

theorem IngestExec.trans {m0 m1 m2 g0 g1 g2}
    (h1 : IngestExec m0 g0 m1 g1) (h2 : IngestExec m1 g1 m2 g2) :
    IngestExec m0 g0 m2 g2 := by
  induction h1 with
  | nil => exact h2
  | levelIntern hE _ ih => exact .levelIntern hE (ih h2)
  | exprAlloc hE _ ih => exact .exprAlloc hE (ih h2)

-- =============================================================================
-- 3. Single-Step & General `VLevel` Ingestion Completeness
-- =============================================================================

private theorem denoteLevel_hit_eq {m g env lctx} (A : ArenaValid m g env lctx)
    {cur tag a b : UInt32} {newLvl : VLevel}
    (hcurV : A.lvlValid cur) (hcurNe0 : cur ≠ 0)
    (hspec : ValidNewLevel A tag a b newLvl)
    (ht : m.read32 (levelAddr cur) = tag)
    (ha : m.read32 (levelAddr cur + 4) = a)
    (hb : m.read32 (levelAddr cur + 8) = b) :
    A.denoteLevel cur = newLvl := by
  have hns := A.lvl_node_spec cur hcurV
  dsimp only at hns
  rw [ht, ha, hb] at hns
  rcases hspec with ⟨rfl, _, hnl⟩ | ⟨rfl, _, _, hnl⟩ | ⟨rfl, _, _, hnl⟩ | ⟨rfl, hnl⟩
  · cases hd : A.denoteLevel cur <;> rw [hd] at hns
    · exact absurd hns hcurNe0
    · obtain ⟨_, _, _, hde⟩ := hns; rw [hnl, hde]
    · exact absurd hns.2.1 (by decide)
    · exact absurd hns.2.1 (by decide)
    · exact absurd hns.2.1 (by decide)
  · cases hd : A.denoteLevel cur <;> rw [hd] at hns
    · exact absurd hns hcurNe0
    · exact absurd hns.2.1 (by decide)
    · obtain ⟨_, _, _, hda, _, hdb⟩ := hns; rw [hnl, hda, hdb]
    · exact absurd hns.2.1 (by decide)
    · exact absurd hns.2.1 (by decide)
  · cases hd : A.denoteLevel cur <;> rw [hd] at hns
    · exact absurd hns hcurNe0
    · exact absurd hns.2.1 (by decide)
    · exact absurd hns.2.1 (by decide)
    · obtain ⟨_, _, _, hda, _, hdb⟩ := hns; rw [hnl, hda, hdb]
    · exact absurd hns.2.1 (by decide)
  · cases hd : A.denoteLevel cur <;> rw [hd] at hns
    · exact absurd hns hcurNe0
    · exact absurd hns.2.1 (by decide)
    · exact absurd hns.2.1 (by decide)
    · exact absurd hns.2.1 (by decide)
    · obtain ⟨_, _, rfl⟩ := hns; exact hnl.symm

/-- Single-step completeness for `$level_intern` (HIT or MISS) preserving
    `CompleteState` and consuming at most 1 level slot from `ArenaBudget`. -/
theorem level_intern_step_complete {m g env lRem eRem dRem}
    (S : CompleteState m g env)
    (B : ArenaBudget m g (lRem + 1) eRem dRem)
    {tag a b : UInt32} {newLvl : VLevel}
    (hspec : ValidNewLevel S.f3.arena tag a b newLvl) :
    ∃ m' g' lid,
      IngestExec m g m' g' ∧
      ArenaBudget m' g' lRem eRem dRem ∧
      ∃ S' : CompleteState m' g' env,
        S'.f3.arena.lvlValid lid ∧ S'.f3.arena.denoteLevel lid = newLvl ∧
        (∀ x, S.f3.arena.lvlValid x → S'.f3.arena.lvlValid x ∧ S'.f3.arena.denoteLevel x = S.f3.arena.denoteLevel x) ∧
        S'.f3.arena.exprValid = S.f3.arena.exprValid ∧ S'.f3.arena.denoteExpr = S.f3.arena.denoteExpr := by
  obtain ⟨hidLt, hnoRehash⟩ := B.levelStepBounds
  have hoccLt : lvlHtOccupied m (g 18) < (g 18).toNat + 1 := by
    have := S.hlvlOcc; have := B.lvlNoRehash; omega
  have hTr := level_intern_complete_triple S.f3.arena hspec hidLt hnoRehash B.lvlMaskLe S.hg18Pow2 hoccLt
  obtain ⟨F, hF⟩ := byteExecRaw_of_triple decode_level_intern_full hTr [tag, a, b] g m rfl
  obtain ⟨st', hExec, hPost⟩ := hF F (Nat.le_refl F)
  rcases hPost with ⟨cur, hstk, hgs, hms, slot, hslotLe, hcurEq, hcurNe0, ht, ha, hb⟩ |
    ⟨hstk, hgs, hmiss, hsz, h60, hocc', hagree⟩
  · -- HIT: state unchanged, `cur` denotes `newLvl`
    rw [hstk, hgs, hms] at hExec
    have hcurV : S.f3.arena.lvlValid cur := by
      have := S.f3.arena.lvl_ht_sound slot hslotLe (by rw [hcurEq]; exact hcurNe0)
      simpa [hcurEq] using this
    have hden := denoteLevel_hit_eq S.f3.arena hcurV hcurNe0 hspec ht ha hb
    exact ⟨m, g, cur, .levelIntern hExec .nil, B.mono (by omega) (Nat.le_refl _) (Nat.le_refl _),
      S, hcurV, hden, fun x hx => ⟨hx, rfl⟩, rfl, rfl⟩
  · -- MISS: `level_intern_miss_sound` yields `A'` and we preserve `CompleteState`
    rw [hstk, hgs] at hExec
    have he3 := exprAddr_toNat (g 3) S.hidLt
    have hmax : exprMaxEntries = 20971519 := rfl
    have hcl : ∀ e, S.f3.arena.exprValid e → ∀ n ls, S.f3.arena.denoteExpr e = .const n ls →
        let bOff := m.read32 (exprAddr e + 8)
        let cLen := m.read32 (exprAddr e + 12)
        cLen.toNat = 0 ∨ (0x06800000 ≤ bOff.toNat ∧ bOff.toNat + cLen.toNat * 4 ≤ 0x36000000 ∧
          ∀ l ∈ readU32ListFrom m bOff 0 cLen.toNat, l ≠ g 2) := fun e he n ls hde => by
      rcases S.hConstLo e he n ls hde with h0 | ⟨hlo, hhi, hlt⟩
      · exact Or.inl (by rw [h0]; rfl)
      · exact Or.inr ⟨hlo, by have := S.hidLt; omega, fun l hl hEq => by have := hlt l hl; rw [hEq] at this; omega⟩
    have hdl : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat →
        let did := m.read32 (envHtAddr slot)
        did ≠ 0 →
          let daddr := declAddr did
          let off := m.read32 (daddr + 8)
          let len := (m.read32 (daddr + 12)).toNat
          len = 0 ∨ (0x06800000 ≤ off.toNat ∧ off.toNat + len * 4 ≤ 0x36000000) := fun slot hs hne => by
      rcases S.hDeclLo slot hs hne with h0 | ⟨hlo, hhi⟩
      · exact Or.inl h0
      · exact Or.inr ⟨hlo, by have := S.hidLt; omega⟩
    obtain ⟨_, _, A', hNewV, hNewD, hOldL, hEV, hED⟩ :=
      level_intern_miss_sound S.f3.arena hspec hmiss hidLt hnoRehash hcl hdl
        (S.hSortL1Fresh (g 2) (Nat.le_refl _)) hExec
    have hmid : memAgreeOn m st'.mem 0x06800000 0x37400000 :=
      fun x hlo hhi => (hagree x (Or.inr (Or.inl ⟨hlo, hhi⟩))).symm
    have hpost37 : memAgreeOn m st'.mem (0x37400000 + (g 2).toNat + 1) 0x62800000 :=
      fun x hlo hhi => (hagree x (Or.inr (Or.inr ⟨hlo, hhi⟩))).symm
    have hg2p1 : (g 2 + 1).toNat = (g 2).toNat + 1 := by
      rw [UInt32.toNat_add]; have : (1 : UInt32).toNat = 1 := rfl
      unfold Kernel.levelMaxEntries at hidLt; omega
    have hA_max : Kernel.levelMaxEntries = 1048574 := rfl
    let hF3' : F3KernelState st'.mem (setAt g 2 (g 2 + 1)) env := {
      arena := A'
      validEnv := S.f3.validEnv
      hgInit := by simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; exact S.f3.hgInit
      hclean60 := by rw [h60]; exact S.f3.hclean60
      hdidLtCnt := fun slot hs => by
        simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hs ⊢
        have hml := B.envMaskLe; have ha := envHtAddr_toNat slot (by omega)
        rw [(read32_eq_of_memAgreeOn hmid (c := envHtAddr slot) (by omega) (by omega) (by omega)).symm]
        exact S.f3.hdidLtCnt slot hs
      hAuxDisjExpr := fun e he n ls hde => by
        rw [hEV] at he; rw [hED] at hde
        have hlt := S.f3.arena.expr_valid_lt e he; have hea := exprAddr_toNat e hlt
        have h8 : (exprAddr e + 8).toNat = 0x06800000 + e.toNat * 32 + 8 := by
          rw [UInt32.toNat_add, hea]; have : (8 : UInt32).toNat = 8 := rfl; omega
        have h12 : (exprAddr e + 12).toNat = 0x06800000 + e.toNat * 32 + 12 := by
          rw [UInt32.toNat_add, hea]; have : (12 : UInt32).toNat = 12 := rfl; omega
        rw [(read32_eq_of_memAgreeOn hmid (c := exprAddr e + 8) (by omega) (by omega) (by omega)).symm,
            (read32_eq_of_memAgreeOn hmid (c := exprAddr e + 12) (by omega) (by omega) (by omega)).symm]
        exact S.f3.hAuxDisjExpr e he n ls hde
      hAuxDisjDecl := fun slot hs => by
        simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hs ⊢
        have hml := B.envMaskLe; have ha := envHtAddr_toNat slot (by omega)
        rw [(read32_eq_of_memAgreeOn hmid (c := envHtAddr slot) (by omega) (by omega) (by omega)).symm]
        intro hne
        have hdlt := (S.f3.arena.env_ht_sound slot hs hne).1
        have hda := declAddr_toNat _ hdlt; have hdmax : declMaxEntries = 524287 := rfl
        have h8 : (declAddr (m.read32 (envHtAddr slot)) + 8).toNat =
            0x32800000 + (m.read32 (envHtAddr slot)).toNat * 64 + 8 := by
          rw [UInt32.toNat_add, hda]; have : (8 : UInt32).toNat = 8 := rfl; omega
        have h12 : (declAddr (m.read32 (envHtAddr slot)) + 12).toNat =
            0x32800000 + (m.read32 (envHtAddr slot)).toNat * 64 + 12 := by
          rw [UInt32.toNat_add, hda]; have : (12 : UInt32).toNat = 12 := rfl; omega
        rw [(read32_eq_of_memAgreeOn hmid (c := declAddr (m.read32 (envHtAddr slot)) + 8) (by omega) (by omega) (by omega)).symm,
            (read32_eq_of_memAgreeOn hmid (c := declAddr (m.read32 (envHtAddr slot)) + 12) (by omega) (by omega) (by omega)).symm]
        exact S.f3.hAuxDisjDecl slot hs hne
    }
    let hS' : CompleteState st'.mem (setAt g 2 (g 2 + 1)) env := {
      f3 := hF3'
      hfmaxAll := fun e he => by
        change A'.exprValid e at he; rw [hEV] at he
        have hlt := S.f3.arena.expr_valid_lt e he; have hea := exprAddr_toNat e hlt
        have h28 : (exprAddr e + 28).toNat = 0x06800000 + e.toNat * 32 + 28 := by
          rw [UInt32.toNat_add, hea]; have : (28 : UInt32).toNat = 28 := rfl; omega
        unfold FmaxBitInv
        rw [(read32_eq_of_memAgreeOn hmid (c := exprAddr e + 28) (by omega) (by omega) (by omega)).symm]
        exact S.hfmaxAll e he
      hidNe0 := S.hidNe0
      hidLt := S.hidLt
      hfresh := fun e he => by change A'.exprValid e at he; rw [hEV] at he; exact S.hfresh e he
      hg18Pow2 := S.hg18Pow2
      hg40Pow2 := S.hg40Pow2
      hlvlOcc := by
        simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hg2p1]
        have := S.hlvlOcc; omega
      henvOcc := by
        simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
        have heq : envHtOccupied st'.mem (g 40) = envHtOccupied m (g 40) := by
          unfold envHtOccupied
          apply List.countP_congr
          intro i hi; rw [List.mem_range] at hi
          have hiu : (UInt32.ofNat i).toNat = i := by
            change i % 2 ^ 32 = i; exact Nat.mod_eq_of_lt (by have := B.envMaskLe; omega)
          have hml := B.envMaskLe
          have ha := envHtAddr_toNat (UInt32.ofNat i) (by omega)
          rw [(read32_eq_of_memAgreeOn hmid (c := envHtAddr (UInt32.ofNat i)) (by omega) (by omega) (by omega)).symm]
        rw [heq]; exact S.henvOcc
      hSortL1Fresh := fun id hid1 hid2 => by
        simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hg2p1] at hid1 ⊢
        have ha := sortL1Addr_toNat id hid2
        rw [(read32_eq_of_memAgreeOn hmid (c := sortL1Addr id) (by omega) (by omega) (by omega)).symm]
        exact S.hSortL1Fresh id (by omega) hid2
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
        have hep : cacheEpochValid (setAt g 2 (g 2 + 1)) (m.read32 ((0x36000000 : UInt32) + (s <<< 4) + 12)) =
            cacheEpochValid g (m.read32 ((0x36000000 : UInt32) + (s <<< 4) + 12)) := by
          unfold cacheEpochValid; simp [setAt]
        rw [(read32_eq_of_memAgreeOn hmid (c := (0x36000000 : UInt32) + (s <<< 4)) (by omega) (by omega) (by omega)).symm,
            (read32_eq_of_memAgreeOn hmid (c := (0x36000000 : UInt32) + (s <<< 4) + 12) (by omega) (by omega) (by omega)).symm, hep]
        exact S.hInferFresh id hid s hs
      hConstLo := fun e he n ls hde => by
        change A'.exprValid e at he; change A'.denoteExpr e = .const n ls at hde
        rw [hEV] at he; rw [hED] at hde
        have hlt := S.f3.arena.expr_valid_lt e he; have hea := exprAddr_toNat e hlt
        have h8 : (exprAddr e + 8).toNat = 0x06800000 + e.toNat * 32 + 8 := by
          rw [UInt32.toNat_add, hea]; have : (8 : UInt32).toNat = 8 := rfl; omega
        have h12 : (exprAddr e + 12).toNat = 0x06800000 + e.toNat * 32 + 12 := by
          rw [UInt32.toNat_add, hea]; have : (12 : UInt32).toNat = 12 := rfl; omega
        dsimp only
        rw [(read32_eq_of_memAgreeOn hmid (c := exprAddr e + 8) (by omega) (by omega) (by omega)).symm,
            (read32_eq_of_memAgreeOn hmid (c := exprAddr e + 12) (by omega) (by omega) (by omega)).symm]
        simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hg2p1]
        rcases S.hConstLo e he n ls hde with h0 | ⟨hlo, hhi, hltL⟩
        · exact Or.inl h0
        · refine Or.inr ⟨hlo, hhi, fun l hl => ?_⟩
          rw [← readU32ListFrom_eq_of_memAgreeOn hmid 0 _ hlo (by have := S.hidLt; omega) (by decide)] at hl
          have := hltL l hl; omega
      hDeclLo := fun slot hs => by
        simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hs ⊢
        have hml := B.envMaskLe; have ha := envHtAddr_toNat slot (by omega)
        rw [(read32_eq_of_memAgreeOn hmid (c := envHtAddr slot) (by omega) (by omega) (by omega)).symm]
        intro hne
        have hdlt := (S.f3.arena.env_ht_sound slot hs hne).1
        have hda := declAddr_toNat _ hdlt; have hdmax : declMaxEntries = 524287 := rfl
        have h8 : (declAddr (m.read32 (envHtAddr slot)) + 8).toNat =
            0x32800000 + (m.read32 (envHtAddr slot)).toNat * 64 + 8 := by
          rw [UInt32.toNat_add, hda]; have : (8 : UInt32).toNat = 8 := rfl; omega
        have h12 : (declAddr (m.read32 (envHtAddr slot)) + 12).toNat =
            0x32800000 + (m.read32 (envHtAddr slot)).toNat * 64 + 12 := by
          rw [UInt32.toNat_add, hda]; have : (12 : UInt32).toNat = 12 := rfl; omega
        rw [(read32_eq_of_memAgreeOn hmid (c := declAddr (m.read32 (envHtAddr slot)) + 8) (by omega) (by omega) (by omega)).symm,
            (read32_eq_of_memAgreeOn hmid (c := declAddr (m.read32 (envHtAddr slot)) + 12) (by omega) (by omega) (by omega)).symm]
        exact S.hDeclLo slot hs hne
    }
    exact ⟨st'.mem, setAt g 2 (g 2 + 1), g 2, .levelIntern hExec .nil,
      B.consumeLevel hsz h60, hS', hNewV, hNewD, hOldL, hEV, hED⟩

/-- **Flagship Level Ingestion Completeness (`level_ingest_complete`)**:
    For **EVERY** `l : VLevel` (`zero`, `succ`, `max`, `imax`, `param`), starting from
    ANY `CompleteState m g env` with `ArenaBudget m g (lvlNodeCount l + lRem) eRem dRem`,
    there exists a real Wasm32 `IngestExec` sequence returning a valid `LevelId` denoting `l`
    and preserving `CompleteState` and all existing levels/expressions! -/
theorem level_ingest_complete :
    ∀ (l : VLevel) {m g env lRem eRem dRem}
      (S : CompleteState m g env)
      (_ : ArenaBudget m g (lvlNodeCount l + lRem) eRem dRem),
      ∃ m' g' lid,
        IngestExec m g m' g' ∧
        ArenaBudget m' g' lRem eRem dRem ∧
        ∃ S' : CompleteState m' g' env,
          S'.f3.arena.lvlValid lid ∧ S'.f3.arena.denoteLevel lid = l ∧
          (∀ x, S.f3.arena.lvlValid x → S'.f3.arena.lvlValid x ∧ S'.f3.arena.denoteLevel x = S.f3.arena.denoteLevel x) ∧
          S'.f3.arena.exprValid = S.f3.arena.exprValid ∧ S'.f3.arena.denoteExpr = S.f3.arena.denoteExpr
  | .zero, _, _, _, _, _, _, S, B =>
      ⟨_, _, 0, .nil, B.mono (by simp [lvlNodeCount]) (Nat.le_refl _) (Nat.le_refl _),
        S, S.f3.arena.lvl_zero_valid, S.f3.arena.lvl_zero_eq,
        fun _ hx => ⟨hx, rfl⟩, rfl, rfl⟩
  | .param n, _, _, _, lRem, _, _, S, B => by
      have B' : ArenaBudget _ _ (lRem + 1) _ _ := B.mono (by simp [lvlNodeCount]; omega) (Nat.le_refl _) (Nat.le_refl _)
      exact level_intern_step_complete S B' (tag := 4) (a := n) (b := 0) (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
  | .succ u, _, _, _, lRem, _, _, S, B => by
      have B1 : ArenaBudget _ _ (lvlNodeCount u + (lRem + 1)) _ _ :=
        B.mono (by simp [lvlNodeCount]; omega) (Nat.le_refl _) (Nat.le_refl _)
      obtain ⟨m1, g1, lu, hE1, B2, S1, hluV, hluD, hOld1, hEV1, hED1⟩ := level_ingest_complete u S B1
      obtain ⟨m2, g2, lid, hE2, B3, S2, hlV, hlD, hOld2, hEV2, hED2⟩ :=
        level_intern_step_complete S1 B2 (tag := 1) (a := lu) (b := 0)
          (Or.inl ⟨rfl, hluV, by rw [hluD]⟩)
      exact ⟨m2, g2, lid, hE1.trans hE2, B3, S2, hlV, hlD,
        fun x hx => let ⟨hx1, hd1⟩ := hOld1 x hx; let ⟨hx2, hd2⟩ := hOld2 x hx1; ⟨hx2, hd2.trans hd1⟩,
        hEV2.trans hEV1, hED2.trans hED1⟩
  | .max u v, _, _, _, lRem, _, _, S, B => by
      have B1 : ArenaBudget _ _ (lvlNodeCount u + (lvlNodeCount v + (lRem + 1))) _ _ :=
        B.mono (by simp [lvlNodeCount]; omega) (Nat.le_refl _) (Nat.le_refl _)
      obtain ⟨m1, g1, lu, hE1, B2, S1, hluV, hluD, hOld1, hEV1, hED1⟩ := level_ingest_complete u S B1
      obtain ⟨m2, g2, lv, hE2, B3, S2, hlvV, hlvD, hOld2, hEV2, hED2⟩ := level_ingest_complete v S1 B2
      obtain ⟨hluV2, hluD2⟩ := hOld2 lu hluV
      obtain ⟨m3, g3, lid, hE3, B4, S3, hlV, hlD, hOld3, hEV3, hED3⟩ :=
        level_intern_step_complete S2 B3 (tag := 2) (a := lu) (b := lv)
          (Or.inr (Or.inl ⟨rfl, hluV2, hlvV, by rw [hluD2, hluD, hlvD]⟩))
      exact ⟨m3, g3, lid, (hE1.trans hE2).trans hE3, B4, S3, hlV, hlD,
        fun x hx =>
          let ⟨hx1, hd1⟩ := hOld1 x hx; let ⟨hx2, hd2⟩ := hOld2 x hx1; let ⟨hx3, hd3⟩ := hOld3 x hx2
          ⟨hx3, hd3.trans (hd2.trans hd1)⟩,
        hEV3.trans (hEV2.trans hEV1), hED3.trans (hED2.trans hED1)⟩
  | .imax u v, _, _, _, lRem, _, _, S, B => by
      have B1 : ArenaBudget _ _ (lvlNodeCount u + (lvlNodeCount v + (lRem + 1))) _ _ :=
        B.mono (by simp [lvlNodeCount]; omega) (Nat.le_refl _) (Nat.le_refl _)
      obtain ⟨m1, g1, lu, hE1, B2, S1, hluV, hluD, hOld1, hEV1, hED1⟩ := level_ingest_complete u S B1
      obtain ⟨m2, g2, lv, hE2, B3, S2, hlvV, hlvD, hOld2, hEV2, hED2⟩ := level_ingest_complete v S1 B2
      obtain ⟨hluV2, hluD2⟩ := hOld2 lu hluV
      obtain ⟨m3, g3, lid, hE3, B4, S3, hlV, hlD, hOld3, hEV3, hED3⟩ :=
        level_intern_step_complete S2 B3 (tag := 3) (a := lu) (b := lv)
          (Or.inr (Or.inr (Or.inl ⟨rfl, hluV2, hlvV, by rw [hluD2, hluD, hlvD]⟩)))
      exact ⟨m3, g3, lid, (hE1.trans hE2).trans hE3, B4, S3, hlV, hlD,
        fun x hx =>
          let ⟨hx1, hd1⟩ := hOld1 x hx; let ⟨hx2, hd2⟩ := hOld2 x hx1; let ⟨hx3, hd3⟩ := hOld3 x hx2
          ⟨hx3, hd3.trans (hd2.trans hd1)⟩,
        hEV3.trans (hEV2.trans hEV1), hED3.trans (hED2.trans hED1)⟩

end Proofs.Completeness
