import Proofs.Completeness.AllocState

/-!
  `Proofs.Completeness.AllocComplete` — General Expression Ingestion Completeness.

  Proves:
  1. `CoreIngestExpr`: the supported Core DTT expression fragment (all 9 `ValidNewExpr`
     constructors: `bvar`, `fvar`, `sort` over ANY `VLevel`, `app`, `lam`, `forallE`,
     `letE`, `proj`, `mdata`).
  2. `expr_alloc_step_complete`: single-step total-correctness completeness for real
     compiled Wasm32 `$expr_alloc_node` (`spec_52.rawBytes`) via `expr_alloc_node_triple`
     + `ArenaValid.extendExpr` (ZERO hash-collision assumptions!).
  3. **`expr_ingest_complete`**: structural induction on ANY Core DTT `e : VExpr`
     within `ArenaBudget`, producing a real Wasm32 `IngestExec` sequence returning a
     valid `ExprId` denoting `e` and preserving `CompleteState`.
-/

namespace Proofs.Completeness

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated.Vertical Generated.All
open Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf Proofs.VerticalMid
open VerticalSoundness Proofs.VerticalF2 VerticalSoundnessF2
open Proofs.VerticalF3 VerticalSoundnessF3 Proofs.InitValid Proofs.ArenaAlloc

/-- Supported Core DTT expression fragment for total-correctness Wasm32 ingestion
    (all 9 `ValidNewExpr` constructors: `bvar`, `fvar`, `sort`, `app`, `lam`, `forallE`,
    `letE`, `proj`, `mdata`, with 32-bit de Bruijn indices). -/
def CoreIngestExpr : VExpr → Prop
  | .bvar idx        => idx + 1 < 2 ^ 32
  | .fvar _          => True
  | .sort _          => True
  | .app fn arg      => CoreIngestExpr fn ∧ CoreIngestExpr arg
  | .lam _ d b _     => CoreIngestExpr d ∧ CoreIngestExpr b
  | .forallE _ d b _ => CoreIngestExpr d ∧ CoreIngestExpr b
  | .letE _ t v b    => CoreIngestExpr t ∧ CoreIngestExpr v ∧ CoreIngestExpr b
  | .proj _ _ inner  => CoreIngestExpr inner
  | .mdata inner     => CoreIngestExpr inner
  | _                => False

/-- Single-step completeness for `$expr_alloc_node` (func 52, `spec_52.rawBytes`)
    with ZERO hash-collision assumptions, preserving `CompleteState` and consuming
    1 expression slot from `ArenaBudget`. -/
theorem expr_alloc_step_complete {m g env lRem eRem dRem}
    (S : CompleteState m g env)
    (B : ArenaBudget m g lRem (eRem + 1) dRem)
    {tag a b c d lbr flags : UInt32} {newExpr : VExpr}
    (hspec : ValidNewExpr S.f3.arena tag a b c d lbr flags newExpr)
    (hnotConst : ∀ n ls, newExpr ≠ .const n ls) :
    ∃ m' g' eid,
      IngestExec m g m' g' ∧
      ArenaBudget m' g' lRem eRem dRem ∧
      ∃ S' : CompleteState m' g' env,
        S'.f3.arena.exprValid eid ∧ S'.f3.arena.denoteExpr eid = newExpr ∧
        S'.f3.arena.lvlValid = S.f3.arena.lvlValid ∧ S'.f3.arena.denoteLevel = S.f3.arena.denoteLevel ∧
        (∀ x, S.f3.arena.exprValid x → S'.f3.arena.exprValid x ∧ S'.f3.arena.denoteExpr x = S.f3.arena.denoteExpr x) := by
  obtain ⟨hnextLt, _⟩ := B.exprStepBounds
  have hTr := expr_alloc_node_triple S.f3.arena tag a b c d 0 lbr flags hspec S.hfmaxAll S.hidLt
  obtain ⟨F, hF⟩ := byteExecRaw_of_triple decode_spec_52 hTr [tag, a, b, c, d, 0, lbr, flags] g m rfl
  obtain ⟨st', hExec, hstk, hgs, hmod, ht, ha', hb', hc', hd', hlbr, hfmaxNew, hfv, hlp, hlpO⟩ :=
    hF F (Nat.le_refl F)
  rw [hstk, hgs] at hExec
  have hmodAlloc : Modifies (ExprAllocModRegion (g 3)) (fun i => i = 3)
      ⟨fun _ => 0, g, m, []⟩ ⟨fun _ => 0, setAt g 3 (g 3 + 1), st'.mem, []⟩ :=
    ⟨hmod.1, fun x hx => hmod.2.1 x (fun hW => hx (exprNodeMod_sub_allocMod (g 3) x.toNat hW)),
     fun i hi => by rw [← hgs]; exact hmod.2.2 i hi⟩
  have he3 := exprAddr_toNat (g 3) S.hidLt
  have hidLtN : (g 3).toNat < 20971519 := S.hidLt
  have hmax : exprMaxEntries = 20971519 := rfl
  have hagLo : memAgreeOn m st'.mem 0x2C (exprAddr (g 3)).toNat :=
    memAgreeOn_of_modifies hmod (fun x h1 h2 hW => by simp only [ExprNodeModRegion] at hW; omega)
  have hagMid : memAgreeOn m st'.mem ((exprAddr (g 3)).toNat + 32) 0x35400000 :=
    memAgreeOn_of_modifies hmod (fun x h1 h2 hW => by simp only [ExprNodeModRegion] at hW; omega)
  have hagHi : memAgreeOn m st'.mem 0x35C00000 0x44000000 :=
    memAgreeOn_of_modifies hmod (fun x h1 h2 hW => by simp only [ExprNodeModRegion] at hW; omega)
  have h60 : st'.mem.read32 60 = m.read32 60 :=
    (read32_eq_of_memAgreeOn hagLo (c := 60) (by decide)
      (by have : (60 : UInt32).toNat = 60 := rfl; omega) (by decide)).symm
  have hg3p1 : (g 3 + 1).toNat = (g 3).toNat + 1 := by
    rw [UInt32.toNat_add]; have : (1 : UInt32).toNat = 1 := rfl; omega
  let A' : ArenaValid st'.mem (setAt g 3 (g 3 + 1)) env [] :=
    Proofs.ArenaAlloc.ArenaValid.extendExpr S.f3.arena rfl S.hidNe0 S.hidLt S.hfresh hspec hmodAlloc
      (fun e he n ls hde => by
        rcases S.hConstLo e he n ls hde with h0 | ⟨hlo, hhi, _⟩
        · exact Or.inl (by rw [h0]; rfl)
        · exact Or.inr (readU32ListFrom_eq_of_memAgreeOn hagLo 0 _ (by omega) hhi (by omega)).symm)
      (fun slot hs hne => by
        rcases S.hDeclLo slot hs hne with h0 | ⟨hlo, hhi⟩
        · exact Or.inl h0
        · exact Or.inr (readU32ListFrom_eq_of_memAgreeOn hagLo 0 _ (by omega) hhi (by omega)).symm)
      (fun lvl hlvl hlv => by
        have ha := sortL1Addr_toNat lvl hlvl
        have h0 := (read32_eq_of_memAgreeOn hagMid (c := sortL1Addr lvl) (by omega) (by omega) (by omega)).symm
        have h4 : st'.mem.read32 (sortL1Addr lvl + 4) = m.read32 (sortL1Addr lvl + 4) := by
          have : (sortL1Addr lvl + 4).toNat = 0x35201800 + lvl.toNat * 8 + 4 := by
            rw [UInt32.toNat_add, ha]; have : (4 : UInt32).toNat = 4 := rfl; omega
          exact (read32_eq_of_memAgreeOn hagMid (c := sortL1Addr lvl + 4) (by omega) (by omega) (by omega)).symm
        dsimp only; rw [h0, h4]; intro hcep
        obtain ⟨hresV, hresD⟩ := S.f3.arena.sort_l1_sound lvl hlvl hlv hcep
        have hne : m.read32 (sortL1Addr lvl + 4) ≠ g 3 := fun h => by
          have := S.hfresh _ hresV; rw [h] at this; omega
        exact ⟨Or.inl hresV, by simp [hne, hresD]⟩)
      (S.hInferFresh (g 3) (Nat.le_refl _))
      ht ha' hb' hc' hd' rfl rfl hlbr hfv hlp
      (fun e he => hlpO e (S.f3.arena.expr_valid_lt e he) (fun h => by have := S.hfresh e he; rw [h] at this; omega))
  let hF3' : F3KernelState st'.mem (setAt g 3 (g 3 + 1)) env := {
    arena := A'
    validEnv := S.f3.validEnv
    hgInit := by simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; exact S.f3.hgInit
    hclean60 := by rw [h60]; exact S.f3.hclean60
    hdidLtCnt := fun slot hs => by
      simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hs ⊢
      have hml := B.envMaskLe; have ha := envHtAddr_toNat slot (by omega)
      rw [(read32_eq_of_memAgreeOn hagMid (c := envHtAddr slot) (by omega) (by omega) (by omega)).symm]
      exact S.f3.hdidLtCnt slot hs
    hAuxDisjExpr := fun e he n ls hde => by
      rcases he with heOld | rfl
      · have hne : e ≠ g 3 := fun h => by have := S.hfresh e heOld; rw [h] at this; omega
        have hdeOld : S.f3.arena.denoteExpr e = .const n ls := by simpa [A', ArenaValid.extendExpr, hne] using hde
        have hlt := S.f3.arena.expr_valid_lt e heOld; have hea := exprAddr_toNat e hlt; have hlt3 := S.hfresh e heOld
        have h8 : (exprAddr e + 8).toNat = 0x06800000 + e.toNat * 32 + 8 := by
          rw [UInt32.toNat_add, hea]; have : (8 : UInt32).toNat = 8 := rfl; omega
        have h12 : (exprAddr e + 12).toNat = 0x06800000 + e.toNat * 32 + 12 := by
          rw [UInt32.toNat_add, hea]; have : (12 : UInt32).toNat = 12 := rfl; omega
        rw [(read32_eq_of_memAgreeOn hagLo (c := exprAddr e + 8) (by omega) (by omega) (by omega)).symm,
            (read32_eq_of_memAgreeOn hagLo (c := exprAddr e + 12) (by omega) (by omega) (by omega)).symm]
        exact S.f3.hAuxDisjExpr e heOld n ls hdeOld
      · exact absurd (by simpa [A', ArenaValid.extendExpr] using hde) (hnotConst n ls)
    hAuxDisjDecl := fun slot hs => by
      simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hs ⊢
      have hml := B.envMaskLe; have ha := envHtAddr_toNat slot (by omega)
      rw [(read32_eq_of_memAgreeOn hagMid (c := envHtAddr slot) (by omega) (by omega) (by omega)).symm]
      intro hne
      have hdlt := (S.f3.arena.env_ht_sound slot hs hne).1
      have hda := declAddr_toNat _ hdlt; have hdmax : declMaxEntries = 524287 := rfl
      have h8 : (declAddr (m.read32 (envHtAddr slot)) + 8).toNat =
          0x32800000 + (m.read32 (envHtAddr slot)).toNat * 64 + 8 := by
        rw [UInt32.toNat_add, hda]; have : (8 : UInt32).toNat = 8 := rfl; omega
      have h12 : (declAddr (m.read32 (envHtAddr slot)) + 12).toNat =
          0x32800000 + (m.read32 (envHtAddr slot)).toNat * 64 + 12 := by
        rw [UInt32.toNat_add, hda]; have : (12 : UInt32).toNat = 12 := rfl; omega
      rw [(read32_eq_of_memAgreeOn hagMid (c := declAddr (m.read32 (envHtAddr slot)) + 8) (by omega) (by omega) (by omega)).symm,
          (read32_eq_of_memAgreeOn hagMid (c := declAddr (m.read32 (envHtAddr slot)) + 12) (by omega) (by omega) (by omega)).symm]
      exact S.f3.hAuxDisjDecl slot hs hne
  }
  let hS' : CompleteState st'.mem (setAt g 3 (g 3 + 1)) env := {
    f3 := hF3'
    hfmaxAll := fun e he => by
      rcases he with heOld | rfl
      · have hlt := S.f3.arena.expr_valid_lt e heOld; have hea := exprAddr_toNat e hlt; have hlt3 := S.hfresh e heOld
        have h28 : (exprAddr e + 28).toNat = 0x06800000 + e.toNat * 32 + 28 := by
          rw [UInt32.toNat_add, hea]; have : (28 : UInt32).toNat = 28 := rfl; omega
        unfold FmaxBitInv
        rw [(read32_eq_of_memAgreeOn hagLo (c := exprAddr e + 28) (by omega) (by omega) (by omega)).symm]
        exact S.hfmaxAll e heOld
      · exact hfmaxNew
    hidNe0 := by
      simp only [setAt, beq_self_eq_true, ↓reduceIte]
      intro h0; have := congrArg UInt32.toNat h0; rw [hg3p1] at this; simp at this
    hidLt := by simp only [setAt, beq_self_eq_true, ↓reduceIte]; exact hnextLt
    hfresh := fun e he => by
      simp only [setAt, beq_self_eq_true, ↓reduceIte, hg3p1]
      rcases he with heOld | rfl
      · have := S.hfresh e heOld; omega
      · omega
    hg18Pow2 := S.hg18Pow2
    hg40Pow2 := S.hg40Pow2
    hlvlOcc := by
      simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
      have heq : lvlHtOccupied st'.mem (g 18) = lvlHtOccupied m (g 18) := by
        unfold lvlHtOccupied
        apply List.countP_congr
        intro i hi; rw [List.mem_range] at hi
        have hml := B.lvlMaskLe
        have hiu : (UInt32.ofNat i).toNat = i := by
          change i % 2 ^ 32 = i; exact Nat.mod_eq_of_lt (by omega)
        have ha := lvlHtAddr_toNat (UInt32.ofNat i) (by omega)
        rw [(read32_eq_of_memAgreeOn hagLo (c := lvlHtAddr (UInt32.ofNat i)) (by omega) (by omega) (by omega)).symm]
      rw [heq]; exact S.hlvlOcc
    henvOcc := by
      simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
      have heq : envHtOccupied st'.mem (g 40) = envHtOccupied m (g 40) := by
        unfold envHtOccupied
        apply List.countP_congr
        intro i hi; rw [List.mem_range] at hi
        have hml := B.envMaskLe
        have hiu : (UInt32.ofNat i).toNat = i := by
          change i % 2 ^ 32 = i; exact Nat.mod_eq_of_lt (by omega)
        have ha := envHtAddr_toNat (UInt32.ofNat i) (by omega)
        rw [(read32_eq_of_memAgreeOn hagMid (c := envHtAddr (UInt32.ofNat i)) (by omega) (by omega) (by omega)).symm]
      rw [heq]; exact S.henvOcc
    hSortL1Fresh := fun id hid1 hid2 => by
      simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hid1 ⊢
      have ha := sortL1Addr_toNat id hid2
      rw [(read32_eq_of_memAgreeOn hagMid (c := sortL1Addr id) (by omega) (by omega) (by omega)).symm]
      exact S.hSortL1Fresh id hid1 hid2
    hInferFresh := fun id hid s hs => by
      simp only [setAt, beq_self_eq_true, ↓reduceIte, hg3p1] at hid ⊢
      have hca : ((0x36000000 : UInt32) + (s <<< 4)).toNat = 0x36000000 + s.toNat * 16 := by
        rw [UInt32.toNat_add, UInt32.toNat_shiftLeft]
        have : (4 : UInt32).toNat % 32 = 4 := by decide
        have : (0x36000000 : UInt32).toNat = 0x36000000 := by decide
        rw [‹(4 : UInt32).toNat % 32 = 4›, ‹(0x36000000 : UInt32).toNat = 0x36000000›, Nat.shiftLeft_eq]
        simp only [Nat.pow_succ, Nat.pow_zero]; omega
      have h12 : ((0x36000000 : UInt32) + (s <<< 4) + 12).toNat = 0x36000000 + s.toNat * 16 + 12 := by
        rw [UInt32.toNat_add, hca]; have : (12 : UInt32).toNat = 12 := rfl; omega
      have hep : cacheEpochValid (setAt g 3 (g 3 + 1)) (m.read32 ((0x36000000 : UInt32) + (s <<< 4) + 12)) =
          cacheEpochValid g (m.read32 ((0x36000000 : UInt32) + (s <<< 4) + 12)) := by
        unfold cacheEpochValid; simp [setAt]
      rw [(read32_eq_of_memAgreeOn hagHi (c := (0x36000000 : UInt32) + (s <<< 4)) (by omega) (by omega) (by omega)).symm,
          (read32_eq_of_memAgreeOn hagHi (c := (0x36000000 : UInt32) + (s <<< 4) + 12) (by omega) (by omega) (by omega)).symm, hep]
      exact S.hInferFresh id (by omega) s hs
    hConstLo := fun e he n ls hde => by
      rcases he with heOld | rfl
      · have hne : e ≠ g 3 := fun h => by have := S.hfresh e heOld; rw [h] at this; omega
        have hdeOld : S.f3.arena.denoteExpr e = .const n ls := by
          simpa [hF3', A', Proofs.ArenaAlloc.ArenaValid.extendExpr, hne] using hde
        have hlt := S.f3.arena.expr_valid_lt e heOld; have hea := exprAddr_toNat e hlt; have hlt3 := S.hfresh e heOld
        have h8 : (exprAddr e + 8).toNat = 0x06800000 + e.toNat * 32 + 8 := by
          rw [UInt32.toNat_add, hea]; have : (8 : UInt32).toNat = 8 := rfl; omega
        have h12 : (exprAddr e + 12).toNat = 0x06800000 + e.toNat * 32 + 12 := by
          rw [UInt32.toNat_add, hea]; have : (12 : UInt32).toNat = 12 := rfl; omega
        dsimp only
        rw [(read32_eq_of_memAgreeOn hagLo (c := exprAddr e + 8) (by omega) (by omega) (by omega)).symm,
            (read32_eq_of_memAgreeOn hagLo (c := exprAddr e + 12) (by omega) (by omega) (by omega)).symm]
        simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
        rcases S.hConstLo e heOld n ls hdeOld with h0 | ⟨hlo, hhi, hltL⟩
        · exact Or.inl h0
        · have he3' := exprAddr_toNat (g 3 + 1) hnextLt
          refine Or.inr ⟨hlo, by rw [he3', hg3p1]; rw [he3] at hhi; omega, fun l hl => ?_⟩
          rw [← readU32ListFrom_eq_of_memAgreeOn hagLo 0 _ (by omega) hhi (by omega)] at hl
          exact hltL l hl
      · exact absurd (by simpa [hF3', A', Proofs.ArenaAlloc.ArenaValid.extendExpr] using hde) (hnotConst n ls)
    hDeclLo := fun slot hs => by
      simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hs ⊢
      have hml := B.envMaskLe; have ha := envHtAddr_toNat slot (by omega)
      rw [(read32_eq_of_memAgreeOn hagMid (c := envHtAddr slot) (by omega) (by omega) (by omega)).symm]
      intro hne
      have hdlt := (S.f3.arena.env_ht_sound slot hs hne).1
      have hda := declAddr_toNat _ hdlt; have hdmax : declMaxEntries = 524287 := rfl
      have h8 : (declAddr (m.read32 (envHtAddr slot)) + 8).toNat =
          0x32800000 + (m.read32 (envHtAddr slot)).toNat * 64 + 8 := by
        rw [UInt32.toNat_add, hda]; have : (8 : UInt32).toNat = 8 := rfl; omega
      have h12 : (declAddr (m.read32 (envHtAddr slot)) + 12).toNat =
          0x32800000 + (m.read32 (envHtAddr slot)).toNat * 64 + 12 := by
        rw [UInt32.toNat_add, hda]; have : (12 : UInt32).toNat = 12 := rfl; omega
      rw [(read32_eq_of_memAgreeOn hagMid (c := declAddr (m.read32 (envHtAddr slot)) + 8) (by omega) (by omega) (by omega)).symm,
          (read32_eq_of_memAgreeOn hagMid (c := declAddr (m.read32 (envHtAddr slot)) + 12) (by omega) (by omega) (by omega)).symm]
      rcases S.hDeclLo slot hs hne with h0 | ⟨hlo, hhi⟩
      · exact Or.inl h0
      · have he3' := exprAddr_toNat (g 3 + 1) hnextLt
        exact Or.inr ⟨hlo, by rw [he3', hg3p1]; rw [he3] at hhi; omega⟩
  }
  exact ⟨st'.mem, setAt g 3 (g 3 + 1), g 3, .exprAlloc hExec .nil, B.consumeExpr hmod.1 h60, hS',
    Or.inr rfl, by simp [hS', hF3', A', Proofs.ArenaAlloc.ArenaValid.extendExpr], rfl, rfl,
    fun x hx => ⟨Or.inl hx, by
      have hne : x ≠ g 3 := fun h => by have := S.hfresh x hx; rw [h] at this; omega
      simp [hS', hF3', A', Proofs.ArenaAlloc.ArenaValid.extendExpr, hne]⟩⟩

/-- **Flagship Expression Ingestion Completeness (`expr_ingest_complete`)**:
    For **EVERY** Core DTT expression `e : VExpr` satisfying `CoreIngestExpr e`
    (`bvar`, `fvar`, `sort` over ANY `VLevel`, `app`, `lam`, `forallE`, `letE`, `proj`, `mdata`),
    starting from ANY `CompleteState m g env` with
    `ArenaBudget m g (exprLvlNeed e + lRem) (exprNodeNeed e + eRem) dRem`,
    there exists a real Wasm32 `IngestExec` sequence returning a valid `ExprId` denoting `e`
    and preserving `CompleteState` and all previously valid levels & expressions! -/
theorem expr_ingest_complete :
    ∀ (e : VExpr) (_ : CoreIngestExpr e) {m g env lRem eRem dRem}
      (S : CompleteState m g env)
      (_ : ArenaBudget m g (exprLvlNeed e + lRem) (exprNodeNeed e + eRem) dRem),
      ∃ m' g' eid,
        IngestExec m g m' g' ∧
        ArenaBudget m' g' lRem eRem dRem ∧
        ∃ S' : CompleteState m' g' env,
          S'.f3.arena.exprValid eid ∧ S'.f3.arena.denoteExpr eid = e ∧
          (∀ x, S.f3.arena.lvlValid x → S'.f3.arena.lvlValid x ∧ S'.f3.arena.denoteLevel x = S.f3.arena.denoteLevel x) ∧
          (∀ x, S.f3.arena.exprValid x → S'.f3.arena.exprValid x ∧ S'.f3.arena.denoteExpr x = S.f3.arena.denoteExpr x)
  | .bvar idx, hCore, _, _, _, lRem, eRem, dRem, S, B => by
      have hlt : (UInt32.ofNat idx).toNat = idx := by
        change idx % 2 ^ 32 = idx; exact Nat.mod_eq_of_lt (by unfold CoreIngestExpr at hCore; omega)
      have B' : ArenaBudget _ _ lRem (eRem + 1) dRem :=
        B.mono (by simp [exprLvlNeed]) (by simp [exprNodeNeed]; omega) (Nat.le_refl _)
      obtain ⟨m', g', eid, hE, B1, S', heV, heD, hLV, hLD, hOldE⟩ :=
        expr_alloc_step_complete S B' (tag := 0) (a := UInt32.ofNat idx) (b := 0) (c := 0) (d := 0)
          (lbr := UInt32.ofNat idx + 1) (flags := 0)
          (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, by rw [hlt]; exact hCore, rfl, by rw [hlt]⟩)
          (fun _ _ h => by cases h)
      exact ⟨m', g', eid, hE, B1, S', heV, heD, fun x hx => ⟨hLV ▸ hx, by rw [hLD]⟩, hOldE⟩
  | .fvar fid, _, _, _, _, lRem, eRem, dRem, S, B => by
      have B' : ArenaBudget _ _ lRem (eRem + 1) dRem :=
        B.mono (by simp [exprLvlNeed]) (by simp [exprNodeNeed]; omega) (Nat.le_refl _)
      obtain ⟨m', g', eid, hE, B1, S', heV, heD, hLV, hLD, hOldE⟩ :=
        expr_alloc_step_complete S B' (tag := 1) (a := fid) (b := 0) (c := 0) (d := 0) (lbr := 0) (flags := 0)
          (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)) (fun _ _ h => by cases h)
      exact ⟨m', g', eid, hE, B1, S', heV, heD, fun x hx => ⟨hLV ▸ hx, by rw [hLD]⟩, hOldE⟩
  | .sort u, _, _, _, _, lRem, eRem, dRem, S, B => by
      have B1 : ArenaBudget _ _ (lvlNodeCount u + lRem) (eRem + 1) dRem :=
        B.mono (by simp [exprLvlNeed]) (by simp [exprNodeNeed]; omega) (Nat.le_refl _)
      obtain ⟨m1, g1, lu, hE1, B2, S1, hluV, hluD, hOldL1, hEV1, hED1⟩ := level_ingest_complete u S B1
      let fl : UInt32 := if u.hasParam then 2 else 0
      have hfl : (((fl >>> 1) &&& 1) != 0) = (S1.f3.arena.denoteLevel lu).hasParam := by
        rw [hluD]; cases hp : u.hasParam <;> simp [fl, hp]
      obtain ⟨m2, g2, eid, hE2, B3, S2, heV, heD, hLV2, hLD2, hOldE2⟩ :=
        expr_alloc_step_complete S1 B2 (tag := 2) (a := lu) (b := 0) (c := 0) (d := 0) (lbr := 0) (flags := fl)
          (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, hluV, hfl, by rw [hluD]⟩)))
          (fun _ _ h => by cases h)
      exact ⟨m2, g2, eid, hE1.trans hE2, B3, S2, heV, heD,
        fun x hx => let ⟨hx1, hd1⟩ := hOldL1 x hx; ⟨hLV2 ▸ hx1, by rw [hLD2, hd1]⟩,
        fun x hx => let ⟨hx2, hd2⟩ := hOldE2 x (hEV1 ▸ hx); ⟨hx2, by rw [hd2, hED1]⟩⟩
  | .app fn arg, ⟨hFn, hArg⟩, _, _, _, lRem, eRem, dRem, S, B => by
      have B1 : ArenaBudget _ _ (exprLvlNeed fn + (exprLvlNeed arg + lRem))
          (exprNodeNeed fn + (exprNodeNeed arg + (eRem + 1))) dRem :=
        B.mono (by simp [exprLvlNeed]; omega) (by simp [exprNodeNeed]; omega) (Nat.le_refl _)
      obtain ⟨m1, g1, efn, hE1, B2, S1, hfnV, hfnD, hL1, hO1⟩ := expr_ingest_complete fn hFn S B1
      obtain ⟨m2, g2, earg, hE2, B3, S2, hargV, hargD, hL2, hO2⟩ := expr_ingest_complete arg hArg S1 B2
      obtain ⟨hfnV2, hfnD2⟩ := hO2 efn hfnV
      obtain ⟨m3, g3, eid, hE3, B4, S3, heV, heD, hLV3, hLD3, hO3⟩ :=
        expr_alloc_step_complete S2 B3 (tag := 4) (a := efn) (b := earg) (c := 0) (d := 0) (lbr := 0) (flags := 0)
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, hfnV2, hargV, by rw [hfnD2, hfnD, hargD]⟩))))
          (fun _ _ h => by cases h)
      exact ⟨m3, g3, eid, (hE1.trans hE2).trans hE3, B4, S3, heV, heD,
        fun x hx => let ⟨hx1, hd1⟩ := hL1 x hx; let ⟨hx2, hd2⟩ := hL2 x hx1; ⟨hLV3 ▸ hx2, by rw [hLD3, hd2, hd1]⟩,
        fun x hx => let ⟨hx1, hd1⟩ := hO1 x hx; let ⟨hx2, hd2⟩ := hO2 x hx1; let ⟨hx3, hd3⟩ := hO3 x hx2; ⟨hx3, hd3.trans (hd2.trans hd1)⟩⟩
  | .lam n dom body bi, ⟨hD, hB⟩, _, _, _, lRem, eRem, dRem, S, B => by
      have B1 : ArenaBudget _ _ (exprLvlNeed dom + (exprLvlNeed body + lRem))
          (exprNodeNeed dom + (exprNodeNeed body + (eRem + 1))) dRem :=
        B.mono (by simp [exprLvlNeed]; omega) (by simp [exprNodeNeed]; omega) (Nat.le_refl _)
      obtain ⟨m1, g1, ed, hE1, B2, S1, hdV, hdD, hL1, hO1⟩ := expr_ingest_complete dom hD S B1
      obtain ⟨m2, g2, eb, hE2, B3, S2, hbV, hbD, hL2, hO2⟩ := expr_ingest_complete body hB S1 B2
      obtain ⟨hdV2, hdD2⟩ := hO2 ed hdV
      obtain ⟨m3, g3, eid, hE3, B4, S3, heV, heD, hLV3, hLD3, hO3⟩ :=
        expr_alloc_step_complete S2 B3 (tag := 5) (a := n) (b := ed) (c := eb) (d := bi) (lbr := 0) (flags := 0)
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hdV2, hbV, by rw [hdD2, hdD, hbD]⟩)))))
          (fun _ _ h => by cases h)
      exact ⟨m3, g3, eid, (hE1.trans hE2).trans hE3, B4, S3, heV, heD,
        fun x hx => let ⟨hx1, hd1⟩ := hL1 x hx; let ⟨hx2, hd2⟩ := hL2 x hx1; ⟨hLV3 ▸ hx2, by rw [hLD3, hd2, hd1]⟩,
        fun x hx => let ⟨hx1, hd1⟩ := hO1 x hx; let ⟨hx2, hd2⟩ := hO2 x hx1; let ⟨hx3, hd3⟩ := hO3 x hx2; ⟨hx3, hd3.trans (hd2.trans hd1)⟩⟩
  | .forallE n dom body bi, ⟨hD, hB⟩, _, _, _, lRem, eRem, dRem, S, B => by
      have B1 : ArenaBudget _ _ (exprLvlNeed dom + (exprLvlNeed body + lRem))
          (exprNodeNeed dom + (exprNodeNeed body + (eRem + 1))) dRem :=
        B.mono (by simp [exprLvlNeed]; omega) (by simp [exprNodeNeed]; omega) (Nat.le_refl _)
      obtain ⟨m1, g1, ed, hE1, B2, S1, hdV, hdD, hL1, hO1⟩ := expr_ingest_complete dom hD S B1
      obtain ⟨m2, g2, eb, hE2, B3, S2, hbV, hbD, hL2, hO2⟩ := expr_ingest_complete body hB S1 B2
      obtain ⟨hdV2, hdD2⟩ := hO2 ed hdV
      obtain ⟨m3, g3, eid, hE3, B4, S3, heV, heD, hLV3, hLD3, hO3⟩ :=
        expr_alloc_step_complete S2 B3 (tag := 6) (a := n) (b := ed) (c := eb) (d := bi) (lbr := 0) (flags := 0)
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hdV2, hbV, by rw [hdD2, hdD, hbD]⟩))))))
          (fun _ _ h => by cases h)
      exact ⟨m3, g3, eid, (hE1.trans hE2).trans hE3, B4, S3, heV, heD,
        fun x hx => let ⟨hx1, hd1⟩ := hL1 x hx; let ⟨hx2, hd2⟩ := hL2 x hx1; ⟨hLV3 ▸ hx2, by rw [hLD3, hd2, hd1]⟩,
        fun x hx => let ⟨hx1, hd1⟩ := hO1 x hx; let ⟨hx2, hd2⟩ := hO2 x hx1; let ⟨hx3, hd3⟩ := hO3 x hx2; ⟨hx3, hd3.trans (hd2.trans hd1)⟩⟩
  | .letE n ty val body, ⟨hT, hV, hB⟩, _, _, _, lRem, eRem, dRem, S, B => by
      have B1 : ArenaBudget _ _ (exprLvlNeed ty + (exprLvlNeed val + (exprLvlNeed body + lRem)))
          (exprNodeNeed ty + (exprNodeNeed val + (exprNodeNeed body + (eRem + 1)))) dRem :=
        B.mono (by simp [exprLvlNeed]; omega) (by simp [exprNodeNeed]; omega) (Nat.le_refl _)
      obtain ⟨m1, g1, et, hE1, B2, S1, htV, htD, hL1, hO1⟩ := expr_ingest_complete ty hT S B1
      obtain ⟨m2, g2, ev, hE2, B3, S2, hvV, hvD, hL2, hO2⟩ := expr_ingest_complete val hV S1 B2
      obtain ⟨m3, g3, eb, hE3, B4, S3, hbV, hbD, hL3, hO3⟩ := expr_ingest_complete body hB S2 B3
      obtain ⟨htV2, htD2⟩ := hO2 et htV
      obtain ⟨htV3, htD3⟩ := hO3 et htV2
      obtain ⟨hvV3, hvD3⟩ := hO3 ev hvV
      obtain ⟨m4, g4, eid, hE4, B5, S4, heV, heD, hLV4, hLD4, hO4⟩ :=
        expr_alloc_step_complete S3 B4 (tag := 7) (a := n) (b := et) (c := ev) (d := eb) (lbr := 0) (flags := 0)
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, htV3, hvV3, hbV, by rw [htD3, htD2, htD, hvD3, hvD, hbD]⟩)))))))
          (fun _ _ h => by cases h)
      exact ⟨m4, g4, eid, ((hE1.trans hE2).trans hE3).trans hE4, B5, S4, heV, heD,
        fun x hx => let ⟨hx1, hd1⟩ := hL1 x hx; let ⟨hx2, hd2⟩ := hL2 x hx1; let ⟨hx3, hd3⟩ := hL3 x hx2; ⟨hLV4 ▸ hx3, by rw [hLD4, hd3, hd2, hd1]⟩,
        fun x hx => let ⟨hx1, hd1⟩ := hO1 x hx; let ⟨hx2, hd2⟩ := hO2 x hx1; let ⟨hx3, hd3⟩ := hO3 x hx2; let ⟨hx4, hd4⟩ := hO4 x hx3; ⟨hx4, hd4.trans (hd3.trans (hd2.trans hd1))⟩⟩
  | .proj sn idx inner, hIn, _, _, _, lRem, eRem, dRem, S, B => by
      have B1 : ArenaBudget _ _ (exprLvlNeed inner + lRem) (exprNodeNeed inner + (eRem + 1)) dRem :=
        B.mono (by simp [exprLvlNeed]) (by simp [exprNodeNeed]; omega) (Nat.le_refl _)
      obtain ⟨m1, g1, ei, hE1, B2, S1, hiV, hiD, hL1, hO1⟩ := expr_ingest_complete inner hIn S B1
      obtain ⟨m2, g2, eid, hE2, B3, S2, heV, heD, hLV2, hLD2, hO2⟩ :=
        expr_alloc_step_complete S1 B2 (tag := 10) (a := sn) (b := idx) (c := ei) (d := 0) (lbr := 0) (flags := 0)
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hiV, by rw [hiD]⟩))))))))
          (fun _ _ h => by cases h)
      exact ⟨m2, g2, eid, hE1.trans hE2, B3, S2, heV, heD,
        fun x hx => let ⟨hx1, hd1⟩ := hL1 x hx; ⟨hLV2 ▸ hx1, by rw [hLD2, hd1]⟩,
        fun x hx => let ⟨hx1, hd1⟩ := hO1 x hx; let ⟨hx2, hd2⟩ := hO2 x hx1; ⟨hx2, hd2.trans hd1⟩⟩
  | .mdata inner, hIn, _, _, _, lRem, eRem, dRem, S, B => by
      have B1 : ArenaBudget _ _ (exprLvlNeed inner + lRem) (exprNodeNeed inner + (eRem + 1)) dRem :=
        B.mono (by simp [exprLvlNeed]) (by simp [exprNodeNeed]; omega) (Nat.le_refl _)
      obtain ⟨m1, g1, ei, hE1, B2, S1, hiV, hiD, hL1, hO1⟩ := expr_ingest_complete inner hIn S B1
      obtain ⟨m2, g2, eid, hE2, B3, S2, heV, heD, hLV2, hLD2, hO2⟩ :=
        expr_alloc_step_complete S1 B2 (tag := 11) (a := ei) (b := 0) (c := 0) (d := 0) (lbr := 0) (flags := 0)
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, hiV, by rw [hiD]⟩))))))))
          (fun _ _ h => by cases h)
      exact ⟨m2, g2, eid, hE1.trans hE2, B3, S2, heV, heD,
        fun x hx => let ⟨hx1, hd1⟩ := hL1 x hx; ⟨hLV2 ▸ hx1, by rw [hLD2, hd1]⟩,
        fun x hx => let ⟨hx1, hd1⟩ := hO1 x hx; let ⟨hx2, hd2⟩ := hO2 x hx1; ⟨hx2, hd2.trans hd1⟩⟩

-- =============================================================================
-- 4. Universe-Parameter Absence & Core DTT Declaration Predicate
-- =============================================================================

theorem VLevel.no_param_of_paramsOk_nil :
    ∀ u : VLevel, u.paramsOk [] → u.hasParam = false
  | .zero, _ => rfl
  | .succ u, h => VLevel.no_param_of_paramsOk_nil u h
  | .max u v, ⟨hu, hv⟩ => by
      simp [VLevel.hasParam, VLevel.no_param_of_paramsOk_nil u hu, VLevel.no_param_of_paramsOk_nil v hv]
  | .imax u v, ⟨hu, hv⟩ => by
      simp [VLevel.hasParam, VLevel.no_param_of_paramsOk_nil u hu, VLevel.no_param_of_paramsOk_nil v hv]
  | .param _, h => by simp [VLevel.paramsOk] at h

theorem VExpr.no_lp_of_lparamsOk_nil :
    ∀ e : VExpr, e.lparamsOk [] → e.hasLevelParam = false
  | .bvar _, _ | .fvar _, _ | .litNat _ _ _, _ | .litStr _, _ => rfl
  | .sort u, h => VLevel.no_param_of_paramsOk_nil u h
  | .const _ ls, h => by
      simp only [VExpr.hasLevelParam, List.any_eq_false]
      intro u hu; rw [VLevel.no_param_of_paramsOk_nil u (h u hu)]; decide
  | .app fn arg, ⟨h1, h2⟩ => by
      simp [VExpr.hasLevelParam, VExpr.no_lp_of_lparamsOk_nil fn h1, VExpr.no_lp_of_lparamsOk_nil arg h2]
  | .lam _ d b _, ⟨h1, h2⟩ => by
      simp [VExpr.hasLevelParam, VExpr.no_lp_of_lparamsOk_nil d h1, VExpr.no_lp_of_lparamsOk_nil b h2]
  | .forallE _ d b _, ⟨h1, h2⟩ => by
      simp [VExpr.hasLevelParam, VExpr.no_lp_of_lparamsOk_nil d h1, VExpr.no_lp_of_lparamsOk_nil b h2]
  | .letE _ t v b, ⟨h1, h2, h3⟩ => by
      simp [VExpr.hasLevelParam, VExpr.no_lp_of_lparamsOk_nil t h1,
            VExpr.no_lp_of_lparamsOk_nil v h2, VExpr.no_lp_of_lparamsOk_nil b h3]
  | .proj _ _ i, h => VExpr.no_lp_of_lparamsOk_nil i h
  | .mdata i, h => VExpr.no_lp_of_lparamsOk_nil i h

/-- Supported Core DTT declaration fragment (`axiom`, `defn`, `thm` with `lparams = []`,
    name within the 2M name table, and `CoreIngestExpr` type & value). -/
def CoreDttDecl : VDecl → Prop
  | .axiom name lps ty        => lps = [] ∧ name.toNat < 2097151 ∧ CoreIngestExpr ty
  | .defn name lps ty val _   => lps = [] ∧ name.toNat < 2097151 ∧ CoreIngestExpr ty ∧ CoreIngestExpr val
  | .thm name lps ty val      => lps = [] ∧ name.toNat < 2097151 ∧ CoreIngestExpr ty ∧ CoreIngestExpr val
  | _                         => False

/-- Canonical `$chk_add_decl` kind code for a `CoreDttDecl`. -/
def declKind : VDecl → UInt32
  | .axiom _ _ _      => 1
  | .defn _ _ _ _ _   => 2
  | .thm _ _ _ _      => 3
  | _                 => 0

/-- Canonical `$chk_add_decl` hints field for a `CoreDttDecl`. -/
def declHints : VDecl → UInt32
  | .defn _ _ _ _ h => h
  | _               => 0

/-- Canonical `$chk_add_decl` `reqProp` flag (`1` for `thm`, `0` otherwise). -/
def declReqProp : VDecl → UInt32
  | .thm _ _ _ _ => 1
  | _            => 0

end Proofs.Completeness
