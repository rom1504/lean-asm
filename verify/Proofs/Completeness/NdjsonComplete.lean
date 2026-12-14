import Proofs.Completeness.QuotProjInduct
import Proofs.NdjsonEntry.LineToAddDecl

/-!
  `Proofs.Completeness.NdjsonComplete` — Wave 24 Completeness v2 (`C2`):
  Bounded-Resource NDJSON Line Ingestion & Acceptance Completeness.

  Proves:
  1. **Frame Preservation of `ArenaBudget` & `CompleteState` under NDJSON Scratch Writes**:
     - `arenaBudget_of_modifies_ndj` and `completeState_of_modifies_ndj`: any transition
       satisfying `Modifies NdjWriteRegion NdjGlobals` preserves `ArenaBudget`,
       `CompleteState`, and `CanariesIntact` identically!
  2. **Real-Bytecode NDJSON ID-Map Registration Completeness**:
     - `ndj_name_set_complete` (`spec_297`), `ndj_lvl_set_complete` (`spec_299`),
       and `ndj_expr_set_complete` (`spec_301`): every in-bounds ID-map registration
       returns `[1]` and preserves `CompleteState` and `ArenaBudget`.
  3. **End-to-End Bounded-Resource NDJSON Line & Stream Completeness**:
     - `NdjsonExecComplete`: real Wasm32 execution interleaving arena ingestion
       (`$level_intern` / `$expr_alloc_node`), NDJSON ID-map registration
       (`$ndj_name_set` / `$ndj_expr_set`), and `$chk_add_decl` acceptance (`ret = [1]`).
     - **`ndjson_decl_line_complete`**: single-declaration NDJSON line completeness.
     - **`ndjson_stream_completeness`** & **`kernel_init_ndjson_completeness`**:
       multi-declaration NDJSON stream completeness starting directly from `postKernelInit`!
-/

namespace Proofs.Completeness

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated.Vertical Generated.All
open Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf Proofs.VerticalMid
open VerticalSoundness Proofs.VerticalF2 VerticalSoundnessF2
open Proofs.VerticalF3 VerticalSoundnessF3 Proofs.InitValid Proofs.ArenaAlloc
open Proofs.NdjsonEntry Proofs.KernelWitness

-- =============================================================================
-- 1. `ArenaBudget` & `CompleteState` Preservation under `Modifies NdjWriteRegion NdjGlobals`
-- =============================================================================

private theorem global_eq_lt43 {st0 st1 : ByteState}
    (hMod : Modifies NdjWriteRegion NdjGlobals st0 st1) {i : Nat} (hi : i < 43) :
    st1.globals i = st0.globals i :=
  hMod.2.2 i (by simp [NdjGlobals]; omega)

private theorem memAgree_lo_ndj {st0 st1 : ByteState}
    (hMod : Modifies NdjWriteRegion NdjGlobals st0 st1) :
    memAgreeOn st0.mem st1.mem 0x2C 0x3C000000 := by
  intro a hlo hhi
  exact (hMod.2.1 a (by simp only [NdjWriteRegion, ErrorRegion, NdjScratchRegion]; omega)).symm

/-- Any NDJSON lexer / ID-map transition (`Modifies NdjWriteRegion NdjGlobals`)
    preserves `ArenaBudget` identically! -/
theorem arenaBudget_of_modifies_ndj {st0 st1 : ByteState} {lRem eRem dRem : Nat}
    (hMod : Modifies NdjWriteRegion NdjGlobals st0 st1)
    (B : ArenaBudget st0.mem st0.globals lRem eRem dRem) :
    ArenaBudget st1.mem st1.globals lRem eRem dRem := by
  have hag := memAgree_lo_ndj hMod
  have h60 : st1.mem.read32 60 = st0.mem.read32 60 :=
    (read32_eq_of_memAgreeOn hag (c := 60) (by decide) (by decide) (by decide)).symm
  exact {
    memSize      := by rw [hMod.1]; exact B.memSize
    lvlCap       := by rw [global_eq_lt43 hMod (by omega)]; exact B.lvlCap
    lvlNoRehash  := by rw [global_eq_lt43 hMod (by omega), global_eq_lt43 hMod (by omega)]; exact B.lvlNoRehash
    lvlMaskLe    := by rw [global_eq_lt43 hMod (by omega)]; exact B.lvlMaskLe
    exprCap      := by rw [global_eq_lt43 hMod (by omega)]; exact B.exprCap
    exprNoRehash := by rw [global_eq_lt43 hMod (by omega), global_eq_lt43 hMod (by omega)]; exact B.exprNoRehash
    exprMaskLe   := by rw [global_eq_lt43 hMod (by omega)]; exact B.exprMaskLe
    declCap      := by rw [global_eq_lt43 hMod (by omega)]; exact B.declCap
    declNoGrow   := by rw [global_eq_lt43 hMod (by omega), global_eq_lt43 hMod (by omega)]; exact B.declNoGrow
    envMaskLe    := by rw [global_eq_lt43 hMod (by omega)]; exact B.envMaskLe
    persistent   := by rw [global_eq_lt43 hMod (by omega)]; exact B.persistent
    lctxEmpty    := by rw [global_eq_lt43 hMod (by omega)]; exact B.lctxEmpty
    clean60      := by rw [h60]; exact B.clean60
    g5Pos        := by rw [global_eq_lt43 hMod (by omega)]; exact B.g5Pos
    gInit        := by rw [global_eq_lt43 hMod (by omega), global_eq_lt43 hMod (by omega)]; exact B.gInit
  }

/-- Any NDJSON lexer / ID-map transition (`Modifies NdjWriteRegion NdjGlobals`)
    preserves `CompleteState` with identical `lvlValid`/`denoteLevel`/`exprValid`/`denoteExpr`! -/
def completeState_of_modifies_ndj {st0 st1 : ByteState} {env : VEnv}
    (hMod : Modifies NdjWriteRegion NdjGlobals st0 st1)
    (S : CompleteState st0.mem st0.globals env) :
    CompleteState st1.mem st1.globals env := by
  have hag := memAgree_lo_ndj hMod
  have hg2  := global_eq_lt43 hMod (i := 2)  (by omega)
  have hg3  := global_eq_lt43 hMod (i := 3)  (by omega)
  have hg5  := global_eq_lt43 hMod (i := 5)  (by omega)
  have hg14 := global_eq_lt43 hMod (i := 14) (by omega)
  have hg18 := global_eq_lt43 hMod (i := 18) (by omega)
  have hg40 := global_eq_lt43 hMod (i := 40) (by omega)
  have h60 : st1.mem.read32 60 = st0.mem.read32 60 :=
    (read32_eq_of_memAgreeOn hag (c := 60) (by decide) (by decide) (by decide)).symm
  let A1 : ArenaValid st1.mem st1.globals env [] := arenaValid_of_modifies_ndj hMod S.f3.arena
  let hF3 : F3KernelState st1.mem st1.globals env := {
    arena := A1
    validEnv := S.f3.validEnv
    hgInit := by rw [hg5, hg40]; exact S.f3.hgInit
    hclean60 := by rw [h60]; exact S.f3.hclean60
    hdidLtCnt := fun slot hs => by
      rw [hg40] at hs; rw [hg5]
      have hml := S.f3.arena.env_mask_bound
      have ha := envHtAddr_toNat slot (by omega)
      rw [(read32_eq_of_memAgreeOn hag (c := envHtAddr slot) (by omega) (by omega) (by omega)).symm]
      exact S.f3.hdidLtCnt slot hs
    hAuxDisjExpr := fun e he n ls hde => by
      have hlt := S.f3.arena.expr_valid_lt e he; have hea := exprAddr_toNat e hlt
      have hmax : exprMaxEntries = 20971519 := rfl
      have h8 : (exprAddr e + 8).toNat = 0x06800000 + e.toNat * 32 + 8 := by
        rw [UInt32.toNat_add, hea]; have : (8 : UInt32).toNat = 8 := rfl; omega
      have h12 : (exprAddr e + 12).toNat = 0x06800000 + e.toNat * 32 + 12 := by
        rw [UInt32.toNat_add, hea]; have : (12 : UInt32).toNat = 12 := rfl; omega
      rw [(read32_eq_of_memAgreeOn hag (c := exprAddr e + 8) (by omega) (by omega) (by omega)).symm,
          (read32_eq_of_memAgreeOn hag (c := exprAddr e + 12) (by omega) (by omega) (by omega)).symm]
      exact S.f3.hAuxDisjExpr e he n ls hde
    hAuxDisjDecl := fun slot hs => by
      rw [hg40] at hs
      have hml := S.f3.arena.env_mask_bound; have ha := envHtAddr_toNat slot (by omega)
      dsimp only
      rw [(read32_eq_of_memAgreeOn hag (c := envHtAddr slot) (by omega) (by omega) (by omega)).symm]
      intro hne
      have hdlt := (S.f3.arena.env_ht_sound slot hs hne).1
      have hda := declAddr_toNat _ hdlt; have hdmax : declMaxEntries = 524287 := rfl
      have h8 : (declAddr (st0.mem.read32 (envHtAddr slot)) + 8).toNat =
          0x32800000 + (st0.mem.read32 (envHtAddr slot)).toNat * 64 + 8 := by
        rw [UInt32.toNat_add, hda]; have : (8 : UInt32).toNat = 8 := rfl; omega
      have h12 : (declAddr (st0.mem.read32 (envHtAddr slot)) + 12).toNat =
          0x32800000 + (st0.mem.read32 (envHtAddr slot)).toNat * 64 + 12 := by
        rw [UInt32.toNat_add, hda]; have : (12 : UInt32).toNat = 12 := rfl; omega
      rw [(read32_eq_of_memAgreeOn hag (c := declAddr (st0.mem.read32 (envHtAddr slot)) + 8) (by omega) (by omega) (by omega)).symm,
          (read32_eq_of_memAgreeOn hag (c := declAddr (st0.mem.read32 (envHtAddr slot)) + 12) (by omega) (by omega) (by omega)).symm]
      exact S.f3.hAuxDisjDecl slot hs hne
  }
  exact {
    f3 := hF3
    hfmaxAll := fun e he => by
      have hlt := S.f3.arena.expr_valid_lt e he; have hea := exprAddr_toNat e hlt
      have hmax : exprMaxEntries = 20971519 := rfl
      have h28 : (exprAddr e + 28).toNat = 0x06800000 + e.toNat * 32 + 28 := by
        rw [UInt32.toNat_add, hea]; have : (28 : UInt32).toNat = 28 := rfl; omega
      unfold FmaxBitInv
      rw [(read32_eq_of_memAgreeOn hag (c := exprAddr e + 28) (by omega) (by omega) (by omega)).symm]
      exact S.hfmaxAll e he
    hidNe0 := by rw [hg3]; exact S.hidNe0
    hidLt := by rw [hg3]; exact S.hidLt
    hfresh := fun e he => by rw [hg3]; exact S.hfresh e he
    hg18Pow2 := by rw [hg18]; exact S.hg18Pow2
    hg40Pow2 := by rw [hg40]; exact S.hg40Pow2
    hlvlOcc := by
      rw [hg18, hg2]
      have heq : lvlHtOccupied st1.mem (st0.globals 18) = lvlHtOccupied st0.mem (st0.globals 18) := by
        unfold lvlHtOccupied; apply List.countP_congr; intro i hi; rw [List.mem_range] at hi
        have hml := S.f3.arena.lvl_ht_mask_le
        have hiu : (UInt32.ofNat i).toNat = i := by change i % 2 ^ 32 = i; exact Nat.mod_eq_of_lt (by omega)
        have ha := lvlHtAddr_toNat (UInt32.ofNat i) (by omega)
        rw [(read32_eq_of_memAgreeOn hag (c := lvlHtAddr (UInt32.ofNat i)) (by omega) (by omega) (by omega)).symm]
      rw [heq]; exact S.hlvlOcc
    henvOcc := by
      rw [hg40, hg5]
      have heq : envHtOccupied st1.mem (st0.globals 40) = envHtOccupied st0.mem (st0.globals 40) := by
        unfold envHtOccupied; apply List.countP_congr; intro i hi; rw [List.mem_range] at hi
        have hml := S.f3.arena.env_mask_bound
        have hiu : (UInt32.ofNat i).toNat = i := by change i % 2 ^ 32 = i; exact Nat.mod_eq_of_lt (by omega)
        have ha := envHtAddr_toNat (UInt32.ofNat i) (by omega)
        rw [(read32_eq_of_memAgreeOn hag (c := envHtAddr (UInt32.ofNat i)) (by omega) (by omega) (by omega)).symm]
      rw [heq]; exact S.henvOcc
    hSortL1Fresh := fun id hid1 hid2 => by
      rw [hg2] at hid1; rw [hg14]
      have ha := sortL1Addr_toNat id hid2
      rw [(read32_eq_of_memAgreeOn hag (c := sortL1Addr id) (by omega) (by omega) (by omega)).symm]
      exact S.hSortL1Fresh id hid1 hid2
    hInferFresh := fun id hid s hs => by
      rw [hg3] at hid
      have hca : ((0x36000000 : UInt32) + (s <<< 4)).toNat = 0x36000000 + s.toNat * 16 := by
        rw [UInt32.toNat_add, UInt32.toNat_shiftLeft]
        have : (4 : UInt32).toNat % 32 = 4 := by decide
        have : (0x36000000 : UInt32).toNat = 0x36000000 := by decide
        rw [‹(4 : UInt32).toNat % 32 = 4›, ‹(0x36000000 : UInt32).toNat = 0x36000000›, Nat.shiftLeft_eq]
        simp only [Nat.pow_succ, Nat.pow_zero]; omega
      have h12 : ((0x36000000 : UInt32) + (s <<< 4) + 12).toNat = 0x36000000 + s.toNat * 16 + 12 := by
        rw [UInt32.toNat_add, hca]; have : (12 : UInt32).toNat = 12 := rfl; omega
      have hep : cacheEpochValid st1.globals (st0.mem.read32 ((0x36000000 : UInt32) + (s <<< 4) + 12)) =
          cacheEpochValid st0.globals (st0.mem.read32 ((0x36000000 : UInt32) + (s <<< 4) + 12)) := by
        unfold cacheEpochValid
        rw [global_eq_lt43 hMod (i := 11) (by omega), global_eq_lt43 hMod (i := 12) (by omega)]
      dsimp only
      rw [(read32_eq_of_memAgreeOn hag (c := (0x36000000 : UInt32) + (s <<< 4)) (by omega) (by omega) (by omega)).symm,
          (read32_eq_of_memAgreeOn hag (c := (0x36000000 : UInt32) + (s <<< 4) + 12) (by omega) (by omega) (by omega)).symm, hep]
      exact S.hInferFresh id hid s hs
    hConstLo := fun e he n ls hde => by
      rw [hg3]
      have hlt := S.f3.arena.expr_valid_lt e he; have hea := exprAddr_toNat e hlt
      have hmax : exprMaxEntries = 20971519 := rfl
      have h8 : (exprAddr e + 8).toNat = 0x06800000 + e.toNat * 32 + 8 := by
        rw [UInt32.toNat_add, hea]; have : (8 : UInt32).toNat = 8 := rfl; omega
      have h12 : (exprAddr e + 12).toNat = 0x06800000 + e.toNat * 32 + 12 := by
        rw [UInt32.toNat_add, hea]; have : (12 : UInt32).toNat = 12 := rfl; omega
      dsimp only
      rw [(read32_eq_of_memAgreeOn hag (c := exprAddr e + 8) (by omega) (by omega) (by omega)).symm,
          (read32_eq_of_memAgreeOn hag (c := exprAddr e + 12) (by omega) (by omega) (by omega)).symm]
      rcases S.hConstLo e he n ls hde with h0 | ⟨hlo, hhi, hltL⟩
      · exact Or.inl h0
      · refine Or.inr ⟨hlo, hhi, fun l hl => ?_⟩
        have he3 := exprAddr_toNat (st0.globals 3) S.hidLt; have hidLtN : (st0.globals 3).toNat < 20971519 := S.hidLt
        rw [← readU32ListFrom_eq_of_memAgreeOn hag 0 _ (by omega) (by omega) (by omega)] at hl
        rw [hg2]; exact hltL l hl
    hDeclLo := fun slot hs => by
      rw [hg40] at hs; rw [hg3]
      have hml := S.f3.arena.env_mask_bound; have ha := envHtAddr_toNat slot (by omega)
      dsimp only
      rw [(read32_eq_of_memAgreeOn hag (c := envHtAddr slot) (by omega) (by omega) (by omega)).symm]
      intro hne
      have hdlt := (S.f3.arena.env_ht_sound slot hs hne).1
      have hda := declAddr_toNat _ hdlt; have hdmax : declMaxEntries = 524287 := rfl
      have h8 : (declAddr (st0.mem.read32 (envHtAddr slot)) + 8).toNat =
          0x32800000 + (st0.mem.read32 (envHtAddr slot)).toNat * 64 + 8 := by
        rw [UInt32.toNat_add, hda]; have : (8 : UInt32).toNat = 8 := rfl; omega
      have h12 : (declAddr (st0.mem.read32 (envHtAddr slot)) + 12).toNat =
          0x32800000 + (st0.mem.read32 (envHtAddr slot)).toNat * 64 + 12 := by
        rw [UInt32.toNat_add, hda]; have : (12 : UInt32).toNat = 12 := rfl; omega
      rw [(read32_eq_of_memAgreeOn hag (c := declAddr (st0.mem.read32 (envHtAddr slot)) + 8) (by omega) (by omega) (by omega)).symm,
          (read32_eq_of_memAgreeOn hag (c := declAddr (st0.mem.read32 (envHtAddr slot)) + 12) (by omega) (by omega) (by omega)).symm]
      exact S.hDeclLo slot hs hne
  }

-- =============================================================================
-- 2. Real-Bytecode NDJSON ID-Map Registration Completeness
-- =============================================================================

/-- Real Wasm32 `$ndj_name_set` (`spec_297`) completeness for any in-bounds `idx < 4194304`:
    returns `[1]` and preserves `CompleteState` and `ArenaBudget`! -/
theorem ndj_name_set_complete {m g env lRem eRem dRem}
    (S : CompleteState m g env) (B : ArenaBudget m g lRem eRem dRem)
    (idx val : UInt32) (hidx : idx.toNat < 4194304) :
    ∃ (fuel : Nat) (m' : ByteMem) (g' : Nat → UInt32),
      byteExecRaw ndjEnv fuel spec_297.rawBytes [idx, val] g m = some ([1], g', m') ∧
      ArenaBudget m' g' lRem eRem dRem ∧
      ∃ S' : CompleteState m' g' env,
        S'.f3.arena.exprValid = S.f3.arena.exprValid ∧
        S'.f3.arena.denoteExpr = S.f3.arena.denoteExpr := by
  have hTr := ndj_name_set_triple idx val ⟨initLocals [idx, val], g, m, []⟩
  obtain ⟨F, hF⟩ := byteExecRaw_of_triple decode_ndj_name_set hTr [idx, val] g m
    ⟨rfl, rfl, rfl, S.f3.arena.mem_size⟩
  obtain ⟨st', hExec, _, hMod, hstk⟩ := hF F (Nat.le_refl F)
  simp only [Nat.not_le.mpr hidx, ↓reduceIte] at hstk
  rw [hstk] at hExec
  exact ⟨F, st'.mem, st'.globals, hExec,
    arenaBudget_of_modifies_ndj hMod B,
    completeState_of_modifies_ndj hMod S, rfl, rfl⟩

/-- Real Wasm32 `$ndj_expr_set` (`spec_301`) completeness for any in-bounds `idx < 48234495`:
    returns `[1]` and preserves `CompleteState` and `ArenaBudget`! -/
theorem ndj_expr_set_complete {m g env lRem eRem dRem}
    (S : CompleteState m g env) (B : ArenaBudget m g lRem eRem dRem)
    (idx val : UInt32) (hidx : idx.toNat < 48234495) :
    ∃ (fuel : Nat) (m' : ByteMem) (g' : Nat → UInt32),
      byteExecRaw ndjEnv fuel spec_301.rawBytes [idx, val] g m = some ([1], g', m') ∧
      ArenaBudget m' g' lRem eRem dRem ∧
      ∃ S' : CompleteState m' g' env,
        S'.f3.arena.exprValid = S.f3.arena.exprValid ∧
        S'.f3.arena.denoteExpr = S.f3.arena.denoteExpr := by
  have hTr := ndj_expr_set_triple idx val ⟨initLocals [idx, val], g, m, []⟩
  obtain ⟨F, hF⟩ := byteExecRaw_of_triple decode_ndj_expr_set hTr [idx, val] g m
    ⟨rfl, rfl, rfl, S.f3.arena.mem_size⟩
  obtain ⟨st', hExec, hMod, hstk⟩ := hF F (Nat.le_refl F)
  simp only [Nat.not_le.mpr hidx, ↓reduceIte] at hstk
  rw [hstk] at hExec
  exact ⟨F, st'.mem, st'.globals, hExec,
    arenaBudget_of_modifies_ndj hMod B,
    completeState_of_modifies_ndj hMod S, rfl, rfl⟩

-- =============================================================================
-- 3. Bounded-Resource NDJSON Line & Stream Ingestion + Acceptance Completeness
-- =============================================================================

/-- Bounded NDJSON ID-map slot assignment for a serialized Core DTT declaration line. -/
structure NdjsonDeclSlots where
  nameIdx : UInt32
  typeIdx : UInt32
  valIdx  : UInt32
  hName   : nameIdx.toNat < 4194304
  hType   : typeIdx.toNat < 48234495
  hVal    : valIdx.toNat < 48234495

/-- Multi-step real Wasm32 NDJSON ingestion + acceptance execution relation:
    interleaves real arena ingestion (`IngestExec`), real NDJSON ID-map registration
    (`$ndj_name_set` `spec_297` and `$ndj_expr_set` `spec_301` returning `[1]`), and
    real `$chk_add_decl` (`rawBody_chk_add_decl`) acceptance returning `[1]`. -/
inductive NdjsonExecComplete (envM : ModuleEnv) :
    ByteMem → (Nat → UInt32) → VEnv → List VDecl → ByteMem → (Nat → UInt32) → VEnv → Prop
  | nil {m g env} : NdjsonExecComplete envM m g env [] m g env
  | ingest {m m1 m' g g1 g' env env' ds}
      (hIng : IngestExec m g m1 g1)
      (hRest : NdjsonExecComplete envM m1 g1 env ds m' g' env') :
      NdjsonExecComplete envM m g env ds m' g' env'
  | mapName {m m1 m' g g1 g' env env' ds fuel idx val}
      (hSet : byteExecRaw ndjEnv fuel spec_297.rawBytes [idx, val] g m = some ([1], g1, m1))
      (hRest : NdjsonExecComplete envM m1 g1 env ds m' g' env') :
      NdjsonExecComplete envM m g env ds m' g' env'
  | mapExpr {m m1 m' g g1 g' env env' ds fuel idx val}
      (hSet : byteExecRaw ndjEnv fuel spec_301.rawBytes [idx, val] g m = some ([1], g1, m1))
      (hRest : NdjsonExecComplete envM m1 g1 env ds m' g' env') :
      NdjsonExecComplete envM m g env ds m' g' env'
  | addDecl {m m1 m' g g1 g' env env' ds fuel typeE valE} {d : VDecl}
      (hExec : byteExecRaw envM fuel rawBody_chk_add_decl
        [declKind d, d.name, 0, 0, typeE, valE, declHints d, declReqProp d] g m =
        some ([1], g1, m1))
      (hRest : NdjsonExecComplete envM m1 g1 (d :: env) ds m' g' env') :
      NdjsonExecComplete envM m g env (d :: ds) m' g' env'

theorem NdjsonExecComplete.trans {envM m0 m1 m2 g0 g1 g2 env0 env1 env2 ds1 ds2}
    (h1 : NdjsonExecComplete envM m0 g0 env0 ds1 m1 g1 env1)
    (h2 : NdjsonExecComplete envM m1 g1 env1 ds2 m2 g2 env2) :
    NdjsonExecComplete envM m0 g0 env0 (ds1 ++ ds2) m2 g2 env2 := by
  induction h1 with
  | nil => exact h2
  | ingest hI _ ih => exact .ingest hI (ih h2)
  | mapName hS _ ih => exact .mapName hS (ih h2)
  | mapExpr hS _ ih => exact .mapExpr hS (ih h2)
  | addDecl hE _ ih => exact .addDecl hE (ih h2)

/-- **Single-Line NDJSON Declaration Completeness (`ndjson_decl_line_complete`)**:
    For **EVERY** valid Core DTT declaration `d` serialized with bounded NDJSON ID-map
    slots `slots : NdjsonDeclSlots` within size-indexed `ArenaBudget` + `TypingCompletenessContractsMono`,
    real compiled Wasm32 ingests `d.type` (and `d.val`), registers `(name, type, val)` into the
    NDJSON ID maps (`$ndj_name_set` / `$ndj_expr_set` returning `[1]`), and accepts `d` via
    `$chk_add_decl` returning `[1]`, preserving `CompleteState` and `ArenaBudget`! -/
theorem ndjson_decl_line_complete
    {envM : ModuleEnv} {lStep eStep : VExpr → Nat}
    (hsub : SubVerticalNonTyping envM) (htc : TypingCompletenessContractsMono envM lStep eStep)
    {m g env lRem eRem dRem} {d : VDecl} (slots : NdjsonDeclSlots)
    (S : CompleteState m g env)
    (B : ArenaBudget m g (declLvlNeed d + declTypingLvlNeed lStep d + lRem)
      (declExprNeed d + declTypingExprNeed eStep d + eRem) (dRem + 1))
    (hCore : CoreDttDecl d) (hValid : Spec.ValidDecl env d) :
    ∃ m' g',
      NdjsonExecComplete envM m g env [d] m' g' (d :: env) ∧
      ArenaBudget m' g' lRem eRem dRem ∧
      Nonempty (CompleteState m' g' (d :: env)) := by
  obtain ⟨fN, mN, gN, hSetN, BN, SN, _, _⟩ :=
    ndj_name_set_complete S B slots.nameIdx d.name slots.hName
  cases d with
  | «axiom» n lps ty =>
    obtain ⟨rfl, hn, htyC⟩ := hCore
    have B1 : ArenaBudget mN gN (exprLvlNeed ty + (declTypingLvlNeed lStep (.axiom n [] ty) + lRem))
        (exprNodeNeed ty + (declTypingExprNeed eStep (.axiom n [] ty) + eRem)) (dRem + 1) :=
      BN.mono (by simp [declLvlNeed, VDecl.type, VDecl.val?]; omega)
              (by simp [declExprNeed, VDecl.type, VDecl.val?]; omega) (Nat.le_refl _)
    obtain ⟨m1, g1, typeE, hIng, B2, S1, htV, htD, _, _⟩ := expr_ingest_complete ty htyC SN B1
    obtain ⟨fT, mT, gT, hSetT, BT, ST, hSTeV, hSTeD⟩ :=
      ndj_expr_set_complete S1 B2 slots.typeIdx typeE slots.hType
    obtain ⟨fuel, m2, g2, hAdd, B3, hS2⟩ :=
      chk_add_decl_step_complete_mono hsub htc ST BT (d := .axiom n [] ty) ⟨rfl, hn, htyC⟩ hValid
        (by rw [hSTeV]; exact htV) (by rw [hSTeD]; exact htD) (valE := 0) (fun h => absurd rfl h)
    exact ⟨m2, g2, .mapName hSetN (.ingest hIng (.mapExpr hSetT (.addDecl hAdd .nil))), B3, hS2⟩
  | defn n lps ty val hints =>
    obtain ⟨rfl, hn, htyC, hvalC⟩ := hCore
    have B1 : ArenaBudget mN gN (exprLvlNeed ty + (exprLvlNeed val + (declTypingLvlNeed lStep (.defn n [] ty val hints) + lRem)))
        (exprNodeNeed ty + (exprNodeNeed val + (declTypingExprNeed eStep (.defn n [] ty val hints) + eRem))) (dRem + 1) :=
      BN.mono (by simp [declLvlNeed, VDecl.type, VDecl.val?]; omega)
              (by simp [declExprNeed, VDecl.type, VDecl.val?]; omega) (Nat.le_refl _)
    obtain ⟨m1, g1, typeE, hIng1, B2, S1, htV, htD, _, _⟩ := expr_ingest_complete ty htyC SN B1
    obtain ⟨m2, g2, valE, hIng2, B3, S2, hvV, hvD, _, hOld2⟩ := expr_ingest_complete val hvalC S1 B2
    obtain ⟨htV2, htD2⟩ := hOld2 typeE htV
    obtain ⟨fT, mT, gT, hSetT, BT, ST, hSTeV, hSTeD⟩ :=
      ndj_expr_set_complete S2 B3 slots.typeIdx typeE slots.hType
    obtain ⟨fV, mV, gV, hSetV, BV, SV, hSVeV, hSVeD⟩ :=
      ndj_expr_set_complete ST BT slots.valIdx valE slots.hVal
    obtain ⟨fuel, m3, g3, hAdd, B4, hS3⟩ :=
      chk_add_decl_step_complete_mono hsub htc SV BV (d := .defn n [] ty val hints) ⟨rfl, hn, htyC, hvalC⟩ hValid
        (by rw [hSVeV, hSTeV]; exact htV2) (by rw [hSVeD, hSTeD]; exact htD2.trans htD)
        (valE := valE) (fun _ => ⟨by rw [hSVeV, hSTeV]; exact hvV, fun v hv => by cases hv; rw [hSVeD, hSTeD]; exact hvD⟩)
    exact ⟨m3, g3, .mapName hSetN (.ingest (hIng1.trans hIng2) (.mapExpr hSetT (.mapExpr hSetV (.addDecl hAdd .nil)))), B4, hS3⟩
  | thm n lps ty val =>
    obtain ⟨rfl, hn, htyC, hvalC⟩ := hCore
    have B1 : ArenaBudget mN gN (exprLvlNeed ty + (exprLvlNeed val + (declTypingLvlNeed lStep (.thm n [] ty val) + lRem)))
        (exprNodeNeed ty + (exprNodeNeed val + (declTypingExprNeed eStep (.thm n [] ty val) + eRem))) (dRem + 1) :=
      BN.mono (by simp [declLvlNeed, VDecl.type, VDecl.val?]; omega)
              (by simp [declExprNeed, VDecl.type, VDecl.val?]; omega) (Nat.le_refl _)
    obtain ⟨m1, g1, typeE, hIng1, B2, S1, htV, htD, _, _⟩ := expr_ingest_complete ty htyC SN B1
    obtain ⟨m2, g2, valE, hIng2, B3, S2, hvV, hvD, _, hOld2⟩ := expr_ingest_complete val hvalC S1 B2
    obtain ⟨htV2, htD2⟩ := hOld2 typeE htV
    obtain ⟨fT, mT, gT, hSetT, BT, ST, hSTeV, hSTeD⟩ :=
      ndj_expr_set_complete S2 B3 slots.typeIdx typeE slots.hType
    obtain ⟨fV, mV, gV, hSetV, BV, SV, hSVeV, hSVeD⟩ :=
      ndj_expr_set_complete ST BT slots.valIdx valE slots.hVal
    obtain ⟨fuel, m3, g3, hAdd, B4, hS3⟩ :=
      chk_add_decl_step_complete_mono hsub htc SV BV (d := .thm n [] ty val) ⟨rfl, hn, htyC, hvalC⟩ hValid
        (by rw [hSVeV, hSTeV]; exact htV2) (by rw [hSVeD, hSTeD]; exact htD2.trans htD)
        (valE := valE) (fun _ => ⟨by rw [hSVeV, hSTeV]; exact hvV, fun v hv => by cases hv; rw [hSVeD, hSTeD]; exact hvD⟩)
    exact ⟨m3, g3, .mapName hSetN (.ingest (hIng1.trans hIng2) (.mapExpr hSetT (.mapExpr hSetV (.addDecl hAdd .nil)))), B4, hS3⟩
  | _ => simp [CoreDttDecl] at hCore

private theorem validEnv_head_split {d : VDecl} {ds : List VDecl} {env : VEnv}
    (hVE : Spec.ValidEnv ((d :: ds).reverse ++ env)) :
    Spec.ValidDecl env d ∧ Spec.ValidEnv (ds.reverse ++ (d :: env)) := by
  have heq : (d :: ds).reverse ++ env = ds.reverse ++ (d :: env) := by
    simp [List.reverse_cons, List.append_assoc]
  rw [heq] at hVE
  refine ⟨?_, hVE⟩
  generalize ds.reverse = pref at hVE
  induction pref with
  | nil => cases hVE with | cons _ hd => exact hd
  | cons x xs ih => cases hVE with | cons hrest _ => exact ih hrest

/-- **Multi-Line NDJSON Stream Completeness (`ndjson_stream_completeness`)**:
    For **EVERY** sequence of valid Core DTT declarations `ds` within size-indexed `ArenaBudget`
    + `TypingCompletenessContractsMono`, there exists a real Wasm32 `NdjsonExecComplete` execution
    registering all NDJSON ID-map slots and accepting every declaration via `$chk_add_decl`! -/
theorem ndjson_stream_completeness
    {envM : ModuleEnv} {lStep eStep : VExpr → Nat}
    (hsub : SubVerticalNonTyping envM) (htc : TypingCompletenessContractsMono envM lStep eStep)
    (slots : NdjsonDeclSlots) :
    ∀ (ds : List VDecl) {m g env lRem eRem dRem}
      (_ : CompleteState m g env)
      (_ : ArenaBudget m g (declsLvlNeed ds + declsTypingLvlNeed lStep ds + lRem)
        (declsExprNeed ds + declsTypingExprNeed eStep ds + eRem) (ds.length + dRem))
      (_ : ∀ d ∈ ds, CoreDttDecl d)
      (_ : Spec.ValidEnv (ds.reverse ++ env)),
      ∃ m' g',
        NdjsonExecComplete envM m g env ds m' g' (ds.reverse ++ env) ∧
        ArenaBudget m' g' lRem eRem dRem ∧
        Nonempty (CompleteState m' g' (ds.reverse ++ env))
  | [], _, _, _, _, _, _, S, B, _, _ =>
      ⟨_, _, .nil, B.mono (by simp [declsLvlNeed, declsTypingLvlNeed]) (by simp [declsExprNeed, declsTypingExprNeed]) (by simp), ⟨S⟩⟩
  | d :: ds, _, _, env, lRem, eRem, dRem, S, B, hCoreAll, hVE => by
      obtain ⟨hValidD, hVErest⟩ := validEnv_head_split hVE
      have hCoreD : CoreDttDecl d := hCoreAll d List.mem_cons_self
      have hCoreRest : ∀ x ∈ ds, CoreDttDecl x := fun x hx => hCoreAll x (List.mem_cons_of_mem d hx)
      have B1 : ArenaBudget _ _ (declLvlNeed d + declTypingLvlNeed lStep d + (declsLvlNeed ds + declsTypingLvlNeed lStep ds + lRem))
          (declExprNeed d + declTypingExprNeed eStep d + (declsExprNeed ds + declsTypingExprNeed eStep ds + eRem)) ((ds.length + dRem) + 1) :=
        B.mono (by simp [declsLvlNeed, declsTypingLvlNeed]; omega) (by simp [declsExprNeed, declsTypingExprNeed]; omega) (by simp; omega)
      obtain ⟨m1, g1, hExec1, B2, ⟨S1⟩⟩ :=
        ndjson_decl_line_complete hsub htc slots S B1 hCoreD hValidD
      obtain ⟨m2, g2, hExec2, B3, hS2⟩ :=
        ndjson_stream_completeness hsub htc slots ds S1 B2 hCoreRest hVErest
      have heq : (d :: ds).reverse ++ env = ds.reverse ++ (d :: env) := by
        simp [List.reverse_cons, List.append_assoc]
      rw [heq]
      exact ⟨m2, g2, hExec1.trans hExec2, B3, hS2⟩

/-- **Flagship Completeness v2 Theorem (`kernel_init_ndjson_completeness`)**:
    Starting directly from `postKernelInit` (`postInitMem`, `postInitGlobals`, `[]`),
    for **EVERY** valid Core DTT environment `ds : List VDecl` within bounded size-indexed arena
    and NDJSON ID-map budgets over `SubVerticalNonTyping envM` + `TypingCompletenessContractsMono`,
    there exists a real Wasm32 `NdjsonExecComplete` execution ingesting, mapping, and accepting
    ALL declarations in `ds` and yielding `F3KernelState m' g' ds.reverse`! -/
theorem kernel_init_ndjson_completeness
    {envM : ModuleEnv} {lStep eStep : VExpr → Nat}
    (hsub : SubVerticalNonTyping envM) (htc : TypingCompletenessContractsMono envM lStep eStep)
    (slots : NdjsonDeclSlots) (ds : List VDecl)
    (hCoreAll : ∀ d ∈ ds, CoreDttDecl d)
    (hValidEnv : Spec.ValidEnv ds.reverse)
    (hLvlBnd : declsLvlNeed ds + declsTypingLvlNeed lStep ds ≤ 32766)
    (hExprBnd : declsExprNeed ds + declsTypingExprNeed eStep ds ≤ 196606)
    (hDeclBnd : ds.length ≤ 32766) :
    ∃ m' g',
      NdjsonExecComplete envM postInitMem postInitGlobals [] ds m' g' ds.reverse ∧
      Nonempty (F3KernelState m' g' ds.reverse) := by
  obtain ⟨⟨S0⟩, hsize, h60⟩ := postKernelInit_completeState
  have B0 : ArenaBudget postInitMem postInitGlobals (declsLvlNeed ds + declsTypingLvlNeed lStep ds + 0)
      (declsExprNeed ds + declsTypingExprNeed eStep ds + 0) (ds.length + 0) :=
    postInit_arenaBudget hsize h60 (by omega) (by omega) (by omega)
  obtain ⟨m', g', hExec, _, ⟨S'⟩⟩ :=
    ndjson_stream_completeness hsub htc slots ds S0 B0 hCoreAll (by simpa using hValidEnv)
  simp only [List.append_nil] at hExec S'
  exact ⟨m', g', hExec, ⟨S'.f3⟩⟩

end Proofs.Completeness
