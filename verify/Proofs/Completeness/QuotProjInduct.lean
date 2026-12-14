import Proofs.Completeness.DeclComplete
import Proofs.E4InductQuot.QuotSound
import Proofs.E4InductQuot.InductSound

/-!
  `Proofs.Completeness.QuotProjInduct` — Wave 24 Completeness v2 (`C2`):
  Bounded-Resource Acceptance Completeness for `Proj`, `Quot`, and Basic Inductives
  (`Unit`, `Bool`, `Nat`).

  Proves:
  1. **`Proj` Expression & Declaration Completeness**:
     - `proj_expr_ingest_complete`: real Wasm32 `$expr_alloc_node` ingestion completeness
       for `.proj structName idx inner` under `ArenaBudget`.
     - `proj_decl_accept_complete`: real Wasm32 `$chk_add_decl` acceptance for Core DTT
       declarations containing `Proj` expressions.
     - `proj_concrete_from_init`: concrete `.proj` ingestion witness from `postKernelInit`.
  2. **`Quot` Declaration Completeness (Real Bytecode `spec_253` & `spec_257`)**:
     - `chk_insert_quot_decl_complete_triple`: total-correctness `WasmTriple` for the real
       65-byte `$chk_insert_quot_decl` (`spec_253`) returning `[1]` under `ArenaBudget`.
     - `quot_decl_ingest_and_insert_complete`: ingests a `Quot` declaration type and
       inserts it via `$chk_insert_quot_decl` consuming 1 decl slot from `ArenaBudget`.
     - `add_quot_idempotent_complete`: real 673-byte `$add_quot` (`spec_257`) completeness
       when already initialized (`g 15 ≠ 0`).
     - `quot_block_budget_and_wf`: `isClosed`/`lparamsOk` for all 4 `Quot` block decls.
  3. **Basic Inductives (`Unit`, `Bool`, `Nat`) Completeness (Real Bytecode `spec_279`)**:
     - `unit_validInductStrict`, `bool_validInductStrict`, `nat_validInductStrict`.
     - `chk_infer_sort_complete_triple` & `chk_validate_type_decl_complete_triple`:
       total-correctness `WasmTriple`s for real `$chk_infer_sort` (25 B) and
       `$chk_validate_type_decl` (`spec_279`, 57 B) returning `[1]`.
     - `basic_inductive_validate_from_init`: concrete ingestion + `$chk_validate_type_decl`
       completeness for `Unit`, `Bool`, and `Nat` directly from `postKernelInit`.
-/

namespace Proofs.Completeness

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated.Vertical Generated.All
open Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf Proofs.VerticalMid
open VerticalSoundness Proofs.VerticalF2 VerticalSoundnessF2
open Proofs.VerticalF3 VerticalSoundnessF3 Proofs.InitValid Proofs.ArenaAlloc
open Proofs.DeclAlloc Proofs.E4InductQuot Proofs.KernelWitness

-- =============================================================================
-- 1. `Proj` Expression & Declaration Bounded-Resource Completeness
-- =============================================================================

/-- **Bounded-Resource `Proj` Ingestion Completeness**:
    Real compiled Wasm32 `$level_intern` / `$expr_alloc_node` (`IngestExec`) ingests
    `.proj structName idx inner` under `ArenaBudget` with `exprLvlNeed inner` levels and
    `1 + exprNodeNeed inner` expr nodes, preserving `CompleteState` and `ArenaBudget`. -/
theorem proj_expr_ingest_complete
    (structName : VName) (idx : UInt32) (inner : VExpr) (hInner : CoreIngestExpr inner)
    {m g env lRem eRem dRem}
    (S : CompleteState m g env)
    (B : ArenaBudget m g (exprLvlNeed inner + lRem) (1 + exprNodeNeed inner + eRem) dRem) :
    ∃ m' g' eid,
      IngestExec m g m' g' ∧
      ArenaBudget m' g' lRem eRem dRem ∧
      ∃ S' : CompleteState m' g' env,
        S'.f3.arena.exprValid eid ∧
        S'.f3.arena.denoteExpr eid = .proj structName idx inner ∧
        (∀ x, S.f3.arena.lvlValid x →
          S'.f3.arena.lvlValid x ∧ S'.f3.arena.denoteLevel x = S.f3.arena.denoteLevel x) ∧
        (∀ x, S.f3.arena.exprValid x →
          S'.f3.arena.exprValid x ∧ S'.f3.arena.denoteExpr x = S.f3.arena.denoteExpr x) := by
  have B' : ArenaBudget m g (exprLvlNeed (.proj structName idx inner) + lRem)
      (exprNodeNeed (.proj structName idx inner) + eRem) dRem :=
    B.mono (by simp [exprLvlNeed]) (by simp [exprNodeNeed]) (Nat.le_refl _)
  exact expr_ingest_complete (.proj structName idx inner) hInner S B'

/-- **Bounded-Resource `Proj` Declaration Acceptance Completeness**:
    Any valid Core DTT declaration whose type or value contains `Proj` subexpressions
    is ingested and accepted by real Wasm32 `$chk_add_decl` (`ExecComplete`) under
    size-indexed `ArenaBudget` + `TypingCompletenessContractsMono`, preserving `CompleteState`. -/
theorem proj_decl_accept_complete
    {envM : ModuleEnv} {lStep eStep : VExpr → Nat}
    (hsub : SubVerticalNonTyping envM) (htc : TypingCompletenessContractsMono envM lStep eStep)
    {m g env lRem eRem dRem} {d : VDecl}
    (S : CompleteState m g env)
    (B : ArenaBudget m g (declLvlNeed d + declTypingLvlNeed lStep d + lRem)
      (declExprNeed d + declTypingExprNeed eStep d + eRem) (dRem + 1))
    (hCore : CoreDttDecl d) (hValid : Spec.ValidDecl env d) :
    ∃ m' g',
      ExecComplete envM m g env [d] m' g' (d :: env) ∧
      ArenaBudget m' g' lRem eRem dRem ∧
      Nonempty (CompleteState m' g' (d :: env)) :=
  decl_ingest_and_accept_complete_mono hsub htc S B hCore hValid

/-- Concrete `Proj` ingestion witness directly from `postKernelInit`:
    ingests `.proj structName idx (.sort .zero)` using `0` level nodes and `2` expr nodes. -/
theorem proj_concrete_from_init (structName : VName) (idx : UInt32) :
    ∃ m' g' eid,
      IngestExec postInitMem postInitGlobals m' g' ∧
      ∃ S' : CompleteState m' g' [],
        S'.f3.arena.exprValid eid ∧
        S'.f3.arena.denoteExpr eid = .proj structName idx (.sort .zero) := by
  obtain ⟨⟨S0⟩, hsize, h60⟩ := postKernelInit_completeState
  have B0 : ArenaBudget postInitMem postInitGlobals (exprLvlNeed (.sort .zero) + 0)
      (1 + exprNodeNeed (.sort .zero) + 0) 0 :=
    postInit_arenaBudget hsize h60 (by simp [exprLvlNeed, lvlNodeCount])
      (by simp [exprNodeNeed]) (by decide)
  obtain ⟨m', g', eid, hIng, _, S', heV, heD, _⟩ :=
    proj_expr_ingest_complete structName idx (.sort .zero) trivial S0 B0
  exact ⟨m', g', eid, hIng, S', heV, heD⟩

-- =============================================================================
-- 2. `Quot` Declaration Completeness (Real Bytecode `spec_253` & `spec_257`)
-- =============================================================================

private theorem read32_eq_of_read8_eq {m1 m2 : ByteMem} {a : UInt32}
    (h : ∀ k : UInt32, k.toNat < 4 → m1.read8 (a + k) = m2.read8 (a + k)) :
    m1.read32 a = m2.read32 a := by
  unfold ByteMem.read32
  have h0 := h 0 (by decide); simp only [UInt32.add_zero] at h0
  rw [h0, h 1 (by decide), h 2 (by decide), h 3 (by decide)]

/-- Helper: 5 consecutive `i32.store`s into `Decl[did]` (`+0..+16`) for `$chk_insert_quot_decl`. -/
private theorem decl_store5_wp {envM : ModuleEnv} {m : ByteMem} {g : Nat → UInt32}
    {loc : Nat → UInt32} {did : UInt32} {rest : List Instr} {Q : CtrlPred}
    (hdidLt : did.toNat < declMaxEntries) (hsize : Kernel.memSizeBytes ≤ m.sizeBytes)
    (hl5 : loc 5 = declAddr did)
    (hcont : ∀ m5 : ByteMem,
      m5.sizeBytes = m.sizeBytes →
      (∀ x : UInt32, x.toNat < (declAddr did).toNat ∨ (declAddr did).toNat + 64 ≤ x.toNat →
        m5.read8 x = m.read8 x) →
      m5.read32 (declAddr did + 4) = loc 0 →
      WasmWP envM rest ⟨loc, g, m5, []⟩ Q) :
    WasmWP envM
      ([.localGet 5, .i32Const 5, .i32Store 2 0,
        .localGet 5, .localGet 0, .i32Store 2 4,
        .localGet 5, .localGet 1, .i32Store 2 8,
        .localGet 5, .localGet 2, .i32Store 2 12,
        .localGet 5, .localGet 3, .i32Store 2 16] ++ rest)
      ⟨loc, g, m, []⟩ Q := by
  have hda := declAddr_toNat did hdidLt
  have hltN : did.toNat < 524287 := hdidLt
  have hms : Kernel.memSizeBytes = 2147483648 := rfl
  have hbd : ∀ off : UInt32, off.toNat ≤ 16 →
      (declAddr did).toNat + off.toNat < 2 ^ 32 ∧ (declAddr did).toNat + off.toNat + 4 ≤ m.sizeBytes :=
    fun off hoff => ⟨by omega, by omega⟩
  simp only [List.cons_append, List.nil_append]
  apply wp_localGet; apply wp_i32Const; rw [hl5]
  apply wp_i32Store0 (by omega); intro m1 hm1; have hs1 := ByteMem.store32_sizeBytes hm1
  apply wp_localGet; apply wp_localGet; rw [hl5]
  apply wp_i32Store_add (hbd 4 (by decide)).1 (by rw [hs1]; exact (hbd 4 (by decide)).2); intro m2 hm2
  have hs2 := ByteMem.store32_sizeBytes hm2
  apply wp_localGet; apply wp_localGet; rw [hl5]
  apply wp_i32Store_add (hbd 8 (by decide)).1 (by rw [hs2, hs1]; exact (hbd 8 (by decide)).2); intro m3 hm3
  have hs3 := ByteMem.store32_sizeBytes hm3
  apply wp_localGet; apply wp_localGet; rw [hl5]
  apply wp_i32Store_add (hbd 12 (by decide)).1 (by rw [hs3, hs2, hs1]; exact (hbd 12 (by decide)).2); intro m4 hm4
  have hs4 := ByteMem.store32_sizeBytes hm4
  apply wp_localGet; apply wp_localGet; rw [hl5]
  apply wp_i32Store_add (hbd 16 (by decide)).1 (by rw [hs4, hs3, hs2, hs1]; exact (hbd 16 (by decide)).2); intro m5 hm5
  have hs5 := ByteMem.store32_sizeBytes hm5
  have hadd : ∀ off : UInt32, off.toNat ≤ 16 →
      (declAddr did + off).toNat = 0x32800000 + did.toNat * 64 + off.toNat :=
    fun off hoff => by rw [UInt32.toNat_add, hda, Nat.mod_eq_of_lt (by omega)]
  have h4 := hadd 4 (by decide); have h8 := hadd 8 (by decide)
  have h12 := hadd 12 (by decide); have h16 := hadd 16 (by decide)
  simp only [UInt32.toNat_ofNat] at h4 h8 h12 h16
  have hag : ∀ x : UInt32, x.toNat < (declAddr did).toNat ∨ (declAddr did).toNat + 64 ≤ x.toNat →
      m5.read8 x = m.read8 x := fun x hx => by
    rw [ByteMem.read8_store32_disjoint hm5 (by omega) (by omega),
        ByteMem.read8_store32_disjoint hm4 (by omega) (by omega),
        ByteMem.read8_store32_disjoint hm3 (by omega) (by omega),
        ByteMem.read8_store32_disjoint hm2 (by omega) (by omega),
        ByteMem.read8_store32_disjoint hm1 (by omega) (by omega)]
  have hdisjW : ∀ {ma mb : ByteMem} {a1 a2 v : UInt32},
      ma.store32 a1 v = some mb → a1.toNat + 4 ≤ 2 ^ 32 → a2.toNat + 4 ≤ 2 ^ 32 →
      (a2.toNat + 4 ≤ a1.toNat ∨ a1.toNat + 4 ≤ a2.toNat) → mb.read32 a2 = ma.read32 a2 :=
    fun hst h1 h2 hdisj => read32_eq_of_read8_eq fun k hk =>
      ByteMem.read8_store32_disjoint hst h1 (by rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega)
  have hr4 : m5.read32 (declAddr did + 4) = loc 0 := by
    rw [hdisjW hm5 (by omega) (by omega) (by omega), hdisjW hm4 (by omega) (by omega) (by omega),
        hdisjW hm3 (by omega) (by omega) (by omega), read32_store32_self' hm2 (by omega)]
  exact hcont m5 (by rw [hs5, hs4, hs3, hs2, hs1]) hag hr4

/-- **Real-Bytecode Total-Correctness Completeness of `$chk_insert_quot_decl` (`spec_253`, 65 B)**:
    Under `CompleteState m g env` and `ArenaBudget m g lRem eRem (dRem + 1)`, for any fresh
    name `name < 2097151`, real compiled Wasm32 `$chk_insert_quot_decl` terminates returning `[1]`,
    advances `g 5 := g 5 + 1`, and preserves `ArenaBudget m' g' lRem eRem dRem`. -/
theorem chk_insert_quot_decl_complete_triple
    {envM : ModuleEnv} {lStep eStep : VExpr → Nat}
    (hsub : SubVerticalNonTyping envM) (htc : TypingCompletenessContractsMono envM lStep eStep)
    {m : ByteMem} {g : Nat → UInt32} {env : VEnv} {lRem eRem dRem : Nat}
    (S : CompleteState m g env)
    (B : ArenaBudget m g lRem eRem (dRem + 1))
    {name lpOff lpLen typeE : UInt32}
    (hnameLt : name.toNat < 2097151) (hfresh : VEnv.find? env name = none) :
    WasmTriple envM
      (fun st => st = ⟨initLocals [name, lpOff, lpLen, typeE], g, m, []⟩)
      chkInsertQuotDeclInstrs
      (FuncPost (fun st' =>
        st'.stack = [1] ∧ st'.globals = setAt g 5 (g 5 + 1) ∧
        ArenaBudget st'.mem st'.globals lRem eRem dRem)) := by
  have hdmax : declMaxEntries = 524287 := rfl
  have hdidLt : (g 5).toNat < declMaxEntries := by have := B.declCap; omega
  have hdidNe0 : g 5 ≠ 0 := fun h0 => by have := B.g5Pos; rw [h0] at this; simp at this
  obtain ⟨hgCntGt1, _, hnoGrow⟩ := B.declStepBounds
  have henvAlloc := htc.declAllocSpec
  have henv4 : envM FuncId.set_error = some { numParams := 3, numResults := 0, rawBytes := rawBody_set_error } :=
    hsub.get (by decide) rfl
  have henvAddr : envM FuncId.chk_decl_addr = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_decl_addr } :=
    hsub.get (by decide) rfl
  have henvIns : envM FuncId.env_insert = some { numParams := 1, numResults := 1, rawBytes := rawBody_env_insert } :=
    hsub.get (by decide) rfl
  rintro _ rfl; unfold chkInsertQuotDeclInstrs FuncPost
  refine wp_call henvAlloc Proofs.DeclAlloc.decode_chk_decl_alloc (by rfl)
    (chk_decl_alloc_triple henv4 henvAddr g m S.f3.arena.mem_size S.f3.hgInit _ rfl) ?_
  rintro st1 ⟨did, hstk1, ⟨rfl, hge⟩ | ⟨rfl, _, hg1, hm1sz, hm1ag⟩⟩
  · omega
  refine ⟨[g 5], by simp [hstk1, takeResults], ?_⟩; rw [hg1]
  apply wp_localSet; apply wp_localGet; apply wp_i32Eqz
  simp only [setAt, beq_self_eq_true, ↓reduceIte]
  apply wp_ifElse_false (by rw [beq_false_of_ne hdidNe0]; rfl); apply wp_nil
  apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
  refine wp_call henvAddr Proofs.DeclAlloc.decode_chk_decl_addr (by rfl)
    (chk_decl_addr_triple envM (g 5) (setAt g 5 (g 5 + 1)) st1.mem _ rfl) ?_
  rintro st2 ⟨hstk2, hg2, hm2⟩
  refine ⟨[declAddr (g 5)], by simp [hstk2, takeResults], ?_⟩; rw [hg2, hm2]
  apply wp_localSet
  refine decl_store5_wp hdidLt (by rw [hm1sz]; exact S.f3.arena.mem_size) (by simp [setAt]) ?_
  intro m5 hm5sz hm5ag hdName
  have hloc0 : setAt (setAt (initLocals [name, lpOff, lpLen, typeE]) 4 (g 5)) 5 (declAddr (g 5)) 0 = name := rfl
  rw [hloc0] at hdName
  have hm5Agree : ∀ x : UInt32, x.toNat < (declAddr (g 5)).toNat ∨ (declAddr (g 5)).toNat + 64 ≤ x.toNat →
      m5.read8 x = m.read8 x := fun x hx => by rw [hm5ag x hx]; exact hm1ag x hx
  have hda := declAddr_toNat (g 5) hdidLt; have hltN : (g 5).toNat < 524287 := hdidLt
  have hhtEq : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat →
      m5.read32 (envHtAddr slot) = m.read32 (envHtAddr slot) := fun slot hs => by
    have hml := B.envMaskLe; have ha := envHtAddr_toNat slot (by omega)
    exact read32_eq_of_read8_eq fun k hk =>
      hm5Agree _ (Or.inr (by rw [UInt32.toNat_add, ha, Nat.mod_eq_of_lt (by omega)]; omega))
  have hocc5 : envHtOccupied m5 (g 40) = envHtOccupied m (g 40) := by
    unfold envHtOccupied; apply List.countP_congr; intro i hi; rw [List.mem_range] at hi
    have hml := B.envMaskLe; have hiu : (UInt32.ofNat i).toNat = i := by change i % 2 ^ 32 = i; exact Nat.mod_eq_of_lt (by omega)
    rw [hhtEq (UInt32.ofNat i) (by omega)]
  have hoccLt : envHtOccupied m5 (g 40) < (g 40).toNat + 1 := by
    rw [hocc5]; have := S.henvOcc; have := B.declNoGrow; have := B.envMaskLe
    by_cases h40lt : g 40 < 0xFFFFF
    · have hge : ¬((g 40 >>> 1).toNat < (g 5).toNat + (dRem + 1)) := fun h => B.declNoGrow ⟨h40lt, h⟩
      have hsh : (g 40 >>> 1).toNat = (g 40).toNat / 2 := by
        rw [UInt32.toNat_shiftRight]; have : (1 : UInt32).toNat % 32 = 1 := by decide
        rw [this, Nat.shiftRight_eq_div_pow]
      omega
    · have hge : 0xFFFFF ≤ (g 40).toNat := by
        rw [UInt32.lt_iff_toNat_lt] at h40lt; have : (0xFFFFF : UInt32).toNat = 0xFFFFF := rfl; omega
      have := B.declCap; omega
  have hNoDup : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat →
      let cur := m5.read32 (envHtAddr slot)
      cur ≠ 0 → cur.toNat < declMaxEntries ∧ m5.read32 (declAddr cur + 4) ≠ name := by
    intro slot hs; dsimp only; rw [hhtEq slot hs]; intro hne
    obtain ⟨hcurLt, d', hfind, hdn, _⟩ := S.f3.arena.env_ht_sound slot hs hne
    have hcurLtN : (m.read32 (envHtAddr slot)).toNat < 524287 := hcurLt
    have hneDid : m.read32 (envHtAddr slot) ≠ g 5 := fun hEq => by
      have := S.f3.hdidLtCnt slot hs; rw [hEq] at this; omega
    have hcurA := declAddr_toNat _ hcurLt
    have hcur4 : (declAddr (m.read32 (envHtAddr slot)) + 4).toNat =
        0x32800000 + (m.read32 (envHtAddr slot)).toNat * 64 + 4 := by
      rw [UInt32.toNat_add, hcurA]; have : (4 : UInt32).toNat = 4 := rfl; omega
    have hr4 : m5.read32 (declAddr (m.read32 (envHtAddr slot)) + 4) =
        m.read32 (declAddr (m.read32 (envHtAddr slot)) + 4) :=
      read32_eq_of_read8_eq fun k hk => by
        apply hm5Agree
        rw [UInt32.toNat_add, hcur4, Nat.mod_eq_of_lt (by omega)]
        have hneN : (m.read32 (envHtAddr slot)).toNat ≠ (g 5).toNat := fun h => hneDid (u32_eq_of_toNat h)
        omega
    refine ⟨hcurLt, fun hEq => ?_⟩
    rw [hr4] at hEq; rw [hEq, hfresh] at hfind; cases hfind
  apply wp_localGet; simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  refine wp_call henvIns decode_env_insert (by rfl)
    (WasmTriple.mono_declPhase hsub (by rfl)
      (env_insert_complete_triple extendsVerticalEnv_vertical (by rw [hm5sz, hm1sz]; exact S.f3.arena.mem_size)
        hdidLt hdName hnameLt
        (by simp only [setAt, beq_self_eq_true, ↓reduceIte]; exact hgCntGt1)
        (by simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; exact hnoGrow)
        (by simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; exact B.envMaskLe)
        (by simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; exact S.hg40Pow2)
        (by simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; exact hoccLt)
        (by simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; exact hNoDup)) _ rfl) ?_
  rintro st3 ⟨hstk3, hg3, hsz3, _, slot, hslotLe, hmst3⟩
  refine ⟨[1], by simp [hstk3, takeResults], ?_⟩
  apply wp_nil
  have hslotLe' : slot.toNat ≤ (g 40).toNat := by simpa [setAt] using hslotLe
  have hml := B.envMaskLe; have hslotA := envHtAddr_toNat slot (by omega)
  have h60n : (60 : UInt32).toNat = 60 := rfl
  have h60m5 : m5.read32 60 = m.read32 60 :=
    read32_eq_of_read8_eq fun k hk =>
      hm5Agree _ (Or.inl (by rw [UInt32.toNat_add, h60n, Nat.mod_eq_of_lt (by omega)]; omega))
  have h60st3 : st3.mem.read32 60 = m5.read32 60 :=
    read32_eq_of_read8_eq fun k hk =>
      ByteMem.read8_store32_disjoint hmst3 (by rw [hslotA]; omega)
        (Or.inl (by rw [UInt32.toNat_add, h60n, Nat.mod_eq_of_lt (by omega)]; omega))
  refine ⟨Or.inl rfl, rfl, hg3, ?_⟩
  rw [hg3]
  exact B.consumeDecl (by rw [hsz3, hm5sz, hm1sz]) (by rw [h60st3, h60m5])

/-- **Bounded-Resource `Quot` Declaration Completeness**:
    Ingests the type of any `CoreIngestExpr` `Quot` declaration and inserts it via real
    compiled Wasm32 `$chk_insert_quot_decl` (`spec_253`) returning `[1]` and consuming
    1 decl slot from `ArenaBudget`. -/
theorem quot_decl_ingest_and_insert_complete
    {envM : ModuleEnv} {lStep eStep : VExpr → Nat}
    (hsub : SubVerticalNonTyping envM) (htc : TypingCompletenessContractsMono envM lStep eStep)
    {m : ByteMem} {g : Nat → UInt32} {env : VEnv} {lRem eRem dRem : Nat}
    {name : VName} {ty : VExpr}
    (S : CompleteState m g env)
    (B : ArenaBudget m g (exprLvlNeed ty + lRem) (exprNodeNeed ty + eRem) (dRem + 1))
    (hnameLt : name.toNat < 2097151) (hfresh : VEnv.find? env name = none)
    (htyCore : CoreIngestExpr ty) :
    ∃ (m1 m2 : ByteMem) (g1 g2 : Nat → UInt32) (typeE : UInt32) (fuel : Nat),
      IngestExec m g m1 g1 ∧
      byteExecRaw envM fuel spec_253.rawBytes [name, 0, 0, typeE] g1 m1 = some ([1], g2, m2) ∧
      ArenaBudget m2 g2 lRem eRem dRem := by
  obtain ⟨m1, g1, typeE, hIng, B1, S1, _, _, _, _⟩ := expr_ingest_complete ty htyCore S B
  have hTr := chk_insert_quot_decl_complete_triple hsub htc S1 B1 (lpOff := 0) (lpLen := 0) (typeE := typeE) hnameLt hfresh
  obtain ⟨F, hF⟩ := byteExecRaw_of_triple decode_chk_insert_quot_decl hTr [name, 0, 0, typeE] g1 m1 rfl
  obtain ⟨st', hExec, hstk, _, B2⟩ := hF F (Nat.le_refl F)
  rw [hstk] at hExec
  exact ⟨m1, st'.mem, g1, st'.globals, typeE, F, hIng, hExec, B2⟩

/-- Real 673-byte `$add_quot` (`spec_257`) completeness on already-initialized state (`g 15 ≠ 0`). -/
theorem add_quot_idempotent_complete
    (envM : ModuleEnv) {m g env lRem eRem dRem}
    (S : CompleteState m g env) (B : ArenaBudget m g lRem eRem dRem) (hinit : g 15 ≠ 0) :
    byteExecRaw envM 15 spec_257.rawBytes [] g m = some ([1], g, m) ∧
    ArenaBudget m g lRem eRem dRem ∧ Nonempty (CompleteState m g env) :=
  ⟨add_quot_already_init_sound envM g m hinit, B, ⟨S⟩⟩

/-- All 4 canonical `Quot` block declarations satisfy `isClosed` and `lparamsOk`. -/
theorem quot_block_budget_and_wf (nQuot nMk nEq nU nV : VName) :
    (quotType nU).isClosed ∧ (quotType nU).lparamsOk [nU] ∧
    (quotMkType nQuot nU).isClosed ∧ (quotMkType nQuot nU).lparamsOk [nU] ∧
    (quotLiftType nQuot nEq nU nV).isClosed ∧ (quotLiftType nQuot nEq nU nV).lparamsOk [nU, nV] ∧
    (quotIndType nQuot nMk nU).isClosed ∧ (quotIndType nQuot nMk nU).lparamsOk [nU] :=
  quot_types_closed_and_lparamsOk nQuot nMk nEq nU nV

-- =============================================================================
-- 3. Basic Inductives (`Unit`, `Bool`, `Nat`) & `$chk_validate_type_decl` (`spec_279`)
-- =============================================================================

/-- Exact decoded AST of `$chk_infer_sort` (func 235, 25 bytes). -/
def chkInferSortInstrs : List Instr :=
  [ .localGet 0, .call FuncId.infer_type, .localSet 1,
    .localGet 1, .i32Eqz, .ifElse .empty [.i32Const 0xFFFFFFFF, .ret] [],
    .localGet 1, .call FuncId.ensure_sort ]

theorem decode_chk_infer_sort :
    Decode.decodeBody rawBody_chk_infer_sort = some ⟨1, chkInferSortInstrs⟩ := rfl

/-- Total-correctness `WasmTriple` for `$chk_infer_sort` (func 235, 25 B) over
    size-indexed `TypingCompletenessContractsMono` + `ArenaBudget` + `ArenaMono`. -/
theorem chk_infer_sort_complete_triple
    {envM : ModuleEnv} {lStep eStep : VExpr → Nat}
    (hsub : SubVerticalNonTyping envM) (htc : TypingCompletenessContractsMono envM lStep eStep)
    {m : ByteMem} {g : Nat → UInt32} {env : VEnv} {lRem eRem dRem : Nat}
    (S : CompleteState m g env) {typeE : UInt32} {u : VLevel}
    (htV : S.f3.arena.exprValid typeE)
    (hSort : Spec.HasType env [] (S.f3.arena.denoteExpr typeE) (.sort u))
    (B : ArenaBudget m g (lStep (S.f3.arena.denoteExpr typeE) + lStep (S.f3.arena.denoteExpr typeE) + lRem)
      (eStep (S.f3.arena.denoteExpr typeE) + eStep (S.f3.arena.denoteExpr typeE) + eRem) dRem) :
    WasmTriple envM
      (fun st => st = ⟨initLocals [typeE], g, m, []⟩)
      chkInferSortInstrs
      (FuncPost (fun st' =>
        ∃ lvl : UInt32, st'.stack = [lvl] ∧ ¬(toInt32 lvl < 0) ∧
        ArenaBudget st'.mem st'.globals lRem eRem dRem ∧
        ∃ S' : CompleteState st'.mem st'.globals env, ArenaMono S.f3.arena S'.f3.arena)) := by
  have henvInf : envM FuncId.infer_type = some { numParams := 1, numResults := 1, rawBytes := rawBody_infer_type } :=
    hsub.get (by decide) rfl
  have henvSort : envM FuncId.ensure_sort = some { numParams := 1, numResults := 1, rawBytes := rawBody_ensure_sort } :=
    hsub.get (by decide) rfl
  rintro _ rfl; unfold chkInferSortInstrs FuncPost
  apply wp_localGet
  simp only [initLocals, List.getD, List.getElem?_cons_zero, Option.getD_some]
  have BInf : ArenaBudget m g (lStep (S.f3.arena.denoteExpr typeE) + (lStep (S.f3.arena.denoteExpr typeE) + lRem))
      (eStep (S.f3.arena.denoteExpr typeE) + (eStep (S.f3.arena.denoteExpr typeE) + eRem)) dRem :=
    B.mono (by omega) (by omega) (Nat.le_refl _)
  obtain ⟨tyId, htyNe0, bodyInf, hdecInf, htrInf⟩ := htc.inferTypeComplete S htV hSort BInf
  refine wp_call henvInf hdecInf (by rfl) (htrInf _ rfl) ?_
  rintro stI ⟨hstkI, BI, SI, hMonoI, htyIdV, hTypI⟩
  refine ⟨[tyId], by simp [hstkI, takeResults], ?_⟩
  apply wp_localSet; apply wp_localGet; apply wp_i32Eqz
  simp only [setAt, beq_self_eq_true, ↓reduceIte]
  apply wp_ifElse_false (by rw [beq_false_of_ne htyNe0]; rfl); apply wp_nil
  apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
  have htrSort := htc.ensureSortComplete SI htyIdV hTypI hSort BI
  refine wp_call henvSort decode_ensure_sort (by rfl) (htrSort _ rfl) ?_
  rintro stS ⟨lvl, hstkS, hnonneg, BS, SS, hMonoS⟩
  refine ⟨[lvl], by simp [hstkS, takeResults], ?_⟩
  apply wp_nil
  exact ⟨Or.inl rfl, lvl, rfl, hnonneg, BS, SS, hMonoI.trans hMonoS⟩

/-- **Real-Bytecode Total-Correctness Completeness of `$chk_validate_type_decl` (`spec_279`, 57 B)**:
    For ANY fresh, closed, monomorphic type declaration `(name, typeE)` with
    `Spec.HasType env [] (denoteExpr typeE) (.sort u)`, real compiled Wasm32
    `$chk_validate_type_decl` terminates returning `[1]` under size-indexed
    `TypingCompletenessContractsMono` + `ArenaBudget` + `ArenaMono`! -/
theorem chk_validate_type_decl_complete_triple
    {envM : ModuleEnv} {lStep eStep : VExpr → Nat}
    (hsub : SubVerticalNonTyping envM) (htc : TypingCompletenessContractsMono envM lStep eStep)
    {m : ByteMem} {g : Nat → UInt32} {env : VEnv} {lRem eRem dRem : Nat}
    (S : CompleteState m g env) {name typeE : UInt32} {u : VLevel}
    (hnameLt : name.toNat < 2097151) (hfresh : VEnv.find? env name = none)
    (htV : S.f3.arena.exprValid typeE)
    (hClosed : (S.f3.arena.denoteExpr typeE).isClosed)
    (hLpOk : (S.f3.arena.denoteExpr typeE).lparamsOk [])
    (hSort : Spec.HasType env [] (S.f3.arena.denoteExpr typeE) (.sort u))
    (B : ArenaBudget m g (lStep (S.f3.arena.denoteExpr typeE) + lStep (S.f3.arena.denoteExpr typeE) + lRem)
      (eStep (S.f3.arena.denoteExpr typeE) + eStep (S.f3.arena.denoteExpr typeE) + eRem) dRem) :
    WasmTriple envM
      (fun st => st = ⟨initLocals [name, typeE, 0, 0], g, m, []⟩)
      chkValidateTypeDeclInstrs
      (FuncPost (fun st' =>
        st'.stack = [1] ∧ ArenaBudget st'.mem st'.globals lRem eRem dRem ∧
        ∃ S' : CompleteState st'.mem st'.globals env, ArenaMono S.f3.arena S'.f3.arena)) := by
  have hNoLp : exprHasLpBit m typeE = false := by
    rw [S.f3.arena.expr_lp_sound typeE htV]
    exact VExpr.no_lp_of_lparamsOk_nil _ hLpOk
  have henvFind : envM FuncId.env_find = some { numParams := 1, numResults := 1, rawBytes := rawBody_env_find } :=
    hsub.get (by decide) rfl
  have henvClosed : envM FuncId.chk_is_closed = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_is_closed } :=
    hsub.get (by decide) rfl
  have henvLpOk : envM FuncId.chk_expr_lparams_ok = some { numParams := 3, numResults := 1, rawBytes := rawBody_chk_expr_lparams_ok } :=
    hsub.get (by decide) rfl
  have henvIS : envM FuncId.chk_infer_sort = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_infer_sort } :=
    hsub.get (by decide) rfl
  rintro _ rfl; unfold chkValidateTypeDeclInstrs FuncPost
  apply wp_localGet
  simp only [initLocals, List.getD, List.getElem?_cons_zero, Option.getD_some]
  refine wp_call henvFind decode_env_find (by rfl)
    (WasmTriple.mono_declPhase hsub (by rfl)
      (env_find_miss_triple extendsVerticalEnv_vertical S.f3.arena hnameLt S.f3.hgInit hfresh) _ rfl) ?_
  rintro st1 ⟨hstk1, hg1, hm1⟩
  refine ⟨[0], by simp [hstk1, takeResults], ?_⟩; rw [hg1, hm1]
  apply wp_ifElse_false (by decide); apply wp_nil
  apply wp_localGet
  simp only [initLocals, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  refine wp_call henvClosed Proofs.VerticalLeaf.decode_chk_is_closed (by rfl)
    (WasmTriple.mono_declPhase hsub (by rfl)
      (chk_is_closed_true_triple extendsVerticalEnv_vertical S.f3.arena htV hClosed) _ rfl) ?_
  rintro st2 ⟨hstk2, hg2, hm2⟩
  refine ⟨[1], by simp [hstk2, takeResults], ?_⟩; rw [hg2, hm2]
  apply wp_i32Eqz; apply wp_ifElse_false (by decide); apply wp_nil
  apply wp_localGet; apply wp_localGet; apply wp_localGet
  simp only [initLocals, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  obtain ⟨restLp, hdecLp⟩ := decode_chk_expr_lparams_ok_prefix
  refine wp_call henvLpOk hdecLp (by rfl)
    (chk_expr_lparams_ok_no_lp_sub hsub S.f3.arena.mem_size (S.f3.arena.expr_valid_lt typeE htV)
      (S.f3.arena.expr_valid_ne0 typeE htV) hNoLp _ rfl) ?_
  rintro st3 ⟨hstk3, hg3, hm3⟩
  refine ⟨[1], by simp [hstk3, takeResults], ?_⟩; rw [hg3, hm3]
  apply wp_i32Eqz; apply wp_ifElse_false (by decide); apply wp_nil
  apply wp_localGet
  simp only [initLocals, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  refine wp_call henvIS decode_chk_infer_sort (by rfl)
    (chk_infer_sort_complete_triple hsub htc S htV hSort B _ rfl) ?_
  rintro st4 ⟨lvl, hstk4, hnonneg, B4, S4, hMono4⟩
  refine ⟨[lvl], by simp [hstk4, takeResults], ?_⟩
  apply wp_i32Const; apply wp_i32GeS; apply wp_nil
  have hgeT : boolToU32 (decide (toInt32 lvl ≥ toInt32 0)) = 1 := by
    have : toInt32 0 = 0 := rfl; rw [this]
    have h0 : toInt32 lvl ≥ 0 := Int.not_lt.mp hnonneg
    simp [h0, boolToU32]
  exact ⟨Or.inl rfl, by simp [hgeT], B4, S4, hMono4⟩

/-- `Type 0 = Sort 1`, the canonical type of `Unit`, `Bool`, and `Nat`. -/
def type0Expr : VExpr := .sort (.succ .zero)

private theorem hasType_ind_const (nInd : VName) (lctx : VLctx) :
    Spec.HasType [VDecl.induct nInd [] type0Expr 0 0] lctx (.const nInd []) (.sort (.succ .zero)) := by
  have hfindI : VEnv.find? [VDecl.induct nInd [] type0Expr 0 0] nInd =
      some (VDecl.induct nInd [] type0Expr 0 0) := by simp [VEnv.find?, VDecl.name]
  have hty := Spec.HasType.const (env := [VDecl.induct nInd [] type0Expr 0 0]) (lctx := lctx) hfindI (ls := []) rfl
  simpa [VDecl.type, type0Expr, VExpr.substLevels, VLevel.subst] using hty

/-- `Unit : Type 0` with constructor `Unit.unit : Unit` satisfies `Spec.ValidInductStrict`. -/
theorem unit_validInductStrict (nUnit nCtor : VName) (hne : nCtor ≠ nUnit) :
    Spec.ValidInductStrict [] nUnit [] type0Expr (.succ .zero) 0 0
      [(nCtor, .const nUnit [], 0)] := by
  refine ⟨⟨rfl, List.nodup_nil, ⟨rfl, rfl⟩, trivial, .succ (.succ .zero), .sort _⟩, ?_⟩
  intro c hc; simp only [List.mem_singleton] at hc; subst hc
  refine ⟨⟨by simp [VEnv.find?, VDecl.name, beq_false_of_ne hne.symm],
    by simp [VEnv.find?, VDecl.name], List.nodup_nil, ⟨rfl, rfl⟩, by simp [VExpr.lparamsOk],
    .succ .zero, hasType_ind_const nUnit []⟩,
    Spec.ValidCtorFields.result (args := []) (by simp)⟩

/-- `Bool : Type 0` with constructors `Bool.false, Bool.true : Bool` satisfies `Spec.ValidInductStrict`. -/
theorem bool_validInductStrict (nBool nFalse nTrue : VName)
    (hf : nFalse ≠ nBool) (ht : nTrue ≠ nBool) :
    Spec.ValidInductStrict [] nBool [] type0Expr (.succ .zero) 0 0
      [(nFalse, .const nBool [], 0), (nTrue, .const nBool [], 0)] := by
  refine ⟨⟨rfl, List.nodup_nil, ⟨rfl, rfl⟩, trivial, .succ (.succ .zero), .sort _⟩, ?_⟩
  intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · refine ⟨⟨by simp [VEnv.find?, VDecl.name, beq_false_of_ne hf.symm],
      by simp [VEnv.find?, VDecl.name], List.nodup_nil, ⟨rfl, rfl⟩, by simp [VExpr.lparamsOk],
      .succ .zero, hasType_ind_const nBool []⟩,
      Spec.ValidCtorFields.result (args := []) (by simp)⟩
  · refine ⟨⟨by simp [VEnv.find?, VDecl.name, beq_false_of_ne ht.symm],
      by simp [VEnv.find?, VDecl.name], List.nodup_nil, ⟨rfl, rfl⟩, by simp [VExpr.lparamsOk],
      .succ .zero, hasType_ind_const nBool []⟩,
      Spec.ValidCtorFields.result (args := []) (by simp)⟩

/-- `Nat : Type 0` with constructors `Nat.zero : Nat` and `Nat.succ : Nat → Nat`
    satisfies `Spec.ValidInductStrict` (including strict positivity of `Nat → Nat`). -/
theorem nat_validInductStrict (nNat nZero nSucc : VName)
    (hz : nZero ≠ nNat) (hs : nSucc ≠ nNat) :
    Spec.ValidInductStrict [] nNat [] type0Expr (.succ .zero) 0 0
      [(nZero, .const nNat [], 0),
       (nSucc, .forallE 0 (.const nNat []) (.const nNat []) 0, 1)] := by
  let envN : VEnv := [VDecl.induct nNat [] type0Expr 0 0]
  refine ⟨⟨rfl, List.nodup_nil, ⟨rfl, rfl⟩, trivial, .succ (.succ .zero), .sort _⟩, ?_⟩
  intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · refine ⟨⟨by simp [VEnv.find?, VDecl.name, beq_false_of_ne hz.symm],
      by simp [VEnv.find?, VDecl.name], List.nodup_nil, ⟨rfl, rfl⟩, by simp [VExpr.lparamsOk],
      .succ .zero, hasType_ind_const nNat []⟩,
      Spec.ValidCtorFields.result (args := []) (by simp)⟩
  · have hSuccTy : Spec.HasType envN [] (.forallE 0 (.const nNat []) (.const nNat []) 0)
        (.sort (.imax (.succ .zero) (.succ .zero))) :=
      .forallE (fid := 0) (hasType_ind_const nNat []) (by simp [VLctx.find?]) rfl rfl (by
        simpa [VExpr.instantiate1, VExpr.instantiate1At] using
          hasType_ind_const nNat [{ fvarId := 0, type := .const nNat [], val? := none }])
    refine ⟨⟨by simp [VEnv.find?, VDecl.name, beq_false_of_ne hs.symm],
      by simp [VEnv.find?, VDecl.name], List.nodup_nil, ⟨rfl, rfl⟩,
      by simp [VExpr.lparamsOk], .imax (.succ .zero) (.succ .zero), hSuccTy⟩, ?_⟩
    exact Spec.ValidCtorFields.field (fid := 0) (u := .succ .zero)
      (hasType_ind_const nNat [])
      (Spec.StrictlyPositive.recApp (ls := []) (args := []) List.mem_cons_self (by simp))
      (fun _ _ => Nat.le_refl _) rfl rfl rfl (by
        simpa [VExpr.instantiate1, VExpr.instantiate1At, VExpr.mkAppList] using
          Spec.ValidCtorFields.result (env := envN) (indNames := [nNat]) (indName := nNat)
            (indLvl := .succ .zero) (lctx := [{ fvarId := 0, type := .const nNat [], val? := none }])
            (ls := []) (args := []) (by simp))

/-- **Flagship Basic-Inductive Validation Completeness from `postKernelInit`**:
    For `Unit`, `Bool`, or `Nat` (any fresh name `< 2097151`), real compiled Wasm32
    `$level_intern` / `$expr_alloc_node` ingests `Type 0 = Sort 1` (`1` level, `1` expr)
    and real compiled Wasm32 `$chk_validate_type_decl` (`spec_279`, 57 B) accepts it
    returning `[1]`, preserving `CompleteState`! -/
theorem basic_inductive_validate_from_init
    {envM : ModuleEnv} {lStep eStep : VExpr → Nat}
    (hsub : SubVerticalNonTyping envM) (htc : TypingCompletenessContractsMono envM lStep eStep)
    (indName : VName) (hnameLt : indName.toNat < 2097151)
    (hLvlBnd : exprLvlNeed type0Expr + (lStep type0Expr + lStep type0Expr) ≤ 32766)
    (hExprBnd : exprNodeNeed type0Expr + (eStep type0Expr + eStep type0Expr) ≤ 196606) :
    ∃ (m1 m2 : ByteMem) (g1 g2 : Nat → UInt32) (typeE : UInt32) (fuel : Nat),
      IngestExec postInitMem postInitGlobals m1 g1 ∧
      byteExecRaw envM fuel spec_279.rawBytes [indName, typeE, 0, 0] g1 m1 = some ([1], g2, m2) ∧
      Nonempty (CompleteState m2 g2 []) := by
  obtain ⟨⟨S0⟩, hsize, h60⟩ := postKernelInit_completeState
  have B0 : ArenaBudget postInitMem postInitGlobals
      (exprLvlNeed type0Expr + (lStep type0Expr + lStep type0Expr + 0))
      (exprNodeNeed type0Expr + (eStep type0Expr + eStep type0Expr + 0)) 0 :=
    postInit_arenaBudget hsize h60 (by omega) (by omega) (by decide)
  obtain ⟨m1, g1, typeE, hIng, B1, S1, htV, htD, _, _⟩ :=
    expr_ingest_complete type0Expr trivial S0 B0
  have hTr := chk_validate_type_decl_complete_triple hsub htc S1 (name := indName) (typeE := typeE)
    (u := .succ (.succ .zero)) hnameLt rfl htV (by rw [htD]; exact ⟨rfl, rfl⟩)
    (by rw [htD]; trivial) (by rw [htD]; exact .sort _) (by rw [htD]; exact B1)
  obtain ⟨F, hF⟩ := byteExecRaw_of_triple decode_chk_validate_type_decl hTr [indName, typeE, 0, 0] g1 m1 rfl
  obtain ⟨st', hExec, hstk, _, S2, _⟩ := hF F (Nat.le_refl F)
  rw [hstk] at hExec
  exact ⟨m1, st'.mem, g1, st'.globals, typeE, F, hIng, hExec, ⟨S2⟩⟩

end Proofs.Completeness
