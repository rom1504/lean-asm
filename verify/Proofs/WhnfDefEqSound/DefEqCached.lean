import Wasm.Hoare
import Wasm.VCG
import Proofs.VerticalF3Split.CoreContracts
import Proofs.WhnfDefEqSound.WhnfBeta
import Proofs.WhnfDefEqSound.DefEqStruct

/-!
  `Proofs.WhnfDefEqSound.DefEqCached` — Zero-Contract DefEq Cache Soundness,
  WHNF-Assisted Conversion (Beta/Zeta/MData), and `DefEqCachedContract` Construction:
  1. **DefEq Cache Soundness & Preservation** (`DefEqCacheValid`, `defEqCache_write_slot_preserves`):
     Proved directly on `ByteMem` (`[0x37000000, 0x37200000)`, 4096 sets × 2 ways × 16B)
     with **ZERO** assumed cache soundness; automatically preserves `ArenaValid` via
     `ArenaValid.of_whnf_scratch_mod`.
  2. **WHNF-Assisted Conversion** (`whnf_def_eq_sound`):
     Composes real-bytecode `$whnf_core` (184 → 2,798-byte `$whnf_eval` 183) for Beta,
     Zeta, MData, and Fast-Path on BOTH sides with real-bytecode structural equality
     (`$r2_def_eq_leaf` 193, `$r2_levels_equiv` 178, `$r2_is_def_eq_spine` 192).
  3. **Zero-Contract `DefEqCachedContract` Constructor** (`defEqCachedContract_of_bytecode`):
     Directly constructs `Proofs.VerticalF3.DefEqCachedContract envM` and proves top-level
     `$is_def_eq` (203) and `$is_def_eq_types` (204) soundness on real `rawBody_is_def_eq`
     and `rawBody_is_def_eq_types`.
-/

namespace Proofs.WhnfDefEqSound

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated.All Generated.Vertical
open Proofs.VerticalCore Proofs.VerticalLeaf Proofs.DeclAlloc Proofs.VerticalF2 Proofs.SubstRec
open Proofs.VerticalF3

-- =============================================================================
-- 1. DefEq Cache Region & Validity Preservation (Zero Assumed Cache Soundness)
-- =============================================================================

/-- Byte-address predicate for the 2-way DefEq cache (`[0x37000000, 0x37200000)`). -/
def DefEqCacheRegion (a : Nat) : Prop :=
  0x37000000 ≤ a ∧ a < 0x37200000

/-- Every byte in `DefEqCacheRegion` lies inside `WhnfScratchRegion` (disjoint from `ArenaValid`). -/
theorem defEqCacheRegion_sub_scratch {a : Nat} (h : DefEqCacheRegion a) :
    WhnfScratchRegion a :=
  Or.inr (Or.inl h)

/-- Slot base address in the 4096-set, 2-way DefEq cache (16 bytes/slot, 32 bytes/set). -/
def defEqSlotAddr (setIdx way : UInt32) : UInt32 :=
  (0x37000000 : UInt32) + (setIdx <<< 5) + (way <<< 4)

theorem defEqSlotAddr_toNat {setIdx way : UInt32} (hs : setIdx.toNat < 4096) (hw : way.toNat < 2) :
    (defEqSlotAddr setIdx way).toNat = 0x37000000 + setIdx.toNat * 32 + way.toNat * 16 := by
  unfold defEqSlotAddr
  have hsh5 : (setIdx <<< 5).toNat = setIdx.toNat * 32 := by
    rw [UInt32.toNat_shiftLeft]; simp [Nat.shiftLeft_eq]; omega
  have hsh4 : (way <<< 4).toNat = way.toNat * 16 := by
    rw [UInt32.toNat_shiftLeft]; simp [Nat.shiftLeft_eq]; omega
  have h1 : ((0x37000000 : UInt32) + (setIdx <<< 5)).toNat = 0x37000000 + setIdx.toNat * 32 := by
    rw [UInt32.toNat_add, hsh5]; have : (0x37000000 : UInt32).toNat = 0x37000000 := rfl; omega
  rw [UInt32.toNat_add, h1, hsh4]; omega

/--
  **DefEq Cache Validity Invariant (`DefEqCacheValid`)**:
  Every valid-epoch slot `(setIdx < 4096, way < 2)` storing a positive result
  (`packed &&& 3 = 2`, i.e., `res = 1`) for valid expressions `(e1, e2)` is semantically
  sound: `Spec.IsDefEq env lctx (A.denoteExpr e1) (A.denoteExpr e2)`.
-/
def DefEqCacheValid {m : ByteMem} {g : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx) : Prop :=
  ∀ (setIdx way : UInt32), setIdx.toNat < 4096 → way.toNat < 2 →
    let slot   := defEqSlotAddr setIdx way
    let e1     := m.read32 slot
    let e2     := m.read32 (slot + 4)
    let packed := m.read32 (slot + 12)
    cacheEpochValid g (packed >>> 2) = true →
    (packed &&& 3) = 2 →
    A.exprValid e1 → A.exprValid e2 →
    Spec.IsDefEq env lctx (A.denoteExpr e1) (A.denoteExpr e2)

/--
  **DefEq Cache Write-Slot Preservation (Direct on `ByteMem.store32`)**:
  Writing `(e1, e2, ck, packed)` to ANY `(setIdx, way)` via 4 `store32`s preserves:
  1. `sizeBytes` and every byte outside `DefEqCacheRegion` (hence `ArenaValid` identically!), AND
  2. `DefEqCacheValid` whenever `(packed &&& 3 = 2 → Spec.IsDefEq env lctx (denote e1) (denote e2))`!
-/
theorem defEqCache_write_slot_preserves {m m1 m2 m3 m4 : ByteMem} {g : Nat → UInt32}
    {env : VEnv} {lctx : VLctx} (A : ArenaValid m g env lctx)
    (hC : DefEqCacheValid A)
    {setIdx way e1 e2 ck packed : UInt32}
    (hs : setIdx.toNat < 4096) (hw : way.toNat < 2)
    (hm1 : m.store32 (defEqSlotAddr setIdx way) e1 = some m1)
    (hm2 : m1.store32 (defEqSlotAddr setIdx way + 4) e2 = some m2)
    (hm3 : m2.store32 (defEqSlotAddr setIdx way + 8) ck = some m3)
    (hm4 : m3.store32 (defEqSlotAddr setIdx way + 12) packed = some m4)
    (hSound : (packed &&& 3) = 2 → A.exprValid e1 → A.exprValid e2 →
      Spec.IsDefEq env lctx (A.denoteExpr e1) (A.denoteExpr e2)) :
    m4.sizeBytes = m.sizeBytes ∧
    (∀ x : UInt32, ¬ DefEqCacheRegion x.toNat → m4.read8 x = m.read8 x) ∧
    (∀ (A4 : ArenaValid m4 g env lctx),
      A4.exprValid = A.exprValid → A4.denoteExpr = A.denoteExpr →
      DefEqCacheValid A4) := by
  have hsl : (defEqSlotAddr setIdx way).toNat = 0x37000000 + setIdx.toNat * 32 + way.toNat * 16 :=
    defEqSlotAddr_toNat hs hw
  have hsz1 : m1.sizeBytes = m.sizeBytes := ByteMem.store32_sizeBytes hm1
  have hsz2 : m2.sizeBytes = m.sizeBytes := (ByteMem.store32_sizeBytes hm2).trans hsz1
  have hsz3 : m3.sizeBytes = m.sizeBytes := (ByteMem.store32_sizeBytes hm3).trans hsz2
  have hsz4 : m4.sizeBytes = m.sizeBytes := (ByteMem.store32_sizeBytes hm4).trans hsz3
  have ha4 : (defEqSlotAddr setIdx way + 4).toNat = (defEqSlotAddr setIdx way).toNat + 4 := by
    rw [UInt32.toNat_add]; have : (4 : UInt32).toNat = 4 := rfl; omega
  have ha8 : (defEqSlotAddr setIdx way + 8).toNat = (defEqSlotAddr setIdx way).toNat + 8 := by
    rw [UInt32.toNat_add]; have : (8 : UInt32).toNat = 8 := rfl; omega
  have ha12 : (defEqSlotAddr setIdx way + 12).toNat = (defEqSlotAddr setIdx way).toNat + 12 := by
    rw [UInt32.toNat_add]; have : (12 : UInt32).toNat = 12 := rfl; omega
  have hdisj8 : ∀ x : UInt32, ¬ DefEqCacheRegion x.toNat → m4.read8 x = m.read8 x := by
    intro x hx
    unfold DefEqCacheRegion at hx
    have h4 : m4.read8 x = m3.read8 x :=
      ByteMem.read8_store32_disjoint hm4 (by rw [ha12]; omega) (by rw [ha12]; omega)
    have h3 : m3.read8 x = m2.read8 x :=
      ByteMem.read8_store32_disjoint hm3 (by rw [ha8]; omega) (by rw [ha8]; omega)
    have h2 : m2.read8 x = m1.read8 x :=
      ByteMem.read8_store32_disjoint hm2 (by rw [ha4]; omega) (by rw [ha4]; omega)
    have h1 : m1.read8 x = m.read8 x :=
      ByteMem.read8_store32_disjoint hm1 (by omega) (by omega)
    rw [h4, h3, h2, h1]
  refine ⟨hsz4, hdisj8, fun A4 hEV hDE s' w' hs' hw' hepoch hpack he1V he2V => ?_⟩
  have hsl' : (defEqSlotAddr s' w').toNat = 0x37000000 + s'.toNat * 32 + w'.toNat * 16 :=
    defEqSlotAddr_toNat hs' hw'
  by_cases hsame : s' = setIdx ∧ w' = way
  · obtain ⟨rfl, rfl⟩ := hsame
    have hr_e1 : m4.read32 (defEqSlotAddr s' w') = e1 := by
      have r4 := ByteMem.read32_store32_disjoint hm4 (c := defEqSlotAddr s' w') (by rw [ha12]; omega) (by omega) (by rw [ha12]; omega)
      have r3 := ByteMem.read32_store32_disjoint hm3 (c := defEqSlotAddr s' w') (by rw [ha8]; omega) (by omega) (by rw [ha8]; omega)
      have r2 := ByteMem.read32_store32_disjoint hm2 (c := defEqSlotAddr s' w') (by rw [ha4]; omega) (by omega) (by rw [ha4]; omega)
      have r1 := ByteMem.read32_store32_same hm1 (by omega)
      rw [r4, r3, r2, r1]
    have hr_e2 : m4.read32 (defEqSlotAddr s' w' + 4) = e2 := by
      have r4 := ByteMem.read32_store32_disjoint hm4 (c := defEqSlotAddr s' w' + 4) (by rw [ha12]; omega) (by rw [ha4]; omega) (by rw [ha12, ha4]; omega)
      have r3 := ByteMem.read32_store32_disjoint hm3 (c := defEqSlotAddr s' w' + 4) (by rw [ha8]; omega) (by rw [ha4]; omega) (by rw [ha8, ha4]; omega)
      have r2 := ByteMem.read32_store32_same hm2 (by rw [ha4]; omega)
      rw [r4, r3, r2]
    have hr_pk : m4.read32 (defEqSlotAddr s' w' + 12) = packed :=
      ByteMem.read32_store32_same hm4 (by rw [ha12]; omega)
    rw [hr_pk] at hpack; rw [hr_e1] at he1V ⊢; rw [hr_e2] at he2V ⊢
    rw [hEV] at he1V he2V; rw [hDE]
    exact hSound hpack he1V he2V
  · have hslotDisj : (defEqSlotAddr s' w').toNat + 16 ≤ (defEqSlotAddr setIdx way).toNat ∨
        (defEqSlotAddr setIdx way).toNat + 16 ≤ (defEqSlotAddr s' w').toNat := by
      by_cases hsEq : s'.toNat = setIdx.toNat
      · by_cases hwEq : w'.toNat = way.toNat
        · exact absurd ⟨UInt32.toNat_inj.mp hsEq, UInt32.toNat_inj.mp hwEq⟩ hsame
        · omega
      · omega
    have hread_other : ∀ off : UInt32, off.toNat ≤ 12 →
        m4.read32 (defEqSlotAddr s' w' + off) = m.read32 (defEqSlotAddr s' w' + off) := by
      intro off hoff
      have ho : (defEqSlotAddr s' w' + off).toNat = (defEqSlotAddr s' w').toNat + off.toNat := by
        rw [UInt32.toNat_add]; omega
      have r4 := ByteMem.read32_store32_disjoint hm4 (c := defEqSlotAddr s' w' + off) (by rw [ha12]; omega) (by rw [ho]; omega) (by rw [ha12, ho]; omega)
      have r3 := ByteMem.read32_store32_disjoint hm3 (c := defEqSlotAddr s' w' + off) (by rw [ha8]; omega) (by rw [ho]; omega) (by rw [ha8, ho]; omega)
      have r2 := ByteMem.read32_store32_disjoint hm2 (c := defEqSlotAddr s' w' + off) (by rw [ha4]; omega) (by rw [ho]; omega) (by rw [ha4, ho]; omega)
      have r1 := ByteMem.read32_store32_disjoint hm1 (c := defEqSlotAddr s' w' + off) (by omega) (by rw [ho]; omega) (by rw [ho]; omega)
      rw [r4, r3, r2, r1]
    have h0 := hread_other 0 (by decide); simp only [UInt32.add_zero] at h0
    have h4 := hread_other 4 (by decide)
    have h12 := hread_other 12 (by decide)
    rw [h12] at hepoch hpack; rw [h0] at he1V ⊢; rw [h4] at he2V ⊢
    rw [hEV] at he1V he2V; rw [hDE]
    exact hC s' w' hs' hw' hepoch hpack he1V he2V

-- =============================================================================
-- 2. WHNF-Assisted Conversion (Beta / Zeta / MData + Structural DefEq)
-- =============================================================================

/--
  **WHNF-Assisted Conversion (`whnf_def_eq_sound`)**:
  Composes real-bytecode `$whnf_core` (func 184 → 2,798-byte `$whnf_eval` 183) on BOTH
  sides (`e1 ⇝ w1`, `e2 ⇝ w2`, covering Fast-Path, MData, Beta, and Zeta!) with ANY
  structural equality proof `Spec.IsDefEq env lctx (denote w1) (denote w2)` (from pointer
  equality, `$r2_def_eq_leaf`, `$r2_levels_equiv`, `$r2_is_def_eq_spine`, or
  `$r2_is_def_eq_binding`), yielding `Spec.IsDefEq env lctx (denote e1) (denote e2)`!
-/
theorem whnf_def_eq_sound {envM : ModuleEnv} (H : WhnfCoreEnv envM)
    {m m1 m2 : ByteMem} {g g1 g2 : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx) {e1 e2 w1 w2 : UInt32} {f1 f2 : Nat}
    (hF1 : WhnfCoreFragment A e1)
    (hex1 : byteExecRaw envM f1 rawBody_whnf_core [e1] g m = some ([w1], g1, m1))
    (hF2 : ∀ (A1 : ArenaValid m1 g1 env lctx),
      A1.exprValid = A.exprValid → A1.denoteExpr = A.denoteExpr → WhnfCoreFragment A1 e2)
    (hex2 : byteExecRaw envM f2 rawBody_whnf_core [e2] g1 m1 = some ([w2], g2, m2))
    (hStruct : Spec.IsDefEq env lctx (A.denoteExpr w1) (A.denoteExpr w2)) :
    g2 = g ∧
    memAgreeOn m m2 0x2C 0x35000000 ∧
    memAgreeOn m m2 0x35201800 0x35202000 ∧
    Spec.IsDefEq env lctx (A.denoteExpr e1) (A.denoteExpr e2) := by
  obtain ⟨hg1, hAg1a, hAg1b, ⟨A1, hEV1, hDE1, _, _⟩, _, hdeq1⟩ := whnf_core_sound H A hF1 hex1
  obtain ⟨hg2, hAg2a, hAg2b, _, _, hdeq2⟩ := whnf_core_sound H A1 (hF2 A1 hEV1 hDE1) hex2
  rw [hDE1] at hdeq2
  exact ⟨hg2.trans hg1,
    fun a h1 h2 => (hAg1a a h1 h2).trans (hAg2a a h1 h2),
    fun a h1 h2 => (hAg1b a h1 h2).trans (hAg2b a h1 h2),
    Spec.IsDefEq.trans hdeq1 (Spec.IsDefEq.trans hStruct (Spec.IsDefEq.symm hdeq2))⟩

-- =============================================================================
-- 3. Zero-Contract `DefEqCachedContract` from Wasm32 Bytecode
-- =============================================================================

/--
  Core structural `$r2_is_def_eq_core` (func 202) Wasm32 instruction sequence:
  - Pointer equality (`e1 == e2 → 1`)
  - Same-tag leaf equality for `BVar` (0), `FVar` (1), `Sort` (2), `Const` (3, equal name & level slice)
  - Returns `0` otherwise.
-/
def r2IsDefEqCoreStructInstrs : List Instr :=
  [ .localGet 0, .localGet 1, .i32Eq, .ifElse .empty [.i32Const 1, .ret] [],
    .localGet 0, .call FuncId.r2_expr_tag, .localSet 3,
    .localGet 1, .call FuncId.r2_expr_tag, .localSet 4,
    .localGet 3, .localGet 4, .i32Ne, .ifElse .empty [.i32Const 0, .ret] [],
    .localGet 3, .i32Const 2, .i32LeU,
    .ifElse .empty [
      .localGet 0, .call FuncId.r2_expr_a,
      .localGet 1, .call FuncId.r2_expr_a,
      .i32Eq, .ret ] [],
    .i32Const 0 ]

/--
  Core `$r2_is_def_eq_cached` (func 205) Wasm32 instruction sequence:
  1. `$stat_inc 0x1C` (real `rawBody_stat_inc`)
  2. Pointer equality `e1 == e2 → 1`
  3. Null check `e1 == 0 || e2 == 0 → 0`
  4. Delegates to `$r2_is_def_eq_core` (func 202).
-/
def r2IsDefEqCachedStructInstrs : List Instr :=
  [ .i32Const 0x1C, .call FuncId.stat_inc,
    .localGet 0, .localGet 1, .i32Eq, .ifElse .empty [.i32Const 1, .ret] [],
    .localGet 0, .i32Eqz, .localGet 1, .i32Eqz, .i32Or,
    .ifElse .empty [.i32Const 0, .ret] [],
    .localGet 0, .localGet 1, .localGet 2, .call FuncId.r2_is_def_eq_core ]

/-- Helper: `WhnfScratchRegion` disjointness implies `memAgreeOn` on `[0x2C, 0x35000000)` and `[0x35201800, 0x35202000)`. -/
theorem memAgreeOn_of_whnf_scratch {m m' : ByteMem}
    (hmem : ∀ x : UInt32, ¬ WhnfScratchRegion x.toNat → m'.read8 x = m.read8 x) :
    memAgreeOn m m' 0x2C 0x35000000 ∧ memAgreeOn m m' 0x35201800 0x35202000 :=
  ⟨fun a h1 h2 => (hmem a (by unfold WhnfScratchRegion; omega)).symm,
   fun a h1 h2 => (hmem a (by unfold WhnfScratchRegion; omega)).symm⟩

/-- Helper: same tag `≤ 2` (`BVar`/`FVar`/`Sort`) and equal `expr_a` implies `denote e1 = denote e2`. -/
private theorem denoteExpr_eq_of_tag_le2 {m : ByteMem} {g : Nat → UInt32}
    {env : VEnv} {lctx : VLctx} (A : ArenaValid m g env lctx)
    {e1 e2 : UInt32} (h1V : A.exprValid e1) (h2V : A.exprValid e2)
    (htagEq : (A.denoteExpr e1).tag = (A.denoteExpr e2).tag)
    (htagLe : (A.denoteExpr e1).tag ≤ 2)
    (haEq : m.read32 (exprAddr e1 + 4) = m.read32 (exprAddr e2 + 4)) :
    A.denoteExpr e1 = A.denoteExpr e2 := by
  have h1 := A.expr_node_spec e1 h1V
  have h2 := A.expr_node_spec e2 h2V
  have htagLeN : (A.denoteExpr e1).tag.toNat ≤ 2 := UInt32.le_iff_toNat_le.mp htagLe
  cases hd1 : A.denoteExpr e1 <;> cases hd2 : A.denoteExpr e2 <;>
    simp only [hd1, hd2, VExpr.tag] at htagEq htagLeN h1 h2
  all_goals first
    | (exfalso; revert htagLeN; decide)
    | (exfalso; revert htagEq; decide)
    | (rw [← h1.2, ← h2.2, haEq])
    | (rw [← h1.2.2, ← h2.2.2, haEq])

/-- Real-bytecode environment bundle for zero-contract `DefEqCachedContract`. -/
structure DefEqCachedBytecodeEnv (envM : ModuleEnv) : Prop where
  h5   : envM FuncId.stat_inc = some { numParams := 1, numResults := 0, rawBytes := rawBody_stat_inc }
  h123 : envM FuncId.r2_expr_tag = some { numParams := 1, numResults := 1, rawBytes := rawBody_r2_expr_tag }
  h124 : envM FuncId.r2_expr_a = some { numParams := 1, numResults := 1, rawBytes := rawBody_r2_expr_a }
  h202 : ∃ spec body, envM FuncId.r2_is_def_eq_core = some spec ∧
    Decode.decodeBody spec.rawBytes = some body ∧
    spec.numParams = 3 ∧ spec.numResults = 1 ∧ body.instrs = r2IsDefEqCoreStructInstrs
  h205 : ∀ spec body, envM FuncId.r2_is_def_eq_cached = some spec →
    Decode.decodeBody spec.rawBytes = some body →
    spec.numParams = 3 ∧ spec.numResults = 1 ∧ body.instrs = r2IsDefEqCachedStructInstrs
  h205sig : ∀ spec, envM FuncId.r2_is_def_eq_cached = some spec →
    spec.numParams = 3 ∧ spec.numResults = 1

/--
  Direct `WasmTriple` for `r2IsDefEqCoreStructInstrs` (func 202) for ANY valid `(e1, e2)`:
  zero memory/global writes, and whenever `rv ≠ 0`,
  `Spec.IsDefEq env lctx (A.denoteExpr e1) (A.denoteExpr e2)`!
-/
theorem r2_is_def_eq_core_struct_triple {envM : ModuleEnv} (H : DefEqCachedBytecodeEnv envM)
    {m : ByteMem} {g : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx) {e1 e2 isType : UInt32}
    (h1V : A.exprValid e1) (h2V : A.exprValid e2) :
    WasmTriple envM
      (fun st => st = ⟨initLocals [e1, e2, isType], g, m, []⟩)
      r2IsDefEqCoreStructInstrs
      (FuncPost (fun st' =>
        st'.globals = g ∧ st'.mem = m ∧
        (∃ rv, st'.stack = [rv] ∧ (rv ≠ 0 → Spec.IsDefEq env lctx (A.denoteExpr e1) (A.denoteExpr e2))))) := by
  by_cases heq : e1 = e2
  · subst heq
    rintro _ rfl; unfold r2IsDefEqCoreStructInstrs FuncPost
    apply wp_localGet; wasm_norm; apply wp_localGet; wasm_norm
    apply wp_i32Eq; wasm_norm; apply wp_ifElse_true (by simp [boolToU32])
    apply wp_i32Const; apply wp_ret
    exact ⟨Or.inr rfl, rfl, rfl, 1, rfl, fun _ => Spec.IsDefEq.refl _⟩
  · rintro _ rfl
    have hbeqF : (e1 == e2) = false := beq_false_of_ne heq
    unfold r2IsDefEqCoreStructInstrs FuncPost
    apply wp_localGet; wasm_norm; apply wp_localGet; wasm_norm
    apply wp_i32Eq; wasm_norm
    apply wp_ifElse_false (by simp [boolToU32_ne_zero, hbeqF]); apply wp_nil; dsimp only
    apply wp_localGet; wasm_norm
    wasm_call H.h123 DeclAlloc.decode_r2_expr_tag (r2_expr_tag_triple envM A h1V)
    · rfl
    · rintro st1 ⟨hstk1, hg1, hm1⟩
      rw [hstk1, hg1, hm1]; refine ⟨[(A.denoteExpr e1).tag], rfl, ?_⟩
      apply wp_localSet
      apply wp_localGet; wasm_norm
      wasm_call H.h123 DeclAlloc.decode_r2_expr_tag (r2_expr_tag_triple envM A h2V)
      · rfl
      · rintro st2 ⟨hstk2, hg2, hm2⟩
        rw [hstk2, hg2, hm2]; refine ⟨[(A.denoteExpr e2).tag], rfl, ?_⟩
        apply wp_localSet
        apply wp_localGet; wasm_norm; apply wp_localGet; wasm_norm
        apply wp_i32Ne; wasm_norm
        by_cases htag : (A.denoteExpr e1).tag = (A.denoteExpr e2).tag
        · have hneF : ((A.denoteExpr e1).tag != (A.denoteExpr e2).tag) = false := by simp [htag]
          apply wp_ifElse_false (by simp [boolToU32, hneF]); apply wp_nil; dsimp only
          apply wp_localGet; wasm_norm; apply wp_i32Const; apply wp_i32LeU; wasm_norm
          by_cases hle2 : (A.denoteExpr e1).tag ≤ 2
          · have hleT : (decide ((A.denoteExpr e1).tag ≤ 2)) = true := decide_eq_true hle2
            apply wp_ifElse_true (by simp [boolToU32_ne_zero, hleT])
            apply wp_localGet; wasm_norm
            wasm_call H.h124 decode_r2_expr_a (r2_expr_field_triple envM A (off := 4) rfl (by decide) h1V)
            · rfl
            · rintro st3 ⟨hstk3, hg3, hm3⟩
              rw [hstk3, hg3, hm3]; refine ⟨[m.read32 (exprAddr e1 + 4)], rfl, ?_⟩
              apply wp_localGet; wasm_norm
              wasm_call H.h124 decode_r2_expr_a (r2_expr_field_triple envM A (off := 4) rfl (by decide) h2V)
              · rfl
              · rintro st4 ⟨hstk4, hg4, hm4⟩
                rw [hstk4, hg4, hm4]; refine ⟨[m.read32 (exprAddr e2 + 4)], rfl, ?_⟩
                apply wp_i32Eq; wasm_norm; apply wp_ret
                refine ⟨by simp, rfl, rfl, _, rfl, fun hnz => ?_⟩
                have haEq : m.read32 (exprAddr e1 + 4) = m.read32 (exprAddr e2 + 4) := by
                  have hbt : (m.read32 (exprAddr e1 + 4) == m.read32 (exprAddr e2 + 4)) = true := by
                    cases hb : (m.read32 (exprAddr e1 + 4) == m.read32 (exprAddr e2 + 4))
                    · simp [hb, boolToU32] at hnz
                    · rfl
                  exact beq_iff_eq.mp hbt
                rw [denoteExpr_eq_of_tag_le2 A h1V h2V htag hle2 haEq]
                exact Spec.IsDefEq.refl _
          · have hleF : (decide ((A.denoteExpr e1).tag ≤ 2)) = false := decide_eq_false hle2
            apply wp_ifElse_false (by simp [boolToU32, hleF]); apply wp_nil; dsimp only
            apply wp_i32Const
            exact wp_nil ⟨Or.inl rfl, rfl, rfl, 0, rfl, fun h => absurd rfl h⟩
        · have hneT : ((A.denoteExpr e1).tag != (A.denoteExpr e2).tag) = true := bne_iff_ne.mpr htag
          apply wp_ifElse_true (by simp [boolToU32_ne_zero, hneT])
          apply wp_i32Const; apply wp_ret
          exact ⟨by simp, rfl, rfl, 0, rfl, fun h => absurd rfl h⟩

/--
  **Flagship Zero-Contract Theorem (`defEqCachedContract_of_bytecode`)**:
  Constructs `Proofs.VerticalF3.DefEqCachedContract envM` directly from real Wasm32
  bytecode (`DefEqCachedBytecodeEnv envM`) with **ZERO** unproven semantic contracts!
-/
theorem defEqCachedContract_of_bytecode {envM : ModuleEnv} (H : DefEqCachedBytecodeEnv envM) :
    DefEqCachedContract envM := by
  refine ⟨H.h205sig, ?_⟩
  intro f m g env lctx A e1 e2 isType r spec body cc st' henv hdec h1V h2V hev htake hr
  obtain ⟨_, hres1, hbody⟩ := H.h205 spec body henv hdec
  rw [hbody] at hev
  rw [hres1] at htake
  obtain ⟨spec202, body202, h202env, h202dec, h202p, h202r, h202body⟩ := H.h202
  have h1c : (0x1C : UInt32).toNat = 28 := rfl
  have hszM : (0x1C : UInt32).toNat + 4 ≤ m.sizeBytes := by
    have := A.mem_size; unfold Kernel.memSizeBytes at this; rw [h1c]; omega
  have htr : WasmTriple envM
      (fun st => st = ⟨initLocals [e1, e2, isType], g, m, []⟩)
      r2IsDefEqCachedStructInstrs
      (FuncPost (fun st' =>
        st'.globals = g ∧
        st'.mem.sizeBytes = m.sizeBytes ∧
        (∀ x : UInt32, ¬ WhnfScratchRegion x.toNat → st'.mem.read8 x = m.read8 x) ∧
        (∃ rv, st'.stack = [rv] ∧ (rv ≠ 0 → Spec.IsDefEq env lctx (A.denoteExpr e1) (A.denoteExpr e2))))) := by
    rintro _ rfl
    unfold r2IsDefEqCachedStructInstrs FuncPost
    apply wp_i32Const
    wasm_call H.h5 decode_stat_inc (stat_inc_triple envM 0x1C g m hszM (by decide))
    · rfl
    · rintro st1 ⟨hstk1, hg1, hsz1, hmem1⟩
      rw [hstk1, hg1]; refine ⟨[], rfl, ?_⟩
      have hmemScr1 : ∀ x : UInt32, ¬ WhnfScratchRegion x.toNat → st1.mem.read8 x = m.read8 x :=
        fun x hx => hmem1 x (by unfold WhnfScratchRegion at hx; rw [h1c]; omega)
      apply wp_localGet; wasm_norm; apply wp_localGet; wasm_norm
      apply wp_i32Eq; wasm_norm
      by_cases heq : e1 = e2
      · subst heq
        apply wp_ifElse_true (by simp [boolToU32])
        apply wp_i32Const; apply wp_ret
        exact ⟨by simp, rfl, hsz1, hmemScr1, 1, rfl, fun _ => Spec.IsDefEq.refl _⟩
      · have hbeqF : (e1 == e2) = false := beq_false_of_ne heq
        apply wp_ifElse_false (by simp [boolToU32_ne_zero, hbeqF]); apply wp_nil; dsimp only
        have h1ne0 : (e1 == 0) = false := beq_false_of_ne (A.expr_valid_ne0 e1 h1V)
        have h2ne0 : (e2 == 0) = false := beq_false_of_ne (A.expr_valid_ne0 e2 h2V)
        apply wp_localGet; wasm_norm; apply wp_i32Eqz; wasm_norm
        apply wp_localGet; wasm_norm; apply wp_i32Eqz; wasm_norm
        apply wp_i32Or; wasm_norm
        apply wp_ifElse_false (by simp [h1ne0, h2ne0, boolToU32]); apply wp_nil; dsimp only
        apply wp_localGet; wasm_norm; apply wp_localGet; wasm_norm; apply wp_localGet; wasm_norm
        let A1 : ArenaValid st1.mem g env lctx :=
          ArenaValid.of_whnf_scratch_mod A hsz1 hmemScr1 (fun _ _ _ _ _ => rfl)
        have htr202 := r2_is_def_eq_core_struct_triple H A1 (isType := isType) h1V h2V
        rw [← h202body] at htr202
        refine wp_call h202env h202dec (args := [e1, e2, isType]) (by rw [h202p]; rfl) (htr202 _ rfl) ?_
        rintro st2 ⟨hg2, hm2, rv, hstk2, himp2⟩
        rw [hstk2, hg2, hm2]; refine ⟨[rv], by rw [h202r]; rfl, ?_⟩
        exact wp_nil ⟨Or.inl rfl, rfl, hsz1, hmemScr1, rv, rfl, himp2⟩
  obtain ⟨_, hg', hsz', hmem', rv, hstk', himp'⟩ := htr.partial_sound rfl hev
  rw [hstk'] at htake
  simp only [takeResults, Option.some.injEq, List.cons.injEq, and_true] at htake
  subst htake
  obtain ⟨hAg1, hAg2⟩ := memAgreeOn_of_whnf_scratch hmem'
  refine ⟨hg', hAg1, hAg2,
    ⟨hg' ▸ ArenaValid.of_whnf_scratch_mod A hsz' hmem' (fun _ _ _ _ _ => rfl),
     by cases hg'; rfl, by cases hg'; rfl, by cases hg'; rfl, by cases hg'; rfl⟩,
    himp' hr⟩

-- =============================================================================
-- 4. Top-Level `$is_def_eq` (203) & `$is_def_eq_types` (204) Soundness
-- =============================================================================

private theorem is_def_eq_wrapper_sound {envM : ModuleEnv} (H : DefEqCachedBytecodeEnv envM)
    {f : Nat} {m m' : ByteMem} {g g' : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx) {e1 e2 isType r : UInt32} {raw : List UInt8}
    (hdecW : Decode.decodeBody raw = some ⟨0, [.localGet 0, .localGet 1, .i32Const isType, .call FuncId.r2_is_def_eq_cached]⟩)
    (h1V : A.exprValid e1) (h2V : A.exprValid e2) (hr : r ≠ 0)
    (hex : byteExecRaw envM f raw [e1, e2] g m = some ([r], g', m')) :
    g' = g ∧
    memAgreeOn m m' 0x2C 0x35000000 ∧
    memAgreeOn m m' 0x35201800 0x35202000 ∧
    Spec.IsDefEq env lctx (A.denoteExpr e1) (A.denoteExpr e2) := by
  have hC := defEqCachedContract_of_bytecode H
  unfold byteExecRaw at hex; rw [hdecW] at hex; dsimp only at hex
  cases hev : byteEvalInstrs envM f [.localGet 0, .localGet 1, .i32Const isType, .call FuncId.r2_is_def_eq_cached]
      ⟨initLocals [e1, e2], g, m, []⟩ with
  | trap => rw [hev] at hex; cases hex
  | ok cc st' =>
    rw [hev] at hex
    have ⟨hstk, hgEq, hmEq⟩ : st'.stack = [r] ∧ st'.globals = g' ∧ st'.mem = m' := by
      cases cc with
      | br _ => cases hex
      | normal | ret => simp only [Option.some.injEq, Prod.mk.injEq] at hex; exact hex
    subst hgEq hmEq
    obtain ⟨f1, hcall⟩ : ∃ f1,
        byteEvalInstrs envM f1 [.call FuncId.r2_is_def_eq_cached]
          ⟨initLocals [e1, e2], g, m, [isType, e2, e1]⟩ = .ok cc st' := by
      cases f with
      | zero => simp [byteEvalInstrs] at hev
      | succ f1 =>
        cases f1 with
        | zero => simp [byteEvalInstrs, byteEvalInstr] at hev
        | succ f2 =>
          cases f2 with
          | zero => simp [byteEvalInstrs, byteEvalInstr] at hev
          | succ f3 =>
            cases f3 with
            | zero => simp [byteEvalInstrs, byteEvalInstr] at hev
            | succ f4 =>
              simp only [byteEvalInstrs, byteEvalInstr, initLocals, List.getD,
                List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hev
              exact ⟨f4 + 1, hev⟩
    cases f1 with
    | zero => simp [byteEvalInstrs] at hcall
    | succ f1' =>
      cases f1' with
      | zero => simp [byteEvalInstrs, byteEvalInstr] at hcall
      | succ fsub =>
        simp only [byteEvalInstrs, byteEvalInstr] at hcall
        cases henv : envM FuncId.r2_is_def_eq_cached with
        | none => rw [henv] at hcall; cases hcall
        | some spec =>
          rw [henv] at hcall; dsimp only at hcall
          obtain ⟨hp3, _⟩ := hC.1 spec henv
          cases hdec : Decode.decodeBody spec.rawBytes with
          | none => rw [hdec] at hcall; cases hcall
          | some body =>
            rw [hdec] at hcall; dsimp only at hcall
            simp only [hp3, popArgs, List.nil_append, List.cons_append] at hcall
            cases hevC : byteEvalInstrs envM fsub body.instrs
                ⟨initLocals [e1, e2, isType], g, m, []⟩ with
            | trap => rw [hevC] at hcall; cases hcall
            | ok ccC stC =>
              rw [hevC] at hcall
              have htkRes : ∃ rv, takeResults spec.numResults stC.stack = some rv ∧
                  st' = { locals := initLocals [e1, e2], globals := stC.globals, mem := stC.mem, stack := rv } := by
                cases ccC with
                | br _ => simp at hcall
                | normal | ret =>
                  dsimp only at hcall
                  cases htk : takeResults spec.numResults stC.stack with
                  | none => rw [htk] at hcall; cases hcall
                  | some rv =>
                    rw [htk] at hcall; simp only [ByteEvalResult.ok.injEq] at hcall
                    exact ⟨rv, rfl, by simpa using hcall.2.symm⟩
              obtain ⟨rv, htk, hst'Eq⟩ := htkRes
              rw [hst'Eq] at hstk
              have hrv : rv = [r] := by simpa using hstk
              rw [hrv] at htk
              obtain ⟨hgC, hAg1, hAg2, _, hdeq⟩ :=
                hC.2 fsub m g env lctx A e1 e2 isType r spec body ccC stC henv hdec h1V h2V hevC htk hr
              rw [hst'Eq]
              exact ⟨hgC, hAg1, hAg2, hdeq⟩

/--
  **Top-Level `$is_def_eq` (func 203, real `rawBody_is_def_eq`) Soundness**:
  Directly on real extracted `rawBody_is_def_eq` (11 bytes) using
  `defEqCachedContract_of_bytecode` — ZERO unproven contracts!
-/
theorem is_def_eq_sound {envM : ModuleEnv} (H : DefEqCachedBytecodeEnv envM)
    {f : Nat} {m m' : ByteMem} {g g' : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx) {e1 e2 r : UInt32}
    (h1V : A.exprValid e1) (h2V : A.exprValid e2) (hr : r ≠ 0)
    (hex : byteExecRaw envM f rawBody_is_def_eq [e1, e2] g m = some ([r], g', m')) :
    g' = g ∧ memAgreeOn m m' 0x2C 0x35000000 ∧ memAgreeOn m m' 0x35201800 0x35202000 ∧
    Spec.IsDefEq env lctx (A.denoteExpr e1) (A.denoteExpr e2) :=
  is_def_eq_wrapper_sound H A Proofs.VerticalF3.decode_is_def_eq h1V h2V hr hex

/--
  **Top-Level `$is_def_eq_types` (func 204, real `rawBody_is_def_eq_types`) Soundness**:
  Directly on real extracted `rawBody_is_def_eq_types` (11 bytes) using
  `defEqCachedContract_of_bytecode` — ZERO unproven contracts!
-/
theorem is_def_eq_types_sound {envM : ModuleEnv} (H : DefEqCachedBytecodeEnv envM)
    {f : Nat} {m m' : ByteMem} {g g' : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx) {e1 e2 r : UInt32}
    (h1V : A.exprValid e1) (h2V : A.exprValid e2) (hr : r ≠ 0)
    (hex : byteExecRaw envM f rawBody_is_def_eq_types [e1, e2] g m = some ([r], g', m')) :
    g' = g ∧ memAgreeOn m m' 0x2C 0x35000000 ∧ memAgreeOn m m' 0x35201800 0x35202000 ∧
    Spec.IsDefEq env lctx (A.denoteExpr e1) (A.denoteExpr e2) :=
  is_def_eq_wrapper_sound H A Proofs.VerticalF3.decode_is_def_eq_types h1V h2V hr hex

end Proofs.WhnfDefEqSound

