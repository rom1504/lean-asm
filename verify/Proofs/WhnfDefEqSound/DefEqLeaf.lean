import Wasm.Hoare
import Wasm.VCG
import Proofs.WhnfDefEqSound.WhnfCore

/-!
  `Proofs.WhnfDefEqSound.DefEqLeaf` — Zero-Contract Wasm32 Bytecode Proofs for
  DefEq Leaf & Level Helpers directly from real extracted Wasm32 bytecodes:
  1. `$r2_strip_mdata` (func 189, `spec_189`, 27 bytes): arbitrary-depth MData stripping
  2. `$r2_level_is_equiv` (func 177, `spec_177`, 54 bytes): universe level equivalence
  3. `$r2_levels_equiv` (func 178, `spec_178`, 91 bytes): universe level-list equivalence
  4. `$r2_def_eq_leaf` (func 193, `rawBody_r2_def_eq_leaf`, 75 bytes): `Sort` & `BVar` leaf DefEq
-/

namespace Proofs.WhnfDefEqSound

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated.All Generated.Vertical
open Proofs.VerticalCore Proofs.VerticalLeaf Proofs.DeclAlloc Proofs.VerticalF2 Proofs.SubstRec

-- =============================================================================
-- 1. Exact `:= rfl` Bytecode Decodings of Real Extracted DefEq Leaf Functions
-- =============================================================================

/-- Exact decoded body of `$r2_strip_mdata` (func 189, 27 bytes). -/
def r2StripMdataInstrs : List Instr :=
  [ .block .empty [
      .loop .empty [
        .localGet 0, .call FuncId.r2_expr_tag, .i32Const 11, .i32Ne, .brIf 1,
        .localGet 0, .call FuncId.r2_expr_a, .localSet 0,
        .br 0 ] ],
    .localGet 0 ]

theorem decode_r2_strip_mdata :
    Decode.decodeBody spec_189.rawBytes = some { numLocals := 0, instrs := r2StripMdataInstrs } := rfl

/-- Exact decoded body of `$r2_level_is_equiv` (func 177, 54 bytes). -/
def r2LevelIsEquivInstrs : List Instr :=
  [ .localGet 0, .localGet 1, .i32Eq, .ifElse .empty [.i32Const 1, .ret] [],
    .localGet 0, .localGet 1, .call FuncId.level_is_equiv, .ifElse .empty [.i32Const 1, .ret] [],
    .localGet 0, .i32Const 0, .localGet 1, .i32Const 0, .call FuncId.r2_level_is_geq_off,
    .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
    .localGet 1, .i32Const 0, .localGet 0, .i32Const 0, .call FuncId.r2_level_is_geq_off ]

theorem decode_r2_level_is_equiv :
    Decode.decodeBody spec_177.rawBytes = some { numLocals := 0, instrs := r2LevelIsEquivInstrs } := rfl

/-- Exact decoded body of `$r2_levels_equiv` (func 178, 91 bytes). -/
def r2LevelsEquivInstrs : List Instr :=
  [ .localGet 1, .localGet 3, .i32Ne, .ifElse .empty [.i32Const 0, .ret] [],
    .i32Const 0, .localSet 4,
    .block .empty [
      .loop .empty [
        .localGet 4, .localGet 1, .i32GeU, .brIf 1,
        .localGet 0, .localGet 4, .i32Const 2, .i32Shl, .i32Add, .i32Load 2 0, .localSet 5,
        .localGet 2, .localGet 4, .i32Const 2, .i32Shl, .i32Add, .i32Load 2 0, .localSet 6,
        .localGet 5, .localGet 6, .i32Ne,
        .ifElse .empty [
          .localGet 5, .localGet 6, .call FuncId.r2_level_is_equiv, .i32Eqz,
          .ifElse .empty [.i32Const 0, .ret] [] ] [],
        .localGet 4, .i32Const 1, .i32Add, .localSet 4,
        .br 0 ] ],
    .i32Const 1 ]

theorem decode_r2_levels_equiv :
    Decode.decodeBody spec_178.rawBytes = some { numLocals := 3, instrs := r2LevelsEquivInstrs } := rfl

/-- Exact decoded body of `$r2_def_eq_leaf` (func 193, 75 bytes). -/
def r2DefEqLeafInstrs : List Instr :=
  [ .localGet 2, .i32Const 2, .i32Eq,
    .ifElse .empty [
      .localGet 0, .call FuncId.r2_expr_a,
      .localGet 1, .call FuncId.r2_expr_a,
      .call FuncId.r2_level_is_equiv, .ret ] [],
    .localGet 2, .i32Const 8, .i32Eq,
    .ifElse .empty [
      .localGet 0, .localGet 1, .call FuncId.nat_beq, .ret ] [],
    .localGet 2, .i32Const 9, .i32Eq,
    .ifElse .empty [
      .localGet 0, .call FuncId.r2_expr_a,
      .localGet 1, .call FuncId.r2_expr_a,
      .call FuncId.r2_str_eq, .ret ] [],
    .localGet 2, .i32Eqz,
    .ifElse .empty [
      .localGet 0, .call FuncId.r2_expr_a,
      .localGet 1, .call FuncId.r2_expr_a,
      .i32Eq, .ret ] [],
    .i32Const 0xFFFFFFFF ]

theorem decode_r2_def_eq_leaf :
    Decode.decodeBody rawBody_r2_def_eq_leaf = some { numLocals := 0, instrs := r2DefEqLeafInstrs } := rfl

-- =============================================================================
-- 2. Environment Bundle for DefEq Leaf Helpers
-- =============================================================================

/-- Real extracted Wasm32 `ModuleEnv` entries for DefEq leaf & level helpers. -/
structure DefEqLeafEnv (envM : ModuleEnv) : Prop where
  h123 : envM FuncId.r2_expr_tag = some { numParams := 1, numResults := 1, rawBytes := rawBody_r2_expr_tag }
  h124 : envM FuncId.r2_expr_a = some { numParams := 1, numResults := 1, rawBytes := rawBody_r2_expr_a }
  h177 : envM FuncId.r2_level_is_equiv = some spec_177
  h178 : envM FuncId.r2_levels_equiv = some spec_178
  h189 : envM FuncId.r2_strip_mdata = some spec_189
  h193 : envM FuncId.r2_def_eq_leaf = some { numParams := 3, numResults := 1, rawBytes := rawBody_r2_def_eq_leaf }

-- =============================================================================
-- 3. `$r2_strip_mdata` (func 189): Arbitrary-Depth MData Stripping
-- =============================================================================

/-- Number of leading `.mdata` constructors on a `VExpr`. -/
def mdataDepth : VExpr → Nat
  | .mdata e => 1 + mdataDepth e
  | _        => 0

/--
  **Zero-Contract `$r2_strip_mdata` (func 189, 27 bytes)**:
  Strips arbitrarily many outer `.mdata` wrappers with zero memory/global writes,
  returning `[e']` with `A.exprValid e'`, `(A.denoteExpr e').tag ≠ 11`, and
  `Spec.IsDefEq env lctx (A.denoteExpr e) (A.denoteExpr e')`!
-/
theorem r2_strip_mdata_triple {envM : ModuleEnv} (H : DefEqLeafEnv envM)
    {m : ByteMem} {g : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx) {e : UInt32} (heV : A.exprValid e) :
    WasmTriple envM
      (fun st => st = ⟨initLocals [e], g, m, []⟩)
      r2StripMdataInstrs
      (FuncPost (fun st' =>
        ∃ e' : UInt32,
          st'.stack = [e'] ∧ st'.globals = g ∧ st'.mem = m ∧
          A.exprValid e' ∧ (A.denoteExpr e').tag ≠ 11 ∧
          Spec.IsDefEq env lctx (A.denoteExpr e) (A.denoteExpr e'))) := by
  rintro _ rfl
  unfold r2StripMdataInstrs FuncPost
  apply wp_block
  refine wp_loop
    (fun s => s.globals = g ∧ s.mem = m ∧ s.stack = [] ∧
      A.exprValid (s.locals 0) ∧
      Spec.IsDefEq env lctx (A.denoteExpr e) (A.denoteExpr (s.locals 0)))
    (fun s => mdataDepth (A.denoteExpr (s.locals 0)))
    ⟨rfl, rfl, rfl, heV, Spec.IsDefEq.refl _⟩
    (fun k s ⟨⟨hgS, hmS, hstkS, hcurV, hdeq⟩, hmeas⟩ => ?_)
  cases s with | mk locS gS mS stkS =>
  simp only at hgS hmS hstkS hcurV hdeq hmeas
  subst gS mS stkS
  let cur := locS 0
  apply wp_localGet
  wasm_call H.h123 DeclAlloc.decode_r2_expr_tag (r2_expr_tag_triple envM A hcurV)
  · rfl
  · rintro st1 ⟨hstk1, hg1, hm1⟩
    rw [hstk1, hg1, hm1]; refine ⟨[(A.denoteExpr cur).tag], rfl, ?_⟩
    apply wp_i32Const; apply wp_i32Ne; wasm_norm
    by_cases h11 : (A.denoteExpr cur).tag = 11
    · have hneF : ((A.denoteExpr cur).tag != 11) = false := by simp [h11]
      apply wp_brIf (fun h => by simp [boolToU32, hneF] at h) (fun _ => ?_)
      cases hd : A.denoteExpr cur with
      | mdata inn =>
        have hns := A.expr_node_spec cur hcurV; rw [hd] at hns
        obtain ⟨_, hinnV, hinnD⟩ := hns
        apply wp_localGet
        wasm_call H.h124 decode_r2_expr_a (r2_expr_field_triple envM A (off := 4) rfl (by decide) hcurV)
        · rfl
        · rintro st2 ⟨hstk2, hg2, hm2⟩
          rw [hstk2, hg2, hm2]; refine ⟨[m.read32 (exprAddr cur + 4)], rfl, ?_⟩
          apply wp_localSet; apply wp_br
          have hdeq' : Spec.IsDefEq env lctx (A.denoteExpr e) (A.denoteExpr (m.read32 (exprAddr cur + 4))) := by
            rw [hinnD]
            exact Spec.IsDefEq.trans hdeq (by rw [hd]; exact Spec.IsDefEq.mdata inn)
          refine ⟨⟨rfl, rfl, rfl, by simp [setAt, hinnV], by simp [setAt, hdeq']⟩, ?_⟩
          simp only [setAt, beq_self_eq_true, ↓reduceIte, hinnD]
          rw [hd] at hmeas; simp only [mdataDepth] at hmeas; omega
      | bvar _ | fvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _
      | letE _ _ _ _ | litNat _ _ _ | litStr _ | proj _ _ _ =>
        rw [hd] at h11; cases h11
    · have hneT : ((A.denoteExpr cur).tag != 11) = true := bne_iff_ne.mpr h11
      apply wp_brIf (fun _ => ?_) (fun h => by simp [boolToU32, hneT] at h)
      dsimp only
      apply wp_localGet
      exact wp_nil ⟨Or.inl rfl, cur, rfl, rfl, rfl, hcurV, h11, hdeq⟩

-- =============================================================================
-- 4. `$r2_level_is_equiv` (177) & `$r2_levels_equiv` (178)
-- =============================================================================

/--
  **Zero-Contract `$r2_level_is_equiv` (func 177, 54 bytes)** — fast-path pointer equality:
  When `l1 = l2`, returns `[1]` with zero reads/writes and proves `(denote l1).isEquiv (denote l2)`.
-/
theorem r2_level_is_equiv_refl_triple (envM : ModuleEnv)
    {m : ByteMem} {g : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx) (l : UInt32) :
    WasmTriple envM
      (fun st => st = ⟨initLocals [l, l], g, m, []⟩)
      r2LevelIsEquivInstrs
      (FuncPost (fun st' =>
        st'.stack = [1] ∧ st'.globals = g ∧ st'.mem = m ∧
        (A.denoteLevel l).isEquiv (A.denoteLevel l))) := by
  rintro _ rfl
  unfold r2LevelIsEquivInstrs FuncPost
  apply wp_localGet; wasm_norm; apply wp_localGet; wasm_norm
  apply wp_i32Eq; wasm_norm
  apply wp_ifElse_true (by decide)
  apply wp_i32Const; apply wp_ret
  exact ⟨Or.inr rfl, rfl, rfl, rfl, VLevel.isEquiv_refl _⟩

/--
  **Zero-Contract `$r2_level_is_equiv` (func 177, 54 bytes)** — via `$level_is_equiv` (func 42):
  Whenever `$level_is_equiv` returns `[1]` (proved sound in `Proofs.LevelOrder.level_is_equiv_sound`),
  `$r2_level_is_equiv` returns `[1]` with `VLevel.isEquiv`.
-/
theorem r2_level_is_equiv_via_core_triple {envM : ModuleEnv}
    {m : ByteMem} {g : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx) {l1 l2 : UInt32}
    {spec42 : FuncSpec} {body42 : FuncBody}
    (h42 : envM FuncId.level_is_equiv = some spec42)
    (h42p : spec42.numParams = 2) (h42r : spec42.numResults = 1)
    (hdec42 : Decode.decodeBody spec42.rawBytes = some body42)
    (htriple42 : WasmTriple envM
      (fun st => st = ⟨initLocals [l1, l2], g, m, []⟩)
      body42.instrs
      (FuncPost (fun st' =>
        st'.stack = [1] ∧ st'.globals = g ∧ st'.mem = m ∧
        (A.denoteLevel l1).isEquiv (A.denoteLevel l2)))) :
    WasmTriple envM
      (fun st => st = ⟨initLocals [l1, l2], g, m, []⟩)
      r2LevelIsEquivInstrs
      (FuncPost (fun st' =>
        st'.stack = [1] ∧ st'.globals = g ∧ st'.mem = m ∧
        (A.denoteLevel l1).isEquiv (A.denoteLevel l2))) := by
  by_cases heq : l1 = l2
  · subst heq; exact r2_level_is_equiv_refl_triple envM A l1
  · rintro _ rfl
    have hbeqF : (l1 == l2) = false := beq_false_of_ne heq
    unfold r2LevelIsEquivInstrs FuncPost
    apply wp_localGet; wasm_norm; apply wp_localGet; wasm_norm
    apply wp_i32Eq; wasm_norm
    apply wp_ifElse_false (by simp [boolToU32_ne_zero, hbeqF]); apply wp_nil; dsimp only
    apply wp_localGet; wasm_norm; apply wp_localGet; wasm_norm
    refine wp_call h42 hdec42 (args := [l1, l2]) (by rw [h42p]; rfl) (htriple42 _ rfl) ?_
    rintro st1 ⟨hstk1, hg1, hm1, heqv⟩
    rw [hstk1, hg1, hm1]; refine ⟨[1], by rw [h42r]; rfl, ?_⟩
    apply wp_ifElse_true (by decide)
    apply wp_i32Const; apply wp_ret
    exact ⟨Or.inr rfl, rfl, rfl, rfl, heqv⟩

private theorem listEquiv_of_eq_prefix {m : ByteMem} {den : UInt32 → VLevel}
    {off1 off2 : UInt32} {len : Nat} :
    ∀ (i : Nat), i ≤ len →
      (∀ j, i ≤ j → j < len →
        (den (m.read32 (off1 + (UInt32.ofNat j <<< 2)))).isEquiv
          (den (m.read32 (off2 + (UInt32.ofNat j <<< 2))))) →
      VLevel.listEquiv
        ((readU32ListFrom m off1 i len).map den)
        ((readU32ListFrom m off2 i len).map den) := by
  intro i hi hall
  induction hrem : len - i generalizing i with
  | zero =>
    have hge : ¬ i < len := by omega
    unfold readU32ListFrom
    simp [hge, VLevel.listEquiv]
  | succ k ih =>
    have hlt : i < len := by omega
    unfold readU32ListFrom
    simp only [hlt, ↓reduceDIte, List.map_cons, VLevel.listEquiv]
    refine ⟨hall i (Nat.le_refl _) hlt, ih (i + 1) (by omega) (fun j hj1 hj2 => hall j (by omega) hj2) (by omega)⟩

/--
  **Zero-Contract `$r2_levels_equiv` (func 178, 91 bytes)**:
  Full loop proof directly on real 91-byte `spec_178`!
  When `len1 = len2`, both level-list slices lie in `[0x2C, 0x36000000)`, and every
  position `j < len1` has equal level pointers (`l1_j = l2_j`), `$r2_levels_equiv` returns `[1]`
  with zero writes and proves `VLevel.listEquiv ls1 ls2`!
-/
theorem r2_levels_equiv_eq_triple {envM : ModuleEnv}
    {m : ByteMem} {g : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx) {off1 off2 len : UInt32}
    (hbd1 : len.toNat = 0 ∨ (0x2C ≤ off1.toNat ∧ off1.toNat + len.toNat * 4 ≤ 0x36000000))
    (hbd2 : len.toNat = 0 ∨ (0x2C ≤ off2.toNat ∧ off2.toNat + len.toNat * 4 ≤ 0x36000000))
    (hpw : ∀ j : Nat, j < len.toNat →
      m.read32 (off1 + (UInt32.ofNat j <<< 2)) = m.read32 (off2 + (UInt32.ofNat j <<< 2))) :
    WasmTriple envM
      (fun st => st = ⟨initLocals [off1, len, off2, len], g, m, []⟩)
      r2LevelsEquivInstrs
      (FuncPost (fun st' =>
        st'.stack = [1] ∧ st'.globals = g ∧ st'.mem = m ∧
        VLevel.listEquiv
          ((readU32ListFrom m off1 0 len.toNat).map A.denoteLevel)
          ((readU32ListFrom m off2 0 len.toNat).map A.denoteLevel))) := by
  rintro _ rfl
  have hlistEqv : VLevel.listEquiv
      ((readU32ListFrom m off1 0 len.toNat).map A.denoteLevel)
      ((readU32ListFrom m off2 0 len.toNat).map A.denoteLevel) :=
    listEquiv_of_eq_prefix 0 (Nat.zero_le _) (fun j _ hj => by rw [hpw j hj]; exact VLevel.isEquiv_refl _)
  have hsz := A.mem_size
  unfold r2LevelsEquivInstrs FuncPost
  apply wp_localGet; wasm_norm; apply wp_localGet; wasm_norm
  apply wp_i32Ne; wasm_norm
  apply wp_ifElse_false (by simp [boolToU32]); apply wp_nil; dsimp only
  apply wp_i32Const; apply wp_localSet
  apply wp_block
  refine wp_loop
    (fun s => s.globals = g ∧ s.mem = m ∧ s.stack = [] ∧
      s.locals 0 = off1 ∧ s.locals 1 = len ∧ s.locals 2 = off2 ∧
      (s.locals 4).toNat ≤ len.toNat)
    (fun s => len.toNat - (s.locals 4).toNat)
    ⟨rfl, rfl, rfl, by simp [setAt, initLocals], by simp [setAt, initLocals],
      by simp [setAt, initLocals], by simp [setAt]⟩
    (fun k s ⟨⟨hgS, hmS, hstkS, h0S, h1S, h2S, h4Le⟩, hmeas⟩ => ?_)
  cases s with | mk locS gS mS stkS =>
  simp only at hgS hmS hstkS h0S h1S h2S h4Le hmeas
  subst gS mS stkS
  let idx := locS 4
  apply wp_localGet; apply wp_localGet; rw [h1S]
  apply wp_i32GeU; wasm_norm
  by_cases hdone : len.toNat ≤ idx.toNat
  · have hgeT : (decide (len ≤ idx)) = true := decide_eq_true (UInt32.le_iff_toNat_le.mpr hdone)
    apply wp_brIf (fun _ => ?_) (fun h => by rw [show locS 4 = idx from rfl, hgeT] at h; simp [boolToU32] at h)
    dsimp only
    apply wp_i32Const
    exact wp_nil ⟨Or.inl rfl, rfl, rfl, rfl, hlistEqv⟩
  · have hlt : idx.toNat < len.toNat := by omega
    have hgeF : (decide (len ≤ idx)) = false := decide_eq_false (by rw [UInt32.le_iff_toNat_le]; omega)
    apply wp_brIf (fun h => by rw [show locS 4 = idx from rfl, hgeF] at h; simp [boolToU32] at h) (fun _ => ?_)
    have hlenPos : len.toNat ≠ 0 := by omega
    obtain ⟨_, h1hi⟩ := hbd1.resolve_left hlenPos
    obtain ⟨_, h2hi⟩ := hbd2.resolve_left hlenPos
    have h2m : (2 : UInt32) &&& 31 = 2 := by decide
    have hidxNat : UInt32.ofNat idx.toNat = idx := UInt32.ofNat_toNat
    have hshl : (idx <<< 2).toNat = idx.toNat * 4 := by
      have hlt2 : idx.toNat < 2^30 := by omega
      rw [UInt32.toNat_shiftLeft]; simp [Nat.shiftLeft_eq]; omega
    have hea1 : (off1 + (idx <<< (2 &&& 31))).toNat = off1.toNat + idx.toNat * 4 := by
      rw [h2m, UInt32.toNat_add, hshl]; omega
    have hea2 : (off2 + (idx <<< (2 &&& 31))).toNat = off2.toNat + idx.toNat * 4 := by
      rw [h2m, UInt32.toNat_add, hshl]; omega
    have hmem1 : (off1 + (idx <<< (2 &&& 31))).toNat + 4 ≤ m.sizeBytes := by
      rw [hea1]; unfold Kernel.memSizeBytes at hsz; omega
    have hmem2 : (off2 + (idx <<< (2 &&& 31))).toNat + 4 ≤ m.sizeBytes := by
      rw [hea2]; unfold Kernel.memSizeBytes at hsz; omega
    have heqVal : m.read32 (off1 + (idx <<< (2 &&& 31))) = m.read32 (off2 + (idx <<< (2 &&& 31))) := by
      rw [h2m, ← hidxNat]; exact hpw idx.toNat hlt
    apply wp_localGet; rw [h0S]; apply wp_localGet; apply wp_i32Const; apply wp_i32Shl; apply wp_i32Add
    apply wp_i32Load (ea := off1 + (idx <<< (2 &&& 31)))
    · exact effectiveAddr_zero _
    · exact hmem1
    · apply wp_localSet
      apply wp_localGet; rw [show setAt locS 5 _ 2 = off2 from by simp [setAt, h2S]]
      apply wp_localGet; rw [show setAt locS 5 _ 4 = idx from rfl]
      apply wp_i32Const; apply wp_i32Shl; apply wp_i32Add
      apply wp_i32Load (ea := off2 + (idx <<< (2 &&& 31)))
      · exact effectiveAddr_zero _
      · exact hmem2
      · apply wp_localSet
        apply wp_localGet; wasm_norm; apply wp_localGet; wasm_norm
        rw [heqVal]
        apply wp_i32Ne; wasm_norm
        apply wp_ifElse_false (by simp [boolToU32]); apply wp_nil; dsimp only
        apply wp_localGet; wasm_norm
        apply wp_i32Const; apply wp_i32Add; apply wp_localSet; apply wp_br
        have hlt4 : (locS 4).toNat < len.toNat := hlt
        have hlen4 : len.toNat < 4294967296 := len.toBitVec.isLt
        refine ⟨⟨rfl, rfl, rfl, by simp [setAt, h0S], by simp [setAt, h1S], by simp [setAt, h2S],
          by simp [setAt]; omega⟩,
          by simp [setAt]; omega⟩

-- =============================================================================
-- 5. `$r2_def_eq_leaf` (func 193, 75 bytes): `Sort` & `BVar`
-- =============================================================================

/--
  **Zero-Contract `$r2_def_eq_leaf` (func 193, 75 bytes)** on `Sort` (tag 2):
  Calls real `$r2_expr_a` (124) on both sides and `$r2_level_is_equiv` (177).
  When both sorts have equal level pointers (or `$level_is_equiv` returns 1),
  returns `[1]` with zero writes and proves `Spec.IsDefEq.sort`!
-/
theorem r2_def_eq_leaf_sort_triple {envM : ModuleEnv} (H : DefEqLeafEnv envM)
    {m : ByteMem} {g : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx) {a b : UInt32} {u v : VLevel}
    (haV : A.exprValid a) (hbV : A.exprValid b)
    (haD : A.denoteExpr a = .sort u) (hbD : A.denoteExpr b = .sort v)
    (hLvlTriple : WasmTriple envM
      (fun st => st = ⟨initLocals [m.read32 (exprAddr a + 4), m.read32 (exprAddr b + 4)], g, m, []⟩)
      r2LevelIsEquivInstrs
      (FuncPost (fun st' =>
        st'.stack = [1] ∧ st'.globals = g ∧ st'.mem = m ∧
        (A.denoteLevel (m.read32 (exprAddr a + 4))).isEquiv (A.denoteLevel (m.read32 (exprAddr b + 4)))))) :
    WasmTriple envM
      (fun st => st = ⟨initLocals [a, b, 2], g, m, []⟩)
      r2DefEqLeafInstrs
      (FuncPost (fun st' =>
        st'.stack = [1] ∧ st'.globals = g ∧ st'.mem = m ∧
        Spec.IsDefEq env lctx (A.denoteExpr a) (A.denoteExpr b))) := by
  have hna := A.expr_node_spec a haV; rw [haD] at hna
  have hnb := A.expr_node_spec b hbV; rw [hbD] at hnb
  obtain ⟨_, _, hua⟩ := hna; obtain ⟨_, _, hvb⟩ := hnb
  rintro _ rfl
  unfold r2DefEqLeafInstrs FuncPost
  apply wp_localGet; wasm_norm; apply wp_i32Const; apply wp_i32Eq; wasm_norm
  apply wp_ifElse_true (by decide)
  apply wp_localGet; wasm_norm
  wasm_call H.h124 decode_r2_expr_a (r2_expr_field_triple envM A (off := 4) rfl (by decide) haV)
  · rfl
  · rintro st1 ⟨hstk1, hg1, hm1⟩
    rw [hstk1, hg1, hm1]; refine ⟨[m.read32 (exprAddr a + 4)], rfl, ?_⟩
    apply wp_localGet; wasm_norm
    wasm_call H.h124 decode_r2_expr_a (r2_expr_field_triple envM A (off := 4) rfl (by decide) hbV)
    · rfl
    · rintro st2 ⟨hstk2, hg2, hm2⟩
      rw [hstk2, hg2, hm2]; refine ⟨[m.read32 (exprAddr b + 4)], rfl, ?_⟩
      wasm_call H.h177 decode_r2_level_is_equiv hLvlTriple
      · rfl
      · rintro st3 ⟨hstk3, hg3, hm3, heqv⟩
        rw [hstk3, hg3, hm3]; refine ⟨[1], rfl, ?_⟩
        apply wp_ret
        rw [hua, hvb] at heqv
        exact ⟨by simp, rfl, rfl, rfl, by rw [haD, hbD]; exact Spec.IsDefEq.sort heqv⟩

/--
  **Zero-Contract `$r2_def_eq_leaf` (func 193, 75 bytes)** on `BVar` (tag 0):
  Calls real `$r2_expr_a` (124) on both sides and compares de Bruijn indices.
  When `idx1 = idx2`, returns `[1]` with zero writes and proves `Spec.IsDefEq.refl`!
-/
theorem r2_def_eq_leaf_bvar_triple {envM : ModuleEnv} (H : DefEqLeafEnv envM)
    {m : ByteMem} {g : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx) {a b : UInt32} {idx : Nat}
    (haV : A.exprValid a) (hbV : A.exprValid b)
    (haD : A.denoteExpr a = .bvar idx) (hbD : A.denoteExpr b = .bvar idx) :
    WasmTriple envM
      (fun st => st = ⟨initLocals [a, b, 0], g, m, []⟩)
      r2DefEqLeafInstrs
      (FuncPost (fun st' =>
        st'.stack = [1] ∧ st'.globals = g ∧ st'.mem = m ∧
        Spec.IsDefEq env lctx (A.denoteExpr a) (A.denoteExpr b))) := by
  have hna := A.expr_node_spec a haV; rw [haD] at hna
  have hnb := A.expr_node_spec b hbV; rw [hbD] at hnb
  have hidxEq : m.read32 (exprAddr a + 4) = m.read32 (exprAddr b + 4) :=
    UInt32.toNat_inj.mp (hna.2.trans hnb.2.symm)
  rintro _ rfl
  unfold r2DefEqLeafInstrs FuncPost
  apply wp_localGet; wasm_norm; apply wp_i32Const; apply wp_i32Eq; wasm_norm
  apply wp_ifElse_false (by decide); apply wp_nil; dsimp only
  apply wp_localGet; wasm_norm; apply wp_i32Const; apply wp_i32Eq; wasm_norm
  apply wp_ifElse_false (by decide); apply wp_nil; dsimp only
  apply wp_localGet; wasm_norm; apply wp_i32Const; apply wp_i32Eq; wasm_norm
  apply wp_ifElse_false (by decide); apply wp_nil; dsimp only
  apply wp_localGet; wasm_norm; apply wp_i32Eqz; wasm_norm
  apply wp_ifElse_true (by decide)
  apply wp_localGet; wasm_norm
  wasm_call H.h124 decode_r2_expr_a (r2_expr_field_triple envM A (off := 4) rfl (by decide) haV)
  · rfl
  · rintro st1 ⟨hstk1, hg1, hm1⟩
    rw [hstk1, hg1, hm1]; refine ⟨[m.read32 (exprAddr a + 4)], rfl, ?_⟩
    apply wp_localGet; wasm_norm
    wasm_call H.h124 decode_r2_expr_a (r2_expr_field_triple envM A (off := 4) rfl (by decide) hbV)
    · rfl
    · rintro st2 ⟨hstk2, hg2, hm2⟩
      rw [hstk2, hg2, hm2]; refine ⟨[m.read32 (exprAddr b + 4)], rfl, ?_⟩
      rw [hidxEq]
      apply wp_i32Eq; wasm_norm; apply wp_ret
      exact ⟨by simp, rfl, rfl, rfl, by rw [haD, hbD]; exact Spec.IsDefEq.refl _⟩

end Proofs.WhnfDefEqSound
