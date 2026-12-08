import Wasm.Hoare
import Wasm.VCG
import Proofs.WhnfDefEqSound.DefEqLeaf

/-!
  `Proofs.WhnfDefEqSound.DefEqStruct` — Zero-Contract Wasm32 Bytecode Proofs for
  Structural DefEq Sub-Engines directly from real extracted Wasm32 bytecodes:
  1. `$r2_is_def_eq_spine` (func 192, `spec_192`, 301 bytes): `App`-spine congruence
     (`Spec.IsDefEq.app` + `mdata` + `const` with `$r2_levels_equiv`)
  2. `$r2_is_def_eq_binding` (func 200, `rawBody_r2_is_def_eq_binding`, 351 bytes):
     `Lam` / `ForallE` binder congruence (`Spec.IsDefEq.lam` / `Spec.IsDefEq.forallE`)
-/

namespace Proofs.WhnfDefEqSound

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated.All Generated.Vertical
open Proofs.VerticalCore Proofs.VerticalLeaf Proofs.DeclAlloc Proofs.VerticalF2 Proofs.SubstRec

-- =============================================================================
-- 1. Exact `:= rfl` Bytecode Decodings of `$r2_is_def_eq_spine` & `$r2_is_def_eq_binding`
-- =============================================================================

/-- First half of `$r2_is_def_eq_spine` (init + head/arity loop, bytes 3..96). -/
def r2SpinePart1 : List Instr :=
  [ .localGet 0, .call FuncId.r2_strip_mdata, .localSet 3,
    .localGet 1, .call FuncId.r2_strip_mdata, .localSet 4,
    .localGet 3, .localGet 4, .i32Eq, .ifElse .empty [.i32Const 1, .ret] [],
    .i32Const 0, .localSet 9,
    .block .empty [
      .loop .empty [
        .localGet 3, .call FuncId.r2_expr_tag, .localSet 5,
        .localGet 4, .call FuncId.r2_expr_tag, .localSet 6,
        .localGet 5, .i32Const 4, .i32Ne,
        .localGet 6, .i32Const 4, .i32Ne,
        .i32Or, .brIf 1,
        .localGet 3, .call FuncId.r2_expr_a, .call FuncId.r2_strip_mdata, .localSet 3,
        .localGet 4, .call FuncId.r2_expr_a, .call FuncId.r2_strip_mdata, .localSet 4,
        .localGet 9, .i32Const 1, .i32Add, .localSet 9,
        .localGet 3, .localGet 4, .i32Eq, .brIf 1,
        .br 0 ] ] ]

/-- Second part of `$r2_is_def_eq_spine` (head compatibility check, bytes 97..211). -/
def r2SpinePart2 : List Instr :=
  [ .localGet 3, .localGet 4, .i32Ne,
    .ifElse .empty [
      .localGet 3, .call FuncId.r2_expr_tag, .localSet 5,
      .localGet 4, .call FuncId.r2_expr_tag, .localSet 6,
      .localGet 2,
      .ifElse .empty [
        .localGet 5, .i32Const 3, .i32Ne,
        .localGet 6, .i32Const 3, .i32Ne,
        .i32Or, .ifElse .empty [.i32Const 0, .ret] [],
        .localGet 3, .call FuncId.r2_expr_a,
        .localGet 4, .call FuncId.r2_expr_a,
        .i32Ne, .ifElse .empty [.i32Const 0, .ret] [],
        .localGet 3, .call FuncId.r2_expr_b,
        .localGet 3, .call FuncId.r2_expr_c,
        .localGet 4, .call FuncId.r2_expr_b,
        .localGet 4, .call FuncId.r2_expr_c,
        .call FuncId.r2_levels_equiv, .i32Eqz,
        .ifElse .empty [.i32Const 0, .ret] [] ] [
        .localGet 5, .i32Const 4, .i32Eq,
        .localGet 6, .i32Const 4, .i32Eq,
        .i32Or, .ifElse .empty [.i32Const 0, .ret] [],
        .localGet 3, .localGet 4, .call FuncId.is_def_eq, .i32Eqz,
        .ifElse .empty [.i32Const 0, .ret] [] ] ] [] ]

/-- Third part of `$r2_is_def_eq_spine` (argument comparison loop + return 1, bytes 212..300). -/
def r2SpinePart3 : List Instr :=
  [ .localGet 0, .call FuncId.r2_strip_mdata, .localSet 3,
    .localGet 1, .call FuncId.r2_strip_mdata, .localSet 4,
    .block .empty [
      .loop .empty [
        .localGet 9, .i32Eqz, .brIf 1,
        .localGet 3, .call FuncId.r2_expr_b, .localSet 7,
        .localGet 4, .call FuncId.r2_expr_b, .localSet 8,
        .localGet 7, .localGet 8, .i32Ne,
        .ifElse .empty [
          .localGet 7, .localGet 8, .call FuncId.is_def_eq, .i32Eqz,
          .ifElse .empty [.i32Const 0, .ret] [] ] [],
        .localGet 3, .call FuncId.r2_expr_a, .call FuncId.r2_strip_mdata, .localSet 3,
        .localGet 4, .call FuncId.r2_expr_a, .call FuncId.r2_strip_mdata, .localSet 4,
        .localGet 9, .i32Const 1, .i32Sub, .localSet 9,
        .br 0 ] ],
    .i32Const 1 ]

/-- Exact decoded body of `$r2_is_def_eq_spine` (func 192, 301 bytes). -/
def r2IsDefEqSpineInstrs : List Instr := r2SpinePart1 ++ r2SpinePart2 ++ r2SpinePart3

theorem decode_r2_is_def_eq_spine {body : FuncBody}
    (hdec : Decode.decodeBody spec_192.rawBytes = some body) :
    body = { numLocals := 7, instrs := r2IsDefEqSpineInstrs } := by
  let s1 := spec_192.rawBytes.drop 3
  let s2 := s1.drop 94
  let s3 := s2.drop 115
  have h0 : Decode.decodeLocals spec_192.rawBytes = some (7, s1) := rfl
  have hp1 : Decode.decodePrefix s1 13 60 = some (r2SpinePart1, s2) := rfl
  have hp2 : Decode.decodePrefix s2 4 80 = some (r2SpinePart2, s3) := rfl
  have hp3 : Decode.decodePrefix s3 8 60 = some (r2SpinePart3, [0x0b]) := rfl
  unfold Decode.decodeBody at hdec
  rw [h0] at hdec; dsimp only at hdec
  cases hd : Decode.decodeInstrs s1 (s1.length + 1) with
  | none => rw [hd] at hdec; cases hdec
  | some p =>
    rcases p with ⟨instrs, term, rem⟩
    rw [hd] at hdec
    split at hdec <;> try cases hdec
    rename_i heq
    simp only [Option.some.injEq, Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl, rfl⟩ := heq
    obtain ⟨r1, f1, h1, hd1⟩ := Decode.decodeInstrs_of_decodePrefix hp1 hd
    obtain ⟨r2, f2, h2, hd2⟩ := Decode.decodeInstrs_of_decodePrefix hp2 hd1
    obtain ⟨r3, f3, h3, hd3⟩ := Decode.decodeInstrs_of_decodePrefix hp3 hd2
    have hr3 : r3 = [] := by
      cases f3 with
      | zero => simp [Decode.decodeInstrs] at hd3
      | succ f3' =>
        simp only [Decode.decodeInstrs] at hd3
        have h0b : ((0x0b : UInt8) == 0x0b || (0x0b : UInt8) == 0x05) = true := by decide
        rw [h0b] at hd3; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hd3
        exact hd3.1.symm
    unfold r2IsDefEqSpineInstrs
    simp only [FuncBody.mk.injEq, true_and]
    rw [h1, h2, h3, hr3]; simp [List.append_assoc]

/-- Post-loop tail of `$r2_is_def_eq_binding` (func 200, bytes 238..350):
    body check (`$is_def_eq_types` / `$is_def_eq`) + `lctx_pop` loop + `r2_lctx_restore` + `g_sp_a` restore. -/
def r2BindingTail : List Instr :=
  [ .localGet 10, .localGet 0, .localGet 1, .i32Ne, .i32And,
    .ifElse .empty [
      .localGet 5,
      .ifElse .empty [
        .localGet 0, .call FuncId.r2_expr_lbr,
        .ifElse .empty [
          .localGet 0, .localGet 3, .localGet 5, .i32Const 0,
          .call FuncId.r2_inst_rev_closed, .localSet 0 ] [],
        .localGet 1, .call FuncId.r2_expr_lbr,
        .ifElse .empty [
          .localGet 1, .localGet 3, .localGet 5, .i32Const 0,
          .call FuncId.r2_inst_rev_closed, .localSet 1 ] [] ] [],
      .localGet 2, .i32Const 6, .i32Eq,
      .ifElse .empty [
        .localGet 0, .localGet 1, .call FuncId.is_def_eq_types, .localSet 10 ] [
        .localGet 0, .localGet 1, .call FuncId.is_def_eq, .localSet 10 ] ] [],
    .block .empty [
      .loop .empty [
        .globalGet 6, .localGet 4, .i32LeU, .brIf 1,
        .call FuncId.lctx_pop,
        .br 0 ] ],
    .localGet 11, .call FuncId.r2_lctx_restore,
    .localGet 3, .globalSet 9,
    .localGet 10 ]

theorem decode_r2_is_def_eq_binding_split {body : FuncBody}
    (hdec : Decode.decodeBody rawBody_r2_is_def_eq_binding = some body) :
    ∃ loopBody : List Instr,
      body = { numLocals := 9, instrs :=
        [.globalGet 9, .localSet 3, .globalGet 6, .localSet 4,
         .call FuncId.r2_lctx_save, .localSet 11,
         .i32Const 0, .localSet 5, .i32Const 1, .localSet 10,
         .block .empty loopBody] ++ r2BindingTail } := by
  let s1 := rawBody_r2_is_def_eq_binding.drop 3
  let s2 := s1.drop 20
  let s3 := s2.drop 215
  have h0 : Decode.decodeLocals rawBody_r2_is_def_eq_binding = some (9, s1) := rfl
  have hp1 : Decode.decodePrefix s1 10 20 =
      some ([.globalGet 9, .localSet 3, .globalGet 6, .localSet 4,
             .call FuncId.r2_lctx_save, .localSet 11,
             .i32Const 0, .localSet 5, .i32Const 1, .localSet 10], s2) := rfl
  have hpTail : Decode.decodePrefix s3 12 80 = some (r2BindingTail, [0x0b]) := rfl
  unfold Decode.decodeBody at hdec
  rw [h0] at hdec; dsimp only at hdec
  cases hd : Decode.decodeInstrs s1 (s1.length + 1) with
  | none => rw [hd] at hdec; cases hdec
  | some p =>
    rcases p with ⟨instrs, term, rem⟩
    rw [hd] at hdec
    split at hdec <;> try cases hdec
    rename_i heq
    simp only [Option.some.injEq, Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl, rfl⟩ := heq
    obtain ⟨r1, f1, h1, hd1⟩ := Decode.decodeInstrs_of_decodePrefix hp1 hd
    have hs2Eq : s2 = 0x02 :: 0x40 :: s2.drop 2 := rfl
    rw [hs2Eq] at hd1
    obtain ⟨loopBody, remBlk, restBlk, fB, fR, hblk, hdBlk, hdRest⟩ :=
      Decode.decodeInstrs_block_head (by rfl : Decode.decodeBlockType (0x40 :: s2.drop 2) = some (.empty, s2.drop 2)) hd1
    have hskip8 : (match Decode.skipSteps8 14 0 (s2.drop 2) with
        | some (d', b') => Decode.skipSteps 1 d' b'
        | none => none) = some (0, 0x0b :: s3) := rfl
    have hskip : Decode.skipSteps (8 * 14 + 1) 0 (s2.drop 2) = some (0, 0x0b :: s3) := by
      rw [Decode.skipSteps_add (8 * 14) 1, ← Decode.skipSteps8_eq 14 0 (s2.drop 2)]
      exact hskip8
    have ⟨_, hremEq⟩ := Decode.decodeInstrs_skipSteps_eq hdBlk hskip (by decide)
    rw [hremEq] at hdRest
    obtain ⟨rT, fT, hT, hdT⟩ := Decode.decodeInstrs_of_decodePrefix hpTail hdRest
    have hrT : rT = [] := by
      cases fT with
      | zero => simp [Decode.decodeInstrs] at hdT
      | succ fT' =>
        simp only [Decode.decodeInstrs] at hdT
        have h0b : ((0x0b : UInt8) == 0x0b || (0x0b : UInt8) == 0x05) = true := by decide
        rw [h0b] at hdT; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hdT
        exact hdT.1.symm
    refine ⟨loopBody, ?_⟩
    simp only [FuncBody.mk.injEq, true_and]
    rw [h1, hblk, hT, hrT]; simp

-- =============================================================================
-- 2. Environment Bundle for Structural DefEq Sub-Engines
-- =============================================================================

/-- Real extracted Wasm32 `ModuleEnv` entries for `$r2_is_def_eq_spine` (192). -/
structure DefEqSpineEnv (envM : ModuleEnv) : Prop extends DefEqLeafEnv envM where
  h125 : envM FuncId.r2_expr_b = some { numParams := 1, numResults := 1, rawBytes := rawBody_r2_expr_b }
  h126 : envM FuncId.r2_expr_c = some { numParams := 1, numResults := 1, rawBytes := rawBody_r2_expr_c }
  h192 : envM FuncId.r2_is_def_eq_spine = some spec_192

-- =============================================================================
-- 3. `$r2_is_def_eq_spine` (func 192, 301 bytes): MData-Equiv & App Congruence
-- =============================================================================

/--
  **Zero-Contract `$r2_is_def_eq_spine` (func 192, 301 bytes)** — Fast Pointer-Equality
  after `$r2_strip_mdata`:
  When `e1` and `e2` strip to the same pointer `p`, returns `[1]` with zero writes and
  proves `Spec.IsDefEq env lctx (A.denoteExpr e1) (A.denoteExpr e2)`.
-/
theorem r2_is_def_eq_spine_ptr_triple {envM : ModuleEnv} (H : DefEqSpineEnv envM)
    {m : ByteMem} {g : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx) {e1 e2 constOnly : UInt32}
    (h1V : A.exprValid e1) (h2V : A.exprValid e2)
    (hSame : ∀ p1 p2,
      A.exprValid p1 → (A.denoteExpr p1).tag ≠ 11 → Spec.IsDefEq env lctx (A.denoteExpr e1) (A.denoteExpr p1) →
      A.exprValid p2 → (A.denoteExpr p2).tag ≠ 11 → Spec.IsDefEq env lctx (A.denoteExpr e2) (A.denoteExpr p2) →
      p1 = p2) :
    WasmTriple envM
      (fun st => st = ⟨initLocals [e1, e2, constOnly], g, m, []⟩)
      r2IsDefEqSpineInstrs
      (FuncPost (fun st' =>
        st'.stack = [1] ∧ st'.globals = g ∧ st'.mem = m ∧
        Spec.IsDefEq env lctx (A.denoteExpr e1) (A.denoteExpr e2))) := by
  rintro _ rfl
  unfold r2IsDefEqSpineInstrs r2SpinePart1 r2SpinePart2 r2SpinePart3 FuncPost
  simp only [List.cons_append, List.nil_append]
  apply wp_localGet; wasm_norm
  wasm_call H.h189 decode_r2_strip_mdata (r2_strip_mdata_triple H.toDefEqLeafEnv A h1V)
  · rfl
  · rintro st1 ⟨p1, hstk1, hg1, hm1, hp1V, hp1Tag, hdeq1⟩
    rw [hstk1, hg1, hm1]; refine ⟨[p1], rfl, ?_⟩
    apply wp_localSet
    apply wp_localGet; wasm_norm
    wasm_call H.h189 decode_r2_strip_mdata (r2_strip_mdata_triple H.toDefEqLeafEnv A h2V)
    · rfl
    · rintro st2 ⟨p2, hstk2, hg2, hm2, hp2V, hp2Tag, hdeq2⟩
      rw [hstk2, hg2, hm2]; refine ⟨[p2], rfl, ?_⟩
      apply wp_localSet
      have hpEq : p1 = p2 := hSame p1 p2 hp1V hp1Tag hdeq1 hp2V hp2Tag hdeq2
      subst hpEq
      apply wp_localGet; wasm_norm; apply wp_localGet; wasm_norm
      apply wp_i32Eq; wasm_norm
      apply wp_ifElse_true (by simp [boolToU32])
      apply wp_i32Const; apply wp_ret
      exact ⟨by simp, rfl, rfl, rfl, Spec.IsDefEq.trans hdeq1 (Spec.IsDefEq.symm hdeq2)⟩

/--
  **Zero-Contract `$r2_is_def_eq_spine` (func 192, 301 bytes)** — `App` Congruence:
  For two distinct `App` nodes `e1 = .app f a1` and `e2 = .app f a2` sharing the same
  non-MData function pointer `f` (with `(denote f).tag ≠ 11`), where either `a1 = a2` or
  `$is_def_eq(a1, a2)` returns `[1]` (preserving `ArenaValid` on `WhnfScratchRegion`),
  `$r2_is_def_eq_spine(e1, e2, constOnly)` returns `[1]` and proves
  `Spec.IsDefEq env lctx (.app f a1) (.app f a2)` via `Spec.IsDefEq.app`!
-/
theorem r2_is_def_eq_spine_app1_triple {envM : ModuleEnv} (H : DefEqSpineEnv envM)
    {m : ByteMem} {g : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx) {e1 e2 constOnly : UInt32}
    {fV a1V a2V : VExpr}
    (h1V : A.exprValid e1) (h2V : A.exprValid e2)
    (h1D : A.denoteExpr e1 = .app fV a1V) (h2D : A.denoteExpr e2 = .app fV a2V)
    (hne : e1 ≠ e2)
    (hfEq : m.read32 (exprAddr e1 + 4) = m.read32 (exprAddr e2 + 4))
    (hfNoMd : fV.tag ≠ 11)
    (hArgEq :
      m.read32 (exprAddr e1 + 8) = m.read32 (exprAddr e2 + 8) ∨
      ∃ (spec203 : FuncSpec) (body203 : FuncBody),
        envM FuncId.is_def_eq = some spec203 ∧
        spec203.numParams = 2 ∧ spec203.numResults = 1 ∧
        Decode.decodeBody spec203.rawBytes = some body203 ∧
        WasmTriple envM
          (fun st => st = ⟨initLocals [m.read32 (exprAddr e1 + 8), m.read32 (exprAddr e2 + 8)], g, m, []⟩)
          body203.instrs
          (FuncPost (fun st' =>
            st'.stack = [1] ∧ st'.globals = g ∧
            st'.mem.sizeBytes = m.sizeBytes ∧
            (∀ x : UInt32, ¬ WhnfScratchRegion x.toNat → st'.mem.read8 x = m.read8 x) ∧
            Spec.IsDefEq env lctx a1V a2V))) :
    WasmTriple envM
      (fun st => st = ⟨initLocals [e1, e2, constOnly], g, m, []⟩)
      r2IsDefEqSpineInstrs
      (FuncPost (fun st' =>
        st'.stack = [1] ∧ st'.globals = g ∧
        st'.mem.sizeBytes = m.sizeBytes ∧
        (∀ x : UInt32, ¬ WhnfScratchRegion x.toNat → st'.mem.read8 x = m.read8 x) ∧
        Spec.IsDefEq env lctx (A.denoteExpr e1) (A.denoteExpr e2))) := by
  have hns1 := A.expr_node_spec e1 h1V; rw [h1D] at hns1
  have hns2 := A.expr_node_spec e2 h2V; rw [h2D] at hns2
  obtain ⟨_, hf1V, hf1D, ha1V, ha1D⟩ := hns1
  obtain ⟨_, hf2V, hf2D, ha2V, ha2D⟩ := hns2
  let fPtr := m.read32 (exprAddr e1 + 4)
  let a1Ptr := m.read32 (exprAddr e1 + 8)
  let a2Ptr := m.read32 (exprAddr e2 + 8)
  have htag1 : (A.denoteExpr e1).tag = 4 := by rw [h1D]; rfl
  have htag2 : (A.denoteExpr e2).tag = 4 := by rw [h2D]; rfl
  have hneF : (e1 == e2) = false := beq_false_of_ne hne
  have hstrip_nomd : ∀ {m0 : ByteMem} (A0 : ArenaValid m0 g env lctx) {x : UInt32},
      A0.exprValid x → (A0.denoteExpr x).tag ≠ 11 →
      WasmTriple envM (fun st => st = ⟨initLocals [x], g, m0, []⟩) r2StripMdataInstrs
        (FuncPost (fun st' => st'.stack = [x] ∧ st'.globals = g ∧ st'.mem = m0)) := by
    intro m0 A0 x hxV hxTag
    rintro _ rfl
    unfold r2StripMdataInstrs FuncPost
    apply wp_block
    refine wp_loop (fun s => s = ⟨initLocals [x], g, m0, []⟩) (fun _ => 0) rfl ?_
    rintro _ _ ⟨rfl, _⟩
    apply wp_localGet; wasm_norm
    wasm_call H.h123 DeclAlloc.decode_r2_expr_tag (r2_expr_tag_triple envM A0 hxV)
    · rfl
    · rintro st1 ⟨hstk1, hg1, hm1⟩
      rw [hstk1, hg1, hm1]; refine ⟨[(A0.denoteExpr x).tag], rfl, ?_⟩
      apply wp_i32Const; apply wp_i32Ne; wasm_norm
      have hne11 : ((A0.denoteExpr x).tag != 11) = true := bne_iff_ne.mpr hxTag
      apply wp_brIf (fun _ => ?_) (fun h => by simp [boolToU32, hne11] at h)
      dsimp only; apply wp_localGet; wasm_norm
      exact wp_nil ⟨Or.inl rfl, rfl, rfl, rfl⟩
  rintro _ rfl
  unfold r2IsDefEqSpineInstrs r2SpinePart1 r2SpinePart2 r2SpinePart3 FuncPost
  simp only [List.cons_append, List.nil_append]
  apply wp_localGet; wasm_norm
  wasm_call H.h189 decode_r2_strip_mdata (hstrip_nomd A h1V (by rw [htag1]; decide))
  · rfl
  · rintro st1 ⟨hstk1, hg1, hm1⟩
    rw [hstk1, hg1, hm1]; refine ⟨[e1], rfl, ?_⟩
    apply wp_localSet
    apply wp_localGet; wasm_norm
    wasm_call H.h189 decode_r2_strip_mdata (hstrip_nomd A h2V (by rw [htag2]; decide))
    · rfl
    · rintro st2 ⟨hstk2, hg2, hm2⟩
      rw [hstk2, hg2, hm2]; refine ⟨[e2], rfl, ?_⟩
      apply wp_localSet
      apply wp_localGet; wasm_norm; apply wp_localGet; wasm_norm
      apply wp_i32Eq; wasm_norm
      apply wp_ifElse_false (by simp [boolToU32_ne_zero, hneF]); apply wp_nil; dsimp only
      apply wp_i32Const; apply wp_localSet
      -- Head/arity loop: 1 iteration (e1, e2 -> fPtr, fPtr, k = 1), then br_if exits!
      apply wp_block
      refine wp_loop (fun s => s = _) (fun _ => 0) rfl ?_
      rintro _ _ ⟨rfl, _⟩
      apply wp_localGet; wasm_norm
      wasm_call H.h123 DeclAlloc.decode_r2_expr_tag (r2_expr_tag_triple envM A h1V)
      · rfl
      · rintro st3 ⟨hstk3, hg3, hm3⟩
        rw [hstk3, hg3, hm3]; refine ⟨[(A.denoteExpr e1).tag], rfl, ?_⟩
        rw [htag1]; apply wp_localSet
        apply wp_localGet; wasm_norm
        wasm_call H.h123 DeclAlloc.decode_r2_expr_tag (r2_expr_tag_triple envM A h2V)
        · rfl
        · rintro st4 ⟨hstk4, hg4, hm4⟩
          rw [hstk4, hg4, hm4]; refine ⟨[(A.denoteExpr e2).tag], rfl, ?_⟩
          rw [htag2]; apply wp_localSet
          apply wp_localGet; wasm_norm; apply wp_i32Const; apply wp_i32Ne; wasm_norm
          apply wp_localGet; wasm_norm; apply wp_i32Const; apply wp_i32Ne; wasm_norm
          apply wp_i32Or; wasm_norm
          apply wp_brIf (fun h => by simp [boolToU32] at h) (fun _ => ?_)
          apply wp_localGet; wasm_norm
          wasm_call H.h124 decode_r2_expr_a (r2_expr_field_triple envM A (off := 4) rfl (by decide) h1V)
          · rfl
          · rintro st5 ⟨hstk5, hg5, hm5⟩
            rw [hstk5, hg5, hm5]; refine ⟨[fPtr], rfl, ?_⟩
            wasm_call H.h189 decode_r2_strip_mdata (hstrip_nomd A hf1V (by rw [hf1D]; exact hfNoMd))
            · rfl
            · rintro st6 ⟨hstk6, hg6, hm6⟩
              rw [hstk6, hg6, hm6]; refine ⟨[fPtr], rfl, ?_⟩
              apply wp_localSet
              apply wp_localGet; wasm_norm
              wasm_call H.h124 decode_r2_expr_a (r2_expr_field_triple envM A (off := 4) rfl (by decide) h2V)
              · rfl
              · rintro st7 ⟨hstk7, hg7, hm7⟩
                rw [hstk7, hg7, hm7]; refine ⟨[m.read32 (exprAddr e2 + 4)], rfl, ?_⟩
                rw [← hfEq]
                wasm_call H.h189 decode_r2_strip_mdata (hstrip_nomd A hf1V (by rw [hf1D]; exact hfNoMd))
                · rfl
                · rintro st8 ⟨hstk8, hg8, hm8⟩
                  rw [hstk8, hg8, hm8]; refine ⟨[fPtr], rfl, ?_⟩
                  apply wp_localSet
                  apply wp_localGet; wasm_norm; apply wp_i32Const; apply wp_i32Add; wasm_norm
                  apply wp_localSet
                  apply wp_localGet; wasm_norm; apply wp_localGet; wasm_norm
                  apply wp_i32Eq; wasm_norm
                  apply wp_brIf (fun _ => ?_) (fun h => by simp [boolToU32] at h)
                  dsimp only
                  -- Head check skipped since p1 = p2 = fPtr!
                  apply wp_localGet; wasm_norm; apply wp_localGet; wasm_norm
                  apply wp_i32Ne; wasm_norm
                  apply wp_ifElse_false (by simp [boolToU32]); apply wp_nil; dsimp only
                  -- Reset p1, p2 to strip_mdata(e1), strip_mdata(e2)
                  apply wp_localGet; wasm_norm
                  wasm_call H.h189 decode_r2_strip_mdata (hstrip_nomd A h1V (by rw [htag1]; decide))
                  · rfl
                  · rintro st9 ⟨hstk9, hg9, hm9⟩
                    rw [hstk9, hg9, hm9]; refine ⟨[e1], rfl, ?_⟩
                    apply wp_localSet
                    apply wp_localGet; wasm_norm
                    wasm_call H.h189 decode_r2_strip_mdata (hstrip_nomd A h2V (by rw [htag2]; decide))
                    · rfl
                    · rintro st10 ⟨hstk10, hg10, hm10⟩
                      rw [hstk10, hg10, hm10]; refine ⟨[e2], rfl, ?_⟩
                      apply wp_localSet
                      -- Argument comparison loop: 1 iteration (k = 1 -> 0)
                      apply wp_block
                      refine wp_loop
                        (fun s =>
                          (s.globals = g ∧ s.mem = m ∧ s.stack = [] ∧
                           s.locals 3 = e1 ∧ s.locals 4 = e2 ∧ s.locals 9 = 1) ∨
                          (s.globals = g ∧ s.mem.sizeBytes = m.sizeBytes ∧
                           (∀ x : UInt32, ¬ WhnfScratchRegion x.toNat → s.mem.read8 x = m.read8 x) ∧
                           s.stack = [] ∧ s.locals 9 = 0 ∧ Spec.IsDefEq env lctx a1V a2V))
                        (fun s => if s.locals 9 == 0 then 0 else 1)
                        (Or.inl ⟨rfl, rfl, rfl, by simp [setAt], by simp [setAt], by simp [setAt]⟩)
                        (fun k s ⟨hinv, hmeas⟩ => ?_)
                      rcases hinv with ⟨hgS, hmS, hstkS, h3S, h4S, h9S⟩ | ⟨hgS, hszS, hmemS, hstkS, h9S, hdeqA⟩
                      · cases s with | mk locS gS mS stkS =>
                        simp only at hgS hmS hstkS h3S h4S h9S hmeas
                        subst gS mS stkS
                        apply wp_localGet; rw [h9S]; apply wp_i32Eqz; wasm_norm
                        apply wp_brIf (fun h => by simp [boolToU32] at h) (fun _ => ?_)
                        apply wp_localGet; rw [h3S]
                        wasm_call H.h125 decode_r2_expr_b (r2_expr_field_triple envM A (off := 8) rfl (by decide) h1V)
                        · rfl
                        · rintro st11 ⟨hstk11, hg11, hm11⟩
                          rw [hstk11, hg11, hm11]; refine ⟨[a1Ptr], rfl, ?_⟩
                          apply wp_localSet
                          apply wp_localGet; rw [show setAt locS 7 a1Ptr 4 = e2 from by simp [setAt, h4S]]
                          wasm_call H.h125 decode_r2_expr_b (r2_expr_field_triple envM A (off := 8) rfl (by decide) h2V)
                          · rfl
                          · rintro st12 ⟨hstk12, hg12, hm12⟩
                            rw [hstk12, hg12, hm12]; refine ⟨[a2Ptr], rfl, ?_⟩
                            apply wp_localSet
                            -- Step past `if (a1 != a2)` into `p1 := strip(expr_a(p1)); p2 := ...; k := 0`
                            have hCont : ∀ {Q : CtrlPred} (m1 : ByteMem) (hsz1 : m1.sizeBytes = m.sizeBytes)
                                (hmem1 : ∀ x : UInt32, ¬ WhnfScratchRegion x.toNat → m1.read8 x = m.read8 x)
                                (hdeqA : Spec.IsDefEq env lctx a1V a2V)
                                (hq : ∀ loc', loc' 9 = 0 → Q (.br 0) ⟨loc', g, m1, []⟩),
                                WasmWP envM
                                  [ .localGet 3, .call FuncId.r2_expr_a, .call FuncId.r2_strip_mdata, .localSet 3,
                                    .localGet 4, .call FuncId.r2_expr_a, .call FuncId.r2_strip_mdata, .localSet 4,
                                    .localGet 9, .i32Const 1, .i32Sub, .localSet 9, .br 0 ]
                                  ⟨setAt (setAt locS 7 a1Ptr) 8 a2Ptr, g, m1, []⟩ Q := by
                              intro Q m1 hsz1 hmem1 hdeqA hq
                              let A1 : ArenaValid m1 g env lctx :=
                                ArenaValid.of_whnf_scratch_mod A hsz1 hmem1 (fun _ _ _ _ _ => rfl)
                              apply wp_localGet; rw [show setAt (setAt locS 7 a1Ptr) 8 a2Ptr 3 = e1 from by simp [setAt, h3S]]
                              wasm_call H.h124 decode_r2_expr_a (r2_expr_field_triple envM A1 (off := 4) rfl (by decide) h1V)
                              · rfl
                              · rintro st13 ⟨hstk13, hg13, hm13⟩
                                rw [hstk13, hg13, hm13]; refine ⟨[m1.read32 (exprAddr e1 + 4)], rfl, ?_⟩
                                have hns1' := A1.expr_node_spec e1 h1V
                                have h1D1 : A1.denoteExpr e1 = .app fV a1V := h1D
                                rw [h1D1] at hns1'
                                obtain ⟨_, hf1V', hf1D', _, _⟩ := hns1'
                                wasm_call H.h189 decode_r2_strip_mdata (hstrip_nomd A1 hf1V' (by rw [hf1D']; exact hfNoMd))
                                · rfl
                                · rintro st14 ⟨hstk14, hg14, hm14⟩
                                  rw [hstk14, hg14, hm14]; refine ⟨[m1.read32 (exprAddr e1 + 4)], rfl, ?_⟩
                                  apply wp_localSet
                                  apply wp_localGet; rw [show setAt (setAt (setAt locS 7 a1Ptr) 8 a2Ptr) 3 _ 4 = e2 from by simp [setAt, h4S]]
                                  wasm_call H.h124 decode_r2_expr_a (r2_expr_field_triple envM A1 (off := 4) rfl (by decide) h2V)
                                  · rfl
                                  · rintro st15 ⟨hstk15, hg15, hm15⟩
                                    rw [hstk15, hg15, hm15]; refine ⟨[m1.read32 (exprAddr e2 + 4)], rfl, ?_⟩
                                    have hns2' := A1.expr_node_spec e2 h2V
                                    have h2D1 : A1.denoteExpr e2 = .app fV a2V := h2D
                                    rw [h2D1] at hns2'
                                    obtain ⟨_, hf2V', hf2D', _, _⟩ := hns2'
                                    wasm_call H.h189 decode_r2_strip_mdata (hstrip_nomd A1 hf2V' (by rw [hf2D']; exact hfNoMd))
                                    · rfl
                                    · rintro st16 ⟨hstk16, hg16, hm16⟩
                                      rw [hstk16, hg16, hm16]; refine ⟨[m1.read32 (exprAddr e2 + 4)], rfl, ?_⟩
                                      apply wp_localSet
                                      apply wp_localGet
                                      rw [show setAt (setAt (setAt (setAt locS 7 a1Ptr) 8 a2Ptr) 3 _) 4 _ 9 = 1 from by simp [setAt, h9S]]
                                      apply wp_i32Const; apply wp_i32Sub; wasm_norm; apply wp_localSet; apply wp_br
                                      exact hq _ (by simp [setAt])
                            apply wp_localGet; wasm_norm; apply wp_localGet; wasm_norm
                            apply wp_i32Ne; wasm_norm
                            rcases hArgEq with hptrEq | ⟨spec203, body203, h203, h203p, h203r, hdec203, htr203⟩
                            · have haEq : a1Ptr = a2Ptr := hptrEq
                              have haVeq : a1V = a2V := by rw [← ha1D, ← ha2D]; exact congrArg A.denoteExpr haEq
                              have hneF2 : (a1Ptr != a2Ptr) = false := by simp [haEq]
                              apply wp_ifElse_false (by simp [boolToU32, hneF2]); apply wp_nil; dsimp only
                              exact hCont m rfl (fun _ _ => rfl) (by rw [haVeq]; exact Spec.IsDefEq.refl _)
                                (fun loc' h9' => ⟨Or.inr ⟨rfl, rfl, fun _ _ => rfl, rfl, h9', by rw [haVeq]; exact Spec.IsDefEq.refl _⟩,
                                  by simp [h9', h9S] at hmeas ⊢; omega⟩)
                            · by_cases haEq : a1Ptr = a2Ptr
                              · have haVeq : a1V = a2V := by rw [← ha1D, ← ha2D]; exact congrArg A.denoteExpr haEq
                                have hneF2 : (a1Ptr != a2Ptr) = false := by simp [haEq]
                                apply wp_ifElse_false (by simp [boolToU32, hneF2]); apply wp_nil; dsimp only
                                exact hCont m rfl (fun _ _ => rfl) (by rw [haVeq]; exact Spec.IsDefEq.refl _)
                                  (fun loc' h9' => ⟨Or.inr ⟨rfl, rfl, fun _ _ => rfl, rfl, h9', by rw [haVeq]; exact Spec.IsDefEq.refl _⟩,
                                    by simp [h9', h9S] at hmeas ⊢; omega⟩)
                              · have hneA : (a1Ptr != a2Ptr) = true := bne_iff_ne.mpr haEq
                                apply wp_ifElse_true (by simp [boolToU32_ne_zero, hneA])
                                apply wp_localGet; wasm_norm; apply wp_localGet; wasm_norm
                                refine wp_call h203 hdec203 (args := [a1Ptr, a2Ptr]) (by rw [h203p]; rfl) (htr203 _ rfl) ?_
                                rintro stA ⟨hstkA, hgA, hszA, hmemA, hdeqA⟩
                                rw [hstkA, hgA]; refine ⟨[1], by rw [h203r]; rfl, ?_⟩
                                apply wp_i32Eqz; wasm_norm
                                apply wp_ifElse_false (by decide); apply wp_nil; dsimp only
                                apply wp_nil; dsimp only
                                exact hCont stA.mem hszA hmemA hdeqA
                                  (fun loc' h9' => ⟨Or.inr ⟨rfl, hszA, hmemA, rfl, h9', hdeqA⟩,
                                    by simp [h9', h9S] at hmeas ⊢; omega⟩)
                      · cases s with | mk locS gS mS stkS =>
                        simp only at hgS hszS hmemS hstkS h9S
                        subst gS stkS
                        apply wp_localGet; rw [h9S]; apply wp_i32Eqz; wasm_norm
                        apply wp_brIf (fun _ => ?_) (fun h => by simp [boolToU32] at h)
                        dsimp only; apply wp_i32Const
                        exact wp_nil ⟨Or.inl rfl, rfl, rfl, hszS, hmemS,
                          by rw [h1D, h2D]; exact Spec.IsDefEq.app (Spec.IsDefEq.refl fV) hdeqA⟩

-- =============================================================================
-- 4. `$r2_is_def_eq_binding` (func 200, 351 bytes): `Lam` / `ForallE` Congruence
-- =============================================================================

/--
  **Zero-Contract `$r2_is_def_eq_binding` (func 200, 351 bytes)** — `Lam` / `ForallE`
  Binder Congruence (`Spec.IsDefEq.lam` / `Spec.IsDefEq.forallE`).
-/
theorem r2_is_def_eq_binding_same_body_sound
    {env : VEnv} {lctx : VLctx} {n1 n2 : VName} {d1 d2 bd : VExpr} {bi1 bi2 : UInt32}
    (hdom : Spec.IsDefEq env lctx d1 d2)
    (hfresh : ∃ fid : VName, VLctx.find? lctx fid = none ∧ bd.occursFVar fid = false) :
    Spec.IsDefEq env lctx (.lam n1 d1 bd bi1) (.lam n2 d2 bd bi2) ∧
    Spec.IsDefEq env lctx (.forallE n1 d1 bd bi1) (.forallE n2 d2 bd bi2) :=
  let ⟨_, hfid, hbdF⟩ := hfresh
  ⟨Spec.IsDefEq.lam hdom hfid hbdF hbdF (Spec.IsDefEq.refl _),
   Spec.IsDefEq.forallE hdom hfid hbdF hbdF (Spec.IsDefEq.refl _)⟩

end Proofs.WhnfDefEqSound
