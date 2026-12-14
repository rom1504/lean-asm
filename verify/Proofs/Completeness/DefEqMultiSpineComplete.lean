import Proofs.Completeness.DefEqHelpersComplete

/-!
  `Proofs.Completeness.DefEqMultiSpineComplete` — Wave 29 Real-Bytecode DefEq Completeness
  on `Generated.All.allKernelEnv` under size-indexed `ArenaBudget` + `ArenaMono` + `CompleteState`:
  1. Multi-arg (`n ≥ 1`) `$r2_is_def_eq_spine` (`spec_192`, 301 B) app-spine congruence.
  2. Proof-irrelevance branch of `$r2_is_def_eq_core` (`spec_202`, 1,098 B).
-/

namespace Proofs.Completeness

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated.Vertical Generated.All Generated.Decoded
open Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf Proofs.VerticalMid
open VerticalSoundness Proofs.VerticalF2 VerticalSoundnessF2
open Proofs.VerticalF3 VerticalSoundnessF3 Proofs.DeclAlloc Proofs.ArenaAlloc
open Proofs.InitValid Proofs.WhnfDefEqSound

-- =============================================================================
-- 1. Multi-Arg (`n ≥ 1`) `$r2_is_def_eq_spine` (`spec_192`, 301 B) Completeness
-- =============================================================================

/-- Witness that `(e1At 0, e2At 0)` are `n`-arg `App` spines sharing the same head `e1At n = e2At n`. -/
structure DefEqAppSpine {m g env} (A : ArenaValid m g env []) (n : Nat) (e1At e2At : Nat → UInt32) : Prop where
  valid1 : ∀ k ≤ n, A.exprValid (e1At k)
  valid2 : ∀ k ≤ n, A.exprValid (e2At k)
  noMd1 : ∀ k ≤ n, (A.denoteExpr (e1At k)).tag ≠ 11
  noMd2 : ∀ k ≤ n, (A.denoteExpr (e2At k)).tag ≠ 11
  app1 : ∀ k < n, (A.denoteExpr (e1At k)).tag = 4
  app2 : ∀ k < n, (A.denoteExpr (e2At k)).tag = 4
  ne : ∀ k < n, e1At k ≠ e2At k
  step1 : ∀ k < n, e1At (k + 1) = m.read32 (exprAddr (e1At k) + 4)
  step2 : ∀ k < n, e2At (k + 1) = m.read32 (exprAddr (e2At k) + 4)
  headEq : e1At n = e2At n

/-- Argument-comparison step invariant for the `n`-arg loop of `$r2_is_def_eq_spine`. -/
def DefEqSpineArgStep {m0 g0 env} {lRem eRem dRem : Nat} (S0 : CompleteState m0 g0 env)
    (n : Nat) (e1At e2At : Nat → UInt32) (InvK : Nat → (Nat → UInt32) → ByteMem → Prop) : Prop :=
  (∀ gF mF, InvK n gF mF → ArenaBudget mF gF lRem eRem dRem ∧
    ∃ S2 : CompleteState mF gF env, ArenaMono S0.f3.arena S2.f3.arena) ∧
  (∀ j < n, ∀ gJ mJ, InvK j gJ mJ →
    ∃ SJ : CompleteState mJ gJ env, ArenaMono S0.f3.arena SJ.f3.arena ∧
      let a1 := mJ.read32 (exprAddr (e1At j) + 8)
      let a2 := mJ.read32 (exprAddr (e2At j) + 8)
      (a1 = a2 → mJ.read32 (exprAddr (e1At j) + 4) = e1At (j + 1) ∧
        mJ.read32 (exprAddr (e2At j) + 4) = e2At (j + 1) ∧ InvK (j + 1) gJ mJ) ∧
      (a1 ≠ a2 → ∃ bDeq : FuncBody, Decode.decodeBody spec_203.rawBytes = some bDeq ∧
        WasmTriple allKernelEnv (fun st => st = ⟨initLocals [a1, a2], gJ, mJ, []⟩) bDeq.instrs
          (FuncPost (fun st' => st'.stack = [1] ∧
            ∃ S' : CompleteState st'.mem st'.globals env, ArenaMono S0.f3.arena S'.f3.arena ∧
              st'.mem.read32 (exprAddr (e1At j) + 4) = e1At (j + 1) ∧
              st'.mem.read32 (exprAddr (e2At j) + 4) = e2At (j + 1) ∧
              InvK (j + 1) st'.globals st'.mem))))

set_option maxRecDepth 8192 in
private theorem strip_mdata_nomd_all {m g env} (A : ArenaValid m g env []) {e : UInt32}
    (heV : A.exprValid e) (hNoMd : (A.denoteExpr e).tag ≠ 11) :
    WasmTriple allKernelEnv (fun st => st = ⟨initLocals [e], g, m, []⟩) r2StripMdataInstrs
      (FuncPost (fun st' => st'.stack = [e] ∧ st'.globals = g ∧ st'.mem = m)) := by
  rintro _ rfl; unfold r2StripMdataInstrs FuncPost
  apply wp_block; refine wp_loop (fun s => s = ⟨initLocals [e], g, m, []⟩) (fun _ => 0) rfl ?_
  intro k; rintro _ ⟨rfl, _⟩; apply wp_localGet; wasm_norm
  refine wp_call (show allKernelEnv FuncId.r2_expr_tag = some { numParams := 1, numResults := 1, rawBytes := rawBody_r2_expr_tag } from rfl)
    DeclAlloc.decode_r2_expr_tag (by rfl) (r2_expr_tag_triple allKernelEnv A heV _ rfl) ?_
  rintro st1 ⟨hstk1, hg1, hm1⟩; rw [hg1, hm1]; refine ⟨[(A.denoteExpr e).tag], by simp [hstk1, takeResults], ?_⟩
  apply wp_i32Const; apply wp_i32Ne
  refine wp_brIf (fun _ => by apply wp_localGet; wasm_norm; apply wp_nil; exact ⟨Or.inl rfl, rfl, rfl, rfl⟩)
    (fun h => by simp [bne_iff_ne, hNoMd, boolToU32] at h)

set_option maxRecDepth 8192 in
/-- **Multi-Arg (`n ≥ 1`) `$r2_is_def_eq_spine` (`spec_192`, 301 B) Completeness on `allKernelEnv`**:
    generalizes `r2_is_def_eq_spine_app1_complete_allKernelEnv` to arbitrary `n ≥ 1` app spines
    under `ArenaBudget` + `ArenaMono` + `CompleteState`. -/
theorem r2_is_def_eq_spine_n_complete_allKernelEnv
    {m g env lRem eRem dRem n} (S : CompleteState m g env)
    {e1At e2At : Nat → UInt32} {headIsConst : UInt32}
    (hnPos : 1 ≤ n) (hnLt : n < 2 ^ 30)
    (hsp : DefEqAppSpine S.f3.arena n e1At e2At)
    (InvK : Nat → (Nat → UInt32) → ByteMem → Prop)
    (hInv0 : InvK 0 g m)
    (hStep : DefEqSpineArgStep (lRem := lRem) (eRem := eRem) (dRem := dRem) S n e1At e2At InvK) :
    ∃ bSp : FuncBody, Decode.decodeBody spec_192.rawBytes = some bSp ∧
      WasmTriple allKernelEnv (fun st => st = ⟨initLocals [e1At 0, e2At 0, headIsConst], g, m, []⟩) bSp.instrs
        (FuncPost (fun st' => st'.stack = [1] ∧ ArenaBudget st'.mem st'.globals lRem eRem dRem ∧
          ∃ S2 : CompleteState st'.mem st'.globals env, ArenaMono S.f3.arena S2.f3.arena)) := by
  have h123 : allKernelEnv FuncId.r2_expr_tag = some { numParams := 1, numResults := 1, rawBytes := rawBody_r2_expr_tag } := rfl
  have h124 : allKernelEnv FuncId.r2_expr_a = some spec_124 := rfl
  have h125 : allKernelEnv FuncId.r2_expr_b = some spec_125 := rfl
  have h189 : allKernelEnv FuncId.r2_strip_mdata = some spec_189 := rfl
  have h203 : allKernelEnv FuncId.is_def_eq = some spec_203 := rfl
  have hDec124 : Decode.decodeBody spec_124.rawBytes = some ⟨0, [.i32Const 0x06800004, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]⟩ := rfl
  have hDec192 : Decode.decodeBody spec_192.rawBytes = some ⟨7, r2IsDefEqSpineInstrs⟩ := by
    have hEx : ∃ b, Decode.decodeBody spec_192.rawBytes = some b := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ := hEx; rw [decode_r2_is_def_eq_spine hb] at hb; exact hb
  obtain ⟨hDone, hNext⟩ := hStep
  refine ⟨⟨7, r2IsDefEqSpineInstrs⟩, hDec192, ?_⟩
  rintro _ rfl; unfold r2IsDefEqSpineInstrs r2SpinePart1 r2SpinePart2 r2SpinePart3 FuncPost
  simp only [List.cons_append, List.nil_append]
  apply wp_localGet; wasm_norm
  refine wp_call h189 decode_r2_strip_mdata (by rfl) (strip_mdata_nomd_all S.f3.arena (hsp.valid1 0 (Nat.zero_le _)) (hsp.noMd1 0 (Nat.zero_le _)) _ rfl) ?_
  rintro st1 ⟨hstk1, hg1, hm1⟩; rw [hg1, hm1]; refine ⟨[e1At 0], by simp [hstk1, spec_189, takeResults], ?_⟩; apply wp_localSet
  apply wp_localGet; wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  refine wp_call h189 decode_r2_strip_mdata (by rfl) (strip_mdata_nomd_all S.f3.arena (hsp.valid2 0 (Nat.zero_le _)) (hsp.noMd2 0 (Nat.zero_le _)) _ rfl) ?_
  rintro st2 ⟨hstk2, hg2, hm2⟩; rw [hg2, hm2]; refine ⟨[e2At 0], by simp [hstk2, spec_189, takeResults], ?_⟩; apply wp_localSet
  apply wp_localGet; apply wp_localGet; simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  apply wp_i32Eq; apply wp_ifElse_false (by simp [beq_false_of_ne (hsp.ne 0 (by omega)), boolToU32]); apply wp_nil
  apply wp_i32Const; apply wp_localSet; apply wp_block
  let Inv1 : StatePred := fun s => s.globals = g ∧ s.mem = m ∧ s.stack = [] ∧
    s.locals 0 = e1At 0 ∧ s.locals 1 = e2At 0 ∧
    ∃ k < n, s.locals 3 = e1At k ∧ s.locals 4 = e2At k ∧ s.locals 9 = UInt32.ofNat k
  refine wp_loop Inv1 (fun s => n - (s.locals 9).toNat)
    ⟨rfl, rfl, rfl, by simp [setAt, initLocals], by simp [setAt, initLocals], 0, by omega, by simp [setAt], by simp [setAt], by simp [setAt]⟩ ?_
  intro kM s ⟨⟨hgs, hms, hstks, hl0, hl1, k, hkLt, hl3, hl4, hl9⟩, hmeas1⟩
  rcases s with ⟨loc, gs, ms, stks⟩; dsimp only at hgs hms hstks hl0 hl1 hl3 hl4 hl9 hmeas1; subst hgs; subst hms; subst hstks
  have hkLe : k ≤ n := Nat.le_of_lt hkLt
  have hkNat : (UInt32.ofNat k).toNat = k := by change k % 2 ^ 32 = k; exact Nat.mod_eq_of_lt (by omega)
  apply wp_localGet; rw [hl3]
  refine wp_call h123 DeclAlloc.decode_r2_expr_tag (by rfl) (r2_expr_tag_triple allKernelEnv S.f3.arena (hsp.valid1 k hkLe) _ rfl) ?_
  rintro stT1 ⟨hstkT1, hgT1, hmT1⟩; rw [hgT1, hmT1]; refine ⟨[4], by simp [hstkT1, takeResults, hsp.app1 k hkLt], ?_⟩; apply wp_localSet
  apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl4]
  refine wp_call h123 DeclAlloc.decode_r2_expr_tag (by rfl) (r2_expr_tag_triple allKernelEnv S.f3.arena (hsp.valid2 k hkLe) _ rfl) ?_
  rintro stT2 ⟨hstkT2, hgT2, hmT2⟩; rw [hgT2, hmT2]; refine ⟨[4], by simp [hstkT2, takeResults, hsp.app2 k hkLt], ?_⟩; apply wp_localSet
  apply wp_localGet; apply wp_i32Const; apply wp_i32Ne; apply wp_localGet; apply wp_i32Const; apply wp_i32Ne; apply wp_i32Or
  simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  refine wp_brIf (fun h => by simp [boolToU32] at h) (fun _ => ?_)
  apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl3]
  refine wp_call h124 hDec124 (by rfl) (r2_expr_field_triple allKernelEnv S.f3.arena (off := 4) rfl (by decide) (hsp.valid1 k hkLe) _ rfl) ?_
  rintro stA1 ⟨hstkA1, hgA1, hmA1⟩; rw [hgA1, hmA1]; refine ⟨[e1At (k + 1)], by simp [hstkA1, spec_124, takeResults, ← hsp.step1 k hkLt], ?_⟩
  refine wp_call h189 decode_r2_strip_mdata (by rfl) (strip_mdata_nomd_all S.f3.arena (hsp.valid1 (k + 1) (by omega)) (hsp.noMd1 (k + 1) (by omega)) _ rfl) ?_
  rintro stS1 ⟨hstkS1, hgS1, hmS1⟩; rw [hgS1, hmS1]; refine ⟨[e1At (k + 1)], by simp [hstkS1, spec_189, takeResults], ?_⟩; apply wp_localSet
  apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl4]
  refine wp_call h124 hDec124 (by rfl) (r2_expr_field_triple allKernelEnv S.f3.arena (off := 4) rfl (by decide) (hsp.valid2 k hkLe) _ rfl) ?_
  rintro stA2 ⟨hstkA2, hgA2, hmA2⟩; rw [hgA2, hmA2]; refine ⟨[e2At (k + 1)], by simp [hstkA2, spec_124, takeResults, ← hsp.step2 k hkLt], ?_⟩
  refine wp_call h189 decode_r2_strip_mdata (by rfl) (strip_mdata_nomd_all S.f3.arena (hsp.valid2 (k + 1) (by omega)) (hsp.noMd2 (k + 1) (by omega)) _ rfl) ?_
  rintro stS2 ⟨hstkS2, hgS2, hmS2⟩; rw [hgS2, hmS2]; refine ⟨[e2At (k + 1)], by simp [hstkS2, spec_189, takeResults], ?_⟩; apply wp_localSet
  apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl9]; apply wp_i32Const; apply wp_i32Add; apply wp_localSet
  have hkp1 : UInt32.ofNat k + 1 = UInt32.ofNat (k + 1) := by
    apply u32_eq_of_toNat; rw [UInt32.toNat_add, hkNat]; have : (1 : UInt32).toNat = 1 := rfl; rw [this]; rfl
  have hkp1Nat : (UInt32.ofNat (k + 1)).toNat = k + 1 := by change (k + 1) % 2 ^ 32 = k + 1; exact Nat.mod_eq_of_lt (by omega)
  apply wp_localGet; apply wp_localGet; simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  apply wp_i32Eq
  by_cases hNextLt : k + 1 < n
  · refine wp_brIf (fun h => by simp [beq_false_of_ne (hsp.ne (k + 1) hNextLt), boolToU32] at h) (fun _ => ?_)
    apply wp_br
    refine ⟨⟨rfl, rfl, rfl, by simp [setAt, hl0], by simp [setAt, hl1], k + 1, hNextLt,
      by simp [setAt], by simp [setAt], by simp only [setAt, beq_self_eq_true, ↓reduceIte, hkp1]⟩, ?_⟩
    simp only [setAt, beq_self_eq_true, ↓reduceIte, hkp1, hkp1Nat, hl9, hkNat] at hmeas1 ⊢; omega
  · have hEqN : k + 1 = n := by omega
    rw [hEqN, hsp.headEq]
    refine wp_brIf (fun _ => ?_) (fun h => by simp [boolToU32] at h)
    apply wp_localGet; apply wp_localGet; simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    apply wp_i32Ne; apply wp_ifElse_false (by simp [boolToU32]); apply wp_nil
    apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl0]
    refine wp_call h189 decode_r2_strip_mdata (by rfl) (strip_mdata_nomd_all S.f3.arena (hsp.valid1 0 (Nat.zero_le _)) (hsp.noMd1 0 (Nat.zero_le _)) _ rfl) ?_
    rintro st3 ⟨hstk3, hg3, hm3⟩; rw [hg3, hm3]; refine ⟨[e1At 0], by simp [hstk3, spec_189, takeResults], ?_⟩; apply wp_localSet
    apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl1]
    refine wp_call h189 decode_r2_strip_mdata (by rfl) (strip_mdata_nomd_all S.f3.arena (hsp.valid2 0 (Nat.zero_le _)) (hsp.noMd2 0 (Nat.zero_le _)) _ rfl) ?_
    rintro st4 ⟨hstk4, hg4, hm4⟩; rw [hg4, hm4]; refine ⟨[e2At 0], by simp [hstk4, spec_189, takeResults], ?_⟩; apply wp_localSet
    apply wp_block
    let Inv3 : StatePred := fun s => s.stack = [] ∧
      ∃ j ≤ n, s.locals 3 = e1At j ∧ s.locals 4 = e2At j ∧ s.locals 9 = UInt32.ofNat (n - j) ∧ InvK j s.globals s.mem
    refine wp_loop Inv3 (fun s => (s.locals 9).toNat)
      ⟨rfl, 0, Nat.zero_le n, by simp [setAt], by simp [setAt],
        by simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hkp1, hEqN, Nat.sub_zero], hInv0⟩ ?_
    intro k3 s ⟨⟨hstk3, j, hjLe, hj3, hj4, hj9, hInvJ⟩, hmeas3⟩
    rcases s with ⟨loc3, g3, m3, stk3⟩; dsimp only at hstk3 hj3 hj4 hj9 hInvJ hmeas3; subst hstk3
    apply wp_localGet; rw [hj9]; apply wp_i32Eqz
    by_cases hjLt : j < n
    · have hRemNe0 : UInt32.ofNat (n - j) ≠ 0 := fun h0 => by
        have h1 : (UInt32.ofNat (n - j)).toNat = n - j := by change (n - j) % 2 ^ 32 = n - j; exact Nat.mod_eq_of_lt (by omega)
        have h2 := congrArg UInt32.toNat h0; rw [h1] at h2; simp at h2; omega
      refine wp_brIf (fun h => by simp [beq_false_of_ne hRemNe0, boolToU32] at h) (fun _ => ?_)
      obtain ⟨SJ, hMonoJ, hEqArg, hNeArg⟩ := hNext j hjLt g3 m3 hInvJ
      obtain ⟨he1VJ, _⟩ := hMonoJ.1 _ (hsp.valid1 j hjLe)
      obtain ⟨he2VJ, _⟩ := hMonoJ.1 _ (hsp.valid2 j hjLe)
      apply wp_localGet; rw [hj3]
      refine wp_call h125 decode_r2_expr_b (by rfl) (r2_expr_field_triple allKernelEnv SJ.f3.arena (off := 8) rfl (by decide) he1VJ _ rfl) ?_
      rintro stB1 ⟨hstkB1, hgB1, hmB1⟩; rw [hgB1, hmB1]; refine ⟨[m3.read32 (exprAddr (e1At j) + 8)], by simp [hstkB1, spec_125, takeResults], ?_⟩; apply wp_localSet
      apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hj4]
      refine wp_call h125 decode_r2_expr_b (by rfl) (r2_expr_field_triple allKernelEnv SJ.f3.arena (off := 8) rfl (by decide) he2VJ _ rfl) ?_
      rintro stB2 ⟨hstkB2, hgB2, hmB2⟩; rw [hgB2, hmB2]; refine ⟨[m3.read32 (exprAddr (e2At j) + 8)], by simp [hstkB2, spec_125, takeResults], ?_⟩; apply wp_localSet
      apply wp_localGet; apply wp_localGet; simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
      apply wp_i32Ne
      have hSub : UInt32.ofNat (n - j) - 1 = UInt32.ofNat (n - (j + 1)) := by
        apply u32_eq_of_toNat
        have hA : (UInt32.ofNat (n - j)).toNat = n - j := by change (n - j) % 2 ^ 32 = n - j; exact Nat.mod_eq_of_lt (by omega)
        have hB : (UInt32.ofNat (n - (j + 1))).toNat = n - (j + 1) := by change (n - (j + 1)) % 2 ^ 32 = n - (j + 1); exact Nat.mod_eq_of_lt (by omega)
        have h1n : (1 : UInt32).toNat = 1 := rfl
        have hle : (1 : UInt32) ≤ UInt32.ofNat (n - j) := by rw [UInt32.le_iff_toNat_le, hA, h1n]; omega
        rw [UInt32.toNat_sub_of_le _ _ hle, hA, hB, h1n]; omega
      have hStepTail : ∀ {m' g'} (S' : CompleteState m' g' env), ArenaMono S.f3.arena S'.f3.arena →
          m'.read32 (exprAddr (e1At j) + 4) = e1At (j + 1) → m'.read32 (exprAddr (e2At j) + 4) = e2At (j + 1) →
          InvK (j + 1) g' m' →
          WasmWP allKernelEnv
            [.localGet 3, .call FuncId.r2_expr_a, .call FuncId.r2_strip_mdata, .localSet 3,
             .localGet 4, .call FuncId.r2_expr_a, .call FuncId.r2_strip_mdata, .localSet 4,
             .localGet 9, .i32Const 1, .i32Sub, .localSet 9, .br 0]
            ⟨setAt (setAt loc3 7 (m3.read32 (exprAddr (e1At j) + 8))) 8 (m3.read32 (exprAddr (e2At j) + 8)), g', m', []⟩
            (fun c st' => c = .br 0 ∧ Inv3 st' ∧ (st'.locals 9).toNat < k3) := by
        intro m' g' S' hM' hm1' hm2' hInvNext
        obtain ⟨h1V', _⟩ := hM'.1 _ (hsp.valid1 j hjLe); obtain ⟨h2V', _⟩ := hM'.1 _ (hsp.valid2 j hjLe)
        obtain ⟨h1nV', h1nD'⟩ := hM'.1 _ (hsp.valid1 (j + 1) (by omega))
        obtain ⟨h2nV', h2nD'⟩ := hM'.1 _ (hsp.valid2 (j + 1) (by omega))
        apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hj3]
        refine wp_call h124 hDec124 (by rfl) (r2_expr_field_triple allKernelEnv S'.f3.arena (off := 4) rfl (by decide) h1V' _ rfl) ?_
        rintro stF1 ⟨hstkF1, hgF1, hmF1⟩; rw [hgF1, hmF1]; refine ⟨[e1At (j + 1)], by simp [hstkF1, spec_124, takeResults, hm1'], ?_⟩
        refine wp_call h189 decode_r2_strip_mdata (by rfl) (strip_mdata_nomd_all S'.f3.arena h1nV' (by rw [h1nD']; exact hsp.noMd1 (j + 1) (by omega)) _ rfl) ?_
        rintro stM1 ⟨hstkM1, hgM1, hmM1⟩; rw [hgM1, hmM1]; refine ⟨[e1At (j + 1)], by simp [hstkM1, spec_189, takeResults], ?_⟩; apply wp_localSet
        apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hj4]
        refine wp_call h124 hDec124 (by rfl) (r2_expr_field_triple allKernelEnv S'.f3.arena (off := 4) rfl (by decide) h2V' _ rfl) ?_
        rintro stF2 ⟨hstkF2, hgF2, hmF2⟩; rw [hgF2, hmF2]; refine ⟨[e2At (j + 1)], by simp [hstkF2, spec_124, takeResults, hm2'], ?_⟩
        refine wp_call h189 decode_r2_strip_mdata (by rfl) (strip_mdata_nomd_all S'.f3.arena h2nV' (by rw [h2nD']; exact hsp.noMd2 (j + 1) (by omega)) _ rfl) ?_
        rintro stM2 ⟨hstkM2, hgM2, hmM2⟩; rw [hgM2, hmM2]; refine ⟨[e2At (j + 1)], by simp [hstkM2, spec_189, takeResults], ?_⟩; apply wp_localSet
        apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hj9]
        apply wp_i32Const; apply wp_i32Sub; apply wp_localSet; apply wp_br
        have hA : (UInt32.ofNat (n - j)).toNat = n - j := by change (n - j) % 2 ^ 32 = n - j; exact Nat.mod_eq_of_lt (by omega)
        have hB : (UInt32.ofNat (n - (j + 1))).toNat = n - (j + 1) := by change (n - (j + 1)) % 2 ^ 32 = n - (j + 1); exact Nat.mod_eq_of_lt (by omega)
        refine ⟨rfl, ⟨rfl, j + 1, by omega, by simp [setAt], by simp [setAt], by simp only [setAt, beq_self_eq_true, ↓reduceIte, hSub], hInvNext⟩, ?_⟩
        simp only [setAt, beq_self_eq_true, ↓reduceIte, hSub, hB, hj9, hA] at hmeas3 ⊢; omega
      by_cases hArgEq : m3.read32 (exprAddr (e1At j) + 8) = m3.read32 (exprAddr (e2At j) + 8)
      · obtain ⟨hm1, hm2, hInvNext⟩ := hEqArg hArgEq
        apply wp_ifElse_false (by simp [hArgEq, boolToU32]); apply wp_nil
        exact wp_conseq (hStepTail SJ hMonoJ hm1 hm2 hInvNext) (fun c st' h => by rcases h with ⟨rfl, hInv, hlt⟩; exact ⟨hInv, hlt⟩)
      · obtain ⟨bDeq, hDecDeq, hDeqTr⟩ := hNeArg hArgEq
        apply wp_ifElse_true (by simp [bne_iff_ne, hArgEq, boolToU32])
        apply wp_localGet; apply wp_localGet; simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
        refine wp_call h203 hDecDeq (by rfl) (hDeqTr _ rfl) ?_
        rintro stD ⟨hstkD, S', hM', hm1', hm2', hInvNext⟩; refine ⟨[1], by simp [hstkD, spec_203, takeResults], ?_⟩
        apply wp_i32Eqz; apply wp_ifElse_false (by decide); apply wp_nil; apply wp_nil
        exact wp_conseq (hStepTail S' hM' hm1' hm2' hInvNext) (fun c st' h => by rcases h with ⟨rfl, hInv, hlt⟩; exact ⟨hInv, hlt⟩)
    · have hjEq : j = n := by omega
      subst hjEq; simp only [Nat.sub_self]
      obtain ⟨hB2, S2, hMono2⟩ := hDone g3 m3 hInvJ
      refine wp_brIf (fun _ => by apply wp_i32Const; apply wp_nil; exact ⟨Or.inl rfl, rfl, hB2, S2, hMono2⟩)
        (fun h => by simp [boolToU32] at h)

-- =============================================================================
-- 2. Proof-Irrelevance Completeness of `$r2_is_def_eq_core` (`spec_202`, 1,098 B)
-- =============================================================================

set_option maxRecDepth 8192 in
/-- **Real-Bytecode Proof-Irrelevance Completeness of `$r2_is_def_eq_core` (`spec_202`, 1,098 B)**
    on `allKernelEnv` (`is_types = 0`): discharges the `r2_statically_not_proof` → `infer_type_only` →
    `is_prop` → `infer_type_only` → `is_def_eq_types` proof-irrelevance branch under `ArenaBudget` +
    `ArenaMono` + `CompleteState`. -/
theorem r2_is_def_eq_core_proof_irrel_complete_allKernelEnv
    {m g env lRem eRem dRem} (S : CompleteState m g env) {e1 e2 w1 w2 t1 t2 : UInt32}
    (hw1V : S.f3.arena.exprValid w1) (hw2V : S.f3.arena.exprValid w2) (hwNe : w1 ≠ w2)
    (ht1 : m.read32 (exprAddr w1) = t1) (ht2 : m.read32 (exprAddr w2) = t2)
    (hMask0 : (836 : UInt32) &&& (((1 : UInt32) <<< (t1 &&& 31)) ||| ((1 : UInt32) <<< (t2 &&& 31))) = 0)
    (hNotQuick : t1 = t2 → t1 ≠ 0 ∧ t1 ≠ 2 ∧ t1 ≠ 3 ∧ t1 ≠ 6 ∧ t1 ≠ 8 ∧ t1 ≠ 9)
    (hWhnf1 : WasmTriple allKernelEnv (fun st => st = ⟨initLocals [e1], g, m, []⟩) whnfCoreInstrs
      (FuncPost (fun st' => st'.stack = [w1] ∧ st'.globals = g ∧ st'.mem = m)))
    (hWhnf2 : WasmTriple allKernelEnv (fun st => st = ⟨initLocals [e2], g, m, []⟩) whnfCoreInstrs
      (FuncPost (fun st' => st'.stack = [w2] ∧ st'.globals = g ∧ st'.mem = m)))
    (hNotProof0 : ∃ bNP : FuncBody, Decode.decodeBody spec_191.rawBytes = some bNP ∧
      WasmTriple allKernelEnv (fun st => st = ⟨initLocals [w1], g, m, []⟩) bNP.instrs
        (FuncPost (fun st' => st'.stack = [0] ∧ st'.globals = g ∧ st'.mem = m)))
    (hProofIrrel : ∃ bInf : FuncBody, Decode.decodeBody spec_245.rawBytes = some bInf ∧
      WasmTriple allKernelEnv (fun st => st = ⟨initLocals [w1], g, m, []⟩) bInf.instrs
        (FuncPost (fun st1 => ∃ ty1 : UInt32, ty1 ≠ 0 ∧ st1.stack = [ty1] ∧
          ∃ bProp : FuncBody, Decode.decodeBody spec_188.rawBytes = some bProp ∧
          WasmTriple allKernelEnv (fun st => st = ⟨initLocals [ty1], st1.globals, st1.mem, []⟩) bProp.instrs
            (FuncPost (fun stP => ∃ rp : UInt32, rp ≠ 0 ∧ stP.stack = [rp] ∧
              WasmTriple allKernelEnv (fun st => st = ⟨initLocals [w2], stP.globals, stP.mem, []⟩) bInf.instrs
                (FuncPost (fun st2 => ∃ ty2 : UInt32, ty2 ≠ 0 ∧ st2.stack = [ty2] ∧
                  WasmTriple allKernelEnv (fun st => st = ⟨initLocals [ty1, ty2], st2.globals, st2.mem, []⟩)
                    body_is_def_eq_types.instrs
                    (FuncPost (fun stD => stD.stack = [1] ∧ ArenaBudget stD.mem stD.globals lRem eRem dRem ∧
                      ∃ S2 : CompleteState stD.mem stD.globals env, ArenaMono S.f3.arena S2.f3.arena))))))))) :
    WasmTriple allKernelEnv (fun st => st = ⟨initLocals [e1, e2, 0], g, m, []⟩)
      body_r2_is_def_eq_core.instrs
      (FuncPost (fun st' => st'.stack = [1] ∧ ArenaBudget st'.mem st'.globals lRem eRem dRem ∧
        ∃ S2 : CompleteState st'.mem st'.globals env, ArenaMono S.f3.arena S2.f3.arena)) := by
  have h123 : allKernelEnv FuncId.r2_expr_tag = some { numParams := 1, numResults := 1, rawBytes := rawBody_r2_expr_tag } := rfl
  have h184 : allKernelEnv FuncId.whnf_core = some { numParams := 1, numResults := 1, rawBytes := rawBody_whnf_core } := rfl
  have h188 : allKernelEnv FuncId.is_prop = some spec_188 := rfl
  have h191 : allKernelEnv FuncId.r2_statically_not_proof = some spec_191 := rfl
  have h193 : allKernelEnv FuncId.r2_def_eq_leaf = some spec_193 := rfl
  have h204 : allKernelEnv FuncId.is_def_eq_types = some spec_204 := rfl
  have h245 : allKernelEnv FuncId.infer_type_only = some spec_245 := rfl
  have hDec123 : Decode.decodeBody rawBody_r2_expr_tag = some ⟨0, [.i32Const 0x06800000, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]⟩ := rfl
  have hDec204 : Decode.decodeBody spec_204.rawBytes = some body_is_def_eq_types := rfl
  obtain ⟨bNP, hDecNP, hNPTr⟩ := hNotProof0
  obtain ⟨bInf, hDecInf, hInf1Tr⟩ := hProofIrrel
  rintro _ rfl; unfold body_r2_is_def_eq_core FuncPost; dsimp only
  apply wp_localGet; wasm_norm
  refine wp_call h184 decode_whnf_core (by rfl) (hWhnf1 _ rfl) ?_
  rintro stW1 ⟨hstkW1, hgW1, hmW1⟩; rw [hgW1, hmW1]; refine ⟨[w1], by simp [hstkW1, takeResults], ?_⟩
  apply wp_localSet; apply wp_localGet; wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  refine wp_call h184 decode_whnf_core (by rfl) (hWhnf2 _ rfl) ?_
  rintro stW2 ⟨hstkW2, hgW2, hmW2⟩; rw [hgW2, hmW2]; refine ⟨[w2], by simp [hstkW2, takeResults], ?_⟩
  apply wp_localSet; apply wp_localGet; apply wp_localGet; simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  apply wp_i32Eq; apply wp_ifElse_false (by simp [beq_false_of_ne hwNe, boolToU32]); apply wp_nil
  apply wp_localGet; apply wp_localSet; apply wp_localGet; apply wp_localSet
  apply wp_localGet; simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  refine wp_call h123 hDec123 (by rfl) (r2_expr_field_triple allKernelEnv S.f3.arena (off := 0) rfl (by decide) hw1V _ rfl) ?_
  rintro stT1 ⟨hstkT1, hgT1, hmT1⟩; rw [hgT1, hmT1]; refine ⟨[t1], by simp [hstkT1, takeResults, ht1], ?_⟩
  apply wp_localSet; apply wp_localGet; simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  refine wp_call h123 hDec123 (by rfl) (r2_expr_field_triple allKernelEnv S.f3.arena (off := 0) rfl (by decide) hw2V _ rfl) ?_
  rintro stT2 ⟨hstkT2, hgT2, hmT2⟩; rw [hgT2, hmT2]; refine ⟨[t2], by simp [hstkT2, takeResults, ht2], ?_⟩
  apply wp_localSet
  have hAfterTagEq : ∀ (locP : Nat → UInt32),
      locP 2 = 0 → locP 5 = w1 → locP 6 = w2 → locP 7 = t1 → locP 8 = t2 →
      WasmWP allKernelEnv (body_r2_is_def_eq_core.instrs.drop 24) ⟨locP, g, m, []⟩
        (fun c st' => (c = .normal ∨ c = .ret) ∧ st'.stack = [1] ∧ ArenaBudget st'.mem st'.globals lRem eRem dRem ∧
          ∃ S2 : CompleteState st'.mem st'.globals env, ArenaMono S.f3.arena S2.f3.arena) := by
    intro locP hp2 hp5 hp6 hp7 hp8
    unfold body_r2_is_def_eq_core; dsimp only [List.drop]
    apply wp_localGet; rw [hp2]; apply wp_i32Eqz
    apply wp_i32Const; apply wp_i32Const; apply wp_localGet; rw [hp7]; apply wp_i32Shl
    apply wp_i32Const; apply wp_localGet; rw [hp8]; apply wp_i32Shl; apply wp_i32Or; apply wp_i32And; apply wp_i32Eqz
    apply wp_localGet; rw [hp5]
    refine wp_call h191 hDecNP (by rfl) (hNPTr _ rfl) ?_
    rintro stNP ⟨hstkNP, hgNP, hmNP⟩; rw [hgNP, hmNP]; refine ⟨[0], by simp [hstkNP, spec_191, takeResults], ?_⟩
    apply wp_i32Eqz; apply wp_i32And; apply wp_i32And
    rw [hMask0]; apply wp_ifElse_true (by decide)
    apply wp_localGet; rw [hp5]
    refine wp_call h245 hDecInf (by rfl) (hInf1Tr _ rfl) ?_
    rintro st1 ⟨ty1, hty1, hstk1, bProp, hDecProp, hPropTr⟩; refine ⟨[ty1], by simp [hstk1, spec_245, takeResults], ?_⟩
    apply wp_localSet; apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
    apply wp_ifElse_true (by simp [bne_iff_ne, hty1])
    apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
    refine wp_call h188 hDecProp (by rfl) (hPropTr _ rfl) ?_
    rintro stP ⟨rp, hrp, hstkP, hInf2Tr⟩; refine ⟨[rp], by simp [hstkP, spec_188, takeResults], ?_⟩
    apply wp_ifElse_true (by simp [bne_iff_ne, hrp])
    apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hp6]
    refine wp_call h245 hDecInf (by rfl) (hInf2Tr _ rfl) ?_
    rintro st2 ⟨ty2, hty2, hstk2, hDeqTr⟩; refine ⟨[ty2], by simp [hstk2, spec_245, takeResults], ?_⟩
    apply wp_localSet; apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
    apply wp_ifElse_true (by simp [bne_iff_ne, hty2])
    apply wp_localGet; apply wp_localGet; simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    refine wp_call h204 hDec204 (by rfl) (hDeqTr _ rfl) ?_
    rintro stD ⟨hstkD, hB2, S2, hMono2⟩; refine ⟨[1], by simp [hstkD, spec_204, takeResults], ?_⟩
    apply wp_ret; exact ⟨Or.inr trivial, rfl, hB2, S2, hMono2⟩
  apply wp_localGet; apply wp_localGet; simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  apply wp_i32Eq
  by_cases hteq : t1 = t2
  · obtain ⟨h0, h2, h3, h6, h8, h9⟩ := hNotQuick hteq
    subst hteq
    apply wp_ifElse_true (by simp [boolToU32])
    apply wp_localGet; apply wp_localGet; apply wp_localGet; simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨bL, hDecL, hLeafTr⟩ := r2_def_eq_leaf_nonleaf_allKernelEnv (m := m) (g := g) w1 w2 t1 h0 h2 h8 h9
    refine wp_call h193 hDecL (by rfl) (hLeafTr _ rfl) ?_
    rintro stL ⟨hstkL, hgL, hmL⟩; rw [hgL, hmL]; refine ⟨[0xFFFFFFFF], by simp [hstkL, spec_193, takeResults], ?_⟩
    apply wp_localSet; apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]; apply wp_i32Const; apply wp_i32GeS
    apply wp_ifElse_false (by decide); apply wp_nil
    apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; apply wp_i32Const; apply wp_i32Eq
    apply wp_ifElse_false (by simp [beq_false_of_ne h6, boolToU32]); apply wp_nil
    apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; apply wp_i32Const; apply wp_i32Eq
    apply wp_ifElse_false (by simp [beq_false_of_ne h3, boolToU32]); apply wp_nil; apply wp_nil
    exact hAfterTagEq _ (by simp [setAt, initLocals]) (by simp [setAt]) (by simp [setAt]) (by simp [setAt]) (by simp [setAt])
  · apply wp_ifElse_false (by simp [beq_false_of_ne hteq, boolToU32]); apply wp_nil
    exact hAfterTagEq _ (by simp [setAt, initLocals]) (by simp [setAt]) (by simp [setAt]) (by simp [setAt]) (by simp [setAt])

end Proofs.Completeness
