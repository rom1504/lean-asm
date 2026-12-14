import Proofs.Completeness.DefEqDeltaHeightTail

/-!
  `Proofs.Completeness.DefEqDeltaHeightComplete` — Wave 29 Real-Bytecode Delta-Height Unfolding
  Completeness of `$r2_is_def_eq_core` (`spec_202`, 1,098 B) on `Generated.All.allKernelEnv`
  under size-indexed `ArenaBudget` + `ArenaMono` + `CompleteState`.

  Covers arbitrary `n ≥ 1` delta-height unfolding steps via `wp_loop`, handling all 3 branches:
  LHS-only (`d1 ≠ 0, d2 = 0`), RHS-only (`d1 = 0, d2 ≠ 0`), and both-def height comparison
  (`d1 ≠ 0, d2 ≠ 0, d1 ≠ d2` with `h1 > h2`, `h2 > h1`, and `h1 = h2`).
-/

namespace Proofs.Completeness

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated.Vertical Generated.All Generated.Decoded
open Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf Proofs.VerticalMid
open VerticalSoundness Proofs.VerticalF2 VerticalSoundnessF2
open Proofs.VerticalF3 VerticalSoundnessF3 Proofs.DeclAlloc Proofs.ArenaAlloc
open Proofs.InitValid Proofs.WhnfDefEqSound

set_option maxRecDepth 8192 in
private theorem delta_height_nat_and_tail_wp {env : VEnv} {gK : Nat → UInt32} {mK : ByteMem}
    (AK : ArenaValid mK gK env []) {loc : Nat → UInt32} {d1 d2 g37 : UInt32} {k n kM : Nat}
    {InvK : Nat → UInt32 → UInt32 → (Nat → UInt32) → ByteMem → Prop}
    {Post : Control → ByteState → Prop}
    (hkLt : k < n) (hnLt : n < 2 ^ 30) (hnBnd : n ≤ 4 ∨ 3 < g37.toNat) (hg37 : gK 37 = g37)
    (hkM : n - k = kM) (hl11 : loc 11 = d1) (hl12 : loc 12 = d2) (hl16 : loc 16 = UInt32.ofNat k)
    (hu1V : AK.exprValid (loc 3)) (hu2V : AK.exprValid (loc 4))
    (hu1Ne8 : mK.read32 (exprAddr (loc 3)) ≠ 8) (hu2Ne8 : mK.read32 (exprAddr (loc 4)) ≠ 8)
    (hd1Lt : d1.toNat < declMaxEntries) (hd2Lt : d2.toNat < declMaxEntries)
    (hMatch : ∃ bM : FuncBody, Decode.decodeBody spec_164.rawBytes = some bM ∧
      (∃ r1 : UInt32, WasmTriple allKernelEnv (fun st => st = ⟨initLocals [mK.read32 ((0x32800004 : UInt32) + (d1 <<< 6))], gK, mK, []⟩) bM.instrs
        (FuncPost (fun st' => st'.stack = [r1] ∧ st'.globals = gK ∧ st'.mem = mK))) ∧
      (∃ r2 : UInt32, WasmTriple allKernelEnv (fun st => st = ⟨initLocals [mK.read32 ((0x32800004 : UInt32) + (d2 <<< 6))], gK, mK, []⟩) bM.instrs
        (FuncPost (fun st' => st'.stack = [r2] ∧ st'.globals = gK ∧ st'.mem = mK))))
    (hCases : DeltaHeightBranch (loc 3) (loc 4) d1 d2 gK mK k InvK)
    (hPost : ∀ s : ByteState, s.stack = [] → InvK (k + 1) (s.locals 3) (s.locals 4) s.globals s.mem →
      s.locals 16 = UInt32.ofNat (k + 1) → n - (s.locals 16).toNat < kM → Post (.br 0) s) :
    WasmWP allKernelEnv deltaHeightNatAndTail ⟨loc, gK, mK, []⟩ Post := by
  have h123 : allKernelEnv FuncId.r2_expr_tag = some { numParams := 1, numResults := 1, rawBytes := rawBody_r2_expr_tag } := rfl
  have h164 : allKernelEnv FuncId.red_match_nat_op = some spec_164 := rfl
  have hDec123 : Decode.decodeBody rawBody_r2_expr_tag = some ⟨0, [.i32Const 0x06800000, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]⟩ := rfl
  have h6s : (6 : UInt32) &&& 31 = 6 := by decide
  have hdm : declMaxEntries = 524287 := rfl
  have hms : Kernel.memSizeBytes = 2147483648 := rfl
  have hszK := AK.mem_size
  have hkNat : (UInt32.ofNat k).toNat = k := by change k % 2 ^ 32 = k; exact Nat.mod_eq_of_lt (by omega)
  have hkp1 : UInt32.ofNat k + 1 = UInt32.ofNat (k + 1) := by
    apply u32_eq_of_toNat; rw [UInt32.toNat_add, hkNat]; have : (1 : UInt32).toNat = 1 := rfl; rw [this]; rfl
  have hAddrBnd : ∀ d : UInt32, d.toNat < declMaxEntries → ((0x32800004 : UInt32) + (d <<< 6)).toNat + 4 ≤ mK.sizeBytes := by
    intro d hd; rw [UInt32.toNat_add, UInt32.toNat_shiftLeft]
    have h6m : (6 : UInt32).toNat % 32 = 6 := by decide
    have h32 : (0x32800004 : UInt32).toNat = 0x32800004 := by decide
    rw [h6m, h32, Nat.shiftLeft_eq]; simp only [Nat.pow_succ, Nat.pow_zero]; omega
  obtain ⟨bM, hDecM, ⟨r1, hM1⟩, ⟨r2, hM2⟩⟩ := hMatch
  unfold deltaHeightNatAndTail; simp only [List.cons_append, List.nil_append]
  apply wp_globalGet; apply wp_i32Const; apply wp_i32LeU
  apply wp_localGet; rw [hl16]; apply wp_i32Const; apply wp_i32Eq
  apply wp_localGet; rw [hl16]; apply wp_i32Eqz; apply wp_localGet
  refine wp_call h123 hDec123 (by rfl) (r2_expr_field_triple allKernelEnv AK (off := 0) rfl (by decide) hu1V _ rfl) ?_
  rintro stT3 ⟨hstkT3, hgT3, hmT3⟩; rw [hgT3, hmT3]; refine ⟨[mK.read32 (exprAddr (loc 3))], by simp [hstkT3, takeResults], ?_⟩
  apply wp_i32Const; apply wp_i32Eq; apply wp_localGet
  refine wp_call h123 hDec123 (by rfl) (r2_expr_field_triple allKernelEnv AK (off := 0) rfl (by decide) hu2V _ rfl) ?_
  rintro stT4 ⟨hstkT4, hgT4, hmT4⟩; rw [hgT4, hmT4]; refine ⟨[mK.read32 (exprAddr (loc 4))], by simp [hstkT4, takeResults], ?_⟩
  apply wp_i32Const; apply wp_i32Eq; apply wp_i32Or
  apply wp_localGet; rw [hl11]; apply wp_i32Eqz; apply wp_i32Const; apply wp_localGet; rw [hl11]; apply wp_i32Const; apply wp_i32Shl; apply wp_i32Add
  rw [h6s]; apply wp_i32Load0 (hAddrBnd d1 hd1Lt)
  refine wp_call h164 hDecM (by rfl) (hM1 _ rfl) ?_
  rintro stM1 ⟨hstkM1, hgM1, hmM1⟩; rw [hgM1, hmM1]; refine ⟨[r1], by simp [hstkM1, spec_164, takeResults], ?_⟩
  apply wp_i32Eqz; apply wp_i32Or
  apply wp_localGet; rw [hl12]; apply wp_i32Eqz; apply wp_i32Const; apply wp_localGet; rw [hl12]; apply wp_i32Const; apply wp_i32Shl; apply wp_i32Add
  rw [h6s]; apply wp_i32Load0 (hAddrBnd d2 hd2Lt)
  refine wp_call h164 hDecM (by rfl) (hM2 _ rfl) ?_
  rintro stM2 ⟨hstkM2, hgM2, hmM2⟩; rw [hgM2, hmM2]; refine ⟨[r2], by simp [hstkM2, spec_164, takeResults], ?_⟩
  apply wp_i32Eqz; apply wp_i32Or; apply wp_i32And; apply wp_i32And; apply wp_i32And; apply wp_i32Or; apply wp_i32And
  have hNatF : ((boolToU32 (decide (gK 37 ≤ 3)) &&&
      (boolToU32 (UInt32.ofNat k == 4) |||
       (boolToU32 (UInt32.ofNat k == 0) &&&
        ((boolToU32 (mK.read32 (exprAddr (loc 3)) == 8) ||| boolToU32 (mK.read32 (exprAddr (loc 4)) == 8)) &&&
         ((boolToU32 (d1 == 0) ||| boolToU32 (r1 == 0)) &&& (boolToU32 (d2 == 0) ||| boolToU32 (r2 == 0))))))) != 0) = false := by
    have h8a : (mK.read32 (exprAddr (loc 3)) == 8) = false := beq_false_of_ne hu1Ne8
    have h8b : (mK.read32 (exprAddr (loc 4)) == 8) = false := beq_false_of_ne hu2Ne8
    rw [h8a, h8b]
    rcases hnBnd with hn4 | hg37Gt
    · have hkNe4 : (UInt32.ofNat k == 4) = false := beq_false_of_ne (fun h => by
        have := congrArg UInt32.toNat h; rw [hkNat] at this; have h4 : (4 : UInt32).toNat = 4 := rfl; rw [h4] at this; omega)
      rw [hkNe4]; simp [boolToU32]
    · have hleF : ¬(gK 37 ≤ 3) := by rw [UInt32.le_iff_toNat_le, hg37]; have : (3 : UInt32).toNat = 3 := rfl; omega
      simp [hleF, boolToU32]
  apply wp_ifElse_false hNatF
  apply wp_localGet; rw [hl16]; apply wp_i32Const; apply wp_i32Add; apply wp_localSet; apply wp_nil
  exact delta_height_unfold_tail_wp (d1 := d1) (d2 := d2) hkLt hnLt hkM
    (by simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl11])
    (by simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl12])
    (by simp only [setAt, beq_self_eq_true, ↓reduceIte, hkp1]) hPost
    (by simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; exact hCases)

set_option maxRecDepth 8192 in
/-- **Real-Bytecode Delta-Height Unfolding Completeness of `$r2_is_def_eq_core` (`spec_202`, 1,098 B)**
    on `allKernelEnv` for arbitrary `n ≥ 1` delta-height steps (`n ≤ 4 ∨ 3 < (g 37).toNat`)
    under `ArenaBudget` + `ArenaMono` + `CompleteState`. -/
theorem r2_is_def_eq_core_delta_height_complete_allKernelEnv
    {m g env lRem eRem dRem n} (S : CompleteState m g env) {e1 e2 w1 w2 t1 t2 : UInt32}
    (hw1V : S.f3.arena.exprValid w1) (hw2V : S.f3.arena.exprValid w2) (hwNe : w1 ≠ w2)
    (ht1 : m.read32 (exprAddr w1) = t1) (ht2 : m.read32 (exprAddr w2) = t2)
    (hNotQuick : t1 = t2 → t1 ≠ 0 ∧ t1 ≠ 2 ∧ t1 ≠ 3 ∧ t1 ≠ 6 ∧ t1 ≠ 8 ∧ t1 ≠ 9)
    (hWhnf1 : WasmTriple allKernelEnv (fun st => st = ⟨initLocals [e1], g, m, []⟩) whnfCoreInstrs
      (FuncPost (fun st' => st'.stack = [w1] ∧ st'.globals = g ∧ st'.mem = m)))
    (hWhnf2 : WasmTriple allKernelEnv (fun st => st = ⟨initLocals [e2], g, m, []⟩) whnfCoreInstrs
      (FuncPost (fun st' => st'.stack = [w2] ∧ st'.globals = g ∧ st'.mem = m)))
    (hNotProof : ∃ bNP : FuncBody, Decode.decodeBody spec_191.rawBytes = some bNP ∧
      ∃ rNP : UInt32, WasmTriple allKernelEnv (fun st => st = ⟨initLocals [w1], g, m, []⟩) bNP.instrs
        (FuncPost (fun st' => st'.stack = [rNP] ∧ st'.globals = g ∧ st'.mem = m)))
    (hnPos : 1 ≤ n) (hnLt : n < 2 ^ 30) (hnBnd : n ≤ 4 ∨ 3 < (g 37).toNat)
    (InvK : Nat → UInt32 → UInt32 → (Nat → UInt32) → ByteMem → Prop)
    (hInv0 : InvK 0 w1 w2 g m)
    (hStep : DeltaHeightStep (env := env) (g 37) n InvK)
    (hDone : ∀ u1 u2 gF mF, InvK n u1 u2 gF mF → u1 = u2 ∧
      ArenaBudget mF gF lRem eRem dRem ∧ ∃ S2 : CompleteState mF gF env, ArenaMono S.f3.arena S2.f3.arena) :
    WasmTriple allKernelEnv (fun st => st = ⟨initLocals [e1, e2, 1], g, m, []⟩)
      body_r2_is_def_eq_core.instrs
      (FuncPost (fun st' => st'.stack = [1] ∧ ArenaBudget st'.mem st'.globals lRem eRem dRem ∧
        ∃ S2 : CompleteState st'.mem st'.globals env, ArenaMono S.f3.arena S2.f3.arena)) := by
  have h123 : allKernelEnv FuncId.r2_expr_tag = some { numParams := 1, numResults := 1, rawBytes := rawBody_r2_expr_tag } := rfl
  have h141 : allKernelEnv FuncId.r2_decl_hints = some spec_141 := rfl
  have h184 : allKernelEnv FuncId.whnf_core = some { numParams := 1, numResults := 1, rawBytes := rawBody_whnf_core } := rfl
  have h185 : allKernelEnv FuncId.r2_get_def_decl = some spec_185 := rfl
  have h191 : allKernelEnv FuncId.r2_statically_not_proof = some spec_191 := rfl
  have h193 : allKernelEnv FuncId.r2_def_eq_leaf = some spec_193 := rfl
  have hDec123 : Decode.decodeBody rawBody_r2_expr_tag = some ⟨0, [.i32Const 0x06800000, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]⟩ := rfl
  obtain ⟨bNP, hDecNP, rNP, hNPTr⟩ := hNotProof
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
      locP 2 = 1 → locP 3 = w1 → locP 4 = w2 → locP 5 = w1 → locP 16 = 0 →
      WasmWP allKernelEnv (body_r2_is_def_eq_core.instrs.drop 24) ⟨locP, g, m, []⟩
        (fun c st' => (c = .normal ∨ c = .ret) ∧ st'.stack = [1] ∧ ArenaBudget st'.mem st'.globals lRem eRem dRem ∧
          ∃ S2 : CompleteState st'.mem st'.globals env, ArenaMono S.f3.arena S2.f3.arena) := by
    intro locP hp2 hp3 hp4 hp5 hp16
    unfold body_r2_is_def_eq_core; dsimp only [List.drop]
    apply wp_localGet; rw [hp2]; apply wp_i32Eqz
    apply wp_i32Const; apply wp_i32Const; apply wp_localGet; apply wp_i32Shl
    apply wp_i32Const; apply wp_localGet; apply wp_i32Shl; apply wp_i32Or; apply wp_i32And; apply wp_i32Eqz
    apply wp_localGet; rw [hp5]
    refine wp_call h191 hDecNP (by rfl) (hNPTr _ rfl) ?_
    rintro stNP ⟨hstkNP, hgNP, hmNP⟩; rw [hgNP, hmNP]; refine ⟨[rNP], by simp [hstkNP, spec_191, takeResults], ?_⟩
    apply wp_i32Eqz; apply wp_i32And; apply wp_i32And
    have h0And : ∀ x : UInt32, ((boolToU32 (1 == 0) &&& x) != 0) = false := fun x => by
      have : boolToU32 (1 == 0) = 0 := by decide
      rw [this]; simp
    apply wp_ifElse_false (h0And _); apply wp_nil
    apply wp_block
    let Inv : StatePred := fun s => s.stack = [] ∧
      ∃ k ≤ n, InvK k (s.locals 3) (s.locals 4) s.globals s.mem ∧ s.locals 16 = UInt32.ofNat k
    refine wp_loop Inv (fun s => n - (s.locals 16).toNat)
      ⟨rfl, 0, Nat.zero_le n, by dsimp only; rw [hp3, hp4]; exact hInv0, hp16⟩ ?_
    intro kM s ⟨⟨hstkS, k, hkLe, hInvK, hl16⟩, hmeas⟩
    rcases s with ⟨loc, gK, mK, stkS⟩; dsimp only at hstkS hInvK hl16 hmeas; subst hstkS
    apply wp_localGet; apply wp_localGet; apply wp_i32Eq
    by_cases hkLt : k < n
    · obtain ⟨huNe, hg37, AK, hu1V, hu2V, hu1Ne8, hu2Ne8, bD, hDecD, d1, d2, hd1Lt, hd2Lt, hD1, hD2, hMatch, hCases⟩ :=
        hStep k hkLt (loc 3) (loc 4) gK mK hInvK
      have hkNat : (UInt32.ofNat k).toNat = k := by change k % 2 ^ 32 = k; exact Nat.mod_eq_of_lt (by omega)
      apply wp_ifElse_false (by simp [beq_false_of_ne huNe, boolToU32]); apply wp_nil
      apply wp_localGet
      refine wp_call h185 hDecD (by rfl) (hD1 _ rfl) ?_
      rintro stD1 ⟨hstkD1, hgD1, hmD1⟩; rw [hgD1, hmD1]; refine ⟨[d1], by simp [hstkD1, spec_185, takeResults], ?_⟩; apply wp_localSet
      apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
      refine wp_call h185 hDecD (by rfl) (hD2 _ rfl) ?_
      rintro stD2 ⟨hstkD2, hgD2, hmD2⟩; rw [hgD2, hmD2]; refine ⟨[d2], by simp [hstkD2, spec_185, takeResults], ?_⟩; apply wp_localSet
      have hBoth0F : ((boolToU32 (d1 == 0) &&& boolToU32 (d2 == 0)) != 0) = false := by
        rcases hCases with ⟨h1, _, _⟩ | ⟨_, h2, _⟩ | ⟨h1, _, _⟩
        · simp [beq_false_of_ne h1, boolToU32]
        · simp [beq_false_of_ne h2, boolToU32]
        · simp [beq_false_of_ne h1, boolToU32]
      apply wp_localGet; apply wp_i32Eqz; apply wp_localGet; apply wp_i32Eqz; apply wp_i32And
      simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
      apply wp_ifElse_false hBoth0F; apply wp_nil
      have hTail := delta_height_nat_and_tail_wp AK hkLt hnLt hnBnd hg37 (by rw [hl16, hkNat] at hmeas; exact hmeas)
        (loc := setAt (setAt loc 11 d1) 12 d2) (by simp [setAt]) (by simp [setAt]) (by simp [setAt, hl16])
        (by simp [setAt]; exact hu1V) (by simp [setAt]; exact hu2V)
        (by simp [setAt]; exact hu1Ne8) (by simp [setAt]; exact hu2Ne8) hd1Lt hd2Lt hMatch
        (by simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; exact hCases)
        (Post := fun c st' => c = Control.br 0 ∧ Inv st' ∧ n - (st'.locals 16).toNat < kM)
        (fun s hs hI h16 hlt => ⟨rfl, ⟨hs, k + 1, by omega, hI, h16⟩, hlt⟩)
      apply wp_localGet; apply wp_i32Const; apply wp_i32Ne; apply wp_localGet; apply wp_i32Const; apply wp_i32Ne; apply wp_i32And
      simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
      rcases hCases with ⟨_, hd2Eq0, _⟩ | ⟨hd1Eq0, _, _⟩ | ⟨hd1Ne0, hd2Ne0, hdNe, bH, hDecH, h1, h2, hH1, hH2, _⟩
      · subst hd2Eq0; apply wp_ifElse_false (by simp [boolToU32]); apply wp_nil
        exact wp_conseq hTail (fun c st' h => by rcases h with ⟨rfl, hI, hlt⟩; exact ⟨hI, hlt⟩)
      · subst hd1Eq0; apply wp_ifElse_false (by simp [boolToU32]); apply wp_nil
        exact wp_conseq hTail (fun c st' h => by rcases h with ⟨rfl, hI, hlt⟩; exact ⟨hI, hlt⟩)
      · apply wp_ifElse_true (by simp [bne_iff_ne, hd1Ne0, hd2Ne0, boolToU32])
        apply wp_localGet; apply wp_localGet; apply wp_i32Eq
        apply wp_localGet; simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
        refine wp_call h141 hDecH (by rfl) (hH1 _ rfl) ?_
        rintro stH0 ⟨hstkH0, hgH0, hmH0⟩; rw [hgH0, hmH0]; refine ⟨[h1], by simp [hstkH0, spec_141, takeResults], ?_⟩
        apply wp_i32Const; apply wp_i32Ne; apply wp_i32And
        apply wp_ifElse_false (by simp [beq_false_of_ne hdNe, boolToU32]); apply wp_nil; apply wp_nil
        exact wp_conseq hTail (fun c st' h => by rcases h with ⟨rfl, hI, hlt⟩; exact ⟨hI, hlt⟩)
    · have hkEq : k = n := by omega
      subst hkEq
      obtain ⟨hEq, hB2, S2, hMono2⟩ := hDone (loc 3) (loc 4) gK mK hInvK
      rw [hEq]; apply wp_ifElse_true (by simp [boolToU32]); apply wp_i32Const; apply wp_ret
      exact ⟨Or.inr rfl, rfl, hB2, S2, hMono2⟩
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
    exact hAfterTagEq _ (by simp [setAt, initLocals]) (by simp [setAt]) (by simp [setAt]) (by simp [setAt]) (by simp [setAt, initLocals])
  · apply wp_ifElse_false (by simp [beq_false_of_ne hteq, boolToU32]); apply wp_nil
    exact hAfterTagEq _ (by simp [setAt, initLocals]) (by simp [setAt]) (by simp [setAt]) (by simp [setAt]) (by simp [setAt, initLocals])

end Proofs.Completeness
