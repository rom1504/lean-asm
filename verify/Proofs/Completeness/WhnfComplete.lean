import Proofs.Completeness.DefEqComplete
import Proofs.WhnfDefEqSound.WhnfBeta
import Proofs.KernelWitness.WitnessAsts

/-!
  `Proofs.Completeness.WhnfComplete` — Real-Bytecode `$whnf` (`spec_187`), `$whnf_core`
  (`spec_184`), and `$whnf_eval` (`spec_183`, 2,798 bytes) Completeness on
  `Generated.All.allKernelEnv` under `ArenaBudget` + `ArenaMono` + `CompleteState`.

  Discharges (ZERO custom axioms, ZERO synthetic stubs):
  1. Already-WHNF fast-path normal forms (`Sort`, `Lam`, `ForallE`, `BVar`, `LitNat`, `LitStr`)
     for BOTH `$whnf_core` (`spec_184`) and `$whnf` (`spec_187`) — zero writes, zero contracts.
  2. Already-WHNF `FVar` (`tag = 1`, empty `lctx`) in `$whnf_core` (`spec_184`) — zero writes, zero contracts.
  3. Already-WHNF non-unfoldable `Const` (`tag = 3`) in `$whnf_core` (`spec_184`) — zero allocations.
  4. Beta-reduction (`App (Lam nm dom bd bi) arg`), MData stripping, and LetE Zeta reduction
     in `$whnf_core` (`spec_184`) — zero callee contracts, preserving `ArenaBudget` + `ArenaMono`!
-/

namespace Proofs.Completeness

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated.Vertical Generated.All
open Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf Proofs.VerticalMid
open VerticalSoundness Proofs.VerticalF2 VerticalSoundnessF2
open Proofs.VerticalF3 VerticalSoundnessF3 Proofs.DeclAlloc Proofs.ArenaAlloc
open Proofs.InitValid Proofs.WhnfDefEqSound

-- 1. Zero-Axiom `WhnfCoreEnv` Instance on `allKernelEnv`

set_option maxRecDepth 8192 in
theorem whnfCoreEnv_allKernelEnv : WhnfCoreEnv allKernelEnv :=
  { h5 := rfl, h84 := rfl, h123 := rfl, h124 := rfl, h125 := rfl, h126 := rfl,
    h127 := rfl, h149 := rfl, h152 := rfl, h183 := rfl }

-- 2. Already-WHNF Fast-Path Normal Forms (`Sort`, `Lam`, `ForallE`, `BVar`, `LitNat`, `LitStr`)

set_option maxRecDepth 8192 in
/-- **Real-Bytecode `$whnf_core` (`spec_184`) Fast-Path Completeness** on `allKernelEnv`:
    for any `WhnfFastPath` term (`Sort`, `Lam`, `ForallE`, `BVar`, `LitNat`, `LitStr`),
    returns `[e]` with zero writes, zero allocations, and zero callee contracts. -/
theorem whnf_core_fast_complete_allKernelEnv
    {m g env lRem eRem dRem} (S : CompleteState m g env) (B : ArenaBudget m g lRem eRem dRem)
    {e : UInt32} (heV : S.f3.arena.exprValid e) (hfast : WhnfFastPath (S.f3.arena.denoteExpr e)) :
    WasmTriple allKernelEnv (fun st => st = ⟨initLocals [e], g, m, []⟩) whnfCoreInstrs
      (FuncPost (fun st' => st'.stack = [e] ∧ ArenaBudget st'.mem st'.globals lRem eRem dRem ∧
        ∃ S1 : CompleteState st'.mem st'.globals env, ArenaMono S.f3.arena S1.f3.arena ∧
          S1.f3.arena.exprValid e ∧ Spec.IsDefEq env [] (S.f3.arena.denoteExpr e) (S1.f3.arena.denoteExpr e))) := by
  have h123 : allKernelEnv 123 = some { numParams := 1, numResults := 1, rawBytes := rawBody_r2_expr_tag } := rfl
  have h183 : allKernelEnv FuncId.whnf_eval = some { numParams := 2, numResults := 1, rawBytes := rawBody_whnf_eval } := rfl
  rintro _ rfl; unfold whnfCoreInstrs FuncPost; apply wp_localGet; wasm_norm; apply wp_i32Const
  refine wp_call h183 Proofs.KernelWitness.dec_183 (by rfl)
    (whnf_eval_fast_triple (allowDelta := 0) h123 S.f3.arena heV hfast Proofs.KernelWitness.dec_183 _ rfl) ?_
  rintro st1 ⟨hstk1, hg1, hm1⟩; rw [hg1, hm1]; refine ⟨[e], by simp [hstk1, takeResults], ?_⟩
  apply wp_nil; exact ⟨Or.inl rfl, rfl, B, S, ArenaMono.refl S.f3.arena, heV, Spec.IsDefEq.refl _⟩

set_option maxRecDepth 8192 in
/-- **Real-Bytecode `$whnf` (`spec_187`) Fast-Path Completeness** on `allKernelEnv`:
    for any `WhnfFastPath` term (`Sort`, `Lam`, `ForallE`, `BVar`, `LitNat`, `LitStr`),
    returns `[e]` with zero writes, zero allocations, and zero callee contracts. -/
theorem whnf_fast_complete_allKernelEnv
    {m g env lRem eRem dRem} (S : CompleteState m g env) (B : ArenaBudget m g lRem eRem dRem)
    {e : UInt32} (heV : S.f3.arena.exprValid e) (hfast : WhnfFastPath (S.f3.arena.denoteExpr e)) :
    WasmTriple allKernelEnv (fun st => st = ⟨initLocals [e], g, m, []⟩) Proofs.WhnfDefEqSound.whnfInstrs
      (FuncPost (fun st' => st'.stack = [e] ∧ ArenaBudget st'.mem st'.globals lRem eRem dRem ∧
        ∃ S1 : CompleteState st'.mem st'.globals env, ArenaMono S.f3.arena S1.f3.arena ∧
          S1.f3.arena.exprValid e ∧ Spec.IsDefEq env [] (S.f3.arena.denoteExpr e) (S1.f3.arena.denoteExpr e))) := by
  have h123 : allKernelEnv 123 = some { numParams := 1, numResults := 1, rawBytes := rawBody_r2_expr_tag } := rfl
  have h183 : allKernelEnv FuncId.whnf_eval = some { numParams := 2, numResults := 1, rawBytes := rawBody_whnf_eval } := rfl
  rintro _ rfl; unfold Proofs.WhnfDefEqSound.whnfInstrs FuncPost; apply wp_localGet; wasm_norm; apply wp_i32Const
  refine wp_call h183 Proofs.KernelWitness.dec_183 (by rfl)
    (whnf_eval_fast_triple (allowDelta := 1) h123 S.f3.arena heV hfast Proofs.KernelWitness.dec_183 _ rfl) ?_
  rintro st1 ⟨hstk1, hg1, hm1⟩; rw [hg1, hm1]; refine ⟨[e], by simp [hstk1, takeResults], ?_⟩
  apply wp_nil; exact ⟨Or.inl rfl, rfl, B, S, ArenaMono.refl S.f3.arena, heV, Spec.IsDefEq.refl _⟩

-- 3. Already-WHNF `FVar` (`tag = 1`, empty `lctx`) & Non-Unfoldable `Const` (`tag = 3`)

set_option maxRecDepth 8192 in
/-- **Zero-Contract Real-Bytecode `$whnf_eval(e, 0)` on `FVar` (`tag = 1`, empty `lctx`)**:
    directly on 2,798-byte `rawBody_whnf_eval`, returns `[e]` with zero writes and zero contracts. -/
theorem whnf_eval_fvar_empty_triple
    {m g env} (A : ArenaValid m g env []) {e : UInt32} (heV : A.exprValid e)
    (htag : m.read32 (exprAddr e) = 1) (hg6 : g 6 = 0)
    {body : FuncBody} (hdec : Decode.decodeBody rawBody_whnf_eval = some body) :
    WasmTriple allKernelEnv (fun st => st = ⟨initLocals [e, 0], g, m, []⟩) body.instrs
      (FuncPost (fun st' => st'.stack = [e] ∧ st'.globals = g ∧ st'.mem = m)) := by
  have H := whnfCoreEnv_allKernelEnv
  have hDec123 : Decode.decodeBody rawBody_r2_expr_tag = some ⟨0, [.i32Const 0x06800000, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]⟩ := rfl
  have hDec124 : Decode.decodeBody rawBody_r2_expr_a = some ⟨0, [.i32Const 0x06800004, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]⟩ := rfl
  obtain ⟨projBody, constBody, loopRest, afterLoop, hbd⟩ := decode_whnf_eval_core hdec; rw [hbd]
  rintro _ rfl; unfold FuncPost; dsimp only
  have heNe0 : (e == 0) = false := beq_false_of_ne (A.expr_valid_ne0 e heV)
  apply wp_localGet; apply wp_localSet; apply wp_globalGet; apply wp_localSet
  apply wp_i32Const; apply wp_localSet; apply wp_i32Const; apply wp_localSet; wasm_norm
  refine wp_loop (fun s => s = ⟨_, g, m, []⟩) (fun _ => 0) rfl ?_
  intro k; rintro _ ⟨rfl, _⟩; apply wp_block
  apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]; apply wp_i32Eqz
  apply wp_ifElse_true (by decide); unfold whnfPhaseAInstrs
  apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, initLocals, List.getD, List.getElem?_cons_zero, Option.getD_some]
  apply wp_i32Eqz; apply wp_ifElse_false (by simp [boolToU32, heNe0]); apply wp_nil
  apply wp_i32Const; apply wp_i32Const; apply wp_localGet
  simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, initLocals, List.getD, List.getElem?_cons_zero, Option.getD_some]
  refine wp_call H.h123 hDec123 (by rfl) (r2_expr_field_triple allKernelEnv A (off := 0) rfl (by decide) heV _ rfl) ?_
  rintro stT1 ⟨hstkT1, hgT1, hmT1⟩; rw [hgT1, hmT1]; refine ⟨[1], by simp [hstkT1, takeResults, htag], ?_⟩
  apply wp_i32Shl; apply wp_i32And; apply wp_ifElse_false (by decide); apply wp_nil
  apply wp_i32Const; apply wp_localSet; apply wp_i32Const; apply wp_localSet; apply wp_i32Const; apply wp_localSet
  apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, initLocals, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
  apply wp_ifElse_false (by decide); apply wp_nil
  apply wp_localGet; apply wp_localSet; apply wp_globalGet; apply wp_localSet
  apply wp_localGet; apply wp_localSet; apply wp_i32Const; apply wp_localSet; apply wp_nil
  apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; apply wp_i32Const; apply wp_i32Ne
  apply wp_ifElse_true (by decide); apply wp_block
  refine wp_loop (fun s => s = ⟨_, g, m, []⟩) (fun _ => 0) rfl ?_
  intro k2; rintro _ ⟨rfl, _⟩
  unfold whnfUnwindInstrs whnfBetaInstrs whnfZetaFVarInstrs; simp only [List.cons_append, List.nil_append]
  apply wp_block; refine wp_loop (fun s => s = ⟨_, g, m, []⟩) (fun _ => 0) rfl ?_
  intro k3; rintro _ ⟨rfl, _⟩
  apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, initLocals, List.getD, List.getElem?_cons_zero, Option.getD_some]
  refine wp_call H.h123 hDec123 (by rfl) (r2_expr_field_triple allKernelEnv A (off := 0) rfl (by decide) heV _ rfl) ?_
  rintro stT2 ⟨hstkT2, hgT2, hmT2⟩; rw [hgT2, hmT2]; refine ⟨[1], by simp [hstkT2, takeResults, htag], ?_⟩
  apply wp_localSet; apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]; apply wp_i32Const; apply wp_i32Eq
  apply wp_ifElse_false (by decide); apply wp_nil
  apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]; apply wp_i32Const; apply wp_i32Eq
  apply wp_ifElse_false (by decide); apply wp_nil; apply wp_br
  -- Exited unwind loop: `nargs := (g 9 - base_sp) >>> 2` (= 0), `tag := r2_expr_tag(cur)` (= 1)
  apply wp_globalGet; apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  apply wp_i32Sub; apply wp_i32Const; apply wp_i32ShrU; apply wp_localSet
  apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  refine wp_call H.h123 hDec123 (by rfl) (r2_expr_field_triple allKernelEnv A (off := 0) rfl (by decide) heV _ rfl) ?_
  rintro stT3 ⟨hstkT3, hgT3, hmT3⟩; rw [hgT3, hmT3]; refine ⟨[1], by simp [hstkT3, takeResults, htag], ?_⟩
  apply wp_localSet
  apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]; apply wp_i32Const; apply wp_i32Eq
  apply wp_ifElse_false (by decide); apply wp_nil
  apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]; apply wp_i32Const; apply wp_i32Eq
  apply wp_ifElse_false (by decide); apply wp_nil
  apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]; apply wp_i32Const; apply wp_i32Eq
  apply wp_ifElse_true (by decide)
  apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  refine wp_call H.h124 hDec124 (by rfl) (r2_expr_field_triple allKernelEnv A (off := 4) rfl (by decide) heV _ rfl) ?_
  rintro stA ⟨hstkA, hgA, hmA⟩; rw [hgA, hmA]; refine ⟨[m.read32 (exprAddr e + 4)], by simp [hstkA, takeResults], ?_⟩
  apply wp_localSet; apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]; apply wp_i32Const; apply wp_i32GeU
  apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]; apply wp_globalGet; rw [hg6]; apply wp_i32LeU; apply wp_i32And
  have hfvF : ((boolToU32 (decide ((1 : UInt32) ≤ m.read32 (exprAddr e + 4))) &&& boolToU32 (decide (m.read32 (exprAddr e + 4) ≤ 0))) != 0) = false := by
    by_cases h0 : m.read32 (exprAddr e + 4) = 0
    · simp [h0, boolToU32]
    · have hleF : ¬(m.read32 (exprAddr e + 4) ≤ 0) := by
        rw [UInt32.le_iff_toNat_le]; intro hle; apply h0; apply u32_eq_of_toNat; have : (0 : UInt32).toNat = 0 := rfl; omega
      simp [hleF, boolToU32]
  apply wp_ifElse_false hfvF; apply wp_nil; apply wp_br
  -- Exited `$main` loop (`reduced = 0`, `do_cache = 0`), run epilogue and return `e`
  apply wp_nil; unfold whnfEpilogueInstrs
  apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; apply wp_i32Eqz
  apply wp_ifElse_true (by decide)
  apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; apply wp_globalSet
  have hg9Eq : setAt g 9 (g 9) = g := by funext k; by_cases hk : k = 9 <;> simp [setAt, hk]
  rw [hg9Eq]; apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  apply wp_localSet; apply wp_nil
  apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; apply wp_ifElse_false (by decide); apply wp_nil; apply wp_nil
  apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; apply wp_i32Eqz
  apply wp_ifElse_true (by decide); apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]; apply wp_ret
  exact ⟨Or.inr trivial, rfl, rfl, rfl⟩

set_option maxRecDepth 8192 in
/-- **Real-Bytecode `$whnf_core` (`spec_184`) `FVar` Completeness** on `allKernelEnv` (empty `lctx`):
    returns `[e]` with zero writes, zero allocations, and zero callee contracts. -/
theorem whnf_core_fvar_complete_allKernelEnv
    {m g env lRem eRem dRem} (S : CompleteState m g env) (B : ArenaBudget m g lRem eRem dRem)
    {e : UInt32} (heV : S.f3.arena.exprValid e) (htag : m.read32 (exprAddr e) = 1) :
    WasmTriple allKernelEnv (fun st => st = ⟨initLocals [e], g, m, []⟩) whnfCoreInstrs
      (FuncPost (fun st' => st'.stack = [e] ∧ ArenaBudget st'.mem st'.globals lRem eRem dRem ∧
        ∃ S1 : CompleteState st'.mem st'.globals env, ArenaMono S.f3.arena S1.f3.arena ∧
          S1.f3.arena.exprValid e ∧ Spec.IsDefEq env [] (S.f3.arena.denoteExpr e) (S1.f3.arena.denoteExpr e))) := by
  have h183 : allKernelEnv FuncId.whnf_eval = some { numParams := 2, numResults := 1, rawBytes := rawBody_whnf_eval } := rfl
  rintro _ rfl; unfold whnfCoreInstrs FuncPost; apply wp_localGet; wasm_norm; apply wp_i32Const
  refine wp_call h183 Proofs.KernelWitness.dec_183 (by rfl)
    (whnf_eval_fvar_empty_triple S.f3.arena heV htag B.lctxEmpty Proofs.KernelWitness.dec_183 _ rfl) ?_
  rintro st1 ⟨hstk1, hg1, hm1⟩; rw [hg1, hm1]; refine ⟨[e], by simp [hstk1, takeResults], ?_⟩
  apply wp_nil; exact ⟨Or.inl rfl, rfl, B, S, ArenaMono.refl S.f3.arena, heV, Spec.IsDefEq.refl _⟩

set_option maxRecDepth 8192 in
/-- **Real-Bytecode `$whnf_core` (`spec_184`) Non-Unfoldable `Const` (`tag = 3`) Completeness** on
    `allKernelEnv`: whenever the `Const` branch (`constBody` of `decode_whnf_eval_core`) exits
    without unfolding (`c = .normal ∨ c = .br 2`, preserving `reduced = 0`, `do_cache = 0`,
    `fp = 0`, `orig_e = e`, `base_sp = g 9`, `globals = g`, `mem = m`), `$whnf_core(e)` returns `[e]`
    with zero allocations and preserves `ArenaBudget` + `CompleteState` + `ArenaMono`. -/
theorem whnf_core_const_nonunfold_complete_allKernelEnv
    {m g env lRem eRem dRem} (S : CompleteState m g env) (B : ArenaBudget m g lRem eRem dRem)
    {e : UInt32} (heV : S.f3.arena.exprValid e) (htag : m.read32 (exprAddr e) = 3)
    (hConstNoUnfold : ∀ {projBody constBody loopRest afterLoop : List Instr},
      (⟨58, Proofs.KernelWitness.ast_183⟩ : FuncBody) = ⟨58,
        .localGet 0 :: .localSet 2 :: .globalGet 9 :: .localSet 3 :: .i32Const 0 :: .localSet 4 :: .i32Const 0 :: .localSet 6 ::
        .loop .empty (.block .empty (.localGet 6 :: .i32Eqz :: .ifElse .empty whnfPhaseAInstrs [] ::
          .localGet 6 :: .i32Const 2 :: .i32Ne :: .ifElse .empty [.block .empty [.loop .empty
            (whnfUnwindInstrs ++ whnfBetaInstrs ++ whnfZetaFVarInstrs ++
              [.localGet 11, .i32Const 10, .i32Eq, .ifElse .empty projBody [],
               .localGet 11, .i32Const 3, .i32Eq, .ifElse .empty constBody [], .br 1])]] [] ::
          whnfEpilogueInstrs) :: .localGet 4 :: .i32Eqz :: .ifElse .empty [.localGet 14, .ret] [] :: loopRest) :: afterLoop⟩ →
      ∀ (sl : Nat → UInt32), sl 4 = 0 → sl 8 = e → sl 9 = g 9 → sl 10 = e → sl 11 = 3 → sl 13 = 0 → sl 19 = 0 →
        WasmWP allKernelEnv constBody ⟨sl, g, m, []⟩
          (fun c st' => (c = .normal ∨ c = .br 2) ∧ st'.stack = [] ∧ st'.globals = g ∧ st'.mem = m ∧
            st'.locals 4 = 0 ∧ st'.locals 8 = e ∧ st'.locals 9 = g 9 ∧ st'.locals 13 = 0 ∧ st'.locals 19 = 0)) :
    WasmTriple allKernelEnv (fun st => st = ⟨initLocals [e], g, m, []⟩) whnfCoreInstrs
      (FuncPost (fun st' => st'.stack = [e] ∧ ArenaBudget st'.mem st'.globals lRem eRem dRem ∧
        ∃ S1 : CompleteState st'.mem st'.globals env, ArenaMono S.f3.arena S1.f3.arena ∧
          S1.f3.arena.exprValid e ∧ Spec.IsDefEq env [] (S.f3.arena.denoteExpr e) (S1.f3.arena.denoteExpr e))) := by
  have H := whnfCoreEnv_allKernelEnv
  have hDec123 : Decode.decodeBody rawBody_r2_expr_tag = some ⟨0, [.i32Const 0x06800000, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]⟩ := rfl
  have hEval : WasmTriple allKernelEnv (fun st => st = ⟨initLocals [e, 0], g, m, []⟩) Proofs.KernelWitness.ast_183
      (FuncPost (fun st' => st'.stack = [e] ∧ st'.globals = g ∧ st'.mem = m)) := by
    obtain ⟨projBody, constBody, loopRest, afterLoop, hbd⟩ := decode_whnf_eval_core Proofs.KernelWitness.dec_183
    rintro _ rfl; change WasmWP allKernelEnv (⟨58, Proofs.KernelWitness.ast_183⟩ : FuncBody).instrs _ _; rw [hbd]; unfold FuncPost; dsimp only
    have heNe0 : (e == 0) = false := beq_false_of_ne (S.f3.arena.expr_valid_ne0 e heV)
    apply wp_localGet; apply wp_localSet; apply wp_globalGet; apply wp_localSet
    apply wp_i32Const; apply wp_localSet; apply wp_i32Const; apply wp_localSet; wasm_norm
    refine wp_loop (fun s => s = ⟨_, g, m, []⟩) (fun _ => 0) rfl ?_
    intro k; rintro _ ⟨rfl, _⟩; apply wp_block
    apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]; apply wp_i32Eqz
    apply wp_ifElse_true (by decide); unfold whnfPhaseAInstrs
    apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, initLocals, List.getD, List.getElem?_cons_zero, Option.getD_some]
    apply wp_i32Eqz; apply wp_ifElse_false (by simp [boolToU32, heNe0]); apply wp_nil
    apply wp_i32Const; apply wp_i32Const; apply wp_localGet
    simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, initLocals, List.getD, List.getElem?_cons_zero, Option.getD_some]
    refine wp_call H.h123 hDec123 (by rfl) (r2_expr_field_triple allKernelEnv S.f3.arena (off := 0) rfl (by decide) heV _ rfl) ?_
    rintro stT1 ⟨hstkT1, hgT1, hmT1⟩; rw [hgT1, hmT1]; refine ⟨[3], by simp [hstkT1, takeResults, htag], ?_⟩
    apply wp_i32Shl; apply wp_i32And; apply wp_ifElse_false (by decide); apply wp_nil
    apply wp_i32Const; apply wp_localSet; apply wp_i32Const; apply wp_localSet; apply wp_i32Const; apply wp_localSet
    apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, initLocals, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    apply wp_ifElse_false (by decide); apply wp_nil
    apply wp_localGet; apply wp_localSet; apply wp_globalGet; apply wp_localSet
    apply wp_localGet; apply wp_localSet; apply wp_i32Const; apply wp_localSet; apply wp_nil
    apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; apply wp_i32Const; apply wp_i32Ne
    apply wp_ifElse_true (by decide); apply wp_block
    refine wp_loop (fun s => s = ⟨_, g, m, []⟩) (fun _ => 0) rfl ?_
    intro k2; rintro _ ⟨rfl, _⟩
    unfold whnfUnwindInstrs whnfBetaInstrs whnfZetaFVarInstrs; simp only [List.cons_append, List.nil_append]
    apply wp_block; refine wp_loop (fun s => s = ⟨_, g, m, []⟩) (fun _ => 0) rfl ?_
    intro k3; rintro _ ⟨rfl, _⟩
    apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    refine wp_call H.h123 hDec123 (by rfl) (r2_expr_field_triple allKernelEnv S.f3.arena (off := 0) rfl (by decide) heV _ rfl) ?_
    rintro stT2 ⟨hstkT2, hgT2, hmT2⟩; rw [hgT2, hmT2]; refine ⟨[3], by simp [hstkT2, takeResults, htag], ?_⟩
    apply wp_localSet; apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]; apply wp_i32Const; apply wp_i32Eq; apply wp_ifElse_false (by decide); apply wp_nil
    apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]; apply wp_i32Const; apply wp_i32Eq; apply wp_ifElse_false (by decide); apply wp_nil; apply wp_br
    apply wp_globalGet; apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; apply wp_i32Sub; apply wp_i32Const; apply wp_i32ShrU; apply wp_localSet
    apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    refine wp_call H.h123 hDec123 (by rfl) (r2_expr_field_triple allKernelEnv S.f3.arena (off := 0) rfl (by decide) heV _ rfl) ?_
    rintro stT3 ⟨hstkT3, hgT3, hmT3⟩; rw [hgT3, hmT3]; refine ⟨[3], by simp [hstkT3, takeResults, htag], ?_⟩
    apply wp_localSet
    apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]; apply wp_i32Const; apply wp_i32Eq; apply wp_ifElse_false (by decide); apply wp_nil
    apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]; apply wp_i32Const; apply wp_i32Eq; apply wp_ifElse_false (by decide); apply wp_nil
    apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]; apply wp_i32Const; apply wp_i32Eq; apply wp_ifElse_false (by decide); apply wp_nil
    apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]; apply wp_i32Const; apply wp_i32Eq; apply wp_ifElse_false (by decide); apply wp_nil
    apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]; apply wp_i32Const; apply wp_i32Eq; apply wp_ifElse_true (by decide)
    have hEpi : ∀ (slE : Nat → UInt32), slE 4 = 0 → slE 8 = e → slE 9 = g 9 → slE 13 = 0 → slE 19 = 0 →
        WasmWP allKernelEnv whnfEpilogueInstrs ⟨slE, g, m, []⟩
          (fun c st1 => match c with
            | .normal => WasmWP allKernelEnv (.localGet 4 :: .i32Eqz :: .ifElse .empty [.localGet 14, .ret] [] :: loopRest) st1
                (fun c2 s' => match c2 with | .ret => (c2 = .normal ∨ True) ∧ s'.stack = [e] ∧ s'.globals = g ∧ s'.mem = m | _ => False)
            | _ => False) := by
      intro slE he4 he8 he9 he13 he19; unfold whnfEpilogueInstrs
      apply wp_localGet; rw [he13]; apply wp_i32Eqz; apply wp_ifElse_true (by decide)
      apply wp_localGet; rw [he9]; apply wp_globalSet
      have hg9Eq : setAt g 9 (g 9) = g := by funext j; by_cases hj : j = 9 <;> simp [setAt, hj]
      rw [hg9Eq]; apply wp_localGet; rw [he8]; apply wp_localSet; apply wp_nil
      apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, he19]; apply wp_ifElse_false (by decide); apply wp_nil; apply wp_nil
      apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, he4]; apply wp_i32Eqz
      apply wp_ifElse_true (by decide); apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]; apply wp_ret
      exact ⟨Or.inr trivial, rfl, rfl, rfl⟩
    refine wp_conseq (hConstNoUnfold hbd _ (by simp [setAt]) (by simp [setAt, initLocals]) (by simp [setAt]) (by simp [setAt, initLocals]) (by simp [setAt]) (by simp [setAt]) (by simp [setAt])) ?_
    rintro c ⟨slE, gE, mE, ssE⟩ ⟨hc, hssE, hgE, hmE, he4, he8, he9, he13, he19⟩
    dsimp only at hssE hgE hmE he4 he8 he9 he13 he19; cases hssE; cases hgE; cases hmE
    rcases hc with rfl | rfl
    · apply wp_br; apply wp_nil; refine wp_conseq (hEpi slE he4 he8 he9 he13 he19) ?_
      rintro c1 st1 h1; cases c1 with
      | normal => exact wp_conseq h1 (fun c2 s' h2 => by cases c2 <;> simp_all)
      | _ => cases h1
    · apply wp_nil; refine wp_conseq (hEpi slE he4 he8 he9 he13 he19) ?_
      rintro c1 st1 h1; cases c1 with
      | normal => exact wp_conseq h1 (fun c2 s' h2 => by cases c2 <;> simp_all)
      | _ => cases h1
  rintro _ rfl; unfold whnfCoreInstrs FuncPost; apply wp_localGet; wasm_norm; apply wp_i32Const
  refine wp_call H.h183 Proofs.KernelWitness.dec_183 (by rfl) (hEval _ rfl) ?_
  rintro st1 ⟨hstk1, hg1, hm1⟩; rw [hg1, hm1]; refine ⟨[e], by simp [hstk1, takeResults], ?_⟩
  apply wp_nil; exact ⟨Or.inl rfl, rfl, B, S, ArenaMono.refl S.f3.arena, heV, Spec.IsDefEq.refl _⟩

-- 4. Beta-Reduction (`App (Lam nm dom bd bi) arg`), MData, and Zeta Completeness

set_option maxRecDepth 8192 in
/-- **Zero-Contract Real-Bytecode `$whnf_core` (`spec_184`) Beta-Reduction Completeness** on
    `allKernelEnv` under `ArenaBudget` + `ArenaMono` + `CompleteState`:
    reduces `App (Lam nm dom bd bi) arg` to `bd[0 := arg]` with zero arena allocations
    (writes only `WhnfScratchRegion`) and proves `Spec.IsDefEq env [] (denote e) (denote res)`. -/
theorem whnf_core_beta_complete_allKernelEnv
    {m g env lRem eRem dRem} (S : CompleteState m g env) (B : ArenaBudget m g lRem eRem dRem)
    {e : UInt32} {nm : VName} {domV bdV argV : VExpr} {bi : UInt32}
    (heV : S.f3.arena.exprValid e) (heD : S.f3.arena.denoteExpr e = .app (.lam nm domV bdV bi) argV)
    (hSpaLo : 0x3A000000 ≤ (g 9).toNat) (hSpaHi : (g 9).toNat < 0x3AFFFFF0)
    (hBodyCase : (bdV.looseBVarRange = 0 ∧ WhnfFastPath bdV) ∨ (bdV = .bvar 0 ∧ WhnfFastPath argV)) :
    let fnPtr := m.read32 (exprAddr e + 4)
    let resPtr := if bdV.looseBVarRange == 0 then m.read32 (exprAddr fnPtr + 12) else m.read32 (exprAddr e + 8)
    WasmTriple allKernelEnv (fun st => st = ⟨initLocals [e], g, m, []⟩) whnfCoreInstrs
      (FuncPost (fun st' => st'.stack = [resPtr] ∧ ArenaBudget st'.mem st'.globals lRem eRem dRem ∧
        ∃ S1 : CompleteState st'.mem st'.globals env, ArenaMono S.f3.arena S1.f3.arena ∧
          S1.f3.arena.exprValid resPtr ∧ Spec.IsDefEq env [] (S.f3.arena.denoteExpr e) (S1.f3.arena.denoteExpr resPtr))) := by
  have h183 : allKernelEnv FuncId.whnf_eval = some { numParams := 2, numResults := 1, rawBytes := rawBody_whnf_eval } := rfl
  dsimp only; rintro _ rfl; unfold whnfCoreInstrs FuncPost; apply wp_localGet; wasm_norm; apply wp_i32Const
  refine wp_call h183 Proofs.KernelWitness.dec_183 (by rfl)
    (whnf_eval_beta_triple whnfCoreEnv_allKernelEnv S.f3.arena heV heD hSpaLo hSpaHi hBodyCase Proofs.KernelWitness.dec_183 _ rfl) ?_
  rintro st1 ⟨hstk1, hg1, hsz1, hmem1, hresV, hDeq⟩; rw [hg1]
  refine ⟨[if bdV.looseBVarRange == 0 then m.read32 (exprAddr (m.read32 (exprAddr e + 4)) + 12) else m.read32 (exprAddr e + 8)],
    by simp [hstk1, takeResults], ?_⟩
  obtain ⟨B1, S1, hMono1⟩ := completeState_of_whnf_scratch_mod S B hsz1 hmem1 (fun _ _ _ _ _ => rfl)
  obtain ⟨hresV1, hresD1⟩ := hMono1.1 _ hresV
  apply wp_nil; exact ⟨Or.inl rfl, rfl, B1, S1, hMono1, hresV1, by rw [hresD1]; exact hDeq⟩

set_option maxRecDepth 8192 in
/-- **Zero-Contract Real-Bytecode `$whnf_core` (`spec_184`) `MData` Stripping Completeness** on
    `allKernelEnv` under `ArenaBudget` + `ArenaMono` + `CompleteState`. -/
theorem whnf_core_mdata_complete_allKernelEnv
    {m g env lRem eRem dRem} (S : CompleteState m g env) (B : ArenaBudget m g lRem eRem dRem)
    {e : UInt32} {innerV : VExpr}
    (heV : S.f3.arena.exprValid e) (heD : S.f3.arena.denoteExpr e = .mdata innerV)
    (hInnerFast : WhnfFastPath innerV) :
    let innerPtr := m.read32 (exprAddr e + 4)
    WasmTriple allKernelEnv (fun st => st = ⟨initLocals [e], g, m, []⟩) whnfCoreInstrs
      (FuncPost (fun st' => st'.stack = [innerPtr] ∧ ArenaBudget st'.mem st'.globals lRem eRem dRem ∧
        ∃ S1 : CompleteState st'.mem st'.globals env, ArenaMono S.f3.arena S1.f3.arena ∧
          S1.f3.arena.exprValid innerPtr ∧ Spec.IsDefEq env [] (S.f3.arena.denoteExpr e) (S1.f3.arena.denoteExpr innerPtr))) := by
  have h183 : allKernelEnv FuncId.whnf_eval = some { numParams := 2, numResults := 1, rawBytes := rawBody_whnf_eval } := rfl
  dsimp only; rintro _ rfl; unfold whnfCoreInstrs FuncPost; apply wp_localGet; wasm_norm; apply wp_i32Const
  refine wp_call h183 Proofs.KernelWitness.dec_183 (by rfl)
    (whnf_eval_mdata_triple whnfCoreEnv_allKernelEnv S.f3.arena heV heD hInnerFast Proofs.KernelWitness.dec_183 _ rfl) ?_
  rintro st1 ⟨hstk1, hg1, hm1, hresV, hDeq⟩; rw [hg1, hm1]
  refine ⟨[m.read32 (exprAddr e + 4)], by simp [hstk1, takeResults], ?_⟩
  apply wp_nil; exact ⟨Or.inl rfl, rfl, B, S, ArenaMono.refl S.f3.arena, hresV, hDeq⟩

set_option maxRecDepth 8192 in
/-- **Zero-Contract Real-Bytecode `$whnf_core` (`spec_184`) `LetE` Zeta-Reduction Completeness** on
    `allKernelEnv` under `ArenaBudget` + `ArenaMono` + `CompleteState`. -/
theorem whnf_core_zeta_complete_allKernelEnv
    {m g env lRem eRem dRem} (S : CompleteState m g env) (B : ArenaBudget m g lRem eRem dRem)
    {e : UInt32} {nm : VName} {tyV valV bdV : VExpr}
    (heV : S.f3.arena.exprValid e) (heD : S.f3.arena.denoteExpr e = .letE nm tyV valV bdV)
    (hBodyCase : (bdV.looseBVarRange = 0 ∧ WhnfFastPath bdV) ∨ (bdV = .bvar 0 ∧ WhnfFastPath valV)) :
    let resPtr := if bdV.looseBVarRange == 0 then m.read32 (exprAddr e + 16) else m.read32 (exprAddr e + 12)
    WasmTriple allKernelEnv (fun st => st = ⟨initLocals [e], g, m, []⟩) whnfCoreInstrs
      (FuncPost (fun st' => st'.stack = [resPtr] ∧ ArenaBudget st'.mem st'.globals lRem eRem dRem ∧
        ∃ S1 : CompleteState st'.mem st'.globals env, ArenaMono S.f3.arena S1.f3.arena ∧
          S1.f3.arena.exprValid resPtr ∧ Spec.IsDefEq env [] (S.f3.arena.denoteExpr e) (S1.f3.arena.denoteExpr resPtr))) := by
  have h183 : allKernelEnv FuncId.whnf_eval = some { numParams := 2, numResults := 1, rawBytes := rawBody_whnf_eval } := rfl
  dsimp only; rintro _ rfl; unfold whnfCoreInstrs FuncPost; apply wp_localGet; wasm_norm; apply wp_i32Const
  refine wp_call h183 Proofs.KernelWitness.dec_183 (by rfl)
    (whnf_eval_zeta_triple whnfCoreEnv_allKernelEnv S.f3.arena heV heD hBodyCase Proofs.KernelWitness.dec_183 _ rfl) ?_
  rintro st1 ⟨hstk1, hg1, hsz1, hmem1, hresV, hDeq⟩; rw [hg1]
  refine ⟨[if bdV.looseBVarRange == 0 then m.read32 (exprAddr e + 16) else m.read32 (exprAddr e + 12)],
    by simp [hstk1, takeResults], ?_⟩
  obtain ⟨B1, S1, hMono1⟩ := completeState_of_whnf_scratch_mod S B hsz1 hmem1 (fun _ _ _ _ _ => rfl)
  obtain ⟨hresV1, hresD1⟩ := hMono1.1 _ hresV
  apply wp_nil; exact ⟨Or.inl rfl, rfl, B1, S1, hMono1, hresV1, by rw [hresD1]; exact hDeq⟩

end Proofs.Completeness
