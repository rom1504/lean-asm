import Proofs.Completeness.WhnfDeltaComplete

/-!
  `Proofs.Completeness.WhnfDeltaConstComplete` — Real-Bytecode General `$whnf` (`allowDelta = 1`)
  Cache-Miss + Transparent `Def` Delta-Unfolding + `$r2_rebuild_app` + `$r2_whnf_cache_store`
  Completeness on `Generated.All.allKernelEnv` under `ArenaBudget` + `ArenaMono` + `CompleteState`.
-/

namespace Proofs.Completeness

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated.Vertical Generated.All Generated.Decoded
open Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf Proofs.VerticalMid
open VerticalSoundness Proofs.VerticalF2 VerticalSoundnessF2
open Proofs.VerticalF3 VerticalSoundnessF3 Proofs.DeclAlloc Proofs.ArenaAlloc
open Proofs.InitValid Proofs.WhnfDefEqSound

/-- Single-way WHNF L1 cache miss predicate (`ctx = 0`). -/
def WhnfWayMiss (m : ByteMem) (g : Nat → UInt32) (slot e : UInt32) : Prop :=
  m.read32 slot ≠ e ∨ m.read32 (slot + 12) ≠ 0 ∨ cacheEpochValid g (m.read32 (slot + 8)) = false

private theorem r2_rebuild_app_empty_triple {m : ByteMem} {g : Nat → UInt32} (cur : UInt32) :
    WasmTriple allKernelEnv (fun st => st = ⟨initLocals [cur, g 9], g, m, []⟩) r2RebuildAppInstrs
      (FuncPost (fun st' => st'.stack = [cur] ∧ st'.globals = g ∧ st'.mem = m)) := by
  rintro _ rfl; unfold r2RebuildAppInstrs FuncPost
  apply wp_block; refine wp_loop (fun s => s = ⟨initLocals [cur, g 9], g, m, []⟩) (fun _ => 0) rfl ?_
  intro k; rintro _ ⟨rfl, _⟩; apply wp_globalGet; apply wp_localGet; wasm_norm; apply wp_i32LeU
  apply wp_brIf (fun _ => by apply wp_localGet; wasm_norm; apply wp_nil; exact ⟨Or.inl rfl, rfl, rfl, rfl⟩)
    (fun h => by simp [boolToU32] at h)

set_option maxRecDepth 8192 in
private theorem whnf_way_miss_wp {loc : Nat → UInt32} {g : Nat → UInt32} {m : ByteMem}
    {slot e : UInt32} {slotIdx : Nat}
    (hsz : Kernel.memSizeBytes ≤ m.sizeBytes)
    (hsLo : 0x35000000 ≤ slot.toNat) (hsHi : slot.toNat + 16 ≤ 0x35040000)
    (hlSlot : loc slotIdx = slot) (hl0 : loc 0 = e) (hl22 : loc 22 = 0)
    (hMiss : WhnfWayMiss m g slot e) :
    WasmWP allKernelEnv
      [.localGet slotIdx, .i32Load 2 0, .localGet 0, .i32Eq,
       .ifElse .empty [
         .localGet slotIdx, .i32Load 2 12, .localGet 22, .i32Eq,
         .localGet slotIdx, .i32Load 2 8, .call FuncId.cache_epoch_valid, .i32And,
         .ifElse .empty [.localGet slotIdx, .i32Load 2 4, .localSet 14, .br 4] []
       ] []]
      ⟨loc, g, m, []⟩
      (fun c st' => c = .normal ∧ st' = ⟨loc, g, m, []⟩) := by
  have hCEV : allKernelEnv FuncId.cache_epoch_valid = some { numParams := 1, numResults := 1, rawBytes := rawBody_cache_epoch_valid } := rfl
  have hms : Kernel.memSizeBytes = 2147483648 := rfl
  have h8n : (8 : UInt32).toNat = 8 := rfl; have h12n : (12 : UInt32).toNat = 12 := rfl
  apply wp_localGet; rw [hlSlot]; apply wp_i32Load0 (by omega); apply wp_localGet; rw [hl0]; apply wp_i32Eq
  by_cases hk : m.read32 slot = e
  · apply wp_ifElse_true (by simp [hk, boolToU32])
    apply wp_localGet; rw [hlSlot]; apply wp_i32Load_add (by omega) (by omega)
    apply wp_localGet; rw [hl22]; apply wp_i32Eq
    apply wp_localGet; rw [hlSlot]; apply wp_i32Load_add (by omega) (by omega)
    refine wp_call hCEV decode_cache_epoch_valid (by rfl) (cache_epoch_valid_triple allKernelEnv _ g m _ rfl) ?_
    rintro stE ⟨hstkE, hgE, hmE⟩; rw [hgE, hmE]; refine ⟨[boolToU32 (cacheEpochValid g _)], by rw [hstkE]; rfl, ?_⟩
    apply wp_i32And
    have hf : ((boolToU32 (m.read32 (slot + 12) == 0) &&& boolToU32 (cacheEpochValid g (m.read32 (slot + 8)))) != 0) = false := by
      rcases hMiss with h | h | h
      · exact absurd hk h
      · rw [beq_false_of_ne h]; cases cacheEpochValid g _ <;> decide
      · rw [h]; cases (m.read32 (slot + 12) == 0) <;> decide
    apply wp_ifElse_false hf; apply wp_nil; apply wp_nil; apply wp_nil; exact ⟨rfl, rfl⟩
  · apply wp_ifElse_false (by simp [beq_false_of_ne hk, boolToU32]); apply wp_nil; apply wp_nil; exact ⟨rfl, rfl⟩

set_option maxRecDepth 8192 in
/-- **Real-Bytecode General `$whnf` (`spec_187`, `allowDelta = 1`) Cache-Miss + Delta-Unfolding +
    WHNF Cache-Store Completeness** on `allKernelEnv`:
    when `e` is a transparent `Def` constant (`tag = 3`), both L1 WHNF cache ways miss,
    `constBody` unfolds `e` to `res` (`loc 10 = res`, `loc 13 = 1`, `g 33 = 0`) under
    `ArenaBudget` + `ArenaMono` + `CompleteState`, executes `$r2_rebuild_app` +
    `$r2_whnf_cache_store(e, res, 0)` and returns `[res]` with `Spec.IsDefEq env [] (denote e) (denote res)`. -/
theorem whnf_delta_const_complete_allKernelEnv
    {m g env l1 e1 l2 e2 dRem} (S : CompleteState m g env) (B : ArenaBudget m g l1 e1 dRem)
    {e : UInt32} (heV : S.f3.arena.exprValid e) (htag : m.read32 (exprAddr e) = 3)
    (hMiss0 : let h := (e * (0x9E3779B1 : UInt32)) ^^^ ((0 : UInt32) * (0x85EBCA6B : UInt32))
      WhnfWayMiss m g ((0x35000000 : UInt32) + (((h ^^^ (h >>> 16)) &&& 8191) <<< 5)) e)
    (hMiss1 : let h := (e * (0x9E3779B1 : UInt32)) ^^^ ((0 : UInt32) * (0x85EBCA6B : UInt32))
      WhnfWayMiss m g ((0x35000000 : UInt32) + (((h ^^^ (h >>> 16)) &&& 8191) <<< 5) + 16) e)
    (hDelta : ∀ {projBody constBody loopRest afterLoop : List Instr},
      (⟨58, Proofs.KernelWitness.ast_183⟩ : FuncBody) = ⟨58,
        .localGet 0 :: .localSet 2 :: .globalGet 9 :: .localSet 3 :: .i32Const 0 :: .localSet 4 :: .i32Const 0 :: .localSet 6 ::
        .loop .empty (.block .empty (.localGet 6 :: .i32Eqz :: .ifElse .empty whnfPhaseAInstrs [] ::
          .localGet 6 :: .i32Const 2 :: .i32Ne :: .ifElse .empty [.block .empty [.loop .empty
            (whnfUnwindInstrs ++ whnfBetaInstrs ++ whnfZetaFVarInstrs ++
              [.localGet 11, .i32Const 10, .i32Eq, .ifElse .empty projBody [],
               .localGet 11, .i32Const 3, .i32Eq, .ifElse .empty constBody [], .br 1])]] [] ::
          whnfEpilogueInstrs) :: .localGet 4 :: .i32Eqz :: .ifElse .empty [.localGet 14, .ret] [] :: loopRest) :: afterLoop⟩ →
      ∀ (sl : Nat → UInt32), sl 1 = 1 → sl 4 = 0 → sl 8 = e → sl 9 = g 9 → sl 10 = e → sl 11 = 3 →
        sl 13 = 0 → sl 19 = 1 → sl 20 = g 33 → sl 22 = 0 →
        WasmWP allKernelEnv constBody ⟨sl, setAt g 33 0, m, []⟩
          (fun c st' => (c = .normal ∨ c = .br 2) ∧ st'.stack = [] ∧
            st'.locals 4 = 0 ∧ st'.locals 8 = e ∧ st'.locals 9 = st'.globals 9 ∧
            st'.locals 13 = 1 ∧ st'.locals 19 = 1 ∧ st'.locals 20 = g 33 ∧ st'.locals 22 = 0 ∧
            st'.globals 33 = 0 ∧ (st'.globals 22).toNat ≤ 32767 ∧
            ArenaBudget st'.mem st'.globals l2 e2 dRem ∧
            ∃ S1 : CompleteState st'.mem st'.globals env, ArenaMono S.f3.arena S1.f3.arena ∧
              S1.f3.arena.exprValid (st'.locals 10) ∧
              Spec.IsDefEq env [] (S.f3.arena.denoteExpr e) (S1.f3.arena.denoteExpr (st'.locals 10)))) :
    WasmTriple allKernelEnv (fun st => st = ⟨initLocals [e], g, m, []⟩) Proofs.WhnfDefEqSound.whnfInstrs
      (FuncPost (fun st' => ∃ res : UInt32, st'.stack = [res] ∧ ArenaBudget st'.mem st'.globals l2 e2 dRem ∧
        ∃ S2 : CompleteState st'.mem st'.globals env, ArenaMono S.f3.arena S2.f3.arena ∧
          S2.f3.arena.exprValid res ∧ Spec.IsDefEq env [] (S.f3.arena.denoteExpr e) (S2.f3.arena.denoteExpr res))) := by
  have H := whnfCoreEnv_allKernelEnv
  have h121 : allKernelEnv FuncId.r2_ctx_for = some { numParams := 1, numResults := 1, rawBytes := rawBody_r2_ctx_for } := rfl
  have h171 : allKernelEnv FuncId.r2_whnf_cache_store = some { numParams := 3, numResults := 0, rawBytes := rawBody_r2_whnf_cache_store } := rfl
  have hDec123 : Decode.decodeBody rawBody_r2_expr_tag = some ⟨0, [.i32Const 0x06800000, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]⟩ := rfl
  have hEval : WasmTriple allKernelEnv (fun st => st = ⟨initLocals [e, 1], g, m, []⟩) Proofs.KernelWitness.ast_183
      (FuncPost (fun st' => ∃ res : UInt32, st'.stack = [res] ∧ ArenaBudget st'.mem st'.globals l2 e2 dRem ∧
        ∃ S2 : CompleteState st'.mem st'.globals env, ArenaMono S.f3.arena S2.f3.arena ∧
          S2.f3.arena.exprValid res ∧ Spec.IsDefEq env [] (S.f3.arena.denoteExpr e) (S2.f3.arena.denoteExpr res))) := by
    obtain ⟨projBody, constBody, loopRest, afterLoop, hbd⟩ := decode_whnf_eval_core Proofs.KernelWitness.dec_183
    rintro _ rfl; change WasmWP allKernelEnv (⟨58, Proofs.KernelWitness.ast_183⟩ : FuncBody).instrs _ _; rw [hbd]; unfold FuncPost; dsimp only
    have heNe0 : (e == 0) = false := beq_false_of_ne (S.f3.arena.expr_valid_ne0 e heV)
    have hms : Kernel.memSizeBytes = 2147483648 := rfl; have hsz := S.f3.arena.mem_size
    have h16n : (16 : UInt32).toNat = 16 := rfl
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
    apply wp_ifElse_true (by decide)
    apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, initLocals, List.getD, List.getElem?_cons_zero, Option.getD_some]
    have hCtx0 : ∀ (mC : ByteMem) (gC : Nat → UInt32), gC 6 = 0 →
        WasmTriple allKernelEnv (fun st => st = ⟨initLocals [e], gC, mC, []⟩) r2CtxForInstrs
          (FuncPost (fun st' => st'.stack = [0] ∧ st'.globals = gC ∧ st'.mem = mC)) := by
      intro mC gC hg6; rintro _ rfl; unfold r2CtxForInstrs FuncPost; apply wp_globalGet; rw [hg6]; apply wp_i32Eqz
      apply wp_ifElse_true (by decide); apply wp_i32Const; apply wp_ret; exact ⟨Or.inr rfl, rfl, rfl, rfl⟩
    refine wp_call h121 decode_r2_ctx_for (by rfl) (hCtx0 m g B.lctxEmpty _ rfl) ?_
    rintro stC ⟨hstkC, hgC, hmC⟩; rw [hgC, hmC]; refine ⟨[0], by rw [hstkC]; rfl, ?_⟩
    apply wp_localSet; apply wp_localGet; apply wp_i32Const; apply wp_i32Mul; apply wp_localGet; apply wp_i32Const; apply wp_i32Mul; apply wp_i32Xor; apply wp_localSet
    apply wp_localGet; apply wp_localGet; apply wp_i32Const; apply wp_i32ShrU; apply wp_i32Xor; apply wp_i32Const; apply wp_i32And; apply wp_localSet
    apply wp_i32Const; apply wp_localGet; apply wp_i32Const; apply wp_i32Shl; apply wp_i32Add; apply wp_localSet
    apply wp_localGet; apply wp_i32Const; apply wp_i32Add; apply wp_localSet
    simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, initLocals, List.getD, List.getElem?_cons_zero, Option.getD_some]
    have h16s : (16 : UInt32) &&& 31 = 16 := (by decide); have h5s : (5 : UInt32) &&& 31 = 5 := (by decide)
    let h := (e * (0x9E3779B1 : UInt32)) ^^^ ((0 : UInt32) * (0x85EBCA6B : UInt32))
    let sIdx := (h ^^^ (h >>> 16)) &&& 8191
    let slot0 := (0x35000000 : UInt32) + (sIdx <<< 5); let slot1 := slot0 + 16
    have hsLt : sIdx.toNat < 8192 := by
      unfold sIdx; rw [UInt32.toNat_and]; have : (8191 : UInt32).toNat = 8191 := rfl; rw [this]; exact Nat.lt_succ_of_le Nat.and_le_right
    have hs0Nat : slot0.toNat = 0x35000000 + sIdx.toNat * 32 := by
      unfold slot0; rw [UInt32.toNat_add, UInt32.toNat_shiftLeft]
      have h5n : (5 : UInt32).toNat % 32 = 5 := (by decide); have h35 : (0x35000000 : UInt32).toNat = 0x35000000 := (by decide)
      rw [h5n, h35, Nat.shiftLeft_eq]; simp only [Nat.pow_succ, Nat.pow_zero]; omega
    have hs1Nat : slot1.toNat = slot0.toNat + 16 := by unfold slot1; rw [UInt32.toNat_add, h16n, Nat.mod_eq_of_lt (by omega)]
    have hSlotEq : (0x35000000 : UInt32) + ((e * (0x9E3779B1 : UInt32) ^^^ (0 : UInt32) * (0x85EBCA6B : UInt32) ^^^
        (e * (0x9E3779B1 : UInt32) ^^^ (0 : UInt32) * (0x85EBCA6B : UInt32)) >>> (16 : UInt32)) &&& (8191 : UInt32)) <<< (5 : UInt32) = slot0 := rfl
    rw [h16s, h5s, hSlotEq]
    -- Way 0 miss + Way 1 miss
    refine wp_seq (is1 := [.localGet 25, .i32Load 2 0, .localGet 0, .i32Eq, .ifElse .empty [.localGet 25, .i32Load 2 12, .localGet 22, .i32Eq, .localGet 25, .i32Load 2 8, .call FuncId.cache_epoch_valid, .i32And, .ifElse .empty [.localGet 25, .i32Load 2 4, .localSet 14, .br 4] []] []])
      (wp_conseq (whnf_way_miss_wp (slot := slot0) (e := e) hsz (by omega) (by omega) (by simp [setAt]) (by simp [setAt, initLocals]) (by simp [setAt]) hMiss0) ?_)
    rintro c stM0 ⟨rfl, rfl⟩
    refine wp_seq (is1 := [.localGet 26, .i32Load 2 0, .localGet 0, .i32Eq, .ifElse .empty [.localGet 26, .i32Load 2 12, .localGet 22, .i32Eq, .localGet 26, .i32Load 2 8, .call FuncId.cache_epoch_valid, .i32And, .ifElse .empty [.localGet 26, .i32Load 2 4, .localSet 14, .br 4] []] []])
      (wp_conseq (whnf_way_miss_wp (slot := slot1) (e := e) hsz (by omega) (by omega) (by simp [setAt, slot1]) (by simp [setAt, initLocals]) (by simp [setAt]) hMiss1) ?_)
    rintro c stM1 ⟨rfl, rfl⟩
    apply wp_globalGet; apply wp_localSet; apply wp_i32Const; apply wp_globalSet; apply wp_i32Const; apply wp_localSet; apply wp_nil
    apply wp_localGet; apply wp_localSet; apply wp_globalGet; apply wp_localSet; apply wp_localGet; apply wp_localSet; apply wp_i32Const; apply wp_localSet; apply wp_nil
    apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; apply wp_i32Const; apply wp_i32Ne
    apply wp_ifElse_true (by decide); apply wp_block
    let hA33 : ArenaValid m (setAt g 33 0) env [] :=
      ArenaValid.of_whnf_scratch_mod S.f3.arena rfl (fun _ _ => rfl) (fun i _ _ hi33 _ => by simp [setAt, beq_false_of_ne hi33])
    refine wp_loop (fun s => s = ⟨_, setAt g 33 0, m, []⟩) (fun _ => 0) rfl ?_
    intro k2; rintro _ ⟨rfl, _⟩
    unfold whnfUnwindInstrs whnfBetaInstrs whnfZetaFVarInstrs; simp only [List.cons_append, List.nil_append]
    apply wp_block; refine wp_loop (fun s => s = ⟨_, setAt g 33 0, m, []⟩) (fun _ => 0) rfl ?_
    intro k3; rintro _ ⟨rfl, _⟩
    apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    refine wp_call H.h123 hDec123 (by rfl) (r2_expr_field_triple allKernelEnv hA33 (off := 0) rfl (by decide) heV _ rfl) ?_
    rintro stT2 ⟨hstkT2, hgT2, hmT2⟩; rw [hgT2, hmT2]; refine ⟨[3], by simp [hstkT2, takeResults, htag], ?_⟩
    apply wp_localSet; apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]; apply wp_i32Const; apply wp_i32Eq; apply wp_ifElse_false (by decide); apply wp_nil
    apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]; apply wp_i32Const; apply wp_i32Eq; apply wp_ifElse_false (by decide); apply wp_nil; apply wp_br
    apply wp_globalGet; apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; apply wp_i32Sub; apply wp_i32Const; apply wp_i32ShrU; apply wp_localSet
    apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    refine wp_call H.h123 hDec123 (by rfl) (r2_expr_field_triple allKernelEnv hA33 (off := 0) rfl (by decide) heV _ rfl) ?_
    rintro stT3 ⟨hstkT3, hgT3, hmT3⟩; rw [hgT3, hmT3]; refine ⟨[3], by simp [hstkT3, takeResults, htag], ?_⟩
    apply wp_localSet
    apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]; apply wp_i32Const; apply wp_i32Eq; apply wp_ifElse_false (by decide); apply wp_nil
    apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]; apply wp_i32Const; apply wp_i32Eq; apply wp_ifElse_false (by decide); apply wp_nil
    apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]; apply wp_i32Const; apply wp_i32Eq; apply wp_ifElse_false (by decide); apply wp_nil
    apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]; apply wp_i32Const; apply wp_i32Eq; apply wp_ifElse_false (by decide); apply wp_nil
    apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]; apply wp_i32Const; apply wp_i32Eq; apply wp_ifElse_true (by decide)
    -- Epilogue continuation after `constBody` unfolds `e` to `res`
    have hEpi : ∀ (slE gE : Nat → UInt32) (mE : ByteMem) (B1 : ArenaBudget mE gE l2 e2 dRem) (S1 : CompleteState mE gE env),
        ArenaMono S.f3.arena S1.f3.arena → S1.f3.arena.exprValid (slE 10) →
        Spec.IsDefEq env [] (S.f3.arena.denoteExpr e) (S1.f3.arena.denoteExpr (slE 10)) →
        slE 4 = 0 → slE 8 = e → slE 9 = gE 9 → slE 13 = 1 → slE 19 = 1 → slE 20 = g 33 → slE 22 = 0 →
        gE 33 = 0 → (gE 22).toNat ≤ 32767 →
        WasmWP allKernelEnv whnfEpilogueInstrs ⟨slE, gE, mE, []⟩
          (fun c st1 => match c with
            | .normal => WasmWP allKernelEnv (.localGet 4 :: .i32Eqz :: .ifElse .empty [.localGet 14, .ret] [] :: loopRest) st1
                (fun c2 s' => match c2 with
                  | .ret => ∃ res : UInt32, s'.stack = [res] ∧ ArenaBudget s'.mem s'.globals l2 e2 dRem ∧
                      ∃ S2 : CompleteState s'.mem s'.globals env, ArenaMono S.f3.arena S2.f3.arena ∧
                        S2.f3.arena.exprValid res ∧ Spec.IsDefEq env [] (S.f3.arena.denoteExpr e) (S2.f3.arena.denoteExpr res)
                  | _ => False)
            | _ => False) := by
      intro slE gE mE B1 S1 hMono1 hresV hDeq he4 he8 he9 he13 he19 he20 he22 hg33 hg22
      unfold whnfEpilogueInstrs; apply wp_localGet; rw [he13]; apply wp_i32Eqz; apply wp_ifElse_false (by decide)
      apply wp_localGet; apply wp_localGet; rw [he9]
      refine wp_call H.h152 decode_r2_rebuild_app (by rfl) (r2_rebuild_app_empty_triple (slE 10) _ rfl) ?_
      rintro stR ⟨hstkR, hgR, hmR⟩; rw [hgR, hmR]; refine ⟨[slE 10], by rw [hstkR]; rfl, ?_⟩
      apply wp_localSet; apply wp_nil
      apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, he19]; apply wp_ifElse_true (by decide)
      apply wp_globalGet; rw [hg33]; apply wp_localSet; apply wp_localGet; apply wp_localGet
      simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, he20]; apply wp_i32Or; apply wp_globalSet
      obtain ⟨B1', S1', hMono1'⟩ := completeState_of_whnf_scratch_mod (g' := setAt gE 33 (g 33 ||| 0)) S1 B1 rfl (fun _ _ => rfl)
        (fun i _ _ hi33 _ => by simp [setAt, beq_false_of_ne hi33])
      apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]; apply wp_i32Eqz
      apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, he22]; apply wp_i32Eqz
      apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, he8]
      refine wp_call h121 decode_r2_ctx_for (by rfl) (hCtx0 mE (setAt gE 33 (g 33 ||| 0)) B1'.lctxEmpty _ rfl) ?_
      rintro stC' ⟨hstkC', hgC', hmC'⟩; rw [hgC', hmC']; refine ⟨[0], by rw [hstkC']; rfl, ?_⟩
      apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, he22]
      apply wp_i32Eq; apply wp_i32Or; apply wp_i32And; apply wp_ifElse_true (by decide)
      apply wp_localGet; apply wp_localGet; apply wp_localGet
      simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, he8, he22]
      have hg22' : (setAt gE 33 (g 33 ||| 0) 22).toNat ≤ 32767 := by
        simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; exact hg22
      refine wp_call h171 decode_r2_whnf_cache_store (by rfl)
        (r2_whnf_cache_store_complete_allKernelEnv S1' B1' e (slE 10) 0 hg22' _ rfl) ?_
      rintro ⟨slW, gW, mW, ssW⟩ ⟨_, hgW, BW, SW, hMonoW⟩; dsimp only at hgW BW SW hMonoW; cases hgW
      refine ⟨[], by simp [takeResults], ?_⟩
      apply wp_nil; apply wp_nil; apply wp_nil
      apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, he4]; apply wp_i32Eqz
      apply wp_ifElse_true (by decide); apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; apply wp_ret
      have hMono12 := hMono1'.trans hMonoW; obtain ⟨hresV2, hresD2⟩ := hMono12.1 _ hresV
      exact ⟨slE 10, rfl, BW, SW, hMono1.trans hMono12, hresV2, by rw [hresD2]; exact hDeq⟩
    refine wp_conseq (hDelta hbd _ (by simp [setAt, initLocals]) (by simp [setAt]) (by simp [setAt]; rfl)
      (by simp [setAt]) (by simp [setAt]; rfl) (by simp [setAt]) (by simp [setAt]) (by simp [setAt]) (by simp [setAt]) (by simp [setAt])) ?_
    rintro c ⟨slE, gE, mE, ssE⟩ ⟨hc, hssE, he4, he8, he9, he13, he19, he20, he22, hg33, hg22, B1, S1, hMono1, hresV, hDeq⟩
    dsimp only at hssE he4 he8 he9 he13 he19 he20 he22 hg33 hg22; cases hssE
    rcases hc with rfl | rfl
    · apply wp_br; apply wp_nil; refine wp_conseq (hEpi slE gE mE B1 S1 hMono1 hresV hDeq he4 he8 he9 he13 he19 he20 he22 hg33 hg22) ?_
      rintro c1 st1 h1; cases c1 with
      | normal => exact wp_conseq h1 (fun c2 s' h2 => by cases c2 <;> simp_all)
      | _ => cases h1
    · apply wp_nil; refine wp_conseq (hEpi slE gE mE B1 S1 hMono1 hresV hDeq he4 he8 he9 he13 he19 he20 he22 hg33 hg22) ?_
      rintro c1 st1 h1; cases c1 with
      | normal => exact wp_conseq h1 (fun c2 s' h2 => by cases c2 <;> simp_all)
      | _ => cases h1
  rintro _ rfl; unfold Proofs.WhnfDefEqSound.whnfInstrs FuncPost; apply wp_localGet; wasm_norm; apply wp_i32Const
  refine wp_call H.h183 Proofs.KernelWitness.dec_183 (by rfl) (hEval _ rfl) ?_
  rintro st1 ⟨res, hstk1, B2, S2, hMono2, hresV, hDeq⟩; refine ⟨[res], by rw [hstk1]; rfl, ?_⟩
  apply wp_nil; exact ⟨Or.inl rfl, res, rfl, B2, S2, hMono2, hresV, hDeq⟩

end Proofs.Completeness
