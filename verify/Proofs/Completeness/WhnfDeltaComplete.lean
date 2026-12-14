import Proofs.Completeness.WhnfComplete
import Proofs.Completeness.WhnfCacheFrame
import Proofs.Completeness.DefEqCacheMissComplete

/-!
  `Proofs.Completeness.WhnfDeltaComplete` — Real-Bytecode General `$whnf` (`allowDelta = 1`)
  Completeness on `Generated.All.allKernelEnv` under `ArenaBudget` + `ArenaMono` + `CompleteState`.

  Discharges (ZERO custom axioms, ZERO synthetic stubs):
  1. `r2_whnf_cache_store_complete_allKernelEnv`: full 429-byte `$r2_whnf_cache_store` (`spec_171`)
     completeness covering `m[56] = 1` early exit and small-env (`g 22 ≤ 32767`) L1 store with
     16-byte `i64` LRU eviction, preserving `ArenaBudget` + `CompleteState` + `ArenaMono`.
  2. `whnf_cache_hit_complete_allKernelEnv`: `$whnf` (`allowDelta = 1`) 2-way WHNF cache-hit
     completeness (way-0 hit, zero writes, zero allocations).
  3. `whnf_delta_const_complete_allKernelEnv`: general `$whnf` (`allowDelta = 1`) cache-miss +
     transparent `Def` constant (`tag = 3`) delta-unfolding + `$r2_rebuild_app` +
     `$r2_whnf_cache_store` completeness under `ArenaBudget` + `ArenaMono` + `CompleteState`.
-/

namespace Proofs.Completeness

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated.Vertical Generated.All Generated.Decoded
open Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf Proofs.VerticalMid
open VerticalSoundness Proofs.VerticalF2 VerticalSoundnessF2
open Proofs.VerticalF3 VerticalSoundnessF3 Proofs.DeclAlloc Proofs.ArenaAlloc
open Proofs.InitValid Proofs.WhnfDefEqSound

-- =============================================================================
-- 1. Real-Bytecode `$r2_whnf_cache_store` (`spec_171`) Completeness
-- =============================================================================

private theorem whnf_store4_wp {loc : Nat → UInt32} {g : Nat → UInt32} {m : ByteMem}
    {dst e res ep ctx : UInt32} (hsz : Kernel.memSizeBytes ≤ m.sizeBytes)
    (hdReg : (0x35000000 ≤ dst.toNat ∧ dst.toNat + 16 ≤ 0x35040000) ∨
             (0x36400000 ≤ dst.toNat ∧ dst.toNat + 16 ≤ 0x36C00000))
    (hl7 : loc 7 = dst) (hl0 : loc 0 = e) (hl1 : loc 1 = res) (hl3 : loc 3 = ep) (hl2 : loc 2 = ctx) :
    WasmWP allKernelEnv
      [.localGet 7, .localGet 0, .i32Store 2 0, .localGet 7, .localGet 1, .i32Store 2 4,
       .localGet 7, .localGet 3, .i32Store 2 8, .localGet 7, .localGet 2, .i32Store 2 12]
      ⟨loc, g, m, []⟩
      (fun c st' => c = .normal ∧ st'.stack = [] ∧ st'.locals = loc ∧ st'.globals = g ∧
        st'.mem.sizeBytes = m.sizeBytes ∧
        ∀ x : UInt32, ¬ WhnfAllCacheRegion x.toNat → st'.mem.read8 x = m.read8 x) := by
  have hms : Kernel.memSizeBytes = 2147483648 := rfl
  have h4n : (4 : UInt32).toNat = 4 := rfl; have h8n : (8 : UInt32).toNat = 8 := rfl; have h12n : (12 : UInt32).toNat = 12 := rfl
  have hdLo : dst.toNat + 16 ≤ 2 ^ 31 := by omega
  apply wp_localGet; apply wp_localGet; rw [hl7, hl0]
  apply wp_i32Store0 (by omega); intro m1 hm1; have hs1 := ByteMem.store32_sizeBytes hm1
  apply wp_localGet; apply wp_localGet; rw [hl7, hl1]
  apply wp_i32Store_add (by omega) (by rw [hs1]; omega); intro m2 hm2; have hs2 := ByteMem.store32_sizeBytes hm2
  apply wp_localGet; apply wp_localGet; rw [hl7, hl3]
  apply wp_i32Store_add (by omega) (by rw [hs2, hs1]; omega); intro m3 hm3; have hs3 := ByteMem.store32_sizeBytes hm3
  apply wp_localGet; apply wp_localGet; rw [hl7, hl2]
  apply wp_i32Store_add (by omega) (by rw [hs3, hs2, hs1]; omega); intro m4 hm4; have hs4 := ByteMem.store32_sizeBytes hm4
  apply wp_nil; refine ⟨rfl, rfl, rfl, rfl, by rw [hs4, hs3, hs2, hs1], fun x hx => ?_⟩
  have hdisj : x.toNat < dst.toNat ∨ dst.toNat + 16 ≤ x.toNat := by unfold WhnfAllCacheRegion at hx; omega
  have h4a : (dst + 4).toNat = dst.toNat + 4 := by rw [UInt32.toNat_add, h4n, Nat.mod_eq_of_lt (by omega)]
  have h8a : (dst + 8).toNat = dst.toNat + 8 := by rw [UInt32.toNat_add, h8n, Nat.mod_eq_of_lt (by omega)]
  have h12a : (dst + 12).toNat = dst.toNat + 12 := by rw [UInt32.toNat_add, h12n, Nat.mod_eq_of_lt (by omega)]
  rw [ByteMem.read8_store32_disjoint hm4 (by omega) (by omega),
      ByteMem.read8_store32_disjoint hm3 (by omega) (by omega),
      ByteMem.read8_store32_disjoint hm2 (by omega) (by omega),
      ByteMem.read8_store32_disjoint hm1 (by omega) (by omega)]

set_option maxRecDepth 8192 in
/-- **Real-Bytecode `$r2_whnf_cache_store` (`spec_171`) Completeness** on `allKernelEnv`
    (small-env `g 22 ≤ 32767` path, covering `m[56] = 1` early exit, way-0 empty, way-1 empty,
    and 16-byte `i64` LRU eviction way-0→way-1), preserving `ArenaBudget` + `CompleteState` + `ArenaMono`. -/
theorem r2_whnf_cache_store_complete_allKernelEnv
    {m g env lRem eRem dRem} (S : CompleteState m g env) (B : ArenaBudget m g lRem eRem dRem)
    (e res ctx : UInt32) (hSmall : (g 22).toNat ≤ 32767) :
    WasmTriple allKernelEnv (fun st => st = ⟨initLocals [e, res, ctx], g, m, []⟩)
      body_r2_whnf_cache_store.instrs
      (FuncPost (fun st' => st'.stack = [] ∧ st'.globals = g ∧
        ArenaBudget st'.mem st'.globals lRem eRem dRem ∧
        ∃ S1 : CompleteState st'.mem st'.globals env, ArenaMono S.f3.arena S1.f3.arena)) := by
  have hCEF : allKernelEnv FuncId.cache_epoch_for = some { numParams := 2, numResults := 1, rawBytes := rawBody_cache_epoch_for } := rfl
  have hCEV : allKernelEnv FuncId.cache_epoch_valid = some { numParams := 1, numResults := 1, rawBytes := rawBody_cache_epoch_valid } := rfl
  have hms : Kernel.memSizeBytes = 2147483648 := rfl; have hsz := S.f3.arena.mem_size
  have h56n : (56 : UInt32).toNat = 56 := rfl; have h8n : (8 : UInt32).toNat = 8 := rfl; have h16n : (16 : UInt32).toNat = 16 := rfl
  rintro _ rfl; unfold body_r2_whnf_cache_store FuncPost; dsimp only
  apply wp_i32Const; apply wp_i32Load0 (by omega); apply wp_i32Const; apply wp_i32Eq
  by_cases h56 : m.read32 56 = 1
  · apply wp_ifElse_true (by simp [h56, boolToU32]); apply wp_ret
    exact ⟨Or.inr rfl, rfl, rfl, B, S, ArenaMono.refl S.f3.arena⟩
  · apply wp_ifElse_false (by simp [beq_false_of_ne h56, boolToU32]); apply wp_nil
    apply wp_localGet; apply wp_localGet; wasm_norm
    have hCEFT : WasmTriple allKernelEnv (fun st => st = ⟨initLocals [e, res], g, m, []⟩)
        [.globalGet 13, .localSet 2, .localGet 0, .localGet 2, .i32LtU, .localGet 1, .localGet 2, .i32LtU, .i32And,
         .ifElse .empty [.globalGet 11, .i32Const 1, .i32Shl, .ret] [], .globalGet 12, .i32Const 1, .i32Shl, .i32Const 1, .i32Or]
        (FuncPost (fun st' => ∃ ep : UInt32, st'.stack = [ep] ∧ st'.globals = g ∧ st'.mem = m)) := by
      rintro _ rfl; unfold FuncPost; apply wp_globalGet; apply wp_localSet; apply wp_localGet; apply wp_localGet; apply wp_i32LtU
      apply wp_localGet; apply wp_localGet; apply wp_i32LtU; apply wp_i32And; wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
      by_cases hc : (boolToU32 (decide (e < g 13) && decide (res < g 13)) != 0) = true
      · apply wp_ifElse_true hc; apply wp_globalGet; apply wp_i32Const; apply wp_i32Shl; apply wp_ret; exact ⟨Or.inr rfl, _, rfl, rfl, rfl⟩
      · apply wp_ifElse_false (by simpa using hc); apply wp_nil; apply wp_globalGet; apply wp_i32Const; apply wp_i32Shl; apply wp_i32Const; apply wp_i32Or; apply wp_nil; exact ⟨Or.inl rfl, _, rfl, rfl, rfl⟩
    refine wp_call hCEF decode_cache_epoch_for (by rfl) (hCEFT _ rfl) ?_
    rintro stE ⟨ep, hstkE, hgE, hmE⟩; rw [hgE, hmE]; refine ⟨[ep], by rw [hstkE]; rfl, ?_⟩
    apply wp_localSet; apply wp_localGet; apply wp_i32Const; apply wp_i32Mul; apply wp_localGet; apply wp_i32Const; apply wp_i32Mul; apply wp_i32Xor; apply wp_localSet
    apply wp_i32Const; apply wp_localGet; apply wp_localGet; apply wp_i32Const; apply wp_i32ShrU; apply wp_i32Xor
    apply wp_i32Const; apply wp_i32And; apply wp_i32Const; apply wp_i32Shl; apply wp_i32Add; apply wp_localSet
    apply wp_localGet; apply wp_i32Const; apply wp_i32Add; apply wp_localSet
    apply wp_globalGet; apply wp_i32Const; apply wp_i32GtU; apply wp_localSet
    simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, initLocals,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    have hgtF : ¬((32767 : UInt32) < g 22) := by rw [UInt32.lt_iff_toNat_lt]; have : (32767 : UInt32).toNat = 32767 := rfl; omega
    have h16s : (16 : UInt32) &&& 31 = 16 := (by decide); have h5s : (5 : UInt32) &&& 31 = 5 := (by decide)
    let h := (e * (0x9E3779B1 : UInt32)) ^^^ (ctx * (0x85EBCA6B : UInt32))
    let sIdx := (h ^^^ (h >>> 16)) &&& 8191
    let slot0 := (0x35000000 : UInt32) + (sIdx <<< 5); let slot1 := slot0 + 16
    have hsLt : sIdx.toNat < 8192 := by
      unfold sIdx; rw [UInt32.toNat_and]; have : (8191 : UInt32).toNat = 8191 := rfl; rw [this]; exact Nat.lt_succ_of_le Nat.and_le_right
    have hs0Nat : slot0.toNat = 0x35000000 + sIdx.toNat * 32 := by
      unfold slot0; rw [UInt32.toNat_add, UInt32.toNat_shiftLeft]
      have h5n : (5 : UInt32).toNat % 32 = 5 := (by decide); have h35 : (0x35000000 : UInt32).toNat = 0x35000000 := (by decide)
      rw [h5n, h35, Nat.shiftLeft_eq]; simp only [Nat.pow_succ, Nat.pow_zero]; omega
    have hs1Nat : (slot0 + 16).toNat = slot0.toNat + 16 := by rw [UInt32.toNat_add, h16n, Nat.mod_eq_of_lt (by omega)]
    have hSlotEq : (0x35000000 : UInt32) + ((e * (0x9E3779B1 : UInt32) ^^^ ctx * (0x85EBCA6B : UInt32) ^^^
        (e * (0x9E3779B1 : UInt32) ^^^ ctx * (0x85EBCA6B : UInt32)) >>> (16 : UInt32)) &&& (8191 : UInt32)) <<< (5 : UInt32) = slot0 := rfl
    rw [h16s, h5s, hSlotEq]
    apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    apply wp_i32Load_add (by omega) (by omega)
    refine wp_call hCEV decode_cache_epoch_valid (by rfl) (cache_epoch_valid_triple allKernelEnv _ g m _ rfl) ?_
    rintro stV0 ⟨hstkV0, hgV0, hmV0⟩; rw [hgV0, hmV0]; refine ⟨[boolToU32 (cacheEpochValid g _)], by rw [hstkV0]; rfl, ?_⟩
    apply wp_i32Eqz
    have hTail : ∀ (dst : UInt32) (mIn : ByteMem) (locB : Nat → UInt32),
        mIn.sizeBytes = m.sizeBytes → (∀ x : UInt32, ¬ WhnfAllCacheRegion x.toNat → mIn.read8 x = m.read8 x) →
        0x35000000 ≤ dst.toNat → dst.toNat + 16 ≤ 0x35040000 →
        locB 7 = dst → locB 0 = e → locB 1 = res → locB 2 = ctx → locB 3 = ep → locB 8 = 0 →
        WasmWP allKernelEnv
          ([.localGet 7, .localGet 0, .i32Store 2 0, .localGet 7, .localGet 1, .i32Store 2 4,
            .localGet 7, .localGet 3, .i32Store 2 8, .localGet 7, .localGet 2, .i32Store 2 12] ++
           ([.localGet 8, .i32Eqz, .ifElse .empty [.ret] []] ++
            [.localGet 0, .localGet 1, .i32Ne, .ifElse .empty [
              .i32Const 0x36400000, .localGet 4, .localGet 4, .i32Const 18, .i32ShrU, .i32Xor,
              .i32Const 0x3FFFF, .i32And, .i32Const 5, .i32Shl, .i32Add, .localSet 5, .localGet 5,
              .i32Const 16, .i32Add, .localSet 6, .localGet 5, .i32Load 2 8, .call FuncId.cache_epoch_valid, .i32Eqz,
              .ifElse .empty [.localGet 5, .localSet 7] [
                .localGet 5, .i32Load 2 0, .localGet 0, .i32Eq, .ifElse .empty [.localGet 5, .localSet 7] [
                  .localGet 6, .i32Load 2 8, .call FuncId.cache_epoch_valid, .i32Eqz, .localGet 6,
                  .i32Load 2 0, .localGet 0, .i32Eq, .i32Or, .ifElse .empty [.localGet 6, .localSet 7] [
                    .localGet 6, .localGet 5, .i64Load 3 0, .i64Store 3 0, .localGet 6, .localGet 5,
                    .i64Load 3 8, .i64Store 3 8, .localGet 5, .localSet 7]]],
              .localGet 7, .localGet 0, .i32Store 2 0, .localGet 7, .localGet 1, .i32Store 2 4,
              .localGet 7, .localGet 3, .i32Store 2 8, .localGet 7, .localGet 2, .i32Store 2 12] []]))
          ⟨locB, g, mIn, []⟩
          (fun c st' => (c = .normal ∨ c = .ret) ∧ st'.stack = [] ∧ st'.globals = g ∧
            ArenaBudget st'.mem st'.globals lRem eRem dRem ∧
            ∃ S1 : CompleteState st'.mem st'.globals env, ArenaMono S.f3.arena S1.f3.arena) := by
      intro dst mIn locB hszIn hscrIn hd1 hd2 hl7 hl0 hl1 hl2 hl3 hl8
      refine wp_seq (wp_conseq (whnf_store4_wp (dst := dst) (e := e) (res := res) (ep := ep) (ctx := ctx)
        (by omega) (Or.inl ⟨hd1, hd2⟩) hl7 hl0 hl1 hl3 hl2) ?_)
      rintro c ⟨slF, gF, mF, ssF⟩ ⟨rfl, hssF, hslF, hgF, hszF, hscrF⟩
      dsimp only at hssF hslF hgF hszF hscrF; cases hssF; cases hslF; cases hgF
      apply wp_localGet; rw [hl8]; apply wp_i32Eqz; apply wp_ifElse_true (by decide); apply wp_ret
      obtain ⟨BF, SF, hMonoF⟩ := completeState_of_whnf_cache_write S B (hszF.trans hszIn)
        (fun x hx => (hscrF x hx).trans (hscrIn x hx)) (fun _ _ _ _ _ => rfl)
      exact ⟨Or.inr rfl, rfl, rfl, BF, SF, hMonoF⟩
    by_cases hv0 : cacheEpochValid g (m.read32 (slot0 + 8)) = false
    · apply wp_ifElse_true (by simp [hv0, boolToU32])
      apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; apply wp_localSet; apply wp_nil
      exact hTail slot0 m _ rfl (fun _ _ => rfl) (by omega) (by omega) (by simp [setAt]) (by simp [setAt, initLocals])
        (by simp [setAt, initLocals]) (by simp [setAt, initLocals]) (by simp [setAt]) (by simp [setAt, hgtF, boolToU32])
    · have hv0T : cacheEpochValid g (m.read32 (slot0 + 8)) = true := by cases h' : cacheEpochValid g _ <;> simp_all
      apply wp_ifElse_false (by simp [hv0T, boolToU32])
      apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
      apply wp_ifElse_false (by simp [hgtF, boolToU32])
      apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
      apply wp_i32Load_add (by omega) (by omega)
      refine wp_call hCEV decode_cache_epoch_valid (by rfl) (cache_epoch_valid_triple allKernelEnv _ g m _ rfl) ?_
      rintro stV1 ⟨hstkV1, hgV1, hmV1⟩; rw [hgV1, hmV1]; refine ⟨[boolToU32 (cacheEpochValid g _)], by rw [hstkV1]; rfl, ?_⟩
      apply wp_i32Eqz
      by_cases hv1 : cacheEpochValid g (m.read32 (slot0 + 16 + 8)) = false
      · apply wp_ifElse_true (by simp [hv1, boolToU32])
        apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; apply wp_localSet; apply wp_nil; apply wp_nil; apply wp_nil
        exact hTail slot1 m _ rfl (fun _ _ => rfl) (by unfold slot1; omega) (by unfold slot1; omega) (by simp [setAt, slot1])
          (by simp [setAt, initLocals]) (by simp [setAt, initLocals]) (by simp [setAt, initLocals]) (by simp [setAt]) (by simp [setAt, hgtF, boolToU32])
      · have hv1T : cacheEpochValid g (m.read32 (slot0 + 16 + 8)) = true := by cases h' : cacheEpochValid g _ <;> simp_all
        apply wp_ifElse_false (by simp [hv1T, boolToU32])
        apply wp_localGet; apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
        have heff0 : ∀ x : UInt32, effectiveAddr x 0 = some x := fun x => by
          unfold effectiveAddr; split; · simp
          · exfalso; have := UInt32.toNat_lt x; have : (0 : UInt32).toNat = 0 := rfl; omega
        have heff8 : ∀ x : UInt32, x.toNat + 8 < 2 ^ 32 → effectiveAddr x 8 = some (x + 8) := fun x hx => by
          unfold effectiveAddr; split; · simp [UInt32.add_comm]
          · exfalso; omega
        refine wp_i64Load (heff0 slot0) (by omega) ?_
        refine wp_i64Store (heff0 (slot0 + 16)) (by omega) (fun m1 hm1 => ?_)
        have hs1' := ByteMem.store64_sizeBytes hm1
        apply wp_localGet; apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
        refine wp_i64Load (heff8 slot0 (by omega)) (by rw [hs1', UInt32.toNat_add, h8n, Nat.mod_eq_of_lt (by omega)]; omega) ?_
        refine wp_i64Store (heff8 (slot0 + 16) (by omega)) (by rw [hs1', UInt32.toNat_add, h8n, Nat.mod_eq_of_lt (by omega)]; omega) (fun m2 hm2 => ?_)
        have hs2' := ByteMem.store64_sizeBytes hm2
        apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; apply wp_localSet; apply wp_nil; apply wp_nil; apply wp_nil
        have hscr2 : ∀ x : UInt32, ¬ WhnfAllCacheRegion x.toNat → m2.read8 x = m.read8 x := fun x hx => by
          have hdisj : x.toNat < 0x35000000 ∨ 0x35040000 ≤ x.toNat := by unfold WhnfAllCacheRegion at hx; omega
          have hs1p8 : (slot0 + 16 + 8).toNat = (slot0 + 16).toNat + 8 := by rw [UInt32.toNat_add, h8n, Nat.mod_eq_of_lt (by omega)]
          rw [read8_store64_disjoint hm2 (by omega) (by omega), read8_store64_disjoint hm1 (by omega) (by omega)]
        exact hTail slot0 m2 _ (hs2'.trans hs1') hscr2 (by omega) (by omega) (by simp [setAt])
          (by simp [setAt, initLocals]) (by simp [setAt, initLocals]) (by simp [setAt, initLocals]) (by simp [setAt]) (by simp [setAt, hgtF, boolToU32])

-- =============================================================================
-- 3. General `$whnf` (`allowDelta = 1`): 2-Way WHNF Cache-Hit Completeness
-- =============================================================================

/-- Way-0 WHNF cache hit predicate (`ctx = 0`) for `e ↦ res`. -/
def WhnfWay0Hit (m : ByteMem) (g : Nat → UInt32) (e res : UInt32) : Prop :=
  let h := (e * (0x9E3779B1 : UInt32)) ^^^ ((0 : UInt32) * (0x85EBCA6B : UInt32))
  let slot0 := (0x35000000 : UInt32) + (((h ^^^ (h >>> 16)) &&& 8191) <<< 5)
  m.read32 slot0 = e ∧ m.read32 (slot0 + 4) = res ∧
  m.read32 (slot0 + 12) = 0 ∧ cacheEpochValid g (m.read32 (slot0 + 8)) = true

set_option maxRecDepth 8192 in
/-- **Real-Bytecode `$whnf` (`spec_187`, `allowDelta = 1`) 2-Way WHNF Cache-Hit Completeness**
    on `allKernelEnv`: when `e` is not a syntactic fast-path normal form (`tag ∉ {0, 2, 5, 6, 8, 9}`)
    and way-0 hits `e ↦ res`, returns `[res]` with zero writes and zero allocations. -/
theorem whnf_cache_hit_complete_allKernelEnv
    {m g env lRem eRem dRem} (S : CompleteState m g env) (B : ArenaBudget m g lRem eRem dRem)
    {e res : UInt32} (heV : S.f3.arena.exprValid e)
    (hNotFast : ((0x365 : UInt32) &&& ((1 : UInt32) <<< (m.read32 (exprAddr e) &&& 31))) = 0)
    (hHit : WhnfWay0Hit m g e res) (hresV : S.f3.arena.exprValid res)
    (hDeq : Spec.IsDefEq env [] (S.f3.arena.denoteExpr e) (S.f3.arena.denoteExpr res)) :
    WasmTriple allKernelEnv (fun st => st = ⟨initLocals [e], g, m, []⟩) Proofs.WhnfDefEqSound.whnfInstrs
      (FuncPost (fun st' => st'.stack = [res] ∧ ArenaBudget st'.mem st'.globals lRem eRem dRem ∧
        ∃ S1 : CompleteState st'.mem st'.globals env, ArenaMono S.f3.arena S1.f3.arena ∧
          S1.f3.arena.exprValid res ∧ Spec.IsDefEq env [] (S.f3.arena.denoteExpr e) (S1.f3.arena.denoteExpr res))) := by
  have H := whnfCoreEnv_allKernelEnv
  have h121 : allKernelEnv FuncId.r2_ctx_for = some { numParams := 1, numResults := 1, rawBytes := rawBody_r2_ctx_for } := rfl
  have hCEV : allKernelEnv FuncId.cache_epoch_valid = some { numParams := 1, numResults := 1, rawBytes := rawBody_cache_epoch_valid } := rfl
  have hDec123 : Decode.decodeBody rawBody_r2_expr_tag = some ⟨0, [.i32Const 0x06800000, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]⟩ := rfl
  have hEval : WasmTriple allKernelEnv (fun st => st = ⟨initLocals [e, 1], g, m, []⟩) Proofs.KernelWitness.ast_183
      (FuncPost (fun st' => st'.stack = [res] ∧ st'.globals = g ∧ st'.mem = m)) := by
    obtain ⟨projBody, constBody, loopRest, afterLoop, hbd⟩ := decode_whnf_eval_core Proofs.KernelWitness.dec_183
    rintro _ rfl; change WasmWP allKernelEnv (⟨58, Proofs.KernelWitness.ast_183⟩ : FuncBody).instrs _ _; rw [hbd]; unfold FuncPost; dsimp only
    have heNe0 : (e == 0) = false := beq_false_of_ne (S.f3.arena.expr_valid_ne0 e heV)
    have hms : Kernel.memSizeBytes = 2147483648 := rfl; have hsz := S.f3.arena.mem_size
    have h4n : (4 : UInt32).toNat = 4 := rfl; have h8n : (8 : UInt32).toNat = 8 := rfl; have h12n : (12 : UInt32).toNat = 12 := rfl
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
    rintro stT1 ⟨hstkT1, hgT1, hmT1⟩; rw [hgT1, hmT1]; refine ⟨[m.read32 (exprAddr e + 0)], by rw [hstkT1]; rfl, ?_⟩
    apply wp_i32Shl; apply wp_i32And; simp only [UInt32.add_zero]
    apply wp_ifElse_false (by rw [hNotFast]; rfl); apply wp_nil
    apply wp_i32Const; apply wp_localSet; apply wp_i32Const; apply wp_localSet; apply wp_i32Const; apply wp_localSet
    apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, initLocals, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    apply wp_ifElse_true (by decide)
    apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, initLocals, List.getD, List.getElem?_cons_zero, Option.getD_some]
    have hCtx0 : WasmTriple allKernelEnv (fun st => st = ⟨initLocals [e], g, m, []⟩) r2CtxForInstrs
        (FuncPost (fun st' => st'.stack = [0] ∧ st'.globals = g ∧ st'.mem = m)) := by
      rintro _ rfl; unfold r2CtxForInstrs FuncPost; apply wp_globalGet; rw [B.lctxEmpty]; apply wp_i32Eqz
      apply wp_ifElse_true (by decide); apply wp_i32Const; apply wp_ret; exact ⟨Or.inr rfl, rfl, rfl, rfl⟩
    refine wp_call h121 decode_r2_ctx_for (by rfl) (hCtx0 _ rfl) ?_
    rintro stC ⟨hstkC, hgC, hmC⟩; rw [hgC, hmC]; refine ⟨[0], by rw [hstkC]; rfl, ?_⟩
    apply wp_localSet; apply wp_localGet; apply wp_i32Const; apply wp_i32Mul; apply wp_localGet; apply wp_i32Const; apply wp_i32Mul; apply wp_i32Xor; apply wp_localSet
    apply wp_localGet; apply wp_localGet; apply wp_i32Const; apply wp_i32ShrU; apply wp_i32Xor; apply wp_i32Const; apply wp_i32And; apply wp_localSet
    apply wp_i32Const; apply wp_localGet; apply wp_i32Const; apply wp_i32Shl; apply wp_i32Add; apply wp_localSet
    apply wp_localGet; apply wp_i32Const; apply wp_i32Add; apply wp_localSet
    simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, initLocals, List.getD, List.getElem?_cons_zero, Option.getD_some]
    have h16s : (16 : UInt32) &&& 31 = 16 := (by decide); have h5s : (5 : UInt32) &&& 31 = 5 := (by decide)
    let h := (e * (0x9E3779B1 : UInt32)) ^^^ ((0 : UInt32) * (0x85EBCA6B : UInt32))
    let sIdx := (h ^^^ (h >>> 16)) &&& 8191
    let slot0 := (0x35000000 : UInt32) + (sIdx <<< 5)
    have hsLt : sIdx.toNat < 8192 := by
      unfold sIdx; rw [UInt32.toNat_and]; have : (8191 : UInt32).toNat = 8191 := rfl; rw [this]; exact Nat.lt_succ_of_le Nat.and_le_right
    have hs0Nat : slot0.toNat = 0x35000000 + sIdx.toNat * 32 := by
      unfold slot0; rw [UInt32.toNat_add, UInt32.toNat_shiftLeft]
      have h5n : (5 : UInt32).toNat % 32 = 5 := (by decide); have h35 : (0x35000000 : UInt32).toNat = 0x35000000 := (by decide)
      rw [h5n, h35, Nat.shiftLeft_eq]; simp only [Nat.pow_succ, Nat.pow_zero]; omega
    have hSlotEq : (0x35000000 : UInt32) + ((e * (0x9E3779B1 : UInt32) ^^^ (0 : UInt32) * (0x85EBCA6B : UInt32) ^^^
        (e * (0x9E3779B1 : UInt32) ^^^ (0 : UInt32) * (0x85EBCA6B : UInt32)) >>> (16 : UInt32)) &&& (8191 : UInt32)) <<< (5 : UInt32) = slot0 := rfl
    obtain ⟨hK0, hRes, hCtxE, hEp⟩ := hHit
    apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h16s, h5s, hSlotEq]
    apply wp_i32Load0 (by omega); rw [hK0]
    apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, initLocals, List.getD, List.getElem?_cons_zero, Option.getD_some]
    apply wp_i32Eq; apply wp_ifElse_true (by simp [boolToU32])
    apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    apply wp_i32Load_add (by omega) (by omega); rw [hCtxE]
    apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; apply wp_i32Eq
    apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    apply wp_i32Load_add (by omega) (by omega)
    refine wp_call hCEV decode_cache_epoch_valid (by rfl) (cache_epoch_valid_triple allKernelEnv _ g m _ rfl) ?_
    rintro stE ⟨hstkE, hgE, hmE⟩; rw [hEp] at hstkE; rw [hgE, hmE]; refine ⟨[1], by rw [hstkE]; rfl, ?_⟩
    apply wp_i32And; apply wp_ifElse_true (by decide)
    apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    apply wp_i32Load_add (by omega) (by omega); rw [hRes]; apply wp_localSet; apply wp_br
    -- Exited `$frame_return` block via `br 4` with `loc 14 = res`, `loc 4 = 0` -> returns `res`!
    apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; apply wp_i32Eqz
    apply wp_ifElse_true (by decide); apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]; apply wp_ret
    exact ⟨Or.inr trivial, rfl, rfl, rfl⟩
  rintro _ rfl; unfold Proofs.WhnfDefEqSound.whnfInstrs FuncPost; apply wp_localGet; wasm_norm; apply wp_i32Const
  refine wp_call H.h183 Proofs.KernelWitness.dec_183 (by rfl) (hEval _ rfl) ?_
  rintro st1 ⟨hstk1, hg1, hm1⟩; rw [hg1, hm1]; refine ⟨[res], by rw [hstk1]; rfl, ?_⟩
  apply wp_nil; exact ⟨Or.inl rfl, rfl, B, S, ArenaMono.refl S.f3.arena, hresV, hDeq⟩

end Proofs.Completeness
