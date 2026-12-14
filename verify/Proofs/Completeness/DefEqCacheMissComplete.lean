import Proofs.Completeness.DefEqCacheStore

/-!
  `Proofs.Completeness.DefEqCacheMissComplete` — Real-Bytecode DefEq Cache-Miss Write Path
  in `$r2_is_def_eq_cached` (`spec_205`, 506 bytes) and `$is_def_eq_types` (`spec_204`) on
  `Generated.All.allKernelEnv` under `ArenaBudget` + `ArenaMono` + `CompleteState`.
-/

namespace Proofs.Completeness

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated.Vertical Generated.All Generated.Decoded
open Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf Proofs.VerticalMid
open VerticalSoundness Proofs.VerticalF2 VerticalSoundnessF2
open Proofs.VerticalF3 VerticalSoundnessF3 Proofs.DeclAlloc Proofs.ArenaAlloc
open Proofs.InitValid Proofs.WhnfDefEqSound

-- =============================================================================
-- 3. Complete DefEq Cache-Miss Path in `$r2_is_def_eq_cached` & `$is_def_eq_types`
-- =============================================================================

private theorem decode_r2_ctx_for2_prefix' :
    ∃ rest : List Instr, Decode.decodeBody spec_122.rawBytes =
      some ⟨3, [.globalGet 6, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] []] ++ rest⟩ := ⟨_, rfl⟩

set_option maxRecDepth 8192 in
/-- **Real-Bytecode `$r2_is_def_eq_cached` (`spec_205`) DefEq Cache-Miss Write Path** on
    `allKernelEnv`: when `e1 ≠ e2`, both way-0 and way-1 miss, and `$r2_is_def_eq_core`
    returns `[1]` under `ArenaBudget` + `ArenaMono` + `CompleteState`, executes the full
    cache-miss + 16-byte `i64` LRU eviction + store path and returns `[1]`. -/
theorem r2_is_def_eq_cached_miss_allKernelEnv
    {m g env l1 e1 l2 e2 dRem} (S : CompleteState m g env) (B : ArenaBudget m g l1 e1 dRem)
    {x1 x2 isTypes : UInt32} (hne : x1 ≠ x2) (hx1 : x1 ≠ 0) (hx2 : x2 ≠ 0)
    (h56 : m.read32 56 = 0)
    (hMiss0 : let a := if x2 < x1 then x2 else x1; let b := if x2 < x1 then x1 else x2
      DefEqWayMiss m g ((0x37000000 : UInt32) + ((defEqHashSetIdx a b) <<< 5)) a b)
    (hMiss1 : let a := if x2 < x1 then x2 else x1; let b := if x2 < x1 then x1 else x2
      DefEqWayMiss m g ((0x37000000 : UInt32) + ((defEqHashSetIdx a b) <<< 5) + 16) a b)
    (hg37 : g 37 ≠ 0)
    (hCore : let a := if x2 < x1 then x2 else x1; let b := if x2 < x1 then x1 else x2
      ∀ (m1 : ByteMem) (_B1 : ArenaBudget m1 (setAt g 37 (g 37 + 1)) l1 e1 dRem)
        (S1 : CompleteState m1 (setAt g 37 (g 37 + 1)) env),
        ArenaMono S.f3.arena S1.f3.arena →
        WasmTriple allKernelEnv (fun st => st = ⟨initLocals [a, b, isTypes], setAt g 37 (g 37 + 1), m1, []⟩)
          body_r2_is_def_eq_core.instrs
          (FuncPost (fun st' => st'.stack = [1] ∧ st'.globals 37 = g 37 + 1 ∧
            ArenaBudget st'.mem st'.globals l2 e2 dRem ∧
            ∃ S2 : CompleteState st'.mem st'.globals env, ArenaMono S1.f3.arena S2.f3.arena))) :
    WasmTriple allKernelEnv (fun st => st = ⟨initLocals [x1, x2, isTypes], g, m, []⟩)
      body_r2_is_def_eq_cached.instrs
      (FuncPost (fun st' => st'.stack = [1] ∧ ArenaBudget st'.mem st'.globals l2 e2 dRem ∧
        ∃ S2 : CompleteState st'.mem st'.globals env, ArenaMono S.f3.arena S2.f3.arena)) := by
  have h7 : allKernelEnv FuncId.stat_inc = some { numParams := 1, numResults := 0, rawBytes := rawBody_stat_inc } := rfl
  have h122 : allKernelEnv FuncId.r2_ctx_for2 = some spec_122 := rfl
  have h202 : allKernelEnv FuncId.r2_is_def_eq_core = some spec_202 := rfl
  have hCEV : allKernelEnv FuncId.cache_epoch_valid = some { numParams := 1, numResults := 1, rawBytes := rawBody_cache_epoch_valid } := rfl
  have hCtx2 : ∀ (mC : ByteMem) (gC : Nat → UInt32) (a b : UInt32), gC 6 = 0 →
      ∃ body : FuncBody, Decode.decodeBody spec_122.rawBytes = some body ∧
        WasmTriple allKernelEnv (fun st => st = ⟨initLocals [a, b], gC, mC, []⟩) body.instrs
          (FuncPost (fun st' => st'.stack = [0] ∧ st'.globals = gC ∧ st'.mem = mC)) := by
    intro mC gC a b hg6; obtain ⟨rest, hdec⟩ := decode_r2_ctx_for2_prefix'; refine ⟨_, hdec, ?_⟩
    rintro _ rfl; simp only [List.cons_append, List.nil_append]; unfold FuncPost
    apply wp_globalGet; rw [hg6]; apply wp_i32Eqz; apply wp_ifElse_true (by decide); apply wp_i32Const; apply wp_ret
    exact ⟨Or.inr rfl, rfl, rfl, rfl⟩
  have hStat : ∀ (mS : ByteMem) (gS : Nat → UInt32), Kernel.memSizeBytes ≤ mS.sizeBytes →
      WasmTriple allKernelEnv (fun st => st = ⟨initLocals [28], gS, mS, []⟩)
        [.localGet 0, .localGet 0, .i32Load 2 0, .i32Const 1, .i32Add, .i32Store 2 0]
        (FuncPost (fun st' => st'.stack = [] ∧ st'.globals = gS ∧ st'.mem.sizeBytes = mS.sizeBytes ∧
          ∀ x : UInt32, (x.toNat < 0x18 ∨ 0x2C ≤ x.toNat) → st'.mem.read8 x = mS.read8 x)) := by
    intro mS gS hszS; rintro _ rfl; unfold FuncPost; have hms : Kernel.memSizeBytes = 2147483648 := rfl
    have h28 : (28 : UInt32).toNat = 28 := rfl
    apply wp_localGet; apply wp_localGet; wasm_norm; apply wp_i32Load0 (by omega); apply wp_i32Const; apply wp_i32Add
    apply wp_i32Store0 (by omega); intro m' hm'; apply wp_nil
    exact ⟨Or.inl rfl, rfl, rfl, ByteMem.store32_sizeBytes hm', fun x hx =>
      ByteMem.read8_store32_disjoint hm' (by omega) (by omega)⟩
  rintro _ rfl; unfold body_r2_is_def_eq_cached FuncPost; dsimp only; have hms : Kernel.memSizeBytes = 2147483648 := rfl
  apply wp_i32Const
  refine wp_call h7 decode_stat_inc (by rfl) (hStat m g S.f3.arena.mem_size _ rfl) ?_
  rintro st1 ⟨_, hg1, hsz1, hmem1⟩; rw [hg1]; refine ⟨[], by simp [takeResults], ?_⟩
  have hscr1 : ∀ x : UInt32, ¬ WhnfScratchRegion x.toNat → st1.mem.read8 x = m.read8 x := fun x hx =>
    hmem1 x (by unfold WhnfScratchRegion at hx; omega)
  obtain ⟨B1, S1, hMono1⟩ := completeState_of_whnf_scratch_mod S B hsz1 hscr1 (fun _ _ _ _ _ => rfl)
  have h56' : st1.mem.read32 56 = 0 := by
    have ⟨hcore, _, _, _, _⟩ := memAgreeOn_of_scratch hscr1
    rw [(read32_eq_of_memAgreeOn hcore (c := 56) (by decide) (by decide) (by decide)).symm, h56]
  have h56n : (56 : UInt32).toNat = 56 := rfl
  apply wp_i32Const; apply wp_i32Load0 (by rw [hsz1, h56n]; have := S.f3.arena.mem_size; omega); rw [h56']
  apply wp_localSet; apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
  apply wp_ifElse_false (by decide); apply wp_nil
  apply wp_localGet; apply wp_localGet; wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  apply wp_i32Eq; apply wp_ifElse_false (by simp [beq_false_of_ne hne, boolToU32]); apply wp_nil
  apply wp_localGet; apply wp_i32Eqz; apply wp_localGet; apply wp_i32Eqz; apply wp_i32Or; wasm_norm
  simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  apply wp_ifElse_false (by simp [beq_false_of_ne hx1, beq_false_of_ne hx2, boolToU32]); apply wp_nil
  let a := if x2 < x1 then x2 else x1; let b := if x2 < x1 then x1 else x2
  have hSwap : WasmWP allKernelEnv
      [.localGet 0, .localGet 1, .i32GtU, .ifElse .empty [.localGet 0, .localSet 10, .localGet 1, .localSet 0, .localGet 10, .localSet 1] []]
      ⟨setAt (initLocals [x1, x2, isTypes]) 10 0, g, st1.mem, []⟩
      (fun c stS => c = .normal ∧ stS.stack = [] ∧ stS.globals = g ∧ stS.mem = st1.mem ∧
        stS.locals 0 = a ∧ stS.locals 1 = b ∧ stS.locals 2 = isTypes) := by
    apply wp_localGet; apply wp_localGet; wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; apply wp_i32GtU
    by_cases hgt : x2 < x1
    · apply wp_ifElse_true (by simp [hgt, boolToU32])
      apply wp_localGet; apply wp_localSet; apply wp_localGet; apply wp_localSet; apply wp_localGet; apply wp_localSet; apply wp_nil; apply wp_nil
      exact ⟨rfl, rfl, rfl, rfl, by simp [a, hgt, setAt, initLocals], by simp [b, hgt, setAt, initLocals], by simp [setAt, initLocals]⟩
    · apply wp_ifElse_false (by simp [hgt, boolToU32]); apply wp_nil; apply wp_nil
      exact ⟨rfl, rfl, rfl, rfl, by simp [a, hgt, setAt, initLocals], by simp [b, hgt, setAt, initLocals], by simp [setAt, initLocals]⟩
  refine wp_seq (is1 := [.localGet 0, .localGet 1, .i32GtU, .ifElse .empty [.localGet 0, .localSet 10, .localGet 1, .localSet 0, .localGet 10, .localSet 1] []]) (wp_conseq hSwap ?_)
  rintro c ⟨slS, gS, mS, ssS⟩ ⟨rfl, hssS, hgS, hmS, hl0, hl1, hl2⟩
  dsimp only at hssS hgS hmS hl0 hl1 hl2; cases hssS; cases hgS; cases hmS
  apply wp_localGet; apply wp_localGet; rw [hl0, hl1]
  obtain ⟨bodyC2, hDecC2, hC2Tr⟩ := hCtx2 st1.mem g a b B1.lctxEmpty
  refine wp_call h122 hDecC2 (by rfl) (hC2Tr _ rfl) ?_
  rintro stC2 ⟨hstkC2, hgC2, hmC2⟩; rw [hgC2, hmC2]; refine ⟨[0], by simp [hstkC2, spec_122, takeResults], ?_⟩
  apply wp_localSet; apply wp_globalGet; apply wp_localSet
  apply wp_localGet; apply wp_i32Const; apply wp_i32Mul; apply wp_localGet; apply wp_i32Const; apply wp_i32Mul; apply wp_i32Xor
  apply wp_localGet; apply wp_i32Const; apply wp_i32Mul; apply wp_i32Xor; apply wp_localSet
  apply wp_localGet; apply wp_localGet; apply wp_i32Const; apply wp_i32ShrU; apply wp_i32Xor; apply wp_i32Const; apply wp_i32And; apply wp_localSet
  apply wp_i32Const; apply wp_localGet; apply wp_i32Const; apply wp_i32Shl; apply wp_i32Add; apply wp_localSet
  apply wp_localGet; apply wp_i32Const; apply wp_i32Add; apply wp_localSet
  simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl0, hl1]
  have h16s : (16 : UInt32) &&& 31 = 16 := (by decide); have h5s : (5 : UInt32) &&& 31 = 5 := (by decide); have h2s : (2 : UInt32) &&& 31 = 2 := (by decide)
  have h4n : (4 : UInt32).toNat = 4 := rfl; have h8n : (8 : UInt32).toNat = 8 := rfl; have h12n : (12 : UInt32).toNat = 12 := rfl; have h16n : (16 : UInt32).toNat = 16 := rfl
  let sIdx := defEqHashSetIdx a b; let slot0 := (0x37000000 : UInt32) + (sIdx <<< 5); let slot1 := slot0 + 16
  have hltS : sIdx.toNat < 4096 := defEqHashSetIdx_lt a b
  have hSlot0Nat : slot0.toNat = 0x37000000 + sIdx.toNat * 32 := by
    unfold slot0; rw [UInt32.toNat_add, UInt32.toNat_shiftLeft]
    have h5n : (5 : UInt32).toNat % 32 = 5 := (by decide); have h37 : (0x37000000 : UInt32).toNat = 0x37000000 := (by decide)
    rw [h5n, h37, Nat.shiftLeft_eq]; simp only [Nat.pow_succ, Nat.pow_zero]; omega
  have hSlot1Nat : (slot0 + 16).toNat = slot0.toNat + 16 := by rw [UInt32.toNat_add, h16n, Nat.mod_eq_of_lt (by omega)]
  have hSlot1Nat' : slot1.toNat = slot0.toNat + 16 := hSlot1Nat
  have hSlotEq : (0x37000000 : UInt32) + (((a * (0x9E3779B1 : UInt32) ^^^ b * (0x85EBCA6B : UInt32) ^^^ (0 : UInt32) * (0xC2B2AE35 : UInt32)) ^^^
      (a * (0x9E3779B1 : UInt32) ^^^ b * (0x85EBCA6B : UInt32) ^^^ (0 : UInt32) * (0xC2B2AE35 : UInt32)) >>> (16 : UInt32)) &&& (4095 : UInt32)) <<< (5 : UInt32) = slot0 := rfl
  have hReadMem : ∀ (addr : UInt32), 0x37000000 ≤ addr.toNat → addr.toNat + 4 ≤ 0x37200000 → st1.mem.read32 addr = m.read32 addr := by
    intro addr ha1 ha2
    have hdisj : ∀ k : UInt32, k.toNat < 4 → st1.mem.read8 (addr + k) = m.read8 (addr + k) := fun k hk =>
      hmem1 _ (Or.inr (by rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega))
    unfold ByteMem.read32; have h0 := hdisj 0 (by decide); simp only [UInt32.add_zero] at h0
    rw [h0, hdisj 1 (by decide), hdisj 2 (by decide), hdisj 3 (by decide)]
  -- Way 0 miss
  apply wp_localGet; simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h16s, h5s, hSlotEq]
  apply wp_i32Load_add (by omega) (by rw [hsz1]; have := S.f3.arena.mem_size; omega)
  rw [hReadMem (slot0 + 12) (by rw [UInt32.toNat_add, h12n, Nat.mod_eq_of_lt (by omega)]; omega) (by rw [UInt32.toNat_add, h12n, Nat.mod_eq_of_lt (by omega)]; omega)]
  apply wp_localSet; apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]; apply wp_i32Const; apply wp_i32ShrU; rw [h2s]
  refine wp_call hCEV decode_cache_epoch_valid (by rfl) (cache_epoch_valid_triple allKernelEnv _ g st1.mem _ rfl) ?_
  rintro stE0 ⟨hstkE0, hgE0, hmE0⟩; rw [hgE0, hmE0]; refine ⟨[boolToU32 (cacheEpochValid g _)], by rw [hstkE0]; rfl, ?_⟩
  apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]; apply wp_i32Const; apply wp_i32And; apply wp_i32Const; apply wp_i32Ne; apply wp_i32And
  apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  apply wp_i32Load0 (by rw [hsz1]; have := S.f3.arena.mem_size; omega); rw [hReadMem slot0 (by omega) (by omega)]
  apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl0]; apply wp_i32Eq
  apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  apply wp_i32Load_add (by omega) (by rw [hsz1]; have := S.f3.arena.mem_size; omega)
  rw [hReadMem (slot0 + 4) (by rw [UInt32.toNat_add, h4n, Nat.mod_eq_of_lt (by omega)]; omega) (by rw [UInt32.toNat_add, h4n, Nat.mod_eq_of_lt (by omega)]; omega)]
  apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl1]; apply wp_i32Eq
  apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  apply wp_i32Load_add (by omega) (by rw [hsz1]; have := S.f3.arena.mem_size; omega)
  rw [hReadMem (slot0 + 8) (by rw [UInt32.toNat_add, h8n, Nat.mod_eq_of_lt (by omega)]; omega) (by rw [UInt32.toNat_add, h8n, Nat.mod_eq_of_lt (by omega)]; omega)]
  apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; apply wp_i32Eq
  apply wp_i32And; apply wp_i32And; apply wp_i32And
  apply wp_ifElse_false (defeq_way_check_false hMiss0); apply wp_nil
  -- Way 1 miss
  apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  apply wp_i32Load_add (by omega) (by rw [hsz1]; have := S.f3.arena.mem_size; omega)
  rw [hReadMem (slot1 + 12) (by rw [UInt32.toNat_add, h12n, Nat.mod_eq_of_lt (by omega)]; omega) (by rw [UInt32.toNat_add, h12n, Nat.mod_eq_of_lt (by omega)]; omega)]
  apply wp_localSet; apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]; apply wp_i32Const; apply wp_i32ShrU; rw [h2s]
  refine wp_call hCEV decode_cache_epoch_valid (by rfl) (cache_epoch_valid_triple allKernelEnv _ g st1.mem _ rfl) ?_
  rintro stE1 ⟨hstkE1, hgE1, hmE1⟩; rw [hgE1, hmE1]; refine ⟨[boolToU32 (cacheEpochValid g _)], by rw [hstkE1]; rfl, ?_⟩
  apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]; apply wp_i32Const; apply wp_i32And; apply wp_i32Const; apply wp_i32Ne; apply wp_i32And
  apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  apply wp_i32Load0 (by rw [hsz1]; have := S.f3.arena.mem_size; omega); rw [hReadMem slot1 (by omega) (by omega)]
  apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl0]; apply wp_i32Eq
  apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  apply wp_i32Load_add (by omega) (by rw [hsz1]; have := S.f3.arena.mem_size; omega)
  rw [hReadMem (slot1 + 4) (by rw [UInt32.toNat_add, h4n, Nat.mod_eq_of_lt (by omega)]; omega) (by rw [UInt32.toNat_add, h4n, Nat.mod_eq_of_lt (by omega)]; omega)]
  apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl1]; apply wp_i32Eq
  apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  apply wp_i32Load_add (by omega) (by rw [hsz1]; have := S.f3.arena.mem_size; omega)
  rw [hReadMem (slot1 + 8) (by rw [UInt32.toNat_add, h8n, Nat.mod_eq_of_lt (by omega)]; omega) (by rw [UInt32.toNat_add, h8n, Nat.mod_eq_of_lt (by omega)]; omega)]
  apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; apply wp_i32Eq
  apply wp_i32And; apply wp_i32And; apply wp_i32And
  apply wp_ifElse_false (defeq_way_check_false hMiss1); apply wp_nil
  -- `loc 11 := -1`, skip `callIndirect` since `g 37 ≠ 0`, call `$r2_is_def_eq_core`
  apply wp_i32Const; apply wp_localSet; apply wp_localGet; apply wp_i32Eqz; apply wp_globalGet; apply wp_i32Eqz; apply wp_i32And
  simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  apply wp_ifElse_false (by rw [beq_false_of_ne hg37]; simp [boolToU32]); apply wp_nil
  apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]; apply wp_i32Const; apply wp_i32LtS
  apply wp_ifElse_true (by decide)
  apply wp_globalGet; apply wp_i32Const; apply wp_i32Add; apply wp_globalSet
  apply wp_localGet; apply wp_localGet; apply wp_localGet
  simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl0, hl1, hl2]
  obtain ⟨B1', S1', hMono1'⟩ := completeState_setAt37 S1 B1 (g 37 + 1)
  refine wp_call h202 decode_r2_is_def_eq_core_eq (by rfl) (hCore st1.mem B1' S1' (hMono1.trans hMono1') _ rfl) ?_
  rintro stC ⟨hstkC, _, BC, SC, hMonoC⟩; refine ⟨[1], by simp [hstkC, spec_202, takeResults], ?_⟩
  apply wp_localSet; apply wp_globalGet; apply wp_i32Const; apply wp_i32Sub; apply wp_globalSet; apply wp_nil
  obtain ⟨BC', SC', hMonoC'⟩ := completeState_setAt37 SC BC (stC.globals 37 - 1)
  -- Cache store condition & 3-way LRU write
  apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
  apply wp_i32Const; apply wp_i32Load0 (by rw [h56n]; have := SC'.f3.arena.mem_size; omega)
  apply wp_i32Const; apply wp_i32Ne; apply wp_i32Or
  apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; apply wp_i32Eqz
  apply wp_localGet; apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl0, hl1]
  obtain ⟨bodyC2', hDecC2', hC2Tr'⟩ := hCtx2 stC.mem (setAt stC.globals 37 (stC.globals 37 - 1)) a b BC'.lctxEmpty
  refine wp_call h122 hDecC2' (by rfl) (hC2Tr' _ rfl) ?_
  rintro stC2' ⟨hstkC2', hgC2', hmC2'⟩; rw [hgC2', hmC2']; refine ⟨[0], by simp [hstkC2', spec_122, takeResults], ?_⟩
  apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  apply wp_i32Eq; apply wp_i32Or; apply wp_i32And
  have hStoreCond : (((1 : UInt32) ||| boolToU32 (stC.mem.read32 56 != 1)) &&& (boolToU32 true ||| boolToU32 true) != 0) = true := by
    cases (stC.mem.read32 56 != 1) <;> decide
  apply wp_ifElse_true hStoreCond; dsimp only [List.append]
  refine wp_conseq (defeq_cache_store_block_wp (a := a) (b := b) (slot0 := slot0) (slot1 := slot1)
    SC'.f3.arena.mem_size (by omega) (by omega) rfl
    (by simp [setAt, hl0]) (by simp [setAt, hl1]) (by simp [setAt]) (by simp [setAt, slot1])
    (by simp [setAt]) (by simp [setAt])) ?_
  rintro c ⟨slW, gW, mW, ssW⟩ ⟨rfl, hstkW, hl11W, hgW, hszW, hscrW⟩
  dsimp only at hstkW hl11W hgW hszW hscrW; cases hstkW; cases hgW
  obtain ⟨BW, SW, hMonoW⟩ := completeState_of_whnf_scratch_mod SC' BC' hszW hscrW (fun _ _ _ _ _ => rfl)
  apply wp_localGet; rw [hl11W]; apply wp_nil
  exact ⟨Or.inl rfl, rfl, BW, SW, ((hMono1.trans hMono1').trans hMonoC).trans (hMonoC'.trans hMonoW)⟩

set_option maxRecDepth 8192 in
/-- **Real-Bytecode `$is_def_eq_types` (`spec_204`) DefEq Cache-Miss Write Path** on `allKernelEnv`. -/
theorem is_def_eq_types_miss_allKernelEnv
    {m g env l1 e1 l2 e2 dRem} (S : CompleteState m g env) (B : ArenaBudget m g l1 e1 dRem)
    {x1 x2 : UInt32} (hne : x1 ≠ x2) (hx1 : x1 ≠ 0) (hx2 : x2 ≠ 0)
    (h56 : m.read32 56 = 0)
    (hMiss0 : let a := if x2 < x1 then x2 else x1; let b := if x2 < x1 then x1 else x2
      DefEqWayMiss m g ((0x37000000 : UInt32) + ((defEqHashSetIdx a b) <<< 5)) a b)
    (hMiss1 : let a := if x2 < x1 then x2 else x1; let b := if x2 < x1 then x1 else x2
      DefEqWayMiss m g ((0x37000000 : UInt32) + ((defEqHashSetIdx a b) <<< 5) + 16) a b)
    (hg37 : g 37 ≠ 0)
    (hCore : let a := if x2 < x1 then x2 else x1; let b := if x2 < x1 then x1 else x2
      ∀ (m1 : ByteMem) (_B1 : ArenaBudget m1 (setAt g 37 (g 37 + 1)) l1 e1 dRem)
        (S1 : CompleteState m1 (setAt g 37 (g 37 + 1)) env),
        ArenaMono S.f3.arena S1.f3.arena →
        WasmTriple allKernelEnv (fun st => st = ⟨initLocals [a, b, 1], setAt g 37 (g 37 + 1), m1, []⟩)
          body_r2_is_def_eq_core.instrs
          (FuncPost (fun st' => st'.stack = [1] ∧ st'.globals 37 = g 37 + 1 ∧
            ArenaBudget st'.mem st'.globals l2 e2 dRem ∧
            ∃ S2 : CompleteState st'.mem st'.globals env, ArenaMono S1.f3.arena S2.f3.arena))) :
    WasmTriple allKernelEnv (fun st => st = ⟨initLocals [x1, x2], g, m, []⟩)
      body_is_def_eq_types.instrs
      (FuncPost (fun st' => st'.stack = [1] ∧ ArenaBudget st'.mem st'.globals l2 e2 dRem ∧
        ∃ S2 : CompleteState st'.mem st'.globals env, ArenaMono S.f3.arena S2.f3.arena)) := by
  have h205 : allKernelEnv FuncId.r2_is_def_eq_cached = some spec_205 := rfl
  rintro _ rfl; unfold body_is_def_eq_types FuncPost; dsimp only
  apply wp_localGet; apply wp_localGet; apply wp_i32Const; wasm_norm
  refine wp_call h205 decode_r2_is_def_eq_cached_eq (by rfl)
    (r2_is_def_eq_cached_miss_allKernelEnv S B hne hx1 hx2 h56 hMiss0 hMiss1 hg37 hCore _ rfl) ?_
  rintro st1 ⟨hstk1, hB1, S1, hMono1⟩; refine ⟨[1], by simp [hstk1, spec_205, takeResults], ?_⟩
  apply wp_nil; exact ⟨Or.inl rfl, rfl, hB1, S1, hMono1⟩

end Proofs.Completeness
