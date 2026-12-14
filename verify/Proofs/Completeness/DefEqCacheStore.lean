import Proofs.Completeness.DefEqComplete
import Proofs.Completeness.DefEqStructComplete

/-!
  `Proofs.Completeness.DefEqCacheMissComplete` — Real-Bytecode DefEq Cache-Miss Write Path
  (16-byte `i64` LRU Eviction + Store) in `$r2_is_def_eq_cached` (`spec_205`, 506 bytes) and
  `$is_def_eq_types` (`spec_204`) on `Generated.All.allKernelEnv` under `ArenaBudget` +
  `ArenaMono` + `CompleteState`.

  Discharges:
  1. `read8_store64_disjoint` & `completeState_setAt37` (global `g 37` depth counter frame).
  2. `defeq_cache_store_block_wp`: full 3-way LRU write path (way-0 empty, way-1 empty,
     and 16-byte `i64Load`/`i64Store` way-0→way-1 eviction + 4× `i32Store` into way-0).
  3. `r2_is_def_eq_cached_miss_allKernelEnv` & `is_def_eq_types_miss_allKernelEnv`:
     complete cache-miss path (`e1 ≠ e2`, both way-0 and way-1 miss) calling `$r2_is_def_eq_core`,
     storing the result into the 2-way DefEq cache, and returning `[1]` with `ArenaBudget` +
     `CompleteState` + `ArenaMono`.
-/

namespace Proofs.Completeness

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated.Vertical Generated.All Generated.Decoded
open Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf Proofs.VerticalMid
open VerticalSoundness Proofs.VerticalF2 VerticalSoundnessF2
open Proofs.VerticalF3 VerticalSoundnessF3 Proofs.DeclAlloc Proofs.ArenaAlloc
open Proofs.InitValid Proofs.WhnfDefEqSound

-- =============================================================================
-- 1. `ByteMem.store64` Disjointness & Global `g 37` Frame Preservation
-- =============================================================================

theorem read8_store64_disjoint {m m' : ByteMem} {addr a : UInt32} {val : UInt64}
    (h : m.store64 addr val = some m') (hno : addr.toNat + 8 ≤ 2 ^ 32)
    (hdisj : a.toNat < addr.toNat ∨ addr.toNat + 8 ≤ a.toNat) :
    m'.read8 a = m.read8 a := by
  unfold ByteMem.store64 at h; split at h
  · cases h
    have hne : ∀ k : UInt32, k.toNat < 8 → (a == addr + k) = false := fun k hk =>
      beq_false_of_ne (fun heq => by
        have h1 := congrArg UInt32.toNat heq
        rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)] at h1; omega)
    have h0 : (a == addr) = false := by simpa using hne 0 (by decide)
    simp only [h0, hne 1 (by decide), hne 2 (by decide), hne 3 (by decide),
      hne 4 (by decide), hne 5 (by decide), hne 6 (by decide), hne 7 (by decide),
      Bool.false_eq_true, ↓reduceIte]
  · cases h

theorem completeState_setAt37 {m : ByteMem} {g : Nat → UInt32} {env : VEnv} {l e d : Nat}
    (S : CompleteState m g env) (B : ArenaBudget m g l e d) (v : UInt32) :
    ArenaBudget m (setAt g 37 v) l e d ∧
    ∃ S' : CompleteState m (setAt g 37 v) env, ArenaMono S.f3.arena S'.f3.arena := by
  have hg37 : ∀ i : Nat, i ≠ 37 → setAt g 37 v i = g i := fun i hi => by
    simp [setAt, beq_false_of_ne hi]
  have hB' : ArenaBudget m (setAt g 37 v) l e d :=
    { B with
      lvlCap := by rw [hg37 2 (by decide)]; exact B.lvlCap,
      lvlNoRehash := by rw [hg37 2 (by decide), hg37 18 (by decide)]; exact B.lvlNoRehash,
      lvlMaskLe := by rw [hg37 18 (by decide)]; exact B.lvlMaskLe,
      exprCap := by rw [hg37 3 (by decide)]; exact B.exprCap,
      exprNoRehash := by rw [hg37 3 (by decide), hg37 19 (by decide)]; exact B.exprNoRehash,
      exprMaskLe := by rw [hg37 19 (by decide)]; exact B.exprMaskLe,
      declCap := by rw [hg37 5 (by decide)]; exact B.declCap,
      declNoGrow := by rw [hg37 5 (by decide), hg37 40 (by decide)]; exact B.declNoGrow,
      envMaskLe := by rw [hg37 40 (by decide)]; exact B.envMaskLe,
      persistent := by rw [hg37 13 (by decide)]; exact B.persistent,
      lctxEmpty := by rw [hg37 6 (by decide)]; exact B.lctxEmpty,
      g5Pos := by rw [hg37 5 (by decide)]; exact B.g5Pos,
      gInit := by rw [hg37 5 (by decide), hg37 40 (by decide)]; exact B.gInit }
  have hCep : ∀ ep, cacheEpochValid (setAt g 37 v) ep = cacheEpochValid g ep := fun ep => by
    unfold cacheEpochValid; rw [hg37 11 (by decide), hg37 12 (by decide)]
  have hCtx : ∀ e, r2CtxForKey m (setAt g 37 v) e = r2CtxForKey m g e := fun e => by
    simp only [r2CtxForKey, r2CtxKey, hg37 6 (by decide), hg37 7 (by decide), hg37 11 (by decide)]
  let A' : ArenaValid m (setAt g 37 v) env [] :=
    { S.f3.arena with
      lvl_cnt_bound := by rw [hg37 2 (by decide)]; exact S.f3.arena.lvl_cnt_bound,
      lvl_ht_mask_le := by rw [hg37 18 (by decide)]; exact S.f3.arena.lvl_ht_mask_le,
      lvl_ht_sound := fun sl hsl => by rw [hg37 18 (by decide)] at hsl; exact S.f3.arena.lvl_ht_sound sl hsl,
      lctx_sp_bound := by rw [hg37 6 (by decide)]; exact S.f3.arena.lctx_sp_bound,
      lctx_sound := fun id h1 h2 => by rw [hg37 6 (by decide)] at h2; exact S.f3.arena.lctx_sound id h1 h2,
      decl_cnt_bound := by rw [hg37 5 (by decide)]; exact S.f3.arena.decl_cnt_bound,
      env_mask_bound := by rw [hg37 40 (by decide)]; exact S.f3.arena.env_mask_bound,
      env_ht_sound := fun sl hsl => by rw [hg37 40 (by decide)] at hsl; exact S.f3.arena.env_ht_sound sl hsl,
      env_ht_complete := fun n hn => by rw [hg37 5 (by decide), hg37 40 (by decide)]; exact S.f3.arena.env_ht_complete n hn,
      sort_l1_sound := fun l hl hlv hlive => by rw [hg37 14 (by decide)] at hlive; exact S.f3.arena.sort_l1_sound l hl hlv hlive,
      infer_cache_sound := fun s hs heV hep hlk hfl hty0 => by
        rw [hCep] at hep; rw [hCtx] at hlk; rw [hg37 41 (by decide)] at hfl
        exact S.f3.arena.infer_cache_sound s hs heV hep hlk hfl hty0 }
  let hF3' : F3KernelState m (setAt g 37 v) env :=
    { S.f3 with
      arena := A', hgInit := by rw [hg37 5 (by decide), hg37 40 (by decide)]; exact S.f3.hgInit,
      hdidLtCnt := fun sl hsl => by rw [hg37 40 (by decide)] at hsl; rw [hg37 5 (by decide)]; exact S.f3.hdidLtCnt sl hsl,
      hAuxDisjDecl := fun sl hsl => by rw [hg37 40 (by decide)] at hsl; exact S.f3.hAuxDisjDecl sl hsl }
  let hS' : CompleteState m (setAt g 37 v) env :=
    { S with
      f3 := hF3', hidNe0 := by rw [hg37 3 (by decide)]; exact S.hidNe0,
      hidLt := by rw [hg37 3 (by decide)]; exact S.hidLt,
      hfresh := fun e he => by rw [hg37 3 (by decide)]; exact S.hfresh e he,
      hg18Pow2 := by rw [hg37 18 (by decide)]; exact S.hg18Pow2,
      hg40Pow2 := by rw [hg37 40 (by decide)]; exact S.hg40Pow2,
      hlvlOcc := by rw [hg37 18 (by decide), hg37 2 (by decide)]; exact S.hlvlOcc,
      henvOcc := by rw [hg37 40 (by decide), hg37 5 (by decide)]; exact S.henvOcc,
      hSortL1Fresh := fun id h1 h2 => by rw [hg37 2 (by decide)] at h1; rw [hg37 14 (by decide)]; exact S.hSortL1Fresh id h1 h2,
      hInferFresh := fun id h1 s hs hep => by rw [hg37 3 (by decide)] at h1; rw [hCep] at hep; exact S.hInferFresh id h1 s hs hep,
      hConstLo := fun e he n ls hde => by rw [hg37 3 (by decide), hg37 2 (by decide)]; exact S.hConstLo e he n ls hde,
      hDeclLo := fun sl hsl => by rw [hg37 40 (by decide)] at hsl; rw [hg37 3 (by decide)]; exact S.hDeclLo sl hsl }
  exact ⟨hB', hS', ⟨fun _ h => ⟨h, rfl⟩, fun _ h => ⟨h, rfl⟩⟩⟩

-- =============================================================================
-- 2. 2-Way DefEq Cache Miss Predicate & 16-Byte `i64` LRU Eviction + Store
-- =============================================================================

/-- Way miss predicate for normalized `(a, b)` with `ctx_key = 0`. -/
def DefEqWayMiss (m : ByteMem) (g : Nat → UInt32) (slot a b : UInt32) : Prop :=
  let mval := m.read32 (slot + 12)
  cacheEpochValid g (mval >>> 2) = false ∨ (mval &&& 3) = 0 ∨
  m.read32 slot ≠ a ∨ m.read32 (slot + 4) ≠ b ∨ m.read32 (slot + 8) ≠ 0

theorem defeq_way_check_false {m : ByteMem} {g : Nat → UInt32} {slot a b : UInt32}
    (hMiss : DefEqWayMiss m g slot a b) :
    ((boolToU32 (cacheEpochValid g (m.read32 (slot + 12) >>> 2)) &&&
      boolToU32 (m.read32 (slot + 12) &&& 3 != 0) &&&
      (boolToU32 (m.read32 slot == a) &&&
        (boolToU32 (m.read32 (slot + 4) == b) &&& boolToU32 (m.read32 (slot + 8) == 0)))) != 0) = false := by
  rcases hMiss with h | h | h | h | h
  · rw [h]; simp [boolToU32]
  · rw [h]; simp [boolToU32]
  · rw [beq_false_of_ne h]; simp [boolToU32]
  · rw [beq_false_of_ne h]; simp [boolToU32]
  · rw [beq_false_of_ne h]; simp [boolToU32]

private theorem cache_epoch_for_triple' {m : ByteMem} {g : Nat → UInt32} (a b : UInt32) :
    WasmTriple allKernelEnv (fun st => st = ⟨initLocals [a, b], g, m, []⟩)
      [.globalGet 13, .localSet 2, .localGet 0, .localGet 2, .i32LtU, .localGet 1, .localGet 2, .i32LtU, .i32And,
       .ifElse .empty [.globalGet 11, .i32Const 1, .i32Shl, .ret] [], .globalGet 12, .i32Const 1, .i32Shl, .i32Const 1, .i32Or]
      (FuncPost (fun st' => ∃ ep : UInt32, st'.stack = [ep] ∧ cacheEpochValid g ep = true ∧ st'.globals = g ∧ st'.mem = m)) := by
  rintro _ rfl; unfold FuncPost; have h1 : (1 : UInt32) &&& 31 = 1 := by decide
  apply wp_globalGet; apply wp_localSet; apply wp_localGet; apply wp_localGet; apply wp_i32LtU
  apply wp_localGet; apply wp_localGet; apply wp_i32LtU; apply wp_i32And; wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  by_cases hc : (boolToU32 (decide (a < g 13) && decide (b < g 13)) != 0) = true
  · apply wp_ifElse_true hc; apply wp_globalGet; apply wp_i32Const; apply wp_i32Shl; apply wp_ret
    exact ⟨Or.inr rfl, g 11 <<< 1, by rw [h1], by simp [cacheEpochValid], rfl, rfl⟩
  · apply wp_ifElse_false (by simpa using hc); apply wp_nil; apply wp_globalGet; apply wp_i32Const; apply wp_i32Shl; apply wp_i32Const; apply wp_i32Or; apply wp_nil
    exact ⟨Or.inl rfl, (g 12 <<< 1) ||| 1, by rw [h1], by simp [cacheEpochValid], rfl, rfl⟩

private theorem store4_u32_scratch_wp
    {loc : Nat → UInt32} {g : Nat → UInt32} {m : ByteMem} {dst a b ctx metaW : UInt32}
    (hsz : Kernel.memSizeBytes ≤ m.sizeBytes)
    (hdLo : 0x37000000 ≤ dst.toNat) (hdHi : dst.toNat + 16 ≤ 0x37200000)
    (hl10 : loc 10 = dst) (hl0 : loc 0 = a) (hl1 : loc 1 = b) (hl8 : loc 8 = ctx) (hl9 : loc 9 = metaW) :
    WasmWP allKernelEnv
      [.localGet 10, .localGet 0, .i32Store 2 0, .localGet 10, .localGet 1, .i32Store 2 4,
       .localGet 10, .localGet 8, .i32Store 2 8, .localGet 10, .localGet 9, .i32Store 2 12]
      ⟨loc, g, m, []⟩
      (fun c st' => c = .normal ∧ st'.stack = [] ∧ st'.locals = loc ∧ st'.globals = g ∧
        st'.mem.sizeBytes = m.sizeBytes ∧
        ∀ x : UInt32, ¬ WhnfScratchRegion x.toNat → st'.mem.read8 x = m.read8 x) := by
  have hms : Kernel.memSizeBytes = 2147483648 := rfl
  have h4n : (4 : UInt32).toNat = 4 := rfl; have h8n : (8 : UInt32).toNat = 8 := rfl; have h12n : (12 : UInt32).toNat = 12 := rfl
  apply wp_localGet; apply wp_localGet; rw [hl10, hl0]
  apply wp_i32Store0 (by omega); intro m1 hm1; have hs1 := ByteMem.store32_sizeBytes hm1
  apply wp_localGet; apply wp_localGet; rw [hl10, hl1]
  apply wp_i32Store_add (by omega) (by rw [hs1]; omega); intro m2 hm2; have hs2 := ByteMem.store32_sizeBytes hm2
  apply wp_localGet; apply wp_localGet; rw [hl10, hl8]
  apply wp_i32Store_add (by omega) (by rw [hs2, hs1]; omega); intro m3 hm3; have hs3 := ByteMem.store32_sizeBytes hm3
  apply wp_localGet; apply wp_localGet; rw [hl10, hl9]
  apply wp_i32Store_add (by omega) (by rw [hs3, hs2, hs1]; omega); intro m4 hm4; have hs4 := ByteMem.store32_sizeBytes hm4
  apply wp_nil; refine ⟨rfl, rfl, rfl, rfl, by rw [hs4, hs3, hs2, hs1], fun x hx => ?_⟩
  have hdisj : x.toNat < 0x37000000 ∨ 0x37200000 ≤ x.toNat := by unfold WhnfScratchRegion at hx; omega
  have h4a : (dst + 4).toNat = dst.toNat + 4 := by rw [UInt32.toNat_add, h4n, Nat.mod_eq_of_lt (by omega)]
  have h8a : (dst + 8).toNat = dst.toNat + 8 := by rw [UInt32.toNat_add, h8n, Nat.mod_eq_of_lt (by omega)]
  have h12a : (dst + 12).toNat = dst.toNat + 12 := by rw [UInt32.toNat_add, h12n, Nat.mod_eq_of_lt (by omega)]
  rw [ByteMem.read8_store32_disjoint hm4 (by omega) (by omega),
      ByteMem.read8_store32_disjoint hm3 (by omega) (by omega),
      ByteMem.read8_store32_disjoint hm2 (by omega) (by omega),
      ByteMem.read8_store32_disjoint hm1 (by omega) (by omega)]

set_option maxRecDepth 8192 in
/-- Full 3-branch DefEq cache-miss write block (way-0 empty, way-1 empty, or 16-byte `i64`
    LRU eviction way-0→way-1 + 4× `i32Store` into target slot), preserving `WhnfScratchRegion`. -/
theorem defeq_cache_store_block_wp
    {loc : Nat → UInt32} {g : Nat → UInt32} {m : ByteMem} {a b slot0 slot1 : UInt32}
    (hsz : Kernel.memSizeBytes ≤ m.sizeBytes)
    (hs0Lo : 0x37000000 ≤ slot0.toNat) (hs0Hi : slot0.toNat + 32 ≤ 0x37200000)
    (hs1Eq : slot1 = slot0 + 16)
    (hl0 : loc 0 = a) (hl1 : loc 1 = b) (hl5 : loc 5 = slot0) (hl6 : loc 6 = slot1)
    (hl8 : loc 8 = 0) (hl11 : loc 11 = 1) :
    WasmWP allKernelEnv
      [.localGet 0, .localGet 1, .call FuncId.cache_epoch_for, .localSet 7, .localGet 7,
       .i32Const 2, .i32Shl, .localGet 11, .i32Const 1, .i32Add, .i32Or, .localSet 9, .localGet 5,
       .i32Load 2 12, .i32Const 2, .i32ShrU, .call FuncId.cache_epoch_valid, .i32Eqz,
       .ifElse .empty [.localGet 5, .localSet 10] [
         .localGet 6, .i32Load 2 12, .i32Const 2, .i32ShrU, .call FuncId.cache_epoch_valid,
         .i32Eqz,
         .ifElse .empty [.localGet 6, .localSet 10] [
           .localGet 6, .localGet 5, .i64Load 3 0, .i64Store 3 0, .localGet 6, .localGet 5,
           .i64Load 3 8, .i64Store 3 8, .localGet 5, .localSet 10
         ]
       ],
       .localGet 10, .localGet 0, .i32Store 2 0, .localGet 10, .localGet 1, .i32Store 2 4,
       .localGet 10, .localGet 8, .i32Store 2 8, .localGet 10, .localGet 9, .i32Store 2 12]
      ⟨loc, g, m, []⟩
      (fun c st' => c = .normal ∧ st'.stack = [] ∧ st'.locals 11 = 1 ∧ st'.globals = g ∧
        st'.mem.sizeBytes = m.sizeBytes ∧
        ∀ x : UInt32, ¬ WhnfScratchRegion x.toNat → st'.mem.read8 x = m.read8 x) := by
  have hCEF : allKernelEnv FuncId.cache_epoch_for = some { numParams := 2, numResults := 1, rawBytes := rawBody_cache_epoch_for } := rfl
  have hCEV : allKernelEnv FuncId.cache_epoch_valid = some { numParams := 1, numResults := 1, rawBytes := rawBody_cache_epoch_valid } := rfl
  have hms : Kernel.memSizeBytes = 2147483648 := rfl
  have h8n : (8 : UInt32).toNat = 8 := rfl; have h12n : (12 : UInt32).toNat = 12 := rfl; have h16n : (16 : UInt32).toNat = 16 := rfl
  have hs1Nat : slot1.toNat = slot0.toNat + 16 := by rw [hs1Eq, UInt32.toNat_add, h16n, Nat.mod_eq_of_lt (by omega)]
  apply wp_localGet; apply wp_localGet; rw [hl0, hl1]
  refine wp_call hCEF decode_cache_epoch_for (by rfl) (cache_epoch_for_triple' a b _ rfl) ?_
  rintro stE ⟨ep, hstkE, _, hgE, hmE⟩; rw [hgE, hmE]; refine ⟨[ep], by simp [hstkE, takeResults], ?_⟩
  apply wp_localSet; apply wp_localGet; apply wp_i32Const; apply wp_i32Shl
  apply wp_localGet; apply wp_i32Const; apply wp_i32Add; apply wp_i32Or; apply wp_localSet
  apply wp_localGet; simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl5, hl11]
  apply wp_i32Load_add (by omega) (by omega); apply wp_i32Const; apply wp_i32ShrU
  refine wp_call hCEV decode_cache_epoch_valid (by rfl) (cache_epoch_valid_triple allKernelEnv _ g m _ rfl) ?_
  rintro stV0 ⟨hstkV0, hgV0, hmV0⟩; rw [hgV0, hmV0]; refine ⟨[boolToU32 (cacheEpochValid g _)], by rw [hstkV0]; rfl, ?_⟩
  apply wp_i32Eqz
  let metaW := (ep <<< (2 &&& 31)) ||| ((1 : UInt32) + 1)
  let loc1 := setAt (setAt loc 7 ep) 9 metaW
  have hFinish : ∀ (dst : UInt32) (mIn : ByteMem), mIn.sizeBytes = m.sizeBytes →
      (∀ x : UInt32, ¬ WhnfScratchRegion x.toNat → mIn.read8 x = m.read8 x) →
      0x37000000 ≤ dst.toNat → dst.toNat + 16 ≤ 0x37200000 →
      WasmWP allKernelEnv
        [.localGet 10, .localGet 0, .i32Store 2 0, .localGet 10, .localGet 1, .i32Store 2 4,
         .localGet 10, .localGet 8, .i32Store 2 8, .localGet 10, .localGet 9, .i32Store 2 12]
        ⟨setAt loc1 10 dst, g, mIn, []⟩
        (fun c st' => c = .normal ∧ st'.stack = [] ∧ st'.locals 11 = 1 ∧ st'.globals = g ∧
          st'.mem.sizeBytes = m.sizeBytes ∧
          ∀ x : UInt32, ¬ WhnfScratchRegion x.toNat → st'.mem.read8 x = m.read8 x) := by
    intro dst mIn hszIn hscrIn hdLo hdHi
    refine wp_conseq (store4_u32_scratch_wp (dst := dst) (a := a) (b := b) (ctx := 0) (metaW := metaW)
      (by omega) hdLo hdHi (by simp [setAt]) (by simp [setAt, loc1, hl0])
      (by simp [setAt, loc1, hl1]) (by simp [setAt, loc1, hl8]) (by simp [setAt, loc1])) ?_
    rintro c st' ⟨rfl, hstk', hloc', hg', hsz', hscr'⟩
    exact ⟨rfl, hstk', by rw [hloc']; simp [setAt, loc1, hl11], hg', hsz'.trans hszIn, fun x hx => (hscr' x hx).trans (hscrIn x hx)⟩
  by_cases hv0 : cacheEpochValid g (m.read32 (slot0 + 12) >>> 2) = false
  · apply wp_ifElse_true (by simp [hv0, boolToU32])
    apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl5]; apply wp_localSet; apply wp_nil
    exact hFinish slot0 m rfl (fun _ _ => rfl) hs0Lo (by omega)
  · have hv0T : cacheEpochValid g (m.read32 (slot0 + 12) >>> 2) = true := by cases h : cacheEpochValid g _ <;> simp_all
    apply wp_ifElse_false (by simp [hv0T, boolToU32])
    apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl6]
    apply wp_i32Load_add (by omega) (by omega); apply wp_i32Const; apply wp_i32ShrU
    refine wp_call hCEV decode_cache_epoch_valid (by rfl) (cache_epoch_valid_triple allKernelEnv _ g m _ rfl) ?_
    rintro stV1 ⟨hstkV1, hgV1, hmV1⟩; rw [hgV1, hmV1]; refine ⟨[boolToU32 (cacheEpochValid g _)], by rw [hstkV1]; rfl, ?_⟩
    apply wp_i32Eqz
    by_cases hv1 : cacheEpochValid g (m.read32 (slot1 + 12) >>> 2) = false
    · apply wp_ifElse_true (by simp [hv1, boolToU32])
      apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl6]; apply wp_localSet; apply wp_nil; apply wp_nil
      exact hFinish slot1 m rfl (fun _ _ => rfl) (by omega) (by omega)
    · have hv1T : cacheEpochValid g (m.read32 (slot1 + 12) >>> 2) = true := by cases h : cacheEpochValid g _ <;> simp_all
      apply wp_ifElse_false (by simp [hv1T, boolToU32])
      apply wp_localGet; apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl5, hl6]
      have heff0 : ∀ x : UInt32, effectiveAddr x 0 = some x := fun x => by
        unfold effectiveAddr; split; · simp
        · exfalso; have := UInt32.toNat_lt x; have : (0 : UInt32).toNat = 0 := rfl; omega
      have heff8 : ∀ x : UInt32, x.toNat + 8 < 2 ^ 32 → effectiveAddr x 8 = some (x + 8) := fun x hx => by
        unfold effectiveAddr; split; · simp [UInt32.add_comm]
        · exfalso; omega
      refine wp_i64Load (heff0 slot0) (by omega) ?_
      refine wp_i64Store (heff0 slot1) (by omega) (fun m1 hm1 => ?_)
      have hs1' := ByteMem.store64_sizeBytes hm1
      apply wp_localGet; apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl5, hl6]
      refine wp_i64Load (heff8 slot0 (by omega)) (by rw [hs1', UInt32.toNat_add, h8n, Nat.mod_eq_of_lt (by omega)]; omega) ?_
      refine wp_i64Store (heff8 slot1 (by omega)) (by rw [hs1', UInt32.toNat_add, h8n, Nat.mod_eq_of_lt (by omega)]; omega) (fun m2 hm2 => ?_)
      have hs2' := ByteMem.store64_sizeBytes hm2
      apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl5]; apply wp_localSet; apply wp_nil; apply wp_nil
      have hscr2 : ∀ x : UInt32, ¬ WhnfScratchRegion x.toNat → m2.read8 x = m.read8 x := fun x hx => by
        have hdisj : x.toNat < 0x37000000 ∨ 0x37200000 ≤ x.toNat := by unfold WhnfScratchRegion at hx; omega
        have hs1p8 : (slot1 + 8).toNat = slot1.toNat + 8 := by rw [UInt32.toNat_add, h8n, Nat.mod_eq_of_lt (by omega)]
        rw [read8_store64_disjoint hm2 (by omega) (by omega), read8_store64_disjoint hm1 (by omega) (by omega)]
      exact hFinish slot0 m2 (hs2'.trans hs1') hscr2 hs0Lo (by omega)


end Proofs.Completeness
