import Proofs.VerticalCore
import Proofs.ByteSteps

/-!
  `Proofs.VerticalLeaf` — Arbitrary-Fuel `ByteMem` Soundness Proofs for All Leaf,
  Cache & Closedness Wasm32 Functions in Fragment F1 (ZERO unproven callee hypotheses).

  Verified real compiled Wasm32 functions (`Generated.Vertical`, `Wasm.ByteMem`):
  - `$stat_inc` (7), `$cache_epoch_for` (12), `$cache_epoch_valid` (13),
    `$lctx_get_type` (18), `$expr_get_has_lp` (47), `$r2_ctx_get` (112),
    `$chk_expr_tag/a/b/c/d/loose_bvar/flags` (202..208), `$chk_decl_addr` (209),
    `$chk_name_hash` (210), `$chk_ctx_get` (212), `$chk_is_closed` (218),
    `$chk_infer_cache_get` (231), `$chk_infer_cache_put` (232).
-/

namespace Proofs.VerticalLeaf

open Wasm Kernel Spec Generated.Vertical Proofs.VerticalCore Proofs.ByteSteps

-- =============================================================================
-- 1. Exact Decoded ASTs (Proved by `rfl`!)
-- =============================================================================

theorem decode_stat_inc : Decode.decodeBody rawBody_stat_inc = some {
    numLocals := 0,
    instrs := [.localGet 0, .localGet 0, .i32Load 2 0, .i32Const 1, .i32Add, .i32Store 2 0] } := rfl

theorem decode_lctx_get_type : Decode.decodeBody rawBody_lctx_get_type = some {
    numLocals := 0,
    instrs := [.i32Const 0x39000000, .localGet 0, .i32Const 4, .i32Shl, .i32Add, .i32Load 2 0] } := rfl

theorem decode_chk_decl_addr : Decode.decodeBody rawBody_chk_decl_addr = some {
    numLocals := 0,
    instrs := [.i32Const 0x32800000, .localGet 0, .i32Const 6, .i32Shl, .i32Add] } := rfl

theorem decode_chk_name_hash : Decode.decodeBody rawBody_chk_name_hash = some {
    numLocals := 1,
    instrs := [.i32Const 0x0200000C, .localGet 0, .i32Const 4, .i32Shl, .i32Add, .i32Load 2 0,
               .localSet 1, .localGet 1, .localGet 0, .i32Xor, .i32Const 0x9E3779B1, .i32Mul] } := rfl

def ctxGetInstrs : List Instr :=
  [.globalGet 6, .i32Eqz,
   .ifElse .empty [.i32Const 0, .ret] [],
   .i32Const 48, .i32Load 2 0, .globalGet 6, .i32Eq,
   .i32Const 52, .i32Load 2 0, .globalGet 11, .i32Eq, .i32And,
   .ifElse .empty [.i32Const 44, .i32Load 2 0, .ret] [],
   .globalGet 7]

theorem decode_r2_ctx_get : Decode.decodeBody rawBody_r2_ctx_get = some ⟨0, ctxGetInstrs⟩ := rfl

def r2CtxForInstrs : List Instr :=
  [.globalGet 6, .i32Eqz,
   .ifElse .empty [.i32Const 0, .ret] [],
   .localGet 0, .call 129, .i32Const 1, .i32ShrU, .localSet 1,
   .localGet 1,
   .ifElse .empty
     [.localGet 1, .globalGet 6, .i32LeU,
      .ifElse .empty [.localGet 1, .i32Const 2, .i32Shl, .i32Load 2 0x39C00000, .ret] [],
      .globalGet 7, .ret]
     [],
   .i32Const 0x06800014, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0, .i32Eqz,
   .ifElse .empty [.call 117, .ret] [],
   .i32Const 0]

theorem decode_r2_ctx_for : Decode.decodeBody rawBody_r2_ctx_for = some ⟨1, r2CtxForInstrs⟩ := rfl

theorem decode_expr_get_has_lp : Decode.decodeBody rawBody_expr_get_has_lp = some {
    numLocals := 0,
    instrs := [.localGet 0, .i32Const 3, .i32ShrU, .i32Load8U 0 0x62000000,
               .localGet 0, .i32Const 7, .i32And, .i32ShrU, .i32Const 1, .i32And] } := rfl

theorem decode_cache_epoch_valid : Decode.decodeBody rawBody_cache_epoch_valid = some {
    numLocals := 0,
    instrs := [.localGet 0, .globalGet 11, .i32Const 1, .i32Shl, .i32Eq,
               .localGet 0, .globalGet 12, .i32Const 1, .i32Shl, .i32Const 1, .i32Or, .i32Eq,
               .i32Or] } := rfl

theorem decode_cache_epoch_for : Decode.decodeBody rawBody_cache_epoch_for = some {
    numLocals := 1,
    instrs := [.globalGet 13, .localSet 2,
               .localGet 0, .localGet 2, .i32LtU,
               .localGet 1, .localGet 2, .i32LtU, .i32And,
               .ifElse .empty [.globalGet 11, .i32Const 1, .i32Shl, .ret] [],
               .globalGet 12, .i32Const 1, .i32Shl, .i32Const 1, .i32Or] } := rfl

def exprFieldInstrs (base : UInt32) : List Instr :=
  [.i32Const base, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]

theorem decode_r2_expr_flags : Decode.decodeBody rawBody_r2_expr_flags = some ⟨0, exprFieldInstrs 0x0680001C⟩ := rfl

theorem decode_chk_expr_tag : Decode.decodeBody rawBody_chk_expr_tag = some ⟨0, exprFieldInstrs 0x06800000⟩ := rfl
theorem decode_chk_expr_a : Decode.decodeBody rawBody_chk_expr_a = some ⟨0, exprFieldInstrs 0x06800004⟩ := rfl
theorem decode_chk_expr_b : Decode.decodeBody rawBody_chk_expr_b = some ⟨0, exprFieldInstrs 0x06800008⟩ := rfl
theorem decode_chk_expr_c : Decode.decodeBody rawBody_chk_expr_c = some ⟨0, exprFieldInstrs 0x0680000C⟩ := rfl
theorem decode_chk_expr_d : Decode.decodeBody rawBody_chk_expr_d = some ⟨0, exprFieldInstrs 0x06800010⟩ := rfl
theorem decode_chk_expr_loose_bvar : Decode.decodeBody rawBody_chk_expr_loose_bvar = some ⟨0, exprFieldInstrs 0x06800018⟩ := rfl
theorem decode_chk_expr_flags : Decode.decodeBody rawBody_chk_expr_flags = some ⟨0, exprFieldInstrs 0x0680001C⟩ := rfl

def setErrorInstrs : List Instr :=
  [.i32Const 0, .i32Load 2 0, .i32Eqz, .localGet 0, .i32Eqz, .i32Or,
   .ifElse .empty [.i32Const 0, .localGet 0, .i32Store 2 0,
                   .i32Const 4, .localGet 1, .i32Store 2 0,
                   .i32Const 8, .localGet 2, .i32Store 2 0] []]

theorem decode_set_error : Decode.decodeBody rawBody_set_error = some ⟨0, setErrorInstrs⟩ := rfl

def chkIsClosedInstrs : List Instr :=
  [.localGet 0, .i32Eqz,
   .ifElse .empty [.i32Const 12, .i32Const 0, .i32Const 0, .call 4, .i32Const 0, .ret] [],
   .localGet 0, .call 211,
   .ifElse .empty [.i32Const 7, .localGet 0, .localGet 0, .call 211, .call 4, .i32Const 0, .ret] [],
   .localGet 0, .call 212, .i32Const 1, .i32And,
   .ifElse .empty [.i32Const 7, .localGet 0, .i32Const 1, .call 4, .i32Const 0, .ret] [],
   .i32Const 1]

theorem decode_chk_is_closed : Decode.decodeBody rawBody_chk_is_closed = some ⟨0, chkIsClosedInstrs⟩ := rfl

def chkInferCacheGetInstrs : List Instr :=
  [.localGet 0, .i32Const 0x9E3779B1, .i32Mul,
   .localGet 1, .i32Const 0x85EBCA6B, .i32Mul, .i32Xor, .localSet 2,
   .i32Const 0x36000000,
   .localGet 2, .localGet 2, .i32Const 16, .i32ShrU, .i32Xor,
   .i32Const 0x3FFF, .i32And, .i32Const 4, .i32Shl, .i32Add, .localSet 3,
   .localGet 3, .i32Load 2 0, .localGet 0, .i32Eq,
   .ifElse .empty
     [.localGet 3, .i32Load 2 4, .localGet 1, .i32Eq,
      .localGet 3, .i32Load 2 12, .call 13, .i32And,
      .ifElse .empty
        [.localGet 3, .i32Load 2 8, .localSet 4,
         .localGet 4, .i32Const 0, .i32GeS, .globalGet 41, .i32Or,
         .ifElse .empty [.localGet 4, .i32Const 0x7FFFFFFF, .i32And, .ret] []]
        []]
     [],
   .i32Const 0]

theorem decode_chk_infer_cache_get :
    Decode.decodeBody rawBody_chk_infer_cache_get = some ⟨3, chkInferCacheGetInstrs⟩ := rfl

def chkInferCachePutInstrs : List Instr :=
  [.localGet 0, .i32Const 0x9E3779B1, .i32Mul,
   .localGet 1, .i32Const 0x85EBCA6B, .i32Mul, .i32Xor, .localSet 3,
   .i32Const 0x36000000,
   .localGet 3, .localGet 3, .i32Const 16, .i32ShrU, .i32Xor,
   .i32Const 0x3FFF, .i32And, .i32Const 4, .i32Shl, .i32Add, .localSet 4,
   .localGet 4, .localGet 0, .i32Store 2 0,
   .localGet 4, .localGet 1, .i32Store 2 4,
   .localGet 4, .localGet 2, .globalGet 41, .i32Const 31, .i32Shl, .i32Or, .i32Store 2 8,
   .localGet 4, .localGet 0, .localGet 2, .call 12, .i32Store 2 12]

theorem decode_chk_infer_cache_put :
    Decode.decodeBody rawBody_chk_infer_cache_put = some ⟨2, chkInferCachePutInstrs⟩ := rfl

-- =============================================================================
-- 2. `ByteMem` Frame Corollaries (`$stat_inc` & `$chk_infer_cache_put`)
-- =============================================================================

/-- Writing a stat word at `addr` with `addr + 4 ≤ 0x2C` preserves `ArenaValid` completely. -/
def ArenaValid.preserveStatStore {m m' : ByteMem} {g : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx) {addr val : UInt32}
    (haddr : addr.toNat + 4 ≤ 0x2C)
    (hs : m.store32 addr val = some m') :
    ArenaValid m' g env lctx := by
  have hsize : m'.sizeBytes = m.sizeBytes := by
    unfold ByteMem.store32 at hs; split at hs <;> cases hs; rfl
  have hlo : memAgreeOn m m' 0x2C 0x36000000 :=
    memAgreeOn_store32_disjoint hs (by omega) (Or.inl haddr)
  have hhi : memAgreeOn m m' 0x36200000 0x5C000000 :=
    memAgreeOn_store32_disjoint hs (by omega) (Or.inl (by omega))
  have hlp : memAgreeOn m m' 0x62000000 0x62800000 :=
    memAgreeOn_store32_disjoint hs (by omega) (Or.inl (by omega))
  have hcacheMem : memAgreeOn m m' 0x36000000 0x36200000 :=
    memAgreeOn_store32_disjoint hs (by omega) (Or.inl (by omega))
  refine A.preserveDisjoint hsize hlo hhi hlp (fun s hlt => ?_)
  have hc0 : ((0x36000000 : UInt32) + (s <<< 4)).toNat = 0x36000000 + s.toNat * 16 := by
    rw [UInt32.toNat_add, UInt32.toNat_shiftLeft]
    have h4 : (4 : UInt32).toNat % 32 = 4 := by decide
    have hb : (0x36000000 : UInt32).toNat = 0x36000000 := by decide
    rw [h4, hb]; omega
  have hr : ∀ off : UInt32, off.toNat ≤ 12 →
      m'.read32 (((0x36000000 : UInt32) + (s <<< 4)) + off) =
      m.read32 (((0x36000000 : UInt32) + (s <<< 4)) + off) := by
    intro off hoff
    have ha : (((0x36000000 : UInt32) + (s <<< 4)) + off).toNat = 0x36000000 + s.toNat * 16 + off.toNat := by
      rw [UInt32.toNat_add, hc0]; omega
    exact (read32_eq_of_memAgreeOn hcacheMem (by omega) (by omega) (by omega)).symm
  have h0 : m'.read32 ((0x36000000 : UInt32) + (s <<< 4)) = m.read32 ((0x36000000 : UInt32) + (s <<< 4)) := by
    simpa using hr 0 (by decide)
  have h4 := hr 4 (by decide)
  have h8 := hr 8 (by decide)
  have h12 := hr 12 (by decide)
  dsimp only
  rw [h0, h4, h8, h12]
  intro hev hep hlk hmode hne
  rw [r2CtxForKey_eq_of_memAgreeOn (A.expr_valid_lt _ hev) A.lctx_sp_bound
    (fun a h1 h2 => hlo a h1 (by omega)) (fun a h1 h2 => hhi a (by omega) h2)] at hlk
  exact A.infer_cache_sound s hlt hev hep hlk hmode hne

theorem mask_infer_cache_val (res flag : UInt32) (hlt : res.toNat < 2 ^ 31) :
    (res ||| (flag <<< 31)) &&& (0x7FFFFFFF : UInt32) = res := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt32.toBitVec_and, UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft,
    BitVec.getLsbD_and, BitVec.getLsbD_or]
  have hval : (0x7FFFFFFF : UInt32).toBitVec.toNat = 2 ^ 31 - 1 := by
    have : (0x7FFFFFFF : UInt32).toBitVec.toNat = 2147483647 := rfl
    omega
  by_cases h31 : i = 31
  · have hm31 : (0x7FFFFFFF : UInt32).toBitVec.getLsbD i = false := by
      rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat, hval,
          Nat.testBit_two_pow_sub_one]; exact decide_eq_false (by omega)
    have hr31 : res.toBitVec.getLsbD i = false := by
      rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat,
          Nat.testBit_eq_decide_div_mod_eq]
      have hdiv : res.toBitVec.toNat / 2 ^ i = 0 := by rw [h31]; exact Nat.div_eq_of_lt hlt
      rw [hdiv]; rfl
    rw [hm31, hr31, Bool.and_false]
  · have hlt31 : i < 31 := by omega
    have hm : (0x7FFFFFFF : UInt32).toBitVec.getLsbD i = true := by
      rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat, hval,
          Nat.testBit_two_pow_sub_one]; exact decide_eq_true hlt31
    have hsh : (flag.toBitVec <<< (UInt32.toBitVec 31 % 32)).getLsbD i = false := by
      have h31m : (UInt32.toBitVec 31 % 32) = 31#32 := by decide
      rw [h31m]
      change (flag.toBitVec <<< (31 : Nat)).getLsbD i = false
      rw [BitVec.getLsbD_shiftLeft]
      simp [hlt31]
    rw [hm, hsh, Bool.or_false, Bool.and_true]

theorem preserveInferCachePut_cache {m m1 m2 m3 m4 : ByteMem} {g : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx) {slot e lk res ep : UInt32}
    (hslot : slot.toNat < 16384)
    (hres : A.exprValid res)
    (hty : HasType env lctx (A.denoteExpr e) (A.denoteExpr res))
    (hs1 : m.store32 ((0x36000000 : UInt32) + (slot <<< 4)) e = some m1)
    (hs2 : m1.store32 (((0x36000000 : UInt32) + (slot <<< 4)) + 4) lk = some m2)
    (hs3 : m2.store32 (((0x36000000 : UInt32) + (slot <<< 4)) + 8) (res ||| (g 41 <<< 31)) = some m3)
    (hs4 : m3.store32 (((0x36000000 : UInt32) + (slot <<< 4)) + 12) ep = some m4)
    (hlo : memAgreeOn m m4 0x2C 0x36000000)
    (hhi : memAgreeOn m m4 0x36200000 0x5C000000) :
    ∀ s : UInt32, s.toNat < 16384 →
      let caddr := (0x36000000 : UInt32) + (s <<< 4)
      let e'  := m4.read32 caddr
      let lk' := m4.read32 (caddr + 4)
      let val := m4.read32 (caddr + 8)
      let ep' := m4.read32 (caddr + 12)
      A.exprValid e' →
      cacheEpochValid g ep' = true →
      lk' = r2CtxForKey m4 g e' →
      (toInt32 val ≥ 0 ∨ g 41 ≠ 0) →
      let ty := val &&& 0x7FFFFFFF
      ty ≠ 0 →
      A.exprValid ty ∧ HasType env lctx (A.denoteExpr e') (A.denoteExpr ty) := by
  have hc0 : ((0x36000000 : UInt32) + (slot <<< 4)).toNat = 0x36000000 + slot.toNat * 16 := by
    rw [UInt32.toNat_add, UInt32.toNat_shiftLeft]
    have h4 : (4 : UInt32).toNat % 32 = 4 := rfl
    have hb : (0x36000000 : UInt32).toNat = 0x36000000 := rfl
    rw [h4, hb]; omega
  have hc4 : (((0x36000000 : UInt32) + (slot <<< 4)) + 4).toNat = 0x36000000 + slot.toNat * 16 + 4 := by
    rw [UInt32.toNat_add, hc0]; have : (4 : UInt32).toNat = 4 := rfl; omega
  have hc8 : (((0x36000000 : UInt32) + (slot <<< 4)) + 8).toNat = 0x36000000 + slot.toNat * 16 + 8 := by
    rw [UInt32.toNat_add, hc0]; have : (8 : UInt32).toNat = 8 := rfl; omega
  have hc12 : (((0x36000000 : UInt32) + (slot <<< 4)) + 12).toNat = 0x36000000 + slot.toNat * 16 + 12 := by
    rw [UInt32.toNat_add, hc0]; have : (12 : UInt32).toNat = 12 := rfl; omega
  intro s hlt
  dsimp only
  by_cases hseq : s = slot
  · subst hseq
    have he_read : m4.read32 ((0x36000000 : UInt32) + (s <<< 4)) = e := by
      rw [ByteMem.read32_store32_disjoint hs4 (by omega) (by omega) (Or.inr (by omega))]
      rw [ByteMem.read32_store32_disjoint hs3 (by omega) (by omega) (Or.inr (by omega))]
      rw [ByteMem.read32_store32_disjoint hs2 (by omega) (by omega) (Or.inr (by omega))]
      exact ByteMem.read32_store32_same hs1 (by omega)
    have hval_read : m4.read32 (((0x36000000 : UInt32) + (s <<< 4)) + 8) = res ||| (g 41 <<< 31) := by
      rw [ByteMem.read32_store32_disjoint hs4 (by omega) (by omega) (Or.inr (by omega))]
      exact ByteMem.read32_store32_same hs3 (by omega)
    have hmask : (res ||| (g 41 <<< 31)) &&& (0x7FFFFFFF : UInt32) = res :=
      mask_infer_cache_val res (g 41) (by have := A.expr_valid_lt res hres; unfold exprMaxEntries at this; omega)
    rw [he_read, hval_read, hmask]
    intro _ _ _ _ _
    exact ⟨hres, hty⟩
  · have hsne : s.toNat ≠ slot.toNat := fun h => hseq (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))
    have hs0 : ((0x36000000 : UInt32) + (s <<< 4)).toNat = 0x36000000 + s.toNat * 16 := by
      rw [UInt32.toNat_add, UInt32.toNat_shiftLeft]
      have h4 : (4 : UInt32).toNat % 32 = 4 := rfl
      have hb : (0x36000000 : UInt32).toNat = 0x36000000 := rfl
      rw [h4, hb]; omega
    have hread : ∀ off : UInt32, off.toNat ≤ 12 →
        m4.read32 (((0x36000000 : UInt32) + (s <<< 4)) + off) =
        m.read32 (((0x36000000 : UInt32) + (s <<< 4)) + off) := by
      intro off hoff
      have ha : (((0x36000000 : UInt32) + (s <<< 4)) + off).toNat = 0x36000000 + s.toNat * 16 + off.toNat := by
        rw [UInt32.toNat_add, hs0]; omega
      have hdisj : ∀ k : Nat, k ≤ 12 →
          (0x36000000 + slot.toNat * 16 + k) + 4 ≤ 0x36000000 + s.toNat * 16 + off.toNat ∨
          (0x36000000 + s.toNat * 16 + off.toNat) + 4 ≤ 0x36000000 + slot.toNat * 16 + k := by
        intro k hk; omega
      rw [ByteMem.read32_store32_disjoint hs4 (by omega) (by omega) (by rw [hc12, ha]; exact hdisj 12 (by omega))]
      rw [ByteMem.read32_store32_disjoint hs3 (by omega) (by omega) (by rw [hc8, ha]; exact hdisj 8 (by omega))]
      rw [ByteMem.read32_store32_disjoint hs2 (by omega) (by omega) (by rw [hc4, ha]; exact hdisj 4 (by omega))]
      rw [ByteMem.read32_store32_disjoint hs1 (by omega) (by omega) (by rw [hc0, ha]; exact hdisj 0 (by omega))]
    have h0 : m4.read32 ((0x36000000 : UInt32) + (s <<< 4)) = m.read32 ((0x36000000 : UInt32) + (s <<< 4)) := by
      simpa using hread 0 (by decide)
    have h4 := hread 4 (by decide)
    have h8 := hread 8 (by decide)
    have h12 := hread 12 (by decide)
    rw [h0, h4, h8, h12]
    intro hev hep hlk hmode hne
    rw [r2CtxForKey_eq_of_memAgreeOn (A.expr_valid_lt _ hev) A.lctx_sp_bound
    (fun a h1 h2 => hlo a h1 (by omega)) (fun a h1 h2 => hhi a (by omega) h2)] at hlk
    exact A.infer_cache_sound s hlt hev hep hlk hmode hne

/-- Writing a valid typing entry `(e, lk, res | (g 41 <<< 31), ep)` into the InferType Cache
    preserves `ArenaValid` completely! -/
def ArenaValid.preserveInferCachePut {m m1 m2 m3 m4 : ByteMem} {g : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx) {e lk res ep : UInt32}
    (hres : A.exprValid res)
    (hty : HasType env lctx (A.denoteExpr e) (A.denoteExpr res))
    (hs1 : m.store32 (inferCacheAddr e lk) e = some m1)
    (hs2 : m1.store32 (inferCacheAddr e lk + 4) lk = some m2)
    (hs3 : m2.store32 (inferCacheAddr e lk + 8) (res ||| (g 41 <<< 31)) = some m3)
    (hs4 : m3.store32 (inferCacheAddr e lk + 12) ep = some m4) :
    ArenaValid m4 g env lctx := by
  have hslot := inferCacheSlot_lt e lk
  have hc0 := inferCacheAddr_toNat e lk
  have hc4 : (inferCacheAddr e lk + 4).toNat = 0x36000000 + (inferCacheSlot e lk).toNat * 16 + 4 := by
    rw [UInt32.toNat_add, hc0]; have : (4 : UInt32).toNat = 4 := rfl; omega
  have hc8 : (inferCacheAddr e lk + 8).toNat = 0x36000000 + (inferCacheSlot e lk).toNat * 16 + 8 := by
    rw [UInt32.toNat_add, hc0]; have : (8 : UInt32).toNat = 8 := rfl; omega
  have hc12 : (inferCacheAddr e lk + 12).toNat = 0x36000000 + (inferCacheSlot e lk).toNat * 16 + 12 := by
    rw [UInt32.toNat_add, hc0]; have : (12 : UInt32).toNat = 12 := rfl; omega
  have hsize : m4.sizeBytes = m.sizeBytes := by
    have h1 : m1.sizeBytes = m.sizeBytes := by unfold ByteMem.store32 at hs1; split at hs1 <;> cases hs1; rfl
    have h2 : m2.sizeBytes = m1.sizeBytes := by unfold ByteMem.store32 at hs2; split at hs2 <;> cases hs2; rfl
    have h3 : m3.sizeBytes = m2.sizeBytes := by unfold ByteMem.store32 at hs3; split at hs3 <;> cases hs3; rfl
    have h4 : m4.sizeBytes = m3.sizeBytes := by unfold ByteMem.store32 at hs4; split at hs4 <;> cases hs4; rfl
    omega
  have hlo : memAgreeOn m m4 0x2C 0x36000000 :=
    memAgreeOn_trans (memAgreeOn_store32_disjoint hs1 (by omega) (Or.inr (by omega)))
      (memAgreeOn_trans (memAgreeOn_store32_disjoint hs2 (by omega) (Or.inr (by omega)))
        (memAgreeOn_trans (memAgreeOn_store32_disjoint hs3 (by omega) (Or.inr (by omega)))
          (memAgreeOn_store32_disjoint hs4 (by omega) (Or.inr (by omega)))))
  have hhi : memAgreeOn m m4 0x36200000 0x5C000000 :=
    memAgreeOn_trans (memAgreeOn_store32_disjoint hs1 (by omega) (Or.inl (by omega)))
      (memAgreeOn_trans (memAgreeOn_store32_disjoint hs2 (by omega) (Or.inl (by omega)))
        (memAgreeOn_trans (memAgreeOn_store32_disjoint hs3 (by omega) (Or.inl (by omega)))
          (memAgreeOn_store32_disjoint hs4 (by omega) (Or.inl (by omega)))))
  have hlp : memAgreeOn m m4 0x62000000 0x62800000 :=
    memAgreeOn_trans (memAgreeOn_store32_disjoint hs1 (by omega) (Or.inl (by omega)))
      (memAgreeOn_trans (memAgreeOn_store32_disjoint hs2 (by omega) (Or.inl (by omega)))
        (memAgreeOn_trans (memAgreeOn_store32_disjoint hs3 (by omega) (Or.inl (by omega)))
          (memAgreeOn_store32_disjoint hs4 (by omega) (Or.inl (by omega)))))
  exact A.preserveDisjoint hsize hlo hhi hlp (preserveInferCachePut_cache A hslot hres hty hs1 hs2 hs3 hs4 hlo hhi)

-- =============================================================================
-- 3. Fast Arbitrary-Fuel `ByteMem` Proofs for All Leaf & Cache Functions
-- =============================================================================

/-- `$stat_inc` (func 7): increments 32-bit stat word at `addr`, leaves globals unchanged. -/
theorem eval_stat_inc {fuel : Nat} {addr : UInt32} {g : Nat → UInt32} {m : ByteMem}
    {c : Control} {st' : ByteState}
    (h : byteEvalInstrs verticalEnv fuel
          [.localGet 0, .localGet 0, .i32Load 2 0, .i32Const 1, .i32Add, .i32Store 2 0]
          { locals := initLocals [addr], globals := g, mem := m, stack := [] } = .ok c st') :
    c = .normal ∧ st'.stack = [] ∧ st'.globals = g ∧
    m.store32 addr (m.read32 addr + 1) = some st'.mem := by
  obtain ⟨fuel, _, h⟩ := step_localGet h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  simp only [initLocals, List.getD, List.getElem?_cons_zero, Option.getD_some] at h
  obtain ⟨fuel, _, h⟩ := step_i32Load0 h
  obtain ⟨fuel, _, h⟩ := step_i32Const h
  obtain ⟨fuel, _, h⟩ := step_i32Add h
  obtain ⟨fuel, ea, m', _, hea, hst, h⟩ := step_i32Store h
  rw [effectiveAddr_zero] at hea; cases hea
  obtain ⟨hc, rfl⟩ := step_nil h
  exact ⟨hc, rfl, rfl, hst⟩

/-- Unified arbitrary-fuel proof for all 7 `$chk_expr_*` field accessors (`202..208`). -/
theorem eval_exprField {fuel : Nat} {base off e : UInt32} {g : Nat → UInt32} {m : ByteMem}
    {c : Control} {st' : ByteState}
    (hbase : base = (0x06800000 : UInt32) + off)
    (h : byteEvalInstrs verticalEnv fuel (exprFieldInstrs base)
          { locals := initLocals [e], globals := g, mem := m, stack := [] } = .ok c st') :
    c = .normal ∧ st'.stack = [m.read32 (exprAddr e + off)] ∧ st'.globals = g ∧ st'.mem = m := by
  unfold exprFieldInstrs at h
  obtain ⟨fuel, _, h⟩ := step_i32Const h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  simp only [initLocals, List.getD, List.getElem?_cons_zero, Option.getD_some] at h
  obtain ⟨fuel, _, h⟩ := step_i32Const h
  obtain ⟨fuel, _, h⟩ := step_i32Shl h
  obtain ⟨fuel, _, h⟩ := step_i32Add h
  obtain ⟨fuel, _, h⟩ := step_i32Load0 h
  obtain ⟨hc, rfl⟩ := step_nil h
  have haddr : base + (e <<< (5 &&& 31 : UInt32)) = exprAddr e + off := by
    subst hbase; unfold exprAddr
    have h5 : (5 &&& 31 : UInt32) = 5 := by decide
    rw [h5, UInt32.add_assoc, UInt32.add_comm off (e <<< 5), ← UInt32.add_assoc]
  exact ⟨hc, by rw [haddr], rfl, rfl⟩

/-- `$chk_decl_addr` (func 209): pure arithmetic `declAddr d`, zero memory writes. -/
theorem eval_chk_decl_addr {fuel : Nat} {d : UInt32} {g : Nat → UInt32} {m : ByteMem}
    {c : Control} {st' : ByteState}
    (h : byteEvalInstrs verticalEnv fuel
          [.i32Const 0x32800000, .localGet 0, .i32Const 6, .i32Shl, .i32Add]
          { locals := initLocals [d], globals := g, mem := m, stack := [] } = .ok c st') :
    c = .normal ∧ st'.stack = [declAddr d] ∧ st'.globals = g ∧ st'.mem = m := by
  obtain ⟨fuel, _, h⟩ := step_i32Const h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  simp only [initLocals, List.getD, List.getElem?_cons_zero, Option.getD_some] at h
  obtain ⟨fuel, _, h⟩ := step_i32Const h
  obtain ⟨fuel, _, h⟩ := step_i32Shl h
  obtain ⟨fuel, _, h⟩ := step_i32Add h
  obtain ⟨hc, rfl⟩ := step_nil h
  have h6 : (6 &&& 31 : UInt32) = 6 := by decide
  exact ⟨hc, by simp [declAddr, h6], rfl, rfl⟩

/-- `$lctx_get_type` (func 18): reads `m.read32 (lctxAddr id)`, zero memory writes. -/
theorem eval_lctx_get_type {fuel : Nat} {id : UInt32} {g : Nat → UInt32} {m : ByteMem}
    {c : Control} {st' : ByteState}
    (h : byteEvalInstrs verticalEnv fuel
          [.i32Const 0x39000000, .localGet 0, .i32Const 4, .i32Shl, .i32Add, .i32Load 2 0]
          { locals := initLocals [id], globals := g, mem := m, stack := [] } = .ok c st') :
    c = .normal ∧ st'.stack = [m.read32 (lctxAddr id)] ∧ st'.globals = g ∧ st'.mem = m := by
  obtain ⟨fuel, _, h⟩ := step_i32Const h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  simp only [initLocals, List.getD, List.getElem?_cons_zero, Option.getD_some] at h
  obtain ⟨fuel, _, h⟩ := step_i32Const h
  obtain ⟨fuel, _, h⟩ := step_i32Shl h
  obtain ⟨fuel, _, h⟩ := step_i32Add h
  obtain ⟨fuel, _, h⟩ := step_i32Load0 h
  obtain ⟨hc, rfl⟩ := step_nil h
  have h4 : (4 &&& 31 : UInt32) = 4 := by decide
  exact ⟨hc, by simp [lctxAddr, h4], rfl, rfl⟩

/-- `$chk_name_hash` (func 210): returns `chkNameHash m name`, zero memory writes. -/
theorem eval_chk_name_hash {fuel : Nat} {name : UInt32} {g : Nat → UInt32} {m : ByteMem}
    {c : Control} {st' : ByteState}
    (h : byteEvalInstrs verticalEnv fuel
          [.i32Const 0x0200000C, .localGet 0, .i32Const 4, .i32Shl, .i32Add, .i32Load 2 0,
           .localSet 1, .localGet 1, .localGet 0, .i32Xor, .i32Const 0x9E3779B1, .i32Mul]
          { locals := initLocals [name], globals := g, mem := m, stack := [] } = .ok c st') :
    c = .normal ∧ st'.stack = [chkNameHash m name] ∧ st'.globals = g ∧ st'.mem = m := by
  obtain ⟨fuel, _, h⟩ := step_i32Const h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  simp only [initLocals, List.getD, List.getElem?_cons_zero, Option.getD_some] at h
  obtain ⟨fuel, _, h⟩ := step_i32Const h
  obtain ⟨fuel, _, h⟩ := step_i32Shl h
  obtain ⟨fuel, _, h⟩ := step_i32Add h
  obtain ⟨fuel, _, h⟩ := step_i32Load0 h
  obtain ⟨fuel, _, h⟩ := step_localSet h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  simp only [setAt, initLocals, List.getD, List.getElem?_cons_zero, Option.getD_some] at h
  obtain ⟨fuel, _, h⟩ := step_i32Xor h
  obtain ⟨fuel, _, h⟩ := step_i32Const h
  obtain ⟨fuel, _, h⟩ := step_i32Mul h
  obtain ⟨hc, rfl⟩ := step_nil h
  have h4 : (4 &&& 31 : UInt32) = 4 := by decide
  exact ⟨hc, by simp [chkNameHash, h4], rfl, rfl⟩

/-- `$expr_get_has_lp` (func 49): returns `(((m.read8 (0x62000000 + (e >>> 3))).toUInt32 >>> (e &&& 7)) &&& 1)`. -/
theorem eval_expr_get_has_lp {fuel : Nat} {e : UInt32} {g : Nat → UInt32} {m : ByteMem}
    {c : Control} {st' : ByteState}
    (h : byteEvalInstrs verticalEnv fuel
          [.localGet 0, .i32Const 3, .i32ShrU, .i32Load8U 0 0x62000000,
           .localGet 0, .i32Const 7, .i32And, .i32ShrU, .i32Const 1, .i32And]
          { locals := initLocals [e], globals := g, mem := m, stack := [] } = .ok c st') :
    c = .normal ∧
    st'.stack = [(((m.read8 ((0x62000000 : UInt32) + (e >>> 3))).toUInt32 >>> (e &&& 7)) &&& 1)] ∧
    st'.globals = g ∧ st'.mem = m := by
  obtain ⟨fuel, _, h⟩ := step_localGet h
  simp only [initLocals, List.getD, List.getElem?_cons_zero, Option.getD_some] at h
  obtain ⟨fuel, _, h⟩ := step_i32Const h
  obtain ⟨fuel, _, h⟩ := step_i32ShrU h
  obtain ⟨fuel, ea, _, hea, h⟩ := step_i32Load8U h
  have hea_eq : ea = (0x62000000 : UInt32) + (e >>> 3) := by
    unfold effectiveAddr at hea; split at hea <;> cases hea
    have h3 : (3 &&& 31 : UInt32) = 3 := by decide
    rw [h3]
  subst hea_eq
  obtain ⟨fuel, _, h⟩ := step_localGet h
  simp only [initLocals, List.getD, List.getElem?_cons_zero, Option.getD_some] at h
  obtain ⟨fuel, _, h⟩ := step_i32Const h
  obtain ⟨fuel, _, h⟩ := step_i32And h
  obtain ⟨fuel, _, h⟩ := step_i32ShrU h
  obtain ⟨fuel, _, h⟩ := step_i32Const h
  obtain ⟨fuel, _, h⟩ := step_i32And h
  obtain ⟨hc, rfl⟩ := step_nil h
  have h7 : ((e &&& 7) &&& 31 : UInt32) = (e &&& 7) := by
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (((e &&& 7) &&& 31 : UInt32).toNat) = (e &&& 7).toNat
    rw [UInt32.toNat_and, UInt32.toNat_and]
    have h7n : (7 : UInt32).toNat = 7 := rfl
    have h31n : (31 : UInt32).toNat = 31 := rfl
    rw [h7n, h31n]
    have hlt : e.toNat &&& 7 < 8 := Nat.lt_of_le_of_lt Nat.and_le_right (by omega)
    have h31eq : (e.toNat &&& 7) &&& 31 = (e.toNat &&& 7) % 32 := Nat.and_two_pow_sub_one_eq_mod _ 5
    rw [h31eq, Nat.mod_eq_of_lt (by omega)]
  exact ⟨hc, by simp [h7], rfl, rfl⟩

/-- `$cache_epoch_valid` (func 13): returns `boolToU32 (cacheEpochValid g ep)`, zero memory writes. -/
theorem eval_cache_epoch_valid {fuel : Nat} {ep : UInt32} {g : Nat → UInt32} {m : ByteMem}
    {c : Control} {st' : ByteState}
    (h : byteEvalInstrs verticalEnv fuel
          [.localGet 0, .globalGet 11, .i32Const 1, .i32Shl, .i32Eq,
           .localGet 0, .globalGet 12, .i32Const 1, .i32Shl, .i32Const 1, .i32Or, .i32Eq,
           .i32Or]
          { locals := initLocals [ep], globals := g, mem := m, stack := [] } = .ok c st') :
    c = .normal ∧ st'.stack = [boolToU32 (cacheEpochValid g ep)] ∧ st'.globals = g ∧ st'.mem = m := by
  have hi0 : initLocals [ep] 0 = ep := rfl
  obtain ⟨fuel, _, h⟩ := step_localGet h; rw [hi0] at h
  obtain ⟨fuel, _, h⟩ := step_globalGet h
  obtain ⟨fuel, _, h⟩ := step_i32Const h
  obtain ⟨fuel, _, h⟩ := step_i32Shl h
  obtain ⟨fuel, _, h⟩ := step_i32Eq h
  obtain ⟨fuel, _, h⟩ := step_localGet h; rw [hi0] at h
  obtain ⟨fuel, _, h⟩ := step_globalGet h
  obtain ⟨fuel, _, h⟩ := step_i32Const h
  obtain ⟨fuel, _, h⟩ := step_i32Shl h
  obtain ⟨fuel, _, h⟩ := step_i32Const h
  obtain ⟨fuel, _, h⟩ := step_i32Or h
  obtain ⟨fuel, _, h⟩ := step_i32Eq h
  obtain ⟨fuel, _, h⟩ := step_i32Or h
  obtain ⟨hc, rfl⟩ := step_nil h
  have h1 : (1 &&& 31 : UInt32) = 1 := rfl
  exact ⟨hc, by simp only [cacheEpochValid, h1, boolToU32_or], rfl, rfl⟩

/-- `$cache_epoch_for` (func 12): returns `cacheEpochFor g a b`, zero memory writes. -/
theorem eval_cache_epoch_for {fuel : Nat} {a b : UInt32} {g : Nat → UInt32} {m : ByteMem}
    {c : Control} {st' : ByteState}
    (h : byteEvalInstrs verticalEnv fuel
          [.globalGet 13, .localSet 2,
           .localGet 0, .localGet 2, .i32LtU,
           .localGet 1, .localGet 2, .i32LtU, .i32And,
           .ifElse .empty [.globalGet 11, .i32Const 1, .i32Shl, .ret] [],
           .globalGet 12, .i32Const 1, .i32Shl, .i32Const 1, .i32Or]
          { locals := initLocals [a, b], globals := g, mem := m, stack := [] } = .ok c st') :
    (c = .normal ∨ c = .ret) ∧ st'.stack = [cacheEpochFor g a b] ∧ st'.globals = g ∧ st'.mem = m := by
  obtain ⟨fuel, _, h⟩ := step_globalGet h
  obtain ⟨fuel, _, h⟩ := step_localSet h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  have hl0 : setAt (initLocals [a, b]) 2 (g 13) 0 = a := rfl
  have hl1 : setAt (initLocals [a, b]) 2 (g 13) 1 = b := rfl
  have hl2 : setAt (initLocals [a, b]) 2 (g 13) 2 = g 13 := rfl
  rw [hl0, hl2] at h
  obtain ⟨fuel, _, h⟩ := step_i32LtU h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  rw [hl1, hl2] at h
  obtain ⟨fuel, _, h⟩ := step_i32LtU h
  obtain ⟨fuel, _, h⟩ := step_i32And h
  rw [boolToU32_and] at h
  obtain ⟨fb, f', cb, st1, _, _, hb, hcont⟩ := step_ifElse h
  rw [boolToU32_ne_zero] at hb
  have h1 : (1 &&& 31 : UInt32) = 1 := by decide
  by_cases hcond : (decide (a < g 13) && decide (b < g 13)) = true
  · rw [hcond] at hb; simp only [↓reduceIte] at hb
    obtain ⟨fb, _, hb⟩ := step_globalGet hb
    obtain ⟨fb, _, hb⟩ := step_i32Const hb
    obtain ⟨fb, _, hb⟩ := step_i32Shl hb
    obtain ⟨hcb, rfl⟩ := step_ret hb
    rcases hcont with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, rfl, rfl⟩
    · cases hcb.symm.trans h0
    · cases hcb.symm.trans h0
    · cases hcb.symm.trans h0
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      exact ⟨Or.inr rfl, by simp [cacheEpochFor, h1, hcond.1, hcond.2], rfl, rfl⟩
  · simp only [Bool.not_eq_true] at hcond
    rw [hcond] at hb; simp only [Bool.false_eq_true, ↓reduceIte] at hb
    obtain ⟨hcb, rfl⟩ := step_nil hb
    rcases hcont with ⟨_, hrest⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _⟩
    · obtain ⟨f', _, hrest⟩ := step_globalGet hrest
      obtain ⟨f', _, hrest⟩ := step_i32Const hrest
      obtain ⟨f', _, hrest⟩ := step_i32Shl hrest
      obtain ⟨f', _, hrest⟩ := step_i32Const hrest
      obtain ⟨f', _, hrest⟩ := step_i32Or hrest
      obtain ⟨hc, rfl⟩ := step_nil hrest
      have hnot : ¬(a < g 13 ∧ b < g 13) := fun ⟨h1, h2⟩ => by simp [h1, h2] at hcond
      refine ⟨Or.inl hc, ?_, rfl, rfl⟩
      simp only [cacheEpochFor, h1]
      split
      · next ht => simp only [Bool.and_eq_true, decide_eq_true_eq] at ht; exact absurd ht hnot
      · rfl
    · cases hcb.symm.trans h0
    · cases hcb.symm.trans h0
    · cases hcb.symm.trans h0

/-- `$r2_ctx_get` (func 112) & `$chk_ctx_get` (func 212): returns `r2CtxKey m g`, zero writes. -/
theorem eval_ctx_get {fuel : Nat} {g : Nat → UInt32} {m : ByteMem}
    {c : Control} {st' : ByteState}
    (h : byteEvalInstrs verticalEnv fuel ctxGetInstrs
          { locals := initLocals [], globals := g, mem := m, stack := [] } = .ok c st') :
    (c = .normal ∨ c = .ret) ∧ st'.stack = [r2CtxKey m g] ∧ st'.globals = g ∧ st'.mem = m := by
  unfold ctxGetInstrs at h
  obtain ⟨fuel, _, h⟩ := step_globalGet h
  obtain ⟨fuel, _, h⟩ := step_i32Eqz h
  obtain ⟨fb, f', cb, st1, _, _, hb, hcont⟩ := step_ifElse h
  rw [boolToU32_ne_zero] at hb
  by_cases hg6 : (g 6 == 0) = true
  · rw [hg6] at hb; simp only [↓reduceIte] at hb
    obtain ⟨fb, _, hb⟩ := step_i32Const hb
    obtain ⟨hcb, rfl⟩ := step_ret hb
    rcases hcont with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, rfl, rfl⟩
    · cases hcb.symm.trans h0
    · cases hcb.symm.trans h0
    · cases hcb.symm.trans h0
    · exact ⟨Or.inr rfl, by simp [r2CtxKey, hg6], rfl, rfl⟩
  · simp only [Bool.not_eq_true] at hg6
    rw [hg6] at hb; simp only [Bool.false_eq_true, ↓reduceIte] at hb
    obtain ⟨hcb, rfl⟩ := step_nil hb
    rcases hcont with ⟨_, hrest⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _⟩
    · obtain ⟨f', _, hrest⟩ := step_i32Const hrest
      obtain ⟨f', _, hrest⟩ := step_i32Load0 hrest
      obtain ⟨f', _, hrest⟩ := step_globalGet hrest
      obtain ⟨f', _, hrest⟩ := step_i32Eq hrest
      obtain ⟨f', _, hrest⟩ := step_i32Const hrest
      obtain ⟨f', _, hrest⟩ := step_i32Load0 hrest
      obtain ⟨f', _, hrest⟩ := step_globalGet hrest
      obtain ⟨f', _, hrest⟩ := step_i32Eq hrest
      obtain ⟨f', _, hrest⟩ := step_i32And hrest
      rw [boolToU32_and] at hrest
      obtain ⟨fb2, f2, cb2, st2, _, _, hb2, hcont2⟩ := step_ifElse hrest
      rw [boolToU32_ne_zero] at hb2
      by_cases hm : ((m.read32 48 == g 6) && (m.read32 52 == g 11)) = true
      · rw [hm] at hb2; simp only [↓reduceIte] at hb2
        obtain ⟨fb2, _, hb2⟩ := step_i32Const hb2
        obtain ⟨fb2, _, hb2⟩ := step_i32Load0 hb2
        obtain ⟨hcb2, rfl⟩ := step_ret hb2
        rcases hcont2 with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, rfl, rfl⟩
        · cases hcb2.symm.trans h0
        · cases hcb2.symm.trans h0
        · cases hcb2.symm.trans h0
        · exact ⟨Or.inr rfl, by simp [r2CtxKey, hg6, hm], rfl, rfl⟩
      · simp only [Bool.not_eq_true] at hm
        rw [hm] at hb2; simp only [Bool.false_eq_true, ↓reduceIte] at hb2
        obtain ⟨hcb2, rfl⟩ := step_nil hb2
        rcases hcont2 with ⟨_, hrest2⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _⟩
        · obtain ⟨f2, _, hrest2⟩ := step_globalGet hrest2
          obtain ⟨hc, rfl⟩ := step_nil hrest2
          exact ⟨Or.inl hc, by simp [r2CtxKey, hg6, hm], rfl, rfl⟩
        · cases hcb2.symm.trans h0
        · cases hcb2.symm.trans h0
        · cases hcb2.symm.trans h0
    · cases hcb.symm.trans h0
    · cases hcb.symm.trans h0
    · cases hcb.symm.trans h0

/-- `$r2_ctx_for` (func 121): returns `r2CtxForKey m g e`, zero writes. -/
theorem eval_r2_ctx_for {fuel : Nat} {e : UInt32} {g : Nat → UInt32} {m : ByteMem}
    {c : Control} {st' : ByteState}
    (h : byteEvalInstrs verticalEnv fuel r2CtxForInstrs
          { locals := initLocals [e], globals := g, mem := m, stack := [] } = .ok c st') :
    (c = .normal ∨ c = .ret) ∧ st'.stack = [r2CtxForKey m g e] ∧ st'.globals = g ∧ st'.mem = m := by
  unfold r2CtxForInstrs at h
  obtain ⟨fuel, _, h⟩ := step_globalGet h
  obtain ⟨fuel, _, h⟩ := step_i32Eqz h
  obtain ⟨fb, f', cb, st1, _, _, hb, hcont⟩ := step_ifElse h
  rw [boolToU32_ne_zero] at hb
  by_cases hg6 : (g 6 == 0) = true
  · rw [hg6] at hb; simp only [↓reduceIte] at hb
    obtain ⟨fb, _, hb⟩ := step_i32Const hb
    obtain ⟨hcb, rfl⟩ := step_ret hb
    rcases hcont with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, rfl, rfl⟩
    · cases hcb.symm.trans h0
    · cases hcb.symm.trans h0
    · cases hcb.symm.trans h0
    · exact ⟨Or.inr rfl, by simp [r2CtxForKey, hg6], rfl, rfl⟩
  · simp only [Bool.not_eq_true] at hg6
    rw [hg6] at hb; simp only [Bool.false_eq_true, ↓reduceIte] at hb
    obtain ⟨hcb, rfl⟩ := step_nil hb
    rcases hcont with ⟨_, h⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _⟩
    · obtain ⟨f', _, h⟩ := step_localGet h
      have hi0 : initLocals [e] 0 = e := rfl
      rw [hi0] at h
      obtain ⟨_, f', _, _, _, _, _, _, _, hpop, _, hev, htake, h⟩ :=
        step_call (show verticalEnv 129 = some _ from rfl) decode_r2_expr_flags h
      simp only [popArgs] at hpop; cases hpop
      obtain ⟨_, hsF, hgF, hmF⟩ := eval_exprField (off := 28) (by decide) hev
      rw [hsF] at htake; simp only [takeResults] at htake; cases htake
      rw [hgF, hmF] at h; simp only [List.cons_append, List.nil_append] at h
      obtain ⟨f', _, h⟩ := step_i32Const h
      obtain ⟨f', _, h⟩ := step_i32ShrU h
      have h1 : (1 &&& 31 : UInt32) = 1 := rfl
      rw [h1] at h
      obtain ⟨f', _, h⟩ := step_localSet h
      let mf : UInt32 := m.read32 (exprAddr e + 28) >>> 1
      let loc1 := setAt (initLocals [e]) 1 mf
      have hl1_0 : loc1 0 = e := rfl
      have hl1_1 : loc1 1 = mf := rfl
      obtain ⟨f', _, h⟩ := step_localGet h
      change byteEvalInstrs verticalEnv f' _ ⟨loc1, g, m, loc1 1 :: []⟩ = _ at h
      rw [hl1_1] at h
      obtain ⟨fb2, f2, cb2, st2, _, _, hb2, hcont2⟩ := step_ifElse h
      by_cases hmf : (mf != 0) = true
      · rw [hmf] at hb2; simp only [↓reduceIte] at hb2
        obtain ⟨fb2, _, hb2⟩ := step_localGet hb2; rw [hl1_1] at hb2
        obtain ⟨fb2, _, hb2⟩ := step_globalGet hb2
        obtain ⟨fb2, _, hb2⟩ := step_i32LeU hb2
        obtain ⟨fb3, f3, cb3, st3, _, _, hb3, hcont3⟩ := step_ifElse hb2
        rw [boolToU32_ne_zero] at hb3
        by_cases hle : mf ≤ g 6
        · simp only [hle, decide_true, ↓reduceIte] at hb3
          obtain ⟨fb3, _, hb3⟩ := step_localGet hb3; rw [hl1_1] at hb3
          obtain ⟨fb3, _, hb3⟩ := step_i32Const hb3
          obtain ⟨fb3, _, hb3⟩ := step_i32Shl hb3
          have h2 : (2 &&& 31 : UInt32) = 2 := rfl
          rw [h2] at hb3
          obtain ⟨fb3, ea, _, hea, hb3⟩ := step_i32Load hb3
          have hea_eq : ea = (0x39C00000 : UInt32) + (mf <<< 2) := by
            unfold effectiveAddr at hea; split at hea <;> cases hea; rfl
          subst hea_eq
          obtain ⟨hcb3, rfl⟩ := step_ret hb3
          rcases hcont3 with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, rfl, rfl⟩
          · cases hcb3.symm.trans h0
          · cases hcb3.symm.trans h0
          · cases hcb3.symm.trans h0
          · rcases hcont2 with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, rfl, rfl⟩
            · cases h0
            · cases h0
            · cases h0
            · exact ⟨Or.inr rfl, by simp [r2CtxForKey, hg6, mf, hmf, hle], rfl, rfl⟩
        · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte] at hb3
          obtain ⟨hcb3, rfl⟩ := step_nil hb3
          rcases hcont3 with ⟨_, h3⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _⟩
          · obtain ⟨f3, _, h3⟩ := step_globalGet h3
            obtain ⟨hcb2, rfl⟩ := step_ret h3
            rcases hcont2 with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, rfl, rfl⟩
            · cases hcb2.symm.trans h0
            · cases hcb2.symm.trans h0
            · cases hcb2.symm.trans h0
            · exact ⟨Or.inr rfl, by simp [r2CtxForKey, hg6, mf, hmf, hle], rfl, rfl⟩
          · cases hcb3.symm.trans h0
          · cases hcb3.symm.trans h0
          · cases hcb3.symm.trans h0
      · simp only [Bool.not_eq_true] at hmf
        rw [hmf] at hb2; simp only [Bool.false_eq_true, ↓reduceIte] at hb2
        obtain ⟨hcb2, rfl⟩ := step_nil hb2
        rcases hcont2 with ⟨_, h2⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _⟩
        · obtain ⟨f2, _, h2⟩ := step_i32Const h2
          obtain ⟨f2, _, h2⟩ := step_localGet h2; rw [hl1_0] at h2
          obtain ⟨f2, _, h2⟩ := step_i32Const h2
          obtain ⟨f2, _, h2⟩ := step_i32Shl h2
          obtain ⟨f2, _, h2⟩ := step_i32Add h2
          have h5 : (5 &&& 31 : UInt32) = 5 := rfl
          rw [h5] at h2
          have ha20 : (0x06800014 : UInt32) + (e <<< 5) = exprAddr e + 20 := by
            unfold exprAddr
            rw [show (0x06800014 : UInt32) = (0x06800000 : UInt32) + 20 from by decide]
            rw [UInt32.add_assoc, UInt32.add_comm 20 (e <<< 5), ← UInt32.add_assoc]
          rw [ha20] at h2
          obtain ⟨f2, _, h2⟩ := step_i32Load0 h2
          obtain ⟨f2, _, h2⟩ := step_i32Eqz h2
          obtain ⟨fb3, f3, cb3, st3, _, _, hb3, hcont3⟩ := step_ifElse h2
          rw [boolToU32_ne_zero] at hb3
          by_cases h20 : (m.read32 (exprAddr e + 20) == 0) = true
          · rw [h20] at hb3; simp only [↓reduceIte] at hb3
            obtain ⟨_, fb3, _, _, _, _, _, _, _, hpop2, _, hev2, htake2, hb3⟩ :=
              step_call (show verticalEnv 117 = some _ from rfl) decode_r2_ctx_get hb3
            simp only [popArgs] at hpop2; cases hpop2
            obtain ⟨_, hs2, hg2, hm2⟩ := eval_ctx_get hev2
            rw [hs2] at htake2; simp only [takeResults] at htake2; cases htake2
            rw [hg2, hm2] at hb3; simp only [List.cons_append, List.nil_append] at hb3
            obtain ⟨hcb3, rfl⟩ := step_ret hb3
            rcases hcont3 with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, rfl, rfl⟩
            · cases hcb3.symm.trans h0
            · cases hcb3.symm.trans h0
            · cases hcb3.symm.trans h0
            · exact ⟨Or.inr rfl, by simp [r2CtxForKey, hg6, mf, hmf, h20], rfl, rfl⟩
          · simp only [Bool.not_eq_true] at h20
            rw [h20] at hb3; simp only [Bool.false_eq_true, ↓reduceIte] at hb3
            obtain ⟨hcb3, rfl⟩ := step_nil hb3
            rcases hcont3 with ⟨_, h3⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _⟩
            · obtain ⟨f3, _, h3⟩ := step_i32Const h3
              obtain ⟨hc, rfl⟩ := step_nil h3
              exact ⟨Or.inl hc, by simp [r2CtxForKey, hg6, mf, hmf, h20], rfl, rfl⟩
            · cases hcb3.symm.trans h0
            · cases hcb3.symm.trans h0
            · cases hcb3.symm.trans h0
        · cases hcb2.symm.trans h0
        · cases hcb2.symm.trans h0
        · cases hcb2.symm.trans h0
    · cases hcb.symm.trans h0
    · cases hcb.symm.trans h0
    · cases hcb.symm.trans h0

/-- `$chk_is_closed` (func 218) over `ByteMem`: if it returns `[1]`, then `(A.denoteExpr e).isClosed`
    with ZERO memory writes and ZERO global mutations! -/
theorem eval_chk_is_closed_sound {fuel : Nat} {m : ByteMem} {g : Nat → UInt32}
    {env : VEnv} {lctx : VLctx} (A : ArenaValid m g env lctx)
    {e : UInt32} (he : A.exprValid e)
    {c : Control} {st' : ByteState}
    (h : byteEvalInstrs verticalEnv fuel chkIsClosedInstrs
          { locals := initLocals [e], globals := g, mem := m, stack := [] } = .ok c st')
    (hres : st'.stack = [1]) :
    (A.denoteExpr e).isClosed ∧ st'.globals = g ∧ st'.mem = m := by
  unfold chkIsClosedInstrs at h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  simp only [initLocals, List.getD, List.getElem?_cons_zero, Option.getD_some] at h
  obtain ⟨fuel, _, h⟩ := step_i32Eqz h
  have hne0 : (e == 0) = false := beq_false_of_ne (A.expr_valid_ne0 e he)
  rw [hne0] at h
  obtain ⟨fb0, fuel, cb0, st0, _, _, hb0, hcont0⟩ := step_ifElse h
  rw [boolToU32_ne_zero] at hb0; simp only [Bool.false_eq_true, ↓reduceIte] at hb0
  obtain ⟨hcb0, rfl⟩ := step_nil hb0
  rcases hcont0 with ⟨_, h⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _⟩
  · obtain ⟨fuel, _, h⟩ := step_localGet h
    simp only [initLocals, List.getD, List.getElem?_cons_zero, Option.getD_some] at h
    obtain ⟨fc1, fuel, args1, cs1, res1, rv1, cc1, _, _, hpop1, _, hev1, htake1, h⟩ :=
      step_call (show verticalEnv 211 = some _ from rfl) decode_chk_expr_loose_bvar h
    simp only [popArgs] at hpop1; cases hpop1
    obtain ⟨_, hs1, hg1, hm1⟩ := eval_exprField (off := 24) (by decide) hev1
    rw [hs1] at htake1; simp only [takeResults] at htake1; cases htake1
    rw [hg1, hm1] at h; simp only [List.cons_append, List.nil_append] at h
    obtain ⟨fb1, fuel, cb1, st1, _, _, hb1, hcont1⟩ := step_ifElse h
    by_cases hlbr : (m.read32 (exprAddr e + 24) != 0) = true
    · rw [hlbr] at hb1; simp only [↓reduceIte] at hb1
      exfalso
      obtain ⟨fb1, _, hb1⟩ := step_i32Const hb1
      obtain ⟨fb1, _, hb1⟩ := step_localGet hb1
      obtain ⟨fb1, _, hb1⟩ := step_localGet hb1
      simp only [initLocals, List.getD, List.getElem?_cons_zero, Option.getD_some] at hb1
      obtain ⟨_, fb1, _, _, _, _, _, _, _, hpop2, _, hev2, htake2, hb1⟩ :=
        step_call (show verticalEnv 211 = some _ from rfl) decode_chk_expr_loose_bvar hb1
      simp only [popArgs] at hpop2; cases hpop2
      obtain ⟨_, hs2, _, _⟩ := eval_exprField (off := 24) (by decide) hev2
      rw [hs2] at htake2; simp only [takeResults] at htake2; cases htake2
      simp only [List.cons_append] at hb1
      obtain ⟨_, fb1, _, _, _, _, _, _, _, hpop3, _, _, htake3, hb1⟩ :=
        step_call (show verticalEnv 4 = some _ from rfl) decode_set_error hb1
      simp only [popArgs] at hpop3; cases hpop3
      simp only [takeResults] at htake3; cases htake3
      simp only [List.nil_append] at hb1
      obtain ⟨fb1, _, hb1⟩ := step_i32Const hb1
      obtain ⟨hcb1, rfl⟩ := step_ret hb1
      rcases hcont1 with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, _, rfl⟩
      · cases hcb1.symm.trans h0
      · cases hcb1.symm.trans h0
      · cases hcb1.symm.trans h0
      · simp at hres
    · simp only [Bool.not_eq_true] at hlbr
      rw [hlbr] at hb1; simp only [Bool.false_eq_true, ↓reduceIte] at hb1
      have hlbr0 : m.read32 (exprAddr e + 24) = 0 := Decidable.byContradiction fun hne => by
        have := bne_iff_ne.mpr hne; rw [this] at hlbr; cases hlbr
      obtain ⟨hcb1, rfl⟩ := step_nil hb1
      rcases hcont1 with ⟨_, h⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _⟩
      · obtain ⟨fuel, _, h⟩ := step_localGet h
        simp only [initLocals, List.getD, List.getElem?_cons_zero, Option.getD_some] at h
        obtain ⟨fc2, fuel, args2, cs2, res2, rv2, cc2, _, _, hpop2, _, hev2, htake2, h⟩ :=
          step_call (show verticalEnv 212 = some _ from rfl) decode_chk_expr_flags h
        simp only [popArgs] at hpop2; cases hpop2
        obtain ⟨_, hs2, hg2, hm2⟩ := eval_exprField (off := 28) (by decide) hev2
        rw [hs2] at htake2; simp only [takeResults] at htake2; cases htake2
        rw [hg2, hm2] at h; simp only [List.cons_append, List.nil_append] at h
        obtain ⟨fuel, _, h⟩ := step_i32Const h
        obtain ⟨fuel, _, h⟩ := step_i32And h
        obtain ⟨fb2, fuel, cb2, st2, _, _, hb2, hcont2⟩ := step_ifElse h
        by_cases hfv : ((m.read32 (exprAddr e + 28) &&& 1) != 0) = true
        · rw [hfv] at hb2; simp only [↓reduceIte] at hb2
          exfalso
          obtain ⟨fb2, _, hb2⟩ := step_i32Const hb2
          obtain ⟨fb2, _, hb2⟩ := step_localGet hb2
          obtain ⟨fb2, _, hb2⟩ := step_i32Const hb2
          obtain ⟨_, fb2, _, _, _, _, _, _, _, hpop3, _, _, htake3, hb2⟩ :=
            step_call (show verticalEnv 4 = some _ from rfl) decode_set_error hb2
          simp only [popArgs] at hpop3; cases hpop3
          simp only [takeResults] at htake3; cases htake3
          simp only [List.nil_append] at hb2
          obtain ⟨fb2, _, hb2⟩ := step_i32Const hb2
          obtain ⟨hcb2, rfl⟩ := step_ret hb2
          rcases hcont2 with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, _, rfl⟩
          · cases hcb2.symm.trans h0
          · cases hcb2.symm.trans h0
          · cases hcb2.symm.trans h0
          · simp at hres
        · simp only [Bool.not_eq_true] at hfv
          rw [hfv] at hb2; simp only [Bool.false_eq_true, ↓reduceIte] at hb2
          have hfv0 : (m.read32 (exprAddr e + 28) &&& 1) = 0 := Decidable.byContradiction fun hne => by
            have := bne_iff_ne.mpr hne; rw [this] at hfv; cases hfv
          obtain ⟨hcb2, rfl⟩ := step_nil hb2
          rcases hcont2 with ⟨_, h⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _⟩
          · obtain ⟨fuel, _, h⟩ := step_i32Const h
            obtain ⟨_, rfl⟩ := step_nil h
            exact ⟨⟨(A.lbr_eq_zero_iff e he).mp hlbr0, (A.fvar_eq_zero_iff e he).mp hfv0⟩, rfl, rfl⟩
          · cases hcb2.symm.trans h0
          · cases hcb2.symm.trans h0
          · cases hcb2.symm.trans h0
      · cases hcb1.symm.trans h0
      · cases hcb1.symm.trans h0
      · cases hcb1.symm.trans h0
  · cases hcb0.symm.trans h0
  · cases hcb0.symm.trans h0
  · cases hcb0.symm.trans h0

/-- Top-level `byteExecRaw` soundness of `$chk_is_closed` (func 218) over `ByteMem`. -/
theorem chk_is_closed_sound {fuel : Nat} {m m' : ByteMem} {g g' : Nat → UInt32}
    {env : VEnv} {lctx : VLctx} (A : ArenaValid m g env lctx)
    {e : UInt32} (he : A.exprValid e)
    (h : byteExecRaw verticalEnv fuel rawBody_chk_is_closed [e] g m = some ([1], g', m')) :
    (A.denoteExpr e).isClosed ∧ g' = g ∧ m' = m := by
  obtain ⟨_, st', _, hev, hst, hg, hm⟩ := byteExecRaw_inv decode_chk_is_closed h
  obtain ⟨hcl, hg', hm'⟩ := eval_chk_is_closed_sound A he hev hst
  exact ⟨hcl, hg.symm.trans hg', hm.symm.trans hm'⟩

/-- `$chk_infer_cache_get` (func 231) over `ByteMem`: read-only! If it returns `[ty]` with `ty ≠ 0`,
    then `A.exprValid ty ∧ HasType env lctx (A.denoteExpr e) (A.denoteExpr ty)`! -/
theorem eval_chk_infer_cache_get_sound {fuel : Nat} {m : ByteMem} {g : Nat → UInt32}
    {env : VEnv} {lctx : VLctx} (A : ArenaValid m g env lctx)
    {e lk : UInt32} (he : A.exprValid e)
    (hlk : lk = r2CtxForKey m g e)
    {c : Control} {st' : ByteState}
    (h : byteEvalInstrs verticalEnv fuel chkInferCacheGetInstrs
          { locals := initLocals [e, lk], globals := g, mem := m, stack := [] } = .ok c st') :
    (c = .normal ∨ c = .ret) ∧ st'.globals = g ∧ st'.mem = m ∧
    ∃ ty : UInt32, st'.stack = [ty] ∧
      (ty ≠ 0 → A.exprValid ty ∧ HasType env lctx (A.denoteExpr e) (A.denoteExpr ty)) := by
  unfold chkInferCacheGetInstrs at h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  have hi0 : initLocals [e, lk] 0 = e := rfl
  have hi1 : initLocals [e, lk] 1 = lk := rfl
  rw [hi0] at h
  obtain ⟨fuel, _, h⟩ := step_i32Const h
  obtain ⟨fuel, _, h⟩ := step_i32Mul h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  rw [hi1] at h
  obtain ⟨fuel, _, h⟩ := step_i32Const h
  obtain ⟨fuel, _, h⟩ := step_i32Mul h
  obtain ⟨fuel, _, h⟩ := step_i32Xor h
  obtain ⟨fuel, _, h⟩ := step_localSet h
  let hval : UInt32 := (e * 0x9E3779B1) ^^^ (lk * 0x85EBCA6B)
  let loc2 := setAt (initLocals [e, lk]) 2 hval
  have hl2 : loc2 2 = hval := rfl
  obtain ⟨fuel, _, h⟩ := step_i32Const h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  change byteEvalInstrs verticalEnv fuel _ ⟨loc2, g, m, loc2 2 :: loc2 2 :: 0x36000000 :: []⟩ = _ at h
  rw [hl2] at h
  obtain ⟨fuel, _, h⟩ := step_i32Const h
  obtain ⟨fuel, _, h⟩ := step_i32ShrU h
  obtain ⟨fuel, _, h⟩ := step_i32Xor h
  obtain ⟨fuel, _, h⟩ := step_i32Const h
  obtain ⟨fuel, _, h⟩ := step_i32And h
  obtain ⟨fuel, _, h⟩ := step_i32Const h
  obtain ⟨fuel, _, h⟩ := step_i32Shl h
  obtain ⟨fuel, _, h⟩ := step_i32Add h
  have h16 : (16 &&& 31 : UInt32) = 16 := rfl
  have h4  : (4 &&& 31 : UInt32) = 4 := rfl
  rw [h16, h4] at h
  let caddr : UInt32 := inferCacheAddr e lk
  have hcaddr_eq : (0x36000000 : UInt32) +
      (((hval ^^^ (hval >>> 16)) &&& 0x3FFF) <<< 4) = caddr := rfl
  rw [hcaddr_eq] at h
  obtain ⟨fuel, _, h⟩ := step_localSet h
  let loc3 := setAt loc2 3 caddr
  have hl3_0 : loc3 0 = e := rfl
  have hl3_1 : loc3 1 = lk := rfl
  have hl3_3 : loc3 3 = caddr := rfl
  obtain ⟨fuel, _, h⟩ := step_localGet h
  change byteEvalInstrs verticalEnv fuel _ ⟨loc3, g, m, loc3 3 :: []⟩ = _ at h
  rw [hl3_3] at h
  obtain ⟨fuel, _, h⟩ := step_i32Load0 h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  rw [hl3_0] at h
  obtain ⟨fuel, _, h⟩ := step_i32Eq h
  obtain ⟨fb1, fuel, cb1, st1, _, _, hb1, hcont1⟩ := step_ifElse h
  rw [boolToU32_ne_zero] at hb1
  by_cases heqE : (m.read32 caddr == e) = true
  · rw [heqE] at hb1; simp only [↓reduceIte] at hb1
    have he_eq : m.read32 caddr = e := eq_of_beq heqE
    obtain ⟨fb1, _, hb1⟩ := step_localGet hb1
    rw [hl3_3] at hb1
    obtain ⟨fb1, ea4, _, hea4, hb1⟩ := step_i32Load hb1
    obtain ⟨fb1, _, hb1⟩ := step_localGet hb1
    rw [hl3_1] at hb1
    obtain ⟨fb1, _, hb1⟩ := step_i32Eq hb1
    obtain ⟨fb1, _, hb1⟩ := step_localGet hb1
    rw [hl3_3] at hb1
    obtain ⟨fb1, ea12, _, hea12, hb1⟩ := step_i32Load hb1
    have hea4_eq : ea4 = caddr + 4 := by
      unfold effectiveAddr at hea4; split at hea4 <;> cases hea4; exact UInt32.add_comm _ _
    have hea12_eq : ea12 = caddr + 12 := by
      unfold effectiveAddr at hea12; split at hea12 <;> cases hea12; exact UInt32.add_comm _ _
    subst hea4_eq; subst hea12_eq
    obtain ⟨fc, fb1, args, cs, resSt, rv, cc, _, _, hpop, _, hev13, htake, hb1⟩ :=
      step_call (show verticalEnv 13 = some _ from rfl) decode_cache_epoch_valid hb1
    simp only [popArgs] at hpop; cases hpop
    obtain ⟨_, hs13, hg13, hm13⟩ := eval_cache_epoch_valid hev13
    rw [hs13] at htake; simp only [takeResults] at htake; cases htake
    rw [hg13, hm13] at hb1; simp only [List.cons_append] at hb1
    obtain ⟨fb1, _, hb1⟩ := step_i32And hb1
    rw [boolToU32_and] at hb1
    obtain ⟨fb2, fb1, cb2, st2, _, _, hb2, hcont2⟩ := step_ifElse hb1
    rw [boolToU32_ne_zero] at hb2
    by_cases hcond2 : ((m.read32 (caddr + 4) == lk) && cacheEpochValid g (m.read32 (caddr + 12))) = true
    · rw [hcond2] at hb2; simp only [↓reduceIte] at hb2
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond2
      obtain ⟨hlk_eq, hep_valid⟩ := hcond2
      obtain ⟨fb2, _, hb2⟩ := step_localGet hb2
      rw [hl3_3] at hb2
      obtain ⟨fb2, ea8, _, hea8, hb2⟩ := step_i32Load hb2
      have hea8_eq : ea8 = caddr + 8 := by
        unfold effectiveAddr at hea8; split at hea8 <;> cases hea8; exact UInt32.add_comm _ _
      subst hea8_eq
      obtain ⟨fb2, _, hb2⟩ := step_localSet hb2
      let loc4 := setAt loc3 4 (m.read32 (caddr + 8))
      have hl4_4 : loc4 4 = m.read32 (caddr + 8) := rfl
      obtain ⟨fb2, _, hb2⟩ := step_localGet hb2
      change byteEvalInstrs verticalEnv fb2 _ ⟨loc4, g, m, loc4 4 :: []⟩ = _ at hb2
      rw [hl4_4] at hb2
      obtain ⟨fb2, _, hb2⟩ := step_i32Const hb2
      obtain ⟨fb2, _, hb2⟩ := step_i32GeS hb2
      obtain ⟨fb2, _, hb2⟩ := step_globalGet hb2
      obtain ⟨fb2, _, hb2⟩ := step_i32Or hb2
      obtain ⟨fb3, fb2, cb3, st3, _, _, hb3, hcont3⟩ := step_ifElse hb2
      by_cases hcond3 : ((boolToU32 (decide (toInt32 0 ≤ toInt32 (m.read32 (caddr + 8)))) ||| g 41) != 0) = true
      · rw [hcond3] at hb3; simp only [↓reduceIte] at hb3
        obtain ⟨fb3, _, hb3⟩ := step_localGet hb3
        rw [hl4_4] at hb3
        obtain ⟨fb3, _, hb3⟩ := step_i32Const hb3
        obtain ⟨fb3, _, hb3⟩ := step_i32And hb3
        obtain ⟨hcb3, rfl⟩ := step_ret hb3
        rcases hcont3 with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, rfl, rfl⟩
        · cases hcb3.symm.trans h0
        · cases hcb3.symm.trans h0
        · cases hcb3.symm.trans h0
        · rcases hcont2 with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, rfl, rfl⟩
          · cases h0
          · cases h0
          · cases h0
          · rcases hcont1 with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, rfl, rfl⟩
            · cases h0
            · cases h0
            · cases h0
            · refine ⟨Or.inr rfl, rfl, rfl, m.read32 (caddr + 8) &&& 0x7FFFFFFF, rfl, fun htyNe => ?_⟩
              have hmode : toInt32 (m.read32 (caddr + 8)) ≥ 0 ∨ g 41 ≠ 0 := by
                by_cases hg41 : g 41 = 0
                · left
                  rw [hg41, UInt32.or_zero, boolToU32_ne_zero, decide_eq_true_eq] at hcond3
                  exact hcond3
                · exact Or.inr hg41
              have hcs := A.infer_cache_sound (inferCacheSlot e lk) (inferCacheSlot_lt e lk)
              have hres_ty := hcs (by change A.exprValid (m.read32 caddr); rw [he_eq]; exact he)
                hep_valid
                (by change m.read32 (caddr + 4) = r2CtxForKey m g (m.read32 caddr)
                    rw [hlk_eq, he_eq]; exact hlk)
                hmode htyNe
              change A.exprValid (m.read32 (caddr + 8) &&& 0x7FFFFFFF) ∧
                     HasType env lctx (A.denoteExpr (m.read32 caddr)) (A.denoteExpr (m.read32 (caddr + 8) &&& 0x7FFFFFFF)) at hres_ty
              rw [he_eq] at hres_ty
              exact hres_ty
      · simp only [Bool.not_eq_true] at hcond3
        rw [hcond3] at hb3; simp only [Bool.false_eq_true, ↓reduceIte] at hb3
        obtain ⟨hcb3, rfl⟩ := step_nil hb3
        rcases hcont3 with ⟨_, h3⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _⟩
        · obtain ⟨hcb2, rfl⟩ := step_nil h3
          rcases hcont2 with ⟨_, h2⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _⟩
          · obtain ⟨hcb1, rfl⟩ := step_nil h2
            rcases hcont1 with ⟨_, h1⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _⟩
            · obtain ⟨fuel, _, h1⟩ := step_i32Const h1
              obtain ⟨hc, rfl⟩ := step_nil h1
              exact ⟨Or.inl hc, rfl, rfl, 0, rfl, fun h => absurd rfl h⟩
            · cases hcb1.symm.trans h0
            · cases hcb1.symm.trans h0
            · cases hcb1.symm.trans h0
          · cases hcb2.symm.trans h0
          · cases hcb2.symm.trans h0
          · cases hcb2.symm.trans h0
        · cases hcb3.symm.trans h0
        · cases hcb3.symm.trans h0
        · cases hcb3.symm.trans h0
    · simp only [Bool.not_eq_true] at hcond2
      rw [hcond2] at hb2; simp only [Bool.false_eq_true, ↓reduceIte] at hb2
      obtain ⟨hcb2, rfl⟩ := step_nil hb2
      rcases hcont2 with ⟨_, h2⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _⟩
      · obtain ⟨hcb1, rfl⟩ := step_nil h2
        rcases hcont1 with ⟨_, h1⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _⟩
        · obtain ⟨fuel, _, h1⟩ := step_i32Const h1
          obtain ⟨hc, rfl⟩ := step_nil h1
          exact ⟨Or.inl hc, rfl, rfl, 0, rfl, fun h => absurd rfl h⟩
        · cases hcb1.symm.trans h0
        · cases hcb1.symm.trans h0
        · cases hcb1.symm.trans h0
      · cases hcb2.symm.trans h0
      · cases hcb2.symm.trans h0
      · cases hcb2.symm.trans h0
  · simp only [Bool.not_eq_true] at heqE
    rw [heqE] at hb1; simp only [Bool.false_eq_true, ↓reduceIte] at hb1
    obtain ⟨hcb1, rfl⟩ := step_nil hb1
    rcases hcont1 with ⟨_, h1⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _⟩
    · obtain ⟨fuel, _, h1⟩ := step_i32Const h1
      obtain ⟨hc, rfl⟩ := step_nil h1
      exact ⟨Or.inl hc, rfl, rfl, 0, rfl, fun h => absurd rfl h⟩
    · cases hcb1.symm.trans h0
    · cases hcb1.symm.trans h0
    · cases hcb1.symm.trans h0

/-- `$chk_infer_cache_put` (func 232) over `ByteMem`: preserves `ArenaValid` whenever
    `HasType env lctx (A.denoteExpr e) (A.denoteExpr res)`! -/
theorem eval_chk_infer_cache_put_sound {fuel : Nat} {m : ByteMem} {g : Nat → UInt32}
    {env : VEnv} {lctx : VLctx} (A : ArenaValid m g env lctx)
    {e lk res : UInt32} (hres : A.exprValid res)
    (hty : HasType env lctx (A.denoteExpr e) (A.denoteExpr res))
    {c : Control} {st' : ByteState}
    (h : byteEvalInstrs verticalEnv fuel chkInferCachePutInstrs
          { locals := initLocals [e, lk, res], globals := g, mem := m, stack := [] } = .ok c st') :
    c = .normal ∧ st'.stack = [] ∧ st'.globals = g ∧
    memAgreeOn m st'.mem 0x2C 0x36000000 ∧
    memAgreeOn m st'.mem 0x37400000 Kernel.memSizeBytes ∧
    ∃ A' : ArenaValid st'.mem g env lctx,
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr ∧
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel := by
  unfold chkInferCachePutInstrs at h
  have hi0 : initLocals [e, lk, res] 0 = e := rfl
  have hi1 : initLocals [e, lk, res] 1 = lk := rfl
  obtain ⟨fuel, _, h⟩ := step_localGet h; rw [hi0] at h
  obtain ⟨fuel, _, h⟩ := step_i32Const h
  obtain ⟨fuel, _, h⟩ := step_i32Mul h
  obtain ⟨fuel, _, h⟩ := step_localGet h; rw [hi1] at h
  obtain ⟨fuel, _, h⟩ := step_i32Const h
  obtain ⟨fuel, _, h⟩ := step_i32Mul h
  obtain ⟨fuel, _, h⟩ := step_i32Xor h
  obtain ⟨fuel, _, h⟩ := step_localSet h
  let hval : UInt32 := (e * 0x9E3779B1) ^^^ (lk * 0x85EBCA6B)
  let loc3 := setAt (initLocals [e, lk, res]) 3 hval
  have hl3 : loc3 3 = hval := rfl
  obtain ⟨fuel, _, h⟩ := step_i32Const h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  change byteEvalInstrs verticalEnv fuel _ ⟨loc3, g, m, loc3 3 :: loc3 3 :: 0x36000000 :: []⟩ = _ at h
  rw [hl3] at h
  obtain ⟨fuel, _, h⟩ := step_i32Const h
  obtain ⟨fuel, _, h⟩ := step_i32ShrU h
  obtain ⟨fuel, _, h⟩ := step_i32Xor h
  obtain ⟨fuel, _, h⟩ := step_i32Const h
  obtain ⟨fuel, _, h⟩ := step_i32And h
  obtain ⟨fuel, _, h⟩ := step_i32Const h
  obtain ⟨fuel, _, h⟩ := step_i32Shl h
  obtain ⟨fuel, _, h⟩ := step_i32Add h
  have h16 : (16 &&& 31 : UInt32) = 16 := rfl
  have h4  : (4 &&& 31 : UInt32) = 4 := rfl
  have h31 : (31 &&& 31 : UInt32) = 31 := rfl
  rw [h16, h4] at h
  let caddr : UInt32 := inferCacheAddr e lk
  have hcaddr_eq : (0x36000000 : UInt32) +
      (((hval ^^^ (hval >>> 16)) &&& 0x3FFF) <<< 4) = caddr := rfl
  rw [hcaddr_eq] at h
  obtain ⟨fuel, _, h⟩ := step_localSet h
  let loc4 := setAt loc3 4 caddr
  have hl4_0 : loc4 0 = e := rfl
  have hl4_1 : loc4 1 = lk := rfl
  have hl4_2 : loc4 2 = res := rfl
  have hl4_4 : loc4 4 = caddr := rfl
  obtain ⟨fuel, _, h⟩ := step_localGet h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  change byteEvalInstrs verticalEnv fuel _ ⟨loc4, g, m, loc4 0 :: loc4 4 :: []⟩ = _ at h
  rw [hl4_0, hl4_4] at h
  obtain ⟨fuel, ea0, m1, _, hea0, hs1, h⟩ := step_i32Store h
  rw [effectiveAddr_zero] at hea0; cases hea0
  obtain ⟨fuel, _, h⟩ := step_localGet h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  rw [hl4_1, hl4_4] at h
  obtain ⟨fuel, ea4, m2, _, hea4, hs2, h⟩ := step_i32Store h
  have hea4_eq : ea4 = caddr + 4 := by
    unfold effectiveAddr at hea4; split at hea4 <;> cases hea4; exact UInt32.add_comm _ _
  subst hea4_eq
  obtain ⟨fuel, _, h⟩ := step_localGet h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  rw [hl4_2, hl4_4] at h
  obtain ⟨fuel, _, h⟩ := step_globalGet h
  obtain ⟨fuel, _, h⟩ := step_i32Const h
  obtain ⟨fuel, _, h⟩ := step_i32Shl h
  obtain ⟨fuel, _, h⟩ := step_i32Or h
  rw [h31] at h
  obtain ⟨fuel, ea8, m3, _, hea8, hs3, h⟩ := step_i32Store h
  have hea8_eq : ea8 = caddr + 8 := by
    unfold effectiveAddr at hea8; split at hea8 <;> cases hea8; exact UInt32.add_comm _ _
  subst hea8_eq
  obtain ⟨fuel, _, h⟩ := step_localGet h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  rw [hl4_0, hl4_2, hl4_4] at h
  obtain ⟨fc, fuel, args, cs, resSt, rv, cc, _, _, hpop, _, hev12, htake, h⟩ :=
    step_call (show verticalEnv 12 = some _ from rfl) decode_cache_epoch_for h
  simp only [popArgs] at hpop; cases hpop
  obtain ⟨_, hs12, hg12, hm12⟩ := eval_cache_epoch_for hev12
  rw [hs12] at htake; simp only [takeResults] at htake; cases htake
  rw [hg12, hm12] at h; simp only [List.cons_append] at h
  obtain ⟨fuel, ea12, m4, _, hea12, hs4, h⟩ := step_i32Store h
  have hea12_eq : ea12 = caddr + 12 := by
    unfold effectiveAddr at hea12; split at hea12 <;> cases hea12; exact UInt32.add_comm _ _
  subst hea12_eq
  obtain ⟨hc, rfl⟩ := step_nil h
  let A' := ArenaValid.preserveInferCachePut A hres hty hs1 hs2 hs3 hs4
  have hslotLt : (inferCacheSlot e lk).toNat < 16384 := by
    unfold inferCacheSlot
    rw [UInt32.toNat_and]
    have hm : (0x3FFF : UInt32).toNat = 16383 := by decide
    rw [hm]; exact Nat.lt_succ_of_le Nat.and_le_right
  have hc0 : caddr.toNat = 0x36000000 + (inferCacheSlot e lk).toNat * 16 := by
    unfold caddr inferCacheAddr
    rw [UInt32.toNat_add, UInt32.toNat_shiftLeft]
    have h4m : (4 : UInt32).toNat % 32 = 4 := by decide
    rw [h4m]; simp only [Nat.shiftLeft_eq]
    have hb : (0x36000000 : UInt32).toNat = 0x36000000 := rfl
    rw [hb, Nat.mod_eq_of_lt (by omega)]; omega
  have hc4 : (caddr + 4).toNat = caddr.toNat + 4 := by
    rw [UInt32.toNat_add]; have h4 : (4 : UInt32).toNat = 4 := rfl; rw [h4, Nat.mod_eq_of_lt (by omega)]
  have hc8 : (caddr + 8).toNat = caddr.toNat + 8 := by
    rw [UInt32.toNat_add]; have h8 : (8 : UInt32).toNat = 8 := rfl; rw [h8, Nat.mod_eq_of_lt (by omega)]
  have hc12 : (caddr + 12).toNat = caddr.toNat + 12 := by
    rw [UInt32.toNat_add]; have h12 : (12 : UInt32).toNat = 12 := rfl; rw [h12, Nat.mod_eq_of_lt (by omega)]
  have hlo : memAgreeOn m m4 0x2C 0x36000000 :=
    memAgreeOn_trans (memAgreeOn_store32_disjoint hs1 (by omega) (Or.inr (by omega)))
      (memAgreeOn_trans (memAgreeOn_store32_disjoint hs2 (by omega) (Or.inr (by omega)))
        (memAgreeOn_trans (memAgreeOn_store32_disjoint hs3 (by omega) (Or.inr (by omega)))
          (memAgreeOn_store32_disjoint hs4 (by omega) (Or.inr (by omega)))))
  have hhi : memAgreeOn m m4 0x37400000 Kernel.memSizeBytes :=
    memAgreeOn_trans (memAgreeOn_store32_disjoint hs1 (by omega) (Or.inl (by omega)))
      (memAgreeOn_trans (memAgreeOn_store32_disjoint hs2 (by omega) (Or.inl (by omega)))
        (memAgreeOn_trans (memAgreeOn_store32_disjoint hs3 (by omega) (Or.inl (by omega)))
          (memAgreeOn_store32_disjoint hs4 (by omega) (Or.inl (by omega)))))
  exact ⟨hc, rfl, rfl, hlo, hhi, A', rfl, rfl, rfl, rfl⟩

end Proofs.VerticalLeaf
