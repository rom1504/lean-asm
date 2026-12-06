import Wasm.Eval
import Kernel
import Spec.TypeTheory
import Generated.VerticalBytes

/-!
  `Proofs.VerticalCore` — Core `ByteMem` Representation Invariant (`ArenaValid`),
  Frame Preservation Lemmas, and Leaf/Mid-Level Wasm32 Bytecode Soundness Proofs
  for Wave 18 Track 2 (Vertical End-to-End Soundness Slice F1).
-/

namespace Proofs.VerticalCore

open Wasm Kernel Spec Generated.Vertical

-- =============================================================================
-- 1. Mechanical SHA-256 Lock & Concrete Wasm32 `ModuleEnv` (`verticalEnv`)
-- =============================================================================

/-- Mechanical SHA-256 lock: `VerticalBytes` and `KernelBytes` come from the exact same binary. -/
theorem vertical_sha256_matches_kernel :
    Generated.Vertical.wasmSha256 = Generated.wasmSha256 := rfl

/-- Concrete `ModuleEnv` populated with exact raw Wasm32 bytecode from `build/lean_kernel_wasi.wasm`. -/
def verticalEnv : ModuleEnv := fun fidx =>
  if fidx == FuncId.set_error then
    some { numParams := 3, numResults := 0, rawBytes := rawBody_set_error }
  else if fidx == FuncId.stat_inc then
    some { numParams := 1, numResults := 0, rawBytes := rawBody_stat_inc }
  else if fidx == FuncId.cache_epoch_for then
    some { numParams := 2, numResults := 1, rawBytes := rawBody_cache_epoch_for }
  else if fidx == FuncId.cache_epoch_valid then
    some { numParams := 1, numResults := 1, rawBytes := rawBody_cache_epoch_valid }
  else if fidx == FuncId.lctx_get_type then
    some { numParams := 1, numResults := 1, rawBytes := rawBody_lctx_get_type }
  else if fidx == FuncId.hash_mix then
    some { numParams := 2, numResults := 1, rawBytes := rawBody_hash_mix }
  else if fidx == FuncId.rehash_level_ht then
    some { numParams := 0, numResults := 0, rawBytes := rawBody_rehash_level_ht }
  else if fidx == FuncId.level_intern then
    some { numParams := 3, numResults := 1, rawBytes := rawBody_level_intern }
  else if fidx == FuncId.level_mk_succ then
    some { numParams := 1, numResults := 1, rawBytes := rawBody_level_mk_succ }
  else if fidx == FuncId.level_is_zero then
    some { numParams := 1, numResults := 1, rawBytes := rawBody_level_is_zero }
  else if fidx == FuncId.level_is_nonzero then
    some { numParams := 1, numResults := 1, rawBytes := rawBody_level_is_nonzero }
  else if fidx == FuncId.level_mk_max then
    some { numParams := 2, numResults := 1, rawBytes := rawBody_level_mk_max }
  else if fidx == FuncId.level_mk_imax then
    some { numParams := 2, numResults := 1, rawBytes := rawBody_level_mk_imax }
  else if fidx == FuncId.level_subst then
    some { numParams := 4, numResults := 1, rawBytes := rawBody_level_subst }
  else if fidx == FuncId.expr_get_has_lp then
    some { numParams := 1, numResults := 1, rawBytes := rawBody_expr_get_has_lp }
  else if fidx == FuncId.expr_alloc_node then
    some { numParams := 8, numResults := 1, rawBytes := rawBody_expr_alloc_node }
  else if fidx == FuncId.expr_intern then
    some { numParams := 8, numResults := 1, rawBytes := rawBody_expr_intern }
  else if fidx == FuncId.expr_mk_unary_cached then
    some { numParams := 6, numResults := 1, rawBytes := rawBody_expr_mk_unary_cached }
  else if fidx == FuncId.expr_mk_sort then
    some { numParams := 1, numResults := 1, rawBytes := rawBody_expr_mk_sort }
  else if fidx == FuncId.expr_subst_levels then
    some { numParams := 4, numResults := 1, rawBytes := rawBody_expr_subst_levels }
  else if fidx == FuncId.r2_ctx_get then
    some { numParams := 0, numResults := 1, rawBytes := rawBody_r2_ctx_get }
  else if fidx == FuncId.r2_ctx_for then
    some { numParams := 1, numResults := 1, rawBytes := rawBody_r2_ctx_for }
  else if fidx == FuncId.r2_expr_flags then
    some { numParams := 1, numResults := 1, rawBytes := rawBody_r2_expr_flags }
  else if fidx == FuncId.r2_subst_levels then
    some { numParams := 4, numResults := 1, rawBytes := rawBody_r2_subst_levels }
  else if fidx == FuncId.chk_expr_tag then
    some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_tag }
  else if fidx == FuncId.chk_expr_a then
    some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_a }
  else if fidx == FuncId.chk_expr_b then
    some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_b }
  else if fidx == FuncId.chk_expr_c then
    some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_c }
  else if fidx == FuncId.chk_expr_d then
    some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_d }
  else if fidx == FuncId.chk_expr_loose_bvar then
    some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_loose_bvar }
  else if fidx == FuncId.chk_expr_flags then
    some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_flags }
  else if fidx == FuncId.chk_decl_addr then
    some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_decl_addr }
  else if fidx == FuncId.chk_name_hash then
    some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_name_hash }
  else if fidx == FuncId.chk_spb_push then
    some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_spb_push }
  else if fidx == FuncId.chk_is_closed then
    some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_is_closed }
  else if fidx == FuncId.chk_lparams_unique then
    some { numParams := 2, numResults := 1, rawBytes := rawBody_chk_lparams_unique }
  else if fidx == FuncId.chk_level_lparams_ok then
    some { numParams := 3, numResults := 1, rawBytes := rawBody_chk_level_lparams_ok }
  else if fidx == FuncId.chk_expr_lparams_ok then
    some { numParams := 3, numResults := 1, rawBytes := rawBody_chk_expr_lparams_ok }
  else if fidx == FuncId.env_find then
    some { numParams := 1, numResults := 1, rawBytes := rawBody_env_find }
  else if fidx == FuncId.chk_infer_cache_get then
    some { numParams := 2, numResults := 1, rawBytes := rawBody_chk_infer_cache_get }
  else if fidx == FuncId.chk_infer_cache_put then
    some { numParams := 3, numResults := 0, rawBytes := rawBody_chk_infer_cache_put }
  else if fidx == FuncId.infer_type then
    some { numParams := 1, numResults := 1, rawBytes := rawBody_infer_type }
  else if fidx == FuncId.infer_type_only then
    some { numParams := 1, numResults := 1, rawBytes := rawBody_infer_type_only }
  else if fidx == FuncId.chk_name_in_list then
    some { numParams := 3, numResults := 1, rawBytes := rawBody_chk_name_in_list }
  -- Wave 19 Track 2 (Fragment F2 & Real Acceptance Entry Points)
  else if fidx == FuncId.bump_cache_epoch then
    some { numParams := 0, numResults := 0, rawBytes := rawBody_bump_cache_epoch }
  else if fidx == FuncId.lctx_push then
    some { numParams := 4, numResults := 1, rawBytes := rawBody_lctx_push }
  else if fidx == FuncId.lctx_pop then
    some { numParams := 0, numResults := 0, rawBytes := rawBody_lctx_pop }
  else if fidx == FuncId.lctx_get_val then
    some { numParams := 1, numResults := 1, rawBytes := rawBody_lctx_get_val }
  else if fidx == FuncId.level_is_geq then
    some { numParams := 2, numResults := 1, rawBytes := rawBody_level_is_geq }
  else if fidx == FuncId.level_is_equiv then
    some { numParams := 2, numResults := 1, rawBytes := rawBody_level_is_equiv }
  else if fidx == FuncId.expr_mk_bvar then
    some { numParams := 1, numResults := 1, rawBytes := rawBody_expr_mk_bvar }
  else if fidx == FuncId.expr_mk_fvar then
    some { numParams := 1, numResults := 1, rawBytes := rawBody_expr_mk_fvar }
  else if fidx == FuncId.expr_mk_lam then
    some { numParams := 4, numResults := 1, rawBytes := rawBody_expr_mk_lam }
  else if fidx == FuncId.expr_mk_forall then
    some { numParams := 4, numResults := 1, rawBytes := rawBody_expr_mk_forall }
  else if fidx == FuncId.expr_mk_mdata then
    some { numParams := 1, numResults := 1, rawBytes := rawBody_expr_mk_mdata }
  else if fidx == FuncId.subst_next_epoch then
    some { numParams := 0, numResults := 1, rawBytes := rawBody_subst_next_epoch }
  else if fidx == FuncId.expr_instantiate1 then
    some { numParams := 2, numResults := 1, rawBytes := rawBody_expr_instantiate1 }
  else if fidx == FuncId.expr_abstract1 then
    some { numParams := 2, numResults := 1, rawBytes := rawBody_expr_abstract1 }
  else if fidx == FuncId.r2_lctx_save then
    some { numParams := 0, numResults := 1, rawBytes := rawBody_r2_lctx_save }
  else if fidx == FuncId.r2_lctx_push then
    some { numParams := 4, numResults := 1, rawBytes := rawBody_r2_lctx_push }
  else if fidx == FuncId.r2_lctx_restore then
    some { numParams := 1, numResults := 0, rawBytes := rawBody_r2_lctx_restore }
  else if fidx == FuncId.r2_expr_tag then
    some { numParams := 1, numResults := 1, rawBytes := rawBody_r2_expr_tag }
  else if fidx == FuncId.r2_expr_a then
    some { numParams := 1, numResults := 1, rawBytes := rawBody_r2_expr_a }
  else if fidx == FuncId.r2_expr_b then
    some { numParams := 1, numResults := 1, rawBytes := rawBody_r2_expr_b }
  else if fidx == FuncId.r2_expr_c then
    some { numParams := 1, numResults := 1, rawBytes := rawBody_r2_expr_c }
  else if fidx == FuncId.r2_expr_d then
    some { numParams := 1, numResults := 1, rawBytes := rawBody_r2_expr_d }
  else if fidx == FuncId.r2_expr_lbr then
    some { numParams := 1, numResults := 1, rawBytes := rawBody_r2_expr_lbr }
  else if fidx == FuncId.r2_subst_bvar_leaf then
    some { numParams := 5, numResults := 1, rawBytes := rawBody_r2_subst_bvar_leaf }
  else if fidx == FuncId.r2_inst_rev_closed_rec then
    some { numParams := 4, numResults := 1, rawBytes := rawBody_r2_inst_rev_closed_rec }
  else if fidx == FuncId.r2_inst_rev_closed then
    some { numParams := 4, numResults := 1, rawBytes := rawBody_r2_inst_rev_closed }
  else if fidx == FuncId.r2_inst_eq_closed then
    some { numParams := 5, numResults := 1, rawBytes := rawBody_r2_inst_eq_closed }
  else if fidx == FuncId.r2_abstract_range_rec then
    some { numParams := 4, numResults := 1, rawBytes := rawBody_r2_abstract_range_rec }
  else if fidx == FuncId.r2_abstract_range then
    some { numParams := 3, numResults := 1, rawBytes := rawBody_r2_abstract_range }
  else if fidx == FuncId.whnf_eval then
    some { numParams := 2, numResults := 1, rawBytes := rawBody_whnf_eval }
  else if fidx == FuncId.whnf_core then
    some { numParams := 1, numResults := 1, rawBytes := rawBody_whnf_core }
  else if fidx == FuncId.whnf then
    some { numParams := 1, numResults := 1, rawBytes := rawBody_whnf }
  else if fidx == FuncId.r2_def_eq_leaf then
    some { numParams := 3, numResults := 1, rawBytes := rawBody_r2_def_eq_leaf }
  else if fidx == FuncId.r2_is_def_eq_binding then
    some { numParams := 3, numResults := 1, rawBytes := rawBody_r2_is_def_eq_binding }
  else if fidx == FuncId.is_def_eq then
    some { numParams := 2, numResults := 1, rawBytes := rawBody_is_def_eq }
  else if fidx == FuncId.is_def_eq_types then
    some { numParams := 2, numResults := 1, rawBytes := rawBody_is_def_eq_types }
  else if fidx == FuncId.chk_decl_alloc then
    some { numParams := 0, numResults := 1, rawBytes := rawBody_chk_decl_alloc }
  else if fidx == FuncId.env_insert then
    some { numParams := 1, numResults := 1, rawBytes := rawBody_env_insert }
  else if fidx == FuncId.ensure_sort then
    some { numParams := 1, numResults := 1, rawBytes := rawBody_ensure_sort }
  else if fidx == FuncId.chk_infer_cache_lookup then
    some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_infer_cache_lookup }
  else if fidx == FuncId.chk_app_check_dom then
    some { numParams := 5, numResults := 1, rawBytes := rawBody_chk_app_check_dom }
  else if fidx == FuncId.chk_infer_app then
    some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_infer_app }
  else if fidx == FuncId.chk_infer_sort then
    some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_infer_sort }
  else if fidx == FuncId.chk_inst_if_loose then
    some { numParams := 3, numResults := 1, rawBytes := rawBody_chk_inst_if_loose }
  else if fidx == FuncId.chk_require_def_eq_types then
    some { numParams := 2, numResults := 1, rawBytes := rawBody_chk_require_def_eq_types }
  else if fidx == FuncId.chk_count_lam_forall then
    some { numParams := 2, numResults := 1, rawBytes := rawBody_chk_count_lam_forall }
  else if fidx == FuncId.chk_lctx_cleanup then
    some { numParams := 3, numResults := 0, rawBytes := rawBody_chk_lctx_cleanup }
  else if fidx == FuncId.chk_infer_binder then
    some { numParams := 2, numResults := 1, rawBytes := rawBody_chk_infer_binder }
  else if fidx == FuncId.chk_infer_lam then
    some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_infer_lam }
  else if fidx == FuncId.chk_infer_forall then
    some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_infer_forall }
  else if fidx == FuncId.chk_check_type then
    some { numParams := 2, numResults := 1, rawBytes := rawBody_chk_check_type }
  else if fidx == FuncId.chk_verify_decl_pair then
    some { numParams := 3, numResults := 1, rawBytes := rawBody_chk_verify_decl_pair }
  else if fidx == FuncId.chk_add_decl then
    some { numParams := 8, numResults := 1, rawBytes := rawBody_chk_add_decl }
  else if fidx == FuncId.add_axiom then
    some { numParams := 4, numResults := 1, rawBytes := rawBody_add_axiom }
  else if fidx == FuncId.add_def then
    some { numParams := 6, numResults := 1, rawBytes := rawBody_add_def }
  else if fidx == FuncId.add_thm then
    some { numParams := 5, numResults := 1, rawBytes := rawBody_add_thm }
  else
    none

-- =============================================================================
-- 2. Arena Address Layout & `ByteMem` Helpers
-- =============================================================================

def exprMaxEntries : Nat := 20971519
def declMaxEntries : Nat := 524287

def levelAddr  (l : UInt32) : UInt32 := (0x05000000 : UInt32) + (l <<< 4)
def exprAddr   (e : UInt32) : UInt32 := (0x06800000 : UInt32) + (e <<< 5)
def declAddr   (d : UInt32) : UInt32 := (0x32800000 : UInt32) + (d <<< 6)
def lctxAddr   (id : UInt32) : UInt32 := (0x39000000 : UInt32) + (id <<< 4)
def envHtAddr  (slot : UInt32) : UInt32 := (0x34800000 : UInt32) + (slot <<< 2)
def lvlHtAddr  (slot : UInt32) : UInt32 := (0x06000000 : UInt32) + (slot <<< 2)
def sortL1Addr (lvl : UInt32) : UInt32 := (0x35201800 : UInt32) + (lvl <<< 3)

/-- Linear-probing slot sequence matching `$env_find`: `slot_{k+1} = (slot_k + 1) &&& mask`. -/
def probeSlot (start mask : UInt32) : Nat → UInt32
  | 0     => start
  | k + 1 => (probeSlot start mask k + 1) &&& mask

theorem probeSlot_le (start mask : UInt32) (hs : start.toNat ≤ mask.toNat) :
    ∀ k : Nat, (probeSlot start mask k).toNat ≤ mask.toNat
  | 0     => hs
  | k + 1 => by simp only [probeSlot, UInt32.toNat_and]; exact Nat.and_le_right

/-- Exact mirror of `$chk_name_hash` (func 210). -/
def chkNameHash (m : ByteMem) (name : UInt32) : UInt32 :=
  (m.read32 ((0x0200000C : UInt32) + (name <<< 4)) ^^^ name) * (0x9E3779B1 : UInt32)

/-- Index-based word list read matching Wasm `i32.load (off + (i << 2))`. -/
def readU32ListFrom (m : ByteMem) (off : UInt32) (i len : Nat) : List UInt32 :=
  if h : i < len then
    m.read32 (off + (UInt32.ofNat i <<< 2)) :: readU32ListFrom m off (i + 1) len
  else
    []
termination_by len - i

theorem readU32ListFrom_length (m : ByteMem) (off : UInt32) (i len : Nat) :
    (readU32ListFrom m off i len).length = len - i := by
  unfold readU32ListFrom
  split
  · next h =>
    simp only [List.length_cons, readU32ListFrom_length m off (i + 1) len]
    omega
  · next h => simp only [List.length_nil]; omega
termination_by len - i

theorem mem_readU32ListFrom_iff (m : ByteMem) (off : UInt32) (i len : Nat) (x : UInt32) :
    x ∈ readU32ListFrom m off i len ↔
      ∃ k : Nat, i ≤ k ∧ k < len ∧ m.read32 (off + (UInt32.ofNat k <<< 2)) = x := by
  unfold readU32ListFrom
  split
  · next h =>
    rw [List.mem_cons, mem_readU32ListFrom_iff m off (i + 1) len x]
    constructor
    · rintro (rfl | ⟨k, hge, hlt, heq⟩)
      · exact ⟨i, Nat.le_refl _, h, rfl⟩
      · exact ⟨k, by omega, hlt, heq⟩
    · rintro ⟨k, hge, hlt, heq⟩
      by_cases hk : k = i
      · subst hk; exact Or.inl heq.symm
      · exact Or.inr ⟨k, by omega, hlt, heq⟩
  · next h =>
    simp only [List.not_mem_nil, false_iff]
    rintro ⟨k, hge, hlt, _⟩
    omega
termination_by len - i

/-- Exact mirror of `$expr_get_has_lp` (func 49). -/
def exprHasLpBit (m : ByteMem) (e : UInt32) : Bool :=
  ((((m.read8 ((0x62000000 : UInt32) + (e >>> 3))).toUInt32 >>> (e &&& 7)) &&& 1) != 0)

/-- Exact mirror of `$r2_ctx_get` (func 117). -/
def r2CtxKey (m : ByteMem) (g : Nat → UInt32) : UInt32 :=
  if g 6 == 0 then 0
  else if m.read32 0x30 == g 6 && m.read32 0x34 == g 11 then m.read32 0x2C
  else g 7

/-- Exact mirror of `$r2_ctx_for` (func 121). -/
def r2CtxForKey (m : ByteMem) (g : Nat → UInt32) (e : UInt32) : UInt32 :=
  if g 6 == 0 then 0
  else
    let mf := m.read32 (exprAddr e + 28) >>> 1
    if mf != 0 then
      if mf ≤ g 6 then m.read32 ((0x39C00000 : UInt32) + (mf <<< 2))
      else g 7
    else if m.read32 (exprAddr e + 20) == 0 then r2CtxKey m g
    else 0

/-- Exact mirror of `$cache_epoch_valid` (func 13). -/
def cacheEpochValid (g : Nat → UInt32) (ep : UInt32) : Bool :=
  (ep == (g 11 <<< 1)) || (ep == ((g 12 <<< 1) ||| 1))

/-- Exact mirror of `$cache_epoch_for` (func 12). -/
def cacheEpochFor (g : Nat → UInt32) (a b : UInt32) : UInt32 :=
  if a < g 13 && b < g 13 then g 11 <<< 1 else (g 12 <<< 1) ||| 1

/-- Exact mirror of the InferType Cache slot address in `$chk_infer_cache_get/put`. -/
def inferCacheSlot (e lk : UInt32) : UInt32 :=
  let h := (e * (0x9E3779B1 : UInt32)) ^^^ (lk * (0x85EBCA6B : UInt32))
  (h ^^^ (h >>> 16)) &&& (0x3FFF : UInt32)

def inferCacheAddr (e lk : UInt32) : UInt32 :=
  (0x36000000 : UInt32) + (inferCacheSlot e lk <<< 4)

/-- Two `ByteMem`s agree on all bytes in `[lo, hi)`. -/
def memAgreeOn (m1 m2 : ByteMem) (lo hi : Nat) : Prop :=
  ∀ a : UInt32, lo ≤ a.toNat → a.toNat < hi → m1.read8 a = m2.read8 a

theorem read32_eq_of_memAgreeOn {m1 m2 : ByteMem} {lo hi : Nat} {c : UInt32}
    (hag : memAgreeOn m1 m2 lo hi) (hlo : lo ≤ c.toNat) (hhi : c.toNat + 4 ≤ hi)
    (hnoWrap : c.toNat + 4 ≤ 2 ^ 32) :
    m1.read32 c = m2.read32 c := by
  have hc1 : (c + 1).toNat = c.toNat + 1 := by
    rw [UInt32.toNat_add]; have : (1 : UInt32).toNat = 1 := rfl; omega
  have hc2 : (c + 2).toNat = c.toNat + 2 := by
    rw [UInt32.toNat_add]; have : (2 : UInt32).toNat = 2 := rfl; omega
  have hc3 : (c + 3).toNat = c.toNat + 3 := by
    rw [UInt32.toNat_add]; have : (3 : UInt32).toNat = 3 := rfl; omega
  exact ByteMem.read32_eq_of_read8_eq
    (hag c hlo (by omega))
    (hag (c + 1) (by omega) (by omega))
    (hag (c + 2) (by omega) (by omega))
    (hag (c + 3) (by omega) (by omega))

theorem readU32ListFrom_eq_of_memAgreeOn {m1 m2 : ByteMem} {lo hi : Nat} {off : UInt32}
    (hag : memAgreeOn m1 m2 lo hi) (i len : Nat)
    (hlo : lo ≤ off.toNat) (hhi : off.toNat + len * 4 ≤ hi) (hnoWrap : hi ≤ 2 ^ 32) :
    readU32ListFrom m1 off i len = readU32ListFrom m2 off i len := by
  unfold readU32ListFrom
  split
  · next h =>
    have hki : (UInt32.ofNat i <<< 2).toNat = i * 4 := by
      rw [UInt32.toNat_shiftLeft]
      have h2 : (2 : UInt32).toNat % 32 = 2 := by decide
      have hi : (UInt32.ofNat i).toNat = i % 2 ^ 32 := UInt32.toNat_ofNat'
      rw [h2, hi, Nat.mod_eq_of_lt (by omega)]
      simp only [Nat.shiftLeft_eq]
      omega
    have haddr : (off + (UInt32.ofNat i <<< 2)).toNat = off.toNat + i * 4 := by
      rw [UInt32.toNat_add, hki]
      have : off.toNat + i * 4 < 2 ^ 32 := by omega
      exact Nat.mod_eq_of_lt this
    have hw : m1.read32 (off + (UInt32.ofNat i <<< 2)) = m2.read32 (off + (UInt32.ofNat i <<< 2)) :=
      read32_eq_of_memAgreeOn hag (by omega) (by omega) (by omega)
    rw [hw, readU32ListFrom_eq_of_memAgreeOn hag (i + 1) len hlo hhi hnoWrap]
  · rfl
termination_by len - i

theorem memAgreeOn_refl (m : ByteMem) (lo hi : Nat) : memAgreeOn m m lo hi :=
  fun _ _ _ => rfl

theorem memAgreeOn_trans {m1 m2 m3 : ByteMem} {lo hi : Nat}
    (h12 : memAgreeOn m1 m2 lo hi) (h23 : memAgreeOn m2 m3 lo hi) : memAgreeOn m1 m3 lo hi :=
  fun a hlo hhi => (h12 a hlo hhi).trans (h23 a hlo hhi)

theorem memAgreeOn_store32_disjoint {m m' : ByteMem} {addr val : UInt32} {lo hi : Nat}
    (hs : m.store32 addr val = some m')
    (hnoWrap : addr.toNat + 4 ≤ 2 ^ 32)
    (hdisj : addr.toNat + 4 ≤ lo ∨ hi ≤ addr.toNat) :
    memAgreeOn m m' lo hi := by
  intro a hlo hhi
  exact (ByteMem.read8_store32_disjoint hs hnoWrap (by omega)).symm

theorem memAgreeOn_store8_disjoint {m m' : ByteMem} {addr val : UInt32} {lo hi : Nat}
    (hs : m.store8 addr val = some m')
    (hdisj : addr.toNat < lo ∨ hi ≤ addr.toNat) :
    memAgreeOn m m' lo hi := by
  intro a hlo hhi
  have hne : a ≠ addr := fun h => by subst h; omega
  exact (ByteMem.read8_store8_disjoint hs hne).symm

-- =============================================================================
-- 3. Representation Invariant `ArenaValid (m : ByteMem) (g : Nat → UInt32) env lctx`
-- =============================================================================

/--
  Canonical representation invariant tying the Wasm32 linear memory arenas (`ByteMem`)
  and global state `g` to the independent mathematical environment `env : Spec.VEnv`
  and local context `lctx : Spec.VLctx`.
-/
structure ArenaValid (m : ByteMem) (g : Nat → UInt32) (env : VEnv) (lctx : VLctx) where
  mem_size       : Kernel.memSizeBytes ≤ m.sizeBytes

  -- Level Arena (`0x05000000`, 16B/node) & Level HT (`0x06000000`)
  lvlValid       : UInt32 → Prop
  denoteLevel    : UInt32 → VLevel
  lvl_cnt_bound  : (g 2).toNat ≤ Kernel.levelMaxEntries
  lvl_zero_valid : lvlValid 0
  lvl_zero_eq    : denoteLevel 0 = .zero
  lvl_valid_lt   : ∀ l, lvlValid l → l.toNat < (g 2).toNat
  lvl_node_spec  : ∀ l, lvlValid l →
    let base := levelAddr l
    let tag  := m.read32 base
    let a    := m.read32 (base + 4)
    let b    := m.read32 (base + 8)
    match denoteLevel l with
    | .zero      => l = 0
    | .succ u    => l ≠ 0 ∧ tag = 1 ∧ lvlValid a ∧ denoteLevel a = u
    | .max u v   => l ≠ 0 ∧ tag = 2 ∧ lvlValid a ∧ denoteLevel a = u ∧ lvlValid b ∧ denoteLevel b = v
    | .imax u v  => l ≠ 0 ∧ tag = 3 ∧ lvlValid a ∧ denoteLevel a = u ∧ lvlValid b ∧ denoteLevel b = v
    | .param n   => l ≠ 0 ∧ tag = 4 ∧ a = n
  lvl_has_param  : ∀ l, lvlValid l →
    ((m.read8 ((0x37400000 : UInt32) + l) != 0) = (denoteLevel l).hasParam)
  lvl_ht_mask_le : (g 18).toNat ≤ 0x1FFFFF
  lvl_ht_sound   : ∀ slot : UInt32, slot.toNat ≤ (g 18).toNat →
    let cur := m.read32 (lvlHtAddr slot)
    cur ≠ 0 → lvlValid cur

  -- Expr Arena (`0x06800000`, 32B/node) & `expr_has_lp` bitset (`0x37800000`)
  exprValid      : UInt32 → Prop
  denoteExpr     : UInt32 → VExpr
  expr_valid_ne0 : ∀ e, exprValid e → e ≠ 0
  expr_valid_lt  : ∀ e, exprValid e → e.toNat < exprMaxEntries
  expr_lbr_sound : ∀ e, exprValid e →
    (m.read32 (exprAddr e + 24)).toNat = (denoteExpr e).looseBVarRange
  expr_fvar_sound : ∀ e, exprValid e →
    ((m.read32 (exprAddr e + 28) &&& 1) != 0) = (denoteExpr e).containsFVar
  expr_lp_sound  : ∀ e, exprValid e →
    exprHasLpBit m e = (denoteExpr e).hasLevelParam
  expr_node_spec : ∀ e, exprValid e →
    let base := exprAddr e
    let tag  := m.read32 base
    let a    := m.read32 (base + 4)
    let b    := m.read32 (base + 8)
    let c    := m.read32 (base + 12)
    let d    := m.read32 (base + 16)
    match denoteExpr e with
    | .bvar idx         => tag = 0 ∧ a.toNat = idx
    | .fvar fid         => tag = 1 ∧ a = fid
    | .sort lvl         => tag = 2 ∧ lvlValid a ∧ denoteLevel a = lvl
    | .const n ls       => tag = 3 ∧ a = n ∧ ls.length = c.toNat ∧
                           (c.toNat = 0 ∨ (0x2C ≤ b.toNat ∧ b.toNat + c.toNat * 4 ≤ 0x36000000 ∧
                             (readU32ListFrom m b 0 c.toNat).map denoteLevel = ls))
    | .app fn arg       => tag = 4 ∧ exprValid a ∧ denoteExpr a = fn ∧ exprValid b ∧ denoteExpr b = arg
    | .lam n dom bd bi  => tag = 5 ∧ a = n ∧ exprValid b ∧ denoteExpr b = dom ∧ exprValid c ∧ denoteExpr c = bd ∧ d = bi
    | .forallE n dom bd bi => tag = 6 ∧ a = n ∧ exprValid b ∧ denoteExpr b = dom ∧ exprValid c ∧ denoteExpr c = bd ∧ d = bi
    | .letE n ty v bd   => tag = 7 ∧ a = n ∧ exprValid b ∧ denoteExpr b = ty ∧ exprValid c ∧ denoteExpr c = v ∧ exprValid d ∧ denoteExpr d = bd
    | .litNat la lb lc  => tag = 8 ∧ a = la ∧ b = lb ∧ c = lc
    | .litStr s         => tag = 9 ∧ a = s
    | .proj sn idx inn  => tag = 10 ∧ a = sn ∧ b = idx ∧ exprValid c ∧ denoteExpr c = inn
    | .mdata inn        => tag = 11 ∧ exprValid a ∧ denoteExpr a = inn

  -- L1 Sort Cache (`0x35201800..0x35201FFF`, 256 entries × 8B)
  sort_l1_sound  : ∀ lvl : UInt32, lvl.toNat < 256 → lvlValid lvl →
    let caddr := sortL1Addr lvl
    let cep := m.read32 caddr
    let res := m.read32 (caddr + 4)
    (cep == 1 || cep == (g 14 <<< 1)) = true →
    exprValid res ∧ denoteExpr res = .sort (denoteLevel lvl)

  -- Local Context Arena (`0x39000000`, 16B/entry; offset +0 = type)
  lctx_sp_bound  : (g 6).toNat ≤ Kernel.lctxMaxEntries
  lctx_sound     : ∀ id : UInt32, id ≠ 0 → id ≤ g 6 →
    ∃ ld : LocalDecl,
      VLctx.find? lctx id = some ld ∧
      exprValid (m.read32 (lctxAddr id)) ∧
      denoteExpr (m.read32 (lctxAddr id)) = ld.type

  -- Decl Arena (`0x32800000`, 64B/entry) & Env Hash Table (`0x34800000`)
  decl_cnt_bound : (g 5).toNat ≤ declMaxEntries
  env_mask_bound : (g 40).toNat ≤ 0x1FFFFF
  env_ht_sound   : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat →
    let did := m.read32 (envHtAddr slot)
    did ≠ 0 →
      did.toNat < declMaxEntries ∧
      ∃ d : VDecl,
        let daddr := declAddr did
        VEnv.find? env (m.read32 (daddr + 4)) = some d ∧
        d.name = m.read32 (daddr + 4) ∧
        d.lparams.length = (m.read32 (daddr + 12)).toNat ∧
        (d.lparams.length = 0 ∨
          (0x2C ≤ (m.read32 (daddr + 8)).toNat ∧
           (m.read32 (daddr + 8)).toNat + d.lparams.length * 4 ≤ 0x36000000 ∧
           readU32ListFrom m (m.read32 (daddr + 8)) 0 d.lparams.length = d.lparams)) ∧
        exprValid (m.read32 (daddr + 16)) ∧
        denoteExpr (m.read32 (daddr + 16)) = d.type
  env_ht_complete : ∀ name : VName, name.toNat < 2097151 →
    (g 5 ≤ 1 → VEnv.find? env name = none) ∧
    (∀ d : VDecl, VEnv.find? env name = some d →
      let startSlot := chkNameHash m name &&& g 40
      ∃ k : Nat, k ≤ (g 40).toNat ∧
        let slot := probeSlot startSlot (g 40) k
        let did := m.read32 (envHtAddr slot)
        did ≠ 0 ∧ m.read32 (declAddr did + 4) = name ∧
        ∀ j : Nat, j < k → m.read32 (envHtAddr (probeSlot startSlot (g 40) j)) ≠ 0)

  -- InferType Cache (`0x36000000`, 16,384 entries × 16B)
  infer_cache_sound : ∀ s : UInt32, s.toNat < 16384 →
    let caddr := (0x36000000 : UInt32) + (s <<< 4)
    let e   := m.read32 caddr
    let lk  := m.read32 (caddr + 4)
    let val := m.read32 (caddr + 8)
    let ep  := m.read32 (caddr + 12)
    exprValid e →
    cacheEpochValid g ep = true →
    lk = r2CtxForKey m g e →
    (toInt32 val ≥ 0 ∨ g 41 ≠ 0) →
    let ty := val &&& 0x7FFFFFFF
    ty ≠ 0 →
    exprValid ty ∧ HasType env lctx (denoteExpr e) (denoteExpr ty)

-- =============================================================================
-- 4. `ArenaValid` Derived Properties & Frame Preservation
-- =============================================================================

theorem ArenaValid.expr_tag_eq {m g env lctx} (A : ArenaValid m g env lctx)
    (e : UInt32) (hv : A.exprValid e) :
    m.read32 (exprAddr e) = (A.denoteExpr e).tag := by
  have h := A.expr_node_spec e hv
  cases hd : A.denoteExpr e <;> simp [hd, VExpr.tag] at h ⊢ <;> exact h.1

theorem ArenaValid.lbr_eq_zero_iff {m g env lctx} (A : ArenaValid m g env lctx)
    (e : UInt32) (hv : A.exprValid e) :
    m.read32 (exprAddr e + 24) = 0 ↔ (A.denoteExpr e).looseBVarRange = 0 := by
  have h := A.expr_lbr_sound e hv
  constructor
  · intro hz; rw [hz] at h; exact h.symm
  · intro hz
    have h0 : (m.read32 (exprAddr e + 24)).toNat = 0 := by omega
    exact UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h0)

theorem ArenaValid.fvar_eq_zero_iff {m g env lctx} (A : ArenaValid m g env lctx)
    (e : UInt32) (hv : A.exprValid e) :
    (m.read32 (exprAddr e + 28) &&& 1) = 0 ↔ (A.denoteExpr e).containsFVar = false := by
  have h := A.expr_fvar_sound e hv
  constructor
  · intro hz; rw [hz] at h; exact h.symm
  · intro hf
    rw [hf] at h
    exact Decidable.byContradiction fun hne => by
      have ht : ((m.read32 (exprAddr e + 28) &&& 1) != 0) = true := bne_iff_ne.mpr hne
      rw [ht] at h; cases h

theorem levelAddr_toNat (l : UInt32) (hl : l.toNat < Kernel.levelMaxEntries) :
    (levelAddr l).toNat = 0x05000000 + l.toNat * 16 := by
  unfold levelAddr Kernel.levelMaxEntries at *
  rw [UInt32.toNat_add, UInt32.toNat_shiftLeft]
  have h4 : (4 : UInt32).toNat % 32 = 4 := by decide
  have hb : (0x05000000 : UInt32).toNat = 0x05000000 := by decide
  rw [h4, hb]; omega

theorem exprAddr_toNat (e : UInt32) (he : e.toNat < exprMaxEntries) :
    (exprAddr e).toNat = 0x06800000 + e.toNat * 32 := by
  unfold exprAddr exprMaxEntries at *
  rw [UInt32.toNat_add, UInt32.toNat_shiftLeft]
  have h5 : (5 : UInt32).toNat % 32 = 5 := by decide
  have hb : (0x06800000 : UInt32).toNat = 0x06800000 := by decide
  rw [h5, hb]; omega

theorem declAddr_toNat (d : UInt32) (hd : d.toNat < declMaxEntries) :
    (declAddr d).toNat = 0x32800000 + d.toNat * 64 := by
  unfold declAddr declMaxEntries at *
  rw [UInt32.toNat_add, UInt32.toNat_shiftLeft]
  have h6 : (6 : UInt32).toNat % 32 = 6 := by decide
  have hb : (0x32800000 : UInt32).toNat = 0x32800000 := by decide
  rw [h6, hb]; omega

theorem lctxAddr_toNat (id : UInt32) (hid : id.toNat ≤ Kernel.lctxMaxEntries) :
    (lctxAddr id).toNat = 0x39000000 + id.toNat * 16 := by
  unfold lctxAddr Kernel.lctxMaxEntries at *
  rw [UInt32.toNat_add, UInt32.toNat_shiftLeft]
  have h4 : (4 : UInt32).toNat % 32 = 4 := by decide
  have hb : (0x39000000 : UInt32).toNat = 0x39000000 := by decide
  rw [h4, hb]; omega

theorem envHtAddr_toNat (slot : UInt32) (hs : slot.toNat ≤ 0x1FFFFF) :
    (envHtAddr slot).toNat = 0x34800000 + slot.toNat * 4 := by
  unfold envHtAddr
  rw [UInt32.toNat_add, UInt32.toNat_shiftLeft]
  have h2 : (2 : UInt32).toNat % 32 = 2 := by decide
  have hb : (0x34800000 : UInt32).toNat = 0x34800000 := by decide
  rw [h2, hb]; omega

theorem lvlHtAddr_toNat (slot : UInt32) (hs : slot.toNat ≤ 0x1FFFFF) :
    (lvlHtAddr slot).toNat = 0x06000000 + slot.toNat * 4 := by
  unfold lvlHtAddr
  rw [UInt32.toNat_add, UInt32.toNat_shiftLeft]
  have h2 : (2 : UInt32).toNat % 32 = 2 := by decide
  have hb : (0x06000000 : UInt32).toNat = 0x06000000 := by decide
  rw [h2, hb]; omega

theorem sortL1Addr_toNat (lvl : UInt32) (hl : lvl.toNat < 256) :
    (sortL1Addr lvl).toNat = 0x35201800 + lvl.toNat * 8 := by
  unfold sortL1Addr
  rw [UInt32.toNat_add, UInt32.toNat_shiftLeft]
  have h3 : (3 : UInt32).toNat % 32 = 3 := by decide
  have hb : (0x35201800 : UInt32).toNat = 0x35201800 := by decide
  rw [h3, hb]; omega

theorem inferCacheSlot_lt (e lk : UInt32) : (inferCacheSlot e lk).toNat < 16384 := by
  unfold inferCacheSlot
  rw [UInt32.toNat_and]
  have hm : (0x3FFF : UInt32).toNat = 16383 := by decide
  rw [hm]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by omega)

theorem inferCacheAddr_toNat (e lk : UInt32) :
    (inferCacheAddr e lk).toNat = 0x36000000 + (inferCacheSlot e lk).toNat * 16 := by
  unfold inferCacheAddr
  have hs := inferCacheSlot_lt e lk
  rw [UInt32.toNat_add, UInt32.toNat_shiftLeft]
  have h4 : (4 : UInt32).toNat % 32 = 4 := by decide
  have hb : (0x36000000 : UInt32).toNat = 0x36000000 := by decide
  rw [h4, hb]; omega

theorem r2CtxForKey_eq_of_memAgreeOn {m m' : ByteMem} {g : Nat → UInt32} {e : UInt32}
    (he : e.toNat < exprMaxEntries)
    (hsp : (g 6).toNat ≤ Kernel.lctxMaxEntries)
    (hlo : memAgreeOn m m' 0x2C 0x35000000)
    (hhi : memAgreeOn m m' 0x37400000 0x5C000000) :
    r2CtxForKey m' g e = r2CtxForKey m g e := by
  have hea := exprAddr_toNat e he
  have h28 : (exprAddr e + 28).toNat = 0x06800000 + e.toNat * 32 + 28 := by
    rw [UInt32.toNat_add, hea]; have : (28 : UInt32).toNat = 28 := rfl; unfold exprMaxEntries at he; omega
  have h20 : (exprAddr e + 20).toNat = 0x06800000 + e.toNat * 32 + 20 := by
    rw [UInt32.toNat_add, hea]; have : (20 : UInt32).toNat = 20 := rfl; unfold exprMaxEntries at he; omega
  have hr28 : m'.read32 (exprAddr e + 28) = m.read32 (exprAddr e + 28) :=
    (read32_eq_of_memAgreeOn hlo (by omega) (by unfold exprMaxEntries at he; omega) (by unfold exprMaxEntries at he; omega)).symm
  have hr20 : m'.read32 (exprAddr e + 20) = m.read32 (exprAddr e + 20) :=
    (read32_eq_of_memAgreeOn hlo (by omega) (by unfold exprMaxEntries at he; omega) (by unfold exprMaxEntries at he; omega)).symm
  have hr2c : m'.read32 0x2C = m.read32 0x2C :=
    (read32_eq_of_memAgreeOn hlo (by decide) (by decide) (by decide)).symm
  have hr30 : m'.read32 0x30 = m.read32 0x30 :=
    (read32_eq_of_memAgreeOn hlo (by decide) (by decide) (by decide)).symm
  have hr34 : m'.read32 0x34 = m.read32 0x34 :=
    (read32_eq_of_memAgreeOn hlo (by decide) (by decide) (by decide)).symm
  unfold r2CtxForKey r2CtxKey
  rw [hr28, hr20, hr2c, hr30, hr34]
  by_cases h0 : (g 6 == 0) = true
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    by_cases hmf : ((m.read32 (exprAddr e + 28) >>> 1) != 0) = true
    · simp only [hmf, ↓reduceIte]
      by_cases hle : m.read32 (exprAddr e + 28) >>> 1 ≤ g 6
      · simp only [hle, ↓reduceIte]
        have hmfLe : (m.read32 (exprAddr e + 28) >>> 1).toNat ≤ Kernel.lctxMaxEntries :=
          Nat.le_trans (UInt32.le_iff_toNat_le.mp hle) hsp
        have hsh : ((m.read32 (exprAddr e + 28) >>> 1) <<< 2).toNat =
            (m.read32 (exprAddr e + 28) >>> 1).toNat * 4 := by
          rw [UInt32.toNat_shiftLeft]
          have h2 : (2 : UInt32).toNat % 32 = 2 := by decide
          rw [h2]; unfold Kernel.lctxMaxEntries at hmfLe; omega
        have hga : ((0x39C00000 : UInt32) + ((m.read32 (exprAddr e + 28) >>> 1) <<< 2)).toNat =
            0x39C00000 + (m.read32 (exprAddr e + 28) >>> 1).toNat * 4 := by
          rw [UInt32.toNat_add, hsh]
          have hb : (0x39C00000 : UInt32).toNat = 0x39C00000 := by decide
          rw [hb]; unfold Kernel.lctxMaxEntries at hmfLe; omega
        exact (read32_eq_of_memAgreeOn hhi (by omega) (by unfold Kernel.lctxMaxEntries at hmfLe; omega)
          (by unfold Kernel.lctxMaxEntries at hmfLe; omega)).symm
      · simp [hle]
    · simp [hmf]

/--
  Master Frame Preservation Theorem:
  If `m'` has the same size as `m`, agrees with `m` on `[0x2C, 0x36000000)`,
  `[0x36200000, 0x5C000000)`, and `[0x62000000, 0x62800000)`, and preserves
  `infer_cache_sound`, then `ArenaValid` is preserved with the exact same
  `lvlValid`, `denoteLevel`, `exprValid`, `denoteExpr`.
-/
def ArenaValid.preserveDisjoint {m m' : ByteMem} {g : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx)
    (hsize : m'.sizeBytes = m.sizeBytes)
    (hlo : memAgreeOn m m' 0x2C 0x36000000)
    (hhi : memAgreeOn m m' 0x36200000 0x5C000000)
    (hlp : memAgreeOn m m' 0x62000000 0x62800000)
    (hcache : ∀ s : UInt32, s.toNat < 16384 →
      let caddr := (0x36000000 : UInt32) + (s <<< 4)
      let e   := m'.read32 caddr
      let lk  := m'.read32 (caddr + 4)
      let val := m'.read32 (caddr + 8)
      let ep  := m'.read32 (caddr + 12)
      A.exprValid e →
      cacheEpochValid g ep = true →
      lk = r2CtxForKey m' g e →
      (toInt32 val ≥ 0 ∨ g 41 ≠ 0) →
      let ty := val &&& 0x7FFFFFFF
      ty ≠ 0 →
      A.exprValid ty ∧ HasType env lctx (A.denoteExpr e) (A.denoteExpr ty)) :
    ArenaValid m' g env lctx := by
  have hlvlRead : ∀ l off : UInt32, l.toNat < Kernel.levelMaxEntries → off.toNat ≤ 12 →
      m'.read32 (levelAddr l + off) = m.read32 (levelAddr l + off) := by
    intro l off hl hoff
    have ha := levelAddr_toNat l hl
    have hsum : (levelAddr l + off).toNat = 0x05000000 + l.toNat * 16 + off.toNat := by
      rw [UInt32.toNat_add, ha]; unfold Kernel.levelMaxEntries at hl; omega
    exact (read32_eq_of_memAgreeOn hlo (by omega) (by unfold Kernel.levelMaxEntries at hl; omega) (by unfold Kernel.levelMaxEntries at hl; omega)).symm
  have hexprRead : ∀ e off : UInt32, e.toNat < exprMaxEntries → off.toNat ≤ 28 →
      m'.read32 (exprAddr e + off) = m.read32 (exprAddr e + off) := by
    intro e off he hoff
    have ha := exprAddr_toNat e he
    have hsum : (exprAddr e + off).toNat = 0x06800000 + e.toNat * 32 + off.toNat := by
      rw [UInt32.toNat_add, ha]; unfold exprMaxEntries at he; omega
    exact (read32_eq_of_memAgreeOn hlo (by omega) (by unfold exprMaxEntries at he; omega) (by unfold exprMaxEntries at he; omega)).symm
  have hdeclRead : ∀ d off : UInt32, d.toNat < declMaxEntries → off.toNat ≤ 28 →
      m'.read32 (declAddr d + off) = m.read32 (declAddr d + off) := by
    intro d off hd hoff
    have ha := declAddr_toNat d hd
    have hsum : (declAddr d + off).toNat = 0x32800000 + d.toNat * 64 + off.toNat := by
      rw [UInt32.toNat_add, ha]; unfold declMaxEntries at hd; omega
    exact (read32_eq_of_memAgreeOn hlo (by omega) (by unfold declMaxEntries at hd; omega) (by unfold declMaxEntries at hd; omega)).symm
  have henvHtRead : ∀ slot : UInt32, slot.toNat ≤ 0x1FFFFF →
      m'.read32 (envHtAddr slot) = m.read32 (envHtAddr slot) := by
    intro slot hs
    have ha := envHtAddr_toNat slot hs
    exact (read32_eq_of_memAgreeOn hlo (by omega) (by omega) (by omega)).symm
  have hlvlHtRead : ∀ slot : UInt32, slot.toNat ≤ 0x1FFFFF →
      m'.read32 (lvlHtAddr slot) = m.read32 (lvlHtAddr slot) := by
    intro slot hs
    have ha := lvlHtAddr_toNat slot hs
    exact (read32_eq_of_memAgreeOn hlo (by omega) (by omega) (by omega)).symm
  have hnameHashEq : ∀ name : UInt32, name.toNat < 2097151 → chkNameHash m' name = chkNameHash m name := by
    intro name hname
    unfold chkNameHash
    have hsh : (name <<< 4).toNat = name.toNat * 16 := by
      rw [UInt32.toNat_shiftLeft]
      have h4 : (4 : UInt32).toNat % 32 = 4 := by decide
      rw [h4]; omega
    have ha : ((0x0200000C : UInt32) + (name <<< 4)).toNat = 0x0200000C + name.toNat * 16 := by
      rw [UInt32.toNat_add, hsh]
      have hb : (0x0200000C : UInt32).toNat = 0x0200000C := by decide
      rw [hb]; omega
    have hr : m'.read32 ((0x0200000C : UInt32) + (name <<< 4)) = m.read32 ((0x0200000C : UInt32) + (name <<< 4)) :=
      (read32_eq_of_memAgreeOn hlo (by omega) (by omega) (by omega)).symm
    rw [hr]
  exact {
    mem_size := by rw [hsize]; exact A.mem_size
    lvlValid := A.lvlValid
    denoteLevel := A.denoteLevel
    lvl_cnt_bound := A.lvl_cnt_bound
    lvl_zero_valid := A.lvl_zero_valid
    lvl_zero_eq := A.lvl_zero_eq
    lvl_valid_lt := A.lvl_valid_lt
    lvl_node_spec := fun l hl => by
      have hlt : l.toNat < Kernel.levelMaxEntries := Nat.lt_of_lt_of_le (A.lvl_valid_lt l hl) A.lvl_cnt_bound
      have h0 : m'.read32 (levelAddr l) = m.read32 (levelAddr l) := by
        simpa using hlvlRead l 0 hlt (by decide)
      have h4 := hlvlRead l 4 hlt (by decide)
      have h8 := hlvlRead l 8 hlt (by decide)
      simpa only [h0, h4, h8] using A.lvl_node_spec l hl
    lvl_has_param := fun l hl => by
      have hlt : l.toNat < Kernel.levelMaxEntries := Nat.lt_of_lt_of_le (A.lvl_valid_lt l hl) A.lvl_cnt_bound
      have ha : ((0x37400000 : UInt32) + l).toNat = 0x37400000 + l.toNat := by
        rw [UInt32.toNat_add]
        have hb : (0x37400000 : UInt32).toNat = 0x37400000 := by decide
        rw [hb]; unfold Kernel.levelMaxEntries at hlt; omega
      have hb := (hhi ((0x37400000 : UInt32) + l) (by omega) (by unfold Kernel.levelMaxEntries at hlt; omega)).symm
      rw [hb]; exact A.lvl_has_param l hl
    lvl_ht_mask_le := A.lvl_ht_mask_le
    lvl_ht_sound := fun slot hs => by
      have hr := hlvlHtRead slot (Nat.le_trans hs A.lvl_ht_mask_le)
      simpa only [hr] using A.lvl_ht_sound slot hs
    exprValid := A.exprValid
    denoteExpr := A.denoteExpr
    expr_valid_ne0 := A.expr_valid_ne0
    expr_valid_lt := A.expr_valid_lt
    expr_lbr_sound := fun e he => by
      rw [hexprRead e 24 (A.expr_valid_lt e he) (by decide)]
      exact A.expr_lbr_sound e he
    expr_fvar_sound := fun e he => by
      rw [hexprRead e 28 (A.expr_valid_lt e he) (by decide)]
      exact A.expr_fvar_sound e he
    expr_lp_sound := fun e he => by
      unfold exprHasLpBit
      have hlt := A.expr_valid_lt e he
      have hsh : (e >>> 3).toNat = e.toNat / 8 := by
        rw [UInt32.toNat_shiftRight]
        have h3 : (3 : UInt32).toNat % 32 = 3 := by decide
        rw [h3]; simp [Nat.shiftRight_eq_div_pow]
      have ha : ((0x62000000 : UInt32) + (e >>> 3)).toNat = 0x62000000 + e.toNat / 8 := by
        rw [UInt32.toNat_add, hsh]
        have hb : (0x62000000 : UInt32).toNat = 0x62000000 := by decide
        rw [hb]; unfold exprMaxEntries at hlt; omega
      have hb := (hlp ((0x62000000 : UInt32) + (e >>> 3)) (by omega) (by unfold exprMaxEntries at hlt; omega)).symm
      rw [hb]; exact A.expr_lp_sound e he
    expr_node_spec := fun e he => by
      have hlt := A.expr_valid_lt e he
      have h0 : m'.read32 (exprAddr e) = m.read32 (exprAddr e) := by simpa using hexprRead e 0 hlt (by decide)
      have h4 := hexprRead e 4 hlt (by decide)
      have h8 := hexprRead e 8 hlt (by decide)
      have h12 := hexprRead e 12 hlt (by decide)
      have h16 := hexprRead e 16 hlt (by decide)
      have hspec := A.expr_node_spec e he
      cases hd : A.denoteExpr e <;> simp only [hd, h0, h4, h8, h12, h16] at hspec ⊢
      case const n ls =>
        rcases hspec with ⟨ht, ha, hlen, h0c | ⟨hblo, hbhi, hmap⟩⟩
        · exact ⟨ht, ha, hlen, Or.inl h0c⟩
        · refine ⟨ht, ha, hlen, Or.inr ⟨hblo, hbhi, ?_⟩⟩
          rw [← readU32ListFrom_eq_of_memAgreeOn hlo 0 _ hblo hbhi (by decide)]
          exact hmap
      all_goals exact hspec
    sort_l1_sound := fun lvl hl hlv => by
      have ha := sortL1Addr_toNat lvl hl
      have h0 : m'.read32 (sortL1Addr lvl) = m.read32 (sortL1Addr lvl) :=
        (read32_eq_of_memAgreeOn hlo (by omega) (by omega) (by omega)).symm
      have h4 : m'.read32 (sortL1Addr lvl + 4) = m.read32 (sortL1Addr lvl + 4) := by
        have hsum : (sortL1Addr lvl + 4).toNat = 0x35201800 + lvl.toNat * 8 + 4 := by
          rw [UInt32.toNat_add, ha]
          have h4v : (4 : UInt32).toNat = 4 := rfl
          rw [h4v]; omega
        exact (read32_eq_of_memAgreeOn hlo (by omega) (by omega) (by omega)).symm
      simpa only [h0, h4] using A.sort_l1_sound lvl hl hlv
    lctx_sp_bound := A.lctx_sp_bound
    lctx_sound := fun id hne hle => by
      have hid : id.toNat ≤ Kernel.lctxMaxEntries := Nat.le_trans hle A.lctx_sp_bound
      have ha := lctxAddr_toNat id hid
      have hr : m'.read32 (lctxAddr id) = m.read32 (lctxAddr id) :=
        (read32_eq_of_memAgreeOn hhi (by omega) (by unfold Kernel.lctxMaxEntries at hid; omega) (by unfold Kernel.lctxMaxEntries at hid; omega)).symm
      simpa only [hr] using A.lctx_sound id hne hle
    decl_cnt_bound := A.decl_cnt_bound
    env_mask_bound := A.env_mask_bound
    env_ht_sound := fun slot hs => by
      have hr := henvHtRead slot (Nat.le_trans hs A.env_mask_bound)
      dsimp only
      intro hne
      rw [hr] at hne ⊢
      obtain ⟨hdlt, d, hfind, hname, hlen, hlp, htv, htd⟩ := A.env_ht_sound slot hs hne
      have hd4 := hdeclRead _ 4 hdlt (by decide)
      have hd8 := hdeclRead _ 8 hdlt (by decide)
      have hd12 := hdeclRead _ 12 hdlt (by decide)
      have hd16 := hdeclRead _ 16 hdlt (by decide)
      refine ⟨hdlt, d, by rw [hd4]; exact hfind, by rw [hd4]; exact hname, by rw [hd12]; exact hlen, ?_, by rw [hd16]; exact htv, by rw [hd16]; exact htd⟩
      rcases hlp with h0 | ⟨hblo, hbhi, hlist⟩
      · exact Or.inl h0
      · refine Or.inr ⟨by rw [hd8]; exact hblo, by rw [hd8]; exact hbhi, ?_⟩
        rw [hd8, ← readU32ListFrom_eq_of_memAgreeOn hlo 0 _ hblo hbhi (by decide)]
        exact hlist
    env_ht_complete := fun name hname => by
      have hc := A.env_ht_complete name hname
      refine ⟨hc.1, fun d hfind => ?_⟩
      dsimp only
      rw [hnameHashEq name hname]
      obtain ⟨k, hkle, hdid, hdn, hprev⟩ := hc.2 d hfind
      have hmask := A.env_mask_bound
      have hstartLe : (chkNameHash m name &&& g 40).toNat ≤ (g 40).toNat := by
        rw [UInt32.toNat_and]; exact Nat.and_le_right
      have hprobeLe : ∀ t : Nat, (probeSlot (chkNameHash m name &&& g 40) (g 40) t).toNat ≤ (g 40).toNat :=
        probeSlot_le _ _ hstartLe
      have hslotRead : ∀ t : Nat,
          m'.read32 (envHtAddr (probeSlot (chkNameHash m name &&& g 40) (g 40) t)) =
          m.read32 (envHtAddr (probeSlot (chkNameHash m name &&& g 40) (g 40) t)) :=
        fun t => henvHtRead _ (Nat.le_trans (hprobeLe t) hmask)
      have hdid_lt : (m.read32 (envHtAddr (probeSlot (chkNameHash m name &&& g 40) (g 40) k))).toNat < declMaxEntries :=
        (A.env_ht_sound _ (hprobeLe k) hdid).1
      refine ⟨k, hkle, by rw [hslotRead]; exact hdid, ?_, fun j hj => by rw [hslotRead]; exact hprev j hj⟩
      rw [hslotRead, hdeclRead _ 4 hdid_lt (by decide)]
      exact hdn
    infer_cache_sound := hcache
  }

end Proofs.VerticalCore
