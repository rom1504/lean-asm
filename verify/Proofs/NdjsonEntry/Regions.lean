import Wasm.Hoare
import Wasm.VCG
import Kernel
import Generated.AllKernelBytes
import Generated.VerticalBytes
import Proofs.VerticalCore

/-!
  `Proofs.NdjsonEntry.Regions` — Memory Regions, Global Sets, Disjointness &
  `ArenaValid`/`CanariesIntact` Frame Preservation for `wat/05_ndjson.wat`.

  Proves that all NDJSON scratch writes (`ErrorRegion ∪ NdjScratchRegion`) and
  NDJSON global updates (`43 ≤ i ≤ 51`) are strictly disjoint from:
  1. All 19 kernel canary words (`CanaryBytes`), and
  2. Every byte and global read by `Proofs.VerticalCore.ArenaValid`.

  Consequently, any `WasmTriple` with `Modifies NdjWriteRegion NdjGlobals`
  automatically preserves both `CanariesIntact` and `ArenaValid`!
-/

namespace Proofs.NdjsonEntry

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated Generated.All Generated.Vertical Proofs.VerticalCore

-- =============================================================================
-- 1. NDJSON Global Indices (`wat/05_ndjson.wat`)
-- =============================================================================

namespace NdjGlobal
  def decls       : Nat := 43  -- $g_ndj_decls (0x2b)
  def pos         : Nat := 44  -- $g_ndj_pos   (0x2c)
  def endPos      : Nat := 45  -- $g_ndj_end   (0x2d)
  def strPtr      : Nat := 46  -- $g_ndj_str_ptr (0x2e)
  def strLen      : Nat := 47  -- $g_ndj_str_len (0x2f)
  def quotEmitted : Nat := 48  -- $g_ndj_quot_emitted (0x30)
  def line        : Nat := 49  -- $g_ndj_line (0x31)
  def ctorIdsPtr  : Nat := 50  -- $g_ndj_ctor_ids_ptr (0x32)
  def maxIe       : Nat := 51  -- $g_ndj_max_ie (0x33)
end NdjGlobal

-- =============================================================================
-- 1b. Concrete `ModuleEnv` (`ndjEnv`) Extending `verticalEnv` with NDJSON Specs
-- =============================================================================

/-- Concrete `ModuleEnv` combining all extracted NDJSON bytecode specs from
    `Generated.Bytes.Chunk04`/`Chunk05` with `Proofs.VerticalCore.verticalEnv`
    (which provides `$set_error`, `$level_mk_max`, `$level_mk_imax`, `$chk_add_decl`, etc.). -/
def ndjEnv : ModuleEnv := fun fidx =>
  if fidx == Generated.Vertical.FuncId.ndj_err then some spec_295
  else if fidx == Generated.Vertical.FuncId.ndj_name_get then some spec_296
  else if fidx == Generated.Vertical.FuncId.ndj_name_set then some spec_297
  else if fidx == Generated.Vertical.FuncId.ndj_lvl_get then some spec_298
  else if fidx == Generated.Vertical.FuncId.ndj_lvl_set then some spec_299
  else if fidx == Generated.Vertical.FuncId.ndj_expr_get then some spec_300
  else if fidx == Generated.Vertical.FuncId.ndj_expr_set then some spec_301
  else if fidx == Generated.Vertical.FuncId.ndj_read_name then some spec_302
  else if fidx == Generated.Vertical.FuncId.ndj_read_lvl then some spec_303
  else if fidx == Generated.Vertical.FuncId.ndj_read_expr then some spec_304
  else if fidx == Generated.Vertical.FuncId.ndj_peek then some spec_306
  else if fidx == Generated.Vertical.FuncId.ndj_expect then some spec_307
  else if fidx == Generated.Vertical.FuncId.ndj_obj_next then some spec_308
  else if fidx == Generated.Vertical.FuncId.ndj_read_u32 then some spec_312
  else if fidx == Generated.Vertical.FuncId.ndj_parse_lvl_pair then some spec_324
  else if fidx == Generated.Vertical.FuncId.ndj_parse_decl_one then some spec_338
  else if fidx == Generated.Vertical.FuncId.ndj_parse_decl then some spec_339
  else if fidx == Generated.Vertical.FuncId.check_ndjson then some spec_343
  else if fidx == Generated.Vertical.FuncId.get_ndjson_decls_checked then some spec_344
  else verticalEnv fidx

-- =============================================================================
-- 2. Byte Regions & Global Sets
-- =============================================================================

/-- Byte region occupied by the 19 kernel canary words `[c, c + 4)`. -/
def CanaryBytes : ByteRegion :=
  fun a => ∃ c ∈ Kernel.canaryAddrs, c.toNat ≤ a ∧ a < c.toNat + 4

/-- Error-record byte region `[0x0000 .. 0x000C)`. -/
def ErrorRegion : ByteRegion :=
  fun a => a < 12

/-- NDJSON IO scratch & ID-map byte region:
    - `[0x3C000000, 0x41FFFFF0)`: Name Seg 0, Level map, Expr Seg 1, Name Seg 1, UTF-8/temp/inductive scratch
    - `[0x54000000, 0x5BFFFFFC)`: Expr map Seg 0 (33,554,431 × 4B) -/
def NdjScratchRegion : ByteRegion :=
  fun a => (0x3C000000 ≤ a ∧ a < 0x41FFFFF0) ∨ (0x54000000 ≤ a ∧ a < 0x5BFFFFFC)

/-- Combined byte region writable by NDJSON lexer/ID-map helpers. -/
def NdjWriteRegion : ByteRegion :=
  fun a => ErrorRegion a ∨ NdjScratchRegion a

/-- Globals writable by NDJSON lexer/ID-map helpers (`43..51`). -/
def NdjGlobals : GlobalSet :=
  fun i => 43 ≤ i ∧ i ≤ 51

/-- Globals writable by NDJSON stream init (`42..51`, including `$g_io_dirty` = 42). -/
def IoNdjGlobals : GlobalSet :=
  fun i => 42 ≤ i ∧ i ≤ 51

/-- State predicate: all 19 kernel canary words hold `Kernel.canaryMagic` (`0xDEADBEEF`). -/
def CanariesIntact : StatePred :=
  fun st => ∀ c ∈ Kernel.canaryAddrs, st.mem.read32 c = Kernel.canaryMagic

-- =============================================================================
-- 3. Disjointness & Canary Preservation
-- =============================================================================

theorem canariesIntact_dependsOnly :
    DependsOnly CanaryBytes (fun _ => False) CanariesIntact := by
  apply DependsOnly.forall; intro c
  apply DependsOnly.forall; intro hc
  have hnw : c.toNat + 4 ≤ 2 ^ 32 := by
    simp only [Kernel.canaryAddrs, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide
  exact (DependsOnly.read32 c hnw (fun v => v = Kernel.canaryMagic)).weaken
    (fun a ha => ⟨c, hc, ha.1, ha.2⟩) (fun _ h => h)

theorem canaryBytes_disjoint_ndjWriteRegion : Disjoint CanaryBytes NdjWriteRegion := by
  rintro a ⟨c, hc, hlo, hhi⟩ ha
  simp only [Kernel.canaryAddrs, List.mem_cons, List.not_mem_nil, or_false] at hc
  simp only [NdjWriteRegion, ErrorRegion, NdjScratchRegion] at ha
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp only [UInt32.toNat_ofNat] at hlo hhi
    rcases ha with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

theorem canariesIntact_of_modifies_ndj {st0 st1 : ByteState}
    (hMod : Modifies NdjWriteRegion NdjGlobals st0 st1)
    (hCan : CanariesIntact st0) :
    CanariesIntact st1 := by
  exact canariesIntact_dependsOnly st0 st1 hMod.1.symm
    (fun a ha => (hMod.2.1 a (fun hW => canaryBytes_disjoint_ndjWriteRegion a.toNat ha hW)).symm)
    (fun _ h => False.elim h) hCan

-- =============================================================================
-- 4. `ArenaValid` Preservation Under `Modifies NdjWriteRegion NdjGlobals`
-- =============================================================================

private theorem memAgreeOn_of_modifies_ndj {st0 st1 : ByteState}
    (hMod : Modifies NdjWriteRegion NdjGlobals st0 st1)
    {lo hi : Nat}
    (hDisj : ∀ a, lo ≤ a → a < hi → ¬ NdjWriteRegion a) :
    memAgreeOn st0.mem st1.mem lo hi := by
  intro a hlo hhi
  exact (hMod.2.1 a (hDisj a.toNat hlo hhi)).symm

private theorem read32_eq_of_modifies_ndj {st0 st1 : ByteState}
    (hMod : Modifies NdjWriteRegion NdjGlobals st0 st1)
    {addr : UInt32} (hnw : addr.toNat + 4 ≤ 2 ^ 32)
    (hDisj : ∀ k, k < 4 → ¬ NdjWriteRegion (addr.toNat + k)) :
    st1.mem.read32 addr = st0.mem.read32 addr := by
  have hAg : memAgreeOn st0.mem st1.mem addr.toNat (addr.toNat + 4) :=
    memAgreeOn_of_modifies_ndj hMod (fun a h1 h2 => by
      have : a = addr.toNat + (a - addr.toNat) := by omega
      rw [this]; exact hDisj (a - addr.toNat) (by omega))
  exact (read32_eq_of_memAgreeOn hAg (Nat.le_refl _) (Nat.le_refl _) hnw).symm

private theorem memAgreeOn_of_modifies_reg {W : ByteRegion} {G : GlobalSet} {st0 st1 : ByteState}
    (hMod : Modifies W G st0 st1) {lo hi : Nat}
    (hDisj : ∀ a, lo ≤ a → a < hi → ¬W a) :
    memAgreeOn st0.mem st1.mem lo hi := by
  intro a hlo hhi
  exact (hMod.2.1 a (hDisj a.toNat hlo hhi)).symm

private theorem r2CtxForKey_eq_of_modifies_reg {W : ByteRegion} {G : GlobalSet} {st0 st1 : ByteState}
    (hMod : Modifies W G st0 st1)
    (hG : ∀ i, i < 42 → ¬G i)
    (hDisjLo : ∀ a, 0x2C ≤ a → a < 0x36000000 → ¬W a)
    (hDisjGa : ∀ a, 0x39C00000 ≤ a → a < 0x3B000000 → ¬W a)
    {e : UInt32} (he : e.toNat < exprMaxEntries)
    (hsp : (st0.globals 6).toNat ≤ Kernel.lctxMaxEntries) :
    r2CtxForKey st1.mem st1.globals e = r2CtxForKey st0.mem st0.globals e := by
  have hg6  : st1.globals 6  = st0.globals 6  := hMod.2.2 6  (hG 6  (by omega))
  have hg7  : st1.globals 7  = st0.globals 7  := hMod.2.2 7  (hG 7  (by omega))
  have hg11 : st1.globals 11 = st0.globals 11 := hMod.2.2 11 (hG 11 (by omega))
  have hlo : memAgreeOn st0.mem st1.mem 0x2C 0x36000000 :=
    memAgreeOn_of_modifies_reg hMod hDisjLo
  have hga : memAgreeOn st0.mem st1.mem 0x39C00000 0x3B000000 :=
    memAgreeOn_of_modifies_reg hMod hDisjGa
  have hea := exprAddr_toNat e he
  have h28 : (exprAddr e + 28).toNat = 0x06800000 + e.toNat * 32 + 28 := by
    rw [UInt32.toNat_add, hea]; have : (28 : UInt32).toNat = 28 := rfl; unfold exprMaxEntries at he; omega
  have h20 : (exprAddr e + 20).toNat = 0x06800000 + e.toNat * 32 + 20 := by
    rw [UInt32.toNat_add, hea]; have : (20 : UInt32).toNat = 20 := rfl; unfold exprMaxEntries at he; omega
  have hr28 : st1.mem.read32 (exprAddr e + 28) = st0.mem.read32 (exprAddr e + 28) :=
    (read32_eq_of_memAgreeOn hlo (by omega) (by unfold exprMaxEntries at he; omega) (by unfold exprMaxEntries at he; omega)).symm
  have hr20 : st1.mem.read32 (exprAddr e + 20) = st0.mem.read32 (exprAddr e + 20) :=
    (read32_eq_of_memAgreeOn hlo (by omega) (by unfold exprMaxEntries at he; omega) (by unfold exprMaxEntries at he; omega)).symm
  have hr2c : st1.mem.read32 0x2C = st0.mem.read32 0x2C :=
    (read32_eq_of_memAgreeOn hlo (by decide) (by decide) (by decide)).symm
  have hr30 : st1.mem.read32 0x30 = st0.mem.read32 0x30 :=
    (read32_eq_of_memAgreeOn hlo (by decide) (by decide) (by decide)).symm
  have hr34 : st1.mem.read32 0x34 = st0.mem.read32 0x34 :=
    (read32_eq_of_memAgreeOn hlo (by decide) (by decide) (by decide)).symm
  unfold r2CtxForKey r2CtxKey
  rw [hg6, hg7, hg11, hr28, hr20, hr2c, hr30, hr34]
  by_cases h0 : (st0.globals 6 == 0) = true
  · simp [h0]
  · simp only [h0]
    by_cases hmf : ((st0.mem.read32 (exprAddr e + 28) >>> 1) != 0) = true
    · simp only [hmf, ↓reduceIte]
      by_cases hle : st0.mem.read32 (exprAddr e + 28) >>> 1 ≤ st0.globals 6
      · simp only [hle, ↓reduceIte]
        have hmfLe : (st0.mem.read32 (exprAddr e + 28) >>> 1).toNat ≤ Kernel.lctxMaxEntries :=
          Nat.le_trans (UInt32.le_iff_toNat_le.mp hle) hsp
        have hsh : ((st0.mem.read32 (exprAddr e + 28) >>> 1) <<< 2).toNat =
            (st0.mem.read32 (exprAddr e + 28) >>> 1).toNat * 4 := by
          rw [UInt32.toNat_shiftLeft]
          have h2 : (2 : UInt32).toNat % 32 = 2 := by decide
          rw [h2]; unfold Kernel.lctxMaxEntries at hmfLe; omega
        have haddr : ((0x39C00000 : UInt32) + ((st0.mem.read32 (exprAddr e + 28) >>> 1) <<< 2)).toNat =
            0x39C00000 + (st0.mem.read32 (exprAddr e + 28) >>> 1).toNat * 4 := by
          rw [UInt32.toNat_add, hsh]
          have hb : (0x39C00000 : UInt32).toNat = 0x39C00000 := by decide
          rw [hb]; unfold Kernel.lctxMaxEntries at hmfLe; omega
        exact (read32_eq_of_memAgreeOn hga (by omega) (by unfold Kernel.lctxMaxEntries at hmfLe; omega)
          (by unfold Kernel.lctxMaxEntries at hmfLe; omega)).symm
      · simp [hle]
    · simp [hmf]

/-- Generalized Frame Preservation Theorem over any global set `G` disjoint from `0..41`. -/
def arenaValid_of_modifies_reg_g {W : ByteRegion} {G : GlobalSet} {st0 st1 : ByteState}
    {env : VEnv} {lctx : VLctx}
    (hMod : Modifies W G st0 st1)
    (hG : ∀ i, i < 42 → ¬G i)
    (hDisjLo : ∀ a, 0x2C ≤ a → a < 0x36000000 → ¬W a)
    (hDisjCache : ∀ a, 0x36000000 ≤ a → a < 0x36040000 → ¬W a)
    (hDisjLvlp : ∀ a, 0x37400000 ≤ a → a < 0x37500000 → ¬W a)
    (hDisjLctx : ∀ a, 0x39000000 ≤ a → a < 0x3B000000 → ¬W a)
    (hDisjLp : ∀ a, 0x62000000 ≤ a → a < 0x62800000 → ¬W a)
    (A : ArenaValid st0.mem st0.globals env lctx) :
    ArenaValid st1.mem st1.globals env lctx := by
  have hlo : memAgreeOn st0.mem st1.mem 0x2C 0x36000000 :=
    memAgreeOn_of_modifies_reg hMod hDisjLo
  have hcache : memAgreeOn st0.mem st1.mem 0x36000000 0x36040000 :=
    memAgreeOn_of_modifies_reg hMod hDisjCache
  have hlvlp : memAgreeOn st0.mem st1.mem 0x37400000 0x37500000 :=
    memAgreeOn_of_modifies_reg hMod hDisjLvlp
  have hlctx : memAgreeOn st0.mem st1.mem 0x39000000 0x3B000000 :=
    memAgreeOn_of_modifies_reg hMod hDisjLctx
  have hlp : memAgreeOn st0.mem st1.mem 0x62000000 0x62800000 :=
    memAgreeOn_of_modifies_reg hMod hDisjLp
  have hg2  : st1.globals 2  = st0.globals 2  := hMod.2.2 2  (hG 2  (by omega))
  have hg5  : st1.globals 5  = st0.globals 5  := hMod.2.2 5  (hG 5  (by omega))
  have hg6  : st1.globals 6  = st0.globals 6  := hMod.2.2 6  (hG 6  (by omega))
  have hg11 : st1.globals 11 = st0.globals 11 := hMod.2.2 11 (hG 11 (by omega))
  have hg12 : st1.globals 12 = st0.globals 12 := hMod.2.2 12 (hG 12 (by omega))
  have hg14 : st1.globals 14 = st0.globals 14 := hMod.2.2 14 (hG 14 (by omega))
  have hg18 : st1.globals 18 = st0.globals 18 := hMod.2.2 18 (hG 18 (by omega))
  have hg40 : st1.globals 40 = st0.globals 40 := hMod.2.2 40 (hG 40 (by omega))
  have hg41 : st1.globals 41 = st0.globals 41 := hMod.2.2 41 (hG 41 (by omega))
  have hlvlRead : ∀ l off : UInt32, l.toNat < Kernel.levelMaxEntries → off.toNat ≤ 12 →
      st1.mem.read32 (levelAddr l + off) = st0.mem.read32 (levelAddr l + off) := by
    intro l off hl hoff
    have ha := levelAddr_toNat l hl
    have hsum : (levelAddr l + off).toNat = 0x05000000 + l.toNat * 16 + off.toNat := by
      rw [UInt32.toNat_add, ha]; unfold Kernel.levelMaxEntries at hl; omega
    exact (read32_eq_of_memAgreeOn hlo (by omega) (by unfold Kernel.levelMaxEntries at hl; omega) (by unfold Kernel.levelMaxEntries at hl; omega)).symm
  have hexprRead : ∀ e off : UInt32, e.toNat < exprMaxEntries → off.toNat ≤ 28 →
      st1.mem.read32 (exprAddr e + off) = st0.mem.read32 (exprAddr e + off) := by
    intro e off he hoff
    have ha := exprAddr_toNat e he
    have hsum : (exprAddr e + off).toNat = 0x06800000 + e.toNat * 32 + off.toNat := by
      rw [UInt32.toNat_add, ha]; unfold exprMaxEntries at he; omega
    exact (read32_eq_of_memAgreeOn hlo (by omega) (by unfold exprMaxEntries at he; omega) (by unfold exprMaxEntries at he; omega)).symm
  have hdeclRead : ∀ d off : UInt32, d.toNat < declMaxEntries → off.toNat ≤ 28 →
      st1.mem.read32 (declAddr d + off) = st0.mem.read32 (declAddr d + off) := by
    intro d off hd hoff
    have ha := declAddr_toNat d hd
    have hsum : (declAddr d + off).toNat = 0x32800000 + d.toNat * 64 + off.toNat := by
      rw [UInt32.toNat_add, ha]; unfold declMaxEntries at hd; omega
    exact (read32_eq_of_memAgreeOn hlo (by omega) (by unfold declMaxEntries at hd; omega) (by unfold declMaxEntries at hd; omega)).symm
  refine
    { mem_size := hMod.1 ▸ A.mem_size
      lvlValid := A.lvlValid
      denoteLevel := A.denoteLevel
      lvl_cnt_bound := hg2 ▸ A.lvl_cnt_bound
      lvl_zero_valid := A.lvl_zero_valid
      lvl_zero_eq := A.lvl_zero_eq
      lvl_valid_lt := fun l hl => hg2 ▸ A.lvl_valid_lt l hl
      lvl_node_spec := fun l hl => by
        have hlt : l.toNat < Kernel.levelMaxEntries := Nat.lt_of_lt_of_le (A.lvl_valid_lt l hl) A.lvl_cnt_bound
        have h0 := hlvlRead l 0 hlt (by decide)
        have h4 := hlvlRead l 4 hlt (by decide)
        have h8 := hlvlRead l 8 hlt (by decide)
        simp only [UInt32.add_zero] at h0
        dsimp only
        rw [h0, h4, h8]
        exact A.lvl_node_spec l hl
      lvl_has_param := fun l hl => by
        have hlt : l.toNat < Kernel.levelMaxEntries := Nat.lt_of_lt_of_le (A.lvl_valid_lt l hl) A.lvl_cnt_bound
        have ha : ((0x37400000 : UInt32) + l).toNat = 0x37400000 + l.toNat := by
          rw [UInt32.toNat_add]; have hb : (0x37400000 : UInt32).toNat = 0x37400000 := by decide
          rw [hb]; unfold Kernel.levelMaxEntries at hlt; omega
        have hr : st1.mem.read8 ((0x37400000 : UInt32) + l) = st0.mem.read8 ((0x37400000 : UInt32) + l) :=
          (hlvlp _ (by omega) (by unfold Kernel.levelMaxEntries at hlt; omega)).symm
        rw [hr]; exact A.lvl_has_param l hl
      lvl_ht_mask_le := hg18 ▸ A.lvl_ht_mask_le
      lvl_ht_sound := fun slot hs => by
        rw [hg18] at hs
        have hsm : slot.toNat ≤ 0x1FFFFF := Nat.le_trans hs A.lvl_ht_mask_le
        have ha := lvlHtAddr_toNat slot hsm
        have hr : st1.mem.read32 (lvlHtAddr slot) = st0.mem.read32 (lvlHtAddr slot) :=
          (read32_eq_of_memAgreeOn hlo (by omega) (by omega) (by omega)).symm
        dsimp only; rw [hr]; exact A.lvl_ht_sound slot hs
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
        have hlt := A.expr_valid_lt e he
        have hsh : (e >>> 3).toNat = e.toNat / 8 := by
          rw [UInt32.toNat_shiftRight]; have h3 : (3 : UInt32).toNat % 32 = 3 := by decide
          rw [h3]; exact Nat.shiftRight_eq_div_pow e.toNat 3
        have ha : ((0x62000000 : UInt32) + (e >>> 3)).toNat = 0x62000000 + e.toNat / 8 := by
          rw [UInt32.toNat_add, hsh]; have hb : (0x62000000 : UInt32).toNat = 0x62000000 := by decide
          rw [hb]; unfold exprMaxEntries at hlt; omega
        have hr : st1.mem.read8 ((0x62000000 : UInt32) + (e >>> 3)) =
            st0.mem.read8 ((0x62000000 : UInt32) + (e >>> 3)) :=
          (hlp _ (by omega) (by unfold exprMaxEntries at hlt; omega)).symm
        unfold exprHasLpBit; rw [hr]; exact A.expr_lp_sound e he
      expr_node_spec := fun e he => by
        have hlt := A.expr_valid_lt e he
        have h0  := hexprRead e 0  hlt (by decide)
        have h4  := hexprRead e 4  hlt (by decide)
        have h8  := hexprRead e 8  hlt (by decide)
        have h12 := hexprRead e 12 hlt (by decide)
        have h16 := hexprRead e 16 hlt (by decide)
        simp only [UInt32.add_zero] at h0
        dsimp only; rw [h0, h4, h8, h12, h16]
        have hspec := A.expr_node_spec e he
        cases hde : A.denoteExpr e <;> simp only [hde] at hspec ⊢
        · exact hspec
        · exact hspec
        · exact hspec
        · rcases hspec with ⟨ht, ha, hlen, hlist⟩
          refine ⟨ht, ha, hlen, ?_⟩
          rcases hlist with hc0 | ⟨hloB, hhiB, hmap⟩
          · exact Or.inl hc0
          · exact Or.inr ⟨hloB, hhiB, by
              rw [← readU32ListFrom_eq_of_memAgreeOn hlo 0 _ hloB hhiB (by decide)]; exact hmap⟩
        · exact hspec
        · exact hspec
        · exact hspec
        · exact hspec
        · exact hspec
        · exact hspec
        · exact hspec
        · exact hspec
      sort_l1_sound := fun lvl hlt hl => by
        have ha := sortL1Addr_toNat lvl hlt
        have h0 : st1.mem.read32 (sortL1Addr lvl) = st0.mem.read32 (sortL1Addr lvl) :=
          (read32_eq_of_memAgreeOn hlo (by omega) (by omega) (by omega)).symm
        have h4 : st1.mem.read32 (sortL1Addr lvl + 4) = st0.mem.read32 (sortL1Addr lvl + 4) := by
          have ha4 : (sortL1Addr lvl + 4).toNat = 0x35201800 + lvl.toNat * 8 + 4 := by
            rw [UInt32.toNat_add, ha]; have : (4 : UInt32).toNat = 4 := rfl; omega
          exact (read32_eq_of_memAgreeOn hlo (by omega) (by omega) (by omega)).symm
        dsimp only; rw [h0, h4, hg14]; exact A.sort_l1_sound lvl hlt hl
      lctx_sp_bound := hg6 ▸ A.lctx_sp_bound
      lctx_sound := fun id hid hle => by
        rw [hg6] at hle
        have hidLe : id.toNat ≤ Kernel.lctxMaxEntries := Nat.le_trans (UInt32.le_iff_toNat_le.mp hle) A.lctx_sp_bound
        have ha := lctxAddr_toNat id hidLe
        have hr : st1.mem.read32 (lctxAddr id) = st0.mem.read32 (lctxAddr id) :=
          (read32_eq_of_memAgreeOn hlctx (by omega) (by unfold Kernel.lctxMaxEntries at hidLe; omega)
            (by unfold Kernel.lctxMaxEntries at hidLe; omega)).symm
        rw [hr]; exact A.lctx_sound id hid hle
      decl_cnt_bound := hg5 ▸ A.decl_cnt_bound
      env_mask_bound := hg40 ▸ A.env_mask_bound
      env_ht_sound := fun slot hs => by
        rw [hg40] at hs
        have hsm := Nat.le_trans hs A.env_mask_bound
        have ha := envHtAddr_toNat slot hsm
        have hdid : st1.mem.read32 (envHtAddr slot) = st0.mem.read32 (envHtAddr slot) :=
          (read32_eq_of_memAgreeOn hlo (by omega) (by omega) (by omega)).symm
        dsimp only; rw [hdid]; intro hne
        obtain ⟨hdt, d, hfind, hname, hlpLen, hlpList, hexprV, hden⟩ := A.env_ht_sound slot hs hne
        have h4  := hdeclRead _ 4  hdt (by decide)
        have h8  := hdeclRead _ 8  hdt (by decide)
        have h12 := hdeclRead _ 12 hdt (by decide)
        have h16 := hdeclRead _ 16 hdt (by decide)
        refine ⟨hdt, d, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [h4]; exact hfind
        · rw [h4]; exact hname
        · rw [h12]; exact hlpLen
        · rcases hlpList with h0 | ⟨hb1, hb2, hrl⟩
          · exact Or.inl h0
          · exact Or.inr ⟨by rw [h8]; exact hb1, by rw [h8]; exact hb2, by
              rw [h8, ← readU32ListFrom_eq_of_memAgreeOn hlo 0 _ hb1 hb2 (by decide)]; exact hrl⟩
        · rw [h16]; exact hexprV
        · rw [h16]; exact hden
      env_ht_complete := fun name hname => by
        rw [hg5, hg40]
        obtain ⟨hEmpty, hFound⟩ := A.env_ht_complete name hname
        refine ⟨hEmpty, fun d hd => ?_⟩
        have hhash : chkNameHash st1.mem name = chkNameHash st0.mem name := by
          unfold chkNameHash
          have hsh : (name <<< 4).toNat = name.toNat * 16 := by
            rw [UInt32.toNat_shiftLeft]; have h4 : (4 : UInt32).toNat % 32 = 4 := by decide
            rw [h4]; omega
          have ha : ((0x0200000C : UInt32) + (name <<< 4)).toNat = 0x0200000C + name.toNat * 16 := by
            rw [UInt32.toNat_add, hsh]; have hb : (0x0200000C : UInt32).toNat = 0x0200000C := by decide
            rw [hb]; omega
          rw [(read32_eq_of_memAgreeOn hlo (by omega) (by omega) (by omega)).symm]
        dsimp only; rw [hhash]
        obtain ⟨k, hk, hdid, hnm, hne⟩ := hFound d hd
        refine ⟨k, hk, ?_, ?_, ?_⟩
        · have hsLe : (probeSlot (chkNameHash st0.mem name &&& st0.globals 40) (st0.globals 40) k).toNat ≤ 0x1FFFFF := by
            have h1 := probeSlot_le (chkNameHash st0.mem name &&& st0.globals 40) (st0.globals 40)
              (UInt32.le_iff_toNat_le.mp (by
                have : (chkNameHash st0.mem name &&& st0.globals 40).toNat ≤ (st0.globals 40).toNat := Nat.and_le_right
                exact UInt32.le_iff_toNat_le.mpr this)) k
            exact Nat.le_trans h1 A.env_mask_bound
          have ha := envHtAddr_toNat _ hsLe
          rw [(read32_eq_of_memAgreeOn hlo (by omega) (by omega) (by omega)).symm]; exact hdid
        · have hsLe : (probeSlot (chkNameHash st0.mem name &&& st0.globals 40) (st0.globals 40) k).toNat ≤ (st0.globals 40).toNat :=
            probeSlot_le _ _ (Nat.and_le_right) k
          have hsLe' : (probeSlot (chkNameHash st0.mem name &&& st0.globals 40) (st0.globals 40) k).toNat ≤ 0x1FFFFF :=
            Nat.le_trans hsLe A.env_mask_bound
          have ha := envHtAddr_toNat _ hsLe'
          have hdidEq : st1.mem.read32 (envHtAddr (probeSlot (chkNameHash st0.mem name &&& st0.globals 40) (st0.globals 40) k)) =
              st0.mem.read32 (envHtAddr (probeSlot (chkNameHash st0.mem name &&& st0.globals 40) (st0.globals 40) k)) :=
            (read32_eq_of_memAgreeOn hlo (by omega) (by omega) (by omega)).symm
          rw [hdidEq]
          have hdt := (A.env_ht_sound _ hsLe hdid).1
          rw [hdeclRead _ 4 hdt (by decide)]; exact hnm
        · intro j hj
          have hsLe : (probeSlot (chkNameHash st0.mem name &&& st0.globals 40) (st0.globals 40) j).toNat ≤ 0x1FFFFF :=
            Nat.le_trans (probeSlot_le _ _ (Nat.and_le_right) j) A.env_mask_bound
          have ha := envHtAddr_toNat _ hsLe
          rw [(read32_eq_of_memAgreeOn hlo (by omega) (by omega) (by omega)).symm]; exact hne j hj
      infer_cache_sound := fun s hs => by
        have hsh : (s <<< 4).toNat = s.toNat * 16 := by
          rw [UInt32.toNat_shiftLeft]; have h4 : (4 : UInt32).toNat % 32 = 4 := by decide
          rw [h4]; omega
        have hc0 : ((0x36000000 : UInt32) + (s <<< 4)).toNat = 0x36000000 + s.toNat * 16 := by
          rw [UInt32.toNat_add, hsh]; have hb : (0x36000000 : UInt32).toNat = 0x36000000 := by decide
          rw [hb]; omega
        have hr0 : st1.mem.read32 ((0x36000000 : UInt32) + (s <<< 4)) = st0.mem.read32 ((0x36000000 : UInt32) + (s <<< 4)) :=
          (read32_eq_of_memAgreeOn hcache (by omega) (by omega) (by omega)).symm
        have hr4 : st1.mem.read32 ((0x36000000 : UInt32) + (s <<< 4) + 4) = st0.mem.read32 ((0x36000000 : UInt32) + (s <<< 4) + 4) := by
          have ha4 : ((0x36000000 : UInt32) + (s <<< 4) + 4).toNat = 0x36000000 + s.toNat * 16 + 4 := by
            rw [UInt32.toNat_add, hc0]; have : (4 : UInt32).toNat = 4 := rfl; omega
          exact (read32_eq_of_memAgreeOn hcache (by omega) (by omega) (by omega)).symm
        have hr8 : st1.mem.read32 ((0x36000000 : UInt32) + (s <<< 4) + 8) = st0.mem.read32 ((0x36000000 : UInt32) + (s <<< 4) + 8) := by
          have ha8 : ((0x36000000 : UInt32) + (s <<< 4) + 8).toNat = 0x36000000 + s.toNat * 16 + 8 := by
            rw [UInt32.toNat_add, hc0]; have : (8 : UInt32).toNat = 8 := rfl; omega
          exact (read32_eq_of_memAgreeOn hcache (by omega) (by omega) (by omega)).symm
        have hr12 : st1.mem.read32 ((0x36000000 : UInt32) + (s <<< 4) + 12) = st0.mem.read32 ((0x36000000 : UInt32) + (s <<< 4) + 12) := by
          have ha12 : ((0x36000000 : UInt32) + (s <<< 4) + 12).toNat = 0x36000000 + s.toNat * 16 + 12 := by
            rw [UInt32.toNat_add, hc0]; have : (12 : UInt32).toNat = 12 := rfl; omega
          exact (read32_eq_of_memAgreeOn hcache (by omega) (by omega) (by omega)).symm
        dsimp only
        rw [hr0, hr4, hr8, hr12, hg41]
        intro heV hep hlk hmode hty
        have hep0 : cacheEpochValid st0.globals (st0.mem.read32 ((0x36000000 : UInt32) + (s <<< 4) + 12)) = true := by
          unfold cacheEpochValid at hep ⊢; rw [hg11, hg12] at hep; exact hep
        have hlk0 : st0.mem.read32 ((0x36000000 : UInt32) + (s <<< 4) + 4) =
            r2CtxForKey st0.mem st0.globals (st0.mem.read32 ((0x36000000 : UInt32) + (s <<< 4))) := by
          rw [r2CtxForKey_eq_of_modifies_reg hMod hG hDisjLo
            (fun a h1 h2 => hDisjLctx a (by omega) h2) (A.expr_valid_lt _ heV) A.lctx_sp_bound] at hlk
          exact hlk
        exact A.infer_cache_sound s hs heV hep0 hlk0 hmode hty }

/-- Generalized Frame Preservation Theorem:
    Any transition modifying only `W` (disjoint from all kernel arena/cache/lctx/lp regions)
    and `NdjGlobals` preserves `ArenaValid` identically. -/
def arenaValid_of_modifies_reg {W : ByteRegion} {st0 st1 : ByteState} {env : VEnv} {lctx : VLctx}
    (hMod : Modifies W NdjGlobals st0 st1)
    (hDisjLo : ∀ a, 0x2C ≤ a → a < 0x36000000 → ¬W a)
    (hDisjCache : ∀ a, 0x36000000 ≤ a → a < 0x36040000 → ¬W a)
    (hDisjLvlp : ∀ a, 0x37400000 ≤ a → a < 0x37500000 → ¬W a)
    (hDisjLctx : ∀ a, 0x39000000 ≤ a → a < 0x3B000000 → ¬W a)
    (hDisjLp : ∀ a, 0x62000000 ≤ a → a < 0x62800000 → ¬W a)
    (A : ArenaValid st0.mem st0.globals env lctx) :
    ArenaValid st1.mem st1.globals env lctx :=
  arenaValid_of_modifies_reg_g hMod (fun i hi h => by simp [NdjGlobals] at h; omega)
    hDisjLo hDisjCache hDisjLvlp hDisjLctx hDisjLp A

/-- Frame Preservation Theorem for `IoNdjGlobals` (`42..51`, including `$g_io_dirty`). -/
def arenaValid_of_modifies_io_ndj {st0 st1 : ByteState} {env : VEnv} {lctx : VLctx}
    (hMod : Modifies NdjWriteRegion IoNdjGlobals st0 st1)
    (A : ArenaValid st0.mem st0.globals env lctx) :
    ArenaValid st1.mem st1.globals env lctx :=
  arenaValid_of_modifies_reg_g hMod (fun i hi h => by simp [IoNdjGlobals] at h; omega)
    (fun a h1 h2 => by simp only [NdjWriteRegion, ErrorRegion, NdjScratchRegion]; omega)
    (fun a h1 h2 => by simp only [NdjWriteRegion, ErrorRegion, NdjScratchRegion]; omega)
    (fun a h1 h2 => by simp only [NdjWriteRegion, ErrorRegion, NdjScratchRegion]; omega)
    (fun a h1 h2 => by simp only [NdjWriteRegion, ErrorRegion, NdjScratchRegion]; omega)
    (fun a h1 h2 => by simp only [NdjWriteRegion, ErrorRegion, NdjScratchRegion]; omega)
    A

theorem canariesIntact_of_modifies_io_ndj {st0 st1 : ByteState}
    (hMod : Modifies NdjWriteRegion IoNdjGlobals st0 st1)
    (hCan : CanariesIntact st0) :
    CanariesIntact st1 :=
  canariesIntact_dependsOnly st0 st1 hMod.1.symm
    (fun a ha => (hMod.2.1 a (fun hW => canaryBytes_disjoint_ndjWriteRegion a.toNat ha hW)).symm)
    (fun _ h => False.elim h) hCan

/-- Master NDJSON Frame Preservation Theorem:
    Any transition modifying only `NdjWriteRegion` and `NdjGlobals` preserves
    `ArenaValid` identically (same `lvlValid`, `denoteLevel`, `exprValid`, `denoteExpr`). -/
def arenaValid_of_modifies_ndj {st0 st1 : ByteState} {env : VEnv} {lctx : VLctx}
    (hMod : Modifies NdjWriteRegion NdjGlobals st0 st1)
    (A : ArenaValid st0.mem st0.globals env lctx) :
    ArenaValid st1.mem st1.globals env lctx :=
  arenaValid_of_modifies_reg hMod
    (fun a h1 h2 => by simp only [NdjWriteRegion, ErrorRegion, NdjScratchRegion]; omega)
    (fun a h1 h2 => by simp only [NdjWriteRegion, ErrorRegion, NdjScratchRegion]; omega)
    (fun a h1 h2 => by simp only [NdjWriteRegion, ErrorRegion, NdjScratchRegion]; omega)
    (fun a h1 h2 => by simp only [NdjWriteRegion, ErrorRegion, NdjScratchRegion]; omega)
    (fun a h1 h2 => by simp only [NdjWriteRegion, ErrorRegion, NdjScratchRegion]; omega)
    A

end Proofs.NdjsonEntry
