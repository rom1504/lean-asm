import Wasm.Hoare
import Wasm.VCG
import Proofs.VerticalCore
import Proofs.VerticalLeafSplit.Basic
import Proofs.SubstRec.Cache
import Proofs.WhnfDefEqSound.WhnfDecode

/-!
  `Proofs.WhnfDefEqSound.WhnfCache` — WHNF Cache Invariant, Scratch Frame Preservation,
  and Real Bytecode Hoare Triples for WHNF Helper Callees.
-/

namespace Proofs.WhnfDefEqSound

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated.All Generated.Vertical
open Proofs.VerticalCore Proofs.VerticalLeaf Proofs.SubstRec

-- =============================================================================
-- 1. Scratch Memory Regions & `ArenaValid` Frame Preservation
-- =============================================================================

/-- Combined scratch/cache regions strictly disjoint from ALL `ArenaValid` bounds:
    - Stats counters `[0x18, 0x2C)`
    - 2-way DefEq Cache `[0x37000000, 0x37200000)`
    - Work Stack A `[0x3A000000, 0x3B000000)` & Work Stack B `[0x3B000000, 0x3C000000)` -/
def WhnfScratchRegion : ByteRegion := fun a =>
  (0x18 ≤ a ∧ a < 0x2C) ∨
  (0x37000000 ≤ a ∧ a < 0x37200000) ∨
  (0x3A000000 ≤ a ∧ a < 0x3C000000)

/-- 2-way WHNF cache region `[0x35000000, 0x35040000)` (8,192 sets × 2 ways × 16B). -/
def WhnfCacheRegion : ByteRegion := fun a => 0x35000000 ≤ a ∧ a < 0x35040000

theorem memAgreeOn_of_scratch {m m' : ByteMem}
    (hmem : ∀ x : UInt32, ¬ WhnfScratchRegion x.toNat → m'.read8 x = m.read8 x) :
    memAgreeOn m m' 0x2C 0x36000000 ∧
    memAgreeOn m m' 0x35201800 0x35202000 ∧
    memAgreeOn m m' 0x36000000 0x36040000 ∧
    memAgreeOn m m' 0x39000000 0x3A000000 ∧
    memAgreeOn m m' 0x62000000 0x62800000 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · intro a hlo hhi; exact (hmem a (by unfold WhnfScratchRegion; omega)).symm

/--
  Any memory modification restricted to `WhnfScratchRegion` and globals only changing at
  scratch globals (`9 = g_sp_a`, `10 = g_sp_b`, `33 = g_r2_nat_stopped`, `34 = g_r2_defeq_depth`)
  preserves `ArenaValid` with **identical** `exprValid`, `denoteExpr`, `lvlValid`, `denoteLevel`.
-/
def ArenaValid.of_whnf_scratch_mod {m m' : ByteMem} {g g' : Nat → UInt32} {envV lctx}
    (A : ArenaValid m g envV lctx)
    (hsize : m'.sizeBytes = m.sizeBytes)
    (hmem : ∀ x : UInt32, ¬ WhnfScratchRegion x.toNat → m'.read8 x = m.read8 x)
    (hglob : ∀ i : Nat, i ≠ 9 → i ≠ 10 → i ≠ 33 → i ≠ 34 → g' i = g i) :
    ArenaValid m' g' envV lctx := by
  have ⟨hcore, hsort, hinfer, hlctx, _⟩ := memAgreeOn_of_scratch hmem
  have hg2 : g' 2 = g 2 := hglob 2 (by decide) (by decide) (by decide) (by decide)
  have hg5 : g' 5 = g 5 := hglob 5 (by decide) (by decide) (by decide) (by decide)
  have hg6 : g' 6 = g 6 := hglob 6 (by decide) (by decide) (by decide) (by decide)
  have hg7 : g' 7 = g 7 := hglob 7 (by decide) (by decide) (by decide) (by decide)
  have hg11 : g' 11 = g 11 := hglob 11 (by decide) (by decide) (by decide) (by decide)
  have hg12 : g' 12 = g 12 := hglob 12 (by decide) (by decide) (by decide) (by decide)
  have hg14 : g' 14 = g 14 := hglob 14 (by decide) (by decide) (by decide) (by decide)
  have hg18 : g' 18 = g 18 := hglob 18 (by decide) (by decide) (by decide) (by decide)
  have hg40 : g' 40 = g 40 := hglob 40 (by decide) (by decide) (by decide) (by decide)
  have hg41 : g' 41 = g 41 := hglob 41 (by decide) (by decide) (by decide) (by decide)
  have hlvlRead : ∀ l off : UInt32, l.toNat < Kernel.levelMaxEntries → off.toNat ≤ 12 →
      m'.read32 (levelAddr l + off) = m.read32 (levelAddr l + off) := by
    intro l off hl hoff; have ha := levelAddr_toNat l hl
    have hsum : (levelAddr l + off).toNat = 0x05000000 + l.toNat * 16 + off.toNat := by
      rw [UInt32.toNat_add, ha]; unfold Kernel.levelMaxEntries at hl; omega
    exact (read32_eq_of_memAgreeOn hcore (by omega) (by unfold Kernel.levelMaxEntries at hl; omega)
      (by unfold Kernel.levelMaxEntries at hl; omega)).symm
  have hlvlHtRead : ∀ slot : UInt32, slot.toNat ≤ 0x1FFFFF →
      m'.read32 (lvlHtAddr slot) = m.read32 (lvlHtAddr slot) := by
    intro slot hs; have ha := lvlHtAddr_toNat slot hs
    exact (read32_eq_of_memAgreeOn hcore (by omega) (by omega) (by omega)).symm
  have hexprRead : ∀ e off : UInt32, e.toNat < exprMaxEntries → off.toNat ≤ 28 →
      m'.read32 (exprAddr e + off) = m.read32 (exprAddr e + off) := by
    intro e off he hoff; have ha := exprAddr_toNat e he
    have hsum : (exprAddr e + off).toNat = 0x06800000 + e.toNat * 32 + off.toNat := by
      rw [UInt32.toNat_add, ha]; unfold exprMaxEntries at he; omega
    exact (read32_eq_of_memAgreeOn hcore (by omega) (by unfold exprMaxEntries at he; omega)
      (by unfold exprMaxEntries at he; omega)).symm
  have hlctxRead : ∀ id : UInt32, id ≤ g 6 → m'.read32 (lctxAddr id) = m.read32 (lctxAddr id) := by
    intro id hid
    have hle : id.toNat ≤ Kernel.lctxMaxEntries := Nat.le_trans (UInt32.le_iff_toNat_le.mp hid) A.lctx_sp_bound
    have ha := lctxAddr_toNat id (by unfold Kernel.lctxMaxEntries at hle ⊢; omega)
    exact (read32_eq_of_memAgreeOn hlctx (by omega) (by unfold Kernel.lctxMaxEntries at hle; omega)
      (by unfold Kernel.lctxMaxEntries at hle; omega)).symm
  have hdeclRead : ∀ d off : UInt32, d.toNat < declMaxEntries → off.toNat ≤ 28 →
      m'.read32 (declAddr d + off) = m.read32 (declAddr d + off) := by
    intro d off hd hoff; have ha := declAddr_toNat d hd
    have hsum : (declAddr d + off).toNat = 0x32800000 + d.toNat * 64 + off.toNat := by
      rw [UInt32.toNat_add, ha]; unfold declMaxEntries at hd; omega
    exact (read32_eq_of_memAgreeOn hcore (by omega) (by unfold declMaxEntries at hd; omega)
      (by unfold declMaxEntries at hd; omega)).symm
  have henvHtRead : ∀ slot : UInt32, slot.toNat ≤ 0x1FFFFF →
      m'.read32 (envHtAddr slot) = m.read32 (envHtAddr slot) := by
    intro slot hs; have ha := envHtAddr_toNat slot hs
    exact (read32_eq_of_memAgreeOn hcore (by omega) (by omega) (by omega)).symm
  have hnameHashEq : ∀ name : UInt32, name.toNat < 2097151 → chkNameHash m' name = chkNameHash m name := by
    intro name hname; unfold chkNameHash
    have hsh : (name <<< 4).toNat = name.toNat * 16 := by
      rw [UInt32.toNat_shiftLeft]; have : (4 : UInt32).toNat % 32 = 4 := by decide
      rw [this, Nat.shiftLeft_eq]; omega
    have ha : ((0x0200000C : UInt32) + (name <<< 4)).toNat = 0x0200000C + name.toNat * 16 := by
      rw [UInt32.toNat_add, hsh]; have hb : (0x0200000C : UInt32).toNat = 0x0200000C := by decide
      rw [hb]; omega
    rw [(read32_eq_of_memAgreeOn hcore (by rw [ha]; omega) (by rw [ha]; omega) (by rw [ha]; omega)).symm]
  have hsortRead : ∀ lvl off : UInt32, lvl.toNat < 256 → off.toNat ≤ 4 →
      m'.read32 (sortL1Addr lvl + off) = m.read32 (sortL1Addr lvl + off) := by
    intro lvl off hl hoff; have ha := sortL1Addr_toNat lvl hl
    have hsum : (sortL1Addr lvl + off).toNat = 0x35201800 + lvl.toNat * 8 + off.toNat := by
      rw [UInt32.toNat_add, ha]; omega
    exact (read32_eq_of_memAgreeOn hsort (by omega) (by omega) (by omega)).symm
  have hinferRead : ∀ s off : UInt32, s.toNat < 16384 → off.toNat ≤ 12 →
      m'.read32 ((0x36000000 : UInt32) + (s <<< 4) + off) =
      m.read32 ((0x36000000 : UInt32) + (s <<< 4) + off) := by
    intro s off hs hoff
    have hsh : (s <<< 4).toNat = s.toNat * 16 := by
      rw [UInt32.toNat_shiftLeft]; have : (4 : UInt32).toNat % 32 = 4 := by decide
      rw [this, Nat.shiftLeft_eq]; omega
    have hbase : ((0x36000000 : UInt32) + (s <<< 4)).toNat = 0x36000000 + s.toNat * 16 := by
      rw [UInt32.toNat_add, hsh]; simp only [UInt32.toNat_ofNat]; omega
    have hsum : ((0x36000000 : UInt32) + (s <<< 4) + off).toNat = 0x36000000 + s.toNat * 16 + off.toNat := by
      rw [UInt32.toNat_add, hbase]; omega
    exact (read32_eq_of_memAgreeOn hinfer (by omega) (by omega) (by omega)).symm
  have hlpBit : ∀ e : UInt32, e.toNat < exprMaxEntries → exprHasLpBit m' e = exprHasLpBit m e := by
    intro e he; unfold exprHasLpBit
    have hLpA : ((0x62000000 : UInt32) + (e >>> 3)).toNat = 0x62000000 + e.toNat / 8 := by
      rw [UInt32.toNat_add, UInt32.toNat_shiftRight]
      have h3 : (3 : UInt32).toNat % 32 = 3 := by decide
      have hb : (0x62000000 : UInt32).toNat = 0x62000000 := rfl
      rw [h3, hb, Nat.shiftRight_eq_div_pow]; unfold exprMaxEntries at he; omega
    rw [hmem _ (by unfold WhnfScratchRegion; rw [hLpA]; unfold exprMaxEntries at he; omega)]
  have hr2CtxEq : ∀ e : UInt32, e.toNat < exprMaxEntries → r2CtxForKey m' g' e = r2CtxForKey m g e := by
    intro e he; unfold r2CtxForKey r2CtxKey
    rw [hg6, hg7, hg11, hexprRead e 28 he (by decide), hexprRead e 20 he (by decide)]
    have h2c : m'.read32 0x2C = m.read32 0x2C := (read32_eq_of_memAgreeOn hcore (by decide) (by decide) (by decide)).symm
    have h30 : m'.read32 0x30 = m.read32 0x30 := (read32_eq_of_memAgreeOn hcore (by decide) (by decide) (by decide)).symm
    have h34 : m'.read32 0x34 = m.read32 0x34 := (read32_eq_of_memAgreeOn hcore (by decide) (by decide) (by decide)).symm
    rw [h2c, h30, h34]
    by_cases h0 : (g 6 == 0) = true
    · simp [h0]
    · simp only [h0]
      by_cases hmf : ((m.read32 (exprAddr e + 28) >>> 1) != 0) = true
      · simp only [hmf, ↓reduceIte]
        by_cases hle : m.read32 (exprAddr e + 28) >>> 1 ≤ g 6
        · simp only [hle, ↓reduceIte]
          have hmfLe : (m.read32 (exprAddr e + 28) >>> 1).toNat ≤ Kernel.lctxMaxEntries :=
            Nat.le_trans (UInt32.le_iff_toNat_le.mp hle) A.lctx_sp_bound
          have hsh : ((m.read32 (exprAddr e + 28) >>> 1) <<< 2).toNat =
              (m.read32 (exprAddr e + 28) >>> 1).toNat * 4 := by
            rw [UInt32.toNat_shiftLeft]; have : (2 : UInt32).toNat % 32 = 2 := by decide
            rw [this, Nat.shiftLeft_eq]; unfold Kernel.lctxMaxEntries at hmfLe; omega
          have hga : ((0x39C00000 : UInt32) + ((m.read32 (exprAddr e + 28) >>> 1) <<< 2)).toNat =
              0x39C00000 + (m.read32 (exprAddr e + 28) >>> 1).toNat * 4 := by
            rw [UInt32.toNat_add, hsh]; have : (0x39C00000 : UInt32).toNat = 0x39C00000 := by decide
            unfold Kernel.lctxMaxEntries at hmfLe; omega
          exact (read32_eq_of_memAgreeOn hlctx (by omega)
            (by unfold Kernel.lctxMaxEntries at hmfLe; omega)
            (by unfold Kernel.lctxMaxEntries at hmfLe; omega)).symm
        · simp [hle]
      · simp [hmf]
  refine {
    mem_size := by rw [hsize]; exact A.mem_size
    lvlValid := A.lvlValid
    denoteLevel := A.denoteLevel
    lvl_cnt_bound := by rw [hg2]; exact A.lvl_cnt_bound
    lvl_valid_lt := fun l hl => by rw [hg2]; exact A.lvl_valid_lt l hl
    lvl_zero_valid := A.lvl_zero_valid
    lvl_zero_eq := A.lvl_zero_eq
    lvl_node_spec := fun l hl => by
      have hlt := Nat.lt_of_lt_of_le (A.lvl_valid_lt l hl) A.lvl_cnt_bound
      have h0 := hlvlRead l 0 hlt (by decide); simp only [UInt32.add_zero] at h0
      have h4 := hlvlRead l 4 hlt (by decide); have h8 := hlvlRead l 8 hlt (by decide)
      dsimp only; rw [h0, h4, h8]; exact A.lvl_node_spec l hl
    lvl_has_param := fun l hl => by
      have hlt := Nat.lt_of_lt_of_le (A.lvl_valid_lt l hl) A.lvl_cnt_bound
      have hA : ((0x37400000 : UInt32) + l).toNat = 0x37400000 + l.toNat := by
        rw [UInt32.toNat_add]; simp only [UInt32.toNat_ofNat]; unfold Kernel.levelMaxEntries at hlt; omega
      rw [hmem _ (by unfold WhnfScratchRegion; rw [hA]; unfold Kernel.levelMaxEntries at hlt; omega)]
      exact A.lvl_has_param l hl
    lvl_ht_mask_le := by rw [hg18]; exact A.lvl_ht_mask_le
    lvl_ht_sound := fun slot hs => by
      rw [hg18] at hs; have hle := Nat.le_trans hs A.lvl_ht_mask_le
      dsimp only; rw [hlvlHtRead slot hle]; exact A.lvl_ht_sound slot hs
    exprValid := A.exprValid
    denoteExpr := A.denoteExpr
    expr_valid_lt := A.expr_valid_lt
    expr_valid_ne0 := A.expr_valid_ne0
    expr_node_spec := fun e he => by
      have hlt := A.expr_valid_lt e he; have hns := A.expr_node_spec e he
      have h0 := hexprRead e 0 hlt (by decide); simp only [UInt32.add_zero] at h0
      have h4 := hexprRead e 4 hlt (by decide); have h8 := hexprRead e 8 hlt (by decide)
      have h12 := hexprRead e 12 hlt (by decide); have h16 := hexprRead e 16 hlt (by decide)
      dsimp only; rw [h0, h4, h8, h12, h16]
      cases hden : A.denoteExpr e <;> simp only [hden] at hns ⊢
      · exact hns
      · exact hns
      · exact hns
      · rename_i nm ls
        refine ⟨hns.1, hns.2.1, hns.2.2.1, ?_⟩
        rcases hns.2.2.2 with h0len | ⟨hbLo, hbHi, hmap⟩
        · exact Or.inl h0len
        · right; refine ⟨hbLo, hbHi, ?_⟩
          rw [(readU32ListFrom_eq_of_memAgreeOn hcore 0 _ hbLo (by omega) (by omega)).symm]; exact hmap
      · exact hns
      · exact hns
      · exact hns
      · exact hns
      · exact hns
      · exact hns
      · exact hns
      · exact hns
    expr_lbr_sound := fun e he => by rw [hexprRead e 24 (A.expr_valid_lt e he) (by decide)]; exact A.expr_lbr_sound e he
    expr_fvar_sound := fun e he => by rw [hexprRead e 28 (A.expr_valid_lt e he) (by decide)]; exact A.expr_fvar_sound e he
    expr_lp_sound := fun e he => by rw [hlpBit e (A.expr_valid_lt e he)]; exact A.expr_lp_sound e he
    lctx_sp_bound := by rw [hg6]; exact A.lctx_sp_bound
    lctx_sound := fun id hne hid => by rw [hg6] at hid; rw [hlctxRead id hid]; exact A.lctx_sound id hne hid
    decl_cnt_bound := by rw [hg5]; exact A.decl_cnt_bound
    env_mask_bound := by rw [hg40]; exact A.env_mask_bound
    env_ht_sound := fun slot hs => by
      rw [hg40] at hs; have hle := Nat.le_trans hs A.env_mask_bound
      dsimp only; rw [henvHtRead slot hle]; intro hne
      obtain ⟨hdlt, d, hfind, hnm, hlpLen, hlpEq, htyV, htyD⟩ := A.env_ht_sound slot hs hne
      refine ⟨hdlt, d, by rw [hdeclRead _ 4 hdlt (by decide)]; exact hfind,
        by rw [hdeclRead _ 4 hdlt (by decide)]; exact hnm,
        by rw [hdeclRead _ 12 hdlt (by decide)]; exact hlpLen, ?_,
        by rw [hdeclRead _ 16 hdlt (by decide)]; exact htyV,
        by rw [hdeclRead _ 16 hdlt (by decide)]; exact htyD⟩
      rw [hdeclRead _ 8 hdlt (by decide)]
      rcases hlpEq with h0 | ⟨hloB, hhiB, hlist⟩
      · exact Or.inl h0
      · right; refine ⟨hloB, hhiB, ?_⟩
        rw [(readU32ListFrom_eq_of_memAgreeOn hcore 0 _ hloB (by omega) (by omega)).symm]; exact hlist
    env_ht_complete := fun name hname => by
      obtain ⟨h1, h2⟩ := A.env_ht_complete name hname
      refine ⟨by rw [hg5]; exact h1, fun d hfind => ?_⟩
      obtain ⟨k, hk, hdidNe, hdidNm, hprev⟩ := h2 d hfind
      have hstartLe : (chkNameHash m name &&& g 40).toNat ≤ (g 40).toNat := by
        simpa [UInt32.toNat_and] using Nat.and_le_right (n := (chkNameHash m name).toNat) (m := (g 40).toNat)
      have hprobeLe : ∀ t : Nat, (probeSlot (chkNameHash m name &&& g 40) (g 40) t).toNat ≤ 0x1FFFFF :=
        fun t => Nat.le_trans (probeSlot_le _ _ hstartLe t) A.env_mask_bound
      have hhtEq : ∀ t : Nat,
          m'.read32 (envHtAddr (probeSlot (chkNameHash m name &&& g 40) (g 40) t)) =
          m.read32 (envHtAddr (probeSlot (chkNameHash m name &&& g 40) (g 40) t)) :=
        fun t => henvHtRead _ (hprobeLe t)
      have hdidLt : (m.read32 (envHtAddr (probeSlot (chkNameHash m name &&& g 40) (g 40) k))).toNat < declMaxEntries :=
        (A.env_ht_sound _ (probeSlot_le _ _ hstartLe k) hdidNe).1
      dsimp only; rw [hnameHashEq name hname, hg40]
      refine ⟨k, hk, by rw [hhtEq k]; exact hdidNe, ?_, fun j hj => by rw [hhtEq j]; exact hprev j hj⟩
      rw [hhtEq k, hdeclRead _ 4 hdidLt (by decide)]; exact hdidNm
    sort_l1_sound := fun lvl hl hlv => by
      have h0 := hsortRead lvl 0 hl (by decide); simp only [UInt32.add_zero] at h0
      have h4 := hsortRead lvl 4 hl (by decide)
      dsimp only; rw [h0, h4, hg14]; exact A.sort_l1_sound lvl hl hlv
    infer_cache_sound := fun s hs => by
      have h0 := hinferRead s 0 hs (by decide); simp only [UInt32.add_zero] at h0
      have h4 := hinferRead s 4 hs (by decide); have h8 := hinferRead s 8 hs (by decide)
      have h12 := hinferRead s 12 hs (by decide)
      dsimp only
      intro heV hep hlk hflag hty0
      rw [h0] at heV
      have hep' : cacheEpochValid g (m.read32 ((0x36000000 : UInt32) + (s <<< 4) + 12)) = true := by
        unfold cacheEpochValid at hep ⊢; rw [hg11, hg12, h12] at hep; exact hep
      have hlk' : m.read32 ((0x36000000 : UInt32) + (s <<< 4) + 4) =
          r2CtxForKey m g (m.read32 ((0x36000000 : UInt32) + (s <<< 4))) := by
        rw [h4, h0, hr2CtxEq _ (A.expr_valid_lt _ heV)] at hlk; exact hlk
      have hflag' : toInt32 (m.read32 ((0x36000000 : UInt32) + (s <<< 4) + 8)) ≥ 0 ∨ g 41 ≠ 0 := by
        rw [h8, hg41] at hflag; exact hflag
      rw [h8] at hty0; rw [h0, h8]
      exact A.infer_cache_sound s hs heV hep' hlk' hflag' hty0
  }

-- =============================================================================
-- 2. 2-Way Set-Associative WHNF Cache Invariant (`WhnfCacheValid`)
-- =============================================================================

/-- Byte address of `(set, way)` in the 2-way WHNF cache at `0x35000000`. -/
def whnfSlotAddr (setIdx : UInt32) (way : Nat) : UInt32 :=
  (0x35000000 : UInt32) + (setIdx <<< 5) + UInt32.ofNat (way * 16)

theorem whnfSlotAddr_toNat {s : UInt32} {w : Nat} (hs : s.toNat < 8192) (hw : w < 2) :
    (whnfSlotAddr s w).toNat = 0x35000000 + s.toNat * 32 + w * 16 := by
  unfold whnfSlotAddr
  have hsh : (s <<< 5).toNat = s.toNat * 32 := by
    rw [UInt32.toNat_shiftLeft]; have : (5 : UInt32).toNat % 32 = 5 := by decide
    rw [this, Nat.shiftLeft_eq]; omega
  have h1 : ((0x35000000 : UInt32) + (s <<< 5)).toNat = 0x35000000 + s.toNat * 32 := by
    rw [UInt32.toNat_add, hsh]
    have hb : (0x35000000 : UInt32).toNat = 0x35000000 := by decide
    rw [hb]; omega
  have hw16 : (UInt32.ofNat (w * 16)).toNat = w * 16 := by
    match w, hw with
    | 0, _ => decide
    | 1, _ => decide
  rw [UInt32.toNat_add, h1, hw16]; omega

/-- Soundness invariant for the 2-way WHNF cache (`0x35000000..0x35040000`):
    every valid-epoch slot `(e, res, ep, ctx)` with `A.exprValid e` and matching
    context key `ctx = r2CtxForKey m g e` stores a valid result `res` definitionally
    equal to `e` in `Spec.IsDefEq env lctx`! -/
def WhnfCacheValid {m g env lctx} (A : ArenaValid m g env lctx) : Prop :=
  ∀ (setIdx : UInt32) (way : Nat),
    setIdx.toNat < 8192 → way < 2 →
    let addr := whnfSlotAddr setIdx way
    let e   := m.read32 addr
    let res := m.read32 (addr + 4)
    let ep  := m.read32 (addr + 8)
    let ctx := m.read32 (addr + 12)
    A.exprValid e →
    ctx = r2CtxForKey m g e →
    cacheEpochValid g ep = true →
    A.exprValid res ∧ Spec.IsDefEq env lctx (A.denoteExpr e) (A.denoteExpr res)

-- =============================================================================
-- 3. `WasmTriple`s for Real Bytecode Helpers (`$stat_inc`, `$cache_epoch_valid`,
--    `$cache_epoch_for`, `$r2_spa_push`, `$r2_rebuild_app`)
-- =============================================================================

/-- `WasmTriple` for real `$stat_inc` (func 5) modifying only `[addr, addr + 4)`. -/
theorem stat_inc_triple (envM : ModuleEnv) (addr : UInt32) (g : Nat → UInt32) (m : ByteMem)
    (hbd : addr.toNat + 4 ≤ m.sizeBytes) (hnoWrap : addr.toNat + 4 ≤ 2 ^ 32) :
    WasmTriple envM
      (fun st => st = ⟨initLocals [addr], g, m, []⟩)
      [.localGet 0, .localGet 0, .i32Load 2 0, .i32Const 1, .i32Add, .i32Store 2 0]
      (FuncPost (fun st' =>
        st'.stack = [] ∧ st'.globals = g ∧
        st'.mem.sizeBytes = m.sizeBytes ∧
        (∀ x : UInt32, x.toNat < addr.toNat ∨ addr.toNat + 4 ≤ x.toNat →
          st'.mem.read8 x = m.read8 x))) := by
  rintro _ rfl
  unfold FuncPost
  wasm_vcg
  exact ⟨‹_›, fun x hx => ByteMem.read8_store32_disjoint ‹_› hnoWrap hx⟩

/-- `WasmTriple` for real `$cache_epoch_valid` (func 13): zero writes. -/
theorem cache_epoch_valid_triple (envM : ModuleEnv) (ep : UInt32) (g : Nat → UInt32) (m : ByteMem) :
    WasmTriple envM
      (fun st => st = ⟨initLocals [ep], g, m, []⟩)
      [.localGet 0, .globalGet 11, .i32Const 1, .i32Shl, .i32Eq,
       .localGet 0, .globalGet 12, .i32Const 1, .i32Shl, .i32Const 1, .i32Or, .i32Eq,
       .i32Or]
      (FuncPost (fun st' =>
        st'.stack = [boolToU32 (cacheEpochValid g ep)] ∧ st'.globals = g ∧ st'.mem = m)) := by
  rintro _ rfl
  unfold FuncPost cacheEpochValid
  wasm_vcg

/-- `WasmTriple` for real `$cache_epoch_for` (func 12): zero writes. -/
theorem cache_epoch_for_triple (envM : ModuleEnv) (a b : UInt32) (g : Nat → UInt32) (m : ByteMem) :
    WasmTriple envM
      (fun st => st = ⟨initLocals [a, b], g, m, []⟩)
      [.globalGet 13, .localSet 2,
       .localGet 0, .localGet 2, .i32LtU,
       .localGet 1, .localGet 2, .i32LtU, .i32And,
       .ifElse .empty [.globalGet 11, .i32Const 1, .i32Shl, .ret] [],
       .globalGet 12, .i32Const 1, .i32Shl, .i32Const 1, .i32Or]
      (FuncPost (fun st' =>
        st'.stack = [cacheEpochFor g a b] ∧ st'.globals = g ∧ st'.mem = m)) := by
  rintro _ rfl
  unfold FuncPost cacheEpochFor
  wasm_vcg
  · rename_i ht
    have h1 : (1 : UInt32) &&& 31 = 1 := by decide
    have hlt : decide (a < g 13) = true ∧ decide (b < g 13) = true := by
      cases hA : decide (a < g 13) <;> cases hB : decide (b < g 13) <;> simp_all
    rw [h1, hlt.1, hlt.2]; rfl
  · rename_i hf
    have h1 : (1 : UInt32) &&& 31 = 1 := by decide
    have hlt : (decide (a < g 13) && decide (b < g 13)) = false := by
      cases hA : decide (a < g 13) <;> cases hB : decide (b < g 13) <;> simp_all
    rw [h1, hlt]; rfl

/-- `WasmTriple` for real `$r2_spa_push` (func 149, `spec_149`) when Work Stack A has room
    (`0x3A000000 ≤ g 9 < 0x3AFFFFF0`): writes `v` at `g 9`, increments `g 9` by 4, returns `[1]`. -/
theorem r2_spa_push_triple (envM : ModuleEnv) (v : UInt32) (g : Nat → UInt32) (m : ByteMem)
    (hlo : 0x3A000000 ≤ (g 9).toNat) (hhi : (g 9).toNat < 0x3AFFFFF0)
    (hsz : Kernel.memSizeBytes ≤ m.sizeBytes) :
    WasmTriple envM
      (fun st => st = ⟨initLocals [v], g, m, []⟩)
      r2SpaPushInstrs
      (FuncPost (fun st' =>
        st'.stack = [1] ∧
        st'.globals = setAt g 9 (g 9 + 4) ∧
        st'.mem.sizeBytes = m.sizeBytes ∧
        st'.mem.read32 (g 9) = v ∧
        (∀ x : UInt32, x.toNat < (g 9).toNat ∨ (g 9).toNat + 4 ≤ x.toNat →
          st'.mem.read8 x = m.read8 x))) := by
  rintro _ rfl
  have hlt : ¬ ((0x3AFFFFF0 : UInt32) ≤ g 9) := by
    intro hle; have h1 : (0x3AFFFFF0 : UInt32).toNat = 0x3AFFFFF0 := by decide
    have := UInt32.le_iff_toNat_le.mp hle; omega
  have hbd : (g 9).toNat + 4 ≤ m.sizeBytes := by unfold Kernel.memSizeBytes at hsz; omega
  unfold r2SpaPushInstrs FuncPost
  wasm_vcg
  · rename_i hge; exact absurd (of_decide_eq_true hge) hlt
  · exact ⟨‹_›, ByteMem.read32_store32_same ‹_› (by omega),
      fun x hx => ByteMem.read8_store32_disjoint ‹_› (by omega) hx⟩

/-- `WasmTriple` for real `$r2_rebuild_app` (func 152, `spec_152`) when Work Stack A is
    back at `base_sp` (`g 9 ≤ base_sp`): returns `[cur]` in 1 iteration with zero writes! -/
theorem r2_rebuild_app_empty_triple (envM : ModuleEnv) (cur baseSp : UInt32)
    (g : Nat → UInt32) (m : ByteMem) (hle : g 9 ≤ baseSp) :
    WasmTriple envM
      (fun st => st = ⟨initLocals [cur, baseSp], g, m, []⟩)
      r2RebuildAppInstrs
      (FuncPost (fun st' => st'.stack = [cur] ∧ st'.globals = g ∧ st'.mem = m)) := by
  rintro _ rfl
  unfold r2RebuildAppInstrs FuncPost
  apply wp_block
  refine wp_loop (fun s => s = ⟨initLocals [cur, baseSp], g, m, []⟩) (fun _ => 0) rfl ?_
  rintro _ _ ⟨rfl, _⟩
  apply wp_globalGet; wasm_norm
  apply wp_localGet; wasm_norm
  apply wp_i32LeU; wasm_norm
  apply wp_brIf
  · intro _; apply wp_localGet; wasm_norm; apply wp_nil; exact ⟨Or.inl rfl, rfl, rfl, rfl⟩
  · intro hf
    have ht : decide (g 9 ≤ baseSp) = true := decide_eq_true hle
    simp [boolToU32_ne_zero, ht] at hf

-- =============================================================================
-- 4. `$r2_whnf_cache_store` (func 171) — `WhnfCacheValid` Preservation
-- =============================================================================

/-- Writing 4 words `[e, res, ep, ctx]` via `store32` to `whnfSlotAddr s w` preserves
    `WhnfCacheRegion` disjointness and `WhnfCacheValid` when `(e, res)` is sound! -/
theorem whnfCache_write_slot_preserves {m m1 m2 m3 m4 : ByteMem} {g : Nat → UInt32} {env lctx}
    (A : ArenaValid m g env lctx)
    (hWC : WhnfCacheValid A)
    {s : UInt32} {w : Nat} (hs : s.toNat < 8192) (hw : w < 2)
    {e res ep ctx : UInt32}
    (h1 : m.store32 (whnfSlotAddr s w) e = some m1)
    (h2 : m1.store32 (whnfSlotAddr s w + 4) res = some m2)
    (h3 : m2.store32 (whnfSlotAddr s w + 8) ep = some m3)
    (h4 : m3.store32 (whnfSlotAddr s w + 12) ctx = some m4)
    (hsz1 : m1.sizeBytes = m.sizeBytes) (hsz2 : m2.sizeBytes = m1.sizeBytes)
    (hsz3 : m3.sizeBytes = m2.sizeBytes) (hsz4 : m4.sizeBytes = m3.sizeBytes)
    (hSound : A.exprValid e → ctx = r2CtxForKey m g e → cacheEpochValid g ep = true →
      A.exprValid res ∧ Spec.IsDefEq env lctx (A.denoteExpr e) (A.denoteExpr res)) :
    m4.sizeBytes = m.sizeBytes ∧
    (∀ x : UInt32, ¬ WhnfCacheRegion x.toNat → m4.read8 x = m.read8 x) ∧
    (∀ (A' : ArenaValid m4 g env lctx),
      A'.exprValid = A.exprValid → A'.denoteExpr = A.denoteExpr → WhnfCacheValid A') := by
  have hdst : (whnfSlotAddr s w).toNat = 0x35000000 + s.toNat * 32 + w * 16 := whnfSlotAddr_toNat hs hw
  have h4a : (whnfSlotAddr s w + 4).toNat = (whnfSlotAddr s w).toNat + 4 := by
    rw [UInt32.toNat_add]
    have hc : (4 : UInt32).toNat = 4 := rfl
    rw [hc]; omega
  have h8a : (whnfSlotAddr s w + 8).toNat = (whnfSlotAddr s w).toNat + 8 := by
    rw [UInt32.toNat_add]
    have hc : (8 : UInt32).toNat = 8 := rfl
    rw [hc]; omega
  have h12a : (whnfSlotAddr s w + 12).toNat = (whnfSlotAddr s w).toNat + 12 := by
    rw [UInt32.toNat_add]
    have hc : (12 : UInt32).toNat = 12 := rfl
    rw [hc]; omega
  have hdisj : ∀ x : UInt32, ¬ WhnfCacheRegion x.toNat → m4.read8 x = m.read8 x := by
    intro x hx; unfold WhnfCacheRegion at hx
    rw [ByteMem.read8_store32_disjoint h4 (by omega) (by omega),
        ByteMem.read8_store32_disjoint h3 (by omega) (by omega),
        ByteMem.read8_store32_disjoint h2 (by omega) (by omega),
        ByteMem.read8_store32_disjoint h1 (by omega) (by omega)]
  refine ⟨by omega, hdisj, fun A' heV heD => ?_⟩
  intro s' w' hs' hw'; dsimp only
  have hdst' : (whnfSlotAddr s' w').toNat = 0x35000000 + s'.toNat * 32 + w' * 16 :=
    whnfSlotAddr_toNat hs' hw'
  have hctxEq : ∀ x, A.exprValid x → r2CtxForKey m4 g x = r2CtxForKey m g x := fun x hx =>
    r2CtxForKey_eq_of_memAgreeOn (A.expr_valid_lt x hx) A.lctx_sp_bound
      (fun a ha1 ha2 => (hdisj a (by unfold WhnfCacheRegion; omega)).symm)
      (fun a ha1 ha2 => (hdisj a (by unfold WhnfCacheRegion; omega)).symm)
  by_cases hsame : s' = s ∧ w' = w
  · rcases hsame with ⟨hsEq, hwEq⟩
    rw [hsEq, hwEq]
    have hr0 : m4.read32 (whnfSlotAddr s w) = e := by
      rw [ByteMem.read32_store32_disjoint h4 (by omega) (by omega) (by omega),
          ByteMem.read32_store32_disjoint h3 (by omega) (by omega) (by omega),
          ByteMem.read32_store32_disjoint h2 (by omega) (by omega) (by omega),
          ByteMem.read32_store32_same h1 (by omega)]
    have hr4 : m4.read32 (whnfSlotAddr s w + 4) = res := by
      rw [ByteMem.read32_store32_disjoint h4 (by omega) (by omega) (by omega),
          ByteMem.read32_store32_disjoint h3 (by omega) (by omega) (by omega),
          ByteMem.read32_store32_same h2 (by omega)]
    have hr8 : m4.read32 (whnfSlotAddr s w + 8) = ep := by
      rw [ByteMem.read32_store32_disjoint h4 (by omega) (by omega) (by omega),
          ByteMem.read32_store32_same h3 (by omega)]
    have hr12 : m4.read32 (whnfSlotAddr s w + 12) = ctx :=
      ByteMem.read32_store32_same h4 (by omega)
    rw [hr0, hr4, hr8, hr12, heV, heD]
    intro heV0 hctx0 hep0
    rw [hctxEq e heV0] at hctx0
    exact hSound heV0 hctx0 hep0
  · have hsep : (whnfSlotAddr s' w').toNat + 16 ≤ (whnfSlotAddr s w).toNat ∨
        (whnfSlotAddr s w).toNat + 16 ≤ (whnfSlotAddr s' w').toNat := by
      by_cases hsEq : s' = s
      · subst hsEq; have : w' ≠ w := fun h => hsame ⟨rfl, h⟩; omega
      · have : s'.toNat ≠ s.toNat := fun h => hsEq (UInt32.toNat_inj.mp h); omega
    have hrOther : ∀ off : UInt32, off.toNat ≤ 12 →
        m4.read32 (whnfSlotAddr s' w' + off) = m.read32 (whnfSlotAddr s' w' + off) := by
      intro off hoff
      have ho : (whnfSlotAddr s' w' + off).toNat = (whnfSlotAddr s' w').toNat + off.toNat := by
        rw [UInt32.toNat_add]; omega
      rw [ByteMem.read32_store32_disjoint h4 (by omega) (by omega) (by omega),
          ByteMem.read32_store32_disjoint h3 (by omega) (by omega) (by omega),
          ByteMem.read32_store32_disjoint h2 (by omega) (by omega) (by omega),
          ByteMem.read32_store32_disjoint h1 (by omega) (by omega) (by omega)]
    have h0' := hrOther 0 (by decide); simp only [UInt32.add_zero] at h0'
    have h4' := hrOther 4 (by decide); have h8' := hrOther 8 (by decide); have h12' := hrOther 12 (by decide)
    rw [h0', h4', h8', h12', heV, heD]
    intro heV0 hctx0 hep0
    rw [hctxEq _ heV0] at hctx0
    exact hWC s' w' hs' hw' heV0 hctx0 hep0

end Proofs.WhnfDefEqSound
