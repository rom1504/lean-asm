import Wasm.Hoare
import Wasm.VCG
import Generated.AllKernelBytes
import Generated.Decoded.DefEqCache
import Proofs.VerticalF3Split.CoreContracts
import Proofs.WhnfDefEqSound.WhnfBeta
import Proofs.WhnfDefEqSound.DefEqStruct
import Proofs.WhnfDefEqSound.RealDefEqCore

/-!
  `Proofs.WhnfDefEqSound.DefEqCached` — Wave 25 Track 2 (`E2`):
  Real Wasm32 Bytecode Soundness of **`$r2_is_def_eq_cached`** (`spec_205`, 506 bytes),
  **`$is_def_eq`** (`spec_203`), and **`$is_def_eq_types`** (`spec_204`) directly on
  `Generated.Decoded.body_r2_is_def_eq_cached` and `Generated.All.allKernelEnv`.
  All synthetic bytecode stubs removed.
-/

namespace Proofs.WhnfDefEqSound

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated.All Generated.Vertical Generated.Decoded
open Proofs.VerticalCore Proofs.VerticalLeaf Proofs.DeclAlloc Proofs.VerticalF2 Proofs.SubstRec Proofs.VerticalF3
-- 1. `ArenaValid` Preservation Across `[56, 60)` Budget Guard & `g 37` Depth
/-- All non-empty `Const` and `env_ht` level-list slices lie above the `0x38` speculative budget word (`[56, 60)`). -/
def Budget56Disjoint {m : ByteMem} {g : Nat → UInt32} {env : VEnv} {lctx : VLctx} (A : ArenaValid m g env lctx) : Prop :=
  (∀ e, A.exprValid e → m.read32 (exprAddr e) = 3 → m.read32 (exprAddr e + 12) ≠ 0 → 60 ≤ (m.read32 (exprAddr e + 8)).toNat) ∧
  (∀ s, s.toNat ≤ (g 40).toNat → m.read32 (envHtAddr s) ≠ 0 → m.read32 (declAddr (m.read32 (envHtAddr s)) + 12) ≠ 0 →
    60 ≤ (m.read32 (declAddr (m.read32 (envHtAddr s)) + 8)).toNat)
/-- Writing `[56, 60)` (`0x38` speculative budget) or updating `g 37` (`r2_defeq_depth`)
    preserves `ArenaValid` with **identical** `exprValid`, `denoteExpr`, `lvlValid`, `denoteLevel`. -/
def ArenaValid.of_budget56_g37_mod {m m' : ByteMem} {g g' : Nat → UInt32} {envV lctx}
    (A : ArenaValid m g envV lctx) (hB56 : Budget56Disjoint A) (hsize : m'.sizeBytes = m.sizeBytes)
    (hmem : ∀ x : UInt32, ¬ (56 ≤ x.toNat ∧ x.toNat < 60) → m'.read8 x = m.read8 x)
    (hglob : ∀ i : Nat, i ≠ 37 → g' i = g i) : ArenaValid m' g' envV lctx := by
  have hg2 := hglob 2 (by decide); have hg5 := hglob 5 (by decide); have hg6 := hglob 6 (by decide); have hg7 := hglob 7 (by decide)
  have hg11 := hglob 11 (by decide); have hg12 := hglob 12 (by decide); have hg14 := hglob 14 (by decide)
  have hg18 := hglob 18 (by decide); have hg40 := hglob 40 (by decide); have hg41 := hglob 41 (by decide)
  have hhi : memAgreeOn m m' 0x3C 0x36000000 := fun a h1 h2 => (hmem a (by omega)).symm
  have hr32 : ∀ a : UInt32, a.toNat + 4 ≤ 2 ^ 32 → (a.toNat + 4 ≤ 56 ∨ 60 ≤ a.toNat) → m'.read32 a = m.read32 a := fun a hnw hdj => by
    unfold ByteMem.read32; rw [hmem a (by omega), hmem (a + 1) (by rw [UInt32.toNat_add]; have : (1 : UInt32).toNat = 1 := rfl; omega), hmem (a + 2) (by rw [UInt32.toNat_add]; have : (2 : UInt32).toNat = 2 := rfl; omega), hmem (a + 3) (by rw [UInt32.toNat_add]; have : (3 : UInt32).toNat = 3 := rfl; omega)]
  have hlvlR : ∀ l off : UInt32, l.toNat < Kernel.levelMaxEntries → off.toNat ≤ 12 → m'.read32 (levelAddr l + off) = m.read32 (levelAddr l + off) := fun l off hl hoff => by
    have ha := levelAddr_toNat l hl; have hs : (levelAddr l + off).toNat = 0x05000000 + l.toNat * 16 + off.toNat := by rw [UInt32.toNat_add, ha]; unfold Kernel.levelMaxEntries at hl; omega
    exact hr32 _ (by unfold Kernel.levelMaxEntries at hl; omega) (Or.inr (by omega))
  have hlvlHtR : ∀ s : UInt32, s.toNat ≤ 0x1FFFFF → m'.read32 (lvlHtAddr s) = m.read32 (lvlHtAddr s) := fun s hs => by have := lvlHtAddr_toNat s hs; exact hr32 _ (by omega) (Or.inr (by omega))
  have hexprR : ∀ e off : UInt32, e.toNat < exprMaxEntries → off.toNat ≤ 28 → m'.read32 (exprAddr e + off) = m.read32 (exprAddr e + off) := fun e off he hoff => by
    have ha := exprAddr_toNat e he; have hs : (exprAddr e + off).toNat = 0x06800000 + e.toNat * 32 + off.toNat := by rw [UInt32.toNat_add, ha]; unfold exprMaxEntries at he; omega
    exact hr32 _ (by unfold exprMaxEntries at he; omega) (Or.inr (by omega))
  have hlctxR : ∀ id : UInt32, id ≤ g 6 → m'.read32 (lctxAddr id) = m.read32 (lctxAddr id) := fun id hid => by
    have hle := Nat.le_trans (UInt32.le_iff_toNat_le.mp hid) A.lctx_sp_bound; have := lctxAddr_toNat id (by unfold Kernel.lctxMaxEntries at hle ⊢; omega); exact hr32 _ (by unfold Kernel.lctxMaxEntries at hle; omega) (Or.inr (by omega))
  have hdeclR : ∀ d off : UInt32, d.toNat < declMaxEntries → off.toNat ≤ 28 → m'.read32 (declAddr d + off) = m.read32 (declAddr d + off) := fun d off hd hoff => by
    have ha := declAddr_toNat d hd; have hs : (declAddr d + off).toNat = 0x32800000 + d.toNat * 64 + off.toNat := by rw [UInt32.toNat_add, ha]; unfold declMaxEntries at hd; omega
    exact hr32 _ (by unfold declMaxEntries at hd; omega) (Or.inr (by omega))
  have henvHtR : ∀ s : UInt32, s.toNat ≤ 0x1FFFFF → m'.read32 (envHtAddr s) = m.read32 (envHtAddr s) := fun s hs => by have := envHtAddr_toNat s hs; exact hr32 _ (by omega) (Or.inr (by omega))
  have hnhE : ∀ nm : UInt32, nm.toNat < 2097151 → chkNameHash m' nm = chkNameHash m nm := fun nm hnm => by
    unfold chkNameHash; have hsh : (nm <<< 4).toNat = nm.toNat * 16 := by rw [UInt32.toNat_shiftLeft]; simp [Nat.shiftLeft_eq]; omega
    have ha : ((0x0200000C : UInt32) + (nm <<< 4)).toNat = 0x0200000C + nm.toNat * 16 := by rw [UInt32.toNat_add, hsh]; have hb : (0x0200000C : UInt32).toNat = 0x0200000C := rfl; rw [hb]; omega
    rw [hr32 _ (by omega) (Or.inr (by omega))]
  have hsortR : ∀ lvl off : UInt32, lvl.toNat < 256 → off.toNat ≤ 4 → m'.read32 (sortL1Addr lvl + off) = m.read32 (sortL1Addr lvl + off) := fun lvl off hl hoff => by
    have ha := sortL1Addr_toNat lvl hl; have hs : (sortL1Addr lvl + off).toNat = 0x35201800 + lvl.toNat * 8 + off.toNat := by rw [UInt32.toNat_add, ha]; omega
    exact hr32 _ (by omega) (Or.inr (by omega))
  have hinferR : ∀ s off : UInt32, s.toNat < 16384 → off.toNat ≤ 12 → m'.read32 ((0x36000000 : UInt32) + (s <<< 4) + off) = m.read32 ((0x36000000 : UInt32) + (s <<< 4) + off) := fun s off hs hoff => by
    have hsh : (s <<< 4).toNat = s.toNat * 16 := by rw [UInt32.toNat_shiftLeft]; simp [Nat.shiftLeft_eq]; omega
    have hbase : ((0x36000000 : UInt32) + (s <<< 4)).toNat = 0x36000000 + s.toNat * 16 := by rw [UInt32.toNat_add, hsh]; have : (0x36000000 : UInt32).toNat = 0x36000000 := rfl; omega
    have hsum : ((0x36000000 : UInt32) + (s <<< 4) + off).toNat = 0x36000000 + s.toNat * 16 + off.toNat := by rw [UInt32.toNat_add, hbase]; omega
    exact hr32 _ (by omega) (Or.inr (by omega))
  have hlpBit : ∀ e : UInt32, e.toNat < exprMaxEntries → exprHasLpBit m' e = exprHasLpBit m e := fun e he => by
    unfold exprHasLpBit; have hLpA : ((0x62000000 : UInt32) + (e >>> 3)).toNat = 0x62000000 + e.toNat / 8 := by rw [UInt32.toNat_add, UInt32.toNat_shiftRight, show (3 : UInt32).toNat % 32 = 3 by decide, show (0x62000000 : UInt32).toNat = 0x62000000 from rfl, Nat.shiftRight_eq_div_pow]; unfold exprMaxEntries at he; omega
    rw [hmem _ (by rw [hLpA]; unfold exprMaxEntries at he; omega)]
  have hr2CtxEq : ∀ e : UInt32, e.toNat < exprMaxEntries → r2CtxForKey m' g' e = r2CtxForKey m g e := fun e he => by
    unfold r2CtxForKey r2CtxKey; rw [hg6, hg7, hg11, hexprR e 28 he (by decide), hexprR e 20 he (by decide), hr32 0x2C (by decide) (Or.inl (by decide)), hr32 0x30 (by decide) (Or.inl (by decide)), hr32 0x34 (by decide) (Or.inl (by decide))]
    by_cases h0 : (g 6 == 0) = true
    · simp [h0]
    · simp only [h0]; by_cases hmf : ((m.read32 (exprAddr e + 28) >>> 1) != 0) = true
      · simp only [hmf, ↓reduceIte]; by_cases hle : m.read32 (exprAddr e + 28) >>> 1 ≤ g 6
        · simp only [hle, ↓reduceIte]; have hmfLe := Nat.le_trans (UInt32.le_iff_toNat_le.mp hle) A.lctx_sp_bound
          have hsh : ((m.read32 (exprAddr e + 28) >>> 1) <<< 2).toNat = (m.read32 (exprAddr e + 28) >>> 1).toNat * 4 := by rw [UInt32.toNat_shiftLeft, show (2 : UInt32).toNat % 32 = 2 by decide, Nat.shiftLeft_eq]; unfold Kernel.lctxMaxEntries at hmfLe; omega
          have hga : ((0x39C00000 : UInt32) + ((m.read32 (exprAddr e + 28) >>> 1) <<< 2)).toNat = 0x39C00000 + (m.read32 (exprAddr e + 28) >>> 1).toNat * 4 := by rw [UInt32.toNat_add, hsh]; have hb : (0x39C00000 : UInt32).toNat = 0x39C00000 := rfl; rw [hb]; unfold Kernel.lctxMaxEntries at hmfLe; omega
          exact hr32 _ (by unfold Kernel.lctxMaxEntries at hmfLe; omega) (Or.inr (by omega))
        · simp [hle]
      · simp [hmf]
  refine {
    mem_size := by rw [hsize]; exact A.mem_size, lvlValid := A.lvlValid, denoteLevel := A.denoteLevel,
    lvl_cnt_bound := by rw [hg2]; exact A.lvl_cnt_bound, lvl_valid_lt := fun l hl => by rw [hg2]; exact A.lvl_valid_lt l hl,
    lvl_zero_valid := A.lvl_zero_valid, lvl_zero_eq := A.lvl_zero_eq,
    lvl_node_spec := fun l hl => by have hlt := Nat.lt_of_lt_of_le (A.lvl_valid_lt l hl) A.lvl_cnt_bound; have h0 := hlvlR l 0 hlt (by decide); simp only [UInt32.add_zero] at h0; dsimp only; rw [h0, hlvlR l 4 hlt (by decide), hlvlR l 8 hlt (by decide)]; exact A.lvl_node_spec l hl,
    lvl_has_param := fun l hl => by have hlt := Nat.lt_of_lt_of_le (A.lvl_valid_lt l hl) A.lvl_cnt_bound; have hb : (0x37400000 : UInt32).toNat = 0x37400000 := rfl; have hA : ((0x37400000 : UInt32) + l).toNat = 0x37400000 + l.toNat := (by rw [UInt32.toNat_add, hb]; unfold Kernel.levelMaxEntries at hlt; omega); rw [hmem _ (by rw [hA]; unfold Kernel.levelMaxEntries at hlt; omega)]; exact A.lvl_has_param l hl,
    lvl_ht_mask_le := by rw [hg18]; exact A.lvl_ht_mask_le, lvl_ht_sound := fun s hs => by rw [hg18] at hs; dsimp only; rw [hlvlHtR s (Nat.le_trans hs A.lvl_ht_mask_le)]; exact A.lvl_ht_sound s hs,
    exprValid := A.exprValid, denoteExpr := A.denoteExpr, expr_valid_lt := A.expr_valid_lt, expr_valid_ne0 := A.expr_valid_ne0,
    expr_node_spec := fun e he => by
      have hlt := A.expr_valid_lt e he; have hns := A.expr_node_spec e he; have h0 := hexprR e 0 hlt (by decide); simp only [UInt32.add_zero] at h0
      dsimp only; rw [h0, hexprR e 4 hlt (by decide), hexprR e 8 hlt (by decide), hexprR e 12 hlt (by decide), hexprR e 16 hlt (by decide)]
      cases hden : A.denoteExpr e <;> simp only [hden] at hns ⊢
      all_goals first | exact hns | exact ⟨hns.1, hns.2.1, hns.2.2.1, if hc0 : (m.read32 (exprAddr e + 12)).toNat = 0 then Or.inl hc0 else
        hns.2.2.2.imp id (fun h => let ⟨hbLo, hbHi, hmap⟩ := h; ⟨hbLo, hbHi, by rw [(readU32ListFrom_eq_of_memAgreeOn hhi 0 _ (hB56.1 e he hns.1 (fun hz => hc0 (by rw [hz]; rfl))) hbHi (by decide)).symm]; exact hmap⟩)⟩,
    expr_lbr_sound := fun e he => by rw [hexprR e 24 (A.expr_valid_lt e he) (by decide)]; exact A.expr_lbr_sound e he,
    expr_fvar_sound := fun e he => by rw [hexprR e 28 (A.expr_valid_lt e he) (by decide)]; exact A.expr_fvar_sound e he,
    expr_lp_sound := fun e he => by rw [hlpBit e (A.expr_valid_lt e he)]; exact A.expr_lp_sound e he,
    lctx_sp_bound := by rw [hg6]; exact A.lctx_sp_bound, lctx_sound := fun id hne hid => by rw [hg6] at hid; rw [hlctxR id hid]; exact A.lctx_sound id hne hid,
    decl_cnt_bound := by rw [hg5]; exact A.decl_cnt_bound, env_mask_bound := by rw [hg40]; exact A.env_mask_bound,
    env_ht_sound := fun s hs => by
      rw [hg40] at hs; dsimp only; rw [henvHtR s (Nat.le_trans hs A.env_mask_bound)]; intro hne
      obtain ⟨hdlt, d, hfind, hnm, hlpLen, hlpEq, htyV, htyD⟩ := A.env_ht_sound s hs hne
      refine ⟨hdlt, d, by rw [hdeclR _ 4 hdlt (by decide)]; exact hfind, by rw [hdeclR _ 4 hdlt (by decide)]; exact hnm, by rw [hdeclR _ 12 hdlt (by decide)]; exact hlpLen, ?_, by rw [hdeclR _ 16 hdlt (by decide)]; exact htyV, by rw [hdeclR _ 16 hdlt (by decide)]; exact htyD⟩
      rw [hdeclR _ 8 hdlt (by decide)]; rcases hlpEq with h0 | ⟨hloB, hhiB, hlist⟩
      · exact Or.inl h0
      · exact if hlen0 : d.lparams.length = 0 then Or.inl hlen0 else Or.inr ⟨hloB, hhiB, by rw [(readU32ListFrom_eq_of_memAgreeOn hhi 0 _ (hB56.2 s hs hne (fun h => hlen0 (by rw [hlpLen, h]; rfl))) hhiB (by decide)).symm]; exact hlist⟩,
    env_ht_complete := fun name hname => by
      obtain ⟨h1, h2⟩ := A.env_ht_complete name hname; refine ⟨by rw [hg5]; exact h1, fun d hfind => ?_⟩
      obtain ⟨k, hk, hdidNe, hdidNm, hprev⟩ := h2 d hfind
      have hstartLe : (chkNameHash m name &&& g 40).toNat ≤ (g 40).toNat := by simpa [UInt32.toNat_and] using Nat.and_le_right (n := (chkNameHash m name).toNat) (m := (g 40).toNat)
      have hhtEq : ∀ t, m'.read32 (envHtAddr (probeSlot (chkNameHash m name &&& g 40) (g 40) t)) = m.read32 (envHtAddr (probeSlot (chkNameHash m name &&& g 40) (g 40) t)) := fun t => henvHtR _ (Nat.le_trans (probeSlot_le _ _ hstartLe t) A.env_mask_bound)
      have hdidLt := (A.env_ht_sound _ (probeSlot_le _ _ hstartLe k) hdidNe).1; dsimp only; rw [hnhE name hname, hg40]
      exact ⟨k, hk, by rw [hhtEq k]; exact hdidNe, by rw [hhtEq k, hdeclR _ 4 hdidLt (by decide)]; exact hdidNm, fun j hj => by rw [hhtEq j]; exact hprev j hj⟩,
    sort_l1_sound := fun lvl hl hlv => by have h0 := hsortR lvl 0 hl (by decide); simp only [UInt32.add_zero] at h0; dsimp only; rw [h0, hsortR lvl 4 hl (by decide), hg14]; exact A.sort_l1_sound lvl hl hlv,
    infer_cache_sound := fun s hs => by
      have h0 := hinferR s 0 hs (by decide); simp only [UInt32.add_zero] at h0; have h4 := hinferR s 4 hs (by decide); have h8 := hinferR s 8 hs (by decide); have h12 := hinferR s 12 hs (by decide)
      dsimp only; intro heV hep hlk hflag hty0; rw [h0] at heV; rw [h8] at hty0; rw [h0, h8]
      exact A.infer_cache_sound s hs heV (by unfold cacheEpochValid at hep ⊢; rw [hg11, hg12, h12] at hep; exact hep) (by rw [h4, h0, hr2CtxEq _ (A.expr_valid_lt _ heV)] at hlk; exact hlk) (by rw [h8, hg41] at hflag; exact hflag) hty0 }
private theorem budget56Disjoint_of_core_agree {m m' : ByteMem} {g g' : Nat → UInt32} {env lctx} {A : ArenaValid m g env lctx} (hB : Budget56Disjoint A)
    (A' : ArenaValid m' g' env lctx) (hEV : A'.exprValid = A.exprValid) (hg40 : g' 40 = g 40) (hag : memAgreeOn m m' 0x06800000 0x35000000) : Budget56Disjoint A' := by
  have hex : ∀ e off : UInt32, e.toNat < exprMaxEntries → off.toNat ≤ 28 → m'.read32 (exprAddr e + off) = m.read32 (exprAddr e + off) := fun e off he hoff => by
    have ha := exprAddr_toNat e he; have hs : (exprAddr e + off).toNat = 0x06800000 + e.toNat * 32 + off.toNat := by rw [UInt32.toNat_add, ha]; unfold exprMaxEntries at he; omega
    exact (read32_eq_of_memAgreeOn hag (by omega) (by unfold exprMaxEntries at he; omega) (by unfold exprMaxEntries at he; omega)).symm
  have henv : ∀ s : UInt32, s.toNat ≤ 0x1FFFFF → m'.read32 (envHtAddr s) = m.read32 (envHtAddr s) := fun s hs => by
    have ha := envHtAddr_toNat s hs; exact (read32_eq_of_memAgreeOn hag (by omega) (by omega) (by omega)).symm
  have hdec : ∀ d off : UInt32, d.toNat < declMaxEntries → off.toNat ≤ 28 → m'.read32 (declAddr d + off) = m.read32 (declAddr d + off) := fun d off hd hoff => by
    have ha := declAddr_toNat d hd; have hs : (declAddr d + off).toNat = 0x32800000 + d.toNat * 64 + off.toNat := by rw [UInt32.toNat_add, ha]; unfold declMaxEntries at hd; omega
    exact (read32_eq_of_memAgreeOn hag (by omega) (by unfold declMaxEntries at hd; omega) (by unfold declMaxEntries at hd; omega)).symm
  refine ⟨fun e he h3 h12 => ?_, fun s hs hne h12 => ?_⟩
  · rw [hEV] at he; have hlt := A.expr_valid_lt e he; have h0 := hex e 0 hlt (by decide); simp only [UInt32.add_zero] at h0
    rw [h0] at h3; rw [hex e 12 hlt (by decide)] at h12; rw [hex e 8 hlt (by decide)]; exact hB.1 e he h3 h12
  · rw [hg40] at hs; have hle := Nat.le_trans hs A.env_mask_bound; rw [henv s hle] at hne h12 ⊢
    have hdlt := (A.env_ht_sound s hs hne).1; rw [hdec _ 12 hdlt (by decide)] at h12; rw [hdec _ 8 hdlt (by decide)]; exact hB.2 s hs hne h12
-- 2. 2-Way DefEq Cache Region, Validity, Write & LRU-Copy Preservation
def DefEqCacheRegion (a : Nat) : Prop := 0x37000000 ≤ a ∧ a < 0x37200000
theorem defEqCacheRegion_sub_scratch {a : Nat} (h : DefEqCacheRegion a) : WhnfScratchRegion a := Or.inr (Or.inl h)
def defEqSlotAddr (setIdx way : UInt32) : UInt32 := (0x37000000 : UInt32) + (setIdx <<< 5) + (way <<< 4)
theorem defEqSlotAddr_toNat {setIdx way : UInt32} (hs : setIdx.toNat < 4096) (hw : way.toNat < 2) :
    (defEqSlotAddr setIdx way).toNat = 0x37000000 + setIdx.toNat * 32 + way.toNat * 16 := by
  unfold defEqSlotAddr; have hsh5 : (setIdx <<< 5).toNat = setIdx.toNat * 32 := by rw [UInt32.toNat_shiftLeft]; simp [Nat.shiftLeft_eq]; omega
  have hsh4 : (way <<< 4).toNat = way.toNat * 16 := by rw [UInt32.toNat_shiftLeft]; simp [Nat.shiftLeft_eq]; omega
  have h1 : ((0x37000000 : UInt32) + (setIdx <<< 5)).toNat = 0x37000000 + setIdx.toNat * 32 := by rw [UInt32.toNat_add, hsh5]; have : (0x37000000 : UInt32).toNat = 0x37000000 := rfl; omega
  rw [UInt32.toNat_add, h1, hsh4]; omega
/-- **DefEq Cache Validity Invariant (`DefEqCacheValid`)**: every valid-epoch slot with
    `(packed &&& 3) ≠ 0` and `(packed &&& 3) - 1 ≠ 0` satisfies `Spec.IsDefEq`. -/
def DefEqCacheValid {m : ByteMem} {g : Nat → UInt32} {env : VEnv} {lctx : VLctx} (A : ArenaValid m g env lctx) : Prop :=
  ∀ (setIdx way : UInt32), setIdx.toNat < 4096 → way.toNat < 2 →
    cacheEpochValid g (m.read32 (defEqSlotAddr setIdx way + 12) >>> 2) = true →
    (m.read32 (defEqSlotAddr setIdx way + 12) &&& 3) ≠ 0 → (m.read32 (defEqSlotAddr setIdx way + 12) &&& 3) - 1 ≠ 0 →
    A.exprValid (m.read32 (defEqSlotAddr setIdx way)) → A.exprValid (m.read32 (defEqSlotAddr setIdx way + 4)) →
    Spec.IsDefEq env lctx (A.denoteExpr (m.read32 (defEqSlotAddr setIdx way))) (A.denoteExpr (m.read32 (defEqSlotAddr setIdx way + 4)))
/-- Combined frame invariant for `$r2_is_def_eq_cached` (`spec_205`) + `$r2_is_def_eq_core` (`spec_202`). -/
def DefEqCacheInv {m : ByteMem} {g : Nat → UInt32} {env : VEnv} {lctx : VLctx} (A : ArenaValid m g env lctx) : Prop :=
  DefEqCacheValid A ∧ Budget56Disjoint A
theorem defEqCacheValid_of_disjoint_mod {m m' : ByteMem} {g g' : Nat → UInt32} {env lctx} {A : ArenaValid m g env lctx} (hC : DefEqCacheValid A)
    (A' : ArenaValid m' g' env lctx) (hEV : A'.exprValid = A.exprValid) (hDE : A'.denoteExpr = A.denoteExpr) (hg11 : g' 11 = g 11) (hg12 : g' 12 = g 12)
    (hmem : ∀ x : UInt32, DefEqCacheRegion x.toNat → m'.read8 x = m.read8 x) : DefEqCacheValid A' := by
  intro s w hs hw hepoch hne0 hres he1V he2V; have hsl := defEqSlotAddr_toNat hs hw
  have hr : ∀ off : UInt32, off.toNat ≤ 12 → m'.read32 (defEqSlotAddr s w + off) = m.read32 (defEqSlotAddr s w + off) := fun off hoff => by
    have ho : (defEqSlotAddr s w + off).toNat = (defEqSlotAddr s w).toNat + off.toNat := by rw [UInt32.toNat_add]; omega
    unfold ByteMem.read32; rw [hmem _ (by unfold DefEqCacheRegion; omega), hmem (defEqSlotAddr s w + off + 1) (by unfold DefEqCacheRegion; rw [UInt32.toNat_add]; have : (1 : UInt32).toNat = 1 := rfl; omega), hmem (defEqSlotAddr s w + off + 2) (by unfold DefEqCacheRegion; rw [UInt32.toNat_add]; have : (2 : UInt32).toNat = 2 := rfl; omega), hmem (defEqSlotAddr s w + off + 3) (by unfold DefEqCacheRegion; rw [UInt32.toNat_add]; have : (3 : UInt32).toNat = 3 := rfl; omega)]
  have h0 := hr 0 (by decide); simp only [UInt32.add_zero] at h0; have h4 := hr 4 (by decide); have h12 := hr 12 (by decide)
  rw [h12] at hepoch hne0 hres; rw [h0] at he1V ⊢; rw [h4] at he2V ⊢; rw [hEV] at he1V he2V; rw [hDE]; exact hC s w hs hw (by unfold cacheEpochValid at hepoch ⊢; rw [hg11, hg12] at hepoch; exact hepoch) hne0 hres he1V he2V
private theorem slot_disj_of_ne {s w s' w' : UInt32} (hs : s.toNat < 4096) (hw : w.toNat < 2) (hs' : s'.toNat < 4096) (hw' : w'.toNat < 2) (hne : ¬ (s' = s ∧ w' = w)) : (defEqSlotAddr s' w').toNat + 16 ≤ (defEqSlotAddr s w).toNat ∨ (defEqSlotAddr s w).toNat + 16 ≤ (defEqSlotAddr s' w').toNat := by
  have h1 := defEqSlotAddr_toNat hs hw; have h2 := defEqSlotAddr_toNat hs' hw'
  by_cases hsEq : s'.toNat = s.toNat
  · by_cases hwEq : w'.toNat = w.toNat; · exact absurd ⟨UInt32.toNat_inj.mp hsEq, UInt32.toNat_inj.mp hwEq⟩ hne
    · omega
  · omega
/-- Writing `(e1, e2, ck, packed)` to `(setIdx, way)` via 4 `store32`s preserves `ArenaValid` and `DefEqCacheValid`. -/
theorem defEqCache_write_slot_preserves {m m1 m2 m3 m4 : ByteMem} {g : Nat → UInt32} {env lctx} (A : ArenaValid m g env lctx) (hC : DefEqCacheValid A)
    {setIdx way e1 e2 ck packed : UInt32} (hs : setIdx.toNat < 4096) (hw : way.toNat < 2)
    (hm1 : m.store32 (defEqSlotAddr setIdx way) e1 = some m1) (hm2 : m1.store32 (defEqSlotAddr setIdx way + 4) e2 = some m2)
    (hm3 : m2.store32 (defEqSlotAddr setIdx way + 8) ck = some m3) (hm4 : m3.store32 (defEqSlotAddr setIdx way + 12) packed = some m4)
    (hSound : (packed &&& 3) ≠ 0 → (packed &&& 3) - 1 ≠ 0 → A.exprValid e1 → A.exprValid e2 → Spec.IsDefEq env lctx (A.denoteExpr e1) (A.denoteExpr e2)) :
    m4.sizeBytes = m.sizeBytes ∧ (∀ x : UInt32, ¬ DefEqCacheRegion x.toNat → m4.read8 x = m.read8 x) ∧
    (∀ (A4 : ArenaValid m4 g env lctx), A4.exprValid = A.exprValid → A4.denoteExpr = A.denoteExpr → DefEqCacheValid A4) := by
  have hsl := defEqSlotAddr_toNat hs hw
  have hsz4 : m4.sizeBytes = m.sizeBytes := (ByteMem.store32_sizeBytes hm4).trans ((ByteMem.store32_sizeBytes hm3).trans ((ByteMem.store32_sizeBytes hm2).trans (ByteMem.store32_sizeBytes hm1)))
  have ha4 : (defEqSlotAddr setIdx way + 4).toNat = (defEqSlotAddr setIdx way).toNat + 4 := by rw [UInt32.toNat_add]; have : (4 : UInt32).toNat = 4 := rfl; omega
  have ha8 : (defEqSlotAddr setIdx way + 8).toNat = (defEqSlotAddr setIdx way).toNat + 8 := by rw [UInt32.toNat_add]; have : (8 : UInt32).toNat = 8 := rfl; omega
  have ha12 : (defEqSlotAddr setIdx way + 12).toNat = (defEqSlotAddr setIdx way).toNat + 12 := by rw [UInt32.toNat_add]; have : (12 : UInt32).toNat = 12 := rfl; omega
  have hdisj8 : ∀ x : UInt32, ¬ DefEqCacheRegion x.toNat → m4.read8 x = m.read8 x := fun x hx => by unfold DefEqCacheRegion at hx; rw [ByteMem.read8_store32_disjoint hm4 (by rw [ha12]; omega) (by rw [ha12]; omega), ByteMem.read8_store32_disjoint hm3 (by rw [ha8]; omega) (by rw [ha8]; omega), ByteMem.read8_store32_disjoint hm2 (by rw [ha4]; omega) (by rw [ha4]; omega), ByteMem.read8_store32_disjoint hm1 (by omega) (by omega)]
  refine ⟨hsz4, hdisj8, fun A4 hEV hDE s' w' hs' hw' hepoch hne0 hres he1V he2V => ?_⟩; have hsl' := defEqSlotAddr_toNat hs' hw'
  by_cases hsame : s' = setIdx ∧ w' = way
  · obtain ⟨rfl, rfl⟩ := hsame
    have hr_e1 : m4.read32 (defEqSlotAddr s' w') = e1 := by rw [ByteMem.read32_store32_disjoint hm4 (by rw [ha12]; omega) (by omega) (by rw [ha12]; omega), ByteMem.read32_store32_disjoint hm3 (by rw [ha8]; omega) (by omega) (by rw [ha8]; omega), ByteMem.read32_store32_disjoint hm2 (by rw [ha4]; omega) (by omega) (by rw [ha4]; omega), ByteMem.read32_store32_same hm1 (by omega)]
    have hr_e2 : m4.read32 (defEqSlotAddr s' w' + 4) = e2 := by rw [ByteMem.read32_store32_disjoint hm4 (by rw [ha12]; omega) (by rw [ha4]; omega) (by rw [ha12, ha4]; omega), ByteMem.read32_store32_disjoint hm3 (by rw [ha8]; omega) (by rw [ha4]; omega) (by rw [ha8, ha4]; omega), ByteMem.read32_store32_same hm2 (by rw [ha4]; omega)]
    rw [ByteMem.read32_store32_same hm4 (by rw [ha12]; omega)] at hne0 hres; rw [hr_e1] at he1V ⊢; rw [hr_e2] at he2V ⊢; rw [hEV] at he1V he2V; rw [hDE]; exact hSound hne0 hres he1V he2V
  · have hslotDisj := slot_disj_of_ne hs hw hs' hw' hsame
    have hro : ∀ off : UInt32, off.toNat ≤ 12 → m4.read32 (defEqSlotAddr s' w' + off) = m.read32 (defEqSlotAddr s' w' + off) := fun off hoff => by
      have ho : (defEqSlotAddr s' w' + off).toNat = (defEqSlotAddr s' w').toNat + off.toNat := by rw [UInt32.toNat_add]; omega
      rw [ByteMem.read32_store32_disjoint hm4 (by rw [ha12]; omega) (by rw [ho]; omega) (by rw [ha12, ho]; omega), ByteMem.read32_store32_disjoint hm3 (by rw [ha8]; omega) (by rw [ho]; omega) (by rw [ha8, ho]; omega), ByteMem.read32_store32_disjoint hm2 (by rw [ha4]; omega) (by rw [ho]; omega) (by rw [ha4, ho]; omega), ByteMem.read32_store32_disjoint hm1 (by omega) (by rw [ho]; omega) (by rw [ho]; omega)]
    have h0 := hro 0 (by decide); simp only [UInt32.add_zero] at h0; have h4 := hro 4 (by decide); have h12 := hro 12 (by decide)
    rw [h12] at hepoch hne0 hres; rw [h0] at he1V ⊢; rw [h4] at he2V ⊢; rw [hEV] at he1V he2V; rw [hDE]; exact hC s' w' hs' hw' hepoch hne0 hres he1V he2V
private theorem testBit_ff {k : Nat} (hk : k < 8) : (0xFF : Nat).testBit k = true := by match k, hk with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
private theorem bv_u64_halves_lo_hi (a b : UInt32) :
    let v : UInt64 := u64OfHalves (u64Lo (a.toUInt64 ||| (b.toUInt64 <<< 32))) (u64Hi (a.toUInt64 ||| (b.toUInt64 <<< 32)))
    ((v &&& 0xFF).toUInt8.toUInt32 ||| (((v >>> 8) &&& 0xFF).toUInt8.toUInt32 <<< 8) ||| (((v >>> 16) &&& 0xFF).toUInt8.toUInt32 <<< 16) ||| (((v >>> 24) &&& 0xFF).toUInt8.toUInt32 <<< 24) = a) ∧
    ((((v >>> 32) &&& 0xFF).toUInt8.toUInt32) ||| (((v >>> 40) &&& 0xFF).toUInt8.toUInt32 <<< 8) ||| (((v >>> 48) &&& 0xFF).toUInt8.toUInt32 <<< 16) ||| (((v >>> 56) &&& 0xFF).toUInt8.toUInt32 <<< 24) = b) := by
  have hbyte : ∀ (x sh : UInt64) (i : Nat), sh.toNat ≤ 56 → i < 32 → (((x >>> sh) &&& 0xFF).toUInt8.toUInt32).toNat.testBit i = (decide (i < 8) && x.toNat.testBit (sh.toNat + i)) := fun x sh i hsh hi => by
    simp only [UInt8.toNat_toUInt32, UInt64.toNat_toUInt8, UInt64.toNat_and, UInt64.toNat_shiftRight, Nat.testBit_mod_two_pow, Nat.testBit_and, Nat.testBit_shiftRight]; rw [Nat.mod_eq_of_lt (show sh.toNat < 64 by omega)]
    by_cases h8 : i < 8
    · have : (0xFF : UInt64).toNat = 0xFF := rfl; simp [h8, this, testBit_ff h8]
    · simp [h8]
  have htbV : ∀ k : Nat, k < 64 → (u64OfHalves (u64Lo (a.toUInt64 ||| (b.toUInt64 <<< 32))) (u64Hi (a.toUInt64 ||| (b.toUInt64 <<< 32)))).toNat.testBit k = if k < 32 then a.toNat.testBit k else b.toNat.testBit (k - 32) := fun k hk => by
    unfold u64OfHalves u64Lo u64Hi; simp only [UInt64.toNat_or, UInt32.toNat_toUInt64, UInt64.toNat_toUInt32, UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight, Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, show (32 : UInt64).toNat % 64 = 32 by decide]
    by_cases hlt : k < 32
    · simp [hlt, show ¬ (32 ≤ k) by omega]
    · have ha32 : a.toNat.testBit k = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a.toNat_lt (Nat.pow_le_pow_right (by decide) (show 32 ≤ k by omega)))
      simp [hlt, show 32 ≤ k by omega, ha32, hk, show k - 32 < 32 by omega, show 32 + (k - 32) = k by omega]
  have hreasm : ∀ (x s0 s1 s2 s3 : UInt64) (tgt : UInt32), s0.toNat + 8 = s1.toNat → s1.toNat + 8 = s2.toNat → s2.toNat + 8 = s3.toNat → s3.toNat ≤ 56 → (∀ i < 32, x.toNat.testBit (s0.toNat + i) = tgt.toNat.testBit i) →
      (((x >>> s0) &&& 0xFF).toUInt8.toUInt32 ||| (((x >>> s1) &&& 0xFF).toUInt8.toUInt32 <<< 8) ||| (((x >>> s2) &&& 0xFF).toUInt8.toUInt32 <<< 16) ||| (((x >>> s3) &&& 0xFF).toUInt8.toUInt32 <<< 24)) = tgt := by
    intro x s0 s1 s2 s3 tgt hs01 hs12 hs23 hs3 hxt; apply UInt32.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro i
    by_cases hi : i < 32
    · simp only [UInt32.toNat_or, UInt32.toNat_shiftLeft, Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, hi, decide_true, Bool.true_and, show (8 : UInt32).toNat % 32 = 8 by decide, show (16 : UInt32).toNat % 32 = 16 by decide, show (24 : UInt32).toNat % 32 = 24 by decide]
      rw [← hxt i hi]; have hc : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) := by omega
      rcases hc with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [hbyte x s0 i (by omega) hi]; simp [h, show ¬ (8 ≤ i) by omega, show ¬ (16 ≤ i) by omega, show ¬ (24 ≤ i) by omega]
      · rw [hbyte x s0 i (by omega) hi, hbyte x s1 (i - 8) (by omega) (by omega)]; simp [show ¬ (i < 8) by omega, h1, show i - 8 < 8 by omega, show ¬ (16 ≤ i) by omega, show ¬ (24 ≤ i) by omega, show s1.toNat + (i - 8) = s0.toNat + i by omega]
      · rw [hbyte x s0 i (by omega) hi, hbyte x s1 (i - 8) (by omega) (by omega), hbyte x s2 (i - 16) (by omega) (by omega)]; simp [show ¬ (i < 8) by omega, show ¬ (i - 8 < 8) by omega, h1, show i - 16 < 8 by omega, show ¬ (24 ≤ i) by omega, show s2.toNat + (i - 16) = s0.toNat + i by omega]
      · rw [hbyte x s0 i (by omega) hi, hbyte x s1 (i - 8) (by omega) (by omega), hbyte x s2 (i - 16) (by omega) (by omega), hbyte x s3 (i - 24) (by omega) (by omega)]; simp [show ¬ (i < 8) by omega, show ¬ (i - 8 < 8) by omega, show ¬ (i - 16 < 8) by omega, h1, show i - 24 < 8 by omega, show s3.toNat + (i - 24) = s0.toNat + i by omega]
    · exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (UInt32.toNat_lt _) (Nat.pow_le_pow_right (by decide) (by omega)))).trans (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le tgt.toNat_lt (Nat.pow_le_pow_right (by decide) (by omega)))).symm
  exact ⟨by have h0 : ∀ v : UInt64, v >>> 0 = v := fun v => UInt64.toNat_inj.mp (by simp); simpa [h0] using hreasm _ 0 8 16 24 a (by decide) (by decide) (by decide) (by decide) (fun i hi => by rw [htbV _ (by have : (0 : UInt64).toNat = 0 := rfl; omega)]; simp [show (0 : UInt64).toNat = 0 from rfl, hi]),
    hreasm _ 32 40 48 56 b (by decide) (by decide) (by decide) (by decide) (fun i hi => by rw [htbV _ (by have : (32 : UInt64).toNat = 32 := rfl; omega)]; simp [show (32 : UInt64).toNat = 32 from rfl, show ¬ (32 + i < 32) by omega])⟩
private theorem read8_store64_disjoint {m m' : ByteMem} {a x : UInt32} {v : UInt64} (h : m.store64 a v = some m') (hnw : a.toNat + 8 ≤ 2 ^ 32) (hdj : x.toNat < a.toNat ∨ a.toNat + 8 ≤ x.toNat) : m'.read8 x = m.read8 x := by
  unfold ByteMem.store64 at h; split at h <;> cases h; dsimp only
  have hne : ∀ k : UInt32, k.toNat < 8 → (x == a + k) = false := fun k hk => by apply beq_false_of_ne; intro heq; have := congrArg UInt32.toNat heq; rw [UInt32.toNat_add] at this; omega
  have h0 : (x == a) = false := by have := hne 0 (by decide); simpa using this
  rw [h0, hne 1 (by decide), hne 2 (by decide), hne 3 (by decide), hne 4 (by decide), hne 5 (by decide), hne 6 (by decide), hne 7 (by decide)]; rfl
private theorem read32_store64_disjoint {m m' : ByteMem} {a c : UInt32} {v : UInt64} (h : m.store64 a v = some m') (hnw : a.toNat + 8 ≤ 2 ^ 32) (hnwc : c.toNat + 4 ≤ 2 ^ 32) (hdj : c.toNat + 4 ≤ a.toNat ∨ a.toNat + 8 ≤ c.toNat) : m'.read32 c = m.read32 c := by
  unfold ByteMem.read32; rw [read8_store64_disjoint h hnw (by omega), read8_store64_disjoint h hnw (x := c + 1) (by rw [UInt32.toNat_add]; have : (1 : UInt32).toNat = 1 := rfl; omega), read8_store64_disjoint h hnw (x := c + 2) (by rw [UInt32.toNat_add]; have : (2 : UInt32).toNat = 2 := rfl; omega), read8_store64_disjoint h hnw (x := c + 3) (by rw [UInt32.toNat_add]; have : (3 : UInt32).toNat = 3 := rfl; omega)]
private theorem read32_store64_lo_hi {m m' : ByteMem} {a x y : UInt32}
    (h : m.store64 a (u64OfHalves (u64Lo (x.toUInt64 ||| (y.toUInt64 <<< 32))) (u64Hi (x.toUInt64 ||| (y.toUInt64 <<< 32)))) = some m') (_hnw : a.toNat + 8 ≤ 2 ^ 32) : m'.read32 a = x ∧ m'.read32 (a + 4) = y := by
  unfold ByteMem.store64 at h; split at h <;> cases h; unfold ByteMem.read32; dsimp only
  have hne : ∀ i j : UInt32, i.toNat < 8 → j.toNat < 8 → i.toNat ≠ j.toNat → (a + i == a + j) = false := fun i j hi hj hne => by apply beq_false_of_ne; intro heq; have := congrArg UInt32.toNat heq; rw [UInt32.toNat_add, UInt32.toNat_add] at this; omega
  have hne0 : ∀ i : UInt32, 0 < i.toNat → i.toNat < 8 → (a + i == a) = false := fun i hpos hi => by have := hne i 0 hi (by decide) (by have : (0 : UInt32).toNat = 0 := rfl; omega); simpa using this
  have hadd : ∀ k : UInt32, (a + 4) + k = a + (4 + k) := fun k => by rw [UInt32.add_assoc]
  constructor
  · rw [beq_self_eq_true, hne0 1 (by decide) (by decide), beq_self_eq_true, hne0 2 (by decide) (by decide), hne 2 1 (by decide) (by decide) (by decide), beq_self_eq_true, hne0 3 (by decide) (by decide), hne 3 1 (by decide) (by decide) (by decide), hne 3 2 (by decide) (by decide) (by decide), beq_self_eq_true]; exact (bv_u64_halves_lo_hi x y).1
  · rw [hadd 1, hadd 2, hadd 3]; simp only [show (4 : UInt32) + 1 = 5 from rfl, show (4 : UInt32) + 2 = 6 from rfl, show (4 : UInt32) + 3 = 7 from rfl]
    rw [hne0 4 (by decide) (by decide), hne 4 1 (by decide) (by decide) (by decide), hne 4 2 (by decide) (by decide) (by decide), hne 4 3 (by decide) (by decide) (by decide), beq_self_eq_true, hne0 5 (by decide) (by decide), hne 5 1 (by decide) (by decide) (by decide), hne 5 2 (by decide) (by decide) (by decide), hne 5 3 (by decide) (by decide) (by decide), hne 5 4 (by decide) (by decide) (by decide), beq_self_eq_true, hne0 6 (by decide) (by decide), hne 6 1 (by decide) (by decide) (by decide), hne 6 2 (by decide) (by decide) (by decide), hne 6 3 (by decide) (by decide) (by decide), hne 6 4 (by decide) (by decide) (by decide), hne 6 5 (by decide) (by decide) (by decide), beq_self_eq_true, hne0 7 (by decide) (by decide), hne 7 1 (by decide) (by decide) (by decide), hne 7 2 (by decide) (by decide) (by decide), hne 7 3 (by decide) (by decide) (by decide), hne 7 4 (by decide) (by decide) (by decide), hne 7 5 (by decide) (by decide) (by decide), hne 7 6 (by decide) (by decide) (by decide), beq_self_eq_true]; exact (bv_u64_halves_lo_hi x y).2
/-- 2-way LRU eviction copy (`slot0 → slot1` via two `i64Store`s) preserves `ArenaValid` and `DefEqCacheValid`. -/
theorem defEqCache_copy_slot_preserves {m m1 m2 : ByteMem} {g : Nat → UInt32} {env lctx} (A : ArenaValid m g env lctx) (hC : DefEqCacheValid A) {setIdx : UInt32} (hs : setIdx.toNat < 4096)
    (hm1 : m.store64 (defEqSlotAddr setIdx 1) (u64OfHalves (u64Lo (m.read64 (defEqSlotAddr setIdx 0))) (u64Hi (m.read64 (defEqSlotAddr setIdx 0)))) = some m1)
    (hm2 : m1.store64 (defEqSlotAddr setIdx 1 + 8) (u64OfHalves (u64Lo (m1.read64 (defEqSlotAddr setIdx 0 + 8))) (u64Hi (m1.read64 (defEqSlotAddr setIdx 0 + 8)))) = some m2) :
    m2.sizeBytes = m.sizeBytes ∧ (∀ x : UInt32, ¬ DefEqCacheRegion x.toNat → m2.read8 x = m.read8 x) ∧
    (∀ (A2 : ArenaValid m2 g env lctx), A2.exprValid = A.exprValid → A2.denoteExpr = A.denoteExpr → DefEqCacheValid A2) := by
  have hs0 : (defEqSlotAddr setIdx 0).toNat = 0x37000000 + setIdx.toNat * 32 := by have := defEqSlotAddr_toNat hs (way := 0) (by decide); have h0 : (0 : UInt32).toNat = 0 := rfl; rw [h0] at this; omega
  have hs1 : (defEqSlotAddr setIdx 1).toNat = 0x37000000 + setIdx.toNat * 32 + 16 := by have := defEqSlotAddr_toNat hs (way := 1) (by decide); have h1 : (1 : UInt32).toNat = 1 := rfl; rw [h1] at this; omega
  have ha18 : (defEqSlotAddr setIdx 1 + 8).toNat = (defEqSlotAddr setIdx 1).toNat + 8 := by rw [UInt32.toNat_add]; have : (8 : UInt32).toNat = 8 := rfl; omega
  have ha08 : (defEqSlotAddr setIdx 0 + 8).toNat = (defEqSlotAddr setIdx 0).toNat + 8 := by rw [UInt32.toNat_add]; have : (8 : UInt32).toNat = 8 := rfl; omega
  have hsz2 : m2.sizeBytes = m.sizeBytes := (ByteMem.store64_sizeBytes hm2).trans (ByteMem.store64_sizeBytes hm1)
  have hdisj8 : ∀ x : UInt32, ¬ DefEqCacheRegion x.toNat → m2.read8 x = m.read8 x := fun x hx => by unfold DefEqCacheRegion at hx; rw [read8_store64_disjoint hm2 (by rw [ha18]; omega) (by rw [ha18]; omega), read8_store64_disjoint hm1 (by omega) (by omega)]
  refine ⟨hsz2, hdisj8, fun A2 hEV hDE s' w' hs' hw' hepoch hne0 hres he1V he2V => ?_⟩; have hsl' := defEqSlotAddr_toNat hs' hw'
  by_cases hsame : s' = setIdx ∧ w' = 1
  · obtain ⟨rfl, rfl⟩ := hsame
    have h1r := read32_store64_lo_hi (m := m) (m' := m1) (a := defEqSlotAddr s' 1) (x := m.read32 (defEqSlotAddr s' 0)) (y := m.read32 (defEqSlotAddr s' 0 + 4)) (by unfold ByteMem.read64 at hm1; exact hm1) (by omega)
    have h2r := read32_store64_lo_hi (m := m1) (m' := m2) (a := defEqSlotAddr s' 1 + 8) (x := m1.read32 (defEqSlotAddr s' 0 + 8)) (y := m1.read32 (defEqSlotAddr s' 0 + 8 + 4)) (by unfold ByteMem.read64 at hm2; exact hm2) (by rw [ha18]; omega)
    have hhi2 := h2r.2; rw [show defEqSlotAddr s' 1 + 8 + 4 = defEqSlotAddr s' 1 + 12 by rw [UInt32.add_assoc]; rfl, show defEqSlotAddr s' 0 + 8 + 4 = defEqSlotAddr s' 0 + 12 by rw [UInt32.add_assoc]; rfl] at hhi2
    have hr0 : m2.read32 (defEqSlotAddr s' 1) = m.read32 (defEqSlotAddr s' 0) := by rw [read32_store64_disjoint hm2 (by rw [ha18]; omega) (by omega) (by rw [ha18]; omega), h1r.1]
    have hr4 : m2.read32 (defEqSlotAddr s' 1 + 4) = m.read32 (defEqSlotAddr s' 0 + 4) := by
      have ha4 : (defEqSlotAddr s' 1 + 4).toNat = (defEqSlotAddr s' 1).toNat + 4 := by rw [UInt32.toNat_add]; have : (4 : UInt32).toNat = 4 := rfl; omega
      rw [read32_store64_disjoint hm2 (by rw [ha18]; omega) (by omega) (by rw [ha18, ha4]; omega), h1r.2]
    have hr12 : m2.read32 (defEqSlotAddr s' 1 + 12) = m.read32 (defEqSlotAddr s' 0 + 12) := by
      have ha012 : (defEqSlotAddr s' 0 + 12).toNat = (defEqSlotAddr s' 0).toNat + 12 := by rw [UInt32.toNat_add]; have : (12 : UInt32).toNat = 12 := rfl; omega
      rw [hhi2, read32_store64_disjoint hm1 (by omega) (by omega) (by rw [ha012]; omega)]
    rw [hr12] at hepoch hne0 hres; rw [hr0] at he1V ⊢; rw [hr4] at he2V ⊢; rw [hEV] at he1V he2V; rw [hDE]; exact hC s' 0 hs' (by decide) hepoch hne0 hres he1V he2V
  · have hslotDisj := slot_disj_of_ne hs (w := 1) (by decide) hs' hw' hsame
    have hro : ∀ off : UInt32, off.toNat ≤ 12 → m2.read32 (defEqSlotAddr s' w' + off) = m.read32 (defEqSlotAddr s' w' + off) := fun off hoff => by
      have ho : (defEqSlotAddr s' w' + off).toNat = (defEqSlotAddr s' w').toNat + off.toNat := by rw [UInt32.toNat_add]; omega
      rw [read32_store64_disjoint hm2 (by rw [ha18]; omega) (by omega) (by rw [ha18, ho]; omega), read32_store64_disjoint hm1 (by omega) (by omega) (by rw [ho]; omega)]
    have h0 := hro 0 (by decide); simp only [UInt32.add_zero] at h0; have h4 := hro 4 (by decide); have h12 := hro 12 (by decide)
    rw [h12] at hepoch hne0 hres; rw [h0] at he1V ⊢; rw [h4] at he2V ⊢; rw [hEV] at he1V he2V; rw [hDE]; exact hC s' w' hs' hw' hepoch hne0 hres he1V he2V
-- 3. WHNF-Assisted Conversion (Beta / Zeta / MData + Structural DefEq)
theorem whnf_def_eq_sound {envM : ModuleEnv} (H : WhnfCoreEnv envM) {m m1 m2 : ByteMem} {g g1 g2 : Nat → UInt32} {env : VEnv} {lctx : VLctx} (A : ArenaValid m g env lctx)
    {e1 e2 w1 w2 : UInt32} {f1 f2 : Nat} (hF1 : WhnfCoreFragment A e1) (hex1 : byteExecRaw envM f1 rawBody_whnf_core [e1] g m = some ([w1], g1, m1))
    (hF2 : ∀ (A1 : ArenaValid m1 g1 env lctx), A1.exprValid = A.exprValid → A1.denoteExpr = A.denoteExpr → WhnfCoreFragment A1 e2)
    (hex2 : byteExecRaw envM f2 rawBody_whnf_core [e2] g1 m1 = some ([w2], g2, m2)) (hStruct : Spec.IsDefEq env lctx (A.denoteExpr w1) (A.denoteExpr w2)) :
    g2 = g ∧ memAgreeOn m m2 0x2C 0x35000000 ∧ memAgreeOn m m2 0x35201800 0x35202000 ∧ Spec.IsDefEq env lctx (A.denoteExpr e1) (A.denoteExpr e2) := by
  obtain ⟨hg1, hAg1a, hAg1b, ⟨A1, hEV1, hDE1, _, _⟩, _, hdeq1⟩ := whnf_core_sound H A hF1 hex1
  obtain ⟨hg2, hAg2a, hAg2b, _, _, hdeq2⟩ := whnf_core_sound H A1 (hF2 A1 hEV1 hDE1) hex2; rw [hDE1] at hdeq2
  exact ⟨hg2.trans hg1, fun a h1 h2 => (hAg1a a h1 h2).trans (hAg2a a h1 h2), fun a h1 h2 => (hAg1b a h1 h2).trans (hAg2b a h1 h2), Spec.IsDefEq.trans hdeq1 (Spec.IsDefEq.trans hStruct (Spec.IsDefEq.symm hdeq2))⟩
-- 4. Exact Decode & Real-Bytecode `PWP` Soundness of `spec_205` (`$r2_is_def_eq_cached`)
set_option maxRecDepth 16384 in
/-- Exact kernel-verified decode theorem for `$r2_is_def_eq_cached` (`spec_205`, 506 bytes). -/
theorem decode_r2_is_def_eq_cached {body : FuncBody} (hdec : Decode.decodeBody spec_205.rawBytes = some body) : body = body_r2_is_def_eq_cached := by
  let s0 := spec_205.rawBytes.drop 3; let s1 := s0.drop 144; let s2 := s1.drop 147; let s3 := s2.drop 209
  have hloc : Decode.decodeLocals spec_205.rawBytes = some (9, s0) := rfl; have hp1 : Decode.decodePrefix s0 48 80 = some (body_r2_is_def_eq_cached.instrs.extract 0 48, s1) := rfl
  have hp2 : Decode.decodePrefix s1 67 80 = some (body_r2_is_def_eq_cached.instrs.extract 48 115, s2) := rfl; have hp3 : Decode.decodePrefix s2 28 120 = some (body_r2_is_def_eq_cached.instrs.extract 115 143, s3) := rfl
  have hp4 : Decode.decodePrefix s3 1 80 = some (body_r2_is_def_eq_cached.instrs.extract 143 144, [0x0b]) := rfl
  obtain ⟨hnl, _, hd0⟩ := Decode.decodeBody_elim hdec hloc; obtain ⟨_, _, h1, hd1⟩ := Decode.decodeInstrs_of_decodePrefix hp1 hd0
  obtain ⟨_, _, h2, hd2⟩ := Decode.decodeInstrs_of_decodePrefix hp2 hd1; obtain ⟨_, _, h3, hd3⟩ := Decode.decodeInstrs_of_decodePrefix hp3 hd2
  obtain ⟨_, _, h4, hd4⟩ := Decode.decodeInstrs_of_decodePrefix hp4 hd3; have hr4 := decodeInstrs_end_0b hd4
  have hall : body_r2_is_def_eq_cached.instrs.extract 0 48 ++ (body_r2_is_def_eq_cached.instrs.extract 48 115 ++ (body_r2_is_def_eq_cached.instrs.extract 115 143 ++ (body_r2_is_def_eq_cached.instrs.extract 143 144 ++ []))) = body_r2_is_def_eq_cached.instrs := rfl
  have hin : body.instrs = body_r2_is_def_eq_cached.instrs := by rw [h1, h2, h3, h4, hr4, hall]
  cases body; change FuncBody.mk _ _ = FuncBody.mk 9 body_r2_is_def_eq_cached.instrs; simp only [FuncBody.mk.injEq]; exact ⟨hnl, hin⟩
/-- Purely syntactic Wasm32 bytecode environment for `$r2_is_def_eq_cached` (`spec_205`). -/
structure RealDefEqCachedBytecodeEnv (envM : ModuleEnv) : Prop extends RealDefEqCoreBytecodeEnv envM where
  h7 : envM FuncId.stat_inc = some spec_7
  h12 : envM FuncId.cache_epoch_for = some spec_12
  h13 : envM FuncId.cache_epoch_valid = some spec_13
  h205 : envM FuncId.r2_is_def_eq_cached = some spec_205
set_option maxRecDepth 8192 in
/-- **Zero-Axiom Mechanical Satisfiability**: `allKernelEnv` satisfies `RealDefEqCachedBytecodeEnv` by `rfl`. -/
theorem allKernelEnv_satisfies_realDefEqCachedBytecodeEnv : RealDefEqCachedBytecodeEnv allKernelEnv :=
  { allKernelEnv_satisfies_realDefEqCoreBytecodeEnv with h7 := rfl, h12 := rfl, h13 := rfl, h205 := rfl }
/-- Candid callee `PWP` contracts for `$r2_is_def_eq_cached` (`spec_205`) + `$r2_is_def_eq_core` (`spec_202`). -/
structure RealDefEqCachedCallees (envM : ModuleEnv) (env : VEnv) (lctx : VLctx) : Prop where
  hCore : RealDefEqCoreCallees envM env lctx DefEqCacheInv
  hCtxFor2 : ∀ {m g} (A : ArenaValid m g env lctx), DefEqCacheInv A → ∀ {a0 a1} {locs rest is Q}, (∀ m' g' (A' : ArenaValid m' g' env lctx) ck, DefEqStateExt DefEqCacheInv A A' → PWP envM is ⟨locs, g', m', ck :: rest⟩ Q) → PWP envM (.call FuncId.r2_ctx_for2 :: is) ⟨locs, g, m, a1 :: a0 :: rest⟩ Q
  hRedexRoot : DefEqPure1Spec envM env lctx DefEqCacheInv FuncId.r2_is_redex_root
private theorem spec7_raw : spec_7 = { numParams := 1, numResults := 0, rawBytes := rawBody_stat_inc } := rfl
private theorem spec12_raw : spec_12 = { numParams := 2, numResults := 1, rawBytes := rawBody_cache_epoch_for } := rfl
private theorem spec13_raw : spec_13 = { numParams := 1, numResults := 1, rawBytes := rawBody_cache_epoch_valid } := rfl
private theorem call_stat_inc_28_44 {envM} (B : RealDefEqCachedBytecodeEnv envM) {m g env lctx} (A : ArenaValid m g env lctx) (hI : DefEqCacheInv A) {addr : UInt32} (haddr : 28 ≤ addr.toNat ∧ addr.toNat + 4 ≤ 44) {locs rest is Q}
    (hk : ∀ m' (A' : ArenaValid m' g env lctx), DefEqStateExt DefEqCacheInv A A' → PWP envM is ⟨locs, g, m', rest⟩ Q) : PWP envM (.call FuncId.stat_inc :: is) ⟨locs, g, m, addr :: rest⟩ Q := by
  have h : envM FuncId.stat_inc = some { numParams := 1, numResults := 0, rawBytes := rawBody_stat_inc } := by rw [B.h7, spec7_raw]
  have hbd : addr.toNat + 4 ≤ m.sizeBytes := Nat.le_trans haddr.2 (Nat.le_trans (by decide) A.mem_size)
  pwp_call h decode_stat_inc (stat_inc_triple envM addr g m hbd (Nat.le_trans haddr.2 (by decide))); · rfl
  · rintro st1 ⟨hstk, hg, hsz, hdisj⟩ r hr; rw [hstk] at hr; simp only [takeResults, Option.some.injEq] at hr; subst hr; rw [hg]
    let A' := ArenaValid.of_whnf_scratch_mod A hsz (fun x hx => hdisj x (by unfold WhnfScratchRegion at hx; omega)) (fun _ _ _ _ _ => rfl)
    exact hk st1.mem A' ⟨⟨defEqCacheValid_of_disjoint_mod hI.1 A' rfl rfl rfl rfl (fun x hx => hdisj x (by unfold DefEqCacheRegion at hx; omega)), budget56Disjoint_of_core_agree hI.2 A' rfl rfl (fun a h1 _ => (hdisj a (by omega)).symm)⟩, rfl, fun _ h => ⟨h, rfl⟩⟩
private theorem call_cache_epoch_valid {envM} (B : RealDefEqCachedBytecodeEnv envM) {m g ep locs rest is Q} (hk : PWP envM is ⟨locs, g, m, boolToU32 (cacheEpochValid g ep) :: rest⟩ Q) : PWP envM (.call FuncId.cache_epoch_valid :: is) ⟨locs, g, m, ep :: rest⟩ Q := by
  have h : envM FuncId.cache_epoch_valid = some { numParams := 1, numResults := 1, rawBytes := rawBody_cache_epoch_valid } := by rw [B.h13, spec13_raw]
  pwp_call h decode_cache_epoch_valid (cache_epoch_valid_triple envM ep g m); · rfl
  · rintro st1 ⟨h1, h2, h3⟩ r hr; rw [h1] at hr; rw [h2, h3]; simp only [takeResults, Option.some.injEq] at hr; subst hr; exact hk
private theorem call_cache_epoch_for {envM} (B : RealDefEqCachedBytecodeEnv envM) {m g a b locs rest is Q} (hk : PWP envM is ⟨locs, g, m, cacheEpochFor g a b :: rest⟩ Q) : PWP envM (.call FuncId.cache_epoch_for :: is) ⟨locs, g, m, b :: a :: rest⟩ Q := by
  have h : envM FuncId.cache_epoch_for = some { numParams := 2, numResults := 1, rawBytes := rawBody_cache_epoch_for } := by rw [B.h12, spec12_raw]
  pwp_call h decode_cache_epoch_for (cache_epoch_for_triple envM a b g m); · rfl
  · rintro st1 ⟨h1, h2, h3⟩ r hr; rw [h1] at hr; rw [h2, h3]; simp only [takeResults, Option.some.injEq] at hr; subst hr; exact hk
private theorem packed_ne0_implies_res_ne0 (ep res : UInt32) (h : (((ep <<< 2) ||| (res + 1)) &&& 3) - 1 ≠ 0) : res ≠ 0 := by
  intro h0; subst h0; apply h
  have h1 : (((ep <<< 2) ||| (0 + 1)) &&& 3).toNat = 1 := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [UInt32.zero_add, UInt32.toNat_and, UInt32.toNat_or, UInt32.toNat_shiftLeft, Nat.testBit_and, Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, show (2 : UInt32).toNat % 32 = 2 by decide]
    match i with
    | 0 => simp [show (3 : UInt32).toNat = 3 from rfl, show (1 : UInt32).toNat = 1 from rfl]
    | 1 => simp [show (3 : UInt32).toNat = 3 from rfl, show (1 : UInt32).toNat = 1 from rfl, show ¬ (2 ≤ 1) by decide]; decide
    | n + 2 => have h3 : (3 : UInt32).toNat = 3 := rfl; rw [h3]; have h4 : 4 ≤ 2 ^ (n + 2) := Nat.pow_le_pow_right (n := 2) (by decide) (show 2 ≤ n + 2 by omega); simp [Nat.testBit_lt_two_pow (show 3 < 2 ^ (n + 2) by omega), Nat.testBit_lt_two_pow (show 1 < 2 ^ (n + 2) by omega)]
  have h2 : (((ep <<< 2) ||| (0 + 1)) &&& 3) = 1 := UInt32.toNat_inj.mp h1; rw [h2]; rfl
private theorem cache_hit_and5 {b1 b2 b3 b4 b5 : Bool} (h : (((boolToU32 b1 &&& boolToU32 b2) &&& (boolToU32 b3 &&& (boolToU32 b4 &&& boolToU32 b5))) != 0) = true) : b1 = true ∧ b2 = true ∧ b3 = true ∧ b4 = true ∧ b5 = true := by cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> simp [boolToU32] at h ⊢
private theorem setIdx_and4095_lt (x : UInt32) : (x &&& 4095).toNat < 4096 := by have : (x &&& 4095).toNat ≤ (4095 : UInt32).toNat := (by simpa [UInt32.toNat_and] using Nat.and_le_right (n := x.toNat) (m := (4095 : UInt32).toNat)); have h4095 : (4095 : UInt32).toNat = 4095 := rfl; omega
private theorem effAddr_eq {b off ea : UInt32} (h : effectiveAddr b off = some ea) : ea = b + off := by unfold effectiveAddr at h; split at h <;> cases h; exact UInt32.add_comm _ _
/-- **Flagship Theorem (`r2_is_def_eq_cached_pwp`)**: Full `PWP` soundness of the actual
    506-byte `Generated.Decoded.body_r2_is_def_eq_cached` (`spec_205`). -/
theorem r2_is_def_eq_cached_pwp {envM : ModuleEnv} {env : VEnv} {lctx : VLctx}
    (B : RealDefEqCachedBytecodeEnv envM) (C : RealDefEqCachedCallees envM env lctx)
    {m : ByteMem} {g : Nat → UInt32} (A : ArenaValid m g env lctx) (hI : DefEqCacheInv A)
    {e1 e2 isType : UInt32} (h1V : A.exprValid e1) (h2V : A.exprValid e2) :
    PWP envM body_r2_is_def_eq_cached.instrs ⟨initLocals [e1, e2, isType], g, m, []⟩ (DefEqCorePost DefEqCacheInv A e1 e2) := by
  dsimp only [body_r2_is_def_eq_cached]; apply pwp_i32Const
  refine call_stat_inc_28_44 B A hI (by decide) fun m1 A1 hE1 => ?_
  have hAfterBudget : ∀ {mB} (AB : ArenaValid mB g env lctx) (hEB : DefEqStateExt DefEqCacheInv A AB) (lB : Nat → UInt32),
      lB 0 = e1 → lB 1 = e2 → lB 2 = isType → PWP envM (body_r2_is_def_eq_cached.instrs.drop 7) ⟨lB, g, mB, []⟩ (DefEqCorePost DefEqCacheInv A e1 e2) := by
    intro mB AB hEB lB hl0 hl1 hl2; have ⟨h1VB, h1DB⟩ := hEB.2.2 e1 h1V; have ⟨h2VB, h2DB⟩ := hEB.2.2 e2 h2V
    have hAfterSwap : ∀ (a0 a1 : UInt32) (lS : Nat → UInt32), lS 0 = a0 → lS 1 = a1 → lS 2 = isType → AB.exprValid a0 → AB.exprValid a1 →
        (Spec.IsDefEq env lctx (AB.denoteExpr a0) (AB.denoteExpr a1) → Spec.IsDefEq env lctx (A.denoteExpr e1) (A.denoteExpr e2)) →
        PWP envM (body_r2_is_def_eq_cached.instrs.drop 23) ⟨lS, g, mB, [a1, a0]⟩ (DefEqCorePost DefEqCacheInv A e1 e2) := by
      intro a0 a1 lS hs0 hs1 hs2 ha0V ha1V hcl; dsimp only [body_r2_is_def_eq_cached, List.drop]
      refine C.hCtxFor2 AB hEB.1 fun m2 g2 A2 ck hE2 => ?_
      have hE02 := defEqStateExt_trans hEB hE2; have ⟨ha0V2, ha0D2⟩ := hE2.2.2 a0 ha0V; have ⟨ha1V2, ha1D2⟩ := hE2.2.2 a1 ha1V
      apply pwp_localSet; apply pwp_globalGet; apply pwp_localSet; apply pwp_localGet; apply pwp_i32Const; apply pwp_i32Mul; apply pwp_localGet; apply pwp_i32Const; apply pwp_i32Mul; apply pwp_i32Xor
      apply pwp_localGet; apply pwp_i32Const; apply pwp_i32Mul; apply pwp_i32Xor; apply pwp_localSet; apply pwp_localGet; apply pwp_localGet; apply pwp_i32Const; apply pwp_i32ShrU; apply pwp_i32Xor; apply pwp_i32Const; apply pwp_i32And; apply pwp_localSet
      apply pwp_i32Const; apply pwp_localGet; apply pwp_i32Const; apply pwp_i32Shl; apply pwp_i32Add; apply pwp_localSet; apply pwp_localGet; apply pwp_i32Const; apply pwp_i32Add; apply pwp_localSet
      let hHash : UInt32 := (a0 * 0x9E3779B1) ^^^ (a1 * 0x85EBCA6B) ^^^ (ck * 0xC2B2AE35)
      let setIdx : UInt32 := (hHash ^^^ (hHash >>> 16)) &&& 4095
      have hsetLt : setIdx.toNat < 4096 := setIdx_and4095_lt _
      have hsl0Eq : (0x37000000 : UInt32) + (setIdx <<< 5) = defEqSlotAddr setIdx 0 := by unfold defEqSlotAddr; have h0 : (0 : UInt32) <<< 4 = 0 := rfl; rw [h0, UInt32.add_zero]
      have hsl1Eq : (0x37000000 : UInt32) + (setIdx <<< 5) + 16 = defEqSlotAddr setIdx 1 := by unfold defEqSlotAddr; have h1 : (1 : UInt32) <<< 4 = 16 := rfl; rw [h1]
      have hHit : ∀ (way : UInt32) (hw : way.toNat < 2) (ea0 ea4 ea8 ea12 : UInt32), effectiveAddr (defEqSlotAddr setIdx way) 0 = some ea0 → effectiveAddr (defEqSlotAddr setIdx way) 4 = some ea4 →
          effectiveAddr (defEqSlotAddr setIdx way) 8 = some ea8 → effectiveAddr (defEqSlotAddr setIdx way) 12 = some ea12 → let pk := m2.read32 ea12
          (((boolToU32 (cacheEpochValid g2 (pk >>> 2)) &&& boolToU32 ((pk &&& 3) != 0)) &&& (boolToU32 (m2.read32 ea0 == a0) &&& (boolToU32 (m2.read32 ea4 == a1) &&& boolToU32 (m2.read32 ea8 == ck)))) != 0) = true →
          ((pk &&& 3) - 1 ≠ 0 → Spec.IsDefEq env lctx (A.denoteExpr e1) (A.denoteExpr e2)) := fun way hw ea0 ea4 ea8 ea12 h0 h4 _ h12 hcond hres => by
        have he0 : ea0 = defEqSlotAddr setIdx way := (effAddr_eq h0).trans (UInt32.add_zero _)
        have he4 : ea4 = defEqSlotAddr setIdx way + 4 := effAddr_eq h4; have he12 : ea12 = defEqSlotAddr setIdx way + 12 := effAddr_eq h12
        obtain ⟨hep, hne0, ha0E, ha1E, _⟩ := cache_hit_and5 hcond; rw [he12] at hep hne0 hres; rw [he0] at ha0E; rw [he4] at ha1E
        have heq0 : m2.read32 (defEqSlotAddr setIdx way) = a0 := beq_iff_eq.mp ha0E; have heq1 : m2.read32 (defEqSlotAddr setIdx way + 4) = a1 := beq_iff_eq.mp ha1E
        have hdeq := hE2.1.1 setIdx way hsetLt hw hep (fun h0 => by rw [h0] at hne0; cases hne0) hres (heq0.symm ▸ ha0V2) (heq1.symm ▸ ha1V2)
        rw [heq0, heq1, ha0D2, ha1D2] at hdeq; exact hcl hdeq
      have hCheckWay : ∀ (locSlot : Nat) (hne9 : locSlot ≠ 9) (way : UInt32) (hw : way.toNat < 2) (lW : Nat → UInt32) (restIs : List Instr),
          lW 0 = a0 → lW 1 = a1 → lW 8 = ck → lW locSlot = defEqSlotAddr setIdx way →
          (∀ pk, PWP envM restIs ⟨setAt lW 9 pk, g2, m2, []⟩ (DefEqCorePost DefEqCacheInv A e1 e2)) →
          PWP envM (.localGet locSlot :: .i32Load 2 12 :: .localSet 9 :: .localGet 9 :: .i32Const 2 :: .i32ShrU :: .call FuncId.cache_epoch_valid ::
            .localGet 9 :: .i32Const 3 :: .i32And :: .i32Const 0 :: .i32Ne :: .i32And :: .localGet locSlot :: .i32Load 2 0 :: .localGet 0 :: .i32Eq ::
            .localGet locSlot :: .i32Load 2 4 :: .localGet 1 :: .i32Eq :: .localGet locSlot :: .i32Load 2 8 :: .localGet 8 :: .i32Eq ::
            .i32And :: .i32And :: .i32And :: .ifElse .empty [.i32Const 32, .call FuncId.stat_inc, .localGet 9, .i32Const 3, .i32And, .i32Const 1, .i32Sub, .ret] [] :: restIs)
            ⟨lW, g2, m2, []⟩ (DefEqCorePost DefEqCacheInv A e1 e2) := by
        intro locSlot hne9 way hw lW restIs hw0 hw1 hw8 hwS hMiss
        apply pwp_localGet; apply pwp_i32Load; intro ea12 hea12 _; apply pwp_localSet; apply pwp_localGet; apply pwp_i32Const; apply pwp_i32ShrU; refine call_cache_epoch_valid B ?_
        apply pwp_localGet; apply pwp_i32Const; apply pwp_i32And; apply pwp_i32Const; apply pwp_i32Ne; apply pwp_i32And
        apply pwp_localGet; apply pwp_i32Load; intro ea0 hea0 _; apply pwp_localGet; apply pwp_i32Eq
        apply pwp_localGet; apply pwp_i32Load; intro ea4 hea4 _; apply pwp_localGet; apply pwp_i32Eq
        apply pwp_localGet; apply pwp_i32Load; intro ea8 hea8 _; apply pwp_localGet; apply pwp_i32Eq; apply pwp_i32And; apply pwp_i32And; apply pwp_i32And; apply pwp_ifElse
        · intro hcond
          have hS9 : setAt lW 9 (m2.read32 ea12) locSlot = defEqSlotAddr setIdx way := by simp [setAt, beq_false_of_ne hne9, hwS]
          rw [hwS] at hea12; rw [hS9] at hea0 hea4 hea8
          rw [show setAt lW 9 (m2.read32 ea12) 0 = a0 by simp [setAt, hw0], show setAt lW 9 (m2.read32 ea12) 1 = a1 by simp [setAt, hw1], show setAt lW 9 (m2.read32 ea12) 8 = ck by simp [setAt, hw8], show setAt lW 9 (m2.read32 ea12) 9 = m2.read32 ea12 by simp [setAt]] at hcond
          apply pwp_i32Const; refine call_stat_inc_28_44 B A2 hE2.1 (by decide) fun mH AH hEH => ?_; pwp_vcg
          exact ⟨Or.inr rfl, AH, _, defEqStateExt_trans hE02 hEH, rfl, hHit way hw ea0 ea4 ea8 ea12 hea0 hea4 hea8 hea12 hcond⟩
        · intro _; apply pwp_nil; exact hMiss (m2.read32 ea12)
      refine hCheckWay 5 (by decide) 0 (by decide) _ _ (by simp [setAt, hs0]) (by simp [setAt, hs1]) (by simp [setAt]) (by simp [setAt, hs0, hs1]; exact hsl0Eq) fun _ => ?_
      refine hCheckWay 6 (by decide) 1 (by decide) _ _ (by simp [setAt, hs0]) (by simp [setAt, hs1]) (by simp [setAt]) (by simp [setAt, hs0, hs1]; exact hsl1Eq) fun _ => ?_
      have hAfterHook : ∀ {mK gK} (AK : ArenaValid mK gK env lctx) (hEK : DefEqStateExt DefEqCacheInv A2 AK) (lK : Nat → UInt32) (r0 : UInt32),
          lK 0 = a0 → lK 1 = a1 → lK 2 = isType → lK 5 = defEqSlotAddr setIdx 0 → lK 6 = defEqSlotAddr setIdx 1 → lK 11 = r0 →
          (toInt32 r0 ≥ 0 → r0 ≠ 0 → Spec.IsDefEq env lctx (AK.denoteExpr a0) (AK.denoteExpr a1)) →
          PWP envM (body_r2_is_def_eq_cached.instrs.drop 123) ⟨lK, gK, mK, []⟩ (DefEqCorePost DefEqCacheInv A e1 e2) := by
        intro mK gK AK hEK lK r0 hk0 hk1 hk2 hk5 hk6 hk11 hr0; dsimp only [body_r2_is_def_eq_cached, List.drop]
        have hE0K := defEqStateExt_trans hE02 hEK; have ⟨ha0VK, ha0DK⟩ := hEK.2.2 a0 ha0V2; have ⟨ha1VK, ha1DK⟩ := hEK.2.2 a1 ha1V2
        have hAfterCore : ∀ {mC gC} (AC : ArenaValid mC gC env lctx) (hEC : DefEqStateExt DefEqCacheInv AK AC) (lC : Nat → UInt32) (res : UInt32),
            lC 0 = a0 → lC 1 = a1 → lC 5 = defEqSlotAddr setIdx 0 → lC 6 = defEqSlotAddr setIdx 1 → lC 11 = res →
            (res ≠ 0 → Spec.IsDefEq env lctx (AK.denoteExpr a0) (AK.denoteExpr a1)) →
            PWP envM (body_r2_is_def_eq_cached.instrs.drop 127) ⟨lC, gC, mC, []⟩ (DefEqCorePost DefEqCacheInv A e1 e2) := by
          intro mC gC AC hEC lC res hc0 hc1 hc5 hc6 hc11 hresSound; dsimp only [body_r2_is_def_eq_cached, List.drop]
          have hE0C := defEqStateExt_trans hE0K hEC
          have hresEq : res ≠ 0 → Spec.IsDefEq env lctx (A.denoteExpr e1) (A.denoteExpr e2) := fun hnz => by
            have h := hresSound hnz; rw [ha0DK, ha1DK, ha0D2, ha1D2] at h; exact hcl h
          apply pwp_localGet; apply pwp_i32Const; apply pwp_i32Load; intro _ _ _; apply pwp_i32Const; apply pwp_i32Ne; apply pwp_i32Or
          apply pwp_localGet; apply pwp_i32Eqz; apply pwp_localGet; apply pwp_localGet; rw [hc0, hc1]
          refine C.hCtxFor2 AC hEC.1 fun mW gW AW _ hEW => ?_
          have hE0W := defEqStateExt_trans hE0C hEW; have ⟨ha0VC, ha0DC⟩ := hEC.2.2 a0 ha0VK; have ⟨ha1VC, ha1DC⟩ := hEC.2.2 a1 ha1VK
          have ⟨ha0VW, ha0DW0⟩ := hEW.2.2 a0 ha0VC; have ⟨ha1VW, ha1DW0⟩ := hEW.2.2 a1 ha1VC
          have ha0DW : AW.denoteExpr a0 = AK.denoteExpr a0 := ha0DW0.trans ha0DC; have ha1DW : AW.denoteExpr a1 = AK.denoteExpr a1 := ha1DW0.trans ha1DC
          apply pwp_localGet; apply pwp_i32Eq; apply pwp_i32Or; apply pwp_i32And; apply pwp_ifElse
          · intro _; apply pwp_localGet; apply pwp_localGet; rw [hc0, hc1]
            refine call_cache_epoch_for B ?_
            apply pwp_localSet; apply pwp_localGet; apply pwp_i32Const; apply pwp_i32Shl; apply pwp_localGet; apply pwp_i32Const; apply pwp_i32Add; apply pwp_i32Or; apply pwp_localSet
            let ep := cacheEpochFor gW a0 a1; let pk := (ep <<< 2) ||| (res + 1)
            have hWrite4 : ∀ {mT} (AT : ArenaValid mT gW env lctx) (hET : DefEqStateExt DefEqCacheInv AW AT) (way : UInt32) (hw : way.toNat < 2) (lT : Nat → UInt32),
                lT 0 = a0 → lT 1 = a1 → lT 9 = pk → lT 10 = defEqSlotAddr setIdx way → lT 11 = res →
                PWP envM [.localGet 10, .localGet 0, .i32Store 2 0, .localGet 10, .localGet 1, .i32Store 2 4, .localGet 10, .localGet 8, .i32Store 2 8, .localGet 10, .localGet 9, .i32Store 2 12]
                  ⟨lT, gW, mT, []⟩ (fun c st1 => match c with
                    | .normal => PWP envM [.localGet 11] st1 (DefEqCorePost DefEqCacheInv A e1 e2) | .br 0 => PWP envM [.localGet 11] st1 (DefEqCorePost DefEqCacheInv A e1 e2)
                    | .br (d + 1) => DefEqCorePost DefEqCacheInv A e1 e2 (.br d) st1 | .ret => DefEqCorePost DefEqCacheInv A e1 e2 .ret st1) := by
              intro mT AT hET way hw lT ht0 ht1 ht9 ht10 ht11
              apply pwp_localGet; apply pwp_localGet; apply pwp_i32Store; intro ea0 hea0 _ mS1 hmS1; apply pwp_localGet; apply pwp_localGet; apply pwp_i32Store; intro ea4 hea4 _ mS2 hmS2
              apply pwp_localGet; apply pwp_localGet; apply pwp_i32Store; intro ea8 hea8 _ mS3 hmS3; apply pwp_localGet; apply pwp_localGet; apply pwp_i32Store; intro ea12 hea12 _ mS4 hmS4
              rw [ht10] at hea0 hea4 hea8 hea12; rw [ht0] at hmS1; rw [ht1] at hmS2; rw [ht9] at hmS4
              have h0e : ea0 = defEqSlotAddr setIdx way := (effAddr_eq hea0).trans (UInt32.add_zero _)
              have h4e : ea4 = defEqSlotAddr setIdx way + 4 := effAddr_eq hea4; have h8e : ea8 = defEqSlotAddr setIdx way + 8 := effAddr_eq hea8; have h12e : ea12 = defEqSlotAddr setIdx way + 12 := effAddr_eq hea12
              subst h0e h4e h8e h12e; have ⟨_, ha0DT⟩ := hET.2.2 a0 ha0VW; have ⟨_, ha1DT⟩ := hET.2.2 a1 ha1VW
              have hSoundPk : (pk &&& 3) ≠ 0 → (pk &&& 3) - 1 ≠ 0 → AT.exprValid a0 → AT.exprValid a1 → Spec.IsDefEq env lctx (AT.denoteExpr a0) (AT.denoteExpr a1) := fun _ hpk _ _ => by
                have h := hresSound (packed_ne0_implies_res_ne0 ep res hpk); rw [ha0DT, ha1DT, ha0DW, ha1DW]; exact h
              obtain ⟨hsz4, hdisj4, hC4⟩ := defEqCache_write_slot_preserves AT hET.1.1 hsetLt hw hmS1 hmS2 hmS3 hmS4 hSoundPk
              let AS4 := ArenaValid.of_whnf_scratch_mod AT hsz4 (fun x hx => hdisj4 x (fun hc => hx (defEqCacheRegion_sub_scratch hc))) (fun _ _ _ _ _ => rfl)
              have hB4 : Budget56Disjoint AS4 := budget56Disjoint_of_core_agree hET.1.2 AS4 rfl rfl (fun a _ h2 => (hdisj4 a (by unfold DefEqCacheRegion; omega)).symm)
              apply pwp_nil; apply pwp_localGet; apply pwp_nil; rw [ht11]; exact ⟨Or.inl rfl, AS4, res, defEqStateExt_trans hE0W (defEqStateExt_trans hET ⟨⟨hC4 AS4 rfl rfl, hB4⟩, rfl, fun _ h => ⟨h, rfl⟩⟩), rfl, hresEq⟩
            apply pwp_localGet; apply pwp_i32Load; intro _ _ _; apply pwp_i32Const; apply pwp_i32ShrU; refine call_cache_epoch_valid B ?_; apply pwp_i32Eqz; apply pwp_ifElse
            · intro _; apply pwp_localGet; apply pwp_localSet; apply pwp_nil; exact hWrite4 AW (defEqStateExt_refl AW hEW.1) 0 (by decide) _ (by simp [setAt, hc0]) (by simp [setAt, hc1]) (by simp [setAt, hc11, pk, ep]) (by simp [setAt, hc5]) (by simp [setAt, hc11])
            · intro _; apply pwp_localGet; apply pwp_i32Load; intro _ _ _; apply pwp_i32Const; apply pwp_i32ShrU; refine call_cache_epoch_valid B ?_; apply pwp_i32Eqz; apply pwp_ifElse
              · intro _; apply pwp_localGet; apply pwp_localSet; apply pwp_nil; apply pwp_nil; exact hWrite4 AW (defEqStateExt_refl AW hEW.1) 1 (by decide) _ (by simp [setAt, hc0]) (by simp [setAt, hc1]) (by simp [setAt, hc11, pk, ep]) (by simp [setAt, hc6]) (by simp [setAt, hc11])
              · intro _; apply pwp_localGet; apply pwp_localGet; apply pwp_i64Load; intro eaL0 heaL0 _; apply pwp_i64Store; intro eaS0 heaS0 _ mC1 hmC1
                apply pwp_localGet; apply pwp_localGet; apply pwp_i64Load; intro eaL8 heaL8 _; apply pwp_i64Store; intro eaS8 heaS8 _ mC2 hmC2; apply pwp_localGet; apply pwp_localSet; apply pwp_nil; apply pwp_nil
                simp only [setAt, show (5 == 9) = false from rfl, show (5 == 7) = false from rfl, show (6 == 9) = false from rfl, show (6 == 7) = false from rfl, hc5, hc6] at heaL0 heaS0 heaL8 heaS8
                have hL0 : eaL0 = defEqSlotAddr setIdx 0 := (effAddr_eq heaL0).trans (UInt32.add_zero _); have hS0 : eaS0 = defEqSlotAddr setIdx 1 := (effAddr_eq heaS0).trans (UInt32.add_zero _)
                have hL8 : eaL8 = defEqSlotAddr setIdx 0 + 8 := effAddr_eq heaL8; have hS8 : eaS8 = defEqSlotAddr setIdx 1 + 8 := effAddr_eq heaS8; subst hL0 hS0 hL8 hS8
                obtain ⟨hszC, hdisjC, hCC⟩ := defEqCache_copy_slot_preserves AW hEW.1.1 hsetLt hmC1 hmC2
                let AC2 := ArenaValid.of_whnf_scratch_mod AW hszC (fun x hx => hdisjC x (fun hc => hx (defEqCacheRegion_sub_scratch hc))) (fun _ _ _ _ _ => rfl)
                have hBC : Budget56Disjoint AC2 := budget56Disjoint_of_core_agree hEW.1.2 AC2 rfl rfl (fun a _ h2 => (hdisjC a (by unfold DefEqCacheRegion; omega)).symm)
                exact hWrite4 AC2 ⟨⟨hCC AC2 rfl rfl, hBC⟩, rfl, fun _ h => ⟨h, rfl⟩⟩ 0 (by decide) _ (by simp [setAt, hc0]) (by simp [setAt, hc1]) (by simp [setAt, hc11, pk, ep]) (by simp [setAt, hc5]) (by simp [setAt, hc11])
          · intro _; apply pwp_nil; apply pwp_localGet; apply pwp_nil; rw [hc11]; exact ⟨Or.inl rfl, AW, res, hE0W, rfl, hresEq⟩
        apply pwp_localGet; apply pwp_i32Const; apply pwp_i32LtS; apply pwp_ifElse
        · intro _; apply pwp_globalGet; apply pwp_i32Const; apply pwp_i32Add; apply pwp_globalSet
          let gInc := setAt gK 37 (gK 37 + 1)
          let AInc := ArenaValid.of_budget56_g37_mod (g' := gInc) AK hEK.1.2 rfl (fun _ _ => rfl) (fun i hi => by dsimp only [gInc, setAt]; rw [beq_false_of_ne hi]; rfl)
          have hIInc : DefEqCacheInv AInc := ⟨defEqCacheValid_of_disjoint_mod hEK.1.1 AInc rfl rfl rfl rfl (fun _ _ => rfl), budget56Disjoint_of_core_agree hEK.1.2 AInc rfl rfl (fun _ _ _ => rfl)⟩
          apply pwp_localGet; apply pwp_localGet; apply pwp_localGet; rw [hk0, hk1, hk2]
          refine pwp_call_of_decode_elim B.h202 (fun _ => decode_r2_is_def_eq_core) rfl (r2_is_def_eq_core_pwp B.toRealDefEqCoreBytecodeEnv C.hCore AInc hIInc ha0VK ha1VK) ?_
          rintro stCore ⟨ACore, res, hECore, hstkC, hresSound⟩ rv hrv; rw [hstkC, show spec_202.numResults = 1 from rfl] at hrv; simp only [takeResults, Option.some.injEq] at hrv; subst hrv
          apply pwp_localSet; apply pwp_globalGet; apply pwp_i32Const; apply pwp_i32Sub; apply pwp_globalSet; apply pwp_nil
          let gDec := setAt stCore.globals 37 (stCore.globals 37 - 1)
          have hgDec37 : gDec 37 = gK 37 := by
            have h37 : stCore.globals 37 = gK 37 + 1 := hECore.2.1.trans rfl
            change (if (37 == 37) = true then stCore.globals 37 - 1 else stCore.globals 37) = gK 37; simp only [beq_self_eq_true, ↓reduceIte, h37]; exact UInt32.eq_of_toBitVec_eq (by simp)
          let ADec := ArenaValid.of_budget56_g37_mod (g' := gDec) ACore hECore.1.2 rfl (fun _ _ => rfl) (fun i hi => by dsimp only [gDec, setAt]; rw [beq_false_of_ne hi]; rfl)
          have hIDec : DefEqCacheInv ADec := ⟨defEqCacheValid_of_disjoint_mod hECore.1.1 ADec rfl rfl rfl rfl (fun _ _ => rfl), budget56Disjoint_of_core_agree hECore.1.2 ADec rfl rfl (fun _ _ _ => rfl)⟩
          exact hAfterCore ADec ⟨hIDec, hgDec37, hECore.2.2⟩ _ res (by simp [setAt, hk0]) (by simp [setAt, hk1]) (by simp [setAt, hk5]) (by simp [setAt, hk6]) (by simp [setAt]) hresSound
        · intro hltF; apply pwp_nil; rw [hk11] at hltF
          have hge0 : toInt32 r0 ≥ 0 := by
            have h0 : toInt32 0 = 0 := rfl
            have hnot : ¬ (toInt32 r0 < toInt32 0) := fun h => by have hd : decide (toInt32 r0 < toInt32 0) = true := decide_eq_true h; simp [hd, boolToU32] at hltF
            omega
          exact hAfterCore AK (defEqStateExt_refl AK hEK.1) lK r0 hk0 hk1 hk5 hk6 hk11 (hr0 hge0)
      apply pwp_i32Const; apply pwp_localSet; apply pwp_localGet; apply pwp_i32Eqz; apply pwp_globalGet; apply pwp_i32Eqz; apply pwp_i32And; apply pwp_ifElse
      · intro _; apply pwp_localGet; refine C.hRedexRoot A2 hE2.1 fun mR1 gR1 AR1 _ hER1 => ?_
        apply pwp_localGet; refine C.hRedexRoot AR1 hER1.1 fun mR2 gR2 AR2 _ hER2 => ?_; apply pwp_i32Or; apply pwp_ifElse
        · intro _; apply pwp_localGet; apply pwp_localGet; apply pwp_i32Const
          have hER12 := defEqStateExt_trans hER1 hER2; have ⟨ha0VR, _⟩ := hER12.2.2 a0 ha0V2; have ⟨ha1VR, _⟩ := hER12.2.2 a1 ha1V2
          simp only [setAt, hs0, hs1, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
          refine C.hCore.hNbeTryDefEq AR2 hER2.1 ha0VR ha1VR fun mN gN AN rN hEN hrN => ?_
          apply pwp_localSet; apply pwp_nil; apply pwp_nil
          exact hAfterHook AN (defEqStateExt_trans hER12 hEN) _ rN (by simp [setAt, hs0]) (by simp [setAt, hs1]) (by simp [setAt, hs2]) (by simp [setAt, hs0, hs1]; exact hsl0Eq) (by simp [setAt, hs0, hs1]; exact hsl1Eq) (by simp [setAt]) (fun hge hnz => by rw [(hEN.2.2 a0 ha0VR).2, (hEN.2.2 a1 ha1VR).2]; exact hrN hge hnz)
        · intro _; apply pwp_nil; apply pwp_nil
          exact hAfterHook AR2 (defEqStateExt_trans hER1 hER2) _ 0xFFFFFFFF (by simp [setAt, hs0]) (by simp [setAt, hs1]) (by simp [setAt, hs2]) (by simp [setAt, hs0, hs1]; exact hsl0Eq) (by simp [setAt, hs0, hs1]; exact hsl1Eq) (by simp [setAt]) (fun hge => absurd hge (by decide))
      · intro _; apply pwp_nil
        exact hAfterHook A2 (defEqStateExt_refl A2 hE2.1) _ 0xFFFFFFFF (by simp [setAt, hs0]) (by simp [setAt, hs1]) (by simp [setAt, hs2]) (by simp [setAt, hs0, hs1]; exact hsl0Eq) (by simp [setAt, hs0, hs1]; exact hsl1Eq) (by simp [setAt]) (fun hge => absurd hge (by decide))
    dsimp only [body_r2_is_def_eq_cached, List.drop]; pwp_vcg
    · rename_i heq; rw [hl0, hl1] at heq; exact ⟨Or.inr rfl, AB, 1, hEB, rfl, fun _ => by rw [beq_iff_eq.mp heq]; exact Spec.IsDefEq.refl _⟩
    · exact ⟨Or.inr rfl, AB, 0, hEB, rfl, fun h => absurd rfl h⟩
    · rw [hl0, hl1]; exact hAfterSwap e2 e1 _ (by simp [setAt]) (by simp [setAt]) (by simp [setAt, hl2]) h2VB h1VB (fun h => by rw [h1DB, h2DB] at h; exact Spec.IsDefEq.symm h)
    · rw [hl0, hl1]; exact hAfterSwap e1 e2 _ hl0 hl1 hl2 h1VB h2VB (fun h => by rw [h1DB, h2DB] at h; exact h)
  apply pwp_i32Const; apply pwp_i32Load; intro _ _ _; apply pwp_localSet; apply pwp_localGet; apply pwp_ifElse
  · intro _; apply pwp_localGet; apply pwp_i32Const; apply pwp_i32LeU; apply pwp_ifElse
    · intro _; apply pwp_i32Const; apply pwp_ret; exact ⟨Or.inr rfl, A1, 0, hE1, rfl, fun h => absurd rfl h⟩
    · intro _; apply pwp_nil; apply pwp_i32Const; apply pwp_localGet; apply pwp_i32Const; apply pwp_i32Sub; apply pwp_i32Store
      intro ea hea _ mB hmB; have hea56 : ea = 56 := Option.some.inj (hea.symm.trans (by decide)); subst hea56
      have hdisj56 : ∀ x : UInt32, ¬ (56 ≤ x.toNat ∧ x.toNat < 60) → mB.read8 x = m1.read8 x := fun x hx => ByteMem.read8_store32_disjoint hmB (by decide) (by have : (56 : UInt32).toNat = 56 := rfl; omega)
      let AB := ArenaValid.of_budget56_g37_mod A1 hE1.1.2 (ByteMem.store32_sizeBytes hmB) hdisj56 (fun _ _ => rfl)
      have hIB : DefEqCacheInv AB := ⟨defEqCacheValid_of_disjoint_mod hE1.1.1 AB rfl rfl rfl rfl (fun x hx => hdisj56 x (by unfold DefEqCacheRegion at hx; omega)),
        budget56Disjoint_of_core_agree hE1.1.2 AB rfl rfl (fun a h1 _ => (hdisj56 a (by omega)).symm)⟩
      apply pwp_nil; exact hAfterBudget AB (defEqStateExt_trans hE1 ⟨hIB, rfl, fun _ h => ⟨h, rfl⟩⟩) _ (by simp [setAt, initLocals]) (by simp [setAt, initLocals]) (by simp [setAt, initLocals])
  · intro _; apply pwp_nil; exact hAfterBudget A1 hE1 _ (by simp [setAt, initLocals]) (by simp [setAt, initLocals]) (by simp [setAt, initLocals])
-- 5. Top-Level Contracts: `defEqCachedContract_of_bytecode`, `is_def_eq_sound`, `is_def_eq_types_sound`
def RealDefEqCachedContract (envM : ModuleEnv) (env : VEnv) (lctx : VLctx) : Prop :=
  (∀ spec, envM FuncId.r2_is_def_eq_cached = some spec → spec.numParams = 3 ∧ spec.numResults = 1) ∧
  ∀ f m g (A : ArenaValid m g env lctx) (_ : DefEqCacheInv A) (e1 e2 isType r : UInt32) spec body cc st',
    envM FuncId.r2_is_def_eq_cached = some spec → Decode.decodeBody spec.rawBytes = some body →
    A.exprValid e1 → A.exprValid e2 → byteEvalInstrs envM f body.instrs ⟨initLocals [e1, e2, isType], g, m, []⟩ = .ok cc st' →
    takeResults spec.numResults st'.stack = some [r] → r ≠ 0 →
    (∃ A' : ArenaValid st'.mem st'.globals env lctx, DefEqStateExt DefEqCacheInv A A') ∧ Spec.IsDefEq env lctx (A.denoteExpr e1) (A.denoteExpr e2)
/-- **Real-Bytecode `DefEqCachedContract` Constructor** (`CheckAxioms.lean` target): real `spec_205` + real `spec_202`. -/
theorem defEqCachedContract_of_bytecode {envM : ModuleEnv} {env : VEnv} {lctx : VLctx} (B : RealDefEqCachedBytecodeEnv envM) (C : RealDefEqCachedCallees envM env lctx) : RealDefEqCachedContract envM env lctx := by
  refine ⟨fun spec henv => by rw [B.h205] at henv; cases henv; exact ⟨rfl, rfl⟩, fun f m g A hI e1 e2 isType r spec body cc st' henv hdec h1V h2V hev htk hr => ?_⟩
  rw [B.h205] at henv; cases henv; have hbd := decode_r2_is_def_eq_cached hdec; subst hbd
  obtain ⟨_, A', res, hExt, hstk, hdeq⟩ := r2_is_def_eq_cached_pwp B C A hI h1V h2V f cc st' hev
  rw [hstk] at htk; dsimp only [spec_205, takeResults] at htk; cases htk; exact ⟨⟨A', hExt⟩, hdeq hr⟩
private theorem is_def_eq_wrapper_sound {envM : ModuleEnv} {env : VEnv} {lctx : VLctx} (B : RealDefEqCachedBytecodeEnv envM) (C : RealDefEqCachedCallees envM env lctx)
    {f : Nat} {m m' : ByteMem} {g g' : Nat → UInt32} (A : ArenaValid m g env lctx) (hI : DefEqCacheInv A) {raw : List UInt8} {isType e1 e2 r : UInt32}
    (hdecW : Decode.decodeBody raw = some ⟨0, [.localGet 0, .localGet 1, .i32Const isType, .call FuncId.r2_is_def_eq_cached]⟩)
    (h1V : A.exprValid e1) (h2V : A.exprValid e2) (hr : r ≠ 0) (hex : byteExecRaw envM f raw [e1, e2] g m = some ([r], g', m')) :
    (∃ A' : ArenaValid m' g' env lctx, DefEqStateExt DefEqCacheInv A A') ∧ Spec.IsDefEq env lctx (A.denoteExpr e1) (A.denoteExpr e2) := by
  have hp : PWP envM [.localGet 0, .localGet 1, .i32Const isType, .call FuncId.r2_is_def_eq_cached] ⟨initLocals [e1, e2], g, m, []⟩ (DefEqCorePost DefEqCacheInv A e1 e2) := by
    apply pwp_localGet; apply pwp_localGet; apply pwp_i32Const
    refine pwp_call_of_decode_elim B.h205 (fun _ => decode_r2_is_def_eq_cached) rfl (r2_is_def_eq_cached_pwp B C A hI h1V h2V) ?_
    rintro st1 ⟨A', res, hExt, hstk, hdeq⟩ rv hrv; rw [hstk] at hrv; dsimp only [spec_205, takeResults] at hrv; cases hrv; apply pwp_nil; exact ⟨Or.inl rfl, A', res, hExt, rfl, hdeq⟩
  unfold byteExecRaw at hex; rw [hdecW] at hex; dsimp only at hex
  cases hev : byteEvalInstrs envM f [.localGet 0, .localGet 1, .i32Const isType, .call FuncId.r2_is_def_eq_cached] ⟨initLocals [e1, e2], g, m, []⟩ with
  | trap => rw [hev] at hex; cases hex
  | ok cc st' =>
    rw [hev] at hex; obtain ⟨_, A', res, hExt, hstk, hdeq⟩ := hp f cc st' hev
    cases cc with | br _ => cases hex | normal | ret => simp only [Option.some.injEq, Prod.mk.injEq] at hex; obtain ⟨h1, rfl, rfl⟩ := hex; rw [hstk] at h1; cases h1; exact ⟨⟨A', hExt⟩, hdeq hr⟩
/-- **Top-Level `$is_def_eq` (`spec_203`) Soundness** (`CheckAxioms.lean` target): real `rawBody_is_def_eq` → real `spec_205` → real `spec_202`. -/
theorem is_def_eq_sound {envM : ModuleEnv} {env : VEnv} {lctx : VLctx} (B : RealDefEqCachedBytecodeEnv envM) (C : RealDefEqCachedCallees envM env lctx)
    {f : Nat} {m m' : ByteMem} {g g' : Nat → UInt32} (A : ArenaValid m g env lctx) (hI : DefEqCacheInv A) {e1 e2 r : UInt32} (h1V : A.exprValid e1) (h2V : A.exprValid e2) (hr : r ≠ 0) (hex : byteExecRaw envM f rawBody_is_def_eq [e1, e2] g m = some ([r], g', m')) :
    (∃ A' : ArenaValid m' g' env lctx, DefEqStateExt DefEqCacheInv A A') ∧ Spec.IsDefEq env lctx (A.denoteExpr e1) (A.denoteExpr e2) := is_def_eq_wrapper_sound B C A hI Proofs.VerticalF3.decode_is_def_eq h1V h2V hr hex
/-- **Top-Level `$is_def_eq_types` (`spec_204`) Soundness**: real `rawBody_is_def_eq_types` → real `spec_205` → real `spec_202`. -/
theorem is_def_eq_types_sound {envM : ModuleEnv} {env : VEnv} {lctx : VLctx} (B : RealDefEqCachedBytecodeEnv envM) (C : RealDefEqCachedCallees envM env lctx)
    {f : Nat} {m m' : ByteMem} {g g' : Nat → UInt32} (A : ArenaValid m g env lctx) (hI : DefEqCacheInv A) {e1 e2 r : UInt32} (h1V : A.exprValid e1) (h2V : A.exprValid e2) (hr : r ≠ 0) (hex : byteExecRaw envM f rawBody_is_def_eq_types [e1, e2] g m = some ([r], g', m')) :
    (∃ A' : ArenaValid m' g' env lctx, DefEqStateExt DefEqCacheInv A A') ∧ Spec.IsDefEq env lctx (A.denoteExpr e1) (A.denoteExpr e2) := is_def_eq_wrapper_sound B C A hI Proofs.VerticalF3.decode_is_def_eq_types h1V h2V hr hex
end Proofs.WhnfDefEqSound
