import Proofs.Completeness.DefEqComplete

/-!
  `Proofs.Completeness.WhnfCacheFrame` — `ArenaValid`, `ArenaBudget`, and `CompleteState`
  Frame Preservation Across WHNF L1 (`[0x35000000, 0x35040000)`), WHNF L2
  (`[0x36400000, 0x36C00000)`), and `WhnfScratchRegion` Writes.
-/

namespace Proofs.Completeness

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated.Vertical Generated.All
open Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf Proofs.VerticalMid
open VerticalSoundness Proofs.VerticalF2 VerticalSoundnessF2
open Proofs.VerticalF3 VerticalSoundnessF3 Proofs.DeclAlloc Proofs.ArenaAlloc
open Proofs.InitValid Proofs.WhnfDefEqSound

/-- Combined WHNF L1 (`[0x35000000, 0x35040000)`) + L2 (`[0x36400000, 0x36C00000)`) +
    `WhnfScratchRegion` write mask, strictly disjoint from all `CompleteState` regions. -/
def WhnfAllCacheRegion (a : Nat) : Prop :=
  WhnfScratchRegion a ∨ (0x35000000 ≤ a ∧ a < 0x35040000) ∨ (0x36400000 ≤ a ∧ a < 0x36C00000)

/-- Frame preservation of `ArenaValid` across writes to `WhnfAllCacheRegion` and scratch globals,
    using `CompleteState`'s `hConstLo`/`hDeclLo` bounds (`≤ exprAddr (g 3) < 0x35000000`). -/
def arenaValid_of_whnf_all_cache_write {m m' : ByteMem} {g g' : Nat → UInt32} {envV : VEnv}
    (S : CompleteState m g envV) (hsize : m'.sizeBytes = m.sizeBytes)
    (hmem : ∀ x : UInt32, ¬ WhnfAllCacheRegion x.toNat → m'.read8 x = m.read8 x)
    (hglob : ∀ i : Nat, i ≠ 9 → i ≠ 10 → i ≠ 33 → i ≠ 34 → g' i = g i) :
    ArenaValid m' g' envV [] := by
  let A := S.f3.arena
  have hcore : memAgreeOn m m' 0x2C 0x35000000 := fun a h1 h2 => (hmem a (by unfold WhnfAllCacheRegion WhnfScratchRegion; omega)).symm
  have hsort : memAgreeOn m m' 0x35201800 0x35202000 := fun a h1 h2 => (hmem a (by unfold WhnfAllCacheRegion WhnfScratchRegion; omega)).symm
  have hinfer : memAgreeOn m m' 0x36000000 0x36040000 := fun a h1 h2 => (hmem a (by unfold WhnfAllCacheRegion WhnfScratchRegion; omega)).symm
  have hlctx : memAgreeOn m m' 0x39000000 0x3A000000 := fun a h1 h2 => (hmem a (by unfold WhnfAllCacheRegion WhnfScratchRegion; omega)).symm
  have hg2 := hglob 2 (by decide) (by decide) (by decide) (by decide); have hg5 := hglob 5 (by decide) (by decide) (by decide) (by decide)
  have hg6 := hglob 6 (by decide) (by decide) (by decide) (by decide); have hg7 := hglob 7 (by decide) (by decide) (by decide) (by decide)
  have hg11 := hglob 11 (by decide) (by decide) (by decide) (by decide); have hg12 := hglob 12 (by decide) (by decide) (by decide) (by decide)
  have hg14 := hglob 14 (by decide) (by decide) (by decide) (by decide); have hg18 := hglob 18 (by decide) (by decide) (by decide) (by decide)
  have hg40 := hglob 40 (by decide) (by decide) (by decide) (by decide); have hg41 := hglob 41 (by decide) (by decide) (by decide) (by decide)
  have hlvlRead : ∀ l off : UInt32, l.toNat < Kernel.levelMaxEntries → off.toNat ≤ 12 → m'.read32 (levelAddr l + off) = m.read32 (levelAddr l + off) := fun l off hl hoff => by
    have ha := levelAddr_toNat l hl; have hsum : (levelAddr l + off).toNat = 0x05000000 + l.toNat * 16 + off.toNat := by rw [UInt32.toNat_add, ha]; unfold Kernel.levelMaxEntries at hl; omega
    exact (read32_eq_of_memAgreeOn hcore (by omega) (by unfold Kernel.levelMaxEntries at hl; omega) (by unfold Kernel.levelMaxEntries at hl; omega)).symm
  have hlvlHtRead : ∀ slot : UInt32, slot.toNat ≤ 0x1FFFFF → m'.read32 (lvlHtAddr slot) = m.read32 (lvlHtAddr slot) := fun slot hs => by
    have ha := lvlHtAddr_toNat slot hs; exact (read32_eq_of_memAgreeOn hcore (by omega) (by omega) (by omega)).symm
  have hexprRead : ∀ e off : UInt32, e.toNat < exprMaxEntries → off.toNat ≤ 28 → m'.read32 (exprAddr e + off) = m.read32 (exprAddr e + off) := fun e off he hoff => by
    have ha := exprAddr_toNat e he; have hsum : (exprAddr e + off).toNat = 0x06800000 + e.toNat * 32 + off.toNat := by rw [UInt32.toNat_add, ha]; unfold exprMaxEntries at he; omega
    exact (read32_eq_of_memAgreeOn hcore (by omega) (by unfold exprMaxEntries at he; omega) (by unfold exprMaxEntries at he; omega)).symm
  have hlctxRead : ∀ id : UInt32, id ≤ g 6 → m'.read32 (lctxAddr id) = m.read32 (lctxAddr id) := fun id hid => by
    have hle := Nat.le_trans (UInt32.le_iff_toNat_le.mp hid) A.lctx_sp_bound; have ha := lctxAddr_toNat id (by unfold Kernel.lctxMaxEntries at hle ⊢; omega)
    exact (read32_eq_of_memAgreeOn hlctx (by omega) (by unfold Kernel.lctxMaxEntries at hle; omega) (by unfold Kernel.lctxMaxEntries at hle; omega)).symm
  have hdeclRead : ∀ d off : UInt32, d.toNat < declMaxEntries → off.toNat ≤ 28 → m'.read32 (declAddr d + off) = m.read32 (declAddr d + off) := fun d off hd hoff => by
    have ha := declAddr_toNat d hd; have hsum : (declAddr d + off).toNat = 0x32800000 + d.toNat * 64 + off.toNat := by rw [UInt32.toNat_add, ha]; unfold declMaxEntries at hd; omega
    exact (read32_eq_of_memAgreeOn hcore (by omega) (by unfold declMaxEntries at hd; omega) (by unfold declMaxEntries at hd; omega)).symm
  have henvHtRead : ∀ slot : UInt32, slot.toNat ≤ 0x1FFFFF → m'.read32 (envHtAddr slot) = m.read32 (envHtAddr slot) := fun slot hs => by
    have ha := envHtAddr_toNat slot hs; exact (read32_eq_of_memAgreeOn hcore (by omega) (by omega) (by omega)).symm
  have hnameHashEq : ∀ name : UInt32, name.toNat < 2097151 → chkNameHash m' name = chkNameHash m name := fun name hname => by
    unfold chkNameHash; have hsh : (name <<< 4).toNat = name.toNat * 16 := by rw [UInt32.toNat_shiftLeft]; have h4 : (4 : UInt32).toNat % 32 = 4 := (by decide); rw [h4, Nat.shiftLeft_eq]; omega
    have ha : ((0x0200000C : UInt32) + (name <<< 4)).toNat = 0x0200000C + name.toNat * 16 := by rw [UInt32.toNat_add, hsh]; have hb : (0x0200000C : UInt32).toNat = 0x0200000C := (by decide); rw [hb]; omega
    rw [(read32_eq_of_memAgreeOn hcore (by rw [ha]; omega) (by rw [ha]; omega) (by rw [ha]; omega)).symm]
  have hsortRead : ∀ lvl off : UInt32, lvl.toNat < 256 → off.toNat ≤ 4 → m'.read32 (sortL1Addr lvl + off) = m.read32 (sortL1Addr lvl + off) := fun lvl off hl hoff => by
    have ha := sortL1Addr_toNat lvl hl; have hsum : (sortL1Addr lvl + off).toNat = 0x35201800 + lvl.toNat * 8 + off.toNat := by rw [UInt32.toNat_add, ha]; omega
    exact (read32_eq_of_memAgreeOn hsort (by omega) (by omega) (by omega)).symm
  have hinferRead : ∀ s off : UInt32, s.toNat < 16384 → off.toNat ≤ 12 → m'.read32 ((0x36000000 : UInt32) + (s <<< 4) + off) = m.read32 ((0x36000000 : UInt32) + (s <<< 4) + off) := fun s off hs hoff => by
    have hsh : (s <<< 4).toNat = s.toNat * 16 := by rw [UInt32.toNat_shiftLeft]; have h4 : (4 : UInt32).toNat % 32 = 4 := (by decide); rw [h4, Nat.shiftLeft_eq]; omega
    have hbase : ((0x36000000 : UInt32) + (s <<< 4)).toNat = 0x36000000 + s.toNat * 16 := by rw [UInt32.toNat_add, hsh]; simp only [UInt32.toNat_ofNat]; omega
    have hsum : ((0x36000000 : UInt32) + (s <<< 4) + off).toNat = 0x36000000 + s.toNat * 16 + off.toNat := by rw [UInt32.toNat_add, hbase]; omega
    exact (read32_eq_of_memAgreeOn hinfer (by omega) (by omega) (by omega)).symm
  have hlpBit : ∀ e : UInt32, e.toNat < exprMaxEntries → exprHasLpBit m' e = exprHasLpBit m e := fun e he => by
    unfold exprHasLpBit; have hLpA : ((0x62000000 : UInt32) + (e >>> 3)).toNat = 0x62000000 + e.toNat / 8 := by
      rw [UInt32.toNat_add, UInt32.toNat_shiftRight]; have h3 : (3 : UInt32).toNat % 32 = 3 := (by decide)
      have hb : (0x62000000 : UInt32).toNat = 0x62000000 := rfl; rw [h3, hb, Nat.shiftRight_eq_div_pow]; unfold exprMaxEntries at he; omega
    rw [hmem _ (by unfold WhnfAllCacheRegion WhnfScratchRegion; rw [hLpA]; unfold exprMaxEntries at he; omega)]
  have hr2CtxEq : ∀ e : UInt32, e.toNat < exprMaxEntries → r2CtxForKey m' g' e = r2CtxForKey m g e := fun e he => by
    unfold r2CtxForKey r2CtxKey; rw [hg6, hg7, hg11, hexprRead e 28 he (by decide), hexprRead e 20 he (by decide)]
    rw [(read32_eq_of_memAgreeOn hcore (c := 0x2C) (by decide) (by decide) (by decide)).symm,
        (read32_eq_of_memAgreeOn hcore (c := 0x30) (by decide) (by decide) (by decide)).symm,
        (read32_eq_of_memAgreeOn hcore (c := 0x34) (by decide) (by decide) (by decide)).symm]
    by_cases h0 : (g 6 == 0) = true; · simp [h0]
    · simp only [h0]; by_cases hmf : ((m.read32 (exprAddr e + 28) >>> 1) != 0) = true
      · simp only [hmf, ↓reduceIte]; by_cases hle : m.read32 (exprAddr e + 28) >>> 1 ≤ g 6
        · simp only [hle, ↓reduceIte]
          have hmfLe := Nat.le_trans (UInt32.le_iff_toNat_le.mp hle) A.lctx_sp_bound
          have hsh : ((m.read32 (exprAddr e + 28) >>> 1) <<< 2).toNat = (m.read32 (exprAddr e + 28) >>> 1).toNat * 4 := by
            rw [UInt32.toNat_shiftLeft]; have h2 : (2 : UInt32).toNat % 32 = 2 := (by decide); rw [h2, Nat.shiftLeft_eq]; unfold Kernel.lctxMaxEntries at hmfLe; omega
          have hga : ((0x39C00000 : UInt32) + ((m.read32 (exprAddr e + 28) >>> 1) <<< 2)).toNat = 0x39C00000 + (m.read32 (exprAddr e + 28) >>> 1).toNat * 4 := by
            rw [UInt32.toNat_add, hsh]; have hb : (0x39C00000 : UInt32).toNat = 0x39C00000 := (by decide)
            rw [hb]; unfold Kernel.lctxMaxEntries at hmfLe; omega
          exact (read32_eq_of_memAgreeOn hlctx (by omega) (by unfold Kernel.lctxMaxEntries at hmfLe; omega) (by unfold Kernel.lctxMaxEntries at hmfLe; omega)).symm
        · simp [hle]
      · simp [hmf]
  refine {
    mem_size := by rw [hsize]; exact A.mem_size
    lvlValid := A.lvlValid, denoteLevel := A.denoteLevel
    lvl_cnt_bound := by rw [hg2]; exact A.lvl_cnt_bound
    lvl_valid_lt := fun l hl => by rw [hg2]; exact A.lvl_valid_lt l hl
    lvl_zero_valid := A.lvl_zero_valid, lvl_zero_eq := A.lvl_zero_eq
    lvl_node_spec := fun l hl => by
      have hlt := Nat.lt_of_lt_of_le (A.lvl_valid_lt l hl) A.lvl_cnt_bound
      have h0 := hlvlRead l 0 hlt (by decide); simp only [UInt32.add_zero] at h0
      dsimp only; rw [h0, hlvlRead l 4 hlt (by decide), hlvlRead l 8 hlt (by decide)]; exact A.lvl_node_spec l hl
    lvl_has_param := fun l hl => by
      have hlt := Nat.lt_of_lt_of_le (A.lvl_valid_lt l hl) A.lvl_cnt_bound
      have hA : ((0x37400000 : UInt32) + l).toNat = 0x37400000 + l.toNat := by rw [UInt32.toNat_add]; simp only [UInt32.toNat_ofNat]; unfold Kernel.levelMaxEntries at hlt; omega
      rw [hmem _ (by unfold WhnfAllCacheRegion WhnfScratchRegion; rw [hA]; unfold Kernel.levelMaxEntries at hlt; omega)]; exact A.lvl_has_param l hl
    lvl_ht_mask_le := by rw [hg18]; exact A.lvl_ht_mask_le
    lvl_ht_sound := fun slot hs => by rw [hg18] at hs; dsimp only; rw [hlvlHtRead slot (Nat.le_trans hs A.lvl_ht_mask_le)]; exact A.lvl_ht_sound slot hs
    exprValid := A.exprValid, denoteExpr := A.denoteExpr, expr_valid_lt := A.expr_valid_lt, expr_valid_ne0 := A.expr_valid_ne0
    expr_node_spec := fun e he => by
      have hlt := A.expr_valid_lt e he; have hns := A.expr_node_spec e he
      have h0 := hexprRead e 0 hlt (by decide); simp only [UInt32.add_zero] at h0
      dsimp only; rw [h0, hexprRead e 4 hlt (by decide), hexprRead e 8 hlt (by decide), hexprRead e 12 hlt (by decide), hexprRead e 16 hlt (by decide)]
      cases hden : A.denoteExpr e <;> simp only [hden] at hns ⊢
      case const nm ls =>
        refine ⟨hns.1, hns.2.1, hns.2.2.1, ?_⟩; rcases hns.2.2.2 with h0len | ⟨hbLo, hbHi, hmap⟩
        · exact Or.inl h0len
        · have he3 := exprAddr_toNat (g 3) S.hidLt; have hidLtN : (g 3).toNat < 20971519 := S.hidLt
          rcases S.hConstLo e he nm ls hden with h0c | ⟨_, hhiC, _⟩
          · exact Or.inl (by rw [h0c]; rfl)
          · exact Or.inr ⟨hbLo, hbHi, by rw [(readU32ListFrom_eq_of_memAgreeOn hcore 0 _ hbLo (by omega) (by omega)).symm]; exact hmap⟩
      all_goals exact hns
    expr_lbr_sound := fun e he => by rw [hexprRead e 24 (A.expr_valid_lt e he) (by decide)]; exact A.expr_lbr_sound e he
    expr_fvar_sound := fun e he => by rw [hexprRead e 28 (A.expr_valid_lt e he) (by decide)]; exact A.expr_fvar_sound e he
    expr_lp_sound := fun e he => by rw [hlpBit e (A.expr_valid_lt e he)]; exact A.expr_lp_sound e he
    lctx_sp_bound := by rw [hg6]; exact A.lctx_sp_bound
    lctx_sound := fun id hne hid => by rw [hg6] at hid; rw [hlctxRead id hid]; exact A.lctx_sound id hne hid
    decl_cnt_bound := by rw [hg5]; exact A.decl_cnt_bound, env_mask_bound := by rw [hg40]; exact A.env_mask_bound
    env_ht_sound := fun slot hs => by
      rw [hg40] at hs; dsimp only; rw [henvHtRead slot (Nat.le_trans hs A.env_mask_bound)]; intro hne
      obtain ⟨hdlt, d, hfind, hnm, hlpLen, hlpEq, htyV, htyD⟩ := A.env_ht_sound slot hs hne
      refine ⟨hdlt, d, by rw [hdeclRead _ 4 hdlt (by decide)]; exact hfind, by rw [hdeclRead _ 4 hdlt (by decide)]; exact hnm,
        by rw [hdeclRead _ 12 hdlt (by decide)]; exact hlpLen, ?_, by rw [hdeclRead _ 16 hdlt (by decide)]; exact htyV, by rw [hdeclRead _ 16 hdlt (by decide)]; exact htyD⟩
      rw [hdeclRead _ 8 hdlt (by decide)]
      rcases hlpEq with h0 | ⟨hbLo, hbHi, hl⟩; · exact Or.inl h0
      · have he3 := exprAddr_toNat (g 3) S.hidLt; have hidLtN : (g 3).toNat < 20971519 := S.hidLt
        rcases S.hDeclLo slot hs hne with h0d | ⟨_, hhiD⟩
        · exact Or.inl (hlpLen.trans h0d)
        · exact Or.inr ⟨hbLo, hbHi, by rw [(readU32ListFrom_eq_of_memAgreeOn hcore 0 _ hbLo (by rw [← hlpLen] at hhiD; omega) (by omega)).symm]; exact hl⟩
    env_ht_complete := fun name hname => by
      rw [hg5, hg40, hnameHashEq name hname]; obtain ⟨h0, h1⟩ := A.env_ht_complete name hname
      refine ⟨h0, fun d hd => ?_⟩; obtain ⟨k, hk, hne, hnm, hneJ⟩ := h1 d hd
      have hps : ∀ n, (probeSlot (chkNameHash m name &&& g 40) (g 40) n).toNat ≤ (g 40).toNat := fun n => by
        cases n <;> simp only [probeSlot] <;> (rw [UInt32.toNat_and]; exact Nat.and_le_right)
      have hsl : (probeSlot (chkNameHash m name &&& g 40) (g 40) k).toNat ≤ 0x1FFFFF := Nat.le_trans (hps k) A.env_mask_bound
      have hdlt := (A.env_ht_sound _ (hps k) hne).1
      refine ⟨k, hk, by rw [henvHtRead _ hsl]; exact hne, by rw [henvHtRead _ hsl, hdeclRead _ 4 hdlt (by decide)]; exact hnm, fun j hj => ?_⟩
      rw [henvHtRead _ (Nat.le_trans (hps j) A.env_mask_bound)]; exact hneJ j hj
    sort_l1_sound := fun lvl hl hlv hlive => by
      rw [hg14] at hlive; have h0 := hsortRead lvl 0 hl (by decide); simp only [UInt32.add_zero] at h0
      rw [h0] at hlive; rw [hsortRead lvl 4 hl (by decide)]; exact A.sort_l1_sound lvl hl hlv hlive
    infer_cache_sound := fun s hs => by
      dsimp only; have h0 := hinferRead s 0 hs (by decide); simp only [UInt32.add_zero] at h0
      rw [h0, hinferRead s 4 hs (by decide), hinferRead s 8 hs (by decide), hinferRead s 12 hs (by decide)]
      intro heV hep hlk hfl hty0; unfold cacheEpochValid at hep; rw [hg11, hg12] at hep
      rw [hr2CtxEq _ (A.expr_valid_lt _ heV)] at hlk; rw [hg41] at hfl
      exact A.infer_cache_sound s hs heV hep hlk hfl hty0 }

theorem completeState_of_whnf_cache_write {m m' : ByteMem} {g g' : Nat → UInt32} {env : VEnv}
    {l e d : Nat} (S : CompleteState m g env) (B : ArenaBudget m g l e d)
    (hsz : m'.sizeBytes = m.sizeBytes)
    (hmem : ∀ x : UInt32, ¬ WhnfAllCacheRegion x.toNat → m'.read8 x = m.read8 x)
    (hg : ∀ i : Nat, i ≠ 9 → i ≠ 10 → i ≠ 33 → i ≠ 34 → g' i = g i) :
    ArenaBudget m' g' l e d ∧ ∃ S' : CompleteState m' g' env, ArenaMono S.f3.arena S'.f3.arena := by
  have hcore : memAgreeOn m m' 0x2C 0x35000000 := fun x h1 h2 => (hmem x (by unfold WhnfAllCacheRegion WhnfScratchRegion; omega)).symm
  have hsort : memAgreeOn m m' 0x35201800 0x35202000 := fun x h1 h2 => (hmem x (by unfold WhnfAllCacheRegion WhnfScratchRegion; omega)).symm
  have hinfer : memAgreeOn m m' 0x36000000 0x36040000 := fun x h1 h2 => (hmem x (by unfold WhnfAllCacheRegion WhnfScratchRegion; omega)).symm
  have h60 : m'.read32 60 = m.read32 60 := (read32_eq_of_memAgreeOn hcore (c := 60) (by decide) (by decide) (by decide)).symm
  have hg2 := hg 2 (by decide) (by decide) (by decide) (by decide); have hg3 := hg 3 (by decide) (by decide) (by decide) (by decide)
  have hg5 := hg 5 (by decide) (by decide) (by decide) (by decide); have hg6 := hg 6 (by decide) (by decide) (by decide) (by decide)
  have hg11 := hg 11 (by decide) (by decide) (by decide) (by decide); have hg12 := hg 12 (by decide) (by decide) (by decide) (by decide)
  have hg13 := hg 13 (by decide) (by decide) (by decide) (by decide); have hg14 := hg 14 (by decide) (by decide) (by decide) (by decide)
  have hg18 := hg 18 (by decide) (by decide) (by decide) (by decide); have hg19 := hg 19 (by decide) (by decide) (by decide) (by decide)
  have hg40 := hg 40 (by decide) (by decide) (by decide) (by decide)
  have hB' : ArenaBudget m' g' l e d :=
    { memSize := by rw [hsz]; exact B.memSize, lvlCap := by rw [hg2]; exact B.lvlCap,
      lvlNoRehash := by rw [hg2, hg18]; exact B.lvlNoRehash, lvlMaskLe := by rw [hg18]; exact B.lvlMaskLe,
      exprCap := by rw [hg3]; exact B.exprCap, exprNoRehash := by rw [hg3, hg19]; exact B.exprNoRehash,
      exprMaskLe := by rw [hg19]; exact B.exprMaskLe, declCap := by rw [hg5]; exact B.declCap,
      declNoGrow := by rw [hg5, hg40]; exact B.declNoGrow, envMaskLe := by rw [hg40]; exact B.envMaskLe,
      persistent := by rw [hg13]; exact B.persistent, lctxEmpty := by rw [hg6]; exact B.lctxEmpty,
      clean60 := by rw [h60]; exact B.clean60, g5Pos := by rw [hg5]; exact B.g5Pos, gInit := by rw [hg5, hg40]; exact B.gInit }
  let A' := arenaValid_of_whnf_all_cache_write S hsz hmem hg
  have hrExpr : ∀ e off : UInt32, S.f3.arena.exprValid e → off.toNat ≤ 28 → m'.read32 (exprAddr e + off) = m.read32 (exprAddr e + off) := fun e off he hoff => by
    have hlt := S.f3.arena.expr_valid_lt e he; have hea := exprAddr_toNat e hlt; have hmax : exprMaxEntries = 20971519 := rfl
    exact (read32_eq_of_memAgreeOn hcore (c := exprAddr e + off) (by rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega)
      (by rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega) (by rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega)).symm
  have hrEnv : ∀ sl : UInt32, sl.toNat ≤ (g 40).toNat → m'.read32 (envHtAddr sl) = m.read32 (envHtAddr sl) := fun sl hsl => by
    have hml := B.envMaskLe; have ha := envHtAddr_toNat sl (by omega); exact (read32_eq_of_memAgreeOn hcore (c := envHtAddr sl) (by omega) (by omega) (by omega)).symm
  have hrDecl : ∀ did off : UInt32, did.toNat < declMaxEntries → off.toNat ≤ 16 → m'.read32 (declAddr did + off) = m.read32 (declAddr did + off) := fun did off hd hoff => by
    have hda := declAddr_toNat did hd; have hdm : declMaxEntries = 524287 := rfl
    exact (read32_eq_of_memAgreeOn hcore (c := declAddr did + off) (by rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega)
      (by rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega) (by rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega)).symm
  let hF3' : F3KernelState m' g' env :=
    { arena := A', validEnv := S.f3.validEnv, hgInit := by rw [hg5, hg40]; exact S.f3.hgInit, hclean60 := by rw [h60]; exact S.f3.hclean60,
      hdidLtCnt := fun sl hsl => by rw [hg40] at hsl; rw [hg5, hrEnv sl hsl]; exact S.f3.hdidLtCnt sl hsl,
      hAuxDisjExpr := fun e he n ls hde => by rw [hrExpr e 8 he (by decide), hrExpr e 12 he (by decide)]; exact S.f3.hAuxDisjExpr e he n ls hde,
      hAuxDisjDecl := fun sl hsl => by
        dsimp only at hsl ⊢; rw [hg40] at hsl; rw [hrEnv sl hsl]; intro hne; have hlt := (S.f3.arena.env_ht_sound sl hsl hne).1
        rw [hrDecl _ 8 hlt (by decide), hrDecl _ 12 hlt (by decide)]; exact S.f3.hAuxDisjDecl sl hsl hne }
  let hS' : CompleteState m' g' env :=
    { f3 := hF3', hidNe0 := by rw [hg3]; exact S.hidNe0, hidLt := by rw [hg3]; exact S.hidLt,
      hfresh := fun e he => by rw [hg3]; exact S.hfresh e he, hg18Pow2 := by rw [hg18]; exact S.hg18Pow2, hg40Pow2 := by rw [hg40]; exact S.hg40Pow2,
      hfmaxAll := fun e he => by unfold FmaxBitInv; rw [hrExpr e 28 he (by decide)]; exact S.hfmaxAll e he,
      hlvlOcc := by
        rw [hg18, hg2]; have heq : lvlHtOccupied m' (g 18) = lvlHtOccupied m (g 18) := by
          unfold lvlHtOccupied; apply List.countP_congr; intro i hi; rw [List.mem_range] at hi
          have hml := B.lvlMaskLe; have hiu : (UInt32.ofNat i).toNat = i := by change i % 2 ^ 32 = i; exact Nat.mod_eq_of_lt (by omega)
          have ha := lvlHtAddr_toNat (UInt32.ofNat i) (by omega)
          rw [(read32_eq_of_memAgreeOn hcore (c := lvlHtAddr (UInt32.ofNat i)) (by omega) (by omega) (by omega)).symm]
        rw [heq]; exact S.hlvlOcc,
      henvOcc := by
        rw [hg40, hg5]; have heq : envHtOccupied m' (g 40) = envHtOccupied m (g 40) := by
          unfold envHtOccupied; apply List.countP_congr; intro i hi; rw [List.mem_range] at hi
          have hml := B.envMaskLe; have hiu : (UInt32.ofNat i).toNat = i := by change i % 2 ^ 32 = i; exact Nat.mod_eq_of_lt (by omega)
          rw [hrEnv (UInt32.ofNat i) (by omega)]
        rw [heq]; exact S.henvOcc,
      hSortL1Fresh := fun id hid1 hid2 => by
        rw [hg2] at hid1; rw [hg14]; have ha := sortL1Addr_toNat id hid2
        rw [(read32_eq_of_memAgreeOn hsort (c := sortL1Addr id) (by omega) (by omega) (by omega)).symm]; exact S.hSortL1Fresh id hid1 hid2,
      hInferFresh := fun id hid s hs hep => by
        rw [hg3] at hid; have h12n : (12 : UInt32).toNat = 12 := rfl
        have hca : ((0x36000000 : UInt32) + (s <<< 4)).toNat = 0x36000000 + s.toNat * 16 := by
          rw [UInt32.toNat_add, UInt32.toNat_shiftLeft]; have h4 : (4 : UInt32).toNat % 32 = 4 := (by decide)
          have h36 : (0x36000000 : UInt32).toNat = 0x36000000 := (by decide); rw [h4, h36, Nat.shiftLeft_eq]; simp only [Nat.pow_succ, Nat.pow_zero]; omega
        rw [(read32_eq_of_memAgreeOn hinfer (c := (0x36000000 : UInt32) + (s <<< 4)) (by omega) (by omega) (by omega)).symm]
        rw [(read32_eq_of_memAgreeOn hinfer (c := (0x36000000 : UInt32) + (s <<< 4) + 12)
          (by rw [UInt32.toNat_add, h12n, Nat.mod_eq_of_lt (by omega)]; omega) (by rw [UInt32.toNat_add, h12n, Nat.mod_eq_of_lt (by omega)]; omega)
          (by rw [UInt32.toNat_add, h12n, Nat.mod_eq_of_lt (by omega)]; omega)).symm] at hep
        unfold cacheEpochValid at hep; rw [hg11, hg12] at hep; exact S.hInferFresh id hid s hs hep,
      hConstLo := fun e he n ls hde => by
        dsimp only; rw [hrExpr e 8 he (by decide), hrExpr e 12 he (by decide), hg3, hg2]
        rcases S.hConstLo e he n ls hde with h0 | ⟨hlo, hhi, hltL⟩; · exact Or.inl h0
        · refine Or.inr ⟨hlo, hhi, fun l hl => ?_⟩
          have he3 := exprAddr_toNat (g 3) S.hidLt; have hidLtN : (g 3).toNat < 20971519 := S.hidLt
          rw [← readU32ListFrom_eq_of_memAgreeOn hcore 0 _ (by omega) (by omega) (by omega)] at hl; exact hltL l hl,
      hDeclLo := fun sl hsl => by
        dsimp only at hsl ⊢; rw [hg40] at hsl; rw [hrEnv sl hsl, hg3]; intro hne; have hlt := (S.f3.arena.env_ht_sound sl hsl hne).1
        rw [hrDecl _ 8 hlt (by decide), hrDecl _ 12 hlt (by decide)]; exact S.hDeclLo sl hsl hne }
  exact ⟨hB', hS', ⟨fun _ h => ⟨h, rfl⟩, fun _ h => ⟨h, rfl⟩⟩⟩

end Proofs.Completeness
