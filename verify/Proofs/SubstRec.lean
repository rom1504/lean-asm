/-
  Verify.Proofs.SubstRec — E1: Full Recursive Substitution & Cache Epoch Soundness
  ================================================================================

  Proves full recursive soundness over `Wasm.ByteMem` + `Wasm.Hoare` + `wasm_vcg`
  bound directly to `Generated.All.allKernelEnv` bytecode for:
  1. L2 Subst Cache & Epoch infrastructure (`$subst_next_epoch` 80, `$subst_cache_get` 81,
     `$subst_cache_put` 82) and `SubstCacheValid` invariant over `[0x38000000, 0x38010000)`.
  2. Full recursive batch instantiation (`$r2_subst_bvar_leaf` 130, `$r2_inst_rev_closed_rec` 131,
     `$r2_inst_rev_closed` 132) on arbitrary open/closed `VExpr` DAGs ⇒ `Spec.VExpr.instantiateRevClosed`
     (and `n = 1` ⇒ `Spec.VExpr.instantiate1`).
  3. Full recursive abstraction (`$r2_abstract_range_rec` 135, `$r2_abstract_range` 136)
     on arbitrary open/closed `VExpr` DAGs ⇒ `VExpr.abstractRangeAt` / `Spec.VExpr.abstract1`.
  4. Nontrivial recursive universe-level substitution (`$expr_subst_levels_rec` 89, `n > 0`, `has_lp = true`)
     ⇒ `Spec.VExpr.substLevels`.
  5. Top-level wrappers (`$expr_lift_bvars` 85, `$expr_instantiate1` 86, `$expr_abstract1` 88)
     ⇒ `Spec.VExpr.liftBVars`, `Spec.VExpr.instantiate1`, `Spec.VExpr.abstract1`.

  Strict axiom allowlist: `{propext, Classical.choice, Quot.sound}`.
-/

import Wasm.Hoare
import Wasm.VCG
import Generated.AllKernelBytes
import Proofs.VerticalCore
import Proofs.ArenaAlloc

namespace Proofs.SubstRec

open Wasm Wasm.VCG Wasm.Hoare Spec Generated.All Proofs.VerticalCore Proofs.ArenaAlloc

/-- Convenience branch rules for `ifElse` (avoiding `wasm_vcg` expanding dead branches). -/
private theorem wp_ifElse_true {env bt thenB elseB is locals globals mem} {cond : UInt32} {rest Q}
    (hcond : (cond != 0) = true)
    (ht : WasmWP env thenB ⟨locals, globals, mem, rest⟩ (fun c st1 =>
      match c with
      | .normal => WasmWP env is st1 Q
      | .br 0 => WasmWP env is st1 Q
      | .br (d + 1) => Q (.br d) st1
      | .ret => Q .ret st1)) :
    WasmWP env (.ifElse bt thenB elseB :: is) ⟨locals, globals, mem, cond :: rest⟩ Q :=
  wp_ifElse (fun _ => ht) (fun hf => absurd hcond (by simp [hf]))

private theorem wp_ifElse_false {env bt thenB elseB is locals globals mem} {cond : UInt32} {rest Q}
    (hcond : (cond != 0) = false)
    (hf : WasmWP env elseB ⟨locals, globals, mem, rest⟩ (fun c st1 =>
      match c with
      | .normal => WasmWP env is st1 Q
      | .br 0 => WasmWP env is st1 Q
      | .br (d + 1) => Q (.br d) st1
      | .ret => Q .ret st1)) :
    WasmWP env (.ifElse bt thenB elseB :: is) ⟨locals, globals, mem, cond :: rest⟩ Q :=
  wp_ifElse (fun ht => absurd ht (by simp [hcond])) (fun _ => hf)

/-! ## Section 1: L2 Subst Cache (`0x38000000..0x38010000`) & Epoch Invariant -/

/-- Memory region occupied by the 64 KiB L2 Subst Cache (4,096 × 16-byte entries). -/
def SubstCacheModRegion : ByteRegion :=
  fun a => 0x38000000 ≤ a ∧ a < 0x38010000

/-- Read-only buffer preservation predicate: `m'` agrees with `m` on `[base, base + n * 4)`. -/
def BufPreserved (m m' : ByteMem) (base : UInt32) (n : Nat) : Prop :=
  memAgreeOn m m' base.toNat (base.toNat + n * 4)

/-- Subst Cache soundness invariant for `epoch` and mathematical spec `f : VExpr → Nat → VExpr`.
    Every slot stamped with `epoch` whose key `e` is valid in `A` stores a valid result `res`
    denoting `f (A.denoteExpr e) depth.toNat`. -/
def SubstCacheValid {m g envV lctx} (A : ArenaValid m g envV lctx)
    (epoch : UInt32) (f : VExpr → Nat → VExpr) : Prop :=
  ∀ slot : Nat, slot < 4096 →
    let addr : UInt32 := (0x38000000 : UInt32) + UInt32.ofNat (slot * 16)
    m.read32 (addr + 12) = epoch →
    let e := m.read32 addr
    let depth := m.read32 (addr + 4)
    let res := m.read32 (addr + 8)
    A.exprValid e →
    A.exprValid res ∧ A.denoteExpr res = f (A.denoteExpr e) depth.toNat

/-- Monotonic arena extension relation: `A'` preserves all valid expressions & levels of `A`. -/
def ArenaExt {m m' g g' envV lctx}
    (A : ArenaValid m g envV lctx) (A' : ArenaValid m' g' envV lctx) : Prop :=
  (∀ e, A.exprValid e → A'.exprValid e ∧ A'.denoteExpr e = A.denoteExpr e) ∧
  A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel

theorem ArenaExt.refl {m g envV lctx} (A : ArenaValid m g envV lctx) : ArenaExt A A :=
  ⟨fun _ h => ⟨h, rfl⟩, rfl, rfl⟩

theorem ArenaExt.trans {m1 m2 m3 g1 g2 g3 envV lctx}
    {A1 : ArenaValid m1 g1 envV lctx} {A2 : ArenaValid m2 g2 envV lctx} {A3 : ArenaValid m3 g3 envV lctx}
    (h12 : ArenaExt A1 A2) (h23 : ArenaExt A2 A3) : ArenaExt A1 A3 :=
  ⟨fun e he =>
    let ⟨he2, hd2⟩ := h12.1 e he
    let ⟨he3, hd3⟩ := h23.1 e he2
    ⟨he3, hd3.trans hd2⟩,
   h23.2.1.trans h12.2.1, h23.2.2.trans h12.2.2⟩

/-- Any memory modification restricted to `SubstCacheModRegion` and globals `{21}`
    preserves `ArenaValid` identically (all `ArenaValid` regions are disjoint from
    `[0x38000000, 0x38010000)`!). -/
def ArenaValid.of_subst_cache_mod {m m' : ByteMem} {g g' : Nat → UInt32} {envV lctx}
    (A : ArenaValid m g envV lctx)
    (hsize : m'.sizeBytes = m.sizeBytes)
    (hmem : ∀ x : UInt32, ¬ SubstCacheModRegion x.toNat → m'.read8 x = m.read8 x)
    (hglob : ∀ i : Nat, i ≠ 21 → g' i = g i) :
    ArenaValid m' g' envV lctx := by
  have hlo : memAgreeOn m m' 0x2C 0x38000000 := fun a ha1 ha2 =>
    (hmem a (by unfold SubstCacheModRegion; omega)).symm
  have hhi : memAgreeOn m m' 0x38010000 0x64000000 := fun a ha1 ha2 =>
    (hmem a (by unfold SubstCacheModRegion; omega)).symm
  have hlvlRead : ∀ l off : UInt32, l.toNat < Kernel.levelMaxEntries → off.toNat ≤ 12 →
      m'.read32 (levelAddr l + off) = m.read32 (levelAddr l + off) := by
    intro l off hl hoff
    have ha := levelAddr_toNat l hl
    have hsum : (levelAddr l + off).toNat = 0x05000000 + l.toNat * 16 + off.toNat := by
      rw [UInt32.toNat_add, ha]; unfold Kernel.levelMaxEntries at hl; omega
    exact (read32_eq_of_memAgreeOn hlo (by omega) (by unfold Kernel.levelMaxEntries at hl; omega)
      (by unfold Kernel.levelMaxEntries at hl; omega)).symm
  have hlvlHtRead : ∀ slot : UInt32, slot.toNat ≤ 0x1FFFFF →
      m'.read32 (lvlHtAddr slot) = m.read32 (lvlHtAddr slot) := by
    intro slot hs
    have ha := lvlHtAddr_toNat slot hs
    exact (read32_eq_of_memAgreeOn hlo (by omega) (by omega) (by omega)).symm
  have hexprRead : ∀ e off : UInt32, e.toNat < exprMaxEntries → off.toNat ≤ 28 →
      m'.read32 (exprAddr e + off) = m.read32 (exprAddr e + off) := by
    intro e off he hoff
    have ha := exprAddr_toNat e he
    have hsum : (exprAddr e + off).toNat = 0x06800000 + e.toNat * 32 + off.toNat := by
      rw [UInt32.toNat_add, ha]; unfold exprMaxEntries at he; omega
    exact (read32_eq_of_memAgreeOn hlo (by omega) (by unfold exprMaxEntries at he; omega)
      (by unfold exprMaxEntries at he; omega)).symm
  have hlctxRead : ∀ id : UInt32, id ≤ g 6 →
      m'.read32 (lctxAddr id) = m.read32 (lctxAddr id) := by
    intro id hid
    have hle : id.toNat ≤ Kernel.lctxMaxEntries := by
      have := UInt32.le_iff_toNat_le.mp hid; have := A.lctx_sp_bound; omega
    have ha := lctxAddr_toNat id (by unfold Kernel.lctxMaxEntries at hle ⊢; omega)
    exact (read32_eq_of_memAgreeOn hhi (by omega) (by unfold Kernel.lctxMaxEntries at hle; omega)
      (by unfold Kernel.lctxMaxEntries at hle; omega)).symm
  have hdeclRead : ∀ d off : UInt32, d.toNat < declMaxEntries → off.toNat ≤ 28 →
      m'.read32 (declAddr d + off) = m.read32 (declAddr d + off) := by
    intro d off hd hoff
    have ha := declAddr_toNat d hd
    have hsum : (declAddr d + off).toNat = 0x32800000 + d.toNat * 64 + off.toNat := by
      rw [UInt32.toNat_add, ha]; unfold declMaxEntries at hd; omega
    exact (read32_eq_of_memAgreeOn hlo (by omega) (by unfold declMaxEntries at hd; omega)
      (by unfold declMaxEntries at hd; omega)).symm
  have henvHtRead : ∀ slot : UInt32, slot.toNat ≤ 0x1FFFFF →
      m'.read32 (envHtAddr slot) = m.read32 (envHtAddr slot) := by
    intro slot hs
    have ha := envHtAddr_toNat slot hs
    exact (read32_eq_of_memAgreeOn hlo (by omega) (by omega) (by omega)).symm
  have hnameHashEq : ∀ name : UInt32, name.toNat < 2097151 → chkNameHash m' name = chkNameHash m name := by
    intro name hname; unfold chkNameHash
    have hsh : (name <<< 4).toNat = name.toNat * 16 := by
      rw [UInt32.toNat_shiftLeft]
      have h4 : (4 : UInt32).toNat % 32 = 4 := by decide
      rw [h4, Nat.shiftLeft_eq]; omega
    have ha : ((0x0200000C : UInt32) + (name <<< 4)).toNat = 0x0200000C + name.toNat * 16 := by
      rw [UInt32.toNat_add, hsh]
      have hb : (0x0200000C : UInt32).toNat = 0x0200000C := by decide
      rw [hb]; omega
    rw [(read32_eq_of_memAgreeOn hlo (by rw [ha]; omega) (by rw [ha]; omega) (by rw [ha]; omega)).symm]
  have hsortRead : ∀ lvl off : UInt32, lvl.toNat < 256 → off.toNat ≤ 4 →
      m'.read32 (sortL1Addr lvl + off) = m.read32 (sortL1Addr lvl + off) := by
    intro lvl off hl hoff
    have ha := sortL1Addr_toNat lvl hl
    have hsum : (sortL1Addr lvl + off).toNat = 0x35201800 + lvl.toNat * 8 + off.toNat := by
      rw [UInt32.toNat_add, ha]; omega
    exact (read32_eq_of_memAgreeOn hlo (by omega) (by omega) (by omega)).symm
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
    exact (read32_eq_of_memAgreeOn hlo (by omega) (by omega) (by omega)).symm
  have hlpBit : ∀ e : UInt32, e.toNat < exprMaxEntries → exprHasLpBit m' e = exprHasLpBit m e := by
    intro e he; unfold exprHasLpBit
    have hLpA : ((0x62000000 : UInt32) + (e >>> 3)).toNat = 0x62000000 + e.toNat / 8 := by
      rw [UInt32.toNat_add, UInt32.toNat_shiftRight]
      have h3 : (3 : UInt32).toNat % 32 = 3 := by decide
      have hb : (0x62000000 : UInt32).toNat = 0x62000000 := rfl
      rw [h3, hb, Nat.shiftRight_eq_div_pow]; unfold exprMaxEntries at he; omega
    rw [hmem _ (by unfold SubstCacheModRegion; rw [hLpA]; unfold exprMaxEntries at he; omega)]
  have hg2 : g' 2 = g 2 := hglob 2 (by decide)
  have hg5 : g' 5 = g 5 := hglob 5 (by decide)
  have hg6 : g' 6 = g 6 := hglob 6 (by decide)
  have hg11 : g' 11 = g 11 := hglob 11 (by decide)
  have hg12 : g' 12 = g 12 := hglob 12 (by decide)
  have hg14 : g' 14 = g 14 := hglob 14 (by decide)
  have hg18 : g' 18 = g 18 := hglob 18 (by decide)
  have hg40 : g' 40 = g 40 := hglob 40 (by decide)
  have hg41 : g' 41 = g 41 := hglob 41 (by decide)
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
      have h4 := hlvlRead l 4 hlt (by decide)
      have h8 := hlvlRead l 8 hlt (by decide)
      dsimp only; rw [h0, h4, h8]; exact A.lvl_node_spec l hl
    lvl_has_param := fun l hl => by
      have hlt := Nat.lt_of_lt_of_le (A.lvl_valid_lt l hl) A.lvl_cnt_bound
      have hA : ((0x37400000 : UInt32) + l).toNat = 0x37400000 + l.toNat := by
        rw [UInt32.toNat_add]; simp only [UInt32.toNat_ofNat]; unfold Kernel.levelMaxEntries at hlt; omega
      rw [hmem _ (by unfold SubstCacheModRegion; rw [hA]; unfold Kernel.levelMaxEntries at hlt; omega)]
      exact A.lvl_has_param l hl
    lvl_ht_mask_le := by rw [hg18]; exact A.lvl_ht_mask_le
    lvl_ht_sound := fun slot hs => by
      rw [hg18] at hs
      have hle := Nat.le_trans hs A.lvl_ht_mask_le
      dsimp only; rw [hlvlHtRead slot hle]; exact A.lvl_ht_sound slot hs
    exprValid := A.exprValid
    denoteExpr := A.denoteExpr
    expr_valid_lt := A.expr_valid_lt
    expr_valid_ne0 := A.expr_valid_ne0
    expr_node_spec := fun e he => by
      have hlt := A.expr_valid_lt e he
      have hns := A.expr_node_spec e he
      have h0 := hexprRead e 0 hlt (by decide); simp only [UInt32.add_zero] at h0
      have h4 := hexprRead e 4 hlt (by decide)
      have h8 := hexprRead e 8 hlt (by decide)
      have h12 := hexprRead e 12 hlt (by decide)
      have h16 := hexprRead e 16 hlt (by decide)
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
          rw [(readU32ListFrom_eq_of_memAgreeOn hlo 0 _ hbLo (by omega) (by omega)).symm]; exact hmap
      · exact hns
      · exact hns
      · exact hns
      · exact hns
      · exact hns
      · exact hns
      · exact hns
      · exact hns
    expr_lbr_sound := fun e he => by
      rw [hexprRead e 24 (A.expr_valid_lt e he) (by decide)]; exact A.expr_lbr_sound e he
    expr_fvar_sound := fun e he => by
      rw [hexprRead e 28 (A.expr_valid_lt e he) (by decide)]; exact A.expr_fvar_sound e he
    expr_lp_sound := fun e he => by
      rw [hlpBit e (A.expr_valid_lt e he)]; exact A.expr_lp_sound e he
    lctx_sp_bound := by rw [hg6]; exact A.lctx_sp_bound
    lctx_sound := fun id hne hid => by
      rw [hg6] at hid
      rw [hlctxRead id hid]; exact A.lctx_sound id hne hid
    decl_cnt_bound := by rw [hg5]; exact A.decl_cnt_bound
    env_mask_bound := by rw [hg40]; exact A.env_mask_bound
    env_ht_sound := fun slot hs => by
      rw [hg40] at hs
      have hle := Nat.le_trans hs A.env_mask_bound
      dsimp only; rw [henvHtRead slot hle]
      intro hne
      obtain ⟨hdlt, d, hfind, hnm, hlpLen, hlpEq, htyV, htyD⟩ := A.env_ht_sound slot hs hne
      refine ⟨hdlt, d, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hdeclRead _ 4 hdlt (by decide)]; exact hfind
      · rw [hdeclRead _ 4 hdlt (by decide)]; exact hnm
      · rw [hdeclRead _ 12 hdlt (by decide)]; exact hlpLen
      · rw [hdeclRead _ 8 hdlt (by decide)]
        rcases hlpEq with h0 | ⟨hloB, hhiB, hlist⟩
        · exact Or.inl h0
        · right; refine ⟨hloB, hhiB, ?_⟩
          rw [(readU32ListFrom_eq_of_memAgreeOn hlo 0 _ hloB (by omega) (by omega)).symm]; exact hlist
      · rw [hdeclRead _ 16 hdlt (by decide)]; exact htyV
      · rw [hdeclRead _ 16 hdlt (by decide)]; exact htyD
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
      have h4 := hinferRead s 4 hs (by decide)
      have h8 := hinferRead s 8 hs (by decide)
      have h12 := hinferRead s 12 hs (by decide)
      have hce : cacheEpochValid g' (m.read32 ((0x36000000 : UInt32) + (s <<< 4) + 12)) =
                 cacheEpochValid g (m.read32 ((0x36000000 : UInt32) + (s <<< 4) + 12)) := by
        unfold cacheEpochValid; rw [hg11, hg12]
      have hr2 : ∀ e, A.exprValid e → r2CtxForKey m' g' e = r2CtxForKey m g e := by
        intro e he
        have hg7 : g' 7 = g 7 := hglob 7 (by decide)
        have hCtxEq : ∀ id : UInt32, id ≤ g 6 →
            m'.read32 ((0x39C00000 : UInt32) + (id <<< 2)) = m.read32 ((0x39C00000 : UInt32) + (id <<< 2)) := by
          intro id hid
          have hle : id.toNat ≤ Kernel.lctxMaxEntries := by
            have := UInt32.le_iff_toNat_le.mp hid; have := A.lctx_sp_bound; omega
          have hsh : (id <<< 2).toNat = id.toNat * 4 := by
            rw [UInt32.toNat_shiftLeft]; have h2 : (2 : UInt32).toNat % 32 = 2 := by decide
            rw [h2, Nat.shiftLeft_eq]; unfold Kernel.lctxMaxEntries at hle; omega
          have ha : ((0x39C00000 : UInt32) + (id <<< 2)).toNat = 0x39C00000 + id.toNat * 4 := by
            rw [UInt32.toNat_add, hsh]; have hb : (0x39C00000 : UInt32).toNat = 0x39C00000 := rfl
            rw [hb]; unfold Kernel.lctxMaxEntries at hle; omega
          exact (read32_eq_of_memAgreeOn hhi (by rw [ha]; omega) (by rw [ha]; unfold Kernel.lctxMaxEntries at hle; omega)
            (by rw [ha]; unfold Kernel.lctxMaxEntries at hle; omega)).symm
        unfold r2CtxForKey r2CtxKey
        rw [hexprRead e 28 (A.expr_valid_lt e he) (by decide), hexprRead e 20 (A.expr_valid_lt e he) (by decide), hg6, hg7]
        by_cases h6 : (g 6 == 0) = true
        · simp [h6]
        · simp only [h6, Bool.false_eq_true, ↓reduceIte]
          by_cases hmf : ((m.read32 (exprAddr e + 28) >>> 1) != 0) = true
          · simp only [hmf, ↓reduceIte]
            by_cases hle : m.read32 (exprAddr e + 28) >>> 1 ≤ g 6
            · simp only [hle, ↓reduceIte]; exact hCtxEq _ hle
            · simp [hle]
          · simp only [hmf, Bool.false_eq_true, ↓reduceIte]
            by_cases h20 : (m.read32 (exprAddr e + 20) == 0) = true
            · simp only [h20, ↓reduceIte]
              have h44 : m'.read32 44 = m.read32 44 :=
                (read32_eq_of_memAgreeOn hlo (by decide) (by decide) (by decide)).symm
              have h48 : m'.read32 48 = m.read32 48 :=
                (read32_eq_of_memAgreeOn hlo (by decide) (by decide) (by decide)).symm
              have h52 : m'.read32 52 = m.read32 52 :=
                (read32_eq_of_memAgreeOn hlo (by decide) (by decide) (by decide)).symm
              rw [h44, h48, h52, hg11]
            · simp [h20]
      dsimp only; rw [h0, h4, h8, h12, hce, hg41]
      intro heV hcep hlk hval hty
      rw [hr2 _ heV] at hlk
      exact A.infer_cache_sound s hs heV hcep hlk hval hty
  }

/-- Writing `[e, depth, res, epoch]` to a Subst Cache slot preserves `SubstCacheValid`. -/
theorem SubstCacheValid.of_write {m m' : ByteMem} {g g' envV lctx}
    {A : ArenaValid m g envV lctx} {A' : ArenaValid m' g' envV lctx}
    {epoch : UInt32} {f : VExpr → Nat → VExpr}
    (hExt : ArenaExt A A')
    (hSC : SubstCacheValid A epoch f)
    {slot : Nat} (hSlotLt : slot < 4096)
    {e depth res : UInt32}
    (heV : A'.exprValid e) (hresV : A'.exprValid res)
    (hresDen : A'.denoteExpr res = f (A'.denoteExpr e) depth.toNat)
    (hSlot0 : m'.read32 ((0x38000000 : UInt32) + UInt32.ofNat (slot * 16)) = e)
    (hSlot4 : m'.read32 ((0x38000000 : UInt32) + UInt32.ofNat (slot * 16) + 4) = depth)
    (hSlot8 : m'.read32 ((0x38000000 : UInt32) + UInt32.ofNat (slot * 16) + 8) = res)
    (hOther : ∀ s' : Nat, s' < 4096 → s' ≠ slot →
      ∀ off : UInt32, off.toNat ≤ 12 →
        m'.read32 ((0x38000000 : UInt32) + UInt32.ofNat (s' * 16) + off) =
        m.read32 ((0x38000000 : UInt32) + UInt32.ofNat (s' * 16) + off))
    (hOldValid : ∀ s' : Nat, s' < 4096 → s' ≠ slot →
      let addr' := (0x38000000 : UInt32) + UInt32.ofNat (s' * 16)
      m.read32 (addr' + 12) = epoch → A'.exprValid (m.read32 addr') → A.exprValid (m.read32 addr')) :
    SubstCacheValid A' epoch f := by
  intro s' hs'
  dsimp only
  intro hEp heV'
  by_cases hEq : s' = slot
  · subst hEq
    rw [hSlot0, hSlot4, hSlot8]
    exact ⟨hresV, hresDen⟩
  · have h0 := hOther s' hs' hEq 0 (by decide); simp only [UInt32.add_zero] at h0
    have h4 := hOther s' hs' hEq 4 (by decide)
    have h8 := hOther s' hs' hEq 8 (by decide)
    have h12 := hOther s' hs' hEq 12 (by decide)
    rw [h12] at hEp
    rw [h0] at heV' ⊢
    rw [h4, h8]
    have heOld := hOldValid s' hs' hEq hEp heV'
    obtain ⟨hresOld, hdenOld⟩ := hSC s' hs' hEp heOld
    obtain ⟨hresNew, hresEq⟩ := hExt.1 _ hresOld
    obtain ⟨_, heEq⟩ := hExt.1 _ heOld
    exact ⟨hresNew, by rw [hresEq, heEq, hdenOld]⟩

/-- Any memory modification disjoint from `SubstCacheModRegion` that monotonically extends `A`
    preserves `SubstCacheValid` (provided old epoch entries only refer to old valid exprs). -/
theorem SubstCacheValid.of_disjoint_ext {m m' : ByteMem} {g g' envV lctx}
    {A : ArenaValid m g envV lctx} {A' : ArenaValid m' g' envV lctx}
    {epoch : UInt32} {f : VExpr → Nat → VExpr}
    (hExt : ArenaExt A A')
    (hSC : SubstCacheValid A epoch f)
    (hAgree : memAgreeOn m m' 0x38000000 0x38010000)
    (hOldValid : ∀ s : Nat, s < 4096 →
      let addr := (0x38000000 : UInt32) + UInt32.ofNat (s * 16)
      m.read32 (addr + 12) = epoch → A'.exprValid (m.read32 addr) → A.exprValid (m.read32 addr)) :
    SubstCacheValid A' epoch f := by
  intro s hs
  dsimp only
  intro hEp heV'
  have hrd : ∀ off : UInt32, off.toNat ≤ 12 →
      m'.read32 ((0x38000000 : UInt32) + UInt32.ofNat (s * 16) + off) =
      m.read32 ((0x38000000 : UInt32) + UInt32.ofNat (s * 16) + off) := by
    intro off hoff
    have hbase : ((0x38000000 : UInt32) + UInt32.ofNat (s * 16)).toNat = 0x38000000 + s * 16 := by
      have hOf : (UInt32.ofNat (s * 16)).toNat = s * 16 := by
        simp only [UInt32.toNat_ofNat']; omega
      rw [UInt32.toNat_add, hOf]
      have : (0x38000000 : UInt32).toNat = 0x38000000 := rfl; rw [this]; omega
    have hsum : ((0x38000000 : UInt32) + UInt32.ofNat (s * 16) + off).toNat = 0x38000000 + s * 16 + off.toNat := by
      rw [UInt32.toNat_add, hbase]; omega
    exact (read32_eq_of_memAgreeOn hAgree (by omega) (by omega) (by omega)).symm
  have h0 := hrd 0 (by decide); simp only [UInt32.add_zero] at h0
  have h4 := hrd 4 (by decide)
  have h8 := hrd 8 (by decide)
  have h12 := hrd 12 (by decide)
  rw [h12] at hEp; rw [h0] at heV' ⊢; rw [h4, h8]
  have heOld := hOldValid s hs hEp heV'
  obtain ⟨hresOld, hdenOld⟩ := hSC s hs hEp heOld
  obtain ⟨hresNew, hresEq⟩ := hExt.1 _ hresOld
  obtain ⟨_, heEq⟩ := hExt.1 _ heOld
  exact ⟨hresNew, by rw [hresEq, heEq, hdenOld]⟩

/-! ### Decoded Bytecode & Hoare Triples for `$subst_next_epoch` (80), `$subst_cache_get` (81), `$subst_cache_put` (82) -/

theorem decode_spec_80 :
    Decode.decodeBody spec_80.rawBytes = some ⟨1,
      [.globalGet 21, .i32Const 1, .i32Add, .localSet 0,
       .localGet 0, .i32Eqz, .ifElse .empty [.i32Const 1, .localSet 0] [],
       .localGet 0, .globalSet 21, .localGet 0]⟩ := rfl

def nextEpochVal (cur : UInt32) : UInt32 :=
  if cur + 1 == 0 then 1 else cur + 1

/-- **Hoare Triple (`$subst_next_epoch` 80)**: Bumps `g 21` (skipping 0) with zero memory writes. -/
theorem subst_next_epoch_triple (env : ModuleEnv) (g : Nat → UInt32) (m : ByteMem) :
    WasmTriple env
      (fun st => st = ⟨initLocals [], g, m, []⟩)
      [.globalGet 21, .i32Const 1, .i32Add, .localSet 0,
       .localGet 0, .i32Eqz, .ifElse .empty [.i32Const 1, .localSet 0] [],
       .localGet 0, .globalSet 21, .localGet 0]
      (FuncPost (fun st' =>
        st'.stack = [nextEpochVal (g 21)] ∧
        st'.globals = setAt g 21 (nextEpochVal (g 21)) ∧
        st'.mem = m)) := by
  rintro _ rfl; unfold FuncPost nextEpochVal
  by_cases hz : g 21 + 1 == 0
  · apply wp_globalGet; apply wp_i32Const; apply wp_i32Add; apply wp_localSet
    apply wp_localGet; apply wp_i32Eqz
    apply wp_ifElse_true (by simp [setAt, hz, Wasm.boolToU32])
    wasm_vcg; simp [setAt, hz]
  · apply wp_globalGet; apply wp_i32Const; apply wp_i32Add; apply wp_localSet
    apply wp_localGet; apply wp_i32Eqz
    apply wp_ifElse_false (by simp [setAt, hz, Wasm.boolToU32])
    wasm_vcg; simp [setAt, hz]

/-- Hash function used by `$subst_cache_get` (81) and `$subst_cache_put` (82). -/
def substCacheHash (e depth : UInt32) : UInt32 :=
  let h0 := e ^^^ (depth * 2654435761)
  let h1 := (h0 ^^^ (h0 >>> 16)) * 2246822507
  h1 ^^^ (h1 >>> 13)

def substCacheSlotAddr (e depth : UInt32) : UInt32 :=
  (939524096 : UInt32) + (((substCacheHash e depth) &&& 4095) <<< 4)

private theorem substCacheSlotAddr_toNat (e depth : UInt32) :
    (substCacheSlotAddr e depth).toNat = 0x38000000 + ((substCacheHash e depth) &&& 4095).toNat * 16 ∧
    ((substCacheHash e depth) &&& 4095).toNat < 4096 := by
  have hlt : ((substCacheHash e depth) &&& 4095).toNat < 4096 := by
    rw [UInt32.toNat_and]
    have hle := Nat.and_le_right (n := (substCacheHash e depth).toNat) (m := (4095 : UInt32).toNat)
    have h4095 : (4095 : UInt32).toNat = 4095 := rfl; omega
  have hsh : (((substCacheHash e depth) &&& 4095) <<< 4).toNat = ((substCacheHash e depth) &&& 4095).toNat * 16 := by
    rw [UInt32.toNat_shiftLeft]; have : (4 : UInt32).toNat % 32 = 4 := by decide
    rw [this, Nat.shiftLeft_eq]; omega
  refine ⟨?_, hlt⟩
  unfold substCacheSlotAddr
  rw [UInt32.toNat_add, hsh]; simp only [UInt32.toNat_ofNat]; omega

theorem decode_spec_81 :
    Decode.decodeBody spec_81.rawBytes = some ⟨2,
      [.localGet 0, .localGet 1, .i32Const 2654435761, .i32Mul, .i32Xor, .localSet 3,
       .localGet 3, .localGet 3, .i32Const 16, .i32ShrU, .i32Xor, .i32Const 2246822507, .i32Mul, .localSet 3,
       .localGet 3, .localGet 3, .i32Const 13, .i32ShrU, .i32Xor, .localSet 3,
       .i32Const 939524096, .localGet 3, .i32Const 4095, .i32And, .i32Const 4, .i32Shl, .i32Add, .localSet 4,
       .localGet 4, .i32Load 2 12, .localGet 2, .i32Eq,
       .localGet 4, .i32Load 2 0, .localGet 0, .i32Eq,
       .localGet 4, .i32Load 2 4, .localGet 1, .i32Eq,
       .i32And, .i32And,
       .ifElse .empty [.localGet 4, .i32Load 2 8, .ret] [],
       .i32Const 0]⟩ := rfl

theorem decode_spec_82 :
    Decode.decodeBody spec_82.rawBytes = some ⟨2,
      [.localGet 0, .localGet 1, .i32Const 2654435761, .i32Mul, .i32Xor, .localSet 4,
       .localGet 4, .localGet 4, .i32Const 16, .i32ShrU, .i32Xor, .i32Const 2246822507, .i32Mul, .localSet 4,
       .localGet 4, .localGet 4, .i32Const 13, .i32ShrU, .i32Xor, .localSet 4,
       .i32Const 939524096, .localGet 4, .i32Const 4095, .i32And, .i32Const 4, .i32Shl, .i32Add, .localSet 5,
       .localGet 5, .localGet 0, .i32Store 2 0,
       .localGet 5, .localGet 1, .i32Store 2 4,
       .localGet 5, .localGet 2, .i32Store 2 8,
       .localGet 5, .localGet 3, .i32Store 2 12]⟩ := rfl

private theorem wp_subst_cache_hash_step {env : ModuleEnv} {Q}
    {loc : Nat → UInt32} {g : Nat → UInt32} {m : ByteMem} {idx : Nat} {e depth : UInt32} {tail : List Instr}
    (h0 : loc 0 = e) (h1 : loc 1 = depth) (hidx0 : idx ≠ 0) (hidx1 : idx ≠ 1)
    (hRest : ∀ loc' : Nat → UInt32,
      (∀ k, k ≠ idx → loc' k = loc k) →
      loc' idx = substCacheHash e depth →
      WasmWP env tail ⟨loc', g, m, []⟩ Q) :
    WasmWP env
      ([.localGet 0, .localGet 1, .i32Const 2654435761, .i32Mul, .i32Xor, .localSet idx,
        .localGet idx, .localGet idx, .i32Const 16, .i32ShrU, .i32Xor, .i32Const 2246822507, .i32Mul, .localSet idx,
        .localGet idx, .localGet idx, .i32Const 13, .i32ShrU, .i32Xor, .localSet idx] ++ tail)
      ⟨loc, g, m, []⟩ Q := by
  have h16 : (16 : UInt32) &&& 31 = 16 := by decide
  have h13 : (13 : UInt32) &&& 31 = 13 := by decide
  have step1 : ∀ (loc1 : Nat → UInt32), (∀ k, k ≠ idx → loc1 k = loc k) →
      loc1 idx = e ^^^ (depth * 2654435761) →
      WasmWP env
        ([.localGet idx, .localGet idx, .i32Const 16, .i32ShrU, .i32Xor, .i32Const 2246822507, .i32Mul, .localSet idx,
          .localGet idx, .localGet idx, .i32Const 13, .i32ShrU, .i32Xor, .localSet idx] ++ tail)
        ⟨loc1, g, m, []⟩ Q := by
    intro loc1 h1k h1v
    have step2 : ∀ (loc2 : Nat → UInt32), (∀ k, k ≠ idx → loc2 k = loc k) →
        loc2 idx = ((e ^^^ (depth * 2654435761)) ^^^ ((e ^^^ (depth * 2654435761)) >>> (16 : UInt32))) * (2246822507 : UInt32) →
        WasmWP env
          ([.localGet idx, .localGet idx, .i32Const 13, .i32ShrU, .i32Xor, .localSet idx] ++ tail)
          ⟨loc2, g, m, []⟩ Q := by
      intro loc2 h2k h2v
      dsimp only [List.cons_append, List.nil_append]
      apply wp_localGet; apply wp_localGet; apply wp_i32Const; apply wp_i32ShrU; apply wp_i32Xor; apply wp_localSet
      exact hRest _ (fun k hk => by simp [setAt, hk, h2k k hk]) (by simp [setAt, h2v, h13, substCacheHash])
    dsimp only [List.cons_append, List.nil_append]
    apply wp_localGet; apply wp_localGet; apply wp_i32Const; apply wp_i32ShrU; apply wp_i32Xor
    apply wp_i32Const; apply wp_i32Mul; apply wp_localSet
    exact step2 _ (fun k hk => by simp [setAt, hk, h1k k hk]) (by simp [setAt, h1v, h16])
  dsimp only [List.cons_append, List.nil_append]
  apply wp_localGet; apply wp_localGet; apply wp_i32Const; apply wp_i32Mul; apply wp_i32Xor; apply wp_localSet
  exact step1 _ (fun k hk => by simp [setAt, hk]) (by simp [setAt, h0, h1])

/-- **Hoare Triple (`$subst_cache_get` 81)**: Reads L2 Subst Cache slot; on hit under `SubstCacheValid`,
    returns a valid `res` denoting `f (A.denoteExpr e) depth.toNat` with zero memory writes. -/
theorem subst_cache_get_triple {m g envV lctx} (A : ArenaValid m g envV lctx)
    (e depth epoch : UInt32) {f : VExpr → Nat → VExpr}
    (heV : A.exprValid e) (hSC : SubstCacheValid A epoch f) :
    let addr := substCacheSlotAddr e depth
    let hit := (m.read32 (addr + 12) == epoch) && (m.read32 addr == e) && (m.read32 (addr + 4) == depth)
    let out := if hit then m.read32 (addr + 8) else 0
    WasmTriple allKernelEnv
      (fun st => st = ⟨initLocals [e, depth, epoch], g, m, []⟩)
      [.localGet 0, .localGet 1, .i32Const 2654435761, .i32Mul, .i32Xor, .localSet 3,
       .localGet 3, .localGet 3, .i32Const 16, .i32ShrU, .i32Xor, .i32Const 2246822507, .i32Mul, .localSet 3,
       .localGet 3, .localGet 3, .i32Const 13, .i32ShrU, .i32Xor, .localSet 3,
       .i32Const 939524096, .localGet 3, .i32Const 4095, .i32And, .i32Const 4, .i32Shl, .i32Add, .localSet 4,
       .localGet 4, .i32Load 2 12, .localGet 2, .i32Eq,
       .localGet 4, .i32Load 2 0, .localGet 0, .i32Eq,
       .localGet 4, .i32Load 2 4, .localGet 1, .i32Eq,
       .i32And, .i32And,
       .ifElse .empty [.localGet 4, .i32Load 2 8, .ret] [],
       .i32Const 0]
      (FuncPost (fun st' =>
        st'.stack = [out] ∧ st'.globals = g ∧ st'.mem = m ∧
        (out ≠ 0 → A.exprValid out ∧ A.denoteExpr out = f (A.denoteExpr e) depth.toNat))) := by
  have hmem := A.mem_size
  have ⟨hAddr, hSlotLt⟩ := substCacheSlotAddr_toNat e depth
  have hBnd : ∀ off : UInt32, off.toNat ≤ 12 →
      (substCacheSlotAddr e depth).toNat + off.toNat < 2 ^ 32 ∧
      (substCacheSlotAddr e depth).toNat + off.toNat + 4 ≤ m.sizeBytes := by
    intro off hoff; rw [hAddr]; unfold Kernel.memSizeBytes at hmem; omega
  have h4 : (4 : UInt32) &&& 31 = 4 := by decide
  have hSlotEq : substCacheSlotAddr e depth =
      (0x38000000 : UInt32) + UInt32.ofNat (((substCacheHash e depth) &&& 4095).toNat * 16) := by
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (substCacheSlotAddr e depth).toNat = ((0x38000000 : UInt32) + UInt32.ofNat (((substCacheHash e depth) &&& 4095).toNat * 16)).toNat
    have hOf : (UInt32.ofNat (((substCacheHash e depth) &&& 4095).toNat * 16)).toNat = ((substCacheHash e depth) &&& 4095).toNat * 16 := by
      simp only [UInt32.toNat_ofNat']; omega
    rw [hAddr, UInt32.toNat_add, hOf]
    have : (0x38000000 : UInt32).toNat = 0x38000000 := rfl; rw [this]; omega
  dsimp only; rintro _ rfl; unfold FuncPost
  apply wp_subst_cache_hash_step (idx := 3) (e := e) (depth := depth) (by simp [initLocals]) (by simp [initLocals]) (by decide) (by decide)
  intro loc1 h1k h1v
  have hl0 : loc1 0 = e := by rw [h1k 0 (by decide)]; rfl
  have hl1 : loc1 1 = depth := by rw [h1k 1 (by decide)]; rfl
  have hl2 : loc1 2 = epoch := by rw [h1k 2 (by decide)]; rfl
  apply wp_i32Const; apply wp_localGet; apply wp_i32Const; apply wp_i32And; apply wp_i32Const; apply wp_i32Shl
  apply wp_i32Add; apply wp_localSet
  have hLoc4 : setAt loc1 4 ((939524096 : UInt32) + ((loc1 3 &&& 4095) <<< (4 &&& 31))) 4 = substCacheSlotAddr e depth := by
    simp [setAt, h1v, h4, substCacheSlotAddr]
  apply wp_localGet
  apply Wasm.VCG.wp_i32Load_add (by rw [hLoc4]; exact (hBnd 12 (by decide)).1) (by rw [hLoc4]; exact (hBnd 12 (by decide)).2)
  apply wp_localGet; apply wp_i32Eq
  apply wp_localGet
  apply Wasm.VCG.wp_i32Load_add (by rw [hLoc4]; exact (hBnd 0 (by decide)).1) (by rw [hLoc4]; exact (hBnd 0 (by decide)).2)
  apply wp_localGet; apply wp_i32Eq
  apply wp_localGet
  apply Wasm.VCG.wp_i32Load_add (by rw [hLoc4]; exact (hBnd 4 (by decide)).1) (by rw [hLoc4]; exact (hBnd 4 (by decide)).2)
  apply wp_localGet; apply wp_i32Eq
  apply wp_i32And; apply wp_i32And
  by_cases hHit : ((m.read32 (substCacheSlotAddr e depth + 12) == epoch) &&
      (m.read32 (substCacheSlotAddr e depth) == e) &&
      (m.read32 (substCacheSlotAddr e depth + 4) == depth)) = true
  · simp only [Bool.and_eq_true, beq_iff_eq] at hHit
    obtain ⟨⟨hEpEq, hEEq⟩, hDEq⟩ := hHit
    apply wp_ifElse_true
    · rw [hLoc4]; simp [setAt, hl0, hl1, hl2, hEpEq, hEEq, hDEq, Wasm.boolToU32, UInt32.add_zero]
    apply wp_localGet
    apply Wasm.VCG.wp_i32Load_add (by rw [hLoc4]; exact (hBnd 8 (by decide)).1) (by rw [hLoc4]; exact (hBnd 8 (by decide)).2)
    apply wp_ret
    refine ⟨Or.inr rfl, by rw [hLoc4]; simp [hEpEq, hEEq, hDEq], rfl, rfl, fun _ => ?_⟩
    have hHitTrue : ((m.read32 (substCacheSlotAddr e depth + 12) == epoch) &&
        (m.read32 (substCacheSlotAddr e depth) == e) &&
        (m.read32 (substCacheSlotAddr e depth + 4) == depth)) = true := by
      simp [hEpEq, hEEq, hDEq]
    simp only [hHitTrue, ↓reduceIte]
    rw [hSlotEq] at hEpEq hEEq hDEq ⊢
    have hres := hSC _ hSlotLt hEpEq (by rw [hEEq]; exact heV)
    rw [hEEq, hDEq] at hres
    exact hres
  · have hMiss : ((m.read32 (substCacheSlotAddr e depth + 12) == epoch) &&
        (m.read32 (substCacheSlotAddr e depth) == e) &&
        (m.read32 (substCacheSlotAddr e depth + 4) == depth)) = false :=
      Bool.eq_false_iff.mpr hHit
    apply wp_ifElse_false
    · rw [hLoc4]
      cases h1 : (m.read32 (substCacheSlotAddr e depth + 12) == epoch) <;>
      cases h2 : (m.read32 (substCacheSlotAddr e depth) == e) <;>
      cases h3 : (m.read32 (substCacheSlotAddr e depth + 4) == depth) <;>
      simp [setAt, hl0, hl1, hl2, Wasm.boolToU32, UInt32.add_zero, h1, h2, h3] at hMiss ⊢
    apply wp_nil; apply wp_i32Const; apply wp_nil
    simp [hMiss]

private theorem wp_subst_cache_put_addr {env : ModuleEnv} {Q}
    (e depth res epoch : UInt32) (g : Nat → UInt32) (m : ByteMem)
    (hRest : ∀ loc : Nat → UInt32,
      loc 0 = e → loc 1 = depth → loc 2 = res → loc 3 = epoch →
      loc 5 = substCacheSlotAddr e depth →
      WasmWP env
        [.localGet 5, .localGet 0, .i32Store 2 0,
         .localGet 5, .localGet 1, .i32Store 2 4,
         .localGet 5, .localGet 2, .i32Store 2 8,
         .localGet 5, .localGet 3, .i32Store 2 12]
        ⟨loc, g, m, []⟩ Q) :
    WasmWP env
      [.localGet 0, .localGet 1, .i32Const 2654435761, .i32Mul, .i32Xor, .localSet 4,
       .localGet 4, .localGet 4, .i32Const 16, .i32ShrU, .i32Xor, .i32Const 2246822507, .i32Mul, .localSet 4,
       .localGet 4, .localGet 4, .i32Const 13, .i32ShrU, .i32Xor, .localSet 4,
       .i32Const 939524096, .localGet 4, .i32Const 4095, .i32And, .i32Const 4, .i32Shl, .i32Add, .localSet 5,
       .localGet 5, .localGet 0, .i32Store 2 0,
       .localGet 5, .localGet 1, .i32Store 2 4,
       .localGet 5, .localGet 2, .i32Store 2 8,
       .localGet 5, .localGet 3, .i32Store 2 12]
      ⟨initLocals [e, depth, res, epoch], g, m, []⟩ Q := by
  have h4 : (4 : UInt32) &&& 31 = 4 := by decide
  apply wp_subst_cache_hash_step (idx := 4) (e := e) (depth := depth) (by simp [initLocals]) (by simp [initLocals]) (by decide) (by decide)
  intro loc1 h1k h1v
  apply wp_i32Const; apply wp_localGet; apply wp_i32Const; apply wp_i32And; apply wp_i32Const; apply wp_i32Shl
  apply wp_i32Add; apply wp_localSet
  exact hRest _
    (by simp [setAt, h1k 0 (by decide), initLocals])
    (by simp [setAt, h1k 1 (by decide), initLocals])
    (by simp [setAt, h1k 2 (by decide), initLocals])
    (by simp [setAt, h1k 3 (by decide), initLocals])
    (by simp [setAt, h1v, h4, substCacheSlotAddr])

/-- Pure ByteMem lemma for 4 consecutive 32-bit stores `[e, depth, res, epoch]` to a
    16-byte L2 Subst Cache slot `addr = 0x38000000 + slot * 16` (`slot < 4096`). -/
private theorem four_stores_subst_cache
    {m m1 m2 m3 m4 : ByteMem} {addr e depth res epoch : UInt32} {slot : Nat}
    (hmem : Kernel.memSizeBytes ≤ m.sizeBytes)
    (hSlotLt : slot < 4096)
    (hAddr : addr.toNat = 0x38000000 + slot * 16)
    (hSlotEq : addr = (0x38000000 : UInt32) + UInt32.ofNat (slot * 16))
    (hm1 : m.store32 addr e = some m1)
    (hm2 : m1.store32 (addr + 4) depth = some m2)
    (hm3 : m2.store32 (addr + 8) res = some m3)
    (hm4 : m3.store32 (addr + 12) epoch = some m4) :
    m4.sizeBytes = m.sizeBytes ∧
    (∀ x : UInt32, ¬ SubstCacheModRegion x.toNat → m4.read8 x = m.read8 x) ∧
    m4.read32 ((0x38000000 : UInt32) + UInt32.ofNat (slot * 16)) = e ∧
    m4.read32 ((0x38000000 : UInt32) + UInt32.ofNat (slot * 16) + 4) = depth ∧
    m4.read32 ((0x38000000 : UInt32) + UInt32.ofNat (slot * 16) + 8) = res ∧
    (∀ s' : Nat, s' < 4096 → s' ≠ slot → ∀ off : UInt32, off.toNat ≤ 12 →
      m4.read32 ((0x38000000 : UInt32) + UInt32.ofNat (s' * 16) + off) =
      m.read32 ((0x38000000 : UInt32) + UInt32.ofNat (s' * 16) + off)) := by
  have hsz1 : m1.sizeBytes = m.sizeBytes := ByteMem.store32_sizeBytes hm1
  have hsz2 : m2.sizeBytes = m.sizeBytes := by rw [ByteMem.store32_sizeBytes hm2, hsz1]
  have hsz3 : m3.sizeBytes = m.sizeBytes := by rw [ByteMem.store32_sizeBytes hm3, hsz2]
  have hsz4 : m4.sizeBytes = m.sizeBytes := by rw [ByteMem.store32_sizeBytes hm4, hsz3]
  have h4n : (4 : UInt32).toNat = 4 := rfl
  have h8n : (8 : UInt32).toNat = 8 := rfl
  have h12n : (12 : UInt32).toNat = 12 := rfl
  have hBaseN : (0x38000000 : UInt32).toNat = 0x38000000 := rfl
  have hOffN : ∀ off : UInt32, off.toNat ≤ 12 →
      (addr + off).toNat = 0x38000000 + slot * 16 + off.toNat := by
    intro off hoff; rw [UInt32.toNat_add, hAddr]; omega
  have h4b : (addr + 4).toNat = 0x38000000 + slot * 16 + 4 := by rw [hOffN 4 (by decide), h4n]
  have h8b : (addr + 8).toNat = 0x38000000 + slot * 16 + 8 := by rw [hOffN 8 (by decide), h8n]
  have h12b : (addr + 12).toNat = 0x38000000 + slot * 16 + 12 := by rw [hOffN 12 (by decide), h12n]
  refine ⟨hsz4, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    unfold SubstCacheModRegion at hx
    rw [ByteMem.read8_store32_disjoint (a := x) hm4 (by rw [h12b]; omega) (by rw [h12b]; omega)]
    rw [ByteMem.read8_store32_disjoint (a := x) hm3 (by rw [h8b]; omega) (by rw [h8b]; omega)]
    rw [ByteMem.read8_store32_disjoint (a := x) hm2 (by rw [h4b]; omega) (by rw [h4b]; omega)]
    exact ByteMem.read8_store32_disjoint (a := x) hm1 (by rw [hAddr]; omega) (by rw [hAddr]; omega)
  · rw [← hSlotEq]
    rw [ByteMem.read32_store32_disjoint hm4 (by rw [h12b]; omega) (by rw [hAddr]; omega) (Or.inr (by rw [hAddr, h12b]; omega))]
    rw [ByteMem.read32_store32_disjoint hm3 (by rw [h8b]; omega) (by rw [hAddr]; omega) (Or.inr (by rw [hAddr, h8b]; omega))]
    rw [ByteMem.read32_store32_disjoint hm2 (by rw [h4b]; omega) (by rw [hAddr]; omega) (Or.inr (by rw [hAddr, h4b]; omega))]
    exact ByteMem.read32_store32_same hm1 (by rw [hAddr]; omega)
  · rw [← hSlotEq]
    rw [ByteMem.read32_store32_disjoint hm4 (by rw [h12b]; omega) (by rw [h4b]; omega) (Or.inr (by rw [h4b, h12b]; omega))]
    rw [ByteMem.read32_store32_disjoint hm3 (by rw [h8b]; omega) (by rw [h4b]; omega) (Or.inr (by rw [h4b, h8b]; omega))]
    exact ByteMem.read32_store32_same hm2 (by rw [h4b]; omega)
  · rw [← hSlotEq]
    rw [ByteMem.read32_store32_disjoint hm4 (by rw [h12b]; omega) (by rw [h8b]; omega) (Or.inr (by rw [h8b, h12b]; omega))]
    exact ByteMem.read32_store32_same hm3 (by rw [h8b]; omega)
  · intro s' hs' hne off hoff
    have hOfS : (UInt32.ofNat (s' * 16)).toNat = s' * 16 := by simp only [UInt32.toNat_ofNat']; omega
    have hA0 : ((0x38000000 : UInt32) + UInt32.ofNat (s' * 16)).toNat = 0x38000000 + s' * 16 := by
      rw [UInt32.toNat_add, hBaseN, hOfS]; omega
    have hA' : ((0x38000000 : UInt32) + UInt32.ofNat (s' * 16) + off).toNat = 0x38000000 + s' * 16 + off.toNat := by
      rw [UInt32.toNat_add, hA0]; omega
    rw [ByteMem.read32_store32_disjoint hm4 (by rw [h12b]; omega) (by rw [hA']; omega) (by rw [h12b, hA']; omega)]
    rw [ByteMem.read32_store32_disjoint hm3 (by rw [h8b]; omega) (by rw [hA']; omega) (by rw [h8b, hA']; omega)]
    rw [ByteMem.read32_store32_disjoint hm2 (by rw [h4b]; omega) (by rw [hA']; omega) (by rw [h4b, hA']; omega)]
    exact ByteMem.read32_store32_disjoint hm1 (by rw [hAddr]; omega) (by rw [hA']; omega) (by rw [hAddr, hA']; omega)

/-- Generic 4-word store sequence `[addr+0..+12]` factored out for O(1) kernel checking. -/
private theorem wp_four_stores_32 {env : ModuleEnv} {loc : Nat → UInt32} {g : Nat → UInt32} {m : ByteMem}
    {rAddr r0 r1 r2 r3 : Nat} {addr v0 v1 v2 v3 : UInt32} {tail : List Instr} {Q}
    (hA : loc rAddr = addr) (h0 : loc r0 = v0) (h1 : loc r1 = v1) (h2 : loc r2 = v2) (h3 : loc r3 = v3)
    (hBnd0 : addr.toNat + 4 ≤ m.sizeBytes)
    (hBnd4a : addr.toNat + 4 < 2 ^ 32) (hBnd4b : addr.toNat + 8 ≤ m.sizeBytes)
    (hBnd8a : addr.toNat + 8 < 2 ^ 32) (hBnd8b : addr.toNat + 12 ≤ m.sizeBytes)
    (hBnd12a : addr.toNat + 12 < 2 ^ 32) (hBnd12b : addr.toNat + 16 ≤ m.sizeBytes)
    (hCont : ∀ m1 m2 m3 m4,
      m.store32 addr v0 = some m1 →
      m1.store32 (addr + 4) v1 = some m2 →
      m2.store32 (addr + 8) v2 = some m3 →
      m3.store32 (addr + 12) v3 = some m4 →
      WasmWP env tail ⟨loc, g, m4, []⟩ Q) :
    WasmWP env
      ([.localGet rAddr, .localGet r0, .i32Store 2 0,
        .localGet rAddr, .localGet r1, .i32Store 2 4,
        .localGet rAddr, .localGet r2, .i32Store 2 8,
        .localGet rAddr, .localGet r3, .i32Store 2 12] ++ tail)
      ⟨loc, g, m, []⟩ Q := by
  simp only [List.cons_append, List.nil_append]
  apply wp_localGet; apply wp_localGet
  apply Wasm.VCG.wp_i32Store0 (by rw [hA]; exact hBnd0)
  intro m1 hm1; rw [hA, h0] at hm1
  have hsz1 : m1.sizeBytes = m.sizeBytes := ByteMem.store32_sizeBytes hm1
  apply wp_localGet; apply wp_localGet
  apply Wasm.VCG.wp_i32Store_add (by rw [hA]; exact hBnd4a) (by rw [hA, hsz1]; exact hBnd4b)
  intro m2 hm2; rw [hA, h1] at hm2
  have hsz2 : m2.sizeBytes = m.sizeBytes := by rw [ByteMem.store32_sizeBytes hm2, hsz1]
  apply wp_localGet; apply wp_localGet
  apply Wasm.VCG.wp_i32Store_add (by rw [hA]; exact hBnd8a) (by rw [hA, hsz2]; exact hBnd8b)
  intro m3 hm3; rw [hA, h2] at hm3
  have hsz3 : m3.sizeBytes = m.sizeBytes := by rw [ByteMem.store32_sizeBytes hm3, hsz2]
  apply wp_localGet; apply wp_localGet
  apply Wasm.VCG.wp_i32Store_add (by rw [hA]; exact hBnd12a) (by rw [hA, hsz3]; exact hBnd12b)
  intro m4 hm4; rw [hA, h3] at hm4
  exact hCont m1 m2 m3 m4 hm1 hm2 hm3 hm4

/-- **Hoare Triple (`$subst_cache_put` 82)**: Writes `[e, depth, res, epoch]` to L2 Subst Cache,
    modifies ONLY `SubstCacheModRegion`, and preserves `SubstCacheValid`. -/
theorem subst_cache_put_triple {m g envV lctx} (A : ArenaValid m g envV lctx)
    (e depth res epoch : UInt32) {f : VExpr → Nat → VExpr}
    (heV : A.exprValid e) (hresV : A.exprValid res)
    (hresDen : A.denoteExpr res = f (A.denoteExpr e) depth.toNat)
    (hSC : SubstCacheValid A epoch f) :
    WasmTriple allKernelEnv
      (fun st => st = ⟨initLocals [e, depth, res, epoch], g, m, []⟩)
      [.localGet 0, .localGet 1, .i32Const 2654435761, .i32Mul, .i32Xor, .localSet 4,
       .localGet 4, .localGet 4, .i32Const 16, .i32ShrU, .i32Xor, .i32Const 2246822507, .i32Mul, .localSet 4,
       .localGet 4, .localGet 4, .i32Const 13, .i32ShrU, .i32Xor, .localSet 4,
       .i32Const 939524096, .localGet 4, .i32Const 4095, .i32And, .i32Const 4, .i32Shl, .i32Add, .localSet 5,
       .localGet 5, .localGet 0, .i32Store 2 0,
       .localGet 5, .localGet 1, .i32Store 2 4,
       .localGet 5, .localGet 2, .i32Store 2 8,
       .localGet 5, .localGet 3, .i32Store 2 12]
      (FuncPost (fun st' =>
        st'.stack = [] ∧ st'.globals = g ∧
        Modifies SubstCacheModRegion (fun _ => False) ⟨initLocals [e, depth, res, epoch], g, m, []⟩ st' ∧
        (∀ A' : ArenaValid st'.mem g envV lctx,
          A'.exprValid = A.exprValid → A'.denoteExpr = A.denoteExpr →
          A'.lvlValid = A.lvlValid → A'.denoteLevel = A.denoteLevel →
          SubstCacheValid A' epoch f))) := by
  have hmem := A.mem_size
  have ⟨hAddr, hSlotLt⟩ := substCacheSlotAddr_toNat e depth
  let slot := ((substCacheHash e depth) &&& 4095).toNat
  have hSlotEq : substCacheSlotAddr e depth =
      (0x38000000 : UInt32) + UInt32.ofNat (slot * 16) := by
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (substCacheSlotAddr e depth).toNat = ((0x38000000 : UInt32) + UInt32.ofNat (slot * 16)).toNat
    have hOf : (UInt32.ofNat (slot * 16)).toNat = slot * 16 := by
      simp only [UInt32.toNat_ofNat']; omega
    rw [hAddr, UInt32.toNat_add, hOf]
    have : (0x38000000 : UInt32).toNat = 0x38000000 := rfl; rw [this]; omega
  rintro _ rfl; unfold FuncPost
  apply wp_subst_cache_put_addr e depth res epoch g m
  intro loc hl0 hl1 hl2 hl3 hl5
  refine wp_four_stores_32 (tail := []) hl5 hl0 hl1 hl2 hl3
    (by rw [hAddr]; unfold Kernel.memSizeBytes at hmem; omega)
    (by rw [hAddr]; omega) (by rw [hAddr]; unfold Kernel.memSizeBytes at hmem; omega)
    (by rw [hAddr]; omega) (by rw [hAddr]; unfold Kernel.memSizeBytes at hmem; omega)
    (by rw [hAddr]; omega) (by rw [hAddr]; unfold Kernel.memSizeBytes at hmem; omega) ?_
  intro m1 m2 m3 m4 hm1 hm2 hm3 hm4
  apply wp_nil
  obtain ⟨hsz4, hNotSC, hSlot0, hSlot4, hSlot8, hOther⟩ :=
    four_stores_subst_cache hmem hSlotLt hAddr hSlotEq hm1 hm2 hm3 hm4
  refine ⟨Or.inl rfl, rfl, rfl, ⟨hsz4, hNotSC, fun _ _ => rfl⟩, ?_⟩
  intro A' hVeq hDeq hLveq hLdeq
  exact SubstCacheValid.of_write
    ⟨fun x hx => ⟨by rw [hVeq]; exact hx, by rw [hDeq]⟩, hLveq, hLdeq⟩
    hSC hSlotLt (by rw [hVeq]; exact heV) (by rw [hVeq]; exact hresV)
    (by rw [hDeq]; exact hresDen)
    hSlot0 hSlot4 hSlot8 hOther
    (fun _ _ _ _ h => by rw [← hVeq]; exact h)

/-! ## Section 2: Arena-Monotonic Constructor Contract for Recursive Substitution -/

/-- Hoare-level contract for expression constructors (`mk_bvar` 64, `mk_sort` 66, `mk_app` 70,
    `mk_lam` 72, `mk_forall` 73, `mk_let` 74, `mk_proj` 78, `mk_mdata` 79).
    Each constructor monotonically extends `ArenaValid`, leaves the L2 Subst Cache
    `[0x38000000, 0x38010000)` and any disjoint caller buffer untouched, and returns
    a valid node denoting the expected `Spec.VExpr`.

    Note: `64, 66, 72, 73, 74, 78, 79` are all proved directly from compiled bytecode in
    `Proofs.ArenaAlloc`; `70` (`$expr_mk_app`) is parameterized here cleanly pending `i64`
    decoder support in `Wasm.Decode`. -/
structure SubstCtorContract (env : ModuleEnv) (envV : VEnv) (lctx : VLctx)
    (roBase : UInt32) (roLen : Nat) where
  /-- Extra invariant maintained across constructor calls (e.g., const/decl lists outside Subst Cache). -/
  inv : ∀ {m g}, ArenaValid m g envV lctx → Prop
  inv_of_subst_cache : ∀ {m m' g g'} (A : ArenaValid m g envV lctx) (A' : ArenaValid m' g' envV lctx),
    inv A → A'.exprValid = A.exprValid → A'.denoteExpr = A.denoteExpr →
    (∀ x : UInt32, ¬ SubstCacheModRegion x.toNat → m'.read8 x = m.read8 x) →
    (∀ i, i ≠ 21 → g' i = g i) → inv A'
  old_valid_of_cache : ∀ {m m' g g'} (A : ArenaValid m g envV lctx) (A' : ArenaValid m' g' envV lctx),
    inv A → inv A' → ArenaExt A A' →
    ∀ epoch : UInt32, ∀ s : Nat, s < 4096 →
      let addr := (0x38000000 : UInt32) + UInt32.ofNat (s * 16)
      m.read32 (addr + 12) = epoch → A'.exprValid (m.read32 addr) → A.exprValid (m.read32 addr)
  mk_bvar_call : ∀ {m g} (A : ArenaValid m g envV lctx) (idx : UInt32),
    inv A →
    ∃ fSpec fb, env 64 = some fSpec ∧ Decode.decodeBody fSpec.rawBytes = some fb ∧
      fSpec.numParams = 1 ∧ fSpec.numResults = 1 ∧
      WasmTriple env
        (fun st => st = ⟨initLocals [idx], g, m, []⟩) fb.instrs
        (FuncPost (fun st' =>
          ∃ res, st'.stack = [res] ∧
          ∃ A' : ArenaValid st'.mem st'.globals envV lctx,
            inv A' ∧ ArenaExt A A' ∧
            memAgreeOn m st'.mem 0x38000000 0x38010000 ∧
            BufPreserved m st'.mem roBase roLen ∧
            A'.exprValid res ∧ A'.denoteExpr res = .bvar idx.toNat))
  mk_sort_call : ∀ {m g} (A : ArenaValid m g envV lctx) (lvl : UInt32),
    inv A → A.lvlValid lvl →
    ∃ fSpec fb, env 66 = some fSpec ∧ Decode.decodeBody fSpec.rawBytes = some fb ∧
      fSpec.numParams = 1 ∧ fSpec.numResults = 1 ∧
      WasmTriple env
        (fun st => st = ⟨initLocals [lvl], g, m, []⟩) fb.instrs
        (FuncPost (fun st' =>
          ∃ res, st'.stack = [res] ∧
          ∃ A' : ArenaValid st'.mem st'.globals envV lctx,
            inv A' ∧ ArenaExt A A' ∧
            memAgreeOn m st'.mem 0x38000000 0x38010000 ∧
            BufPreserved m st'.mem roBase roLen ∧
            A'.exprValid res ∧ A'.denoteExpr res = .sort (A.denoteLevel lvl)))
  mk_app_call : ∀ {m g} (A : ArenaValid m g envV lctx) (fn arg : UInt32),
    inv A → A.exprValid fn → A.exprValid arg →
    ∃ fSpec fb, env 70 = some fSpec ∧ Decode.decodeBody fSpec.rawBytes = some fb ∧
      fSpec.numParams = 2 ∧ fSpec.numResults = 1 ∧
      WasmTriple env
        (fun st => st = ⟨initLocals [fn, arg], g, m, []⟩) fb.instrs
        (FuncPost (fun st' =>
          ∃ res, st'.stack = [res] ∧
          ∃ A' : ArenaValid st'.mem st'.globals envV lctx,
            inv A' ∧ ArenaExt A A' ∧
            memAgreeOn m st'.mem 0x38000000 0x38010000 ∧
            BufPreserved m st'.mem roBase roLen ∧
            A'.exprValid res ∧ A'.denoteExpr res = .app (A.denoteExpr fn) (A.denoteExpr arg)))
  mk_lam_call : ∀ {m g} (A : ArenaValid m g envV lctx) (nm ty body bi : UInt32),
    inv A → A.exprValid ty → A.exprValid body →
    ∃ fSpec fb, env 72 = some fSpec ∧ Decode.decodeBody fSpec.rawBytes = some fb ∧
      fSpec.numParams = 4 ∧ fSpec.numResults = 1 ∧
      WasmTriple env
        (fun st => st = ⟨initLocals [nm, ty, body, bi], g, m, []⟩) fb.instrs
        (FuncPost (fun st' =>
          ∃ res, st'.stack = [res] ∧
          ∃ A' : ArenaValid st'.mem st'.globals envV lctx,
            inv A' ∧ ArenaExt A A' ∧
            memAgreeOn m st'.mem 0x38000000 0x38010000 ∧
            BufPreserved m st'.mem roBase roLen ∧
            A'.exprValid res ∧ A'.denoteExpr res = .lam nm (A.denoteExpr ty) (A.denoteExpr body) bi))
  mk_forall_call : ∀ {m g} (A : ArenaValid m g envV lctx) (nm ty body bi : UInt32),
    inv A → A.exprValid ty → A.exprValid body →
    ∃ fSpec fb, env 73 = some fSpec ∧ Decode.decodeBody fSpec.rawBytes = some fb ∧
      fSpec.numParams = 4 ∧ fSpec.numResults = 1 ∧
      WasmTriple env
        (fun st => st = ⟨initLocals [nm, ty, body, bi], g, m, []⟩) fb.instrs
        (FuncPost (fun st' =>
          ∃ res, st'.stack = [res] ∧
          ∃ A' : ArenaValid st'.mem st'.globals envV lctx,
            inv A' ∧ ArenaExt A A' ∧
            memAgreeOn m st'.mem 0x38000000 0x38010000 ∧
            BufPreserved m st'.mem roBase roLen ∧
            A'.exprValid res ∧ A'.denoteExpr res = .forallE nm (A.denoteExpr ty) (A.denoteExpr body) bi))
  mk_let_call : ∀ {m g} (A : ArenaValid m g envV lctx) (nm ty val body : UInt32),
    inv A → A.exprValid ty → A.exprValid val → A.exprValid body →
    ∃ fSpec fb, env 74 = some fSpec ∧ Decode.decodeBody fSpec.rawBytes = some fb ∧
      fSpec.numParams = 4 ∧ fSpec.numResults = 1 ∧
      WasmTriple env
        (fun st => st = ⟨initLocals [nm, ty, val, body], g, m, []⟩) fb.instrs
        (FuncPost (fun st' =>
          ∃ res, st'.stack = [res] ∧
          ∃ A' : ArenaValid st'.mem st'.globals envV lctx,
            inv A' ∧ ArenaExt A A' ∧
            memAgreeOn m st'.mem 0x38000000 0x38010000 ∧
            BufPreserved m st'.mem roBase roLen ∧
            A'.exprValid res ∧ A'.denoteExpr res = .letE nm (A.denoteExpr ty) (A.denoteExpr val) (A.denoteExpr body)))
  mk_proj_call : ∀ {m g} (A : ArenaValid m g envV lctx) (sn idx struct : UInt32),
    inv A → A.exprValid struct →
    ∃ fSpec fb, env 78 = some fSpec ∧ Decode.decodeBody fSpec.rawBytes = some fb ∧
      fSpec.numParams = 3 ∧ fSpec.numResults = 1 ∧
      WasmTriple env
        (fun st => st = ⟨initLocals [sn, idx, struct], g, m, []⟩) fb.instrs
        (FuncPost (fun st' =>
          ∃ res, st'.stack = [res] ∧
          ∃ A' : ArenaValid st'.mem st'.globals envV lctx,
            inv A' ∧ ArenaExt A A' ∧
            memAgreeOn m st'.mem 0x38000000 0x38010000 ∧
            BufPreserved m st'.mem roBase roLen ∧
            A'.exprValid res ∧ A'.denoteExpr res = .proj sn idx (A.denoteExpr struct)))
  mk_mdata_call : ∀ {m g} (A : ArenaValid m g envV lctx) (inner : UInt32),
    inv A → A.exprValid inner →
    ∃ fSpec fb, env 79 = some fSpec ∧ Decode.decodeBody fSpec.rawBytes = some fb ∧
      fSpec.numParams = 1 ∧ fSpec.numResults = 1 ∧
      WasmTriple env
        (fun st => st = ⟨initLocals [inner], g, m, []⟩) fb.instrs
        (FuncPost (fun st' =>
          ∃ res, st'.stack = [res] ∧
          ∃ A' : ArenaValid st'.mem st'.globals envV lctx,
            inv A' ∧ ArenaExt A A' ∧
            memAgreeOn m st'.mem 0x38000000 0x38010000 ∧
            BufPreserved m st'.mem roBase roLen ∧
            A'.exprValid res ∧ A'.denoteExpr res = .mdata (A.denoteExpr inner)))

/-! ## Section 3: Full Recursive Instantiation (`$r2_subst_bvar_leaf` 130, `$r2_inst_rev_closed_rec` 131, `$r2_inst_rev_closed` 132) -/

/-- Valid closed-argument array at `[argsPtr, argsPtr + n * 4)` denoting `args : List VExpr`. -/
def ArgsValid {m g envV lctx} (A : ArenaValid m g envV lctx)
    (argsPtr : UInt32) (n : Nat) (args : List VExpr) : Prop :=
  args.length = n ∧
  argsPtr.toNat + n * 4 < 2 ^ 32 ∧
  argsPtr.toNat + n * 4 ≤ Kernel.memSizeBytes ∧
  (∀ i (hi : i < args.length),
    let id := m.read32 (argsPtr + UInt32.ofNat (i * 4))
    A.exprValid id ∧ A.denoteExpr id = args[i])

theorem ArgsValid.of_ext {m m' g g' envV lctx}
    {A : ArenaValid m g envV lctx} {A' : ArenaValid m' g' envV lctx}
    {argsPtr : UInt32} {n : Nat} {args : List VExpr}
    (hArgs : ArgsValid A argsPtr n args) (hExt : ArenaExt A A')
    (hBuf : BufPreserved m m' argsPtr n) :
    ArgsValid A' argsPtr n args := by
  have h1 := hArgs.1; have h2 := hArgs.2.1; have h3 := hArgs.2.2.1
  refine ⟨h1, h2, h3, fun i hi => ?_⟩
  have hi4 : i * 4 < 2 ^ 32 := by omega
  have hOf : (UInt32.ofNat (i * 4)).toNat = i * 4 := by
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hi4]
  have hAddr : (argsPtr + UInt32.ofNat (i * 4)).toNat = argsPtr.toNat + i * 4 := by
    rw [UInt32.toNat_add, hOf]; omega
  have hEq : m'.read32 (argsPtr + UInt32.ofNat (i * 4)) = m.read32 (argsPtr + UInt32.ofNat (i * 4)) :=
    (read32_eq_of_memAgreeOn hBuf (by omega) (by omega) (by omega)).symm
  rw [hEq]
  obtain ⟨hv, hd⟩ := hArgs.2.2.2 i hi
  obtain ⟨hv', hd'⟩ := hExt.1 _ hv
  exact ⟨hv', hd'.trans hd⟩

theorem decode_spec_130 :
    Decode.decodeBody spec_130.rawBytes = some ⟨1,
      [.localGet 1, .localGet 4, .i32LtU,
       .ifElse .empty [.localGet 0, .ret] [],
       .localGet 1, .localGet 4, .i32Sub, .localSet 5,
       .localGet 5, .localGet 3, .i32LtU,
       .ifElse .empty
         [.localGet 2, .localGet 3, .i32Const 1, .i32Sub, .localGet 5, .i32Sub,
          .i32Const 2, .i32Shl, .i32Add, .i32Load 2 0, .ret] [],
       .localGet 1, .localGet 3, .i32Sub, .call 64]⟩ := rfl

private theorem u32_sub_toNat {a b : UInt32} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat :=
  UInt32.toNat_sub_of_le a b (UInt32.le_iff_toNat_le.mpr h)

/-- **Hoare Triple (`$r2_subst_bvar_leaf` 130)**: Soundness of `BVar` leaf substitution for
    arbitrary `idx`, `depth`, and closed argument array `args` of length `n`. -/
theorem r2_subst_bvar_leaf_triple {env : ModuleEnv} {m g envV lctx}
    (A : ArenaValid m g envV lctx)
    (argsPtr : UInt32) (n : UInt32) (args : List VExpr)
    (C : SubstCtorContract env envV lctx argsPtr n.toNat)
    (hInv : C.inv A) (hArgs : ArgsValid A argsPtr n.toNat args)
    (e idx depth : UInt32) (heV : A.exprValid e) (heDen : A.denoteExpr e = .bvar idx.toNat) :
    WasmTriple env
      (fun st => st = ⟨initLocals [e, idx, argsPtr, n, depth], g, m, []⟩)
      [.localGet 1, .localGet 4, .i32LtU,
       .ifElse .empty [.localGet 0, .ret] [],
       .localGet 1, .localGet 4, .i32Sub, .localSet 5,
       .localGet 5, .localGet 3, .i32LtU,
       .ifElse .empty
         [.localGet 2, .localGet 3, .i32Const 1, .i32Sub, .localGet 5, .i32Sub,
          .i32Const 2, .i32Shl, .i32Add, .i32Load 2 0, .ret] [],
       .localGet 1, .localGet 3, .i32Sub, .call 64]
      (FuncPost (fun st' =>
        ∃ res, st'.stack = [res] ∧
        ∃ A' : ArenaValid st'.mem st'.globals envV lctx,
          C.inv A' ∧ ArenaExt A A' ∧
          memAgreeOn m st'.mem 0x38000000 0x38010000 ∧
          BufPreserved m st'.mem argsPtr n.toNat ∧
          A'.exprValid res ∧
          A'.denoteExpr res = VExpr.instantiateRevClosed args depth.toNat (.bvar idx.toNat))) := by
  rintro _ rfl; unfold FuncPost
  apply wp_localGet; apply wp_localGet; apply wp_i32LtU
  by_cases hLtD : idx < depth
  · have hLtN : idx.toNat < depth.toNat := by rwa [UInt32.lt_iff_toNat_lt] at hLtD
    apply wp_ifElse_true (by simp [initLocals, hLtD, Wasm.boolToU32])
    apply wp_localGet; apply wp_ret
    exact ⟨Or.inr rfl, e, rfl, A, hInv, ArenaExt.refl A, fun _ _ _ => rfl, fun _ _ _ => rfl,
           heV, by simp [heDen, VExpr.instantiateRevClosed, hLtN]⟩
  · have hGeD : depth.toNat ≤ idx.toNat := by
      rw [UInt32.lt_iff_toNat_lt] at hLtD; omega
    have hRelNat : (idx - depth).toNat = idx.toNat - depth.toNat := u32_sub_toNat hGeD
    apply wp_ifElse_false (by simp [initLocals, hLtD, Wasm.boolToU32])
    apply wp_nil; apply wp_localGet; apply wp_localGet; apply wp_i32Sub; apply wp_localSet
    apply wp_localGet; apply wp_localGet; apply wp_i32LtU
    by_cases hLtN : idx - depth < n
    · have hRelLt : idx.toNat - depth.toNat < n.toNat := by
        rw [UInt32.lt_iff_toNat_lt, hRelNat] at hLtN; exact hLtN
      have hIdxRev : (n - 1 - (idx - depth)).toNat = n.toNat - 1 - (idx.toNat - depth.toNat) := by
        have h1 : (1 : UInt32).toNat ≤ n.toNat := by simp only [UInt32.toNat_ofNat]; omega
        have hn1 : (n - 1).toNat = n.toNat - 1 := u32_sub_toNat h1
        have h2 : (idx - depth).toNat ≤ (n - 1).toNat := by rw [hn1, hRelNat]; omega
        rw [u32_sub_toNat h2, hn1, hRelNat]
      have h2 : (2 : UInt32) &&& 31 = 2 := by decide
      have hSh : ((n - 1 - (idx - depth)) <<< 2).toNat = (n.toNat - 1 - (idx.toNat - depth.toNat)) * 4 := by
        rw [UInt32.toNat_shiftLeft, hIdxRev]
        have : (2 : UInt32).toNat % 32 = 2 := by decide
        rw [this, Nat.shiftLeft_eq]; simp only [Nat.pow_succ, Nat.pow_zero]
        have hLt4 : (n.toNat - 1 - (idx.toNat - depth.toNat)) * 4 < 2 ^ 32 := by
          have := hArgs.2.1; omega
        rw [Nat.mod_eq_of_lt hLt4]
      have hAddrN : (argsPtr + ((n - 1 - (idx - depth)) <<< 2)).toNat =
          argsPtr.toNat + (n.toNat - 1 - (idx.toNat - depth.toNat)) * 4 := by
        rw [UInt32.toNat_add, hSh]; have := hArgs.2.1; omega
      have hAddrEq : argsPtr + ((n - 1 - (idx - depth)) <<< 2) =
          argsPtr + UInt32.ofNat ((n.toNat - 1 - (idx.toNat - depth.toNat)) * 4) := by
        apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        change (argsPtr + ((n - 1 - (idx - depth)) <<< 2)).toNat =
               (argsPtr + UInt32.ofNat ((n.toNat - 1 - (idx.toNat - depth.toNat)) * 4)).toNat
        have hOf : (UInt32.ofNat ((n.toNat - 1 - (idx.toNat - depth.toNat)) * 4)).toNat =
            (n.toNat - 1 - (idx.toNat - depth.toNat)) * 4 := by
          rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by have := hArgs.2.1; omega)]
        rw [hAddrN, UInt32.toNat_add, hOf]
        have := hArgs.2.1; omega
      apply wp_ifElse_true (by simp [setAt, initLocals, hLtN, Wasm.boolToU32])
      apply wp_localGet; apply wp_localGet; apply wp_i32Const; apply wp_i32Sub; apply wp_localGet
      apply wp_i32Sub; apply wp_i32Const; apply wp_i32Shl; apply wp_i32Add
      apply Wasm.VCG.wp_i32Load_add
      · simp only [setAt, initLocals, h2, show ((2 : Nat) == 5) = false by decide,
          show ((3 : Nat) == 5) = false by decide, show ((5 : Nat) == 5) = true by decide,
          Bool.false_eq_true, ↓reduceIte, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some]
        rw [hAddrN]; have := hArgs.2.1; simp only [UInt32.toNat_ofNat]; omega
      · simp only [setAt, initLocals, h2, show ((2 : Nat) == 5) = false by decide,
          show ((3 : Nat) == 5) = false by decide, show ((5 : Nat) == 5) = true by decide,
          Bool.false_eq_true, ↓reduceIte, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some]
        rw [hAddrN]; have := hArgs.2.2.1; have := A.mem_size; simp only [UInt32.toNat_ofNat]; omega
      apply wp_ret
      have hNotLt : ¬ (idx.toNat < depth.toNat) := by omega
      have hLen : args.length = n.toNat := hArgs.1
      obtain ⟨hv, hd⟩ := hArgs.2.2.2 (n.toNat - 1 - (idx.toNat - depth.toNat)) (by omega)
      refine ⟨Or.inr rfl, _, by simp [setAt, initLocals, h2, hAddrEq], A, hInv, ArenaExt.refl A,
              fun _ _ _ => rfl, fun _ _ _ => rfl, hv, ?_⟩
      simp only [VExpr.instantiateRevClosed, hNotLt, ↓reduceIte, hLen, hRelLt, ↓reduceDIte]
      exact hd
    · have hGeN : n.toNat ≤ idx.toNat - depth.toNat := by
        rw [UInt32.lt_iff_toNat_lt, hRelNat] at hLtN; omega
      have hSubNat : (idx - n).toNat = idx.toNat - n.toNat := u32_sub_toNat (by omega)
      obtain ⟨fSpec, fb, hEnv64, hDec64, hPar64, hRes64, hTr64⟩ := C.mk_bvar_call A (idx - n) hInv
      apply wp_ifElse_false (by simp [setAt, initLocals, hLtN, Wasm.boolToU32])
      apply wp_nil; apply wp_localGet; apply wp_localGet; apply wp_i32Sub
      apply wp_call hEnv64 hDec64 (by rw [hPar64]; rfl) (hTr64 _ (by simp [setAt, initLocals]))
      · intro st1 ⟨res, hstk1, A', hInv', hExt', hSC', hBuf', hresV, hresDen⟩
        refine ⟨[res], by rw [hstk1, hRes64]; rfl, ?_⟩
        apply wp_nil
        have hNotLt : ¬ (idx.toNat < depth.toNat) := by omega
        have hNotRel : ¬ (idx.toNat - depth.toNat < n.toNat) := by omega
        refine ⟨Or.inl rfl, res, rfl, A', hInv', hExt', hSC', hBuf', hresV, ?_⟩
        simp only [VExpr.instantiateRevClosed, hNotLt, ↓reduceIte, hArgs.1, hNotRel, ↓reduceDIte]
        rw [hresDen, hSubNat]

/-- Pure-math helper: `sizeOf` of strict children of `VExpr` constructors. -/
private theorem sizeOf_app_lt (f a : VExpr) :
    sizeOf f < sizeOf (VExpr.app f a) ∧ sizeOf a < sizeOf (VExpr.app f a) := by
  simp only [VExpr.app.sizeOf_spec]; omega

private theorem sizeOf_lam_lt (n ty b bi) :
    sizeOf ty < sizeOf (VExpr.lam n ty b bi) ∧ sizeOf b < sizeOf (VExpr.lam n ty b bi) := by
  simp only [VExpr.lam.sizeOf_spec]; omega

private theorem sizeOf_forall_lt (n ty b bi) :
    sizeOf ty < sizeOf (VExpr.forallE n ty b bi) ∧ sizeOf b < sizeOf (VExpr.forallE n ty b bi) := by
  simp only [VExpr.forallE.sizeOf_spec]; omega

private theorem sizeOf_let_lt (n ty v b) :
    sizeOf ty < sizeOf (VExpr.letE n ty v b) ∧
    sizeOf v < sizeOf (VExpr.letE n ty v b) ∧
    sizeOf b < sizeOf (VExpr.letE n ty v b) := by
  simp only [VExpr.letE.sizeOf_spec]; omega

private theorem sizeOf_proj_lt (sn i s) :
    sizeOf s < sizeOf (VExpr.proj sn i s) := by
  simp only [VExpr.proj.sizeOf_spec]; omega

private theorem sizeOf_mdata_lt (e) :
    sizeOf e < sizeOf (VExpr.mdata e) := by
  simp only [VExpr.mdata.sizeOf_spec]; omega

/-- Single-variable instantiation equals 1-element `instantiateRevClosed` when `val` is closed. -/
theorem VExpr.instantiateRevClosed_singleton (val : VExpr) (hClosed : val.looseBVarRange = 0) :
    ∀ (e : VExpr) (depth : Nat),
      VExpr.instantiateRevClosed [val] depth e = VExpr.instantiate1At val depth e
  | .bvar idx, depth => by
    unfold VExpr.instantiateRevClosed VExpr.instantiate1At
    split
    · rfl
    · split
      · rename_i hge hlt
        have heq : idx = depth := by omega
        simp [heq, VExpr.liftBVars_of_lbr_le depth val 0 (by omega)]
      · rename_i hge hlt
        have hgt : idx - depth ≠ 0 := by omega
        simp [hgt]
  | .fvar _, _ | .sort _, _ | .const _ _, _ | .litNat _ _ _, _ | .litStr _, _ => rfl
  | .app f a, depth => by
    simp [VExpr.instantiateRevClosed, VExpr.instantiate1At,
          instantiateRevClosed_singleton val hClosed f depth,
          instantiateRevClosed_singleton val hClosed a depth]
  | .lam n d b bi, depth => by
    simp [VExpr.instantiateRevClosed, VExpr.instantiate1At,
          instantiateRevClosed_singleton val hClosed d depth,
          instantiateRevClosed_singleton val hClosed b (depth + 1)]
  | .forallE n d b bi, depth => by
    simp [VExpr.instantiateRevClosed, VExpr.instantiate1At,
          instantiateRevClosed_singleton val hClosed d depth,
          instantiateRevClosed_singleton val hClosed b (depth + 1)]
  | .letE n ty v b, depth => by
    simp [VExpr.instantiateRevClosed, VExpr.instantiate1At,
          instantiateRevClosed_singleton val hClosed ty depth,
          instantiateRevClosed_singleton val hClosed v depth,
          instantiateRevClosed_singleton val hClosed b (depth + 1)]
  | .proj s i inner, depth => by
    simp [VExpr.instantiateRevClosed, VExpr.instantiate1At,
          instantiateRevClosed_singleton val hClosed inner depth]
  | .mdata inner, depth => by
    simp [VExpr.instantiateRevClosed, VExpr.instantiate1At,
          instantiateRevClosed_singleton val hClosed inner depth]

/-! ### Shared Inline L2 Subst Cache & Expr-Offset Helpers (reused by `spec_131`, `spec_135`, `spec_89`) -/

/-- Inline L2 Subst Cache slot index used by `spec_131`, `spec_135`, and `spec_89` (with `depth = 0`). -/
def r2CacheSlot (e depth : UInt32) : Nat :=
  (((e * 2654435761) ^^^ (depth * 2246822507)) >>> 20).toNat

/-- Inline L2 Subst Cache byte address `0x38000000 + slot * 16`. -/
def r2CacheAddr (e depth : UInt32) : UInt32 :=
  (0x38000000 : UInt32) + ((((e * 2654435761) ^^^ (depth * 2246822507)) >>> 20) <<< 4)

private theorem r2CacheAddr_spec (e depth : UInt32) :
    r2CacheSlot e depth < 4096 ∧
    (r2CacheAddr e depth).toNat = 0x38000000 + r2CacheSlot e depth * 16 ∧
    r2CacheAddr e depth = (0x38000000 : UInt32) + UInt32.ofNat (r2CacheSlot e depth * 16) := by
  have h20 : (20 : UInt32).toNat % 32 = 20 := by decide
  have h4 : (4 : UInt32).toNat % 32 = 4 := by decide
  have hSlotLt : r2CacheSlot e depth < 4096 := by
    unfold r2CacheSlot
    rw [UInt32.toNat_shiftRight, h20, Nat.shiftRight_eq_div_pow]
    have := ((e * 2654435761) ^^^ (depth * 2246822507)).toNat_lt
    omega
  have hSh : ((((e * 2654435761) ^^^ (depth * 2246822507)) >>> 20) <<< 4).toNat =
      r2CacheSlot e depth * 16 := by
    rw [UInt32.toNat_shiftLeft, h4, Nat.shiftLeft_eq]
    change (r2CacheSlot e depth * 2 ^ 4) % 2 ^ 32 = r2CacheSlot e depth * 16; omega
  have hBase : (0x38000000 : UInt32).toNat = 0x38000000 := rfl
  have hAddrN : (r2CacheAddr e depth).toNat = 0x38000000 + r2CacheSlot e depth * 16 := by
    unfold r2CacheAddr; rw [UInt32.toNat_add, hBase, hSh]; omega
  have hEq : r2CacheAddr e depth = (0x38000000 : UInt32) + UInt32.ofNat (r2CacheSlot e depth * 16) := by
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (r2CacheAddr e depth).toNat = ((0x38000000 : UInt32) + UInt32.ofNat (r2CacheSlot e depth * 16)).toNat
    rw [hAddrN, UInt32.toNat_add, hBase, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega
  exact ⟨hSlotLt, hAddrN, hEq⟩

private theorem exprShl5_add_spec {e : UInt32} (he : e.toNat < exprMaxEntries)
    (off : UInt32) (hoff : off.toNat ≤ 28) :
    (e <<< 5) + ((109051904 : UInt32) + off) = exprAddr e + off ∧
    (e <<< 5).toNat + ((109051904 : UInt32) + off).toNat < 2 ^ 32 ∧
    (e <<< 5).toNat + ((109051904 : UInt32) + off).toNat + 4 ≤ Kernel.memSizeBytes := by
  have h5 : (5 : UInt32).toNat % 32 = 5 := by decide
  have hSh : (e <<< 5).toNat = e.toNat * 32 := by
    rw [UInt32.toNat_shiftLeft, h5, Nat.shiftLeft_eq]; unfold exprMaxEntries at he; omega
  have hB : (109051904 : UInt32).toNat = 0x06800000 := rfl
  have hOffN : ((109051904 : UInt32) + off).toNat = 0x06800000 + off.toNat := by
    rw [UInt32.toNat_add, hB]; omega
  have hEq : (e <<< 5) + ((109051904 : UInt32) + off) = exprAddr e + off := by
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change ((e <<< 5) + ((109051904 : UInt32) + off)).toNat = (exprAddr e + off).toNat
    rw [UInt32.toNat_add, hSh, hOffN, UInt32.toNat_add, exprAddr_toNat e he]
    unfold exprMaxEntries at he; omega
  refine ⟨hEq, by rw [hSh, hOffN]; unfold exprMaxEntries at he; omega, ?_⟩
  rw [hSh, hOffN]; unfold exprMaxEntries at he; unfold Kernel.memSizeBytes; omega

private theorem exprAddr_off_bnd {m : ByteMem} (hmem : Kernel.memSizeBytes ≤ m.sizeBytes)
    {e : UInt32} (he : e.toNat < exprMaxEntries) (off : UInt32) (hoff : off.toNat ≤ 28) :
    (exprAddr e).toNat + off.toNat < 2 ^ 32 ∧ (exprAddr e).toNat + off.toNat + 4 ≤ m.sizeBytes := by
  have ha := exprAddr_toNat e he
  unfold exprMaxEntries at he; unfold Kernel.memSizeBytes at hmem; omega

set_option maxRecDepth 65536 in
/-- Shared tail lemma for inline L2 Subst Cache write `[e, depth, res, epoch]` + return `res`
    (used by `spec_131` and `spec_135`). -/
private theorem wp_r2_cache_put {env : ModuleEnv} {envV : VEnv} {lctx : VLctx}
    {roBase : UInt32} {roLen : Nat}
    (C : SubstCtorContract env envV lctx roBase roLen)
    (hRoDisj : roBase.toNat + roLen * 4 ≤ 0x38000000 ∨ 0x38010000 ≤ roBase.toNat)
    {m0 m : ByteMem} {g0 g : Nat → UInt32}
    {A0 : ArenaValid m0 g0 envV lctx} {A : ArenaValid m g envV lctx}
    {e depth res epoch : UInt32} {f : VExpr → Nat → VExpr}
    {loc : Nat → UInt32}
    (hl0 : loc 0 = e) (hl3 : loc 3 = depth) (hl4 : loc 4 = epoch)
    (hl15 : loc 15 = res) (hl16 : loc 16 = r2CacheAddr e depth)
    (hInv : C.inv A) (hExt0 : ArenaExt A0 A) (hSC : SubstCacheValid A epoch f)
    (hBuf0 : BufPreserved m0 m roBase roLen)
    (heV : A.exprValid e) (hresV : A.exprValid res)
    (hresDen : A.denoteExpr res = f (A.denoteExpr e) depth.toNat) :
    WasmWP env
      [.localGet 16, .localGet 0, .i32Store 2 0,
       .localGet 16, .localGet 3, .i32Store 2 4,
       .localGet 16, .localGet 15, .i32Store 2 8,
       .localGet 16, .localGet 4, .i32Store 2 12,
       .localGet 15]
      ⟨loc, g, m, []⟩
      (FuncPost (fun st' =>
        ∃ out, st'.stack = [out] ∧
        ∃ A' : ArenaValid st'.mem st'.globals envV lctx,
          C.inv A' ∧ ArenaExt A0 A' ∧ SubstCacheValid A' epoch f ∧
          BufPreserved m0 st'.mem roBase roLen ∧
          A'.exprValid out ∧ A'.denoteExpr out = f (A.denoteExpr e) depth.toNat)) := by
  have hmem := A.mem_size
  have ⟨hSlotLt, hAddrN, hSlotEq⟩ := r2CacheAddr_spec e depth
  unfold FuncPost
  refine wp_four_stores_32 (tail := [.localGet 15]) hl16 hl0 hl3 hl15 hl4
    (by rw [hAddrN]; unfold Kernel.memSizeBytes at hmem; omega)
    (by rw [hAddrN]; omega) (by rw [hAddrN]; unfold Kernel.memSizeBytes at hmem; omega)
    (by rw [hAddrN]; omega) (by rw [hAddrN]; unfold Kernel.memSizeBytes at hmem; omega)
    (by rw [hAddrN]; omega) (by rw [hAddrN]; unfold Kernel.memSizeBytes at hmem; omega) ?_
  intro m1 m2 m3 m4 hm1 hm2 hm3 hm4
  apply wp_localGet; apply wp_nil
  obtain ⟨hsz4, hNotSC, hSlot0, hSlot4, hSlot8, hOther⟩ :=
    four_stores_subst_cache hmem hSlotLt hAddrN hSlotEq hm1 hm2 hm3 hm4
  let A' : ArenaValid m4 g envV lctx := ArenaValid.of_subst_cache_mod A hsz4 hNotSC (fun _ _ => rfl)
  have hInv' : C.inv A' := C.inv_of_subst_cache A A' hInv rfl rfl hNotSC (fun _ _ => rfl)
  have hExtA : ArenaExt A A' := ⟨fun _ h => ⟨h, rfl⟩, rfl, rfl⟩
  have hSC' : SubstCacheValid A' epoch f :=
    SubstCacheValid.of_write hExtA hSC hSlotLt heV hresV hresDen hSlot0 hSlot4 hSlot8 hOther (fun _ _ _ _ h => h)
  have hBuf' : BufPreserved m0 m4 roBase roLen := fun a ha1 ha2 => by
    rw [hNotSC a (by unfold SubstCacheModRegion; rcases hRoDisj with hL | hR <;> omega)]
    exact hBuf0 a ha1 ha2
  exact ⟨Or.inl rfl, res, by simp [hl15], A', hInv', ArenaExt.trans hExt0 hExtA, hSC', hBuf', hresV, hresDen⟩

/-! ### Section 3B: Full Recursive Instantiation (`$r2_inst_rev_closed_rec` 131 & `$r2_inst_rev_closed` 132) -/

/-- Decoded instruction list for `$r2_inst_rev_closed_rec` (func 131). -/
def r2InstRevClosedRecBlock : List Instr :=
  [.localGet 6, .i32Const 4, .i32Eq,
   .ifElse .empty
     [.localGet 5, .i32Load 2 4, .localSet 7,
      .localGet 5, .i32Load 2 8, .localSet 8,
      .localGet 7, .i32Const 5, .i32Shl, .localSet 10,
      .localGet 10, .i32Load 2 109051928, .localGet 3, .i32LeU,
      .ifElse .i32 [.localGet 7]
        [.localGet 10, .i32Load 2 109051904, .i32Eqz,
         .ifElse .i32
           [.localGet 7, .localGet 10, .i32Load 2 109051908, .localGet 1, .localGet 2, .localGet 3, .call 130]
           [.localGet 7, .localGet 1, .localGet 2, .localGet 3, .localGet 4, .call 131]],
      .localSet 11,
      .localGet 8, .i32Const 5, .i32Shl, .localSet 10,
      .localGet 10, .i32Load 2 109051928, .localGet 3, .i32LeU,
      .ifElse .i32 [.localGet 8]
        [.localGet 10, .i32Load 2 109051904, .i32Eqz,
         .ifElse .i32
           [.localGet 8, .localGet 10, .i32Load 2 109051908, .localGet 1, .localGet 2, .localGet 3, .call 130]
           [.localGet 8, .localGet 1, .localGet 2, .localGet 3, .localGet 4, .call 131]],
      .localSet 12,
      .localGet 11, .localGet 7, .i32Eq, .localGet 12, .localGet 8, .i32Eq, .i32And,
      .ifElse .i32 [.localGet 0] [.localGet 11, .localGet 12, .call 70],
      .localSet 15, .br 1] [],
   .localGet 6, .i32Const 5, .i32Eq, .localGet 6, .i32Const 6, .i32Eq, .i32Or,
   .ifElse .empty
     [.localGet 5, .i32Load 2 8, .localSet 8,
      .localGet 5, .i32Load 2 12, .localSet 9,
      .localGet 3, .i32Const 1, .i32Add, .localSet 14,
      .localGet 8, .i32Const 5, .i32Shl, .i32Load 2 109051928, .localGet 3, .i32LeU,
      .ifElse .i32 [.localGet 8] [.localGet 8, .localGet 1, .localGet 2, .localGet 3, .localGet 4, .call 131],
      .localSet 11,
      .localGet 9, .i32Const 5, .i32Shl, .i32Load 2 109051928, .localGet 14, .i32LeU,
      .ifElse .i32 [.localGet 9] [.localGet 9, .localGet 1, .localGet 2, .localGet 14, .localGet 4, .call 131],
      .localSet 12,
      .localGet 11, .localGet 8, .i32Eq, .localGet 12, .localGet 9, .i32Eq, .i32And,
      .ifElse .empty
        [.localGet 0, .localSet 15]
        [.localGet 5, .i32Load 2 4, .localSet 7,
         .localGet 5, .i32Load 2 16, .localSet 10,
         .localGet 6, .i32Const 5, .i32Eq,
         .ifElse .i32
           [.localGet 7, .localGet 11, .localGet 12, .localGet 10, .call 72]
           [.localGet 7, .localGet 11, .localGet 12, .localGet 10, .call 73],
         .localSet 15],
      .br 1] [],
   .localGet 6, .i32Const 7, .i32Eq,
   .ifElse .empty
     [.localGet 5, .i32Load 2 8, .localSet 8,
      .localGet 5, .i32Load 2 12, .localSet 9,
      .localGet 5, .i32Load 2 16, .localSet 10,
      .localGet 8, .localGet 1, .localGet 2, .localGet 3, .localGet 4, .call 131, .localSet 11,
      .localGet 9, .localGet 1, .localGet 2, .localGet 3, .localGet 4, .call 131, .localSet 12,
      .localGet 10, .localGet 1, .localGet 2, .localGet 3, .i32Const 1, .i32Add, .localGet 4, .call 131, .localSet 13,
      .localGet 11, .localGet 8, .i32Eq, .localGet 12, .localGet 9, .i32Eq, .i32And,
      .localGet 13, .localGet 10, .i32Eq, .i32And,
      .ifElse .i32 [.localGet 0] [.localGet 5, .i32Load 2 4, .localGet 11, .localGet 12, .localGet 13, .call 74],
      .localSet 15, .br 1] [],
   .localGet 6, .i32Const 10, .i32Eq,
   .ifElse .empty
     [.localGet 5, .i32Load 2 12, .localSet 9,
      .localGet 9, .localGet 1, .localGet 2, .localGet 3, .localGet 4, .call 131, .localSet 11,
      .localGet 11, .localGet 9, .i32Eq,
      .ifElse .i32 [.localGet 0] [.localGet 5, .i32Load 2 4, .localGet 5, .i32Load 2 8, .localGet 11, .call 78],
      .localSet 15, .br 1] [],
   .localGet 6, .i32Const 11, .i32Eq,
   .ifElse .empty
     [.localGet 5, .i32Load 2 4, .localSet 7,
      .localGet 7, .localGet 1, .localGet 2, .localGet 3, .localGet 4, .call 131, .localSet 11,
      .localGet 11, .localGet 7, .i32Eq,
      .ifElse .i32 [.localGet 0] [.localGet 11, .call 79],
      .localSet 15, .br 1] [],
   .localGet 0, .ret]

def r2InstRevClosedRecInstrs : List Instr :=
  [.i32Const 109051904, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .localSet 5,
   .localGet 5, .i32Load 2 24, .localGet 3, .i32LeU,
   .ifElse .empty [.localGet 0, .ret] [],
   .localGet 5, .i32Load 2 0, .localSet 6,
   .localGet 6, .i32Eqz,
   .ifElse .empty
     [.localGet 0, .localGet 5, .i32Load 2 4, .localGet 1, .localGet 2, .localGet 3, .call 130, .ret] [],
   .i32Const 939524096, .localGet 0, .i32Const 2654435761, .i32Mul,
   .localGet 3, .i32Const 2246822507, .i32Mul, .i32Xor,
   .i32Const 20, .i32ShrU, .i32Const 4, .i32Shl, .i32Add, .localSet 16,
   .localGet 16, .i32Load 2 12, .localGet 4, .i32Eq,
   .localGet 16, .i32Load 2 0, .localGet 0, .i32Eq,
   .localGet 16, .i32Load 2 4, .localGet 3, .i32Eq,
   .i32And, .i32And,
   .ifElse .empty [.localGet 16, .i32Load 2 8, .ret] [],
   .block .empty r2InstRevClosedRecBlock,
   .localGet 16, .localGet 0, .i32Store 2 0,
   .localGet 16, .localGet 3, .i32Store 2 4,
   .localGet 16, .localGet 15, .i32Store 2 8,
   .localGet 16, .localGet 4, .i32Store 2 12,
   .localGet 15]

set_option maxRecDepth 8192 in
theorem decode_spec_131 :
    Decode.decodeBody spec_131.rawBytes = some ⟨12, r2InstRevClosedRecInstrs⟩ := rfl

/-- Shared prefix for `$r2_inst_rev_closed_rec`: handles `lbr ≤ depth`, `tag == 0` (`call 130`),
    and inline L2 Subst Cache hit; passes opaque `loc` into the `block` + cache-store tail. -/
private theorem wp_r2_inst_prefix {env : ModuleEnv} {envV : VEnv} {lctx : VLctx}
    {argsPtr n : UInt32} {args : List VExpr}
    (C : SubstCtorContract env envV lctx argsPtr n.toNat)
    (hEnv130 : env 130 = some spec_130)
    {m g} (A : ArenaValid m g envV lctx) (e depth epoch : UInt32)
    (hInv : C.inv A) (hArgs : ArgsValid A argsPtr n.toNat args)
    (hSC : SubstCacheValid A epoch (fun ex d => VExpr.instantiateRevClosed args d ex))
    (heV : A.exprValid e)
    (hRest : ∀ loc : Nat → UInt32,
      loc 0 = e → loc 1 = argsPtr → loc 2 = n → loc 3 = depth → loc 4 = epoch →
      loc 5 = exprAddr e → loc 6 = m.read32 (exprAddr e) → loc 16 = r2CacheAddr e depth →
      m.read32 (exprAddr e) ≠ 0 →
      WasmWP env
        [.block .empty r2InstRevClosedRecBlock,
         .localGet 16, .localGet 0, .i32Store 2 0,
         .localGet 16, .localGet 3, .i32Store 2 4,
         .localGet 16, .localGet 15, .i32Store 2 8,
         .localGet 16, .localGet 4, .i32Store 2 12,
         .localGet 15]
        ⟨loc, g, m, []⟩
        (FuncPost (fun st' =>
          ∃ res, st'.stack = [res] ∧
          ∃ A' : ArenaValid st'.mem st'.globals envV lctx,
            C.inv A' ∧ ArenaExt A A' ∧
            SubstCacheValid A' epoch (fun ex d => VExpr.instantiateRevClosed args d ex) ∧
            BufPreserved m st'.mem argsPtr n.toNat ∧
            A'.exprValid res ∧
            A'.denoteExpr res = VExpr.instantiateRevClosed args depth.toNat (A.denoteExpr e)))) :
    WasmWP env r2InstRevClosedRecInstrs ⟨initLocals [e, argsPtr, n, depth, epoch], g, m, []⟩
      (FuncPost (fun st' =>
        ∃ res, st'.stack = [res] ∧
        ∃ A' : ArenaValid st'.mem st'.globals envV lctx,
          C.inv A' ∧ ArenaExt A A' ∧
          SubstCacheValid A' epoch (fun ex d => VExpr.instantiateRevClosed args d ex) ∧
          BufPreserved m st'.mem argsPtr n.toNat ∧
          A'.exprValid res ∧
          A'.denoteExpr res = VExpr.instantiateRevClosed args depth.toNat (A.denoteExpr e))) := by
  have heLt := A.expr_valid_lt e heV
  have hmem := A.mem_size
  have h5 : (5 : UInt32) &&& 31 = 5 := by decide
  have h20 : (20 : UInt32) &&& 31 = 20 := by decide
  have h4 : (4 : UInt32) &&& 31 = 4 := by decide
  have hEA : (109051904 : UInt32) + (e <<< 5) = exprAddr e := rfl
  have hBnd24 := exprAddr_off_bnd hmem heLt 24 (by decide)
  have hBnd0 := exprAddr_off_bnd hmem heLt 0 (by decide)
  have hBnd4 := exprAddr_off_bnd hmem heLt 4 (by decide)
  unfold r2InstRevClosedRecInstrs FuncPost
  apply wp_i32Const; apply wp_localGet; apply wp_i32Const; apply wp_i32Shl; apply wp_i32Add; apply wp_localSet
  have hLoc5 : setAt (initLocals [e, argsPtr, n, depth, epoch]) 5
      ((109051904 : UInt32) + (initLocals [e, argsPtr, n, depth, epoch] 0 <<< (5 &&& 31))) 5 = exprAddr e := by
    simp [setAt, initLocals, h5, hEA]
  apply wp_localGet
  apply Wasm.VCG.wp_i32Load_add (by rw [hLoc5]; exact hBnd24.1) (by rw [hLoc5]; exact hBnd24.2)
  apply wp_localGet; apply wp_i32LeU
  by_cases hLbr : m.read32 (exprAddr e + 24) ≤ depth
  · apply wp_ifElse_true
    · rw [hLoc5]; simp [setAt, initLocals, hLbr, Wasm.boolToU32]
    apply wp_localGet; apply wp_ret
    have hLbrNat : (A.denoteExpr e).looseBVarRange ≤ depth.toNat := by
      rw [← A.expr_lbr_sound e heV]; exact UInt32.le_iff_toNat_le.mp hLbr
    refine ⟨Or.inr rfl, e, by simp [setAt, initLocals], A, hInv, ArenaExt.refl A, hSC, fun _ _ _ => rfl, heV, ?_⟩
    exact (VExpr.instantiateRevClosed_of_lbr_le args (A.denoteExpr e) depth.toNat hLbrNat).symm
  · apply wp_ifElse_false
    · rw [hLoc5]; simp [setAt, initLocals, hLbr, Wasm.boolToU32]
    apply wp_nil; apply wp_localGet
    apply Wasm.VCG.wp_i32Load_add (by rw [hLoc5]; exact hBnd0.1) (by rw [hLoc5]; exact hBnd0.2)
    apply wp_localSet; apply wp_localGet; apply wp_i32Eqz
    have hLoc5' : setAt (setAt (initLocals [e, argsPtr, n, depth, epoch]) 5
        ((109051904 : UInt32) + (initLocals [e, argsPtr, n, depth, epoch] 0 <<< (5 &&& 31)))) 6
        (m.read32 (setAt (initLocals [e, argsPtr, n, depth, epoch]) 5
          ((109051904 : UInt32) + (initLocals [e, argsPtr, n, depth, epoch] 0 <<< (5 &&& 31))) 5 + 0)) 5 = exprAddr e := by
      simp only [setAt, show ((5 : Nat) == 6) = false by decide, Bool.false_eq_true, ↓reduceIte]; exact hLoc5
    by_cases hTag0 : m.read32 (exprAddr e) = 0
    · apply wp_ifElse_true
      · rw [hLoc5]; simp [setAt, hTag0, Wasm.boolToU32, UInt32.add_zero]
      apply wp_localGet; apply wp_localGet
      apply Wasm.VCG.wp_i32Load_add (by rw [hLoc5']; exact hBnd4.1) (by rw [hLoc5']; exact hBnd4.2)
      apply wp_localGet; apply wp_localGet; apply wp_localGet
      have hDenBv : A.denoteExpr e = .bvar (m.read32 (exprAddr e + 4)).toNat := by
        have hns := A.expr_node_spec e heV
        cases hde : A.denoteExpr e <;> simp only [hde] at hns
        · rw [hns.2]
        all_goals simp [hTag0] at hns
      apply wp_call hEnv130 decode_spec_130 rfl
        (r2_subst_bvar_leaf_triple A argsPtr n args C hInv hArgs e (m.read32 (exprAddr e + 4)) depth heV hDenBv
          _ (by rw [hLoc5']; simp [setAt, initLocals]))
      intro st1 ⟨res, hstk1, A', hInv', hExt', hAgreeSC, hBuf', hresV, hresDen⟩
      refine ⟨[res], by rw [hstk1]; rfl, ?_⟩
      apply wp_ret
      have hSC' : SubstCacheValid A' epoch (fun ex d => VExpr.instantiateRevClosed args d ex) :=
        SubstCacheValid.of_disjoint_ext hExt' hSC hAgreeSC (C.old_valid_of_cache A A' hInv hInv' hExt' epoch)
      exact ⟨Or.inr rfl, res, rfl, A', hInv', hExt', hSC', hBuf', hresV, by rw [hDenBv]; exact hresDen⟩
    · apply wp_ifElse_false
      · rw [hLoc5]; simp [setAt, hTag0, Wasm.boolToU32, UInt32.add_zero]
      apply wp_nil
      apply wp_i32Const; apply wp_localGet; apply wp_i32Const; apply wp_i32Mul
      apply wp_localGet; apply wp_i32Const; apply wp_i32Mul; apply wp_i32Xor
      apply wp_i32Const; apply wp_i32ShrU; apply wp_i32Const; apply wp_i32Shl
      apply wp_i32Add; apply wp_localSet
      have ⟨hSlotLt, hAddrN, hSlotEq⟩ := r2CacheAddr_spec e depth
      have hCBnd : ∀ off : UInt32, off.toNat ≤ 12 →
          (r2CacheAddr e depth).toNat + off.toNat < 2 ^ 32 ∧
          (r2CacheAddr e depth).toNat + off.toNat + 4 ≤ m.sizeBytes := by
        intro off hoff; rw [hAddrN]; unfold Kernel.memSizeBytes at hmem; omega
      have hStep16 : ∀ loc16 : Nat → UInt32,
          loc16 0 = e → loc16 1 = argsPtr → loc16 2 = n → loc16 3 = depth → loc16 4 = epoch →
          loc16 5 = exprAddr e → loc16 6 = m.read32 (exprAddr e) → loc16 16 = r2CacheAddr e depth →
          WasmWP env
            [.localGet 16, .i32Load 2 12, .localGet 4, .i32Eq,
             .localGet 16, .i32Load 2 0, .localGet 0, .i32Eq,
             .localGet 16, .i32Load 2 4, .localGet 3, .i32Eq,
             .i32And, .i32And,
             .ifElse .empty [.localGet 16, .i32Load 2 8, .ret] [],
             .block .empty r2InstRevClosedRecBlock,
             .localGet 16, .localGet 0, .i32Store 2 0,
             .localGet 16, .localGet 3, .i32Store 2 4,
             .localGet 16, .localGet 15, .i32Store 2 8,
             .localGet 16, .localGet 4, .i32Store 2 12,
             .localGet 15]
            ⟨loc16, g, m, []⟩
            (FuncPost (fun st' =>
              ∃ res, st'.stack = [res] ∧
              ∃ A' : ArenaValid st'.mem st'.globals envV lctx,
                C.inv A' ∧ ArenaExt A A' ∧
                SubstCacheValid A' epoch (fun ex d => VExpr.instantiateRevClosed args d ex) ∧
                BufPreserved m st'.mem argsPtr n.toNat ∧
                A'.exprValid res ∧
                A'.denoteExpr res = VExpr.instantiateRevClosed args depth.toNat (A.denoteExpr e))) := by
        intro loc16 h16_0 h16_1 h16_2 h16_3 h16_4 h16_5 h16_6 h16_16
        apply wp_localGet
        apply Wasm.VCG.wp_i32Load_add (by rw [h16_16]; exact (hCBnd 12 (by decide)).1) (by rw [h16_16]; exact (hCBnd 12 (by decide)).2)
        apply wp_localGet; apply wp_i32Eq
        apply wp_localGet
        apply Wasm.VCG.wp_i32Load_add (by rw [h16_16]; exact (hCBnd 0 (by decide)).1) (by rw [h16_16]; exact (hCBnd 0 (by decide)).2)
        apply wp_localGet; apply wp_i32Eq
        apply wp_localGet
        apply Wasm.VCG.wp_i32Load_add (by rw [h16_16]; exact (hCBnd 4 (by decide)).1) (by rw [h16_16]; exact (hCBnd 4 (by decide)).2)
        apply wp_localGet; apply wp_i32Eq
        apply wp_i32And; apply wp_i32And
        by_cases hHit : ((m.read32 (r2CacheAddr e depth + 12) == epoch) &&
            (m.read32 (r2CacheAddr e depth) == e) &&
            (m.read32 (r2CacheAddr e depth + 4) == depth)) = true
        · simp only [Bool.and_eq_true, beq_iff_eq] at hHit
          obtain ⟨⟨hEpEq, hEEq⟩, hDEq⟩ := hHit
          apply wp_ifElse_true
          · simp [h16_16, h16_0, h16_3, h16_4, hEpEq, hEEq, hDEq, Wasm.boolToU32, UInt32.add_zero]
          apply wp_localGet
          apply Wasm.VCG.wp_i32Load_add (by rw [h16_16]; exact (hCBnd 8 (by decide)).1) (by rw [h16_16]; exact (hCBnd 8 (by decide)).2)
          apply wp_ret
          rw [hSlotEq] at hEpEq hEEq hDEq
          have ⟨hresV, hresDen⟩ := hSC _ hSlotLt hEpEq (by rw [hEEq]; exact heV)
          rw [hEEq, hDEq] at hresDen
          refine ⟨Or.inr rfl, m.read32 (r2CacheAddr e depth + 8), by simp [h16_16], A, hInv, ArenaExt.refl A, hSC,
                  fun _ _ _ => rfl, by simpa [hSlotEq] using hresV, by simpa [hSlotEq] using hresDen⟩
        · have hMiss : ((m.read32 (r2CacheAddr e depth + 12) == epoch) &&
              (m.read32 (r2CacheAddr e depth) == e) &&
              (m.read32 (r2CacheAddr e depth + 4) == depth)) = false :=
            Bool.eq_false_iff.mpr hHit
          apply wp_ifElse_false
          · cases h1 : (m.read32 (r2CacheAddr e depth + 12) == epoch) <;>
            cases h2 : (m.read32 (r2CacheAddr e depth) == e) <;>
            cases h3 : (m.read32 (r2CacheAddr e depth + 4) == depth) <;>
            simp [h16_16, h16_0, h16_3, h16_4, Wasm.boolToU32, UInt32.add_zero, h1, h2, h3] at hMiss ⊢
          apply wp_nil
          exact hRest loc16 h16_0 h16_1 h16_2 h16_3 h16_4 h16_5 h16_6 h16_16 hTag0
      exact hStep16 _
        (by simp [setAt, initLocals]) (by simp [setAt, initLocals])
        (by simp [setAt, initLocals]) (by simp [setAt, initLocals])
        (by simp [setAt, initLocals]) (by simp only [setAt, show ((5 : Nat) == 16) = false by decide, Bool.false_eq_true, ↓reduceIte]; exact hLoc5')
        (by simp [setAt, initLocals, h5, hEA, UInt32.add_zero])
        (by simp [setAt, initLocals, h20, h4, r2CacheAddr])

/-- Shared child fast-path helper for `App` in `$r2_inst_rev_closed_rec`:
    handles `lbr ≤ depth`, `tag == 0` (`call 130`), else `call 131` via IH. -/
private theorem wp_r2_inst_app_child {env : ModuleEnv} {envV : VEnv} {lctx : VLctx}
    {argsPtr n : UInt32} {args : List VExpr}
    (C : SubstCtorContract env envV lctx argsPtr n.toNat)
    (hEnv130 : env 130 = some spec_130) (hEnv131 : env 131 = some spec_131)
    {m g} (A : ArenaValid m g envV lctx)
    {child depth epoch : UInt32} {cIdx : Nat} {loc : Nat → UInt32} {tail : List Instr} {Q}
    (hcIdx : cIdx = 7 ∨ cIdx = 8)
    (hl1 : loc 1 = argsPtr) (hl2 : loc 2 = n) (hl3 : loc 3 = depth) (hl4 : loc 4 = epoch)
    (hlc : loc cIdx = child)
    (hInv : C.inv A) (hArgs : ArgsValid A argsPtr n.toNat args)
    (hSC : SubstCacheValid A epoch (fun ex d => VExpr.instantiateRevClosed args d ex))
    (hcV : A.exprValid child)
    (hRec : WasmTriple env
      (fun st => st = ⟨initLocals [child, argsPtr, n, depth, epoch], g, m, []⟩)
      r2InstRevClosedRecInstrs
      (FuncPost (fun st' =>
        ∃ res, st'.stack = [res] ∧
        ∃ A' : ArenaValid st'.mem st'.globals envV lctx,
          C.inv A' ∧ ArenaExt A A' ∧
          SubstCacheValid A' epoch (fun ex d => VExpr.instantiateRevClosed args d ex) ∧
          BufPreserved m st'.mem argsPtr n.toNat ∧
          A'.exprValid res ∧
          A'.denoteExpr res = VExpr.instantiateRevClosed args depth.toNat (A.denoteExpr child))))
    (hCont : ∀ (res : UInt32) (g' : Nat → UInt32) (m' : ByteMem) (A' : ArenaValid m' g' envV lctx),
      C.inv A' → ArenaExt A A' →
      SubstCacheValid A' epoch (fun ex d => VExpr.instantiateRevClosed args d ex) →
      BufPreserved m m' argsPtr n.toNat →
      A'.exprValid res →
      A'.denoteExpr res = VExpr.instantiateRevClosed args depth.toNat (A.denoteExpr child) →
      WasmWP env tail ⟨setAt loc 10 (child <<< 5), g', m', [res]⟩ Q) :
    WasmWP env
      ([.localGet cIdx, .i32Const 5, .i32Shl, .localSet 10,
        .localGet 10, .i32Load 2 109051928, .localGet 3, .i32LeU,
        .ifElse .i32 [.localGet cIdx]
          [.localGet 10, .i32Load 2 109051904, .i32Eqz,
           .ifElse .i32
             [.localGet cIdx, .localGet 10, .i32Load 2 109051908, .localGet 1, .localGet 2, .localGet 3, .call 130]
             [.localGet cIdx, .localGet 1, .localGet 2, .localGet 3, .localGet 4, .call 131]]] ++ tail)
      ⟨loc, g, m, []⟩ Q := by
  have hcLt := A.expr_valid_lt child hcV
  have hmem := A.mem_size
  have h5 : (5 : UInt32) &&& 31 = 5 := by decide
  have hS24 := exprShl5_add_spec hcLt 24 (by decide)
  have hS0 := exprShl5_add_spec hcLt 0 (by decide)
  have hS4 := exprShl5_add_spec hcLt 4 (by decide)
  have h10ne : cIdx ≠ 10 := by omega
  dsimp only [List.cons_append, List.nil_append]
  apply wp_localGet; apply wp_i32Const; apply wp_i32Shl; apply wp_localSet
  rw [hlc, h5]
  apply wp_localGet
  apply Wasm.VCG.wp_i32Load_add (by simp [setAt]; exact hS24.2.1) (by simp [setAt]; exact Nat.le_trans hS24.2.2 hmem)
  apply wp_localGet; apply wp_i32LeU
  have hRd24 : m.read32 (child <<< 5 + 109051928) = m.read32 (exprAddr child + 24) := congrArg m.read32 hS24.1
  by_cases hLbr : m.read32 (exprAddr child + 24) ≤ depth
  · apply wp_ifElse_true
    · simp [setAt, hl3, hRd24, hLbr, Wasm.boolToU32]
    apply wp_localGet; apply wp_nil
    have hLbrNat : (A.denoteExpr child).looseBVarRange ≤ depth.toNat := by
      rw [← A.expr_lbr_sound child hcV]; exact UInt32.le_iff_toNat_le.mp hLbr
    rw [show setAt loc 10 (child <<< 5) cIdx = child by simp [setAt, h10ne, hlc]]
    exact hCont child g m A hInv (ArenaExt.refl A) hSC (fun _ _ _ => rfl) hcV
      (VExpr.instantiateRevClosed_of_lbr_le args (A.denoteExpr child) depth.toNat hLbrNat).symm
  · apply wp_ifElse_false
    · simp [setAt, hl3, hRd24, hLbr, Wasm.boolToU32]
    apply wp_localGet
    apply Wasm.VCG.wp_i32Load_add (by simp [setAt]; exact hS0.2.1) (by simp [setAt]; exact Nat.le_trans hS0.2.2 hmem)
    apply wp_i32Eqz
    have hRd0 : m.read32 (child <<< 5 + 109051904) = m.read32 (exprAddr child) := by
      simpa using congrArg m.read32 hS0.1
    by_cases hTag0 : m.read32 (exprAddr child) = 0
    · apply wp_ifElse_true
      · simp [setAt, hRd0, hTag0, Wasm.boolToU32]
      apply wp_localGet; apply wp_localGet
      apply Wasm.VCG.wp_i32Load_add (by simp [setAt]; exact hS4.2.1) (by simp [setAt]; exact Nat.le_trans hS4.2.2 hmem)
      apply wp_localGet; apply wp_localGet; apply wp_localGet
      have hRd4 : m.read32 (child <<< 5 + 109051908) = m.read32 (exprAddr child + 4) := congrArg m.read32 hS4.1
      have hDenBv : A.denoteExpr child = .bvar (m.read32 (exprAddr child + 4)).toNat := by
        have hns := A.expr_node_spec child hcV
        cases hde : A.denoteExpr child <;> simp only [hde] at hns
        · rw [hns.2]
        all_goals simp [hTag0] at hns
      apply wp_call hEnv130 decode_spec_130 rfl
        (r2_subst_bvar_leaf_triple A argsPtr n args C hInv hArgs child (m.read32 (exprAddr child + 4)) depth hcV hDenBv
          _ (by simp [setAt, h10ne, hlc, hl1, hl2, hl3, hRd4]))
      intro st1 ⟨res, hstk1, A', hInv', hExt', hAgreeSC, hBuf', hresV, hresDen⟩
      refine ⟨[res], by rw [hstk1]; rfl, ?_⟩
      apply wp_nil; apply wp_nil
      have hSC' : SubstCacheValid A' epoch (fun ex d => VExpr.instantiateRevClosed args d ex) :=
        SubstCacheValid.of_disjoint_ext hExt' hSC hAgreeSC (C.old_valid_of_cache A A' hInv hInv' hExt' epoch)
      exact hCont res st1.globals st1.mem A' hInv' hExt' hSC' hBuf' hresV (by rw [hDenBv]; exact hresDen)
    · apply wp_ifElse_false
      · simp [setAt, hRd0, hTag0, Wasm.boolToU32]
      apply wp_localGet; apply wp_localGet; apply wp_localGet; apply wp_localGet; apply wp_localGet
      apply wp_call hEnv131 decode_spec_131 rfl
        (hRec _ (by simp [setAt, h10ne, hlc, hl1, hl2, hl3, hl4]))
      intro st1 ⟨res, hstk1, A', hInv', hExt', hSC', hBuf', hresV, hresDen⟩
      refine ⟨[res], by rw [hstk1]; rfl, ?_⟩
      apply wp_nil; apply wp_nil
      exact hCont res st1.globals st1.mem A' hInv' hExt' hSC' hBuf' hresV hresDen

/-- Shared child fast-path helper for `Lam` / `ForallE` in `$r2_inst_rev_closed_rec`:
    handles `lbr ≤ depth`, else `call 131` via IH. -/
private theorem wp_r2_inst_binder_child {env : ModuleEnv} {envV : VEnv} {lctx : VLctx}
    {argsPtr n : UInt32} {args : List VExpr}
    (C : SubstCtorContract env envV lctx argsPtr n.toNat)
    (hEnv131 : env 131 = some spec_131)
    {m g} (A : ArenaValid m g envV lctx)
    {child dVal epoch : UInt32} {cIdx dIdx : Nat} {loc : Nat → UInt32} {tail : List Instr} {Q}
    (hl1 : loc 1 = argsPtr) (hl2 : loc 2 = n) (hld : loc dIdx = dVal) (hl4 : loc 4 = epoch)
    (hlc : loc cIdx = child)
    (hInv : C.inv A)
    (hSC : SubstCacheValid A epoch (fun ex d => VExpr.instantiateRevClosed args d ex))
    (hcV : A.exprValid child)
    (hRec : WasmTriple env
      (fun st => st = ⟨initLocals [child, argsPtr, n, dVal, epoch], g, m, []⟩)
      r2InstRevClosedRecInstrs
      (FuncPost (fun st' =>
        ∃ res, st'.stack = [res] ∧
        ∃ A' : ArenaValid st'.mem st'.globals envV lctx,
          C.inv A' ∧ ArenaExt A A' ∧
          SubstCacheValid A' epoch (fun ex d => VExpr.instantiateRevClosed args d ex) ∧
          BufPreserved m st'.mem argsPtr n.toNat ∧
          A'.exprValid res ∧
          A'.denoteExpr res = VExpr.instantiateRevClosed args dVal.toNat (A.denoteExpr child))))
    (hCont : ∀ (res : UInt32) (g' : Nat → UInt32) (m' : ByteMem) (A' : ArenaValid m' g' envV lctx),
      C.inv A' → ArenaExt A A' →
      SubstCacheValid A' epoch (fun ex d => VExpr.instantiateRevClosed args d ex) →
      BufPreserved m m' argsPtr n.toNat →
      A'.exprValid res →
      A'.denoteExpr res = VExpr.instantiateRevClosed args dVal.toNat (A.denoteExpr child) →
      WasmWP env tail ⟨loc, g', m', [res]⟩ Q) :
    WasmWP env
      ([.localGet cIdx, .i32Const 5, .i32Shl, .i32Load 2 109051928, .localGet dIdx, .i32LeU,
        .ifElse .i32 [.localGet cIdx]
          [.localGet cIdx, .localGet 1, .localGet 2, .localGet dIdx, .localGet 4, .call 131]] ++ tail)
      ⟨loc, g, m, []⟩ Q := by
  have hcLt := A.expr_valid_lt child hcV
  have hmem := A.mem_size
  have h5 : (5 : UInt32) &&& 31 = 5 := by decide
  have hS24 := exprShl5_add_spec hcLt 24 (by decide)
  dsimp only [List.cons_append, List.nil_append]
  apply wp_localGet; apply wp_i32Const; apply wp_i32Shl
  rw [hlc, h5]
  apply Wasm.VCG.wp_i32Load_add hS24.2.1 (Nat.le_trans hS24.2.2 hmem)
  apply wp_localGet; apply wp_i32LeU
  have hRd24 : m.read32 (child <<< 5 + 109051928) = m.read32 (exprAddr child + 24) := congrArg m.read32 hS24.1
  by_cases hLbr : m.read32 (exprAddr child + 24) ≤ dVal
  · apply wp_ifElse_true
    · simp [hld, hRd24, hLbr, Wasm.boolToU32]
    apply wp_localGet; apply wp_nil
    have hLbrNat : (A.denoteExpr child).looseBVarRange ≤ dVal.toNat := by
      rw [← A.expr_lbr_sound child hcV]; exact UInt32.le_iff_toNat_le.mp hLbr
    rw [hlc]
    exact hCont child g m A hInv (ArenaExt.refl A) hSC (fun _ _ _ => rfl) hcV
      (VExpr.instantiateRevClosed_of_lbr_le args (A.denoteExpr child) dVal.toNat hLbrNat).symm
  · apply wp_ifElse_false
    · simp [hld, hRd24, hLbr, Wasm.boolToU32]
    apply wp_localGet; apply wp_localGet; apply wp_localGet; apply wp_localGet; apply wp_localGet
    apply wp_call hEnv131 decode_spec_131 rfl
      (hRec _ (by simp [hlc, hl1, hl2, hld, hl4]))
    intro st1 ⟨res, hstk1, A', hInv', hExt', hSC', hBuf', hresV, hresDen⟩
    refine ⟨[res], by rw [hstk1]; rfl, ?_⟩
    apply wp_nil
    exact hCont res st1.globals st1.mem A' hInv' hExt' hSC' hBuf' hresV hresDen

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8192 in
/-- **Flagship E1 Theorem (`$r2_inst_rev_closed_rec` 131 — Full Recursive Substitution)**:
    For ANY open or closed `VExpr` DAG `e` in `ArenaValid`, arbitrary depth `depth`,
    arbitrary closed argument array `args` of length `n`, and valid L2 Subst Cache at `epoch`,
    real compiled `spec_131` bytecode over `ByteMem` monotonically extends `ArenaValid`,
    preserves `SubstCacheValid`, and returns a valid node denoting
    `Spec.VExpr.instantiateRevClosed args depth.toNat (A.denoteExpr e)`. -/
theorem r2_inst_rev_closed_rec_triple
    (env : ModuleEnv) (envV : VEnv) (lctx : VLctx)
    (argsPtr n : UInt32) (args : List VExpr)
    (C : SubstCtorContract env envV lctx argsPtr n.toNat)
    (hEnv130 : env 130 = some spec_130)
    (hEnv131 : env 131 = some spec_131)
    (hRoDisj : argsPtr.toNat + n.toNat * 4 ≤ 0x38000000 ∨ 0x38010000 ≤ argsPtr.toNat)
    (epoch : UInt32) :
    ∀ (bound : Nat) {m g} (A : ArenaValid m g envV lctx) (e depth : UInt32),
      sizeOf (A.denoteExpr e) ≤ bound →
      depth.toNat + sizeOf (A.denoteExpr e) < 2 ^ 32 →
      C.inv A → ArgsValid A argsPtr n.toNat args →
      SubstCacheValid A epoch (fun ex d => VExpr.instantiateRevClosed args d ex) →
      A.exprValid e →
      WasmTriple env
        (fun st => st = ⟨initLocals [e, argsPtr, n, depth, epoch], g, m, []⟩)
        r2InstRevClosedRecInstrs
        (FuncPost (fun st' =>
          ∃ res, st'.stack = [res] ∧
          ∃ A' : ArenaValid st'.mem st'.globals envV lctx,
            C.inv A' ∧ ArenaExt A A' ∧
            SubstCacheValid A' epoch (fun ex d => VExpr.instantiateRevClosed args d ex) ∧
            BufPreserved m st'.mem argsPtr n.toNat ∧
            A'.exprValid res ∧
            A'.denoteExpr res = VExpr.instantiateRevClosed args depth.toNat (A.denoteExpr e)))
  | 0, _, _, A, e, _, hBnd, _, _, _, _, _ => by
    exfalso; cases h : A.denoteExpr e <;> simp [h] at hBnd
  | bound + 1, m, g, A, e, depth, hBnd, hDepthBnd, hInv, hArgs, hSC, heV => by
    have ih := fun {m' g'} => r2_inst_rev_closed_rec_triple env envV lctx argsPtr n args C hEnv130 hEnv131 hRoDisj epoch bound (m := m') (g := g')
    rintro _ rfl
    apply wp_r2_inst_prefix C hEnv130 A e depth epoch hInv hArgs hSC heV
    intro loc hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl16 hTagNe0
    have heLt := A.expr_valid_lt e heV
    have hmem := A.mem_size
    have hns := A.expr_node_spec e heV
    apply wp_block
    unfold r2InstRevClosedRecBlock
    cases hDen : A.denoteExpr e with
    | bvar idx =>
      simp only [hDen] at hns; exact absurd hns.1 hTagNe0
    | fvar _ | sort _ | const _ _ | litNat _ _ _ | litStr _ =>
      simp only [hDen] at hns
      have hTagVal : m.read32 (exprAddr e) = 1 ∨ m.read32 (exprAddr e) = 2 ∨ m.read32 (exprAddr e) = 3 ∨
                     m.read32 (exprAddr e) = 8 ∨ m.read32 (exprAddr e) = 9 := by
        first
        | exact Or.inl hns.1
        | exact Or.inr (Or.inl hns.1)
        | exact Or.inr (Or.inr (Or.inl hns.1))
        | exact Or.inr (Or.inr (Or.inr (Or.inl hns.1)))
        | exact Or.inr (Or.inr (Or.inr (Or.inr hns.1)))
      apply wp_localGet; apply wp_i32Const; apply wp_i32Eq
      apply wp_ifElse_false (by rcases hTagVal with h | h | h | h | h <;> simp [hl6, h, Wasm.boolToU32])
      apply wp_nil; apply wp_localGet; apply wp_i32Const; apply wp_i32Eq
      apply wp_localGet; apply wp_i32Const; apply wp_i32Eq; apply wp_i32Or
      apply wp_ifElse_false (by rcases hTagVal with h | h | h | h | h <;> simp [hl6, h, Wasm.boolToU32])
      apply wp_nil; apply wp_localGet; apply wp_i32Const; apply wp_i32Eq
      apply wp_ifElse_false (by rcases hTagVal with h | h | h | h | h <;> simp [hl6, h, Wasm.boolToU32])
      apply wp_nil; apply wp_localGet; apply wp_i32Const; apply wp_i32Eq
      apply wp_ifElse_false (by rcases hTagVal with h | h | h | h | h <;> simp [hl6, h, Wasm.boolToU32])
      apply wp_nil; apply wp_localGet; apply wp_i32Const; apply wp_i32Eq
      apply wp_ifElse_false (by rcases hTagVal with h | h | h | h | h <;> simp [hl6, h, Wasm.boolToU32])
      apply wp_nil; apply wp_localGet; apply wp_ret
      refine ⟨Or.inr rfl, e, by simp [hl0], A, hInv, ArenaExt.refl A, hSC, fun _ _ _ => rfl, heV, ?_⟩
      simp [VExpr.instantiateRevClosed, hDen]
    | app fnV argV =>
      simp only [hDen] at hns hBnd hDepthBnd
      obtain ⟨hTag4, hfnV, hfnD, hargV, hargD⟩ := hns
      have ⟨hszF, hszA⟩ := sizeOf_app_lt fnV argV
      let fnId := m.read32 (exprAddr e + 4)
      let argId := m.read32 (exprAddr e + 8)
      apply wp_localGet; apply wp_i32Const; apply wp_i32Eq
      apply wp_ifElse_true (by simp [hl6, hTag4, Wasm.boolToU32])
      apply wp_localGet
      apply Wasm.VCG.wp_i32Load_add (by rw [hl5]; exact (exprAddr_off_bnd hmem heLt 4 (by decide)).1)
        (by rw [hl5]; exact (exprAddr_off_bnd hmem heLt 4 (by decide)).2)
      apply wp_localSet; apply wp_localGet
      apply Wasm.VCG.wp_i32Load_add (by simp [setAt, hl5]; exact (exprAddr_off_bnd hmem heLt 8 (by decide)).1)
        (by simp [setAt, hl5]; exact (exprAddr_off_bnd hmem heLt 8 (by decide)).2)
      apply wp_localSet
      -- Child 1: fnId
      apply wp_r2_inst_app_child C hEnv130 hEnv131 A (child := fnId) (depth := depth) (epoch := epoch) (cIdx := 7)
        (Or.inl rfl) (by simp [setAt, hl1]) (by simp [setAt, hl2]) (by simp [setAt, hl3]) (by simp [setAt, hl4])
        (by simp [setAt, hl5, fnId]) hInv hArgs hSC hfnV
        (ih A fnId depth (by rw [hfnD]; omega) (by rw [hfnD]; omega) hInv hArgs hSC hfnV)
      intro fn' g1 m1 A1 hInv1 hExt1 hSC1 hBuf1 hfn'V hfn'D
      have hArgs1 : ArgsValid A1 argsPtr n.toNat args := ArgsValid.of_ext hArgs hExt1 hBuf1
      have ⟨hargV1, hargD1⟩ := hExt1.1 argId hargV
      apply wp_localSet
      -- Child 2: argId
      apply wp_r2_inst_app_child C hEnv130 hEnv131 A1 (child := argId) (depth := depth) (epoch := epoch) (cIdx := 8)
        (Or.inr rfl) (by simp [setAt, hl1]) (by simp [setAt, hl2]) (by simp [setAt, hl3]) (by simp [setAt, hl4])
        (by simp [setAt, hl5, argId]) hInv1 hArgs1 hSC1 hargV1
        (ih A1 argId depth (by rw [hargD1, hargD]; omega) (by rw [hargD1, hargD]; omega) hInv1 hArgs1 hSC1 hargV1)
      intro arg' g2 m2 A2 hInv2 hExt12 hSC2 hBuf12 harg'V harg'D
      have hExt2 : ArenaExt A A2 := ArenaExt.trans hExt1 hExt12
      have hBuf2 : BufPreserved m m2 argsPtr n.toNat := fun a ha1 ha2 => (hBuf1 a ha1 ha2).trans (hBuf12 a ha1 ha2)
      have ⟨heV2, heD2⟩ := hExt2.1 e heV
      have ⟨hfn'V2, hfn'D2⟩ := hExt12.1 fn' hfn'V
      apply wp_localSet; apply wp_localGet; apply wp_localGet; apply wp_i32Eq
      apply wp_localGet; apply wp_localGet; apply wp_i32Eq; apply wp_i32And
      by_cases hUnch : fn' = fnId ∧ arg' = argId
      · obtain ⟨rfl, rfl⟩ := hUnch
        apply wp_ifElse_true (by simp [setAt, hl5, fnId, argId, Wasm.boolToU32])
        apply wp_localGet; apply wp_nil; apply wp_localSet; apply wp_br
        have hDenEq : A2.denoteExpr e = VExpr.instantiateRevClosed args depth.toNat (A2.denoteExpr e) := by
          rw [heD2, hDen, VExpr.instantiateRevClosed]
          have h1 : VExpr.instantiateRevClosed args depth.toNat fnV = fnV := by
            rw [← hfnD, ← hfn'D]; exact (hExt1.1 fnId hfnV).2
          have h2 : VExpr.instantiateRevClosed args depth.toNat argV = argV := by
            rw [← hargD, ← hargD1, ← harg'D]; exact (hExt12.1 argId hargV1).2
          rw [h1, h2]
        dsimp only; rw [← hDen, ← heD2]
        exact wp_r2_cache_put C hRoDisj (A0 := A) (A := A2) (e := e) (depth := depth) (res := e) (epoch := epoch)
          (f := fun ex d => VExpr.instantiateRevClosed args d ex)
          (by simp [setAt, hl0]) (by simp [setAt, hl3]) (by simp [setAt, hl4])
          (by simp [setAt, hl0]) (by simp [setAt, hl16])
          hInv2 hExt2 hSC2 hBuf2 heV2 heV2 hDenEq
      · have hChg : (Wasm.boolToU32 (fn' == fnId) &&& Wasm.boolToU32 (arg' == argId) != 0) = false := by
          by_cases h1 : fn' = fnId <;> by_cases h2 : arg' = argId <;> simp [h1, h2, Wasm.boolToU32] at hUnch ⊢
        apply wp_ifElse_false (by simpa [setAt, hl5, fnId, argId] using hChg)
        apply wp_localGet; apply wp_localGet
        obtain ⟨fSpec, fb, hEnv70, hDec70, hPar70, hRes70, hTr70⟩ := C.mk_app_call A2 fn' arg' hInv2 hfn'V2 harg'V
        apply wp_call hEnv70 hDec70 (by rw [hPar70]; rfl) (hTr70 _ (by simp [setAt]))
        intro st3 ⟨res, hstk3, A3, hInv3, hExt23, hAgreeSC3, hBuf23, hresV, hresDen⟩
        refine ⟨[res], by rw [hstk3, hRes70]; rfl, ?_⟩
        apply wp_nil; apply wp_localSet; apply wp_br
        have hExt3 : ArenaExt A A3 := ArenaExt.trans hExt2 hExt23
        have hSC3 : SubstCacheValid A3 epoch (fun ex d => VExpr.instantiateRevClosed args d ex) :=
          SubstCacheValid.of_disjoint_ext hExt23 hSC2 hAgreeSC3 (C.old_valid_of_cache A2 A3 hInv2 hInv3 hExt23 epoch)
        have hBuf3 : BufPreserved m st3.mem argsPtr n.toNat := fun a ha1 ha2 => (hBuf2 a ha1 ha2).trans (hBuf23 a ha1 ha2)
        have ⟨heV3, heD3⟩ := hExt3.1 e heV
        have hDenEq : A3.denoteExpr res = VExpr.instantiateRevClosed args depth.toNat (A3.denoteExpr e) := by
          rw [hresDen, heD3, hDen, VExpr.instantiateRevClosed, hfn'D2, hfn'D, hfnD, harg'D, hargD1, hargD]
        dsimp only; rw [← hDen, ← heD3]
        exact wp_r2_cache_put C hRoDisj (A0 := A) (A := A3) (e := e) (depth := depth) (res := res) (epoch := epoch)
          (f := fun ex d => VExpr.instantiateRevClosed args d ex)
          (by simp [setAt, hl0]) (by simp [setAt, hl3]) (by simp [setAt, hl4])
          (by simp [setAt]) (by simp [setAt, hl16])
          hInv3 hExt3 hSC3 hBuf3 heV3 hresV hDenEq
    | lam nm tyV bdV bi =>
      simp only [hDen] at hns hBnd hDepthBnd
      obtain ⟨hTag5, hNmEq, htyV, htyD, hbdV, hbdD, hBiEq⟩ := hns
      have ⟨hszT, hszB⟩ := sizeOf_lam_lt nm tyV bdV bi
      let tyId := m.read32 (exprAddr e + 8)
      let bdId := m.read32 (exprAddr e + 12)
      have hD1 : (depth + 1).toNat = depth.toNat + 1 := by
        rw [UInt32.toNat_add]; have : (1 : UInt32).toNat = 1 := rfl; rw [this]; omega
      apply wp_localGet; apply wp_i32Const; apply wp_i32Eq
      apply wp_ifElse_false (by simp [hl6, hTag5, Wasm.boolToU32])
      apply wp_nil; apply wp_localGet; apply wp_i32Const; apply wp_i32Eq
      apply wp_localGet; apply wp_i32Const; apply wp_i32Eq; apply wp_i32Or
      apply wp_ifElse_true (by simp [hl6, hTag5, Wasm.boolToU32])
      apply wp_localGet
      apply Wasm.VCG.wp_i32Load_add (by rw [hl5]; exact (exprAddr_off_bnd hmem heLt 8 (by decide)).1)
        (by rw [hl5]; exact (exprAddr_off_bnd hmem heLt 8 (by decide)).2)
      apply wp_localSet; apply wp_localGet
      apply Wasm.VCG.wp_i32Load_add (by simp [setAt, hl5]; exact (exprAddr_off_bnd hmem heLt 12 (by decide)).1)
        (by simp [setAt, hl5]; exact (exprAddr_off_bnd hmem heLt 12 (by decide)).2)
      apply wp_localSet; apply wp_localGet; apply wp_i32Const; apply wp_i32Add; apply wp_localSet
      apply wp_r2_inst_binder_child C hEnv131 A (child := tyId) (dVal := depth) (epoch := epoch) (cIdx := 8) (dIdx := 3)
        (by simp [setAt, hl1]) (by simp [setAt, hl2]) (by simp [setAt, hl3]) (by simp [setAt, hl4])
        (by simp [setAt, hl5, tyId]) hInv hSC htyV
        (ih A tyId depth (by rw [htyD]; omega) (by rw [htyD]; omega) hInv hArgs hSC htyV)
      intro ty' g1 m1 A1 hInv1 hExt1 hSC1 hBuf1 hty'V hty'D
      have hArgs1 : ArgsValid A1 argsPtr n.toNat args := ArgsValid.of_ext hArgs hExt1 hBuf1
      have ⟨hbdV1, hbdD1⟩ := hExt1.1 bdId hbdV
      apply wp_localSet
      apply wp_r2_inst_binder_child C hEnv131 A1 (child := bdId) (dVal := depth + 1) (epoch := epoch) (cIdx := 9) (dIdx := 14)
        (by simp [setAt, hl1]) (by simp [setAt, hl2]) (by simp [setAt, hl3]) (by simp [setAt, hl4])
        (by simp [setAt, hl5, bdId]) hInv1 hSC1 hbdV1
        (ih A1 bdId (depth + 1) (by rw [hbdD1, hbdD]; omega) (by rw [hD1, hbdD1, hbdD]; omega) hInv1 hArgs1 hSC1 hbdV1)
      intro bd' g2 m2 A2 hInv2 hExt12 hSC2 hBuf12 hbd'V hbd'D
      have hExt2 : ArenaExt A A2 := ArenaExt.trans hExt1 hExt12
      have hBuf2 : BufPreserved m m2 argsPtr n.toNat := fun a ha1 ha2 => (hBuf1 a ha1 ha2).trans (hBuf12 a ha1 ha2)
      have ⟨heV2, heD2⟩ := hExt2.1 e heV
      have ⟨hty'V2, hty'D2⟩ := hExt12.1 ty' hty'V
      apply wp_localSet; apply wp_localGet; apply wp_localGet; apply wp_i32Eq
      apply wp_localGet; apply wp_localGet; apply wp_i32Eq; apply wp_i32And
      by_cases hUnch : ty' = tyId ∧ bd' = bdId
      · obtain ⟨rfl, rfl⟩ := hUnch
        apply wp_ifElse_true (by simp [setAt, hl5, tyId, bdId, Wasm.boolToU32])
        apply wp_localGet; apply wp_localSet; apply wp_nil; apply wp_br
        have hDenEq : A2.denoteExpr e = VExpr.instantiateRevClosed args depth.toNat (A2.denoteExpr e) := by
          rw [heD2, hDen, VExpr.instantiateRevClosed]
          have h1 : VExpr.instantiateRevClosed args depth.toNat tyV = tyV := by
            rw [← htyD, ← hty'D]; exact (hExt1.1 tyId htyV).2
          have h2 : VExpr.instantiateRevClosed args (depth.toNat + 1) bdV = bdV := by
            rw [← hbdD, ← hbdD1, ← hD1, ← hbd'D]; exact (hExt12.1 bdId hbdV1).2
          rw [h1, h2]
        dsimp only; rw [← hDen, ← heD2]
        exact wp_r2_cache_put C hRoDisj (A0 := A) (A := A2) (e := e) (depth := depth) (res := e) (epoch := epoch)
          (f := fun ex d => VExpr.instantiateRevClosed args d ex)
          (by simp [setAt, hl0]) (by simp [setAt, hl3]) (by simp [setAt, hl4])
          (by simp [setAt, hl0]) (by simp [setAt, hl16])
          hInv2 hExt2 hSC2 hBuf2 heV2 heV2 hDenEq
      · have hChg : (Wasm.boolToU32 (ty' == tyId) &&& Wasm.boolToU32 (bd' == bdId) != 0) = false := by
          by_cases h1 : ty' = tyId <;> by_cases h2 : bd' = bdId <;> simp [h1, h2, Wasm.boolToU32] at hUnch ⊢
        apply wp_ifElse_false (by simpa [setAt, hl5, tyId, bdId] using hChg)
        have hns2 := A2.expr_node_spec e heV2; rw [heD2, hDen] at hns2
        have hNm2 : m2.read32 (exprAddr e + 4) = nm := hns2.2.1
        have hBi2 : m2.read32 (exprAddr e + 16) = bi := hns2.2.2.2.2.2.2
        apply wp_localGet
        apply Wasm.VCG.wp_i32Load_add (by simp [setAt, hl5]; exact (exprAddr_off_bnd A2.mem_size heLt 4 (by decide)).1)
          (by simp [setAt, hl5]; exact (exprAddr_off_bnd A2.mem_size heLt 4 (by decide)).2)
        apply wp_localSet; apply wp_localGet
        apply Wasm.VCG.wp_i32Load_add (by simp [setAt, hl5]; exact (exprAddr_off_bnd A2.mem_size heLt 16 (by decide)).1)
          (by simp [setAt, hl5]; exact (exprAddr_off_bnd A2.mem_size heLt 16 (by decide)).2)
        apply wp_localSet; apply wp_localGet; apply wp_i32Const; apply wp_i32Eq
        apply wp_ifElse_true (by simp [setAt, hl6, hTag5, Wasm.boolToU32])
        apply wp_localGet; apply wp_localGet; apply wp_localGet; apply wp_localGet
        obtain ⟨fSpec, fb, hEnv72, hDec72, hPar72, hRes72, hTr72⟩ := C.mk_lam_call A2 nm ty' bd' bi hInv2 hty'V2 hbd'V
        apply wp_call hEnv72 hDec72 (by rw [hPar72]; rfl) (hTr72 _ (by simp [setAt, hl5, hNm2, hBi2]))
        intro st3 ⟨res, hstk3, A3, hInv3, hExt23, hAgreeSC3, hBuf23, hresV, hresDen⟩
        refine ⟨[res], by rw [hstk3, hRes72]; rfl, ?_⟩
        apply wp_nil; apply wp_localSet; apply wp_nil; apply wp_br
        have hExt3 : ArenaExt A A3 := ArenaExt.trans hExt2 hExt23
        have hSC3 : SubstCacheValid A3 epoch (fun ex d => VExpr.instantiateRevClosed args d ex) :=
          SubstCacheValid.of_disjoint_ext hExt23 hSC2 hAgreeSC3 (C.old_valid_of_cache A2 A3 hInv2 hInv3 hExt23 epoch)
        have hBuf3 : BufPreserved m st3.mem argsPtr n.toNat := fun a ha1 ha2 => (hBuf2 a ha1 ha2).trans (hBuf23 a ha1 ha2)
        have ⟨heV3, heD3⟩ := hExt3.1 e heV
        have hDenEq : A3.denoteExpr res = VExpr.instantiateRevClosed args depth.toNat (A3.denoteExpr e) := by
          rw [hresDen, heD3, hDen, VExpr.instantiateRevClosed, hty'D2, hty'D, htyD, hbd'D, hD1, hbdD1, hbdD]
        dsimp only; rw [← hDen, ← heD3]
        exact wp_r2_cache_put C hRoDisj (A0 := A) (A := A3) (e := e) (depth := depth) (res := res) (epoch := epoch)
          (f := fun ex d => VExpr.instantiateRevClosed args d ex)
          (by simp [setAt, hl0]) (by simp [setAt, hl3]) (by simp [setAt, hl4])
          (by simp [setAt]) (by simp [setAt, hl16])
          hInv3 hExt3 hSC3 hBuf3 heV3 hresV hDenEq
    | forallE nm tyV bdV bi =>
      simp only [hDen] at hns hBnd hDepthBnd
      obtain ⟨hTag6, hNmEq, htyV, htyD, hbdV, hbdD, hBiEq⟩ := hns
      have ⟨hszT, hszB⟩ := sizeOf_forall_lt nm tyV bdV bi
      let tyId := m.read32 (exprAddr e + 8)
      let bdId := m.read32 (exprAddr e + 12)
      have hD1 : (depth + 1).toNat = depth.toNat + 1 := by
        rw [UInt32.toNat_add]; have : (1 : UInt32).toNat = 1 := rfl; rw [this]; omega
      apply wp_localGet; apply wp_i32Const; apply wp_i32Eq
      apply wp_ifElse_false (by simp [hl6, hTag6, Wasm.boolToU32])
      apply wp_nil; apply wp_localGet; apply wp_i32Const; apply wp_i32Eq
      apply wp_localGet; apply wp_i32Const; apply wp_i32Eq; apply wp_i32Or
      apply wp_ifElse_true (by simp [hl6, hTag6, Wasm.boolToU32])
      apply wp_localGet
      apply Wasm.VCG.wp_i32Load_add (by rw [hl5]; exact (exprAddr_off_bnd hmem heLt 8 (by decide)).1)
        (by rw [hl5]; exact (exprAddr_off_bnd hmem heLt 8 (by decide)).2)
      apply wp_localSet; apply wp_localGet
      apply Wasm.VCG.wp_i32Load_add (by simp [setAt, hl5]; exact (exprAddr_off_bnd hmem heLt 12 (by decide)).1)
        (by simp [setAt, hl5]; exact (exprAddr_off_bnd hmem heLt 12 (by decide)).2)
      apply wp_localSet; apply wp_localGet; apply wp_i32Const; apply wp_i32Add; apply wp_localSet
      apply wp_r2_inst_binder_child C hEnv131 A (child := tyId) (dVal := depth) (epoch := epoch) (cIdx := 8) (dIdx := 3)
        (by simp [setAt, hl1]) (by simp [setAt, hl2]) (by simp [setAt, hl3]) (by simp [setAt, hl4])
        (by simp [setAt, hl5, tyId]) hInv hSC htyV
        (ih A tyId depth (by rw [htyD]; omega) (by rw [htyD]; omega) hInv hArgs hSC htyV)
      intro ty' g1 m1 A1 hInv1 hExt1 hSC1 hBuf1 hty'V hty'D
      have hArgs1 : ArgsValid A1 argsPtr n.toNat args := ArgsValid.of_ext hArgs hExt1 hBuf1
      have ⟨hbdV1, hbdD1⟩ := hExt1.1 bdId hbdV
      apply wp_localSet
      apply wp_r2_inst_binder_child C hEnv131 A1 (child := bdId) (dVal := depth + 1) (epoch := epoch) (cIdx := 9) (dIdx := 14)
        (by simp [setAt, hl1]) (by simp [setAt, hl2]) (by simp [setAt, hl3]) (by simp [setAt, hl4])
        (by simp [setAt, hl5, bdId]) hInv1 hSC1 hbdV1
        (ih A1 bdId (depth + 1) (by rw [hbdD1, hbdD]; omega) (by rw [hD1, hbdD1, hbdD]; omega) hInv1 hArgs1 hSC1 hbdV1)
      intro bd' g2 m2 A2 hInv2 hExt12 hSC2 hBuf12 hbd'V hbd'D
      have hExt2 : ArenaExt A A2 := ArenaExt.trans hExt1 hExt12
      have hBuf2 : BufPreserved m m2 argsPtr n.toNat := fun a ha1 ha2 => (hBuf1 a ha1 ha2).trans (hBuf12 a ha1 ha2)
      have ⟨heV2, heD2⟩ := hExt2.1 e heV
      have ⟨hty'V2, hty'D2⟩ := hExt12.1 ty' hty'V
      apply wp_localSet; apply wp_localGet; apply wp_localGet; apply wp_i32Eq
      apply wp_localGet; apply wp_localGet; apply wp_i32Eq; apply wp_i32And
      by_cases hUnch : ty' = tyId ∧ bd' = bdId
      · obtain ⟨rfl, rfl⟩ := hUnch
        apply wp_ifElse_true (by simp [setAt, hl5, tyId, bdId, Wasm.boolToU32])
        apply wp_localGet; apply wp_localSet; apply wp_nil; apply wp_br
        have hDenEq : A2.denoteExpr e = VExpr.instantiateRevClosed args depth.toNat (A2.denoteExpr e) := by
          rw [heD2, hDen, VExpr.instantiateRevClosed]
          have h1 : VExpr.instantiateRevClosed args depth.toNat tyV = tyV := by
            rw [← htyD, ← hty'D]; exact (hExt1.1 tyId htyV).2
          have h2 : VExpr.instantiateRevClosed args (depth.toNat + 1) bdV = bdV := by
            rw [← hbdD, ← hbdD1, ← hD1, ← hbd'D]; exact (hExt12.1 bdId hbdV1).2
          rw [h1, h2]
        dsimp only; rw [← hDen, ← heD2]
        exact wp_r2_cache_put C hRoDisj (A0 := A) (A := A2) (e := e) (depth := depth) (res := e) (epoch := epoch)
          (f := fun ex d => VExpr.instantiateRevClosed args d ex)
          (by simp [setAt, hl0]) (by simp [setAt, hl3]) (by simp [setAt, hl4])
          (by simp [setAt, hl0]) (by simp [setAt, hl16])
          hInv2 hExt2 hSC2 hBuf2 heV2 heV2 hDenEq
      · have hChg : (Wasm.boolToU32 (ty' == tyId) &&& Wasm.boolToU32 (bd' == bdId) != 0) = false := by
          by_cases h1 : ty' = tyId <;> by_cases h2 : bd' = bdId <;> simp [h1, h2, Wasm.boolToU32] at hUnch ⊢
        apply wp_ifElse_false (by simpa [setAt, hl5, tyId, bdId] using hChg)
        have hns2 := A2.expr_node_spec e heV2; rw [heD2, hDen] at hns2
        have hNm2 : m2.read32 (exprAddr e + 4) = nm := hns2.2.1
        have hBi2 : m2.read32 (exprAddr e + 16) = bi := hns2.2.2.2.2.2.2
        apply wp_localGet
        apply Wasm.VCG.wp_i32Load_add (by simp [setAt, hl5]; exact (exprAddr_off_bnd A2.mem_size heLt 4 (by decide)).1)
          (by simp [setAt, hl5]; exact (exprAddr_off_bnd A2.mem_size heLt 4 (by decide)).2)
        apply wp_localSet; apply wp_localGet
        apply Wasm.VCG.wp_i32Load_add (by simp [setAt, hl5]; exact (exprAddr_off_bnd A2.mem_size heLt 16 (by decide)).1)
          (by simp [setAt, hl5]; exact (exprAddr_off_bnd A2.mem_size heLt 16 (by decide)).2)
        apply wp_localSet; apply wp_localGet; apply wp_i32Const; apply wp_i32Eq
        apply wp_ifElse_false (by simp [setAt, hl6, hTag6, Wasm.boolToU32])
        apply wp_localGet; apply wp_localGet; apply wp_localGet; apply wp_localGet
        obtain ⟨fSpec, fb, hEnv73, hDec73, hPar73, hRes73, hTr73⟩ := C.mk_forall_call A2 nm ty' bd' bi hInv2 hty'V2 hbd'V
        apply wp_call hEnv73 hDec73 (by rw [hPar73]; rfl) (hTr73 _ (by simp [setAt, hl5, hNm2, hBi2]))
        intro st3 ⟨res, hstk3, A3, hInv3, hExt23, hAgreeSC3, hBuf23, hresV, hresDen⟩
        refine ⟨[res], by rw [hstk3, hRes73]; rfl, ?_⟩
        apply wp_nil; apply wp_localSet; apply wp_nil; apply wp_br
        have hExt3 : ArenaExt A A3 := ArenaExt.trans hExt2 hExt23
        have hSC3 : SubstCacheValid A3 epoch (fun ex d => VExpr.instantiateRevClosed args d ex) :=
          SubstCacheValid.of_disjoint_ext hExt23 hSC2 hAgreeSC3 (C.old_valid_of_cache A2 A3 hInv2 hInv3 hExt23 epoch)
        have hBuf3 : BufPreserved m st3.mem argsPtr n.toNat := fun a ha1 ha2 => (hBuf2 a ha1 ha2).trans (hBuf23 a ha1 ha2)
        have ⟨heV3, heD3⟩ := hExt3.1 e heV
        have hDenEq : A3.denoteExpr res = VExpr.instantiateRevClosed args depth.toNat (A3.denoteExpr e) := by
          rw [hresDen, heD3, hDen, VExpr.instantiateRevClosed, hty'D2, hty'D, htyD, hbd'D, hD1, hbdD1, hbdD]
        dsimp only; rw [← hDen, ← heD3]
        exact wp_r2_cache_put C hRoDisj (A0 := A) (A := A3) (e := e) (depth := depth) (res := res) (epoch := epoch)
          (f := fun ex d => VExpr.instantiateRevClosed args d ex)
          (by simp [setAt, hl0]) (by simp [setAt, hl3]) (by simp [setAt, hl4])
          (by simp [setAt]) (by simp [setAt, hl16])
          hInv3 hExt3 hSC3 hBuf3 heV3 hresV hDenEq
    | letE nm tyV valV bdV =>
      simp only [hDen] at hns hBnd hDepthBnd
      obtain ⟨hTag7, hNmEq, htyV, htyD, hvalV, hvalD, hbdV, hbdD⟩ := hns
      have ⟨hszT, hszV, hszB⟩ := sizeOf_let_lt nm tyV valV bdV
      let tyId := m.read32 (exprAddr e + 8)
      let valId := m.read32 (exprAddr e + 12)
      let bdId := m.read32 (exprAddr e + 16)
      have hD1 : (depth + 1).toNat = depth.toNat + 1 := by
        rw [UInt32.toNat_add]; have : (1 : UInt32).toNat = 1 := rfl; rw [this]; omega
      apply wp_localGet; apply wp_i32Const; apply wp_i32Eq
      apply wp_ifElse_false (by simp [hl6, hTag7, Wasm.boolToU32])
      apply wp_nil; apply wp_localGet; apply wp_i32Const; apply wp_i32Eq
      apply wp_localGet; apply wp_i32Const; apply wp_i32Eq; apply wp_i32Or
      apply wp_ifElse_false (by simp [hl6, hTag7, Wasm.boolToU32])
      apply wp_nil; apply wp_localGet; apply wp_i32Const; apply wp_i32Eq
      apply wp_ifElse_true (by simp [hl6, hTag7, Wasm.boolToU32])
      apply wp_localGet
      apply Wasm.VCG.wp_i32Load_add (by rw [hl5]; exact (exprAddr_off_bnd hmem heLt 8 (by decide)).1)
        (by rw [hl5]; exact (exprAddr_off_bnd hmem heLt 8 (by decide)).2)
      apply wp_localSet; apply wp_localGet
      apply Wasm.VCG.wp_i32Load_add (by simp [setAt, hl5]; exact (exprAddr_off_bnd hmem heLt 12 (by decide)).1)
        (by simp [setAt, hl5]; exact (exprAddr_off_bnd hmem heLt 12 (by decide)).2)
      apply wp_localSet; apply wp_localGet
      apply Wasm.VCG.wp_i32Load_add (by simp [setAt, hl5]; exact (exprAddr_off_bnd hmem heLt 16 (by decide)).1)
        (by simp [setAt, hl5]; exact (exprAddr_off_bnd hmem heLt 16 (by decide)).2)
      apply wp_localSet
      -- Rec 1: tyId
      apply wp_localGet; apply wp_localGet; apply wp_localGet; apply wp_localGet; apply wp_localGet
      apply wp_call hEnv131 decode_spec_131 rfl
        (ih A tyId depth (by rw [htyD]; omega) (by rw [htyD]; omega) hInv hArgs hSC htyV
          _ (by simp [setAt, hl1, hl2, hl3, hl4, hl5, tyId]))
      intro st1 ⟨ty', hstk1, A1, hInv1, hExt1, hSC1, hBuf1, hty'V, hty'D⟩
      refine ⟨[ty'], by rw [hstk1]; rfl, ?_⟩
      have hArgs1 := ArgsValid.of_ext hArgs hExt1 hBuf1
      have ⟨hvalV1, hvalD1⟩ := hExt1.1 valId hvalV
      have ⟨hbdV1, hbdD1⟩ := hExt1.1 bdId hbdV
      apply wp_localSet
      -- Rec 2: valId
      apply wp_localGet; apply wp_localGet; apply wp_localGet; apply wp_localGet; apply wp_localGet
      apply wp_call hEnv131 decode_spec_131 rfl
        (ih A1 valId depth (by rw [hvalD1, hvalD]; omega) (by rw [hvalD1, hvalD]; omega) hInv1 hArgs1 hSC1 hvalV1
          _ (by simp [setAt, hl1, hl2, hl3, hl4, hl5, valId]))
      intro st2 ⟨val', hstk2, A2, hInv2, hExt12, hSC2, hBuf12, hval'V, hval'D⟩
      refine ⟨[val'], by rw [hstk2]; rfl, ?_⟩
      have hExt2 := ArenaExt.trans hExt1 hExt12
      have hBuf2 : BufPreserved m st2.mem argsPtr n.toNat := fun a ha1 ha2 => (hBuf1 a ha1 ha2).trans (hBuf12 a ha1 ha2)
      have hArgs2 := ArgsValid.of_ext hArgs1 hExt12 hBuf12
      have ⟨hbdV2, hbdD2⟩ := hExt12.1 bdId hbdV1
      apply wp_localSet
      -- Rec 3: bdId at depth + 1
      apply wp_localGet; apply wp_localGet; apply wp_localGet; apply wp_localGet; apply wp_i32Const; apply wp_i32Add; apply wp_localGet
      apply wp_call hEnv131 decode_spec_131 rfl
        (ih A2 bdId (depth + 1) (by rw [hbdD2, hbdD1, hbdD]; omega) (by rw [hD1, hbdD2, hbdD1, hbdD]; omega) hInv2 hArgs2 hSC2 hbdV2
          _ (by simp [setAt, hl1, hl2, hl3, hl4, hl5, bdId]))
      intro st3 ⟨bd', hstk3, A3, hInv3, hExt23, hSC3, hBuf23, hbd'V, hbd'D⟩
      refine ⟨[bd'], by rw [hstk3]; rfl, ?_⟩
      have hExt3 := ArenaExt.trans hExt2 hExt23
      have hBuf3 : BufPreserved m st3.mem argsPtr n.toNat := fun a ha1 ha2 => (hBuf2 a ha1 ha2).trans (hBuf23 a ha1 ha2)
      have ⟨heV3, heD3⟩ := hExt3.1 e heV
      have ⟨hty'V3, hty'D3⟩ := (ArenaExt.trans hExt12 hExt23).1 ty' hty'V
      have ⟨hval'V3, hval'D3⟩ := hExt23.1 val' hval'V
      apply wp_localSet; apply wp_localGet; apply wp_localGet; apply wp_i32Eq
      apply wp_localGet; apply wp_localGet; apply wp_i32Eq; apply wp_i32And
      apply wp_localGet; apply wp_localGet; apply wp_i32Eq; apply wp_i32And
      by_cases hUnch : ty' = tyId ∧ val' = valId ∧ bd' = bdId
      · obtain ⟨rfl, rfl, rfl⟩ := hUnch
        apply wp_ifElse_true (by simp [setAt, hl5, tyId, valId, bdId, Wasm.boolToU32])
        apply wp_localGet; apply wp_nil; apply wp_localSet; apply wp_br
        have hDenEq : A3.denoteExpr e = VExpr.instantiateRevClosed args depth.toNat (A3.denoteExpr e) := by
          rw [heD3, hDen, VExpr.instantiateRevClosed]
          have h1 : VExpr.instantiateRevClosed args depth.toNat tyV = tyV := by
            rw [← htyD, ← hty'D]; exact (hExt1.1 tyId htyV).2
          have h2 : VExpr.instantiateRevClosed args depth.toNat valV = valV := by
            rw [← hvalD, ← hvalD1, ← hval'D]; exact (hExt12.1 valId hvalV1).2
          have h3 : VExpr.instantiateRevClosed args (depth.toNat + 1) bdV = bdV := by
            rw [← hbdD, ← hbdD1, ← hbdD2, ← hD1, ← hbd'D]; exact (hExt23.1 bdId hbdV2).2
          rw [h1, h2, h3]
        dsimp only; rw [← hDen, ← heD3]
        exact wp_r2_cache_put C hRoDisj (A0 := A) (A := A3) (e := e) (depth := depth) (res := e) (epoch := epoch)
          (f := fun ex d => VExpr.instantiateRevClosed args d ex)
          (by simp [setAt, hl0]) (by simp [setAt, hl3]) (by simp [setAt, hl4])
          (by simp [setAt, hl0]) (by simp [setAt, hl16])
          hInv3 hExt3 hSC3 hBuf3 heV3 heV3 hDenEq
      · have hChg : (Wasm.boolToU32 (ty' == tyId) &&& Wasm.boolToU32 (val' == valId) &&&
            Wasm.boolToU32 (bd' == bdId) != 0) = false := by
          by_cases h1 : ty' = tyId <;> by_cases h2 : val' = valId <;> by_cases h3 : bd' = bdId <;>
            simp [h1, h2, h3, Wasm.boolToU32] at hUnch ⊢
        apply wp_ifElse_false (by simpa [setAt, hl5, tyId, valId, bdId] using hChg)
        have hns3 := A3.expr_node_spec e heV3; rw [heD3, hDen] at hns3
        have hNm3 : st3.mem.read32 (exprAddr e + 4) = nm := hns3.2.1
        apply wp_localGet
        apply Wasm.VCG.wp_i32Load_add (by simp [setAt, hl5]; exact (exprAddr_off_bnd A3.mem_size heLt 4 (by decide)).1)
          (by simp [setAt, hl5]; exact (exprAddr_off_bnd A3.mem_size heLt 4 (by decide)).2)
        apply wp_localGet; apply wp_localGet; apply wp_localGet
        obtain ⟨fSpec, fb, hEnv74, hDec74, hPar74, hRes74, hTr74⟩ := C.mk_let_call A3 nm ty' val' bd' hInv3 hty'V3 hval'V3 hbd'V
        apply wp_call hEnv74 hDec74 (by rw [hPar74]; rfl) (hTr74 _ (by simp [setAt, hl5, hNm3]))
        intro st4 ⟨res, hstk4, A4, hInv4, hExt34, hAgreeSC4, hBuf34, hresV, hresDen⟩
        refine ⟨[res], by rw [hstk4, hRes74]; rfl, ?_⟩
        apply wp_nil; apply wp_localSet; apply wp_br
        have hExt4 := ArenaExt.trans hExt3 hExt34
        have hSC4 : SubstCacheValid A4 epoch (fun ex d => VExpr.instantiateRevClosed args d ex) :=
          SubstCacheValid.of_disjoint_ext hExt34 hSC3 hAgreeSC4 (C.old_valid_of_cache A3 A4 hInv3 hInv4 hExt34 epoch)
        have hBuf4 : BufPreserved m st4.mem argsPtr n.toNat := fun a ha1 ha2 => (hBuf3 a ha1 ha2).trans (hBuf34 a ha1 ha2)
        have ⟨heV4, heD4⟩ := hExt4.1 e heV
        have hDenEq : A4.denoteExpr res = VExpr.instantiateRevClosed args depth.toNat (A4.denoteExpr e) := by
          rw [hresDen, heD4, hDen, VExpr.instantiateRevClosed, hty'D3, hty'D, htyD, hval'D3, hval'D, hvalD1, hvalD,
              hbd'D, hD1, hbdD2, hbdD1, hbdD]
        dsimp only; rw [← hDen, ← heD4]
        exact wp_r2_cache_put C hRoDisj (A0 := A) (A := A4) (e := e) (depth := depth) (res := res) (epoch := epoch)
          (f := fun ex d => VExpr.instantiateRevClosed args d ex)
          (by simp [setAt, hl0]) (by simp [setAt, hl3]) (by simp [setAt, hl4])
          (by simp [setAt]) (by simp [setAt, hl16])
          hInv4 hExt4 hSC4 hBuf4 heV4 hresV hDenEq
    | proj sn idx sV =>
      simp only [hDen] at hns hBnd hDepthBnd
      obtain ⟨hTag10, hSnEq, hIdxEq, hsV, hsD⟩ := hns
      have hszS := sizeOf_proj_lt sn idx sV
      let sId := m.read32 (exprAddr e + 12)
      apply wp_localGet; apply wp_i32Const; apply wp_i32Eq
      apply wp_ifElse_false (by simp [hl6, hTag10, Wasm.boolToU32])
      apply wp_nil; apply wp_localGet; apply wp_i32Const; apply wp_i32Eq
      apply wp_localGet; apply wp_i32Const; apply wp_i32Eq; apply wp_i32Or
      apply wp_ifElse_false (by simp [hl6, hTag10, Wasm.boolToU32])
      apply wp_nil; apply wp_localGet; apply wp_i32Const; apply wp_i32Eq
      apply wp_ifElse_false (by simp [hl6, hTag10, Wasm.boolToU32])
      apply wp_nil; apply wp_localGet; apply wp_i32Const; apply wp_i32Eq
      apply wp_ifElse_true (by simp [hl6, hTag10, Wasm.boolToU32])
      apply wp_localGet
      apply Wasm.VCG.wp_i32Load_add (by rw [hl5]; exact (exprAddr_off_bnd hmem heLt 12 (by decide)).1)
        (by rw [hl5]; exact (exprAddr_off_bnd hmem heLt 12 (by decide)).2)
      apply wp_localSet; apply wp_localGet; apply wp_localGet; apply wp_localGet; apply wp_localGet; apply wp_localGet
      apply wp_call hEnv131 decode_spec_131 rfl
        (ih A sId depth (by rw [hsD]; omega) (by rw [hsD]; omega) hInv hArgs hSC hsV
          _ (by simp [setAt, hl1, hl2, hl3, hl4, hl5, sId]))
      intro st1 ⟨s', hstk1, A1, hInv1, hExt1, hSC1, hBuf1, hs'V, hs'D⟩
      refine ⟨[s'], by rw [hstk1]; rfl, ?_⟩
      have ⟨heV1, heD1⟩ := hExt1.1 e heV
      apply wp_localSet; apply wp_localGet; apply wp_localGet; apply wp_i32Eq
      by_cases hUnch : s' = sId
      · subst hUnch
        apply wp_ifElse_true (by simp [setAt, hl5, sId, Wasm.boolToU32])
        apply wp_localGet; apply wp_nil; apply wp_localSet; apply wp_br
        have hDenEq : A1.denoteExpr e = VExpr.instantiateRevClosed args depth.toNat (A1.denoteExpr e) := by
          rw [heD1, hDen, VExpr.instantiateRevClosed]
          have h1 : VExpr.instantiateRevClosed args depth.toNat sV = sV := by
            rw [← hsD, ← hs'D]; exact (hExt1.1 sId hsV).2
          rw [h1]
        dsimp only; rw [← hDen, ← heD1]
        exact wp_r2_cache_put C hRoDisj (A0 := A) (A := A1) (e := e) (depth := depth) (res := e) (epoch := epoch)
          (f := fun ex d => VExpr.instantiateRevClosed args d ex)
          (by simp [setAt, hl0]) (by simp [setAt, hl3]) (by simp [setAt, hl4])
          (by simp [setAt, hl0]) (by simp [setAt, hl16])
          hInv1 hExt1 hSC1 hBuf1 heV1 heV1 hDenEq
      · apply wp_ifElse_false (by simp [setAt, hl5, sId, hUnch, Wasm.boolToU32])
        have hns1 := A1.expr_node_spec e heV1; rw [heD1, hDen] at hns1
        have hSn1 : st1.mem.read32 (exprAddr e + 4) = sn := hns1.2.1
        have hIdx1 : st1.mem.read32 (exprAddr e + 8) = idx := hns1.2.2.1
        apply wp_localGet
        apply Wasm.VCG.wp_i32Load_add (by simp [setAt, hl5]; exact (exprAddr_off_bnd A1.mem_size heLt 4 (by decide)).1)
          (by simp [setAt, hl5]; exact (exprAddr_off_bnd A1.mem_size heLt 4 (by decide)).2)
        apply wp_localGet
        apply Wasm.VCG.wp_i32Load_add (by simp [setAt, hl5]; exact (exprAddr_off_bnd A1.mem_size heLt 8 (by decide)).1)
          (by simp [setAt, hl5]; exact (exprAddr_off_bnd A1.mem_size heLt 8 (by decide)).2)
        apply wp_localGet
        obtain ⟨fSpec, fb, hEnv78, hDec78, hPar78, hRes78, hTr78⟩ := C.mk_proj_call A1 sn idx s' hInv1 hs'V
        apply wp_call hEnv78 hDec78 (by rw [hPar78]; rfl) (hTr78 _ (by simp [setAt, hl5, hSn1, hIdx1]))
        intro st2 ⟨res, hstk2, A2, hInv2, hExt12, hAgreeSC2, hBuf12, hresV, hresDen⟩
        refine ⟨[res], by rw [hstk2, hRes78]; rfl, ?_⟩
        apply wp_nil; apply wp_localSet; apply wp_br
        have hExt2 := ArenaExt.trans hExt1 hExt12
        have hSC2 : SubstCacheValid A2 epoch (fun ex d => VExpr.instantiateRevClosed args d ex) :=
          SubstCacheValid.of_disjoint_ext hExt12 hSC1 hAgreeSC2 (C.old_valid_of_cache A1 A2 hInv1 hInv2 hExt12 epoch)
        have hBuf2 : BufPreserved m st2.mem argsPtr n.toNat := fun a ha1 ha2 => (hBuf1 a ha1 ha2).trans (hBuf12 a ha1 ha2)
        have ⟨heV2, heD2⟩ := hExt2.1 e heV
        have hDenEq : A2.denoteExpr res = VExpr.instantiateRevClosed args depth.toNat (A2.denoteExpr e) := by
          rw [hresDen, heD2, hDen, VExpr.instantiateRevClosed, hs'D, hsD]
        dsimp only; rw [← hDen, ← heD2]
        exact wp_r2_cache_put C hRoDisj (A0 := A) (A := A2) (e := e) (depth := depth) (res := res) (epoch := epoch)
          (f := fun ex d => VExpr.instantiateRevClosed args d ex)
          (by simp [setAt, hl0]) (by simp [setAt, hl3]) (by simp [setAt, hl4])
          (by simp [setAt]) (by simp [setAt, hl16])
          hInv2 hExt2 hSC2 hBuf2 heV2 hresV hDenEq
    | mdata innV =>
      simp only [hDen] at hns hBnd hDepthBnd
      obtain ⟨hTag11, hinnV, hinnD⟩ := hns
      have hszI := sizeOf_mdata_lt innV
      let innId := m.read32 (exprAddr e + 4)
      apply wp_localGet; apply wp_i32Const; apply wp_i32Eq
      apply wp_ifElse_false (by simp [hl6, hTag11, Wasm.boolToU32])
      apply wp_nil; apply wp_localGet; apply wp_i32Const; apply wp_i32Eq
      apply wp_localGet; apply wp_i32Const; apply wp_i32Eq; apply wp_i32Or
      apply wp_ifElse_false (by simp [hl6, hTag11, Wasm.boolToU32])
      apply wp_nil; apply wp_localGet; apply wp_i32Const; apply wp_i32Eq
      apply wp_ifElse_false (by simp [hl6, hTag11, Wasm.boolToU32])
      apply wp_nil; apply wp_localGet; apply wp_i32Const; apply wp_i32Eq
      apply wp_ifElse_false (by simp [hl6, hTag11, Wasm.boolToU32])
      apply wp_nil; apply wp_localGet; apply wp_i32Const; apply wp_i32Eq
      apply wp_ifElse_true (by simp [hl6, hTag11, Wasm.boolToU32])
      apply wp_localGet
      apply Wasm.VCG.wp_i32Load_add (by rw [hl5]; exact (exprAddr_off_bnd hmem heLt 4 (by decide)).1)
        (by rw [hl5]; exact (exprAddr_off_bnd hmem heLt 4 (by decide)).2)
      apply wp_localSet; apply wp_localGet; apply wp_localGet; apply wp_localGet; apply wp_localGet; apply wp_localGet
      apply wp_call hEnv131 decode_spec_131 rfl
        (ih A innId depth (by rw [hinnD]; omega) (by rw [hinnD]; omega) hInv hArgs hSC hinnV
          _ (by simp [setAt, hl1, hl2, hl3, hl4, hl5, innId]))
      intro st1 ⟨inn', hstk1, A1, hInv1, hExt1, hSC1, hBuf1, hinn'V, hinn'D⟩
      refine ⟨[inn'], by rw [hstk1]; rfl, ?_⟩
      have ⟨heV1, heD1⟩ := hExt1.1 e heV
      apply wp_localSet; apply wp_localGet; apply wp_localGet; apply wp_i32Eq
      by_cases hUnch : inn' = innId
      · subst hUnch
        apply wp_ifElse_true (by simp [setAt, hl5, innId, Wasm.boolToU32])
        apply wp_localGet; apply wp_nil; apply wp_localSet; apply wp_br
        have hDenEq : A1.denoteExpr e = VExpr.instantiateRevClosed args depth.toNat (A1.denoteExpr e) := by
          rw [heD1, hDen, VExpr.instantiateRevClosed]
          have h1 : VExpr.instantiateRevClosed args depth.toNat innV = innV := by
            rw [← hinnD, ← hinn'D]; exact (hExt1.1 innId hinnV).2
          rw [h1]
        dsimp only; rw [← hDen, ← heD1]
        exact wp_r2_cache_put C hRoDisj (A0 := A) (A := A1) (e := e) (depth := depth) (res := e) (epoch := epoch)
          (f := fun ex d => VExpr.instantiateRevClosed args d ex)
          (by simp [setAt, hl0]) (by simp [setAt, hl3]) (by simp [setAt, hl4])
          (by simp [setAt, hl0]) (by simp [setAt, hl16])
          hInv1 hExt1 hSC1 hBuf1 heV1 heV1 hDenEq
      · apply wp_ifElse_false (by simp [setAt, hl5, innId, hUnch, Wasm.boolToU32])
        apply wp_localGet
        obtain ⟨fSpec, fb, hEnv79, hDec79, hPar79, hRes79, hTr79⟩ := C.mk_mdata_call A1 inn' hInv1 hinn'V
        apply wp_call hEnv79 hDec79 (by rw [hPar79]; rfl) (hTr79 _ (by simp [setAt]))
        intro st2 ⟨res, hstk2, A2, hInv2, hExt12, hAgreeSC2, hBuf12, hresV, hresDen⟩
        refine ⟨[res], by rw [hstk2, hRes79]; rfl, ?_⟩
        apply wp_nil; apply wp_localSet; apply wp_br
        have hExt2 := ArenaExt.trans hExt1 hExt12
        have hSC2 : SubstCacheValid A2 epoch (fun ex d => VExpr.instantiateRevClosed args d ex) :=
          SubstCacheValid.of_disjoint_ext hExt12 hSC1 hAgreeSC2 (C.old_valid_of_cache A1 A2 hInv1 hInv2 hExt12 epoch)
        have hBuf2 : BufPreserved m st2.mem argsPtr n.toNat := fun a ha1 ha2 => (hBuf1 a ha1 ha2).trans (hBuf12 a ha1 ha2)
        have ⟨heV2, heD2⟩ := hExt2.1 e heV
        have hDenEq : A2.denoteExpr res = VExpr.instantiateRevClosed args depth.toNat (A2.denoteExpr e) := by
          rw [hresDen, heD2, hDen, VExpr.instantiateRevClosed, hinn'D, hinnD]
        dsimp only; rw [← hDen, ← heD2]
        exact wp_r2_cache_put C hRoDisj (A0 := A) (A := A2) (e := e) (depth := depth) (res := res) (epoch := epoch)
          (f := fun ex d => VExpr.instantiateRevClosed args d ex)
          (by simp [setAt, hl0]) (by simp [setAt, hl3]) (by simp [setAt, hl4])
          (by simp [setAt]) (by simp [setAt, hl16])
          hInv2 hExt2 hSC2 hBuf2 heV2 hresV hDenEq

end Proofs.SubstRec
