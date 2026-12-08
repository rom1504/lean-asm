import Wasm.Hoare
import Wasm.VCG
import Generated.AllKernelBytes
import Proofs.VerticalCore

namespace Proofs.SubstRec

open Wasm Wasm.VCG Wasm.Hoare Spec Generated.All Generated.Vertical Proofs.VerticalCore

/-- Convenience branch rules for `ifElse` (avoiding `wasm_vcg` expanding dead branches). -/
theorem wp_ifElse_true {env bt thenB elseB is locals globals mem} {cond : UInt32} {rest Q}
    (hcond : (cond != 0) = true)
    (ht : WasmWP env thenB ⟨locals, globals, mem, rest⟩ (fun c st1 =>
      match c with
      | .normal => WasmWP env is st1 Q
      | .br 0 => WasmWP env is st1 Q
      | .br (d + 1) => Q (.br d) st1
      | .ret => Q .ret st1)) :
    WasmWP env (.ifElse bt thenB elseB :: is) ⟨locals, globals, mem, cond :: rest⟩ Q :=
  wp_ifElse (fun _ => ht) (fun hf => absurd hcond (by simp [hf]))

theorem wp_ifElse_false {env bt thenB elseB is locals globals mem} {cond : UInt32} {rest Q}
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


/-- Pure ByteMem lemma for 4 consecutive 32-bit stores `[e, depth, res, epoch]` to a
    16-byte L2 Subst Cache slot `addr = 0x38000000 + slot * 16` (`slot < 4096`). -/
theorem four_stores_subst_cache
    {m m1 m2 m3 m4 : ByteMem} {addr e depth res epoch : UInt32} {slot : Nat}
    (_hmem : Kernel.memSizeBytes ≤ m.sizeBytes)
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
theorem wp_four_stores_32 {env : ModuleEnv} {loc : Nat → UInt32} {g : Nat → UInt32} {m : ByteMem}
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

end Proofs.SubstRec
