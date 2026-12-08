import Proofs.ArenaAlloc.Common

namespace Proofs.ArenaAlloc

open Wasm Kernel Spec Generated.Vertical Proofs.ByteSteps Proofs.VerticalCore Proofs.VerticalMid

/-- Specification of a newly allocated non-zero Level node `(tag, a, b) ↦ newLvl`. -/
def ValidNewLevel {m g env lctx} (A : ArenaValid m g env lctx)
    (tag a b : UInt32) (newLvl : VLevel) : Prop :=
  (tag = 1 ∧ A.lvlValid a ∧ newLvl = .succ (A.denoteLevel a)) ∨
  (tag = 2 ∧ A.lvlValid a ∧ A.lvlValid b ∧ newLvl = .max (A.denoteLevel a) (A.denoteLevel b)) ∨
  (tag = 3 ∧ A.lvlValid a ∧ A.lvlValid b ∧ newLvl = .imax (A.denoteLevel a) (A.denoteLevel b)) ∨
  (tag = 4 ∧ newLvl = .param a)


def ArenaValid.extendLevel {m m' : ByteMem} {g : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx)
    {id tag a b : UInt32} {newLvl : VLevel}
    (hidEq : id = g 2)
    (hidLt : id.toNat < Kernel.levelMaxEntries)
    (hspec : ValidNewLevel A tag a b newLvl)
    (hsize : m'.sizeBytes = m.sizeBytes)
    -- Disjointness: all arenas outside Level[id], LevelHT, and level_has_param[id] are unchanged
    (hpreLvl  : memAgreeOn m m' 0x2C (levelAddr id).toNat)
    (hpostHt  : memAgreeOn m m' 0x06800000 0x37400000)
    (hpreLp   : memAgreeOn m m' 0x37400000 (0x37400000 + id.toNat))
    (hpostLp  : memAgreeOn m m' (0x37400000 + id.toNat + 1) 0x5C000000)
    (hExprLp  : memAgreeOn m m' 0x62000000 0x62800000)
    -- Const level-lists & Decl lparam-lists do not overlap Level Arena/HT `[0x05000000, 0x06800000)`
    (hconstList : ∀ e, A.exprValid e → ∀ n ls, A.denoteExpr e = .const n ls →
      let b := m.read32 (exprAddr e + 8)
      let c := m.read32 (exprAddr e + 12)
      c.toNat = 0 ∨
        (readU32ListFrom m' b 0 c.toNat = readU32ListFrom m b 0 c.toNat ∧
         ∀ l ∈ readU32ListFrom m b 0 c.toNat, l ≠ id))
    (hdeclList : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat →
      let did := m.read32 (envHtAddr slot)
      did ≠ 0 →
        let daddr := declAddr did
        let off := m.read32 (daddr + 8)
        let len := (m.read32 (daddr + 12)).toNat
        len = 0 ∨ readU32ListFrom m' off 0 len = readU32ListFrom m off 0 len)
    -- Fresh Sort L1 cache entry for `id` (if `id < 256`)
    (hSortL1Fresh : id.toNat < 256 →
      (m.read32 (sortL1Addr id) == 1 || m.read32 (sortL1Addr id) == (g 14 <<< 1)) = false)
    -- Newly written Level[id], level_has_param[id], and LevelHT invariants
    (hNewTag  : m'.read32 (levelAddr id) = tag)
    (hNewA    : m'.read32 (levelAddr id + 4) = a)
    (hNewB    : m'.read32 (levelAddr id + 8) = b)
    (hNewHp   : (m'.read8 ((0x37400000 : UInt32) + id) != 0) = newLvl.hasParam)
    (hNewHt   : ∀ slot : UInt32, slot.toNat ≤ (g 18).toNat →
                  let cur := m'.read32 (lvlHtAddr slot)
                  cur ≠ 0 → A.lvlValid cur ∨ cur = id) :
    ArenaValid m' (setAt g 2 (id + 1)) env lctx := by
  have hidNe0 : id ≠ 0 := by
    intro h0
    have hz := A.lvl_valid_lt 0 A.lvl_zero_valid
    rw [← hidEq, h0] at hz
    simp at hz
  have hNeId : ∀ x : UInt32, A.lvlValid x → x ≠ id := by
    intro x hx heq
    have hlt := A.lvl_valid_lt x hx
    rw [← hidEq, heq] at hlt
    omega
  have hidAddr := levelAddr_toNat id hidLt
  have hg2' : setAt g 2 (id + 1) 2 = id + 1 := by simp [setAt]
  have hgOther : ∀ k : Nat, k ≠ 2 → setAt g 2 (id + 1) k = g k := by
    intro k hne; simp [setAt, beq_false_of_ne hne]
  have hid1 : (id + 1).toNat = id.toNat + 1 := by
    rw [UInt32.toNat_add]; have : (1 : UInt32).toNat = 1 := rfl
    unfold Kernel.levelMaxEntries at hidLt; omega
  have hloExpr : memAgreeOn m m' 0x06800000 0x36000000 :=
    fun x hx1 hx2 => hpostHt x hx1 (by omega)
  have hstatAgree : memAgreeOn m m' 0x2C 0x38 :=
    fun x hx1 hx2 => hpreLvl x hx1 (by omega)
  have hhiLctx : memAgreeOn m m' 0x39000000 0x5C000000 :=
    fun x hx1 hx2 => hpostLp x (by unfold Kernel.levelMaxEntries at hidLt; omega) hx2
  have hexprRead : ∀ e off : UInt32, e.toNat < exprMaxEntries → off.toNat ≤ 28 →
      m'.read32 (exprAddr e + off) = m.read32 (exprAddr e + off) := by
    intro e off he hoff
    have ha := exprAddr_toNat e he
    have hsum : (exprAddr e + off).toNat = 0x06800000 + e.toNat * 32 + off.toNat := by
      rw [UInt32.toNat_add, ha]; unfold exprMaxEntries at he; omega
    exact (read32_eq_of_memAgreeOn hloExpr (by omega) (by unfold exprMaxEntries at he; omega)
      (by unfold exprMaxEntries at he; omega)).symm
  have hdeclRead : ∀ d off : UInt32, d.toNat < declMaxEntries → off.toNat ≤ 28 →
      m'.read32 (declAddr d + off) = m.read32 (declAddr d + off) := by
    intro d off hd hoff
    have ha := declAddr_toNat d hd
    have hsum : (declAddr d + off).toNat = 0x32800000 + d.toNat * 64 + off.toNat := by
      rw [UInt32.toNat_add, ha]; unfold declMaxEntries at hd; omega
    exact (read32_eq_of_memAgreeOn hloExpr (by omega) (by unfold declMaxEntries at hd; omega)
      (by unfold declMaxEntries at hd; omega)).symm
  have henvHtRead : ∀ slot : UInt32, slot.toNat ≤ 0x1FFFFF →
      m'.read32 (envHtAddr slot) = m.read32 (envHtAddr slot) := by
    intro slot hs
    have ha := envHtAddr_toNat slot hs
    exact (read32_eq_of_memAgreeOn hloExpr (by omega) (by omega) (by omega)).symm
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
    have hr : m'.read32 ((0x0200000C : UInt32) + (name <<< 4)) =
        m.read32 ((0x0200000C : UInt32) + (name <<< 4)) :=
      (read32_eq_of_memAgreeOn hpreLvl (by omega) (by omega) (by omega)).symm
    rw [hr]
  exact {
    mem_size := by rw [hsize]; exact A.mem_size
    lvlValid := fun l => A.lvlValid l ∨ l = id
    denoteLevel := fun l => if l = id then newLvl else A.denoteLevel l
    lvl_cnt_bound := by rw [hg2', hid1]; unfold Kernel.levelMaxEntries at *; omega
    lvl_zero_valid := Or.inl A.lvl_zero_valid
    lvl_zero_eq := by
      have hne : (0 : UInt32) ≠ id := hidNe0.symm
      simp [hne, A.lvl_zero_eq]
    lvl_valid_lt := fun l hl => by
      rw [hg2', hid1]
      rcases hl with hl | rfl
      · have := A.lvl_valid_lt l hl; rw [← hidEq] at this; omega
      · omega
    lvl_node_spec := fun l hl => by
      dsimp only
      rcases hl with hl | rfl
      · have hlt : l.toNat < id.toNat := by rw [hidEq]; exact A.lvl_valid_lt l hl
        have hne : l ≠ id := fun h => by subst h; omega
        have hla := levelAddr_toNat l (Nat.lt_trans hlt hidLt)
        have hlRead : ∀ off : UInt32, off.toNat ≤ 8 →
            m'.read32 (levelAddr l + off) = m.read32 (levelAddr l + off) := by
          intro off hoff
          have hsum : (levelAddr l + off).toNat = 0x05000000 + l.toNat * 16 + off.toNat := by
            rw [UInt32.toNat_add, hla]; unfold Kernel.levelMaxEntries at hidLt; omega
          exact (read32_eq_of_memAgreeOn hpreLvl (by omega) (by omega)
            (by unfold Kernel.levelMaxEntries at hidLt; omega)).symm
        have h0 : m'.read32 (levelAddr l) = m.read32 (levelAddr l) := by simpa using hlRead 0 (by decide)
        have h4 := hlRead 4 (by decide)
        have h8 := hlRead 8 (by decide)
        simp only [hne, ↓reduceIte, h0, h4, h8]
        have hspecOld := A.lvl_node_spec l hl
        cases hd : A.denoteLevel l <;> simp only [hd] at hspecOld ⊢
        · exact hspecOld
        · rcases hspecOld with ⟨h1, h2, haV, haD⟩
          have haNe : m.read32 (levelAddr l + 4) ≠ id := by
            have := A.lvl_valid_lt _ haV; rw [← hidEq] at this; intro heq; rw [heq] at this; omega
          exact ⟨h1, h2, Or.inl haV, by simp [haNe, haD]⟩
        · rcases hspecOld with ⟨h1, h2, haV, haD, hbV, hbD⟩
          have haNe : m.read32 (levelAddr l + 4) ≠ id := by
            have := A.lvl_valid_lt _ haV; rw [← hidEq] at this; intro heq; rw [heq] at this; omega
          have hbNe : m.read32 (levelAddr l + 8) ≠ id := by
            have := A.lvl_valid_lt _ hbV; rw [← hidEq] at this; intro heq; rw [heq] at this; omega
          exact ⟨h1, h2, Or.inl haV, by simp [haNe, haD], Or.inl hbV, by simp [hbNe, hbD]⟩
        · rcases hspecOld with ⟨h1, h2, haV, haD, hbV, hbD⟩
          have haNe : m.read32 (levelAddr l + 4) ≠ id := by
            have := A.lvl_valid_lt _ haV; rw [← hidEq] at this; intro heq; rw [heq] at this; omega
          have hbNe : m.read32 (levelAddr l + 8) ≠ id := by
            have := A.lvl_valid_lt _ hbV; rw [← hidEq] at this; intro heq; rw [heq] at this; omega
          exact ⟨h1, h2, Or.inl haV, by simp [haNe, haD], Or.inl hbV, by simp [hbNe, hbD]⟩
        · exact hspecOld
      · simp only [↓reduceIte, hNewTag, hNewA, hNewB]
        rcases hspec with ⟨rfl, haV, rfl⟩ | ⟨rfl, haV, hbV, rfl⟩ | ⟨rfl, haV, hbV, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hidNe0, rfl, Or.inl haV, by simp [hNeId _ haV]⟩
        · exact ⟨hidNe0, rfl, Or.inl haV, by simp [hNeId _ haV], Or.inl hbV, by simp [hNeId _ hbV]⟩
        · exact ⟨hidNe0, rfl, Or.inl haV, by simp [hNeId _ haV], Or.inl hbV, by simp [hNeId _ hbV]⟩
        · exact ⟨hidNe0, rfl, rfl⟩
    lvl_has_param := fun l hl => by
      rcases hl with hl | rfl
      · have hlt : l.toNat < id.toNat := by rw [hidEq]; exact A.lvl_valid_lt l hl
        have hne : l ≠ id := fun h => by subst h; omega
        have ha : ((0x37400000 : UInt32) + l).toNat = 0x37400000 + l.toNat := by
          rw [UInt32.toNat_add]
          have hb : (0x37400000 : UInt32).toNat = 0x37400000 := by decide
          rw [hb]; unfold Kernel.levelMaxEntries at hidLt; omega
        have hrb := (hpreLp ((0x37400000 : UInt32) + l) (by omega) (by omega)).symm
        simp only [hne, ↓reduceIte, hrb]
        exact A.lvl_has_param l hl
      · simp only [↓reduceIte]; exact hNewHp
    lvl_ht_mask_le := by rw [hgOther 18 (by decide)]; exact A.lvl_ht_mask_le
    lvl_ht_sound := fun slot hs => by
      rw [hgOther 18 (by decide)] at hs
      exact hNewHt slot hs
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
      have hb := (hExprLp ((0x62000000 : UInt32) + (e >>> 3)) (by omega) (by unfold exprMaxEntries at hlt; omega)).symm
      rw [hb]; exact A.expr_lp_sound e he
    expr_node_spec := fun e he => by
      have hlt := A.expr_valid_lt e he
      have h0 : m'.read32 (exprAddr e) = m.read32 (exprAddr e) := by simpa using hexprRead e 0 hlt (by decide)
      have h4 := hexprRead e 4 hlt (by decide)
      have h8 := hexprRead e 8 hlt (by decide)
      have h12 := hexprRead e 12 hlt (by decide)
      have h16 := hexprRead e 16 hlt (by decide)
      have hspecOld := A.expr_node_spec e he
      cases hd : A.denoteExpr e <;> simp only [hd, h0, h4, h8, h12, h16] at hspecOld ⊢
      case sort lvl =>
        rcases hspecOld with ⟨ht, hlV, hlD⟩
        have hlNe : m.read32 (exprAddr e + 4) ≠ id := by
          have := A.lvl_valid_lt _ hlV; rw [← hidEq] at this; intro heq; rw [heq] at this; omega
        exact ⟨ht, Or.inl hlV, by simp [hlNe, hlD]⟩
      case const n ls =>
        rcases hspecOld with ⟨ht, ha, hlen, h0c | ⟨hblo, hbhi, hmap⟩⟩
        · exact ⟨ht, ha, hlen, Or.inl h0c⟩
        · rcases hconstList e he n ls hd with h0c | ⟨hlistEq, hneAll⟩
          · exact ⟨ht, ha, hlen, Or.inl h0c⟩
          · refine ⟨ht, ha, hlen, Or.inr ⟨hblo, hbhi, ?_⟩⟩
            rw [hlistEq]
            have hmapEq : (readU32ListFrom m (m.read32 (exprAddr e + 8)) 0 (m.read32 (exprAddr e + 12)).toNat).map
                (fun l => if l = id then newLvl else A.denoteLevel l) =
                (readU32ListFrom m (m.read32 (exprAddr e + 8)) 0 (m.read32 (exprAddr e + 12)).toNat).map
                A.denoteLevel := by
              apply List.map_congr_left
              intro l hl
              simp [hneAll l hl]
            rw [hmapEq]; exact hmap
      all_goals exact hspecOld
    sort_l1_sound := fun lvl hl hlv => by
      dsimp only
      have ha := sortL1Addr_toNat lvl hl
      have h0 : m'.read32 (sortL1Addr lvl) = m.read32 (sortL1Addr lvl) :=
        (read32_eq_of_memAgreeOn hloExpr (by omega) (by omega) (by omega)).symm
      have h4 : m'.read32 (sortL1Addr lvl + 4) = m.read32 (sortL1Addr lvl + 4) := by
        have hsum : (sortL1Addr lvl + 4).toNat = 0x35201800 + lvl.toNat * 8 + 4 := by
          rw [UInt32.toNat_add, ha]; have : (4 : UInt32).toNat = 4 := rfl; omega
        exact (read32_eq_of_memAgreeOn hloExpr (by omega) (by omega) (by omega)).symm
      rw [h0, h4, hgOther 14 (by decide)]
      rcases hlv with hlv | rfl
      · have hne : lvl ≠ id := by
          have := A.lvl_valid_lt lvl hlv; rw [← hidEq] at this; intro heq; rw [heq] at this; omega
        simp only [hne, ↓reduceIte]
        exact A.sort_l1_sound lvl hl hlv
      · intro hlive
        have hfalse := hSortL1Fresh hl
        rw [hfalse] at hlive; cases hlive
    lctx_sp_bound := by rw [hgOther 6 (by decide)]; exact A.lctx_sp_bound
    lctx_sound := fun id' hne hle => by
      rw [hgOther 6 (by decide)] at hle
      have hid' : id'.toNat ≤ Kernel.lctxMaxEntries := Nat.le_trans hle A.lctx_sp_bound
      have ha := lctxAddr_toNat id' hid'
      have hr : m'.read32 (lctxAddr id') = m.read32 (lctxAddr id') :=
        (read32_eq_of_memAgreeOn hhiLctx (by omega) (by unfold Kernel.lctxMaxEntries at hid'; omega)
          (by unfold Kernel.lctxMaxEntries at hid'; omega)).symm
      simpa only [hr] using A.lctx_sound id' hne hle
    decl_cnt_bound := by rw [hgOther 5 (by decide)]; exact A.decl_cnt_bound
    env_mask_bound := by rw [hgOther 40 (by decide)]; exact A.env_mask_bound
    env_ht_sound := fun slot hs => by
      rw [hgOther 40 (by decide)] at hs
      have hr := henvHtRead slot (Nat.le_trans hs A.env_mask_bound)
      dsimp only
      intro hne
      rw [hr] at hne ⊢
      obtain ⟨hdlt, d, hfind, hname, hlen, hlp, htv, htd⟩ := A.env_ht_sound slot hs hne
      have hd4 := hdeclRead _ 4 hdlt (by decide)
      have hd8 := hdeclRead _ 8 hdlt (by decide)
      have hd12 := hdeclRead _ 12 hdlt (by decide)
      have hd16 := hdeclRead _ 16 hdlt (by decide)
      refine ⟨hdlt, d, by rw [hd4]; exact hfind, by rw [hd4]; exact hname, by rw [hd12]; exact hlen, ?_,
        by rw [hd16]; exact htv, by rw [hd16]; exact htd⟩
      rcases hlp with h0 | ⟨hblo, hbhi, hlist⟩
      · exact Or.inl h0
      · rcases hdeclList slot hs hne with hlen0 | hlistEq
        · exact Or.inl (by rw [hlen, hlen0])
        · refine Or.inr ⟨by rw [hd8]; exact hblo, by rw [hd8]; exact hbhi, ?_⟩
          rw [hd8, hlen, hlistEq, ← hlen]; exact hlist
    env_ht_complete := fun name hname => by
      rw [hgOther 5 (by decide), hgOther 40 (by decide)]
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
    infer_cache_sound := fun s hs => by
      dsimp only
      have hca : ((0x36000000 : UInt32) + (s <<< 4)).toNat = 0x36000000 + s.toNat * 16 := by
        rw [UInt32.toNat_add, UInt32.toNat_shiftLeft]
        have h4 : (4 : UInt32).toNat % 32 = 4 := by decide
        have hb : (0x36000000 : UInt32).toNat = 0x36000000 := by decide
        rw [h4, hb]; omega
      have hcr : ∀ off : UInt32, off.toNat ≤ 12 →
          m'.read32 ((0x36000000 : UInt32) + (s <<< 4) + off) =
          m.read32 ((0x36000000 : UInt32) + (s <<< 4) + off) := by
        intro off hoff
        have hsum : ((0x36000000 : UInt32) + (s <<< 4) + off).toNat = 0x36000000 + s.toNat * 16 + off.toNat := by
          rw [UInt32.toNat_add, hca]; omega
        exact (read32_eq_of_memAgreeOn hpostHt (by omega) (by omega) (by omega)).symm
      have hc0 : m'.read32 ((0x36000000 : UInt32) + (s <<< 4)) = m.read32 ((0x36000000 : UInt32) + (s <<< 4)) := by
        simpa using hcr 0 (by decide)
      have hc4 := hcr 4 (by decide)
      have hc8 := hcr 8 (by decide)
      have hc12 := hcr 12 (by decide)
      rw [hc0, hc4, hc8, hc12]
      intro heV hep hlk hflag htyNe
      have hg11 : setAt g 2 (id + 1) 11 = g 11 := hgOther 11 (by decide)
      have hg12 : setAt g 2 (id + 1) 12 = g 12 := hgOther 12 (by decide)
      have hg41 : setAt g 2 (id + 1) 41 = g 41 := hgOther 41 (by decide)
      have hep' : cacheEpochValid g (m.read32 ((0x36000000 : UInt32) + (s <<< 4) + 12)) = true := by
        simpa [cacheEpochValid, hg11, hg12] using hep
      have hflag' : toInt32 (m.read32 ((0x36000000 : UInt32) + (s <<< 4) + 8)) ≥ 0 ∨ g 41 ≠ 0 := by
        simpa [hg41] using hflag
      have hlk' : m.read32 ((0x36000000 : UInt32) + (s <<< 4) + 4) =
          r2CtxForKey m g (m.read32 ((0x36000000 : UInt32) + (s <<< 4))) := by
        have hctxEq : r2CtxForKey m' (setAt g 2 (id + 1)) (m.read32 ((0x36000000 : UInt32) + (s <<< 4))) =
            r2CtxForKey m g (m.read32 ((0x36000000 : UInt32) + (s <<< 4))) := by
          have hg6 : setAt g 2 (id + 1) 6 = g 6 := hgOther 6 (by decide)
          have hg7 : setAt g 2 (id + 1) 7 = g 7 := hgOther 7 (by decide)
          have hstep1 : r2CtxForKey m' (setAt g 2 (id + 1)) (m.read32 ((0x36000000 : UInt32) + (s <<< 4))) =
              r2CtxForKey m' g (m.read32 ((0x36000000 : UInt32) + (s <<< 4))) := by
            simp [r2CtxForKey, r2CtxKey, hg6, hg7, hg11]
          rw [hstep1]
          exact r2CtxForKey_eq_of_splitAgree (A.expr_valid_lt _ heV) A.lctx_sp_bound
            hstatAgree hloExpr hhiLctx
        rwa [hctxEq] at hlk
      exact A.infer_cache_sound s hs heV hep' hlk' hflag' htyNe
  }


end Proofs.ArenaAlloc
