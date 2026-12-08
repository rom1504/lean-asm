import Proofs.ArenaAlloc.Common

namespace Proofs.ArenaAlloc

open Wasm Kernel Spec Generated.Vertical Proofs.ByteSteps Proofs.VerticalCore Proofs.VerticalMid
open Wasm.Hoare Wasm.VCG Generated.All

def ArenaValid.of_hit_mod {st0 st1 : ByteState} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid st0.mem st0.globals env lctx)
    (hmod : Modifies ExprHitModRegion (fun _ => False) st0 st1) :
    ArenaValid st1.mem st1.globals env lctx := by
  have hgEq : st1.globals = st0.globals := funext (fun i => hmod.2.2 i (fun h => h))
  have hag : memAgreeOn st0.mem st1.mem 0x2C 0x62800000 :=
    memAgreeOn_of_modifies hmod (fun a hlo _ hW => by simp [ExprHitModRegion] at hW; omega)
  have hread32 : ∀ c : UInt32, 0x2C ≤ c.toNat → c.toNat + 4 ≤ 0x62800000 →
      st1.mem.read32 c = st0.mem.read32 c := fun c h1 h2 =>
    (read32_eq_of_memAgreeOn hag h1 h2 (by omega)).symm
  have hread8 : ∀ c : UInt32, 0x2C ≤ c.toNat → c.toNat < 0x62800000 →
      st1.mem.read8 c = st0.mem.read8 c := fun c h1 h2 => (hag c h1 h2).symm
  have hstat : memAgreeOn st0.mem st1.mem 0x2C 0x38 := fun a h1 h2 => hag a h1 (by omega)
  have hexpr : memAgreeOn st0.mem st1.mem 0x06800000 0x36000000 := fun a h1 h2 => hag a (by omega) (by omega)
  have hlctx : memAgreeOn st0.mem st1.mem 0x39000000 0x5C000000 := fun a h1 h2 => hag a (by omega) (by omega)
  exact {
    mem_size := by rw [hmod.1]; exact A.mem_size
    lvlValid := A.lvlValid
    denoteLevel := A.denoteLevel
    lvl_cnt_bound := by rw [hgEq]; exact A.lvl_cnt_bound
    lvl_zero_valid := A.lvl_zero_valid
    lvl_zero_eq := A.lvl_zero_eq
    lvl_valid_lt := by rw [hgEq]; exact A.lvl_valid_lt
    lvl_node_spec := fun l hl => by
      have hlt : l.toNat < Kernel.levelMaxEntries := Nat.lt_of_lt_of_le (A.lvl_valid_lt l hl) A.lvl_cnt_bound
      have hla := levelAddr_toNat l hlt
      have h0 := hread32 (levelAddr l) (by omega) (by unfold Kernel.levelMaxEntries at hlt; omega)
      have h4 : st1.mem.read32 (levelAddr l + 4) = st0.mem.read32 (levelAddr l + 4) := by
        have hsum : (levelAddr l + 4).toNat = 0x05000000 + l.toNat * 16 + 4 := by
          rw [UInt32.toNat_add, hla]; have : (4 : UInt32).toNat = 4 := rfl; unfold Kernel.levelMaxEntries at hlt; omega
        exact hread32 _ (by omega) (by unfold Kernel.levelMaxEntries at hlt; omega)
      have h8 : st1.mem.read32 (levelAddr l + 8) = st0.mem.read32 (levelAddr l + 8) := by
        have hsum : (levelAddr l + 8).toNat = 0x05000000 + l.toNat * 16 + 8 := by
          rw [UInt32.toNat_add, hla]; have : (8 : UInt32).toNat = 8 := rfl; unfold Kernel.levelMaxEntries at hlt; omega
        exact hread32 _ (by omega) (by unfold Kernel.levelMaxEntries at hlt; omega)
      simpa only [h0, h4, h8] using A.lvl_node_spec l hl
    lvl_has_param := fun l hl => by
      have hlt : l.toNat < Kernel.levelMaxEntries := Nat.lt_of_lt_of_le (A.lvl_valid_lt l hl) A.lvl_cnt_bound
      have ha : ((0x37400000 : UInt32) + l).toNat = 0x37400000 + l.toNat := by
        rw [UInt32.toNat_add]; have : (0x37400000 : UInt32).toNat = 0x37400000 := by decide
        rw [this]; unfold Kernel.levelMaxEntries at hlt; omega
      rw [hread8 _ (by omega) (by unfold Kernel.levelMaxEntries at hlt; omega)]
      exact A.lvl_has_param l hl
    lvl_ht_mask_le := by rw [hgEq]; exact A.lvl_ht_mask_le
    lvl_ht_sound := fun slot hs => by
      rw [hgEq] at hs
      have hsm := Nat.le_trans hs A.lvl_ht_mask_le
      have ha := lvlHtAddr_toNat slot hsm
      rw [hread32 (lvlHtAddr slot) (by omega) (by omega)]
      exact A.lvl_ht_sound slot hs
    exprValid := A.exprValid
    denoteExpr := A.denoteExpr
    expr_valid_ne0 := A.expr_valid_ne0
    expr_valid_lt := A.expr_valid_lt
    expr_lbr_sound := fun e he => by
      have hlt := A.expr_valid_lt e he
      have hea := exprAddr_toNat e hlt
      have h24 : (exprAddr e + 24).toNat = 0x06800000 + e.toNat * 32 + 24 := by
        rw [UInt32.toNat_add, hea]; have : (24 : UInt32).toNat = 24 := rfl; unfold exprMaxEntries at hlt; omega
      rw [hread32 _ (by omega) (by unfold exprMaxEntries at hlt; omega)]
      exact A.expr_lbr_sound e he
    expr_fvar_sound := fun e he => by
      have hlt := A.expr_valid_lt e he
      have hea := exprAddr_toNat e hlt
      have h28 : (exprAddr e + 28).toNat = 0x06800000 + e.toNat * 32 + 28 := by
        rw [UInt32.toNat_add, hea]; have : (28 : UInt32).toNat = 28 := rfl; unfold exprMaxEntries at hlt; omega
      rw [hread32 _ (by omega) (by unfold exprMaxEntries at hlt; omega)]
      exact A.expr_fvar_sound e he
    expr_lp_sound := fun e he => by
      unfold exprHasLpBit
      have hlt := A.expr_valid_lt e he
      have hsh : (e >>> 3).toNat = e.toNat / 8 := by
        rw [UInt32.toNat_shiftRight]; have : (3 : UInt32).toNat % 32 = 3 := by decide
        rw [this]; simp [Nat.shiftRight_eq_div_pow]
      have ha : ((0x62000000 : UInt32) + (e >>> 3)).toNat = 0x62000000 + e.toNat / 8 := by
        rw [UInt32.toNat_add, hsh]; have : (0x62000000 : UInt32).toNat = 0x62000000 := by decide
        rw [this]; unfold exprMaxEntries at hlt; omega
      rw [hread8 _ (by omega) (by unfold exprMaxEntries at hlt; omega)]
      exact A.expr_lp_sound e he
    expr_node_spec := fun e he => by
      have hlt := A.expr_valid_lt e he
      have hea := exprAddr_toNat e hlt
      have hr : ∀ off : UInt32, off.toNat ≤ 16 → st1.mem.read32 (exprAddr e + off) = st0.mem.read32 (exprAddr e + off) := by
        intro off hoff
        have hsum : (exprAddr e + off).toNat = 0x06800000 + e.toNat * 32 + off.toNat := by
          rw [UInt32.toNat_add, hea]; unfold exprMaxEntries at hlt; omega
        exact hread32 _ (by omega) (by unfold exprMaxEntries at hlt; omega)
      have h0 : st1.mem.read32 (exprAddr e) = st0.mem.read32 (exprAddr e) := by simpa using hr 0 (by decide)
      have h4 := hr 4 (by decide); have h8 := hr 8 (by decide); have h12 := hr 12 (by decide); have h16 := hr 16 (by decide)
      have hspecOld := A.expr_node_spec e he
      cases hd : A.denoteExpr e <;> simp only [hd, h0, h4, h8, h12, h16] at hspecOld ⊢
      case const n ls =>
        rcases hspecOld with ⟨ht, ha, hlen, h0c | ⟨hblo, hbhi, hmap⟩⟩
        · exact ⟨ht, ha, hlen, Or.inl h0c⟩
        · refine ⟨ht, ha, hlen, Or.inr ⟨hblo, hbhi, ?_⟩⟩
          rw [← readU32ListFrom_eq_of_memAgreeOn hag 0 _ hblo (by omega) (by decide)]
          exact hmap
      all_goals exact hspecOld
    sort_l1_sound := fun lvl hl hlv => by
      have ha := sortL1Addr_toNat lvl hl
      have h0 := hread32 (sortL1Addr lvl) (by omega) (by omega)
      have h4 : st1.mem.read32 (sortL1Addr lvl + 4) = st0.mem.read32 (sortL1Addr lvl + 4) := by
        have hsum : (sortL1Addr lvl + 4).toNat = 0x35201800 + lvl.toNat * 8 + 4 := by
          rw [UInt32.toNat_add, ha]; have : (4 : UInt32).toNat = 4 := rfl; omega
        exact hread32 _ (by omega) (by omega)
      dsimp only; rw [h0, h4, hgEq]; exact A.sort_l1_sound lvl hl hlv
    lctx_sp_bound := by rw [hgEq]; exact A.lctx_sp_bound
    lctx_sound := fun id hne hle => by
      rw [hgEq] at hle
      have hid : id.toNat ≤ Kernel.lctxMaxEntries := Nat.le_trans (UInt32.le_iff_toNat_le.mp hle) A.lctx_sp_bound
      have ha := lctxAddr_toNat id hid
      rw [hread32 (lctxAddr id) (by omega) (by unfold Kernel.lctxMaxEntries at hid; omega)]
      exact A.lctx_sound id hne hle
    decl_cnt_bound := by rw [hgEq]; exact A.decl_cnt_bound
    env_mask_bound := by rw [hgEq]; exact A.env_mask_bound
    env_ht_sound := fun slot hs => by
      rw [hgEq] at hs
      have hsm := Nat.le_trans hs A.env_mask_bound
      have ha := envHtAddr_toNat slot hsm
      dsimp only; rw [hread32 (envHtAddr slot) (by omega) (by omega)]
      intro hne
      obtain ⟨hdlt, d, hfind, hname, hlen, hlp, htv, htd⟩ := A.env_ht_sound slot hs hne
      have hda := declAddr_toNat _ hdlt
      have hdr : ∀ off : UInt32, off.toNat ≤ 16 →
          st1.mem.read32 (declAddr (st0.mem.read32 (envHtAddr slot)) + off) =
          st0.mem.read32 (declAddr (st0.mem.read32 (envHtAddr slot)) + off) := by
        intro off hoff
        have hsum : (declAddr (st0.mem.read32 (envHtAddr slot)) + off).toNat =
            0x32800000 + (st0.mem.read32 (envHtAddr slot)).toNat * 64 + off.toNat := by
          rw [UInt32.toNat_add, hda]; unfold declMaxEntries at hdlt; omega
        exact hread32 _ (by omega) (by unfold declMaxEntries at hdlt; omega)
      rw [hdr 4 (by decide), hdr 8 (by decide), hdr 12 (by decide), hdr 16 (by decide)]
      refine ⟨hdlt, d, hfind, hname, hlen, ?_, htv, htd⟩
      rcases hlp with h0 | ⟨hblo, hbhi, hlist⟩
      · exact Or.inl h0
      · refine Or.inr ⟨hblo, hbhi, ?_⟩
        rw [← readU32ListFrom_eq_of_memAgreeOn hag 0 _ hblo (by omega) (by decide)]
        exact hlist
    env_ht_complete := fun name hname => by
      rw [hgEq]
      have hsh : (name <<< 4).toNat = name.toNat * 16 := by
        rw [UInt32.toNat_shiftLeft]
        have h4 : (4 : UInt32).toNat % 32 = 4 := by decide
        rw [h4]; omega
      have hna : ((0x0200000C : UInt32) + (name <<< 4)).toNat = 0x0200000C + name.toNat * 16 := by
        rw [UInt32.toNat_add, hsh]
        have hb : (0x0200000C : UInt32).toNat = 0x0200000C := by decide
        rw [hb]; omega
      have hnh : chkNameHash st1.mem name = chkNameHash st0.mem name := by
        unfold chkNameHash; rw [hread32 _ (by omega) (by omega)]
      have hc := A.env_ht_complete name hname
      refine ⟨hc.1, fun d hfind => ?_⟩
      dsimp only; rw [hnh]
      obtain ⟨k, hkle, hdid, hdn, hprev⟩ := hc.2 d hfind
      have hstartLe : (chkNameHash st0.mem name &&& st0.globals 40).toNat ≤ (st0.globals 40).toNat := by
        rw [UInt32.toNat_and]; exact Nat.and_le_right
      have hprobeLe := probeSlot_le _ _ hstartLe
      have hsr : ∀ t : Nat, st1.mem.read32 (envHtAddr (probeSlot (chkNameHash st0.mem name &&& st0.globals 40) (st0.globals 40) t)) =
          st0.mem.read32 (envHtAddr (probeSlot (chkNameHash st0.mem name &&& st0.globals 40) (st0.globals 40) t)) := by
        intro t
        have hsm := Nat.le_trans (hprobeLe t) A.env_mask_bound
        have ha := envHtAddr_toNat _ hsm
        exact hread32 _ (by omega) (by omega)
      have hdlt := (A.env_ht_sound _ (hprobeLe k) hdid).1
      have hda := declAddr_toNat _ hdlt
      have hd4 : st1.mem.read32 (declAddr (st0.mem.read32 (envHtAddr (probeSlot (chkNameHash st0.mem name &&& st0.globals 40) (st0.globals 40) k))) + 4) =
          st0.mem.read32 (declAddr (st0.mem.read32 (envHtAddr (probeSlot (chkNameHash st0.mem name &&& st0.globals 40) (st0.globals 40) k))) + 4) := by
        have hsum : (declAddr (st0.mem.read32 (envHtAddr (probeSlot (chkNameHash st0.mem name &&& st0.globals 40) (st0.globals 40) k))) + 4).toNat =
            0x32800000 + (st0.mem.read32 (envHtAddr (probeSlot (chkNameHash st0.mem name &&& st0.globals 40) (st0.globals 40) k))).toNat * 64 + 4 := by
          rw [UInt32.toNat_add, hda]; have : (4 : UInt32).toNat = 4 := rfl; unfold declMaxEntries at hdlt; omega
        exact hread32 _ (by omega) (by unfold declMaxEntries at hdlt; omega)
      exact ⟨k, hkle, by rw [hsr]; exact hdid, by rw [hsr, hd4]; exact hdn, fun j hj => by rw [hsr]; exact hprev j hj⟩
    infer_cache_sound := fun s hs => by
      dsimp only
      have hca : ((0x36000000 : UInt32) + (s <<< 4)).toNat = 0x36000000 + s.toNat * 16 := by
        rw [UInt32.toNat_add, UInt32.toNat_shiftLeft]
        have : (4 : UInt32).toNat % 32 = 4 := by decide
        have hb : (0x36000000 : UInt32).toNat = 0x36000000 := by decide
        rw [this, hb]; omega
      have hcr : ∀ off : UInt32, off.toNat ≤ 12 →
          st1.mem.read32 ((0x36000000 : UInt32) + (s <<< 4) + off) =
          st0.mem.read32 ((0x36000000 : UInt32) + (s <<< 4) + off) := by
        intro off hoff
        have hsum : ((0x36000000 : UInt32) + (s <<< 4) + off).toNat = 0x36000000 + s.toNat * 16 + off.toNat := by
          rw [UInt32.toNat_add, hca]; omega
        exact hread32 _ (by omega) (by omega)
      have hc0 : st1.mem.read32 ((0x36000000 : UInt32) + (s <<< 4)) = st0.mem.read32 ((0x36000000 : UInt32) + (s <<< 4)) := by
        simpa using hcr 0 (by decide)
      rw [hc0, hcr 4 (by decide), hcr 8 (by decide), hcr 12 (by decide), hgEq]
      intro heV hep hlk hflag htyNe
      rw [r2CtxForKey_eq_of_splitAgree (A.expr_valid_lt _ heV) A.lctx_sp_bound hstat hexpr hlctx] at hlk
      exact A.infer_cache_sound s hs heV hep hlk hflag htyNe
  }

/--
  **Master Expr Allocation Extension Theorem (`ArenaValid.extendExpr`)**:
  Allocating a fresh expression `id = g 3` (`0 < id < exprMaxEntries`, strictly above all
  existing valid exprs) by modifying only `ExprAllocModRegion id` and updating `g 3 := id + 1`
  preserves `ArenaValid`, extending `exprValid` with `id` and `denoteExpr id = newExpr`
  while keeping all existing levels, expressions, caches, lctx, and env unchanged!
-/
def ArenaValid.extendExpr {m m' : ByteMem} {g : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx)
    {id tag a b c d lbr flags lbr' fmax' : UInt32} {newExpr : VExpr}
    (hidEq : id = g 3)
    (hidNe0 : id ≠ 0)
    (hidLt : id.toNat < exprMaxEntries)
    (hfresh : ∀ e, A.exprValid e → e.toNat < id.toNat)
    (hspec : ValidNewExpr A tag a b c d lbr flags newExpr)
    (hmod : Modifies (ExprAllocModRegion id) (fun i => i = 3)
              ⟨fun _ => 0, g, m, []⟩ ⟨fun _ => 0, setAt g 3 (id + 1), m', []⟩)
    -- Existing Const level-lists & Decl lparam-lists do not overlap `ExprAllocModRegion id`
    (hconstList : ∀ e, A.exprValid e → ∀ n ls, A.denoteExpr e = .const n ls →
      let bOff := m.read32 (exprAddr e + 8)
      let cLen := m.read32 (exprAddr e + 12)
      cLen.toNat = 0 ∨ readU32ListFrom m' bOff 0 cLen.toNat = readU32ListFrom m bOff 0 cLen.toNat)
    (hdeclList : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat →
      let did := m.read32 (envHtAddr slot)
      did ≠ 0 →
        let daddr := declAddr did
        let off := m.read32 (daddr + 8)
        let len := (m.read32 (daddr + 12)).toNat
        len = 0 ∨ readU32ListFrom m' off 0 len = readU32ListFrom m off 0 len)
    -- L1 Sort cache soundness preserved in `m'`
    (hSortL1 : ∀ lvl : UInt32, lvl.toNat < 256 → A.lvlValid lvl →
      let caddr := sortL1Addr lvl
      let cep := m'.read32 caddr
      let res := m'.read32 (caddr + 4)
      (cep == 1 || cep == (g 14 <<< 1)) = true →
      (A.exprValid res ∨ res = id) ∧
      (if res = id then newExpr else A.denoteExpr res) = .sort (A.denoteLevel lvl))
    -- No live InferType cache entry already keys on the freshly allocated `id`
    (hInferFresh : ∀ s : UInt32, s.toNat < 16384 →
      let caddr := (0x36000000 : UInt32) + (s <<< 4)
      cacheEpochValid g (m.read32 (caddr + 12)) = true →
      m.read32 caddr ≠ id)
    -- Newly written Expr[id] words & expr_has_lp bitset invariants
    (hNewTag  : m'.read32 (exprAddr id) = tag)
    (hNewA    : m'.read32 (exprAddr id + 4) = a)
    (hNewB    : m'.read32 (exprAddr id + 8) = b)
    (hNewC    : m'.read32 (exprAddr id + 12) = c)
    (hNewD    : m'.read32 (exprAddr id + 16) = d)
    (hNewLbr  : m'.read32 (exprAddr id + 24) = lbr')
    (hNewFmax : m'.read32 (exprAddr id + 28) = fmax')
    (hLbrOk   : lbr'.toNat = newExpr.looseBVarRange)
    (hFmaxOk  : ((fmax' &&& 1) != 0) = newExpr.containsFVar)
    (hNewLp   : exprHasLpBit m' id = newExpr.hasLevelParam)
    (hOldLp   : ∀ e, A.exprValid e → exprHasLpBit m' e = exprHasLpBit m e) :
    ArenaValid m' (setAt g 3 (id + 1)) env lctx := by
  have hidAddr := exprAddr_toNat id hidLt
  have hgOther : ∀ k : Nat, k ≠ 3 → setAt g 3 (id + 1) k = g k := by
    intro k hne; simp [setAt, beq_false_of_ne hne]
  have hNeId : ∀ e, A.exprValid e → e ≠ id := fun e he heq => by
    have := hfresh e he; rw [heq] at this; omega
  have hdisjRange : ∀ lo hi : Nat,
      (0x18 ≤ lo ∨ hi ≤ 0x10) →
      ((exprAddr id).toNat + 32 ≤ lo ∨ hi ≤ (exprAddr id).toNat) →
      (0x35202000 ≤ lo ∨ hi ≤ 0x35200000) →
      (0x35C00000 ≤ lo ∨ hi ≤ 0x35400000) →
      (0x54000000 ≤ lo ∨ hi ≤ 0x44000000) →
      (0x62000000 + (id >>> 3).toNat < lo ∨ hi ≤ 0x62000000 + (id >>> 3).toNat) →
      memAgreeOn m m' lo hi := fun lo hi h1 h2 h3 h4 h5 h6 =>
    memAgreeOn_of_modifies hmod (fun x hx1 hx2 hW => by
      simp only [ExprAllocModRegion] at hW; omega)
  have hidShr : (id >>> 3).toNat = id.toNat / 8 := by
    rw [UInt32.toNat_shiftRight]; have : (3 : UInt32).toNat % 32 = 3 := by decide
    rw [this]; simp [Nat.shiftRight_eq_div_pow]
  have hpreId : memAgreeOn m m' 0x2C (exprAddr id).toNat :=
    hdisjRange 0x2C (exprAddr id).toNat (by omega) (by omega)
      (by unfold exprMaxEntries at hidLt; omega) (by unfold exprMaxEntries at hidLt; omega)
      (by unfold exprMaxEntries at hidLt; omega) (by unfold exprMaxEntries at hidLt; omega)
  have hdeclAgree : memAgreeOn m m' 0x32800000 0x35200000 :=
    hdisjRange 0x32800000 0x35200000 (by omega) (by unfold exprMaxEntries at hidLt; omega)
      (by omega) (by omega) (by omega) (by omega)
  have hinferAgree : memAgreeOn m m' 0x36000000 0x44000000 :=
    hdisjRange 0x36000000 0x44000000 (by omega) (by unfold exprMaxEntries at hidLt; omega)
      (by omega) (by omega) (by omega) (by omega)
  have hstatAgree : memAgreeOn m m' 0x2C 0x38 := fun a h1 h2 => hpreId a h1 (by omega)
  have hexprOldRead : ∀ e off : UInt32, A.exprValid e → off.toNat ≤ 28 →
      m'.read32 (exprAddr e + off) = m.read32 (exprAddr e + off) := by
    intro e off he hoff
    have hlt := hfresh e he
    have hea := exprAddr_toNat e (Nat.lt_trans hlt hidLt)
    have hsum : (exprAddr e + off).toNat = 0x06800000 + e.toNat * 32 + off.toNat := by
      rw [UInt32.toNat_add, hea]; unfold exprMaxEntries at hidLt; omega
    exact (read32_eq_of_memAgreeOn hpreId (by omega) (by omega) (by unfold exprMaxEntries at hidLt; omega)).symm
  have hr2CtxOld : ∀ e, A.exprValid e → r2CtxForKey m' g e = r2CtxForKey m g e := by
    intro e he
    have hr28 := hexprOldRead e 28 he (by decide)
    have hr20 := hexprOldRead e 20 he (by decide)
    have hr2c : m'.read32 0x2C = m.read32 0x2C := (read32_eq_of_memAgreeOn hstatAgree (by decide) (by decide) (by decide)).symm
    have hr30 : m'.read32 0x30 = m.read32 0x30 := (read32_eq_of_memAgreeOn hstatAgree (by decide) (by decide) (by decide)).symm
    have hr34 : m'.read32 0x34 = m.read32 0x34 := (read32_eq_of_memAgreeOn hstatAgree (by decide) (by decide) (by decide)).symm
    unfold r2CtxForKey r2CtxKey
    rw [hr28, hr20, hr2c, hr30, hr34]
    by_cases h0 : (g 6 == 0) = true
    · simp [h0]
    · simp only [h0]
      by_cases hmf : ((m.read32 (exprAddr e + 28) >>> 1) != 0) = true
      · simp only [hmf, ↓reduceIte]
        by_cases hle : m.read32 (exprAddr e + 28) >>> 1 ≤ g 6
        · simp only [hle, ↓reduceIte]
          have hmfLe := Nat.le_trans (UInt32.le_iff_toNat_le.mp hle) A.lctx_sp_bound
          have hsh : ((m.read32 (exprAddr e + 28) >>> 1) <<< 2).toNat = (m.read32 (exprAddr e + 28) >>> 1).toNat * 4 := by
            rw [UInt32.toNat_shiftLeft]; have : (2 : UInt32).toNat % 32 = 2 := by decide
            rw [this]; unfold Kernel.lctxMaxEntries at hmfLe; omega
          have hga : ((0x39C00000 : UInt32) + ((m.read32 (exprAddr e + 28) >>> 1) <<< 2)).toNat =
              0x39C00000 + (m.read32 (exprAddr e + 28) >>> 1).toNat * 4 := by
            rw [UInt32.toNat_add, hsh]; have : (0x39C00000 : UInt32).toNat = 0x39C00000 := by decide
            rw [this]; unfold Kernel.lctxMaxEntries at hmfLe; omega
          exact (read32_eq_of_memAgreeOn hinferAgree (by omega)
            (by unfold Kernel.lctxMaxEntries at hmfLe; omega)
            (by unfold Kernel.lctxMaxEntries at hmfLe; omega)).symm
        · simp [hle]
      · simp [hmf]
  have hdeclRead : ∀ d off : UInt32, d.toNat < declMaxEntries → off.toNat ≤ 16 →
      m'.read32 (declAddr d + off) = m.read32 (declAddr d + off) := by
    intro d off hd hoff
    have ha := declAddr_toNat d hd
    have hsum : (declAddr d + off).toNat = 0x32800000 + d.toNat * 64 + off.toNat := by
      rw [UInt32.toNat_add, ha]; unfold declMaxEntries at hd; omega
    exact (read32_eq_of_memAgreeOn hdeclAgree (by omega) (by unfold declMaxEntries at hd; omega)
      (by unfold declMaxEntries at hd; omega)).symm
  have henvHtRead : ∀ slot : UInt32, slot.toNat ≤ 0x1FFFFF →
      m'.read32 (envHtAddr slot) = m.read32 (envHtAddr slot) := by
    intro slot hs
    have ha := envHtAddr_toNat slot hs
    exact (read32_eq_of_memAgreeOn hdeclAgree (by omega) (by omega) (by omega)).symm
  exact {
    mem_size := by rw [hmod.1]; exact A.mem_size
    lvlValid := A.lvlValid
    denoteLevel := A.denoteLevel
    lvl_cnt_bound := by rw [hgOther 2 (by decide)]; exact A.lvl_cnt_bound
    lvl_zero_valid := A.lvl_zero_valid
    lvl_zero_eq := A.lvl_zero_eq
    lvl_valid_lt := by rw [hgOther 2 (by decide)]; exact A.lvl_valid_lt
    lvl_node_spec := fun l hl => by
      have hlt : l.toNat < Kernel.levelMaxEntries := Nat.lt_of_lt_of_le (A.lvl_valid_lt l hl) A.lvl_cnt_bound
      have hla := levelAddr_toNat l hlt
      have hlr : ∀ off : UInt32, off.toNat ≤ 8 → m'.read32 (levelAddr l + off) = m.read32 (levelAddr l + off) := by
        intro off hoff
        have hsum : (levelAddr l + off).toNat = 0x05000000 + l.toNat * 16 + off.toNat := by
          rw [UInt32.toNat_add, hla]; unfold Kernel.levelMaxEntries at hlt; omega
        exact (read32_eq_of_memAgreeOn hpreId (by omega) (by unfold Kernel.levelMaxEntries at hlt; omega)
          (by unfold Kernel.levelMaxEntries at hlt; omega)).symm
      have h0 : m'.read32 (levelAddr l) = m.read32 (levelAddr l) := by simpa using hlr 0 (by decide)
      simpa only [h0, hlr 4 (by decide), hlr 8 (by decide)] using A.lvl_node_spec l hl
    lvl_has_param := fun l hl => by
      have hlt : l.toNat < Kernel.levelMaxEntries := Nat.lt_of_lt_of_le (A.lvl_valid_lt l hl) A.lvl_cnt_bound
      have ha : ((0x37400000 : UInt32) + l).toNat = 0x37400000 + l.toNat := by
        rw [UInt32.toNat_add]; have : (0x37400000 : UInt32).toNat = 0x37400000 := by decide
        rw [this]; unfold Kernel.levelMaxEntries at hlt; omega
      rw [(hinferAgree _ (by omega) (by unfold Kernel.levelMaxEntries at hlt; omega)).symm]
      exact A.lvl_has_param l hl
    lvl_ht_mask_le := by rw [hgOther 18 (by decide)]; exact A.lvl_ht_mask_le
    lvl_ht_sound := fun slot hs => by
      rw [hgOther 18 (by decide)] at hs
      have hsm := Nat.le_trans hs A.lvl_ht_mask_le
      have ha := lvlHtAddr_toNat slot hsm
      rw [(read32_eq_of_memAgreeOn hpreId (by omega) (by omega) (by omega)).symm]
      exact A.lvl_ht_sound slot hs
    exprValid := fun e => A.exprValid e ∨ e = id
    denoteExpr := fun e => if e = id then newExpr else A.denoteExpr e
    expr_valid_ne0 := fun e he => by rcases he with he | rfl; exact A.expr_valid_ne0 e he; exact hidNe0
    expr_valid_lt := fun e he => by rcases he with he | rfl; exact A.expr_valid_lt e he; exact hidLt
    expr_lbr_sound := fun e he => by
      rcases he with he | rfl
      · simp only [hNeId e he, ↓reduceIte, hexprOldRead e 24 he (by decide)]
        exact A.expr_lbr_sound e he
      · simp only [↓reduceIte, hNewLbr]; exact hLbrOk
    expr_fvar_sound := fun e he => by
      rcases he with he | rfl
      · simp only [hNeId e he, ↓reduceIte, hexprOldRead e 28 he (by decide)]
        exact A.expr_fvar_sound e he
      · simp only [↓reduceIte, hNewFmax]; exact hFmaxOk
    expr_lp_sound := fun e he => by
      rcases he with he | rfl
      · simp only [hNeId e he, ↓reduceIte, hOldLp e he]; exact A.expr_lp_sound e he
      · simp only [↓reduceIte]; exact hNewLp
    expr_node_spec := fun e he => by
      dsimp only
      rcases he with he | rfl
      · have h0 : m'.read32 (exprAddr e) = m.read32 (exprAddr e) := by simpa using hexprOldRead e 0 he (by decide)
        have h4 := hexprOldRead e 4 he (by decide)
        have h8 := hexprOldRead e 8 he (by decide)
        have h12 := hexprOldRead e 12 he (by decide)
        have h16 := hexprOldRead e 16 he (by decide)
        simp only [hNeId e he, ↓reduceIte, h0, h4, h8, h12, h16]
        have hspecOld := A.expr_node_spec e he
        cases hd : A.denoteExpr e <;> simp only [hd] at hspecOld ⊢
        case const n ls =>
          rcases hspecOld with ⟨ht, ha, hlen, h0c | ⟨hblo, hbhi, hmap⟩⟩
          · exact ⟨ht, ha, hlen, Or.inl h0c⟩
          · rcases hconstList e he n ls hd with h0c | hlistEq
            · exact ⟨ht, ha, hlen, Or.inl h0c⟩
            · exact ⟨ht, ha, hlen, Or.inr ⟨hblo, hbhi, by rw [hlistEq]; exact hmap⟩⟩
        case app fn arg =>
          rcases hspecOld with ⟨ht, haV, haD, hbV, hbD⟩
          exact ⟨ht, Or.inl haV, by simp [hNeId _ haV, haD], Or.inl hbV, by simp [hNeId _ hbV, hbD]⟩
        case lam n dm bd bi =>
          rcases hspecOld with ⟨ht, ha, hbV, hbD, hcV, hcD, hd'⟩
          exact ⟨ht, ha, Or.inl hbV, by simp [hNeId _ hbV, hbD], Or.inl hcV, by simp [hNeId _ hcV, hcD], hd'⟩
        case forallE n dm bd bi =>
          rcases hspecOld with ⟨ht, ha, hbV, hbD, hcV, hcD, hd'⟩
          exact ⟨ht, ha, Or.inl hbV, by simp [hNeId _ hbV, hbD], Or.inl hcV, by simp [hNeId _ hcV, hcD], hd'⟩
        case letE n ty v bd =>
          rcases hspecOld with ⟨ht, ha, hbV, hbD, hcV, hcD, hdV, hdD⟩
          exact ⟨ht, ha, Or.inl hbV, by simp [hNeId _ hbV, hbD], Or.inl hcV, by simp [hNeId _ hcV, hcD],
                 Or.inl hdV, by simp [hNeId _ hdV, hdD]⟩
        case proj sn idx inn =>
          rcases hspecOld with ⟨ht, ha, hb, hcV, hcD⟩
          exact ⟨ht, ha, hb, Or.inl hcV, by simp [hNeId _ hcV, hcD]⟩
        case mdata inn =>
          rcases hspecOld with ⟨ht, haV, haD⟩
          exact ⟨ht, Or.inl haV, by simp [hNeId _ haV, haD]⟩
        all_goals exact hspecOld
      · simp only [↓reduceIte, hNewTag, hNewA, hNewB, hNewC, hNewD]
        rcases hspec with
          ⟨rfl, _, _, _, _, _, _, rfl⟩ |
          ⟨rfl, _, _, _, _, rfl⟩ |
          ⟨rfl, _, _, _, _, hlV, _, rfl⟩ |
          ⟨rfl, _, _, haV, hbV, rfl⟩ |
          ⟨rfl, hbV, hcV, rfl⟩ |
          ⟨rfl, hbV, hcV, rfl⟩ |
          ⟨rfl, hbV, hcV, hdV, rfl⟩ |
          ⟨rfl, _, hcV, rfl⟩ |
          ⟨rfl, _, _, _, haV, rfl⟩
        · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, hlV, rfl⟩
        · exact ⟨rfl, Or.inl haV, by simp [hNeId _ haV], Or.inl hbV, by simp [hNeId _ hbV]⟩
        · exact ⟨rfl, rfl, Or.inl hbV, by simp [hNeId _ hbV], Or.inl hcV, by simp [hNeId _ hcV], rfl⟩
        · exact ⟨rfl, rfl, Or.inl hbV, by simp [hNeId _ hbV], Or.inl hcV, by simp [hNeId _ hcV], rfl⟩
        · exact ⟨rfl, rfl, Or.inl hbV, by simp [hNeId _ hbV], Or.inl hcV, by simp [hNeId _ hcV],
                 Or.inl hdV, by simp [hNeId _ hdV]⟩
        · exact ⟨rfl, rfl, rfl, Or.inl hcV, by simp [hNeId _ hcV]⟩
        · exact ⟨rfl, Or.inl haV, by simp [hNeId _ haV]⟩
    sort_l1_sound := fun lvl hl hlv => by
      dsimp only; rw [hgOther 14 (by decide)]
      exact hSortL1 lvl hl hlv
    lctx_sp_bound := by rw [hgOther 6 (by decide)]; exact A.lctx_sp_bound
    lctx_sound := fun id' hne hle => by
      rw [hgOther 6 (by decide)] at hle
      have hid' : id'.toNat ≤ Kernel.lctxMaxEntries := Nat.le_trans (UInt32.le_iff_toNat_le.mp hle) A.lctx_sp_bound
      have ha := lctxAddr_toNat id' hid'
      have hr : m'.read32 (lctxAddr id') = m.read32 (lctxAddr id') :=
        (read32_eq_of_memAgreeOn hinferAgree (by omega)
          (by unfold Kernel.lctxMaxEntries at hid'; omega)
          (by unfold Kernel.lctxMaxEntries at hid'; omega)).symm
      rw [hr]
      obtain ⟨ld, hfind, hev, hde⟩ := A.lctx_sound id' hne hle
      exact ⟨ld, hfind, Or.inl hev, by simp [hNeId _ hev, hde]⟩
    decl_cnt_bound := by rw [hgOther 5 (by decide)]; exact A.decl_cnt_bound
    env_mask_bound := by rw [hgOther 40 (by decide)]; exact A.env_mask_bound
    env_ht_sound := fun slot hs => by
      rw [hgOther 40 (by decide)] at hs
      dsimp only; rw [henvHtRead slot (Nat.le_trans hs A.env_mask_bound)]
      intro hne
      obtain ⟨hdlt, d, hfind, hname, hlen, hlp, htv, htd⟩ := A.env_ht_sound slot hs hne
      rw [hdeclRead _ 4 hdlt (by decide), hdeclRead _ 8 hdlt (by decide),
          hdeclRead _ 12 hdlt (by decide), hdeclRead _ 16 hdlt (by decide)]
      refine ⟨hdlt, d, hfind, hname, hlen, ?_, Or.inl htv, by simp [hNeId _ htv, htd]⟩
      rcases hlp with h0 | ⟨hblo, hbhi, hlist⟩
      · exact Or.inl h0
      · rcases hdeclList slot hs hne with h0 | hlistEq
        · exact Or.inl (by rw [hlen, h0])
        · exact Or.inr ⟨hblo, hbhi, by rw [hlen, hlistEq, ← hlen]; exact hlist⟩
    env_ht_complete := fun name hname => by
      rw [hgOther 5 (by decide), hgOther 40 (by decide)]
      have hsh : (name <<< 4).toNat = name.toNat * 16 := by
        rw [UInt32.toNat_shiftLeft]
        have h4 : (4 : UInt32).toNat % 32 = 4 := by decide
        rw [h4]; omega
      have hna : ((0x0200000C : UInt32) + (name <<< 4)).toNat = 0x0200000C + name.toNat * 16 := by
        rw [UInt32.toNat_add, hsh]
        have hb : (0x0200000C : UInt32).toNat = 0x0200000C := by decide
        rw [hb]; omega
      have hnh : chkNameHash m' name = chkNameHash m name := by
        unfold chkNameHash
        rw [(read32_eq_of_memAgreeOn hpreId (by omega) (by omega) (by omega)).symm]
      have hc := A.env_ht_complete name hname
      refine ⟨hc.1, fun d hfind => ?_⟩
      dsimp only; rw [hnh]
      obtain ⟨k, hkle, hdid, hdn, hprev⟩ := hc.2 d hfind
      have hstartLe : (chkNameHash m name &&& g 40).toNat ≤ (g 40).toNat := by
        rw [UInt32.toNat_and]; exact Nat.and_le_right
      have hprobeLe := probeSlot_le _ _ hstartLe
      have hsr : ∀ t : Nat, m'.read32 (envHtAddr (probeSlot (chkNameHash m name &&& g 40) (g 40) t)) =
          m.read32 (envHtAddr (probeSlot (chkNameHash m name &&& g 40) (g 40) t)) :=
        fun t => henvHtRead _ (Nat.le_trans (hprobeLe t) A.env_mask_bound)
      have hdlt := (A.env_ht_sound _ (hprobeLe k) hdid).1
      exact ⟨k, hkle, by rw [hsr]; exact hdid, by rw [hsr, hdeclRead _ 4 hdlt (by decide)]; exact hdn,
             fun j hj => by rw [hsr]; exact hprev j hj⟩
    infer_cache_sound := fun s hs => by
      dsimp only
      have hca : ((0x36000000 : UInt32) + (s <<< 4)).toNat = 0x36000000 + s.toNat * 16 := by
        rw [UInt32.toNat_add, UInt32.toNat_shiftLeft]
        have : (4 : UInt32).toNat % 32 = 4 := by decide
        have hb : (0x36000000 : UInt32).toNat = 0x36000000 := by decide
        rw [this, hb]; omega
      have hcr : ∀ off : UInt32, off.toNat ≤ 12 →
          m'.read32 ((0x36000000 : UInt32) + (s <<< 4) + off) =
          m.read32 ((0x36000000 : UInt32) + (s <<< 4) + off) := by
        intro off hoff
        have hsum : ((0x36000000 : UInt32) + (s <<< 4) + off).toNat = 0x36000000 + s.toNat * 16 + off.toNat := by
          rw [UInt32.toNat_add, hca]; omega
        exact (read32_eq_of_memAgreeOn hinferAgree (by omega) (by omega) (by omega)).symm
      have hc0 : m'.read32 ((0x36000000 : UInt32) + (s <<< 4)) = m.read32 ((0x36000000 : UInt32) + (s <<< 4)) := by
        simpa using hcr 0 (by decide)
      rw [hc0, hcr 4 (by decide), hcr 8 (by decide), hcr 12 (by decide)]
      intro heV hep hlk hflag htyNe
      have hg11 := hgOther 11 (by decide); have hg12 := hgOther 12 (by decide)
      have hg6 := hgOther 6 (by decide); have hg7 := hgOther 7 (by decide); have hg41 := hgOther 41 (by decide)
      have hep' : cacheEpochValid g (m.read32 ((0x36000000 : UInt32) + (s <<< 4) + 12)) = true := by
        unfold cacheEpochValid at hep ⊢; rwa [hg11, hg12] at hep
      have hflag' : toInt32 (m.read32 ((0x36000000 : UInt32) + (s <<< 4) + 8)) ≥ 0 ∨ g 41 ≠ 0 := by
        rwa [hg41] at hflag
      rcases heV with heV | heEq
      · have hlk' : m.read32 ((0x36000000 : UInt32) + (s <<< 4) + 4) = r2CtxForKey m g (m.read32 ((0x36000000 : UInt32) + (s <<< 4))) := by
          have hr2g : r2CtxForKey m' (setAt g 3 (id + 1)) (m.read32 ((0x36000000 : UInt32) + (s <<< 4))) =
              r2CtxForKey m' g (m.read32 ((0x36000000 : UInt32) + (s <<< 4))) := by
            unfold r2CtxForKey r2CtxKey; simp only [hg6, hg7, hg11]
          rw [hr2g, hr2CtxOld _ heV] at hlk; exact hlk
        obtain ⟨htyV, htyT⟩ := A.infer_cache_sound s hs heV hep' hlk' hflag' htyNe
        exact ⟨Or.inl htyV, by simp [hNeId _ heV, hNeId _ htyV, htyT]⟩
      · exact absurd heEq (hInferFresh s hs hep')
  }


end Proofs.ArenaAlloc
