import Wasm.Eval
import Kernel
import Spec.TypeTheory
import Generated.KernelBytes
import Generated.VerticalBytes
import Proofs.ByteSteps
import Proofs.VerticalCore
import Proofs.VerticalMid
import Proofs.MemorySafety

/-!
  `Proofs.ArenaAlloc` — Cache-Miss & Arena-Allocation Soundness over `Wasm.ByteMem`.

  Expands beyond cache-hit-only and parameter-free fast paths by proving that real
  compiled Wasm32 arena-allocating functions preserve `ArenaValid`:
  1. `$level_intern` (func 29, `rawBody_level_intern`) MISS / allocation path for
     `succ` (tag 1), `max` (tag 2), `imax` (tag 3), and `param` (tag 4).
  2. `$level_mk_succ` (func 30, `rawBody_level_mk_succ`) MISS / allocation path.
  3. `$expr_alloc_node` (func 52, `rawBody_expr_alloc_node`) allocation path for
     `BVar` (tag 0), `FVar` (tag 1), `Sort` (tag 2), `App` (tag 4), `Lam` (tag 5),
     and `ForallE` (tag 6).
-/

namespace Proofs.ArenaAlloc

open Wasm Kernel Spec Generated.Vertical Proofs.ByteSteps Proofs.VerticalCore Proofs.VerticalMid

-- =============================================================================
-- 1. `step_i32Store8` & `step_i32Sub` Helpers + `allocEnv`
-- =============================================================================

theorem step_i32Store8 {env f align off is locals globals mem val base rest c st'}
    (h : byteEvalInstrs env f (.i32Store8 align off :: is)
          { locals := locals, globals := globals, mem := mem, stack := val :: base :: rest } = .ok c st') :
    ∃ f' ea mem', f' < f ∧ effectiveAddr base off = some ea ∧ mem.store8 ea val = some mem' ∧
      byteEvalInstrs env f' is
        { locals := locals, globals := globals, mem := mem', stack := rest } = .ok c st' := by
  rcases f with _ | _ | f
  · simp [byteEvalInstrs] at h
  · simp [byteEvalInstrs, byteEvalInstr] at h
  · simp only [byteEvalInstrs, byteEvalInstr] at h
    cases hea : effectiveAddr base off with
    | none => rw [hea] at h; simp at h
    | some ea =>
      rw [hea] at h; dsimp only at h
      cases hst : mem.store8 ea val with
      | none => rw [hst] at h; simp at h
      | some mem' => rw [hst] at h; dsimp only at h; exact ⟨f + 1, ea, mem', by omega, rfl, hst, h⟩

theorem step_i32Sub {env f is locals globals mem b a rest c st'}
    (h : byteEvalInstrs env f (.i32Sub :: is)
          { locals := locals, globals := globals, mem := mem, stack := b :: a :: rest } = .ok c st') :
    ∃ f', f' < f ∧
      byteEvalInstrs env f' is
        { locals := locals, globals := globals, mem := mem, stack := (a - b) :: rest } = .ok c st' := by
  rcases f with _ | _ | f
  · simp [byteEvalInstrs] at h
  · simp [byteEvalInstrs, byteEvalInstr] at h
  · simp only [byteEvalInstrs, byteEvalInstr] at h; exact ⟨f + 1, by omega, h⟩

/-- Concrete `ModuleEnv` extending `verticalEnv` with `$expr_set_has_lp` (func 50) from `KernelBytes`. -/
def allocEnv : ModuleEnv := fun fidx =>
  if fidx == 50 then
    some { numParams := 2, numResults := 0, rawBytes := Generated.rawBody_expr_set_has_lp }
  else
    verticalEnv fidx

-- =============================================================================
-- 2. `ArenaValid.extendLevel`: Preserving `ArenaValid` on New Level Allocation
-- =============================================================================

/-- Specification of a newly allocated non-zero Level node `(tag, a, b) ↦ newLvl`. -/
def ValidNewLevel {m g env lctx} (A : ArenaValid m g env lctx)
    (tag a b : UInt32) (newLvl : VLevel) : Prop :=
  (tag = 1 ∧ A.lvlValid a ∧ newLvl = .succ (A.denoteLevel a)) ∨
  (tag = 2 ∧ A.lvlValid a ∧ A.lvlValid b ∧ newLvl = .max (A.denoteLevel a) (A.denoteLevel b)) ∨
  (tag = 3 ∧ A.lvlValid a ∧ A.lvlValid b ∧ newLvl = .imax (A.denoteLevel a) (A.denoteLevel b)) ∨
  (tag = 4 ∧ newLvl = .param a)

private theorem r2CtxForKey_eq_of_splitAgree {m m' : ByteMem} {g : Nat → UInt32} {e : UInt32}
    (he : e.toNat < exprMaxEntries)
    (hsp : (g 6).toNat ≤ Kernel.lctxMaxEntries)
    (hstat : memAgreeOn m m' 0x2C 0x38)
    (hexpr : memAgreeOn m m' 0x06800000 0x36000000)
    (hlctx : memAgreeOn m m' 0x39000000 0x5C000000) :
    r2CtxForKey m' g e = r2CtxForKey m g e := by
  have hea := exprAddr_toNat e he
  have h28 : (exprAddr e + 28).toNat = 0x06800000 + e.toNat * 32 + 28 := by
    rw [UInt32.toNat_add, hea]; have : (28 : UInt32).toNat = 28 := rfl; unfold exprMaxEntries at he; omega
  have h20 : (exprAddr e + 20).toNat = 0x06800000 + e.toNat * 32 + 20 := by
    rw [UInt32.toNat_add, hea]; have : (20 : UInt32).toNat = 20 := rfl; unfold exprMaxEntries at he; omega
  have hr28 : m'.read32 (exprAddr e + 28) = m.read32 (exprAddr e + 28) :=
    (read32_eq_of_memAgreeOn hexpr (by omega) (by unfold exprMaxEntries at he; omega) (by unfold exprMaxEntries at he; omega)).symm
  have hr20 : m'.read32 (exprAddr e + 20) = m.read32 (exprAddr e + 20) :=
    (read32_eq_of_memAgreeOn hexpr (by omega) (by unfold exprMaxEntries at he; omega) (by unfold exprMaxEntries at he; omega)).symm
  have hr2c : m'.read32 0x2C = m.read32 0x2C :=
    (read32_eq_of_memAgreeOn hstat (by decide) (by decide) (by decide)).symm
  have hr30 : m'.read32 0x30 = m.read32 0x30 :=
    (read32_eq_of_memAgreeOn hstat (by decide) (by decide) (by decide)).symm
  have hr34 : m'.read32 0x34 = m.read32 0x34 :=
    (read32_eq_of_memAgreeOn hstat (by decide) (by decide) (by decide)).symm
  unfold r2CtxForKey r2CtxKey
  rw [hr28, hr20, hr2c, hr30, hr34]
  by_cases h0 : (g 6 == 0) = true
  · simp [h0]
  · simp only [h0]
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
        exact (read32_eq_of_memAgreeOn hlctx (by omega) (by unfold Kernel.lctxMaxEntries at hmfLe; omega)
          (by unfold Kernel.lctxMaxEntries at hmfLe; omega)).symm
      · simp [hle]
    · simp [hmf]

/--
  Master Level Allocation Extension Theorem:
  Allocating a fresh level `id = g 2` (`0 < id < levelMaxEntries`) by writing only to
  `levelAddr id + 0..16`, `0x37400000 + id`, and `lvlHtAddr slot` (with `g 2 := id + 1`)
  preserves `ArenaValid`, extending `lvlValid` with `id` and `denoteLevel id = newLvl`
  while keeping all existing levels, expressions, caches, lctx, and env unchanged!
-/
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

-- =============================================================================
-- 3. `$level_intern` & `$level_mk_succ` Cache-Miss / Allocation Soundness
-- =============================================================================

/-- Exact decoded `allocBranch` of `$level_intern` (func 29, `rawBody_level_intern`). -/
def levelInternAllocBranch : List Instr :=
  [.globalGet 2, .localSet 9,
   .localGet 9, .i32Const 1048574, .i32GeU,
   .ifElse .empty
     [.i32Const 1, .localGet 9, .i32Const 3, .call 4, .i32Const 0, .ret]
     [],
   .localGet 9, .i32Const 1, .i32Add, .globalSet 2,
   .i32Const 0x05000000, .localGet 9, .i32Const 4, .i32Shl, .i32Add, .localSet 8,
   .localGet 8, .localGet 0, .i32Store 2 0,
   .localGet 8, .i32Const 4, .i32Add, .localGet 1, .i32Store 2 0,
   .localGet 8, .i32Const 8, .i32Add, .localGet 2, .i32Store 2 0,
   .localGet 8, .i32Const 12, .i32Add, .localGet 3, .i32Store 2 0,
   .localGet 9,
   .localGet 0, .i32Const 4, .i32Eq,
   .ifElse .i32
     [.i32Const 1]
     [.localGet 0, .i32Const 1, .i32Eq,
      .ifElse .i32
        [.localGet 1, .i32Load8U 0 0x37400000]
        [.localGet 0, .i32Const 2, .i32Eq,
         .localGet 0, .i32Const 3, .i32Eq, .i32Or,
         .ifElse .i32
           [.localGet 1, .i32Load8U 0 0x37400000,
            .localGet 2, .i32Load8U 0 0x37400000, .i32Or]
           [.i32Const 0]]],
   .i32Store8 0 0x37400000,
   .globalGet 2, .i32Const 1, .i32Shl, .localGet 4, .i32GeU,
   .localGet 4, .i32Const 0x1FFFFF, .i32LtU, .i32And,
   .ifElse .empty
     [.call 28]
     [.localGet 6, .localGet 9, .i32Store 2 0],
   .localGet 9, .ret]

/-- Exact decoded loop body of `$level_intern` (func 29). -/
def levelInternLoopBody : List Instr :=
  [.i32Const 0x06000000, .localGet 5, .i32Const 2, .i32Shl, .i32Add, .localSet 6,
   .localGet 6, .i32Load 2 0, .localSet 7,
   .localGet 7, .i32Eqz, .ifElse .empty levelInternAllocBranch [],
   .i32Const 0x05000000, .localGet 7, .i32Const 4, .i32Shl, .i32Add, .localSet 8,
   .localGet 8, .i32Load 2 0, .localGet 0, .i32Eq,
   .localGet 8, .i32Const 4, .i32Add, .i32Load 2 0, .localGet 1, .i32Eq,
   .localGet 8, .i32Const 8, .i32Add, .i32Load 2 0, .localGet 2, .i32Eq,
   .i32And, .i32And,
   .ifElse .empty [.localGet 7, .ret] [],
   .localGet 5, .i32Const 1, .i32Add, .localGet 4, .i32And, .localSet 5,
   .localGet 5, .i32Const 0x1FFFFF, .i32Eq,
   .ifElse .empty [.i32Const 0, .localSet 5] [],
   .br 0]

set_option maxRecDepth 8192 in
theorem decode_level_intern_full :
    Decode.decodeBody rawBody_level_intern = some ⟨7,
      [.localGet 0, .localGet 1, .call 20, .localSet 3,
       .localGet 3, .localGet 2, .call 20, .localSet 3,
       .globalGet 18, .localSet 4,
       .localGet 3, .localGet 4, .i32And, .localSet 5,
       .localGet 5, .i32Const 0x1FFFFF, .i32Eq,
       .ifElse .empty [.i32Const 0, .localSet 5] [],
       .loop .empty levelInternLoopBody,
       .i32Const 0]⟩ := rfl

/-- `levelInternMiss m g tag a b`: `(tag, a, b)` is NOT in the level hash table —
    its probe chain hits an empty (`0`) slot at step `k` without matching any earlier entry. -/
def levelInternMiss (m : ByteMem) (g : Nat → UInt32) (tag a b : UInt32) : Prop :=
  ∃ k : Nat,
    (∀ j : Nat, j < k →
      let r := m.read32 (lvlHtAddr (levelProbeChain g tag a b j))
      r ≠ 0 ∧ ¬(m.read32 (levelAddr r) = tag ∧ m.read32 (levelAddr r + 4) = a ∧ m.read32 (levelAddr r + 8) = b)) ∧
    m.read32 (lvlHtAddr (levelProbeChain g tag a b k)) = 0

/-- Helper: `effectiveAddr base off = some (off + base)` when `off.toNat + base.toNat < 2^32`. -/
private theorem effectiveAddr_of_lt (base off : UInt32) (h : base.toNat + off.toNat < 2 ^ 32) :
    effectiveAddr base off = some (off + base) := by
  unfold effectiveAddr
  have hlt : off.toNat + base.toNat < 2 ^ 32 := by omega
  simp [hlt]

/-- Helper: `read32` after `store32` at the same address returns the stored value. -/
private theorem read32_store32_self' {m m' : ByteMem} {a v : UInt32}
    (hs : m.store32 a v = some m') (hnw : a.toNat + 4 ≤ 2 ^ 32) :
    m'.read32 a = v :=
  ByteMem.read32_store32_same hs hnw

/-- Helper: `read8` after `store8` at the same address returns `(v &&& 0xFF).toUInt8`. -/
private theorem read8_store8_self' {m m' : ByteMem} {a v : UInt32}
    (hs : m.store8 a v = some m') :
    m'.read8 a = (v &&& 0xFF).toUInt8 := by
  unfold ByteMem.store8 at hs
  split at hs
  · cases hs; simp
  · cases hs

/-- Helper: `store32` preserves `sizeBytes`. -/
private theorem store32_sizeBytes {m m' : ByteMem} {a v : UInt32}
    (hs : m.store32 a v = some m') : m'.sizeBytes = m.sizeBytes := by
  unfold ByteMem.store32 at hs; split at hs <;> cases hs; rfl

/-- Helper: `store8` preserves `sizeBytes`. -/
private theorem store8_sizeBytes {m m' : ByteMem} {a v : UInt32}
    (hs : m.store8 a v = some m') : m'.sizeBytes = m.sizeBytes := by
  unfold ByteMem.store8 at hs; split at hs <;> cases hs; rfl

private theorem ifElse_normal {env f' is st1 c st'} {cb : Control} (hcb : cb = .normal)
    (hcont : (cb = .normal ∧ byteEvalInstrs env f' is st1 = .ok c st') ∨
             (cb = .br 0 ∧ byteEvalInstrs env f' is st1 = .ok c st') ∨
             (∃ d, cb = .br (d + 1) ∧ c = .br d ∧ st' = st1) ∨
             (cb = .ret ∧ c = .ret ∧ st' = st1)) :
    byteEvalInstrs env f' is st1 = .ok c st' := by
  subst hcb
  rcases hcont with ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨h, _⟩ <;> first | exact h | cases h

private theorem ifElse_ret {env f' is st1 c st'} {cb : Control} (hcb : cb = .ret)
    (hcont : (cb = .normal ∧ byteEvalInstrs env f' is st1 = .ok c st') ∨
             (cb = .br 0 ∧ byteEvalInstrs env f' is st1 = .ok c st') ∨
             (∃ d, cb = .br (d + 1) ∧ c = .br d ∧ st' = st1) ∨
             (cb = .ret ∧ c = .ret ∧ st' = st1)) :
    c = .ret ∧ st' = st1 := by
  subst hcb
  rcases hcont with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨_, h⟩ <;> first | exact h | cases h

private theorem u8_toUInt32_and_ff (b : UInt8) :
    (b.toUInt32 &&& 0xFF).toUInt8 = b := by
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  have hlt : b.toNat < 256 := UInt8.toNat_lt b
  have hff : (0xFF : UInt32).toNat = 255 := by decide
  have hand : (b.toUInt32 &&& 0xFF).toNat = b.toNat := by
    rw [UInt32.toNat_and, UInt8.toNat_toUInt32, hff]
    have h255 : (255 : Nat) = 2 ^ 8 - 1 := by decide
    rw [h255, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt]
  change (b.toUInt32 &&& 0xFF).toNat % 256 = b.toNat
  rw [hand, Nat.mod_eq_of_lt hlt]

private theorem u8_or_bne_zero (ba bb : UInt8) :
    (((ba.toUInt32 ||| bb.toUInt32) &&& 0xFF).toUInt8 != 0) = ((ba != 0) || (bb != 0)) := by
  have ha : ba.toNat < 2 ^ 8 := UInt8.toNat_lt ba
  have hb : bb.toNat < 2 ^ 8 := UInt8.toNat_lt bb
  have hor_lt : (ba.toNat ||| bb.toNat) < 256 := Nat.or_lt_two_pow ha hb
  have hval : ((ba.toUInt32 ||| bb.toUInt32) &&& 0xFF).toUInt8.toNat = ba.toNat ||| bb.toNat := by
    have hff : (0xFF : UInt32).toNat = 255 := by decide
    have h1 : (ba.toUInt32 ||| bb.toUInt32).toNat = ba.toNat ||| bb.toNat := by
      rw [UInt32.toNat_or, UInt8.toNat_toUInt32, UInt8.toNat_toUInt32]
    have h2 : ((ba.toUInt32 ||| bb.toUInt32) &&& 0xFF).toNat = ba.toNat ||| bb.toNat := by
      rw [UInt32.toNat_and, h1, hff]
      have h255 : (255 : Nat) = 2 ^ 8 - 1 := by decide
      rw [h255, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hor_lt]
    change ((ba.toUInt32 ||| bb.toUInt32) &&& 0xFF).toNat % 256 = ba.toNat ||| bb.toNat
    rw [h2, Nat.mod_eq_of_lt hor_lt]
  by_cases hba : ba = 0 <;> by_cases hbb : bb = 0
  · subst hba; subst hbb; decide
  · have hnb : bb.toNat ≠ 0 := fun h => hbb (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))
    have hne : ((ba.toUInt32 ||| bb.toUInt32) &&& 0xFF).toUInt8 ≠ 0 := by
      intro h0; have := congrArg UInt8.toNat h0; rw [hval, hba] at this
      simp at this; exact hnb this
    rw [bne_iff_ne.mpr hne, bne_iff_ne.mpr hbb]; simp [hba]
  · have hna : ba.toNat ≠ 0 := fun h => hba (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))
    have hne : ((ba.toUInt32 ||| bb.toUInt32) &&& 0xFF).toUInt8 ≠ 0 := by
      intro h0; have := congrArg UInt8.toNat h0; rw [hval, hbb] at this
      simp at this; exact hna this
    rw [bne_iff_ne.mpr hne, bne_iff_ne.mpr hba]; simp [hbb]
  · have hna : ba.toNat ≠ 0 := fun h => hba (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))
    have hne : ((ba.toUInt32 ||| bb.toUInt32) &&& 0xFF).toUInt8 ≠ 0 := by
      intro h0; have := congrArg UInt8.toNat h0; rw [hval] at this
      have h0' : ba.toNat ||| bb.toNat = 0 := this
      exact hna (Nat.or_eq_zero_iff.mp h0').1
    rw [bne_iff_ne.mpr hne, bne_iff_ne.mpr hba]; rfl

/-- Stepping through `levelInternAllocBranch` when `id = g 2 < 1048574` and no rehash is triggered. -/
theorem eval_level_intern_alloc_branch {fuel : Nat} {m : ByteMem} {g : Nat → UInt32}
    {env : VEnv} {lctx : VLctx} (A : ArenaValid m g env lctx)
    {locs : Nat → UInt32} {tag a b h htSlot : UInt32} {newLvl : VLevel}
    (hspec : ValidNewLevel A tag a b newLvl)
    (hl0 : locs 0 = tag) (hl1 : locs 1 = a) (hl2 : locs 2 = b) (hl3 : locs 3 = h)
    (hl4 : locs 4 = g 18) (hl6 : locs 6 = lvlHtAddr htSlot)
    (_hslotLe : htSlot.toNat ≤ (g 18).toNat)
    (hidLt : (g 2).toNat < Kernel.levelMaxEntries)
    (hnoRehash : ((g 2 + 1) <<< 1) < g 18)
    {c : Control} {st' : ByteState}
    (heval : byteEvalInstrs verticalEnv fuel levelInternAllocBranch
               { locals := locs, globals := g, mem := m, stack := [] } = .ok c st') :
    c = .ret ∧ st'.stack = [g 2] ∧ st'.globals = setAt g 2 (g 2 + 1) ∧
    ∃ m1 m2 m3 m4 m5 hpVal,
      m.store32 (levelAddr (g 2)) tag = some m1 ∧
      m1.store32 (levelAddr (g 2) + 4) a = some m2 ∧
      m2.store32 (levelAddr (g 2) + 8) b = some m3 ∧
      m3.store32 (levelAddr (g 2) + 12) h = some m4 ∧
      m4.store8 ((0x37400000 : UInt32) + g 2) hpVal = some m5 ∧
      m5.store32 (lvlHtAddr htSlot) (g 2) = some st'.mem ∧
      (((hpVal &&& 0xFF).toUInt8) != 0) = newLvl.hasParam := by
  let id := g 2
  obtain ⟨fuel, _, heval⟩ := step_globalGet heval
  obtain ⟨fuel, _, heval⟩ := step_localSet heval
  generalize hlocs1 : setAt locs 9 id = locs1 at heval
  have h1_9 : locs1 9 = id := by rw [← hlocs1]; simp [setAt]
  have h1_0 : locs1 0 = tag := by rw [← hlocs1]; simp [setAt, hl0]
  have h1_1 : locs1 1 = a := by rw [← hlocs1]; simp [setAt, hl1]
  have h1_2 : locs1 2 = b := by rw [← hlocs1]; simp [setAt, hl2]
  have h1_3 : locs1 3 = h := by rw [← hlocs1]; simp [setAt, hl3]
  have h1_4 : locs1 4 = g 18 := by rw [← hlocs1]; simp [setAt, hl4]
  have h1_6 : locs1 6 = lvlHtAddr htSlot := by rw [← hlocs1]; simp [setAt, hl6]
  obtain ⟨fuel, _, heval⟩ := step_localGet heval; rw [h1_9] at heval
  obtain ⟨fuel, _, heval⟩ := step_i32Const heval
  obtain ⟨fuel, _, heval⟩ := step_i32GeU heval
  have hnotOom : decide (id ≥ 1048574) = false := by
    rw [decide_eq_false_iff_not]; unfold Kernel.levelMaxEntries at hidLt
    intro hge; have hle := UInt32.le_iff_toNat_le.mp hge
    have hc : (1048574 : UInt32).toNat = 1048574 := by decide
    change 1048574 ≤ (g 2).toNat at hle
    omega
  rw [hnotOom] at heval
  obtain ⟨fb, f', cb, st1, _, _, hbr, hcont⟩ := step_ifElse heval
  have hfb : cb = .normal ∧ st1 = { locals := locs1, globals := g, mem := m, stack := [] } := by
    simp [boolToU32] at hbr; exact step_nil hbr
  have heval := ifElse_normal hfb.1 hcont
  rw [hfb.2] at heval
  obtain ⟨fuel, _, heval⟩ := step_localGet heval; rw [h1_9] at heval
  obtain ⟨fuel, _, heval⟩ := step_i32Const heval
  obtain ⟨fuel, _, heval⟩ := step_i32Add heval
  obtain ⟨fuel, _, heval⟩ := step_globalSet heval
  let g1 := setAt g 2 (id + 1)
  obtain ⟨fuel, _, heval⟩ := step_i32Const heval
  obtain ⟨fuel, _, heval⟩ := step_localGet heval; rw [h1_9] at heval
  obtain ⟨fuel, _, heval⟩ := step_i32Const heval
  obtain ⟨fuel, _, heval⟩ := step_i32Shl heval
  obtain ⟨fuel, _, heval⟩ := step_i32Add heval
  obtain ⟨fuel, _, heval⟩ := step_localSet heval
  have hsh4 : ((4 : UInt32) &&& 31) = 4 := rfl
  try rw [hsh4] at heval
  generalize hlocs2 : setAt locs1 8 ((0x05000000 : UInt32) + (id <<< 4)) = locs2 at heval
  have h2_8 : locs2 8 = levelAddr id := by rw [← hlocs2]; simp [setAt, levelAddr]
  have h2_9 : locs2 9 = id := by rw [← hlocs2]; simp [setAt, h1_9]
  have h2_0 : locs2 0 = tag := by rw [← hlocs2]; simp [setAt, h1_0]
  have h2_1 : locs2 1 = a := by rw [← hlocs2]; simp [setAt, h1_1]
  have h2_2 : locs2 2 = b := by rw [← hlocs2]; simp [setAt, h1_2]
  have h2_3 : locs2 3 = h := by rw [← hlocs2]; simp [setAt, h1_3]
  have h2_4 : locs2 4 = g 18 := by rw [← hlocs2]; simp [setAt, h1_4]
  have h2_6 : locs2 6 = lvlHtAddr htSlot := by rw [← hlocs2]; simp [setAt, h1_6]
  -- Store 1: tag at levelAddr id
  obtain ⟨fuel, _, heval⟩ := step_localGet heval; rw [h2_8] at heval
  obtain ⟨fuel, _, heval⟩ := step_localGet heval; rw [h2_0] at heval
  obtain ⟨fuel, ea1, m1, _, hea1, hst1, heval⟩ := step_i32Store heval
  rw [effectiveAddr_zero] at hea1; cases hea1
  -- Store 2: a at levelAddr id + 4
  obtain ⟨fuel, _, heval⟩ := step_localGet heval; rw [h2_8] at heval
  obtain ⟨fuel, _, heval⟩ := step_i32Const heval
  obtain ⟨fuel, _, heval⟩ := step_i32Add heval
  obtain ⟨fuel, _, heval⟩ := step_localGet heval; rw [h2_1] at heval
  obtain ⟨fuel, ea2, m2, _, hea2, hst2, heval⟩ := step_i32Store heval
  rw [effectiveAddr_zero] at hea2; cases hea2
  -- Store 3: b at levelAddr id + 8
  obtain ⟨fuel, _, heval⟩ := step_localGet heval; rw [h2_8] at heval
  obtain ⟨fuel, _, heval⟩ := step_i32Const heval
  obtain ⟨fuel, _, heval⟩ := step_i32Add heval
  obtain ⟨fuel, _, heval⟩ := step_localGet heval; rw [h2_2] at heval
  obtain ⟨fuel, ea3, m3, _, hea3, hst3, heval⟩ := step_i32Store heval
  rw [effectiveAddr_zero] at hea3; cases hea3
  -- Store 4: h at levelAddr id + 12
  obtain ⟨fuel, _, heval⟩ := step_localGet heval; rw [h2_8] at heval
  obtain ⟨fuel, _, heval⟩ := step_i32Const heval
  obtain ⟨fuel, _, heval⟩ := step_i32Add heval
  obtain ⟨fuel, _, heval⟩ := step_localGet heval; rw [h2_3] at heval
  obtain ⟨fuel, ea4, m4, _, hea4, hst4, heval⟩ := step_i32Store heval
  rw [effectiveAddr_zero] at hea4; cases hea4
  -- Helper: m4 agrees with m on `0x37400000..0x37500000` (level_has_param)
  have hidLt' : id.toNat < 1048574 := hidLt
  have hidAddr := levelAddr_toNat id hidLt
  have hid4 : (levelAddr id + 4).toNat = 0x05000000 + id.toNat * 16 + 4 := by
    rw [UInt32.toNat_add, hidAddr]; have : (4 : UInt32).toNat = 4 := rfl; omega
  have hid8 : (levelAddr id + 8).toNat = 0x05000000 + id.toNat * 16 + 8 := by
    rw [UInt32.toNat_add, hidAddr]; have : (8 : UInt32).toNat = 8 := rfl; omega
  have hid12 : (levelAddr id + 12).toNat = 0x05000000 + id.toNat * 16 + 12 := by
    rw [UInt32.toNat_add, hidAddr]; have : (12 : UInt32).toNat = 12 := rfl; omega
  have hm4Hp : ∀ x : UInt32, x.toNat < Kernel.levelMaxEntries →
      m4.read8 ((0x37400000 : UInt32) + x) = m.read8 ((0x37400000 : UInt32) + x) := by
    intro x hx
    have hxa : ((0x37400000 : UInt32) + x).toNat = 0x37400000 + x.toNat := by
      rw [UInt32.toNat_add]; have hb : (0x37400000 : UInt32).toNat = 0x37400000 := by decide
      rw [hb]; unfold Kernel.levelMaxEntries at hx; omega
    have h4 := ByteMem.read8_store32_disjoint (a := (0x37400000 : UInt32) + x) hst4 (by omega) (by omega)
    have h3 := ByteMem.read8_store32_disjoint (a := (0x37400000 : UInt32) + x) hst3 (by omega) (by omega)
    have h2 := ByteMem.read8_store32_disjoint (a := (0x37400000 : UInt32) + x) hst2 (by omega) (by omega)
    have h1 := ByteMem.read8_store32_disjoint (a := (0x37400000 : UInt32) + x) hst1 (by omega) (by omega)
    rw [h4, h3, h2, h1]
  -- Compute `has_param` via nested `ifElse .i32`
  obtain ⟨fuel, _, heval⟩ := step_localGet heval; rw [h2_9] at heval
  obtain ⟨fuel, _, heval⟩ := step_localGet heval; rw [h2_0] at heval
  obtain ⟨fuel, _, heval⟩ := step_i32Const heval
  obtain ⟨fuel, _, heval⟩ := step_i32Eq heval
  obtain ⟨fb1, f1, cb1, stHp, _, _, hbr1, hcont1⟩ := step_ifElse heval
  -- Regardless of which tag ∈ {1,2,3,4}, compute `hpVal` and prove `stHp` is `.normal` with `hpVal :: id :: []`
  have hHpRes : ∃ hpVal : UInt32,
      cb1 = .normal ∧
      stHp = { locals := locs2, globals := g1, mem := m4, stack := [hpVal, id] } ∧
      (((hpVal &&& 0xFF).toUInt8) != 0) = newLvl.hasParam := by
    rcases hspec with ⟨rfl, haV, rfl⟩ | ⟨rfl, haV, hbV, rfl⟩ | ⟨rfl, haV, hbV, rfl⟩ | ⟨rfl, rfl⟩
    · -- tag = 1 (succ)
      simp only [show ((1 : UInt32) == 4) = false by decide, boolToU32] at hbr1
      obtain ⟨fb1, _, hbr1⟩ := step_localGet hbr1; rw [h2_0] at hbr1
      obtain ⟨fb1, _, hbr1⟩ := step_i32Const hbr1
      obtain ⟨fb1, _, hbr1⟩ := step_i32Eq hbr1
      obtain ⟨fb2, f2, cb2, stHp2, _, _, hbr2, hcont2⟩ := step_ifElse hbr1
      simp only [beq_self_eq_true, boolToU32, show ((1 : UInt32) != 0) = true by decide, ↓reduceIte] at hbr2
      obtain ⟨fb2, _, hbr2⟩ := step_localGet hbr2; rw [h2_1] at hbr2
      obtain ⟨fb2, eaA, _, heaA, hbr2⟩ := step_i32Load8U hbr2
      have haLt : a.toNat < Kernel.levelMaxEntries := Nat.lt_of_lt_of_le (A.lvl_valid_lt a haV) A.lvl_cnt_bound
      have heaA' : eaA = (0x37400000 : UInt32) + a := by
        have := effectiveAddr_of_lt a 0x37400000 (by
          have : (0x37400000 : UInt32).toNat = 0x37400000 := by decide
          unfold Kernel.levelMaxEntries at haLt; omega)
        rw [this] at heaA; injection heaA with heaA; exact heaA.symm
      subst heaA'
      obtain ⟨hcb2, rfl⟩ := step_nil hbr2
      have hbr1 := ifElse_normal hcb2 hcont2
      obtain ⟨hcb1, rfl⟩ := step_nil hbr1
      refine ⟨(m4.read8 ((0x37400000 : UInt32) + a)).toUInt32, hcb1, rfl, ?_⟩
      rw [hm4Hp a haLt, u8_toUInt32_and_ff]
      exact A.lvl_has_param a haV
    · -- tag = 2 (max)
      simp only [show ((2 : UInt32) == 4) = false by decide, boolToU32] at hbr1
      obtain ⟨fb1, _, hbr1⟩ := step_localGet hbr1; rw [h2_0] at hbr1
      obtain ⟨fb1, _, hbr1⟩ := step_i32Const hbr1
      obtain ⟨fb1, _, hbr1⟩ := step_i32Eq hbr1
      obtain ⟨fb2, f2, cb2, stHp2, _, _, hbr2, hcont2⟩ := step_ifElse hbr1
      simp only [show ((2 : UInt32) == 1) = false by decide, boolToU32] at hbr2
      obtain ⟨fb2, _, hbr2⟩ := step_localGet hbr2; rw [h2_0] at hbr2
      obtain ⟨fb2, _, hbr2⟩ := step_i32Const hbr2
      obtain ⟨fb2, _, hbr2⟩ := step_i32Eq hbr2
      obtain ⟨fb2, _, hbr2⟩ := step_localGet hbr2; rw [h2_0] at hbr2
      obtain ⟨fb2, _, hbr2⟩ := step_i32Const hbr2
      obtain ⟨fb2, _, hbr2⟩ := step_i32Eq hbr2
      obtain ⟨fb2, _, hbr2⟩ := step_i32Or hbr2
      obtain ⟨fb3, f3, cb3, stHp3, _, _, hbr3, hcont3⟩ := step_ifElse hbr2
      simp only [beq_self_eq_true, show ((2 : UInt32) == 3) = false by decide, boolToU32,
        ↓reduceIte] at hbr3
      obtain ⟨fb3, _, hbr3⟩ := step_localGet hbr3; rw [h2_1] at hbr3
      obtain ⟨fb3, eaA, _, heaA, hbr3⟩ := step_i32Load8U hbr3
      obtain ⟨fb3, _, hbr3⟩ := step_localGet hbr3; rw [h2_2] at hbr3
      obtain ⟨fb3, eaB, _, heaB, hbr3⟩ := step_i32Load8U hbr3
      obtain ⟨fb3, _, hbr3⟩ := step_i32Or hbr3
      obtain ⟨hcb3, rfl⟩ := step_nil hbr3
      have haLt : a.toNat < Kernel.levelMaxEntries := Nat.lt_of_lt_of_le (A.lvl_valid_lt a haV) A.lvl_cnt_bound
      have hbLt : b.toNat < Kernel.levelMaxEntries := Nat.lt_of_lt_of_le (A.lvl_valid_lt b hbV) A.lvl_cnt_bound
      have heaA' : eaA = (0x37400000 : UInt32) + a := by
        have := effectiveAddr_of_lt a 0x37400000 (by
          have : (0x37400000 : UInt32).toNat = 0x37400000 := by decide
          unfold Kernel.levelMaxEntries at haLt; omega)
        rw [this] at heaA; injection heaA with heaA; exact heaA.symm
      have heaB' : eaB = (0x37400000 : UInt32) + b := by
        have := effectiveAddr_of_lt b 0x37400000 (by
          have : (0x37400000 : UInt32).toNat = 0x37400000 := by decide
          unfold Kernel.levelMaxEntries at hbLt; omega)
        rw [this] at heaB; injection heaB with heaB; exact heaB.symm
      subst heaA'; subst heaB'
      have hbr2 := ifElse_normal hcb3 hcont3
      obtain ⟨hcb2, rfl⟩ := step_nil hbr2
      have hbr1 := ifElse_normal hcb2 hcont2
      obtain ⟨hcb1, rfl⟩ := step_nil hbr1
      refine ⟨(m4.read8 ((0x37400000 : UInt32) + a)).toUInt32 ||| (m4.read8 ((0x37400000 : UInt32) + b)).toUInt32,
        hcb1, rfl, ?_⟩
      rw [hm4Hp a haLt, hm4Hp b hbLt, u8_or_bne_zero, A.lvl_has_param a haV, A.lvl_has_param b hbV]; rfl
    · -- tag = 3 (imax)
      simp only [show ((3 : UInt32) == 4) = false by decide, boolToU32] at hbr1
      obtain ⟨fb1, _, hbr1⟩ := step_localGet hbr1; rw [h2_0] at hbr1
      obtain ⟨fb1, _, hbr1⟩ := step_i32Const hbr1
      obtain ⟨fb1, _, hbr1⟩ := step_i32Eq hbr1
      obtain ⟨fb2, f2, cb2, stHp2, _, _, hbr2, hcont2⟩ := step_ifElse hbr1
      simp only [show ((3 : UInt32) == 1) = false by decide, boolToU32] at hbr2
      obtain ⟨fb2, _, hbr2⟩ := step_localGet hbr2; rw [h2_0] at hbr2
      obtain ⟨fb2, _, hbr2⟩ := step_i32Const hbr2
      obtain ⟨fb2, _, hbr2⟩ := step_i32Eq hbr2
      obtain ⟨fb2, _, hbr2⟩ := step_localGet hbr2; rw [h2_0] at hbr2
      obtain ⟨fb2, _, hbr2⟩ := step_i32Const hbr2
      obtain ⟨fb2, _, hbr2⟩ := step_i32Eq hbr2
      obtain ⟨fb2, _, hbr2⟩ := step_i32Or hbr2
      obtain ⟨fb3, f3, cb3, stHp3, _, _, hbr3, hcont3⟩ := step_ifElse hbr2
      simp only [show ((3 : UInt32) == 2) = false by decide, beq_self_eq_true, boolToU32,
        ↓reduceIte] at hbr3
      obtain ⟨fb3, _, hbr3⟩ := step_localGet hbr3; rw [h2_1] at hbr3
      obtain ⟨fb3, eaA, _, heaA, hbr3⟩ := step_i32Load8U hbr3
      obtain ⟨fb3, _, hbr3⟩ := step_localGet hbr3; rw [h2_2] at hbr3
      obtain ⟨fb3, eaB, _, heaB, hbr3⟩ := step_i32Load8U hbr3
      obtain ⟨fb3, _, hbr3⟩ := step_i32Or hbr3
      obtain ⟨hcb3, rfl⟩ := step_nil hbr3
      have haLt : a.toNat < Kernel.levelMaxEntries := Nat.lt_of_lt_of_le (A.lvl_valid_lt a haV) A.lvl_cnt_bound
      have hbLt : b.toNat < Kernel.levelMaxEntries := Nat.lt_of_lt_of_le (A.lvl_valid_lt b hbV) A.lvl_cnt_bound
      have heaA' : eaA = (0x37400000 : UInt32) + a := by
        have := effectiveAddr_of_lt a 0x37400000 (by
          have : (0x37400000 : UInt32).toNat = 0x37400000 := by decide
          unfold Kernel.levelMaxEntries at haLt; omega)
        rw [this] at heaA; injection heaA with heaA; exact heaA.symm
      have heaB' : eaB = (0x37400000 : UInt32) + b := by
        have := effectiveAddr_of_lt b 0x37400000 (by
          have : (0x37400000 : UInt32).toNat = 0x37400000 := by decide
          unfold Kernel.levelMaxEntries at hbLt; omega)
        rw [this] at heaB; injection heaB with heaB; exact heaB.symm
      subst heaA'; subst heaB'
      have hbr2 := ifElse_normal hcb3 hcont3
      obtain ⟨hcb2, rfl⟩ := step_nil hbr2
      have hbr1 := ifElse_normal hcb2 hcont2
      obtain ⟨hcb1, rfl⟩ := step_nil hbr1
      refine ⟨(m4.read8 ((0x37400000 : UInt32) + a)).toUInt32 ||| (m4.read8 ((0x37400000 : UInt32) + b)).toUInt32,
        hcb1, rfl, ?_⟩
      rw [hm4Hp a haLt, hm4Hp b hbLt, u8_or_bne_zero, A.lvl_has_param a haV, A.lvl_has_param b hbV]; rfl
    · -- tag = 4 (param)
      simp only [beq_self_eq_true, boolToU32, show ((1 : UInt32) != 0) = true by decide, ↓reduceIte] at hbr1
      obtain ⟨fb1, _, hbr1⟩ := step_i32Const hbr1
      obtain ⟨hcb1, rfl⟩ := step_nil hbr1
      exact ⟨1, hcb1, rfl, by simp [VLevel.hasParam]⟩
  obtain ⟨hpVal, hcb1, hstHpEq, hhpSpec⟩ := hHpRes
  have heval := ifElse_normal hcb1 hcont1
  rw [hstHpEq] at heval
  -- Store 5: `store8 (0x37400000 + id) hpVal`
  obtain ⟨f1, ea5, m5, _, hea5, hst5, heval⟩ := step_i32Store8 heval
  have hea5' : ea5 = (0x37400000 : UInt32) + id := by
    have := effectiveAddr_of_lt id 0x37400000 (by
      have hb : (0x37400000 : UInt32).toNat = 0x37400000 := by decide
      rw [hb]; omega)
    rw [this] at hea5; injection hea5 with hea5; exact hea5.symm
  subst hea5'
  -- Check rehash condition: `((id + 1) <<< 1) >= g 18 && g 18 < 0x1FFFFF` is false!
  obtain ⟨f1, _, heval⟩ := step_globalGet heval
  have hg1_2 : g1 2 = id + 1 := by simp [g1, setAt]
  rw [hg1_2] at heval
  obtain ⟨f1, _, heval⟩ := step_i32Const heval
  obtain ⟨f1, _, heval⟩ := step_i32Shl heval
  have hsh1 : ((1 : UInt32) &&& 31) = 1 := rfl
  try rw [hsh1] at heval
  obtain ⟨f1, _, heval⟩ := step_localGet heval; rw [h2_4] at heval
  obtain ⟨f1, _, heval⟩ := step_i32GeU heval
  obtain ⟨f1, _, heval⟩ := step_localGet heval; rw [h2_4] at heval
  obtain ⟨f1, _, heval⟩ := step_i32Const heval
  obtain ⟨f1, _, heval⟩ := step_i32LtU heval
  obtain ⟨f1, _, heval⟩ := step_i32And heval
  have hgeFalse : decide ((id + 1) <<< 1 ≥ g 18) = false := by
    rw [decide_eq_false_iff_not]
    intro hge
    have h1 := UInt32.le_iff_toNat_le.mp hge
    have h2 := UInt32.lt_iff_toNat_lt.mp hnoRehash
    change (g 18).toNat ≤ ((g 2 + 1) <<< 1).toNat at h1
    omega
  rw [hgeFalse] at heval
  have hzeroAnd : (boolToU32 false &&& boolToU32 (decide (g 18 < 0x1FFFFF))) = 0 := by
    simp [boolToU32]
  rw [hzeroAnd] at heval
  obtain ⟨fbR, fR, cbR, stR, _, _, hbrR, hcontR⟩ := step_ifElse heval
  simp only [bne_self_eq_false] at hbrR
  -- Else branch: `store32 (lvlHtAddr htSlot) id`
  obtain ⟨fbR, _, hbrR⟩ := step_localGet hbrR; rw [h2_6] at hbrR
  obtain ⟨fbR, _, hbrR⟩ := step_localGet hbrR; rw [h2_9] at hbrR
  obtain ⟨fbR, ea6, m6, _, hea6, hst6, hbrR⟩ := step_i32Store hbrR
  rw [effectiveAddr_zero] at hea6; cases hea6
  obtain ⟨hcbR, rfl⟩ := step_nil hbrR
  have heval := ifElse_normal hcbR hcontR
  obtain ⟨fR, _, heval⟩ := step_localGet heval; rw [h2_9] at heval
  obtain ⟨hcRet, rfl⟩ := step_ret heval
  exact ⟨hcRet, rfl, rfl, m1, m2, m3, m4, m5, hpVal, hst1, hst2, hst3, hst4, hst5, hst6, hhpSpec⟩

/-- Loop induction for `$level_intern` MISS path: probes `j, j+1, ..., k`, hitting `0` at `k`
  and executing `levelInternAllocBranch`. -/
theorem eval_level_intern_miss_loop {m : ByteMem} {g : Nat → UInt32}
    {env : VEnv} {lctx : VLctx} (A : ArenaValid m g env lctx)
    (tag a b : UInt32) {newLvl : VLevel} (hspec : ValidNewLevel A tag a b newLvl)
    (k : Nat)
    (hpre : ∀ j : Nat, j < k →
      let r := m.read32 (lvlHtAddr (levelProbeChain g tag a b j))
      r ≠ 0 ∧ ¬(m.read32 (levelAddr r) = tag ∧ m.read32 (levelAddr r + 4) = a ∧ m.read32 (levelAddr r + 8) = b))
    (hzeroK : m.read32 (lvlHtAddr (levelProbeChain g tag a b k)) = 0)
    (hidLt : (g 2).toNat < Kernel.levelMaxEntries)
    (hnoRehash : ((g 2 + 1) <<< 1) < g 18) :
    ∀ (fuel : Nat) (j : Nat), j ≤ k →
    ∀ (locs : Nat → UInt32) (c : Control) (st' : ByteState),
      locs 0 = tag → locs 1 = a → locs 2 = b →
      locs 4 = g 18 → locs 5 = levelProbeChain g tag a b j →
      byteEvalInstr verticalEnv fuel (.loop .empty levelInternLoopBody)
        { locals := locs, globals := g, mem := m, stack := [] } = .ok c st' →
      c = .ret ∧ st'.stack = [g 2] ∧ st'.globals = setAt g 2 (g 2 + 1) ∧
      ∃ m1 m2 m3 m4 m5 hpVal hVal,
        m.store32 (levelAddr (g 2)) tag = some m1 ∧
        m1.store32 (levelAddr (g 2) + 4) a = some m2 ∧
        m2.store32 (levelAddr (g 2) + 8) b = some m3 ∧
        m3.store32 (levelAddr (g 2) + 12) hVal = some m4 ∧
        m4.store8 ((0x37400000 : UInt32) + g 2) hpVal = some m5 ∧
        m5.store32 (lvlHtAddr (levelProbeChain g tag a b k)) (g 2) = some st'.mem ∧
        (((hpVal &&& 0xFF).toUInt8) != 0) = newLvl.hasParam := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro j hjk locs c st' hl0 hl1 hl2 hl4 hl5 heval
    obtain ⟨fb, cb, st1, hlt1, hbody, hpost⟩ := step_loop_instr heval
    obtain ⟨fb, _, hbody⟩ := step_i32Const hbody
    obtain ⟨fb, _, hbody⟩ := step_localGet hbody; rw [hl5] at hbody
    obtain ⟨fb, _, hbody⟩ := step_i32Const hbody
    obtain ⟨fb, _, hbody⟩ := step_i32Shl hbody
    obtain ⟨fb, _, hbody⟩ := step_i32Add hbody
    obtain ⟨fb, _, hbody⟩ := step_localSet hbody
    let slot := levelProbeChain g tag a b j
    have hsh2 : ((2 : UInt32) &&& 31) = 2 := rfl
    try rw [hsh2] at hbody
    generalize hlocs1 : setAt locs 6 ((0x06000000 : UInt32) + (levelProbeChain g tag a b j <<< 2)) = locs1 at hbody
    have h1_6 : locs1 6 = lvlHtAddr slot := by rw [← hlocs1]; simp [setAt, lvlHtAddr, slot]
    have h1_0 : locs1 0 = tag := by rw [← hlocs1]; simp [setAt, hl0]
    have h1_1 : locs1 1 = a := by rw [← hlocs1]; simp [setAt, hl1]
    have h1_2 : locs1 2 = b := by rw [← hlocs1]; simp [setAt, hl2]
    have h1_4 : locs1 4 = g 18 := by rw [← hlocs1]; simp [setAt, hl4]
    have h1_5 : locs1 5 = slot := by rw [← hlocs1]; simp [setAt, hl5, slot]
    obtain ⟨fb, _, hbody⟩ := step_localGet hbody; rw [h1_6] at hbody
    obtain ⟨fb, _, hbody⟩ := step_i32Load0 hbody
    obtain ⟨fb, _, hbody⟩ := step_localSet hbody
    generalize hlocs2 : setAt locs1 7 (m.read32 (lvlHtAddr slot)) = locs2 at hbody
    have h2_7 : locs2 7 = m.read32 (lvlHtAddr slot) := by rw [← hlocs2]; simp [setAt]
    have h2_6 : locs2 6 = lvlHtAddr slot := by rw [← hlocs2]; simp [setAt, h1_6]
    have h2_0 : locs2 0 = tag := by rw [← hlocs2]; simp [setAt, h1_0]
    have h2_1 : locs2 1 = a := by rw [← hlocs2]; simp [setAt, h1_1]
    have h2_2 : locs2 2 = b := by rw [← hlocs2]; simp [setAt, h1_2]
    have h2_4 : locs2 4 = g 18 := by rw [← hlocs2]; simp [setAt, h1_4]
    have h2_5 : locs2 5 = slot := by rw [← hlocs2]; simp [setAt, h1_5]
    obtain ⟨fb, _, hbody⟩ := step_localGet hbody; rw [h2_7] at hbody
    obtain ⟨fb, _, hbody⟩ := step_i32Eqz hbody
    obtain ⟨fa, fRest, ca, stA, _, _, hbrA, hcontA⟩ := step_ifElse hbody
    by_cases hjkEq : j = k
    · -- At step `k`: `cur = 0`, enter `levelInternAllocBranch`!
      subst hjkEq
      have hz : m.read32 (lvlHtAddr slot) = 0 := hzeroK
      simp only [hz, beq_self_eq_true, boolToU32, show ((1 : UInt32) != 0) = true by decide, ↓reduceIte] at hbrA
      obtain ⟨hca, hstAStk, hstAGlb, m1, m2, m3, m4, m5, hpVal, h1, h2, h3, h4, h5, h6, hhp⟩ :=
        eval_level_intern_alloc_branch A hspec h2_0 h2_1 h2_2 rfl h2_4 h2_6
          (levelProbeChain_le g tag a b j) hidLt hnoRehash hbrA
      obtain ⟨hcbEq, hst1Eq⟩ := ifElse_ret hca hcontA
      subst hcbEq; subst hst1Eq
      rcases hpost with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _⟩ | ⟨_, hcEq, hstEq⟩
      · cases h0
      · cases h0
      · cases h0
      · subst hcEq; subst hstEq
        exact ⟨rfl, hstAStk, hstAGlb, m1, m2, m3, m4, m5, hpVal, locs2 3, h1, h2, h3, h4, h5, h6, hhp⟩
    · -- `j < k`: `cur ≠ 0` and `(tag, a, b)` does NOT match `cur`, advance to `j + 1`!
      have hlt : j < k := Nat.lt_of_le_of_ne hjk hjkEq
      have ⟨hne0, hnomatch⟩ := hpre j hlt
      have hbeqz : (m.read32 (lvlHtAddr slot) == 0) = false := beq_false_of_ne hne0
      simp only [hbeqz, boolToU32] at hbrA
      obtain ⟨hca, hstAEq⟩ := step_nil hbrA
      have hbody := ifElse_normal hca hcontA
      rw [hstAEq] at hbody
      obtain ⟨fRest, _, hbody⟩ := step_i32Const hbody
      obtain ⟨fRest, _, hbody⟩ := step_localGet hbody; rw [h2_7] at hbody
      obtain ⟨fRest, _, hbody⟩ := step_i32Const hbody
      obtain ⟨fRest, _, hbody⟩ := step_i32Shl hbody
      obtain ⟨fRest, _, hbody⟩ := step_i32Add hbody
      obtain ⟨fRest, _, hbody⟩ := step_localSet hbody
      let r := m.read32 (lvlHtAddr slot)
      have hsh4 : ((4 : UInt32) &&& 31) = 4 := rfl
      try rw [hsh4] at hbody
      generalize hlocs3 : setAt locs2 8 ((0x05000000 : UInt32) + (r <<< 4)) = locs3 at hbody
      have h3_8 : locs3 8 = levelAddr r := by rw [← hlocs3]; simp [setAt, levelAddr]
      have h3_0 : locs3 0 = tag := by rw [← hlocs3]; simp [setAt, h2_0]
      have h3_1 : locs3 1 = a := by rw [← hlocs3]; simp [setAt, h2_1]
      have h3_2 : locs3 2 = b := by rw [← hlocs3]; simp [setAt, h2_2]
      have h3_4 : locs3 4 = g 18 := by rw [← hlocs3]; simp [setAt, h2_4]
      have h3_5 : locs3 5 = slot := by rw [← hlocs3]; simp [setAt, h2_5]
      obtain ⟨fRest, _, hbody⟩ := step_localGet hbody; rw [h3_8] at hbody
      obtain ⟨fRest, _, hbody⟩ := step_i32Load0 hbody
      obtain ⟨fRest, _, hbody⟩ := step_localGet hbody; rw [h3_0] at hbody
      obtain ⟨fRest, _, hbody⟩ := step_i32Eq hbody
      obtain ⟨fRest, _, hbody⟩ := step_localGet hbody; rw [h3_8] at hbody
      obtain ⟨fRest, _, hbody⟩ := step_i32Const hbody
      obtain ⟨fRest, _, hbody⟩ := step_i32Add hbody
      obtain ⟨fRest, _, hbody⟩ := step_i32Load0 hbody
      obtain ⟨fRest, _, hbody⟩ := step_localGet hbody; rw [h3_1] at hbody
      obtain ⟨fRest, _, hbody⟩ := step_i32Eq hbody
      obtain ⟨fRest, _, hbody⟩ := step_localGet hbody; rw [h3_8] at hbody
      obtain ⟨fRest, _, hbody⟩ := step_i32Const hbody
      obtain ⟨fRest, _, hbody⟩ := step_i32Add hbody
      obtain ⟨fRest, _, hbody⟩ := step_i32Load0 hbody
      obtain ⟨fRest, _, hbody⟩ := step_localGet hbody; rw [h3_2] at hbody
      obtain ⟨fRest, _, hbody⟩ := step_i32Eq hbody
      obtain ⟨fRest, _, hbody⟩ := step_i32And hbody
      obtain ⟨fRest, _, hbody⟩ := step_i32And hbody
      rw [boolToU32_and, boolToU32_and] at hbody
      have hcondFalse : ((m.read32 (levelAddr r) == tag) &&
          ((m.read32 (levelAddr r + 4) == a) && (m.read32 (levelAddr r + 8) == b))) = false := by
        cases hcond : ((m.read32 (levelAddr r) == tag) &&
            ((m.read32 (levelAddr r + 4) == a) && (m.read32 (levelAddr r + 8) == b)))
        · rfl
        · simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          exact absurd ⟨hcond.1, hcond.2.1, hcond.2.2⟩ hnomatch
      rw [hcondFalse] at hbody
      obtain ⟨fm, fNext, cm, stM, _, _, hbrM, hcontM⟩ := step_ifElse hbody
      simp only [boolToU32] at hbrM
      obtain ⟨hcm, hstMEq⟩ := step_nil hbrM
      have hbody := ifElse_normal hcm hcontM
      rw [hstMEq] at hbody
      obtain ⟨fNext, _, hbody⟩ := step_localGet hbody; rw [h3_5] at hbody
      obtain ⟨fNext, _, hbody⟩ := step_i32Const hbody
      obtain ⟨fNext, _, hbody⟩ := step_i32Add hbody
      obtain ⟨fNext, _, hbody⟩ := step_localGet hbody; rw [h3_4] at hbody
      obtain ⟨fNext, _, hbody⟩ := step_i32And hbody
      obtain ⟨fNext, _, hbody⟩ := step_localSet hbody
      let nextRaw := (slot + 1) &&& g 18
      generalize hlocs4 : setAt locs3 5 nextRaw = locs4 at hbody
      have h4_5 : locs4 5 = nextRaw := by rw [← hlocs4]; simp [setAt]
      obtain ⟨fNext, _, hbody⟩ := step_localGet hbody; rw [h4_5] at hbody
      obtain ⟨fNext, _, hbody⟩ := step_i32Const hbody
      obtain ⟨fNext, _, hbody⟩ := step_i32Eq hbody
      obtain ⟨fw, fBr, cw, stW, _, _, hbrW, hcontW⟩ := step_ifElse hbody
      have hWrap : ∃ locs5 : Nat → UInt32,
          cw = .normal ∧ stW = { locals := locs5, globals := g, mem := m, stack := [] } ∧
          locs5 0 = tag ∧ locs5 1 = a ∧ locs5 2 = b ∧
          locs5 4 = g 18 ∧ locs5 5 = levelProbeChain g tag a b (j + 1) := by
        by_cases hwrap : (nextRaw == 0x1FFFFF) = true
        · simp only [hwrap, boolToU32, show ((1 : UInt32) != 0) = true by decide, ↓reduceIte] at hbrW
          obtain ⟨fw, _, hbrW⟩ := step_i32Const hbrW
          obtain ⟨fw, _, hbrW⟩ := step_localSet hbrW
          obtain ⟨hcw, hstWEq⟩ := step_nil hbrW
          refine ⟨setAt locs4 5 0, hcw, hstWEq, ?_, ?_, ?_, ?_, ?_⟩
          · rw [← hlocs4]; simp [setAt, h3_0]
          · rw [← hlocs4]; simp [setAt, h3_1]
          · rw [← hlocs4]; simp [setAt, h3_2]
          · rw [← hlocs4]; simp [setAt, h3_4]
          · simp [setAt, levelProbeChain, levelNextSlot, nextRaw, slot, hwrap]
        · have hwf : (nextRaw == 0x1FFFFF) = false := Bool.eq_false_iff.mpr hwrap
          simp only [hwf, boolToU32] at hbrW
          obtain ⟨hcw, hstWEq⟩ := step_nil hbrW
          refine ⟨locs4, hcw, hstWEq, ?_, ?_, ?_, ?_, ?_⟩
          · rw [← hlocs4]; simp [setAt, h3_0]
          · rw [← hlocs4]; simp [setAt, h3_1]
          · rw [← hlocs4]; simp [setAt, h3_2]
          · rw [← hlocs4]; simp [setAt, h3_4]
          · rw [← hlocs4]; simp [setAt, levelProbeChain, levelNextSlot, nextRaw, slot, hwf]
      obtain ⟨locs5, hcw, hstWEq, h5_0, h5_1, h5_2, h5_4, h5_5⟩ := hWrap
      have hbody := ifElse_normal hcw hcontW
      rw [hstWEq] at hbody
      obtain ⟨hcbBr, hst1Eq⟩ := step_br hbody
      rcases hpost with ⟨h0, _⟩ | ⟨_, hre⟩ | ⟨_, h0, _⟩ | ⟨h0, _⟩
      · cases hcbBr ▸ h0
      · rw [hst1Eq] at hre
        exact ih _ (by omega) (j + 1) (by omega) locs5 c st' h5_0 h5_1 h5_2 h5_4 h5_5 hre
      · cases hcbBr ▸ h0
      · cases hcbBr ▸ h0

/--
**Flagship Theorem (`level_intern_miss_sound`)**:
On a cache MISS in the Level Hash Table (non-full, no rehash), real compiled Wasm32
`$level_intern(tag, a, b)` (func 29) over `Wasm.ByteMem` allocates `id = g 2`, writes
the new level node & `level_has_param` byte, inserts `id` into the Level HT, bumps
`g 2 := id + 1`, returns `[id]`, and **preserves `ArenaValid`** with `denoteLevel' id = newLvl`!
-/
theorem level_intern_miss_sound {fuel : Nat} {m m' : ByteMem} {g g' : Nat → UInt32}
    {env : VEnv} {lctx : VLctx} (A : ArenaValid m g env lctx)
    {tag a b : UInt32} {rets : List UInt32} {newLvl : VLevel}
    (hspec : ValidNewLevel A tag a b newLvl)
    (hmiss : levelInternMiss m g tag a b)
    (hidLt : (g 2).toNat < Kernel.levelMaxEntries)
    (hnoRehash : ((g 2 + 1) <<< 1) < g 18)
    (hconstList : ∀ e, A.exprValid e → ∀ n ls, A.denoteExpr e = .const n ls →
      let bOff := m.read32 (exprAddr e + 8)
      let cLen := m.read32 (exprAddr e + 12)
      cLen.toNat = 0 ∨
        (0x06800000 ≤ bOff.toNat ∧ bOff.toNat + cLen.toNat * 4 ≤ 0x36000000 ∧
         ∀ l ∈ readU32ListFrom m bOff 0 cLen.toNat, l ≠ g 2))
    (hdeclList : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat →
      let did := m.read32 (envHtAddr slot)
      did ≠ 0 →
        let daddr := declAddr did
        let off := m.read32 (daddr + 8)
        let len := (m.read32 (daddr + 12)).toNat
        len = 0 ∨ (0x06800000 ≤ off.toNat ∧ off.toNat + len * 4 ≤ 0x36000000))
    (hSortL1Fresh : (g 2).toNat < 256 →
      (m.read32 (sortL1Addr (g 2)) == 1 || m.read32 (sortL1Addr (g 2)) == (g 14 <<< 1)) = false)
    (hExec : byteExecRaw verticalEnv fuel rawBody_level_intern [tag, a, b] g m =
               some (rets, g', m')) :
    rets = [g 2] ∧ g' = setAt g 2 (g 2 + 1) ∧
    ∃ A' : ArenaValid m' g' env lctx,
      A'.lvlValid (g 2) ∧ A'.denoteLevel (g 2) = newLvl ∧
      (∀ l, A.lvlValid l → A'.lvlValid l ∧ A'.denoteLevel l = A.denoteLevel l) ∧
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr := by
  obtain ⟨k, hpre, hzeroK⟩ := hmiss
  obtain ⟨c, st', hc, heval, hstk, hglb, hmem⟩ := byteExecRaw_inv decode_level_intern_full hExec
  -- Step 1: two calls to `$hash_mix` (func 20)
  obtain ⟨fuel, _, heval⟩ := step_localGet heval
  obtain ⟨fuel, _, heval⟩ := step_localGet heval
  have hhmEnv : verticalEnv 20 = some { numParams := 2, numResults := 1, rawBytes := rawBody_hash_mix } := rfl
  obtain ⟨fc1, f1, args1, cs1, resSt1, ret1, cc1, _, _, hpop1, _, hcall1, htake1, heval⟩ :=
    step_call hhmEnv decode_hash_mix heval
  simp only [popArgs, initLocals, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hpop1
  cases hpop1
  obtain ⟨_, hstk1, hglb1, hmem1⟩ := eval_hash_mix_exact hcall1
  rw [hstk1] at htake1; simp only [takeResults] at htake1; cases htake1
  rw [hglb1, hmem1] at heval; dsimp only [List.append] at heval
  obtain ⟨f1, _, heval⟩ := step_localSet heval
  generalize hlocs1 : setAt (initLocals [tag, a, b]) 3 (hashMixVal tag a) = locs1 at heval
  obtain ⟨f1, _, heval⟩ := step_localGet heval
  obtain ⟨f1, _, heval⟩ := step_localGet heval
  have hl1_3 : locs1 3 = hashMixVal tag a := by rw [← hlocs1]; simp [setAt]
  have hl1_2 : locs1 2 = b := by rw [← hlocs1]; simp [setAt, initLocals]
  rw [hl1_3, hl1_2] at heval
  obtain ⟨fc2, f2, args2, cs2, resSt2, ret2, cc2, _, _, hpop2, _, hcall2, htake2, heval⟩ :=
    step_call hhmEnv decode_hash_mix heval
  simp only [popArgs] at hpop2; cases hpop2
  obtain ⟨_, hstk2, hglb2, hmem2⟩ := eval_hash_mix_exact hcall2
  rw [hstk2] at htake2; simp only [takeResults] at htake2; cases htake2
  rw [hglb2, hmem2] at heval; dsimp only [List.append] at heval
  obtain ⟨f2, _, heval⟩ := step_localSet heval
  let hval := hashMixVal (hashMixVal tag a) b
  generalize hlocs2 : setAt locs1 3 hval = locs2 at heval
  obtain ⟨f2, _, heval⟩ := step_globalGet heval
  obtain ⟨f2, _, heval⟩ := step_localSet heval
  generalize hlocs3 : setAt locs2 4 (g 18) = locs3 at heval
  obtain ⟨f2, _, heval⟩ := step_localGet heval
  obtain ⟨f2, _, heval⟩ := step_localGet heval
  have hl3_3 : locs3 3 = hval := by rw [← hlocs3, ← hlocs2]; simp [setAt]
  have hl3_4 : locs3 4 = g 18 := by rw [← hlocs3]; simp [setAt]
  rw [hl3_3, hl3_4] at heval
  obtain ⟨f2, _, heval⟩ := step_i32And heval
  obtain ⟨f2, _, heval⟩ := step_localSet heval
  let s0 := hval &&& g 18
  generalize hlocs4 : setAt locs3 5 s0 = locs4 at heval
  obtain ⟨f2, _, heval⟩ := step_localGet heval
  have hl4_5 : locs4 5 = s0 := by rw [← hlocs4]; simp [setAt]
  rw [hl4_5] at heval
  obtain ⟨f2, _, heval⟩ := step_i32Const heval
  obtain ⟨f2, _, heval⟩ := step_i32Eq heval
  obtain ⟨fw, fLoop, cw, stW, _, _, hbrW, hcontW⟩ := step_ifElse heval
  have hInitSlot : ∃ locs5 : Nat → UInt32,
      cw = .normal ∧ stW = { locals := locs5, globals := g, mem := m, stack := [] } ∧
      locs5 0 = tag ∧ locs5 1 = a ∧ locs5 2 = b ∧
      locs5 4 = g 18 ∧ locs5 5 = levelProbeChain g tag a b 0 := by
    by_cases hwrap : (s0 == 0x1FFFFF) = true
    · simp only [hwrap, boolToU32, show ((1 : UInt32) != 0) = true by decide, ↓reduceIte] at hbrW
      obtain ⟨fw, _, hbrW⟩ := step_i32Const hbrW
      obtain ⟨fw, _, hbrW⟩ := step_localSet hbrW
      obtain ⟨hcw, hstWEq⟩ := step_nil hbrW
      refine ⟨setAt locs4 5 0, hcw, hstWEq, ?_, ?_, ?_, ?_, ?_⟩
      · rw [← hlocs4, ← hlocs3, ← hlocs2, ← hlocs1]; simp [setAt, initLocals]
      · rw [← hlocs4, ← hlocs3, ← hlocs2, ← hlocs1]; simp [setAt, initLocals]
      · rw [← hlocs4, ← hlocs3, ← hlocs2, ← hlocs1]; simp [setAt, initLocals]
      · rw [← hlocs4]; simp [setAt, hl3_4]
      · simp [setAt, levelProbeChain, levelHashSlot, s0, hval, hwrap]
    · have hwf : (s0 == 0x1FFFFF) = false := Bool.eq_false_iff.mpr hwrap
      simp only [hwf, boolToU32] at hbrW
      obtain ⟨hcw, hstWEq⟩ := step_nil hbrW
      refine ⟨locs4, hcw, hstWEq, ?_, ?_, ?_, ?_, ?_⟩
      · rw [← hlocs4, ← hlocs3, ← hlocs2, ← hlocs1]; simp [setAt, initLocals]
      · rw [← hlocs4, ← hlocs3, ← hlocs2, ← hlocs1]; simp [setAt, initLocals]
      · rw [← hlocs4, ← hlocs3, ← hlocs2, ← hlocs1]; simp [setAt, initLocals]
      · rw [← hlocs4]; simp [setAt, hl3_4]
      · rw [← hlocs4]; simp [setAt, levelProbeChain, levelHashSlot, s0, hval, hwf]
  obtain ⟨locs5, hcw, hstWEq, h5_0, h5_1, h5_2, h5_4, h5_5⟩ := hInitSlot
  have heval := ifElse_normal hcw hcontW
  rw [hstWEq] at heval
  obtain ⟨fL, fAfter, cL, stL, _, _, hloop, hcontL⟩ := step_loop_head heval
  obtain ⟨hcL, hstkL, hglbL, m1, m2, m3, m4, m5, hpVal, hVal, h1, h2, h3, h4, h5, h6, hhp⟩ :=
    eval_level_intern_miss_loop A tag a b hspec k hpre hzeroK hidLt hnoRehash
      fL 0 (Nat.zero_le k) locs5 cL stL h5_0 h5_1 h5_2 h5_4 h5_5 hloop
  rcases hcontL with ⟨hnorm, _⟩ | ⟨_, hcEq, hstEq⟩
  · cases hcL ▸ hnorm
  · subst hcEq; subst hstEq
    rw [hstkL] at hstk; subst hstk
    rw [hglbL] at hglb; subst hglb
    rw [hmem] at h6
    -- Now establish all disjointness & postcondition properties for `ArenaValid.extendLevel`!
    have hidLt' : (g 2).toNat < 1048574 := hidLt
    have hslotLe : (levelProbeChain g tag a b k).toNat ≤ (g 18).toNat := levelProbeChain_le g tag a b k
    have hslotMax : (levelProbeChain g tag a b k).toNat ≤ 0x1FFFFF := Nat.le_trans hslotLe A.lvl_ht_mask_le
    have hidAddr := levelAddr_toNat (g 2) hidLt
    have hhtAddr := lvlHtAddr_toNat (levelProbeChain g tag a b k) hslotMax
    have hid4 : (levelAddr (g 2) + 4).toNat = 0x05000000 + (g 2).toNat * 16 + 4 := by
      rw [UInt32.toNat_add, hidAddr]; have : (4 : UInt32).toNat = 4 := rfl; omega
    have hid8 : (levelAddr (g 2) + 8).toNat = 0x05000000 + (g 2).toNat * 16 + 8 := by
      rw [UInt32.toNat_add, hidAddr]; have : (8 : UInt32).toNat = 8 := rfl; omega
    have hid12 : (levelAddr (g 2) + 12).toNat = 0x05000000 + (g 2).toNat * 16 + 12 := by
      rw [UInt32.toNat_add, hidAddr]; have : (12 : UInt32).toNat = 12 := rfl; omega
    have hidHp : ((0x37400000 : UInt32) + g 2).toNat = 0x37400000 + (g 2).toNat := by
      rw [UInt32.toNat_add]; have hb : (0x37400000 : UInt32).toNat = 0x37400000 := by decide
      rw [hb]; omega
    have hagreeDisj : ∀ lo hi : Nat,
        ((levelAddr (g 2)).toNat + 16 ≤ lo ∨ hi ≤ (levelAddr (g 2)).toNat) →
        (0x37400000 + (g 2).toNat < lo ∨ hi ≤ 0x37400000 + (g 2).toNat) →
        ((lvlHtAddr (levelProbeChain g tag a b k)).toNat + 4 ≤ lo ∨ hi ≤ (lvlHtAddr (levelProbeChain g tag a b k)).toNat) →
        memAgreeOn m m' lo hi := by
      intro lo hi hdL hdHp hdHt
      have h01 := memAgreeOn_store32_disjoint (lo := lo) (hi := hi) h1 (by omega) (by omega)
      have h12 := memAgreeOn_store32_disjoint (lo := lo) (hi := hi) h2 (by omega) (by omega)
      have h23 := memAgreeOn_store32_disjoint (lo := lo) (hi := hi) h3 (by omega) (by omega)
      have h34 := memAgreeOn_store32_disjoint (lo := lo) (hi := hi) h4 (by omega) (by omega)
      have h45 := memAgreeOn_store8_disjoint (lo := lo) (hi := hi) h5 (by omega)
      have h56 := memAgreeOn_store32_disjoint (lo := lo) (hi := hi) h6 (by omega) (by omega)
      exact memAgreeOn_trans h01 (memAgreeOn_trans h12 (memAgreeOn_trans h23
        (memAgreeOn_trans h34 (memAgreeOn_trans h45 h56))))
    have hpostHt : memAgreeOn m m' 0x06800000 0x37400000 :=
      hagreeDisj 0x06800000 0x37400000 (by omega) (by omega) (by omega)
    have hsz : m'.sizeBytes = m.sizeBytes := by
      rw [store32_sizeBytes h6, store8_sizeBytes h5, store32_sizeBytes h4,
          store32_sizeBytes h3, store32_sizeBytes h2, store32_sizeBytes h1]
    have hNewTag : m'.read32 (levelAddr (g 2)) = tag := by
      have hdisj : memAgreeOn m1 m' (levelAddr (g 2)).toNat ((levelAddr (g 2)).toNat + 4) := by
        have h12 := memAgreeOn_store32_disjoint (lo := (levelAddr (g 2)).toNat) (hi := (levelAddr (g 2)).toNat + 4) h2 (by omega) (by omega)
        have h23 := memAgreeOn_store32_disjoint (lo := (levelAddr (g 2)).toNat) (hi := (levelAddr (g 2)).toNat + 4) h3 (by omega) (by omega)
        have h34 := memAgreeOn_store32_disjoint (lo := (levelAddr (g 2)).toNat) (hi := (levelAddr (g 2)).toNat + 4) h4 (by omega) (by omega)
        have h45 := memAgreeOn_store8_disjoint (lo := (levelAddr (g 2)).toNat) (hi := (levelAddr (g 2)).toNat + 4) h5 (by omega)
        have h56 := memAgreeOn_store32_disjoint (lo := (levelAddr (g 2)).toNat) (hi := (levelAddr (g 2)).toNat + 4) h6 (by omega) (by omega)
        exact memAgreeOn_trans h12 (memAgreeOn_trans h23 (memAgreeOn_trans h34 (memAgreeOn_trans h45 h56)))
      rw [← read32_eq_of_memAgreeOn hdisj (Nat.le_refl _) (Nat.le_refl _) (by omega)]
      exact read32_store32_self' h1 (by omega)
    have hNewA : m'.read32 (levelAddr (g 2) + 4) = a := by
      have hdisj : memAgreeOn m2 m' (levelAddr (g 2) + 4).toNat ((levelAddr (g 2) + 4).toNat + 4) := by
        have h23 := memAgreeOn_store32_disjoint (lo := (levelAddr (g 2) + 4).toNat) (hi := (levelAddr (g 2) + 4).toNat + 4) h3 (by omega) (by omega)
        have h34 := memAgreeOn_store32_disjoint (lo := (levelAddr (g 2) + 4).toNat) (hi := (levelAddr (g 2) + 4).toNat + 4) h4 (by omega) (by omega)
        have h45 := memAgreeOn_store8_disjoint (lo := (levelAddr (g 2) + 4).toNat) (hi := (levelAddr (g 2) + 4).toNat + 4) h5 (by omega)
        have h56 := memAgreeOn_store32_disjoint (lo := (levelAddr (g 2) + 4).toNat) (hi := (levelAddr (g 2) + 4).toNat + 4) h6 (by omega) (by omega)
        exact memAgreeOn_trans h23 (memAgreeOn_trans h34 (memAgreeOn_trans h45 h56))
      rw [← read32_eq_of_memAgreeOn hdisj (Nat.le_refl _) (Nat.le_refl _) (by omega)]
      exact read32_store32_self' h2 (by omega)
    have hNewB : m'.read32 (levelAddr (g 2) + 8) = b := by
      have hdisj : memAgreeOn m3 m' (levelAddr (g 2) + 8).toNat ((levelAddr (g 2) + 8).toNat + 4) := by
        have h34 := memAgreeOn_store32_disjoint (lo := (levelAddr (g 2) + 8).toNat) (hi := (levelAddr (g 2) + 8).toNat + 4) h4 (by omega) (by omega)
        have h45 := memAgreeOn_store8_disjoint (lo := (levelAddr (g 2) + 8).toNat) (hi := (levelAddr (g 2) + 8).toNat + 4) h5 (by omega)
        have h56 := memAgreeOn_store32_disjoint (lo := (levelAddr (g 2) + 8).toNat) (hi := (levelAddr (g 2) + 8).toNat + 4) h6 (by omega) (by omega)
        exact memAgreeOn_trans h34 (memAgreeOn_trans h45 h56)
      rw [← read32_eq_of_memAgreeOn hdisj (Nat.le_refl _) (Nat.le_refl _) (by omega)]
      exact read32_store32_self' h3 (by omega)
    have hNewHp : (m'.read8 ((0x37400000 : UInt32) + g 2) != 0) = newLvl.hasParam := by
      have h56 := ByteMem.read8_store32_disjoint (a := (0x37400000 : UInt32) + g 2) h6 (by omega) (by omega)
      rw [h56, read8_store8_self' h5]; exact hhp
    have hNewHt : ∀ slot : UInt32, slot.toNat ≤ (g 18).toNat →
        let cur := m'.read32 (lvlHtAddr slot)
        cur ≠ 0 → A.lvlValid cur ∨ cur = g 2 := by
      intro slot hs
      dsimp only
      by_cases hEq : slot = levelProbeChain g tag a b k
      · subst hEq
        rw [read32_store32_self' h6 (by omega)]
        intro _; exact Or.inr rfl
      · have hsMax : slot.toNat ≤ 0x1FFFFF := Nat.le_trans hs A.lvl_ht_mask_le
        have hsa := lvlHtAddr_toNat slot hsMax
        have hneNat : slot.toNat ≠ (levelProbeChain g tag a b k).toNat :=
          fun h => hEq (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))
        have hdisj := hagreeDisj (lvlHtAddr slot).toNat ((lvlHtAddr slot).toNat + 4)
          (by omega) (by omega) (by omega)
        rw [← read32_eq_of_memAgreeOn hdisj (Nat.le_refl _) (Nat.le_refl _) (by omega)]
        intro hne0; exact Or.inl (A.lvl_ht_sound slot hs hne0)
    let A' : ArenaValid m' (setAt g 2 (g 2 + 1)) env lctx :=
      ArenaValid.extendLevel A rfl hidLt hspec hsz
        (hagreeDisj 0x2C (levelAddr (g 2)).toNat (by omega) (by omega) (by omega))
        hpostHt
        (hagreeDisj 0x37400000 (0x37400000 + (g 2).toNat) (by omega) (by omega) (by omega))
        (hagreeDisj (0x37400000 + (g 2).toNat + 1) 0x5C000000 (by omega) (by omega) (by omega))
        (hagreeDisj 0x62000000 0x62800000 (by omega) (by omega) (by omega))
        (fun e he n ls hd => by
          rcases hconstList e he n ls hd with h0 | ⟨hlo, hhi, hneAll⟩
          · exact Or.inl h0
          · exact Or.inr ⟨(readU32ListFrom_eq_of_memAgreeOn hpostHt 0 _ hlo (by omega) (by decide)).symm, hneAll⟩)
        (fun slot hs hne => by
          rcases hdeclList slot hs hne with h0 | ⟨hlo, hhi⟩
          · exact Or.inl h0
          · exact Or.inr (readU32ListFrom_eq_of_memAgreeOn hpostHt 0 _ hlo (by omega) (by decide)).symm)
        hSortL1Fresh hNewTag hNewA hNewB hNewHp hNewHt
    refine ⟨rfl, rfl, A', Or.inr rfl, by simp [A', ArenaValid.extendLevel], ?_, rfl, rfl⟩
    intro l hl
    have hne : l ≠ g 2 := by
      have := A.lvl_valid_lt l hl; intro heq; rw [heq] at this; omega
    exact ⟨Or.inl hl, by simp [A', ArenaValid.extendLevel, hne]⟩

/--
  **Flagship Theorem (`level_mk_succ_miss_sound`)**:
  On a cache MISS in the Level Hash Table, real compiled Wasm32 `$level_mk_succ(l)` (func 30)
  over `Wasm.ByteMem` allocates `id = g 2`, returns `[id]`, and preserves `ArenaValid`
  with `denoteLevel' id = .succ (A.denoteLevel l)`!
-/
theorem level_mk_succ_miss_sound {fuel : Nat} {m m' : ByteMem} {g g' : Nat → UInt32}
    {env : VEnv} {lctx : VLctx} (A : ArenaValid m g env lctx)
    {l res : UInt32}
    (hlV : A.lvlValid l)
    (hmiss : levelInternMiss m g 1 l 0)
    (hidLt : (g 2).toNat < Kernel.levelMaxEntries)
    (hnoRehash : ((g 2 + 1) <<< 1) < g 18)
    (hconstList : ∀ e, A.exprValid e → ∀ n ls, A.denoteExpr e = .const n ls →
      let bOff := m.read32 (exprAddr e + 8)
      let cLen := m.read32 (exprAddr e + 12)
      cLen.toNat = 0 ∨
        (0x06800000 ≤ bOff.toNat ∧ bOff.toNat + cLen.toNat * 4 ≤ 0x36000000 ∧
         ∀ x ∈ readU32ListFrom m bOff 0 cLen.toNat, x ≠ g 2))
    (hdeclList : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat →
      let did := m.read32 (envHtAddr slot)
      did ≠ 0 →
        let daddr := declAddr did
        let off := m.read32 (daddr + 8)
        let len := (m.read32 (daddr + 12)).toNat
        len = 0 ∨ (0x06800000 ≤ off.toNat ∧ off.toNat + len * 4 ≤ 0x36000000))
    (hSortL1Fresh : (g 2).toNat < 256 →
      (m.read32 (sortL1Addr (g 2)) == 1 || m.read32 (sortL1Addr (g 2)) == (g 14 <<< 1)) = false)
    (hExec : byteExecRaw verticalEnv fuel rawBody_level_mk_succ [l] g m =
               some ([res], g', m')) :
    res = g 2 ∧ g' = setAt g 2 (g 2 + 1) ∧
    ∃ A' : ArenaValid m' g' env lctx,
      A'.lvlValid res ∧ A'.denoteLevel res = .succ (A.denoteLevel l) ∧
      (∀ x, A.lvlValid x → A'.lvlValid x ∧ A'.denoteLevel x = A.denoteLevel x) ∧
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr := by
  obtain ⟨c, st', _, heval, hstk, hglb, hmem⟩ := byteExecRaw_inv decode_level_mk_succ hExec
  obtain ⟨fuel, _, heval⟩ := step_i32Const heval
  obtain ⟨fuel, _, heval⟩ := step_localGet heval
  obtain ⟨fuel, _, heval⟩ := step_i32Const heval
  have hliEnv : verticalEnv 29 = some { numParams := 3, numResults := 1, rawBytes := rawBody_level_intern } := rfl
  obtain ⟨fc, f', args, cs, resSt, retVals, cc, _, _, hpop, hcc, hcall, htake, heval⟩ :=
    step_call hliEnv decode_level_intern_full heval
  simp only [popArgs, initLocals, List.getD, List.getElem?_cons_zero, Option.getD_some] at hpop
  cases hpop
  obtain ⟨_, hstEq⟩ := step_nil heval
  rw [hstEq] at hstk hglb hmem
  dsimp only at hstk hglb hmem
  dsimp only [List.nil_append, List.cons_append] at hcall
  have hLiExec : byteExecRaw verticalEnv fc rawBody_level_intern [1, l, 0] g m =
      some (resSt.stack, g', m') := by
    unfold byteExecRaw
    rw [decode_level_intern_full]; dsimp only
    rw [hcall]
    rcases hcc with rfl | rfl <;> simp [hglb, hmem]
  obtain ⟨hrets, hg', A', hlv, hdl, hpres, hexV, hexD⟩ :=
    level_intern_miss_sound A (Or.inl ⟨rfl, hlV, rfl⟩) hmiss hidLt hnoRehash
      hconstList hdeclList hSortL1Fresh hLiExec
  rw [hrets] at htake
  simp only [takeResults] at htake
  cases htake
  simp only [List.append_nil] at hstk
  cases hstk
  exact ⟨rfl, hg', A', hlv, hdl, hpres, hexV, hexD⟩

end Proofs.ArenaAlloc
