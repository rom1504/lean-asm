import Wasm.Eval
import Wasm.Hoare
import Wasm.VCG
import Kernel
import Spec.TypeTheory
import Generated.KernelBytes
import Generated.VerticalBytes
import Generated.AllKernelBytes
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

-- =============================================================================
-- 3. `ArenaValid.extendExpr` & `Wasm.Hoare` + `wasm_vcg` Expr Allocator Proofs
-- =============================================================================

section ExprAllocHoare

open Wasm.Hoare Wasm.VCG Generated.All

/-- Byte region modified by expression allocation, HT insertion, and L1 cache update. -/
def ExprAllocModRegion (id : UInt32) : ByteRegion := fun a =>
  (0x10 ≤ a ∧ a < 0x18) ∨
  ((exprAddr id).toNat ≤ a ∧ a < (exprAddr id).toNat + 32) ∨
  (0x35200000 ≤ a ∧ a < 0x35202000) ∨
  (0x35400000 ≤ a ∧ a < 0x35C00000) ∨
  (0x44000000 ≤ a ∧ a < 0x54000000) ∨
  (a = 0x62000000 + (id >>> 3).toNat)

/-- Tighter byte region modified by `$expr_alloc_node` & `$expr_intern` (excludes L1 caches `0x35200000..0x35202000`). -/
def ExprNodeModRegion (id : UInt32) : ByteRegion := fun a =>
  (0x10 ≤ a ∧ a < 0x18) ∨
  ((exprAddr id).toNat ≤ a ∧ a < (exprAddr id).toNat + 32) ∨
  (0x35400000 ≤ a ∧ a < 0x35C00000) ∨
  (0x44000000 ≤ a ∧ a < 0x54000000) ∨
  (a = 0x62000000 + (id >>> 3).toNat)

theorem exprNodeMod_sub_allocMod (id : UInt32) :
    ∀ a, ExprNodeModRegion id a → ExprAllocModRegion id a := by
  intro a h
  rcases h with h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))

/-- Byte region modified on a pure cache/HT hit (hit counter at `0x10..0x14` only). -/
def ExprHitModRegion : ByteRegion := fun a => 0x10 ≤ a ∧ a < 0x18

theorem exprHitMod_sub_allocMod (id : UInt32) :
    ∀ a, ExprHitModRegion a → ExprAllocModRegion id a :=
  fun _ h => Or.inl h

/-- Extract `memAgreeOn` on `[lo, hi)` from a `Modifies W G` bound whenever `[lo, hi)` is disjoint from `W`. -/
theorem memAgreeOn_of_modifies {W : ByteRegion} {G : GlobalSet} {st0 st1 : ByteState}
    (hmod : Modifies W G st0 st1) {lo hi : Nat}
    (hdisj : ∀ a : Nat, lo ≤ a → a < hi → ¬ W a) :
    memAgreeOn st0.mem st1.mem lo hi := by
  intro a hlo hhi
  exact (hmod.2.1 a (hdisj a.toNat hlo hhi)).symm

/-- Pure cache/HT hit (`Modifies ExprHitModRegion ∅`) preserves `ArenaValid` identically. -/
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

/-- Specification of a newly allocated Expr node `(tag, a, b, c, d, lbr, flags) ↦ newExpr`
    covering all 9 core non-Const/non-Lit constructors (`BVar`, `FVar`, `Sort`, `App`,
    `Lam`, `ForallE`, `LetE`, `Proj`, `MData`). -/
def ValidNewExpr {m g env lctx} (A : ArenaValid m g env lctx)
    (tag a b c d lbr flags : UInt32) (newExpr : VExpr) : Prop :=
  (tag = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ lbr = a + 1 ∧ a.toNat + 1 < 2 ^ 32 ∧ flags = 0 ∧
    newExpr = .bvar a.toNat) ∨
  (tag = 1 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ lbr = 0 ∧
    newExpr = .fvar a) ∨
  (tag = 2 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ lbr = 0 ∧ A.lvlValid a ∧
    (((flags >>> 1) &&& 1) != 0) = (A.denoteLevel a).hasParam ∧
    newExpr = .sort (A.denoteLevel a)) ∨
  (tag = 4 ∧ c = 0 ∧ d = 0 ∧ A.exprValid a ∧ A.exprValid b ∧
    newExpr = .app (A.denoteExpr a) (A.denoteExpr b)) ∨
  (tag = 5 ∧ A.exprValid b ∧ A.exprValid c ∧
    newExpr = .lam a (A.denoteExpr b) (A.denoteExpr c) d) ∨
  (tag = 6 ∧ A.exprValid b ∧ A.exprValid c ∧
    newExpr = .forallE a (A.denoteExpr b) (A.denoteExpr c) d) ∨
  (tag = 7 ∧ A.exprValid b ∧ A.exprValid c ∧ A.exprValid d ∧
    newExpr = .letE a (A.denoteExpr b) (A.denoteExpr c) (A.denoteExpr d)) ∨
  (tag = 10 ∧ d = 0 ∧ A.exprValid c ∧
    newExpr = .proj a b (A.denoteExpr c)) ∨
  (tag = 11 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ A.exprValid a ∧
    newExpr = .mdata (A.denoteExpr a))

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

-- =============================================================================
-- 4. Pure-Lean Bitset Lemmas & Helper `WasmTriple`s (`Generated.All`)
-- =============================================================================

private theorem u32_and7_and31 (e : UInt32) : ((e &&& 7) &&& 31) = (e &&& 7) := by
  have hlt : (e &&& 7).toNat < 8 := by
    rw [UInt32.toNat_and]
    have h7 : (7 : UInt32).toNat = 7 := by decide
    have := Nat.and_le_right (n := e.toNat) (m := (7 : UInt32).toNat)
    omega
  have heq : e &&& 7 = UInt32.ofNat (e &&& 7).toNat := by
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; simp
  rw [heq]
  have : (e &&& 7).toNat = 0 ∨ (e &&& 7).toNat = 1 ∨ (e &&& 7).toNat = 2 ∨ (e &&& 7).toNat = 3 ∨
         (e &&& 7).toNat = 4 ∨ (e &&& 7).toNat = 5 ∨ (e &&& 7).toNat = 6 ∨ (e &&& 7).toNat = 7 := by omega
  rcases this with h | h | h | h | h | h | h | h <;> rw [h] <;> decide

private theorem bit8_nat_test (x : UInt32) (j : Nat) (hj : j < 8) :
    (((x >>> UInt32.ofNat j) &&& 1) != 0) = Nat.testBit x.toNat j := by
  have hsh : (x >>> UInt32.ofNat j).toNat = x.toNat / 2 ^ j := by
    rw [UInt32.toNat_shiftRight]
    have hj32 : (UInt32.ofNat j).toNat % 32 = j := by simp; omega
    rw [hj32, Nat.shiftRight_eq_div_pow]
  have hand : ((x >>> UInt32.ofNat j) &&& 1).toNat = (x.toNat / 2 ^ j) % 2 := by
    rw [UInt32.toNat_and, hsh]
    have h1 : (1 : UInt32).toNat = 1 := rfl
    rw [h1, Nat.and_one_is_mod]
  rw [Nat.testBit_eq_decide_div_mod_eq]
  cases h : decide ((x.toNat / 2 ^ j) % 2 = 1)
  · simp only [decide_eq_false_iff_not] at h
    have hm : (x.toNat / 2 ^ j) % 2 = 0 := by omega
    simp only [bne_eq_false_iff_eq]
    exact UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by
      change ((x >>> UInt32.ofNat j) &&& 1).toNat = (0 : UInt32).toNat
      rw [hand, hm]; rfl))
  · simp only [decide_eq_true_eq] at h
    simp only [bne_iff_ne, ne_eq]
    intro heq
    have := congrArg UInt32.toNat heq
    simp [hand, h] at this

private theorem bit8_set_self (old : UInt8) (k : UInt32) (hk : k.toNat < 8) (val : UInt32) :
    let mask : UInt32 := (1 : UInt32) <<< k
    let nb : UInt32 := if val != 0 then old.toUInt32 ||| mask else old.toUInt32 &&& (mask ^^^ 255)
    (((((nb &&& 0xFF).toUInt8).toUInt32 >>> k) &&& 1) != 0) = (val != 0) := by
  dsimp only
  have hkEq : k = UInt32.ofNat k.toNat := by
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; simp
  rw [hkEq, bit8_nat_test _ k.toNat hk]
  have htrunc : ∀ u : UInt32, (((u &&& 0xFF).toUInt8).toUInt32).toNat = u.toNat % 256 := by
    intro u
    rw [UInt8.toNat_toUInt32, UInt32.toNat_toUInt8, UInt32.toNat_and]
    have h255 : (255 : UInt32).toNat = 2 ^ 8 - 1 := by decide
    rw [h255, Nat.and_two_pow_sub_one_eq_mod]; omega
  have hmod256 : ∀ n : Nat, Nat.testBit (n % 256) k.toNat = Nat.testBit n k.toNat := by
    intro n; exact Nat.testBit_mod_two_pow n 8 k.toNat ▸ (by simp [hk])
  have hmask : ((1 : UInt32) <<< UInt32.ofNat k.toNat).toNat = 2 ^ k.toNat := by
    rw [UInt32.toNat_shiftLeft]
    have hk32 : (UInt32.ofNat k.toNat).toNat % 32 = k.toNat := by simp; omega
    have h1 : (1 : UInt32).toNat = 1 := rfl
    rw [hk32, h1, Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.pow_lt_pow_right (by omega) hk) (by decide : 2 ^ 8 ≤ 2 ^ 32))
  have hval : (val != 0) = true ∨ (val != 0) = false := Bool.eq_false_or_eq_true _
  rcases hval with hv | hv <;> simp only [hv, Bool.false_eq_true, ↓reduceIte, htrunc, hmod256]
  · rw [UInt32.toNat_or, hmask, Nat.testBit_or, Nat.testBit_two_pow_self]; simp
  · rw [UInt32.toNat_and, UInt32.toNat_xor, hmask, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow_self]
    have h255 : Nat.testBit 255 k.toNat = true := by
      have : k.toNat = 0 ∨ k.toNat = 1 ∨ k.toNat = 2 ∨ k.toNat = 3 ∨
             k.toNat = 4 ∨ k.toNat = 5 ∨ k.toNat = 6 ∨ k.toNat = 7 := by omega
      rcases this with h | h | h | h | h | h | h | h <;> rw [h] <;> decide
    change (old.toUInt32.toNat.testBit k.toNat && (true ^^ Nat.testBit 255 k.toNat)) = false
    simp [h255]

private theorem bit8_set_other (old : UInt8) (k j : UInt32) (hk : k.toNat < 8) (hj : j.toNat < 8)
    (hne : j ≠ k) (val : UInt32) :
    let mask : UInt32 := (1 : UInt32) <<< k
    let nb : UInt32 := if val != 0 then old.toUInt32 ||| mask else old.toUInt32 &&& (mask ^^^ 255)
    (((((nb &&& 0xFF).toUInt8).toUInt32 >>> j) &&& 1) != 0) = (((old.toUInt32 >>> j) &&& 1) != 0) := by
  dsimp only
  have hneNat : k.toNat ≠ j.toNat := fun h => hne (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h.symm))
  have hkEq : k = UInt32.ofNat k.toNat := by
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; simp
  have hjEq : j = UInt32.ofNat j.toNat := by
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; simp
  rw [hjEq, hkEq, bit8_nat_test _ j.toNat hj, bit8_nat_test _ j.toNat hj]
  have htrunc : ∀ u : UInt32, (((u &&& 0xFF).toUInt8).toUInt32).toNat = u.toNat % 256 := by
    intro u
    rw [UInt8.toNat_toUInt32, UInt32.toNat_toUInt8, UInt32.toNat_and]
    have h255 : (255 : UInt32).toNat = 2 ^ 8 - 1 := by decide
    rw [h255, Nat.and_two_pow_sub_one_eq_mod]; omega
  have hmod256 : ∀ n : Nat, Nat.testBit (n % 256) j.toNat = Nat.testBit n j.toNat := by
    intro n; exact Nat.testBit_mod_two_pow n 8 j.toNat ▸ (by simp [hj])
  have hmask : ((1 : UInt32) <<< UInt32.ofNat k.toNat).toNat = 2 ^ k.toNat := by
    rw [UInt32.toNat_shiftLeft]
    have hk32 : (UInt32.ofNat k.toNat).toNat % 32 = k.toNat := by simp; omega
    have h1 : (1 : UInt32).toNat = 1 := rfl
    rw [hk32, h1, Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.pow_lt_pow_right (by omega) hk) (by decide : 2 ^ 8 ≤ 2 ^ 32))
  have hpowFalse : Nat.testBit (2 ^ k.toNat) j.toNat = false := by
    rw [Nat.testBit_two_pow]; exact decide_eq_false hneNat
  have hval : (val != 0) = true ∨ (val != 0) = false := Bool.eq_false_or_eq_true _
  rcases hval with hv | hv <;> simp only [hv, Bool.false_eq_true, ↓reduceIte, htrunc, hmod256]
  · rw [UInt32.toNat_or, hmask, Nat.testBit_or, hpowFalse]; simp
  · rw [UInt32.toNat_and, UInt32.toNat_xor, hmask, Nat.testBit_and, Nat.testBit_xor, hpowFalse]
    have h255 : Nat.testBit 255 j.toNat = true := by
      have : j.toNat = 0 ∨ j.toNat = 1 ∨ j.toNat = 2 ∨ j.toNat = 3 ∨
             j.toNat = 4 ∨ j.toNat = 5 ∨ j.toNat = 6 ∨ j.toNat = 7 := by omega
      rcases this with h | h | h | h | h | h | h | h <;> rw [h] <;> decide
    change (old.toUInt32.toNat.testBit j.toNat && (false ^^ Nat.testBit 255 j.toNat)) = old.toUInt32.toNat.testBit j.toNat
    simp [h255]

/-- Exact Hoare triple for `$hash_mix` (func 20, `Generated.All.spec_20`). -/
theorem decode_spec_20 :
    Decode.decodeBody spec_20.rawBytes = some ⟨1,
      [.localGet 0, .localGet 1, .i32Const 0x9E3779B1, .i32Mul, .i32Xor, .localSet 2,
       .localGet 2, .localGet 2, .i32Const 16, .i32ShrU, .i32Xor, .i32Const 0x85EBCA6B, .i32Mul, .localSet 2,
       .localGet 2, .localGet 2, .i32Const 13, .i32ShrU, .i32Xor]⟩ := rfl

theorem hash_mix_triple (env : ModuleEnv) (a b : UInt32) (g : Nat → UInt32) (m : ByteMem) :
    WasmTriple env
      (fun st => st = ⟨initLocals [a, b], g, m, []⟩)
      [.localGet 0, .localGet 1, .i32Const 0x9E3779B1, .i32Mul, .i32Xor, .localSet 2,
       .localGet 2, .localGet 2, .i32Const 16, .i32ShrU, .i32Xor, .i32Const 0x85EBCA6B, .i32Mul, .localSet 2,
       .localGet 2, .localGet 2, .i32Const 13, .i32ShrU, .i32Xor]
      (FuncPost (fun st' => st'.stack = [hashMixVal a b] ∧ st'.globals = g ∧ st'.mem = m)) := by
  rintro _ rfl; unfold FuncPost hashMixVal; wasm_vcg

/-- Exact Hoare triple for `$u32_max` (func 21, `Generated.All.spec_21`). -/
theorem decode_spec_21 :
    Decode.decodeBody spec_21.rawBytes = some ⟨0,
      [.localGet 0, .localGet 1, .localGet 0, .localGet 1, .i32GeU, .select]⟩ := rfl

theorem u32_max_triple (env : ModuleEnv) (a b : UInt32) (g : Nat → UInt32) (m : ByteMem) :
    WasmTriple env
      (fun st => st = ⟨initLocals [a, b], g, m, []⟩)
      [.localGet 0, .localGet 1, .localGet 0, .localGet 1, .i32GeU, .select]
      (FuncPost (fun st' =>
        st'.stack = [if a ≥ b then a else b] ∧ st'.globals = g ∧ st'.mem = m)) := by
  rintro _ rfl; unfold FuncPost; wasm_vcg; simp [UInt32.le_iff_toNat_le]

/-- Exact Hoare triple for `$expr_live_count` (func 44, `Generated.All.spec_44`). -/
theorem decode_spec_44 :
    Decode.decodeBody spec_44.rawBytes = some ⟨0,
      [.localGet 0, .i32Const 0x02E00000, .i32GeU,
       .ifElse .i32 [.localGet 0, .i32Const 0x01800010, .i32Sub] [.localGet 0]]⟩ := rfl

theorem expr_live_count_triple (env : ModuleEnv) (cnt : UInt32) (g : Nat → UInt32) (m : ByteMem) :
    WasmTriple env
      (fun st => st = ⟨initLocals [cnt], g, m, []⟩)
      [.localGet 0, .i32Const 0x02E00000, .i32GeU,
       .ifElse .i32 [.localGet 0, .i32Const 0x01800010, .i32Sub] [.localGet 0]]
      (FuncPost (fun st' =>
        st'.stack = [if (0x02E00000 : UInt32) ≤ cnt then cnt - 0x01800010 else cnt] ∧
        st'.globals = g ∧ st'.mem = m)) := by
  rintro _ rfl; unfold FuncPost; wasm_vcg
  · rename_i h; simp at h; simp [h]
  · rename_i h; simp at h; simp [UInt32.not_le.mpr h]

/-- Exact Hoare triple for `$expr_span_count` (func 45, `Generated.All.spec_45`). -/
theorem decode_spec_45 :
    Decode.decodeBody spec_45.rawBytes = some ⟨1,
      [.localGet 1, .localGet 0, .i32Sub, .localSet 2,
       .localGet 0, .i32Const 0x015FFFF0, .i32LtU,
       .localGet 1, .i32Const 0x02E00000, .i32GeU, .i32And,
       .ifElse .empty [.localGet 2, .i32Const 0x01800010, .i32Sub, .localSet 2] [],
       .localGet 2]⟩ := rfl

theorem expr_span_count_triple (env : ModuleEnv) (mark cnt : UInt32) (g : Nat → UInt32) (m : ByteMem)
    (hcnt : cnt.toNat < 0x02E00000) :
    WasmTriple env
      (fun st => st = ⟨initLocals [mark, cnt], g, m, []⟩)
      [.localGet 1, .localGet 0, .i32Sub, .localSet 2,
       .localGet 0, .i32Const 0x015FFFF0, .i32LtU,
       .localGet 1, .i32Const 0x02E00000, .i32GeU, .i32And,
       .ifElse .empty [.localGet 2, .i32Const 0x01800010, .i32Sub, .localSet 2] [],
       .localGet 2]
      (FuncPost (fun st' => st'.stack = [cnt - mark] ∧ st'.globals = g ∧ st'.mem = m)) := by
  rintro _ rfl; unfold FuncPost; wasm_vcg
  · rename_i h; simp at h; have := h.2; simp [UInt32.le_iff_toNat_le] at this; omega

/-- Exact Hoare triple for `$expr_get_has_lp` (func 49, `Generated.All.spec_49`). -/
theorem decode_spec_49 :
    Decode.decodeBody spec_49.rawBytes = some ⟨0,
      [.localGet 0, .i32Const 3, .i32ShrU, .i32Load8U 0 0x62000000,
       .localGet 0, .i32Const 7, .i32And, .i32ShrU, .i32Const 1, .i32And]⟩ := rfl

theorem expr_get_has_lp_triple (env : ModuleEnv) (e : UInt32) (g : Nat → UInt32) (m : ByteMem)
    (he : e.toNat < exprMaxEntries) (hmem : Kernel.memSizeBytes ≤ m.sizeBytes) :
    WasmTriple env
      (fun st => st = ⟨initLocals [e], g, m, []⟩)
      [.localGet 0, .i32Const 3, .i32ShrU, .i32Load8U 0 0x62000000,
       .localGet 0, .i32Const 7, .i32And, .i32ShrU, .i32Const 1, .i32And]
      (FuncPost (fun st' =>
        st'.stack = [if exprHasLpBit m e then 1 else 0] ∧ st'.globals = g ∧ st'.mem = m)) := by
  have hsh : (e >>> (3 &&& 31)).toNat = e.toNat / 8 := by
    rw [UInt32.toNat_shiftRight]; have h3 : ((3 : UInt32) &&& 31).toNat % 32 = 3 := by decide
    rw [h3]; simp [Nat.shiftRight_eq_div_pow]
  have hnw : (e >>> (3 &&& 31)).toNat + (0x62000000 : UInt32).toNat < 2 ^ 32 := by
    rw [hsh]; have hb : (0x62000000 : UInt32).toNat = 0x62000000 := by decide
    rw [hb]; unfold exprMaxEntries at he; omega
  have hbd : (e >>> (3 &&& 31)).toNat + (0x62000000 : UInt32).toNat + 1 ≤ m.sizeBytes := by
    rw [hsh]; have hb : (0x62000000 : UInt32).toNat = 0x62000000 := by decide
    rw [hb]; unfold exprMaxEntries Kernel.memSizeBytes at *; omega
  rintro _ rfl; unfold FuncPost; wasm_vcg
  have hcomm : (e >>> (3 &&& 31)) + (0x62000000 : UInt32) = (0x62000000 : UInt32) + (e >>> 3) := by
    have h3 : (3 : UInt32) &&& 31 = 3 := by decide
    rw [h3, UInt32.add_comm]
  rw [hcomm, u32_and7_and31]
  unfold exprHasLpBit
  let v := ((m.read8 ((0x62000000 : UInt32) + (e >>> 3))).toUInt32 >>> (e &&& 7)) &&& 1
  change [v] = [if (v != 0) = true then 1 else 0]
  have hvLe : v.toNat ≤ 1 := by
    change (((m.read8 ((0x62000000 : UInt32) + (e >>> 3))).toUInt32 >>> (e &&& 7)) &&& 1).toNat ≤ 1
    rw [UInt32.toNat_and]; exact Nat.and_le_right
  by_cases hv0 : v = 0
  · simp [hv0]
  · have hv1 : v = 1 := by
      apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      have : v.toNat ≠ 0 := fun h => hv0 (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))
      change v.toNat = 1; omega
    simp [hv1]

/-- Exact Hoare triple for `$expr_set_has_lp` (func 50, `Generated.All.spec_50`). -/
def exprSetHasLpInstrs : List Instr :=
  [.localGet 0, .i32Const 3, .i32ShrU, .localSet 2,
   .i32Const 1, .localGet 0, .i32Const 7, .i32And, .i32Shl, .localSet 3,
   .localGet 2, .i32Load8U 0 0x62000000, .localSet 4,
   .localGet 2, .localGet 4, .localGet 3, .i32Or,
   .localGet 4, .localGet 3, .i32Const 255, .i32Xor, .i32And,
   .localGet 1, .select, .i32Store8 0 0x62000000]

theorem decode_spec_50 :
    Decode.decodeBody spec_50.rawBytes = some ⟨3, exprSetHasLpInstrs⟩ := rfl

theorem expr_set_has_lp_triple (env : ModuleEnv) (id val : UInt32) (g : Nat → UInt32) (m : ByteMem)
    (hid : id.toNat < exprMaxEntries) (hmem : Kernel.memSizeBytes ≤ m.sizeBytes) :
    WasmTriple env
      (fun st => st = ⟨initLocals [id, val], g, m, []⟩)
      exprSetHasLpInstrs
      (FuncPost (fun st' =>
        st'.stack = [] ∧ st'.globals = g ∧
        Modifies (fun a => a = 0x62000000 + (id >>> 3).toNat) (fun _ => False) ⟨initLocals [id, val], g, m, []⟩ st' ∧
        exprHasLpBit st'.mem id = (val != 0) ∧
        (∀ e : UInt32, e.toNat < exprMaxEntries → e ≠ id → exprHasLpBit st'.mem e = exprHasLpBit m e))) := by
  have hsh : (id >>> (3 &&& 31)).toNat = id.toNat / 8 := by
    rw [UInt32.toNat_shiftRight]; have h3 : ((3 : UInt32) &&& 31).toNat % 32 = 3 := by decide
    rw [h3]; simp [Nat.shiftRight_eq_div_pow]
  have hsh' : (id >>> 3).toNat = id.toNat / 8 := by
    rw [UInt32.toNat_shiftRight]; have h3 : (3 : UInt32).toNat % 32 = 3 := by decide
    rw [h3]; simp [Nat.shiftRight_eq_div_pow]
  have hnw : (id >>> (3 &&& 31)).toNat + (0x62000000 : UInt32).toNat < 2 ^ 32 := by
    rw [hsh]; have hb : (0x62000000 : UInt32).toNat = 0x62000000 := by decide
    rw [hb]; unfold exprMaxEntries at hid; omega
  have hbd : (id >>> (3 &&& 31)).toNat + (0x62000000 : UInt32).toNat + 1 ≤ m.sizeBytes := by
    rw [hsh]; have hb : (0x62000000 : UInt32).toNat = 0x62000000 := by decide
    rw [hb]; unfold exprMaxEntries Kernel.memSizeBytes at *; omega
  rintro _ rfl; unfold exprSetHasLpInstrs FuncPost; wasm_vcg
  rename_i m' hm' hsz'
  simp only [show ((0 : Nat) == 2) = false by decide, show ((1 : Nat) == 2) = false by decide,
             show ((1 : Nat) == 3) = false by decide, show ((1 : Nat) == 4) = false by decide,
             show ((2 : Nat) == 3) = false by decide, show ((2 : Nat) == 4) = false by decide,
             show ((3 : Nat) == 4) = false by decide, Bool.false_eq_true, ↓reduceIte] at hm'
  have hcomm : (id >>> (3 &&& 31)) + (0x62000000 : UInt32) = (0x62000000 : UInt32) + (id >>> 3) := by
    have h3 : (3 : UInt32) &&& 31 = 3 := by decide
    rw [h3, UInt32.add_comm]
  have haddrToNat : ((id >>> (3 &&& 31)) + (0x62000000 : UInt32)).toNat = 0x62000000 + (id >>> 3).toNat := by
    rw [UInt32.toNat_add, hsh, hsh']; have hb : (0x62000000 : UInt32).toNat = 0x62000000 := by decide
    rw [hb]; unfold exprMaxEntries at hid; omega
  have hkLt : (id &&& 7).toNat < 8 := by
    rw [UInt32.toNat_and]; have : (7 : UInt32).toNat = 7 := by decide
    have := Nat.and_le_right (n := id.toNat) (m := (7 : UInt32).toNat); omega
  refine ⟨?_, ?_, ?_⟩
  · exact Modifies.store8 hm' (by rw [haddrToNat])
  · unfold exprHasLpBit
    rw [← hcomm, ByteMem.read8_store8_same hm', u32_and7_and31]
    exact bit8_set_self (m.read8 ((id >>> (3 &&& 31)) + 0x62000000)) (id &&& 7) hkLt val
  · intro e he hne
    unfold exprHasLpBit
    by_cases hbyte : (e >>> 3) = (id >>> 3)
    · have hbitNe : (e &&& 7) ≠ (id &&& 7) := by
        intro heq
        apply hne
        have heq1 : e.toNat / 8 = id.toNat / 8 := by
          have := congrArg UInt32.toNat hbyte
          simp only [UInt32.toNat_shiftRight, show (3 : UInt32).toNat % 32 = 3 by decide, Nat.shiftRight_eq_div_pow] at this
          exact this
        have heq2 : e.toNat % 8 = id.toNat % 8 := by
          have := congrArg UInt32.toNat heq
          have h7 : (7 : UInt32).toNat = 2 ^ 3 - 1 := by decide
          rw [UInt32.toNat_and, UInt32.toNat_and, h7, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod] at this
          exact this
        exact UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by
          change e.toNat = id.toNat; omega))
      have hjLt : (e &&& 7).toNat < 8 := by
        rw [UInt32.toNat_and]; have : (7 : UInt32).toNat = 7 := by decide
        have := Nat.and_le_right (n := e.toNat) (m := (7 : UInt32).toNat); omega
      rw [hbyte, ← hcomm, ByteMem.read8_store8_same hm', u32_and7_and31]
      exact bit8_set_other (m.read8 ((id >>> (3 &&& 31)) + 0x62000000)) (id &&& 7) (e &&& 7) hkLt hjLt hbitNe val
    · have haddrNe : (0x62000000 : UInt32) + (e >>> 3) ≠ (id >>> (3 &&& 31)) + 0x62000000 := by
        rw [hcomm]; intro heq
        apply hbyte
        have := congrArg (fun u : UInt32 => u - 0x62000000) heq
        simpa using this
      rw [ByteMem.read8_store8_disjoint hm' haddrNe]

-- =============================================================================
-- 5. `$expr_node_eq` (func 51) & `$expr_alloc_node` (func 52) via `Wasm.Hoare` + `wasm_vcg`
-- =============================================================================

private theorem u32_or_eq_zero {x y : UInt32} (h : (x ||| y) = 0) : x = 0 ∧ y = 0 := by
  constructor <;> apply UInt32.eq_of_toBitVec_eq <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi
  · have h0 := congrArg (fun u : UInt32 => u.toBitVec.getLsbD i) h
    simp only [UInt32.toBitVec_or, BitVec.getLsbD_or, UInt32.toBitVec_ofNat, BitVec.getLsbD_zero] at h0 ⊢
    cases hx : x.toBitVec.getLsbD i <;> simp_all
  · have h0 := congrArg (fun u : UInt32 => u.toBitVec.getLsbD i) h
    simp only [UInt32.toBitVec_or, BitVec.getLsbD_or, UInt32.toBitVec_ofNat, BitVec.getLsbD_zero] at h0 ⊢
    cases hy : y.toBitVec.getLsbD i <;> simp_all

private theorem u32_xor_eq_zero {x y : UInt32} (h : (x ^^^ y) = 0) : x = y := by
  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h0 := congrArg (fun u : UInt32 => u.toBitVec.getLsbD i) h
  simp only [UInt32.toBitVec_xor, BitVec.getLsbD_xor, UInt32.toBitVec_ofNat, BitVec.getLsbD_zero] at h0
  cases hx : x.toBitVec.getLsbD i <;> cases hy : y.toBitVec.getLsbD i <;> simp_all

/-- If `A.exprValid cur` and `cur` has the same `(tag, a, b, c, d)` fields as a
    `ValidNewExpr A tag a b c d lbr flags newExpr`, then `A.denoteExpr cur = newExpr`. -/
theorem denoteExpr_eq_of_fields {m g env lctx} (A : ArenaValid m g env lctx)
    {cur tag a b c d lbr flags : UInt32} {newExpr : VExpr}
    (hcur : A.exprValid cur)
    (hspec : ValidNewExpr A tag a b c d lbr flags newExpr)
    (htag : m.read32 (exprAddr cur) = tag)
    (ha : m.read32 (exprAddr cur + 4) = a)
    (hb : m.read32 (exprAddr cur + 8) = b)
    (hc : m.read32 (exprAddr cur + 12) = c)
    (hd : m.read32 (exprAddr cur + 16) = d) :
    A.denoteExpr cur = newExpr := by
  have hns := A.expr_node_spec cur hcur
  dsimp only at hns
  rw [htag, ha, hb, hc, hd] at hns
  rcases hspec with
    ⟨rfl, _, _, _, _, _, _, rfl⟩ |
    ⟨rfl, _, _, _, _, rfl⟩ |
    ⟨rfl, _, _, _, _, _, _, rfl⟩ |
    ⟨rfl, _, _, _, _, rfl⟩ |
    ⟨rfl, _, _, rfl⟩ |
    ⟨rfl, _, _, rfl⟩ |
    ⟨rfl, _, _, _, rfl⟩ |
    ⟨rfl, _, _, rfl⟩ |
    ⟨rfl, _, _, _, _, rfl⟩
  all_goals
    cases hde : A.denoteExpr cur <;> simp only [hde] at hns
    all_goals first
      | (rcases hns with ⟨h0, _⟩; exact absurd h0 (by decide))
      | (rcases hns with ⟨_, rfl⟩; rfl)
      | (rcases hns with ⟨_, _, rfl⟩; rfl)
      | (rcases hns with ⟨_, _, rfl, _, rfl⟩; rfl)
      | (rcases hns with ⟨_, rfl, _, rfl, _, rfl, rfl⟩; rfl)
      | (rcases hns with ⟨_, rfl, _, rfl, _, rfl, _, rfl⟩; rfl)
      | (rcases hns with ⟨_, rfl, rfl, _, rfl⟩; rfl)

/-- Exact decoded AST of `$expr_node_eq` (func 51, `Generated.All.spec_51`). -/
def exprNodeEqInstrs : List Instr :=
  [.localGet 0, .i32Const 5, .i32Shl, .localSet 7,
   .localGet 7, .i32Load 2 0x06800014, .localGet 6, .i32Ne,
   .ifElse .empty [.i32Const 0, .ret] [],
   .localGet 7, .i32Load 2 0x06800000, .localGet 1, .i32Ne,
   .ifElse .empty [.i32Const 0, .ret] [],
   .i32Const 1, .localGet 1, .i32Shl, .i32Const 0x308, .i32And, .i32Eqz,
   .ifElse .empty [
     .localGet 7, .i32Load 2 0x06800004, .localGet 2, .i32Xor,
     .localGet 7, .i32Load 2 0x06800008, .localGet 3, .i32Xor, .i32Or,
     .localGet 7, .i32Load 2 0x0680000C, .localGet 4, .i32Xor,
     .localGet 7, .i32Load 2 0x06800010, .localGet 5, .i32Xor, .i32Or,
     .i32Or, .i32Eqz, .ret
   ] [],
   .localGet 1, .i32Const 3, .i32Eq,
   .ifElse .empty [
     .localGet 7, .i32Load 2 0x06800004, .localGet 2, .i32Eq,
     .localGet 7, .i32Load 2 0x0680000C, .localGet 4, .i32Eq, .i32And,
     .ifElse .empty [
       .localGet 7, .i32Load 2 0x06800008, .localGet 3, .localGet 4, .call 48, .ret
     ] [],
     .i32Const 0, .ret
   ] [],
   .localGet 1, .i32Const 8, .i32Eq,
   .ifElse .empty [
     .localGet 7, .i32Load 2 0x0680000C, .localGet 4, .i32Eq,
     .ifElse .empty [
       .localGet 4, .i32Eqz,
       .ifElse .empty [
         .localGet 7, .i32Load 2 0x06800004, .localGet 2, .i32Eq,
         .localGet 7, .i32Load 2 0x06800008, .localGet 3, .i32Eq, .i32And, .ret
       ] [
         .localGet 7, .i32Load 2 0x06800004, .localGet 2, .localGet 4, .call 48, .ret
       ]
     ] [],
     .i32Const 0, .ret
   ] [],
   .localGet 7, .i32Load 2 0x06800004, .localGet 2, .call 23]

set_option maxRecDepth 2048 in
theorem decode_spec_51 :
    Decode.decodeBody spec_51.rawBytes = some ⟨1, exprNodeEqInstrs⟩ := rfl

private theorem expr_off_comm (e off : UInt32) (he : e.toNat < exprMaxEntries) (hoff : off.toNat ≤ 28) :
    (e <<< (5 &&& 31)) + ((0x06800000 : UInt32) + off) = exprAddr e + off := by
  have h5 : (5 : UInt32) &&& 31 = 5 := by decide
  rw [h5]; unfold exprAddr
  rw [UInt32.add_comm (e <<< 5), UInt32.add_assoc, UInt32.add_comm off (e <<< 5), ← UInt32.add_assoc]

private theorem expr_shl5_toNat (e : UInt32) (he : e.toNat < exprMaxEntries) :
    (e <<< (5 &&& 31)).toNat = e.toNat * 32 := by
  rw [UInt32.toNat_shiftLeft]
  have h5 : ((5 : UInt32) &&& 31).toNat % 32 = 5 := by decide
  rw [h5, Nat.shiftLeft_eq]; unfold exprMaxEntries at he; omega

/-- Exact Hoare triple for `$expr_node_eq` (func 51) on all 9 core tags (`ValidNewExpr`). -/
theorem expr_node_eq_triple (env : ModuleEnv) {m g envV lctx} (A : ArenaValid m g envV lctx)
    (cur tag a b c d h lbr flags : UInt32) {newExpr : VExpr}
    (hcur : A.exprValid cur) (hspec : ValidNewExpr A tag a b c d lbr flags newExpr) :
    WasmTriple env
      (fun st => st = ⟨initLocals [cur, tag, a, b, c, d, h], g, m, []⟩)
      exprNodeEqInstrs
      (FuncPost (fun st' =>
        st'.globals = g ∧ st'.mem = m ∧
        ∃ r : UInt32, st'.stack = [r] ∧ (r ≠ 0 → A.denoteExpr cur = newExpr))) := by
  have hlt := A.expr_valid_lt cur hcur
  have hmem := A.mem_size
  have hsh := expr_shl5_toNat cur hlt
  have hmaskZero : (((1 : UInt32) <<< (tag &&& 31)) &&& 0x308) = 0 := by
    rcases hspec with
      ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
      ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have hbd : ∀ off : UInt32, off.toNat ≤ 0x0680001C →
      (cur <<< (5 &&& 31)).toNat + off.toNat < 2 ^ 32 ∧
      (cur <<< (5 &&& 31)).toNat + off.toNat + 4 ≤ m.sizeBytes := by
    intro off hoff
    rw [hsh]; unfold exprMaxEntries Kernel.memSizeBytes at *; omega
  have hnw14 := (hbd 0x06800014 (by decide)).1; have hbd14 := (hbd 0x06800014 (by decide)).2
  have hnw00 := (hbd 0x06800000 (by decide)).1; have hbd00 := (hbd 0x06800000 (by decide)).2
  have hnw04 := (hbd 0x06800004 (by decide)).1; have hbd04 := (hbd 0x06800004 (by decide)).2
  have hnw08 := (hbd 0x06800008 (by decide)).1; have hbd08 := (hbd 0x06800008 (by decide)).2
  have hnw0C := (hbd 0x0680000C (by decide)).1; have hbd0C := (hbd 0x0680000C (by decide)).2
  have hnw10 := (hbd 0x06800010 (by decide)).1; have hbd10 := (hbd 0x06800010 (by decide)).2
  rintro _ rfl; unfold exprNodeEqInstrs FuncPost
  apply wp_localGet; wasm_norm
  apply wp_i32Const; apply wp_i32Shl; apply wp_localSet
  apply wp_localGet; wasm_norm
  apply wp_i32Load_add hnw14 hbd14
  apply wp_localGet; wasm_norm
  apply wp_i32Ne; wasm_norm
  apply wp_ifElse
  · intro _; wasm_vcg; exact ⟨0, rfl, fun h0 => absurd rfl h0⟩
  · intro _
    apply wp_nil; dsimp only
    apply wp_localGet; wasm_norm
    apply wp_i32Load_add hnw00 hbd00
    apply wp_localGet; wasm_norm
    apply wp_i32Ne; wasm_norm
    apply wp_ifElse
    · intro _; wasm_vcg; exact ⟨0, rfl, fun h0 => absurd rfl h0⟩
    · intro htagEq
      apply wp_nil; dsimp only
      simp only [Wasm.VCG.boolToU32_ne_zero, show ((1 : Nat) == 7) = false by decide, Bool.false_eq_true, ↓reduceIte] at htagEq
      apply wp_i32Const; apply wp_localGet; wasm_norm
      apply wp_i32Shl; apply wp_i32Const; apply wp_i32And; apply wp_i32Eqz; wasm_norm
      apply wp_ifElse
      · intro _
        wasm_vcg
        simp only [show ((2 : Nat) == 7) = false by decide, show ((3 : Nat) == 7) = false by decide,
                   show ((4 : Nat) == 7) = false by decide, show ((5 : Nat) == 7) = false by decide,
                   Bool.false_eq_true, ↓reduceIte]
        refine ⟨_, rfl, fun hne => ?_⟩
        have hdiff0 : (((m.read32 ((cur <<< (5 &&& 31)) + 0x06800004) ^^^ a) |||
                        (m.read32 ((cur <<< (5 &&& 31)) + 0x06800008) ^^^ b)) |||
                       ((m.read32 ((cur <<< (5 &&& 31)) + 0x0680000C) ^^^ c) |||
                        (m.read32 ((cur <<< (5 &&& 31)) + 0x06800010) ^^^ d))) = 0 :=
          Classical.byContradiction fun hnz => by
            have : boolToU32 ((((m.read32 ((cur <<< (5 &&& 31)) + 0x06800004) ^^^ a) |||
                                (m.read32 ((cur <<< (5 &&& 31)) + 0x06800008) ^^^ b)) |||
                               ((m.read32 ((cur <<< (5 &&& 31)) + 0x0680000C) ^^^ c) |||
                                (m.read32 ((cur <<< (5 &&& 31)) + 0x06800010) ^^^ d))) == 0) = 0 := by
              rw [beq_false_of_ne hnz]; rfl
            exact hne this
        obtain ⟨hab, hcd⟩ := u32_or_eq_zero hdiff0
        obtain ⟨ha0, hb0⟩ := u32_or_eq_zero hab
        obtain ⟨hc0, hd0⟩ := u32_or_eq_zero hcd
        have ht0 : m.read32 (exprAddr cur) = tag := by
          have hc0' : (cur <<< (5 &&& 31)) + 0x06800000 = exprAddr cur := by
            simpa using expr_off_comm cur 0 hlt (by decide)
          rw [← hc0']
          exact bne_eq_false_iff_eq.mp htagEq
        have ha1 : m.read32 (exprAddr cur + 4) = a := by
          rw [← expr_off_comm cur 4 hlt (by decide)]; exact u32_xor_eq_zero ha0
        have hb1 : m.read32 (exprAddr cur + 8) = b := by
          rw [← expr_off_comm cur 8 hlt (by decide)]; exact u32_xor_eq_zero hb0
        have hc1 : m.read32 (exprAddr cur + 12) = c := by
          rw [← expr_off_comm cur 12 hlt (by decide)]; exact u32_xor_eq_zero hc0
        have hd1 : m.read32 (exprAddr cur + 16) = d := by
          rw [← expr_off_comm cur 16 hlt (by decide)]; exact u32_xor_eq_zero hd0
        exact denoteExpr_eq_of_fields A hcur hspec ht0 ha1 hb1 hc1 hd1
      · intro hbad
        simp only [Wasm.VCG.boolToU32_ne_zero, show ((1 : Nat) == 7) = false by decide, Bool.false_eq_true, ↓reduceIte] at hbad
        have hbad' : ((((1 : UInt32) <<< (tag &&& 31)) &&& 0x308) == 0) = false := hbad
        rw [hmaskZero] at hbad'; exact absurd hbad' (by decide)

/-- Phase 1 of `$expr_alloc_node`: compute `(lbr, fmax, has_lp)` into locals `(6, 16, 17)` (zero writes). -/
def exprAllocComputeInstrs : List Instr :=
  [.localGet 0, .i32Const 1, .i32Eq,
   .ifElse .empty [
     .localGet 1, .i32Const 1, .i32Shl, .i32Const 1, .i32Or, .localSet 16,
     .i32Const 0, .localSet 17
   ] [
     .i32Const 0, .localSet 16,
     .localGet 7, .i32Const 1, .i32ShrU, .i32Const 1, .i32And, .localSet 17
   ],
   .localGet 0, .i32Const 4, .i32Eq,
   .ifElse .empty [
     .localGet 1, .i32Const 5, .i32Shl, .localSet 11,
     .localGet 2, .i32Const 5, .i32Shl, .localSet 12,
     .localGet 11, .i32Load 2 0x06800018, .localSet 14,
     .localGet 12, .i32Load 2 0x06800018, .localSet 15,
     .localGet 14, .localGet 15, .localGet 14, .localGet 15, .i32GeU, .select, .localSet 6,
     .localGet 11, .i32Load 2 0x0680001C, .localSet 14,
     .localGet 12, .i32Load 2 0x0680001C, .localSet 15,
     .localGet 14, .localGet 15, .localGet 14, .localGet 15, .i32GeU, .select, .localSet 16,
     .localGet 1, .call 49, .localGet 2, .call 49, .i32Or, .localSet 17
   ] [
     .localGet 0, .i32Const 5, .i32Eq, .localGet 0, .i32Const 6, .i32Eq, .i32Or,
     .ifElse .empty [
       .localGet 2, .i32Const 5, .i32Shl, .localSet 11,
       .localGet 3, .i32Const 5, .i32Shl, .localSet 12,
       .localGet 12, .i32Load 2 0x06800018, .localSet 15,
       .localGet 15, .ifElse .empty [.localGet 15, .i32Const 1, .i32Sub, .localSet 15] [],
       .localGet 11, .i32Load 2 0x06800018, .localSet 14,
       .localGet 14, .localGet 15, .localGet 14, .localGet 15, .i32GeU, .select, .localSet 6,
       .localGet 11, .i32Load 2 0x0680001C, .localSet 14,
       .localGet 12, .i32Load 2 0x0680001C, .localSet 15,
       .localGet 14, .localGet 15, .localGet 14, .localGet 15, .i32GeU, .select, .localSet 16,
       .localGet 2, .call 49, .localGet 3, .call 49, .i32Or, .localSet 17
     ] [
       .localGet 0, .i32Const 7, .i32Eq,
       .ifElse .empty [
         .localGet 2, .i32Const 5, .i32Shl, .localSet 11,
         .localGet 3, .i32Const 5, .i32Shl, .localSet 12,
         .localGet 4, .i32Const 5, .i32Shl, .localSet 13,
         .localGet 13, .i32Load 2 0x06800018, .localSet 15,
         .localGet 15, .ifElse .empty [.localGet 15, .i32Const 1, .i32Sub, .localSet 15] [],
         .localGet 11, .i32Load 2 0x06800018, .localGet 12, .i32Load 2 0x06800018, .call 21, .localSet 14,
         .localGet 14, .localGet 15, .localGet 14, .localGet 15, .i32GeU, .select, .localSet 6,
         .localGet 11, .i32Load 2 0x0680001C, .localGet 12, .i32Load 2 0x0680001C, .call 21,
         .localGet 13, .i32Load 2 0x0680001C, .call 21, .localSet 16,
         .localGet 2, .call 49, .localGet 3, .call 49, .i32Or, .localGet 4, .call 49, .i32Or, .localSet 17
       ] [
         .localGet 0, .i32Const 10, .i32Eq,
         .ifElse .empty [
           .localGet 3, .i32Const 5, .i32Shl, .localSet 11,
           .localGet 11, .i32Load 2 0x06800018, .localSet 6,
           .localGet 11, .i32Load 2 0x0680001C, .localSet 16,
           .localGet 3, .call 49, .localSet 17
         ] [
           .localGet 0, .i32Const 11, .i32Eq,
           .ifElse .empty [
             .localGet 1, .i32Const 5, .i32Shl, .localSet 11,
             .localGet 11, .i32Load 2 0x06800018, .localSet 6,
             .localGet 11, .i32Load 2 0x0680001C, .localSet 16,
             .localGet 1, .call 49, .localSet 17
           ] []
         ]
       ]
     ]
   ]]

/-- Phase 2 of `$expr_alloc_node`: LitNat bignum copy (skipped when `tag ≠ 8`). -/
def exprAllocLitNatInstrs : List Instr :=
  [.localGet 0, .i32Const 8, .i32Eq,
   .ifElse .empty [
     .localGet 3,
     .ifElse .empty [
       .localGet 1, .i32Const 0x5C000000, .i32LtU,
       .localGet 1, .i32Const 0x62000000, .i32GeU, .i32Or,
       .ifElse .empty [
         .localGet 3, .call 14, .localSet 10,
         .localGet 10, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
         .localGet 10, .localGet 1, .localGet 3, .i32Const 2, .i32Shl, .memoryCopy,
         .localGet 10, .localSet 1
       ] []
     ] []
   ] []]

/-- Phase 3 of `$expr_alloc_node`: bump `g 3`, write 8-word node at `exprAddr id`, call `$expr_set_has_lp`, return `id`. -/
def exprAllocWriteInstrs : List Instr :=
  [.i32Const 20, .i32Const 20, .i32Load 2 0, .i32Const 1, .i32Add, .i32Store 2 0,
   .globalGet 3, .localSet 8,
   .localGet 8, .i32Const 0x015FFFF0, .i32Eq,
   .ifElse .empty [.i32Const 0x02E00000, .localSet 8] [
     .localGet 8, .i32Const 0x03CBFFF0, .i32GeU,
     .ifElse .empty [.i32Const 1, .localGet 8, .i32Const 4, .call 4, .i32Const 0, .ret] []
   ],
   .localGet 8, .i32Const 1, .i32Add, .globalSet 3,
   .localGet 8, .i32Const 5, .i32Shl, .localSet 9,
   .localGet 9, .localGet 0, .i32Store 2 0x06800000,
   .localGet 9, .localGet 1, .i32Store 2 0x06800004,
   .localGet 9, .localGet 2, .i32Store 2 0x06800008,
   .localGet 9, .localGet 3, .i32Store 2 0x0680000C,
   .localGet 9, .localGet 4, .i32Store 2 0x06800010,
   .localGet 9, .localGet 5, .i32Store 2 0x06800014,
   .localGet 9, .localGet 6, .i32Store 2 0x06800018,
   .localGet 9, .localGet 16, .i32Store 2 0x0680001C,
   .localGet 8, .localGet 17, .call 50,
   .localGet 8]

def exprAllocNodeInstrs : List Instr :=
  exprAllocComputeInstrs ++ exprAllocLitNatInstrs ++ exprAllocWriteInstrs

set_option maxRecDepth 4096 in
theorem decode_spec_52 :
    Decode.decodeBody spec_52.rawBytes = some ⟨10, exprAllocNodeInstrs⟩ := rfl

/-- Canonical `fmax` word invariant: either `0` (no FVar) or odd `(max_fvar << 1) | 1`. -/
def FmaxBitInv (m : ByteMem) (e : UInt32) : Prop :=
  let fm := m.read32 (exprAddr e + 28)
  fm = 0 ∨ (fm &&& 1) = 1

private theorem fmax_select_inv {x y : UInt32}
    (hx : x = 0 ∨ (x &&& 1) = 1) (hy : y = 0 ∨ (y &&& 1) = 1) :
    let z := if y ≤ x then x else y
    (z = 0 ∨ (z &&& 1) = 1) ∧ (((z &&& 1) != 0) = (((x &&& 1) != 0) || ((y &&& 1) != 0))) := by
  dsimp only
  have hodd_pos : ∀ u : UInt32, (u &&& 1) = 1 → u.toNat ≥ 1 := fun u hu =>
    Classical.byContradiction fun h0 => by
      have : u = 0 := UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by change u.toNat = 0; omega))
      subst this; simp at hu
  rcases hx with rfl | hx1 <;> rcases hy with rfl | hy1
  · simp
  · have hypos := hodd_pos y hy1
    have hnot : ¬ (y ≤ (0 : UInt32)) := by
      rw [UInt32.le_iff_toNat_le]; change ¬ (y.toNat ≤ 0); omega
    simp [hnot, hy1]
  · have hxpos := hodd_pos x hx1
    have hle : (0 : UInt32) ≤ x := by rw [UInt32.le_iff_toNat_le]; change 0 ≤ x.toNat; omega
    simp [hle, hx1]
  · split <;> simp [hx1, hy1]

private theorem u32_select_max_toNat (x y : UInt32) :
    (if y ≤ x then x else y).toNat = Nat.max x.toNat y.toNat := by
  by_cases h : y ≤ x
  · have h' : y.toNat ≤ x.toNat := UInt32.le_iff_toNat_le.mp h
    simp [h, Nat.max_eq_left h']
  · have h' : x.toNat ≤ y.toNat := by
      have := mt UInt32.le_iff_toNat_le.mpr h; omega
    simp [h, Nat.max_eq_right h']

private theorem u32_sub1_if_nz (x : UInt32) :
    (if (x != 0) = true then x - 1 else x).toNat = x.toNat - 1 := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hne : (x != 0) = true := bne_iff_ne.mpr hx
    have hpos : (1 : UInt32).toNat ≤ x.toNat := Classical.byContradiction fun h0 =>
      hx (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by change x.toNat = 0; have : (1 : UInt32).toNat = 1 := rfl; omega)))
    simp only [hne, ↓reduceIte, UInt32.toNat_sub_of_le x 1 (UInt32.le_iff_toNat_le.mpr hpos)]
    rfl

/-- Helper to step past a dead `ifElse` (takes the `else` branch directly). -/
private theorem wp_ifElse_false {env bt tb eb is locals globals mem} {cond : UInt32} {rest Q}
    (hc : (cond != 0) = false)
    (h : WasmWP env eb ⟨locals, globals, mem, rest⟩ (fun cb st1 =>
      match cb with
      | .normal => WasmWP env is st1 Q
      | .br 0 => WasmWP env is st1 Q
      | .br (d + 1) => Q (.br d) st1
      | .ret => Q .ret st1)) :
    WasmWP env (.ifElse bt tb eb :: is) ⟨locals, globals, mem, cond :: rest⟩ Q :=
  wp_ifElse (fun ht => by rw [hc] at ht; cases ht) (fun _ => h)

/-- Helper to step into a live `ifElse` (takes the `then` branch directly). -/
private theorem wp_ifElse_true {env bt tb eb is locals globals mem} {cond : UInt32} {rest Q}
    (hc : (cond != 0) = true)
    (h : WasmWP env tb ⟨locals, globals, mem, rest⟩ (fun cb st1 =>
      match cb with
      | .normal => WasmWP env is st1 Q
      | .br 0 => WasmWP env is st1 Q
      | .br (d + 1) => Q (.br d) st1
      | .ret => Q .ret st1)) :
    WasmWP env (.ifElse bt tb eb :: is) ⟨locals, globals, mem, cond :: rest⟩ Q :=
  wp_ifElse (fun _ => h) (fun hf => by rw [hc] at hf; cases hf)

/-- Pruned VCG tactic: closes statically dead `ifElse` branches immediately using `wp_ifElse_true`/`wp_ifElse_false`. -/
local macro "wasm_vcg_prune" : tactic =>
  `(tactic| (
    repeat (any_goals (
      first
      | (apply wp_ifElse_true; focus (simp [Wasm.VCG.boolToU32_ne_zero, Wasm.VCG.boolToU32_eq_zero,
            Wasm.VCG.boolToU32_or, Wasm.VCG.boolToU32_and, setAt, initLocals]; first | done | decide))
      | (apply wp_ifElse_false; focus (simp [Wasm.VCG.boolToU32_ne_zero, Wasm.VCG.boolToU32_eq_zero,
            Wasm.VCG.boolToU32_or, Wasm.VCG.boolToU32_and, setAt, initLocals]; first | done | decide))
      | wasm_step
    ))
    all_goals try wasm_norm
    all_goals try simp only [true_and, and_true, and_self, or_true, true_or]
    all_goals try trivial
  ))

private theorem bool_or_u32_bne (b1 b2 : Bool) :
    (((if b1 then (1 : UInt32) else 0) ||| (if b2 then (1 : UInt32) else 0)) != 0) = (b1 || b2) := by
  cases b1 <;> cases b2 <;> decide

private theorem bool_or3_u32_bne (b1 b2 b3 : Bool) :
    ((((if b1 then (1 : UInt32) else 0) ||| (if b2 then (1 : UInt32) else 0)) |||
      (if b3 then (1 : UInt32) else 0)) != 0) = (b1 || b2 || b3) := by
  cases b1 <;> cases b2 <;> cases b3 <;> decide

private theorem expr_off_comm5 (e off : UInt32) (hLt : e.toNat < exprMaxEntries) (hOff : off.toNat ≤ 28) :
    (e <<< 5) + (0x06800000 + off) = exprAddr e + off := by
  have h5 : (5 : UInt32) &&& 31 = 5 := by decide
  rw [← h5]; exact expr_off_comm e off hLt hOff

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1200000 in
/-- Phase 1 Hoare triple for `$expr_alloc_node`: computes `(lbr', fmax', hasLp')` with zero memory writes. -/
theorem expr_alloc_compute_triple {m g envV lctx} (A : ArenaValid m g envV lctx)
    (tag a b c d h lbr flags : UInt32) {newExpr : VExpr}
    (hspec : ValidNewExpr A tag a b c d lbr flags newExpr)
    (hfmaxAll : ∀ e, A.exprValid e → FmaxBitInv m e) :
    WasmTriple allKernelEnv
      (fun st => st = ⟨initLocals [tag, a, b, c, d, h, lbr, flags], g, m, []⟩)
      exprAllocComputeInstrs
      (NormalPost (fun st' =>
        st'.stack = [] ∧ st'.globals = g ∧ st'.mem = m ∧
        st'.locals 0 = tag ∧ st'.locals 1 = a ∧ st'.locals 2 = b ∧
        st'.locals 3 = c ∧ st'.locals 4 = d ∧ st'.locals 5 = h ∧
        (st'.locals 6).toNat = newExpr.looseBVarRange ∧
        ((st'.locals 16) = 0 ∨ (st'.locals 16 &&& 1) = 1) ∧
        (((st'.locals 16) &&& 1) != 0) = newExpr.containsFVar ∧
        ((st'.locals 17) != 0) = newExpr.hasLevelParam)) := by
  have hmem := A.mem_size
  have hcall49 : allKernelEnv 49 = some spec_49 := rfl
  have hcall21 : allKernelEnv 21 = some spec_21 := rfl
  rintro _ rfl; unfold exprAllocComputeInstrs NormalPost
  rcases hspec with
    ⟨rfl, rfl, rfl, rfl, rfl, hlt32, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl, hlV, hflp, rfl⟩ |
    ⟨rfl, rfl, rfl, haV, hbV, rfl⟩ |
    ⟨rfl, hbV, hcV, rfl⟩ |
    ⟨rfl, hbV, hcV, rfl⟩ |
    ⟨rfl, hbV, hcV, hdV, rfl⟩ |
    ⟨rfl, rfl, hcV, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, haV, rfl⟩
  · -- tag = 0 (BVar)
    wasm_vcg_prune
    repeat' (apply And.intro)
    all_goals try (simp [setAt, initLocals]; done)
    · simp only [setAt, initLocals, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
                 Option.getD_some, show ((6 : Nat) == 17) = false by decide,
                 show ((6 : Nat) == 16) = false by decide, Bool.false_eq_true, ↓reduceIte]
      rw [UInt32.toNat_add]; have : (1 : UInt32).toNat = 1 := rfl
      rw [this, Nat.mod_eq_of_lt hlt32]; rfl
    · simp [setAt, VExpr.containsFVar]
    · simp [setAt, VExpr.hasLevelParam]
  · -- tag = 1 (FVar)
    wasm_vcg_prune
    have hodd : (((a <<< 1) ||| 1) &&& 1) = 1 := by
      apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [UInt32.toBitVec_and, UInt32.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or,
                 UInt32.toBitVec_ofNat, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
      cases i with
      | zero => simp
      | succ k => simp [Nat.testBit_one_eq_true_iff_self_eq_zero]
    repeat' (apply And.intro)
    all_goals try (simp [setAt, initLocals]; done)
    · simp [setAt, initLocals, VExpr.looseBVarRange]
    · right; simpa [setAt] using hodd
    · simp [setAt, hodd, VExpr.containsFVar]
    · simp [setAt, VExpr.hasLevelParam]
  · -- tag = 2 (Sort)
    wasm_vcg_prune
    repeat' (apply And.intro)
    all_goals try (simp [setAt, initLocals]; done)
    · simp [setAt, initLocals, VExpr.looseBVarRange]
    · simp [setAt, VExpr.containsFVar]
    · have h1 : (1 : UInt32) &&& 31 = 1 := by decide
      simpa [setAt, h1, VExpr.hasLevelParam] using hflp
  · -- tag = 4 (App)
    have haLt := A.expr_valid_lt a haV; have hbLt := A.expr_valid_lt b hbV
    have haSh := expr_shl5_toNat a haLt; have hbSh := expr_shl5_toNat b hbLt
    have hbdA : ∀ off : UInt32, off.toNat ≤ 0x0680001C →
        (a <<< (5 &&& 31)).toNat + off.toNat < 2 ^ 32 ∧ (a <<< (5 &&& 31)).toNat + off.toNat + 4 ≤ m.sizeBytes := by
      intro off hoff; rw [haSh]; unfold exprMaxEntries Kernel.memSizeBytes at *; omega
    have hbdB : ∀ off : UInt32, off.toNat ≤ 0x0680001C →
        (b <<< (5 &&& 31)).toNat + off.toNat < 2 ^ 32 ∧ (b <<< (5 &&& 31)).toNat + off.toNat + 4 ≤ m.sizeBytes := by
      intro off hoff; rw [hbSh]; unfold exprMaxEntries Kernel.memSizeBytes at *; omega
    have := (hbdA 0x06800018 (by decide)).1; have := (hbdA 0x06800018 (by decide)).2
    have := (hbdB 0x06800018 (by decide)).1; have := (hbdB 0x06800018 (by decide)).2
    have := (hbdA 0x0680001C (by decide)).1; have := (hbdA 0x0680001C (by decide)).2
    have := (hbdB 0x0680001C (by decide)).1; have := (hbdB 0x0680001C (by decide)).2
    wasm_vcg_prune
    wasm_call hcall49 decode_spec_49 (expr_get_has_lp_triple allKernelEnv a g m haLt hmem)
    · simp [setAt, initLocals]
    · intro st1 ⟨hstk1, hg1, hm1⟩
      refine ⟨[if exprHasLpBit m a then 1 else 0], by rw [hstk1]; rfl, ?_⟩
      rw [hg1, hm1]; wasm_vcg
      wasm_call hcall49 decode_spec_49 (expr_get_has_lp_triple allKernelEnv b g m hbLt hmem)
      · simp
      · intro st2 ⟨hstk2, hg2, hm2⟩
        refine ⟨[if exprHasLpBit m b then 1 else 0], by rw [hstk2]; rfl, ?_⟩
        rw [hg2, hm2]; wasm_vcg
        have ha24 : (a <<< 5) + 0x06800018 = exprAddr a + 24 := expr_off_comm5 a 24 haLt (by decide)
        have hb24 : (b <<< 5) + 0x06800018 = exprAddr b + 24 := expr_off_comm5 b 24 hbLt (by decide)
        have ha28 : (a <<< 5) + 0x0680001C = exprAddr a + 28 := expr_off_comm5 a 28 haLt (by decide)
        have hb28 : (b <<< 5) + 0x0680001C = exprAddr b + 28 := expr_off_comm5 b 28 hbLt (by decide)
        have hf := fmax_select_inv (hfmaxAll a haV) (hfmaxAll b hbV)
        repeat' (apply And.intro)
        all_goals try (simp [setAt, initLocals]; done)
        · simp [ha24, hb24, u32_select_max_toNat, A.expr_lbr_sound a haV, A.expr_lbr_sound b hbV, VExpr.looseBVarRange]
        · simpa [ha28, hb28] using hf.1
        · simpa [ha28, hb28, A.expr_fvar_sound a haV, A.expr_fvar_sound b hbV, VExpr.containsFVar] using hf.2
        · simp [bool_or_u32_bne, A.expr_lp_sound a haV, A.expr_lp_sound b hbV, VExpr.hasLevelParam]
  · -- tag = 5 (Lam)
    have hbLt := A.expr_valid_lt b hbV; have hcLt := A.expr_valid_lt c hcV
    have hbSh := expr_shl5_toNat b hbLt; have hcSh := expr_shl5_toNat c hcLt
    have hbdB : ∀ off : UInt32, off.toNat ≤ 0x0680001C →
        (b <<< (5 &&& 31)).toNat + off.toNat < 2 ^ 32 ∧ (b <<< (5 &&& 31)).toNat + off.toNat + 4 ≤ m.sizeBytes := by
      intro off hoff; rw [hbSh]; unfold exprMaxEntries Kernel.memSizeBytes at *; omega
    have hbdC : ∀ off : UInt32, off.toNat ≤ 0x0680001C →
        (c <<< (5 &&& 31)).toNat + off.toNat < 2 ^ 32 ∧ (c <<< (5 &&& 31)).toNat + off.toNat + 4 ≤ m.sizeBytes := by
      intro off hoff; rw [hcSh]; unfold exprMaxEntries Kernel.memSizeBytes at *; omega
    have := (hbdB 0x06800018 (by decide)).1; have := (hbdB 0x06800018 (by decide)).2
    have := (hbdC 0x06800018 (by decide)).1; have := (hbdC 0x06800018 (by decide)).2
    have := (hbdB 0x0680001C (by decide)).1; have := (hbdB 0x0680001C (by decide)).2
    have := (hbdC 0x0680001C (by decide)).1; have := (hbdC 0x0680001C (by decide)).2
    have hb24 : (b <<< 5) + 0x06800018 = exprAddr b + 24 := expr_off_comm5 b 24 hbLt (by decide)
    have hc24 : (c <<< 5) + 0x06800018 = exprAddr c + 24 := expr_off_comm5 c 24 hcLt (by decide)
    have hb28 : (b <<< 5) + 0x0680001C = exprAddr b + 28 := expr_off_comm5 b 28 hbLt (by decide)
    have hc28 : (c <<< 5) + 0x0680001C = exprAddr c + 28 := expr_off_comm5 c 28 hcLt (by decide)
    wasm_vcg_prune
    all_goals
      rename_i hnz
      wasm_call hcall49 decode_spec_49 (expr_get_has_lp_triple allKernelEnv b g m hbLt hmem)
      · simp
      · intro st1 ⟨hstk1, hg1, hm1⟩
        refine ⟨[if exprHasLpBit m b then 1 else 0], by rw [hstk1]; rfl, ?_⟩
        rw [hg1, hm1]; wasm_vcg
        wasm_call hcall49 decode_spec_49 (expr_get_has_lp_triple allKernelEnv c g m hcLt hmem)
        · simp
        · intro st2 ⟨hstk2, hg2, hm2⟩
          refine ⟨[if exprHasLpBit m c then 1 else 0], by rw [hstk2]; rfl, ?_⟩
          rw [hg2, hm2]; wasm_vcg
          have hf := fmax_select_inv (hfmaxAll b hbV) (hfmaxAll c hcV)
          repeat' (apply And.intro)
          all_goals try (simp [setAt, initLocals]; done)
          · simp [hb24, hc24, u32_select_max_toNat, A.expr_lbr_sound b hbV]
            have hsub := u32_sub1_if_nz (m.read32 (exprAddr c + 24))
            rw [A.expr_lbr_sound c hcV] at hsub
            simp [hc24] at hnz
            first
            | (have h1 : (m.read32 (exprAddr c + 24) != 0) = true := bne_iff_ne.mpr hnz
               simp only [h1, ↓reduceIte] at hsub; simp [hsub, VExpr.looseBVarRange])
            | (simp only [hnz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hsub; simp [hnz, hsub, VExpr.looseBVarRange])
          · simpa [hb28, hc28] using hf.1
          · simpa [hb28, hc28, A.expr_fvar_sound b hbV, A.expr_fvar_sound c hcV, VExpr.containsFVar] using hf.2
          · simp [bool_or_u32_bne, A.expr_lp_sound b hbV, A.expr_lp_sound c hcV, VExpr.hasLevelParam]
  · -- tag = 6 (ForallE)
    have hbLt := A.expr_valid_lt b hbV; have hcLt := A.expr_valid_lt c hcV
    have hbSh := expr_shl5_toNat b hbLt; have hcSh := expr_shl5_toNat c hcLt
    have hbdB : ∀ off : UInt32, off.toNat ≤ 0x0680001C →
        (b <<< (5 &&& 31)).toNat + off.toNat < 2 ^ 32 ∧ (b <<< (5 &&& 31)).toNat + off.toNat + 4 ≤ m.sizeBytes := by
      intro off hoff; rw [hbSh]; unfold exprMaxEntries Kernel.memSizeBytes at *; omega
    have hbdC : ∀ off : UInt32, off.toNat ≤ 0x0680001C →
        (c <<< (5 &&& 31)).toNat + off.toNat < 2 ^ 32 ∧ (c <<< (5 &&& 31)).toNat + off.toNat + 4 ≤ m.sizeBytes := by
      intro off hoff; rw [hcSh]; unfold exprMaxEntries Kernel.memSizeBytes at *; omega
    have := (hbdB 0x06800018 (by decide)).1; have := (hbdB 0x06800018 (by decide)).2
    have := (hbdC 0x06800018 (by decide)).1; have := (hbdC 0x06800018 (by decide)).2
    have := (hbdB 0x0680001C (by decide)).1; have := (hbdB 0x0680001C (by decide)).2
    have := (hbdC 0x0680001C (by decide)).1; have := (hbdC 0x0680001C (by decide)).2
    have hb24 : (b <<< 5) + 0x06800018 = exprAddr b + 24 := expr_off_comm5 b 24 hbLt (by decide)
    have hc24 : (c <<< 5) + 0x06800018 = exprAddr c + 24 := expr_off_comm5 c 24 hcLt (by decide)
    have hb28 : (b <<< 5) + 0x0680001C = exprAddr b + 28 := expr_off_comm5 b 28 hbLt (by decide)
    have hc28 : (c <<< 5) + 0x0680001C = exprAddr c + 28 := expr_off_comm5 c 28 hcLt (by decide)
    wasm_vcg_prune
    all_goals
      rename_i hnz
      wasm_call hcall49 decode_spec_49 (expr_get_has_lp_triple allKernelEnv b g m hbLt hmem)
      · simp
      · intro st1 ⟨hstk1, hg1, hm1⟩
        refine ⟨[if exprHasLpBit m b then 1 else 0], by rw [hstk1]; rfl, ?_⟩
        rw [hg1, hm1]; wasm_vcg
        wasm_call hcall49 decode_spec_49 (expr_get_has_lp_triple allKernelEnv c g m hcLt hmem)
        · simp
        · intro st2 ⟨hstk2, hg2, hm2⟩
          refine ⟨[if exprHasLpBit m c then 1 else 0], by rw [hstk2]; rfl, ?_⟩
          rw [hg2, hm2]; wasm_vcg
          have hf := fmax_select_inv (hfmaxAll b hbV) (hfmaxAll c hcV)
          repeat' (apply And.intro)
          all_goals try (simp [setAt, initLocals]; done)
          · simp [hb24, hc24, u32_select_max_toNat, A.expr_lbr_sound b hbV]
            have hsub := u32_sub1_if_nz (m.read32 (exprAddr c + 24))
            rw [A.expr_lbr_sound c hcV] at hsub
            simp [hc24] at hnz
            first
            | (have h1 : (m.read32 (exprAddr c + 24) != 0) = true := bne_iff_ne.mpr hnz
               simp only [h1, ↓reduceIte] at hsub; simp [hsub, VExpr.looseBVarRange])
            | (simp only [hnz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hsub; simp [hnz, hsub, VExpr.looseBVarRange])
          · simpa [hb28, hc28] using hf.1
          · simpa [hb28, hc28, A.expr_fvar_sound b hbV, A.expr_fvar_sound c hcV, VExpr.containsFVar] using hf.2
          · simp [bool_or_u32_bne, A.expr_lp_sound b hbV, A.expr_lp_sound c hcV, VExpr.hasLevelParam]
  · -- tag = 7 (LetE)
    have hbLt := A.expr_valid_lt b hbV; have hcLt := A.expr_valid_lt c hcV; have hdLt := A.expr_valid_lt d hdV
    have hbSh := expr_shl5_toNat b hbLt; have hcSh := expr_shl5_toNat c hcLt; have hdSh := expr_shl5_toNat d hdLt
    have hbdB : ∀ off : UInt32, off.toNat ≤ 0x0680001C →
        (b <<< (5 &&& 31)).toNat + off.toNat < 2 ^ 32 ∧ (b <<< (5 &&& 31)).toNat + off.toNat + 4 ≤ m.sizeBytes := by
      intro off hoff; rw [hbSh]; unfold exprMaxEntries Kernel.memSizeBytes at *; omega
    have hbdC : ∀ off : UInt32, off.toNat ≤ 0x0680001C →
        (c <<< (5 &&& 31)).toNat + off.toNat < 2 ^ 32 ∧ (c <<< (5 &&& 31)).toNat + off.toNat + 4 ≤ m.sizeBytes := by
      intro off hoff; rw [hcSh]; unfold exprMaxEntries Kernel.memSizeBytes at *; omega
    have hbdD : ∀ off : UInt32, off.toNat ≤ 0x0680001C →
        (d <<< (5 &&& 31)).toNat + off.toNat < 2 ^ 32 ∧ (d <<< (5 &&& 31)).toNat + off.toNat + 4 ≤ m.sizeBytes := by
      intro off hoff; rw [hdSh]; unfold exprMaxEntries Kernel.memSizeBytes at *; omega
    have := (hbdB 0x06800018 (by decide)).1; have := (hbdB 0x06800018 (by decide)).2
    have := (hbdC 0x06800018 (by decide)).1; have := (hbdC 0x06800018 (by decide)).2
    have := (hbdD 0x06800018 (by decide)).1; have := (hbdD 0x06800018 (by decide)).2
    have := (hbdB 0x0680001C (by decide)).1; have := (hbdB 0x0680001C (by decide)).2
    have := (hbdC 0x0680001C (by decide)).1; have := (hbdC 0x0680001C (by decide)).2
    have := (hbdD 0x0680001C (by decide)).1; have := (hbdD 0x0680001C (by decide)).2
    have hb24 : (b <<< 5) + 0x06800018 = exprAddr b + 24 := expr_off_comm5 b 24 hbLt (by decide)
    have hc24 : (c <<< 5) + 0x06800018 = exprAddr c + 24 := expr_off_comm5 c 24 hcLt (by decide)
    have hd24 : (d <<< 5) + 0x06800018 = exprAddr d + 24 := expr_off_comm5 d 24 hdLt (by decide)
    have hb28 : (b <<< 5) + 0x0680001C = exprAddr b + 28 := expr_off_comm5 b 28 hbLt (by decide)
    have hc28 : (c <<< 5) + 0x0680001C = exprAddr c + 28 := expr_off_comm5 c 28 hcLt (by decide)
    have hd28 : (d <<< 5) + 0x0680001C = exprAddr d + 28 := expr_off_comm5 d 28 hdLt (by decide)
    wasm_vcg_prune
    all_goals
      rename_i hnz
      wasm_call hcall21 decode_spec_21
        (u32_max_triple allKernelEnv (m.read32 ((b <<< 5) + 0x06800018)) (m.read32 ((c <<< 5) + 0x06800018)) g m)
      · simp [setAt, initLocals]
      · intro st1 ⟨hstk1, hg1, hm1⟩
        refine ⟨[_], by rw [hstk1]; rfl, ?_⟩
        rw [hg1, hm1]; wasm_vcg
        wasm_call hcall21 decode_spec_21
          (u32_max_triple allKernelEnv (m.read32 ((b <<< 5) + 0x0680001C)) (m.read32 ((c <<< 5) + 0x0680001C)) g m)
        · simp [setAt, initLocals]
        · intro st2 ⟨hstk2, hg2, hm2⟩
          refine ⟨[_], by rw [hstk2]; rfl, ?_⟩
          rw [hg2, hm2]; wasm_vcg
          wasm_call hcall21 decode_spec_21
            (u32_max_triple allKernelEnv
              (if m.read32 ((c <<< 5) + 0x0680001C) ≤ m.read32 ((b <<< 5) + 0x0680001C)
               then m.read32 ((b <<< 5) + 0x0680001C) else m.read32 ((c <<< 5) + 0x0680001C))
              (m.read32 ((d <<< 5) + 0x0680001C)) g m)
          · simp [setAt, initLocals]
          · intro st3 ⟨hstk3, hg3, hm3⟩
            refine ⟨[_], by rw [hstk3]; rfl, ?_⟩
            rw [hg3, hm3]; wasm_vcg
            wasm_call hcall49 decode_spec_49 (expr_get_has_lp_triple allKernelEnv b g m hbLt hmem)
            · simp [setAt, initLocals]
            · intro st4 ⟨hstk4, hg4, hm4⟩
              refine ⟨[_], by rw [hstk4]; rfl, ?_⟩
              rw [hg4, hm4]; wasm_vcg
              wasm_call hcall49 decode_spec_49 (expr_get_has_lp_triple allKernelEnv c g m hcLt hmem)
              · simp [setAt, initLocals]
              · intro st5 ⟨hstk5, hg5, hm5⟩
                refine ⟨[_], by rw [hstk5]; rfl, ?_⟩
                rw [hg5, hm5]; wasm_vcg
                wasm_call hcall49 decode_spec_49 (expr_get_has_lp_triple allKernelEnv d g m hdLt hmem)
                · simp [setAt, initLocals]
                · intro st6 ⟨hstk6, hg6, hm6⟩
                  refine ⟨[_], by rw [hstk6]; rfl, ?_⟩
                  rw [hg6, hm6]; wasm_vcg
                  have hf12 := fmax_select_inv (hfmaxAll b hbV) (hfmaxAll c hcV)
                  have hf123 := fmax_select_inv hf12.1 (hfmaxAll d hdV)
                  repeat' (apply And.intro)
                  all_goals try (simp [setAt, initLocals]; done)
                  · simp [hb24, hc24, hd24, u32_select_max_toNat, A.expr_lbr_sound b hbV, A.expr_lbr_sound c hcV]
                    have hsub := u32_sub1_if_nz (m.read32 (exprAddr d + 24))
                    rw [A.expr_lbr_sound d hdV] at hsub
                    simp [hd24] at hnz
                    first
                    | (have h1 : (m.read32 (exprAddr d + 24) != 0) = true := bne_iff_ne.mpr hnz
                       simp only [h1, ↓reduceIte] at hsub; simp [hsub, VExpr.looseBVarRange])
                    | (simp only [hnz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hsub; simp [hnz, hsub, VExpr.looseBVarRange])
                  · simpa [setAt, hb28, hc28, hd28] using hf123.1
                  · simp only [setAt, hb28, hc28, hd28, VExpr.containsFVar]
                    simpa [hf12.2, A.expr_fvar_sound b hbV, A.expr_fvar_sound c hcV, A.expr_fvar_sound d hdV] using hf123.2
                  · simp [setAt, bool_or3_u32_bne, A.expr_lp_sound b hbV, A.expr_lp_sound c hcV,
                          A.expr_lp_sound d hdV, VExpr.hasLevelParam]
  · -- tag = 10 (Proj)
    have hcLt := A.expr_valid_lt c hcV; have hcSh := expr_shl5_toNat c hcLt
    have hbdC : ∀ off : UInt32, off.toNat ≤ 0x0680001C →
        (c <<< (5 &&& 31)).toNat + off.toNat < 2 ^ 32 ∧ (c <<< (5 &&& 31)).toNat + off.toNat + 4 ≤ m.sizeBytes := by
      intro off hoff; rw [hcSh]; unfold exprMaxEntries Kernel.memSizeBytes at *; omega
    have := (hbdC 0x06800018 (by decide)).1; have := (hbdC 0x06800018 (by decide)).2
    have := (hbdC 0x0680001C (by decide)).1; have := (hbdC 0x0680001C (by decide)).2
    wasm_vcg_prune
    wasm_call hcall49 decode_spec_49 (expr_get_has_lp_triple allKernelEnv c g m hcLt hmem)
    · simp
    · intro st1 ⟨hstk1, hg1, hm1⟩
      refine ⟨[_], by rw [hstk1]; rfl, ?_⟩
      rw [hg1, hm1]; wasm_vcg
      have hc24 : (c <<< 5) + 0x06800018 = exprAddr c + 24 := expr_off_comm5 c 24 hcLt (by decide)
      have hc28 : (c <<< 5) + 0x0680001C = exprAddr c + 28 := expr_off_comm5 c 28 hcLt (by decide)
      repeat' (apply And.intro)
      all_goals try (simp [setAt, initLocals]; done)
      · simp [hc24, A.expr_lbr_sound c hcV, VExpr.looseBVarRange]
      · simpa [hc28, FmaxBitInv] using hfmaxAll c hcV
      · simp [hc28, A.expr_fvar_sound c hcV, VExpr.containsFVar]
      · cases hlp : exprHasLpBit m c <;> simp [← A.expr_lp_sound c hcV, hlp, VExpr.hasLevelParam]
  · -- tag = 11 (MData)
    have haLt := A.expr_valid_lt a haV; have haSh := expr_shl5_toNat a haLt
    have hbdA : ∀ off : UInt32, off.toNat ≤ 0x0680001C →
        (a <<< (5 &&& 31)).toNat + off.toNat < 2 ^ 32 ∧ (a <<< (5 &&& 31)).toNat + off.toNat + 4 ≤ m.sizeBytes := by
      intro off hoff; rw [haSh]; unfold exprMaxEntries Kernel.memSizeBytes at *; omega
    have := (hbdA 0x06800018 (by decide)).1; have := (hbdA 0x06800018 (by decide)).2
    have := (hbdA 0x0680001C (by decide)).1; have := (hbdA 0x0680001C (by decide)).2
    wasm_vcg_prune
    wasm_call hcall49 decode_spec_49 (expr_get_has_lp_triple allKernelEnv a g m haLt hmem)
    · simp
    · intro st1 ⟨hstk1, hg1, hm1⟩
      refine ⟨[_], by rw [hstk1]; rfl, ?_⟩
      rw [hg1, hm1]; wasm_vcg
      have ha24 : (a <<< 5) + 0x06800018 = exprAddr a + 24 := expr_off_comm5 a 24 haLt (by decide)
      have ha28 : (a <<< 5) + 0x0680001C = exprAddr a + 28 := expr_off_comm5 a 28 haLt (by decide)
      repeat' (apply And.intro)
      all_goals try (simp [setAt, initLocals]; done)
      · simp [ha24, A.expr_lbr_sound a haV, VExpr.looseBVarRange]
      · simpa [ha28, FmaxBitInv] using hfmaxAll a haV
      · simp [ha28, A.expr_fvar_sound a haV, VExpr.containsFVar]
      · cases hlp : exprHasLpBit m a <;> simp [← A.expr_lp_sound a haV, hlp, VExpr.hasLevelParam]

set_option maxRecDepth 4096 in
/-- Phase 3 Hoare triple for `$expr_alloc_node`: writes 8-word node at `exprAddr (g 3)`,
    sets `expr_has_lp`, bumps `g 3`, and proves `Modifies (ExprNodeModRegion (g 3)) {3}`. -/
theorem expr_alloc_write_triple (tag a b c d h lbr' fmax' hasLp' : UInt32)
    (g : Nat → UInt32) (m : ByteMem) (l0 : Nat → UInt32)
    (hl0 : l0 0 = tag ∧ l0 1 = a ∧ l0 2 = b ∧ l0 3 = c ∧ l0 4 = d ∧
           l0 5 = h ∧ l0 6 = lbr' ∧ l0 16 = fmax' ∧ l0 17 = hasLp')
    (hidLt : (g 3).toNat < exprMaxEntries) (hmem : Kernel.memSizeBytes ≤ m.sizeBytes) :
    let id := g 3
    WasmTriple allKernelEnv
      (fun st => st = ⟨l0, g, m, []⟩)
      exprAllocWriteInstrs
      (FuncPost (fun st' =>
        st'.stack = [id] ∧ st'.globals = setAt g 3 (id + 1) ∧
        Modifies (ExprNodeModRegion id) (fun i => i = 3) ⟨l0, g, m, []⟩ st' ∧
        st'.mem.read32 (exprAddr id) = tag ∧
        st'.mem.read32 (exprAddr id + 4) = a ∧
        st'.mem.read32 (exprAddr id + 8) = b ∧
        st'.mem.read32 (exprAddr id + 12) = c ∧
        st'.mem.read32 (exprAddr id + 16) = d ∧
        st'.mem.read32 (exprAddr id + 24) = lbr' ∧
        st'.mem.read32 (exprAddr id + 28) = fmax' ∧
        exprHasLpBit st'.mem id = (hasLp' != 0) ∧
        (∀ e : UInt32, e.toNat < exprMaxEntries → e ≠ id → exprHasLpBit st'.mem e = exprHasLpBit m e))) := by
  intro id
  have hcall50 : allKernelEnv 50 = some spec_50 := rfl
  have hidLt' : id.toNat < exprMaxEntries := hidLt
  have hidSh := expr_shl5_toNat id hidLt'
  have hidAddr := exprAddr_toNat id hidLt'
  have hmem24 : 20 + 4 ≤ m.sizeBytes := by unfold Kernel.memSizeBytes at hmem; omega
  have hbd : ∀ off : UInt32, off.toNat ≤ 0x0680001C →
      (id <<< (5 &&& 31)).toNat + off.toNat < 2 ^ 32 ∧
      (id <<< (5 &&& 31)).toNat + off.toNat + 4 ≤ m.sizeBytes := by
    intro off hoff; rw [hidSh]; unfold exprMaxEntries Kernel.memSizeBytes at *; omega
  have hnw00 : (g 3 <<< (5 &&& 31)).toNat + (0x06800000 : UInt32).toNat < 2 ^ 32 := (hbd 0x06800000 (by decide)).1
  have hbd00 : (g 3 <<< (5 &&& 31)).toNat + (0x06800000 : UInt32).toNat + 4 ≤ m.sizeBytes := (hbd 0x06800000 (by decide)).2
  have hnw04 : (g 3 <<< (5 &&& 31)).toNat + (0x06800004 : UInt32).toNat < 2 ^ 32 := (hbd 0x06800004 (by decide)).1
  have hbd04 : (g 3 <<< (5 &&& 31)).toNat + (0x06800004 : UInt32).toNat + 4 ≤ m.sizeBytes := (hbd 0x06800004 (by decide)).2
  have hnw08 : (g 3 <<< (5 &&& 31)).toNat + (0x06800008 : UInt32).toNat < 2 ^ 32 := (hbd 0x06800008 (by decide)).1
  have hbd08 : (g 3 <<< (5 &&& 31)).toNat + (0x06800008 : UInt32).toNat + 4 ≤ m.sizeBytes := (hbd 0x06800008 (by decide)).2
  have hnw0C : (g 3 <<< (5 &&& 31)).toNat + (0x0680000C : UInt32).toNat < 2 ^ 32 := (hbd 0x0680000C (by decide)).1
  have hbd0C : (g 3 <<< (5 &&& 31)).toNat + (0x0680000C : UInt32).toNat + 4 ≤ m.sizeBytes := (hbd 0x0680000C (by decide)).2
  have hnw10 : (g 3 <<< (5 &&& 31)).toNat + (0x06800010 : UInt32).toNat < 2 ^ 32 := (hbd 0x06800010 (by decide)).1
  have hbd10 : (g 3 <<< (5 &&& 31)).toNat + (0x06800010 : UInt32).toNat + 4 ≤ m.sizeBytes := (hbd 0x06800010 (by decide)).2
  have hnw14 : (g 3 <<< (5 &&& 31)).toNat + (0x06800014 : UInt32).toNat < 2 ^ 32 := (hbd 0x06800014 (by decide)).1
  have hbd14 : (g 3 <<< (5 &&& 31)).toNat + (0x06800014 : UInt32).toNat + 4 ≤ m.sizeBytes := (hbd 0x06800014 (by decide)).2
  have hnw18 : (g 3 <<< (5 &&& 31)).toNat + (0x06800018 : UInt32).toNat < 2 ^ 32 := (hbd 0x06800018 (by decide)).1
  have hbd18 : (g 3 <<< (5 &&& 31)).toNat + (0x06800018 : UInt32).toNat + 4 ≤ m.sizeBytes := (hbd 0x06800018 (by decide)).2
  have hnw1C : (g 3 <<< (5 &&& 31)).toNat + (0x0680001C : UInt32).toNat < 2 ^ 32 := (hbd 0x0680001C (by decide)).1
  have hbd1C : (g 3 <<< (5 &&& 31)).toNat + (0x0680001C : UInt32).toNat + 4 ≤ m.sizeBytes := (hbd 0x0680001C (by decide)).2
  have hneSeg : (id == 0x015FFFF0) = false := by
    apply beq_false_of_ne; intro h0
    have h1 := congrArg UInt32.toNat h0
    have h2 : (0x015FFFF0 : UInt32).toNat = 0x015FFFF0 := by decide
    unfold exprMaxEntries at hidLt'; omega
  have hltOom : decide ((0x03CBFFF0 : UInt32) ≤ id) = false := by
    apply decide_eq_false; rw [UInt32.le_iff_toNat_le]
    have h2 : (0x03CBFFF0 : UInt32).toNat = 0x03CBFFF0 := by decide
    unfold exprMaxEntries at hidLt'; omega
  rintro _ rfl; unfold exprAllocWriteInstrs FuncPost
  have h20 : (20 : UInt32).toNat + 4 ≤ m.sizeBytes := by
    have : (20 : UInt32).toNat = 20 := rfl; omega
  apply wp_i32Const; apply wp_i32Const; apply wp_i32Load0 h20
  apply wp_i32Const; apply wp_i32Add
  apply wp_i32Store0 h20; intro m0 hm0; have hsz0 := ByteMem.store32_sizeBytes hm0
  apply wp_globalGet; wasm_norm; apply wp_localSet
  apply wp_localGet; wasm_norm; apply wp_i32Const; apply wp_i32Eq; wasm_norm
  apply wp_ifElse
  · intro hEq; simp only [Wasm.VCG.boolToU32_ne_zero] at hEq; rw [hneSeg] at hEq; cases hEq
  · intro _
    apply wp_localGet; wasm_norm; apply wp_i32Const; apply wp_i32GeU; wasm_norm
    apply wp_ifElse
    · intro hGe; simp only [Wasm.VCG.boolToU32_ne_zero] at hGe; rw [hltOom] at hGe; cases hGe
    · intro _
      apply wp_nil; dsimp only
      apply wp_nil; dsimp only
      apply wp_localGet; wasm_norm; apply wp_i32Const; apply wp_i32Add; apply wp_globalSet
      apply wp_localGet; wasm_norm; apply wp_i32Const; apply wp_i32Shl; apply wp_localSet
      apply wp_localGet; wasm_norm; apply wp_localGet; wasm_norm
      apply wp_i32Store_add hnw00 (by rw [hsz0]; exact hbd00); intro m1 hm1; have hsz1 := ByteMem.store32_sizeBytes hm1
      apply wp_localGet; wasm_norm; apply wp_localGet; wasm_norm
      apply wp_i32Store_add hnw04 (by rw [hsz1, hsz0]; exact hbd04); intro m2 hm2; have hsz2 := ByteMem.store32_sizeBytes hm2
      apply wp_localGet; wasm_norm; apply wp_localGet; wasm_norm
      apply wp_i32Store_add hnw08 (by rw [hsz2, hsz1, hsz0]; exact hbd08); intro m3 hm3; have hsz3 := ByteMem.store32_sizeBytes hm3
      apply wp_localGet; wasm_norm; apply wp_localGet; wasm_norm
      apply wp_i32Store_add hnw0C (by rw [hsz3, hsz2, hsz1, hsz0]; exact hbd0C); intro m4 hm4; have hsz4 := ByteMem.store32_sizeBytes hm4
      apply wp_localGet; wasm_norm; apply wp_localGet; wasm_norm
      apply wp_i32Store_add hnw10 (by rw [hsz4, hsz3, hsz2, hsz1, hsz0]; exact hbd10); intro m5 hm5; have hsz5 := ByteMem.store32_sizeBytes hm5
      apply wp_localGet; wasm_norm; apply wp_localGet; wasm_norm
      apply wp_i32Store_add hnw14 (by rw [hsz5, hsz4, hsz3, hsz2, hsz1, hsz0]; exact hbd14); intro m6 hm6; have hsz6 := ByteMem.store32_sizeBytes hm6
      apply wp_localGet; wasm_norm; apply wp_localGet; wasm_norm
      apply wp_i32Store_add hnw18 (by rw [hsz6, hsz5, hsz4, hsz3, hsz2, hsz1, hsz0]; exact hbd18); intro m7 hm7; have hsz7 := ByteMem.store32_sizeBytes hm7
      apply wp_localGet; wasm_norm; apply wp_localGet; wasm_norm
      apply wp_i32Store_add hnw1C (by rw [hsz7, hsz6, hsz5, hsz4, hsz3, hsz2, hsz1, hsz0]; exact hbd1C); intro m8 hm8; have hsz8 := ByteMem.store32_sizeBytes hm8
      apply wp_localGet; wasm_norm; apply wp_localGet; wasm_norm
      have hm8sz : Kernel.memSizeBytes ≤ m8.sizeBytes := by
        rw [hsz8, hsz7, hsz6, hsz5, hsz4, hsz3, hsz2, hsz1, hsz0]; exact hmem
      have hloc17 : setAt (setAt l0 8 id) 9 (id <<< (5 &&& 31)) 17 = hasLp' := by
        simp [setAt, hl0.2.2.2.2.2.2.2.2]
      wasm_call hcall50 decode_spec_50 (expr_set_has_lp_triple allKernelEnv id hasLp' (setAt g 3 (id + 1)) m8 hidLt hm8sz)
      · simp [setAt, hl0.2.2.2.2.2.2.2.2, id]
      · intro stF ⟨hstkF, hgF, hmodF, hlpSelf, hlpOther⟩
        refine ⟨[], by rw [hstkF]; rfl, ?_⟩
        wasm_vcg
        have heq0 : (id <<< (5 &&& 31)) + 0x06800000 = exprAddr id := by simpa using expr_off_comm id 0 hidLt' (by decide)
        have heq4 : (id <<< (5 &&& 31)) + 0x06800004 = exprAddr id + 4 := expr_off_comm id 4 hidLt' (by decide)
        have heq8 : (id <<< (5 &&& 31)) + 0x06800008 = exprAddr id + 8 := expr_off_comm id 8 hidLt' (by decide)
        have heq12 : (id <<< (5 &&& 31)) + 0x0680000C = exprAddr id + 12 := expr_off_comm id 12 hidLt' (by decide)
        have heq16 : (id <<< (5 &&& 31)) + 0x06800010 = exprAddr id + 16 := expr_off_comm id 16 hidLt' (by decide)
        have heq20 : (id <<< (5 &&& 31)) + 0x06800014 = exprAddr id + 20 := expr_off_comm id 20 hidLt' (by decide)
        have heq24 : (id <<< (5 &&& 31)) + 0x06800018 = exprAddr id + 24 := expr_off_comm id 24 hidLt' (by decide)
        have heq28 : (id <<< (5 &&& 31)) + 0x0680001C = exprAddr id + 28 := expr_off_comm id 28 hidLt' (by decide)
        simp only [show ((0 : Nat) == 9) = false by decide, show ((0 : Nat) == 8) = false by decide,
                   show ((1 : Nat) == 9) = false by decide, show ((1 : Nat) == 8) = false by decide,
                   show ((2 : Nat) == 9) = false by decide, show ((2 : Nat) == 8) = false by decide,
                   show ((3 : Nat) == 9) = false by decide, show ((3 : Nat) == 8) = false by decide,
                   show ((4 : Nat) == 9) = false by decide, show ((4 : Nat) == 8) = false by decide,
                   show ((5 : Nat) == 9) = false by decide, show ((5 : Nat) == 8) = false by decide,
                   show ((6 : Nat) == 9) = false by decide, show ((6 : Nat) == 8) = false by decide,
                   show ((16 : Nat) == 9) = false by decide, show ((16 : Nat) == 8) = false by decide,
                   Bool.false_eq_true, ↓reduceIte,
                   hl0.1, hl0.2.1, hl0.2.2.1, hl0.2.2.2.1, hl0.2.2.2.2.1,
                   hl0.2.2.2.2.2.1, hl0.2.2.2.2.2.2.1, hl0.2.2.2.2.2.2.2.1] at hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8
        rw [heq0] at hm1; rw [heq4] at hm2; rw [heq8] at hm3; rw [heq12] at hm4
        rw [heq16] at hm5; rw [heq20] at hm6; rw [heq24] at hm7; rw [heq28] at hm8
        have htoN : ∀ off : UInt32, off.toNat ≤ 28 → (exprAddr id + off).toNat = (exprAddr id).toNat + off.toNat := by
          intro off hoff; rw [UInt32.toNat_add, hidAddr]; unfold exprMaxEntries at hidLt'; omega
        have hnwId : ∀ off : UInt32, off.toNat ≤ 28 → (exprAddr id + off).toNat + 4 ≤ 2 ^ 32 := by
          intro off hoff; rw [htoN off hoff]; unfold exprMaxEntries at hidLt'; omega
        have hW_stat : ∀ k, k < 4 → ExprNodeModRegion id ((20 : UInt32).toNat + k) := by
          intro k hk; have : (20 : UInt32).toNat = 20 := rfl; exact Or.inl ⟨by omega, by omega⟩
        have hW_node : ∀ (off : UInt32), off.toNat ≤ 28 →
            ∀ k, k < 4 → ExprNodeModRegion id ((exprAddr id + off).toNat + k) := by
          intro off hoff k hk
          rw [htoN off hoff]
          exact Or.inr (Or.inl ⟨by omega, by omega⟩)
        have hmod0 : Modifies (ExprNodeModRegion id) (fun i => i = 3) ⟨l0, g, m, []⟩ ⟨l0, g, m0, []⟩ :=
          Modifies.store32 hm0 (by decide) hW_stat
        have hmodG : Modifies (ExprNodeModRegion id) (fun i => i = 3) ⟨l0, g, m0, []⟩ ⟨l0, setAt g 3 (id + 1), m0, []⟩ :=
          Modifies.globalSet rfl
        have hmod1 : Modifies (ExprNodeModRegion id) (fun i => i = 3) ⟨l0, setAt g 3 (id + 1), m0, []⟩ ⟨l0, setAt g 3 (id + 1), m1, []⟩ :=
          Modifies.store32 hm1 (by unfold exprMaxEntries at hidLt'; omega) (fun k hk => Or.inr (Or.inl ⟨by omega, by omega⟩))
        have hmod2 : Modifies (ExprNodeModRegion id) (fun i => i = 3) ⟨l0, setAt g 3 (id + 1), m1, []⟩ ⟨l0, setAt g 3 (id + 1), m2, []⟩ :=
          Modifies.store32 hm2 (hnwId 4 (by decide)) (hW_node 4 (by decide))
        have hmod3 : Modifies (ExprNodeModRegion id) (fun i => i = 3) ⟨l0, setAt g 3 (id + 1), m2, []⟩ ⟨l0, setAt g 3 (id + 1), m3, []⟩ :=
          Modifies.store32 hm3 (hnwId 8 (by decide)) (hW_node 8 (by decide))
        have hmod4 : Modifies (ExprNodeModRegion id) (fun i => i = 3) ⟨l0, setAt g 3 (id + 1), m3, []⟩ ⟨l0, setAt g 3 (id + 1), m4, []⟩ :=
          Modifies.store32 hm4 (hnwId 12 (by decide)) (hW_node 12 (by decide))
        have hmod5 : Modifies (ExprNodeModRegion id) (fun i => i = 3) ⟨l0, setAt g 3 (id + 1), m4, []⟩ ⟨l0, setAt g 3 (id + 1), m5, []⟩ :=
          Modifies.store32 hm5 (hnwId 16 (by decide)) (hW_node 16 (by decide))
        have hmod6 : Modifies (ExprNodeModRegion id) (fun i => i = 3) ⟨l0, setAt g 3 (id + 1), m5, []⟩ ⟨l0, setAt g 3 (id + 1), m6, []⟩ :=
          Modifies.store32 hm6 (hnwId 20 (by decide)) (hW_node 20 (by decide))
        have hmod7 : Modifies (ExprNodeModRegion id) (fun i => i = 3) ⟨l0, setAt g 3 (id + 1), m6, []⟩ ⟨l0, setAt g 3 (id + 1), m7, []⟩ :=
          Modifies.store32 hm7 (hnwId 24 (by decide)) (hW_node 24 (by decide))
        have hmod8 : Modifies (ExprNodeModRegion id) (fun i => i = 3) ⟨l0, setAt g 3 (id + 1), m7, []⟩ ⟨l0, setAt g 3 (id + 1), m8, []⟩ :=
          Modifies.store32 hm8 (hnwId 28 (by decide)) (hW_node 28 (by decide))
        have hmod9 : Modifies (ExprNodeModRegion id) (fun i => i = 3) ⟨l0, setAt g 3 (id + 1), m8, []⟩ ⟨setAt (setAt l0 8 id) 9 (id <<< (5 &&& 31)), stF.globals, stF.mem, [id]⟩ :=
          ⟨hmodF.1, fun x hx => hmodF.2.1 x (fun heq => hx (Or.inr (Or.inr (Or.inr (Or.inr heq))))),
           fun i hi => by rw [hgF]⟩
        have hmodAll : Modifies (ExprNodeModRegion id) (fun i => i = 3) ⟨l0, g, m, []⟩ ⟨setAt (setAt l0 8 id) 9 (id <<< (5 &&& 31)), stF.globals, stF.mem, [id]⟩ :=
          Modifies.trans hmod0 (Modifies.trans hmodG (Modifies.trans hmod1 (Modifies.trans hmod2
            (Modifies.trans hmod3 (Modifies.trans hmod4 (Modifies.trans hmod5 (Modifies.trans hmod6
              (Modifies.trans hmod7 (Modifies.trans hmod8 hmod9)))))))))
        have hF_m8 : memAgreeOn m8 stF.mem (exprAddr id).toNat ((exprAddr id).toNat + 32) := by
          intro x hx1 hx2
          have hne : x.toNat ≠ 0x62000000 + (id >>> 3).toNat := by
            unfold exprMaxEntries at hidLt'; omega
          exact (hmodF.2.1 x hne).symm
        have hrNode : ∀ off : UInt32, off.toNat ≤ 28 →
            stF.mem.read32 (exprAddr id + off) = m8.read32 (exprAddr id + off) := by
          intro off hoff
          have hsum : (exprAddr id + off).toNat = (exprAddr id).toNat + off.toNat := by
            rw [UInt32.toNat_add, hidAddr]; unfold exprMaxEntries at hidLt'; omega
          exact (read32_eq_of_memAgreeOn hF_m8 (by omega) (by omega) (by unfold exprMaxEntries at hidLt'; omega)).symm
        have hdisjOff : ∀ o1 o2 : UInt32, o1.toNat ≤ 28 → o2.toNat ≤ 28 → (o1.toNat + 4 ≤ o2.toNat ∨ o2.toNat + 4 ≤ o1.toNat) →
            (exprAddr id + o1).toNat + 4 ≤ (exprAddr id + o2).toNat ∨ (exprAddr id + o2).toNat + 4 ≤ (exprAddr id + o1).toNat := by
          intro o1 o2 h1 h2 ho; rw [htoN o1 h1, htoN o2 h2]; omega
        have hlpM8 : ∀ e : UInt32, e.toNat < exprMaxEntries → exprHasLpBit m8 e = exprHasLpBit m e := by
          intro e he
          unfold exprHasLpBit
          have hshE : (e >>> 3).toNat = e.toNat / 8 := by
            rw [UInt32.toNat_shiftRight]; have : (3 : UInt32).toNat % 32 = 3 := by decide
            rw [this, Nat.shiftRight_eq_div_pow]
          have haE : ((0x62000000 : UInt32) + (e >>> 3)).toNat = 0x62000000 + e.toNat / 8 := by
            rw [UInt32.toNat_add, hshE]; have : (0x62000000 : UInt32).toNat = 0x62000000 := by decide
            rw [this]; unfold exprMaxEntries at he; omega
          have hdisjLp : ∀ addr : UInt32, addr.toNat + 4 ≤ 0x62000000 →
              ∀ (mA mB : ByteMem) (val : UInt32), mA.store32 addr val = some mB → mB.read8 ((0x62000000 : UInt32) + (e >>> 3)) = mA.read8 ((0x62000000 : UInt32) + (e >>> 3)) :=
            fun addr haddr mA mB val hs => ByteMem.read8_store32_disjoint hs (by omega) (by omega)
          rw [hdisjLp _ (by rw [htoN 28 (by decide)]; simp only [UInt32.toNat_ofNat]; unfold exprMaxEntries at hidLt'; omega) _ _ _ hm8,
              hdisjLp _ (by rw [htoN 24 (by decide)]; simp only [UInt32.toNat_ofNat]; unfold exprMaxEntries at hidLt'; omega) _ _ _ hm7,
              hdisjLp _ (by rw [htoN 20 (by decide)]; simp only [UInt32.toNat_ofNat]; unfold exprMaxEntries at hidLt'; omega) _ _ _ hm6,
              hdisjLp _ (by rw [htoN 16 (by decide)]; simp only [UInt32.toNat_ofNat]; unfold exprMaxEntries at hidLt'; omega) _ _ _ hm5,
              hdisjLp _ (by rw [htoN 12 (by decide)]; simp only [UInt32.toNat_ofNat]; unfold exprMaxEntries at hidLt'; omega) _ _ _ hm4,
              hdisjLp _ (by rw [htoN 8 (by decide)]; simp only [UInt32.toNat_ofNat]; unfold exprMaxEntries at hidLt'; omega) _ _ _ hm3,
              hdisjLp _ (by rw [htoN 4 (by decide)]; simp only [UInt32.toNat_ofNat]; unfold exprMaxEntries at hidLt'; omega) _ _ _ hm2,
              hdisjLp _ (by unfold exprMaxEntries at hidLt'; omega) _ _ _ hm1,
              hdisjLp _ (by decide) _ _ _ hm0]
        refine ⟨by simp [id], hgF, hmodAll, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hlpSelf, fun e he hne => (hlpOther e he hne).trans (hlpM8 e he)⟩
        · have hr0 : stF.mem.read32 (exprAddr id) = m8.read32 (exprAddr id) := by simpa using hrNode 0 (by decide)
          rw [hr0]
          rw [ByteMem.read32_store32_disjoint hm8 (hnwId 28 (by decide)) (by unfold exprMaxEntries at hidLt'; omega) (by rw [htoN 28 (by decide)]; simp only [UInt32.toNat_ofNat]; exact Or.inr (by omega)),
              ByteMem.read32_store32_disjoint hm7 (hnwId 24 (by decide)) (by unfold exprMaxEntries at hidLt'; omega) (by rw [htoN 24 (by decide)]; simp only [UInt32.toNat_ofNat]; exact Or.inr (by omega)),
              ByteMem.read32_store32_disjoint hm6 (hnwId 20 (by decide)) (by unfold exprMaxEntries at hidLt'; omega) (by rw [htoN 20 (by decide)]; simp only [UInt32.toNat_ofNat]; exact Or.inr (by omega)),
              ByteMem.read32_store32_disjoint hm5 (hnwId 16 (by decide)) (by unfold exprMaxEntries at hidLt'; omega) (by rw [htoN 16 (by decide)]; simp only [UInt32.toNat_ofNat]; exact Or.inr (by omega)),
              ByteMem.read32_store32_disjoint hm4 (hnwId 12 (by decide)) (by unfold exprMaxEntries at hidLt'; omega) (by rw [htoN 12 (by decide)]; simp only [UInt32.toNat_ofNat]; exact Or.inr (by omega)),
              ByteMem.read32_store32_disjoint hm3 (hnwId 8 (by decide)) (by unfold exprMaxEntries at hidLt'; omega) (by rw [htoN 8 (by decide)]; simp only [UInt32.toNat_ofNat]; exact Or.inr (by omega)),
              ByteMem.read32_store32_disjoint hm2 (hnwId 4 (by decide)) (by unfold exprMaxEntries at hidLt'; omega) (by rw [htoN 4 (by decide)]; simp only [UInt32.toNat_ofNat]; exact Or.inr (by omega)),
              ByteMem.read32_store32_same hm1 (by unfold exprMaxEntries at hidLt'; omega)]
        · rw [hrNode 4 (by decide),
              ByteMem.read32_store32_disjoint hm8 (hnwId 28 (by decide)) (hnwId 4 (by decide)) (hdisjOff 28 4 (by decide) (by decide) (by decide)),
              ByteMem.read32_store32_disjoint hm7 (hnwId 24 (by decide)) (hnwId 4 (by decide)) (hdisjOff 24 4 (by decide) (by decide) (by decide)),
              ByteMem.read32_store32_disjoint hm6 (hnwId 20 (by decide)) (hnwId 4 (by decide)) (hdisjOff 20 4 (by decide) (by decide) (by decide)),
              ByteMem.read32_store32_disjoint hm5 (hnwId 16 (by decide)) (hnwId 4 (by decide)) (hdisjOff 16 4 (by decide) (by decide) (by decide)),
              ByteMem.read32_store32_disjoint hm4 (hnwId 12 (by decide)) (hnwId 4 (by decide)) (hdisjOff 12 4 (by decide) (by decide) (by decide)),
              ByteMem.read32_store32_disjoint hm3 (hnwId 8 (by decide)) (hnwId 4 (by decide)) (hdisjOff 8 4 (by decide) (by decide) (by decide)),
              ByteMem.read32_store32_same hm2 (hnwId 4 (by decide))]
        · rw [hrNode 8 (by decide),
              ByteMem.read32_store32_disjoint hm8 (hnwId 28 (by decide)) (hnwId 8 (by decide)) (hdisjOff 28 8 (by decide) (by decide) (by decide)),
              ByteMem.read32_store32_disjoint hm7 (hnwId 24 (by decide)) (hnwId 8 (by decide)) (hdisjOff 24 8 (by decide) (by decide) (by decide)),
              ByteMem.read32_store32_disjoint hm6 (hnwId 20 (by decide)) (hnwId 8 (by decide)) (hdisjOff 20 8 (by decide) (by decide) (by decide)),
              ByteMem.read32_store32_disjoint hm5 (hnwId 16 (by decide)) (hnwId 8 (by decide)) (hdisjOff 16 8 (by decide) (by decide) (by decide)),
              ByteMem.read32_store32_disjoint hm4 (hnwId 12 (by decide)) (hnwId 8 (by decide)) (hdisjOff 12 8 (by decide) (by decide) (by decide)),
              ByteMem.read32_store32_same hm3 (hnwId 8 (by decide))]
        · rw [hrNode 12 (by decide),
              ByteMem.read32_store32_disjoint hm8 (hnwId 28 (by decide)) (hnwId 12 (by decide)) (hdisjOff 28 12 (by decide) (by decide) (by decide)),
              ByteMem.read32_store32_disjoint hm7 (hnwId 24 (by decide)) (hnwId 12 (by decide)) (hdisjOff 24 12 (by decide) (by decide) (by decide)),
              ByteMem.read32_store32_disjoint hm6 (hnwId 20 (by decide)) (hnwId 12 (by decide)) (hdisjOff 20 12 (by decide) (by decide) (by decide)),
              ByteMem.read32_store32_disjoint hm5 (hnwId 16 (by decide)) (hnwId 12 (by decide)) (hdisjOff 16 12 (by decide) (by decide) (by decide)),
              ByteMem.read32_store32_same hm4 (hnwId 12 (by decide))]
        · rw [hrNode 16 (by decide),
              ByteMem.read32_store32_disjoint hm8 (hnwId 28 (by decide)) (hnwId 16 (by decide)) (hdisjOff 28 16 (by decide) (by decide) (by decide)),
              ByteMem.read32_store32_disjoint hm7 (hnwId 24 (by decide)) (hnwId 16 (by decide)) (hdisjOff 24 16 (by decide) (by decide) (by decide)),
              ByteMem.read32_store32_disjoint hm6 (hnwId 20 (by decide)) (hnwId 16 (by decide)) (hdisjOff 20 16 (by decide) (by decide) (by decide)),
              ByteMem.read32_store32_same hm5 (hnwId 16 (by decide))]
        · rw [hrNode 24 (by decide),
              ByteMem.read32_store32_disjoint hm8 (hnwId 28 (by decide)) (hnwId 24 (by decide)) (hdisjOff 28 24 (by decide) (by decide) (by decide)),
              ByteMem.read32_store32_same hm7 (hnwId 24 (by decide))]
        · rw [hrNode 28 (by decide), ByteMem.read32_store32_same hm8 (hnwId 28 (by decide))]

/-- Complete Hoare triple for `$expr_alloc_node` (func 52, `Generated.All.spec_52`)
    for all 9 core expression constructors (`BVar`, `FVar`, `Sort`, `App`, `Lam`, `ForallE`, `LetE`, `Proj`, `MData`). -/
theorem expr_alloc_node_triple {m g envV lctx} (A : ArenaValid m g envV lctx)
    (tag a b c d h lbr flags : UInt32) {newExpr : VExpr}
    (hspec : ValidNewExpr A tag a b c d lbr flags newExpr)
    (hfmaxAll : ∀ e, A.exprValid e → FmaxBitInv m e)
    (hidLt : (g 3).toNat < exprMaxEntries) :
    let id := g 3
    WasmTriple allKernelEnv
      (fun st => st = ⟨initLocals [tag, a, b, c, d, h, lbr, flags], g, m, []⟩)
      exprAllocNodeInstrs
      (FuncPost (fun st' =>
        st'.stack = [id] ∧ st'.globals = setAt g 3 (id + 1) ∧
        Modifies (ExprNodeModRegion id) (fun i => i = 3)
          ⟨initLocals [tag, a, b, c, d, h, lbr, flags], g, m, []⟩ st' ∧
        st'.mem.read32 (exprAddr id) = tag ∧
        st'.mem.read32 (exprAddr id + 4) = a ∧
        st'.mem.read32 (exprAddr id + 8) = b ∧
        st'.mem.read32 (exprAddr id + 12) = c ∧
        st'.mem.read32 (exprAddr id + 16) = d ∧
        (st'.mem.read32 (exprAddr id + 24)).toNat = newExpr.looseBVarRange ∧
        FmaxBitInv st'.mem id ∧
        ((st'.mem.read32 (exprAddr id + 28) &&& 1) != 0) = newExpr.containsFVar ∧
        exprHasLpBit st'.mem id = newExpr.hasLevelParam ∧
        (∀ e : UInt32, e.toNat < exprMaxEntries → e ≠ id → exprHasLpBit st'.mem e = exprHasLpBit m e))) := by
  intro id
  have hne8 : (tag == 8) = false := by
    rcases hspec with
      ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
      ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  unfold exprAllocNodeInstrs
  let midP : StatePred := fun st1 =>
    st1.stack = [] ∧ st1.globals = g ∧ st1.mem = m ∧
    st1.locals 0 = tag ∧ st1.locals 1 = a ∧ st1.locals 2 = b ∧
    st1.locals 3 = c ∧ st1.locals 4 = d ∧ st1.locals 5 = h ∧
    (st1.locals 6).toNat = newExpr.looseBVarRange ∧
    ((st1.locals 16) = 0 ∨ (st1.locals 16 &&& 1) = 1) ∧
    (((st1.locals 16) &&& 1) != 0) = newExpr.containsFVar ∧
    ((st1.locals 17) != 0) = newExpr.hasLevelParam
  apply hoare_seq (Q1 := NormalPost midP)
  · apply hoare_seq (Q1 := NormalPost midP)
    · exact expr_alloc_compute_triple A tag a b c d h lbr flags hspec hfmaxAll
    · rintro ⟨l1, g1, m1, stk1⟩ ⟨_, hstk1, hg1, hm1, h0, h1, h2, h3, h4, h5, h6, h16a, h16b, h17⟩
      dsimp only at hstk1 hg1 hm1 h0 h1 h2 h3 h4 h5 h6 h16a h16b h17
      subst hstk1; rw [hg1, hm1]
      unfold exprAllocLitNatInstrs NormalPost midP
      apply wp_localGet; wasm_norm
      apply wp_i32Const; apply wp_i32Eq; wasm_norm
      apply wp_ifElse
      · intro hEq; simp only [Wasm.VCG.boolToU32_ne_zero] at hEq; rw [h0, hne8] at hEq; cases hEq
      · intro _; apply wp_nil; dsimp only; apply wp_nil
        exact ⟨rfl, rfl, rfl, rfl, h0, h1, h2, h3, h4, h5, h6, h16a, h16b, h17⟩
    · intro c _ hc h; exact absurd h.1 hc
  · rintro ⟨l1, g1, m1, stk1⟩ ⟨_, hstk1, hg1, hm1, h0, h1, h2, h3, h4, h5, h6, h16a, h16b, h17⟩
    dsimp only at hstk1 hg1 hm1 h0 h1 h2 h3 h4 h5 h6 h16a h16b h17
    subst hstk1; rw [hg1, hm1]
    have hw := expr_alloc_write_triple tag a b c d h (l1 6) (l1 16) (l1 17) g m l1
      ⟨h0, h1, h2, h3, h4, h5, rfl, rfl, rfl⟩ hidLt A.mem_size ⟨l1, g, m, []⟩ rfl
    exact wp_conseq hw (fun c st' hpost => by
      rcases hpost with ⟨hc, hstk, hg, hmod, ht, ha', hb', hc', hd', hlbr, hfmax, hlp, hlpO⟩
      exact ⟨hc, hstk, hg, ⟨hmod.1, hmod.2.1, hmod.2.2⟩, ht, ha', hb', hc', hd',
              by rw [hlbr]; exact h6, by unfold FmaxBitInv; rw [hfmax]; exact h16a,
              by rw [hfmax]; exact h16b, by rw [hlp, h17], hlpO⟩)
  · intro c _ hc h; exact absurd h.1 hc

/--
  **Flagship Theorem (`expr_alloc_node_sound`)**:
  Real compiled Wasm32 `$expr_alloc_node` (func 52, `Generated.All.spec_52`) over `Wasm.ByteMem`
  allocates `id = g 3` for ALL 9 core expression constructors (`BVar`, `FVar`, `Sort`, `App`,
  `Lam`, `ForallE`, `LetE`, `Proj`, `MData`), returns `[id]`, updates `g 3 := id + 1`,
  and preserves `ArenaValid` with `A'.exprValid id ∧ A'.denoteExpr id = newExpr`!
-/
theorem expr_alloc_node_sound {fuel : Nat} {m m' : ByteMem} {g g' : Nat → UInt32}
    {envV : VEnv} {lctx : VLctx} (A : ArenaValid m g envV lctx)
    {tag a b c d h lbr flags res : UInt32} {newExpr : VExpr}
    (hspec : ValidNewExpr A tag a b c d lbr flags newExpr)
    (hfmaxAll : ∀ e, A.exprValid e → FmaxBitInv m e)
    (hidNe0 : g 3 ≠ 0)
    (hidLt : (g 3).toNat < exprMaxEntries)
    (hfresh : ∀ e, A.exprValid e → e.toNat < (g 3).toNat)
    (hconstList : ∀ e, A.exprValid e → ∀ n ls, A.denoteExpr e = .const n ls →
      let bOff := m.read32 (exprAddr e + 8)
      let cLen := m.read32 (exprAddr e + 12)
      cLen.toNat = 0 ∨
        (0x2C ≤ bOff.toNat ∧ bOff.toNat + cLen.toNat * 4 ≤ (exprAddr (g 3)).toNat))
    (hdeclList : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat →
      let did := m.read32 (envHtAddr slot)
      did ≠ 0 →
        let daddr := declAddr did
        let off := m.read32 (daddr + 8)
        let len := (m.read32 (daddr + 12)).toNat
        len = 0 ∨ (0x2C ≤ off.toNat ∧ off.toNat + len * 4 ≤ (exprAddr (g 3)).toNat))
    (hInferFresh : ∀ s : UInt32, s.toNat < 16384 →
      let caddr := (0x36000000 : UInt32) + (s <<< 4)
      cacheEpochValid g (m.read32 (caddr + 12)) = true →
      m.read32 caddr ≠ g 3)
    (hExec : byteExecRaw allKernelEnv fuel spec_52.rawBytes
               [tag, a, b, c, d, h, lbr, flags] g m = some ([res], g', m')) :
    res = g 3 ∧ g' = setAt g 3 (g 3 + 1) ∧
    ∃ A' : ArenaValid m' g' envV lctx,
      A'.exprValid res ∧ A'.denoteExpr res = newExpr ∧
      (∀ e, A.exprValid e → A'.exprValid e ∧ A'.denoteExpr e = A.denoteExpr e) ∧
      (∀ e, A'.exprValid e → FmaxBitInv m' e) ∧
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel := by
  have ⟨st', hstk, hg, hm, hst0, hg0, hmod, ht, ha', hb', hc', hd', hlbr, hfmax, hfv, hlp, hlpO⟩ :=
    byteExecRaw_partial_of_triple decode_spec_52
      (expr_alloc_node_triple A tag a b c d h lbr flags hspec hfmaxAll hidLt) rfl hExec
  rw [hst0] at hstk; cases hstk
  rw [hg0] at hg; subst hg; subst hm
  have hidAddr := exprAddr_toNat (g 3) hidLt
  have hpreId : memAgreeOn m st'.mem 0x2C (exprAddr (g 3)).toNat :=
    memAgreeOn_of_modifies hmod (fun x hx1 hx2 hW => by
      simp only [ExprNodeModRegion] at hW; unfold exprMaxEntries at hidLt; omega)
  have hSortL1Agree : memAgreeOn m st'.mem 0x35201800 0x35202000 :=
    memAgreeOn_of_modifies hmod (fun x hx1 hx2 hW => by
      simp only [ExprNodeModRegion] at hW; unfold exprMaxEntries at hidLt; omega)
  have hSortL1 : ∀ lvl : UInt32, lvl.toNat < 256 → A.lvlValid lvl →
      let caddr := sortL1Addr lvl
      let cep := st'.mem.read32 caddr
      let res' := st'.mem.read32 (caddr + 4)
      (cep == 1 || cep == (g 14 <<< 1)) = true →
      (A.exprValid res' ∨ res' = g 3) ∧
      (if res' = g 3 then newExpr else A.denoteExpr res') = .sort (A.denoteLevel lvl) := by
    intro lvl hl hlv
    have ha := sortL1Addr_toNat lvl hl
    have h0 : st'.mem.read32 (sortL1Addr lvl) = m.read32 (sortL1Addr lvl) :=
      (read32_eq_of_memAgreeOn hSortL1Agree (by omega) (by omega) (by omega)).symm
    have h4 : st'.mem.read32 (sortL1Addr lvl + 4) = m.read32 (sortL1Addr lvl + 4) := by
      have hsum : (sortL1Addr lvl + 4).toNat = 0x35201800 + lvl.toNat * 8 + 4 := by
        rw [UInt32.toNat_add, ha]; have : (4 : UInt32).toNat = 4 := rfl; omega
      exact (read32_eq_of_memAgreeOn hSortL1Agree (by omega) (by omega) (by omega)).symm
    dsimp only; rw [h0, h4]
    intro hlive
    obtain ⟨hv, hd⟩ := A.sort_l1_sound lvl hl hlv hlive
    have hne : m.read32 (sortL1Addr lvl + 4) ≠ g 3 := fun heq => by
      have := hfresh _ hv; rw [heq] at this; omega
    exact ⟨Or.inl hv, by simp [hne, hd]⟩
  have hmodAlloc : Modifies (ExprAllocModRegion (g 3)) (fun i => i = 3)
      ⟨fun _ => 0, g, m, []⟩ ⟨fun _ => 0, setAt g 3 (g 3 + 1), st'.mem, []⟩ :=
    ⟨hmod.1, fun x hx => hmod.2.1 x (fun hN => hx (exprNodeMod_sub_allocMod (g 3) x.toNat hN)),
     fun i hi => by rw [← hg0]; exact hmod.2.2 i hi⟩
  let A' : ArenaValid st'.mem (setAt g 3 (g 3 + 1)) envV lctx :=
    ArenaValid.extendExpr A rfl hidNe0 hidLt hfresh hspec hmodAlloc
      (fun e he n ls hd => by
        rcases hconstList e he n ls hd with h0 | ⟨hlo, hhi⟩
        · exact Or.inl h0
        · exact Or.inr (readU32ListFrom_eq_of_memAgreeOn hpreId 0 _ hlo hhi (by unfold exprMaxEntries at hidLt; omega)).symm)
      (fun slot hs hne => by
        rcases hdeclList slot hs hne with h0 | ⟨hlo, hhi⟩
        · exact Or.inl h0
        · exact Or.inr (readU32ListFrom_eq_of_memAgreeOn hpreId 0 _ hlo hhi (by unfold exprMaxEntries at hidLt; omega)).symm)
      hSortL1 hInferFresh ht ha' hb' hc' hd' rfl rfl hlbr hfv hlp
      (fun e he => hlpO e (A.expr_valid_lt e he) (fun heq => by have := hfresh e he; rw [heq] at this; omega))
  refine ⟨rfl, rfl, A', Or.inr rfl, by simp [A', ArenaValid.extendExpr], ?_, ?_, rfl, rfl⟩
  · intro e he
    have hne : e ≠ g 3 := fun heq => by have := hfresh e he; rw [heq] at this; omega
    exact ⟨Or.inl he, by simp [A', ArenaValid.extendExpr, hne]⟩
  · intro e he
    rcases he with he | rfl
    · have hlt := hfresh e he
      have hea := exprAddr_toNat e (Nat.lt_trans hlt hidLt)
      have h28 : (exprAddr e + 28).toNat = 0x06800000 + e.toNat * 32 + 28 := by
        rw [UInt32.toNat_add, hea]; have : (28 : UInt32).toNat = 28 := rfl; unfold exprMaxEntries at hidLt; omega
      have hr28 : st'.mem.read32 (exprAddr e + 28) = m.read32 (exprAddr e + 28) :=
        (read32_eq_of_memAgreeOn hpreId (by omega) (by omega) (by unfold exprMaxEntries at hidLt; omega)).symm
      unfold FmaxBitInv; rw [hr28]; exact hfmaxAll e he
    · exact hfmax

/-! ### `$expr_intern` (func 55) — Persistent Hit & Miss/Insert Hoare Triples -/

/-- Bundled arena-allocation preconditions for `$expr_alloc_node` / `$expr_intern` miss paths. -/
structure ExprAllocReady {m g envV lctx} (A : ArenaValid m g envV lctx) : Prop where
  hfmaxAll : ∀ e, A.exprValid e → FmaxBitInv m e
  hidNe0 : g 3 ≠ 0
  hidLt : (g 3).toNat < exprMaxEntries
  hfresh : ∀ e, A.exprValid e → e.toNat < (g 3).toNat
  hconstList : ∀ e, A.exprValid e → ∀ n ls, A.denoteExpr e = .const n ls →
    let cLen := m.read32 (exprAddr e + 12)
    let bOff := m.read32 (exprAddr e + 8)
    cLen = 0 ∨ (0x2C ≤ bOff.toNat ∧ bOff.toNat + cLen.toNat * 4 ≤ (exprAddr (g 3)).toNat)
  hdeclList : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat →
    let did := m.read32 (envHtAddr slot)
    did ≠ 0 →
      let daddr := declAddr did
      let off := m.read32 (daddr + 8)
      let len := (m.read32 (daddr + 12)).toNat
      len = 0 ∨ (0x2C ≤ off.toNat ∧ off.toNat + len * 4 ≤ (exprAddr (g 3)).toNat)
  hInferFresh : ∀ s : UInt32, s.toNat < 16384 →
    let caddr := (0x36000000 : UInt32) + (s <<< 4)
    cacheEpochValid g (m.read32 (caddr + 12)) = true →
    m.read32 caddr ≠ g 3

/-- Transient-mode branch of `$expr_intern` (skipped in persistent mode `g 13 = 0x7FFFFFFF`). -/
def exprInternTransientBranch : List Instr :=
  [.globalGet 22, .localSet 10, .localGet 5, .localGet 10, .i32And, .localSet 11,
   .localGet 11, .i32Const 2, .i32Shl, .localSet 12,
   .localGet 12, .i32Load 2 893386752, .localSet 13,
   .localGet 13, .ifElse .empty
     [.localGet 13, .i32Const 4227858432, .i32And, .localGet 14, .i32Eq, .ifElse .empty
       [.localGet 13, .i32Const 67108863, .i32And, .localSet 15,
        .localGet 15, .localGet 0, .localGet 1, .localGet 2, .localGet 3, .localGet 4, .localGet 5, .call 51,
        .ifElse .empty [.i32Const 16, .i32Const 16, .i32Load 2 0, .i32Const 1, .i32Add, .i32Store 2 0, .localGet 15, .ret] []] [],
      .localGet 11, .i32Const 1, .i32Add, .localGet 10, .i32And, .localSet 11,
      .i32Const 893386752, .localGet 10, .localGet 14, .localGet 11,
      .localGet 0, .localGet 1, .localGet 2, .localGet 3, .localGet 4, .localGet 5, .call 53, .localSet 15,
      .localGet 15, .i32Const 0, .i32GeS, .ifElse .empty
        [.i32Const 16, .i32Const 16, .i32Load 2 0, .i32Const 1, .i32Add, .i32Store 2 0, .localGet 15, .ret] [],
      .localGet 15, .i32Const 2147483647, .i32And, .localSet 12] [],
   .i32Const 1, .localSet 9,
   .localGet 0, .i32Const 1, .i32Eq, .localGet 0, .i32Const 4, .i32Eq, .i32Or, .ifElse .empty
     [.i32Const 0, .localSet 9]
     [.localGet 0, .i32Const 5, .i32Eq, .localGet 0, .i32Const 6, .i32Eq, .i32Or, .ifElse .empty
       [.localGet 2, .localGet 8, .i32LtU, .localGet 3, .localGet 8, .i32LtU, .i32And, .localSet 9]
       [.localGet 0, .i32Const 7, .i32Eq, .ifElse .empty
         [.localGet 2, .localGet 8, .i32LtU, .localGet 3, .localGet 8, .i32LtU, .localGet 4, .localGet 8, .i32LtU, .i32And, .i32And, .localSet 9]
         [.localGet 0, .i32Const 10, .i32Eq, .ifElse .empty
           [.localGet 3, .localGet 8, .i32LtU, .localSet 9]
           [.localGet 0, .i32Const 11, .i32Eq, .ifElse .empty
             [.localGet 1, .localGet 8, .i32LtU, .localSet 9] []]]]],
   .localGet 9, .ifElse .empty
     [.globalGet 19, .localSet 15, .localGet 5, .localGet 15, .i32And, .localSet 11,
      .localGet 11, .i32Const 67108863, .i32Eq, .ifElse .empty [.i32Const 0, .localSet 11] [],
      .localGet 11, .i32Const 2, .i32Shl, .i32Load 2 1140850688, .localSet 13,
      .localGet 13, .ifElse .empty
        [.localGet 13, .i32Const 4227858432, .i32And, .localGet 14, .i32Eq, .ifElse .empty
          [.localGet 13, .i32Const 67108863, .i32And, .localSet 16,
           .localGet 16, .localGet 0, .localGet 1, .localGet 2, .localGet 3, .localGet 4, .localGet 5, .call 51,
           .ifElse .empty [.i32Const 16, .i32Const 16, .i32Load 2 0, .i32Const 1, .i32Add, .i32Store 2 0, .localGet 16, .ret] []] [],
         .localGet 11, .i32Const 1, .i32Add, .localGet 15, .i32And, .localSet 11,
         .localGet 11, .i32Const 67108863, .i32Eq, .ifElse .empty [.i32Const 0, .localSet 11] [],
         .i32Const 1140850688, .localGet 15, .localGet 14, .localGet 11,
         .localGet 0, .localGet 1, .localGet 2, .localGet 3, .localGet 4, .localGet 5, .call 53, .localSet 16,
         .localGet 16, .i32Const 0, .i32GeS, .ifElse .empty
           [.i32Const 16, .i32Const 16, .i32Load 2 0, .i32Const 1, .i32Add, .i32Store 2 0, .localGet 16, .ret] []] []] [],
   .localGet 0, .localGet 1, .localGet 2, .localGet 3, .localGet 4, .localGet 5, .localGet 6, .localGet 7, .call 52, .localSet 16,
   .localGet 16, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
   .localGet 8, .globalGet 3, .call 45, .i32Const 1, .i32Shl, .localGet 10, .i32GeU,
   .localGet 10, .i32Const 2097151, .i32LtU, .i32And, .ifElse .empty
     [.call 47]
     [.localGet 12, .localGet 14, .localGet 16, .i32Or, .i32Store 2 893386752],
   .localGet 16, .ret]

/-- Persistent-mode body of `$expr_intern`. -/
def exprInternPersistentInstrs : List Instr :=
  [.globalGet 19, .localSet 10, .localGet 5, .localGet 10, .i32And, .localSet 11,
   .localGet 11, .i32Const 67108863, .i32Eq, .ifElse .empty [.i32Const 0, .localSet 11] [],
   .localGet 11, .i32Const 2, .i32Shl, .localSet 12,
   .localGet 12, .i32Load 2 1140850688, .localSet 13,
   .localGet 13, .ifElse .empty
     [.localGet 13, .i32Const 4227858432, .i32And, .localGet 14, .i32Eq, .ifElse .empty
       [.localGet 13, .i32Const 67108863, .i32And, .localSet 15,
        .localGet 15, .localGet 0, .localGet 1, .localGet 2, .localGet 3, .localGet 4, .localGet 5, .call 51,
        .ifElse .empty [.i32Const 16, .i32Const 16, .i32Load 2 0, .i32Const 1, .i32Add, .i32Store 2 0, .localGet 15, .ret] []] [],
      .localGet 11, .i32Const 1, .i32Add, .localGet 10, .i32And, .localSet 11,
      .localGet 11, .i32Const 67108863, .i32Eq, .ifElse .empty [.i32Const 0, .localSet 11] [],
      .i32Const 1140850688, .localGet 10, .localGet 14, .localGet 11,
      .localGet 0, .localGet 1, .localGet 2, .localGet 3, .localGet 4, .localGet 5, .call 53, .localSet 15,
      .localGet 15, .i32Const 0, .i32GeS, .ifElse .empty
        [.i32Const 16, .i32Const 16, .i32Load 2 0, .i32Const 1, .i32Add, .i32Store 2 0, .localGet 15, .ret] [],
      .localGet 15, .i32Const 2147483647, .i32And, .localSet 12] [],
   .localGet 0, .localGet 1, .localGet 2, .localGet 3, .localGet 4, .localGet 5, .localGet 6, .localGet 7, .call 52, .localSet 16,
   .localGet 16, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
   .globalGet 3, .call 44,
   .localGet 10, .localGet 10, .i32Const 2, .i32ShrU, .i32Sub, .i32GeU,
   .localGet 10, .i32Const 67108863, .i32LtU, .i32And, .ifElse .empty
     [.call 46]
     [.localGet 12, .localGet 14, .localGet 16, .i32Or, .i32Store 2 1140850688],
   .localGet 16]

def exprInternInstrs : List Instr :=
  [.localGet 5, .i32Const 4227858432, .i32And, .localSet 14,
   .globalGet 13, .localSet 8, .localGet 8, .i32Const 2147483647, .i32Ne,
   .ifElse .empty exprInternTransientBranch []] ++ exprInternPersistentInstrs

set_option maxRecDepth 16384 in
theorem decode_spec_55 :
    Decode.decodeBody spec_55.rawBytes = some ⟨9, exprInternInstrs⟩ := rfl

/-- Persistent hash-table slot index for hash `h` and mask `mask`. -/
def exprHtSlotIdx (h mask : UInt32) : UInt32 :=
  if (h &&& mask) == 67108863 then 0 else (h &&& mask)

private theorem u32_eq_of_toNat {a b : UInt32} (h : a.toNat = b.toNat) : a = b :=
  UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

private theorem exprHtSlotIdx_lt (h mask : UInt32) (hmask : mask.toNat ≤ 67108863) :
    (exprHtSlotIdx h mask).toNat < 67108863 := by
  unfold exprHtSlotIdx
  have hle : (h &&& mask).toNat ≤ mask.toNat := by
    rw [UInt32.toNat_and]; exact Nat.and_le_right
  by_cases heq : (h &&& mask) == 67108863
  · simp [heq]
  · simp only [heq, Bool.false_eq_true, ↓reduceIte]
    have hne : (h &&& mask).toNat ≠ 67108863 := fun h1 => heq (by
      simp only [beq_iff_eq]; exact u32_eq_of_toNat h1)
    omega

private theorem exprHtSlot_shl2_toNat (idx : UInt32) (hLt : idx.toNat < 67108863) :
    (idx <<< (2 &&& 31)).toNat = idx.toNat * 4 := by
  have h2 : (2 : UInt32) &&& 31 = 2 := by decide
  rw [h2, UInt32.toNat_shiftLeft]
  have h2n : (2 : UInt32).toNat % 32 = 2 := by decide
  rw [h2n, Nat.shiftLeft_eq]; simp only [Nat.pow_succ, Nat.pow_zero]
  rw [Nat.mod_eq_of_lt (by omega)]

/-- Helper: in persistent mode (`g 13 = 2147483647`), `$expr_intern` skips `exprInternTransientBranch`
    and enters `exprInternPersistentInstrs` with `local 14 = h &&& 4227858432` and `local 8 = 2147483647`. -/
private theorem wp_expr_intern_pers {env : ModuleEnv} {Q}
    {tag a b c d h lbr flags : UInt32} {g : Nat → UInt32} {m : ByteMem}
    (hPers : g 13 = 2147483647)
    (hRest : WasmWP env exprInternPersistentInstrs
      ⟨setAt (setAt (initLocals [tag, a, b, c, d, h, lbr, flags]) 14 (h &&& 4227858432)) 8 2147483647, g, m, []⟩ Q) :
    WasmWP env exprInternInstrs ⟨initLocals [tag, a, b, c, d, h, lbr, flags], g, m, []⟩ Q := by
  unfold exprInternInstrs
  simp only [List.cons_append, List.nil_append]
  apply wp_localGet; apply wp_i32Const; apply wp_i32And; apply wp_localSet
  apply wp_globalGet; apply wp_localSet; apply wp_localGet; apply wp_i32Const; apply wp_i32Ne
  apply wp_ifElse_false (by simp [setAt, initLocals, hPers, Wasm.boolToU32])
  apply wp_nil
  simpa [setAt, initLocals, hPers] using hRest

/-- Tail of persistent-mode `$expr_intern` starting at the `entry != 0` branch. -/
def exprInternPersistentTail : List Instr :=
  [.ifElse .empty
     [.localGet 13, .i32Const 4227858432, .i32And, .localGet 14, .i32Eq, .ifElse .empty
       [.localGet 13, .i32Const 67108863, .i32And, .localSet 15,
        .localGet 15, .localGet 0, .localGet 1, .localGet 2, .localGet 3, .localGet 4, .localGet 5, .call 51,
        .ifElse .empty [.i32Const 16, .i32Const 16, .i32Load 2 0, .i32Const 1, .i32Add, .i32Store 2 0, .localGet 15, .ret] []] [],
      .localGet 11, .i32Const 1, .i32Add, .localGet 10, .i32And, .localSet 11,
      .localGet 11, .i32Const 67108863, .i32Eq, .ifElse .empty [.i32Const 0, .localSet 11] [],
      .i32Const 1140850688, .localGet 10, .localGet 14, .localGet 11,
      .localGet 0, .localGet 1, .localGet 2, .localGet 3, .localGet 4, .localGet 5, .call 53, .localSet 15,
      .localGet 15, .i32Const 0, .i32GeS, .ifElse .empty
        [.i32Const 16, .i32Const 16, .i32Load 2 0, .i32Const 1, .i32Add, .i32Store 2 0, .localGet 15, .ret] [],
      .localGet 15, .i32Const 2147483647, .i32And, .localSet 12] [],
   .localGet 0, .localGet 1, .localGet 2, .localGet 3, .localGet 4, .localGet 5, .localGet 6, .localGet 7, .call 52, .localSet 16,
   .localGet 16, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
   .globalGet 3, .call 44,
   .localGet 10, .localGet 10, .i32Const 2, .i32ShrU, .i32Sub, .i32GeU,
   .localGet 10, .i32Const 67108863, .i32LtU, .i32And, .ifElse .empty
     [.call 46]
     [.localGet 12, .localGet 14, .localGet 16, .i32Or, .i32Store 2 1140850688],
   .localGet 16]

/-- Shared prefix lemma for persistent-mode `$expr_intern`: computes `slotIdx`, `slotOff`, and `entry`,
    leaving `[entry]` on the stack ready for `exprInternPersistentTail`. -/
private theorem wp_expr_intern_slot {env : ModuleEnv} {Q}
    {tag a b c d h lbr flags : UInt32} {g : Nat → UInt32} {m : ByteMem}
    (hPers : g 13 = 2147483647)
    (hMask : (g 19).toNat ≤ 67108863)
    (hmem : Kernel.memSizeBytes ≤ m.sizeBytes)
    (hRest : ∀ loc : Nat → UInt32,
      loc 0 = tag → loc 1 = a → loc 2 = b → loc 3 = c → loc 4 = d →
      loc 5 = h → loc 6 = lbr → loc 7 = flags →
      loc 10 = g 19 →
      loc 12 = (exprHtSlotIdx h (g 19)) <<< 2 →
      loc 13 = m.read32 (((exprHtSlotIdx h (g 19)) <<< 2) + 1140850688) →
      loc 14 = h &&& 4227858432 →
      WasmWP env exprInternPersistentTail ⟨loc, g, m, [m.read32 (((exprHtSlotIdx h (g 19)) <<< 2) + 1140850688)]⟩ Q) :
    WasmWP env exprInternInstrs ⟨initLocals [tag, a, b, c, d, h, lbr, flags], g, m, []⟩ Q := by
  have hIdxLt := exprHtSlotIdx_lt h (g 19) hMask
  have h2 : (2 : UInt32) &&& 31 = 2 := by decide
  have hSh2 : ((exprHtSlotIdx h (g 19)) <<< 2).toNat = (exprHtSlotIdx h (g 19)).toNat * 4 := by
    rw [← h2]; exact exprHtSlot_shl2_toNat (exprHtSlotIdx h (g 19)) hIdxLt
  have hSlotBnd : ((exprHtSlotIdx h (g 19)) <<< 2).toNat + (1140850688 : UInt32).toNat < 2 ^ 32 ∧
      ((exprHtSlotIdx h (g 19)) <<< 2).toNat + (1140850688 : UInt32).toNat + 4 ≤ m.sizeBytes := by
    rw [hSh2]; have : (1140850688 : UInt32).toNat = 0x44000000 := rfl
    unfold Kernel.memSizeBytes at hmem; omega
  apply wp_expr_intern_pers hPers
  unfold exprInternPersistentInstrs
  apply wp_globalGet; apply wp_localSet; apply wp_localGet; apply wp_localGet; apply wp_i32And; apply wp_localSet
  apply wp_localGet; apply wp_i32Const; apply wp_i32Eq
  by_cases hWrap : (h &&& g 19) == 67108863
  · have hIdx0 : exprHtSlotIdx h (g 19) = 0 := by simp [exprHtSlotIdx, hWrap]
    apply wp_ifElse_true (by simp [setAt, initLocals, hWrap, Wasm.boolToU32])
    apply wp_i32Const; apply wp_localSet; apply wp_nil
    apply wp_localGet; apply wp_i32Const; apply wp_i32Shl; apply wp_localSet
    apply wp_localGet
    apply Wasm.VCG.wp_i32Load_add
    · simp only [setAt, h2, show ((12 : Nat) == 12) = true by decide, ↓reduceIte]; rw [← hIdx0]; exact hSlotBnd.1
    · simp only [setAt, h2, show ((12 : Nat) == 12) = true by decide, ↓reduceIte]; rw [← hIdx0]; exact hSlotBnd.2
    apply wp_localSet; apply wp_localGet
    let loc1 := setAt (setAt (setAt (setAt (setAt (setAt (setAt (initLocals [tag, a, b, c, d, h, lbr, flags])
        14 (h &&& 4227858432)) 8 2147483647) 10 (g 19)) 11 (h &&& g 19)) 11 0) 12 ((0 : UInt32) <<< (2 &&& 31))) 13
        (m.read32 (((0 : UInt32) <<< (2 &&& 31)) + 1140850688))
    have hRes := hRest loc1 (by simp [loc1, setAt, initLocals]) (by simp [loc1, setAt, initLocals]) (by simp [loc1, setAt, initLocals])
      (by simp [loc1, setAt, initLocals]) (by simp [loc1, setAt, initLocals]) (by simp [loc1, setAt, initLocals])
      (by simp [loc1, setAt, initLocals]) (by simp [loc1, setAt, initLocals]) (by simp [loc1, setAt])
      (by simp [loc1, setAt, hIdx0, h2]) (by simp [loc1, setAt, hIdx0, h2]) (by simp [loc1, setAt])
    have hStk : loc1 13 = m.read32 (exprHtSlotIdx h (g 19) <<< 2 + 1140850688) := by simp [loc1, setAt, hIdx0, h2]
    have hW : ∀ x, x = m.read32 (exprHtSlotIdx h (g 19) <<< 2 + 1140850688) →
        WasmWP env exprInternPersistentTail ⟨loc1, g, m, [x]⟩ Q := by rintro _ rfl; exact hRes
    exact hW _ hStk
  · have hIdxEq : exprHtSlotIdx h (g 19) = h &&& g 19 := by simp [exprHtSlotIdx, hWrap]
    apply wp_ifElse_false (by simp [setAt, initLocals, hWrap, Wasm.boolToU32])
    apply wp_nil
    apply wp_localGet; apply wp_i32Const; apply wp_i32Shl; apply wp_localSet
    apply wp_localGet
    apply Wasm.VCG.wp_i32Load_add
    · simp only [setAt, initLocals, h2, show ((12 : Nat) == 12) = true by decide,
                 show ((11 : Nat) == 11) = true by decide, show ((5 : Nat) == 14) = false by decide,
                 show ((5 : Nat) == 8) = false by decide, show ((5 : Nat) == 10) = false by decide,
                 show ((10 : Nat) == 10) = true by decide, Bool.false_eq_true, ↓reduceIte,
                 List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      rw [← hIdxEq]; exact hSlotBnd.1
    · simp only [setAt, initLocals, h2, show ((12 : Nat) == 12) = true by decide,
                 show ((11 : Nat) == 11) = true by decide, show ((5 : Nat) == 14) = false by decide,
                 show ((5 : Nat) == 8) = false by decide, show ((5 : Nat) == 10) = false by decide,
                 show ((10 : Nat) == 10) = true by decide, Bool.false_eq_true, ↓reduceIte,
                 List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      rw [← hIdxEq]; exact hSlotBnd.2
    apply wp_localSet; apply wp_localGet
    let loc2 := setAt (setAt (setAt (setAt (setAt (setAt (initLocals [tag, a, b, c, d, h, lbr, flags])
        14 (h &&& 4227858432)) 8 2147483647) 10 (g 19)) 11 (h &&& g 19))
        12 ((h &&& g 19) <<< (2 &&& 31))) 13
        (m.read32 ((h &&& g 19) <<< (2 &&& 31) + 1140850688))
    have hRes := hRest loc2 (by simp [loc2, setAt, initLocals]) (by simp [loc2, setAt, initLocals]) (by simp [loc2, setAt, initLocals])
      (by simp [loc2, setAt, initLocals]) (by simp [loc2, setAt, initLocals]) (by simp [loc2, setAt, initLocals])
      (by simp [loc2, setAt, initLocals]) (by simp [loc2, setAt, initLocals]) (by simp [loc2, setAt])
      (by simp [loc2, setAt, initLocals, hIdxEq, h2]) (by simp [loc2, setAt, initLocals, hIdxEq, h2]) (by simp [loc2, setAt])
    have hStk : loc2 13 = m.read32 (exprHtSlotIdx h (g 19) <<< 2 + 1140850688) := by simp [loc2, setAt, initLocals, hIdxEq, h2]
    have hW : ∀ x, x = m.read32 (exprHtSlotIdx h (g 19) <<< 2 + 1140850688) →
        WasmWP env exprInternPersistentTail ⟨loc2, g, m, [x]⟩ Q := by rintro _ rfl; exact hRes
    exact hW _ hStk

/-- Positive equality triple for `$expr_node_eq` (func 51): when all 6 fields match, returns `1`. -/
private theorem expr_node_eq_true_triple (env : ModuleEnv) {m g envV lctx} (A : ArenaValid m g envV lctx)
    (cur tag a b c d h lbr flags : UInt32) {newExpr : VExpr}
    (hcur : A.exprValid cur) (hspec : ValidNewExpr A tag a b c d lbr flags newExpr)
    (hH : m.read32 (exprAddr cur + 20) = h) (hT : m.read32 (exprAddr cur) = tag)
    (hA : m.read32 (exprAddr cur + 4) = a) (hB : m.read32 (exprAddr cur + 8) = b)
    (hC : m.read32 (exprAddr cur + 12) = c) (hD : m.read32 (exprAddr cur + 16) = d) :
    WasmTriple env
      (fun st => st = ⟨initLocals [cur, tag, a, b, c, d, h], g, m, []⟩)
      exprNodeEqInstrs
      (FuncPost (fun st' => st'.stack = [1] ∧ st'.globals = g ∧ st'.mem = m)) := by
  have hlt := A.expr_valid_lt cur hcur
  have hmem := A.mem_size
  have hsh := expr_shl5_toNat cur hlt
  have hmaskZero : (((1 : UInt32) <<< (tag &&& 31)) &&& 776) = 0 := by
    rcases hspec with
      ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
      ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have hbd : ∀ off : UInt32, off.toNat ≤ 0x06800014 →
      (cur <<< (5 &&& 31)).toNat + off.toNat < 2 ^ 32 ∧
      (cur <<< (5 &&& 31)).toNat + off.toNat + 4 ≤ m.sizeBytes := by
    intro off hoff; rw [hsh]; unfold exprMaxEntries Kernel.memSizeBytes at *; omega
  have h5 : (5 : UInt32) &&& 31 = 5 := by decide
  have h0 : (cur <<< 5) + 109051904 = exprAddr cur := by simpa using expr_off_comm5 cur 0 hlt (by decide)
  have h4 : (cur <<< 5) + 109051908 = exprAddr cur + 4 := expr_off_comm5 cur 4 hlt (by decide)
  have h8 : (cur <<< 5) + 109051912 = exprAddr cur + 8 := expr_off_comm5 cur 8 hlt (by decide)
  have h12 : (cur <<< 5) + 109051916 = exprAddr cur + 12 := expr_off_comm5 cur 12 hlt (by decide)
  have h16 : (cur <<< 5) + 109051920 = exprAddr cur + 16 := expr_off_comm5 cur 16 hlt (by decide)
  have h20 : (cur <<< 5) + 109051924 = exprAddr cur + 20 := expr_off_comm5 cur 20 hlt (by decide)
  rintro _ rfl; unfold exprNodeEqInstrs FuncPost
  apply wp_localGet; apply wp_i32Const; apply wp_i32Shl; apply wp_localSet
  apply wp_localGet
  apply Wasm.VCG.wp_i32Load_add (by simp [setAt, initLocals]; exact (hbd 109051924 (by decide)).1)
    (by simp [setAt, initLocals]; exact (hbd 109051924 (by decide)).2)
  apply wp_localGet; apply wp_i32Ne
  apply wp_ifElse_false (by simp [setAt, initLocals, h5, h20, hH, Wasm.boolToU32])
  apply wp_nil; apply wp_localGet
  apply Wasm.VCG.wp_i32Load_add (by simp [setAt, initLocals]; exact (hbd 109051904 (by decide)).1)
    (by simp [setAt, initLocals]; exact (hbd 109051904 (by decide)).2)
  apply wp_localGet; apply wp_i32Ne
  apply wp_ifElse_false (by simp [setAt, initLocals, h5, h0, hT, Wasm.boolToU32])
  apply wp_nil; apply wp_i32Const; apply wp_localGet; apply wp_i32Shl; apply wp_i32Const; apply wp_i32And; apply wp_i32Eqz
  apply wp_ifElse_true (by simp [setAt, initLocals, hmaskZero, Wasm.boolToU32])
  wasm_vcg
  · exact (hbd 109051908 (by decide)).1
  · exact (hbd 109051908 (by decide)).2
  · exact (hbd 109051912 (by decide)).1
  · exact (hbd 109051912 (by decide)).2
  · exact (hbd 109051916 (by decide)).1
  · exact (hbd 109051916 (by decide)).2
  · exact (hbd 109051920 (by decide)).1
  · exact (hbd 109051920 (by decide)).2
  · simp [h5, h4, h8, h12, h16, hA, hB, hC, hD, Wasm.boolToU32]

set_option maxRecDepth 8192 in
/-- Persistent-mode slot-0 HIT Hoare triple for `$expr_intern` (func 55). -/
theorem expr_intern_hit_triple {m g envV lctx} (A : ArenaValid m g envV lctx)
    (tag a b c d h lbr flags : UInt32) {newExpr : VExpr}
    (hspec : ValidNewExpr A tag a b c d lbr flags newExpr)
    (hPers : g 13 = 2147483647)
    (hMask : (g 19).toNat ≤ 67108863)
    (hHit : let slotOff := (exprHtSlotIdx h (g 19)) <<< 2
            let entry := m.read32 (slotOff + 0x44000000)
            let cand := entry &&& 67108863
            entry ≠ 0 ∧ (entry &&& 4227858432) = (h &&& 4227858432) ∧
            A.exprValid cand ∧
            m.read32 (exprAddr cand + 20) = h ∧
            m.read32 (exprAddr cand) = tag ∧
            m.read32 (exprAddr cand + 4) = a ∧
            m.read32 (exprAddr cand + 8) = b ∧
            m.read32 (exprAddr cand + 12) = c ∧
            m.read32 (exprAddr cand + 16) = d) :
    let cand := (m.read32 (((exprHtSlotIdx h (g 19)) <<< 2) + 0x44000000)) &&& 67108863
    WasmTriple allKernelEnv
      (fun st => st = ⟨initLocals [tag, a, b, c, d, h, lbr, flags], g, m, []⟩)
      exprInternInstrs
      (FuncPost (fun st' =>
        st'.stack = [cand] ∧ st'.globals = g ∧
        Modifies ExprHitModRegion (fun _ => False) ⟨initLocals [tag, a, b, c, d, h, lbr, flags], g, m, []⟩ st' ∧
        A.exprValid cand ∧ A.denoteExpr cand = newExpr)) := by
  have hmem := A.mem_size
  have hcall51 : allKernelEnv 51 = some spec_51 := rfl
  have h16Bnd : (16 : UInt32).toNat + (0 : UInt32).toNat < 2 ^ 32 ∧
      (16 : UInt32).toNat + (0 : UInt32).toNat + 4 ≤ m.sizeBytes := by
    unfold Kernel.memSizeBytes at hmem; simp only [UInt32.toNat_ofNat]; omega
  obtain ⟨hNe0, hTagEq, hCandV, hH, hT, hA, hB, hC, hD⟩ := hHit
  have hDen := denoteExpr_eq_of_fields A hCandV hspec hT hA hB hC hD
  dsimp only; rintro _ rfl
  apply wp_expr_intern_slot hPers hMask hmem
  intro loc hl0 hl1 hl2 hl3 hl4 hl5 _ _ _ _ hl13 hl14
  unfold exprInternPersistentTail FuncPost
  apply wp_ifElse_true (by simpa [bne_iff_ne] using hNe0)
  apply wp_localGet; apply wp_i32Const; apply wp_i32And; apply wp_localGet; apply wp_i32Eq
  apply wp_ifElse_true (by simp [hl13, hl14, hTagEq, Wasm.boolToU32])
  apply wp_localGet; apply wp_i32Const; apply wp_i32And; apply wp_localSet
  apply wp_localGet; apply wp_localGet; apply wp_localGet; apply wp_localGet
  apply wp_localGet; apply wp_localGet; apply wp_localGet
  wasm_call hcall51 decode_spec_51
    (expr_node_eq_true_triple allKernelEnv A _ tag a b c d h lbr flags hCandV hspec hH hT hA hB hC hD)
  · simp [setAt, hl0, hl1, hl2, hl3, hl4, hl5, hl13]
  · intro st1 ⟨hstk1, hg1, hm1⟩
    refine ⟨[1], by rw [hstk1]; rfl, ?_⟩
    rw [hg1, hm1]
    apply wp_ifElse_true (by decide)
    apply wp_i32Const; apply wp_i32Const
    apply Wasm.VCG.wp_i32Load_add h16Bnd.1 h16Bnd.2
    apply wp_i32Const; apply wp_i32Add
    apply Wasm.VCG.wp_i32Store0 (by unfold Kernel.memSizeBytes at hmem; simp only [UInt32.toNat_ofNat]; omega)
    intro m1 hm1s
    apply wp_localGet; apply wp_ret
    refine ⟨Or.inr rfl, by simp [setAt, hl13], rfl, ?_, hCandV, hDen⟩
    refine ⟨ByteMem.store32_sizeBytes hm1s, ?_, fun _ _ => rfl⟩
    intro x hx
    exact ByteMem.read8_store32_disjoint (a := x) hm1s (by simp only [UInt32.toNat_ofNat]; omega)
      (by simp only [UInt32.toNat_ofNat]; unfold ExprHitModRegion at hx; omega)

/-- **Flagship A0 Theorem (`$expr_intern` HIT)**: Real compiled `spec_55` bytecode over `ByteMem`
    on a persistent HT slot-0 hit returns the existing valid node denoting `newExpr` and preserves `ArenaValid`. -/
theorem expr_intern_hit_sound {m g envV lctx} (A : ArenaValid m g envV lctx)
    (tag a b c d h lbr flags res : UInt32) (fuel : Nat) (g' : Nat → UInt32) (m' : ByteMem)
    {newExpr : VExpr}
    (hspec : ValidNewExpr A tag a b c d lbr flags newExpr)
    (hPers : g 13 = 2147483647)
    (hMask : (g 19).toNat ≤ 67108863)
    (hHit : let slotOff := (exprHtSlotIdx h (g 19)) <<< 2
            let entry := m.read32 (slotOff + 0x44000000)
            let cand := entry &&& 67108863
            entry ≠ 0 ∧ (entry &&& 4227858432) = (h &&& 4227858432) ∧
            A.exprValid cand ∧
            m.read32 (exprAddr cand + 20) = h ∧
            m.read32 (exprAddr cand) = tag ∧
            m.read32 (exprAddr cand + 4) = a ∧
            m.read32 (exprAddr cand + 8) = b ∧
            m.read32 (exprAddr cand + 12) = c ∧
            m.read32 (exprAddr cand + 16) = d)
    (hExec : byteExecRaw allKernelEnv fuel spec_55.rawBytes
               [tag, a, b, c, d, h, lbr, flags] g m = some ([res], g', m')) :
    g' = g ∧
    ∃ A' : ArenaValid m' g' envV lctx,
      A'.exprValid res ∧ A'.denoteExpr res = newExpr ∧
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr ∧
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel := by
  have ⟨st', hstk, hg, hm, hst0, hg0, hmod, hcV, hcDen⟩ :=
    byteExecRaw_partial_of_triple decode_spec_55
      (expr_intern_hit_triple A tag a b c d h lbr flags hspec hPers hMask hHit) rfl hExec
  rw [hst0] at hstk; cases hstk
  rw [hg0] at hg; subst hg; subst hm
  have hmod' : Modifies ExprHitModRegion (fun _ => False)
      ⟨fun _ => 0, g, m, []⟩ ⟨fun _ => 0, g, st'.mem, []⟩ :=
    ⟨hmod.1, hmod.2.1, fun _ _ => rfl⟩
  let A' : ArenaValid st'.mem g envV lctx := ArenaValid.of_hit_mod A hmod'
  refine ⟨rfl, A', hcV, hcDen, rfl, rfl, rfl, rfl⟩

/-- Memory region modified by `$expr_intern` on a persistent miss:
    `ExprNodeModRegion id` plus persistent Expr HT `[0x44000000, 0x54000000)`.
    Strictly disjoint from L1 BVar/Sort caches `[0x35201000, 0x35202000)`. -/
def ExprInternModRegion (id : UInt32) (a : Nat) : Prop :=
  ExprNodeModRegion id a ∨ (0x44000000 ≤ a ∧ a < 0x54000000)

theorem exprInternMod_sub_allocMod (id : UInt32) (a : Nat)
    (h : ExprInternModRegion id a) : ExprAllocModRegion id a := by
  rcases h with hN | hHT
  · exact exprNodeMod_sub_allocMod id a hN
  · unfold ExprAllocModRegion; omega

set_option maxRecDepth 8192 in
/-- Persistent-mode slot-0 MISS / INSERT Hoare triple for `$expr_intern` (func 55).
    Proves the real allocation + hash-table insertion path: calls `$expr_alloc_node`,
    verifies no rehash is triggered via `$expr_live_count`, writes `(h &&& 0xFC000000) ||| id`
    into `exprHtBase + slotOff`, and returns `id = g 3`. -/
theorem expr_intern_miss_triple {m g envV lctx} (A : ArenaValid m g envV lctx)
    (tag a b c d h lbr flags : UInt32) {newExpr : VExpr}
    (hspec : ValidNewExpr A tag a b c d lbr flags newExpr)
    (hReady : ExprAllocReady A)
    (hPers : g 13 = 2147483647)
    (hMask : (g 19).toNat ≤ 67108863)
    (hEmpty : m.read32 (((exprHtSlotIdx h (g 19)) <<< 2) + 0x44000000) = 0)
    (hNoRehash : (g 19).toNat = 67108863 ∨ (g 3 + 1).toNat < (g 19 - (g 19 >>> 2)).toNat) :
    let id := g 3
    WasmTriple allKernelEnv
      (fun st => st = ⟨initLocals [tag, a, b, c, d, h, lbr, flags], g, m, []⟩)
      exprInternInstrs
      (FuncPost (fun st' =>
        st'.stack = [id] ∧ st'.globals = setAt g 3 (id + 1) ∧
        Modifies (ExprInternModRegion id) (fun i => i = 3)
          ⟨initLocals [tag, a, b, c, d, h, lbr, flags], g, m, []⟩ st' ∧
        st'.mem.read32 (exprAddr id) = tag ∧
        st'.mem.read32 (exprAddr id + 4) = a ∧
        st'.mem.read32 (exprAddr id + 8) = b ∧
        st'.mem.read32 (exprAddr id + 12) = c ∧
        st'.mem.read32 (exprAddr id + 16) = d ∧
        (st'.mem.read32 (exprAddr id + 24)).toNat = newExpr.looseBVarRange ∧
        FmaxBitInv st'.mem id ∧
        ((st'.mem.read32 (exprAddr id + 28) &&& 1) != 0) = newExpr.containsFVar ∧
        exprHasLpBit st'.mem id = newExpr.hasLevelParam ∧
        (∀ e : UInt32, e.toNat < exprMaxEntries → e ≠ id → exprHasLpBit st'.mem e = exprHasLpBit m e))) := by
  have hmem := A.mem_size
  have hcall52 : allKernelEnv 52 = some spec_52 := rfl
  have hcall44 : allKernelEnv 44 = some spec_44 := rfl
  have hidLt := hReady.hidLt
  have hIdxLt := exprHtSlotIdx_lt h (g 19) hMask
  have hSh := exprHtSlot_shl2_toNat (exprHtSlotIdx h (g 19)) hIdxLt
  have h2 : (2 : UInt32) &&& 31 = 2 := by decide
  have hSh2 : ((exprHtSlotIdx h (g 19)) <<< 2).toNat = (exprHtSlotIdx h (g 19)).toNat * 4 := by
    rw [← h2]; exact hSh
  have hSlotBnd : ((exprHtSlotIdx h (g 19)) <<< 2).toNat + (1140850688 : UInt32).toNat < 2 ^ 32 ∧
      ((exprHtSlotIdx h (g 19)) <<< 2).toNat + (1140850688 : UInt32).toNat + 4 ≤ m.sizeBytes := by
    rw [hSh2]; have : (1140850688 : UInt32).toNat = 0x44000000 := rfl
    unfold Kernel.memSizeBytes at hmem; omega
  have hLive : (if 48234496 ≤ g 3 + 1 then (g 3 + 1) - 25165840 else g 3 + 1) = g 3 + 1 := by
    have hsum : (g 3 + 1).toNat = (g 3).toNat + 1 := by
      rw [UInt32.toNat_add]; have : (1 : UInt32).toNat = 1 := rfl
      unfold exprMaxEntries at hidLt; omega
    have hnot : ¬ (48234496 ≤ g 3 + 1) := by
      rw [UInt32.le_iff_toNat_le, hsum]; unfold exprMaxEntries at hidLt; simp only [UInt32.toNat_ofNat]; omega
    simp [hnot]
  have hRehashFalse : (Wasm.boolToU32 (decide (g 19 - g 19 >>> (2 &&& 31) ≤ g 3 + 1)) &&&
      Wasm.boolToU32 (decide (g 19 < 67108863))) = 0 := by
    have h2' : (2 : UInt32) &&& 31 = 2 := by decide
    rw [h2']
    rcases hNoRehash with hEq | hLt
    · have hnot : ¬ (g 19 < 67108863) := by
        rw [UInt32.lt_iff_toNat_lt]; simp only [UInt32.toNat_ofNat]; omega
      simp [hnot, Wasm.boolToU32]
    · have hnot : ¬ (g 19 - g 19 >>> 2 ≤ g 3 + 1) := by
        rw [UInt32.le_iff_toNat_le]; omega
      simp [hnot, Wasm.boolToU32]
  have hIdAddr := exprAddr_toNat (g 3) hidLt
  have hCont : ∀ (slotOff : UInt32),
      slotOff.toNat + 4 ≤ 0x10000000 →
      ∀ st1 : ByteState, ∀ m2 : ByteMem,
        st1.mem.store32 (slotOff + 1140850688) ((h &&& 4227858432) ||| g 3) = some m2 →
        (st1.stack = [g 3] ∧ st1.globals = setAt g 3 (g 3 + 1) ∧
         Modifies (ExprNodeModRegion (g 3)) (fun i => i = 3)
           ⟨initLocals [tag, a, b, c, d, h, lbr, flags], g, m, []⟩ st1 ∧
         st1.mem.read32 (exprAddr (g 3)) = tag ∧
         st1.mem.read32 (exprAddr (g 3) + 4) = a ∧
         st1.mem.read32 (exprAddr (g 3) + 8) = b ∧
         st1.mem.read32 (exprAddr (g 3) + 12) = c ∧
         st1.mem.read32 (exprAddr (g 3) + 16) = d ∧
         (st1.mem.read32 (exprAddr (g 3) + 24)).toNat = newExpr.looseBVarRange ∧
         FmaxBitInv st1.mem (g 3) ∧
         ((st1.mem.read32 (exprAddr (g 3) + 28) &&& 1) != 0) = newExpr.containsFVar ∧
         exprHasLpBit st1.mem (g 3) = newExpr.hasLevelParam ∧
         (∀ e : UInt32, e.toNat < exprMaxEntries → e ≠ g 3 → exprHasLpBit st1.mem e = exprHasLpBit m e)) →
        Modifies (ExprInternModRegion (g 3)) (fun i => i = 3)
          ⟨initLocals [tag, a, b, c, d, h, lbr, flags], g, m, []⟩ ⟨st1.locals, st1.globals, m2, [g 3]⟩ ∧
        m2.read32 (exprAddr (g 3)) = tag ∧
        m2.read32 (exprAddr (g 3) + 4) = a ∧
        m2.read32 (exprAddr (g 3) + 8) = b ∧
        m2.read32 (exprAddr (g 3) + 12) = c ∧
        m2.read32 (exprAddr (g 3) + 16) = d ∧
        (m2.read32 (exprAddr (g 3) + 24)).toNat = newExpr.looseBVarRange ∧
        FmaxBitInv m2 (g 3) ∧
        ((m2.read32 (exprAddr (g 3) + 28) &&& 1) != 0) = newExpr.containsFVar ∧
        exprHasLpBit m2 (g 3) = newExpr.hasLevelParam ∧
        (∀ e : UInt32, e.toNat < exprMaxEntries → e ≠ g 3 → exprHasLpBit m2 e = exprHasLpBit m e) := by
    intro slotOff hSLt st1 m2 hm2s ⟨_, hg1, hmod1, ht1, ha1, hb1, hc1, hd1, hlbr1, hf1, hfv1, hlp1, hlpO1⟩
    have hWAddr : (slotOff + 1140850688).toNat = slotOff.toNat + 0x44000000 := by
      rw [UInt32.toNat_add]; have : (1140850688 : UInt32).toNat = 0x44000000 := rfl; omega
    have hDisjNode : ∀ off : UInt32, off.toNat ≤ 28 →
        m2.read32 (exprAddr (g 3) + off) = st1.mem.read32 (exprAddr (g 3) + off) := by
      intro off hoff
      have hA : (exprAddr (g 3) + off).toNat = 0x06800000 + (g 3).toNat * 32 + off.toNat := by
        rw [UInt32.toNat_add, hIdAddr]; unfold exprMaxEntries at hidLt; omega
      exact ByteMem.read32_store32_disjoint hm2s (by rw [hWAddr]; omega)
        (by rw [hA]; unfold exprMaxEntries at hidLt; omega)
        (Or.inr (by rw [hA, hWAddr]; unfold exprMaxEntries at hidLt; omega))
    have hDisjLp : ∀ e : UInt32, e.toNat < exprMaxEntries →
        exprHasLpBit m2 e = exprHasLpBit st1.mem e := by
      intro e he; unfold exprHasLpBit
      have hLpAddr : ((0x62000000 : UInt32) + (e >>> 3)).toNat = 0x62000000 + e.toNat / 8 := by
        rw [UInt32.toNat_add, UInt32.toNat_shiftRight]
        have h3 : (3 : UInt32).toNat % 32 = 3 := by decide
        have hbase : (0x62000000 : UInt32).toNat = 0x62000000 := rfl
        rw [h3, hbase, Nat.shiftRight_eq_div_pow]; unfold exprMaxEntries at he; omega
      have hr8 : m2.read8 ((0x62000000 : UInt32) + (e >>> 3)) = st1.mem.read8 ((0x62000000 : UInt32) + (e >>> 3)) :=
        ByteMem.read8_store32_disjoint hm2s (by rw [hWAddr]; omega)
          (by rw [hLpAddr, hWAddr]; omega)
      rw [hr8]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨by rw [ByteMem.store32_sizeBytes hm2s]; exact hmod1.1, ?_, fun i hi => hmod1.2.2 i hi⟩
      intro x hx
      have hDisjX : x.toNat < (slotOff + 1140850688).toNat ∨ (slotOff + 1140850688).toNat + 4 ≤ x.toNat := by
        by_cases h1 : x.toNat < (slotOff + 1140850688).toNat
        · exact Or.inl h1
        · right
          by_cases h2 : (slotOff + 1140850688).toNat + 4 ≤ x.toNat
          · exact h2
          · exfalso; apply hx; exact Or.inr (by rw [hWAddr] at *; omega)
      rw [ByteMem.read8_store32_disjoint (a := x) hm2s (by rw [hWAddr]; omega) hDisjX]
      exact hmod1.2.1 x (fun hN => hx (Or.inl hN))
    · rw [← UInt32.add_zero (exprAddr (g 3)), hDisjNode 0 (by decide)]; simpa using ht1
    · rw [hDisjNode 4 (by decide)]; exact ha1
    · rw [hDisjNode 8 (by decide)]; exact hb1
    · rw [hDisjNode 12 (by decide)]; exact hc1
    · rw [hDisjNode 16 (by decide)]; exact hd1
    · rw [hDisjNode 24 (by decide)]; exact hlbr1
    · unfold FmaxBitInv; rw [hDisjNode 28 (by decide)]; exact hf1
    · rw [hDisjNode 28 (by decide)]; exact hfv1
    · rw [hDisjLp (g 3) hidLt]; exact hlp1
    · intro e he hne; rw [hDisjLp e he]; exact hlpO1 e he hne
  dsimp only; rintro _ rfl
  apply wp_expr_intern_slot hPers hMask hmem
  intro loc hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl10 hl12 _ hl14
  unfold exprInternPersistentTail FuncPost
  apply wp_ifElse_false (by simp [hEmpty])
  apply wp_nil
  apply wp_localGet; apply wp_localGet; apply wp_localGet; apply wp_localGet
  apply wp_localGet; apply wp_localGet; apply wp_localGet; apply wp_localGet
  wasm_call hcall52 decode_spec_52
    (expr_alloc_node_triple A tag a b c d h lbr flags hspec hReady.hfmaxAll hidLt)
  · simp [hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7]
  · intro st1 hst1
    refine ⟨[g 3], by rw [hst1.1]; rfl, ?_⟩
    rw [hst1.2.1]
    apply wp_localSet; apply wp_localGet; apply wp_i32Eqz
    apply wp_ifElse_false (by simp [setAt, hReady.hidNe0, Wasm.boolToU32])
    apply wp_nil; apply wp_globalGet
    wasm_call hcall44 decode_spec_44 (expr_live_count_triple allKernelEnv (g 3 + 1) (setAt g 3 (g 3 + 1)) st1.mem)
    · simp [setAt]
    · intro st2 ⟨hstk2, hg2, hm2⟩
      rw [hLive] at hstk2
      refine ⟨[g 3 + 1], by rw [hstk2]; rfl, ?_⟩
      rw [hg2, hm2]
      apply wp_localGet; apply wp_localGet; apply wp_i32Const; apply wp_i32ShrU
      apply wp_i32Sub; apply wp_i32GeU
      apply wp_localGet; apply wp_i32Const; apply wp_i32LtU; apply wp_i32And
      apply wp_ifElse_false (by
        simp only [setAt, hl10, show ((10 : Nat) == 16) = false by decide, Bool.false_eq_true, ↓reduceIte]
        rw [hRehashFalse]; rfl)
      apply wp_localGet; apply wp_localGet; apply wp_localGet; apply wp_i32Or
      apply Wasm.VCG.wp_i32Store_add (by simp [setAt, hl12]; exact hSlotBnd.1)
        (by simp [setAt, hl12, hst1.2.2.1.1]; exact hSlotBnd.2)
      intro m2 hm2s
      apply wp_nil; apply wp_localGet; apply wp_nil
      have hSLt : ((exprHtSlotIdx h (g 19)) <<< 2).toNat + 4 ≤ 0x10000000 := by omega
      simp only [setAt, hl12, hl14] at hm2s
      have hc := hCont ((exprHtSlotIdx h (g 19)) <<< 2) hSLt st1 m2 hm2s hst1
      simp only [setAt, hst1.2.1] at hc ⊢
      refine ⟨Or.inl trivial, by simp [setAt], trivial, ⟨hc.1.1, hc.1.2.1, hc.1.2.2⟩, hc.2⟩

/-- Helper: build `ArenaValid` extension from `ExprInternModRegion` postcondition (reused by all constructors!). -/
theorem ArenaValid.of_intern_miss {m m' : ByteMem} {g envV lctx} (A : ArenaValid m g envV lctx)
    {tag a b c d lbr flags : UInt32} {newExpr : VExpr}
    (hspec : ValidNewExpr A tag a b c d lbr flags newExpr)
    (hReady : ExprAllocReady A)
    (hmod : Modifies (ExprInternModRegion (g 3)) (fun i => i = 3)
      ⟨fun _ => 0, g, m, []⟩ ⟨fun _ => 0, setAt g 3 (g 3 + 1), m', []⟩)
    (ht : m'.read32 (exprAddr (g 3)) = tag)
    (ha' : m'.read32 (exprAddr (g 3) + 4) = a)
    (hb' : m'.read32 (exprAddr (g 3) + 8) = b)
    (hc' : m'.read32 (exprAddr (g 3) + 12) = c)
    (hd' : m'.read32 (exprAddr (g 3) + 16) = d)
    (hlbr : (m'.read32 (exprAddr (g 3) + 24)).toNat = newExpr.looseBVarRange)
    (hfmax : FmaxBitInv m' (g 3))
    (hfv : ((m'.read32 (exprAddr (g 3) + 28) &&& 1) != 0) = newExpr.containsFVar)
    (hlp : exprHasLpBit m' (g 3) = newExpr.hasLevelParam)
    (hlpO : ∀ e : UInt32, e.toNat < exprMaxEntries → e ≠ g 3 → exprHasLpBit m' e = exprHasLpBit m e) :
    ∃ A' : ArenaValid m' (setAt g 3 (g 3 + 1)) envV lctx,
      A'.exprValid (g 3) ∧ A'.denoteExpr (g 3) = newExpr ∧
      (∀ e, A.exprValid e → A'.exprValid e ∧ A'.denoteExpr e = A.denoteExpr e) ∧
      (∀ e, A'.exprValid e → FmaxBitInv m' e) ∧
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel := by
  have hidLt := hReady.hidLt
  have hidAddr := exprAddr_toNat (g 3) hidLt
  have hpreId : memAgreeOn m m' 0x2C (exprAddr (g 3)).toNat :=
    memAgreeOn_of_modifies hmod (fun x hx1 hx2 hW => by
      rcases hW with hN | hHT
      · simp only [ExprNodeModRegion] at hN; unfold exprMaxEntries at hidLt; omega
      · unfold exprMaxEntries at hidLt; omega)
  have hSortL1Agree : memAgreeOn m m' 0x35201800 0x35202000 :=
    memAgreeOn_of_modifies hmod (fun x hx1 hx2 hW => by
      rcases hW with hN | hHT
      · simp only [ExprNodeModRegion] at hN; unfold exprMaxEntries at hidLt; omega
      · omega)
  have hSortL1 : ∀ lvl : UInt32, lvl.toNat < 256 → A.lvlValid lvl →
      let caddr := sortL1Addr lvl
      let cep := m'.read32 caddr
      let res' := m'.read32 (caddr + 4)
      (cep == 1 || cep == (g 14 <<< 1)) = true →
      (A.exprValid res' ∨ res' = g 3) ∧
      (if res' = g 3 then newExpr else A.denoteExpr res') = .sort (A.denoteLevel lvl) := by
    intro lvl hl hlv
    have ha := sortL1Addr_toNat lvl hl
    have h0 : m'.read32 (sortL1Addr lvl) = m.read32 (sortL1Addr lvl) :=
      (read32_eq_of_memAgreeOn hSortL1Agree (by omega) (by omega) (by omega)).symm
    have h4 : m'.read32 (sortL1Addr lvl + 4) = m.read32 (sortL1Addr lvl + 4) := by
      have hsum : (sortL1Addr lvl + 4).toNat = 0x35201800 + lvl.toNat * 8 + 4 := by
        rw [UInt32.toNat_add, ha]; have : (4 : UInt32).toNat = 4 := rfl; omega
      exact (read32_eq_of_memAgreeOn hSortL1Agree (by omega) (by omega) (by omega)).symm
    dsimp only; rw [h0, h4]
    intro hlive
    obtain ⟨hv, hd⟩ := A.sort_l1_sound lvl hl hlv hlive
    have hne : m.read32 (sortL1Addr lvl + 4) ≠ g 3 := fun heq => by
      have := hReady.hfresh _ hv; rw [heq] at this; omega
    exact ⟨Or.inl hv, by simp [hne, hd]⟩
  have hmodAlloc : Modifies (ExprAllocModRegion (g 3)) (fun i => i = 3)
      ⟨fun _ => 0, g, m, []⟩ ⟨fun _ => 0, setAt g 3 (g 3 + 1), m', []⟩ :=
    ⟨hmod.1, fun x hx => hmod.2.1 x (fun hI => hx (exprInternMod_sub_allocMod (g 3) x.toNat hI)), hmod.2.2⟩
  let A' : ArenaValid m' (setAt g 3 (g 3 + 1)) envV lctx :=
    ArenaValid.extendExpr A rfl hReady.hidNe0 hidLt hReady.hfresh hspec hmodAlloc
      (fun e he n ls hd => by
        rcases hReady.hconstList e he n ls hd with h0 | ⟨hlo, hhi⟩
        · exact Or.inl (by rw [h0]; rfl)
        · exact Or.inr (readU32ListFrom_eq_of_memAgreeOn hpreId 0 _ hlo hhi (by unfold exprMaxEntries at hidLt; omega)).symm)
      (fun slot hs hne => by
        rcases hReady.hdeclList slot hs hne with h0 | ⟨hlo, hhi⟩
        · exact Or.inl h0
        · exact Or.inr (readU32ListFrom_eq_of_memAgreeOn hpreId 0 _ hlo hhi (by unfold exprMaxEntries at hidLt; omega)).symm)
      hSortL1 hReady.hInferFresh ht ha' hb' hc' hd' rfl rfl hlbr hfv hlp
      (fun e he => hlpO e (A.expr_valid_lt e he) (fun heq => by have := hReady.hfresh e he; rw [heq] at this; omega))
  refine ⟨A', Or.inr rfl, by simp [A', ArenaValid.extendExpr], ?_, ?_, rfl, rfl⟩
  · intro e he
    have hne : e ≠ g 3 := fun heq => by have := hReady.hfresh e he; rw [heq] at this; omega
    exact ⟨Or.inl he, by simp [A', ArenaValid.extendExpr, hne]⟩
  · intro e he
    rcases he with he | rfl
    · have hlt := hReady.hfresh e he
      have hea := exprAddr_toNat e (Nat.lt_trans hlt hidLt)
      have h28 : (exprAddr e + 28).toNat = 0x06800000 + e.toNat * 32 + 28 := by
        rw [UInt32.toNat_add, hea]; have : (28 : UInt32).toNat = 28 := rfl; unfold exprMaxEntries at hidLt; omega
      have hr28 : m'.read32 (exprAddr e + 28) = m.read32 (exprAddr e + 28) :=
        (read32_eq_of_memAgreeOn hpreId (by omega) (by omega) (by unfold exprMaxEntries at hidLt; omega)).symm
      unfold FmaxBitInv; rw [hr28]; exact hReady.hfmaxAll e he
    · exact hfmax

/-- **Flagship A0 Theorem (`$expr_intern` MISS/INSERT)**: Real compiled `spec_55` bytecode over `ByteMem`
    on a persistent HT slot-0 miss allocates a new node at `g 3`, inserts into the Expr HT,
    extends `ArenaValid`, and returns `res = g 3` denoting `newExpr`. -/
theorem expr_intern_miss_sound {m g envV lctx} (A : ArenaValid m g envV lctx)
    (tag a b c d h lbr flags res : UInt32) (fuel : Nat) (g' : Nat → UInt32) (m' : ByteMem)
    {newExpr : VExpr}
    (hspec : ValidNewExpr A tag a b c d lbr flags newExpr)
    (hReady : ExprAllocReady A)
    (hPers : g 13 = 2147483647)
    (hMask : (g 19).toNat ≤ 67108863)
    (hEmpty : m.read32 (((exprHtSlotIdx h (g 19)) <<< 2) + 0x44000000) = 0)
    (hNoRehash : (g 19).toNat = 67108863 ∨ (g 3 + 1).toNat < (g 19 - (g 19 >>> 2)).toNat)
    (hExec : byteExecRaw allKernelEnv fuel spec_55.rawBytes
               [tag, a, b, c, d, h, lbr, flags] g m = some ([res], g', m')) :
    res = g 3 ∧ g' = setAt g 3 (g 3 + 1) ∧
    ∃ A' : ArenaValid m' g' envV lctx,
      A'.exprValid res ∧ A'.denoteExpr res = newExpr ∧
      (∀ e, A.exprValid e → A'.exprValid e ∧ A'.denoteExpr e = A.denoteExpr e) ∧
      (∀ e, A'.exprValid e → FmaxBitInv m' e) ∧
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel := by
  have ⟨st', hstk, hg, hm, hst0, hg0, hmod, ht, ha', hb', hc', hd', hlbr, hfmax, hfv, hlp, hlpO⟩ :=
    byteExecRaw_partial_of_triple decode_spec_55
      (expr_intern_miss_triple A tag a b c d h lbr flags hspec hReady hPers hMask hEmpty hNoRehash) rfl hExec
  rw [hst0] at hstk; cases hstk
  rw [hg0] at hg; subst hg; subst hm
  have hmod' : Modifies (ExprInternModRegion (g 3)) (fun i => i = 3)
      ⟨fun _ => 0, g, m, []⟩ ⟨fun _ => 0, setAt g 3 (g 3 + 1), st'.mem, []⟩ :=
    ⟨hmod.1, hmod.2.1, fun i hi => by rw [← hg0]; exact hmod.2.2 i hi⟩
  exact ⟨rfl, rfl, ArenaValid.of_intern_miss A hspec hReady hmod' ht ha' hb' hc' hd' hlbr hfmax hfv hlp hlpO⟩

/-! ### Expression Constructors over `ByteMem` (`$expr_mk_unary_cached`, `$expr_mk_bvar`, `$expr_mk_sort` miss, `$expr_mk_lam`, `$expr_mk_forall`, `$expr_mk_let`, `$expr_mk_proj`, `$expr_mk_mdata`) -/

def exprMkUnaryCachedInstrs : List Instr :=
  [.localGet 1, .localGet 5, .i32LtU, .ifElse .empty
    [.localGet 4, .localGet 1, .i32Const 3, .i32Shl, .i32Add, .localSet 7,
     .globalGet 14, .i32Const 1, .i32Shl, .localSet 8,
     .localGet 7, .i32Load 2 0, .localSet 9,
     .localGet 9, .i32Const 1, .i32Eq, .localGet 9, .localGet 8, .i32Eq, .i32Or,
     .ifElse .empty [.localGet 7, .i32Load 2 4, .ret] [],
     .i32Const 256, .localGet 0, .i32Add, .localGet 1, .call 20, .localSet 6,
     .localGet 0, .localGet 1, .i32Const 0, .i32Const 0, .i32Const 0,
     .localGet 6, .localGet 2, .localGet 3, .call 55, .localSet 10,
     .localGet 10, .ifElse .empty
       [.localGet 7, .i32Const 1, .localGet 8, .localGet 10, .globalGet 13, .i32LtU, .select,
        .i32Store 2 0, .localGet 7, .localGet 10, .i32Store 2 4] [],
     .localGet 10, .ret] [],
   .i32Const 256, .localGet 0, .i32Add, .localGet 1, .call 20, .localSet 6,
   .localGet 0, .localGet 1, .i32Const 0, .i32Const 0, .i32Const 0,
   .localGet 6, .localGet 2, .localGet 3, .call 55]

set_option maxRecDepth 8192 in
theorem decode_spec_63 :
    Decode.decodeBody spec_63.rawBytes = some ⟨5, exprMkUnaryCachedInstrs⟩ := rfl

theorem decode_spec_64 :
    Decode.decodeBody spec_64.rawBytes = some ⟨0,
      [.i32Const 0, .localGet 0, .localGet 0, .i32Const 1, .i32Add,
       .i32Const 0, .i32Const 891293696, .i32Const 256, .call 63]⟩ := rfl

theorem decode_spec_66 :
    Decode.decodeBody spec_66.rawBytes = some ⟨0,
      [.i32Const 2, .localGet 0, .i32Const 0,
       .localGet 0, .i32Load8U 0 926941184, .i32Const 1, .i32Shl,
       .i32Const 891295744, .i32Const 256, .call 63]⟩ := rfl

theorem decode_spec_72 :
    Decode.decodeBody spec_72.rawBytes = some ⟨1,
      [.i32Const 261, .localGet 0, .call 20, .localSet 4,
       .localGet 4, .localGet 1, .call 20, .localSet 4,
       .localGet 4, .localGet 2, .call 20, .localSet 4,
       .localGet 4, .localGet 3, .call 20, .localSet 4,
       .i32Const 5, .localGet 0, .localGet 1, .localGet 2, .localGet 3,
       .localGet 4, .i32Const 0, .i32Const 0, .call 55]⟩ := rfl

theorem decode_spec_73 :
    Decode.decodeBody spec_73.rawBytes = some ⟨1,
      [.i32Const 262, .localGet 0, .call 20, .localSet 4,
       .localGet 4, .localGet 1, .call 20, .localSet 4,
       .localGet 4, .localGet 2, .call 20, .localSet 4,
       .localGet 4, .localGet 3, .call 20, .localSet 4,
       .i32Const 6, .localGet 0, .localGet 1, .localGet 2, .localGet 3,
       .localGet 4, .i32Const 0, .i32Const 0, .call 55]⟩ := rfl

theorem decode_spec_74 :
    Decode.decodeBody spec_74.rawBytes = some ⟨1,
      [.i32Const 263, .localGet 0, .call 20, .localSet 4,
       .localGet 4, .localGet 1, .call 20, .localSet 4,
       .localGet 4, .localGet 2, .call 20, .localSet 4,
       .localGet 4, .localGet 3, .call 20, .localSet 4,
       .i32Const 7, .localGet 0, .localGet 1, .localGet 2, .localGet 3,
       .localGet 4, .i32Const 0, .i32Const 0, .call 55]⟩ := rfl

theorem decode_spec_78 :
    Decode.decodeBody spec_78.rawBytes = some ⟨1,
      [.i32Const 266, .localGet 0, .call 20, .localSet 3,
       .localGet 3, .localGet 1, .call 20, .localSet 3,
       .localGet 3, .localGet 2, .call 20, .localSet 3,
       .i32Const 10, .localGet 0, .localGet 1, .localGet 2, .i32Const 0,
       .localGet 3, .i32Const 0, .i32Const 0, .call 55]⟩ := rfl

theorem decode_spec_79 :
    Decode.decodeBody spec_79.rawBytes = some ⟨1,
      [.i32Const 267, .localGet 0, .call 20, .localSet 1,
       .i32Const 11, .localGet 0, .i32Const 0, .i32Const 0, .i32Const 0,
       .localGet 1, .i32Const 0, .i32Const 0, .call 55]⟩ := rfl

/-- Hash computed by `$expr_mk_unary_cached`. -/
def unaryHash (tag a0 : UInt32) : UInt32 :=
  hashMixVal (256 + tag) a0

/-- Hash computed by `$expr_mk_lam` / `$expr_mk_forall` / `$expr_mk_let`. -/
def quadHash (seed a b c d : UInt32) : UInt32 :=
  hashMixVal (hashMixVal (hashMixVal (hashMixVal seed a) b) c) d

/-- Hash computed by `$expr_mk_proj`. -/
def projHash (a b c : UInt32) : UInt32 :=
  hashMixVal (hashMixVal (hashMixVal 266 a) b) c

set_option maxHeartbeats 800000 in
set_option maxRecDepth 16384 in
/-- **Hoare Triple (`$expr_mk_unary_cached` MISS/ALLOC)**:
    Handles BOTH the L1-cached miss path (`a0 < cap`, writing L1 cache `[1, g 3]`)
    AND the uncached miss path (`cap ≤ a0`), calling `$hash_mix` and `$expr_intern` (miss). -/
theorem expr_mk_unary_cached_miss_triple {m g envV lctx} (A : ArenaValid m g envV lctx)
    (tag a0 lbr flags l1Base cap : UInt32) {newExpr : VExpr}
    (hspec : ValidNewExpr A tag a0 0 0 0 lbr flags newExpr)
    (hReady : ExprAllocReady A)
    (hPers : g 13 = 2147483647)
    (hMask : (g 19).toNat ≤ 67108863)
    (hEmpty : m.read32 (((exprHtSlotIdx (unaryHash tag a0) (g 19)) <<< 2) + 0x44000000) = 0)
    (hNoRehash : (g 19).toNat = 67108863 ∨ (g 3 + 1).toNat < (g 19 - (g 19 >>> 2)).toNat)
    (hL1Range : l1Base.toNat = 0x35201000 ∨ l1Base.toNat = 0x35201800)
    (hCap : cap = 256)
    (hL1Miss : a0 < cap →
      let caddr := l1Base + (a0 <<< 3)
      m.read32 caddr ≠ 1 ∧ m.read32 caddr ≠ (g 14 <<< 1)) :
    let id := g 3
    WasmTriple allKernelEnv
      (fun st => st = ⟨initLocals [tag, a0, lbr, flags, l1Base, cap], g, m, []⟩)
      exprMkUnaryCachedInstrs
      (FuncPost (fun st' =>
        st'.stack = [id] ∧ st'.globals = setAt g 3 (id + 1) ∧
        Modifies (ExprAllocModRegion id) (fun i => i = 3)
          ⟨initLocals [tag, a0, lbr, flags, l1Base, cap], g, m, []⟩ st' ∧
        (∀ x : UInt32, (0x35201800 ≤ x.toNat ∧ x.toNat < 0x35202000) →
          (¬ (a0 < cap ∧ l1Base.toNat = 0x35201800 ∧
              (l1Base + (a0 <<< 3)).toNat ≤ x.toNat ∧ x.toNat < (l1Base + (a0 <<< 3)).toNat + 8)) →
          st'.mem.read8 x = m.read8 x) ∧
        (a0 < cap →
          st'.mem.read32 (l1Base + (a0 <<< 3)) = 1 ∧
          st'.mem.read32 ((l1Base + (a0 <<< 3)) + 4) = id) ∧
        st'.mem.read32 (exprAddr id) = tag ∧
        st'.mem.read32 (exprAddr id + 4) = a0 ∧
        st'.mem.read32 (exprAddr id + 8) = 0 ∧
        st'.mem.read32 (exprAddr id + 12) = 0 ∧
        st'.mem.read32 (exprAddr id + 16) = 0 ∧
        (st'.mem.read32 (exprAddr id + 24)).toNat = newExpr.looseBVarRange ∧
        FmaxBitInv st'.mem id ∧
        ((st'.mem.read32 (exprAddr id + 28) &&& 1) != 0) = newExpr.containsFVar ∧
        exprHasLpBit st'.mem id = newExpr.hasLevelParam ∧
        (∀ e : UInt32, e.toNat < exprMaxEntries → e ≠ id → exprHasLpBit st'.mem e = exprHasLpBit m e))) := by
  have hmem := A.mem_size
  have hcall20 : allKernelEnv 20 = some spec_20 := rfl
  have hcall55 : allKernelEnv 55 = some spec_55 := rfl
  have hidLt := hReady.hidLt
  have hIdAddr := exprAddr_toNat (g 3) hidLt
  have hidLtPers : g 3 < g 13 := by
    rw [hPers, UInt32.lt_iff_toNat_lt]
    unfold exprMaxEntries at hidLt; simp only [UInt32.toNat_ofNat]; omega
  dsimp only; rintro _ rfl; unfold exprMkUnaryCachedInstrs FuncPost
  by_cases hLtCap : a0 < cap
  · have ha0Lt : a0.toNat < 256 := by
      rw [hCap, UInt32.lt_iff_toNat_lt] at hLtCap; simpa using hLtCap
    have h3 : (3 : UInt32) &&& 31 = 3 := by decide
    have hSh3 : (a0 <<< 3).toNat = a0.toNat * 8 := by
      rw [UInt32.toNat_shiftLeft]; have : (3 : UInt32).toNat % 32 = 3 := by decide
      rw [this, Nat.shiftLeft_eq]; simp only [Nat.pow_succ, Nat.pow_zero]; omega
    have hCAddr : (l1Base + (a0 <<< 3)).toNat = l1Base.toNat + a0.toNat * 8 := by
      rw [UInt32.toNat_add, hSh3]; omega
    have hCAddr4 : ((l1Base + (a0 <<< 3)) + 4).toNat = l1Base.toNat + a0.toNat * 8 + 4 := by
      rw [UInt32.toNat_add, hCAddr]; have : (4 : UInt32).toNat = 4 := rfl; omega
    have hCBnd0 : (l1Base + (a0 <<< 3)).toNat + (0 : UInt32).toNat < 2 ^ 32 ∧
        (l1Base + (a0 <<< 3)).toNat + (0 : UInt32).toNat + 4 ≤ m.sizeBytes := by
      rw [hCAddr]; unfold Kernel.memSizeBytes at hmem; simp only [UInt32.toNat_ofNat]; omega
    have hCBnd4 : (l1Base + (a0 <<< 3)).toNat + (4 : UInt32).toNat < 2 ^ 32 ∧
        (l1Base + (a0 <<< 3)).toNat + (4 : UInt32).toNat + 4 ≤ m.sizeBytes := by
      rw [hCAddr]; unfold Kernel.memSizeBytes at hmem; simp only [UInt32.toNat_ofNat]; omega
    obtain ⟨hNe1, hNeEp⟩ := hL1Miss hLtCap
    have hMissCond : (Wasm.boolToU32 (m.read32 (l1Base + (a0 <<< 3)) == 1) |||
        Wasm.boolToU32 (m.read32 (l1Base + (a0 <<< 3)) == (g 14 <<< 1))) = 0 := by
      have h1 : (m.read32 (l1Base + (a0 <<< 3)) == 1) = false := beq_false_of_ne hNe1
      have h2 : (m.read32 (l1Base + (a0 <<< 3)) == (g 14 <<< 1)) = false := beq_false_of_ne hNeEp
      simp [h1, h2, Wasm.boolToU32]
    apply wp_localGet; apply wp_localGet; apply wp_i32LtU
    apply wp_ifElse_true (by simp [initLocals, hLtCap, Wasm.boolToU32])
    apply wp_localGet; apply wp_localGet; apply wp_i32Const; apply wp_i32Shl; apply wp_i32Add; apply wp_localSet
    apply wp_globalGet; apply wp_i32Const; apply wp_i32Shl; apply wp_localSet
    apply wp_localGet
    apply Wasm.VCG.wp_i32Load_add (by simpa [setAt, initLocals, h3] using hCBnd0.1)
      (by simpa [setAt, initLocals, h3] using hCBnd0.2)
    apply wp_localSet
    apply wp_localGet; apply wp_i32Const; apply wp_i32Eq
    apply wp_localGet; apply wp_localGet; apply wp_i32Eq; apply wp_i32Or
    apply wp_ifElse_false (by simp [setAt, initLocals, h3, show (1 : UInt32) &&& 31 = 1 by decide, hMissCond])
    apply wp_nil
    apply wp_i32Const; apply wp_localGet; apply wp_i32Add; apply wp_localGet
    wasm_call hcall20 decode_spec_20 (hash_mix_triple allKernelEnv (256 + tag) a0 g m)
    · simp [setAt, initLocals]
    · intro st1 ⟨hstk1, hg1, hm1⟩
      refine ⟨[hashMixVal (256 + tag) a0], by rw [hstk1]; rfl, ?_⟩
      rw [hg1, hm1]
      apply wp_localSet; apply wp_localGet; apply wp_localGet
      apply wp_i32Const; apply wp_i32Const; apply wp_i32Const
      apply wp_localGet; apply wp_localGet; apply wp_localGet
      wasm_call hcall55 decode_spec_55
        (expr_intern_miss_triple A tag a0 0 0 0 (unaryHash tag a0) lbr flags hspec hReady hPers hMask hEmpty hNoRehash)
      · simp [setAt, initLocals, unaryHash]
      · intro st2 ⟨hstk2, hg2, hmod2, ht2, ha2, hb2, hc2, hd2, hlbr2, hf2, hfv2, hlp2, hlpO2⟩
        refine ⟨[g 3], by rw [hstk2]; rfl, ?_⟩
        rw [hg2]
        apply wp_localSet; apply wp_localGet
        apply wp_ifElse_true (by simp [setAt, hReady.hidNe0])
        apply wp_localGet; apply wp_i32Const; apply wp_localGet; apply wp_localGet
        apply wp_globalGet; apply wp_i32LtU; apply wp_select
        apply Wasm.VCG.wp_i32Store0 (by
          rw [show setAt _ 10 _ 7 = l1Base + (a0 <<< 3) by simp [setAt, initLocals, h3]]
          rw [hmod2.1]; simpa using hCBnd0.2)
        intro m1 hm1s
        rw [show setAt _ 10 _ 7 = l1Base + (a0 <<< 3) by simp [setAt, initLocals, h3]] at hm1s
        have hm1Sz : m1.sizeBytes = m.sizeBytes := by
          rw [ByteMem.store32_sizeBytes hm1s]; exact hmod2.1
        apply wp_localGet; apply wp_localGet
        apply Wasm.VCG.wp_i32Store_add
          (by rw [show setAt _ 10 _ 7 = l1Base + (a0 <<< 3) by simp [setAt, initLocals, h3]]; exact hCBnd4.1)
          (by rw [show setAt _ 10 _ 7 = l1Base + (a0 <<< 3) by simp [setAt, initLocals, h3], hm1Sz]; exact hCBnd4.2)
        intro m2 hm2s
        rw [show setAt _ 10 _ 7 = l1Base + (a0 <<< 3) by simp [setAt, initLocals, h3]] at hm2s
        apply wp_nil; apply wp_localGet; apply wp_ret
        have h13 : setAt g 3 (g 3 + 1) 13 = g 13 := by simp [setAt]
        have hSel1 : (if decide (g 3 < setAt g 3 (g 3 + 1) 13) then (1 : UInt32) else g 14 <<< (1 &&& 31)) = 1 := by
          rw [h13]; simp [hidLtPers]
        let caddr := l1Base + (a0 <<< 3)
        simp only [setAt, initLocals, h3, hSel1] at hm1s hm2s ⊢
        have hc0Nat : (caddr + 0).toNat = caddr.toNat := by simp
        have hDisjNode : ∀ off : UInt32, off.toNat ≤ 28 →
            m2.read32 (exprAddr (g 3) + off) = st2.mem.read32 (exprAddr (g 3) + off) := by
          intro off hoff
          have hA : (exprAddr (g 3) + off).toNat = 0x06800000 + (g 3).toNat * 32 + off.toNat := by
            rw [UInt32.toNat_add, hIdAddr]; unfold exprMaxEntries at hidLt; omega
          rw [ByteMem.read32_store32_disjoint hm2s (by rw [hCAddr4]; omega)
                (by rw [hA]; unfold exprMaxEntries at hidLt; omega)
                (Or.inr (by rw [hA, hCAddr4]; unfold exprMaxEntries at hidLt; omega))]
          exact ByteMem.read32_store32_disjoint hm1s (by rw [hCAddr]; omega)
            (by rw [hA]; unfold exprMaxEntries at hidLt; omega)
            (Or.inr (by rw [hA, hCAddr]; unfold exprMaxEntries at hidLt; omega))
        have hDisjLp : ∀ e : UInt32, e.toNat < exprMaxEntries →
            exprHasLpBit m2 e = exprHasLpBit st2.mem e := by
          intro e he; unfold exprHasLpBit
          have hLpA : ((0x62000000 : UInt32) + (e >>> 3)).toNat = 0x62000000 + e.toNat / 8 := by
            rw [UInt32.toNat_add, UInt32.toNat_shiftRight]
            have h3' : (3 : UInt32).toNat % 32 = 3 := by decide
            have hbase : (0x62000000 : UInt32).toNat = 0x62000000 := rfl
            rw [h3', hbase, Nat.shiftRight_eq_div_pow]; unfold exprMaxEntries at he; omega
          have hr1 : m2.read8 ((0x62000000 : UInt32) + (e >>> 3)) = m1.read8 ((0x62000000 : UInt32) + (e >>> 3)) :=
            ByteMem.read8_store32_disjoint hm2s (by rw [hCAddr4]; omega) (by rw [hLpA, hCAddr4]; omega)
          have hr2 : m1.read8 ((0x62000000 : UInt32) + (e >>> 3)) = st2.mem.read8 ((0x62000000 : UInt32) + (e >>> 3)) :=
            ByteMem.read8_store32_disjoint hm1s (by rw [hCAddr]; omega) (by rw [hLpA, hCAddr]; omega)
          rw [hr1, hr2]
        refine ⟨Or.inr trivial, by simp, trivial, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · refine ⟨by rw [ByteMem.store32_sizeBytes hm2s, hm1Sz], ?_, fun i hi => by rw [← hg2]; exact hmod2.2.2 i hi⟩
          intro x hx
          have hD2 : x.toNat < (caddr + 4).toNat ∨ (caddr + 4).toNat + 4 ≤ x.toNat := by
            by_cases h1 : x.toNat < (caddr + 4).toNat
            · exact Or.inl h1
            · right; by_cases h2 : (caddr + 4).toNat + 4 ≤ x.toNat
              · exact h2
              · exfalso; apply hx; unfold ExprAllocModRegion; rw [hCAddr4] at *; omega
          have hD1 : x.toNat < caddr.toNat ∨ caddr.toNat + 4 ≤ x.toNat := by
            by_cases h1 : x.toNat < caddr.toNat
            · exact Or.inl h1
            · right; by_cases h2 : caddr.toNat + 4 ≤ x.toNat
              · exact h2
              · exfalso; apply hx; unfold ExprAllocModRegion; rw [hCAddr] at *; omega
          rw [ByteMem.read8_store32_disjoint (a := x) hm2s (by rw [hCAddr4]; omega) hD2]
          rw [ByteMem.read8_store32_disjoint (a := x) hm1s (by rw [hCAddr]; omega) hD1]
          exact hmod2.2.1 x (fun hI => hx (exprInternMod_sub_allocMod (g 3) x.toNat hI))
        · intro x hx hNotSlot
          have hD2 : x.toNat < (caddr + 4).toNat ∨ (caddr + 4).toNat + 4 ≤ x.toNat := by
            by_cases h1 : x.toNat < (caddr + 4).toNat
            · exact Or.inl h1
            · right; by_cases h2 : (caddr + 4).toNat + 4 ≤ x.toNat
              · exact h2
              · exfalso; apply hNotSlot; refine ⟨hLtCap, ?_, ?_, ?_⟩
                · rw [hCAddr4] at *; omega
                · rw [hCAddr, hCAddr4] at *; omega
                · rw [hCAddr, hCAddr4] at *; omega
          have hD1 : x.toNat < caddr.toNat ∨ caddr.toNat + 4 ≤ x.toNat := by
            by_cases h1 : x.toNat < caddr.toNat
            · exact Or.inl h1
            · right; by_cases h2 : caddr.toNat + 4 ≤ x.toNat
              · exact h2
              · exfalso; apply hNotSlot; refine ⟨hLtCap, ?_, ?_, ?_⟩
                · rw [hCAddr] at *; omega
                · rw [hCAddr] at *; omega
                · rw [hCAddr] at *; omega
          rw [ByteMem.read8_store32_disjoint (a := x) hm2s (by rw [hCAddr4]; omega) hD2]
          rw [ByteMem.read8_store32_disjoint (a := x) hm1s (by rw [hCAddr]; omega) hD1]
          exact hmod2.2.1 x (fun hI => by
            rcases hI with hN | hHT
            · simp only [ExprNodeModRegion] at hN; unfold exprMaxEntries at hidLt; omega
            · omega)
        · intro _
          refine ⟨?_, ?_⟩
          · rw [ByteMem.read32_store32_disjoint hm2s (by rw [hCAddr4]; omega)
                  (by rw [hCAddr]; omega) (Or.inr (by rw [hCAddr, hCAddr4]; omega))]
            rw [ByteMem.read32_store32_same hm1s (by rw [hCAddr]; omega)]
            simp [h13, hidLtPers, Wasm.boolToU32]
          · exact ByteMem.read32_store32_same hm2s (by rw [hCAddr4]; omega)
        · rw [← UInt32.add_zero (exprAddr (g 3)), hDisjNode 0 (by decide)]; simpa using ht2
        · rw [hDisjNode 4 (by decide)]; exact ha2
        · rw [hDisjNode 8 (by decide)]; exact hb2
        · rw [hDisjNode 12 (by decide)]; exact hc2
        · rw [hDisjNode 16 (by decide)]; exact hd2
        · rw [hDisjNode 24 (by decide)]; exact hlbr2
        · unfold FmaxBitInv; rw [hDisjNode 28 (by decide)]; exact hf2
        · rw [hDisjNode 28 (by decide)]; exact hfv2
        · rw [hDisjLp (g 3) hidLt]; exact hlp2
        · intro e he hne; rw [hDisjLp e he]; exact hlpO2 e he hne
  · -- Uncached path: cap ≤ a0
    apply wp_localGet; apply wp_localGet; apply wp_i32LtU
    apply wp_ifElse_false (by simp [initLocals, hLtCap, Wasm.boolToU32])
    apply wp_nil
    wasm_vcg
    wasm_call hcall20 decode_spec_20 (hash_mix_triple allKernelEnv (256 + tag) a0 g m)
    · simp [setAt, initLocals]
    · intro st1 ⟨hstk1, hg1, hm1⟩
      refine ⟨[hashMixVal (256 + tag) a0], by rw [hstk1]; rfl, ?_⟩
      rw [hg1, hm1]; wasm_vcg
      wasm_call hcall55 decode_spec_55
        (expr_intern_miss_triple A tag a0 0 0 0 (unaryHash tag a0) lbr flags hspec hReady hPers hMask hEmpty hNoRehash)
      · simp [setAt, initLocals, unaryHash]
      · intro st2 ⟨hstk2, hg2, hmod2, ht2, ha2, hb2, hc2, hd2, hlbr2, hf2, hfv2, hlp2, hlpO2⟩
        refine ⟨[g 3], by rw [hstk2]; rfl, ?_⟩
        rw [hg2]; wasm_vcg
        refine ⟨rfl, ?_, ?_, fun h => absurd h hLtCap, ht2, ha2, hb2, hc2, hd2, hlbr2, hf2, hfv2, hlp2, hlpO2⟩
        · exact ⟨hmod2.1, fun x hx => hmod2.2.1 x (fun hI => hx (exprInternMod_sub_allocMod (g 3) x.toNat hI)),
                 fun i hi => by rw [← hg2]; exact hmod2.2.2 i hi⟩
        · intro x hx _
          exact hmod2.2.1 x (fun hI => by
            rcases hI with hN | hHT
            · simp only [ExprNodeModRegion] at hN; unfold exprMaxEntries at hidLt; omega
            · omega)

set_option maxRecDepth 8192 in
/-- **Flagship A0 Theorem (`$expr_mk_bvar` MISS/ALLOC)**: Real compiled `spec_64` bytecode over `ByteMem`
    on a cache miss allocates a new `BVar idx` node at `g 3`, updates the L1 BVar cache (if `idx < 256`),
    extends `ArenaValid`, and returns `res = g 3` denoting `.bvar idx.toNat`. -/
theorem expr_mk_bvar_miss_sound {m g envV lctx} (A : ArenaValid m g envV lctx)
    (idx res : UInt32) (fuel : Nat) (g' : Nat → UInt32) (m' : ByteMem)
    (hlt32 : idx.toNat + 1 < 2 ^ 32)
    (hReady : ExprAllocReady A)
    (hPers : g 13 = 2147483647)
    (hMask : (g 19).toNat ≤ 67108863)
    (hEmpty : m.read32 (((exprHtSlotIdx (unaryHash 0 idx) (g 19)) <<< 2) + 0x44000000) = 0)
    (hNoRehash : (g 19).toNat = 67108863 ∨ (g 3 + 1).toNat < (g 19 - (g 19 >>> 2)).toNat)
    (hL1Miss : idx < 256 →
      let caddr := (891293696 : UInt32) + (idx <<< 3)
      m.read32 caddr ≠ 1 ∧ m.read32 caddr ≠ (g 14 <<< 1))
    (hExec : byteExecRaw allKernelEnv fuel spec_64.rawBytes [idx] g m = some ([res], g', m')) :
    res = g 3 ∧ g' = setAt g 3 (g 3 + 1) ∧
    ∃ A' : ArenaValid m' g' envV lctx,
      A'.exprValid res ∧ A'.denoteExpr res = .bvar idx.toNat ∧
      (∀ e, A.exprValid e → A'.exprValid e ∧ A'.denoteExpr e = A.denoteExpr e) ∧
      (∀ e, A'.exprValid e → FmaxBitInv m' e) ∧
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel := by
  have hidLt := hReady.hidLt
  have hspec : ValidNewExpr A 0 idx 0 0 0 (idx + 1) 0 (.bvar idx.toNat) :=
    Or.inl ⟨rfl, rfl, rfl, rfl, rfl, hlt32, rfl, rfl⟩
  have hcall63 : allKernelEnv 63 = some spec_63 := rfl
  have hTr : WasmTriple allKernelEnv
      (fun st => st = ⟨initLocals [idx], g, m, []⟩)
      [.i32Const 0, .localGet 0, .localGet 0, .i32Const 1, .i32Add,
       .i32Const 0, .i32Const 891293696, .i32Const 256, .call 63]
      (FuncPost (fun st' =>
        st'.stack = [g 3] ∧ st'.globals = setAt g 3 (g 3 + 1) ∧
        Modifies (ExprAllocModRegion (g 3)) (fun i => i = 3)
          ⟨initLocals [idx], g, m, []⟩ st' ∧
        (∀ x : UInt32, (0x35201800 ≤ x.toNat ∧ x.toNat < 0x35202000) → st'.mem.read8 x = m.read8 x) ∧
        st'.mem.read32 (exprAddr (g 3)) = 0 ∧
        st'.mem.read32 (exprAddr (g 3) + 4) = idx ∧
        st'.mem.read32 (exprAddr (g 3) + 8) = 0 ∧
        st'.mem.read32 (exprAddr (g 3) + 12) = 0 ∧
        st'.mem.read32 (exprAddr (g 3) + 16) = 0 ∧
        (st'.mem.read32 (exprAddr (g 3) + 24)).toNat = (VExpr.bvar idx.toNat).looseBVarRange ∧
        FmaxBitInv st'.mem (g 3) ∧
        ((st'.mem.read32 (exprAddr (g 3) + 28) &&& 1) != 0) = (VExpr.bvar idx.toNat).containsFVar ∧
        exprHasLpBit st'.mem (g 3) = (VExpr.bvar idx.toNat).hasLevelParam ∧
        (∀ e : UInt32, e.toNat < exprMaxEntries → e ≠ g 3 → exprHasLpBit st'.mem e = exprHasLpBit m e))) := by
    rintro _ rfl; unfold FuncPost; wasm_vcg
    wasm_call hcall63 decode_spec_63
      (expr_mk_unary_cached_miss_triple A 0 idx (idx + 1) 0 891293696 256
        hspec hReady hPers hMask hEmpty hNoRehash (Or.inl rfl) rfl hL1Miss)
    · simp [initLocals]
    · intro st1 ⟨hstk1, hg1, hmod1, hSortAgree1, _, ht1, ha1, hb1, hc1, hd1, hlbr1, hf1, hfv1, hlp1, hlpO1⟩
      refine ⟨[g 3], by rw [hstk1]; rfl, ?_⟩
      rw [hg1]; wasm_vcg
      refine ⟨rfl, ⟨hmod1.1, hmod1.2.1, fun i hi => by rw [← hg1]; exact hmod1.2.2 i hi⟩,
              fun x hx => hSortAgree1 x hx (by intro ⟨_, hEq, _⟩; simp only [UInt32.toNat_ofNat] at hEq; omega),
              ht1, ha1, hb1, hc1, hd1, hlbr1, hf1, hfv1, hlp1, hlpO1⟩
  have ⟨st', hstk, hg, hm, hst0, hg0, hmod, hSortAgree, ht, ha', hb', hc', hd', hlbr, hfmax, hfv, hlp, hlpO⟩ :=
    byteExecRaw_partial_of_triple decode_spec_64 hTr rfl hExec
  rw [hst0] at hstk; cases hstk; rw [hg0] at hg; subst hg; subst hm
  have hidAddr := exprAddr_toNat (g 3) hidLt
  have hpreId : memAgreeOn m st'.mem 0x2C (exprAddr (g 3)).toNat :=
    memAgreeOn_of_modifies hmod (fun x hx1 hx2 hW => by
      simp only [ExprAllocModRegion] at hW; unfold exprMaxEntries at hidLt; omega)
  have hSortL1Agree : memAgreeOn m st'.mem 0x35201800 0x35202000 :=
    fun a ha1 ha2 => (hSortAgree a ⟨ha1, ha2⟩).symm
  have hSortL1 : ∀ lvl : UInt32, lvl.toNat < 256 → A.lvlValid lvl →
      let caddr := sortL1Addr lvl
      let cep := st'.mem.read32 caddr
      let res' := st'.mem.read32 (caddr + 4)
      (cep == 1 || cep == (g 14 <<< 1)) = true →
      (A.exprValid res' ∨ res' = g 3) ∧
      (if res' = g 3 then VExpr.bvar idx.toNat else A.denoteExpr res') = .sort (A.denoteLevel lvl) := by
    intro lvl hl hlv
    have ha := sortL1Addr_toNat lvl hl
    have h0 : st'.mem.read32 (sortL1Addr lvl) = m.read32 (sortL1Addr lvl) :=
      (read32_eq_of_memAgreeOn hSortL1Agree (by omega) (by omega) (by omega)).symm
    have h4 : st'.mem.read32 (sortL1Addr lvl + 4) = m.read32 (sortL1Addr lvl + 4) := by
      have hsum : (sortL1Addr lvl + 4).toNat = 0x35201800 + lvl.toNat * 8 + 4 := by
        rw [UInt32.toNat_add, ha]; have : (4 : UInt32).toNat = 4 := rfl; omega
      exact (read32_eq_of_memAgreeOn hSortL1Agree (by omega) (by omega) (by omega)).symm
    dsimp only; rw [h0, h4]; intro hlive
    obtain ⟨hv, hd⟩ := A.sort_l1_sound lvl hl hlv hlive
    have hne : m.read32 (sortL1Addr lvl + 4) ≠ g 3 := fun heq => by
      have := hReady.hfresh _ hv; rw [heq] at this; omega
    exact ⟨Or.inl hv, by simp [hne, hd]⟩
  have hmodAlloc : Modifies (ExprAllocModRegion (g 3)) (fun i => i = 3)
      ⟨fun _ => 0, g, m, []⟩ ⟨fun _ => 0, setAt g 3 (g 3 + 1), st'.mem, []⟩ :=
    ⟨hmod.1, hmod.2.1, fun i hi => by rw [← hg0]; exact hmod.2.2 i hi⟩
  let A' : ArenaValid st'.mem (setAt g 3 (g 3 + 1)) envV lctx :=
    ArenaValid.extendExpr A rfl hReady.hidNe0 hidLt hReady.hfresh hspec hmodAlloc
      (fun e he n ls hd => by
        rcases hReady.hconstList e he n ls hd with h0 | ⟨hlo, hhi⟩
        · exact Or.inl (by rw [h0]; rfl)
        · exact Or.inr (readU32ListFrom_eq_of_memAgreeOn hpreId 0 _ hlo hhi (by unfold exprMaxEntries at hidLt; omega)).symm)
      (fun slot hs hne => by
        rcases hReady.hdeclList slot hs hne with h0 | ⟨hlo, hhi⟩
        · exact Or.inl h0
        · exact Or.inr (readU32ListFrom_eq_of_memAgreeOn hpreId 0 _ hlo hhi (by unfold exprMaxEntries at hidLt; omega)).symm)
      hSortL1 hReady.hInferFresh ht ha' hb' hc' hd' rfl rfl hlbr hfv hlp
      (fun e he => hlpO e (A.expr_valid_lt e he) (fun heq => by have := hReady.hfresh e he; rw [heq] at this; omega))
  refine ⟨rfl, rfl, A', Or.inr rfl, by simp [A', ArenaValid.extendExpr], ?_, ?_, rfl, rfl⟩
  · intro e he
    have hne : e ≠ g 3 := fun heq => by have := hReady.hfresh e he; rw [heq] at this; omega
    exact ⟨Or.inl he, by simp [A', ArenaValid.extendExpr, hne]⟩
  · intro e he
    rcases he with he | rfl
    · have hlt := hReady.hfresh e he
      have hea := exprAddr_toNat e (Nat.lt_trans hlt hidLt)
      have h28 : (exprAddr e + 28).toNat = 0x06800000 + e.toNat * 32 + 28 := by
        rw [UInt32.toNat_add, hea]; have : (28 : UInt32).toNat = 28 := rfl; unfold exprMaxEntries at hidLt; omega
      have hr28 : st'.mem.read32 (exprAddr e + 28) = m.read32 (exprAddr e + 28) :=
        (read32_eq_of_memAgreeOn hpreId (by omega) (by omega) (by unfold exprMaxEntries at hidLt; omega)).symm
      unfold FmaxBitInv; rw [hr28]; exact hReady.hfmaxAll e he
    · exact hfmax

set_option maxRecDepth 8192 in
/-- **Flagship A0 Theorem (`$expr_mk_sort` MISS/ALLOC)**: Real compiled `spec_66` bytecode over `ByteMem`
    on a cache miss reads `level_has_param` at `0x37400000 + lvl`, allocates a new `Sort lvl` node at `g 3`,
    populates the L1 Sort cache at `0x35201800 + lvl * 8` (preserving `sort_l1_sound`!),
    extends `ArenaValid`, and returns `res = g 3` denoting `.sort (A.denoteLevel lvl)`. -/
theorem expr_mk_sort_miss_sound {m g envV lctx} (A : ArenaValid m g envV lctx)
    (lvl res : UInt32) (fuel : Nat) (g' : Nat → UInt32) (m' : ByteMem)
    (hlV : A.lvlValid lvl)
    (hlp01 : (m.read8 (0x37400000 + lvl)).toNat ≤ 1)
    (hReady : ExprAllocReady A)
    (hPers : g 13 = 2147483647)
    (hMask : (g 19).toNat ≤ 67108863)
    (hEmpty : m.read32 (((exprHtSlotIdx (unaryHash 2 lvl) (g 19)) <<< 2) + 0x44000000) = 0)
    (hNoRehash : (g 19).toNat = 67108863 ∨ (g 3 + 1).toNat < (g 19 - (g 19 >>> 2)).toNat)
    (hL1Miss : lvl < 256 →
      let caddr := sortL1Addr lvl
      m.read32 caddr ≠ 1 ∧ m.read32 caddr ≠ (g 14 <<< 1))
    (hExec : byteExecRaw allKernelEnv fuel spec_66.rawBytes [lvl] g m = some ([res], g', m')) :
    res = g 3 ∧ g' = setAt g 3 (g 3 + 1) ∧
    ∃ A' : ArenaValid m' g' envV lctx,
      A'.exprValid res ∧ A'.denoteExpr res = .sort (A.denoteLevel lvl) ∧
      (∀ e, A.exprValid e → A'.exprValid e ∧ A'.denoteExpr e = A.denoteExpr e) ∧
      (∀ e, A'.exprValid e → FmaxBitInv m' e) ∧
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel := by
  have hmem := A.mem_size
  have hidLt := hReady.hidLt
  have hlLt := Nat.lt_of_lt_of_le (A.lvl_valid_lt lvl hlV) A.lvl_cnt_bound
  have hLpByte := A.lvl_has_param lvl hlV
  have hByteComm : lvl + (926941184 : UInt32) = (0x37400000 : UInt32) + lvl :=
    UInt32.add_comm lvl 926941184
  let lpByte : UInt32 := (m.read8 (lvl + 926941184)).toUInt32
  have hLpNat : lpByte.toNat ≤ 1 := by
    have : lpByte.toNat = (m.read8 (lvl + 926941184)).toNat := UInt8.toNat_toUInt32 _
    rw [this, hByteComm]; exact hlp01
  have hFlp : (((lpByte <<< 1) >>> 1) &&& 1 != 0) = (A.denoteLevel lvl).hasParam := by
    have hsh : ((lpByte <<< 1) >>> 1) = lpByte := by
      apply u32_eq_of_toNat
      rw [UInt32.toNat_shiftRight, UInt32.toNat_shiftLeft]
      have h1 : (1 : UInt32).toNat % 32 = 1 := by decide
      rw [h1, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
      simp only [Nat.pow_one]; rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [hsh]
    have hEq01 : (lpByte &&& 1 != 0) = (m.read8 (0x37400000 + lvl) != 0) := by
      have hNat : lpByte.toNat = (m.read8 (0x37400000 + lvl)).toNat := by
        rw [← hByteComm]; exact UInt8.toNat_toUInt32 _
      have hAnd : (lpByte &&& 1).toNat = lpByte.toNat := by
        rw [UInt32.toNat_and]; have : (1 : UInt32).toNat = 1 := rfl; rw [this]
        have h01 : lpByte.toNat = 0 ∨ lpByte.toNat = 1 := by omega
        rcases h01 with hz | ho
        · simp [hz]
        · simp [ho]
      cases hc1 : (lpByte &&& 1 != 0) <;> cases hc2 : (m.read8 (0x37400000 + lvl) != 0)
      · rfl
      · exfalso
        have h1eq : lpByte &&& 1 = 0 := by
          have := hc1; simp only [bne_eq_false_iff_eq] at this; exact this
        have h2ne : m.read8 (0x37400000 + lvl) ≠ 0 := by
          have := hc2; simp only [bne_iff_ne] at this; exact this
        have h1' : (lpByte &&& 1).toNat = 0 := by rw [h1eq]; rfl
        have h2' : (m.read8 (0x37400000 + lvl)).toNat ≠ 0 := fun hz =>
          h2ne (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hz))
        omega
      · exfalso
        have h1ne : lpByte &&& 1 ≠ 0 := by
          have := hc1; simp only [bne_iff_ne] at this; exact this
        have h2eq : m.read8 (0x37400000 + lvl) = 0 := by
          have := hc2; simp only [bne_eq_false_iff_eq] at this; exact this
        have h2' : (m.read8 (0x37400000 + lvl)).toNat = 0 := by rw [h2eq]; rfl
        exact h1ne (u32_eq_of_toNat (by rw [hAnd, hNat, h2']; rfl))
      · rfl
    rw [hEq01]; exact hLpByte
  have hspec : ValidNewExpr A 2 lvl 0 0 0 0 (lpByte <<< 1) (.sort (A.denoteLevel lvl)) :=
    Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, hlV, hFlp, rfl⟩))
  have hcall63 : allKernelEnv 63 = some spec_63 := rfl
  have hLpBnd : lvl.toNat + (926941184 : UInt32).toNat < 2 ^ 32 ∧
      lvl.toNat + (926941184 : UInt32).toNat + 1 ≤ m.sizeBytes := by
    have : (926941184 : UInt32).toNat = 0x37400000 := rfl
    unfold Kernel.levelMaxEntries at hlLt; unfold Kernel.memSizeBytes at hmem; omega
  have hTr : WasmTriple allKernelEnv
      (fun st => st = ⟨initLocals [lvl], g, m, []⟩)
      [.i32Const 2, .localGet 0, .i32Const 0,
       .localGet 0, .i32Load8U 0 926941184, .i32Const 1, .i32Shl,
       .i32Const 891295744, .i32Const 256, .call 63]
      (FuncPost (fun st' =>
        st'.stack = [g 3] ∧ st'.globals = setAt g 3 (g 3 + 1) ∧
        Modifies (ExprAllocModRegion (g 3)) (fun i => i = 3)
          ⟨initLocals [lvl], g, m, []⟩ st' ∧
        (∀ x : UInt32, (0x35201800 ≤ x.toNat ∧ x.toNat < 0x35202000) →
          (¬ (lvl < 256 ∧ (sortL1Addr lvl).toNat ≤ x.toNat ∧ x.toNat < (sortL1Addr lvl).toNat + 8)) →
          st'.mem.read8 x = m.read8 x) ∧
        (lvl < 256 → st'.mem.read32 (sortL1Addr lvl) = 1 ∧ st'.mem.read32 (sortL1Addr lvl + 4) = g 3) ∧
        st'.mem.read32 (exprAddr (g 3)) = 2 ∧
        st'.mem.read32 (exprAddr (g 3) + 4) = lvl ∧
        st'.mem.read32 (exprAddr (g 3) + 8) = 0 ∧
        st'.mem.read32 (exprAddr (g 3) + 12) = 0 ∧
        st'.mem.read32 (exprAddr (g 3) + 16) = 0 ∧
        (st'.mem.read32 (exprAddr (g 3) + 24)).toNat = (VExpr.sort (A.denoteLevel lvl)).looseBVarRange ∧
        FmaxBitInv st'.mem (g 3) ∧
        ((st'.mem.read32 (exprAddr (g 3) + 28) &&& 1) != 0) = (VExpr.sort (A.denoteLevel lvl)).containsFVar ∧
        exprHasLpBit st'.mem (g 3) = (VExpr.sort (A.denoteLevel lvl)).hasLevelParam ∧
        (∀ e : UInt32, e.toNat < exprMaxEntries → e ≠ g 3 → exprHasLpBit st'.mem e = exprHasLpBit m e))) := by
    rintro _ rfl; unfold FuncPost; wasm_vcg
    · exact hLpBnd.1
    · exact hLpBnd.2
    · wasm_call hcall63 decode_spec_63
        (expr_mk_unary_cached_miss_triple A 2 lvl 0 (lpByte <<< 1) 891295744 256
          hspec hReady hPers hMask hEmpty hNoRehash (Or.inr rfl) rfl
          (fun hlt => by simpa [sortL1Addr] using hL1Miss hlt))
      · simp [initLocals, lpByte, show (1 : UInt32) &&& 31 = 1 by decide]
      · intro st1 ⟨hstk1, hg1, hmod1, hSortAgree1, hL1Wr, ht1, ha1, hb1, hc1, hd1, hlbr1, hf1, hfv1, hlp1, hlpO1⟩
        refine ⟨[g 3], by rw [hstk1]; rfl, ?_⟩
        rw [hg1]; wasm_vcg
        refine ⟨rfl, ⟨hmod1.1, hmod1.2.1, fun i hi => by rw [← hg1]; exact hmod1.2.2 i hi⟩,
                fun x hx hnot => hSortAgree1 x hx (fun ⟨hlt, _, h1, h2⟩ => hnot ⟨hlt, h1, h2⟩),
                fun hlt => by simpa [sortL1Addr] using hL1Wr hlt,
                ht1, ha1, hb1, hc1, hd1, hlbr1, hf1, hfv1, hlp1, hlpO1⟩
  have ⟨st', hstk, hg, hm, hst0, hg0, hmod, hSortAgree, hL1Wr, ht, ha', hb', hc', hd', hlbr, hfmax, hfv, hlp, hlpO⟩ :=
    byteExecRaw_partial_of_triple decode_spec_66 hTr rfl hExec
  rw [hst0] at hstk; cases hstk; rw [hg0] at hg; subst hg; subst hm
  have hidAddr := exprAddr_toNat (g 3) hidLt
  have hpreId : memAgreeOn m st'.mem 0x2C (exprAddr (g 3)).toNat :=
    memAgreeOn_of_modifies hmod (fun x hx1 hx2 hW => by
      simp only [ExprAllocModRegion] at hW; unfold exprMaxEntries at hidLt; omega)
  have hSortL1 : ∀ lvl' : UInt32, lvl'.toNat < 256 → A.lvlValid lvl' →
      let caddr := sortL1Addr lvl'
      let cep := st'.mem.read32 caddr
      let res' := st'.mem.read32 (caddr + 4)
      (cep == 1 || cep == (g 14 <<< 1)) = true →
      (A.exprValid res' ∨ res' = g 3) ∧
      (if res' = g 3 then VExpr.sort (A.denoteLevel lvl) else A.denoteExpr res') = .sort (A.denoteLevel lvl') := by
    intro lvl' hl' hlv'
    by_cases hEq : lvl' = lvl
    · subst hEq
      have hlt256 : lvl' < 256 := by rw [UInt32.lt_iff_toNat_lt]; simpa using hl'
      obtain ⟨hwr0, hwr4⟩ := hL1Wr hlt256
      dsimp only; rw [hwr0, hwr4]; intro _
      exact ⟨Or.inr rfl, by simp⟩
    · have ha' := sortL1Addr_toNat lvl' hl'
      have hAgreeSlot : memAgreeOn m st'.mem (0x35201800 + lvl'.toNat * 8) (0x35201800 + lvl'.toNat * 8 + 8) := by
        intro a ha1 ha2
        symm; apply hSortAgree a ⟨by omega, by omega⟩
        rintro ⟨hlt256, h1, h2⟩
        have hl256 : lvl.toNat < 256 := by rw [UInt32.lt_iff_toNat_lt] at hlt256; simpa using hlt256
        have ha := sortL1Addr_toNat lvl hl256
        rw [ha] at h1 h2
        have : lvl'.toNat = lvl.toNat := by omega
        exact hEq (u32_eq_of_toNat this)
      have h0 : st'.mem.read32 (sortL1Addr lvl') = m.read32 (sortL1Addr lvl') :=
        (read32_eq_of_memAgreeOn hAgreeSlot (by omega) (by omega) (by omega)).symm
      have h4 : st'.mem.read32 (sortL1Addr lvl' + 4) = m.read32 (sortL1Addr lvl' + 4) := by
        have hsum : (sortL1Addr lvl' + 4).toNat = 0x35201800 + lvl'.toNat * 8 + 4 := by
          rw [UInt32.toNat_add, ha']; have : (4 : UInt32).toNat = 4 := rfl; omega
        exact (read32_eq_of_memAgreeOn hAgreeSlot (by omega) (by omega) (by omega)).symm
      dsimp only; rw [h0, h4]; intro hlive
      obtain ⟨hv, hd⟩ := A.sort_l1_sound lvl' hl' hlv' hlive
      have hne : m.read32 (sortL1Addr lvl' + 4) ≠ g 3 := fun heq => by
        have := hReady.hfresh _ hv; rw [heq] at this; omega
      exact ⟨Or.inl hv, by simp [hne, hd]⟩
  have hmodAlloc : Modifies (ExprAllocModRegion (g 3)) (fun i => i = 3)
      ⟨fun _ => 0, g, m, []⟩ ⟨fun _ => 0, setAt g 3 (g 3 + 1), st'.mem, []⟩ :=
    ⟨hmod.1, hmod.2.1, fun i hi => by rw [← hg0]; exact hmod.2.2 i hi⟩
  let A' : ArenaValid st'.mem (setAt g 3 (g 3 + 1)) envV lctx :=
    ArenaValid.extendExpr A rfl hReady.hidNe0 hidLt hReady.hfresh hspec hmodAlloc
      (fun e he n ls hd => by
        rcases hReady.hconstList e he n ls hd with h0 | ⟨hlo, hhi⟩
        · exact Or.inl (by rw [h0]; rfl)
        · exact Or.inr (readU32ListFrom_eq_of_memAgreeOn hpreId 0 _ hlo hhi (by unfold exprMaxEntries at hidLt; omega)).symm)
      (fun slot hs hne => by
        rcases hReady.hdeclList slot hs hne with h0 | ⟨hlo, hhi⟩
        · exact Or.inl h0
        · exact Or.inr (readU32ListFrom_eq_of_memAgreeOn hpreId 0 _ hlo hhi (by unfold exprMaxEntries at hidLt; omega)).symm)
      hSortL1 hReady.hInferFresh ht ha' hb' hc' hd' rfl rfl hlbr hfv hlp
      (fun e he => hlpO e (A.expr_valid_lt e he) (fun heq => by have := hReady.hfresh e he; rw [heq] at this; omega))
  refine ⟨rfl, rfl, A', Or.inr rfl, by simp [A', ArenaValid.extendExpr], ?_, ?_, rfl, rfl⟩
  · intro e he
    have hne : e ≠ g 3 := fun heq => by have := hReady.hfresh e he; rw [heq] at this; omega
    exact ⟨Or.inl he, by simp [A', ArenaValid.extendExpr, hne]⟩
  · intro e he
    rcases he with he | rfl
    · have hlt := hReady.hfresh e he
      have hea := exprAddr_toNat e (Nat.lt_trans hlt hidLt)
      have h28 : (exprAddr e + 28).toNat = 0x06800000 + e.toNat * 32 + 28 := by
        rw [UInt32.toNat_add, hea]; have : (28 : UInt32).toNat = 28 := rfl; unfold exprMaxEntries at hidLt; omega
      have hr28 : st'.mem.read32 (exprAddr e + 28) = m.read32 (exprAddr e + 28) :=
        (read32_eq_of_memAgreeOn hpreId (by omega) (by omega) (by unfold exprMaxEntries at hidLt; omega)).symm
      unfold FmaxBitInv; rw [hr28]; exact hReady.hfmaxAll e he
    · exact hfmax

set_option maxRecDepth 8192 in
/-- Shared Hoare triple for 4-arg constructors (`$expr_mk_lam`, `$expr_mk_forall`, `$expr_mk_let`) on a miss. -/
private theorem expr_mk_quad_miss_triple {m g envV lctx} (A : ArenaValid m g envV lctx)
    (seed tag a b c d : UInt32) {newExpr : VExpr}
    (hspec : ValidNewExpr A tag a b c d 0 0 newExpr)
    (hReady : ExprAllocReady A)
    (hPers : g 13 = 2147483647)
    (hMask : (g 19).toNat ≤ 67108863)
    (hEmpty : m.read32 (((exprHtSlotIdx (quadHash seed a b c d) (g 19)) <<< 2) + 0x44000000) = 0)
    (hNoRehash : (g 19).toNat = 67108863 ∨ (g 3 + 1).toNat < (g 19 - (g 19 >>> 2)).toNat) :
    let id := g 3
    WasmTriple allKernelEnv
      (fun st => st = ⟨initLocals [a, b, c, d], g, m, []⟩)
      [.i32Const seed, .localGet 0, .call 20, .localSet 4,
       .localGet 4, .localGet 1, .call 20, .localSet 4,
       .localGet 4, .localGet 2, .call 20, .localSet 4,
       .localGet 4, .localGet 3, .call 20, .localSet 4,
       .i32Const tag, .localGet 0, .localGet 1, .localGet 2, .localGet 3,
       .localGet 4, .i32Const 0, .i32Const 0, .call 55]
      (FuncPost (fun st' =>
        st'.stack = [id] ∧ st'.globals = setAt g 3 (id + 1) ∧
        Modifies (ExprInternModRegion id) (fun i => i = 3)
          ⟨initLocals [a, b, c, d], g, m, []⟩ st' ∧
        st'.mem.read32 (exprAddr id) = tag ∧
        st'.mem.read32 (exprAddr id + 4) = a ∧
        st'.mem.read32 (exprAddr id + 8) = b ∧
        st'.mem.read32 (exprAddr id + 12) = c ∧
        st'.mem.read32 (exprAddr id + 16) = d ∧
        (st'.mem.read32 (exprAddr id + 24)).toNat = newExpr.looseBVarRange ∧
        FmaxBitInv st'.mem id ∧
        ((st'.mem.read32 (exprAddr id + 28) &&& 1) != 0) = newExpr.containsFVar ∧
        exprHasLpBit st'.mem id = newExpr.hasLevelParam ∧
        (∀ e : UInt32, e.toNat < exprMaxEntries → e ≠ id → exprHasLpBit st'.mem e = exprHasLpBit m e))) := by
  have hcall20 : allKernelEnv 20 = some spec_20 := rfl
  have hcall55 : allKernelEnv 55 = some spec_55 := rfl
  dsimp only; rintro _ rfl; unfold FuncPost; wasm_vcg
  wasm_call hcall20 decode_spec_20 (hash_mix_triple allKernelEnv seed a g m)
  · simp [initLocals]
  · intro st1 ⟨hstk1, hg1, hm1⟩
    refine ⟨[hashMixVal seed a], by rw [hstk1]; rfl, ?_⟩
    rw [hg1, hm1]; wasm_vcg
    wasm_call hcall20 decode_spec_20 (hash_mix_triple allKernelEnv (hashMixVal seed a) b g m)
    · simp [setAt, initLocals]
    · intro st2 ⟨hstk2, hg2, hm2⟩
      refine ⟨[hashMixVal (hashMixVal seed a) b], by rw [hstk2]; rfl, ?_⟩
      rw [hg2, hm2]; wasm_vcg
      wasm_call hcall20 decode_spec_20 (hash_mix_triple allKernelEnv (hashMixVal (hashMixVal seed a) b) c g m)
      · simp [setAt, initLocals]
      · intro st3 ⟨hstk3, hg3, hm3⟩
        refine ⟨[hashMixVal (hashMixVal (hashMixVal seed a) b) c], by rw [hstk3]; rfl, ?_⟩
        rw [hg3, hm3]; wasm_vcg
        wasm_call hcall20 decode_spec_20 (hash_mix_triple allKernelEnv (hashMixVal (hashMixVal (hashMixVal seed a) b) c) d g m)
        · simp [setAt, initLocals]
        · intro st4 ⟨hstk4, hg4, hm4⟩
          refine ⟨[quadHash seed a b c d], by rw [hstk4]; rfl, ?_⟩
          rw [hg4, hm4]; wasm_vcg
          wasm_call hcall55 decode_spec_55
            (expr_intern_miss_triple A tag a b c d (quadHash seed a b c d) 0 0 hspec hReady hPers hMask hEmpty hNoRehash)
          · simp [setAt, initLocals]
          · intro st5 ⟨hstk5, hg5, hmod5, ht5, ha5, hb5, hc5, hd5, hlbr5, hf5, hfv5, hlp5, hlpO5⟩
            refine ⟨[g 3], by rw [hstk5]; rfl, ?_⟩
            rw [hg5]; wasm_vcg
            exact ⟨rfl, ⟨hmod5.1, hmod5.2.1, fun i hi => by rw [← hg5]; exact hmod5.2.2 i hi⟩,
                   ht5, ha5, hb5, hc5, hd5, hlbr5, hf5, hfv5, hlp5, hlpO5⟩

/-- **Flagship A0 Theorem (`$expr_mk_lam` MISS/ALLOC)**: Real compiled `spec_72` bytecode over `ByteMem`
    allocates a `Lam` node at `g 3`, extends `ArenaValid`, and denotes `.lam name (A.denoteExpr ty) (A.denoteExpr body) bi`. -/
theorem expr_mk_lam_miss_sound {m g envV lctx} (A : ArenaValid m g envV lctx)
    (name ty body bi res : UInt32) (fuel : Nat) (g' : Nat → UInt32) (m' : ByteMem)
    (htyV : A.exprValid ty) (hbodyV : A.exprValid body)
    (hReady : ExprAllocReady A) (hPers : g 13 = 2147483647) (hMask : (g 19).toNat ≤ 67108863)
    (hEmpty : m.read32 (((exprHtSlotIdx (quadHash 261 name ty body bi) (g 19)) <<< 2) + 0x44000000) = 0)
    (hNoRehash : (g 19).toNat = 67108863 ∨ (g 3 + 1).toNat < (g 19 - (g 19 >>> 2)).toNat)
    (hExec : byteExecRaw allKernelEnv fuel spec_72.rawBytes [name, ty, body, bi] g m = some ([res], g', m')) :
    res = g 3 ∧ g' = setAt g 3 (g 3 + 1) ∧
    ∃ A' : ArenaValid m' g' envV lctx,
      A'.exprValid res ∧ A'.denoteExpr res = .lam name (A.denoteExpr ty) (A.denoteExpr body) bi ∧
      (∀ e, A.exprValid e → A'.exprValid e ∧ A'.denoteExpr e = A.denoteExpr e) ∧
      (∀ e, A'.exprValid e → FmaxBitInv m' e) ∧
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel := by
  have hspec : ValidNewExpr A 5 name ty body bi 0 0 (.lam name (A.denoteExpr ty) (A.denoteExpr body) bi) :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, htyV, hbodyV, rfl⟩))))
  have ⟨st', hstk, hg, hm, hst0, hg0, hmod, ht, ha', hb', hc', hd', hlbr, hfmax, hfv, hlp, hlpO⟩ :=
    byteExecRaw_partial_of_triple decode_spec_72
      (expr_mk_quad_miss_triple A 261 5 name ty body bi hspec hReady hPers hMask hEmpty hNoRehash) rfl hExec
  rw [hst0] at hstk; cases hstk; rw [hg0] at hg; subst hg; subst hm
  have hmod' : Modifies (ExprInternModRegion (g 3)) (fun i => i = 3)
      ⟨fun _ => 0, g, m, []⟩ ⟨fun _ => 0, setAt g 3 (g 3 + 1), st'.mem, []⟩ :=
    ⟨hmod.1, hmod.2.1, fun i hi => by rw [← hg0]; exact hmod.2.2 i hi⟩
  exact ⟨rfl, rfl, ArenaValid.of_intern_miss A hspec hReady hmod' ht ha' hb' hc' hd' hlbr hfmax hfv hlp hlpO⟩

/-- **Flagship A0 Theorem (`$expr_mk_forall` MISS/ALLOC)**: Real compiled `spec_73` bytecode over `ByteMem`
    allocates a `ForallE` node at `g 3`, extends `ArenaValid`, and denotes `.forallE name (A.denoteExpr ty) (A.denoteExpr body) bi`. -/
theorem expr_mk_forall_miss_sound {m g envV lctx} (A : ArenaValid m g envV lctx)
    (name ty body bi res : UInt32) (fuel : Nat) (g' : Nat → UInt32) (m' : ByteMem)
    (htyV : A.exprValid ty) (hbodyV : A.exprValid body)
    (hReady : ExprAllocReady A) (hPers : g 13 = 2147483647) (hMask : (g 19).toNat ≤ 67108863)
    (hEmpty : m.read32 (((exprHtSlotIdx (quadHash 262 name ty body bi) (g 19)) <<< 2) + 0x44000000) = 0)
    (hNoRehash : (g 19).toNat = 67108863 ∨ (g 3 + 1).toNat < (g 19 - (g 19 >>> 2)).toNat)
    (hExec : byteExecRaw allKernelEnv fuel spec_73.rawBytes [name, ty, body, bi] g m = some ([res], g', m')) :
    res = g 3 ∧ g' = setAt g 3 (g 3 + 1) ∧
    ∃ A' : ArenaValid m' g' envV lctx,
      A'.exprValid res ∧ A'.denoteExpr res = .forallE name (A.denoteExpr ty) (A.denoteExpr body) bi ∧
      (∀ e, A.exprValid e → A'.exprValid e ∧ A'.denoteExpr e = A.denoteExpr e) ∧
      (∀ e, A'.exprValid e → FmaxBitInv m' e) ∧
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel := by
  have hspec : ValidNewExpr A 6 name ty body bi 0 0 (.forallE name (A.denoteExpr ty) (A.denoteExpr body) bi) :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, htyV, hbodyV, rfl⟩)))))
  have ⟨st', hstk, hg, hm, hst0, hg0, hmod, ht, ha', hb', hc', hd', hlbr, hfmax, hfv, hlp, hlpO⟩ :=
    byteExecRaw_partial_of_triple decode_spec_73
      (expr_mk_quad_miss_triple A 262 6 name ty body bi hspec hReady hPers hMask hEmpty hNoRehash) rfl hExec
  rw [hst0] at hstk; cases hstk; rw [hg0] at hg; subst hg; subst hm
  have hmod' : Modifies (ExprInternModRegion (g 3)) (fun i => i = 3)
      ⟨fun _ => 0, g, m, []⟩ ⟨fun _ => 0, setAt g 3 (g 3 + 1), st'.mem, []⟩ :=
    ⟨hmod.1, hmod.2.1, fun i hi => by rw [← hg0]; exact hmod.2.2 i hi⟩
  exact ⟨rfl, rfl, ArenaValid.of_intern_miss A hspec hReady hmod' ht ha' hb' hc' hd' hlbr hfmax hfv hlp hlpO⟩

/-- **Flagship A0 Theorem (`$expr_mk_let` MISS/ALLOC)**: Real compiled `spec_74` bytecode over `ByteMem`
    allocates a `LetE` node at `g 3`, extends `ArenaValid`, and denotes `.letE name (A.denoteExpr ty) (A.denoteExpr val) (A.denoteExpr body)`. -/
theorem expr_mk_let_miss_sound {m g envV lctx} (A : ArenaValid m g envV lctx)
    (name ty val body res : UInt32) (fuel : Nat) (g' : Nat → UInt32) (m' : ByteMem)
    (htyV : A.exprValid ty) (hvalV : A.exprValid val) (hbodyV : A.exprValid body)
    (hReady : ExprAllocReady A) (hPers : g 13 = 2147483647) (hMask : (g 19).toNat ≤ 67108863)
    (hEmpty : m.read32 (((exprHtSlotIdx (quadHash 263 name ty val body) (g 19)) <<< 2) + 0x44000000) = 0)
    (hNoRehash : (g 19).toNat = 67108863 ∨ (g 3 + 1).toNat < (g 19 - (g 19 >>> 2)).toNat)
    (hExec : byteExecRaw allKernelEnv fuel spec_74.rawBytes [name, ty, val, body] g m = some ([res], g', m')) :
    res = g 3 ∧ g' = setAt g 3 (g 3 + 1) ∧
    ∃ A' : ArenaValid m' g' envV lctx,
      A'.exprValid res ∧ A'.denoteExpr res = .letE name (A.denoteExpr ty) (A.denoteExpr val) (A.denoteExpr body) ∧
      (∀ e, A.exprValid e → A'.exprValid e ∧ A'.denoteExpr e = A.denoteExpr e) ∧
      (∀ e, A'.exprValid e → FmaxBitInv m' e) ∧
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel := by
  have hspec : ValidNewExpr A 7 name ty val body 0 0 (.letE name (A.denoteExpr ty) (A.denoteExpr val) (A.denoteExpr body)) :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, htyV, hvalV, hbodyV, rfl⟩))))))
  have ⟨st', hstk, hg, hm, hst0, hg0, hmod, ht, ha', hb', hc', hd', hlbr, hfmax, hfv, hlp, hlpO⟩ :=
    byteExecRaw_partial_of_triple decode_spec_74
      (expr_mk_quad_miss_triple A 263 7 name ty val body hspec hReady hPers hMask hEmpty hNoRehash) rfl hExec
  rw [hst0] at hstk; cases hstk; rw [hg0] at hg; subst hg; subst hm
  have hmod' : Modifies (ExprInternModRegion (g 3)) (fun i => i = 3)
      ⟨fun _ => 0, g, m, []⟩ ⟨fun _ => 0, setAt g 3 (g 3 + 1), st'.mem, []⟩ :=
    ⟨hmod.1, hmod.2.1, fun i hi => by rw [← hg0]; exact hmod.2.2 i hi⟩
  exact ⟨rfl, rfl, ArenaValid.of_intern_miss A hspec hReady hmod' ht ha' hb' hc' hd' hlbr hfmax hfv hlp hlpO⟩

set_option maxRecDepth 8192 in
/-- **Flagship A0 Theorem (`$expr_mk_proj` MISS/ALLOC)**: Real compiled `spec_78` bytecode over `ByteMem`
    allocates a `Proj` node at `g 3`, extends `ArenaValid`, and denotes `.proj sName idx.toNat (A.denoteExpr struct)`. -/
theorem expr_mk_proj_miss_sound {m g envV lctx} (A : ArenaValid m g envV lctx)
    (sName idx struct res : UInt32) (fuel : Nat) (g' : Nat → UInt32) (m' : ByteMem)
    (hsV : A.exprValid struct)
    (hReady : ExprAllocReady A) (hPers : g 13 = 2147483647) (hMask : (g 19).toNat ≤ 67108863)
    (hEmpty : m.read32 (((exprHtSlotIdx (projHash sName idx struct) (g 19)) <<< 2) + 0x44000000) = 0)
    (hNoRehash : (g 19).toNat = 67108863 ∨ (g 3 + 1).toNat < (g 19 - (g 19 >>> 2)).toNat)
    (hExec : byteExecRaw allKernelEnv fuel spec_78.rawBytes [sName, idx, struct] g m = some ([res], g', m')) :
    res = g 3 ∧ g' = setAt g 3 (g 3 + 1) ∧
    ∃ A' : ArenaValid m' g' envV lctx,
      A'.exprValid res ∧ A'.denoteExpr res = .proj sName idx (A.denoteExpr struct) ∧
      (∀ e, A.exprValid e → A'.exprValid e ∧ A'.denoteExpr e = A.denoteExpr e) ∧
      (∀ e, A'.exprValid e → FmaxBitInv m' e) ∧
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel := by
  have hspec : ValidNewExpr A 10 sName idx struct 0 0 0 (.proj sName idx (A.denoteExpr struct)) :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hsV, rfl⟩)))))))
  have hcall20 : allKernelEnv 20 = some spec_20 := rfl
  have hcall55 : allKernelEnv 55 = some spec_55 := rfl
  have hTr : WasmTriple allKernelEnv
      (fun st => st = ⟨initLocals [sName, idx, struct], g, m, []⟩)
      [.i32Const 266, .localGet 0, .call 20, .localSet 3,
       .localGet 3, .localGet 1, .call 20, .localSet 3,
       .localGet 3, .localGet 2, .call 20, .localSet 3,
       .i32Const 10, .localGet 0, .localGet 1, .localGet 2, .i32Const 0,
       .localGet 3, .i32Const 0, .i32Const 0, .call 55]
      (FuncPost (fun st' =>
        st'.stack = [g 3] ∧ st'.globals = setAt g 3 (g 3 + 1) ∧
        Modifies (ExprInternModRegion (g 3)) (fun i => i = 3)
          ⟨initLocals [sName, idx, struct], g, m, []⟩ st' ∧
        st'.mem.read32 (exprAddr (g 3)) = 10 ∧
        st'.mem.read32 (exprAddr (g 3) + 4) = sName ∧
        st'.mem.read32 (exprAddr (g 3) + 8) = idx ∧
        st'.mem.read32 (exprAddr (g 3) + 12) = struct ∧
        st'.mem.read32 (exprAddr (g 3) + 16) = 0 ∧
        (st'.mem.read32 (exprAddr (g 3) + 24)).toNat = (VExpr.proj sName idx (A.denoteExpr struct)).looseBVarRange ∧
        FmaxBitInv st'.mem (g 3) ∧
        ((st'.mem.read32 (exprAddr (g 3) + 28) &&& 1) != 0) = (VExpr.proj sName idx (A.denoteExpr struct)).containsFVar ∧
        exprHasLpBit st'.mem (g 3) = (VExpr.proj sName idx (A.denoteExpr struct)).hasLevelParam ∧
        (∀ e : UInt32, e.toNat < exprMaxEntries → e ≠ g 3 → exprHasLpBit st'.mem e = exprHasLpBit m e))) := by
    rintro _ rfl; unfold FuncPost; wasm_vcg
    wasm_call hcall20 decode_spec_20 (hash_mix_triple allKernelEnv 266 sName g m)
    · simp [initLocals]
    · intro st1 ⟨hstk1, hg1, hm1⟩
      refine ⟨[hashMixVal 266 sName], by rw [hstk1]; rfl, ?_⟩
      rw [hg1, hm1]; wasm_vcg
      wasm_call hcall20 decode_spec_20 (hash_mix_triple allKernelEnv (hashMixVal 266 sName) idx g m)
      · simp [setAt, initLocals]
      · intro st2 ⟨hstk2, hg2, hm2⟩
        refine ⟨[hashMixVal (hashMixVal 266 sName) idx], by rw [hstk2]; rfl, ?_⟩
        rw [hg2, hm2]; wasm_vcg
        wasm_call hcall20 decode_spec_20 (hash_mix_triple allKernelEnv (hashMixVal (hashMixVal 266 sName) idx) struct g m)
        · simp [setAt, initLocals]
        · intro st3 ⟨hstk3, hg3, hm3⟩
          refine ⟨[projHash sName idx struct], by rw [hstk3]; rfl, ?_⟩
          rw [hg3, hm3]; wasm_vcg
          wasm_call hcall55 decode_spec_55
            (expr_intern_miss_triple A 10 sName idx struct 0 (projHash sName idx struct) 0 0 hspec hReady hPers hMask hEmpty hNoRehash)
          · simp [setAt, initLocals]
          · intro st4 ⟨hstk4, hg4, hmod4, ht4, ha4, hb4, hc4, hd4, hlbr4, hf4, hfv4, hlp4, hlpO4⟩
            refine ⟨[g 3], by rw [hstk4]; rfl, ?_⟩
            rw [hg4]; wasm_vcg
            exact ⟨rfl, ⟨hmod4.1, hmod4.2.1, fun i hi => by rw [← hg4]; exact hmod4.2.2 i hi⟩,
                   ht4, ha4, hb4, hc4, hd4, hlbr4, hf4, hfv4, hlp4, hlpO4⟩
  have ⟨st', hstk, hg, hm, hst0, hg0, hmod, ht, ha', hb', hc', hd', hlbr, hfmax, hfv, hlp, hlpO⟩ :=
    byteExecRaw_partial_of_triple decode_spec_78 hTr rfl hExec
  rw [hst0] at hstk; cases hstk; rw [hg0] at hg; subst hg; subst hm
  have hmod' : Modifies (ExprInternModRegion (g 3)) (fun i => i = 3)
      ⟨fun _ => 0, g, m, []⟩ ⟨fun _ => 0, setAt g 3 (g 3 + 1), st'.mem, []⟩ :=
    ⟨hmod.1, hmod.2.1, fun i hi => by rw [← hg0]; exact hmod.2.2 i hi⟩
  exact ⟨rfl, rfl, ArenaValid.of_intern_miss A hspec hReady hmod' ht ha' hb' hc' hd' hlbr hfmax hfv hlp hlpO⟩

set_option maxRecDepth 8192 in
/-- **Flagship A0 Theorem (`$expr_mk_mdata` MISS/ALLOC)**: Real compiled `spec_79` bytecode over `ByteMem`
    allocates an `MData` node at `g 3`, extends `ArenaValid`, and denotes `.mdata (A.denoteExpr inner)`. -/
theorem expr_mk_mdata_miss_sound {m g envV lctx} (A : ArenaValid m g envV lctx)
    (inner res : UInt32) (fuel : Nat) (g' : Nat → UInt32) (m' : ByteMem)
    (hiV : A.exprValid inner)
    (hReady : ExprAllocReady A) (hPers : g 13 = 2147483647) (hMask : (g 19).toNat ≤ 67108863)
    (hEmpty : m.read32 (((exprHtSlotIdx (hashMixVal 267 inner) (g 19)) <<< 2) + 0x44000000) = 0)
    (hNoRehash : (g 19).toNat = 67108863 ∨ (g 3 + 1).toNat < (g 19 - (g 19 >>> 2)).toNat)
    (hExec : byteExecRaw allKernelEnv fuel spec_79.rawBytes [inner] g m = some ([res], g', m')) :
    res = g 3 ∧ g' = setAt g 3 (g 3 + 1) ∧
    ∃ A' : ArenaValid m' g' envV lctx,
      A'.exprValid res ∧ A'.denoteExpr res = .mdata (A.denoteExpr inner) ∧
      (∀ e, A.exprValid e → A'.exprValid e ∧ A'.denoteExpr e = A.denoteExpr e) ∧
      (∀ e, A'.exprValid e → FmaxBitInv m' e) ∧
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel := by
  have hspec : ValidNewExpr A 11 inner 0 0 0 0 0 (.mdata (A.denoteExpr inner)) :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, hiV, rfl⟩)))))))
  have hcall20 : allKernelEnv 20 = some spec_20 := rfl
  have hcall55 : allKernelEnv 55 = some spec_55 := rfl
  have hTr : WasmTriple allKernelEnv
      (fun st => st = ⟨initLocals [inner], g, m, []⟩)
      [.i32Const 267, .localGet 0, .call 20, .localSet 1,
       .i32Const 11, .localGet 0, .i32Const 0, .i32Const 0, .i32Const 0,
       .localGet 1, .i32Const 0, .i32Const 0, .call 55]
      (FuncPost (fun st' =>
        st'.stack = [g 3] ∧ st'.globals = setAt g 3 (g 3 + 1) ∧
        Modifies (ExprInternModRegion (g 3)) (fun i => i = 3)
          ⟨initLocals [inner], g, m, []⟩ st' ∧
        st'.mem.read32 (exprAddr (g 3)) = 11 ∧
        st'.mem.read32 (exprAddr (g 3) + 4) = inner ∧
        st'.mem.read32 (exprAddr (g 3) + 8) = 0 ∧
        st'.mem.read32 (exprAddr (g 3) + 12) = 0 ∧
        st'.mem.read32 (exprAddr (g 3) + 16) = 0 ∧
        (st'.mem.read32 (exprAddr (g 3) + 24)).toNat = (VExpr.mdata (A.denoteExpr inner)).looseBVarRange ∧
        FmaxBitInv st'.mem (g 3) ∧
        ((st'.mem.read32 (exprAddr (g 3) + 28) &&& 1) != 0) = (VExpr.mdata (A.denoteExpr inner)).containsFVar ∧
        exprHasLpBit st'.mem (g 3) = (VExpr.mdata (A.denoteExpr inner)).hasLevelParam ∧
        (∀ e : UInt32, e.toNat < exprMaxEntries → e ≠ g 3 → exprHasLpBit st'.mem e = exprHasLpBit m e))) := by
    rintro _ rfl; unfold FuncPost; wasm_vcg
    wasm_call hcall20 decode_spec_20 (hash_mix_triple allKernelEnv 267 inner g m)
    · simp [initLocals]
    · intro st1 ⟨hstk1, hg1, hm1⟩
      refine ⟨[hashMixVal 267 inner], by rw [hstk1]; rfl, ?_⟩
      rw [hg1, hm1]; wasm_vcg
      wasm_call hcall55 decode_spec_55
        (expr_intern_miss_triple A 11 inner 0 0 0 (hashMixVal 267 inner) 0 0 hspec hReady hPers hMask hEmpty hNoRehash)
      · simp [setAt, initLocals]
      · intro st2 ⟨hstk2, hg2, hmod2, ht2, ha2, hb2, hc2, hd2, hlbr2, hf2, hfv2, hlp2, hlpO2⟩
        refine ⟨[g 3], by rw [hstk2]; rfl, ?_⟩
        rw [hg2]; wasm_vcg
        exact ⟨rfl, ⟨hmod2.1, hmod2.2.1, fun i hi => by rw [← hg2]; exact hmod2.2.2 i hi⟩,
               ht2, ha2, hb2, hc2, hd2, hlbr2, hf2, hfv2, hlp2, hlpO2⟩
  have ⟨st', hstk, hg, hm, hst0, hg0, hmod, ht, ha', hb', hc', hd', hlbr, hfmax, hfv, hlp, hlpO⟩ :=
    byteExecRaw_partial_of_triple decode_spec_79 hTr rfl hExec
  rw [hst0] at hstk; cases hstk; rw [hg0] at hg; subst hg; subst hm
  have hmod' : Modifies (ExprInternModRegion (g 3)) (fun i => i = 3)
      ⟨fun _ => 0, g, m, []⟩ ⟨fun _ => 0, setAt g 3 (g 3 + 1), st'.mem, []⟩ :=
    ⟨hmod.1, hmod.2.1, fun i hi => by rw [← hg0]; exact hmod.2.2 i hi⟩
  exact ⟨rfl, rfl, ArenaValid.of_intern_miss A hspec hReady hmod' ht ha' hb' hc' hd' hlbr hfmax hfv hlp hlpO⟩

end ExprAllocHoare

end Proofs.ArenaAlloc
