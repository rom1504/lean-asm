import Proofs.KernelWitness.ExecKernel

/-!
  `Proofs.Completeness.Budget` — Explicit Bounded-Resource Arena Budgets for Completeness v1.

  Defines:
  1. Exact syntactic resource cost functions `lvlNodeCount`, `exprLvlNeed`,
     `exprNodeNeed`, `declLvlNeed`, `declExprNeed`, and list totals `declsLvlNeed`,
     `declsExprNeed`.
  2. `ArenaBudget m g lvlNeed exprNeed declNeed : Prop` — transparent, explicit
     resource headroom covering:
     - `ByteMem` size (`Kernel.memSizeBytes`),
     - free level arena slots + no-rehash level hash-table headroom,
     - free expression arena slots + no-rehash expression hash-table headroom,
     - free declaration arena slots + no-grow environment hash-table headroom,
     - persistent allocation mode (`g 13 = 0x7FFFFFFF`), empty top-level `lctx` (`g 6 = 0`),
       and clean cache-epoch dirty flag (`m.read32 60 = 0`).
  3. Monotonicity and per-step consumption lemmas (`mono`, `consumeLevel`, `consumeExpr`,
     `consumeDecl`) plus `postInit_arenaBudget` discharging the initial budget from
     `postKernelInit`.
-/

namespace Proofs.Completeness

open Wasm Kernel Spec Proofs.VerticalCore Proofs.InitValid

-- =============================================================================
-- 1. Syntactic Resource Cost Functions
-- =============================================================================

/-- Number of non-zero level arena nodes needed to ingest `l : VLevel`
    (`Level.zero` is pre-allocated at index `0` by `$kernel_init`). -/
def lvlNodeCount : VLevel → Nat
  | .zero     => 0
  | .succ u   => 1 + lvlNodeCount u
  | .max u v  => 1 + lvlNodeCount u + lvlNodeCount v
  | .imax u v => 1 + lvlNodeCount u + lvlNodeCount v
  | .param _  => 1

/-- Upper bound on non-zero level arena nodes needed to ingest `e : VExpr`. -/
def exprLvlNeed : VExpr → Nat
  | .bvar _          => 0
  | .fvar _          => 0
  | .sort u          => lvlNodeCount u
  | .const _ ls      => ls.foldl (fun acc l => acc + lvlNodeCount l) 0
  | .app fn arg      => exprLvlNeed fn + exprLvlNeed arg
  | .lam _ d b _     => exprLvlNeed d + exprLvlNeed b
  | .forallE _ d b _ => exprLvlNeed d + exprLvlNeed b
  | .letE _ t v b    => exprLvlNeed t + exprLvlNeed v + exprLvlNeed b
  | .litNat _ _ _    => 0
  | .litStr _        => 0
  | .proj _ _ inner  => exprLvlNeed inner
  | .mdata inner     => exprLvlNeed inner

/-- Exact number of expression arena nodes needed to ingest `e : VExpr`. -/
def exprNodeNeed : VExpr → Nat
  | .bvar _          => 1
  | .fvar _          => 1
  | .sort _          => 1
  | .const _ _       => 1
  | .app fn arg      => 1 + exprNodeNeed fn + exprNodeNeed arg
  | .lam _ d b _     => 1 + exprNodeNeed d + exprNodeNeed b
  | .forallE _ d b _ => 1 + exprNodeNeed d + exprNodeNeed b
  | .letE _ t v b    => 1 + exprNodeNeed t + exprNodeNeed v + exprNodeNeed b
  | .litNat _ _ _    => 1
  | .litStr _        => 1
  | .proj _ _ inner  => 1 + exprNodeNeed inner
  | .mdata inner     => 1 + exprNodeNeed inner

/-- Level arena nodes needed to ingest a declaration `d : VDecl`. -/
def declLvlNeed (d : VDecl) : Nat :=
  exprLvlNeed d.type + match d.val? with | some v => exprLvlNeed v | none => 0

/-- Expression arena nodes needed to ingest a declaration `d : VDecl`. -/
def declExprNeed (d : VDecl) : Nat :=
  exprNodeNeed d.type + match d.val? with | some v => exprNodeNeed v | none => 0

/-- Total level arena nodes needed for a sequence of declarations `ds`. -/
def declsLvlNeed : List VDecl → Nat
  | []      => 0
  | d :: ds => declLvlNeed d + declsLvlNeed ds

/-- Total expression arena nodes needed for a sequence of declarations `ds`. -/
def declsExprNeed : List VDecl → Nat
  | []      => 0
  | d :: ds => declExprNeed d + declsExprNeed ds

-- =============================================================================
-- 2. Explicit Resource Budget (`ArenaBudget`)
-- =============================================================================

/--
  Explicit, transparent bounded-resource headroom predicate for Wasm32 kernel
  memory `m` and globals `g` guaranteeing room for `lvlNeed` level allocations,
  `exprNeed` expression allocations, and `declNeed` declaration insertions
  without hitting arena capacity limits or triggering hash-table rehashes.
-/
structure ArenaBudget (m : ByteMem) (g : Nat → UInt32)
    (lvlNeed exprNeed declNeed : Nat) : Prop where
  memSize      : m.sizeBytes = Kernel.memSizeBytes
  lvlCap       : (g 2).toNat + lvlNeed ≤ Kernel.levelMaxEntries
  lvlNoRehash  : ((g 2).toNat + lvlNeed) * 2 < (g 18).toNat
  lvlMaskLe    : (g 18).toNat ≤ 0x1FFFFE
  exprCap      : (g 3).toNat + exprNeed < exprMaxEntries
  exprNoRehash : (g 19).toNat = 16777215 ∨ (g 3).toNat + exprNeed < (g 19 - (g 19 >>> 2)).toNat
  exprMaskLe   : (g 19).toNat ≤ 16777215
  declCap      : (g 5).toNat + declNeed ≤ declMaxEntries
  declNoGrow   : ¬(g 40 < (0xFFFFF : UInt32) ∧ (g 40 >>> 1).toNat < (g 5).toNat + declNeed)
  envMaskLe    : (g 40).toNat ≤ 0xFFFFF
  persistent   : g 13 = 2147483647
  lctxEmpty    : g 6 = 0
  clean60      : m.read32 60 = 0
  g5Pos        : 1 ≤ (g 5).toNat
  gInit        : 1 < (g 5).toNat ∨ g 40 = 65535

/-- Budget weakening (monotonicity in all three resource counts). -/
theorem ArenaBudget.mono {m g l1 l2 e1 e2 d1 d2}
    (B : ArenaBudget m g l1 e1 d1)
    (hl : l2 ≤ l1) (he : e2 ≤ e1) (hd : d2 ≤ d1) :
    ArenaBudget m g l2 e2 d2 where
  memSize      := B.memSize
  lvlCap       := by have := B.lvlCap; omega
  lvlNoRehash  := by have := B.lvlNoRehash; omega
  lvlMaskLe    := B.lvlMaskLe
  exprCap      := by have := B.exprCap; omega
  exprNoRehash := by
    rcases B.exprNoRehash with h | h
    · exact Or.inl h
    · exact Or.inr (by omega)
  exprMaskLe   := B.exprMaskLe
  declCap      := by have := B.declCap; omega
  declNoGrow   := fun ⟨h1, h2⟩ => B.declNoGrow ⟨h1, by omega⟩
  envMaskLe    := B.envMaskLe
  persistent   := B.persistent
  lctxEmpty    := B.lctxEmpty
  clean60      := B.clean60
  g5Pos        := B.g5Pos
  gInit        := B.gInit

/-- Single-step level-allocation headroom consequences from `ArenaBudget` with `lvlNeed ≥ 1`. -/
theorem ArenaBudget.levelStepBounds {m g l e d}
    (B : ArenaBudget m g (l + 1) e d) :
    (g 2).toNat < Kernel.levelMaxEntries ∧ ((g 2 + 1) <<< 1) < g 18 := by
  have hcap := B.lvlCap
  have hnr := B.lvlNoRehash
  have hml := B.lvlMaskLe
  refine ⟨by omega, ?_⟩
  rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_shiftLeft, UInt32.toNat_add]
  have h1 : (1 : UInt32).toNat = 1 := rfl
  have hlt1 : (g 2).toNat + 1 < 2 ^ 32 := by unfold Kernel.levelMaxEntries at hcap; omega
  rw [h1, Nat.mod_eq_of_lt hlt1]
  have hsh : ((g 2).toNat + 1) <<< (1 % 32) = ((g 2).toNat + 1) * 2 := by
    change ((g 2).toNat + 1) <<< 1 = ((g 2).toNat + 1) * 2
    rw [Nat.shiftLeft_eq, Nat.pow_one]
  rw [hsh, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Updating `ArenaBudget` after one level allocation (`g' = setAt g 2 (g 2 + 1)`). -/
theorem ArenaBudget.consumeLevel {m m' g l e d}
    (B : ArenaBudget m g (l + 1) e d)
    (hsize : m'.sizeBytes = m.sizeBytes)
    (h60 : m'.read32 60 = m.read32 60) :
    ArenaBudget m' (setAt g 2 (g 2 + 1)) l e d := by
  have hcap := B.lvlCap
  have hg2 : (g 2 + 1).toNat = (g 2).toNat + 1 := by
    rw [UInt32.toNat_add]; have : (1 : UInt32).toNat = 1 := rfl
    unfold Kernel.levelMaxEntries at hcap; omega
  exact {
    memSize      := by rw [hsize]; exact B.memSize
    lvlCap       := by simp only [setAt, beq_self_eq_true, ↓reduceIte, hg2]; omega
    lvlNoRehash  := by
      simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hg2]
      have := B.lvlNoRehash; omega
    lvlMaskLe    := B.lvlMaskLe
    exprCap      := B.exprCap
    exprNoRehash := B.exprNoRehash
    exprMaskLe   := B.exprMaskLe
    declCap      := B.declCap
    declNoGrow   := B.declNoGrow
    envMaskLe    := B.envMaskLe
    persistent   := B.persistent
    lctxEmpty    := B.lctxEmpty
    clean60      := by rw [h60]; exact B.clean60
    g5Pos        := B.g5Pos
    gInit        := B.gInit
  }

/-- Single-step expression-allocation headroom consequences from `ArenaBudget` with `exprNeed ≥ 1`. -/
theorem ArenaBudget.exprStepBounds {m g l e d}
    (B : ArenaBudget m g l (e + 1) d) :
    (g 3 + 1).toNat < exprMaxEntries ∧
    ((g 19).toNat = 16777215 ∨ (g 3 + 1).toNat < (g 19 - (g 19 >>> 2)).toNat) := by
  have hcap := B.exprCap
  have hg3 : (g 3 + 1).toNat = (g 3).toNat + 1 := by
    rw [UInt32.toNat_add]; have : (1 : UInt32).toNat = 1 := rfl
    unfold exprMaxEntries at hcap; omega
  refine ⟨by omega, ?_⟩
  rcases B.exprNoRehash with h | h
  · exact Or.inl h
  · exact Or.inr (by omega)

/-- Updating `ArenaBudget` after one expression allocation (`g' = setAt g 3 (g 3 + 1)`). -/
theorem ArenaBudget.consumeExpr {m m' g l e d}
    (B : ArenaBudget m g l (e + 1) d)
    (hsize : m'.sizeBytes = m.sizeBytes)
    (h60 : m'.read32 60 = m.read32 60) :
    ArenaBudget m' (setAt g 3 (g 3 + 1)) l e d := by
  have hcap := B.exprCap
  have hg3 : (g 3 + 1).toNat = (g 3).toNat + 1 := by
    rw [UInt32.toNat_add]; have : (1 : UInt32).toNat = 1 := rfl
    unfold exprMaxEntries at hcap; omega
  exact {
    memSize      := by rw [hsize]; exact B.memSize
    lvlCap       := B.lvlCap
    lvlNoRehash  := B.lvlNoRehash
    lvlMaskLe    := B.lvlMaskLe
    exprCap      := by simp only [setAt, beq_self_eq_true, ↓reduceIte, hg3]; omega
    exprNoRehash := by
      simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hg3]
      rcases B.exprNoRehash with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    exprMaskLe   := B.exprMaskLe
    declCap      := B.declCap
    declNoGrow   := B.declNoGrow
    envMaskLe    := B.envMaskLe
    persistent   := B.persistent
    lctxEmpty    := B.lctxEmpty
    clean60      := by rw [h60]; exact B.clean60
    g5Pos        := B.g5Pos
    gInit        := B.gInit
  }

/-- Single-step declaration-insertion headroom consequences from `ArenaBudget` with `declNeed ≥ 1`. -/
theorem ArenaBudget.declStepBounds {m g l e d}
    (B : ArenaBudget m g l e (d + 1)) :
    ¬((g 5 + 1 : UInt32) ≤ 1) ∧
    (g 5 + 1).toNat ≤ declMaxEntries ∧
    ¬(g 40 < (0xFFFFF : UInt32) ∧ g 40 >>> (1 : UInt32) < g 5 + 1) := by
  have hcap := B.declCap
  have hg5p := B.g5Pos
  have hg5 : (g 5 + 1).toNat = (g 5).toNat + 1 := by
    rw [UInt32.toNat_add]; have : (1 : UInt32).toNat = 1 := rfl
    unfold declMaxEntries at hcap; omega
  refine ⟨?_, by omega, ?_⟩
  · intro hle
    rw [UInt32.le_iff_toNat_le, hg5] at hle
    have : (1 : UInt32).toNat = 1 := rfl; omega
  · rintro ⟨hlt, hlt2⟩
    rw [UInt32.lt_iff_toNat_lt, hg5] at hlt2
    exact B.declNoGrow ⟨hlt, by omega⟩

/-- Updating `ArenaBudget` after one declaration insertion (`g' = setAt g 5 (g 5 + 1)`). -/
theorem ArenaBudget.consumeDecl {m m' g l e d}
    (B : ArenaBudget m g l e (d + 1))
    (hsize : m'.sizeBytes = m.sizeBytes)
    (h60 : m'.read32 60 = m.read32 60) :
    ArenaBudget m' (setAt g 5 (g 5 + 1)) l e d := by
  have hcap := B.declCap
  have hg5p := B.g5Pos
  have hg5 : (g 5 + 1).toNat = (g 5).toNat + 1 := by
    rw [UInt32.toNat_add]; have : (1 : UInt32).toNat = 1 := rfl
    unfold declMaxEntries at hcap; omega
  exact {
    memSize      := by rw [hsize]; exact B.memSize
    lvlCap       := B.lvlCap
    lvlNoRehash  := B.lvlNoRehash
    lvlMaskLe    := B.lvlMaskLe
    exprCap      := B.exprCap
    exprNoRehash := B.exprNoRehash
    exprMaskLe   := B.exprMaskLe
    declCap      := by simp only [setAt, beq_self_eq_true, ↓reduceIte, hg5]; omega
    declNoGrow   := by
      simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hg5]
      rintro ⟨h1, h2⟩; exact B.declNoGrow ⟨h1, by omega⟩
    envMaskLe    := B.envMaskLe
    persistent   := B.persistent
    lctxEmpty    := B.lctxEmpty
    clean60      := by rw [h60]; exact B.clean60
    g5Pos        := by simp only [setAt, beq_self_eq_true, ↓reduceIte, hg5]; omega
    gInit        := Or.inl (by simp only [setAt, beq_self_eq_true, ↓reduceIte, hg5]; omega)
  }

/-- Initial resource budget right after `$kernel_init` (`postInitGlobals` on any
    initialized memory `m_init` with `m_init.sizeBytes = Kernel.memSizeBytes` and
    `m_init.read32 60 = 0`): supports up to `32766` levels, `196606` expressions,
    and `32766` declarations with zero hash-table rehashes. -/
theorem postInit_arenaBudget {m_init : ByteMem}
    (hsize : m_init.sizeBytes = Kernel.memSizeBytes)
    (h60 : m_init.read32 60 = 0)
    {lvlNeed exprNeed declNeed : Nat}
    (hl : lvlNeed ≤ 32766) (he : exprNeed ≤ 196606) (hd : declNeed ≤ 32766) :
    ArenaBudget m_init postInitGlobals lvlNeed exprNeed declNeed where
  memSize      := hsize
  lvlCap       := by
    have : (postInitGlobals 2).toNat = 1 := rfl
    unfold Kernel.levelMaxEntries; omega
  lvlNoRehash  := by
    have h2 : (postInitGlobals 2).toNat = 1 := rfl
    have h18 : (postInitGlobals 18).toNat = 65535 := rfl
    omega
  lvlMaskLe    := by decide
  exprCap      := by
    have : (postInitGlobals 3).toNat = 1 := rfl
    unfold exprMaxEntries; omega
  exprNoRehash := Or.inr (by
    have h3 : (postInitGlobals 3).toNat = 1 := rfl
    have h19 : (postInitGlobals 19 - (postInitGlobals 19 >>> 2)).toNat = 196608 := by decide
    omega)
  exprMaskLe   := by decide
  declCap      := by
    have : (postInitGlobals 5).toNat = 1 := rfl
    unfold declMaxEntries; omega
  declNoGrow   := by
    rintro ⟨_, hlt⟩
    have h5 : (postInitGlobals 5).toNat = 1 := rfl
    have h40 : (postInitGlobals 40 >>> 1).toNat = 32767 := by decide
    omega
  envMaskLe    := by decide
  persistent   := rfl
  lctxEmpty    := rfl
  clean60      := h60
  g5Pos        := by decide
  gInit        := Or.inr rfl

-- =============================================================================
-- 3. Hash-Table Occupancy & Power-of-2 Mask Helpers
-- =============================================================================

/-- Number of occupied (non-zero) slots in the level hash table `[0..mask]`. -/
def lvlHtOccupied (m : ByteMem) (mask : UInt32) : Nat :=
  (List.range (mask.toNat + 1)).countP (fun i => m.read32 (lvlHtAddr (UInt32.ofNat i)) != 0)

/-- Number of occupied (non-zero) slots in the environment hash table `[0..mask]`. -/
def envHtOccupied (m : ByteMem) (mask : UInt32) : Nat :=
  (List.range (mask.toNat + 1)).countP (fun i => m.read32 (envHtAddr (UInt32.ofNat i)) != 0)

/-- A `UInt32` mask `mask` is a power-of-2 minus 1 linear-probing mask if incrementing
    any slot `s ≤ mask` modulo `mask` wraps `mask` to `0` and otherwise adds `1`. -/
def IsPow2Mask (mask : UInt32) : Prop :=
  ∀ s : UInt32, s.toNat ≤ mask.toNat →
    (s + 1) &&& mask = if s = mask then 0 else s + 1

/-- Standard `0xFFFF` (`65535 = 2^16 - 1`) mask satisfies `IsPow2Mask`. -/
theorem isPow2Mask_65535 : IsPow2Mask (65535 : UInt32) := by
  intro s hs
  have h65535 : (65535 : UInt32).toNat = 65535 := rfl
  rw [h65535] at hs
  have hs1 : (s + 1).toNat = s.toNat + 1 := by
    rw [UInt32.toNat_add]; have : (1 : UInt32).toNat = 1 := rfl; omega
  have hand : ((s + 1) &&& (65535 : UInt32)).toNat = (s.toNat + 1) % 65536 := by
    rw [UInt32.toNat_and, hs1, h65535]
    have hpow : (65535 : Nat) = 2 ^ 16 - 1 := rfl
    rw [hpow, Nat.and_two_pow_sub_one_eq_mod]
  by_cases heq : s = 65535
  · subst heq; simp only [↓reduceIte]; apply Proofs.ArenaAlloc.u32_eq_of_toNat; rw [hand]; decide
  · have hlt : s.toNat < 65535 := by
      have hne : s.toNat ≠ 65535 := fun h => heq (Proofs.ArenaAlloc.u32_eq_of_toNat h)
      omega
    simp only [heq, ↓reduceIte]
    apply Proofs.ArenaAlloc.u32_eq_of_toNat; rw [hand, hs1, Nat.mod_eq_of_lt (by omega)]

/-- If `l.countP p < l.length`, then some element of `l` fails `p`. -/
theorem exists_false_of_countP_lt {α : Type} (p : α → Bool) :
    ∀ l : List α, l.countP p < l.length → ∃ x ∈ l, p x = false
  | [], h => by simp at h
  | a :: as, h => by
    cases hpa : p a
    · exact ⟨a, List.mem_cons_self, hpa⟩
    · simp only [List.countP_cons, hpa, ↓reduceIte, List.length_cons] at h
      obtain ⟨x, hmem, hpx⟩ := exists_false_of_countP_lt p as (by omega)
      exact ⟨x, List.mem_cons_of_mem a hmem, hpx⟩

/-- If `q` agrees with `p` everywhere in `l` except possibly at a single element `k`,
    then `l.countP q ≤ l.countP p + 1` for any nodup list `l`. -/
theorem countP_le_succ_of_single_diff {α : Type} [DecidableEq α]
    (p q : α → Bool) (k : α) :
    ∀ l : List α, l.Nodup → (∀ x ∈ l, x ≠ k → q x = p x) → l.countP q ≤ l.countP p + 1
  | [], _, _ => by simp
  | a :: as, hnd, hdiff => by
    rw [List.nodup_cons] at hnd
    by_cases hak : a = k
    · subst hak
      have hrest : as.countP q = as.countP p := by
        apply List.countP_congr
        intro x hx; simp [hdiff x (List.mem_cons_of_mem a hx) (fun h => hnd.1 (h ▸ hx))]
      simp only [List.countP_cons, hrest]
      cases q a <;> cases p a <;> simp <;> omega
    · have hih := countP_le_succ_of_single_diff p q k as hnd.2
        (fun x hx => hdiff x (List.mem_cons_of_mem a hx))
      simp only [List.countP_cons, hdiff a List.mem_cons_self hak]
      cases p a <;> simp <;> omega

/-- If `lvlHtOccupied m mask < mask.toNat + 1`, there exists an empty slot `s ≤ mask`. -/
theorem exists_empty_lvlHt_slot {m : ByteMem} {mask : UInt32}
    (hmask : mask.toNat ≤ 0x1FFFFE)
    (hocc : lvlHtOccupied m mask < mask.toNat + 1) :
    ∃ s : UInt32, s.toNat ≤ mask.toNat ∧ m.read32 (lvlHtAddr s) = 0 := by
  have hocc' : (List.range (mask.toNat + 1)).countP (fun i => m.read32 (lvlHtAddr (UInt32.ofNat i)) != 0) <
      (List.range (mask.toNat + 1)).length := by
    rw [List.length_range]; exact hocc
  obtain ⟨i, hmem, hfalse⟩ := exists_false_of_countP_lt _ _ hocc'
  rw [List.mem_range] at hmem
  refine ⟨UInt32.ofNat i, ?_, ?_⟩
  · have hiu : (UInt32.ofNat i).toNat = i := by
      change i % 2 ^ 32 = i; exact Nat.mod_eq_of_lt (by omega)
    omega
  · simpa [bne_eq_false_iff_eq] using hfalse

/-- If `envHtOccupied m mask < mask.toNat + 1`, there exists an empty slot `s ≤ mask`. -/
theorem exists_empty_envHt_slot {m : ByteMem} {mask : UInt32}
    (hmask : mask.toNat ≤ 0xFFFFF)
    (hocc : envHtOccupied m mask < mask.toNat + 1) :
    ∃ s : UInt32, s.toNat ≤ mask.toNat ∧ m.read32 (envHtAddr s) = 0 := by
  have hocc' : (List.range (mask.toNat + 1)).countP (fun i => m.read32 (envHtAddr (UInt32.ofNat i)) != 0) <
      (List.range (mask.toNat + 1)).length := by
    rw [List.length_range]; exact hocc
  obtain ⟨i, hmem, hfalse⟩ := exists_false_of_countP_lt _ _ hocc'
  rw [List.mem_range] at hmem
  refine ⟨UInt32.ofNat i, ?_, ?_⟩
  · have hiu : (UInt32.ofNat i).toNat = i := by
      change i % 2 ^ 32 = i; exact Nat.mod_eq_of_lt (by omega)
    omega
  · simpa [bne_eq_false_iff_eq] using hfalse

/-- Cyclic distance from `slot` to `target` in `[0..mask]`. -/
def distMod (mask slot target : UInt32) : Nat :=
  if slot.toNat ≤ target.toNat then target.toNat - slot.toNat
  else mask.toNat + 1 - slot.toNat + target.toNat

/-- Stepping `slot` by 1 modulo `mask` strictly decreases `distMod` whenever `slot ≠ target`. -/
theorem distMod_step_lt {mask slot target : UInt32}
    (hm : IsPow2Mask mask) (hmLt : mask.toNat ≤ 0x1FFFFE)
    (hs : slot.toNat ≤ mask.toNat) (ht : target.toNat ≤ mask.toNat)
    (hne : slot ≠ target) :
    let s1 := (slot + 1) &&& mask
    s1.toNat ≤ mask.toNat ∧ distMod mask s1 target < distMod mask slot target := by
  dsimp only
  rw [hm slot hs]
  have hneN : slot.toNat ≠ target.toNat := fun h => hne (Proofs.ArenaAlloc.u32_eq_of_toNat h)
  by_cases htop : slot = mask
  · subst htop
    simp only [↓reduceIte, distMod]
    have h0 : (0 : UInt32).toNat = 0 := rfl
    rw [h0]
    refine ⟨Nat.zero_le _, ?_⟩
    have hlt : target.toNat < slot.toNat := by omega
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, Nat.not_le.mpr hlt]
    omega
  · simp only [htop, ↓reduceIte, distMod]
    have hltM : slot.toNat < mask.toNat := by
      have hneM : slot.toNat ≠ mask.toNat := fun h => htop (Proofs.ArenaAlloc.u32_eq_of_toNat h)
      omega
    have hs1 : (slot + 1).toNat = slot.toNat + 1 := by
      rw [UInt32.toNat_add]; have : (1 : UInt32).toNat = 1 := rfl; omega
    rw [hs1]
    refine ⟨by omega, ?_⟩
    by_cases hle : slot.toNat ≤ target.toNat
    · have hlt : slot.toNat + 1 ≤ target.toNat := by omega
      simp only [hle, hlt, ↓reduceIte]; omega
    · have hgt : ¬(slot.toNat + 1 ≤ target.toNat) := by omega
      simp only [hle, hgt, ↓reduceIte]; omega

end Proofs.Completeness
