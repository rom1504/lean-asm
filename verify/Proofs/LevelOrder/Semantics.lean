import Kernel
import Proofs.LevelAlgebra

namespace Proofs.LevelZero

-- =============================================================================
-- 1. Mathematical Universe-Level Valuation Semantics & Partial Order
-- =============================================================================

/-- Standard Lean 4 universe-level valuation semantics under parameter assignment `v : Nat → Nat`. -/
def MathLevel.eval (v : Nat → Nat) : MathLevel → Nat
  | .zero      => 0
  | .succ l    => l.eval v + 1
  | .max a b   => Nat.max (a.eval v) (b.eval v)
  | .imax a b  => if b.eval v = 0 then 0 else Nat.max (a.eval v) (b.eval v)
  | .param id  => v id

/-- Mathematical universe-level partial order: `l1 ≥ l2` holds under ALL universe valuations `v`. -/
def MathLevel.geq (l1 l2 : MathLevel) : Prop :=
  ∀ v : Nat → Nat, l2.eval v ≤ l1.eval v

/-- Mathematical universe-level semantic equivalence: `l1 ≡ l2` under ALL universe valuations `v`. -/
def MathLevel.equiv (l1 l2 : MathLevel) : Prop :=
  ∀ v : Nat → Nat, l1.eval v = l2.eval v

theorem MathLevel.geq_refl (l : MathLevel) : l.geq l :=
  fun _ => Nat.le_refl _

theorem MathLevel.geq_trans {l1 l2 l3 : MathLevel} (h12 : l1.geq l2) (h23 : l2.geq l3) : l1.geq l3 :=
  fun v => Nat.le_trans (h23 v) (h12 v)

theorem MathLevel.geq_zero (l : MathLevel) : l.geq .zero :=
  fun _ => Nat.zero_le _

theorem MathLevel.equiv_refl (l : MathLevel) : l.equiv l :=
  fun _ => rfl

theorem MathLevel.equiv_symm {l1 l2 : MathLevel} (h : l1.equiv l2) : l2.equiv l1 :=
  fun v => (h v).symm

theorem MathLevel.equiv_trans {l1 l2 l3 : MathLevel} (h12 : l1.equiv l2) (h23 : l2.equiv l3) :
    l1.equiv l3 :=
  fun v => (h12 v).trans (h23 v)

theorem MathLevel.equiv_iff_geq_and_geq (l1 l2 : MathLevel) :
    l1.equiv l2 ↔ l1.geq l2 ∧ l2.geq l1 := by
  constructor
  · intro h; exact ⟨fun v => Nat.le_of_eq (h v).symm, fun v => Nat.le_of_eq (h v)⟩
  · rintro ⟨h12, h21⟩ v; exact Nat.le_antisymm (h21 v) (h12 v)

theorem MathLevel.geq_of_equiv {l1 l1' l2 l2' : MathLevel}
    (h1 : l1'.equiv l1) (h2 : l2'.equiv l2) (hgeq : l1'.geq l2') : l1.geq l2 := by
  intro v
  have := hgeq v
  rw [h1 v, h2 v] at this
  exact this

theorem MathLevel.eval_addSucc (v : Nat → Nat) (l : MathLevel) :
    ∀ n, (l.addSucc n).eval v = l.eval v + n
  | 0 => rfl
  | n + 1 => by
    simp only [MathLevel.addSucc, MathLevel.eval, MathLevel.eval_addSucc v l n]
    omega

theorem MathLevel.eval_eq_base_plus_offset (v : Nat → Nat) (l : MathLevel) :
    l.eval v = l.base.eval v + l.succOffset := by
  have h := MathLevel.eq_addSucc_base_offset l
  rw [← MathLevel.eval_addSucc v l.base l.succOffset, ← h]

theorem MathLevel.geq_succ_succ {l1 l2 : MathLevel} (h : l1.geq l2) :
    (MathLevel.succ l1).geq (MathLevel.succ l2) := by
  intro v; have := h v; simp only [MathLevel.eval]; omega

theorem MathLevel.geq_max_right_iff (l1 a b : MathLevel) :
    l1.geq (.max a b) ↔ l1.geq a ∧ l1.geq b := by
  constructor
  · intro h
    refine ⟨fun v => Nat.le_trans (Nat.le_max_left _ _) (h v),
            fun v => Nat.le_trans (Nat.le_max_right _ _) (h v)⟩
  · rintro ⟨ha, hb⟩ v
    simp only [MathLevel.eval]
    exact Nat.max_le.mpr ⟨ha v, hb v⟩

/-- Wave 13 `Succ^n(max(a, b))` right-distribution law:
    `l1 ≥ succ^n(max(a, b)) ↔ l1 ≥ succ^n(a) ∧ l1 ≥ succ^n(b)`. -/
theorem MathLevel.geq_addSucc_max_right_iff (l1 a b : MathLevel) (n : Nat) :
    l1.geq ((MathLevel.max a b).addSucc n) ↔ l1.geq (a.addSucc n) ∧ l1.geq (b.addSucc n) := by
  constructor
  · intro h
    constructor <;> intro v
    · have hv := h v
      rw [MathLevel.eval_addSucc] at hv ⊢
      simp only [MathLevel.eval] at hv
      exact Nat.le_trans (Nat.add_le_add_right (Nat.le_max_left _ _) n) hv
    · have hv := h v
      rw [MathLevel.eval_addSucc] at hv ⊢
      simp only [MathLevel.eval] at hv
      exact Nat.le_trans (Nat.add_le_add_right (Nat.le_max_right _ _) n) hv
  · rintro ⟨ha, hb⟩ v
    have hva := ha v
    have hvb := hb v
    rw [MathLevel.eval_addSucc] at hva hvb ⊢
    simp only [MathLevel.eval, Nat.max_def]
    split <;> omega

theorem MathLevel.geq_imax_imax {x1 y1 x2 y2 : MathLevel}
    (hx : x1.geq x2) (hy : y1.geq y2) :
    (MathLevel.imax x1 y1).geq (MathLevel.imax x2 y2) := by
  intro v
  have hvx := hx v
  have hvy := hy v
  simp only [MathLevel.eval]
  split
  · exact Nat.zero_le _
  · next hne =>
    have hne1 : y1.eval v ≠ 0 := by omega
    simp only [hne1, ↓reduceIte]
    exact Nat.max_le.mpr ⟨Nat.le_trans hvx (Nat.le_max_left _ _),
                          Nat.le_trans hvy (Nat.le_max_right _ _)⟩

theorem MathLevel.geq_imax_right_of_both {l1 x2 y2 : MathLevel}
    (hx : l1.geq x2) (hy : l1.geq y2) :
    l1.geq (MathLevel.imax x2 y2) := by
  intro v
  simp only [MathLevel.eval]
  split
  · exact Nat.zero_le _
  · exact Nat.max_le.mpr ⟨hx v, hy v⟩

theorem MathLevel.geq_max_left {a b l2 : MathLevel} (h : a.geq l2 ∨ b.geq l2) :
    (MathLevel.max a b).geq l2 := by
  intro v
  simp only [MathLevel.eval]
  rcases h with ha | hb
  · exact Nat.le_trans (ha v) (Nat.le_max_left _ _)
  · exact Nat.le_trans (hb v) (Nat.le_max_right _ _)

theorem MathLevel.geq_imax_left {x1 y1 l2 : MathLevel} (hy : y1.geq l2) :
    (MathLevel.imax x1 y1).geq l2 := by
  intro v
  have hvy := hy v
  simp only [MathLevel.eval]
  split
  · next h0 => rw [h0] at hvy; exact hvy
  · exact Nat.le_trans hvy (Nat.le_max_right _ _)

theorem MathLevel.geq_same_base {l1 l2 : MathLevel}
    (hbase : l1.base = l2.base) (hoff : l2.succOffset ≤ l1.succOffset) :
    l1.geq l2 := by
  intro v
  rw [MathLevel.eval_eq_base_plus_offset v l1, MathLevel.eval_eq_base_plus_offset v l2, hbase]
  omega

theorem MathLevel.geq_const_base {l1 l2 : MathLevel}
    (hbase : l2.base = .zero) (hoff : l2.succOffset ≤ l1.succOffset) :
    l1.geq l2 := by
  intro v
  rw [MathLevel.eval_eq_base_plus_offset v l1, MathLevel.eval_eq_base_plus_offset v l2, hbase]
  simp only [MathLevel.eval]
  omega

theorem MathLevel.geq_of_base_geq {l1 l2 : MathLevel} (h : l1.base.geq l2) :
    l1.geq l2 := by
  intro v
  have hv := h v
  rw [MathLevel.eval_eq_base_plus_offset v l1]
  omega

theorem MathLevel.geq_addSucc_max_left {a b l2 : MathLevel} {n : Nat}
    (h : (a.addSucc n).geq l2 ∨ (b.addSucc n).geq l2) :
    ((MathLevel.max a b).addSucc n).geq l2 := by
  intro v
  rw [MathLevel.eval_addSucc]
  simp only [MathLevel.eval]
  rcases h with ha | hb
  · have hva := ha v
    rw [MathLevel.eval_addSucc] at hva
    exact Nat.le_trans hva (Nat.add_le_add_right (Nat.le_max_left _ _) n)
  · have hvb := hb v
    rw [MathLevel.eval_addSucc] at hvb
    exact Nat.le_trans hvb (Nat.add_le_add_right (Nat.le_max_right _ _) n)

end Proofs.LevelZero

namespace Proofs.LevelAlgebra

open Wasm Kernel Proofs.LevelZero

/-- Tag byte of a `MathLevel` in the Level Arena (`0=Zero, 1=Succ, 2=Max, 3=IMax, 4=Param`). -/
def tagOf : MathLevel → UInt32
  | .zero      => 0
  | .succ _    => 1
  | .max _ _   => 2
  | .imax _ _  => 3
  | .param _   => 4

theorem LevelArena.read_tag {mem : ByteMem} (A : LevelArena mem) {id : UInt32} (hval : A.valid id) :
    mem.read32 (levelAddr id) = tagOf (A.denote id) := by
  have hspec := A.node_spec id hval
  cases hden : A.denote id <;> rw [hden] at hspec <;> simp only [tagOf]
  · exact hspec
  · exact hspec.1
  · exact hspec.1
  · exact hspec.1
  · exact hspec

theorem LevelArena.succ_child {mem : ByteMem} (A : LevelArena mem) {id : UInt32}
    (hval : A.valid id) (htag : tagOf (A.denote id) = 1) :
    ∃ inner, A.denote id = .succ inner ∧
      A.valid (mem.read32 (levelAddr id + 4)) ∧
      A.denote (mem.read32 (levelAddr id + 4)) = inner := by
  have hspec := A.node_spec id hval
  cases hden : A.denote id with
  | succ inner =>
    rw [hden] at hspec
    exact ⟨inner, rfl, hspec.2.1, hspec.2.2⟩
  | zero | max _ _ | imax _ _ | param _ =>
    rw [hden] at htag; cases htag

theorem LevelArena.max_children {mem : ByteMem} (A : LevelArena mem) {id : UInt32}
    (hval : A.valid id) (htag : tagOf (A.denote id) = 2) :
    ∃ a b, A.denote id = .max a b ∧
      A.valid (mem.read32 (levelAddr id + 4)) ∧
      A.valid (mem.read32 (levelAddr id + 8)) ∧
      A.denote (mem.read32 (levelAddr id + 4)) = a ∧
      A.denote (mem.read32 (levelAddr id + 8)) = b := by
  have hspec := A.node_spec id hval
  cases hden : A.denote id with
  | max a b =>
    rw [hden] at hspec
    exact ⟨a, b, rfl, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2⟩
  | zero | succ _ | imax _ _ | param _ =>
    rw [hden] at htag; cases htag

theorem LevelArena.imax_children {mem : ByteMem} (A : LevelArena mem) {id : UInt32}
    (hval : A.valid id) (htag : tagOf (A.denote id) = 3) :
    ∃ a b, A.denote id = .imax a b ∧
      A.valid (mem.read32 (levelAddr id + 4)) ∧
      A.valid (mem.read32 (levelAddr id + 8)) ∧
      A.denote (mem.read32 (levelAddr id + 4)) = a ∧
      A.denote (mem.read32 (levelAddr id + 8)) = b := by
  have hspec := A.node_spec id hval
  cases hden : A.denote id with
  | imax a b =>
    rw [hden] at hspec
    exact ⟨a, b, rfl, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2⟩
  | zero | succ _ | max _ _ | param _ =>
    rw [hden] at htag; cases htag

end Proofs.LevelAlgebra


namespace Proofs.LevelOrder

open Wasm Kernel Proofs.LevelZero Proofs.LevelAlgebra

def ArenaExtends {m1 m2 : ByteMem} (A : LevelArena m1) (A' : LevelArena m2) : Prop :=
  ∀ id, A.valid id → A'.valid id ∧ A'.denote id = A.denote id

theorem ArenaExtends.refl {m : ByteMem} (A : LevelArena m) : ArenaExtends A A :=
  fun _ h => ⟨h, rfl⟩

theorem ArenaExtends.trans {m1 m2 m3 : ByteMem}
    {A1 : LevelArena m1} {A2 : LevelArena m2} {A3 : LevelArena m3}
    (h12 : ArenaExtends A1 A2) (h23 : ArenaExtends A2 A3) : ArenaExtends A1 A3 := by
  intro id h1
  obtain ⟨h2, hd2⟩ := h12 id h1
  obtain ⟨h3, hd3⟩ := h23 id h2
  exact ⟨h3, hd3.trans hd2⟩

/-- Pigeonhole bound: a duplicate-free list of `Nat`s all `< N` has length `≤ N`. -/
private theorem nodup_length_le_bound : ∀ (N : Nat) (xs : List Nat),
    xs.Nodup → (∀ x ∈ xs, x < N) → xs.length ≤ N
  | 0, [], _, _ => Nat.le_refl 0
  | 0, x :: _, _, hlt => absurd (hlt x (List.mem_cons_self ..)) (Nat.not_lt_zero _)
  | N + 1, xs, hnd, hlt => by
    by_cases hmem : N ∈ xs
    · have hnd' : (xs.erase N).Nodup := hnd.erase N
      have hlt' : ∀ x ∈ xs.erase N, x < N := by
        intro x hx
        have hne : x ≠ N := fun heq => by
          subst heq
          exact (List.Nodup.not_mem_erase hnd) hx
        have hmemx : x ∈ xs := List.mem_of_mem_erase hx
        have := hlt x hmemx
        omega
      have hlen := nodup_length_le_bound N (xs.erase N) hnd' hlt'
      have herase : (xs.erase N).length = xs.length - 1 := List.length_erase_of_mem hmem
      have hpos : 0 < xs.length := List.length_pos_of_mem hmem
      omega
    · have hlt' : ∀ x ∈ xs, x < N := by
        intro x hx
        have hne : x ≠ N := fun heq => hmem (heq ▸ hx)
        have := hlt x hx
        omega
      exact Nat.le_trans (nodup_length_le_bound N xs hnd hlt') (Nat.le_succ N)

/-- Collect the chain of `UInt32.toNat` IDs along outer `Succ` nodes in a `LevelArena`. -/
private def succChain {mem : ByteMem} (A : LevelArena mem) :
    (k : Nat) → (id : UInt32) → A.valid id → (A.denote id).succOffset = k → List Nat
  | 0, id, _, _ => [id.toNat]
  | k + 1, id, hval, hoff =>
    match hden : A.denote id with
    | .succ inner =>
      let child := mem.read32 (levelAddr id + 4)
      have hspec := A.node_spec id hval
      have hspec' : mem.read32 (levelAddr id) = 1 ∧ A.valid child ∧ A.denote child = inner := by
        simpa [hden, child] using hspec
      have hco : (A.denote child).succOffset = k := by
        rw [hspec'.2.2]
        rw [hden, MathLevel.succOffset] at hoff
        omega
      id.toNat :: succChain A k child hspec'.2.1 hco
    | .zero => False.elim (by simp [hden, MathLevel.succOffset] at hoff)
    | .max _ _ => False.elim (by simp [hden, MathLevel.succOffset] at hoff)
    | .imax _ _ => False.elim (by simp [hden, MathLevel.succOffset] at hoff)
    | .param _ => False.elim (by simp [hden, MathLevel.succOffset] at hoff)

private theorem succChain_length {mem : ByteMem} (A : LevelArena mem) :
    ∀ k id hval hoff, (succChain A k id hval hoff).length = k + 1
  | 0, _, _, _ => rfl
  | k + 1, id, hval, hoff => by
    unfold succChain
    split
    · simp only [List.length_cons, succChain_length]
    all_goals (rename_i hden; simp [hden, MathLevel.succOffset] at hoff)

private theorem succChain_mem_spec {mem : ByteMem} (A : LevelArena mem) :
    ∀ k id hval hoff x, x ∈ succChain A k id hval hoff →
      ∃ y : UInt32, y.toNat = x ∧ A.valid y ∧ (A.denote y).succOffset ≤ k
  | 0, id, hval, hoff, x, hx => by
    simp only [succChain, List.mem_singleton] at hx
    exact ⟨id, hx.symm, hval, by omega⟩
  | k + 1, id, hval, hoff, x, hx => by
    unfold succChain at hx
    split at hx
    · simp only [List.mem_cons] at hx
      rcases hx with rfl | htail
      · exact ⟨id, rfl, hval, by omega⟩
      · obtain ⟨y, hy, hvy, hoy⟩ := succChain_mem_spec A k _ _ _ x htail
        exact ⟨y, hy, hvy, by omega⟩
    all_goals (rename_i hden; simp [hden, MathLevel.succOffset] at hoff)

private theorem succChain_nodup {mem : ByteMem} (A : LevelArena mem) :
    ∀ k id hval hoff, (succChain A k id hval hoff).Nodup
  | 0, _, _, _ => by simp [succChain]
  | k + 1, id, hval, hoff => by
    unfold succChain
    split
    · rw [List.nodup_cons]
      refine ⟨?_, succChain_nodup A k _ _ _⟩
      intro hmem
      obtain ⟨y, hy, _, hoy⟩ := succChain_mem_spec A k _ _ _ id.toNat hmem
      have hyeq : y = id := by cases y; cases id; congr; exact BitVec.eq_of_toNat_eq hy
      rw [hyeq, hoff] at hoy
      omega
    all_goals (rename_i hden; simp [hden, MathLevel.succOffset] at hoff)

/-- Every valid node in a `LevelArena` has `succOffset < Kernel.levelMaxEntries` (hence `< 2^32`, no 32-bit wrap!). -/
theorem LevelArena.succOffset_lt {mem : ByteMem} (A : LevelArena mem) (id : UInt32) (hval : A.valid id) :
    (A.denote id).succOffset < Kernel.levelMaxEntries := by
  let xs := succChain A (A.denote id).succOffset id hval rfl
  have hnd : xs.Nodup := succChain_nodup A _ id hval rfl
  have hlt : ∀ x ∈ xs, x < Kernel.levelMaxEntries := by
    intro x hx
    obtain ⟨y, rfl, hvy, _⟩ := succChain_mem_spec A _ id hval rfl x hx
    exact A.valid_bound y hvy
  have hlen := nodup_length_le_bound Kernel.levelMaxEntries xs hnd hlt
  rw [succChain_length] at hlen
  omega

/-- Append inversion for `byteEvalInstrs`. -/

-- Algebraic `MathLevel.equiv` laws used by `$level_mk_max`, `$level_mk_imax`, `$level_normalize`
theorem equiv_succ_congr {a b : MathLevel} (h : a.equiv b) :
    (MathLevel.succ a).equiv (MathLevel.succ b) := fun ρ => by
  simp only [MathLevel.eval, h ρ]

theorem equiv_max_congr {a1 b1 a2 b2 : MathLevel} (h1 : a1.equiv b1) (h2 : a2.equiv b2) :
    (MathLevel.max a1 a2).equiv (MathLevel.max b1 b2) := fun ρ => by
  simp only [MathLevel.eval, h1 ρ, h2 ρ]

theorem equiv_imax_congr {a1 b1 a2 b2 : MathLevel} (h1 : a1.equiv b1) (h2 : a2.equiv b2) :
    (MathLevel.imax a1 a2).equiv (MathLevel.imax b1 b2) := fun ρ => by
  simp only [MathLevel.eval, h1 ρ, h2 ρ]

theorem equiv_max_zero_left (b : MathLevel) :
    (MathLevel.max .zero b).equiv b := fun ρ => by
  simp only [MathLevel.eval, Nat.zero_max]

theorem equiv_max_zero_right (a : MathLevel) :
    (MathLevel.max a .zero).equiv a := fun ρ => by
  simp only [MathLevel.eval, Nat.max_zero]

theorem equiv_max_idem (a : MathLevel) :
    (MathLevel.max a a).equiv a := fun ρ => by
  simp only [MathLevel.eval, Nat.max_self]

theorem equiv_max_succ_succ (a b : MathLevel) :
    (MathLevel.succ (MathLevel.max a b)).equiv (MathLevel.max (MathLevel.succ a) (MathLevel.succ b)) := fun ρ => by
  simp only [MathLevel.eval, Nat.max_def]
  split <;> split <;> omega

theorem equiv_imax_zero_right (a : MathLevel) :
    (MathLevel.imax a .zero).equiv .zero := fun ρ => by
  simp only [MathLevel.eval, ↓reduceIte]

theorem equiv_imax_zero_left (b : MathLevel) :
    (MathLevel.imax .zero b).equiv b := fun ρ => by
  simp only [MathLevel.eval, Nat.max_def]
  by_cases hb : b.eval ρ = 0 <;> simp [hb]

theorem equiv_imax_one_left (b : MathLevel) :
    (MathLevel.imax (.succ .zero) b).equiv b := fun ρ => by
  simp only [MathLevel.eval, Nat.max_def]
  by_cases hb : b.eval ρ = 0
  · simp [hb]
  · simp only [hb, ↓reduceIte]; split <;> omega

theorem equiv_imax_idem (a : MathLevel) :
    (MathLevel.imax a a).equiv a := fun ρ => by
  simp only [MathLevel.eval, Nat.max_self]
  by_cases ha : a.eval ρ = 0 <;> simp [ha]

theorem equiv_imax_nonzero {a b : MathLevel} (h : ∀ ρ, 0 < b.eval ρ) :
    (MathLevel.imax a b).equiv (MathLevel.max a b) := fun ρ => by
  have hb : b.eval ρ ≠ 0 := Nat.ne_of_gt (h ρ)
  simp only [MathLevel.eval, hb, ↓reduceIte]

theorem equiv_imax_max (a x y : MathLevel) :
    (MathLevel.imax a (MathLevel.max x y)).equiv (MathLevel.max (MathLevel.imax a x) (MathLevel.imax a y)) := fun ρ => by
  simp only [MathLevel.eval, Nat.max_def]
  by_cases hx : x.eval ρ = 0 <;> by_cases hy : y.eval ρ = 0 <;> simp [hx, hy] <;>
    repeat (split <;> try omega)

theorem equiv_imax_imax (a x y : MathLevel) :
    (MathLevel.imax a (MathLevel.imax x y)).equiv (MathLevel.max (MathLevel.imax a y) (MathLevel.imax x y)) := fun ρ => by
  simp only [MathLevel.eval, Nat.max_def]
  by_cases hy : y.eval ρ = 0 <;> simp [hy] <;>
    repeat (split <;> try omega)


end Proofs.LevelOrder
