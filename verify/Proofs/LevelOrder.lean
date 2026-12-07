import Kernel
import Generated.DeepKernelBytes
import Generated.VerticalBytes
import Proofs.LevelAlgebra

/-!
  `Proofs.LevelOrder` — Deep mathematical soundness proofs for the real compiled
  Wasm32 universe-level partial order & equivalence functions from `build/lean_kernel_wasi.wasm`:

  1. `$level_is_geq_core` (511 bytes, func idx 40) — ALL 11 algebraic decision rules, including:
     - Reflexivity (`l1 == l2`) & `Zero` bottom (`l2 == 0`)
     - `Succ / Succ` stripping
     - `Max` right-split (`l1 ≥ max(a, b) ↔ l1 ≥ a ∧ l1 ≥ b`)
     - Wave 13 `Succ^o2(max(a, b))` right distribution (`l1 ≥ succ^o2(max(a, b)) ↔ l1 ≥ succ^o2(a) ∧ l1 ≥ succ^o2(b)`)
     - `IMax / IMax` monotonicity & `l1 ≥ x2 ∧ l1 ≥ y2 → l1 ≥ imax(x2, y2)`
     - `Max` left-split (`max(a, b) ≥ l2` if `a ≥ l2 ∨ b ≥ l2`)
     - `IMax` left-reduction (`imax(a, b) ≥ l2` if `b ≥ l2`)
     - Same-base & constant-base `Succ`-offset comparison (`b1 == b2 ∨ b2 == 0 → o1 ≥ o2`)
     - `Succ^o1(base1)` base reduction (`b1 ≥ l2`) & left `Succ^o1(max(a, b))` distribution
  2. `$level_is_geq` (32 bytes, func idx 41) — fast-path reflexivity, `Zero` bottom, and full soundness
  3. `$level_is_equiv` (57 bytes, func idx 42) — fast-path reflexivity and full valuation-equivalence soundness
-/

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

namespace Proofs.LevelOrder

open Wasm Kernel Generated Generated.Deep Proofs.SetError Proofs.LevelZero Proofs.LevelAlgebra

-- =============================================================================
-- 2. Exact Decoded ASTs from Real Extracted Wasm32 Bytecode (Proved by `rfl`!)
-- =============================================================================

/-- Decoded instruction chunks of `$level_is_geq_core` (511 bytes, func idx 40). -/
def geqCoreChunk1 : List Instr := [
  .localGet 0, .localGet 1, .i32Eq,
  .ifElse .empty [.i32Const 1, .ret] [],
  .localGet 1, .i32Eqz,
  .ifElse .empty [.i32Const 1, .ret] [],
  .i32Const 0x05000000, .localGet 0, .i32Const 4, .i32Shl, .i32Add, .localSet 2,
  .i32Const 0x05000000, .localGet 1, .i32Const 4, .i32Shl, .i32Add, .localSet 3,
  .localGet 2, .i32Load 2 0, .localSet 4,
  .localGet 3, .i32Load 2 0, .localSet 5
]

/-- Chunk 2: Succ/Succ stripping + Max right-split. -/
def geqCoreChunk2 : List Instr := [
  .localGet 4, .i32Const 1, .i32Eq, .localGet 5, .i32Const 1, .i32Eq, .i32And,
  .ifElse .empty [
    .localGet 2, .i32Const 4, .i32Add, .i32Load 2 0,
    .localGet 3, .i32Const 4, .i32Add, .i32Load 2 0,
    .call Deep.FuncId.level_is_geq_core, .ret
  ] [],
  .localGet 5, .i32Const 2, .i32Eq,
  .ifElse .empty [
    .localGet 0, .localGet 3, .i32Const 4, .i32Add, .i32Load 2 0,
    .call Deep.FuncId.level_is_geq_core, .i32Eqz,
    .ifElse .empty [.i32Const 0, .ret] [],
    .localGet 0, .localGet 3, .i32Const 8, .i32Add, .i32Load 2 0,
    .call Deep.FuncId.level_is_geq_core, .ret
  ] []
]

/-- Chunk 3: Wave 13 `Succ^o2(max(a, b))` right-distribution rule. -/
def geqCoreChunk3 : List Instr := [
  .localGet 5, .i32Const 1, .i32Eq,
  .ifElse .empty [
    .localGet 1, .call Generated.FuncId.level_get_base, .localSet 7,
    .i32Const 0x05000000, .localGet 7, .i32Const 4, .i32Shl, .i32Add, .localSet 10,
    .localGet 10, .i32Load 2 0, .i32Const 2, .i32Eq,
    .ifElse .empty [
      .localGet 1, .call Generated.FuncId.level_get_offset, .localSet 9,
      .localGet 0,
      .localGet 10, .i32Const 4, .i32Add, .i32Load 2 0, .localGet 9, .call Deep.FuncId.level_mk_succ_n,
      .call Deep.FuncId.level_is_geq_core, .i32Eqz,
      .ifElse .empty [.i32Const 0, .ret] [],
      .localGet 0,
      .localGet 10, .i32Const 8, .i32Add, .i32Load 2 0, .localGet 9, .call Deep.FuncId.level_mk_succ_n,
      .call Deep.FuncId.level_is_geq_core, .ret
    ] []
  ] []
]

/-- Chunk 4: `IMax` right-rules (`IMax/IMax` + `l1 ≥ x2 ∧ l1 ≥ y2`). -/
def geqCoreChunk4 : List Instr := [
  .localGet 5, .i32Const 3, .i32Eq,
  .ifElse .empty [
    .localGet 4, .i32Const 3, .i32Eq,
    .ifElse .empty [
      .localGet 2, .i32Const 4, .i32Add, .i32Load 2 0,
      .localGet 3, .i32Const 4, .i32Add, .i32Load 2 0,
      .call Deep.FuncId.level_is_geq_core,
      .localGet 2, .i32Const 8, .i32Add, .i32Load 2 0,
      .localGet 3, .i32Const 8, .i32Add, .i32Load 2 0,
      .call Deep.FuncId.level_is_geq_core,
      .i32And,
      .ifElse .empty [.i32Const 1, .ret] []
    ] [],
    .localGet 0, .localGet 3, .i32Const 4, .i32Add, .i32Load 2 0,
    .call Deep.FuncId.level_is_geq_core,
    .localGet 0, .localGet 3, .i32Const 8, .i32Add, .i32Load 2 0,
    .call Deep.FuncId.level_is_geq_core,
    .i32And,
    .ifElse .empty [.i32Const 1, .ret] []
  ] []
]

/-- Chunk 5: `Max` left-split and `IMax` left-reduction. -/
def geqCoreChunk5 : List Instr := [
  .localGet 4, .i32Const 2, .i32Eq,
  .ifElse .empty [
    .localGet 2, .i32Const 4, .i32Add, .i32Load 2 0, .localGet 1,
    .call Deep.FuncId.level_is_geq_core,
    .ifElse .empty [.i32Const 1, .ret] [],
    .localGet 2, .i32Const 8, .i32Add, .i32Load 2 0, .localGet 1,
    .call Deep.FuncId.level_is_geq_core, .ret
  ] [],
  .localGet 4, .i32Const 3, .i32Eq,
  .ifElse .empty [
    .localGet 2, .i32Const 8, .i32Add, .i32Load 2 0, .localGet 1,
    .call Deep.FuncId.level_is_geq_core, .ret
  ] []
]

/-- Chunk 6: Base/offset comparison + `o1 > 0` base & left `Succ^o1(max)` distribution + fallback `0`. -/
def geqCoreChunk6 : List Instr := [
  .localGet 0, .call Generated.FuncId.level_get_base, .localSet 6,
  .localGet 0, .call Generated.FuncId.level_get_offset, .localSet 8,
  .localGet 1, .call Generated.FuncId.level_get_base, .localSet 7,
  .localGet 1, .call Generated.FuncId.level_get_offset, .localSet 9,
  .localGet 6, .localGet 7, .i32Eq,
  .ifElse .empty [.localGet 8, .localGet 9, .i32GeU, .ret] [],
  .localGet 7, .i32Eqz,
  .ifElse .empty [
    .localGet 8, .localGet 9, .i32GeU,
    .ifElse .empty [.i32Const 1, .ret] []
  ] [],
  .localGet 8, .i32Const 0, .i32GtU,
  .ifElse .empty [
    .localGet 6, .localGet 1, .call Deep.FuncId.level_is_geq_core,
    .ifElse .empty [.i32Const 1, .ret] [],
    .i32Const 0x05000000, .localGet 6, .i32Const 4, .i32Shl, .i32Add, .localSet 10,
    .localGet 10, .i32Load 2 0, .i32Const 2, .i32Eq,
    .ifElse .empty [
      .localGet 10, .i32Const 4, .i32Add, .i32Load 2 0, .localGet 8, .call Deep.FuncId.level_mk_succ_n,
      .localGet 1, .call Deep.FuncId.level_is_geq_core,
      .ifElse .empty [.i32Const 1, .ret] [],
      .localGet 10, .i32Const 8, .i32Add, .i32Load 2 0, .localGet 8, .call Deep.FuncId.level_mk_succ_n,
      .localGet 1, .call Deep.FuncId.level_is_geq_core, .ret
    ] []
  ] [],
  .i32Const 0
]

def levelIsGeqCoreInstrs : List Instr :=
  geqCoreChunk1 ++ geqCoreChunk2 ++ geqCoreChunk3 ++ geqCoreChunk4 ++ geqCoreChunk5 ++ geqCoreChunk6

set_option maxRecDepth 4096 in
/-- Exact decoded AST of `$level_is_geq_core` (511 bytes) from `build/lean_kernel_wasi.wasm` (proved by `rfl`). -/
theorem decode_level_is_geq_core :
    Decode.decodeBody rawBody_level_is_geq_core = some {
      numLocals := 9
      instrs := levelIsGeqCoreInstrs
    } := by rfl

def levelIsGeqInstrs : List Instr := [
  .localGet 0, .localGet 1, .i32Eq,
  .ifElse .empty [.i32Const 1, .ret] [],
  .localGet 1, .i32Eqz,
  .ifElse .empty [.i32Const 1, .ret] [],
  .localGet 0, .call Deep.FuncId.level_normalize,
  .localGet 1, .call Deep.FuncId.level_normalize,
  .call Deep.FuncId.level_is_geq_core
]

/-- Exact decoded AST of `$level_is_geq` (32 bytes) from `build/lean_kernel_wasi.wasm` (proved by `rfl`). -/
theorem decode_level_is_geq :
    Decode.decodeBody rawBody_level_is_geq = some {
      numLocals := 0
      instrs := levelIsGeqInstrs
    } := by rfl

def levelIsEquivInstrs : List Instr := [
  .localGet 0, .localGet 1, .i32Eq,
  .ifElse .empty [.i32Const 1, .ret] [],
  .localGet 0, .call Deep.FuncId.level_normalize, .localSet 2,
  .localGet 1, .call Deep.FuncId.level_normalize, .localSet 3,
  .localGet 2, .localGet 3, .i32Eq,
  .ifElse .empty [.i32Const 1, .ret] [],
  .localGet 2, .localGet 3, .call Deep.FuncId.level_is_geq_core, .i32Eqz,
  .ifElse .empty [.i32Const 0, .ret] [],
  .localGet 3, .localGet 2, .call Deep.FuncId.level_is_geq_core
]

/-- Exact decoded AST of `$level_is_equiv` (57 bytes) from `build/lean_kernel_wasi.wasm` (proved by `rfl`). -/
theorem decode_level_is_equiv :
    Decode.decodeBody rawBody_level_is_equiv = some {
      numLocals := 2
      instrs := levelIsEquivInstrs
    } := by rfl

-- =============================================================================
-- 3. Wasm32 Operational Inversion Lemmas & Arena Extension
-- =============================================================================

private theorem boolToU32_ne_zero (b : Bool) : (boolToU32 b != 0) = b := by
  cases b <;> rfl

private theorem eff_add_zero (x : UInt32) : effectiveAddr x 0 = some x := by
  unfold effectiveAddr
  have hx : x.toNat < 2 ^ 32 := x.toBitVec.isLt
  have h0 : (0 : UInt32).toNat = 0 := rfl
  simp [h0, hx]

/-- Monotone extension of a `LevelArena` (new nodes may be allocated, existing nodes keep their denotation). -/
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
theorem byteEvalInstrs_append_elim {env : ModuleEnv} {xs ys : List Instr} :
    ∀ {fuel : Nat} {st : ByteState} {ctrl : Control} {st' : ByteState},
      byteEvalInstrs env fuel (xs ++ ys) st = .ok ctrl st' →
      (ctrl ≠ .normal ∧ byteEvalInstrs env fuel xs st = .ok ctrl st') ∨
      (∃ st1 f2, f2 ≤ fuel ∧
        byteEvalInstrs env fuel xs st = .ok .normal st1 ∧
        byteEvalInstrs env f2 ys st1 = .ok ctrl st') := by
  induction xs with
  | nil =>
    intro fuel st ctrl st' h
    cases fuel with
    | zero => simp [byteEvalInstrs] at h
    | succ f =>
      right
      exact ⟨st, f + 1, Nat.le_refl _, rfl, h⟩
  | cons i is ih =>
    intro fuel st ctrl st' h
    cases fuel with
    | zero => simp [byteEvalInstrs] at h
    | succ f =>
      simp only [List.cons_append, byteEvalInstrs] at h
      cases hi : byteEvalInstr env f i st with
      | trap msg => rw [hi] at h; cases h
      | ok c1 st1 =>
        rw [hi] at h
        cases c1 with
        | normal =>
          rcases ih h with ⟨hne, hev1⟩ | ⟨st2, f2, hf2, hev1, hev2⟩
          · left; exact ⟨hne, by simp [byteEvalInstrs, hi, hev1]⟩
          · right; exact ⟨st2, f2, by omega, by simp [byteEvalInstrs, hi, hev1], hev2⟩
        | br d =>
          cases h; left; exact ⟨(fun hc => by cases hc), by simp [byteEvalInstrs, hi]⟩
        | ret =>
          cases h; left; exact ⟨(fun hc => by cases hc), by simp [byteEvalInstrs, hi]⟩

/-- Single-instruction deterministic step inversion for `byteEvalInstrs`. -/
theorem byteEvalInstrs_step {env : ModuleEnv} {fuel : Nat} {i : Instr} {is : List Instr}
    {st st1 : ByteState} {ctrl : Control} {st' : ByteState}
    (hstep : ∀ f, byteEvalInstr env (f + 1) i st = .ok .normal st1)
    (h : byteEvalInstrs env fuel (i :: is) st = .ok ctrl st') :
    ∃ f, fuel = f + 2 ∧ byteEvalInstrs env (f + 1) is st1 = .ok ctrl st' := by
  cases fuel with
  | zero => simp [byteEvalInstrs] at h
  | succ f1 =>
    cases f1 with
    | zero => simp [byteEvalInstrs, byteEvalInstr] at h
    | succ f =>
      simp only [byteEvalInstrs, hstep f] at h
      exact ⟨f, rfl, h⟩

/-- Inversion for `byteEvalInstr` on `.call fidx`. -/
theorem byteEvalInstr_call_elim {env : ModuleEnv} {fuel fidx : Nat}
    {st : ByteState} {ctrl : Control} {st' : ByteState}
    (h : byteEvalInstr env fuel (.call fidx) st = .ok ctrl st') :
    ctrl = .normal ∧
    ∃ f spec body args callerStack ctrlC resSt retVals,
      fuel = f + 1 ∧
      env fidx = some spec ∧
      Decode.decodeBody spec.rawBytes = some body ∧
      popArgs spec.numParams st.stack = some (args, callerStack) ∧
      (ctrlC = .normal ∨ ctrlC = .ret) ∧
      byteEvalInstrs env f body.instrs
        { locals := initLocals args, globals := st.globals, mem := st.mem, stack := [] } = .ok ctrlC resSt ∧
      takeResults spec.numResults resSt.stack = some retVals ∧
      st' = { locals := st.locals, globals := resSt.globals, mem := resSt.mem, stack := retVals ++ callerStack } := by
  cases fuel with
  | zero => simp [byteEvalInstr] at h
  | succ f =>
    simp only [byteEvalInstr] at h
    cases henv : env fidx with
    | none => simp [henv] at h
    | some spec =>
      simp only [henv] at h
      cases hdec : Decode.decodeBody spec.rawBytes with
      | none => simp [hdec] at h
      | some body =>
        simp only [hdec] at h
        cases hpop : popArgs spec.numParams st.stack with
        | none => simp [hpop] at h
        | some pair =>
          rcases pair with ⟨args, callerStack⟩
          simp only [hpop] at h
          cases hev : byteEvalInstrs env f body.instrs
              { locals := initLocals args, globals := st.globals, mem := st.mem, stack := [] } with
          | trap _ => simp [hev] at h
          | ok ctrlC resSt =>
            simp only [hev] at h
            cases ctrlC with
            | br _ => cases h
            | normal =>
              cases htake : takeResults spec.numResults resSt.stack with
              | none => simp [htake] at h
              | some retVals =>
                simp only [htake] at h; cases h
                exact ⟨rfl, f, spec, body, args, callerStack, .normal, resSt, retVals,
                  by simp_all⟩
            | ret =>
              cases htake : takeResults spec.numResults resSt.stack with
              | none => simp [htake] at h
              | some retVals =>
                simp only [htake] at h; cases h
                exact ⟨rfl, f, spec, body, args, callerStack, .ret, resSt, retVals,
                  by simp_all⟩

/-- Inversion for `byteEvalInstrs` on a single `.call` followed by `is`. -/
theorem byteEvalInstrs_call_cons_elim {env : ModuleEnv} {fuel fidx : Nat} {is : List Instr}
    {st : ByteState} {ctrl : Control} {st' : ByteState}
    (h : byteEvalInstrs env fuel (.call fidx :: is) st = .ok ctrl st') :
    ∃ f st1, fuel = f + 1 ∧
      byteEvalInstr env f (.call fidx) st = .ok .normal st1 ∧
      byteEvalInstrs env f is st1 = .ok ctrl st' := by
  cases fuel with
  | zero => simp [byteEvalInstrs] at h
  | succ f =>
    simp only [byteEvalInstrs] at h
    cases hc : byteEvalInstr env f (.call fidx) st with
    | trap _ => simp [hc] at h
    | ok c1 st1 =>
      obtain ⟨rfl, _⟩ := byteEvalInstr_call_elim hc
      simp only [hc] at h
      exact ⟨f, st1, rfl, hc, h⟩

/-- Inversion for `byteEvalInstrs` on `.ifElse .empty thenBody [] :: is` with condition `c` on stack. -/
theorem byteEvalInstrs_ifEmpty_elim {env : ModuleEnv} {fuel : Nat} {thenBody is : List Instr}
    {locs gls : Nat → UInt32} {mem : ByteMem} {c : UInt32} {rest : List UInt32}
    {ctrl : Control} {st' : ByteState}
    (h : byteEvalInstrs env fuel (.ifElse .empty thenBody [] :: is)
      { locals := locs, globals := gls, mem := mem, stack := c :: rest } = .ok ctrl st') :
    (c ≠ 0 ∧ ∃ f, fuel = f + 2 ∧
      ((∃ st1, (byteEvalInstrs env f thenBody { locals := locs, globals := gls, mem := mem, stack := rest } = .ok .normal st1 ∨
                byteEvalInstrs env f thenBody { locals := locs, globals := gls, mem := mem, stack := rest } = .ok (.br 0) st1) ∧
               byteEvalInstrs env (f + 1) is st1 = .ok ctrl st') ∨
       (ctrl = .ret ∧ byteEvalInstrs env f thenBody { locals := locs, globals := gls, mem := mem, stack := rest } = .ok .ret st') ∨
       (∃ d, ctrl = .br d ∧ byteEvalInstrs env f thenBody { locals := locs, globals := gls, mem := mem, stack := rest } = .ok (.br (d + 1)) st'))) ∨
    (c = 0 ∧ ∃ f, fuel = f + 2 ∧
      byteEvalInstrs env (f + 1) is { locals := locs, globals := gls, mem := mem, stack := rest } = .ok ctrl st') := by
  cases fuel with
  | zero => simp [byteEvalInstrs] at h
  | succ f1 =>
    cases f1 with
    | zero => simp [byteEvalInstrs, byteEvalInstr] at h
    | succ f =>
      by_cases hc : c = 0
      · subst hc
        have hcb : ((0 : UInt32) != 0) = false := rfl
        simp only [byteEvalInstrs, byteEvalInstr, hcb, Bool.false_eq_true, ↓reduceIte] at h
        cases f with
        | zero => simp [byteEvalInstrs] at h
        | succ f' =>
          simp only [byteEvalInstrs] at h
          exact Or.inr ⟨rfl, f' + 1, rfl, h⟩
      · have hcb : (c != 0) = true := bne_iff_ne.mpr hc
        simp only [byteEvalInstrs, byteEvalInstr, hcb, ↓reduceIte] at h
        left
        refine ⟨hc, f, rfl, ?_⟩
        cases ht : byteEvalInstrs env f thenBody { locals := locs, globals := gls, mem := mem, stack := rest } with
        | trap _ => rw [ht] at h; cases h
        | ok ct st1 =>
          rw [ht] at h
          cases ct with
          | normal => exact Or.inl ⟨st1, Or.inl rfl, h⟩
          | br d =>
            cases d with
            | zero => exact Or.inl ⟨st1, Or.inr rfl, h⟩
            | succ d' => cases h; exact Or.inr (Or.inr ⟨d', rfl, rfl⟩)
          | ret => cases h; exact Or.inr (Or.inl ⟨rfl, rfl⟩)

/-- Fuel monotonicity of Wasm32 evaluation: if an instruction/sequence succeeds at fuel `f1`,
    it produces the exact same `.ok ctrl st'` at any fuel `f2 ≥ f1`. -/
theorem eval_fuel_mono (env : ModuleEnv) :
    ∀ (f1 : Nat),
      (∀ (i : Instr) (st : ByteState) (ctrl : Control) (st' : ByteState) (f2 : Nat),
        f1 ≤ f2 → byteEvalInstr env f1 i st = .ok ctrl st' → byteEvalInstr env f2 i st = .ok ctrl st') ∧
      (∀ (is : List Instr) (st : ByteState) (ctrl : Control) (st' : ByteState) (f2 : Nat),
        f1 ≤ f2 → byteEvalInstrs env f1 is st = .ok ctrl st' → byteEvalInstrs env f2 is st = .ok ctrl st')
  | 0 => ⟨fun _ _ _ _ _ _ h => by simp [byteEvalInstr] at h,
          fun _ _ _ _ _ _ h => by simp [byteEvalInstrs] at h⟩
  | f1 + 1 => by
    have ⟨ihI, ihIs⟩ := eval_fuel_mono env f1
    constructor
    · intro i st ctrl st' f2 hle h
      obtain ⟨f2', rfl⟩ : ∃ f2', f2 = f2' + 1 := ⟨f2 - 1, by omega⟩
      have hle' : f1 ≤ f2' := by omega
      cases i with
      | nop | unreachable | drop | select | ret | br _ | brIf _
      | localGet _ | localSet _ | localTee _ | globalGet _ | globalSet _
      | i32Const _ | i64Const _
      | i32Load _ _ | i64Load _ _ | i32Load8U _ _
      | i32Store _ _ | i64Store _ _ | i32Store8 _ _ | memoryCopy | memoryFill
      | i32Eqz | i32Eq | i32Ne | i32LtS | i32LtU | i32GtS | i32GtU
      | i32LeS | i32LeU | i32GeS | i32GeU | i64Eq | i64Ne
      | i32Add | i32Sub | i32Mul
      | i32And | i32Or | i32Xor | i32Shl | i32ShrS | i32ShrU
      | i64Or | i64Shl | i64ExtendI32U =>
        simpa [byteEvalInstr] using h
      | block bt body =>
        simp only [byteEvalInstr] at h ⊢
        cases hb : byteEvalInstrs env f1 body st with
        | trap _ => rw [hb] at h; cases h
        | ok c1 st1 =>
          rw [hb] at h
          rw [ihIs body st c1 st1 f2' hle' hb]
          exact h
      | loop bt body =>
        simp only [byteEvalInstr] at h ⊢
        cases hb : byteEvalInstrs env f1 body st with
        | trap _ => rw [hb] at h; cases h
        | ok c1 st1 =>
          rw [hb] at h
          rw [ihIs body st c1 st1 f2' hle' hb]
          cases c1 with
          | normal => exact h
          | br d =>
            cases d with
            | zero => exact ihI (.loop bt body) st1 ctrl st' f2' hle' h
            | succ d' => exact h
          | ret => exact h
      | ifElse bt thenBody elseBody =>
        simp only [byteEvalInstr] at h ⊢
        cases hs : st.stack with
        | nil => rw [hs] at h; cases h
        | cons c rest =>
          rw [hs] at h
          dsimp only at h ⊢
          cases hb : byteEvalInstrs env f1 (if (c != 0) = true then thenBody else elseBody) { st with stack := rest } with
          | trap _ => rw [hb] at h; cases h
          | ok c1 st1 =>
            rw [hb] at h
            rw [ihIs _ _ c1 st1 f2' hle' hb]
            exact h
      | call fidx =>
        simp only [byteEvalInstr] at h ⊢
        cases henv : env fidx with
        | none => simp [henv] at h
        | some spec =>
          simp only [henv] at h ⊢
          cases hdec : Decode.decodeBody spec.rawBytes with
          | none => simp [hdec] at h
          | some body =>
            simp only [hdec] at h ⊢
            cases hpop : popArgs spec.numParams st.stack with
            | none => simp [hpop] at h
            | some pair =>
              rcases pair with ⟨args, callerStack⟩
              simp only [hpop] at h ⊢
              cases hb : byteEvalInstrs env f1 body.instrs
                  { locals := initLocals args, globals := st.globals, mem := st.mem, stack := [] } with
              | trap _ => simp [hb] at h
              | ok c1 st1 =>
                simp only [hb] at h
                rw [ihIs _ _ c1 st1 f2' hle' hb]
                exact h
      | callIndirect _ tableIdx =>
        simp only [byteEvalInstr] at h ⊢
        cases hstk : st.stack with
        | nil => simp [hstk] at h
        | cons slot stkAfterSlot =>
          simp only [hstk] at h ⊢
          cases henv : env (tableSlotKey tableIdx slot.toNat) with
          | none => simp [henv] at h
          | some spec =>
            simp only [henv] at h ⊢
            cases hdec : Decode.decodeBody spec.rawBytes with
            | none => simp [hdec] at h
            | some body =>
              simp only [hdec] at h ⊢
              cases hpop : popArgs spec.numParams stkAfterSlot with
              | none => simp [hpop] at h
              | some pair =>
                rcases pair with ⟨args, callerStack⟩
                simp only [hpop] at h ⊢
                cases hb : byteEvalInstrs env f1 body.instrs
                    { locals := initLocals args, globals := st.globals, mem := st.mem, stack := [] } with
                | trap _ => simp [hb] at h
                | ok c1 st1 =>
                  simp only [hb] at h
                  rw [ihIs _ _ c1 st1 f2' hle' hb]
                  exact h
    · intro is st ctrl st' f2 hle h
      obtain ⟨f2', rfl⟩ : ∃ f2', f2 = f2' + 1 := ⟨f2 - 1, by omega⟩
      have hle' : f1 ≤ f2' := by omega
      cases is with
      | nil => simpa [byteEvalInstrs] using h
      | cons i rest =>
        simp only [byteEvalInstrs] at h ⊢
        cases hi : byteEvalInstr env f1 i st with
        | trap _ => rw [hi] at h; cases h
        | ok c1 st1 =>
          rw [hi] at h
          rw [ihI i st c1 st1 f2' hle' hi]
          cases c1 with
          | normal => exact ihIs rest st1 ctrl st' f2' hle' h
          | br _ | ret => exact h

theorem byteEvalInstr_fuel_mono {env : ModuleEnv} {f1 f2 : Nat} {i : Instr} {st : ByteState} {ctrl : Control} {st' : ByteState}
    (hle : f1 ≤ f2) (h : byteEvalInstr env f1 i st = .ok ctrl st') :
    byteEvalInstr env f2 i st = .ok ctrl st' :=
  (eval_fuel_mono env f1).1 i st ctrl st' f2 hle h

theorem byteEvalInstrs_fuel_mono {env : ModuleEnv} {f1 f2 : Nat} {is : List Instr} {st : ByteState} {ctrl : Control} {st' : ByteState}
    (hle : f1 ≤ f2) (h : byteEvalInstrs env f1 is st = .ok ctrl st') :
    byteEvalInstrs env f2 is st = .ok ctrl st' :=
  (eval_fuel_mono env f1).2 is st ctrl st' f2 hle h

/-- Deterministic uniqueness of `byteEvalInstrs` across different fuel levels. -/
theorem byteEvalInstrs_det {env : ModuleEnv} {f1 f2 : Nat} {is : List Instr} {st : ByteState}
    {c1 c2 : Control} {st1 st2 : ByteState}
    (h1 : byteEvalInstrs env f1 is st = .ok c1 st1)
    (h2 : byteEvalInstrs env f2 is st = .ok c2 st2) :
    c1 = c2 ∧ st1 = st2 := by
  have h1' := byteEvalInstrs_fuel_mono (Nat.le_max_left f1 f2) h1
  have h2' := byteEvalInstrs_fuel_mono (Nat.le_max_right f1 f2) h2
  rw [h1'] at h2'
  injection h2' with hc hs
  exact ⟨hc, hs⟩

-- =============================================================================
-- 4. Arbitrary-Fuel Soundness of `$level_get_base` & `$level_get_offset`
-- =============================================================================

/-- Arbitrary-fuel soundness of the `$level_get_base` loop (works for ANY `env` and ANY `fuel`). -/
theorem eval_level_get_base_loop_sound (env : ModuleEnv) (mem : ByteMem) (A : LevelArena mem) :
    ∀ fuel (st : ByteState) ctrl st',
      st.mem = mem → st.stack = [] → A.valid (st.locals 0) →
      byteEvalInstr env fuel (.loop .empty levelGetBaseLoopBody) st = .ok ctrl st' →
      ctrl = .normal ∧ st'.mem = mem ∧ st'.globals = st.globals ∧ st'.stack = [] ∧
      A.valid (st'.locals 0) ∧ A.denote (st'.locals 0) = (A.denote (st.locals 0)).base := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ h; simp [byteEvalInstr] at h
  | succ f ih =>
    intro st ctrl st' hm hstk hval h
    rcases st with ⟨locs, gls, m, stk⟩
    dsimp only at hm hstk hval
    cases hm; cases hstk
    have hbd := A.valid_bound (locs 0) hval
    have hld0 := levelAddr_load0 mem (locs 0) A.mem_ok hbd
    have hspec := A.node_spec (locs 0) hval
    simp only [byteEvalInstr] at h
    cases hb : byteEvalInstrs env f levelGetBaseLoopBody { locals := locs, globals := gls, mem := mem, stack := [] } with
    | trap _ => rw [hb] at h; cases h
    | ok cb stb =>
      rw [hb] at h
      cases hden : A.denote (locs 0) with
      | succ inner =>
        rw [hden] at hspec
        obtain ⟨htag, hva, hda⟩ := hspec
        have hld4 := levelAddr_load4 mem (locs 0) A.mem_ok hbd
        have hld0' : mem.load32 ((0x05000000 : UInt32) + (locs 0 <<< (4 &&& 31))) = some 1 := htag ▸ hld0
        have hld4' : mem.load32 ((0x05000000 : UInt32) + (locs 0 <<< (4 &&& 31)) + 4) =
            some (mem.read32 (levelAddr (locs 0) + 4)) := hld4
        have hdet : byteEvalInstrs env 20 levelGetBaseLoopBody
            { locals := locs, globals := gls, mem := mem, stack := [] } =
            .ok (.br 0) {
              locals := setAt (setAt locs 1 (levelAddr (locs 0))) 0 (mem.read32 (levelAddr (locs 0) + 4)),
              globals := gls, mem := mem, stack := [] } := by
          unfold levelGetBaseLoopBody
          simp only [byteEvalInstrs, byteEvalInstr, setAt, beq_self_eq_true, ↓reduceIte,
            eff_add_zero, hld0', hld4', boolToU32_ne_zero]
          rfl
        obtain ⟨rfl, rfl⟩ := byteEvalInstrs_det hb hdet
        have hrec := ih _ ctrl st' rfl rfl (by simp only [setAt, beq_self_eq_true, ↓reduceIte]; exact hva) h
        obtain ⟨hc, hm', hg', hs', hv', hd'⟩ := hrec
        refine ⟨hc, hm', hg', hs', hv', ?_⟩
        rw [hd']
        simp only [setAt, beq_self_eq_true, ↓reduceIte, hda, hden, MathLevel.base]
      | zero | max _ _ | imax _ _ | param _ =>
        rw [hden] at hspec
        have htagNe : mem.read32 (levelAddr (locs 0)) ≠ 1 := by
          try (rw [hspec]; decide)
          try (rw [hspec.1]; decide)
        have hbeqF : (mem.read32 (levelAddr (locs 0)) == 1) = false :=
          beq_eq_false_iff_ne.mpr htagNe
        have hld0' : mem.load32 ((0x05000000 : UInt32) + (locs 0 <<< (4 &&& 31))) =
            some (mem.read32 (levelAddr (locs 0))) := hld0
        have hdet : byteEvalInstrs env 20 levelGetBaseLoopBody
            { locals := locs, globals := gls, mem := mem, stack := [] } =
            .ok .normal { locals := setAt locs 1 (levelAddr (locs 0)), globals := gls, mem := mem, stack := [] } := by
          unfold levelGetBaseLoopBody
          simp only [byteEvalInstrs, byteEvalInstr, setAt, beq_self_eq_true, ↓reduceIte,
            eff_add_zero, hld0', hbeqF, boolToU32_ne_zero]
          rfl
        obtain ⟨rfl, rfl⟩ := byteEvalInstrs_det hb hdet
        cases h
        refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
        · simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; exact hval
        · simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hden, MathLevel.base]

/-- Arbitrary-fuel soundness of the `$level_get_offset` loop (works for ANY `env` and ANY `fuel`). -/
theorem eval_level_get_offset_loop_sound (env : ModuleEnv) (mem : ByteMem) (A : LevelArena mem) :
    ∀ fuel (st : ByteState) ctrl st',
      st.mem = mem → st.stack = [] → A.valid (st.locals 0) →
      (st.locals 2).toNat + (A.denote (st.locals 0)).succOffset < 2 ^ 32 →
      byteEvalInstr env fuel (.loop .empty levelGetOffsetLoopBody) st = .ok ctrl st' →
      ctrl = .normal ∧ st'.mem = mem ∧ st'.globals = st.globals ∧ st'.stack = [] ∧
      (st'.locals 2).toNat = (st.locals 2).toNat + (A.denote (st.locals 0)).succOffset := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ h; simp [byteEvalInstr] at h
  | succ f ih =>
    intro st ctrl st' hm hstk hval hlt h
    rcases st with ⟨locs, gls, m, stk⟩
    dsimp only at hm hstk hval hlt
    cases hm; cases hstk
    have hbd := A.valid_bound (locs 0) hval
    have hld0 := levelAddr_load0 mem (locs 0) A.mem_ok hbd
    have hspec := A.node_spec (locs 0) hval
    simp only [byteEvalInstr] at h
    cases hb : byteEvalInstrs env f levelGetOffsetLoopBody { locals := locs, globals := gls, mem := mem, stack := [] } with
    | trap _ => rw [hb] at h; cases h
    | ok cb stb =>
      rw [hb] at h
      cases hden : A.denote (locs 0) with
      | succ inner =>
        rw [hden] at hspec
        obtain ⟨htag, hva, hda⟩ := hspec
        have hld4 := levelAddr_load4 mem (locs 0) A.mem_ok hbd
        have hld0' : mem.load32 ((0x05000000 : UInt32) + (locs 0 <<< (4 &&& 31))) = some 1 := htag ▸ hld0
        have hld4' : mem.load32 ((0x05000000 : UInt32) + (locs 0 <<< (4 &&& 31)) + 4) =
            some (mem.read32 (levelAddr (locs 0) + 4)) := hld4
        let stNext : ByteState := {
          locals := setAt (setAt (setAt locs 1 (levelAddr (locs 0))) 0
              (mem.read32 (levelAddr (locs 0) + 4))) 2 (locs 2 + 1)
          globals := gls, mem := mem, stack := [] }
        have hdet : byteEvalInstrs env 26 levelGetOffsetLoopBody
            { locals := locs, globals := gls, mem := mem, stack := [] } = .ok (.br 0) stNext := by
          unfold levelGetOffsetLoopBody
          simp only [byteEvalInstrs, byteEvalInstr, setAt, beq_self_eq_true, ↓reduceIte,
            eff_add_zero, hld0', hld4', boolToU32_ne_zero]
          rfl
        obtain ⟨rfl, rfl⟩ := byteEvalInstrs_det hb hdet
        rw [hden, MathLevel.succOffset] at hlt
        have hadd1 : (locs 2 + 1).toNat = (locs 2).toNat + 1 := by
          rw [UInt32.toNat_add]; have h1 : (1 : UInt32).toNat = 1 := rfl
          rw [h1, Nat.mod_eq_of_lt (by omega)]
        have hrec := ih stNext ctrl st' rfl rfl
          (by simp only [stNext, setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; exact hva)
          (by simp only [stNext, setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hda, hadd1]; omega)
          h
        obtain ⟨hc, hm', hg', hs', hl2'⟩ := hrec
        refine ⟨hc, hm', hg', hs', ?_⟩
        simp only [stNext, setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hda, hadd1] at hl2'
        simp only [hden, MathLevel.succOffset]; omega
      | zero | max _ _ | imax _ _ | param _ =>
        rw [hden] at hspec
        have htagNe : mem.read32 (levelAddr (locs 0)) ≠ 1 := by
          try (rw [hspec]; decide)
          try (rw [hspec.1]; decide)
        have hbeqF : (mem.read32 (levelAddr (locs 0)) == 1) = false :=
          beq_eq_false_iff_ne.mpr htagNe
        have hld0' : mem.load32 ((0x05000000 : UInt32) + (locs 0 <<< (4 &&& 31))) =
            some (mem.read32 (levelAddr (locs 0))) := hld0
        have hdet : byteEvalInstrs env 26 levelGetOffsetLoopBody
            { locals := locs, globals := gls, mem := mem, stack := [] } =
            .ok .normal { locals := setAt locs 1 (levelAddr (locs 0)), globals := gls, mem := mem, stack := [] } := by
          unfold levelGetOffsetLoopBody
          simp only [byteEvalInstrs, byteEvalInstr, setAt, beq_self_eq_true, ↓reduceIte,
            eff_add_zero, hld0', hbeqF, boolToU32_ne_zero]
          rfl
        obtain ⟨rfl, rfl⟩ := byteEvalInstrs_det hb hdet
        cases h
        refine ⟨rfl, rfl, rfl, rfl, ?_⟩
        simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hden, MathLevel.succOffset, Nat.add_zero]

/-- Arbitrary-fuel call soundness of `$level_get_base`. -/
theorem eval_level_get_base_call_sound {env : ModuleEnv}
    (h_base : env Generated.FuncId.level_get_base =
      some { numParams := 1, numResults := 1, rawBytes := Generated.rawBody_level_get_base })
    {fuel : Nat} {locs gls : Nat → UInt32} {mem : ByteMem} (A : LevelArena mem)
    {l : UInt32} {rest : List UInt32} {ctrl : Control} {st' : ByteState}
    (hl : A.valid l)
    (h : byteEvalInstr env fuel (.call Generated.FuncId.level_get_base)
      { locals := locs, globals := gls, mem := mem, stack := l :: rest } = .ok ctrl st') :
    ctrl = .normal ∧ st'.locals = locs ∧ st'.globals = gls ∧ st'.mem = mem ∧
    ∃ base, st'.stack = base :: rest ∧ A.valid base ∧ A.denote base = (A.denote l).base := by
  obtain ⟨rfl, f, spec, body, args, callerStack, ctrlC, resSt, retVals,
    _, henv, hdec, hpop, hctrlC, hev, htake, rfl⟩ := byteEvalInstr_call_elim h
  rw [h_base] at henv; cases henv
  rw [decode_level_get_base] at hdec; cases hdec
  simp only [popArgs, List.nil_append] at hpop; cases hpop
  cases f with
  | zero => simp [byteEvalInstrs] at hev
  | succ f1 =>
    simp only [byteEvalInstrs] at hev
    cases hlp : byteEvalInstr env f1 (.loop .empty levelGetBaseLoopBody)
        { locals := initLocals [l], globals := gls, mem := mem, stack := [] } with
    | trap _ => rw [hlp] at hev; cases hev
    | ok c1 st1 =>
      rw [hlp] at hev
      obtain ⟨rfl, hm1, hg1, hs1, hv1, hd1⟩ := eval_level_get_base_loop_sound env mem A f1 _ c1 st1 rfl rfl hl hlp
      cases f1 with
      | zero => simp [byteEvalInstrs] at hev
      | succ f2 =>
        cases f2 with
        | zero => simp [byteEvalInstrs, byteEvalInstr] at hev
        | succ f3 =>
          simp only [byteEvalInstrs, byteEvalInstr, hs1] at hev
          cases hev
          simp only [takeResults, Option.some.injEq] at htake
          subst htake
          exact ⟨rfl, rfl, hg1, hm1, st1.locals 0, rfl, hv1, hd1⟩

/-- Arbitrary-fuel call soundness of `$level_get_offset`. -/
theorem eval_level_get_offset_call_sound {env : ModuleEnv}
    (h_off : env Generated.FuncId.level_get_offset =
      some { numParams := 1, numResults := 1, rawBytes := Generated.rawBody_level_get_offset })
    {fuel : Nat} {locs gls : Nat → UInt32} {mem : ByteMem} (A : LevelArena mem)
    {l : UInt32} {rest : List UInt32} {ctrl : Control} {st' : ByteState}
    (hl : A.valid l)
    (h : byteEvalInstr env fuel (.call Generated.FuncId.level_get_offset)
      { locals := locs, globals := gls, mem := mem, stack := l :: rest } = .ok ctrl st') :
    ctrl = .normal ∧ st'.locals = locs ∧ st'.globals = gls ∧ st'.mem = mem ∧
    ∃ off, st'.stack = off :: rest ∧ off.toNat = (A.denote l).succOffset := by
  obtain ⟨rfl, f, spec, body, args, callerStack, ctrlC, resSt, retVals,
    _, henv, hdec, hpop, hctrlC, hev, htake, rfl⟩ := byteEvalInstr_call_elim h
  rw [h_off] at henv; cases henv
  rw [decode_level_get_offset] at hdec; cases hdec
  simp only [popArgs, List.nil_append] at hpop; cases hpop
  cases f with
  | zero => simp [byteEvalInstrs] at hev
  | succ f1 =>
    simp only [byteEvalInstrs] at hev
    cases hlp : byteEvalInstr env f1 (.loop .empty levelGetOffsetLoopBody)
        { locals := initLocals [l], globals := gls, mem := mem, stack := [] } with
    | trap _ => rw [hlp] at hev; cases hev
    | ok c1 st1 =>
      rw [hlp] at hev
      have hlt0 : (initLocals [l] 2).toNat + (A.denote l).succOffset < 2 ^ 32 := by
        have h0 : (initLocals [l] 2).toNat = 0 := rfl
        have hbound := LevelArena.succOffset_lt A l hl
        unfold Kernel.levelMaxEntries at hbound
        omega
      obtain ⟨rfl, hm1, hg1, hs1, ho1⟩ :=
        eval_level_get_offset_loop_sound env mem A f1 _ c1 st1 rfl rfl hl hlt0 hlp
      cases f1 with
      | zero => simp [byteEvalInstrs] at hev
      | succ f2 =>
        cases f2 with
        | zero => simp [byteEvalInstrs, byteEvalInstr] at hev
        | succ f3 =>
          simp only [byteEvalInstrs, byteEvalInstr, hs1] at hev
          cases hev
          simp only [takeResults, Option.some.injEq] at htake
          subst htake
          have h0 : (initLocals [l] 2).toNat = 0 := rfl
          rw [h0, Nat.zero_add] at ho1
          exact ⟨rfl, rfl, hg1, hm1, st1.locals 2, rfl, ho1⟩

-- =============================================================================
-- 5. `LevelOrderEnv` & Chunk-by-Chunk Soundness of `$level_is_geq_core`
-- =============================================================================

end Proofs.LevelOrder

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

open Wasm Kernel Generated Generated.Deep Proofs.SetError Proofs.LevelZero Proofs.LevelAlgebra

/--
  Exact decoded AST of `$level_mk_succ_n` (30 bytes) from `rawBody_level_mk_succ_n` (proved by `rfl`).
-/
def levelMkSuccNLoopBody : List Instr := [
  .localGet 1, .i32Eqz, .brIf 1,
  .localGet 0, .call Deep.FuncId.level_mk_succ, .localSet 0,
  .localGet 1, .i32Const 1, .i32Sub, .localSet 1,
  .br 0
]

def levelMkSuccNInstrs : List Instr := [
  .block .empty [.loop .empty levelMkSuccNLoopBody],
  .localGet 0
]

theorem decode_level_mk_succ_n :
    Decode.decodeBody rawBody_level_mk_succ_n = some {
      numLocals := 0
      instrs := levelMkSuccNInstrs
    } := by rfl

/--
  Module environment contract for verifying `$level_is_geq_core`, `$level_is_geq`, and `$level_is_equiv`:
  - Uses the EXACT raw Wasm32 bytecode of `$level_is_geq_core`, `$level_is_geq`, `$level_is_equiv`,
    `$level_get_base`, `$level_get_offset`, AND `$level_mk_succ_n` from `build/lean_kernel_wasi.wasm`.
  - `$level_mk_succ_n` is discharged directly from its 30-byte bytecode via `LevelOrderEnv.h_mk_succ_n`,
    leaving only the two arena-allocating primitives (`$level_mk_succ` and `$level_normalize`) as
    explicitly tracked callee contracts (see `verify/OBLIGATIONS.md`).
-/
structure LevelOrderEnv (env : ModuleEnv) : Prop where
  h_geq_core : env Deep.FuncId.level_is_geq_core =
    some { numParams := 2, numResults := 1, rawBytes := rawBody_level_is_geq_core }
  h_geq : env Deep.FuncId.level_is_geq =
    some { numParams := 2, numResults := 1, rawBytes := rawBody_level_is_geq }
  h_equiv : env Deep.FuncId.level_is_equiv =
    some { numParams := 2, numResults := 1, rawBytes := rawBody_level_is_equiv }
  h_get_base : env Generated.FuncId.level_get_base =
    some { numParams := 1, numResults := 1, rawBytes := Generated.rawBody_level_get_base }
  h_get_offset : env Generated.FuncId.level_get_offset =
    some { numParams := 1, numResults := 1, rawBytes := Generated.rawBody_level_get_offset }
  h_mk_succ_n_code : env Deep.FuncId.level_mk_succ_n =
    some { numParams := 2, numResults := 1, rawBytes := rawBody_level_mk_succ_n }
  h_mk_succ : ∀ fuel locs gls mem (A : LevelArena mem) l rest ctrl st',
    A.valid l →
    byteEvalInstr env fuel (.call Deep.FuncId.level_mk_succ)
      { locals := locs, globals := gls, mem := mem, stack := l :: rest } = .ok ctrl st' →
    ctrl = .normal ∧ st'.locals = locs ∧
    ∃ (res : UInt32) (A' : LevelArena st'.mem),
      st'.stack = res :: rest ∧ ArenaExtends A A' ∧
      A'.valid res ∧ A'.denote res = .succ (A.denote l)
  h_normalize : ∀ fuel locs gls mem (A : LevelArena mem) l rest ctrl st',
    A.valid l →
    byteEvalInstr env fuel (.call Deep.FuncId.level_normalize)
      { locals := locs, globals := gls, mem := mem, stack := l :: rest } = .ok ctrl st' →
    ctrl = .normal ∧ st'.locals = locs ∧
    ∃ (res : UInt32) (A' : LevelArena st'.mem),
      st'.stack = res :: rest ∧ ArenaExtends A A' ∧
      A'.valid res ∧ (A'.denote res).equiv (A.denote l)

private theorem mathLevel_addSucc_succ (l : MathLevel) (n : Nat) :
    (MathLevel.succ l).addSucc n = l.addSucc (n + 1) := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [MathLevel.addSucc, ih]

/--
  Discharged loop soundness for `$level_mk_succ_n` directly over its real 30-byte bytecode:
  every terminating execution of the loop in `$level_mk_succ_n` extends `LevelArena` and
  computes `(A.denote (st.locals 0)).addSucc (st.locals 1).toNat`.
-/
private theorem eval_level_mk_succ_n_loop_sound {env : ModuleEnv} (H : LevelOrderEnv env) :
    ∀ fuel st (A : LevelArena st.mem) ctrl st',
      st.stack = [] →
      A.valid (st.locals 0) →
      byteEvalInstr env fuel (.loop .empty levelMkSuccNLoopBody) st = .ok ctrl st' →
      ctrl = .br 0 ∧ st'.stack = [] ∧
      ∃ (A' : LevelArena st'.mem),
        ArenaExtends A A' ∧ A'.valid (st'.locals 0) ∧
        A'.denote (st'.locals 0) = (A.denote (st.locals 0)).addSucc (st.locals 1).toNat := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ h; simp [byteEvalInstr] at h
  | succ f ih =>
    intro st A ctrl st' hstk hval hloop
    simp only [byteEvalInstr] at hloop
    -- Unroll the loop body: [.localGet 1, .i32Eqz, .brIf 1, ...]
    have hbody : ∀ {cb stb},
        byteEvalInstrs env f levelMkSuccNLoopBody st = .ok cb stb →
        (st.locals 1 = 0 ∧ cb = .br 1 ∧ stb = st) ∨
        (st.locals 1 ≠ 0 ∧ cb = .br 0 ∧ stb.stack = [] ∧
         ∃ (res : UInt32) (A1 : LevelArena stb.mem),
           stb.locals 0 = res ∧ stb.locals 1 = st.locals 1 - 1 ∧
           ArenaExtends A A1 ∧ A1.valid res ∧ A1.denote res = .succ (A.denote (st.locals 0))) := by
      intro cb stb h
      cases st with | mk locs gls mem stk =>
      simp only at hstk hval h ⊢; subst hstk
      have hpre1 : byteEvalInstrs env 6 [.localGet 1, .i32Eqz]
          { locals := locs, globals := gls, mem := mem, stack := [] } =
          .ok .normal { locals := locs, globals := gls, mem := mem, stack := [boolToU32 (locs 1 == 0)] } := rfl
      have hstep1 : ∀ f0, byteEvalInstr env (f0 + 1) (.localGet 1)
          { locals := locs, globals := gls, mem := mem, stack := [] } =
          .ok .normal { locals := locs, globals := gls, mem := mem, stack := [locs 1] } := fun _ => rfl
      obtain ⟨f1, _, h1⟩ := byteEvalInstrs_step hstep1 h
      have hstep2 : ∀ f0, byteEvalInstr env (f0 + 1) .i32Eqz
          { locals := locs, globals := gls, mem := mem, stack := [locs 1] } =
          .ok .normal { locals := locs, globals := gls, mem := mem, stack := [boolToU32 (locs 1 == 0)] } := fun _ => rfl
      obtain ⟨f2, _, h2⟩ := byteEvalInstrs_step hstep2 h1
      by_cases h0 : locs 1 = 0
      · have hbr : ∀ f0, byteEvalInstr env (f0 + 1) (.brIf 1)
            { locals := locs, globals := gls, mem := mem, stack := [boolToU32 (locs 1 == 0)] } =
            .ok (.br 1) { locals := locs, globals := gls, mem := mem, stack := [] } := by
          intro _; simp [byteEvalInstr, h0, boolToU32]
        cases f2 with
        | zero => simp [byteEvalInstrs, byteEvalInstr] at h2
        | succ f2' =>
          simp only [byteEvalInstrs, hbr, ByteEvalResult.ok.injEq] at h2
          exact Or.inl ⟨h0, h2.1.symm, h2.2.symm⟩
      · have hbeq : (locs 1 == 0) = false := beq_false_of_ne h0
        have hnbr : ∀ f0, byteEvalInstr env (f0 + 1) (.brIf 1)
            { locals := locs, globals := gls, mem := mem, stack := [boolToU32 (locs 1 == 0)] } =
            .ok .normal { locals := locs, globals := gls, mem := mem, stack := [] } := by
          intro _; simp [byteEvalInstr, hbeq, boolToU32]
        obtain ⟨f3, _, h3⟩ := byteEvalInstrs_step hnbr h2
        have hget0 : ∀ f0, byteEvalInstr env (f0 + 1) (.localGet 0)
            { locals := locs, globals := gls, mem := mem, stack := [] } =
            .ok .normal { locals := locs, globals := gls, mem := mem, stack := [locs 0] } := fun _ => rfl
        obtain ⟨f4, _, h4⟩ := byteEvalInstrs_step hget0 h3
        simp only [byteEvalInstrs] at h4
        cases hcall : byteEvalInstr env f4 (.call Deep.FuncId.level_mk_succ)
            { locals := locs, globals := gls, mem := mem, stack := [locs 0] } with
        | trap _ => simp [hcall] at h4
        | ok cc stc =>
          obtain ⟨rfl, hlocc, res', A1', hstkc, hext1, hval1, hden1⟩ :=
            H.h_mk_succ f4 locs gls mem A (locs 0) [] cc stc hval hcall
          simp only [hcall] at h4
          cases stc with | mk locsc glsc memc stkc =>
          simp only at hlocc hstkc; rw [hlocc, hstkc] at h4
          have hset0 : ∀ f0, byteEvalInstr env (f0 + 1) (.localSet 0)
              { locals := locs, globals := glsc, mem := memc, stack := [res'] } =
              .ok .normal { locals := setAt locs 0 res', globals := glsc, mem := memc, stack := [] } := fun _ => rfl
          obtain ⟨f5, _, h5⟩ := byteEvalInstrs_step hset0 h4
          have hget1 : ∀ f0, byteEvalInstr env (f0 + 1) (.localGet 1)
              { locals := setAt locs 0 res', globals := glsc, mem := memc, stack := [] } =
              .ok .normal { locals := setAt locs 0 res', globals := glsc, mem := memc, stack := [locs 1] } := by
            intro _; simp [byteEvalInstr, setAt]
          obtain ⟨f6, _, h6⟩ := byteEvalInstrs_step hget1 h5
          have hc1 : ∀ f0, byteEvalInstr env (f0 + 1) (.i32Const 1)
              { locals := setAt locs 0 res', globals := glsc, mem := memc, stack := [locs 1] } =
              .ok .normal { locals := setAt locs 0 res', globals := glsc, mem := memc, stack := [1, locs 1] } := fun _ => rfl
          obtain ⟨f7, _, h7⟩ := byteEvalInstrs_step hc1 h6
          have hsub : ∀ f0, byteEvalInstr env (f0 + 1) .i32Sub
              { locals := setAt locs 0 res', globals := glsc, mem := memc, stack := [1, locs 1] } =
              .ok .normal { locals := setAt locs 0 res', globals := glsc, mem := memc, stack := [locs 1 - 1] } := fun _ => rfl
          obtain ⟨f8, _, h8⟩ := byteEvalInstrs_step hsub h7
          have hset1 : ∀ f0, byteEvalInstr env (f0 + 1) (.localSet 1)
              { locals := setAt locs 0 res', globals := glsc, mem := memc, stack := [locs 1 - 1] } =
              .ok .normal { locals := setAt (setAt locs 0 res') 1 (locs 1 - 1), globals := glsc, mem := memc, stack := [] } := fun _ => rfl
          obtain ⟨f9, _, h9⟩ := byteEvalInstrs_step hset1 h8
          cases f9 with
          | zero => simp [byteEvalInstrs, byteEvalInstr] at h9
          | succ f9' =>
            simp only [byteEvalInstrs, byteEvalInstr, ByteEvalResult.ok.injEq] at h9
            rcases h9 with ⟨rfl, rfl⟩
            exact Or.inr ⟨h0, rfl, rfl, res', A1', by simp [setAt], by simp [setAt], hext1, hval1, hden1⟩
    cases hbe : byteEvalInstrs env f levelMkSuccNLoopBody st with
    | trap _ => simp [hbe] at hloop
    | ok cb stb =>
      rcases hbody hbe with ⟨h0, rfl, rfl⟩ | ⟨hne, rfl, hstkb, res, A1, hl0, hl1, hext1, hval1, hden1⟩
      · simp only [hbe, ByteEvalResult.ok.injEq] at hloop
        rcases hloop with ⟨rfl, rfl⟩
        refine ⟨rfl, hstk, A, ArenaExtends.refl A, hval, ?_⟩
        rw [h0]; rfl
      · simp only [hbe] at hloop
        have hvalb : A1.valid (stb.locals 0) := by rw [hl0]; exact hval1
        obtain ⟨rfl, hstk', A2, hext2, hval2, hden2⟩ := ih stb A1 ctrl st' hstkb hvalb hloop
        refine ⟨rfl, hstk', A2, ArenaExtends.trans hext1 hext2, hval2, ?_⟩
        rw [hden2, hl0, hden1, hl1]
        have hpos : 1 ≤ (st.locals 1).toNat := by
          have : (st.locals 1).toNat ≠ 0 := fun hz => hne (by
            apply UInt32.toNat_inj.mp; exact hz)
          omega
        have hsubNat : (st.locals 1 - 1).toNat = (st.locals 1).toNat - 1 := by
          rw [UInt32.toNat_sub_of_le (st.locals 1) 1 (UInt32.le_iff_toNat_le.mpr (by exact hpos))]
          rfl
        rw [hsubNat, mathLevel_addSucc_succ]
        congr 1; omega

/--
  Discharged soundness of `$level_mk_succ_n` directly against its exact 30-byte Wasm32 bytecode
  `rawBody_level_mk_succ_n` over `ByteMem` (zero unproven hypothesis for `$level_mk_succ_n`!).
-/
theorem LevelOrderEnv.h_mk_succ_n {env : ModuleEnv} (H : LevelOrderEnv env) :
    ∀ fuel locs gls mem (A : LevelArena mem) l n rest ctrl st',
    A.valid l →
    byteEvalInstr env fuel (.call Deep.FuncId.level_mk_succ_n)
      { locals := locs, globals := gls, mem := mem, stack := n :: l :: rest } = .ok ctrl st' →
    ctrl = .normal ∧ st'.locals = locs ∧
    ∃ (res : UInt32) (A' : LevelArena st'.mem),
      st'.stack = res :: rest ∧ ArenaExtends A A' ∧
      A'.valid res ∧ A'.denote res = (A.denote l).addSucc n.toNat := by
  intro fuel locs gls mem A l n rest ctrl st' hval hcall
  cases fuel with
  | zero => simp [byteEvalInstr] at hcall
  | succ f =>
    simp only [byteEvalInstr, H.h_mk_succ_n_code, decode_level_mk_succ_n,
      popArgs, List.nil_append, List.cons_append] at hcall
    cases hbody : byteEvalInstrs env f levelMkSuccNInstrs
        { locals := initLocals [l, n], globals := gls, mem := mem, stack := [] } with
    | trap _ => simp [hbody] at hcall
    | ok cb stb =>
      cases cb with
      | br _ => simp [hbody] at hcall
      | normal | ret =>
        simp only [hbody] at hcall
        -- Step through `.block .empty [.loop .empty levelMkSuccNLoopBody]` then `.localGet 0`
        cases f with
        | zero => simp [byteEvalInstrs] at hbody
        | succ f1 =>
          simp only [levelMkSuccNInstrs, byteEvalInstrs] at hbody
          cases hblk : byteEvalInstr env f1 (.block .empty [.loop .empty levelMkSuccNLoopBody])
              { locals := initLocals [l, n], globals := gls, mem := mem, stack := [] } with
          | trap _ => simp [hblk] at hbody
          | ok c1 st1 =>
            have hblk_res : c1 = .normal ∧ st1.stack = [] ∧
                ∃ (A' : LevelArena st1.mem), ArenaExtends A A' ∧ A'.valid (st1.locals 0) ∧
                A'.denote (st1.locals 0) = (A.denote l).addSucc n.toNat := by
              cases f1 with
              | zero => simp [byteEvalInstr] at hblk
              | succ f2 =>
                simp only [byteEvalInstr] at hblk
                cases f2 with
                | zero => simp [byteEvalInstrs] at hblk
                | succ f3 =>
                  simp only [byteEvalInstrs] at hblk
                  cases hlp : byteEvalInstr env f3 (.loop .empty levelMkSuccNLoopBody)
                      { locals := initLocals [l, n], globals := gls, mem := mem, stack := [] } with
                  | trap _ => simp [hlp] at hblk
                  | ok cl stl =>
                    obtain ⟨rfl, hstkl, A', hext, hval', hden'⟩ :=
                      eval_level_mk_succ_n_loop_sound H f3 _ A cl stl rfl hval hlp
                    simp only [hlp, ByteEvalResult.ok.injEq] at hblk
                    rcases hblk with ⟨rfl, rfl⟩
                    exact ⟨rfl, hstkl, A', hext, hval', hden'⟩
            obtain ⟨rfl, hstk1, A', hext, hval', hden'⟩ := hblk_res
            simp only [hblk] at hbody
            cases f1 with
            | zero => simp [byteEvalInstrs] at hbody
            | succ f2 =>
              cases f2 with
              | zero => simp [byteEvalInstrs, byteEvalInstr] at hbody
              | succ _ =>
                simp only [byteEvalInstrs, byteEvalInstr, ByteEvalResult.ok.injEq] at hbody
                rcases hbody with ⟨hcb, rfl⟩
                simp only [hstk1, takeResults, List.cons_append, List.nil_append,
                  ByteEvalResult.ok.injEq] at hcall
                rcases hcall with ⟨rfl, rfl⟩
                exact ⟨rfl, rfl, st1.locals 0, A', rfl, hext, hval', hden'⟩

/-- Local-variable invariant preserved across chunks 2–6 of `$level_is_geq_core`. -/
def CoreLocs (l1 l2 : UInt32) (ml1 ml2 : MathLevel) (locs : Nat → UInt32) : Prop :=
  locs 0 = l1 ∧ locs 1 = l2 ∧
  locs 2 = levelAddr l1 ∧ locs 3 = levelAddr l2 ∧
  locs 4 = tagOf ml1 ∧ locs 5 = tagOf ml2

/-- Deterministic straight-line prefix elimination via `byteEvalInstrs_append_elim` + `byteEvalInstrs_det`. -/
theorem byteEvalInstrs_det_prefix {env : ModuleEnv} {xs ys : List Instr} {fuel f0 : Nat}
    {st st1 : ByteState} {ctrl : Control} {st' : ByteState}
    (hpre : byteEvalInstrs env f0 xs st = .ok .normal st1)
    (h : byteEvalInstrs env fuel (xs ++ ys) st = .ok ctrl st') :
    ∃ f2, f2 ≤ fuel ∧ byteEvalInstrs env f2 ys st1 = .ok ctrl st' := by
  rcases byteEvalInstrs_append_elim h with ⟨hne, hev1⟩ | ⟨st2, f2, hf2, hev1, hev2⟩
  · obtain ⟨hc, _⟩ := byteEvalInstrs_det hev1 hpre
    exact absurd hc hne
  · obtain ⟨_, rfl⟩ := byteEvalInstrs_det hev1 hpre
    exact ⟨f2, hf2, hev2⟩

/-- Soundness postcondition for a chunk of `$level_is_geq_core`. -/
def ChunkPost {mem : ByteMem} (A : LevelArena mem) (l1 l2 : UInt32) (ctrl : Control) (st' : ByteState) : Prop :=
  (ctrl = .normal ∧ st'.stack = [] ∧ CoreLocs l1 l2 (A.denote l1) (A.denote l2) st'.locals ∧
    ∃ A' : LevelArena st'.mem, ArenaExtends A A') ∨
  (ctrl = .ret ∧ ∃ A' : LevelArena st'.mem, ArenaExtends A A' ∧
    ∀ res, takeResults 1 st'.stack = some [res] → res ≠ 0 → (A.denote l1).geq (A.denote l2))

/-- Inductive hypothesis for recursive calls to `$level_is_geq_core` at fuel `≤ fuelBound`. -/
def GeqCoreCallHyp (env : ModuleEnv) (fuelBound : Nat) : Prop :=
  ∀ f locs gls mem (A : LevelArena mem) l1 l2 rest ctrl st',
    f ≤ fuelBound → A.valid l1 → A.valid l2 →
    byteEvalInstr env f (.call Deep.FuncId.level_is_geq_core)
      { locals := locs, globals := gls, mem := mem, stack := l2 :: l1 :: rest } = .ok ctrl st' →
    ctrl = .normal ∧ st'.locals = locs ∧
    ∃ (res : UInt32) (A' : LevelArena st'.mem),
      st'.stack = res :: rest ∧ ArenaExtends A A' ∧
      (res ≠ 0 → (A.denote l1).geq (A.denote l2))

private theorem byteEvalInstrs_ret_elim {env : ModuleEnv} {fuel : Nat} {st : ByteState} {ctrl : Control} {st' : ByteState}
    (h : byteEvalInstrs env fuel [.ret] st = .ok ctrl st') : ctrl = .ret ∧ st' = st := by
  cases fuel with
  | zero => simp [byteEvalInstrs] at h
  | succ f =>
    cases f with
    | zero => simp [byteEvalInstrs, byteEvalInstr] at h
    | succ f' => simp [byteEvalInstrs, byteEvalInstr] at h; exact ⟨h.1.symm, h.2.symm⟩

private theorem byteEvalInstrs_const_ret_elim {env : ModuleEnv} {fuel : Nat} {v : UInt32} {st : ByteState}
    {ctrl : Control} {st' : ByteState}
    (h : byteEvalInstrs env fuel [.i32Const v, .ret] st = .ok ctrl st') :
    ctrl = .ret ∧ st' = { st with stack := v :: st.stack } := by
  have h1 : ∀ f, byteEvalInstr env (f + 1) (.i32Const v) st = .ok .normal { st with stack := v :: st.stack } :=
    fun _ => rfl
  obtain ⟨f, _, h2⟩ := byteEvalInstrs_step h1 h
  exact byteEvalInstrs_ret_elim h2

private theorem byteEvalInstrs_nil_elim {env : ModuleEnv} {fuel : Nat} {st : ByteState} {ctrl : Control} {st' : ByteState}
    (h : byteEvalInstrs env fuel [] st = .ok ctrl st') : ctrl = .normal ∧ st' = st := by
  cases fuel with
  | zero => simp [byteEvalInstrs] at h
  | succ _ => simp [byteEvalInstrs] at h; exact ⟨h.1.symm, h.2.symm⟩

private theorem boolToU32_eq_zero_iff (b : Bool) : boolToU32 b = 0 ↔ b = false := by
  cases b <;> decide

private theorem boolToU32_ne_zero_iff (b : Bool) : boolToU32 b ≠ 0 ↔ b = true := by
  cases b <;> decide

private theorem u32_and_bool_ne_zero (b1 b2 : Bool) :
    (boolToU32 b1 &&& boolToU32 b2) ≠ 0 ↔ b1 = true ∧ b2 = true := by
  cases b1 <;> cases b2 <;> decide

private theorem u32_and_ne_zero_imp {a b : UInt32} (h : (a &&& b) ≠ 0) : a ≠ 0 ∧ b ≠ 0 := by
  constructor
  · intro ha; subst ha; exact h (by simp)
  · intro hb; subst hb; exact h (by simp)

/-- Soundness of Chunk 1 of `$level_is_geq_core` (reflexivity, `Zero` bottom, and tag loading). -/
private theorem geqCoreChunk1_sound {env : ModuleEnv} {fuel : Nat}
    {l1 l2 : UInt32} {gls : Nat → UInt32} {mem : ByteMem} (A : LevelArena mem)
    {ctrl : Control} {st' : ByteState}
    (hl1 : A.valid l1) (hl2 : A.valid l2)
    (h : byteEvalInstrs env fuel geqCoreChunk1
      { locals := initLocals [l1, l2], globals := gls, mem := mem, stack := [] } = .ok ctrl st') :
    ChunkPost A l1 l2 ctrl st' := by
  by_cases heq : l1 = l2
  · subst heq
    have hdet : byteEvalInstrs env 20 geqCoreChunk1
        { locals := initLocals [l1, l1], globals := gls, mem := mem, stack := [] } =
        .ok .ret { locals := initLocals [l1, l1], globals := gls, mem := mem, stack := [1] } := by
      unfold geqCoreChunk1
      simp only [byteEvalInstrs, byteEvalInstr, initLocals, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some, beq_self_eq_true, boolToU32_ne_zero, ↓reduceIte]
    obtain ⟨rfl, rfl⟩ := byteEvalInstrs_det h hdet
    exact Or.inr ⟨rfl, A, ArenaExtends.refl A, fun _ _ _ => MathLevel.geq_refl _⟩
  · by_cases hz : l2 = 0
    · subst hz
      have hbeqF : (l1 == 0) = false := beq_eq_false_iff_ne.mpr heq
      have hdet : byteEvalInstrs env 20 geqCoreChunk1
          { locals := initLocals [l1, 0], globals := gls, mem := mem, stack := [] } =
          .ok .ret { locals := initLocals [l1, 0], globals := gls, mem := mem, stack := [1] } := by
        unfold geqCoreChunk1
        simp only [byteEvalInstrs, byteEvalInstr, initLocals, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some, hbeqF, beq_self_eq_true,
          boolToU32_ne_zero, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨rfl, rfl⟩ := byteEvalInstrs_det h hdet
      have hden0 : A.denote 0 = .zero := (A.zero_iff 0 hl2).mpr rfl
      exact Or.inr ⟨rfl, A, ArenaExtends.refl A, fun _ _ _ => by rw [hden0]; exact MathLevel.geq_zero _⟩
    · have hbeqF : (l1 == l2) = false := beq_eq_false_iff_ne.mpr heq
      have hzF : (l2 == 0) = false := beq_eq_false_iff_ne.mpr hz
      have hld1 : mem.load32 ((0x05000000 : UInt32) + (l1 <<< (4 &&& 31))) = some (mem.read32 (levelAddr l1)) :=
        levelAddr_load0 mem l1 A.mem_ok (A.valid_bound l1 hl1)
      have hld2 : mem.load32 ((0x05000000 : UInt32) + (l2 <<< (4 &&& 31))) = some (mem.read32 (levelAddr l2)) :=
        levelAddr_load0 mem l2 A.mem_ok (A.valid_bound l2 hl2)
      let locsFinal := setAt (setAt (setAt (setAt (initLocals [l1, l2]) 2 (levelAddr l1)) 3 (levelAddr l2))
        4 (mem.read32 (levelAddr l1))) 5 (mem.read32 (levelAddr l2))
      have hdet : byteEvalInstrs env 35 geqCoreChunk1
          { locals := initLocals [l1, l2], globals := gls, mem := mem, stack := [] } =
          .ok .normal { locals := locsFinal, globals := gls, mem := mem, stack := [] } := by
        unfold geqCoreChunk1
        simp only [byteEvalInstrs, byteEvalInstr, initLocals, setAt, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some, hbeqF, hzF, beq_self_eq_true, Nat.reduceBEq,
          boolToU32_ne_zero, Bool.false_eq_true, ↓reduceIte, eff_add_zero, hld1, hld2]
        rfl
      obtain ⟨rfl, rfl⟩ := byteEvalInstrs_det h hdet
      left
      refine ⟨rfl, rfl, ?_, A, ArenaExtends.refl A⟩
      refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
      · exact A.read_tag hl1
      · exact A.read_tag hl2

/-- Soundness of Chunk 2 of `$level_is_geq_core` (`Succ/Succ` stripping + `Max` right-split). -/
private theorem geqCoreChunk2_sound {env : ModuleEnv} {fuelBound fuel : Nat}
    (hrec : GeqCoreCallHyp env fuelBound)
    {l1 l2 : UInt32} {locs gls : Nat → UInt32} {mem : ByteMem} (A : LevelArena mem)
    {ctrl : Control} {st' : ByteState}
    (hf : fuel ≤ fuelBound) (hl1 : A.valid l1) (hl2 : A.valid l2)
    (hcl : CoreLocs l1 l2 (A.denote l1) (A.denote l2) locs)
    (h : byteEvalInstrs env fuel geqCoreChunk2 { locals := locs, globals := gls, mem := mem, stack := [] } = .ok ctrl st') :
    ChunkPost A l1 l2 ctrl st' := by
  obtain ⟨hl0, hl1', ha1, ha2, ht1, ht2⟩ := hcl
  let partB : List Instr := [
    .localGet 5, .i32Const 2, .i32Eq,
    .ifElse .empty [
      .localGet 0, .localGet 3, .i32Const 4, .i32Add, .i32Load 2 0,
      .call Deep.FuncId.level_is_geq_core, .i32Eqz,
      .ifElse .empty [.i32Const 0, .ret] [],
      .localGet 0, .localGet 3, .i32Const 8, .i32Add, .i32Load 2 0,
      .call Deep.FuncId.level_is_geq_core, .ret
    ] []
  ]
  have hpreA : byteEvalInstrs env 15 [.localGet 4, .i32Const 1, .i32Eq, .localGet 5, .i32Const 1, .i32Eq, .i32And]
      { locals := locs, globals := gls, mem := mem, stack := [] } =
      .ok .normal { locals := locs, globals := gls, mem := mem, stack := [boolToU32 (tagOf (A.denote l1) == 1) &&& boolToU32 (tagOf (A.denote l2) == 1)] } := by
    simp [byteEvalInstrs, byteEvalInstr, ht1, ht2]
  have hA : byteEvalInstrs env fuel
      ([.localGet 4, .i32Const 1, .i32Eq, .localGet 5, .i32Const 1, .i32Eq, .i32And] ++
        ([.ifElse .empty [
          .localGet 2, .i32Const 4, .i32Add, .i32Load 2 0,
          .localGet 3, .i32Const 4, .i32Add, .i32Load 2 0,
          .call Deep.FuncId.level_is_geq_core, .ret
        ] []] ++ partB))
      { locals := locs, globals := gls, mem := mem, stack := [] } = .ok ctrl st' := h
  obtain ⟨f1, hf1, h1⟩ := byteEvalInstrs_det_prefix hpreA hA
  rcases byteEvalInstrs_ifEmpty_elim h1 with ⟨hcond, f2, rfl, hthen⟩ | ⟨_, f2, rfl, helse⟩
  · obtain ⟨h1eq, h2eq⟩ := (u32_and_bool_ne_zero _ _).mp hcond
    have ht1' : tagOf (A.denote l1) = 1 := beq_iff_eq.mp h1eq
    have ht2' : tagOf (A.denote l2) = 1 := beq_iff_eq.mp h2eq
    obtain ⟨i1, hden1, hv1, hd1⟩ := A.succ_child hl1 ht1'
    obtain ⟨i2, hden2, hv2, hd2⟩ := A.succ_child hl2 ht2'
    have hld1 := levelAddr_load4 mem l1 A.mem_ok (A.valid_bound l1 hl1)
    have hld2 := levelAddr_load4 mem l2 A.mem_ok (A.valid_bound l2 hl2)
    have hpreLoad : byteEvalInstrs env 15
        [.localGet 2, .i32Const 4, .i32Add, .i32Load 2 0, .localGet 3, .i32Const 4, .i32Add, .i32Load 2 0]
        { locals := locs, globals := gls, mem := mem, stack := [] } =
        .ok .normal { locals := locs, globals := gls, mem := mem, stack := [mem.read32 (levelAddr l2 + 4), mem.read32 (levelAddr l1 + 4)] } := by
      simp [byteEvalInstrs, byteEvalInstr, ha1, ha2, eff_add_zero, hld1, hld2]
    rcases hthen with ⟨st1, htb | htb, _⟩ | ⟨rfl, htb⟩ | ⟨d, rfl, htb⟩
    · obtain ⟨f3, hf3, hcall⟩ := byteEvalInstrs_det_prefix hpreLoad htb
      obtain ⟨f4, st2, rfl, hc, hret⟩ := byteEvalInstrs_call_cons_elim hcall
      obtain ⟨hcr, _⟩ := byteEvalInstrs_ret_elim hret; cases hcr
    · obtain ⟨f3, hf3, hcall⟩ := byteEvalInstrs_det_prefix hpreLoad htb
      obtain ⟨f4, st2, rfl, hc, hret⟩ := byteEvalInstrs_call_cons_elim hcall
      obtain ⟨hcr, _⟩ := byteEvalInstrs_ret_elim hret; cases hcr
    · obtain ⟨f3, hf3, hcall⟩ := byteEvalInstrs_det_prefix hpreLoad htb
      obtain ⟨f4, st2, rfl, hc, hret⟩ := byteEvalInstrs_call_cons_elim hcall
      obtain ⟨_, _, res, A', hstk2, hext, hsound⟩ := hrec f4 locs gls mem A _ _ [] .normal st2 (by omega) hv1 hv2 hc
      obtain ⟨_, rfl⟩ := byteEvalInstrs_ret_elim hret
      refine Or.inr ⟨rfl, A', hext, fun r htk hne => ?_⟩
      rw [hstk2] at htk; simp only [takeResults, Option.some.injEq, List.cons.injEq, and_true] at htk
      subst htk
      rw [hden1, hden2]
      exact MathLevel.geq_succ_succ (by rw [← hd1, ← hd2]; exact hsound hne)
    · obtain ⟨f3, hf3, hcall⟩ := byteEvalInstrs_det_prefix hpreLoad htb
      obtain ⟨f4, st2, rfl, hc, hret⟩ := byteEvalInstrs_call_cons_elim hcall
      obtain ⟨hcr, _⟩ := byteEvalInstrs_ret_elim hret; cases hcr
  · have hpreB : byteEvalInstrs env 10 [.localGet 5, .i32Const 2, .i32Eq]
        { locals := locs, globals := gls, mem := mem, stack := [] } =
        .ok .normal { locals := locs, globals := gls, mem := mem, stack := [boolToU32 (tagOf (A.denote l2) == 2)] } := by
      simp [byteEvalInstrs, byteEvalInstr, ht2]
    obtain ⟨f3, hf3, h3⟩ := byteEvalInstrs_det_prefix hpreB helse
    rcases byteEvalInstrs_ifEmpty_elim h3 with ⟨hcond2, f4, rfl, hthen2⟩ | ⟨_, f4, rfl, helse2⟩
    · have ht2' : tagOf (A.denote l2) = 2 := beq_iff_eq.mp ((boolToU32_ne_zero_iff _).mp hcond2)
      obtain ⟨a, b, hden2, hva, hvb, hda, hdb⟩ := A.max_children hl2 ht2'
      have hldA := levelAddr_load4 mem l2 A.mem_ok (A.valid_bound l2 hl2)
      have hpre1 : byteEvalInstrs env 12 [.localGet 0, .localGet 3, .i32Const 4, .i32Add, .i32Load 2 0]
          { locals := locs, globals := gls, mem := mem, stack := [] } =
          .ok .normal { locals := locs, globals := gls, mem := mem, stack := [mem.read32 (levelAddr l2 + 4), l1] } := by
        simp [byteEvalInstrs, byteEvalInstr, hl0, ha2, eff_add_zero, hldA]
      have hbody : ∀ {cb stb},
          byteEvalInstrs env f4 [
            .localGet 0, .localGet 3, .i32Const 4, .i32Add, .i32Load 2 0,
            .call Deep.FuncId.level_is_geq_core, .i32Eqz,
            .ifElse .empty [.i32Const 0, .ret] [],
            .localGet 0, .localGet 3, .i32Const 8, .i32Add, .i32Load 2 0,
            .call Deep.FuncId.level_is_geq_core, .ret
          ] { locals := locs, globals := gls, mem := mem, stack := [] } = .ok cb stb →
          cb = .ret ∧ ∃ A' : LevelArena stb.mem, ArenaExtends A A' ∧
            ∀ r, takeResults 1 stb.stack = some [r] → r ≠ 0 → (A.denote l1).geq (A.denote l2) := by
        intro cb stb hb
        obtain ⟨f5, hf5, h5⟩ := byteEvalInstrs_det_prefix hpre1 hb
        obtain ⟨f6, st1, rfl, hc1, h6⟩ := byteEvalInstrs_call_cons_elim h5
        obtain ⟨_, hloc1, r1, A1, hstk1, hext1, hsound1⟩ :=
          hrec f6 locs gls mem A l1 _ [] .normal st1 (by omega) hl1 hva hc1
        have hstepEqz : ∀ f, byteEvalInstr env (f + 1) .i32Eqz st1 =
            .ok .normal { st1 with stack := [boolToU32 (r1 == 0)] } := by
          intro f; simp [byteEvalInstr, hstk1]
        obtain ⟨f7, rfl, h7⟩ := byteEvalInstrs_step hstepEqz h6
        rcases byteEvalInstrs_ifEmpty_elim h7 with ⟨hc0, f8, hf8, hret0⟩ | ⟨hc0, f8, hf8, hcont⟩
        · rcases hret0 with ⟨_, h0 | h0, _⟩ | ⟨rfl, h0⟩ | ⟨_, rfl, h0⟩
          · obtain ⟨hcr, _⟩ := byteEvalInstrs_const_ret_elim h0; cases hcr
          · obtain ⟨hcr, _⟩ := byteEvalInstrs_const_ret_elim h0; cases hcr
          · obtain ⟨_, rfl⟩ := byteEvalInstrs_const_ret_elim h0
            exact ⟨rfl, A1, hext1, fun r htk hne => by
              simp only [takeResults, Option.some.injEq, List.cons.injEq, and_true] at htk
              exact absurd htk.symm hne⟩
          · obtain ⟨hcr, _⟩ := byteEvalInstrs_const_ret_elim h0; cases hcr
        · have hr1ne : r1 ≠ 0 := beq_eq_false_iff_ne.mp ((boolToU32_eq_zero_iff _).mp hc0)
          have hgeqA : (A.denote l1).geq a := by rw [← hda]; exact hsound1 hr1ne
          obtain ⟨hl1_1, hden1_1⟩ := hext1 l1 hl1
          obtain ⟨hl2_1, hden2_1⟩ := hext1 l2 hl2
          have hspec2 := A1.node_spec l2 hl2_1
          rw [hden2_1, hden2] at hspec2
          have hvb1 : A1.valid (st1.mem.read32 (levelAddr l2 + 8)) := hspec2.2.2.1
          have hdb1 : A1.denote (st1.mem.read32 (levelAddr l2 + 8)) = b := hspec2.2.2.2.2
          have hldB := levelAddr_load8 st1.mem l2 A1.mem_ok (A1.valid_bound l2 hl2_1)
          have hpre2 : byteEvalInstrs env 12 [.localGet 0, .localGet 3, .i32Const 8, .i32Add, .i32Load 2 0]
              { locals := st1.locals, globals := st1.globals, mem := st1.mem, stack := [] } =
              .ok .normal { locals := st1.locals, globals := st1.globals, mem := st1.mem, stack := [st1.mem.read32 (levelAddr l2 + 8), l1] } := by
            simp [byteEvalInstrs, byteEvalInstr, hloc1, hl0, ha2, eff_add_zero, hldB]
          obtain ⟨f9, hf9, h9⟩ := byteEvalInstrs_det_prefix hpre2 hcont
          obtain ⟨f10, st2, rfl, hc2, h10⟩ := byteEvalInstrs_call_cons_elim h9
          obtain ⟨_, _, r2, A2, hstk2, hext2, hsound2⟩ :=
            hrec f10 st1.locals st1.globals st1.mem A1 l1 _ [] .normal st2 (by omega) hl1_1 hvb1 hc2
          obtain ⟨rfl, rfl⟩ := byteEvalInstrs_ret_elim h10
          refine ⟨rfl, A2, hext1.trans hext2, fun r htk hne => ?_⟩
          rw [hstk2] at htk; simp only [takeResults, Option.some.injEq, List.cons.injEq, and_true] at htk
          subst htk
          have hgeqB : (A.denote l1).geq b := by
            rw [← hden1_1, ← hdb1]; exact hsound2 hne
          rw [hden2]
          exact (MathLevel.geq_max_right_iff _ a b).mpr ⟨hgeqA, hgeqB⟩
      rcases hthen2 with ⟨st1, htb | htb, _⟩ | ⟨rfl, htb⟩ | ⟨d, rfl, htb⟩
      · obtain ⟨hc, _⟩ := hbody htb; cases hc
      · obtain ⟨hc, _⟩ := hbody htb; cases hc
      · obtain ⟨_, A', hext, hsound⟩ := hbody htb
        exact Or.inr ⟨rfl, A', hext, hsound⟩
      · obtain ⟨hc, _⟩ := hbody htb; cases hc
    · obtain ⟨rfl, rfl⟩ := byteEvalInstrs_nil_elim helse2
      exact Or.inl ⟨rfl, rfl, ⟨hl0, hl1', ha1, ha2, ht1, ht2⟩, A, ArenaExtends.refl A⟩

/-- Soundness of Chunk 3 of `$level_is_geq_core` (Wave 13 `Succ^o2(max(a, b))` right-distribution rule!). -/
private theorem geqCoreChunk3_sound {env : ModuleEnv} (H : LevelOrderEnv env) {fuelBound fuel : Nat}
    (hrec : GeqCoreCallHyp env fuelBound)
    {l1 l2 : UInt32} {locs gls : Nat → UInt32} {mem : ByteMem} (A : LevelArena mem)
    {ctrl : Control} {st' : ByteState}
    (hf : fuel ≤ fuelBound) (hl1 : A.valid l1) (hl2 : A.valid l2)
    (hcl : CoreLocs l1 l2 (A.denote l1) (A.denote l2) locs)
    (h : byteEvalInstrs env fuel geqCoreChunk3 { locals := locs, globals := gls, mem := mem, stack := [] } = .ok ctrl st') :
    ChunkPost A l1 l2 ctrl st' := by
  obtain ⟨hl0, hl1', ha1, ha2, ht1, ht2⟩ := hcl
  have hpre : byteEvalInstrs env 10 [.localGet 5, .i32Const 1, .i32Eq]
      { locals := locs, globals := gls, mem := mem, stack := [] } =
      .ok .normal { locals := locs, globals := gls, mem := mem, stack := [boolToU32 (tagOf (A.denote l2) == 1)] } := by
    simp [byteEvalInstrs, byteEvalInstr, ht2]
  obtain ⟨f1, hf1, h1⟩ := byteEvalInstrs_det_prefix hpre h
  rcases byteEvalInstrs_ifEmpty_elim h1 with ⟨hcond, f2, rfl, hthen⟩ | ⟨_, f2, rfl, helse⟩
  · have hbody : ∀ {cb stb},
        byteEvalInstrs env f2 [
          .localGet 1, .call Generated.FuncId.level_get_base, .localSet 7,
          .i32Const 0x05000000, .localGet 7, .i32Const 4, .i32Shl, .i32Add, .localSet 10,
          .localGet 10, .i32Load 2 0, .i32Const 2, .i32Eq,
          .ifElse .empty [
            .localGet 1, .call Generated.FuncId.level_get_offset, .localSet 9,
            .localGet 0,
            .localGet 10, .i32Const 4, .i32Add, .i32Load 2 0, .localGet 9, .call Deep.FuncId.level_mk_succ_n,
            .call Deep.FuncId.level_is_geq_core, .i32Eqz,
            .ifElse .empty [.i32Const 0, .ret] [],
            .localGet 0,
            .localGet 10, .i32Const 8, .i32Add, .i32Load 2 0, .localGet 9, .call Deep.FuncId.level_mk_succ_n,
            .call Deep.FuncId.level_is_geq_core, .ret
          ] []
        ] { locals := locs, globals := gls, mem := mem, stack := [] } = .ok cb stb →
        (cb = .normal ∧ stb.stack = [] ∧ CoreLocs l1 l2 (A.denote l1) (A.denote l2) stb.locals ∧
          ∃ A' : LevelArena stb.mem, ArenaExtends A A') ∨
        (cb = .ret ∧ ∃ A' : LevelArena stb.mem, ArenaExtends A A' ∧
          ∀ r, takeResults 1 stb.stack = some [r] → r ≠ 0 → (A.denote l1).geq (A.denote l2)) := by
      intro cb stb hb
      have hstep0 : ∀ f, byteEvalInstr env (f + 1) (.localGet 1)
          { locals := locs, globals := gls, mem := mem, stack := [] } =
          .ok .normal { locals := locs, globals := gls, mem := mem, stack := [l2] } := by
        intro f; simp [byteEvalInstr, hl1']
      obtain ⟨f3, rfl, h3⟩ := byteEvalInstrs_step hstep0 hb
      obtain ⟨f4, st1, hf4, hcBase, h4⟩ := byteEvalInstrs_call_cons_elim h3
      obtain ⟨_, hloc1, hgl1, hmem1, b2, hstk1, hvb2, hdb2⟩ :=
        eval_level_get_base_call_sound H.h_get_base A hl2 hcBase
      have hldB2 := levelAddr_load0 mem b2 A.mem_ok (A.valid_bound b2 hvb2)
      let locs2 := setAt (setAt locs 7 b2) 10 (levelAddr b2)
      have hpreAddr : byteEvalInstrs env 20
          [.localSet 7, .i32Const 0x05000000, .localGet 7, .i32Const 4, .i32Shl, .i32Add, .localSet 10,
           .localGet 10, .i32Load 2 0, .i32Const 2, .i32Eq] st1 =
          .ok .normal { locals := locs2, globals := gls, mem := mem, stack := [boolToU32 (mem.read32 (levelAddr b2) == 2)] } := by
        rcases st1 with ⟨l1s, g1s, m1s, s1s⟩
        dsimp only at hloc1 hgl1 hmem1 hstk1
        subst hloc1; subst hgl1; subst hmem1; subst hstk1
        have hldB2' : m1s.load32 ((0x05000000 : UInt32) + (b2 <<< (4 &&& 31))) = some (m1s.read32 (levelAddr b2)) := hldB2
        simp only [byteEvalInstrs, byteEvalInstr, setAt, beq_self_eq_true, ↓reduceIte, eff_add_zero, hldB2']
        rfl
      obtain ⟨f5, hf5, h5⟩ := byteEvalInstrs_det_prefix hpreAddr h4
      rcases byteEvalInstrs_ifEmpty_elim h5 with ⟨hmaxCond, f6, rfl, hmaxThen⟩ | ⟨_, f6, rfl, hmaxElse⟩
      · have htB2 : tagOf (A.denote b2) = 2 := by
          rw [← A.read_tag hvb2]
          exact beq_iff_eq.mp ((boolToU32_ne_zero_iff _).mp hmaxCond)
        obtain ⟨a, b, hdenB2, hva, hvb, hda, hdb⟩ := A.max_children hvb2 htB2
        have hinner : ∀ {ci sti},
            byteEvalInstrs env f6 [
              .localGet 1, .call Generated.FuncId.level_get_offset, .localSet 9,
              .localGet 0,
              .localGet 10, .i32Const 4, .i32Add, .i32Load 2 0, .localGet 9, .call Deep.FuncId.level_mk_succ_n,
              .call Deep.FuncId.level_is_geq_core, .i32Eqz,
              .ifElse .empty [.i32Const 0, .ret] [],
              .localGet 0,
              .localGet 10, .i32Const 8, .i32Add, .i32Load 2 0, .localGet 9, .call Deep.FuncId.level_mk_succ_n,
              .call Deep.FuncId.level_is_geq_core, .ret
            ] { locals := locs2, globals := gls, mem := mem, stack := [] } = .ok ci sti →
            ci = .ret ∧ ∃ A' : LevelArena sti.mem, ArenaExtends A A' ∧
              ∀ r, takeResults 1 sti.stack = some [r] → r ≠ 0 → (A.denote l1).geq (A.denote l2) := by
          intro ci sti hi
          have hstepL1 : ∀ f, byteEvalInstr env (f + 1) (.localGet 1)
              { locals := locs2, globals := gls, mem := mem, stack := [] } =
              .ok .normal { locals := locs2, globals := gls, mem := mem, stack := [l2] } := by
            intro f; simp [byteEvalInstr, locs2, setAt, hl1']
          obtain ⟨f7, rfl, h7⟩ := byteEvalInstrs_step hstepL1 hi
          obtain ⟨f8, stOff, hf8, hcOff, h8⟩ := byteEvalInstrs_call_cons_elim h7
          obtain ⟨_, hlocO, hglO, hmemO, o2, hstkO, ho2⟩ :=
            eval_level_get_offset_call_sound H.h_get_offset A hl2 hcOff
          let locs3 := setAt locs2 9 o2
          have hldA := levelAddr_load4 mem b2 A.mem_ok (A.valid_bound b2 hvb2)
          have hpreSucc1 : byteEvalInstrs env 15
              [.localSet 9, .localGet 0, .localGet 10, .i32Const 4, .i32Add, .i32Load 2 0, .localGet 9] stOff =
              .ok .normal { locals := locs3, globals := gls, mem := mem, stack := [o2, mem.read32 (levelAddr b2 + 4), l1] } := by
            rcases stOff with ⟨lo, go, mo, so⟩
            dsimp only at hlocO hglO hmemO hstkO
            subst hlocO; subst hglO; subst hmemO; subst hstkO
            simp [byteEvalInstrs, byteEvalInstr, locs3, locs2, setAt, hl0, eff_add_zero, hldA]
          obtain ⟨f9, hf9, h9⟩ := byteEvalInstrs_det_prefix hpreSucc1 h8
          obtain ⟨f10, stS1, rfl, hcS1, h10⟩ := byteEvalInstrs_call_cons_elim h9
          obtain ⟨_, hlocS1, sa, A1, hstkS1, hext1, hvSa, hdSa⟩ :=
            H.h_mk_succ_n f10 locs3 gls mem A _ o2 [l1] .normal stS1 hva hcS1
          obtain ⟨hl1_1, hd1_1⟩ := hext1 l1 hl1
          obtain ⟨f11, stG1, rfl, hcG1, h11⟩ := byteEvalInstrs_call_cons_elim h10
          obtain ⟨_, hlocG1, r1, A2, hstkG1, hext2, hsound1⟩ :=
            hrec f11 stS1.locals stS1.globals stS1.mem A1 l1 sa [] .normal stG1 (by omega) hl1_1 hvSa (by
              rw [← hstkS1]; exact hcG1)
          have hstepEqz : ∀ f, byteEvalInstr env (f + 1) .i32Eqz stG1 =
              .ok .normal { stG1 with stack := [boolToU32 (r1 == 0)] } := by
            intro f; simp [byteEvalInstr, hstkG1]
          obtain ⟨f12, rfl, h12⟩ := byteEvalInstrs_step hstepEqz h11
          rcases byteEvalInstrs_ifEmpty_elim h12 with ⟨hc0, f13, hf13, hret0⟩ | ⟨hc0, f13, hf13, hcont⟩
          · rcases hret0 with ⟨_, h0 | h0, _⟩ | ⟨rfl, h0⟩ | ⟨_, rfl, h0⟩
            · obtain ⟨hcr, _⟩ := byteEvalInstrs_const_ret_elim h0; cases hcr
            · obtain ⟨hcr, _⟩ := byteEvalInstrs_const_ret_elim h0; cases hcr
            · obtain ⟨_, rfl⟩ := byteEvalInstrs_const_ret_elim h0
              exact ⟨rfl, A2, hext1.trans hext2, fun r htk hne => by
                simp only [takeResults, Option.some.injEq, List.cons.injEq, and_true] at htk
                exact absurd htk.symm hne⟩
            · obtain ⟨hcr, _⟩ := byteEvalInstrs_const_ret_elim h0; cases hcr
          · have hr1ne : r1 ≠ 0 := beq_eq_false_iff_ne.mp ((boolToU32_eq_zero_iff _).mp hc0)
            have hgeqA : (A.denote l1).geq (a.addSucc o2.toNat) := by
              rw [← hd1_1, ← hda, ← hdSa]; exact hsound1 hr1ne
            have hext12 : ArenaExtends A A2 := hext1.trans hext2
            obtain ⟨hl1_2, hd1_2⟩ := hext12 l1 hl1
            obtain ⟨hvb2_2, hdb2_2⟩ := hext12 b2 hvb2
            have hspecB2 := A2.node_spec b2 hvb2_2
            rw [hdb2_2, hdenB2] at hspecB2
            have hvb_2 : A2.valid (stG1.mem.read32 (levelAddr b2 + 8)) := hspecB2.2.2.1
            have hdb_2 : A2.denote (stG1.mem.read32 (levelAddr b2 + 8)) = b := hspecB2.2.2.2.2
            have hldB := levelAddr_load8 stG1.mem b2 A2.mem_ok (A2.valid_bound b2 hvb2_2)
            have hpreSucc2 : byteEvalInstrs env 15
                [.localGet 0, .localGet 10, .i32Const 8, .i32Add, .i32Load 2 0, .localGet 9]
                { locals := stG1.locals, globals := stG1.globals, mem := stG1.mem, stack := [] } =
                .ok .normal { locals := stG1.locals, globals := stG1.globals, mem := stG1.mem, stack := [o2, stG1.mem.read32 (levelAddr b2 + 8), l1] } := by
              simp [byteEvalInstrs, byteEvalInstr, hlocG1, hlocS1, locs3, locs2, setAt, hl0, eff_add_zero, hldB]
            obtain ⟨f14, hf14, h14⟩ := byteEvalInstrs_det_prefix hpreSucc2 hcont
            obtain ⟨f15, stS2, rfl, hcS2, h15⟩ := byteEvalInstrs_call_cons_elim h14
            obtain ⟨_, hlocS2, sb, A3, hstkS2, hext3, hvSb, hdSb⟩ :=
              H.h_mk_succ_n f15 stG1.locals stG1.globals stG1.mem A2 _ o2 [l1] .normal stS2 hvb_2 hcS2
            obtain ⟨hl1_3, hd1_3⟩ := hext3 l1 hl1_2
            obtain ⟨f16, stG2, rfl, hcG2, h16⟩ := byteEvalInstrs_call_cons_elim h15
            obtain ⟨_, _, r2, A4, hstkG2, hext4, hsound2⟩ :=
              hrec f16 stS2.locals stS2.globals stS2.mem A3 l1 sb [] .normal stG2 (by omega) hl1_3 hvSb (by
                rw [← hstkS2]; exact hcG2)
            obtain ⟨rfl, rfl⟩ := byteEvalInstrs_ret_elim h16
            refine ⟨rfl, A4, hext12.trans (hext3.trans hext4), fun r htk hne => ?_⟩
            rw [hstkG2] at htk; simp only [takeResults, Option.some.injEq, List.cons.injEq, and_true] at htk
            subst htk
            have hgeqB : (A.denote l1).geq (b.addSucc o2.toNat) := by
              rw [← hd1_2, ← hd1_3, ← hdb_2, ← hdSb]; exact hsound2 hne
            have hl2eq : A.denote l2 = (MathLevel.max a b).addSucc o2.toNat := by
              rw [MathLevel.eq_addSucc_base_offset (A.denote l2), ← hdb2, hdenB2, ho2]
            rw [hl2eq]
            exact (MathLevel.geq_addSucc_max_right_iff _ a b o2.toNat).mpr ⟨hgeqA, hgeqB⟩
        rcases hmaxThen with ⟨st1, hi | hi, _⟩ | ⟨rfl, hi⟩ | ⟨_, rfl, hi⟩
        · obtain ⟨hc, _⟩ := hinner hi; cases hc
        · obtain ⟨hc, _⟩ := hinner hi; cases hc
        · obtain ⟨_, A', hext, hsound⟩ := hinner hi
          exact Or.inr ⟨rfl, A', hext, hsound⟩
        · obtain ⟨hc, _⟩ := hinner hi; cases hc
      · obtain ⟨rfl, rfl⟩ := byteEvalInstrs_nil_elim hmaxElse
        left
        refine ⟨rfl, rfl, ?_, A, ArenaExtends.refl A⟩
        exact ⟨by simp [locs2, setAt, hl0], by simp [locs2, setAt, hl1'],
               by simp [locs2, setAt, ha1], by simp [locs2, setAt, ha2],
               by simp [locs2, setAt, ht1], by simp [locs2, setAt, ht2]⟩
    rcases hthen with ⟨st1, hb | hb, hrest⟩ | ⟨rfl, hb⟩ | ⟨_, rfl, hb⟩
    · rcases hbody hb with ⟨_, hstk1, hcl1, A1, hext1⟩ | ⟨hc, _⟩
      · obtain ⟨rfl, rfl⟩ := byteEvalInstrs_nil_elim hrest
        exact Or.inl ⟨rfl, hstk1, hcl1, A1, hext1⟩
      · cases hc
    · rcases hbody hb with ⟨hc, _⟩ | ⟨hc, _⟩ <;> cases hc
    · rcases hbody hb with ⟨hc, _⟩ | ⟨_, A', hext, hsound⟩
      · cases hc
      · exact Or.inr ⟨rfl, A', hext, hsound⟩
    · rcases hbody hb with ⟨hc, _⟩ | ⟨hc, _⟩ <;> cases hc
  · obtain ⟨rfl, rfl⟩ := byteEvalInstrs_nil_elim helse
    exact Or.inl ⟨rfl, rfl, ⟨hl0, hl1', ha1, ha2, ht1, ht2⟩, A, ArenaExtends.refl A⟩

/-- Soundness of Chunk 4 of `$level_is_geq_core` (`IMax` right-rules). -/
private theorem geqCoreChunk4_sound {env : ModuleEnv} {fuelBound fuel : Nat}
    (hrec : GeqCoreCallHyp env fuelBound)
    {l1 l2 : UInt32} {locs gls : Nat → UInt32} {mem : ByteMem} (A : LevelArena mem)
    {ctrl : Control} {st' : ByteState}
    (hf : fuel ≤ fuelBound) (hl1 : A.valid l1) (hl2 : A.valid l2)
    (hcl : CoreLocs l1 l2 (A.denote l1) (A.denote l2) locs)
    (h : byteEvalInstrs env fuel geqCoreChunk4 { locals := locs, globals := gls, mem := mem, stack := [] } = .ok ctrl st') :
    ChunkPost A l1 l2 ctrl st' := by
  obtain ⟨hl0, hl1', ha1, ha2, ht1, ht2⟩ := hcl
  have hpre : byteEvalInstrs env 10 [.localGet 5, .i32Const 3, .i32Eq]
      { locals := locs, globals := gls, mem := mem, stack := [] } =
      .ok .normal { locals := locs, globals := gls, mem := mem, stack := [boolToU32 (tagOf (A.denote l2) == 3)] } := by
    simp [byteEvalInstrs, byteEvalInstr, ht2]
  obtain ⟨f1, hf1, h1⟩ := byteEvalInstrs_det_prefix hpre h
  rcases byteEvalInstrs_ifEmpty_elim h1 with ⟨hcond, f2, rfl, hthen⟩ | ⟨_, f2, rfl, helse⟩
  · have ht2' : tagOf (A.denote l2) = 3 := beq_iff_eq.mp ((boolToU32_ne_zero_iff _).mp hcond)
    obtain ⟨x2, y2, hden2, hvx2, hvy2, hdx2, hdy2⟩ := A.imax_children hl2 ht2'
    have hpart2 : ∀ {fA} {mA : ByteMem} (AA : LevelArena mA) {gA : Nat → UInt32} {cA stA},
        fA ≤ f2 → ArenaExtends A AA →
        byteEvalInstrs env fA [
          .localGet 0, .localGet 3, .i32Const 4, .i32Add, .i32Load 2 0,
          .call Deep.FuncId.level_is_geq_core,
          .localGet 0, .localGet 3, .i32Const 8, .i32Add, .i32Load 2 0,
          .call Deep.FuncId.level_is_geq_core,
          .i32And,
          .ifElse .empty [.i32Const 1, .ret] []
        ] { locals := locs, globals := gA, mem := mA, stack := [] } = .ok cA stA →
        ChunkPost A l1 l2 cA stA := by
      intro fA mA AA gA cA stA hfA hextA hb
      obtain ⟨hl1A, hd1A⟩ := hextA l1 hl1
      obtain ⟨hl2A, hd2A⟩ := hextA l2 hl2
      have hspec2 := AA.node_spec l2 hl2A
      rw [hd2A, hden2] at hspec2
      have hvx2A := hspec2.2.1; have hdx2A := hspec2.2.2.2.1
      have hldX2 := levelAddr_load4 mA l2 AA.mem_ok (AA.valid_bound l2 hl2A)
      have hpreX2 : byteEvalInstrs env 12 [.localGet 0, .localGet 3, .i32Const 4, .i32Add, .i32Load 2 0]
          { locals := locs, globals := gA, mem := mA, stack := [] } =
          .ok .normal { locals := locs, globals := gA, mem := mA, stack := [mA.read32 (levelAddr l2 + 4), l1] } := by
        simp [byteEvalInstrs, byteEvalInstr, hl0, ha2, eff_add_zero, hldX2]
      obtain ⟨fA1, hfA1, hA1⟩ := byteEvalInstrs_det_prefix hpreX2 hb
      obtain ⟨fA2, stB, rfl, hcX2, hA2⟩ := byteEvalInstrs_call_cons_elim hA1
      obtain ⟨_, hlocB, rX, AB, hstkB, hextB, hsoundX⟩ :=
        hrec fA2 locs gA mA AA l1 _ [] .normal stB (by omega) hl1A hvx2A hcX2
      have hextAB := hextA.trans hextB
      obtain ⟨hl1B, hd1B⟩ := hextAB l1 hl1
      obtain ⟨hl2B, hd2B⟩ := hextAB l2 hl2
      have hspec2B := AB.node_spec l2 hl2B
      rw [hd2B, hden2] at hspec2B
      have hvy2B := hspec2B.2.2.1; have hdy2B := hspec2B.2.2.2.2
      have hldY2 := levelAddr_load8 stB.mem l2 AB.mem_ok (AB.valid_bound l2 hl2B)
      have hpreY2 : byteEvalInstrs env 12 [.localGet 0, .localGet 3, .i32Const 8, .i32Add, .i32Load 2 0] stB =
          .ok .normal { stB with stack := [stB.mem.read32 (levelAddr l2 + 8), l1, rX] } := by
        rcases stB with ⟨lB, gB, mB, sB⟩
        dsimp only at hlocB hstkB; subst hlocB; subst hstkB
        simp [byteEvalInstrs, byteEvalInstr, hl0, ha2, eff_add_zero, hldY2]
      obtain ⟨fA3, hfA3, hA3⟩ := byteEvalInstrs_det_prefix hpreY2 hA2
      obtain ⟨fA4, stC, rfl, hcY2, hA4⟩ := byteEvalInstrs_call_cons_elim hA3
      obtain ⟨_, hlocC, rY, AC, hstkC, hextC, hsoundY⟩ :=
        hrec fA4 stB.locals stB.globals stB.mem AB l1 _ [rX] .normal stC (by omega) hl1B hvy2B hcY2
      have hstepAnd : ∀ f, byteEvalInstr env (f + 1) .i32And stC =
          .ok .normal { stC with stack := [rX &&& rY] } := by
        intro f; simp [byteEvalInstr, hstkC]
      obtain ⟨fA5, rfl, hA5⟩ := byteEvalInstrs_step hstepAnd hA4
      rcases byteEvalInstrs_ifEmpty_elim hA5 with ⟨hand, fA6, hfA6, hret1⟩ | ⟨_, fA6, hfA6, hnil⟩
      · obtain ⟨hrX, hrY⟩ := u32_and_ne_zero_imp hand
        have hgeqX : (A.denote l1).geq x2 := by rw [← hd1A, ← hdx2A]; exact hsoundX hrX
        have hgeqY : (A.denote l1).geq y2 := by rw [← hd1B, ← hdy2B]; exact hsoundY hrY
        rcases hret1 with ⟨_, h0 | h0, _⟩ | ⟨rfl, h0⟩ | ⟨_, rfl, h0⟩
        · obtain ⟨hc, _⟩ := byteEvalInstrs_const_ret_elim h0; cases hc
        · obtain ⟨hc, _⟩ := byteEvalInstrs_const_ret_elim h0; cases hc
        · obtain ⟨_, rfl⟩ := byteEvalInstrs_const_ret_elim h0
          refine Or.inr ⟨rfl, AC, hextAB.trans hextC, fun _ _ _ => ?_⟩
          rw [hden2]; exact MathLevel.geq_imax_right_of_both hgeqX hgeqY
        · obtain ⟨hc, _⟩ := byteEvalInstrs_const_ret_elim h0; cases hc
      · obtain ⟨rfl, rfl⟩ := byteEvalInstrs_nil_elim hnil
        exact Or.inl ⟨rfl, rfl, by rw [hlocC, hlocB]; exact ⟨hl0, hl1', ha1, ha2, ht1, ht2⟩,
          AC, hextAB.trans hextC⟩
    have hbody : ∀ {cb stb},
        byteEvalInstrs env f2 [
          .localGet 4, .i32Const 3, .i32Eq,
          .ifElse .empty [
            .localGet 2, .i32Const 4, .i32Add, .i32Load 2 0,
            .localGet 3, .i32Const 4, .i32Add, .i32Load 2 0,
            .call Deep.FuncId.level_is_geq_core,
            .localGet 2, .i32Const 8, .i32Add, .i32Load 2 0,
            .localGet 3, .i32Const 8, .i32Add, .i32Load 2 0,
            .call Deep.FuncId.level_is_geq_core,
            .i32And,
            .ifElse .empty [.i32Const 1, .ret] []
          ] [],
          .localGet 0, .localGet 3, .i32Const 4, .i32Add, .i32Load 2 0,
          .call Deep.FuncId.level_is_geq_core,
          .localGet 0, .localGet 3, .i32Const 8, .i32Add, .i32Load 2 0,
          .call Deep.FuncId.level_is_geq_core,
          .i32And,
          .ifElse .empty [.i32Const 1, .ret] []
        ] { locals := locs, globals := gls, mem := mem, stack := [] } = .ok cb stb →
        ChunkPost A l1 l2 cb stb := by
      intro cb stb hb
      have hpre1 : byteEvalInstrs env 10 [.localGet 4, .i32Const 3, .i32Eq]
          { locals := locs, globals := gls, mem := mem, stack := [] } =
          .ok .normal { locals := locs, globals := gls, mem := mem, stack := [boolToU32 (tagOf (A.denote l1) == 3)] } := by
        simp [byteEvalInstrs, byteEvalInstr, ht1]
      obtain ⟨f3, hf3, h3⟩ := byteEvalInstrs_det_prefix hpre1 hb
      rcases byteEvalInstrs_ifEmpty_elim h3 with ⟨hc1, f4, rfl, himax⟩ | ⟨_, f4, rfl, hskip⟩
      · have ht1' : tagOf (A.denote l1) = 3 := beq_iff_eq.mp ((boolToU32_ne_zero_iff _).mp hc1)
        obtain ⟨x1, y1, hden1, hvx1, hvy1, hdx1, hdy1⟩ := A.imax_children hl1 ht1'
        have hldX1 := levelAddr_load4 mem l1 A.mem_ok (A.valid_bound l1 hl1)
        have hldX2 := levelAddr_load4 mem l2 A.mem_ok (A.valid_bound l2 hl2)
        have hpreX : byteEvalInstrs env 15
            [.localGet 2, .i32Const 4, .i32Add, .i32Load 2 0, .localGet 3, .i32Const 4, .i32Add, .i32Load 2 0]
            { locals := locs, globals := gls, mem := mem, stack := [] } =
            .ok .normal { locals := locs, globals := gls, mem := mem, stack := [mem.read32 (levelAddr l2 + 4), mem.read32 (levelAddr l1 + 4)] } := by
          simp [byteEvalInstrs, byteEvalInstr, ha1, ha2, eff_add_zero, hldX1, hldX2]
        have himaxBody : ∀ {ci sti},
            byteEvalInstrs env f4 [
              .localGet 2, .i32Const 4, .i32Add, .i32Load 2 0,
              .localGet 3, .i32Const 4, .i32Add, .i32Load 2 0,
              .call Deep.FuncId.level_is_geq_core,
              .localGet 2, .i32Const 8, .i32Add, .i32Load 2 0,
              .localGet 3, .i32Const 8, .i32Add, .i32Load 2 0,
              .call Deep.FuncId.level_is_geq_core,
              .i32And,
              .ifElse .empty [.i32Const 1, .ret] []
            ] { locals := locs, globals := gls, mem := mem, stack := [] } = .ok ci sti →
            (ci = .normal ∧ sti.locals = locs ∧ sti.stack = [] ∧ ∃ AA : LevelArena sti.mem, ArenaExtends A AA) ∨
            (ci = .ret ∧ ∃ AA : LevelArena sti.mem, ArenaExtends A AA ∧
              ∀ r, takeResults 1 sti.stack = some [r] → r ≠ 0 → (A.denote l1).geq (A.denote l2)) := by
          intro ci sti hi
          obtain ⟨f5, hf5, h5⟩ := byteEvalInstrs_det_prefix hpreX hi
          obtain ⟨f6, st1, rfl, hcX, h6⟩ := byteEvalInstrs_call_cons_elim h5
          obtain ⟨_, hloc1, rX, A1, hstk1, hext1, hsoundX⟩ :=
            hrec f6 locs gls mem A _ _ [] .normal st1 (by omega) hvx1 hvx2 hcX
          obtain ⟨hl1_1, hd1_1⟩ := hext1 l1 hl1
          obtain ⟨hl2_1, hd2_1⟩ := hext1 l2 hl2
          have hsp1 := A1.node_spec l1 hl1_1; rw [hd1_1, hden1] at hsp1
          have hsp2 := A1.node_spec l2 hl2_1; rw [hd2_1, hden2] at hsp2
          have hldY1 := levelAddr_load8 st1.mem l1 A1.mem_ok (A1.valid_bound l1 hl1_1)
          have hldY2 := levelAddr_load8 st1.mem l2 A1.mem_ok (A1.valid_bound l2 hl2_1)
          have hpreY : byteEvalInstrs env 15
              [.localGet 2, .i32Const 8, .i32Add, .i32Load 2 0, .localGet 3, .i32Const 8, .i32Add, .i32Load 2 0] st1 =
              .ok .normal { st1 with stack := [st1.mem.read32 (levelAddr l2 + 8), st1.mem.read32 (levelAddr l1 + 8), rX] } := by
            rcases st1 with ⟨l1s, g1s, m1s, s1s⟩
            dsimp only at hloc1 hstk1; subst hloc1; subst hstk1
            simp [byteEvalInstrs, byteEvalInstr, ha1, ha2, eff_add_zero, hldY1, hldY2]
          obtain ⟨f7, hf7, h7⟩ := byteEvalInstrs_det_prefix hpreY h6
          obtain ⟨f8, st2, rfl, hcY, h8⟩ := byteEvalInstrs_call_cons_elim h7
          obtain ⟨_, hloc2, rY, A2, hstk2, hext2, hsoundY⟩ :=
            hrec f8 st1.locals st1.globals st1.mem A1 _ _ [rX] .normal st2 (by omega) hsp1.2.2.1 hsp2.2.2.1 hcY
          have hstepAnd : ∀ f, byteEvalInstr env (f + 1) .i32And st2 =
              .ok .normal { st2 with stack := [rX &&& rY] } := by
            intro f; simp [byteEvalInstr, hstk2]
          obtain ⟨f9, rfl, h9⟩ := byteEvalInstrs_step hstepAnd h8
          rcases byteEvalInstrs_ifEmpty_elim h9 with ⟨hand, f10, hf10, hret1⟩ | ⟨_, f10, hf10, hnil⟩
          · obtain ⟨hrX, hrY⟩ := u32_and_ne_zero_imp hand
            have hgeqX : x1.geq x2 := by rw [← hdx1, ← hdx2]; exact hsoundX hrX
            have hgeqY : y1.geq y2 := by rw [← hsp1.2.2.2.2, ← hsp2.2.2.2.2]; exact hsoundY hrY
            rcases hret1 with ⟨_, h0 | h0, _⟩ | ⟨rfl, h0⟩ | ⟨_, rfl, h0⟩
            · obtain ⟨hc, _⟩ := byteEvalInstrs_const_ret_elim h0; cases hc
            · obtain ⟨hc, _⟩ := byteEvalInstrs_const_ret_elim h0; cases hc
            · obtain ⟨_, rfl⟩ := byteEvalInstrs_const_ret_elim h0
              refine Or.inr ⟨rfl, A2, hext1.trans hext2, fun _ _ _ => ?_⟩
              rw [hden1, hden2]; exact MathLevel.geq_imax_imax hgeqX hgeqY
            · obtain ⟨hc, _⟩ := byteEvalInstrs_const_ret_elim h0; cases hc
          · obtain ⟨rfl, rfl⟩ := byteEvalInstrs_nil_elim hnil
            exact Or.inl ⟨rfl, by rw [hloc2, hloc1], rfl, A2, hext1.trans hext2⟩
        rcases himax with ⟨st1, hi | hi, hrest⟩ | ⟨rfl, hi⟩ | ⟨_, rfl, hi⟩
        · rcases himaxBody hi with ⟨_, hloc1, hstk1, A1, hext1⟩ | ⟨hc, _⟩
          · rcases st1 with ⟨l1s, g1s, m1s, s1s⟩
            dsimp only at hloc1 hstk1; subst hloc1; subst hstk1
            exact hpart2 A1 (by omega) hext1 hrest
          · cases hc
        · rcases himaxBody hi with ⟨hc, _⟩ | ⟨hc, _⟩ <;> cases hc
        · rcases himaxBody hi with ⟨hc, _⟩ | ⟨_, A1, hext1, hsound⟩
          · cases hc
          · exact Or.inr ⟨rfl, A1, hext1, hsound⟩
        · rcases himaxBody hi with ⟨hc, _⟩ | ⟨hc, _⟩ <;> cases hc
      · exact hpart2 A (by omega) (ArenaExtends.refl A) hskip
    rcases hthen with ⟨st1, hb | hb, hrest⟩ | ⟨rfl, hb⟩ | ⟨_, rfl, hb⟩
    · rcases hbody hb with ⟨_, hstk1, hcl1, A1, hext1⟩ | ⟨hc, _⟩
      · obtain ⟨rfl, rfl⟩ := byteEvalInstrs_nil_elim hrest
        exact Or.inl ⟨rfl, hstk1, hcl1, A1, hext1⟩
      · cases hc
    · rcases hbody hb with ⟨hc, _⟩ | ⟨hc, _⟩ <;> cases hc
    · rcases hbody hb with ⟨hc, _⟩ | ⟨_, A1, hext1, hsound⟩
      · cases hc
      · exact Or.inr ⟨rfl, A1, hext1, hsound⟩
    · rcases hbody hb with ⟨hc, _⟩ | ⟨hc, _⟩ <;> cases hc
  · obtain ⟨rfl, rfl⟩ := byteEvalInstrs_nil_elim helse
    exact Or.inl ⟨rfl, rfl, ⟨hl0, hl1', ha1, ha2, ht1, ht2⟩, A, ArenaExtends.refl A⟩

/-- Soundness of Chunk 5 of `$level_is_geq_core` (`Max` left-split + `IMax` left-reduction). -/
private theorem geqCoreChunk5_sound {env : ModuleEnv} {fuelBound fuel : Nat}
    (hrec : GeqCoreCallHyp env fuelBound)
    {l1 l2 : UInt32} {locs gls : Nat → UInt32} {mem : ByteMem} (A : LevelArena mem)
    {ctrl : Control} {st' : ByteState}
    (hf : fuel ≤ fuelBound) (hl1 : A.valid l1) (hl2 : A.valid l2)
    (hcl : CoreLocs l1 l2 (A.denote l1) (A.denote l2) locs)
    (h : byteEvalInstrs env fuel geqCoreChunk5 { locals := locs, globals := gls, mem := mem, stack := [] } = .ok ctrl st') :
    ChunkPost A l1 l2 ctrl st' := by
  obtain ⟨hl0, hl1', ha1, ha2, ht1, ht2⟩ := hcl
  have hpreA : byteEvalInstrs env 10 [.localGet 4, .i32Const 2, .i32Eq]
      { locals := locs, globals := gls, mem := mem, stack := [] } =
      .ok .normal { locals := locs, globals := gls, mem := mem, stack := [boolToU32 (tagOf (A.denote l1) == 2)] } := by
    simp [byteEvalInstrs, byteEvalInstr, ht1]
  obtain ⟨f1, hf1, h1⟩ := byteEvalInstrs_det_prefix hpreA h
  rcases byteEvalInstrs_ifEmpty_elim h1 with ⟨hcond, f2, rfl, hthen⟩ | ⟨_, f2, rfl, helse⟩
  · have ht1' : tagOf (A.denote l1) = 2 := beq_iff_eq.mp ((boolToU32_ne_zero_iff _).mp hcond)
    obtain ⟨a, b, hden1, hva, hvb, hda, hdb⟩ := A.max_children hl1 ht1'
    have hbody : ∀ {cb stb},
        byteEvalInstrs env f2 [
          .localGet 2, .i32Const 4, .i32Add, .i32Load 2 0, .localGet 1,
          .call Deep.FuncId.level_is_geq_core,
          .ifElse .empty [.i32Const 1, .ret] [],
          .localGet 2, .i32Const 8, .i32Add, .i32Load 2 0, .localGet 1,
          .call Deep.FuncId.level_is_geq_core, .ret
        ] { locals := locs, globals := gls, mem := mem, stack := [] } = .ok cb stb →
        cb = .ret ∧ ∃ A' : LevelArena stb.mem, ArenaExtends A A' ∧
          ∀ r, takeResults 1 stb.stack = some [r] → r ≠ 0 → (A.denote l1).geq (A.denote l2) := by
      intro cb stb hb
      have hldA := levelAddr_load4 mem l1 A.mem_ok (A.valid_bound l1 hl1)
      have hpre1 : byteEvalInstrs env 12 [.localGet 2, .i32Const 4, .i32Add, .i32Load 2 0, .localGet 1]
          { locals := locs, globals := gls, mem := mem, stack := [] } =
          .ok .normal { locals := locs, globals := gls, mem := mem, stack := [l2, mem.read32 (levelAddr l1 + 4)] } := by
        simp [byteEvalInstrs, byteEvalInstr, ha1, hl1', eff_add_zero, hldA]
      obtain ⟨f3, hf3, h3⟩ := byteEvalInstrs_det_prefix hpre1 hb
      obtain ⟨f4, st1, rfl, hc1, h4⟩ := byteEvalInstrs_call_cons_elim h3
      obtain ⟨_, hloc1, r1, A1, hstk1, hext1, hsound1⟩ :=
        hrec f4 locs gls mem A _ l2 [] .normal st1 (by omega) hva hl2 hc1
      rcases st1 with ⟨l1s, g1s, m1s, s1s⟩
      dsimp only at hloc1 hstk1; subst hloc1; subst hstk1
      rcases byteEvalInstrs_ifEmpty_elim h4 with ⟨hr1, f5, rfl, hret1⟩ | ⟨_, f5, rfl, hcont⟩
      · rcases hret1 with ⟨_, h0 | h0, _⟩ | ⟨rfl, h0⟩ | ⟨_, rfl, h0⟩
        · obtain ⟨hc, _⟩ := byteEvalInstrs_const_ret_elim h0; cases hc
        · obtain ⟨hc, _⟩ := byteEvalInstrs_const_ret_elim h0; cases hc
        · obtain ⟨_, rfl⟩ := byteEvalInstrs_const_ret_elim h0
          refine ⟨rfl, A1, hext1, fun _ _ _ => ?_⟩
          rw [hden1]; exact MathLevel.geq_max_left (Or.inl (by rw [← hda]; exact hsound1 hr1))
        · obtain ⟨hc, _⟩ := byteEvalInstrs_const_ret_elim h0; cases hc
      · obtain ⟨hl1_1, hd1_1⟩ := hext1 l1 hl1
        obtain ⟨hl2_1, hd2_1⟩ := hext1 l2 hl2
        have hsp1 := A1.node_spec l1 hl1_1; rw [hd1_1, hden1] at hsp1
        have hldB := levelAddr_load8 m1s l1 A1.mem_ok (A1.valid_bound l1 hl1_1)
        have hpre2 : byteEvalInstrs env 12 [.localGet 2, .i32Const 8, .i32Add, .i32Load 2 0, .localGet 1]
            { locals := l1s, globals := g1s, mem := m1s, stack := [] } =
            .ok .normal { locals := l1s, globals := g1s, mem := m1s, stack := [l2, m1s.read32 (levelAddr l1 + 8)] } := by
          simp [byteEvalInstrs, byteEvalInstr, ha1, hl1', eff_add_zero, hldB]
        obtain ⟨f6, hf6, h6⟩ := byteEvalInstrs_det_prefix hpre2 hcont
        obtain ⟨f7, st2, rfl, hc2, h7⟩ := byteEvalInstrs_call_cons_elim h6
        obtain ⟨_, _, r2, A2, hstk2, hext2, hsound2⟩ :=
          hrec f7 l1s g1s m1s A1 _ l2 [] .normal st2 (by omega) hsp1.2.2.1 hl2_1 hc2
        obtain ⟨rfl, rfl⟩ := byteEvalInstrs_ret_elim h7
        refine ⟨rfl, A2, hext1.trans hext2, fun r htk hne => ?_⟩
        rw [hstk2] at htk; simp only [takeResults, Option.some.injEq, List.cons.injEq, and_true] at htk
        subst htk
        rw [hden1]
        exact MathLevel.geq_max_left (Or.inr (by rw [← hsp1.2.2.2.2, ← hd2_1]; exact hsound2 hne))
    rcases hthen with ⟨_, hb | hb, _⟩ | ⟨rfl, hb⟩ | ⟨_, rfl, hb⟩
    · obtain ⟨hc, _⟩ := hbody hb; cases hc
    · obtain ⟨hc, _⟩ := hbody hb; cases hc
    · obtain ⟨_, A', hext, hsound⟩ := hbody hb; exact Or.inr ⟨rfl, A', hext, hsound⟩
    · obtain ⟨hc, _⟩ := hbody hb; cases hc
  · have hpreB : byteEvalInstrs env 10 [.localGet 4, .i32Const 3, .i32Eq]
        { locals := locs, globals := gls, mem := mem, stack := [] } =
        .ok .normal { locals := locs, globals := gls, mem := mem, stack := [boolToU32 (tagOf (A.denote l1) == 3)] } := by
      simp [byteEvalInstrs, byteEvalInstr, ht1]
    obtain ⟨f3, hf3, h3⟩ := byteEvalInstrs_det_prefix hpreB helse
    rcases byteEvalInstrs_ifEmpty_elim h3 with ⟨hc3, f4, rfl, hthen3⟩ | ⟨_, f4, rfl, helse3⟩
    · have ht1' : tagOf (A.denote l1) = 3 := beq_iff_eq.mp ((boolToU32_ne_zero_iff _).mp hc3)
      obtain ⟨x1, y1, hden1, _, hvy1, _, hdy1⟩ := A.imax_children hl1 ht1'
      have hldY := levelAddr_load8 mem l1 A.mem_ok (A.valid_bound l1 hl1)
      have hpreY : byteEvalInstrs env 12 [.localGet 2, .i32Const 8, .i32Add, .i32Load 2 0, .localGet 1]
          { locals := locs, globals := gls, mem := mem, stack := [] } =
          .ok .normal { locals := locs, globals := gls, mem := mem, stack := [l2, mem.read32 (levelAddr l1 + 8)] } := by
        simp [byteEvalInstrs, byteEvalInstr, ha1, hl1', eff_add_zero, hldY]
      rcases hthen3 with ⟨_, hb | hb, _⟩ | ⟨rfl, hb⟩ | ⟨_, rfl, hb⟩
      · obtain ⟨f5, _, h5⟩ := byteEvalInstrs_det_prefix hpreY hb
        obtain ⟨_, _, rfl, _, hret⟩ := byteEvalInstrs_call_cons_elim h5
        obtain ⟨hc, _⟩ := byteEvalInstrs_ret_elim hret; cases hc
      · obtain ⟨f5, _, h5⟩ := byteEvalInstrs_det_prefix hpreY hb
        obtain ⟨_, _, rfl, _, hret⟩ := byteEvalInstrs_call_cons_elim h5
        obtain ⟨hc, _⟩ := byteEvalInstrs_ret_elim hret; cases hc
      · obtain ⟨f5, hf5, h5⟩ := byteEvalInstrs_det_prefix hpreY hb
        obtain ⟨f6, st1, rfl, hcY, hret⟩ := byteEvalInstrs_call_cons_elim h5
        obtain ⟨_, _, r1, A1, hstk1, hext1, hsound1⟩ :=
          hrec f6 locs gls mem A _ l2 [] .normal st1 (by omega) hvy1 hl2 hcY
        obtain ⟨_, rfl⟩ := byteEvalInstrs_ret_elim hret
        refine Or.inr ⟨rfl, A1, hext1, fun r htk hne => ?_⟩
        rw [hstk1] at htk; simp only [takeResults, Option.some.injEq, List.cons.injEq, and_true] at htk
        subst htk
        rw [hden1]; exact MathLevel.geq_imax_left (by rw [← hdy1]; exact hsound1 hne)
      · obtain ⟨f5, _, h5⟩ := byteEvalInstrs_det_prefix hpreY hb
        obtain ⟨_, _, rfl, _, hret⟩ := byteEvalInstrs_call_cons_elim h5
        obtain ⟨hc, _⟩ := byteEvalInstrs_ret_elim hret; cases hc
    · obtain ⟨rfl, rfl⟩ := byteEvalInstrs_nil_elim helse3
      exact Or.inl ⟨rfl, rfl, ⟨hl0, hl1', ha1, ha2, ht1, ht2⟩, A, ArenaExtends.refl A⟩

/-- Soundness of Chunk 6 of `$level_is_geq_core` (base/offset comparison + `o1 > 0` base & left `Succ^o1(max)` + fallback `0`). -/
private theorem geqCoreChunk6_sound {env : ModuleEnv} (H : LevelOrderEnv env) {fuelBound fuel : Nat}
    (hrec : GeqCoreCallHyp env fuelBound)
    {l1 l2 : UInt32} {locs gls : Nat → UInt32} {mem : ByteMem} (A : LevelArena mem)
    {ctrl : Control} {st' : ByteState}
    (hf : fuel ≤ fuelBound) (hl1 : A.valid l1) (hl2 : A.valid l2)
    (hcl : CoreLocs l1 l2 (A.denote l1) (A.denote l2) locs)
    (h : byteEvalInstrs env fuel geqCoreChunk6 { locals := locs, globals := gls, mem := mem, stack := [] } = .ok ctrl st') :
    (ctrl = .normal ∨ ctrl = .ret) →
    ∃ A' : LevelArena st'.mem, ArenaExtends A A' ∧
      ∀ res, takeResults 1 st'.stack = some [res] → res ≠ 0 → (A.denote l1).geq (A.denote l2) := by
  intro hctrl
  obtain ⟨hl0, hl1', ha1, ha2, ht1, ht2⟩ := hcl
  have hs1 : ∀ f, byteEvalInstr env (f + 1) (.localGet 0)
      { locals := locs, globals := gls, mem := mem, stack := [] } =
      .ok .normal { locals := locs, globals := gls, mem := mem, stack := [l1] } := by
    intro f; simp [byteEvalInstr, hl0]
  obtain ⟨f1, rfl, h1⟩ := byteEvalInstrs_step hs1 h
  obtain ⟨f2, stB1, hf2, hcB1, h2⟩ := byteEvalInstrs_call_cons_elim h1
  obtain ⟨_, hlB1, hgB1, hmB1, b1, hstkB1, hvb1, hdb1⟩ :=
    eval_level_get_base_call_sound H.h_get_base A hl1 hcB1
  let locs1 := setAt locs 6 b1
  have hpreO1 : byteEvalInstrs env 10 [.localSet 6, .localGet 0] stB1 =
      .ok .normal { locals := locs1, globals := gls, mem := mem, stack := [l1] } := by
    rcases stB1 with ⟨lb, gb, mb, sb⟩; dsimp only at hlB1 hgB1 hmB1 hstkB1
    subst hlB1; subst hgB1; subst hmB1; subst hstkB1
    simp [byteEvalInstrs, byteEvalInstr, locs1, setAt, hl0]
  obtain ⟨f3, hf3, h3⟩ := byteEvalInstrs_det_prefix hpreO1 h2
  obtain ⟨f4, stO1, rfl, hcO1, h4⟩ := byteEvalInstrs_call_cons_elim h3
  obtain ⟨_, hlO1, hgO1, hmO1, o1, hstkO1, ho1⟩ :=
    eval_level_get_offset_call_sound H.h_get_offset A hl1 hcO1
  let locs2 := setAt locs1 8 o1
  have hpreB2 : byteEvalInstrs env 10 [.localSet 8, .localGet 1] stO1 =
      .ok .normal { locals := locs2, globals := gls, mem := mem, stack := [l2] } := by
    rcases stO1 with ⟨lo, go, mo, so⟩; dsimp only at hlO1 hgO1 hmO1 hstkO1
    subst hlO1; subst hgO1; subst hmO1; subst hstkO1
    simp [byteEvalInstrs, byteEvalInstr, locs2, locs1, setAt, hl1']
  obtain ⟨f5, hf5, h5⟩ := byteEvalInstrs_det_prefix hpreB2 h4
  obtain ⟨f6, stB2, rfl, hcB2, h6⟩ := byteEvalInstrs_call_cons_elim h5
  obtain ⟨_, hlB2, hgB2, hmB2, b2, hstkB2, hvb2, hdb2⟩ :=
    eval_level_get_base_call_sound H.h_get_base A hl2 hcB2
  let locs3 := setAt locs2 7 b2
  have hpreO2 : byteEvalInstrs env 10 [.localSet 7, .localGet 1] stB2 =
      .ok .normal { locals := locs3, globals := gls, mem := mem, stack := [l2] } := by
    rcases stB2 with ⟨lb, gb, mb, sb⟩; dsimp only at hlB2 hgB2 hmB2 hstkB2
    subst hlB2; subst hgB2; subst hmB2; subst hstkB2
    simp [byteEvalInstrs, byteEvalInstr, locs3, locs2, locs1, setAt, hl1']
  obtain ⟨f7, hf7, h7⟩ := byteEvalInstrs_det_prefix hpreO2 h6
  obtain ⟨f8, stO2, rfl, hcO2, h8⟩ := byteEvalInstrs_call_cons_elim h7
  obtain ⟨_, hlO2, hgO2, hmO2, o2, hstkO2, ho2⟩ :=
    eval_level_get_offset_call_sound H.h_get_offset A hl2 hcO2
  let locs4 := setAt locs3 9 o2
  have hpreCmp : byteEvalInstrs env 12 [.localSet 9, .localGet 6, .localGet 7, .i32Eq] stO2 =
      .ok .normal { locals := locs4, globals := gls, mem := mem, stack := [boolToU32 (b1 == b2)] } := by
    rcases stO2 with ⟨lo, go, mo, so⟩; dsimp only at hlO2 hgO2 hmO2 hstkO2
    subst hlO2; subst hgO2; subst hmO2; subst hstkO2
    simp [byteEvalInstrs, byteEvalInstr, locs4, locs3, locs2, locs1, setAt]
  obtain ⟨f9, hf9, h9⟩ := byteEvalInstrs_det_prefix hpreCmp h8
  rcases byteEvalInstrs_ifEmpty_elim h9 with ⟨hbeq, f10, rfl, hretGe⟩ | ⟨_, f10, rfl, hnext1⟩
  · have hb12 : b1 = b2 := beq_iff_eq.mp ((boolToU32_ne_zero_iff _).mp hbeq)
    have hdetGe : byteEvalInstrs env 10 [.localGet 8, .localGet 9, .i32GeU, .ret]
        { locals := locs4, globals := gls, mem := mem, stack := [] } =
        .ok .ret { locals := locs4, globals := gls, mem := mem, stack := [boolToU32 (o2 ≤ o1)] } := by
      simp [byteEvalInstrs, byteEvalInstr, locs4, locs3, locs2, locs1, setAt]
    rcases hretGe with ⟨_, h0 | h0, _⟩ | ⟨rfl, h0⟩ | ⟨_, rfl, h0⟩
    · obtain ⟨hc, _⟩ := byteEvalInstrs_det h0 hdetGe; cases hc
    · obtain ⟨hc, _⟩ := byteEvalInstrs_det h0 hdetGe; cases hc
    · obtain ⟨_, rfl⟩ := byteEvalInstrs_det h0 hdetGe
      refine ⟨A, ArenaExtends.refl A, fun r htk hne => ?_⟩
      simp only [takeResults, Option.some.injEq, List.cons.injEq, and_true] at htk
      subst htk
      have hole : o2 ≤ o1 := of_decide_eq_true ((boolToU32_ne_zero_iff _).mp hne)
      have holeNat : (A.denote l2).succOffset ≤ (A.denote l1).succOffset := by
        rw [← ho1, ← ho2]; exact UInt32.le_iff_toNat_le.mp hole
      exact MathLevel.geq_same_base (by rw [← hdb1, ← hdb2, hb12]) holeNat
    · obtain ⟨hc, _⟩ := byteEvalInstrs_det h0 hdetGe; cases hc
  · have hpreZ2 : byteEvalInstrs env 10 [.localGet 7, .i32Eqz]
        { locals := locs4, globals := gls, mem := mem, stack := [] } =
        .ok .normal { locals := locs4, globals := gls, mem := mem, stack := [boolToU32 (b2 == 0)] } := by
      simp [byteEvalInstrs, byteEvalInstr, locs4, locs3, locs2, locs1, setAt]
    obtain ⟨f11, hf11, h11⟩ := byteEvalInstrs_det_prefix hpreZ2 hnext1
    have htail : ∀ {fT}, fT ≤ f11 →
        byteEvalInstrs env fT [
          .localGet 8, .i32Const 0, .i32GtU,
          .ifElse .empty [
            .localGet 6, .localGet 1, .call Deep.FuncId.level_is_geq_core,
            .ifElse .empty [.i32Const 1, .ret] [],
            .i32Const 0x05000000, .localGet 6, .i32Const 4, .i32Shl, .i32Add, .localSet 10,
            .localGet 10, .i32Load 2 0, .i32Const 2, .i32Eq,
            .ifElse .empty [
              .localGet 10, .i32Const 4, .i32Add, .i32Load 2 0, .localGet 8, .call Deep.FuncId.level_mk_succ_n,
              .localGet 1, .call Deep.FuncId.level_is_geq_core,
              .ifElse .empty [.i32Const 1, .ret] [],
              .localGet 10, .i32Const 8, .i32Add, .i32Load 2 0, .localGet 8, .call Deep.FuncId.level_mk_succ_n,
              .localGet 1, .call Deep.FuncId.level_is_geq_core, .ret
            ] []
          ] [],
          .i32Const 0
        ] { locals := locs4, globals := gls, mem := mem, stack := [] } = .ok ctrl st' →
        ∃ A' : LevelArena st'.mem, ArenaExtends A A' ∧
          ∀ res, takeResults 1 st'.stack = some [res] → res ≠ 0 → (A.denote l1).geq (A.denote l2) := by
      intro fT hfT hT
      have hpreGt : byteEvalInstrs env 10 [.localGet 8, .i32Const 0, .i32GtU]
          { locals := locs4, globals := gls, mem := mem, stack := [] } =
          .ok .normal { locals := locs4, globals := gls, mem := mem, stack := [boolToU32 (0 < o1)] } := by
        simp [byteEvalInstrs, byteEvalInstr, locs4, locs3, locs2, locs1, setAt]
      obtain ⟨fT1, hfT1, hT1⟩ := byteEvalInstrs_det_prefix hpreGt hT
      rcases byteEvalInstrs_ifEmpty_elim hT1 with ⟨hgt, fT2, rfl, hgtThen⟩ | ⟨_, fT2, rfl, hgtElse⟩
      · have hgtBody : ∀ {cb stb},
            byteEvalInstrs env fT2 [
              .localGet 6, .localGet 1, .call Deep.FuncId.level_is_geq_core,
              .ifElse .empty [.i32Const 1, .ret] [],
              .i32Const 0x05000000, .localGet 6, .i32Const 4, .i32Shl, .i32Add, .localSet 10,
              .localGet 10, .i32Load 2 0, .i32Const 2, .i32Eq,
              .ifElse .empty [
                .localGet 10, .i32Const 4, .i32Add, .i32Load 2 0, .localGet 8, .call Deep.FuncId.level_mk_succ_n,
                .localGet 1, .call Deep.FuncId.level_is_geq_core,
                .ifElse .empty [.i32Const 1, .ret] [],
                .localGet 10, .i32Const 8, .i32Add, .i32Load 2 0, .localGet 8, .call Deep.FuncId.level_mk_succ_n,
                .localGet 1, .call Deep.FuncId.level_is_geq_core, .ret
              ] []
            ] { locals := locs4, globals := gls, mem := mem, stack := [] } = .ok cb stb →
            (cb = .normal ∧ stb.stack = [] ∧ ∃ A' : LevelArena stb.mem, ArenaExtends A A') ∨
            (cb = .ret ∧ ∃ A' : LevelArena stb.mem, ArenaExtends A A' ∧
              ∀ r, takeResults 1 stb.stack = some [r] → r ≠ 0 → (A.denote l1).geq (A.denote l2)) := by
          intro cb stb hb
          have hpreB1L2 : byteEvalInstrs env 10 [.localGet 6, .localGet 1]
              { locals := locs4, globals := gls, mem := mem, stack := [] } =
              .ok .normal { locals := locs4, globals := gls, mem := mem, stack := [l2, b1] } := by
            simp [byteEvalInstrs, byteEvalInstr, locs4, locs3, locs2, locs1, setAt, hl1']
          obtain ⟨fG1, hfG1, hG1⟩ := byteEvalInstrs_det_prefix hpreB1L2 hb
          obtain ⟨fG2, st1, rfl, hcB1L2, hG2⟩ := byteEvalInstrs_call_cons_elim hG1
          obtain ⟨_, hloc1, r1, A1, hstk1, hext1, hsound1⟩ :=
            hrec fG2 locs4 gls mem A b1 l2 [] .normal st1 (by omega) hvb1 hl2 hcB1L2
          rcases st1 with ⟨l1s, g1s, m1s, s1s⟩; dsimp only at hloc1 hstk1; subst hloc1; subst hstk1
          rcases byteEvalInstrs_ifEmpty_elim hG2 with ⟨hr1, fG3, rfl, hret1⟩ | ⟨_, fG3, rfl, hcont1⟩
          · rcases hret1 with ⟨_, h0 | h0, _⟩ | ⟨rfl, h0⟩ | ⟨_, rfl, h0⟩
            · obtain ⟨hc, _⟩ := byteEvalInstrs_const_ret_elim h0; cases hc
            · obtain ⟨hc, _⟩ := byteEvalInstrs_const_ret_elim h0; cases hc
            · obtain ⟨_, rfl⟩ := byteEvalInstrs_const_ret_elim h0
              exact Or.inr ⟨rfl, A1, hext1, fun _ _ _ =>
                MathLevel.geq_of_base_geq (by rw [← hdb1]; exact hsound1 hr1)⟩
            · obtain ⟨hc, _⟩ := byteEvalInstrs_const_ret_elim h0; cases hc
          · obtain ⟨hvb1_1, hdb1_1⟩ := hext1 b1 hvb1
            obtain ⟨hl2_1, hd2_1⟩ := hext1 l2 hl2
            have hldB1 := levelAddr_load0 m1s b1 A1.mem_ok (A1.valid_bound b1 hvb1_1)
            let locs5 := setAt locs4 10 (levelAddr b1)
            have hpreAddr1 : byteEvalInstrs env 20
                [.i32Const 0x05000000, .localGet 6, .i32Const 4, .i32Shl, .i32Add, .localSet 10,
                 .localGet 10, .i32Load 2 0, .i32Const 2, .i32Eq]
                { locals := locs4, globals := g1s, mem := m1s, stack := [] } =
                .ok .normal { locals := locs5, globals := g1s, mem := m1s, stack := [boolToU32 (m1s.read32 (levelAddr b1) == 2)] } := by
              have hldB1' : m1s.load32 ((0x05000000 : UInt32) + (b1 <<< (4 &&& 31))) =
                  some (m1s.read32 (levelAddr b1)) := hldB1
              simp only [byteEvalInstrs, byteEvalInstr, locs5, locs4, locs3, locs2, locs1, setAt,
                beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, eff_add_zero, hldB1']
              rfl
            obtain ⟨fG4, hfG4, hG4⟩ := byteEvalInstrs_det_prefix hpreAddr1 hcont1
            rcases byteEvalInstrs_ifEmpty_elim hG4 with ⟨hmax1, fG5, rfl, hmaxThen1⟩ | ⟨_, fG5, rfl, hmaxElse1⟩
            · have htB1 : tagOf (A1.denote b1) = 2 := by
                rw [← A1.read_tag hvb1_1]
                exact beq_iff_eq.mp ((boolToU32_ne_zero_iff _).mp hmax1)
              obtain ⟨a, b, hdenB1, hva, hvb, hda, hdb⟩ := A1.max_children hvb1_1 htB1
              have hl1eq : A.denote l1 = (MathLevel.max a b).addSucc o1.toNat := by
                rw [MathLevel.eq_addSucc_base_offset (A.denote l1), ← hdb1, ← hdb1_1, hdenB1, ho1]
              have hleftMax : ∀ {cm stm},
                  byteEvalInstrs env fG5 [
                    .localGet 10, .i32Const 4, .i32Add, .i32Load 2 0, .localGet 8, .call Deep.FuncId.level_mk_succ_n,
                    .localGet 1, .call Deep.FuncId.level_is_geq_core,
                    .ifElse .empty [.i32Const 1, .ret] [],
                    .localGet 10, .i32Const 8, .i32Add, .i32Load 2 0, .localGet 8, .call Deep.FuncId.level_mk_succ_n,
                    .localGet 1, .call Deep.FuncId.level_is_geq_core, .ret
                  ] { locals := locs5, globals := g1s, mem := m1s, stack := [] } = .ok cm stm →
                  cm = .ret ∧ ∃ A' : LevelArena stm.mem, ArenaExtends A A' ∧
                    ∀ r, takeResults 1 stm.stack = some [r] → r ≠ 0 → (A.denote l1).geq (A.denote l2) := by
                intro cm stm hm
                have hldA := levelAddr_load4 m1s b1 A1.mem_ok (A1.valid_bound b1 hvb1_1)
                have hpreS1 : byteEvalInstrs env 12 [.localGet 10, .i32Const 4, .i32Add, .i32Load 2 0, .localGet 8]
                    { locals := locs5, globals := g1s, mem := m1s, stack := [] } =
                    .ok .normal { locals := locs5, globals := g1s, mem := m1s, stack := [o1, m1s.read32 (levelAddr b1 + 4)] } := by
                  simp [byteEvalInstrs, byteEvalInstr, locs5, locs4, locs3, locs2, locs1, setAt, eff_add_zero, hldA]
                obtain ⟨fM1, hfM1, hM1⟩ := byteEvalInstrs_det_prefix hpreS1 hm
                obtain ⟨fM2, stS1, rfl, hcS1, hM2⟩ := byteEvalInstrs_call_cons_elim hM1
                obtain ⟨_, hlocS1, sa, A2, hstkS1, hext2, hvSa, hdSa⟩ :=
                  H.h_mk_succ_n fM2 locs5 g1s m1s A1 _ o1 [] .normal stS1 hva hcS1
                have hstepL2 : ∀ f, byteEvalInstr env (f + 1) (.localGet 1) stS1 =
                    .ok .normal { stS1 with stack := [l2, sa] } := by
                  intro f; simp [byteEvalInstr, hlocS1, hstkS1, locs5, locs4, locs3, locs2, locs1, setAt, hl1']
                obtain ⟨fM3, rfl, hM3⟩ := byteEvalInstrs_step hstepL2 hM2
                obtain ⟨hl2_2, hd2_2⟩ := hext2 l2 hl2_1
                obtain ⟨fM4, stG1, hfM4, hcG1, hM4⟩ := byteEvalInstrs_call_cons_elim hM3
                obtain ⟨_, hlocG1, rA, A3, hstkG1, hext3, hsoundA⟩ :=
                  hrec fM4 stS1.locals stS1.globals stS1.mem A2 sa l2 [] .normal stG1 (by omega) hvSa hl2_2 hcG1
                rcases stG1 with ⟨lg1, gg1, mg1, sg1⟩; dsimp only at hlocG1 hstkG1; subst hlocG1; subst hstkG1
                rcases byteEvalInstrs_ifEmpty_elim hM4 with ⟨hrA, fM5, rfl, hret1⟩ | ⟨_, fM5, rfl, hcont2⟩
                · rcases hret1 with ⟨_, h0 | h0, _⟩ | ⟨rfl, h0⟩ | ⟨_, rfl, h0⟩
                  · obtain ⟨hc, _⟩ := byteEvalInstrs_const_ret_elim h0; cases hc
                  · obtain ⟨hc, _⟩ := byteEvalInstrs_const_ret_elim h0; cases hc
                  · obtain ⟨_, rfl⟩ := byteEvalInstrs_const_ret_elim h0
                    refine ⟨rfl, A3, hext1.trans (hext2.trans hext3), fun _ _ _ => ?_⟩
                    rw [hl1eq]
                    exact MathLevel.geq_addSucc_max_left (Or.inl (by
                      rw [← hda, ← hdSa, ← hd2_1, ← hd2_2]; exact hsoundA hrA))
                  · obtain ⟨hc, _⟩ := byteEvalInstrs_const_ret_elim h0; cases hc
                · have hext13 := hext2.trans hext3
                  obtain ⟨hvb1_3, hdb1_3⟩ := hext13 b1 hvb1_1
                  obtain ⟨hl2_3, hd2_3⟩ := hext13 l2 hl2_1
                  have hspB1 := A3.node_spec b1 hvb1_3; rw [hdb1_3, hdenB1] at hspB1
                  have hldB := levelAddr_load8 mg1 b1 A3.mem_ok (A3.valid_bound b1 hvb1_3)
                  have hpreS2 : byteEvalInstrs env 12 [.localGet 10, .i32Const 8, .i32Add, .i32Load 2 0, .localGet 8]
                      { locals := stS1.locals, globals := gg1, mem := mg1, stack := [] } =
                      .ok .normal { locals := stS1.locals, globals := gg1, mem := mg1, stack := [o1, mg1.read32 (levelAddr b1 + 8)] } := by
                    simp [byteEvalInstrs, byteEvalInstr, hlocS1, locs5, locs4, locs3, locs2, locs1, setAt, eff_add_zero, hldB]
                  obtain ⟨fM6, hfM6, hM6⟩ := byteEvalInstrs_det_prefix hpreS2 hcont2
                  obtain ⟨fM7, stS2, rfl, hcS2, hM7⟩ := byteEvalInstrs_call_cons_elim hM6
                  obtain ⟨_, hlocS2, sb, A4, hstkS2, hext4, hvSb, hdSb⟩ :=
                    H.h_mk_succ_n fM7 stS1.locals gg1 mg1 A3 _ o1 [] .normal stS2 hspB1.2.2.1 hcS2
                  have hstepL2' : ∀ f, byteEvalInstr env (f + 1) (.localGet 1) stS2 =
                      .ok .normal { stS2 with stack := [l2, sb] } := by
                    intro f; simp [byteEvalInstr, hlocS2, hlocS1, hstkS2, locs5, locs4, locs3, locs2, locs1, setAt, hl1']
                  obtain ⟨fM8, rfl, hM8⟩ := byteEvalInstrs_step hstepL2' hM7
                  obtain ⟨hl2_4, hd2_4⟩ := hext4 l2 hl2_3
                  obtain ⟨fM9, stG2, hfM9, hcG2, hM9⟩ := byteEvalInstrs_call_cons_elim hM8
                  obtain ⟨_, _, rB, A5, hstkG2, hext5, hsoundB⟩ :=
                    hrec fM9 stS2.locals stS2.globals stS2.mem A4 sb l2 [] .normal stG2 (by omega) hvSb hl2_4 hcG2
                  obtain ⟨rfl, rfl⟩ := byteEvalInstrs_ret_elim hM9
                  refine ⟨rfl, A5, hext1.trans (hext13.trans (hext4.trans hext5)), fun r htk hne => ?_⟩
                  rw [hstkG2] at htk; simp only [takeResults, Option.some.injEq, List.cons.injEq, and_true] at htk
                  subst htk
                  rw [hl1eq]
                  exact MathLevel.geq_addSucc_max_left (Or.inr (by
                    rw [← hspB1.2.2.2.2, ← hdSb, ← hd2_1, ← hd2_3, ← hd2_4]; exact hsoundB hne))
              rcases hmaxThen1 with ⟨_, hm | hm, _⟩ | ⟨rfl, hm⟩ | ⟨_, rfl, hm⟩
              · obtain ⟨hc, _⟩ := hleftMax hm; cases hc
              · obtain ⟨hc, _⟩ := hleftMax hm; cases hc
              · obtain ⟨_, A', hext, hsound⟩ := hleftMax hm
                exact Or.inr ⟨rfl, A', hext, hsound⟩
              · obtain ⟨hc, _⟩ := hleftMax hm; cases hc
            · obtain ⟨rfl, rfl⟩ := byteEvalInstrs_nil_elim hmaxElse1
              exact Or.inl ⟨rfl, rfl, A1, hext1⟩
        rcases hgtThen with ⟨st1, hb | hb, hrest⟩ | ⟨rfl, hb⟩ | ⟨_, rfl, hb⟩
        · rcases hgtBody hb with ⟨_, hstk1, A1, hext1⟩ | ⟨hc, _⟩
          · have hdet0 : byteEvalInstrs env 5 [.i32Const 0] st1 = .ok .normal { st1 with stack := [0] } := by
              simp [byteEvalInstrs, byteEvalInstr, hstk1]
            obtain ⟨rfl, rfl⟩ := byteEvalInstrs_det hrest hdet0
            exact ⟨A1, hext1, fun r htk hne => by
              simp only [takeResults, Option.some.injEq, List.cons.injEq, and_true] at htk
              exact absurd htk.symm hne⟩
          · cases hc
        · rcases hgtBody hb with ⟨hc, _⟩ | ⟨hc, _⟩ <;> cases hc
        · rcases hgtBody hb with ⟨hc, _⟩ | ⟨_, A1, hext1, hsound⟩
          · cases hc
          · exact ⟨A1, hext1, hsound⟩
        · rcases hgtBody hb with ⟨hc, _⟩ | ⟨hc, _⟩ <;> cases hc
      · have hdet0 : byteEvalInstrs env 5 [.i32Const 0]
            { locals := locs4, globals := gls, mem := mem, stack := [] } =
            .ok .normal { locals := locs4, globals := gls, mem := mem, stack := [0] } := rfl
        obtain ⟨rfl, rfl⟩ := byteEvalInstrs_det hgtElse hdet0
        exact ⟨A, ArenaExtends.refl A, fun r htk hne => by
          simp only [takeResults, Option.some.injEq, List.cons.injEq, and_true] at htk
          exact absurd htk.symm hne⟩
    rcases byteEvalInstrs_ifEmpty_elim h11 with ⟨hz2, f12, rfl, hz2Then⟩ | ⟨_, f12, rfl, hz2Else⟩
    · have hb2z : b2 = 0 := beq_iff_eq.mp ((boolToU32_ne_zero_iff _).mp hz2)
      have hbase2z : (A.denote l2).base = .zero := by
        rw [← hdb2, hb2z]; exact (A.zero_iff 0 (hb2z ▸ hvb2)).mpr rfl
      have hgeBody : byteEvalInstrs env 12 [.localGet 8, .localGet 9, .i32GeU, .ifElse .empty [.i32Const 1, .ret] []]
          { locals := locs4, globals := gls, mem := mem, stack := [] } =
          if o2 ≤ o1 then
            .ok .ret { locals := locs4, globals := gls, mem := mem, stack := [1] }
          else
            .ok .normal { locals := locs4, globals := gls, mem := mem, stack := [] } := by
        by_cases hle : o2 ≤ o1
        · simp [byteEvalInstrs, byteEvalInstr, locs4, locs3, locs2, locs1, setAt, hle, boolToU32_ne_zero]
        · simp [byteEvalInstrs, byteEvalInstr, locs4, locs3, locs2, locs1, setAt, hle, boolToU32_ne_zero]
      by_cases hle : o2 ≤ o1
      · simp only [hle, ↓reduceIte] at hgeBody
        rcases hz2Then with ⟨_, h0 | h0, _⟩ | ⟨rfl, h0⟩ | ⟨_, rfl, h0⟩
        · obtain ⟨hc, _⟩ := byteEvalInstrs_det h0 hgeBody; cases hc
        · obtain ⟨hc, _⟩ := byteEvalInstrs_det h0 hgeBody; cases hc
        · obtain ⟨_, rfl⟩ := byteEvalInstrs_det h0 hgeBody
          have holeNat : (A.denote l2).succOffset ≤ (A.denote l1).succOffset := by
            rw [← ho1, ← ho2]; exact UInt32.le_iff_toNat_le.mp hle
          exact ⟨A, ArenaExtends.refl A, fun _ _ _ => MathLevel.geq_const_base hbase2z holeNat⟩
        · obtain ⟨hc, _⟩ := byteEvalInstrs_det h0 hgeBody; cases hc
      · simp only [hle, ↓reduceIte] at hgeBody
        rcases hz2Then with ⟨st1, h0 | h0, hrest⟩ | ⟨rfl, h0⟩ | ⟨_, rfl, h0⟩
        · obtain ⟨_, rfl⟩ := byteEvalInstrs_det h0 hgeBody
          exact htail (by omega) hrest
        · obtain ⟨hc, _⟩ := byteEvalInstrs_det h0 hgeBody; cases hc
        · obtain ⟨hc, _⟩ := byteEvalInstrs_det h0 hgeBody; cases hc
        · obtain ⟨hc, _⟩ := byteEvalInstrs_det h0 hgeBody; cases hc
    · exact htail (by omega) hz2Else

-- =============================================================================
-- 6. Flagship Soundness Theorems: `$level_is_geq_core`, `$level_is_geq`, `$level_is_equiv`
-- =============================================================================

/--
  Internal strong-induction theorem for `$level_is_geq_core` (all 511 bytes):
  For ANY `fuel`, ANY valid `l1, l2` in a well-founded `LevelArena mem`, whenever
  evaluating `levelIsGeqCoreInstrs` finishes (`.normal` or `.ret`), the resulting memory
  extends `A` and if the returned `i32` is nonzero (`≠ 0`), then `(A.denote l1).geq (A.denote l2)`
  holds under ALL universe valuations `v : Nat → Nat`!
-/
theorem eval_level_is_geq_core_sound {env : ModuleEnv} (H : LevelOrderEnv env) :
    ∀ (fuel : Nat) (l1 l2 : UInt32) (gls : Nat → UInt32) (mem : ByteMem) (A : LevelArena mem)
      (ctrl : Control) (st' : ByteState),
      A.valid l1 → A.valid l2 →
      (ctrl = .normal ∨ ctrl = .ret) →
      byteEvalInstrs env fuel levelIsGeqCoreInstrs
        { locals := initLocals [l1, l2], globals := gls, mem := mem, stack := [] } = .ok ctrl st' →
      ∃ A' : LevelArena st'.mem, ArenaExtends A A' ∧
        ∀ res, takeResults 1 st'.stack = some [res] → res ≠ 0 → (A.denote l1).geq (A.denote l2) := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro l1 l2 gls mem A ctrl st' hl1 hl2 hctrl hev
    have hrec : GeqCoreCallHyp env fuel := by
      intro f locs' gls' mem' A' x1 x2 rest c' stC hf hx1 hx2 hcall
      obtain ⟨rfl, fsub, spec, body, args, callerStack, ctrlC, resSt, retVals,
        hfEq, henv, hdec, hpop, hctrlC, hevC, htake, rfl⟩ := byteEvalInstr_call_elim hcall
      rw [H.h_geq_core] at henv; cases henv
      rw [decode_level_is_geq_core] at hdec; cases hdec
      simp only [popArgs, List.nil_append, List.cons_append] at hpop; cases hpop
      have hlt : fsub < fuel := by omega
      obtain ⟨A'', hext, hsound⟩ := ih fsub hlt x1 x2 gls' mem' A' ctrlC resSt hx1 hx2 hctrlC hevC
      cases hs : resSt.stack with
      | nil => simp [takeResults, hs] at htake
      | cons v vs =>
        simp only [takeResults, hs, Option.some.injEq] at htake
        subst htake
        exact ⟨rfl, rfl, v, A'', rfl, hext, fun hne => hsound v (by simp [takeResults, hs]) hne⟩
    have h123456 : byteEvalInstrs env fuel
        (geqCoreChunk1 ++ (geqCoreChunk2 ++ (geqCoreChunk3 ++ (geqCoreChunk4 ++ (geqCoreChunk5 ++ geqCoreChunk6)))))
        { locals := initLocals [l1, l2], globals := gls, mem := mem, stack := [] } = .ok ctrl st' := by
      simpa [levelIsGeqCoreInstrs, List.append_assoc] using hev
    rcases byteEvalInstrs_append_elim h123456 with ⟨hne1, hc1⟩ | ⟨st1, f2, hf2, hc1, h23456⟩
    · rcases geqCoreChunk1_sound A hl1 hl2 hc1 with ⟨hnorm, _⟩ | ⟨_, A', hext, hs⟩
      · exact absurd hnorm hne1
      · exact ⟨A', hext, hs⟩
    · rcases geqCoreChunk1_sound A hl1 hl2 hc1 with ⟨_, hstk1, hcl1, A1, hext1⟩ | ⟨hret, _⟩
      · obtain ⟨hl1_1, hd1_1⟩ := hext1 l1 hl1; obtain ⟨hl2_1, hd2_1⟩ := hext1 l2 hl2
        rw [← hd1_1, ← hd2_1] at hcl1
        rcases st1 with ⟨l1s, g1s, m1s, s1s⟩; dsimp only at hstk1; subst hstk1
        rcases byteEvalInstrs_append_elim h23456 with ⟨hne2, hc2⟩ | ⟨st2, f3, hf3, hc2, h3456⟩
        · rcases geqCoreChunk2_sound hrec A1 hf2 hl1_1 hl2_1 hcl1 hc2 with ⟨hnorm, _⟩ | ⟨_, A', hext2, hs⟩
          · exact absurd hnorm hne2
          · exact ⟨A', hext1.trans hext2, fun r ht hne => by rw [← hd1_1, ← hd2_1]; exact hs r ht hne⟩
        · rcases geqCoreChunk2_sound hrec A1 hf2 hl1_1 hl2_1 hcl1 hc2 with ⟨_, hstk2, hcl2, A2, hext2⟩ | ⟨hret, _⟩
          · obtain ⟨hl1_2, hd1_2⟩ := hext2 l1 hl1_1; obtain ⟨hl2_2, hd2_2⟩ := hext2 l2 hl2_1
            rw [← hd1_2, ← hd2_2] at hcl2
            rcases st2 with ⟨l2s, g2s, m2s, s2s⟩; dsimp only at hstk2; subst hstk2
            rcases byteEvalInstrs_append_elim h3456 with ⟨hne3, hc3⟩ | ⟨st3, f4, hf4, hc3, h456⟩
            · rcases geqCoreChunk3_sound H hrec A2 (by omega) hl1_2 hl2_2 hcl2 hc3 with ⟨hnorm, _⟩ | ⟨_, A', hext3, hs⟩
              · exact absurd hnorm hne3
              · exact ⟨A', hext1.trans (hext2.trans hext3), fun r ht hne => by
                  rw [← hd1_1, ← hd2_1, ← hd1_2, ← hd2_2]; exact hs r ht hne⟩
            · rcases geqCoreChunk3_sound H hrec A2 (by omega) hl1_2 hl2_2 hcl2 hc3 with ⟨_, hstk3, hcl3, A3, hext3⟩ | ⟨hret, _⟩
              · obtain ⟨hl1_3, hd1_3⟩ := hext3 l1 hl1_2; obtain ⟨hl2_3, hd2_3⟩ := hext3 l2 hl2_2
                rw [← hd1_3, ← hd2_3] at hcl3
                rcases st3 with ⟨l3s, g3s, m3s, s3s⟩; dsimp only at hstk3; subst hstk3
                rcases byteEvalInstrs_append_elim h456 with ⟨hne4, hc4⟩ | ⟨st4, f5, hf5, hc4, h56⟩
                · rcases geqCoreChunk4_sound hrec A3 (by omega) hl1_3 hl2_3 hcl3 hc4 with ⟨hnorm, _⟩ | ⟨_, A', hext4, hs⟩
                  · exact absurd hnorm hne4
                  · exact ⟨A', hext1.trans (hext2.trans (hext3.trans hext4)), fun r ht hne => by
                      rw [← hd1_1, ← hd2_1, ← hd1_2, ← hd2_2, ← hd1_3, ← hd2_3]; exact hs r ht hne⟩
                · rcases geqCoreChunk4_sound hrec A3 (by omega) hl1_3 hl2_3 hcl3 hc4 with ⟨_, hstk4, hcl4, A4, hext4⟩ | ⟨hret, _⟩
                  · obtain ⟨hl1_4, hd1_4⟩ := hext4 l1 hl1_3; obtain ⟨hl2_4, hd2_4⟩ := hext4 l2 hl2_3
                    rw [← hd1_4, ← hd2_4] at hcl4
                    rcases st4 with ⟨l4s, g4s, m4s, s4s⟩; dsimp only at hstk4; subst hstk4
                    rcases byteEvalInstrs_append_elim h56 with ⟨hne5, hc5⟩ | ⟨st5, f6, hf6, hc5, h6⟩
                    · rcases geqCoreChunk5_sound hrec A4 (by omega) hl1_4 hl2_4 hcl4 hc5 with ⟨hnorm, _⟩ | ⟨_, A', hext5, hs⟩
                      · exact absurd hnorm hne5
                      · exact ⟨A', hext1.trans (hext2.trans (hext3.trans (hext4.trans hext5))), fun r ht hne => by
                          rw [← hd1_1, ← hd2_1, ← hd1_2, ← hd2_2, ← hd1_3, ← hd2_3, ← hd1_4, ← hd2_4]
                          exact hs r ht hne⟩
                    · rcases geqCoreChunk5_sound hrec A4 (by omega) hl1_4 hl2_4 hcl4 hc5 with ⟨_, hstk5, hcl5, A5, hext5⟩ | ⟨hret, _⟩
                      · obtain ⟨hl1_5, hd1_5⟩ := hext5 l1 hl1_4; obtain ⟨hl2_5, hd2_5⟩ := hext5 l2 hl2_4
                        rw [← hd1_5, ← hd2_5] at hcl5
                        rcases st5 with ⟨l5s, g5s, m5s, s5s⟩; dsimp only at hstk5; subst hstk5
                        obtain ⟨A6, hext6, hs6⟩ := geqCoreChunk6_sound H hrec A5 (by omega) hl1_5 hl2_5 hcl5 h6 hctrl
                        exact ⟨A6, hext1.trans (hext2.trans (hext3.trans (hext4.trans (hext5.trans hext6)))),
                          fun r ht hne => by
                            rw [← hd1_1, ← hd2_1, ← hd1_2, ← hd2_2, ← hd1_3, ← hd2_3, ← hd1_4, ← hd2_4, ← hd1_5, ← hd2_5]
                            exact hs6 r ht hne⟩
                      · cases hret
                  · cases hret
              · cases hret
          · cases hret
      · cases hret

/--
  **Flagship Theorem 1 (`$level_is_geq_core` Soundness — 511 bytes of real Wasm32 bytecode):**
  Whenever executing `rawBody_level_is_geq_core` returns `[res]` with `res ≠ 0` on valid levels
  `l1, l2` in a well-founded `LevelArena`, `(A.denote l1).geq (A.denote l2)` holds for ALL
  universe valuations `v : Nat → Nat`!
-/
theorem level_is_geq_core_sound {env : ModuleEnv} (H : LevelOrderEnv env)
    {fuel : Nat} {l1 l2 res : UInt32} {gls gls' : Nat → UInt32} {mem mem' : ByteMem}
    (A : LevelArena mem) (hl1 : A.valid l1) (hl2 : A.valid l2) (hres : res ≠ 0)
    (hexec : byteExecRaw env fuel rawBody_level_is_geq_core [l1, l2] gls mem = some ([res], gls', mem')) :
    (A.denote l1).geq (A.denote l2) := by
  unfold byteExecRaw at hexec
  rw [decode_level_is_geq_core] at hexec
  dsimp only at hexec
  cases hev : byteEvalInstrs env fuel levelIsGeqCoreInstrs
      { locals := initLocals [l1, l2], globals := gls, mem := mem, stack := [] } with
  | trap _ => rw [hev] at hexec; cases hexec
  | ok ctrl st' =>
    rw [hev] at hexec
    cases ctrl with
    | br _ => cases hexec
    | normal =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hexec
      obtain ⟨hstk, _, _⟩ := hexec
      obtain ⟨_, _, hsound⟩ := eval_level_is_geq_core_sound H fuel l1 l2 gls mem A .normal st' hl1 hl2 (Or.inl rfl) hev
      exact hsound res (by simp [takeResults, hstk]) hres
    | ret =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hexec
      obtain ⟨hstk, _, _⟩ := hexec
      obtain ⟨_, _, hsound⟩ := eval_level_is_geq_core_sound H fuel l1 l2 gls mem A .ret st' hl1 hl2 (Or.inr rfl) hev
      exact hsound res (by simp [takeResults, hstk]) hres

/--
  **Flagship Theorem 2 (`$level_is_geq` Soundness — 32 bytes of real Wasm32 bytecode):**
  Whenever executing `rawBody_level_is_geq` returns `[res]` with `res ≠ 0` on valid levels
  `l1, l2`, `(A.denote l1).geq (A.denote l2)` holds for ALL universe valuations `v : Nat → Nat`!
-/
theorem level_is_geq_sound {env : ModuleEnv} (H : LevelOrderEnv env)
    {fuel : Nat} {l1 l2 res : UInt32} {gls gls' : Nat → UInt32} {mem mem' : ByteMem}
    (A : LevelArena mem) (hl1 : A.valid l1) (hl2 : A.valid l2) (hres : res ≠ 0)
    (hexec : byteExecRaw env fuel rawBody_level_is_geq [l1, l2] gls mem = some ([res], gls', mem')) :
    (A.denote l1).geq (A.denote l2) := by
  by_cases heq : l1 = l2
  · subst heq; exact MathLevel.geq_refl _
  · by_cases hz : l2 = 0
    · subst hz; rw [(A.zero_iff 0 hl2).mpr rfl]; exact MathLevel.geq_zero _
    · unfold byteExecRaw at hexec
      rw [decode_level_is_geq] at hexec
      dsimp only at hexec
      cases hev : byteEvalInstrs env fuel levelIsGeqInstrs
          { locals := initLocals [l1, l2], globals := gls, mem := mem, stack := [] } with
      | trap _ => rw [hev] at hexec; cases hexec
      | ok ctrl st' =>
        rw [hev] at hexec
        have hctrl : ctrl = .normal ∨ ctrl = .ret := by
          cases ctrl <;> first | exact Or.inl rfl | exact Or.inr rfl | cases hexec
        have hstk : st'.stack = [res] := by
          rcases hctrl with rfl | rfl <;> (simp only [Option.some.injEq, Prod.mk.injEq] at hexec; exact hexec.1)
        have hbeqF : (l1 == l2) = false := beq_eq_false_iff_ne.mpr heq
        have hzF : (l2 == 0) = false := beq_eq_false_iff_ne.mpr hz
        have hpre : byteEvalInstrs env 20 [
            .localGet 0, .localGet 1, .i32Eq, .ifElse .empty [.i32Const 1, .ret] [],
            .localGet 1, .i32Eqz, .ifElse .empty [.i32Const 1, .ret] [], .localGet 0]
            { locals := initLocals [l1, l2], globals := gls, mem := mem, stack := [] } =
            .ok .normal { locals := initLocals [l1, l2], globals := gls, mem := mem, stack := [l1] } := by
          simp [byteEvalInstrs, byteEvalInstr, initLocals, List.getD, hbeqF, hzF, boolToU32_ne_zero]
        obtain ⟨f1, _, h1⟩ := byteEvalInstrs_det_prefix hpre hev
        obtain ⟨f2, st1, rfl, hcN1, h2⟩ := byteEvalInstrs_call_cons_elim h1
        obtain ⟨_, hloc1, n1, A1, hstk1, hext1, hvn1, heqv1⟩ :=
          H.h_normalize f2 _ gls mem A l1 [] .normal st1 hl1 hcN1
        have hstepL2 : ∀ f, byteEvalInstr env (f + 1) (.localGet 1) st1 =
            .ok .normal { st1 with stack := [l2, n1] } := by
          intro f; simp [byteEvalInstr, hloc1, hstk1, initLocals, List.getD]
        obtain ⟨f3, rfl, h3⟩ := byteEvalInstrs_step hstepL2 h2
        obtain ⟨hl2_1, hd2_1⟩ := hext1 l2 hl2
        obtain ⟨f4, st2, hf4, hcN2, h4⟩ := byteEvalInstrs_call_cons_elim h3
        obtain ⟨_, _, n2, A2, hstk2, hext2, hvn2, heqv2⟩ :=
          H.h_normalize f4 st1.locals st1.globals st1.mem A1 l2 [n1] .normal st2 hl2_1 hcN2
        obtain ⟨hvn1_2, hdn1_2⟩ := hext2 n1 hvn1
        obtain ⟨f5, st3, rfl, hcCore, h5⟩ := byteEvalInstrs_call_cons_elim h4
        obtain ⟨rfl, rfl⟩ := byteEvalInstrs_nil_elim h5
        obtain ⟨_, fsub, spec, body, args, callerStack, ctrlC, resSt, retVals,
          _, henv, hdec, hpop, hctrlC, hevC, htake, hst3Eq⟩ := byteEvalInstr_call_elim hcCore
        rw [H.h_geq_core] at henv; cases henv
        rw [decode_level_is_geq_core] at hdec; cases hdec
        rw [hstk2] at hpop; simp only [popArgs, List.nil_append, List.cons_append] at hpop; cases hpop
        obtain ⟨_, _, hsound⟩ := eval_level_is_geq_core_sound H fsub n1 n2 st2.globals st2.mem A2 ctrlC resSt
          hvn1_2 hvn2 hctrlC hevC
        have hrv : retVals = [res] := by
          rw [hst3Eq] at hstk; simpa using hstk
        have hgeqN : (A2.denote n1).geq (A2.denote n2) := hsound res (hrv ▸ htake) hres
        rw [hdn1_2] at hgeqN
        exact MathLevel.geq_of_equiv heqv1 (by rw [← hd2_1]; exact heqv2) hgeqN

/--
  **Flagship Theorem 3 (`$level_is_equiv` Soundness — 57 bytes of real Wasm32 bytecode):**
  Whenever executing `rawBody_level_is_equiv` returns `[res]` with `res ≠ 0` on valid levels
  `l1, l2`, `(A.denote l1).equiv (A.denote l2)` holds for ALL universe valuations `v : Nat → Nat`!
-/
theorem level_is_equiv_sound {env : ModuleEnv} (H : LevelOrderEnv env)
    {fuel : Nat} {l1 l2 res : UInt32} {gls gls' : Nat → UInt32} {mem mem' : ByteMem}
    (A : LevelArena mem) (hl1 : A.valid l1) (hl2 : A.valid l2) (hres : res ≠ 0)
    (hexec : byteExecRaw env fuel rawBody_level_is_equiv [l1, l2] gls mem = some ([res], gls', mem')) :
    (A.denote l1).equiv (A.denote l2) := by
  by_cases heq : l1 = l2
  · subst heq; exact MathLevel.equiv_refl _
  · unfold byteExecRaw at hexec
    rw [decode_level_is_equiv] at hexec
    dsimp only at hexec
    cases hev : byteEvalInstrs env fuel levelIsEquivInstrs
        { locals := initLocals [l1, l2], globals := gls, mem := mem, stack := [] } with
    | trap _ => rw [hev] at hexec; cases hexec
    | ok ctrl st' =>
      rw [hev] at hexec
      have hctrl : ctrl = .normal ∨ ctrl = .ret := by
        cases ctrl <;> first | exact Or.inl rfl | exact Or.inr rfl | cases hexec
      have hstk : st'.stack = [res] := by
        rcases hctrl with rfl | rfl <;> (simp only [Option.some.injEq, Prod.mk.injEq] at hexec; exact hexec.1)
      have hbeqF : (l1 == l2) = false := beq_eq_false_iff_ne.mpr heq
      have hpre : byteEvalInstrs env 15 [
          .localGet 0, .localGet 1, .i32Eq, .ifElse .empty [.i32Const 1, .ret] [], .localGet 0]
          { locals := initLocals [l1, l2], globals := gls, mem := mem, stack := [] } =
          .ok .normal { locals := initLocals [l1, l2], globals := gls, mem := mem, stack := [l1] } := by
        simp [byteEvalInstrs, byteEvalInstr, initLocals, List.getD, hbeqF, boolToU32_ne_zero]
      obtain ⟨f1, _, h1⟩ := byteEvalInstrs_det_prefix hpre hev
      obtain ⟨f2, st1, rfl, hcN1, h2⟩ := byteEvalInstrs_call_cons_elim h1
      obtain ⟨_, hloc1, n1, A1, hstk1, hext1, hvn1, heqv1⟩ :=
        H.h_normalize f2 _ gls mem A l1 [] .normal st1 hl1 hcN1
      let locs1 := setAt (initLocals [l1, l2]) 2 n1
      have hpre2 : byteEvalInstrs env 10 [.localSet 2, .localGet 1] st1 =
          .ok .normal { locals := locs1, globals := st1.globals, mem := st1.mem, stack := [l2] } := by
        rcases st1 with ⟨l1s, g1s, m1s, s1s⟩; dsimp only at hloc1 hstk1; subst hloc1; subst hstk1
        simp [byteEvalInstrs, byteEvalInstr, locs1, setAt, initLocals, List.getD]
      obtain ⟨f3, _, h3⟩ := byteEvalInstrs_det_prefix hpre2 h2
      obtain ⟨hl2_1, hd2_1⟩ := hext1 l2 hl2
      obtain ⟨f4, st2, rfl, hcN2, h4⟩ := byteEvalInstrs_call_cons_elim h3
      obtain ⟨_, hloc2, n2, A2, hstk2, hext2, hvn2, heqv2⟩ :=
        H.h_normalize f4 locs1 st1.globals st1.mem A1 l2 [] .normal st2 hl2_1 hcN2
      obtain ⟨hvn1_2, hdn1_2⟩ := hext2 n1 hvn1
      have heqv2' : (A2.denote n2).equiv (A.denote l2) := by rw [← hd2_1]; exact heqv2
      by_cases hn : n1 = n2
      · subst hn
        have h12 : (A1.denote n1).equiv (A2.denote n1) := by rw [hdn1_2]; exact MathLevel.equiv_refl _
        exact MathLevel.equiv_trans (MathLevel.equiv_symm heqv1) (MathLevel.equiv_trans h12 heqv2')
      · let locs2 := setAt locs1 3 n2
        have hneqF : (n1 == n2) = false := beq_eq_false_iff_ne.mpr hn
        have hpre3 : byteEvalInstrs env 18 [
            .localSet 3, .localGet 2, .localGet 3, .i32Eq, .ifElse .empty [.i32Const 1, .ret] [],
            .localGet 2, .localGet 3] st2 =
            .ok .normal { locals := locs2, globals := st2.globals, mem := st2.mem, stack := [n2, n1] } := by
          rcases st2 with ⟨l2s, g2s, m2s, s2s⟩; dsimp only at hloc2 hstk2; subst hloc2; subst hstk2
          simp [byteEvalInstrs, byteEvalInstr, locs2, locs1, setAt, hneqF, boolToU32_ne_zero]
        obtain ⟨f5, _, h5⟩ := byteEvalInstrs_det_prefix hpre3 h4
        obtain ⟨f6, st3, rfl, hcG1, h6⟩ := byteEvalInstrs_call_cons_elim h5
        obtain ⟨_, fsub1, spec1, body1, args1, cs1, ctrlC1, resSt1, rv1,
          _, henv1, hdec1, hpop1, hctrlC1, hevC1, htake1, hst3Eq⟩ := byteEvalInstr_call_elim hcG1
        rw [H.h_geq_core] at henv1; cases henv1
        rw [decode_level_is_geq_core] at hdec1; cases hdec1
        simp only [popArgs, List.nil_append, List.cons_append] at hpop1; cases hpop1
        obtain ⟨A3, hext3, hsound1⟩ := eval_level_is_geq_core_sound H fsub1 n1 n2 st2.globals st2.mem A2 ctrlC1 resSt1
          hvn1_2 hvn2 hctrlC1 hevC1
        cases hs1 : resSt1.stack with
        | nil => simp [takeResults, hs1] at htake1
        | cons r1 rs1 =>
          simp only [takeResults, hs1, Option.some.injEq] at htake1
          subst htake1
          have hstepEqz : ∀ f, byteEvalInstr env (f + 1) .i32Eqz st3 =
              .ok .normal { st3 with stack := [boolToU32 (r1 == 0)] } := by
            intro f; rw [hst3Eq]; rfl
          obtain ⟨f7, rfl, h7⟩ := byteEvalInstrs_step hstepEqz h6
          rcases byteEvalInstrs_ifEmpty_elim h7 with ⟨hc0, f8, hf8, hret0⟩ | ⟨hc0, f8, hf8, hcont⟩
          · rcases hret0 with ⟨_, h0 | h0, _⟩ | ⟨rfl, h0⟩ | ⟨_, rfl, h0⟩
            · obtain ⟨hc, _⟩ := byteEvalInstrs_const_ret_elim h0; cases hc
            · obtain ⟨hc, _⟩ := byteEvalInstrs_const_ret_elim h0; cases hc
            · obtain ⟨_, hstEq⟩ := byteEvalInstrs_const_ret_elim h0
              rw [hstEq] at hstk; simp only [List.cons.injEq, and_true] at hstk
              exact absurd hstk.symm hres
            · obtain ⟨hc, _⟩ := byteEvalInstrs_const_ret_elim h0; cases hc
          · have hr1ne : r1 ≠ 0 := beq_eq_false_iff_ne.mp ((boolToU32_eq_zero_iff _).mp hc0)
            have hgeq12 : (A2.denote n1).geq (A2.denote n2) := hsound1 r1 (by simp [takeResults, hs1]) hr1ne
            have hpre4 : byteEvalInstrs env 10 [.localGet 3, .localGet 2]
                { locals := st3.locals, globals := st3.globals, mem := st3.mem, stack := [] } =
                .ok .normal { locals := st3.locals, globals := st3.globals, mem := st3.mem, stack := [n1, n2] } := by
              rw [hst3Eq]; simp [byteEvalInstrs, byteEvalInstr, locs2, locs1, setAt]
            obtain ⟨f9, _, h9⟩ := byteEvalInstrs_det_prefix hpre4 hcont
            obtain ⟨f10, st4, rfl, hcG2, h10⟩ := byteEvalInstrs_call_cons_elim h9
            obtain ⟨rfl, rfl⟩ := byteEvalInstrs_nil_elim h10
            obtain ⟨_, fsub2, spec2, body2, args2, cs2, ctrlC2, resSt2, rv2,
              _, henv2, hdec2, hpop2, hctrlC2, hevC2, htake2, hst4Eq⟩ := byteEvalInstr_call_elim hcG2
            rw [H.h_geq_core] at henv2; cases henv2
            rw [decode_level_is_geq_core] at hdec2; cases hdec2
            simp only [popArgs, List.nil_append, List.cons_append] at hpop2; cases hpop2
            obtain ⟨hvn1_3, hdn1_3⟩ := hext3 n1 hvn1_2
            obtain ⟨hvn2_3, hdn2_3⟩ := hext3 n2 hvn2
            rw [hst3Eq] at hevC2
            obtain ⟨_, _, hsound2⟩ := eval_level_is_geq_core_sound H fsub2 n2 n1 resSt1.globals resSt1.mem
              A3 ctrlC2 resSt2 hvn2_3 hvn1_3 hctrlC2 hevC2
            have hrv2 : rv2 = [res] := by rw [hst4Eq] at hstk; simpa using hstk
            have hgeq21 : (A2.denote n2).geq (A2.denote n1) := by
              have hg := hsound2 res (hrv2 ▸ htake2) hres
              rw [hdn1_3, hdn2_3] at hg; exact hg
            have heqvN : (A2.denote n1).equiv (A2.denote n2) :=
              (MathLevel.equiv_iff_geq_and_geq _ _).mpr ⟨hgeq12, hgeq21⟩
            rw [hdn1_2] at heqvN
            exact MathLevel.equiv_trans (MathLevel.equiv_symm heqv1) (MathLevel.equiv_trans heqvN heqv2')

-- =============================================================================
-- 7. Unconditional Fast-Path Theorems (Zero Assumptions on `env` or `mem`!)
-- =============================================================================

/-- Unconditional fast-path reflexivity of `$level_is_geq`: returns `[1]` in O(1) with zero reads/writes. -/
theorem level_is_geq_refl (env : ModuleEnv) (l : UInt32) (gls : Nat → UInt32) (mem : ByteMem) :
    byteExecRaw env 20 rawBody_level_is_geq [l, l] gls mem = some ([1], gls, mem) := by
  unfold byteExecRaw; rw [decode_level_is_geq]
  simp only [levelIsGeqInstrs, byteEvalInstrs, byteEvalInstr, initLocals, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some, beq_self_eq_true, boolToU32_ne_zero, ↓reduceIte]

/-- Unconditional fast-path `Zero` bottom of `$level_is_geq`: `level_is_geq(l, 0) = [1]` with zero reads/writes. -/
theorem level_is_geq_zero_right (env : ModuleEnv) (l : UInt32) (gls : Nat → UInt32) (mem : ByteMem) :
    byteExecRaw env 20 rawBody_level_is_geq [l, 0] gls mem = some ([1], gls, mem) := by
  by_cases h0 : l = 0
  · subst h0; exact level_is_geq_refl env 0 gls mem
  · have hbeqF : (l == 0) = false := beq_eq_false_iff_ne.mpr h0
    unfold byteExecRaw; rw [decode_level_is_geq]
    simp only [levelIsGeqInstrs, byteEvalInstrs, byteEvalInstr, initLocals, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, hbeqF, beq_self_eq_true,
      boolToU32_ne_zero, Bool.false_eq_true, ↓reduceIte]

/-- Unconditional fast-path reflexivity of `$level_is_equiv`: returns `[1]` in O(1) with zero reads/writes. -/
theorem level_is_equiv_refl (env : ModuleEnv) (l : UInt32) (gls : Nat → UInt32) (mem : ByteMem) :
    byteExecRaw env 20 rawBody_level_is_equiv [l, l] gls mem = some ([1], gls, mem) := by
  unfold byteExecRaw; rw [decode_level_is_equiv]
  simp only [levelIsEquivInstrs, byteEvalInstrs, byteEvalInstr, initLocals, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some, beq_self_eq_true, boolToU32_ne_zero, ↓reduceIte]

-- =============================================================================
-- 8. Wave 20 Track 1 (L0): Direct Real-Bytecode Discharge of `$level_mk_succ`
--    (func 30, 10 bytes) & `$level_normalize` (func 39, 242 bytes) over `ByteMem`
-- =============================================================================

/-- Exact decoded AST of `$level_mk_succ` (func 30, 10 bytes, proved by `rfl`). -/
def levelMkSuccInstrs : List Instr :=
  [.i32Const 1, .localGet 0, .i32Const 0, .call 29]

theorem decode_level_mk_succ :
    Decode.decodeBody Generated.Vertical.rawBody_level_mk_succ = some ⟨0, levelMkSuccInstrs⟩ := rfl

/-- Exact decoded AST of `$level_normalize` (func 39, 242 bytes, proved by `rfl`). -/
def levelNormalizeInstrs : List Instr := [
  .localGet 0, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
  .i32Const 0x05000000, .localGet 0, .i32Const 4, .i32Shl, .i32Add, .localSet 1,
  .localGet 1, .i32Load 2 0, .localSet 2,
  .localGet 2, .i32Const 4, .i32Eq, .ifElse .empty [.localGet 0, .ret] [],
  .localGet 1, .i32Const 4, .i32Add, .i32Load 2 0, .localSet 3,
  .localGet 2, .i32Const 1, .i32Eq, .ifElse .empty [
    .localGet 3, .call 39, .localSet 5,
    .localGet 5, .localGet 3, .i32Eq, .ifElse .empty [.localGet 0, .ret] [],
    .localGet 5, .call 30, .ret
  ] [],
  .localGet 1, .i32Const 8, .i32Add, .i32Load 2 0, .localSet 4,
  .localGet 2, .i32Const 2, .i32Eq, .ifElse .empty [
    .localGet 3, .call 39, .localGet 4, .call 39, .call 34, .ret
  ] [],
  .localGet 4, .call 39, .localSet 6,
  .localGet 6, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
  .localGet 6, .call 33, .ifElse .empty [
    .localGet 3, .call 39, .localGet 6, .call 34, .ret
  ] [],
  .localGet 3, .call 39, .localSet 5,
  .i32Const 0x05000000, .localGet 6, .i32Const 4, .i32Shl, .i32Add, .localSet 7,
  .localGet 7, .i32Load 2 0, .localSet 8,
  .localGet 8, .i32Const 2, .i32Eq, .ifElse .empty [
    .localGet 5, .localGet 7, .i32Const 4, .i32Add, .i32Load 2 0, .call 35, .call 39,
    .localGet 5, .localGet 7, .i32Const 8, .i32Add, .i32Load 2 0, .call 35, .call 39,
    .call 34, .ret
  ] [],
  .localGet 8, .i32Const 3, .i32Eq, .ifElse .empty [
    .localGet 5, .localGet 7, .i32Const 8, .i32Add, .i32Load 2 0, .call 35, .call 39,
    .localGet 6, .call 34, .ret
  ] [],
  .localGet 5, .localGet 6, .call 35
]

set_option maxRecDepth 8192 in
theorem decode_level_normalize :
    Decode.decodeBody rawBody_level_normalize = some ⟨8, levelNormalizeInstrs⟩ := rfl

-- Algebraic `MathLevel.equiv` laws used by `$level_mk_max`, `$level_mk_imax`, `$level_normalize`
private theorem equiv_succ_congr {a b : MathLevel} (h : a.equiv b) :
    (MathLevel.succ a).equiv (MathLevel.succ b) := fun ρ => by
  simp only [MathLevel.eval, h ρ]

private theorem equiv_max_congr {a1 b1 a2 b2 : MathLevel} (h1 : a1.equiv b1) (h2 : a2.equiv b2) :
    (MathLevel.max a1 a2).equiv (MathLevel.max b1 b2) := fun ρ => by
  simp only [MathLevel.eval, h1 ρ, h2 ρ]

private theorem equiv_imax_congr {a1 b1 a2 b2 : MathLevel} (h1 : a1.equiv b1) (h2 : a2.equiv b2) :
    (MathLevel.imax a1 a2).equiv (MathLevel.imax b1 b2) := fun ρ => by
  simp only [MathLevel.eval, h1 ρ, h2 ρ]

private theorem equiv_max_zero_left (b : MathLevel) :
    (MathLevel.max .zero b).equiv b := fun ρ => by
  simp only [MathLevel.eval, Nat.zero_max]

private theorem equiv_max_zero_right (a : MathLevel) :
    (MathLevel.max a .zero).equiv a := fun ρ => by
  simp only [MathLevel.eval, Nat.max_zero]

private theorem equiv_max_idem (a : MathLevel) :
    (MathLevel.max a a).equiv a := fun ρ => by
  simp only [MathLevel.eval, Nat.max_self]

private theorem equiv_max_succ_succ (a b : MathLevel) :
    (MathLevel.succ (MathLevel.max a b)).equiv (MathLevel.max (MathLevel.succ a) (MathLevel.succ b)) := fun ρ => by
  simp only [MathLevel.eval, Nat.max_def]
  split <;> split <;> omega

private theorem equiv_imax_zero_right (a : MathLevel) :
    (MathLevel.imax a .zero).equiv .zero := fun ρ => by
  simp only [MathLevel.eval, ↓reduceIte]

private theorem equiv_imax_zero_left (b : MathLevel) :
    (MathLevel.imax .zero b).equiv b := fun ρ => by
  simp only [MathLevel.eval, Nat.max_def]
  by_cases hb : b.eval ρ = 0 <;> simp [hb]

private theorem equiv_imax_one_left (b : MathLevel) :
    (MathLevel.imax (.succ .zero) b).equiv b := fun ρ => by
  simp only [MathLevel.eval, Nat.max_def]
  by_cases hb : b.eval ρ = 0
  · simp [hb]
  · simp only [hb, ↓reduceIte]; split <;> omega

private theorem equiv_imax_idem (a : MathLevel) :
    (MathLevel.imax a a).equiv a := fun ρ => by
  simp only [MathLevel.eval, Nat.max_self]
  by_cases ha : a.eval ρ = 0 <;> simp [ha]

private theorem equiv_imax_nonzero {a b : MathLevel} (h : ∀ ρ, 0 < b.eval ρ) :
    (MathLevel.imax a b).equiv (MathLevel.max a b) := fun ρ => by
  have hb : b.eval ρ ≠ 0 := Nat.ne_of_gt (h ρ)
  simp only [MathLevel.eval, hb, ↓reduceIte]

private theorem equiv_imax_max (a x y : MathLevel) :
    (MathLevel.imax a (MathLevel.max x y)).equiv (MathLevel.max (MathLevel.imax a x) (MathLevel.imax a y)) := fun ρ => by
  simp only [MathLevel.eval, Nat.max_def]
  by_cases hx : x.eval ρ = 0 <;> by_cases hy : y.eval ρ = 0 <;> simp [hx, hy] <;>
    repeat (split <;> try omega)

private theorem equiv_imax_imax (a x y : MathLevel) :
    (MathLevel.imax a (MathLevel.imax x y)).equiv (MathLevel.max (MathLevel.imax a y) (MathLevel.imax x y)) := fun ρ => by
  simp only [MathLevel.eval, Nat.max_def]
  by_cases hy : y.eval ρ = 0 <;> simp [hy] <;>
    repeat (split <;> try omega)

/--
  Bytecode-level environment for `L0` (`LevelOrder`):
  - ALL 11 level functions (`$level_is_geq_core`, `$level_is_geq`, `$level_is_equiv`,
    `$level_get_base`, `$level_get_offset`, `$level_mk_succ_n`, **`$level_mk_succ`**,
    **`$level_is_nonzero`**, **`$level_mk_max`**, **`$level_mk_imax`**, **`$level_normalize`**)
    execute directly from their exact SHA-256-locked Wasm32 bytecode!
  - Only the single leaf hash-consing allocator `$level_intern` (func 29) is parameterized
    (separately proved in `Proofs.ArenaAlloc.level_intern_miss_sound`).
-/
structure LevelOrderBytecodeEnv (env : ModuleEnv) : Prop where
  h_geq_core : env Deep.FuncId.level_is_geq_core =
    some { numParams := 2, numResults := 1, rawBytes := rawBody_level_is_geq_core }
  h_geq : env Deep.FuncId.level_is_geq =
    some { numParams := 2, numResults := 1, rawBytes := rawBody_level_is_geq }
  h_equiv : env Deep.FuncId.level_is_equiv =
    some { numParams := 2, numResults := 1, rawBytes := rawBody_level_is_equiv }
  h_get_base : env Generated.FuncId.level_get_base =
    some { numParams := 1, numResults := 1, rawBytes := Generated.rawBody_level_get_base }
  h_get_offset : env Generated.FuncId.level_get_offset =
    some { numParams := 1, numResults := 1, rawBytes := Generated.rawBody_level_get_offset }
  h_mk_succ_n_code : env Deep.FuncId.level_mk_succ_n =
    some { numParams := 2, numResults := 1, rawBytes := rawBody_level_mk_succ_n }
  h_mk_succ_code : env Deep.FuncId.level_mk_succ =
    some { numParams := 1, numResults := 1, rawBytes := Generated.Vertical.rawBody_level_mk_succ }
  h_is_nonzero_code : env Generated.FuncId.level_is_nonzero =
    some { numParams := 1, numResults := 1, rawBytes := Generated.rawBody_level_is_nonzero }
  h_mk_max_code : env Generated.FuncId.level_mk_max =
    some { numParams := 2, numResults := 1, rawBytes := Generated.rawBody_level_mk_max }
  h_mk_imax_code : env Generated.FuncId.level_mk_imax =
    some { numParams := 2, numResults := 1, rawBytes := Generated.rawBody_level_mk_imax }
  h_normalize_code : env Deep.FuncId.level_normalize =
    some { numParams := 1, numResults := 1, rawBytes := rawBody_level_normalize }
  h_intern_succ : ∀ fuel locs gls mem (A : LevelArena mem) a rest ctrl st',
    A.valid a →
    byteEvalInstr env fuel (.call 29)
      { locals := locs, globals := gls, mem := mem, stack := 0 :: a :: 1 :: rest } = .ok ctrl st' →
    ctrl = .normal ∧ st'.locals = locs ∧
    ∃ (res : UInt32) (A' : LevelArena st'.mem),
      st'.stack = res :: rest ∧ ArenaExtends A A' ∧
      A'.valid res ∧ A'.denote res = .succ (A.denote a)
  h_intern_max : ∀ fuel locs gls mem (A : LevelArena mem) a b rest ctrl st',
    A.valid a → A.valid b →
    byteEvalInstr env fuel (.call 29)
      { locals := locs, globals := gls, mem := mem, stack := b :: a :: 2 :: rest } = .ok ctrl st' →
    ctrl = .normal ∧ st'.locals = locs ∧
    ∃ (res : UInt32) (A' : LevelArena st'.mem),
      st'.stack = res :: rest ∧ ArenaExtends A A' ∧
      A'.valid res ∧ A'.denote res = .max (A.denote a) (A.denote b)
  h_intern_imax : ∀ fuel locs gls mem (A : LevelArena mem) a b rest ctrl st',
    A.valid a → A.valid b →
    byteEvalInstr env fuel (.call 29)
      { locals := locs, globals := gls, mem := mem, stack := b :: a :: 3 :: rest } = .ok ctrl st' →
    ctrl = .normal ∧ st'.locals = locs ∧
    ∃ (res : UInt32) (A' : LevelArena st'.mem),
      st'.stack = res :: rest ∧ ArenaExtends A A' ∧
      A'.valid res ∧ A'.denote res = .imax (A.denote a) (A.denote b)

theorem LevelArena.load32_tag {mem : ByteMem} (A : LevelArena mem) {id : UInt32} (hval : A.valid id) :
    mem.load32 (levelAddr id) = some (mem.read32 (levelAddr id)) :=
  levelAddr_load0 mem id A.mem_ok (A.valid_bound id hval)

theorem LevelArena.load32_a {mem : ByteMem} (A : LevelArena mem) {id : UInt32} (hval : A.valid id) :
    mem.load32 (levelAddr id + 4) = some (mem.read32 (levelAddr id + 4)) :=
  levelAddr_load4 mem id A.mem_ok (A.valid_bound id hval)

theorem LevelArena.load32_b {mem : ByteMem} (A : LevelArena mem) {id : UInt32} (hval : A.valid id) :
    mem.load32 (levelAddr id + 8) = some (mem.read32 (levelAddr id + 8)) :=
  levelAddr_load8 mem id A.mem_ok (A.valid_bound id hval)

private theorem levelAddr_fold (id : UInt32) : (0x05000000 : UInt32) + (id <<< 4) = levelAddr id := rfl

private theorem byteEvalInstrs_ret_ne_normal {env : ModuleEnv} {fuel : Nat} {st st' : ByteState}
    (h : byteEvalInstrs env fuel [.ret] st = .ok .normal st') : False := by
  cases fuel with | zero => simp [byteEvalInstrs] at h | succ f1 =>
  cases f1 with | zero => simp [byteEvalInstrs, byteEvalInstr] at h | succ _ =>
  simp [byteEvalInstrs, byteEvalInstr] at h

private theorem byteEvalInstrs_snoc_ret_ne_normal {env : ModuleEnv} :
    ∀ {xs : List Instr} {fuel : Nat} {st st' : ByteState},
      byteEvalInstrs env fuel (xs ++ [.ret]) st = .ok .normal st' → False
  | [], _, _, _, h => byteEvalInstrs_ret_ne_normal h
  | i :: is, fuel, st, st', h => by
    cases fuel with
    | zero => simp [byteEvalInstrs] at h
    | succ f =>
      simp only [List.cons_append, byteEvalInstrs] at h
      cases hi : byteEvalInstr env f i st with
      | ok c st1 =>
        rw [hi] at h
        cases c with
        | normal => exact byteEvalInstrs_snoc_ret_ne_normal h
        | ret => simp at h
        | br d => simp at h
      | trap _ => rw [hi] at h; cases h

private def instrNoBr : Instr → Bool
  | .br _ | .brIf _ | .block _ _ | .loop _ _ => false
  | .ifElse _ t e => t.all instrNoBr && e.all instrNoBr
  | _ => true

private theorem byteEval_noBr_ne_br {env : ModuleEnv} :
    ∀ fuel,
      (∀ i st d st', instrNoBr i = true → byteEvalInstr env fuel i st = .ok (.br d) st' → False) ∧
      (∀ is st d st', is.all instrNoBr = true → byteEvalInstrs env fuel is st = .ok (.br d) st' → False)
  | 0 => ⟨fun _ _ _ _ _ h => by simp [byteEvalInstr] at h,
          fun is _ _ _ _ h => by cases is <;> simp [byteEvalInstrs] at h⟩
  | fuel + 1 => by
    obtain ⟨ihI, ihIs⟩ := byteEval_noBr_ne_br fuel
    refine ⟨?_, ?_⟩
    · intro i st d st' hnb h
      cases i with
      | br _ | brIf _ | block _ _ | loop _ _ => simp [instrNoBr] at hnb
      | ifElse bt t e =>
        simp only [instrNoBr, Bool.and_eq_true] at hnb
        simp only [byteEvalInstr] at h
        cases hst : st.stack with
        | nil => rw [hst] at h; cases h
        | cons c rest =>
          rw [hst] at h; dsimp only at h
          by_cases hc : (c != 0) = true
          · simp only [hc, ↓reduceIte] at h
            cases hr : byteEvalInstrs env fuel t { st with stack := rest } with
            | ok ctrl st1 =>
              rw [hr] at h
              cases ctrl with
              | normal => simp at h
              | ret => simp at h
              | br k => exact ihIs t _ k st1 hnb.1 hr
            | trap _ => rw [hr] at h; cases h
          · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
            cases hr : byteEvalInstrs env fuel e { st with stack := rest } with
            | ok ctrl st1 =>
              rw [hr] at h
              cases ctrl with
              | normal => simp at h
              | ret => simp at h
              | br k => exact ihIs e _ k st1 hnb.2 hr
            | trap _ => rw [hr] at h; cases h
      | _ =>
        simp only [byteEvalInstr] at h
        repeat (first | cases h | (split at h))
    · intro is st d st' hnb h
      cases is with
      | nil => simp [byteEvalInstrs] at h
      | cons i rest =>
        simp only [List.all_cons, Bool.and_eq_true] at hnb
        simp only [byteEvalInstrs] at h
        cases hi : byteEvalInstr env fuel i st with
        | ok c st1 =>
          rw [hi] at h
          cases c with
          | normal => exact ihIs rest st1 d st' hnb.2 h
          | ret => simp at h
          | br k => exact ihI i st k st1 hnb.1 hi
        | trap _ => rw [hi] at h; cases h

private theorem byteEvalInstrs_noBr_ne_br {env : ModuleEnv} {fuel d : Nat} {is : List Instr}
    {st st' : ByteState}
    (h : byteEvalInstrs env fuel is st = .ok (.br d) st')
    (hnb : is.all instrNoBr = true := by simp [instrNoBr]) : False :=
  (byteEval_noBr_ne_br fuel).2 is st d st' hnb h

/-- Direct real-bytecode soundness of `$level_is_nonzero` (func 33, 91 bytes) in any `LevelOrderBytecodeEnv`. -/
theorem level_is_nonzero_bytecode_sound {env : ModuleEnv} (H : LevelOrderBytecodeEnv env) :
    ∀ fuel locs gls mem (A : LevelArena mem) l rest ctrl st',
      A.valid l →
      byteEvalInstr env fuel (.call Generated.FuncId.level_is_nonzero)
        { locals := locs, globals := gls, mem := mem, stack := l :: rest } = .ok ctrl st' →
      ctrl = .normal ∧ st'.locals = locs ∧ st'.globals = gls ∧ st'.mem = mem ∧
      ∃ r : UInt32, st'.stack = r :: rest ∧ (r ≠ 0 → ∀ ρ, 0 < (A.denote l).eval ρ) := by
  intro fuel
  refine Nat.strongRecOn fuel (fun fuel ih => ?_)
  · intro locs gls mem A l rest ctrl st' hl hcall
    obtain ⟨rfl, fsub, spec, body, args, cs, ctrlC, resSt, rv, hfsub, henv, hdec, hpop, hctrlC, hevC, htake, hstEq⟩ :=
      byteEvalInstr_call_elim hcall
    rw [H.h_is_nonzero_code] at henv; cases henv
    rw [decode_level_is_nonzero] at hdec; cases hdec
    simp only [popArgs, List.nil_append] at hpop; cases hpop
    have hlt := A.valid_bound l hl
    have hmem := A.mem_ok
    have hld0 := LevelArena.load32_tag A hl
    have hld4 := LevelArena.load32_a A hl
    have hld8 := LevelArena.load32_b A hl
    have htag := LevelArena.read_tag A hl
    have hshl4 : ((4 : UInt32) &&& 31) = 4 := by decide
    have hpre : byteEvalInstrs env 18 [
        .i32Const 0x05000000, .localGet 0, .i32Const 4, .i32Shl, .i32Add, .localSet 1,
        .localGet 1, .i32Load 2 0, .localSet 2]
        { locals := initLocals [l], globals := gls, mem := mem, stack := [] } =
        .ok .normal {
          locals := setAt (setAt (initLocals [l]) 1 (levelAddr l)) 2 (tagOf (A.denote l)),
          globals := gls, mem := mem, stack := [] } := by
      simp [byteEvalInstrs, byteEvalInstr, initLocals, List.getD, hshl4, levelAddr_fold, setAt,
        eff_add_zero, hld0, htag]
    obtain ⟨f1, hf1, h1⟩ := byteEvalInstrs_det_prefix hpre hevC
    cases hden : A.denote l with
    | succ u =>
      have hdet2 : byteEvalInstrs env 25 ([.localGet 2, .i32Const 1, .i32Eq, .ifElse .empty [.i32Const 1, .ret] []] ++
          [.localGet 2, .i32Const 2, .i32Eq,
           .ifElse .empty [
             .localGet 1, .i32Const 4, .i32Add, .i32Load 2 0, .call Generated.FuncId.level_is_nonzero,
             .ifElse .empty [.i32Const 1, .ret] [],
             .localGet 1, .i32Const 8, .i32Add, .i32Load 2 0, .call Generated.FuncId.level_is_nonzero, .ret] [],
           .localGet 2, .i32Const 3, .i32Eq,
           .ifElse .empty [
             .localGet 1, .i32Const 8, .i32Add, .i32Load 2 0, .call Generated.FuncId.level_is_nonzero, .ret] [],
           .i32Const 0])
          { locals := setAt (setAt (initLocals [l]) 1 (levelAddr l)) 2 (tagOf (A.denote l)),
            globals := gls, mem := mem, stack := [] } =
          .ok .ret {
            locals := setAt (setAt (initLocals [l]) 1 (levelAddr l)) 2 1,
            globals := gls, mem := mem, stack := [1] } := by
        simp [byteEvalInstrs, byteEvalInstr, hden, tagOf, setAt, boolToU32_ne_zero]
      obtain ⟨_, rfl⟩ := byteEvalInstrs_det hdet2 h1
      simp only [takeResults, Option.some.injEq] at htake; subst htake
      rw [hstEq]; exact ⟨rfl, rfl, rfl, rfl, 1, rfl, fun _ ρ => by simp [MathLevel.eval]⟩
    | zero =>
      have hdet : byteEvalInstrs env 40 [
          .localGet 2, .i32Const 1, .i32Eq, .ifElse .empty [.i32Const 1, .ret] [],
          .localGet 2, .i32Const 2, .i32Eq,
          .ifElse .empty [
            .localGet 1, .i32Const 4, .i32Add, .i32Load 2 0, .call Generated.FuncId.level_is_nonzero,
            .ifElse .empty [.i32Const 1, .ret] [],
            .localGet 1, .i32Const 8, .i32Add, .i32Load 2 0, .call Generated.FuncId.level_is_nonzero, .ret] [],
          .localGet 2, .i32Const 3, .i32Eq,
          .ifElse .empty [
            .localGet 1, .i32Const 8, .i32Add, .i32Load 2 0, .call Generated.FuncId.level_is_nonzero, .ret] [],
          .i32Const 0]
          { locals := setAt (setAt (initLocals [l]) 1 (levelAddr l)) 2 (tagOf (A.denote l)),
            globals := gls, mem := mem, stack := [] } =
          .ok .normal {
            locals := setAt (setAt (initLocals [l]) 1 (levelAddr l)) 2 0,
            globals := gls, mem := mem, stack := [0] } := by
        simp [byteEvalInstrs, byteEvalInstr, hden, tagOf, setAt, boolToU32_ne_zero]
      obtain ⟨_, rfl⟩ := byteEvalInstrs_det hdet h1
      simp only [takeResults, Option.some.injEq] at htake; subst htake
      rw [hstEq]; exact ⟨rfl, rfl, rfl, rfl, 0, rfl, fun h0 => absurd rfl h0⟩
    | param p =>
      have hdet : byteEvalInstrs env 40 [
          .localGet 2, .i32Const 1, .i32Eq, .ifElse .empty [.i32Const 1, .ret] [],
          .localGet 2, .i32Const 2, .i32Eq,
          .ifElse .empty [
            .localGet 1, .i32Const 4, .i32Add, .i32Load 2 0, .call Generated.FuncId.level_is_nonzero,
            .ifElse .empty [.i32Const 1, .ret] [],
            .localGet 1, .i32Const 8, .i32Add, .i32Load 2 0, .call Generated.FuncId.level_is_nonzero, .ret] [],
          .localGet 2, .i32Const 3, .i32Eq,
          .ifElse .empty [
            .localGet 1, .i32Const 8, .i32Add, .i32Load 2 0, .call Generated.FuncId.level_is_nonzero, .ret] [],
          .i32Const 0]
          { locals := setAt (setAt (initLocals [l]) 1 (levelAddr l)) 2 (tagOf (A.denote l)),
            globals := gls, mem := mem, stack := [] } =
          .ok .normal {
            locals := setAt (setAt (initLocals [l]) 1 (levelAddr l)) 2 4,
            globals := gls, mem := mem, stack := [0] } := by
        simp [byteEvalInstrs, byteEvalInstr, hden, tagOf, setAt, boolToU32_ne_zero]
      obtain ⟨_, rfl⟩ := byteEvalInstrs_det hdet h1
      simp only [takeResults, Option.some.injEq] at htake; subst htake
      rw [hstEq]; exact ⟨rfl, rfl, rfl, rfl, 0, rfl, fun h0 => absurd rfl h0⟩
    | max u v =>
      have hspec := A.node_spec l hl; rw [hden] at hspec
      obtain ⟨_, hva, hvb, hda, hdb⟩ := hspec
      have hpre2 : byteEvalInstrs env 20 [
          .localGet 2, .i32Const 1, .i32Eq, .ifElse .empty [.i32Const 1, .ret] [],
          .localGet 2, .i32Const 2, .i32Eq]
          { locals := setAt (setAt (initLocals [l]) 1 (levelAddr l)) 2 (tagOf (A.denote l)),
            globals := gls, mem := mem, stack := [] } =
          .ok .normal {
            locals := setAt (setAt (initLocals [l]) 1 (levelAddr l)) 2 2,
            globals := gls, mem := mem, stack := [1] } := by
        simp [byteEvalInstrs, byteEvalInstr, hden, tagOf, setAt, boolToU32, boolToU32_ne_zero]
      obtain ⟨f2, hf2, h2⟩ := byteEvalInstrs_det_prefix hpre2 h1
      rcases byteEvalInstrs_ifEmpty_elim h2 with ⟨_, f3, hf3, hbr⟩ | ⟨habs, _⟩
      · have hloadA : byteEvalInstrs env 12 [
            .localGet 1, .i32Const 4, .i32Add, .i32Load 2 0]
            { locals := setAt (setAt (initLocals [l]) 1 (levelAddr l)) 2 2,
              globals := gls, mem := mem, stack := [] } =
            .ok .normal {
              locals := setAt (setAt (initLocals [l]) 1 (levelAddr l)) 2 2,
              globals := gls, mem := mem, stack := [mem.read32 (levelAddr l + 4)] } := by
          simp [byteEvalInstrs, byteEvalInstr, setAt, eff_add_zero, hld4]
        rcases hbr with ⟨stM, hbn | hbn, _⟩ | ⟨rfl, hbr⟩ | ⟨_, hbrC, _⟩
        · exact False.elim (byteEvalInstrs_snoc_ret_ne_normal (xs := [
            .localGet 1, .i32Const 4, .i32Add, .i32Load 2 0, .call Generated.FuncId.level_is_nonzero,
            .ifElse .empty [.i32Const 1, .ret] [],
            .localGet 1, .i32Const 8, .i32Add, .i32Load 2 0, .call Generated.FuncId.level_is_nonzero]) hbn)
        · exact False.elim (byteEvalInstrs_noBr_ne_br hbn)
        · obtain ⟨f4, hf4, h4⟩ := byteEvalInstrs_det_prefix hloadA hbr
          obtain ⟨f5, stA, hf5, hcA, h5⟩ := byteEvalInstrs_call_cons_elim h4
          obtain ⟨_, hlocA, hgA, hmA, rA, hstkA, hnzA⟩ := ih f5 (by omega) _ gls mem A _ [] .normal stA hva hcA
          have h5' : byteEvalInstrs env f5
              [.ifElse .empty [.i32Const 1, .ret] [],
               .localGet 1, .i32Const 8, .i32Add, .i32Load 2 0, .call Generated.FuncId.level_is_nonzero, .ret]
              { locals := stA.locals, globals := stA.globals, mem := stA.mem, stack := [rA] } = .ok .ret resSt := by
            rcases stA with ⟨lA, gA, mA, sA⟩; dsimp only at hstkA; subst hstkA; exact h5
          rcases byteEvalInstrs_ifEmpty_elim h5' with ⟨hrA, _, _, hth⟩ | ⟨_, f6, hf6, hcont⟩
          · rcases hth with ⟨_, h0 | h0, _⟩ | ⟨_, h0⟩ | ⟨_, hc, _⟩
            · exact False.elim (byteEvalInstrs_snoc_ret_ne_normal (xs := [.i32Const 1]) h0)
            · exact False.elim (byteEvalInstrs_noBr_ne_br h0)
            · obtain ⟨_, hstEq'⟩ := byteEvalInstrs_const_ret_elim h0
              rw [hstEq'] at htake; simp only [takeResults, Option.some.injEq] at htake; subst htake
              have hrAne0 : rA ≠ 0 := by intro h0'; subst h0'; simp at hrA
              rw [hstEq, hstEq', hgA, hmA]
              exact ⟨rfl, rfl, rfl, rfl, 1, rfl, fun _ ρ => by
                have := hnzA hrAne0 ρ; rw [hda] at this; simp only [MathLevel.eval, Nat.max_def]; split <;> omega⟩
            · cases hc
          · rw [hlocA, hgA, hmA] at hcont
            have hloadB : byteEvalInstrs env 12 [
                .localGet 1, .i32Const 8, .i32Add, .i32Load 2 0]
                ⟨setAt (setAt (initLocals [l]) 1 (levelAddr l)) 2 2, gls, mem, []⟩ =
                .ok .normal ⟨setAt (setAt (initLocals [l]) 1 (levelAddr l)) 2 2, gls, mem, [mem.read32 (levelAddr l + 8)]⟩ := by
              simp [byteEvalInstrs, byteEvalInstr, setAt, eff_add_zero, hld8]
            obtain ⟨f7, hf7, h7⟩ := byteEvalInstrs_det_prefix hloadB hcont
            obtain ⟨f8, stB, hf8, hcB, h8⟩ := byteEvalInstrs_call_cons_elim h7
            obtain ⟨_, _, hgB, hmB, rB, hstkB, hnzB⟩ := ih f8 (by omega) _ gls mem A _ [] .normal stB hvb hcB
            cases f8 with | zero => simp [byteEvalInstrs] at h8 | succ f9 =>
            cases f9 with | zero => simp [byteEvalInstrs, byteEvalInstr] at h8 | succ _ =>
            simp only [byteEvalInstrs, byteEvalInstr] at h8; cases h8
            rw [hstkB] at htake; simp only [takeResults, Option.some.injEq] at htake; subst htake
            rw [hstEq, hgB, hmB]
            exact ⟨rfl, rfl, rfl, rfl, rB, rfl, fun hrB ρ => by
              have := hnzB hrB ρ; rw [hdb] at this; simp only [MathLevel.eval, Nat.max_def]; split <;> omega⟩
        · rw [hbrC] at hctrlC; rcases hctrlC with hc | hc <;> cases hc
      · simp at habs
    | imax u v =>
      have hspec := A.node_spec l hl; rw [hden] at hspec
      obtain ⟨_, _, hvb, _, hdb⟩ := hspec
      have hpre2 : byteEvalInstrs env 28 [
          .localGet 2, .i32Const 1, .i32Eq, .ifElse .empty [.i32Const 1, .ret] [],
          .localGet 2, .i32Const 2, .i32Eq,
          .ifElse .empty [
            .localGet 1, .i32Const 4, .i32Add, .i32Load 2 0, .call Generated.FuncId.level_is_nonzero,
            .ifElse .empty [.i32Const 1, .ret] [],
            .localGet 1, .i32Const 8, .i32Add, .i32Load 2 0, .call Generated.FuncId.level_is_nonzero, .ret] [],
          .localGet 2, .i32Const 3, .i32Eq]
          { locals := setAt (setAt (initLocals [l]) 1 (levelAddr l)) 2 (tagOf (A.denote l)),
            globals := gls, mem := mem, stack := [] } =
          .ok .normal {
            locals := setAt (setAt (initLocals [l]) 1 (levelAddr l)) 2 3,
            globals := gls, mem := mem, stack := [1] } := by
        simp [byteEvalInstrs, byteEvalInstr, hden, tagOf, setAt, boolToU32, boolToU32_ne_zero]
      obtain ⟨f2, hf2, h2⟩ := byteEvalInstrs_det_prefix hpre2 h1
      rcases byteEvalInstrs_ifEmpty_elim h2 with ⟨_, f3, hf3, hbr⟩ | ⟨habs, _⟩
      · have hloadB : byteEvalInstrs env 12 [
            .localGet 1, .i32Const 8, .i32Add, .i32Load 2 0]
            { locals := setAt (setAt (initLocals [l]) 1 (levelAddr l)) 2 3,
              globals := gls, mem := mem, stack := [] } =
            .ok .normal {
              locals := setAt (setAt (initLocals [l]) 1 (levelAddr l)) 2 3,
              globals := gls, mem := mem, stack := [mem.read32 (levelAddr l + 8)] } := by
          simp [byteEvalInstrs, byteEvalInstr, setAt, eff_add_zero, hld8]
        rcases hbr with ⟨_, hbn | hbn, _⟩ | ⟨rfl, hbr⟩ | ⟨_, hbrC, _⟩
        · exact False.elim (byteEvalInstrs_snoc_ret_ne_normal (xs := [
            .localGet 1, .i32Const 8, .i32Add, .i32Load 2 0, .call Generated.FuncId.level_is_nonzero]) hbn)
        · exact False.elim (byteEvalInstrs_noBr_ne_br hbn)
        · obtain ⟨f4, hf4, h4⟩ := byteEvalInstrs_det_prefix hloadB hbr
          obtain ⟨f5, stB, hf5, hcB, h5⟩ := byteEvalInstrs_call_cons_elim h4
          obtain ⟨_, _, hgB, hmB, rB, hstkB, hnzB⟩ := ih f5 (by omega) _ gls mem A _ [] .normal stB hvb hcB
          cases f5 with | zero => simp [byteEvalInstrs] at h5 | succ f6 =>
          cases f6 with | zero => simp [byteEvalInstrs, byteEvalInstr] at h5 | succ _ =>
          simp only [byteEvalInstrs, byteEvalInstr] at h5; cases h5
          rw [hstkB] at htake; simp only [takeResults, Option.some.injEq] at htake; subst htake
          rw [hstEq, hgB, hmB]
          exact ⟨rfl, rfl, rfl, rfl, rB, rfl, fun hrB ρ => by
            have hpos := hnzB hrB ρ; rw [hdb] at hpos
            have hvne : v.eval ρ ≠ 0 := by omega
            simp only [MathLevel.eval, hvne, ↓reduceIte, Nat.max_def]; split <;> omega⟩
        · rw [hbrC] at hctrlC; rcases hctrlC with hc | hc <;> cases hc
      · simp at habs

/-- **DISCHARGED (`h_mk_succ`)**: Direct real-bytecode soundness of `$level_mk_succ` (func 30, 10 bytes). -/
theorem LevelOrderBytecodeEnv.h_mk_succ {env : ModuleEnv} (H : LevelOrderBytecodeEnv env) :
    ∀ fuel locs gls mem (A : LevelArena mem) l rest ctrl st',
      A.valid l →
      byteEvalInstr env fuel (.call Deep.FuncId.level_mk_succ)
        { locals := locs, globals := gls, mem := mem, stack := l :: rest } = .ok ctrl st' →
      ctrl = .normal ∧ st'.locals = locs ∧
      ∃ (res : UInt32) (A' : LevelArena st'.mem),
        st'.stack = res :: rest ∧ ArenaExtends A A' ∧
        A'.valid res ∧ A'.denote res = .succ (A.denote l) := by
  intro fuel locs gls mem A l rest ctrl st' hl hcall
  obtain ⟨rfl, fsub, spec, body, args, cs, ctrlC, resSt, rv, _, henv, hdec, hpop, _, hevC, htake, hstEq⟩ :=
    byteEvalInstr_call_elim hcall
  rw [H.h_mk_succ_code] at henv; cases henv
  rw [decode_level_mk_succ] at hdec; cases hdec
  simp only [popArgs, List.nil_append] at hpop; cases hpop
  have hpre : byteEvalInstrs env 10 [.i32Const 1, .localGet 0, .i32Const 0]
      { locals := initLocals [l], globals := gls, mem := mem, stack := [] } =
      .ok .normal { locals := initLocals [l], globals := gls, mem := mem, stack := [0, l, 1] } := by
    simp [byteEvalInstrs, byteEvalInstr, initLocals, List.getD]
  obtain ⟨f1, _, h1⟩ := byteEvalInstrs_det_prefix hpre hevC
  obtain ⟨f2, stI, _, hcI, h2⟩ := byteEvalInstrs_call_cons_elim h1
  obtain ⟨rfl, rfl⟩ := byteEvalInstrs_nil_elim h2
  obtain ⟨_, _, res, A', hstkI, hextI, hvr, hdr⟩ := H.h_intern_succ f2 _ gls mem A l [] .normal resSt hl hcI
  rw [hstkI] at htake; simp only [takeResults, Option.some.injEq] at htake; subst htake
  rw [hstEq]
  exact ⟨rfl, rfl, res, A', rfl, hextI, hvr, hdr⟩

/-- Direct real-bytecode soundness of `$level_mk_max` (func 34, 108 bytes). -/
theorem LevelOrderBytecodeEnv.h_mk_max {env : ModuleEnv} (H : LevelOrderBytecodeEnv env) :
    ∀ fuel locs gls mem (A : LevelArena mem) l1 l2 rest ctrl st',
      A.valid l1 → A.valid l2 →
      byteEvalInstr env fuel (.call Generated.FuncId.level_mk_max)
        { locals := locs, globals := gls, mem := mem, stack := l2 :: l1 :: rest } = .ok ctrl st' →
      ctrl = .normal ∧ st'.locals = locs ∧
      ∃ (res : UInt32) (A' : LevelArena st'.mem),
        st'.stack = res :: rest ∧ ArenaExtends A A' ∧
        A'.valid res ∧ (A'.denote res).equiv (.max (A.denote l1) (A.denote l2)) := by
  intro fuel
  refine Nat.strongRecOn fuel (fun fuel ih => ?_)
  · intro locs gls mem A l1 l2 rest ctrl st' hl1 hl2 hcall
    obtain ⟨rfl, fsub, spec, body, args, cs, ctrlC, resSt, rv, hfsub, henv, hdec, hpop, hctrlC, hevC, htake, hstEq⟩ :=
      byteEvalInstr_call_elim hcall
    rw [H.h_mk_max_code] at henv; cases henv
    rw [decode_level_mk_max] at hdec; cases hdec
    simp only [popArgs, List.nil_append, List.cons_append] at hpop; cases hpop
    by_cases h10 : l1 = 0
    · subst h10
      -- Fast-path `l1 == 0` returns `l2`
      have hdetFull : byteEvalInstrs env 20 [
          .localGet 0, .i32Eqz, .ifElse .empty [.localGet 1, .ret] [],
          .localGet 1, .i32Eqz, .ifElse .empty [.localGet 0, .ret] [],
          .localGet 0, .localGet 1, .i32Eq, .ifElse .empty [.localGet 0, .ret] [],
          .i32Const 0x05000000, .localGet 0, .i32Const 4, .i32Shl, .i32Add, .localSet 2,
          .i32Const 0x05000000, .localGet 1, .i32Const 4, .i32Shl, .i32Add, .localSet 3,
          .localGet 2, .i32Load 2 0, .i32Const 1, .i32Eq,
          .localGet 3, .i32Load 2 0, .i32Const 1, .i32Eq, .i32And,
          .ifElse .empty [
            .localGet 2, .i32Const 4, .i32Add, .i32Load 2 0,
            .localGet 3, .i32Const 4, .i32Add, .i32Load 2 0,
            .call Generated.FuncId.level_mk_max, .call 30, .ret] [],
          .i32Const 2, .localGet 0, .localGet 1, .call 29]
          { locals := initLocals [0, l2], globals := gls, mem := mem, stack := [] } =
          .ok .ret { locals := initLocals [0, l2], globals := gls, mem := mem, stack := [l2] } := by
        simp [byteEvalInstrs, byteEvalInstr, initLocals, List.getD, boolToU32_ne_zero]
      obtain ⟨_, rfl⟩ := byteEvalInstrs_det hdetFull hevC
      simp only [takeResults, Option.some.injEq] at htake; subst htake
      rw [hstEq]
      have hz0 : A.denote 0 = .zero := (A.zero_iff 0 A.zero_valid).mpr rfl
      exact ⟨rfl, rfl, l2, A, rfl, ArenaExtends.refl A, hl2,
        by rw [hz0]; exact MathLevel.equiv_symm (equiv_max_zero_left _)⟩
    · have h10F : (l1 == 0) = false := beq_eq_false_iff_ne.mpr h10
      by_cases h20 : l2 = 0
      · subst h20
        have hdetFull : byteEvalInstrs env 25 [
            .localGet 0, .i32Eqz, .ifElse .empty [.localGet 1, .ret] [],
            .localGet 1, .i32Eqz, .ifElse .empty [.localGet 0, .ret] [],
            .localGet 0, .localGet 1, .i32Eq, .ifElse .empty [.localGet 0, .ret] [],
            .i32Const 0x05000000, .localGet 0, .i32Const 4, .i32Shl, .i32Add, .localSet 2,
            .i32Const 0x05000000, .localGet 1, .i32Const 4, .i32Shl, .i32Add, .localSet 3,
            .localGet 2, .i32Load 2 0, .i32Const 1, .i32Eq,
            .localGet 3, .i32Load 2 0, .i32Const 1, .i32Eq, .i32And,
            .ifElse .empty [
              .localGet 2, .i32Const 4, .i32Add, .i32Load 2 0,
              .localGet 3, .i32Const 4, .i32Add, .i32Load 2 0,
              .call Generated.FuncId.level_mk_max, .call 30, .ret] [],
            .i32Const 2, .localGet 0, .localGet 1, .call 29]
            { locals := initLocals [l1, 0], globals := gls, mem := mem, stack := [] } =
            .ok .ret { locals := initLocals [l1, 0], globals := gls, mem := mem, stack := [l1] } := by
          simp [byteEvalInstrs, byteEvalInstr, initLocals, List.getD, h10F, boolToU32_ne_zero]
        obtain ⟨_, rfl⟩ := byteEvalInstrs_det hdetFull hevC
        simp only [takeResults, Option.some.injEq] at htake; subst htake
        rw [hstEq]
        have hz0 : A.denote 0 = .zero := (A.zero_iff 0 A.zero_valid).mpr rfl
        exact ⟨rfl, rfl, l1, A, rfl, ArenaExtends.refl A, hl1,
          by rw [hz0]; exact MathLevel.equiv_symm (equiv_max_zero_right _)⟩
      · have h20F : (l2 == 0) = false := beq_eq_false_iff_ne.mpr h20
        by_cases heq : l1 = l2
        · subst heq
          have hdetFull : byteEvalInstrs env 30 [
              .localGet 0, .i32Eqz, .ifElse .empty [.localGet 1, .ret] [],
              .localGet 1, .i32Eqz, .ifElse .empty [.localGet 0, .ret] [],
              .localGet 0, .localGet 1, .i32Eq, .ifElse .empty [.localGet 0, .ret] [],
              .i32Const 0x05000000, .localGet 0, .i32Const 4, .i32Shl, .i32Add, .localSet 2,
              .i32Const 0x05000000, .localGet 1, .i32Const 4, .i32Shl, .i32Add, .localSet 3,
              .localGet 2, .i32Load 2 0, .i32Const 1, .i32Eq,
              .localGet 3, .i32Load 2 0, .i32Const 1, .i32Eq, .i32And,
              .ifElse .empty [
                .localGet 2, .i32Const 4, .i32Add, .i32Load 2 0,
                .localGet 3, .i32Const 4, .i32Add, .i32Load 2 0,
                .call Generated.FuncId.level_mk_max, .call 30, .ret] [],
              .i32Const 2, .localGet 0, .localGet 1, .call 29]
              { locals := initLocals [l1, l1], globals := gls, mem := mem, stack := [] } =
              .ok .ret { locals := initLocals [l1, l1], globals := gls, mem := mem, stack := [l1] } := by
            simp [byteEvalInstrs, byteEvalInstr, initLocals, List.getD, h10F, boolToU32_ne_zero]
          obtain ⟨_, rfl⟩ := byteEvalInstrs_det hdetFull hevC
          simp only [takeResults, Option.some.injEq] at htake; subst htake
          rw [hstEq]
          exact ⟨rfl, rfl, l1, A, rfl, ArenaExtends.refl A, hl1,
            MathLevel.equiv_symm (equiv_max_idem _)⟩
        · have heqF : (l1 == l2) = false := beq_eq_false_iff_ne.mpr heq
          have hld1 := LevelArena.load32_tag A hl1
          have hld2 := LevelArena.load32_tag A hl2
          have ht1 := LevelArena.read_tag A hl1
          have ht2 := LevelArena.read_tag A hl2
          have hshl4 : ((4 : UInt32) &&& 31) = 4 := by decide
          let locs2 := setAt (setAt (initLocals [l1, l2]) 2 (levelAddr l1)) 3 (levelAddr l2)
          have hpre : byteEvalInstrs env 50 [
              .localGet 0, .i32Eqz, .ifElse .empty [.localGet 1, .ret] [],
              .localGet 1, .i32Eqz, .ifElse .empty [.localGet 0, .ret] [],
              .localGet 0, .localGet 1, .i32Eq, .ifElse .empty [.localGet 0, .ret] [],
              .i32Const 0x05000000, .localGet 0, .i32Const 4, .i32Shl, .i32Add, .localSet 2,
              .i32Const 0x05000000, .localGet 1, .i32Const 4, .i32Shl, .i32Add, .localSet 3,
              .localGet 2, .i32Load 2 0, .i32Const 1, .i32Eq,
              .localGet 3, .i32Load 2 0, .i32Const 1, .i32Eq, .i32And]
              { locals := initLocals [l1, l2], globals := gls, mem := mem, stack := [] } =
              .ok .normal ⟨locs2, gls, mem,
                [boolToU32 (tagOf (A.denote l1) == 1) &&& boolToU32 (tagOf (A.denote l2) == 1)]⟩ := by
            simp [byteEvalInstrs, byteEvalInstr, initLocals, List.getD, h10F, h20F, heqF,
              boolToU32_ne_zero, hshl4, levelAddr_fold, locs2, setAt, eff_add_zero, hld1, hld2, ht1, ht2]
          obtain ⟨f1, hf1, h1⟩ := byteEvalInstrs_det_prefix hpre hevC
          rcases byteEvalInstrs_ifEmpty_elim h1 with ⟨hboth, f2, hf2, hth⟩ | ⟨_, f2, hf2, hcont⟩
          · -- Both are Succ!
            have ht1_1 : tagOf (A.denote l1) = 1 := by
              cases h : (tagOf (A.denote l1) == 1)
              · simp [h, boolToU32] at hboth
              · exact eq_of_beq h
            have ht2_1 : tagOf (A.denote l2) = 1 := by
              cases h : (tagOf (A.denote l2) == 1)
              · simp [h, boolToU32] at hboth
              · exact eq_of_beq h
            obtain ⟨u1, hd1, hva1, hda1⟩ := LevelArena.succ_child A hl1 ht1_1
            obtain ⟨u2, hd2, hva2, hda2⟩ := LevelArena.succ_child A hl2 ht2_1
            have hld1a := LevelArena.load32_a A hl1
            have hld2a := LevelArena.load32_a A hl2
            have hload : byteEvalInstrs env 20 [
                .localGet 2, .i32Const 4, .i32Add, .i32Load 2 0,
                .localGet 3, .i32Const 4, .i32Add, .i32Load 2 0]
                { locals := locs2, globals := gls, mem := mem, stack := [] } =
                .ok .normal ⟨locs2, gls, mem, [mem.read32 (levelAddr l2 + 4), mem.read32 (levelAddr l1 + 4)]⟩ := by
              simp [byteEvalInstrs, byteEvalInstr, locs2, setAt, eff_add_zero, hld1a, hld2a]
            rcases hth with ⟨_, hbn | hbn, _⟩ | ⟨rfl, hbr⟩ | ⟨_, hbrC, _⟩
            · exact False.elim (byteEvalInstrs_snoc_ret_ne_normal (xs := [
                .localGet 2, .i32Const 4, .i32Add, .i32Load 2 0,
                .localGet 3, .i32Const 4, .i32Add, .i32Load 2 0,
                .call Generated.FuncId.level_mk_max, .call 30]) hbn)
            · exact False.elim (byteEvalInstrs_noBr_ne_br hbn)
            · obtain ⟨f3, hf3, h3⟩ := byteEvalInstrs_det_prefix hload hbr
              obtain ⟨f4, stM, hf4, hcM, h4⟩ := byteEvalInstrs_call_cons_elim h3
              obtain ⟨_, _, rM, AM, hstkM, hextM, hvrM, heqvM⟩ :=
                ih f4 (by omega) _ gls mem A _ _ [] .normal stM hva1 hva2 hcM
              obtain ⟨f5, stS, hf5, hcS, h5⟩ := byteEvalInstrs_call_cons_elim h4
              rcases stM with ⟨lMs, gMs, mMs, sMs⟩; dsimp only at hstkM; subst hstkM
              obtain ⟨_, _, rS, AS, hstkS, hextS, hvrS, hdrS⟩ :=
                H.h_mk_succ f5 lMs gMs mMs AM rM [] .normal stS hvrM hcS
              cases f5 with | zero => simp [byteEvalInstrs] at h5 | succ f6 =>
              cases f6 with | zero => simp [byteEvalInstrs, byteEvalInstr] at h5 | succ _ =>
              simp only [byteEvalInstrs, byteEvalInstr] at h5; cases h5
              rw [hstkS] at htake; simp only [takeResults, Option.some.injEq] at htake; subst htake
              rw [hstEq]
              refine ⟨rfl, rfl, rS, AS, rfl, ArenaExtends.trans hextM hextS, hvrS, ?_⟩
              rw [hdrS, hd1, hd2, hda1, hda2] at *
              exact MathLevel.equiv_trans (equiv_succ_congr heqvM) (equiv_max_succ_succ u1 u2)
            · rw [hbrC] at hctrlC; rcases hctrlC with hc | hc <;> cases hc
          · -- Fallthrough: `call $level_intern(2, l1, l2)`
            have hpreI : byteEvalInstrs env 10 [.i32Const 2, .localGet 0, .localGet 1]
                { locals := locs2, globals := gls, mem := mem, stack := [] } =
                .ok .normal { locals := locs2, globals := gls, mem := mem, stack := [l2, l1, 2] } := by
              simp [byteEvalInstrs, byteEvalInstr, locs2, setAt, initLocals, List.getD]
            obtain ⟨f3, _, h3⟩ := byteEvalInstrs_det_prefix hpreI hcont
            obtain ⟨f4, stI, _, hcI, h4⟩ := byteEvalInstrs_call_cons_elim h3
            obtain ⟨rfl, rfl⟩ := byteEvalInstrs_nil_elim h4
            obtain ⟨_, _, res, A', hstkI, hextI, hvr, hdr⟩ :=
              H.h_intern_max f4 _ gls mem A l1 l2 [] .normal resSt hl1 hl2 hcI
            rw [hstkI] at htake; simp only [takeResults, Option.some.injEq] at htake; subst htake
            rw [hstEq]
            exact ⟨rfl, rfl, res, A', rfl, hextI, hvr, by rw [hdr]; exact MathLevel.equiv_refl _⟩

/-- Direct real-bytecode soundness of `$level_mk_imax` (func 35, 92 bytes). -/
theorem LevelOrderBytecodeEnv.h_mk_imax {env : ModuleEnv} (H : LevelOrderBytecodeEnv env) :
    ∀ fuel locs gls mem (A : LevelArena mem) l1 l2 rest ctrl st',
      A.valid l1 → A.valid l2 →
      byteEvalInstr env fuel (.call Generated.FuncId.level_mk_imax)
        { locals := locs, globals := gls, mem := mem, stack := l2 :: l1 :: rest } = .ok ctrl st' →
      ctrl = .normal ∧ st'.locals = locs ∧
      ∃ (res : UInt32) (A' : LevelArena st'.mem),
        st'.stack = res :: rest ∧ ArenaExtends A A' ∧
        A'.valid res ∧ (A'.denote res).equiv (.imax (A.denote l1) (A.denote l2)) := by
  intro fuel locs gls mem A l1 l2 rest ctrl st' hl1 hl2 hcall
  obtain ⟨rfl, fsub, spec, body, args, cs, ctrlC, resSt, rv, _, henv, hdec, hpop, hctrlC, hevC, htake, hstEq⟩ :=
    byteEvalInstr_call_elim hcall
  rw [H.h_mk_imax_code] at henv; cases henv
  rw [decode_level_mk_imax] at hdec; cases hdec
  simp only [popArgs, List.nil_append, List.cons_append] at hpop; cases hpop
  by_cases h20 : l2 = 0
  · subst h20
    have hdet : byteEvalInstrs env 15 [
        .localGet 1, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
        .localGet 1, .call Generated.FuncId.level_is_nonzero,
        .ifElse .empty [.localGet 0, .localGet 1, .call Generated.FuncId.level_mk_max, .ret] [],
        .localGet 0, .i32Eqz, .ifElse .empty [.localGet 1, .ret] [],
        .i32Const 0x05000000, .localGet 0, .i32Const 4, .i32Shl, .i32Add, .localSet 2,
        .localGet 2, .i32Load 2 0, .i32Const 1, .i32Eq,
        .localGet 2, .i32Const 4, .i32Add, .i32Load 2 0, .i32Eqz, .i32And,
        .ifElse .empty [.localGet 1, .ret] [],
        .localGet 0, .localGet 1, .i32Eq, .ifElse .empty [.localGet 0, .ret] [],
        .i32Const 3, .localGet 0, .localGet 1, .call 29]
        { locals := initLocals [l1, 0], globals := gls, mem := mem, stack := [] } =
        .ok .ret { locals := initLocals [l1, 0], globals := gls, mem := mem, stack := [0] } := by
      simp [byteEvalInstrs, byteEvalInstr, initLocals, List.getD, boolToU32_ne_zero]
    obtain ⟨_, rfl⟩ := byteEvalInstrs_det hdet hevC
    simp only [takeResults, Option.some.injEq] at htake; subst htake
    rw [hstEq]
    have hz0 : A.denote 0 = .zero := (A.zero_iff 0 A.zero_valid).mpr rfl
    exact ⟨rfl, rfl, 0, A, rfl, ArenaExtends.refl A, A.zero_valid,
      by rw [hz0]; exact MathLevel.equiv_symm (equiv_imax_zero_right _)⟩
  · have h20F : (l2 == 0) = false := beq_eq_false_iff_ne.mpr h20
    have hpre1 : byteEvalInstrs env 15 [
        .localGet 1, .i32Eqz, .ifElse .empty [.localGet 0, .ret] []]
        { locals := initLocals [l1, l2], globals := gls, mem := mem, stack := [] } =
        .ok .normal { locals := initLocals [l1, l2], globals := gls, mem := mem, stack := [] } := by
      simp [byteEvalInstrs, byteEvalInstr, initLocals, List.getD, h20F, boolToU32_ne_zero]
    have hpre1' : byteEvalInstrs env 18 [
        .localGet 1, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [], .localGet 1]
        { locals := initLocals [l1, l2], globals := gls, mem := mem, stack := [] } =
        .ok .normal { locals := initLocals [l1, l2], globals := gls, mem := mem, stack := [l2] } := by
      simp [byteEvalInstrs, byteEvalInstr, initLocals, List.getD, h20F, boolToU32_ne_zero]
    obtain ⟨f1, _, h1⟩ := byteEvalInstrs_det_prefix hpre1' hevC
    obtain ⟨f2, stNz, _, hcNz, h2⟩ := byteEvalInstrs_call_cons_elim h1
    obtain ⟨_, hlocNz, hgNz, hmNz, rNz, hstkNz, hnz⟩ :=
      level_is_nonzero_bytecode_sound H f2 _ gls mem A l2 [] .normal stNz hl2 hcNz
    have h2' : byteEvalInstrs env f2
        (.ifElse .empty [.localGet 0, .localGet 1, .call Generated.FuncId.level_mk_max, .ret] [] ::
         [.localGet 0, .i32Eqz, .ifElse .empty [.localGet 1, .ret] [],
          .i32Const 0x05000000, .localGet 0, .i32Const 4, .i32Shl, .i32Add, .localSet 2,
          .localGet 2, .i32Load 2 0, .i32Const 1, .i32Eq,
          .localGet 2, .i32Const 4, .i32Add, .i32Load 2 0, .i32Eqz, .i32And,
          .ifElse .empty [.localGet 1, .ret] [],
          .localGet 0, .localGet 1, .i32Eq, .ifElse .empty [.localGet 0, .ret] [],
          .i32Const 3, .localGet 0, .localGet 1, .call 29])
        { locals := stNz.locals, globals := stNz.globals, mem := stNz.mem, stack := [rNz] } = .ok ctrlC resSt := by
      rcases stNz with ⟨lNz, gNz, mNz, sNz⟩; dsimp only at hstkNz; subst hstkNz; exact h2
    rcases byteEvalInstrs_ifEmpty_elim h2' with ⟨hrNz, _, _, hth⟩ | ⟨_, f3, _, hcont⟩
    · have hrNzNe0 : rNz ≠ 0 := by intro h0; subst h0; simp at hrNz
      have hpreM : byteEvalInstrs env 10 [.localGet 0, .localGet 1]
          { stNz with stack := [] } =
          .ok .normal { stNz with stack := [l2, l1] } := by
        rw [hlocNz]; simp [byteEvalInstrs, byteEvalInstr, initLocals, List.getD]
      rcases hth with ⟨_, hbn | hbn, _⟩ | ⟨rfl, hbr⟩ | ⟨_, hbrC, _⟩
      · obtain ⟨_, _, h3⟩ := byteEvalInstrs_det_prefix hpreM hbn
        obtain ⟨f4, _, _, _, h4⟩ := byteEvalInstrs_call_cons_elim h3
        cases f4 with | zero => simp [byteEvalInstrs] at h4 | succ f5 =>
        cases f5 with | zero => simp [byteEvalInstrs, byteEvalInstr] at h4 | succ _ =>
        simp [byteEvalInstrs, byteEvalInstr] at h4
      · obtain ⟨_, _, h3⟩ := byteEvalInstrs_det_prefix hpreM hbn
        obtain ⟨f4, _, _, _, h4⟩ := byteEvalInstrs_call_cons_elim h3
        cases f4 with | zero => simp [byteEvalInstrs] at h4 | succ f5 =>
        cases f5 with | zero => simp [byteEvalInstrs, byteEvalInstr] at h4 | succ _ =>
        simp [byteEvalInstrs, byteEvalInstr] at h4
      · obtain ⟨f3, _, h3⟩ := byteEvalInstrs_det_prefix hpreM hbr
        obtain ⟨f4, stM, _, hcM, h4⟩ := byteEvalInstrs_call_cons_elim h3
        have hcM' : byteEvalInstr env f4 (.call Generated.FuncId.level_mk_max)
            { locals := stNz.locals, globals := gls, mem := mem, stack := [l2, l1] } = .ok .normal stM := by
          rw [← hgNz, ← hmNz]; exact hcM
        obtain ⟨_, _, rM, AM, hstkM, hextM, hvrM, heqvM⟩ :=
          H.h_mk_max f4 _ gls mem A l1 l2 [] .normal stM hl1 hl2 hcM'
        cases f4 with | zero => simp [byteEvalInstrs] at h4 | succ f5 =>
        cases f5 with | zero => simp [byteEvalInstrs, byteEvalInstr] at h4 | succ _ =>
        simp only [byteEvalInstrs, byteEvalInstr] at h4; cases h4
        rw [hstkM] at htake; simp only [takeResults, Option.some.injEq] at htake; subst htake
        rw [hstEq]
        exact ⟨rfl, rfl, rM, AM, rfl, hextM, hvrM,
          MathLevel.equiv_trans heqvM (MathLevel.equiv_symm (equiv_imax_nonzero (hnz hrNzNe0)))⟩
      · rw [hbrC] at hctrlC; rcases hctrlC with hc | hc <;> cases hc
    · rw [hlocNz, hgNz, hmNz] at hcont
      by_cases h10 : l1 = 0
      · subst h10
        have hdet : byteEvalInstrs env 15 [
            .localGet 0, .i32Eqz, .ifElse .empty [.localGet 1, .ret] [],
            .i32Const 0x05000000, .localGet 0, .i32Const 4, .i32Shl, .i32Add, .localSet 2,
            .localGet 2, .i32Load 2 0, .i32Const 1, .i32Eq,
            .localGet 2, .i32Const 4, .i32Add, .i32Load 2 0, .i32Eqz, .i32And,
            .ifElse .empty [.localGet 1, .ret] [],
            .localGet 0, .localGet 1, .i32Eq, .ifElse .empty [.localGet 0, .ret] [],
            .i32Const 3, .localGet 0, .localGet 1, .call 29]
            { locals := initLocals [0, l2], globals := gls, mem := mem, stack := [] } =
            .ok .ret { locals := initLocals [0, l2], globals := gls, mem := mem, stack := [l2] } := by
          simp [byteEvalInstrs, byteEvalInstr, initLocals, List.getD, boolToU32_ne_zero]
        obtain ⟨_, rfl⟩ := byteEvalInstrs_det hdet hcont
        simp only [takeResults, Option.some.injEq] at htake; subst htake
        rw [hstEq]
        have hz0 : A.denote 0 = .zero := (A.zero_iff 0 A.zero_valid).mpr rfl
        exact ⟨rfl, rfl, l2, A, rfl, ArenaExtends.refl A, hl2,
          by rw [hz0]; exact MathLevel.equiv_symm (equiv_imax_zero_left _)⟩
      · have h10F : (l1 == 0) = false := beq_eq_false_iff_ne.mpr h10
        have hld1 := LevelArena.load32_tag A hl1
        have hld1a := LevelArena.load32_a A hl1
        have ht1 := LevelArena.read_tag A hl1
        have hshl4 : ((4 : UInt32) &&& 31) = 4 := by decide
        let locs2 := setAt (initLocals [l1, l2]) 2 (levelAddr l1)
        have hpre2 : byteEvalInstrs env 40 [
            .localGet 0, .i32Eqz, .ifElse .empty [.localGet 1, .ret] [],
            .i32Const 0x05000000, .localGet 0, .i32Const 4, .i32Shl, .i32Add, .localSet 2,
            .localGet 2, .i32Load 2 0, .i32Const 1, .i32Eq,
            .localGet 2, .i32Const 4, .i32Add, .i32Load 2 0, .i32Eqz, .i32And]
            { locals := initLocals [l1, l2], globals := gls, mem := mem, stack := [] } =
            .ok .normal ⟨locs2, gls, mem,
              [boolToU32 (tagOf (A.denote l1) == 1) &&&
                boolToU32 (mem.read32 (levelAddr l1 + 4) == 0)]⟩ := by
          simp [byteEvalInstrs, byteEvalInstr, initLocals, List.getD, h10F,
            boolToU32_ne_zero, hshl4, levelAddr_fold, locs2, setAt, eff_add_zero, hld1, hld1a, ht1]
        obtain ⟨f4, _, h4⟩ := byteEvalInstrs_det_prefix hpre2 hcont
        rcases byteEvalInstrs_ifEmpty_elim h4 with ⟨h1one, _, _, hth⟩ | ⟨_, f5, _, hcont2⟩
        · have ht1_1 : tagOf (A.denote l1) = 1 := by
            cases h : (tagOf (A.denote l1) == 1)
            · simp [h, boolToU32] at h1one
            · exact eq_of_beq h
          have ha0 : mem.read32 (levelAddr l1 + 4) = 0 := by
            cases h : (mem.read32 (levelAddr l1 + 4) == 0)
            · simp [h, boolToU32] at h1one
            · exact eq_of_beq h
          obtain ⟨u, hdu, hvu, hduEq⟩ := LevelArena.succ_child A hl1 ht1_1
          have hu0 : u = .zero := by
            rw [← hduEq, ha0]; exact (A.zero_iff 0 A.zero_valid).mpr rfl
          rcases hth with ⟨_, hbn | hbn, _⟩ | ⟨rfl, hbr⟩ | ⟨_, hbrC, _⟩
          · exact False.elim (byteEvalInstrs_snoc_ret_ne_normal (xs := [.localGet 1]) hbn)
          · exact False.elim (byteEvalInstrs_noBr_ne_br hbn)
          · have hdet1 : byteEvalInstrs env 10 [.localGet 1, .ret]
                { locals := locs2, globals := gls, mem := mem, stack := [] } =
                .ok .ret { locals := locs2, globals := gls, mem := mem, stack := [l2] } := by
              simp [byteEvalInstrs, byteEvalInstr, locs2, setAt, initLocals, List.getD]
            obtain ⟨_, rfl⟩ := byteEvalInstrs_det hdet1 hbr
            simp only [takeResults, Option.some.injEq] at htake; subst htake
            rw [hstEq]
            exact ⟨rfl, rfl, l2, A, rfl, ArenaExtends.refl A, hl2,
              by rw [hdu, hu0]; exact MathLevel.equiv_symm (equiv_imax_one_left _)⟩
          · rw [hbrC] at hctrlC; rcases hctrlC with hc | hc <;> cases hc
        · by_cases heq : l1 = l2
          · subst heq
            have hdetEq : byteEvalInstrs env 20 [
                .localGet 0, .localGet 1, .i32Eq, .ifElse .empty [.localGet 0, .ret] [],
                .i32Const 3, .localGet 0, .localGet 1, .call 29]
                { locals := locs2, globals := gls, mem := mem, stack := [] } =
                .ok .ret { locals := locs2, globals := gls, mem := mem, stack := [l1] } := by
              simp [byteEvalInstrs, byteEvalInstr, locs2, setAt, initLocals, List.getD, boolToU32_ne_zero]
            obtain ⟨_, rfl⟩ := byteEvalInstrs_det hdetEq hcont2
            simp only [takeResults, Option.some.injEq] at htake; subst htake
            rw [hstEq]
            exact ⟨rfl, rfl, l1, A, rfl, ArenaExtends.refl A, hl1,
              MathLevel.equiv_symm (equiv_imax_idem _)⟩
          · have heqF : (l1 == l2) = false := beq_eq_false_iff_ne.mpr heq
            have hpreI : byteEvalInstrs env 20 [
                .localGet 0, .localGet 1, .i32Eq, .ifElse .empty [.localGet 0, .ret] [],
                .i32Const 3, .localGet 0, .localGet 1]
                { locals := locs2, globals := gls, mem := mem, stack := [] } =
                .ok .normal { locals := locs2, globals := gls, mem := mem, stack := [l2, l1, 3] } := by
              simp [byteEvalInstrs, byteEvalInstr, locs2, setAt, initLocals, List.getD, heqF, boolToU32_ne_zero]
            obtain ⟨f6, _, h6⟩ := byteEvalInstrs_det_prefix hpreI hcont2
            obtain ⟨f7, stI, _, hcI, h7⟩ := byteEvalInstrs_call_cons_elim h6
            obtain ⟨rfl, rfl⟩ := byteEvalInstrs_nil_elim h7
            obtain ⟨_, _, res, A', hstkI, hextI, hvr, hdr⟩ :=
              H.h_intern_imax f7 _ gls mem A l1 l2 [] .normal resSt hl1 hl2 hcI
            rw [hstkI] at htake; simp only [takeResults, Option.some.injEq] at htake; subst htake
            rw [hstEq]
            exact ⟨rfl, rfl, res, A', rfl, hextI, hvr, by rw [hdr]; exact MathLevel.equiv_refl _⟩

/-- **DISCHARGED (`h_normalize`)**: Direct real-bytecode soundness of `$level_normalize` (func 39, 242 bytes). -/
theorem LevelOrderBytecodeEnv.h_normalize {env : ModuleEnv} (H : LevelOrderBytecodeEnv env) :
    ∀ fuel locs gls mem (A : LevelArena mem) l rest ctrl st',
      A.valid l →
      byteEvalInstr env fuel (.call Deep.FuncId.level_normalize)
        { locals := locs, globals := gls, mem := mem, stack := l :: rest } = .ok ctrl st' →
      ctrl = .normal ∧ st'.locals = locs ∧
      ∃ (res : UInt32) (A' : LevelArena st'.mem),
        st'.stack = res :: rest ∧ ArenaExtends A A' ∧
        A'.valid res ∧ (A'.denote res).equiv (A.denote l) := by
  intro fuel
  refine Nat.strongRecOn fuel (fun fuel ih => ?_)
  · intro locs gls mem A l rest ctrl st' hl hcall
    obtain ⟨rfl, fsub, spec, body, args, cs, ctrlC, resSt, rv, hfsub, henv, hdec, hpop, hctrlC, hevC, htake, hstEq⟩ :=
      byteEvalInstr_call_elim hcall
    rw [H.h_normalize_code] at henv; cases henv
    rw [decode_level_normalize] at hdec; cases hdec
    simp only [popArgs, List.nil_append] at hpop; cases hpop
    by_cases hl0 : l = 0
    · subst hl0
      have hdet : byteEvalInstrs env 15 levelNormalizeInstrs
          { locals := initLocals [0], globals := gls, mem := mem, stack := [] } =
          .ok .ret { locals := initLocals [0], globals := gls, mem := mem, stack := [0] } := by
        unfold levelNormalizeInstrs
        simp [byteEvalInstrs, byteEvalInstr, initLocals, List.getD, boolToU32_ne_zero]
      obtain ⟨_, rfl⟩ := byteEvalInstrs_det hdet hevC
      simp only [takeResults, Option.some.injEq] at htake; subst htake
      rw [hstEq]
      exact ⟨rfl, rfl, 0, A, rfl, ArenaExtends.refl A, A.zero_valid, MathLevel.equiv_refl _⟩
    · have hl0F : (l == 0) = false := beq_eq_false_iff_ne.mpr hl0
      have hld0 := LevelArena.load32_tag A hl
      have hld4 := LevelArena.load32_a A hl
      have hld8 := LevelArena.load32_b A hl
      have htag := LevelArena.read_tag A hl
      have hshl4 : ((4 : UInt32) &&& 31) = 4 := by decide
      let locs2 := setAt (setAt (initLocals [l]) 1 (levelAddr l)) 2 (tagOf (A.denote l))
      cases hden : A.denote l with
      | zero =>
        exact absurd ((A.zero_iff l hl).mp hden) hl0
      | param p =>
        have hdet : byteEvalInstrs env 35 levelNormalizeInstrs
            { locals := initLocals [l], globals := gls, mem := mem, stack := [] } =
            .ok .ret { locals := locs2, globals := gls, mem := mem, stack := [l] } := by
          unfold levelNormalizeInstrs
          simp [byteEvalInstrs, byteEvalInstr, initLocals, List.getD, hl0F, boolToU32_ne_zero,
            hshl4, levelAddr_fold, locs2, setAt, eff_add_zero, hld0, htag, hden, tagOf]
        obtain ⟨_, rfl⟩ := byteEvalInstrs_det hdet hevC
        simp only [takeResults, Option.some.injEq] at htake; subst htake
        rw [hstEq]
        exact ⟨rfl, rfl, l, A, rfl, ArenaExtends.refl A, hl, by rw [hden]; exact MathLevel.equiv_refl _⟩
      | succ u =>
        have hspec := A.node_spec l hl; rw [hden] at hspec
        obtain ⟨_, hva, hda⟩ := hspec
        let locs3 := setAt locs2 3 (mem.read32 (levelAddr l + 4))
        have hpre : byteEvalInstrs env 45 [
            .localGet 0, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
            .i32Const 0x05000000, .localGet 0, .i32Const 4, .i32Shl, .i32Add, .localSet 1,
            .localGet 1, .i32Load 2 0, .localSet 2,
            .localGet 2, .i32Const 4, .i32Eq, .ifElse .empty [.localGet 0, .ret] [],
            .localGet 1, .i32Const 4, .i32Add, .i32Load 2 0, .localSet 3,
            .localGet 2, .i32Const 1, .i32Eq]
            { locals := initLocals [l], globals := gls, mem := mem, stack := [] } =
            .ok .normal { locals := locs3, globals := gls, mem := mem, stack := [1] } := by
          simp [byteEvalInstrs, byteEvalInstr, initLocals, List.getD, hl0F, boolToU32, boolToU32_ne_zero,
            hshl4, levelAddr_fold, locs3, locs2, setAt, eff_add_zero, hld0, hld4, htag, hden, tagOf]
        obtain ⟨f1, hf1, h1⟩ := byteEvalInstrs_det_prefix hpre hevC
        rcases byteEvalInstrs_ifEmpty_elim h1 with ⟨_, f2, hf2, hth⟩ | ⟨habs, _⟩
        · have hpreR1 : byteEvalInstrs env 5 [.localGet 3]
              { locals := locs3, globals := gls, mem := mem, stack := [] } =
              .ok .normal { locals := locs3, globals := gls, mem := mem, stack := [mem.read32 (levelAddr l + 4)] } := by
            simp [byteEvalInstrs, byteEvalInstr, locs3, setAt]
          rcases hth with ⟨_, hbn | hbn, _⟩ | ⟨rfl, hbr⟩ | ⟨_, hbrC, _⟩
          · exact False.elim (byteEvalInstrs_snoc_ret_ne_normal (xs := [
              .localGet 3, .call 39, .localSet 5,
              .localGet 5, .localGet 3, .i32Eq, .ifElse .empty [.localGet 0, .ret] [],
              .localGet 5, .call 30]) hbn)
          · exact False.elim (byteEvalInstrs_noBr_ne_br hbn)
          · obtain ⟨f3, hf3, h3⟩ := byteEvalInstrs_det_prefix hpreR1 hbr
            obtain ⟨f4, st1, hf4, hc1, h4⟩ := byteEvalInstrs_call_cons_elim h3
            obtain ⟨_, hloc1, r1, A1, hstk1, hext1, hvr1, heqv1⟩ :=
              ih f4 (by omega) _ gls mem A _ [] .normal st1 hva hc1
            let locs5 := setAt locs3 5 r1
            have hpreEq : byteEvalInstrs env 15 [.localSet 5, .localGet 5, .localGet 3, .i32Eq] st1 =
                .ok .normal ⟨locs5, st1.globals, st1.mem,
                  [boolToU32 (r1 == mem.read32 (levelAddr l + 4))]⟩ := by
              rcases st1 with ⟨l1s, g1s, m1s, s1s⟩; dsimp only at hloc1 hstk1; subst hloc1; subst hstk1
              simp [byteEvalInstrs, byteEvalInstr, locs5, locs3, setAt]
            obtain ⟨f5, hf5, h5⟩ := byteEvalInstrs_det_prefix hpreEq h4
            rcases byteEvalInstrs_ifEmpty_elim h5 with ⟨hreq, _, _, hthEq⟩ | ⟨_, f6, hf6, hmk⟩
            · rcases hthEq with ⟨_, h0 | h0, _⟩ | ⟨_, h0⟩ | ⟨_, hc, _⟩
              · exact False.elim (byteEvalInstrs_snoc_ret_ne_normal (xs := [.localGet 0]) h0)
              · exact False.elim (byteEvalInstrs_noBr_ne_br h0)
              · have hdetL : byteEvalInstrs env 10 [.localGet 0, .ret]
                    { locals := locs5, globals := st1.globals, mem := st1.mem, stack := [] } =
                    .ok .ret { locals := locs5, globals := st1.globals, mem := st1.mem, stack := [l] } := by
                  simp [byteEvalInstrs, byteEvalInstr, locs5, locs3, locs2, setAt, initLocals, List.getD]
                obtain ⟨_, rfl⟩ := byteEvalInstrs_det hdetL h0
                simp only [takeResults, Option.some.injEq] at htake; subst htake
                rw [hstEq]
                obtain ⟨hl1, hdl1⟩ := hext1 l hl
                exact ⟨rfl, rfl, l, A1, rfl, hext1, hl1, by rw [hdl1, hden]; exact MathLevel.equiv_refl _⟩
              · cases hc
            · have hpreS : byteEvalInstrs env 5 [.localGet 5]
                  { locals := locs5, globals := st1.globals, mem := st1.mem, stack := [] } =
                  .ok .normal { locals := locs5, globals := st1.globals, mem := st1.mem, stack := [r1] } := by
                simp [byteEvalInstrs, byteEvalInstr, locs5, setAt]
              obtain ⟨f7, _, h7⟩ := byteEvalInstrs_det_prefix hpreS hmk
              obtain ⟨f8, stS, _, hcS, h8⟩ := byteEvalInstrs_call_cons_elim h7
              obtain ⟨_, _, rS, AS, hstkS, hextS, hvrS, hdrS⟩ :=
                H.h_mk_succ f8 _ st1.globals st1.mem A1 r1 [] .normal stS hvr1 hcS
              cases f8 with | zero => simp [byteEvalInstrs] at h8 | succ f9 =>
              cases f9 with | zero => simp [byteEvalInstrs, byteEvalInstr] at h8 | succ _ =>
              simp only [byteEvalInstrs, byteEvalInstr] at h8; cases h8
              rw [hstkS] at htake; simp only [takeResults, Option.some.injEq] at htake; subst htake
              rw [hstEq]
              refine ⟨rfl, rfl, rS, AS, rfl, ArenaExtends.trans hext1 hextS, hvrS, ?_⟩
              rw [hdrS, ← hda]
              exact equiv_succ_congr heqv1
          · rw [hbrC] at hctrlC; rcases hctrlC with hc | hc <;> cases hc
        · simp at habs
      | max u v =>
        have hspec := A.node_spec l hl; rw [hden] at hspec
        obtain ⟨_, hva, hvb, hda, hdb⟩ := hspec
        let locs4 := setAt (setAt locs2 3 (mem.read32 (levelAddr l + 4))) 4 (mem.read32 (levelAddr l + 8))
        have hpre : byteEvalInstrs env 65 [
            .localGet 0, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
            .i32Const 0x05000000, .localGet 0, .i32Const 4, .i32Shl, .i32Add, .localSet 1,
            .localGet 1, .i32Load 2 0, .localSet 2,
            .localGet 2, .i32Const 4, .i32Eq, .ifElse .empty [.localGet 0, .ret] [],
            .localGet 1, .i32Const 4, .i32Add, .i32Load 2 0, .localSet 3,
            .localGet 2, .i32Const 1, .i32Eq, .ifElse .empty [
              .localGet 3, .call 39, .localSet 5,
              .localGet 5, .localGet 3, .i32Eq, .ifElse .empty [.localGet 0, .ret] [],
              .localGet 5, .call 30, .ret] [],
            .localGet 1, .i32Const 8, .i32Add, .i32Load 2 0, .localSet 4,
            .localGet 2, .i32Const 2, .i32Eq]
            { locals := initLocals [l], globals := gls, mem := mem, stack := [] } =
            .ok .normal { locals := locs4, globals := gls, mem := mem, stack := [1] } := by
          simp [byteEvalInstrs, byteEvalInstr, initLocals, List.getD, hl0F, boolToU32, boolToU32_ne_zero,
            hshl4, levelAddr_fold, locs4, locs2, setAt, eff_add_zero, hld0, hld4, hld8, htag, hden, tagOf]
        obtain ⟨f1, hf1, h1⟩ := byteEvalInstrs_det_prefix hpre hevC
        rcases byteEvalInstrs_ifEmpty_elim h1 with ⟨_, f2, hf2, hth⟩ | ⟨habs, _⟩
        · have hpreA : byteEvalInstrs env 5 [.localGet 3]
              { locals := locs4, globals := gls, mem := mem, stack := [] } =
              .ok .normal { locals := locs4, globals := gls, mem := mem, stack := [mem.read32 (levelAddr l + 4)] } := by
            simp [byteEvalInstrs, byteEvalInstr, locs4, setAt]
          rcases hth with ⟨_, hbn | hbn, _⟩ | ⟨rfl, hbr⟩ | ⟨_, hbrC, _⟩
          · exact False.elim (byteEvalInstrs_snoc_ret_ne_normal (xs := [
              .localGet 3, .call 39, .localGet 4, .call 39, .call 34]) hbn)
          · exact False.elim (byteEvalInstrs_noBr_ne_br hbn)
          · obtain ⟨f3, hf3, h3⟩ := byteEvalInstrs_det_prefix hpreA hbr
            obtain ⟨f4, st1, hf4, hc1, h4⟩ := byteEvalInstrs_call_cons_elim h3
            obtain ⟨_, hloc1, r1, A1, hstk1, hext1, hvr1, heqv1⟩ :=
              ih f4 (by omega) _ gls mem A _ [] .normal st1 hva hc1
            have hpreB : byteEvalInstrs env 5 [.localGet 4] st1 =
                .ok .normal { st1 with stack := [mem.read32 (levelAddr l + 8), r1] } := by
              rcases st1 with ⟨l1s, g1s, m1s, s1s⟩; dsimp only at hloc1 hstk1; subst hloc1; subst hstk1
              simp [byteEvalInstrs, byteEvalInstr, locs4, setAt]
            obtain ⟨f5, hf5, h5⟩ := byteEvalInstrs_det_prefix hpreB h4
            obtain ⟨f6, st2, hf6, hc2, h6⟩ := byteEvalInstrs_call_cons_elim h5
            obtain ⟨hvb1, hdb1⟩ := hext1 _ hvb
            obtain ⟨_, _, r2, A2, hstk2, hext2, hvr2, heqv2⟩ :=
              ih f6 (by omega) _ st1.globals st1.mem A1 _ [r1] .normal st2 hvb1 hc2
            obtain ⟨hvr1_2, hdr1_2⟩ := hext2 r1 hvr1
            obtain ⟨f7, stM, _, hcM, h7⟩ := byteEvalInstrs_call_cons_elim h6
            rcases st2 with ⟨l2s, g2s, m2s, s2s⟩; dsimp only at hstk2; subst hstk2
            obtain ⟨_, _, rM, AM, hstkM, hextM, hvrM, heqvM⟩ :=
              H.h_mk_max f7 l2s g2s m2s A2 r1 r2 [] .normal stM hvr1_2 hvr2 hcM
            cases f7 with | zero => simp [byteEvalInstrs] at h7 | succ f8 =>
            cases f8 with | zero => simp [byteEvalInstrs, byteEvalInstr] at h7 | succ _ =>
            simp only [byteEvalInstrs, byteEvalInstr] at h7; cases h7
            rw [hstkM] at htake; simp only [takeResults, Option.some.injEq] at htake; subst htake
            rw [hstEq]
            refine ⟨rfl, rfl, rM, AM, rfl, ArenaExtends.trans (ArenaExtends.trans hext1 hext2) hextM, hvrM, ?_⟩
            rw [hdr1_2] at heqvM
            rw [hdb1] at heqv2
            rw [← hda, ← hdb]
            exact MathLevel.equiv_trans heqvM (equiv_max_congr heqv1 heqv2)
          · rw [hbrC] at hctrlC; rcases hctrlC with hc | hc <;> cases hc
        · simp at habs
      | imax u v =>
        have hspec := A.node_spec l hl; rw [hden] at hspec
        obtain ⟨_, hva, hvb, hda, hdb⟩ := hspec
        let locs4 := setAt (setAt locs2 3 (mem.read32 (levelAddr l + 4))) 4 (mem.read32 (levelAddr l + 8))
        have hpre : byteEvalInstrs env 75 [
            .localGet 0, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
            .i32Const 0x05000000, .localGet 0, .i32Const 4, .i32Shl, .i32Add, .localSet 1,
            .localGet 1, .i32Load 2 0, .localSet 2,
            .localGet 2, .i32Const 4, .i32Eq, .ifElse .empty [.localGet 0, .ret] [],
            .localGet 1, .i32Const 4, .i32Add, .i32Load 2 0, .localSet 3,
            .localGet 2, .i32Const 1, .i32Eq, .ifElse .empty [
              .localGet 3, .call 39, .localSet 5,
              .localGet 5, .localGet 3, .i32Eq, .ifElse .empty [.localGet 0, .ret] [],
              .localGet 5, .call 30, .ret] [],
            .localGet 1, .i32Const 8, .i32Add, .i32Load 2 0, .localSet 4,
            .localGet 2, .i32Const 2, .i32Eq, .ifElse .empty [
              .localGet 3, .call 39, .localGet 4, .call 39, .call 34, .ret] [],
            .localGet 4]
            { locals := initLocals [l], globals := gls, mem := mem, stack := [] } =
            .ok .normal ⟨locs4, gls, mem, [mem.read32 (levelAddr l + 8)]⟩ := by
          simp [byteEvalInstrs, byteEvalInstr, initLocals, List.getD, hl0F, boolToU32_ne_zero,
            hshl4, levelAddr_fold, locs4, locs2, setAt, eff_add_zero, hld0, hld4, hld8, htag, hden, tagOf]
        obtain ⟨f1, hf1, h1⟩ := byteEvalInstrs_det_prefix hpre hevC
        obtain ⟨f2, stR2, hf2, hcR2, h2⟩ := byteEvalInstrs_call_cons_elim h1
        obtain ⟨_, hlocR2, r2, A2, hstkR2, hext2, hvr2, heqv2⟩ :=
          ih f2 (by omega) _ gls mem A _ [] .normal stR2 hvb hcR2
        rw [hdb] at heqv2
        let locs6 := setAt locs4 6 r2
        have hpreR2z : byteEvalInstrs env 12 [.localSet 6, .localGet 6, .i32Eqz] stR2 =
            .ok .normal ⟨locs6, stR2.globals, stR2.mem, [boolToU32 (r2 == 0)]⟩ := by
          rcases stR2 with ⟨l2s, g2s, m2s, s2s⟩; dsimp only at hlocR2 hstkR2; subst hlocR2; subst hstkR2
          simp [byteEvalInstrs, byteEvalInstr, locs6, setAt]
        obtain ⟨f3, hf3, h3⟩ := byteEvalInstrs_det_prefix hpreR2z h2
        rcases byteEvalInstrs_ifEmpty_elim h3 with ⟨hr2z, _, _, hth0⟩ | ⟨_, f4, hf4, h4⟩
        · -- `r2 == 0` -> returns `0`
          have hr2Eq0 : r2 = 0 := eq_of_beq (by cases h : (r2 == 0) <;> simp [h, boolToU32] at hr2z ⊢)
          rcases hth0 with ⟨_, h0 | h0, _⟩ | ⟨_, h0⟩ | ⟨_, hc, _⟩
          · exact False.elim (byteEvalInstrs_snoc_ret_ne_normal (xs := [.i32Const 0]) h0)
          · exact False.elim (byteEvalInstrs_noBr_ne_br h0)
          · obtain ⟨_, hstEq'⟩ := byteEvalInstrs_const_ret_elim h0
            rw [hstEq'] at htake; simp only [takeResults, Option.some.injEq] at htake; subst htake
            rw [hstEq, hstEq']
            have hz0 : A2.denote 0 = .zero := (A2.zero_iff 0 A2.zero_valid).mpr rfl
            rw [hr2Eq0, hz0] at heqv2
            refine ⟨rfl, rfl, 0, A2, rfl, hext2, A2.zero_valid, ?_⟩
            rw [hz0]
            exact MathLevel.equiv_trans (MathLevel.equiv_symm (equiv_imax_zero_right u))
              (equiv_imax_congr (MathLevel.equiv_refl u) heqv2)
          · rw [hc] at hctrlC; rcases hctrlC with h | h <;> cases h
        · -- Call `$level_is_nonzero(r2)` (33)
          have hpreNz : byteEvalInstrs env 5 [.localGet 6]
              { locals := locs6, globals := stR2.globals, mem := stR2.mem, stack := [] } =
              .ok .normal { locals := locs6, globals := stR2.globals, mem := stR2.mem, stack := [r2] } := by
            simp [byteEvalInstrs, byteEvalInstr, locs6, setAt]
          obtain ⟨f5, hf5, h5⟩ := byteEvalInstrs_det_prefix hpreNz h4
          obtain ⟨f6, stNz, hf6, hcNz, h6⟩ := byteEvalInstrs_call_cons_elim h5
          obtain ⟨_, hlocNz, hgNz, hmNz, rNz, hstkNz, hnz⟩ :=
            level_is_nonzero_bytecode_sound H f6 _ stR2.globals stR2.mem A2 r2 [] .normal stNz hvr2 hcNz
          obtain ⟨hva2, hda2⟩ := hext2 _ hva
          rcases stNz with ⟨lNz, gNz, mNz, sNz⟩
          dsimp only at hlocNz hgNz hmNz hstkNz; subst hstkNz
          rcases byteEvalInstrs_ifEmpty_elim h6 with ⟨hrNz, f7, hf7, hthNz⟩ | ⟨_, f7, hf7, h7⟩
          · -- `r2` is nonzero -> returns `mk_max(normalize(a), r2)`
            have hrNzNe0 : rNz ≠ 0 := by intro h0; subst h0; simp at hrNz
            have hpreA : byteEvalInstrs env 5 [.localGet 3]
                ⟨lNz, gNz, mNz, []⟩ =
                .ok .normal ⟨lNz, gNz, mNz, [mem.read32 (levelAddr l + 4)]⟩ := by
              rw [hlocNz]; simp [byteEvalInstrs, byteEvalInstr, locs6, locs4, setAt]
            rcases hthNz with ⟨_, hbn | hbn, _⟩ | ⟨rfl, hbr⟩ | ⟨_, hbrC, _⟩
            · exact False.elim (byteEvalInstrs_snoc_ret_ne_normal (xs := [
                .localGet 3, .call 39, .localGet 6, .call 34]) hbn)
            · exact False.elim (byteEvalInstrs_noBr_ne_br hbn)
            · obtain ⟨f8, hf8, h8⟩ := byteEvalInstrs_det_prefix hpreA hbr
              obtain ⟨f9, stR1, hf9, hcR1, h9⟩ := byteEvalInstrs_call_cons_elim h8
              have hcR1' : byteEvalInstr env f9 (.call Deep.FuncId.level_normalize)
                  ⟨lNz, stR2.globals, stR2.mem, [mem.read32 (levelAddr l + 4)]⟩ = .ok .normal stR1 := by
                rw [← hgNz, ← hmNz]; exact hcR1
              obtain ⟨_, hlocR1, r1, A1, hstkR1, hext1, hvr1, heqv1⟩ :=
                ih f9 (by omega) _ stR2.globals stR2.mem A2 _ [] .normal stR1 hva2 hcR1'
              rw [hda2, hda] at heqv1
              have hpre6 : byteEvalInstrs env 5 [.localGet 6] stR1 =
                  .ok .normal { stR1 with stack := [r2, r1] } := by
                rcases stR1 with ⟨l1s, g1s, m1s, s1s⟩; dsimp only at hlocR1 hstkR1; subst hlocR1; subst hstkR1
                rw [hlocNz]; simp [byteEvalInstrs, byteEvalInstr, locs6, setAt]
              obtain ⟨f10, _, h10⟩ := byteEvalInstrs_det_prefix hpre6 h9
              obtain ⟨f11, stM, _, hcM, h11⟩ := byteEvalInstrs_call_cons_elim h10
              obtain ⟨hvr2_1, hdr2_1⟩ := hext1 r2 hvr2
              obtain ⟨_, _, rM, AM, hstkM, hextM, hvrM, heqvM⟩ :=
                H.h_mk_max f11 _ stR1.globals stR1.mem A1 r1 r2 [] .normal stM hvr1 hvr2_1 hcM
              cases f11 with | zero => simp [byteEvalInstrs] at h11 | succ f12 =>
              cases f12 with | zero => simp [byteEvalInstrs, byteEvalInstr] at h11 | succ _ =>
              simp only [byteEvalInstrs, byteEvalInstr] at h11; cases h11
              rw [hstkM] at htake; simp only [takeResults, Option.some.injEq] at htake; subst htake
              rw [hstEq]
              refine ⟨rfl, rfl, rM, AM, rfl, ArenaExtends.trans (ArenaExtends.trans hext2 hext1) hextM, hvrM, ?_⟩
              rw [hdr2_1] at heqvM
              exact MathLevel.equiv_trans heqvM
                (MathLevel.equiv_trans (equiv_max_congr heqv1 (MathLevel.equiv_refl _))
                  (MathLevel.equiv_trans (MathLevel.equiv_symm (equiv_imax_nonzero (hnz hrNzNe0)))
                    (equiv_imax_congr (MathLevel.equiv_refl u) heqv2)))
            · rw [hbrC] at hctrlC; rcases hctrlC with hc | hc <;> cases hc
          · -- Compute `r1 := normalize(a)` and inspect `tag(r2)`
            rw [hlocNz, hgNz, hmNz] at h7
            have hpreA : byteEvalInstrs env 5 [.localGet 3]
                ⟨locs6, stR2.globals, stR2.mem, []⟩ =
                .ok .normal ⟨locs6, stR2.globals, stR2.mem, [mem.read32 (levelAddr l + 4)]⟩ := by
              simp [byteEvalInstrs, byteEvalInstr, locs6, locs4, setAt]
            obtain ⟨f8, hf8, h8⟩ := byteEvalInstrs_det_prefix hpreA h7
            obtain ⟨f9, stR1, hf9, hcR1, h9⟩ := byteEvalInstrs_call_cons_elim h8
            obtain ⟨_, hlocR1, r1, A1, hstkR1, hext1, hvr1, heqv1⟩ :=
              ih f9 (by omega) _ stR2.globals stR2.mem A2 _ [] .normal stR1 hva2 hcR1
            rw [hda2, hda] at heqv1
            obtain ⟨hvr2_1, hdr2_1⟩ := hext1 r2 hvr2
            have hldR2 := LevelArena.load32_tag A1 hvr2_1
            have htagR2 := LevelArena.read_tag A1 hvr2_1
            let locs8 := setAt (setAt (setAt locs6 5 r1) 7 (levelAddr r2)) 8 (tagOf (A1.denote r2))
            have hpreR2tag : byteEvalInstrs env 25 [
                .localSet 5,
                .i32Const 0x05000000, .localGet 6, .i32Const 4, .i32Shl, .i32Add, .localSet 7,
                .localGet 7, .i32Load 2 0, .localSet 8,
                .localGet 8, .i32Const 2, .i32Eq] stR1 =
                .ok .normal ⟨locs8, stR1.globals, stR1.mem, [boolToU32 (tagOf (A1.denote r2) == 2)]⟩ := by
              rcases stR1 with ⟨l1s, g1s, m1s, s1s⟩; dsimp only at hlocR1 hstkR1; subst hlocR1; subst hstkR1
              simp [byteEvalInstrs, byteEvalInstr, locs8, locs6, setAt, hshl4, levelAddr_fold,
                eff_add_zero, hldR2, htagR2]
            obtain ⟨f10, hf10, h10⟩ := byteEvalInstrs_det_prefix hpreR2tag h9
            rcases byteEvalInstrs_ifEmpty_elim h10 with ⟨ht2, f11, hf11, hth2⟩ | ⟨_, f11, hf11, h11⟩
            · -- `r2 = max(x, y)`: `mk_max(normalize(mk_imax(r1, x)), normalize(mk_imax(r1, y)))`
              have ht2Eq : tagOf (A1.denote r2) = 2 := eq_of_beq (by
                cases h : (tagOf (A1.denote r2) == 2) <;> simp [h, boolToU32] at ht2 ⊢)
              obtain ⟨x, y, hdR2, hvx, hvy, hdx, hdy⟩ := LevelArena.max_children A1 hvr2_1 ht2Eq
              have hldX := LevelArena.load32_a A1 hvr2_1
              have hldY := LevelArena.load32_b A1 hvr2_1
              have hpreX : byteEvalInstrs env 15 [
                  .localGet 5, .localGet 7, .i32Const 4, .i32Add, .i32Load 2 0]
                  ⟨locs8, stR1.globals, stR1.mem, []⟩ =
                  .ok .normal ⟨locs8, stR1.globals, stR1.mem, [stR1.mem.read32 (levelAddr r2 + 4), r1]⟩ := by
                simp [byteEvalInstrs, byteEvalInstr, locs8, setAt, eff_add_zero, hldX]
              rcases hth2 with ⟨_, hbn | hbn, _⟩ | ⟨rfl, hbr⟩ | ⟨_, hbrC, _⟩
              · exact False.elim (byteEvalInstrs_snoc_ret_ne_normal (xs := [
                  .localGet 5, .localGet 7, .i32Const 4, .i32Add, .i32Load 2 0, .call 35, .call 39,
                  .localGet 5, .localGet 7, .i32Const 8, .i32Add, .i32Load 2 0, .call 35, .call 39,
                  .call 34]) hbn)
              · exact False.elim (byteEvalInstrs_noBr_ne_br hbn)
              · obtain ⟨f12, hf12, h12⟩ := byteEvalInstrs_det_prefix hpreX hbr
                obtain ⟨f13, stIx, hf13, hcIx, h13⟩ := byteEvalInstrs_call_cons_elim h12
                obtain ⟨_, hlocIx, rIx, AIx, hstkIx, hextIx, hvrIx, heqvIx⟩ :=
                  H.h_mk_imax f13 _ stR1.globals stR1.mem A1 r1 _ [] .normal stIx hvr1 hvx hcIx
                obtain ⟨f14, stNx, hf14, hcNx, h14⟩ := byteEvalInstrs_call_cons_elim h13
                rcases stIx with ⟨lIx, gIx, mIx, sIx⟩; dsimp only at hlocIx hstkIx; subst hstkIx
                obtain ⟨_, hlocNx, rNx, ANx, hstkNx, hextNx, hvrNx, heqvNx⟩ :=
                  ih f14 (by omega) lIx gIx mIx AIx rIx [] .normal stNx hvrIx hcNx
                obtain ⟨hvr2_nx, hdr2_nx⟩ := (ArenaExtends.trans hextIx hextNx) r2 hvr2_1
                have ht2Nx : tagOf (ANx.denote r2) = 2 := by rw [hdr2_nx]; exact ht2Eq
                obtain ⟨x', y', hdR2', _, hvy', _, hdy'⟩ := LevelArena.max_children ANx hvr2_nx ht2Nx
                have hyEq : y' = y := by rw [hdr2_nx, hdR2] at hdR2'; cases hdR2'; rfl
                rw [hyEq] at hdy'
                have hldYn := LevelArena.load32_b ANx hvr2_nx
                have hpreY : byteEvalInstrs env 15 [
                    .localGet 5, .localGet 7, .i32Const 8, .i32Add, .i32Load 2 0] stNx =
                    .ok .normal { stNx with stack := [stNx.mem.read32 (levelAddr r2 + 8), r1, rNx] } := by
                  rcases stNx with ⟨lNx, gNx, mNx, sNx⟩; dsimp only at hlocNx hstkNx hldYn ⊢
                  subst hlocNx; subst hlocIx; subst hstkNx
                  simp [byteEvalInstrs, byteEvalInstr, locs8, setAt, eff_add_zero, hldYn]
                obtain ⟨f15, hf15, h15⟩ := byteEvalInstrs_det_prefix hpreY h14
                obtain ⟨f16, stIy, hf16, hcIy, h16⟩ := byteEvalInstrs_call_cons_elim h15
                obtain ⟨hvr1_nx, hdr1_nx⟩ := (ArenaExtends.trans hextIx hextNx) r1 hvr1
                obtain ⟨_, _, rIy, AIy, hstkIy, hextIy, hvrIy, heqvIy⟩ :=
                  H.h_mk_imax f16 _ stNx.globals stNx.mem ANx r1 _ [rNx] .normal stIy hvr1_nx hvy' hcIy
                obtain ⟨f17, stNy, hf17, hcNy, h17⟩ := byteEvalInstrs_call_cons_elim h16
                rcases stIy with ⟨lIy, gIy, mIy, sIy⟩; dsimp only at hstkIy; subst hstkIy
                obtain ⟨_, _, rNy, ANy, hstkNy, hextNy, hvrNy, heqvNy⟩ :=
                  ih f17 (by omega) lIy gIy mIy AIy rIy [rNx] .normal stNy hvrIy hcNy
                obtain ⟨f18, stM, _, hcM, h18⟩ := byteEvalInstrs_call_cons_elim h17
                rcases stNy with ⟨lNy, gNy, mNy, sNy⟩; dsimp only at hstkNy; subst hstkNy
                obtain ⟨hvrNx_y, hdrNx_y⟩ := (ArenaExtends.trans hextIy hextNy) rNx hvrNx
                obtain ⟨_, _, rM, AM, hstkM, hextM, hvrM, heqvM⟩ :=
                  H.h_mk_max f18 lNy gNy mNy ANy rNx rNy [] .normal stM hvrNx_y hvrNy hcM
                cases f18 with | zero => simp [byteEvalInstrs] at h18 | succ f19 =>
                cases f19 with | zero => simp [byteEvalInstrs, byteEvalInstr] at h18 | succ _ =>
                simp only [byteEvalInstrs, byteEvalInstr] at h18; cases h18
                rw [hstkM] at htake; simp only [takeResults, Option.some.injEq] at htake; subst htake
                rw [hstEq]
                have hextAll : ArenaExtends A AM :=
                  ArenaExtends.trans (ArenaExtends.trans (ArenaExtends.trans (ArenaExtends.trans
                    (ArenaExtends.trans (ArenaExtends.trans hext2 hext1) hextIx) hextNx) hextIy) hextNy) hextM
                refine ⟨rfl, rfl, rM, AM, rfl, hextAll, hvrM, ?_⟩
                rw [hdrNx_y] at heqvM
                have hNxEqv : (ANx.denote rNx).equiv (.imax (A1.denote r1) x) := by
                  rw [hdx] at heqvIx; exact MathLevel.equiv_trans heqvNx heqvIx
                have hNyEqv : (ANy.denote rNy).equiv (.imax (A1.denote r1) y) := by
                  rw [hdr1_nx, hdy'] at heqvIy; exact MathLevel.equiv_trans heqvNy heqvIy
                have hR2Eqv : (MathLevel.max x y).equiv v := by
                  rw [← hdR2, hdr2_1]; exact heqv2
                exact MathLevel.equiv_trans heqvM
                  (MathLevel.equiv_trans (equiv_max_congr hNxEqv hNyEqv)
                    (MathLevel.equiv_trans (MathLevel.equiv_symm (equiv_imax_max _ x y))
                      (equiv_imax_congr heqv1 hR2Eqv)))
              · rw [hbrC] at hctrlC; rcases hctrlC with hc | hc <;> cases hc
            · -- Check `tag(r2) == 3` (`IMax`) vs default `mk_imax(r1, r2)`
              have hpre3 : byteEvalInstrs env 10 [.localGet 8, .i32Const 3, .i32Eq]
                  ⟨locs8, stR1.globals, stR1.mem, []⟩ =
                  .ok .normal ⟨locs8, stR1.globals, stR1.mem, [boolToU32 (tagOf (A1.denote r2) == 3)]⟩ := by
                simp [byteEvalInstrs, byteEvalInstr, locs8, setAt]
              obtain ⟨f12, hf12, h12⟩ := byteEvalInstrs_det_prefix hpre3 h11
              rcases byteEvalInstrs_ifEmpty_elim h12 with ⟨ht3, f13, hf13, hth3⟩ | ⟨_, f13, _, h13⟩
              · -- `r2 = imax(x, y)`: `mk_max(normalize(mk_imax(r1, y)), r2)`
                have ht3Eq : tagOf (A1.denote r2) = 3 := eq_of_beq (by
                  cases h : (tagOf (A1.denote r2) == 3) <;> simp [h, boolToU32] at ht3 ⊢)
                obtain ⟨x, y, hdR2, _, hvy, _, hdy⟩ := LevelArena.imax_children A1 hvr2_1 ht3Eq
                have hldY := LevelArena.load32_b A1 hvr2_1
                have hpreY : byteEvalInstrs env 15 [
                    .localGet 5, .localGet 7, .i32Const 8, .i32Add, .i32Load 2 0]
                    ⟨locs8, stR1.globals, stR1.mem, []⟩ =
                    .ok .normal ⟨locs8, stR1.globals, stR1.mem, [stR1.mem.read32 (levelAddr r2 + 8), r1]⟩ := by
                  simp [byteEvalInstrs, byteEvalInstr, locs8, setAt, eff_add_zero, hldY]
                rcases hth3 with ⟨_, hbn | hbn, _⟩ | ⟨rfl, hbr⟩ | ⟨_, hbrC, _⟩
                · exact False.elim (byteEvalInstrs_snoc_ret_ne_normal (xs := [
                    .localGet 5, .localGet 7, .i32Const 8, .i32Add, .i32Load 2 0, .call 35, .call 39,
                    .localGet 6, .call 34]) hbn)
                · exact False.elim (byteEvalInstrs_noBr_ne_br hbn)
                · obtain ⟨f14, hf14, h14⟩ := byteEvalInstrs_det_prefix hpreY hbr
                  obtain ⟨f15, stIy, hf15, hcIy, h15⟩ := byteEvalInstrs_call_cons_elim h14
                  obtain ⟨_, hlocIy, rIy, AIy, hstkIy, hextIy, hvrIy, heqvIy⟩ :=
                    H.h_mk_imax f15 _ stR1.globals stR1.mem A1 r1 _ [] .normal stIy hvr1 hvy hcIy
                  obtain ⟨f16, stNy, hf16, hcNy, h16⟩ := byteEvalInstrs_call_cons_elim h15
                  rcases stIy with ⟨lIy, gIy, mIy, sIy⟩; dsimp only at hlocIy hstkIy; subst hstkIy
                  obtain ⟨_, hlocNy, rNy, ANy, hstkNy, hextNy, hvrNy, heqvNy⟩ :=
                    ih f16 (by omega) lIy gIy mIy AIy rIy [] .normal stNy hvrIy hcNy
                  have hpre6 : byteEvalInstrs env 5 [.localGet 6] stNy =
                      .ok .normal { stNy with stack := [r2, rNy] } := by
                    rcases stNy with ⟨lNy, gNy, mNy, sNy⟩; dsimp only at hlocNy hstkNy
                    subst hlocNy; subst hlocIy; subst hstkNy
                    simp [byteEvalInstrs, byteEvalInstr, locs8, locs6, setAt]
                  obtain ⟨f17, _, h17⟩ := byteEvalInstrs_det_prefix hpre6 h16
                  obtain ⟨f18, stM, _, hcM, h18⟩ := byteEvalInstrs_call_cons_elim h17
                  obtain ⟨hvr2_ny, hdr2_ny⟩ := (ArenaExtends.trans hextIy hextNy) r2 hvr2_1
                  obtain ⟨_, _, rM, AM, hstkM, hextM, hvrM, heqvM⟩ :=
                    H.h_mk_max f18 _ stNy.globals stNy.mem ANy rNy r2 [] .normal stM hvrNy hvr2_ny hcM
                  cases f18 with | zero => simp [byteEvalInstrs] at h18 | succ f19 =>
                  cases f19 with | zero => simp [byteEvalInstrs, byteEvalInstr] at h18 | succ _ =>
                  simp only [byteEvalInstrs, byteEvalInstr] at h18; cases h18
                  rw [hstkM] at htake; simp only [takeResults, Option.some.injEq] at htake; subst htake
                  rw [hstEq]
                  have hextAll : ArenaExtends A AM :=
                    ArenaExtends.trans (ArenaExtends.trans (ArenaExtends.trans
                      (ArenaExtends.trans hext2 hext1) hextIy) hextNy) hextM
                  refine ⟨rfl, rfl, rM, AM, rfl, hextAll, hvrM, ?_⟩
                  rw [hdr2_ny, hdR2] at heqvM
                  have hNyEqv : (ANy.denote rNy).equiv (.imax (A1.denote r1) y) := by
                    rw [hdy] at heqvIy; exact MathLevel.equiv_trans heqvNy heqvIy
                  have hR2Eqv : (MathLevel.imax x y).equiv v := by
                    rw [← hdR2, hdr2_1]; exact heqv2
                  exact MathLevel.equiv_trans heqvM
                    (MathLevel.equiv_trans (equiv_max_congr hNyEqv (MathLevel.equiv_refl _))
                      (MathLevel.equiv_trans (MathLevel.equiv_symm (equiv_imax_imax _ x y))
                        (equiv_imax_congr heqv1 hR2Eqv)))
                · rw [hbrC] at hctrlC; rcases hctrlC with hc | hc <;> cases hc
              · -- Default: `mk_imax(r1, r2)`
                have hpreDef : byteEvalInstrs env 10 [.localGet 5, .localGet 6]
                    ⟨locs8, stR1.globals, stR1.mem, []⟩ =
                    .ok .normal ⟨locs8, stR1.globals, stR1.mem, [r2, r1]⟩ := by
                  simp [byteEvalInstrs, byteEvalInstr, locs8, locs6, setAt]
                obtain ⟨f14, _, h14⟩ := byteEvalInstrs_det_prefix hpreDef h13
                obtain ⟨f15, stI, _, hcI, h15⟩ := byteEvalInstrs_call_cons_elim h14
                obtain ⟨rfl, rfl⟩ := byteEvalInstrs_nil_elim h15
                obtain ⟨_, _, rI, AI, hstkI, hextI, hvrI, heqvI⟩ :=
                  H.h_mk_imax f15 _ stR1.globals stR1.mem A1 r1 r2 [] .normal resSt hvr1 hvr2_1 hcI
                rw [hstkI] at htake; simp only [takeResults, Option.some.injEq] at htake; subst htake
                rw [hstEq]
                refine ⟨rfl, rfl, rI, AI, rfl, ArenaExtends.trans (ArenaExtends.trans hext2 hext1) hextI, hvrI, ?_⟩
                rw [hdr2_1] at heqvI
                exact MathLevel.equiv_trans heqvI (equiv_imax_congr heqv1 heqv2)

/--
  **L0 DISCHARGED (`LevelOrderEnv.ofBytecode`)**:
  Constructs a full `LevelOrderEnv env` directly from `LevelOrderBytecodeEnv env`,
  discharging BOTH `h_mk_succ` (`$level_mk_succ`, 10 bytes) AND `h_normalize`
  (`$level_normalize`, 242 bytes) — plus `$level_mk_max` (108 bytes), `$level_mk_imax`
  (92 bytes), and `$level_is_nonzero` (91 bytes) — directly from real Wasm32 bytecode!
-/
theorem LevelOrderEnv.ofBytecode {env : ModuleEnv} (H : LevelOrderBytecodeEnv env) :
    LevelOrderEnv env := {
  h_geq_core := H.h_geq_core
  h_geq := H.h_geq
  h_equiv := H.h_equiv
  h_get_base := H.h_get_base
  h_get_offset := H.h_get_offset
  h_mk_succ_n_code := H.h_mk_succ_n_code
  h_mk_succ := H.h_mk_succ
  h_normalize := H.h_normalize
}

end Proofs.LevelOrder



