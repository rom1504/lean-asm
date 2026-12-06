import Wasm.Eval

/-!
  `Wasm.SymExec` — Sound Abstract Interpreter / Symbolic Memory-Safety Verifier
  for `Wasm.Instr` (completely proved, no custom axioms).

  Tracks:
  - Closed `UInt32` intervals `[lo, hi]` for locals and stack values
  - Local-variable references (`localRef`) and unsigned comparison witnesses
    (`cmpGeU`, `cmpGtU`, `cmpLtU`, `cmpLeU`) for path-sensitive `if` refinement
  - Optional global-variable interval invariants (`globalBounds`)
  - Exact bitwise-AND masking (`x &&& m ≤ m`), non-overflowing shifts (`shl`/`shr_u`),
    and non-overflowing arithmetic (`add`/`sub`/`mul`)
  - Sound structured control flow (`block`, `loop` via single-pass havoc of
    loop-written locals, `ifElse`, `br`, `br_if`, `ret`)
  - Mutually recursive call-graph closure via strong induction on evaluation fuel

  Master Soundness Theorem (`safeList_sound`):
  If `checkSafeList forbidden gb env safeList = true`, then for ALL `fuel`,
  ALL `fidx ∈ safeList`, ALL `args`, ALL `globals` satisfying `GlobalsSat gb globals`,
  and ALL initial memories `mem`, executing `fidx` via `execRaw` NEVER writes
  (via `i32.store`, `i32.store8`, or `memory.copy`) to any address overlapping any
  4-byte word in `forbidden`, preserves `mem.read32 c` for every `c ∈ forbidden`,
  and preserves `GlobalsSat gb`.
-/

namespace Wasm.SymExec

open Wasm

/-- Maximum `UInt32` value as `Nat` (`2^32 - 1 = 0xFFFFFFFF`). -/
def maxU32 : Nat := 0xFFFFFFFF

-- =============================================================================
-- 1. Memory-Safety Specification
-- =============================================================================

/-- A 4-byte `i32.store` at `addr` does not overlap any 4-byte word `[c, c + 4)` in `forbidden`. -/
def wordDisjoint (forbidden : List UInt32) (addr : UInt32) : Prop :=
  ∀ c ∈ forbidden, addr.toNat + 4 ≤ c.toNat ∨ c.toNat + 4 ≤ addr.toNat

/-- A byte-range write `[start, start + len)` does not overlap any 4-byte word in `forbidden`. -/
def rangeDisjoint (forbidden : List UInt32) (start len : Nat) : Prop :=
  ∀ c ∈ forbidden, start + len ≤ c.toNat ∨ c.toNat + 4 ≤ start

/-- Every new 32-bit or byte-range write from `m0` to `m` is disjoint from `forbidden`,
    and every 32-bit word in `forbidden` is preserved in `read32`. -/
def MemSafeTransition (forbidden : List UInt32) (m0 m : Mem) : Prop :=
  m0.NewWritesSatisfy m (wordDisjoint forbidden) ∧
  m0.NewByteWritesSatisfy m (rangeDisjoint forbidden) ∧
  (∀ c ∈ forbidden, m.read32 c = m0.read32 c)

theorem MemSafeTransition.refl (forbidden : List UInt32) (m : Mem) :
    MemSafeTransition forbidden m m :=
  ⟨fun _ h => Or.inl h, fun _ h => Or.inl h, fun _ _ => rfl⟩

theorem MemSafeTransition.trans {forbidden : List UInt32} {m0 m1 m2 : Mem}
    (h01 : MemSafeTransition forbidden m0 m1)
    (h12 : MemSafeTransition forbidden m1 m2) :
    MemSafeTransition forbidden m0 m2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    rcases h12.1 a ha with h1 | hp
    · exact h01.1 a h1
    · exact Or.inr hp
  · intro r hr
    rcases h12.2.1 r hr with h1 | hp
    · exact h01.2.1 r h1
    · exact Or.inr hp
  · intro c hc
    rw [h12.2.2 c hc, h01.2.2 c hc]

/-- Global-variable interval invariant: every `(g, lo, hi)` in `gb` satisfies `lo ≤ globals g ≤ hi`. -/
def GlobalsSat (gb : List (Nat × Nat × Nat)) (globals : Nat → UInt32) : Prop :=
  ∀ p ∈ gb, p.2.1 ≤ (globals p.1).toNat ∧ (globals p.1).toNat ≤ p.2.2

theorem GlobalsSat.nil (globals : Nat → UInt32) : GlobalsSat [] globals := by
  intro _ h; cases h

-- =============================================================================
-- 2. Abstract Domain
-- =============================================================================

/-- Abstract value on the Wasm operand stack. -/
inductive AVal where
  | range (lo hi : Nat)
  | localRef (idx : Nat) (lo hi : Nat)
  | cmpGeU (idx : Nat) (k : Nat)
  | cmpGtU (idx : Nat) (k : Nat)
  | cmpLtU (idx : Nat) (k : Nat)
  | cmpLeU (idx : Nat) (k : Nat)
  deriving Repr, DecidableEq

def AVal.any : AVal := .range 0 maxU32

def AVal.const (v : UInt32) : AVal := .range v.toNat v.toNat

/-- Extract the closed interval `[lo, hi]` guaranteed for any `AVal`. -/
def AVal.bounds : AVal → Nat × Nat
  | .range lo hi => (lo, hi)
  | .localRef _ lo hi => (lo, hi)
  | .cmpGeU _ _ | .cmpGtU _ _ | .cmpLtU _ _ | .cmpLeU _ _ => (0, 1)

/-- Join (least upper bound) of two abstract values. -/
def AVal.join (a b : AVal) : AVal :=
  if a == b then a
  else
    let (l1, h1) := a.bounds
    let (l2, h2) := b.bounds
    .range (min l1 l2) (max h1 h2)

/-- Forget any reference to local `idx` (called when `local.set idx` / `local.tee idx` executes). -/
def AVal.forgetLocal (idx : Nat) : AVal → AVal
  | .localRef i lo hi => if i == idx then .range lo hi else .localRef i lo hi
  | .cmpGeU i k => if i == idx then .range 0 1 else .cmpGeU i k
  | .cmpGtU i k => if i == idx then .range 0 1 else .cmpGtU i k
  | .cmpLtU i k => if i == idx then .range 0 1 else .cmpLtU i k
  | .cmpLeU i k => if i == idx then .range 0 1 else .cmpLeU i k
  | other => other

/-- Concretization relation for `AVal`. -/
def AVal.sat (locals : Nat → UInt32) : AVal → UInt32 → Prop
  | .range lo hi, v => lo ≤ v.toNat ∧ v.toNat ≤ hi
  | .localRef idx lo hi, v => v = locals idx ∧ lo ≤ v.toNat ∧ v.toNat ≤ hi
  | .cmpGeU idx k, v => (v.toNat ≤ 1) ∧ ((v != 0) = decide (k ≤ (locals idx).toNat))
  | .cmpGtU idx k, v => (v.toNat ≤ 1) ∧ ((v != 0) = decide (k < (locals idx).toNat))
  | .cmpLtU idx k, v => (v.toNat ≤ 1) ∧ ((v != 0) = decide ((locals idx).toNat < k))
  | .cmpLeU idx k, v => (v.toNat ≤ 1) ∧ ((v != 0) = decide ((locals idx).toNat ≤ k))

theorem AVal.sat_any (locals : Nat → UInt32) (v : UInt32) : AVal.sat locals .any v := by
  simp only [AVal.any, AVal.sat, maxU32]
  have h := v.toNat_lt
  omega

theorem AVal.sat_const (locals : Nat → UInt32) (v : UInt32) :
    AVal.sat locals (AVal.const v) v := by
  simp only [AVal.const, AVal.sat]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩

theorem AVal.sat_bounds {locals : Nat → UInt32} {av : AVal} {v : UInt32}
    (h : AVal.sat locals av v) : av.bounds.1 ≤ v.toNat ∧ v.toNat ≤ av.bounds.2 := by
  cases av <;> simp only [AVal.sat, AVal.bounds] at h ⊢ <;> omega

theorem AVal.sat_join_left {locals : Nat → UInt32} {a b : AVal} {v : UInt32}
    (h : AVal.sat locals a v) : AVal.sat locals (AVal.join a b) v := by
  unfold AVal.join
  split
  · exact h
  · have hb := AVal.sat_bounds h
    simp only [AVal.sat]
    omega

theorem AVal.sat_join_right {locals : Nat → UInt32} {a b : AVal} {v : UInt32}
    (h : AVal.sat locals b v) : AVal.sat locals (AVal.join a b) v := by
  unfold AVal.join
  split
  · rename_i heq
    have : a = b := eq_of_beq heq
    rw [this]; exact h
  · have hb := AVal.sat_bounds h
    simp only [AVal.sat]
    omega

theorem AVal.sat_forgetLocal {locals : Nat → UInt32} {idx : Nat} {newVal : UInt32}
    {av : AVal} {v : UInt32} (h : AVal.sat locals av v) :
    AVal.sat (setAt locals idx newVal) (av.forgetLocal idx) v := by
  cases av with
  | range lo hi => exact h
  | localRef i lo hi =>
    simp only [AVal.forgetLocal]
    split
    · exact ⟨h.2.1, h.2.2⟩
    · rename_i hne
      have hbf : (i == idx) = false := Bool.eq_false_iff.mpr hne
      simp only [AVal.sat, setAt, hbf]
      exact h
  | cmpGeU i k =>
    simp only [AVal.forgetLocal]
    split
    · simp only [AVal.sat] at h ⊢; omega
    · rename_i hne
      have hbf : (i == idx) = false := Bool.eq_false_iff.mpr hne
      simp only [AVal.sat, setAt, hbf]; exact h
  | cmpGtU i k =>
    simp only [AVal.forgetLocal]
    split
    · simp only [AVal.sat] at h ⊢; omega
    · rename_i hne
      have hbf : (i == idx) = false := Bool.eq_false_iff.mpr hne
      simp only [AVal.sat, setAt, hbf]; exact h
  | cmpLtU i k =>
    simp only [AVal.forgetLocal]
    split
    · simp only [AVal.sat] at h ⊢; omega
    · rename_i hne
      have hbf : (i == idx) = false := Bool.eq_false_iff.mpr hne
      simp only [AVal.sat, setAt, hbf]; exact h
  | cmpLeU i k =>
    simp only [AVal.forgetLocal]
    split
    · simp only [AVal.sat] at h ⊢; omega
    · rename_i hne
      have hbf : (i == idx) = false := Bool.eq_false_iff.mpr hne
      simp only [AVal.sat, setAt, hbf]; exact h

/-- Pointwise abstract-stack satisfaction relation (zero Mathlib dependencies). -/
inductive StackSat (locals : Nat → UInt32) : List AVal → List UInt32 → Prop where
  | nil : StackSat locals [] []
  | cons {av : AVal} {v : UInt32} {astk : List AVal} {stk : List UInt32} :
      AVal.sat locals av v → StackSat locals astk stk → StackSat locals (av :: astk) (v :: stk)

/-- Abstract execution state: association list of local bounds + optional abstract stack. -/
structure AState where
  locals : List (Nat × (Nat × Nat))
  stack  : Option (List AVal)
  deriving Repr, DecidableEq

def AState.top : AState := { locals := [], stack := none }

def AState.getLocal (as : AState) (idx : Nat) : Nat × Nat :=
  match as.locals.find? (fun p => p.1 == idx) with
  | some (_, r) => r
  | none => (0, maxU32)

def AState.setLocal (as : AState) (idx : Nat) (r : Nat × Nat) : AState :=
  { locals := (idx, r) :: as.locals.filter (fun p => p.1 != idx)
    stack  := as.stack.map (List.map (AVal.forgetLocal idx)) }

def AState.refineLocal (as : AState) (idx : Nat) (lo hi : Nat) : AState :=
  let (curLo, curHi) := as.getLocal idx
  { locals := (idx, (max curLo lo, min curHi hi)) :: as.locals.filter (fun p => p.1 != idx)
    stack  := as.stack }

def AState.push (as : AState) (v : AVal) : AState :=
  { as with stack := as.stack.map (fun s => v :: s) }

def AState.pop (as : AState) : AVal × AState :=
  match as.stack with
  | none => (AVal.any, as)
  | some (v :: rest) => (v, { as with stack := some rest })
  | some [] => (AVal.any, { as with stack := none })

def AState.popN : Nat → AState → AState
  | 0, as => as
  | n + 1, as => AState.popN n (as.pop.2)

def AState.pushManyAny : Nat → AState → AState
  | 0, as => as
  | n + 1, as => (AState.pushManyAny n as).push AVal.any

def AState.havocLocals (as : AState) (written : List Nat) : AState :=
  { locals := as.locals.filter (fun p => !written.contains p.1)
    stack  := none }

/-- Join two lists of local bounds (keeping only indices constrained in both). -/
def joinLocals (l1 l2 : List (Nat × (Nat × Nat))) : List (Nat × (Nat × Nat)) :=
  l1.filterMap fun (idx, (lo1, hi1)) =>
    match l2.find? (fun p => p.1 == idx) with
    | some (_, (lo2, hi2)) => some (idx, (min lo1 lo2, max hi1 hi2))
    | none => none

/-- Join two abstract stacks. -/
def joinStack : Option (List AVal) → Option (List AVal) → Option (List AVal)
  | some s1, some s2 =>
    if s1.length == s2.length then some (List.zipWith AVal.join s1 s2) else none
  | _, _ => none

def AState.join (a b : AState) : AState :=
  { locals := joinLocals a.locals b.locals
    stack  := joinStack a.stack b.stack }

def joinOpt : Option AState → Option AState → Option AState
  | none, o => o
  | o, none => o
  | some a, some b => some (AState.join a b)

/-- Concretization of `AState`: every bound in `as.locals` holds, and stack matches if known. -/
def AState.sat (as : AState) (st : State) : Prop :=
  (∀ p ∈ as.locals, p.2.1 ≤ (st.locals p.1).toNat ∧ (st.locals p.1).toNat ≤ p.2.2) ∧
  (match as.stack with
   | none => True
   | some astk => StackSat st.locals astk st.stack)

theorem AState.sat_top (st : State) : AState.top.sat st := by
  refine ⟨?_, trivial⟩
  intro _ h; cases h

private theorem find?_mem_and_pred {α : Type} {p : α → Bool} {l : List α} {x : α}
    (h : l.find? p = some x) : x ∈ l ∧ p x = true := by
  induction l with
  | nil => simp at h
  | cons a as ih =>
    simp only [List.find?] at h
    cases hpa : p a with
    | true =>
      simp only [hpa, Option.some.injEq] at h
      subst h
      exact ⟨List.mem_cons_self, hpa⟩
    | false =>
      simp only [hpa] at h
      have ⟨hm, hp⟩ := ih h
      exact ⟨List.mem_cons_of_mem a hm, hp⟩

private theorem StackSat.forgetLocal {locals : Nat → UInt32} {idx : Nat} {v : UInt32}
    {astk : List AVal} {stk : List UInt32} (h : StackSat locals astk stk) :
    StackSat (setAt locals idx v) (astk.map (AVal.forgetLocal idx)) stk := by
  induction h with
  | nil => exact StackSat.nil
  | cons ha _ ih => exact StackSat.cons (AVal.sat_forgetLocal ha) ih

theorem AState.sat_getLocal {as : AState} {st : State} (h : as.sat st) (idx : Nat) :
    (as.getLocal idx).1 ≤ (st.locals idx).toNat ∧ (st.locals idx).toNat ≤ (as.getLocal idx).2 := by
  unfold AState.getLocal
  cases hfind : as.locals.find? (fun p => p.1 == idx) with
  | none =>
    have hlt := (st.locals idx).toNat_lt
    simp only [maxU32]; omega
  | some p =>
    have ⟨hmem, heq⟩ := find?_mem_and_pred hfind
    have hidx : p.1 = idx := eq_of_beq heq
    have hb := h.1 p hmem
    rw [hidx] at hb
    exact hb

theorem AState.sat_setLocal {as : AState} {st : State} {idx : Nat} {v : UInt32} {lo hi : Nat}
    (h : as.sat st) (hv : lo ≤ v.toNat ∧ v.toNat ≤ hi) :
    (as.setLocal idx (lo, hi)).sat { st with locals := setAt st.locals idx v } := by
  refine ⟨?_, ?_⟩
  · intro p hp
    simp only [AState.setLocal, List.mem_cons, List.mem_filter, bne_iff_ne] at hp
    rcases hp with rfl | ⟨hmem, hne⟩
    · simp only [setAt, beq_self_eq_true, ite_true]; exact hv
    · have hb : (p.1 == idx) = false := beq_false_of_ne hne
      simp only [setAt, hb]
      exact h.1 p hmem
  · cases hstk : as.stack with
    | none => simp [AState.setLocal, hstk]
    | some astk =>
      simp only [AState.setLocal, hstk, Option.map_some]
      have h2 := h.2
      rw [hstk] at h2
      exact StackSat.forgetLocal h2

theorem AState.sat_refineLocal {as : AState} {st : State} {idx lo hi : Nat}
    (h : as.sat st) (hlo : lo ≤ (st.locals idx).toNat) (hhi : (st.locals idx).toNat ≤ hi) :
    (as.refineLocal idx lo hi).sat st := by
  refine ⟨?_, h.2⟩
  intro p hp
  simp only [AState.refineLocal, List.mem_cons, List.mem_filter] at hp
  rcases hp with rfl | ⟨hmem, _⟩
  · have hcur := AState.sat_getLocal h idx
    exact ⟨Nat.max_le.mpr ⟨hcur.1, hlo⟩, Nat.le_min.mpr ⟨hcur.2, hhi⟩⟩
  · exact h.1 p hmem

theorem AState.sat_push {as : AState} {st : State} {av : AVal} {v : UInt32}
    (h : as.sat st) (hv : AVal.sat st.locals av v) :
    (as.push av).sat { st with stack := v :: st.stack } := by
  refine ⟨h.1, ?_⟩
  cases hstk : as.stack with
  | none => simp [AState.push, hstk]
  | some astk =>
    simp only [AState.push, hstk, Option.map_some]
    have h2 := h.2; rw [hstk] at h2
    exact StackSat.cons hv h2

theorem AState.sat_pop {as : AState} {st : State} {v : UInt32} {rest : List UInt32}
    (h : as.sat { st with stack := v :: rest }) :
    AVal.sat st.locals as.pop.1 v ∧ as.pop.2.sat { st with stack := rest } := by
  cases hstk : as.stack with
  | none =>
    simp only [AState.pop, AState.sat, hstk]
    exact ⟨AVal.sat_any _ _, h.1, trivial⟩
  | some astk =>
    cases astk with
    | nil =>
      have h2 := h.2; rw [hstk] at h2; cases h2
    | cons av arest =>
      have h2 := h.2; rw [hstk] at h2
      cases h2 with
      | cons hav hrest =>
        simp only [AState.pop, hstk]
        exact ⟨hav, ⟨h.1, hrest⟩⟩

theorem AState.sat_popN :
    ∀ {n : Nat} {as : AState} {st : State} {args rest : List UInt32},
      as.sat st → popArgs n st.stack = some (args, rest) →
      (as.popN n).sat { st with stack := rest } := by
  intro n
  induction n with
  | zero =>
    intro as st args rest h hpop
    simp only [popArgs, Option.some.injEq, Prod.mk.injEq] at hpop
    rcases hpop with ⟨_, rfl⟩
    exact h
  | succ n ih =>
    intro as st args rest h hpop
    cases hst : st.stack with
    | nil => simp [popArgs, hst] at hpop
    | cons v vs =>
      simp only [popArgs, hst] at hpop
      cases hpop2 : popArgs n vs with
      | none => simp [hpop2] at hpop
      | some p =>
        simp only [hpop2, Option.some.injEq, Prod.mk.injEq] at hpop
        rcases hpop with ⟨_, rfl⟩
        have h' : as.sat { st with stack := v :: vs } := by
          cases st; simp only at hst; subst hst; exact h
        have ⟨_, hpop1⟩ := AState.sat_pop h'
        exact ih (st := { st with stack := vs }) hpop1 hpop2

theorem AState.sat_pushManyAny {as : AState} {st : State} :
    ∀ {n : Nat} {vs : List UInt32},
      as.sat st → vs.length = n →
      (as.pushManyAny n).sat { st with stack := vs ++ st.stack }
  | 0, [], h, _ => h
  | 0, _ :: _, _, hlen => by simp at hlen
  | n + 1, [], _, hlen => by simp at hlen
  | n + 1, v :: vs, h, hlen => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    have h1 := AState.sat_pushManyAny (as := as) (st := st) (vs := vs) h hlen
    exact AState.sat_push h1 (AVal.sat_any _ _)

theorem takeResults_length :
    ∀ {n : Nat} {stk vs : List UInt32}, takeResults n stk = some vs → vs.length = n
  | 0, _, _, h => by simp [takeResults] at h; subst h; rfl
  | n + 1, [], _, h => by simp [takeResults] at h
  | n + 1, v :: rest, vs, h => by
    simp only [takeResults] at h
    cases h2 : takeResults n rest with
    | none => simp [h2] at h
    | some vs' =>
      simp only [h2, Option.some.injEq] at h
      subst h
      simp [takeResults_length h2]

theorem AState.sat_havocLocals {as : AState} {st : State} (W : List Nat) (h : as.sat st) :
    (as.havocLocals W).sat st := by
  refine ⟨?_, trivial⟩
  intro p hp
  simp only [AState.havocLocals, List.mem_filter] at hp
  exact h.1 p hp.1

theorem AState.sat_havocLocals_step {as : AState} {st st' : State} {W : List Nat}
    (h : (as.havocLocals W).sat st)
    (hpres : ∀ idx, !W.contains idx → st'.locals idx = st.locals idx) :
    (as.havocLocals W).sat st' := by
  refine ⟨?_, trivial⟩
  intro p hp
  have hfilt : !W.contains p.1 = true := by
    simp only [AState.havocLocals, List.mem_filter] at hp
    exact hp.2
  rw [hpres p.1 hfilt]
  exact h.1 p hp

theorem forall2_zipWith_join_left {locals : Nat → UInt32} :
    ∀ {s1 s2 : List AVal} {stk : List UInt32},
      s1.length = s2.length →
      StackSat locals s1 stk →
      StackSat locals (List.zipWith AVal.join s1 s2) stk
  | [], [], [], _, .nil => .nil
  | a :: s1, b :: s2, v :: stk, hlen, .cons ha hrest => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    exact .cons (AVal.sat_join_left ha) (forall2_zipWith_join_left hlen hrest)

theorem forall2_zipWith_join_right {locals : Nat → UInt32} :
    ∀ {s1 s2 : List AVal} {stk : List UInt32},
      s1.length = s2.length →
      StackSat locals s2 stk →
      StackSat locals (List.zipWith AVal.join s1 s2) stk
  | [], [], [], _, .nil => .nil
  | a :: s1, b :: s2, v :: stk, hlen, .cons hb hrest => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    exact .cons (AVal.sat_join_right hb) (forall2_zipWith_join_right hlen hrest)

theorem AState.sat_join_left {a b : AState} {st : State} (h : a.sat st) :
    (AState.join a b).sat st := by
  refine ⟨?_, ?_⟩
  · intro p hp
    simp only [AState.join, joinLocals, List.mem_filterMap] at hp
    rcases hp with ⟨⟨idx, lo1, hi1⟩, hmem, hres⟩
    cases hfind : b.locals.find? (fun q => q.1 == idx) with
    | none => simp [hfind] at hres
    | some q =>
      simp only [hfind, Option.some.injEq] at hres
      subst hres
      have hb := h.1 (idx, lo1, hi1) hmem
      exact ⟨Nat.le_trans (Nat.min_le_left _ _) hb.1, Nat.le_trans hb.2 (Nat.le_max_left _ _)⟩
  · cases ha : a.stack with
    | none => simp [AState.join, joinStack, ha]
    | some s1 =>
      cases hb : b.stack with
      | none => simp [AState.join, joinStack, ha, hb]
      | some s2 =>
        simp only [AState.join, joinStack, ha, hb]
        cases hlen : (s1.length == s2.length) with
        | true =>
          simp only [ite_true]
          have h2 := h.2; rw [ha] at h2
          exact forall2_zipWith_join_left (eq_of_beq hlen) h2
        | false =>
          simp only [Bool.false_eq_true, ite_false]

theorem AState.sat_join_right {a b : AState} {st : State} (h : b.sat st) :
    (AState.join a b).sat st := by
  refine ⟨?_, ?_⟩
  · intro p hp
    simp only [AState.join, joinLocals, List.mem_filterMap] at hp
    rcases hp with ⟨⟨idx, lo1, hi1⟩, _, hres⟩
    cases hfind : b.locals.find? (fun q => q.1 == idx) with
    | none => simp [hfind] at hres
    | some q =>
      simp only [hfind, Option.some.injEq] at hres
      subst hres
      have ⟨hmem, hq⟩ := find?_mem_and_pred hfind
      have hidx : q.1 = idx := eq_of_beq hq
      have hb := h.1 q hmem
      rw [hidx] at hb
      exact ⟨Nat.le_trans (Nat.min_le_right _ _) hb.1, Nat.le_trans hb.2 (Nat.le_max_right _ _)⟩
  · cases ha : a.stack with
    | none => simp [AState.join, joinStack, ha]
    | some s1 =>
      cases hb : b.stack with
      | none => simp [AState.join, joinStack, ha, hb]
      | some s2 =>
        simp only [AState.join, joinStack, ha, hb]
        cases hlen : (s1.length == s2.length) with
        | true =>
          simp only [ite_true]
          have h2 := h.2; rw [hb] at h2
          exact forall2_zipWith_join_right (eq_of_beq hlen) h2
        | false =>
          simp only [Bool.false_eq_true, ite_false]

theorem joinOpt_sat_left {o1 o2 : Option AState} {a : AState} {st : State}
    (ho1 : o1 = some a) (h : a.sat st) :
    ∃ c, joinOpt o1 o2 = some c ∧ c.sat st := by
  subst ho1
  cases o2 with
  | none => exact ⟨a, rfl, h⟩
  | some b => exact ⟨AState.join a b, rfl, AState.sat_join_left h⟩

theorem joinOpt_sat_right {o1 o2 : Option AState} {b : AState} {st : State}
    (ho2 : o2 = some b) (h : b.sat st) :
    ∃ c, joinOpt o1 o2 = some c ∧ c.sat st := by
  subst ho2
  cases o1 with
  | none => exact ⟨b, rfl, h⟩
  | some a => exact ⟨AState.join a b, rfl, AState.sat_join_right h⟩

-- =============================================================================
-- 3. Arithmetic & Bitwise Transfer Functions + Soundness Lemmas
-- =============================================================================

def aAdd (a b : AVal) : AVal :=
  if a.bounds.2 + b.bounds.2 ≤ maxU32 then .range (a.bounds.1 + b.bounds.1) (a.bounds.2 + b.bounds.2) else .any

def aSub (a b : AVal) : AVal :=
  if b.bounds.2 ≤ a.bounds.1 then .range (a.bounds.1 - b.bounds.2) (a.bounds.2 - b.bounds.1) else .any

def aMul (a b : AVal) : AVal :=
  if a.bounds.2 * b.bounds.2 ≤ maxU32 then .range (a.bounds.1 * b.bounds.1) (a.bounds.2 * b.bounds.2) else .any

def aAnd (a b : AVal) : AVal :=
  .range 0 (min a.bounds.2 b.bounds.2)

def aShl (a b : AVal) : AVal :=
  if b.bounds.1 == b.bounds.2 then
    if a.bounds.2 * 2 ^ (b.bounds.1 % 32) ≤ maxU32 then
      .range (a.bounds.1 * 2 ^ (b.bounds.1 % 32)) (a.bounds.2 * 2 ^ (b.bounds.1 % 32))
    else .any
  else .any

def aShrU (a b : AVal) : AVal :=
  if b.bounds.1 == b.bounds.2 then
    .range (a.bounds.1 / 2 ^ (b.bounds.1 % 32)) (a.bounds.2 / 2 ^ (b.bounds.1 % 32))
  else .range 0 a.bounds.2

def aCmpGeU (a b : AVal) : AVal :=
  match a, b with
  | .localRef idx _ _, .range lo hi => if lo == hi then .cmpGeU idx lo else .range 0 1
  | _, _ => .range 0 1

def aCmpGtU (a b : AVal) : AVal :=
  match a, b with
  | .localRef idx _ _, .range lo hi => if lo == hi then .cmpGtU idx lo else .range 0 1
  | _, _ => .range 0 1

def aCmpLtU (a b : AVal) : AVal :=
  match a, b with
  | .localRef idx _ _, .range lo hi => if lo == hi then .cmpLtU idx lo else .range 0 1
  | _, _ => .range 0 1

def aCmpLeU (a b : AVal) : AVal :=
  match a, b with
  | .localRef idx _ _, .range lo hi => if lo == hi then .cmpLeU idx lo else .range 0 1
  | _, _ => .range 0 1

def refineTrue (as : AState) : AVal → AState
  | .cmpGeU idx k => as.refineLocal idx k maxU32
  | .cmpGtU idx k => as.refineLocal idx (k + 1) maxU32
  | .cmpLtU idx k => if k > 0 then as.refineLocal idx 0 (k - 1) else as
  | .cmpLeU idx k => as.refineLocal idx 0 k
  | _ => as

def refineFalse (as : AState) : AVal → AState
  | .cmpGeU idx k => if k > 0 then as.refineLocal idx 0 (k - 1) else as
  | .cmpGtU idx k => as.refineLocal idx 0 k
  | .cmpLtU idx k => as.refineLocal idx k maxU32
  | .cmpLeU idx k => as.refineLocal idx (k + 1) maxU32
  | _ => as

theorem boolToU32_sat_01 (locals : Nat → UInt32) (b : Bool) :
    AVal.sat locals (.range 0 1) (boolToU32 b) := by
  cases b <;> simp [boolToU32, AVal.sat]

theorem aAdd_sound {locals : Nat → UInt32} {a b : AVal} {va vb : UInt32}
    (ha : AVal.sat locals a va) (hb : AVal.sat locals b vb) :
    AVal.sat locals (aAdd a b) (va + vb) := by
  unfold aAdd
  split
  · rename_i hno
    have h1 := AVal.sat_bounds ha
    have h2 := AVal.sat_bounds hb
    simp only [AVal.sat, UInt32.toNat_add, maxU32] at hno ⊢
    have hlt : va.toNat + vb.toNat < 2 ^ 32 := by omega
    rw [Nat.mod_eq_of_lt hlt]
    omega
  · exact AVal.sat_any _ _

theorem aSub_sound {locals : Nat → UInt32} {a b : AVal} {va vb : UInt32}
    (ha : AVal.sat locals a va) (hb : AVal.sat locals b vb) :
    AVal.sat locals (aSub a b) (va - vb) := by
  unfold aSub
  split
  · rename_i hle
    have h1 := AVal.sat_bounds ha
    have h2 := AVal.sat_bounds hb
    have hba : vb.toNat ≤ va.toNat := by omega
    have hsub : (va - vb).toNat = va.toNat - vb.toNat := by
      rw [UInt32.toNat_sub_of_le va vb (UInt32.le_iff_toNat_le.mpr hba)]
    simp only [AVal.sat, hsub]
    omega
  · exact AVal.sat_any _ _

theorem aMul_sound {locals : Nat → UInt32} {a b : AVal} {va vb : UInt32}
    (ha : AVal.sat locals a va) (hb : AVal.sat locals b vb) :
    AVal.sat locals (aMul a b) (va * vb) := by
  unfold aMul
  split
  · rename_i hno
    have h1 := AVal.sat_bounds ha
    have h2 := AVal.sat_bounds hb
    have hprod_le : va.toNat * vb.toNat ≤ a.bounds.2 * b.bounds.2 :=
      Nat.mul_le_mul h1.2 h2.2
    have hprod_ge : a.bounds.1 * b.bounds.1 ≤ va.toNat * vb.toNat :=
      Nat.mul_le_mul h1.1 h2.1
    simp only [AVal.sat, UInt32.toNat_mul, maxU32] at hno ⊢
    have hlt : va.toNat * vb.toNat < 2 ^ 32 := by omega
    rw [Nat.mod_eq_of_lt hlt]
    exact ⟨hprod_ge, hprod_le⟩
  · exact AVal.sat_any _ _

theorem aAnd_sound {locals : Nat → UInt32} {a b : AVal} {va vb : UInt32}
    (ha : AVal.sat locals a va) (hb : AVal.sat locals b vb) :
    AVal.sat locals (aAnd a b) (va &&& vb) := by
  have h1 := AVal.sat_bounds ha
  have h2 := AVal.sat_bounds hb
  simp only [aAnd, AVal.sat, UInt32.toNat_and]
  have hl : va.toNat &&& vb.toNat ≤ va.toNat := Nat.and_le_left
  have hr : va.toNat &&& vb.toNat ≤ vb.toNat := Nat.and_le_right
  omega

private theorem mod32_of_and31 (vb : UInt32) : (vb &&& 31).toNat = vb.toNat % 32 := by
  rw [UInt32.toNat_and]
  have h31 : (31 : UInt32).toNat = 2 ^ 5 - 1 := by decide
  rw [h31, Nat.and_two_pow_sub_one_eq_mod]

theorem aShl_sound {locals : Nat → UInt32} {a b : AVal} {va vb : UInt32}
    (ha : AVal.sat locals a va) (hb : AVal.sat locals b vb) :
    AVal.sat locals (aShl a b) (va <<< (vb &&& 31)) := by
  unfold aShl
  split
  · rename_i heq
    have h1 := AVal.sat_bounds ha
    have h2 := AVal.sat_bounds hb
    have hbeq : b.bounds.1 = b.bounds.2 := eq_of_beq heq
    have hvb : vb.toNat = b.bounds.1 := by omega
    split
    · rename_i hno
      have hs : (vb &&& 31).toNat = b.bounds.1 % 32 := by
        rw [mod32_of_and31, hvb]
      have hshl : (va <<< (vb &&& 31)).toNat = (va.toNat * 2 ^ (b.bounds.1 % 32)) % 2 ^ 32 := by
        rw [UInt32.toNat_shiftLeft, hs, Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.shiftLeft_eq]
      have hge : a.bounds.1 * 2 ^ (b.bounds.1 % 32) ≤ va.toNat * 2 ^ (b.bounds.1 % 32) :=
        Nat.mul_le_mul_right _ h1.1
      have hle : va.toNat * 2 ^ (b.bounds.1 % 32) ≤ a.bounds.2 * 2 ^ (b.bounds.1 % 32) :=
        Nat.mul_le_mul_right _ h1.2
      simp only [AVal.sat, hshl]
      have hlt : va.toNat * 2 ^ (b.bounds.1 % 32) < 2 ^ 32 := by
        simp only [maxU32] at hno; omega
      rw [Nat.mod_eq_of_lt hlt]
      exact ⟨hge, hle⟩
    · exact AVal.sat_any _ _
  · exact AVal.sat_any _ _

theorem aShrU_sound {locals : Nat → UInt32} {a b : AVal} {va vb : UInt32}
    (ha : AVal.sat locals a va) (hb : AVal.sat locals b vb) :
    AVal.sat locals (aShrU a b) (va >>> (vb &&& 31)) := by
  have h1 := AVal.sat_bounds ha
  have h2 := AVal.sat_bounds hb
  have hshr : (va >>> (vb &&& 31)).toNat = va.toNat / 2 ^ (vb.toNat % 32) := by
    rw [UInt32.toNat_shiftRight, mod32_of_and31, Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega)), Nat.shiftRight_eq_div_pow]
  unfold aShrU
  split
  · rename_i heq
    have hbeq : b.bounds.1 = b.bounds.2 := eq_of_beq heq
    have hvb : vb.toNat = b.bounds.1 := by omega
    simp only [AVal.sat, hshr, hvb]
    exact ⟨Nat.div_le_div_right h1.1, Nat.div_le_div_right h1.2⟩
  · simp only [AVal.sat, hshr]
    exact ⟨Nat.zero_le _, Nat.le_trans (Nat.div_le_self _ _) h1.2⟩

theorem aCmpGeU_sound {locals : Nat → UInt32} {a b : AVal} {va vb : UInt32}
    (ha : AVal.sat locals a va) (hb : AVal.sat locals b vb) :
    AVal.sat locals (aCmpGeU a b) (boolToU32 (decide (vb ≤ va))) := by
  cases a <;> cases b <;> try exact boolToU32_sat_01 _ _
  rename_i idx _ _ lo hi
  simp only [aCmpGeU]
  split
  · rename_i heq
    have hlo : lo = hi := eq_of_beq heq
    simp only [AVal.sat] at ha hb ⊢
    have hva : va = locals idx := ha.1
    have hvb : vb.toNat = lo := by omega
    by_cases hcmp : vb ≤ va
    · have hnat : lo ≤ (locals idx).toNat := by
        rw [← hva, ← hvb]; exact UInt32.le_iff_toNat_le.mp hcmp
      simp [hcmp, hnat, boolToU32]
    · have hnat : ¬(lo ≤ (locals idx).toNat) := by
        rw [← hva, ← hvb]; intro h; exact hcmp (UInt32.le_iff_toNat_le.mpr h)
      simp [hcmp, hnat, boolToU32]
  · exact boolToU32_sat_01 _ _

theorem aCmpGtU_sound {locals : Nat → UInt32} {a b : AVal} {va vb : UInt32}
    (ha : AVal.sat locals a va) (hb : AVal.sat locals b vb) :
    AVal.sat locals (aCmpGtU a b) (boolToU32 (decide (vb < va))) := by
  cases a <;> cases b <;> try exact boolToU32_sat_01 _ _
  rename_i idx _ _ lo hi
  simp only [aCmpGtU]
  split
  · rename_i heq
    have hlo : lo = hi := eq_of_beq heq
    simp only [AVal.sat] at ha hb ⊢
    have hva : va = locals idx := ha.1
    have hvb : vb.toNat = lo := by omega
    by_cases hcmp : vb < va
    · have hnat : lo < (locals idx).toNat := by
        rw [← hva, ← hvb]; exact UInt32.lt_iff_toNat_lt.mp hcmp
      simp [hcmp, hnat, boolToU32]
    · have hnat : ¬(lo < (locals idx).toNat) := by
        rw [← hva, ← hvb]; intro h; exact hcmp (UInt32.lt_iff_toNat_lt.mpr h)
      simp [hcmp, hnat, boolToU32]
  · exact boolToU32_sat_01 _ _

theorem aCmpLtU_sound {locals : Nat → UInt32} {a b : AVal} {va vb : UInt32}
    (ha : AVal.sat locals a va) (hb : AVal.sat locals b vb) :
    AVal.sat locals (aCmpLtU a b) (boolToU32 (decide (va < vb))) := by
  cases a <;> cases b <;> try exact boolToU32_sat_01 _ _
  rename_i idx _ _ lo hi
  simp only [aCmpLtU]
  split
  · rename_i heq
    have hlo : lo = hi := eq_of_beq heq
    simp only [AVal.sat] at ha hb ⊢
    have hva : va = locals idx := ha.1
    have hvb : vb.toNat = lo := by omega
    by_cases hcmp : va < vb
    · have hnat : (locals idx).toNat < lo := by
        rw [← hva, ← hvb]; exact UInt32.lt_iff_toNat_lt.mp hcmp
      simp [hcmp, hnat, boolToU32]
    · have hnat : ¬((locals idx).toNat < lo) := by
        rw [← hva, ← hvb]; intro h; exact hcmp (UInt32.lt_iff_toNat_lt.mpr h)
      simp [hcmp, hnat, boolToU32]
  · exact boolToU32_sat_01 _ _

theorem aCmpLeU_sound {locals : Nat → UInt32} {a b : AVal} {va vb : UInt32}
    (ha : AVal.sat locals a va) (hb : AVal.sat locals b vb) :
    AVal.sat locals (aCmpLeU a b) (boolToU32 (decide (va ≤ vb))) := by
  cases a <;> cases b <;> try exact boolToU32_sat_01 _ _
  rename_i idx _ _ lo hi
  simp only [aCmpLeU]
  split
  · rename_i heq
    have hlo : lo = hi := eq_of_beq heq
    simp only [AVal.sat] at ha hb ⊢
    have hva : va = locals idx := ha.1
    have hvb : vb.toNat = lo := by omega
    by_cases hcmp : va ≤ vb
    · have hnat : (locals idx).toNat ≤ lo := by
        rw [← hva, ← hvb]; exact UInt32.le_iff_toNat_le.mp hcmp
      simp [hcmp, hnat, boolToU32]
    · have hnat : ¬((locals idx).toNat ≤ lo) := by
        rw [← hva, ← hvb]; intro h; exact hcmp (UInt32.le_iff_toNat_le.mpr h)
      simp [hcmp, hnat, boolToU32]
  · exact boolToU32_sat_01 _ _

theorem refineTrue_sound {as : AState} {st : State} {av : AVal} {c : UInt32}
    (has : as.sat st) (hc : AVal.sat st.locals av c) (hnz : (c != 0) = true) :
    (refineTrue as av).sat st := by
  cases av with
  | range _ _ | localRef _ _ _ => exact has
  | cmpGeU idx k =>
    simp only [AVal.sat] at hc
    have hk : k ≤ (st.locals idx).toNat := of_decide_eq_true (hc.2.symm.trans hnz)
    have hlt := (st.locals idx).toNat_lt
    exact AState.sat_refineLocal has hk (by simp only [maxU32]; omega)
  | cmpGtU idx k =>
    simp only [AVal.sat] at hc
    have hk : k < (st.locals idx).toNat := of_decide_eq_true (hc.2.symm.trans hnz)
    have hlt := (st.locals idx).toNat_lt
    exact AState.sat_refineLocal has (by omega) (by simp only [maxU32]; omega)
  | cmpLtU idx k =>
    simp only [AVal.sat] at hc
    have hk : (st.locals idx).toNat < k := of_decide_eq_true (hc.2.symm.trans hnz)
    simp only [refineTrue]
    split
    · exact AState.sat_refineLocal has (Nat.zero_le _) (by omega)
    · exact has
  | cmpLeU idx k =>
    simp only [AVal.sat] at hc
    have hk : (st.locals idx).toNat ≤ k := of_decide_eq_true (hc.2.symm.trans hnz)
    exact AState.sat_refineLocal has (Nat.zero_le _) hk

theorem refineFalse_sound {as : AState} {st : State} {av : AVal} {c : UInt32}
    (has : as.sat st) (hc : AVal.sat st.locals av c) (hz : (c != 0) = false) :
    (refineFalse as av).sat st := by
  cases av with
  | range _ _ | localRef _ _ _ => exact has
  | cmpGeU idx k =>
    simp only [AVal.sat] at hc
    have hk : ¬(k ≤ (st.locals idx).toNat) := of_decide_eq_false (hc.2.symm.trans hz)
    simp only [refineFalse]
    split
    · exact AState.sat_refineLocal has (Nat.zero_le _) (by omega)
    · exact has
  | cmpGtU idx k =>
    simp only [AVal.sat] at hc
    have hk : ¬(k < (st.locals idx).toNat) := of_decide_eq_false (hc.2.symm.trans hz)
    exact AState.sat_refineLocal has (Nat.zero_le _) (by omega)
  | cmpLtU idx k =>
    simp only [AVal.sat] at hc
    have hk : ¬((st.locals idx).toNat < k) := of_decide_eq_false (hc.2.symm.trans hz)
    have hlt := (st.locals idx).toNat_lt
    exact AState.sat_refineLocal has (by omega) (by simp only [maxU32]; omega)
  | cmpLeU idx k =>
    simp only [AVal.sat] at hc
    have hk : ¬((st.locals idx).toNat ≤ k) := of_decide_eq_false (hc.2.symm.trans hz)
    have hlt := (st.locals idx).toNat_lt
    exact AState.sat_refineLocal has (by omega) (by simp only [maxU32]; omega)

-- =============================================================================
-- 4. Store Safety Checks + Soundness Lemmas
-- =============================================================================

def wordRangeDisjointB (forbidden : List UInt32) (base : AVal) (offset : UInt32) : Bool :=
  if base.bounds.1 + offset.toNat ≥ 2 ^ 32 then true
  else
    forbidden.all (fun c =>
      decide (min (base.bounds.2 + offset.toNat) maxU32 + 4 ≤ c.toNat) ||
      decide (c.toNat + 4 ≤ base.bounds.1 + offset.toNat))

def byteRangeDisjointB (forbidden : List UInt32) (base : AVal) (offset : UInt32) : Bool :=
  if base.bounds.1 + offset.toNat ≥ 2 ^ 32 then true
  else
    forbidden.all (fun c =>
      decide (min (base.bounds.2 + offset.toNat) maxU32 + 1 ≤ c.toNat) ||
      decide (c.toNat + 4 ≤ base.bounds.1 + offset.toNat))

def copyRangeDisjointB (forbidden : List UInt32) (dst len : AVal) : Bool :=
  forbidden.all (fun c =>
    decide (dst.bounds.2 + len.bounds.2 ≤ c.toNat) ||
    decide (c.toNat + 4 ≤ dst.bounds.1))

def lookupGlobalBound (gb : List (Nat × Nat × Nat)) (idx : Nat) : Option (Nat × Nat) :=
  match gb.find? (fun p => p.1 == idx) with
  | some (_, lo, hi) => some (lo, hi)
  | none => none

private theorem effectiveAddr_toNat {base offset ea : UInt32}
    (h : effectiveAddr base offset = some ea) :
    ea.toNat = offset.toNat + base.toNat ∧ offset.toNat + base.toNat < 2 ^ 32 := by
  unfold effectiveAddr at h
  split at h
  · rename_i hlt
    simp only [Option.some.injEq] at h
    subst h
    rw [UInt32.toNat_add, Nat.mod_eq_of_lt hlt]
    exact ⟨rfl, hlt⟩
  · cases h

theorem wordRangeDisjointB_sound {locals : Nat → UInt32} {forbidden : List UInt32}
    {base : AVal} {vbase offset ea : UInt32}
    (hb : AVal.sat locals base vbase)
    (hea : effectiveAddr vbase offset = some ea)
    (hchk : wordRangeDisjointB forbidden base offset = true) :
    wordDisjoint forbidden ea := by
  have ⟨heaNat, heaLt⟩ := effectiveAddr_toNat hea
  have hbd := AVal.sat_bounds hb
  unfold wordRangeDisjointB at hchk
  split at hchk
  · omega
  · intro c hc
    have hall := List.all_eq_true.mp hchk c hc
    simp only [Bool.or_eq_true, decide_eq_true_eq, maxU32] at hall
    rw [heaNat]
    rcases hall with h1 | h2
    · left
      have hmin : offset.toNat + vbase.toNat ≤ min (base.bounds.2 + offset.toNat) 4294967295 :=
        Nat.le_min.mpr ⟨by omega, by omega⟩
      exact Nat.le_trans (Nat.add_le_add_right hmin 4) (of_decide_eq_true h1)
    · right; omega

theorem byteRangeDisjointB_sound {locals : Nat → UInt32} {forbidden : List UInt32}
    {base : AVal} {vbase offset ea : UInt32}
    (hb : AVal.sat locals base vbase)
    (hea : effectiveAddr vbase offset = some ea)
    (hchk : byteRangeDisjointB forbidden base offset = true) :
    rangeDisjoint forbidden ea.toNat 1 := by
  have ⟨heaNat, heaLt⟩ := effectiveAddr_toNat hea
  have hbd := AVal.sat_bounds hb
  unfold byteRangeDisjointB at hchk
  split at hchk
  · omega
  · intro c hc
    have hall := List.all_eq_true.mp hchk c hc
    simp only [Bool.or_eq_true, decide_eq_true_eq, maxU32] at hall
    rw [heaNat]
    rcases hall with h1 | h2
    · left
      have hmin : offset.toNat + vbase.toNat ≤ min (base.bounds.2 + offset.toNat) 4294967295 :=
        Nat.le_min.mpr ⟨by omega, by omega⟩
      exact Nat.le_trans (Nat.add_le_add_right hmin 1) (of_decide_eq_true h1)
    · right; omega

theorem copyRangeDisjointB_sound {locals : Nat → UInt32} {forbidden : List UInt32}
    {dst len : AVal} {vdst vlen : UInt32}
    (hd : AVal.sat locals dst vdst) (hl : AVal.sat locals len vlen)
    (hchk : copyRangeDisjointB forbidden dst len = true) :
    rangeDisjoint forbidden vdst.toNat vlen.toNat := by
  have hbd := AVal.sat_bounds hd
  have hbl := AVal.sat_bounds hl
  intro c hc
  have hall := List.all_eq_true.mp hchk c hc
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hall
  omega

theorem store32_memSafe {forbidden : List UInt32} {m m' : Mem} {ea val : UInt32}
    (hdisj : wordDisjoint forbidden ea) (hs : m.store32 ea val = some m') :
    MemSafeTransition forbidden m m' := by
  unfold Mem.store32 at hs
  split at hs
  · simp only [Option.some.injEq] at hs
    subst hs
    refine ⟨?_, fun _ h => Or.inl h, ?_⟩
    · intro a ha
      simp only [List.mem_cons] at ha
      rcases ha with rfl | hmem
      · exact Or.inr hdisj
      · exact Or.inl hmem
    · intro c hc
      have hne : (c == ea) = false := by
        have hd := hdisj c hc
        cases hceq : (c == ea)
        · rfl
        · have : c = ea := eq_of_beq hceq
          subst this; omega
      simp only [hne, Bool.false_eq_true, ite_false]
  · cases hs

theorem store8_memSafe {forbidden : List UInt32} {m m' : Mem} {ea val : UInt32}
    (hdisj : rangeDisjoint forbidden ea.toNat 1) (hs : m.store8 ea val = some m') :
    MemSafeTransition forbidden m m' := by
  unfold Mem.store8 at hs
  split at hs
  · simp only [Option.some.injEq] at hs
    subst hs
    refine ⟨fun _ h => Or.inl h, ?_, fun _ _ => rfl⟩
    intro r hr
    simp only [List.mem_cons] at hr
    rcases hr with rfl | hmem
    · exact Or.inr hdisj
    · exact Or.inl hmem
  · cases hs

theorem copyBytes_memSafe {forbidden : List UInt32} {m m' : Mem} {dst src len : UInt32}
    (hdisj : rangeDisjoint forbidden dst.toNat len.toNat)
    (hs : m.copyBytes dst src len = some m') :
    MemSafeTransition forbidden m m' := by
  unfold Mem.copyBytes at hs
  split at hs
  · simp only [Option.some.injEq] at hs
    subst hs
    refine ⟨fun _ h => Or.inl h, ?_, fun _ _ => rfl⟩
    intro r hr
    simp only [List.mem_cons] at hr
    rcases hr with rfl | hmem
    · exact Or.inr hdisj
    · exact Or.inl hmem
  · cases hs

theorem fillBytes_memSafe {forbidden : List UInt32} {m m' : Mem} {dst val len : UInt32}
    (hdisj : rangeDisjoint forbidden dst.toNat len.toNat)
    (hs : m.fillBytes dst val len = some m') :
    MemSafeTransition forbidden m m' := by
  unfold Mem.fillBytes at hs
  split at hs
  · simp only [Option.some.injEq] at hs
    subst hs
    refine ⟨fun _ h => Or.inl h, ?_, fun _ _ => rfl⟩
    intro r hr
    simp only [List.mem_cons] at hr
    rcases hr with rfl | hmem
    · exact Or.inr hdisj
    · exact Or.inl hmem
  · cases hs

-- =============================================================================
-- 5. Syntactic Written-Locals Collector + Preservation Lemma
-- =============================================================================

mutual
  def writtenLocalsInstr : Instr → List Nat
    | .localSet idx | .localTee idx => [idx]
    | .block _ body | .loop _ body => writtenLocalsInstrs body
    | .ifElse _ t e => writtenLocalsInstrs t ++ writtenLocalsInstrs e
    | _ => []

  def writtenLocalsInstrs : List Instr → List Nat
    | [] => []
    | i :: is => writtenLocalsInstr i ++ writtenLocalsInstrs is
end

theorem eval_preserves_unwritten (env : ModuleEnv) (idx : Nat) :
    ∀ fuel,
      (∀ i st ctrl st', !((writtenLocalsInstr i).contains idx) →
        evalInstr env fuel i st = .ok ctrl st' → st'.locals idx = st.locals idx) ∧
      (∀ is st ctrl st', !((writtenLocalsInstrs is).contains idx) →
        evalInstrs env fuel is st = .ok ctrl st' → st'.locals idx = st.locals idx) := by
  intro fuel
  induction fuel with
  | zero =>
    constructor
    · intro _ _ _ _ _ h; simp [evalInstr] at h
    · intro _ _ _ _ _ h; simp [evalInstrs] at h
  | succ fuel ih =>
    have hInstr : ∀ i st ctrl st', !((writtenLocalsInstr i).contains idx) →
        evalInstr env (fuel + 1) i st = .ok ctrl st' → st'.locals idx = st.locals idx := by
      intro i st ctrl st' hnot hev
      cases i with
      | nop | unreachable | ret | br _ | localGet _ | globalGet _ | i32Const _ =>
        simp only [evalInstr] at hev
        first | (cases hev; rfl) | cases hev
      | drop | brIf _ | globalSet _ | i32Load _ _ | i32Load8U _ _
      | i32Store _ _ | i32Store8 _ _ | memoryCopy | i32Eqz | i32Eq | i32Ne
      | i32LtS | i32LtU | i32GtS | i32GtU | i32LeS | i32LeU | i32GeS | i32GeU
      | i32Add | i32Sub | i32Mul | i32And
      | i32Or | i32Xor | i32Shl | i32ShrS | i32ShrU | select =>
        simp only [evalInstr] at hev
        repeat (first | (cases hev; rfl) | cases hev | split at hev)
      | localSet lidx | localTee lidx =>
        simp only [writtenLocalsInstr, List.contains_cons, List.contains_nil, Bool.or_false,
          Bool.not_eq_true'] at hnot
        simp only [evalInstr] at hev
        cases hstk : st.stack with
        | nil => simp [hstk] at hev
        | cons v rest =>
          simp only [hstk, EvalResult.ok.injEq] at hev
          rcases hev with ⟨_, rfl⟩
          have hne : (idx == lidx) = false := by
            cases h : (idx == lidx)
            · rfl
            · have : idx = lidx := eq_of_beq h
              subst this; simp at hnot
          simp [setAt, hne]
      | block _ body =>
        simp only [writtenLocalsInstr] at hnot
        simp only [evalInstr] at hev
        cases hbody : evalInstrs env fuel body st with
        | trap _ => simp [hbody] at hev
        | ok c s =>
          cases c with
          | normal => simp only [hbody, EvalResult.ok.injEq] at hev; rcases hev with ⟨_, rfl⟩; exact ih.2 body st .normal s hnot hbody
          | ret => simp only [hbody, EvalResult.ok.injEq] at hev; rcases hev with ⟨_, rfl⟩; exact ih.2 body st .ret s hnot hbody
          | br d =>
            cases d <;> (simp only [hbody, EvalResult.ok.injEq] at hev; rcases hev with ⟨_, rfl⟩; exact ih.2 body st _ s hnot hbody)
      | loop bt body =>
        simp only [writtenLocalsInstr] at hnot
        simp only [evalInstr] at hev
        cases hbody : evalInstrs env fuel body st with
        | trap _ => simp [hbody] at hev
        | ok c s =>
          cases c with
          | normal => simp only [hbody, EvalResult.ok.injEq] at hev; rcases hev with ⟨_, rfl⟩; exact ih.2 body st .normal s hnot hbody
          | ret => simp only [hbody, EvalResult.ok.injEq] at hev; rcases hev with ⟨_, rfl⟩; exact ih.2 body st .ret s hnot hbody
          | br d =>
            cases d with
            | zero =>
              simp only [hbody] at hev
              have h1 := ih.2 body st (.br 0) s hnot hbody
              have h2 := ih.1 (.loop bt body) s ctrl st' hnot hev
              rw [h2, h1]
            | succ d' =>
              simp only [hbody, EvalResult.ok.injEq] at hev
              rcases hev with ⟨_, rfl⟩
              exact ih.2 body st (.br (d' + 1)) s hnot hbody
      | ifElse _ t e =>
        simp only [writtenLocalsInstr, List.contains_append, Bool.not_or, Bool.and_eq_true] at hnot
        simp only [evalInstr] at hev
        cases hstk : st.stack with
        | nil => simp [hstk] at hev
        | cons c rest =>
          simp only [hstk] at hev
          cases hcz : (c != 0) with
          | true =>
            simp only [hcz, ite_true] at hev
            cases hbody : evalInstrs env fuel t { st with stack := rest } with
            | trap _ => simp [hbody] at hev
            | ok ctr s =>
              cases ctr with
              | normal =>
                simp only [hbody, EvalResult.ok.injEq] at hev; rcases hev with ⟨_, rfl⟩
                exact ih.2 t { st with stack := rest } .normal s hnot.1 hbody
              | ret =>
                simp only [hbody, EvalResult.ok.injEq] at hev; rcases hev with ⟨_, rfl⟩
                exact ih.2 t { st with stack := rest } .ret s hnot.1 hbody
              | br d =>
                cases d with
                | zero =>
                  simp only [hbody, EvalResult.ok.injEq] at hev; rcases hev with ⟨_, rfl⟩
                  exact ih.2 t { st with stack := rest } (.br 0) s hnot.1 hbody
                | succ d' =>
                  simp only [hbody, EvalResult.ok.injEq] at hev; rcases hev with ⟨_, rfl⟩
                  exact ih.2 t { st with stack := rest } (.br (d' + 1)) s hnot.1 hbody
          | false =>
            simp only [hcz, Bool.false_eq_true, ite_false] at hev
            cases hbody : evalInstrs env fuel e { st with stack := rest } with
            | trap _ => simp [hbody] at hev
            | ok ctr s =>
              cases ctr with
              | normal =>
                simp only [hbody, EvalResult.ok.injEq] at hev; rcases hev with ⟨_, rfl⟩
                exact ih.2 e { st with stack := rest } .normal s hnot.2 hbody
              | ret =>
                simp only [hbody, EvalResult.ok.injEq] at hev; rcases hev with ⟨_, rfl⟩
                exact ih.2 e { st with stack := rest } .ret s hnot.2 hbody
              | br d =>
                cases d with
                | zero =>
                  simp only [hbody, EvalResult.ok.injEq] at hev; rcases hev with ⟨_, rfl⟩
                  exact ih.2 e { st with stack := rest } (.br 0) s hnot.2 hbody
                | succ d' =>
                  simp only [hbody, EvalResult.ok.injEq] at hev; rcases hev with ⟨_, rfl⟩
                  exact ih.2 e { st with stack := rest } (.br (d' + 1)) s hnot.2 hbody
      | call funcIdx =>
        simp only [evalInstr] at hev
        repeat (first | (cases hev; rfl) | cases hev | split at hev)
    refine ⟨hInstr, ?_⟩
    intro is st ctrl st' hnot hev
    cases is with
    | nil =>
      simp only [evalInstrs, EvalResult.ok.injEq] at hev
      rcases hev with ⟨_, rfl⟩; rfl
    | cons i is =>
      simp only [writtenLocalsInstrs, List.contains_append, Bool.not_or, Bool.and_eq_true] at hnot
      simp only [evalInstrs] at hev
      cases h1 : evalInstr env fuel i st with
      | trap _ => simp [h1] at hev
      | ok c1 s1 =>
        cases c1 with
        | normal =>
          simp only [h1] at hev
          have hi := ih.1 i st .normal s1 hnot.1 h1
          have his := ih.2 is s1 ctrl st' hnot.2 hev
          rw [his, hi]
        | br d =>
          simp only [h1, EvalResult.ok.injEq] at hev
          rcases hev with ⟨_, rfl⟩
          exact ih.1 i st (.br d) s1 hnot.1 h1
        | ret =>
          simp only [h1, EvalResult.ok.injEq] at hev
          rcases hev with ⟨_, rfl⟩
          exact ih.1 i st .ret s1 hnot.1 h1

-- =============================================================================
-- 6. Abstract Interpreter (`checkInstr` / `checkInstrs`)
-- =============================================================================

/-- Abstract outcome of checking an instruction or sequence:
    - `norm`: `some as'` if `.normal` exit is reachable, `none` if unreachable
    - `brMask`: bitmask where bit `d` is 1 if `.br d` may be raised -/
structure AOutcome where
  norm   : Option AState
  brMask : Nat
  deriving Repr, DecidableEq

/-- Concretization of `AOutcome`. -/
def OutcomeSat (out : AOutcome) (ctrl : Control) (st' : State) : Prop :=
  match ctrl with
  | .normal => ∃ as', out.norm = some as' ∧ as'.sat st'
  | .br d   => (out.brMask >>> d) &&& 1 = 1
  | .ret    => True

mutual
  def checkInstr (forbidden : List UInt32) (gb : List (Nat × Nat × Nat))
      (env : ModuleEnv) (safePred : Nat → Bool) :
      Instr → AState → Option AOutcome
    | .nop, as => some ⟨some as, 0⟩
    | .unreachable, _ => some ⟨none, 0⟩
    | .ret, _ => some ⟨none, 0⟩
    | .br d, _ => some ⟨none, 1 <<< d⟩
    | .brIf d, as =>
      let (_, as') := as.pop
      some ⟨some as', 1 <<< d⟩
    | .drop, as =>
      let (_, as') := as.pop
      some ⟨some as', 0⟩
    | .select, as =>
      let (_, as1) := as.pop
      let (v2, as2) := as1.pop
      let (v1, as3) := as2.pop
      some ⟨some (as3.push (AVal.join v1 v2)), 0⟩
    | .localGet idx, as =>
      let (lo, hi) := as.getLocal idx
      some ⟨some (as.push (.localRef idx lo hi)), 0⟩
    | .localSet idx, as =>
      let (v, as1) := as.pop
      some ⟨some (as1.setLocal idx v.bounds), 0⟩
    | .localTee idx, as =>
      let (v, as1) := as.pop
      let (lo, hi) := v.bounds
      let as2 := as1.setLocal idx (lo, hi)
      some ⟨some (as2.push (.localRef idx lo hi)), 0⟩
    | .globalGet idx, as =>
      let av := match lookupGlobalBound gb idx with
        | some (lo, hi) => AVal.range lo hi
        | none => AVal.any
      some ⟨some (as.push av), 0⟩
    | .globalSet idx, as =>
      let (v, as1) := as.pop
      let (vlo, vhi) := v.bounds
      if gb.all (fun p => !(p.1 == idx) || (decide (p.2.1 ≤ vlo) && decide (vhi ≤ p.2.2))) then
        some ⟨some as1, 0⟩
      else
        none
    | .i32Const v, as =>
      some ⟨some (as.push (AVal.const v)), 0⟩
    | .i32Load _ _, as =>
      let (_, as1) := as.pop
      some ⟨some (as1.push AVal.any), 0⟩
    | .i32Load8U _ _, as =>
      let (_, as1) := as.pop
      some ⟨some (as1.push (.range 0 255)), 0⟩
    | .i32Store _ offset, as =>
      let (_, as1) := as.pop
      let (base, as2) := as1.pop
      if wordRangeDisjointB forbidden base offset then
        some ⟨some as2, 0⟩
      else
        none
    | .i32Store8 _ offset, as =>
      let (_, as1) := as.pop
      let (base, as2) := as1.pop
      if byteRangeDisjointB forbidden base offset then
        some ⟨some as2, 0⟩
      else
        none
    | .memoryCopy, as =>
      let (len, as1) := as.pop
      let (_, as2) := as1.pop
      let (dst, as3) := as2.pop
      if copyRangeDisjointB forbidden dst len then
        some ⟨some as3, 0⟩
      else
        none
    | .i32Eqz, as =>
      let (_, as1) := as.pop
      some ⟨some (as1.push (.range 0 1)), 0⟩
    | .i32Eq, as | .i32Ne, as | .i32LtS, as | .i32GtS, as | .i32LeS, as | .i32GeS, as =>
      let (_, as1) := as.pop
      let (_, as2) := as1.pop
      some ⟨some (as2.push (.range 0 1)), 0⟩
    | .i32LtU, as =>
      let (b, as1) := as.pop
      let (a, as2) := as1.pop
      some ⟨some (as2.push (aCmpLtU a b)), 0⟩
    | .i32GtU, as =>
      let (b, as1) := as.pop
      let (a, as2) := as1.pop
      some ⟨some (as2.push (aCmpGtU a b)), 0⟩
    | .i32LeU, as =>
      let (b, as1) := as.pop
      let (a, as2) := as1.pop
      some ⟨some (as2.push (aCmpLeU a b)), 0⟩
    | .i32GeU, as =>
      let (b, as1) := as.pop
      let (a, as2) := as1.pop
      some ⟨some (as2.push (aCmpGeU a b)), 0⟩
    | .i32Add, as =>
      let (b, as1) := as.pop
      let (a, as2) := as1.pop
      some ⟨some (as2.push (aAdd a b)), 0⟩
    | .i32Sub, as =>
      let (b, as1) := as.pop
      let (a, as2) := as1.pop
      some ⟨some (as2.push (aSub a b)), 0⟩
    | .i32Mul, as =>
      let (b, as1) := as.pop
      let (a, as2) := as1.pop
      some ⟨some (as2.push (aMul a b)), 0⟩
    | .i32And, as =>
      let (b, as1) := as.pop
      let (a, as2) := as1.pop
      some ⟨some (as2.push (aAnd a b)), 0⟩
    | .i32Or, as | .i32Xor, as | .i32ShrS, as =>
      let (_, as1) := as.pop
      let (_, as2) := as1.pop
      some ⟨some (as2.push AVal.any), 0⟩
    | .i32Shl, as =>
      let (b, as1) := as.pop
      let (a, as2) := as1.pop
      some ⟨some (as2.push (aShl a b)), 0⟩
    | .i32ShrU, as =>
      let (b, as1) := as.pop
      let (a, as2) := as1.pop
      some ⟨some (as2.push (aShrU a b)), 0⟩
    | .block _ body, as =>
      match checkInstrs forbidden gb env safePred body as with
      | none => none
      | some out =>
        let norm' := if (out.brMask &&& 1) != 0 then some AState.top else out.norm
        some ⟨norm', out.brMask >>> 1⟩
    | .loop _ body, as =>
      let w := writtenLocalsInstrs body
      let asLoop := as.havocLocals w
      match checkInstrs forbidden gb env safePred body asLoop with
      | none => none
      | some out =>
        some ⟨out.norm, out.brMask >>> 1⟩
    | .ifElse _ thenBody elseBody, as =>
      let (c, as1) := as.pop
      let asT := refineTrue as1 c
      let asE := refineFalse as1 c
      match checkInstrs forbidden gb env safePred thenBody asT,
            checkInstrs forbidden gb env safePred elseBody asE with
      | some outT, some outE =>
        let brAll := outT.brMask ||| outE.brMask
        let norm' := if (brAll &&& 1) != 0 then some AState.top else joinOpt outT.norm outE.norm
        some ⟨norm', brAll >>> 1⟩
      | _, _ => none
    | .call funcIdx, as =>
      if safePred funcIdx then
        match env funcIdx with
        | some spec =>
          let as1 := as.popN spec.numParams
          let as2 := as1.pushManyAny spec.numResults
          some ⟨some as2, 0⟩
        | none => none
      else
        none

  def checkInstrs (forbidden : List UInt32) (gb : List (Nat × Nat × Nat))
      (env : ModuleEnv) (safePred : Nat → Bool) :
      List Instr → AState → Option AOutcome
    | [], as => some ⟨some as, 0⟩
    | i :: is, as =>
      match checkInstr forbidden gb env safePred i as with
      | none => none
      | some out1 =>
        match out1.norm with
        | none => some out1
        | some as1 =>
          match checkInstrs forbidden gb env safePred is as1 with
          | none => none
          | some out2 => some ⟨out2.norm, out1.brMask ||| out2.brMask⟩
end

/-- Check a single function `fidx` in `env` against `forbidden`, `gb`, and `safePred`. -/
def checkFunc (forbidden : List UInt32) (gb : List (Nat × Nat × Nat))
    (env : ModuleEnv) (safePred : Nat → Bool) (fidx : Nat) : Bool :=
  match env fidx with
  | none => false
  | some spec =>
    match Decode.decodeBody spec.rawBytes with
    | none => false
    | some body =>
      let initState : AState := { locals := [], stack := some [] }
      (checkInstrs forbidden gb env safePred body.instrs initState).isSome

/-- Check an entire list of function indices `safeList` simultaneously (handles mutual recursion!). -/
def checkSafeList (forbidden : List UInt32) (gb : List (Nat × Nat × Nat))
    (env : ModuleEnv) (safeList : List Nat) : Bool :=
  let safePred := fun f => safeList.contains f
  safeList.all (checkFunc forbidden gb env safePred)

-- =============================================================================
-- 7. Bitmask Helper Lemmas for `OutcomeSat`
-- =============================================================================

private theorem bit_one_shl (d : Nat) : ((1 <<< d) >>> d) &&& 1 = 1 := by
  rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.one_mul,
      Nat.div_self (Nat.two_pow_pos d)]
  rfl

private theorem bit_or_left {a b d : Nat} (h : (a >>> d) &&& 1 = 1) :
    ((a ||| b) >>> d) &&& 1 = 1 := by
  have hta : a.testBit d = true := by
    simp only [Nat.testBit, Nat.and_comm 1, h]; rfl
  have ht : (a ||| b).testBit d = true := by
    rw [Nat.testBit_or, hta]; rfl
  simp only [Nat.testBit, Nat.and_comm 1, bne_iff_ne, ne_eq] at ht
  have hle : ((a ||| b) >>> d) &&& 1 ≤ 1 := Nat.and_le_right
  omega

private theorem bit_or_right {a b d : Nat} (h : (b >>> d) &&& 1 = 1) :
    ((a ||| b) >>> d) &&& 1 = 1 := by
  rw [Nat.or_comm]
  exact bit_or_left h

private theorem bit_shr_succ {m d : Nat} (h : (m >>> (d + 1)) &&& 1 = 1) :
    ((m >>> 1) >>> d) &&& 1 = 1 := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.add_comm 1 d]
  rw [Nat.shiftRight_eq_div_pow] at h
  exact h

private theorem bit0_ne_zero {m : Nat} (h : (m >>> 0) &&& 1 = 1) :
    ((m &&& 1) != 0) = true := by
  simp only [Nat.shiftRight_zero] at h
  rw [h]; rfl

private theorem bit_foldl_or_init {l : List Nat} {acc d : Nat}
    (h : (acc >>> d) &&& 1 = 1) :
    ((l.foldl (fun a x => a ||| (1 <<< x)) acc) >>> d) &&& 1 = 1 := by
  induction l generalizing acc with
  | nil => exact h
  | cons x xs ih => exact ih (bit_or_left h)

private theorem bit_foldl_or_mem {l : List Nat} {acc d : Nat}
    (hmem : d ∈ l) :
    ((l.foldl (fun a x => a ||| (1 <<< x)) acc) >>> d) &&& 1 = 1 := by
  induction l generalizing acc with
  | nil => cases hmem
  | cons x xs ih =>
    simp only [List.mem_cons] at hmem
    rcases hmem with rfl | hrest
    · simp only [List.foldl_cons]
      exact bit_foldl_or_init (bit_or_right (bit_one_shl d))
    · simp only [List.foldl_cons]
      exact ih hrest

private theorem bit_brTable_getD (targets : List Nat) (dflt idx : Nat) :
    ((targets.foldl (fun acc d => acc ||| (1 <<< d)) (1 <<< dflt) >>> targets.getD idx dflt) &&& 1) = 1 := by
  by_cases hlt : idx < targets.length
  · have hget : targets.getD idx dflt = targets[idx] := by
      simp [List.getD, List.getElem?_eq_getElem hlt]
    rw [hget]
    exact bit_foldl_or_mem (List.getElem_mem hlt)
  · have hget : targets.getD idx dflt = dflt := by
      simp [List.getD, List.getElem?_eq_none (Nat.le_of_not_lt hlt)]
    rw [hget]
    exact bit_foldl_or_init (bit_one_shl dflt)

-- =============================================================================
-- 8. Master Soundness Proof (Single Fuel Induction, Complete)
-- =============================================================================

private theorem globalGet_sound {gb : List (Nat × Nat × Nat)} {globals : Nat → UInt32}
    {locals : Nat → UInt32} (hgb : GlobalsSat gb globals) (idx : Nat) :
    AVal.sat locals
      (match lookupGlobalBound gb idx with | some (lo, hi) => AVal.range lo hi | none => AVal.any)
      (globals idx) := by
  unfold lookupGlobalBound
  cases hfind : gb.find? (fun p => p.1 == idx) with
  | none => exact AVal.sat_any _ _
  | some p =>
    have ⟨hmem, hp⟩ := find?_mem_and_pred hfind
    have hidx : p.1 = idx := eq_of_beq hp
    have hb := hgb p hmem
    rw [hidx] at hb
    exact hb

private theorem globalSet_sound {gb : List (Nat × Nat × Nat)} {globals : Nat → UInt32}
    {idx : Nat} {v : UInt32} {vlo vhi : Nat}
    (hgb : GlobalsSat gb globals)
    (hv : vlo ≤ v.toNat ∧ v.toNat ≤ vhi)
    (hchk : gb.all (fun p => !(p.1 == idx) || (decide (p.2.1 ≤ vlo) && decide (vhi ≤ p.2.2))) = true) :
    GlobalsSat gb (setAt globals idx v) := by
  intro p hp
  by_cases heq : p.1 = idx
  · have hall := List.all_eq_true.mp hchk p hp
    have hb : (p.1 == idx) = true := beq_iff_eq.mpr heq
    simp only [setAt, hb, ite_true]
    simp only [hb, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hall
    omega
  · have hb : (p.1 == idx) = false := beq_false_of_ne heq
    simp only [setAt, hb]
    exact hgb p hp

/-- Helper for stack state update equality. -/
private theorem sat_with_stack {as : AState} {st : State} {s : List UInt32}
    (hst : st.stack = s) (h : as.sat st) : as.sat { st with stack := s } := by
  cases st; simp only at hst; subst hst; exact h

/-- Main inductive soundness theorem for `checkInstr` and `checkInstrs` over `Wasm.Eval`. -/
theorem eval_sound
    (forbidden : List UInt32) (gb : List (Nat × Nat × Nat))
    (env : ModuleEnv) (safePred : Nat → Bool)
    (hSafe : ∀ fidx, safePred fidx = true → checkFunc forbidden gb env safePred fidx = true) :
    ∀ fuel,
      (∀ i as out st ctrl st',
        as.sat st → GlobalsSat gb st.globals →
        checkInstr forbidden gb env safePred i as = some out →
        evalInstr env fuel i st = .ok ctrl st' →
        MemSafeTransition forbidden st.mem st'.mem ∧ GlobalsSat gb st'.globals ∧ OutcomeSat out ctrl st') ∧
      (∀ is as out st ctrl st',
        as.sat st → GlobalsSat gb st.globals →
        checkInstrs forbidden gb env safePred is as = some out →
        evalInstrs env fuel is st = .ok ctrl st' →
        MemSafeTransition forbidden st.mem st'.mem ∧ GlobalsSat gb st'.globals ∧ OutcomeSat out ctrl st') := by
  intro fuel
  induction fuel with
  | zero =>
    constructor
    · intro _ _ _ _ _ _ _ _ _ hev; simp [evalInstr] at hev
    · intro _ _ _ _ _ _ _ _ _ hev; simp [evalInstrs] at hev
  | succ fuel ih =>
    have hInstr : ∀ i as out st ctrl st',
        as.sat st → GlobalsSat gb st.globals →
        checkInstr forbidden gb env safePred i as = some out →
        evalInstr env (fuel + 1) i st = .ok ctrl st' →
        MemSafeTransition forbidden st.mem st'.mem ∧ GlobalsSat gb st'.globals ∧ OutcomeSat out ctrl st' := by
      intro i as out st ctrl st' has hgb hchk hev
      cases i with
      | nop =>
        simp only [checkInstr, Option.some.injEq] at hchk; subst hchk
        simp only [evalInstr, EvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
        exact ⟨MemSafeTransition.refl _ _, hgb, ⟨as, rfl, has⟩⟩
      | unreachable =>
        simp [evalInstr] at hev
      | ret =>
        simp only [checkInstr, Option.some.injEq] at hchk; subst hchk
        simp only [evalInstr, EvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
        exact ⟨MemSafeTransition.refl _ _, hgb, trivial⟩
      | br d =>
        simp only [checkInstr, Option.some.injEq] at hchk; subst hchk
        simp only [evalInstr, EvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
        exact ⟨MemSafeTransition.refl _ _, hgb, bit_one_shl d⟩
      | brIf d =>
        simp only [checkInstr, Option.some.injEq] at hchk; subst hchk
        simp only [evalInstr] at hev
        cases hstk : st.stack with
        | nil => simp [hstk] at hev
        | cons c rest =>
          simp only [hstk] at hev
          have ⟨_, hpop⟩ := AState.sat_pop (sat_with_stack hstk has)
          split at hev
          · simp only [EvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
            exact ⟨MemSafeTransition.refl _ _, hgb, bit_one_shl d⟩
          · simp only [EvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
            exact ⟨MemSafeTransition.refl _ _, hgb, ⟨as.pop.2, rfl, hpop⟩⟩
      | drop =>
        simp only [checkInstr, Option.some.injEq] at hchk; subst hchk
        simp only [evalInstr] at hev
        cases hstk : st.stack with
        | nil => simp [hstk] at hev
        | cons v rest =>
          simp only [hstk, EvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
          have ⟨_, hpop⟩ := AState.sat_pop (sat_with_stack hstk has)
          exact ⟨MemSafeTransition.refl _ _, hgb, ⟨as.pop.2, rfl, hpop⟩⟩
      | select =>
        simp only [checkInstr, Option.some.injEq] at hchk; subst hchk
        simp only [evalInstr] at hev
        cases hstk : st.stack with
        | nil => simp [hstk] at hev
        | cons c rest1 =>
          cases rest1 with
          | nil => simp [hstk] at hev
          | cons v2 rest2 =>
            cases rest2 with
            | nil => simp [hstk] at hev
            | cons v1 rest =>
              simp only [hstk, EvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
              have ⟨_, hp1⟩ := AState.sat_pop (sat_with_stack hstk has)
              have ⟨hv2, hp2⟩ := AState.sat_pop hp1
              have ⟨hv1, hp3⟩ := AState.sat_pop hp2
              have hres : AVal.sat st.locals (AVal.join as.pop.2.pop.2.pop.1 as.pop.2.pop.1)
                  (if (c != 0) = true then v1 else v2) := by
                split
                · exact AVal.sat_join_left hv1
                · exact AVal.sat_join_right hv2
              exact ⟨MemSafeTransition.refl _ _, hgb, ⟨_, rfl, AState.sat_push hp3 hres⟩⟩
      | localGet idx =>
        simp only [checkInstr, Option.some.injEq] at hchk; subst hchk
        simp only [evalInstr, EvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
        have hb := AState.sat_getLocal has idx
        have hv : AVal.sat st.locals (.localRef idx (as.getLocal idx).1 (as.getLocal idx).2) (st.locals idx) :=
          ⟨rfl, hb.1, hb.2⟩
        exact ⟨MemSafeTransition.refl _ _, hgb, ⟨_, rfl, AState.sat_push has hv⟩⟩
      | localSet idx =>
        simp only [checkInstr, Option.some.injEq] at hchk; subst hchk
        simp only [evalInstr] at hev
        cases hstk : st.stack with
        | nil => simp [hstk] at hev
        | cons v rest =>
          simp only [hstk, EvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
          have ⟨hv, hp⟩ := AState.sat_pop (sat_with_stack hstk has)
          exact ⟨MemSafeTransition.refl _ _, hgb, ⟨_, rfl, AState.sat_setLocal hp (AVal.sat_bounds hv)⟩⟩
      | localTee idx =>
        simp only [checkInstr, Option.some.injEq] at hchk; subst hchk
        simp only [evalInstr] at hev
        cases hstk : st.stack with
        | nil => simp [hstk] at hev
        | cons v rest =>
          simp only [hstk, EvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
          have ⟨hv, hp⟩ := AState.sat_pop (sat_with_stack hstk has)
          have hbd := AVal.sat_bounds hv
          have hset := AState.sat_setLocal (idx := idx) hp hbd
          have hvref : AVal.sat (setAt st.locals idx v)
              (.localRef idx as.pop.1.bounds.1 as.pop.1.bounds.2) v := by
            simp only [AVal.sat, setAt, beq_self_eq_true, ite_true]
            exact ⟨trivial, hbd.1, hbd.2⟩
          exact ⟨MemSafeTransition.refl _ _, hgb, ⟨_, rfl, AState.sat_push hset hvref⟩⟩
      | globalGet idx =>
        simp only [checkInstr, Option.some.injEq] at hchk; subst hchk
        simp only [evalInstr, EvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
        exact ⟨MemSafeTransition.refl _ _, hgb, ⟨_, rfl, AState.sat_push has (globalGet_sound hgb idx)⟩⟩
      | globalSet idx =>
        simp only [checkInstr] at hchk
        split at hchk
        · rename_i hball
          simp only [Option.some.injEq] at hchk; subst hchk
          simp only [evalInstr] at hev
          cases hstk : st.stack with
          | nil => simp [hstk] at hev
          | cons v rest =>
            simp only [hstk, EvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
            have ⟨hv, hp⟩ := AState.sat_pop (sat_with_stack hstk has)
            have hgb' := globalSet_sound hgb (AVal.sat_bounds hv) hball
            exact ⟨MemSafeTransition.refl _ _, hgb', ⟨_, rfl, hp⟩⟩
        · cases hchk
      | i32Const v =>
        simp only [checkInstr, Option.some.injEq] at hchk; subst hchk
        simp only [evalInstr, EvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
        exact ⟨MemSafeTransition.refl _ _, hgb, ⟨_, rfl, AState.sat_push has (AVal.sat_const _ _)⟩⟩
      | i32Load _ offset =>
        simp only [checkInstr, Option.some.injEq] at hchk; subst hchk
        simp only [evalInstr] at hev
        cases hstk : st.stack with
        | nil => simp [hstk] at hev
        | cons base rest =>
          simp only [hstk] at hev
          cases hea : effectiveAddr base offset with
          | none => simp [hea] at hev
          | some ea =>
            simp only [hea] at hev
            cases hld : st.mem.load32 ea with
            | none => simp [hld] at hev
            | some v =>
              simp only [hld, EvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
              have ⟨_, hp⟩ := AState.sat_pop (sat_with_stack hstk has)
              exact ⟨MemSafeTransition.refl _ _, hgb, ⟨_, rfl, AState.sat_push hp (AVal.sat_any _ _)⟩⟩
      | i32Load8U _ offset =>
        simp only [checkInstr, Option.some.injEq] at hchk; subst hchk
        simp only [evalInstr] at hev
        cases hstk : st.stack with
        | nil => simp [hstk] at hev
        | cons base rest =>
          simp only [hstk] at hev
          cases hea : effectiveAddr base offset with
          | none => simp [hea] at hev
          | some ea =>
            simp only [hea] at hev
            cases hld : st.mem.load8U ea with
            | none => simp [hld] at hev
            | some v =>
              simp only [hld, EvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
              have ⟨_, hp⟩ := AState.sat_pop (sat_with_stack hstk has)
              have hv8 : AVal.sat st.locals (.range 0 255) v := by
                unfold Mem.load8U at hld
                split at hld
                · simp only [Option.some.injEq] at hld; subst hld
                  have hlt := (st.mem.read8 ea).toNat_lt
                  simp only [AVal.sat, UInt8.toNat_toUInt32]
                  omega
                · cases hld
              exact ⟨MemSafeTransition.refl _ _, hgb, ⟨_, rfl, AState.sat_push hp hv8⟩⟩
      | i32Store _ offset =>
        simp only [checkInstr] at hchk
        split at hchk
        · rename_i hdisjB
          simp only [Option.some.injEq] at hchk; subst hchk
          simp only [evalInstr] at hev
          cases hstk : st.stack with
          | nil => simp [hstk] at hev
          | cons val rest1 =>
            cases rest1 with
            | nil => simp [hstk] at hev
            | cons base rest =>
              simp only [hstk] at hev
              cases hea : effectiveAddr base offset with
              | none => simp [hea] at hev
              | some ea =>
                simp only [hea] at hev
                cases hst32 : st.mem.store32 ea val with
                | none => simp [hst32] at hev
                | some mem' =>
                  simp only [hst32, EvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
                  have ⟨_, hp1⟩ := AState.sat_pop (sat_with_stack hstk has)
                  have ⟨hbase, hp2⟩ := AState.sat_pop hp1
                  have hdisj := wordRangeDisjointB_sound hbase hea hdisjB
                  exact ⟨store32_memSafe hdisj hst32, hgb, ⟨_, rfl, hp2⟩⟩
        · cases hchk
      | i32Store8 _ offset =>
        simp only [checkInstr] at hchk
        split at hchk
        · rename_i hdisjB
          simp only [Option.some.injEq] at hchk; subst hchk
          simp only [evalInstr] at hev
          cases hstk : st.stack with
          | nil => simp [hstk] at hev
          | cons val rest1 =>
            cases rest1 with
            | nil => simp [hstk] at hev
            | cons base rest =>
              simp only [hstk] at hev
              cases hea : effectiveAddr base offset with
              | none => simp [hea] at hev
              | some ea =>
                simp only [hea] at hev
                cases hst8 : st.mem.store8 ea val with
                | none => simp [hst8] at hev
                | some mem' =>
                  simp only [hst8, EvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
                  have ⟨_, hp1⟩ := AState.sat_pop (sat_with_stack hstk has)
                  have ⟨hbase, hp2⟩ := AState.sat_pop hp1
                  have hdisj := byteRangeDisjointB_sound hbase hea hdisjB
                  exact ⟨store8_memSafe hdisj hst8, hgb, ⟨_, rfl, hp2⟩⟩
        · cases hchk
      | memoryCopy =>
        simp only [checkInstr] at hchk
        split at hchk
        · rename_i hdisjB
          simp only [Option.some.injEq] at hchk; subst hchk
          simp only [evalInstr] at hev
          cases hstk : st.stack with
          | nil => simp [hstk] at hev
          | cons len rest1 =>
            cases rest1 with
            | nil => simp [hstk] at hev
            | cons src rest2 =>
              cases rest2 with
              | nil => simp [hstk] at hev
              | cons dst rest =>
                simp only [hstk] at hev
                cases hcp : st.mem.copyBytes dst src len with
                | none => simp [hcp] at hev
                | some mem' =>
                  simp only [hcp, EvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
                  have ⟨hlen, hp1⟩ := AState.sat_pop (sat_with_stack hstk has)
                  have ⟨_, hp2⟩ := AState.sat_pop hp1
                  have ⟨hdst, hp3⟩ := AState.sat_pop hp2
                  have hdisj := copyRangeDisjointB_sound hdst hlen hdisjB
                  exact ⟨copyBytes_memSafe hdisj hcp, hgb, ⟨_, rfl, hp3⟩⟩
        · cases hchk
      | i32Eqz =>
        simp only [checkInstr, Option.some.injEq] at hchk; subst hchk
        simp only [evalInstr] at hev
        cases hstk : st.stack with
        | nil => simp [hstk] at hev
        | cons a rest =>
          simp only [hstk, EvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
          have ⟨_, hp⟩ := AState.sat_pop (sat_with_stack hstk has)
          exact ⟨MemSafeTransition.refl _ _, hgb, ⟨_, rfl, AState.sat_push hp (boolToU32_sat_01 _ _)⟩⟩
      | i32Eq | i32Ne | i32LtS | i32GtS | i32LeS | i32GeS =>
        simp only [checkInstr, Option.some.injEq] at hchk; subst hchk
        simp only [evalInstr] at hev
        cases hstk : st.stack with
        | nil => simp [hstk] at hev
        | cons b rest1 =>
          cases rest1 with
          | nil => simp [hstk] at hev
          | cons a rest =>
            simp only [hstk, EvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
            have ⟨_, hp1⟩ := AState.sat_pop (sat_with_stack hstk has)
            have ⟨_, hp2⟩ := AState.sat_pop hp1
            exact ⟨MemSafeTransition.refl _ _, hgb, ⟨_, rfl, AState.sat_push hp2 (boolToU32_sat_01 _ _)⟩⟩
      | i32LtU =>
        simp only [checkInstr, Option.some.injEq] at hchk; subst hchk
        simp only [evalInstr] at hev
        cases hstk : st.stack with
        | nil => simp [hstk] at hev
        | cons b rest1 =>
          cases rest1 with
          | nil => simp [hstk] at hev
          | cons a rest =>
            simp only [hstk, EvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
            have ⟨hb, hp1⟩ := AState.sat_pop (sat_with_stack hstk has)
            have ⟨ha, hp2⟩ := AState.sat_pop hp1
            exact ⟨MemSafeTransition.refl _ _, hgb, ⟨_, rfl, AState.sat_push hp2 (aCmpLtU_sound ha hb)⟩⟩
      | i32GtU =>
        simp only [checkInstr, Option.some.injEq] at hchk; subst hchk
        simp only [evalInstr] at hev
        cases hstk : st.stack with
        | nil => simp [hstk] at hev
        | cons b rest1 =>
          cases rest1 with
          | nil => simp [hstk] at hev
          | cons a rest =>
            simp only [hstk, EvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
            have ⟨hb, hp1⟩ := AState.sat_pop (sat_with_stack hstk has)
            have ⟨ha, hp2⟩ := AState.sat_pop hp1
            exact ⟨MemSafeTransition.refl _ _, hgb, ⟨_, rfl, AState.sat_push hp2 (aCmpGtU_sound ha hb)⟩⟩
      | i32LeU =>
        simp only [checkInstr, Option.some.injEq] at hchk; subst hchk
        simp only [evalInstr] at hev
        cases hstk : st.stack with
        | nil => simp [hstk] at hev
        | cons b rest1 =>
          cases rest1 with
          | nil => simp [hstk] at hev
          | cons a rest =>
            simp only [hstk, EvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
            have ⟨hb, hp1⟩ := AState.sat_pop (sat_with_stack hstk has)
            have ⟨ha, hp2⟩ := AState.sat_pop hp1
            exact ⟨MemSafeTransition.refl _ _, hgb, ⟨_, rfl, AState.sat_push hp2 (aCmpLeU_sound ha hb)⟩⟩
      | i32GeU =>
        simp only [checkInstr, Option.some.injEq] at hchk; subst hchk
        simp only [evalInstr] at hev
        cases hstk : st.stack with
        | nil => simp [hstk] at hev
        | cons b rest1 =>
          cases rest1 with
          | nil => simp [hstk] at hev
          | cons a rest =>
            simp only [hstk, EvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
            have ⟨hb, hp1⟩ := AState.sat_pop (sat_with_stack hstk has)
            have ⟨ha, hp2⟩ := AState.sat_pop hp1
            exact ⟨MemSafeTransition.refl _ _, hgb, ⟨_, rfl, AState.sat_push hp2 (aCmpGeU_sound ha hb)⟩⟩
      | i32Add =>
        simp only [checkInstr, Option.some.injEq] at hchk; subst hchk
        simp only [evalInstr] at hev
        cases hstk : st.stack with
        | nil => simp [hstk] at hev
        | cons b rest1 =>
          cases rest1 with
          | nil => simp [hstk] at hev
          | cons a rest =>
            simp only [hstk, EvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
            have ⟨hb, hp1⟩ := AState.sat_pop (sat_with_stack hstk has)
            have ⟨ha, hp2⟩ := AState.sat_pop hp1
            exact ⟨MemSafeTransition.refl _ _, hgb, ⟨_, rfl, AState.sat_push hp2 (aAdd_sound ha hb)⟩⟩
      | i32Sub =>
        simp only [checkInstr, Option.some.injEq] at hchk; subst hchk
        simp only [evalInstr] at hev
        cases hstk : st.stack with
        | nil => simp [hstk] at hev
        | cons b rest1 =>
          cases rest1 with
          | nil => simp [hstk] at hev
          | cons a rest =>
            simp only [hstk, EvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
            have ⟨hb, hp1⟩ := AState.sat_pop (sat_with_stack hstk has)
            have ⟨ha, hp2⟩ := AState.sat_pop hp1
            exact ⟨MemSafeTransition.refl _ _, hgb, ⟨_, rfl, AState.sat_push hp2 (aSub_sound ha hb)⟩⟩
      | i32Mul =>
        simp only [checkInstr, Option.some.injEq] at hchk; subst hchk
        simp only [evalInstr] at hev
        cases hstk : st.stack with
        | nil => simp [hstk] at hev
        | cons b rest1 =>
          cases rest1 with
          | nil => simp [hstk] at hev
          | cons a rest =>
            simp only [hstk, EvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
            have ⟨hb, hp1⟩ := AState.sat_pop (sat_with_stack hstk has)
            have ⟨ha, hp2⟩ := AState.sat_pop hp1
            exact ⟨MemSafeTransition.refl _ _, hgb, ⟨_, rfl, AState.sat_push hp2 (aMul_sound ha hb)⟩⟩
      | i32And =>
        simp only [checkInstr, Option.some.injEq] at hchk; subst hchk
        simp only [evalInstr] at hev
        cases hstk : st.stack with
        | nil => simp [hstk] at hev
        | cons b rest1 =>
          cases rest1 with
          | nil => simp [hstk] at hev
          | cons a rest =>
            simp only [hstk, EvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
            have ⟨hb, hp1⟩ := AState.sat_pop (sat_with_stack hstk has)
            have ⟨ha, hp2⟩ := AState.sat_pop hp1
            exact ⟨MemSafeTransition.refl _ _, hgb, ⟨_, rfl, AState.sat_push hp2 (aAnd_sound ha hb)⟩⟩
      | i32Or | i32Xor | i32ShrS =>
        simp only [checkInstr, Option.some.injEq] at hchk; subst hchk
        simp only [evalInstr] at hev
        cases hstk : st.stack with
        | nil => simp [hstk] at hev
        | cons b rest1 =>
          cases rest1 with
          | nil => simp [hstk] at hev
          | cons a rest =>
            simp only [hstk, EvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
            have ⟨_, hp1⟩ := AState.sat_pop (sat_with_stack hstk has)
            have ⟨_, hp2⟩ := AState.sat_pop hp1
            exact ⟨MemSafeTransition.refl _ _, hgb, ⟨_, rfl, AState.sat_push hp2 (AVal.sat_any _ _)⟩⟩
      | i32Shl =>
        simp only [checkInstr, Option.some.injEq] at hchk; subst hchk
        simp only [evalInstr] at hev
        cases hstk : st.stack with
        | nil => simp [hstk] at hev
        | cons b rest1 =>
          cases rest1 with
          | nil => simp [hstk] at hev
          | cons a rest =>
            simp only [hstk, EvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
            have ⟨hb, hp1⟩ := AState.sat_pop (sat_with_stack hstk has)
            have ⟨ha, hp2⟩ := AState.sat_pop hp1
            exact ⟨MemSafeTransition.refl _ _, hgb, ⟨_, rfl, AState.sat_push hp2 (aShl_sound ha hb)⟩⟩
      | i32ShrU =>
        simp only [checkInstr, Option.some.injEq] at hchk; subst hchk
        simp only [evalInstr] at hev
        cases hstk : st.stack with
        | nil => simp [hstk] at hev
        | cons b rest1 =>
          cases rest1 with
          | nil => simp [hstk] at hev
          | cons a rest =>
            simp only [hstk, EvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
            have ⟨hb, hp1⟩ := AState.sat_pop (sat_with_stack hstk has)
            have ⟨ha, hp2⟩ := AState.sat_pop hp1
            exact ⟨MemSafeTransition.refl _ _, hgb, ⟨_, rfl, AState.sat_push hp2 (aShrU_sound ha hb)⟩⟩
      | block _ body =>
        simp only [checkInstr] at hchk
        cases hcb : checkInstrs forbidden gb env safePred body as with
        | none => simp [hcb] at hchk
        | some outB =>
          simp only [hcb, Option.some.injEq] at hchk; subst hchk
          simp only [evalInstr] at hev
          cases hbody : evalInstrs env fuel body st with
          | trap _ => simp [hbody] at hev
          | ok c s =>
            have ⟨hm, hgb', hout⟩ := ih.2 body as outB st c s has hgb hcb hbody
            cases c with
            | normal =>
              simp only [hbody, EvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
              refine ⟨hm, hgb', ?_⟩
              simp only [OutcomeSat] at hout ⊢
              split
              · exact ⟨AState.top, rfl, AState.sat_top _⟩
              · exact hout
            | ret =>
              simp only [hbody, EvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
              exact ⟨hm, hgb', trivial⟩
            | br d =>
              cases d with
              | zero =>
                simp only [hbody, EvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
                refine ⟨hm, hgb', ?_⟩
                simp only [OutcomeSat] at hout ⊢
                rw [bit0_ne_zero hout]; simp only [ite_true]
                exact ⟨AState.top, rfl, AState.sat_top _⟩
              | succ d' =>
                simp only [hbody, EvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
                exact ⟨hm, hgb', bit_shr_succ hout⟩
      | loop bt body =>
        simp only [checkInstr] at hchk
        cases hcb : checkInstrs forbidden gb env safePred body (as.havocLocals (writtenLocalsInstrs body)) with
        | none => simp [hcb] at hchk
        | some outB =>
          simp only [hcb, Option.some.injEq] at hchk; subst hchk
          simp only [evalInstr] at hev
          have hasLoop : (as.havocLocals (writtenLocalsInstrs body)).sat st :=
            AState.sat_havocLocals (writtenLocalsInstrs body) has
          cases hbody : evalInstrs env fuel body st with
          | trap _ => simp [hbody] at hev
          | ok c s =>
            have ⟨hm, hgb', hout⟩ :=
              ih.2 body (as.havocLocals (writtenLocalsInstrs body)) outB st c s hasLoop hgb hcb hbody
            cases c with
            | normal =>
              simp only [hbody, EvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
              exact ⟨hm, hgb', hout⟩
            | ret =>
              simp only [hbody, EvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
              exact ⟨hm, hgb', trivial⟩
            | br d =>
              cases d with
              | zero =>
                simp only [hbody] at hev
                have hasLoop' : (as.havocLocals (writtenLocalsInstrs body)).sat s :=
                  AState.sat_havocLocals_step hasLoop (fun idx hnot =>
                    (eval_preserves_unwritten env idx fuel).2 body st (.br 0) s hnot hbody)
                have hchkLoop : checkInstr forbidden gb env safePred (.loop bt body)
                    (as.havocLocals (writtenLocalsInstrs body)) =
                    some ⟨outB.norm, outB.brMask >>> 1⟩ := by
                  have hhavocIdem : (as.havocLocals (writtenLocalsInstrs body)).havocLocals (writtenLocalsInstrs body) =
                      as.havocLocals (writtenLocalsInstrs body) := by
                    simp only [AState.havocLocals, List.filter_filter, Bool.and_self]
                  simp only [checkInstr, hhavocIdem, hcb]
                have ⟨hm2, hgb2, hout2⟩ :=
                  ih.1 (.loop bt body) (as.havocLocals (writtenLocalsInstrs body))
                    ⟨outB.norm, outB.brMask >>> 1⟩ s ctrl st'
                    hasLoop' hgb' hchkLoop hev
                exact ⟨MemSafeTransition.trans hm hm2, hgb2, hout2⟩
              | succ d' =>
                simp only [hbody, EvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
                exact ⟨hm, hgb', bit_shr_succ hout⟩
      | ifElse _ thenBody elseBody =>
        simp only [checkInstr] at hchk
        cases hct : checkInstrs forbidden gb env safePred thenBody (refineTrue as.pop.2 as.pop.1) with
        | none => simp [hct] at hchk
        | some outT =>
          cases hce : checkInstrs forbidden gb env safePred elseBody (refineFalse as.pop.2 as.pop.1) with
          | none => simp [hct, hce] at hchk
          | some outE =>
            simp only [hct, hce, Option.some.injEq] at hchk; subst hchk
            simp only [evalInstr] at hev
            cases hstk : st.stack with
            | nil => simp [hstk] at hev
            | cons c rest =>
              simp only [hstk] at hev
              have ⟨hc, hp⟩ := AState.sat_pop (sat_with_stack hstk has)
              cases hcz : (c != 0) with
              | true =>
                simp only [hcz, ite_true] at hev
                have hasT := refineTrue_sound hp hc hcz
                cases hbody : evalInstrs env fuel thenBody { st with stack := rest } with
                | trap _ => simp [hbody] at hev
                | ok ctr s =>
                  have ⟨hm, hgb', hout⟩ := ih.2 thenBody _ outT { st with stack := rest } ctr s hasT hgb hct hbody
                  cases ctr with
                  | normal =>
                    simp only [hbody, EvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
                    refine ⟨hm, hgb', ?_⟩
                    simp only [OutcomeSat] at hout ⊢
                    rcases hout with ⟨a, ha, hsa⟩
                    split
                    · exact ⟨AState.top, rfl, AState.sat_top _⟩
                    · exact joinOpt_sat_left ha hsa
                  | ret =>
                    simp only [hbody, EvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
                    exact ⟨hm, hgb', trivial⟩
                  | br d =>
                    cases d with
                    | zero =>
                      simp only [hbody, EvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
                      refine ⟨hm, hgb', ?_⟩
                      simp only [OutcomeSat] at hout ⊢
                      rw [bit0_ne_zero (bit_or_left hout)]; simp only [ite_true]
                      exact ⟨AState.top, rfl, AState.sat_top _⟩
                    | succ d' =>
                      simp only [hbody, EvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
                      exact ⟨hm, hgb', bit_shr_succ (bit_or_left hout)⟩
              | false =>
                simp only [hcz, Bool.false_eq_true, ite_false] at hev
                have hasE := refineFalse_sound hp hc hcz
                cases hbody : evalInstrs env fuel elseBody { st with stack := rest } with
                | trap _ => simp [hbody] at hev
                | ok ctr s =>
                  have ⟨hm, hgb', hout⟩ := ih.2 elseBody _ outE { st with stack := rest } ctr s hasE hgb hce hbody
                  cases ctr with
                  | normal =>
                    simp only [hbody, EvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
                    refine ⟨hm, hgb', ?_⟩
                    simp only [OutcomeSat] at hout ⊢
                    rcases hout with ⟨b, hb, hsb⟩
                    split
                    · exact ⟨AState.top, rfl, AState.sat_top _⟩
                    · exact joinOpt_sat_right hb hsb
                  | ret =>
                    simp only [hbody, EvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
                    exact ⟨hm, hgb', trivial⟩
                  | br d =>
                    cases d with
                    | zero =>
                      simp only [hbody, EvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
                      refine ⟨hm, hgb', ?_⟩
                      simp only [OutcomeSat] at hout ⊢
                      rw [bit0_ne_zero (bit_or_right hout)]; simp only [ite_true]
                      exact ⟨AState.top, rfl, AState.sat_top _⟩
                    | succ d' =>
                      simp only [hbody, EvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
                      exact ⟨hm, hgb', bit_shr_succ (bit_or_right hout)⟩
      | call funcIdx =>
        simp only [checkInstr] at hchk
        cases hsp : safePred funcIdx with
        | false => simp [hsp] at hchk
        | true =>
          simp only [hsp, ite_true] at hchk
          cases henv : env funcIdx with
          | none => simp [henv] at hchk
          | some spec =>
            simp only [henv, Option.some.injEq] at hchk; subst hchk
            simp only [evalInstr, henv] at hev
            cases hdec : Decode.decodeBody spec.rawBytes with
            | none => simp [hdec] at hev
            | some body =>
              simp only [hdec] at hev
              cases hpop : popArgs spec.numParams st.stack with
              | none => simp [hpop] at hev
              | some p =>
                rcases p with ⟨args, callerStack⟩
                simp only [hpop] at hev
                have hcf := hSafe funcIdx hsp
                simp only [checkFunc, henv, hdec, Option.isSome_iff_exists] at hcf
                rcases hcf with ⟨outCallee, hchkCallee⟩
                have hCalleeInit : ({ locals := [], stack := some [] } : AState).sat
                    { locals := initLocals args, globals := st.globals, mem := st.mem, stack := [] } :=
                  ⟨fun _ h => (by cases h), StackSat.nil⟩
                cases hevC : evalInstrs env fuel body.instrs
                    { locals := initLocals args, globals := st.globals, mem := st.mem, stack := [] } with
                | trap _ => simp [hevC] at hev
                | ok ctr resSt =>
                  cases ctr with
                  | br _ => simp [hevC] at hev
                  | normal | ret =>
                    simp only [hevC] at hev
                    cases htake : takeResults spec.numResults resSt.stack with
                    | none => simp [htake] at hev
                    | some retVals =>
                      simp only [htake, EvalResult.ok.injEq] at hev
                      rcases hev with ⟨rfl, rfl⟩
                      have ⟨hm, hgb', _⟩ :=
                        ih.2 body.instrs { locals := [], stack := some [] } outCallee
                          { locals := initLocals args, globals := st.globals, mem := st.mem, stack := [] }
                          _ resSt hCalleeInit hgb hchkCallee hevC
                      have hpopSat := AState.sat_popN has hpop
                      have hpushSat := AState.sat_pushManyAny hpopSat (takeResults_length htake)
                      exact ⟨hm, hgb', ⟨_, rfl, hpushSat⟩⟩
    refine ⟨hInstr, ?_⟩
    intro is as out st ctrl st' has hgb hchk hev
    cases is with
    | nil =>
      simp only [checkInstrs, Option.some.injEq] at hchk; subst hchk
      simp only [evalInstrs, EvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
      exact ⟨MemSafeTransition.refl _ _, hgb, ⟨as, rfl, has⟩⟩
    | cons i is =>
      simp only [checkInstrs] at hchk
      cases hc1 : checkInstr forbidden gb env safePred i as with
      | none => simp [hc1] at hchk
      | some out1 =>
        simp only [hc1] at hchk
        simp only [evalInstrs] at hev
        cases hev1 : evalInstr env fuel i st with
        | trap _ => simp [hev1] at hev
        | ok c1 s1 =>
          have ⟨hm1, hgb1, hout1⟩ := ih.1 i as out1 st c1 s1 has hgb hc1 hev1
          cases hn1 : out1.norm with
          | none =>
            simp only [hn1, Option.some.injEq] at hchk; subst hchk
            cases c1 with
            | normal =>
              simp only [OutcomeSat, hn1] at hout1
              rcases hout1 with ⟨_, hcontra, _⟩; cases hcontra
            | br d =>
              simp only [hev1, EvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
              exact ⟨hm1, hgb1, hout1⟩
            | ret =>
              simp only [hev1, EvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
              exact ⟨hm1, hgb1, trivial⟩
          | some as1 =>
            simp only [hn1] at hchk
            cases hc2 : checkInstrs forbidden gb env safePred is as1 with
            | none => simp [hc2] at hchk
            | some out2 =>
              simp only [hc2, Option.some.injEq] at hchk; subst hchk
              cases c1 with
              | normal =>
                simp only [hev1] at hev
                simp only [OutcomeSat, hn1] at hout1
                rcases hout1 with ⟨as1', heq, has1⟩
                simp only [Option.some.injEq] at heq; subst heq
                have ⟨hm2, hgb2, hout2⟩ := ih.2 is as1 out2 s1 ctrl st' has1 hgb1 hc2 hev
                refine ⟨MemSafeTransition.trans hm1 hm2, hgb2, ?_⟩
                cases ctrl with
                | normal => exact hout2
                | ret => trivial
                | br d => exact bit_or_right hout2
              | br d =>
                simp only [hev1, EvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
                exact ⟨hm1, hgb1, bit_or_left hout1⟩
              | ret =>
                simp only [hev1, EvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
                exact ⟨hm1, hgb1, trivial⟩

-- =============================================================================
-- 9. Top-Level Master Soundness Theorems
-- =============================================================================

/--
  **Master Soundness Theorem (`safeList_sound`)**:
  If `checkSafeList forbidden gb env safeList = true`, then for EVERY function
  `fidx ∈ safeList` (looked up in `env`), EVERY fuel bound, EVERY argument list,
  EVERY `globals` satisfying `GlobalsSat gb`, and EVERY initial memory `mem`:
  whenever `execRaw env fuel spec.rawBytes args globals mem = some (retVals, globals', mem')`,
  the transition `mem → mem'` is `MemSafeTransition forbidden` (never writes to or
  overlaps any forbidden word via `i32.store`, `i32.store8`, or `memory.copy`, and
  preserves `read32` at every forbidden address) AND preserves `GlobalsSat gb`!
-/
theorem safeList_sound
    (forbidden : List UInt32) (gb : List (Nat × Nat × Nat))
    (env : ModuleEnv) (safeList : List Nat)
    (hCheck : checkSafeList forbidden gb env safeList = true) :
    ∀ fidx ∈ safeList, ∃ spec, env fidx = some spec ∧
      ∀ fuel args globals mem retVals globals' mem',
        GlobalsSat gb globals →
        execRaw env fuel spec.rawBytes args globals mem = some (retVals, globals', mem') →
        MemSafeTransition forbidden mem mem' ∧ GlobalsSat gb globals' := by
  have hSafe : ∀ fidx, safeList.contains fidx = true →
      checkFunc forbidden gb env (fun f => safeList.contains f) fidx = true := by
    intro fidx hcont
    have hmem : fidx ∈ safeList := List.contains_iff_mem.mp hcont
    exact List.all_eq_true.mp hCheck fidx hmem
  intro fidx hmem
  have hcf := List.all_eq_true.mp hCheck fidx hmem
  unfold checkFunc at hcf
  cases henv : env fidx with
  | none => simp [henv] at hcf
  | some spec =>
    refine ⟨spec, rfl, ?_⟩
    simp only [henv] at hcf
    cases hdec : Decode.decodeBody spec.rawBytes with
    | none => simp [hdec] at hcf
    | some body =>
      simp only [hdec, Option.isSome_iff_exists] at hcf
      rcases hcf with ⟨out, hchk⟩
      intro fuel args globals mem retVals globals' mem' hgb hexec
      simp only [execRaw, hdec] at hexec
      have hInit : ({ locals := [], stack := some [] } : AState).sat
          { locals := initLocals args, globals := globals, mem := mem, stack := [] } :=
        ⟨fun _ h => (by cases h), StackSat.nil⟩
      cases hev : evalInstrs env fuel body.instrs
          { locals := initLocals args, globals := globals, mem := mem, stack := [] } with
      | trap _ => simp [hev] at hexec
      | ok ctr st' =>
        cases ctr with
        | br _ => simp [hev] at hexec
        | normal | ret =>
          simp only [hev, Option.some.injEq, Prod.mk.injEq] at hexec
          rcases hexec with ⟨_, rfl, rfl⟩
          have ⟨hm, hgb', _⟩ :=
            (eval_sound forbidden gb env (fun f => safeList.contains f) hSafe fuel).2
              body.instrs { locals := [], stack := some [] } out
              { locals := initLocals args, globals := globals, mem := mem, stack := [] }
              _ st' hInit hgb hchk hev
          exact ⟨hm, hgb'⟩

/--
  **Unconditional Canary-Safety Specialization (`safeList_uncond_sound`)**:
  When `gb = []`, NO preconditions on `globals`, `args`, `mem`, or `fuel` are required!
-/
theorem safeList_uncond_sound
    (forbidden : List UInt32) (env : ModuleEnv) (safeList : List Nat)
    (hCheck : checkSafeList forbidden [] env safeList = true) :
    ∀ fidx ∈ safeList, ∃ spec, env fidx = some spec ∧
      ∀ fuel args globals mem retVals globals' mem',
        execRaw env fuel spec.rawBytes args globals mem = some (retVals, globals', mem') →
        MemSafeTransition forbidden mem mem' := by
  intro fidx hmem
  rcases safeList_sound forbidden [] env safeList hCheck fidx hmem with ⟨spec, henv, hrun⟩
  exact ⟨spec, henv, fun fuel args globals mem retVals globals' mem' hexec =>
    (hrun fuel args globals mem retVals globals' mem' (GlobalsSat.nil globals) hexec).1⟩

-- =============================================================================
-- 10. Unified Byte-Addressed Region Frame-Preservation (`ByteMem` / `byteExecRaw`)
-- =============================================================================

/-- A byte-range write `[start, start + len)` is disjoint from every half-open
    protected byte region `[r.1, r.2)` in `regions`. -/
def rangeDisjointRegions (regions : List (Nat × Nat)) (start len : Nat) : Prop :=
  ∀ r ∈ regions, start + len ≤ r.1 ∨ r.2 ≤ start

/--
  **Unified Byte-Addressed Frame-Preservation Transition (`ByteMemSafeTransition`)**:
  Every newly logged byte write `(start, len)` in `ByteMem` is disjoint from every
  protected region `[r.1, r.2) ∈ regions`, AND every byte `a` inside any protected
  region has identical content (`m.read8 a = m0.read8 a`).

  Because `ByteMem.read32` is defined as little-endian composition of 4 bytes of
  `read8`, word-level preservation (`m.read32 c = m0.read32 c`) follows directly
  with ZERO byte/word aliasing gap across `i32.store`, `i32.store8`, `memory.copy`,
  and `memory.fill`!
-/
def ByteMemSafeTransition (regions : List (Nat × Nat)) (m0 m : ByteMem) : Prop :=
  m0.NewByteWritesSatisfy m (rangeDisjointRegions regions) ∧
  (∀ r ∈ regions, ∀ a : UInt32, r.1 ≤ a.toNat → a.toNat < r.2 → m.read8 a = m0.read8 a)

theorem ByteMemSafeTransition.refl (regions : List (Nat × Nat)) (m : ByteMem) :
    ByteMemSafeTransition regions m m :=
  ⟨fun _ h => Or.inl h, fun _ _ _ _ _ => rfl⟩

theorem ByteMemSafeTransition.trans {regions : List (Nat × Nat)} {m0 m1 m2 : ByteMem}
    (h01 : ByteMemSafeTransition regions m0 m1)
    (h12 : ByteMemSafeTransition regions m1 m2) :
    ByteMemSafeTransition regions m0 m2 := by
  refine ⟨?_, ?_⟩
  · intro w hw
    rcases h12.1 w hw with h1 | hp
    · exact h01.1 w h1
    · exact Or.inr hp
  · intro r hr a hlo hhi
    rw [h12.2 r hr a hlo hhi, h01.2 r hr a hlo hhi]

/-- Exact 32-bit word preservation corollary (eliminates byte/word aliasing gap!). -/
theorem ByteMemSafeTransition.preserves_read32
    {regions : List (Nat × Nat)} {m0 m : ByteMem}
    (h : ByteMemSafeTransition regions m0 m)
    {r : Nat × Nat} (hr : r ∈ regions)
    {c : UInt32} (hlo : r.1 ≤ c.toNat) (hhi : c.toNat + 4 ≤ r.2)
    (hnoWrap : c.toNat + 4 ≤ 2 ^ 32) :
    m.read32 c = m0.read32 c := by
  have hc1 : (c + 1).toNat = c.toNat + 1 := by
    rw [UInt32.toNat_add]; have : (1 : UInt32).toNat = 1 := rfl; rw [this, Nat.mod_eq_of_lt (by omega)]
  have hc2 : (c + 2).toNat = c.toNat + 2 := by
    rw [UInt32.toNat_add]; have : (2 : UInt32).toNat = 2 := rfl; rw [this, Nat.mod_eq_of_lt (by omega)]
  have hc3 : (c + 3).toNat = c.toNat + 3 := by
    rw [UInt32.toNat_add]; have : (3 : UInt32).toNat = 3 := rfl; rw [this, Nat.mod_eq_of_lt (by omega)]
  exact ByteMem.read32_eq_of_read8_eq
    (h.2 r hr c hlo (by omega))
    (h.2 r hr (c + 1) (by omega) (by omega))
    (h.2 r hr (c + 2) (by omega) (by omega))
    (h.2 r hr (c + 3) (by omega) (by omega))

/-- Boolean region-disjointness check for a 4-byte `i32.store` at `base + offset`. -/
def wordRegionDisjointB (regions : List (Nat × Nat)) (base : AVal) (offset : UInt32) : Bool :=
  if base.bounds.1 + offset.toNat ≥ 2 ^ 32 then true
  else
    decide (min (base.bounds.2 + offset.toNat) maxU32 + 4 ≤ 2 ^ 32) &&
    regions.all (fun r =>
      decide (min (base.bounds.2 + offset.toNat) maxU32 + 4 ≤ r.1) ||
      decide (r.2 ≤ base.bounds.1 + offset.toNat))

/-- Boolean region-disjointness check for a 1-byte `i32.store8` at `base + offset`. -/
def byteRegionDisjointB (regions : List (Nat × Nat)) (base : AVal) (offset : UInt32) : Bool :=
  if base.bounds.1 + offset.toNat ≥ 2 ^ 32 then true
  else
    regions.all (fun r =>
      decide (min (base.bounds.2 + offset.toNat) maxU32 + 1 ≤ r.1) ||
      decide (r.2 ≤ base.bounds.1 + offset.toNat))

/-- Boolean region-disjointness check for `memory.copy` / `memory.fill` over `[dst, dst + len)`. -/
def rangeRegionDisjointB (regions : List (Nat × Nat)) (dst len : AVal) : Bool :=
  regions.all (fun r =>
    decide (dst.bounds.2 + len.bounds.2 ≤ r.1) ||
    decide (r.2 ≤ dst.bounds.1))

theorem wordRegionDisjointB_sound {locals : Nat → UInt32} {regions : List (Nat × Nat)}
    {base : AVal} {vbase offset ea : UInt32}
    (hb : AVal.sat locals base vbase)
    (hea : effectiveAddr vbase offset = some ea)
    (hchk : wordRegionDisjointB regions base offset = true) :
    ea.toNat + 4 ≤ 2 ^ 32 ∧ rangeDisjointRegions regions ea.toNat 4 := by
  have ⟨heaNat, heaLt⟩ := effectiveAddr_toNat hea
  have hbd := AVal.sat_bounds hb
  unfold wordRegionDisjointB at hchk
  split at hchk
  · omega
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    have hmin : offset.toNat + vbase.toNat ≤ min (base.bounds.2 + offset.toNat) maxU32 :=
      Nat.le_min.mpr ⟨by omega, by simp only [maxU32]; omega⟩
    refine ⟨by omega, ?_⟩
    intro r hr
    have hall := List.all_eq_true.mp hchk.2 r hr
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hall
    rw [heaNat]
    rcases hall with h1 | h2
    · left; omega
    · right; omega

theorem byteRegionDisjointB_sound {locals : Nat → UInt32} {regions : List (Nat × Nat)}
    {base : AVal} {vbase offset ea : UInt32}
    (hb : AVal.sat locals base vbase)
    (hea : effectiveAddr vbase offset = some ea)
    (hchk : byteRegionDisjointB regions base offset = true) :
    rangeDisjointRegions regions ea.toNat 1 := by
  have ⟨heaNat, heaLt⟩ := effectiveAddr_toNat hea
  have hbd := AVal.sat_bounds hb
  unfold byteRegionDisjointB at hchk
  split at hchk
  · omega
  · intro r hr
    have hall := List.all_eq_true.mp hchk r hr
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hall
    rw [heaNat]
    have hmin : offset.toNat + vbase.toNat ≤ min (base.bounds.2 + offset.toNat) maxU32 :=
      Nat.le_min.mpr ⟨by omega, by simp only [maxU32]; omega⟩
    rcases hall with h1 | h2
    · left; omega
    · right; omega

theorem rangeRegionDisjointB_sound {locals : Nat → UInt32} {regions : List (Nat × Nat)}
    {dst len : AVal} {vdst vlen : UInt32}
    (hd : AVal.sat locals dst vdst) (hl : AVal.sat locals len vlen)
    (hchk : rangeRegionDisjointB regions dst len = true) :
    rangeDisjointRegions regions vdst.toNat vlen.toNat := by
  have hbd := AVal.sat_bounds hd
  have hbl := AVal.sat_bounds hl
  intro r hr
  have hall := List.all_eq_true.mp hchk r hr
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hall
  omega

theorem byteStore32_safe {regions : List (Nat × Nat)} {m m' : ByteMem} {ea val : UInt32}
    (hnoWrap : ea.toNat + 4 ≤ 2 ^ 32)
    (hdisj : rangeDisjointRegions regions ea.toNat 4)
    (hs : m.store32 ea val = some m') :
    ByteMemSafeTransition regions m m' := by
  refine ⟨?_, ?_⟩
  · unfold ByteMem.store32 at hs
    split at hs
    · simp only [Option.some.injEq] at hs; subst hs
      intro w hw
      simp only [List.mem_cons] at hw
      rcases hw with rfl | hmem
      · exact Or.inr hdisj
      · exact Or.inl hmem
    · cases hs
  · intro r hr a hlo hhi
    have hd := hdisj r hr
    exact ByteMem.read8_store32_disjoint hs hnoWrap (by omega)

theorem byteStore8_safe {regions : List (Nat × Nat)} {m m' : ByteMem} {ea val : UInt32}
    (hdisj : rangeDisjointRegions regions ea.toNat 1)
    (hs : m.store8 ea val = some m') :
    ByteMemSafeTransition regions m m' := by
  refine ⟨?_, ?_⟩
  · unfold ByteMem.store8 at hs
    split at hs
    · simp only [Option.some.injEq] at hs; subst hs
      intro w hw
      simp only [List.mem_cons] at hw
      rcases hw with rfl | hmem
      · exact Or.inr hdisj
      · exact Or.inl hmem
    · cases hs
  · intro r hr a hlo hhi
    have hd := hdisj r hr
    exact ByteMem.read8_store8_disjoint hs (fun h => by subst h; omega)

theorem byteCopyBytes_safe {regions : List (Nat × Nat)} {m m' : ByteMem} {dst src len : UInt32}
    (hdisj : rangeDisjointRegions regions dst.toNat len.toNat)
    (hs : m.copyBytes dst src len = some m') :
    ByteMemSafeTransition regions m m' := by
  refine ⟨?_, ?_⟩
  · unfold ByteMem.copyBytes at hs
    split at hs
    · simp only [Option.some.injEq] at hs; subst hs
      intro w hw
      simp only [List.mem_cons] at hw
      rcases hw with rfl | hmem
      · exact Or.inr hdisj
      · exact Or.inl hmem
    · cases hs
  · intro r hr a hlo hhi
    have hd := hdisj r hr
    exact ByteMem.read8_copyBytes_disjoint hs (by omega)

theorem byteFillBytes_safe {regions : List (Nat × Nat)} {m m' : ByteMem} {dst val len : UInt32}
    (hdisj : rangeDisjointRegions regions dst.toNat len.toNat)
    (hs : m.fillBytes dst val len = some m') :
    ByteMemSafeTransition regions m m' := by
  refine ⟨?_, ?_⟩
  · unfold ByteMem.fillBytes at hs
    split at hs
    · simp only [Option.some.injEq] at hs; subst hs
      intro w hw
      simp only [List.mem_cons] at hw
      rcases hw with rfl | hmem
      · exact Or.inr hdisj
      · exact Or.inl hmem
    · cases hs
  · intro r hr a hlo hhi
    have hd := hdisj r hr
    exact ByteMem.read8_fillBytes_disjoint hs (by omega)

/-- Lift a `ByteState` to a dummy `State` sharing `locals`, `globals`, `stack` (for `AState.sat`). -/
private def byteToDummyState (st : ByteState) : State :=
  { locals := st.locals, globals := st.globals,
    mem := { sizeBytes := st.mem.sizeBytes, read32 := st.mem.read32, writeLog := [] },
    stack := st.stack }

/-- Concretization of `AState` for `ByteState`. -/
def AState.satByte (as : AState) (st : ByteState) : Prop :=
  as.sat (byteToDummyState st)

/-- Concretization of `AOutcome` for `ByteState`. -/
def OutcomeSatByte (out : AOutcome) (ctrl : Control) (st' : ByteState) : Prop :=
  OutcomeSat out ctrl (byteToDummyState st')

theorem byteEval_preserves_unwritten (env : ModuleEnv) (idx : Nat) :
    ∀ fuel,
      (∀ i st ctrl st', !((writtenLocalsInstr i).contains idx) →
        byteEvalInstr env fuel i st = .ok ctrl st' → st'.locals idx = st.locals idx) ∧
      (∀ is st ctrl st', !((writtenLocalsInstrs is).contains idx) →
        byteEvalInstrs env fuel is st = .ok ctrl st' → st'.locals idx = st.locals idx) := by
  intro fuel
  induction fuel with
  | zero =>
    constructor
    · intro _ _ _ _ _ h; simp [byteEvalInstr] at h
    · intro _ _ _ _ _ h; simp [byteEvalInstrs] at h
  | succ fuel ih =>
    have hInstr : ∀ i st ctrl st', !((writtenLocalsInstr i).contains idx) →
        byteEvalInstr env (fuel + 1) i st = .ok ctrl st' → st'.locals idx = st.locals idx := by
      intro i st ctrl st' hnot hev
      cases i with
      | nop | unreachable | ret | br _ | localGet _ | globalGet _ | i32Const _ =>
        simp only [byteEvalInstr] at hev
        first | (cases hev; rfl) | cases hev
      | drop | brIf _ | globalSet _ | i32Load _ _ | i32Load8U _ _
      | i32Store _ _ | i32Store8 _ _ | memoryCopy | i32Eqz | i32Eq | i32Ne
      | i32LtS | i32LtU | i32GtS | i32GtU | i32LeS | i32LeU | i32GeS | i32GeU
      | i32Add | i32Sub | i32Mul | i32And
      | i32Or | i32Xor | i32Shl | i32ShrS | i32ShrU | select =>
        simp only [byteEvalInstr] at hev
        repeat (first | (cases hev; rfl) | cases hev | split at hev)
      | localSet lidx | localTee lidx =>
        simp only [writtenLocalsInstr, List.contains_cons, List.contains_nil, Bool.or_false,
          Bool.not_eq_true'] at hnot
        simp only [byteEvalInstr] at hev
        cases hstk : st.stack with
        | nil => simp [hstk] at hev
        | cons v rest =>
          simp only [hstk, ByteEvalResult.ok.injEq] at hev
          rcases hev with ⟨_, rfl⟩
          have hne : (idx == lidx) = false := by
            cases h : (idx == lidx)
            · rfl
            · have : idx = lidx := eq_of_beq h
              subst this; simp at hnot
          simp [setAt, hne]
      | block _ body =>
        simp only [writtenLocalsInstr] at hnot
        simp only [byteEvalInstr] at hev
        cases hbody : byteEvalInstrs env fuel body st with
        | trap _ => simp [hbody] at hev
        | ok c s =>
          cases c with
          | normal => simp only [hbody, ByteEvalResult.ok.injEq] at hev; rcases hev with ⟨_, rfl⟩; exact ih.2 body st .normal s hnot hbody
          | ret => simp only [hbody, ByteEvalResult.ok.injEq] at hev; rcases hev with ⟨_, rfl⟩; exact ih.2 body st .ret s hnot hbody
          | br d =>
            cases d <;> (simp only [hbody, ByteEvalResult.ok.injEq] at hev; rcases hev with ⟨_, rfl⟩; exact ih.2 body st _ s hnot hbody)
      | loop bt body =>
        simp only [writtenLocalsInstr] at hnot
        simp only [byteEvalInstr] at hev
        cases hbody : byteEvalInstrs env fuel body st with
        | trap _ => simp [hbody] at hev
        | ok c s =>
          cases c with
          | normal => simp only [hbody, ByteEvalResult.ok.injEq] at hev; rcases hev with ⟨_, rfl⟩; exact ih.2 body st .normal s hnot hbody
          | ret => simp only [hbody, ByteEvalResult.ok.injEq] at hev; rcases hev with ⟨_, rfl⟩; exact ih.2 body st .ret s hnot hbody
          | br d =>
            cases d with
            | zero =>
              simp only [hbody] at hev
              have h1 := ih.2 body st (.br 0) s hnot hbody
              have h2 := ih.1 (.loop bt body) s ctrl st' hnot hev
              rw [h2, h1]
            | succ d' =>
              simp only [hbody, ByteEvalResult.ok.injEq] at hev
              rcases hev with ⟨_, rfl⟩
              exact ih.2 body st (.br (d' + 1)) s hnot hbody
      | ifElse _ t e =>
        simp only [writtenLocalsInstr, List.contains_append, Bool.not_or, Bool.and_eq_true] at hnot
        simp only [byteEvalInstr] at hev
        cases hstk : st.stack with
        | nil => simp [hstk] at hev
        | cons c rest =>
          simp only [hstk] at hev
          cases hcz : (c != 0) with
          | true =>
            simp only [hcz, ite_true] at hev
            cases hbody : byteEvalInstrs env fuel t { st with stack := rest } with
            | trap _ => simp [hbody] at hev
            | ok ctr s =>
              cases ctr with
              | normal => simp only [hbody, ByteEvalResult.ok.injEq] at hev; rcases hev with ⟨_, rfl⟩; exact ih.2 t { st with stack := rest } .normal s hnot.1 hbody
              | ret => simp only [hbody, ByteEvalResult.ok.injEq] at hev; rcases hev with ⟨_, rfl⟩; exact ih.2 t { st with stack := rest } .ret s hnot.1 hbody
              | br d => cases d <;> (simp only [hbody, ByteEvalResult.ok.injEq] at hev; rcases hev with ⟨_, rfl⟩; exact ih.2 t { st with stack := rest } _ s hnot.1 hbody)
          | false =>
            simp only [hcz, Bool.false_eq_true, ite_false] at hev
            cases hbody : byteEvalInstrs env fuel e { st with stack := rest } with
            | trap _ => simp [hbody] at hev
            | ok ctr s =>
              cases ctr with
              | normal => simp only [hbody, ByteEvalResult.ok.injEq] at hev; rcases hev with ⟨_, rfl⟩; exact ih.2 e { st with stack := rest } .normal s hnot.2 hbody
              | ret => simp only [hbody, ByteEvalResult.ok.injEq] at hev; rcases hev with ⟨_, rfl⟩; exact ih.2 e { st with stack := rest } .ret s hnot.2 hbody
              | br d => cases d <;> (simp only [hbody, ByteEvalResult.ok.injEq] at hev; rcases hev with ⟨_, rfl⟩; exact ih.2 e { st with stack := rest } _ s hnot.2 hbody)
      | call funcIdx =>
        simp only [byteEvalInstr] at hev
        repeat (first | (cases hev; rfl) | cases hev | split at hev)
    refine ⟨hInstr, ?_⟩
    intro is st ctrl st' hnot hev
    cases is with
    | nil =>
      simp only [byteEvalInstrs, ByteEvalResult.ok.injEq] at hev
      rcases hev with ⟨_, rfl⟩; rfl
    | cons i is =>
      simp only [writtenLocalsInstrs, List.contains_append, Bool.not_or, Bool.and_eq_true] at hnot
      simp only [byteEvalInstrs] at hev
      cases h1 : byteEvalInstr env fuel i st with
      | trap _ => simp [h1] at hev
      | ok c1 s1 =>
        cases c1 with
        | normal =>
          simp only [h1] at hev
          have hi := ih.1 i st .normal s1 hnot.1 h1
          have his := ih.2 is s1 ctrl st' hnot.2 hev
          rw [his, hi]
        | br d =>
          simp only [h1, ByteEvalResult.ok.injEq] at hev
          rcases hev with ⟨_, rfl⟩
          exact ih.1 i st (.br d) s1 hnot.1 h1
        | ret =>
          simp only [h1, ByteEvalResult.ok.injEq] at hev
          rcases hev with ⟨_, rfl⟩
          exact ih.1 i st .ret s1 hnot.1 h1

mutual
  /-- Abstract interpreter checking region frame-preservation over `ByteMem`. -/
  def checkRegionInstr (regions : List (Nat × Nat)) (gb : List (Nat × Nat × Nat))
      (env : ModuleEnv) (safePred : Nat → Bool) :
      Instr → AState → Option AOutcome
    | .nop, as => some ⟨some as, 0⟩
    | .unreachable, _ => some ⟨none, 0⟩
    | .ret, _ => some ⟨none, 0⟩
    | .br d, _ => some ⟨none, 1 <<< d⟩
    | .brIf d, as =>
      let (_, as') := as.pop
      some ⟨some as', 1 <<< d⟩
    | .drop, as =>
      let (_, as') := as.pop
      some ⟨some as', 0⟩
    | .select, as =>
      let (_, as1) := as.pop
      let (v2, as2) := as1.pop
      let (v1, as3) := as2.pop
      some ⟨some (as3.push (AVal.join v1 v2)), 0⟩
    | .localGet idx, as =>
      let (lo, hi) := as.getLocal idx
      some ⟨some (as.push (.localRef idx lo hi)), 0⟩
    | .localSet idx, as =>
      let (v, as1) := as.pop
      some ⟨some (as1.setLocal idx v.bounds), 0⟩
    | .localTee idx, as =>
      let (v, as1) := as.pop
      let (lo, hi) := v.bounds
      let as2 := as1.setLocal idx (lo, hi)
      some ⟨some (as2.push (.localRef idx lo hi)), 0⟩
    | .globalGet idx, as =>
      let av := match lookupGlobalBound gb idx with
        | some (lo, hi) => AVal.range lo hi
        | none => AVal.any
      some ⟨some (as.push av), 0⟩
    | .globalSet idx, as =>
      let (v, as1) := as.pop
      let (vlo, vhi) := v.bounds
      if gb.all (fun p => !(p.1 == idx) || (decide (p.2.1 ≤ vlo) && decide (vhi ≤ p.2.2))) then
        some ⟨some as1, 0⟩
      else
        none
    | .i32Const v, as =>
      some ⟨some (as.push (AVal.const v)), 0⟩
    | .i32Load _ _, as =>
      let (_, as1) := as.pop
      some ⟨some (as1.push AVal.any), 0⟩
    | .i32Load8U _ _, as =>
      let (_, as1) := as.pop
      some ⟨some (as1.push (.range 0 255)), 0⟩
    | .i32Store _ offset, as =>
      let (_, as1) := as.pop
      let (base, as2) := as1.pop
      if wordRegionDisjointB regions base offset then
        some ⟨some as2, 0⟩
      else
        none
    | .i32Store8 _ offset, as =>
      let (_, as1) := as.pop
      let (base, as2) := as1.pop
      if byteRegionDisjointB regions base offset then
        some ⟨some as2, 0⟩
      else
        none
    | .memoryCopy, as =>
      let (len, as1) := as.pop
      let (_, as2) := as1.pop
      let (dst, as3) := as2.pop
      if rangeRegionDisjointB regions dst len then
        some ⟨some as3, 0⟩
      else
        none
    | .i32Eqz, as =>
      let (_, as1) := as.pop
      some ⟨some (as1.push (.range 0 1)), 0⟩
    | .i32Eq, as | .i32Ne, as | .i32LtS, as | .i32GtS, as | .i32LeS, as | .i32GeS, as =>
      let (_, as1) := as.pop
      let (_, as2) := as1.pop
      some ⟨some (as2.push (.range 0 1)), 0⟩
    | .i32LtU, as =>
      let (b, as1) := as.pop
      let (a, as2) := as1.pop
      some ⟨some (as2.push (aCmpLtU a b)), 0⟩
    | .i32GtU, as =>
      let (b, as1) := as.pop
      let (a, as2) := as1.pop
      some ⟨some (as2.push (aCmpGtU a b)), 0⟩
    | .i32LeU, as =>
      let (b, as1) := as.pop
      let (a, as2) := as1.pop
      some ⟨some (as2.push (aCmpLeU a b)), 0⟩
    | .i32GeU, as =>
      let (b, as1) := as.pop
      let (a, as2) := as1.pop
      some ⟨some (as2.push (aCmpGeU a b)), 0⟩
    | .i32Add, as =>
      let (b, as1) := as.pop
      let (a, as2) := as1.pop
      some ⟨some (as2.push (aAdd a b)), 0⟩
    | .i32Sub, as =>
      let (b, as1) := as.pop
      let (a, as2) := as1.pop
      some ⟨some (as2.push (aSub a b)), 0⟩
    | .i32Mul, as =>
      let (b, as1) := as.pop
      let (a, as2) := as1.pop
      some ⟨some (as2.push (aMul a b)), 0⟩
    | .i32And, as =>
      let (b, as1) := as.pop
      let (a, as2) := as1.pop
      some ⟨some (as2.push (aAnd a b)), 0⟩
    | .i32Or, as | .i32Xor, as | .i32ShrS, as =>
      let (_, as1) := as.pop
      let (_, as2) := as1.pop
      some ⟨some (as2.push AVal.any), 0⟩
    | .i32Shl, as =>
      let (b, as1) := as.pop
      let (a, as2) := as1.pop
      some ⟨some (as2.push (aShl a b)), 0⟩
    | .i32ShrU, as =>
      let (b, as1) := as.pop
      let (a, as2) := as1.pop
      some ⟨some (as2.push (aShrU a b)), 0⟩
    | .block _ body, as =>
      match checkRegionInstrs regions gb env safePred body as with
      | none => none
      | some out =>
        let norm' := if (out.brMask &&& 1) != 0 then some AState.top else out.norm
        some ⟨norm', out.brMask >>> 1⟩
    | .loop _ body, as =>
      let w := writtenLocalsInstrs body
      let asLoop := as.havocLocals w
      match checkRegionInstrs regions gb env safePred body asLoop with
      | none => none
      | some out =>
        some ⟨out.norm, out.brMask >>> 1⟩
    | .ifElse _ thenBody elseBody, as =>
      let (c, as1) := as.pop
      let asT := refineTrue as1 c
      let asE := refineFalse as1 c
      match checkRegionInstrs regions gb env safePred thenBody asT,
            checkRegionInstrs regions gb env safePred elseBody asE with
      | some outT, some outE =>
        let brAll := outT.brMask ||| outE.brMask
        let norm' := if (brAll &&& 1) != 0 then some AState.top else joinOpt outT.norm outE.norm
        some ⟨norm', brAll >>> 1⟩
      | _, _ => none
    | .call funcIdx, as =>
      if safePred funcIdx then
        match env funcIdx with
        | some spec =>
          let as1 := as.popN spec.numParams
          let as2 := as1.pushManyAny spec.numResults
          some ⟨some as2, 0⟩
        | none => none
      else
        none

  def checkRegionInstrs (regions : List (Nat × Nat)) (gb : List (Nat × Nat × Nat))
      (env : ModuleEnv) (safePred : Nat → Bool) :
      List Instr → AState → Option AOutcome
    | [], as => some ⟨some as, 0⟩
    | i :: is, as =>
      match checkRegionInstr regions gb env safePred i as with
      | none => none
      | some out1 =>
        match out1.norm with
        | none => some out1
        | some as1 =>
          match checkRegionInstrs regions gb env safePred is as1 with
          | none => none
          | some out2 => some ⟨out2.norm, out1.brMask ||| out2.brMask⟩
end

/-- Check a single function `fidx` for region frame-preservation over `ByteMem`. -/
def checkRegionFunc (regions : List (Nat × Nat)) (gb : List (Nat × Nat × Nat))
    (env : ModuleEnv) (safePred : Nat → Bool) (fidx : Nat) : Bool :=
  match env fidx with
  | none => false
  | some spec =>
    match Decode.decodeBody spec.rawBytes with
    | none => false
    | some body =>
      let initState : AState := { locals := [], stack := some [] }
      (checkRegionInstrs regions gb env safePred body.instrs initState).isSome

/-- Check an entire list of functions for region frame-preservation over `ByteMem`. -/
def checkRegionSafeList (regions : List (Nat × Nat)) (gb : List (Nat × Nat × Nat))
    (env : ModuleEnv) (safeList : List Nat) : Bool :=
  let safePred := fun f => safeList.contains f
  safeList.all (checkRegionFunc regions gb env safePred)

private theorem satByte_with_stack {as : AState} {st : ByteState} {s : List UInt32}
    (hst : st.stack = s) (h : as.satByte st) : as.sat { byteToDummyState st with stack := s } := by
  unfold AState.satByte at h
  unfold byteToDummyState at h ⊢
  rw [hst] at h; exact h

/-- Master inductive soundness proof for `checkRegionInstr` / `checkRegionInstrs` over `ByteMem`. -/
theorem regionEval_sound
    (regions : List (Nat × Nat)) (gb : List (Nat × Nat × Nat))
    (env : ModuleEnv) (safePred : Nat → Bool)
    (hSafe : ∀ fidx, safePred fidx = true → checkRegionFunc regions gb env safePred fidx = true) :
    ∀ fuel,
      (∀ i as out st ctrl st',
        as.satByte st → GlobalsSat gb st.globals →
        checkRegionInstr regions gb env safePred i as = some out →
        byteEvalInstr env fuel i st = .ok ctrl st' →
        ByteMemSafeTransition regions st.mem st'.mem ∧ GlobalsSat gb st'.globals ∧ OutcomeSatByte out ctrl st') ∧
      (∀ is as out st ctrl st',
        as.satByte st → GlobalsSat gb st.globals →
        checkRegionInstrs regions gb env safePred is as = some out →
        byteEvalInstrs env fuel is st = .ok ctrl st' →
        ByteMemSafeTransition regions st.mem st'.mem ∧ GlobalsSat gb st'.globals ∧ OutcomeSatByte out ctrl st') := by
  intro fuel
  induction fuel with
  | zero =>
    constructor
    · intro _ _ _ _ _ _ _ _ _ hev; simp [byteEvalInstr] at hev
    · intro _ _ _ _ _ _ _ _ _ hev; simp [byteEvalInstrs] at hev
  | succ fuel ih =>
    have hInstr : ∀ i as out st ctrl st',
        as.satByte st → GlobalsSat gb st.globals →
        checkRegionInstr regions gb env safePred i as = some out →
        byteEvalInstr env (fuel + 1) i st = .ok ctrl st' →
        ByteMemSafeTransition regions st.mem st'.mem ∧ GlobalsSat gb st'.globals ∧ OutcomeSatByte out ctrl st' := by
      intro i as out st ctrl st' has hgb hchk hev
      cases i with
      | nop =>
        simp only [checkRegionInstr, Option.some.injEq] at hchk; subst hchk
        simp only [byteEvalInstr, ByteEvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
        exact ⟨ByteMemSafeTransition.refl _ _, hgb, ⟨as, rfl, has⟩⟩
      | unreachable =>
        simp [byteEvalInstr] at hev
      | ret =>
        simp only [checkRegionInstr, Option.some.injEq] at hchk; subst hchk
        simp only [byteEvalInstr, ByteEvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
        exact ⟨ByteMemSafeTransition.refl _ _, hgb, trivial⟩
      | br d =>
        simp only [checkRegionInstr, Option.some.injEq] at hchk; subst hchk
        simp only [byteEvalInstr, ByteEvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
        exact ⟨ByteMemSafeTransition.refl _ _, hgb, bit_one_shl d⟩
      | brIf d =>
        simp only [checkRegionInstr, Option.some.injEq] at hchk; subst hchk
        simp only [byteEvalInstr] at hev
        cases hstk : st.stack with
        | nil => simp [hstk] at hev
        | cons c rest =>
          simp only [hstk] at hev
          have ⟨_, hpop⟩ := AState.sat_pop (satByte_with_stack hstk has)
          split at hev
          · simp only [ByteEvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
            exact ⟨ByteMemSafeTransition.refl _ _, hgb, bit_one_shl d⟩
          · simp only [ByteEvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
            exact ⟨ByteMemSafeTransition.refl _ _, hgb, ⟨as.pop.2, rfl, hpop⟩⟩
      | drop =>
        simp only [checkRegionInstr, Option.some.injEq] at hchk; subst hchk
        simp only [byteEvalInstr] at hev
        cases hstk : st.stack with
        | nil => simp [hstk] at hev
        | cons v rest =>
          simp only [hstk, ByteEvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
          have ⟨_, hpop⟩ := AState.sat_pop (satByte_with_stack hstk has)
          exact ⟨ByteMemSafeTransition.refl _ _, hgb, ⟨as.pop.2, rfl, hpop⟩⟩
      | select =>
        simp only [checkRegionInstr, Option.some.injEq] at hchk; subst hchk
        simp only [byteEvalInstr] at hev
        cases hstk : st.stack with
        | nil => simp [hstk] at hev
        | cons c rest1 =>
          cases rest1 with
          | nil => simp [hstk] at hev
          | cons v2 rest2 =>
            cases rest2 with
            | nil => simp [hstk] at hev
            | cons v1 rest =>
              simp only [hstk, ByteEvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
              have ⟨_, hp1⟩ := AState.sat_pop (satByte_with_stack hstk has)
              have ⟨hv2, hp2⟩ := AState.sat_pop hp1
              have ⟨hv1, hp3⟩ := AState.sat_pop hp2
              have hres : AVal.sat st.locals (AVal.join as.pop.2.pop.2.pop.1 as.pop.2.pop.1)
                  (if (c != 0) = true then v1 else v2) := by
                split
                · exact AVal.sat_join_left hv1
                · exact AVal.sat_join_right hv2
              exact ⟨ByteMemSafeTransition.refl _ _, hgb, ⟨_, rfl, AState.sat_push hp3 hres⟩⟩
      | localGet idx =>
        simp only [checkRegionInstr, Option.some.injEq] at hchk; subst hchk
        simp only [byteEvalInstr, ByteEvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
        have hb := AState.sat_getLocal has idx
        have hv : AVal.sat st.locals (.localRef idx (as.getLocal idx).1 (as.getLocal idx).2) (st.locals idx) :=
          ⟨rfl, hb.1, hb.2⟩
        exact ⟨ByteMemSafeTransition.refl _ _, hgb, ⟨_, rfl, AState.sat_push has hv⟩⟩
      | localSet idx =>
        simp only [checkRegionInstr, Option.some.injEq] at hchk; subst hchk
        simp only [byteEvalInstr] at hev
        cases hstk : st.stack with
        | nil => simp [hstk] at hev
        | cons v rest =>
          simp only [hstk, ByteEvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
          have ⟨hv, hp⟩ := AState.sat_pop (satByte_with_stack hstk has)
          exact ⟨ByteMemSafeTransition.refl _ _, hgb, ⟨_, rfl, AState.sat_setLocal hp (AVal.sat_bounds hv)⟩⟩
      | localTee idx =>
        simp only [checkRegionInstr, Option.some.injEq] at hchk; subst hchk
        simp only [byteEvalInstr] at hev
        cases hstk : st.stack with
        | nil => simp [hstk] at hev
        | cons v rest =>
          simp only [hstk, ByteEvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
          have ⟨hv, hp⟩ := AState.sat_pop (satByte_with_stack hstk has)
          have hbd := AVal.sat_bounds hv
          have hset := AState.sat_setLocal (idx := idx) hp hbd
          have hvref : AVal.sat (setAt st.locals idx v)
              (.localRef idx as.pop.1.bounds.1 as.pop.1.bounds.2) v := by
            simp only [AVal.sat, setAt, beq_self_eq_true, ite_true]
            exact ⟨trivial, hbd.1, hbd.2⟩
          exact ⟨ByteMemSafeTransition.refl _ _, hgb, ⟨_, rfl, AState.sat_push hset hvref⟩⟩
      | globalGet idx =>
        simp only [checkRegionInstr, Option.some.injEq] at hchk; subst hchk
        simp only [byteEvalInstr, ByteEvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
        exact ⟨ByteMemSafeTransition.refl _ _, hgb, ⟨_, rfl, AState.sat_push has (globalGet_sound hgb idx)⟩⟩
      | globalSet idx =>
        simp only [checkRegionInstr] at hchk
        split at hchk
        · rename_i hball
          simp only [Option.some.injEq] at hchk; subst hchk
          simp only [byteEvalInstr] at hev
          cases hstk : st.stack with
          | nil => simp [hstk] at hev
          | cons v rest =>
            simp only [hstk, ByteEvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
            have ⟨hv, hp⟩ := AState.sat_pop (satByte_with_stack hstk has)
            have hgb' := globalSet_sound hgb (AVal.sat_bounds hv) hball
            exact ⟨ByteMemSafeTransition.refl _ _, hgb', ⟨_, rfl, hp⟩⟩
        · cases hchk
      | i32Const v =>
        simp only [checkRegionInstr, Option.some.injEq] at hchk; subst hchk
        simp only [byteEvalInstr, ByteEvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
        exact ⟨ByteMemSafeTransition.refl _ _, hgb, ⟨_, rfl, AState.sat_push has (AVal.sat_const _ _)⟩⟩
      | i32Load _ offset =>
        simp only [checkRegionInstr, Option.some.injEq] at hchk; subst hchk
        simp only [byteEvalInstr] at hev
        cases hstk : st.stack with
        | nil => simp [hstk] at hev
        | cons base rest =>
          simp only [hstk] at hev
          cases hea : effectiveAddr base offset with
          | none => simp [hea] at hev
          | some ea =>
            simp only [hea] at hev
            cases hld : st.mem.load32 ea with
            | none => simp [hld] at hev
            | some v =>
              simp only [hld, ByteEvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
              have ⟨_, hp⟩ := AState.sat_pop (satByte_with_stack hstk has)
              exact ⟨ByteMemSafeTransition.refl _ _, hgb, ⟨_, rfl, AState.sat_push hp (AVal.sat_any _ _)⟩⟩
      | i32Load8U _ offset =>
        simp only [checkRegionInstr, Option.some.injEq] at hchk; subst hchk
        simp only [byteEvalInstr] at hev
        cases hstk : st.stack with
        | nil => simp [hstk] at hev
        | cons base rest =>
          simp only [hstk] at hev
          cases hea : effectiveAddr base offset with
          | none => simp [hea] at hev
          | some ea =>
            simp only [hea] at hev
            cases hld : st.mem.load8U ea with
            | none => simp [hld] at hev
            | some v =>
              simp only [hld, ByteEvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
              have ⟨_, hp⟩ := AState.sat_pop (satByte_with_stack hstk has)
              have hv8 : AVal.sat st.locals (.range 0 255) v := by
                unfold ByteMem.load8U at hld
                split at hld
                · simp only [Option.some.injEq] at hld; subst hld
                  have hlt := (st.mem.read8 ea).toNat_lt
                  simp only [AVal.sat, UInt8.toNat_toUInt32]
                  omega
                · cases hld
              exact ⟨ByteMemSafeTransition.refl _ _, hgb, ⟨_, rfl, AState.sat_push hp hv8⟩⟩
      | i32Store _ offset =>
        simp only [checkRegionInstr] at hchk
        split at hchk
        · rename_i hdisjB
          simp only [Option.some.injEq] at hchk; subst hchk
          simp only [byteEvalInstr] at hev
          cases hstk : st.stack with
          | nil => simp [hstk] at hev
          | cons val rest1 =>
            cases rest1 with
            | nil => simp [hstk] at hev
            | cons base rest =>
              simp only [hstk] at hev
              cases hea : effectiveAddr base offset with
              | none => simp [hea] at hev
              | some ea =>
                simp only [hea] at hev
                cases hst32 : st.mem.store32 ea val with
                | none => simp [hst32] at hev
                | some mem' =>
                  simp only [hst32, ByteEvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
                  have ⟨_, hp1⟩ := AState.sat_pop (satByte_with_stack hstk has)
                  have ⟨hbase, hp2⟩ := AState.sat_pop hp1
                  have ⟨hnoWrap, hdisj⟩ := wordRegionDisjointB_sound hbase hea hdisjB
                  exact ⟨byteStore32_safe hnoWrap hdisj hst32, hgb, ⟨_, rfl, hp2⟩⟩
        · cases hchk
      | i32Store8 _ offset =>
        simp only [checkRegionInstr] at hchk
        split at hchk
        · rename_i hdisjB
          simp only [Option.some.injEq] at hchk; subst hchk
          simp only [byteEvalInstr] at hev
          cases hstk : st.stack with
          | nil => simp [hstk] at hev
          | cons val rest1 =>
            cases rest1 with
            | nil => simp [hstk] at hev
            | cons base rest =>
              simp only [hstk] at hev
              cases hea : effectiveAddr base offset with
              | none => simp [hea] at hev
              | some ea =>
                simp only [hea] at hev
                cases hst8 : st.mem.store8 ea val with
                | none => simp [hst8] at hev
                | some mem' =>
                  simp only [hst8, ByteEvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
                  have ⟨_, hp1⟩ := AState.sat_pop (satByte_with_stack hstk has)
                  have ⟨hbase, hp2⟩ := AState.sat_pop hp1
                  have hdisj := byteRegionDisjointB_sound hbase hea hdisjB
                  exact ⟨byteStore8_safe hdisj hst8, hgb, ⟨_, rfl, hp2⟩⟩
        · cases hchk
      | memoryCopy =>
        simp only [checkRegionInstr] at hchk
        split at hchk
        · rename_i hdisjB
          simp only [Option.some.injEq] at hchk; subst hchk
          simp only [byteEvalInstr] at hev
          cases hstk : st.stack with
          | nil => simp [hstk] at hev
          | cons len rest1 =>
            cases rest1 with
            | nil => simp [hstk] at hev
            | cons src rest2 =>
              cases rest2 with
              | nil => simp [hstk] at hev
              | cons dst rest =>
                simp only [hstk] at hev
                cases hcp : st.mem.copyBytes dst src len with
                | none => simp [hcp] at hev
                | some mem' =>
                  simp only [hcp, ByteEvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
                  have ⟨hlen, hp1⟩ := AState.sat_pop (satByte_with_stack hstk has)
                  have ⟨_, hp2⟩ := AState.sat_pop hp1
                  have ⟨hdst, hp3⟩ := AState.sat_pop hp2
                  have hdisj := rangeRegionDisjointB_sound hdst hlen hdisjB
                  exact ⟨byteCopyBytes_safe hdisj hcp, hgb, ⟨_, rfl, hp3⟩⟩
        · cases hchk
      | i32Eqz =>
        simp only [checkRegionInstr, Option.some.injEq] at hchk; subst hchk
        simp only [byteEvalInstr] at hev
        cases hstk : st.stack with
        | nil => simp [hstk] at hev
        | cons a rest =>
          simp only [hstk, ByteEvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
          have ⟨_, hp⟩ := AState.sat_pop (satByte_with_stack hstk has)
          exact ⟨ByteMemSafeTransition.refl _ _, hgb, ⟨_, rfl, AState.sat_push hp (boolToU32_sat_01 _ _)⟩⟩
      | i32Eq | i32Ne | i32LtS | i32GtS | i32LeS | i32GeS =>
        simp only [checkRegionInstr, Option.some.injEq] at hchk; subst hchk
        simp only [byteEvalInstr] at hev
        cases hstk : st.stack with
        | nil => simp [hstk] at hev
        | cons b rest1 =>
          cases rest1 with
          | nil => simp [hstk] at hev
          | cons a rest =>
            simp only [hstk, ByteEvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
            have ⟨_, hp1⟩ := AState.sat_pop (satByte_with_stack hstk has)
            have ⟨_, hp2⟩ := AState.sat_pop hp1
            exact ⟨ByteMemSafeTransition.refl _ _, hgb, ⟨_, rfl, AState.sat_push hp2 (boolToU32_sat_01 _ _)⟩⟩
      | i32LtU =>
        simp only [checkRegionInstr, Option.some.injEq] at hchk; subst hchk
        simp only [byteEvalInstr] at hev
        cases hstk : st.stack with
        | nil => simp [hstk] at hev
        | cons b rest1 =>
          cases rest1 with
          | nil => simp [hstk] at hev
          | cons a rest =>
            simp only [hstk, ByteEvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
            have ⟨hb, hp1⟩ := AState.sat_pop (satByte_with_stack hstk has)
            have ⟨ha, hp2⟩ := AState.sat_pop hp1
            exact ⟨ByteMemSafeTransition.refl _ _, hgb, ⟨_, rfl, AState.sat_push hp2 (aCmpLtU_sound ha hb)⟩⟩
      | i32GtU =>
        simp only [checkRegionInstr, Option.some.injEq] at hchk; subst hchk
        simp only [byteEvalInstr] at hev
        cases hstk : st.stack with
        | nil => simp [hstk] at hev
        | cons b rest1 =>
          cases rest1 with
          | nil => simp [hstk] at hev
          | cons a rest =>
            simp only [hstk, ByteEvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
            have ⟨hb, hp1⟩ := AState.sat_pop (satByte_with_stack hstk has)
            have ⟨ha, hp2⟩ := AState.sat_pop hp1
            exact ⟨ByteMemSafeTransition.refl _ _, hgb, ⟨_, rfl, AState.sat_push hp2 (aCmpGtU_sound ha hb)⟩⟩
      | i32LeU =>
        simp only [checkRegionInstr, Option.some.injEq] at hchk; subst hchk
        simp only [byteEvalInstr] at hev
        cases hstk : st.stack with
        | nil => simp [hstk] at hev
        | cons b rest1 =>
          cases rest1 with
          | nil => simp [hstk] at hev
          | cons a rest =>
            simp only [hstk, ByteEvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
            have ⟨hb, hp1⟩ := AState.sat_pop (satByte_with_stack hstk has)
            have ⟨ha, hp2⟩ := AState.sat_pop hp1
            exact ⟨ByteMemSafeTransition.refl _ _, hgb, ⟨_, rfl, AState.sat_push hp2 (aCmpLeU_sound ha hb)⟩⟩
      | i32GeU =>
        simp only [checkRegionInstr, Option.some.injEq] at hchk; subst hchk
        simp only [byteEvalInstr] at hev
        cases hstk : st.stack with
        | nil => simp [hstk] at hev
        | cons b rest1 =>
          cases rest1 with
          | nil => simp [hstk] at hev
          | cons a rest =>
            simp only [hstk, ByteEvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
            have ⟨hb, hp1⟩ := AState.sat_pop (satByte_with_stack hstk has)
            have ⟨ha, hp2⟩ := AState.sat_pop hp1
            exact ⟨ByteMemSafeTransition.refl _ _, hgb, ⟨_, rfl, AState.sat_push hp2 (aCmpGeU_sound ha hb)⟩⟩
      | i32Add =>
        simp only [checkRegionInstr, Option.some.injEq] at hchk; subst hchk
        simp only [byteEvalInstr] at hev
        cases hstk : st.stack with
        | nil => simp [hstk] at hev
        | cons b rest1 =>
          cases rest1 with
          | nil => simp [hstk] at hev
          | cons a rest =>
            simp only [hstk, ByteEvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
            have ⟨hb, hp1⟩ := AState.sat_pop (satByte_with_stack hstk has)
            have ⟨ha, hp2⟩ := AState.sat_pop hp1
            exact ⟨ByteMemSafeTransition.refl _ _, hgb, ⟨_, rfl, AState.sat_push hp2 (aAdd_sound ha hb)⟩⟩
      | i32Sub =>
        simp only [checkRegionInstr, Option.some.injEq] at hchk; subst hchk
        simp only [byteEvalInstr] at hev
        cases hstk : st.stack with
        | nil => simp [hstk] at hev
        | cons b rest1 =>
          cases rest1 with
          | nil => simp [hstk] at hev
          | cons a rest =>
            simp only [hstk, ByteEvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
            have ⟨hb, hp1⟩ := AState.sat_pop (satByte_with_stack hstk has)
            have ⟨ha, hp2⟩ := AState.sat_pop hp1
            exact ⟨ByteMemSafeTransition.refl _ _, hgb, ⟨_, rfl, AState.sat_push hp2 (aSub_sound ha hb)⟩⟩
      | i32Mul =>
        simp only [checkRegionInstr, Option.some.injEq] at hchk; subst hchk
        simp only [byteEvalInstr] at hev
        cases hstk : st.stack with
        | nil => simp [hstk] at hev
        | cons b rest1 =>
          cases rest1 with
          | nil => simp [hstk] at hev
          | cons a rest =>
            simp only [hstk, ByteEvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
            have ⟨hb, hp1⟩ := AState.sat_pop (satByte_with_stack hstk has)
            have ⟨ha, hp2⟩ := AState.sat_pop hp1
            exact ⟨ByteMemSafeTransition.refl _ _, hgb, ⟨_, rfl, AState.sat_push hp2 (aMul_sound ha hb)⟩⟩
      | i32And =>
        simp only [checkRegionInstr, Option.some.injEq] at hchk; subst hchk
        simp only [byteEvalInstr] at hev
        cases hstk : st.stack with
        | nil => simp [hstk] at hev
        | cons b rest1 =>
          cases rest1 with
          | nil => simp [hstk] at hev
          | cons a rest =>
            simp only [hstk, ByteEvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
            have ⟨hb, hp1⟩ := AState.sat_pop (satByte_with_stack hstk has)
            have ⟨ha, hp2⟩ := AState.sat_pop hp1
            exact ⟨ByteMemSafeTransition.refl _ _, hgb, ⟨_, rfl, AState.sat_push hp2 (aAnd_sound ha hb)⟩⟩
      | i32Or | i32Xor | i32ShrS =>
        simp only [checkRegionInstr, Option.some.injEq] at hchk; subst hchk
        simp only [byteEvalInstr] at hev
        cases hstk : st.stack with
        | nil => simp [hstk] at hev
        | cons b rest1 =>
          cases rest1 with
          | nil => simp [hstk] at hev
          | cons a rest =>
            simp only [hstk, ByteEvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
            have ⟨_, hp1⟩ := AState.sat_pop (satByte_with_stack hstk has)
            have ⟨_, hp2⟩ := AState.sat_pop hp1
            exact ⟨ByteMemSafeTransition.refl _ _, hgb, ⟨_, rfl, AState.sat_push hp2 (AVal.sat_any _ _)⟩⟩
      | i32Shl =>
        simp only [checkRegionInstr, Option.some.injEq] at hchk; subst hchk
        simp only [byteEvalInstr] at hev
        cases hstk : st.stack with
        | nil => simp [hstk] at hev
        | cons b rest1 =>
          cases rest1 with
          | nil => simp [hstk] at hev
          | cons a rest =>
            simp only [hstk, ByteEvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
            have ⟨hb, hp1⟩ := AState.sat_pop (satByte_with_stack hstk has)
            have ⟨ha, hp2⟩ := AState.sat_pop hp1
            exact ⟨ByteMemSafeTransition.refl _ _, hgb, ⟨_, rfl, AState.sat_push hp2 (aShl_sound ha hb)⟩⟩
      | i32ShrU =>
        simp only [checkRegionInstr, Option.some.injEq] at hchk; subst hchk
        simp only [byteEvalInstr] at hev
        cases hstk : st.stack with
        | nil => simp [hstk] at hev
        | cons b rest1 =>
          cases rest1 with
          | nil => simp [hstk] at hev
          | cons a rest =>
            simp only [hstk, ByteEvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
            have ⟨hb, hp1⟩ := AState.sat_pop (satByte_with_stack hstk has)
            have ⟨ha, hp2⟩ := AState.sat_pop hp1
            exact ⟨ByteMemSafeTransition.refl _ _, hgb, ⟨_, rfl, AState.sat_push hp2 (aShrU_sound ha hb)⟩⟩
      | block _ body =>
        simp only [checkRegionInstr] at hchk
        cases hcb : checkRegionInstrs regions gb env safePred body as with
        | none => simp [hcb] at hchk
        | some outB =>
          simp only [hcb, Option.some.injEq] at hchk; subst hchk
          simp only [byteEvalInstr] at hev
          cases hbody : byteEvalInstrs env fuel body st with
          | trap _ => simp [hbody] at hev
          | ok c s =>
            have ⟨hm, hgb', hout⟩ := ih.2 body as outB st c s has hgb hcb hbody
            cases c with
            | normal =>
              simp only [hbody, ByteEvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
              refine ⟨hm, hgb', ?_⟩
              simp only [OutcomeSatByte, OutcomeSat] at hout ⊢
              split
              · exact ⟨AState.top, rfl, AState.sat_top _⟩
              · exact hout
            | ret =>
              simp only [hbody, ByteEvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
              exact ⟨hm, hgb', trivial⟩
            | br d =>
              cases d with
              | zero =>
                simp only [hbody, ByteEvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
                refine ⟨hm, hgb', ?_⟩
                simp only [OutcomeSatByte, OutcomeSat] at hout ⊢
                rw [bit0_ne_zero hout]; simp only [ite_true]
                exact ⟨AState.top, rfl, AState.sat_top _⟩
              | succ d' =>
                simp only [hbody, ByteEvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
                exact ⟨hm, hgb', bit_shr_succ hout⟩
      | loop bt body =>
        simp only [checkRegionInstr] at hchk
        cases hcb : checkRegionInstrs regions gb env safePred body (as.havocLocals (writtenLocalsInstrs body)) with
        | none => simp [hcb] at hchk
        | some outB =>
          simp only [hcb, Option.some.injEq] at hchk; subst hchk
          simp only [byteEvalInstr] at hev
          have hasLoop : (as.havocLocals (writtenLocalsInstrs body)).satByte st :=
            AState.sat_havocLocals (writtenLocalsInstrs body) has
          cases hbody : byteEvalInstrs env fuel body st with
          | trap _ => simp [hbody] at hev
          | ok c s =>
            have ⟨hm, hgb', hout⟩ :=
              ih.2 body (as.havocLocals (writtenLocalsInstrs body)) outB st c s hasLoop hgb hcb hbody
            cases c with
            | normal =>
              simp only [hbody, ByteEvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
              exact ⟨hm, hgb', hout⟩
            | ret =>
              simp only [hbody, ByteEvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
              exact ⟨hm, hgb', trivial⟩
            | br d =>
              cases d with
              | zero =>
                simp only [hbody] at hev
                have hasLoop' : (as.havocLocals (writtenLocalsInstrs body)).satByte s :=
                  AState.sat_havocLocals_step hasLoop (fun idx hnot =>
                    (byteEval_preserves_unwritten env idx fuel).2 body st (.br 0) s hnot hbody)
                have hchkLoop : checkRegionInstr regions gb env safePred (.loop bt body)
                    (as.havocLocals (writtenLocalsInstrs body)) =
                    some ⟨outB.norm, outB.brMask >>> 1⟩ := by
                  have hhavocIdem : (as.havocLocals (writtenLocalsInstrs body)).havocLocals (writtenLocalsInstrs body) =
                      as.havocLocals (writtenLocalsInstrs body) := by
                    simp only [AState.havocLocals, List.filter_filter, Bool.and_self]
                  simp only [checkRegionInstr, hhavocIdem, hcb]
                have ⟨hm2, hgb2, hout2⟩ :=
                  ih.1 (.loop bt body) (as.havocLocals (writtenLocalsInstrs body))
                    ⟨outB.norm, outB.brMask >>> 1⟩ s ctrl st'
                    hasLoop' hgb' hchkLoop hev
                exact ⟨ByteMemSafeTransition.trans hm hm2, hgb2, hout2⟩
              | succ d' =>
                simp only [hbody, ByteEvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
                exact ⟨hm, hgb', bit_shr_succ hout⟩
      | ifElse _ thenBody elseBody =>
        simp only [checkRegionInstr] at hchk
        cases hct : checkRegionInstrs regions gb env safePred thenBody (refineTrue as.pop.2 as.pop.1) with
        | none => simp [hct] at hchk
        | some outT =>
          cases hce : checkRegionInstrs regions gb env safePred elseBody (refineFalse as.pop.2 as.pop.1) with
          | none => simp [hct, hce] at hchk
          | some outE =>
            simp only [hct, hce, Option.some.injEq] at hchk; subst hchk
            simp only [byteEvalInstr] at hev
            cases hstk : st.stack with
            | nil => simp [hstk] at hev
            | cons c rest =>
              simp only [hstk] at hev
              have ⟨hc, hp⟩ := AState.sat_pop (satByte_with_stack hstk has)
              cases hcz : (c != 0) with
              | true =>
                simp only [hcz, ite_true] at hev
                have hasT : (refineTrue as.pop.2 as.pop.1).satByte { st with stack := rest } :=
                  refineTrue_sound hp hc hcz
                cases hbody : byteEvalInstrs env fuel thenBody { st with stack := rest } with
                | trap _ => simp [hbody] at hev
                | ok ctr s =>
                  have ⟨hm, hgb', hout⟩ := ih.2 thenBody _ outT { st with stack := rest } ctr s hasT hgb hct hbody
                  cases ctr with
                  | normal =>
                    simp only [hbody, ByteEvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
                    refine ⟨hm, hgb', ?_⟩
                    simp only [OutcomeSatByte, OutcomeSat] at hout ⊢
                    rcases hout with ⟨a, ha, hsa⟩
                    split
                    · exact ⟨AState.top, rfl, AState.sat_top _⟩
                    · exact joinOpt_sat_left ha hsa
                  | ret =>
                    simp only [hbody, ByteEvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
                    exact ⟨hm, hgb', trivial⟩
                  | br d =>
                    cases d with
                    | zero =>
                      simp only [hbody, ByteEvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
                      refine ⟨hm, hgb', ?_⟩
                      simp only [OutcomeSatByte, OutcomeSat] at hout ⊢
                      rw [bit0_ne_zero (bit_or_left hout)]; simp only [ite_true]
                      exact ⟨AState.top, rfl, AState.sat_top _⟩
                    | succ d' =>
                      simp only [hbody, ByteEvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
                      exact ⟨hm, hgb', bit_shr_succ (bit_or_left hout)⟩
              | false =>
                simp only [hcz, Bool.false_eq_true, ite_false] at hev
                have hasE : (refineFalse as.pop.2 as.pop.1).satByte { st with stack := rest } :=
                  refineFalse_sound hp hc hcz
                cases hbody : byteEvalInstrs env fuel elseBody { st with stack := rest } with
                | trap _ => simp [hbody] at hev
                | ok ctr s =>
                  have ⟨hm, hgb', hout⟩ := ih.2 elseBody _ outE { st with stack := rest } ctr s hasE hgb hce hbody
                  cases ctr with
                  | normal =>
                    simp only [hbody, ByteEvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
                    refine ⟨hm, hgb', ?_⟩
                    simp only [OutcomeSatByte, OutcomeSat] at hout ⊢
                    rcases hout with ⟨b, hb, hsb⟩
                    split
                    · exact ⟨AState.top, rfl, AState.sat_top _⟩
                    · exact joinOpt_sat_right hb hsb
                  | ret =>
                    simp only [hbody, ByteEvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
                    exact ⟨hm, hgb', trivial⟩
                  | br d =>
                    cases d with
                    | zero =>
                      simp only [hbody, ByteEvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
                      refine ⟨hm, hgb', ?_⟩
                      simp only [OutcomeSatByte, OutcomeSat] at hout ⊢
                      rw [bit0_ne_zero (bit_or_right hout)]; simp only [ite_true]
                      exact ⟨AState.top, rfl, AState.sat_top _⟩
                    | succ d' =>
                      simp only [hbody, ByteEvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
                      exact ⟨hm, hgb', bit_shr_succ (bit_or_right hout)⟩
      | call funcIdx =>
        simp only [checkRegionInstr] at hchk
        cases hsp : safePred funcIdx with
        | false => simp [hsp] at hchk
        | true =>
          simp only [hsp, ite_true] at hchk
          cases henv : env funcIdx with
          | none => simp [henv] at hchk
          | some spec =>
            simp only [henv, Option.some.injEq] at hchk; subst hchk
            simp only [byteEvalInstr, henv] at hev
            cases hdec : Decode.decodeBody spec.rawBytes with
            | none => simp [hdec] at hev
            | some body =>
              simp only [hdec] at hev
              cases hpop : popArgs spec.numParams st.stack with
              | none => simp [hpop] at hev
              | some p =>
                rcases p with ⟨args, callerStack⟩
                simp only [hpop] at hev
                have hcf := hSafe funcIdx hsp
                simp only [checkRegionFunc, henv, hdec, Option.isSome_iff_exists] at hcf
                rcases hcf with ⟨outCallee, hchkCallee⟩
                have hCalleeInit : ({ locals := [], stack := some [] } : AState).satByte
                    { locals := initLocals args, globals := st.globals, mem := st.mem, stack := [] } :=
                  ⟨fun _ h => (by cases h), StackSat.nil⟩
                cases hevC : byteEvalInstrs env fuel body.instrs
                    { locals := initLocals args, globals := st.globals, mem := st.mem, stack := [] } with
                | trap _ => simp [hevC] at hev
                | ok ctr resSt =>
                  cases ctr with
                  | br _ => simp [hevC] at hev
                  | normal | ret =>
                    simp only [hevC] at hev
                    cases htake : takeResults spec.numResults resSt.stack with
                    | none => simp [htake] at hev
                    | some retVals =>
                      simp only [htake, ByteEvalResult.ok.injEq] at hev
                      rcases hev with ⟨rfl, rfl⟩
                      have ⟨hm, hgb', _⟩ :=
                        ih.2 body.instrs { locals := [], stack := some [] } outCallee
                          { locals := initLocals args, globals := st.globals, mem := st.mem, stack := [] }
                          _ resSt hCalleeInit hgb hchkCallee hevC
                      have hpopSat := AState.sat_popN has hpop
                      have hpushSat := AState.sat_pushManyAny hpopSat (takeResults_length htake)
                      exact ⟨hm, hgb', ⟨_, rfl, hpushSat⟩⟩
    refine ⟨hInstr, ?_⟩
    intro is as out st ctrl st' has hgb hchk hev
    cases is with
    | nil =>
      simp only [checkRegionInstrs, Option.some.injEq] at hchk; subst hchk
      simp only [byteEvalInstrs, ByteEvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
      exact ⟨ByteMemSafeTransition.refl _ _, hgb, ⟨as, rfl, has⟩⟩
    | cons i is =>
      simp only [checkRegionInstrs] at hchk
      cases hc1 : checkRegionInstr regions gb env safePred i as with
      | none => simp [hc1] at hchk
      | some out1 =>
        simp only [hc1] at hchk
        simp only [byteEvalInstrs] at hev
        cases hev1 : byteEvalInstr env fuel i st with
        | trap _ => simp [hev1] at hev
        | ok c1 s1 =>
          have ⟨hm1, hgb1, hout1⟩ := ih.1 i as out1 st c1 s1 has hgb hc1 hev1
          cases hn1 : out1.norm with
          | none =>
            simp only [hn1, Option.some.injEq] at hchk; subst hchk
            cases c1 with
            | normal =>
              simp only [OutcomeSatByte, OutcomeSat, hn1] at hout1
              rcases hout1 with ⟨_, hcontra, _⟩; cases hcontra
            | br d =>
              simp only [hev1, ByteEvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
              exact ⟨hm1, hgb1, hout1⟩
            | ret =>
              simp only [hev1, ByteEvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
              exact ⟨hm1, hgb1, trivial⟩
          | some as1 =>
            simp only [hn1] at hchk
            cases hc2 : checkRegionInstrs regions gb env safePred is as1 with
            | none => simp [hc2] at hchk
            | some out2 =>
              simp only [hc2, Option.some.injEq] at hchk; subst hchk
              cases c1 with
              | normal =>
                simp only [hev1] at hev
                simp only [OutcomeSatByte, OutcomeSat, hn1] at hout1
                rcases hout1 with ⟨as1', heq, has1⟩
                simp only [Option.some.injEq] at heq; subst heq
                have ⟨hm2, hgb2, hout2⟩ := ih.2 is as1 out2 s1 ctrl st' has1 hgb1 hc2 hev
                refine ⟨ByteMemSafeTransition.trans hm1 hm2, hgb2, ?_⟩
                cases ctrl with
                | normal => exact hout2
                | ret => trivial
                | br d => exact bit_or_right hout2
              | br d =>
                simp only [hev1, ByteEvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
                exact ⟨hm1, hgb1, bit_or_left hout1⟩
              | ret =>
                simp only [hev1, ByteEvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
                exact ⟨hm1, hgb1, trivial⟩

/--
  **Master Unified-Memory Frame-Preservation Theorem (`regionSafeList_sound`)**:
  If `checkRegionSafeList regions gb env safeList = true`, then for EVERY function
  `fidx ∈ safeList`, EVERY fuel bound, EVERY argument list, EVERY `globals`
  satisfying `GlobalsSat gb`, and EVERY initial unified `ByteMem` `mem`:
  executing `fidx` via `byteExecRaw` NEVER writes (via `i32.store`, `i32.store8`,
  `memory.copy`, or `memory.fill`) to any byte inside any protected region
  `[r.1, r.2) ∈ regions`, preserves `mem.read8 a` for every byte `a ∈ [r.1, r.2)`
  (and hence `mem.read32 c` for every 4-byte word `[c, c+4) ⊆ [r.1, r.2)` with ZERO
  byte/word aliasing gap!), AND preserves `GlobalsSat gb`!
-/
theorem regionSafeList_sound
    (regions : List (Nat × Nat)) (gb : List (Nat × Nat × Nat))
    (env : ModuleEnv) (safeList : List Nat)
    (hCheck : checkRegionSafeList regions gb env safeList = true) :
    ∀ fidx ∈ safeList, ∃ spec, env fidx = some spec ∧
      ∀ fuel args globals mem retVals globals' mem',
        GlobalsSat gb globals →
        byteExecRaw env fuel spec.rawBytes args globals mem = some (retVals, globals', mem') →
        ByteMemSafeTransition regions mem mem' ∧ GlobalsSat gb globals' := by
  have hSafe : ∀ fidx, safeList.contains fidx = true →
      checkRegionFunc regions gb env (fun f => safeList.contains f) fidx = true := by
    intro fidx hcont
    have hmem : fidx ∈ safeList := List.contains_iff_mem.mp hcont
    exact List.all_eq_true.mp hCheck fidx hmem
  intro fidx hmem
  have hcf := List.all_eq_true.mp hCheck fidx hmem
  unfold checkRegionFunc at hcf
  cases henv : env fidx with
  | none => simp [henv] at hcf
  | some spec =>
    refine ⟨spec, rfl, ?_⟩
    simp only [henv] at hcf
    cases hdec : Decode.decodeBody spec.rawBytes with
    | none => simp [hdec] at hcf
    | some body =>
      simp only [hdec, Option.isSome_iff_exists] at hcf
      rcases hcf with ⟨out, hchk⟩
      intro fuel args globals mem retVals globals' mem' hgb hexec
      simp only [byteExecRaw, hdec] at hexec
      have hInit : ({ locals := [], stack := some [] } : AState).satByte
          { locals := initLocals args, globals := globals, mem := mem, stack := [] } :=
        ⟨fun _ h => (by cases h), StackSat.nil⟩
      cases hev : byteEvalInstrs env fuel body.instrs
          { locals := initLocals args, globals := globals, mem := mem, stack := [] } with
      | trap _ => simp [hev] at hexec
      | ok ctr st' =>
        cases ctr with
        | br _ => simp [hev] at hexec
        | normal | ret =>
          simp only [hev, Option.some.injEq, Prod.mk.injEq] at hexec
          rcases hexec with ⟨_, rfl, rfl⟩
          have ⟨hm, hgb', _⟩ :=
            (regionEval_sound regions gb env (fun f => safeList.contains f) hSafe fuel).2
              body.instrs { locals := [], stack := some [] } out
              { locals := initLocals args, globals := globals, mem := mem, stack := [] }
              _ st' hInit hgb hchk hev
          exact ⟨hm, hgb'⟩

/-- Unconditional specialization (`gb = []`) of `regionSafeList_sound`. -/
theorem regionSafeList_uncond_sound
    (regions : List (Nat × Nat)) (env : ModuleEnv) (safeList : List Nat)
    (hCheck : checkRegionSafeList regions [] env safeList = true) :
    ∀ fidx ∈ safeList, ∃ spec, env fidx = some spec ∧
      ∀ fuel args globals mem retVals globals' mem',
        byteExecRaw env fuel spec.rawBytes args globals mem = some (retVals, globals', mem') →
        ByteMemSafeTransition regions mem mem' := by
  intro fidx hmem
  rcases regionSafeList_sound regions [] env safeList hCheck fidx hmem with ⟨spec, henv, hrun⟩
  exact ⟨spec, henv, fun fuel args globals mem retVals globals' mem' hexec =>
    (hrun fuel args globals mem retVals globals' mem' (GlobalsSat.nil globals) hexec).1⟩

end Wasm.SymExec

