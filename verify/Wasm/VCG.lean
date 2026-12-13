import Lean.Elab.Tactic.Basic
import Lean.Meta.Tactic.Apply
import Wasm.Hoare

/-!
  `Wasm.VCG` — Symbolic Verification Condition Generator & Tactics for `Wasm.Hoare`.

  Provides zero-TCB Lean 4 tactics built strictly on top of the proved rules in `Wasm.Hoare`:
  - `wasm_norm`: normalizes applied local/global maps (`setAt`, `initLocals`) without
    unfolding unapplied maps into lambdas, plus `boolToU32` conversions and `sizeBytes`.
  - `wasm_step` / `wasm_step_raw`: O(1) head-dispatched symbolic execution of one Wasm32
    instruction on a `WasmWP` goal, automatically discharging `effectiveAddr` and `ByteMem`
    bounds obligations (via `assumption` first, then tightly-scoped `simp only` / `omega` /
    `decide`, never bare `simp`), threading `m'.sizeBytes = m.sizeBytes` across stores,
    and `let`-binding `write32Raw` / `write8Raw` chains in `wasm_step_raw` to prevent
    exponential goal-term blowup.
  - `wasm_vcg` / `wasm_vcg_raw`: worklist-driven symbolic execution to fixpoint across all
    straight-line code and `if`/`block`/`br_if` branches (never re-visiting already-stopped
    VC or `.call`/`.loop` goals).
  - `wasm_call`: plugs a proved callee `WasmTriple` into a `.call` instruction.
  - `wasm_frame`: applies the Region Frame Rule (`hoare_frame` / `DependsOnly.preserve`)
    and attempts to discharge disjointness obligations automatically.
  - `pwp_step` / `pwp_step_raw` / `pwp_vcg` / `pwp_vcg_raw`: O(1) head-dispatched
    symbolic VCG for Partial Weakest Preconditions (`Wasm.Hoare.PWP`), with trap-eliminating
    load/store rules (zero bounds subgoals) and `let`-bound store chains.
  - `pwp_call`: plugs EITHER a `PWP` / `PartialTriple` callee OR a total-correctness
    `WasmWP` / `WasmTriple` callee into a `.call` site in a `PWP` goal.
  - `pwp_loop` / `pwp_frame` / `wasm_disjoint`: partial loop invariant, partial region
    framing, and disjoint-region / `setAt` / `write32Raw` preservation automation.
-/

namespace Wasm.VCG

open Wasm Wasm.Hoare

-- =============================================================================
-- 1. Normalization Lemmas for Symbolic State Simplification
-- =============================================================================

theorem setAt_self (f : Nat → UInt32) (i : Nat) (v : UInt32) :
    setAt f i v i = v := by
  simp only [setAt, beq_self_eq_true, ↓reduceIte]

theorem setAt_ne (f : Nat → UInt32) {i j : Nat} (v : UInt32) (h : j ≠ i) :
    setAt f i v j = f j := by
  simp only [setAt, beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte]

/-- Applied-only reduction for `setAt`: reduces `setAt f i v j` without unfolding
    unapplied `setAt f i v` maps inside `ByteState.locals` / `ByteState.globals`. -/
theorem setAt_apply (f : Nat → UInt32) (i : Nat) (v : UInt32) (j : Nat) :
    setAt f i v j = if j == i then v else f j := rfl

theorem initLocals_zero (a : UInt32) (rest : List UInt32) :
    initLocals (a :: rest) 0 = a := rfl

theorem initLocals_one (a b : UInt32) (rest : List UInt32) :
    initLocals (a :: b :: rest) 1 = b := rfl

theorem initLocals_two (a b c : UInt32) (rest : List UInt32) :
    initLocals (a :: b :: c :: rest) 2 = c := rfl

theorem initLocals_three (a b c d : UInt32) (rest : List UInt32) :
    initLocals (a :: b :: c :: d :: rest) 3 = d := rfl

theorem initLocals_succ (a : UInt32) (rest : List UInt32) (n : Nat) :
    initLocals (a :: rest) (n + 1) = initLocals rest n := rfl

theorem initLocals_nil (n : Nat) :
    initLocals [] n = 0 := rfl

/-- Applied-only reduction for `initLocals`: avoids unfolding unapplied `initLocals args`. -/
theorem initLocals_apply (args : List UInt32) (i : Nat) :
    initLocals args i = args.getD i 0 := rfl

theorem boolToU32_ne_zero (b : Bool) : (boolToU32 b != 0) = b := by
  cases b <;> rfl

theorem boolToU32_eq_zero (b : Bool) : (boolToU32 b == 0) = !b := by
  cases b <;> rfl

theorem boolToU32_or (a b : Bool) : (boolToU32 a ||| boolToU32 b) = boolToU32 (a || b) := by
  cases a <;> cases b <;> rfl

theorem boolToU32_and (a b : Bool) : (boolToU32 a &&& boolToU32 b) = boolToU32 (a && b) := by
  cases a <;> cases b <;> rfl

theorem write32Raw_sizeBytes (m : ByteMem) (addr val : UInt32) :
    (write32Raw m addr val).sizeBytes = m.sizeBytes := rfl

theorem write8Raw_sizeBytes (m : ByteMem) (addr val : UInt32) :
    (write8Raw m addr val).sizeBytes = m.sizeBytes := rfl

theorem takeResults_zero_eq {stk res : List UInt32}
    (h : takeResults 0 stk = some res) : res = [] := by
  simp only [takeResults, Option.some.injEq] at h
  exact h.symm

theorem takeResults_one_eq {stk res : List UInt32}
    (h : takeResults 1 stk = some res) : ∃ r, res = [r] := by
  cases stk with
  | nil => simp only [takeResults] at h; cases h
  | cons x _ => simp only [takeResults, Option.some.injEq] at h; exact ⟨x, h.symm⟩

theorem takeResults_one_cons (r : UInt32) (rest : List UInt32) :
    takeResults 1 (r :: rest) = some [r] := rfl

theorem setAt_override (f : Nat → UInt32) (i : Nat) (v1 v2 : UInt32) :
    setAt (setAt f i v1) i v2 = setAt f i v2 := by
  funext j
  simp only [setAt]
  split <;> rfl

-- =============================================================================
-- 2. Existential-Free Memory WP Lemmas (Clean Linear Bounds for `omega`)
-- =============================================================================

theorem wp_i32Load_add {env align off is locals globals mem base rest Q}
    (hnoWrap : base.toNat + off.toNat < 2 ^ 32)
    (hbounds : base.toNat + off.toNat + 4 ≤ mem.sizeBytes)
    (h : WasmWP env is ⟨locals, globals, mem, mem.read32 (base + off) :: rest⟩ Q) :
    WasmWP env (.i32Load align off :: is) ⟨locals, globals, mem, base :: rest⟩ Q := by
  have hsum : (base + off).toNat = base.toNat + off.toNat :=
    u32_add_toNat_of_lt hnoWrap
  exact wp_i32Load (effectiveAddr_of_lt hnoWrap) (by rw [hsum]; exact hbounds) h

theorem wp_i32Load8U0 {env align is locals globals mem base rest Q}
    (hbounds : base.toNat + 1 ≤ mem.sizeBytes)
    (h : WasmWP env is ⟨locals, globals, mem, (mem.read8 base).toUInt32 :: rest⟩ Q) :
    WasmWP env (.i32Load8U align 0 :: is) ⟨locals, globals, mem, base :: rest⟩ Q :=
  wp_i32Load8U (effectiveAddr_zero base) hbounds h

theorem wp_i32Load8U_add {env align off is locals globals mem base rest Q}
    (hnoWrap : base.toNat + off.toNat < 2 ^ 32)
    (hbounds : base.toNat + off.toNat + 1 ≤ mem.sizeBytes)
    (h : WasmWP env is ⟨locals, globals, mem, (mem.read8 (base + off)).toUInt32 :: rest⟩ Q) :
    WasmWP env (.i32Load8U align off :: is) ⟨locals, globals, mem, base :: rest⟩ Q := by
  have hsum : (base + off).toNat = base.toNat + off.toNat :=
    u32_add_toNat_of_lt hnoWrap
  exact wp_i32Load8U (effectiveAddr_of_lt hnoWrap) (by rw [hsum]; exact hbounds) h

theorem wp_i32Store0 {env align is locals globals mem val base rest Q}
    (hbounds : base.toNat + 4 ≤ mem.sizeBytes)
    (h : ∀ m', mem.store32 base val = some m' → WasmWP env is ⟨locals, globals, m', rest⟩ Q) :
    WasmWP env (.i32Store align 0 :: is) ⟨locals, globals, mem, val :: base :: rest⟩ Q :=
  wp_i32Store (effectiveAddr_zero base) hbounds h

theorem wp_i32Store_add {env align off is locals globals mem val base rest Q}
    (hnoWrap : base.toNat + off.toNat < 2 ^ 32)
    (hbounds : base.toNat + off.toNat + 4 ≤ mem.sizeBytes)
    (h : ∀ m', mem.store32 (base + off) val = some m' → WasmWP env is ⟨locals, globals, m', rest⟩ Q) :
    WasmWP env (.i32Store align off :: is) ⟨locals, globals, mem, val :: base :: rest⟩ Q := by
  have hsum : (base + off).toNat = base.toNat + off.toNat :=
    u32_add_toNat_of_lt hnoWrap
  exact wp_i32Store (effectiveAddr_of_lt hnoWrap) (by rw [hsum]; exact hbounds) h

theorem wp_i32Store0_raw {env align is locals globals mem val base rest Q}
    (hbounds : base.toNat + 4 ≤ mem.sizeBytes)
    (h : WasmWP env is ⟨locals, globals, write32Raw mem base val, rest⟩ Q) :
    WasmWP env (.i32Store align 0 :: is) ⟨locals, globals, mem, val :: base :: rest⟩ Q :=
  wp_i32Store_raw (effectiveAddr_zero base) hbounds h

/-- `let`-binding variant of `wp_i32Store0_raw` to prevent exponential `write32Raw` term growth. -/
theorem wp_i32Store0_raw_let {env align is locals globals mem val base rest Q}
    (hbounds : base.toNat + 4 ≤ mem.sizeBytes)
    (h : let m' := write32Raw mem base val
         m'.sizeBytes = mem.sizeBytes →
         WasmWP env is ⟨locals, globals, m', rest⟩ Q) :
    WasmWP env (.i32Store align 0 :: is) ⟨locals, globals, mem, val :: base :: rest⟩ Q :=
  wp_i32Store0_raw hbounds (h rfl)

theorem wp_i32Store_raw_add {env align off is locals globals mem val base rest Q}
    (hnoWrap : base.toNat + off.toNat < 2 ^ 32)
    (hbounds : base.toNat + off.toNat + 4 ≤ mem.sizeBytes)
    (h : WasmWP env is ⟨locals, globals, write32Raw mem (base + off) val, rest⟩ Q) :
    WasmWP env (.i32Store align off :: is) ⟨locals, globals, mem, val :: base :: rest⟩ Q := by
  have hsum : (base + off).toNat = base.toNat + off.toNat :=
    u32_add_toNat_of_lt hnoWrap
  exact wp_i32Store_raw (effectiveAddr_of_lt hnoWrap) (by rw [hsum]; exact hbounds) h

/-- `let`-binding variant of `wp_i32Store_raw_add` to prevent exponential `write32Raw` term growth. -/
theorem wp_i32Store_raw_add_let {env align off is locals globals mem val base rest Q}
    (hnoWrap : base.toNat + off.toNat < 2 ^ 32)
    (hbounds : base.toNat + off.toNat + 4 ≤ mem.sizeBytes)
    (h : let m' := write32Raw mem (base + off) val
         m'.sizeBytes = mem.sizeBytes →
         WasmWP env is ⟨locals, globals, m', rest⟩ Q) :
    WasmWP env (.i32Store align off :: is) ⟨locals, globals, mem, val :: base :: rest⟩ Q :=
  wp_i32Store_raw_add hnoWrap hbounds (h rfl)

theorem wp_i32Store8_0 {env align is locals globals mem val base rest Q}
    (hbounds : base.toNat + 1 ≤ mem.sizeBytes)
    (h : ∀ m', mem.store8 base val = some m' → WasmWP env is ⟨locals, globals, m', rest⟩ Q) :
    WasmWP env (.i32Store8 align 0 :: is) ⟨locals, globals, mem, val :: base :: rest⟩ Q :=
  wp_i32Store8 (effectiveAddr_zero base) hbounds h

theorem wp_i32Store8_add {env align off is locals globals mem val base rest Q}
    (hnoWrap : base.toNat + off.toNat < 2 ^ 32)
    (hbounds : base.toNat + off.toNat + 1 ≤ mem.sizeBytes)
    (h : ∀ m', mem.store8 (base + off) val = some m' → WasmWP env is ⟨locals, globals, m', rest⟩ Q) :
    WasmWP env (.i32Store8 align off :: is) ⟨locals, globals, mem, val :: base :: rest⟩ Q := by
  have hsum : (base + off).toNat = base.toNat + off.toNat :=
    u32_add_toNat_of_lt hnoWrap
  exact wp_i32Store8 (effectiveAddr_of_lt hnoWrap) (by rw [hsum]; exact hbounds) h

theorem wp_i32Store8_0_raw {env align is locals globals mem val base rest Q}
    (hbounds : base.toNat + 1 ≤ mem.sizeBytes)
    (h : WasmWP env is ⟨locals, globals, write8Raw mem base val, rest⟩ Q) :
    WasmWP env (.i32Store8 align 0 :: is) ⟨locals, globals, mem, val :: base :: rest⟩ Q :=
  wp_i32Store8_raw (effectiveAddr_zero base) hbounds h

/-- `let`-binding variant of `wp_i32Store8_0_raw` to prevent exponential `write8Raw` term growth. -/
theorem wp_i32Store8_0_raw_let {env align is locals globals mem val base rest Q}
    (hbounds : base.toNat + 1 ≤ mem.sizeBytes)
    (h : let m' := write8Raw mem base val
         m'.sizeBytes = mem.sizeBytes →
         WasmWP env is ⟨locals, globals, m', rest⟩ Q) :
    WasmWP env (.i32Store8 align 0 :: is) ⟨locals, globals, mem, val :: base :: rest⟩ Q :=
  wp_i32Store8_0_raw hbounds (h rfl)

theorem wp_i32Store8_raw_add {env align off is locals globals mem val base rest Q}
    (hnoWrap : base.toNat + off.toNat < 2 ^ 32)
    (hbounds : base.toNat + off.toNat + 1 ≤ mem.sizeBytes)
    (h : WasmWP env is ⟨locals, globals, write8Raw mem (base + off) val, rest⟩ Q) :
    WasmWP env (.i32Store8 align off :: is) ⟨locals, globals, mem, val :: base :: rest⟩ Q := by
  have hsum : (base + off).toNat = base.toNat + off.toNat :=
    u32_add_toNat_of_lt hnoWrap
  exact wp_i32Store8_raw (effectiveAddr_of_lt hnoWrap) (by rw [hsum]; exact hbounds) h

/-- `let`-binding variant of `wp_i32Store8_raw_add` to prevent exponential `write8Raw` term growth. -/
theorem wp_i32Store8_raw_add_let {env align off is locals globals mem val base rest Q}
    (hnoWrap : base.toNat + off.toNat < 2 ^ 32)
    (hbounds : base.toNat + off.toNat + 1 ≤ mem.sizeBytes)
    (h : let m' := write8Raw mem (base + off) val
         m'.sizeBytes = mem.sizeBytes →
         WasmWP env is ⟨locals, globals, m', rest⟩ Q) :
    WasmWP env (.i32Store8 align off :: is) ⟨locals, globals, mem, val :: base :: rest⟩ Q :=
  wp_i32Store8_raw_add hnoWrap hbounds (h rfl)

-- =============================================================================
-- 3. Symbolic VCG Tactics (`wasm_norm`, `wasm_step`, `wasm_vcg`, `wasm_call`, `wasm_frame`)
-- =============================================================================

/-- Normalize applied symbolic Wasm state expressions (local/global lookups,
    `boolToU32`, `sizeBytes`) WITHOUT unfolding unapplied `setAt`/`initLocals` maps. -/
macro "wasm_norm" : tactic =>
  `(tactic| (
    try simp only [
      setAt_self, setAt_apply,
      initLocals_zero, initLocals_one, initLocals_two, initLocals_three,
      initLocals_nil, initLocals_apply,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      List.getElem?_nil, Option.getD_some, Option.getD_none,
      beq_self_eq_true, Nat.beq_eq, Bool.false_eq_true, ↓reduceIte,
      boolToU32_ne_zero, boolToU32_eq_zero, boolToU32_or, boolToU32_and,
      write32Raw_sizeBytes, write8Raw_sizeBytes
    ]
  ))

/-- Fast boolean-word normalizer for `i32Eqz` / `i32And` / `i32Or` steps. -/
macro "wasm_norm_bool" : tactic =>
  `(tactic| (
    try simp only [boolToU32_ne_zero, boolToU32_eq_zero, boolToU32_or, boolToU32_and]
  ))

/-- Extended normalizer for `pwp_step` / `pwp_vcg`: also folds concrete `Nat` local/global
    index inequalities (`0 == 1`, `1 == 2`, ...) via `reduceCtorEq`. -/
macro "pwp_norm" : tactic =>
  `(tactic| (
    try simp only [
      setAt_self, setAt_apply,
      initLocals_zero, initLocals_one, initLocals_two, initLocals_three,
      initLocals_nil, initLocals_apply,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      List.getElem?_nil, Option.getD_some, Option.getD_none,
      beq_self_eq_true, Nat.beq_eq, reduceCtorEq, Bool.false_eq_true, ↓reduceIte,
      boolToU32_ne_zero, boolToU32_eq_zero, boolToU32_or, boolToU32_and,
      write32Raw_sizeBytes, write8Raw_sizeBytes
    ]
  ))

/-- Attempt to automatically discharge a bounds / no-wrap side condition.
    Tries fast `assumption` / `omega` / `decide` first before normalizing
    projections and `sizeBytes` / `UInt32.toNat` (never calls bare `simp`). -/
macro "wasm_bounds" : tactic =>
  `(tactic| (
    first
    | assumption
    | omega
    | decide
    | (try dsimp only at *
       try simp only [write32Raw_sizeBytes, write8Raw_sizeBytes, UInt32.toNat_zero, UInt32.toNat_ofNat]
       first | assumption | omega | decide)
  ))

section TacticImpl

open Lean Meta Elab Tactic

/-- Apply a WP theorem directly via `MVarId.applyConst`, bypassing syntax quotation
    and tactic elaboration overhead. -/
private def applyRule (nm : Name) : TacticM Unit := do
  let g ← getMainGoal
  let gs ← g.withContext do g.apply (← mkConstWithLevelParams nm)
  setGoals gs

/-- O(1) head-dispatched symbolic step on the main `WasmWP` goal.
    Fails immediately (0 `apply` trials) if the main goal is not a `WasmWP` goal
    or if its head instruction is `.call` / `.loop` / `.unreachable` / etc. -/
private def wasmStepOne (raw : Bool) : TacticM Unit := do
  let g ← getMainGoal
  let target ← g.withContext do return (← instantiateMVars (← g.getType)).consumeMData
  unless target.isAppOfArity ``Wasm.Hoare.WasmWP 4 do
    failure
  let instrs ← g.withContext do return (← whnfR (target.getArg! 1)).consumeMData
  if instrs.isAppOfArity ``List.nil 1 then
    applyRule ``Wasm.Hoare.wp_nil
    evalTactic (← `(tactic| try dsimp only))
    return
  unless instrs.isAppOfArity ``List.cons 3 do
    failure
  let hd ← g.withContext do return (← whnfR (instrs.getArg! 1)).consumeMData
  match hd.getAppFn.consumeMData.constName? with
  | some ``Wasm.Instr.ret           => applyRule ``Wasm.Hoare.wp_ret; evalTactic (← `(tactic| try dsimp only))
  | some ``Wasm.Instr.br            => applyRule ``Wasm.Hoare.wp_br; evalTactic (← `(tactic| try dsimp only))
  | some ``Wasm.Instr.nop           => applyRule ``Wasm.Hoare.wp_nop
  | some ``Wasm.Instr.drop          => applyRule ``Wasm.Hoare.wp_drop
  | some ``Wasm.Instr.select        => applyRule ``Wasm.Hoare.wp_select
  | some ``Wasm.Instr.i32Const      => applyRule ``Wasm.Hoare.wp_i32Const
  | some ``Wasm.Instr.i64Const      => applyRule ``Wasm.Hoare.wp_i64Const
  | some ``Wasm.Instr.localGet      => applyRule ``Wasm.Hoare.wp_localGet; evalTactic (← `(tactic| wasm_norm))
  | some ``Wasm.Instr.localSet      => applyRule ``Wasm.Hoare.wp_localSet
  | some ``Wasm.Instr.localTee      => applyRule ``Wasm.Hoare.wp_localTee
  | some ``Wasm.Instr.globalGet     => applyRule ``Wasm.Hoare.wp_globalGet; evalTactic (← `(tactic| wasm_norm))
  | some ``Wasm.Instr.globalSet     => applyRule ``Wasm.Hoare.wp_globalSet
  | some ``Wasm.Instr.i32Eqz        => applyRule ``Wasm.Hoare.wp_i32Eqz; evalTactic (← `(tactic| wasm_norm_bool))
  | some ``Wasm.Instr.i32Eq         => applyRule ``Wasm.Hoare.wp_i32Eq
  | some ``Wasm.Instr.i32Ne         => applyRule ``Wasm.Hoare.wp_i32Ne
  | some ``Wasm.Instr.i32LtS        => applyRule ``Wasm.Hoare.wp_i32LtS
  | some ``Wasm.Instr.i32LtU        => applyRule ``Wasm.Hoare.wp_i32LtU
  | some ``Wasm.Instr.i32GtS        => applyRule ``Wasm.Hoare.wp_i32GtS
  | some ``Wasm.Instr.i32GtU        => applyRule ``Wasm.Hoare.wp_i32GtU
  | some ``Wasm.Instr.i32LeS        => applyRule ``Wasm.Hoare.wp_i32LeS
  | some ``Wasm.Instr.i32LeU        => applyRule ``Wasm.Hoare.wp_i32LeU
  | some ``Wasm.Instr.i32GeS        => applyRule ``Wasm.Hoare.wp_i32GeS
  | some ``Wasm.Instr.i32GeU        => applyRule ``Wasm.Hoare.wp_i32GeU
  | some ``Wasm.Instr.i32Add        => applyRule ``Wasm.Hoare.wp_i32Add
  | some ``Wasm.Instr.i32Sub        => applyRule ``Wasm.Hoare.wp_i32Sub
  | some ``Wasm.Instr.i32Mul        => applyRule ``Wasm.Hoare.wp_i32Mul
  | some ``Wasm.Instr.i32And        => applyRule ``Wasm.Hoare.wp_i32And; evalTactic (← `(tactic| wasm_norm_bool))
  | some ``Wasm.Instr.i32Or         => applyRule ``Wasm.Hoare.wp_i32Or; evalTactic (← `(tactic| wasm_norm_bool))
  | some ``Wasm.Instr.i32Xor        => applyRule ``Wasm.Hoare.wp_i32Xor
  | some ``Wasm.Instr.i32Shl        => applyRule ``Wasm.Hoare.wp_i32Shl
  | some ``Wasm.Instr.i32ShrS       => applyRule ``Wasm.Hoare.wp_i32ShrS
  | some ``Wasm.Instr.i32ShrU       => applyRule ``Wasm.Hoare.wp_i32ShrU
  | some ``Wasm.Instr.i64Eq         => applyRule ``Wasm.Hoare.wp_i64Eq
  | some ``Wasm.Instr.i64Ne         => applyRule ``Wasm.Hoare.wp_i64Ne
  | some ``Wasm.Instr.i64Or         => applyRule ``Wasm.Hoare.wp_i64Or
  | some ``Wasm.Instr.i64Shl        => applyRule ``Wasm.Hoare.wp_i64Shl
  | some ``Wasm.Instr.i64ExtendI32U => applyRule ``Wasm.Hoare.wp_i64ExtendI32U
  | some ``Wasm.Instr.i32Load =>
    evalTactic (← `(tactic|
      first
      | (focus (apply wp_i32Load0; try wasm_bounds))
      | (focus (apply wp_i32Load_add; first | (wasm_bounds; try wasm_bounds) | (rotate_left 1; try wasm_bounds)))))
  | some ``Wasm.Instr.i32Load8U =>
    evalTactic (← `(tactic|
      first
      | (focus (apply wp_i32Load8U0; try wasm_bounds))
      | (focus (apply wp_i32Load8U_add; first | (wasm_bounds; try wasm_bounds) | (rotate_left 1; try wasm_bounds)))))
  | some ``Wasm.Instr.i32Store =>
    if raw then
      evalTactic (← `(tactic|
        first
        | (focus (apply wp_i32Store0_raw_let; rotate_left 1; (intro _m _hsz); rotate_right 1; try wasm_bounds))
        | (focus (apply wp_i32Store_raw_add_let; rotate_right 1; (intro _m _hsz); rotate_left 1; first | (wasm_bounds; try wasm_bounds) | (rotate_left 1; try wasm_bounds)))))
    else
      evalTactic (← `(tactic|
        first
        | (focus (apply wp_i32Store0; rotate_left 1; (intro _m _hm; have _hsz := ByteMem.store32_sizeBytes _hm); rotate_right 1; try wasm_bounds))
        | (focus (apply wp_i32Store_add; rotate_right 1; (intro _m _hm; have _hsz := ByteMem.store32_sizeBytes _hm); rotate_left 1; first | (wasm_bounds; try wasm_bounds) | (rotate_left 1; try wasm_bounds)))))
  | some ``Wasm.Instr.i32Store8 =>
    if raw then
      evalTactic (← `(tactic|
        first
        | (focus (apply wp_i32Store8_0_raw_let; rotate_left 1; (intro _m _hsz); rotate_right 1; try wasm_bounds))
        | (focus (apply wp_i32Store8_raw_add_let; rotate_right 1; (intro _m _hsz); rotate_left 1; first | (wasm_bounds; try wasm_bounds) | (rotate_left 1; try wasm_bounds)))))
    else
      evalTactic (← `(tactic|
        first
        | (focus (apply wp_i32Store8_0; rotate_left 1; (intro _m _hm; have _hsz := ByteMem.store8_sizeBytes _hm); rotate_right 1; try wasm_bounds))
        | (focus (apply wp_i32Store8_add; rotate_right 1; (intro _m _hm; have _hsz := ByteMem.store8_sizeBytes _hm); rotate_left 1; first | (wasm_bounds; try wasm_bounds) | (rotate_left 1; try wasm_bounds)))))
  | some ``Wasm.Instr.memoryFill =>
    evalTactic (← `(tactic|
      focus (apply wp_memoryFill; rotate_left 1; (intro _m _hm; have _hsz := ByteMem.fillBytes_sizeBytes _hm); rotate_right 1; try wasm_bounds)))
  | some ``Wasm.Instr.block =>
    applyRule ``Wasm.Hoare.wp_block
  | some ``Wasm.Instr.ifElse =>
    evalTactic (← `(tactic|
      apply wp_ifElse <;> (intro _h; try simp only [boolToU32_ne_zero, boolToU32_eq_zero, boolToU32_or, boolToU32_and] at _h)))
  | some ``Wasm.Instr.brIf =>
    evalTactic (← `(tactic|
      apply wp_brIf <;> (intro _h; try simp only [boolToU32_ne_zero, boolToU32_eq_zero, boolToU32_or, boolToU32_and] at _h)))
  | _ => failure

/-- Worklist-driven VCG driver: steps each active `WasmWP` goal to fixpoint without
    ever re-visiting finished VC or `.call`/`.loop` goals. -/
private def wasmVcgDriver (raw : Bool) : TacticM Unit := do
  let mut pending ← getGoals
  let mut done : Array MVarId := #[]
  while !pending.isEmpty do
    match pending with
    | [] => break
    | g :: rest =>
      setGoals [g]
      let stepped ← try
        wasmStepOne raw
        pure true
      catch _ =>
        pure false
      if stepped then
        let gs ← getGoals
        pending := gs ++ rest
      else
        done := done.push g
        pending := rest
  setGoals done.toList
  evalTactic (← `(tactic| (
    all_goals try wasm_norm
    all_goals try simp only [true_and, and_true, and_self, or_true, true_or]
    all_goals try trivial
  )))

/--
  Execute one symbolic step on a `WasmWP` goal using the proved Hoare/WP rules
  from `Wasm.Hoare`. Uses abstract `store32`/`store8` hypotheses (`∀ m', mem.store32 ... = some m' → ...`)
  and automatically threads `m'.sizeBytes = m.sizeBytes`.
-/
elab "wasm_step" : tactic => wasmStepOne false

/--
  Variant of `wasm_step` that updates memory concretely via `let`-bound
  `write32Raw` / `write8Raw` (definitionally equal to `Kernel.write32` / `Kernel.write8`),
  preventing exponential goal-term blowup on straight-line store sequences.
-/
elab "wasm_step_raw" : tactic => wasmStepOne true

/--
  Full symbolic VCG tactic: repeatedly steps through a `WasmWP` goal across all
  branches, discharging bounds/effectiveAddr obligations automatically and leaving
  only the mathematical verification conditions (and any `.call` / `.loop` sites).
-/
elab "wasm_vcg" : tactic => wasmVcgDriver false

/-- Exact-write variant of `wasm_vcg` using `let`-bound `write32Raw` / `write8Raw`. -/
elab "wasm_vcg_raw" : tactic => wasmVcgDriver true

-- =============================================================================
-- 3b. O(1) Head-Dispatched PWP VCG Tactics (`pwp_step`, `pwp_vcg`, `pwp_vcg_raw`)
-- =============================================================================

/-- O(1) head-dispatched symbolic step on the main `Wasm.Hoare.PWP` goal.
    Fails immediately (0 `apply` trials) if the main goal is not a `PWP` goal
    or if its head instruction is `.call` / `.loop` / etc.
    Uses trap-eliminating load/store/copy/fill rules so memory ops never stall on bounds. -/
private def pwpStepOne (raw : Bool) : TacticM Unit := do
  let g ← getMainGoal
  let target ← g.withContext do return (← instantiateMVars (← g.getType)).consumeMData
  unless target.isAppOfArity ``Wasm.Hoare.PWP 4 do
    failure
  let instrs ← g.withContext do return (← whnfR (target.getArg! 1)).consumeMData
  if instrs.isAppOfArity ``List.nil 1 then
    applyRule ``Wasm.Hoare.pwp_nil
    evalTactic (← `(tactic| try dsimp only))
    return
  unless instrs.isAppOfArity ``List.cons 3 do
    failure
  let hd ← g.withContext do return (← whnfR (instrs.getArg! 1)).consumeMData
  match hd.getAppFn.consumeMData.constName? with
  | some ``Wasm.Instr.unreachable   => applyRule ``Wasm.Hoare.pwp_unreachable
  | some ``Wasm.Instr.ret           => applyRule ``Wasm.Hoare.pwp_ret; evalTactic (← `(tactic| try dsimp only))
  | some ``Wasm.Instr.br            => applyRule ``Wasm.Hoare.pwp_br; evalTactic (← `(tactic| try dsimp only))
  | some ``Wasm.Instr.nop           => applyRule ``Wasm.Hoare.pwp_nop
  | some ``Wasm.Instr.drop          => applyRule ``Wasm.Hoare.pwp_drop
  | some ``Wasm.Instr.select        => applyRule ``Wasm.Hoare.pwp_select
  | some ``Wasm.Instr.i32Const      => applyRule ``Wasm.Hoare.pwp_i32Const
  | some ``Wasm.Instr.i64Const      => applyRule ``Wasm.Hoare.pwp_i64Const
  | some ``Wasm.Instr.localGet      => applyRule ``Wasm.Hoare.pwp_localGet; evalTactic (← `(tactic| pwp_norm))
  | some ``Wasm.Instr.localSet      => applyRule ``Wasm.Hoare.pwp_localSet
  | some ``Wasm.Instr.localTee      => applyRule ``Wasm.Hoare.pwp_localTee
  | some ``Wasm.Instr.globalGet     => applyRule ``Wasm.Hoare.pwp_globalGet; evalTactic (← `(tactic| pwp_norm))
  | some ``Wasm.Instr.globalSet     => applyRule ``Wasm.Hoare.pwp_globalSet
  | some ``Wasm.Instr.i32Eqz        => applyRule ``Wasm.Hoare.pwp_i32Eqz; evalTactic (← `(tactic| wasm_norm_bool))
  | some ``Wasm.Instr.i32Eq         => applyRule ``Wasm.Hoare.pwp_i32Eq
  | some ``Wasm.Instr.i32Ne         => applyRule ``Wasm.Hoare.pwp_i32Ne
  | some ``Wasm.Instr.i32LtS        => applyRule ``Wasm.Hoare.pwp_i32LtS
  | some ``Wasm.Instr.i32LtU        => applyRule ``Wasm.Hoare.pwp_i32LtU
  | some ``Wasm.Instr.i32GtS        => applyRule ``Wasm.Hoare.pwp_i32GtS
  | some ``Wasm.Instr.i32GtU        => applyRule ``Wasm.Hoare.pwp_i32GtU
  | some ``Wasm.Instr.i32LeS        => applyRule ``Wasm.Hoare.pwp_i32LeS
  | some ``Wasm.Instr.i32LeU        => applyRule ``Wasm.Hoare.pwp_i32LeU
  | some ``Wasm.Instr.i32GeS        => applyRule ``Wasm.Hoare.pwp_i32GeS
  | some ``Wasm.Instr.i32GeU        => applyRule ``Wasm.Hoare.pwp_i32GeU
  | some ``Wasm.Instr.i32Add        => applyRule ``Wasm.Hoare.pwp_i32Add
  | some ``Wasm.Instr.i32Sub        => applyRule ``Wasm.Hoare.pwp_i32Sub
  | some ``Wasm.Instr.i32Mul        => applyRule ``Wasm.Hoare.pwp_i32Mul
  | some ``Wasm.Instr.i32And        => applyRule ``Wasm.Hoare.pwp_i32And; evalTactic (← `(tactic| wasm_norm_bool))
  | some ``Wasm.Instr.i32Or         => applyRule ``Wasm.Hoare.pwp_i32Or; evalTactic (← `(tactic| wasm_norm_bool))
  | some ``Wasm.Instr.i32Xor        => applyRule ``Wasm.Hoare.pwp_i32Xor
  | some ``Wasm.Instr.i32Shl        => applyRule ``Wasm.Hoare.pwp_i32Shl
  | some ``Wasm.Instr.i32ShrS       => applyRule ``Wasm.Hoare.pwp_i32ShrS
  | some ``Wasm.Instr.i32ShrU       => applyRule ``Wasm.Hoare.pwp_i32ShrU
  | some ``Wasm.Instr.i64Eq         => applyRule ``Wasm.Hoare.pwp_i64Eq
  | some ``Wasm.Instr.i64Ne         => applyRule ``Wasm.Hoare.pwp_i64Ne
  | some ``Wasm.Instr.i64Or         => applyRule ``Wasm.Hoare.pwp_i64Or
  | some ``Wasm.Instr.i64Shl        => applyRule ``Wasm.Hoare.pwp_i64Shl
  | some ``Wasm.Instr.i64ExtendI32U => applyRule ``Wasm.Hoare.pwp_i64ExtendI32U
  | some ``Wasm.Instr.i32Load =>
    evalTactic (← `(tactic|
      first
      | (apply Wasm.Hoare.pwp_i32Load0; intro _hb)
      | (apply Wasm.Hoare.pwp_i32Load_add; intro _hnw _hb)))
  | some ``Wasm.Instr.i32Load8U =>
    evalTactic (← `(tactic|
      first
      | (apply Wasm.Hoare.pwp_i32Load8U0; intro _hb)
      | (apply Wasm.Hoare.pwp_i32Load8U_add; intro _hnw _hb)))
  | some ``Wasm.Instr.i32Store =>
    if raw then
      evalTactic (← `(tactic|
        first
        | (apply Wasm.Hoare.pwp_i32Store0_raw_let; intro _hb _m _hsz)
        | (apply Wasm.Hoare.pwp_i32Store_raw_add_let; intro _hnw _hb _m _hsz)))
    else
      evalTactic (← `(tactic|
        first
        | (apply Wasm.Hoare.pwp_i32Store0; intro _hb _m _hm; have _hsz := ByteMem.store32_sizeBytes _hm)
        | (apply Wasm.Hoare.pwp_i32Store_add; intro _hnw _hb _m _hm; have _hsz := ByteMem.store32_sizeBytes _hm)))
  | some ``Wasm.Instr.i32Store8 =>
    if raw then
      evalTactic (← `(tactic|
        first
        | (apply Wasm.Hoare.pwp_i32Store8_0_raw_let; intro _hb _m _hsz)
        | (apply Wasm.Hoare.pwp_i32Store8_raw_add_let; intro _hnw _hb _m _hsz)))
    else
      evalTactic (← `(tactic|
        first
        | (apply Wasm.Hoare.pwp_i32Store8_0; intro _hb _m _hm; have _hsz := ByteMem.store8_sizeBytes _hm)
        | (apply Wasm.Hoare.pwp_i32Store8_add; intro _hnw _hb _m _hm; have _hsz := ByteMem.store8_sizeBytes _hm)))
  | some ``Wasm.Instr.i64Load =>
    evalTactic (← `(tactic|
      (apply Wasm.Hoare.pwp_i64Load; intro _ea _heff _hb)))
  | some ``Wasm.Instr.i64Store =>
    evalTactic (← `(tactic|
      (apply Wasm.Hoare.pwp_i64Store; intro _ea _heff _hb _m _hm; have _hsz := ByteMem.store64_sizeBytes _hm)))
  | some ``Wasm.Instr.memoryCopy =>
    evalTactic (← `(tactic|
      (apply Wasm.Hoare.pwp_memoryCopy; intro _hdst _hsrc _m _hm; have _hsz := ByteMem.copyBytes_sizeBytes _hm)))
  | some ``Wasm.Instr.memoryFill =>
    evalTactic (← `(tactic|
      (apply Wasm.Hoare.pwp_memoryFill; intro _hdst _m _hm; have _hsz := ByteMem.fillBytes_sizeBytes _hm)))
  | some ``Wasm.Instr.block =>
    applyRule ``Wasm.Hoare.pwp_block
  | some ``Wasm.Instr.ifElse =>
    evalTactic (← `(tactic|
      apply Wasm.Hoare.pwp_ifElse <;> (intro _h; try simp only [boolToU32_ne_zero, boolToU32_eq_zero, boolToU32_or, boolToU32_and] at _h)))
  | some ``Wasm.Instr.brIf =>
    evalTactic (← `(tactic|
      apply Wasm.Hoare.pwp_brIf <;> (intro _h; try simp only [boolToU32_ne_zero, boolToU32_eq_zero, boolToU32_or, boolToU32_and] at _h)))
  | _ => failure

/-- Worklist-driven PWP VCG driver: steps each active `PWP` goal to fixpoint without
    ever re-visiting finished VC or `.call`/`.loop` goals. -/
private def pwpVcgDriver (raw : Bool) : TacticM Unit := do
  let mut pending ← getGoals
  let mut done : Array MVarId := #[]
  while !pending.isEmpty do
    match pending with
    | [] => break
    | g :: rest =>
      setGoals [g]
      let stepped ← try
        pwpStepOne raw
        pure true
      catch _ =>
        pure false
      if stepped then
        let gs ← getGoals
        pending := gs ++ rest
      else
        done := done.push g
        pending := rest
  setGoals done.toList
  evalTactic (← `(tactic| (
    all_goals try pwp_norm
    all_goals try simp only [true_and, and_true, and_self, or_true, true_or]
    all_goals try trivial
  )))

/-- Execute one symbolic step on a `Wasm.Hoare.PWP` goal (abstract `store32`/`store8` hypotheses). -/
elab "pwp_step" : tactic => pwpStepOne false

/-- Variant of `pwp_step` using `let`-bound `write32Raw` / `write8Raw` store chains. -/
elab "pwp_step_raw" : tactic => pwpStepOne true

/-- Full worklist-driven symbolic VCG tactic for `Wasm.Hoare.PWP` goals. -/
elab "pwp_vcg" : tactic => pwpVcgDriver false

/-- Exact-write variant of `pwp_vcg` using `let`-bound `write32Raw` / `write8Raw`. -/
elab "pwp_vcg_raw" : tactic => pwpVcgDriver true

-- =============================================================================
-- 3c. O(1) Head-Dispatched Fuel-Indexed PWPn VCG Tactics (`pwpn_step`, `pwpn_vcg`)
-- =============================================================================

/-- O(1) head-dispatched symbolic step on the main `Wasm.Hoare.PWPn` goal.
    Fails immediately (0 `apply` trials) if the main goal is not a `PWPn` goal
    or if its head instruction is `.call` / `.loop` / etc. -/
private def pwpnStepOne (raw : Bool) : TacticM Unit := do
  let g ← getMainGoal
  let target ← g.withContext do return (← instantiateMVars (← g.getType)).consumeMData
  unless target.isAppOfArity ``Wasm.Hoare.PWPn 5 do
    failure
  let instrs ← g.withContext do return (← whnfR (target.getArg! 2)).consumeMData
  if instrs.isAppOfArity ``List.nil 1 then
    applyRule ``Wasm.Hoare.pwpn_nil
    evalTactic (← `(tactic| try dsimp only))
    return
  unless instrs.isAppOfArity ``List.cons 3 do
    failure
  let hd ← g.withContext do return (← whnfR (instrs.getArg! 1)).consumeMData
  match hd.getAppFn.consumeMData.constName? with
  | some ``Wasm.Instr.unreachable   => applyRule ``Wasm.Hoare.pwpn_unreachable
  | some ``Wasm.Instr.ret           => applyRule ``Wasm.Hoare.pwpn_ret; evalTactic (← `(tactic| try dsimp only))
  | some ``Wasm.Instr.br            => applyRule ``Wasm.Hoare.pwpn_br; evalTactic (← `(tactic| try dsimp only))
  | some ``Wasm.Instr.nop           => applyRule ``Wasm.Hoare.pwpn_nop
  | some ``Wasm.Instr.drop          => applyRule ``Wasm.Hoare.pwpn_drop
  | some ``Wasm.Instr.select        => applyRule ``Wasm.Hoare.pwpn_select
  | some ``Wasm.Instr.i32Const      => applyRule ``Wasm.Hoare.pwpn_i32Const
  | some ``Wasm.Instr.i64Const      => applyRule ``Wasm.Hoare.pwpn_i64Const
  | some ``Wasm.Instr.localGet      => applyRule ``Wasm.Hoare.pwpn_localGet; evalTactic (← `(tactic| pwp_norm))
  | some ``Wasm.Instr.localSet      => applyRule ``Wasm.Hoare.pwpn_localSet
  | some ``Wasm.Instr.localTee      => applyRule ``Wasm.Hoare.pwpn_localTee
  | some ``Wasm.Instr.globalGet     => applyRule ``Wasm.Hoare.pwpn_globalGet; evalTactic (← `(tactic| pwp_norm))
  | some ``Wasm.Instr.globalSet     => applyRule ``Wasm.Hoare.pwpn_globalSet
  | some ``Wasm.Instr.i32Eqz        => applyRule ``Wasm.Hoare.pwpn_i32Eqz; evalTactic (← `(tactic| wasm_norm_bool))
  | some ``Wasm.Instr.i32Eq         => applyRule ``Wasm.Hoare.pwpn_i32Eq
  | some ``Wasm.Instr.i32Ne         => applyRule ``Wasm.Hoare.pwpn_i32Ne
  | some ``Wasm.Instr.i32LtS        => applyRule ``Wasm.Hoare.pwpn_i32LtS
  | some ``Wasm.Instr.i32LtU        => applyRule ``Wasm.Hoare.pwpn_i32LtU
  | some ``Wasm.Instr.i32GtS        => applyRule ``Wasm.Hoare.pwpn_i32GtS
  | some ``Wasm.Instr.i32GtU        => applyRule ``Wasm.Hoare.pwpn_i32GtU
  | some ``Wasm.Instr.i32LeS        => applyRule ``Wasm.Hoare.pwpn_i32LeS
  | some ``Wasm.Instr.i32LeU        => applyRule ``Wasm.Hoare.pwpn_i32LeU
  | some ``Wasm.Instr.i32GeS        => applyRule ``Wasm.Hoare.pwpn_i32GeS
  | some ``Wasm.Instr.i32GeU        => applyRule ``Wasm.Hoare.pwpn_i32GeU
  | some ``Wasm.Instr.i32Add        => applyRule ``Wasm.Hoare.pwpn_i32Add
  | some ``Wasm.Instr.i32Sub        => applyRule ``Wasm.Hoare.pwpn_i32Sub
  | some ``Wasm.Instr.i32Mul        => applyRule ``Wasm.Hoare.pwpn_i32Mul
  | some ``Wasm.Instr.i32And        => applyRule ``Wasm.Hoare.pwpn_i32And; evalTactic (← `(tactic| wasm_norm_bool))
  | some ``Wasm.Instr.i32Or         => applyRule ``Wasm.Hoare.pwpn_i32Or; evalTactic (← `(tactic| wasm_norm_bool))
  | some ``Wasm.Instr.i32Xor        => applyRule ``Wasm.Hoare.pwpn_i32Xor
  | some ``Wasm.Instr.i32Shl        => applyRule ``Wasm.Hoare.pwpn_i32Shl
  | some ``Wasm.Instr.i32ShrS       => applyRule ``Wasm.Hoare.pwpn_i32ShrS
  | some ``Wasm.Instr.i32ShrU       => applyRule ``Wasm.Hoare.pwpn_i32ShrU
  | some ``Wasm.Instr.i64Eq         => applyRule ``Wasm.Hoare.pwpn_i64Eq
  | some ``Wasm.Instr.i64Ne         => applyRule ``Wasm.Hoare.pwpn_i64Ne
  | some ``Wasm.Instr.i64Or         => applyRule ``Wasm.Hoare.pwpn_i64Or
  | some ``Wasm.Instr.i64Shl        => applyRule ``Wasm.Hoare.pwpn_i64Shl
  | some ``Wasm.Instr.i64ExtendI32U => applyRule ``Wasm.Hoare.pwpn_i64ExtendI32U
  | some ``Wasm.Instr.i32Load =>
    evalTactic (← `(tactic|
      first
      | (apply Wasm.Hoare.pwpn_i32Load0; intro _hb)
      | (apply Wasm.Hoare.pwpn_i32Load_add; intro _hnw _hb)))
  | some ``Wasm.Instr.i32Load8U =>
    evalTactic (← `(tactic|
      first
      | (apply Wasm.Hoare.pwpn_i32Load8U0; intro _hb)
      | (apply Wasm.Hoare.pwpn_i32Load8U_add; intro _hnw _hb)))
  | some ``Wasm.Instr.i32Store =>
    if raw then
      evalTactic (← `(tactic|
        first
        | (apply Wasm.Hoare.pwpn_i32Store0_raw_let; intro _hb _m _hsz)
        | (apply Wasm.Hoare.pwpn_i32Store_raw_add_let; intro _hnw _hb _m _hsz)))
    else
      evalTactic (← `(tactic|
        first
        | (apply Wasm.Hoare.pwpn_i32Store0; intro _hb _m _hm; have _hsz := ByteMem.store32_sizeBytes _hm)
        | (apply Wasm.Hoare.pwpn_i32Store_add; intro _hnw _hb _m _hm; have _hsz := ByteMem.store32_sizeBytes _hm)))
  | some ``Wasm.Instr.i32Store8 =>
    if raw then
      evalTactic (← `(tactic|
        first
        | (apply Wasm.Hoare.pwpn_i32Store8_0_raw_let; intro _hb _m _hsz)
        | (apply Wasm.Hoare.pwpn_i32Store8_raw_add_let; intro _hnw _hb _m _hsz)))
    else
      evalTactic (← `(tactic|
        first
        | (apply Wasm.Hoare.pwpn_i32Store8_0; intro _hb _m _hm; have _hsz := ByteMem.store8_sizeBytes _hm)
        | (apply Wasm.Hoare.pwpn_i32Store8_add; intro _hnw _hb _m _hm; have _hsz := ByteMem.store8_sizeBytes _hm)))
  | some ``Wasm.Instr.i64Load =>
    evalTactic (← `(tactic|
      (apply Wasm.Hoare.pwpn_i64Load; intro _ea _heff _hb)))
  | some ``Wasm.Instr.i64Store =>
    evalTactic (← `(tactic|
      (apply Wasm.Hoare.pwpn_i64Store; intro _ea _heff _hb _m _hm; have _hsz := ByteMem.store64_sizeBytes _hm)))
  | some ``Wasm.Instr.memoryCopy =>
    evalTactic (← `(tactic|
      (apply Wasm.Hoare.pwpn_memoryCopy; intro _hdst _hsrc _m _hm; have _hsz := ByteMem.copyBytes_sizeBytes _hm)))
  | some ``Wasm.Instr.memoryFill =>
    evalTactic (← `(tactic|
      (apply Wasm.Hoare.pwpn_memoryFill; intro _hdst _m _hm; have _hsz := ByteMem.fillBytes_sizeBytes _hm)))
  | some ``Wasm.Instr.block =>
    applyRule ``Wasm.Hoare.pwpn_block
  | some ``Wasm.Instr.ifElse =>
    evalTactic (← `(tactic|
      apply Wasm.Hoare.pwpn_ifElse <;> (intro _h; try simp only [boolToU32_ne_zero, boolToU32_eq_zero, boolToU32_or, boolToU32_and] at _h)))
  | some ``Wasm.Instr.brIf =>
    evalTactic (← `(tactic|
      apply Wasm.Hoare.pwpn_brIf <;> (intro _h; try simp only [boolToU32_ne_zero, boolToU32_eq_zero, boolToU32_or, boolToU32_and] at _h)))
  | _ => failure

/-- Worklist-driven `PWPn` VCG driver: steps each active `PWPn` goal to fixpoint without
    ever re-visiting finished VC or `.call`/`.loop` goals. -/
private def pwpnVcgDriver (raw : Bool) : TacticM Unit := do
  let mut pending ← getGoals
  let mut done : Array MVarId := #[]
  while !pending.isEmpty do
    match pending with
    | [] => break
    | g :: rest =>
      setGoals [g]
      let stepped ← try
        pwpnStepOne raw
        pure true
      catch _ =>
        pure false
      if stepped then
        let gs ← getGoals
        pending := gs ++ rest
      else
        done := done.push g
        pending := rest
  setGoals done.toList
  evalTactic (← `(tactic| (
    all_goals try pwp_norm
    all_goals try simp only [true_and, and_true, and_self, or_true, true_or]
    all_goals try trivial
  )))

/-- Execute one symbolic step on a `Wasm.Hoare.PWPn` goal (abstract `store32`/`store8` hypotheses). -/
elab "pwpn_step" : tactic => pwpnStepOne false

/-- Variant of `pwpn_step` using `let`-bound `write32Raw` / `write8Raw` store chains. -/
elab "pwpn_step_raw" : tactic => pwpnStepOne true

/-- Full worklist-driven symbolic VCG tactic for `Wasm.Hoare.PWPn` goals. -/
elab "pwpn_vcg" : tactic => pwpnVcgDriver false

/-- Exact-write variant of `pwpn_vcg` using `let`-bound `write32Raw` / `write8Raw`. -/
elab "pwpn_vcg_raw" : tactic => pwpnVcgDriver true

end TacticImpl

/--
  Apply a proved callee `WasmTriple` at a `.call funcIdx :: is` site.
  Usage: `wasm_call henv hdec hcallee` where:
  - `henv : env funcIdx = some spec`
  - `hdec : Decode.decodeBody spec.rawBytes = some body`
  - `hcallee : WasmTriple env Pcallee body.instrs (FuncPost Qcallee)`
-/
macro "wasm_call" henv:term:arg hdec:term:arg hcallee:term:arg : tactic =>
  `(tactic| (
    refine wp_call $henv $hdec (by rfl) ($hcallee _ ?_) ?_
  ))

/--
  Apply the Region Frame Rule (`hoare_frame`) to preserve a disjoint frame invariant `R`,
  specifying the write-byte region `W`, write-global set `G`, and dependence witness `hdep`.
-/
macro "wasm_frame" W:term:arg G:term:arg hdep:term:arg : tactic =>
  `(tactic| (
    refine hoare_frame (W := $W) (G := $G) ?_ ?_ $hdep ?_
  ))

/--
  Apply a proved callee spec at a `.call funcIdx :: is` site inside a `PWP` goal.
  Accepts ALL four callee spec forms automatically:
  - `PWP env body.instrs calleeSt (FuncPost Qcallee)`
  - `PartialTriple env Pcallee body.instrs (FuncPost Qcallee)`
  - `WasmWP env body.instrs calleeSt (FuncPost Qcallee)` (lifted via `WasmWP.toPWP`)
  - `WasmTriple env Pcallee body.instrs (FuncPost Qcallee)` (lifted via `WasmWP.toPWP`)
-/
macro "pwp_call" henv:term:arg hdec:term:arg hcallee:term:arg : tactic =>
  `(tactic| (
    first
    | refine Wasm.Hoare.pwp_call $henv $hdec (by rfl) ($hcallee) ?_
    | refine Wasm.Hoare.pwp_call $henv $hdec (by rfl) ($hcallee _ ?_) ?_
    | refine Wasm.Hoare.pwp_call_wp $henv $hdec (by rfl) ($hcallee) ?_
    | refine Wasm.Hoare.pwp_call_wp $henv $hdec (by rfl) ($hcallee _ ?_) ?_
  ))

/--
  Apply the partial-correctness loop rule (`Wasm.Hoare.pwp_loop`) with invariant `Inv`
  (pure fuel induction — NO termination measure required!).
-/
macro "pwp_loop" Inv:term:arg : tactic =>
  `(tactic| (
    refine Wasm.Hoare.pwp_loop (Inv := $Inv) ?_ ?_
  ))

/--
  Apply the Region Frame Rule for `PWP` / `PartialTriple` (`pwp_frame` or `PWP.frame`),
  specifying the write-byte region `W`, write-global set `G`, and dependence witness `hdep`.
-/
macro "pwp_frame" W:term:arg G:term:arg hdep:term:arg : tactic =>
  `(tactic| (
    first
    | refine Wasm.Hoare.pwp_frame (W := $W) (G := $G) ?_ ?_ $hdep ?_
    | refine Wasm.Hoare.PWP.frame (W := $W) (G := $G) ?_ ?_ $hdep ?_ ?_
  ))

/--
  Apply a proved callee spec at a `.call funcIdx :: is` site inside a `PWPn` goal.
  Automatically tries fuel-decrement `pwpn_call` (`n + 1 → n`), same-fuel `pwpn_call_same`,
  unbounded `pwpn_call_pwp`, and total `pwpn_call_wp`.
-/
macro "pwpn_call" henv:term:arg hdec:term:arg hcallee:term:arg : tactic =>
  `(tactic| (
    first
    | refine Wasm.Hoare.pwpn_call $henv $hdec (by rfl) ($hcallee) ?_
    | refine Wasm.Hoare.pwpn_call $henv $hdec (by rfl) ($hcallee _ ?_) ?_
    | refine Wasm.Hoare.pwpn_call_same $henv $hdec (by rfl) ($hcallee) ?_
    | refine Wasm.Hoare.pwpn_call_same $henv $hdec (by rfl) ($hcallee _ ?_) ?_
    | refine Wasm.Hoare.pwpn_call_pwp $henv $hdec (by rfl) ($hcallee) ?_
    | refine Wasm.Hoare.pwpn_call_pwp $henv $hdec (by rfl) ($hcallee _ ?_) ?_
    | refine Wasm.Hoare.pwpn_call_wp $henv $hdec (by rfl) ($hcallee) ?_
    | refine Wasm.Hoare.pwpn_call_wp $henv $hdec (by rfl) ($hcallee _ ?_) ?_
  ))

/--
  Apply the fuel-bounded partial-correctness loop rule (`Wasm.Hoare.pwpn_loop`) with invariant `Inv`.
-/
macro "pwpn_loop" Inv:term:arg : tactic =>
  `(tactic| (
    refine Wasm.Hoare.pwpn_loop (Inv := $Inv) ?_ ?_
  ))

/--
  Apply the Region Frame Rule for `PWPn` / `PartialTripleN` (`pwpn_frame` or `PWPn.frame`).
-/
macro "pwpn_frame" W:term:arg G:term:arg hdep:term:arg : tactic =>
  `(tactic| (
    first
    | refine Wasm.Hoare.pwpn_frame (W := $W) (G := $G) ?_ ?_ $hdep ?_
    | refine Wasm.Hoare.PWPn.frame (W := $W) (G := $G) ?_ ?_ $hdep ?_ ?_
  ))

/--
  Discharge common `setAt`, `Disjoint`, `Modifies`, and `write32Raw`/`write8Raw`
  disjoint-region preservation side conditions without bare `simp`.
-/
macro "wasm_disjoint" : tactic =>
  `(tactic| (
    first
    | exact Wasm.Hoare.Disjoint.empty_left _
    | exact Wasm.Hoare.Disjoint.empty_right _
    | exact Wasm.Hoare.Disjoint.range_of_le_left (by wasm_bounds)
    | exact Wasm.Hoare.Disjoint.range_of_le_right (by wasm_bounds)
    | exact Wasm.Hoare.Modifies.refl _ _ _
    | exact Wasm.Hoare.Modifies.localOnly
    | exact Wasm.Hoare.Modifies.globalSet (by first | rfl | assumption | decide | omega)
    | (apply Wasm.VCG.setAt_ne; first | assumption | decide | omega)
    | (apply Wasm.Hoare.write32Raw_read32_same; wasm_bounds)
    | (apply Wasm.Hoare.write32Raw_read32_disjoint <;> first | wasm_bounds | (left; wasm_bounds) | (right; wasm_bounds))
    | (apply Wasm.Hoare.write32Raw_read8_disjoint <;> first | wasm_bounds | (left; wasm_bounds) | (right; wasm_bounds))
    | (apply Wasm.Hoare.write8Raw_read8_disjoint; first | assumption | (intro _h; have _hn := congrArg UInt32.toNat _h; omega))
  ))

end Wasm.VCG
