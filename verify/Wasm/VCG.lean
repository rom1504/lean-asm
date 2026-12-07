import Wasm.Hoare

/-!
  `Wasm.VCG` — Symbolic Verification Condition Generator & Tactics for `Wasm.Hoare`.

  Provides zero-TCB Lean 4 tactics built strictly on top of the proved rules in `Wasm.Hoare`:
  - `wasm_norm`: normalizes local/global maps (`setAt`, `initLocals`), `boolToU32`
    boolean-word conversions, and `Control` pattern matches.
  - `wasm_step` / `wasm_step_raw`: symbolically executes one Wasm32 instruction on a
    `WasmWP` goal, automatically discharging `effectiveAddr` and `ByteMem` bounds
    obligations via `omega` when possible, and threading `m'.sizeBytes = m.sizeBytes`
    across stores.
  - `wasm_vcg` / `wasm_vcg_raw`: drives `wasm_step` to fixpoint across all straight-line
    code and `if`/`block`/`br_if` branches, leaving ONLY mathematical verification
    conditions (and any `.call` / `.loop` sites).
  - `wasm_call`: plugs a proved callee `WasmTriple` into a `.call` instruction.
  - `wasm_frame`: applies the Region Frame Rule (`hoare_frame` / `DependsOnly.preserve`)
    and attempts to discharge disjointness obligations automatically.
-/

namespace Wasm.VCG

open Wasm Wasm.Hoare

-- =============================================================================
-- 1. Normalization Lemmas for Symbolic State Simplification
-- =============================================================================

theorem setAt_self (f : Nat → UInt32) (i : Nat) (v : UInt32) :
    setAt f i v i = v := by
  simp [setAt]

theorem setAt_ne (f : Nat → UInt32) {i j : Nat} (v : UInt32) (h : j ≠ i) :
    setAt f i v j = f j := by
  simp [setAt, beq_false_of_ne h]

theorem initLocals_zero (a : UInt32) (rest : List UInt32) :
    initLocals (a :: rest) 0 = a := rfl

theorem initLocals_succ (a : UInt32) (rest : List UInt32) (n : Nat) :
    initLocals (a :: rest) (n + 1) = initLocals rest n := rfl

theorem initLocals_nil (n : Nat) :
    initLocals [] n = 0 := rfl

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

-- =============================================================================
-- 2. Existential-Free Memory WP Lemmas (Clean Linear Bounds for `omega`)
-- =============================================================================

theorem wp_i32Load_add {env align off is locals globals mem base rest Q}
    (hnoWrap : base.toNat + off.toNat < 2 ^ 32)
    (hbounds : base.toNat + off.toNat + 4 ≤ mem.sizeBytes)
    (h : WasmWP env is ⟨locals, globals, mem, mem.read32 (base + off) :: rest⟩ Q) :
    WasmWP env (.i32Load align off :: is) ⟨locals, globals, mem, base :: rest⟩ Q := by
  have hsum : (base + off).toNat = base.toNat + off.toNat := by
    rw [UInt32.toNat_add, Nat.mod_eq_of_lt hnoWrap]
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
  have hsum : (base + off).toNat = base.toNat + off.toNat := by
    rw [UInt32.toNat_add, Nat.mod_eq_of_lt hnoWrap]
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
  have hsum : (base + off).toNat = base.toNat + off.toNat := by
    rw [UInt32.toNat_add, Nat.mod_eq_of_lt hnoWrap]
  exact wp_i32Store (effectiveAddr_of_lt hnoWrap) (by rw [hsum]; exact hbounds) h

theorem wp_i32Store0_raw {env align is locals globals mem val base rest Q}
    (hbounds : base.toNat + 4 ≤ mem.sizeBytes)
    (h : WasmWP env is ⟨locals, globals, write32Raw mem base val, rest⟩ Q) :
    WasmWP env (.i32Store align 0 :: is) ⟨locals, globals, mem, val :: base :: rest⟩ Q :=
  wp_i32Store_raw (effectiveAddr_zero base) hbounds h

theorem wp_i32Store_raw_add {env align off is locals globals mem val base rest Q}
    (hnoWrap : base.toNat + off.toNat < 2 ^ 32)
    (hbounds : base.toNat + off.toNat + 4 ≤ mem.sizeBytes)
    (h : WasmWP env is ⟨locals, globals, write32Raw mem (base + off) val, rest⟩ Q) :
    WasmWP env (.i32Store align off :: is) ⟨locals, globals, mem, val :: base :: rest⟩ Q := by
  have hsum : (base + off).toNat = base.toNat + off.toNat := by
    rw [UInt32.toNat_add, Nat.mod_eq_of_lt hnoWrap]
  exact wp_i32Store_raw (effectiveAddr_of_lt hnoWrap) (by rw [hsum]; exact hbounds) h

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
  have hsum : (base + off).toNat = base.toNat + off.toNat := by
    rw [UInt32.toNat_add, Nat.mod_eq_of_lt hnoWrap]
  exact wp_i32Store8 (effectiveAddr_of_lt hnoWrap) (by rw [hsum]; exact hbounds) h

theorem wp_i32Store8_0_raw {env align is locals globals mem val base rest Q}
    (hbounds : base.toNat + 1 ≤ mem.sizeBytes)
    (h : WasmWP env is ⟨locals, globals, write8Raw mem base val, rest⟩ Q) :
    WasmWP env (.i32Store8 align 0 :: is) ⟨locals, globals, mem, val :: base :: rest⟩ Q :=
  wp_i32Store8_raw (effectiveAddr_zero base) hbounds h

theorem wp_i32Store8_raw_add {env align off is locals globals mem val base rest Q}
    (hnoWrap : base.toNat + off.toNat < 2 ^ 32)
    (hbounds : base.toNat + off.toNat + 1 ≤ mem.sizeBytes)
    (h : WasmWP env is ⟨locals, globals, write8Raw mem (base + off) val, rest⟩ Q) :
    WasmWP env (.i32Store8 align off :: is) ⟨locals, globals, mem, val :: base :: rest⟩ Q := by
  have hsum : (base + off).toNat = base.toNat + off.toNat := by
    rw [UInt32.toNat_add, Nat.mod_eq_of_lt hnoWrap]
  exact wp_i32Store8_raw (effectiveAddr_of_lt hnoWrap) (by rw [hsum]; exact hbounds) h

-- =============================================================================
-- 3. Symbolic VCG Tactics (`wasm_norm`, `wasm_step`, `wasm_vcg`, `wasm_call`, `wasm_frame`)
-- =============================================================================

/-- Normalize symbolic Wasm state expressions (local/global lookups, `boolToU32`, `sizeBytes`). -/
macro "wasm_norm" : tactic =>
  `(tactic| (
    try simp only [
      setAt, initLocals, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      List.getElem?_nil, Option.getD_some, Option.getD_none,
      beq_self_eq_true, Nat.beq_eq, Bool.false_eq_true, ↓reduceIte,
      boolToU32_ne_zero, boolToU32_eq_zero, boolToU32_or, boolToU32_and,
      write32Raw_sizeBytes, write8Raw_sizeBytes
    ]
    try dsimp only
  ))

/-- Attempt to automatically discharge a bounds / no-wrap side condition. -/
macro "wasm_bounds" : tactic =>
  `(tactic| (
    try dsimp only at *
    try simp only [write32Raw_sizeBytes, write8Raw_sizeBytes, UInt32.toNat_zero, UInt32.toNat_ofNat]
    first | assumption | omega | decide | (simp; omega)
  ))

/--
  Execute one symbolic step on a `WasmWP` goal using the proved Hoare/WP rules
  from `Wasm.Hoare`. Uses abstract `store32`/`store8` hypotheses (`∀ m', mem.store32 ... = some m' → ...`)
  and automatically threads `m'.sizeBytes = m.sizeBytes`.
-/
macro "wasm_step" : tactic =>
  `(tactic| (
    first
    | (apply wp_nil; try dsimp only)
    | (apply wp_ret; try dsimp only)
    | (apply wp_br; try dsimp only)
    | (apply wp_nop)
    | (apply wp_drop)
    | (apply wp_select)
    | (apply wp_i32Const)
    | (apply wp_i64Const)
    | (apply wp_localGet; wasm_norm)
    | (apply wp_localSet)
    | (apply wp_localTee)
    | (apply wp_globalGet; wasm_norm)
    | (apply wp_globalSet)
    | (apply wp_i32Eqz; wasm_norm)
    | (apply wp_i32Eq; wasm_norm)
    | (apply wp_i32Ne; wasm_norm)
    | (apply wp_i32LtS; wasm_norm)
    | (apply wp_i32LtU; wasm_norm)
    | (apply wp_i32GtS; wasm_norm)
    | (apply wp_i32GtU; wasm_norm)
    | (apply wp_i32LeS; wasm_norm)
    | (apply wp_i32LeU; wasm_norm)
    | (apply wp_i32GeS; wasm_norm)
    | (apply wp_i32GeU; wasm_norm)
    | (apply wp_i32Add)
    | (apply wp_i32Sub)
    | (apply wp_i32Mul)
    | (apply wp_i32And; wasm_norm)
    | (apply wp_i32Or; wasm_norm)
    | (apply wp_i32Xor)
    | (apply wp_i32Shl)
    | (apply wp_i32ShrS)
    | (apply wp_i32ShrU)
    | (apply wp_i64Eq; wasm_norm)
    | (apply wp_i64Ne; wasm_norm)
    | (apply wp_i64Or)
    | (apply wp_i64Shl)
    | (apply wp_i64ExtendI32U)
    | (apply wp_i32Load0 <;> try wasm_bounds)
    | (apply wp_i32Load_add <;> try wasm_bounds)
    | (apply wp_i32Load8U0 <;> try wasm_bounds)
    | (apply wp_i32Load8U_add <;> try wasm_bounds)
    | (apply wp_i32Store0 <;> first | wasm_bounds | (intro _m _hm; have _hsz := ByteMem.store32_sizeBytes _hm) | skip)
    | (apply wp_i32Store_add <;> first | wasm_bounds | (intro _m _hm; have _hsz := ByteMem.store32_sizeBytes _hm) | skip)
    | (apply wp_i32Store8_0 <;> first | wasm_bounds | (intro _m _hm; have _hsz := ByteMem.store8_sizeBytes _hm) | skip)
    | (apply wp_i32Store8_add <;> first | wasm_bounds | (intro _m _hm; have _hsz := ByteMem.store8_sizeBytes _hm) | skip)
    | (apply wp_memoryFill <;> first | wasm_bounds | (intro _m _hm; have _hsz := ByteMem.fillBytes_sizeBytes _hm) | skip)
    | (apply wp_block)
    | (apply wp_ifElse <;> (intro _h; try simp only [boolToU32_ne_zero, boolToU32_eq_zero, boolToU32_or, boolToU32_and] at _h; wasm_norm))
    | (apply wp_brIf <;> (intro _h; try simp only [boolToU32_ne_zero, boolToU32_eq_zero, boolToU32_or, boolToU32_and] at _h; wasm_norm))
  ))

/--
  Variant of `wasm_step` that updates memory concretely via `write32Raw` / `write8Raw`
  (definitionally equal to `Kernel.write32` / `Kernel.write8`), ideal for exact-state
  functional correctness specs.
-/
macro "wasm_step_raw" : tactic =>
  `(tactic| (
    first
    | (apply wp_nil; try dsimp only)
    | (apply wp_ret; try dsimp only)
    | (apply wp_br; try dsimp only)
    | (apply wp_nop)
    | (apply wp_drop)
    | (apply wp_select)
    | (apply wp_i32Const)
    | (apply wp_i64Const)
    | (apply wp_localGet; wasm_norm)
    | (apply wp_localSet)
    | (apply wp_localTee)
    | (apply wp_globalGet; wasm_norm)
    | (apply wp_globalSet)
    | (apply wp_i32Eqz; wasm_norm)
    | (apply wp_i32Eq; wasm_norm)
    | (apply wp_i32Ne; wasm_norm)
    | (apply wp_i32LtS; wasm_norm)
    | (apply wp_i32LtU; wasm_norm)
    | (apply wp_i32GtS; wasm_norm)
    | (apply wp_i32GtU; wasm_norm)
    | (apply wp_i32LeS; wasm_norm)
    | (apply wp_i32LeU; wasm_norm)
    | (apply wp_i32GeS; wasm_norm)
    | (apply wp_i32GeU; wasm_norm)
    | (apply wp_i32Add)
    | (apply wp_i32Sub)
    | (apply wp_i32Mul)
    | (apply wp_i32And; wasm_norm)
    | (apply wp_i32Or; wasm_norm)
    | (apply wp_i32Xor)
    | (apply wp_i32Shl)
    | (apply wp_i32ShrS)
    | (apply wp_i32ShrU)
    | (apply wp_i32Load0 <;> try wasm_bounds)
    | (apply wp_i32Load_add <;> try wasm_bounds)
    | (apply wp_i32Load8U0 <;> try wasm_bounds)
    | (apply wp_i32Load8U_add <;> try wasm_bounds)
    | (apply wp_i32Store0_raw <;> try wasm_bounds)
    | (apply wp_i32Store_raw_add <;> try wasm_bounds)
    | (apply wp_i32Store8_0_raw <;> try wasm_bounds)
    | (apply wp_i32Store8_raw_add <;> try wasm_bounds)
    | (apply wp_memoryFill <;> first | wasm_bounds | (intro _m _hm; have _hsz := ByteMem.fillBytes_sizeBytes _hm) | skip)
    | (apply wp_block)
    | (apply wp_ifElse <;> (intro _h; try simp only [boolToU32_ne_zero, boolToU32_eq_zero, boolToU32_or, boolToU32_and] at _h; wasm_norm))
    | (apply wp_brIf <;> (intro _h; try simp only [boolToU32_ne_zero, boolToU32_eq_zero, boolToU32_or, boolToU32_and] at _h; wasm_norm))
  ))

/--
  Full symbolic VCG tactic: repeatedly steps through a `WasmWP` goal across all
  branches, discharging bounds/effectiveAddr obligations automatically and leaving
  only the mathematical verification conditions (and any `.call` / `.loop` sites).
-/
macro "wasm_vcg" : tactic =>
  `(tactic| (
    repeat (any_goals wasm_step)
    all_goals try wasm_norm
    all_goals try simp only [true_and, and_true, and_self, or_true, true_or]
    all_goals try trivial
  ))

/-- Exact-write variant of `wasm_vcg` using `write32Raw` / `write8Raw`. -/
macro "wasm_vcg_raw" : tactic =>
  `(tactic| (
    repeat (any_goals wasm_step_raw)
    all_goals try wasm_norm
    all_goals try simp only [true_and, and_true, and_self, or_true, true_or]
    all_goals try trivial
  ))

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

end Wasm.VCG
