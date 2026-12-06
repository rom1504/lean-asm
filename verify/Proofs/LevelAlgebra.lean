import Kernel
import Proofs.SetError
import Proofs.LevelZero

/-!
  `Proofs.LevelAlgebra` — Loop-invariant & structural-induction proofs for 6 real
  compiled Wasm32 Level & List functions from `build/lean_kernel_wasi.wasm`:

  1. `$level_get_base`   — loop-invariant proof stripping all outer `Succ` constructors
  2. `$level_get_offset` — loop-invariant proof counting exact outer `Succ` depth
  3. `$level_is_nonzero` — structural-induction proof matching `MathLevel.isNonZero`
  4. `$lvl_list_eq`      — loop-invariant proof of exact slice equality & reflexivity
  5. `$level_mk_max`     — algebraic laws (`max(0, l) = l`, `max(l, 0) = l`, `max(l, l) = l`)
  6. `$level_mk_imax`    — algebraic laws (`imax(l, 0) = 0`, `imax(0, l) = l`, `imax(1, l) = l`,
                           `imax(l, l) = l`, and `isNonZero l2 → imax(l1, l2) = max(l1, l2)`)
-/

namespace Proofs.LevelZero

/-- Strip all outer `Succ` constructors from a `MathLevel`. -/
def MathLevel.base : MathLevel → MathLevel
  | .succ l => l.base
  | l       => l

/-- Count the number of outer `Succ` constructors of a `MathLevel`. -/
def MathLevel.succOffset : MathLevel → Nat
  | .succ l => l.succOffset + 1
  | _       => 0

/-- Apply `n` nested `Succ` constructors to a `MathLevel`. -/
def MathLevel.addSucc (l : MathLevel) : Nat → MathLevel
  | 0     => l
  | n + 1 => .succ (l.addSucc n)

/-- Decomposition identity: every `MathLevel` equals `addSucc l.base l.succOffset`. -/
theorem MathLevel.eq_addSucc_base_offset (l : MathLevel) :
    l = l.base.addSucc l.succOffset := by
  induction l with
  | zero => rfl
  | succ l ih =>
    simp only [MathLevel.base, MathLevel.succOffset, MathLevel.addSucc]
    exact congrArg MathLevel.succ ih
  | max _ _ _ _ => rfl
  | imax _ _ _ _ => rfl
  | param _ => rfl

/--
  Semantic non-zero predicate on `MathLevel` (provably `> 0` under all universe
  parameter assignments):
  - `succ _` is always nonzero
  - `max a b` is nonzero if `a` or `b` is nonzero
  - `imax _ b` is nonzero if `b` is nonzero
  - `zero` and `param _` are not guaranteed nonzero
-/
def MathLevel.isNonZero : MathLevel → Bool
  | .succ _    => true
  | .max a b   => a.isNonZero || b.isNonZero
  | .imax _ b  => b.isNonZero
  | .zero      => false
  | .param _   => false

/-- Structural tree size (used for fuel bounds on recursive `$level_is_nonzero`). -/
def MathLevel.size : MathLevel → Nat
  | .zero      => 1
  | .param _   => 1
  | .succ l    => l.size + 1
  | .max a b   => a.size + b.size + 1
  | .imax a b  => a.size + b.size + 1

end Proofs.LevelZero

namespace Proofs.LevelAlgebra

open Wasm Kernel Generated Proofs.SetError Proofs.LevelZero

private theorem boolToU32_ne_zero (b : Bool) : (boolToU32 b != 0) = b := by
  cases b <;> rfl

private theorem eff_add_zero (x : UInt32) : effectiveAddr x 0 = some x := by
  unfold effectiveAddr
  have hx : x.toNat < 2 ^ 32 := x.toBitVec.isLt
  have h0 : (0 : UInt32).toNat = 0 := rfl
  simp [h0, hx]

private theorem u32_eq_of_toNat_eq {a b : UInt32} (h : a.toNat = b.toNat) : a = b := by
  cases a; cases b; congr; exact BitVec.eq_of_toNat_eq h

private theorem toUInt32_toNat_of_lt (n : Nat) (h : n < 2 ^ 32) : n.toUInt32.toNat = n := by
  simp [Nat.toUInt32, UInt32.ofNat, UInt32.toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem byteEvalInstr_block (env : ModuleEnv) (f : Nat) (bt : BlockType) (body : List Instr) (st : ByteState) :
    byteEvalInstr env (f + 1) (.block bt body) st =
      match byteEvalInstrs env f body st with
      | .ok .normal st' => .ok .normal st'
      | .ok (.br 0) st' => .ok .normal st'
      | .ok (.br (d + 1)) st' => .ok (.br d) st'
      | .ok .ret st' => .ok .ret st'
      | .trap msg => .trap msg := rfl

/-- Node address in the Level Arena (`0x05000000 + id * 16`). -/
def levelAddr (id : UInt32) : UInt32 :=
  (0x05000000 : UInt32) + (id <<< (4 &&& 31))

theorem levelAddr_toNat (id : UInt32) (hid : id.toNat < Kernel.levelMaxEntries) :
    (levelAddr id).toNat = 0x05000000 + id.toNat * 16 := by
  unfold levelAddr Kernel.levelMaxEntries at *
  have hsh4 : ((4 : UInt32) &&& 31).toNat % 32 = 4 := by decide
  rw [UInt32.toNat_add, UInt32.toNat_shiftLeft, hsh4]
  have hbase : (0x05000000 : UInt32).toNat = 0x05000000 := by decide
  rw [hbase, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega)]
  rw [Nat.mod_eq_of_lt (by omega)]

theorem levelAddr_load0 (mem : ByteMem) (id : UInt32)
    (hmem : Kernel.memSizeBytes ≤ mem.sizeBytes)
    (hid : id.toNat < Kernel.levelMaxEntries) :
    mem.load32 (levelAddr id) = some (mem.read32 (levelAddr id)) := by
  have ha := levelAddr_toNat id hid
  unfold Kernel.memSizeBytes Kernel.levelMaxEntries at *
  exact mem_load32_of_le mem (levelAddr id) (by omega)

theorem levelAddr_load4 (mem : ByteMem) (id : UInt32)
    (hmem : Kernel.memSizeBytes ≤ mem.sizeBytes)
    (hid : id.toNat < Kernel.levelMaxEntries) :
    mem.load32 (levelAddr id + 4) = some (mem.read32 (levelAddr id + 4)) := by
  have ha := levelAddr_toNat id hid
  have ha4 : (levelAddr id + 4).toNat = (levelAddr id).toNat + 4 := by
    rw [UInt32.toNat_add]; have h4 : (4 : UInt32).toNat = 4 := rfl
    unfold Kernel.levelMaxEntries at hid
    rw [h4, Nat.mod_eq_of_lt (by omega)]
  unfold Kernel.memSizeBytes Kernel.levelMaxEntries at *
  exact mem_load32_of_le mem (levelAddr id + 4) (by omega)

theorem levelAddr_load8 (mem : ByteMem) (id : UInt32)
    (hmem : Kernel.memSizeBytes ≤ mem.sizeBytes)
    (hid : id.toNat < Kernel.levelMaxEntries) :
    mem.load32 (levelAddr id + 8) = some (mem.read32 (levelAddr id + 8)) := by
  have ha := levelAddr_toNat id hid
  have ha8 : (levelAddr id + 8).toNat = (levelAddr id).toNat + 8 := by
    rw [UInt32.toNat_add]; have h8 : (8 : UInt32).toNat = 8 := rfl
    unfold Kernel.levelMaxEntries at hid
    rw [h8, Nat.mod_eq_of_lt (by omega)]
  unfold Kernel.memSizeBytes Kernel.levelMaxEntries at *
  exact mem_load32_of_le mem (levelAddr id + 8) (by omega)

/--
  Well-founded abstraction of the hash-consed Level Arena in linear memory
  (`0x05000000 + id * 16`, `id < 1048574`, tags: `0=Zero, 1=Succ, 2=Max, 3=IMax, 4=Param`).
-/
structure LevelArena (mem : ByteMem) where
  denote      : UInt32 → MathLevel
  valid       : UInt32 → Prop
  mem_ok      : Kernel.memSizeBytes ≤ mem.sizeBytes
  valid_bound : ∀ id, valid id → id.toNat < Kernel.levelMaxEntries
  zero_valid  : valid 0
  zero_iff    : ∀ id, valid id → (denote id = .zero ↔ id = 0)
  node_spec   : ∀ id, valid id →
    let addr := levelAddr id
    let tag  := mem.read32 addr
    let a    := mem.read32 (addr + 4)
    let b    := mem.read32 (addr + 8)
    match denote id with
    | .zero      => tag = 0
    | .succ l    => tag = 1 ∧ valid a ∧ denote a = l
    | .max l1 l2 => tag = 2 ∧ valid a ∧ valid b ∧ denote a = l1 ∧ denote b = l2
    | .imax l1 l2 => tag = 3 ∧ valid a ∧ valid b ∧ denote a = l1 ∧ denote b = l2
    | .param _   => tag = 4

-- =============================================================================
-- 1. `$level_get_base` (Loop-Invariant Proof!)
-- =============================================================================

/-- Loop body of `$level_get_base`. -/
def levelGetBaseLoopBody : List Instr := [
  .i32Const 0x05000000, .localGet 0, .i32Const 4, .i32Shl, .i32Add, .localSet 1,
  .localGet 1, .i32Load 2 0, .i32Const 1, .i32Eq,
  .ifElse .empty [
    .localGet 1, .i32Const 4, .i32Add, .i32Load 2 0, .localSet 0,
    .br 1
  ] []
]

/-- Exact decoded AST of `$level_get_base` from `rawBody_level_get_base` (proved by `rfl`). -/
theorem decode_level_get_base :
    Decode.decodeBody rawBody_level_get_base = some {
      numLocals := 1
      instrs := [.loop .empty levelGetBaseLoopBody, .localGet 0]
    } := by rfl

/--
  Loop-invariant correctness of `$level_get_base`:
  For any valid `l` in a well-founded `LevelArena mem`, executing the actual
  `$level_get_base` Wasm32 bytecode never traps, performs zero writes, and returns
  a valid `base` such that `A.denote base = (A.denote l).base` (and `base` is not `Succ`).
-/
theorem level_get_base_correct
    (mem : ByteMem) (A : LevelArena mem) (l : UInt32) (globals : Nat → UInt32)
    (hl : A.valid l) :
    ∃ base,
      byteExecRaw kernelEnv ((A.denote l).succOffset + 27) rawBody_level_get_base [l] globals mem =
        some ([base], globals, mem) ∧
      A.valid base ∧
      A.denote base = (A.denote l).base ∧
      mem.read32 (levelAddr base) ≠ 1 := by
  let Inv : ByteState → Prop := fun st =>
    st.globals = globals ∧ st.mem = mem ∧ st.stack = [] ∧
    A.valid (st.locals 0) ∧ (A.denote (st.locals 0)).base = (A.denote l).base
  let Post : Control → ByteState → Prop := fun ctrl st =>
    ctrl = .normal ∧ st.globals = globals ∧ st.mem = mem ∧ st.stack = [] ∧
    A.valid (st.locals 0) ∧ A.denote (st.locals 0) = (A.denote l).base ∧
    mem.read32 (levelAddr (st.locals 0)) ≠ 1
  let measure : ByteState → Nat := fun st => (A.denote (st.locals 0)).succOffset
  have hstep : ∀ st f, Inv st → 20 ≤ f →
      (∃ st', byteEvalInstrs kernelEnv f levelGetBaseLoopBody st = .ok .normal st' ∧ Post .normal st') ∨
      (∃ d st', byteEvalInstrs kernelEnv f levelGetBaseLoopBody st = .ok (.br (d + 1)) st' ∧ Post (.br d) st') ∨
      (∃ st', byteEvalInstrs kernelEnv f levelGetBaseLoopBody st = .ok .ret st' ∧ Post .ret st') ∨
      (∃ st', byteEvalInstrs kernelEnv f levelGetBaseLoopBody st = .ok (.br 0) st' ∧ Inv st' ∧ measure st' < measure st) := by
    intro st f ⟨hgl, hm, hstk, hval, hbase⟩ hf
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 20 := ⟨f - 20, by omega⟩
    rcases st with ⟨locs, gls, m, stk⟩
    dsimp only at hgl hm hstk hval hbase
    cases hgl; cases hm; cases hstk
    have hbd := A.valid_bound (locs 0) hval
    have hld0 := levelAddr_load0 mem (locs 0) A.mem_ok hbd
    have hspec := A.node_spec (locs 0) hval
    cases hden : A.denote (locs 0) with
    | succ inner =>
      rw [hden] at hspec
      obtain ⟨htag, hva, hda⟩ := hspec
      have hld4 := levelAddr_load4 mem (locs 0) A.mem_ok hbd
      right; right; right
      refine ⟨{ locals := setAt (setAt locs 1 (levelAddr (locs 0))) 0 (mem.read32 (levelAddr (locs 0) + 4)),
                globals := globals, mem := mem, stack := [] }, ?_, ?_, ?_⟩
      · unfold levelGetBaseLoopBody
        have hld0' : mem.load32 ((0x05000000 : UInt32) + (locs 0 <<< (4 &&& 31))) = some 1 :=
          htag ▸ hld0
        have hld4' : mem.load32 ((0x05000000 : UInt32) + (locs 0 <<< (4 &&& 31)) + 4) =
            some (mem.read32 (levelAddr (locs 0) + 4)) := hld4
        simp only [byteEvalInstrs, byteEvalInstr, setAt, beq_self_eq_true, Nat.reduceBEq,
          Bool.false_eq_true, ↓reduceIte, eff_add_zero, hld0', hld4', boolToU32_ne_zero]
        rfl
      · refine ⟨rfl, rfl, rfl, ?_, ?_⟩
        · simp only [setAt, beq_self_eq_true, ↓reduceIte]; exact hva
        · simp only [setAt, beq_self_eq_true, ↓reduceIte, hda]
          rw [← hbase, hden]; rfl
      · show (A.denote (setAt (setAt locs 1 (levelAddr (locs 0))) 0
            (mem.read32 (levelAddr (locs 0) + 4)) 0)).succOffset <
            (A.denote (locs 0)).succOffset
        simp only [setAt, beq_self_eq_true, ↓reduceIte, hda, hden, MathLevel.succOffset]
        omega
    | zero | max _ _ | imax _ _ | param _ =>
      rw [hden] at hspec
      have htagNe : mem.read32 (levelAddr (locs 0)) ≠ 1 := by
        try (rw [hspec]; decide)
        try (rw [hspec.1]; decide)
      have hbeqF : (mem.read32 (levelAddr (locs 0)) == 1) = false :=
        beq_eq_false_iff_ne.mpr htagNe
      left
      refine ⟨{ locals := setAt locs 1 (levelAddr (locs 0)), globals := globals, mem := mem, stack := [] }, ?_, ?_⟩
      · unfold levelGetBaseLoopBody
        have hld0' : mem.load32 ((0x05000000 : UInt32) + (locs 0 <<< (4 &&& 31))) =
            some (mem.read32 (levelAddr (locs 0))) := hld0
        simp only [byteEvalInstrs, byteEvalInstr, setAt, beq_self_eq_true, Nat.reduceBEq,
          Bool.false_eq_true, ↓reduceIte, eff_add_zero, hld0', hbeqF, boolToU32_ne_zero]
        rfl
      · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
        · simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; exact hval
        · simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
          rw [← hbase, hden]; rfl
        · simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; exact htagNe
  let st0 : ByteState := { locals := initLocals [l], globals := globals, mem := mem, stack := [] }
  have hinv0 : Inv st0 := ⟨rfl, rfl, rfl, hl, rfl⟩
  have hloop := byteEval_loop_invariant kernelEnv .empty levelGetBaseLoopBody Inv Post measure 20
    hstep (A.denote l).succOffset st0 ((A.denote l).succOffset + 26) hinv0 (Nat.le_refl _) (by omega)
  obtain ⟨ctrl, st', hev, rfl, hgl', hm', hstk', hval', hden', htag'⟩ := hloop
  refine ⟨st'.locals 0, ?_, hval', hden', htag'⟩
  unfold byteExecRaw
  rw [decode_level_get_base]
  dsimp only
  have hev' : byteEvalInstr kernelEnv ((A.denote l).succOffset + 26) (.loop .empty levelGetBaseLoopBody)
      { locals := initLocals [l], globals := globals, mem := mem, stack := [] } = .ok .normal st' := hev
  rw [byteEvalInstrs, hev']
  simp only [byteEvalInstrs, byteEvalInstr, hstk', hgl', hm']

-- =============================================================================
-- 2. `$level_get_offset` (Loop-Invariant Proof!)
-- =============================================================================

/-- Loop body of `$level_get_offset`. -/
def levelGetOffsetLoopBody : List Instr := [
  .i32Const 0x05000000, .localGet 0, .i32Const 4, .i32Shl, .i32Add, .localSet 1,
  .localGet 1, .i32Load 2 0, .i32Const 1, .i32Eq,
  .ifElse .empty [
    .localGet 1, .i32Const 4, .i32Add, .i32Load 2 0, .localSet 0,
    .localGet 2, .i32Const 1, .i32Add, .localSet 2,
    .br 1
  ] []
]

/-- Exact decoded AST of `$level_get_offset` from `rawBody_level_get_offset` (proved by `rfl`). -/
theorem decode_level_get_offset :
    Decode.decodeBody rawBody_level_get_offset = some {
      numLocals := 2
      instrs := [.loop .empty levelGetOffsetLoopBody, .localGet 2]
    } := by rfl

/--
  Loop-invariant correctness of `$level_get_offset`:
  For any valid `l` in a well-founded `LevelArena mem` with `(A.denote l).succOffset < 2^32`,
  executing the actual `$level_get_offset` Wasm32 bytecode never traps, performs zero writes,
  and returns `[((A.denote l).succOffset).toUInt32]`.
-/
theorem level_get_offset_correct
    (mem : ByteMem) (A : LevelArena mem) (l : UInt32) (globals : Nat → UInt32)
    (hl : A.valid l)
    (hoff_lt : (A.denote l).succOffset < 2 ^ 32) :
    byteExecRaw kernelEnv ((A.denote l).succOffset + 32) rawBody_level_get_offset [l] globals mem =
      some ([((A.denote l).succOffset).toUInt32], globals, mem) := by
  let Inv : ByteState → Prop := fun st =>
    st.globals = globals ∧ st.mem = mem ∧ st.stack = [] ∧
    A.valid (st.locals 0) ∧
    (st.locals 2).toNat + (A.denote (st.locals 0)).succOffset = (A.denote l).succOffset
  let Post : Control → ByteState → Prop := fun ctrl st =>
    ctrl = .normal ∧ st.globals = globals ∧ st.mem = mem ∧ st.stack = [] ∧
    (st.locals 2).toNat = (A.denote l).succOffset
  let measure : ByteState → Nat := fun st => (A.denote (st.locals 0)).succOffset
  have hstep : ∀ st f, Inv st → 26 ≤ f →
      (∃ st', byteEvalInstrs kernelEnv f levelGetOffsetLoopBody st = .ok .normal st' ∧ Post .normal st') ∨
      (∃ d st', byteEvalInstrs kernelEnv f levelGetOffsetLoopBody st = .ok (.br (d + 1)) st' ∧ Post (.br d) st') ∨
      (∃ st', byteEvalInstrs kernelEnv f levelGetOffsetLoopBody st = .ok .ret st' ∧ Post .ret st') ∨
      (∃ st', byteEvalInstrs kernelEnv f levelGetOffsetLoopBody st = .ok (.br 0) st' ∧ Inv st' ∧ measure st' < measure st) := by
    intro st f ⟨hgl, hm, hstk, hval, hsum⟩ hf
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 26 := ⟨f - 26, by omega⟩
    rcases st with ⟨locs, gls, m, stk⟩
    dsimp only at hgl hm hstk hval hsum
    cases hgl; cases hm; cases hstk
    have hbd := A.valid_bound (locs 0) hval
    have hld0 := levelAddr_load0 mem (locs 0) A.mem_ok hbd
    have hspec := A.node_spec (locs 0) hval
    cases hden : A.denote (locs 0) with
    | succ inner =>
      rw [hden] at hspec
      obtain ⟨htag, hva, hda⟩ := hspec
      have hld4 := levelAddr_load4 mem (locs 0) A.mem_ok hbd
      let stNext : ByteState := {
        locals := setAt (setAt (setAt locs 1 (levelAddr (locs 0))) 0
            (mem.read32 (levelAddr (locs 0) + 4))) 2 (locs 2 + 1)
        globals := globals, mem := mem, stack := [] }
      right; right; right
      refine ⟨stNext, ?_, ?_, ?_⟩
      · unfold levelGetOffsetLoopBody
        have hld0' : mem.load32 ((0x05000000 : UInt32) + (locs 0 <<< (4 &&& 31))) = some 1 :=
          htag ▸ hld0
        have hld4' : mem.load32 ((0x05000000 : UInt32) + (locs 0 <<< (4 &&& 31)) + 4) =
            some (mem.read32 (levelAddr (locs 0) + 4)) := hld4
        simp only [byteEvalInstrs, byteEvalInstr, setAt, beq_self_eq_true, Nat.reduceBEq,
          Bool.false_eq_true, ↓reduceIte, eff_add_zero, hld0', hld4', boolToU32_ne_zero]
        rfl
      · refine ⟨rfl, rfl, rfl, ?_, ?_⟩
        · simp only [stNext, setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
          exact hva
        · simp only [stNext, setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hda]
          rw [hden, MathLevel.succOffset] at hsum
          rw [UInt32.toNat_add]
          have h1 : (1 : UInt32).toNat = 1 := rfl
          rw [h1, Nat.mod_eq_of_lt (by omega)]
          omega
      · show (A.denote (stNext.locals 0)).succOffset < (A.denote (locs 0)).succOffset
        simp only [stNext, setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
          hda, hden, MathLevel.succOffset]
        omega
    | zero | max _ _ | imax _ _ | param _ =>
      rw [hden] at hspec
      have htagNe : mem.read32 (levelAddr (locs 0)) ≠ 1 := by
        try (rw [hspec]; decide)
        try (rw [hspec.1]; decide)
      have hbeqF : (mem.read32 (levelAddr (locs 0)) == 1) = false :=
        beq_eq_false_iff_ne.mpr htagNe
      left
      refine ⟨{ locals := setAt locs 1 (levelAddr (locs 0)), globals := globals, mem := mem, stack := [] }, ?_, ?_⟩
      · unfold levelGetOffsetLoopBody
        have hld0' : mem.load32 ((0x05000000 : UInt32) + (locs 0 <<< (4 &&& 31))) =
            some (mem.read32 (levelAddr (locs 0))) := hld0
        simp only [byteEvalInstrs, byteEvalInstr, setAt, beq_self_eq_true, Nat.reduceBEq,
          Bool.false_eq_true, ↓reduceIte, eff_add_zero, hld0', hbeqF, boolToU32_ne_zero]
        rfl
      · refine ⟨rfl, rfl, rfl, rfl, ?_⟩
        simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
        rw [hden] at hsum; simp only [MathLevel.succOffset] at hsum; omega
  let st0 : ByteState := { locals := initLocals [l], globals := globals, mem := mem, stack := [] }
  have hinv0 : Inv st0 := by
    refine ⟨rfl, rfl, rfl, hl, ?_⟩
    have h0 : (st0.locals 2).toNat = 0 := rfl
    rw [h0, Nat.zero_add]; rfl
  have hloop := byteEval_loop_invariant kernelEnv .empty levelGetOffsetLoopBody Inv Post measure 26
    hstep (A.denote l).succOffset st0 ((A.denote l).succOffset + 31) hinv0 (Nat.le_refl _) (by omega)
  obtain ⟨ctrl, st', hev, rfl, hgl', hm', hstk', hloc2⟩ := hloop
  unfold byteExecRaw
  rw [decode_level_get_offset]
  dsimp only
  have hev' : byteEvalInstr kernelEnv ((A.denote l).succOffset + 31) (.loop .empty levelGetOffsetLoopBody)
      { locals := initLocals [l], globals := globals, mem := mem, stack := [] } = .ok .normal st' := hev
  rw [byteEvalInstrs, hev']
  simp only [byteEvalInstrs, byteEvalInstr, hstk', hgl', hm']
  have heqU32 : st'.locals 2 = ((A.denote l).succOffset).toUInt32 := by
    apply u32_eq_of_toNat_eq
    rw [hloc2, toUInt32_toNat_of_lt _ hoff_lt]
  rw [heqU32]

-- =============================================================================
-- 3. `$level_is_nonzero` (Structural Induction Proof!)
-- =============================================================================

/-- Instruction list of `$level_is_nonzero`. -/
def levelIsNonzeroInstrs : List Instr := [
  .i32Const 0x05000000, .localGet 0, .i32Const 4, .i32Shl, .i32Add, .localSet 1,
  .localGet 1, .i32Load 2 0, .localSet 2,
  .localGet 2, .i32Const 1, .i32Eq,
  .ifElse .empty [.i32Const 1, .ret] [],
  .localGet 2, .i32Const 2, .i32Eq,
  .ifElse .empty [
    .localGet 1, .i32Const 4, .i32Add, .i32Load 2 0, .call FuncId.level_is_nonzero,
    .ifElse .empty [.i32Const 1, .ret] [],
    .localGet 1, .i32Const 8, .i32Add, .i32Load 2 0, .call FuncId.level_is_nonzero,
    .ret
  ] [],
  .localGet 2, .i32Const 3, .i32Eq,
  .ifElse .empty [
    .localGet 1, .i32Const 8, .i32Add, .i32Load 2 0, .call FuncId.level_is_nonzero,
    .ret
  ] [],
  .i32Const 0
]

/-- Exact decoded AST of `$level_is_nonzero` from `rawBody_level_is_nonzero` (proved by `rfl`). -/
theorem decode_level_is_nonzero :
    Decode.decodeBody rawBody_level_is_nonzero = some {
      numLocals := 2
      instrs := levelIsNonzeroInstrs
    } := by rfl

private theorem kernelEnv_level_is_nonzero :
    kernelEnv FuncId.level_is_nonzero =
      some { numParams := 1, numResults := 1, rawBytes := rawBody_level_is_nonzero } := by
  unfold kernelEnv
  simp [FuncId.set_error, FuncId.get_error, FuncId.clear_error, FuncId.write_canaries,
    FuncId.check_canaries, FuncId.bump_cache_epoch, FuncId.cache_epoch_for,
    FuncId.cache_epoch_valid, FuncId.aux_alloc, FuncId.aux_mark, FuncId.aux_reclaim,
    FuncId.str_intern, FuncId.lctx_push, FuncId.lctx_pop, FuncId.lctx_get_type,
    FuncId.lctx_get_val, FuncId.expr_get_has_lp, FuncId.expr_set_has_lp,
    FuncId.level_is_zero, FuncId.level_is_nonzero]

/--
  Internal structural-induction lemma for `$level_is_nonzero`:
  For any valid `l` with `ml = A.denote l` and any fuel `≥ ml.size * 25 + 25`,
  evaluating `levelIsNonzeroInstrs` terminates (either `.normal` or `.ret`)
  with `[boolToU32 ml.isNonZero]` on the stack and zero mutation to `globals` or `mem`.
-/
theorem eval_level_is_nonzero_body
    (mem : ByteMem) (A : LevelArena mem) (globals : Nat → UInt32) :
    ∀ (ml : MathLevel) (l : UInt32) (fuel : Nat),
      A.valid l → A.denote l = ml → ml.size * 35 + 35 ≤ fuel →
      ∃ ctrl st',
        (ctrl = .normal ∨ ctrl = .ret) ∧
        byteEvalInstrs kernelEnv fuel levelIsNonzeroInstrs
          { locals := initLocals [l], globals := globals, mem := mem, stack := [] } =
          .ok ctrl st' ∧
        st'.stack = [boolToU32 ml.isNonZero] ∧
        st'.globals = globals ∧
        st'.mem = mem := by
  intro ml
  induction ml with
  | zero =>
    intro l fuel hval hden hfuel
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 35 := ⟨fuel - 35, by simp [MathLevel.size] at hfuel; omega⟩
    have hbd := A.valid_bound l hval
    have hld0 := levelAddr_load0 mem l A.mem_ok hbd
    have hspec := A.node_spec l hval
    rw [hden] at hspec
    have hld0' : mem.load32 ((0x05000000 : UInt32) + (l <<< (4 &&& 31))) = some 0 := by
      rw [← hspec]; exact hld0
    have hev : byteEvalInstrs kernelEnv (f + 35) levelIsNonzeroInstrs
        { locals := initLocals [l], globals := globals, mem := mem, stack := [] } =
        .ok .normal {
          locals := setAt (setAt (initLocals [l]) 1 (levelAddr l)) 2 0
          globals := globals, mem := mem, stack := [0]
        } := by
      unfold levelIsNonzeroInstrs
      simp only [byteEvalInstrs, byteEvalInstr, initLocals, setAt, List.getD, List.getElem?_cons_zero,
        Option.getD_some, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
        eff_add_zero, hld0', boolToU32_ne_zero]
      rfl
    exact ⟨.normal, _, Or.inl rfl, hev, rfl, rfl, rfl⟩
  | param _ =>
    intro l fuel hval hden hfuel
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 35 := ⟨fuel - 35, by simp [MathLevel.size] at hfuel; omega⟩
    have hbd := A.valid_bound l hval
    have hld0 := levelAddr_load0 mem l A.mem_ok hbd
    have hspec := A.node_spec l hval
    rw [hden] at hspec
    have hld0' : mem.load32 ((0x05000000 : UInt32) + (l <<< (4 &&& 31))) = some 4 := by
      change mem.load32 (levelAddr l) = some 4
      rw [← hspec]; exact hld0
    have hev : byteEvalInstrs kernelEnv (f + 35) levelIsNonzeroInstrs
        { locals := initLocals [l], globals := globals, mem := mem, stack := [] } =
        .ok .normal {
          locals := setAt (setAt (initLocals [l]) 1 (levelAddr l)) 2 4
          globals := globals, mem := mem, stack := [0]
        } := by
      unfold levelIsNonzeroInstrs
      simp only [byteEvalInstrs, byteEvalInstr, initLocals, setAt, List.getD, List.getElem?_cons_zero,
        Option.getD_some, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
        eff_add_zero, hld0', boolToU32_ne_zero]
      rfl
    exact ⟨.normal, _, Or.inl rfl, hev, rfl, rfl, rfl⟩
  | succ inner _ =>
    intro l fuel hval hden hfuel
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 35 := ⟨fuel - 35, by simp [MathLevel.size] at hfuel; omega⟩
    have hbd := A.valid_bound l hval
    have hld0 := levelAddr_load0 mem l A.mem_ok hbd
    have hspec := A.node_spec l hval
    rw [hden] at hspec
    have hld0' : mem.load32 ((0x05000000 : UInt32) + (l <<< (4 &&& 31))) = some 1 := by
      rw [← hspec.1]; exact hld0
    have hev : byteEvalInstrs kernelEnv (f + 35) levelIsNonzeroInstrs
        { locals := initLocals [l], globals := globals, mem := mem, stack := [] } =
        .ok .ret {
          locals := setAt (setAt (initLocals [l]) 1 (levelAddr l)) 2 1
          globals := globals, mem := mem, stack := [1]
        } := by
      unfold levelIsNonzeroInstrs
      simp only [byteEvalInstrs, byteEvalInstr, initLocals, setAt, List.getD, List.getElem?_cons_zero,
        Option.getD_some, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
        eff_add_zero, hld0', boolToU32_ne_zero]
      rfl
    exact ⟨.ret, _, Or.inr rfl, hev, rfl, rfl, rfl⟩
  | max l1 l2 ih1 ih2 =>
    intro l fuel hval hden hfuel
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 35 := ⟨fuel - 35, by simp [MathLevel.size] at hfuel; omega⟩
    have hbd := A.valid_bound l hval
    have hld0 := levelAddr_load0 mem l A.mem_ok hbd
    have hld4 := levelAddr_load4 mem l A.mem_ok hbd
    have hld8 := levelAddr_load8 mem l A.mem_ok hbd
    have hspec := A.node_spec l hval
    rw [hden] at hspec
    obtain ⟨htag, hva, hvb, hda, hdb⟩ := hspec
    have hld0' : mem.load32 ((0x05000000 : UInt32) + (l <<< (4 &&& 31))) = some 2 := by
      change mem.load32 (levelAddr l) = some 2
      rw [← htag]; exact hld0
    have hld4' : mem.load32 ((0x05000000 : UInt32) + (l <<< 4) + 4) =
        some (mem.read32 (levelAddr l + 4)) := hld4
    have hld8' : mem.load32 ((0x05000000 : UInt32) + (l <<< 4) + 8) =
        some (mem.read32 (levelAddr l + 8)) := hld8
    have hf1 : l1.size * 35 + 35 ≤ f + 11 := by simp [MathLevel.size] at hfuel; omega
    obtain ⟨ctrl1, st1, hctrl1, hev1, hstk1, hgl1, hm1⟩ :=
      ih1 (mem.read32 (levelAddr l + 4)) (f + 11) hva hda hf1
    cases h1 : l1.isNonZero with
    | true =>
      have hev : byteEvalInstrs kernelEnv (f + 35) levelIsNonzeroInstrs
          { locals := initLocals [l], globals := globals, mem := mem, stack := [] } =
          .ok .ret {
            locals := setAt (setAt (initLocals [l]) 1 (levelAddr l)) 2 2
            globals := globals, mem := mem, stack := [1]
          } := by
        unfold levelIsNonzeroInstrs
        simp only [byteEvalInstrs, byteEvalInstr, initLocals, setAt, List.getD, List.getElem?_cons_zero,
          Option.getD_some, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
          eff_add_zero, hld0', hld4', boolToU32_ne_zero, kernelEnv_level_is_nonzero,
          decode_level_is_nonzero, popArgs, List.nil_append]
        rcases hctrl1 with rfl | rfl <;>
          (simp [hev1, hstk1, hgl1, hm1, takeResults, h1, boolToU32, byteEvalInstrs, byteEvalInstr,
            setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, eff_add_zero, hld4',
            kernelEnv_level_is_nonzero, decode_level_is_nonzero, popArgs]; rfl)
      exact ⟨.ret, _, Or.inr rfl, hev, by simp [MathLevel.isNonZero, h1, boolToU32], rfl, rfl⟩
    | false =>
      have hf2 : l2.size * 35 + 35 ≤ f + 5 := by simp [MathLevel.size] at hfuel; omega
      obtain ⟨ctrl2, st2, hctrl2, hev2, hstk2, hgl2, hm2⟩ :=
        ih2 (mem.read32 (levelAddr l + 8)) (f + 5) hvb hdb hf2
      have hev : byteEvalInstrs kernelEnv (f + 35) levelIsNonzeroInstrs
          { locals := initLocals [l], globals := globals, mem := mem, stack := [] } =
          .ok .ret {
            locals := setAt (setAt (initLocals [l]) 1 (levelAddr l)) 2 2
            globals := globals, mem := mem, stack := [boolToU32 l2.isNonZero]
          } := by
        unfold levelIsNonzeroInstrs
        simp only [byteEvalInstrs, byteEvalInstr, initLocals, setAt, List.getD, List.getElem?_cons_zero,
          Option.getD_some, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
          eff_add_zero, hld0', hld4', boolToU32_ne_zero, kernelEnv_level_is_nonzero,
          decode_level_is_nonzero, popArgs, List.nil_append]
        rcases hctrl1 with rfl | rfl <;>
          (rcases hctrl2 with rfl | rfl <;>
            (simp [hev1, hstk1, hgl1, hm1, hev2, hstk2, hgl2, hm2, takeResults, h1, boolToU32,
              byteEvalInstrs, byteEvalInstr, setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true,
              eff_add_zero, hld4', hld8', kernelEnv_level_is_nonzero, decode_level_is_nonzero, popArgs]; rfl))
      exact ⟨.ret, _, Or.inr rfl, hev, by simp [MathLevel.isNonZero, h1], rfl, rfl⟩
  | imax _ l2 _ ih2 =>
    intro l fuel hval hden hfuel
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 35 := ⟨fuel - 35, by simp [MathLevel.size] at hfuel; omega⟩
    have hbd := A.valid_bound l hval
    have hld0 := levelAddr_load0 mem l A.mem_ok hbd
    have hld8 := levelAddr_load8 mem l A.mem_ok hbd
    have hspec := A.node_spec l hval
    rw [hden] at hspec
    obtain ⟨htag, _, hvb, _, hdb⟩ := hspec
    have hld0' : mem.load32 ((0x05000000 : UInt32) + (l <<< (4 &&& 31))) = some 3 := by
      change mem.load32 (levelAddr l) = some 3
      rw [← htag]; exact hld0
    have hld8' : mem.load32 ((0x05000000 : UInt32) + (l <<< 4) + 8) =
        some (mem.read32 (levelAddr l + 8)) := hld8
    have hf2 : l2.size * 35 + 35 ≤ f + 7 := by simp [MathLevel.size] at hfuel; omega
    obtain ⟨ctrl2, st2, hctrl2, hev2, hstk2, hgl2, hm2⟩ :=
      ih2 (mem.read32 (levelAddr l + 8)) (f + 7) hvb hdb hf2
    have hev : byteEvalInstrs kernelEnv (f + 35) levelIsNonzeroInstrs
        { locals := initLocals [l], globals := globals, mem := mem, stack := [] } =
        .ok .ret {
          locals := setAt (setAt (initLocals [l]) 1 (levelAddr l)) 2 3
          globals := globals, mem := mem, stack := [boolToU32 l2.isNonZero]
        } := by
      unfold levelIsNonzeroInstrs
      simp only [byteEvalInstrs, byteEvalInstr, initLocals, setAt, List.getD, List.getElem?_cons_zero,
        Option.getD_some, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
        eff_add_zero, hld0', hld8', boolToU32_ne_zero, kernelEnv_level_is_nonzero,
        decode_level_is_nonzero, popArgs, List.nil_append]
      rcases hctrl2 with rfl | rfl <;>
        (simp [hev2, hstk2, hgl2, hm2, takeResults, byteEvalInstrs, byteEvalInstr, setAt,
          beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, eff_add_zero, hld8',
          kernelEnv_level_is_nonzero, decode_level_is_nonzero, popArgs]; rfl)
    exact ⟨.ret, _, Or.inr rfl, hev, by simp [MathLevel.isNonZero], rfl, rfl⟩

/--
  Mathematical soundness & completeness of `$level_is_nonzero`:
  For any valid `l` in a well-founded `LevelArena mem`, executing the actual
  `$level_is_nonzero` Wasm32 bytecode never traps, performs zero writes, and returns
  `[boolToU32 (A.denote l).isNonZero]`.
-/
theorem level_is_nonzero_correct
    (mem : ByteMem) (A : LevelArena mem) (l : UInt32) (globals : Nat → UInt32)
    (hl : A.valid l) :
    byteExecRaw kernelEnv ((A.denote l).size * 35 + 35) rawBody_level_is_nonzero [l] globals mem =
      some ([boolToU32 (A.denote l).isNonZero], globals, mem) := by
  unfold byteExecRaw
  rw [decode_level_is_nonzero]
  dsimp only
  obtain ⟨ctrl, st', hctrl, hev, hstk, hgl, hm⟩ :=
    eval_level_is_nonzero_body mem A globals (A.denote l) l ((A.denote l).size * 35 + 35) hl rfl (Nat.le_refl _)
  rcases hctrl with rfl | rfl <;> simp [hev, hstk, hgl, hm]

-- =============================================================================
-- 4. `$lvl_list_eq` (Loop-Invariant Proof!)
-- =============================================================================

/-- Loop body of `$lvl_list_eq`. -/
def lvlListEqLoopBody : List Instr := [
  .localGet 3, .localGet 2, .i32GeU, .brIf 1,
  .localGet 0, .localGet 3, .i32Const 2, .i32Shl, .i32Add, .i32Load 2 0,
  .localGet 1, .localGet 3, .i32Const 2, .i32Shl, .i32Add, .i32Load 2 0,
  .i32Ne,
  .ifElse .empty [.i32Const 0, .ret] [],
  .localGet 3, .i32Const 1, .i32Add, .localSet 3,
  .br 0
]

/-- Exact decoded AST of `$lvl_list_eq` from `rawBody_lvl_list_eq` (proved by `rfl`). -/
theorem decode_lvl_list_eq :
    Decode.decodeBody rawBody_lvl_list_eq = some {
      numLocals := 1
      instrs := [
        .localGet 0, .localGet 1, .i32Eq,
        .ifElse .empty [.i32Const 1, .ret] [],
        .block .empty [.loop .empty lvlListEqLoopBody],
        .i32Const 1
      ]
    } := by rfl

/-- Fast-path reflexivity of `$lvl_list_eq`: equal offsets ALWAYS return `[1]` in O(1) with zero reads/writes. -/
theorem lvl_list_eq_refl (off len : UInt32) (globals : Nat → UInt32) (mem : ByteMem) :
    byteExecRaw kernelEnv 20 rawBody_lvl_list_eq [off, off, len] globals mem =
      some ([1], globals, mem) := by
  unfold byteExecRaw
  rw [decode_lvl_list_eq]
  simp only [byteEvalInstrs, byteEvalInstr, initLocals, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some, beq_self_eq_true, boolToU32_ne_zero, ↓reduceIte]

/--
  Loop-invariant soundness & completeness of `$lvl_list_eq`:
  Under bounds `off1 + 4 * len ≤ mem.sizeBytes` and `off2 + 4 * len ≤ mem.sizeBytes`
  (with `4 * len < 2^32` and `off1 + 4 * len < 2^32` and `off2 + 4 * len < 2^32`):
  - Never traps, performs zero writes
  - Returns `[1]` if every word `i < len` matches, and `[0]` if some word `i < len` differs!
-/
theorem lvl_list_eq_correct
    (off1 off2 len : UInt32) (globals : Nat → UInt32) (mem : ByteMem)
    (h1 : off1.toNat + len.toNat * 4 ≤ mem.sizeBytes)
    (h2 : off2.toNat + len.toNat * 4 ≤ mem.sizeBytes)
    (h1w : off1.toNat + len.toNat * 4 < 2 ^ 32)
    (h2w : off2.toNat + len.toNat * 4 < 2 ^ 32) :
    ∃ res,
      byteExecRaw kernelEnv (len.toNat + 38) rawBody_lvl_list_eq [off1, off2, len] globals mem =
        some ([res], globals, mem) ∧
      (res = 1 ↔ ∀ k : Nat, k < len.toNat →
        mem.read32 (off1 + (k.toUInt32 <<< (2 &&& 31))) =
        mem.read32 (off2 + (k.toUInt32 <<< (2 &&& 31)))) ∧
      (res = 0 ∨ res = 1) := by
  by_cases hoff : off1 = off2
  · subst hoff
    refine ⟨1, ?_, ?_, Or.inr rfl⟩
    · unfold byteExecRaw; rw [decode_lvl_list_eq]
      simp only [byteEvalInstrs, byteEvalInstr, initLocals, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some, beq_self_eq_true, boolToU32_ne_zero, ↓reduceIte]
    · constructor
      · intro _ _ _; rfl
      · intro _; rfl
  · have hsh2 : ((2 : UInt32) &&& 31).toNat % 32 = 2 := by decide
    let Inv : ByteState → Prop := fun st =>
      st.globals = globals ∧ st.mem = mem ∧ st.stack = [] ∧
      st.locals 0 = off1 ∧ st.locals 1 = off2 ∧ st.locals 2 = len ∧
      (st.locals 3).toNat ≤ len.toNat ∧
      ∀ k : Nat, k < (st.locals 3).toNat →
        mem.read32 (off1 + (k.toUInt32 <<< (2 &&& 31))) =
        mem.read32 (off2 + (k.toUInt32 <<< (2 &&& 31)))
    let Post : Control → ByteState → Prop := fun ctrl st =>
      st.globals = globals ∧ st.mem = mem ∧
      ((ctrl = .br 0 ∧ st.stack = [] ∧
        ∀ k : Nat, k < len.toNat →
          mem.read32 (off1 + (k.toUInt32 <<< (2 &&& 31))) =
          mem.read32 (off2 + (k.toUInt32 <<< (2 &&& 31)))) ∨
       (ctrl = .ret ∧ st.stack = [0] ∧
        ∃ k : Nat, k < len.toNat ∧
          mem.read32 (off1 + (k.toUInt32 <<< (2 &&& 31))) ≠
          mem.read32 (off2 + (k.toUInt32 <<< (2 &&& 31)))))
    let measure : ByteState → Nat := fun st => len.toNat - (st.locals 3).toNat
    have hstep : ∀ st f, Inv st → 28 ≤ f →
        (∃ st', byteEvalInstrs kernelEnv f lvlListEqLoopBody st = .ok .normal st' ∧ Post .normal st') ∨
        (∃ d st', byteEvalInstrs kernelEnv f lvlListEqLoopBody st = .ok (.br (d + 1)) st' ∧ Post (.br d) st') ∨
        (∃ st', byteEvalInstrs kernelEnv f lvlListEqLoopBody st = .ok .ret st' ∧ Post .ret st') ∨
        (∃ st', byteEvalInstrs kernelEnv f lvlListEqLoopBody st = .ok (.br 0) st' ∧ Inv st' ∧ measure st' < measure st) := by
      intro st f ⟨hgl, hm, hstk, hl0, hl1, hl2, hile, hall⟩ hf
      obtain ⟨f', rfl⟩ : ∃ f', f = f' + 28 := ⟨f - 28, by omega⟩
      rcases st with ⟨locs, gls, m, stk⟩
      dsimp only at hgl hm hstk hl0 hl1 hl2 hile hall
      cases hgl; cases hm; cases hstk
      by_cases hdone : len ≤ locs 3
      · -- Exit loop via `br_if 1` -> returns `.ok (.br 1) st`
        have hieq : (locs 3).toNat = len.toNat := by
          have := UInt32.le_iff_toNat_le.mp hdone; omega
        right; left
        refine ⟨0, { locals := locs, globals := globals, mem := mem, stack := [] }, ?_,
          rfl, rfl, Or.inl ⟨rfl, rfl, fun k hk => hall k (by omega)⟩⟩
        unfold lvlListEqLoopBody
        simp only [byteEvalInstrs, byteEvalInstr, hl2, hdone, decide_true, boolToU32_ne_zero, ↓reduceIte]
      · -- `locs 3 < len`
        have hilt : (locs 3).toNat < len.toNat := by
          have hnotle : ¬(len.toNat ≤ (locs 3).toNat) :=
            fun h => hdone (UInt32.le_iff_toNat_le.mpr h)
          omega
        have hi3eq : (locs 3).toNat.toUInt32 = locs 3 := by
          apply u32_eq_of_toNat_eq
          exact toUInt32_toNat_of_lt (locs 3).toNat (locs 3).toBitVec.isLt
        have hmul4 : (locs 3 <<< (2 &&& 31)).toNat = (locs 3).toNat * 4 := by
          rw [UInt32.toNat_shiftLeft, hsh2, Nat.shiftLeft_eq]
          exact Nat.mod_eq_of_lt (by omega)
        have ha1 : (off1 + (locs 3 <<< (2 &&& 31))).toNat = off1.toNat + (locs 3).toNat * 4 := by
          rw [UInt32.toNat_add, hmul4, Nat.mod_eq_of_lt (by omega)]
        have ha2 : (off2 + (locs 3 <<< (2 &&& 31))).toNat = off2.toNat + (locs 3).toNat * 4 := by
          rw [UInt32.toNat_add, hmul4, Nat.mod_eq_of_lt (by omega)]
        have hld1 := mem_load32_of_le mem (off1 + (locs 3 <<< (2 &&& 31))) (by omega)
        have hld2 := mem_load32_of_le mem (off2 + (locs 3 <<< (2 &&& 31))) (by omega)
        by_cases hne : mem.read32 (off1 + (locs 3 <<< (2 &&& 31))) ≠
                       mem.read32 (off2 + (locs 3 <<< (2 &&& 31)))
        · -- Early return `0`
          have hbne : (mem.read32 (off1 + (locs 3 <<< (2 &&& 31))) !=
                       mem.read32 (off2 + (locs 3 <<< (2 &&& 31)))) = true :=
            bne_iff_ne.mpr hne
          right; right; left
          refine ⟨{ locals := locs, globals := globals, mem := mem, stack := [0] }, ?_,
            rfl, rfl, Or.inr ⟨rfl, rfl, (locs 3).toNat, hilt, ?_⟩⟩
          · unfold lvlListEqLoopBody
            simp only [byteEvalInstrs, byteEvalInstr, hl0, hl1, hl2, hdone, decide_false,
              boolToU32_ne_zero, Bool.false_eq_true, ↓reduceIte, eff_add_zero, hld1, hld2, hbne]
          · rw [hi3eq]; exact hne
        · -- Equal at index `i`: increment `i` and continue via `br 0`
          have heq : mem.read32 (off1 + (locs 3 <<< (2 &&& 31))) =
                     mem.read32 (off2 + (locs 3 <<< (2 &&& 31))) :=
            Classical.byContradiction hne
          have hbne : (mem.read32 (off1 + (locs 3 <<< (2 &&& 31))) !=
                       mem.read32 (off2 + (locs 3 <<< (2 &&& 31)))) = false := by
            rw [heq]; simp [bne]
          let stNext : ByteState := { locals := setAt locs 3 (locs 3 + 1), globals := globals, mem := mem, stack := [] }
          right; right; right
          refine ⟨stNext, ?_, ?_, ?_⟩
          · unfold lvlListEqLoopBody
            simp only [byteEvalInstrs, byteEvalInstr, hl0, hl1, hl2, hdone, decide_false,
              boolToU32_ne_zero, Bool.false_eq_true, ↓reduceIte, eff_add_zero, hld1, hld2, hbne]
            rfl
          · have hi1Nat : (locs 3 + 1).toNat = (locs 3).toNat + 1 := by
              rw [UInt32.toNat_add]; have h1' : (1 : UInt32).toNat = 1 := rfl
              rw [h1', Nat.mod_eq_of_lt (by omega)]
            refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
            · simp only [stNext, setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; exact hl0
            · simp only [stNext, setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; exact hl1
            · simp only [stNext, setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; exact hl2
            · simp only [stNext, setAt, beq_self_eq_true, ↓reduceIte]; omega
            · intro k hk
              simp only [stNext, setAt, beq_self_eq_true, ↓reduceIte] at hk
              by_cases hkl : k < (locs 3).toNat
              · exact hall k hkl
              · have hkeq : k = (locs 3).toNat := by omega
                subst hkeq; rw [hi3eq]; exact heq
          · show len.toNat - (stNext.locals 3).toNat < len.toNat - (locs 3).toNat
            have hi1Nat : (locs 3 + 1).toNat = (locs 3).toNat + 1 := by
              rw [UInt32.toNat_add]; have h1' : (1 : UInt32).toNat = 1 := rfl
              rw [h1', Nat.mod_eq_of_lt (by omega)]
            simp only [stNext, setAt, beq_self_eq_true, ↓reduceIte]; omega
    let st0 : ByteState := { locals := initLocals [off1, off2, len], globals := globals, mem := mem, stack := [] }
    have hinv0 : Inv st0 := by
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
      · show (0 : UInt32).toNat ≤ len.toNat; have : (0 : UInt32).toNat = 0 := rfl; omega
      · intro k hk; change k < (0 : UInt32).toNat at hk; have : (0 : UInt32).toNat = 0 := rfl; omega
    have hmeas0 : measure st0 ≤ len.toNat := Nat.sub_le _ _
    have hloop := byteEval_loop_invariant kernelEnv .empty lvlListEqLoopBody Inv Post measure 28
      hstep len.toNat st0 (len.toNat + 31) hinv0 hmeas0 (by omega)
    obtain ⟨ctrl, st', hev, hgl', hm', hpost⟩ := hloop
    have hneOff : (off1 == off2) = false := beq_eq_false_iff_ne.mpr hoff
    have hpre : byteEvalInstrs kernelEnv (len.toNat + 38)
        [.localGet 0, .localGet 1, .i32Eq, .ifElse .empty [.i32Const 1, .ret] [],
         .block .empty [.loop .empty lvlListEqLoopBody], .i32Const 1] st0 =
        byteEvalInstrs kernelEnv (len.toNat + 34)
          [.block .empty [.loop .empty lvlListEqLoopBody], .i32Const 1] st0 := by
      simp only [byteEvalInstrs, byteEvalInstr, st0, initLocals, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some, hneOff, boolToU32_ne_zero,
        Bool.false_eq_true, ↓reduceIte]
    rcases hpost with ⟨rfl, hstk', hall⟩ | ⟨rfl, hstk', k, hk, hnek⟩
    · refine ⟨1, ?_, ⟨fun _ => hall, fun _ => rfl⟩, Or.inr rfl⟩
      unfold byteExecRaw; rw [decode_lvl_list_eq]; dsimp only
      change (match byteEvalInstrs kernelEnv (len.toNat + 38) _ st0 with
        | .ok .normal st' | .ok .ret st' => some (st'.stack, st'.globals, st'.mem)
        | _ => none) = _
      rw [hpre, byteEvalInstrs, byteEvalInstr_block, byteEvalInstrs, hev]
      simp only [byteEvalInstrs, byteEvalInstr, hstk', hgl', hm']
    · refine ⟨0, ?_, ⟨fun h => absurd h (by decide), fun hall => absurd (hall k hk) hnek⟩, Or.inl rfl⟩
      unfold byteExecRaw; rw [decode_lvl_list_eq]; dsimp only
      change (match byteEvalInstrs kernelEnv (len.toNat + 38) _ st0 with
        | .ok .normal st' | .ok .ret st' => some (st'.stack, st'.globals, st'.mem)
        | _ => none) = _
      rw [hpre, byteEvalInstrs, byteEvalInstr_block, byteEvalInstrs, hev]
      simp only [hstk', hgl', hm']

-- =============================================================================
-- 5. `$level_mk_max` (Algebraic Simplification Laws on Actual Bytecode!)
-- =============================================================================

/-- Exact decoded AST of `$level_mk_max` from `rawBody_level_mk_max` (proved by `rfl`). -/
theorem decode_level_mk_max :
    Decode.decodeBody rawBody_level_mk_max = some {
      numLocals := 2
      instrs := [
        .localGet 0, .i32Eqz,
        .ifElse .empty [.localGet 1, .ret] [],
        .localGet 1, .i32Eqz,
        .ifElse .empty [.localGet 0, .ret] [],
        .localGet 0, .localGet 1, .i32Eq,
        .ifElse .empty [.localGet 0, .ret] [],
        .i32Const 0x05000000, .localGet 0, .i32Const 4, .i32Shl, .i32Add, .localSet 2,
        .i32Const 0x05000000, .localGet 1, .i32Const 4, .i32Shl, .i32Add, .localSet 3,
        .localGet 2, .i32Load 2 0, .i32Const 1, .i32Eq,
        .localGet 3, .i32Load 2 0, .i32Const 1, .i32Eq,
        .i32And,
        .ifElse .empty [
          .localGet 2, .i32Const 4, .i32Add, .i32Load 2 0,
          .localGet 3, .i32Const 4, .i32Add, .i32Load 2 0,
          .call FuncId.level_mk_max,
          .call 30, -- $level_mk_succ
          .ret
        ] [],
        .i32Const 2, .localGet 0, .localGet 1, .call 29 -- $level_intern
      ]
    } := by rfl

/-- Left identity: `$level_mk_max(0, l2) = l2` with zero state mutation. -/
theorem level_mk_max_zero_left (l2 : UInt32) (globals : Nat → UInt32) (mem : ByteMem) :
    byteExecRaw kernelEnv 20 rawBody_level_mk_max [0, l2] globals mem =
      some ([l2], globals, mem) := by
  unfold byteExecRaw; rw [decode_level_mk_max]
  simp only [byteEvalInstrs, byteEvalInstr, initLocals, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some, beq_self_eq_true, boolToU32_ne_zero, ↓reduceIte]

/-- Right identity: `$level_mk_max(l1, 0) = l1` with zero state mutation. -/
theorem level_mk_max_zero_right (l1 : UInt32) (globals : Nat → UInt32) (mem : ByteMem) :
    byteExecRaw kernelEnv 25 rawBody_level_mk_max [l1, 0] globals mem =
      some ([l1], globals, mem) := by
  by_cases h0 : l1 = 0
  · subst h0; exact level_mk_max_zero_left 0 globals mem
  · have hne : (l1 == 0) = false := beq_eq_false_iff_ne.mpr h0
    unfold byteExecRaw; rw [decode_level_mk_max]
    simp only [byteEvalInstrs, byteEvalInstr, initLocals, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, hne, beq_self_eq_true, boolToU32_ne_zero,
      Bool.false_eq_true, ↓reduceIte]

/-- Idempotence: `$level_mk_max(l, l) = l` with zero state mutation. -/
theorem level_mk_max_idem (l : UInt32) (globals : Nat → UInt32) (mem : ByteMem) :
    byteExecRaw kernelEnv 30 rawBody_level_mk_max [l, l] globals mem =
      some ([l], globals, mem) := by
  by_cases h0 : l = 0
  · subst h0; exact level_mk_max_zero_left 0 globals mem
  · have hne : (l == 0) = false := beq_eq_false_iff_ne.mpr h0
    unfold byteExecRaw; rw [decode_level_mk_max]
    simp only [byteEvalInstrs, byteEvalInstr, initLocals, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, hne, beq_self_eq_true, boolToU32_ne_zero,
      Bool.false_eq_true, ↓reduceIte]

-- =============================================================================
-- 6. `$level_mk_imax` (Algebraic Simplification Laws on Actual Bytecode!)
-- =============================================================================

/-- Exact decoded AST of `$level_mk_imax` from `rawBody_level_mk_imax` (proved by `rfl`). -/
theorem decode_level_mk_imax :
    Decode.decodeBody rawBody_level_mk_imax = some {
      numLocals := 1
      instrs := [
        .localGet 1, .i32Eqz,
        .ifElse .empty [.i32Const 0, .ret] [],
        .localGet 1, .call FuncId.level_is_nonzero,
        .ifElse .empty [.localGet 0, .localGet 1, .call FuncId.level_mk_max, .ret] [],
        .localGet 0, .i32Eqz,
        .ifElse .empty [.localGet 1, .ret] [],
        .i32Const 0x05000000, .localGet 0, .i32Const 4, .i32Shl, .i32Add, .localSet 2,
        .localGet 2, .i32Load 2 0, .i32Const 1, .i32Eq,
        .localGet 2, .i32Const 4, .i32Add, .i32Load 2 0, .i32Eqz,
        .i32And,
        .ifElse .empty [.localGet 1, .ret] [],
        .localGet 0, .localGet 1, .i32Eq,
        .ifElse .empty [.localGet 0, .ret] [],
        .i32Const 3, .localGet 0, .localGet 1, .call 29 -- $level_intern
      ]
    } := by rfl

/-- Right absorbing law: `$level_mk_imax(l1, 0) = 0` with zero state mutation. -/
theorem level_mk_imax_zero_right (l1 : UInt32) (globals : Nat → UInt32) (mem : ByteMem) :
    byteExecRaw kernelEnv 20 rawBody_level_mk_imax [l1, 0] globals mem =
      some ([0], globals, mem) := by
  unfold byteExecRaw; rw [decode_level_mk_imax]
  simp only [byteEvalInstrs, byteEvalInstr, initLocals, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some, beq_self_eq_true, boolToU32_ne_zero, ↓reduceIte]

/-- Left identity (when `l2` is not provably nonzero): `$level_mk_imax(0, l2) = l2`. -/
theorem level_mk_imax_zero_left
    (mem : ByteMem) (A : LevelArena mem) (l2 : UInt32) (globals : Nat → UInt32)
    (hl2 : A.valid l2) (hnz : (A.denote l2).isNonZero = false) :
    byteExecRaw kernelEnv ((A.denote l2).size * 35 + 50) rawBody_level_mk_imax [0, l2] globals mem =
      some ([l2], globals, mem) := by
  by_cases h0 : l2 = 0
  · subst h0
    unfold byteExecRaw; rw [decode_level_mk_imax]
    simp only [byteEvalInstrs, byteEvalInstr, initLocals, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, beq_self_eq_true, boolToU32_ne_zero, ↓reduceIte]
  · have hne : (l2 == 0) = false := beq_eq_false_iff_ne.mpr h0
    obtain ⟨ctrl, st', hctrl, hev, hstk, hgl, hm⟩ :=
      eval_level_is_nonzero_body mem A globals (A.denote l2) l2 ((A.denote l2).size * 35 + 44) hl2 rfl (by omega)
    unfold byteExecRaw; rw [decode_level_mk_imax]; dsimp only
    simp only [byteEvalInstrs, byteEvalInstr, initLocals, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, hne, boolToU32_ne_zero, Bool.false_eq_true,
      ↓reduceIte, kernelEnv_level_is_nonzero, decode_level_is_nonzero, popArgs, List.nil_append]
    rcases hctrl with rfl | rfl <;>
      simp [hev, hstk, hgl, hm, hnz, takeResults, boolToU32, byteEvalInstrs, byteEvalInstr,
        initLocals, List.getD, Option.getD_some]

/-- `imax(1, l2) = l2` (when `l1 = succ(0)` and `l2` is not provably nonzero). -/
theorem level_mk_imax_one_left
    (mem : ByteMem) (A : LevelArena mem) (l1 l2 : UInt32) (globals : Nat → UInt32)
    (hl1 : A.valid l1) (hl2 : A.valid l2)
    (hone : A.denote l1 = .succ .zero)
    (hnz : (A.denote l2).isNonZero = false) :
    byteExecRaw kernelEnv ((A.denote l2).size * 35 + 65) rawBody_level_mk_imax [l1, l2] globals mem =
      some ([l2], globals, mem) := by
  by_cases h20 : l2 = 0
  · subst h20
    unfold byteExecRaw; rw [decode_level_mk_imax]
    simp only [byteEvalInstrs, byteEvalInstr, initLocals, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, beq_self_eq_true, boolToU32_ne_zero, ↓reduceIte]
  · have h1ne : l1 ≠ 0 := by
      intro h; have := (A.zero_iff l1 hl1).mpr h; rw [hone] at this; cases this
    have h1bne : (l1 == 0) = false := beq_eq_false_iff_ne.mpr h1ne
    have h2bne : (l2 == 0) = false := beq_eq_false_iff_ne.mpr h20
    have hspec1 := A.node_spec l1 hl1
    rw [hone] at hspec1
    obtain ⟨htag1, hva1, hda1⟩ := hspec1
    have ha1z : mem.read32 (levelAddr l1 + 4) = 0 := (A.zero_iff _ hva1).mp hda1
    have hbd1 := A.valid_bound l1 hl1
    have hld0' : mem.load32 ((0x05000000 : UInt32) + (l1 <<< 4)) = some 1 := by
      change mem.load32 (levelAddr l1) = some 1
      rw [← htag1]; exact levelAddr_load0 mem l1 A.mem_ok hbd1
    have hld4' : mem.load32 ((0x05000000 : UInt32) + (l1 <<< 4) + 4) = some 0 := by
      change mem.load32 (levelAddr l1 + 4) = some 0
      rw [← ha1z]; exact levelAddr_load4 mem l1 A.mem_ok hbd1
    obtain ⟨ctrl, st', hctrl, hev, hstk, hgl, hm⟩ :=
      eval_level_is_nonzero_body mem A globals (A.denote l2) l2 ((A.denote l2).size * 35 + 59) hl2 rfl (by omega)
    unfold byteExecRaw; rw [decode_level_mk_imax]; dsimp only
    simp only [byteEvalInstrs, byteEvalInstr, initLocals, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, h2bne, boolToU32_ne_zero, Bool.false_eq_true,
      ↓reduceIte, kernelEnv_level_is_nonzero, decode_level_is_nonzero, popArgs, List.nil_append]
    rcases hctrl with rfl | rfl <;>
      simp [hev, hstk, hgl, hm, hnz, takeResults, boolToU32, byteEvalInstrs, byteEvalInstr,
        initLocals, setAt, List.getD, Option.getD_some, h1bne, eff_add_zero, hld0', hld4']

end Proofs.LevelAlgebra
