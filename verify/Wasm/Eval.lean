import Wasm.Syntax
import Wasm.Decode

/-!
  `Wasm.Eval` — Fuel-indexed operational semantics for Wasm32 with explicit
  linear-memory bounds checking and a `Mem.writeLog` / `Mem.WritesSatisfy` predicate.

  Every function call decodes the callee's raw Wasm32 bytecode directly via
  `Wasm.Decode.decodeBody`, so execution is mechanically tied to the binary.
-/

namespace Wasm

/-- Linear memory model: size in bytes, 32-bit word view, 8-bit byte view, and explicit write logs. -/
structure Mem where
  sizeBytes    : Nat
  read32       : UInt32 → UInt32
  writeLog     : List UInt32
  read8        : UInt32 → UInt8 := fun _ => 0
  byteWriteLog : List (Nat × Nat) := []

/-- Bounds check for a 4-byte `i32.load` / `i32.store` at effective address `addr`. -/
def Mem.inBounds (m : Mem) (addr : UInt32) : Bool :=
  decide (addr.toNat + 4 ≤ m.sizeBytes)

/-- Bounds check for a 1-byte `i32.load8_u` / `i32.store8` at effective address `addr`. -/
def Mem.inBounds8 (m : Mem) (addr : UInt32) : Bool :=
  decide (addr.toNat + 1 ≤ m.sizeBytes)

/-- Bounds check for a 2-byte `i32.load16_u` at effective address `addr`. -/
def Mem.inBounds16 (m : Mem) (addr : UInt32) : Bool :=
  decide (addr.toNat + 2 ≤ m.sizeBytes)

/-- Bounds-checked 32-bit load. -/
def Mem.load32 (m : Mem) (addr : UInt32) : Option UInt32 :=
  if m.inBounds addr then some (m.read32 addr) else none

/-- Bounds-checked 8-bit unsigned load (zero-extended to `UInt32`). -/
def Mem.load8U (m : Mem) (addr : UInt32) : Option UInt32 :=
  if m.inBounds8 addr then some (m.read8 addr).toUInt32 else none

/-- Bounds-checked 16-bit unsigned little-endian load (zero-extended to `UInt32`). -/
def Mem.load16U (m : Mem) (addr : UInt32) : Option UInt32 :=
  if m.inBounds16 addr then
    let b0 := (m.read8 addr).toUInt32
    let b1 := (m.read8 (addr + 1)).toUInt32
    some (b0 ||| (b1 <<< 8))
  else
    none

/-- Bounds-checked 32-bit store, appending `addr` to `writeLog`. -/
def Mem.store32 (m : Mem) (addr val : UInt32) : Option Mem :=
  if m.inBounds addr then
    some { m with
      read32   := fun a => if a == addr then val else m.read32 a
      writeLog := addr :: m.writeLog
    }
  else
    none

/-- Bounds-checked 8-bit store, appending `(addr.toNat, 1)` to `byteWriteLog`. -/
def Mem.store8 (m : Mem) (addr val : UInt32) : Option Mem :=
  if m.inBounds8 addr then
    let b : UInt8 := (val &&& 0xFF).toUInt8
    some { m with
      read8        := fun a => if a == addr then b else m.read8 a
      byteWriteLog := (addr.toNat, 1) :: m.byteWriteLog
    }
  else
    none

/-- Bounds-checked `memory.copy dst src len`, copying `len` bytes from `src` to `dst`. -/
def Mem.copyBytes (m : Mem) (dst src len : UInt32) : Option Mem :=
  if decide (dst.toNat + len.toNat ≤ m.sizeBytes ∧ src.toNat + len.toNat ≤ m.sizeBytes) then
    some { m with
      read8 := fun a =>
        if decide (dst.toNat ≤ a.toNat ∧ a.toNat < dst.toNat + len.toNat) then
          m.read8 (src + (a - dst))
        else
          m.read8 a
      byteWriteLog := (dst.toNat, len.toNat) :: m.byteWriteLog
    }
  else
    none

/-- Bounds-checked `memory.fill dst val len`, filling `len` bytes at `dst` with `val &&& 0xFF`. -/
def Mem.fillBytes (m : Mem) (dst val len : UInt32) : Option Mem :=
  if decide (dst.toNat + len.toNat ≤ m.sizeBytes) then
    let b : UInt8 := (val &&& 0xFF).toUInt8
    some { m with
      read8 := fun a =>
        if decide (dst.toNat ≤ a.toNat ∧ a.toNat < dst.toNat + len.toNat) then b
        else m.read8 a
      byteWriteLog := (dst.toNat, len.toNat) :: m.byteWriteLog
    }
  else
    none

/-- Every 32-bit store address recorded in `m.writeLog` satisfies `P`. -/
def Mem.WritesSatisfy (m : Mem) (P : UInt32 → Prop) : Prop :=
  ∀ a ∈ m.writeLog, P a

/-- Every newly logged 32-bit write (relative to an initial memory `m0`) satisfies `P`. -/
def Mem.NewWritesSatisfy (m0 m : Mem) (P : UInt32 → Prop) : Prop :=
  ∀ a ∈ m.writeLog, a ∈ m0.writeLog ∨ P a

/-- Every newly logged byte-range write `(startByte, lenBytes)` satisfies `P`. -/
def Mem.NewByteWritesSatisfy (m0 m : Mem) (P : Nat → Nat → Prop) : Prop :=
  ∀ r ∈ m.byteWriteLog, r ∈ m0.byteWriteLog ∨ P r.1 r.2

/-- Update a functional map at index `idx`. -/
def setAt (f : Nat → UInt32) (idx : Nat) (v : UInt32) : Nat → UInt32 :=
  fun i => if i == idx then v else f i

/-- Build initial locals map from function arguments (remaining locals initialized to 0). -/
def initLocals (args : List UInt32) : Nat → UInt32 :=
  fun i => args.getD i 0

/-- Raw bytecode specification of a Wasm function in the module table. -/
structure FuncSpec where
  numParams  : Nat
  numResults : Nat
  rawBytes   : List UInt8

/-- Module function table mapping Wasm function index to its raw bytecode spec. -/
abbrev ModuleEnv := Nat → Option FuncSpec

/-- Control-flow signal returned by instruction evaluation. -/
inductive Control where
  | normal
  | br (depth : Nat)
  | ret
  deriving Repr, DecidableEq

/-- Execution state within a Wasm function frame. -/
structure State where
  locals  : Nat → UInt32
  globals : Nat → UInt32
  mem     : Mem
  stack   : List UInt32

/-- Evaluation result: either normal/branch/return with updated state, or a trap. -/
inductive EvalResult where
  | ok (ctrl : Control) (st : State)
  | trap (msg : String)

/-- Convert a Boolean to Wasm `i32` (`1` or `0`). -/
def boolToU32 (b : Bool) : UInt32 :=
  if b then 1 else 0

/-- Interpret a `UInt32` bit pattern as a signed 32-bit two's-complement integer. -/
def toInt32 (x : UInt32) : Int :=
  if x.toNat < 2 ^ 31 then (x.toNat : Int) else (x.toNat : Int) - 2 ^ 32

/-- Pop `n` arguments from the operand stack (top of stack is the last parameter). -/
def popArgs : Nat → List UInt32 → Option (List UInt32 × List UInt32)
  | 0, stk => some ([], stk)
  | n + 1, v :: rest =>
    match popArgs n rest with
    | some (args, stk') => some (args ++ [v], stk')
    | none => none
  | _ + 1, [] => none

/-- Take `n` return values from the top of a callee's operand stack. -/
def takeResults : Nat → List UInt32 → Option (List UInt32)
  | 0, _ => some []
  | n + 1, v :: rest =>
    match takeResults n rest with
    | some vs => some (v :: vs)
    | none => none
  | _ + 1, [] => none

/-- Effective address for `i32.load` / `i32.store`: `(offset + base)` with no 32-bit wrap. -/
def effectiveAddr (base offset : UInt32) : Option UInt32 :=
  if offset.toNat + base.toNat < 2 ^ 32 then
    some (offset + base)
  else
    none

/-- Count leading zeros of a 32-bit word (`i32.clz`, total). -/
def clz32 (x : UInt32) : UInt32 :=
  let rec go (i : Nat) : UInt32 :=
    match i with
    | 0 => 32
    | k + 1 => if ((x >>> k.toUInt32) &&& 1) != 0 then (31 - k).toUInt32 else go k
  go 32

/-- Count trailing zeros of a 32-bit word (`i32.ctz`, total). -/
def ctz32 (x : UInt32) : UInt32 :=
  let rec go (k : Nat) (rem : Nat) : UInt32 :=
    match rem with
    | 0 => 32
    | r + 1 => if ((x >>> k.toUInt32) &&& 1) != 0 then k.toUInt32 else go (k + 1) r
  go 0 32

mutual
  /-- Evaluate a single Wasm32 instruction under `env` with fuel `fuel`. -/
  def evalInstr (env : ModuleEnv) : Nat → Instr → State → EvalResult
    | 0, _, _ => .trap "out of fuel"
    | fuel + 1, instr, st =>
      match instr with
      | .nop => .ok .normal st
      | .unreachable => .trap "unreachable"
      | .drop =>
        match st.stack with
        | _ :: rest => .ok .normal { st with stack := rest }
        | [] => .trap "stack underflow (drop)"
      | .select =>
        match st.stack with
        | c :: v2 :: v1 :: rest =>
          let res := if c != 0 then v1 else v2
          .ok .normal { st with stack := res :: rest }
        | _ => .trap "stack underflow (select)"
      | .ret => .ok .ret st
      | .br d => .ok (.br d) st
      | .brIf d =>
        match st.stack with
        | c :: rest =>
          let st' := { st with stack := rest }
          if c != 0 then .ok (.br d) st' else .ok .normal st'
        | [] => .trap "stack underflow (br_if)"
      | .localGet idx =>
        .ok .normal { st with stack := st.locals idx :: st.stack }
      | .localSet idx =>
        match st.stack with
        | v :: rest =>
          .ok .normal { st with locals := setAt st.locals idx v, stack := rest }
        | [] => .trap "stack underflow (local.set)"
      | .localTee idx =>
        match st.stack with
        | v :: rest =>
          .ok .normal { st with locals := setAt st.locals idx v, stack := v :: rest }
        | [] => .trap "stack underflow (local.tee)"
      | .globalGet idx =>
        .ok .normal { st with stack := st.globals idx :: st.stack }
      | .globalSet idx =>
        match st.stack with
        | v :: rest =>
          .ok .normal { st with globals := setAt st.globals idx v, stack := rest }
        | [] => .trap "stack underflow (global.set)"
      | .i32Const v =>
        .ok .normal { st with stack := v :: st.stack }
      | .i32Load _ offset =>
        match st.stack with
        | base :: rest =>
          match effectiveAddr base offset with
          | some ea =>
            match st.mem.load32 ea with
            | some v => .ok .normal { st with stack := v :: rest }
            | none => .trap "memory load out of bounds"
          | none => .trap "memory load address overflow"
        | [] => .trap "stack underflow (i32.load)"
      | .i32Load8U _ offset =>
        match st.stack with
        | base :: rest =>
          match effectiveAddr base offset with
          | some ea =>
            match st.mem.load8U ea with
            | some v => .ok .normal { st with stack := v :: rest }
            | none => .trap "memory load8_u out of bounds"
          | none => .trap "memory load8_u address overflow"
        | [] => .trap "stack underflow (i32.load8_u)"
      | .i32Store _ offset =>
        match st.stack with
        | val :: base :: rest =>
          match effectiveAddr base offset with
          | some ea =>
            match st.mem.store32 ea val with
            | some mem' => .ok .normal { st with mem := mem', stack := rest }
            | none => .trap "memory store out of bounds"
          | none => .trap "memory store address overflow"
        | _ => .trap "stack underflow (i32.store)"
      | .i32Store8 _ offset =>
        match st.stack with
        | val :: base :: rest =>
          match effectiveAddr base offset with
          | some ea =>
            match st.mem.store8 ea val with
            | some mem' => .ok .normal { st with mem := mem', stack := rest }
            | none => .trap "memory store8 out of bounds"
          | none => .trap "memory store8 address overflow"
        | _ => .trap "stack underflow (i32.store8)"
      | .memoryCopy =>
        match st.stack with
        | len :: src :: dst :: rest =>
          match st.mem.copyBytes dst src len with
          | some mem' => .ok .normal { st with mem := mem', stack := rest }
          | none => .trap "memory.copy out of bounds"
        | _ => .trap "stack underflow (memory.copy)"
      | .i32Eqz =>
        match st.stack with
        | a :: rest => .ok .normal { st with stack := boolToU32 (a == 0) :: rest }
        | [] => .trap "stack underflow (i32.eqz)"
      | .i32Eq =>
        match st.stack with
        | b :: a :: rest => .ok .normal { st with stack := boolToU32 (a == b) :: rest }
        | _ => .trap "stack underflow (i32.eq)"
      | .i32Ne =>
        match st.stack with
        | b :: a :: rest => .ok .normal { st with stack := boolToU32 (a != b) :: rest }
        | _ => .trap "stack underflow (i32.ne)"
      | .i32LtS =>
        match st.stack with
        | b :: a :: rest => .ok .normal { st with stack := boolToU32 (decide (toInt32 a < toInt32 b)) :: rest }
        | _ => .trap "stack underflow (i32.lt_s)"
      | .i32LtU =>
        match st.stack with
        | b :: a :: rest => .ok .normal { st with stack := boolToU32 (a < b) :: rest }
        | _ => .trap "stack underflow (i32.lt_u)"
      | .i32GtS =>
        match st.stack with
        | b :: a :: rest => .ok .normal { st with stack := boolToU32 (decide (toInt32 b < toInt32 a)) :: rest }
        | _ => .trap "stack underflow (i32.gt_s)"
      | .i32GtU =>
        match st.stack with
        | b :: a :: rest => .ok .normal { st with stack := boolToU32 (b < a) :: rest }
        | _ => .trap "stack underflow (i32.gt_u)"
      | .i32LeS =>
        match st.stack with
        | b :: a :: rest => .ok .normal { st with stack := boolToU32 (decide (toInt32 a ≤ toInt32 b)) :: rest }
        | _ => .trap "stack underflow (i32.le_s)"
      | .i32LeU =>
        match st.stack with
        | b :: a :: rest => .ok .normal { st with stack := boolToU32 (a ≤ b) :: rest }
        | _ => .trap "stack underflow (i32.le_u)"
      | .i32GeS =>
        match st.stack with
        | b :: a :: rest => .ok .normal { st with stack := boolToU32 (decide (toInt32 b ≤ toInt32 a)) :: rest }
        | _ => .trap "stack underflow (i32.ge_s)"
      | .i32GeU =>
        match st.stack with
        | b :: a :: rest => .ok .normal { st with stack := boolToU32 (b ≤ a) :: rest }
        | _ => .trap "stack underflow (i32.ge_u)"
      | .i32Add =>
        match st.stack with
        | b :: a :: rest => .ok .normal { st with stack := (a + b) :: rest }
        | _ => .trap "stack underflow (i32.add)"
      | .i32Sub =>
        match st.stack with
        | b :: a :: rest => .ok .normal { st with stack := (a - b) :: rest }
        | _ => .trap "stack underflow (i32.sub)"
      | .i32Mul =>
        match st.stack with
        | b :: a :: rest => .ok .normal { st with stack := (a * b) :: rest }
        | _ => .trap "stack underflow (i32.mul)"
      | .i32And =>
        match st.stack with
        | b :: a :: rest => .ok .normal { st with stack := (a &&& b) :: rest }
        | _ => .trap "stack underflow (i32.and)"
      | .i32Or =>
        match st.stack with
        | b :: a :: rest => .ok .normal { st with stack := (a ||| b) :: rest }
        | _ => .trap "stack underflow (i32.or)"
      | .i32Xor =>
        match st.stack with
        | b :: a :: rest => .ok .normal { st with stack := (a ^^^ b) :: rest }
        | _ => .trap "stack underflow (i32.xor)"
      | .i32Shl =>
        match st.stack with
        | b :: a :: rest => .ok .normal { st with stack := (a <<< (b &&& 31)) :: rest }
        | _ => .trap "stack underflow (i32.shl)"
      | .i32ShrS =>
        match st.stack with
        | b :: a :: rest =>
          let res := UInt32.ofBitVec (BitVec.sshiftRight a.toBitVec (b &&& 31).toNat)
          .ok .normal { st with stack := res :: rest }
        | _ => .trap "stack underflow (i32.shr_s)"
      | .i32ShrU =>
        match st.stack with
        | b :: a :: rest => .ok .normal { st with stack := (a >>> (b &&& 31)) :: rest }
        | _ => .trap "stack underflow (i32.shr_u)"
      | .block _ body =>
        match evalInstrs env fuel body st with
        | .ok .normal st' => .ok .normal st'
        | .ok (.br 0) st' => .ok .normal st'
        | .ok (.br (d + 1)) st' => .ok (.br d) st'
        | .ok .ret st' => .ok .ret st'
        | .trap msg => .trap msg
      | .loop bt body =>
        match evalInstrs env fuel body st with
        | .ok .normal st' => .ok .normal st'
        | .ok (.br 0) st' => evalInstr env fuel (.loop bt body) st'
        | .ok (.br (d + 1)) st' => .ok (.br d) st'
        | .ok .ret st' => .ok .ret st'
        | .trap msg => .trap msg
      | .ifElse _ thenBody elseBody =>
        match st.stack with
        | c :: rest =>
          let branch := if c != 0 then thenBody else elseBody
          match evalInstrs env fuel branch { st with stack := rest } with
          | .ok .normal st' => .ok .normal st'
          | .ok (.br 0) st' => .ok .normal st'
          | .ok (.br (d + 1)) st' => .ok (.br d) st'
          | .ok .ret st' => .ok .ret st'
          | .trap msg => .trap msg
        | [] => .trap "stack underflow (if)"
      | .call funcIdx =>
        match env funcIdx with
        | none => .trap "unknown function index"
        | some spec =>
          match Decode.decodeBody spec.rawBytes with
          | none => .trap "callee decode failed"
          | some body =>
            match popArgs spec.numParams st.stack with
            | none => .trap "stack underflow (call)"
            | some (args, callerStack) =>
              let calleeSt : State := {
                locals  := initLocals args
                globals := st.globals
                mem     := st.mem
                stack   := []
              }
              match evalInstrs env fuel body.instrs calleeSt with
              | .ok .normal resSt | .ok .ret resSt =>
                match takeResults spec.numResults resSt.stack with
                | some retVals =>
                  .ok .normal {
                    locals  := st.locals
                    globals := resSt.globals
                    mem     := resSt.mem
                    stack   := retVals ++ callerStack
                  }
                | none => .trap "callee missing return value"
              | .ok (.br _) _ => .trap "unhandled branch out of function"
              | .trap msg => .trap msg

  /-- Evaluate a list of instructions sequentially. -/
  def evalInstrs (env : ModuleEnv) : Nat → List Instr → State → EvalResult
    | 0, _, _ => .trap "out of fuel"
    | _, [], st => .ok .normal st
    | fuel + 1, i :: is, st =>
      match evalInstr env fuel i st with
      | .ok .normal st' => evalInstrs env fuel is st'
      | other => other
end

/--
  Top-level execution of a raw Wasm32 function body:
  decodes `rawBytes` via `Wasm.Decode.decodeBody`, initializes locals from `args`,
  and evaluates the decoded instructions under `env`.
-/
def execRaw (env : ModuleEnv) (fuel : Nat) (rawBytes : List UInt8)
    (args : List UInt32) (globals : Nat → UInt32) (mem : Mem) :
    Option (List UInt32 × (Nat → UInt32) × Mem) :=
  match Decode.decodeBody rawBytes with
  | none => none
  | some body =>
    let st0 : State := {
      locals  := initLocals args
      globals := globals
      mem     := mem
      stack   := []
    }
    match evalInstrs env fuel body.instrs st0 with
    | .ok .normal st' | .ok .ret st' => some (st'.stack, st'.globals, st'.mem)
    | _ => none

-- =============================================================================
-- Structured control-flow & loop-invariant helper lemmas
-- =============================================================================

/--
  General loop-invariant principle for Wasm32 `loop`:
  Given a decreasing measure `measure : State → Nat`, a loop invariant `Inv : State → Prop`,
  a postcondition `Post : Control → State → Prop`, and a per-iteration fuel bound `bodyFuel`:
  if for every state `st` satisfying `Inv st` and every `f ≥ bodyFuel`, evaluating `body` either:
  - exits the loop (`.normal`, `.br (d + 1)`, or `.ret`) establishing `Post` on the resulting
    outer control signal, OR
  - continues (`.br 0`) to a state `st'` with `Inv st'` and `measure st' < measure st`,
  then for any `fuel ≥ measure st + bodyFuel + 1`, `evalInstr env fuel (.loop bt body) st`
  terminates with `.ok ctrl stFinal` satisfying `Post ctrl stFinal`.
-/
theorem eval_loop_invariant
    (env : ModuleEnv) (bt : BlockType) (body : List Instr)
    (Inv : State → Prop) (Post : Control → State → Prop)
    (measure : State → Nat) (bodyFuel : Nat)
    (hstep : ∀ st f, Inv st → bodyFuel ≤ f →
      (∃ st', evalInstrs env f body st = .ok .normal st' ∧ Post .normal st') ∨
      (∃ d st', evalInstrs env f body st = .ok (.br (d + 1)) st' ∧ Post (.br d) st') ∨
      (∃ st', evalInstrs env f body st = .ok .ret st' ∧ Post .ret st') ∨
      (∃ st', evalInstrs env f body st = .ok (.br 0) st' ∧ Inv st' ∧ measure st' < measure st)) :
    ∀ k st fuel, Inv st → measure st ≤ k → k + bodyFuel + 1 ≤ fuel →
      ∃ ctrl st', evalInstr env fuel (.loop bt body) st = .ok ctrl st' ∧ Post ctrl st' := by
  intro k
  induction k with
  | zero =>
    intro st fuel hinv hle hfuel
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hf : bodyFuel ≤ f := by omega
    simp only [evalInstr]
    rcases hstep st f hinv hf with
      ⟨st', hev, hpost⟩ | ⟨d, st', hev, hpost⟩ | ⟨st', hev, hpost⟩ | ⟨st', _, _, hlt⟩
    · rw [hev]; exact ⟨.normal, st', rfl, hpost⟩
    · rw [hev]; exact ⟨.br d, st', rfl, hpost⟩
    · rw [hev]; exact ⟨.ret, st', rfl, hpost⟩
    · omega
  | succ k ih =>
    intro st fuel hinv hle hfuel
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hf : bodyFuel ≤ f := by omega
    simp only [evalInstr]
    rcases hstep st f hinv hf with
      ⟨st', hev, hpost⟩ | ⟨d, st', hev, hpost⟩ | ⟨st', hev, hpost⟩ | ⟨st', hev, hinv', hlt⟩
    · rw [hev]; exact ⟨.normal, st', rfl, hpost⟩
    · rw [hev]; exact ⟨.br d, st', rfl, hpost⟩
    · rw [hev]; exact ⟨.ret, st', rfl, hpost⟩
    · rw [hev]
      exact ih st' f hinv' (by omega) (by omega)

-- =============================================================================
-- Unified Byte-Addressed Linear Memory (`ByteMem`) — Consistent Byte/Word Aliasing
-- =============================================================================

/--
  Unified byte-addressed Wasm32 linear memory.

  Unlike the legacy `Mem` (which maintained separate `read32` and `read8` maps),
  `ByteMem` has a **single** byte array `read8 : UInt32 → UInt8`. All multi-byte
  loads (`read16`, `read32`) compose little-endian from `read8`, and all stores
  (`store8`, `store32`, `copyBytes`, `fillBytes`) mutate `read8` and log their
  exact written byte interval `(startByte, lenBytes)` in `writeLog`.
-/
structure ByteMem where
  sizeBytes : Nat
  read8     : UInt32 → UInt8
  writeLog  : List (Nat × Nat) := []

/-- Little-endian 16-bit unsigned read composed from 2 bytes of `m.read8`. -/
def ByteMem.read16 (m : ByteMem) (addr : UInt32) : UInt32 :=
  (m.read8 addr).toUInt32 ||| ((m.read8 (addr + 1)).toUInt32 <<< 8)

/-- Little-endian 32-bit word read composed from 4 bytes of `m.read8`. -/
def ByteMem.read32 (m : ByteMem) (addr : UInt32) : UInt32 :=
  (m.read8 addr).toUInt32 |||
  ((m.read8 (addr + 1)).toUInt32 <<< 8) |||
  ((m.read8 (addr + 2)).toUInt32 <<< 16) |||
  ((m.read8 (addr + 3)).toUInt32 <<< 24)

def ByteMem.inBounds8 (m : ByteMem) (addr : UInt32) : Bool :=
  decide (addr.toNat + 1 ≤ m.sizeBytes)

def ByteMem.inBounds16 (m : ByteMem) (addr : UInt32) : Bool :=
  decide (addr.toNat + 2 ≤ m.sizeBytes)

def ByteMem.inBounds32 (m : ByteMem) (addr : UInt32) : Bool :=
  decide (addr.toNat + 4 ≤ m.sizeBytes)

def ByteMem.load8U (m : ByteMem) (addr : UInt32) : Option UInt32 :=
  if m.inBounds8 addr then some (m.read8 addr).toUInt32 else none

def ByteMem.load16U (m : ByteMem) (addr : UInt32) : Option UInt32 :=
  if m.inBounds16 addr then some (m.read16 addr) else none

def ByteMem.load32 (m : ByteMem) (addr : UInt32) : Option UInt32 :=
  if m.inBounds32 addr then some (m.read32 addr) else none

/-- Bounds-checked 1-byte store into `m.read8`. -/
def ByteMem.store8 (m : ByteMem) (addr val : UInt32) : Option ByteMem :=
  if m.inBounds8 addr then
    let b : UInt8 := (val &&& 0xFF).toUInt8
    some { m with
      read8    := fun a => if a == addr then b else m.read8 a
      writeLog := (addr.toNat, 1) :: m.writeLog
    }
  else
    none

/-- Bounds-checked little-endian 4-byte store into `m.read8`. -/
def ByteMem.store32 (m : ByteMem) (addr val : UInt32) : Option ByteMem :=
  if m.inBounds32 addr then
    let b0 : UInt8 := (val &&& 0xFF).toUInt8
    let b1 : UInt8 := ((val >>> 8) &&& 0xFF).toUInt8
    let b2 : UInt8 := ((val >>> 16) &&& 0xFF).toUInt8
    let b3 : UInt8 := ((val >>> 24) &&& 0xFF).toUInt8
    some { m with
      read8 := fun a =>
        if a == addr then b0
        else if a == addr + 1 then b1
        else if a == addr + 2 then b2
        else if a == addr + 3 then b3
        else m.read8 a
      writeLog := (addr.toNat, 4) :: m.writeLog
    }
  else
    none

/-- Bounds-checked `memory.copy dst src len` into `m.read8`. -/
def ByteMem.copyBytes (m : ByteMem) (dst src len : UInt32) : Option ByteMem :=
  if decide (dst.toNat + len.toNat ≤ m.sizeBytes ∧ src.toNat + len.toNat ≤ m.sizeBytes) then
    some { m with
      read8 := fun a =>
        if decide (dst.toNat ≤ a.toNat ∧ a.toNat < dst.toNat + len.toNat) then
          m.read8 (src + (a - dst))
        else
          m.read8 a
      writeLog := (dst.toNat, len.toNat) :: m.writeLog
    }
  else
    none

/-- Bounds-checked `memory.fill dst val len` into `m.read8`. -/
def ByteMem.fillBytes (m : ByteMem) (dst val len : UInt32) : Option ByteMem :=
  if decide (dst.toNat + len.toNat ≤ m.sizeBytes) then
    let b : UInt8 := (val &&& 0xFF).toUInt8
    some { m with
      read8 := fun a =>
        if decide (dst.toNat ≤ a.toNat ∧ a.toNat < dst.toNat + len.toNat) then b
        else m.read8 a
      writeLog := (dst.toNat, len.toNat) :: m.writeLog
    }
  else
    none

/-- Every newly logged byte-range write `(startByte, lenBytes)` satisfies `P`. -/
def ByteMem.NewByteWritesSatisfy (m0 m : ByteMem) (P : Nat → Nat → Prop) : Prop :=
  ∀ r ∈ m.writeLog, r ∈ m0.writeLog ∨ P r.1 r.2

-- =============================================================================
-- Byte/Word Aliasing & Non-Interference Theorems for `ByteMem`
-- =============================================================================

/-- If two `ByteMem`s agree on all 4 bytes `[c, c+4)`, their `read32 c` values are equal. -/
theorem ByteMem.read32_eq_of_read8_eq {m0 m : ByteMem} {c : UInt32}
    (h0 : m.read8 c = m0.read8 c)
    (h1 : m.read8 (c + 1) = m0.read8 (c + 1))
    (h2 : m.read8 (c + 2) = m0.read8 (c + 2))
    (h3 : m.read8 (c + 3) = m0.read8 (c + 3)) :
    m.read32 c = m0.read32 c := by
  simp only [ByteMem.read32, h0, h1, h2, h3]

private theorem u32_add_small_toNat {x : UInt32} {k : Nat}
    (hk : x.toNat + k < 2 ^ 32) (hklt : k < 2 ^ 32) :
    (x + UInt32.ofNat k).toNat = x.toNat + k := by
  have hk' : (UInt32.ofNat k).toNat = k := by
    change k % 2 ^ 32 = k
    exact Nat.mod_eq_of_lt hklt
  rw [UInt32.toNat_add, hk', Nat.mod_eq_of_lt hk]

/-- `ByteMem.store8` preserves `read8` at every byte `a ≠ addr`. -/
theorem ByteMem.read8_store8_disjoint {m m' : ByteMem} {addr val a : UInt32}
    (hs : m.store8 addr val = some m') (hne : a ≠ addr) :
    m'.read8 a = m.read8 a := by
  unfold ByteMem.store8 at hs
  split at hs
  · simp only [Option.some.injEq] at hs; subst hs
    have hbf : (a == addr) = false := beq_false_of_ne hne
    simp [hbf]
  · cases hs

/-- `ByteMem.store32` preserves `read8` at every byte outside `[addr, addr + 4)`. -/
theorem ByteMem.read8_store32_disjoint {m m' : ByteMem} {addr val a : UInt32}
    (hs : m.store32 addr val = some m')
    (hnoWrap : addr.toNat + 4 ≤ 2 ^ 32)
    (hdisj : a.toNat < addr.toNat ∨ addr.toNat + 4 ≤ a.toNat) :
    m'.read8 a = m.read8 a := by
  unfold ByteMem.store32 at hs
  split at hs
  · simp only [Option.some.injEq] at hs; subst hs
    have h1 : (addr + 1).toNat = addr.toNat + 1 :=
      u32_add_small_toNat (k := 1) (by omega) (by decide)
    have h2 : (addr + 2).toNat = addr.toNat + 2 :=
      u32_add_small_toNat (k := 2) (by omega) (by decide)
    have h3 : (addr + 3).toNat = addr.toNat + 3 :=
      u32_add_small_toNat (k := 3) (by omega) (by decide)
    have hne0 : (a == addr) = false := beq_false_of_ne (fun h => by subst h; omega)
    have hne1 : (a == addr + 1) = false := beq_false_of_ne (fun h => by
      have : a.toNat = (addr + 1).toNat := congrArg UInt32.toNat h; omega)
    have hne2 : (a == addr + 2) = false := beq_false_of_ne (fun h => by
      have : a.toNat = (addr + 2).toNat := congrArg UInt32.toNat h; omega)
    have hne3 : (a == addr + 3) = false := beq_false_of_ne (fun h => by
      have : a.toNat = (addr + 3).toNat := congrArg UInt32.toNat h; omega)
    simp [hne0, hne1, hne2, hne3]
  · cases hs

/-- `ByteMem.copyBytes` preserves `read8` at every byte outside `[dst, dst + len)`. -/
theorem ByteMem.read8_copyBytes_disjoint {m m' : ByteMem} {dst src len a : UInt32}
    (hs : m.copyBytes dst src len = some m')
    (hdisj : a.toNat < dst.toNat ∨ dst.toNat + len.toNat ≤ a.toNat) :
    m'.read8 a = m.read8 a := by
  unfold ByteMem.copyBytes at hs
  split at hs
  · simp only [Option.some.injEq] at hs; subst hs
    have hfalse : ¬(dst.toNat ≤ a.toNat ∧ a.toNat < dst.toNat + len.toNat) := by omega
    simp [hfalse]
  · cases hs

/-- `ByteMem.fillBytes` preserves `read8` at every byte outside `[dst, dst + len)`. -/
theorem ByteMem.read8_fillBytes_disjoint {m m' : ByteMem} {dst val len a : UInt32}
    (hs : m.fillBytes dst val len = some m')
    (hdisj : a.toNat < dst.toNat ∨ dst.toNat + len.toNat ≤ a.toNat) :
    m'.read8 a = m.read8 a := by
  unfold ByteMem.fillBytes at hs
  split at hs
  · simp only [Option.some.injEq] at hs; subst hs
    have hfalse : ¬(dst.toNat ≤ a.toNat ∧ a.toNat < dst.toNat + len.toNat) := by omega
    simp [hfalse]
  · cases hs

/-- Exact little-endian round-trip: `store32 addr val` followed by `read32 addr` returns `val`. -/
theorem ByteMem.read32_store32_same {m m' : ByteMem} {addr val : UInt32}
    (hs : m.store32 addr val = some m') (hnoWrap : addr.toNat + 4 ≤ 2 ^ 32) :
    m'.read32 addr = val := by
  unfold ByteMem.store32 at hs
  split at hs
  · simp only [Option.some.injEq] at hs; subst hs
    have h1 : (addr + 1).toNat = addr.toNat + 1 :=
      u32_add_small_toNat (k := 1) (by omega) (by decide)
    have h2 : (addr + 2).toNat = addr.toNat + 2 :=
      u32_add_small_toNat (k := 2) (by omega) (by decide)
    have h3 : (addr + 3).toNat = addr.toNat + 3 :=
      u32_add_small_toNat (k := 3) (by omega) (by decide)
    have h10 : (addr + 1 == addr) = false := beq_false_of_ne (fun h => by
      have : (addr + 1).toNat = addr.toNat := congrArg UInt32.toNat h; omega)
    have h20 : (addr + 2 == addr) = false := beq_false_of_ne (fun h => by
      have : (addr + 2).toNat = addr.toNat := congrArg UInt32.toNat h; omega)
    have h21 : (addr + 2 == addr + 1) = false := beq_false_of_ne (fun h => by
      have : (addr + 2).toNat = (addr + 1).toNat := congrArg UInt32.toNat h; omega)
    have h30 : (addr + 3 == addr) = false := beq_false_of_ne (fun h => by
      have : (addr + 3).toNat = addr.toNat := congrArg UInt32.toNat h; omega)
    have h31 : (addr + 3 == addr + 1) = false := beq_false_of_ne (fun h => by
      have : (addr + 3).toNat = (addr + 1).toNat := congrArg UInt32.toNat h; omega)
    have h32 : (addr + 3 == addr + 2) = false := beq_false_of_ne (fun h => by
      have : (addr + 3).toNat = (addr + 2).toNat := congrArg UInt32.toNat h; omega)
    simp only [ByteMem.read32, beq_self_eq_true, ite_true, h10, h20, h21, h30, h31, h32,
      Bool.false_eq_true, ite_false]
    apply UInt32.eq_of_toBitVec_eq
    apply BitVec.eq_of_toNat_eq
    change (((val &&& 0xFF).toUInt8).toUInt32 |||
      ((((val >>> 8) &&& 0xFF).toUInt8).toUInt32 <<< 8) |||
      ((((val >>> 16) &&& 0xFF).toUInt8).toUInt32 <<< 16) |||
      ((((val >>> 24) &&& 0xFF).toUInt8).toUInt32 <<< 24)).toNat = val.toNat
    have hlt := val.toNat_lt
    have hb0 : ((val &&& 0xFF).toUInt8).toUInt32.toNat = val.toNat % 2 ^ 8 := by
      simp only [UInt8.toNat_toUInt32, UInt32.toNat_toUInt8, UInt32.toNat_and]
      have hff : (0xFF : UInt32).toNat = 2 ^ 8 - 1 := by decide
      rw [hff, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]
    have hb1 : (((val >>> 8) &&& 0xFF).toUInt8).toUInt32.toNat = (val.toNat / 2 ^ 8) % 2 ^ 8 := by
      simp only [UInt8.toNat_toUInt32, UInt32.toNat_toUInt8, UInt32.toNat_and, UInt32.toNat_shiftRight]
      have hff : (0xFF : UInt32).toNat = 2 ^ 8 - 1 := by decide
      have h8 : (8 : UInt32).toNat % 32 = 8 := by decide
      rw [h8, Nat.shiftRight_eq_div_pow, hff, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]
    have hb2 : (((val >>> 16) &&& 0xFF).toUInt8).toUInt32.toNat = (val.toNat / 2 ^ 16) % 2 ^ 8 := by
      simp only [UInt8.toNat_toUInt32, UInt32.toNat_toUInt8, UInt32.toNat_and, UInt32.toNat_shiftRight]
      have hff : (0xFF : UInt32).toNat = 2 ^ 8 - 1 := by decide
      have h16 : (16 : UInt32).toNat % 32 = 16 := by decide
      rw [h16, Nat.shiftRight_eq_div_pow, hff, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]
    have hb3 : (((val >>> 24) &&& 0xFF).toUInt8).toUInt32.toNat = (val.toNat / 2 ^ 24) % 2 ^ 8 := by
      simp only [UInt8.toNat_toUInt32, UInt32.toNat_toUInt8, UInt32.toNat_and, UInt32.toNat_shiftRight]
      have hff : (0xFF : UInt32).toNat = 2 ^ 8 - 1 := by decide
      have h24 : (24 : UInt32).toNat % 32 = 24 := by decide
      rw [h24, Nat.shiftRight_eq_div_pow, hff, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]
    have hsh1 : ((((val >>> 8) &&& 0xFF).toUInt8).toUInt32 <<< 8).toNat = ((val.toNat / 2 ^ 8) % 2 ^ 8) <<< 8 := by
      rw [UInt32.toNat_shiftLeft, hb1]
      have h8 : (8 : UInt32).toNat % 32 = 8 := by decide
      rw [h8, Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega)]
    have hsh2 : ((((val >>> 16) &&& 0xFF).toUInt8).toUInt32 <<< 16).toNat = ((val.toNat / 2 ^ 16) % 2 ^ 8) <<< 16 := by
      rw [UInt32.toNat_shiftLeft, hb2]
      have h16 : (16 : UInt32).toNat % 32 = 16 := by decide
      rw [h16, Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega)]
    have hsh3 : ((((val >>> 24) &&& 0xFF).toUInt8).toUInt32 <<< 24).toNat = ((val.toNat / 2 ^ 24) % 2 ^ 8) <<< 24 := by
      rw [UInt32.toNat_shiftLeft, hb3]
      have h24 : (24 : UInt32).toNat % 32 = 24 := by decide
      rw [h24, Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega)]
    simp only [UInt32.toNat_or, hb0, hsh1, hsh2, hsh3]
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    by_cases h8 : i < 8
    · have h1' : ¬(8 ≤ i) := by omega
      have h2' : ¬(16 ≤ i) := by omega
      have h3' : ¬(24 ≤ i) := by omega
      simp [h8, h1', h2', h3']
    · by_cases h16 : i < 16
      · have h1' : 8 ≤ i := by omega
        have h1s : i - 8 < 8 := by omega
        have h2' : ¬(16 ≤ i) := by omega
        have h3' : ¬(24 ≤ i) := by omega
        simp [h8, h1', h1s, h2', h3']
      · by_cases h24 : i < 24
        · have h1s : ¬(i - 8 < 8) := by omega
          have h2' : 16 ≤ i := by omega
          have h2s : i - 16 < 8 := by omega
          have h3' : ¬(24 ≤ i) := by omega
          simp [h8, h1s, h2', h2s, h3']
        · by_cases h32 : i < 32
          · have h1s : ¬(i - 8 < 8) := by omega
            have h2s : ¬(i - 16 < 8) := by omega
            have h3' : 24 ≤ i := by omega
            have h3s : i - 24 < 8 := by omega
            simp [h8, h1s, h2s, h3', h3s]
          · have h1s : ¬(i - 8 < 8) := by omega
            have h2s : ¬(i - 16 < 8) := by omega
            have h3s : ¬(i - 24 < 8) := by omega
            have hhi : val.toNat.testBit i = false :=
              Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega)))
            simp [h8, h1s, h2s, h3s, hhi]
  · cases hs

/-- `ByteMem.store32` preserves `read32 c` whenever `[addr, addr+4)` is disjoint from `[c, c+4)`. -/
theorem ByteMem.read32_store32_disjoint {m m' : ByteMem} {addr val c : UInt32}
    (hs : m.store32 addr val = some m')
    (hnoWrapA : addr.toNat + 4 ≤ 2 ^ 32)
    (hnoWrapC : c.toNat + 4 ≤ 2 ^ 32)
    (hdisj : addr.toNat + 4 ≤ c.toNat ∨ c.toNat + 4 ≤ addr.toNat) :
    m'.read32 c = m.read32 c := by
  have hc1 : (c + 1).toNat = c.toNat + 1 := u32_add_small_toNat (k := 1) (by omega) (by decide)
  have hc2 : (c + 2).toNat = c.toNat + 2 := u32_add_small_toNat (k := 2) (by omega) (by decide)
  have hc3 : (c + 3).toNat = c.toNat + 3 := u32_add_small_toNat (k := 3) (by omega) (by decide)
  exact ByteMem.read32_eq_of_read8_eq
    (ByteMem.read8_store32_disjoint hs hnoWrapA (by omega))
    (ByteMem.read8_store32_disjoint hs hnoWrapA (by omega))
    (ByteMem.read8_store32_disjoint hs hnoWrapA (by omega))
    (ByteMem.read8_store32_disjoint hs hnoWrapA (by omega))

/-- `ByteMem.store8` preserves `read32 c` whenever `addr ∉ [c, c+4)`. -/
theorem ByteMem.read32_store8_disjoint {m m' : ByteMem} {addr val c : UInt32}
    (hs : m.store8 addr val = some m')
    (hnoWrapC : c.toNat + 4 ≤ 2 ^ 32)
    (hdisj : addr.toNat + 1 ≤ c.toNat ∨ c.toNat + 4 ≤ addr.toNat) :
    m'.read32 c = m.read32 c := by
  have hc1 : (c + 1).toNat = c.toNat + 1 := u32_add_small_toNat (k := 1) (by omega) (by decide)
  have hc2 : (c + 2).toNat = c.toNat + 2 := u32_add_small_toNat (k := 2) (by omega) (by decide)
  have hc3 : (c + 3).toNat = c.toNat + 3 := u32_add_small_toNat (k := 3) (by omega) (by decide)
  exact ByteMem.read32_eq_of_read8_eq
    (ByteMem.read8_store8_disjoint hs (fun h => by subst h; omega))
    (ByteMem.read8_store8_disjoint hs (fun h => by have := congrArg UInt32.toNat h; omega))
    (ByteMem.read8_store8_disjoint hs (fun h => by have := congrArg UInt32.toNat h; omega))
    (ByteMem.read8_store8_disjoint hs (fun h => by have := congrArg UInt32.toNat h; omega))

/-- `ByteMem.copyBytes` preserves `read32 c` whenever `[dst, dst+len)` is disjoint from `[c, c+4)`. -/
theorem ByteMem.read32_copyBytes_disjoint {m m' : ByteMem} {dst src len c : UInt32}
    (hs : m.copyBytes dst src len = some m')
    (hnoWrapC : c.toNat + 4 ≤ 2 ^ 32)
    (hdisj : dst.toNat + len.toNat ≤ c.toNat ∨ c.toNat + 4 ≤ dst.toNat) :
    m'.read32 c = m.read32 c := by
  have hc1 : (c + 1).toNat = c.toNat + 1 := u32_add_small_toNat (k := 1) (by omega) (by decide)
  have hc2 : (c + 2).toNat = c.toNat + 2 := u32_add_small_toNat (k := 2) (by omega) (by decide)
  have hc3 : (c + 3).toNat = c.toNat + 3 := u32_add_small_toNat (k := 3) (by omega) (by decide)
  exact ByteMem.read32_eq_of_read8_eq
    (ByteMem.read8_copyBytes_disjoint hs (by omega))
    (ByteMem.read8_copyBytes_disjoint hs (by omega))
    (ByteMem.read8_copyBytes_disjoint hs (by omega))
    (ByteMem.read8_copyBytes_disjoint hs (by omega))

/-- `ByteMem.fillBytes` preserves `read32 c` whenever `[dst, dst+len)` is disjoint from `[c, c+4)`. -/
theorem ByteMem.read32_fillBytes_disjoint {m m' : ByteMem} {dst val len c : UInt32}
    (hs : m.fillBytes dst val len = some m')
    (hnoWrapC : c.toNat + 4 ≤ 2 ^ 32)
    (hdisj : dst.toNat + len.toNat ≤ c.toNat ∨ c.toNat + 4 ≤ dst.toNat) :
    m'.read32 c = m.read32 c := by
  have hc1 : (c + 1).toNat = c.toNat + 1 := u32_add_small_toNat (k := 1) (by omega) (by decide)
  have hc2 : (c + 2).toNat = c.toNat + 2 := u32_add_small_toNat (k := 2) (by omega) (by decide)
  have hc3 : (c + 3).toNat = c.toNat + 3 := u32_add_small_toNat (k := 3) (by omega) (by decide)
  exact ByteMem.read32_eq_of_read8_eq
    (ByteMem.read8_fillBytes_disjoint hs (by omega))
    (ByteMem.read8_fillBytes_disjoint hs (by omega))
    (ByteMem.read8_fillBytes_disjoint hs (by omega))
    (ByteMem.read8_fillBytes_disjoint hs (by omega))

-- =============================================================================
-- Operational Semantics over Unified `ByteMem`
-- =============================================================================

/-- Execution state over the unified byte-addressed linear memory `ByteMem`. -/
structure ByteState where
  locals  : Nat → UInt32
  globals : Nat → UInt32
  mem     : ByteMem
  stack   : List UInt32

/-- Evaluation result over `ByteState`. -/
inductive ByteEvalResult where
  | ok (ctrl : Control) (st : ByteState)
  | trap (msg : String)

mutual
  /-- Evaluate a single Wasm32 instruction over the unified byte-addressed `ByteMem`. -/
  def byteEvalInstr (env : ModuleEnv) : Nat → Instr → ByteState → ByteEvalResult
    | 0, _, _ => .trap "out of fuel"
    | fuel + 1, instr, st =>
      match instr with
      | .nop => .ok .normal st
      | .unreachable => .trap "unreachable"
      | .drop =>
        match st.stack with
        | _ :: rest => .ok .normal { st with stack := rest }
        | [] => .trap "stack underflow (drop)"
      | .select =>
        match st.stack with
        | c :: v2 :: v1 :: rest =>
          let res := if c != 0 then v1 else v2
          .ok .normal { st with stack := res :: rest }
        | _ => .trap "stack underflow (select)"
      | .ret => .ok .ret st
      | .br d => .ok (.br d) st
      | .brIf d =>
        match st.stack with
        | c :: rest =>
          let st' := { st with stack := rest }
          if c != 0 then .ok (.br d) st' else .ok .normal st'
        | [] => .trap "stack underflow (br_if)"
      | .localGet idx =>
        .ok .normal { st with stack := st.locals idx :: st.stack }
      | .localSet idx =>
        match st.stack with
        | v :: rest =>
          .ok .normal { st with locals := setAt st.locals idx v, stack := rest }
        | [] => .trap "stack underflow (local.set)"
      | .localTee idx =>
        match st.stack with
        | v :: rest =>
          .ok .normal { st with locals := setAt st.locals idx v, stack := v :: rest }
        | [] => .trap "stack underflow (local.tee)"
      | .globalGet idx =>
        .ok .normal { st with stack := st.globals idx :: st.stack }
      | .globalSet idx =>
        match st.stack with
        | v :: rest =>
          .ok .normal { st with globals := setAt st.globals idx v, stack := rest }
        | [] => .trap "stack underflow (global.set)"
      | .i32Const v =>
        .ok .normal { st with stack := v :: st.stack }
      | .i32Load _ offset =>
        match st.stack with
        | base :: rest =>
          match effectiveAddr base offset with
          | some ea =>
            match st.mem.load32 ea with
            | some v => .ok .normal { st with stack := v :: rest }
            | none => .trap "memory load out of bounds"
          | none => .trap "memory load address overflow"
        | [] => .trap "stack underflow (i32.load)"
      | .i32Load8U _ offset =>
        match st.stack with
        | base :: rest =>
          match effectiveAddr base offset with
          | some ea =>
            match st.mem.load8U ea with
            | some v => .ok .normal { st with stack := v :: rest }
            | none => .trap "memory load8_u out of bounds"
          | none => .trap "memory load8_u address overflow"
        | [] => .trap "stack underflow (i32.load8_u)"
      | .i32Store _ offset =>
        match st.stack with
        | val :: base :: rest =>
          match effectiveAddr base offset with
          | some ea =>
            match st.mem.store32 ea val with
            | some mem' => .ok .normal { st with mem := mem', stack := rest }
            | none => .trap "memory store out of bounds"
          | none => .trap "memory store address overflow"
        | _ => .trap "stack underflow (i32.store)"
      | .i32Store8 _ offset =>
        match st.stack with
        | val :: base :: rest =>
          match effectiveAddr base offset with
          | some ea =>
            match st.mem.store8 ea val with
            | some mem' => .ok .normal { st with mem := mem', stack := rest }
            | none => .trap "memory store8 out of bounds"
          | none => .trap "memory store8 address overflow"
        | _ => .trap "stack underflow (i32.store8)"
      | .memoryCopy =>
        match st.stack with
        | len :: src :: dst :: rest =>
          match st.mem.copyBytes dst src len with
          | some mem' => .ok .normal { st with mem := mem', stack := rest }
          | none => .trap "memory.copy out of bounds"
        | _ => .trap "stack underflow (memory.copy)"
      | .i32Eqz =>
        match st.stack with
        | a :: rest => .ok .normal { st with stack := boolToU32 (a == 0) :: rest }
        | [] => .trap "stack underflow (i32.eqz)"
      | .i32Eq =>
        match st.stack with
        | b :: a :: rest => .ok .normal { st with stack := boolToU32 (a == b) :: rest }
        | _ => .trap "stack underflow (i32.eq)"
      | .i32Ne =>
        match st.stack with
        | b :: a :: rest => .ok .normal { st with stack := boolToU32 (a != b) :: rest }
        | _ => .trap "stack underflow (i32.ne)"
      | .i32LtS =>
        match st.stack with
        | b :: a :: rest => .ok .normal { st with stack := boolToU32 (decide (toInt32 a < toInt32 b)) :: rest }
        | _ => .trap "stack underflow (i32.lt_s)"
      | .i32LtU =>
        match st.stack with
        | b :: a :: rest => .ok .normal { st with stack := boolToU32 (a < b) :: rest }
        | _ => .trap "stack underflow (i32.lt_u)"
      | .i32GtS =>
        match st.stack with
        | b :: a :: rest => .ok .normal { st with stack := boolToU32 (decide (toInt32 b < toInt32 a)) :: rest }
        | _ => .trap "stack underflow (i32.gt_s)"
      | .i32GtU =>
        match st.stack with
        | b :: a :: rest => .ok .normal { st with stack := boolToU32 (b < a) :: rest }
        | _ => .trap "stack underflow (i32.gt_u)"
      | .i32LeS =>
        match st.stack with
        | b :: a :: rest => .ok .normal { st with stack := boolToU32 (decide (toInt32 a ≤ toInt32 b)) :: rest }
        | _ => .trap "stack underflow (i32.le_s)"
      | .i32LeU =>
        match st.stack with
        | b :: a :: rest => .ok .normal { st with stack := boolToU32 (a ≤ b) :: rest }
        | _ => .trap "stack underflow (i32.le_u)"
      | .i32GeS =>
        match st.stack with
        | b :: a :: rest => .ok .normal { st with stack := boolToU32 (decide (toInt32 b ≤ toInt32 a)) :: rest }
        | _ => .trap "stack underflow (i32.ge_s)"
      | .i32GeU =>
        match st.stack with
        | b :: a :: rest => .ok .normal { st with stack := boolToU32 (b ≤ a) :: rest }
        | _ => .trap "stack underflow (i32.ge_u)"
      | .i32Add =>
        match st.stack with
        | b :: a :: rest => .ok .normal { st with stack := (a + b) :: rest }
        | _ => .trap "stack underflow (i32.add)"
      | .i32Sub =>
        match st.stack with
        | b :: a :: rest => .ok .normal { st with stack := (a - b) :: rest }
        | _ => .trap "stack underflow (i32.sub)"
      | .i32Mul =>
        match st.stack with
        | b :: a :: rest => .ok .normal { st with stack := (a * b) :: rest }
        | _ => .trap "stack underflow (i32.mul)"
      | .i32And =>
        match st.stack with
        | b :: a :: rest => .ok .normal { st with stack := (a &&& b) :: rest }
        | _ => .trap "stack underflow (i32.and)"
      | .i32Or =>
        match st.stack with
        | b :: a :: rest => .ok .normal { st with stack := (a ||| b) :: rest }
        | _ => .trap "stack underflow (i32.or)"
      | .i32Xor =>
        match st.stack with
        | b :: a :: rest => .ok .normal { st with stack := (a ^^^ b) :: rest }
        | _ => .trap "stack underflow (i32.xor)"
      | .i32Shl =>
        match st.stack with
        | b :: a :: rest => .ok .normal { st with stack := (a <<< (b &&& 31)) :: rest }
        | _ => .trap "stack underflow (i32.shl)"
      | .i32ShrS =>
        match st.stack with
        | b :: a :: rest =>
          let res := UInt32.ofBitVec (BitVec.sshiftRight a.toBitVec (b &&& 31).toNat)
          .ok .normal { st with stack := res :: rest }
        | _ => .trap "stack underflow (i32.shr_s)"
      | .i32ShrU =>
        match st.stack with
        | b :: a :: rest => .ok .normal { st with stack := (a >>> (b &&& 31)) :: rest }
        | _ => .trap "stack underflow (i32.shr_u)"
      | .block _ body =>
        match byteEvalInstrs env fuel body st with
        | .ok .normal st' => .ok .normal st'
        | .ok (.br 0) st' => .ok .normal st'
        | .ok (.br (d + 1)) st' => .ok (.br d) st'
        | .ok .ret st' => .ok .ret st'
        | .trap msg => .trap msg
      | .loop bt body =>
        match byteEvalInstrs env fuel body st with
        | .ok .normal st' => .ok .normal st'
        | .ok (.br 0) st' => byteEvalInstr env fuel (.loop bt body) st'
        | .ok (.br (d + 1)) st' => .ok (.br d) st'
        | .ok .ret st' => .ok .ret st'
        | .trap msg => .trap msg
      | .ifElse _ thenBody elseBody =>
        match st.stack with
        | c :: rest =>
          let branch := if c != 0 then thenBody else elseBody
          match byteEvalInstrs env fuel branch { st with stack := rest } with
          | .ok .normal st' => .ok .normal st'
          | .ok (.br 0) st' => .ok .normal st'
          | .ok (.br (d + 1)) st' => .ok (.br d) st'
          | .ok .ret st' => .ok .ret st'
          | .trap msg => .trap msg
        | [] => .trap "stack underflow (if)"
      | .call funcIdx =>
        match env funcIdx with
        | none => .trap "unknown function index"
        | some spec =>
          match Decode.decodeBody spec.rawBytes with
          | none => .trap "callee decode failed"
          | some body =>
            match popArgs spec.numParams st.stack with
            | none => .trap "stack underflow (call)"
            | some (args, callerStack) =>
              let calleeSt : ByteState := {
                locals  := initLocals args
                globals := st.globals
                mem     := st.mem
                stack   := []
              }
              match byteEvalInstrs env fuel body.instrs calleeSt with
              | .ok .normal resSt | .ok .ret resSt =>
                match takeResults spec.numResults resSt.stack with
                | some retVals =>
                  .ok .normal {
                    locals  := st.locals
                    globals := resSt.globals
                    mem     := resSt.mem
                    stack   := retVals ++ callerStack
                  }
                | none => .trap "callee missing return value"
              | .ok (.br _) _ => .trap "unhandled branch out of function"
              | .trap msg => .trap msg

  /-- Evaluate a list of instructions sequentially over `ByteMem`. -/
  def byteEvalInstrs (env : ModuleEnv) : Nat → List Instr → ByteState → ByteEvalResult
    | 0, _, _ => .trap "out of fuel"
    | _, [], st => .ok .normal st
    | fuel + 1, i :: is, st =>
      match byteEvalInstr env fuel i st with
      | .ok .normal st' => byteEvalInstrs env fuel is st'
      | other => other
end

/-- Top-level execution of a raw Wasm32 function body over the unified byte-addressed `ByteMem`. -/
def byteExecRaw (env : ModuleEnv) (fuel : Nat) (rawBytes : List UInt8)
    (args : List UInt32) (globals : Nat → UInt32) (mem : ByteMem) :
    Option (List UInt32 × (Nat → UInt32) × ByteMem) :=
  match Decode.decodeBody rawBytes with
  | none => none
  | some body =>
    let st0 : ByteState := {
      locals  := initLocals args
      globals := globals
      mem     := mem
      stack   := []
    }
    match byteEvalInstrs env fuel body.instrs st0 with
    | .ok .normal st' | .ok .ret st' => some (st'.stack, st'.globals, st'.mem)
    | _ => none

end Wasm
