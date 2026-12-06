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

/-- Bounds-checked 32-bit load. -/
def Mem.load32 (m : Mem) (addr : UInt32) : Option UInt32 :=
  if m.inBounds addr then some (m.read32 addr) else none

/-- Bounds-checked 8-bit unsigned load (zero-extended to `UInt32`). -/
def Mem.load8U (m : Mem) (addr : UInt32) : Option UInt32 :=
  if m.inBounds8 addr then some (m.read8 addr).toUInt32 else none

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

end Wasm
