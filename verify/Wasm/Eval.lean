import Wasm.Syntax
import Wasm.Decode

/-!
  `Wasm.Eval` — Fuel-indexed operational semantics for Wasm32 with explicit
  linear-memory bounds checking and a `Mem.writeLog` / `Mem.WritesSatisfy` predicate.

  Every function call decodes the callee's raw Wasm32 bytecode directly via
  `Wasm.Decode.decodeBody`, so execution is mechanically tied to the binary.
-/

namespace Wasm

/-- Linear memory model: size in bytes, 32-bit word view, and explicit write log. -/
structure Mem where
  sizeBytes : Nat
  read32    : UInt32 → UInt32
  writeLog  : List UInt32

/-- Bounds check for a 4-byte `i32.load` / `i32.store` at effective address `addr`. -/
def Mem.inBounds (m : Mem) (addr : UInt32) : Bool :=
  decide (addr.toNat + 4 ≤ m.sizeBytes)

/-- Bounds-checked 32-bit load. -/
def Mem.load32 (m : Mem) (addr : UInt32) : Option UInt32 :=
  if m.inBounds addr then some (m.read32 addr) else none

/-- Bounds-checked 32-bit store, appending `addr` to `writeLog`. -/
def Mem.store32 (m : Mem) (addr val : UInt32) : Option Mem :=
  if m.inBounds addr then
    some {
      sizeBytes := m.sizeBytes
      read32    := fun a => if a == addr then val else m.read32 a
      writeLog  := addr :: m.writeLog
    }
  else
    none

/-- Every 32-bit store address recorded in `m.writeLog` satisfies `P`. -/
def Mem.WritesSatisfy (m : Mem) (P : UInt32 → Prop) : Prop :=
  ∀ a ∈ m.writeLog, P a

/-- Every newly logged write (relative to an initial memory `m0`) satisfies `P`. -/
def Mem.NewWritesSatisfy (m0 m : Mem) (P : UInt32 → Prop) : Prop :=
  ∀ a ∈ m.writeLog, a ∈ m0.writeLog ∨ P a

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

/-- Effective address for `i32.load` / `i32.store`: `(base + offset)` with no 32-bit wrap. -/
def effectiveAddr (base offset : UInt32) : Option UInt32 :=
  if base.toNat + offset.toNat < 2 ^ 32 then
    some (base + offset)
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
      | .i32LtU =>
        match st.stack with
        | b :: a :: rest => .ok .normal { st with stack := boolToU32 (a < b) :: rest }
        | _ => .trap "stack underflow (i32.lt_u)"
      | .i32GtU =>
        match st.stack with
        | b :: a :: rest => .ok .normal { st with stack := boolToU32 (b < a) :: rest }
        | _ => .trap "stack underflow (i32.gt_u)"
      | .i32LeU =>
        match st.stack with
        | b :: a :: rest => .ok .normal { st with stack := boolToU32 (a ≤ b) :: rest }
        | _ => .trap "stack underflow (i32.le_u)"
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

end Wasm
