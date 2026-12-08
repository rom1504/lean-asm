import Wasm.TypedDecode
import Wasm.Eval

/-!
  `Wasm.TypedOps` — Typed value domain (`Val`), machine state (`TypedState`),
  module environment (`TypedModuleEnv`), and atomic/numeric/memory step helper
  (`evalTypedPrim`) for `Wasm.TypedEval`.
-/

namespace Wasm

/-- Typed Wasm32 runtime value (`i32` or `i64`). -/
inductive Val where
  | i32 (v : UInt32)
  | i64 (v : UInt64)
  deriving Repr, DecidableEq

/-- Runtime type tag of a `Val`. -/
def Val.valType : Val → ValType
  | .i32 _ => .i32
  | .i64 _ => .i64

/-- Default zero-initialization value for a `ValType`. -/
def ValType.defaultVal : ValType → Val
  | .i32 => .i32 0
  | .i64 => .i64 0

/-- Interpret a `UInt64` bit pattern as a signed 64-bit two's-complement integer. -/
def toInt64 (x : UInt64) : Int :=
  if x.toNat < 2 ^ 63 then (x.toNat : Int) else (x.toNat : Int) - 2 ^ 64

/-- Convert a signed integer to its 32-bit two's-complement `UInt32` bit pattern. -/
def ofInt32 (z : Int) : UInt32 :=
  UInt32.ofNat (z.emod (2 ^ 32)).toNat

/-- Convert a signed integer to its 64-bit two's-complement `UInt64` bit pattern. -/
def ofInt64 (z : Int) : UInt64 :=
  UInt64.ofNat (z.emod (2 ^ 64)).toNat

/-- Sign-extend an 8-bit unsigned value (`< 256`) to `UInt32`. -/
def signExtend8 (v : UInt32) : UInt32 :=
  if v >= 128 then v ||| 0xffffff00 else v

/-- Sign-extend a 16-bit unsigned value (`< 65536`) to `UInt32`. -/
def signExtend16 (v : UInt32) : UInt32 :=
  if v >= 32768 then v ||| 0xffff0000 else v

/-- Bounds-checked little-endian 2-byte store into `ByteMem.read8`. -/
def ByteMem.store16 (m : ByteMem) (addr val : UInt32) : Option ByteMem :=
  if m.inBounds16 addr then
    let b0 : UInt8 := (val &&& 0xFF).toUInt8
    let b1 : UInt8 := ((val >>> 8) &&& 0xFF).toUInt8
    some { m with
      read8 := fun a =>
        if a == addr then b0
        else if a == addr + 1 then b1
        else m.read8 a
      writeLog := (addr.toNat, 2) :: m.writeLog
    }
  else
    none

/-- Update a typed functional map at index `idx`. -/
def setValAt (f : Nat → Val) (idx : Nat) (v : Val) : Nat → Val :=
  fun i => if i == idx then v else f i

/-- Initialize typed locals from call arguments followed by declared local types. -/
def initTypedLocals (args : List Val) (localTypes : List ValType) : Nat → Val :=
  let initList := args ++ localTypes.map ValType.defaultVal
  fun i => initList.getD i (.i32 0)

/-- Pop `n` arguments from the typed operand stack (top of stack is the last parameter). -/
def popTypedArgs : Nat → List Val → Option (List Val × List Val)
  | 0, stk => some ([], stk)
  | n + 1, v :: rest =>
    match popTypedArgs n rest with
    | some (args, stk') => some (args ++ [v], stk')
    | none => none
  | _ + 1, [] => none

/-- Take `n` values from the top of the typed operand stack (preserving stack order). -/
def takeTypedVals : Nat → List Val → Option (List Val)
  | 0, _ => some []
  | n + 1, v :: rest =>
    match takeTypedVals n rest with
    | some vs => some (v :: vs)
    | none => none
  | _ + 1, [] => none

/-- Check that a list of values matches a list of expected `ValType`s. -/
def checkValTypes (vals : List Val) (tys : List ValType) : Bool :=
  vals.map Val.valType == tys

/-- Function type signature (parameter and result value types). -/
structure FuncSig where
  paramTypes  : List ValType
  resultTypes : List ValType
  deriving Repr, DecidableEq

/-- Typed bytecode specification of a Wasm function in the module. -/
structure TypedFuncSpec where
  sig      : FuncSig
  rawBytes : List UInt8
  deriving Repr

/-- Typed module environment with functions, explicit indirect-call table, and type signatures. -/
structure TypedModuleEnv where
  funcs : Nat → Option TypedFuncSpec
  table : Nat → Option Nat := fun _ => none
  types : Nat → Option FuncSig := fun _ => none

/-- Typed Wasm32 execution state over `ByteMem`. -/
structure TypedState where
  locals  : Nat → Val
  globals : Nat → Val
  mem     : ByteMem
  stack   : List Val

/-- Evaluation result over `TypedState`. -/
inductive TypedEvalResult where
  | ok (ctrl : Control) (st : TypedState)
  | trap (msg : String)

/-- Evaluate a single non-control, non-call typed Wasm32 instruction.
    Returns `none` only for structured control/call instructions handled by `typedEvalInstr`. -/
def evalTypedPrim (instr : TInstr) (st : TypedState) : Option TypedEvalResult :=
  match instr with
  | .nop => some (.ok .normal st)
  | .unreachable => some (.trap "unreachable")
  | .drop =>
    some <| match st.stack with
      | _ :: rest => .ok .normal { st with stack := rest }
      | [] => .trap "stack underflow (drop)"
  | .select =>
    some <| match st.stack with
      | .i32 c :: v2 :: v1 :: rest =>
        if v1.valType == v2.valType then
          .ok .normal { st with stack := (if c != 0 then v1 else v2) :: rest }
        else .trap "type mismatch (select)"
      | _ => .trap "stack/type error (select)"
  | .localGet idx =>
    some (.ok .normal { st with stack := st.locals idx :: st.stack })
  | .localSet idx =>
    some <| match st.stack with
      | v :: rest => .ok .normal { st with locals := setValAt st.locals idx v, stack := rest }
      | [] => .trap "stack underflow (local.set)"
  | .localTee idx =>
    some <| match st.stack with
      | v :: rest => .ok .normal { st with locals := setValAt st.locals idx v, stack := v :: rest }
      | [] => .trap "stack underflow (local.tee)"
  | .globalGet idx =>
    some (.ok .normal { st with stack := st.globals idx :: st.stack })
  | .globalSet idx =>
    some <| match st.stack with
      | v :: rest => .ok .normal { st with globals := setValAt st.globals idx v, stack := rest }
      | [] => .trap "stack underflow (global.set)"
  | .i32Const v => some (.ok .normal { st with stack := .i32 v :: st.stack })
  | .i64Const v => some (.ok .normal { st with stack := .i64 v :: st.stack })
  | .i32Load _ offset =>
    some <| match st.stack with
      | .i32 base :: rest =>
        match effectiveAddr base offset with
        | some ea => match st.mem.load32 ea with
          | some v => .ok .normal { st with stack := .i32 v :: rest }
          | none => .trap "memory load out of bounds"
        | none => .trap "memory load address overflow"
      | _ => .trap "stack/type error (i32.load)"
  | .i64Load _ offset =>
    some <| match st.stack with
      | .i32 base :: rest =>
        match effectiveAddr base offset with
        | some ea => match st.mem.load64 ea with
          | some v => .ok .normal { st with stack := .i64 v :: rest }
          | none => .trap "memory load64 out of bounds"
        | none => .trap "memory load64 address overflow"
      | _ => .trap "stack/type error (i64.load)"
  | .i32Load8S _ offset =>
    some <| match st.stack with
      | .i32 base :: rest =>
        match effectiveAddr base offset with
        | some ea => match st.mem.load8U ea with
          | some v => .ok .normal { st with stack := .i32 (signExtend8 v) :: rest }
          | none => .trap "memory load8_s out of bounds"
        | none => .trap "memory load8_s address overflow"
      | _ => .trap "stack/type error (i32.load8_s)"
  | .i32Load8U _ offset =>
    some <| match st.stack with
      | .i32 base :: rest =>
        match effectiveAddr base offset with
        | some ea => match st.mem.load8U ea with
          | some v => .ok .normal { st with stack := .i32 v :: rest }
          | none => .trap "memory load8_u out of bounds"
        | none => .trap "memory load8_u address overflow"
      | _ => .trap "stack/type error (i32.load8_u)"
  | .i32Load16S _ offset =>
    some <| match st.stack with
      | .i32 base :: rest =>
        match effectiveAddr base offset with
        | some ea => match st.mem.load16U ea with
          | some v => .ok .normal { st with stack := .i32 (signExtend16 v) :: rest }
          | none => .trap "memory load16_s out of bounds"
        | none => .trap "memory load16_s address overflow"
      | _ => .trap "stack/type error (i32.load16_s)"
  | .i32Load16U _ offset =>
    some <| match st.stack with
      | .i32 base :: rest =>
        match effectiveAddr base offset with
        | some ea => match st.mem.load16U ea with
          | some v => .ok .normal { st with stack := .i32 v :: rest }
          | none => .trap "memory load16_u out of bounds"
        | none => .trap "memory load16_u address overflow"
      | _ => .trap "stack/type error (i32.load16_u)"
  | .i32Store _ offset =>
    some <| match st.stack with
      | .i32 val :: .i32 base :: rest =>
        match effectiveAddr base offset with
        | some ea => match st.mem.store32 ea val with
          | some mem' => .ok .normal { st with mem := mem', stack := rest }
          | none => .trap "memory store out of bounds"
        | none => .trap "memory store address overflow"
      | _ => .trap "stack/type error (i32.store)"
  | .i64Store _ offset =>
    some <| match st.stack with
      | .i64 val :: .i32 base :: rest =>
        match effectiveAddr base offset with
        | some ea => match st.mem.store64 ea val with
          | some mem' => .ok .normal { st with mem := mem', stack := rest }
          | none => .trap "memory store64 out of bounds"
        | none => .trap "memory store64 address overflow"
      | _ => .trap "stack/type error (i64.store)"
  | .i32Store8 _ offset =>
    some <| match st.stack with
      | .i32 val :: .i32 base :: rest =>
        match effectiveAddr base offset with
        | some ea => match st.mem.store8 ea val with
          | some mem' => .ok .normal { st with mem := mem', stack := rest }
          | none => .trap "memory store8 out of bounds"
        | none => .trap "memory store8 address overflow"
      | _ => .trap "stack/type error (i32.store8)"
  | .i32Store16 _ offset =>
    some <| match st.stack with
      | .i32 val :: .i32 base :: rest =>
        match effectiveAddr base offset with
        | some ea => match st.mem.store16 ea val with
          | some mem' => .ok .normal { st with mem := mem', stack := rest }
          | none => .trap "memory store16 out of bounds"
        | none => .trap "memory store16 address overflow"
      | _ => .trap "stack/type error (i32.store16)"
  | .memoryCopy =>
    some <| match st.stack with
      | .i32 len :: .i32 src :: .i32 dst :: rest =>
        match st.mem.copyBytes dst src len with
        | some mem' => .ok .normal { st with mem := mem', stack := rest }
        | none => .trap "memory.copy out of bounds"
      | _ => .trap "stack/type error (memory.copy)"
  | .memoryFill =>
    some <| match st.stack with
      | .i32 len :: .i32 val :: .i32 dst :: rest =>
        match st.mem.fillBytes dst val len with
        | some mem' => .ok .normal { st with mem := mem', stack := rest }
        | none => .trap "memory.fill out of bounds"
      | _ => .trap "stack/type error (memory.fill)"
  | .i32Eqz =>
    some <| match st.stack with
      | .i32 a :: rest => .ok .normal { st with stack := .i32 (boolToU32 (a == 0)) :: rest }
      | _ => .trap "stack/type error (i32.eqz)"
  | .i32Eq =>
    some <| match st.stack with
      | .i32 b :: .i32 a :: rest => .ok .normal { st with stack := .i32 (boolToU32 (a == b)) :: rest }
      | _ => .trap "stack/type error (i32.eq)"
  | .i32Ne =>
    some <| match st.stack with
      | .i32 b :: .i32 a :: rest => .ok .normal { st with stack := .i32 (boolToU32 (a != b)) :: rest }
      | _ => .trap "stack/type error (i32.ne)"
  | .i32LtS =>
    some <| match st.stack with
      | .i32 b :: .i32 a :: rest => .ok .normal { st with stack := .i32 (boolToU32 (decide (toInt32 a < toInt32 b))) :: rest }
      | _ => .trap "stack/type error (i32.lt_s)"
  | .i32LtU =>
    some <| match st.stack with
      | .i32 b :: .i32 a :: rest => .ok .normal { st with stack := .i32 (boolToU32 (a < b)) :: rest }
      | _ => .trap "stack/type error (i32.lt_u)"
  | .i32GtS =>
    some <| match st.stack with
      | .i32 b :: .i32 a :: rest => .ok .normal { st with stack := .i32 (boolToU32 (decide (toInt32 b < toInt32 a))) :: rest }
      | _ => .trap "stack/type error (i32.gt_s)"
  | .i32GtU =>
    some <| match st.stack with
      | .i32 b :: .i32 a :: rest => .ok .normal { st with stack := .i32 (boolToU32 (b < a)) :: rest }
      | _ => .trap "stack/type error (i32.gt_u)"
  | .i32LeS =>
    some <| match st.stack with
      | .i32 b :: .i32 a :: rest => .ok .normal { st with stack := .i32 (boolToU32 (decide (toInt32 a ≤ toInt32 b))) :: rest }
      | _ => .trap "stack/type error (i32.le_s)"
  | .i32LeU =>
    some <| match st.stack with
      | .i32 b :: .i32 a :: rest => .ok .normal { st with stack := .i32 (boolToU32 (a ≤ b)) :: rest }
      | _ => .trap "stack/type error (i32.le_u)"
  | .i32GeS =>
    some <| match st.stack with
      | .i32 b :: .i32 a :: rest => .ok .normal { st with stack := .i32 (boolToU32 (decide (toInt32 b ≤ toInt32 a))) :: rest }
      | _ => .trap "stack/type error (i32.ge_s)"
  | .i32GeU =>
    some <| match st.stack with
      | .i32 b :: .i32 a :: rest => .ok .normal { st with stack := .i32 (boolToU32 (b ≤ a)) :: rest }
      | _ => .trap "stack/type error (i32.ge_u)"
  | .i64Eqz =>
    some <| match st.stack with
      | .i64 a :: rest => .ok .normal { st with stack := .i32 (boolToU32 (a == 0)) :: rest }
      | _ => .trap "stack/type error (i64.eqz)"
  | .i64Eq =>
    some <| match st.stack with
      | .i64 b :: .i64 a :: rest => .ok .normal { st with stack := .i32 (boolToU32 (a == b)) :: rest }
      | _ => .trap "stack/type error (i64.eq)"
  | .i64Ne =>
    some <| match st.stack with
      | .i64 b :: .i64 a :: rest => .ok .normal { st with stack := .i32 (boolToU32 (a != b)) :: rest }
      | _ => .trap "stack/type error (i64.ne)"
  | .i64LtS =>
    some <| match st.stack with
      | .i64 b :: .i64 a :: rest => .ok .normal { st with stack := .i32 (boolToU32 (decide (toInt64 a < toInt64 b))) :: rest }
      | _ => .trap "stack/type error (i64.lt_s)"
  | .i64LtU =>
    some <| match st.stack with
      | .i64 b :: .i64 a :: rest => .ok .normal { st with stack := .i32 (boolToU32 (a < b)) :: rest }
      | _ => .trap "stack/type error (i64.lt_u)"
  | .i64GtS =>
    some <| match st.stack with
      | .i64 b :: .i64 a :: rest => .ok .normal { st with stack := .i32 (boolToU32 (decide (toInt64 b < toInt64 a))) :: rest }
      | _ => .trap "stack/type error (i64.gt_s)"
  | .i64GtU =>
    some <| match st.stack with
      | .i64 b :: .i64 a :: rest => .ok .normal { st with stack := .i32 (boolToU32 (b < a)) :: rest }
      | _ => .trap "stack/type error (i64.gt_u)"
  | .i64LeS =>
    some <| match st.stack with
      | .i64 b :: .i64 a :: rest => .ok .normal { st with stack := .i32 (boolToU32 (decide (toInt64 a ≤ toInt64 b))) :: rest }
      | _ => .trap "stack/type error (i64.le_s)"
  | .i64LeU =>
    some <| match st.stack with
      | .i64 b :: .i64 a :: rest => .ok .normal { st with stack := .i32 (boolToU32 (a ≤ b)) :: rest }
      | _ => .trap "stack/type error (i64.le_u)"
  | .i64GeS =>
    some <| match st.stack with
      | .i64 b :: .i64 a :: rest => .ok .normal { st with stack := .i32 (boolToU32 (decide (toInt64 b ≤ toInt64 a))) :: rest }
      | _ => .trap "stack/type error (i64.ge_s)"
  | .i64GeU =>
    some <| match st.stack with
      | .i64 b :: .i64 a :: rest => .ok .normal { st with stack := .i32 (boolToU32 (b ≤ a)) :: rest }
      | _ => .trap "stack/type error (i64.ge_u)"
  | .i32Clz =>
    some <| match st.stack with
      | .i32 a :: rest => .ok .normal { st with stack := .i32 (clz32 a) :: rest }
      | _ => .trap "stack/type error (i32.clz)"
  | .i32Ctz =>
    some <| match st.stack with
      | .i32 a :: rest => .ok .normal { st with stack := .i32 (ctz32 a) :: rest }
      | _ => .trap "stack/type error (i32.ctz)"
  | .i32Add =>
    some <| match st.stack with
      | .i32 b :: .i32 a :: rest => .ok .normal { st with stack := .i32 (a + b) :: rest }
      | _ => .trap "stack/type error (i32.add)"
  | .i32Sub =>
    some <| match st.stack with
      | .i32 b :: .i32 a :: rest => .ok .normal { st with stack := .i32 (a - b) :: rest }
      | _ => .trap "stack/type error (i32.sub)"
  | .i32Mul =>
    some <| match st.stack with
      | .i32 b :: .i32 a :: rest => .ok .normal { st with stack := .i32 (a * b) :: rest }
      | _ => .trap "stack/type error (i32.mul)"
  | .i32DivS =>
    some <| match st.stack with
      | .i32 b :: .i32 a :: rest =>
        if b == 0 then .trap "integer divide by zero"
        else if a == 0x80000000 && b == 0xffffffff then .trap "integer overflow"
        else .ok .normal { st with stack := .i32 (ofInt32 (Int.tdiv (toInt32 a) (toInt32 b))) :: rest }
      | _ => .trap "stack/type error (i32.div_s)"
  | .i32DivU =>
    some <| match st.stack with
      | .i32 b :: .i32 a :: rest =>
        if b == 0 then .trap "integer divide by zero"
        else .ok .normal { st with stack := .i32 (a / b) :: rest }
      | _ => .trap "stack/type error (i32.div_u)"
  | .i32RemS =>
    some <| match st.stack with
      | .i32 b :: .i32 a :: rest =>
        if b == 0 then .trap "integer divide by zero"
        else if a == 0x80000000 && b == 0xffffffff then .ok .normal { st with stack := .i32 0 :: rest }
        else .ok .normal { st with stack := .i32 (ofInt32 (Int.tmod (toInt32 a) (toInt32 b))) :: rest }
      | _ => .trap "stack/type error (i32.rem_s)"
  | .i32RemU =>
    some <| match st.stack with
      | .i32 b :: .i32 a :: rest =>
        if b == 0 then .trap "integer divide by zero"
        else .ok .normal { st with stack := .i32 (a % b) :: rest }
      | _ => .trap "stack/type error (i32.rem_u)"
  | .i32And =>
    some <| match st.stack with
      | .i32 b :: .i32 a :: rest => .ok .normal { st with stack := .i32 (a &&& b) :: rest }
      | _ => .trap "stack/type error (i32.and)"
  | .i32Or =>
    some <| match st.stack with
      | .i32 b :: .i32 a :: rest => .ok .normal { st with stack := .i32 (a ||| b) :: rest }
      | _ => .trap "stack/type error (i32.or)"
  | .i32Xor =>
    some <| match st.stack with
      | .i32 b :: .i32 a :: rest => .ok .normal { st with stack := .i32 (a ^^^ b) :: rest }
      | _ => .trap "stack/type error (i32.xor)"
  | .i32Shl =>
    some <| match st.stack with
      | .i32 b :: .i32 a :: rest => .ok .normal { st with stack := .i32 (a <<< (b &&& 31)) :: rest }
      | _ => .trap "stack/type error (i32.shl)"
  | .i32ShrS =>
    some <| match st.stack with
      | .i32 b :: .i32 a :: rest =>
        let res := UInt32.ofBitVec (BitVec.sshiftRight a.toBitVec (b &&& 31).toNat)
        .ok .normal { st with stack := .i32 res :: rest }
      | _ => .trap "stack/type error (i32.shr_s)"
  | .i32ShrU =>
    some <| match st.stack with
      | .i32 b :: .i32 a :: rest => .ok .normal { st with stack := .i32 (a >>> (b &&& 31)) :: rest }
      | _ => .trap "stack/type error (i32.shr_u)"
  | .i32Rotl =>
    some <| match st.stack with
      | .i32 b :: .i32 a :: rest =>
        let k := b &&& 31
        .ok .normal { st with stack := .i32 (if k == 0 then a else (a <<< k) ||| (a >>> (32 - k))) :: rest }
      | _ => .trap "stack/type error (i32.rotl)"
  | .i32Rotr =>
    some <| match st.stack with
      | .i32 b :: .i32 a :: rest =>
        let k := b &&& 31
        .ok .normal { st with stack := .i32 (if k == 0 then a else (a >>> k) ||| (a <<< (32 - k))) :: rest }
      | _ => .trap "stack/type error (i32.rotr)"
  | .i64Add =>
    some <| match st.stack with
      | .i64 b :: .i64 a :: rest => .ok .normal { st with stack := .i64 (a + b) :: rest }
      | _ => .trap "stack/type error (i64.add)"
  | .i64Sub =>
    some <| match st.stack with
      | .i64 b :: .i64 a :: rest => .ok .normal { st with stack := .i64 (a - b) :: rest }
      | _ => .trap "stack/type error (i64.sub)"
  | .i64Mul =>
    some <| match st.stack with
      | .i64 b :: .i64 a :: rest => .ok .normal { st with stack := .i64 (a * b) :: rest }
      | _ => .trap "stack/type error (i64.mul)"
  | .i64DivS =>
    some <| match st.stack with
      | .i64 b :: .i64 a :: rest =>
        if b == 0 then .trap "integer divide by zero"
        else if a == 0x8000000000000000 && b == 0xffffffffffffffff then .trap "integer overflow"
        else .ok .normal { st with stack := .i64 (ofInt64 (Int.tdiv (toInt64 a) (toInt64 b))) :: rest }
      | _ => .trap "stack/type error (i64.div_s)"
  | .i64DivU =>
    some <| match st.stack with
      | .i64 b :: .i64 a :: rest =>
        if b == 0 then .trap "integer divide by zero"
        else .ok .normal { st with stack := .i64 (a / b) :: rest }
      | _ => .trap "stack/type error (i64.div_u)"
  | .i64RemS =>
    some <| match st.stack with
      | .i64 b :: .i64 a :: rest =>
        if b == 0 then .trap "integer divide by zero"
        else if a == 0x8000000000000000 && b == 0xffffffffffffffff then .ok .normal { st with stack := .i64 0 :: rest }
        else .ok .normal { st with stack := .i64 (ofInt64 (Int.tmod (toInt64 a) (toInt64 b))) :: rest }
      | _ => .trap "stack/type error (i64.rem_s)"
  | .i64RemU =>
    some <| match st.stack with
      | .i64 b :: .i64 a :: rest =>
        if b == 0 then .trap "integer divide by zero"
        else .ok .normal { st with stack := .i64 (a % b) :: rest }
      | _ => .trap "stack/type error (i64.rem_u)"
  | .i64And =>
    some <| match st.stack with
      | .i64 b :: .i64 a :: rest => .ok .normal { st with stack := .i64 (a &&& b) :: rest }
      | _ => .trap "stack/type error (i64.and)"
  | .i64Or =>
    some <| match st.stack with
      | .i64 b :: .i64 a :: rest => .ok .normal { st with stack := .i64 (a ||| b) :: rest }
      | _ => .trap "stack/type error (i64.or)"
  | .i64Xor =>
    some <| match st.stack with
      | .i64 b :: .i64 a :: rest => .ok .normal { st with stack := .i64 (a ^^^ b) :: rest }
      | _ => .trap "stack/type error (i64.xor)"
  | .i64Shl =>
    some <| match st.stack with
      | .i64 b :: .i64 a :: rest => .ok .normal { st with stack := .i64 (a <<< (b &&& 63)) :: rest }
      | _ => .trap "stack/type error (i64.shl)"
  | .i64ShrS =>
    some <| match st.stack with
      | .i64 b :: .i64 a :: rest =>
        let res := UInt64.ofBitVec (BitVec.sshiftRight a.toBitVec (b &&& 63).toNat)
        .ok .normal { st with stack := .i64 res :: rest }
      | _ => .trap "stack/type error (i64.shr_s)"
  | .i64ShrU =>
    some <| match st.stack with
      | .i64 b :: .i64 a :: rest => .ok .normal { st with stack := .i64 (a >>> (b &&& 63)) :: rest }
      | _ => .trap "stack/type error (i64.shr_u)"
  | .i32WrapI64 =>
    some <| match st.stack with
      | .i64 a :: rest => .ok .normal { st with stack := .i32 a.toUInt32 :: rest }
      | _ => .trap "stack/type error (i32.wrap_i64)"
  | .i64ExtendI32S =>
    some <| match st.stack with
      | .i32 a :: rest => .ok .normal { st with stack := .i64 (ofInt64 (toInt32 a)) :: rest }
      | _ => .trap "stack/type error (i64.extend_i32_s)"
  | .i64ExtendI32U =>
    some <| match st.stack with
      | .i32 a :: rest => .ok .normal { st with stack := .i64 a.toUInt64 :: rest }
      | _ => .trap "stack/type error (i64.extend_i32_u)"
  | _ => none

end Wasm
