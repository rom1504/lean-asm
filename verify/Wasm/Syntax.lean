/-!
  `Wasm.Syntax` — Minimal Wasm32 instruction AST for the `lean-asm` kernel subset.
-/

namespace Wasm

/-- Wasm32 structured block result type. -/
inductive BlockType where
  | empty
  | i32
  deriving Repr, DecidableEq

/-- Wasm32 instruction subset used by `lean-asm` kernel functions. -/
inductive Instr where
  | nop
  | unreachable
  | drop
  | select
  | ret
  | br (depth : Nat)
  | brIf (depth : Nat)
  | call (funcIdx : Nat)
  | callIndirect (typeIdx : Nat) (tableIdx : Nat)
  | localGet (idx : Nat)
  | localSet (idx : Nat)
  | localTee (idx : Nat)
  | globalGet (idx : Nat)
  | globalSet (idx : Nat)
  | i32Load (align : Nat) (offset : UInt32)
  | i64Load (align : Nat) (offset : UInt32)
  | i32Load8U (align : Nat) (offset : UInt32)
  | i32Store (align : Nat) (offset : UInt32)
  | i64Store (align : Nat) (offset : UInt32)
  | i32Store8 (align : Nat) (offset : UInt32)
  | memoryCopy
  | memoryFill
  | i32Const (val : UInt32)
  | i64Const (val : UInt64)
  | i32Eqz
  | i32Eq
  | i32Ne
  | i32LtS
  | i32LtU
  | i32GtS
  | i32GtU
  | i32LeS
  | i32LeU
  | i32GeS
  | i32GeU
  | i64Eq
  | i64Ne
  | i32Add
  | i32Sub
  | i32Mul
  | i32And
  | i32Or
  | i32Xor
  | i32Shl
  | i32ShrS
  | i32ShrU
  | i64Or
  | i64Shl
  | i64ExtendI32U
  | block (bt : BlockType) (body : List Instr)
  | loop (bt : BlockType) (body : List Instr)
  | ifElse (bt : BlockType) (thenBody : List Instr) (elseBody : List Instr)
  deriving Repr

/-- Decoded Wasm32 function body: local i32 count + structured instruction list. -/
structure FuncBody where
  numLocals : Nat
  instrs    : List Instr
  deriving Repr

end Wasm
