import Wasm.Syntax

/-!
  `Wasm.Decode` — Pure-Lean Wasm32 binary function-body decoder.

  Decodes raw Wasm32 bytecode bytes (LEB128 immediates, local declarations,
  and structured control/i32 opcodes) directly into `Wasm.FuncBody`.
  100% total (fuel-indexed, no `partial`, no `unsafe`) and kernel-reducible.
-/

namespace Wasm.Decode

/-- Unsigned LEB128 decoder for indices and counts. -/
def decodeULEB (bs : List UInt8) (acc : Nat := 0) (shift : Nat := 0) :
    Nat → Option (Nat × List UInt8)
  | 0 => none
  | fuel + 1 =>
    match bs with
    | [] => none
    | b :: rest =>
      let low : Nat := (b &&& 0x7f).toNat
      let acc' := acc + (low <<< shift)
      if (b &&& 0x80) == 0 then
        some (acc', rest)
      else
        decodeULEB rest acc' (shift + 7) fuel

/-- Signed 32-bit LEB128 decoder returning the two's-complement `UInt32` bit pattern. -/
def decodeSLEB32 (bs : List UInt8) (acc : UInt32 := 0) (shift : Nat := 0) :
    Nat → Option (UInt32 × List UInt8)
  | 0 => none
  | fuel + 1 =>
    match bs with
    | [] => none
    | b :: rest =>
      let low : UInt32 := (b &&& 0x7f).toUInt32
      let acc' : UInt32 := acc ||| (low <<< shift.toUInt32)
      let nextShift := shift + 7
      if (b &&& 0x80) == 0 then
        if nextShift < 32 && (b &&& 0x40) != 0 then
          let signMask : UInt32 := (0xffffffff : UInt32) <<< nextShift.toUInt32
          some (acc' ||| signMask, rest)
        else
          some (acc', rest)
      else
        decodeSLEB32 rest acc' nextShift fuel

/-- Signed 64-bit LEB128 decoder returning the two's-complement `UInt64` bit pattern. -/
def decodeSLEB64 (bs : List UInt8) (acc : UInt64 := 0) (shift : Nat := 0) :
    Nat → Option (UInt64 × List UInt8)
  | 0 => none
  | fuel + 1 =>
    match bs with
    | [] => none
    | b :: rest =>
      let low : UInt64 := (b &&& 0x7f).toUInt64
      let acc' : UInt64 := acc ||| (low <<< shift.toUInt64)
      let nextShift := shift + 7
      if (b &&& 0x80) == 0 then
        if nextShift < 64 && (b &&& 0x40) != 0 then
          let signMask : UInt64 := (0xffffffffffffffff : UInt64) <<< nextShift.toUInt64
          some (acc' ||| signMask, rest)
        else
          some (acc', rest)
      else
        decodeSLEB64 rest acc' nextShift fuel

/-- Decode a Wasm blocktype byte (`0x40` = empty, `0x7f` = i32). -/
def decodeBlockType : List UInt8 → Option (BlockType × List UInt8)
  | 0x40 :: rest => some (.empty, rest)
  | 0x7f :: rest => some (.i32, rest)
  | _ => none

/-- Decode `numGroups` local declaration groups (all `i32` = `0x7f`). -/
def decodeLocalGroups (bs : List UInt8) (acc : Nat) :
    Nat → Option (Nat × List UInt8)
  | 0 => some (acc, bs)
  | n + 1 =>
    match decodeULEB bs 0 0 10 with
    | some (cnt, 0x7f :: rest) => decodeLocalGroups rest (acc + cnt) n
    | _ => none

/-- Decode the local declaration vector at the start of a Wasm function body. -/
def decodeLocals (bs : List UInt8) : Option (Nat × List UInt8) :=
  match decodeULEB bs 0 0 10 with
  | some (numGroups, rest) => decodeLocalGroups rest 0 numGroups
  | none => none

/-- Decode a memarg (`align : u32`, `offset : u32`). -/
def decodeMemArg (bs : List UInt8) : Option (Nat × UInt32 × List UInt8) :=
  match decodeULEB bs 0 0 10 with
  | some (align, rest1) =>
    match decodeULEB rest1 0 0 10 with
    | some (off, rest2) => some (align, off.toUInt32, rest2)
    | none => none
  | none => none

/--
  Decode a sequence of Wasm32 instructions until encountering `0x0b` (`end`)
  or `0x05` (`else`). Returns `(instrs, terminatorByte, remainingBytes)`.
-/
def decodeInstrs (bs : List UInt8) : Nat → Option (List Instr × UInt8 × List UInt8)
  | 0 => none
  | fuel + 1 =>
    match bs with
    | [] => none
    | op :: rest =>
      if op == 0x0b || op == 0x05 then
        some ([], op, rest)
      else
        let decodeOne : Option (Instr × List UInt8) :=
          if op == 0x00 then some (.unreachable, rest)
          else if op == 0x01 then some (.nop, rest)
          else if op == 0x02 then
            match decodeBlockType rest with
            | some (bt, r1) =>
              match decodeInstrs r1 fuel with
              | some (body, 0x0b, r2) => some (.block bt body, r2)
              | _ => none
            | none => none
          else if op == 0x03 then
            match decodeBlockType rest with
            | some (bt, r1) =>
              match decodeInstrs r1 fuel with
              | some (body, 0x0b, r2) => some (.loop bt body, r2)
              | _ => none
            | none => none
          else if op == 0x04 then
            match decodeBlockType rest with
            | some (bt, r1) =>
              match decodeInstrs r1 fuel with
              | some (thenBody, 0x0b, r2) =>
                some (.ifElse bt thenBody [], r2)
              | some (thenBody, 0x05, r2) =>
                match decodeInstrs r2 fuel with
                | some (elseBody, 0x0b, r3) =>
                  some (.ifElse bt thenBody elseBody, r3)
                | _ => none
              | _ => none
            | none => none
          else if op == 0x0c then
            match decodeULEB rest 0 0 10 with
            | some (d, r1) => some (.br d, r1)
            | none => none
          else if op == 0x0d then
            match decodeULEB rest 0 0 10 with
            | some (d, r1) => some (.brIf d, r1)
            | none => none
          else if op == 0x0f then some (.ret, rest)
          else if op == 0x10 then
            match decodeULEB rest 0 0 10 with
            | some (fidx, r1) => some (.call fidx, r1)
            | none => none
          else if op == 0x11 then
            match decodeULEB rest 0 0 10 with
            | some (typeIdx, r1) =>
              match decodeULEB r1 0 0 10 with
              | some (tableIdx, r2) => some (.callIndirect typeIdx tableIdx, r2)
              | none => none
            | none => none
          else if op == 0x1a then some (.drop, rest)
          else if op == 0x1b then some (.select, rest)
          else if op == 0x20 then
            match decodeULEB rest 0 0 10 with
            | some (idx, r1) => some (.localGet idx, r1)
            | none => none
          else if op == 0x21 then
            match decodeULEB rest 0 0 10 with
            | some (idx, r1) => some (.localSet idx, r1)
            | none => none
          else if op == 0x22 then
            match decodeULEB rest 0 0 10 with
            | some (idx, r1) => some (.localTee idx, r1)
            | none => none
          else if op == 0x23 then
            match decodeULEB rest 0 0 10 with
            | some (idx, r1) => some (.globalGet idx, r1)
            | none => none
          else if op == 0x24 then
            match decodeULEB rest 0 0 10 with
            | some (idx, r1) => some (.globalSet idx, r1)
            | none => none
          else if op == 0x28 then
            match decodeMemArg rest with
            | some (al, off, r1) => some (.i32Load al off, r1)
            | none => none
          else if op == 0x29 then
            match decodeMemArg rest with
            | some (al, off, r1) => some (.i64Load al off, r1)
            | none => none
          else if op == 0x2d then
            match decodeMemArg rest with
            | some (al, off, r1) => some (.i32Load8U al off, r1)
            | none => none
          else if op == 0x36 then
            match decodeMemArg rest with
            | some (al, off, r1) => some (.i32Store al off, r1)
            | none => none
          else if op == 0x37 then
            match decodeMemArg rest with
            | some (al, off, r1) => some (.i64Store al off, r1)
            | none => none
          else if op == 0x3a then
            match decodeMemArg rest with
            | some (al, off, r1) => some (.i32Store8 al off, r1)
            | none => none
          else if op == 0x41 then
            match decodeSLEB32 rest 0 0 10 with
            | some (v, r1) => some (.i32Const v, r1)
            | none => none
          else if op == 0x42 then
            match decodeSLEB64 rest 0 0 12 with
            | some (v, r1) => some (.i64Const v, r1)
            | none => none
          else if op == 0x45 then some (.i32Eqz, rest)
          else if op == 0x46 then some (.i32Eq, rest)
          else if op == 0x47 then some (.i32Ne, rest)
          else if op == 0x48 then some (.i32LtS, rest)
          else if op == 0x49 then some (.i32LtU, rest)
          else if op == 0x4a then some (.i32GtS, rest)
          else if op == 0x4b then some (.i32GtU, rest)
          else if op == 0x4c then some (.i32LeS, rest)
          else if op == 0x4d then some (.i32LeU, rest)
          else if op == 0x4e then some (.i32GeS, rest)
          else if op == 0x4f then some (.i32GeU, rest)
          else if op == 0x51 then some (.i64Eq, rest)
          else if op == 0x52 then some (.i64Ne, rest)
          else if op == 0x6a then some (.i32Add, rest)
          else if op == 0x6b then some (.i32Sub, rest)
          else if op == 0x6c then some (.i32Mul, rest)
          else if op == 0x71 then some (.i32And, rest)
          else if op == 0x72 then some (.i32Or, rest)
          else if op == 0x73 then some (.i32Xor, rest)
          else if op == 0x74 then some (.i32Shl, rest)
          else if op == 0x75 then some (.i32ShrS, rest)
          else if op == 0x76 then some (.i32ShrU, rest)
          else if op == 0x84 then some (.i64Or, rest)
          else if op == 0x86 then some (.i64Shl, rest)
          else if op == 0xad then some (.i64ExtendI32U, rest)
          else if op == 0xfc then
            match rest with
            | 0x0a :: 0x00 :: 0x00 :: r1 => some (.memoryCopy, r1)
            | 0x0b :: 0x00 :: r1 => some (.memoryFill, r1)
            | _ => none
          else none
        match decodeOne with
        | none => none
        | some (instr, rNext) =>
          match decodeInstrs rNext fuel with
          | some (more, term, rEnd) => some (instr :: more, term, rEnd)
          | none => none

/-- Decode a complete Wasm32 function body (locals + instructions + trailing `0x0b`). -/
def decodeBody (bs : List UInt8) : Option FuncBody :=
  match decodeLocals bs with
  | some (numLocals, exprBytes) =>
    match decodeInstrs exprBytes (exprBytes.length + 1) with
    | some (instrs, 0x0b, []) => some { numLocals := numLocals, instrs := instrs }
    | _ => none
  | none => none

end Wasm.Decode
