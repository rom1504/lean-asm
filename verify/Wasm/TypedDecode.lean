import Wasm.Syntax
import Wasm.Decode

/-!
  `Wasm.TypedDecode` — Typed Wasm32 AST (`TInstr`, `TBlockType`, `ValType`) and
  binary function-body decoder extending `Wasm.Decode`.

  Supports `i32` and `i64` locals/block types, `br_table`, full `i32`/`i64`
  arithmetic, bitwise, shift, comparison, conversion, and memory instructions,
  while reusing `Wasm.Decode.decodeAtom` directly for all core kernel opcodes.
-/

namespace Wasm

/-- Wasm32 integer value type (`i32` or `i64`). -/
inductive ValType where
  | i32
  | i64
  deriving Repr, DecidableEq

/-- Typed Wasm32 structured block result type (`empty`, `i32`, or `i64`). -/
inductive TBlockType where
  | empty
  | i32
  | i64
  deriving Repr, DecidableEq

/-- Result arity of a `TBlockType` (`0` for `empty`, `1` for `i32`/`i64`). -/
def TBlockType.arity : TBlockType → Nat
  | .empty => 0
  | .i32   => 1
  | .i64   => 1

/-- Lift `Wasm.BlockType` into `TBlockType`. -/
def liftBlockType : BlockType → TBlockType
  | .empty => .empty
  | .i32   => .i32

/-- Full typed Wasm32 instruction AST (superset of `Wasm.Instr`). -/
inductive TInstr where
  | nop
  | unreachable
  | drop
  | select
  | ret
  | br (depth : Nat)
  | brIf (depth : Nat)
  | brTable (targets : List Nat) (defaultTarget : Nat)
  | call (funcIdx : Nat)
  | callIndirect (typeIdx : Nat) (tableIdx : Nat)
  | localGet (idx : Nat)
  | localSet (idx : Nat)
  | localTee (idx : Nat)
  | globalGet (idx : Nat)
  | globalSet (idx : Nat)
  | i32Load (align : Nat) (offset : UInt32)
  | i64Load (align : Nat) (offset : UInt32)
  | i32Load8S (align : Nat) (offset : UInt32)
  | i32Load8U (align : Nat) (offset : UInt32)
  | i32Load16S (align : Nat) (offset : UInt32)
  | i32Load16U (align : Nat) (offset : UInt32)
  | i32Store (align : Nat) (offset : UInt32)
  | i64Store (align : Nat) (offset : UInt32)
  | i32Store8 (align : Nat) (offset : UInt32)
  | i32Store16 (align : Nat) (offset : UInt32)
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
  | i64Eqz
  | i64Eq
  | i64Ne
  | i64LtS
  | i64LtU
  | i64GtS
  | i64GtU
  | i64LeS
  | i64LeU
  | i64GeS
  | i64GeU
  | i32Clz
  | i32Ctz
  | i32Add
  | i32Sub
  | i32Mul
  | i32DivS
  | i32DivU
  | i32RemS
  | i32RemU
  | i32And
  | i32Or
  | i32Xor
  | i32Shl
  | i32ShrS
  | i32ShrU
  | i32Rotl
  | i32Rotr
  | i64Add
  | i64Sub
  | i64Mul
  | i64DivS
  | i64DivU
  | i64RemS
  | i64RemU
  | i64And
  | i64Or
  | i64Xor
  | i64Shl
  | i64ShrS
  | i64ShrU
  | i32WrapI64
  | i64ExtendI32S
  | i64ExtendI32U
  | block (bt : TBlockType) (body : List TInstr)
  | loop (bt : TBlockType) (body : List TInstr)
  | ifElse (bt : TBlockType) (thenBody : List TInstr) (elseBody : List TInstr)
  deriving Repr

/-- Decoded typed Wasm32 function body: declared non-param local types + instructions. -/
structure TFuncBody where
  localTypes : List ValType
  instrs     : List TInstr
  deriving Repr

/-- Structural embedding of `Wasm.Instr` into `TInstr`. -/
def liftInstr : Instr → TInstr
  | .nop => .nop
  | .unreachable => .unreachable
  | .drop => .drop
  | .select => .select
  | .ret => .ret
  | .br d => .br d
  | .brIf d => .brIf d
  | .call f => .call f
  | .callIndirect ty tbl => .callIndirect ty tbl
  | .localGet i => .localGet i
  | .localSet i => .localSet i
  | .localTee i => .localTee i
  | .globalGet i => .globalGet i
  | .globalSet i => .globalSet i
  | .i32Load al off => .i32Load al off
  | .i64Load al off => .i64Load al off
  | .i32Load8U al off => .i32Load8U al off
  | .i32Store al off => .i32Store al off
  | .i64Store al off => .i64Store al off
  | .i32Store8 al off => .i32Store8 al off
  | .memoryCopy => .memoryCopy
  | .memoryFill => .memoryFill
  | .i32Const v => .i32Const v
  | .i64Const v => .i64Const v
  | .i32Eqz => .i32Eqz
  | .i32Eq => .i32Eq
  | .i32Ne => .i32Ne
  | .i32LtS => .i32LtS
  | .i32LtU => .i32LtU
  | .i32GtS => .i32GtS
  | .i32GtU => .i32GtU
  | .i32LeS => .i32LeS
  | .i32LeU => .i32LeU
  | .i32GeS => .i32GeS
  | .i32GeU => .i32GeU
  | .i64Eq => .i64Eq
  | .i64Ne => .i64Ne
  | .i32Add => .i32Add
  | .i32Sub => .i32Sub
  | .i32Mul => .i32Mul
  | .i32And => .i32And
  | .i32Or => .i32Or
  | .i32Xor => .i32Xor
  | .i32Shl => .i32Shl
  | .i32ShrS => .i32ShrS
  | .i32ShrU => .i32ShrU
  | .i64Or => .i64Or
  | .i64Shl => .i64Shl
  | .i64ExtendI32U => .i64ExtendI32U
  | .block bt body => .block (liftBlockType bt) (body.map liftInstr)
  | .loop bt body => .loop (liftBlockType bt) (body.map liftInstr)
  | .ifElse bt tb eb => .ifElse (liftBlockType bt) (tb.map liftInstr) (eb.map liftInstr)

/-- Lift a `Wasm.FuncBody` (all `i32` locals) into `TFuncBody`. -/
def liftBody (b : FuncBody) : TFuncBody :=
  { localTypes := List.replicate b.numLocals .i32
    instrs     := b.instrs.map liftInstr }

namespace TypedDecode

open Wasm.Decode

/-- Decode a typed Wasm blocktype byte (`0x40` = empty, `0x7f` = i32, `0x7e` = i64). -/
def decodeTypedBlockType : List UInt8 → Option (TBlockType × List UInt8)
  | 0x40 :: rest => some (.empty, rest)
  | 0x7f :: rest => some (.i32, rest)
  | 0x7e :: rest => some (.i64, rest)
  | _ => none

/-- Decode `numGroups` local declaration groups (`0x7f` = `i32`, `0x7e` = `i64`). -/
def decodeTypedLocalGroups (bs : List UInt8) (acc : List ValType) :
    Nat → Option (List ValType × List UInt8)
  | 0 => some (acc, bs)
  | n + 1 =>
    match decodeULEB bs 0 0 10 with
    | some (cnt, 0x7f :: rest) =>
      decodeTypedLocalGroups rest (acc ++ List.replicate cnt .i32) n
    | some (cnt, 0x7e :: rest) =>
      decodeTypedLocalGroups rest (acc ++ List.replicate cnt .i64) n
    | _ => none

/-- Decode the local declaration vector at the start of a Wasm function body. -/
def decodeTypedLocals (bs : List UInt8) : Option (List ValType × List UInt8) :=
  match decodeULEB bs 0 0 10 with
  | some (numGroups, rest) => decodeTypedLocalGroups rest [] numGroups
  | none => none

/-- Decode `n` unsigned LEB128 label indices for `br_table`. -/
def decodeLabelVec (bs : List UInt8) : Nat → Option (List Nat × List UInt8)
  | 0 => some ([], bs)
  | n + 1 =>
    match decodeULEB bs 0 0 10 with
    | some (lbl, rest) =>
      match decodeLabelVec rest n with
      | some (lbls, rest') => some (lbl :: lbls, rest')
      | none => none
    | none => none

/-- Decode extended Wasm32 opcodes not in `Wasm.Decode.decodeAtom`. -/
def decodeExtraAtom (op : UInt8) (rest : List UInt8) : Option (TInstr × List UInt8) :=
  if op == 0x0e then
    match decodeULEB rest 0 0 10 with
    | some (cnt, r1) =>
      match decodeLabelVec r1 cnt with
      | some (targets, r2) =>
        match decodeULEB r2 0 0 10 with
        | some (dflt, r3) => some (.brTable targets dflt, r3)
        | none => none
      | none => none
    | none => none
  else if op == 0x2c then (decodeMemArg rest).map fun (al, off, r1) => (.i32Load8S al off, r1)
  else if op == 0x2e then (decodeMemArg rest).map fun (al, off, r1) => (.i32Load16S al off, r1)
  else if op == 0x2f then (decodeMemArg rest).map fun (al, off, r1) => (.i32Load16U al off, r1)
  else if op == 0x3b then (decodeMemArg rest).map fun (al, off, r1) => (.i32Store16 al off, r1)
  else if op == 0x50 then some (.i64Eqz, rest)
  else if op == 0x53 then some (.i64LtS, rest)
  else if op == 0x54 then some (.i64LtU, rest)
  else if op == 0x55 then some (.i64GtS, rest)
  else if op == 0x56 then some (.i64GtU, rest)
  else if op == 0x57 then some (.i64LeS, rest)
  else if op == 0x58 then some (.i64LeU, rest)
  else if op == 0x59 then some (.i64GeS, rest)
  else if op == 0x5a then some (.i64GeU, rest)
  else if op == 0x67 then some (.i32Clz, rest)
  else if op == 0x68 then some (.i32Ctz, rest)
  else if op == 0x6d then some (.i32DivS, rest)
  else if op == 0x6e then some (.i32DivU, rest)
  else if op == 0x6f then some (.i32RemS, rest)
  else if op == 0x70 then some (.i32RemU, rest)
  else if op == 0x77 then some (.i32Rotl, rest)
  else if op == 0x78 then some (.i32Rotr, rest)
  else if op == 0x7c then some (.i64Add, rest)
  else if op == 0x7d then some (.i64Sub, rest)
  else if op == 0x7e then some (.i64Mul, rest)
  else if op == 0x7f then some (.i64DivS, rest)
  else if op == 0x80 then some (.i64DivU, rest)
  else if op == 0x81 then some (.i64RemS, rest)
  else if op == 0x82 then some (.i64RemU, rest)
  else if op == 0x83 then some (.i64And, rest)
  else if op == 0x85 then some (.i64Xor, rest)
  else if op == 0x87 then some (.i64ShrS, rest)
  else if op == 0x88 then some (.i64ShrU, rest)
  else if op == 0xa7 then some (.i32WrapI64, rest)
  else if op == 0xac then some (.i64ExtendI32S, rest)
  else none

/-- Decode a single non-control-flow instruction, delegating core opcodes to `Wasm.Decode.decodeAtom`. -/
def decodeTypedAtom (op : UInt8) (rest : List UInt8) : Option (TInstr × List UInt8) :=
  match decodeAtom op rest with
  | some (instr, r) => some (liftInstr instr, r)
  | none => decodeExtraAtom op rest

/-- Decode a sequence of typed Wasm32 instructions until `0x0b` (`end`) or `0x05` (`else`). -/
def decodeTypedInstrs (bs : List UInt8) : Nat → Option (List TInstr × UInt8 × List UInt8)
  | 0 => none
  | fuel + 1 =>
    match bs with
    | [] => none
    | op :: rest =>
      if op == 0x0b || op == 0x05 then
        some ([], op, rest)
      else
        let decodeOne : Option (TInstr × List UInt8) :=
          if op == 0x02 then
            match decodeTypedBlockType rest with
            | some (bt, r1) => match decodeTypedInstrs r1 fuel with | some (body, 0x0b, r2) => some (.block bt body, r2) | _ => none
            | none => none
          else if op == 0x03 then
            match decodeTypedBlockType rest with
            | some (bt, r1) => match decodeTypedInstrs r1 fuel with | some (body, 0x0b, r2) => some (.loop bt body, r2) | _ => none
            | none => none
          else if op == 0x04 then
            match decodeTypedBlockType rest with
            | some (bt, r1) =>
              match decodeTypedInstrs r1 fuel with
              | some (tb, 0x0b, r2) => some (.ifElse bt tb [], r2)
              | some (tb, 0x05, r2) => match decodeTypedInstrs r2 fuel with | some (eb, 0x0b, r3) => some (.ifElse bt tb eb, r3) | _ => none
              | _ => none
            | none => none
          else decodeTypedAtom op rest
        match decodeOne with
        | none => none
        | some (instr, rNext) =>
          match decodeTypedInstrs rNext fuel with
          | some (more, term, rEnd) => some (instr :: more, term, rEnd)
          | none => none

/-- Decode a complete typed Wasm32 function body (locals + instructions + trailing `0x0b`). -/
def decodeTypedBody (bs : List UInt8) : Option TFuncBody :=
  match decodeTypedLocals bs with
  | some (localTypes, exprBytes) =>
    match decodeTypedInstrs exprBytes (exprBytes.length + 1) with
    | some (instrs, 0x0b, []) => some { localTypes := localTypes, instrs := instrs }
    | _ => none
  | none => none

-- =============================================================================
-- Decoder Refinement Lemmas (`Wasm.Decode` → `Wasm.TypedDecode`)
-- =============================================================================

private theorem replicate_append {α : Type} (a b : Nat) (x : α) :
    List.replicate a x ++ List.replicate b x = List.replicate (a + b) x := by
  induction a with
  | zero => simp [Nat.zero_add]
  | succ k ih =>
    rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, List.cons_append, ih]

theorem decodeBlockType_implies_typed {bs : List UInt8} {bt : BlockType} {rest : List UInt8}
    (h : decodeBlockType bs = some (bt, rest)) :
    decodeTypedBlockType bs = some (liftBlockType bt, rest) := by
  cases bs with
  | nil => simp [decodeBlockType] at h
  | cons b tl =>
    simp only [decodeBlockType] at h
    split at h <;> cases h <;> simp_all [decodeTypedBlockType, liftBlockType]

theorem decodeLocalGroups_implies_typed :
    ∀ (n : Nat) (bs : List UInt8) (acc : Nat) (total : Nat) (rest : List UInt8),
      decodeLocalGroups bs acc n = some (total, rest) →
      decodeTypedLocalGroups bs (List.replicate acc .i32) n =
        some (List.replicate total .i32, rest)
  | 0, bs, acc, total, rest, h => by
    simp only [decodeLocalGroups, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; rfl
  | n + 1, bs, acc, total, rest, h => by
    simp only [decodeLocalGroups] at h
    cases huleb : decodeULEB bs 0 0 10 with
    | none => simp [huleb] at h
    | some p =>
      rcases p with ⟨cnt, r1⟩
      simp only [huleb] at h
      cases r1 with
      | nil => simp at h
      | cons b r2 =>
        by_cases hb : b = 0x7f
        · subst hb
          have ih := decodeLocalGroups_implies_typed n r2 (acc + cnt) total rest h
          simp only [decodeTypedLocalGroups, huleb, replicate_append]
          exact ih
        · split at h
          · rename_i hEq; cases hEq; exact absurd rfl hb
          · cases h

theorem decodeLocals_implies_typed {bs : List UInt8} {numLocals : Nat} {rest : List UInt8}
    (h : decodeLocals bs = some (numLocals, rest)) :
    decodeTypedLocals bs = some (List.replicate numLocals .i32, rest) := by
  unfold decodeLocals at h; unfold decodeTypedLocals
  cases huleb : decodeULEB bs 0 0 10 with
  | none => simp [huleb] at h
  | some p =>
    rcases p with ⟨ng, r1⟩
    simp only [huleb] at h ⊢
    exact decodeLocalGroups_implies_typed ng r1 0 numLocals rest h

theorem decodeInstrs_implies_typed :
    ∀ (fuel : Nat) (bs : List UInt8) (instrs : List Instr) (term : UInt8) (rest : List UInt8),
      decodeInstrs bs fuel = some (instrs, term, rest) →
      decodeTypedInstrs bs fuel = some (instrs.map liftInstr, term, rest)
  | 0, _, _, _, _, h => by simp [decodeInstrs] at h
  | fuel + 1, [], _, _, _, h => by simp [decodeInstrs] at h
  | fuel + 1, op :: bs, instrs, term, rest, h => by
    simp only [decodeInstrs] at h; simp only [decodeTypedInstrs]
    cases hterm : (op == 0x0b || op == 0x05) with
    | true =>
      simp only [hterm, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h ⊢
      rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl⟩
    | false =>
      simp only [hterm, Bool.false_eq_true, ↓reduceIte] at h ⊢
      have hone : ∀ i rNext,
          (if op == 0x02 then
            match decodeBlockType bs with
            | some (bt, r1) => match decodeInstrs r1 fuel with | some (body, 0x0b, r2) => some (Instr.block bt body, r2) | _ => none
            | none => none
          else if op == 0x03 then
            match decodeBlockType bs with
            | some (bt, r1) => match decodeInstrs r1 fuel with | some (body, 0x0b, r2) => some (Instr.loop bt body, r2) | _ => none
            | none => none
          else if op == 0x04 then
            match decodeBlockType bs with
            | some (bt, r1) =>
              match decodeInstrs r1 fuel with
              | some (tb, 0x0b, r2) => some (Instr.ifElse bt tb [], r2)
              | some (tb, 0x05, r2) => match decodeInstrs r2 fuel with | some (eb, 0x0b, r3) => some (Instr.ifElse bt tb eb, r3) | _ => none
              | _ => none
            | none => none
          else decodeAtom op bs) = some (i, rNext) →
          (if op == 0x02 then
            match decodeTypedBlockType bs with
            | some (bt, r1) => match decodeTypedInstrs r1 fuel with | some (body, 0x0b, r2) => some (TInstr.block bt body, r2) | _ => none
            | none => none
          else if op == 0x03 then
            match decodeTypedBlockType bs with
            | some (bt, r1) => match decodeTypedInstrs r1 fuel with | some (body, 0x0b, r2) => some (TInstr.loop bt body, r2) | _ => none
            | none => none
          else if op == 0x04 then
            match decodeTypedBlockType bs with
            | some (bt, r1) =>
              match decodeTypedInstrs r1 fuel with
              | some (tb, 0x0b, r2) => some (TInstr.ifElse bt tb [], r2)
              | some (tb, 0x05, r2) => match decodeTypedInstrs r2 fuel with | some (eb, 0x0b, r3) => some (TInstr.ifElse bt tb eb, r3) | _ => none
              | _ => none
            | none => none
          else decodeTypedAtom op bs) = some (liftInstr i, rNext) := by
        intro i rNext h1
        by_cases h02 : (op == 0x02) = true
        · simp only [h02, ↓reduceIte] at h1 ⊢
          cases hbt : decodeBlockType bs with
          | none => simp [hbt] at h1
          | some p =>
            rcases p with ⟨bt, r1⟩
            rw [decodeBlockType_implies_typed hbt]; dsimp only; simp only [hbt] at h1
            cases hb : decodeInstrs r1 fuel with
            | none => simp [hb] at h1
            | some q =>
              rcases q with ⟨body, t, r2⟩
              rw [decodeInstrs_implies_typed fuel r1 body t r2 hb]; simp only [hb] at h1
              split at h1
              · simp only [Option.some.injEq, Prod.mk.injEq] at h1
                rcases h1 with ⟨rfl, rfl⟩; simp_all [liftInstr]
              · cases h1
        · simp only [h02, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
          by_cases h03 : (op == 0x03) = true
          · simp only [h03, ↓reduceIte] at h1 ⊢
            cases hbt : decodeBlockType bs with
            | none => simp [hbt] at h1
            | some p =>
              rcases p with ⟨bt, r1⟩
              rw [decodeBlockType_implies_typed hbt]; dsimp only; simp only [hbt] at h1
              cases hb : decodeInstrs r1 fuel with
              | none => simp [hb] at h1
              | some q =>
                rcases q with ⟨body, t, r2⟩
                rw [decodeInstrs_implies_typed fuel r1 body t r2 hb]; simp only [hb] at h1
                split at h1
                · simp only [Option.some.injEq, Prod.mk.injEq] at h1
                  rcases h1 with ⟨rfl, rfl⟩; simp_all [liftInstr]
                · cases h1
          · simp only [h03, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
            by_cases h04 : (op == 0x04) = true
            · simp only [h04, ↓reduceIte] at h1 ⊢
              cases hbt : decodeBlockType bs with
              | none => simp [hbt] at h1
              | some p =>
                rcases p with ⟨bt, r1⟩
                rw [decodeBlockType_implies_typed hbt]; dsimp only; simp only [hbt] at h1
                cases hb1 : decodeInstrs r1 fuel with
                | none => simp [hb1] at h1
                | some q1 =>
                  rcases q1 with ⟨tb, t1, r2⟩
                  rw [decodeInstrs_implies_typed fuel r1 tb t1 r2 hb1]; simp only [hb1] at h1
                  split at h1
                  · simp only [Option.some.injEq, Prod.mk.injEq] at h1
                    rcases h1 with ⟨rfl, rfl⟩; simp_all [liftInstr]
                  · rename_i heq1; simp only [Option.some.injEq, Prod.mk.injEq] at heq1
                    rcases heq1 with ⟨rfl, rfl, rfl⟩; simp only
                    cases hb2 : decodeInstrs r2 fuel with
                    | none => simp [hb2] at h1
                    | some q2 =>
                      rcases q2 with ⟨eb, t2, r3⟩
                      rw [decodeInstrs_implies_typed fuel r2 eb t2 r3 hb2]; simp only [hb2] at h1
                      split at h1
                      · simp only [Option.some.injEq, Prod.mk.injEq] at h1
                        rcases h1 with ⟨rfl, rfl⟩; simp_all [liftInstr]
                      · cases h1
                  · cases h1
            · simp only [h04, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
              simp [decodeTypedAtom, h1]
      revert h
      generalize h1eq : (if op == 0x02 then _ else if op == 0x03 then _ else if op == 0x04 then _ else decodeAtom op bs) = res1
      intro h
      cases res1 with
      | none => cases h
      | some p =>
        rcases p with ⟨i, rNext⟩
        rw [hone i rNext h1eq]; dsimp only
        cases hmore : decodeInstrs rNext fuel with
        | none => simp [hmore] at h
        | some q =>
          rcases q with ⟨more, t, rEnd⟩
          rw [decodeInstrs_implies_typed fuel rNext more t rEnd hmore]
          simp only [hmore, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl⟩; rfl

/-- Any raw Wasm32 function body accepted by `Wasm.Decode.decodeBody` is decoded
    identically (lifted to `TFuncBody`) by `TypedDecode.decodeTypedBody`. -/
theorem decodeBody_implies_typed {bs : List UInt8} {body : FuncBody}
    (h : decodeBody bs = some body) :
    decodeTypedBody bs = some (liftBody body) := by
  unfold decodeBody at h; unfold decodeTypedBody
  cases hloc : decodeLocals bs with
  | none => simp [hloc] at h
  | some p =>
    rcases p with ⟨numLocals, exprBytes⟩
    rw [decodeLocals_implies_typed hloc]; dsimp only; simp only [hloc] at h
    cases hins : decodeInstrs exprBytes (exprBytes.length + 1) with
    | none => simp [hins] at h
    | some q =>
      rcases q with ⟨instrs, term, rem⟩
      rw [decodeInstrs_implies_typed (exprBytes.length + 1) exprBytes instrs term rem hins]
      simp only [hins] at h
      split at h
      · rename_i heq; simp only [Option.some.injEq, Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl, rfl⟩
        simp only [Option.some.injEq] at h; subst h; rfl
      · cases h

end TypedDecode

end Wasm
