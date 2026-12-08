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

/-- Decode a single non-control-flow Wasm32 instruction (anything except `block`, `loop`, `if`,
    `end`, `else`). Ordered with the most frequent Wasm32 opcodes first for fast kernel reduction.
    Shared by `decodeInstrs`, `decodePrefix`, and `skipStep`. -/
def decodeAtom (op : UInt8) (rest : List UInt8) : Option (Instr × List UInt8) :=
  if op == 0x20 then
    match decodeULEB rest 0 0 10 with
    | some (idx, r1) => some (.localGet idx, r1)
    | none => none
  else if op == 0x41 then
    match decodeSLEB32 rest 0 0 10 with
    | some (v, r1) => some (.i32Const v, r1)
    | none => none
  else if op == 0x21 then
    match decodeULEB rest 0 0 10 with
    | some (idx, r1) => some (.localSet idx, r1)
    | none => none
  else if op == 0x10 then
    match decodeULEB rest 0 0 10 with
    | some (fidx, r1) => some (.call fidx, r1)
    | none => none
  else if op == 0x28 then
    match decodeMemArg rest with
    | some (al, off, r1) => some (.i32Load al off, r1)
    | none => none
  else if op == 0x46 then some (.i32Eq, rest)
  else if op == 0x45 then some (.i32Eqz, rest)
  else if op == 0x6a then some (.i32Add, rest)
  else if op == 0x0c then
    match decodeULEB rest 0 0 10 with
    | some (d, r1) => some (.br d, r1)
    | none => none
  else if op == 0x0d then
    match decodeULEB rest 0 0 10 with
    | some (d, r1) => some (.brIf d, r1)
    | none => none
  else if op == 0x36 then
    match decodeMemArg rest with
    | some (al, off, r1) => some (.i32Store al off, r1)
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
  else if op == 0x47 then some (.i32Ne, rest)
  else if op == 0x6b then some (.i32Sub, rest)
  else if op == 0x71 then some (.i32And, rest)
  else if op == 0x72 then some (.i32Or, rest)
  else if op == 0x74 then some (.i32Shl, rest)
  else if op == 0x76 then some (.i32ShrU, rest)
  else if op == 0x0f then some (.ret, rest)
  else if op == 0x1a then some (.drop, rest)
  else if op == 0x1b then some (.select, rest)
  else if op == 0x48 then some (.i32LtS, rest)
  else if op == 0x49 then some (.i32LtU, rest)
  else if op == 0x4a then some (.i32GtS, rest)
  else if op == 0x4b then some (.i32GtU, rest)
  else if op == 0x4c then some (.i32LeS, rest)
  else if op == 0x4d then some (.i32LeU, rest)
  else if op == 0x4e then some (.i32GeS, rest)
  else if op == 0x4f then some (.i32GeU, rest)
  else if op == 0x6c then some (.i32Mul, rest)
  else if op == 0x73 then some (.i32Xor, rest)
  else if op == 0x75 then some (.i32ShrS, rest)
  else if op == 0x2d then
    match decodeMemArg rest with
    | some (al, off, r1) => some (.i32Load8U al off, r1)
    | none => none
  else if op == 0x3a then
    match decodeMemArg rest with
    | some (al, off, r1) => some (.i32Store8 al off, r1)
    | none => none
  else if op == 0x29 then
    match decodeMemArg rest with
    | some (al, off, r1) => some (.i64Load al off, r1)
    | none => none
  else if op == 0x37 then
    match decodeMemArg rest with
    | some (al, off, r1) => some (.i64Store al off, r1)
    | none => none
  else if op == 0x42 then
    match decodeSLEB64 rest 0 0 12 with
    | some (v, r1) => some (.i64Const v, r1)
    | none => none
  else if op == 0x51 then some (.i64Eq, rest)
  else if op == 0x52 then some (.i64Ne, rest)
  else if op == 0x84 then some (.i64Or, rest)
  else if op == 0x86 then some (.i64Shl, rest)
  else if op == 0xad then some (.i64ExtendI32U, rest)
  else if op == 0x11 then
    match decodeULEB rest 0 0 10 with
    | some (typeIdx, r1) =>
      match decodeULEB r1 0 0 10 with
      | some (tableIdx, r2) => some (.callIndirect typeIdx tableIdx, r2)
      | none => none
    | none => none
  else if op == 0xfc then
    match rest with
    | 0x0a :: 0x00 :: 0x00 :: r1 => some (.memoryCopy, r1)
    | 0x0b :: 0x00 :: r1 => some (.memoryFill, r1)
    | _ => none
  else if op == 0x00 then some (.unreachable, rest)
  else if op == 0x01 then some (.nop, rest)
  else none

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
          if op == 0x02 then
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
          else
            decodeAtom op rest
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

-- =============================================================================
-- Composable Prefix & Chunked Skipping Lemmas (Fast Partial Bytecode Decoding)
-- =============================================================================

/-- `decodeInstrs` is monotone in its fuel argument. -/
theorem decodeInstrs_fuel_mono :
    ∀ {f1 f2 : Nat} {bs : List UInt8} {res : List Instr × UInt8 × List UInt8},
      decodeInstrs bs f1 = some res → f1 ≤ f2 → decodeInstrs bs f2 = some res
  | 0, _, _, _, h, _ => by simp [decodeInstrs] at h
  | f1 + 1, 0, _, _, _, hle => by omega
  | f1 + 1, f2 + 1, bs, res, h, hle => by
    have hle' : f1 ≤ f2 := Nat.le_of_succ_le_succ hle
    cases bs with
    | nil => simp [decodeInstrs] at h
    | cons op rest =>
      simp only [decodeInstrs] at h ⊢
      cases hterm : (op == 0x0b || op == 0x05) with
      | true => simp only [hterm, ↓reduceIte] at h ⊢; exact h
      | false =>
        simp only [hterm, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases h02 : (op == 0x02) with
        | true =>
          simp only [h02, ↓reduceIte] at h ⊢
          cases hbt : decodeBlockType rest with
          | none => simp [hbt] at h
          | some p =>
            rcases p with ⟨bt, r1⟩
            simp only [hbt] at h; dsimp only
            cases hd1 : decodeInstrs r1 f1 with
            | none => simp [hd1] at h
            | some res1 =>
              rcases res1 with ⟨body, t1, r2⟩
              simp only [hd1] at h
              rw [decodeInstrs_fuel_mono hd1 hle']
              by_cases ht1 : t1 = 0x0b
              · subst ht1
                simp only at h ⊢
                cases hd2 : decodeInstrs r2 f1 with
                | none => simp [hd2] at h
                | some rNext =>
                  simp only [hd2] at h
                  rw [decodeInstrs_fuel_mono hd2 hle']
                  exact h
              · simp [ht1] at h
        | false =>
          simp only [h02, Bool.false_eq_true, ↓reduceIte] at h ⊢
          cases h03 : (op == 0x03) with
          | true =>
            simp only [h03, ↓reduceIte] at h ⊢
            cases hbt : decodeBlockType rest with
            | none => simp [hbt] at h
            | some p =>
              rcases p with ⟨bt, r1⟩
              simp only [hbt] at h; dsimp only
              cases hd1 : decodeInstrs r1 f1 with
              | none => simp [hd1] at h
              | some res1 =>
                rcases res1 with ⟨body, t1, r2⟩
                simp only [hd1] at h
                rw [decodeInstrs_fuel_mono hd1 hle']
                by_cases ht1 : t1 = 0x0b
                · subst ht1
                  simp only at h ⊢
                  cases hd2 : decodeInstrs r2 f1 with
                  | none => simp [hd2] at h
                  | some rNext =>
                    simp only [hd2] at h
                    rw [decodeInstrs_fuel_mono hd2 hle']
                    exact h
                · simp [ht1] at h
          | false =>
            simp only [h03, Bool.false_eq_true, ↓reduceIte] at h ⊢
            cases h04 : (op == 0x04) with
            | true =>
              simp only [h04, ↓reduceIte] at h ⊢
              cases hbt : decodeBlockType rest with
              | none => simp [hbt] at h
              | some p =>
                rcases p with ⟨bt, r1⟩
                simp only [hbt] at h; dsimp only
                cases hd1 : decodeInstrs r1 f1 with
                | none => simp [hd1] at h
                | some res1 =>
                  rcases res1 with ⟨thenBody, t1, r2⟩
                  simp only [hd1] at h
                  rw [decodeInstrs_fuel_mono hd1 hle']
                  by_cases ht1 : t1 = 0x0b
                  · subst ht1
                    simp only at h ⊢
                    cases hd2 : decodeInstrs r2 f1 with
                    | none => simp [hd2] at h
                    | some rNext =>
                      simp only [hd2] at h
                      rw [decodeInstrs_fuel_mono hd2 hle']
                      exact h
                  · by_cases ht2 : t1 = 0x05
                    · subst ht2
                      simp only at h ⊢
                      cases hd2 : decodeInstrs r2 f1 with
                      | none => simp [hd2] at h
                      | some rElse =>
                        rcases rElse with ⟨elseBody, t2, r3⟩
                        simp only [hd2] at h
                        rw [decodeInstrs_fuel_mono hd2 hle']
                        by_cases ht3 : t2 = 0x0b
                        · subst ht3
                          simp only at h ⊢
                          cases hd3 : decodeInstrs r3 f1 with
                          | none => simp [hd3] at h
                          | some rNext =>
                            simp only [hd3] at h
                            rw [decodeInstrs_fuel_mono hd3 hle']
                            exact h
                        · simp [ht3] at h
                    · simp [ht1, ht2] at h
            | false =>
              simp only [h04, Bool.false_eq_true, ↓reduceIte] at h ⊢
              cases ha : decodeAtom op rest with
              | none => simp [ha] at h
              | some pair =>
                rcases pair with ⟨instr, rNext⟩
                simp only [ha] at h; dsimp only
                cases hd2 : decodeInstrs rNext f1 with
                | none => simp [hd2] at h
                | some resNext =>
                  simp only [hd2] at h
                  rw [decodeInstrs_fuel_mono hd2 hle']
                  exact h

/-- `decodeInstrs` is deterministic across fuel values. -/
theorem decodeInstrs_det {bs : List UInt8} {f1 f2 : Nat} {r1 r2 : List Instr × UInt8 × List UInt8}
    (h1 : decodeInstrs bs f1 = some r1) (h2 : decodeInstrs bs f2 = some r2) : r1 = r2 := by
  by_cases hle : f1 ≤ f2
  · have h1' := decodeInstrs_fuel_mono h1 hle
    rw [h1'] at h2; exact Option.some.inj h2
  · have h2' := decodeInstrs_fuel_mono h2 (Nat.le_of_not_le hle)
    rw [h2'] at h1; exact (Option.some.inj h1).symm

/-- Extract local count and `decodeInstrs` witness from `decodeBody`. -/
theorem decodeBody_elim {bs exprBytes : List UInt8} {nl : Nat} {body : FuncBody}
    (hdec : decodeBody bs = some body)
    (hloc : decodeLocals bs = some (nl, exprBytes)) :
    body.numLocals = nl ∧
    ∃ f, decodeInstrs exprBytes f = some (body.instrs, 0x0b, []) := by
  unfold decodeBody at hdec
  rw [hloc] at hdec; dsimp only at hdec
  cases hd : decodeInstrs exprBytes (exprBytes.length + 1) with
  | none => rw [hd] at hdec; cases hdec
  | some r =>
    rcases r with ⟨instrs, term, rem⟩
    rw [hd] at hdec
    by_cases ht : term = 0x0b
    · subst ht
      cases rem with
      | nil =>
        simp only [Option.some.injEq] at hdec
        subst hdec
        exact ⟨rfl, exprBytes.length + 1, hd⟩
      | cons _ _ => simp at hdec
    · simp [ht] at hdec

/-- Decode exactly `count` consecutive top-level instructions (using `subFuel` for any nested
    structured control blocks) without scanning the remainder of the byte stream. -/
def decodePrefix (bs : List UInt8) : Nat → Nat → Option (List Instr × List UInt8)
  | 0, _ => some ([], bs)
  | count + 1, subFuel =>
    match bs with
    | [] => none
    | op :: rest =>
      if op == 0x0b || op == 0x05 then none
      else
        let one : Option (Instr × List UInt8) :=
          if op == 0x02 then
            match decodeBlockType rest with
            | some (bt, r1) =>
              match decodeInstrs r1 subFuel with
              | some (body, 0x0b, r2) => some (.block bt body, r2)
              | _ => none
            | none => none
          else if op == 0x03 then
            match decodeBlockType rest with
            | some (bt, r1) =>
              match decodeInstrs r1 subFuel with
              | some (body, 0x0b, r2) => some (.loop bt body, r2)
              | _ => none
            | none => none
          else if op == 0x04 then
            match decodeBlockType rest with
            | some (bt, r1) =>
              match decodeInstrs r1 subFuel with
              | some (thenBody, 0x0b, r2) => some (.ifElse bt thenBody [], r2)
              | some (thenBody, 0x05, r2) =>
                match decodeInstrs r2 subFuel with
                | some (elseBody, 0x0b, r3) => some (.ifElse bt thenBody elseBody, r3)
                | _ => none
              | _ => none
            | none => none
          else
            decodeAtom op rest
        match one with
        | none => none
        | some (instr, rNext) =>
          match decodePrefix rNext count subFuel with
          | some (more, rem) => some (instr :: more, rem)
          | none => none

/-- If `decodePrefix` decodes `pref` leaving `rem`, then any successful `decodeInstrs` on `bs`
    begins with `pref` and continues by decoding `rem`. -/
theorem decodeInstrs_of_decodePrefix :
    ∀ {count subFuel fuel : Nat} {bs rem rEnd : List UInt8}
      {pref instrs : List Instr} {term : UInt8},
      decodePrefix bs count subFuel = some (pref, rem) →
      decodeInstrs bs fuel = some (instrs, term, rEnd) →
      ∃ (rest : List Instr) (f' : Nat),
        instrs = pref ++ rest ∧ decodeInstrs rem f' = some (rest, term, rEnd)
  | 0, _, fuel, bs, rem, rEnd, pref, instrs, term, hp, hd => by
    simp [decodePrefix] at hp
    rcases hp with ⟨rfl, rfl⟩
    exact ⟨instrs, fuel, rfl, hd⟩
  | count + 1, subFuel, 0, _, _, _, _, _, _, _, hd => by
    simp [decodeInstrs] at hd
  | count + 1, subFuel, fuel + 1, bs, rem, rEnd, pref, instrs, term, hp, hd => by
    cases bs with
    | nil => simp [decodePrefix] at hp
    | cons op rest =>
      simp only [decodePrefix] at hp
      simp only [decodeInstrs] at hd
      cases hterm : (op == 0x0b || op == 0x05) with
      | true => simp [hterm] at hp
      | false =>
        simp only [hterm, Bool.false_eq_true, ↓reduceIte] at hp hd
        have hstep :
            ∃ (instr : Instr) (rNext : List UInt8) (moreP : List Instr) (moreI : List Instr),
              pref = instr :: moreP ∧
              instrs = instr :: moreI ∧
              decodePrefix rNext count subFuel = some (moreP, rem) ∧
              decodeInstrs rNext fuel = some (moreI, term, rEnd) := by
          cases h02 : (op == 0x02) with
          | true =>
            simp only [h02, ↓reduceIte] at hp hd
            cases hbt : decodeBlockType rest with
            | none => simp [hbt] at hp
            | some p =>
              rcases p with ⟨bt, r1⟩
              simp only [hbt] at hp hd
              cases h1 : decodeInstrs r1 subFuel with
              | none => simp [h1] at hp
              | some res1 =>
                cases h2 : decodeInstrs r1 fuel with
                | none => simp [h2] at hd
                | some res2 =>
                  have heq := decodeInstrs_det h1 h2
                  subst heq
                  rcases res1 with ⟨body, t1, rNext⟩
                  simp only [h1] at hp; simp only [h2] at hd
                  by_cases ht1 : t1 = 0x0b
                  · subst ht1
                    cases hp2 : decodePrefix rNext count subFuel with
                    | none => simp [hp2] at hp
                    | some pr =>
                      rcases pr with ⟨moreP, rem'⟩
                      simp only [hp2] at hp
                      cases hd2 : decodeInstrs rNext fuel with
                      | none => simp [hd2] at hd
                      | some dr =>
                        rcases dr with ⟨moreI, t2, rEnd'⟩
                        simp only [hd2] at hd
                        simp only [Option.some.injEq, Prod.mk.injEq] at hp hd
                        rcases hp with ⟨rfl, rfl⟩
                        rcases hd with ⟨rfl, rfl, rfl⟩
                        exact ⟨.block bt body, rNext, moreP, moreI, rfl, rfl, hp2, hd2⟩
                  · simp [ht1] at hp
          | false =>
            simp only [h02, Bool.false_eq_true, ↓reduceIte] at hp hd
            cases h03 : (op == 0x03) with
            | true =>
              simp only [h03, ↓reduceIte] at hp hd
              cases hbt : decodeBlockType rest with
              | none => simp [hbt] at hp
              | some p =>
                rcases p with ⟨bt, r1⟩
                simp only [hbt] at hp hd
                cases h1 : decodeInstrs r1 subFuel with
                | none => simp [h1] at hp
                | some res1 =>
                  cases h2 : decodeInstrs r1 fuel with
                  | none => simp [h2] at hd
                  | some res2 =>
                    have heq := decodeInstrs_det h1 h2
                    subst heq
                    rcases res1 with ⟨body, t1, rNext⟩
                    simp only [h1] at hp; simp only [h2] at hd
                    by_cases ht1 : t1 = 0x0b
                    · subst ht1
                      cases hp2 : decodePrefix rNext count subFuel with
                      | none => simp [hp2] at hp
                      | some pr =>
                        rcases pr with ⟨moreP, rem'⟩
                        simp only [hp2] at hp
                        cases hd2 : decodeInstrs rNext fuel with
                        | none => simp [hd2] at hd
                        | some dr =>
                          rcases dr with ⟨moreI, t2, rEnd'⟩
                          simp only [hd2] at hd
                          simp only [Option.some.injEq, Prod.mk.injEq] at hp hd
                          rcases hp with ⟨rfl, rfl⟩
                          rcases hd with ⟨rfl, rfl, rfl⟩
                          exact ⟨.loop bt body, rNext, moreP, moreI, rfl, rfl, hp2, hd2⟩
                    · simp [ht1] at hp
            | false =>
              simp only [h03, Bool.false_eq_true, ↓reduceIte] at hp hd
              cases h04 : (op == 0x04) with
              | true =>
                simp only [h04, ↓reduceIte] at hp hd
                cases hbt : decodeBlockType rest with
                | none => simp [hbt] at hp
                | some p =>
                  rcases p with ⟨bt, r1⟩
                  simp only [hbt] at hp hd
                  cases h1 : decodeInstrs r1 subFuel with
                  | none => simp [h1] at hp
                  | some res1 =>
                    cases h2 : decodeInstrs r1 fuel with
                    | none => simp [h2] at hd
                    | some res2 =>
                      have heq := decodeInstrs_det h1 h2
                      subst heq
                      rcases res1 with ⟨thenBody, t1, rMid⟩
                      simp only [h1] at hp; simp only [h2] at hd
                      by_cases ht1 : t1 = 0x0b
                      · subst ht1
                        cases hp2 : decodePrefix rMid count subFuel with
                        | none => simp [hp2] at hp
                        | some pr =>
                          rcases pr with ⟨moreP, rem'⟩
                          simp only [hp2] at hp
                          cases hd2 : decodeInstrs rMid fuel with
                          | none => simp [hd2] at hd
                          | some dr =>
                            rcases dr with ⟨moreI, t2, rEnd'⟩
                            simp only [hd2] at hd
                            simp only [Option.some.injEq, Prod.mk.injEq] at hp hd
                            rcases hp with ⟨rfl, rfl⟩
                            rcases hd with ⟨rfl, rfl, rfl⟩
                            exact ⟨.ifElse bt thenBody [], rMid, moreP, moreI, rfl, rfl, hp2, hd2⟩
                      · by_cases ht2 : t1 = 0x05
                        · subst ht2
                          cases he1 : decodeInstrs rMid subFuel with
                          | none => simp [he1] at hp
                          | some re1 =>
                            cases he2 : decodeInstrs rMid fuel with
                            | none => simp [he2] at hd
                            | some re2 =>
                              have heq2 := decodeInstrs_det he1 he2
                              subst heq2
                              rcases re1 with ⟨elseBody, t2, rNext⟩
                              simp only [he1] at hp; simp only [he2] at hd
                              by_cases ht3 : t2 = 0x0b
                              · subst ht3
                                cases hp2 : decodePrefix rNext count subFuel with
                                | none => simp [hp2] at hp
                                | some pr =>
                                  rcases pr with ⟨moreP, rem'⟩
                                  simp only [hp2] at hp
                                  cases hd2 : decodeInstrs rNext fuel with
                                  | none => simp [hd2] at hd
                                  | some dr =>
                                    rcases dr with ⟨moreI, t3, rEnd'⟩
                                    simp only [hd2] at hd
                                    simp only [Option.some.injEq, Prod.mk.injEq] at hp hd
                                    rcases hp with ⟨rfl, rfl⟩
                                    rcases hd with ⟨rfl, rfl, rfl⟩
                                    exact ⟨.ifElse bt thenBody elseBody, rNext, moreP, moreI, rfl, rfl, hp2, hd2⟩
                              · simp [ht3] at hp
                        · simp [ht1, ht2] at hp
              | false =>
                simp only [h04, Bool.false_eq_true, ↓reduceIte] at hp hd
                cases ha : decodeAtom op rest with
                | none => simp [ha] at hp
                | some pair =>
                  rcases pair with ⟨instr, rNext⟩
                  simp only [ha] at hp hd
                  cases hp2 : decodePrefix rNext count subFuel with
                  | none => simp [hp2] at hp
                  | some pr =>
                    rcases pr with ⟨moreP, rem'⟩
                    simp only [hp2] at hp
                    cases hd2 : decodeInstrs rNext fuel with
                    | none => simp [hd2] at hd
                    | some dr =>
                      rcases dr with ⟨moreI, t2, rEnd'⟩
                      simp only [hd2] at hd
                      simp only [Option.some.injEq, Prod.mk.injEq] at hp hd
                      rcases hp with ⟨rfl, rfl⟩
                      rcases hd with ⟨rfl, rfl, rfl⟩
                      exact ⟨instr, rNext, moreP, moreI, rfl, rfl, hp2, hd2⟩
        rcases hstep with ⟨instr, rNext, moreP, moreI, rfl, rfl, hp2, hd2⟩
        obtain ⟨tail, f', htail, hdTail⟩ := decodeInstrs_of_decodePrefix hp2 hd2
        exact ⟨tail, f', by simp [htail], hdTail⟩

/-- Unpack a leading `.block` (`0x02`) instruction from `decodeInstrs` without eagerly decoding its body. -/
theorem decodeInstrs_block_head {rest r1 rEnd : List UInt8} {bt : BlockType}
    {fuel : Nat} {instrs : List Instr} {term : UInt8}
    (hbt : decodeBlockType rest = some (bt, r1))
    (hd : decodeInstrs (0x02 :: rest) fuel = some (instrs, term, rEnd)) :
    ∃ (body more : List Instr) (r2 : List UInt8) (f1 f2 : Nat),
      instrs = .block bt body :: more ∧
      decodeInstrs r1 f1 = some (body, 0x0b, r2) ∧
      decodeInstrs r2 f2 = some (more, term, rEnd) := by
  cases fuel with
  | zero => simp [decodeInstrs] at hd
  | succ f =>
    simp only [decodeInstrs, hbt] at hd
    rw [show ((0x02 : UInt8) == 0x0b || (0x02 : UInt8) == 0x05) = false by decide,
        show ((0x02 : UInt8) == 0x02) = true by decide] at hd
    simp only [Bool.false_eq_true, ↓reduceIte] at hd
    cases h1 : decodeInstrs r1 f with
    | none => rw [h1] at hd; cases hd
    | some p1 =>
      rcases p1 with ⟨body, t1, r2⟩
      rw [h1] at hd
      by_cases ht1 : t1 = 0x0b
      · subst ht1
        simp only at hd
        cases h2 : decodeInstrs r2 f with
        | none => rw [h2] at hd; cases hd
        | some p2 =>
          rcases p2 with ⟨more, t2, rEnd'⟩
          rw [h2] at hd
          simp only [Option.some.injEq, Prod.mk.injEq] at hd
          rcases hd with ⟨rfl, rfl, rfl⟩
          exact ⟨body, more, r2, f, f, rfl, h1, h2⟩
      · simp [ht1] at hd

/-- Unpack a leading `.loop` (`0x03`) instruction from `decodeInstrs` without eagerly decoding its body. -/
theorem decodeInstrs_loop_head {rest r1 rEnd : List UInt8} {bt : BlockType}
    {fuel : Nat} {instrs : List Instr} {term : UInt8}
    (hbt : decodeBlockType rest = some (bt, r1))
    (hd : decodeInstrs (0x03 :: rest) fuel = some (instrs, term, rEnd)) :
    ∃ (body more : List Instr) (r2 : List UInt8) (f1 f2 : Nat),
      instrs = .loop bt body :: more ∧
      decodeInstrs r1 f1 = some (body, 0x0b, r2) ∧
      decodeInstrs r2 f2 = some (more, term, rEnd) := by
  cases fuel with
  | zero => simp [decodeInstrs] at hd
  | succ f =>
    simp only [decodeInstrs, hbt] at hd
    rw [show ((0x03 : UInt8) == 0x0b || (0x03 : UInt8) == 0x05) = false by decide,
        show ((0x03 : UInt8) == 0x02) = false by decide,
        show ((0x03 : UInt8) == 0x03) = true by decide] at hd
    simp only [Bool.false_eq_true, ↓reduceIte] at hd
    cases h1 : decodeInstrs r1 f with
    | none => rw [h1] at hd; cases hd
    | some p1 =>
      rcases p1 with ⟨body, t1, r2⟩
      rw [h1] at hd
      by_cases ht1 : t1 = 0x0b
      · subst ht1
        simp only at hd
        cases h2 : decodeInstrs r2 f with
        | none => rw [h2] at hd; cases hd
        | some p2 =>
          rcases p2 with ⟨more, t2, rEnd'⟩
          rw [h2] at hd
          simp only [Option.some.injEq, Prod.mk.injEq] at hd
          rcases hd with ⟨rfl, rfl, rfl⟩
          exact ⟨body, more, r2, f, f, rfl, h1, h2⟩
      · simp [ht1] at hd

/-- Unpack a leading `.ifElse` (`0x04`) instruction from `decodeInstrs` without eagerly decoding its branches. -/
theorem decodeInstrs_if_head {rest r1 rEnd : List UInt8} {bt : BlockType}
    {fuel : Nat} {instrs : List Instr} {term : UInt8}
    (hbt : decodeBlockType rest = some (bt, r1))
    (hd : decodeInstrs (0x04 :: rest) fuel = some (instrs, term, rEnd)) :
    ∃ (thenBody elseBody more : List Instr) (r2 : List UInt8) (t1 : UInt8) (rMid : List UInt8) (f1 f2 : Nat),
      instrs = .ifElse bt thenBody elseBody :: more ∧
      decodeInstrs r1 f1 = some (thenBody, t1, rMid) ∧
      decodeInstrs r2 f2 = some (more, term, rEnd) := by
  cases fuel with
  | zero => simp [decodeInstrs] at hd
  | succ f =>
    simp only [decodeInstrs, hbt] at hd
    rw [show ((0x04 : UInt8) == 0x0b || (0x04 : UInt8) == 0x05) = false by decide,
        show ((0x04 : UInt8) == 0x02) = false by decide,
        show ((0x04 : UInt8) == 0x03) = false by decide,
        show ((0x04 : UInt8) == 0x04) = true by decide] at hd
    simp only [Bool.false_eq_true, ↓reduceIte] at hd
    cases h1 : decodeInstrs r1 f with
    | none => rw [h1] at hd; cases hd
    | some p1 =>
      rcases p1 with ⟨thenBody, t1, rMid⟩
      rw [h1] at hd
      by_cases ht1 : t1 = 0x0b
      · subst ht1
        simp only at hd
        cases h2 : decodeInstrs rMid f with
        | none => rw [h2] at hd; cases hd
        | some p2 =>
          rcases p2 with ⟨more, t2, rEnd'⟩
          rw [h2] at hd
          simp only [Option.some.injEq, Prod.mk.injEq] at hd
          rcases hd with ⟨rfl, rfl, rfl⟩
          exact ⟨thenBody, [], more, rMid, 0x0b, rMid, f, f, rfl, h1, h2⟩
      · by_cases ht2 : t1 = 0x05
        · subst ht2
          simp only at hd
          cases he : decodeInstrs rMid f with
          | none => rw [he] at hd; cases hd
          | some pe =>
            rcases pe with ⟨elseBody, t2, r3⟩
            rw [he] at hd
            by_cases ht3 : t2 = 0x0b
            · subst ht3
              simp only at hd
              cases h2 : decodeInstrs r3 f with
              | none => rw [h2] at hd; cases hd
              | some p2 =>
                rcases p2 with ⟨more, t3, rEnd'⟩
                rw [h2] at hd
                simp only [Option.some.injEq, Prod.mk.injEq] at hd
                rcases hd with ⟨rfl, rfl, rfl⟩
                exact ⟨thenBody, elseBody, more, r3, 0x05, rMid, f, f, rfl, h1, h2⟩
            · simp [ht3] at hd
        · simp [ht1, ht2] at hd

/-- Advance one Wasm32 instruction while tracking structured control nesting `depth`,
    without building `Instr` AST nodes. Returns `none` upon encountering a top-level
    (`depth = 0`) terminator `0x0b` or `0x05`, or on invalid bytecode. -/
def skipStep (bs : List UInt8) (depth : Nat) : Option (Nat × List UInt8) :=
  match bs with
  | [] => none
  | op :: rest =>
    if op == 0x0b then
      match depth with
      | 0 => none
      | d + 1 => some (d, rest)
    else if op == 0x05 then
      match depth with
      | 0 => none
      | d + 1 => some (d + 1, rest)
    else if op == 0x02 || op == 0x03 || op == 0x04 then
      match decodeBlockType rest with
      | some (_, r1) => some (depth + 1, r1)
      | none => none
    else
      match decodeAtom op rest with
      | some (_, rNext) => some (depth, rNext)
      | none => none

/-- Run `skipStep` for `n` instructions. Composes cleanly via `skipSteps_add` so large
    unexecuted blocks can be skipped in small fixed-size chunks with bounded recursion depth. -/
def skipSteps : Nat → Nat → List UInt8 → Option (Nat × List UInt8)
  | 0, d, bs => some (d, bs)
  | n + 1, d, bs =>
    match skipStep bs d with
    | some (d', bs') => skipSteps n d' bs'
    | none => none

/-- Chunked composition theorem for `skipSteps`. -/
theorem skipSteps_add : ∀ (m n d : Nat) (bs : List UInt8),
    skipSteps (m + n) d bs =
      match skipSteps m d bs with
      | some (d', bs') => skipSteps n d' bs'
      | none => none
  | 0, _, _, _ => by simp [skipSteps]
  | m + 1, n, d, bs => by
    rw [Nat.succ_add]
    simp only [skipSteps]
    cases skipStep bs d with
    | none => rfl
    | some p => exact skipSteps_add m n p.1 p.2

/-- 8x-unrolled `skipSteps` (performs `8 * n` steps with recursion depth `n`). -/
def skipSteps8 : Nat → Nat → List UInt8 → Option (Nat × List UInt8)
  | 0, d, bs => some (d, bs)
  | n + 1, d, bs =>
    match skipStep bs d with
    | none => none
    | some (d1, b1) =>
      match skipStep b1 d1 with
      | none => none
      | some (d2, b2) =>
        match skipStep b2 d2 with
        | none => none
        | some (d3, b3) =>
          match skipStep b3 d3 with
          | none => none
          | some (d4, b4) =>
            match skipStep b4 d4 with
            | none => none
            | some (d5, b5) =>
              match skipStep b5 d5 with
              | none => none
              | some (d6, b6) =>
                match skipStep b6 d6 with
                | none => none
                | some (d7, b7) =>
                  match skipStep b7 d7 with
                  | none => none
                  | some (d8, b8) => skipSteps8 n d8 b8

/-- `skipSteps8 n` is provably identical to `skipSteps (8 * n)`. -/
theorem skipSteps8_eq : ∀ (n d : Nat) (bs : List UInt8),
    skipSteps8 n d bs = skipSteps (8 * n) d bs
  | 0, _, _ => rfl
  | n + 1, d, bs => by
    have hmul : 8 * (n + 1) = 8 + 8 * n := by omega
    rw [hmul, skipSteps_add 8 (8 * n)]
    simp only [skipSteps8, skipSteps]
    cases skipStep bs d with | none => rfl | some p1 =>
    rcases p1 with ⟨d1, b1⟩; dsimp only
    cases skipStep b1 d1 with | none => rfl | some p2 =>
    rcases p2 with ⟨d2, b2⟩; dsimp only
    cases skipStep b2 d2 with | none => rfl | some p3 =>
    rcases p3 with ⟨d3, b3⟩; dsimp only
    cases skipStep b3 d3 with | none => rfl | some p4 =>
    rcases p4 with ⟨d4, b4⟩; dsimp only
    cases skipStep b4 d4 with | none => rfl | some p5 =>
    rcases p5 with ⟨d5, b5⟩; dsimp only
    cases skipStep b5 d5 with | none => rfl | some p6 =>
    rcases p6 with ⟨d6, b6⟩; dsimp only
    cases skipStep b6 d6 with | none => rfl | some p7 =>
    rcases p7 with ⟨d7, b7⟩; dsimp only
    cases skipStep b7 d7 with | none => rfl | some p8 =>
    rcases p8 with ⟨d8, b8⟩; dsimp only
    exact skipSteps8_eq n d8 b8

/-- 16x-unrolled `List.drop` (recursion depth `≤ n / 16`), provably equal to `List.drop`. -/
def dropFast {α : Type} : Nat → List α → List α
  | n + 16, _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ ::
            _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest => dropFast n rest
  | n, xs => xs.drop n

/-- `dropFast` is provably identical to `List.drop`. -/
theorem dropFast_eq {α : Type} (n : Nat) (xs : List α) : dropFast n xs = xs.drop n := by
  induction n, xs using dropFast.induct with
  | case1 n a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 rest ih =>
    simp only [dropFast, List.drop_succ_cons]
    exact ih
  | case2 n xs h =>
    unfold dropFast
    split
    · exfalso; exact h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl
    · rfl

/-- Every successful `decodeInstrs` corresponds to a finite `skipSteps` trace returning to the
    same nesting depth `d` at the matching `0x0b` or `0x05` terminator byte. -/
theorem decodeInstrs_to_skipSteps :
    ∀ (fuel : Nat) {bs : List UInt8} {instrs : List Instr} {term : UInt8} {rEnd : List UInt8} (d : Nat),
      decodeInstrs bs fuel = some (instrs, term, rEnd) →
      (term == 0x0b || term == 0x05) = true ∧
      ∃ n, skipSteps n d bs = some (d, term :: rEnd)
  | 0, _, _, _, _, _, hd => by simp [decodeInstrs] at hd
  | fuel + 1, bs, instrs, term, rEnd, d, hd => by
    cases bs with
    | nil => simp [decodeInstrs] at hd
    | cons op rest =>
      simp only [decodeInstrs] at hd
      cases hterm : (op == 0x0b || op == 0x05) with
      | true =>
        simp only [hterm, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hd
        rcases hd with ⟨_, rfl, rfl⟩
        exact ⟨hterm, 0, rfl⟩
      | false =>
        simp only [hterm, Bool.false_eq_true, ↓reduceIte] at hd
        have hne0b : (op == 0x0b) = false := by
          cases h : (op == 0x0b) <;> simp_all
        have hne05 : (op == 0x05) = false := by
          cases h : (op == 0x05) <;> simp_all
        cases h02 : (op == 0x02) with
        | true =>
          simp only [h02, ↓reduceIte] at hd
          cases hbt : decodeBlockType rest with
          | none => simp [hbt] at hd
          | some p =>
            rcases p with ⟨bt, r1⟩
            simp only [hbt] at hd
            cases h1 : decodeInstrs r1 fuel with
            | none => simp [h1] at hd
            | some res1 =>
              rcases res1 with ⟨body, t1, r2⟩
              simp only [h1] at hd
              by_cases ht1 : t1 = 0x0b
              · subst ht1
                cases h2 : decodeInstrs r2 fuel with
                | none => simp [h2] at hd
                | some rNext =>
                  rcases rNext with ⟨more, t2, rEnd'⟩
                  simp only [h2] at hd
                  simp only [Option.some.injEq, Prod.mk.injEq] at hd
                  rcases hd with ⟨_, rfl, rfl⟩
                  obtain ⟨_, n1, hn1⟩ := decodeInstrs_to_skipSteps fuel (d + 1) h1
                  obtain ⟨htOut, n2, hn2⟩ := decodeInstrs_to_skipSteps fuel d h2
                  refine ⟨htOut, 1 + n1 + 1 + n2, ?_⟩
                  have hs0 : skipStep (op :: rest) d = some (d + 1, r1) := by
                    simp [skipStep, hne0b, hne05, h02, hbt]
                  rw [skipSteps_add (1 + n1 + 1) n2, skipSteps_add (1 + n1) 1, skipSteps_add 1 n1]
                  simp only [skipSteps, hs0, hn1]
                  simp [skipStep, hn2]
              · simp [ht1] at hd
        | false =>
          simp only [h02, Bool.false_eq_true, ↓reduceIte] at hd
          cases h03 : (op == 0x03) with
          | true =>
            simp only [h03, ↓reduceIte] at hd
            cases hbt : decodeBlockType rest with
            | none => simp [hbt] at hd
            | some p =>
              rcases p with ⟨bt, r1⟩
              simp only [hbt] at hd
              cases h1 : decodeInstrs r1 fuel with
              | none => simp [h1] at hd
              | some res1 =>
                rcases res1 with ⟨body, t1, r2⟩
                simp only [h1] at hd
                by_cases ht1 : t1 = 0x0b
                · subst ht1
                  cases h2 : decodeInstrs r2 fuel with
                  | none => simp [h2] at hd
                  | some rNext =>
                    rcases rNext with ⟨more, t2, rEnd'⟩
                    simp only [h2] at hd
                    simp only [Option.some.injEq, Prod.mk.injEq] at hd
                    rcases hd with ⟨_, rfl, rfl⟩
                    obtain ⟨_, n1, hn1⟩ := decodeInstrs_to_skipSteps fuel (d + 1) h1
                    obtain ⟨htOut, n2, hn2⟩ := decodeInstrs_to_skipSteps fuel d h2
                    refine ⟨htOut, 1 + n1 + 1 + n2, ?_⟩
                    have hs0 : skipStep (op :: rest) d = some (d + 1, r1) := by
                      simp [skipStep, hne0b, hne05, h03, hbt]
                    rw [skipSteps_add (1 + n1 + 1) n2, skipSteps_add (1 + n1) 1, skipSteps_add 1 n1]
                    simp only [skipSteps, hs0, hn1]
                    simp [skipStep, hn2]
                · simp [ht1] at hd
          | false =>
            simp only [h03, Bool.false_eq_true, ↓reduceIte] at hd
            cases h04 : (op == 0x04) with
            | true =>
              simp only [h04, ↓reduceIte] at hd
              cases hbt : decodeBlockType rest with
              | none => simp [hbt] at hd
              | some p =>
                rcases p with ⟨bt, r1⟩
                simp only [hbt] at hd
                cases h1 : decodeInstrs r1 fuel with
                | none => simp [h1] at hd
                | some res1 =>
                  rcases res1 with ⟨thenBody, t1, r2⟩
                  simp only [h1] at hd
                  by_cases ht1 : t1 = 0x0b
                  · subst ht1
                    cases h2 : decodeInstrs r2 fuel with
                    | none => simp [h2] at hd
                    | some rNext =>
                      rcases rNext with ⟨more, t2, rEnd'⟩
                      simp only [h2] at hd
                      simp only [Option.some.injEq, Prod.mk.injEq] at hd
                      rcases hd with ⟨_, rfl, rfl⟩
                      obtain ⟨_, n1, hn1⟩ := decodeInstrs_to_skipSteps fuel (d + 1) h1
                      obtain ⟨htOut, n2, hn2⟩ := decodeInstrs_to_skipSteps fuel d h2
                      refine ⟨htOut, 1 + n1 + 1 + n2, ?_⟩
                      have hs0 : skipStep (op :: rest) d = some (d + 1, r1) := by
                        simp [skipStep, hne0b, hne05, h04, hbt]
                      rw [skipSteps_add (1 + n1 + 1) n2, skipSteps_add (1 + n1) 1, skipSteps_add 1 n1]
                      simp only [skipSteps, hs0, hn1]
                      simp [skipStep, hn2]
                  · by_cases ht2 : t1 = 0x05
                    · subst ht2
                      cases he : decodeInstrs r2 fuel with
                      | none => simp [he] at hd
                      | some re =>
                        rcases re with ⟨elseBody, t2, r3⟩
                        simp only [he] at hd
                        by_cases ht3 : t2 = 0x0b
                        · subst ht3
                          cases h2 : decodeInstrs r3 fuel with
                          | none => simp [h2] at hd
                          | some rNext =>
                            rcases rNext with ⟨more, t3, rEnd'⟩
                            simp only [h2] at hd
                            simp only [Option.some.injEq, Prod.mk.injEq] at hd
                            rcases hd with ⟨_, rfl, rfl⟩
                            obtain ⟨_, n1, hn1⟩ := decodeInstrs_to_skipSteps fuel (d + 1) h1
                            obtain ⟨_, n2, hn2⟩ := decodeInstrs_to_skipSteps fuel (d + 1) he
                            obtain ⟨htOut, n3, hn3⟩ := decodeInstrs_to_skipSteps fuel d h2
                            refine ⟨htOut, 1 + n1 + 1 + n2 + 1 + n3, ?_⟩
                            have hs0 : skipStep (op :: rest) d = some (d + 1, r1) := by
                              simp [skipStep, hne0b, hne05, h04, hbt]
                            rw [skipSteps_add (1 + n1 + 1 + n2 + 1) n3,
                                skipSteps_add (1 + n1 + 1 + n2) 1,
                                skipSteps_add (1 + n1 + 1) n2,
                                skipSteps_add (1 + n1) 1,
                                skipSteps_add 1 n1]
                            simp only [skipSteps, hs0, hn1]
                            simp only [skipStep, show ((0x05 : UInt8) == 0x0b) = false by decide,
                              show ((0x05 : UInt8) == 0x05) = true by decide,
                              Bool.false_eq_true, ↓reduceIte, hn2]
                            simp only [show ((0x0b : UInt8) == 0x0b) = true by decide,
                              ↓reduceIte, hn3]
                        · simp [ht3] at hd
                    · simp [ht1, ht2] at hd
            | false =>
              simp only [h04, Bool.false_eq_true, ↓reduceIte] at hd
              cases ha : decodeAtom op rest with
              | none => simp [ha] at hd
              | some pair =>
                rcases pair with ⟨instr, rNext⟩
                simp only [ha] at hd
                cases h2 : decodeInstrs rNext fuel with
                | none => simp [h2] at hd
                | some resNext =>
                  rcases resNext with ⟨more, t2, rEnd'⟩
                  simp only [h2] at hd
                  simp only [Option.some.injEq, Prod.mk.injEq] at hd
                  rcases hd with ⟨_, rfl, rfl⟩
                  obtain ⟨htOut, n1, hn1⟩ := decodeInstrs_to_skipSteps fuel d h2
                  refine ⟨htOut, 1 + n1, ?_⟩
                  have hs0 : skipStep (op :: rest) d = some (d, rNext) := by
                    simp [skipStep, hne0b, hne05, h02, h03, h04, ha]
                  rw [skipSteps_add 1 n1]
                  simp only [skipSteps, hs0, hn1]

private theorem skipStep_term_zero {op : UInt8} {rest : List UInt8}
    (ht : (op == 0x0b || op == 0x05) = true) :
    skipStep (op :: rest) 0 = none := by
  simp only [skipStep]
  by_cases h0b : (op == 0x0b) = true
  · simp [h0b]
  · have h05 : (op == 0x05) = true := by
      cases h1 : (op == 0x0b) <;> cases h2 : (op == 0x05) <;> simp_all
    simp [h0b, h05]

/-- If `skipSteps n 0 bs` lands at depth 0 on a terminator `term' :: rEnd'`, then any
    successful `decodeInstrs bs fuel` must end at that exact terminator and remainder. -/
theorem decodeInstrs_skipSteps_eq {bs rEnd rEnd' : List UInt8} {instrs : List Instr}
    {term term' : UInt8} {fuel n : Nat}
    (hd : decodeInstrs bs fuel = some (instrs, term, rEnd))
    (hs : skipSteps n 0 bs = some (0, term' :: rEnd'))
    (ht : (term' == 0x0b || term' == 0x05) = true) :
    term = term' ∧ rEnd = rEnd' := by
  obtain ⟨ht1, m, hm⟩ := decodeInstrs_to_skipSteps fuel 0 hd
  by_cases hlt : m < n
  · obtain ⟨k, hk⟩ : ∃ k, n = m + (k + 1) := ⟨n - m - 1, by omega⟩
    rw [hk, skipSteps_add m (k + 1), hm] at hs
    simp [skipSteps, skipStep_term_zero ht1] at hs
  · by_cases hgt : n < m
    · obtain ⟨k, hk⟩ : ∃ k, m = n + (k + 1) := ⟨m - n - 1, by omega⟩
      rw [hk, skipSteps_add n (k + 1), hs] at hm
      simp [skipSteps, skipStep_term_zero ht] at hm
    · have hmn : m = n := by omega
      subst hmn
      rw [hs] at hm
      simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq] at hm
      exact ⟨hm.2.1.symm, hm.2.2.symm⟩

end Wasm.Decode
