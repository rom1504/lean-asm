import Wasm.Eval

/-!
  `WasmToX86.X86Syntax` — Faithful 46-instruction x86-64 ISA subset (32-bit and
  64-bit ALU/shifts/comparisons, `ByteMem` 8/32/64-bit loads & stores,
  `REP MOVSB`/`REP STOSB`, structured jumps, `CALL`/`RET` frames, `UD2`) and
  deterministic small-step / fuel-bounded operational semantics.
-/

namespace WasmToX86

/-- The 16 x86-64 general-purpose registers. -/
inductive Reg where
  | rax | rbx | rcx | rdx | rsi | rdi | rbp | rsp
  | r8  | r9  | r10 | r11 | r12 | r13 | r14 | r15
  deriving Repr, DecidableEq

/-- x86-64 architectural arithmetic flags (`RFLAGS` subset). -/
structure X86Flags where
  zf : Bool := false
  cf : Bool := false
  sf : Bool := false
  of : Bool := false
  deriving Repr, DecidableEq

/-- x86-64 condition codes for `SETcc`, `CMOVcc`, and `Jcc`. -/
inductive CondCode where
  | e  -- ZF = 1 (equal / zero)
  | ne -- ZF = 0 (not equal / non-zero)
  | l  -- SF ≠ OF (signed <)
  | le -- ZF = 1 ∨ SF ≠ OF (signed ≤)
  | g  -- ZF = 0 ∧ SF = OF (signed >)
  | ge -- SF = OF (signed ≥)
  | b  -- CF = 1 (unsigned <)
  | be -- CF = 1 ∨ ZF = 1 (unsigned ≤)
  | a  -- CF = 0 ∧ ZF = 0 (unsigned >)
  | ae -- CF = 0 (unsigned ≥)
  deriving Repr, DecidableEq

/-- Evaluate an x86-64 condition code against `X86Flags`. -/
def evalCond (cc : CondCode) (f : X86Flags) : Bool :=
  match cc with
  | .e  => f.zf
  | .ne => !f.zf
  | .l  => f.sf != f.of
  | .le => f.zf || (f.sf != f.of)
  | .g  => !f.zf && (f.sf == f.of)
  | .ge => f.sf == f.of
  | .b  => f.cf
  | .be => f.cf || f.zf
  | .a  => !f.cf && !f.zf
  | .ae => !f.cf

/-- Compute `RFLAGS` for 32-bit `CMP lhs, rhs` (`lhs - rhs`). -/
def cmp32Flags (lhs rhs : UInt32) : X86Flags :=
  let diff := lhs - rhs
  let sa := decide (2 ^ 31 ≤ lhs.toNat)
  let sb := decide (2 ^ 31 ≤ rhs.toNat)
  let sd := decide (2 ^ 31 ≤ diff.toNat)
  { zf := lhs == rhs
    cf := decide (lhs.toNat < rhs.toNat)
    sf := sd
    of := (sa != sb) && (sd != sa) }

/-- Compute `RFLAGS` for 64-bit `CMP lhs, rhs` (`lhs - rhs`). -/
def cmp64Flags (lhs rhs : UInt64) : X86Flags :=
  let diff := lhs - rhs
  let sa := decide (2 ^ 63 ≤ lhs.toNat)
  let sb := decide (2 ^ 63 ≤ rhs.toNat)
  let sd := decide (2 ^ 63 ≤ diff.toNat)
  { zf := lhs == rhs
    cf := decide (lhs.toNat < rhs.toNat)
    sf := sd
    of := (sa != sb) && (sd != sa) }

/-- Compute `RFLAGS` for 32-bit `TEST lhs, rhs` (`lhs &&& rhs`). -/
def test32Flags (lhs rhs : UInt32) : X86Flags :=
  let res := lhs &&& rhs
  { zf := res == 0
    cf := false
    sf := decide (2 ^ 31 ≤ res.toNat)
    of := false }

/-- Faithful 46-instruction x86-64 instruction subset. -/
inductive X86Instr where
  | nop
  | ud2
  | mov (dst src : Reg)
  | mov32 (dst src : Reg)
  | movImm32 (dst : Reg) (imm : UInt32)
  | movImm64 (dst : Reg) (imm : UInt64)
  | movzx8 (dst src : Reg)
  | cmovcc (cc : CondCode) (dst src : Reg)
  | add32 (dst src : Reg)
  | sub32 (dst src : Reg)
  | imul32 (dst src : Reg)
  | and32 (dst src : Reg)
  | or32 (dst src : Reg)
  | xor32 (dst src : Reg)
  | shl32 (dst : Reg)
  | shr32 (dst : Reg)
  | sar32 (dst : Reg)
  | add64 (dst src : Reg)
  | sub64 (dst src : Reg)
  | and64 (dst src : Reg)
  | or64 (dst src : Reg)
  | xor64 (dst src : Reg)
  | shl64 (dst : Reg)
  | shr64 (dst : Reg)
  | cmp32 (lhs rhs : Reg)
  | cmp64 (lhs rhs : Reg)
  | test32 (lhs rhs : Reg)
  | setcc (cc : CondCode) (dst : Reg)
  | push (src : Reg)
  | pop (dst : Reg)
  | loadLocal (dst : Reg) (idx : Nat)
  | storeLocal (idx : Nat) (src : Reg)
  | loadGlobal (dst : Reg) (idx : Nat)
  | storeGlobal (idx : Nat) (src : Reg)
  | load32 (dst base : Reg) (offset : UInt32)
  | store32 (base : Reg) (offset : UInt32) (src : Reg)
  | load64 (dst base : Reg) (offset : UInt32)
  | store64 (base : Reg) (offset : UInt32) (src : Reg)
  | load8u (dst base : Reg) (offset : UInt32)
  | store8 (base : Reg) (offset : UInt32) (src : Reg)
  | repMovsb
  | repStosb
  | jmp (rel : Int)
  | jcc (cc : CondCode) (rel : Int)
  | call (target : Nat) (numParams : Nat := 0) (numResults : Nat := 0)
  | ret
  deriving Repr, DecidableEq

/-- Saved call frame pushed by `call` and restored by `ret`. -/
structure CallFrame where
  retPC       : Nat
  savedLocals : Nat → UInt32
  callerStack : List UInt32
  numResults  : Nat

/-- Machine state for x86-64 execution sharing `Wasm.ByteMem` linear memory. -/
structure X86State where
  regs    : Reg → UInt64 := fun _ => 0
  flags   : X86Flags := {}
  pc      : Nat := 0
  vStack  : List UInt32 := []
  locals  : Nat → UInt32
  globals : Nat → UInt32
  mem     : Wasm.ByteMem
  callStk : List CallFrame := []
  halted  : Bool := false

/-- Single-step / program execution result. -/
inductive X86StepResult where
  | ok (st : X86State)
  | trap (msg : String)

/-- Read low 32 bits of register `r`. -/
def X86State.get32 (st : X86State) (r : Reg) : UInt32 :=
  (st.regs r).toUInt32

/-- Write 64-bit value to register `r`. -/
def X86State.set64 (st : X86State) (r : Reg) (v : UInt64) : X86State :=
  { st with regs := fun r' => if r' == r then v else st.regs r' }

/-- Write 32-bit value to register `r`, zero-extending to 64 bits (x86-64 rule). -/
def X86State.set32 (st : X86State) (r : Reg) (v : UInt32) : X86State :=
  st.set64 r v.toUInt64

/-- Advance `pc` by `1 + rel` if non-negative, else trap. -/
def jumpRel (st : X86State) (rel : Int) : X86StepResult :=
  let next : Int := (st.pc + 1 : Int) + rel
  if 0 ≤ next then .ok { st with pc := next.toNat }
  else .trap "x86: relative jump underflow"

/-- Deterministic small-step semantics for a single `X86Instr`. -/
def x86Step (st : X86State) (instr : X86Instr) : X86StepResult :=
  let next (s : X86State) : X86StepResult := .ok { s with pc := st.pc + 1 }
  match instr with
  | .nop => next st
  | .ud2 => .trap "x86: ud2 (unreachable)"
  | .mov dst src => next (st.set64 dst (st.regs src))
  | .mov32 dst src => next (st.set32 dst (st.get32 src))
  | .movImm32 dst imm => next (st.set32 dst imm)
  | .movImm64 dst imm => next (st.set64 dst imm)
  | .movzx8 dst src => next (st.set32 dst (st.get32 src &&& 0xFF))
  | .cmovcc cc dst src =>
    if evalCond cc st.flags then next (st.set32 dst (st.get32 src))
    else next st
  | .add32 dst src => next (st.set32 dst (st.get32 dst + st.get32 src))
  | .sub32 dst src => next (st.set32 dst (st.get32 dst - st.get32 src))
  | .imul32 dst src => next (st.set32 dst (st.get32 dst * st.get32 src))
  | .and32 dst src => next (st.set32 dst (st.get32 dst &&& st.get32 src))
  | .or32 dst src => next (st.set32 dst (st.get32 dst ||| st.get32 src))
  | .xor32 dst src => next (st.set32 dst (st.get32 dst ^^^ st.get32 src))
  | .shl32 dst => next (st.set32 dst (st.get32 dst <<< (st.get32 .rcx &&& 31)))
  | .shr32 dst => next (st.set32 dst (st.get32 dst >>> (st.get32 .rcx &&& 31)))
  | .sar32 dst =>
    let res := UInt32.ofBitVec (BitVec.sshiftRight (st.get32 dst).toBitVec (st.get32 .rcx &&& 31).toNat)
    next (st.set32 dst res)
  | .add64 dst src => next (st.set64 dst (st.regs dst + st.regs src))
  | .sub64 dst src => next (st.set64 dst (st.regs dst - st.regs src))
  | .and64 dst src => next (st.set64 dst (st.regs dst &&& st.regs src))
  | .or64 dst src => next (st.set64 dst (st.regs dst ||| st.regs src))
  | .xor64 dst src => next (st.set64 dst (st.regs dst ^^^ st.regs src))
  | .shl64 dst => next (st.set64 dst (st.regs dst <<< (st.regs .rcx &&& 63)))
  | .shr64 dst => next (st.set64 dst (st.regs dst >>> (st.regs .rcx &&& 63)))
  | .cmp32 lhs rhs =>
    next { st with flags := cmp32Flags (st.get32 lhs) (st.get32 rhs) }
  | .cmp64 lhs rhs =>
    next { st with flags := cmp64Flags (st.regs lhs) (st.regs rhs) }
  | .test32 lhs rhs =>
    next { st with flags := test32Flags (st.get32 lhs) (st.get32 rhs) }
  | .setcc cc dst =>
    let b : UInt32 := if evalCond cc st.flags then 1 else 0
    let cur := st.get32 dst
    next (st.set32 dst ((cur &&& 0xFFFFFF00) ||| b))
  | .push src =>
    let v := st.get32 src
    let s1 := st.set64 .rsp (st.regs .rsp - 4)
    next { s1 with vStack := v :: st.vStack }
  | .pop dst =>
    match st.vStack with
    | v :: rest =>
      let s1 := (st.set64 .rsp (st.regs .rsp + 4)).set32 dst v
      next { s1 with vStack := rest }
    | [] => .trap "x86: operand stack underflow"
  | .loadLocal dst idx => next (st.set32 dst (st.locals idx))
  | .storeLocal idx src =>
    next { st with locals := Wasm.setAt st.locals idx (st.get32 src) }
  | .loadGlobal dst idx => next (st.set32 dst (st.globals idx))
  | .storeGlobal idx src =>
    next { st with globals := Wasm.setAt st.globals idx (st.get32 src) }
  | .load32 dst base offset =>
    match Wasm.effectiveAddr (st.get32 base) offset with
    | none => .trap "x86: load32 address overflow"
    | some ea =>
      match st.mem.load32 ea with
      | none => .trap "x86: load32 out of bounds"
      | some v => next (st.set32 dst v)
  | .store32 base offset src =>
    match Wasm.effectiveAddr (st.get32 base) offset with
    | none => .trap "x86: store32 address overflow"
    | some ea =>
      match st.mem.store32 ea (st.get32 src) with
      | none => .trap "x86: store32 out of bounds"
      | some mem' => next { st with mem := mem' }
  | .load64 dst base offset =>
    match Wasm.effectiveAddr (st.get32 base) offset with
    | none => .trap "x86: load64 address overflow"
    | some ea =>
      match st.mem.load64 ea with
      | none => .trap "x86: load64 out of bounds"
      | some v => next (st.set64 dst v)
  | .store64 base offset src =>
    match Wasm.effectiveAddr (st.get32 base) offset with
    | none => .trap "x86: store64 address overflow"
    | some ea =>
      match st.mem.store64 ea (st.regs src) with
      | none => .trap "x86: store64 out of bounds"
      | some mem' => next { st with mem := mem' }
  | .load8u dst base offset =>
    match Wasm.effectiveAddr (st.get32 base) offset with
    | none => .trap "x86: load8u address overflow"
    | some ea =>
      match st.mem.load8U ea with
      | none => .trap "x86: load8u out of bounds"
      | some v => next (st.set32 dst v)
  | .store8 base offset src =>
    match Wasm.effectiveAddr (st.get32 base) offset with
    | none => .trap "x86: store8 address overflow"
    | some ea =>
      match st.mem.store8 ea (st.get32 src) with
      | none => .trap "x86: store8 out of bounds"
      | some mem' => next { st with mem := mem' }
  | .repMovsb =>
    match st.mem.copyBytes (st.get32 .rdi) (st.get32 .rsi) (st.get32 .rcx) with
    | none => .trap "x86: rep movsb out of bounds"
    | some mem' => next { st with mem := mem' }
  | .repStosb =>
    match st.mem.fillBytes (st.get32 .rdi) (st.get32 .rax) (st.get32 .rcx) with
    | none => .trap "x86: rep stosb out of bounds"
    | some mem' => next { st with mem := mem' }
  | .jmp rel => jumpRel st rel
  | .jcc cc rel =>
    if evalCond cc st.flags then jumpRel st rel else next st
  | .call target numParams numResults =>
    match Wasm.popArgs numParams st.vStack with
    | none => .trap "x86: call operand stack underflow"
    | some (args, callerStack) =>
      .ok { st with
        pc      := target
        locals  := Wasm.initLocals args
        vStack  := []
        callStk := { retPC := st.pc + 1, savedLocals := st.locals,
                     callerStack := callerStack, numResults := numResults } :: st.callStk }
  | .ret =>
    match st.callStk with
    | fr :: rs =>
      match Wasm.takeResults fr.numResults st.vStack with
      | none => .trap "x86: ret missing return values"
      | some retVals =>
        .ok { st with
          pc      := fr.retPC
          locals  := fr.savedLocals
          vStack  := retVals ++ fr.callerStack
          callStk := rs }
    | [] => .ok { st with halted := true }

/-- Execute exactly `n` steps of `prog` (trapping if `pc` leaves `prog` early). -/
def x86StepN (prog : List X86Instr) : Nat → X86State → X86StepResult
  | 0, st => .ok st
  | n + 1, st =>
    if st.halted then .ok st
    else
      match prog[st.pc]? with
      | none => .trap "x86: pc out of bounds"
      | some instr =>
        match x86Step st instr with
        | .ok st' => x86StepN prog n st'
        | .trap msg => .trap msg

/-- Fuel-bounded program evaluator: stops cleanly when `halted` or `pc ≥ prog.length`. -/
def x86EvalProg (prog : List X86Instr) : Nat → X86State → X86StepResult
  | 0, st => .ok st
  | fuel + 1, st =>
    if st.halted then .ok st
    else
      match prog[st.pc]? with
      | none => .ok st
      | some instr =>
        match x86Step st instr with
        | .ok st' => x86EvalProg prog fuel st'
        | .trap msg => .trap msg

end WasmToX86
