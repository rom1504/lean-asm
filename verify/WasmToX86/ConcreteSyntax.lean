import WasmToX86.X86Syntax
import WasmToX86.Flags

/-!
  `WasmToX86.ConcreteSyntax` — Concrete `rsp`-addressed memory stack frames and
  `r13`-addressed locals frame machine model (`X86MemState`, `x86MemStep`,
  `x86MemStepN`, `x86MemEvalProg`) disjoint from the 2 GiB Wasm linear memory.
-/

namespace WasmToX86

/-- 2 GiB ceiling of Wasm32 linear memory. -/
def WASM_MEM_LIMIT : UInt64 := 0x80000000
/-- Concrete stack lower bound (4 GiB, strictly above 2 GiB Wasm linear memory). -/
def STACK_BASE     : UInt64 := 0x100000000
/-- Concrete initial `rsp` (4 GiB + 1 MiB, grows downward toward `STACK_BASE`). -/
def STACK_TOP      : UInt64 := 0x100100000
/-- Concrete `r13` locals frame base (4 GiB + 2 MiB, disjoint from operand stack). -/
def LOCALS_BASE    : UInt64 := 0x100200000

/-- Concrete x86-64 machine state with `rsp`-addressed operand stack and
    `r13`-addressed locals frame backed by `stkMem : UInt64 → UInt32`. -/
structure X86MemState where
  regs    : Reg → UInt64 := fun _ => 0
  flags   : X86Flags := {}
  pc      : Nat := 0
  stkMem  : UInt64 → UInt32 := fun _ => 0
  globals : Nat → UInt32
  mem     : Wasm.ByteMem
  halted  : Bool := false

inductive X86MemStepResult where
  | ok (st : X86MemState)
  | trap (msg : String)

def X86MemState.get32 (st : X86MemState) (r : Reg) : UInt32 :=
  (st.regs r).toUInt32

def X86MemState.set64 (st : X86MemState) (r : Reg) (v : UInt64) : X86MemState :=
  { st with regs := fun r' => if r' == r then v else st.regs r' }

def X86MemState.set32 (st : X86MemState) (r : Reg) (v : UInt32) : X86MemState :=
  st.set64 r v.toUInt64

def X86MemState.writeStk (st : X86MemState) (addr : UInt64) (v : UInt32) : X86MemState :=
  { st with stkMem := fun a => if a == addr then v else st.stkMem a }

def jumpRelMem (st : X86MemState) (rel : Int) : X86MemStepResult :=
  let next : Int := (st.pc + 1 : Int) + rel
  if 0 ≤ next then .ok { st with pc := next.toNat }
  else .trap "x86-mem: relative jump underflow"

/-- Deterministic small-step semantics on concrete `rsp`/`r13`-backed `X86MemState`. -/
def x86MemStep (st : X86MemState) (instr : X86Instr) : X86MemStepResult :=
  let next (s : X86MemState) : X86MemStepResult := .ok { s with pc := st.pc + 1 }
  match instr with
  | .nop => next st
  | .ud2 => .trap "x86-mem: ud2"
  | .mov dst src => next (st.set64 dst (st.regs src))
  | .mov32 dst src => next (st.set32 dst (st.get32 src))
  | .movImm32 dst imm => next (st.set32 dst imm)
  | .movImm64 dst imm => next (st.set64 dst imm)
  | .movzx8 dst src => next (st.set32 dst (st.get32 src &&& 0xFF))
  | .cmovcc cc dst src =>
    if evalCond cc st.flags then next (st.set32 dst (st.get32 src)) else next st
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
  | .cmp32 lhs rhs => next { st with flags := cmp32Flags (st.get32 lhs) (st.get32 rhs) }
  | .cmp64 lhs rhs => next { st with flags := cmp64Flags (st.regs lhs) (st.regs rhs) }
  | .test32 lhs rhs => next { st with flags := test32Flags (st.get32 lhs) (st.get32 rhs) }
  | .setcc cc dst =>
    let b : UInt32 := if evalCond cc st.flags then 1 else 0
    next (st.set32 dst ((st.get32 dst &&& 0xFFFFFF00) ||| b))
  | .push src =>
    let v := st.get32 src
    let rsp' := st.regs .rsp - 4
    next ((st.set64 .rsp rsp').writeStk rsp' v)
  | .pop dst =>
    let rsp := st.regs .rsp
    let v := st.stkMem rsp
    next ((st.set64 .rsp (rsp + 4)).set32 dst v)
  | .loadLocal dst idx =>
    let v := st.stkMem (st.regs .r13 + (idx * 4).toUInt64)
    next (st.set32 dst v)
  | .storeLocal idx src =>
    next (st.writeStk (st.regs .r13 + (idx * 4).toUInt64) (st.get32 src))
  | .loadGlobal dst idx => next (st.set32 dst (st.globals idx))
  | .storeGlobal idx src => next { st with globals := Wasm.setAt st.globals idx (st.get32 src) }
  | .load32 dst base offset =>
    match Wasm.effectiveAddr (st.get32 base) offset with
    | none => .trap "x86-mem: load32 overflow"
    | some ea => match st.mem.load32 ea with
      | none => .trap "x86-mem: load32 oob"
      | some v => next (st.set32 dst v)
  | .store32 base offset src =>
    match Wasm.effectiveAddr (st.get32 base) offset with
    | none => .trap "x86-mem: store32 overflow"
    | some ea => match st.mem.store32 ea (st.get32 src) with
      | none => .trap "x86-mem: store32 oob"
      | some mem' => next { st with mem := mem' }
  | .load64 dst base offset =>
    match Wasm.effectiveAddr (st.get32 base) offset with
    | none => .trap "x86-mem: load64 overflow"
    | some ea => match st.mem.load64 ea with
      | none => .trap "x86-mem: load64 oob"
      | some v => next (st.set64 dst v)
  | .store64 base offset src =>
    match Wasm.effectiveAddr (st.get32 base) offset with
    | none => .trap "x86-mem: store64 overflow"
    | some ea => match st.mem.store64 ea (st.regs src) with
      | none => .trap "x86-mem: store64 oob"
      | some mem' => next { st with mem := mem' }
  | .load8u dst base offset =>
    match Wasm.effectiveAddr (st.get32 base) offset with
    | none => .trap "x86-mem: load8u overflow"
    | some ea => match st.mem.load8U ea with
      | none => .trap "x86-mem: load8u oob"
      | some v => next (st.set32 dst v)
  | .store8 base offset src =>
    match Wasm.effectiveAddr (st.get32 base) offset with
    | none => .trap "x86-mem: store8 overflow"
    | some ea => match st.mem.store8 ea (st.get32 src) with
      | none => .trap "x86-mem: store8 oob"
      | some mem' => next { st with mem := mem' }
  | .repMovsb =>
    match st.mem.copyBytes (st.get32 .rdi) (st.get32 .rsi) (st.get32 .rcx) with
    | none => .trap "x86-mem: rep movsb oob"
    | some mem' => next { st with mem := mem' }
  | .repStosb =>
    match st.mem.fillBytes (st.get32 .rdi) (st.get32 .rax) (st.get32 .rcx) with
    | none => .trap "x86-mem: rep stosb oob"
    | some mem' => next { st with mem := mem' }
  | .jmp rel => jumpRelMem st rel
  | .jcc cc rel => if evalCond cc st.flags then jumpRelMem st rel else next st
  | .call _ _ _ => .trap "x86-mem: inter-procedural call handled at frame boundary"
  | .ret => .ok { st with halted := true }

def x86MemStepN (prog : List X86Instr) : Nat → X86MemState → X86MemStepResult
  | 0, st => .ok st
  | n + 1, st =>
    if st.halted then .ok st
    else match prog[st.pc]? with
      | none => .trap "x86-mem: pc out of bounds"
      | some instr => match x86MemStep st instr with
        | .ok st' => x86MemStepN prog n st'
        | .trap msg => .trap msg

def x86MemEvalProg (prog : List X86Instr) : Nat → X86MemState → X86MemStepResult
  | 0, st => .ok st
  | fuel + 1, st =>
    if st.halted then .ok st
    else match prog[st.pc]? with
      | none => .ok st
      | some instr => match x86MemStep st instr with
        | .ok st' => x86MemEvalProg prog fuel st'
        | .trap msg => .trap msg

/-- Register discipline: scratch operands never alias `rsp` or `r13`. -/
def isScratchReg (r : Reg) : Prop := r ≠ .rsp ∧ r ≠ .r13

/-- Intra-frame register and local-index validity predicate for concrete stack lowering. -/
def InstrValidFrame (localsCap : Nat) : X86Instr → Prop
  | .nop | .ud2 | .repMovsb | .repStosb | .jmp _ | .jcc _ _ => True
  | .mov d s | .mov32 d s | .movzx8 d s | .cmovcc _ d s
  | .add32 d s | .sub32 d s | .imul32 d s | .and32 d s | .or32 d s | .xor32 d s
  | .add64 d s | .sub64 d s | .and64 d s | .or64 d s | .xor64 d s
  | .cmp32 d s | .cmp64 d s | .test32 d s
  | .load32 d s _ | .load64 d s _ | .load8u d s _
  | .store32 d _ s | .store64 d _ s | .store8 d _ s => isScratchReg d ∧ isScratchReg s
  | .movImm32 d _ | .movImm64 d _ | .shl32 d | .shr32 d | .sar32 d
  | .shl64 d | .shr64 d | .setcc _ d | .push d | .pop d
  | .loadGlobal d _ | .storeGlobal _ d => isScratchReg d
  | .loadLocal d idx | .storeLocal idx d => isScratchReg d ∧ idx < localsCap
  | .call _ _ _ | .ret => False

/-- Refinement invariant relating abstract `X86State` to concrete `rsp`/`r13`-backed `X86MemState`. -/
structure StackRefines (stackBase stackTop : UInt64) (localsCap : Nat)
    (xs : X86State) (ms : X86MemState) : Prop where
  aboveWasm   : WASM_MEM_LIMIT.toNat ≤ stackBase.toNat
  stackOrder  : stackBase.toNat ≤ stackTop.toNat
  localsDisj  : stackTop.toNat ≤ (ms.regs .r13).toNat
  localsBound : (ms.regs .r13).toNat + localsCap * 4 < 2 ^ 64
  depthOk     : xs.vStack.length * 4 ≤ stackTop.toNat - stackBase.toNat
  rspEq       : (ms.regs .rsp).toNat = stackTop.toNat - xs.vStack.length * 4
  stackMemEq  : ∀ (i : Nat) (h : i < xs.vStack.length),
                  ms.stkMem (ms.regs .rsp + (i * 4).toUInt64) = xs.vStack[i]
  localsMemEq : ∀ idx, idx < localsCap →
                  ms.stkMem (ms.regs .r13 + (idx * 4).toUInt64) = xs.locals idx
  regsEq      : ∀ r, r ≠ .rsp → r ≠ .r13 → ms.regs r = xs.regs r
  flagsEq     : ms.flags = xs.flags
  pcEq        : ms.pc = xs.pc
  globalsEq   : ms.globals = xs.globals
  memEq       : ms.mem = xs.mem
  haltedEq    : ms.halted = xs.halted

/-- Construct an initial concrete `rsp`/`r13`-backed `X86MemState` from Wasm arguments. -/
def initConcreteState (args : List UInt32) (globals : Nat → UInt32) (mem : Wasm.ByteMem) :
    X86MemState :=
  { regs := fun r =>
      if r == .rsp then STACK_TOP
      else if r == .r13 then LOCALS_BASE
      else 0
    stkMem := fun a =>
      if LOCALS_BASE.toNat ≤ a.toNat ∧ (a.toNat - LOCALS_BASE.toNat) % 4 = 0 then
        Wasm.initLocals args ((a.toNat - LOCALS_BASE.toNat) / 4)
      else 0
    globals := globals
    mem := mem }

theorem u64_add_toNat_of_lt {a : UInt64} {k : Nat} (hk : a.toNat + k < 2 ^ 64) :
    (a + k.toUInt64).toNat = a.toNat + k := by
  have hk' : k.toUInt64.toNat = k := by
    change k % 2 ^ 64 = k; exact Nat.mod_eq_of_lt (by omega)
  rw [UInt64.toNat_add, hk', Nat.mod_eq_of_lt hk]

/-- Bridge from `x86MemStepN` to fuel-bounded `x86MemEvalProg`. -/
theorem x86MemEvalProg_of_stepN (prog : List X86Instr) (n fuel : Nat) (ms ms' : X86MemState)
    (hrun : x86MemStepN prog n ms = .ok ms')
    (hdone : ms'.halted = true ∨ prog[ms'.pc]? = none) (hfuel : n ≤ fuel) :
    x86MemEvalProg prog fuel ms = .ok ms' := by
  induction n generalizing ms fuel with
  | zero =>
    simp only [x86MemStepN, X86MemStepResult.ok.injEq] at hrun; subst hrun
    cases fuel with
    | zero => rfl
    | succ f =>
      unfold x86MemEvalProg
      rcases hdone with hh | hnone
      · simp [hh]
      · by_cases hh : ms.halted = true <;> simp [hh, hnone]
  | succ k ih =>
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    unfold x86MemStepN at hrun; unfold x86MemEvalProg
    by_cases hh : ms.halted = true
    · simp only [hh, ↓reduceIte, X86MemStepResult.ok.injEq] at hrun ⊢; exact hrun
    · simp only [hh] at hrun ⊢
      cases hget : prog[ms.pc]? with
      | none => simp [hget] at hrun
      | some instr =>
        simp only [hget] at hrun ⊢
        cases hstep : x86MemStep ms instr with
        | trap _ => simp [hstep] at hrun
        | ok ms1 =>
          simp only [hstep] at hrun ⊢
          exact ih f ms1 hrun (by omega)

/-- The initial concrete `rsp`/`r13` state refines the initial abstract `X86State`. -/
theorem initConcreteState_refines (args : List UInt32) (globals : Nat → UInt32) (mem : Wasm.ByteMem)
    (cap : Nat) (hcap : cap < 2 ^ 30) :
    StackRefines STACK_BASE STACK_TOP cap
      { locals := Wasm.initLocals args, globals := globals, mem := mem }
      (initConcreteState args globals mem) := by
  refine ⟨by decide, by decide, by simp [initConcreteState]; decide, ?_,
    by simp, by simp [initConcreteState],
    fun i hi => by simp at hi, ?_, ?_, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [initConcreteState, show (Reg.r13 == Reg.rsp) = false from rfl,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    have hlb : LOCALS_BASE.toNat = 0x100200000 := by decide
    omega
  · intro idx hidx
    simp only [initConcreteState, show (Reg.r13 == Reg.rsp) = false from rfl,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    have hlb : LOCALS_BASE.toNat = 0x100200000 := by decide
    have hadd : (LOCALS_BASE + (idx * 4).toUInt64).toNat = LOCALS_BASE.toNat + idx * 4 :=
      u64_add_toNat_of_lt (by omega)
    rw [hadd]
    have hge : LOCALS_BASE.toNat ≤ LOCALS_BASE.toNat + idx * 4 := by omega
    have hmod : (LOCALS_BASE.toNat + idx * 4 - LOCALS_BASE.toNat) % 4 = 0 := by omega
    have hdiv : (LOCALS_BASE.toNat + idx * 4 - LOCALS_BASE.toNat) / 4 = idx := by omega
    simp only [hge, hmod, hdiv, and_self, ↓reduceIte]
  · intro r h1 h2
    simp only [initConcreteState, beq_false_of_ne h1, beq_false_of_ne h2, Bool.false_eq_true, ↓reduceIte]

end WasmToX86
