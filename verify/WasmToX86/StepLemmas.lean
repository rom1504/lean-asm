import WasmToX86.X86Syntax
import WasmToX86.Compiler
import WasmToX86.Flags

/-!
  `WasmToX86.StepLemmas` — `StateRel` and reusable multi-step x86-64 simulation
  lemmas for 32-bit compiled instruction patterns (ALU, shifts, comparisons,
  `select`, `eqz`, loads/stores, locals/globals).
-/

namespace WasmToX86

/-- State correspondence between Wasm32 `ByteState` and x86-64 `X86State`. -/
structure StateRel (ws : Wasm.ByteState) (xs : X86State) : Prop where
  notHalted : xs.halted = false
  stackEq   : xs.vStack = ws.stack
  localsEq  : xs.locals = ws.locals
  globalsEq : xs.globals = ws.globals
  memEq     : xs.mem = ws.mem

theorem get32_set32_self (st : X86State) (r : Reg) (v : UInt32) :
    (st.set32 r v).get32 r = v := by
  simp [X86State.set32, X86State.set64, X86State.get32]

theorem step1 {prog : List X86Instr} {st st' : X86State} {instr : X86Instr}
    (hnh : st.halted = false) (hget : prog[st.pc]? = some instr)
    (hstep : x86Step st instr = .ok st') :
    x86StepN prog 1 st = .ok st' := by
  simp [x86StepN, hnh, hget, hstep]

private theorem reg_rcx_rax : (Reg.rcx == Reg.rax) = false := rfl
private theorem reg_rcx_rdx : (Reg.rcx == Reg.rdx) = false := rfl
private theorem reg_rcx_rsp : (Reg.rcx == Reg.rsp) = false := rfl
private theorem reg_rdx_rax : (Reg.rdx == Reg.rax) = false := rfl
private theorem reg_rdx_rsp : (Reg.rdx == Reg.rsp) = false := rfl

theorem step_emitCmp (prog : List X86Instr) (base : Nat) (cc : CondCode)
    (xs : X86State) (a b : UInt32) (rest : List UInt32)
    (hcode : CodeAt prog base (emitCmp cc))
    (hnh : xs.halted = false) (hpc : xs.pc = base) (hstk : xs.vStack = b :: a :: rest) :
    ∃ xs', x86StepN prog 6 xs = .ok xs' ∧
      xs'.pc = base + 6 ∧ xs'.halted = false ∧
      xs'.vStack = Wasm.boolToU32 (evalCond cc (cmp32Flags a b)) :: rest ∧
      xs'.locals = xs.locals ∧ xs'.globals = xs.globals ∧ xs'.mem = xs.mem ∧
      xs'.callStk = xs.callStk := by
  have h0 : prog[base]? = some (.pop .rcx) := by simpa [emitCmp] using hcode 0 (by simp [emitCmp])
  have h1 : prog[base + 1]? = some (.pop .rax) := by simpa [emitCmp] using hcode 1 (by simp [emitCmp])
  have h2 : prog[base + 1 + 1]? = some (.cmp32 .rax .rcx) := by simpa [emitCmp, Nat.add_assoc] using hcode 2 (by simp [emitCmp])
  have h3 : prog[base + 1 + 1 + 1]? = some (.setcc cc .rax) := by simpa [emitCmp, Nat.add_assoc] using hcode 3 (by simp [emitCmp])
  have h4 : prog[base + 1 + 1 + 1 + 1]? = some (.movzx8 .rax .rax) := by simpa [emitCmp, Nat.add_assoc] using hcode 4 (by simp [emitCmp])
  have h5 : prog[base + 1 + 1 + 1 + 1 + 1]? = some (.push .rax) := by simpa [emitCmp, Nat.add_assoc] using hcode 5 (by simp [emitCmp])
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  case refine_2 =>
    simp only [x86StepN, x86Step, X86State.set32, X86State.set64, hnh, hpc, hstk, h0, h1, h2, h3, h4, h5,
      Bool.false_eq_true, ↓reduceIte]; rfl
  · rfl
  · rfl
  · simp only [X86State.get32, u32_toUInt64_toUInt32, beq_self_eq_true, ↓reduceIte,
      reg_rcx_rax, reg_rcx_rsp, Bool.false_eq_true, u32_setcc_movzx]
  all_goals rfl

private theorem x86Step_pop (st : X86State) (dst : Reg) :
    x86Step st (.pop dst) =
      match st.vStack with
      | v :: rest => .ok { (st.set64 .rsp (st.regs .rsp + 4)).set32 dst v with vStack := rest, pc := st.pc + 1 }
      | [] => .trap "x86: operand stack underflow" := rfl

private theorem x86Step_push (st : X86State) (src : Reg) :
    x86Step st (.push src) = .ok { st.set64 .rsp (st.regs .rsp - 4) with vStack := st.get32 src :: st.vStack, pc := st.pc + 1 } := rfl

theorem step_emitBinOp (prog : List X86Instr) (base : Nat)
    (op : Reg → Reg → X86Instr) (fn : UInt32 → UInt32 → UInt32)
    (hop : ∀ st, x86Step st (op .rax .rcx) =
      .ok { st.set32 .rax (fn (st.get32 .rax) (st.get32 .rcx)) with pc := st.pc + 1 })
    (xs : X86State) (a b : UInt32) (rest : List UInt32)
    (hcode : CodeAt prog base (emitBinOp op))
    (hnh : xs.halted = false) (hpc : xs.pc = base) (hstk : xs.vStack = b :: a :: rest) :
    ∃ xs', x86StepN prog 4 xs = .ok xs' ∧
      xs'.pc = base + 4 ∧ xs'.halted = false ∧
      xs'.vStack = fn a b :: rest ∧
      xs'.locals = xs.locals ∧ xs'.globals = xs.globals ∧ xs'.mem = xs.mem ∧
      xs'.callStk = xs.callStk := by
  have h0 : prog[base]? = some (.pop .rcx) := by simpa [emitBinOp] using hcode 0 (by simp [emitBinOp])
  have h1 : prog[base + 1]? = some (.pop .rax) := by simpa [emitBinOp] using hcode 1 (by simp [emitBinOp])
  have h2 : prog[base + 1 + 1]? = some (op .rax .rcx) := by simpa [emitBinOp, Nat.add_assoc] using hcode 2 (by simp [emitBinOp])
  have h3 : prog[base + 1 + 1 + 1]? = some (.push .rax) := by simpa [emitBinOp, Nat.add_assoc] using hcode 3 (by simp [emitBinOp])
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  case refine_2 =>
    simp only [x86StepN, hnh, hpc, h0, Bool.false_eq_true, ↓reduceIte,
      x86Step_pop, hstk, X86State.set32, X86State.set64, h1, h2, hop, h3, x86Step_push]; rfl
  · rfl
  · rfl
  · simp only [X86State.get32, u32_toUInt64_toUInt32, beq_self_eq_true, ↓reduceIte,
      reg_rcx_rax, reg_rcx_rsp, Bool.false_eq_true]
  all_goals rfl

theorem step_emitShift (prog : List X86Instr) (base : Nat)
    (op : Reg → X86Instr) (fn : UInt32 → UInt32 → UInt32)
    (hop : ∀ st, x86Step st (op .rax) =
      .ok { st.set32 .rax (fn (st.get32 .rax) (st.get32 .rcx)) with pc := st.pc + 1 })
    (xs : X86State) (a b : UInt32) (rest : List UInt32)
    (hcode : CodeAt prog base (emitShift op))
    (hnh : xs.halted = false) (hpc : xs.pc = base) (hstk : xs.vStack = b :: a :: rest) :
    ∃ xs', x86StepN prog 4 xs = .ok xs' ∧
      xs'.pc = base + 4 ∧ xs'.halted = false ∧
      xs'.vStack = fn a b :: rest ∧
      xs'.locals = xs.locals ∧ xs'.globals = xs.globals ∧ xs'.mem = xs.mem ∧
      xs'.callStk = xs.callStk := by
  have h0 : prog[base]? = some (.pop .rcx) := by simpa [emitShift] using hcode 0 (by simp [emitShift])
  have h1 : prog[base + 1]? = some (.pop .rax) := by simpa [emitShift] using hcode 1 (by simp [emitShift])
  have h2 : prog[base + 1 + 1]? = some (op .rax) := by simpa [emitShift, Nat.add_assoc] using hcode 2 (by simp [emitShift])
  have h3 : prog[base + 1 + 1 + 1]? = some (.push .rax) := by simpa [emitShift, Nat.add_assoc] using hcode 3 (by simp [emitShift])
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  case refine_2 =>
    simp only [x86StepN, hnh, hpc, h0, Bool.false_eq_true, ↓reduceIte,
      x86Step_pop, hstk, X86State.set32, X86State.set64, h1, h2, hop, h3, x86Step_push]; rfl
  · rfl
  · rfl
  · simp only [X86State.get32, u32_toUInt64_toUInt32, beq_self_eq_true, ↓reduceIte,
      reg_rcx_rax, reg_rcx_rsp, Bool.false_eq_true]
  all_goals rfl

theorem step_select (prog : List X86Instr) (base : Nat)
    (xs : X86State) (c v2 v1 : UInt32) (rest : List UInt32)
    (hcode : CodeAt prog base [.pop .rcx, .pop .rdx, .pop .rax, .test32 .rcx .rcx, .cmovcc .e .rax .rdx, .push .rax])
    (hnh : xs.halted = false) (hpc : xs.pc = base) (hstk : xs.vStack = c :: v2 :: v1 :: rest) :
    ∃ xs', x86StepN prog 6 xs = .ok xs' ∧
      xs'.pc = base + 6 ∧ xs'.halted = false ∧
      xs'.vStack = (if c != 0 then v1 else v2) :: rest ∧
      xs'.locals = xs.locals ∧ xs'.globals = xs.globals ∧ xs'.mem = xs.mem ∧
      xs'.callStk = xs.callStk := by
  have h0 : prog[base]? = some (.pop .rcx) := by simpa using hcode 0 (by decide)
  have h1 : prog[base + 1]? = some (.pop .rdx) := hcode 1 (by decide)
  have h2 : prog[base + 1 + 1]? = some (.pop .rax) := by simpa [Nat.add_assoc] using hcode 2 (by decide)
  have h3 : prog[base + 1 + 1 + 1]? = some (.test32 .rcx .rcx) := by simpa [Nat.add_assoc] using hcode 3 (by decide)
  have h4 : prog[base + 1 + 1 + 1 + 1]? = some (.cmovcc .e .rax .rdx) := by simpa [Nat.add_assoc] using hcode 4 (by decide)
  have h5 : prog[base + 1 + 1 + 1 + 1 + 1]? = some (.push .rax) := by simpa [Nat.add_assoc] using hcode 5 (by decide)
  by_cases hc : c == 0
  · have hcne : (c != 0) = false := by simp [bne, hc]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    case refine_2 =>
      simp only [x86StepN, x86Step, X86State.set32, X86State.set64, X86State.get32,
        u32_toUInt64_toUInt32, hnh, hpc, hstk, h0, h1, h2, h3, h4, h5,
        Bool.false_eq_true, ↓reduceIte, evalCond, test32Flags, u32_and_self,
        beq_self_eq_true, reg_rcx_rax, reg_rcx_rdx, reg_rcx_rsp, hc]; rfl
    · rfl
    · rfl
    · simp only [hcne, Bool.false_eq_true, ↓reduceIte, u32_toUInt64_toUInt32, reg_rdx_rax, reg_rdx_rsp]
    all_goals rfl
  · have hcf : (c == 0) = false := Bool.eq_false_iff.mpr hc
    have hcne : (c != 0) = true := by simp [bne, hcf]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    case refine_2 =>
      simp only [x86StepN, x86Step, X86State.set32, X86State.set64, X86State.get32,
        u32_toUInt64_toUInt32, hnh, hpc, hstk, h0, h1, h2, h3, h4, h5,
        Bool.false_eq_true, ↓reduceIte, evalCond, test32Flags, u32_and_self,
        beq_self_eq_true, reg_rcx_rax, reg_rcx_rdx, reg_rcx_rsp, hcf]; rfl
    · rfl
    · rfl
    · simp only [hcne, ↓reduceIte]
    all_goals rfl

theorem step_i32Eqz (prog : List X86Instr) (base : Nat)
    (xs : X86State) (a : UInt32) (rest : List UInt32)
    (hcode : CodeAt prog base [.pop .rax, .test32 .rax .rax, .setcc .e .rax, .movzx8 .rax .rax, .push .rax])
    (hnh : xs.halted = false) (hpc : xs.pc = base) (hstk : xs.vStack = a :: rest) :
    ∃ xs', x86StepN prog 5 xs = .ok xs' ∧
      xs'.pc = base + 5 ∧ xs'.halted = false ∧
      xs'.vStack = Wasm.boolToU32 (a == 0) :: rest ∧
      xs'.locals = xs.locals ∧ xs'.globals = xs.globals ∧ xs'.mem = xs.mem ∧
      xs'.callStk = xs.callStk := by
  have h0 : prog[base]? = some (.pop .rax) := by simpa using hcode 0 (by decide)
  have h1 : prog[base + 1]? = some (.test32 .rax .rax) := hcode 1 (by decide)
  have h2 : prog[base + 1 + 1]? = some (.setcc .e .rax) := by simpa [Nat.add_assoc] using hcode 2 (by decide)
  have h3 : prog[base + 1 + 1 + 1]? = some (.movzx8 .rax .rax) := by simpa [Nat.add_assoc] using hcode 3 (by decide)
  have h4 : prog[base + 1 + 1 + 1 + 1]? = some (.push .rax) := by simpa [Nat.add_assoc] using hcode 4 (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  case refine_2 =>
    simp only [x86StepN, x86Step, X86State.set32, X86State.set64, hnh, hpc, hstk, h0, h1, h2, h3, h4,
      Bool.false_eq_true, ↓reduceIte]; rfl
  · rfl
  · rfl
  · simp only [evalCond, test32Flags, u32_and_self, X86State.get32, u32_toUInt64_toUInt32,
      beq_self_eq_true, ↓reduceIte, u32_setcc_movzx]
  all_goals rfl

theorem step_pushVal (prog : List X86Instr) (base : Nat) (instr : X86Instr) (v : UInt32)
    (xs : X86State)
    (hop : x86Step xs instr = .ok { xs.set32 .rax v with pc := xs.pc + 1 })
    (hcode : CodeAt prog base [instr, .push .rax])
    (hnh : xs.halted = false) (hpc : xs.pc = base) :
    ∃ xs', x86StepN prog 2 xs = .ok xs' ∧
      xs'.pc = base + 2 ∧ xs'.halted = false ∧
      xs'.vStack = v :: xs.vStack ∧
      xs'.locals = xs.locals ∧ xs'.globals = xs.globals ∧ xs'.mem = xs.mem ∧
      xs'.callStk = xs.callStk := by
  have h0 : prog[base]? = some instr := by simpa using hcode 0 (by simp)
  have h1 : prog[base + 1]? = some (.push .rax) := by simpa using hcode 1 (by simp)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  case refine_2 =>
    simp only [x86StepN, hnh, hpc, h0, Bool.false_eq_true, ↓reduceIte,
      hop, X86State.set32, X86State.set64, h1, x86Step_push]; rfl
  · rfl
  · rfl
  · simp only [X86State.get32, u32_toUInt64_toUInt32, beq_self_eq_true, ↓reduceIte]
  all_goals rfl

theorem step_load32 (prog : List X86Instr) (base : Nat) (offset : UInt32)
    (xs : X86State) (baddr ea v : UInt32) (rest : List UInt32)
    (hcode : CodeAt prog base [.pop .rax, .load32 .rax .rax offset, .push .rax])
    (hnh : xs.halted = false) (hpc : xs.pc = base) (hstk : xs.vStack = baddr :: rest)
    (hea : Wasm.effectiveAddr baddr offset = some ea) (hld : xs.mem.load32 ea = some v) :
    ∃ xs', x86StepN prog 3 xs = .ok xs' ∧
      xs'.pc = base + 3 ∧ xs'.halted = false ∧
      xs'.vStack = v :: rest ∧
      xs'.locals = xs.locals ∧ xs'.globals = xs.globals ∧ xs'.mem = xs.mem ∧
      xs'.callStk = xs.callStk := by
  have h0 : prog[base]? = some (.pop .rax) := by simpa using hcode 0 (by simp)
  have h1 : prog[base + 1]? = some (.load32 .rax .rax offset) := by simpa using hcode 1 (by simp)
  have h2 : prog[base + 1 + 1]? = some (.push .rax) := by simpa [Nat.add_assoc] using hcode 2 (by simp)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  case refine_2 =>
    simp only [x86StepN, x86Step, X86State.set32, X86State.set64, X86State.get32,
      u32_toUInt64_toUInt32, beq_self_eq_true, hnh, hpc, hstk, h0, h1, h2,
      hea, hld, Bool.false_eq_true, ↓reduceIte]; rfl
  all_goals rfl

theorem step_load8u (prog : List X86Instr) (base : Nat) (offset : UInt32)
    (xs : X86State) (baddr ea v : UInt32) (rest : List UInt32)
    (hcode : CodeAt prog base [.pop .rax, .load8u .rax .rax offset, .push .rax])
    (hnh : xs.halted = false) (hpc : xs.pc = base) (hstk : xs.vStack = baddr :: rest)
    (hea : Wasm.effectiveAddr baddr offset = some ea) (hld : xs.mem.load8U ea = some v) :
    ∃ xs', x86StepN prog 3 xs = .ok xs' ∧
      xs'.pc = base + 3 ∧ xs'.halted = false ∧
      xs'.vStack = v :: rest ∧
      xs'.locals = xs.locals ∧ xs'.globals = xs.globals ∧ xs'.mem = xs.mem ∧
      xs'.callStk = xs.callStk := by
  have h0 : prog[base]? = some (.pop .rax) := by simpa using hcode 0 (by simp)
  have h1 : prog[base + 1]? = some (.load8u .rax .rax offset) := by simpa using hcode 1 (by simp)
  have h2 : prog[base + 1 + 1]? = some (.push .rax) := by simpa [Nat.add_assoc] using hcode 2 (by simp)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  case refine_2 =>
    simp only [x86StepN, x86Step, X86State.set32, X86State.set64, X86State.get32,
      u32_toUInt64_toUInt32, beq_self_eq_true, hnh, hpc, hstk, h0, h1, h2,
      hea, hld, Bool.false_eq_true, ↓reduceIte]; rfl
  all_goals rfl

theorem step_store32 (prog : List X86Instr) (base : Nat) (offset : UInt32)
    (xs : X86State) (val baddr ea : UInt32) (rest : List UInt32) (mem' : Wasm.ByteMem)
    (hcode : CodeAt prog base [.pop .rdx, .pop .rax, .store32 .rax offset .rdx])
    (hnh : xs.halted = false) (hpc : xs.pc = base) (hstk : xs.vStack = val :: baddr :: rest)
    (hea : Wasm.effectiveAddr baddr offset = some ea) (hst : xs.mem.store32 ea val = some mem') :
    ∃ xs', x86StepN prog 3 xs = .ok xs' ∧
      xs'.pc = base + 3 ∧ xs'.halted = false ∧
      xs'.vStack = rest ∧
      xs'.locals = xs.locals ∧ xs'.globals = xs.globals ∧ xs'.mem = mem' ∧
      xs'.callStk = xs.callStk := by
  have h0 : prog[base]? = some (.pop .rdx) := by simpa using hcode 0 (by simp)
  have h1 : prog[base + 1]? = some (.pop .rax) := by simpa using hcode 1 (by simp)
  have h2 : prog[base + 1 + 1]? = some (.store32 .rax offset .rdx) := by simpa [Nat.add_assoc] using hcode 2 (by simp)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  case refine_2 =>
    simp only [x86StepN, x86Step, X86State.set32, X86State.set64, X86State.get32,
      u32_toUInt64_toUInt32, beq_self_eq_true, reg_rdx_rax, reg_rdx_rsp,
      hnh, hpc, hstk, h0, h1, h2, hea, hst, Bool.false_eq_true, ↓reduceIte]; rfl
  all_goals rfl

theorem step_store8 (prog : List X86Instr) (base : Nat) (offset : UInt32)
    (xs : X86State) (val baddr ea : UInt32) (rest : List UInt32) (mem' : Wasm.ByteMem)
    (hcode : CodeAt prog base [.pop .rdx, .pop .rax, .store8 .rax offset .rdx])
    (hnh : xs.halted = false) (hpc : xs.pc = base) (hstk : xs.vStack = val :: baddr :: rest)
    (hea : Wasm.effectiveAddr baddr offset = some ea) (hst : xs.mem.store8 ea val = some mem') :
    ∃ xs', x86StepN prog 3 xs = .ok xs' ∧
      xs'.pc = base + 3 ∧ xs'.halted = false ∧
      xs'.vStack = rest ∧
      xs'.locals = xs.locals ∧ xs'.globals = xs.globals ∧ xs'.mem = mem' ∧
      xs'.callStk = xs.callStk := by
  have h0 : prog[base]? = some (.pop .rdx) := by simpa using hcode 0 (by simp)
  have h1 : prog[base + 1]? = some (.pop .rax) := by simpa using hcode 1 (by simp)
  have h2 : prog[base + 1 + 1]? = some (.store8 .rax offset .rdx) := by simpa [Nat.add_assoc] using hcode 2 (by simp)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  case refine_2 =>
    simp only [x86StepN, x86Step, X86State.set32, X86State.set64, X86State.get32,
      u32_toUInt64_toUInt32, beq_self_eq_true, reg_rdx_rax, reg_rdx_rsp,
      hnh, hpc, hstk, h0, h1, h2, hea, hst, Bool.false_eq_true, ↓reduceIte]; rfl
  all_goals rfl

theorem step_localSet (prog : List X86Instr) (base idx : Nat)
    (xs : X86State) (v : UInt32) (rest : List UInt32)
    (hcode : CodeAt prog base [.pop .rax, .storeLocal idx .rax])
    (hnh : xs.halted = false) (hpc : xs.pc = base) (hstk : xs.vStack = v :: rest) :
    ∃ xs', x86StepN prog 2 xs = .ok xs' ∧
      xs'.pc = base + 2 ∧ xs'.halted = false ∧ xs'.vStack = rest ∧
      xs'.locals = Wasm.setAt xs.locals idx v ∧ xs'.globals = xs.globals ∧ xs'.mem = xs.mem ∧
      xs'.callStk = xs.callStk := by
  have h0 : prog[base]? = some (.pop .rax) := by simpa using hcode 0 (by simp)
  have h1 : prog[base + 1]? = some (.storeLocal idx .rax) := by simpa using hcode 1 (by simp)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  case refine_2 =>
    simp only [x86StepN, x86Step, X86State.set32, X86State.set64, hnh, hpc, hstk, h0, h1,
      Bool.false_eq_true, ↓reduceIte]; rfl
  · rfl
  · rfl
  · rfl
  · simp [X86State.get32]
  all_goals rfl

theorem step_localTee (prog : List X86Instr) (base idx : Nat)
    (xs : X86State) (v : UInt32) (rest : List UInt32)
    (hcode : CodeAt prog base [.pop .rax, .storeLocal idx .rax, .push .rax])
    (hnh : xs.halted = false) (hpc : xs.pc = base) (hstk : xs.vStack = v :: rest) :
    ∃ xs', x86StepN prog 3 xs = .ok xs' ∧
      xs'.pc = base + 3 ∧ xs'.halted = false ∧ xs'.vStack = v :: rest ∧
      xs'.locals = Wasm.setAt xs.locals idx v ∧ xs'.globals = xs.globals ∧ xs'.mem = xs.mem ∧
      xs'.callStk = xs.callStk := by
  have h0 : prog[base]? = some (.pop .rax) := by simpa using hcode 0 (by simp)
  have h1 : prog[base + 1]? = some (.storeLocal idx .rax) := by simpa using hcode 1 (by simp)
  have h2 : prog[base + 1 + 1]? = some (.push .rax) := by simpa [Nat.add_assoc] using hcode 2 (by simp)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  case refine_2 =>
    simp only [x86StepN, x86Step, X86State.set32, X86State.set64, hnh, hpc, hstk, h0, h1, h2,
      Bool.false_eq_true, ↓reduceIte]; rfl
  · rfl
  · rfl
  · simp [X86State.get32]
  · simp [X86State.get32]
  all_goals rfl

theorem step_globalSet (prog : List X86Instr) (base idx : Nat)
    (xs : X86State) (v : UInt32) (rest : List UInt32)
    (hcode : CodeAt prog base [.pop .rax, .storeGlobal idx .rax])
    (hnh : xs.halted = false) (hpc : xs.pc = base) (hstk : xs.vStack = v :: rest) :
    ∃ xs', x86StepN prog 2 xs = .ok xs' ∧
      xs'.pc = base + 2 ∧ xs'.halted = false ∧ xs'.vStack = rest ∧
      xs'.locals = xs.locals ∧ xs'.globals = Wasm.setAt xs.globals idx v ∧ xs'.mem = xs.mem ∧
      xs'.callStk = xs.callStk := by
  have h0 : prog[base]? = some (.pop .rax) := by simpa using hcode 0 (by simp)
  have h1 : prog[base + 1]? = some (.storeGlobal idx .rax) := by simpa using hcode 1 (by simp)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  case refine_2 =>
    simp only [x86StepN, x86Step, X86State.set32, X86State.set64, hnh, hpc, hstk, h0, h1,
      Bool.false_eq_true, ↓reduceIte]; rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · simp [X86State.get32]
  all_goals rfl

theorem step_jmp_target (prog : List X86Instr) (base tgt : Nat) (xs : X86State)
    (hcode : CodeAt prog base [.jmp ((tgt : Int) - (base + 1 : Int))])
    (hnh : xs.halted = false) (hpc : xs.pc = base) :
    ∃ xs', x86StepN prog 1 xs = .ok xs' ∧
      xs'.pc = tgt ∧ xs'.halted = false ∧ xs'.vStack = xs.vStack ∧
      xs'.locals = xs.locals ∧ xs'.globals = xs.globals ∧ xs'.mem = xs.mem ∧
      xs'.callStk = xs.callStk := by
  have h0 : prog[base]? = some (.jmp ((tgt : Int) - (base + 1 : Int))) := by
    simpa using hcode 0 (by simp)
  have hnn : (0 : Int) ≤ (base + 1 : Int) + ((tgt : Int) - (base + 1 : Int)) := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  case refine_2 =>
    simp only [x86StepN, x86Step, jumpRel, hnh, hpc, h0, hnn, Bool.false_eq_true, ↓reduceIte]; rfl
  · dsimp only; omega
  all_goals rfl

theorem step_brIf (prog : List X86Instr) (base tgt : Nat)
    (xs : X86State) (c : UInt32) (rest : List UInt32)
    (hcode : CodeAt prog base [.pop .rax, .test32 .rax .rax, .jcc .ne ((tgt : Int) - (base + 3 : Int))])
    (hnh : xs.halted = false) (hpc : xs.pc = base) (hstk : xs.vStack = c :: rest) :
    ∃ xs', x86StepN prog 3 xs = .ok xs' ∧
      xs'.pc = (if c != 0 then tgt else base + 3) ∧
      xs'.halted = false ∧ xs'.vStack = rest ∧
      xs'.locals = xs.locals ∧ xs'.globals = xs.globals ∧ xs'.mem = xs.mem ∧
      xs'.callStk = xs.callStk := by
  have h0 : prog[base]? = some (.pop .rax) := by simpa using hcode 0 (by simp)
  have h1 : prog[base + 1]? = some (.test32 .rax .rax) := by simpa using hcode 1 (by simp)
  have h2 : prog[base + 1 + 1]? = some (.jcc .ne ((tgt : Int) - (base + 3 : Int))) := by
    simpa [Nat.add_assoc] using hcode 2 (by simp)
  by_cases hc : c == 0
  · have hcne : (c != 0) = false := by simp [bne, hc]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    case refine_2 =>
      simp only [x86StepN, x86Step, X86State.set32, X86State.set64, X86State.get32,
        u32_toUInt64_toUInt32, beq_self_eq_true, evalCond, test32Flags, u32_and_self,
        hnh, hpc, hstk, h0, h1, h2, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rfl
    · simp [hcne]
    all_goals rfl
  · have hcf : (c == 0) = false := Bool.eq_false_iff.mpr hc
    have hcne : (c != 0) = true := by simp [bne, hcf]
    have hnn : (0 : Int) ≤ ↑(base + 1 + 1) + 1 + ((tgt : Int) - (base + 3 : Int)) := by omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    case refine_2 =>
      simp only [x86StepN, x86Step, jumpRel, X86State.set32, X86State.set64, X86State.get32,
        u32_toUInt64_toUInt32, beq_self_eq_true, evalCond, test32Flags, u32_and_self,
        hnh, hpc, hstk, h0, h1, h2, hcf, Bool.not_false, hnn, Bool.false_eq_true, ↓reduceIte]; rfl
    · simp only [hcne, ↓reduceIte]; omega
    all_goals rfl

end WasmToX86
