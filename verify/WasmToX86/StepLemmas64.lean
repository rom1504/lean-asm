import WasmToX86.X86Syntax
import WasmToX86.Compiler
import WasmToX86.Flags
import WasmToX86.StepLemmas

/-!
  `WasmToX86.StepLemmas64` — Reusable multi-step x86-64 simulation lemmas for
  `i64` ops (`i64.const`, `i64.load`, `i64.store`, `i64.eq`, `i64.ne`, `i64.or`,
  `i64.shl`, `i64.extend_i32_u`), bulk memory ops (`memory.copy` / `memory.fill`),
  and relative branch instructions (`jmp` / `brIf`).
-/

namespace WasmToX86

private theorem reg_r8_rax : (Reg.r8 == Reg.rax) = false := rfl
private theorem reg_r8_rdx : (Reg.r8 == Reg.rdx) = false := rfl
private theorem reg_r8_rcx : (Reg.r8 == Reg.rcx) = false := rfl
private theorem reg_r8_rsp : (Reg.r8 == Reg.rsp) = false := rfl
private theorem reg_rax_rdx : (Reg.rax == Reg.rdx) = false := rfl
private theorem reg_rax_rcx : (Reg.rax == Reg.rcx) = false := rfl
private theorem reg_rdx_rcx : (Reg.rdx == Reg.rcx) = false := rfl
private theorem reg_rcx_rsp : (Reg.rcx == Reg.rsp) = false := rfl
private theorem reg_rsi_rdi : (Reg.rsi == Reg.rdi) = false := rfl
private theorem reg_rsi_rsp : (Reg.rsi == Reg.rsp) = false := rfl
private theorem reg_rcx_rdi : (Reg.rcx == Reg.rdi) = false := rfl
private theorem reg_rcx_rsi : (Reg.rcx == Reg.rsi) = false := rfl
private theorem reg_rcx_rax : (Reg.rcx == Reg.rax) = false := rfl
private theorem reg_rax_rdi : (Reg.rax == Reg.rdi) = false := rfl
private theorem reg_rax_rsp : (Reg.rax == Reg.rsp) = false := rfl
private theorem u64_32_and_63 : ((32 : UInt32).toUInt64 &&& (63 : UInt64)) = 32 := by decide

theorem step_pack64 (prog : List X86Instr) (base : Nat) (dst : Reg)
    (hdst_rcx : (dst == .rcx) = false) (hdst_rdx : (dst == .rdx) = false)
    (hdst_rsp : (dst == .rsp) = false)
    (xs : X86State) (lo hi : UInt32) (rest : List UInt32)
    (hcode : CodeAt prog base (emitPack64 dst))
    (hnh : xs.halted = false) (hpc : xs.pc = base) (hstk : xs.vStack = lo :: hi :: rest) :
    ∃ xs', x86StepN prog 5 xs = .ok xs' ∧
      xs'.pc = base + 5 ∧ xs'.halted = false ∧ xs'.vStack = rest ∧
      xs'.regs dst = Wasm.u64OfHalves lo hi ∧
      (∀ r, r ≠ dst → r ≠ .rcx → r ≠ .rdx → r ≠ .rsp → xs'.regs r = xs.regs r) ∧
      xs'.locals = xs.locals ∧ xs'.globals = xs.globals ∧ xs'.mem = xs.mem ∧
      xs'.callStk = xs.callStk := by
  have h0 : prog[base]? = some (.pop dst) := by simpa [emitPack64] using hcode 0 (by simp [emitPack64])
  have h1 : prog[base + 1]? = some (.pop .rdx) := by simpa [emitPack64] using hcode 1 (by simp [emitPack64])
  have h2 : prog[base + 1 + 1]? = some (.movImm32 .rcx 32) := by simpa [emitPack64, Nat.add_assoc] using hcode 2 (by simp [emitPack64])
  have h3 : prog[base + 1 + 1 + 1]? = some (.shl64 .rdx) := by simpa [emitPack64, Nat.add_assoc] using hcode 3 (by simp [emitPack64])
  have h4 : prog[base + 1 + 1 + 1 + 1]? = some (.or64 dst .rdx) := by simpa [emitPack64, Nat.add_assoc] using hcode 4 (by simp [emitPack64])
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  case refine_2 =>
    simp only [x86StepN, x86Step, X86State.set32, X86State.set64, hnh, hpc, hstk,
      h0, h1, h2, h3, h4, Bool.false_eq_true, ↓reduceIte]; rfl
  · rfl
  · rfl
  · rfl
  · simp only [Wasm.u64OfHalves, beq_self_eq_true, ↓reduceIte, hdst_rcx, hdst_rdx, hdst_rsp,
      reg_rdx_rcx, Bool.false_eq_true, u64_32_and_63]
  · intro r h1' h2' h3' h4'
    simp only [beq_false_of_ne h1', beq_false_of_ne h2', beq_false_of_ne h3', beq_false_of_ne h4',
      Bool.false_eq_true, ↓reduceIte]
  all_goals rfl

private theorem step_pack64_pair (prog : List X86Instr) (base : Nat)
    (xs : X86State) (bLo bHi aLo aHi : UInt32) (rest : List UInt32)
    (hcode : CodeAt prog base (emitPack64 .r8 ++ emitPack64 .rax))
    (hnh : xs.halted = false) (hpc : xs.pc = base)
    (hstk : xs.vStack = bLo :: bHi :: aLo :: aHi :: rest) :
    ∃ xs', x86StepN prog 10 xs = .ok xs' ∧
      xs'.pc = base + 10 ∧ xs'.halted = false ∧ xs'.vStack = rest ∧
      xs'.regs .rax = Wasm.u64OfHalves aLo aHi ∧ xs'.regs .r8 = Wasm.u64OfHalves bLo bHi ∧
      xs'.locals = xs.locals ∧ xs'.globals = xs.globals ∧ xs'.mem = xs.mem ∧
      xs'.callStk = xs.callStk := by
  obtain ⟨xs1, hrun1, hpc1, hnh1, hstk1, hr8_1, _, hlo1, hgl1, hme1, hcs1⟩ :=
    step_pack64 prog base .r8 reg_r8_rcx reg_r8_rdx reg_r8_rsp xs bLo bHi (aLo :: aHi :: rest)
      (CodeAt_append_left hcode) hnh hpc hstk
  have hcode2 : CodeAt prog (base + 5) (emitPack64 .rax) := by
    simpa [emitPack64] using CodeAt_append_right hcode
  obtain ⟨xs2, hrun2, hpc2, hnh2, hstk2, hrax_2, hpres2, hlo2, hgl2, hme2, hcs2⟩ :=
    step_pack64 prog (base + 5) .rax reg_rax_rcx reg_rax_rdx reg_rax_rsp xs1 aLo aHi rest
      hcode2 hnh1 hpc1 hstk1
  refine ⟨xs2, ?_, by omega, hnh2, hstk2, hrax_2, ?_,
    hlo2.trans hlo1, hgl2.trans hgl1, hme2.trans hme1, hcs2.trans hcs1⟩
  · rw [show (10 : Nat) = 5 + 5 from rfl, x86StepN_add prog 5 5 xs xs1 hrun1]; exact hrun2
  · rw [hpres2 .r8 (by decide) (by decide) (by decide) (by decide)]; exact hr8_1

theorem step_unpack64_rax (prog : List X86Instr) (base : Nat) (xs : X86State) (v : UInt64)
    (hcode : CodeAt prog base (emitUnpack64 .rax))
    (hnh : xs.halted = false) (hpc : xs.pc = base) (hrax : xs.regs .rax = v) :
    ∃ xs', x86StepN prog 5 xs = .ok xs' ∧
      xs'.pc = base + 5 ∧ xs'.halted = false ∧
      xs'.vStack = Wasm.u64Lo v :: Wasm.u64Hi v :: xs.vStack ∧
      xs'.locals = xs.locals ∧ xs'.globals = xs.globals ∧ xs'.mem = xs.mem ∧
      xs'.callStk = xs.callStk := by
  have h0 : prog[base]? = some (.mov .rdx .rax) := by simpa [emitUnpack64] using hcode 0 (by simp [emitUnpack64])
  have h1 : prog[base + 1]? = some (.movImm32 .rcx 32) := by simpa [emitUnpack64] using hcode 1 (by simp [emitUnpack64])
  have h2 : prog[base + 1 + 1]? = some (.shr64 .rdx) := by simpa [emitUnpack64, Nat.add_assoc] using hcode 2 (by simp [emitUnpack64])
  have h3 : prog[base + 1 + 1 + 1]? = some (.push .rdx) := by simpa [emitUnpack64, Nat.add_assoc] using hcode 3 (by simp [emitUnpack64])
  have h4 : prog[base + 1 + 1 + 1 + 1]? = some (.push .rax) := by simpa [emitUnpack64, Nat.add_assoc] using hcode 4 (by simp [emitUnpack64])
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  case refine_2 =>
    simp only [x86StepN, x86Step, X86State.set32, X86State.set64, hnh, hpc,
      h0, h1, h2, h3, h4, Bool.false_eq_true, ↓reduceIte]; rfl
  · rfl
  · rfl
  · simp only [Wasm.u64Lo, Wasm.u64Hi, X86State.get32, beq_self_eq_true, ↓reduceIte,
      reg_rdx_rcx, reg_rax_rdx, reg_rax_rcx, reg_rax_rsp, Bool.false_eq_true, u64_32_and_63, hrax]
  all_goals rfl

theorem step_i64Const (prog : List X86Instr) (base : Nat) (v : UInt64) (xs : X86State)
    (hcode : CodeAt prog base ([.movImm64 .rax v] ++ emitUnpack64 .rax))
    (hnh : xs.halted = false) (hpc : xs.pc = base) :
    ∃ xs', x86StepN prog 6 xs = .ok xs' ∧
      xs'.pc = base + 6 ∧ xs'.halted = false ∧
      xs'.vStack = Wasm.u64Lo v :: Wasm.u64Hi v :: xs.vStack ∧
      xs'.locals = xs.locals ∧ xs'.globals = xs.globals ∧ xs'.mem = xs.mem ∧
      xs'.callStk = xs.callStk := by
  have h0 : prog[base]? = some (.movImm64 .rax v) := by
    simpa using (CodeAt_append_left hcode) 0 (by simp)
  let xs1 : X86State := { xs.set64 .rax v with pc := base + 1 }
  have h1 : x86StepN prog 1 xs = .ok xs1 := by
    simp only [x86StepN, x86Step, hnh, hpc, h0, Bool.false_eq_true, ↓reduceIte, xs1]
  obtain ⟨xs', hrun, hpc', hnh', hst', hlo', hgl', hme', hcs'⟩ :=
    step_unpack64_rax prog (base + 1) xs1 v (by simpa using CodeAt_append_right hcode)
      hnh rfl (by simp [xs1, X86State.set64])
  refine ⟨xs', ?_, by omega, hnh', hst', hlo', hgl', hme', hcs'⟩
  rw [show (6 : Nat) = 1 + 5 from rfl, x86StepN_add prog 1 5 xs xs1 h1]; exact hrun

theorem step_i64Load (prog : List X86Instr) (base : Nat) (offset : UInt32)
    (xs : X86State) (baddr ea : UInt32) (v : UInt64) (rest : List UInt32)
    (hcode : CodeAt prog base ([.pop .rax, .load64 .rax .rax offset] ++ emitUnpack64 .rax))
    (hnh : xs.halted = false) (hpc : xs.pc = base) (hstk : xs.vStack = baddr :: rest)
    (hea : Wasm.effectiveAddr baddr offset = some ea) (hld : xs.mem.load64 ea = some v) :
    ∃ xs', x86StepN prog 7 xs = .ok xs' ∧
      xs'.pc = base + 7 ∧ xs'.halted = false ∧
      xs'.vStack = Wasm.u64Lo v :: Wasm.u64Hi v :: rest ∧
      xs'.locals = xs.locals ∧ xs'.globals = xs.globals ∧ xs'.mem = xs.mem ∧
      xs'.callStk = xs.callStk := by
  have hL := CodeAt_append_left hcode
  have h0 : prog[base]? = some (.pop .rax) := by simpa using hL 0 (by simp)
  have h1 : prog[base + 1]? = some (.load64 .rax .rax offset) := by simpa using hL 1 (by simp)
  have hpre : ∃ xs1, x86StepN prog 2 xs = .ok xs1 ∧
      xs1.pc = base + 2 ∧ xs1.halted = false ∧ xs1.vStack = rest ∧ xs1.regs .rax = v ∧
      xs1.locals = xs.locals ∧ xs1.globals = xs.globals ∧ xs1.mem = xs.mem ∧
      xs1.callStk = xs.callStk := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    case refine_2 =>
      simp only [x86StepN, x86Step, X86State.set32, X86State.set64, X86State.get32,
        u32_toUInt64_toUInt32, beq_self_eq_true, hnh, hpc, hstk, h0, h1, hea, hld,
        Bool.false_eq_true, ↓reduceIte]; rfl
    · rfl
    · rfl
    · rfl
    · simp
    all_goals rfl
  obtain ⟨xs1, hrun1, hpc1, hnh1, hstk1, hrax1, hlo1, hgl1, hme1, hcs1⟩ := hpre
  obtain ⟨xs2, hrun2, hpc2, hnh2, hstk2, hlo2, hgl2, hme2, hcs2⟩ :=
    step_unpack64_rax prog (base + 2) xs1 v (by simpa using CodeAt_append_right hcode) hnh1 hpc1 hrax1
  refine ⟨xs2, ?_, by omega, hnh2, by simpa [hstk1] using hstk2,
    hlo2.trans hlo1, hgl2.trans hgl1, hme2.trans hme1, hcs2.trans hcs1⟩
  rw [show (7 : Nat) = 2 + 5 from rfl, x86StepN_add prog 2 5 xs xs1 hrun1]; exact hrun2

theorem step_i64Store (prog : List X86Instr) (base : Nat) (offset : UInt32)
    (xs : X86State) (lo hi baddr ea : UInt32) (rest : List UInt32) (mem' : Wasm.ByteMem)
    (hcode : CodeAt prog base (emitPack64 .r8 ++ [.pop .rax, .store64 .rax offset .r8]))
    (hnh : xs.halted = false) (hpc : xs.pc = base) (hstk : xs.vStack = lo :: hi :: baddr :: rest)
    (hea : Wasm.effectiveAddr baddr offset = some ea)
    (hst : xs.mem.store64 ea (Wasm.u64OfHalves lo hi) = some mem') :
    ∃ xs', x86StepN prog 7 xs = .ok xs' ∧
      xs'.pc = base + 7 ∧ xs'.halted = false ∧ xs'.vStack = rest ∧
      xs'.locals = xs.locals ∧ xs'.globals = xs.globals ∧ xs'.mem = mem' ∧
      xs'.callStk = xs.callStk := by
  obtain ⟨xs1, hrun1, hpc1, hnh1, hstk1, hr8, _, hlo1, hgl1, hme1, hcs1⟩ :=
    step_pack64 prog base .r8 reg_r8_rcx reg_r8_rdx reg_r8_rsp xs lo hi (baddr :: rest)
      (CodeAt_append_left hcode) hnh hpc hstk
  have hR : CodeAt prog (base + 5) [.pop .rax, .store64 .rax offset .r8] := by
    simpa [emitPack64] using CodeAt_append_right hcode
  have h0 : prog[base + 5]? = some (.pop .rax) := by simpa using hR 0 (by simp)
  have h1 : prog[base + 5 + 1]? = some (.store64 .rax offset .r8) := by
    simpa [Nat.add_assoc] using hR 1 (by simp)
  have hst1 : xs1.mem.store64 ea (Wasm.u64OfHalves lo hi) = some mem' := hme1 ▸ hst
  have hpost : ∃ xs2, x86StepN prog 2 xs1 = .ok xs2 ∧
      xs2.pc = base + 7 ∧ xs2.halted = false ∧ xs2.vStack = rest ∧
      xs2.locals = xs1.locals ∧ xs2.globals = xs1.globals ∧ xs2.mem = mem' ∧
      xs2.callStk = xs1.callStk := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    case refine_2 =>
      simp only [x86StepN, x86Step, X86State.set32, X86State.set64, X86State.get32,
        u32_toUInt64_toUInt32, beq_self_eq_true, reg_r8_rax, reg_r8_rsp,
        hnh1, hpc1, hstk1, h0, h1, hea, hr8, hst1, Bool.false_eq_true, ↓reduceIte]; rfl
    · dsimp only
    all_goals rfl
  obtain ⟨xs2, hrun2, hpc2, hnh2, hstk2, hlo2, hgl2, hme2, hcs2⟩ := hpost
  refine ⟨xs2, ?_, hpc2, hnh2, hstk2, hlo2.trans hlo1, hgl2.trans hgl1, hme2, hcs2.trans hcs1⟩
  rw [show (7 : Nat) = 5 + 2 from rfl, x86StepN_add prog 5 2 xs xs1 hrun1]; exact hrun2

theorem step_i64Cmp (prog : List X86Instr) (base : Nat) (cc : CondCode)
    (xs : X86State) (bLo bHi aLo aHi : UInt32) (rest : List UInt32)
    (hcode : CodeAt prog base (emitPack64 .r8 ++ emitPack64 .rax ++
      [.cmp64 .rax .r8, .setcc cc .rax, .movzx8 .rax .rax, .push .rax]))
    (hnh : xs.halted = false) (hpc : xs.pc = base)
    (hstk : xs.vStack = bLo :: bHi :: aLo :: aHi :: rest) :
    ∃ xs', x86StepN prog 14 xs = .ok xs' ∧
      xs'.pc = base + 14 ∧ xs'.halted = false ∧
      xs'.vStack = Wasm.boolToU32 (evalCond cc (cmp64Flags (Wasm.u64OfHalves aLo aHi) (Wasm.u64OfHalves bLo bHi))) :: rest ∧
      xs'.locals = xs.locals ∧ xs'.globals = xs.globals ∧ xs'.mem = xs.mem ∧
      xs'.callStk = xs.callStk := by
  obtain ⟨xs2, hrun2, hpc2, hnh2, hstk2, hrax_2, hr8_2, hlo2, hgl2, hme2, hcs2⟩ :=
    step_pack64_pair prog base xs bLo bHi aLo aHi rest (CodeAt_append_left hcode) hnh hpc hstk
  have hcode3 : CodeAt prog (base + 10) [.cmp64 .rax .r8, .setcc cc .rax, .movzx8 .rax .rax, .push .rax] := by
    simpa [emitPack64, List.length_append, Nat.add_assoc] using CodeAt_append_right hcode
  have h0 : prog[base + 10]? = some (.cmp64 .rax .r8) := by simpa using hcode3 0 (by simp)
  have h1 : prog[base + 10 + 1]? = some (.setcc cc .rax) := by simpa [Nat.add_assoc] using hcode3 1 (by simp)
  have h2 : prog[base + 10 + 1 + 1]? = some (.movzx8 .rax .rax) := by simpa [Nat.add_assoc] using hcode3 2 (by simp)
  have h3 : prog[base + 10 + 1 + 1 + 1]? = some (.push .rax) := by simpa [Nat.add_assoc] using hcode3 3 (by simp)
  have hpost : ∃ xs3, x86StepN prog 4 xs2 = .ok xs3 ∧
      xs3.pc = base + 14 ∧ xs3.halted = false ∧
      xs3.vStack = Wasm.boolToU32 (evalCond cc (cmp64Flags (Wasm.u64OfHalves aLo aHi) (Wasm.u64OfHalves bLo bHi))) :: rest ∧
      xs3.locals = xs2.locals ∧ xs3.globals = xs2.globals ∧ xs3.mem = xs2.mem ∧
      xs3.callStk = xs2.callStk := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    case refine_2 =>
      simp only [x86StepN, x86Step, X86State.set32, X86State.set64, hnh2, hpc2, hstk2,
        h0, h1, h2, h3, Bool.false_eq_true, ↓reduceIte]; rfl
    · dsimp only
    · rfl
    · simp only [X86State.get32, u32_toUInt64_toUInt32, beq_self_eq_true, ↓reduceIte,
        hrax_2, hr8_2, u32_setcc_movzx]
    all_goals rfl
  obtain ⟨xs3, hrun3, hpc3, hnh3, hstk3, hlo3, hgl3, hme3, hcs3⟩ := hpost
  refine ⟨xs3, ?_, hpc3, hnh3, hstk3, hlo3.trans hlo2, hgl3.trans hgl2, hme3.trans hme2, hcs3.trans hcs2⟩
  rw [show (14 : Nat) = 10 + 4 from rfl, x86StepN_add prog 10 4 xs xs2 hrun2]; exact hrun3

theorem step_i64Or (prog : List X86Instr) (base : Nat)
    (xs : X86State) (bLo bHi aLo aHi : UInt32) (rest : List UInt32)
    (hcode : CodeAt prog base (emitPack64 .r8 ++ emitPack64 .rax ++ [.or64 .rax .r8] ++ emitUnpack64 .rax))
    (hnh : xs.halted = false) (hpc : xs.pc = base)
    (hstk : xs.vStack = bLo :: bHi :: aLo :: aHi :: rest) :
    ∃ xs', x86StepN prog 16 xs = .ok xs' ∧
      xs'.pc = base + 16 ∧ xs'.halted = false ∧
      xs'.vStack = (aLo ||| bLo) :: (aHi ||| bHi) :: rest ∧
      xs'.locals = xs.locals ∧ xs'.globals = xs.globals ∧ xs'.mem = xs.mem ∧
      xs'.callStk = xs.callStk := by
  have h123 := CodeAt_append_left hcode
  obtain ⟨xs2, hrun2, hpc2, hnh2, hstk2, hrax_2, hr8_2, hlo2, hgl2, hme2, hcs2⟩ :=
    step_pack64_pair prog base xs bLo bHi aLo aHi rest (CodeAt_append_left h123) hnh hpc hstk
  have hcode3 : CodeAt prog (base + 10) [.or64 .rax .r8] := by
    simpa [emitPack64, List.length_append, Nat.add_assoc] using CodeAt_append_right h123
  have hor0 : prog[base + 10]? = some (.or64 .rax .r8) := by simpa using hcode3 0 (by simp)
  let xs3 : X86State := { xs2.set64 .rax (Wasm.u64OfHalves (aLo ||| bLo) (aHi ||| bHi)) with pc := base + 11 }
  have hrun3 : x86StepN prog 1 xs2 = .ok xs3 := by
    simp only [x86StepN, x86Step, hnh2, hpc2, hor0, hrax_2, hr8_2, u64OfHalves_or,
      Bool.false_eq_true, ↓reduceIte, xs3]
  have hcode4 : CodeAt prog (base + 11) (emitUnpack64 .rax) := by
    simpa [emitPack64, List.length_append, Nat.add_assoc] using CodeAt_append_right hcode
  obtain ⟨xs4, hrun4, hpc4, hnh4, hstk4, hlo4, hgl4, hme4, hcs4⟩ :=
    step_unpack64_rax prog (base + 11) xs3 (Wasm.u64OfHalves (aLo ||| bLo) (aHi ||| bHi))
      hcode4 hnh2 rfl (by simp [xs3, X86State.set64])
  refine ⟨xs4, ?_, by omega, hnh4, ?_,
    hlo4.trans hlo2, hgl4.trans hgl2, hme4.trans hme2, hcs4.trans hcs2⟩
  · rw [show (16 : Nat) = 11 + 5 from rfl,
        x86StepN_add prog 11 5 xs xs3 (by rw [show (11 : Nat) = 10 + 1 from rfl, x86StepN_add prog 10 1 xs xs2 hrun2]; exact hrun3)]
    exact hrun4
  · simpa [xs3, X86State.set64, u64OfHalves_lo, u64OfHalves_hi, hstk2] using hstk4

theorem step_i64Shl (prog : List X86Instr) (base : Nat)
    (xs : X86State) (bLo bHi aLo aHi : UInt32) (rest : List UInt32)
    (hcode : CodeAt prog base (emitPack64 .r8 ++ emitPack64 .rax ++ [.mov .rcx .r8, .shl64 .rax] ++ emitUnpack64 .rax))
    (hnh : xs.halted = false) (hpc : xs.pc = base)
    (hstk : xs.vStack = bLo :: bHi :: aLo :: aHi :: rest) :
    let res := Wasm.u64OfHalves aLo aHi <<< (Wasm.u64OfHalves bLo bHi &&& 63)
    ∃ xs', x86StepN prog 17 xs = .ok xs' ∧
      xs'.pc = base + 17 ∧ xs'.halted = false ∧
      xs'.vStack = Wasm.u64Lo res :: Wasm.u64Hi res :: rest ∧
      xs'.locals = xs.locals ∧ xs'.globals = xs.globals ∧ xs'.mem = xs.mem ∧
      xs'.callStk = xs.callStk := by
  have h123 := CodeAt_append_left hcode
  obtain ⟨xs2, hrun2, hpc2, hnh2, hstk2, hrax_2, hr8_2, hlo2, hgl2, hme2, hcs2⟩ :=
    step_pack64_pair prog base xs bLo bHi aLo aHi rest (CodeAt_append_left h123) hnh hpc hstk
  have hcode3 : CodeAt prog (base + 10) [.mov .rcx .r8, .shl64 .rax] := by
    simpa [emitPack64, List.length_append, Nat.add_assoc] using CodeAt_append_right h123
  have h0 : prog[base + 10]? = some (.mov .rcx .r8) := by simpa using hcode3 0 (by simp)
  have h1 : prog[base + 10 + 1]? = some (.shl64 .rax) := by simpa [Nat.add_assoc] using hcode3 1 (by simp)
  let res := Wasm.u64OfHalves aLo aHi <<< (Wasm.u64OfHalves bLo bHi &&& 63)
  have hmid : ∃ xs3, x86StepN prog 2 xs2 = .ok xs3 ∧
      xs3.pc = base + 12 ∧ xs3.halted = false ∧ xs3.vStack = rest ∧ xs3.regs .rax = res ∧
      xs3.locals = xs2.locals ∧ xs3.globals = xs2.globals ∧ xs3.mem = xs2.mem ∧
      xs3.callStk = xs2.callStk := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    case refine_2 =>
      simp only [x86StepN, x86Step, X86State.set64, hnh2, hpc2, h0, h1,
        Bool.false_eq_true, ↓reduceIte]; rfl
    · dsimp only
    · rfl
    · exact hstk2
    · simp only [res, beq_self_eq_true, ↓reduceIte, reg_rax_rcx, Bool.false_eq_true, hrax_2, hr8_2]
    all_goals rfl
  obtain ⟨xs3, hrun3, hpc3, hnh3, hstk3, hrax3, hlo3, hgl3, hme3, hcs3⟩ := hmid
  have hcode4 : CodeAt prog (base + 12) (emitUnpack64 .rax) := by
    simpa [emitPack64, List.length_append, Nat.add_assoc] using CodeAt_append_right hcode
  obtain ⟨xs4, hrun4, hpc4, hnh4, hstk4, hlo4, hgl4, hme4, hcs4⟩ :=
    step_unpack64_rax prog (base + 12) xs3 res hcode4 hnh3 hpc3 hrax3
  refine ⟨xs4, ?_, by omega, hnh4, by simpa [hstk3] using hstk4,
    hlo4.trans (hlo3.trans hlo2), hgl4.trans (hgl3.trans hgl2),
    hme4.trans (hme3.trans hme2), hcs4.trans (hcs3.trans hcs2)⟩
  rw [show (17 : Nat) = 12 + 5 from rfl,
      x86StepN_add prog 12 5 xs xs3 (by rw [show (12 : Nat) = 10 + 2 from rfl, x86StepN_add prog 10 2 xs xs2 hrun2]; exact hrun3)]
  exact hrun4

theorem step_i64ExtendI32U (prog : List X86Instr) (base : Nat)
    (xs : X86State) (a : UInt32) (rest : List UInt32)
    (hcode : CodeAt prog base [.pop .rax, .movImm32 .rdx 0, .push .rdx, .push .rax])
    (hnh : xs.halted = false) (hpc : xs.pc = base) (hstk : xs.vStack = a :: rest) :
    ∃ xs', x86StepN prog 4 xs = .ok xs' ∧
      xs'.pc = base + 4 ∧ xs'.halted = false ∧
      xs'.vStack = a :: (0 : UInt32) :: rest ∧
      xs'.locals = xs.locals ∧ xs'.globals = xs.globals ∧ xs'.mem = xs.mem ∧
      xs'.callStk = xs.callStk := by
  have h0 : prog[base]? = some (.pop .rax) := by simpa using hcode 0 (by simp)
  have h1 : prog[base + 1]? = some (.movImm32 .rdx 0) := by simpa using hcode 1 (by simp)
  have h2 : prog[base + 1 + 1]? = some (.push .rdx) := by simpa [Nat.add_assoc] using hcode 2 (by simp)
  have h3 : prog[base + 1 + 1 + 1]? = some (.push .rax) := by simpa [Nat.add_assoc] using hcode 3 (by simp)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  case refine_2 =>
    simp only [x86StepN, x86Step, X86State.set32, X86State.set64, hnh, hpc, hstk,
      h0, h1, h2, h3, Bool.false_eq_true, ↓reduceIte]; rfl
  · rfl
  · rfl
  · simp only [X86State.get32, u32_toUInt64_toUInt32, beq_self_eq_true, ↓reduceIte,
      reg_rax_rdx, reg_rax_rsp, Bool.false_eq_true]
  all_goals rfl

theorem step_memoryCopy (prog : List X86Instr) (base : Nat)
    (xs : X86State) (len src dst : UInt32) (rest : List UInt32) (mem' : Wasm.ByteMem)
    (hcode : CodeAt prog base [.pop .rcx, .pop .rsi, .pop .rdi, .repMovsb])
    (hnh : xs.halted = false) (hpc : xs.pc = base) (hstk : xs.vStack = len :: src :: dst :: rest)
    (hcp : xs.mem.copyBytes dst src len = some mem') :
    ∃ xs', x86StepN prog 4 xs = .ok xs' ∧
      xs'.pc = base + 4 ∧ xs'.halted = false ∧ xs'.vStack = rest ∧
      xs'.locals = xs.locals ∧ xs'.globals = xs.globals ∧ xs'.mem = mem' ∧
      xs'.callStk = xs.callStk := by
  have h0 : prog[base]? = some (.pop .rcx) := by simpa using hcode 0 (by simp)
  have h1 : prog[base + 1]? = some (.pop .rsi) := by simpa using hcode 1 (by simp)
  have h2 : prog[base + 1 + 1]? = some (.pop .rdi) := by simpa [Nat.add_assoc] using hcode 2 (by simp)
  have h3 : prog[base + 1 + 1 + 1]? = some .repMovsb := by simpa [Nat.add_assoc] using hcode 3 (by simp)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  case refine_2 =>
    simp only [x86StepN, x86Step, X86State.set32, X86State.set64, X86State.get32,
      u32_toUInt64_toUInt32, beq_self_eq_true, reg_rsi_rdi, reg_rsi_rsp, reg_rcx_rdi,
      reg_rcx_rsi, reg_rcx_rsp, hnh, hpc, hstk, h0, h1, h2, h3, hcp,
      Bool.false_eq_true, ↓reduceIte]; rfl
  all_goals rfl

theorem step_memoryFill (prog : List X86Instr) (base : Nat)
    (xs : X86State) (len val dst : UInt32) (rest : List UInt32) (mem' : Wasm.ByteMem)
    (hcode : CodeAt prog base [.pop .rcx, .pop .rax, .pop .rdi, .repStosb])
    (hnh : xs.halted = false) (hpc : xs.pc = base) (hstk : xs.vStack = len :: val :: dst :: rest)
    (hfl : xs.mem.fillBytes dst val len = some mem') :
    ∃ xs', x86StepN prog 4 xs = .ok xs' ∧
      xs'.pc = base + 4 ∧ xs'.halted = false ∧ xs'.vStack = rest ∧
      xs'.locals = xs.locals ∧ xs'.globals = xs.globals ∧ xs'.mem = mem' ∧
      xs'.callStk = xs.callStk := by
  have h0 : prog[base]? = some (.pop .rcx) := by simpa using hcode 0 (by simp)
  have h1 : prog[base + 1]? = some (.pop .rax) := by simpa using hcode 1 (by simp)
  have h2 : prog[base + 1 + 1]? = some (.pop .rdi) := by simpa [Nat.add_assoc] using hcode 2 (by simp)
  have h3 : prog[base + 1 + 1 + 1]? = some .repStosb := by simpa [Nat.add_assoc] using hcode 3 (by simp)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  case refine_2 =>
    simp only [x86StepN, x86Step, X86State.set32, X86State.set64, X86State.get32,
      u32_toUInt64_toUInt32, beq_self_eq_true, reg_rax_rdi, reg_rax_rsp, reg_rcx_rdi,
      reg_rcx_rax, reg_rcx_rsp, hnh, hpc, hstk, h0, h1, h2, h3, hfl,
      Bool.false_eq_true, ↓reduceIte]; rfl
  all_goals rfl

end WasmToX86
