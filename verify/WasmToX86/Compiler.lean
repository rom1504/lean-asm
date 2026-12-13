import Wasm.Syntax
import Wasm.Decode
import Wasm.Eval
import WasmToX86.X86Syntax

/-!
  `WasmToX86.Compiler` — Pure Lean Wasm32 → x86-64 lowering compiler for the
  `VERIFY_PROFILE=1` Wasm32 instruction subset.

  ### ABI Convention
  - `r12` (`regMemBase`)     : Wasm32 linear memory base pointer (`Wasm.ByteMem`)
  - `r13` (`regLocalsBase`)  : Current function locals frame base pointer
  - `r14` (`regGlobalsBase`) : Module globals array base pointer
  - `rsp` (`regStackPtr`)    : Wasm32 operand value stack pointer (`vStack`)
  - `rax` (`regScratch0`)    : Primary ALU accumulator / scratch register
  - `rcx` (`regScratch1`)    : Secondary ALU operand / shift count (`cl`)
  - `rdx` (`regScratch2`)    : Tertiary scratch register (`select` / `store`)
-/

namespace WasmToX86

/-- ABI register assignments for lowered Wasm32 code. -/
def regMemBase     : Reg := .r12
def regLocalsBase  : Reg := .r13
def regGlobalsBase : Reg := .r14
def regStackPtr    : Reg := .rsp
def regScratch0    : Reg := .rax
def regScratch1    : Reg := .rcx
def regScratch2    : Reg := .rdx

/-- Emit a binary 32-bit ALU instruction: pops `rhs` into `rcx`, `lhs` into `rax`,
    applies `op .rax .rcx`, and pushes `rax`. -/
def emitBinOp (op : Reg → Reg → X86Instr) : List X86Instr :=
  [.pop .rcx, .pop .rax, op .rax .rcx, .push .rax]

/-- Emit a 32-bit shift instruction: pops shift amount into `rcx`, value into `rax`,
    applies `op .rax` (using `cl`), and pushes `rax`. -/
def emitShift (op : Reg → X86Instr) : List X86Instr :=
  [.pop .rcx, .pop .rax, op .rax, .push .rax]

/-- Emit a 32-bit comparison: pops `rhs` into `rcx`, `lhs` into `rax`,
    runs `cmp32 .rax .rcx`, materializes `cc` via `setcc` + `movzx8`, and pushes `rax`. -/
def emitCmp (cc : CondCode) : List X86Instr :=
  [.pop .rcx, .pop .rax, .cmp32 .rax .rcx, .setcc cc .rax, .movzx8 .rax .rax, .push .rax]

mutual
  /-- Compile a single Wasm32 instruction into an x86-64 instruction sequence. -/
  def compileInstr : Wasm.Instr → Option (List X86Instr)
    | .nop => some [.nop]
    | .drop => some [.pop .rax]
    | .select =>
      some [.pop .rcx, .pop .rdx, .pop .rax, .test32 .rcx .rcx, .cmovcc .e .rax .rdx, .push .rax]
    | .localGet idx => some [.loadLocal .rax idx, .push .rax]
    | .localSet idx => some [.pop .rax, .storeLocal idx .rax]
    | .localTee idx => some [.pop .rax, .storeLocal idx .rax, .push .rax]
    | .globalGet idx => some [.loadGlobal .rax idx, .push .rax]
    | .globalSet idx => some [.pop .rax, .storeGlobal idx .rax]
    | .i32Const v => some [.movImm32 .rax v, .push .rax]
    | .i32Load _ offset => some [.pop .rax, .load32 .rax .rax offset, .push .rax]
    | .i32Load8U _ offset => some [.pop .rax, .load8u .rax .rax offset, .push .rax]
    | .i32Store _ offset => some [.pop .rdx, .pop .rax, .store32 .rax offset .rdx]
    | .i32Store8 _ offset => some [.pop .rdx, .pop .rax, .store8 .rax offset .rdx]
    | .i32Eqz =>
      some [.pop .rax, .test32 .rax .rax, .setcc .e .rax, .movzx8 .rax .rax, .push .rax]
    | .i32Eq  => some (emitCmp .e)
    | .i32Ne  => some (emitCmp .ne)
    | .i32LtS => some (emitCmp .l)
    | .i32LtU => some (emitCmp .b)
    | .i32GtS => some (emitCmp .g)
    | .i32GtU => some (emitCmp .a)
    | .i32LeS => some (emitCmp .le)
    | .i32LeU => some (emitCmp .be)
    | .i32GeS => some (emitCmp .ge)
    | .i32GeU => some (emitCmp .ae)
    | .i32Add  => some (emitBinOp .add32)
    | .i32Sub  => some (emitBinOp .sub32)
    | .i32Mul  => some (emitBinOp .imul32)
    | .i32And  => some (emitBinOp .and32)
    | .i32Or   => some (emitBinOp .or32)
    | .i32Xor  => some (emitBinOp .xor32)
    | .i32Shl  => some (emitShift .shl32)
    | .i32ShrU => some (emitShift .shr32)
    | .i32ShrS => some (emitShift .sar32)
    | .block _ body => compileInstrs body
    | .ifElse _ thenBody elseBody =>
      match compileInstrs thenBody, compileInstrs elseBody with
      | some ct, some ce =>
        some ([.pop .rax, .test32 .rax .rax, .jcc .e (ct.length + 1 : Int)] ++
              ct ++ [.jmp (ce.length : Int)] ++ ce)
      | _, _ => none
    | _ => none

  /-- Compile a list of Wasm32 instructions sequentially. -/
  def compileInstrs : List Wasm.Instr → Option (List X86Instr)
    | [] => some []
    | i :: rest =>
      match compileInstr i, compileInstrs rest with
      | some ci, some cr => some (ci ++ cr)
      | _, _ => none
end

/-- Compile a decoded `Wasm.FuncBody`. -/
def compileBody (body : Wasm.FuncBody) : Option (List X86Instr) :=
  compileInstrs body.instrs

/-- Decode raw Wasm32 function body bytes and compile to x86-64. -/
def compileRawFunc (rawBytes : List UInt8) : Option (List X86Instr) :=
  match Wasm.Decode.decodeBody rawBytes with
  | none => none
  | some body => compileBody body

/-- Look up function `fidx` in `env`, decode its bytecode, and compile to x86-64. -/
def compileFunc (env : Wasm.ModuleEnv) (fidx : Nat) : Option (List X86Instr) :=
  match env fidx with
  | none => none
  | some spec => compileRawFunc spec.rawBytes

-- =============================================================================
-- Compiler Structural Lemmas
-- =============================================================================

/-- Any successfully compiled Wasm32 instruction/sequence only produces `.normal` control flow. -/
theorem compile_ctrl_normal (env : Wasm.ModuleEnv) :
    ∀ fuel,
      (∀ instr code ws ctrl ws',
        compileInstr instr = some code →
        Wasm.byteEvalInstr env fuel instr ws = .ok ctrl ws' →
        ctrl = .normal) ∧
      (∀ instrs code ws ctrl ws',
        compileInstrs instrs = some code →
        Wasm.byteEvalInstrs env fuel instrs ws = .ok ctrl ws' →
        ctrl = .normal) := by
  intro fuel
  induction fuel with
  | zero =>
    constructor
    · intro _ _ _ _ _ _ h; simp [Wasm.byteEvalInstr] at h
    · intro _ _ _ _ _ _ h; simp [Wasm.byteEvalInstrs] at h
  | succ f ih =>
    obtain ⟨ihI, ihIs⟩ := ih
    constructor
    · intro instr code ws ctrl ws' hcomp hev
      cases instr with
      | nop | drop | select | localGet _ | localSet _ | localTee _
      | globalGet _ | globalSet _ | i32Const _ | i32Load _ _ | i32Load8U _ _
      | i32Store _ _ | i32Store8 _ _ | i32Eqz | i32Eq | i32Ne
      | i32LtS | i32LtU | i32GtS | i32GtU | i32LeS | i32LeU | i32GeS | i32GeU
      | i32Add | i32Sub | i32Mul | i32And | i32Or | i32Xor
      | i32Shl | i32ShrU | i32ShrS =>
        simp only [Wasm.byteEvalInstr] at hev
        repeat (first | split at hev | (simp only [Wasm.ByteEvalResult.ok.injEq] at hev; exact hev.1.symm) | cases hev)
      | block _ body =>
        simp only [compileInstr] at hcomp
        simp only [Wasm.byteEvalInstr] at hev
        cases hbody : Wasm.byteEvalInstrs env f body ws with
        | trap _ => rw [hbody] at hev; cases hev
        | ok c st' =>
          have hc := ihIs body code ws c st' hcomp hbody
          subst hc
          rw [hbody] at hev
          simp only [Wasm.ByteEvalResult.ok.injEq] at hev
          exact hev.1.symm
      | ifElse _ thenBody elseBody =>
        simp only [compileInstr] at hcomp
        cases hct : compileInstrs thenBody with
        | none => rw [hct] at hcomp; cases hcomp
        | some ct =>
          cases hce : compileInstrs elseBody with
          | none => rw [hct, hce] at hcomp; cases hcomp
          | some ce =>
            simp only [Wasm.byteEvalInstr] at hev
            cases hstk : ws.stack with
            | nil => rw [hstk] at hev; cases hev
            | cons c rest =>
              rw [hstk] at hev
              by_cases hc0 : (c != 0) = true
              · simp only [hc0, ↓reduceIte] at hev
                cases hbr : Wasm.byteEvalInstrs env f thenBody { ws with stack := rest } with
                | trap _ => rw [hbr] at hev; cases hev
                | ok bc st' =>
                  have hbc := ihIs thenBody ct { ws with stack := rest } bc st' hct hbr
                  subst hbc; rw [hbr] at hev
                  simp only [Wasm.ByteEvalResult.ok.injEq] at hev; exact hev.1.symm
              · simp only [hc0, Bool.false_eq_true, ↓reduceIte] at hev
                cases hbr : Wasm.byteEvalInstrs env f elseBody { ws with stack := rest } with
                | trap _ => rw [hbr] at hev; cases hev
                | ok bc st' =>
                  have hbc := ihIs elseBody ce { ws with stack := rest } bc st' hce hbr
                  subst hbc; rw [hbr] at hev
                  simp only [Wasm.ByteEvalResult.ok.injEq] at hev; exact hev.1.symm
      | unreachable | ret | br _ | brIf _ | call _ | callIndirect _ _
      | i64Load _ _ | i64Store _ _ | memoryCopy | memoryFill | i64Const _
      | i64Eq | i64Ne | i64Or | i64Shl | i64ExtendI32U | loop _ _ =>
        simp [compileInstr] at hcomp
    · intro instrs code ws ctrl ws' hcomp hev
      cases instrs with
      | nil =>
        simp only [Wasm.byteEvalInstrs, Wasm.ByteEvalResult.ok.injEq] at hev
        exact hev.1.symm
      | cons i rest =>
        simp only [compileInstrs] at hcomp
        cases hci : compileInstr i with
        | none => rw [hci] at hcomp; cases hcomp
        | some ci =>
          cases hcr : compileInstrs rest with
          | none => rw [hci, hcr] at hcomp; cases hcomp
          | some cr =>
            simp only [Wasm.byteEvalInstrs] at hev
            cases hi : Wasm.byteEvalInstr env f i ws with
            | trap _ => rw [hi] at hev; cases hev
            | ok ci' st' =>
              have hcn := ihI i ci ws ci' st' hci hi
              subst hcn
              rw [hi] at hev
              exact ihIs rest cr st' ctrl ws' hcr hev

end WasmToX86
