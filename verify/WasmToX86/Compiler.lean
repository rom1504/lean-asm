import Wasm.Syntax
import Wasm.Decode
import Wasm.Eval
import WasmToX86.X86Syntax

/-!
  `WasmToX86.Compiler` — Pure Lean Wasm32 → x86-64 lowering compiler covering
  all 51 non-`call_indirect` Wasm32 opcodes of `Wasm.Instr` (100% of
  `VERIFY_PROFILE=1` `verifyKernelEnv`):
  - Full structured control flow (`block`, `loop`, `ifElse`, `br`, `brIf`, `ret`, `call`, `unreachable`)
  - All `i32` ALU, shift, comparison, load/store, local/global, `select`, `drop`, `nop` ops
  - All `i64` ops (`i64.const`, `i64.load`, `i64.store`, `i64.eq`, `i64.ne`, `i64.or`, `i64.shl`, `i64.extend_i32_u`)
  - Bulk memory ops (`memory.copy` → `REP MOVSB`, `memory.fill` → `REP STOSB`)

  ### ABI Convention
  - `r12` (`regMemBase`)     : Wasm32 linear memory base pointer (`Wasm.ByteMem`)
  - `r13` (`regLocalsBase`)  : Current function locals frame base pointer
  - `r14` (`regGlobalsBase`) : Module globals array base pointer
  - `rsp` (`regStackPtr`)    : Wasm32 operand value stack pointer (`vStack`)
  - `rax` / `rcx` / `rdx` / `r8` / `rsi` / `rdi` : Scratch / bulk-memory registers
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
def regScratch3    : Reg := .r8

/-- Maps Wasm function index to `(entryPC, numParams, numResults)` in a linked x86-64 program. -/
abbrev CallMap := Nat → Option (Nat × Nat × Nat)

/-- Empty call map (for standalone single-function compilation without external calls). -/
def emptyCallMap : CallMap := fun _ => none

/-- Build a `CallMap` from a `Wasm.ModuleEnv` and entry-PC assignment. -/
def envCallMap (env : Wasm.ModuleEnv) (entryOf : Nat → Nat := id) : CallMap :=
  fun fidx =>
    match env fidx with
    | some spec => some (entryOf fidx, spec.numParams, spec.numResults)
    | none => none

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

/-- Pop `lo :: hi` from the 32-bit operand stack and pack into 64-bit register `dst`
    (requires `dst ∉ {.rcx, .rdx}`). -/
def emitPack64 (dst : Reg) : List X86Instr :=
  [.pop dst, .pop .rdx, .movImm32 .rcx 32, .shl64 .rdx, .or64 dst .rdx]

/-- Unpack 64-bit register `src` onto the 32-bit operand stack as `u64Lo :: u64Hi`
    (requires `src ∉ {.rcx, .rdx}`). -/
def emitUnpack64 (src : Reg) : List X86Instr :=
  [.mov .rdx src, .movImm32 .rcx 32, .shr64 .rdx, .push .rdx, .push src]

mutual
  /-- Exact compiled instruction count of a Wasm32 instruction (independent of PC/labels). -/
  def compiledLen : Wasm.Instr → Nat
    | .nop | .unreachable | .drop | .ret | .br _ | .call _ => 1
    | .localGet _ | .localSet _ | .globalGet _ | .globalSet _ | .i32Const _ => 2
    | .localTee _ | .i32Load _ _ | .i32Load8U _ _ | .i32Store _ _ | .i32Store8 _ _ | .brIf _ => 3
    | .i32Add | .i32Sub | .i32Mul | .i32And | .i32Or | .i32Xor
    | .i32Shl | .i32ShrU | .i32ShrS | .i64ExtendI32U | .memoryCopy | .memoryFill => 4
    | .i32Eqz => 5
    | .select | .i32Eq | .i32Ne | .i32LtS | .i32LtU | .i32GtS | .i32GtU
    | .i32LeS | .i32LeU | .i32GeS | .i32GeU | .i64Const _ => 6
    | .i64Load _ _ | .i64Store _ _ => 7
    | .i64Eq | .i64Ne => 14
    | .i64Or => 16
    | .i64Shl => 17
    | .block _ body | .loop _ body => compiledLenList body
    | .ifElse _ t e => 3 + compiledLenList t + 1 + compiledLenList e
    | .callIndirect _ _ => 0

  /-- Exact compiled instruction count of a Wasm32 instruction list. -/
  def compiledLenList : List Wasm.Instr → Nat
    | [] => 0
    | i :: rest => compiledLen i + compiledLenList rest
end

mutual
  /-- Compile a single Wasm32 instruction at program counter `pc` with structured
      branch-target stack `labels` (innermost first), function epilogue `retPC`,
      and direct-call table `cm`. -/
  def compileInstrAt (cm : CallMap) (pc : Nat) (labels : List Nat) (retPC : Nat) :
      Wasm.Instr → Option (List X86Instr)
    | .nop => some [.nop]
    | .unreachable => some [.ud2]
    | .drop => some [.pop .rax]
    | .select =>
      some [.pop .rcx, .pop .rdx, .pop .rax, .test32 .rcx .rcx, .cmovcc .e .rax .rdx, .push .rax]
    | .ret => some [.jmp ((retPC : Int) - (pc + 1 : Int))]
    | .br d =>
      match labels[d]? with
      | some tgt => some [.jmp ((tgt : Int) - (pc + 1 : Int))]
      | none => none
    | .brIf d =>
      match labels[d]? with
      | some tgt => some [.pop .rax, .test32 .rax .rax, .jcc .ne ((tgt : Int) - (pc + 3 : Int))]
      | none => none
    | .call fidx =>
      match cm fidx with
      | some (tgt, np, nr) => some [.call tgt np nr]
      | none => none
    | .localGet idx => some [.loadLocal .rax idx, .push .rax]
    | .localSet idx => some [.pop .rax, .storeLocal idx .rax]
    | .localTee idx => some [.pop .rax, .storeLocal idx .rax, .push .rax]
    | .globalGet idx => some [.loadGlobal .rax idx, .push .rax]
    | .globalSet idx => some [.pop .rax, .storeGlobal idx .rax]
    | .i32Const v => some [.movImm32 .rax v, .push .rax]
    | .i64Const v => some ([.movImm64 .rax v] ++ emitUnpack64 .rax)
    | .i32Load _ offset => some [.pop .rax, .load32 .rax .rax offset, .push .rax]
    | .i64Load _ offset => some ([.pop .rax, .load64 .rax .rax offset] ++ emitUnpack64 .rax)
    | .i32Load8U _ offset => some [.pop .rax, .load8u .rax .rax offset, .push .rax]
    | .i32Store _ offset => some [.pop .rdx, .pop .rax, .store32 .rax offset .rdx]
    | .i64Store _ offset => some (emitPack64 .r8 ++ [.pop .rax, .store64 .rax offset .r8])
    | .i32Store8 _ offset => some [.pop .rdx, .pop .rax, .store8 .rax offset .rdx]
    | .memoryCopy => some [.pop .rcx, .pop .rsi, .pop .rdi, .repMovsb]
    | .memoryFill => some [.pop .rcx, .pop .rax, .pop .rdi, .repStosb]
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
    | .i64Eq  => some (emitPack64 .r8 ++ emitPack64 .rax ++
                       [.cmp64 .rax .r8, .setcc .e .rax, .movzx8 .rax .rax, .push .rax])
    | .i64Ne  => some (emitPack64 .r8 ++ emitPack64 .rax ++
                       [.cmp64 .rax .r8, .setcc .ne .rax, .movzx8 .rax .rax, .push .rax])
    | .i32Add  => some (emitBinOp .add32)
    | .i32Sub  => some (emitBinOp .sub32)
    | .i32Mul  => some (emitBinOp .imul32)
    | .i32And  => some (emitBinOp .and32)
    | .i32Or   => some (emitBinOp .or32)
    | .i32Xor  => some (emitBinOp .xor32)
    | .i32Shl  => some (emitShift .shl32)
    | .i32ShrU => some (emitShift .shr32)
    | .i32ShrS => some (emitShift .sar32)
    | .i64Or   => some (emitPack64 .r8 ++ emitPack64 .rax ++ [.or64 .rax .r8] ++ emitUnpack64 .rax)
    | .i64Shl  => some (emitPack64 .r8 ++ emitPack64 .rax ++ [.mov .rcx .r8, .shl64 .rax] ++ emitUnpack64 .rax)
    | .i64ExtendI32U => some [.pop .rax, .movImm32 .rdx 0, .push .rdx, .push .rax]
    | .block _ body =>
      let endPC := pc + compiledLenList body
      compileInstrsAt cm pc (endPC :: labels) retPC body
    | .loop _ body =>
      compileInstrsAt cm pc (pc :: labels) retPC body
    | .ifElse _ thenBody elseBody =>
      let ctLen := compiledLenList thenBody
      let ceLen := compiledLenList elseBody
      let endPC := pc + 3 + ctLen + 1 + ceLen
      match compileInstrsAt cm (pc + 3) (endPC :: labels) retPC thenBody,
            compileInstrsAt cm (pc + 3 + ctLen + 1) (endPC :: labels) retPC elseBody with
      | some ct, some ce =>
        some ([.pop .rax, .test32 .rax .rax, .jcc .e (ctLen + 1 : Int)] ++
              ct ++ [.jmp (ceLen : Int)] ++ ce)
      | _, _ => none
    | .callIndirect _ _ => none

  /-- Compile a list of Wasm32 instructions sequentially starting at `pc`. -/
  def compileInstrsAt (cm : CallMap) (pc : Nat) (labels : List Nat) (retPC : Nat) :
      List Wasm.Instr → Option (List X86Instr)
    | [] => some []
    | i :: rest =>
      match compileInstrAt cm pc labels retPC i,
            compileInstrsAt cm (pc + compiledLen i) labels retPC rest with
      | some ci, some cr => some (ci ++ cr)
      | _, _ => none
end

/-- Standalone single-instruction compiler (no enclosing labels or external calls). -/
def compileInstr (i : Wasm.Instr) : Option (List X86Instr) :=
  compileInstrAt emptyCallMap 0 [] (compiledLen i) i

/-- Standalone instruction-list compiler (no enclosing labels or external calls). -/
def compileInstrs (is : List Wasm.Instr) : Option (List X86Instr) :=
  compileInstrsAt emptyCallMap 0 [] (compiledLenList is) is

/-- Compile a decoded `Wasm.FuncBody` at `base` using call map `cm`. -/
def compileBodyWith (cm : CallMap) (base : Nat) (body : Wasm.FuncBody) : Option (List X86Instr) :=
  compileInstrsAt cm base [] (base + compiledLenList body.instrs) body.instrs

/-- Compile a standalone decoded `Wasm.FuncBody` at PC 0. -/
def compileBody (body : Wasm.FuncBody) : Option (List X86Instr) :=
  compileBodyWith emptyCallMap 0 body

/-- Decode raw Wasm32 function body bytes and compile with call map `cm`. -/
def compileRawFuncWith (cm : CallMap) (rawBytes : List UInt8) : Option (List X86Instr) :=
  match Wasm.Decode.decodeBody rawBytes with
  | none => none
  | some body => compileBodyWith cm 0 body

/-- Decode raw Wasm32 function body bytes and compile standalone (no external calls). -/
def compileRawFunc (rawBytes : List UInt8) : Option (List X86Instr) :=
  compileRawFuncWith emptyCallMap rawBytes

/-- Look up function `fidx` in `env`, decode, and compile standalone. -/
def compileFunc (env : Wasm.ModuleEnv) (fidx : Nat) : Option (List X86Instr) :=
  match env fidx with
  | none => none
  | some spec => compileRawFunc spec.rawBytes

/-- Look up function `fidx` in `env`, decode, and compile with direct-call table `cm`. -/
def compileFuncWith (cm : CallMap) (env : Wasm.ModuleEnv) (fidx : Nat) : Option (List X86Instr) :=
  match env fidx with
  | none => none
  | some spec => compileRawFuncWith cm spec.rawBytes

/-- Look up function `fidx` in `env`, decode, and compile with `envCallMap env`. -/
def compileFuncLinked (env : Wasm.ModuleEnv) (fidx : Nat) : Option (List X86Instr) :=
  compileFuncWith (envCallMap env) env fidx

-- =============================================================================
-- Exact Compiled-Length Invariance
-- =============================================================================

mutual
  theorem compileInstrAt_length (cm : CallMap) (pc : Nat) (labels : List Nat) (retPC : Nat) :
      ∀ (i : Wasm.Instr) (code : List X86Instr),
        compileInstrAt cm pc labels retPC i = some code →
        code.length = compiledLen i
    | .block _ body, code, h =>
      compileInstrsAt_length cm pc ((pc + compiledLenList body) :: labels) retPC body code h
    | .loop _ body, code, h =>
      compileInstrsAt_length cm pc (pc :: labels) retPC body code h
    | .ifElse _ t e, code, h => by
      simp only [compileInstrAt] at h
      cases hct : compileInstrsAt cm (pc + 3) ((pc + 3 + compiledLenList t + 1 + compiledLenList e) :: labels) retPC t with
      | none => simp [hct] at h
      | some ct =>
        cases hce : compileInstrsAt cm (pc + 3 + compiledLenList t + 1) ((pc + 3 + compiledLenList t + 1 + compiledLenList e) :: labels) retPC e with
        | none => simp [hct, hce] at h
        | some ce =>
          simp only [hct, hce, Option.some.injEq] at h; subst h
          have ht := compileInstrsAt_length cm _ _ _ t ct hct
          have he := compileInstrsAt_length cm _ _ _ e ce hce
          simp [compiledLen, ht, he]; omega
    | .br d, code, h => by
      simp only [compileInstrAt] at h
      cases hlab : labels[d]? with
      | none => simp [hlab] at h
      | some tgt => simp only [hlab, Option.some.injEq] at h; subst h; rfl
    | .brIf d, code, h => by
      simp only [compileInstrAt] at h
      cases hlab : labels[d]? with
      | none => simp [hlab] at h
      | some tgt => simp only [hlab, Option.some.injEq] at h; subst h; rfl
    | .call fidx, code, h => by
      simp only [compileInstrAt] at h
      cases hcm : cm fidx with
      | none => simp [hcm] at h
      | some v => simp only [hcm, Option.some.injEq] at h; subst h; rfl
    | .callIndirect _ _, _, h => by simp [compileInstrAt] at h
    | .nop, _, h | .unreachable, _, h | .drop, _, h | .select, _, h | .ret, _, h
    | .localGet _, _, h | .localSet _, _, h | .localTee _, _, h
    | .globalGet _, _, h | .globalSet _, _, h | .i32Const _, _, h | .i64Const _, _, h
    | .i32Load _ _, _, h | .i64Load _ _, _, h | .i32Load8U _ _, _, h
    | .i32Store _ _, _, h | .i64Store _ _, _, h | .i32Store8 _ _, _, h
    | .memoryCopy, _, h | .memoryFill, _, h
    | .i32Eqz, _, h | .i32Eq, _, h | .i32Ne, _, h | .i32LtS, _, h | .i32LtU, _, h
    | .i32GtS, _, h | .i32GtU, _, h | .i32LeS, _, h | .i32LeU, _, h | .i32GeS, _, h | .i32GeU, _, h
    | .i64Eq, _, h | .i64Ne, _, h
    | .i32Add, _, h | .i32Sub, _, h | .i32Mul, _, h | .i32And, _, h | .i32Or, _, h | .i32Xor, _, h
    | .i32Shl, _, h | .i32ShrU, _, h | .i32ShrS, _, h
    | .i64Or, _, h | .i64Shl, _, h | .i64ExtendI32U, _, h => by
      simp only [compileInstrAt, Option.some.injEq] at h; subst h; rfl

  theorem compileInstrsAt_length (cm : CallMap) (pc : Nat) (labels : List Nat) (retPC : Nat) :
      ∀ (is : List Wasm.Instr) (code : List X86Instr),
        compileInstrsAt cm pc labels retPC is = some code →
        code.length = compiledLenList is
    | [], code, h => by
      simp only [compileInstrsAt, Option.some.injEq] at h; subst h; rfl
    | i :: rest, code, h => by
      simp only [compileInstrsAt] at h
      cases hci : compileInstrAt cm pc labels retPC i with
      | none => simp [hci] at h
      | some ci =>
        cases hcr : compileInstrsAt cm (pc + compiledLen i) labels retPC rest with
        | none => simp [hci, hcr] at h
        | some cr =>
          simp only [hci, hcr, Option.some.injEq] at h; subst h
          have hi := compileInstrAt_length cm pc labels retPC i ci hci
          have hr := compileInstrsAt_length cm (pc + compiledLen i) labels retPC rest cr hcr
          simp [compiledLenList, hi, hr]
end

end WasmToX86
