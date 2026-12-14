import WasmToX86.X86Syntax
import WasmToX86.Compiler
import WasmToX86.Flags
import WasmToX86.StepLemmas
import WasmToX86.StepLemmas64

/-!
  `WasmToX86.SimLeaf` — `CtrlTarget`, `ProgLinked`, branch step helpers, and
  zero-axiom forward simulation for all 46 non-recursive leaf Wasm32 opcodes
  (`i32`, `i64`, `memory.copy`, `memory.fill`, `br`, `brIf`, `ret`, `unreachable`).
-/

namespace WasmToX86

/-- Control-flow target invariant relating Wasm `Control` to resulting x86-64 `pc`. -/
def CtrlTarget (ctrl : Wasm.Control) (fallthrough : Nat) (labels : List Nat) (retPC : Nat) (pc : Nat) : Prop :=
  match ctrl with
  | .normal => pc = fallthrough
  | .br d   => labels[d]? = some pc
  | .ret    => pc = retPC

/-- Every function in `cm` is decoded, compiled with `cm`, and embedded at its
    entry PC followed by `.ret` in `prog`. -/
def ProgLinked (env : Wasm.ModuleEnv) (cm : CallMap) (prog : List X86Instr) : Prop :=
  ∀ fidx target numParams numResults spec body,
    cm fidx = some (target, numParams, numResults) →
    env fidx = some spec →
    Wasm.Decode.decodeBody spec.rawBytes = some body →
    numParams = spec.numParams ∧ numResults = spec.numResults ∧
    ∃ code,
      compileInstrsAt cm target [] (target + compiledLenList body.instrs) body.instrs = some code ∧
      CodeAt prog target (code ++ [.ret])

/-- `ProgLinked` holds vacuously for `emptyCallMap`. -/
theorem ProgLinked_empty (env : Wasm.ModuleEnv) (prog : List X86Instr) :
    ProgLinked env emptyCallMap prog := by
  intro _ _ _ _ _ _ hcm; cases hcm

/-- Predicate identifying the 46 non-recursive leaf Wasm32 instructions. -/
def isLeafInstr : Wasm.Instr → Bool
  | .block _ _ | .loop _ _ | .ifElse _ _ _ | .call _ | .callIndirect _ _ => false
  | _ => true

/-- Zero-axiom forward simulation for all 46 non-recursive leaf Wasm32 opcodes. -/
theorem sim_leaf_instr (env : Wasm.ModuleEnv) (cm : CallMap) (f : Nat)
    (instr : Wasm.Instr) (hleaf : isLeafInstr instr = true)
    (base : Nat) (labels : List Nat) (retPC : Nat) (code : List X86Instr)
    (ws ws' : Wasm.ByteState) (ctrl : Wasm.Control)
    (prog : List X86Instr) (xs : X86State)
    (hcomp : compileInstrAt cm base labels retPC instr = some code)
    (hev : Wasm.byteEvalInstr env (f + 1) instr ws = .ok ctrl ws')
    (hcode : CodeAt prog base code) (hrel : StateRel ws xs) (hpc : xs.pc = base) :
    ∃ steps xs', x86StepN prog steps xs = .ok xs' ∧
      CtrlTarget ctrl (base + code.length) labels retPC xs'.pc ∧
      StateRel ws' xs' ∧ xs'.callStk = xs.callStk := by
  cases instr with
  | block _ _ | loop _ _ | ifElse _ _ _ | call _ | callIndirect _ _ =>
    simp [isLeafInstr] at hleaf
  | unreachable => simp [Wasm.byteEvalInstr] at hev
  | nop =>
    simp only [compileInstrAt, Option.some.injEq] at hcomp; subst hcomp
    simp only [Wasm.byteEvalInstr, Wasm.ByteEvalResult.ok.injEq] at hev
    obtain ⟨rfl, rfl⟩ := hev
    have h0 : prog[base]? = some .nop := by simpa using hcode 0 (by decide)
    refine ⟨1, ?_, ?_, ?_, ?_, ?_⟩
    case refine_2 => simp only [x86StepN, x86Step, hrel.notHalted, hpc, h0, Bool.false_eq_true, ↓reduceIte]; rfl
    · rfl
    · exact ⟨rfl, hrel.stackEq, hrel.localsEq, hrel.globalsEq, hrel.memEq⟩
    · rfl
  | drop =>
    simp only [compileInstrAt, Option.some.injEq] at hcomp; subst hcomp
    simp only [Wasm.byteEvalInstr] at hev
    rcases hstk : ws.stack with _ | ⟨v, rest⟩
    · simp [hstk] at hev
    · simp only [hstk, Wasm.ByteEvalResult.ok.injEq] at hev; obtain ⟨rfl, rfl⟩ := hev
      have h0 : prog[base]? = some (.pop .rax) := by simpa using hcode 0 (by decide)
      have hxs : xs.vStack = v :: rest := hrel.stackEq.trans hstk
      refine ⟨1, ?_, ?_, ?_, ?_, ?_⟩
      case refine_2 =>
        simp only [x86StepN, x86Step, X86State.set32, X86State.set64, hrel.notHalted, hpc, hxs,
          h0, Bool.false_eq_true, ↓reduceIte]; rfl
      · rfl
      · exact ⟨rfl, rfl, hrel.localsEq, hrel.globalsEq, hrel.memEq⟩
      · rfl
  | select =>
    simp only [compileInstrAt, Option.some.injEq] at hcomp; subst hcomp
    simp only [Wasm.byteEvalInstr] at hev
    rcases hstk : ws.stack with _ | ⟨c, _ | ⟨v2, _ | ⟨v1, rest⟩⟩⟩ <;> try (simp [hstk] at hev; done)
    simp only [hstk, Wasm.ByteEvalResult.ok.injEq] at hev; obtain ⟨rfl, rfl⟩ := hev
    obtain ⟨xs', hrun, hpc', hnh', hst', hlo', hgl', hme', hcs'⟩ :=
      step_select prog base xs c v2 v1 rest hcode hrel.notHalted hpc (hrel.stackEq.trans hstk)
    exact ⟨6, xs', hrun, hpc',
      ⟨hnh', hst', hlo'.trans hrel.localsEq, hgl'.trans hrel.globalsEq, hme'.trans hrel.memEq⟩, hcs'⟩
  | ret =>
    simp only [compileInstrAt, Option.some.injEq] at hcomp; subst hcomp
    simp only [Wasm.byteEvalInstr, Wasm.ByteEvalResult.ok.injEq] at hev; obtain ⟨rfl, rfl⟩ := hev
    obtain ⟨xs', hrun, hpc', hnh', hst', hlo', hgl', hme', hcs'⟩ :=
      step_jmp_target prog base retPC xs hcode hrel.notHalted hpc
    exact ⟨1, xs', hrun, hpc',
      ⟨hnh', hst'.trans hrel.stackEq, hlo'.trans hrel.localsEq, hgl'.trans hrel.globalsEq, hme'.trans hrel.memEq⟩, hcs'⟩
  | br d =>
    simp only [compileInstrAt] at hcomp
    rcases hlab : labels[d]? with _ | tgt
    · simp [hlab] at hcomp
    · simp only [hlab, Option.some.injEq] at hcomp; subst hcomp
      simp only [Wasm.byteEvalInstr, Wasm.ByteEvalResult.ok.injEq] at hev; obtain ⟨rfl, rfl⟩ := hev
      obtain ⟨xs', hrun, hpc', hnh', hst', hlo', hgl', hme', hcs'⟩ :=
        step_jmp_target prog base tgt xs hcode hrel.notHalted hpc
      exact ⟨1, xs', hrun, by simpa [CtrlTarget, hpc'] using hlab,
        ⟨hnh', hst'.trans hrel.stackEq, hlo'.trans hrel.localsEq, hgl'.trans hrel.globalsEq, hme'.trans hrel.memEq⟩, hcs'⟩
  | brIf d =>
    simp only [compileInstrAt] at hcomp
    rcases hlab : labels[d]? with _ | tgt
    · simp [hlab] at hcomp
    · simp only [hlab, Option.some.injEq] at hcomp; subst hcomp
      simp only [Wasm.byteEvalInstr] at hev
      rcases hstk : ws.stack with _ | ⟨c, rest⟩
      · simp [hstk] at hev
      · simp only [hstk] at hev
        obtain ⟨xs', hrun, hpc', hnh', hst', hlo', hgl', hme', hcs'⟩ :=
          step_brIf prog base tgt xs c rest hcode hrel.notHalted hpc (hrel.stackEq.trans hstk)
        by_cases hc : (c != 0) = true
        · simp only [hc, ↓reduceIte, Wasm.ByteEvalResult.ok.injEq] at hev hpc'; obtain ⟨rfl, rfl⟩ := hev
          exact ⟨3, xs', hrun, by simpa [CtrlTarget, hpc'] using hlab,
            ⟨hnh', hst', hlo'.trans hrel.localsEq, hgl'.trans hrel.globalsEq, hme'.trans hrel.memEq⟩, hcs'⟩
        · simp only [hc, Bool.false_eq_true, ↓reduceIte, Wasm.ByteEvalResult.ok.injEq] at hev hpc'; obtain ⟨rfl, rfl⟩ := hev
          exact ⟨3, xs', hrun, by simpa [CtrlTarget] using hpc',
            ⟨hnh', hst', hlo'.trans hrel.localsEq, hgl'.trans hrel.globalsEq, hme'.trans hrel.memEq⟩, hcs'⟩
  | localGet idx =>
    simp only [compileInstrAt, Option.some.injEq] at hcomp; subst hcomp
    simp only [Wasm.byteEvalInstr, Wasm.ByteEvalResult.ok.injEq] at hev; obtain ⟨rfl, rfl⟩ := hev
    obtain ⟨xs', hrun, hpc', hnh', hst', hlo', hgl', hme', hcs'⟩ :=
      step_pushVal prog base (.loadLocal .rax idx) (xs.locals idx) xs rfl hcode hrel.notHalted hpc
    exact ⟨2, xs', hrun, hpc', ⟨hnh', by simp [hst', hrel.localsEq, hrel.stackEq],
      hlo'.trans hrel.localsEq, hgl'.trans hrel.globalsEq, hme'.trans hrel.memEq⟩, hcs'⟩
  | globalGet idx =>
    simp only [compileInstrAt, Option.some.injEq] at hcomp; subst hcomp
    simp only [Wasm.byteEvalInstr, Wasm.ByteEvalResult.ok.injEq] at hev; obtain ⟨rfl, rfl⟩ := hev
    obtain ⟨xs', hrun, hpc', hnh', hst', hlo', hgl', hme', hcs'⟩ :=
      step_pushVal prog base (.loadGlobal .rax idx) (xs.globals idx) xs rfl hcode hrel.notHalted hpc
    exact ⟨2, xs', hrun, hpc', ⟨hnh', by simp [hst', hrel.globalsEq, hrel.stackEq],
      hlo'.trans hrel.localsEq, hgl'.trans hrel.globalsEq, hme'.trans hrel.memEq⟩, hcs'⟩
  | i32Const v =>
    simp only [compileInstrAt, Option.some.injEq] at hcomp; subst hcomp
    simp only [Wasm.byteEvalInstr, Wasm.ByteEvalResult.ok.injEq] at hev; obtain ⟨rfl, rfl⟩ := hev
    obtain ⟨xs', hrun, hpc', hnh', hst', hlo', hgl', hme', hcs'⟩ :=
      step_pushVal prog base (.movImm32 .rax v) v xs rfl hcode hrel.notHalted hpc
    exact ⟨2, xs', hrun, hpc', ⟨hnh', by simp [hst', hrel.stackEq],
      hlo'.trans hrel.localsEq, hgl'.trans hrel.globalsEq, hme'.trans hrel.memEq⟩, hcs'⟩
  | i64Const v =>
    simp only [compileInstrAt, Option.some.injEq] at hcomp; subst hcomp
    simp only [Wasm.byteEvalInstr, Wasm.ByteEvalResult.ok.injEq] at hev; obtain ⟨rfl, rfl⟩ := hev
    obtain ⟨xs', hrun, hpc', hnh', hst', hlo', hgl', hme', hcs'⟩ :=
      step_i64Const prog base v xs hcode hrel.notHalted hpc
    exact ⟨6, xs', hrun, hpc', ⟨hnh', by simp [hst', hrel.stackEq],
      hlo'.trans hrel.localsEq, hgl'.trans hrel.globalsEq, hme'.trans hrel.memEq⟩, hcs'⟩
  | localSet idx =>
    simp only [compileInstrAt, Option.some.injEq] at hcomp; subst hcomp
    simp only [Wasm.byteEvalInstr] at hev
    rcases hstk : ws.stack with _ | ⟨v, rest⟩
    · simp [hstk] at hev
    · simp only [hstk, Wasm.ByteEvalResult.ok.injEq] at hev; obtain ⟨rfl, rfl⟩ := hev
      obtain ⟨xs', hrun, hpc', hnh', hst', hlo', hgl', hme', hcs'⟩ :=
        step_localSet prog base idx xs v rest hcode hrel.notHalted hpc (hrel.stackEq.trans hstk)
      exact ⟨2, xs', hrun, hpc',
        ⟨hnh', hst', by simp [hlo', hrel.localsEq], hgl'.trans hrel.globalsEq, hme'.trans hrel.memEq⟩, hcs'⟩
  | localTee idx =>
    simp only [compileInstrAt, Option.some.injEq] at hcomp; subst hcomp
    simp only [Wasm.byteEvalInstr] at hev
    rcases hstk : ws.stack with _ | ⟨v, rest⟩
    · simp [hstk] at hev
    · simp only [hstk, Wasm.ByteEvalResult.ok.injEq] at hev; obtain ⟨rfl, rfl⟩ := hev
      obtain ⟨xs', hrun, hpc', hnh', hst', hlo', hgl', hme', hcs'⟩ :=
        step_localTee prog base idx xs v rest hcode hrel.notHalted hpc (hrel.stackEq.trans hstk)
      exact ⟨3, xs', hrun, hpc',
        ⟨hnh', hst', by simp [hlo', hrel.localsEq], hgl'.trans hrel.globalsEq, hme'.trans hrel.memEq⟩, hcs'⟩
  | globalSet idx =>
    simp only [compileInstrAt, Option.some.injEq] at hcomp; subst hcomp
    simp only [Wasm.byteEvalInstr] at hev
    rcases hstk : ws.stack with _ | ⟨v, rest⟩
    · simp [hstk] at hev
    · simp only [hstk, Wasm.ByteEvalResult.ok.injEq] at hev; obtain ⟨rfl, rfl⟩ := hev
      obtain ⟨xs', hrun, hpc', hnh', hst', hlo', hgl', hme', hcs'⟩ :=
        step_globalSet prog base idx xs v rest hcode hrel.notHalted hpc (hrel.stackEq.trans hstk)
      exact ⟨2, xs', hrun, hpc',
        ⟨hnh', hst', hlo'.trans hrel.localsEq, by simp [hgl', hrel.globalsEq], hme'.trans hrel.memEq⟩, hcs'⟩
  | i32Load _ offset =>
    simp only [compileInstrAt, Option.some.injEq] at hcomp; subst hcomp
    simp only [Wasm.byteEvalInstr] at hev
    rcases hstk : ws.stack with _ | ⟨baddr, rest⟩; · simp [hstk] at hev
    simp only [hstk] at hev
    rcases hea : Wasm.effectiveAddr baddr offset with _ | ea; · simp [hea] at hev
    simp only [hea] at hev
    rcases hld : ws.mem.load32 ea with _ | v; · simp [hld] at hev
    simp only [hld, Wasm.ByteEvalResult.ok.injEq] at hev; obtain ⟨rfl, rfl⟩ := hev
    obtain ⟨xs', hrun, hpc', hnh', hst', hlo', hgl', hme', hcs'⟩ :=
      step_load32 prog base offset xs baddr ea v rest hcode hrel.notHalted hpc
        (hrel.stackEq.trans hstk) hea (hrel.memEq ▸ hld)
    exact ⟨3, xs', hrun, hpc',
      ⟨hnh', hst', hlo'.trans hrel.localsEq, hgl'.trans hrel.globalsEq, hme'.trans hrel.memEq⟩, hcs'⟩
  | i64Load _ offset =>
    simp only [compileInstrAt, Option.some.injEq] at hcomp; subst hcomp
    simp only [Wasm.byteEvalInstr] at hev
    rcases hstk : ws.stack with _ | ⟨baddr, rest⟩; · simp [hstk] at hev
    simp only [hstk] at hev
    rcases hea : Wasm.effectiveAddr baddr offset with _ | ea; · simp [hea] at hev
    simp only [hea] at hev
    rcases hld : ws.mem.load64 ea with _ | v; · simp [hld] at hev
    simp only [hld, Wasm.ByteEvalResult.ok.injEq] at hev; obtain ⟨rfl, rfl⟩ := hev
    obtain ⟨xs', hrun, hpc', hnh', hst', hlo', hgl', hme', hcs'⟩ :=
      step_i64Load prog base offset xs baddr ea v rest hcode hrel.notHalted hpc
        (hrel.stackEq.trans hstk) hea (hrel.memEq ▸ hld)
    exact ⟨7, xs', hrun, hpc',
      ⟨hnh', hst', hlo'.trans hrel.localsEq, hgl'.trans hrel.globalsEq, hme'.trans hrel.memEq⟩, hcs'⟩
  | i32Load8U _ offset =>
    simp only [compileInstrAt, Option.some.injEq] at hcomp; subst hcomp
    simp only [Wasm.byteEvalInstr] at hev
    rcases hstk : ws.stack with _ | ⟨baddr, rest⟩; · simp [hstk] at hev
    simp only [hstk] at hev
    rcases hea : Wasm.effectiveAddr baddr offset with _ | ea; · simp [hea] at hev
    simp only [hea] at hev
    rcases hld : ws.mem.load8U ea with _ | v; · simp [hld] at hev
    simp only [hld, Wasm.ByteEvalResult.ok.injEq] at hev; obtain ⟨rfl, rfl⟩ := hev
    obtain ⟨xs', hrun, hpc', hnh', hst', hlo', hgl', hme', hcs'⟩ :=
      step_load8u prog base offset xs baddr ea v rest hcode hrel.notHalted hpc
        (hrel.stackEq.trans hstk) hea (hrel.memEq ▸ hld)
    exact ⟨3, xs', hrun, hpc',
      ⟨hnh', hst', hlo'.trans hrel.localsEq, hgl'.trans hrel.globalsEq, hme'.trans hrel.memEq⟩, hcs'⟩
  | i32Store _ offset =>
    simp only [compileInstrAt, Option.some.injEq] at hcomp; subst hcomp
    simp only [Wasm.byteEvalInstr] at hev
    rcases hstk : ws.stack with _ | ⟨val, _ | ⟨baddr, rest⟩⟩ <;> try (simp [hstk] at hev; done)
    simp only [hstk] at hev
    rcases hea : Wasm.effectiveAddr baddr offset with _ | ea; · simp [hea] at hev
    simp only [hea] at hev
    rcases hst : ws.mem.store32 ea val with _ | mem'; · simp [hst] at hev
    simp only [hst, Wasm.ByteEvalResult.ok.injEq] at hev; obtain ⟨rfl, rfl⟩ := hev
    obtain ⟨xs', hrun, hpc', hnh', hst', hlo', hgl', hme', hcs'⟩ :=
      step_store32 prog base offset xs val baddr ea rest mem' hcode hrel.notHalted hpc
        (hrel.stackEq.trans hstk) hea (hrel.memEq ▸ hst)
    exact ⟨3, xs', hrun, hpc',
      ⟨hnh', hst', hlo'.trans hrel.localsEq, hgl'.trans hrel.globalsEq, hme'⟩, hcs'⟩
  | i64Store _ offset =>
    simp only [compileInstrAt, Option.some.injEq] at hcomp; subst hcomp
    simp only [Wasm.byteEvalInstr] at hev
    rcases hstk : ws.stack with _ | ⟨lo, _ | ⟨hi, _ | ⟨baddr, rest⟩⟩⟩ <;> try (simp [hstk] at hev; done)
    simp only [hstk] at hev
    rcases hea : Wasm.effectiveAddr baddr offset with _ | ea; · simp [hea] at hev
    simp only [hea] at hev
    rcases hst : ws.mem.store64 ea (Wasm.u64OfHalves lo hi) with _ | mem'; · simp [hst] at hev
    simp only [hst, Wasm.ByteEvalResult.ok.injEq] at hev; obtain ⟨rfl, rfl⟩ := hev
    obtain ⟨xs', hrun, hpc', hnh', hst', hlo', hgl', hme', hcs'⟩ :=
      step_i64Store prog base offset xs lo hi baddr ea rest mem' hcode hrel.notHalted hpc
        (hrel.stackEq.trans hstk) hea (hrel.memEq ▸ hst)
    exact ⟨7, xs', hrun, hpc',
      ⟨hnh', hst', hlo'.trans hrel.localsEq, hgl'.trans hrel.globalsEq, hme'⟩, hcs'⟩
  | i32Store8 _ offset =>
    simp only [compileInstrAt, Option.some.injEq] at hcomp; subst hcomp
    simp only [Wasm.byteEvalInstr] at hev
    rcases hstk : ws.stack with _ | ⟨val, _ | ⟨baddr, rest⟩⟩ <;> try (simp [hstk] at hev; done)
    simp only [hstk] at hev
    rcases hea : Wasm.effectiveAddr baddr offset with _ | ea; · simp [hea] at hev
    simp only [hea] at hev
    rcases hst : ws.mem.store8 ea val with _ | mem'; · simp [hst] at hev
    simp only [hst, Wasm.ByteEvalResult.ok.injEq] at hev; obtain ⟨rfl, rfl⟩ := hev
    obtain ⟨xs', hrun, hpc', hnh', hst', hlo', hgl', hme', hcs'⟩ :=
      step_store8 prog base offset xs val baddr ea rest mem' hcode hrel.notHalted hpc
        (hrel.stackEq.trans hstk) hea (hrel.memEq ▸ hst)
    exact ⟨3, xs', hrun, hpc',
      ⟨hnh', hst', hlo'.trans hrel.localsEq, hgl'.trans hrel.globalsEq, hme'⟩, hcs'⟩
  | memoryCopy =>
    simp only [compileInstrAt, Option.some.injEq] at hcomp; subst hcomp
    simp only [Wasm.byteEvalInstr] at hev
    rcases hstk : ws.stack with _ | ⟨len, _ | ⟨src, _ | ⟨dst, rest⟩⟩⟩ <;> try (simp [hstk] at hev; done)
    simp only [hstk] at hev
    rcases hcp : ws.mem.copyBytes dst src len with _ | mem'; · simp [hcp] at hev
    simp only [hcp, Wasm.ByteEvalResult.ok.injEq] at hev; obtain ⟨rfl, rfl⟩ := hev
    obtain ⟨xs', hrun, hpc', hnh', hst', hlo', hgl', hme', hcs'⟩ :=
      step_memoryCopy prog base xs len src dst rest mem' hcode hrel.notHalted hpc
        (hrel.stackEq.trans hstk) (hrel.memEq ▸ hcp)
    exact ⟨4, xs', hrun, hpc',
      ⟨hnh', hst', hlo'.trans hrel.localsEq, hgl'.trans hrel.globalsEq, hme'⟩, hcs'⟩
  | memoryFill =>
    simp only [compileInstrAt, Option.some.injEq] at hcomp; subst hcomp
    simp only [Wasm.byteEvalInstr] at hev
    rcases hstk : ws.stack with _ | ⟨len, _ | ⟨val, _ | ⟨dst, rest⟩⟩⟩ <;> try (simp [hstk] at hev; done)
    simp only [hstk] at hev
    rcases hfl : ws.mem.fillBytes dst val len with _ | mem'; · simp [hfl] at hev
    simp only [hfl, Wasm.ByteEvalResult.ok.injEq] at hev; obtain ⟨rfl, rfl⟩ := hev
    obtain ⟨xs', hrun, hpc', hnh', hst', hlo', hgl', hme', hcs'⟩ :=
      step_memoryFill prog base xs len val dst rest mem' hcode hrel.notHalted hpc
        (hrel.stackEq.trans hstk) (hrel.memEq ▸ hfl)
    exact ⟨4, xs', hrun, hpc',
      ⟨hnh', hst', hlo'.trans hrel.localsEq, hgl'.trans hrel.globalsEq, hme'⟩, hcs'⟩
  | i32Eqz =>
    simp only [compileInstrAt, Option.some.injEq] at hcomp; subst hcomp
    simp only [Wasm.byteEvalInstr] at hev
    rcases hstk : ws.stack with _ | ⟨a, rest⟩; · simp [hstk] at hev
    simp only [hstk, Wasm.ByteEvalResult.ok.injEq] at hev; obtain ⟨rfl, rfl⟩ := hev
    obtain ⟨xs', hrun, hpc', hnh', hst', hlo', hgl', hme', hcs'⟩ :=
      step_i32Eqz prog base xs a rest hcode hrel.notHalted hpc (hrel.stackEq.trans hstk)
    exact ⟨5, xs', hrun, hpc',
      ⟨hnh', hst', hlo'.trans hrel.localsEq, hgl'.trans hrel.globalsEq, hme'.trans hrel.memEq⟩, hcs'⟩
  | i32Eq | i32Ne | i32LtS | i32LtU | i32GtS | i32GtU | i32LeS | i32LeU | i32GeS | i32GeU =>
    simp only [compileInstrAt, Option.some.injEq] at hcomp; subst hcomp
    simp only [Wasm.byteEvalInstr] at hev
    rcases hstk : ws.stack with _ | ⟨b, _ | ⟨a, rest⟩⟩ <;> try (simp [hstk] at hev; done)
    simp only [hstk, Wasm.ByteEvalResult.ok.injEq] at hev; obtain ⟨rfl, rfl⟩ := hev
    obtain ⟨xs', hrun, hpc', hnh', hst', hlo', hgl', hme', hcs'⟩ :=
      step_emitCmp prog base _ xs a b rest hcode hrel.notHalted hpc (hrel.stackEq.trans hstk)
    refine ⟨6, xs', hrun, hpc', ⟨hnh', ?_, hlo'.trans hrel.localsEq,
      hgl'.trans hrel.globalsEq, hme'.trans hrel.memEq⟩, hcs'⟩
    simp only [hst', evalCond_cmp32_e, evalCond_cmp32_ne, evalCond_cmp32_l,
      evalCond_cmp32_b, evalCond_cmp32_be, evalCond_cmp32_a, evalCond_cmp32_ae,
      evalCond_cmp32_le, evalCond_cmp32_ge, evalCond_cmp32_g]; try rfl
  | i64Eq =>
    simp only [compileInstrAt, Option.some.injEq] at hcomp; subst hcomp
    simp only [Wasm.byteEvalInstr] at hev
    rcases hstk : ws.stack with _ | ⟨bLo, _ | ⟨bHi, _ | ⟨aLo, _ | ⟨aHi, rest⟩⟩⟩⟩ <;> try (simp [hstk] at hev; done)
    simp only [hstk, Wasm.ByteEvalResult.ok.injEq] at hev; obtain ⟨rfl, rfl⟩ := hev
    obtain ⟨xs', hrun, hpc', hnh', hst', hlo', hgl', hme', hcs'⟩ :=
      step_i64Cmp prog base .e xs bLo bHi aLo aHi rest hcode hrel.notHalted hpc (hrel.stackEq.trans hstk)
    exact ⟨14, xs', hrun, hpc', ⟨hnh', by simpa [evalCond_cmp64_e, u64OfHalves_eq] using hst',
      hlo'.trans hrel.localsEq, hgl'.trans hrel.globalsEq, hme'.trans hrel.memEq⟩, hcs'⟩
  | i64Ne =>
    simp only [compileInstrAt, Option.some.injEq] at hcomp; subst hcomp
    simp only [Wasm.byteEvalInstr] at hev
    rcases hstk : ws.stack with _ | ⟨bLo, _ | ⟨bHi, _ | ⟨aLo, _ | ⟨aHi, rest⟩⟩⟩⟩ <;> try (simp [hstk] at hev; done)
    simp only [hstk, Wasm.ByteEvalResult.ok.injEq] at hev; obtain ⟨rfl, rfl⟩ := hev
    obtain ⟨xs', hrun, hpc', hnh', hst', hlo', hgl', hme', hcs'⟩ :=
      step_i64Cmp prog base .ne xs bLo bHi aLo aHi rest hcode hrel.notHalted hpc (hrel.stackEq.trans hstk)
    exact ⟨14, xs', hrun, hpc', ⟨hnh', by simpa [evalCond_cmp64_ne, u64OfHalves_ne] using hst',
      hlo'.trans hrel.localsEq, hgl'.trans hrel.globalsEq, hme'.trans hrel.memEq⟩, hcs'⟩
  | i32Add | i32Sub | i32Mul | i32And | i32Or | i32Xor =>
    simp only [compileInstrAt, Option.some.injEq] at hcomp; subst hcomp
    simp only [Wasm.byteEvalInstr] at hev
    rcases hstk : ws.stack with _ | ⟨b, _ | ⟨a, rest⟩⟩ <;> try (simp [hstk] at hev; done)
    simp only [hstk, Wasm.ByteEvalResult.ok.injEq] at hev; obtain ⟨rfl, rfl⟩ := hev
    obtain ⟨xs', hrun, hpc', hnh', hst', hlo', hgl', hme', hcs'⟩ :=
      step_emitBinOp prog base _ _ (fun _ => rfl) xs a b rest hcode hrel.notHalted hpc (hrel.stackEq.trans hstk)
    exact ⟨4, xs', hrun, hpc',
      ⟨hnh', hst', hlo'.trans hrel.localsEq, hgl'.trans hrel.globalsEq, hme'.trans hrel.memEq⟩, hcs'⟩
  | i32Shl =>
    simp only [compileInstrAt, Option.some.injEq] at hcomp; subst hcomp
    simp only [Wasm.byteEvalInstr] at hev
    rcases hstk : ws.stack with _ | ⟨b, _ | ⟨a, rest⟩⟩ <;> try (simp [hstk] at hev; done)
    simp only [hstk, Wasm.ByteEvalResult.ok.injEq] at hev; obtain ⟨rfl, rfl⟩ := hev
    obtain ⟨xs', hrun, hpc', hnh', hst', hlo', hgl', hme', hcs'⟩ :=
      step_emitShift prog base .shl32 (fun x y => x <<< (y &&& 31)) (fun _ => rfl) xs a b rest hcode hrel.notHalted hpc (hrel.stackEq.trans hstk)
    exact ⟨4, xs', hrun, hpc', ⟨hnh', hst', hlo'.trans hrel.localsEq, hgl'.trans hrel.globalsEq, hme'.trans hrel.memEq⟩, hcs'⟩
  | i32ShrU =>
    simp only [compileInstrAt, Option.some.injEq] at hcomp; subst hcomp
    simp only [Wasm.byteEvalInstr] at hev
    rcases hstk : ws.stack with _ | ⟨b, _ | ⟨a, rest⟩⟩ <;> try (simp [hstk] at hev; done)
    simp only [hstk, Wasm.ByteEvalResult.ok.injEq] at hev; obtain ⟨rfl, rfl⟩ := hev
    obtain ⟨xs', hrun, hpc', hnh', hst', hlo', hgl', hme', hcs'⟩ :=
      step_emitShift prog base .shr32 (fun x y => x >>> (y &&& 31)) (fun _ => rfl) xs a b rest hcode hrel.notHalted hpc (hrel.stackEq.trans hstk)
    exact ⟨4, xs', hrun, hpc', ⟨hnh', hst', hlo'.trans hrel.localsEq, hgl'.trans hrel.globalsEq, hme'.trans hrel.memEq⟩, hcs'⟩
  | i32ShrS =>
    simp only [compileInstrAt, Option.some.injEq] at hcomp; subst hcomp
    simp only [Wasm.byteEvalInstr] at hev
    rcases hstk : ws.stack with _ | ⟨b, _ | ⟨a, rest⟩⟩ <;> try (simp [hstk] at hev; done)
    simp only [hstk, Wasm.ByteEvalResult.ok.injEq] at hev; obtain ⟨rfl, rfl⟩ := hev
    obtain ⟨xs', hrun, hpc', hnh', hst', hlo', hgl', hme', hcs'⟩ :=
      step_emitShift prog base .sar32 (fun x y => UInt32.ofBitVec (BitVec.sshiftRight x.toBitVec (y &&& 31).toNat)) (fun _ => rfl) xs a b rest hcode hrel.notHalted hpc (hrel.stackEq.trans hstk)
    exact ⟨4, xs', hrun, hpc', ⟨hnh', hst', hlo'.trans hrel.localsEq, hgl'.trans hrel.globalsEq, hme'.trans hrel.memEq⟩, hcs'⟩
  | i64Or =>
    simp only [compileInstrAt, Option.some.injEq] at hcomp; subst hcomp
    simp only [Wasm.byteEvalInstr] at hev
    rcases hstk : ws.stack with _ | ⟨bLo, _ | ⟨bHi, _ | ⟨aLo, _ | ⟨aHi, rest⟩⟩⟩⟩ <;> try (simp [hstk] at hev; done)
    simp only [hstk, Wasm.ByteEvalResult.ok.injEq] at hev; obtain ⟨rfl, rfl⟩ := hev
    obtain ⟨xs', hrun, hpc', hnh', hst', hlo', hgl', hme', hcs'⟩ :=
      step_i64Or prog base xs bLo bHi aLo aHi rest hcode hrel.notHalted hpc (hrel.stackEq.trans hstk)
    exact ⟨16, xs', hrun, hpc',
      ⟨hnh', hst', hlo'.trans hrel.localsEq, hgl'.trans hrel.globalsEq, hme'.trans hrel.memEq⟩, hcs'⟩
  | i64Shl =>
    simp only [compileInstrAt, Option.some.injEq] at hcomp; subst hcomp
    simp only [Wasm.byteEvalInstr] at hev
    rcases hstk : ws.stack with _ | ⟨bLo, _ | ⟨bHi, _ | ⟨aLo, _ | ⟨aHi, rest⟩⟩⟩⟩ <;> try (simp [hstk] at hev; done)
    simp only [hstk, Wasm.ByteEvalResult.ok.injEq] at hev; obtain ⟨rfl, rfl⟩ := hev
    obtain ⟨xs', hrun, hpc', hnh', hst', hlo', hgl', hme', hcs'⟩ :=
      step_i64Shl prog base xs bLo bHi aLo aHi rest hcode hrel.notHalted hpc (hrel.stackEq.trans hstk)
    exact ⟨17, xs', hrun, hpc',
      ⟨hnh', hst', hlo'.trans hrel.localsEq, hgl'.trans hrel.globalsEq, hme'.trans hrel.memEq⟩, hcs'⟩
  | i64ExtendI32U =>
    simp only [compileInstrAt, Option.some.injEq] at hcomp; subst hcomp
    simp only [Wasm.byteEvalInstr] at hev
    rcases hstk : ws.stack with _ | ⟨a, rest⟩; · simp [hstk] at hev
    simp only [hstk, Wasm.ByteEvalResult.ok.injEq] at hev; obtain ⟨rfl, rfl⟩ := hev
    obtain ⟨xs', hrun, hpc', hnh', hst', hlo', hgl', hme', hcs'⟩ :=
      step_i64ExtendI32U prog base xs a rest hcode hrel.notHalted hpc (hrel.stackEq.trans hstk)
    exact ⟨4, xs', hrun, hpc',
      ⟨hnh', hst', hlo'.trans hrel.localsEq, hgl'.trans hrel.globalsEq, hme'.trans hrel.memEq⟩, hcs'⟩

end WasmToX86
