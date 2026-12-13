import WasmToX86.X86Syntax
import WasmToX86.Compiler
import WasmToX86.Flags
import WasmToX86.StepLemmas

/-!
  `WasmToX86.Simulation` — Zero-axiom forward simulation proof from Wasm32
  (`Wasm.byteEvalInstr` / `Wasm.byteEvalInstrs`) to x86-64 (`x86StepN`).
-/

namespace WasmToX86

/-- Simultaneous forward simulation for single instructions and instruction lists. -/
theorem compile_sound (env : Wasm.ModuleEnv) :
    ∀ fuel,
      (∀ instr code ws ws' prog base xs,
        compileInstr instr = some code →
        Wasm.byteEvalInstr env fuel instr ws = .ok .normal ws' →
        CodeAt prog base code → StateRel ws xs → xs.pc = base →
        ∃ steps xs', x86StepN prog steps xs = .ok xs' ∧
          xs'.pc = base + code.length ∧ StateRel ws' xs') ∧
      (∀ instrs code ws ws' prog base xs,
        compileInstrs instrs = some code →
        Wasm.byteEvalInstrs env fuel instrs ws = .ok .normal ws' →
        CodeAt prog base code → StateRel ws xs → xs.pc = base →
        ∃ steps xs', x86StepN prog steps xs = .ok xs' ∧
          xs'.pc = base + code.length ∧ StateRel ws' xs') := by
  intro fuel
  induction fuel with
  | zero =>
    exact ⟨fun _ _ _ _ _ _ _ _ h => by simp [Wasm.byteEvalInstr] at h,
           fun _ _ _ _ _ _ _ _ h => by simp [Wasm.byteEvalInstrs] at h⟩
  | succ f ih =>
    obtain ⟨ihI, ihIs⟩ := ih
    constructor
    · intro instr code ws ws' prog base xs hcomp hev hcode hrel hpc
      cases instr with
      | nop =>
        simp only [compileInstr, Option.some.injEq] at hcomp; subst hcomp
        simp only [Wasm.byteEvalInstr, Wasm.ByteEvalResult.ok.injEq, true_and] at hev; subst hev
        have h0 : prog[base]? = some .nop := by simpa using hcode 0 (by decide)
        refine ⟨1, ?_, ?_, ?_, ?_⟩
        case refine_2 => simp only [x86StepN, x86Step, hrel.notHalted, hpc, h0, Bool.false_eq_true, ↓reduceIte]; rfl
        · rfl
        · exact ⟨rfl, hrel.stackEq, hrel.localsEq, hrel.globalsEq, hrel.memEq⟩
      | drop =>
        simp only [compileInstr, Option.some.injEq] at hcomp; subst hcomp
        simp only [Wasm.byteEvalInstr] at hev
        rcases hstk : ws.stack with _ | ⟨v, rest⟩
        · simp [hstk] at hev
        · simp only [hstk, Wasm.ByteEvalResult.ok.injEq, true_and] at hev; subst hev
          have h0 : prog[base]? = some (.pop .rax) := by simpa using hcode 0 (by decide)
          have hxs : xs.vStack = v :: rest := hrel.stackEq.trans hstk
          refine ⟨1, ?_, ?_, ?_, ?_⟩
          case refine_2 =>
            simp only [x86StepN, x86Step, X86State.set32, X86State.set64, hrel.notHalted, hpc, hxs,
              h0, Bool.false_eq_true, ↓reduceIte]; rfl
          · rfl
          · exact ⟨rfl, rfl, hrel.localsEq, hrel.globalsEq, hrel.memEq⟩
      | select =>
        simp only [compileInstr, Option.some.injEq] at hcomp; subst hcomp
        simp only [Wasm.byteEvalInstr] at hev
        rcases hstk : ws.stack with _ | ⟨c, _ | ⟨v2, _ | ⟨v1, rest⟩⟩⟩ <;> try (simp [hstk] at hev; done)
        simp only [hstk, Wasm.ByteEvalResult.ok.injEq, true_and] at hev; subst hev
        obtain ⟨xs', hrun, hpc', hnh', hst', hlo', hgl', hme'⟩ :=
          step_select prog base xs c v2 v1 rest hcode hrel.notHalted hpc (hrel.stackEq.trans hstk)
        exact ⟨6, xs', hrun, hpc',
          ⟨hnh', hst', hlo'.trans hrel.localsEq, hgl'.trans hrel.globalsEq, hme'.trans hrel.memEq⟩⟩
      | localGet idx =>
        simp only [compileInstr, Option.some.injEq] at hcomp; subst hcomp
        simp only [Wasm.byteEvalInstr, Wasm.ByteEvalResult.ok.injEq, true_and] at hev; subst hev
        obtain ⟨xs', hrun, hpc', hnh', hst', hlo', hgl', hme'⟩ :=
          step_pushVal prog base (.loadLocal .rax idx) (xs.locals idx) xs rfl hcode hrel.notHalted hpc
        exact ⟨2, xs', hrun, hpc', ⟨hnh', by simp [hst', hrel.localsEq, hrel.stackEq],
          hlo'.trans hrel.localsEq, hgl'.trans hrel.globalsEq, hme'.trans hrel.memEq⟩⟩
      | globalGet idx =>
        simp only [compileInstr, Option.some.injEq] at hcomp; subst hcomp
        simp only [Wasm.byteEvalInstr, Wasm.ByteEvalResult.ok.injEq, true_and] at hev; subst hev
        obtain ⟨xs', hrun, hpc', hnh', hst', hlo', hgl', hme'⟩ :=
          step_pushVal prog base (.loadGlobal .rax idx) (xs.globals idx) xs rfl hcode hrel.notHalted hpc
        exact ⟨2, xs', hrun, hpc', ⟨hnh', by simp [hst', hrel.globalsEq, hrel.stackEq],
          hlo'.trans hrel.localsEq, hgl'.trans hrel.globalsEq, hme'.trans hrel.memEq⟩⟩
      | i32Const v =>
        simp only [compileInstr, Option.some.injEq] at hcomp; subst hcomp
        simp only [Wasm.byteEvalInstr, Wasm.ByteEvalResult.ok.injEq, true_and] at hev; subst hev
        obtain ⟨xs', hrun, hpc', hnh', hst', hlo', hgl', hme'⟩ :=
          step_pushVal prog base (.movImm32 .rax v) v xs rfl hcode hrel.notHalted hpc
        exact ⟨2, xs', hrun, hpc', ⟨hnh', by simp [hst', hrel.stackEq],
          hlo'.trans hrel.localsEq, hgl'.trans hrel.globalsEq, hme'.trans hrel.memEq⟩⟩
      | localSet idx =>
        simp only [compileInstr, Option.some.injEq] at hcomp; subst hcomp
        simp only [Wasm.byteEvalInstr] at hev
        rcases hstk : ws.stack with _ | ⟨v, rest⟩
        · simp [hstk] at hev
        · simp only [hstk, Wasm.ByteEvalResult.ok.injEq, true_and] at hev; subst hev
          obtain ⟨xs', hrun, hpc', hnh', hst', hlo', hgl', hme'⟩ :=
            step_localSet prog base idx xs v rest hcode hrel.notHalted hpc (hrel.stackEq.trans hstk)
          exact ⟨2, xs', hrun, hpc',
            ⟨hnh', hst', by simp [hlo', hrel.localsEq], hgl'.trans hrel.globalsEq, hme'.trans hrel.memEq⟩⟩
      | localTee idx =>
        simp only [compileInstr, Option.some.injEq] at hcomp; subst hcomp
        simp only [Wasm.byteEvalInstr] at hev
        rcases hstk : ws.stack with _ | ⟨v, rest⟩
        · simp [hstk] at hev
        · simp only [hstk, Wasm.ByteEvalResult.ok.injEq, true_and] at hev; subst hev
          obtain ⟨xs', hrun, hpc', hnh', hst', hlo', hgl', hme'⟩ :=
            step_localTee prog base idx xs v rest hcode hrel.notHalted hpc (hrel.stackEq.trans hstk)
          exact ⟨3, xs', hrun, hpc',
            ⟨hnh', hst', by simp [hlo', hrel.localsEq], hgl'.trans hrel.globalsEq, hme'.trans hrel.memEq⟩⟩
      | globalSet idx =>
        simp only [compileInstr, Option.some.injEq] at hcomp; subst hcomp
        simp only [Wasm.byteEvalInstr] at hev
        rcases hstk : ws.stack with _ | ⟨v, rest⟩
        · simp [hstk] at hev
        · simp only [hstk, Wasm.ByteEvalResult.ok.injEq, true_and] at hev; subst hev
          obtain ⟨xs', hrun, hpc', hnh', hst', hlo', hgl', hme'⟩ :=
            step_globalSet prog base idx xs v rest hcode hrel.notHalted hpc (hrel.stackEq.trans hstk)
          exact ⟨2, xs', hrun, hpc',
            ⟨hnh', hst', hlo'.trans hrel.localsEq, by simp [hgl', hrel.globalsEq], hme'.trans hrel.memEq⟩⟩
      | i32Load _ offset =>
        simp only [compileInstr, Option.some.injEq] at hcomp; subst hcomp
        simp only [Wasm.byteEvalInstr] at hev
        rcases hstk : ws.stack with _ | ⟨baddr, rest⟩
        · simp [hstk] at hev
        · simp only [hstk] at hev
          rcases hea : Wasm.effectiveAddr baddr offset with _ | ea
          · simp [hea] at hev
          · simp only [hea] at hev
            rcases hld : ws.mem.load32 ea with _ | v
            · simp [hld] at hev
            · simp only [hld, Wasm.ByteEvalResult.ok.injEq, true_and] at hev; subst hev
              obtain ⟨xs', hrun, hpc', hnh', hst', hlo', hgl', hme'⟩ :=
                step_load32 prog base offset xs baddr ea v rest hcode hrel.notHalted hpc
                  (hrel.stackEq.trans hstk) hea (hrel.memEq ▸ hld)
              exact ⟨3, xs', hrun, hpc',
                ⟨hnh', hst', hlo'.trans hrel.localsEq, hgl'.trans hrel.globalsEq, hme'.trans hrel.memEq⟩⟩
      | i32Load8U _ offset =>
        simp only [compileInstr, Option.some.injEq] at hcomp; subst hcomp
        simp only [Wasm.byteEvalInstr] at hev
        rcases hstk : ws.stack with _ | ⟨baddr, rest⟩
        · simp [hstk] at hev
        · simp only [hstk] at hev
          rcases hea : Wasm.effectiveAddr baddr offset with _ | ea
          · simp [hea] at hev
          · simp only [hea] at hev
            rcases hld : ws.mem.load8U ea with _ | v
            · simp [hld] at hev
            · simp only [hld, Wasm.ByteEvalResult.ok.injEq, true_and] at hev; subst hev
              obtain ⟨xs', hrun, hpc', hnh', hst', hlo', hgl', hme'⟩ :=
                step_load8u prog base offset xs baddr ea v rest hcode hrel.notHalted hpc
                  (hrel.stackEq.trans hstk) hea (hrel.memEq ▸ hld)
              exact ⟨3, xs', hrun, hpc',
                ⟨hnh', hst', hlo'.trans hrel.localsEq, hgl'.trans hrel.globalsEq, hme'.trans hrel.memEq⟩⟩
      | i32Store _ offset =>
        simp only [compileInstr, Option.some.injEq] at hcomp; subst hcomp
        simp only [Wasm.byteEvalInstr] at hev
        rcases hstk : ws.stack with _ | ⟨val, _ | ⟨baddr, rest⟩⟩ <;> try (simp [hstk] at hev; done)
        simp only [hstk] at hev
        rcases hea : Wasm.effectiveAddr baddr offset with _ | ea
        · simp [hea] at hev
        · simp only [hea] at hev
          rcases hst : ws.mem.store32 ea val with _ | mem'
          · simp [hst] at hev
          · simp only [hst, Wasm.ByteEvalResult.ok.injEq, true_and] at hev; subst hev
            obtain ⟨xs', hrun, hpc', hnh', hst', hlo', hgl', hme'⟩ :=
              step_store32 prog base offset xs val baddr ea rest mem' hcode hrel.notHalted hpc
                (hrel.stackEq.trans hstk) hea (hrel.memEq ▸ hst)
            exact ⟨3, xs', hrun, hpc',
              ⟨hnh', hst', hlo'.trans hrel.localsEq, hgl'.trans hrel.globalsEq, hme'⟩⟩
      | i32Store8 _ offset =>
        simp only [compileInstr, Option.some.injEq] at hcomp; subst hcomp
        simp only [Wasm.byteEvalInstr] at hev
        rcases hstk : ws.stack with _ | ⟨val, _ | ⟨baddr, rest⟩⟩ <;> try (simp [hstk] at hev; done)
        simp only [hstk] at hev
        rcases hea : Wasm.effectiveAddr baddr offset with _ | ea
        · simp [hea] at hev
        · simp only [hea] at hev
          rcases hst : ws.mem.store8 ea val with _ | mem'
          · simp [hst] at hev
          · simp only [hst, Wasm.ByteEvalResult.ok.injEq, true_and] at hev; subst hev
            obtain ⟨xs', hrun, hpc', hnh', hst', hlo', hgl', hme'⟩ :=
              step_store8 prog base offset xs val baddr ea rest mem' hcode hrel.notHalted hpc
                (hrel.stackEq.trans hstk) hea (hrel.memEq ▸ hst)
            exact ⟨3, xs', hrun, hpc',
              ⟨hnh', hst', hlo'.trans hrel.localsEq, hgl'.trans hrel.globalsEq, hme'⟩⟩
      | i32Eqz =>
        simp only [compileInstr, Option.some.injEq] at hcomp; subst hcomp
        simp only [Wasm.byteEvalInstr] at hev
        rcases hstk : ws.stack with _ | ⟨a, rest⟩
        · simp [hstk] at hev
        · simp only [hstk, Wasm.ByteEvalResult.ok.injEq, true_and] at hev; subst hev
          obtain ⟨xs', hrun, hpc', hnh', hst', hlo', hgl', hme'⟩ :=
            step_i32Eqz prog base xs a rest hcode hrel.notHalted hpc (hrel.stackEq.trans hstk)
          exact ⟨5, xs', hrun, hpc',
            ⟨hnh', hst', hlo'.trans hrel.localsEq, hgl'.trans hrel.globalsEq, hme'.trans hrel.memEq⟩⟩
      | i32Eq | i32Ne | i32LtS | i32LtU | i32GtS | i32GtU | i32LeS | i32LeU | i32GeS | i32GeU =>
        simp only [compileInstr, Option.some.injEq] at hcomp; subst hcomp
        simp only [Wasm.byteEvalInstr] at hev
        rcases hstk : ws.stack with _ | ⟨b, _ | ⟨a, rest⟩⟩ <;> try (simp [hstk] at hev; done)
        simp only [hstk, Wasm.ByteEvalResult.ok.injEq, true_and] at hev; subst hev
        obtain ⟨xs', hrun, hpc', hnh', hst', hlo', hgl', hme'⟩ :=
          step_emitCmp prog base _ xs a b rest hcode hrel.notHalted hpc (hrel.stackEq.trans hstk)
        refine ⟨6, xs', hrun, hpc', ⟨hnh', ?_, hlo'.trans hrel.localsEq,
          hgl'.trans hrel.globalsEq, hme'.trans hrel.memEq⟩⟩
        simp only [hst', evalCond_cmp32_e, evalCond_cmp32_ne, evalCond_cmp32_l,
          evalCond_cmp32_b, evalCond_cmp32_be, evalCond_cmp32_a, evalCond_cmp32_ae,
          evalCond_cmp32_le, evalCond_cmp32_ge, evalCond_cmp32_g]
        try rfl
      | i32Add | i32Sub | i32Mul | i32And | i32Or | i32Xor =>
        simp only [compileInstr, Option.some.injEq] at hcomp; subst hcomp
        simp only [Wasm.byteEvalInstr] at hev
        rcases hstk : ws.stack with _ | ⟨b, _ | ⟨a, rest⟩⟩ <;> try (simp [hstk] at hev; done)
        simp only [hstk, Wasm.ByteEvalResult.ok.injEq, true_and] at hev; subst hev
        obtain ⟨xs', hrun, hpc', hnh', hst', hlo', hgl', hme'⟩ :=
          step_emitBinOp prog base _ _ (fun _ => rfl) xs a b rest hcode hrel.notHalted hpc
            (hrel.stackEq.trans hstk)
        exact ⟨4, xs', hrun, hpc',
          ⟨hnh', hst', hlo'.trans hrel.localsEq, hgl'.trans hrel.globalsEq, hme'.trans hrel.memEq⟩⟩
      | i32Shl =>
        simp only [compileInstr, Option.some.injEq] at hcomp; subst hcomp
        simp only [Wasm.byteEvalInstr] at hev
        rcases hstk : ws.stack with _ | ⟨b, _ | ⟨a, rest⟩⟩ <;> try (simp [hstk] at hev; done)
        simp only [hstk, Wasm.ByteEvalResult.ok.injEq, true_and] at hev; subst hev
        obtain ⟨xs', hrun, hpc', hnh', hst', hlo', hgl', hme'⟩ :=
          step_emitShift prog base .shl32 (fun x y => x <<< (y &&& 31)) (fun _ => rfl)
            xs a b rest hcode hrel.notHalted hpc (hrel.stackEq.trans hstk)
        exact ⟨4, xs', hrun, hpc',
          ⟨hnh', hst', hlo'.trans hrel.localsEq, hgl'.trans hrel.globalsEq, hme'.trans hrel.memEq⟩⟩
      | i32ShrU =>
        simp only [compileInstr, Option.some.injEq] at hcomp; subst hcomp
        simp only [Wasm.byteEvalInstr] at hev
        rcases hstk : ws.stack with _ | ⟨b, _ | ⟨a, rest⟩⟩ <;> try (simp [hstk] at hev; done)
        simp only [hstk, Wasm.ByteEvalResult.ok.injEq, true_and] at hev; subst hev
        obtain ⟨xs', hrun, hpc', hnh', hst', hlo', hgl', hme'⟩ :=
          step_emitShift prog base .shr32 (fun x y => x >>> (y &&& 31)) (fun _ => rfl)
            xs a b rest hcode hrel.notHalted hpc (hrel.stackEq.trans hstk)
        exact ⟨4, xs', hrun, hpc',
          ⟨hnh', hst', hlo'.trans hrel.localsEq, hgl'.trans hrel.globalsEq, hme'.trans hrel.memEq⟩⟩
      | i32ShrS =>
        simp only [compileInstr, Option.some.injEq] at hcomp; subst hcomp
        simp only [Wasm.byteEvalInstr] at hev
        rcases hstk : ws.stack with _ | ⟨b, _ | ⟨a, rest⟩⟩ <;> try (simp [hstk] at hev; done)
        simp only [hstk, Wasm.ByteEvalResult.ok.injEq, true_and] at hev; subst hev
        obtain ⟨xs', hrun, hpc', hnh', hst', hlo', hgl', hme'⟩ :=
          step_emitShift prog base .sar32
            (fun x y => UInt32.ofBitVec (BitVec.sshiftRight x.toBitVec (y &&& 31).toNat))
            (fun _ => rfl) xs a b rest hcode hrel.notHalted hpc (hrel.stackEq.trans hstk)
        exact ⟨4, xs', hrun, hpc',
          ⟨hnh', hst', hlo'.trans hrel.localsEq, hgl'.trans hrel.globalsEq, hme'.trans hrel.memEq⟩⟩
      | block _ body =>
        simp only [compileInstr] at hcomp; simp only [Wasm.byteEvalInstr] at hev
        rcases hbody : Wasm.byteEvalInstrs env f body ws with ⟨ctrl, st'⟩ | _
        · have hcn := (compile_ctrl_normal env f).2 body code ws ctrl st' hcomp hbody
          subst hcn; simp only [hbody, Wasm.ByteEvalResult.ok.injEq, true_and] at hev; subst hev
          exact ihIs body code ws st' prog base xs hcomp hbody hcode hrel hpc
        · simp [hbody] at hev
      | ifElse _ thenBody elseBody =>
        simp only [compileInstr] at hcomp
        rcases hct : compileInstrs thenBody with _ | ct
        · simp [hct] at hcomp
        · rcases hce : compileInstrs elseBody with _ | ce
          · simp [hct, hce] at hcomp
          · simp only [hct, hce, Option.some.injEq] at hcomp; subst hcomp
            simp only [Wasm.byteEvalInstr] at hev
            rcases hstk : ws.stack with _ | ⟨c, rest⟩
            · simp [hstk] at hev
            · simp only [hstk] at hev
              have hcodeHdr := CodeAt_append_left (CodeAt_append_left (CodeAt_append_left hcode))
              have hcodeThen := CodeAt_append_right (CodeAt_append_left (CodeAt_append_left hcode))
              have hcodeJmp := CodeAt_append_right (CodeAt_append_left hcode)
              have hcodeElse := CodeAt_append_right hcode
              have h0 : prog[base]? = some (.pop .rax) := by simpa using hcodeHdr 0 (by simp)
              have h1 : prog[base + 1]? = some (.test32 .rax .rax) := by simpa using hcodeHdr 1 (by simp)
              have h2 : prog[base + 1 + 1]? = some (.jcc .e (ct.length + 1 : Int)) := by
                simpa [Nat.add_assoc] using hcodeHdr 2 (by simp)
              have hxs : xs.vStack = c :: rest := hrel.stackEq.trans hstk
              by_cases hc : c == 0
              · have hcne : (c != 0) = false := by simp [bne, hc]
                simp only [hcne, Bool.false_eq_true, ↓reduceIte] at hev
                rcases hbr : Wasm.byteEvalInstrs env f elseBody { ws with stack := rest } with ⟨ctrl, st'⟩ | _
                · have hcn := (compile_ctrl_normal env f).2 elseBody ce _ ctrl st' hce hbr
                  subst hcn; simp only [hbr, Wasm.ByteEvalResult.ok.injEq, true_and] at hev; subst hev
                  have hhdr : ∃ xs1, x86StepN prog 3 xs = .ok xs1 ∧
                      xs1.pc = base + 3 + ct.length + 1 ∧ StateRel { ws with stack := rest } xs1 := by
                    refine ⟨?_, ?_, ?_, ?_⟩
                    case refine_2 =>
                      simp only [x86StepN, x86Step, jumpRel, X86State.set32, X86State.set64,
                        X86State.get32, u32_toUInt64_toUInt32, beq_self_eq_true, hrel.notHalted,
                        hpc, hxs, h0, h1, h2, evalCond, test32Flags, u32_and_self, hc,
                        Bool.false_eq_true, ↓reduceIte]; rfl
                    · dsimp only; omega
                    · exact ⟨rfl, rfl, hrel.localsEq, hrel.globalsEq, hrel.memEq⟩
                  obtain ⟨xs1, hrun1, hpc1, hrel1⟩ := hhdr
                  have hcodeE' : CodeAt prog (base + 3 + ct.length + 1) ce := by
                    intro i hi
                    have heq : base + 3 + ct.length + 1 + i =
                        base + (([X86Instr.pop .rax, .test32 .rax .rax, .jcc .e (ct.length + 1 : Int)] ++ ct) ++ [X86Instr.jmp (ce.length : Int)]).length + i := by
                      simp [List.length_append]; omega
                    rw [heq]; exact hcodeElse i hi
                  obtain ⟨s2, xs2, hrun2, hpc2, hrel2⟩ :=
                    ihIs elseBody ce { ws with stack := rest } st' prog _ xs1 hce hbr hcodeE' hrel1 hpc1
                  refine ⟨3 + s2, xs2, ?_, ?_, hrel2⟩
                  · rw [x86StepN_add prog 3 s2 xs xs1 hrun1]; exact hrun2
                  · simp [List.length_append] at hpc2 ⊢; omega
                · simp [hbr] at hev
              · have hcf : (c == 0) = false := Bool.eq_false_iff.mpr hc
                have hcne : (c != 0) = true := by simp [bne, hcf]
                simp only [hcne, ↓reduceIte] at hev
                rcases hbr : Wasm.byteEvalInstrs env f thenBody { ws with stack := rest } with ⟨ctrl, st'⟩ | _
                · have hcn := (compile_ctrl_normal env f).2 thenBody ct _ ctrl st' hct hbr
                  subst hcn; simp only [hbr, Wasm.ByteEvalResult.ok.injEq, true_and] at hev; subst hev
                  have hhdr : ∃ xs1, x86StepN prog 3 xs = .ok xs1 ∧
                      xs1.pc = base + 3 ∧ StateRel { ws with stack := rest } xs1 := by
                    refine ⟨?_, ?_, ?_, ?_⟩
                    case refine_2 =>
                      simp only [x86StepN, x86Step, X86State.set32, X86State.set64, X86State.get32,
                        u32_toUInt64_toUInt32, beq_self_eq_true, hrel.notHalted, hpc, hxs, h0, h1, h2,
                        evalCond, test32Flags, u32_and_self, hcf, Bool.false_eq_true, ↓reduceIte]; rfl
                    · rfl
                    · exact ⟨rfl, rfl, hrel.localsEq, hrel.globalsEq, hrel.memEq⟩
                  obtain ⟨xs1, hrun1, hpc1, hrel1⟩ := hhdr
                  have hcodeT' : CodeAt prog (base + 3) ct := by simpa using hcodeThen
                  obtain ⟨s2, xs2, hrun2, hpc2, hrel2⟩ :=
                    ihIs thenBody ct { ws with stack := rest } st' prog _ xs1 hct hbr hcodeT' hrel1 hpc1
                  have hjmp : prog[base + 3 + ct.length]? = some (.jmp (ce.length : Int)) := by
                    have heq : base + 3 + ct.length =
                        base + ([X86Instr.pop .rax, .test32 .rax .rax, .jcc .e (ct.length + 1 : Int)] ++ ct).length + 0 := by
                      simp; omega
                    rw [heq]; exact hcodeJmp 0 (by simp)
                  have hrun3 : ∃ xs3, x86StepN prog 1 xs2 = .ok xs3 ∧
                      xs3.pc = base + 3 + ct.length + 1 + ce.length ∧ StateRel st' xs3 := by
                    refine ⟨?_, ?_, ?_, ?_⟩
                    case refine_2 =>
                      simp only [x86StepN, x86Step, jumpRel, hrel2.notHalted, hpc2, hjmp,
                        Bool.false_eq_true, ↓reduceIte]; rfl
                    · dsimp only; omega
                    · exact ⟨rfl, hrel2.stackEq, hrel2.localsEq, hrel2.globalsEq, hrel2.memEq⟩
                  obtain ⟨xs3, hstep3, hpc3, hrel3⟩ := hrun3
                  refine ⟨3 + s2 + 1, xs3, ?_, ?_, hrel3⟩
                  · rw [x86StepN_add prog (3 + s2) 1 xs xs2
                        (by rw [x86StepN_add prog 3 s2 xs xs1 hrun1]; exact hrun2)]
                    exact hstep3
                  · simp [List.length_append] at hpc3 ⊢; omega
                · simp [hbr] at hev
      | unreachable | ret | br _ | brIf _ | call _ | callIndirect _ _
      | i64Load _ _ | i64Store _ _ | memoryCopy | memoryFill | i64Const _
      | i64Eq | i64Ne | i64Or | i64Shl | i64ExtendI32U | loop _ _ =>
        simp [compileInstr] at hcomp
    · intro instrs code ws ws' prog base xs hcomp hev hcode hrel hpc
      cases instrs with
      | nil =>
        simp only [compileInstrs, Option.some.injEq] at hcomp; subst hcomp
        simp only [Wasm.byteEvalInstrs, Wasm.ByteEvalResult.ok.injEq, true_and] at hev; subst hev
        exact ⟨0, xs, rfl, by simpa using hpc, hrel⟩
      | cons i rest =>
        simp only [compileInstrs] at hcomp
        rcases hci : compileInstr i with _ | ci
        · simp [hci] at hcomp
        · rcases hcr : compileInstrs rest with _ | cr
          · simp [hci, hcr] at hcomp
          · simp only [hci, hcr, Option.some.injEq] at hcomp; subst hcomp
            simp only [Wasm.byteEvalInstrs] at hev
            rcases hi : Wasm.byteEvalInstr env f i ws with ⟨ctrl, st1⟩ | _
            · have hcn := (compile_ctrl_normal env f).1 i ci ws ctrl st1 hci hi
              subst hcn; simp only [hi] at hev
              obtain ⟨s1, xs1, hrun1, hpc1, hrel1⟩ :=
                ihI i ci ws st1 prog base xs hci hi (CodeAt_append_left hcode) hrel hpc
              obtain ⟨s2, xs2, hrun2, hpc2, hrel2⟩ :=
                ihIs rest cr st1 ws' prog (base + ci.length) xs1 hcr hev (CodeAt_append_right hcode) hrel1 hpc1
              refine ⟨s1 + s2, xs2, ?_, ?_, hrel2⟩
              · rw [x86StepN_add prog s1 s2 xs xs1 hrun1]; exact hrun2
              · simp [List.length_append]; omega
            · simp [hi] at hev

/-- Instruction-level forward simulation (`compileInstr_sound`). -/
theorem compileInstr_sound (env : Wasm.ModuleEnv) (fuel : Nat) (instr : Wasm.Instr)
    (code : List X86Instr) (hcomp : compileInstr instr = some code)
    (ws ws' : Wasm.ByteState) (heval : Wasm.byteEvalInstr env fuel instr ws = .ok .normal ws')
    (prog : List X86Instr) (base : Nat) (hcode : CodeAt prog base code)
    (xs : X86State) (hrel : StateRel ws xs) (hpc : xs.pc = base) :
    ∃ steps xs', x86StepN prog steps xs = .ok xs' ∧
      xs'.pc = base + code.length ∧ StateRel ws' xs' :=
  (compile_sound env fuel).1 instr code ws ws' prog base xs hcomp heval hcode hrel hpc

/-- Multi-instruction sequence forward simulation (`compileInstrs_sound`). -/
theorem compileInstrs_sound (env : Wasm.ModuleEnv) (fuel : Nat) (instrs : List Wasm.Instr)
    (code : List X86Instr) (hcomp : compileInstrs instrs = some code)
    (ws ws' : Wasm.ByteState) (heval : Wasm.byteEvalInstrs env fuel instrs ws = .ok .normal ws')
    (prog : List X86Instr) (base : Nat) (hcode : CodeAt prog base code)
    (xs : X86State) (hrel : StateRel ws xs) (hpc : xs.pc = base) :
    ∃ steps xs', x86StepN prog steps xs = .ok xs' ∧
      xs'.pc = base + code.length ∧ StateRel ws' xs' :=
  (compile_sound env fuel).2 instrs code ws ws' prog base xs hcomp heval hcode hrel hpc

end WasmToX86
