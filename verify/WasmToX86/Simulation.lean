import WasmToX86.X86Syntax
import WasmToX86.Compiler
import WasmToX86.Flags
import WasmToX86.StepLemmas
import WasmToX86.StepLemmas64
import WasmToX86.SimLeaf

/-!
  `WasmToX86.Simulation` — Zero-axiom forward simulation proof from Wasm32
  (`Wasm.byteEvalInstr` / `Wasm.byteEvalInstrs`) to x86-64 (`x86StepN`) for all
  51 compiled opcodes, including full structured control flow (`block`, `loop`,
  `ifElse`, `br`, `brIf`, `ret`), direct inter-procedural `call`, `i64` ops,
  and `memory.copy` / `memory.fill`.
-/

namespace WasmToX86

/-- Full simultaneous forward simulation for all 51 compiled Wasm32 opcodes
    (structured control flow, loops, branches, returns, direct calls, `i32`/`i64`,
    and bulk memory ops). -/
theorem compile_sound_at (env : Wasm.ModuleEnv) (cm : CallMap) (prog : List X86Instr)
    (hlink : ProgLinked env cm prog) :
    ∀ fuel,
      (∀ instr base labels retPC code ws ctrl ws' xs,
        compileInstrAt cm base labels retPC instr = some code →
        Wasm.byteEvalInstr env fuel instr ws = .ok ctrl ws' →
        CodeAt prog base code → StateRel ws xs → xs.pc = base →
        ∃ steps xs', x86StepN prog steps xs = .ok xs' ∧
          CtrlTarget ctrl (base + code.length) labels retPC xs'.pc ∧
          StateRel ws' xs' ∧ xs'.callStk = xs.callStk) ∧
      (∀ instrs base labels retPC code ws ctrl ws' xs,
        compileInstrsAt cm base labels retPC instrs = some code →
        Wasm.byteEvalInstrs env fuel instrs ws = .ok ctrl ws' →
        CodeAt prog base code → StateRel ws xs → xs.pc = base →
        ∃ steps xs', x86StepN prog steps xs = .ok xs' ∧
          CtrlTarget ctrl (base + code.length) labels retPC xs'.pc ∧
          StateRel ws' xs' ∧ xs'.callStk = xs.callStk) := by
  intro fuel
  induction fuel with
  | zero =>
    exact ⟨fun _ _ _ _ _ _ _ _ _ _ h => by simp [Wasm.byteEvalInstr] at h,
           fun _ _ _ _ _ _ _ _ _ _ h => by simp [Wasm.byteEvalInstrs] at h⟩
  | succ f ih =>
    obtain ⟨ihI, ihIs⟩ := ih
    constructor
    · intro instr base labels retPC code ws ctrl ws' xs hcomp hev hcode hrel hpc
      by_cases hleaf : isLeafInstr instr = true
      · exact sim_leaf_instr env cm f instr hleaf base labels retPC code ws ws' ctrl prog xs hcomp hev hcode hrel hpc
      cases instr with
      | callIndirect _ _ => simp [compileInstrAt] at hcomp
      | block _ body =>
        simp only [compileInstrAt] at hcomp
        have hlen : code.length = compiledLenList body :=
          compileInstrsAt_length cm base ((base + compiledLenList body) :: labels) retPC body code hcomp
        simp only [Wasm.byteEvalInstr] at hev
        rcases hbody : Wasm.byteEvalInstrs env f body ws with ⟨bctrl, st'⟩ | _
        · obtain ⟨s, xs', hrun, hct, hrel', hcs'⟩ :=
            ihIs body base ((base + compiledLenList body) :: labels) retPC code ws bctrl st' xs
              hcomp hbody hcode hrel hpc
          cases bctrl with
          | normal =>
            simp only [hbody, Wasm.ByteEvalResult.ok.injEq] at hev; obtain ⟨rfl, rfl⟩ := hev
            exact ⟨s, xs', hrun, hct, hrel', hcs'⟩
          | br d =>
            cases d with
            | zero =>
              simp only [hbody, Wasm.ByteEvalResult.ok.injEq] at hev; obtain ⟨rfl, rfl⟩ := hev
              simp only [CtrlTarget, List.getElem?_cons_zero, Option.some.injEq] at hct
              exact ⟨s, xs', hrun, by simp [CtrlTarget, hlen, hct], hrel', hcs'⟩
            | succ d' =>
              simp only [hbody, Wasm.ByteEvalResult.ok.injEq] at hev; obtain ⟨rfl, rfl⟩ := hev
              simp only [CtrlTarget, List.getElem?_cons_succ] at hct
              exact ⟨s, xs', hrun, hct, hrel', hcs'⟩
          | ret =>
            simp only [hbody, Wasm.ByteEvalResult.ok.injEq] at hev; obtain ⟨rfl, rfl⟩ := hev
            exact ⟨s, xs', hrun, hct, hrel', hcs'⟩
        · simp [hbody] at hev
      | loop bt body =>
        simp only [compileInstrAt] at hcomp
        simp only [Wasm.byteEvalInstr] at hev
        rcases hbody : Wasm.byteEvalInstrs env f body ws with ⟨bctrl, st'⟩ | _
        · obtain ⟨s1, xs1, hrun1, hct1, hrel1, hcs1⟩ :=
            ihIs body base (base :: labels) retPC code ws bctrl st' xs hcomp hbody hcode hrel hpc
          cases bctrl with
          | normal =>
            simp only [hbody, Wasm.ByteEvalResult.ok.injEq] at hev; obtain ⟨rfl, rfl⟩ := hev
            exact ⟨s1, xs1, hrun1, hct1, hrel1, hcs1⟩
          | br d =>
            cases d with
            | zero =>
              simp only [hbody] at hev
              simp only [CtrlTarget, List.getElem?_cons_zero, Option.some.injEq] at hct1
              obtain ⟨s2, xs2, hrun2, hct2, hrel2, hcs2⟩ :=
                ihI (.loop bt body) base labels retPC code st' ctrl ws' xs1
                  hcomp hev hcode hrel1 hct1.symm
              refine ⟨s1 + s2, xs2, ?_, hct2, hrel2, hcs2.trans hcs1⟩
              rw [x86StepN_add prog s1 s2 xs xs1 hrun1]; exact hrun2
            | succ d' =>
              simp only [hbody, Wasm.ByteEvalResult.ok.injEq] at hev; obtain ⟨rfl, rfl⟩ := hev
              simp only [CtrlTarget, List.getElem?_cons_succ] at hct1
              exact ⟨s1, xs1, hrun1, hct1, hrel1, hcs1⟩
          | ret =>
            simp only [hbody, Wasm.ByteEvalResult.ok.injEq] at hev; obtain ⟨rfl, rfl⟩ := hev
            exact ⟨s1, xs1, hrun1, hct1, hrel1, hcs1⟩
        · simp [hbody] at hev
      | ifElse _ thenBody elseBody =>
        simp only [compileInstrAt] at hcomp
        let ctLen := compiledLenList thenBody
        let ceLen := compiledLenList elseBody
        let endPC := base + 3 + ctLen + 1 + ceLen
        rcases hct : compileInstrsAt cm (base + 3) (endPC :: labels) retPC thenBody with _ | ct
        · simp [hct, ctLen, ceLen, endPC] at hcomp
        · rcases hce : compileInstrsAt cm (base + 3 + ctLen + 1) (endPC :: labels) retPC elseBody with _ | ce
          · simp [hct, hce, ctLen, ceLen, endPC] at hcomp
          · simp only [hct, hce, ctLen, ceLen, endPC, Option.some.injEq] at hcomp; subst hcomp
            have hlt : ct.length = ctLen := compileInstrsAt_length cm _ _ _ thenBody ct hct
            have hle : ce.length = ceLen := compileInstrsAt_length cm _ _ _ elseBody ce hce
            simp only [Wasm.byteEvalInstr] at hev
            rcases hstk : ws.stack with _ | ⟨c, rest⟩; · simp [hstk] at hev
            simp only [hstk] at hev
            have hcodeHdr := CodeAt_append_left (CodeAt_append_left (CodeAt_append_left hcode))
            have hcodeThen := CodeAt_append_right (CodeAt_append_left (CodeAt_append_left hcode))
            have hcodeJmp := CodeAt_append_right (CodeAt_append_left hcode)
            have hcodeElse := CodeAt_append_right hcode
            have h0 : prog[base]? = some (.pop .rax) := by simpa using hcodeHdr 0 (by simp)
            have h1 : prog[base + 1]? = some (.test32 .rax .rax) := by simpa using hcodeHdr 1 (by simp)
            have h2 : prog[base + 1 + 1]? = some (.jcc .e (ctLen + 1 : Int)) := by
              simpa [Nat.add_assoc] using hcodeHdr 2 (by simp)
            have hxs : xs.vStack = c :: rest := hrel.stackEq.trans hstk
            by_cases hc : c == 0
            · have hcne : (c != 0) = false := by simp [bne, hc]
              simp only [hcne, Bool.false_eq_true, ↓reduceIte] at hev
              rcases hbr : Wasm.byteEvalInstrs env f elseBody { ws with stack := rest } with ⟨bctrl, st'⟩ | _
              · have hhdr : ∃ xs1, x86StepN prog 3 xs = .ok xs1 ∧
                    xs1.pc = base + 3 + ctLen + 1 ∧ StateRel { ws with stack := rest } xs1 ∧
                    xs1.callStk = xs.callStk := by
                  refine ⟨?_, ?_, ?_, ?_, ?_⟩
                  case refine_2 =>
                    simp only [x86StepN, x86Step, jumpRel, X86State.set32, X86State.set64,
                      X86State.get32, u32_toUInt64_toUInt32, beq_self_eq_true, hrel.notHalted,
                      hpc, hxs, h0, h1, h2, evalCond, test32Flags, u32_and_self, hc,
                      Bool.false_eq_true, ↓reduceIte]; rfl
                  · dsimp only; omega
                  · exact ⟨rfl, rfl, hrel.localsEq, hrel.globalsEq, hrel.memEq⟩
                  · rfl
                obtain ⟨xs1, hrun1, hpc1, hrel1, hcs1⟩ := hhdr
                have hcodeE' : CodeAt prog (base + 3 + ctLen + 1) ce := by
                  intro i hi
                  have heq : base + 3 + ctLen + 1 + i =
                      base + (([X86Instr.pop .rax, .test32 .rax .rax, .jcc .e (ctLen + 1 : Int)] ++ ct) ++ [X86Instr.jmp (ceLen : Int)]).length + i := by
                    simp [List.length_append, hlt]; omega
                  rw [heq]; exact hcodeElse i hi
                obtain ⟨s2, xs2, hrun2, hct2, hrel2, hcs2⟩ :=
                  ihIs elseBody (base + 3 + ctLen + 1) (endPC :: labels) retPC ce
                    { ws with stack := rest } bctrl st' xs1 hce hbr hcodeE' hrel1 hpc1
                have hrun12 : x86StepN prog (3 + s2) xs = .ok xs2 := by
                  rw [x86StepN_add prog 3 s2 xs xs1 hrun1]; exact hrun2
                cases bctrl with
                | normal =>
                  simp only [hbr, Wasm.ByteEvalResult.ok.injEq] at hev; obtain ⟨rfl, rfl⟩ := hev
                  exact ⟨3 + s2, xs2, hrun12, by simp only [CtrlTarget, List.length_append, List.length_cons, List.length_nil] at hct2 ⊢; omega, hrel2, hcs2.trans hcs1⟩
                | br d =>
                  cases d with
                  | zero =>
                    simp only [hbr, Wasm.ByteEvalResult.ok.injEq] at hev; obtain ⟨rfl, rfl⟩ := hev
                    simp only [CtrlTarget, List.getElem?_cons_zero, Option.some.injEq] at hct2
                    exact ⟨3 + s2, xs2, hrun12, by simp only [CtrlTarget, List.length_append, List.length_cons, List.length_nil, endPC] at hct2 ⊢; omega, hrel2, hcs2.trans hcs1⟩
                  | succ d' =>
                    simp only [hbr, Wasm.ByteEvalResult.ok.injEq] at hev; obtain ⟨rfl, rfl⟩ := hev
                    simp only [CtrlTarget, List.getElem?_cons_succ] at hct2
                    exact ⟨3 + s2, xs2, hrun12, hct2, hrel2, hcs2.trans hcs1⟩
                | ret =>
                  simp only [hbr, Wasm.ByteEvalResult.ok.injEq] at hev; obtain ⟨rfl, rfl⟩ := hev
                  exact ⟨3 + s2, xs2, hrun12, hct2, hrel2, hcs2.trans hcs1⟩
              · simp [hbr] at hev
            · have hcf : (c == 0) = false := Bool.eq_false_iff.mpr hc
              have hcne : (c != 0) = true := by simp [bne, hcf]
              simp only [hcne, ↓reduceIte] at hev
              rcases hbr : Wasm.byteEvalInstrs env f thenBody { ws with stack := rest } with ⟨bctrl, st'⟩ | _
              · have hhdr : ∃ xs1, x86StepN prog 3 xs = .ok xs1 ∧
                    xs1.pc = base + 3 ∧ StateRel { ws with stack := rest } xs1 ∧
                    xs1.callStk = xs.callStk := by
                  refine ⟨?_, ?_, ?_, ?_, ?_⟩
                  case refine_2 =>
                    simp only [x86StepN, x86Step, X86State.set32, X86State.set64, X86State.get32,
                      u32_toUInt64_toUInt32, beq_self_eq_true, hrel.notHalted, hpc, hxs, h0, h1, h2,
                      evalCond, test32Flags, u32_and_self, hcf, Bool.false_eq_true, ↓reduceIte]; rfl
                  · rfl
                  · exact ⟨rfl, rfl, hrel.localsEq, hrel.globalsEq, hrel.memEq⟩
                  · rfl
                obtain ⟨xs1, hrun1, hpc1, hrel1, hcs1⟩ := hhdr
                obtain ⟨s2, xs2, hrun2, hct2, hrel2, hcs2⟩ :=
                  ihIs thenBody (base + 3) (endPC :: labels) retPC ct
                    { ws with stack := rest } bctrl st' xs1 hct hbr (by simpa using hcodeThen) hrel1 hpc1
                have hrun12 : x86StepN prog (3 + s2) xs = .ok xs2 := by
                  rw [x86StepN_add prog 3 s2 xs xs1 hrun1]; exact hrun2
                cases bctrl with
                | normal =>
                  simp only [hbr, Wasm.ByteEvalResult.ok.injEq] at hev; obtain ⟨rfl, rfl⟩ := hev
                  have hjmp : prog[base + 3 + ctLen]? = some (.jmp (ceLen : Int)) := by
                    have heq : base + 3 + ctLen =
                        base + ([X86Instr.pop .rax, .test32 .rax .rax, .jcc .e (ctLen + 1 : Int)] ++ ct).length + 0 := by
                      simp [hlt]; omega
                    rw [heq]; exact hcodeJmp 0 (by simp)
                  have hpc2 : xs2.pc = base + 3 + ctLen := by simp only [CtrlTarget, hlt] at hct2; exact hct2
                  have hrun3 : ∃ xs3, x86StepN prog 1 xs2 = .ok xs3 ∧
                      xs3.pc = endPC ∧ StateRel st' xs3 ∧ xs3.callStk = xs2.callStk := by
                    refine ⟨?_, ?_, ?_, ?_, ?_⟩
                    case refine_2 =>
                      simp only [x86StepN, x86Step, jumpRel, hrel2.notHalted, hpc2, hjmp,
                        Bool.false_eq_true, ↓reduceIte]; rfl
                    · dsimp only; omega
                    · exact ⟨rfl, hrel2.stackEq, hrel2.localsEq, hrel2.globalsEq, hrel2.memEq⟩
                    · rfl
                  obtain ⟨xs3, hstep3, hpc3, hrel3, hcs3⟩ := hrun3
                  refine ⟨3 + s2 + 1, xs3, ?_, by simp only [CtrlTarget, List.length_append, List.length_cons, List.length_nil, endPC] at hpc3 ⊢; omega, hrel3,
                    hcs3.trans (hcs2.trans hcs1)⟩
                  rw [x86StepN_add prog (3 + s2) 1 xs xs2 hrun12]; exact hstep3
                | br d =>
                  cases d with
                  | zero =>
                    simp only [hbr, Wasm.ByteEvalResult.ok.injEq] at hev; obtain ⟨rfl, rfl⟩ := hev
                    simp only [CtrlTarget, List.getElem?_cons_zero, Option.some.injEq] at hct2
                    exact ⟨3 + s2, xs2, hrun12, by simp only [CtrlTarget, List.length_append, List.length_cons, List.length_nil, endPC] at hct2 ⊢; omega, hrel2, hcs2.trans hcs1⟩
                  | succ d' =>
                    simp only [hbr, Wasm.ByteEvalResult.ok.injEq] at hev; obtain ⟨rfl, rfl⟩ := hev
                    simp only [CtrlTarget, List.getElem?_cons_succ] at hct2
                    exact ⟨3 + s2, xs2, hrun12, hct2, hrel2, hcs2.trans hcs1⟩
                | ret =>
                  simp only [hbr, Wasm.ByteEvalResult.ok.injEq] at hev; obtain ⟨rfl, rfl⟩ := hev
                  exact ⟨3 + s2, xs2, hrun12, hct2, hrel2, hcs2.trans hcs1⟩
              · simp [hbr] at hev
      | call fidx =>
        simp only [compileInstrAt] at hcomp
        rcases hcm : cm fidx with _ | ⟨target, np, nr⟩; · simp [hcm] at hcomp
        simp only [hcm, Option.some.injEq] at hcomp; subst hcomp
        simp only [Wasm.byteEvalInstr] at hev
        rcases henv : env fidx with _ | spec; · simp [henv] at hev
        simp only [henv] at hev
        rcases hdec : Wasm.Decode.decodeBody spec.rawBytes with _ | body; · simp [hdec] at hev
        simp only [hdec] at hev
        rcases hpop : Wasm.popArgs spec.numParams ws.stack with _ | ⟨args, callerStack⟩; · simp [hpop] at hev
        simp only [hpop] at hev
        obtain ⟨rfl, rfl, bcode, hbcomp, hbcode⟩ := hlink fidx target np nr spec body hcm henv hdec
        have hblen : bcode.length = compiledLenList body.instrs :=
          compileInstrsAt_length cm target [] (target + compiledLenList body.instrs) body.instrs bcode hbcomp
        have hcall0 : prog[base]? = some (.call target spec.numParams spec.numResults) := by
          simpa using hcode 0 (by simp)
        let fr : CallFrame := { retPC := base + 1, savedLocals := xs.locals,
                                callerStack := callerStack, numResults := spec.numResults }
        let xs1 : X86State := { xs with pc := target, locals := Wasm.initLocals args,
                                        vStack := [], callStk := fr :: xs.callStk }
        have hstepCall : x86StepN prog 1 xs = .ok xs1 := by
          simp only [x86StepN, x86Step, hrel.notHalted, hpc, hcall0, hrel.stackEq, hpop,
            Bool.false_eq_true, ↓reduceIte, xs1, fr]
        have hrel1 : StateRel { locals := Wasm.initLocals args, globals := ws.globals, mem := ws.mem, stack := [] } xs1 :=
          ⟨hrel.notHalted, rfl, rfl, hrel.globalsEq, hrel.memEq⟩
        rcases hbev : Wasm.byteEvalInstrs env f body.instrs
            { locals := Wasm.initLocals args, globals := ws.globals, mem := ws.mem, stack := [] } with ⟨bctrl, resSt⟩ | _
        · simp only [hbev] at hev
          cases bctrl with
          | br _ => simp at hev
          | normal | ret =>
            rcases htake : Wasm.takeResults spec.numResults resSt.stack with _ | retVals
            · simp [htake] at hev
            · simp only [htake, Wasm.ByteEvalResult.ok.injEq] at hev; obtain ⟨rfl, rfl⟩ := hev
              obtain ⟨sB, xs2, hrunB, hct2, hrel2, hcs2⟩ :=
                ihIs body.instrs target [] (target + compiledLenList body.instrs) bcode _ _ resSt xs1
                  hbcomp hbev (CodeAt_append_left hbcode) hrel1 rfl
              have hpc2 : xs2.pc = target + bcode.length := by
                simp only [CtrlTarget] at hct2; omega
              have hretInstr : prog[target + bcode.length]? = some .ret := by
                simpa using (CodeAt_append_right hbcode) 0 (by simp)
              let xs3 : X86State := { xs2 with pc := base + 1, locals := xs.locals,
                                               vStack := retVals ++ callerStack, callStk := xs.callStk }
              have hstepRet : x86StepN prog 1 xs2 = .ok xs3 := by
                simp only [x86StepN, x86Step, hrel2.notHalted, hpc2, hretInstr, hcs2,
                  hrel2.stackEq, htake, Bool.false_eq_true, ↓reduceIte, xs3, xs1, fr]
              refine ⟨1 + sB + 1, xs3, ?_, rfl, ⟨hrel2.notHalted, rfl, hrel.localsEq, hrel2.globalsEq, hrel2.memEq⟩, rfl⟩
              rw [x86StepN_add prog (1 + sB) 1 xs xs2 (by rw [x86StepN_add prog 1 sB xs xs1 hstepCall]; exact hrunB)]
              exact hstepRet
        · simp [hbev] at hev
      | nop | unreachable | drop | select | ret | br _ | brIf _
      | localGet _ | localSet _ | localTee _ | globalGet _ | globalSet _
      | i32Load _ _ | i64Load _ _ | i32Load8U _ _ | i32Store _ _ | i64Store _ _ | i32Store8 _ _
      | memoryCopy | memoryFill | i32Const _ | i64Const _
      | i32Eqz | i32Eq | i32Ne | i32LtS | i32LtU | i32GtS | i32GtU | i32LeS | i32LeU | i32GeS | i32GeU
      | i64Eq | i64Ne | i32Add | i32Sub | i32Mul | i32And | i32Or | i32Xor
      | i32Shl | i32ShrS | i32ShrU | i64Or | i64Shl | i64ExtendI32U =>
        exact absurd rfl hleaf
    · intro instrs base labels retPC code ws ctrl ws' xs hcomp hev hcode hrel hpc
      cases instrs with
      | nil =>
        simp only [compileInstrsAt, Option.some.injEq] at hcomp; subst hcomp
        simp only [Wasm.byteEvalInstrs, Wasm.ByteEvalResult.ok.injEq] at hev; obtain ⟨rfl, rfl⟩ := hev
        exact ⟨0, xs, rfl, by simpa [CtrlTarget] using hpc, hrel, rfl⟩
      | cons i rest =>
        simp only [compileInstrsAt] at hcomp
        rcases hci : compileInstrAt cm base labels retPC i with _ | ci; · simp [hci] at hcomp
        rcases hcr : compileInstrsAt cm (base + compiledLen i) labels retPC rest with _ | cr
        · simp [hci, hcr] at hcomp
        · simp only [hci, hcr, Option.some.injEq] at hcomp; subst hcomp
          have hlenI : ci.length = compiledLen i := compileInstrAt_length cm base labels retPC i ci hci
          simp only [Wasm.byteEvalInstrs] at hev
          rcases hi : Wasm.byteEvalInstr env f i ws with ⟨c1, st1⟩ | _
          · obtain ⟨s1, xs1, hrun1, hct1, hrel1, hcs1⟩ :=
              ihI i base labels retPC ci ws c1 st1 xs hci hi (CodeAt_append_left hcode) hrel hpc
            cases c1 with
            | normal =>
              simp only [hi] at hev
              have hpc1 : xs1.pc = base + compiledLen i := by simp only [CtrlTarget, hlenI] at hct1; exact hct1
              have hcodeR : CodeAt prog (base + compiledLen i) cr := by
                rw [← hlenI]; exact CodeAt_append_right hcode
              obtain ⟨s2, xs2, hrun2, hct2, hrel2, hcs2⟩ :=
                ihIs rest (base + compiledLen i) labels retPC cr st1 ctrl ws' xs1 hcr hev hcodeR hrel1 hpc1
              refine ⟨s1 + s2, xs2, ?_, ?_, hrel2, hcs2.trans hcs1⟩
              · rw [x86StepN_add prog s1 s2 xs xs1 hrun1]; exact hrun2
              · cases ctrl with
                | normal => simp only [CtrlTarget, List.length_append, hlenI] at hct2 ⊢; omega
                | br _ => exact hct2
                | ret => exact hct2
            | br d =>
              simp only [hi, Wasm.ByteEvalResult.ok.injEq] at hev; obtain ⟨rfl, rfl⟩ := hev
              exact ⟨s1, xs1, hrun1, hct1, hrel1, hcs1⟩
            | ret =>
              simp only [hi, Wasm.ByteEvalResult.ok.injEq] at hev; obtain ⟨rfl, rfl⟩ := hev
              exact ⟨s1, xs1, hrun1, hct1, hrel1, hcs1⟩
          · simp [hi] at hev

/-- Instruction-level forward simulation (`compileInstr_sound`, zero custom axioms). -/
theorem compileInstr_sound (env : Wasm.ModuleEnv) (fuel : Nat) (instr : Wasm.Instr)
    (code : List X86Instr) (hcomp : compileInstr instr = some code)
    (ws ws' : Wasm.ByteState) (heval : Wasm.byteEvalInstr env fuel instr ws = .ok .normal ws')
    (prog : List X86Instr) (hcode : CodeAt prog 0 code)
    (xs : X86State) (hrel : StateRel ws xs) (hpc : xs.pc = 0) :
    ∃ steps xs', x86StepN prog steps xs = .ok xs' ∧
      xs'.pc = code.length ∧ StateRel ws' xs' := by
  obtain ⟨steps, xs', hrun, hct, hrel', _⟩ :=
    (compile_sound_at env emptyCallMap prog (ProgLinked_empty env prog) fuel).1
      instr 0 [] (compiledLen instr) code ws .normal ws' xs hcomp heval hcode hrel hpc
  exact ⟨steps, xs', hrun, by simpa [CtrlTarget] using hct, hrel'⟩

/-- Multi-instruction sequence forward simulation (`compileInstrs_sound`, zero custom axioms). -/
theorem compileInstrs_sound (env : Wasm.ModuleEnv) (fuel : Nat) (instrs : List Wasm.Instr)
    (code : List X86Instr) (hcomp : compileInstrs instrs = some code)
    (ws ws' : Wasm.ByteState) (ctrl : Wasm.Control)
    (hctrl : ctrl = .normal ∨ ctrl = .ret)
    (heval : Wasm.byteEvalInstrs env fuel instrs ws = .ok ctrl ws')
    (prog : List X86Instr) (hcode : CodeAt prog 0 code)
    (xs : X86State) (hrel : StateRel ws xs) (hpc : xs.pc = 0) :
    ∃ steps xs', x86StepN prog steps xs = .ok xs' ∧
      xs'.pc = code.length ∧ StateRel ws' xs' := by
  have hlen : code.length = compiledLenList instrs :=
    compileInstrsAt_length emptyCallMap 0 [] (compiledLenList instrs) instrs code hcomp
  obtain ⟨steps, xs', hrun, hct, hrel', _⟩ :=
    (compile_sound_at env emptyCallMap prog (ProgLinked_empty env prog) fuel).2
      instrs 0 [] (compiledLenList instrs) code ws ctrl ws' xs hcomp heval hcode hrel hpc
  rcases hctrl with rfl | rfl
  · exact ⟨steps, xs', hrun, by simpa [CtrlTarget] using hct, hrel'⟩
  · exact ⟨steps, xs', hrun, by simpa [CtrlTarget, hlen] using hct, hrel'⟩

end WasmToX86
