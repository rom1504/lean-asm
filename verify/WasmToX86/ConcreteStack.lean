import WasmToX86.ConcreteSyntax

/-!
  `WasmToX86.ConcreteStack` — Zero-axiom forward refinement proofs from abstract
  `X86State` (`vStack` + `locals`) to concrete `rsp`/`r13`-backed `X86MemState`
  with disjoint stack/locals regions strictly above the 2 GiB Wasm linear memory.
-/

namespace WasmToX86

private theorem u64_sub4_toNat {a : UInt64} (h : 4 ≤ a.toNat) :
    (a - 4).toNat = a.toNat - 4 := by
  have ha := a.toNat_lt
  rw [UInt64.toNat_sub]
  have h4 : (4 : UInt64).toNat = 4 := rfl
  rw [h4]; omega

private theorem u64_eq_of_toNat {a b : UInt64} (h : a.toNat = b.toNat) : a = b :=
  UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

private theorem u64_ne_of_toNat {a b : UInt64} (h : a.toNat ≠ b.toNat) : (a == b) = false :=
  beq_false_of_ne (fun heq => h (congrArg UInt64.toNat heq))

private theorem StackRefines.set64_scratch {sb st : UInt64} {cap : Nat}
    {xs : X86State} {ms : X86MemState} (h : StackRefines sb st cap xs ms)
    {r : Reg} (hr : isScratchReg r) (v : UInt64) :
    StackRefines sb st cap { xs.set64 r v with pc := xs.pc + 1 }
                           { ms.set64 r v with pc := ms.pc + 1 } := by
  refine ⟨h.aboveWasm, h.stackOrder, ?_, ?_, h.depthOk, ?_, ?_, ?_, ?_, h.flagsEq,
    by simp [h.pcEq], h.globalsEq, h.memEq, h.haltedEq⟩
  · simpa [X86MemState.set64, X86State.set64, hr.2.symm] using h.localsDisj
  · simpa [X86MemState.set64, X86State.set64, hr.2.symm] using h.localsBound
  · simpa [X86MemState.set64, X86State.set64, hr.1.symm] using h.rspEq
  · intro i hi
    have hst := h.stackMemEq i hi
    change (ms.set64 r v).stkMem ((ms.set64 r v).regs .rsp + (i * 4).toUInt64) = xs.vStack[i]
    simpa [X86MemState.set64, hr.1.symm] using hst
  · intro idx hidx; simpa [X86MemState.set64, X86State.set64, hr.2.symm] using h.localsMemEq idx hidx
  · intro r' h1 h2; simp only [X86MemState.set64, X86State.set64]
    by_cases he : r' == r <;> simp [he, h.regsEq r' h1 h2]

private theorem StackRefines.get32_eq {sb st : UInt64} {cap : Nat}
    {xs : X86State} {ms : X86MemState} (h : StackRefines sb st cap xs ms)
    {r : Reg} (hr : isScratchReg r) : ms.get32 r = xs.get32 r := by
  simp only [X86MemState.get32, X86State.get32, h.regsEq r hr.1 hr.2]

/-- Single-step forward refinement from abstract `x86Step` to concrete `rsp`/`r13` `x86MemStep`. -/
theorem x86Step_refines_mem (sb st : UInt64) (cap : Nat)
    (xs xs' : X86State) (ms : X86MemState) (instr : X86Instr)
    (href : StackRefines sb st cap xs ms)
    (hvalid : InstrValidFrame cap instr)
    (hheadroom : ∀ s, instr = .push s → (xs.vStack.length + 1) * 4 ≤ st.toNat - sb.toNat)
    (hstep : x86Step xs instr = .ok xs') :
    ∃ ms', x86MemStep ms instr = .ok ms' ∧ StackRefines sb st cap xs' ms' := by
  have hrcx : isScratchReg .rcx := ⟨by decide, by decide⟩
  have hrax : isScratchReg .rax := ⟨by decide, by decide⟩
  have hrsi : isScratchReg .rsi := ⟨by decide, by decide⟩
  have hrdi : isScratchReg .rdi := ⟨by decide, by decide⟩
  cases instr with
  | call _ _ _ | ret => cases hvalid
  | ud2 => simp [x86Step] at hstep
  | nop =>
    simp only [x86Step, X86StepResult.ok.injEq] at hstep; subst hstep
    exact ⟨{ ms with pc := ms.pc + 1 }, rfl,
      ⟨href.aboveWasm, href.stackOrder, href.localsDisj, href.localsBound, href.depthOk,
       href.rspEq, href.stackMemEq, href.localsMemEq, href.regsEq, href.flagsEq,
       by simp [href.pcEq], href.globalsEq, href.memEq, href.haltedEq⟩⟩
  | mov d s | mov32 d s | movzx8 d s | add32 d s | sub32 d s | imul32 d s
  | and32 d s | or32 d s | xor32 d s | add64 d s | sub64 d s | and64 d s | or64 d s | xor64 d s =>
    simp only [x86Step, X86StepResult.ok.injEq] at hstep; subst hstep
    refine ⟨_, rfl, ?_⟩
    simpa [X86State.set32, X86MemState.set32, href.regsEq d hvalid.1.1 hvalid.1.2,
      href.regsEq s hvalid.2.1 hvalid.2.2, href.get32_eq hvalid.1, href.get32_eq hvalid.2]
      using href.set64_scratch hvalid.1 _
  | movImm32 d _ | movImm64 d _ =>
    simp only [x86Step, X86StepResult.ok.injEq] at hstep; subst hstep
    exact ⟨_, rfl, by simpa [X86State.set32, X86MemState.set32] using href.set64_scratch hvalid _⟩
  | shl32 d | shr32 d | sar32 d | shl64 d | shr64 d =>
    simp only [x86Step, X86StepResult.ok.injEq] at hstep; subst hstep
    refine ⟨_, rfl, ?_⟩
    simpa [X86State.set32, X86MemState.set32, href.regsEq d hvalid.1 hvalid.2,
      href.regsEq .rcx hrcx.1 hrcx.2, href.get32_eq hvalid, href.get32_eq hrcx]
      using href.set64_scratch hvalid _
  | cmovcc cc d s =>
    simp only [x86Step] at hstep
    by_cases hc : evalCond cc xs.flags = true
    · simp only [hc, ↓reduceIte, X86StepResult.ok.injEq] at hstep; subst hstep
      refine ⟨{ ms.set32 d (ms.get32 s) with pc := ms.pc + 1 }, by simp only [x86MemStep, href.flagsEq, hc, ↓reduceIte], ?_⟩
      simpa [X86State.set32, X86MemState.set32, href.get32_eq hvalid.2] using href.set64_scratch hvalid.1 _
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, X86StepResult.ok.injEq] at hstep; subst hstep
      exact ⟨{ ms with pc := ms.pc + 1 }, by simp only [x86MemStep, href.flagsEq, hc, Bool.false_eq_true, ↓reduceIte],
        ⟨href.aboveWasm, href.stackOrder, href.localsDisj, href.localsBound, href.depthOk,
         href.rspEq, href.stackMemEq, href.localsMemEq, href.regsEq, href.flagsEq,
         by simp [href.pcEq], href.globalsEq, href.memEq, href.haltedEq⟩⟩
  | cmp32 l r | cmp64 l r | test32 l r =>
    simp only [x86Step, X86StepResult.ok.injEq] at hstep; subst hstep
    exact ⟨_, rfl, ⟨href.aboveWasm, href.stackOrder, href.localsDisj, href.localsBound, href.depthOk,
      href.rspEq, href.stackMemEq, href.localsMemEq, href.regsEq,
      by simp [href.regsEq l hvalid.1.1 hvalid.1.2, href.regsEq r hvalid.2.1 hvalid.2.2,
               href.get32_eq hvalid.1, href.get32_eq hvalid.2],
      by simp [href.pcEq], href.globalsEq, href.memEq, href.haltedEq⟩⟩
  | setcc cc d =>
    simp only [x86Step, X86StepResult.ok.injEq] at hstep; subst hstep
    refine ⟨_, rfl, ?_⟩
    simpa [X86State.set32, X86MemState.set32, href.flagsEq, href.get32_eq hvalid]
      using href.set64_scratch hvalid _
  | push src =>
    simp only [x86Step, X86StepResult.ok.injEq] at hstep; subst hstep
    have hhr := hheadroom src rfl
    have hrspGe : 4 ≤ (ms.regs .rsp).toNat := by have := href.aboveWasm; have := href.rspEq; omega
    have hrsp' : (ms.regs .rsp - 4).toNat = st.toNat - (xs.vStack.length + 1) * 4 := by
      rw [u64_sub4_toNat hrspGe, href.rspEq]; omega
    have hlt64 : st.toNat < 2 ^ 64 := st.toNat_lt
    refine ⟨_, rfl, ⟨href.aboveWasm, href.stackOrder, ?_, ?_, hhr, ?_, ?_, ?_, ?_,
      href.flagsEq, by simp [href.pcEq], href.globalsEq, href.memEq, href.haltedEq⟩⟩
    · simpa [X86MemState.writeStk, X86MemState.set64] using href.localsDisj
    · simpa [X86MemState.writeStk, X86MemState.set64] using href.localsBound
    · simpa [X86MemState.writeStk, X86MemState.set64] using hrsp'
    · intro i hi
      simp only [X86MemState.writeStk, X86MemState.set64, beq_self_eq_true, ↓reduceIte,
        List.length_cons] at hi ⊢
      cases i with
      | zero => simp [href.get32_eq hvalid]
      | succ k =>
        have hk : k < xs.vStack.length := by omega
        have hadd1 : ((ms.regs .rsp - 4) + ((k + 1) * 4).toUInt64).toNat =
            (ms.regs .rsp).toNat + k * 4 := by
          rw [u64_add_toNat_of_lt (by rw [hrsp']; omega), hrsp', href.rspEq]; omega
        have hne : ((ms.regs .rsp - 4) + ((k + 1) * 4).toUInt64 == ms.regs .rsp - 4) = false :=
          u64_ne_of_toNat (by rw [hadd1, hrsp', href.rspEq]; omega)
        have heqAddr : (ms.regs .rsp - 4) + ((k + 1) * 4).toUInt64 = ms.regs .rsp + (k * 4).toUInt64 :=
          u64_eq_of_toNat (by rw [hadd1, u64_add_toNat_of_lt (by rw [href.rspEq]; omega)])
        rw [hne]
        simp only [Bool.false_eq_true, ↓reduceIte, heqAddr, List.getElem_cons_succ]
        exact href.stackMemEq k hk
    · intro idx hidx
      simp only [X86MemState.writeStk, X86MemState.set64, show (Reg.r13 == Reg.rsp) = false from rfl,
        Bool.false_eq_true, ↓reduceIte]
      have hne : (ms.regs .r13 + (idx * 4).toUInt64 == ms.regs .rsp - 4) = false :=
        u64_ne_of_toNat (by
          rw [u64_add_toNat_of_lt (by have := href.localsBound; omega), hrsp']
          have := href.localsDisj; omega)
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      exact href.localsMemEq idx hidx
    · intro r h1 h2
      simp only [X86MemState.writeStk, X86MemState.set64, X86State.set64,
        beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte]
      exact href.regsEq r h1 h2
  | pop dst =>
    simp only [x86Step] at hstep
    rcases hstk : xs.vStack with _ | ⟨v, rest⟩; · simp [hstk] at hstep
    simp only [hstk, X86StepResult.ok.injEq] at hstep; subst hstep
    have hlt64 : st.toNat < 2 ^ 64 := st.toNat_lt
    have hv : ms.stkMem (ms.regs .rsp) = v := by
      have h0 := href.stackMemEq 0 (by simp [hstk]); simpa [hstk] using h0
    have hrsp' : (ms.regs .rsp + 4).toNat = st.toNat - rest.length * 4 := by
      have h4 : (4 : UInt64).toNat = 4 := rfl
      have hdep := href.depthOk; simp only [hstk, List.length_cons] at hdep
      have hle : (ms.regs .rsp).toNat + 4 < 2 ^ 64 := by
        have := href.rspEq; simp only [hstk, List.length_cons] at this; omega
      rw [UInt64.toNat_add, h4, Nat.mod_eq_of_lt hle, href.rspEq]
      simp only [hstk, List.length_cons]; omega
    refine ⟨_, rfl, ⟨href.aboveWasm, href.stackOrder, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      href.flagsEq, by simp [href.pcEq], href.globalsEq, href.memEq, href.haltedEq⟩⟩
    · simpa [X86MemState.set32, X86MemState.set64, hvalid.2.symm] using href.localsDisj
    · simpa [X86MemState.set32, X86MemState.set64, hvalid.2.symm] using href.localsBound
    · have := href.depthOk; simp only [hstk, List.length_cons] at this; dsimp only; omega
    · simpa [X86MemState.set32, X86MemState.set64, hvalid.1.symm] using hrsp'
    · intro i hi
      dsimp only at hi
      have hdep := href.depthOk; simp only [hstk, List.length_cons] at hdep
      simp only [X86MemState.set32, X86MemState.set64, beq_false_of_ne hvalid.1.symm,
        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
      have heqAddr : (ms.regs .rsp + 4) + (i * 4).toUInt64 = ms.regs .rsp + ((i + 1) * 4).toUInt64 :=
        u64_eq_of_toNat (by
          rw [u64_add_toNat_of_lt (by rw [hrsp']; omega), hrsp',
              u64_add_toNat_of_lt (by rw [href.rspEq]; simp only [hstk, List.length_cons]; omega),
              href.rspEq]
          simp only [hstk, List.length_cons]; omega)
      rw [heqAddr]
      have h1 := href.stackMemEq (i + 1) (by simp only [hstk, List.length_cons]; omega)
      simpa [hstk] using h1
    · intro idx hidx
      simpa [X86MemState.set32, X86MemState.set64, X86State.set32, X86State.set64, hvalid.2.symm] using href.localsMemEq idx hidx
    · intro r h1 h2
      simp only [X86MemState.set32, X86MemState.set64, X86State.set32, X86State.set64,
        beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte, hv]
      by_cases he : r == dst <;> simp [he, href.regsEq r h1 h2]
  | loadLocal dst idx =>
    simp only [x86Step, X86StepResult.ok.injEq] at hstep; subst hstep
    refine ⟨_, rfl, ?_⟩
    simp only [X86State.set32, X86MemState.set32]
    rw [href.localsMemEq idx hvalid.2]
    exact href.set64_scratch hvalid.1 (xs.locals idx).toUInt64
  | storeLocal idx src =>
    simp only [x86Step, X86StepResult.ok.injEq] at hstep; subst hstep
    have hidxCap : idx < cap := hvalid.2
    refine ⟨_, rfl, ⟨href.aboveWasm, href.stackOrder, href.localsDisj, href.localsBound, href.depthOk,
      href.rspEq, ?_, ?_, href.regsEq, href.flagsEq, by simp [href.pcEq], href.globalsEq, href.memEq, href.haltedEq⟩⟩
    · intro i hi
      dsimp only at hi
      simp only [X86MemState.writeStk]
      have hne : (ms.regs .rsp + (i * 4).toUInt64 == ms.regs .r13 + (idx * 4).toUInt64) = false :=
        u64_ne_of_toNat (by
          have hlt64 : st.toNat < 2 ^ 64 := st.toNat_lt
          have hdep := href.depthOk
          rw [u64_add_toNat_of_lt (by rw [href.rspEq]; omega), href.rspEq,
              u64_add_toNat_of_lt (by have := href.localsBound; omega)]
          have := href.localsDisj; omega)
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      exact href.stackMemEq i hi
    · intro idx' hidx'
      simp only [X86MemState.writeStk, Wasm.setAt]
      by_cases heq : idx' = idx
      · subst heq; simp [href.get32_eq hvalid.1]
      · have hne : (ms.regs .r13 + (idx' * 4).toUInt64 == ms.regs .r13 + (idx * 4).toUInt64) = false :=
          u64_ne_of_toNat (by
            rw [u64_add_toNat_of_lt (by have := href.localsBound; omega),
                u64_add_toNat_of_lt (by have := href.localsBound; omega)]
            omega)
        simp only [hne, beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte]
        exact href.localsMemEq idx' hidx'
  | loadGlobal dst idx =>
    simp only [x86Step, X86StepResult.ok.injEq] at hstep; subst hstep
    refine ⟨_, rfl, ?_⟩
    simpa [X86State.set32, X86MemState.set32, href.globalsEq] using href.set64_scratch hvalid _
  | storeGlobal idx src =>
    simp only [x86Step, X86StepResult.ok.injEq] at hstep; subst hstep
    exact ⟨_, rfl, ⟨href.aboveWasm, href.stackOrder, href.localsDisj, href.localsBound, href.depthOk,
      href.rspEq, href.stackMemEq, href.localsMemEq, href.regsEq, href.flagsEq,
      by simp [href.pcEq], by simp [href.globalsEq, href.get32_eq hvalid], href.memEq, href.haltedEq⟩⟩
  | load32 d b off =>
    simp only [x86Step] at hstep
    rcases hea : Wasm.effectiveAddr (xs.get32 b) off with _ | ea; · simp [hea] at hstep
    simp only [hea] at hstep
    rcases hld : xs.mem.load32 ea with _ | v; · simp [hld] at hstep
    simp only [hld, X86StepResult.ok.injEq] at hstep; subst hstep
    exact ⟨{ ms.set32 d v with pc := ms.pc + 1 }, by simp only [x86MemStep, href.get32_eq hvalid.2, hea, href.memEq, hld],
      by simpa [X86State.set32, X86MemState.set32] using href.set64_scratch hvalid.1 v.toUInt64⟩
  | load64 d b off =>
    simp only [x86Step] at hstep
    rcases hea : Wasm.effectiveAddr (xs.get32 b) off with _ | ea; · simp [hea] at hstep
    simp only [hea] at hstep
    rcases hld : xs.mem.load64 ea with _ | v; · simp [hld] at hstep
    simp only [hld, X86StepResult.ok.injEq] at hstep; subst hstep
    exact ⟨{ ms.set64 d v with pc := ms.pc + 1 }, by simp only [x86MemStep, href.get32_eq hvalid.2, hea, href.memEq, hld],
      href.set64_scratch hvalid.1 v⟩
  | load8u d b off =>
    simp only [x86Step] at hstep
    rcases hea : Wasm.effectiveAddr (xs.get32 b) off with _ | ea; · simp [hea] at hstep
    simp only [hea] at hstep
    rcases hld : xs.mem.load8U ea with _ | v; · simp [hld] at hstep
    simp only [hld, X86StepResult.ok.injEq] at hstep; subst hstep
    exact ⟨{ ms.set32 d v with pc := ms.pc + 1 }, by simp only [x86MemStep, href.get32_eq hvalid.2, hea, href.memEq, hld],
      by simpa [X86State.set32, X86MemState.set32] using href.set64_scratch hvalid.1 v.toUInt64⟩
  | store32 b off s =>
    simp only [x86Step] at hstep
    rcases hea : Wasm.effectiveAddr (xs.get32 b) off with _ | ea; · simp [hea] at hstep
    simp only [hea] at hstep
    rcases hst : xs.mem.store32 ea (xs.get32 s) with _ | mem'; · simp [hst] at hstep
    simp only [hst, X86StepResult.ok.injEq] at hstep; subst hstep
    exact ⟨{ ms with mem := mem', pc := ms.pc + 1 },
      by simp only [x86MemStep, href.get32_eq hvalid.1, href.get32_eq hvalid.2, hea, href.memEq, hst],
      ⟨href.aboveWasm, href.stackOrder, href.localsDisj, href.localsBound, href.depthOk,
       href.rspEq, href.stackMemEq, href.localsMemEq, href.regsEq, href.flagsEq,
       by simp [href.pcEq], href.globalsEq, rfl, href.haltedEq⟩⟩
  | store64 b off s =>
    simp only [x86Step] at hstep
    rcases hea : Wasm.effectiveAddr (xs.get32 b) off with _ | ea; · simp [hea] at hstep
    simp only [hea] at hstep
    rcases hst : xs.mem.store64 ea (xs.regs s) with _ | mem'; · simp [hst] at hstep
    simp only [hst, X86StepResult.ok.injEq] at hstep; subst hstep
    exact ⟨{ ms with mem := mem', pc := ms.pc + 1 },
      by simp only [x86MemStep, href.get32_eq hvalid.1, href.regsEq s hvalid.2.1 hvalid.2.2, hea, href.memEq, hst],
      ⟨href.aboveWasm, href.stackOrder, href.localsDisj, href.localsBound, href.depthOk,
       href.rspEq, href.stackMemEq, href.localsMemEq, href.regsEq, href.flagsEq,
       by simp [href.pcEq], href.globalsEq, rfl, href.haltedEq⟩⟩
  | store8 b off s =>
    simp only [x86Step] at hstep
    rcases hea : Wasm.effectiveAddr (xs.get32 b) off with _ | ea; · simp [hea] at hstep
    simp only [hea] at hstep
    rcases hst : xs.mem.store8 ea (xs.get32 s) with _ | mem'; · simp [hst] at hstep
    simp only [hst, X86StepResult.ok.injEq] at hstep; subst hstep
    exact ⟨{ ms with mem := mem', pc := ms.pc + 1 },
      by simp only [x86MemStep, href.get32_eq hvalid.1, href.get32_eq hvalid.2, hea, href.memEq, hst],
      ⟨href.aboveWasm, href.stackOrder, href.localsDisj, href.localsBound, href.depthOk,
       href.rspEq, href.stackMemEq, href.localsMemEq, href.regsEq, href.flagsEq,
       by simp [href.pcEq], href.globalsEq, rfl, href.haltedEq⟩⟩
  | repMovsb =>
    simp only [x86Step] at hstep
    rcases hcp : xs.mem.copyBytes (xs.get32 .rdi) (xs.get32 .rsi) (xs.get32 .rcx) with _ | mem'; · simp [hcp] at hstep
    simp only [hcp, X86StepResult.ok.injEq] at hstep; subst hstep
    exact ⟨{ ms with mem := mem', pc := ms.pc + 1 },
      by simp only [x86MemStep, href.get32_eq hrdi, href.get32_eq hrsi, href.get32_eq hrcx, href.memEq, hcp],
      ⟨href.aboveWasm, href.stackOrder, href.localsDisj, href.localsBound, href.depthOk,
       href.rspEq, href.stackMemEq, href.localsMemEq, href.regsEq, href.flagsEq,
       by simp [href.pcEq], href.globalsEq, rfl, href.haltedEq⟩⟩
  | repStosb =>
    simp only [x86Step] at hstep
    rcases hfl : xs.mem.fillBytes (xs.get32 .rdi) (xs.get32 .rax) (xs.get32 .rcx) with _ | mem'; · simp [hfl] at hstep
    simp only [hfl, X86StepResult.ok.injEq] at hstep; subst hstep
    exact ⟨{ ms with mem := mem', pc := ms.pc + 1 },
      by simp only [x86MemStep, href.get32_eq hrdi, href.get32_eq hrax, href.get32_eq hrcx, href.memEq, hfl],
      ⟨href.aboveWasm, href.stackOrder, href.localsDisj, href.localsBound, href.depthOk,
       href.rspEq, href.stackMemEq, href.localsMemEq, href.regsEq, href.flagsEq,
       by simp [href.pcEq], href.globalsEq, rfl, href.haltedEq⟩⟩
  | jmp rel =>
    simp only [x86Step, jumpRel] at hstep
    split at hstep <;> try (cases hstep; done)
    simp only [X86StepResult.ok.injEq] at hstep; subst hstep
    exact ⟨{ ms with pc := ((ms.pc + 1 : Int) + rel).toNat },
      by simp only [x86MemStep, jumpRelMem, href.pcEq, ↓reduceIte, *],
      ⟨href.aboveWasm, href.stackOrder, href.localsDisj, href.localsBound, href.depthOk,
       href.rspEq, href.stackMemEq, href.localsMemEq, href.regsEq, href.flagsEq,
       by simp [href.pcEq], href.globalsEq, href.memEq, href.haltedEq⟩⟩
  | jcc cc rel =>
    simp only [x86Step] at hstep
    by_cases hc : evalCond cc xs.flags = true
    · simp only [hc, ↓reduceIte, jumpRel] at hstep
      split at hstep <;> try (cases hstep; done)
      simp only [X86StepResult.ok.injEq] at hstep; subst hstep
      exact ⟨{ ms with pc := ((ms.pc + 1 : Int) + rel).toNat },
        by simp only [x86MemStep, jumpRelMem, href.flagsEq, href.pcEq, ↓reduceIte, *],
        ⟨href.aboveWasm, href.stackOrder, href.localsDisj, href.localsBound, href.depthOk,
         href.rspEq, href.stackMemEq, href.localsMemEq, href.regsEq, href.flagsEq,
         by simp [href.pcEq], href.globalsEq, href.memEq, href.haltedEq⟩⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, X86StepResult.ok.injEq] at hstep; subst hstep
      exact ⟨{ ms with pc := ms.pc + 1 }, by simp only [x86MemStep, href.flagsEq, hc, Bool.false_eq_true, ↓reduceIte],
        ⟨href.aboveWasm, href.stackOrder, href.localsDisj, href.localsBound, href.depthOk,
         href.rspEq, href.stackMemEq, href.localsMemEq, href.regsEq, href.flagsEq,
         by simp [href.pcEq], href.globalsEq, href.memEq, href.haltedEq⟩⟩

private theorem x86Step_vStack_le {xs xs' : X86State} {instr : X86Instr} {cap : Nat}
    (hvalid : InstrValidFrame cap instr) (hstep : x86Step xs instr = .ok xs') :
    xs'.vStack.length ≤ xs.vStack.length + 1 := by
  cases instr with
  | call _ _ _ | ret => cases hvalid
  | pop dst =>
    simp only [x86Step] at hstep
    cases hstk : xs.vStack with
    | nil => simp [hstk] at hstep
    | cons v rest =>
      simp only [hstk, X86StepResult.ok.injEq] at hstep; subst hstep; simp; omega
  | _ =>
    simp only [x86Step, jumpRel, X86State.set32, X86State.set64] at hstep
    repeat (first | split at hstep | (simp only [X86StepResult.ok.injEq] at hstep; subst hstep; simp; try omega) | cases hstep)

/-- Multi-step forward refinement from `x86StepN` to `x86MemStepN` under stack headroom. -/
theorem x86StepN_refines_mem (prog : List X86Instr) (sb st : UInt64) (cap : Nat)
    (hvalid : ∀ i ∈ prog, InstrValidFrame cap i)
    (n : Nat) (xs xs' : X86State) (ms : X86MemState)
    (href : StackRefines sb st cap xs ms)
    (hbound : (xs.vStack.length + n) * 4 ≤ st.toNat - sb.toNat)
    (hrun : x86StepN prog n xs = .ok xs') :
    ∃ ms', x86MemStepN prog n ms = .ok ms' ∧ StackRefines sb st cap xs' ms' := by
  induction n generalizing xs ms with
  | zero =>
    simp only [x86StepN, X86StepResult.ok.injEq] at hrun; subst hrun
    exact ⟨ms, rfl, href⟩
  | succ k ih =>
    unfold x86StepN at hrun; unfold x86MemStepN
    by_cases hh : xs.halted = true
    · simp only [hh, ↓reduceIte, X86StepResult.ok.injEq] at hrun; subst hrun
      exact ⟨ms, by simp [href.haltedEq, hh], href⟩
    · simp only [hh, Bool.false_eq_true, ↓reduceIte] at hrun
      rcases hget : prog[xs.pc]? with _ | instr; · simp [hget] at hrun
      simp only [hget] at hrun
      cases hst : x86Step xs instr with
      | trap _ => simp [hst] at hrun
      | ok xs1 =>
        simp only [hst] at hrun
        have hin : instr ∈ prog := List.mem_of_getElem? hget
        obtain ⟨ms1, hms1, href1⟩ := x86Step_refines_mem sb st cap xs xs1 ms instr href
          (hvalid instr hin) (fun _ _ => by omega) hst
        have hlen1 := x86Step_vStack_le (hvalid instr hin) hst
        obtain ⟨ms', hms', href'⟩ := ih xs1 ms1 href1 (by omega) hrun
        exact ⟨ms', by simp [href.haltedEq, hh, href.pcEq, hget, hms1, hms'], href'⟩

end WasmToX86
