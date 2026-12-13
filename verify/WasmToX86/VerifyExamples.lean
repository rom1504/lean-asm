import WasmToX86.Simulation
import GeneratedVerify.VerifyKernelBytes

/-!
  `WasmToX86.VerifyExamples` — End-to-end verified compilation of real
  extracted `VERIFY_PROFILE=1` Wasm32 kernel functions from
  `GeneratedVerify.verifyKernelEnv` (`$set_error`, `$get_error`, `$clear_error`,
  `$stat_inc`, `$u32_max`, `$level_is_zero`, `$chk_expr_tag`).
-/

namespace WasmToX86

/-- Function-level forward simulation from `Wasm.byteExecRaw` to `x86EvalProg`. -/
theorem compileFunc_sound (env : Wasm.ModuleEnv) (fidx : Nat) (code : List X86Instr)
    (hcomp : compileFunc env fidx = some code)
    (spec : Wasm.FuncSpec) (hspec : env fidx = some spec)
    (fuel : Nat) (args : List UInt32) (globals : Nat → UInt32) (mem : Wasm.ByteMem)
    (outStack : List UInt32) (outGlobals : Nat → UInt32) (outMem : Wasm.ByteMem)
    (hexec : Wasm.byteExecRaw env fuel spec.rawBytes args globals mem = some (outStack, outGlobals, outMem)) :
    let xs0 : X86State := { locals := Wasm.initLocals args, globals := globals, mem := mem }
    ∃ steps xs', ∀ x86Fuel, steps ≤ x86Fuel →
      x86EvalProg code x86Fuel xs0 = .ok xs' ∧
      xs'.pc = code.length ∧
      xs'.vStack = outStack ∧ xs'.globals = outGlobals ∧ xs'.mem = outMem := by
  simp only [compileFunc, hspec, compileRawFunc, compileBody] at hcomp
  simp only [Wasm.byteExecRaw] at hexec
  cases hdec : Wasm.Decode.decodeBody spec.rawBytes with
  | none => rw [hdec] at hcomp; cases hcomp
  | some body =>
    simp only [hdec] at hcomp hexec
    cases hev : Wasm.byteEvalInstrs env fuel body.instrs
        { locals := Wasm.initLocals args, globals := globals, mem := mem, stack := [] } with
    | trap _ => rw [hev] at hexec; cases hexec
    | ok ctrl ws' =>
      have hcn := (compile_ctrl_normal env fuel).2 body.instrs code _ ctrl ws' hcomp hev
      subst hcn; simp only [hev, Option.some.injEq, Prod.mk.injEq] at hexec
      obtain ⟨rfl, rfl, rfl⟩ := hexec
      let xs0 : X86State := { locals := Wasm.initLocals args, globals := globals, mem := mem }
      obtain ⟨steps, xs', hrun, hpc', hrel'⟩ :=
        compileInstrs_sound env fuel body.instrs code hcomp _ ws' hev code 0
          (CodeAt_self code) xs0 ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl
      refine ⟨steps, xs', fun x86Fuel hle => ?_⟩
      have hdone : xs'.halted = true ∨ code[xs'.pc]? = none := Or.inr (by simp [hpc'])
      exact ⟨x86EvalProg_of_stepN code steps x86Fuel xs0 xs' hrun hdone hle,
             by simpa using hpc', hrel'.stackEq, hrel'.globalsEq, hrel'.memEq⟩

/-- Look up a concrete entry of `GeneratedVerify.verifyKernelEnv` without unfolding
    unrelated table entries. -/
private theorem array_getD_eq_of_toList {α : Type} (arr : Array α) (i : Nat) (d v : α)
    (h : arr.toList[i]? = some v) : arr.getD i d = v := by
  simp only [Array.getD]
  by_cases hlt : i < arr.size
  · simp only [hlt, ↓reduceDIte]
    have hlt' : i < arr.toList.length := by rw [Array.length_toList]; exact hlt
    have hsome : arr.toList[i]? = some (arr.toList[i]'hlt') := List.getElem?_eq_getElem hlt'
    rw [hsome] at h
    exact Option.some.inj h
  · exfalso
    have hge' : arr.toList.length ≤ i := by rw [Array.length_toList]; exact Nat.le_of_not_lt hlt
    rw [List.getElem?_eq_none hge'] at h
    cases h

theorem verifyKernelEnv_get_eq (fidx : Nat) (spec : Wasm.FuncSpec)
    (h : GeneratedVerify.verifyKernelTable.toList[fidx]? = some (some spec)) :
    GeneratedVerify.verifyKernelEnv fidx = some spec :=
  array_getD_eq_of_toList GeneratedVerify.verifyKernelTable fidx none (some spec) h

private theorem compileFunc_isSome_of_list (fidx : Nat) (spec : Wasm.FuncSpec)
    (hlist : GeneratedVerify.verifyKernelTable.toList[fidx]? = some (some spec))
    (hraw : (compileRawFunc spec.rawBytes).isSome = true) :
    (compileFunc GeneratedVerify.verifyKernelEnv fidx).isSome = true := by
  have hspec := verifyKernelEnv_get_eq fidx spec hlist
  simp only [compileFunc, hspec]; exact hraw

/-- Real `$set_error` (func idx 4: `ifElse`, `i32.load`, `i32.eqz`, `i32.or`, 3× `i32.store`). -/
theorem compile_set_error_ok : (compileFunc GeneratedVerify.verifyKernelEnv 4).isSome = true :=
  compileFunc_isSome_of_list 4 GeneratedVerify.spec_4 rfl rfl

/-- Real `$get_error` (func idx 5: `i32.const`, `i32.load`). -/
theorem compile_get_error_ok : (compileFunc GeneratedVerify.verifyKernelEnv 5).isSome = true :=
  compileFunc_isSome_of_list 5 GeneratedVerify.spec_5 rfl rfl

/-- Real `$clear_error` (func idx 6: 3× `i32.const`, `i32.store`). -/
theorem compile_clear_error_ok : (compileFunc GeneratedVerify.verifyKernelEnv 6).isSome = true :=
  compileFunc_isSome_of_list 6 GeneratedVerify.spec_6 rfl rfl

/-- Real `$stat_inc` (func idx 7: `local.get`, `i32.load`, `i32.add`, `i32.store`). -/
theorem compile_stat_inc_ok : (compileFunc GeneratedVerify.verifyKernelEnv 7).isSome = true :=
  compileFunc_isSome_of_list 7 GeneratedVerify.spec_7 rfl rfl

/-- Real `$u32_max` (func idx 21: `local.get`, `i32.ge_u`, `select`). -/
theorem compile_u32_max_ok : (compileFunc GeneratedVerify.verifyKernelEnv 21).isSome = true :=
  compileFunc_isSome_of_list 21 GeneratedVerify.spec_21 rfl rfl

/-- Real `$level_is_zero` (func idx 32: `local.get`, `i32.eqz`). -/
theorem compile_level_is_zero_ok : (compileFunc GeneratedVerify.verifyKernelEnv 32).isSome = true :=
  compileFunc_isSome_of_list 32 GeneratedVerify.spec_32 rfl rfl

/-- Real `$chk_expr_tag` (func idx 206: `i32.const`, `local.get`, `i32.shl`, `i32.add`, `i32.load`). -/
theorem compile_chk_expr_tag_ok : (compileFunc GeneratedVerify.verifyKernelEnv 206).isSome = true :=
  compileFunc_isSome_of_list 206 GeneratedVerify.spec_206 rfl rfl

/-- End-to-end x86-64 soundness inherited from `Wasm.byteExecRaw` for any compiled `verifyKernelEnv` function. -/
theorem verifyKernelEnv_x86_sound (fidx : Nat) (code : List X86Instr)
    (hcomp : compileFunc GeneratedVerify.verifyKernelEnv fidx = some code)
    (spec : Wasm.FuncSpec) (hspec : GeneratedVerify.verifyKernelEnv fidx = some spec)
    (fuel : Nat) (args : List UInt32) (globals : Nat → UInt32) (mem : Wasm.ByteMem)
    (outStack : List UInt32) (outGlobals : Nat → UInt32) (outMem : Wasm.ByteMem)
    (hexec : Wasm.byteExecRaw GeneratedVerify.verifyKernelEnv fuel spec.rawBytes args globals mem =
      some (outStack, outGlobals, outMem)) :
    let xs0 : X86State := { locals := Wasm.initLocals args, globals := globals, mem := mem }
    ∃ steps xs', ∀ x86Fuel, steps ≤ x86Fuel →
      x86EvalProg code x86Fuel xs0 = .ok xs' ∧
      xs'.pc = code.length ∧
      xs'.vStack = outStack ∧ xs'.globals = outGlobals ∧ xs'.mem = outMem :=
  compileFunc_sound GeneratedVerify.verifyKernelEnv fidx code hcomp spec hspec fuel
    args globals mem outStack outGlobals outMem hexec

end WasmToX86
