import Kernel

/-!
  `Proofs.SetError` — Formal memory-safety & functional correctness proof of
  the actual compiled `$set_error` Wasm32 bytecode from `build/lean_kernel_wasi.wasm`.
-/

namespace Proofs.SetError

open Wasm Kernel Generated

/-- Exact decoded AST of `$set_error` from `rawBody_set_error` (proved by `rfl`). -/
theorem decode_set_error :
    Decode.decodeBody rawBody_set_error = some {
      numLocals := 0
      instrs := [
        .i32Const 0, .i32Load 2 0, .i32Eqz,
        .localGet 0, .i32Eqz, .i32Or,
        .ifElse .empty [
          .i32Const 0, .localGet 0, .i32Store 2 0,
          .i32Const 4, .localGet 1, .i32Store 2 0,
          .i32Const 8, .localGet 2, .i32Store 2 0
        ] []
      ]
    } := by rfl

/-- Helper: none of `{0, 4, 8}` is a canary address. -/
theorem error_addrs_not_canary :
    ∀ a : UInt32, (a = 0 ∨ a = 4 ∨ a = 8) → a ∉ Kernel.canaryAddrs := by
  intro a ha
  rcases ha with rfl | rfl | rfl <;> decide

theorem mem_load32_of_le (m : Mem) (addr : UInt32) (h : addr.toNat + 4 ≤ m.sizeBytes) :
    m.load32 addr = some (m.read32 addr) := by
  unfold Mem.load32 Mem.inBounds; simp [h]

theorem mem_store32_of_le (m : Mem) (addr val : UInt32) (h : addr.toNat + 4 ≤ m.sizeBytes) :
    m.store32 addr val = some {
      sizeBytes := m.sizeBytes
      read32 := fun a => if a == addr then val else m.read32 a
      writeLog := addr :: m.writeLog
    } := by
  unfold Mem.store32 Mem.inBounds; simp [h]

private theorem eff_0 : effectiveAddr 0 0 = some 0 := by decide
private theorem eff_4 : effectiveAddr 4 0 = some 4 := by decide
private theorem eff_8 : effectiveAddr 8 0 = some 8 := by decide

/--
  Resulting memory after `$set_error(code, a, b)` when `12 ≤ mem.sizeBytes`.
  Either records `(code, a, b)` at `(0, 4, 8)` or leaves `mem` unchanged.
-/
def setErrorMem (code a b : UInt32) (mem : Mem) : Mem :=
  if ((boolToU32 (mem.read32 0 == 0) ||| boolToU32 (code == 0)) != 0) then
    {
      sizeBytes := mem.sizeBytes
      read32 := fun x =>
        if x == 8 then b else if x == 4 then a else if x == 0 then code else mem.read32 x
      writeLog := 8 :: 4 :: 0 :: mem.writeLog
    }
  else
    mem

theorem setErrorMem_sizeBytes (code a b : UInt32) (mem : Mem) :
    (setErrorMem code a b mem).sizeBytes = mem.sizeBytes := by
  unfold setErrorMem
  split <;> rfl

theorem setErrorMem_writes_in_error_region (code a b : UInt32) (mem : Mem) :
    Mem.NewWritesSatisfy mem (setErrorMem code a b mem) (fun addr => addr = 0 ∨ addr = 4 ∨ addr = 8) := by
  unfold setErrorMem
  split
  · intro addr haddr
    simp only [List.mem_cons] at haddr
    rcases haddr with rfl | rfl | rfl | hmemLog
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl hmemLog
  · intro addr haddr; exact Or.inl haddr

theorem setErrorMem_never_touches_canary (code a b : UInt32) (mem : Mem) :
    Mem.NewWritesSatisfy mem (setErrorMem code a b mem) (fun addr => addr ∉ Kernel.canaryAddrs) := by
  intro addr haddr
  rcases setErrorMem_writes_in_error_region code a b mem addr haddr with h | h
  · exact Or.inl h
  · exact Or.inr (error_addrs_not_canary addr h)

/--
  Instruction-level evaluation of `$set_error` for any `fuel` of the form `fuel' + 20`.
  Reused by callers (`$aux_alloc`, `$lctx_push`) when evaluating `Instr.call FuncId.set_error`.
-/
theorem eval_set_error_body
    (fuel : Nat) (hfuel : 20 ≤ fuel) (code a b : UInt32) (globals : Nat → UInt32) (mem : Mem)
    (hmem : 12 ≤ mem.sizeBytes) :
    evalInstrs kernelEnv fuel
      [ .i32Const 0, .i32Load 2 0, .i32Eqz,
        .localGet 0, .i32Eqz, .i32Or,
        .ifElse .empty [
          .i32Const 0, .localGet 0, .i32Store 2 0,
          .i32Const 4, .localGet 1, .i32Store 2 0,
          .i32Const 8, .localGet 2, .i32Store 2 0
        ] [] ]
      { locals := initLocals [code, a, b], globals := globals, mem := mem, stack := [] } =
    .ok .normal {
      locals := initLocals [code, a, b]
      globals := globals
      mem := setErrorMem code a b mem
      stack := []
    } := by
  obtain ⟨fuel', rfl⟩ : ∃ fuel', fuel = fuel' + 20 := ⟨fuel - 20, by omega⟩
  have hload0 : mem.load32 0 = some (mem.read32 0) :=
    mem_load32_of_le mem 0 (by simp; omega)
  simp only [evalInstrs, evalInstr, eff_0, hload0, initLocals, List.getD,
    List.getElem?_cons_zero, Option.getD_some]
  unfold setErrorMem
  by_cases hcond : ((boolToU32 (mem.read32 0 == 0) ||| boolToU32 (code == 0)) != 0) = true
  · simp only [hcond, ↓reduceIte, evalInstrs, evalInstr, initLocals, List.getD,
      List.getElem?_cons_zero, Option.getD_some, eff_0, eff_4, eff_8]
    rw [mem_store32_of_le mem 0 code (by simp; omega)]
    simp only [initLocals, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    rw [mem_store32_of_le _ 4 a (by simp; omega)]
    simp only [initLocals, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    rw [mem_store32_of_le _ 8 b (by simp; omega)]
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte, evalInstrs]

/--
  Direct call-site lemma for `Instr.call FuncId.set_error` on any `fuel ≥ 21`.
  Allows callers (`$aux_alloc`, `$lctx_push`) to step over `call $set_error`
  cleanly while still verifying the actual decoded `rawBody_set_error` bytecode.
-/
theorem eval_call_set_error
    (fuel : Nat) (hfuel : 21 ≤ fuel)
    (code a b : UInt32) (rest : List UInt32)
    (locals globals : Nat → UInt32) (mem : Mem)
    (hmem : 12 ≤ mem.sizeBytes) :
    evalInstr kernelEnv fuel (.call FuncId.set_error)
      { locals := locals, globals := globals, mem := mem, stack := b :: a :: code :: rest } =
    .ok .normal {
      locals := locals
      globals := globals
      mem := setErrorMem code a b mem
      stack := rest
    } := by
  obtain ⟨fuel', rfl⟩ : ∃ fuel', fuel = fuel' + 1 := ⟨fuel - 1, by omega⟩
  simp only [evalInstr, kernelEnv, FuncId.set_error, beq_self_eq_true, ↓reduceIte,
    decode_set_error, popArgs, List.nil_append, List.cons_append]
  rw [eval_set_error_body fuel' (by omega) code a b globals mem hmem]
  rfl

/--
  End-to-end correctness & memory safety of actual `$set_error` bytecode:
  - Never traps when `12 ≤ mem.sizeBytes`
  - Returns empty stack `[]` and leaves all globals unchanged
  - Every newly written address is in `{0, 4, 8}` (strictly in `[0x0000..0x000B]`)
  - Never touches any of the 17 canary words in `Kernel.canaryAddrs`
-/
theorem set_error_safe
    (code a b : UInt32) (globals : Nat → UInt32) (mem : Mem)
    (hmem : 12 ≤ mem.sizeBytes) :
    execRaw kernelEnv 100 rawBody_set_error [code, a, b] globals mem =
      some ([], globals, setErrorMem code a b mem) ∧
    (setErrorMem code a b mem).sizeBytes = mem.sizeBytes ∧
    Mem.NewWritesSatisfy mem (setErrorMem code a b mem) (fun addr => addr = 0 ∨ addr = 4 ∨ addr = 8) ∧
    Mem.NewWritesSatisfy mem (setErrorMem code a b mem) (fun addr => addr ∉ Kernel.canaryAddrs) := by
  refine ⟨?_, setErrorMem_sizeBytes code a b mem,
          setErrorMem_writes_in_error_region code a b mem,
          setErrorMem_never_touches_canary code a b mem⟩
  unfold execRaw
  rw [decode_set_error]
  have h := eval_set_error_body 100 (by omega) code a b globals mem hmem
  simp only [h]

end Proofs.SetError
