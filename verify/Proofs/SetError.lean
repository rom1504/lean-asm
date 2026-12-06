import Kernel

/-!
  `Proofs.SetError` — Formal memory-safety & functional correctness proof of
  the actual compiled `$set_error` Wasm32 bytecode from `build/lean_kernel_wasi.wasm`,
  over the unified byte-addressed `ByteMem` model.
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

/-- Helper: any 4-byte write at `{0, 4, 8}` is disjoint from all 19 canary words. -/
theorem error_range_not_canary :
    ∀ s len : Nat, (s = 0 ∧ len = 4) ∨ (s = 4 ∧ len = 4) ∨ (s = 8 ∧ len = 4) →
      Kernel.rangeNotCanary s len := by
  intro s len h c hc
  simp only [Kernel.canaryAddrs, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  decide

theorem mem_load32_of_le (m : ByteMem) (addr : UInt32) (h : addr.toNat + 4 ≤ m.sizeBytes) :
    m.load32 addr = some (m.read32 addr) :=
  Kernel.load32_of_le m addr h

theorem mem_store32_of_le (m : ByteMem) (addr val : UInt32) (h : addr.toNat + 4 ≤ m.sizeBytes) :
    m.store32 addr val = some (Kernel.write32 m addr val) :=
  Kernel.store32_of_le m addr val h

private theorem eff_0 : effectiveAddr 0 0 = some 0 := by decide
private theorem eff_4 : effectiveAddr 4 0 = some 4 := by decide
private theorem eff_8 : effectiveAddr 8 0 = some 8 := by decide

/--
  Resulting `ByteMem` after `$set_error(code, a, b)` when `12 ≤ mem.sizeBytes`.
  Either records `(code, a, b)` at `(0, 4, 8)` via little-endian 4-byte writes
  or leaves `mem` unchanged.
-/
def setErrorMem (code a b : UInt32) (mem : ByteMem) : ByteMem :=
  if ((boolToU32 (mem.read32 0 == 0) ||| boolToU32 (code == 0)) != 0) then
    Kernel.write32 (Kernel.write32 (Kernel.write32 mem 0 code) 4 a) 8 b
  else
    mem

theorem setErrorMem_sizeBytes (code a b : UInt32) (mem : ByteMem) :
    (setErrorMem code a b mem).sizeBytes = mem.sizeBytes := by
  unfold setErrorMem
  split <;> rfl

theorem setErrorMem_writes_in_error_region (code a b : UInt32) (mem : ByteMem) :
    ByteMem.NewByteWritesSatisfy mem (setErrorMem code a b mem)
      (fun s len => (s = 0 ∧ len = 4) ∨ (s = 4 ∧ len = 4) ∨ (s = 8 ∧ len = 4)) := by
  unfold setErrorMem
  split
  · intro r hr
    simp only [Kernel.write32, List.mem_cons] at hr
    rcases hr with rfl | rfl | rfl | hmemLog
    · exact Or.inr (Or.inr (Or.inr ⟨by decide, rfl⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨by decide, rfl⟩))
    · exact Or.inr (Or.inl ⟨by decide, rfl⟩)
    · exact Or.inl hmemLog
  · intro r hr; exact Or.inl hr

theorem setErrorMem_never_touches_canary (code a b : UInt32) (mem : ByteMem) :
    ByteMem.NewByteWritesSatisfy mem (setErrorMem code a b mem) Kernel.rangeNotCanary := by
  intro r hr
  rcases setErrorMem_writes_in_error_region code a b mem r hr with h | h
  · exact Or.inl h
  · exact Or.inr (error_range_not_canary r.1 r.2 h)

/--
  Instruction-level evaluation of `$set_error` over `ByteMem` for any `fuel ≥ 20`.
  Reused by callers (`$aux_alloc`, `$lctx_push`) when evaluating `Instr.call FuncId.set_error`.
-/
theorem eval_set_error_body
    (fuel : Nat) (hfuel : 20 ≤ fuel) (code a b : UInt32) (globals : Nat → UInt32) (mem : ByteMem)
    (hmem : 12 ≤ mem.sizeBytes) :
    byteEvalInstrs kernelEnv fuel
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
  simp only [byteEvalInstrs, byteEvalInstr, eff_0, hload0, initLocals, List.getD,
    List.getElem?_cons_zero, Option.getD_some]
  unfold setErrorMem
  by_cases hcond : ((boolToU32 (mem.read32 0 == 0) ||| boolToU32 (code == 0)) != 0) = true
  · simp only [hcond, ↓reduceIte, byteEvalInstrs, byteEvalInstr, initLocals, List.getD,
      List.getElem?_cons_zero, Option.getD_some, eff_0, eff_4, eff_8]
    rw [mem_store32_of_le mem 0 code (by simp; omega)]
    simp only [initLocals, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    rw [mem_store32_of_le _ 4 a (by simp [Kernel.write32]; omega)]
    simp only [initLocals, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    rw [mem_store32_of_le _ 8 b (by simp [Kernel.write32]; omega)]
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte, byteEvalInstrs]

/--
  Direct call-site lemma for `Instr.call FuncId.set_error` on any `fuel ≥ 21`.
-/
theorem eval_call_set_error
    (fuel : Nat) (hfuel : 21 ≤ fuel)
    (code a b : UInt32) (rest : List UInt32)
    (locals globals : Nat → UInt32) (mem : ByteMem)
    (hmem : 12 ≤ mem.sizeBytes) :
    byteEvalInstr kernelEnv fuel (.call FuncId.set_error)
      { locals := locals, globals := globals, mem := mem, stack := b :: a :: code :: rest } =
    .ok .normal {
      locals := locals
      globals := globals
      mem := setErrorMem code a b mem
      stack := rest
    } := by
  obtain ⟨fuel', rfl⟩ : ∃ fuel', fuel = fuel' + 1 := ⟨fuel - 1, by omega⟩
  simp only [byteEvalInstr, kernelEnv, FuncId.set_error, beq_self_eq_true, ↓reduceIte,
    decode_set_error, popArgs, List.nil_append, List.cons_append]
  rw [eval_set_error_body fuel' (by omega) code a b globals mem hmem]
  rfl

/--
  End-to-end correctness & memory safety of actual `$set_error` bytecode over `ByteMem`:
  - Never traps when `12 ≤ mem.sizeBytes`
  - Returns empty stack `[]` and leaves all globals unchanged
  - Every newly written byte range is in `{(0,4), (4,4), (8,4)}` (strictly in `[0x0000..0x000B]`)
  - Never touches any of the 17 canary words in `Kernel.canaryAddrs`
-/
theorem set_error_safe
    (code a b : UInt32) (globals : Nat → UInt32) (mem : ByteMem)
    (hmem : 12 ≤ mem.sizeBytes) :
    byteExecRaw kernelEnv 100 rawBody_set_error [code, a, b] globals mem =
      some ([], globals, setErrorMem code a b mem) ∧
    (setErrorMem code a b mem).sizeBytes = mem.sizeBytes ∧
    ByteMem.NewByteWritesSatisfy mem (setErrorMem code a b mem)
      (fun s len => (s = 0 ∧ len = 4) ∨ (s = 4 ∧ len = 4) ∨ (s = 8 ∧ len = 4)) ∧
    ByteMem.NewByteWritesSatisfy mem (setErrorMem code a b mem) Kernel.rangeNotCanary := by
  refine ⟨?_, setErrorMem_sizeBytes code a b mem,
          setErrorMem_writes_in_error_region code a b mem,
          setErrorMem_never_touches_canary code a b mem⟩
  unfold byteExecRaw
  rw [decode_set_error]
  have h := eval_set_error_body 100 (by omega) code a b globals mem hmem
  simp only [h]

end Proofs.SetError
