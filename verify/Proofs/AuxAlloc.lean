import Kernel
import Proofs.SetError

/-!
  `Proofs.AuxAlloc` — Formal memory-safety & correctness proof of the actual
  compiled `$aux_alloc` Wasm32 bytecode from `build/lean_kernel_wasi.wasm`.

  Proved directly against `Wasm.Decode.decodeBody rawBody_aux_alloc` with real
  execution of `call $set_error` (`rawBody_set_error`) on the OOM branch:
  1. **OOM branch** (`ptr + (count_u32 <<< 2) > 0x327FFFF0`): returns `[0]`,
     leaves `g_aux_ptr` (and all globals) unchanged, calls `$set_error(1, ptr, count_u32)`
     which only writes within `[0x0000..0x000B]` and never touches any canary.
  2. **Success branch** (`ptr + (count_u32 <<< 2) ≤ 0x327FFFF0`): returns `[ptr]`,
     advances `g_aux_ptr` to `next`, performs zero memory writes, and under
     non-wraparound (`count_u32 < 0x33000000` and `base ≤ ptr ≤ 0x327FFFF0`,
     e.g. `base = 0x2E800000` or `0x30800000`) guarantees
     `base ≤ ptr ≤ next ≤ 0x327FFFF0 < 0x327FFFFC` (never reaching the canary
     at `0x327FFFFC` or any adjacent arena).
-/

namespace Proofs.AuxAlloc

open Wasm Kernel Generated Proofs.SetError

/-- Exact decoded AST of `$aux_alloc` from `rawBody_aux_alloc` (proved by `rfl`). -/
theorem decode_aux_alloc :
    Decode.decodeBody rawBody_aux_alloc = some {
      numLocals := 2
      instrs := [
        .globalGet GlobalId.g_aux_ptr, .localSet 1,
        .localGet 1, .localGet 0, .i32Const 2, .i32Shl, .i32Add, .localSet 2,
        .localGet 2, .i32Const 0x327FFFF0, .i32GtU,
        .ifElse .empty [
          .i32Const 1, .localGet 1, .localGet 0, .call FuncId.set_error,
          .i32Const 0, .ret
        ] [],
        .localGet 2, .globalSet GlobalId.g_aux_ptr,
        .localGet 1
      ]
    } := by rfl

private theorem boolToU32_ne_zero (b : Bool) : (boolToU32 b != 0) = b := by
  cases b <;> rfl

/--
  Exact operational specification of `$aux_alloc` on its real Wasm32 bytecode:
  - On OOM (`0x327FFFF0 < next`): returns `[0]`, globals unchanged, memory updated
    exclusively by `$set_error(1, ptr, count_u32)` (only `[0x0000..0x000B]`).
  - On success (`next ≤ 0x327FFFF0`): returns `[ptr]`, `g_aux_ptr := next`,
    memory completely unchanged (zero writes).
-/
theorem aux_alloc_spec
    (count_u32 : UInt32) (globals : Nat → UInt32) (mem : Mem)
    (hmem : 12 ≤ mem.sizeBytes) :
    let ptr  := globals GlobalId.g_aux_ptr
    let next := ptr + (count_u32 <<< (2 &&& 31))
    if (0x327FFFF0 : UInt32) < next then
      execRaw kernelEnv 100 rawBody_aux_alloc [count_u32] globals mem =
        some ([0], globals, setErrorMem 1 ptr count_u32 mem)
    else
      execRaw kernelEnv 100 rawBody_aux_alloc [count_u32] globals mem =
        some ([ptr], setAt globals GlobalId.g_aux_ptr next, mem) := by
  intro ptr next
  dsimp only [ptr, next]
  unfold execRaw
  rw [decode_aux_alloc]
  simp only [evalInstrs, evalInstr, setAt, initLocals, List.getD,
    List.getElem?_cons_zero, Option.getD_some,
    beq_self_eq_true, show (0 == 1) = false by rfl, Bool.false_eq_true, ↓reduceIte,
    boolToU32_ne_zero, decide_eq_true_eq]
  by_cases hoom : (0x327FFFF0 : UInt32) < globals GlobalId.g_aux_ptr + (count_u32 <<< (2 &&& 31))
  · -- OOM branch: executes `call $set_error` on `rawBody_set_error` and returns 0
    simp only [hoom, ↓reduceIte, evalInstrs, evalInstr, setAt, initLocals, List.getD,
      List.getElem?_cons_zero, Option.getD_some, beq_self_eq_true,
      show (0 == 1) = false by rfl, show (0 == 2) = false by rfl,
      show (1 == 2) = false by rfl, Bool.false_eq_true]
    simp only [kernelEnv, FuncId.set_error, beq_self_eq_true, ↓reduceIte,
      decode_set_error, popArgs, List.nil_append, List.cons_append]
    rw [eval_set_error_body _ (by omega) 1 (globals GlobalId.g_aux_ptr) count_u32 globals mem hmem]
    rfl
  · -- Success branch: updates `g_aux_ptr := next`, returns `ptr`, zero memory writes
    simp only [hoom, ↓reduceIte, evalInstrs,
      setAt, beq_self_eq_true, show (1 == 2) = false by rfl, Bool.false_eq_true]

/--
  Memory safety & arena-bounds preservation of `$aux_alloc` (for any lower bound
  `base ≤ 0x327FFFF0`, covering both `[0x2E800000..0x327FFFF0]` and `[0x30800000..0x327FFFF0]`):
  Under non-wraparound (`count_u32.toNat < 0x33000000`) and `base ≤ g_aux_ptr ≤ 0x327FFFF0`:
  - Execution never traps
  - `g_aux_ptr` remains strictly inside `[base .. 0x327FFFF0]` (strictly below canary `0x327FFFFC`)
  - Every newly logged memory write (if any, only on OOM) is strictly in `[0x0000..0x000B]`
    and NEVER touches any canary in `Kernel.canaryAddrs`
  - If return value `ret ≠ 0`, then `ret = old_ptr`, `new_ptr = old_ptr + 4 * count_u32`,
    and `[ret .. new_ptr)` lies strictly inside `[base .. 0x327FFFF0]`.
-/
theorem aux_alloc_mem_safe
    (base : Nat) (count_u32 : UInt32) (globals : Nat → UInt32) (mem : Mem)
    (hbase : 0 < base)
    (hmem : 12 ≤ mem.sizeBytes)
    (hptrLo : base ≤ (globals GlobalId.g_aux_ptr).toNat)
    (hptrHi : (globals GlobalId.g_aux_ptr).toNat ≤ Kernel.auxArenaLimit)
    (hcount : count_u32.toNat < 0x33000000) :
    ∃ ret globals' mem',
      execRaw kernelEnv 100 rawBody_aux_alloc [count_u32] globals mem = some ([ret], globals', mem') ∧
      base ≤ (globals' GlobalId.g_aux_ptr).toNat ∧
      (globals' GlobalId.g_aux_ptr).toNat ≤ Kernel.auxArenaLimit ∧
      (globals' GlobalId.g_aux_ptr).toNat < Kernel.auxCanaryPost.toNat ∧
      Mem.NewWritesSatisfy mem mem' (fun addr => addr ∉ Kernel.canaryAddrs) ∧
      (ret = 0 → globals' GlobalId.g_aux_ptr = globals GlobalId.g_aux_ptr) ∧
      (ret ≠ 0 →
        ret = globals GlobalId.g_aux_ptr ∧
        (globals' GlobalId.g_aux_ptr).toNat = ret.toNat + count_u32.toNat * 4 ∧
        mem' = mem) := by
  have hspec := aux_alloc_spec count_u32 globals mem hmem
  dsimp only at hspec
  have hsh : ((2 : UInt32) &&& 31).toNat % 32 = 2 := by decide
  have hnextNat :
      (globals GlobalId.g_aux_ptr + (count_u32 <<< (2 &&& 31))).toNat =
        (globals GlobalId.g_aux_ptr).toNat + count_u32.toNat * 4 := by
    rw [UInt32.toNat_add, UInt32.toNat_shiftLeft, hsh, Nat.shiftLeft_eq]
    have hmul : count_u32.toNat * 2 ^ 2 < 2 ^ 32 := by omega
    rw [Nat.mod_eq_of_lt hmul]
    have hsum : (globals GlobalId.g_aux_ptr).toNat + count_u32.toNat * 2 ^ 2 < 2 ^ 32 := by
      unfold Kernel.auxArenaLimit at hptrHi; omega
    rw [Nat.mod_eq_of_lt hsum]
  by_cases hoom : (0x327FFFF0 : UInt32) < globals GlobalId.g_aux_ptr + (count_u32 <<< (2 &&& 31))
  · simp only [hoom, ↓reduceIte] at hspec
    refine ⟨0, globals, setErrorMem 1 (globals GlobalId.g_aux_ptr) count_u32 mem,
            hspec, hptrLo, hptrHi, ?_,
            setErrorMem_never_touches_canary 1 (globals GlobalId.g_aux_ptr) count_u32 mem,
            fun _ => rfl, fun h => absurd rfl h⟩
    unfold Kernel.auxArenaLimit at hptrHi
    unfold Kernel.auxCanaryPost
    have : (0x327FFFFC : UInt32).toNat = 0x327FFFFC := by decide
    omega
  · simp only [hoom, ↓reduceIte] at hspec
    have hle : (globals GlobalId.g_aux_ptr + (count_u32 <<< (2 &&& 31))).toNat ≤ Kernel.auxArenaLimit := by
      have hnotlt : ¬((0x327FFFF0 : UInt32).toNat < (globals GlobalId.g_aux_ptr + (count_u32 <<< (2 &&& 31))).toNat) := by
        intro hlt
        exact hoom (UInt32.lt_iff_toNat_lt.mpr hlt)
      have hlim : (0x327FFFF0 : UInt32).toNat = Kernel.auxArenaLimit := by decide
      omega
    refine ⟨globals GlobalId.g_aux_ptr,
            setAt globals GlobalId.g_aux_ptr (globals GlobalId.g_aux_ptr + (count_u32 <<< (2 &&& 31))),
            mem, hspec, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [setAt, beq_self_eq_true, ↓reduceIte]; omega
    · simp only [setAt, beq_self_eq_true, ↓reduceIte]; exact hle
    · simp only [setAt, beq_self_eq_true, ↓reduceIte]
      unfold Kernel.auxArenaLimit at hle
      unfold Kernel.auxCanaryPost
      have : (0x327FFFFC : UInt32).toNat = 0x327FFFFC := by decide
      omega
    · intro addr haddr; exact Or.inl haddr
    · intro hzero
      exfalso
      have h0 : (globals GlobalId.g_aux_ptr).toNat = 0 := by rw [hzero]; rfl
      omega
    · intro _
      refine ⟨rfl, ?_, rfl⟩
      simp only [setAt, beq_self_eq_true, ↓reduceIte]
      exact hnextNat

end Proofs.AuxAlloc
