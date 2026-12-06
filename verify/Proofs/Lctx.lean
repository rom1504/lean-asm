import Kernel
import Proofs.SetError

/-!
  `Proofs.Lctx` — Formal memory-safety & stack-discipline proofs of the actual
  compiled `$lctx_push` and `$lctx_pop` Wasm32 bytecodes from
  `build/lean_kernel_wasi.wasm`.

  Proved directly against `Wasm.Decode.decodeBody rawBody_lctx_push` and
  `Wasm.Decode.decodeBody rawBody_lctx_pop`:
  1. Under invariant `g_lctx_sp < 1048570` and `Kernel.memSizeBytes ≤ mem.sizeBytes`:
     - On overflow (`g_lctx_sp + 1 = 1048570`): `$lctx_push` returns `[0]`, leaves
       `g_lctx_sp` unchanged (`< 1048570`), calls real `$set_error(13, id, 0)`
       which writes only to `[0x0000..0x000B]` (never touching any canary).
     - On success (`g_lctx_sp + 1 < 1048570`): `$lctx_push` returns `[id]` where
       `id = g_lctx_sp + 1 < 1048570`, advances `g_lctx_sp` and `g_lctx_gen`,
       and performs 4 `i32.store`s whose addresses ALL lie strictly inside
       `[0x39000010 .. 0x39FFFF9F] ⊂ [0x39000000 .. 0x39FFFFF0] ⊂ [0x39000000 .. 0x3AFFFFF0]`
       — strictly between canaries `0x38FFFFFC` and `0x39FFFFFC`, and never
       touching ANY of the 17 canaries in `Kernel.canaryAddrs`.
  2. `$lctx_pop` decrements `g_lctx_sp` when `> 0`, leaves it `0` when `0`,
     and performs zero memory writes.
  3. Round-trip: `$lctx_push` (when not full) followed by `$lctx_pop` restores
     `g_lctx_sp` to its exact original value.
-/

namespace Proofs.Lctx

open Wasm Kernel Generated Proofs.SetError

/-- Exact decoded AST of `$lctx_push` from `rawBody_lctx_push` (proved by `rfl`). -/
theorem decode_lctx_push :
    Decode.decodeBody rawBody_lctx_push = some {
      numLocals := 2
      instrs := [
        .globalGet GlobalId.g_lctx_sp, .i32Const 1, .i32Add, .localSet 4,
        .localGet 4, .i32Const 1048570, .i32GeU,
        .ifElse .empty [
          .i32Const 13, .localGet 4, .i32Const 0, .call FuncId.set_error,
          .i32Const 0, .ret
        ] [],
        .localGet 4, .globalSet GlobalId.g_lctx_sp,
        .globalGet GlobalId.g_lctx_gen, .i32Const 1, .i32Add, .globalSet GlobalId.g_lctx_gen,
        .i32Const 0x39000000, .localGet 4, .i32Const 4, .i32Shl, .i32Add, .localSet 5,
        .localGet 5, .localGet 1, .i32Store 2 0,
        .localGet 5, .i32Const 4, .i32Add, .localGet 2, .i32Store 2 0,
        .localGet 5, .i32Const 8, .i32Add, .localGet 0, .i32Store 2 0,
        .localGet 5, .i32Const 12, .i32Add, .localGet 3, .i32Store 2 0,
        .localGet 4
      ]
    } := by rfl

/-- Exact decoded AST of `$lctx_pop` from `rawBody_lctx_pop` (proved by `rfl`). -/
theorem decode_lctx_pop :
    Decode.decodeBody rawBody_lctx_pop = some {
      numLocals := 0
      instrs := [
        .globalGet GlobalId.g_lctx_sp, .i32Const 0, .i32GtU,
        .ifElse .empty [
          .globalGet GlobalId.g_lctx_sp, .i32Const 1, .i32Sub, .globalSet GlobalId.g_lctx_sp
        ] []
      ]
    } := by rfl

private theorem boolToU32_ne_zero (b : Bool) : (boolToU32 b != 0) = b := by
  cases b <;> rfl

/-- Any address strictly inside `[0x39000010 .. 0x39FFFF9C]` is not a canary. -/
theorem lctx_addr_not_canary (a : UInt32)
    (hlo : 0x39000010 ≤ a.toNat) (hhi : a.toNat ≤ 0x39FFFF9C) :
    a ∉ Kernel.canaryAddrs := by
  intro hmem
  simp only [Kernel.canaryAddrs, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · revert hlo hhi; decide

private theorem eff_add_zero (x : UInt32) : effectiveAddr x 0 = some x := by
  unfold effectiveAddr
  have hx : x.toNat < 2 ^ 32 := x.toBitVec.isLt
  have h0 : (0 : UInt32).toNat = 0 := rfl
  simp [h0, hx]

/--
  Memory safety & correctness of actual `$lctx_push` bytecode:
  Under `g_lctx_sp < 1048570` and `Kernel.memSizeBytes ≤ mem.sizeBytes`:
  - Never traps
  - Preserves `g_lctx_sp < 1048570`
  - On overflow (`g_lctx_sp + 1 = 1048570`): returns `0`, globals unchanged, only writes
    to `[0x0000..0x000B]` via `$set_error` (never touching any canary).
  - On success (`g_lctx_sp + 1 < 1048570`): returns `id = g_lctx_sp + 1`, updates
    `g_lctx_sp := id` and `g_lctx_gen := g_lctx_gen + 1`, and ALL 4 `i32.store`s
    land strictly inside `[0x39000010 .. 0x39FFFF9F]` (strictly inside
    `[0x39000000 .. 0x3AFFFFF0]`, strictly between canaries `0x38FFFFFC` and
    `0x39FFFFFC`, and never touching ANY canary in `Kernel.canaryAddrs`).
-/
theorem lctx_push_mem_safe
    (name ty val binfo : UInt32) (globals : Nat → UInt32) (mem : Mem)
    (hmem : Kernel.memSizeBytes ≤ mem.sizeBytes)
    (hsp : (globals GlobalId.g_lctx_sp).toNat < Kernel.lctxMaxEntries) :
    let id := globals GlobalId.g_lctx_sp + 1
    ∃ ret globals' mem',
      execRaw kernelEnv 120 rawBody_lctx_push [name, ty, val, binfo] globals mem =
        some ([ret], globals', mem') ∧
      (globals' GlobalId.g_lctx_sp).toNat < Kernel.lctxMaxEntries ∧
      Mem.NewWritesSatisfy mem mem' (fun addr => addr ∉ Kernel.canaryAddrs) ∧
      (if (1048570 : UInt32) ≤ id then
        ret = 0 ∧
        globals' = globals ∧
        Mem.NewWritesSatisfy mem mem' (fun addr => addr = 0 ∨ addr = 4 ∨ addr = 8)
       else
        ret = id ∧
        globals' GlobalId.g_lctx_sp = id ∧
        globals' GlobalId.g_lctx_gen = globals GlobalId.g_lctx_gen + 1 ∧
        Mem.NewWritesSatisfy mem mem' (fun addr =>
          0x39000010 ≤ addr.toNat ∧ addr.toNat + 4 ≤ 0x39FFFFA0)) := by
  intro id
  dsimp only [id]
  have hmem12 : 12 ≤ mem.sizeBytes := by
    unfold Kernel.memSizeBytes at hmem; omega
  have hidNat : id.toNat = (globals GlobalId.g_lctx_sp).toNat + 1 := by
    show (globals GlobalId.g_lctx_sp + 1).toNat = (globals GlobalId.g_lctx_sp).toNat + 1
    rw [UInt32.toNat_add]
    have h1 : (1 : UInt32).toNat = 1 := rfl
    unfold Kernel.lctxMaxEntries at hsp
    rw [h1, Nat.mod_eq_of_lt (by omega)]
  unfold execRaw
  rw [decode_lctx_push]
  simp only [evalInstrs, evalInstr, setAt,
    beq_self_eq_true, ↓reduceIte, boolToU32_ne_zero, decide_eq_true_eq]
  by_cases hfull : (1048570 : UInt32) ≤ globals GlobalId.g_lctx_sp + 1
  · -- Overflow branch: calls `$set_error(13, id, 0)` and returns 0
    simp only [hfull, ↓reduceIte, evalInstrs, evalInstr, setAt, beq_self_eq_true]
    simp only [kernelEnv, FuncId.set_error, beq_self_eq_true, ↓reduceIte,
      decode_set_error, popArgs, List.nil_append, List.cons_append]
    rw [eval_set_error_body _ (by omega) 13 (globals GlobalId.g_lctx_sp + 1) 0 globals mem hmem12]
    exact ⟨0, globals, setErrorMem 13 (globals GlobalId.g_lctx_sp + 1) 0 mem, rfl, hsp,
      setErrorMem_never_touches_canary 13 (globals GlobalId.g_lctx_sp + 1) 0 mem,
      ⟨rfl, rfl, setErrorMem_writes_in_error_region 13 (globals GlobalId.g_lctx_sp + 1) 0 mem⟩⟩
  · -- Success branch: updates `g_lctx_sp`, `g_lctx_gen`, performs 4 bounded `i32.store`s
    have hidLt : id.toNat < 1048570 := by
      have hnotle : ¬((1048570 : UInt32).toNat ≤ id.toNat) := by
        intro hle; exact hfull (UInt32.le_iff_toNat_le.mpr hle)
      have h1048570 : (1048570 : UInt32).toNat = 1048570 := by decide
      omega
    have hidPos : 1 ≤ id.toNat := by omega
    have hsh4 : ((4 : UInt32) &&& 31).toNat % 32 = 4 := by decide
    let addr : UInt32 := (0x39000000 : UInt32) + ((globals GlobalId.g_lctx_sp + 1) <<< (4 &&& 31))
    have haddrNat : addr.toNat = 0x39000000 + id.toNat * 16 := by
      show ((0x39000000 : UInt32) + ((globals GlobalId.g_lctx_sp + 1) <<< (4 &&& 31))).toNat =
        0x39000000 + id.toNat * 16
      rw [UInt32.toNat_add, UInt32.toNat_shiftLeft, hsh4, Nat.shiftLeft_eq]
      have h0 : (0x39000000 : UInt32).toNat = 0x39000000 := by decide
      change (0x39000000 + id.toNat * 2 ^ 4 % 2 ^ 32) % 2 ^ 32 = 0x39000000 + id.toNat * 16
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have ha0Lo : 0x39000010 ≤ addr.toNat := by omega
    have ha0Hi : addr.toNat ≤ 0x39FFFF90 := by omega
    have ha4Nat : (addr + 4).toNat = addr.toNat + 4 := by
      rw [UInt32.toNat_add]; have : (4 : UInt32).toNat = 4 := rfl; rw [this, Nat.mod_eq_of_lt (by omega)]
    have ha8Nat : (addr + 8).toNat = addr.toNat + 8 := by
      rw [UInt32.toNat_add]; have : (8 : UInt32).toNat = 8 := rfl; rw [this, Nat.mod_eq_of_lt (by omega)]
    have ha12Nat : (addr + 12).toNat = addr.toNat + 12 := by
      rw [UInt32.toNat_add]; have : (12 : UInt32).toNat = 12 := rfl; rw [this, Nat.mod_eq_of_lt (by omega)]
    have hmemBound : addr.toNat + 16 ≤ mem.sizeBytes := by
      unfold Kernel.memSizeBytes at hmem; omega
    simp only [hfull, ↓reduceIte, evalInstrs,
      setAt, initLocals, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, beq_self_eq_true, Bool.false_eq_true,
      show (1 == 4) = false by rfl, show (1 == 5) = false by rfl,
      show (GlobalId.g_lctx_gen == GlobalId.g_lctx_sp) = false by decide,
      eff_add_zero]
    rw [mem_store32_of_le mem addr ty (by omega)]
    simp only [setAt, initLocals, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
      show (2 == 4) = false by rfl, show (2 == 5) = false by rfl]
    rw [mem_store32_of_le _ (addr + 4) val (by simp; omega)]
    simp only [setAt, initLocals, List.getD, List.getElem?_cons_zero,
      Option.getD_some, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
      show (0 == 4) = false by rfl, show (0 == 5) = false by rfl]
    rw [mem_store32_of_le _ (addr + 8) name (by simp; omega)]
    simp only [setAt, initLocals, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
      show (3 == 4) = false by rfl, show (3 == 5) = false by rfl]
    rw [mem_store32_of_le _ (addr + 12) binfo (by simp; omega)]
    simp only [setAt, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
      show (4 == 5) = false by rfl]
    refine ⟨id, _, _, rfl, ?_, ?_, ?_⟩
    · simp only [setAt, show (GlobalId.g_lctx_sp == GlobalId.g_lctx_gen) = false by decide,
        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
      exact hidLt
    · intro a ha
      simp only [List.mem_cons] at ha
      rcases ha with rfl | rfl | rfl | rfl | hOld
      · exact Or.inr (lctx_addr_not_canary (addr + 12) (by omega) (by omega))
      · exact Or.inr (lctx_addr_not_canary (addr + 8) (by omega) (by omega))
      · exact Or.inr (lctx_addr_not_canary (addr + 4) (by omega) (by omega))
      · exact Or.inr (lctx_addr_not_canary addr (by omega) (by omega))
      · exact Or.inl hOld
    · simp only [↓reduceIte, setAt,
        show (GlobalId.g_lctx_sp == GlobalId.g_lctx_gen) = false by decide,
        beq_self_eq_true, Bool.false_eq_true]
      refine ⟨rfl, trivial, trivial, ?_⟩
      intro a ha
      simp only [List.mem_cons] at ha
      rcases ha with rfl | rfl | rfl | rfl | hOld
      · exact Or.inr ⟨by omega, by omega⟩
      · exact Or.inr ⟨by omega, by omega⟩
      · exact Or.inr ⟨by omega, by omega⟩
      · exact Or.inr ⟨by omega, by omega⟩
      · exact Or.inl hOld

/--
  End-to-end specification of actual `$lctx_pop` bytecode:
  decrements `g_lctx_sp` by 1 if `> 0`, otherwise leaves globals unchanged;
  performs zero memory writes.
-/
theorem lctx_pop_spec (globals : Nat → UInt32) (mem : Mem) :
    execRaw kernelEnv 100 rawBody_lctx_pop [] globals mem =
      some ([],
        if (0 : UInt32) < globals GlobalId.g_lctx_sp then
          setAt globals GlobalId.g_lctx_sp (globals GlobalId.g_lctx_sp - 1)
        else
          globals,
        mem) := by
  unfold execRaw
  rw [decode_lctx_pop]
  simp only [evalInstrs, evalInstr, boolToU32_ne_zero, decide_eq_true_eq]
  by_cases hpos : (0 : UInt32) < globals GlobalId.g_lctx_sp
  · simp only [hpos, ↓reduceIte, evalInstrs, evalInstr]
  · simp only [hpos, ↓reduceIte, evalInstrs]

/--
  Round-trip stack discipline: executing `$lctx_push` (when `g_lctx_sp + 1 < 1048570`)
  followed by `$lctx_pop` restores `g_lctx_sp` to its exact original value!
-/
theorem lctx_push_pop_restores_sp
    (name ty val binfo : UInt32) (globals : Nat → UInt32) (mem : Mem)
    (hmem : Kernel.memSizeBytes ≤ mem.sizeBytes)
    (hsp : (globals GlobalId.g_lctx_sp).toNat + 1 < Kernel.lctxMaxEntries) :
    ∃ id g1 m1 g2,
      execRaw kernelEnv 120 rawBody_lctx_push [name, ty, val, binfo] globals mem = some ([id], g1, m1) ∧
      execRaw kernelEnv 100 rawBody_lctx_pop [] g1 m1 = some ([], g2, m1) ∧
      g2 GlobalId.g_lctx_sp = globals GlobalId.g_lctx_sp := by
  have hsp' : (globals GlobalId.g_lctx_sp).toNat < Kernel.lctxMaxEntries := by omega
  obtain ⟨ret, g1, m1, hpush, _, _, hbranch⟩ :=
    lctx_push_mem_safe name ty val binfo globals mem hmem hsp'
  have hidNat : (globals GlobalId.g_lctx_sp + 1).toNat = (globals GlobalId.g_lctx_sp).toNat + 1 := by
    rw [UInt32.toNat_add]
    have h1 : (1 : UInt32).toNat = 1 := rfl
    unfold Kernel.lctxMaxEntries at hsp
    rw [h1, Nat.mod_eq_of_lt (by omega)]
  have hnotfull : ¬((1048570 : UInt32) ≤ globals GlobalId.g_lctx_sp + 1) := by
    intro hle
    have hle' := UInt32.le_iff_toNat_le.mp hle
    have h1048570 : (1048570 : UInt32).toNat = 1048570 := by decide
    unfold Kernel.lctxMaxEntries at hsp
    omega
  simp only [hnotfull, ↓reduceIte] at hbranch
  obtain ⟨hret, hg1sp, _, _⟩ := hbranch
  have hpop := lctx_pop_spec g1 m1
  have hpos : (0 : UInt32) < g1 GlobalId.g_lctx_sp := by
    rw [hg1sp, UInt32.lt_iff_toNat_lt, hidNat]
    have h0 : (0 : UInt32).toNat = 0 := rfl
    omega
  simp only [hpos, ↓reduceIte] at hpop
  refine ⟨ret, g1, m1, setAt g1 GlobalId.g_lctx_sp (g1 GlobalId.g_lctx_sp - 1), hpush, hpop, ?_⟩
  simp only [setAt, beq_self_eq_true, ↓reduceIte, hg1sp]
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_sub_of_le]
  · rw [hidNat]; have h1 : (1 : UInt32).toNat = 1 := rfl; omega
  · rw [UInt32.le_iff_toNat_le, hidNat]; have h1 : (1 : UInt32).toNat = 1 := rfl; omega

end Proofs.Lctx
