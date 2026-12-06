import Kernel
import Proofs.SetError

/-!
  `Proofs.Lctx` — Formal memory-safety & stack-discipline proofs of the actual
  compiled `$lctx_push` and `$lctx_pop` Wasm32 bytecodes from
  `build/lean_kernel_wasi.wasm`.

  Proved directly against `Wasm.Decode.decodeBody rawBody_lctx_push` and
  `Wasm.Decode.decodeBody rawBody_lctx_pop`:
  1. Under invariant `g_lctx_sp < 786430` and `Kernel.memSizeBytes ≤ mem.sizeBytes`:
     - On overflow (`g_lctx_sp + 1 = 786430`): `$lctx_push` returns `[0]`, leaves
       `g_lctx_sp` unchanged (`< 786430`), calls real `$set_error(13, id, 0)`
       which writes only to `[0x0000..0x000B]` (never touching any canary).
     - On success (`g_lctx_sp + 1 < 786430`): `$lctx_push` returns `[id]` where
       `id = g_lctx_sp + 1 < 786430`, advances `g_lctx_sp`:
       - On `lctx_gen[id]` cache-reuse hit (`old_gen > g_lctx_reclaim_gen ∧ old_gen > par_gen ∧
         mem.read32 addr = ty ∧ mem.read32 (addr + 4) = val`): keeps `g_lctx_gen` unchanged
         and writes only `(name, binfo)` to `(addr + 8, addr + 12)`.
       - Otherwise: increments `g_lctx_gen`, stores the new generation to `0x39C00000 + id*4`,
         and writes `(ty, val, name, binfo)` to `(addr, addr + 4, addr + 8, addr + 12)`.
       In BOTH success paths:
       - `mem'.sizeBytes = mem.sizeBytes`, `mem'.read32 addr = ty`, and `mem'.read32 (addr + 4) = val`.
       - Every `i32.store` address lies strictly inside `[0x39000010 .. 0x39FFFFA0)` —
         strictly between canaries `0x38FFFFFC` and `0x39FFFFFC`, and never
         touching ANY of the 19 canaries in `Kernel.canaryAddrs`.
  2. `$lctx_pop` decrements `g_lctx_sp` when `> 0`, leaves it `0` when `0`,
     and performs zero memory writes.
  3. Round-trip: `$lctx_push` (when not full) followed by `$lctx_pop` restores
     `g_lctx_sp` to its exact original value.
-/

namespace Proofs.Lctx

open Wasm Kernel Generated Proofs.SetError

set_option maxRecDepth 4096 in
/-- Exact decoded AST of `$lctx_push` from `rawBody_lctx_push` (proved by `rfl`). -/
theorem decode_lctx_push :
    Decode.decodeBody rawBody_lctx_push = some {
      numLocals := 5
      instrs := [
        .globalGet GlobalId.g_lctx_sp, .i32Const 1, .i32Add, .localSet 4,
        .localGet 4, .i32Const 786430, .i32GeU,
        .ifElse .empty [
          .i32Const 13, .localGet 4, .i32Const 0, .call FuncId.set_error,
          .i32Const 0, .ret
        ] [],
        .localGet 4, .globalSet GlobalId.g_lctx_sp,
        .i32Const 0x39000000, .localGet 4, .i32Const 4, .i32Shl, .i32Add, .localSet 5,
        .localGet 4, .i32Const 2, .i32Shl, .i32Load 2 0x39C00000, .localSet 7,
        .localGet 4, .i32Const 1, .i32Sub, .i32Const 2, .i32Shl, .i32Load 2 0x39C00000, .localSet 8,
        .localGet 7, .globalGet 8, .i32GtU,
        .localGet 7, .localGet 8, .i32GtU, .i32And,
        .localGet 5, .i32Load 2 0, .localGet 1, .i32Eq,
        .localGet 5, .i32Load 2 4, .localGet 2, .i32Eq, .i32And,
        .i32And,
        .ifElse .empty [
          .localGet 5, .localGet 0, .i32Store 2 8,
          .localGet 5, .localGet 3, .i32Store 2 12,
          .localGet 4, .ret
        ] [],
        .globalGet GlobalId.g_lctx_gen, .i32Const 1, .i32Add, .localSet 6,
        .localGet 6, .globalSet GlobalId.g_lctx_gen,
        .localGet 4, .i32Const 2, .i32Shl, .localGet 6, .i32Store 2 0x39C00000,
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

private theorem boolToU32_and (a b : Bool) :
    (boolToU32 a &&& boolToU32 b) = boolToU32 (a && b) := by
  cases a <;> cases b <;> rfl

/-- Any 4-byte write strictly inside `[0x39000010 .. 0x39FFFFA0)` is disjoint from all 19 canaries. -/
theorem lctx_range_not_canary (s : Nat)
    (hlo : 0x39000010 ≤ s) (hhi : s + 4 ≤ 0x39FFFFA0) :
    Kernel.rangeNotCanary s 4 := by
  intro c hc
  simp only [Kernel.canaryAddrs, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · first | (left; exact Nat.le_trans hhi (by decide)) | (right; exact Nat.le_trans (by decide) hlo)

private theorem eff_add_zero (x : UInt32) : effectiveAddr x 0 = some x := by
  unfold effectiveAddr
  have hx : x.toNat < 2 ^ 32 := x.toBitVec.isLt
  have h0 : (0 : UInt32).toNat = 0 := rfl
  simp [h0, hx]

private theorem eff_add_of_lt (x off : UInt32) (h : x.toNat + off.toNat < 2 ^ 32) :
    effectiveAddr x off = some (x + off) := by
  unfold effectiveAddr
  have hcomm : off.toNat + x.toNat < 4294967296 := by omega
  simp [hcomm, UInt32.add_comm]

private theorem fwd_step {env : ModuleEnv} {fuel : Nat} {i : Instr} {is : List Instr}
    {st st1 : ByteState} (h : byteEvalInstr env fuel i st = .ok .normal st1) :
    byteEvalInstrs env (fuel + 1) (i :: is) st = byteEvalInstrs env fuel is st1 := by
  simp only [byteEvalInstrs, h]

private theorem fwd_store32 {env : ModuleEnv} {fuel align : Nat} {off : UInt32} {is : List Instr}
    {locs globs : Nat → UInt32} {m m' : ByteMem} {v a ea : UInt32} {stk : List UInt32}
    (heff : effectiveAddr a off = some ea) (hst : m.store32 ea v = some m') :
    byteEvalInstrs env (fuel + 2) (.i32Store align off :: is) ⟨locs, globs, m, v :: a :: stk⟩ =
      byteEvalInstrs env (fuel + 1) is ⟨locs, globs, m', stk⟩ := by
  apply fwd_step
  simp [byteEvalInstr, heff, hst]

private theorem fwd_load32 {env : ModuleEnv} {fuel align : Nat} {off : UInt32} {is : List Instr}
    {locs globs : Nat → UInt32} {m : ByteMem} {a ea v : UInt32} {stk : List UInt32}
    (heff : effectiveAddr a off = some ea) (hld : m.load32 ea = some v) :
    byteEvalInstrs env (fuel + 2) (.i32Load align off :: is) ⟨locs, globs, m, a :: stk⟩ =
      byteEvalInstrs env (fuel + 1) is ⟨locs, globs, m, v :: stk⟩ := by
  apply fwd_step
  simp [byteEvalInstr, heff, hld]

private theorem fwd_localGet {env : ModuleEnv} {fuel idx : Nat} {is : List Instr}
    {locs globs : Nat → UInt32} {m : ByteMem} {stk : List UInt32} :
    byteEvalInstrs env (fuel + 2) (.localGet idx :: is) ⟨locs, globs, m, stk⟩ =
      byteEvalInstrs env (fuel + 1) is ⟨locs, globs, m, locs idx :: stk⟩ := by
  apply fwd_step; rfl

private theorem fwd_localSet {env : ModuleEnv} {fuel idx : Nat} {is : List Instr}
    {locs globs : Nat → UInt32} {m : ByteMem} {v : UInt32} {stk : List UInt32} :
    byteEvalInstrs env (fuel + 2) (.localSet idx :: is) ⟨locs, globs, m, v :: stk⟩ =
      byteEvalInstrs env (fuel + 1) is ⟨setAt locs idx v, globs, m, stk⟩ := by
  apply fwd_step; rfl

private theorem fwd_globalGet {env : ModuleEnv} {fuel idx : Nat} {is : List Instr}
    {locs globs : Nat → UInt32} {m : ByteMem} {stk : List UInt32} :
    byteEvalInstrs env (fuel + 2) (.globalGet idx :: is) ⟨locs, globs, m, stk⟩ =
      byteEvalInstrs env (fuel + 1) is ⟨locs, globs, m, globs idx :: stk⟩ := by
  apply fwd_step; rfl

private theorem fwd_globalSet {env : ModuleEnv} {fuel idx : Nat} {is : List Instr}
    {locs globs : Nat → UInt32} {m : ByteMem} {v : UInt32} {stk : List UInt32} :
    byteEvalInstrs env (fuel + 2) (.globalSet idx :: is) ⟨locs, globs, m, v :: stk⟩ =
      byteEvalInstrs env (fuel + 1) is ⟨locs, setAt globs idx v, m, stk⟩ := by
  apply fwd_step; rfl

private theorem fwd_i32Const {env : ModuleEnv} {fuel : Nat} {c : UInt32} {is : List Instr}
    {locs globs : Nat → UInt32} {m : ByteMem} {stk : List UInt32} :
    byteEvalInstrs env (fuel + 2) (.i32Const c :: is) ⟨locs, globs, m, stk⟩ =
      byteEvalInstrs env (fuel + 1) is ⟨locs, globs, m, c :: stk⟩ := by
  apply fwd_step; rfl

private theorem fwd_i32Add {env : ModuleEnv} {fuel : Nat} {is : List Instr}
    {locs globs : Nat → UInt32} {m : ByteMem} {b a : UInt32} {stk : List UInt32} :
    byteEvalInstrs env (fuel + 2) (.i32Add :: is) ⟨locs, globs, m, b :: a :: stk⟩ =
      byteEvalInstrs env (fuel + 1) is ⟨locs, globs, m, (a + b) :: stk⟩ := by
  apply fwd_step; rfl

private theorem fwd_i32Sub {env : ModuleEnv} {fuel : Nat} {is : List Instr}
    {locs globs : Nat → UInt32} {m : ByteMem} {b a : UInt32} {stk : List UInt32} :
    byteEvalInstrs env (fuel + 2) (.i32Sub :: is) ⟨locs, globs, m, b :: a :: stk⟩ =
      byteEvalInstrs env (fuel + 1) is ⟨locs, globs, m, (a - b) :: stk⟩ := by
  apply fwd_step; rfl

private theorem fwd_i32Shl {env : ModuleEnv} {fuel : Nat} {is : List Instr}
    {locs globs : Nat → UInt32} {m : ByteMem} {b a : UInt32} {stk : List UInt32} :
    byteEvalInstrs env (fuel + 2) (.i32Shl :: is) ⟨locs, globs, m, b :: a :: stk⟩ =
      byteEvalInstrs env (fuel + 1) is ⟨locs, globs, m, (a <<< (b &&& 31)) :: stk⟩ := by
  apply fwd_step; rfl

private theorem fwd_i32And {env : ModuleEnv} {fuel : Nat} {is : List Instr}
    {locs globs : Nat → UInt32} {m : ByteMem} {b a : UInt32} {stk : List UInt32} :
    byteEvalInstrs env (fuel + 2) (.i32And :: is) ⟨locs, globs, m, b :: a :: stk⟩ =
      byteEvalInstrs env (fuel + 1) is ⟨locs, globs, m, (a &&& b) :: stk⟩ := by
  apply fwd_step; rfl

private theorem fwd_i32Eq {env : ModuleEnv} {fuel : Nat} {is : List Instr}
    {locs globs : Nat → UInt32} {m : ByteMem} {b a : UInt32} {stk : List UInt32} :
    byteEvalInstrs env (fuel + 2) (.i32Eq :: is) ⟨locs, globs, m, b :: a :: stk⟩ =
      byteEvalInstrs env (fuel + 1) is ⟨locs, globs, m, boolToU32 (a == b) :: stk⟩ := by
  apply fwd_step; rfl

private theorem fwd_i32GtU {env : ModuleEnv} {fuel : Nat} {is : List Instr}
    {locs globs : Nat → UInt32} {m : ByteMem} {b a : UInt32} {stk : List UInt32} :
    byteEvalInstrs env (fuel + 2) (.i32GtU :: is) ⟨locs, globs, m, b :: a :: stk⟩ =
      byteEvalInstrs env (fuel + 1) is ⟨locs, globs, m, boolToU32 (b < a) :: stk⟩ := by
  apply fwd_step; rfl

private theorem fwd_i32GeU {env : ModuleEnv} {fuel : Nat} {is : List Instr}
    {locs globs : Nat → UInt32} {m : ByteMem} {b a : UInt32} {stk : List UInt32} :
    byteEvalInstrs env (fuel + 2) (.i32GeU :: is) ⟨locs, globs, m, b :: a :: stk⟩ =
      byteEvalInstrs env (fuel + 1) is ⟨locs, globs, m, boolToU32 (b ≤ a) :: stk⟩ := by
  apply fwd_step; rfl

/--
  Memory safety & correctness of actual `$lctx_push` bytecode over `ByteMem`.
-/
theorem lctx_push_mem_safe
    (name ty val binfo : UInt32) (globals : Nat → UInt32) (mem : ByteMem)
    (hmem : Kernel.memSizeBytes ≤ mem.sizeBytes)
    (hsp : (globals GlobalId.g_lctx_sp).toNat < Kernel.lctxMaxEntries) :
    let id := globals GlobalId.g_lctx_sp + 1
    let addr := (0x39000000 : UInt32) + (id <<< 4)
    ∃ ret globals' mem',
      byteExecRaw kernelEnv 120 rawBody_lctx_push [name, ty, val, binfo] globals mem =
        some ([ret], globals', mem') ∧
      mem'.sizeBytes = mem.sizeBytes ∧
      (globals' GlobalId.g_lctx_sp).toNat < Kernel.lctxMaxEntries ∧
      ByteMem.NewByteWritesSatisfy mem mem' Kernel.rangeNotCanary ∧
      (if (786430 : UInt32) ≤ id then
        ret = 0 ∧
        globals' = globals ∧
        ByteMem.NewByteWritesSatisfy mem mem'
          (fun s len => (s = 0 ∧ len = 4) ∨ (s = 4 ∧ len = 4) ∨ (s = 8 ∧ len = 4))
       else
        ret = id ∧
        globals' GlobalId.g_lctx_sp = id ∧
        (globals' GlobalId.g_lctx_gen = globals GlobalId.g_lctx_gen ∨
         globals' GlobalId.g_lctx_gen = globals GlobalId.g_lctx_gen + 1) ∧
        mem'.read32 addr = ty ∧
        mem'.read32 (addr + 4) = val ∧
        ByteMem.NewByteWritesSatisfy mem mem' (fun s len =>
          0x39000010 ≤ s ∧ s + len ≤ 0x39FFFFA0)) := by
  intro id addr
  dsimp only [id, addr]
  have hmem12 : 12 ≤ mem.sizeBytes := by
    unfold Kernel.memSizeBytes at hmem; omega
  have hidNat : id.toNat = (globals GlobalId.g_lctx_sp).toNat + 1 := by
    show (globals GlobalId.g_lctx_sp + 1).toNat = (globals GlobalId.g_lctx_sp).toNat + 1
    rw [UInt32.toNat_add]
    have h1 : (1 : UInt32).toNat = 1 := rfl
    unfold Kernel.lctxMaxEntries at hsp
    rw [h1, Nat.mod_eq_of_lt (by omega)]
  unfold byteExecRaw
  rw [decode_lctx_push]
  dsimp only
  -- Step prefix: id := g_lctx_sp + 1; if id >= 786430
  rw [fwd_globalGet, fwd_i32Const, fwd_i32Add, fwd_localSet,
      fwd_localGet, fwd_i32Const, fwd_i32GeU]
  simp only [setAt, beq_self_eq_true, ↓reduceIte]
  by_cases hfull : (786430 : UInt32) ≤ globals GlobalId.g_lctx_sp + 1
  · -- Overflow branch: calls `$set_error(13, id, 0)` and returns 0
    simp only [hfull, decide_true, byteEvalInstrs, byteEvalInstr, boolToU32_ne_zero, ↓reduceIte,
      setAt, beq_self_eq_true]
    simp only [kernelEnv, FuncId.set_error, beq_self_eq_true, ↓reduceIte,
      decode_set_error, popArgs, List.nil_append, List.cons_append]
    rw [eval_set_error_body _ (by omega) 13 (globals GlobalId.g_lctx_sp + 1) 0 globals mem hmem12]
    refine ⟨0, globals, setErrorMem 13 (globals GlobalId.g_lctx_sp + 1) 0 mem, rfl, ?_, hsp,
      setErrorMem_never_touches_canary 13 (globals GlobalId.g_lctx_sp + 1) 0 mem,
      ⟨rfl, rfl, setErrorMem_writes_in_error_region 13 (globals GlobalId.g_lctx_sp + 1) 0 mem⟩⟩
    unfold setErrorMem; split <;> rfl
  · -- Success branch: updates `g_lctx_sp`, checks `lctx_gen[id]` reuse
    have hidLt : id.toNat < 786430 := by
      have hnotle : ¬((786430 : UInt32).toNat ≤ id.toNat) := by
        intro hle; exact hfull (UInt32.le_iff_toNat_le.mpr hle)
      have h786430 : (786430 : UInt32).toNat = 786430 := by decide
      omega
    have hidPos : 1 ≤ id.toNat := by omega
    have hsh2 : ((2 : UInt32) &&& 31).toNat % 32 = 2 := by decide
    have haddrNat : addr.toNat = 0x39000000 + id.toNat * 16 := by
      show ((0x39000000 : UInt32) + (id <<< 4)).toNat = 0x39000000 + id.toNat * 16
      rw [UInt32.toNat_add, UInt32.toNat_shiftLeft]
      have h4mod : (4 : UInt32).toNat % 32 = 4 := by decide
      rw [h4mod, Nat.shiftLeft_eq]
      have h0 : (0x39000000 : UInt32).toNat = 0x39000000 := by decide
      change (0x39000000 + id.toNat * 2 ^ 4 % 2 ^ 32) % 2 ^ 32 = 0x39000000 + id.toNat * 16
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have ha0Lo : 0x39000010 ≤ addr.toNat := by omega
    have ha0Hi : addr.toNat ≤ 0x39BFFFD0 := by omega
    have ha4Nat : (addr + 4).toNat = addr.toNat + 4 := by
      rw [UInt32.toNat_add]; have : (4 : UInt32).toNat = 4 := rfl; rw [this, Nat.mod_eq_of_lt (by omega)]
    have ha8Nat : (addr + 8).toNat = addr.toNat + 8 := by
      rw [UInt32.toNat_add]; have : (8 : UInt32).toNat = 8 := rfl; rw [this, Nat.mod_eq_of_lt (by omega)]
    have ha12Nat : (addr + 12).toNat = addr.toNat + 12 := by
      rw [UInt32.toNat_add]; have : (12 : UInt32).toNat = 12 := rfl; rw [this, Nat.mod_eq_of_lt (by omega)]
    let idSh2 : UInt32 := id <<< (2 &&& 31)
    have hidSh2Nat : idSh2.toNat = id.toNat * 4 := by
      show (id <<< (2 &&& 31)).toNat = id.toNat * 4
      rw [UInt32.toNat_shiftLeft, hsh2, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
    let genAddr : UInt32 := idSh2 + (0x39C00000 : UInt32)
    have hgenBase : (0x39C00000 : UInt32).toNat = 0x39C00000 := by decide
    have hgenAddrNat : genAddr.toNat = id.toNat * 4 + 0x39C00000 := by
      show (idSh2 + (0x39C00000 : UInt32)).toNat = id.toNat * 4 + 0x39C00000
      rw [UInt32.toNat_add, hidSh2Nat, hgenBase, Nat.mod_eq_of_lt (by omega)]
    have hidSub1Nat : (id - 1).toNat = id.toNat - 1 := by
      rw [UInt32.toNat_sub_of_le]
      · rfl
      · rw [UInt32.le_iff_toNat_le]; have : (1 : UInt32).toNat = 1 := rfl; omega
    let parSh2 : UInt32 := (id - 1) <<< (2 &&& 31)
    have hparSh2Nat : parSh2.toNat = (id.toNat - 1) * 4 := by
      show ((id - 1) <<< (2 &&& 31)).toNat = (id.toNat - 1) * 4
      rw [UInt32.toNat_shiftLeft, hsh2, Nat.shiftLeft_eq, hidSub1Nat, Nat.mod_eq_of_lt (by omega)]
    let parAddr : UInt32 := parSh2 + (0x39C00000 : UInt32)
    have hparAddrNat : parAddr.toNat = (id.toNat - 1) * 4 + 0x39C00000 := by
      show (parSh2 + (0x39C00000 : UInt32)).toNat = (id.toNat - 1) * 4 + 0x39C00000
      rw [UInt32.toNat_add, hparSh2Nat, hgenBase, Nat.mod_eq_of_lt (by omega)]
    have hmemBound : addr.toNat + 16 ≤ mem.sizeBytes := by
      unfold Kernel.memSizeBytes at hmem; omega
    have hgenBound : genAddr.toNat + 4 ≤ mem.sizeBytes := by
      unfold Kernel.memSizeBytes at hmem; omega
    have hparBound : parAddr.toNat + 4 ≤ mem.sizeBytes := by
      unfold Kernel.memSizeBytes at hmem; omega
    have heffGen : effectiveAddr idSh2 0x39C00000 = some genAddr :=
      eff_add_of_lt idSh2 0x39C00000 (by rw [hidSh2Nat, hgenBase]; omega)
    have heffPar : effectiveAddr parSh2 0x39C00000 = some parAddr :=
      eff_add_of_lt parSh2 0x39C00000 (by rw [hparSh2Nat, hgenBase]; omega)
    have heffA4 : effectiveAddr addr 4 = some (addr + 4) :=
      eff_add_of_lt addr 4 (by have : (4 : UInt32).toNat = 4 := rfl; omega)
    have heffA8 : effectiveAddr addr 8 = some (addr + 8) :=
      eff_add_of_lt addr 8 (by have : (8 : UInt32).toNat = 8 := rfl; omega)
    have heffA12 : effectiveAddr addr 12 = some (addr + 12) :=
      eff_add_of_lt addr 12 (by have : (12 : UInt32).toNat = 12 := rfl; omega)
    have hldGen : mem.load32 genAddr = some (mem.read32 genAddr) := mem_load32_of_le mem genAddr hgenBound
    have hldPar : mem.load32 parAddr = some (mem.read32 parAddr) := mem_load32_of_le mem parAddr hparBound
    have hldTy  : mem.load32 addr = some (mem.read32 addr) := mem_load32_of_le mem addr (by omega)
    have hldVal : mem.load32 (addr + 4) = some (mem.read32 (addr + 4)) := mem_load32_of_le mem (addr + 4) (by omega)
    -- Skip overflow if-block (false branch is [])
    have hskip : byteEvalInstr kernelEnv 112
        (.ifElse .empty [.i32Const 13, .localGet 4, .i32Const 0, .call FuncId.set_error, .i32Const 0, .ret] [])
        ⟨setAt (initLocals [name, ty, val, binfo]) 4 id, globals, mem, [boolToU32 (decide ((786430 : UInt32) ≤ id))]⟩ =
        .ok .normal ⟨setAt (initLocals [name, ty, val, binfo]) 4 id, globals, mem, []⟩ := by
      simp [id, byteEvalInstr, boolToU32_ne_zero, hfull, byteEvalInstrs]
    rw [fwd_step hskip]
    -- Step g_lctx_sp := id; addr := 0x39000000 + (id << 4)
    rw [fwd_localGet, fwd_globalSet,
        fwd_i32Const, fwd_localGet, fwd_i32Const, fwd_i32Shl, fwd_i32Add, fwd_localSet]
    simp only [setAt, beq_self_eq_true, ↓reduceIte, show ((4 : UInt32) &&& 31) = 4 by rfl]
    -- Step old_gen := load(id<<2 + 0x39C00000); par_gen := load((id-1)<<2 + 0x39C00000)
    rw [fwd_localGet, fwd_i32Const, fwd_i32Shl]
    simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    rw [fwd_load32 heffGen hldGen, fwd_localSet]
    rw [fwd_localGet, fwd_i32Const, fwd_i32Sub, fwd_i32Const, fwd_i32Shl]
    simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    rw [fwd_load32 heffPar hldPar, fwd_localSet]
    -- Step reuse condition
    rw [fwd_localGet, fwd_globalGet, fwd_i32GtU,
        fwd_localGet, fwd_localGet, fwd_i32GtU, fwd_i32And]
    simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      show (8 == GlobalId.g_lctx_sp) = false by decide]
    rw [fwd_localGet]
    simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    rw [fwd_load32 (eff_add_zero addr) hldTy,
        fwd_localGet, fwd_i32Eq]
    rw [fwd_localGet]
    simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    rw [fwd_load32 heffA4 hldVal,
        fwd_localGet, fwd_i32Eq, fwd_i32And, fwd_i32And]
    simp only [setAt, initLocals, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      boolToU32_and]
    let cond : Bool :=
      ((decide (globals 8 < mem.read32 genAddr) && decide (mem.read32 parAddr < mem.read32 genAddr)) &&
       ((mem.read32 addr == ty) && (mem.read32 (addr + 4) == val)))
    by_cases hreuse : cond = true
    · -- Reuse hit branch
      have htyEq : mem.read32 addr = ty := by
        simp only [cond, Bool.and_eq_true, beq_iff_eq] at hreuse
        exact hreuse.2.1
      have hvalEq : mem.read32 (addr + 4) = val := by
        simp only [cond, Bool.and_eq_true, beq_iff_eq] at hreuse
        exact hreuse.2.2
      let r1 := Kernel.write32 mem (addr + 8) name
      let r2 := Kernel.write32 r1 (addr + 12) binfo
      have hr1 : mem.store32 (addr + 8) name = some r1 := mem_store32_of_le mem (addr + 8) name (by omega)
      have hr2 : r1.store32 (addr + 12) binfo = some r2 := mem_store32_of_le r1 (addr + 12) binfo (by show (addr + 12).toNat + 4 ≤ mem.sizeBytes; omega)
      have hifReuse : byteEvalInstr kernelEnv 74
          (.ifElse .empty [.localGet 5, .localGet 0, .i32Store 2 8, .localGet 5, .localGet 3, .i32Store 2 12, .localGet 4, .ret] [])
          ⟨setAt (setAt (setAt (setAt (initLocals [name, ty, val, binfo]) 4 id) 5 addr) 7 (mem.read32 genAddr)) 8 (mem.read32 parAddr),
           setAt globals GlobalId.g_lctx_sp id, mem, [boolToU32 cond]⟩ =
          .ok .ret ⟨setAt (setAt (setAt (setAt (initLocals [name, ty, val, binfo]) 4 id) 5 addr) 7 (mem.read32 genAddr)) 8 (mem.read32 parAddr),
           setAt globals GlobalId.g_lctx_sp id, r2, [id]⟩ := by
        simp only [byteEvalInstr, boolToU32_ne_zero, hreuse, ↓reduceIte]
        rw [fwd_localGet, fwd_localGet]
        simp only [setAt, initLocals, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
        rw [fwd_store32 heffA8 hr1]
        rw [fwd_localGet, fwd_localGet]
        simp only [setAt, initLocals, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
        rw [fwd_store32 heffA12 hr2]
        rw [fwd_localGet]
        simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
          byteEvalInstrs, byteEvalInstr]
      dsimp only [addr, cond] at hifReuse
      rw [byteEvalInstrs, hifReuse]
      refine ⟨id, setAt globals GlobalId.g_lctx_sp id, r2, rfl, rfl, ?_, ?_, ?_⟩
      · simp only [setAt, beq_self_eq_true, ↓reduceIte]
        unfold Kernel.lctxMaxEntries; exact hidLt
      · intro r hr
        simp only [r2, r1, Kernel.write32, List.mem_cons] at hr
        rcases hr with rfl | rfl | hOld
        · exact Or.inr (lctx_range_not_canary (addr + 12).toNat (by omega) (by omega))
        · exact Or.inr (lctx_range_not_canary (addr + 8).toNat (by omega) (by omega))
        · exact Or.inl hOld
      · simp only [hfull, ↓reduceIte, setAt,
          show (GlobalId.g_lctx_gen == GlobalId.g_lctx_sp) = false by decide,
          beq_self_eq_true, Bool.false_eq_true]
        refine ⟨rfl, rfl, Or.inl trivial, ?_, ?_, ?_⟩
        · rw [Kernel.read32_write32_disjoint r1 (addr + 12) binfo addr (by omega) (by omega) (by omega)]
          rw [Kernel.read32_write32_disjoint mem (addr + 8) name addr (by omega) (by omega) (by omega)]
          exact htyEq
        · rw [Kernel.read32_write32_disjoint r1 (addr + 12) binfo (addr + 4) (by omega) (by omega) (by omega)]
          rw [Kernel.read32_write32_disjoint mem (addr + 8) name (addr + 4) (by omega) (by omega) (by omega)]
          exact hvalEq
        · intro r hr
          simp only [r2, r1, Kernel.write32, List.mem_cons] at hr
          rcases hr with rfl | rfl | hOld
          · exact Or.inr ⟨by omega, by omega⟩
          · exact Or.inr ⟨by omega, by omega⟩
          · exact Or.inl hOld
    · -- Fresh-generation branch
      have hreuseF : cond = false := Bool.eq_false_iff.mpr hreuse
      have hskipReuse : byteEvalInstr kernelEnv 74
          (.ifElse .empty [.localGet 5, .localGet 0, .i32Store 2 8, .localGet 5, .localGet 3, .i32Store 2 12, .localGet 4, .ret] [])
          ⟨setAt (setAt (setAt (setAt (initLocals [name, ty, val, binfo]) 4 id) 5 addr) 7 (mem.read32 genAddr)) 8 (mem.read32 parAddr),
           setAt globals GlobalId.g_lctx_sp id, mem, [boolToU32 cond]⟩ =
          .ok .normal ⟨setAt (setAt (setAt (setAt (initLocals [name, ty, val, binfo]) 4 id) 5 addr) 7 (mem.read32 genAddr)) 8 (mem.read32 parAddr),
           setAt globals GlobalId.g_lctx_sp id, mem, []⟩ := by
        simp [byteEvalInstr, boolToU32_ne_zero, hreuseF, byteEvalInstrs]
      rw [fwd_step hskipReuse]
      let m0 := Kernel.write32 mem genAddr (globals GlobalId.g_lctx_gen + 1)
      let m1 := Kernel.write32 m0 addr ty
      let m2 := Kernel.write32 m1 (addr + 4) val
      let m3 := Kernel.write32 m2 (addr + 8) name
      let m4 := Kernel.write32 m3 (addr + 12) binfo
      have hm0 : mem.store32 genAddr (globals GlobalId.g_lctx_gen + 1) = some m0 :=
        mem_store32_of_le mem genAddr (globals GlobalId.g_lctx_gen + 1) hgenBound
      have hm1 : m0.store32 addr ty = some m1 :=
        mem_store32_of_le m0 addr ty (by show addr.toNat + 4 ≤ mem.sizeBytes; omega)
      have hm2 : m1.store32 (addr + 4) val = some m2 :=
        mem_store32_of_le m1 (addr + 4) val (by show (addr + 4).toNat + 4 ≤ mem.sizeBytes; omega)
      have hm3 : m2.store32 (addr + 8) name = some m3 :=
        mem_store32_of_le m2 (addr + 8) name (by show (addr + 8).toNat + 4 ≤ mem.sizeBytes; omega)
      have hm4 : m3.store32 (addr + 12) binfo = some m4 :=
        mem_store32_of_le m3 (addr + 12) binfo (by show (addr + 12).toNat + 4 ≤ mem.sizeBytes; omega)
      -- gen := g_lctx_gen + 1; g_lctx_gen := gen
      rw [fwd_globalGet, fwd_i32Const, fwd_i32Add, fwd_localSet, fwd_localGet, fwd_globalSet]
      simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
        show (GlobalId.g_lctx_gen == GlobalId.g_lctx_sp) = false by decide]
      -- store genAddr := gen
      rw [fwd_localGet, fwd_i32Const, fwd_i32Shl, fwd_localGet]
      simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
      rw [fwd_store32 heffGen hm0]
      -- store addr := ty
      rw [fwd_localGet, fwd_localGet]
      simp only [setAt, initLocals, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
      rw [fwd_store32 (eff_add_zero addr) hm1]
      -- store (addr + 4) := val
      rw [fwd_localGet, fwd_i32Const, fwd_i32Add, fwd_localGet]
      simp only [setAt, initLocals, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
      rw [fwd_store32 (eff_add_zero (addr + 4)) hm2]
      -- store (addr + 8) := name
      rw [fwd_localGet, fwd_i32Const, fwd_i32Add, fwd_localGet]
      simp only [setAt, initLocals, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
      rw [fwd_store32 (eff_add_zero (addr + 8)) hm3]
      -- store (addr + 12) := binfo
      rw [fwd_localGet, fwd_i32Const, fwd_i32Add, fwd_localGet]
      simp only [setAt, initLocals, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
      rw [fwd_store32 (eff_add_zero (addr + 12)) hm4]
      -- return id
      rw [fwd_localGet]
      simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
        byteEvalInstrs]
      refine ⟨id, setAt (setAt globals GlobalId.g_lctx_sp id) GlobalId.g_lctx_gen (globals GlobalId.g_lctx_gen + 1),
        m4, rfl, rfl, ?_, ?_, ?_⟩
      · simp only [setAt, show (GlobalId.g_lctx_sp == GlobalId.g_lctx_gen) = false by decide,
          beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
        unfold Kernel.lctxMaxEntries; exact hidLt
      · intro r hr
        simp only [m4, m3, m2, m1, m0, Kernel.write32, List.mem_cons] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | hOld
        · exact Or.inr (lctx_range_not_canary (addr + 12).toNat (by omega) (by omega))
        · exact Or.inr (lctx_range_not_canary (addr + 8).toNat (by omega) (by omega))
        · exact Or.inr (lctx_range_not_canary (addr + 4).toNat (by omega) (by omega))
        · exact Or.inr (lctx_range_not_canary addr.toNat (by omega) (by omega))
        · exact Or.inr (lctx_range_not_canary genAddr.toNat (by omega) (by omega))
        · exact Or.inl hOld
      · simp only [hfull, ↓reduceIte, setAt,
          show (GlobalId.g_lctx_sp == GlobalId.g_lctx_gen) = false by decide,
          beq_self_eq_true, Bool.false_eq_true]
        refine ⟨rfl, rfl, Or.inr trivial, ?_, ?_, ?_⟩
        · rw [Kernel.read32_write32_disjoint m3 (addr + 12) binfo addr (by omega) (by omega) (by omega)]
          rw [Kernel.read32_write32_disjoint m2 (addr + 8) name addr (by omega) (by omega) (by omega)]
          rw [Kernel.read32_write32_disjoint m1 (addr + 4) val addr (by omega) (by omega) (by omega)]
          exact Kernel.read32_write32_same m0 addr ty (by omega)
        · rw [Kernel.read32_write32_disjoint m3 (addr + 12) binfo (addr + 4) (by omega) (by omega) (by omega)]
          rw [Kernel.read32_write32_disjoint m2 (addr + 8) name (addr + 4) (by omega) (by omega) (by omega)]
          exact Kernel.read32_write32_same m1 (addr + 4) val (by omega)
        · intro r hr
          simp only [m4, m3, m2, m1, m0, Kernel.write32, List.mem_cons] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | hOld
          · exact Or.inr ⟨by omega, by omega⟩
          · exact Or.inr ⟨by omega, by omega⟩
          · exact Or.inr ⟨by omega, by omega⟩
          · exact Or.inr ⟨by omega, by omega⟩
          · exact Or.inr ⟨by omega, by omega⟩
          · exact Or.inl hOld

/--
  End-to-end specification of actual `$lctx_pop` bytecode over `ByteMem`.
-/
theorem lctx_pop_spec (globals : Nat → UInt32) (mem : ByteMem) :
    byteExecRaw kernelEnv 100 rawBody_lctx_pop [] globals mem =
      some ([],
        if (0 : UInt32) < globals GlobalId.g_lctx_sp then
          setAt globals GlobalId.g_lctx_sp (globals GlobalId.g_lctx_sp - 1)
        else
          globals,
        mem) := by
  unfold byteExecRaw
  rw [decode_lctx_pop]
  simp only [byteEvalInstrs, byteEvalInstr, boolToU32_ne_zero, decide_eq_true_eq]
  by_cases hpos : (0 : UInt32) < globals GlobalId.g_lctx_sp
  · simp only [hpos, ↓reduceIte, byteEvalInstrs, byteEvalInstr]
  · simp only [hpos, ↓reduceIte, byteEvalInstrs]

/--
  Round-trip stack discipline: executing `$lctx_push` (when `g_lctx_sp + 1 < 786430`)
  followed by `$lctx_pop` restores `g_lctx_sp` to its exact original value!
-/
theorem lctx_push_pop_restores_sp
    (name ty val binfo : UInt32) (globals : Nat → UInt32) (mem : ByteMem)
    (hmem : Kernel.memSizeBytes ≤ mem.sizeBytes)
    (hsp : (globals GlobalId.g_lctx_sp).toNat + 1 < Kernel.lctxMaxEntries) :
    ∃ id g1 m1 g2,
      byteExecRaw kernelEnv 120 rawBody_lctx_push [name, ty, val, binfo] globals mem = some ([id], g1, m1) ∧
      byteExecRaw kernelEnv 100 rawBody_lctx_pop [] g1 m1 = some ([], g2, m1) ∧
      g2 GlobalId.g_lctx_sp = globals GlobalId.g_lctx_sp := by
  have hsp' : (globals GlobalId.g_lctx_sp).toNat < Kernel.lctxMaxEntries := by omega
  obtain ⟨ret, g1, m1, hpush, _, _, _, hbranch⟩ :=
    lctx_push_mem_safe name ty val binfo globals mem hmem hsp'
  have hidNat : (globals GlobalId.g_lctx_sp + 1).toNat = (globals GlobalId.g_lctx_sp).toNat + 1 := by
    rw [UInt32.toNat_add]
    have h1 : (1 : UInt32).toNat = 1 := rfl
    unfold Kernel.lctxMaxEntries at hsp
    rw [h1, Nat.mod_eq_of_lt (by omega)]
  have hnotfull : ¬((786430 : UInt32) ≤ globals GlobalId.g_lctx_sp + 1) := by
    intro hle
    have hle' := UInt32.le_iff_toNat_le.mp hle
    have h786430 : (786430 : UInt32).toNat = 786430 := by decide
    unfold Kernel.lctxMaxEntries at hsp
    omega
  simp only [hnotfull, ↓reduceIte] at hbranch
  obtain ⟨hret, hg1sp, _, _, _, _⟩ := hbranch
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
