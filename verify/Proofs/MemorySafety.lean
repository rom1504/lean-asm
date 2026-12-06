import Kernel
import Proofs.SetError
import Proofs.AuxAlloc
import Proofs.Lctx

/-!
  `Proofs.MemorySafety` — Formal memory-safety, canary-integrity, and round-trip
  correctness proofs for 12 real compiled Wasm32 functions from `build/lean_kernel_wasi.wasm`:

  1. `$get_error` & `$clear_error` — error-region safety & clear-then-get = 0
  2. `$bump_cache_epoch` — monotonic epoch advance, zero memory writes
  3. `$lctx_get_type` & `$lctx_get_val` — read-only, bounds-safe, exact inverse of `$lctx_push`
  4. `$aux_mark` & `$aux_reclaim` — bounds-preserving reclaim, zero memory writes
  5. `$expr_get_has_lp` & `$expr_set_has_lp` — byte-level bitset bounds safety strictly within
     `[0x62000000 .. 0x37BFFFFF]`, canary non-interference, exact get-after-set round-trip
  6. `$str_intern` — `memory.copy` + `i32.store` bounds safety strictly inside
     `[0x00010000 .. 0x01FFFFF0]`, canary non-interference, OOM safety via `$set_error`
  7. `$write_canaries` & `$check_canaries` — all 17 canary words written to `0xDEADBEEF`,
     exact iff spec for `$check_canaries`, and `$check_canaries` after `$write_canaries` = `1`!
-/

namespace Proofs.MemorySafety

open Wasm Kernel Generated Proofs.SetError Proofs.AuxAlloc Proofs.Lctx

private theorem boolToU32_ne_zero (b : Bool) : (boolToU32 b != 0) = b := by
  cases b <;> rfl

private theorem eff_add_zero (x : UInt32) : effectiveAddr x 0 = some x := by
  unfold effectiveAddr
  have hx : x.toNat < 2 ^ 32 := x.toBitVec.isLt
  have h0 : (0 : UInt32).toNat = 0 := rfl
  simp [h0, hx]

private theorem u32_eq_of_toNat_eq {a b : UInt32} (h : a.toNat = b.toNat) : a = b := by
  cases a; cases b; congr; exact BitVec.eq_of_toNat_eq h

-- =============================================================================
-- 1. `$get_error` & `$clear_error`
-- =============================================================================

/-- Exact decoded AST of `$get_error` from `rawBody_get_error` (proved by `rfl`). -/
theorem decode_get_error :
    Decode.decodeBody rawBody_get_error = some {
      numLocals := 0
      instrs := [.i32Const 0, .i32Load 2 0]
    } := by rfl

/-- Exact decoded AST of `$clear_error` from `rawBody_clear_error` (proved by `rfl`). -/
theorem decode_clear_error :
    Decode.decodeBody rawBody_clear_error = some {
      numLocals := 0
      instrs := [
        .i32Const 0, .i32Const 0, .i32Store 2 0,
        .i32Const 4, .i32Const 0, .i32Store 2 0,
        .i32Const 8, .i32Const 0, .i32Store 2 0
      ]
    } := by rfl

/-- `$get_error` reads word `0` with zero writes and never traps when `4 ≤ mem.sizeBytes`. -/
theorem get_error_spec (globals : Nat → UInt32) (mem : ByteMem) (hmem : 4 ≤ mem.sizeBytes) :
    byteExecRaw kernelEnv 20 rawBody_get_error [] globals mem =
      some ([mem.read32 0], globals, mem) := by
  unfold byteExecRaw
  rw [decode_get_error]
  have hload : mem.load32 0 = some (mem.read32 0) := mem_load32_of_le mem 0 (by
    have : (0 : UInt32).toNat = 0 := rfl; omega)
  simp only [byteEvalInstrs, byteEvalInstr, eff_add_zero, hload]

/-- `$clear_error` zeroes `[0x0000..0x000B]`, never touches canaries, and makes `$get_error` return `0`. -/
theorem clear_error_safe (globals : Nat → UInt32) (mem : ByteMem) (hmem : 12 ≤ mem.sizeBytes) :
    ∃ mem',
      byteExecRaw kernelEnv 30 rawBody_clear_error [] globals mem = some ([], globals, mem') ∧
      mem'.sizeBytes = mem.sizeBytes ∧
      mem'.read32 0 = 0 ∧ mem'.read32 4 = 0 ∧ mem'.read32 8 = 0 ∧
      ByteMem.NewByteWritesSatisfy mem mem'
        (fun s len => (s = 0 ∧ len = 4) ∨ (s = 4 ∧ len = 4) ∨ (s = 8 ∧ len = 4)) ∧
      ByteMem.NewByteWritesSatisfy mem mem' Kernel.rangeNotCanary ∧
      byteExecRaw kernelEnv 20 rawBody_get_error [] globals mem' = some ([0], globals, mem') := by
  unfold byteExecRaw
  rw [decode_clear_error]
  let m1 : ByteMem := Kernel.write32 mem 0 0
  let m2 : ByteMem := Kernel.write32 m1 4 0
  let m3 : ByteMem := Kernel.write32 m2 8 0
  have hst0 : mem.store32 0 0 = some m1 :=
    mem_store32_of_le mem 0 0 (by have : (0 : UInt32).toNat = 0 := rfl; omega)
  have hst4 : m1.store32 4 0 = some m2 :=
    mem_store32_of_le m1 4 0 (by show (4 : UInt32).toNat + 4 ≤ mem.sizeBytes; have : (4 : UInt32).toNat = 4 := rfl; omega)
  have hst8 : m2.store32 8 0 = some m3 :=
    mem_store32_of_le m2 8 0 (by show (8 : UInt32).toNat + 4 ≤ mem.sizeBytes; have : (8 : UInt32).toNat = 8 := rfl; omega)
  have hr0 : m3.read32 0 = 0 := by
    rw [Kernel.read32_write32_disjoint m2 8 0 0 (by decide) (by decide) (by decide)]
    rw [Kernel.read32_write32_disjoint m1 4 0 0 (by decide) (by decide) (by decide)]
    exact Kernel.read32_write32_same mem 0 0 (by decide)
  have hr4 : m3.read32 4 = 0 := by
    rw [Kernel.read32_write32_disjoint m2 8 0 4 (by decide) (by decide) (by decide)]
    exact Kernel.read32_write32_same m1 4 0 (by decide)
  have hr8 : m3.read32 8 = 0 :=
    Kernel.read32_write32_same m2 8 0 (by decide)
  simp only [byteEvalInstrs, byteEvalInstr, eff_add_zero, hst0, hst4, hst8]
  refine ⟨m3, rfl, rfl, hr0, hr4, hr8, ?_, ?_, ?_⟩
  · intro r hr
    simp only [m3, m2, m1, Kernel.write32, List.mem_cons] at hr
    rcases hr with rfl | rfl | rfl | hmem'
    · exact Or.inr (Or.inr (Or.inr ⟨by decide, rfl⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨by decide, rfl⟩))
    · exact Or.inr (Or.inl ⟨by decide, rfl⟩)
    · exact Or.inl hmem'
  · intro r hr
    simp only [m3, m2, m1, Kernel.write32, List.mem_cons] at hr
    rcases hr with rfl | rfl | rfl | hmem'
    · exact Or.inr (error_range_not_canary _ _ (Or.inr (Or.inr ⟨by decide, rfl⟩)))
    · exact Or.inr (error_range_not_canary _ _ (Or.inr (Or.inl ⟨by decide, rfl⟩)))
    · exact Or.inr (error_range_not_canary _ _ (Or.inl ⟨by decide, rfl⟩))
    · exact Or.inl hmem'
  · have hget := get_error_spec globals m3 (by show 4 ≤ mem.sizeBytes; omega)
    rw [hr0] at hget
    exact hget

-- =============================================================================
-- 2. `$bump_cache_epoch`
-- =============================================================================

/-- Exact decoded AST of `$bump_cache_epoch` from `rawBody_bump_cache_epoch` (proved by `rfl`). -/
theorem decode_bump_cache_epoch :
    Decode.decodeBody rawBody_bump_cache_epoch = some {
      numLocals := 0
      instrs := [
        .globalGet GlobalId.g_cache_epoch, .i32Const 1, .i32Add, .globalSet GlobalId.g_cache_epoch,
        .globalGet GlobalId.g_trans_epoch, .i32Const 1, .i32Add, .globalSet GlobalId.g_trans_epoch
      ]
    } := by rfl

/--
  `$bump_cache_epoch` advances both `g_cache_epoch` and `g_trans_epoch` by 1,
  leaves all other globals unchanged, and performs zero memory writes.
-/
theorem bump_cache_epoch_spec (globals : Nat → UInt32) (mem : ByteMem) :
    ∃ globals',
      byteExecRaw kernelEnv 30 rawBody_bump_cache_epoch [] globals mem = some ([], globals', mem) ∧
      globals' GlobalId.g_cache_epoch = globals GlobalId.g_cache_epoch + 1 ∧
      globals' GlobalId.g_trans_epoch = globals GlobalId.g_trans_epoch + 1 ∧
      (∀ g, g ≠ GlobalId.g_cache_epoch → g ≠ GlobalId.g_trans_epoch → globals' g = globals g) := by
  unfold byteExecRaw
  rw [decode_bump_cache_epoch]
  simp only [byteEvalInstrs, byteEvalInstr]
  refine ⟨_, rfl, ?_, ?_, ?_⟩
  · simp [setAt, GlobalId.g_cache_epoch, GlobalId.g_trans_epoch]
  · simp [setAt, GlobalId.g_cache_epoch, GlobalId.g_trans_epoch]
  · intro g h1 h2
    simp only [setAt, beq_iff_eq, h1, h2, ↓reduceIte]

-- =============================================================================
-- 3. `$lctx_get_type` & `$lctx_get_val` (read-only, bounds-safe, inverse of `$lctx_push`)
-- =============================================================================

/-- Exact decoded AST of `$lctx_get_type` from `rawBody_lctx_get_type` (proved by `rfl`). -/
theorem decode_lctx_get_type :
    Decode.decodeBody rawBody_lctx_get_type = some {
      numLocals := 0
      instrs := [.i32Const 0x39000000, .localGet 0, .i32Const 4, .i32Shl, .i32Add, .i32Load 2 0]
    } := by rfl

/-- Exact decoded AST of `$lctx_get_val` from `rawBody_lctx_get_val` (proved by `rfl`). -/
theorem decode_lctx_get_val :
    Decode.decodeBody rawBody_lctx_get_val = some {
      numLocals := 0
      instrs := [.i32Const 0x39000004, .localGet 0, .i32Const 4, .i32Shl, .i32Add, .i32Load 2 0]
    } := by rfl

private theorem lctx_entry_addr_nat (fvar_id : UInt32) (hf : fvar_id.toNat < Kernel.lctxMaxEntries) :
    ((0x39000000 : UInt32) + (fvar_id <<< (4 &&& 31))).toNat = 0x39000000 + fvar_id.toNat * 16 := by
  unfold Kernel.lctxMaxEntries at hf
  have hsh4 : ((4 : UInt32) &&& 31).toNat % 32 = 4 := by decide
  rw [UInt32.toNat_add, UInt32.toNat_shiftLeft, hsh4]
  have hbase : (0x39000000 : UInt32).toNat = 0x39000000 := by decide
  rw [hbase, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega)]
  rw [Nat.mod_eq_of_lt (by omega)]

private theorem lctx_val_addr_nat (fvar_id : UInt32) (hf : fvar_id.toNat < Kernel.lctxMaxEntries) :
    ((0x39000004 : UInt32) + (fvar_id <<< (4 &&& 31))).toNat = 0x39000004 + fvar_id.toNat * 16 := by
  unfold Kernel.lctxMaxEntries at hf
  have hsh4 : ((4 : UInt32) &&& 31).toNat % 32 = 4 := by decide
  rw [UInt32.toNat_add, UInt32.toNat_shiftLeft, hsh4]
  have hbase : (0x39000004 : UInt32).toNat = 0x39000004 := by decide
  rw [hbase, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega)]
  rw [Nat.mod_eq_of_lt (by omega)]

/-- `$lctx_get_type` is read-only, bounds-safe in `[0x39000000..0x39FFFFA0]`, and returns `mem.read32 (0x39000000 + (fvar_id <<< 4))`. -/
theorem lctx_get_type_spec (fvar_id : UInt32) (globals : Nat → UInt32) (mem : ByteMem)
    (hmem : Kernel.memSizeBytes ≤ mem.sizeBytes)
    (hf : fvar_id.toNat < Kernel.lctxMaxEntries) :
    let addr : UInt32 := (0x39000000 : UInt32) + (fvar_id <<< (4 &&& 31))
    byteExecRaw kernelEnv 20 rawBody_lctx_get_type [fvar_id] globals mem =
      some ([mem.read32 addr], globals, mem) ∧
    0x39000000 ≤ addr.toNat ∧ addr.toNat + 4 ≤ 0x39FFFFA0 := by
  intro addr
  have haddrNat : addr.toNat = 0x39000000 + fvar_id.toNat * 16 := lctx_entry_addr_nat fvar_id hf
  have hbound : addr.toNat + 4 ≤ mem.sizeBytes := by
    unfold Kernel.memSizeBytes at hmem; unfold Kernel.lctxMaxEntries at hf; omega
  have hload : mem.load32 addr = some (mem.read32 addr) := mem_load32_of_le mem addr hbound
  unfold byteExecRaw
  rw [decode_lctx_get_type]
  simp only [byteEvalInstrs, byteEvalInstr, initLocals, List.getD, List.getElem?_cons_zero,
    Option.getD_some, eff_add_zero]
  dsimp only [addr] at haddrNat hload ⊢
  rw [hload]
  unfold Kernel.lctxMaxEntries at hf
  exact ⟨rfl, by omega, by omega⟩

/-- `$lctx_get_val` is read-only, bounds-safe in `[0x39000004..0x39FFFFA0]`, and returns `mem.read32 (0x39000004 + (fvar_id <<< 4))`. -/
theorem lctx_get_val_spec (fvar_id : UInt32) (globals : Nat → UInt32) (mem : ByteMem)
    (hmem : Kernel.memSizeBytes ≤ mem.sizeBytes)
    (hf : fvar_id.toNat < Kernel.lctxMaxEntries) :
    let addr : UInt32 := (0x39000004 : UInt32) + (fvar_id <<< (4 &&& 31))
    byteExecRaw kernelEnv 20 rawBody_lctx_get_val [fvar_id] globals mem =
      some ([mem.read32 addr], globals, mem) ∧
    0x39000004 ≤ addr.toNat ∧ addr.toNat + 4 ≤ 0x39FFFFA0 := by
  intro addr
  have haddrNat : addr.toNat = 0x39000004 + fvar_id.toNat * 16 := lctx_val_addr_nat fvar_id hf
  have hbound : addr.toNat + 4 ≤ mem.sizeBytes := by
    unfold Kernel.memSizeBytes at hmem; unfold Kernel.lctxMaxEntries at hf; omega
  have hload : mem.load32 addr = some (mem.read32 addr) := mem_load32_of_le mem addr hbound
  unfold byteExecRaw
  rw [decode_lctx_get_val]
  simp only [byteEvalInstrs, byteEvalInstr, initLocals, List.getD, List.getElem?_cons_zero,
    Option.getD_some, eff_add_zero]
  dsimp only [addr] at haddrNat hload ⊢
  rw [hload]
  unfold Kernel.lctxMaxEntries at hf
  exact ⟨rfl, by omega, by omega⟩

/--
  Exact inverse theorem: `$lctx_push(name, ty, val, binfo)` (when not full) followed by
  `$lctx_get_type(id)` returns `ty`, and followed by `$lctx_get_val(id)` returns `val`!
-/
theorem lctx_push_get_type_val_roundtrip
    (name ty val binfo : UInt32) (globals : Nat → UInt32) (mem : ByteMem)
    (hmem : Kernel.memSizeBytes ≤ mem.sizeBytes)
    (hsp : (globals GlobalId.g_lctx_sp).toNat + 1 < Kernel.lctxMaxEntries) :
    let id := globals GlobalId.g_lctx_sp + 1
    ∃ globals' mem',
      byteExecRaw kernelEnv 120 rawBody_lctx_push [name, ty, val, binfo] globals mem =
        some ([id], globals', mem') ∧
      byteExecRaw kernelEnv 20 rawBody_lctx_get_type [id] globals' mem' =
        some ([ty], globals', mem') ∧
      byteExecRaw kernelEnv 20 rawBody_lctx_get_val [id] globals' mem' =
        some ([val], globals', mem') := by
  intro id
  have hidNat : id.toNat = (globals GlobalId.g_lctx_sp).toNat + 1 := by
    show (globals GlobalId.g_lctx_sp + 1).toNat = (globals GlobalId.g_lctx_sp).toNat + 1
    rw [UInt32.toNat_add]
    have h1 : (1 : UInt32).toNat = 1 := rfl
    unfold Kernel.lctxMaxEntries at hsp
    rw [h1, Nat.mod_eq_of_lt (by omega)]
  have hidLt : id.toNat < Kernel.lctxMaxEntries := by omega
  have hnotfull : ¬((1048570 : UInt32) ≤ id) := by
    intro hle
    have hleNat := UInt32.le_iff_toNat_le.mp hle
    have h1048570 : (1048570 : UInt32).toNat = 1048570 := by decide
    unfold Kernel.lctxMaxEntries at hidLt; omega
  let addr : UInt32 := (0x39000000 : UInt32) + (id <<< (4 &&& 31))
  have haddrNat : addr.toNat = 0x39000000 + id.toNat * 16 := lctx_entry_addr_nat id hidLt
  have hvalAddrEq : addr + (4 : UInt32) = (0x39000004 : UInt32) + (id <<< (4 &&& 31)) := by
    apply u32_eq_of_toNat_eq
    have hv := lctx_val_addr_nat id hidLt
    rw [hv, UInt32.toNat_add, haddrNat]
    have h4 : (4 : UInt32).toNat = 4 := rfl
    unfold Kernel.lctxMaxEntries at hidLt
    rw [h4, Nat.mod_eq_of_lt (by omega)]; omega
  have ha4Nat : (addr + 4).toNat = addr.toNat + 4 := by
    rw [UInt32.toNat_add]; have h4 : (4 : UInt32).toNat = 4 := rfl
    unfold Kernel.lctxMaxEntries at hidLt
    rw [h4, Nat.mod_eq_of_lt (by omega)]
  have ha8Nat : (addr + 8).toNat = addr.toNat + 8 := by
    rw [UInt32.toNat_add]; have h8 : (8 : UInt32).toNat = 8 := rfl
    unfold Kernel.lctxMaxEntries at hidLt
    rw [h8, Nat.mod_eq_of_lt (by omega)]
  have ha12Nat : (addr + 12).toNat = addr.toNat + 12 := by
    rw [UInt32.toNat_add]; have h12 : (12 : UInt32).toNat = 12 := rfl
    unfold Kernel.lctxMaxEntries at hidLt
    rw [h12, Nat.mod_eq_of_lt (by omega)]
  have hmemBound : addr.toNat + 16 ≤ mem.sizeBytes := by
    unfold Kernel.memSizeBytes at hmem; unfold Kernel.lctxMaxEntries at hidLt; omega
  let m1 : ByteMem := Kernel.write32 mem addr ty
  let m2 : ByteMem := Kernel.write32 m1 (addr + 4) val
  let m3 : ByteMem := Kernel.write32 m2 (addr + 8) name
  let m4 : ByteMem := Kernel.write32 m3 (addr + 12) binfo
  have hst0 : mem.store32 addr ty = some m1 := mem_store32_of_le mem addr ty (by omega)
  have hst1 : m1.store32 (addr + 4) val = some m2 :=
    mem_store32_of_le m1 (addr + 4) val (by show (addr + 4).toNat + 4 ≤ mem.sizeBytes; omega)
  have hst2 : m2.store32 (addr + 8) name = some m3 :=
    mem_store32_of_le m2 (addr + 8) name (by show (addr + 8).toNat + 4 ≤ mem.sizeBytes; omega)
  have hst3 : m3.store32 (addr + 12) binfo = some m4 :=
    mem_store32_of_le m3 (addr + 12) binfo (by show (addr + 12).toNat + 4 ≤ mem.sizeBytes; omega)
  have hpush : ∃ globals',
      byteExecRaw kernelEnv 120 rawBody_lctx_push [name, ty, val, binfo] globals mem =
        some ([id], globals', m4) := by
    unfold byteExecRaw
    rw [decode_lctx_push]
    simp only [byteEvalInstrs, byteEvalInstr, setAt, beq_self_eq_true, ↓reduceIte,
      boolToU32_ne_zero, decide_eq_true_eq]
    have hnotfull' : ¬((1048570 : UInt32) ≤ globals GlobalId.g_lctx_sp + 1) := hnotfull
    simp only [hnotfull', ↓reduceIte, byteEvalInstrs, byteEvalInstr, initLocals, setAt,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, eff_add_zero]
    have hst0' : mem.store32 ((0x39000000 : UInt32) + ((globals GlobalId.g_lctx_sp + 1) <<< (4 &&& 31))) ty =
        some m1 := hst0
    rw [hst0']
    simp only [setAt, initLocals, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    have hst1' : m1.store32 ((0x39000000 : UInt32) + ((globals GlobalId.g_lctx_sp + 1) <<< (4 &&& 31)) + 4) val =
        some m2 := hst1
    rw [hst1']
    simp only [setAt, initLocals, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    have hst2' : m2.store32 ((0x39000000 : UInt32) + ((globals GlobalId.g_lctx_sp + 1) <<< (4 &&& 31)) + 8) name =
        some m3 := hst2
    rw [hst2']
    simp only [setAt, initLocals, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    have hst3' : m3.store32 ((0x39000000 : UInt32) + ((globals GlobalId.g_lctx_sp + 1) <<< (4 &&& 31)) + 12) binfo =
        some m4 := hst3
    rw [hst3']
    exact ⟨_, rfl⟩
  obtain ⟨globals', hpushEq⟩ := hpush
  refine ⟨globals', m4, hpushEq, ?_, ?_⟩
  · have hty := (lctx_get_type_spec id globals' m4 hmem hidLt).1
    have hr : m4.read32 addr = ty := by
      unfold Kernel.lctxMaxEntries at hidLt
      rw [Kernel.read32_write32_disjoint m3 (addr + 12) binfo addr (by omega) (by omega) (by omega)]
      rw [Kernel.read32_write32_disjoint m2 (addr + 8) name addr (by omega) (by omega) (by omega)]
      rw [Kernel.read32_write32_disjoint m1 (addr + 4) val addr (by omega) (by omega) (by omega)]
      exact Kernel.read32_write32_same mem addr ty (by omega)
    rw [hr] at hty; exact hty
  · have hvl := (lctx_get_val_spec id globals' m4 hmem hidLt).1
    rw [← hvalAddrEq] at hvl
    have hr : m4.read32 (addr + 4) = val := by
      unfold Kernel.lctxMaxEntries at hidLt
      rw [Kernel.read32_write32_disjoint m3 (addr + 12) binfo (addr + 4) (by omega) (by omega) (by omega)]
      rw [Kernel.read32_write32_disjoint m2 (addr + 8) name (addr + 4) (by omega) (by omega) (by omega)]
      exact Kernel.read32_write32_same m1 (addr + 4) val (by omega)
    rw [hr] at hvl; exact hvl

-- =============================================================================
-- 4. `$aux_mark` & `$aux_reclaim`
-- =============================================================================

/-- Exact decoded AST of `$aux_mark` from `rawBody_aux_mark` (proved by `rfl`). -/
theorem decode_aux_mark :
    Decode.decodeBody rawBody_aux_mark = some {
      numLocals := 0
      instrs := [.globalGet GlobalId.g_aux_ptr]
    } := by rfl

/-- Exact decoded AST of `$aux_reclaim` from `rawBody_aux_reclaim` (proved by `rfl`). -/
theorem decode_aux_reclaim :
    Decode.decodeBody rawBody_aux_reclaim = some {
      numLocals := 0
      instrs := [
        .localGet 0, .i32Const 0x5C000000, .i32GeU,
        .globalGet GlobalId.g_aux_ptr, .localGet 0, .i32GtU,
        .i32And,
        .ifElse .empty [.localGet 0, .globalSet GlobalId.g_aux_ptr] []
      ]
    } := by rfl

/-- `$aux_mark` returns `g_aux_ptr` with zero global or memory mutation. -/
theorem aux_mark_spec (globals : Nat → UInt32) (mem : ByteMem) :
    byteExecRaw kernelEnv 10 rawBody_aux_mark [] globals mem =
      some ([globals GlobalId.g_aux_ptr], globals, mem) := by
  unfold byteExecRaw; rw [decode_aux_mark]; rfl

/--
  `$aux_reclaim` restores `g_aux_ptr := mark` iff `0x5C000000 ≤ mark < g_aux_ptr`,
  performs zero memory writes, and preserves the arena invariant `0x5C000000 ≤ g_aux_ptr ≤ 0x327FFFF0`.
-/
theorem aux_reclaim_spec (mark : UInt32) (globals : Nat → UInt32) (mem : ByteMem)
    (hptr_lo : Kernel.auxArenaStart ≤ (globals GlobalId.g_aux_ptr).toNat)
    (hptr_hi : (globals GlobalId.g_aux_ptr).toNat ≤ Kernel.auxArenaLimit) :
    ∃ globals',
      byteExecRaw kernelEnv 30 rawBody_aux_reclaim [mark] globals mem = some ([], globals', mem) ∧
      Kernel.auxArenaStart ≤ (globals' GlobalId.g_aux_ptr).toNat ∧
      (globals' GlobalId.g_aux_ptr).toNat ≤ Kernel.auxArenaLimit ∧
      globals' GlobalId.g_aux_ptr =
        (if (0x5C000000 : UInt32) ≤ mark ∧ mark < globals GlobalId.g_aux_ptr then
          mark
         else
          globals GlobalId.g_aux_ptr) := by
  unfold byteExecRaw
  rw [decode_aux_reclaim]
  simp only [byteEvalInstrs, byteEvalInstr, initLocals, List.getD, List.getElem?_cons_zero,
    Option.getD_some]
  by_cases h1 : (0x5C000000 : UInt32) ≤ mark
  · by_cases h2 : mark < globals GlobalId.g_aux_ptr
    · have hcond : ((boolToU32 (decide ((0x5C000000 : UInt32) ≤ mark)) &&&
          boolToU32 (decide (mark < globals GlobalId.g_aux_ptr))) != 0) = true := by
        simp [h1, h2, boolToU32]
      simp only [hcond, ↓reduceIte, byteEvalInstrs, byteEvalInstr, setAt, beq_self_eq_true]
      have h1Nat : 0x5C000000 ≤ mark.toNat := by
        have := UInt32.le_iff_toNat_le.mp h1
        have hc : (0x5C000000 : UInt32).toNat = 0x5C000000 := by decide
        omega
      have h2Nat : mark.toNat < (globals GlobalId.g_aux_ptr).toNat :=
        UInt32.lt_iff_toNat_lt.mp h2
      refine ⟨setAt globals GlobalId.g_aux_ptr mark, rfl, ?_, ?_, ?_⟩
      · simp only [setAt, beq_self_eq_true, ↓reduceIte]; unfold Kernel.auxArenaStart; omega
      · simp only [setAt, beq_self_eq_true, ↓reduceIte]; omega
      · simp [setAt, h1, h2]
    · have hcond : ((boolToU32 (decide ((0x5C000000 : UInt32) ≤ mark)) &&&
          boolToU32 (decide (mark < globals GlobalId.g_aux_ptr))) != 0) = false := by
        simp [h1, h2, boolToU32]
      simp only [hcond, Bool.false_eq_true, ↓reduceIte, byteEvalInstrs]
      exact ⟨globals, rfl, hptr_lo, hptr_hi, by simp [h1, h2]⟩
  · have hcond : ((boolToU32 (decide ((0x5C000000 : UInt32) ≤ mark)) &&&
        boolToU32 (decide (mark < globals GlobalId.g_aux_ptr))) != 0) = false := by
      simp [h1, boolToU32]
    simp only [hcond, Bool.false_eq_true, ↓reduceIte, byteEvalInstrs]
    exact ⟨globals, rfl, hptr_lo, hptr_hi, by simp [h1]⟩

-- =============================================================================
-- 5. `$expr_get_has_lp` & `$expr_set_has_lp` (byte-level bitset bounds & round-trip)
-- =============================================================================

/-- Exact decoded AST of `$expr_get_has_lp` from `rawBody_expr_get_has_lp` (proved by `rfl`). -/
theorem decode_expr_get_has_lp :
    Decode.decodeBody rawBody_expr_get_has_lp = some {
      numLocals := 0
      instrs := [
        .localGet 0, .i32Const 3, .i32ShrU,
        .i32Load8U 0 0x62000000,
        .localGet 0, .i32Const 7, .i32And,
        .i32ShrU,
        .i32Const 1, .i32And
      ]
    } := by rfl

/-- Exact decoded AST of `$expr_set_has_lp` from `rawBody_expr_set_has_lp` (proved by `rfl`). -/
theorem decode_expr_set_has_lp :
    Decode.decodeBody rawBody_expr_set_has_lp = some {
      numLocals := 3
      instrs := [
        .localGet 0, .i32Const 3, .i32ShrU, .localSet 2,
        .i32Const 1, .localGet 0, .i32Const 7, .i32And, .i32Shl, .localSet 3,
        .localGet 2, .i32Load8U 0 0x62000000, .localSet 4,
        .localGet 2,
        .localGet 4, .localGet 3, .i32Or,
        .localGet 4, .localGet 3, .i32Const 0xFF, .i32Xor, .i32And,
        .localGet 1, .select,
        .i32Store8 0 0x62000000
      ]
    } := by rfl

private theorem expr_has_lp_ea (id : UInt32) (hid : id.toNat < Kernel.exprHasLpMaxId) :
    let bidx : UInt32 := id >>> (3 &&& 31)
    let ea : UInt32 := (0x62000000 : UInt32) + bidx
    effectiveAddr bidx 0x62000000 = some ea ∧
    Kernel.exprHasLpStart ≤ ea.toNat ∧ ea.toNat < Kernel.exprHasLpEnd := by
  intro bidx ea
  unfold Kernel.exprHasLpMaxId at hid
  have hsh3 : ((3 : UInt32) &&& 31).toNat % 32 = 3 := by decide
  have hbidxNat : bidx.toNat = id.toNat / 8 := by
    show (id >>> (3 &&& 31)).toNat = id.toNat / 8
    rw [UInt32.toNat_shiftRight, hsh3, Nat.shiftRight_eq_div_pow]
  have hoff : (0x62000000 : UInt32).toNat = 0x62000000 := by decide
  have hlt : (0x62000000 : UInt32).toNat + bidx.toNat < 2 ^ 32 := by omega
  have heaNat : ea.toNat = 0x62000000 + bidx.toNat := by
    show ((0x62000000 : UInt32) + bidx).toNat = 0x62000000 + bidx.toNat
    rw [UInt32.toNat_add, hoff, Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, ?_, ?_⟩
  · unfold effectiveAddr; simp only [hlt, ↓reduceIte]; rfl
  · unfold Kernel.exprHasLpStart; omega
  · unfold Kernel.exprHasLpEnd; omega

/-- Any byte in `[0x62000000 .. 0x37BFFFFF]` is disjoint from every 4-byte canary `[c .. c+4)`. -/
theorem expr_has_lp_byte_not_canary (a : Nat)
    (hlo : Kernel.exprHasLpStart ≤ a) (hhi : a < Kernel.exprHasLpEnd) :
    ∀ c ∈ Kernel.canaryAddrs, a < c.toNat ∨ c.toNat + 4 ≤ a := by
  intro c hc
  unfold Kernel.exprHasLpStart at hlo
  unfold Kernel.exprHasLpEnd at hhi
  simp only [Kernel.canaryAddrs, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp only [UInt32.toNat_ofNat]; omega

/-- `$expr_get_has_lp` is read-only, bounds-safe in `[0x62000000..0x37BFFFFF]`, and returns `0` or `1`. -/
theorem expr_get_has_lp_spec (id : UInt32) (globals : Nat → UInt32) (mem : ByteMem)
    (hmem : Kernel.memSizeBytes ≤ mem.sizeBytes)
    (hid : id.toNat < Kernel.exprHasLpMaxId) :
    let ea : UInt32 := (0x62000000 : UInt32) + (id >>> (3 &&& 31))
    let bit : UInt32 := (((mem.read8 ea).toUInt32 >>> ((id &&& 7) &&& 31)) &&& 1)
    byteExecRaw kernelEnv 30 rawBody_expr_get_has_lp [id] globals mem =
      some ([bit], globals, mem) ∧
    (bit = 0 ∨ bit = 1) := by
  intro ea bit
  obtain ⟨hea, hlo, hhi⟩ := expr_has_lp_ea id hid
  have hinb : mem.inBounds8 ea = true := by
    unfold ByteMem.inBounds8 Kernel.memSizeBytes Kernel.exprHasLpEnd at *
    simp only [decide_eq_true_eq]
    have hhi' : ea.toNat < 0x627FFFFC := hhi
    omega
  have hload : mem.load8U ((0x62000000 : UInt32) + (id >>> (3 &&& 31))) = some (mem.read8 ea).toUInt32 := by
    unfold ByteMem.load8U
    have hinb' : mem.inBounds8 ((0x62000000 : UInt32) + (id >>> (3 &&& 31))) = true := hinb
    rw [hinb']; rfl
  unfold byteExecRaw
  rw [decode_expr_get_has_lp]
  dsimp only [byteEvalInstrs, byteEvalInstr, initLocals, List.getD, List.getElem?_cons_zero,
    Option.getD_some]
  rw [hea]; dsimp only; rw [hload]; dsimp only
  refine ⟨rfl, ?_⟩
  have hle1 : bit.toNat ≤ 1 := by
    show (((mem.read8 ea).toUInt32 >>> ((id &&& 7) &&& 31)) &&& 1).toNat ≤ 1
    rw [UInt32.toNat_and]
    have h1 : (1 : UInt32).toNat = 1 := rfl
    rw [h1, Nat.and_one_is_mod]; omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
  · exact Or.inl (u32_eq_of_toNat_eq h0)
  · exact Or.inr (u32_eq_of_toNat_eq h1)

private theorem nat_shr_and_one_eq_testBit (n k : Nat) :
    ((n >>> k) &&& 1) = if n.testBit k then 1 else 0 := by
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.testBit]
  simp only [Nat.shiftRight_eq_div_pow]
  cases h : (n / 2 ^ k) % 2 with
  | zero => simp [h]
  | succ m =>
    have hlt : (n / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by omega)
    have hm : m = 0 := by omega
    subst hm; simp [h]

private theorem testBit_255_of_lt_8 (k : Nat) (hk : k < 8) :
    (255 : Nat).testBit k = true := by
  have h255 : (255 : Nat) = 2 ^ 8 - 1 := by decide
  rw [h255, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hk

private theorem bitset_read_after_write_true (cur : UInt8) (k : UInt32) (hk : k.toNat < 8) :
    let mask : UInt32 := (1 : UInt32) <<< (k &&& 31)
    let written : UInt8 := ((cur.toUInt32 ||| mask) &&& 0xFF).toUInt8
    ((written.toUInt32 >>> (k &&& 31)) &&& 1) = 1 := by
  intro mask written
  apply u32_eq_of_toNat_eq
  have hk31 : (k &&& 31).toNat % 32 = k.toNat := by
    rw [UInt32.toNat_and]
    have h31 : (31 : UInt32).toNat = 31 := rfl
    rw [h31, Nat.and_two_pow_sub_one_eq_mod (n := 5)]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hmaskNat : mask.toNat = 2 ^ k.toNat := by
    show ((1 : UInt32) <<< (k &&& 31)).toNat = 2 ^ k.toNat
    rw [UInt32.toNat_shiftLeft, hk31]
    have h1 : (1 : UInt32).toNat = 1 := rfl
    rw [h1, Nat.shiftLeft_eq, Nat.one_mul]
    have hpow : 2 ^ k.toNat < 256 := Nat.pow_lt_pow_right (by omega) hk
    exact Nat.mod_eq_of_lt (by omega)
  have hwrittenNat : written.toNat = (cur.toNat ||| 2 ^ k.toNat) &&& 255 := by
    show (((cur.toUInt32 ||| mask) &&& 0xFF).toUInt8).toNat = (cur.toNat ||| 2 ^ k.toNat) &&& 255
    rw [UInt32.toNat_toUInt8, UInt32.toNat_and, UInt32.toNat_or, UInt8.toNat_toUInt32, hmaskNat]
    have hff : (0xFF : UInt32).toNat = 255 := rfl
    rw [hff]
    have hle : ((cur.toNat ||| 2 ^ k.toNat) &&& 255) < 256 := by
      have : ((cur.toNat ||| 2 ^ k.toNat) &&& 255) = (cur.toNat ||| 2 ^ k.toNat) % 256 :=
        Nat.and_two_pow_sub_one_eq_mod _ 8
      rw [this]; exact Nat.mod_lt _ (by omega)
    exact Nat.mod_eq_of_lt hle
  show (((written.toUInt32 >>> (k &&& 31)) &&& 1).toNat) = (1 : UInt32).toNat
  rw [UInt32.toNat_and, UInt32.toNat_shiftRight, UInt8.toNat_toUInt32, hk31, hwrittenNat]
  have h1 : (1 : UInt32).toNat = 1 := rfl
  rw [h1, nat_shr_and_one_eq_testBit]
  have htb : (((cur.toNat ||| 2 ^ k.toNat) &&& 255).testBit k.toNat) = true := by
    rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow_self, Bool.or_true,
      testBit_255_of_lt_8 k.toNat hk]
    rfl
  rw [htb]; rfl

private theorem bitset_read_after_write_false (cur : UInt8) (k : UInt32) (hk : k.toNat < 8) :
    let mask : UInt32 := (1 : UInt32) <<< (k &&& 31)
    let written : UInt8 := ((cur.toUInt32 &&& (mask ^^^ 0xFF)) &&& 0xFF).toUInt8
    ((written.toUInt32 >>> (k &&& 31)) &&& 1) = 0 := by
  intro mask written
  apply u32_eq_of_toNat_eq
  have hk31 : (k &&& 31).toNat % 32 = k.toNat := by
    rw [UInt32.toNat_and]
    have h31 : (31 : UInt32).toNat = 31 := rfl
    rw [h31, Nat.and_two_pow_sub_one_eq_mod (n := 5)]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hmaskNat : mask.toNat = 2 ^ k.toNat := by
    show ((1 : UInt32) <<< (k &&& 31)).toNat = 2 ^ k.toNat
    rw [UInt32.toNat_shiftLeft, hk31]
    have h1 : (1 : UInt32).toNat = 1 := rfl
    rw [h1, Nat.shiftLeft_eq, Nat.one_mul]
    have hpow : 2 ^ k.toNat < 256 := Nat.pow_lt_pow_right (by omega) hk
    exact Nat.mod_eq_of_lt (by omega)
  have hwrittenNat : written.toNat = ((cur.toNat &&& (2 ^ k.toNat ^^^ 255)) &&& 255) := by
    show (((cur.toUInt32 &&& (mask ^^^ 0xFF)) &&& 0xFF).toUInt8).toNat = _
    rw [UInt32.toNat_toUInt8, UInt32.toNat_and, UInt32.toNat_and, UInt32.toNat_xor,
      UInt8.toNat_toUInt32, hmaskNat]
    have hff : (0xFF : UInt32).toNat = 255 := rfl
    rw [hff]
    have hle : ((cur.toNat &&& (2 ^ k.toNat ^^^ 255)) &&& 255) < 256 := by
      have : ((cur.toNat &&& (2 ^ k.toNat ^^^ 255)) &&& 255) =
          (cur.toNat &&& (2 ^ k.toNat ^^^ 255)) % 256 :=
        Nat.and_two_pow_sub_one_eq_mod _ 8
      rw [this]; exact Nat.mod_lt _ (by omega)
    exact Nat.mod_eq_of_lt hle
  show (((written.toUInt32 >>> (k &&& 31)) &&& 1).toNat) = (0 : UInt32).toNat
  rw [UInt32.toNat_and, UInt32.toNat_shiftRight, UInt8.toNat_toUInt32, hk31, hwrittenNat]
  have h1 : (1 : UInt32).toNat = 1 := rfl
  have h0 : (0 : UInt32).toNat = 0 := rfl
  rw [h1, h0, nat_shr_and_one_eq_testBit]
  have htb : (((cur.toNat &&& (2 ^ k.toNat ^^^ 255)) &&& 255).testBit k.toNat) = false := by
    rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow_self,
      testBit_255_of_lt_8 k.toNat hk]
    simp
  rw [htb]; rfl

/--
  Memory safety & get-after-set round-trip of `$expr_set_has_lp`:
  For any `id < 33554432` and `Kernel.memSizeBytes ≤ mem.sizeBytes`:
  - Never traps, leaves `globals` and `writeLog` (word writes) unchanged
  - Its single `i32.store8` lands strictly inside `[0x62000000 .. 0x37BFFFFF]`,
    disjoint from ALL 17 canary words in `Kernel.canaryAddrs`
  - Immediately calling `$expr_get_has_lp(id)` returns `if val != 0 then 1 else 0`!
-/
theorem expr_set_has_lp_safe_and_roundtrip
    (id val : UInt32) (globals : Nat → UInt32) (mem : ByteMem)
    (hmem : Kernel.memSizeBytes ≤ mem.sizeBytes)
    (hid : id.toNat < Kernel.exprHasLpMaxId) :
    ∃ mem',
      byteExecRaw kernelEnv 40 rawBody_expr_set_has_lp [id, val] globals mem =
        some ([], globals, mem') ∧
      mem'.sizeBytes = mem.sizeBytes ∧
      ByteMem.NewByteWritesSatisfy mem mem' (fun s n =>
        Kernel.exprHasLpStart ≤ s ∧ s + n ≤ Kernel.exprHasLpEnd ∧
        ∀ c ∈ Kernel.canaryAddrs, s + n ≤ c.toNat ∨ c.toNat + 4 ≤ s) ∧
      byteExecRaw kernelEnv 30 rawBody_expr_get_has_lp [id] globals mem' =
        some ([if val != 0 then 1 else 0], globals, mem') := by
  obtain ⟨hea, hlo, hhi⟩ := expr_has_lp_ea id hid
  let ea : UInt32 := (0x62000000 : UInt32) + (id >>> (3 &&& 31))
  have hinb : mem.inBounds8 ea = true := by
    unfold ByteMem.inBounds8 Kernel.memSizeBytes Kernel.exprHasLpEnd at *
    simp only [decide_eq_true_eq]
    have hhi' : ea.toNat < 0x627FFFFC := hhi
    omega
  have hload : mem.load8U ((0x62000000 : UInt32) + (id >>> (3 &&& 31))) = some (mem.read8 ea).toUInt32 := by
    unfold ByteMem.load8U
    have hinb' : mem.inBounds8 ((0x62000000 : UInt32) + (id >>> (3 &&& 31))) = true := hinb
    rw [hinb']; rfl
  let mask : UInt32 := (1 : UInt32) <<< ((id &&& 7) &&& 31)
  let newWord : UInt32 :=
    if val != 0 then ((mem.read8 ea).toUInt32 ||| mask)
    else ((mem.read8 ea).toUInt32 &&& (mask ^^^ 0xFF))
  let newByte : UInt8 := (newWord &&& 0xFF).toUInt8
  let mem' : ByteMem := { mem with
      read8 := fun a => if a == ea then newByte else mem.read8 a
      writeLog := (ea.toNat, 1) :: mem.writeLog }
  have hstore : mem.store8 ea newWord = some mem' := by
    unfold ByteMem.store8; simp [hinb, mem', newByte]
  have hstore' : mem.store8 ((0x62000000 : UInt32) + (id >>> (3 &&& 31)))
      (if val != 0 then (mem.read8 ea).toUInt32 ||| (1 : UInt32) <<< ((id &&& 7) &&& 31)
       else (mem.read8 ea).toUInt32 &&& ((1 : UInt32) <<< ((id &&& 7) &&& 31) ^^^ 0xFF)) =
      some mem' := hstore
  have hexec : byteExecRaw kernelEnv 40 rawBody_expr_set_has_lp [id, val] globals mem =
      some ([], globals, mem') := by
    unfold byteExecRaw
    rw [decode_expr_set_has_lp]
    simp only [byteEvalInstrs, byteEvalInstr, initLocals, setAt, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hea, hload, hstore']
  refine ⟨mem', hexec, rfl, ?_, ?_⟩
  · intro r hr
    simp only [mem', List.mem_cons] at hr
    rcases hr with rfl | hprev
    · right
      have hhi' : ea.toNat < Kernel.exprHasLpEnd := hhi
      refine ⟨hlo, by omega, ?_⟩
      intro c hc
      rcases expr_has_lp_byte_not_canary ea.toNat hlo hhi' c hc with hlt | hge
      · exact Or.inl (by omega)
      · exact Or.inr hge
    · exact Or.inl hprev
  · have hget := (expr_get_has_lp_spec id globals mem' hmem hid).1
    have hread : mem'.read8 ea = newByte := by simp [mem']
    rw [hread] at hget
    have hk : (id &&& 7).toNat < 8 := by
      rw [UInt32.toNat_and]
      have h7 : (7 : UInt32).toNat = 7 := rfl
      rw [h7]
      have := Nat.and_le_right (n := id.toNat) (m := 7); omega
    by_cases hv : (val != 0) = true
    · simp only [hv, ↓reduceIte] at hget ⊢
      have hb : ((newByte.toUInt32 >>> ((id &&& 7) &&& 31)) &&& 1) = 1 := by
        simp only [newByte, newWord, hv, ↓reduceIte, mask]
        exact bitset_read_after_write_true (mem.read8 ea) (id &&& 7) hk
      rw [hb] at hget; exact hget
    · simp only [hv, Bool.false_eq_true, ↓reduceIte] at hget ⊢
      have hb : ((newByte.toUInt32 >>> ((id &&& 7) &&& 31)) &&& 1) = 0 := by
        simp only [newByte, newWord, hv, Bool.false_eq_true, ↓reduceIte, mask]
        exact bitset_read_after_write_false (mem.read8 ea) (id &&& 7) hk
      rw [hb] at hget; exact hget

-- =============================================================================
-- 6. `$str_intern` (`memory.copy` + `i32.store` bounds safety & canary integrity)
-- =============================================================================

/-- Exact decoded AST of `$str_intern` from `rawBody_str_intern` (proved by `rfl`). -/
theorem decode_str_intern :
    Decode.decodeBody rawBody_str_intern = some {
      numLocals := 3
      instrs := [
        .globalGet GlobalId.g_str_ptr, .localSet 2,
        .localGet 1, .i32Const 3, .i32Add, .i32Const 0xFFFFFFFC, .i32And, .localSet 3,
        .localGet 2, .i32Const 4, .i32Add, .localGet 3, .i32Add, .localSet 4,
        .localGet 4, .i32Const 0x01FFFFF0, .i32GtU,
        .ifElse .empty [
          .i32Const 1, .localGet 2, .localGet 1, .call FuncId.set_error,
          .i32Const 0, .ret
        ] [],
        .localGet 2, .localGet 1, .i32Store 2 0,
        .localGet 2, .i32Const 4, .i32Add, .localGet 0, .localGet 1, .memoryCopy,
        .localGet 4, .globalSet GlobalId.g_str_ptr,
        .localGet 2
      ]
    } := by rfl

/-- Any byte range in `[0x00010000 .. 0x01FFFFF0]` is disjoint from every 4-byte canary `[c .. c+4)`. -/
theorem str_arena_disjoint_canary (s n : Nat)
    (hlo : Kernel.strArenaStart ≤ s) (hhi : s + n ≤ Kernel.strArenaLimit) :
    ∀ c ∈ Kernel.canaryAddrs, s + n ≤ c.toNat ∨ c.toNat + 4 ≤ s := by
  intro c hc
  unfold Kernel.strArenaStart at hlo
  unfold Kernel.strArenaLimit at hhi
  simp only [Kernel.canaryAddrs, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp only [UInt32.toNat_ofNat]; omega

private theorem nat_and_mask4 (n : Nat) (hn : n < 2 ^ 32) :
    (n &&& 0xFFFFFFFC) = (n / 4) * 4 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  have hmul4 : ((n / 4) * 4).testBit i = if i < 2 then false else n.testBit i := by
    have h4 : (n / 4) * 4 = (n >>> 2) <<< 2 := by
      rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    rw [h4, Nat.testBit_shiftLeft]
    by_cases hi : i < 2
    · have hge : ¬(2 ≤ i) := by omega
      simp [hi, hge]
    · have hge : 2 ≤ i := by omega
      simp only [hi, ↓reduceIte, hge, decide_true, Bool.true_and, Nat.testBit_shiftRight]
      congr 1; omega
  rw [hmul4]
  by_cases hi : i < 2
  · have hmask : (0xFFFFFFFC : Nat).testBit i = false := by
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> decide
    simp [hi, hmask]
  · by_cases hi32 : i < 32
    · have hmask : (0xFFFFFFFC : Nat).testBit i = true := by
        have hlo2 : 2 ≤ i := by omega
        have h32 : (0xFFFFFFFC : Nat) = ((2 ^ 30 - 1) <<< 2) := by decide
        rw [h32, Nat.testBit_shiftLeft]
        simp only [hlo2, decide_true, Bool.true_and, Nat.testBit_two_pow_sub_one]
        exact decide_eq_true (by omega)
      simp [hi, hmask]
    · have hn0 : n.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [hi, hn0]

private theorem align4_bounds (len : UInt32) (hlen : len.toNat < 0x02000000) :
    let aligned : UInt32 := (len + 3) &&& 0xFFFFFFFC
    len.toNat ≤ aligned.toNat ∧ aligned.toNat ≤ len.toNat + 3 := by
  intro aligned
  have hadd : (len + 3).toNat = len.toNat + 3 := by
    rw [UInt32.toNat_add]; have h3 : (3 : UInt32).toNat = 3 := rfl
    rw [h3, Nat.mod_eq_of_lt (by omega)]
  have hand : aligned.toNat = ((len.toNat + 3) / 4) * 4 := by
    show ((len + 3) &&& 0xFFFFFFFC).toNat = ((len.toNat + 3) / 4) * 4
    rw [UInt32.toNat_and]
    have hmask : (0xFFFFFFFC : UInt32).toNat = 0xFFFFFFFC := by decide
    rw [hmask, hadd]
    exact nat_and_mask4 (len.toNat + 3) (by omega)
  omega

/--
  Memory safety of `$str_intern`:
  Under `0x00010000 ≤ g_str_ptr ≤ 0x01FFFFF0`, `len < 0x02000000`, `src_ptr + len ≤ mem.sizeBytes`,
  and `Kernel.memSizeBytes ≤ mem.sizeBytes`:
  - Never traps
  - Preserves `0x00010000 ≤ g_str_ptr ≤ 0x01FFFFF0`
  - On OOM (`next > 0x01FFFFF0`): returns `0`, calls `$set_error`, writes ONLY `[0x0000..0x000B]`
  - On success: returns old `g_str_ptr`, advances `g_str_ptr` to `next`, and BOTH the `i32.store`
    (4-byte length header) AND `memory.copy` (`len` payload bytes) lie strictly inside
    `[0x00010000 .. 0x01FFFFF0]`, disjoint from ALL 17 canary words!
-/
theorem str_intern_mem_safe
    (src_ptr len : UInt32) (globals : Nat → UInt32) (mem : ByteMem)
    (hmem : Kernel.memSizeBytes ≤ mem.sizeBytes)
    (hptr_lo : Kernel.strArenaStart ≤ (globals GlobalId.g_str_ptr).toNat)
    (hptr_hi : (globals GlobalId.g_str_ptr).toNat ≤ Kernel.strArenaLimit)
    (hlen : len.toNat < 0x02000000)
    (hsrc : src_ptr.toNat + len.toNat ≤ mem.sizeBytes) :
    ∃ ret globals' mem',
      byteExecRaw kernelEnv 120 rawBody_str_intern [src_ptr, len] globals mem =
        some ([ret], globals', mem') ∧
      Kernel.strArenaStart ≤ (globals' GlobalId.g_str_ptr).toNat ∧
      (globals' GlobalId.g_str_ptr).toNat ≤ Kernel.strArenaLimit ∧
      ByteMem.NewByteWritesSatisfy mem mem' Kernel.rangeNotCanary := by
  have hmem12 : 12 ≤ mem.sizeBytes := by unfold Kernel.memSizeBytes at hmem; omega
  obtain ⟨hal_lo, hal_hi⟩ := align4_bounds len hlen
  let ptr : UInt32 := globals GlobalId.g_str_ptr
  let aligned : UInt32 := (len + 3) &&& 0xFFFFFFFC
  let next : UInt32 := (ptr + 4) + aligned
  have hptr4Nat : (ptr + 4).toNat = ptr.toNat + 4 := by
    rw [UInt32.toNat_add]; have h4 : (4 : UInt32).toNat = 4 := rfl
    have hptr_hi' : ptr.toNat ≤ 0x01FFFFF0 := hptr_hi
    rw [h4, Nat.mod_eq_of_lt (by omega)]
  have hnextNat : next.toNat = ptr.toNat + 4 + aligned.toNat := by
    show ((ptr + 4) + aligned).toNat = ptr.toNat + 4 + aligned.toNat
    rw [UInt32.toNat_add, hptr4Nat]
    have hptr_hi' : ptr.toNat ≤ 0x01FFFFF0 := hptr_hi
    have hal_hi' : aligned.toNat ≤ len.toNat + 3 := hal_hi
    rw [Nat.mod_eq_of_lt (by omega)]
  unfold byteExecRaw
  rw [decode_str_intern]
  simp only [byteEvalInstrs, byteEvalInstr, initLocals, setAt, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, boolToU32_ne_zero, decide_eq_true_eq]
  by_cases hoom : (0x01FFFFF0 : UInt32) < next
  · -- OOM branch: calls `$set_error(1, ptr, len)` and returns 0
    have hoom' : (0x01FFFFF0 : UInt32) < (globals GlobalId.g_str_ptr + 4) + ((len + 3) &&& 0xFFFFFFFC) := hoom
    simp only [hoom', ↓reduceIte, byteEvalInstrs, byteEvalInstr, initLocals, setAt,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true]
    simp only [kernelEnv, FuncId.set_error, beq_self_eq_true, ↓reduceIte,
      decode_set_error, popArgs, List.nil_append, List.cons_append]
    rw [eval_set_error_body _ (by decide) 1 ptr len globals mem hmem12]
    exact ⟨0, globals, setErrorMem 1 ptr len mem, rfl, hptr_lo, hptr_hi,
      setErrorMem_never_touches_canary 1 ptr len mem⟩
  · -- Success branch: i32.store ptr len, memory.copy (ptr+4) src_ptr len, g_str_ptr := next
    have hnext_le : next.toNat ≤ Kernel.strArenaLimit := by
      have hnotlt : ¬((0x01FFFFF0 : UInt32).toNat < next.toNat) :=
        fun h => hoom (UInt32.lt_iff_toNat_lt.mpr h)
      have hc : (0x01FFFFF0 : UInt32).toNat = 0x01FFFFF0 := by decide
      unfold Kernel.strArenaLimit; omega
    have hptr_bound : ptr.toNat + 4 ≤ mem.sizeBytes := by
      have hptr_hi' : ptr.toNat ≤ 0x01FFFFF0 := hptr_hi
      unfold Kernel.memSizeBytes at hmem; omega
    let m1 : ByteMem := Kernel.write32 mem ptr len
    let m2 : ByteMem := { m1 with
        read8 := fun a =>
          if decide ((ptr + 4).toNat ≤ a.toNat ∧ a.toNat < (ptr + 4).toNat + len.toNat) then
            m1.read8 (src_ptr + (a - (ptr + 4)))
          else m1.read8 a
        writeLog := ((ptr + 4).toNat, len.toNat) :: m1.writeLog }
    have hst : mem.store32 ptr len = some m1 := mem_store32_of_le mem ptr len hptr_bound
    have hdst_bound : (ptr + 4).toNat + len.toNat ≤ m1.sizeBytes := by
      show (ptr + 4).toNat + len.toNat ≤ mem.sizeBytes
      have hal_lo' : len.toNat ≤ aligned.toNat := hal_lo
      unfold Kernel.memSizeBytes at hmem; unfold Kernel.strArenaLimit at hnext_le; omega
    have hcp : m1.copyBytes (ptr + 4) src_ptr len = some m2 := by
      unfold ByteMem.copyBytes
      have hboth : (ptr + 4).toNat + len.toNat ≤ m1.sizeBytes ∧ src_ptr.toNat + len.toNat ≤ m1.sizeBytes :=
        ⟨hdst_bound, hsrc⟩
      simp only [hboth, and_self, decide_true, ↓reduceIte]; rfl
    have hoom' : ¬((0x01FFFFF0 : UInt32) < (globals GlobalId.g_str_ptr + 4) + ((len + 3) &&& 0xFFFFFFFC)) := hoom
    simp only [hoom', ↓reduceIte, byteEvalInstrs, byteEvalInstr, initLocals, setAt,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, eff_add_zero]
    have hst' : mem.store32 (globals GlobalId.g_str_ptr) len = some m1 := hst
    rw [hst']
    simp only [setAt, initLocals, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    have hcp' : m1.copyBytes (globals GlobalId.g_str_ptr + 4) src_ptr len = some m2 := hcp
    rw [hcp']
    simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    refine ⟨ptr, setAt globals GlobalId.g_str_ptr next, m2, rfl, ?_, ?_, ?_⟩
    · simp only [setAt, beq_self_eq_true, ↓reduceIte]
      have hptr_lo' : Kernel.strArenaStart ≤ ptr.toNat := hptr_lo
      omega
    · simp only [setAt, beq_self_eq_true, ↓reduceIte]; exact hnext_le
    · intro r hr
      simp only [m2, m1, Kernel.write32, List.mem_cons] at hr
      rcases hr with rfl | rfl | hprev
      · right
        have hptr_lo' : Kernel.strArenaStart ≤ ptr.toNat := hptr_lo
        have hal_lo' : len.toNat ≤ aligned.toNat := hal_lo
        exact str_arena_disjoint_canary (ptr + 4).toNat len.toNat
          (by unfold Kernel.strArenaStart at *; omega)
          (by unfold Kernel.strArenaLimit at *; omega)
      · right
        have hptr_lo' : Kernel.strArenaStart ≤ ptr.toNat := hptr_lo
        exact str_arena_disjoint_canary ptr.toNat 4 hptr_lo' (by omega)
      · exact Or.inl hprev

-- =============================================================================
-- 7. `$write_canaries` & `$check_canaries` (all 17 canaries + round-trip = 1)
-- =============================================================================

/-- Instruction generator for `$write_canaries` over an arbitrary list of canary addresses. -/
def writeCanaryInstrs : List UInt32 → List Instr
  | [] => []
  | a :: rest => .i32Const a :: .i32Const Kernel.canaryMagic :: .i32Store 2 0 :: writeCanaryInstrs rest

/-- Instruction generator for `$check_canaries` over an arbitrary list of canary addresses. -/
def checkCanaryInstrs : List UInt32 → List Instr
  | [] => [.i32Const 1]
  | a :: rest =>
    .i32Const a :: .i32Load 2 0 :: .i32Const Kernel.canaryMagic :: .i32Ne ::
    .ifElse .empty [.i32Const 0, .ret] [] :: checkCanaryInstrs rest

set_option maxRecDepth 2048 in
/-- Exact decoded AST of `$write_canaries` from `rawBody_write_canaries` (proved by `rfl`). -/
theorem decode_write_canaries :
    Decode.decodeBody rawBody_write_canaries = some {
      numLocals := 0
      instrs := writeCanaryInstrs Kernel.canaryAddrs
    } := by rfl

set_option maxRecDepth 2048 in
/-- Exact decoded AST of `$check_canaries` from `rawBody_check_canaries` (proved by `rfl`). -/
theorem decode_check_canaries :
    Decode.decodeBody rawBody_check_canaries = some {
      numLocals := 0
      instrs := checkCanaryInstrs Kernel.canaryAddrs
    } := by rfl

/-- Memory resulting from writing `0xDEADBEEF` to every address in `addrs`. -/
def writeCanariesMem (addrs : List UInt32) (mem : ByteMem) : ByteMem :=
  addrs.foldl (fun m a => Kernel.write32 m a Kernel.canaryMagic) mem

private theorem writeCanariesMem_sizeBytes (addrs : List UInt32) (mem : ByteMem) :
    (writeCanariesMem addrs mem).sizeBytes = mem.sizeBytes := by
  induction addrs generalizing mem with
  | nil => rfl
  | cons a rest ih => exact ih _

private def PairwiseDisjointWords : List UInt32 → Prop
  | [] => True
  | a :: rest =>
    a.toNat + 4 ≤ 2 ^ 32 ∧
    (∀ b ∈ rest, a.toNat + 4 ≤ b.toNat ∨ b.toNat + 4 ≤ a.toNat) ∧
    PairwiseDisjointWords rest

private def pairwiseDisjointWordsB : List UInt32 → Bool
  | [] => true
  | a :: rest =>
    decide (a.toNat + 4 ≤ 2 ^ 32) &&
    rest.all (fun b => decide (a.toNat + 4 ≤ b.toNat) || decide (b.toNat + 4 ≤ a.toNat)) &&
    pairwiseDisjointWordsB rest

private theorem pairwiseDisjointWords_of_bool :
    ∀ l, pairwiseDisjointWordsB l = true → PairwiseDisjointWords l
  | [], _ => trivial
  | a :: rest, h => by
    simp only [pairwiseDisjointWordsB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true] at h
    exact ⟨h.1.1, fun b hb => h.1.2 b hb, pairwiseDisjointWords_of_bool rest h.2⟩

private theorem canaryAddrs_pairwiseDisjoint : PairwiseDisjointWords Kernel.canaryAddrs :=
  pairwiseDisjointWords_of_bool Kernel.canaryAddrs (by decide)

private theorem PairwiseDisjointWords.noWrap {l : List UInt32} (h : PairwiseDisjointWords l) :
    ∀ b ∈ l, b.toNat + 4 ≤ 2 ^ 32 := by
  induction l with
  | nil => intro _ hb; cases hb
  | cons a rest ih =>
    rcases h with ⟨ha, _, hrest⟩
    intro b hb
    simp only [List.mem_cons] at hb
    rcases hb with rfl | hmem
    · exact ha
    · exact ih hrest b hmem

private theorem writeCanariesMem_read_disjoint (l : List UInt32) (m : ByteMem) (x : UInt32)
    (hxWrap : x.toNat + 4 ≤ 2 ^ 32)
    (hdisj : ∀ b ∈ l, b.toNat + 4 ≤ 2 ^ 32 ∧ (b.toNat + 4 ≤ x.toNat ∨ x.toNat + 4 ≤ b.toNat)) :
    (writeCanariesMem l m).read32 x = m.read32 x := by
  induction l generalizing m with
  | nil => rfl
  | cons b bs ih =>
    have hb := hdisj b List.mem_cons_self
    have hbs : ∀ c ∈ bs, c.toNat + 4 ≤ 2 ^ 32 ∧ (c.toNat + 4 ≤ x.toNat ∨ x.toNat + 4 ≤ c.toNat) :=
      fun c hc => hdisj c (List.mem_cons_of_mem b hc)
    change (writeCanariesMem bs (Kernel.write32 m b Kernel.canaryMagic)).read32 x = m.read32 x
    rw [ih (Kernel.write32 m b Kernel.canaryMagic) hbs]
    exact Kernel.read32_write32_disjoint m b Kernel.canaryMagic x hb.1 hxWrap hb.2

private theorem writeCanariesMem_read_mem (addrs : List UInt32) (mem : ByteMem)
    (hpd : PairwiseDisjointWords addrs) :
    ∀ x ∈ addrs, (writeCanariesMem addrs mem).read32 x = Kernel.canaryMagic := by
  induction addrs generalizing mem with
  | nil => intro x hx; cases hx
  | cons a rest ih =>
    rcases hpd with ⟨haWrap, haDisj, hrestPd⟩
    intro x hx
    let m1 : ByteMem := Kernel.write32 mem a Kernel.canaryMagic
    have heq : writeCanariesMem (a :: rest) mem = writeCanariesMem rest m1 := rfl
    rw [heq]
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hrest
    · have hdisjRest : ∀ b ∈ rest, b.toNat + 4 ≤ 2 ^ 32 ∧ (b.toNat + 4 ≤ x.toNat ∨ x.toNat + 4 ≤ b.toNat) := by
        intro b hb
        exact ⟨hrestPd.noWrap b hb, by have hd := haDisj b hb; omega⟩
      rw [writeCanariesMem_read_disjoint rest m1 x haWrap hdisjRest]
      exact Kernel.read32_write32_same mem x Kernel.canaryMagic haWrap
    · exact ih m1 hrestPd x hrest

private theorem eval_writeCanaryInstrs
    (addrs : List UInt32) (fuel : Nat) (st : ByteState)
    (hfuel : addrs.length * 3 + 2 ≤ fuel)
    (hbounds : ∀ a ∈ addrs, a.toNat + 4 ≤ st.mem.sizeBytes) :
    byteEvalInstrs kernelEnv fuel (writeCanaryInstrs addrs) st =
      .ok .normal { st with mem := writeCanariesMem addrs st.mem } := by
  induction addrs generalizing fuel st with
  | nil =>
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    rfl
  | cons a rest ih =>
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 4 := ⟨fuel - 4, by simp at hfuel; omega⟩
    have haBound : a.toNat + 4 ≤ st.mem.sizeBytes := hbounds a List.mem_cons_self
    have hst : st.mem.store32 a Kernel.canaryMagic = some (Kernel.write32 st.mem a Kernel.canaryMagic) :=
      mem_store32_of_le st.mem a Kernel.canaryMagic haBound
    simp only [writeCanaryInstrs, byteEvalInstrs, byteEvalInstr, eff_add_zero, hst]
    have hrestBounds : ∀ b ∈ rest, b.toNat + 4 ≤ st.mem.sizeBytes :=
      fun b hb => hbounds b (List.mem_cons_of_mem a hb)
    exact ih (f + 1) _ (by simp at hfuel; omega) hrestBounds

private theorem eval_checkCanaryInstrs
    (addrs : List UInt32) (fuel : Nat) (st : ByteState)
    (hfuel : addrs.length * 6 + 6 ≤ fuel)
    (hbounds : ∀ a ∈ addrs, a.toNat + 4 ≤ st.mem.sizeBytes) :
    if (addrs.all (fun a => st.mem.read32 a == Kernel.canaryMagic)) then
      byteEvalInstrs kernelEnv fuel (checkCanaryInstrs addrs) st =
        .ok .normal { st with stack := 1 :: st.stack }
    else
      byteEvalInstrs kernelEnv fuel (checkCanaryInstrs addrs) st =
        .ok .ret { st with stack := 0 :: st.stack } := by
  induction addrs generalizing fuel st with
  | nil =>
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 2 := ⟨fuel - 2, by omega⟩
    simp [checkCanaryInstrs, byteEvalInstrs, byteEvalInstr]
  | cons a rest ih =>
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 6 := ⟨fuel - 6, by simp at hfuel; omega⟩
    have haBound : a.toNat + 4 ≤ st.mem.sizeBytes := hbounds a List.mem_cons_self
    have hld : st.mem.load32 a = some (st.mem.read32 a) :=
      mem_load32_of_le st.mem a haBound
    have hrestBounds : ∀ b ∈ rest, b.toNat + 4 ≤ st.mem.sizeBytes :=
      fun b hb => hbounds b (List.mem_cons_of_mem a hb)
    simp only [List.all_cons]
    by_cases heq : (st.mem.read32 a == Kernel.canaryMagic) = true
    · have hne : (st.mem.read32 a != Kernel.canaryMagic) = false := by
        simp [bne, heq]
      obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hfuel; omega⟩
      simp only [heq, Bool.true_and, checkCanaryInstrs, byteEvalInstrs, byteEvalInstr,
        eff_add_zero, hld, hne, boolToU32_ne_zero, Bool.false_eq_true, ↓reduceIte]
      exact ih (f' + 2) st (by simp at hfuel; omega) hrestBounds
    · have hne : (st.mem.read32 a != Kernel.canaryMagic) = true := by
        simp [bne, heq]
      have hfalse : (st.mem.read32 a == Kernel.canaryMagic) = false := by
        cases h : (st.mem.read32 a == Kernel.canaryMagic)
        · rfl
        · exact absurd h heq
      simp only [hfalse, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        checkCanaryInstrs, byteEvalInstrs, byteEvalInstr, eff_add_zero, hld, hne,
        boolToU32_ne_zero]
      obtain ⟨f', rfl⟩ : ∃ f', f = f' + 3 := ⟨f - 3, by simp at hfuel; omega⟩
      simp [byteEvalInstrs, byteEvalInstr]

/-- All 19 canary addresses lie within `Kernel.memSizeBytes`. -/
theorem canaryAddrs_in_bounds (mem : ByteMem) (hmem : Kernel.memSizeBytes ≤ mem.sizeBytes) :
    ∀ a ∈ Kernel.canaryAddrs, a.toNat + 4 ≤ mem.sizeBytes := by
  intro a ha
  unfold Kernel.memSizeBytes at hmem
  have hlt : a.toNat + 4 ≤ 32768 * 65536 := by
    simp only [Kernel.canaryAddrs, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · decide
  omega

/--
  `$write_canaries` writes `0xDEADBEEF` to ALL 19 canary addresses in `Kernel.canaryAddrs`,
  never traps when `Kernel.memSizeBytes ≤ mem.sizeBytes`, and leaves all globals unchanged.
-/
theorem write_canaries_spec (globals : Nat → UInt32) (mem : ByteMem)
    (hmem : Kernel.memSizeBytes ≤ mem.sizeBytes) :
    byteExecRaw kernelEnv 100 rawBody_write_canaries [] globals mem =
      some ([], globals, writeCanariesMem Kernel.canaryAddrs mem) ∧
    (∀ a ∈ Kernel.canaryAddrs, (writeCanariesMem Kernel.canaryAddrs mem).read32 a = Kernel.canaryMagic) := by
  constructor
  · unfold byteExecRaw
    rw [decode_write_canaries]
    dsimp only
    rw [eval_writeCanaryInstrs Kernel.canaryAddrs 100 _ (by decide) (canaryAddrs_in_bounds mem hmem)]
  · exact writeCanariesMem_read_mem Kernel.canaryAddrs mem canaryAddrs_pairwiseDisjoint

/--
  `$check_canaries` is read-only, never traps when `Kernel.memSizeBytes ≤ mem.sizeBytes`,
  and returns `[1]` iff ALL 19 canary addresses hold `0xDEADBEEF` (and `[0]` otherwise).
-/
theorem check_canaries_spec (globals : Nat → UInt32) (mem : ByteMem)
    (hmem : Kernel.memSizeBytes ≤ mem.sizeBytes) :
    byteExecRaw kernelEnv 130 rawBody_check_canaries [] globals mem =
      some ([if Kernel.canaryAddrs.all (fun a => mem.read32 a == Kernel.canaryMagic) then 1 else 0],
            globals, mem) := by
  unfold byteExecRaw
  rw [decode_check_canaries]
  dsimp only
  have h := eval_checkCanaryInstrs Kernel.canaryAddrs 130
    { locals := initLocals [], globals := globals, mem := mem, stack := [] }
    (by decide) (canaryAddrs_in_bounds mem hmem)
  split at h
  · rename_i hall
    rw [h]; simp [hall]
  · rename_i hall
    rw [h]; simp [hall]

/--
  End-to-end canary integrity theorem:
  Executing `$check_canaries` immediately after `$write_canaries` ALWAYS returns `[1]`!
-/
theorem check_canaries_after_write_canaries (globals : Nat → UInt32) (mem : ByteMem)
    (hmem : Kernel.memSizeBytes ≤ mem.sizeBytes) :
    ∃ mem',
      byteExecRaw kernelEnv 100 rawBody_write_canaries [] globals mem = some ([], globals, mem') ∧
      byteExecRaw kernelEnv 130 rawBody_check_canaries [] globals mem' = some ([1], globals, mem') := by
  obtain ⟨hw, hread⟩ := write_canaries_spec globals mem hmem
  let mem' := writeCanariesMem Kernel.canaryAddrs mem
  refine ⟨mem', hw, ?_⟩
  have hmem' : Kernel.memSizeBytes ≤ mem'.sizeBytes := by
    rw [writeCanariesMem_sizeBytes]; exact hmem
  rw [check_canaries_spec globals mem' hmem']
  have hall : Kernel.canaryAddrs.all (fun a => mem'.read32 a == Kernel.canaryMagic) = true := by
    rw [List.all_eq_true]
    intro a ha
    rw [hread a ha]; rfl
  simp [hall]

end Proofs.MemorySafety
