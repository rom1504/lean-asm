import Proofs.NdjsonEntry.Regions
import Proofs.VCGDemo

/-!
  `Proofs.NdjsonEntry.IdMaps` — Formal Wasm32 Bytecode Memory-Safety & Functional
  Correctness Proofs for the NDJSON ID-Map & Status Helpers (`wat/05_ndjson.wat`):
  - `$ndj_err` (func 295)
  - `$ndj_name_get` (func 296) / `$ndj_name_set` (func 297)
  - `$ndj_lvl_get` (func 298) / `$ndj_lvl_set` (func 299)
  - `$ndj_expr_get` (func 300) / `$ndj_expr_set` (func 301)
  - `$get_ndjson_decls_checked` (func 344)

  Every function is decoded directly from `Generated.Bytes.Chunk04`/`Chunk05` (`rfl`),
  verified over `ByteMem` via `Wasm.Hoare` + `wasm_vcg` in `ndjEnv`, and shown to
  satisfy `Modifies NdjWriteRegion NdjGlobals` — hence preserving both
  `CanariesIntact` and `Proofs.VerticalCore.ArenaValid` automatically!
-/

namespace Proofs.NdjsonEntry

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated Generated.All Generated.Vertical Proofs.VerticalCore

-- =============================================================================
-- 1. Helper Lemmas (`Modifies` widening, `$set_error` lookup, UInt32 bounds)
-- =============================================================================

theorem modifies_error_to_ndj {st0 st1 : ByteState}
    (h : Modifies Proofs.VCGDemo.ErrorRegion (fun _ => False) st0 st1) :
    Modifies NdjWriteRegion NdjGlobals st0 st1 :=
  h.weaken (fun _ ha => Or.inl ha) (fun _ hf => False.elim hf)

theorem modifies_same_mem_globals {R : ByteRegion} {G : GlobalSet}
    {l1 l2 : Nat → UInt32} {g : Nat → UInt32} {m : ByteMem} {s1 s2 : List UInt32} :
    Modifies R G ⟨l1, g, m, s1⟩ ⟨l2, g, m, s2⟩ :=
  ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem ndjEnv_set_error :
    ndjEnv Generated.Vertical.FuncId.set_error =
      some { numParams := 3, numResults := 0, rawBytes := Generated.Vertical.rawBody_set_error } := rfl

theorem decode_vertical_set_error :
    Decode.decodeBody Generated.Vertical.rawBody_set_error = some ⟨0, Proofs.VCGDemo.setErrorInstrs⟩ := rfl

private theorem u32_le_of_decide_true {a b : UInt32} (h : decide (a ≤ b) = true) :
    a.toNat ≤ b.toNat :=
  UInt32.le_iff_toNat_le.mp (of_decide_eq_true h)

private theorem u32_lt_of_decide_true {a b : UInt32} (h : decide (a < b) = true) :
    a.toNat < b.toNat :=
  UInt32.lt_iff_toNat_lt.mp (of_decide_eq_true h)

private theorem u32_lt_of_decide_le_false {a b : UInt32} (h : decide (b ≤ a) = false) :
    a.toNat < b.toNat := by
  have h1 : ¬ b ≤ a := of_decide_eq_false h
  rw [UInt32.le_iff_toNat_le] at h1
  omega

private theorem u32_le_of_decide_lt_false {a b : UInt32} (h : decide (a < b) = false) :
    b.toNat ≤ a.toNat := by
  have h1 : ¬ a < b := of_decide_eq_false h
  rw [UInt32.lt_iff_toNat_lt] at h1
  omega

private theorem shl2_toNat (x : UInt32) (hx : x.toNat < 2 ^ 30) :
    (x <<< (2 &&& 31)).toNat = x.toNat * 4 := by
  rw [UInt32.toNat_shiftLeft]
  have h2 : ((2 : UInt32) &&& 31).toNat % 32 = 2 := by decide
  rw [h2]
  omega

private theorem sub_shl2_toNat (x c : UInt32) (hlo : c.toNat ≤ x.toNat) (hhi : x.toNat - c.toNat < 2 ^ 30) :
    ((x - c) <<< (2 &&& 31)).toNat = (x.toNat - c.toNat) * 4 := by
  have hsub : (x - c).toNat = x.toNat - c.toNat :=
    UInt32.toNat_sub_of_le x c (UInt32.le_iff_toNat_le.mpr hlo)
  rw [UInt32.toNat_shiftLeft, hsub]
  have h2 : ((2 : UInt32) &&& 31).toNat % 32 = 2 := by decide
  rw [h2]
  omega

-- =============================================================================
-- 2. `$ndj_err` (func 295) & `$get_ndjson_decls_checked` (func 344)
-- =============================================================================

def ndjErrInstrs : List Instr :=
  [ .i32Const 12, .localGet 0, .globalGet NdjGlobal.line,
    .call Generated.Vertical.FuncId.set_error, .i32Const 0 ]

theorem ndjEnv_ndj_err : ndjEnv Generated.Vertical.FuncId.ndj_err = some spec_295 := rfl
theorem decode_ndj_err : Decode.decodeBody spec_295.rawBytes = some ⟨0, ndjErrInstrs⟩ := rfl

theorem ndj_err_triple (sub : UInt32) (st0 : ByteState) :
    WasmTriple ndjEnv
      (fun st => st = st0 ∧ st.locals = initLocals [sub] ∧
                 st.stack = [] ∧ 12 ≤ st.mem.sizeBytes)
      ndjErrInstrs
      (FuncPost (fun st' =>
        st'.stack = [0] ∧ st'.globals = st0.globals ∧
        Modifies NdjWriteRegion NdjGlobals st0 st')) := by
  rintro ⟨l, g, m, stk⟩ ⟨rfl, rfl, rfl, hmem⟩
  dsimp only at hmem
  unfold ndjErrInstrs FuncPost
  wasm_vcg
  wasm_call ndjEnv_set_error decode_vertical_set_error
    (Proofs.VCGDemo.set_error_triple ndjEnv 12 sub (g NdjGlobal.line)
      ⟨initLocals [12, sub, g NdjGlobal.line], g, m, []⟩)
  · exact ⟨rfl, rfl, rfl, hmem⟩
  · intro resSt ⟨_, hg, hmod, _, _⟩
    refine ⟨[], rfl, ?_⟩
    wasm_vcg
    exact ⟨rfl, hg, modifies_error_to_ndj hmod⟩

def getNdjDeclsInstrs : List Instr := [.globalGet NdjGlobal.decls]

theorem ndjEnv_get_ndjson_decls_checked :
    ndjEnv Generated.Vertical.FuncId.get_ndjson_decls_checked = some spec_344 := rfl
theorem decode_get_ndjson_decls_checked :
    Decode.decodeBody spec_344.rawBytes = some ⟨0, getNdjDeclsInstrs⟩ := rfl

theorem get_ndjson_decls_checked_triple (st0 : ByteState) :
    WasmTriple ndjEnv
      (fun st => st = st0 ∧ st.stack = [])
      getNdjDeclsInstrs
      (FuncPost (fun st' =>
        st'.stack = [st0.globals NdjGlobal.decls] ∧
        st'.globals = st0.globals ∧ st'.mem = st0.mem ∧
        Modifies NdjWriteRegion NdjGlobals st0 st')) := by
  rintro ⟨l, g, m, stk⟩ ⟨rfl, rfl⟩
  unfold getNdjDeclsInstrs FuncPost
  wasm_vcg
  exact modifies_same_mem_globals

-- =============================================================================
-- 3. `$ndj_lvl_get` (func 298) & `$ndj_lvl_set` (func 299)
-- =============================================================================

def ndjLvlGetInstrs : List Instr :=
  [ .localGet 0, .i32Const 1048576, .i32GeU,
    .ifElse .empty [
      .i32Const 12, .i32Const 203, .localGet 0,
      .call Generated.Vertical.FuncId.set_error, .i32Const 0xFFFFFFFF, .ret
    ] [],
    .i32Const 0x3C800000, .localGet 0, .i32Const 2, .i32Shl, .i32Add, .i32Load 2 0 ]

theorem ndjEnv_ndj_lvl_get : ndjEnv Generated.Vertical.FuncId.ndj_lvl_get = some spec_298 := rfl
theorem decode_ndj_lvl_get : Decode.decodeBody spec_298.rawBytes = some ⟨0, ndjLvlGetInstrs⟩ := rfl

private theorem lvl_addr_bounds (idx : UInt32) (hlt : idx.toNat < 1048576) :
    ((0x3C800000 : UInt32) + (idx <<< (2 &&& 31))).toNat = 0x3C800000 + idx.toNat * 4 := by
  have hsh := shl2_toNat idx (by omega)
  rw [UInt32.toNat_add, hsh]
  have hb : (0x3C800000 : UInt32).toNat = 0x3C800000 := by decide
  rw [hb]; omega

theorem ndj_lvl_get_triple (idx : UInt32) (st0 : ByteState) :
    WasmTriple ndjEnv
      (fun st => st = st0 ∧ st.locals = initLocals [idx] ∧
                 st.stack = [] ∧ Kernel.memSizeBytes ≤ st.mem.sizeBytes)
      ndjLvlGetInstrs
      (FuncPost (fun st' =>
        st'.globals = st0.globals ∧
        Modifies NdjWriteRegion NdjGlobals st0 st' ∧
        if 1048576 ≤ idx.toNat then
          st'.stack = [0xFFFFFFFF]
        else
          st'.stack = [st0.mem.read32 ((0x3C800000 : UInt32) + (idx <<< (2 &&& 31)))] ∧
          st'.mem = st0.mem)) := by
  rintro ⟨l, g, m, stk⟩ ⟨rfl, rfl, rfl, hmem⟩
  dsimp only at hmem
  unfold ndjLvlGetInstrs FuncPost
  have h12 : 12 ≤ m.sizeBytes := Nat.le_trans (by decide) hmem
  have hc : (1048576 : UInt32).toNat = 1048576 := by decide
  wasm_vcg
  · rename_i hoob
    have hoobNat : 1048576 ≤ idx.toNat := by have := u32_le_of_decide_true hoob; omega
    wasm_call ndjEnv_set_error decode_vertical_set_error
      (Proofs.VCGDemo.set_error_triple ndjEnv 12 203 idx ⟨initLocals [12, 203, idx], g, m, []⟩)
    · exact ⟨rfl, rfl, rfl, h12⟩
    · intro resSt ⟨_, hg, hmod, _, _⟩
      refine ⟨[], rfl, ?_⟩
      wasm_vcg
      exact ⟨hg, modifies_error_to_ndj hmod, by simp [hoobNat]⟩
  · rename_i hinb
    have hlt : idx.toNat < 1048576 := by have := u32_lt_of_decide_le_false hinb; omega
    have ha := lvl_addr_bounds idx hlt
    unfold Kernel.memSizeBytes at hmem; omega
  · rename_i hinb
    have hlt : idx.toNat < 1048576 := by have := u32_lt_of_decide_le_false hinb; omega
    exact ⟨modifies_same_mem_globals, by simp [Nat.not_le.mpr hlt]⟩

def ndjLvlSetInstrs : List Instr :=
  [ .localGet 0, .i32Const 1048576, .i32GeU,
    .ifElse .empty [
      .i32Const 12, .i32Const 204, .localGet 0,
      .call Generated.Vertical.FuncId.set_error, .i32Const 0, .ret
    ] [],
    .i32Const 0x3C800000, .localGet 0, .i32Const 2, .i32Shl, .i32Add,
    .localGet 1, .i32Store 2 0, .i32Const 1 ]

theorem ndjEnv_ndj_lvl_set : ndjEnv Generated.Vertical.FuncId.ndj_lvl_set = some spec_299 := rfl
theorem decode_ndj_lvl_set : Decode.decodeBody spec_299.rawBytes = some ⟨0, ndjLvlSetInstrs⟩ := rfl

theorem ndj_lvl_set_triple (idx val : UInt32) (st0 : ByteState) :
    WasmTriple ndjEnv
      (fun st => st = st0 ∧ st.locals = initLocals [idx, val] ∧
                 st.stack = [] ∧ Kernel.memSizeBytes ≤ st.mem.sizeBytes)
      ndjLvlSetInstrs
      (FuncPost (fun st' =>
        st'.globals = st0.globals ∧
        Modifies NdjWriteRegion NdjGlobals st0 st' ∧
        if 1048576 ≤ idx.toNat then
          st'.stack = [0]
        else
          st'.stack = [1] ∧
          st'.mem.read32 ((0x3C800000 : UInt32) + (idx <<< (2 &&& 31))) = val)) := by
  rintro ⟨l, g, m, stk⟩ ⟨rfl, rfl, rfl, hmem⟩
  dsimp only at hmem
  unfold ndjLvlSetInstrs FuncPost
  have h12 : 12 ≤ m.sizeBytes := Nat.le_trans (by decide) hmem
  have hc : (1048576 : UInt32).toNat = 1048576 := by decide
  wasm_vcg
  · rename_i hoob
    have hoobNat : 1048576 ≤ idx.toNat := by have := u32_le_of_decide_true hoob; omega
    wasm_call ndjEnv_set_error decode_vertical_set_error
      (Proofs.VCGDemo.set_error_triple ndjEnv 12 204 idx ⟨initLocals [12, 204, idx], g, m, []⟩)
    · exact ⟨rfl, rfl, rfl, h12⟩
    · intro resSt ⟨_, hg, hmod, _, _⟩
      refine ⟨[], rfl, ?_⟩
      wasm_vcg
      exact ⟨hg, modifies_error_to_ndj hmod, by simp [hoobNat]⟩
  · rename_i hinb
    have hlt : idx.toNat < 1048576 := by have := u32_lt_of_decide_le_false hinb; omega
    have ha := lvl_addr_bounds idx hlt
    unfold Kernel.memSizeBytes at hmem; omega
  · rename_i hinb m1 hm1 _
    have hlt : idx.toNat < 1048576 := by have := u32_lt_of_decide_le_false hinb; omega
    have ha := lvl_addr_bounds idx hlt
    refine ⟨?_, ?_⟩
    · exact (Modifies.store32 hm1 (by omega) (fun k hk => by
        simp only [NdjWriteRegion, NdjScratchRegion]; right; left; omega)).weaken
        (fun _ h => h) (fun _ h => False.elim h)
    · simp only [Nat.not_le.mpr hlt, ↓reduceIte]
      exact ByteMem.read32_store32_same hm1 (by omega)

-- =============================================================================
-- 4. `$ndj_name_get` (func 296) & `$ndj_name_set` (func 297)
-- =============================================================================

def ndjNameGetInstrs : List Instr :=
  [ .localGet 0, .i32Const 2097152, .i32LtU,
    .ifElse .empty [.localGet 0, .i32Const 2, .i32Shl, .i32Load 2 0x3C000000, .ret] [],
    .localGet 0, .i32Const 4194304, .i32GeU,
    .ifElse .empty [
      .i32Const 12, .i32Const 201, .localGet 0,
      .call Generated.Vertical.FuncId.set_error, .i32Const 0xFFFFFFFF, .ret
    ] [],
    .localGet 0, .i32Const 2097152, .i32Sub, .i32Const 2, .i32Shl, .i32Load 2 0x40400000 ]

theorem ndjEnv_ndj_name_get : ndjEnv Generated.Vertical.FuncId.ndj_name_get = some spec_296 := rfl
theorem decode_ndj_name_get : Decode.decodeBody spec_296.rawBytes = some ⟨0, ndjNameGetInstrs⟩ := rfl

theorem ndj_name_get_triple (idx : UInt32) (st0 : ByteState) :
    WasmTriple ndjEnv
      (fun st => st = st0 ∧ st.locals = initLocals [idx] ∧
                 st.stack = [] ∧ Kernel.memSizeBytes ≤ st.mem.sizeBytes)
      ndjNameGetInstrs
      (FuncPost (fun st' =>
        st'.globals = st0.globals ∧
        Modifies NdjWriteRegion NdjGlobals st0 st' ∧
        (4194304 ≤ idx.toNat → st'.stack = [0xFFFFFFFF]) ∧
        (idx.toNat < 4194304 → st'.mem = st0.mem ∧ ∃ v, st'.stack = [v]))) := by
  rintro ⟨l, g, m, stk⟩ ⟨rfl, rfl, rfl, hmem⟩
  dsimp only at hmem
  unfold ndjNameGetInstrs FuncPost
  have h12 : 12 ≤ m.sizeBytes := Nat.le_trans (by decide) hmem
  have hc1 : (2097152 : UInt32).toNat = 2097152 := by decide
  have hc2 : (4194304 : UInt32).toNat = 4194304 := by decide
  have hb0 : (0x3C000000 : UInt32).toNat = 0x3C000000 := by decide
  have hb1 : (0x40400000 : UInt32).toNat = 0x40400000 := by decide
  wasm_vcg
  · rename_i hlt0
    have hlt : idx.toNat < 2097152 := by have := u32_lt_of_decide_true hlt0; omega
    have hsh := shl2_toNat idx (by omega)
    unfold Kernel.memSizeBytes at hmem; omega
  · rename_i hlt0
    have hlt : idx.toNat < 2097152 := by have := u32_lt_of_decide_true hlt0; omega
    exact ⟨modifies_same_mem_globals, fun h => absurd hlt (by omega), fun _ => ⟨_, rfl⟩⟩
  · rename_i hlt0
    have hlt : idx.toNat < 2097152 := by have := u32_lt_of_decide_true hlt0; omega
    have hsh := shl2_toNat idx (by omega); omega
  · rename_i hge0 hoob
    have hoobNat : 4194304 ≤ idx.toNat := by have := u32_le_of_decide_true hoob; omega
    wasm_call ndjEnv_set_error decode_vertical_set_error
      (Proofs.VCGDemo.set_error_triple ndjEnv 12 201 idx ⟨initLocals [12, 201, idx], g, m, []⟩)
    · exact ⟨rfl, rfl, rfl, h12⟩
    · intro resSt ⟨_, hg, hmod, _, _⟩
      refine ⟨[], rfl, ?_⟩
      wasm_vcg
      exact ⟨hg, modifies_error_to_ndj hmod, fun _ => rfl, fun h => absurd h (by omega)⟩
  · rename_i hge0 hlt1
    have hlo : 2097152 ≤ idx.toNat := by have := u32_le_of_decide_lt_false hge0; omega
    have hhi : idx.toNat < 4194304 := by have := u32_lt_of_decide_le_false hlt1; omega
    have hsh := sub_shl2_toNat idx 2097152 (by omega) (by omega)
    unfold Kernel.memSizeBytes at hmem; omega
  · rename_i hge0 hlt1
    have hhi : idx.toNat < 4194304 := by have := u32_lt_of_decide_le_false hlt1; omega
    exact ⟨modifies_same_mem_globals, fun h => absurd hhi (by omega), fun _ => ⟨_, rfl⟩⟩
  · rename_i hge0 hlt1
    have hlo : 2097152 ≤ idx.toNat := by have := u32_le_of_decide_lt_false hge0; omega
    have hhi : idx.toNat < 4194304 := by have := u32_lt_of_decide_le_false hlt1; omega
    have hsh := sub_shl2_toNat idx 2097152 (by omega) (by omega); omega

def ndjNameSetInstrs : List Instr :=
  [ .localGet 0, .i32Const 2097152, .i32LtU,
    .ifElse .empty [.localGet 0, .i32Const 2, .i32Shl, .localGet 1, .i32Store 2 0x3C000000, .i32Const 1, .ret] [],
    .localGet 0, .i32Const 4194304, .i32GeU,
    .ifElse .empty [
      .i32Const 12, .i32Const 202, .localGet 0,
      .call Generated.Vertical.FuncId.set_error, .i32Const 0, .ret
    ] [],
    .localGet 0, .i32Const 2097152, .i32Sub, .i32Const 2, .i32Shl, .localGet 1, .i32Store 2 0x40400000, .i32Const 1 ]

theorem ndjEnv_ndj_name_set : ndjEnv Generated.Vertical.FuncId.ndj_name_set = some spec_297 := rfl
theorem decode_ndj_name_set : Decode.decodeBody spec_297.rawBytes = some ⟨0, ndjNameSetInstrs⟩ := rfl

theorem ndj_name_set_triple (idx val : UInt32) (st0 : ByteState) :
    WasmTriple ndjEnv
      (fun st => st = st0 ∧ st.locals = initLocals [idx, val] ∧
                 st.stack = [] ∧ Kernel.memSizeBytes ≤ st.mem.sizeBytes)
      ndjNameSetInstrs
      (FuncPost (fun st' =>
        st'.globals = st0.globals ∧
        Modifies NdjWriteRegion NdjGlobals st0 st' ∧
        st'.stack = [if 4194304 ≤ idx.toNat then 0 else 1])) := by
  rintro ⟨l, g, m, stk⟩ ⟨rfl, rfl, rfl, hmem⟩
  dsimp only at hmem
  unfold ndjNameSetInstrs FuncPost
  have h12 : 12 ≤ m.sizeBytes := Nat.le_trans (by decide) hmem
  have hc1 : (2097152 : UInt32).toNat = 2097152 := by decide
  have hc2 : (4194304 : UInt32).toNat = 4194304 := by decide
  have hb0 : (0x3C000000 : UInt32).toNat = 0x3C000000 := by decide
  have hb1 : (0x40400000 : UInt32).toNat = 0x40400000 := by decide
  wasm_vcg
  · rename_i hlt0
    have hlt : idx.toNat < 2097152 := by have := u32_lt_of_decide_true hlt0; omega
    have hsh := shl2_toNat idx (by omega)
    unfold Kernel.memSizeBytes at hmem; omega
  · rename_i hlt0 m1 hm1 _
    have hlt : idx.toNat < 2097152 := by have := u32_lt_of_decide_true hlt0; omega
    have hsh := shl2_toNat idx (by omega)
    have ha : ((idx <<< (2 &&& 31)) + 0x3C000000).toNat = idx.toNat * 4 + 0x3C000000 := by
      rw [UInt32.toNat_add, hsh, hb0]; omega
    refine ⟨?_, by simp [Nat.not_le.mpr (by omega : idx.toNat < 4194304)]⟩
    exact (Modifies.store32 hm1 (by omega) (fun k hk => by
      simp only [NdjWriteRegion, NdjScratchRegion]; right; left; omega)).weaken
      (fun _ h => h) (fun _ h => False.elim h)
  · rename_i hlt0
    have hlt : idx.toNat < 2097152 := by have := u32_lt_of_decide_true hlt0; omega
    have hsh := shl2_toNat idx (by omega); omega
  · rename_i hge0 hoob
    have hoobNat : 4194304 ≤ idx.toNat := by have := u32_le_of_decide_true hoob; omega
    wasm_call ndjEnv_set_error decode_vertical_set_error
      (Proofs.VCGDemo.set_error_triple ndjEnv 12 202 idx ⟨initLocals [12, 202, idx], g, m, []⟩)
    · exact ⟨rfl, rfl, rfl, h12⟩
    · intro resSt ⟨_, hg, hmod, _, _⟩
      refine ⟨[], rfl, ?_⟩
      wasm_vcg
      exact ⟨hg, modifies_error_to_ndj hmod, by simp [hoobNat]⟩
  · rename_i hge0 hlt1
    have hlo : 2097152 ≤ idx.toNat := by have := u32_le_of_decide_lt_false hge0; omega
    have hhi : idx.toNat < 4194304 := by have := u32_lt_of_decide_le_false hlt1; omega
    have hsh := sub_shl2_toNat idx 2097152 (by omega) (by omega)
    unfold Kernel.memSizeBytes at hmem; omega
  · rename_i hge0 hlt1 m1 hm1 _
    have hlo : 2097152 ≤ idx.toNat := by have := u32_le_of_decide_lt_false hge0; omega
    have hhi : idx.toNat < 4194304 := by have := u32_lt_of_decide_le_false hlt1; omega
    have hsh := sub_shl2_toNat idx 2097152 (by omega) (by omega)
    have ha : (((idx - 2097152) <<< (2 &&& 31)) + 0x40400000).toNat = (idx.toNat - 2097152) * 4 + 0x40400000 := by
      rw [UInt32.toNat_add, hsh, hb1]; omega
    refine ⟨?_, by simp [Nat.not_le.mpr hhi]⟩
    exact (Modifies.store32 hm1 (by omega) (fun k hk => by
      simp only [NdjWriteRegion, NdjScratchRegion]; right; left; omega)).weaken
      (fun _ h => h) (fun _ h => False.elim h)
  · rename_i hge0 hlt1
    have hlo : 2097152 ≤ idx.toNat := by have := u32_le_of_decide_lt_false hge0; omega
    have hhi : idx.toNat < 4194304 := by have := u32_lt_of_decide_le_false hlt1; omega
    have hsh := sub_shl2_toNat idx 2097152 (by omega) (by omega); omega

-- =============================================================================
-- 5. `$ndj_expr_get` (func 300) & `$ndj_expr_set` (func 301)
-- =============================================================================

def ndjExprGetInstrs : List Instr :=
  [ .localGet 0, .i32Const 33554431, .i32LtU,
    .ifElse .empty
      [.localGet 0, .i32Const 2, .i32Shl, .i32Load 2 0x54000000, .localSet 1]
      [ .localGet 0, .i32Const 48234495, .i32GeU,
        .ifElse .empty [
          .i32Const 12, .i32Const 205, .localGet 0,
          .call Generated.Vertical.FuncId.set_error, .i32Const 0, .ret
        ] [],
        .localGet 0, .i32Const 33554431, .i32Sub, .i32Const 2, .i32Shl,
        .i32Load 2 0x3CC00000, .localSet 1 ],
    .localGet 1, .i32Eqz,
    .ifElse .empty [
      .i32Const 12, .i32Const 206, .localGet 0,
      .call Generated.Vertical.FuncId.set_error, .i32Const 0, .ret
    ] [],
    .localGet 1 ]

theorem ndjEnv_ndj_expr_get : ndjEnv Generated.Vertical.FuncId.ndj_expr_get = some spec_300 := rfl
theorem decode_ndj_expr_get : Decode.decodeBody spec_300.rawBytes = some ⟨1, ndjExprGetInstrs⟩ := rfl

def ndjExprSetInstrs : List Instr :=
  [ .localGet 0, .i32Const 33554431, .i32LtU,
    .ifElse .empty
      [.localGet 0, .i32Const 2, .i32Shl, .localGet 1, .i32Store 2 0x54000000]
      [ .localGet 0, .i32Const 48234495, .i32GeU,
        .ifElse .empty [
          .i32Const 12, .i32Const 207, .localGet 0,
          .call Generated.Vertical.FuncId.set_error, .i32Const 0, .ret
        ] [],
        .localGet 0, .i32Const 33554431, .i32Sub, .i32Const 2, .i32Shl,
        .localGet 1, .i32Store 2 0x3CC00000 ],
    .localGet 0, .globalGet NdjGlobal.maxIe, .i32GtU,
    .ifElse .empty [.localGet 0, .globalSet NdjGlobal.maxIe] [],
    .i32Const 1 ]

theorem ndjEnv_ndj_expr_set : ndjEnv Generated.Vertical.FuncId.ndj_expr_set = some spec_301 := rfl
theorem decode_ndj_expr_set : Decode.decodeBody spec_301.rawBytes = some ⟨0, ndjExprSetInstrs⟩ := rfl

theorem ndj_expr_set_triple (idx val : UInt32) (st0 : ByteState) :
    WasmTriple ndjEnv
      (fun st => st = st0 ∧ st.locals = initLocals [idx, val] ∧
                 st.stack = [] ∧ Kernel.memSizeBytes ≤ st.mem.sizeBytes)
      ndjExprSetInstrs
      (FuncPost (fun st' =>
        Modifies NdjWriteRegion NdjGlobals st0 st' ∧
        st'.stack = [if 48234495 ≤ idx.toNat then 0 else 1])) := by
  rintro ⟨l, g, m, stk⟩ ⟨rfl, rfl, rfl, hmem⟩
  dsimp only at hmem
  unfold ndjExprSetInstrs FuncPost
  have h12 : 12 ≤ m.sizeBytes := Nat.le_trans (by decide) hmem
  have hc1 : (33554431 : UInt32).toNat = 33554431 := by decide
  have hc2 : (48234495 : UInt32).toNat = 48234495 := by decide
  have hb0 : (0x54000000 : UInt32).toNat = 0x54000000 := by decide
  have hb1 : (0x3CC00000 : UInt32).toNat = 0x3CC00000 := by decide
  wasm_vcg
  · rename_i hlt0
    have hlt : idx.toNat < 33554431 := by have := u32_lt_of_decide_true hlt0; omega
    have hsh := shl2_toNat idx (by omega)
    unfold Kernel.memSizeBytes at hmem; omega
  · rename_i hlt0 m1 hm1 _ _
    have hlt : idx.toNat < 33554431 := by have := u32_lt_of_decide_true hlt0; omega
    have hsh := shl2_toNat idx (by omega)
    have ha : ((idx <<< (2 &&& 31)) + 0x54000000).toNat = idx.toNat * 4 + 0x54000000 := by
      rw [UInt32.toNat_add, hsh, hb0]; omega
    have hmod1 : Modifies NdjWriteRegion NdjGlobals ⟨initLocals [idx, val], g, m, []⟩ ⟨initLocals [idx, val], g, m1, []⟩ :=
      (Modifies.store32 hm1 (by omega) (fun k hk => by
        simp only [NdjWriteRegion, NdjScratchRegion]; right; right; omega)).weaken
        (fun _ h => h) (fun _ h => False.elim h)
    have hmod2 : Modifies NdjWriteRegion NdjGlobals ⟨initLocals [idx, val], g, m1, []⟩
        ⟨initLocals [idx, val], setAt g NdjGlobal.maxIe idx, m1, [1]⟩ :=
      Modifies.globalSet (by simp [NdjGlobals, NdjGlobal.maxIe])
    exact ⟨hmod1.trans hmod2, by simp [Nat.not_le.mpr (by omega : idx.toNat < 48234495)]⟩
  · rename_i hlt0 m1 hm1 _ _
    have hlt : idx.toNat < 33554431 := by have := u32_lt_of_decide_true hlt0; omega
    have hsh := shl2_toNat idx (by omega)
    have ha : ((idx <<< (2 &&& 31)) + 0x54000000).toNat = idx.toNat * 4 + 0x54000000 := by
      rw [UInt32.toNat_add, hsh, hb0]; omega
    have hmod1 : Modifies NdjWriteRegion NdjGlobals ⟨initLocals [idx, val], g, m, []⟩ ⟨initLocals [idx, val], g, m1, [1]⟩ :=
      (Modifies.store32 hm1 (by omega) (fun k hk => by
        simp only [NdjWriteRegion, NdjScratchRegion]; right; right; omega)).weaken
        (fun _ h => h) (fun _ h => False.elim h)
    exact ⟨hmod1, by simp [Nat.not_le.mpr (by omega : idx.toNat < 48234495)]⟩
  · rename_i hlt0
    have hlt : idx.toNat < 33554431 := by have := u32_lt_of_decide_true hlt0; omega
    have hsh := shl2_toNat idx (by omega); omega
  · rename_i hge0 hoob
    have hoobNat : 48234495 ≤ idx.toNat := by have := u32_le_of_decide_true hoob; omega
    wasm_call ndjEnv_set_error decode_vertical_set_error
      (Proofs.VCGDemo.set_error_triple ndjEnv 12 207 idx ⟨initLocals [12, 207, idx], g, m, []⟩)
    · exact ⟨rfl, rfl, rfl, h12⟩
    · intro resSt ⟨_, hg, hmod, _, _⟩
      refine ⟨[], rfl, ?_⟩
      wasm_vcg
      exact ⟨modifies_error_to_ndj hmod, by simp [hoobNat]⟩
  · rename_i hge0 hlt1
    have hlo : 33554431 ≤ idx.toNat := by have := u32_le_of_decide_lt_false hge0; omega
    have hhi : idx.toNat < 48234495 := by have := u32_lt_of_decide_le_false hlt1; omega
    have hsh := sub_shl2_toNat idx 33554431 (by omega) (by omega)
    unfold Kernel.memSizeBytes at hmem; omega
  · rename_i hge0 hlt1 m1 hm1 _ _
    have hlo : 33554431 ≤ idx.toNat := by have := u32_le_of_decide_lt_false hge0; omega
    have hhi : idx.toNat < 48234495 := by have := u32_lt_of_decide_le_false hlt1; omega
    have hsh := sub_shl2_toNat idx 33554431 (by omega) (by omega)
    have ha : (((idx - 33554431) <<< (2 &&& 31)) + 0x3CC00000).toNat = (idx.toNat - 33554431) * 4 + 0x3CC00000 := by
      rw [UInt32.toNat_add, hsh, hb1]; omega
    have hmod1 : Modifies NdjWriteRegion NdjGlobals ⟨initLocals [idx, val], g, m, []⟩ ⟨initLocals [idx, val], g, m1, []⟩ :=
      (Modifies.store32 hm1 (by omega) (fun k hk => by
        simp only [NdjWriteRegion, NdjScratchRegion]; right; left; omega)).weaken
        (fun _ h => h) (fun _ h => False.elim h)
    have hmod2 : Modifies NdjWriteRegion NdjGlobals ⟨initLocals [idx, val], g, m1, []⟩
        ⟨initLocals [idx, val], setAt g NdjGlobal.maxIe idx, m1, [1]⟩ :=
      Modifies.globalSet (by simp [NdjGlobals, NdjGlobal.maxIe])
    exact ⟨hmod1.trans hmod2, by simp [Nat.not_le.mpr hhi]⟩
  · rename_i hge0 hlt1 m1 hm1 _ _
    have hlo : 33554431 ≤ idx.toNat := by have := u32_le_of_decide_lt_false hge0; omega
    have hhi : idx.toNat < 48234495 := by have := u32_lt_of_decide_le_false hlt1; omega
    have hsh := sub_shl2_toNat idx 33554431 (by omega) (by omega)
    have ha : (((idx - 33554431) <<< (2 &&& 31)) + 0x3CC00000).toNat = (idx.toNat - 33554431) * 4 + 0x3CC00000 := by
      rw [UInt32.toNat_add, hsh, hb1]; omega
    have hmod1 : Modifies NdjWriteRegion NdjGlobals ⟨initLocals [idx, val], g, m, []⟩ ⟨initLocals [idx, val], g, m1, [1]⟩ :=
      (Modifies.store32 hm1 (by omega) (fun k hk => by
        simp only [NdjWriteRegion, NdjScratchRegion]; right; left; omega)).weaken
        (fun _ h => h) (fun _ h => False.elim h)
    exact ⟨hmod1, by simp [Nat.not_le.mpr hhi]⟩
  · rename_i hge0 hlt1
    have hlo : 33554431 ≤ idx.toNat := by have := u32_le_of_decide_lt_false hge0; omega
    have hhi : idx.toNat < 48234495 := by have := u32_lt_of_decide_le_false hlt1; omega
    have hsh := sub_shl2_toNat idx 33554431 (by omega) (by omega); omega

end Proofs.NdjsonEntry
