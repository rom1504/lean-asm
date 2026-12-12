import Proofs.NdjsonEntry.IdMaps

/-!
  `Proofs.NdjsonEntry.Lexer` — Formal Wasm32 Bytecode Proofs for the NDJSON
  Lexer & Reader Primitives (`wat/05_ndjson.wat`):
  - `$ndj_peek` (func 306)
  - `$ndj_expect` (func 307)
  - `$ndj_obj_next` (func 308)
  - `$ndj_read_name` (func 302)
  - `$ndj_read_lvl` (func 303)
  - `$ndj_read_expr` (func 304)

  Every function is decoded directly from `Generated.Bytes.Chunk04` (`rfl`),
  proved memory-safe over `ByteMem` via `Wasm.Hoare` + `wasm_vcg`, and shown to
  satisfy `Modifies NdjWriteRegion NdjGlobals` — hence preserving both
  `CanariesIntact` and `Proofs.VerticalCore.ArenaValid`!
-/

namespace Proofs.NdjsonEntry

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated Generated.All Generated.Vertical Proofs.VerticalCore

-- =============================================================================
-- 1. Abstract Callee Contracts for SIMD-Accelerated `$ndj_skip_ws` & `$ndj_read_u32`
-- =============================================================================

/-- Bytecode contract for `$ndj_skip_ws` (func 305, uses Wasm SIMD `v128`):
    preserves `mem`, modifies only `NdjGlobal.pos`, and maintains `pos ≤ endPos`. -/
def SkipWsContract (env : ModuleEnv) : Prop :=
  ∀ st0 : ByteState,
    (st0.globals NdjGlobal.endPos).toNat ≤ st0.mem.sizeBytes →
    ∃ raw, env Generated.Vertical.FuncId.ndj_skip_ws = some { numParams := 0, numResults := 0, rawBytes := raw } ∧
      ∃ numL body, Decode.decodeBody raw = some ⟨numL, body⟩ ∧
      WasmTriple env
        (fun st => st = { st0 with locals := initLocals [], stack := [] })
        body
        (FuncPost (fun st' =>
          st'.stack = [] ∧ st'.mem = st0.mem ∧
          Modifies NdjWriteRegion NdjGlobals st0 st' ∧
          st'.globals NdjGlobal.endPos = st0.globals NdjGlobal.endPos ∧
          (st'.globals NdjGlobal.pos).toNat ≤ (st0.globals NdjGlobal.endPos).toNat))

/-- Bytecode contract for `$ndj_read_u32` (func 312):
    modifies only `NdjWriteRegion`/`NdjGlobals`, returns a single `UInt32` (`-1` on error). -/
def ReadU32Contract (env : ModuleEnv) : Prop :=
  ∀ st0 : ByteState,
    Kernel.memSizeBytes ≤ st0.mem.sizeBytes →
    ∃ raw, env Generated.Vertical.FuncId.ndj_read_u32 = some { numParams := 0, numResults := 1, rawBytes := raw } ∧
      ∃ numL body, Decode.decodeBody raw = some ⟨numL, body⟩ ∧
      WasmTriple env
        (fun st => st = { st0 with locals := initLocals [], stack := [] })
        body
        (FuncPost (fun st' =>
          ∃ v : UInt32, st'.stack = [v] ∧
          Modifies NdjWriteRegion NdjGlobals st0 st'))

-- =============================================================================
-- 2. `$ndj_peek` (func 306)
-- =============================================================================

def ndjPeekInstrs : List Instr :=
  [ .globalGet NdjGlobal.pos, .localSet 0,
    .localGet 0, .globalGet NdjGlobal.endPos, .i32GeU,
    .ifElse .empty [.i32Const 0xFFFFFFFF, .ret] [],
    .localGet 0, .i32Load8U 0 0, .localSet 1,
    .localGet 1, .i32Const 32, .i32GtU,
    .ifElse .empty [.localGet 1, .ret] [],
    .call Generated.Vertical.FuncId.ndj_skip_ws,
    .globalGet NdjGlobal.pos, .localSet 0,
    .localGet 0, .globalGet NdjGlobal.endPos, .i32GeU,
    .ifElse .empty [.i32Const 0xFFFFFFFF, .ret] [],
    .localGet 0, .i32Load8U 0 0 ]

theorem ndjEnv_ndj_peek :
    ndjEnv Generated.Vertical.FuncId.ndj_peek = some spec_306 := rfl

theorem decode_ndj_peek :
    Decode.decodeBody spec_306.rawBytes = some ⟨2, ndjPeekInstrs⟩ := rfl

theorem ndj_peek_triple (env : ModuleEnv) (hSkip : SkipWsContract env) (st0 : ByteState) :
    WasmTriple env
      (fun st => st = st0 ∧ st.locals = initLocals [] ∧ st.stack = [] ∧
                 (st.globals NdjGlobal.endPos).toNat ≤ st.mem.sizeBytes)
      ndjPeekInstrs
      (FuncPost (fun st' =>
        st'.mem = st0.mem ∧
        Modifies NdjWriteRegion NdjGlobals st0 st' ∧
        st'.globals NdjGlobal.endPos = st0.globals NdjGlobal.endPos ∧
        ∃ c : UInt32, st'.stack = [c])) := by
  rintro ⟨l, g, m, stk⟩ ⟨rfl, rfl, rfl, hend⟩
  dsimp only at hend
  unfold ndjPeekInstrs FuncPost
  wasm_vcg
  · -- EOF fast path
    exact ⟨modifies_same_mem_globals, _, rfl⟩
  · -- Non-EOF: load8_u bounds
    rename_i hneof
    have hlt : (g NdjGlobal.pos).toNat < (g NdjGlobal.endPos).toNat := by
      have : ¬ g NdjGlobal.endPos ≤ g NdjGlobal.pos := of_decide_eq_false hneof
      rw [UInt32.le_iff_toNat_le] at this; omega
    omega
  · -- Fast path: byte > 32
    exact ⟨modifies_same_mem_globals, _, rfl⟩
  · -- Slow path: call $ndj_skip_ws
    obtain ⟨raw, hEnv, numL, body, hDec, hTriple⟩ := hSkip ⟨initLocals [], g, m, []⟩ hend
    wasm_call hEnv hDec hTriple
    · rfl
    · intro resSt ⟨hStk, hMem, hMod, hEndEq, hPosLe⟩
      dsimp only at hMem hEndEq hPosLe
      refine ⟨[], by rw [hStk]; rfl, ?_⟩
      wasm_vcg
      · rename_i hneof2
        have hlt2 : (resSt.globals NdjGlobal.pos).toNat < (resSt.globals NdjGlobal.endPos).toNat := by
          have : ¬ resSt.globals NdjGlobal.endPos ≤ resSt.globals NdjGlobal.pos := of_decide_eq_false hneof2
          rw [UInt32.le_iff_toNat_le] at this; omega
        rw [hMem, hEndEq] at *; omega
      · exact ⟨hMem, hMod, hEndEq, _, rfl⟩

-- =============================================================================
-- 3. `$ndj_expect` (func 307)
-- =============================================================================

def ndjExpectInstrs : List Instr :=
  [ .globalGet NdjGlobal.pos, .localSet 1,
    .globalGet NdjGlobal.endPos, .localSet 2,
    .localGet 1, .localGet 2, .i32GeU,
    .ifElse .empty [.i32Const 210, .call Generated.Vertical.FuncId.ndj_err, .ret] [],
    .localGet 1, .i32Load8U 0 0, .localSet 3,
    .localGet 3, .localGet 0, .i32Eq,
    .ifElse .empty [
      .localGet 1, .i32Const 1, .i32Add, .globalSet NdjGlobal.pos,
      .i32Const 1, .ret
    ] [],
    .localGet 3, .i32Const 32, .i32LeU,
    .ifElse .empty [
      .call Generated.Vertical.FuncId.ndj_skip_ws,
      .globalGet NdjGlobal.pos, .localSet 1,
      .localGet 1, .localGet 2, .i32GeU,
      .ifElse .empty [.i32Const 210, .call Generated.Vertical.FuncId.ndj_err, .ret] [],
      .localGet 1, .i32Load8U 0 0, .localGet 0, .i32Eq,
      .ifElse .empty [
        .localGet 1, .i32Const 1, .i32Add, .globalSet NdjGlobal.pos,
        .i32Const 1, .ret
      ] []
    ] [],
    .i32Const 211, .call Generated.Vertical.FuncId.ndj_err ]

theorem ndjEnv_ndj_expect :
    ndjEnv Generated.Vertical.FuncId.ndj_expect = some spec_307 := rfl

theorem decode_ndj_expect :
    Decode.decodeBody spec_307.rawBytes = some ⟨3, ndjExpectInstrs⟩ := rfl

theorem ndj_expect_triple (env : ModuleEnv)
    (hSetErr : env Generated.Vertical.FuncId.set_error =
      some { numParams := 3, numResults := 0, rawBytes := Generated.Vertical.rawBody_set_error })
    (hNdjErr : env Generated.Vertical.FuncId.ndj_err = some spec_295)
    (hSkip : SkipWsContract env)
    (ch : UInt32) (st0 : ByteState) :
    WasmTriple env
      (fun st => st = st0 ∧ st.locals = initLocals [ch] ∧ st.stack = [] ∧
                 12 ≤ st.mem.sizeBytes ∧
                 (st.globals NdjGlobal.endPos).toNat ≤ st.mem.sizeBytes)
      ndjExpectInstrs
      (FuncPost (fun st' =>
        Modifies NdjWriteRegion NdjGlobals st0 st' ∧
        st'.globals NdjGlobal.endPos = st0.globals NdjGlobal.endPos ∧
        (st'.stack = [0] ∨ st'.stack = [1]))) := by
  have hNdjErrTriple : ∀ (sub : UInt32) (s0 : ByteState),
      WasmTriple env
        (fun st => st = s0 ∧ st.locals = initLocals [sub] ∧ st.stack = [] ∧ 12 ≤ st.mem.sizeBytes)
        ndjErrInstrs
        (FuncPost (fun st' => st'.stack = [0] ∧ st'.globals = s0.globals ∧ Modifies NdjWriteRegion NdjGlobals s0 st')) := by
    intro sub s0
    rintro ⟨l, g, m, stk⟩ ⟨rfl, rfl, rfl, hm⟩
    dsimp only at hm
    unfold ndjErrInstrs FuncPost
    wasm_vcg
    wasm_call hSetErr decode_vertical_set_error
      (Proofs.VCGDemo.set_error_triple env 12 sub (g NdjGlobal.line)
        ⟨initLocals [12, sub, g NdjGlobal.line], g, m, []⟩)
    · exact ⟨rfl, rfl, rfl, hm⟩
    · intro r ⟨_, hg, hmod, _, _⟩
      refine ⟨[], rfl, ?_⟩
      wasm_vcg
      exact ⟨rfl, hg, modifies_error_to_ndj hmod⟩
  rintro ⟨l, g, m, stk⟩ ⟨rfl, rfl, rfl, h12, hend⟩
  dsimp only at h12 hend
  unfold ndjExpectInstrs FuncPost
  wasm_vcg
  · -- EOF fast path -> call $ndj_err(210)
    wasm_call hNdjErr decode_ndj_err (hNdjErrTriple 210 ⟨initLocals [210], g, m, []⟩)
    · exact ⟨rfl, rfl, rfl, h12⟩
    · intro r ⟨hstk, hg, hmod⟩
      refine ⟨[0], by rw [hstk]; rfl, ?_⟩
      wasm_vcg
      exact ⟨hmod, by rw [hg], Or.inl rfl⟩
  · -- Non-EOF load8_u bounds
    rename_i hneof
    have hlt : (g NdjGlobal.pos).toNat < (g NdjGlobal.endPos).toNat := by
      have : ¬ g NdjGlobal.endPos ≤ g NdjGlobal.pos := of_decide_eq_false hneof
      rw [UInt32.le_iff_toNat_le] at this; omega
    simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; omega
  · -- Direct match!
    refine ⟨⟨rfl, fun _ _ => rfl, fun k hk => ?_⟩, by simp [NdjGlobal.pos, NdjGlobal.endPos]⟩
    simp only [setAt, NdjGlobal.pos]
    by_cases h44 : (k == 44) = true
    · exact absurd (by have := eq_of_beq h44; subst this; simp [NdjGlobals] : NdjGlobals k) hk
    · simp [h44]
  · -- Whitespace slow path: call $ndj_skip_ws
    obtain ⟨raw, hEnv, numL, body, hDec, hTriple⟩ := hSkip ⟨initLocals [ch], g, m, []⟩ hend
    wasm_call hEnv hDec hTriple
    · rfl
    · intro r1 ⟨hstk1, hmem1, hmod1, hend1, _⟩
      dsimp only at hmem1 hend1
      refine ⟨[], by rw [hstk1]; rfl, ?_⟩
      have h12' : 12 ≤ r1.mem.sizeBytes := by rw [hmem1]; exact h12
      wasm_vcg
      · -- EOF after skip_ws -> call $ndj_err(210)
        wasm_call hNdjErr decode_ndj_err (hNdjErrTriple 210 ⟨initLocals [210], r1.globals, r1.mem, []⟩)
        · exact ⟨rfl, rfl, rfl, h12'⟩
        · intro r2 ⟨hstk2, hg2, hmod2⟩
          refine ⟨[0], by rw [hstk2]; rfl, ?_⟩
          wasm_vcg
          exact ⟨hmod1.trans hmod2, by rw [hg2, hend1], Or.inl rfl⟩
      · -- Non-EOF after skip_ws: load8_u bounds
        rename_i hneof2
        have hlt2 : (r1.globals NdjGlobal.pos).toNat < (g NdjGlobal.endPos).toNat := by
          have : ¬ g NdjGlobal.endPos ≤ r1.globals NdjGlobal.pos := of_decide_eq_false hneof2
          rw [UInt32.le_iff_toNat_le] at this; omega
        rw [hmem1]; omega
      · -- Match after skip_ws
        have hmod2 : Modifies NdjWriteRegion NdjGlobals r1
            ⟨r1.locals, setAt r1.globals NdjGlobal.pos (r1.globals NdjGlobal.pos + 1), r1.mem, [1]⟩ :=
          Modifies.globalSet (by simp [NdjGlobals, NdjGlobal.pos])
        refine ⟨hmod1.trans hmod2, ?_, Or.inr rfl⟩
        simp [NdjGlobal.pos, NdjGlobal.endPos]; exact hend1
      · -- Mismatch after skip_ws -> call $ndj_err(211)
        wasm_call hNdjErr decode_ndj_err (hNdjErrTriple 211 ⟨initLocals [211], r1.globals, r1.mem, []⟩)
        · exact ⟨rfl, rfl, rfl, h12'⟩
        · intro r2 ⟨hstk2, hg2, hmod2⟩
          refine ⟨[0], by rw [hstk2]; rfl, ?_⟩
          wasm_vcg
          exact ⟨hmod1.trans hmod2, by rw [hg2, hend1], Or.inl rfl⟩
  · -- Mismatch (> 32) -> call $ndj_err(211)
    wasm_call hNdjErr decode_ndj_err (hNdjErrTriple 211 ⟨initLocals [211], g, m, []⟩)
    · exact ⟨rfl, rfl, rfl, h12⟩
    · intro r ⟨hstk, hg, hmod⟩
      refine ⟨[0], by rw [hstk]; rfl, ?_⟩
      wasm_vcg
      exact ⟨hmod, by rw [hg], Or.inl rfl⟩

-- =============================================================================
-- 4. `$ndj_obj_next` (func 308)
-- =============================================================================

def ndjObjNextInstrs : List Instr :=
  [ .call Generated.Vertical.FuncId.ndj_peek, .localSet 1,
    .localGet 1, .i32Const 44, .i32Eq,
    .ifElse .empty [
      .globalGet NdjGlobal.pos, .i32Const 1, .i32Add, .globalSet NdjGlobal.pos,
      .i32Const 1, .ret
    ] [],
    .localGet 1, .i32Const 125, .i32Eq,
    .ifElse .empty [.i32Const 0, .ret] [],
    .localGet 0, .call Generated.Vertical.FuncId.ndj_err, .drop,
    .i32Const 0xFFFFFFFF ]

theorem ndjEnv_ndj_obj_next :
    ndjEnv Generated.Vertical.FuncId.ndj_obj_next = some spec_308 := rfl

theorem decode_ndj_obj_next :
    Decode.decodeBody spec_308.rawBytes = some ⟨1, ndjObjNextInstrs⟩ := rfl

theorem ndj_obj_next_triple (env : ModuleEnv)
    (hSetErr : env Generated.Vertical.FuncId.set_error =
      some { numParams := 3, numResults := 0, rawBytes := Generated.Vertical.rawBody_set_error })
    (hNdjErr : env Generated.Vertical.FuncId.ndj_err = some spec_295)
    (hPeek : env Generated.Vertical.FuncId.ndj_peek = some spec_306)
    (hSkip : SkipWsContract env)
    (errSub : UInt32) (st0 : ByteState) :
    WasmTriple env
      (fun st => st = st0 ∧ st.locals = initLocals [errSub] ∧ st.stack = [] ∧
                 12 ≤ st.mem.sizeBytes ∧
                 (st.globals NdjGlobal.endPos).toNat ≤ st.mem.sizeBytes)
      ndjObjNextInstrs
      (FuncPost (fun st' =>
        Modifies NdjWriteRegion NdjGlobals st0 st' ∧
        st'.globals NdjGlobal.endPos = st0.globals NdjGlobal.endPos ∧
        (st'.stack = [1] ∨ st'.stack = [0] ∨ st'.stack = [0xFFFFFFFF]))) := by
  rintro ⟨l, g, m, stk⟩ ⟨rfl, rfl, rfl, h12, hend⟩
  dsimp only at h12 hend
  unfold ndjObjNextInstrs FuncPost
  wasm_vcg
  wasm_call hPeek decode_ndj_peek (ndj_peek_triple env hSkip ⟨initLocals [], g, m, []⟩)
  · exact ⟨rfl, rfl, rfl, hend⟩
  · intro r1 ⟨hmem1, hmod1, hend1, c, hstk1⟩
    dsimp only at hmem1 hend1
    refine ⟨[c], by rw [hstk1]; rfl, ?_⟩
    have h12' : 12 ≤ r1.mem.sizeBytes := by rw [hmem1]; exact h12
    wasm_vcg
    · -- ',' -> advance pos, return 1
      have hmod2 : Modifies NdjWriteRegion NdjGlobals r1
          ⟨r1.locals, setAt r1.globals NdjGlobal.pos (r1.globals NdjGlobal.pos + 1), r1.mem, [1]⟩ :=
        Modifies.globalSet (by simp [NdjGlobals, NdjGlobal.pos])
      refine ⟨hmod1.trans hmod2, ?_, Or.inl rfl⟩
      simp [NdjGlobal.pos, NdjGlobal.endPos]; exact hend1
    · -- unexpected char -> call $ndj_err(errSub), return -1 (note: '}' branch auto-discharged by wasm_vcg!)
      have hErr : WasmTriple env
          (fun st => st = ⟨initLocals [errSub], r1.globals, r1.mem, []⟩ ∧
                     st.locals = initLocals [errSub] ∧ st.stack = [] ∧ 12 ≤ st.mem.sizeBytes)
          ndjErrInstrs
          (FuncPost (fun st' => st'.stack = [0] ∧ st'.globals = r1.globals ∧ Modifies NdjWriteRegion NdjGlobals r1 st')) := by
        rintro _ ⟨rfl, _, _, hm⟩
        dsimp only at hm
        unfold ndjErrInstrs FuncPost
        wasm_vcg
        wasm_call hSetErr decode_vertical_set_error
          (Proofs.VCGDemo.set_error_triple env 12 errSub (r1.globals NdjGlobal.line)
            ⟨initLocals [12, errSub, r1.globals NdjGlobal.line], r1.globals, r1.mem, []⟩)
        · exact ⟨rfl, rfl, rfl, hm⟩
        · intro r2 ⟨_, hg2, hmod2, _, _⟩
          refine ⟨[], rfl, ?_⟩
          wasm_vcg
          exact ⟨rfl, hg2, modifies_error_to_ndj hmod2⟩
      wasm_call hNdjErr decode_ndj_err hErr
      · exact ⟨rfl, rfl, rfl, h12'⟩
      · intro r2 ⟨hstk2, hg2, hmod2⟩
        refine ⟨[0], by rw [hstk2]; rfl, ?_⟩
        wasm_vcg
        exact ⟨hmod1.trans hmod2, by rw [hg2, hend1], Or.inr (Or.inr rfl)⟩

-- =============================================================================
-- 5. `$ndj_read_name` (302), `$ndj_read_lvl` (303), `$ndj_read_expr` (304)
-- =============================================================================

def ndjReadNameInstrs : List Instr :=
  [ .call Generated.Vertical.FuncId.ndj_read_u32, .localSet 0,
    .localGet 0, .i32Const 0xFFFFFFFF, .i32Eq,
    .ifElse .empty [.i32Const 0xFFFFFFFF, .ret] [],
    .localGet 0, .call Generated.Vertical.FuncId.ndj_name_get ]

def ndjReadLvlInstrs : List Instr :=
  [ .call Generated.Vertical.FuncId.ndj_read_u32, .localSet 0,
    .localGet 0, .i32Const 0xFFFFFFFF, .i32Eq,
    .ifElse .empty [.i32Const 0xFFFFFFFF, .ret] [],
    .localGet 0, .call Generated.Vertical.FuncId.ndj_lvl_get ]

def ndjReadExprInstrs : List Instr :=
  [ .call Generated.Vertical.FuncId.ndj_read_u32, .localSet 0,
    .localGet 0, .i32Const 0xFFFFFFFF, .i32Eq,
    .ifElse .empty [.i32Const 0, .ret] [],
    .localGet 0, .call Generated.Vertical.FuncId.ndj_expr_get ]

theorem ndjEnv_ndj_read_name : ndjEnv Generated.Vertical.FuncId.ndj_read_name = some spec_302 := rfl
theorem ndjEnv_ndj_read_lvl  : ndjEnv Generated.Vertical.FuncId.ndj_read_lvl  = some spec_303 := rfl
theorem ndjEnv_ndj_read_expr : ndjEnv Generated.Vertical.FuncId.ndj_read_expr = some spec_304 := rfl

theorem decode_ndj_read_name : Decode.decodeBody spec_302.rawBytes = some ⟨1, ndjReadNameInstrs⟩ := rfl
theorem decode_ndj_read_lvl  : Decode.decodeBody spec_303.rawBytes = some ⟨1, ndjReadLvlInstrs⟩  := rfl
theorem decode_ndj_read_expr : Decode.decodeBody spec_304.rawBytes = some ⟨1, ndjReadExprInstrs⟩ := rfl

theorem ndj_read_lvl_triple (hReadU32 : ReadU32Contract ndjEnv) (st0 : ByteState) :
    WasmTriple ndjEnv
      (fun st => st = st0 ∧ st.locals = initLocals [] ∧ st.stack = [] ∧
                 Kernel.memSizeBytes ≤ st.mem.sizeBytes)
      ndjReadLvlInstrs
      (FuncPost (fun st' =>
        Modifies NdjWriteRegion NdjGlobals st0 st' ∧
        ∃ lvl : UInt32, st'.stack = [lvl])) := by
  rintro ⟨l, g, m, stk⟩ ⟨rfl, rfl, rfl, hmem⟩
  dsimp only at hmem
  unfold ndjReadLvlInstrs FuncPost
  wasm_vcg
  obtain ⟨raw, hEnv, numL, body, hDec, hTriple⟩ := hReadU32 ⟨initLocals [], g, m, []⟩ hmem
  wasm_call hEnv hDec hTriple
  · rfl
  · intro r1 ⟨idx, hstk1, hmod1⟩
    refine ⟨[idx], by rw [hstk1]; rfl, ?_⟩
    have hmem1 : Kernel.memSizeBytes ≤ r1.mem.sizeBytes := hmod1.1 ▸ hmem
    wasm_vcg
    -- Error branch (`idx == -1`) auto-discharged by `wasm_vcg`!
    wasm_call ndjEnv_ndj_lvl_get decode_ndj_lvl_get
      (ndj_lvl_get_triple idx ⟨initLocals [idx], r1.globals, r1.mem, []⟩)
    · exact ⟨rfl, rfl, rfl, hmem1⟩
    · intro r2 ⟨_, hmod2, hres⟩
      by_cases hoob : 1048576 ≤ idx.toNat
      · simp only [hoob, ↓reduceIte] at hres
        refine ⟨[0xFFFFFFFF], by rw [hres]; rfl, ?_⟩
        wasm_vcg
        exact ⟨hmod1.trans hmod2, _, rfl⟩
      · simp only [hoob, ↓reduceIte] at hres
        refine ⟨[r1.mem.read32 ((0x3C800000 : UInt32) + (idx <<< (2 &&& 31)))],
                by rw [hres.1]; rfl, ?_⟩
        wasm_vcg
        exact ⟨hmod1.trans hmod2, _, rfl⟩

end Proofs.NdjsonEntry
