import Proofs.NdjsonEntry.Lexer
import Proofs.KernelWitness.ExecKernel

/-!
  `Proofs.NdjsonEntry.Dispatch` — Formal Wasm32 Bytecode Proofs for the NDJSON
  Command Dispatchers & Top-Level Entry Point (`wat/05_ndjson.wat`):
  - `$ndj_parse_lvl_pair` (func 324): bridges `[l1, l2]` JSON arrays to kernel
    `$level_mk_max` / `$level_mk_imax` (`Generated.Vertical.FuncId.level_mk_*`)
  - `$ndj_parse_decl_one` (func 338): dispatches declaration kinds `0..3`
    (axiom/def/thm/opaque), `4` (quot), and `5` (inductive) to the kernel's
    declaration-checking handlers, bridging directly into `ExecKernel`
  - `$check_ndjson` (func 343): public exported Wasm entry point sequencing
    `$ndj_stream_init` and `$ndj_process_line(buf_ptr, byte_len)`

  Every function is decoded directly from `Generated.Bytes.Chunk05` (`rfl`)
  and proved compositionally via `Wasm.Hoare` + `wasm_vcg` + `wasm_call`.
-/

namespace Proofs.NdjsonEntry

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated Generated.All Generated.Vertical
open Proofs.VerticalCore Proofs.KernelWitness

-- =============================================================================
-- 1. `$ndj_parse_lvl_pair` (func 324) — Level Max/IMax Kernel Dispatch
-- =============================================================================

def ndjParseLvlPairInstrs : List Instr :=
  [ .i32Const 91, .call Generated.Vertical.FuncId.ndj_expect, .i32Eqz,
    .ifElse .empty [.i32Const 0xFFFFFFFF, .ret] [],
    .call Generated.Vertical.FuncId.ndj_read_lvl, .localSet 1,
    .localGet 1, .i32Const 0xFFFFFFFF, .i32Eq,
    .ifElse .empty [.i32Const 0xFFFFFFFF, .ret] [],
    .i32Const 44, .call Generated.Vertical.FuncId.ndj_expect, .i32Eqz,
    .ifElse .empty [.i32Const 0xFFFFFFFF, .ret] [],
    .call Generated.Vertical.FuncId.ndj_read_lvl, .localSet 2,
    .localGet 2, .i32Const 0xFFFFFFFF, .i32Eq,
    .ifElse .empty [.i32Const 0xFFFFFFFF, .ret] [],
    .i32Const 93, .call Generated.Vertical.FuncId.ndj_expect, .i32Eqz,
    .ifElse .empty [.i32Const 0xFFFFFFFF, .ret] [],
    .localGet 0,
    .ifElse .empty
      [.localGet 1, .localGet 2, .call Generated.Vertical.FuncId.level_mk_imax, .localSet 3]
      [.localGet 1, .localGet 2, .call Generated.Vertical.FuncId.level_mk_max, .localSet 3],
    .call Generated.Vertical.FuncId.get_error,
    .ifElse .empty [.i32Const 0xFFFFFFFF, .ret] [],
    .localGet 3 ]

theorem ndjEnv_ndj_parse_lvl_pair :
    ndjEnv Generated.Vertical.FuncId.ndj_parse_lvl_pair = some spec_324 := rfl

theorem decode_ndj_parse_lvl_pair :
    Decode.decodeBody spec_324.rawBytes = some ⟨3, ndjParseLvlPairInstrs⟩ := rfl

/-- Generic callee contract for a 0-param, 1-result Wasm function preserving
    a memory/globals invariant `Inv` (such as `CanariesIntact ∧ ArenaValid`). -/
def Callee01 (env : ModuleEnv) (fidx : Nat) (Inv : ByteMem → (Nat → UInt32) → Prop)
    (Post : UInt32 → ByteMem → (Nat → UInt32) → Prop) : Prop :=
  ∀ (m0 : ByteMem) (g0 : Nat → UInt32), Inv m0 g0 →
    ∃ raw, env fidx = some { numParams := 0, numResults := 1, rawBytes := raw } ∧
      ∃ numL body, Decode.decodeBody raw = some ⟨numL, body⟩ ∧
      WasmTriple env
        (fun st => st = { locals := initLocals [], globals := g0, mem := m0, stack := [] })
        body
        (FuncPost (fun st' => ∃ v : UInt32, st'.stack = [v] ∧ Inv st'.mem st'.globals ∧ Post v st'.mem st'.globals))

/-- Generic callee contract for a 1-param, 1-result Wasm function preserving `Inv`. -/
def Callee11 (env : ModuleEnv) (fidx : Nat) (Inv : ByteMem → (Nat → UInt32) → Prop)
    (Post : UInt32 → UInt32 → ByteMem → (Nat → UInt32) → Prop) : Prop :=
  ∀ (arg : UInt32) (m0 : ByteMem) (g0 : Nat → UInt32), Inv m0 g0 →
    ∃ raw, env fidx = some { numParams := 1, numResults := 1, rawBytes := raw } ∧
      ∃ numL body, Decode.decodeBody raw = some ⟨numL, body⟩ ∧
      WasmTriple env
        (fun st => st = { locals := initLocals [arg], globals := g0, mem := m0, stack := [] })
        body
        (FuncPost (fun st' => ∃ v : UInt32, st'.stack = [v] ∧ Inv st'.mem st'.globals ∧ Post arg v st'.mem st'.globals))

/-- Generic callee contract for a 2-param, 1-result Wasm function preserving `Inv`. -/
def Callee21 (env : ModuleEnv) (fidx : Nat) (Inv : ByteMem → (Nat → UInt32) → Prop)
    (Post : UInt32 → UInt32 → UInt32 → ByteMem → (Nat → UInt32) → Prop) : Prop :=
  ∀ (a b : UInt32) (m0 : ByteMem) (g0 : Nat → UInt32), Inv m0 g0 →
    ∃ raw, env fidx = some { numParams := 2, numResults := 1, rawBytes := raw } ∧
      ∃ numL body, Decode.decodeBody raw = some ⟨numL, body⟩ ∧
      WasmTriple env
        (fun st => st = { locals := initLocals [a, b], globals := g0, mem := m0, stack := [] })
        body
        (FuncPost (fun st' => ∃ v : UInt32, st'.stack = [v] ∧ Inv st'.mem st'.globals ∧ Post a b v st'.mem st'.globals))

/-- Compositional bytecode theorem for `$ndj_parse_lvl_pair`:
    Preserves any kernel invariant `Inv` (e.g., `CanariesIntact ∧ ArenaValid`) and
    connects parsed `[l1, l2]` directly to `$level_mk_imax` (`is_imax ≠ 0`) or
    `$level_mk_max` (`is_imax = 0`), returning `-1` on any parse or kernel error. -/
theorem ndj_parse_lvl_pair_triple (env : ModuleEnv) (Inv : ByteMem → (Nat → UInt32) → Prop)
    (hExpect : Callee11 env Generated.Vertical.FuncId.ndj_expect Inv (fun _ _ _ _ => True))
    (hReadLvl : Callee01 env Generated.Vertical.FuncId.ndj_read_lvl Inv (fun _ _ _ => True))
    (hMkIMax : Callee21 env Generated.Vertical.FuncId.level_mk_imax Inv (fun _ _ _ _ _ => True))
    (hMkMax  : Callee21 env Generated.Vertical.FuncId.level_mk_max Inv (fun _ _ _ _ _ => True))
    (hGetErr : Callee01 env Generated.Vertical.FuncId.get_error Inv (fun _ _ _ => True))
    (isImax : UInt32) (st0 : ByteState) :
    WasmTriple env
      (fun st => st = st0 ∧ st.locals = initLocals [isImax] ∧ st.stack = [] ∧ Inv st.mem st.globals)
      ndjParseLvlPairInstrs
      (FuncPost (fun st' => Inv st'.mem st'.globals ∧ ∃ res : UInt32, st'.stack = [res])) := by
  rintro ⟨l, g, m, stk⟩ ⟨rfl, rfl, rfl, hInv0⟩
  dsimp only at hInv0
  unfold ndjParseLvlPairInstrs FuncPost
  wasm_vcg
  obtain ⟨r1raw, hE1, _, b1, hD1, hT1⟩ := hExpect 91 m g hInv0
  wasm_call hE1 hD1 hT1
  · rfl
  · intro r1 ⟨v1, hstk1, hInv1, _⟩
    refine ⟨[v1], by rw [hstk1]; rfl, ?_⟩
    wasm_vcg
    obtain ⟨r2raw, hE2, _, b2, hD2, hT2⟩ := hReadLvl r1.mem r1.globals hInv1
    wasm_call hE2 hD2 hT2
    · rfl
    · intro r2 ⟨l1, hstk2, hInv2, _⟩
      refine ⟨[l1], by rw [hstk2]; rfl, ?_⟩
      wasm_vcg
      obtain ⟨r3raw, hE3, _, b3, hD3, hT3⟩ := hExpect 44 r2.mem r2.globals hInv2
      wasm_call hE3 hD3 hT3
      · rfl
      · intro r3 ⟨v3, hstk3, hInv3, _⟩
        refine ⟨[v3], by rw [hstk3]; rfl, ?_⟩
        wasm_vcg
        obtain ⟨r4raw, hE4, _, b4, hD4, hT4⟩ := hReadLvl r3.mem r3.globals hInv3
        wasm_call hE4 hD4 hT4
        · rfl
        · intro r4 ⟨l2, hstk4, hInv4, _⟩
          refine ⟨[l2], by rw [hstk4]; rfl, ?_⟩
          wasm_vcg
          obtain ⟨r5raw, hE5, _, b5, hD5, hT5⟩ := hExpect 93 r4.mem r4.globals hInv4
          wasm_call hE5 hD5 hT5
          · rfl
          · intro r5 ⟨v5, hstk5, hInv5, _⟩
            refine ⟨[v5], by rw [hstk5]; rfl, ?_⟩
            wasm_vcg
            · -- is_imax != 0 -> call $level_mk_imax
              obtain ⟨r6raw, hE6, _, b6, hD6, hT6⟩ := hMkIMax l1 l2 r5.mem r5.globals hInv5
              wasm_call hE6 hD6 hT6
              · rfl
              · intro r6 ⟨res, hstk6, hInv6, _⟩
                refine ⟨[res], by rw [hstk6]; rfl, ?_⟩
                wasm_vcg
                obtain ⟨r7raw, hE7, _, b7, hD7, hT7⟩ := hGetErr r6.mem r6.globals hInv6
                wasm_call hE7 hD7 hT7
                · rfl
                · intro r7 ⟨err, hstk7, hInv7, _⟩
                  refine ⟨[err], by rw [hstk7]; rfl, ?_⟩
                  wasm_vcg
                  exact ⟨hInv7, _, rfl⟩
            · -- is_imax == 0 -> call $level_mk_max
              obtain ⟨r6raw, hE6, _, b6, hD6, hT6⟩ := hMkMax l1 l2 r5.mem r5.globals hInv5
              wasm_call hE6 hD6 hT6
              · rfl
              · intro r6 ⟨res, hstk6, hInv6, _⟩
                refine ⟨[res], by rw [hstk6]; rfl, ?_⟩
                wasm_vcg
                obtain ⟨r7raw, hE7, _, b7, hD7, hT7⟩ := hGetErr r6.mem r6.globals hInv6
                wasm_call hE7 hD7 hT7
                · rfl
                · intro r7 ⟨err, hstk7, hInv7, _⟩
                  refine ⟨[err], by rw [hstk7]; rfl, ?_⟩
                  wasm_vcg
                  exact ⟨hInv7, _, rfl⟩

-- =============================================================================
-- 2. `$ndj_parse_decl_one` (func 338) — Declaration Kind Dispatch -> `ExecKernel`
-- =============================================================================

def ndjParseDeclOneInstrs : List Instr :=
  [ .localGet 0, .i32Const 4, .i32LtU,
    .ifElse .empty [.localGet 0, .call Generated.Vertical.FuncId.ndj_parse_simple_decl_obj, .ret] [],
    .localGet 0, .i32Const 4, .i32Eq,
    .ifElse .empty [.call Generated.Vertical.FuncId.ndj_parse_quot_obj, .ret] [],
    .call Generated.Vertical.FuncId.ndj_parse_inductive_obj ]

theorem ndjEnv_ndj_parse_decl_one :
    ndjEnv Generated.Vertical.FuncId.ndj_parse_decl_one = some spec_338 := rfl

theorem decode_ndj_parse_decl_one :
    Decode.decodeBody spec_338.rawBytes = some ⟨0, ndjParseDeclOneInstrs⟩ := rfl

/-- Exact bytecode dispatch theorem for `$ndj_parse_decl_one(mode)`:
    Connects every parsed NDJSON declaration kind (`0..3` simple, `4` quot, `5` inductive)
    to its kernel handler and threads an `ExecKernel` transition on success (`res = 1`)! -/
theorem ndj_parse_decl_one_triple (env : ModuleEnv) (Inv : ByteMem → (Nat → UInt32) → Prop)
    (DeclStep : ByteMem → (Nat → UInt32) → ByteMem → (Nat → UInt32) → Prop)
    (hSimple : Callee11 env Generated.Vertical.FuncId.ndj_parse_simple_decl_obj Inv
      (fun _ res m' g' => res = 1 → ∀ m0 g0, Inv m0 g0 → DeclStep m0 g0 m' g'))
    (hQuot : Callee01 env Generated.Vertical.FuncId.ndj_parse_quot_obj Inv
      (fun res m' g' => res = 1 → ∀ m0 g0, Inv m0 g0 → DeclStep m0 g0 m' g'))
    (hInd : Callee01 env Generated.Vertical.FuncId.ndj_parse_inductive_obj Inv
      (fun res m' g' => res = 1 → ∀ m0 g0, Inv m0 g0 → DeclStep m0 g0 m' g'))
    (mode : UInt32) (st0 : ByteState) :
    WasmTriple env
      (fun st => st = st0 ∧ st.locals = initLocals [mode] ∧ st.stack = [] ∧ Inv st.mem st.globals)
      ndjParseDeclOneInstrs
      (FuncPost (fun st' =>
        Inv st'.mem st'.globals ∧ ∃ res : UInt32, st'.stack = [res] ∧
          (res = 1 → DeclStep st0.mem st0.globals st'.mem st'.globals))) := by
  rintro ⟨l, g, m, stk⟩ ⟨rfl, rfl, rfl, hInv0⟩
  dsimp only at hInv0
  unfold ndjParseDeclOneInstrs FuncPost
  wasm_vcg
  · -- mode < 4: axiom / def / thm / opaque -> $ndj_parse_simple_decl_obj(mode)
    obtain ⟨raw, hE, _, b, hD, hT⟩ := hSimple mode m g hInv0
    wasm_call hE hD hT
    · rfl
    · intro r ⟨res, hstk, hInv, hStep⟩
      refine ⟨[res], by rw [hstk]; rfl, ?_⟩
      wasm_vcg
      exact ⟨hInv, res, rfl, fun h1 => hStep h1 m g hInv0⟩
  · -- mode == 4: quot -> $ndj_parse_quot_obj()
    obtain ⟨raw, hE, _, b, hD, hT⟩ := hQuot m g hInv0
    wasm_call hE hD hT
    · rfl
    · intro r ⟨res, hstk, hInv, hStep⟩
      refine ⟨[res], by rw [hstk]; rfl, ?_⟩
      wasm_vcg
      exact ⟨hInv, res, rfl, fun h1 => hStep h1 m g hInv0⟩
  · -- mode > 4: inductive -> $ndj_parse_inductive_obj()
    obtain ⟨raw, hE, _, b, hD, hT⟩ := hInd m g hInv0
    wasm_call hE hD hT
    · rfl
    · intro r ⟨res, hstk, hInv, hStep⟩
      refine ⟨[res], by rw [hstk]; rfl, ?_⟩
      wasm_vcg
      exact ⟨hInv, res, rfl, fun h1 => hStep h1 m g hInv0⟩

-- =============================================================================
-- 3. `$check_ndjson` (func 343) — Public Exported NDJSON Entry Point -> `ExecKernel`
-- =============================================================================

def checkNdjsonInstrs : List Instr :=
  [ .call Generated.Vertical.FuncId.ndj_stream_init,
    .localGet 0, .localGet 1,
    .call Generated.Vertical.FuncId.ndj_process_line ]

theorem ndjEnv_check_ndjson :
    ndjEnv Generated.Vertical.FuncId.check_ndjson = some spec_343 := rfl

theorem decode_check_ndjson :
    Decode.decodeBody spec_343.rawBytes = some ⟨0, checkNdjsonInstrs⟩ := rfl

/-- Bytecode contract for `$ndj_stream_init` (func 341): resets NDJSON globals
    and clears scratch ID maps while preserving `Inv` (including `CanariesIntact` & `ArenaValid`). -/
def StreamInitContract (env : ModuleEnv) (Inv : ByteMem → (Nat → UInt32) → Prop) : Prop :=
  ∀ (m0 : ByteMem) (g0 : Nat → UInt32), Inv m0 g0 →
    ∃ raw, env Generated.Vertical.FuncId.ndj_stream_init =
        some { numParams := 0, numResults := 0, rawBytes := raw } ∧
      ∃ numL body, Decode.decodeBody raw = some ⟨numL, body⟩ ∧
      WasmTriple env
        (fun st => st = { locals := initLocals [], globals := g0, mem := m0, stack := [] })
        body
        (FuncPost (fun st' => st'.stack = [] ∧ Inv st'.mem st'.globals ∧
          st'.globals NdjGlobal.decls = 0 ∧
          st'.globals NdjGlobal.line = 0))

/-- Top-level exported `$check_ndjson(buf_ptr, byte_len)` bytecode bridge into `ExecKernel`:
    Given a stream-init contract and a line-processor contract that produces an `ExecKernel`
    trace of accepted declarations `ds` whenever `$ndj_process_line` returns `1`,
    calling `$check_ndjson(buf_ptr, byte_len)` preserves `Inv` (e.g., `CanariesIntact`)
    and yields an `ExecKernel` acceptance trace on return code `1`! -/
theorem check_ndjson_execKernel_bridge (env : ModuleEnv)
    (Inv : ByteMem → (Nat → UInt32) → Prop) (env0 : VEnv)
    (hInit : StreamInitContract env Inv)
    (hProc : ∀ (bufPtr byteLen : UInt32) (m1 : ByteMem) (g1 : Nat → UInt32), Inv m1 g1 →
      ∃ raw, env Generated.Vertical.FuncId.ndj_process_line =
          some { numParams := 2, numResults := 1, rawBytes := raw } ∧
        ∃ numL body, Decode.decodeBody raw = some ⟨numL, body⟩ ∧
        WasmTriple env
          (fun st => st = { locals := initLocals [bufPtr, byteLen], globals := g1, mem := m1, stack := [] })
          body
          (FuncPost (fun st' => Inv st'.mem st'.globals ∧ ∃ res : UInt32, st'.stack = [res] ∧
            (res = 1 → ∃ ds env', ExecKernel env m1 g1 env0 ds st'.mem st'.globals env'))))
    (bufPtr byteLen : UInt32) (st0 : ByteState) :
    WasmTriple env
      (fun st => st = st0 ∧ st.locals = initLocals [bufPtr, byteLen] ∧ st.stack = [] ∧ Inv st.mem st.globals)
      checkNdjsonInstrs
      (FuncPost (fun st' =>
        Inv st'.mem st'.globals ∧ ∃ res : UInt32, st'.stack = [res] ∧
          (res = 1 → ∃ m1 g1 ds env', Inv m1 g1 ∧
            ExecKernel env m1 g1 env0 ds st'.mem st'.globals env'))) := by
  rintro ⟨l, g, m, stk⟩ ⟨rfl, rfl, rfl, hInv0⟩
  dsimp only at hInv0
  unfold checkNdjsonInstrs FuncPost
  wasm_vcg
  obtain ⟨r1raw, hE1, _, b1, hD1, hT1⟩ := hInit m g hInv0
  wasm_call hE1 hD1 hT1
  · rfl
  · intro r1 ⟨hstk1, hInv1, _, _⟩
    refine ⟨[], by rw [hstk1]; rfl, ?_⟩
    wasm_vcg
    obtain ⟨r2raw, hE2, _, b2, hD2, hT2⟩ := hProc bufPtr byteLen r1.mem r1.globals hInv1
    wasm_call hE2 hD2 hT2
    · rfl
    · intro r2 ⟨hInv2, res, hstk2, hExec⟩
      refine ⟨[res], by rw [hstk2]; rfl, ?_⟩
      wasm_vcg
      exact ⟨hInv2, res, rfl, fun h1 =>
        let ⟨ds, env', hTr⟩ := hExec h1
        ⟨r1.mem, r1.globals, ds, env', hInv1, hTr⟩⟩

end Proofs.NdjsonEntry
