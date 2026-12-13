import Proofs.NdjsonEntry.Dispatch

/-!
  `Proofs.NdjsonEntry.ParseDecl` — Wave 24 (`E5`): Soundness of NDJSON
  Declaration-Field Parsing, ID-Map Resolution against `ArenaValid`,
  `$add_{axiom,def,thm,opaque}` Bytecode Refinement to `$chk_add_decl`, and
  `$ndj_parse_decl` (`spec_339`, 113 B) Array/Object Dispatch.

  Every function is decoded directly from `Generated.Bytes.Chunk04`/`Chunk06` (`rfl`)
  using `Generated.Vertical.FuncId.*`.
-/

namespace Proofs.NdjsonEntry

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated Generated.All Generated.Vertical Proofs.VerticalCore

-- =============================================================================
-- 1. NDJSON ID-Map Slot Addressing & `NdjIdMapsValid` against `ArenaValid`
-- =============================================================================

/-- Byte address of level map entry `idx` (`idx < 1048576`). -/
def ndjLvlSlotAddr (idx : UInt32) : UInt32 :=
  (0x3C800000 : UInt32) + (idx <<< (2 &&& 31))

/-- Byte address of name map entry `idx` (`idx < 4194304`). -/
def ndjNameSlotAddr (idx : UInt32) : UInt32 :=
  if idx.toNat < 2097152 then
    (idx <<< (2 &&& 31)) + (0x3C000000 : UInt32)
  else
    ((idx - 2097152) <<< (2 &&& 31)) + (0x40400000 : UInt32)

/-- Byte address of expr map entry `idx` (`idx < 48234495`). -/
def ndjExprSlotAddr (idx : UInt32) : UInt32 :=
  if idx.toNat < 33554431 then
    (idx <<< (2 &&& 31)) + (0x54000000 : UInt32)
  else
    ((idx - 33554431) <<< (2 &&& 31)) + (0x3CC00000 : UInt32)

/-- Soundness invariant linking the NDJSON scratch ID maps in linear memory `m`
    to the kernel's semantic `ArenaValid m g env []`:
    - Every non-sentinel level map entry is a valid level (`A.lvlValid`),
    - Every non-zero expr map entry is a valid expression (`A.exprValid`),
    - Every non-sentinel name map entry is a valid name ID (`< 2097151`). -/
structure NdjIdMapsValid {m : ByteMem} {g : Nat → UInt32} {env : VEnv}
    (A : ArenaValid m g env []) : Prop where
  lvlMapSound : ∀ idx : UInt32, idx.toNat < 1048576 →
    let v := m.read32 (ndjLvlSlotAddr idx)
    v ≠ 0xFFFFFFFF → A.lvlValid v
  exprMapSound : ∀ idx : UInt32, idx.toNat < 48234495 →
    let v := m.read32 (ndjExprSlotAddr idx)
    v ≠ 0 → A.exprValid v
  nameMapSound : ∀ idx : UInt32, idx.toNat < 4194304 →
    let v := m.read32 (ndjNameSlotAddr idx)
    v ≠ 0xFFFFFFFF → v.toNat < 2097151

-- =============================================================================
-- 2. Real-Bytecode ID-Map Resolution Soundness against `ArenaValid`
-- =============================================================================

private theorem u32_lt_of_dec_true {a b : UInt32} (h : decide (a < b) = true) :
    a.toNat < b.toNat := UInt32.lt_iff_toNat_lt.mp (of_decide_eq_true h)

private theorem u32_le_of_dec_true {a b : UInt32} (h : decide (a ≤ b) = true) :
    a.toNat ≤ b.toNat := UInt32.le_iff_toNat_le.mp (of_decide_eq_true h)

private theorem u32_le_of_dec_lt_false {a b : UInt32} (h : decide (a < b) = false) :
    b.toNat ≤ a.toNat := by
  have h1 : ¬ a < b := of_decide_eq_false h; rw [UInt32.lt_iff_toNat_lt] at h1; omega

private theorem u32_lt_of_dec_le_false {a b : UInt32} (h : decide (b ≤ a) = false) :
    a.toNat < b.toNat := by
  have h1 : ¬ b ≤ a := of_decide_eq_false h; rw [UInt32.le_iff_toNat_le] at h1; omega

private theorem shl2_eq (x : UInt32) (hx : x.toNat < 2 ^ 30) :
    (x <<< (2 &&& 31)).toNat = x.toNat * 4 := by
  rw [UInt32.toNat_shiftLeft]; have h2 : ((2 : UInt32) &&& 31).toNat % 32 = 2 := by decide
  rw [h2]; omega

private theorem sub_shl2_eq (x c : UInt32) (hlo : c.toNat ≤ x.toNat) (hhi : x.toNat - c.toNat < 2 ^ 30) :
    ((x - c) <<< (2 &&& 31)).toNat = (x.toNat - c.toNat) * 4 := by
  have hsub : (x - c).toNat = x.toNat - c.toNat :=
    UInt32.toNat_sub_of_le x c (UInt32.le_iff_toNat_le.mpr hlo)
  rw [UInt32.toNat_shiftLeft, hsub]; have h2 : ((2 : UInt32) &&& 31).toNat % 32 = 2 := by decide
  rw [h2]; omega

/-- Exact functional `WasmTriple` for `$ndj_expr_get` (`spec_300`):
    reads `ndjExprSlotAddr idx` (checking both segments and `v = 0`), modifies only
    `NdjWriteRegion`/`NdjGlobals`, and returns `[0]` on error or `[v]` with `v ≠ 0`
    and `v = st0.mem.read32 (ndjExprSlotAddr idx)`. -/
theorem ndj_expr_get_triple (idx : UInt32) (st0 : ByteState) :
    WasmTriple ndjEnv
      (fun st => st = st0 ∧ st.locals = initLocals [idx] ∧
                 st.stack = [] ∧ Kernel.memSizeBytes ≤ st.mem.sizeBytes)
      ndjExprGetInstrs
      (FuncPost (fun st' =>
        st'.globals = st0.globals ∧
        Modifies NdjWriteRegion NdjGlobals st0 st' ∧
        ∃ v : UInt32, st'.stack = [v] ∧
          (v ≠ 0 → idx.toNat < 48234495 ∧ v = st0.mem.read32 (ndjExprSlotAddr idx) ∧ st'.mem = st0.mem))) := by
  rintro ⟨l, g, m, stk⟩ ⟨rfl, rfl, rfl, hmem⟩
  dsimp only at hmem
  unfold ndjExprGetInstrs FuncPost
  have h12 : 12 ≤ m.sizeBytes := Nat.le_trans (by decide) hmem
  have hc1 : (33554431 : UInt32).toNat = 33554431 := by decide
  have hc2 : (48234495 : UInt32).toNat = 48234495 := by decide
  have hb0 : (0x54000000 : UInt32).toNat = 0x54000000 := by decide
  have hb1 : (0x3CC00000 : UInt32).toNat = 0x3CC00000 := by decide
  wasm_vcg
  · rename_i hlt0
    have hlt : idx.toNat < 33554431 := by have := u32_lt_of_dec_true hlt0; omega
    have hsh := shl2_eq idx (by omega); unfold Kernel.memSizeBytes at hmem; omega
  · rename_i hlt0 hzero
    wasm_call ndjEnv_set_error decode_vertical_set_error
      (Proofs.VCGDemo.set_error_triple ndjEnv 12 206 idx ⟨initLocals [12, 206, idx], g, m, []⟩)
    · exact ⟨rfl, rfl, rfl, h12⟩
    · intro resSt ⟨_, hg, hmod, _, _⟩
      refine ⟨[], rfl, ?_⟩
      wasm_vcg
      exact ⟨hg, modifies_error_to_ndj hmod, 0, rfl, fun h => absurd rfl h⟩
  · rename_i hlt0 hnz
    have hlt : idx.toNat < 33554431 := by have := u32_lt_of_dec_true hlt0; omega
    refine ⟨modifies_same_mem_globals, _, rfl, ?_⟩
    intro _; exact ⟨by omega, by simp [ndjExprSlotAddr, hlt]⟩
  · rename_i hlt0
    have hlt : idx.toNat < 33554431 := by have := u32_lt_of_dec_true hlt0; omega
    have hsh := shl2_eq idx (by omega); omega
  · rename_i hge0 hoob
    wasm_call ndjEnv_set_error decode_vertical_set_error
      (Proofs.VCGDemo.set_error_triple ndjEnv 12 205 idx ⟨initLocals [12, 205, idx], g, m, []⟩)
    · exact ⟨rfl, rfl, rfl, h12⟩
    · intro resSt ⟨_, hg, hmod, _, _⟩
      refine ⟨[], rfl, ?_⟩
      wasm_vcg
      exact ⟨hg, modifies_error_to_ndj hmod, 0, rfl, fun h => absurd rfl h⟩
  · rename_i hge0 hlt1
    have hlo : 33554431 ≤ idx.toNat := by have := u32_le_of_dec_lt_false hge0; omega
    have hhi : idx.toNat < 48234495 := by have := u32_lt_of_dec_le_false hlt1; omega
    have hsh := sub_shl2_eq idx 33554431 (by omega) (by omega); unfold Kernel.memSizeBytes at hmem; omega
  · rename_i hge0 hlt1 hzero
    wasm_call ndjEnv_set_error decode_vertical_set_error
      (Proofs.VCGDemo.set_error_triple ndjEnv 12 206 idx ⟨initLocals [12, 206, idx], g, m, []⟩)
    · exact ⟨rfl, rfl, rfl, h12⟩
    · intro resSt ⟨_, hg, hmod, _, _⟩
      refine ⟨[], rfl, ?_⟩
      wasm_vcg
      exact ⟨hg, modifies_error_to_ndj hmod, 0, rfl, fun h => absurd rfl h⟩
  · rename_i hge0 hlt1 hnz
    have hlo : 33554431 ≤ idx.toNat := by have := u32_le_of_dec_lt_false hge0; omega
    have hhi : idx.toNat < 48234495 := by have := u32_lt_of_dec_le_false hlt1; omega
    refine ⟨modifies_same_mem_globals, _, rfl, ?_⟩
    intro _; exact ⟨hhi, by simp [ndjExprSlotAddr, Nat.not_lt.mpr hlo]⟩
  · rename_i hge0 hlt1
    have hlo : 33554431 ≤ idx.toNat := by have := u32_le_of_dec_lt_false hge0; omega
    have hhi : idx.toNat < 48234495 := by have := u32_lt_of_dec_le_false hlt1; omega
    have hsh := sub_shl2_eq idx 33554431 (by omega) (by omega); omega

/-- **Level ID-Map Resolution Soundness (`$ndj_lvl_get` → `ArenaValid.lvlValid`)**:
    Under `NdjIdMapsValid A`, any non-sentinel return value of real Wasm32 `$ndj_lvl_get`
    (`spec_298`) satisfies `A.lvlValid v`, while preserving `CanariesIntact` and `ArenaValid`. -/
theorem ndj_lvl_get_resolves_arenaValid {env : VEnv}
    {st0 : ByteState} (A : ArenaValid st0.mem st0.globals env [])
    (hMaps : NdjIdMapsValid A) (hCan : CanariesIntact st0) (idx : UInt32) :
    WasmTriple ndjEnv
      (fun st => st = st0 ∧ st.locals = initLocals [idx] ∧ st.stack = [])
      ndjLvlGetInstrs
      (FuncPost (fun st' =>
        CanariesIntact st' ∧
        Nonempty (ArenaValid st'.mem st'.globals env []) ∧
        ∃ v : UInt32, st'.stack = [v] ∧ (v ≠ 0xFFFFFFFF → A.lvlValid v))) := by
  rintro st ⟨rfl, hloc, hstk⟩
  refine wp_conseq (ndj_lvl_get_triple idx st st ⟨rfl, hloc, hstk, A.mem_size⟩) ?_
  rintro c st' ⟨hc, hg, hmod, hres⟩
  refine ⟨hc, canariesIntact_of_modifies_ndj hmod hCan, ⟨arenaValid_of_modifies_ndj hmod A⟩, ?_⟩
  by_cases hoob : 1048576 ≤ idx.toNat
  · simp only [hoob, ↓reduceIte] at hres
    exact ⟨0xFFFFFFFF, hres, fun h => absurd rfl h⟩
  · simp only [hoob, ↓reduceIte] at hres
    exact ⟨st.mem.read32 (ndjLvlSlotAddr idx), hres.1, hMaps.lvlMapSound idx (by omega)⟩

/-- **Expr ID-Map Resolution Soundness (`$ndj_expr_get` → `ArenaValid.exprValid`)**:
    Under `NdjIdMapsValid A`, any non-zero return value of real Wasm32 `$ndj_expr_get`
    (`spec_300`) satisfies `A.exprValid v`, while preserving `CanariesIntact` and `ArenaValid`. -/
theorem ndj_expr_get_resolves_arenaValid {env : VEnv}
    {st0 : ByteState} (A : ArenaValid st0.mem st0.globals env [])
    (hMaps : NdjIdMapsValid A) (hCan : CanariesIntact st0) (idx : UInt32) :
    WasmTriple ndjEnv
      (fun st => st = st0 ∧ st.locals = initLocals [idx] ∧ st.stack = [])
      ndjExprGetInstrs
      (FuncPost (fun st' =>
        CanariesIntact st' ∧
        Nonempty (ArenaValid st'.mem st'.globals env []) ∧
        ∃ v : UInt32, st'.stack = [v] ∧ (v ≠ 0 → A.exprValid v))) := by
  rintro st ⟨rfl, hloc, hstk⟩
  refine wp_conseq (ndj_expr_get_triple idx st st ⟨rfl, hloc, hstk, A.mem_size⟩) ?_
  rintro c st' ⟨hc, _, hmod, v, hstk', hv⟩
  refine ⟨hc, canariesIntact_of_modifies_ndj hmod hCan, ⟨arenaValid_of_modifies_ndj hmod A⟩,
    v, hstk', fun hnz => ?_⟩
  obtain ⟨hlt, rfl, _⟩ := hv hnz
  exact hMaps.exprMapSound idx hlt hnz

-- =============================================================================
-- 3. Exact Real-Bytecode Refinement: `$add_{axiom,def,thm,opaque}` → `$chk_add_decl`
-- =============================================================================

def addAxiomWrapperInstrs : List Instr :=
  [ .i32Const 1, .localGet 0, .localGet 1, .localGet 2, .localGet 3,
    .i32Const 0, .i32Const 0, .i32Const 0, .call FuncId.chk_add_decl ]

def addDefWrapperInstrs : List Instr :=
  [ .i32Const 2, .localGet 0, .localGet 1, .localGet 2, .localGet 3,
    .localGet 4, .localGet 5, .i32Const 0, .call FuncId.chk_add_decl ]

def addThmWrapperInstrs : List Instr :=
  [ .i32Const 3, .localGet 0, .localGet 1, .localGet 2, .localGet 3,
    .localGet 4, .i32Const 0, .i32Const 1, .call FuncId.chk_add_decl ]

def addOpaqueWrapperInstrs : List Instr :=
  [ .i32Const 4, .localGet 0, .localGet 1, .localGet 2, .localGet 3,
    .localGet 4, .i32Const 0, .i32Const 0, .call FuncId.chk_add_decl ]

theorem decode_spec_249_add_axiom : Decode.decodeBody spec_249.rawBytes = some ⟨0, addAxiomWrapperInstrs⟩ := rfl
theorem decode_spec_250_add_def   : Decode.decodeBody spec_250.rawBytes = some ⟨0, addDefWrapperInstrs⟩ := rfl
theorem decode_spec_251_add_thm   : Decode.decodeBody spec_251.rawBytes = some ⟨0, addThmWrapperInstrs⟩ := rfl
theorem decode_spec_252_add_opaque : Decode.decodeBody spec_252.rawBytes = some ⟨0, addOpaqueWrapperInstrs⟩ := rfl

/-- Generic callee contract for `$chk_add_decl` (`FuncId.chk_add_decl`). -/
def ChkAddDeclContract (env : ModuleEnv) (Pre : List UInt32 → ByteMem → (Nat → UInt32) → Prop)
    (Post : List UInt32 → UInt32 → ByteMem → (Nat → UInt32) → ByteMem → (Nat → UInt32) → Prop) : Prop :=
  ∀ (args : List UInt32) (m0 : ByteMem) (g0 : Nat → UInt32),
    args.length = 8 → Pre args m0 g0 →
    ∃ raw, env FuncId.chk_add_decl = some { numParams := 8, numResults := 1, rawBytes := raw } ∧
      ∃ numL body, Decode.decodeBody raw = some ⟨numL, body⟩ ∧
      WasmTriple env
        (fun st => st = { locals := initLocals args, globals := g0, mem := m0, stack := [] })
        body
        (FuncPost (fun st' => ∃ r : UInt32, st'.stack = [r] ∧ Post args r m0 g0 st'.mem st'.globals))

/-- `$add_axiom` (`spec_249`, 21 B) refines `$chk_add_decl(1, name, lpOff, lpLen, ty, 0, 0, 0)`. -/
theorem add_axiom_refines_chk_add_decl (env : ModuleEnv) {Pre Post}
    (hChk : ChkAddDeclContract env Pre Post)
    (name lpOff lpLen ty : UInt32) (st0 : ByteState) :
    WasmTriple env
      (fun st => st = st0 ∧ st.locals = initLocals [name, lpOff, lpLen, ty] ∧ st.stack = [] ∧
                 Pre [1, name, lpOff, lpLen, ty, 0, 0, 0] st.mem st.globals)
      addAxiomWrapperInstrs
      (FuncPost (fun st' => ∃ r : UInt32, st'.stack = [r] ∧
        Post [1, name, lpOff, lpLen, ty, 0, 0, 0] r st0.mem st0.globals st'.mem st'.globals)) := by
  rintro ⟨l, g, m, stk⟩ ⟨rfl, rfl, rfl, hPre⟩
  dsimp only at hPre
  unfold addAxiomWrapperInstrs FuncPost
  wasm_vcg
  obtain ⟨raw, hE, _, b, hD, hT⟩ := hChk [1, name, lpOff, lpLen, ty, 0, 0, 0] m g rfl hPre
  wasm_call hE hD hT
  · rfl
  · intro r ⟨res, hstk, hPost⟩
    refine ⟨[res], by rw [hstk]; rfl, ?_⟩
    wasm_vcg; exact ⟨res, rfl, hPost⟩

/-- `$add_def` (`spec_250`, 21 B) refines `$chk_add_decl(2, name, lpOff, lpLen, ty, val, hints, 0)`. -/
theorem add_def_refines_chk_add_decl (env : ModuleEnv) {Pre Post}
    (hChk : ChkAddDeclContract env Pre Post)
    (name lpOff lpLen ty val hints : UInt32) (st0 : ByteState) :
    WasmTriple env
      (fun st => st = st0 ∧ st.locals = initLocals [name, lpOff, lpLen, ty, val, hints] ∧ st.stack = [] ∧
                 Pre [2, name, lpOff, lpLen, ty, val, hints, 0] st.mem st.globals)
      addDefWrapperInstrs
      (FuncPost (fun st' => ∃ r : UInt32, st'.stack = [r] ∧
        Post [2, name, lpOff, lpLen, ty, val, hints, 0] r st0.mem st0.globals st'.mem st'.globals)) := by
  rintro ⟨l, g, m, stk⟩ ⟨rfl, rfl, rfl, hPre⟩
  dsimp only at hPre
  unfold addDefWrapperInstrs FuncPost
  wasm_vcg
  obtain ⟨raw, hE, _, b, hD, hT⟩ := hChk [2, name, lpOff, lpLen, ty, val, hints, 0] m g rfl hPre
  wasm_call hE hD hT
  · rfl
  · intro r ⟨res, hstk, hPost⟩
    refine ⟨[res], by rw [hstk]; rfl, ?_⟩
    wasm_vcg; exact ⟨res, rfl, hPost⟩

/-- `$add_thm` (`spec_251`, 21 B) refines `$chk_add_decl(3, name, lpOff, lpLen, ty, val, 0, 1)`. -/
theorem add_thm_refines_chk_add_decl (env : ModuleEnv) {Pre Post}
    (hChk : ChkAddDeclContract env Pre Post)
    (name lpOff lpLen ty val : UInt32) (st0 : ByteState) :
    WasmTriple env
      (fun st => st = st0 ∧ st.locals = initLocals [name, lpOff, lpLen, ty, val] ∧ st.stack = [] ∧
                 Pre [3, name, lpOff, lpLen, ty, val, 0, 1] st.mem st.globals)
      addThmWrapperInstrs
      (FuncPost (fun st' => ∃ r : UInt32, st'.stack = [r] ∧
        Post [3, name, lpOff, lpLen, ty, val, 0, 1] r st0.mem st0.globals st'.mem st'.globals)) := by
  rintro ⟨l, g, m, stk⟩ ⟨rfl, rfl, rfl, hPre⟩
  dsimp only at hPre
  unfold addThmWrapperInstrs FuncPost
  wasm_vcg
  obtain ⟨raw, hE, _, b, hD, hT⟩ := hChk [3, name, lpOff, lpLen, ty, val, 0, 1] m g rfl hPre
  wasm_call hE hD hT
  · rfl
  · intro r ⟨res, hstk, hPost⟩
    refine ⟨[res], by rw [hstk]; rfl, ?_⟩
    wasm_vcg; exact ⟨res, rfl, hPost⟩

/-- `$add_opaque` (`spec_252`, 21 B) refines `$chk_add_decl(4, name, lpOff, lpLen, ty, val, 0, 0)`. -/
theorem add_opaque_refines_chk_add_decl (env : ModuleEnv) {Pre Post}
    (hChk : ChkAddDeclContract env Pre Post)
    (name lpOff lpLen ty val : UInt32) (st0 : ByteState) :
    WasmTriple env
      (fun st => st = st0 ∧ st.locals = initLocals [name, lpOff, lpLen, ty, val] ∧ st.stack = [] ∧
                 Pre [4, name, lpOff, lpLen, ty, val, 0, 0] st.mem st.globals)
      addOpaqueWrapperInstrs
      (FuncPost (fun st' => ∃ r : UInt32, st'.stack = [r] ∧
        Post [4, name, lpOff, lpLen, ty, val, 0, 0] r st0.mem st0.globals st'.mem st'.globals)) := by
  rintro ⟨l, g, m, stk⟩ ⟨rfl, rfl, rfl, hPre⟩
  dsimp only at hPre
  unfold addOpaqueWrapperInstrs FuncPost
  wasm_vcg
  obtain ⟨raw, hE, _, b, hD, hT⟩ := hChk [4, name, lpOff, lpLen, ty, val, 0, 0] m g rfl hPre
  wasm_call hE hD hT
  · rfl
  · intro r ⟨res, hstk, hPost⟩
    refine ⟨[res], by rw [hstk]; rfl, ?_⟩
    wasm_vcg; exact ⟨res, rfl, hPost⟩

-- =============================================================================
-- 4. Real-Bytecode `$ndj_parse_decl` (`spec_339`, 113 B) Single-Object Dispatch
-- =============================================================================

/-- Exact decoded AST of `$ndj_parse_decl` (`spec_339`, 113 bytes):
    handles both single JSON objects (`{...}`) and v3.0 arrays (`[{...}, ...]`). -/
def ndjParseDeclInstrs : List Instr :=
  [ .call FuncId.ndj_peek, .localSet 1,
    .localGet 1, .i32Const 91, .i32Eq,
    .ifElse .empty [
      .globalGet NdjGlobal.pos, .i32Const 1, .i32Add, .globalSet NdjGlobal.pos,
      .call FuncId.ndj_peek, .i32Const 93, .i32Eq,
      .ifElse .empty [
        .globalGet NdjGlobal.pos, .i32Const 1, .i32Add, .globalSet NdjGlobal.pos,
        .i32Const 1, .ret
      ] [],
      .loop .empty [
        .localGet 0, .call FuncId.ndj_parse_decl_one, .i32Eqz,
        .ifElse .empty [.i32Const 0, .ret] [],
        .call FuncId.ndj_peek, .localSet 1,
        .localGet 1, .i32Const 44, .i32Eq,
        .ifElse .empty [
          .globalGet NdjGlobal.pos, .i32Const 1, .i32Add, .globalSet NdjGlobal.pos,
          .br 1
        ] [],
        .localGet 1, .i32Const 93, .i32Eq,
        .ifElse .empty [
          .globalGet NdjGlobal.pos, .i32Const 1, .i32Add, .globalSet NdjGlobal.pos,
          .i32Const 1, .ret
        ] [],
        .i32Const 269, .call FuncId.ndj_err, .ret
      ]
    ] [],
    .localGet 0, .call FuncId.ndj_parse_decl_one ]

theorem ndjEnv_ndj_parse_decl : ndjEnv FuncId.ndj_parse_decl = some spec_339 := rfl
theorem decode_ndj_parse_decl : Decode.decodeBody spec_339.rawBytes = some ⟨1, ndjParseDeclInstrs⟩ := rfl

/-- Relational callee contract for a 0-param, 1-result Wasm function:
    `Post m0 g0 v m' g'` ties the output `(v, m', g')` to the actual input `(m0, g0)`. -/
def Callee01Rel (env : ModuleEnv) (fidx : Nat) (Inv : ByteMem → (Nat → UInt32) → Prop)
    (Post : ByteMem → (Nat → UInt32) → UInt32 → ByteMem → (Nat → UInt32) → Prop) : Prop :=
  ∀ (m0 : ByteMem) (g0 : Nat → UInt32), Inv m0 g0 →
    ∃ raw, env fidx = some { numParams := 0, numResults := 1, rawBytes := raw } ∧
      ∃ numL body, Decode.decodeBody raw = some ⟨numL, body⟩ ∧
      WasmTriple env
        (fun st => st = { locals := initLocals [], globals := g0, mem := m0, stack := [] })
        body
        (FuncPost (fun st' => ∃ v : UInt32, st'.stack = [v] ∧ Inv st'.mem st'.globals ∧
          Post m0 g0 v st'.mem st'.globals))

/-- Relational callee contract for a 1-param, 1-result Wasm function:
    `Post arg m0 g0 v m' g'` ties the output `(v, m', g')` to the actual input `(arg, m0, g0)`. -/
def Callee11Rel (env : ModuleEnv) (fidx : Nat) (Inv : ByteMem → (Nat → UInt32) → Prop)
    (Post : UInt32 → ByteMem → (Nat → UInt32) → UInt32 → ByteMem → (Nat → UInt32) → Prop) : Prop :=
  ∀ (arg : UInt32) (m0 : ByteMem) (g0 : Nat → UInt32), Inv m0 g0 →
    ∃ raw, env fidx = some { numParams := 1, numResults := 1, rawBytes := raw } ∧
      ∃ numL body, Decode.decodeBody raw = some ⟨numL, body⟩ ∧
      WasmTriple env
        (fun st => st = { locals := initLocals [arg], globals := g0, mem := m0, stack := [] })
        body
        (FuncPost (fun st' => ∃ v : UInt32, st'.stack = [v] ∧ Inv st'.mem st'.globals ∧
          Post arg m0 g0 v st'.mem st'.globals))

/-- **Real-Bytecode Soundness of `$ndj_parse_decl` (`spec_339`, 113 B) on Object Declarations**:
    When `$ndj_peek` returns a non-`'['` byte (`c ≠ 91`, e.g., `'{' = 123`), preserves input
    memory (`m' = m0`), and satisfies `PeekStep m0 g0 m' g'`, `$ndj_parse_decl(mode)` dispatches
    directly to `$ndj_parse_decl_one(mode)`, preserving `Inv` and threading `DeclStep` on
    success (`res = 1`)! -/
theorem ndj_parse_decl_obj_triple (env : ModuleEnv) (Inv : ByteMem → (Nat → UInt32) → Prop)
    (PeekStep DeclStep : ByteMem → (Nat → UInt32) → ByteMem → (Nat → UInt32) → Prop)
    (hComp : ∀ m0 g0 m1 g1 m2 g2, PeekStep m0 g0 m1 g1 → DeclStep m1 g1 m2 g2 → DeclStep m0 g0 m2 g2)
    (hPeekObj : Callee01Rel env FuncId.ndj_peek Inv
      (fun m0 g0 c m' g' => c ≠ 91 ∧ m' = m0 ∧ PeekStep m0 g0 m' g'))
    (hOne : Callee11Rel env FuncId.ndj_parse_decl_one Inv
      (fun _ m1 g1 res m' g' => res = 1 → DeclStep m1 g1 m' g'))
    (mode : UInt32) (st0 : ByteState) :
    WasmTriple env
      (fun st => st = st0 ∧ st.locals = initLocals [mode] ∧ st.stack = [] ∧ Inv st.mem st.globals)
      ndjParseDeclInstrs
      (FuncPost (fun st' =>
        Inv st'.mem st'.globals ∧ ∃ res : UInt32, st'.stack = [res] ∧
          (res = 1 → DeclStep st0.mem st0.globals st'.mem st'.globals))) := by
  rintro ⟨l, g, m, stk⟩ ⟨rfl, rfl, rfl, hInv0⟩
  dsimp only at hInv0
  unfold ndjParseDeclInstrs FuncPost
  obtain ⟨r1, hE1, _, b1, hD1, hT1⟩ := hPeekObj m g hInv0
  wasm_call hE1 hD1 hT1
  · rfl
  · intro s1 ⟨c, hstk1, hInv1, hcNe, _, hPeekStep⟩
    refine ⟨[c], by rw [hstk1]; rfl, ?_⟩
    wasm_vcg
    · rename_i heq
      have : c = 91 := by simpa using heq
      exact absurd this hcNe
    · obtain ⟨r2, hE2, _, b2, hD2, hT2⟩ := hOne mode s1.mem s1.globals hInv1
      wasm_call hE2 hD2 hT2
      · rfl
      · intro s2 ⟨res, hstk2, hInv2, hStep⟩
        refine ⟨[res], by rw [hstk2]; rfl, ?_⟩
        wasm_vcg
        exact ⟨hInv2, res, rfl, fun h1 => hComp m g s1.mem s1.globals s2.mem s2.globals hPeekStep (hStep h1)⟩

-- =============================================================================
-- 5. Parsed Core DTT Declaration Record (`ParsedCoreDecl`) Validation
-- =============================================================================

/-- Decoded declaration fields extracted by `$ndj_parse_simple_decl_obj(kind)`
    (`kind ∈ {0 (axiom), 1 (def), 2 (thm), 3 (opaque)}`). -/
structure ParsedCoreDecl where
  ndjKind : UInt32
  nameIdx : UInt32
  typeIdx : UInt32
  valIdx  : UInt32
  hints   : UInt32
  hKind   : ndjKind = 0 ∨ ndjKind = 1 ∨ ndjKind = 2
  hNameB  : nameIdx.toNat < 4194304
  hTypeB  : typeIdx.toNat < 48234495
  hValB   : ndjKind ≠ 0 → valIdx.toNat < 48234495

/-- Maps NDJSON simple-decl kind (`0..2`) to `$chk_add_decl` kind (`1..3`). -/
def ParsedCoreDecl.chkKind (p : ParsedCoreDecl) : UInt32 := p.ndjKind + 1

/-- Maps NDJSON simple-decl kind (`0..2`) to `$chk_add_decl` `reqProp` flag (`1` iff `thm`). -/
def ParsedCoreDecl.reqProp (p : ParsedCoreDecl) : UInt32 := if p.ndjKind == 2 then 1 else 0

/-- **Declaration-Field Resolution Soundness against `ArenaValid`**:
    Whenever a `ParsedCoreDecl` resolves non-sentinel `(name, ty, val)` from NDJSON ID maps
    satisfying `NdjIdMapsValid A`, all `ArenaValid` preconditions (`name < 2097151`,
    `A.exprValid ty`, `kind ≠ 0 → A.exprValid val`, and `chkKind ∈ {1, 2, (3, reqProp=1)}`)
    required by `$chk_add_decl` hold! -/
theorem parsedCoreDecl_args_valid {m : ByteMem} {g : Nat → UInt32} {env : VEnv}
    (A : ArenaValid m g env []) (hMaps : NdjIdMapsValid A) (p : ParsedCoreDecl)
    (hNameOk : m.read32 (ndjNameSlotAddr p.nameIdx) ≠ 0xFFFFFFFF)
    (hTypeOk : m.read32 (ndjExprSlotAddr p.typeIdx) ≠ 0)
    (hValOk  : p.ndjKind ≠ 0 → m.read32 (ndjExprSlotAddr p.valIdx) ≠ 0) :
    let name := m.read32 (ndjNameSlotAddr p.nameIdx)
    let ty   := m.read32 (ndjExprSlotAddr p.typeIdx)
    let val  := m.read32 (ndjExprSlotAddr p.valIdx)
    (p.chkKind = 1 ∨ p.chkKind = 2 ∨ (p.chkKind = 3 ∧ p.reqProp = 1)) ∧
    name.toNat < 2097151 ∧
    A.exprValid ty ∧
    (p.chkKind ≠ 1 → A.exprValid val) := by
  refine ⟨?_, hMaps.nameMapSound p.nameIdx p.hNameB hNameOk,
    hMaps.exprMapSound p.typeIdx p.hTypeB hTypeOk, fun hk1 => ?_⟩
  · rcases p.hKind with h0 | h1 | h2
    · left; simp [ParsedCoreDecl.chkKind, h0]
    · right; left; simp [ParsedCoreDecl.chkKind, h1]
    · right; right; simp [ParsedCoreDecl.chkKind, ParsedCoreDecl.reqProp, h2]
  · have hnz : p.ndjKind ≠ 0 := fun h0 => hk1 (by simp [ParsedCoreDecl.chkKind, h0])
    exact hMaps.exprMapSound p.valIdx (p.hValB hnz) (hValOk hnz)

end Proofs.NdjsonEntry
