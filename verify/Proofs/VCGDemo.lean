import Wasm.Hoare
import Wasm.VCG
import Kernel
import Generated.VerticalBytes

/-!
  `Proofs.VCGDemo` — Battle-Test of `Wasm.Hoare` + `Wasm.VCG` on 5 Real Compiled
  Wasm32 Kernel Functions from `build/lean_kernel_wasi.wasm`, plus Region Framing
  (`hoare_frame`) and Loop Verification (`hoare_loop`).

  Real extracted Wasm32 kernel functions proved with zero custom axioms:
  1. `$set_error` (`Generated.rawBody_set_error`, `kernelEnv`):
     - Exact functional spec + `Modifies` effect bound + automatic 19-canary
       preservation via `hoare_frame` + arbitrary-fuel `byteExecRaw` bridge.
  2. `$cache_epoch_for` (`Generated.rawBody_cache_epoch_for`, `kernelEnv`):
     - Multi-branch `if ... return` + bitwise shift/or spec in 4 lines!
  3. `$lctx_get_type` (`Generated.Vertical.rawBody_lctx_get_type`):
     - Arena address arithmetic + `i32.load` spec in **1 line** (`wasm_vcg`)!
  4. `$aux_alloc` (`Generated.rawBody_aux_alloc`, `kernelEnv`):
     - Compositional cross-function `wasm_call` into `$set_error` on OOM branch +
       `g_aux_ptr` update on success branch + automatic 19-canary preservation via `hoare_frame`!
  5. `$chk_is_closed` (`Generated.Vertical.rawBody_chk_is_closed`):
     - Multi-branch, multi-callee checker function calling `$set_error`,
       `$chk_expr_loose_bvar`, and `$chk_expr_flags`, proved compositionally
       (vs 108 lines manually in `Proofs/VerticalLeaf.lean`)!
  6. Bonus: `countdown_loop_triple` — verified Wasm `loop` using `hoare_loop` + `wasm_vcg`.
  7. Straight-line store chain via `wasm_vcg_raw` (`let`-bound `write32Raw`).
  8. `pwp_vcg_raw` + `pwp_frame` + `wasm_disjoint` on real `$set_error` (zero bounds preconditions!).
  9. `pwp_vcg` + `pwp_call` on real `$aux_alloc` (lifting total `WasmTriple` callees into `PWP`!).
  10. `pwp_vcg` + `pwp_call` on real `$chk_is_closed` (multi-callee, zero `apply pwp_*`, zero bounds preconditions!).
  11. `pwp_loop` + `pwp_vcg` (pure fuel-induction loop proofs with ZERO termination measure!).
-/

namespace Proofs.VCGDemo

open Wasm Wasm.Hoare Wasm.VCG Kernel Generated

-- =============================================================================
-- Shared Frame Region Helpers (19 Kernel Canaries)
-- =============================================================================

/-- Byte region occupied by the 19 kernel canary words `[c, c + 4)`. -/
def CanaryBytes : ByteRegion :=
  fun a => ∃ c ∈ Kernel.canaryAddrs, c.toNat ≤ a ∧ a < c.toNat + 4

/-- Error-record byte region `[0x0000 .. 0x000C)`. -/
def ErrorRegion : ByteRegion :=
  fun a => a < 12

/-- State predicate: all 19 canary words hold `Kernel.canaryMagic` (`0xDEADBEEF`). -/
def CanariesIntact : StatePred :=
  fun st => ∀ c ∈ Kernel.canaryAddrs, st.mem.read32 c = Kernel.canaryMagic

/-- `CanariesIntact` depends ONLY on `CanaryBytes` and NO globals. -/
theorem canariesIntact_dependsOnly :
    DependsOnly CanaryBytes (fun _ => False) CanariesIntact := by
  apply DependsOnly.forall; intro c
  apply DependsOnly.forall; intro hc
  have hnw : c.toNat + 4 ≤ 2 ^ 32 := by
    simp only [Kernel.canaryAddrs, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide
  exact (DependsOnly.read32 c hnw (fun v => v = Kernel.canaryMagic)).weaken
    (fun a ha => ⟨c, hc, ha.1, ha.2⟩) (fun _ h => h)

/-- `CanaryBytes` is disjoint from `ErrorRegion` (`[0..12)`). -/
theorem canaryBytes_disjoint_errorRegion : Disjoint CanaryBytes ErrorRegion := by
  rintro a ⟨c, hc, hlo, _⟩ ha
  simp only [Kernel.canaryAddrs, List.mem_cons, List.not_mem_nil, or_false] at hc
  simp only [ErrorRegion] at ha
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  exact absurd (Nat.le_trans (by decide : 12 ≤ _) hlo) (by omega)

-- =============================================================================
-- Demo 1: `$set_error` (`rawBody_set_error`, `kernelEnv`)
--   Compare: 65 lines manual in `Proofs/SetError.lean` → ~20 lines via `wasm_vcg`!
-- =============================================================================

def setErrorInstrs : List Instr :=
  [ .i32Const 0, .i32Load 2 0, .i32Eqz,
    .localGet 0, .i32Eqz, .i32Or,
    .ifElse .empty [
      .i32Const 0, .localGet 0, .i32Store 2 0,
      .i32Const 4, .localGet 1, .i32Store 2 0,
      .i32Const 8, .localGet 2, .i32Store 2 0
    ] [] ]

theorem decode_set_error :
    Decode.decodeBody rawBody_set_error = some ⟨0, setErrorInstrs⟩ := rfl

/-- Exact Hoare triple for `$set_error` (valid in ANY `ModuleEnv` since it makes no calls!):
    proves both functional correctness AND `Modifies ErrorRegion ∅`. -/
theorem set_error_triple (env : ModuleEnv) (code a b : UInt32) (st0 : ByteState) :
    WasmTriple env
      (fun st => st = st0 ∧ st.locals = initLocals [code, a, b] ∧
                 st.stack = [] ∧ 12 ≤ st.mem.sizeBytes)
      setErrorInstrs
      (FuncPost (fun st' =>
        st'.stack = [] ∧ st'.globals = st0.globals ∧
        Modifies ErrorRegion (fun _ => False) st0 st' ∧
        (st0.mem.read32 0 = 0 ∨ code = 0 →
          st'.mem.read32 0 = code ∧ st'.mem.read32 4 = a ∧ st'.mem.read32 8 = b) ∧
        (st0.mem.read32 0 ≠ 0 ∧ code ≠ 0 → st'.mem = st0.mem))) := by
  rintro ⟨l, g, m, stk⟩ ⟨rfl, rfl, rfl, hmem⟩
  unfold setErrorInstrs FuncPost
  wasm_vcg
  · rename_i hcond m1 hm1 _ m2 hm2 _ m3 hm3 _
    refine ⟨?_, ?_, ?_⟩
    · exact Modifies.trans (s2 := ⟨initLocals [code, a, b], g, m1, []⟩)
        (Modifies.store32 hm1 (by decide) (fun k hk => by simp [ErrorRegion]; omega))
        (Modifies.trans (s2 := ⟨initLocals [code, a, b], g, m2, []⟩)
          (Modifies.store32 hm2 (by decide) (fun k hk => by simp [ErrorRegion, UInt32.toNat_ofNat]; omega))
          (Modifies.store32 hm3 (by decide) (fun k hk => by simp [ErrorRegion, UInt32.toNat_ofNat]; omega)))
    · intro _
      refine ⟨?_, ?_, ByteMem.read32_store32_same hm3 (by decide)⟩
      · rw [ByteMem.read32_store32_disjoint hm3 (by decide) (by decide) (Or.inr (by decide)),
            ByteMem.read32_store32_disjoint hm2 (by decide) (by decide) (Or.inr (by decide)),
            ByteMem.read32_store32_same hm1 (by decide)]
      · rw [ByteMem.read32_store32_disjoint hm3 (by decide) (by decide) (Or.inr (by decide)),
            ByteMem.read32_store32_same hm2 (by decide)]
    · intro ⟨h0, hc⟩
      have h1 : (m.read32 0 == 0) = false := beq_false_of_ne h0
      have h2 : (code == 0) = false := beq_false_of_ne hc
      simp [h1, h2] at hcond
  · rename_i hcond
    refine ⟨Modifies.refl _ _ _, ?_, fun _ => trivial⟩
    rintro (h0 | hc)
    · simp [h0] at hcond
    · simp [hc] at hcond

/-- Automatic 19-canary preservation for `$set_error` via the Region Frame Rule `hoare_frame`! -/
theorem set_error_preserves_canaries (env : ModuleEnv) (code a b : UInt32) :
    WasmTriple env
      (fun st => (st.locals = initLocals [code, a, b] ∧ st.stack = [] ∧ 12 ≤ st.mem.sizeBytes) ∧
                 CanariesIntact st)
      setErrorInstrs
      (fun c st' => FuncPost (fun st'' => st''.stack = []) c st' ∧ CanariesIntact st') := by
  wasm_frame ErrorRegion (fun _ => False) canariesIntact_dependsOnly
  · exact canaryBytes_disjoint_errorRegion
  · exact fun _ h => False.elim h
  · intro st0
    exact hoare_conseq_post (set_error_triple env code a b st0)
      (fun c st' ⟨hc, hstk, _, hmod, _, _⟩ => ⟨⟨hc, hstk⟩, hmod⟩)

/-- Arbitrary-fuel partial correctness + 19-canary safety for `$set_error` from ONE triple! -/
theorem set_error_byteExecRaw_partial {fuel : Nat} {code a b : UInt32}
    {g g' : Nat → UInt32} {m m' : ByteMem} {res : List UInt32}
    (hmem : 12 ≤ m.sizeBytes) (hcan : ∀ c ∈ Kernel.canaryAddrs, m.read32 c = Kernel.canaryMagic)
    (hexec : byteExecRaw kernelEnv fuel rawBody_set_error [code, a, b] g m = some (res, g', m')) :
    res = [] ∧ g' = g ∧ (∀ c ∈ Kernel.canaryAddrs, m'.read32 c = Kernel.canaryMagic) := by
  let st0 : ByteState := ⟨initLocals [code, a, b], g, m, []⟩
  have ⟨st', hstk, hg, hm, hst0, hg0, hmod, _, _⟩ :=
    byteExecRaw_partial_of_triple decode_set_error (set_error_triple kernelEnv code a b st0)
      ⟨rfl, rfl, rfl, hmem⟩ hexec
  have hcan' : CanariesIntact st' :=
    DependsOnly.preserve canaryBytes_disjoint_errorRegion (fun _ h => False.elim h)
      canariesIntact_dependsOnly hmod hcan
  exact ⟨hstk.symm.trans hst0, hg.symm.trans hg0, hm ▸ hcan'⟩

-- =============================================================================
-- Demo 2: `$cache_epoch_for` (`rawBody_cache_epoch_for`, `kernelEnv`)
--   Compare: 25+ lines manual in `Proofs/CacheEpoch.lean` → 4 lines via `wasm_vcg`!
-- =============================================================================

def cacheEpochForInstrs : List Instr :=
  [ .globalGet GlobalId.g_decl_mark, .localSet 2,
    .localGet 0, .localGet 2, .i32LtU,
    .localGet 1, .localGet 2, .i32LtU,
    .i32And,
    .ifElse .empty [
      .globalGet GlobalId.g_cache_epoch, .i32Const 1, .i32Shl, .ret
    ] [],
    .globalGet GlobalId.g_trans_epoch, .i32Const 1, .i32Shl, .i32Const 1, .i32Or ]

theorem decode_cache_epoch_for :
    Decode.decodeBody rawBody_cache_epoch_for = some ⟨1, cacheEpochForInstrs⟩ := rfl

/-- Exact Hoare triple for `$cache_epoch_for` — proved in 4 lines by `wasm_vcg`! -/
theorem cache_epoch_for_triple (env : ModuleEnv) (a b : UInt32) (g : Nat → UInt32) (m : ByteMem) :
    WasmTriple env
      (fun st => st = ⟨initLocals [a, b], g, m, []⟩)
      cacheEpochForInstrs
      (FuncPost (fun st' =>
        st'.globals = g ∧ st'.mem = m ∧
        st'.stack = [if decide (a < g GlobalId.g_decl_mark) && decide (b < g GlobalId.g_decl_mark)
                     then g GlobalId.g_cache_epoch <<< (1 &&& 31)
                     else (g GlobalId.g_trans_epoch <<< (1 &&& 31)) ||| 1])) := by
  rintro _ rfl
  unfold cacheEpochForInstrs FuncPost
  wasm_vcg
  · rename_i h; simp at h; simp [h.1, h.2]
  · rename_i h; simp at h ⊢; intro ha hb; exact absurd hb (UInt32.not_lt.mpr (h ha))

/-- Total correctness of `$cache_epoch_for` on `byteExecRaw` (for all sufficiently large fuel). -/
theorem cache_epoch_for_byteExecRaw (a b : UInt32) (g : Nat → UInt32) (m : ByteMem) :
    ∃ F, ∀ fuel, F ≤ fuel →
      byteExecRaw kernelEnv fuel rawBody_cache_epoch_for [a, b] g m =
        some ([if decide (a < g GlobalId.g_decl_mark) && decide (b < g GlobalId.g_decl_mark)
               then g GlobalId.g_cache_epoch <<< (1 &&& 31)
               else (g GlobalId.g_trans_epoch <<< (1 &&& 31)) ||| 1], g, m) := by
  obtain ⟨F, hF⟩ := byteExecRaw_of_triple decode_cache_epoch_for
    (cache_epoch_for_triple kernelEnv a b g m) [a, b] g m rfl
  refine ⟨F, fun fuel hf => ?_⟩
  obtain ⟨st', hexec, hg, hm, hstk⟩ := hF fuel hf
  rw [hexec, hstk, hg, hm]

-- =============================================================================
-- Demo 3: `$lctx_get_type` (`Generated.Vertical.rawBody_lctx_get_type`)
--   Compare: 18 lines manual in `Proofs/VerticalLeaf.lean` → 1 line via `wasm_vcg`!
-- =============================================================================

theorem decode_lctx_get_type :
    Decode.decodeBody Generated.Vertical.rawBody_lctx_get_type = some {
      numLocals := 0
      instrs := [.i32Const 0x39000000, .localGet 0, .i32Const 4, .i32Shl, .i32Add, .i32Load 2 0]
    } := rfl

/-- Exact Hoare triple for `$lctx_get_type` — proved in ONE line by `wasm_vcg`! -/
theorem lctx_get_type_triple (env : ModuleEnv) (id : UInt32) (g : Nat → UInt32) (m : ByteMem)
    (hbounds : ((0x39000000 : UInt32) + (id <<< (4 &&& 31))).toNat + 4 ≤ m.sizeBytes) :
    WasmTriple env
      (fun st => st = ⟨initLocals [id], g, m, []⟩)
      [.i32Const 0x39000000, .localGet 0, .i32Const 4, .i32Shl, .i32Add, .i32Load 2 0]
      (FuncPost (fun st' =>
        st'.stack = [m.read32 ((0x39000000 : UInt32) + (id <<< (4 &&& 31)))] ∧
        st'.globals = g ∧ st'.mem = m)) := by
  rintro _ rfl; unfold FuncPost; wasm_vcg

-- =============================================================================
-- Demo 4: `$aux_alloc` (`rawBody_aux_alloc`, `kernelEnv`)
--   Compositional `wasm_call` into `$set_error` + `hoare_frame` 19-canary safety!
--   Compare: 85 lines manual in `Proofs/AuxAlloc.lean` → ~18 lines via `wasm_vcg` + `wasm_call`!
-- =============================================================================

def auxAllocInstrs : List Instr :=
  [ .globalGet GlobalId.g_aux_ptr, .localSet 1,
    .localGet 1, .localGet 0, .i32Const 2, .i32Shl, .i32Add, .localSet 2,
    .localGet 2, .i32Const 0x61FFFFF0, .i32GtU,
    .ifElse .empty [
      .i32Const 1, .localGet 1, .localGet 0, .call FuncId.set_error,
      .i32Const 0, .ret
    ] [],
    .localGet 2, .globalSet GlobalId.g_aux_ptr,
    .localGet 1 ]

theorem decode_aux_alloc :
    Decode.decodeBody rawBody_aux_alloc = some ⟨2, auxAllocInstrs⟩ := rfl

/-- Exact Hoare triple for `$aux_alloc` using `wasm_vcg` + `wasm_call` on `set_error_triple`! -/
theorem aux_alloc_triple (count_u32 : UInt32) (st0 : ByteState) :
    let ptr  := st0.globals GlobalId.g_aux_ptr
    let next := ptr + (count_u32 <<< (2 &&& 31))
    WasmTriple kernelEnv
      (fun st => st = st0 ∧ st.locals = initLocals [count_u32] ∧
                 st.stack = [] ∧ 12 ≤ st.mem.sizeBytes)
      auxAllocInstrs
      (FuncPost (fun st' =>
        Modifies ErrorRegion (fun i => i = GlobalId.g_aux_ptr) st0 st' ∧
        if (0x61FFFFF0 : UInt32) < next then
          st'.stack = [0] ∧ st'.globals = st0.globals
        else
          st'.stack = [ptr] ∧ st'.globals = setAt st0.globals GlobalId.g_aux_ptr next ∧
          st'.mem = st0.mem)) := by
  intro ptr next
  rintro ⟨l, g, m, stk⟩ ⟨rfl, rfl, rfl, hmem⟩
  unfold auxAllocInstrs FuncPost
  wasm_vcg
  · -- OOM branch: stopped cleanly at `.call FuncId.set_error`!
    rename_i hoom
    have hoom' : (0x61FFFFF0 : UInt32) < next := by simpa [next, ptr] using hoom
    wasm_call (by rfl : kernelEnv FuncId.set_error = some _) decode_set_error
      (set_error_triple kernelEnv 1 ptr count_u32 ⟨initLocals [1, ptr, count_u32], g, m, []⟩)
    · exact ⟨rfl, rfl, rfl, hmem⟩
    · intro resSt ⟨_, hg, hmod, _, _⟩
      refine ⟨[], rfl, ?_⟩
      wasm_vcg
      exact ⟨⟨hmod.1, hmod.2.1, fun i _ => hmod.2.2 i (fun h => h)⟩, by simp [hoom', hg]⟩
  · -- Success branch: `wasm_vcg` already stepped all the way to the end!
    rename_i hok
    simp at hok
    exact ⟨Modifies.globalSet rfl, by simp [next, ptr]; intro h; exact absurd h (UInt32.not_lt.mpr hok)⟩

/-- Automatic 19-canary preservation for `$aux_alloc` via `hoare_frame`! -/
theorem aux_alloc_preserves_canaries (count_u32 : UInt32) :
    WasmTriple kernelEnv
      (fun st => (st.locals = initLocals [count_u32] ∧ st.stack = [] ∧ 12 ≤ st.mem.sizeBytes) ∧
                 CanariesIntact st)
      auxAllocInstrs
      (fun c st' => FuncPost (fun _ => True) c st' ∧ CanariesIntact st') := by
  wasm_frame ErrorRegion (fun i => i = GlobalId.g_aux_ptr) canariesIntact_dependsOnly
  · exact canaryBytes_disjoint_errorRegion
  · exact fun _ h => False.elim h
  · intro st0
    exact hoare_conseq_post (aux_alloc_triple count_u32 st0)
      (fun c st' ⟨hc, hmod, _⟩ => ⟨⟨hc, trivial⟩, hmod⟩)

-- =============================================================================
-- Demo 5: `$chk_is_closed` (`Generated.Vertical.rawBody_chk_is_closed`)
--   Real multi-branch, multi-callee kernel checker function!
--   Compare: 108 lines manual in `Proofs/VerticalLeaf.lean` → ~32 lines via `wasm_vcg` + `wasm_call`!
-- =============================================================================

/-- Minimal `ModuleEnv` for `$chk_is_closed` and its 3 direct callees (`4`, `211`, `212`),
    populated with exact raw bytecodes from `Generated.Vertical`. -/
def chkClosedEnv : ModuleEnv := fun fidx =>
  if fidx == 4 then
    some { numParams := 3, numResults := 0, rawBytes := Generated.Vertical.rawBody_set_error }
  else if fidx == 211 then
    some { numParams := 1, numResults := 1, rawBytes := Generated.Vertical.rawBody_chk_expr_loose_bvar }
  else if fidx == 212 then
    some { numParams := 1, numResults := 1, rawBytes := Generated.Vertical.rawBody_chk_expr_flags }
  else
    none

theorem decode_v_set_error :
    Decode.decodeBody Generated.Vertical.rawBody_set_error = some ⟨0, setErrorInstrs⟩ := rfl

def exprFieldInstrs (base : UInt32) : List Instr :=
  [.i32Const base, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]

theorem decode_chk_expr_loose_bvar :
    Decode.decodeBody Generated.Vertical.rawBody_chk_expr_loose_bvar =
      some ⟨0, exprFieldInstrs 0x06800018⟩ := rfl

theorem decode_chk_expr_flags :
    Decode.decodeBody Generated.Vertical.rawBody_chk_expr_flags =
      some ⟨0, exprFieldInstrs 0x0680001C⟩ := rfl

def chkIsClosedInstrs : List Instr :=
  [ .localGet 0, .i32Eqz,
    .ifElse .empty [.i32Const 12, .i32Const 0, .i32Const 0, .call 4, .i32Const 0, .ret] [],
    .localGet 0, .call 211,
    .ifElse .empty [.i32Const 7, .localGet 0, .localGet 0, .call 211, .call 4, .i32Const 0, .ret] [],
    .localGet 0, .call 212, .i32Const 1, .i32And,
    .ifElse .empty [.i32Const 7, .localGet 0, .i32Const 1, .call 4, .i32Const 0, .ret] [],
    .i32Const 1 ]

theorem decode_chk_is_closed :
    Decode.decodeBody Generated.Vertical.rawBody_chk_is_closed = some ⟨0, chkIsClosedInstrs⟩ := rfl

/-- Unified Hoare triple for `$chk_expr_*` field accessors (`loose_bvar`, `flags`, etc.) in ONE line! -/
theorem expr_field_triple (env : ModuleEnv) (base e : UInt32) (g : Nat → UInt32) (m : ByteMem)
    (hbounds : (base + (e <<< (5 &&& 31))).toNat + 4 ≤ m.sizeBytes) :
    WasmTriple env
      (fun st => st = ⟨initLocals [e], g, m, []⟩)
      (exprFieldInstrs base)
      (FuncPost (fun st' =>
        st'.stack = [m.read32 (base + (e <<< (5 &&& 31)))] ∧
        st'.globals = g ∧ st'.mem = m)) := by
  rintro _ rfl; unfold exprFieldInstrs FuncPost; wasm_vcg

/-- Complete compositional Hoare triple for `$chk_is_closed`:
    returns `[1]` iff `e ≠ 0 ∧ loose_bvar(e) = 0 ∧ (flags(e) &&& 1) = 0` (leaving `m, g` unchanged),
    and returns `[0]` otherwise (calling `$set_error`). -/
theorem chk_is_closed_triple (e : UInt32) (g : Nat → UInt32) (m : ByteMem)
    (hmem : 12 ≤ m.sizeBytes)
    (hlb : ((0x06800018 : UInt32) + (e <<< (5 &&& 31))).toNat + 4 ≤ m.sizeBytes)
    (hfl : ((0x0680001C : UInt32) + (e <<< (5 &&& 31))).toNat + 4 ≤ m.sizeBytes) :
    let lb := m.read32 ((0x06800018 : UInt32) + (e <<< (5 &&& 31)))
    let fl := m.read32 ((0x0680001C : UInt32) + (e <<< (5 &&& 31)))
    WasmTriple chkClosedEnv
      (fun st => st = ⟨initLocals [e], g, m, []⟩)
      chkIsClosedInstrs
      (FuncPost (fun st' =>
        st'.globals = g ∧
        if e != 0 && lb == 0 && (fl &&& 1) == 0 then
          st'.stack = [1] ∧ st'.mem = m
        else
          st'.stack = [0])) := by
  intro lb fl
  rintro _ rfl
  unfold chkIsClosedInstrs FuncPost
  wasm_vcg
  · -- Branch 1: `e == 0` → `call $set_error(12, 0, 0)`, return `0`
    rename_i he0
    have hez : (e != 0) = false := by simp [bne, he0]
    wasm_call (by rfl : chkClosedEnv 4 = some _) decode_v_set_error
      (set_error_triple chkClosedEnv 12 0 0 ⟨initLocals [12, 0, 0], g, m, []⟩)
    · exact ⟨rfl, rfl, rfl, hmem⟩
    · intro _ ⟨_, hg, _, _, _⟩; refine ⟨[], rfl, ?_⟩; wasm_vcg; exact ⟨hg, by simp [hez]⟩
  · -- Branch 2: `e ≠ 0` → `call $chk_expr_loose_bvar(e)`
    rename_i hne0
    have henz : (e != 0) = true := by simp [bne, hne0]
    wasm_call (by rfl : chkClosedEnv 211 = some _) decode_chk_expr_loose_bvar
      (expr_field_triple chkClosedEnv 0x06800018 e g m hlb)
    · rfl
    · intro _ ⟨hstk, hg, hm⟩; refine ⟨[lb], by simp [hstk, takeResults, lb], ?_⟩
      rw [hg, hm]; wasm_vcg
      · -- Subbranch 2a: `lb != 0` → `call $chk_expr_loose_bvar`, `call $set_error`, return `0`
        rename_i hlb_nz
        have hlb_eq0 : (lb == 0) = false := by
          cases h : (lb == 0) <;> simp [bne, h] at hlb_nz ⊢
        wasm_call (by rfl : chkClosedEnv 211 = some _) decode_chk_expr_loose_bvar
          (expr_field_triple chkClosedEnv 0x06800018 e g m hlb)
        · rfl
        · intro _ ⟨hstk2, hg2, hm2⟩; refine ⟨[lb], by simp [hstk2, takeResults, lb], ?_⟩
          rw [hg2, hm2]
          wasm_call (by rfl : chkClosedEnv 4 = some _) decode_v_set_error
            (set_error_triple chkClosedEnv 7 e lb ⟨initLocals [7, e, lb], g, m, []⟩)
          · exact ⟨rfl, rfl, rfl, hmem⟩
          · intro _ ⟨_, hg3, _, _, _⟩; refine ⟨[], rfl, ?_⟩; wasm_vcg
            exact ⟨hg3, by simp [henz, hlb_eq0]⟩
      · -- Subbranch 2b: `lb == 0` → `call $chk_expr_flags(e)`
        rename_i hlb_z
        have hlb_eq0 : (lb == 0) = true := by
          cases h : (lb == 0) <;> simp [bne, h] at hlb_z ⊢
        wasm_call (by rfl : chkClosedEnv 212 = some _) decode_chk_expr_flags
          (expr_field_triple chkClosedEnv 0x0680001C e g m hfl)
        · rfl
        · intro _ ⟨hstk3, hg3, hm3⟩; refine ⟨[fl], by simp [hstk3, takeResults, fl], ?_⟩
          rw [hg3, hm3]; wasm_vcg
          · -- Subbranch 2b-i: `(fl &&& 1) != 0` → `call $set_error(7, e, 1)`, return `0`
            rename_i hfl_nz
            have hfl_eq0 : ((fl &&& 1) == 0) = false := by
              cases h : ((fl &&& 1) == 0) <;> simp [bne, h] at hfl_nz ⊢
            wasm_call (by rfl : chkClosedEnv 4 = some _) decode_v_set_error
              (set_error_triple chkClosedEnv 7 e 1 ⟨initLocals [7, e, 1], g, m, []⟩)
            · exact ⟨rfl, rfl, rfl, hmem⟩
            · intro _ ⟨_, hg4, _, _, _⟩; refine ⟨[], rfl, ?_⟩; wasm_vcg
              exact ⟨hg4, by simp [henz, hlb_eq0, hfl_eq0]⟩
          · -- Subbranch 2b-ii: `(fl &&& 1) == 0` → returns `[1]` with untouched `m, g`!
            rename_i hfl_z
            have hfl_eq0 : ((fl &&& 1) == 0) = true := by
              cases h : ((fl &&& 1) == 0) <;> simp [bne, h] at hfl_z ⊢
            simp [henz, hlb_eq0, hfl_eq0]

/-- Arbitrary-fuel partial soundness of `$chk_is_closed` directly from `chk_is_closed_triple`! -/
theorem chk_is_closed_byteExecRaw_partial {fuel : Nat} {e : UInt32}
    {g g' : Nat → UInt32} {m m' : ByteMem}
    (hmem : 12 ≤ m.sizeBytes)
    (hlb : ((0x06800018 : UInt32) + (e <<< (5 &&& 31))).toNat + 4 ≤ m.sizeBytes)
    (hfl : ((0x0680001C : UInt32) + (e <<< (5 &&& 31))).toNat + 4 ≤ m.sizeBytes)
    (hexec : byteExecRaw chkClosedEnv fuel Generated.Vertical.rawBody_chk_is_closed [e] g m =
      some ([1], g', m')) :
    e ≠ 0 ∧
    m.read32 ((0x06800018 : UInt32) + (e <<< (5 &&& 31))) = 0 ∧
    (m.read32 ((0x0680001C : UInt32) + (e <<< (5 &&& 31))) &&& 1) = 0 ∧
    g' = g ∧ m' = m := by
  have ⟨st', hstk, hg, hm, hg', hres⟩ :=
    byteExecRaw_partial_of_triple decode_chk_is_closed (chk_is_closed_triple e g m hmem hlb hfl)
      rfl hexec
  split at hres
  · rename_i hcond
    simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hcond
    exact ⟨hcond.1.1, hcond.1.2, hcond.2, hg.symm.trans hg', hm.symm.trans hres.2⟩
  · rw [hres] at hstk; cases hstk

-- =============================================================================
-- Demo 6: Verified Wasm32 `loop` via `hoare_loop` + `wasm_vcg`
--   Countdown loop: `while (local 0 != 0) { local 0 := local 0 - 1 }`
-- =============================================================================

def countdownLoopBody : List Instr :=
  [ .localGet 0,
    .ifElse .empty [
      .localGet 0, .i32Const 1, .i32Sub, .localSet 0,
      .br 1
    ] [] ]

/-- Verified Wasm32 countdown loop using `hoare_loop` (invariant + decreasing measure) + `wasm_vcg`. -/
theorem countdown_loop_triple (env : ModuleEnv) (g : Nat → UInt32) (m : ByteMem) :
    WasmTriple env
      (fun st => st.globals = g ∧ st.mem = m ∧ st.stack = [])
      [.loop .empty countdownLoopBody]
      (NormalPost (fun st' => st'.locals 0 = 0 ∧ st'.globals = g ∧ st'.mem = m ∧ st'.stack = [])) := by
  apply hoare_loop env .empty countdownLoopBody
    (Inv := fun st => st.globals = g ∧ st.mem = m ∧ st.stack = [])
    (measure := fun st => (st.locals 0).toNat)
  intro k
  rintro ⟨l, g', m', stk⟩ ⟨⟨rfl, rfl, rfl⟩, hk⟩
  dsimp only at hk
  unfold countdownLoopBody NormalPost
  wasm_vcg
  · rename_i hnz
    have hl_pos : 0 < (l 0).toNat := by
      have hne : l 0 ≠ 0 := by simpa [bne] using hnz
      have : (l 0).toNat ≠ 0 := fun h0 => hne (UInt32.toNat_inj.mp h0)
      omega
    have hsub : (l 0 - 1).toNat = (l 0).toNat - 1 := by
      rw [UInt32.toNat_sub_of_le (l 0) 1 (UInt32.le_iff_toNat_le.mpr (by change 1 ≤ (l 0).toNat; omega))]
      rfl
    rw [hsub]; omega
  · rename_i hz
    simpa [bne] using hz

-- =============================================================================
-- Demo 7: Straight-Line Store Chain via `wasm_vcg_raw` (`let`-bound `write32Raw`)
--   + Reusable `u32_addr_off_bounds` Address-Arithmetic Helper
-- =============================================================================

/-- Verifies `wasm_vcg_raw` `let`-binds intermediate `write32Raw` states without term blowup. -/
theorem raw_store_chain_triple (env : ModuleEnv) (base v0 v1 v2 : UInt32)
    (g : Nat → UInt32) (m : ByteMem)
    (hspan : base.toNat + 12 ≤ m.sizeBytes) (hsz : m.sizeBytes ≤ 2 ^ 32) :
    WasmTriple env
      (fun st => st = ⟨initLocals [base, v0, v1, v2], g, m, []⟩)
      [ .localGet 0, .localGet 1, .i32Store 2 0,
        .localGet 0, .localGet 2, .i32Store 2 4,
        .localGet 0, .localGet 3, .i32Store 2 8 ]
      (NormalPost (fun st' =>
        st'.mem = write32Raw (write32Raw (write32Raw m base v0) (base + 4) v1) (base + 8) v2 ∧
        st'.mem.sizeBytes = m.sizeBytes)) := by
  have hb4 := u32_addr_off_bounds (base := base) (off := 4) (span := 12) (width := 4)
    hspan hsz (by decide) (by decide)
  have hb8 := u32_addr_off_bounds (base := base) (off := 8) (span := 12) (width := 4)
    hspan hsz (by decide) (by decide)
  rintro _ rfl
  unfold NormalPost
  wasm_vcg_raw

-- =============================================================================
-- Demo 8: `pwp_vcg_raw` + `pwp_frame` + `wasm_disjoint` on Real `$set_error`
--   Notice: ZERO `12 ≤ st.mem.sizeBytes` precondition needed in `PWP`!
-- =============================================================================

/-- Exact `PartialTriple` for `$set_error` via `pwp_vcg_raw` + `wasm_disjoint`! -/
theorem set_error_pwp (env : ModuleEnv) (code a b : UInt32) (st0 : ByteState) :
    PartialTriple env
      (fun st => st = st0 ∧ st.locals = initLocals [code, a, b] ∧ st.stack = [])
      setErrorInstrs
      (FuncPost (fun st' =>
        st'.stack = [] ∧ st'.globals = st0.globals ∧
        Modifies ErrorRegion (fun _ => False) st0 st' ∧
        (st0.mem.read32 0 = 0 ∨ code = 0 →
          st'.mem.read32 0 = code ∧ st'.mem.read32 4 = a ∧ st'.mem.read32 8 = b) ∧
        (st0.mem.read32 0 ≠ 0 ∧ code ≠ 0 → st'.mem = st0.mem))) := by
  rintro ⟨l, g, m, stk⟩ ⟨rfl, rfl, rfl⟩
  unfold setErrorInstrs FuncPost
  pwp_vcg_raw
  · rename_i _hb0 hcond _hb1 m1 _hsz1 _hb2 m2 _hsz2 _hb3 m3 _hsz3
    refine ⟨?_, ?_, ?_⟩
    · exact Modifies.trans (s2 := ⟨initLocals [code, a, b], g, m1, []⟩)
        (Modifies.write32Raw (by decide) (fun k hk => by simp only [ErrorRegion, UInt32.toNat_zero]; omega))
        (Modifies.trans (s2 := ⟨initLocals [code, a, b], g, m2, []⟩)
          (Modifies.write32Raw (by decide) (fun k hk => by simp only [ErrorRegion, UInt32.toNat_ofNat]; omega))
          (Modifies.write32Raw (by decide) (fun k hk => by simp only [ErrorRegion, UInt32.toNat_ofNat]; omega)))
    · intro _
      refine ⟨?_, ?_, by wasm_disjoint⟩
      · rw [write32Raw_read32_disjoint (by decide) (by decide) (Or.inl (by decide)),
            write32Raw_read32_disjoint (by decide) (by decide) (Or.inl (by decide)),
            write32Raw_read32_same (by decide)]
      · rw [write32Raw_read32_disjoint (by decide) (by decide) (Or.inl (by decide)),
            write32Raw_read32_same (by decide)]
    · intro ⟨h0, hc⟩
      have h1 : (m.read32 0 == 0) = false := beq_false_of_ne h0
      have h2 : (code == 0) = false := beq_false_of_ne hc
      simp only [h1, h2, Bool.or_self, Bool.false_eq_true] at hcond
  · rename_i _hb0 hcond
    refine ⟨by wasm_disjoint, ?_, fun _ => trivial⟩
    rintro (h0 | hc)
    · simp only [h0, beq_self_eq_true, Bool.true_or, Bool.true_eq_false] at hcond
    · simp only [hc, beq_self_eq_true, Bool.or_true, Bool.true_eq_false] at hcond

/-- Automatic 19-canary preservation for `$set_error` via `pwp_frame`! -/
theorem set_error_pwp_preserves_canaries (env : ModuleEnv) (code a b : UInt32) :
    PartialTriple env
      (fun st => (st.locals = initLocals [code, a, b] ∧ st.stack = []) ∧ CanariesIntact st)
      setErrorInstrs
      (fun c st' => FuncPost (fun st'' => st''.stack = []) c st' ∧ CanariesIntact st') := by
  pwp_frame ErrorRegion (fun _ => False) canariesIntact_dependsOnly
  · exact canaryBytes_disjoint_errorRegion
  · wasm_disjoint
  · intro st0
    exact partial_conseq_post (set_error_pwp env code a b st0)
      (fun c st' ⟨hc, hstk, _, hmod, _, _⟩ => ⟨⟨hc, hstk⟩, hmod⟩)

-- =============================================================================
-- Demo 9: `pwp_vcg` + `pwp_call` on Real `$aux_alloc` (`kernelEnv`)
--   Demonstrates `pwp_call` accepting BOTH `PartialTriple` AND total `WasmTriple` callees!
-- =============================================================================

/-- Exact `PartialTriple` for `$aux_alloc` using `pwp_vcg` + `pwp_call` with `set_error_pwp`. -/
theorem aux_alloc_pwp (count_u32 : UInt32) (st0 : ByteState) :
    let ptr  := st0.globals GlobalId.g_aux_ptr
    let next := ptr + (count_u32 <<< (2 &&& 31))
    PartialTriple kernelEnv
      (fun st => st = st0 ∧ st.locals = initLocals [count_u32] ∧ st.stack = [])
      auxAllocInstrs
      (FuncPost (fun st' =>
        Modifies ErrorRegion (fun i => i = GlobalId.g_aux_ptr) st0 st' ∧
        if (0x61FFFFF0 : UInt32) < next then
          st'.stack = [0] ∧ st'.globals = st0.globals
        else
          st'.stack = [ptr] ∧ st'.globals = setAt st0.globals GlobalId.g_aux_ptr next ∧
          st'.mem = st0.mem)) := by
  intro ptr next
  rintro ⟨l, g, m, stk⟩ ⟨rfl, rfl, rfl⟩
  unfold auxAllocInstrs FuncPost
  pwp_vcg
  · rename_i hoom
    have hoom' : (0x61FFFFF0 : UInt32) < next := by simpa only [next, ptr, decide_eq_true_eq] using hoom
    pwp_call (by rfl : kernelEnv FuncId.set_error = some _) decode_set_error
      (set_error_pwp kernelEnv 1 ptr count_u32 ⟨initLocals [1, ptr, count_u32], g, m, []⟩)
    · exact ⟨rfl, rfl, rfl⟩
    · intro resSt ⟨_, hg, hmod, _, _⟩ retVals htr
      rw [takeResults_zero_eq htr]; dsimp only [List.nil_append]
      pwp_vcg
      exact ⟨⟨hmod.1, hmod.2.1, fun i _ => hmod.2.2 i (fun h => h)⟩, by simp only [hoom', ↓reduceIte, hg]⟩
  · rename_i hok
    have hok' : ¬ ((0x61FFFFF0 : UInt32) < next) := by simpa only [next, ptr, decide_eq_false_iff_not] using hok
    exact ⟨by wasm_disjoint, by simp only [hok', ↓reduceIte, next, ptr, and_self]⟩

/-- Same `$aux_alloc` proof, but calling the TOTAL-correctness `set_error_triple` directly
    via `pwp_call` (automatically lifted via `WasmWP.toPWP`)! -/
theorem aux_alloc_pwp_calls_total (count_u32 : UInt32) (st0 : ByteState)
    (hmem : 12 ≤ st0.mem.sizeBytes) :
    let ptr  := st0.globals GlobalId.g_aux_ptr
    let next := ptr + (count_u32 <<< (2 &&& 31))
    PartialTriple kernelEnv
      (fun st => st = st0 ∧ st.locals = initLocals [count_u32] ∧ st.stack = [])
      auxAllocInstrs
      (FuncPost (fun st' =>
        if (0x61FFFFF0 : UInt32) < next then st'.stack = [0]
        else st'.stack = [ptr])) := by
  intro ptr next
  rintro ⟨l, g, m, stk⟩ ⟨rfl, rfl, rfl⟩
  unfold auxAllocInstrs FuncPost
  pwp_vcg
  · rename_i hoom
    have hoom' : (0x61FFFFF0 : UInt32) < next := by simpa only [next, ptr, decide_eq_true_eq] using hoom
    pwp_call (by rfl : kernelEnv FuncId.set_error = some _) decode_set_error
      (set_error_triple kernelEnv 1 ptr count_u32 ⟨initLocals [1, ptr, count_u32], g, m, []⟩)
    · exact ⟨rfl, rfl, rfl, hmem⟩
    · intro _ _ retVals htr
      rw [takeResults_zero_eq htr]; dsimp only [List.nil_append]
      pwp_vcg
      simp only [hoom', ↓reduceIte]
  · rename_i hok
    have hok' : ¬ ((0x61FFFFF0 : UInt32) < next) := by simpa only [next, ptr, decide_eq_false_iff_not] using hok
    simp only [hok', ↓reduceIte, ptr]

-- =============================================================================
-- Demo 10: `pwp_vcg` + `pwp_call` on Real `$chk_is_closed` (`Generated.Vertical`)
--   ZERO manual `apply pwp_*`, ZERO bounds preconditions (`hlb`/`hfl` not needed)!
-- =============================================================================

/-- Unified `PartialTriple` for `$chk_expr_*` field accessors in ONE line (no bounds premise!). -/
theorem expr_field_pwp (env : ModuleEnv) (base e : UInt32) (g : Nat → UInt32) (m : ByteMem) :
    PartialTriple env
      (fun st => st = ⟨initLocals [e], g, m, []⟩)
      (exprFieldInstrs base)
      (FuncPost (fun st' =>
        st'.stack = [m.read32 (base + (e <<< (5 &&& 31)))] ∧
        st'.globals = g ∧ st'.mem = m)) := by
  rintro _ rfl; unfold exprFieldInstrs FuncPost; pwp_vcg

/-- Complete compositional `PartialTriple` for `$chk_is_closed` via `pwp_vcg` + `pwp_call`
    with ZERO bounds preconditions and ZERO manual `apply pwp_*` lines! -/
theorem chk_is_closed_pwp (e : UInt32) (g : Nat → UInt32) (m : ByteMem) :
    let lb := m.read32 ((0x06800018 : UInt32) + (e <<< (5 &&& 31)))
    let fl := m.read32 ((0x0680001C : UInt32) + (e <<< (5 &&& 31)))
    PartialTriple chkClosedEnv
      (fun st => st = ⟨initLocals [e], g, m, []⟩)
      chkIsClosedInstrs
      (FuncPost (fun st' =>
        st'.globals = g ∧
        if e != 0 && lb == 0 && (fl &&& 1) == 0 then
          st'.stack = [1] ∧ st'.mem = m
        else
          st'.stack = [0])) := by
  intro lb fl; rintro _ rfl; unfold chkIsClosedInstrs FuncPost
  pwp_vcg
  · rename_i he0
    have hez : (e != 0) = false := by simp only [bne, he0, Bool.not_true]
    pwp_call (by rfl : chkClosedEnv 4 = some _) decode_v_set_error
      (set_error_pwp chkClosedEnv 12 0 0 ⟨initLocals [12, 0, 0], g, m, []⟩)
    · exact ⟨rfl, rfl, rfl⟩
    · intro _ ⟨_, hg, _, _, _⟩ rv htr
      rw [takeResults_zero_eq htr]; dsimp only [List.nil_append]; pwp_vcg
      exact ⟨hg, by simp only [hez, Bool.false_and, Bool.false_eq_true, ↓reduceIte]⟩
  · rename_i hne0
    have henz : (e != 0) = true := by simp only [bne, hne0, Bool.not_false]
    pwp_call (by rfl : chkClosedEnv 211 = some _) decode_chk_expr_loose_bvar
      (expr_field_pwp chkClosedEnv 0x06800018 e g m)
    · rfl
    · intro _ ⟨hstk, hg, hm⟩ rv htr
      rw [hstk] at htr; simp only [takeResults_one_cons, Option.some.injEq] at htr
      subst htr; rw [hg, hm]; dsimp only [List.cons_append, List.nil_append]
      pwp_vcg
      · rename_i hlb_nz
        have hlb0 : (lb == 0) = false := by simpa only [lb, bne, Bool.not_eq_true'] using hlb_nz
        pwp_call (by rfl : chkClosedEnv 211 = some _) decode_chk_expr_loose_bvar
          (expr_field_pwp chkClosedEnv 0x06800018 e g m)
        · rfl
        · intro _ ⟨hstk2, hg2, hm2⟩ rv2 htr2
          rw [hstk2] at htr2; simp only [takeResults_one_cons, Option.some.injEq] at htr2
          subst htr2; rw [hg2, hm2]; dsimp only [List.cons_append, List.nil_append]
          pwp_call (by rfl : chkClosedEnv 4 = some _) decode_v_set_error
            (set_error_pwp chkClosedEnv 7 e lb ⟨initLocals [7, e, lb], g, m, []⟩)
          · exact ⟨rfl, rfl, rfl⟩
          · intro _ ⟨_, hg3, _, _, _⟩ rv3 htr3
            rw [takeResults_zero_eq htr3]; dsimp only [List.nil_append]; pwp_vcg
            exact ⟨hg3, by simp only [henz, hlb0, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]⟩
      · rename_i hlb_z
        have hlb0 : (lb == 0) = true := by simpa only [lb, bne, Bool.not_eq_false'] using hlb_z
        pwp_call (by rfl : chkClosedEnv 212 = some _) decode_chk_expr_flags
          (expr_field_pwp chkClosedEnv 0x0680001C e g m)
        · rfl
        · intro _ ⟨hstk3, hg3, hm3⟩ rv3 htr3
          rw [hstk3] at htr3; simp only [takeResults_one_cons, Option.some.injEq] at htr3
          subst htr3; rw [hg3, hm3]; dsimp only [List.cons_append, List.nil_append]
          pwp_vcg
          · rename_i hfl_nz
            have hfl0 : ((fl &&& 1) == 0) = false := by simpa only [fl, bne, Bool.not_eq_true'] using hfl_nz
            pwp_call (by rfl : chkClosedEnv 4 = some _) decode_v_set_error
              (set_error_pwp chkClosedEnv 7 e 1 ⟨initLocals [7, e, 1], g, m, []⟩)
            · exact ⟨rfl, rfl, rfl⟩
            · intro _ ⟨_, hg4, _, _, _⟩ rv4 htr4
              rw [takeResults_zero_eq htr4]; dsimp only [List.nil_append]; pwp_vcg
              exact ⟨hg4, by simp only [henz, hlb0, hfl0, Bool.true_and, Bool.false_eq_true, ↓reduceIte]⟩
          · rename_i hfl_z
            have hfl0 : ((fl &&& 1) == 0) = true := by simpa only [fl, bne, Bool.not_eq_false'] using hfl_z
            simp only [henz, hlb0, hfl0, Bool.true_and, ↓reduceIte]

-- =============================================================================
-- Demo 11: `pwp_loop` + `pwp_vcg` — ZERO Termination Measure Required!
--   Compare Demo 6 (`countdown_loop_triple`, 18 lines + measure) vs 4 lines here!
-- =============================================================================

/-- Countdown loop proved in 4 lines via `pwp_loop` + `pwp_vcg` (NO termination measure!). -/
theorem countdown_loop_pwp (env : ModuleEnv) (g : Nat → UInt32) (m : ByteMem) :
    PartialTriple env
      (fun st => st.globals = g ∧ st.mem = m ∧ st.stack = [])
      [.loop .empty countdownLoopBody]
      (NormalPost (fun st' => st'.locals 0 = 0 ∧ st'.globals = g ∧ st'.mem = m ∧ st'.stack = [])) := by
  intro st hinit
  pwp_loop (fun s => s.globals = g ∧ s.mem = m ∧ s.stack = [])
  · exact hinit
  · rintro ⟨l, _, _, _⟩ ⟨rfl, rfl, rfl⟩
    unfold countdownLoopBody NormalPost; pwp_vcg
    rename_i hz; simpa only [bne_eq_false_iff_eq] using hz

/-- Kernel-style arena-scan loop (`while (mem[ptr] != 0) ptr += 4`) — impossible to prove
    in total correctness without a sentinel-existence axiom, trivial in 6 lines with `pwp_loop` + `pwp_vcg`! -/
def arenaScanLoopBody : List Instr :=
  [ .localGet 0, .i32Load 2 0,
    .ifElse .empty [
      .localGet 0, .i32Const 4, .i32Add, .localSet 0,
      .br 1
    ] [] ]

theorem arena_scan_loop_pwp (env : ModuleEnv) (g : Nat → UInt32) (m : ByteMem) :
    PartialTriple env
      (fun st => st.globals = g ∧ st.mem = m ∧ st.stack = [])
      [.loop .empty arenaScanLoopBody]
      (NormalPost (fun st' =>
        m.read32 (st'.locals 0) = 0 ∧ st'.globals = g ∧ st'.mem = m ∧ st'.stack = [])) := by
  intro st hinit
  pwp_loop (fun s => s.globals = g ∧ s.mem = m ∧ s.stack = [])
  · exact hinit
  · rintro ⟨l, _, _, _⟩ ⟨rfl, rfl, rfl⟩
    unfold arenaScanLoopBody NormalPost; pwp_vcg
    rename_i _hb hz; simpa only [bne_eq_false_iff_eq] using hz

end Proofs.VCGDemo
