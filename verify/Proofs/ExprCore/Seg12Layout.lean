import Proofs.ExprCore
import Proofs.ArenaAlloc.ExprHelpers
import Generated.AllKernelBytes
import GeneratedVerify.VerifyKernelBytes

/-!
  `Proofs.ExprCore.Seg12Layout` — **E1 Closure (Part 1): 3-Segment Expr Arena Layout,
  Canary Disjointness, `ExprArena3`, All 14 Getters, and `$expr_set_has_lp`**.

  Memory layout from `wat/00_header.wat` & `wat/01_core.wat` (`exprAddr e = 0x06800000 + (e <<< 5)`):
  - **Seg 0**: `e ∈ [0, 0x015FFFF0)`          → `[0x06800000, 0x327FFE00)` (below canary `0x327FFFFC`)
  - **Seg 1**: `e ∈ [0x02140000, 0x026BFFF0)` → `[0x49000000, 0x53FFFE00)` (below canary `0x53FFFFFC`)
  - **Seg 2**: `e ∈ [0x02E00000, 0x03CBFFF0)` → `[0x62800000, 0x7FFFFE00)` (below canary `0x7FFFFFFC`)
-/

namespace Proofs.ExprSeg12

open Wasm Kernel Spec Wasm.Hoare Wasm.VCG
open Proofs.ExprCore Proofs.ArenaAlloc Proofs.VerticalCore
open Generated.All GeneratedVerify

-- =============================================================================
-- 1. Three-Segment Expr Arena Layout & Exact Byte-Address Bounds
-- =============================================================================

def exprSeg0Limit : Nat := 0x015FFFF0
def exprSeg1Start : Nat := 0x02140000
def exprSeg1Limit : Nat := 0x026BFFF0
def exprSeg2Start : Nat := 0x02E00000
def exprSeg2Limit : Nat := 0x03CBFFF0

/-- Valid ExprId across all 3 non-contiguous Expr Arena segments (Seg 0, Seg 1, Seg 2). -/
def ExprIdValid3 (e : UInt32) : Prop :=
  e.toNat < exprSeg0Limit ∨
  (exprSeg1Start ≤ e.toNat ∧ e.toNat < exprSeg1Limit) ∨
  (exprSeg2Start ≤ e.toNat ∧ e.toNat < exprSeg2Limit)

/-- Exact segment-jump mapping performed by `$expr_alloc_node` on `$g_expr_cnt`. -/
def exprSegNext (id : UInt32) : Option UInt32 :=
  if id == 0x015FFFF0 then some 0x02140000
  else if id == 0x026BFFF0 then some 0x02E00000
  else if (0x03CBFFF0 : UInt32) ≤ id then none
  else some id

/-- Valid `$g_expr_cnt` state before `$expr_alloc_node`: either in a valid segment,
    or at one of the two segment-boundary jump triggers (`0x015FFFF0`, `0x026BFFF0`). -/
def ExprCntAllocable (id : UInt32) : Prop :=
  ExprIdValid3 id ∨ id = 0x015FFFF0 ∨ id = 0x026BFFF0

theorem ExprIdValid3.of_seg0 {e : UInt32} (h : e.toNat < Proofs.ExprCore.exprMaxEntries) :
    ExprIdValid3 e := Or.inl (by unfold exprSeg0Limit Proofs.ExprCore.exprMaxEntries at *; omega)

theorem ExprIdValid3.lt_seg2Limit {e : UInt32} (h : ExprIdValid3 e) : e.toNat < exprSeg2Limit := by
  rcases h with h0 | ⟨_, h1⟩ | ⟨_, h2⟩ <;>
    simp only [exprSeg0Limit, exprSeg1Limit, exprSeg2Limit] at * <;> omega

theorem ExprIdValid3.lt_hasLpMaxId {e : UInt32} (h : ExprIdValid3 e) :
    e.toNat < Kernel.exprHasLpMaxId := by
  have h2 := h.lt_seg2Limit; unfold exprSeg2Limit Kernel.exprHasLpMaxId at *; omega

theorem exprSegNext_valid {id dst : UInt32} (ha : ExprCntAllocable id) (hn : exprSegNext id = some dst) :
    ExprIdValid3 dst := by
  unfold exprSegNext at hn
  by_cases h1 : id == 0x015FFFF0
  · simp [h1] at hn; subst hn; right; left; unfold exprSeg1Start exprSeg1Limit; decide
  · by_cases h2 : id == 0x026BFFF0
    · simp [h1, h2] at hn; subst hn; right; right; unfold exprSeg2Start exprSeg2Limit; decide
    · simp [h1, h2] at hn; rcases hn with ⟨_, rfl⟩
      rcases ha with hv | rfl | rfl
      · exact hv
      · exact absurd rfl h1
      · exact absurd rfl h2

theorem exprShift5_toNat_seg12 (e : UInt32) (he : e.toNat < exprSeg2Limit) :
    (e <<< (5 : UInt32)).toNat = e.toNat * 32 := by
  rw [UInt32.toNat_shiftLeft]
  have h5 : (5 : UInt32).toNat % 32 = 5 := by decide
  rw [h5]; unfold exprSeg2Limit at he; omega

theorem exprShift5_mask_toNat_seg12 (e : UInt32) (he : e.toNat < exprSeg2Limit) :
    (e <<< (5 &&& 31 : UInt32)).toNat = e.toNat * 32 :=
  exprShift5_toNat_seg12 e he

theorem exprAddr_toNat_seg12 (e : UInt32) (he : e.toNat < exprSeg2Limit) :
    (Proofs.ExprCore.exprAddr e).toNat = 0x06800000 + e.toNat * 32 := by
  unfold Proofs.ExprCore.exprAddr
  rw [UInt32.toNat_add, exprShift5_toNat_seg12 e he]
  have hb : (0x06800000 : UInt32).toNat = 0x06800000 := by decide
  rw [hb]; unfold exprSeg2Limit at he; omega

theorem exprField_toNat_seg12 (e off : UInt32) (he : e.toNat < exprSeg2Limit) (hoff : off.toNat ≤ 28) :
    (Proofs.ExprCore.exprAddr e + off).toNat = 0x06800000 + e.toNat * 32 + off.toNat := by
  rw [UInt32.toNat_add, exprAddr_toNat_seg12 e he]
  unfold exprSeg2Limit at he; omega

theorem exprField_inBounds_seg12 (e off : UInt32) (he : ExprIdValid3 e) (hoff : off.toNat ≤ 28)
    (mem : ByteMem) (hmem : Kernel.memSizeBytes ≤ mem.sizeBytes) :
    (Proofs.ExprCore.exprAddr e + off).toNat + 4 ≤ mem.sizeBytes := by
  rw [exprField_toNat_seg12 e off he.lt_seg2Limit hoff]
  have hlt := he.lt_seg2Limit
  unfold exprSeg2Limit Kernel.memSizeBytes at *; omega

theorem exprAddr_seg_ranges {e : UInt32} (he : ExprIdValid3 e) :
    let a := (Proofs.ExprCore.exprAddr e).toNat
    (0x06800000 ≤ a ∧ a + 32 ≤ 0x327FFE00) ∨
    (0x49000000 ≤ a ∧ a + 32 ≤ 0x53FFFE00) ∨
    (0x62800000 ≤ a ∧ a + 32 ≤ 0x7FFFFE00) := by
  dsimp only; rw [exprAddr_toNat_seg12 e he.lt_seg2Limit]
  rcases he with h0 | ⟨h1a, h1b⟩ | ⟨h2a, h2b⟩
  · left; unfold exprSeg0Limit at h0; omega
  · right; left; unfold exprSeg1Start exprSeg1Limit at *; omega
  · right; right; unfold exprSeg2Start exprSeg2Limit at *; omega

/-- Every 32-byte Expr node in Seg 0, Seg 1, or Seg 2 is strictly disjoint from all 19 canaries. -/
theorem exprNode_rangeNotCanary_seg12 {e : UInt32} (he : ExprIdValid3 e) :
    Kernel.rangeNotCanary (Proofs.ExprCore.exprAddr e).toNat 32 := by
  intro c hc; have hr := exprAddr_seg_ranges he; dsimp only at hr
  unfold Kernel.canaryAddrs at hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals (simp only [UInt32.toNat_ofNat]; rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)

/-- Every 32-byte Expr node in Seg 0, Seg 1, or Seg 2 is disjoint from all non-Expr arenas. -/
theorem exprNode_disjoint_other_arenas {e : UInt32} (he : ExprIdValid3 e) :
    let a := (Proofs.ExprCore.exprAddr e).toNat
    (0x06800000 ≤ a) ∧ (a + 32 ≤ 0x32800000 ∨ 0x49000000 ≤ a) ∧
    (a + 32 ≤ 0x54000000 ∨ 0x62800000 ≤ a) ∧ (a + 32 ≤ 0x7FFFFFFC) := by
  have hr := exprAddr_seg_ranges he; dsimp only at hr ⊢
  rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

-- =============================================================================
-- 2. Three-Segment `ExprArena3` Denotation (Generalizing Seg-0 `ExprArena`)
-- =============================================================================

/-- 3-segment Expr Arena abstraction invariant (Seg 0 + Seg 1 + Seg 2). -/
structure ExprArena3 (mem : ByteMem) where
  valid         : UInt32 → Prop
  denote        : UInt32 → Spec.VExpr
  denoteLevel   : UInt32 → Spec.VLevel
  denoteLevels  : UInt32 → UInt32 → List Spec.VLevel
  valid_ne_zero : ∀ e, valid e → e ≠ 0
  valid_bound   : ∀ e, valid e → ExprIdValid3 e
  lbr_sound     : ∀ e, valid e → (mem.read32 (Proofs.ExprCore.exprAddr e + 24)).toNat = (denote e).looseBVarRange
  hasFVar_sound : ∀ e, valid e → ((mem.read32 (Proofs.ExprCore.exprAddr e + 28) &&& 1) != 0) = (denote e).containsFVar
  node_spec     : ∀ e, valid e →
    let base := Proofs.ExprCore.exprAddr e
    let tag  := mem.read32 base
    let a    := mem.read32 (base + 4)
    let b    := mem.read32 (base + 8)
    let c    := mem.read32 (base + 12)
    let d    := mem.read32 (base + 16)
    match denote e with
    | .bvar idx => tag = 0 ∧ a.toNat = idx
    | .fvar fid => tag = 1 ∧ a = fid
    | .sort lvl => tag = 2 ∧ denoteLevel a = lvl
    | .const n ls => tag = 3 ∧ a = n ∧ denoteLevels b c = ls
    | .app fn arg => tag = 4 ∧ valid a ∧ denote a = fn ∧ valid b ∧ denote b = arg
    | .lam n dom body bi => tag = 5 ∧ a = n ∧ valid b ∧ denote b = dom ∧ valid c ∧ denote c = body ∧ d = bi
    | .forallE n dom body bi => tag = 6 ∧ a = n ∧ valid b ∧ denote b = dom ∧ valid c ∧ denote c = body ∧ d = bi
    | .letE n ty val body => tag = 7 ∧ a = n ∧ valid b ∧ denote b = ty ∧ valid c ∧ denote c = val ∧ valid d ∧ denote d = body
    | .litNat la lb lc => tag = 8 ∧ a = la ∧ b = lb ∧ c = lc
    | .litStr s => tag = 9 ∧ a = s
    | .proj sn idx inner => tag = 10 ∧ a = sn ∧ b = idx ∧ valid c ∧ denote c = inner
    | .mdata inner => tag = 11 ∧ valid a ∧ denote a = inner

/-- Every Seg-0 `ExprArena` canonically embeds into 3-segment `ExprArena3`. -/
def ExprArena.toExprArena3 {mem : ByteMem} (A : Proofs.ExprCore.ExprArena mem) : ExprArena3 mem where
  valid := A.valid
  denote := A.denote
  denoteLevel := A.denoteLevel
  denoteLevels := A.denoteLevels
  valid_ne_zero := A.valid_ne_zero
  valid_bound := fun e hv => ExprIdValid3.of_seg0 (A.valid_bound e hv)
  lbr_sound := A.lbr_sound
  hasFVar_sound := A.hasFVar_sound
  node_spec := A.node_spec

-- =============================================================================
-- 3. All 14 `$chk_expr_*` & `$r2_expr_*` Getters Across Seg 0 / 1 / 2
--    on BOTH `allKernelEnv` AND `verifyKernelEnv`
-- =============================================================================

/-- Parametric 3-segment exact byte-addressing theorem for any single-field Expr getter. -/
theorem exprFieldGetter_seg12_exec (env : ModuleEnv) (rawBytes : List UInt8) (off : UInt32)
    (hdec : Decode.decodeBody rawBytes = some ⟨0, exprFieldGetterInstrs ((0x06800000 : UInt32) + off)⟩)
    (e : UInt32) (he : ExprIdValid3 e) (hoff : off.toNat ≤ 28)
    (gls : Nat → UInt32) (mem : ByteMem) (hmem : Kernel.memSizeBytes ≤ mem.sizeBytes) :
    byteExecRaw env 20 rawBytes [e] gls mem =
      some ([mem.read32 (Proofs.ExprCore.exprAddr e + off)], gls, mem) := by
  unfold byteExecRaw; rw [hdec]; dsimp only; unfold exprFieldGetterInstrs
  have haddr := exprField_addr_eq e off
  have heff := exprField_effectiveAddr_zero e off
  have hld : mem.load32 (Proofs.ExprCore.exprAddr e + off) = some (mem.read32 (Proofs.ExprCore.exprAddr e + off)) :=
    Kernel.load32_of_le mem _ (exprField_inBounds_seg12 e off he hoff mem hmem)
  simp only [byteEvalInstrs, byteEvalInstr, initLocals, List.getD,
    List.getElem?_cons_zero, Option.getD_some, haddr, heff, hld]

/-- Parametric 3-segment `WasmTriple` for calling any Expr getter `fidx` in `env`. -/
theorem exprFieldGetter_seg12_call (env : ModuleEnv) (fidx : Nat) (spec : FuncSpec) (off : UInt32)
    (henv : env fidx = some spec) (hnp : spec.numParams = 1) (hnr : spec.numResults = 1)
    (hdec : Decode.decodeBody spec.rawBytes = some ⟨0, exprFieldGetterInstrs ((0x06800000 : UInt32) + off)⟩)
    (e : UInt32) (he : ExprIdValid3 e) (hoff : off.toNat ≤ 28)
    (locs gls : Nat → UInt32) (mem : ByteMem) (rest : List UInt32)
    (hmem : Kernel.memSizeBytes ≤ mem.sizeBytes) :
    WasmTriple env
      (fun st => st = ⟨locs, gls, mem, e :: rest⟩)
      [.call fidx]
      (fun c st' => c = .normal ∧ st' = ⟨locs, gls, mem, mem.read32 (Proofs.ExprCore.exprAddr e + off) :: rest⟩) := by
  rintro _ rfl
  have haddr := exprField_addr_eq e off
  have heff := exprField_effectiveAddr_zero e off
  have hld : mem.load32 (Proofs.ExprCore.exprAddr e + off) = some (mem.read32 (Proofs.ExprCore.exprAddr e + off)) :=
    Kernel.load32_of_le mem _ (exprField_inBounds_seg12 e off he hoff mem hmem)
  have hbody : WasmTriple env
      (fun st => st = ⟨initLocals [e], gls, mem, []⟩)
      (exprFieldGetterInstrs ((0x06800000 : UInt32) + off))
      (FuncPost (fun st' => st'.stack = [mem.read32 (Proofs.ExprCore.exprAddr e + off)] ∧
        st'.globals = gls ∧ st'.mem = mem)) := by
    rintro _ rfl; unfold exprFieldGetterInstrs FuncPost WasmWP
    have hdet : byteEvalInstrs env 12 (exprFieldGetterInstrs ((0x06800000 : UInt32) + off))
        ⟨initLocals [e], gls, mem, []⟩ =
        .ok .normal ⟨initLocals [e], gls, mem, [mem.read32 (Proofs.ExprCore.exprAddr e + off)]⟩ := by
      simp only [exprFieldGetterInstrs, byteEvalInstrs, byteEvalInstr, initLocals, List.getD,
        List.getElem?_cons_zero, Option.getD_some, haddr, heff, hld]
    exact ⟨12, fun f hf => ⟨.normal, _, byteEvalInstrs_mono hdet hf, Or.inl rfl, rfl, rfl, rfl⟩⟩
  refine wp_call henv hdec (by simp [hnp, popArgs] : popArgs spec.numParams (e :: rest) = some ([e], rest)) (hbody _ rfl) ?_
  rintro st' ⟨hs', hg', hm'⟩
  refine ⟨[mem.read32 (Proofs.ExprCore.exprAddr e + off)], by simp [hnr, hs', takeResults], ?_⟩
  rw [hg', hm']; apply wp_nil; exact ⟨rfl, rfl⟩

/-- Lookup table of all 14 Expr getter `(funcIdx, fieldOffset)` pairs (7 `$r2_expr_*` + 7 `$chk_expr_*`). -/
def all14ExprGetters : List (Nat × UInt32) := [
  (123, 0x00), (124, 0x04), (125, 0x08), (126, 0x0C), (127, 0x10), (128, 0x18), (129, 0x1C),
  (206, 0x00), (207, 0x04), (208, 0x08), (209, 0x0C), (210, 0x10), (211, 0x18), (212, 0x1C)
]

set_option maxRecDepth 8192 in
private theorem all14_spec_all (p : Nat × UInt32) (hp : p ∈ all14ExprGetters) :
    ∃ spec, allKernelEnv p.1 = some spec ∧ spec.numParams = 1 ∧ spec.numResults = 1 ∧
      Decode.decodeBody spec.rawBytes = some ⟨0, exprFieldGetterInstrs ((0x06800000 : UInt32) + p.2)⟩ := by
  unfold all14ExprGetters at hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨_, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 8192 in
private theorem all14_spec_verify (p : Nat × UInt32) (hp : p ∈ all14ExprGetters) :
    ∃ spec, verifyKernelEnv p.1 = some spec ∧ spec.numParams = 1 ∧ spec.numResults = 1 ∧
      Decode.decodeBody spec.rawBytes = some ⟨0, exprFieldGetterInstrs ((0x06800000 : UInt32) + p.2)⟩ := by
  unfold all14ExprGetters at hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨_, rfl, rfl, rfl, rfl⟩

/-- **All 14 `$r2_expr_*` & `$chk_expr_*` Getters Soundness Across Seg 0 / 1 / 2 on `allKernelEnv`**. -/
theorem all14_expr_getters_seg12_all (p : Nat × UInt32) (hp : p ∈ all14ExprGetters)
    (e : UInt32) (he : ExprIdValid3 e) (locs gls : Nat → UInt32) (mem : ByteMem)
    (rest : List UInt32) (hmem : Kernel.memSizeBytes ≤ mem.sizeBytes) :
    WasmTriple allKernelEnv
      (fun st => st = ⟨locs, gls, mem, e :: rest⟩)
      [.call p.1]
      (fun c st' => c = .normal ∧ st' = ⟨locs, gls, mem, mem.read32 (Proofs.ExprCore.exprAddr e + p.2) :: rest⟩) := by
  obtain ⟨spec, henv, hnp, hnr, hdec⟩ := all14_spec_all p hp
  have hoff : p.2.toNat ≤ 28 := by
    unfold all14ExprGetters at hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact exprFieldGetter_seg12_call allKernelEnv p.1 spec p.2 henv hnp hnr hdec e he hoff locs gls mem rest hmem

/-- **All 14 `$r2_expr_*` & `$chk_expr_*` Getters Soundness Across Seg 0 / 1 / 2 on `verifyKernelEnv`**. -/
theorem all14_expr_getters_seg12_verify (p : Nat × UInt32) (hp : p ∈ all14ExprGetters)
    (e : UInt32) (he : ExprIdValid3 e) (locs gls : Nat → UInt32) (mem : ByteMem)
    (rest : List UInt32) (hmem : Kernel.memSizeBytes ≤ mem.sizeBytes) :
    WasmTriple verifyKernelEnv
      (fun st => st = ⟨locs, gls, mem, e :: rest⟩)
      [.call p.1]
      (fun c st' => c = .normal ∧ st' = ⟨locs, gls, mem, mem.read32 (Proofs.ExprCore.exprAddr e + p.2) :: rest⟩) := by
  obtain ⟨spec, henv, hnp, hnr, hdec⟩ := all14_spec_verify p hp
  have hoff : p.2.toNat ≤ 28 := by
    unfold all14ExprGetters at hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact exprFieldGetter_seg12_call verifyKernelEnv p.1 spec p.2 henv hnp hnr hdec e he hoff locs gls mem rest hmem


end Proofs.ExprSeg12
