import Proofs.NdjsonEntry.ParseLineMonoHelpers
import Proofs.NdjsonEntry.IdMaps

/-!
  `Proofs.NdjsonEntry.ParseLineLexers` — Wave 28 Track B3:
  Zero-hypothesis `CalleeMonoNdjInv verifyTypedKernelEnv` discharges from real
  `build/lean_kernel_verify.wasm` bytecode for:
  - All 16 zero-store NDJSON lexers & ID-map getters (`5, 295, 296, 298, 300, 302, 303, 304,
    306, 307, 308, 309, 312, 313, 314, 326`) — including self-recursive `$ndj_skip_value` (`314`)!
  - All 3 NDJSON ID-map setters (`297` `$ndj_name_set`, `299` `$ndj_lvl_set`, `301` `$ndj_expr_set`)!
-/

namespace Proofs.NdjsonEntry

open Wasm Wasm.Hoare Wasm.TypedDecode Kernel Spec Generated.Vertical GeneratedVerify
open Proofs.VerticalCore Proofs.VerticalF3

local macro "tstep" : tactic => `(tactic| (refine tpwp_prim rfl ?_; dsimp only))

section LexerLookups
set_option maxRecDepth 2048
private theorem vke_5   : verifyKernelEnv 5   = some GeneratedVerify.spec_5   := rfl
private theorem vke_296 : verifyKernelEnv 296 = some GeneratedVerify.spec_296 := rfl
private theorem vke_297 : verifyKernelEnv 297 = some GeneratedVerify.spec_297 := rfl
private theorem vke_298 : verifyKernelEnv 298 = some GeneratedVerify.spec_298 := rfl
private theorem vke_299 : verifyKernelEnv 299 = some GeneratedVerify.spec_299 := rfl
private theorem vke_300 : verifyKernelEnv 300 = some GeneratedVerify.spec_300 := rfl
private theorem vke_301 : verifyKernelEnv 301 = some GeneratedVerify.spec_301 := rfl
private theorem vke_302 : verifyKernelEnv 302 = some GeneratedVerify.spec_302 := rfl
private theorem vke_303 : verifyKernelEnv 303 = some GeneratedVerify.spec_303 := rfl
private theorem vke_304 : verifyKernelEnv 304 = some GeneratedVerify.spec_304 := rfl
private theorem vke_326 : verifyKernelEnv 326 = some GeneratedVerify.spec_326 := rfl
private theorem vs_297  : GeneratedVerify.spec_297.rawBytes = Generated.All.spec_297.rawBytes := rfl
private theorem vs_299  : GeneratedVerify.spec_299.rawBytes = Generated.All.spec_299.rawBytes := rfl
private theorem vs_301  : GeneratedVerify.spec_301.rawBytes = Generated.All.spec_301.rawBytes := rfl
end LexerLookups

-- =============================================================================
-- 1. Zero-Store NDJSON Lexers & Getters (16 Functions, Zero Hypotheses)
-- =============================================================================

theorem verify_get_error_mono : CalleeMonoNdjInv verifyTypedKernelEnv 5 :=
  calleeMonoNdjInv_of_checkSpec (callOk := fun _ => false) (verifyTyped_funcs_of_eq vke_5)
    (by rw [checkSpecSafeCalls_eq_fast]; rfl) (fun _ h => nomatch h)

theorem verify_ndj_err_mono : CalleeMonoNdjInv verifyTypedKernelEnv 295 :=
  calleeMonoNdjInv_of_checkSpec (callOk := fun f => f == 4) (verifyTyped_funcs_of_eq verifyKernelEnv_ndj_err)
    (by rw [checkSpecSafeCalls_eq_fast]; rfl) (fun f hf => by simp only [beq_iff_eq] at hf; subst hf; exact verify_set_error_mono)

theorem verify_ndj_name_get_mono : CalleeMonoNdjInv verifyTypedKernelEnv 296 :=
  calleeMonoNdjInv_of_checkSpec (callOk := fun f => f == 4) (verifyTyped_funcs_of_eq vke_296)
    (by rw [checkSpecSafeCalls_eq_fast]; rfl) (fun f hf => by simp only [beq_iff_eq] at hf; subst hf; exact verify_set_error_mono)

theorem verify_ndj_lvl_get_mono : CalleeMonoNdjInv verifyTypedKernelEnv 298 :=
  calleeMonoNdjInv_of_checkSpec (callOk := fun f => f == 4) (verifyTyped_funcs_of_eq vke_298)
    (by rw [checkSpecSafeCalls_eq_fast]; rfl) (fun f hf => by simp only [beq_iff_eq] at hf; subst hf; exact verify_set_error_mono)

theorem verify_ndj_expr_get_mono : CalleeMonoNdjInv verifyTypedKernelEnv 300 :=
  calleeMonoNdjInv_of_checkSpec (callOk := fun f => f == 4) (verifyTyped_funcs_of_eq vke_300)
    (by rw [checkSpecSafeCalls_eq_fast]; rfl) (fun f hf => by simp only [beq_iff_eq] at hf; subst hf; exact verify_set_error_mono)

theorem verify_ndj_peek_mono : CalleeMonoNdjInv verifyTypedKernelEnv 306 :=
  calleeMonoNdjInv_of_checkSpec (callOk := fun f => f == 305) (verifyTyped_funcs_of_eq verifyKernelEnv_ndj_peek)
    (by rw [checkSpecSafeCalls_eq_fast]; rfl) (fun f hf => by simp only [beq_iff_eq] at hf; subst hf; exact verify_ndj_skip_ws_mono)

theorem verify_ndj_expect_mono : CalleeMonoNdjInv verifyTypedKernelEnv 307 :=
  calleeMonoNdjInv_of_checkSpec (callOk := fun f => f == 295 || f == 305) (verifyTyped_funcs_of_eq verifyKernelEnv_ndj_expect)
    (by rw [checkSpecSafeCalls_eq_fast]; rfl)
    (fun f hf => by simp only [Bool.or_eq_true, beq_iff_eq] at hf; rcases hf with rfl | rfl; exact verify_ndj_err_mono; exact verify_ndj_skip_ws_mono)

theorem verify_ndj_obj_next_mono : CalleeMonoNdjInv verifyTypedKernelEnv 308 :=
  calleeMonoNdjInv_of_checkSpec (callOk := fun f => f == 295 || f == 306) (verifyTyped_funcs_of_eq verifyKernelEnv_ndj_obj_next)
    (by rw [checkSpecSafeCalls_eq_fast]; rfl)
    (fun f hf => by simp only [Bool.or_eq_true, beq_iff_eq] at hf; rcases hf with rfl | rfl; exact verify_ndj_err_mono; exact verify_ndj_peek_mono)

set_option maxRecDepth 8192 in
theorem verify_ndj_hex4_mono : CalleeMonoNdjInv verifyTypedKernelEnv 309 :=
  calleeMonoNdjInv_of_checkSpec (callOk := fun _ => false) (verifyTyped_funcs_of_eq verifyKernelEnv_ndj_hex4)
    (by rw [checkSpecSafeCalls_eq_fast]; rfl) (fun _ h => nomatch h)

set_option maxRecDepth 8192 in
theorem verify_ndj_read_u32_mono : CalleeMonoNdjInv verifyTypedKernelEnv 312 :=
  calleeMonoNdjInv_of_checkSpec (callOk := fun f => f == 295 || f == 305) (verifyTyped_funcs_of_eq verifyKernelEnv_ndj_read_u32)
    (by rw [checkSpecSafeCalls_eq_fast]; rfl)
    (fun f hf => by simp only [Bool.or_eq_true, beq_iff_eq] at hf; rcases hf with rfl | rfl; exact verify_ndj_err_mono; exact verify_ndj_skip_ws_mono)

set_option maxRecDepth 8192 in
theorem verify_ndj_read_bool_mono : CalleeMonoNdjInv verifyTypedKernelEnv 313 :=
  calleeMonoNdjInv_of_checkSpec (callOk := fun f => f == 295 || f == 305) (verifyTyped_funcs_of_eq verifyKernelEnv_ndj_read_bool)
    (by rw [checkSpecSafeCalls_eq_fast]; rfl)
    (fun f hf => by simp only [Bool.or_eq_true, beq_iff_eq] at hf; rcases hf with rfl | rfl; exact verify_ndj_err_mono; exact verify_ndj_skip_ws_mono)

theorem verify_ndj_read_name_mono : CalleeMonoNdjInv verifyTypedKernelEnv 302 :=
  calleeMonoNdjInv_of_checkSpec (callOk := fun f => f == 296 || f == 312) (verifyTyped_funcs_of_eq vke_302)
    (by rw [checkSpecSafeCalls_eq_fast]; rfl)
    (fun f hf => by simp only [Bool.or_eq_true, beq_iff_eq] at hf; rcases hf with rfl | rfl; exact verify_ndj_name_get_mono; exact verify_ndj_read_u32_mono)

theorem verify_ndj_read_lvl_mono : CalleeMonoNdjInv verifyTypedKernelEnv 303 :=
  calleeMonoNdjInv_of_checkSpec (callOk := fun f => f == 298 || f == 312) (verifyTyped_funcs_of_eq vke_303)
    (by rw [checkSpecSafeCalls_eq_fast]; rfl)
    (fun f hf => by simp only [Bool.or_eq_true, beq_iff_eq] at hf; rcases hf with rfl | rfl; exact verify_ndj_lvl_get_mono; exact verify_ndj_read_u32_mono)

theorem verify_ndj_read_expr_mono : CalleeMonoNdjInv verifyTypedKernelEnv 304 :=
  calleeMonoNdjInv_of_checkSpec (callOk := fun f => f == 300 || f == 312) (verifyTyped_funcs_of_eq vke_304)
    (by rw [checkSpecSafeCalls_eq_fast]; rfl)
    (fun f hf => by simp only [Bool.or_eq_true, beq_iff_eq] at hf; rcases hf with rfl | rfl; exact verify_ndj_expr_get_mono; exact verify_ndj_read_u32_mono)

set_option maxRecDepth 8192 in
theorem verify_ndj_skip_value_mono : CalleeMonoNdjInv verifyTypedKernelEnv 314 :=
  calleeMonoNdjInv_of_checkSpec_selfRec (callOk := fun f => f == 295 || f == 305 || f == 306 || f == 307)
    (verifyTyped_funcs_of_eq verifyKernelEnv_ndj_skip_value) (by rw [checkSpecSafeCalls_eq_fast]; rfl)
    (fun f hf => by
      simp only [Bool.or_eq_true, beq_iff_eq] at hf
      rcases hf with ((rfl | rfl) | rfl) | rfl
      · exact verify_ndj_err_mono
      · exact verify_ndj_skip_ws_mono
      · exact verify_ndj_peek_mono
      · exact verify_ndj_expect_mono)

set_option maxRecDepth 8192 in
theorem verify_ndj_scan_u32_mono : CalleeMonoNdjInv verifyTypedKernelEnv 326 :=
  calleeMonoNdjInv_of_checkSpec (callOk := fun _ => false) (verifyTyped_funcs_of_eq vke_326)
    (by rw [checkSpecSafeCalls_eq_fast]; rfl) (fun _ h => nomatch h)

-- =============================================================================
-- 2. All 3 ID-Map Setters (`297`, `299`, `301`) — Direct `TPWP` on `NdjScratchRegion`
-- =============================================================================

private theorem tpwp_call_set_error_mono {is loc gv m env0 a b c Q}
    (hInv : NdjKernelInv m (unliftGlobals gv) env0)
    (hCont : ∀ st' : TypedState, (∃ ext, NdjKernelInv st'.mem (unliftGlobals st'.globals) (ext ++ env0)) →
      TPWP verifyTypedKernelEnv is { locals := loc, globals := st'.globals, mem := st'.mem, stack := [] } Q) :
    TPWP verifyTypedKernelEnv (.call FuncId.set_error :: is)
      { locals := loc, globals := gv, mem := m, stack := [.i32 c, .i32 b, .i32 a] } Q := by
  have hfn := verifyTyped_funcs_of_eq verifyKernelEnv_set_error
  have hdec : TypedDecode.decodeTypedBody GeneratedVerify.spec_4.rawBytes =
      some ⟨[], [.i32Const 0, .i32Load 2 0, .i32Eqz, .localGet 0, .i32Eqz, .i32Or,
        .ifElse .empty [.i32Const 0, .localGet 0, .i32Store 2 0, .i32Const 4, .localGet 1, .i32Store 2 0,
          .i32Const 8, .localGet 2, .i32Store 2 0] []]⟩ := by
    simpa [liftBody, liftInstr, liftBlockType] using
      TypedDecode.decodeBody_implies_typed (rfl : Decode.decodeBody GeneratedVerify.spec_4.rawBytes = _)
  refine tpwp_call_spec (args := [.i32 c, .i32 b, .i32 a]) (callerStk := []) hfn hdec rfl rfl ?_
  refine tpwp_conseq (verify_set_error_tpwp_ndj [.i32 a, .i32 b, .i32 c] gv m env0 hInv) ?_
  intro ctrl st' h; cases ctrl with
  | br _ => exact False.elim h
  | normal | ret =>
    intro retVals htk _
    have hnr4 : GeneratedVerify.spec_4.numResults = 0 := rfl
    simp only [liftSpec, List.length_replicate, hnr4, takeTypedVals, Option.some.injEq] at htk; subst htk
    exact hCont st' ⟨[], h⟩

private theorem shl2_toNat' (x : UInt32) (hx : x.toNat < 2 ^ 30) :
    (x <<< (2 &&& 31)).toNat = x.toNat * 4 := by
  rw [UInt32.toNat_shiftLeft]
  have h2 : (2 &&& 31 : UInt32).toNat % 32 = 2 := by decide
  rw [h2, Nat.shiftLeft_eq]; omega

private theorem effAddr_toNat {addr off ea : UInt32} (h : effectiveAddr addr off = some ea) :
    ea.toNat = addr.toNat + off.toNat := by
  unfold effectiveAddr at h; split at h
  · simp only [Option.some.injEq] at h; subst h; rw [UInt32.toNat_add]; omega
  · cases h

private theorem u32_lt_of_ge_false {a b : UInt32} (h : (boolToU32 (decide (b ≤ a)) != 0) = false) :
    a.toNat < b.toNat :=
  Nat.lt_of_not_ge (fun hge => by have : b ≤ a := UInt32.le_iff_toNat_le.mpr hge; simp [boolToU32, this] at h)

private theorem u32_lt_of_lt_true {a b : UInt32} (h : (boolToU32 (decide (a < b)) != 0) = true) :
    a.toNat < b.toNat := by
  have hlt : a < b := by by_cases hc : a < b; exact hc; simp [boolToU32, hc] at h
  exact UInt32.lt_iff_toNat_lt.mp hlt

private theorem u32_ge_of_lt_false {a b : UInt32} (h : (boolToU32 (decide (a < b)) != 0) = false) :
    b.toNat ≤ a.toNat :=
  Nat.le_of_not_lt (fun hlt => by have : a < b := UInt32.lt_iff_toNat_lt.mpr hlt; simp [boolToU32, this] at h)

/-- `$ndj_lvl_set` (`spec_299`) satisfies `CalleeMonoNdjInv verifyTypedKernelEnv 299`. -/
theorem verify_ndj_lvl_set_mono : CalleeMonoNdjInv verifyTypedKernelEnv 299 := by
  intro spec body args gv0 m0 env0 hfn hdec hInv0
  rw [verifyTyped_funcs_of_eq vke_299] at hfn; cases hfn
  have hd : TypedDecode.decodeTypedBody GeneratedVerify.spec_299.rawBytes = some (liftBody ⟨0, ndjLvlSetInstrs⟩) := by
    rw [vs_299]; exact TypedDecode.decodeBody_implies_typed decode_ndj_lvl_set
  dsimp only [liftSpec] at hdec; rw [hd] at hdec; cases hdec
  dsimp only [liftBody, List.replicate]; unfold ndjLvlSetInstrs
  simp only [List.map_cons, List.map_nil, liftInstr, liftBlockType]
  tstep
  cases h0 : initTypedLocals args [] 0 with
  | i64 _ =>
    tstep; apply tpwp_cons; intro fuel _ _ hev
    cases fuel with | zero => simp [typedEvalInstr] at hev | succ _ => simp [typedEvalInstr, evalTypedPrim] at hev
  | i32 idx =>
    tstep; tstep; apply tpwp_ifElse_void
    · intro _; tstep; tstep; tstep; rw [h0]
      refine tpwp_call_set_error_mono hInv0 (fun st' ⟨ext, hI'⟩ => ?_)
      tstep; apply tpwp_ret; intro _; exact ⟨ext, hI'⟩
    · intro hlt
      have hIdxLt := u32_lt_of_ge_false hlt
      apply tpwp_nil; tstep; tstep; rw [h0]; tstep; tstep; tstep; tstep
      cases h1 : initTypedLocals args [] 1 with
      | i64 _ =>
        apply tpwp_cons; intro fuel _ _ hev
        cases fuel with | zero => simp [typedEvalInstr] at hev | succ _ => simp [typedEvalInstr, evalTypedPrim] at hev
      | i32 val =>
        apply tpwp_store32_ndj; intro ea m1 hea hst1
        have h104 : (1048576 : UInt32).toNat = 1048576 := by decide
        have hEa := effAddr_toNat hea; have hSh := shl2_toNat' idx (by omega)
        have hAddr : ((0x3C800000 : UInt32) + (idx <<< (2 &&& 31))).toNat = 0x3C800000 + idx.toNat * 4 := by
          rw [UInt32.toNat_add, hSh]; have hb : (0x3C800000 : UInt32).toNat = 0x3C800000 := by decide
          rw [hb]; omega
        have h0n : (0 : UInt32).toNat = 0 := rfl
        have hI1 := ndjKernelInv_store32 hst1 (by omega) (fun k hk => Or.inr (Or.inl (by omega))) hInv0
        tstep; apply tpwp_nil; intro _; exact ⟨[], hI1⟩

/-- `$ndj_name_set` (`spec_297`) satisfies `CalleeMonoNdjInv verifyTypedKernelEnv 297`. -/
theorem verify_ndj_name_set_mono : CalleeMonoNdjInv verifyTypedKernelEnv 297 := by
  intro spec body args gv0 m0 env0 hfn hdec hInv0
  rw [verifyTyped_funcs_of_eq vke_297] at hfn; cases hfn
  have hd : TypedDecode.decodeTypedBody GeneratedVerify.spec_297.rawBytes = some (liftBody ⟨0, ndjNameSetInstrs⟩) := by
    rw [vs_297]; exact TypedDecode.decodeBody_implies_typed decode_ndj_name_set
  dsimp only [liftSpec] at hdec; rw [hd] at hdec; cases hdec
  dsimp only [liftBody, List.replicate]; unfold ndjNameSetInstrs
  simp only [List.map_cons, List.map_nil, liftInstr, liftBlockType]
  tstep
  cases h0 : initTypedLocals args [] 0 with
  | i64 _ =>
    tstep; apply tpwp_cons; intro fuel _ _ hev
    cases fuel with | zero => simp [typedEvalInstr] at hev | succ _ => simp [typedEvalInstr, evalTypedPrim] at hev
  | i32 idx =>
    tstep; tstep; apply tpwp_ifElse_void
    · intro hlt
      have hIdxLt := u32_lt_of_lt_true hlt
      have h2m : (2097152 : UInt32).toNat = 2097152 := by decide
      tstep; rw [h0]; tstep; tstep; tstep
      cases h1 : initTypedLocals args [] 1 with
      | i64 _ =>
        apply tpwp_cons; intro fuel _ _ hev
        cases fuel with | zero => simp [typedEvalInstr] at hev | succ _ => simp [typedEvalInstr, evalTypedPrim] at hev
      | i32 val =>
        apply tpwp_store32_ndj; intro ea m1 hea hst1
        have hEa := effAddr_toNat hea; have hSh := shl2_toNat' idx (by omega)
        have hb : (0x3C000000 : UInt32).toNat = 0x3C000000 := by decide
        have hI1 := ndjKernelInv_store32 hst1 (by omega) (fun k hk => Or.inr (Or.inl (by omega))) hInv0
        tstep; apply tpwp_ret; intro _; exact ⟨[], hI1⟩
    · intro hge1
      have hIdxGe := u32_ge_of_lt_false hge1
      have h2m : (2097152 : UInt32).toNat = 2097152 := by decide
      apply tpwp_nil; tstep; rw [h0]; tstep; tstep; apply tpwp_ifElse_void
      · intro _; tstep; tstep; tstep; rw [h0]
        refine tpwp_call_set_error_mono hInv0 (fun st' ⟨ext, hI'⟩ => ?_)
        tstep; apply tpwp_ret; intro _; exact ⟨ext, hI'⟩
      · intro hlt2
        have hIdxLt := u32_lt_of_ge_false hlt2
        have h4m : (4194304 : UInt32).toNat = 4194304 := by decide
        apply tpwp_nil; tstep; rw [h0]; tstep; tstep; tstep; tstep; tstep
        cases h1 : initTypedLocals args [] 1 with
        | i64 _ =>
          apply tpwp_cons; intro fuel _ _ hev
          cases fuel with | zero => simp [typedEvalInstr] at hev | succ _ => simp [typedEvalInstr, evalTypedPrim] at hev
        | i32 val =>
          apply tpwp_store32_ndj; intro ea m1 hea hst1
          have hSub : (idx - 2097152).toNat = idx.toNat - 2097152 := by
            rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by omega))]; omega
          have hEa := effAddr_toNat hea; have hSh := shl2_toNat' (idx - 2097152) (by omega)
          have hb : (0x40400000 : UInt32).toNat = 0x40400000 := by decide
          have hI1 := ndjKernelInv_store32 hst1 (by omega) (fun k hk => Or.inr (Or.inl (by omega))) hInv0
          tstep; apply tpwp_nil; intro _; exact ⟨[], hI1⟩

/-- `$ndj_expr_set` (`spec_301`) satisfies `CalleeMonoNdjInv verifyTypedKernelEnv 301`. -/
theorem verify_ndj_expr_set_mono : CalleeMonoNdjInv verifyTypedKernelEnv 301 := by
  intro spec body args gv0 m0 env0 hfn hdec hInv0
  rw [verifyTyped_funcs_of_eq vke_301] at hfn; cases hfn
  have hd : TypedDecode.decodeTypedBody GeneratedVerify.spec_301.rawBytes = some (liftBody ⟨0, ndjExprSetInstrs⟩) := by
    rw [vs_301]; exact TypedDecode.decodeBody_implies_typed decode_ndj_expr_set
  dsimp only [liftSpec] at hdec; rw [hd] at hdec; cases hdec
  dsimp only [liftBody, List.replicate]; unfold ndjExprSetInstrs
  simp only [List.map_cons, List.map_nil, liftInstr, liftBlockType]
  tstep
  cases h0 : initTypedLocals args [] 0 with
  | i64 _ =>
    tstep; apply tpwp_cons; intro fuel _ _ hev
    cases fuel with | zero => simp [typedEvalInstr] at hev | succ _ => simp [typedEvalInstr, evalTypedPrim] at hev
  | i32 idx =>
    have hTail : ∀ (mA : ByteMem), NdjKernelInv mA (unliftGlobals gv0) env0 →
        TPWP verifyTypedKernelEnv
          [.localGet 0, .globalGet NdjGlobal.maxIe, .i32GtU,
           .ifElse .empty [.localGet 0, .globalSet NdjGlobal.maxIe] [], .i32Const 1]
          { locals := initTypedLocals args [], globals := gv0, mem := mA, stack := [] }
          (fun c st' => (c = .normal ∨ c = .ret) →
            ∃ ext, NdjKernelInv st'.mem (unliftGlobals st'.globals) (ext ++ env0)) := by
      intro mA hInvA fuel c st' hev _
      exact typedEvalInstrs_safeCalls_mono verifyTypedKernelEnv (fun _ => false) (fun _ h => nomatch h)
        fuel _ _ env0 c st' (by decide) hInvA hev
    tstep; tstep; apply tpwp_ifElse_void
    · intro hlt
      have hIdxLt := u32_lt_of_lt_true hlt
      have h33m : (33554431 : UInt32).toNat = 33554431 := by decide
      tstep; rw [h0]; tstep; tstep; tstep
      cases h1 : initTypedLocals args [] 1 with
      | i64 _ =>
        apply tpwp_cons; intro fuel _ _ hev
        cases fuel with | zero => simp [typedEvalInstr] at hev | succ _ => simp [typedEvalInstr, evalTypedPrim] at hev
      | i32 val =>
        apply tpwp_store32_ndj; intro ea m1 hea hst1
        have hEa := effAddr_toNat hea; have hSh := shl2_toNat' idx (by omega)
        have hb : (0x54000000 : UInt32).toNat = 0x54000000 := by decide
        have hI1 := ndjKernelInv_store32 hst1 (by omega) (fun k hk => Or.inr (Or.inr (by omega))) hInv0
        apply tpwp_nil; exact hTail m1 hI1
    · intro hge1
      have hIdxGe := u32_ge_of_lt_false hge1
      have h33m : (33554431 : UInt32).toNat = 33554431 := by decide
      tstep; rw [h0]; tstep; tstep; apply tpwp_ifElse_void
      · intro _; tstep; tstep; tstep; rw [h0]
        refine tpwp_call_set_error_mono hInv0 (fun st' ⟨ext, hI'⟩ => ?_)
        tstep; apply tpwp_ret; intro _; exact ⟨ext, hI'⟩
      · intro hlt2
        have hIdxLt := u32_lt_of_ge_false hlt2
        have h48m : (48234495 : UInt32).toNat = 48234495 := by decide
        apply tpwp_nil; tstep; rw [h0]; tstep; tstep; tstep; tstep; tstep
        cases h1 : initTypedLocals args [] 1 with
        | i64 _ =>
          apply tpwp_cons; intro fuel _ _ hev
          cases fuel with | zero => simp [typedEvalInstr] at hev | succ _ => simp [typedEvalInstr, evalTypedPrim] at hev
        | i32 val =>
          apply tpwp_store32_ndj; intro ea m1 hea hst1
          have hSub : (idx - 33554431).toNat = idx.toNat - 33554431 := by
            rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by omega))]; omega
          have hEa := effAddr_toNat hea; have hSh := shl2_toNat' (idx - 33554431) (by omega)
          have hb : (0x3CC00000 : UInt32).toNat = 0x3CC00000 := by decide
          have hI1 := ndjKernelInv_store32 hst1 (by omega) (fun k hk => Or.inr (Or.inl (by omega))) hInv0
          apply tpwp_nil; exact hTail m1 hI1

end Proofs.NdjsonEntry
