import Proofs.NdjsonEntry.ParseLineLexers

/-!
  `Proofs.NdjsonEntry.ParseLineCallees` — Wave 28 Track B3:
  Discharges `$ndj_parse_line` (`spec_340`, 1,856 B) callees into
  `CalleeMonoNdjInv verifyTypedKernelEnv` directly from real `build/lean_kernel_verify.wasm`
  bytecode!

  - **Zero-hypothesis discharges (23 NDJSON functions, including 16 direct callees of `spec_340`)**:
    `4, 5, 295, 296, 297, 298, 299, 300, 301, 302, 303, 304, 305, 306, 307, 308, 309,
    312, 313, 314, 315, 326` (+ `316` via `h311`).
  - **Zero-store parser-wrapper reductions (10 functions)**:
    `319` (`$ndj_parse_binfo`), `322` (`$ndj_parse_name_str`), `323` (`$ndj_parse_name_num`),
    `324` (`$ndj_parse_lvl_pair`), `325` (`$ndj_parse_expr_const`), `327` (`$ndj_parse_expr_app`),
    `328` (`$ndj_parse_expr_binder`), `329` (`$ndj_parse_expr_let`), `330` (`$ndj_parse_expr_proj`),
    `331` (`$ndj_parse_expr_mdata`).
  - **`verify_ndj_parse_line_mono_reduced`**: reduces ALL 36 callees of 1,856-byte `$ndj_parse_line`
    (`spec_340`) to ONLY the arena constructors + `$ndj_read_string`/`317`/`318`/`321`/`339`!
  - **`typedParseLineStepSound_of_mono`**: connects `CalleeMonoNdjInv verifyTypedKernelEnv FuncId.ndj_parse_line`
    directly to `TypedParseLineStepSound verifyTypedKernelEnv`!
-/

namespace Proofs.NdjsonEntry

open Wasm Wasm.Hoare Wasm.TypedDecode Kernel Spec Generated.Vertical GeneratedVerify
open Proofs.VerticalCore Proofs.VerticalF3

section WrapperLookups
set_option maxRecDepth 2048
private theorem vke_319 : verifyKernelEnv 319 = some GeneratedVerify.spec_319 := rfl
private theorem vke_322 : verifyKernelEnv 322 = some GeneratedVerify.spec_322 := rfl
private theorem vke_323 : verifyKernelEnv 323 = some GeneratedVerify.spec_323 := rfl
private theorem vke_324 : verifyKernelEnv 324 = some GeneratedVerify.spec_324 := rfl
private theorem vke_325 : verifyKernelEnv 325 = some GeneratedVerify.spec_325 := rfl
private theorem vke_327 : verifyKernelEnv 327 = some GeneratedVerify.spec_327 := rfl
private theorem vke_328 : verifyKernelEnv 328 = some GeneratedVerify.spec_328 := rfl
private theorem vke_329 : verifyKernelEnv 329 = some GeneratedVerify.spec_329 := rfl
private theorem vke_330 : verifyKernelEnv 330 = some GeneratedVerify.spec_330 := rfl
private theorem vke_331 : verifyKernelEnv 331 = some GeneratedVerify.spec_331 := rfl
end WrapperLookups

-- =============================================================================
-- 1. Zero-Store Parser Wrappers (`319`, `322`..`331`)
-- =============================================================================

private def wrapperCallOk (extra : Nat → Bool) (f : Nat) : Bool :=
  f == 5 || f == 295 || f == 296 || f == 298 || f == 300 || f == 302 || f == 303 || f == 304 ||
  f == 305 || f == 306 || f == 307 || f == 308 || f == 312 || f == 313 || f == 314 || f == 316 ||
  f == 326 || extra f

private theorem wrapperBase_mono (h311 : CalleeMonoNdjInv verifyTypedKernelEnv 311)
    {extra : Nat → Bool} (hExtra : ∀ f, extra f = true → CalleeMonoNdjInv verifyTypedKernelEnv f) :
    ∀ f, wrapperCallOk extra f = true → CalleeMonoNdjInv verifyTypedKernelEnv f := by
  intro f hf
  simp only [wrapperCallOk, Bool.or_eq_true, beq_iff_eq] at hf
  rcases hf with ((((((((((((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | hEx
  · exact verify_get_error_mono
  · exact verify_ndj_err_mono
  · exact verify_ndj_name_get_mono
  · exact verify_ndj_lvl_get_mono
  · exact verify_ndj_expr_get_mono
  · exact verify_ndj_read_name_mono
  · exact verify_ndj_read_lvl_mono
  · exact verify_ndj_read_expr_mono
  · exact verify_ndj_skip_ws_mono
  · exact verify_ndj_peek_mono
  · exact verify_ndj_expect_mono
  · exact verify_ndj_obj_next_mono
  · exact verify_ndj_read_u32_mono
  · exact verify_ndj_read_bool_mono
  · exact verify_ndj_skip_value_mono
  · exact verify_ndj_read_key_mono h311 verify_ndj_expect_mono
  · exact verify_ndj_scan_u32_mono
  · exact hExtra f hEx

set_option maxRecDepth 8192 in
theorem verify_ndj_parse_binfo_mono (h311 : CalleeMonoNdjInv verifyTypedKernelEnv 311) :
    CalleeMonoNdjInv verifyTypedKernelEnv 319 :=
  calleeMonoNdjInv_of_checkSpec (callOk := wrapperCallOk (fun f => f == 311)) (verifyTyped_funcs_of_eq vke_319)
    (by rw [checkSpecSafeCalls_eq_fast]; rfl)
    (wrapperBase_mono h311 (fun f hf => by simp only [beq_iff_eq] at hf; subst hf; exact h311))

set_option maxRecDepth 8192 in
theorem verify_ndj_parse_name_str_mono (h15 : CalleeMonoNdjInv verifyTypedKernelEnv 15)
    (h26 : CalleeMonoNdjInv verifyTypedKernelEnv 26) (h311 : CalleeMonoNdjInv verifyTypedKernelEnv 311) :
    CalleeMonoNdjInv verifyTypedKernelEnv 322 :=
  calleeMonoNdjInv_of_checkSpec (callOk := wrapperCallOk (fun f => f == 15 || f == 26 || f == 311))
    (verifyTyped_funcs_of_eq vke_322) (by rw [checkSpecSafeCalls_eq_fast]; rfl)
    (wrapperBase_mono h311 (fun f hf => by
      simp only [Bool.or_eq_true, beq_iff_eq] at hf; rcases hf with (rfl | rfl) | rfl; exact h15; exact h26; exact h311))

set_option maxRecDepth 8192 in
theorem verify_ndj_parse_name_num_mono (h27 : CalleeMonoNdjInv verifyTypedKernelEnv 27)
    (h311 : CalleeMonoNdjInv verifyTypedKernelEnv 311) :
    CalleeMonoNdjInv verifyTypedKernelEnv 323 :=
  calleeMonoNdjInv_of_checkSpec (callOk := wrapperCallOk (fun f => f == 27))
    (verifyTyped_funcs_of_eq vke_323) (by rw [checkSpecSafeCalls_eq_fast]; rfl)
    (wrapperBase_mono h311 (fun f hf => by simp only [beq_iff_eq] at hf; subst hf; exact h27))

set_option maxRecDepth 8192 in
theorem verify_ndj_parse_lvl_pair_mono (h34 : CalleeMonoNdjInv verifyTypedKernelEnv 34)
    (h35 : CalleeMonoNdjInv verifyTypedKernelEnv 35) (h311 : CalleeMonoNdjInv verifyTypedKernelEnv 311) :
    CalleeMonoNdjInv verifyTypedKernelEnv 324 :=
  calleeMonoNdjInv_of_checkSpec (callOk := wrapperCallOk (fun f => f == 34 || f == 35))
    (verifyTyped_funcs_of_eq vke_324) (by rw [checkSpecSafeCalls_eq_fast]; rfl)
    (wrapperBase_mono h311 (fun f hf => by simp only [Bool.or_eq_true, beq_iff_eq] at hf; rcases hf with rfl | rfl; exact h34; exact h35))

set_option maxRecDepth 8192 in
theorem verify_ndj_parse_expr_const_mono (h67 : CalleeMonoNdjInv verifyTypedKernelEnv 67)
    (h311 : CalleeMonoNdjInv verifyTypedKernelEnv 311) (h317 : CalleeMonoNdjInv verifyTypedKernelEnv 317)
    (h318 : CalleeMonoNdjInv verifyTypedKernelEnv 318) :
    CalleeMonoNdjInv verifyTypedKernelEnv 325 :=
  calleeMonoNdjInv_of_checkSpec (callOk := wrapperCallOk (fun f => f == 67 || f == 317 || f == 318))
    (verifyTyped_funcs_of_eq vke_325) (by rw [checkSpecSafeCalls_eq_fast]; rfl)
    (wrapperBase_mono h311 (fun f hf => by
      simp only [Bool.or_eq_true, beq_iff_eq] at hf; rcases hf with (rfl | rfl) | rfl; exact h67; exact h317; exact h318))

set_option maxRecDepth 8192 in
theorem verify_ndj_parse_expr_app_mono (h70 : CalleeMonoNdjInv verifyTypedKernelEnv 70)
    (h311 : CalleeMonoNdjInv verifyTypedKernelEnv 311) :
    CalleeMonoNdjInv verifyTypedKernelEnv 327 :=
  calleeMonoNdjInv_of_checkSpec (callOk := wrapperCallOk (fun f => f == 70))
    (verifyTyped_funcs_of_eq vke_327) (by rw [checkSpecSafeCalls_eq_fast]; rfl)
    (wrapperBase_mono h311 (fun f hf => by simp only [beq_iff_eq] at hf; subst hf; exact h70))

set_option maxRecDepth 16384 in
theorem verify_ndj_parse_expr_binder_mono (h72 : CalleeMonoNdjInv verifyTypedKernelEnv 72)
    (h73 : CalleeMonoNdjInv verifyTypedKernelEnv 73) (h311 : CalleeMonoNdjInv verifyTypedKernelEnv 311) :
    CalleeMonoNdjInv verifyTypedKernelEnv 328 :=
  calleeMonoNdjInv_of_checkSpec (callOk := wrapperCallOk (fun f => f == 72 || f == 73 || f == 319))
    (verifyTyped_funcs_of_eq vke_328) (by rw [checkSpecSafeCalls_eq_fast]; rfl)
    (wrapperBase_mono h311 (fun f hf => by
      simp only [Bool.or_eq_true, beq_iff_eq] at hf
      rcases hf with (rfl | rfl) | rfl; exact h72; exact h73; exact verify_ndj_parse_binfo_mono h311))

set_option maxRecDepth 8192 in
theorem verify_ndj_parse_expr_let_mono (h74 : CalleeMonoNdjInv verifyTypedKernelEnv 74)
    (h311 : CalleeMonoNdjInv verifyTypedKernelEnv 311) :
    CalleeMonoNdjInv verifyTypedKernelEnv 329 :=
  calleeMonoNdjInv_of_checkSpec (callOk := wrapperCallOk (fun f => f == 74))
    (verifyTyped_funcs_of_eq vke_329) (by rw [checkSpecSafeCalls_eq_fast]; rfl)
    (wrapperBase_mono h311 (fun f hf => by simp only [beq_iff_eq] at hf; subst hf; exact h74))

set_option maxRecDepth 8192 in
theorem verify_ndj_parse_expr_proj_mono (h78 : CalleeMonoNdjInv verifyTypedKernelEnv 78)
    (h311 : CalleeMonoNdjInv verifyTypedKernelEnv 311) :
    CalleeMonoNdjInv verifyTypedKernelEnv 330 :=
  calleeMonoNdjInv_of_checkSpec (callOk := wrapperCallOk (fun f => f == 78))
    (verifyTyped_funcs_of_eq vke_330) (by rw [checkSpecSafeCalls_eq_fast]; rfl)
    (wrapperBase_mono h311 (fun f hf => by simp only [beq_iff_eq] at hf; subst hf; exact h78))

set_option maxRecDepth 8192 in
theorem verify_ndj_parse_expr_mdata_mono (h79 : CalleeMonoNdjInv verifyTypedKernelEnv 79)
    (h311 : CalleeMonoNdjInv verifyTypedKernelEnv 311) :
    CalleeMonoNdjInv verifyTypedKernelEnv 331 :=
  calleeMonoNdjInv_of_checkSpec (callOk := wrapperCallOk (fun f => f == 79))
    (verifyTyped_funcs_of_eq vke_331) (by rw [checkSpecSafeCalls_eq_fast]; rfl)
    (wrapperBase_mono h311 (fun f hf => by simp only [beq_iff_eq] at hf; subst hf; exact h79))

-- =============================================================================
-- 2. Reduced 1,856-Byte `$ndj_parse_line` (`spec_340`) & `TypedParseLineStepSound` Bridge
-- =============================================================================

/-- Remaining leaf callees for 1,856-byte `$ndj_parse_line` (`spec_340`):
    arena constructors (`15, 26, 27, 30, 31, 34, 35, 64, 66, 67, 70, 71, 72, 73, 74, 77, 78, 79`),
    `$ndj_read_string` (`311`), array/nat helpers (`317, 318, 321`), and `$ndj_parse_decl` (`339`). -/
def parseLineLeafCallOk (f : Nat) : Bool :=
  f == 15 || f == 26 || f == 27 || f == 30 || f == 31 || f == 34 || f == 35 ||
  f == 64 || f == 66 || f == 67 || f == 70 || f == 71 || f == 72 || f == 73 || f == 74 ||
  f == 77 || f == 78 || f == 79 || f == 311 || f == 317 || f == 318 || f == 321 || f == 339

/-- **Reduced Real-Bytecode Soundness for 1,856-Byte `$ndj_parse_line` (`spec_340`)**:
    Discharges 16 direct callees (`5, 295, 296, 297, 299, 300, 301, 302, 303, 306, 307, 308,
    312, 314, 316, 326`) + 7 transitive helpers (`4, 298, 304, 305, 309, 313, 315`) with ZERO
    hypotheses and reduces all 9 zero-store parser wrappers (`322..331`) to `parseLineLeafCallOk`! -/
theorem verify_ndj_parse_line_mono_reduced
    (hLeaf : ∀ f, parseLineLeafCallOk f = true → CalleeMonoNdjInv verifyTypedKernelEnv f) :
    CalleeMonoNdjInv verifyTypedKernelEnv FuncId.ndj_parse_line := by
  have h311 := hLeaf 311 (by decide)
  refine verify_ndj_parse_line_mono (fun f hf hne => ?_)
  simp only [parseLineCallOk, Bool.or_eq_true, beq_iff_eq] at hf
  rcases hf with ((((((((((((((((((((((((((((((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl
  · exact verify_get_error_mono
  · exact hLeaf 15 (by decide)
  · exact hLeaf 26 (by decide)
  · exact hLeaf 30 (by decide)
  · exact hLeaf 31 (by decide)
  · exact hLeaf 64 (by decide)
  · exact hLeaf 66 (by decide)
  · exact hLeaf 71 (by decide)
  · exact hLeaf 77 (by decide)
  · exact verify_ndj_err_mono
  · exact verify_ndj_name_get_mono
  · exact verify_ndj_name_set_mono
  · exact verify_ndj_lvl_set_mono
  · exact verify_ndj_expr_get_mono
  · exact verify_ndj_expr_set_mono
  · exact verify_ndj_read_name_mono
  · exact verify_ndj_read_lvl_mono
  · exact verify_ndj_peek_mono
  · exact verify_ndj_expect_mono
  · exact verify_ndj_obj_next_mono
  · exact h311
  · exact verify_ndj_read_u32_mono
  · exact verify_ndj_skip_value_mono
  · exact absurd rfl hne
  · exact hLeaf 321 (by decide)
  · exact verify_ndj_parse_name_str_mono (hLeaf 15 (by decide)) (hLeaf 26 (by decide)) h311
  · exact verify_ndj_parse_name_num_mono (hLeaf 27 (by decide)) h311
  · exact verify_ndj_parse_lvl_pair_mono (hLeaf 34 (by decide)) (hLeaf 35 (by decide)) h311
  · exact verify_ndj_parse_expr_const_mono (hLeaf 67 (by decide)) h311 (hLeaf 317 (by decide)) (hLeaf 318 (by decide))
  · exact verify_ndj_scan_u32_mono
  · exact verify_ndj_parse_expr_app_mono (hLeaf 70 (by decide)) h311
  · exact verify_ndj_parse_expr_binder_mono (hLeaf 72 (by decide)) (hLeaf 73 (by decide)) h311
  · exact verify_ndj_parse_expr_let_mono (hLeaf 74 (by decide)) h311
  · exact verify_ndj_parse_expr_proj_mono (hLeaf 78 (by decide)) h311
  · exact verify_ndj_parse_expr_mdata_mono (hLeaf 79 (by decide)) h311
  · exact hLeaf 339 (by decide)

set_option maxRecDepth 32768 in
private theorem spec_340_decode_isSome :
    (decodeTypedBodyFast GeneratedVerify.spec_340.rawBytes).isSome = true := rfl

/-- Bridge connecting `CalleeMonoNdjInv verifyTypedKernelEnv FuncId.ndj_parse_line` +
    boolean return/i32-globals discipline directly to `TypedParseLineStepSound verifyTypedKernelEnv`. -/
theorem typedParseLineStepSound_of_mono
    (hMono : CalleeMonoNdjInv verifyTypedKernelEnv FuncId.ndj_parse_line)
    (hRet : ∀ (m0 : ByteMem) (g0 : Nat → UInt32) (body : TFuncBody),
      TypedDecode.decodeTypedBody GeneratedVerify.spec_340.rawBytes = some body →
      TPWP verifyTypedKernelEnv body.instrs
        { locals := initTypedLocals [] body.localTypes, globals := liftLocals g0, mem := m0, stack := [] }
        (TypedFuncPost (fun st' =>
          (st'.stack = [.i32 0] ∨ st'.stack = [.i32 1]) ∧ ∃ g' : Nat → UInt32, st'.globals = liftLocals g'))) :
    TypedParseLineStepSound verifyTypedKernelEnv := by
  intro env0 m0 g0 hInv0
  have hfn := verifyTyped_funcs_of_eq verifyKernelEnv_ndj_parse_line
  have hIsSome := spec_340_decode_isSome
  cases hdecF : decodeTypedBodyFast GeneratedVerify.spec_340.rawBytes with
  | none => simp [hdecF] at hIsSome
  | some body =>
    have hdec : TypedDecode.decodeTypedBody GeneratedVerify.spec_340.rawBytes = some body := by
      rw [← decodeTypedBodyFast_eq]; exact hdecF
    refine ⟨liftSpec GeneratedVerify.spec_340, body, hfn, rfl, hdec, ?_⟩
    intro fuel c st' hev
    have hR := hRet m0 g0 body hdec fuel c st' hev
    cases c with
    | br _ => exact hR
    | normal | ret =>
      obtain ⟨hstk, g', hg'⟩ := hR
      obtain ⟨ext, hInv'⟩ := hMono (liftSpec GeneratedVerify.spec_340) body [] (liftLocals g0) m0 env0
        hfn hdec (by simpa [unliftGlobals_liftLocals] using hInv0) fuel _ st' hev (by simp)
      rw [hg', unliftGlobals_liftLocals] at hInv'
      exact ⟨hstk, g', ext, hg', hInv'⟩

end Proofs.NdjsonEntry
