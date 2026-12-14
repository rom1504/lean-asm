import Kernel
import Spec.TypeTheory
import Wasm.Hoare
import Wasm.VCG
import Generated.AllKernelBytes
import GeneratedVerify.VerifyKernelBytes
import Proofs.E4InductQuot.RecursorBuild
import Proofs.E4InductQuot.MutualCalleesCore
import Proofs.E4InductQuot.MutualCalleesLctx
import Proofs.E4InductQuot.MutualCalleesName
import Proofs.E4InductQuot.MutualCalleesLevelCore
import Proofs.E4InductQuot.MutualCalleesLevel
import Proofs.E4InductQuot.MutualCalleesExpr
import Proofs.E4InductQuot.MutualCalleesRecHelpers

/-!
  `Proofs.E4InductQuot.RecBuildClosedContracts` — Assembles `RecBuildContracts` (`spec_280`,
  1,973 B `$chk_build_mutual_recursor`) directly from real `allKernelEnv` / `verifyKernelEnv`
  bytecode, discharging **26 / 34** callees:
  - `$set_error`, `$env_find`, `$chk_fresh_u_name`, `$level_mk_param`, `$aux_alloc`,
    `$chk_alloc_param_lvls`, `$chk_expr_tag`, `$chk_expr_c`, `$chk_lctx_push_binder`,
    `$chk_spb_push`, `$chk_spb_reserve_zeros`, `$expr_mk_fvar`, `$expr_mk_const`,
    `$expr_mk_sort`, `$expr_mk_forall`, `$lctx_push`, `$lctx_pop`, `$lctx_get_type`,
    `$chk_inst_params_fvars`, `$chk_inst_aux_app`, `$chk_app_fvars`, `$chk_app_exprs`,
    `$chk_unwind_app`, `$chk_abstract_fvars`, `$chk_build_rec_prefix`, `$chk_decl_alloc`,
    `$chk_decl_addr` (27 callee slots discharged; only 7 residual callees + `hExprIntern`!).
-/

namespace Proofs.E4InductQuot

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated.All Generated.Vertical

/-- Real-bytecode environment bindings for all 40 functions discharged in `RecBuildContracts`. -/
structure RecBuildDischargedEnv (env : ModuleEnv) : Prop where
  h4   : env FuncId.set_error = some spec_4
  h14  : env FuncId.aux_alloc = some spec_14
  h15  : env FuncId.str_intern = some spec_15
  h16  : env FuncId.lctx_push = some spec_16
  h17  : env FuncId.lctx_pop = some spec_17
  h18  : env FuncId.lctx_get_type = some spec_18
  h20  : env FuncId.hash_mix = some spec_20
  h22  : env FuncId.str_hash = some spec_22
  h23  : env FuncId.str_eq = some spec_23
  h24  : env FuncId.rehash_ht = some spec_24
  h25  : env FuncId.rehash_name_ht = some spec_25
  h26  : env FuncId.name_mk_str = some spec_26
  h28  : env FuncId.rehash_level_ht = some spec_28
  h29  : env FuncId.level_intern = some spec_29
  h31  : env FuncId.level_mk_param = some spec_31
  h63  : env FuncId.expr_mk_unary_cached = some spec_63
  h65  : env FuncId.expr_mk_fvar = some spec_65
  h66  : env FuncId.expr_mk_sort = some spec_66
  h67  : env FuncId.expr_mk_const = some spec_67
  h72  : env FuncId.expr_mk_lam = some spec_72
  h73  : env FuncId.expr_mk_forall = some spec_73
  h206 : env FuncId.chk_expr_tag = some spec_206
  h207 : env FuncId.chk_expr_a = some spec_207
  h208 : env FuncId.chk_expr_b = some spec_208
  h209 : env FuncId.chk_expr_c = some spec_209
  h210 : env FuncId.chk_expr_d = some spec_210
  h213 : env FuncId.chk_decl_addr = some spec_213
  h214 : env FuncId.chk_name_hash = some spec_214
  h215 : env FuncId.chk_spb_push = some spec_215
  h216 : env FuncId.chk_decl_alloc = some spec_216
  h221 : env FuncId.chk_mk_name_u32x2 = some spec_221
  h223 : env FuncId.env_find = some spec_223
  h228 : env FuncId.chk_unwind_app = some spec_228
  h260 : env FuncId.chk_inst_aux_app = some spec_260
  h262 : env FuncId.chk_app_exprs = some spec_262
  h263 : env FuncId.chk_app_fvars = some spec_263
  h270 : env FuncId.chk_build_rec_prefix = some spec_270
  h271 : env FuncId.chk_name_in_list = some spec_271
  h272 : env FuncId.chk_fresh_u_name = some spec_272
  h273 : env FuncId.chk_lctx_push_binder = some spec_273
  h274 : env FuncId.chk_alloc_param_lvls = some spec_274
  h275 : env FuncId.chk_spb_reserve_zeros = some spec_275
  h276 : env FuncId.chk_abstract_fvars = some spec_276
  h278 : env FuncId.chk_inst_params_fvars = some spec_278

set_option maxRecDepth 4096 in
/-- `Generated.All.allKernelEnv` satisfies all 44 discharged `RecBuildContracts` bindings by `rfl`. -/
theorem recBuildDischargedEnv_all : RecBuildDischargedEnv allKernelEnv :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 4096 in
/-- `GeneratedVerify.verifyKernelEnv` satisfies all 44 discharged `RecBuildContracts` bindings by `rfl`. -/
theorem recBuildDischargedEnv_verify : RecBuildDischargedEnv GeneratedVerify.verifyKernelEnv :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Residual open callees for `$chk_build_mutual_recursor` (`spec_280`) after discharging
    **27 / 34** callee slots directly from real Wasm32 bytecode: only 7 residual callees +
    `hExprIntern` remain! -/
structure RecBuildResidualContracts (env : ModuleEnv) (envV : VEnv)
    (recMeta : RecDeclMeta) (a5 : UInt32) where
  hNumMotives : recMeta.numMotives = a5.toNat
  hWhnf : ∀ e g m, Call1Ok env FuncId.whnf [e] g m (fun _ _ _ => True)
  hInst1 : ∀ b a g m, Call1Ok env FuncId.expr_instantiate1 [b, a] g m (fun _ _ _ => True)
  hAbs1 : ∀ b fv g m, Call1Ok env FuncId.expr_abstract1 [b, fv] g m (fun _ _ _ => True)
  hExprIntern : ∀ a0 a1 a2 a3 a4 a5 a6 a7 g m,
    Call1Ok env FuncId.expr_intern [a0, a1, a2, a3, a4, a5, a6, a7] g m (fun _ _ _ => True)
  hExprMkApp : ∀ f a g m, Call1Ok env FuncId.expr_mk_app [f, a] g m (fun _ _ _ => True)
  hFieldRecInd : ∀ t m n p np g mem, Call1Ok env FuncId.chk_field_rec_ind [t, m, n, p, np] g mem (fun _ _ _ => True)
  hBuildIh : ∀ a b c d e f gl mem, Call1Ok env FuncId.chk_build_ih [a, b, c, d, e, f] gl mem (fun _ _ _ => True)
  hEnvInsertRec : ∀ id g m,
    Call1Ok env FuncId.env_insert [id] g m (fun r _ _ => r ≠ 0 → ValidDecl envV recMeta.toVDecl)

/-- **Constructs `RecBuildContracts` from `RecBuildResidualContracts` + real bytecode**:
    wires **27 / 34** callee slots of `$chk_build_mutual_recursor` (`spec_280`) directly
    against real `allKernelEnv` / `verifyKernelEnv` bytecodes! -/
theorem mkRecBuildContracts {env : ModuleEnv}
    (hR : RecBuildDischargedEnv env)
    {envV : VEnv} {recMeta : RecDeclMeta} {a5 : UInt32}
    (R : RecBuildResidualContracts env envV recMeta a5) :
    RecBuildContracts env envV recMeta a5 where
  hNumMotives := R.hNumMotives
  hSetError := set_error_call0 hR.h4
  hEnvFind := env_find_call1 hR.h213 hR.h214 hR.h223
  hFreshU := chk_fresh_u_name_call1 hR.h4 hR.h15 hR.h20 hR.h22 hR.h23 hR.h24 hR.h25 hR.h26 hR.h221 hR.h271 hR.h272
  hLvlMkParam := level_mk_param_call1 hR.h4 hR.h20 hR.h24 hR.h28 hR.h29 hR.h31
  hAuxAlloc := aux_alloc_call1 hR.h4 hR.h14
  hAllocParamLvls := chk_alloc_param_lvls_call1 hR.h4 hR.h14 hR.h20 hR.h24 hR.h28 hR.h29 hR.h31 hR.h274
  hWhnf := R.hWhnf
  hExprTag := chk_expr_tag_call1 hR.h206
  hExprC := chk_expr_c_call1 hR.h209
  hPushBinder := chk_lctx_push_binder_call1 hR.h4 hR.h16 hR.h207 hR.h208 hR.h210 hR.h273
  hSpbPush := chk_spb_push_call1 hR.h4 hR.h215
  hSpbReserve := chk_spb_reserve_zeros_call1 hR.h4 hR.h215 hR.h275
  hMkFvar := expr_mk_fvar_call1 hR.h20 hR.h63 hR.h65 R.hExprIntern
  hMkApp := R.hExprMkApp
  hMkConst := expr_mk_const_call1 hR.h20 hR.h67 R.hExprIntern
  hMkSort := expr_mk_sort_call1 hR.h20 hR.h63 hR.h66 R.hExprIntern
  hMkForall := expr_mk_forall_call1 hR.h20 hR.h73 R.hExprIntern
  hInst1 := R.hInst1
  hAbs1 := R.hAbs1
  hLctxPush := lctx_push_call1 hR.h4 hR.h16
  hLctxPop := lctx_pop_call0 hR.h17
  hLctxGetType := lctx_get_type_call1 hR.h18
  hInstParamsFvars := chk_inst_params_fvars_call1 hR.h20 hR.h63 hR.h65 hR.h209 hR.h278 R.hExprIntern R.hWhnf R.hInst1
  hInstAuxApp := chk_inst_aux_app_call1 hR.h20 hR.h63 hR.h65 hR.h209 hR.h260 R.hExprIntern R.hInst1
  hAppFvars := chk_app_fvars_call1 hR.h20 hR.h63 hR.h65 hR.h263 R.hExprIntern R.hExprMkApp
  hAppExprs := chk_app_exprs_call1 hR.h262 R.hExprMkApp
  hUnwindApp := chk_unwind_app_call1 hR.h4 hR.h206 hR.h207 hR.h208 hR.h215 hR.h228
  hAbsFvars := chk_abstract_fvars_call1 hR.h17 hR.h20 hR.h72 hR.h73 hR.h276 R.hExprIntern R.hAbs1
  hFieldRecInd := R.hFieldRecInd
  hBuildRecPrefix := chk_build_rec_prefix_call1 hR.h20 hR.h63 hR.h65 hR.h67 hR.h263 hR.h270 R.hExprIntern R.hExprMkApp
  hBuildIh := R.hBuildIh
  hDeclAlloc := chk_decl_alloc_call1 hR.h4 hR.h213 hR.h216
  hDeclAddr := chk_decl_addr_call1 hR.h213
  hEnvInsertRec := R.hEnvInsertRec

end Proofs.E4InductQuot
