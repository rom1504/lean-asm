import Kernel
import Spec.TypeTheory
import Wasm.Hoare
import Wasm.VCG
import Generated.AllKernelBytes
import GeneratedVerify.VerifyKernelBytes
import Proofs.E4InductQuot.QuotFreshBody
import Proofs.E4InductQuot.MutualCalleesCore
import Proofs.E4InductQuot.MutualCalleesLctx
import Proofs.E4InductQuot.MutualCalleesName
import Proofs.E4InductQuot.MutualCalleesLevelCore
import Proofs.E4InductQuot.MutualCalleesLevel
import Proofs.E4InductQuot.MutualCalleesExpr

/-!
  `Proofs.E4InductQuot.QuotClosedContracts` — Assembles `QuotFreshContracts` (`spec_257`,
  `$add_quot`) directly from real `allKernelEnv` / `verifyKernelEnv` bytecode:
  - Discharges ALL 10 non-SIMD leaf/allocator/builder callees:
    `$chk_mk_name_u32x2`, `$level_mk_param`, `$chk_aux1`, `$aux_alloc`,
    `$expr_mk_sort`, `$expr_mk_bvar`, `$expr_mk_const`, `$chk_mk_pi`,
    `$chk_mk_app2`, `$bump_cache_epoch` (`g' 15 = g 15`).
  - Discharges `$chk_insert_quot_decl` (`spec_253`, 65 B) directly from real bytecode,
    reducing the 4 `ValidDecl` obligations to `$env_insert`.
  - Shrinks the open hypotheses of `add_quot_validEnvStrict_sound` to ONLY the 2 SIMD-backed
    expr allocator primitives (`expr_intern`, `expr_mk_app`) + 4 semantic `env_insert` obligations!
-/

namespace Proofs.E4InductQuot

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated.All Generated.Vertical

/-- Real-bytecode environment bindings for all 25 functions discharged in `QuotFreshContracts`. -/
structure QuotDischargedEnv (env : ModuleEnv) : Prop where
  h4   : env FuncId.set_error = some spec_4
  h11  : env FuncId.bump_cache_epoch = some spec_11
  h14  : env FuncId.aux_alloc = some spec_14
  h15  : env FuncId.str_intern = some spec_15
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
  h64  : env FuncId.expr_mk_bvar = some spec_64
  h66  : env FuncId.expr_mk_sort = some spec_66
  h67  : env FuncId.expr_mk_const = some spec_67
  h73  : env FuncId.expr_mk_forall = some spec_73
  h213 : env FuncId.chk_decl_addr = some spec_213
  h216 : env FuncId.chk_decl_alloc = some spec_216
  h221 : env FuncId.chk_mk_name_u32x2 = some spec_221
  h253 : env FuncId.chk_insert_quot_decl = some spec_253
  h254 : env FuncId.chk_aux1 = some spec_254
  h255 : env FuncId.chk_mk_pi = some spec_255
  h256 : env FuncId.chk_mk_app2 = some spec_256

set_option maxRecDepth 4096 in
/-- `Generated.All.allKernelEnv` satisfies all 25 discharged `$add_quot` callee bindings by `rfl`. -/
theorem quotDischargedEnv_all : QuotDischargedEnv allKernelEnv :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 4096 in
/-- `GeneratedVerify.verifyKernelEnv` satisfies all 25 discharged `$add_quot` callee bindings by `rfl`. -/
theorem quotDischargedEnv_verify : QuotDischargedEnv GeneratedVerify.verifyKernelEnv :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Residual open contracts for `$add_quot` (`spec_257`) after discharging ALL 10 non-SIMD
    leaf/allocator/builder callees, `$bump_cache_epoch`, and `$chk_insert_quot_decl` directly
    from real Wasm32 bytecode: ONLY the 2 SIMD-backed expr allocator primitives (`expr_intern`,
    `expr_mk_app`) + the 4 semantic `env_insert` `ValidDecl` obligations remain! -/
structure QuotResidualContracts (env : ModuleEnv) (envV : VEnv)
    (nQuot nMk nLift nInd nEq nU nV : VName) where
  hDistinctUV : nU ≠ nV
  hEqExists   : (envV.find? nEq).isSome
  hExprIntern : ∀ a0 a1 a2 a3 a4 a5 a6 a7 g m,
    Call1Ok env FuncId.expr_intern [a0, a1, a2, a3, a4, a5, a6, a7] g m (fun _ _ _ => True)
  hExprMkApp  : ∀ f a g m,
    Call1Ok env FuncId.expr_mk_app [f, a] g m (fun _ _ _ => True)
  hEnvInsertQuot : ∀ id g m,
    Call1Ok env FuncId.env_insert [id] g m
      (fun r _ _ => r ≠ 0 → ValidDecl envV (.quot nQuot [nU] (quotType nU)))
  hEnvInsertMk : ∀ id g m,
    Call1Ok env FuncId.env_insert [id] g m
      (fun r _ _ => r ≠ 0 →
        ValidDecl (.quot nQuot [nU] (quotType nU) :: envV) (.quot nMk [nU] (quotMkType nQuot nU)))
  hEnvInsertLift : ∀ id g m,
    Call1Ok env FuncId.env_insert [id] g m
      (fun r _ _ => r ≠ 0 →
        ValidDecl (.quot nMk [nU] (quotMkType nQuot nU) :: .quot nQuot [nU] (quotType nU) :: envV)
          (.quot nLift [nU, nV] (quotLiftType nQuot nEq nU nV)))
  hEnvInsertInd : ∀ id g m,
    Call1Ok env FuncId.env_insert [id] g m
      (fun r _ _ => r ≠ 0 →
        ValidDecl
          (.quot nLift [nU, nV] (quotLiftType nQuot nEq nU nV) ::
           .quot nMk [nU] (quotMkType nQuot nU) ::
           .quot nQuot [nU] (quotType nU) :: envV)
          (.quot nInd [nU] (quotIndType nQuot nMk nU)))

/-- **Constructs `QuotFreshContracts` from `QuotResidualContracts` + real bytecode**:
    wires all 10 leaf/allocator/builder callees, `$bump_cache_epoch`, and `$chk_insert_quot_decl`
    directly against real `allKernelEnv` / `verifyKernelEnv` bytecodes! -/
theorem mkQuotFreshContracts {env : ModuleEnv}
    (hQ : QuotDischargedEnv env)
    {envV : VEnv} {nQuot nMk nLift nInd nEq nU nV : VName}
    (R : QuotResidualContracts env envV nQuot nMk nLift nInd nEq nU nV) :
    QuotFreshContracts env envV nQuot nMk nLift nInd nEq nU nV where
  hDistinctUV := R.hDistinctUV
  hEqExists := R.hEqExists
  hMkName := chk_mk_name_u32x2_call1 hQ.h4 hQ.h15 hQ.h20 hQ.h22 hQ.h23 hQ.h24 hQ.h25 hQ.h26 hQ.h221
  hLvlMkParam := level_mk_param_call1 hQ.h4 hQ.h20 hQ.h24 hQ.h28 hQ.h29 hQ.h31
  hChkAux1 := chk_aux1_call1 hQ.h4 hQ.h14 hQ.h254
  hAuxAlloc := aux_alloc_call1 hQ.h4 hQ.h14
  hExprMkSort := expr_mk_sort_call1 hQ.h20 hQ.h63 hQ.h66 R.hExprIntern
  hExprMkBvar := expr_mk_bvar_call1 hQ.h20 hQ.h63 hQ.h64 R.hExprIntern
  hExprMkConst := expr_mk_const_call1 hQ.h20 hQ.h67 R.hExprIntern
  hExprMkApp := R.hExprMkApp
  hChkMkPi := chk_mk_pi_call1 hQ.h20 hQ.h73 hQ.h255 R.hExprIntern
  hChkMkApp2 := chk_mk_app2_call1 hQ.h256 R.hExprMkApp
  hBumpEpoch := bump_cache_epoch_call0 hQ.h11
  hInsertQuot := chk_insert_quot_decl_call1 hQ.h4 hQ.h213 hQ.h216 hQ.h253 R.hEnvInsertQuot
  hInsertMk := chk_insert_quot_decl_call1 hQ.h4 hQ.h213 hQ.h216 hQ.h253 R.hEnvInsertMk
  hInsertLift := chk_insert_quot_decl_call1 hQ.h4 hQ.h213 hQ.h216 hQ.h253 R.hEnvInsertLift
  hInsertInd := chk_insert_quot_decl_call1 hQ.h4 hQ.h213 hQ.h216 hQ.h253 R.hEnvInsertInd

end Proofs.E4InductQuot
