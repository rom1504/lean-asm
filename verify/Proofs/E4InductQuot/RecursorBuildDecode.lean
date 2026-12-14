import Kernel
import Wasm.Decode
import Generated.AllKernelBytes
import Generated.VerticalBytes
import GeneratedVerify.VerifyKernelBytes

/-!
  `Proofs.E4InductQuot.RecursorBuildDecode` — 100% Exact Byte-for-Byte Chunked Decode of
  `$chk_build_mutual_recursor` (`spec_280`, 1,973 B) & `verifyKernelEnv` Lock.

  Decomposes `spec_280.rawBytes` into 16 small chunks (<270 B each) linked verbatim by `rfl`
  via `Decode.decodePrefix` + `Decode.decodeInstrs_{block,loop}_head`, yielding
  `decode_chk_build_mutual_recursor` with zero custom axioms and default heartbeats.
-/

namespace Proofs.E4InductQuot

open Wasm Generated.All Generated.Vertical

/-- `spec_280` (`$chk_build_mutual_recursor`, 1,973 B) is byte-for-byte identical in `GeneratedVerify`. -/
theorem spec_280_verify_eq : GeneratedVerify.spec_280 = Generated.All.spec_280 := rfl

/-- Prelude (bytes `3..247`): metadata load, dup check, fresh motive univ, param lvls, rules alloc. -/
def recBuildPreludeInstrs : List Instr := [
  .localGet 6, .localGet 0, .i32Const 6, .i32Shl, .i32Add, .localSet 9, .localGet 9, .i32Load 2 0,
  .localSet 10, .localGet 9, .i32Load 2 4, .localSet 11, .localGet 9, .i32Load 2 16, .localSet 12,
  .localGet 9, .i32Load 2 24, .localSet 13, .localGet 9, .i32Load 2 28, .localSet 14, .localGet 9,
  .i32Load 2 36, .localSet 15, .localGet 9, .i32Load 2 40, .localSet 16, .localGet 14,
  .call FuncId.env_find,
  .ifElse .empty [.i32Const 8, .localGet 14, .i32Const 0, .call FuncId.set_error, .i32Const 0, .ret] [],
  .localGet 8,
  .ifElse .empty [.localGet 2, .localSet 17, .localGet 1, .localSet 18, .i32Const 0, .localSet 20] [.localGet 1, .localGet 2, .call FuncId.chk_fresh_u_name, .localSet 19, .localGet 19, .call FuncId.level_mk_param, .localSet 20, .localGet 2, .i32Const 1, .i32Add, .localSet 17, .localGet 17, .call FuncId.aux_alloc, .localSet 18, .localGet 18, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [], .localGet 18, .localGet 19, .i32Store 2 0, .localGet 2, .ifElse .empty [.localGet 18, .i32Const 4, .i32Add, .localGet 1, .localGet 2, .i32Const 2, .i32Shl, .memoryCopy] []],
  .localGet 1, .localGet 2, .call FuncId.chk_alloc_param_lvls, .localSet 21, .localGet 2, .i32Const 0,
  .i32Ne, .localGet 21, .i32Eqz, .i32And, .ifElse .empty [.i32Const 0, .ret] [], .localGet 18,
  .localGet 17, .call FuncId.chk_alloc_param_lvls, .localSet 22, .localGet 17, .i32Const 0, .i32Ne,
  .localGet 22, .i32Eqz, .i32And, .ifElse .empty [.i32Const 0, .ret] [], .localGet 16,
  .ifElse .empty [.localGet 16, .i32Const 3, .i32Mul, .call FuncId.aux_alloc, .localSet 23, .localGet 23, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] []] [],
  .globalGet 10, .localSet 24, .globalGet 6, .localSet 25, .localGet 24, .localSet 26
]

/-- Phase A (bytes `249..320`): push shared parameter fvars (`l37 = 0..num_params`). -/
def recBuildPhaseAInstrs : List Instr := [
  .localGet 4, .i32Load 2 4, .localSet 33, .i32Const 0, .localSet 37,
  .block .empty [.loop .empty [.localGet 37, .localGet 3, .i32GeU, .brIf 1, .localGet 33, .call FuncId.whnf, .localSet 33, .localGet 33, .call FuncId.chk_lctx_push_binder, .localSet 47, .localGet 47, .call FuncId.chk_spb_push, .i32Eqz, .ifElse .empty [.br 3] [], .localGet 33, .call FuncId.chk_expr_c, .localGet 47, .call FuncId.expr_mk_fvar, .call FuncId.expr_instantiate1, .localSet 33, .localGet 37, .i32Const 1, .i32Add, .localSet 37, .br 0]]
]

/-- Phase B (bytes `320..587`): build motive fvars (`l35 = 0..total_inds`). -/
def recBuildPhaseBInstrs : List Instr := [
  .globalGet 10, .localSet 27, .localGet 5, .call FuncId.chk_spb_reserve_zeros, .i32Eqz,
  .ifElse .empty [.br 1] [], .i32Const 0, .localSet 35,
  .block .empty [.loop .empty [.localGet 35, .localGet 5, .i32GeU, .brIf 1, .localGet 6, .localGet 35, .i32Const 6, .i32Shl, .i32Add, .localSet 41, .localGet 41, .i32Load 2 0, .localSet 42, .localGet 41, .i32Load 2 4, .localSet 43, .localGet 41, .i32Load 2 32, .localGet 26, .localGet 3, .call FuncId.chk_inst_params_fvars, .localSet 33, .localGet 41, .i32Load 2 44, .ifElse .i32 [.localGet 41, .i32Load 2 48, .localGet 26, .localGet 3, .i32Const 1, .call FuncId.chk_inst_aux_app] [.localGet 42, .localGet 21, .localGet 2, .call FuncId.expr_mk_const, .localGet 26, .localGet 3, .call FuncId.chk_app_fvars], .localSet 50, .localGet 35, .localGet 0, .i32Eq, .ifElse .empty [.localGet 33, .localSet 34] [], .globalGet 10, .localSet 29, .i32Const 0, .localSet 37, .block .empty [.loop .empty [.localGet 37, .localGet 43, .i32GeU, .brIf 1, .localGet 33, .call FuncId.whnf, .localSet 33, .localGet 33, .call FuncId.chk_lctx_push_binder, .localSet 47, .localGet 47, .call FuncId.chk_spb_push, .i32Eqz, .ifElse .empty [.br 5] [], .localGet 50, .localGet 47, .call FuncId.expr_mk_fvar, .call FuncId.expr_mk_app, .localSet 50, .localGet 33, .call FuncId.chk_expr_c, .localGet 47, .call FuncId.expr_mk_fvar, .call FuncId.expr_instantiate1, .localSet 33, .localGet 37, .i32Const 1, .i32Add, .localSet 37, .br 0]], .i32Const 0, .localGet 50, .localGet 20, .call FuncId.expr_mk_sort, .i32Const 0, .call FuncId.expr_mk_forall, .localSet 49, .localGet 49, .localGet 29, .localGet 43, .i32Const 0, .i32Const 1, .call FuncId.chk_abstract_fvars, .localSet 49, .localGet 29, .globalSet 10, .i32Const 0, .localGet 49, .i32Const 0, .i32Const 1, .call FuncId.lctx_push, .localSet 47, .localGet 27, .localGet 35, .i32Const 2, .i32Shl, .i32Add, .localGet 47, .i32Store 2 0, .localGet 35, .i32Const 1, .i32Add, .localSet 35, .br 0]]
]

/-- Phase C setup (bytes `587..606`): reserve minor premise slots & init `l35 = 0`. -/
def recBuildPhaseCHeadInstrs : List Instr := [
  .globalGet 10, .localSet 28, .localGet 7, .call FuncId.chk_spb_reserve_zeros, .i32Eqz,
  .ifElse .empty [.br 1] [], .i32Const 0, .localSet 35
]

/-- Phase C outer loop prefix (bytes `610..665`): load inductive `l35` metadata & motive fvar. -/
def recBuildPhaseCOuterPreInstrs : List Instr := [
  .localGet 35, .localGet 5, .i32GeU, .brIf 1, .localGet 6, .localGet 35, .i32Const 6, .i32Shl, .i32Add,
  .localSet 41, .localGet 41, .i32Load 2 4, .localSet 43, .localGet 41, .i32Load 2 36, .localSet 44,
  .localGet 41, .i32Load 2 40, .localSet 45, .localGet 27, .localGet 35, .i32Const 2, .i32Shl, .i32Add,
  .i32Load 2 0, .localSet 46, .i32Const 0, .localSet 36
]

/-- Phase C inner loop part 1 (bytes `669..813`): instantiate ctor params & build ctor app. -/
def recBuildPhaseCI1Instrs : List Instr := [
  .localGet 36, .localGet 45, .i32GeU, .brIf 1, .localGet 44, .localGet 36, .i32Const 3, .i32Shl,
  .i32Add, .i32Load 2 0, .localSet 52, .localGet 44, .localGet 36, .i32Const 3, .i32Shl, .i32Add,
  .i32Load 2 4, .localSet 53, .localGet 53, .localGet 26, .localGet 3,
  .call FuncId.chk_inst_params_fvars, .localSet 33, .localGet 41, .i32Load 2 44,
  .ifElse .empty [.localGet 52, .localGet 41, .i32Load 2 56, .localGet 41, .i32Load 2 60, .call FuncId.expr_mk_const, .localSet 54, .globalGet 10, .localSet 69, .localGet 41, .i32Load 2 48, .localGet 26, .localGet 3, .i32Const 1, .call FuncId.chk_inst_aux_app, .call FuncId.chk_unwind_app, .drop, .globalGet 10, .localGet 69, .i32Sub, .i32Const 2, .i32ShrU, .localSet 70, .localGet 54, .localGet 69, .localGet 70, .call FuncId.chk_app_exprs, .localSet 54, .localGet 69, .globalSet 10, .localGet 41, .i32Load 2 52, .localSet 68] [.localGet 52, .localGet 21, .localGet 2, .call FuncId.expr_mk_const, .localGet 26, .localGet 3, .call FuncId.chk_app_fvars, .localSet 54, .localGet 3, .localSet 68]
]

/-- Phase C inner loop part 2 (bytes `813..1046`): push ctor fields & build IH fvars. -/
def recBuildPhaseCI2Instrs : List Instr := [
  .globalGet 10, .localSet 30,
  .block .empty [.loop .empty [.localGet 33, .call FuncId.whnf, .localSet 33, .localGet 33, .call FuncId.chk_expr_tag, .i32Const 6, .i32Ne, .brIf 1, .localGet 33, .call FuncId.chk_lctx_push_binder, .localSet 47, .localGet 47, .call FuncId.chk_spb_push, .i32Eqz, .ifElse .empty [.br 7] [], .localGet 54, .localGet 47, .call FuncId.expr_mk_fvar, .call FuncId.expr_mk_app, .localSet 54, .localGet 33, .call FuncId.chk_expr_c, .localGet 47, .call FuncId.expr_mk_fvar, .call FuncId.expr_instantiate1, .localSet 33, .br 0]],
  .globalGet 10, .localGet 30, .i32Sub, .i32Const 2, .i32ShrU, .localSet 55, .globalGet 10,
  .localSet 31, .i32Const 0, .localSet 38,
  .block .empty [.loop .empty [.localGet 38, .localGet 55, .i32GeU, .brIf 1, .localGet 30, .localGet 38, .i32Const 2, .i32Shl, .i32Add, .i32Load 2 0, .localSet 48, .localGet 48, .call FuncId.lctx_get_type, .localSet 61, .localGet 61, .localGet 6, .localGet 5, .localGet 26, .localGet 3, .call FuncId.chk_field_rec_ind, .localSet 39, .localGet 39, .i32Const 0, .i32GeS, .ifElse .empty [.localGet 6, .localGet 39, .i32Const 6, .i32Shl, .i32Add, .localSet 66, .localGet 66, .i32Load 2 52, .localGet 3, .localGet 66, .i32Load 2 44, .select, .localSet 67, .localGet 48, .call FuncId.expr_mk_fvar, .localGet 61, .localGet 27, .localGet 39, .i32Const 2, .i32Shl, .i32Add, .i32Load 2 0, .call FuncId.expr_mk_fvar, .localGet 67, .localGet 66, .i32Load 2 4, .i32Const 0, .call FuncId.chk_build_ih, .localSet 62, .i32Const 0, .localGet 62, .i32Const 0, .i32Const 0, .call FuncId.lctx_push, .localSet 47, .localGet 47, .call FuncId.chk_spb_push, .i32Eqz, .ifElse .empty [.br 8] []] [], .localGet 38, .i32Const 1, .i32Add, .localSet 38, .br 0]]
]

/-- Phase C inner loop part 3 (bytes `1046..1172`): build minor premise type & push to `lctx`. -/
def recBuildPhaseCI3Instrs : List Instr := [
  .globalGet 10, .localGet 31, .i32Sub, .i32Const 2, .i32ShrU, .localSet 56, .globalGet 10,
  .localSet 32, .localGet 33, .call FuncId.chk_unwind_app, .drop, .localGet 46,
  .call FuncId.expr_mk_fvar, .localGet 32, .localGet 68, .i32Const 2, .i32Shl, .i32Add, .localGet 43,
  .call FuncId.chk_app_exprs, .localSet 57, .localGet 32, .globalSet 10, .localGet 57, .localGet 54,
  .call FuncId.expr_mk_app, .localSet 57, .localGet 57, .localGet 31, .localGet 56, .i32Const 0,
  .i32Const 1, .call FuncId.chk_abstract_fvars, .localSet 57, .localGet 57, .localGet 30, .localGet 55,
  .i32Const 0, .i32Const 1, .call FuncId.chk_abstract_fvars, .localSet 57, .localGet 30, .globalSet 10,
  .localGet 52, .localGet 57, .i32Const 0, .i32Const 0, .call FuncId.lctx_push, .localSet 47,
  .localGet 28, .localGet 40, .i32Const 2, .i32Shl, .i32Add, .localGet 47, .i32Store 2 0, .localGet 40,
  .i32Const 1, .i32Add, .localSet 40, .localGet 36, .i32Const 1, .i32Add, .localSet 36, .br 0
]

/-- Phase C outer loop tail (bytes `1174..1183`): increment `l35` & continue. -/
def recBuildPhaseCOuterPostInstrs : List Instr := [
  .localGet 35, .i32Const 1, .i32Add, .localSet 35, .br 0
]

/-- Phase D setup (bytes `1185..1189`): init `l36 = 0`. -/
def recBuildPhaseDHeadInstrs : List Instr := [
  .i32Const 0, .localSet 36
]

/-- Phase D loop part 1 (bytes `1193..1325`): load ctor & push field fvars. -/
def recBuildPhaseD1Instrs : List Instr := [
  .localGet 36, .localGet 16, .i32GeU, .brIf 1, .localGet 15, .localGet 36, .i32Const 3, .i32Shl,
  .i32Add, .i32Load 2 0, .localSet 52, .localGet 15, .localGet 36, .i32Const 3, .i32Shl, .i32Add,
  .i32Load 2 4, .localSet 53, .localGet 53, .localGet 26, .localGet 3,
  .call FuncId.chk_inst_params_fvars, .localSet 33, .globalGet 10, .localSet 30, .localGet 28,
  .localGet 13, .localGet 36, .i32Add, .i32Const 2, .i32Shl, .i32Add, .i32Load 2 0,
  .call FuncId.expr_mk_fvar, .localSet 60,
  .block .empty [.loop .empty [.localGet 33, .call FuncId.whnf, .localSet 33, .localGet 33, .call FuncId.chk_expr_tag, .i32Const 6, .i32Ne, .brIf 1, .localGet 33, .call FuncId.chk_lctx_push_binder, .localSet 47, .localGet 47, .call FuncId.chk_spb_push, .i32Eqz, .ifElse .empty [.br 5] [], .localGet 60, .localGet 47, .call FuncId.expr_mk_fvar, .call FuncId.expr_mk_app, .localSet 60, .localGet 33, .call FuncId.chk_expr_c, .localGet 47, .call FuncId.expr_mk_fvar, .call FuncId.expr_instantiate1, .localSet 33, .br 0]]
]

/-- Phase D loop part 2 (bytes `1325..1484`): apply recursive IH expressions. -/
def recBuildPhaseD2Instrs : List Instr := [
  .globalGet 10, .localGet 30, .i32Sub, .i32Const 2, .i32ShrU, .localSet 55, .i32Const 0, .localSet 38,
  .block .empty [.loop .empty [.localGet 38, .localGet 55, .i32GeU, .brIf 1, .localGet 30, .localGet 38, .i32Const 2, .i32Shl, .i32Add, .i32Load 2 0, .localSet 48, .localGet 48, .call FuncId.lctx_get_type, .localSet 61, .localGet 61, .localGet 6, .localGet 5, .localGet 26, .localGet 3, .call FuncId.chk_field_rec_ind, .localSet 39, .localGet 39, .i32Const 0, .i32GeS, .ifElse .empty [.localGet 6, .localGet 39, .i32Const 6, .i32Shl, .i32Add, .localSet 66, .localGet 66, .i32Load 2 52, .localGet 3, .localGet 66, .i32Load 2 44, .select, .localSet 67, .localGet 66, .i32Load 2 28, .localGet 22, .localGet 17, .localGet 26, .localGet 3, .localGet 27, .localGet 5, .localGet 28, .localGet 7, .call FuncId.chk_build_rec_prefix, .localSet 59, .localGet 48, .call FuncId.expr_mk_fvar, .localGet 61, .localGet 59, .localGet 67, .localGet 66, .i32Load 2 4, .i32Const 1, .call FuncId.chk_build_ih, .localSet 63, .localGet 60, .localGet 63, .call FuncId.expr_mk_app, .localSet 60] [], .localGet 38, .i32Const 1, .i32Add, .localSet 38, .br 0]]
]

/-- Phase D loop part 3 (bytes `1484..1588`): abstract RHS & store `RecRule` triple. -/
def recBuildPhaseD3Instrs : List Instr := [
  .localGet 60, .localGet 30, .localGet 55, .i32Const 1, .i32Const 1, .call FuncId.chk_abstract_fvars,
  .localSet 60, .localGet 30, .globalSet 10, .localGet 60, .localGet 28, .localGet 7, .i32Const 1,
  .i32Const 0, .call FuncId.chk_abstract_fvars, .localSet 60, .localGet 60, .localGet 27, .localGet 5,
  .i32Const 1, .i32Const 0, .call FuncId.chk_abstract_fvars, .localSet 60, .localGet 60, .localGet 26,
  .localGet 3, .i32Const 1, .i32Const 0, .call FuncId.chk_abstract_fvars, .localSet 60, .localGet 23,
  .localGet 36, .i32Const 12, .i32Mul, .i32Add, .localSet 71, .localGet 71, .localGet 52, .i32Store 2 0,
  .localGet 71, .localGet 55, .i32Store 2 4, .localGet 71, .localGet 60, .i32Store 2 8, .localGet 36,
  .i32Const 1, .i32Add, .localSet 36, .br 0
]

/-- Phase E part 1 (bytes `1590..1739`): build target app & push primary index fvars. -/
def recBuildPhaseE1Instrs : List Instr := [
  .globalGet 10, .localSet 29, .localGet 34, .localSet 33, .localGet 9, .i32Load 2 44,
  .ifElse .empty [.localGet 9, .i32Load 2 48, .localGet 26, .localGet 3, .i32Const 1, .call FuncId.chk_inst_aux_app, .localSet 50] [.localGet 10, .localGet 21, .localGet 2, .call FuncId.expr_mk_const, .localGet 26, .localGet 3, .call FuncId.chk_app_fvars, .localSet 50],
  .localGet 27, .localGet 0, .i32Const 2, .i32Shl, .i32Add, .i32Load 2 0, .call FuncId.expr_mk_fvar,
  .localSet 58, .i32Const 0, .localSet 37,
  .block .empty [.loop .empty [.localGet 37, .localGet 11, .i32GeU, .brIf 1, .localGet 33, .call FuncId.whnf, .localSet 33, .localGet 33, .call FuncId.chk_lctx_push_binder, .localSet 47, .localGet 47, .call FuncId.chk_spb_push, .i32Eqz, .ifElse .empty [.br 3] [], .localGet 50, .localGet 47, .call FuncId.expr_mk_fvar, .call FuncId.expr_mk_app, .localSet 50, .localGet 58, .localGet 47, .call FuncId.expr_mk_fvar, .call FuncId.expr_mk_app, .localSet 58, .localGet 33, .call FuncId.chk_expr_c, .localGet 47, .call FuncId.expr_mk_fvar, .call FuncId.expr_instantiate1, .localSet 33, .localGet 37, .i32Const 1, .i32Add, .localSet 37, .br 0]]
]

/-- Phase E part 2 (bytes `1739..1961`): abstract recursor type, alloc & store `kind = 8` `Rec`, `env_insert`. -/
def recBuildPhaseE2Instrs : List Instr := [
  .i32Const 0, .localGet 50, .i32Const 0, .i32Const 0, .call FuncId.lctx_push, .localSet 51,
  .localGet 58, .localGet 51, .call FuncId.expr_mk_fvar, .call FuncId.expr_mk_app, .localSet 58,
  .i32Const 0, .localGet 50, .localGet 58, .localGet 51, .call FuncId.expr_abstract1, .i32Const 0,
  .call FuncId.expr_mk_forall, .localSet 58, .call FuncId.lctx_pop, .localGet 58, .localGet 29,
  .localGet 11, .i32Const 0, .i32Const 1, .call FuncId.chk_abstract_fvars, .localSet 58, .localGet 58,
  .localGet 28, .localGet 7, .i32Const 0, .i32Const 1, .call FuncId.chk_abstract_fvars, .localSet 58,
  .localGet 58, .localGet 27, .localGet 5, .i32Const 0, .i32Const 1, .call FuncId.chk_abstract_fvars,
  .localSet 58, .localGet 58, .localGet 26, .localGet 3, .i32Const 0, .i32Const 1,
  .call FuncId.chk_abstract_fvars, .localSet 58, .localGet 24, .globalSet 10,
  .call FuncId.chk_decl_alloc, .localSet 64, .localGet 64, .i32Eqz,
  .ifElse .empty [.i32Const 0, .ret] [], .localGet 64, .call FuncId.chk_decl_addr, .localSet 65,
  .localGet 65, .i32Const 8, .i32Store 2 0, .localGet 65, .localGet 14, .i32Store 2 4, .localGet 65,
  .localGet 18, .i32Store 2 8, .localGet 65, .localGet 17, .i32Store 2 12, .localGet 65, .localGet 58,
  .i32Store 2 16, .localGet 65, .localGet 10, .i32Store 2 20, .localGet 65, .localGet 3, .i32Store 2 24,
  .localGet 65, .localGet 11, .i32Store 2 28, .localGet 65, .localGet 5, .i32Store 2 32, .localGet 65,
  .localGet 7, .i32Store 2 36, .localGet 65, .localGet 23, .i32Store 2 40, .localGet 65, .localGet 16,
  .i32Store 2 44, .localGet 65, .localGet 12, .i32Store 2 48, .localGet 64, .call FuncId.env_insert, .ret
]

/-- Cleanup tail (bytes `1962..1972`): restore `g_lctx_sp` and `g_sp_b`, return `0`. -/
def recBuildCleanupInstrs : List Instr := [
  .localGet 25, .globalSet 6, .localGet 24, .globalSet 10, .i32Const 0
]

/-- Phase C inner loop body (`l36 = 0..num_ctors`). -/
def recBuildPhaseCInnerBody : List Instr :=
  recBuildPhaseCI1Instrs ++ recBuildPhaseCI2Instrs ++ recBuildPhaseCI3Instrs

/-- Phase C outer loop body (`l35 = 0..total_inds`). -/
def recBuildPhaseCOuterBody : List Instr :=
  recBuildPhaseCOuterPreInstrs ++
  [.block .empty [.loop .empty recBuildPhaseCInnerBody]] ++
  recBuildPhaseCOuterPostInstrs

/-- Full Phase C instruction sequence (bytes `587..1185`). -/
def recBuildPhaseCInstrs : List Instr :=
  recBuildPhaseCHeadInstrs ++ [.block .empty [.loop .empty recBuildPhaseCOuterBody]]

/-- Phase D loop body (`l36 = 0..num_ctors`). -/
def recBuildPhaseDLoopBody : List Instr :=
  recBuildPhaseD1Instrs ++ recBuildPhaseD2Instrs ++ recBuildPhaseD3Instrs

/-- Full Phase D instruction sequence (bytes `1185..1590`). -/
def recBuildPhaseDInstrs : List Instr :=
  recBuildPhaseDHeadInstrs ++ [.block .empty [.loop .empty recBuildPhaseDLoopBody]]

/-- Full Phase E instruction sequence (bytes `1590..1961`). -/
def recBuildPhaseEInstrs : List Instr :=
  recBuildPhaseE1Instrs ++ recBuildPhaseE2Instrs

/-- Complete decoded body of `$chk_build_mutual_recursor` (`spec_280`, 1,973 B). -/
def recBuildBodyInstrs : List Instr :=
  recBuildPreludeInstrs ++
  [.block .empty (
    recBuildPhaseAInstrs ++ recBuildPhaseBInstrs ++ recBuildPhaseCInstrs ++
    recBuildPhaseDInstrs ++ recBuildPhaseEInstrs)] ++
  recBuildCleanupInstrs

private theorem decodeInstrs_end_0b_rec {fuel is eb rem}
    (h : Decode.decodeInstrs [0x0b] fuel = some (is, eb, rem)) :
    is = [] ∧ eb = 0x0b ∧ rem = [] := by
  cases fuel with
  | zero => simp [Decode.decodeInstrs] at h
  | succ f => simp [Decode.decodeInstrs] at h; exact ⟨h.1, h.2.1.symm, h.2.2⟩

private theorem decodeInstrs_end_0b_cons_rec {fuel is eb rem rest}
    (h : Decode.decodeInstrs (0x0b :: rest) fuel = some (is, eb, rem)) :
    is = [] ∧ eb = 0x0b ∧ rem = rest := by
  cases fuel with
  | zero => simp [Decode.decodeInstrs] at h
  | succ f => simp [Decode.decodeInstrs] at h; exact ⟨h.1, h.2.1.symm, h.2.2.symm⟩

set_option maxRecDepth 8192 in
/-- **100% Exact Byte-for-Byte Decode of `$chk_build_mutual_recursor` (`spec_280`, 1,973 B)**
    directly from `spec_280.rawBytes` via 16 chunked `rfl` `Decode.decodePrefix` proofs. -/
theorem decode_chk_build_mutual_recursor {body : FuncBody}
    (hdec : Decode.decodeBody spec_280.rawBytes = some body) :
    body = ⟨63, recBuildBodyInstrs⟩ := by
  have hloc : Decode.decodeLocals spec_280.rawBytes = some (63, spec_280.rawBytes.drop 3) := rfl
  have hp0 : Decode.decodePrefix (spec_280.rawBytes.drop 3) 62 160 =
      some (recBuildPreludeInstrs, spec_280.rawBytes.drop 247) := rfl
  have hp1 : Decode.decodePrefix (spec_280.rawBytes.drop 249) 6 80 =
      some (recBuildPhaseAInstrs, spec_280.rawBytes.drop 320) := rfl
  have hp2 : Decode.decodePrefix (spec_280.rawBytes.drop 320) 9 200 =
      some (recBuildPhaseBInstrs, spec_280.rawBytes.drop 587) := rfl
  have hp3 : Decode.decodePrefix (spec_280.rawBytes.drop 587) 8 30 =
      some (recBuildPhaseCHeadInstrs, spec_280.rawBytes.drop 606) := rfl
  have hp4 : Decode.decodePrefix (spec_280.rawBytes.drop 610) 28 60 =
      some (recBuildPhaseCOuterPreInstrs, spec_280.rawBytes.drop 665) := rfl
  have hp5 : Decode.decodePrefix (spec_280.rawBytes.drop 669) 26 120 =
      some (recBuildPhaseCI1Instrs, spec_280.rawBytes.drop 813) := rfl
  have hp6 : Decode.decodePrefix (spec_280.rawBytes.drop 813) 14 180 =
      some (recBuildPhaseCI2Instrs, spec_280.rawBytes.drop 1046) := rfl
  have hp7 : Decode.decodePrefix (spec_280.rawBytes.drop 1046) 65 120 =
      some (recBuildPhaseCI3Instrs, spec_280.rawBytes.drop 1172) := rfl
  have hp8 : Decode.decodePrefix (spec_280.rawBytes.drop 1174) 5 20 =
      some (recBuildPhaseCOuterPostInstrs, spec_280.rawBytes.drop 1183) := rfl
  have hp9 : Decode.decodePrefix (spec_280.rawBytes.drop 1185) 2 10 =
      some (recBuildPhaseDHeadInstrs, spec_280.rawBytes.drop 1189) := rfl
  have hp10 : Decode.decodePrefix (spec_280.rawBytes.drop 1193) 36 120 =
      some (recBuildPhaseD1Instrs, spec_280.rawBytes.drop 1325) := rfl
  have hp11 : Decode.decodePrefix (spec_280.rawBytes.drop 1325) 9 140 =
      some (recBuildPhaseD2Instrs, spec_280.rawBytes.drop 1484) := rfl
  have hp12 : Decode.decodePrefix (spec_280.rawBytes.drop 1484) 50 100 =
      some (recBuildPhaseD3Instrs, spec_280.rawBytes.drop 1588) := rfl
  have hp13 : Decode.decodePrefix (spec_280.rawBytes.drop 1590) 18 120 =
      some (recBuildPhaseE1Instrs, spec_280.rawBytes.drop 1739) := rfl
  have hp14 : Decode.decodePrefix (spec_280.rawBytes.drop 1739) 100 160 =
      some (recBuildPhaseE2Instrs, spec_280.rawBytes.drop 1961) := rfl
  have hp15 : Decode.decodePrefix (spec_280.rawBytes.drop 1962) 5 20 =
      some (recBuildCleanupInstrs, spec_280.rawBytes.drop 1972) := rfl
  have h247 : spec_280.rawBytes.drop 247 = 0x02 :: 0x40 :: spec_280.rawBytes.drop 249 := rfl
  have h606 : spec_280.rawBytes.drop 606 = 0x02 :: 0x40 :: 0x03 :: 0x40 :: spec_280.rawBytes.drop 610 := rfl
  have h665 : spec_280.rawBytes.drop 665 = 0x02 :: 0x40 :: 0x03 :: 0x40 :: spec_280.rawBytes.drop 669 := rfl
  have h1172 : spec_280.rawBytes.drop 1172 = 0x0b :: 0x0b :: spec_280.rawBytes.drop 1174 := rfl
  have h1183 : spec_280.rawBytes.drop 1183 = 0x0b :: 0x0b :: spec_280.rawBytes.drop 1185 := rfl
  have h1189 : spec_280.rawBytes.drop 1189 = 0x02 :: 0x40 :: 0x03 :: 0x40 :: spec_280.rawBytes.drop 1193 := rfl
  have h1588 : spec_280.rawBytes.drop 1588 = 0x0b :: 0x0b :: spec_280.rawBytes.drop 1590 := rfl
  have h1961 : spec_280.rawBytes.drop 1961 = 0x0b :: spec_280.rawBytes.drop 1962 := rfl
  have h1972 : spec_280.rawBytes.drop 1972 = [0x0b] := rfl
  obtain ⟨hnl, _, hd3⟩ := Decode.decodeBody_elim hdec hloc
  obtain ⟨_, _, hPreEq, hd247⟩ := Decode.decodeInstrs_of_decodePrefix hp0 hd3
  rw [h247] at hd247
  obtain ⟨_, _, _, _, _, hBlkEq, hd249, hdAfterBlk⟩ :=
    Decode.decodeInstrs_block_head (r1 := spec_280.rawBytes.drop 249) (bt := .empty) rfl hd247
  obtain ⟨_, _, hAEq, hd320⟩ := Decode.decodeInstrs_of_decodePrefix hp1 hd249
  obtain ⟨_, _, hBEq, hd587⟩ := Decode.decodeInstrs_of_decodePrefix hp2 hd320
  obtain ⟨_, _, hCHEq, hd606⟩ := Decode.decodeInstrs_of_decodePrefix hp3 hd587
  rw [h606] at hd606
  obtain ⟨_, _, _, _, _, hCOBlkEq, hd608, hdAfterCO⟩ :=
    Decode.decodeInstrs_block_head (r1 := 0x03 :: 0x40 :: spec_280.rawBytes.drop 610) (bt := .empty) rfl hd606
  obtain ⟨_, _, _, _, _, hCOLpEq, hd610, hdAfterCOLp⟩ :=
    Decode.decodeInstrs_loop_head (r1 := spec_280.rawBytes.drop 610) (bt := .empty) rfl hd608
  obtain ⟨_, _, hCOPreEq, hd665⟩ := Decode.decodeInstrs_of_decodePrefix hp4 hd610
  rw [h665] at hd665
  obtain ⟨_, _, _, _, _, hCIBlkEq, hd667, hdAfterCI⟩ :=
    Decode.decodeInstrs_block_head (r1 := 0x03 :: 0x40 :: spec_280.rawBytes.drop 669) (bt := .empty) rfl hd665
  obtain ⟨_, _, _, _, _, hCILpEq, hd669, hdAfterCILp⟩ :=
    Decode.decodeInstrs_loop_head (r1 := spec_280.rawBytes.drop 669) (bt := .empty) rfl hd667
  obtain ⟨_, _, hCI1Eq, hd813⟩ := Decode.decodeInstrs_of_decodePrefix hp5 hd669
  obtain ⟨_, _, hCI2Eq, hd1046⟩ := Decode.decodeInstrs_of_decodePrefix hp6 hd813
  obtain ⟨_, _, hCI3Eq, hd1172⟩ := Decode.decodeInstrs_of_decodePrefix hp7 hd1046
  rw [h1172] at hd1172
  obtain ⟨hEndCILp, _, hR1172⟩ := decodeInstrs_end_0b_cons_rec hd1172; subst hR1172
  obtain ⟨hEndCIBlk, _, hR1174⟩ := decodeInstrs_end_0b_cons_rec hdAfterCILp; subst hR1174
  obtain ⟨_, _, hCOPostEq, hd1183⟩ := Decode.decodeInstrs_of_decodePrefix hp8 hdAfterCI
  rw [h1183] at hd1183
  obtain ⟨hEndCOLp, _, hR1183⟩ := decodeInstrs_end_0b_cons_rec hd1183; subst hR1183
  obtain ⟨hEndCOBlk, _, hR1185⟩ := decodeInstrs_end_0b_cons_rec hdAfterCOLp; subst hR1185
  obtain ⟨_, _, hDHEq, hd1189⟩ := Decode.decodeInstrs_of_decodePrefix hp9 hdAfterCO
  rw [h1189] at hd1189
  obtain ⟨_, _, _, _, _, hDBlkEq, hd1191, hdAfterD⟩ :=
    Decode.decodeInstrs_block_head (r1 := 0x03 :: 0x40 :: spec_280.rawBytes.drop 1193) (bt := .empty) rfl hd1189
  obtain ⟨_, _, _, _, _, hDLpEq, hd1193, hdAfterDLp⟩ :=
    Decode.decodeInstrs_loop_head (r1 := spec_280.rawBytes.drop 1193) (bt := .empty) rfl hd1191
  obtain ⟨_, _, hD1Eq, hd1325⟩ := Decode.decodeInstrs_of_decodePrefix hp10 hd1193
  obtain ⟨_, _, hD2Eq, hd1484⟩ := Decode.decodeInstrs_of_decodePrefix hp11 hd1325
  obtain ⟨_, _, hD3Eq, hd1588⟩ := Decode.decodeInstrs_of_decodePrefix hp12 hd1484
  rw [h1588] at hd1588
  obtain ⟨hEndDLp, _, hR1588⟩ := decodeInstrs_end_0b_cons_rec hd1588; subst hR1588
  obtain ⟨hEndDBlk, _, hR1590⟩ := decodeInstrs_end_0b_cons_rec hdAfterDLp; subst hR1590
  obtain ⟨_, _, hE1Eq, hd1739⟩ := Decode.decodeInstrs_of_decodePrefix hp13 hdAfterD
  obtain ⟨_, _, hE2Eq, hd1961⟩ := Decode.decodeInstrs_of_decodePrefix hp14 hd1739
  rw [h1961] at hd1961
  obtain ⟨hEndBlk, _, hR1962⟩ := decodeInstrs_end_0b_cons_rec hd1961; subst hR1962
  obtain ⟨_, _, hClnEq, hd1972⟩ := Decode.decodeInstrs_of_decodePrefix hp15 hdAfterBlk
  rw [h1972] at hd1972
  obtain ⟨hEndTop, _, _⟩ := decodeInstrs_end_0b_rec hd1972
  cases body; dsimp only at hnl hPreEq; subst hnl; congr 1
  simp only [recBuildBodyInstrs, recBuildPhaseCInstrs, recBuildPhaseCOuterBody,
    recBuildPhaseCInnerBody, recBuildPhaseDInstrs, recBuildPhaseDLoopBody, recBuildPhaseEInstrs,
    List.append_assoc, List.cons_append, List.nil_append]
  rw [hPreEq, hBlkEq, hAEq, hBEq, hCHEq, hCOBlkEq, hCOLpEq, hCOPreEq, hCIBlkEq, hCILpEq,
    hCI1Eq, hCI2Eq, hCI3Eq, hEndCILp, hEndCIBlk, hCOPostEq, hEndCOLp, hEndCOBlk,
    hDHEq, hDBlkEq, hDLpEq, hD1Eq, hD2Eq, hD3Eq, hEndDLp, hEndDBlk, hE1Eq, hE2Eq,
    hEndBlk, hClnEq, hEndTop]
  simp only [List.append_nil]

end Proofs.E4InductQuot
