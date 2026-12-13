import Kernel
import Wasm.Decode
import Generated.AllKernelBytes
import Generated.VerticalBytes
import GeneratedVerify.VerifyKernelBytes

/-!
  `Proofs.E4InductQuot.MutualDecode` — 100% Exact Real-Bytecode Decode of
  `$add_mutual_inductive` (`spec_281`, 2,281 bytes) & `verifyKernelEnv` Lock.

  Decomposes `spec_281` into its 6 exact phases:
  - `mutualPreludeInstrs` (bytes `3..126`)
  - `mutualPhaseAInstrs` (bytes `128..580`, inductive validation & param matching)
  - `mutualPhaseBInstrs` (bytes `580..781`, `kind = 6` `Induct` registration)
  - `mutualPhaseCDInstrs` (bytes `781..1975`, ctor validation, univ/pos/subsingleton, `kind = 7` registration)
  - `mutualPhaseEInstrs` (bytes `1975..2071`, `kind = 8` `Rec` registration & `return 1`)
  - `mutualRollbackInstrs` (bytes `2072..2280`, transactional rollback & `return 0`)

  Every phase is linked verbatim to `spec_281.rawBytes` by `rfl` via `Decode.decodePrefix` +
  `Decode.decodeInstrs_block_head`, yielding the complete `decode_add_mutual_inductive` theorem
  for all 2,281 bytes with zero custom axioms and default heartbeat limits.
-/

namespace Proofs.E4InductQuot

open Wasm Generated.All Generated.Vertical

-- =============================================================================
-- 1. Exact `verifyKernelEnv` = `allKernelEnv` Bytecode Locks (`rfl`)
-- =============================================================================

/-- `spec_281` (`$add_mutual_inductive`, 2,281 B) is byte-for-byte identical in `GeneratedVerify`. -/
theorem spec_281_verify_eq : GeneratedVerify.spec_281 = Generated.All.spec_281 := rfl

/-- `spec_282` (`$add_inductive`, 62 B) is byte-for-byte identical in `GeneratedVerify`. -/
theorem spec_282_verify_eq : GeneratedVerify.spec_282 = Generated.All.spec_282 := rfl

/-- `spec_257` (`$add_quot`, 673 B) is byte-for-byte identical in `GeneratedVerify`. -/
theorem spec_257_verify_eq : GeneratedVerify.spec_257 = Generated.All.spec_257 := rfl

-- =============================================================================
-- 2. Exact Phase AST Definitions of `$add_mutual_inductive` (`spec_281`)
-- =============================================================================

/-- Phase 0 (Prelude, bytes `3..126`): bounds check, `$chk_lparams_unique`, stack/meta setup. -/
def mutualPreludeInstrs : List Instr := [
  .localGet 4, .i32Eqz, .localGet 4, .i32Const 64, .i32GtU, .i32Or,
  .ifElse .empty [.i32Const 9, .localGet 4, .i32Const 0, .call FuncId.set_error, .i32Const 0, .ret] [],
  .localGet 0, .localGet 1, .call FuncId.chk_lparams_unique, .i32Eqz,
  .ifElse .empty [.i32Const 0, .ret] [], .globalGet 5, .localSet 6, .globalGet 6, .localSet 7,
  .globalGet 10, .localSet 8, .localGet 8, .localSet 58, .localGet 8, .i32Const 4, .i32Add, .localSet 9,
  .localGet 9, .i32Const 4096, .i32Add, .localSet 10, .localGet 10, .i32Const 0x3BFFFFF0, .i32GtU,
  .ifElse .empty [.i32Const 13, .localGet 4, .i32Const 0, .call FuncId.set_error, .i32Const 0, .ret] [],
  .localGet 58, .localGet 4, .i32Store 2 0, .localGet 10, .globalSet 10, .i32Const 0, .localSet 34,
  .i32Const 0, .localSet 35, .i32Const 0, .localSet 36, .i32Const 0, .localSet 31, .i32Const 0,
  .localSet 30
]

/-- Phase A (bytes `128..580`): validate all `num_inds` inductive types, walk telescopes, match params. -/
def mutualPhaseAInstrs : List Instr := [
  .i32Const 0, .localSet 11,
  .block .empty [.loop .empty [.localGet 11, .localGet 4, .i32GeU, .brIf 1, .localGet 3, .localGet 11, .i32Const 4, .i32Shl, .i32Add, .localSet 15, .localGet 9, .localGet 11, .i32Const 6, .i32Shl, .i32Add, .localSet 16, .localGet 15, .i32Load 2 0, .localSet 17, .localGet 15, .i32Load 2 4, .localSet 18, .localGet 15, .i32Load 2 8, .localSet 19, .localGet 15, .i32Load 2 12, .localSet 20, .localGet 17, .localGet 18, .localGet 0, .localGet 1, .call FuncId.chk_validate_type_decl, .i32Eqz, .ifElse .empty [.br 3] [], .localGet 18, .localSet 23, .i32Const 0, .localSet 25, .block .empty [.loop .empty [.localGet 23, .call FuncId.whnf, .localSet 23, .localGet 23, .call FuncId.chk_expr_tag, .i32Const 6, .i32Ne, .brIf 1, .localGet 23, .call FuncId.chk_lctx_push_binder, .localSet 41, .localGet 41, .i32Eqz, .ifElse .empty [.br 5] [], .localGet 23, .call FuncId.chk_expr_c, .localGet 41, .call FuncId.expr_mk_fvar, .call FuncId.expr_instantiate1, .localSet 23, .localGet 25, .i32Const 1, .i32Add, .localSet 25, .br 0]], .localGet 7, .globalSet 6, .localGet 23, .call FuncId.chk_expr_tag, .i32Const 2, .i32Ne, .localGet 25, .localGet 2, .i32LtU, .i32Or, .ifElse .empty [.i32Const 9, .localGet 17, .localGet 23, .call FuncId.set_error, .br 3] [], .localGet 23, .call FuncId.chk_expr_a, .localSet 27, .localGet 25, .localGet 2, .i32Sub, .localSet 26, .localGet 27, .call FuncId.level_is_nonzero, .i32Eqz, .ifElse .empty [.i32Const 1, .localSet 30] [], .localGet 17, .i32Const 0x636572, .i32Const 0, .i32Const 3, .call FuncId.chk_mk_name_u32x2, .localSet 21, .localGet 21, .i32Eqz, .ifElse .empty [.br 3] [], .localGet 16, .i32Const 0, .i32Const 64, .memoryFill, .localGet 16, .localGet 17, .i32Store 2 0, .localGet 16, .localGet 26, .i32Store 2 4, .localGet 16, .localGet 27, .i32Store 2 8, .localGet 16, .localGet 31, .i32Store 2 24, .localGet 16, .localGet 21, .i32Store 2 28, .localGet 16, .localGet 18, .i32Store 2 32, .localGet 16, .localGet 19, .i32Store 2 36, .localGet 16, .localGet 20, .i32Store 2 40, .localGet 31, .localGet 20, .i32Add, .localSet 31, .localGet 11, .i32Const 0, .i32Ne, .localGet 2, .i32Const 0, .i32Ne, .i32And, .ifElse .empty [.localGet 3, .i32Load 2 4, .localSet 24, .localGet 18, .localSet 23, .i32Const 0, .localSet 13, .block .empty [.loop .empty [.localGet 13, .localGet 2, .i32GeU, .brIf 1, .localGet 24, .call FuncId.whnf, .localSet 24, .localGet 23, .call FuncId.whnf, .localSet 23, .localGet 24, .call FuncId.chk_expr_b, .localGet 23, .call FuncId.chk_expr_b, .call FuncId.is_def_eq, .i32Eqz, .ifElse .empty [.i32Const 9, .localGet 17, .localGet 13, .call FuncId.set_error, .br 6] [], .localGet 24, .call FuncId.chk_lctx_push_binder, .localSet 41, .localGet 41, .i32Eqz, .ifElse .empty [.br 6] [], .localGet 41, .call FuncId.expr_mk_fvar, .localSet 43, .localGet 24, .call FuncId.chk_expr_c, .localGet 43, .call FuncId.expr_instantiate1, .localSet 24, .localGet 23, .call FuncId.chk_expr_c, .localGet 43, .call FuncId.expr_instantiate1, .localSet 23, .localGet 13, .i32Const 1, .i32Add, .localSet 13, .br 0]], .localGet 7, .globalSet 6] [], .localGet 11, .i32Const 1, .i32Add, .localSet 11, .br 0]]
]

/-- Phase B (bytes `580..781`): provisionally register all `num_inds` `Induct` (`kind = 6`) decls. -/
def mutualPhaseBInstrs : List Instr := [
  .i32Const 0, .localSet 11,
  .block .empty [.loop .empty [.localGet 11, .localGet 4, .i32GeU, .brIf 1, .localGet 3, .localGet 11, .i32Const 4, .i32Shl, .i32Add, .localSet 15, .localGet 9, .localGet 11, .i32Const 6, .i32Shl, .i32Add, .localSet 16, .localGet 15, .i32Load 2 0, .localSet 17, .localGet 15, .i32Load 2 4, .localSet 18, .localGet 15, .i32Load 2 8, .localSet 19, .localGet 15, .i32Load 2 12, .localSet 20, .localGet 16, .i32Load 2 4, .localSet 26, .call FuncId.chk_decl_alloc, .localSet 32, .localGet 32, .i32Eqz, .ifElse .empty [.br 3] [], .localGet 32, .call FuncId.chk_decl_addr, .localSet 33, .localGet 33, .i32Const 6, .i32Store 2 0, .localGet 33, .localGet 17, .i32Store 2 4, .localGet 33, .localGet 0, .i32Store 2 8, .localGet 33, .localGet 1, .i32Store 2 12, .localGet 33, .localGet 18, .i32Store 2 16, .localGet 33, .localGet 2, .i32Store 2 24, .localGet 33, .localGet 26, .i32Store 2 28, .localGet 33, .localGet 20, .i32Store 2 32, .localGet 33, .localGet 19, .i32Store 2 36, .localGet 33, .localGet 5, .i32Const 1, .i32And, .i32Store 2 40, .localGet 32, .call FuncId.env_insert, .i32Eqz, .ifElse .empty [.br 3] [], .localGet 16, .localGet 32, .i32Store 2 12, .localGet 34, .i32Const 1, .i32Add, .localSet 34, .localGet 11, .i32Const 1, .i32Add, .localSet 11, .br 0]],
  .call FuncId.bump_cache_epoch
]

/-- Phase CD sub-block 1 (bytes `789..814`): outer loop header & `meta_k` computation. -/
def mutualCDHeadInstrs : List Instr := [
  .localGet 11, .localGet 58, .i32Load 2 0, .i32GeU, .brIf 1, .localGet 9, .localGet 11, .i32Const 6,
  .i32Shl, .i32Add, .localSet 16, .localGet 11, .localGet 4, .i32GeU
]

/-- Phase CD sub-block 2 (bytes `814..1055`): nested auxiliary inductive positivity branch (`k >= num_inds`). -/
def mutualCDAuxInstr : Instr :=
  .ifElse .empty [.localGet 16, .i32Load 2 0, .localSet 17, .localGet 16, .i32Load 2 8, .localSet 27, .localGet 16, .i32Load 2 36, .localSet 19, .localGet 16, .i32Load 2 40, .localSet 20, .localGet 16, .localGet 31, .i32Store 2 24, .localGet 31, .localGet 20, .i32Add, .localSet 31, .localGet 27, .call FuncId.level_is_nonzero, .i32Eqz, .ifElse .empty [.i32Const 1, .localSet 30] [], .i32Const 0, .localSet 12, .block .empty [.loop .empty [.localGet 12, .localGet 20, .i32GeU, .brIf 1, .localGet 19, .localGet 12, .i32Const 3, .i32Shl, .i32Add, .i32Load 2 0, .localSet 37, .localGet 19, .localGet 12, .i32Const 3, .i32Shl, .i32Add, .i32Const 4, .i32Add, .i32Load 2 0, .localSet 38, .globalGet 10, .localSet 44, .localGet 38, .localGet 2, .localGet 37, .call FuncId.chk_push_ctor_params, .localSet 23, .localGet 23, .i32Eqz, .ifElse .empty [.br 6] [], .block .empty [.loop .empty [.localGet 23, .call FuncId.whnf, .localSet 23, .localGet 23, .call FuncId.chk_expr_tag, .i32Const 6, .i32Ne, .brIf 1, .localGet 23, .call FuncId.chk_expr_b, .localSet 49, .localGet 49, .localGet 9, .localGet 4, .localGet 58, .localGet 44, .localGet 2, .call FuncId.chk_is_pos_arg_mutual, .i32Eqz, .ifElse .empty [.i32Const 9, .localGet 37, .localGet 49, .call FuncId.set_error, .br 8] [], .localGet 23, .call FuncId.chk_lctx_push_binder, .localSet 41, .localGet 41, .i32Eqz, .ifElse .empty [.br 8] [], .localGet 23, .call FuncId.chk_expr_c, .localGet 41, .call FuncId.expr_mk_fvar, .call FuncId.expr_instantiate1, .localSet 23, .br 0]], .localGet 7, .globalSet 6, .localGet 10, .globalSet 10, .localGet 12, .i32Const 1, .i32Add, .localSet 12, .br 0]], .localGet 11, .i32Const 1, .i32Add, .localSet 11, .br 1] []

/-- Phase CD sub-block 3 (bytes `1055..1150`): primary inductive metadata load & subsingleton init. -/
def mutualCDPrimSetupInstrs : List Instr := [
  .localGet 3, .localGet 11, .i32Const 4, .i32Shl, .i32Add, .localSet 15, .localGet 15, .i32Load 2 0,
  .localSet 17, .localGet 15, .i32Load 2 8, .localSet 19, .localGet 15, .i32Load 2 12, .localSet 20,
  .localGet 16, .i32Load 2 4, .localSet 26, .localGet 16, .i32Load 2 8, .localSet 27, .localGet 16,
  .i32Load 2 12, .localSet 32, .localGet 27, .call FuncId.level_is_zero, .localSet 28, .localGet 27,
  .call FuncId.level_is_nonzero, .i32Eqz, .localSet 29, .i32Const 0, .localSet 48, .i32Const 0,
  .localSet 53, .localGet 4, .i32Const 1, .i32Eq, .localGet 20, .i32Const 1, .i32LeU, .i32And,
  .ifElse .empty [.i32Const 1, .localSet 53] [], .i32Const 0, .localSet 12
]

/-- Phase CD inner ctor loop part 1 (bytes `1154..1230`): `$chk_validate_type_decl` & `$chk_push_ctor_params`. -/
def mutualCtorsP1Instrs : List Instr := [
  .localGet 12, .localGet 20, .i32GeU, .brIf 1, .localGet 19, .localGet 12, .i32Const 3, .i32Shl,
  .i32Add, .i32Load 2 0, .localSet 37, .localGet 19, .localGet 12, .i32Const 3, .i32Shl, .i32Add,
  .i32Const 4, .i32Add, .i32Load 2 0, .localSet 38, .localGet 37, .localGet 38, .localGet 0,
  .localGet 1, .call FuncId.chk_validate_type_decl, .i32Eqz, .ifElse .empty [.br 5] [], .globalGet 10,
  .localSet 44, .localGet 38, .localGet 2, .localGet 37, .call FuncId.chk_push_ctor_params,
  .localSet 23, .localGet 23, .i32Eqz, .ifElse .empty [.br 5] []
]

/-- Phase CD inner ctor loop part 2 (bytes `1230..1403`): constructor field loop (universe & positivity). -/
def mutualCtorsP2Instrs : List Instr := [
  .globalGet 10, .localSet 45, .i32Const 0, .localSet 47,
  .block .empty [.loop .empty [.localGet 23, .call FuncId.whnf, .localSet 23, .localGet 23, .call FuncId.chk_expr_tag, .i32Const 6, .i32Ne, .brIf 1, .localGet 23, .call FuncId.chk_expr_b, .localSet 49, .localGet 28, .i32Eqz, .ifElse .empty [.localGet 49, .call FuncId.infer_type, .localSet 22, .localGet 22, .i32Eqz, .ifElse .empty [.br 8] [], .localGet 22, .call FuncId.ensure_sort, .localSet 50, .localGet 50, .i32Const 0, .i32LtS, .ifElse .empty [.br 8] [], .localGet 27, .localGet 50, .call FuncId.level_is_geq, .i32Eqz, .ifElse .empty [.i32Const 9, .localGet 37, .localGet 50, .call FuncId.set_error, .br 8] []] [], .localGet 49, .localGet 9, .localGet 4, .localGet 58, .localGet 44, .localGet 2, .call FuncId.chk_is_pos_arg_mutual, .i32Eqz, .ifElse .empty [.i32Const 9, .localGet 37, .localGet 49, .call FuncId.set_error, .br 7] [], .localGet 23, .call FuncId.chk_lctx_push_binder, .localSet 41, .localGet 41, .i32Eqz, .ifElse .empty [.br 7] [], .localGet 41, .call FuncId.chk_spb_push, .i32Eqz, .ifElse .empty [.br 7] [], .localGet 23, .call FuncId.chk_expr_c, .localGet 41, .call FuncId.expr_mk_fvar, .call FuncId.expr_instantiate1, .localSet 23, .localGet 47, .i32Const 1, .i32Add, .localSet 47, .br 0]]
]

/-- Phase CD inner ctor loop part 3 (bytes `1403..1626`): return-type head, levels, and param checks. -/
def mutualCtorsP3Instrs : List Instr := [
  .globalGet 10, .localSet 46, .localGet 23, .call FuncId.chk_unwind_app, .localSet 51, .localGet 51,
  .i32Eqz, .ifElse .empty [.br 5] [], .globalGet 10, .localGet 46, .i32Sub, .i32Const 2, .i32ShrU,
  .localSet 52, .localGet 51, .call FuncId.chk_expr_tag, .i32Const 3, .i32Ne, .localGet 51,
  .call FuncId.chk_expr_a, .localGet 17, .i32Ne, .i32Or, .localGet 52, .localGet 2, .localGet 26,
  .i32Add, .i32Ne, .i32Or,
  .ifElse .empty [.i32Const 9, .localGet 37, .localGet 23, .call FuncId.set_error, .br 5] [],
  .localGet 51, .call FuncId.chk_expr_c, .localGet 1, .i32Ne,
  .ifElse .empty [.i32Const 9, .localGet 37, .localGet 51, .call FuncId.set_error, .br 5] [],
  .i32Const 0, .localSet 13,
  .block .empty [.loop .empty [.localGet 13, .localGet 1, .i32GeU, .brIf 1, .localGet 51, .call FuncId.chk_expr_b, .localGet 13, .i32Const 2, .i32Shl, .i32Add, .i32Load 2 0, .localGet 0, .localGet 13, .i32Const 2, .i32Shl, .i32Add, .i32Load 2 0, .call FuncId.level_mk_param, .call FuncId.level_is_equiv, .i32Eqz, .ifElse .empty [.i32Const 9, .localGet 37, .localGet 13, .call FuncId.set_error, .br 7] [], .localGet 13, .i32Const 1, .i32Add, .localSet 13, .br 0]],
  .i32Const 0, .localSet 13,
  .block .empty [.loop .empty [.localGet 13, .localGet 2, .i32GeU, .brIf 1, .localGet 46, .localGet 13, .i32Const 2, .i32Shl, .i32Add, .i32Load 2 0, .localGet 44, .localGet 13, .i32Const 2, .i32Shl, .i32Add, .i32Load 2 0, .call FuncId.is_def_eq, .i32Eqz, .ifElse .empty [.i32Const 9, .localGet 37, .localGet 13, .call FuncId.set_error, .br 7] [], .localGet 13, .i32Const 1, .i32Add, .localSet 13, .br 0]]
]

/-- Phase CD inner ctor loop part 4 (bytes `1626..1764`): subsingleton field eligibility loop. -/
def mutualCtorsP4Instrs : List Instr := [
  .localGet 29, .localGet 53, .i32And,
  .ifElse .empty [.i32Const 0, .localSet 13, .block .empty [.loop .empty [.localGet 13, .localGet 47, .i32GeU, .brIf 1, .localGet 45, .localGet 13, .i32Const 2, .i32Shl, .i32Add, .i32Load 2 0, .localSet 42, .localGet 42, .call FuncId.lctx_get_type, .localSet 49, .localGet 49, .call FuncId.chk_is_prop_type, .i32Eqz, .ifElse .empty [.i32Const 0, .localSet 54, .localGet 42, .call FuncId.expr_mk_fvar, .localSet 43, .i32Const 0, .localSet 14, .block .empty [.loop .empty [.localGet 14, .localGet 26, .i32GeU, .brIf 1, .localGet 46, .localGet 2, .localGet 14, .i32Add, .i32Const 2, .i32Shl, .i32Add, .i32Load 2 0, .localGet 43, .call FuncId.is_def_eq, .ifElse .empty [.i32Const 1, .localSet 54, .br 2] [], .localGet 14, .i32Const 1, .i32Add, .localSet 14, .br 0]], .localGet 54, .i32Eqz, .ifElse .empty [.i32Const 0, .localSet 53, .br 3] []] [], .localGet 13, .i32Const 1, .i32Add, .localSet 13, .br 0]]] []
]

/-- Phase CD inner ctor loop part 5 (bytes `1764..1899`): restore stacks & register `Ctor` (`kind = 7`). -/
def mutualCtorsP5Instrs : List Instr := [
  .localGet 7, .globalSet 6, .localGet 10, .globalSet 10, .call FuncId.chk_decl_alloc, .localSet 39,
  .localGet 39, .i32Eqz, .ifElse .empty [.br 5] [], .localGet 39, .call FuncId.chk_decl_addr,
  .localSet 40, .localGet 40, .i32Const 7, .i32Store 2 0, .localGet 40, .localGet 37, .i32Store 2 4,
  .localGet 40, .localGet 0, .i32Store 2 8, .localGet 40, .localGet 1, .i32Store 2 12, .localGet 40,
  .localGet 38, .i32Store 2 16, .localGet 40, .localGet 17, .i32Store 2 20, .localGet 40, .localGet 12,
  .i32Store 2 24, .localGet 40, .localGet 2, .i32Store 2 28, .localGet 40, .localGet 47, .i32Store 2 32,
  .localGet 40, .localGet 32, .i32Store 2 44, .localGet 39, .call FuncId.env_insert, .i32Eqz,
  .ifElse .empty [.br 5] [], .localGet 35, .i32Const 1, .i32Add, .localSet 35, .localGet 12, .i32Eqz,
  .ifElse .empty [.localGet 47, .localSet 48] [], .localGet 12, .i32Const 1, .i32Add, .localSet 12,
  .br 0
]

/-- Phase CD inner constructor loop (`$ctors_lp`, bytes `1154..1899`). -/
def mutualCtorsLoopBody : List Instr :=
  mutualCtorsP1Instrs ++ mutualCtorsP2Instrs ++ mutualCtorsP3Instrs ++
  mutualCtorsP4Instrs ++ mutualCtorsP5Instrs

/-- Phase CD sub-block 5 (bytes `1901..1973`): `k_rule` & `elim_to_prop_k` flags, advance `k`. -/
def mutualCDTailInstrs : List Instr := [
  .localGet 28, .localGet 4, .i32Const 1, .i32Eq, .i32And, .localGet 20, .i32Const 1, .i32Eq,
  .localGet 48, .i32Eqz, .i32And, .i32And, .localSet 55, .localGet 16, .localGet 55, .i32Store 2 16,
  .localGet 55,
  .ifElse .empty [.localGet 32, .call FuncId.chk_decl_addr, .localSet 33, .localGet 33, .localGet 33, .i32Load 2 40, .i32Const 8, .i32Or, .i32Store 2 40] [],
  .localGet 16, .localGet 29, .localGet 53, .i32Eqz, .i32And, .i32Store 2 20, .localGet 11, .i32Const 1,
  .i32Add, .localSet 11, .br 0
]

/-- Phase CD outer loop body (`$ind_ctors_lp`, bytes `789..1973`). -/
def mutualCDLoopBody : List Instr :=
  mutualCDHeadInstrs ++ [mutualCDAuxInstr] ++ mutualCDPrimSetupInstrs ++
  [.block .empty [.loop .empty mutualCtorsLoopBody]] ++ mutualCDTailInstrs

/-- Phase CD (bytes `781..1975`): constructor validation & registration loop. -/
def mutualPhaseCDInstrs : List Instr :=
  [.i32Const 0, .localSet 11, .block .empty [.loop .empty mutualCDLoopBody]]

/-- Phase E (bytes `1975..2071`): recursor construction (`$chk_build_mutual_recursor`) & `return 1`. -/
def mutualPhaseEInstrs : List Instr := [
  .localGet 58, .i32Load 2 0, .localSet 59, .localGet 59, .i32Const 1, .i32Eq,
  .ifElse .empty [.localGet 9, .i32Load 2 20, .localSet 56] [.localGet 30, .localSet 56], .i32Const 0,
  .localSet 11,
  .block .empty [.loop .empty [.localGet 11, .localGet 59, .i32GeU, .brIf 1, .localGet 11, .localGet 0, .localGet 1, .localGet 2, .localGet 3, .localGet 59, .localGet 9, .localGet 31, .localGet 56, .call FuncId.chk_build_mutual_recursor, .i32Eqz, .ifElse .empty [.br 3] [], .localGet 36, .i32Const 1, .i32Add, .localSet 36, .localGet 11, .i32Const 1, .i32Add, .localSet 11, .br 0]],
  .localGet 8, .globalSet 10, .call FuncId.bump_cache_epoch, .i32Const 1, .ret
]

/-- Phase F (Rollback, bytes `2072..2280`): remove partial recs/ctors/inds, restore globals, `return 0`. -/
def mutualRollbackInstrs : List Instr := [
  .localGet 7, .globalSet 6, .i32Const 0, .localSet 11,
  .block .empty [.loop .empty [.localGet 11, .localGet 36, .i32GeU, .brIf 1, .localGet 9, .localGet 11, .i32Const 6, .i32Shl, .i32Add, .i32Const 28, .i32Add, .i32Load 2 0, .call FuncId.chk_env_remove, .localGet 11, .i32Const 1, .i32Add, .localSet 11, .br 0]],
  .localGet 35, .localSet 57, .i32Const 0, .localSet 11,
  .block .empty [.loop .empty [.localGet 57, .i32Eqz, .localGet 11, .localGet 4, .i32GeU, .i32Or, .brIf 1, .localGet 3, .localGet 11, .i32Const 4, .i32Shl, .i32Add, .localSet 15, .localGet 15, .i32Load 2 8, .localSet 19, .localGet 15, .i32Load 2 12, .localSet 20, .i32Const 0, .localSet 12, .block .empty [.loop .empty [.localGet 57, .i32Eqz, .localGet 12, .localGet 20, .i32GeU, .i32Or, .brIf 1, .localGet 19, .localGet 12, .i32Const 3, .i32Shl, .i32Add, .i32Load 2 0, .call FuncId.chk_env_remove, .localGet 57, .i32Const 1, .i32Sub, .localSet 57, .localGet 12, .i32Const 1, .i32Add, .localSet 12, .br 0]], .localGet 11, .i32Const 1, .i32Add, .localSet 11, .br 0]],
  .i32Const 0, .localSet 11,
  .block .empty [.loop .empty [.localGet 11, .localGet 34, .i32GeU, .brIf 1, .localGet 9, .localGet 11, .i32Const 6, .i32Shl, .i32Add, .i32Load 2 0, .call FuncId.chk_env_remove, .localGet 11, .i32Const 1, .i32Add, .localSet 11, .br 0]],
  .localGet 8, .globalSet 10, .localGet 6, .globalSet 5, .call FuncId.bump_cache_epoch, .i32Const 0
]

/-- Full decoded instruction list of `$add_mutual_inductive` (`spec_281`, 2,281 bytes). -/
def mutualBodyInstrs : List Instr :=
  mutualPreludeInstrs ++
  [.block .empty (mutualPhaseAInstrs ++ mutualPhaseBInstrs ++ mutualPhaseCDInstrs ++ mutualPhaseEInstrs)] ++
  mutualRollbackInstrs

-- =============================================================================
-- 3. 100% Exact Full-Body Decode Theorem (`decode_add_mutual_inductive`)
-- =============================================================================

private theorem decodeInstrs_end_0b {f : Nat} {instrs : List Instr} {t : UInt8} {r : List UInt8}
    (h : Decode.decodeInstrs [0x0b] f = some (instrs, t, r)) :
    instrs = [] ∧ t = 0x0b ∧ r = [] := by
  cases f with
  | zero => simp [Decode.decodeInstrs] at h
  | succ f => simp [Decode.decodeInstrs] at h; exact ⟨h.1, h.2.1.symm, h.2.2⟩

private theorem decodeInstrs_end_0b_cons {f : Nat} {tl : List UInt8}
    {instrs : List Instr} {t : UInt8} {r : List UInt8}
    (h : Decode.decodeInstrs (0x0b :: tl) f = some (instrs, t, r)) :
    instrs = [] ∧ t = 0x0b ∧ r = tl := by
  cases f with
  | zero => simp [Decode.decodeInstrs] at h
  | succ f => simp [Decode.decodeInstrs] at h; exact ⟨h.1, h.2.1.symm, h.2.2.symm⟩

set_option maxRecDepth 16384 in
/-- **100% Exact Kernel-Verified Decode of `$add_mutual_inductive` (`spec_281`, 2,281 bytes)**:
    Links every single byte of `spec_281.rawBytes` verbatim to `mutualBodyInstrs`! -/
theorem decode_add_mutual_inductive {body : FuncBody}
    (hdec : Decode.decodeBody spec_281.rawBytes = some body) :
    body = ⟨54, mutualBodyInstrs⟩ := by
  have hloc : Decode.decodeLocals spec_281.rawBytes = some (54, spec_281.rawBytes.drop 3) := rfl
  have hpPre : Decode.decodePrefix (spec_281.rawBytes.drop 3) 47 100 =
      some (mutualPreludeInstrs, spec_281.rawBytes.drop 126) := rfl
  have hpA : Decode.decodePrefix (spec_281.rawBytes.drop 128) 3 250 =
      some (mutualPhaseAInstrs, spec_281.rawBytes.drop 580) := rfl
  have hpB : Decode.decodePrefix (spec_281.rawBytes.drop 580) 4 150 =
      some (mutualPhaseBInstrs, spec_281.rawBytes.drop 781) := rfl
  have hpCD0 : Decode.decodePrefix (spec_281.rawBytes.drop 781) 2 10 =
      some ([.i32Const 0, .localSet 11], spec_281.rawBytes.drop 785) := rfl
  have hpCDHead : Decode.decodePrefix (spec_281.rawBytes.drop 789) 14 40 =
      some (mutualCDHeadInstrs, spec_281.rawBytes.drop 814) := rfl
  have hpCDAux : Decode.decodePrefix (spec_281.rawBytes.drop 814) 1 180 =
      some ([mutualCDAuxInstr], spec_281.rawBytes.drop 1055) := rfl
  have hpCDPrim : Decode.decodePrefix (spec_281.rawBytes.drop 1055) 45 80 =
      some (mutualCDPrimSetupInstrs, spec_281.rawBytes.drop 1150) := rfl
  have hpC1 : Decode.decodePrefix (spec_281.rawBytes.drop 1154) 37 60 =
      some (mutualCtorsP1Instrs, spec_281.rawBytes.drop 1230) := rfl
  have hpC2 : Decode.decodePrefix (spec_281.rawBytes.drop 1230) 5 120 =
      some (mutualCtorsP2Instrs, spec_281.rawBytes.drop 1403) := rfl
  have hpC3 : Decode.decodePrefix (spec_281.rawBytes.drop 1403) 41 120 =
      some (mutualCtorsP3Instrs, spec_281.rawBytes.drop 1626) := rfl
  have hpC4 : Decode.decodePrefix (spec_281.rawBytes.drop 1626) 4 100 =
      some (mutualCtorsP4Instrs, spec_281.rawBytes.drop 1764) := rfl
  have hpC5 : Decode.decodePrefix (spec_281.rawBytes.drop 1764) 58 80 =
      some (mutualCtorsP5Instrs, spec_281.rawBytes.drop 1899) := rfl
  have hpCDTail : Decode.decodePrefix (spec_281.rawBytes.drop 1901) 29 60 =
      some (mutualCDTailInstrs, spec_281.rawBytes.drop 1973) := rfl
  have hpE : Decode.decodePrefix (spec_281.rawBytes.drop 1975) 15 80 =
      some (mutualPhaseEInstrs, spec_281.rawBytes.drop 2071) := rfl
  have hpRb : Decode.decodePrefix (spec_281.rawBytes.drop 2072) 19 150 =
      some (mutualRollbackInstrs, spec_281.rawBytes.drop 2280) := rfl
  -- Byte-head witnesses (by `rfl`) for block/loop delimiters
  have h126 : spec_281.rawBytes.drop 126 = 0x02 :: 0x40 :: spec_281.rawBytes.drop 128 := rfl
  have h785 : spec_281.rawBytes.drop 785 = 0x02 :: 0x40 :: 0x03 :: 0x40 :: spec_281.rawBytes.drop 789 := rfl
  have h1150 : spec_281.rawBytes.drop 1150 = 0x02 :: 0x40 :: 0x03 :: 0x40 :: spec_281.rawBytes.drop 1154 := rfl
  have h1899 : spec_281.rawBytes.drop 1899 = 0x0b :: 0x0b :: spec_281.rawBytes.drop 1901 := rfl
  have h1973 : spec_281.rawBytes.drop 1973 = 0x0b :: 0x0b :: spec_281.rawBytes.drop 1975 := rfl
  have h2071 : spec_281.rawBytes.drop 2071 = 0x0b :: spec_281.rawBytes.drop 2072 := rfl
  have h2280 : spec_281.rawBytes.drop 2280 = [0x0b] := rfl
  -- Unpack top-level body
  obtain ⟨hnl, _, hd0⟩ := Decode.decodeBody_elim hdec hloc
  obtain ⟨_, _, hPreEq, hd126⟩ := Decode.decodeInstrs_of_decodePrefix hpPre hd0
  rw [h126] at hd126
  obtain ⟨blkBody, moreTop, rAfterBlk, _, _, hBlkEq, hd128, hdAfterBlk⟩ :=
    Decode.decodeInstrs_block_head (r1 := spec_281.rawBytes.drop 128) (bt := .empty) rfl hd126
  -- Unpack inside `$rollback` block: Phase A, Phase B, Phase CD, Phase E
  obtain ⟨_, _, hAEq, hd580⟩ := Decode.decodeInstrs_of_decodePrefix hpA hd128
  obtain ⟨_, _, hBEq, hd781⟩ := Decode.decodeInstrs_of_decodePrefix hpB hd580
  obtain ⟨_, _, hCD0Eq, hd785⟩ := Decode.decodeInstrs_of_decodePrefix hpCD0 hd781
  rw [h785] at hd785
  obtain ⟨cdBlkBody, moreAfterCD, rAfterCD, _, _, hCDBlkEq, hd787, hdAfterCD⟩ :=
    Decode.decodeInstrs_block_head (r1 := 0x03 :: 0x40 :: spec_281.rawBytes.drop 789) (bt := .empty) rfl hd785
  obtain ⟨cdLpBody, moreAfterCDLp, rAfterCDLp, _, _, hCDLpEq, hd789, hdAfterCDLp⟩ :=
    Decode.decodeInstrs_loop_head (r1 := spec_281.rawBytes.drop 789) (bt := .empty) rfl hd787
  -- Inside `$ind_ctors_lp`: head, aux, primSetup, ctors block, tail
  obtain ⟨_, _, hHeadEq, hd814⟩ := Decode.decodeInstrs_of_decodePrefix hpCDHead hd789
  obtain ⟨_, _, hAuxEq, hd1055⟩ := Decode.decodeInstrs_of_decodePrefix hpCDAux hd814
  obtain ⟨_, _, hPrimEq, hd1150⟩ := Decode.decodeInstrs_of_decodePrefix hpCDPrim hd1055
  rw [h1150] at hd1150
  obtain ⟨cBlkBody, moreAfterC, rAfterC, _, _, hCBlkEq, hd1152, hdAfterC⟩ :=
    Decode.decodeInstrs_block_head (r1 := 0x03 :: 0x40 :: spec_281.rawBytes.drop 1154) (bt := .empty) rfl hd1150
  obtain ⟨cLpBody, moreAfterCLp, rAfterCLp, _, _, hCLpEq, hd1154, hdAfterCLp⟩ :=
    Decode.decodeInstrs_loop_head (r1 := spec_281.rawBytes.drop 1154) (bt := .empty) rfl hd1152
  -- Inside `$ctors_lp`: P1..P5
  obtain ⟨_, _, hC1Eq, hd1230⟩ := Decode.decodeInstrs_of_decodePrefix hpC1 hd1154
  obtain ⟨_, _, hC2Eq, hd1403⟩ := Decode.decodeInstrs_of_decodePrefix hpC2 hd1230
  obtain ⟨_, _, hC3Eq, hd1626⟩ := Decode.decodeInstrs_of_decodePrefix hpC3 hd1403
  obtain ⟨_, _, hC4Eq, hd1764⟩ := Decode.decodeInstrs_of_decodePrefix hpC4 hd1626
  obtain ⟨_, _, hC5Eq, hd1899⟩ := Decode.decodeInstrs_of_decodePrefix hpC5 hd1764
  rw [h1899] at hd1899
  obtain ⟨hEndCLp, _, hR1899⟩ := decodeInstrs_end_0b_cons hd1899
  subst hR1899
  obtain ⟨hEndCBlk, _, hR1901⟩ := decodeInstrs_end_0b_cons hdAfterCLp
  subst hR1901
  -- Back in `$ind_ctors_lp`: tail
  obtain ⟨_, _, hTailEq, hd1973⟩ := Decode.decodeInstrs_of_decodePrefix hpCDTail hdAfterC
  rw [h1973] at hd1973
  obtain ⟨hEndCDLp, _, hR1973⟩ := decodeInstrs_end_0b_cons hd1973
  subst hR1973
  obtain ⟨hEndCDBlk, _, hR1975⟩ := decodeInstrs_end_0b_cons hdAfterCDLp
  subst hR1975
  -- Back in `$rollback` block: Phase E
  obtain ⟨_, _, hEEq, hd2071⟩ := Decode.decodeInstrs_of_decodePrefix hpE hdAfterCD
  rw [h2071] at hd2071
  obtain ⟨hEndBlk, _, hR2072⟩ := decodeInstrs_end_0b_cons hd2071
  subst hR2072
  -- Top-level Rollback
  obtain ⟨_, _, hRbEq, hd2280⟩ := Decode.decodeInstrs_of_decodePrefix hpRb hdAfterBlk
  rw [h2280] at hd2280
  obtain ⟨hEndTop, _, _⟩ := decodeInstrs_end_0b hd2280
  -- Assemble all equalities
  cases body
  dsimp only at hnl hPreEq
  subst hnl
  congr 1
  simp only [mutualBodyInstrs, mutualPhaseCDInstrs, mutualCDLoopBody, mutualCtorsLoopBody,
    List.append_assoc, List.cons_append, List.nil_append]
  rw [hPreEq, hBlkEq, hAEq, hBEq, hCD0Eq, hCDBlkEq, hCDLpEq, hHeadEq, hAuxEq, hPrimEq,
    hCBlkEq, hCLpEq, hC1Eq, hC2Eq, hC3Eq, hC4Eq, hC5Eq, hEndCLp, hEndCBlk,
    hTailEq, hEndCDLp, hEndCDBlk, hEEq, hEndBlk, hRbEq, hEndTop]
  simp only [List.cons_append, List.nil_append, List.append_nil]

end Proofs.E4InductQuot
