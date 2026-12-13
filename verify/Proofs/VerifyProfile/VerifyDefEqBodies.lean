import Proofs.WhnfDefEqSound.DefEqCachedPwpn
import GeneratedVerify.VerifyKernelBytes

/-!
  `Proofs.VerifyProfile.VerifyDefEqBodies` — Wave 27 Track B1:
  Exact kernel-verified decoded ASTs of the `VERIFY_PROFILE=1` DefEq functions
  (`GeneratedVerify.spec_205` [499B] and `GeneratedVerify.spec_202` [1091B], BOTH
  with **0 `call_indirect`** and **0 NbE**!), plus real-bytecode leaf call helpers on
  `GeneratedVerify.verifyKernelEnv`.
-/

namespace Proofs.VerifyProfile

open Wasm Wasm.Hoare Kernel Spec Generated.All Generated.Vertical Generated.Decoded
open Proofs.VerticalCore Proofs.VerticalLeaf Proofs.DeclAlloc Proofs.VerticalF2 Proofs.SubstRec Proofs.VerticalF3
open Proofs.CoreDttSound
open Proofs.InferAppBinder (ArenaMono)
open Proofs.WhnfDefEqSound (defEqReadOnlySet instrsReadOnly readOnly_preserves_mem_globals
  cache_epoch_valid_triple cache_epoch_for_triple pwpn_call_step_any_le
  r2_expr_field_triple r2_decl_field_triple)

-- =============================================================================
-- 1. Exact Decoded ASTs of `GeneratedVerify.spec_205` & `GeneratedVerify.spec_202`
-- =============================================================================

/-- Exact decoded AST of `VERIFY_PROFILE=1` `$r2_is_def_eq_cached` (`GeneratedVerify.spec_205`, 499B, 0 `call_indirect`). -/
def body_verify_def_eq_cached : Wasm.FuncBody :=
  { numLocals := 9,
    instrs := [
      .i32Const 28, .call FuncId.stat_inc, .i32Const 56, .i32Load 2 0, .localSet 10, .localGet 10,
      .ifElse .empty [
        .localGet 10, .i32Const 1, .i32LeU, .ifElse .empty [.i32Const 0, .ret] [], .i32Const 56,
        .localGet 10, .i32Const 1, .i32Sub, .i32Store 2 0
      ] [],
      .localGet 0, .localGet 1, .i32Eq, .ifElse .empty [.i32Const 1, .ret] [], .localGet 0, .i32Eqz,
      .localGet 1, .i32Eqz, .i32Or, .ifElse .empty [.i32Const 0, .ret] [], .localGet 0, .localGet 1,
      .i32GtU,
      .ifElse .empty [.localGet 0, .localSet 10, .localGet 1, .localSet 0, .localGet 10, .localSet 1] [],
      .localGet 0, .localGet 1, .call FuncId.r2_ctx_for2, .localSet 8, .globalGet 11, .localSet 7,
      .localGet 0, .i32Const 0x9E3779B1, .i32Mul, .localGet 1, .i32Const 0x85EBCA6B, .i32Mul,
      .i32Xor, .localGet 8, .i32Const 0xC2B2AE35, .i32Mul, .i32Xor, .localSet 3, .localGet 3,
      .localGet 3, .i32Const 16, .i32ShrU, .i32Xor, .i32Const 4095, .i32And, .localSet 4,
      .i32Const 0x37000000, .localGet 4, .i32Const 5, .i32Shl, .i32Add, .localSet 5, .localGet 5,
      .i32Const 16, .i32Add, .localSet 6, .localGet 5, .i32Load 2 12, .localSet 9, .localGet 9,
      .i32Const 2, .i32ShrU, .call FuncId.cache_epoch_valid, .localGet 9, .i32Const 3, .i32And,
      .i32Const 0, .i32Ne, .i32And, .localGet 5, .i32Load 2 0, .localGet 0, .i32Eq, .localGet 5,
      .i32Load 2 4, .localGet 1, .i32Eq, .localGet 5, .i32Load 2 8, .localGet 8, .i32Eq, .i32And,
      .i32And, .i32And,
      .ifElse .empty [.i32Const 32, .call FuncId.stat_inc, .localGet 9, .i32Const 3, .i32And, .i32Const 1, .i32Sub, .ret] [],
      .localGet 6, .i32Load 2 12, .localSet 9, .localGet 9, .i32Const 2, .i32ShrU,
      .call FuncId.cache_epoch_valid, .localGet 9, .i32Const 3, .i32And, .i32Const 0, .i32Ne,
      .i32And, .localGet 6, .i32Load 2 0, .localGet 0, .i32Eq, .localGet 6, .i32Load 2 4,
      .localGet 1, .i32Eq, .localGet 6, .i32Load 2 8, .localGet 8, .i32Eq, .i32And, .i32And,
      .i32And,
      .ifElse .empty [.i32Const 32, .call FuncId.stat_inc, .localGet 9, .i32Const 3, .i32And, .i32Const 1, .i32Sub, .ret] [],
      .i32Const 0xFFFFFFFF, .localSet 11, .localGet 8, .i32Eqz, .globalGet 37, .i32Eqz, .i32And,
      .ifElse .empty [
        .localGet 0, .call FuncId.r2_is_redex_root, .localGet 1, .call FuncId.r2_is_redex_root, .i32Or,
        .ifElse .empty [.i32Const 0xFFFFFFFF, .localSet 11] []
      ] [],
      .localGet 11, .i32Const 0, .i32LtS,
      .ifElse .empty [
        .globalGet 37, .i32Const 1, .i32Add, .globalSet 37, .localGet 0, .localGet 1, .localGet 2,
        .call FuncId.r2_is_def_eq_core, .localSet 11, .globalGet 37, .i32Const 1, .i32Sub, .globalSet 37
      ] [],
      .localGet 11, .i32Const 56, .i32Load 2 0, .i32Const 1, .i32Ne, .i32Or, .localGet 8, .i32Eqz,
      .localGet 0, .localGet 1, .call FuncId.r2_ctx_for2, .localGet 8, .i32Eq, .i32Or, .i32And,
      .ifElse .empty [
        .localGet 0, .localGet 1, .call FuncId.cache_epoch_for, .localSet 7, .localGet 7,
        .i32Const 2, .i32Shl, .localGet 11, .i32Const 1, .i32Add, .i32Or, .localSet 9, .localGet 5,
        .i32Load 2 12, .i32Const 2, .i32ShrU, .call FuncId.cache_epoch_valid, .i32Eqz,
        .ifElse .empty [.localGet 5, .localSet 10] [
          .localGet 6, .i32Load 2 12, .i32Const 2, .i32ShrU, .call FuncId.cache_epoch_valid, .i32Eqz,
          .ifElse .empty [.localGet 6, .localSet 10] [
            .localGet 6, .localGet 5, .i64Load 3 0, .i64Store 3 0, .localGet 6, .localGet 5,
            .i64Load 3 8, .i64Store 3 8, .localGet 5, .localSet 10
          ]
        ],
        .localGet 10, .localGet 0, .i32Store 2 0, .localGet 10, .localGet 1, .i32Store 2 4,
        .localGet 10, .localGet 8, .i32Store 2 8, .localGet 10, .localGet 9, .i32Store 2 12
      ] [],
      .localGet 11
    ] }

set_option maxRecDepth 16384 in
theorem decode_verify_def_eq_cached :
    Decode.decodeBody GeneratedVerify.spec_205.rawBytes = some body_verify_def_eq_cached := rfl

/-- Exact decoded AST of `VERIFY_PROFILE=1` `$r2_is_def_eq_core` (`GeneratedVerify.spec_202`, 1091B, 0 `call_indirect`). -/
def body_verify_def_eq_core : Wasm.FuncBody :=
  { numLocals := 14,
    instrs := [
      .localGet 0, .call FuncId.whnf_core, .localSet 3, .localGet 1, .call FuncId.whnf_core,
      .localSet 4, .localGet 3, .localGet 4, .i32Eq, .ifElse .empty [.i32Const 1, .ret] [],
      .localGet 3, .localSet 5, .localGet 4, .localSet 6, .localGet 3, .call FuncId.r2_expr_tag,
      .localSet 7, .localGet 4, .call FuncId.r2_expr_tag, .localSet 8, .localGet 7, .localGet 8, .i32Eq,
      .ifElse .empty [
        .localGet 3, .localGet 4, .localGet 7, .call FuncId.r2_def_eq_leaf, .localSet 15,
        .localGet 15, .i32Const 0, .i32GeS, .ifElse .empty [.localGet 15, .ret] [], .localGet 7,
        .i32Const 6, .i32Eq,
        .ifElse .empty [.localGet 3, .localGet 4, .i32Const 6, .call FuncId.r2_is_def_eq_binding, .ret] [],
        .localGet 7, .i32Const 3, .i32Eq,
        .ifElse .empty [
          .localGet 3, .call FuncId.r2_expr_a, .localGet 4, .call FuncId.r2_expr_a, .i32Eq,
          .localGet 3, .call FuncId.r2_expr_b, .localGet 3, .call FuncId.r2_expr_c, .localGet 4,
          .call FuncId.r2_expr_b, .localGet 4, .call FuncId.r2_expr_c, .call FuncId.r2_levels_equiv,
          .i32And, .ifElse .empty [.i32Const 1, .ret] []
        ] []
      ] [],
      .localGet 2, .i32Eqz, .i32Const 836, .i32Const 1, .localGet 7, .i32Shl, .i32Const 1,
      .localGet 8, .i32Shl, .i32Or, .i32And, .i32Eqz, .localGet 5,
      .call FuncId.r2_statically_not_proof, .i32Eqz, .i32And, .i32And,
      .ifElse .empty [
        .localGet 5, .call FuncId.infer_type_only, .localSet 9, .localGet 9,
        .ifElse .empty [
          .localGet 9, .call FuncId.is_prop,
          .ifElse .empty [
            .localGet 6, .call FuncId.infer_type_only, .localSet 10, .localGet 10,
            .ifElse .empty [.localGet 9, .localGet 10, .call FuncId.is_def_eq_types, .ret] []
          ] []
        ] []
      ] [],
      .block .empty [
        .loop .empty [
          .localGet 3, .localGet 4, .i32Eq, .ifElse .empty [.i32Const 1, .ret] [], .localGet 3,
          .call FuncId.r2_get_def_decl, .localSet 11, .localGet 4, .call FuncId.r2_get_def_decl,
          .localSet 12, .localGet 11, .i32Eqz, .localGet 12, .i32Eqz, .i32And,
          .ifElse .empty [.br 2] [], .localGet 11, .i32Const 0, .i32Ne, .localGet 12, .i32Const 0, .i32Ne, .i32And,
          .ifElse .empty [
            .localGet 11, .localGet 12, .i32Eq, .localGet 11, .call FuncId.r2_decl_hints,
            .i32Const 0xFFFFFFFF, .i32Ne, .i32And,
            .ifElse .empty [
              .localGet 11, .call FuncId.r2_decl_value, .localSet 9,
              .block .empty [.loop .empty [.localGet 9, .call FuncId.r2_expr_tag, .i32Const 5, .i32Ne, .brIf 1, .localGet 9, .call FuncId.r2_expr_c, .localSet 9, .br 0]],
              .localGet 9, .call FuncId.r2_expr_tag, .i32Const 10, .i32Ne, .localSet 15, .localGet 15,
              .ifElse .empty [
                .i32Const 56, .i32Load 2 0, .i32Eqz,
                .ifElse .empty [
                  .i32Const 56, .i32Const 512, .i32Store 2 0, .localGet 3, .localGet 4,
                  .localGet 11, .call FuncId.r2_is_def_eq_spine, .localSet 15, .i32Const 56,
                  .i32Const 0, .i32Store 2 0, .localGet 15, .ifElse .empty [.i32Const 1, .ret] []
                ] [.localGet 3, .localGet 4, .localGet 11, .call FuncId.r2_is_def_eq_spine, .ifElse .empty [.i32Const 1, .ret] []]
              ] []
            ] []
          ] [],
          .globalGet 37, .i32Const 3, .i32LeU, .localGet 16, .i32Const 4, .i32Eq, .localGet 16,
          .i32Eqz, .localGet 3, .call FuncId.r2_expr_tag, .i32Const 8, .i32Eq, .localGet 4,
          .call FuncId.r2_expr_tag, .i32Const 8, .i32Eq, .i32Or, .localGet 11, .i32Eqz,
          .i32Const 0x32800004, .localGet 11, .i32Const 6, .i32Shl, .i32Add, .i32Load 2 0,
          .call FuncId.red_match_nat_op, .i32Eqz, .i32Or, .localGet 12, .i32Eqz,
          .i32Const 0x32800004, .localGet 12, .i32Const 6, .i32Shl, .i32Add, .i32Load 2 0,
          .call FuncId.red_match_nat_op, .i32Eqz, .i32Or, .i32And, .i32And, .i32And, .i32Or, .i32And,
          .ifElse .empty [
            .i32Const 5, .localSet 16, .localGet 3, .call FuncId.r2_expr_flags, .localGet 4,
            .call FuncId.r2_expr_flags, .i32Or, .i32Const 1, .i32And, .i32Eqz,
            .ifElse .empty [.i32Const 0xFFFFFFFF, .localSet 15, .localGet 15, .i32Const 0, .i32GeS, .ifElse .empty [.localGet 15, .ret] []] []
          ] [.localGet 16, .i32Const 1, .i32Add, .localSet 16],
          .localGet 11, .i32Const 0, .i32Ne, .localGet 12, .i32Const 0, .i32Ne, .i32And,
          .ifElse .empty [
            .localGet 11, .call FuncId.r2_decl_hints, .localSet 13, .localGet 12, .call FuncId.r2_decl_hints, .localSet 14,
            .i32Const 0, .localSet 15, .localGet 11, .localGet 12, .i32Eq, .localGet 13, .localGet 14, .i32GeU, .i32Or,
            .ifElse .empty [.localGet 3, .call FuncId.r2_unfold_def_step, .localSet 9, .localGet 9, .ifElse .empty [.localGet 9, .call FuncId.whnf_core, .localSet 3, .i32Const 1, .localSet 15] []] [],
            .localGet 11, .localGet 12, .i32Eq, .localGet 14, .localGet 13, .i32GeU, .i32Or,
            .ifElse .empty [.localGet 4, .call FuncId.r2_unfold_def_step, .localSet 10, .localGet 10, .ifElse .empty [.localGet 10, .call FuncId.whnf_core, .localSet 4, .i32Const 1, .localSet 15] []] [],
            .localGet 15, .i32Eqz, .brIf 2, .br 1
          ] [],
          .localGet 11,
          .ifElse .empty [.localGet 3, .call FuncId.r2_unfold_def_step, .localSet 9, .localGet 9, .i32Eqz, .brIf 2, .localGet 9, .call FuncId.whnf_core, .localSet 3]
            [.localGet 4, .call FuncId.r2_unfold_def_step, .localSet 10, .localGet 10, .i32Eqz, .brIf 2, .localGet 10, .call FuncId.whnf_core, .localSet 4],
          .br 0
        ]
      ],
      .localGet 3, .localGet 4, .i32Eq, .ifElse .empty [.i32Const 1, .ret] [], .localGet 3,
      .call FuncId.r2_expr_tag, .localSet 7, .localGet 4, .call FuncId.r2_expr_tag, .localSet 8,
      .localGet 7, .i32Const 5, .i32Eq, .localGet 8, .i32Const 5, .i32Ne, .i32And,
      .ifElse .empty [.localGet 3, .localGet 4, .call FuncId.r2_def_eq_eta, .ifElse .empty [.i32Const 1, .ret] []] [],
      .localGet 7, .i32Const 5, .i32Ne, .localGet 8, .i32Const 5, .i32Eq, .i32And,
      .ifElse .empty [.localGet 4, .localGet 3, .call FuncId.r2_def_eq_eta, .ifElse .empty [.i32Const 1, .ret] []] [],
      .localGet 7, .i32Const 8, .i32Eq, .localGet 8, .i32Const 8, .i32Ne, .i32And,
      .ifElse .empty [.localGet 3, .localGet 4, .call FuncId.r2_def_eq_lit_nat, .ret] [],
      .localGet 7, .i32Const 8, .i32Ne, .localGet 8, .i32Const 8, .i32Eq, .i32And,
      .ifElse .empty [.localGet 4, .localGet 3, .call FuncId.r2_def_eq_lit_nat, .ret] [],
      .localGet 7, .i32Const 9, .i32Eq, .localGet 8, .i32Const 9, .i32Ne, .i32And,
      .ifElse .empty [.localGet 3, .localGet 4, .call FuncId.r2_def_eq_lit_str, .ret] [],
      .localGet 7, .i32Const 9, .i32Ne, .localGet 8, .i32Const 9, .i32Eq, .i32And,
      .ifElse .empty [.localGet 4, .localGet 3, .call FuncId.r2_def_eq_lit_str, .ret] [],
      .localGet 7, .localGet 8, .i32Eq,
      .ifElse .empty [
        .localGet 3, .localGet 4, .localGet 7, .call FuncId.r2_def_eq_leaf, .localSet 15,
        .localGet 15, .i32Const 0, .i32GeS, .ifElse .empty [.localGet 15, .ret] [], .localGet 7, .i32Const 1, .i32Eq,
        .ifElse .empty [.localGet 3, .call FuncId.r2_expr_a, .localGet 4, .call FuncId.r2_expr_a, .i32Eq, .ifElse .empty [.i32Const 1, .ret] []] [],
        .localGet 7, .i32Const 3, .i32Eq,
        .ifElse .empty [
          .localGet 3, .call FuncId.r2_expr_a, .localGet 4, .call FuncId.r2_expr_a, .i32Eq,
          .localGet 3, .call FuncId.r2_expr_b, .localGet 3, .call FuncId.r2_expr_c, .localGet 4,
          .call FuncId.r2_expr_b, .localGet 4, .call FuncId.r2_expr_c, .call FuncId.r2_levels_equiv,
          .i32And, .ifElse .empty [.i32Const 1, .ret] []
        ] [],
        .localGet 7, .i32Const 4, .i32Eq,
        .ifElse .empty [.localGet 3, .localGet 4, .i32Const 0, .call FuncId.r2_is_def_eq_spine, .ifElse .empty [.i32Const 1, .ret] []] [],
        .localGet 7, .i32Const 5, .i32Eq, .localGet 7, .i32Const 6, .i32Eq, .i32Or,
        .ifElse .empty [
          .localGet 3, .localGet 4, .localGet 7, .call FuncId.r2_is_def_eq_binding,
          .ifElse .empty [.i32Const 1, .ret] [], .localGet 7, .i32Const 6, .i32Eq, .ifElse .empty [.i32Const 0, .ret] []
        ] [],
        .localGet 7, .i32Const 10, .i32Eq,
        .ifElse .empty [
          .localGet 3, .call FuncId.r2_expr_a, .localGet 4, .call FuncId.r2_expr_a, .i32Eq,
          .localGet 3, .call FuncId.r2_expr_b, .localGet 4, .call FuncId.r2_expr_b, .i32Eq, .i32And,
          .ifElse .empty [.localGet 3, .call FuncId.r2_expr_c, .localGet 4, .call FuncId.r2_expr_c, .call FuncId.is_def_eq, .ifElse .empty [.i32Const 1, .ret] []] []
        ] []
      ] [],
      .localGet 2, .i32Eqz,
      .ifElse .empty [
        .localGet 3, .localGet 4, .call FuncId.r2_try_struct_eta, .ifElse .empty [.i32Const 1, .ret] [],
        .localGet 4, .localGet 3, .call FuncId.r2_try_struct_eta, .ifElse .empty [.i32Const 1, .ret] [],
        .localGet 3, .localGet 4, .call FuncId.r2_try_def_eq_unit, .ifElse .empty [.i32Const 1, .ret] []
      ] [],
      .i32Const 0
    ] }

set_option maxRecDepth 32768 in
theorem decode_verify_def_eq_core :
    Decode.decodeBody GeneratedVerify.spec_202.rawBytes = some body_verify_def_eq_core := rfl

-- =============================================================================
-- 2. Shared `GeneratedVerify.verifyKernelEnv` Lookups & Leaf Call Rules
-- =============================================================================

set_option maxRecDepth 8192 in theorem v_h7 : GeneratedVerify.verifyKernelEnv FuncId.stat_inc = some spec_7 := rfl
set_option maxRecDepth 8192 in theorem v_h12 : GeneratedVerify.verifyKernelEnv FuncId.cache_epoch_for = some spec_12 := rfl
set_option maxRecDepth 8192 in theorem v_h13 : GeneratedVerify.verifyKernelEnv FuncId.cache_epoch_valid = some spec_13 := rfl
set_option maxRecDepth 8192 in theorem v_h116 : GeneratedVerify.verifyKernelEnv FuncId.r2_is_redex_root = some spec_116 := rfl
set_option maxRecDepth 8192 in theorem v_h117 : GeneratedVerify.verifyKernelEnv FuncId.r2_ctx_get = some spec_117 := rfl
set_option maxRecDepth 8192 in theorem v_h122 : GeneratedVerify.verifyKernelEnv FuncId.r2_ctx_for2 = some spec_122 := rfl
set_option maxRecDepth 8192 in theorem v_h123 : GeneratedVerify.verifyKernelEnv FuncId.r2_expr_tag = some spec_123 := rfl
set_option maxRecDepth 8192 in theorem v_h124 : GeneratedVerify.verifyKernelEnv FuncId.r2_expr_a = some spec_124 := rfl
set_option maxRecDepth 8192 in theorem v_h125 : GeneratedVerify.verifyKernelEnv FuncId.r2_expr_b = some spec_125 := rfl
set_option maxRecDepth 8192 in theorem v_h126 : GeneratedVerify.verifyKernelEnv FuncId.r2_expr_c = some spec_126 := rfl
set_option maxRecDepth 8192 in theorem v_h129 : GeneratedVerify.verifyKernelEnv FuncId.r2_expr_flags = some spec_129 := rfl
set_option maxRecDepth 8192 in theorem v_h140 : GeneratedVerify.verifyKernelEnv FuncId.r2_decl_value = some spec_140 := rfl
set_option maxRecDepth 8192 in theorem v_h141 : GeneratedVerify.verifyKernelEnv FuncId.r2_decl_hints = some spec_141 := rfl
set_option maxRecDepth 8192 in theorem v_h178 : GeneratedVerify.verifyKernelEnv FuncId.r2_levels_equiv = some spec_178 := rfl
set_option maxRecDepth 8192 in theorem v_h184 : GeneratedVerify.verifyKernelEnv FuncId.whnf_core = some spec_184 := rfl
set_option maxRecDepth 8192 in theorem v_h193 : GeneratedVerify.verifyKernelEnv FuncId.r2_def_eq_leaf = some spec_193 := rfl
set_option maxRecDepth 8192 in theorem v_h202 : GeneratedVerify.verifyKernelEnv FuncId.r2_is_def_eq_core = some GeneratedVerify.spec_202 := rfl
set_option maxRecDepth 8192 in theorem v_h203 : GeneratedVerify.verifyKernelEnv FuncId.is_def_eq = some spec_203 := rfl
set_option maxRecDepth 8192 in theorem v_h204 : GeneratedVerify.verifyKernelEnv FuncId.is_def_eq_types = some spec_204 := rfl
set_option maxRecDepth 8192 in theorem v_h205 : GeneratedVerify.verifyKernelEnv FuncId.r2_is_def_eq_cached = some GeneratedVerify.spec_205 := rfl

private theorem v_ro_116 : (Decode.decodeBody spec_116.rawBytes).map (fun b => instrsReadOnly defEqReadOnlySet b.instrs) = some true := rfl
private theorem v_ro_117 : (Decode.decodeBody spec_117.rawBytes).map (fun b => instrsReadOnly defEqReadOnlySet b.instrs) = some true := rfl
private theorem v_ro_122 : (Decode.decodeBody spec_122.rawBytes).map (fun b => instrsReadOnly defEqReadOnlySet b.instrs) = some true := rfl
private theorem v_ro_123 : (Decode.decodeBody spec_123.rawBytes).map (fun b => instrsReadOnly defEqReadOnlySet b.instrs) = some true := rfl
private theorem v_ro_124 : (Decode.decodeBody spec_124.rawBytes).map (fun b => instrsReadOnly defEqReadOnlySet b.instrs) = some true := rfl
private theorem v_ro_129 : (Decode.decodeBody spec_129.rawBytes).map (fun b => instrsReadOnly defEqReadOnlySet b.instrs) = some true := rfl

theorem verify_defEqReadOnlySet_closed :
    ∀ fidx, defEqReadOnlySet fidx = true → ∀ spec body, GeneratedVerify.verifyKernelEnv fidx = some spec →
      Decode.decodeBody spec.rawBytes = some body → instrsReadOnly defEqReadOnlySet body.instrs = true := by
  intro fidx hf spec body henv hdec
  unfold defEqReadOnlySet at hf; simp only [Bool.or_eq_true, beq_iff_eq] at hf
  rcases hf with ((((rfl | rfl) | rfl) | rfl) | rfl) | rfl
  · rw [v_h116] at henv; cases henv; have h := v_ro_116; rw [hdec] at h; exact Option.some.inj h
  · rw [v_h117] at henv; cases henv; have h := v_ro_117; rw [hdec] at h; exact Option.some.inj h
  · rw [v_h122] at henv; cases henv; have h := v_ro_122; rw [hdec] at h; exact Option.some.inj h
  · rw [v_h123] at henv; cases henv; have h := v_ro_123; rw [hdec] at h; exact Option.some.inj h
  · rw [v_h124] at henv; cases henv; have h := v_ro_124; rw [hdec] at h; exact Option.some.inj h
  · rw [v_h129] at henv; cases henv; have h := v_ro_129; rw [hdec] at h; exact Option.some.inj h

theorem verify_pwpn_call_readOnly1 {n fidx : Nat} {spec : FuncSpec} {is : List Instr}
    {locals g : Nat → UInt32} {m : ByteMem} {stk args callerStk : List UInt32} {Q : CtrlPred}
    (hro : defEqReadOnlySet fidx = true) (henv : GeneratedVerify.verifyKernelEnv fidx = some spec)
    (hres : spec.numResults = 1) (hpop : popArgs spec.numParams stk = some (args, callerStk))
    (hk : ∀ r : UInt32, PWPn GeneratedVerify.verifyKernelEnv n is ⟨locals, g, m, r :: callerStk⟩ Q) :
    PWPn GeneratedVerify.verifyKernelEnv n (.call fidx :: is) ⟨locals, g, m, stk⟩ Q := by
  refine pwpn_call_step_any_le (Qcallee := fun _ resSt => resSt.mem = m ∧ resSt.globals = g) henv hpop (fun body hdec => ?_) ?_
  · intro f _ cb resSt hev
    exact (readOnly_preserves_mem_globals GeneratedVerify.verifyKernelEnv defEqReadOnlySet verify_defEqReadOnlySet_closed f).2
      body.instrs _ cb resSt (verify_defEqReadOnlySet_closed fidx hro spec body henv hdec) hev
  · intro _ resSt _ ⟨hm, hg⟩ rv hrv
    rw [hres] at hrv
    cases hstk : resSt.stack with | nil => rw [hstk] at hrv; cases hrv | cons r _ =>
      rw [hstk] at hrv; simp only [takeResults, Option.some.injEq] at hrv; subst hrv; rw [hm, hg]; exact hk r

private theorem v_spec7_eq : spec_7 = { numParams := 1, numResults := 0, rawBytes := rawBody_stat_inc } := rfl
private theorem v_spec12_eq : spec_12 = { numParams := 2, numResults := 1, rawBytes := rawBody_cache_epoch_for } := rfl
private theorem v_spec13_eq : spec_13 = { numParams := 1, numResults := 1, rawBytes := rawBody_cache_epoch_valid } := rfl
private theorem v_spec123_eq : spec_123 = { numParams := 1, numResults := 1, rawBytes := rawBody_r2_expr_tag } := rfl
private theorem v_spec124_eq : spec_124 = { numParams := 1, numResults := 1, rawBytes := rawBody_r2_expr_a } := rfl
private theorem v_spec125_eq : spec_125 = { numParams := 1, numResults := 1, rawBytes := rawBody_r2_expr_b } := rfl
private theorem v_spec126_eq : spec_126 = { numParams := 1, numResults := 1, rawBytes := rawBody_r2_expr_c } := rfl

theorem v_call_stat_inc_kf {env : VEnv} {n : Nat} {m : ByteMem} {g : Nat → UInt32} {lctx : VLctx}
    (A : ArenaValid m g env lctx) {off : UInt32} (hoff : 24 ≤ off.toNat ∧ off.toNat + 4 ≤ 0x2C) {is : List Instr} {locals : Nat → UInt32} {stk : List UInt32} {Q : CtrlPred}
    (hk : ∀ m' (A' : ArenaValid m' g env lctx), KnotFrame A A' → A'.exprValid = A.exprValid → A'.denoteExpr = A.denoteExpr →
      m'.sizeBytes = m.sizeBytes → (∀ x : UInt32, 0x2C ≤ x.toNat → m'.read8 x = m.read8 x) →
      PWPn GeneratedVerify.verifyKernelEnv n is ⟨locals, g, m', stk⟩ Q) :
    PWPn GeneratedVerify.verifyKernelEnv n (.call FuncId.stat_inc :: is) ⟨locals, g, m, off :: stk⟩ Q := by
  have h : GeneratedVerify.verifyKernelEnv FuncId.stat_inc = some { numParams := 1, numResults := 0, rawBytes := rawBody_stat_inc } := by rw [v_h7, v_spec7_eq]
  have hbd : off.toNat + 4 ≤ m.sizeBytes := Nat.le_trans hoff.2 (Nat.le_trans (by decide) A.mem_size)
  refine pwpn_call_pwp h decode_stat_inc rfl ((Proofs.WhnfDefEqSound.stat_inc_triple GeneratedVerify.verifyKernelEnv off g m hbd (Nat.le_trans hoff.2 (by decide)) _ rfl).toPWP) ?_
  rintro st1 ⟨hstk, hg, hsz, hdisj⟩ r hr; rw [hstk] at hr; simp only [takeResults, Option.some.injEq] at hr; subst hr; rw [hg]
  have hge : ∀ x : UInt32, 0x2C ≤ x.toNat → st1.mem.read8 x = m.read8 x := fun x hx => hdisj x (Or.inr (by omega))
  let A' := Proofs.WhnfDefEqSound.ArenaValid.of_whnf_scratch_mod A hsz (fun x hx => hdisj x (by unfold Proofs.WhnfDefEqSound.WhnfScratchRegion at hx; omega)) (fun _ _ _ _ _ => rfl)
  have hF : KnotFrame A A' := by
    refine ⟨ArenaMono.refl A, hsz, rfl, rfl, rfl, rfl, rfl, fun x hx _ => (hge x (by omega)).symm,
      fun x hx _ => (hge x (by omega)).symm, fun x hx _ => (hge x (by omega)).symm, fun hAux e he nm ls hde => ?_⟩
    have hlt := A.expr_valid_lt e he; have hea := exprAddr_toNat e hlt
    have hr32 : ∀ c : UInt32, 0x2C ≤ c.toNat → c.toNat + 4 ≤ 2 ^ 32 → st1.mem.read32 c = m.read32 c := fun c hc hnw =>
      ByteMem.read32_eq_of_read8_eq (hge c hc)
        (hge (c + 1) (by rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl]; omega))
        (hge (c + 2) (by rw [UInt32.toNat_add, show (2 : UInt32).toNat = 2 from rfl]; omega))
        (hge (c + 3) (by rw [UInt32.toNat_add, show (3 : UInt32).toNat = 3 from rfl]; omega))
    have h8 : (exprAddr e + 8).toNat = (exprAddr e).toNat + 8 := by rw [UInt32.toNat_add, show (8 : UInt32).toNat = 8 from rfl]; unfold exprMaxEntries at hlt; omega
    have h12 : (exprAddr e + 12).toNat = (exprAddr e).toNat + 12 := by rw [UInt32.toNat_add, show (12 : UInt32).toNat = 12 from rfl]; unfold exprMaxEntries at hlt; omega
    rw [hr32 (exprAddr e + 8) (by omega) (by unfold exprMaxEntries at hlt; omega), hr32 (exprAddr e + 12) (by omega) (by unfold exprMaxEntries at hlt; omega)]
    exact hAux e he nm ls hde
  exact hk st1.mem A' hF rfl rfl hsz hge

theorem v_call_cache_epoch_valid {n : Nat} {ep : UInt32} {is : List Instr} {locals g : Nat → UInt32} {m : ByteMem} {stk : List UInt32} {Q : CtrlPred}
    (hk : PWPn GeneratedVerify.verifyKernelEnv n is ⟨locals, g, m, boolToU32 (cacheEpochValid g ep) :: stk⟩ Q) :
    PWPn GeneratedVerify.verifyKernelEnv n (.call FuncId.cache_epoch_valid :: is) ⟨locals, g, m, ep :: stk⟩ Q := by
  have h : GeneratedVerify.verifyKernelEnv FuncId.cache_epoch_valid = some { numParams := 1, numResults := 1, rawBytes := rawBody_cache_epoch_valid } := by rw [v_h13, v_spec13_eq]
  refine pwpn_call_pwp h decode_cache_epoch_valid rfl ((cache_epoch_valid_triple GeneratedVerify.verifyKernelEnv ep g m _ rfl).toPWP) ?_
  rintro st1 ⟨h1, h2, h3⟩ r hr; rw [h1] at hr; rw [h2, h3]; simp only [takeResults, Option.some.injEq] at hr; subst hr; exact hk

theorem v_call_cache_epoch_for {n : Nat} {a b : UInt32} {is : List Instr} {locals g : Nat → UInt32} {m : ByteMem} {stk : List UInt32} {Q : CtrlPred}
    (hk : PWPn GeneratedVerify.verifyKernelEnv n is ⟨locals, g, m, cacheEpochFor g a b :: stk⟩ Q) :
    PWPn GeneratedVerify.verifyKernelEnv n (.call FuncId.cache_epoch_for :: is) ⟨locals, g, m, b :: a :: stk⟩ Q := by
  have h : GeneratedVerify.verifyKernelEnv FuncId.cache_epoch_for = some { numParams := 2, numResults := 1, rawBytes := rawBody_cache_epoch_for } := by rw [v_h12, v_spec12_eq]
  refine pwpn_call_pwp h decode_cache_epoch_for rfl ((cache_epoch_for_triple GeneratedVerify.verifyKernelEnv a b g m _ rfl).toPWP) ?_
  rintro st1 ⟨h1, h2, h3⟩ r hr; rw [h1] at hr; rw [h2, h3]; simp only [takeResults, Option.some.injEq] at hr; subst hr; exact hk

theorem v_call_expr_tag {n : Nat} {m : ByteMem} {g : Nat → UInt32} {env lctx} (A : ArenaValid m g env lctx)
    {e : UInt32} (heV : A.exprValid e) {locs rest is Q}
    (hk : PWPn GeneratedVerify.verifyKernelEnv n is ⟨locs, g, m, (A.denoteExpr e).tag :: rest⟩ Q) :
    PWPn GeneratedVerify.verifyKernelEnv n (.call FuncId.r2_expr_tag :: is) ⟨locs, g, m, e :: rest⟩ Q := by
  have h : GeneratedVerify.verifyKernelEnv FuncId.r2_expr_tag = some { numParams := 1, numResults := 1, rawBytes := rawBody_r2_expr_tag } := by rw [v_h123, v_spec123_eq]
  refine pwpn_call_pwp h DeclAlloc.decode_r2_expr_tag rfl ((r2_expr_tag_triple GeneratedVerify.verifyKernelEnv A heV _ rfl).toPWP) ?_
  rintro st1 ⟨h1, h2, h3⟩ r hr; rw [h1] at hr; rw [h2, h3]; simp only [takeResults, Option.some.injEq] at hr; subst hr; exact hk

private theorem v_call_expr_f {n fidx raw baseC off}
    (henv : GeneratedVerify.verifyKernelEnv fidx = some { numParams := 1, numResults := 1, rawBytes := raw })
    (hdec : Decode.decodeBody raw = some ⟨0, [.i32Const baseC, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]⟩)
    (hoff : (0x06800000 : UInt32) + off = baseC) (hle : off.toNat ≤ 28)
    {m g env lctx} (A : ArenaValid m g env lctx) {e} (heV : A.exprValid e) {locs rest is Q}
    (hk : PWPn GeneratedVerify.verifyKernelEnv n is ⟨locs, g, m, m.read32 (exprAddr e + off) :: rest⟩ Q) :
    PWPn GeneratedVerify.verifyKernelEnv n (.call fidx :: is) ⟨locs, g, m, e :: rest⟩ Q := by
  refine pwpn_call_pwp henv hdec rfl ((r2_expr_field_triple GeneratedVerify.verifyKernelEnv A hoff hle heV _ rfl).toPWP) ?_
  rintro st1 ⟨h1, h2, h3⟩ r hr; rw [h1] at hr; rw [h2, h3]; simp only [takeResults, Option.some.injEq] at hr; subst hr; exact hk

private theorem v_dec_124 : Decode.decodeBody rawBody_r2_expr_a = some ⟨0, [.i32Const 0x06800004, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]⟩ := rfl
private theorem v_dec_125 : Decode.decodeBody rawBody_r2_expr_b = some ⟨0, [.i32Const 0x06800008, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]⟩ := rfl
private theorem v_dec_126 : Decode.decodeBody rawBody_r2_expr_c = some ⟨0, [.i32Const 0x0680000C, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]⟩ := rfl
private theorem v_dec_140 : Decode.decodeBody spec_140.rawBytes = some ⟨0, [.i32Const 0x32800014, .localGet 0, .i32Const 6, .i32Shl, .i32Add, .i32Load 2 0]⟩ := rfl
private theorem v_dec_141 : Decode.decodeBody spec_141.rawBytes = some ⟨0, [.i32Const 0x32800018, .localGet 0, .i32Const 6, .i32Shl, .i32Add, .i32Load 2 0]⟩ := rfl

theorem v_call_expr_a {n m g env lctx} (A : ArenaValid m g env lctx) {e} (heV : A.exprValid e) {locs rest is Q}
    (hk : PWPn GeneratedVerify.verifyKernelEnv n is ⟨locs, g, m, m.read32 (exprAddr e + 4) :: rest⟩ Q) :
    PWPn GeneratedVerify.verifyKernelEnv n (.call FuncId.r2_expr_a :: is) ⟨locs, g, m, e :: rest⟩ Q :=
  v_call_expr_f (by rw [v_h124, v_spec124_eq]) v_dec_124 rfl (by decide) A heV hk

theorem v_call_expr_b {n m g env lctx} (A : ArenaValid m g env lctx) {e} (heV : A.exprValid e) {locs rest is Q}
    (hk : PWPn GeneratedVerify.verifyKernelEnv n is ⟨locs, g, m, m.read32 (exprAddr e + 8) :: rest⟩ Q) :
    PWPn GeneratedVerify.verifyKernelEnv n (.call FuncId.r2_expr_b :: is) ⟨locs, g, m, e :: rest⟩ Q :=
  v_call_expr_f (by rw [v_h125, v_spec125_eq]) v_dec_125 rfl (by decide) A heV hk

theorem v_call_expr_c {n m g env lctx} (A : ArenaValid m g env lctx) {e} (heV : A.exprValid e) {locs rest is Q}
    (hk : PWPn GeneratedVerify.verifyKernelEnv n is ⟨locs, g, m, m.read32 (exprAddr e + 12) :: rest⟩ Q) :
    PWPn GeneratedVerify.verifyKernelEnv n (.call FuncId.r2_expr_c :: is) ⟨locs, g, m, e :: rest⟩ Q :=
  v_call_expr_f (by rw [v_h126, v_spec126_eq]) v_dec_126 rfl (by decide) A heV hk

theorem v_call_decl_val {n m g env lctx} (A : ArenaValid m g env lctx) {did} (hdLt : did.toNat < declMaxEntries) {locs rest is Q}
    (hk : PWPn GeneratedVerify.verifyKernelEnv n is ⟨locs, g, m, m.read32 (declAddr did + 20) :: rest⟩ Q) :
    PWPn GeneratedVerify.verifyKernelEnv n (.call FuncId.r2_decl_value :: is) ⟨locs, g, m, did :: rest⟩ Q := by
  refine pwpn_call_pwp v_h140 v_dec_140 rfl ((r2_decl_field_triple GeneratedVerify.verifyKernelEnv A (off := 20) rfl (by decide) hdLt _ rfl).toPWP) ?_
  rintro st1 ⟨h1, h2, h3⟩ r hr; rw [h1] at hr; rw [h2, h3]; dsimp only [spec_140, takeResults] at hr; cases hr; exact hk

theorem v_call_decl_hints {n m g env lctx} (A : ArenaValid m g env lctx) {did} (hdLt : did.toNat < declMaxEntries) {locs rest is Q}
    (hk : PWPn GeneratedVerify.verifyKernelEnv n is ⟨locs, g, m, m.read32 (declAddr did + 24) :: rest⟩ Q) :
    PWPn GeneratedVerify.verifyKernelEnv n (.call FuncId.r2_decl_hints :: is) ⟨locs, g, m, did :: rest⟩ Q := by
  refine pwpn_call_pwp v_h141 v_dec_141 rfl ((r2_decl_field_triple GeneratedVerify.verifyKernelEnv A (off := 24) rfl (by decide) hdLt _ rfl).toPWP) ?_
  rintro st1 ⟨h1, h2, h3⟩ r hr; rw [h1] at hr; rw [h2, h3]; dsimp only [spec_141, takeResults] at hr; cases hr; exact hk

end Proofs.VerifyProfile
