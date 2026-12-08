import Proofs.VerticalCore
import Proofs.ByteSteps

namespace Proofs.VerticalF2

open Wasm Kernel Spec Generated.Vertical Proofs.VerticalCore Proofs.ByteSteps

private def fnId_r2_nat_eq : Nat := 96
private def fnId_r2_str_eq : Nat := 153
private def fnId_r2_level_is_equiv : Nat := 177
private def fnId_env_rehash : Nat := 222

-- =============================================================================

def bumpCacheEpochInstrs : List Instr :=
  [.globalGet 11, .i32Const 1, .i32Add, .globalSet 11,
   .globalGet 12, .i32Const 1, .i32Add, .globalSet 12]

theorem decode_bump_cache_epoch :
    Decode.decodeBody rawBody_bump_cache_epoch = some ⟨0, bumpCacheEpochInstrs⟩ := rfl

def addAxiomInstrs : List Instr :=
  [.i32Const 1, .localGet 0, .localGet 1, .localGet 2, .localGet 3,
   .i32Const 0, .i32Const 0, .i32Const 0, .call FuncId.chk_add_decl]

theorem decode_add_axiom :
    Decode.decodeBody rawBody_add_axiom = some ⟨0, addAxiomInstrs⟩ := rfl

def addDefInstrs : List Instr :=
  [.i32Const 2, .localGet 0, .localGet 1, .localGet 2, .localGet 3,
   .localGet 4, .localGet 5, .i32Const 0, .call FuncId.chk_add_decl]

theorem decode_add_def :
    Decode.decodeBody rawBody_add_def = some ⟨0, addDefInstrs⟩ := rfl

def addThmInstrs : List Instr :=
  [.i32Const 3, .localGet 0, .localGet 1, .localGet 2, .localGet 3,
   .localGet 4, .i32Const 0, .i32Const 1, .call FuncId.chk_add_decl]

theorem decode_add_thm :
    Decode.decodeBody rawBody_add_thm = some ⟨0, addThmInstrs⟩ := rfl

def whnfInstrs : List Instr :=
  [.localGet 0, .i32Const 1, .call FuncId.whnf_eval]

theorem decode_whnf :
    Decode.decodeBody rawBody_whnf = some ⟨0, whnfInstrs⟩ := rfl

def ensureSortInstrs : List Instr :=
  [.localGet 0, .i32Eqz,
   .ifElse .empty [.i32Const 5, .localGet 0, .i32Const 0, .call FuncId.set_error, .i32Const 4294967295, .ret] [],
   .localGet 0, .call FuncId.whnf, .localSet 1,
   .localGet 1, .i32Eqz,
   .ifElse .empty [.i32Const 5, .localGet 0, .i32Const 0, .call FuncId.set_error, .i32Const 4294967295, .ret] [],
   .localGet 1, .call FuncId.chk_expr_tag, .i32Const 2, .i32Eq,
   .ifElse .empty [.localGet 1, .call FuncId.chk_expr_a, .ret] [],
   .i32Const 5, .localGet 0, .localGet 1, .call FuncId.set_error, .i32Const 4294967295]

theorem decode_ensure_sort :
    Decode.decodeBody rawBody_ensure_sort = some ⟨1, ensureSortInstrs⟩ := rfl

def chkInferSortInstrs : List Instr :=
  [.localGet 0, .call FuncId.infer_type, .localSet 1,
   .localGet 1, .i32Eqz, .ifElse .empty [.i32Const 4294967295, .ret] [],
   .localGet 1, .call FuncId.ensure_sort]

theorem decode_chk_infer_sort :
    Decode.decodeBody rawBody_chk_infer_sort = some ⟨1, chkInferSortInstrs⟩ := rfl

def chkRequireDefEqTypesInstrs : List Instr :=
  [.localGet 0, .localGet 1, .i32Ne,
   .ifElse .empty
     [.localGet 0, .localGet 1, .call FuncId.is_def_eq_types, .i32Eqz,
      .ifElse .empty [.i32Const 3, .localGet 0, .localGet 1, .call FuncId.set_error, .i32Const 0, .ret] []]
     [],
   .i32Const 1]

theorem decode_chk_require_def_eq_types :
    Decode.decodeBody rawBody_chk_require_def_eq_types = some ⟨0, chkRequireDefEqTypesInstrs⟩ := rfl

def chkCountLamForallLoop : List Instr :=
  [.localGet 0, .call FuncId.chk_expr_tag, .i32Const 5, .i32Ne,
   .localGet 1, .call FuncId.chk_expr_tag, .i32Const 6, .i32Ne, .i32Or, .brIf 1,
   .localGet 2, .i32Const 1, .i32Add, .localSet 2,
   .localGet 0, .call FuncId.chk_expr_c, .localSet 0,
   .localGet 1, .call FuncId.chk_expr_c, .localSet 1,
   .br 0]

def chkCountLamForallInstrs : List Instr :=
  [.block .empty [.loop .empty chkCountLamForallLoop], .localGet 2]

theorem decode_chk_count_lam_forall :
    Decode.decodeBody rawBody_chk_count_lam_forall = some ⟨1, chkCountLamForallInstrs⟩ := rfl

def chkInstIfLooseInstrs : List Instr :=
  [.localGet 2, .i32Const 0, .i32Ne,
   .localGet 0, .call FuncId.chk_expr_loose_bvar, .i32Const 0, .i32Ne, .i32And,
   .ifElse .empty [.localGet 0, .localGet 1, .localGet 2, .i32Const 0, .call FuncId.r2_inst_rev_closed, .ret] [],
   .localGet 0]

theorem decode_chk_inst_if_loose :
    Decode.decodeBody rawBody_chk_inst_if_loose = some ⟨0, chkInstIfLooseInstrs⟩ := rfl

def chkLctxCleanupInstrs : List Instr :=
  [.localGet 0, .globalSet 6, .localGet 1, .call FuncId.r2_lctx_restore, .localGet 2, .globalSet 10]

theorem decode_chk_lctx_cleanup :
    Decode.decodeBody rawBody_chk_lctx_cleanup = some ⟨0, chkLctxCleanupInstrs⟩ := rfl

def r2LctxSaveInstrs : List Instr := [.call FuncId.r2_ctx_get]

theorem decode_r2_lctx_save :
    Decode.decodeBody rawBody_r2_lctx_save = some ⟨0, r2LctxSaveInstrs⟩ := rfl

def r2LctxRestoreInstrs : List Instr :=
  [.i32Const 44, .localGet 0, .i32Store 2 0,
   .i32Const 48, .globalGet 6, .i32Store 2 0,
   .i32Const 52, .globalGet 11, .i32Store 2 0]

theorem decode_r2_lctx_restore :
    Decode.decodeBody rawBody_r2_lctx_restore = some ⟨0, r2LctxRestoreInstrs⟩ := rfl

def r2DefEqLeafInstrs : List Instr :=
  [.localGet 2, .i32Const 2, .i32Eq,
   .ifElse .empty [.localGet 0, .call FuncId.r2_expr_a, .localGet 1, .call FuncId.r2_expr_a, .call fnId_r2_level_is_equiv, .ret] [],
   .localGet 2, .i32Const 8, .i32Eq,
   .ifElse .empty [.localGet 0, .localGet 1, .call fnId_r2_nat_eq, .ret] [],
   .localGet 2, .i32Const 9, .i32Eq,
   .ifElse .empty [.localGet 0, .call FuncId.r2_expr_a, .localGet 1, .call FuncId.r2_expr_a, .call fnId_r2_str_eq, .ret] [],
   .localGet 2, .i32Eqz,
   .ifElse .empty [.localGet 0, .call FuncId.r2_expr_a, .localGet 1, .call FuncId.r2_expr_a, .i32Eq, .ret] [],
   .i32Const 4294967295]

theorem decode_r2_def_eq_leaf :
    Decode.decodeBody rawBody_r2_def_eq_leaf = some ⟨0, r2DefEqLeafInstrs⟩ := rfl

def chkAppCheckDomInstrs : List Instr :=
  [.localGet 3, .localGet 4, .i32GtU,
   .localGet 1, .call FuncId.chk_expr_loose_bvar, .i32Const 0, .i32GtU, .i32And,
   .ifElse .empty
     [.localGet 1, .localGet 2, .localGet 4, .i32Const 2, .i32Shl, .i32Add,
      .localGet 3, .localGet 4, .i32Sub, .i32Const 0, .localGet 0, .call FuncId.r2_inst_eq_closed,
      .ifElse .empty [.i32Const 1, .ret] [],
      .localGet 1, .localGet 2, .localGet 4, .i32Const 2, .i32Shl, .i32Add,
      .localGet 3, .localGet 4, .i32Sub, .i32Const 0, .call FuncId.r2_inst_rev_closed, .localSet 1]
     [],
   .localGet 0, .localGet 1, .call FuncId.chk_require_def_eq_types]

theorem decode_chk_app_check_dom :
    Decode.decodeBody rawBody_chk_app_check_dom = some ⟨0, chkAppCheckDomInstrs⟩ := rfl

def envInsertLoop : List Instr :=
  [.localGet 4, .localGet 2, .i32GtU, .brIf 1,
   .i32Const 880803840, .localGet 3, .i32Const 2, .i32Shl, .i32Add, .localSet 7,
   .localGet 7, .i32Load 2 0, .localSet 5,
   .localGet 5, .i32Eqz,
   .ifElse .empty [.localGet 7, .localGet 0, .i32Store 2 0, .i32Const 1, .ret] [],
   .localGet 5, .call FuncId.chk_decl_addr, .i32Const 4, .i32Add, .i32Load 2 0, .localSet 6,
   .localGet 6, .localGet 1, .i32Eq,
   .ifElse .empty [.i32Const 8, .localGet 1, .localGet 0, .call FuncId.set_error, .i32Const 0, .ret] [],
   .localGet 3, .i32Const 1, .i32Add, .localGet 2, .i32And, .localSet 3,
   .localGet 4, .i32Const 1, .i32Add, .localSet 4,
   .br 0]

def envInsertInstrs : List Instr :=
  [.globalGet 5, .i32Const 1, .i32LeU, .ifElse .empty [.i32Const 65535, .globalSet 40] [],
   .globalGet 40, .i32Const 1048575, .i32LtU,
   .globalGet 5, .globalGet 40, .i32Const 1, .i32ShrU, .i32GtU, .i32And,
   .ifElse .empty [.call fnId_env_rehash] [],
   .globalGet 40, .localSet 2,
   .localGet 0, .call FuncId.chk_decl_addr, .i32Const 4, .i32Add, .i32Load 2 0, .localSet 1,
   .localGet 1, .call FuncId.chk_name_hash, .localGet 2, .i32And, .localSet 3,
   .i32Const 0, .localSet 4,
   .block .empty [.loop .empty envInsertLoop],
   .i32Const 1, .localGet 1, .localGet 0, .call FuncId.set_error, .i32Const 0]

set_option maxRecDepth 8192 in
theorem decode_env_insert :
    Decode.decodeBody rawBody_env_insert = some ⟨7, envInsertInstrs⟩ := rfl

def chkAddDeclInstrs : List Instr :=
  [.localGet 1, .call FuncId.env_find,
   .ifElse .empty [.i32Const 8, .localGet 1, .i32Const 0, .call FuncId.set_error, .i32Const 0, .ret] [],
   .localGet 4, .call FuncId.chk_is_closed, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
   .localGet 0, .i32Const 1, .i32Ne,
   .ifElse .empty [.localGet 5, .call FuncId.chk_is_closed, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] []] [],
   .localGet 2, .localGet 3, .call FuncId.chk_lparams_unique, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
   .localGet 4, .localGet 2, .localGet 3, .call FuncId.chk_expr_lparams_ok, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
   .localGet 0, .i32Const 1, .i32Eq,
   .ifElse .empty
     [.localGet 4, .call FuncId.infer_type, .localSet 8,
      .localGet 8, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
      .localGet 8, .call FuncId.ensure_sort, .i32Const 0, .i32LtS, .ifElse .empty [.i32Const 0, .ret] []]
     [.localGet 5, .localGet 2, .localGet 3, .call FuncId.chk_expr_lparams_ok, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
      .localGet 5, .localGet 4, .localGet 7, .call FuncId.chk_verify_decl_pair, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] []],
   .call FuncId.chk_decl_alloc, .localSet 9,
   .localGet 9, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
   .localGet 9, .call FuncId.chk_decl_addr, .localSet 10,
   .localGet 10, .localGet 0, .i32Store 2 0,
   .localGet 10, .localGet 1, .i32Store 2 4,
   .localGet 10, .localGet 2, .i32Store 2 8,
   .localGet 10, .localGet 3, .i32Store 2 12,
   .localGet 10, .localGet 4, .i32Store 2 16,
   .localGet 10, .localGet 5, .i32Store 2 20,
   .localGet 10, .localGet 6, .i32Store 2 24,
   .localGet 9, .call FuncId.env_insert, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
   .i32Const 60, .i32Load 2 0,
   .ifElse .empty [.i32Const 60, .i32Const 0, .i32Store 2 0, .call FuncId.bump_cache_epoch] [],
   .i32Const 1]

set_option maxRecDepth 16384 in
theorem decode_chk_add_decl :
    Decode.decodeBody rawBody_chk_add_decl = some ⟨3, chkAddDeclInstrs⟩ := rfl


end Proofs.VerticalF2
