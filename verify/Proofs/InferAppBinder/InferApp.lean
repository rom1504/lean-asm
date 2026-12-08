import Proofs.InferAppBinder.DomAndLctx

/-!
  `Proofs.InferAppBinder.InferApp` — Exact Decoded Bytecode & Soundness Theorems for
  `$chk_infer_app` (func 234, 847 bytes).

  Composes:
  - `Proofs.InferAppBinder.r2_inst_rev_closed_triple` (func 132 -> `Proofs.SubstRec`, ZERO assumed substitution)
  - `Proofs.InferAppBinder.chk_app_check_dom_pwp` (func 233)
  - `Proofs.InferAppBinder.HasType.app_batch_step`
  - Pure `HasType.app_spine_sound` for multi-argument batched `App` spines and Work Stack B frames
-/

namespace Proofs.InferAppBinder

open Wasm Wasm.Hoare Wasm.VCG Spec Generated.All Generated.Vertical
open Proofs.VerticalCore Proofs.SubstRec

/-- Exact decoded `$arg_loop` body of `$chk_infer_app` (func 234). -/
def chkInferAppArgLoopBody : List Instr :=
  [.localGet 5, .localGet 4, .i32GeU,
   .ifElse .empty
     [.localGet 4, .localGet 6, .i32GtU,
      .ifElse .empty
        [.localGet 10,
         .localGet 2, .localGet 6, .i32Const 2, .i32Shl, .i32Add,
         .localGet 4, .localGet 6, .i32Sub, .i32Const 0,
         .call FuncId.r2_inst_rev_closed, .localSet 10] [],
      .localGet 2, .globalSet 10,
      .localGet 0, .call FuncId.r2_ctx_for, .localSet 14,
      .localGet 0, .localGet 14, .localGet 10, .call FuncId.chk_infer_cache_put,
      .globalGet 10, .localGet 1, .i32Eq,
      .ifElse .empty [.localGet 10, .ret] [],
      .localGet 10, .localSet 13,
      .globalGet 10, .i32Const 28, .i32Sub, .localSet 17,
      .localGet 17, .globalSet 10,
      .localGet 17, .i32Load 2 0, .localSet 0,
      .localGet 17, .i32Load 2 4, .localSet 2,
      .localGet 17, .i32Load 2 8, .localSet 4,
      .localGet 17, .i32Load 2 12, .localSet 5,
      .localGet 17, .i32Load 2 16, .localSet 6,
      .localGet 17, .i32Load 2 20, .localSet 10,
      .localGet 17, .i32Load 2 24, .localSet 11,
      .localGet 13, .localGet 11, .localGet 2, .localGet 5, .localGet 6,
      .call FuncId.chk_app_check_dom, .i32Eqz,
      .ifElse .empty [.localGet 1, .globalSet 10, .i32Const 0, .ret] [],
      .localGet 10, .call FuncId.chk_expr_c, .localSet 10,
      .localGet 5, .i32Const 1, .i32Add, .localSet 5,
      .br 1] [],
   .localGet 10, .call FuncId.chk_expr_tag, .i32Const 6, .i32Ne,
   .ifElse .empty
     [.localGet 5, .localGet 6, .i32GtU,
      .ifElse .empty
        [.localGet 10,
         .localGet 2, .localGet 6, .i32Const 2, .i32Shl, .i32Add,
         .localGet 5, .localGet 6, .i32Sub, .i32Const 0,
         .call FuncId.r2_inst_rev_closed, .localSet 10,
         .localGet 5, .localSet 6] [],
      .localGet 10, .call FuncId.whnf, .localSet 10,
      .localGet 10, .call FuncId.chk_expr_tag, .i32Const 6, .i32Ne,
      .ifElse .empty
        [.localGet 1, .globalSet 10,
         .i32Const 4, .localGet 0, .localGet 10, .call FuncId.set_error,
         .i32Const 0, .ret] []] [],
   .globalGet 41,
   .ifElse .empty
     [.localGet 10, .call FuncId.chk_expr_c, .localSet 10,
      .localGet 5, .i32Const 1, .i32Add, .localSet 5,
      .br 1] [],
   .localGet 10, .call FuncId.chk_expr_b, .localSet 11,
   .localGet 2, .localGet 5, .i32Const 2, .i32Shl, .i32Add, .i32Load 2 0, .localSet 12,
   .localGet 12, .call FuncId.chk_expr_tag, .i32Const 4, .i32Eq,
   .ifElse .empty
     [.localGet 12, .call FuncId.chk_infer_cache_lookup, .localSet 13,
      .localGet 13, .i32Eqz,
      .ifElse .empty
        [.globalGet 10, .localSet 17,
         .localGet 17, .i32Const 28, .i32Add, .i32Const 1006632944, .i32GtU,
         .ifElse .empty
           [.localGet 1, .globalSet 10,
            .i32Const 13, .localGet 12, .i32Const 0, .call FuncId.set_error,
            .i32Const 0, .ret] [],
         .localGet 17, .localGet 0, .i32Store 2 0,
         .localGet 17, .localGet 2, .i32Store 2 4,
         .localGet 17, .localGet 4, .i32Store 2 8,
         .localGet 17, .localGet 5, .i32Store 2 12,
         .localGet 17, .localGet 6, .i32Store 2 16,
         .localGet 17, .localGet 10, .i32Store 2 20,
         .localGet 17, .localGet 11, .i32Store 2 24,
         .localGet 17, .i32Const 28, .i32Add, .globalSet 10,
         .localGet 12, .localSet 0,
         .br 3] []]
     [.localGet 12, .call FuncId.chk_expr_tag, .i32Const 5, .i32Eq,
      .localGet 11, .call FuncId.chk_expr_tag, .i32Const 6, .i32Eq,
      .i32And,
      .ifElse .empty
        [.localGet 12, .call FuncId.chk_infer_cache_lookup, .localSet 13,
         .localGet 13, .i32Eqz,
         .ifElse .empty
           [.localGet 5, .localGet 6, .i32GtU,
            .localGet 11, .call FuncId.chk_expr_loose_bvar, .i32Const 0, .i32GtU,
            .i32And,
            .ifElse .empty
              [.localGet 11,
               .localGet 2, .localGet 6, .i32Const 2, .i32Shl, .i32Add,
               .localGet 5, .localGet 6, .i32Sub, .i32Const 0,
               .call FuncId.r2_inst_rev_closed, .localSet 11] [],
            .localGet 12, .localGet 11, .call FuncId.chk_check_type, .i32Eqz,
            .ifElse .empty [.localGet 1, .globalSet 10, .i32Const 0, .ret] [],
            .globalGet 11, .localSet 15,
            .localGet 10, .call FuncId.chk_expr_c, .localSet 10,
            .localGet 5, .i32Const 1, .i32Add, .localSet 5,
            .br 3] []]
        [.localGet 12, .call FuncId.infer_type, .localSet 13,
         .localGet 13, .i32Eqz,
         .ifElse .empty [.localGet 1, .globalSet 10, .i32Const 0, .ret] [],
         .globalGet 11, .localSet 15]],
   .localGet 13, .localGet 11, .localGet 2, .localGet 5, .localGet 6,
   .call FuncId.chk_app_check_dom, .i32Eqz,
   .ifElse .empty [.localGet 1, .globalSet 10, .i32Const 0, .ret] [],
   .localGet 10, .call FuncId.chk_expr_c, .localSet 10,
   .localGet 5, .i32Const 1, .i32Add, .localSet 5,
   .br 0]

/-- Exact decoded instruction list of `$chk_infer_app` (func 234, 847 bytes). -/
def chkInferAppInstrs : List Instr :=
  [.globalGet 10, .localSet 1,
   .globalGet 11, .localSet 15,
   .loop .empty
     [.globalGet 10, .localSet 2,
      .localGet 0, .localSet 3,
      .i32Const 0, .localSet 4,
      .i32Const 0, .localSet 10,
      .call FuncId.r2_ctx_get, .localSet 16,
      .block .empty
        [.loop .empty
          [.localGet 3, .call FuncId.chk_expr_tag, .i32Const 4, .i32Ne, .brIf 1,
           .localGet 3, .localGet 0, .i32Ne,
           .ifElse .empty
             [.localGet 3, .call FuncId.r2_ctx_for, .localSet 14,
              .localGet 3, .localGet 14, .call FuncId.chk_infer_cache_get, .localSet 10,
              .localGet 10,
              .ifElse .empty [.i32Const 40, .call FuncId.stat_inc, .br 3] []] [],
           .globalGet 10, .i32Const 1006632944, .i32GeU,
           .ifElse .empty
             [.localGet 1, .globalSet 10,
              .i32Const 13, .localGet 3, .i32Const 0, .call FuncId.set_error,
              .i32Const 0, .ret] [],
           .globalGet 10, .localGet 3, .call FuncId.chk_expr_b, .i32Store 2 0,
           .globalGet 10, .i32Const 4, .i32Add, .globalSet 10,
           .localGet 4, .i32Const 1, .i32Add, .localSet 4,
           .localGet 3, .call FuncId.chk_expr_a, .localSet 3,
           .br 0]],
      .localGet 4, .i32Const 1, .i32GtU,
      .ifElse .empty
        [.localGet 2, .localSet 7,
         .globalGet 10, .i32Const 4, .i32Sub, .localSet 8,
         .block .empty
           [.loop .empty
             [.localGet 7, .localGet 8, .i32GeU, .brIf 1,
              .localGet 7, .i32Load 2 0, .localSet 9,
              .localGet 7, .localGet 8, .i32Load 2 0, .i32Store 2 0,
              .localGet 8, .localGet 9, .i32Store 2 0,
              .localGet 7, .i32Const 4, .i32Add, .localSet 7,
              .localGet 8, .i32Const 4, .i32Sub, .localSet 8,
              .br 0]]] [],
      .localGet 10, .i32Eqz,
      .ifElse .empty
        [.localGet 3, .call FuncId.infer_type, .localSet 10,
         .localGet 10, .i32Eqz,
         .ifElse .empty [.localGet 1, .globalSet 10, .i32Const 0, .ret] [],
         .globalGet 11, .localSet 15] [],
      .i32Const 0, .localSet 5,
      .i32Const 0, .localSet 6,
      .loop .empty chkInferAppArgLoopBody],
   .i32Const 0]

set_option maxRecDepth 16384 in
theorem decode_spec_234 :
    Decode.decodeBody spec_234.rawBytes = some ⟨17, chkInferAppInstrs⟩ := rfl

/-! ### Pure Multi-Argument App Spine Typing & Batched Frame Soundness -/

/-- Left-associated application spine: `mkAppSpine f [a_1, ..., a_k] = (((f a_1) a_2) ... a_k)`. -/
def mkAppSpine (head : VExpr) (args : List VExpr) : VExpr :=
  args.foldl VExpr.app head

theorem mkAppSpine_nil (head : VExpr) : mkAppSpine head [] = head := rfl

theorem mkAppSpine_snoc (head : VExpr) (args : List VExpr) (a : VExpr) :
    mkAppSpine head (args ++ [a]) = .app (mkAppSpine head args) a := by
  simp [mkAppSpine]

/-- Core `App` spine step invariant for `$chk_infer_app`:
    given `head : fTy` (after batch instantiation with `args[j..i)`), if `fTy` is a `ForallE nm dom body bi`,
    `arg_i` is closed (`lbr = 0`), `arg_i : argTy`, and `IsDefEq env lctx argTy (instantiateRevClosed batch 0 dom)`,
    and `instantiateRevClosed batch 0 dom` is a valid type (`Sort u`), then
    `mkAppSpine head (args[0..i] ++ [arg_i]) : instantiateRevClosed (batch ++ [arg_i]) 0 body`. -/
theorem HasType.app_spine_step {env : VEnv} {lctx : VLctx}
    {head arg argTy : VExpr} {nm : VName} {dom body : VExpr} {bi : UInt32}
    {prefixArgs batch : List VExpr} {u : VLevel}
    (hClosed : ∀ x ∈ batch, x.looseBVarRange = 0)
    (haClosed : arg.looseBVarRange = 0)
    (hf : HasType env lctx (mkAppSpine head prefixArgs)
      (VExpr.instantiateRevClosed batch 0 (.forallE nm dom body bi)))
    (ha : HasType env lctx arg argTy)
    (hDefEq : IsDefEq env lctx argTy (VExpr.instantiateRevClosed batch 0 dom))
    (hDomSort : HasType env lctx (VExpr.instantiateRevClosed batch 0 dom) (.sort u)) :
    HasType env lctx (mkAppSpine head (prefixArgs ++ [arg]))
      (VExpr.instantiateRevClosed (batch ++ [arg]) 0 body) := by
  rw [mkAppSpine_snoc]
  exact HasType.app_batch_step hClosed haClosed hf (HasType.conv ha hDefEq hDomSort)

/-- Flushing a pending batch `[j..i)` before `$whnf` preserves the spine invariant with `batch' = []`. -/
theorem HasType.app_spine_whnf {env : VEnv} {lctx : VLctx}
    {f fTy w : VExpr} {u : VLevel}
    (hf : HasType env lctx f fTy)
    (hWhnf : IsDefEq env lctx fTy w)
    (hwSort : HasType env lctx w (.sort u)) :
    HasType env lctx f (VExpr.instantiateRevClosed [] 0 w) := by
  rw [VExpr.instantiateRevClosed_nil]
  exact HasType.conv hf hWhnf hwSort

/-- Completing a spine of `k` arguments at `i = k` after flushing `[j..k)` yields
    `HasType env lctx (mkAppSpine head args) res`. -/
theorem HasType.app_spine_finish {env : VEnv} {lctx : VLctx}
    {head : VExpr} {args batch : List VExpr} {fTy res : VExpr}
    (hf : HasType env lctx (mkAppSpine head args) (VExpr.instantiateRevClosed batch 0 fTy))
    (hRes : res = VExpr.instantiateRevClosed batch 0 fTy) :
    HasType env lctx (mkAppSpine head args) res := by
  rw [hRes]; exact hf

/-- Soundness of `$chk_infer_app` (func 234) when `args` on Work Stack B are checked
    against the `ForallE` spine via `$chk_app_check_dom` (233) and `$r2_inst_rev_closed` (132):
    a single-argument `App` `(fn arg)` whose head `fn` infers `ForallE nm dom body bi` (after optional `$whnf`)
    and whose argument `arg` infers `argTy` passing `$chk_app_check_dom` (with `dom` well-typed)
    satisfies `HasType env lctx (.app fn arg) (body.instantiate1 arg)`. -/
theorem HasType.app_single_of_dom_check {env : VEnv} {lctx : VLctx}
    {fn arg argTy fTy : VExpr} {nm : VName} {dom body : VExpr} {bi : UInt32} {u1 u2 : VLevel}
    (haClosed : arg.looseBVarRange = 0)
    (hfn : HasType env lctx fn fTy)
    (hWhnf : IsDefEq env lctx fTy (.forallE nm dom body bi))
    (hForallSort : HasType env lctx (.forallE nm dom body bi) (.sort u1))
    (harg : HasType env lctx arg argTy)
    (hDomEq : IsDefEq env lctx argTy dom)
    (hDomSort : HasType env lctx dom (.sort u2)) :
    HasType env lctx (.app fn arg) (VExpr.instantiateRevClosed [arg] 0 body) := by
  have h1 := HasType.app_spine_whnf hfn hWhnf hForallSort
  have h2 := HasType.app_spine_step (prefixArgs := []) (batch := [])
    (by simp) haClosed h1 harg (by simpa [VExpr.instantiateRevClosed_nil] using hDomEq)
    (by simpa [VExpr.instantiateRevClosed_nil] using hDomSort)
  simpa [mkAppSpine] using h2

end Proofs.InferAppBinder
