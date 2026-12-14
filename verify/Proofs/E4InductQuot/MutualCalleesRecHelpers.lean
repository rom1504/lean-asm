import Kernel
import Spec.TypeTheory
import Wasm.Hoare
import Wasm.VCG
import Generated.AllKernelBytes
import Proofs.E4InductQuot.MutualPhaseAB
import Proofs.E4InductQuot.MutualCalleesCore
import Proofs.E4InductQuot.MutualCalleesLctx
import Proofs.E4InductQuot.MutualCalleesHash
import Proofs.E4InductQuot.MutualCalleesExpr

namespace Proofs.E4InductQuot

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated.All Generated.Vertical

private theorem decode_ensure_sort :
    Decode.decodeBody spec_226.rawBytes = some ⟨1, [
      .localGet 0, .i32Eqz,
      .ifElse .empty [.i32Const 5, .localGet 0, .i32Const 0, .call FuncId.set_error, .i32Const 0xffffffff, .ret] [],
      .localGet 0, .call FuncId.whnf, .localSet 1,
      .localGet 1, .i32Eqz,
      .ifElse .empty [.i32Const 5, .localGet 0, .i32Const 0, .call FuncId.set_error, .i32Const 0xffffffff, .ret] [],
      .localGet 1, .call FuncId.chk_expr_tag, .i32Const 2, .i32Eq,
      .ifElse .empty [.localGet 1, .call FuncId.chk_expr_a, .ret] [],
      .i32Const 5, .localGet 0, .localGet 1, .call FuncId.set_error, .i32Const 0xffffffff]⟩ := rfl

/-- Real-bytecode `Call1Ok` for `$ensure_sort` (`spec_226`, 72 B). -/
theorem ensure_sort_call1 {env : ModuleEnv}
    (hEnv4 : env FuncId.set_error = some spec_4)
    (hEnv206 : env FuncId.chk_expr_tag = some spec_206)
    (hEnv207 : env FuncId.chk_expr_a = some spec_207)
    (hEnv226 : env FuncId.ensure_sort = some spec_226)
    (hWhnf : ∀ e g m, Call1Ok env FuncId.whnf [e] g m (fun _ _ _ => True))
    (e : UInt32) (g : Nat → UInt32) (m : ByteMem) :
    Call1Ok env FuncId.ensure_sort [e] g m (fun _ _ _ => True) := by
  refine ⟨spec_226, _, hEnv226, decode_ensure_sort, rfl, rfl, ?_⟩
  have hErr := set_error_call0 hEnv4
  have hTag := chk_expr_tag_call1 hEnv206
  have hA := chk_expr_a_call1 hEnv207
  generalize initLocals [e] = l0
  dsimp only; unfold FuncPost; pwp_vcg
  · refine pwp_call0 (args := [5, _, 0]) rfl (hErr _ _ _ _ _) ?_; intro _ _ _
    pwp_step; pwp_step; exact ⟨0xffffffff, rfl⟩
  · refine pwp_call1 (args := [_]) rfl (hWhnf _ _ _) ?_; intro _ _ _ _; pwp_vcg
    · refine pwp_call0 (args := [5, _, 0]) rfl (hErr _ _ _ _ _) ?_; intro _ _ _
      pwp_step; pwp_step; exact ⟨0xffffffff, rfl⟩
    · refine pwp_call1 (args := [_]) rfl (hTag _ _ _) ?_; intro _ _ _ _; pwp_vcg
      · refine pwp_call1 (args := [_]) rfl (hA _ _ _) ?_; intro _ _ _ _
        pwp_step; exact ⟨_, rfl⟩
      · refine pwp_call0 (args := [5, _, _]) rfl (hErr _ _ _ _ _) ?_; intro _ _ _
        pwp_step; pwp_step; exact ⟨Or.inl rfl, 0xffffffff, rfl⟩

/-- Real-bytecode `Call1Ok` for `$chk_is_prop_type` (`spec_227`, 42 B). -/
theorem chk_is_prop_type_call1 {env : ModuleEnv}
    (hEnv4 : env FuncId.set_error = some spec_4)
    (hEnv32 : env FuncId.level_is_zero = some spec_32)
    (hEnv206 : env FuncId.chk_expr_tag = some spec_206)
    (hEnv207 : env FuncId.chk_expr_a = some spec_207)
    (hEnv226 : env FuncId.ensure_sort = some spec_226)
    (hEnv227 : env FuncId.chk_is_prop_type = some spec_227)
    (hWhnf : ∀ e g m, Call1Ok env FuncId.whnf [e] g m (fun _ _ _ => True))
    (hInferType : ∀ e g m, Call1Ok env FuncId.infer_type [e] g m (fun _ _ _ => True))
    (e : UInt32) (g : Nat → UInt32) (m : ByteMem) :
    Call1Ok env FuncId.chk_is_prop_type [e] g m (fun _ _ _ => True) := by
  have hDec : Decode.decodeBody spec_227.rawBytes = some ⟨2, [
    .localGet 0, .call FuncId.infer_type, .localSet 1,
    .localGet 1, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
    .localGet 1, .call FuncId.ensure_sort, .localSet 2,
    .localGet 2, .i32Const 0, .i32LtS, .ifElse .empty [.i32Const 0, .ret] [],
    .localGet 2, .call FuncId.level_is_zero]⟩ := rfl
  refine ⟨spec_227, _, hEnv227, hDec, rfl, rfl, ?_⟩
  have hSort := ensure_sort_call1 hEnv4 hEnv206 hEnv207 hEnv226 hWhnf
  have hZero := level_is_zero_call1 hEnv32
  generalize initLocals [e] = l0
  dsimp only; unfold FuncPost
  pwp_step
  refine pwp_call1 (args := [_]) rfl (hInferType _ _ _) ?_; intro _ _ _ _
  pwp_step; pwp_step; pwp_step; pwp_step
  · pwp_step; pwp_step; exact ⟨Or.inr rfl, 0, rfl, trivial⟩
  · pwp_step; pwp_step
    refine pwp_call1 (args := [_]) rfl (hSort _ _ _) ?_; intro _ _ _ _
    pwp_step; pwp_step; pwp_step; pwp_step; pwp_step
    · pwp_step; pwp_step; exact ⟨Or.inr rfl, 0, rfl, trivial⟩
    · pwp_step; pwp_step
      refine pwp_call1 (args := [_]) rfl (hZero _ _ _) ?_; intro _ _ _ _
      pwp_step; exact ⟨Or.inl rfl, _, rfl, trivial⟩

/-- Real-bytecode `Call1Ok` for `$chk_app_exprs` (`spec_262`, 45 B). -/
theorem chk_app_exprs_call1 {env : ModuleEnv}
    (hEnv262 : env FuncId.chk_app_exprs = some spec_262)
    (hMkApp : ∀ f a g m, Call1Ok env FuncId.expr_mk_app [f, a] g m (fun _ _ _ => True))
    (e p n : UInt32) (g : Nat → UInt32) (m : ByteMem) :
    Call1Ok env FuncId.chk_app_exprs [e, p, n] g m (fun _ _ _ => True) := by
  have hDec : Decode.decodeBody spec_262.rawBytes = some ⟨1, [
    .block .empty [.loop .empty [
      .localGet 3, .localGet 2, .i32GeU, .brIf 1,
      .localGet 0, .localGet 1, .localGet 3, .i32Const 2, .i32Shl, .i32Add, .i32Load 2 0,
      .call FuncId.expr_mk_app, .localSet 0,
      .localGet 3, .i32Const 1, .i32Add, .localSet 3, .br 0]],
    .localGet 0]⟩ := rfl
  refine ⟨spec_262, _, hEnv262, hDec, rfl, rfl, ?_⟩
  generalize initLocals [e, p, n] = l0
  dsimp only; unfold FuncPost; pwp_vcg
  pwp_loop (fun s => s.stack = [])
  · rfl
  · intro s1 hS1; rcases s1 with ⟨l1, g2, m2, stk2⟩; subst hS1; pwp_vcg
    · pwp_vcg; exact ⟨_, rfl⟩
    · refine pwp_call1 (args := [_, _]) rfl (hMkApp _ _ _ _) ?_; intro _ _ _ _; pwp_vcg

/-- Real-bytecode `Call1Ok` for `$chk_app_fvars` (`spec_263`, 47 B). -/
theorem chk_app_fvars_call1 {env : ModuleEnv}
    (hEnv20 : env FuncId.hash_mix = some spec_20)
    (hEnv63 : env FuncId.expr_mk_unary_cached = some spec_63)
    (hEnv65 : env FuncId.expr_mk_fvar = some spec_65)
    (hEnv263 : env FuncId.chk_app_fvars = some spec_263)
    (hIntern : ∀ a0 a1 a2 a3 a4 a5 a6 a7 g m,
      Call1Ok env FuncId.expr_intern [a0, a1, a2, a3, a4, a5, a6, a7] g m (fun _ _ _ => True))
    (hMkApp : ∀ f a g m, Call1Ok env FuncId.expr_mk_app [f, a] g m (fun _ _ _ => True))
    (e p n : UInt32) (g : Nat → UInt32) (m : ByteMem) :
    Call1Ok env FuncId.chk_app_fvars [e, p, n] g m (fun _ _ _ => True) := by
  have hDec : Decode.decodeBody spec_263.rawBytes = some ⟨1, [
    .block .empty [.loop .empty [
      .localGet 3, .localGet 2, .i32GeU, .brIf 1,
      .localGet 0, .localGet 1, .localGet 3, .i32Const 2, .i32Shl, .i32Add, .i32Load 2 0,
      .call FuncId.expr_mk_fvar, .call FuncId.expr_mk_app, .localSet 0,
      .localGet 3, .i32Const 1, .i32Add, .localSet 3, .br 0]],
    .localGet 0]⟩ := rfl
  refine ⟨spec_263, _, hEnv263, hDec, rfl, rfl, ?_⟩
  have hFv := expr_mk_fvar_call1 hEnv20 hEnv63 hEnv65 hIntern
  generalize initLocals [e, p, n] = l0
  dsimp only; unfold FuncPost; pwp_vcg
  pwp_loop (fun s => s.stack = [])
  · rfl
  · intro s1 hS1; rcases s1 with ⟨l1, g2, m2, stk2⟩; subst hS1; pwp_vcg
    · pwp_vcg; exact ⟨_, rfl⟩
    · refine pwp_call1 (args := [_]) rfl (hFv _ _ _) ?_; intro _ _ _ _; pwp_vcg
      refine pwp_call1 (args := [_, _]) rfl (hMkApp _ _ _ _) ?_; intro _ _ _ _; pwp_vcg

/-- Real-bytecode `Call1Ok` for `$chk_build_rec_prefix` (`spec_270`, 45 B). -/
theorem chk_build_rec_prefix_call1 {env : ModuleEnv}
    (hEnv20 : env FuncId.hash_mix = some spec_20)
    (hEnv63 : env FuncId.expr_mk_unary_cached = some spec_63)
    (hEnv65 : env FuncId.expr_mk_fvar = some spec_65)
    (hEnv67 : env FuncId.expr_mk_const = some spec_67)
    (hEnv263 : env FuncId.chk_app_fvars = some spec_263)
    (hEnv270 : env FuncId.chk_build_rec_prefix = some spec_270)
    (hIntern : ∀ a0 a1 a2 a3 a4 a5 a6 a7 g m,
      Call1Ok env FuncId.expr_intern [a0, a1, a2, a3, a4, a5, a6, a7] g m (fun _ _ _ => True))
    (hMkApp : ∀ f a g m, Call1Ok env FuncId.expr_mk_app [f, a] g m (fun _ _ _ => True))
    (a b c d e f g1 h i : UInt32) (gl : Nat → UInt32) (mem : ByteMem) :
    Call1Ok env FuncId.chk_build_rec_prefix [a, b, c, d, e, f, g1, h, i] gl mem (fun _ _ _ => True) := by
  have hDec : Decode.decodeBody spec_270.rawBytes = some ⟨1, [
    .localGet 0, .localGet 1, .localGet 2, .call FuncId.expr_mk_const, .localSet 9,
    .localGet 9, .localGet 3, .localGet 4, .call FuncId.chk_app_fvars, .localSet 9,
    .localGet 9, .localGet 5, .localGet 6, .call FuncId.chk_app_fvars, .localSet 9,
    .localGet 9, .localGet 7, .localGet 8, .call FuncId.chk_app_fvars]⟩ := rfl
  refine ⟨spec_270, _, hEnv270, hDec, rfl, rfl, ?_⟩
  have hC := expr_mk_const_call1 hEnv20 hEnv67 hIntern
  have hAF := chk_app_fvars_call1 hEnv20 hEnv63 hEnv65 hEnv263 hIntern hMkApp
  generalize initLocals [a, b, c, d, e, f, g1, h, i] = l0
  dsimp only; unfold FuncPost; pwp_vcg
  refine pwp_call1 (args := [_, _, _]) rfl (hC _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [_, _, _]) rfl (hAF _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [_, _, _]) rfl (hAF _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [_, _, _]) rfl (hAF _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
  exact ⟨_, rfl⟩

/-- Real-bytecode `Call1Ok` for `$chk_inst_params_fvars` (`spec_278`, 57 B). -/
theorem chk_inst_params_fvars_call1 {env : ModuleEnv}
    (hEnv20 : env FuncId.hash_mix = some spec_20)
    (hEnv63 : env FuncId.expr_mk_unary_cached = some spec_63)
    (hEnv65 : env FuncId.expr_mk_fvar = some spec_65)
    (hEnv209 : env FuncId.chk_expr_c = some spec_209)
    (hEnv278 : env FuncId.chk_inst_params_fvars = some spec_278)
    (hIntern : ∀ a0 a1 a2 a3 a4 a5 a6 a7 g m,
      Call1Ok env FuncId.expr_intern [a0, a1, a2, a3, a4, a5, a6, a7] g m (fun _ _ _ => True))
    (hWhnf : ∀ e g m, Call1Ok env FuncId.whnf [e] g m (fun _ _ _ => True))
    (hInst1 : ∀ b a g m, Call1Ok env FuncId.expr_instantiate1 [b, a] g m (fun _ _ _ => True))
    (ty p np : UInt32) (g : Nat → UInt32) (m : ByteMem) :
    Call1Ok env FuncId.chk_inst_params_fvars [ty, p, np] g m (fun _ _ _ => True) := by
  have hDec : Decode.decodeBody spec_278.rawBytes = some ⟨1, [
    .block .empty [.loop .empty [
      .localGet 3, .localGet 2, .i32GeU, .brIf 1,
      .localGet 0, .call FuncId.whnf, .localSet 0,
      .localGet 0, .call FuncId.chk_expr_c,
      .localGet 1, .localGet 3, .i32Const 2, .i32Shl, .i32Add, .i32Load 2 0,
      .call FuncId.expr_mk_fvar, .call FuncId.expr_instantiate1, .localSet 0,
      .localGet 3, .i32Const 1, .i32Add, .localSet 3, .br 0]],
    .localGet 0]⟩ := rfl
  refine ⟨spec_278, _, hEnv278, hDec, rfl, rfl, ?_⟩
  have hFv := expr_mk_fvar_call1 hEnv20 hEnv63 hEnv65 hIntern
  have hC := chk_expr_c_call1 hEnv209
  generalize initLocals [ty, p, np] = l0
  dsimp only; unfold FuncPost; pwp_vcg
  pwp_loop (fun s => s.stack = [])
  · rfl
  · intro s1 hS1; rcases s1 with ⟨l1, g2, m2, stk2⟩; subst hS1; pwp_vcg
    · pwp_vcg; exact ⟨_, rfl⟩
    · refine pwp_call1 (args := [_]) rfl (hWhnf _ _ _) ?_; intro _ _ _ _; pwp_vcg
      refine pwp_call1 (args := [_]) rfl (hC _ _ _) ?_; intro _ _ _ _; pwp_vcg
      refine pwp_call1 (args := [_]) rfl (hFv _ _ _) ?_; intro _ _ _ _; pwp_vcg
      refine pwp_call1 (args := [_, _]) rfl (hInst1 _ _ _ _) ?_; intro _ _ _ _; pwp_vcg

/-- Real-bytecode `Call1Ok` for `$chk_inst_aux_app` (`spec_260`, 71 B). -/
theorem chk_inst_aux_app_call1 {env : ModuleEnv}
    (hEnv20 : env FuncId.hash_mix = some spec_20)
    (hEnv63 : env FuncId.expr_mk_unary_cached = some spec_63)
    (hEnv65 : env FuncId.expr_mk_fvar = some spec_65)
    (hEnv209 : env FuncId.chk_expr_c = some spec_209)
    (hEnv260 : env FuncId.chk_inst_aux_app = some spec_260)
    (hIntern : ∀ a0 a1 a2 a3 a4 a5 a6 a7 g m,
      Call1Ok env FuncId.expr_intern [a0, a1, a2, a3, a4, a5, a6, a7] g m (fun _ _ _ => True))
    (hInst1 : ∀ b a g m, Call1Ok env FuncId.expr_instantiate1 [b, a] g m (fun _ _ _ => True))
    (a b c d : UInt32) (g : Nat → UInt32) (m : ByteMem) :
    Call1Ok env FuncId.chk_inst_aux_app [a, b, c, d] g m (fun _ _ _ => True) := by
  have hDec : Decode.decodeBody spec_260.rawBytes = some ⟨3, [
    .localGet 0, .localSet 4, .i32Const 0, .localSet 5,
    .block .empty [.loop .empty [
      .localGet 5, .localGet 2, .i32GeU, .brIf 1,
      .localGet 1, .localGet 5, .i32Const 2, .i32Shl, .i32Add, .i32Load 2 0, .localSet 6,
      .localGet 3, .ifElse .empty [.localGet 6, .call FuncId.expr_mk_fvar, .localSet 6] [],
      .localGet 4, .call FuncId.chk_expr_c, .localGet 6, .call FuncId.expr_instantiate1, .localSet 4,
      .localGet 5, .i32Const 1, .i32Add, .localSet 5, .br 0]],
    .localGet 4]⟩ := rfl
  refine ⟨spec_260, _, hEnv260, hDec, rfl, rfl, ?_⟩
  have hFv := expr_mk_fvar_call1 hEnv20 hEnv63 hEnv65 hIntern
  have hC := chk_expr_c_call1 hEnv209
  generalize initLocals [a, b, c, d] = l0
  dsimp only; unfold FuncPost; pwp_vcg
  pwp_loop (fun s => s.stack = [])
  · rfl
  · intro s1 hS1; rcases s1 with ⟨l1, g2, m2, stk2⟩; subst hS1; pwp_vcg
    · pwp_vcg; exact ⟨_, rfl⟩
    · refine pwp_call1 (args := [_]) rfl (hFv _ _ _) ?_; intro _ _ _ _; pwp_vcg
      refine pwp_call1 (args := [_]) rfl (hC _ _ _) ?_; intro _ _ _ _; pwp_vcg
      refine pwp_call1 (args := [_, _]) rfl (hInst1 _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
    · refine pwp_call1 (args := [_]) rfl (hC _ _ _) ?_; intro _ _ _ _; pwp_vcg
      refine pwp_call1 (args := [_, _]) rfl (hInst1 _ _ _ _) ?_; intro _ _ _ _; pwp_vcg

/-- Real-bytecode `Call1Ok` for `$chk_abstract_fvars` (`spec_276`, 120 B). -/
theorem chk_abstract_fvars_call1 {env : ModuleEnv}
    (hEnv17 : env FuncId.lctx_pop = some spec_17)
    (hEnv20 : env FuncId.hash_mix = some spec_20)
    (hEnv72 : env FuncId.expr_mk_lam = some spec_72)
    (hEnv73 : env FuncId.expr_mk_forall = some spec_73)
    (hEnv276 : env FuncId.chk_abstract_fvars = some spec_276)
    (hIntern : ∀ a0 a1 a2 a3 a4 a5 a6 a7 g m,
      Call1Ok env FuncId.expr_intern [a0, a1, a2, a3, a4, a5, a6, a7] g m (fun _ _ _ => True))
    (hAbs1 : ∀ b fv g m, Call1Ok env FuncId.expr_abstract1 [b, fv] g m (fun _ _ _ => True))
    (e p n isLam doPop : UInt32) (g : Nat → UInt32) (m : ByteMem) :
    Call1Ok env FuncId.chk_abstract_fvars [e, p, n, isLam, doPop] g m (fun _ _ _ => True) := by
  have hDec : Decode.decodeBody spec_276.rawBytes = some ⟨4, [
    .localGet 2, .localSet 5,
    .block .empty [.loop .empty [
      .localGet 5, .i32Eqz, .brIf 1,
      .localGet 5, .i32Const 1, .i32Sub, .localSet 5,
      .localGet 1, .localGet 5, .i32Const 2, .i32Shl, .i32Add, .i32Load 2 0, .localSet 6,
      .i32Const 0x39000000, .localGet 6, .i32Const 4, .i32Shl, .i32Add, .localSet 7,
      .localGet 0, .localGet 6, .call FuncId.expr_abstract1, .localSet 8,
      .localGet 3,
      .ifElse .empty [
        .localGet 7, .i32Load 2 8, .localGet 7, .i32Load 2 0, .localGet 8, .localGet 7, .i32Load 2 12,
        .call FuncId.expr_mk_lam, .localSet 0] [
        .localGet 7, .i32Load 2 8, .localGet 7, .i32Load 2 0, .localGet 8, .localGet 7, .i32Load 2 12,
        .call FuncId.expr_mk_forall, .localSet 0],
      .localGet 4, .ifElse .empty [.call FuncId.lctx_pop] [], .br 0]],
    .localGet 0]⟩ := rfl
  refine ⟨spec_276, _, hEnv276, hDec, rfl, rfl, ?_⟩
  have hPop := lctx_pop_call0 hEnv17
  have hLam := expr_mk_lam_call1 hEnv20 hEnv72 hIntern
  have hFor := expr_mk_forall_call1 hEnv20 hEnv73 hIntern
  generalize initLocals [e, p, n, isLam, doPop] = l0
  dsimp only; unfold FuncPost; pwp_vcg
  pwp_loop (fun s => s.stack = [])
  · rfl
  · intro s1 hS1; rcases s1 with ⟨l1, g2, m2, stk2⟩; subst hS1; pwp_vcg
    · pwp_vcg; exact ⟨_, rfl⟩
    · refine pwp_call1 (args := [_, _]) rfl (hAbs1 _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
      · refine pwp_call1 (args := [_, _, _, _]) rfl (hLam _ _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
        refine pwp_call0 (args := []) rfl (hPop _ _) ?_; intro _ _ _; pwp_vcg
      · refine pwp_call1 (args := [_, _, _, _]) rfl (hFor _ _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
        refine pwp_call0 (args := []) rfl (hPop _ _) ?_; intro _ _ _; pwp_vcg

end Proofs.E4InductQuot
