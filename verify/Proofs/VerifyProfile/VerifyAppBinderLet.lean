import Proofs.VerifyProfile.VerifyDefEqBodies
import Proofs.InferAppBinder.AppPwpn
import Proofs.InferAppBinder.BinderPwpn
import Proofs.CoreDttSound.InferLetPwpn

/-!
  `Proofs.VerifyProfile.VerifyAppBinderLet` — Wave 27 Track B1:
  `VerifyKnotState` (all 16 mutually recursive Core DTT functions on
  `GeneratedVerify.verifyKernelEnv`), all 9 real-bytecode wrapper steps, and
  real-bytecode `PWPn` step transformers for `$chk_infer_app` (`spec_235`),
  `$chk_infer_binder` (`spec_240`), and `$chk_infer_let` (`spec_243`) on
  `GeneratedVerify.verifyKernelEnv`.
-/

namespace Proofs.VerifyProfile

open Wasm Wasm.Hoare Kernel Spec Generated.All Generated.Vertical Generated.Decoded
open Proofs.VerticalCore Proofs.VerticalF3 Proofs.CoreDttSound
open Proofs.WhnfDefEqSound (whnfCoreInstrs whnfInstrs)
open Proofs.InferAppBinder (ArenaMono chkInferAppInstrs chkInferBinderInstrs
  ensureSortInstrs chkInferSortInstrs chkRequireDefEqTypesInstrs exprField_pwp
  decode_spec_206 decode_spec_207 decode_spec_226 decode_spec_235
  decode_spec_237 decode_spec_240 decode_spec_241 decode_spec_242)

-- =============================================================================
-- 1. `GeneratedVerify.verifyKernelEnv` Bytecode Lookups (All by `rfl`!)
-- =============================================================================

set_option maxRecDepth 8192 in theorem v_h4 : GeneratedVerify.verifyKernelEnv FuncId.set_error = some spec_4 := rfl
set_option maxRecDepth 8192 in theorem v_h183 : GeneratedVerify.verifyKernelEnv FuncId.whnf_eval = some GeneratedVerify.spec_183 := rfl
set_option maxRecDepth 8192 in theorem v_h187 : GeneratedVerify.verifyKernelEnv FuncId.whnf = some spec_187 := rfl
set_option maxRecDepth 8192 in theorem v_h206 : GeneratedVerify.verifyKernelEnv FuncId.chk_expr_tag = some spec_206 := rfl
set_option maxRecDepth 8192 in theorem v_h207 : GeneratedVerify.verifyKernelEnv FuncId.chk_expr_a = some spec_207 := rfl
set_option maxRecDepth 8192 in theorem v_h226 : GeneratedVerify.verifyKernelEnv FuncId.ensure_sort = some spec_226 := rfl
set_option maxRecDepth 8192 in theorem v_h234 : GeneratedVerify.verifyKernelEnv FuncId.chk_infer_app = some spec_234 := rfl
set_option maxRecDepth 8192 in theorem v_h235 : GeneratedVerify.verifyKernelEnv FuncId.chk_infer_sort = some spec_235 := rfl
set_option maxRecDepth 8192 in theorem v_h237 : GeneratedVerify.verifyKernelEnv FuncId.chk_require_def_eq_types = some spec_237 := rfl
set_option maxRecDepth 8192 in theorem v_h240 : GeneratedVerify.verifyKernelEnv FuncId.chk_infer_binder = some spec_240 := rfl
set_option maxRecDepth 8192 in theorem v_h241 : GeneratedVerify.verifyKernelEnv FuncId.chk_infer_lam = some spec_241 := rfl
set_option maxRecDepth 8192 in theorem v_h242 : GeneratedVerify.verifyKernelEnv FuncId.chk_infer_forall = some spec_242 := rfl
set_option maxRecDepth 8192 in theorem v_h243 : GeneratedVerify.verifyKernelEnv FuncId.chk_infer_let = some spec_243 := rfl
set_option maxRecDepth 8192 in theorem v_h244 : GeneratedVerify.verifyKernelEnv FuncId.infer_type = some spec_244 := rfl

private theorem v_dec_4 : Decode.decodeBody spec_4.rawBytes = some ⟨0, Proofs.DeclAlloc.setErrorInstrs⟩ := rfl
private theorem v_dec_187 : Decode.decodeBody spec_187.rawBytes = some ⟨0, whnfInstrs⟩ := rfl
private theorem v_dec_204' : Decode.decodeBody spec_204.rawBytes =
    some ⟨0, [.localGet 0, .localGet 1, .i32Const 1, .call FuncId.r2_is_def_eq_cached]⟩ := rfl

-- =============================================================================
-- 2. 16-Function Mutual-Recursion State on `GeneratedVerify.verifyKernelEnv`
-- =============================================================================

/-- Simultaneous fuel-indexed soundness of all 16 mutually recursive Core DTT
    functions directly on real **`GeneratedVerify.verifyKernelEnv`** (0 `call_indirect`). -/
structure VerifyKnotState (env : VEnv) (Inv : KnotInv env) (n : Nat) : Prop where
  inferType : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ (e : UInt32), A.exprValid e →
    InferReady0 g (A.denoteExpr e) → ∀ body, Decode.decodeBody spec_244.rawBytes = some body →
    PWPn GeneratedVerify.verifyKernelEnv n body.instrs ⟨initLocals [e], g, m, []⟩ (InferPost Inv A e)
  inferApp : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ (e : UInt32), A.exprValid e →
    InferReady0 g (A.denoteExpr e) →
    PWPn GeneratedVerify.verifyKernelEnv n chkInferAppInstrs ⟨initLocals [e], g, m, []⟩ (InferPost Inv A e)
  inferBinder : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ (e isForall : UInt32), A.exprValid e →
    InferReady g (A.denoteExpr e) →
    PWPn GeneratedVerify.verifyKernelEnv n chkInferBinderInstrs ⟨initLocals [e, isForall], g, m, []⟩ (InferPost Inv A e)
  inferLam : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ (e : UInt32), A.exprValid e →
    InferReady g (A.denoteExpr e) →
    PWPn GeneratedVerify.verifyKernelEnv n [.localGet 0, .i32Const 0, .call FuncId.chk_infer_binder]
      ⟨initLocals [e], g, m, []⟩ (InferPost Inv A e)
  inferForall : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ (e : UInt32), A.exprValid e →
    InferReady g (A.denoteExpr e) →
    PWPn GeneratedVerify.verifyKernelEnv n [.localGet 0, .i32Const 1, .call FuncId.chk_infer_binder]
      ⟨initLocals [e], g, m, []⟩ (InferPost Inv A e)
  inferLet : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ (e : UInt32), A.exprValid e →
    InferReady g (A.denoteExpr e) →
    PWPn GeneratedVerify.verifyKernelEnv n body_chk_infer_let.instrs ⟨initLocals [e], g, m, []⟩ (InferPost Inv A e)
  defEqCore : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ (e1 e2 isType : UInt32), A.exprValid e1 → A.exprValid e2 →
    ∀ body, Decode.decodeBody GeneratedVerify.spec_202.rawBytes = some body →
    PWPn GeneratedVerify.verifyKernelEnv n body.instrs ⟨initLocals [e1, e2, isType], g, m, []⟩ (DefEqPost Inv A e1 e2)
  defEqCached : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ (e1 e2 isType : UInt32), A.exprValid e1 → A.exprValid e2 →
    ∀ body, Decode.decodeBody GeneratedVerify.spec_205.rawBytes = some body →
    PWPn GeneratedVerify.verifyKernelEnv n body.instrs ⟨initLocals [e1, e2, isType], g, m, []⟩ (DefEqPost Inv A e1 e2)
  isDefEq : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ (e1 e2 : UInt32), A.exprValid e1 → A.exprValid e2 →
    PWPn GeneratedVerify.verifyKernelEnv n [.localGet 0, .localGet 1, .i32Const 0, .call FuncId.r2_is_def_eq_cached]
      ⟨initLocals [e1, e2], g, m, []⟩ (DefEqPost Inv A e1 e2)
  isDefEqTypes : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ (e1 e2 : UInt32), A.exprValid e1 → A.exprValid e2 →
    PWPn GeneratedVerify.verifyKernelEnv n [.localGet 0, .localGet 1, .i32Const 1, .call FuncId.r2_is_def_eq_cached]
      ⟨initLocals [e1, e2], g, m, []⟩ (DefEqPost Inv A e1 e2)
  whnfEval : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ (e mode : UInt32), A.exprValid e →
    ∀ body, Decode.decodeBody GeneratedVerify.spec_183.rawBytes = some body →
    PWPn GeneratedVerify.verifyKernelEnv n body.instrs ⟨initLocals [e, mode], g, m, []⟩ (WhnfPost Inv A e)
  whnfCore : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ (e : UInt32), A.exprValid e →
    PWPn GeneratedVerify.verifyKernelEnv n whnfCoreInstrs ⟨initLocals [e], g, m, []⟩ (WhnfPost Inv A e)
  whnf : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ (e : UInt32), A.exprValid e →
    PWPn GeneratedVerify.verifyKernelEnv n whnfInstrs ⟨initLocals [e], g, m, []⟩ (WhnfPost Inv A e)
  ensureSort : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ (e : UInt32), A.exprValid e →
    PWPn GeneratedVerify.verifyKernelEnv n ensureSortInstrs ⟨initLocals [e], g, m, []⟩ (EnsureSortPost Inv A e)
  inferSort : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ (e : UInt32), A.exprValid e →
    InferReady g (A.denoteExpr e) →
    PWPn GeneratedVerify.verifyKernelEnv n chkInferSortInstrs ⟨initLocals [e], g, m, []⟩ (InferSortPost Inv A e)
  reqDefEqTy : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ (e1 e2 : UInt32), A.exprValid e1 → A.exprValid e2 →
    PWPn GeneratedVerify.verifyKernelEnv n chkRequireDefEqTypesInstrs ⟨initLocals [e1, e2], g, m, []⟩ (RequireDefEqPost Inv A e1 e2)

theorem verifyKnotState_zero (env : VEnv) (Inv : KnotInv env) : VerifyKnotState env Inv 0 where
  inferType := fun _ _ _ _ _ _ _ => pwpn_zero _ _ _ _; inferApp := fun _ _ _ _ _ => pwpn_zero _ _ _ _
  inferBinder := fun _ _ _ _ _ _ => pwpn_zero _ _ _ _; inferLam := fun _ _ _ _ _ => pwpn_zero _ _ _ _
  inferForall := fun _ _ _ _ _ => pwpn_zero _ _ _ _; inferLet := fun _ _ _ _ _ => pwpn_zero _ _ _ _
  defEqCore := fun _ _ _ _ _ _ _ _ _ => pwpn_zero _ _ _ _; defEqCached := fun _ _ _ _ _ _ _ _ _ => pwpn_zero _ _ _ _
  isDefEq := fun _ _ _ _ _ _ => pwpn_zero _ _ _ _; isDefEqTypes := fun _ _ _ _ _ _ => pwpn_zero _ _ _ _
  whnfEval := fun _ _ _ _ _ _ _ => pwpn_zero _ _ _ _; whnfCore := fun _ _ _ _ => pwpn_zero _ _ _ _
  whnf := fun _ _ _ _ => pwpn_zero _ _ _ _; ensureSort := fun _ _ _ _ => pwpn_zero _ _ _ _
  inferSort := fun _ _ _ _ _ => pwpn_zero _ _ _ _; reqDefEqTy := fun _ _ _ _ _ _ => pwpn_zero _ _ _ _

-- =============================================================================
-- 3. All 9 Real-Bytecode Wrapper Steps on `GeneratedVerify.verifyKernelEnv`
-- =============================================================================

private theorem v_tr1 {stk rv} (h : takeResults 1 stk = some rv) : ∃ v, rv = [v] := by
  cases stk with | nil => cases h | cons x _ => simp [takeResults] at h; exact ⟨x, h.symm⟩

theorem v_step_whnf_core {env Inv n} (ih : VerifyKnotState env Inv n) :
    ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ e, A.exprValid e →
      PWPn GeneratedVerify.verifyKernelEnv (n + 1) whnfCoreInstrs ⟨initLocals [e], g, m, []⟩ (WhnfPost Inv A e) := by
  intro m g lctx A hI e heV; unfold whnfCoreInstrs
  apply pwpn_localGet; apply pwpn_i32Const
  refine pwpn_call_step_any v_h183 rfl (fun b h => ih.whnfEval A hI e 0 heV b h) ?_
  intro cb st' hcb hPost rv hrv
  obtain ⟨v, rfl⟩ := v_tr1 hrv; apply pwpn_nil; intro _ r hr
  simp only [List.cons_append, List.nil_append, takeResults, Option.some.injEq, List.cons.injEq, and_true] at hr; subst hr
  exact hPost hcb v hrv

theorem v_step_whnf {env Inv n} (ih : VerifyKnotState env Inv n) :
    ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ e, A.exprValid e →
      PWPn GeneratedVerify.verifyKernelEnv (n + 1) whnfInstrs ⟨initLocals [e], g, m, []⟩ (WhnfPost Inv A e) := by
  intro m g lctx A hI e heV; unfold whnfInstrs
  apply pwpn_localGet; apply pwpn_i32Const
  refine pwpn_call_step_any v_h183 rfl (fun b h => ih.whnfEval A hI e 1 heV b h) ?_
  intro cb st' hcb hPost rv hrv
  obtain ⟨v, rfl⟩ := v_tr1 hrv; apply pwpn_nil; intro _ r hr
  simp only [List.cons_append, List.nil_append, takeResults, Option.some.injEq, List.cons.injEq, and_true] at hr; subst hr
  exact hPost hcb v hrv

theorem v_step_is_def_eq {env Inv n} (ih : VerifyKnotState env Inv n) :
    ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ e1 e2, A.exprValid e1 → A.exprValid e2 →
      PWPn GeneratedVerify.verifyKernelEnv (n + 1) [.localGet 0, .localGet 1, .i32Const 0, .call FuncId.r2_is_def_eq_cached]
        ⟨initLocals [e1, e2], g, m, []⟩ (DefEqPost Inv A e1 e2) := by
  intro m g lctx A hI e1 e2 h1V h2V
  apply pwpn_localGet; apply pwpn_localGet; apply pwpn_i32Const
  refine pwpn_call_step_any v_h205 rfl (fun b h => ih.defEqCached A hI e1 e2 0 h1V h2V b h) ?_
  intro cb st' hcb hPost rv hrv
  obtain ⟨v, rfl⟩ := v_tr1 hrv; apply pwpn_nil; intro _ r hr
  simp only [List.cons_append, List.nil_append, takeResults, Option.some.injEq, List.cons.injEq, and_true] at hr; subst hr
  exact hPost hcb v hrv

theorem v_step_is_def_eq_types {env Inv n} (ih : VerifyKnotState env Inv n) :
    ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ e1 e2, A.exprValid e1 → A.exprValid e2 →
      PWPn GeneratedVerify.verifyKernelEnv (n + 1) [.localGet 0, .localGet 1, .i32Const 1, .call FuncId.r2_is_def_eq_cached]
        ⟨initLocals [e1, e2], g, m, []⟩ (DefEqPost Inv A e1 e2) := by
  intro m g lctx A hI e1 e2 h1V h2V
  apply pwpn_localGet; apply pwpn_localGet; apply pwpn_i32Const
  refine pwpn_call_step_any v_h205 rfl (fun b h => ih.defEqCached A hI e1 e2 1 h1V h2V b h) ?_
  intro cb st' hcb hPost rv hrv
  obtain ⟨v, rfl⟩ := v_tr1 hrv; apply pwpn_nil; intro _ r hr
  simp only [List.cons_append, List.nil_append, takeResults, Option.some.injEq, List.cons.injEq, and_true] at hr; subst hr
  exact hPost hcb v hrv

theorem v_step_infer_lam {env Inv n} (ih : VerifyKnotState env Inv n) :
    ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ e, A.exprValid e → InferReady g (A.denoteExpr e) →
      PWPn GeneratedVerify.verifyKernelEnv (n + 1) [.localGet 0, .i32Const 0, .call FuncId.chk_infer_binder]
        ⟨initLocals [e], g, m, []⟩ (InferPost Inv A e) := by
  intro m g lctx A hI e heV heR
  apply pwpn_localGet; apply pwpn_i32Const
  refine pwpn_call_step v_h240 (fun _ h => Option.some.inj (h.symm.trans decode_spec_240)) rfl
    (ih.inferBinder A hI e 0 heV heR) ?_
  intro cb st' hcb hPost rv hrv
  obtain ⟨v, rfl⟩ := v_tr1 hrv; apply pwpn_nil; intro _ r hr
  simp only [List.cons_append, List.nil_append, takeResults, Option.some.injEq, List.cons.injEq, and_true] at hr; subst hr
  exact hPost hcb v hrv

theorem v_step_infer_forall {env Inv n} (ih : VerifyKnotState env Inv n) :
    ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ e, A.exprValid e → InferReady g (A.denoteExpr e) →
      PWPn GeneratedVerify.verifyKernelEnv (n + 1) [.localGet 0, .i32Const 1, .call FuncId.chk_infer_binder]
        ⟨initLocals [e], g, m, []⟩ (InferPost Inv A e) := by
  intro m g lctx A hI e heV heR
  apply pwpn_localGet; apply pwpn_i32Const
  refine pwpn_call_step v_h240 (fun _ h => Option.some.inj (h.symm.trans decode_spec_240)) rfl
    (ih.inferBinder A hI e 1 heV heR) ?_
  intro cb st' hcb hPost rv hrv
  obtain ⟨v, rfl⟩ := v_tr1 hrv; apply pwpn_nil; intro _ r hr
  simp only [List.cons_append, List.nil_append, takeResults, Option.some.injEq, List.cons.injEq, and_true] at hr; subst hr
  exact hPost hcb v hrv

private theorem v_pwpn_exprField {env lctx m g n} (A : ArenaValid m g env lctx) {w off : UInt32} (hw : A.exprValid w) (hoff : off.toNat ≤ 28) :
    PWPn GeneratedVerify.verifyKernelEnv n [.i32Const (0x06800000 + off), .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]
      ⟨initLocals [w], g, m, []⟩ (fun _ s => s.globals = g ∧ s.mem = m ∧ s.stack = [m.read32 (exprAddr w + off)]) :=
  fun f _ c s hev => exprField_pwp A hw off hoff (Q := fun _ s => s.globals = g ∧ s.mem = m ∧ s.stack = [m.read32 (exprAddr w + off)]) ⟨rfl, rfl, rfl⟩ f c s hev

theorem v_step_ensure_sort {env Inv n} (ih : VerifyKnotState env Inv n) :
    ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ e, A.exprValid e →
      PWPn GeneratedVerify.verifyKernelEnv (n + 1) ensureSortInstrs ⟨initLocals [e], g, m, []⟩ (EnsureSortPost Inv A e) := by
  intro m g lctx A hInv e heV; unfold ensureSortInstrs; apply pwpn_localGet; apply pwpn_i32Eqz; apply pwpn_ifElse
  · intro hEz; simp [initLocals, boolToU32] at hEz; exact absurd hEz (A.expr_valid_ne0 e heV)
  · intro _; apply pwpn_nil; apply pwpn_localGet
    refine pwpn_call_step v_h187 (fun b hb => Option.some.inj (hb.symm.trans v_dec_187)) rfl (ih.whnf A hInv e heV) ?_
    intro cb resSt hcb hPost rv hrv; obtain ⟨w, rfl⟩ := v_tr1 hrv
    apply pwpn_localSet; apply pwpn_localGet; apply pwpn_i32Eqz; apply pwpn_ifElse
    · intro _; apply pwpn_i32Const; apply pwpn_localGet; apply pwpn_i32Const
      refine pwpn_call_step_le v_h4 (fun b hb => Option.some.inj (hb.symm.trans v_dec_4)) rfl (fun _ _ _ _ _ => trivial) ?_
      intro _ _ _ _ rv0 hrv0; simp only [spec_4, takeResults, Option.some.injEq] at hrv0; subst hrv0
      apply pwpn_i32Const; apply pwpn_ret; intro _ u htk hu; simp only [takeResults, Option.some.injEq, List.cons.injEq, and_true] at htk; exact absurd htk.symm hu
    · intro _
      obtain ⟨A1, hF1, hInv1, hwV, hDeq⟩ := hPost hcb w hrv
      apply pwpn_nil; apply pwpn_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
      refine pwpn_call_step_le v_h206 (fun b hb => Option.some.inj (hb.symm.trans decode_spec_206)) rfl (v_pwpn_exprField A1 hwV (by decide)) ?_
      intro _ _ _ hTag rvT hrvT; obtain ⟨hgT, hmT, hstkT⟩ := hTag; rw [hstkT] at hrvT; cases hrvT; rw [hgT, hmT]; simp only [List.cons_append, List.nil_append, UInt32.add_zero]
      apply pwpn_i32Const; apply pwpn_i32Eq; apply pwpn_ifElse
      · intro hTag2
        have ht2 : resSt.mem.read32 (exprAddr w) = 2 := Classical.byContradiction fun hne => by simp [boolToU32, beq_false_of_ne hne] at hTag2
        have hns := A1.expr_node_spec w hwV
        cases hden : A1.denoteExpr w with
        | sort u =>
          rw [hden] at hns hDeq; obtain ⟨_, huV, huD⟩ := hns
          apply pwpn_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
          refine pwpn_call_step_le v_h207 (fun b hb => Option.some.inj (hb.symm.trans decode_spec_207)) rfl (v_pwpn_exprField A1 hwV (by decide)) ?_
          intro _ _ _ hA rvA hrvA; obtain ⟨hgA, hmA, hstkA⟩ := hA; rw [hstkA] at hrvA; cases hrvA; rw [hgA, hmA]; apply pwpn_ret; intro _ u' htk _
          simp only [List.cons_append, List.nil_append, takeResults, Option.some.injEq, List.cons.injEq, and_true] at htk; subst htk; exact ⟨A1, hF1, hInv1, huV, by rw [huD]; exact hDeq⟩
        | bvar _ | fvar _ | const _ _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _ | letE _ _ _ _ | litNat _ _ _ | litStr _ | proj _ _ _ | mdata _ => rw [hden] at hns; simp [ht2] at hns
      · intro _; apply pwpn_nil; apply pwpn_i32Const; apply pwpn_localGet; apply pwpn_localGet
        refine pwpn_call_step_le v_h4 (fun b hb => Option.some.inj (hb.symm.trans v_dec_4)) rfl (fun _ _ _ _ _ => trivial) ?_
        intro _ _ _ _ rv0 hrv0; simp only [spec_4, takeResults, Option.some.injEq] at hrv0; subst hrv0
        apply pwpn_i32Const; apply pwpn_nil; intro _ u htk hu; simp only [takeResults, Option.some.injEq, List.cons.injEq, and_true] at htk; exact absurd htk.symm hu

theorem v_step_infer_sort {env Inv n} (ih : VerifyKnotState env Inv n) :
    ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ e, A.exprValid e → InferReady g (A.denoteExpr e) →
      PWPn GeneratedVerify.verifyKernelEnv (n + 1) chkInferSortInstrs ⟨initLocals [e], g, m, []⟩ (InferSortPost Inv A e) := by
  intro m g lctx A hI e heV heR; unfold chkInferSortInstrs
  apply pwpn_localGet
  refine pwpn_call_step_any v_h244 rfl (fun b h => ih.inferType A hI e heV (inferReady_to0 heR) b h) ?_
  intro cb1 st1 hcb1 hPost1 rv1 hrv1
  obtain ⟨ty, rfl⟩ := v_tr1 hrv1
  apply pwpn_localSet; apply pwpn_localGet; apply pwpn_i32Eqz; apply pwpn_ifElse
  · intro _; apply pwpn_i32Const; apply pwpn_ret; intro _ r hr hne
    simp only [takeResults, Option.some.injEq, List.cons.injEq, and_true] at hr; exact absurd hr.symm hne
  · intro htyNz; apply pwpn_nil
    have htyNe0 : ty ≠ 0 := fun h0 => by subst h0; simp [setAt, boolToU32] at htyNz
    obtain ⟨A1, hF1, hI1, htyV, hHas⟩ := hPost1 hcb1 ty hrv1 htyNe0
    apply pwpn_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
    refine pwpn_call_step_le v_h226 (fun _ h => Option.some.inj (h.symm.trans decode_spec_226)) rfl
      (ih.ensureSort A1 hI1 ty htyV) ?_
    intro cb2 st2 hcb2 hPost2 rv2 hrv2
    obtain ⟨u, rfl⟩ := v_tr1 hrv2; apply pwpn_nil; intro _ r hr hne
    simp only [List.cons_append, List.nil_append, takeResults, Option.some.injEq, List.cons.injEq, and_true] at hr; subst hr
    obtain ⟨A2, hF2, hI2, huV, hDeq⟩ := hPost2 hcb2 u hrv2 hne
    exact ⟨A2, KnotFrame.trans hF1 hF2, hI2, huV, HasType.conv hHas hDeq (HasType.sort _)⟩

theorem v_step_require_def_eq_types {env Inv n} (ih : VerifyKnotState env Inv n) :
    ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ e1 e2, A.exprValid e1 → A.exprValid e2 →
      PWPn GeneratedVerify.verifyKernelEnv (n + 1) chkRequireDefEqTypesInstrs ⟨initLocals [e1, e2], g, m, []⟩ (RequireDefEqPost Inv A e1 e2) := by
  intro m g lctx A hInv e1 e2 h1V h2V; unfold chkRequireDefEqTypesInstrs
  apply pwpn_localGet; apply pwpn_localGet; apply pwpn_i32Ne; apply pwpn_ifElse
  · intro _; apply pwpn_localGet; apply pwpn_localGet
    refine pwpn_call_step v_h204 (fun b hb => Option.some.inj (hb.symm.trans v_dec_204')) rfl (ih.isDefEqTypes A hInv e1 e2 h1V h2V) ?_
    intro cb resSt hcb hPost rv hrv; obtain ⟨r, rfl⟩ := v_tr1 hrv; obtain ⟨A1, hF1, hInv1, hDeq⟩ := hPost hcb r hrv
    apply pwpn_i32Eqz; apply pwpn_ifElse
    · intro _; apply pwpn_i32Const; apply pwpn_localGet; apply pwpn_localGet
      refine pwpn_call_step_le v_h4 (fun b hb => Option.some.inj (hb.symm.trans v_dec_4)) rfl (fun _ _ _ _ _ => trivial) ?_
      intro _ _ _ _ rv0 hrv0; simp only [spec_4, takeResults, Option.some.injEq] at hrv0; subst hrv0
      apply pwpn_i32Const; apply pwpn_ret; intro _ r' htk hr'
      simp only [takeResults, Option.some.injEq, List.cons.injEq, and_true] at htk; exact absurd htk.symm hr'
    · intro hRnz; have hr : r ≠ 0 := fun h => by subst h; simp [boolToU32] at hRnz
      apply pwpn_nil; apply pwpn_nil; apply pwpn_i32Const; apply pwpn_nil; intro _ _ _ _; exact ⟨A1, hF1, hInv1, hDeq hr⟩
  · intro hEq; simp [initLocals, boolToU32, bne_iff_ne] at hEq; subst hEq
    apply pwpn_nil; apply pwpn_i32Const; apply pwpn_nil; intro _ _ _ _; exact ⟨A, KnotFrame.refl A, hInv, Spec.IsDefEq.refl _⟩

-- =============================================================================
-- 4. Syntactic No-Escaping-`br` Check (Proves `c = .normal ∨ c = .ret` at Top Level)
-- =============================================================================

mutual
  def instrNoEscapeBr (d : Nat) : Instr → Bool
    | .br k | .brIf k => decide (k < d)
    | .block _ is | .loop _ is => instrsNoEscapeBr (d + 1) is
    | .ifElse _ th el => instrsNoEscapeBr (d + 1) th && instrsNoEscapeBr (d + 1) el
    | _ => true
  def instrsNoEscapeBr (d : Nat) : List Instr → Bool
    | [] => true
    | i :: is => instrNoEscapeBr d i && instrsNoEscapeBr d is
end

private theorem noEscapeBr_aux (env : ModuleEnv) : ∀ f,
    (∀ d i st k st', instrNoEscapeBr d i = true → byteEvalInstr env f i st = .ok (.br k) st' → k < d) ∧
    (∀ d is st k st', instrsNoEscapeBr d is = true → byteEvalInstrs env f is st = .ok (.br k) st' → k < d)
  | 0 => ⟨fun _ _ _ _ _ _ h => (nomatch h), fun _ _ _ _ _ _ h => (nomatch h)⟩
  | f + 1 =>
    let ⟨ihI, ihL⟩ := noEscapeBr_aux env f
    have hI : ∀ d i st k st', instrNoEscapeBr d i = true → byteEvalInstr env (f + 1) i st = .ok (.br k) st' → k < d := by
      intro d i st k st' hok hev
      cases i with
      | br m => simp only [instrNoEscapeBr, decide_eq_true_eq] at hok; simp only [byteEvalInstr] at hev; cases hev; exact hok
      | brIf m =>
        simp only [instrNoEscapeBr, decide_eq_true_eq] at hok; simp only [byteEvalInstr] at hev
        rcases st with ⟨locs, g, mem, stk⟩; cases stk with
        | nil => cases hev
        | cons v vs =>
          dsimp only at hev; by_cases hc : (v != 0) = true <;> simp only [hc, Bool.false_eq_true, ↓reduceIte] at hev
          · cases hev; exact hok
          · cases hev
      | block _ body =>
        simp only [instrNoEscapeBr] at hok; simp only [byteEvalInstr] at hev
        cases hb : byteEvalInstrs env f body st with
        | trap _ => rw [hb] at hev; cases hev
        | ok cb sb =>
          rw [hb] at hev; cases cb with
          | normal => cases hev | ret => cases hev
          | br m => cases m with | zero => cases hev | succ m' => cases hev; have := ihL (d + 1) body st (k + 1) st' hok hb; omega
      | loop _ body =>
        simp only [instrNoEscapeBr] at hok; simp only [byteEvalInstr] at hev
        cases hb : byteEvalInstrs env f body st with
        | trap _ => rw [hb] at hev; cases hev
        | ok cb sb =>
          rw [hb] at hev; cases cb with
          | normal => cases hev | ret => cases hev
          | br m => cases m with
            | zero => exact ihI d (.loop _ body) sb k st' (by simp [instrNoEscapeBr, hok]) hev
            | succ m' => cases hev; have := ihL (d + 1) body st (k + 1) st' hok hb; omega
      | ifElse _ th el =>
        simp only [instrNoEscapeBr, Bool.and_eq_true] at hok; simp only [byteEvalInstr] at hev
        rcases st with ⟨locs, g, m, stk⟩; cases stk with
        | nil => cases hev
        | cons v vs =>
          dsimp only at hev
          by_cases hc : (v != 0) = true
          · simp only [hc, ↓reduceIte] at hev
            cases hb : byteEvalInstrs env f th ⟨locs, g, m, vs⟩ with
            | trap _ => rw [hb] at hev; cases hev
            | ok cb sb => rw [hb] at hev; cases cb with
              | normal => cases hev | ret => cases hev
              | br m' => cases m' with | zero => cases hev | succ m'' => cases hev; have := ihL (d + 1) th _ (k + 1) st' hok.1 hb; omega
          · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hev
            cases hb : byteEvalInstrs env f el ⟨locs, g, m, vs⟩ with
            | trap _ => rw [hb] at hev; cases hev
            | ok cb sb => rw [hb] at hev; cases cb with
              | normal => cases hev | ret => cases hev
              | br m' => cases m' with | zero => cases hev | succ m'' => cases hev; have := ihL (d + 1) el _ (k + 1) st' hok.2 hb; omega
      | _ =>
        simp only [byteEvalInstr] at hev
        repeat (first | split at hev | cases hev)
    ⟨hI, fun d is st k st' hok hev => by
      cases is with
      | nil => simp only [byteEvalInstrs] at hev; cases hev
      | cons hd tl =>
        simp only [instrsNoEscapeBr, Bool.and_eq_true] at hok; simp only [byteEvalInstrs] at hev
        cases h1 : byteEvalInstr env f hd st with
        | trap _ => rw [h1] at hev; cases hev
        | ok c1 s1 =>
          rw [h1] at hev; cases c1 with
          | normal => exact ihL d tl s1 k st' hok.2 hev
          | br m => cases hev; exact ihI d hd st k st' hok.1 h1
          | ret => cases hev⟩

theorem noEscapeBr_normal_or_ret {env f is st c st'}
    (hok : instrsNoEscapeBr 0 is = true) (hev : byteEvalInstrs env f is st = .ok c st') :
    c = .normal ∨ c = .ret := by
  cases c with
  | normal => exact Or.inl rfl
  | ret => exact Or.inr rfl
  | br k => exact absurd ((noEscapeBr_aux env f).2 0 is st k st' hok hev) (Nat.not_lt_zero k)

set_option maxRecDepth 8192 in
theorem noEscapeBr_verify_205 : instrsNoEscapeBr 0 body_verify_def_eq_cached.instrs = true := rfl

end Proofs.VerifyProfile
