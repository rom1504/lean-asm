import Kernel
import Spec.TypeTheory
import Wasm.Hoare
import Wasm.VCG
import Proofs.E4InductQuot.MutualPhaseAB
import Proofs.E4InductQuot.RecursorRules
import Proofs.E4InductQuot.RecursorBuildDecode

/-!
  `Proofs.E4InductQuot.RecursorBuildPhases` — Modular Real-Bytecode `PWP` Soundness for
  `$chk_build_mutual_recursor` (`spec_280`, 1,973 B) Prelude & Phases A–D:
  - `RecBuildContracts`: callee contract bundle for all 34 callees of `spec_280`.
  - `recBuild_prelude_pwp` (bytes `3..247`)
  - `recBuild_phaseA_pwp` (bytes `249..320`, shared parameter fvars)
  - `recBuild_phaseB_pwp` (bytes `320..587`, motive fvars)
  - `recBuild_phaseC_pwp` (bytes `587..1185`, minor premise fvars)
  - `recBuild_phaseD_pwp` (bytes `1185..1590`, `RecRule` construction)
-/

namespace Proofs.E4InductQuot

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated.All Generated.Vertical

/-- Preserved invariant across all phases of `$chk_build_mutual_recursor`: empty stack
    and `local 5 = a5` (`total_inds = numMotives`). -/
def RecStateOk (a5 : UInt32) (s : ByteState) : Prop :=
  s.stack = [] ∧ s.locals 5 = a5

/-- Callee contract bundle for `$chk_build_mutual_recursor` (`spec_280`, 1,973 B). -/
structure RecBuildContracts (env : ModuleEnv) (envV : VEnv)
    (recMeta : RecDeclMeta) (a5 : UInt32) where
  hNumMotives : recMeta.numMotives = a5.toNat
  hSetError : ∀ c a b g m, Call0Ok env FuncId.set_error [c, a, b] g m (fun _ _ => True)
  hEnvFind : ∀ nm g m, Call1Ok env FuncId.env_find [nm] g m (fun _ _ _ => True)
  hFreshU : ∀ lp len g m, Call1Ok env FuncId.chk_fresh_u_name [lp, len] g m (fun _ _ _ => True)
  hLvlMkParam : ∀ nm g m, Call1Ok env FuncId.level_mk_param [nm] g m (fun _ _ _ => True)
  hAuxAlloc : ∀ n g m, Call1Ok env FuncId.aux_alloc [n] g m (fun _ _ _ => True)
  hAllocParamLvls : ∀ lp len g m, Call1Ok env FuncId.chk_alloc_param_lvls [lp, len] g m (fun _ _ _ => True)
  hWhnf : ∀ e g m, Call1Ok env FuncId.whnf [e] g m (fun _ _ _ => True)
  hExprTag : ∀ e g m, Call1Ok env FuncId.chk_expr_tag [e] g m (fun _ _ _ => True)
  hExprC : ∀ e g m, Call1Ok env FuncId.chk_expr_c [e] g m (fun _ _ _ => True)
  hPushBinder : ∀ e g m, Call1Ok env FuncId.chk_lctx_push_binder [e] g m (fun _ _ _ => True)
  hSpbPush : ∀ v g m, Call1Ok env FuncId.chk_spb_push [v] g m (fun _ _ _ => True)
  hSpbReserve : ∀ n g m, Call1Ok env FuncId.chk_spb_reserve_zeros [n] g m (fun _ _ _ => True)
  hMkFvar : ∀ id g m, Call1Ok env FuncId.expr_mk_fvar [id] g m (fun _ _ _ => True)
  hMkApp : ∀ f a g m, Call1Ok env FuncId.expr_mk_app [f, a] g m (fun _ _ _ => True)
  hMkConst : ∀ n ls len g m, Call1Ok env FuncId.expr_mk_const [n, ls, len] g m (fun _ _ _ => True)
  hMkSort : ∀ l g m, Call1Ok env FuncId.expr_mk_sort [l] g m (fun _ _ _ => True)
  hMkForall : ∀ n d b bi g m, Call1Ok env FuncId.expr_mk_forall [n, d, b, bi] g m (fun _ _ _ => True)
  hInst1 : ∀ b a g m, Call1Ok env FuncId.expr_instantiate1 [b, a] g m (fun _ _ _ => True)
  hAbs1 : ∀ b fv g m, Call1Ok env FuncId.expr_abstract1 [b, fv] g m (fun _ _ _ => True)
  hLctxPush : ∀ n t v bi g m, Call1Ok env FuncId.lctx_push [n, t, v, bi] g m (fun _ _ _ => True)
  hLctxPop : ∀ g m, Call0Ok env FuncId.lctx_pop [] g m (fun _ _ => True)
  hLctxGetType : ∀ fv g m, Call1Ok env FuncId.lctx_get_type [fv] g m (fun _ _ _ => True)
  hInstParamsFvars : ∀ ty p np g m, Call1Ok env FuncId.chk_inst_params_fvars [ty, p, np] g m (fun _ _ _ => True)
  hInstAuxApp : ∀ a b c d g m, Call1Ok env FuncId.chk_inst_aux_app [a, b, c, d] g m (fun _ _ _ => True)
  hAppFvars : ∀ e p n g m, Call1Ok env FuncId.chk_app_fvars [e, p, n] g m (fun _ _ _ => True)
  hAppExprs : ∀ e p n g m, Call1Ok env FuncId.chk_app_exprs [e, p, n] g m (fun _ _ _ => True)
  hUnwindApp : ∀ e g m, Call1Ok env FuncId.chk_unwind_app [e] g m (fun _ _ _ => True)
  hAbsFvars : ∀ e p n isLam doPop g m, Call1Ok env FuncId.chk_abstract_fvars [e, p, n, isLam, doPop] g m (fun _ _ _ => True)
  hFieldRecInd : ∀ t m n p np g mem, Call1Ok env FuncId.chk_field_rec_ind [t, m, n, p, np] g mem (fun _ _ _ => True)
  hBuildRecPrefix : ∀ a b c d e f g1 h i gl mem,
    Call1Ok env FuncId.chk_build_rec_prefix [a, b, c, d, e, f, g1, h, i] gl mem (fun _ _ _ => True)
  hBuildIh : ∀ a b c d e f gl mem,
    Call1Ok env FuncId.chk_build_ih [a, b, c, d, e, f] gl mem (fun _ _ _ => True)
  hDeclAlloc : ∀ g m, Call1Ok env FuncId.chk_decl_alloc [] g m (fun _ _ _ => True)
  hDeclAddr : ∀ id g m, Call1Ok env FuncId.chk_decl_addr [id] g m (fun _ _ _ => True)
  /-- Inserting the constructed `kind = 8` (`Rec`) declaration with `r ≠ 0` establishes
      `Spec.ValidDecl envV recMeta.toVDecl`. -/
  hEnvInsertRec : ∀ id g m,
    Call1Ok env FuncId.env_insert [id] g m (fun r _ _ => r ≠ 0 → ValidDecl envV recMeta.toVDecl)

/-- Real-bytecode `PWP` for Prelude (`recBuildPreludeInstrs`, bytes `3..247`). -/
theorem recBuild_prelude_pwp {env envV recMeta a0 a1 a2 a3 a4 a5 a6 a7 a8}
    (C : RecBuildContracts env envV recMeta a5) (g : Nat → UInt32) (m : ByteMem) :
    PWP env recBuildPreludeInstrs
      ⟨initLocals [a0, a1, a2, a3, a4, a5, a6, a7, a8], g, m, []⟩
      (fun c s' => (c = .ret ∧ s'.stack = [0]) ∨ (c = .normal ∧ RecStateOk a5 s')) := by
  have h5 : initLocals [a0, a1, a2, a3, a4, a5, a6, a7, a8] 5 = a5 := rfl
  generalize initLocals [a0, a1, a2, a3, a4, a5, a6, a7, a8] = l0 at h5 ⊢
  unfold recBuildPreludeInstrs RecStateOk
  pwp_vcg
  refine pwp_call1 (args := [_]) rfl (C.hEnvFind _ _ _) ?_; intro _ _ _ _; pwp_vcg
  · refine pwp_call0 (args := [8, _, 0]) rfl (C.hSetError _ _ _ _ _) ?_; intro _ _ _; pwp_vcg
  · refine pwp_call1 (args := [_, _]) rfl (C.hAllocParamLvls _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
    refine pwp_call1 (args := [_, _]) rfl (C.hAllocParamLvls _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
    · refine pwp_call1 (args := [_]) rfl (C.hAuxAlloc _ _ _) ?_; intro _ _ _ _; pwp_vcg
      exact Or.inr h5
    · exact Or.inr h5
  · refine pwp_call1 (args := [_, _]) rfl (C.hFreshU _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
    refine pwp_call1 (args := [_]) rfl (C.hLvlMkParam _ _ _) ?_; intro _ _ _ _; pwp_vcg
    refine pwp_call1 (args := [_]) rfl (C.hAuxAlloc _ _ _) ?_; intro _ _ _ _; pwp_vcg
    all_goals
      refine pwp_call1 (args := [_, _]) rfl (C.hAllocParamLvls _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
      refine pwp_call1 (args := [_, _]) rfl (C.hAllocParamLvls _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
      · refine pwp_call1 (args := [_]) rfl (C.hAuxAlloc _ _ _) ?_; intro _ _ _ _; pwp_vcg
        exact Or.inr h5
      · exact Or.inr h5

/-- Real-bytecode `PWP` for Phase A (`recBuildPhaseAInstrs`, bytes `249..320`). -/
theorem recBuild_phaseA_pwp {env envV recMeta a5}
    (C : RecBuildContracts env envV recMeta a5) (st : ByteState) (hOk : RecStateOk a5 st) :
    PWP env recBuildPhaseAInstrs st
      (fun c s' => (c = .br 0 ∧ s'.stack = []) ∨ (c = .normal ∧ RecStateOk a5 s')) := by
  rcases st with ⟨l, g, m, stk⟩; rcases hOk with ⟨hS, h5⟩; dsimp only at hS h5; subst hS
  unfold recBuildPhaseAInstrs RecStateOk
  pwp_vcg
  pwp_loop (RecStateOk a5)
  · exact ⟨rfl, by simp [setAt, h5]⟩
  · intro s ⟨hRS, hR5⟩; rcases s with ⟨l1, g1, m1, stk1⟩; dsimp only at hRS hR5; subst hRS
    pwp_vcg
    · pwp_vcg; exact Or.inr hR5
    · refine pwp_call1 (args := [_]) rfl (C.hWhnf _ _ _) ?_; intro _ _ _ _; pwp_vcg
      refine pwp_call1 (args := [_]) rfl (C.hPushBinder _ _ _) ?_; intro _ _ _ _; pwp_vcg
      refine pwp_call1 (args := [_]) rfl (C.hSpbPush _ _ _) ?_; intro _ _ _ _; pwp_vcg
      refine pwp_call1 (args := [_]) rfl (C.hExprC _ _ _) ?_; intro _ _ _ _; pwp_vcg
      refine pwp_call1 (args := [_]) rfl (C.hMkFvar _ _ _) ?_; intro _ _ _ _; pwp_vcg
      refine pwp_call1 (args := [_, _]) rfl (C.hInst1 _ _ _ _) ?_; intro _ _ _ _; pwp_vcg

/-- Real-bytecode `PWP` for Phase B (`recBuildPhaseBInstrs`, bytes `320..587`). -/
theorem recBuild_phaseB_pwp {env envV recMeta a5}
    (C : RecBuildContracts env envV recMeta a5) (st : ByteState) (hOk : RecStateOk a5 st) :
    PWP env recBuildPhaseBInstrs st
      (fun c s' => (c = .br 0 ∧ s'.stack = []) ∨ (c = .normal ∧ RecStateOk a5 s')) := by
  rcases st with ⟨l, g, m, stk⟩; rcases hOk with ⟨hS, h5⟩; dsimp only at hS h5; subst hS
  have hInner : ∀ {Q : CtrlPred} (s0 : ByteState),
      RecStateOk a5 s0 →
      (∀ s', RecStateOk a5 s' → Q (.br 0) s') →
      (∀ s', s'.stack = [] → Q (.br 3) s') →
      PWP env [.loop .empty [
        .localGet 37, .localGet 43, .i32GeU, .brIf 1, .localGet 33, .call FuncId.whnf, .localSet 33,
        .localGet 33, .call FuncId.chk_lctx_push_binder, .localSet 47, .localGet 47,
        .call FuncId.chk_spb_push, .i32Eqz, .ifElse .empty [.br 5] [], .localGet 50, .localGet 47,
        .call FuncId.expr_mk_fvar, .call FuncId.expr_mk_app, .localSet 50, .localGet 33,
        .call FuncId.chk_expr_c, .localGet 47, .call FuncId.expr_mk_fvar,
        .call FuncId.expr_instantiate1, .localSet 33, .localGet 37, .i32Const 1, .i32Add,
        .localSet 37, .br 0]] s0 Q := by
    intro Q s0 h0 hCont hBr
    pwp_loop (RecStateOk a5)
    · exact h0
    · intro s2 ⟨hS2, h52⟩; rcases s2 with ⟨l2, g2, m2, stk2⟩; dsimp only at hS2 h52; subst hS2
      pwp_vcg
      · exact hCont _ ⟨rfl, h52⟩
      · refine pwp_call1 (args := [_]) rfl (C.hWhnf _ _ _) ?_; intro _ _ _ _; pwp_vcg
        refine pwp_call1 (args := [_]) rfl (C.hPushBinder _ _ _) ?_; intro _ _ _ _; pwp_vcg
        refine pwp_call1 (args := [_]) rfl (C.hSpbPush _ _ _) ?_; intro _ _ _ _; pwp_vcg
        · exact hBr _ rfl
        · refine pwp_call1 (args := [_]) rfl (C.hMkFvar _ _ _) ?_; intro _ _ _ _; pwp_vcg
          refine pwp_call1 (args := [_, _]) rfl (C.hMkApp _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
          refine pwp_call1 (args := [_]) rfl (C.hExprC _ _ _) ?_; intro _ _ _ _; pwp_vcg
          refine pwp_call1 (args := [_]) rfl (C.hMkFvar _ _ _) ?_; intro _ _ _ _; pwp_vcg
          refine pwp_call1 (args := [_, _]) rfl (C.hInst1 _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
  unfold recBuildPhaseBInstrs RecStateOk
  pwp_vcg
  refine pwp_call1 (args := [_]) rfl (C.hSpbReserve _ _ _) ?_; intro _ _ _ _; pwp_vcg
  pwp_loop (RecStateOk a5)
  · exact ⟨rfl, by simp [setAt, h5]⟩
  · intro s ⟨hRS, hR5⟩; rcases s with ⟨l1, g1, m1, stk1⟩; dsimp only at hRS hR5; subst hRS
    pwp_vcg
    · pwp_vcg; exact Or.inr hR5
    · refine pwp_call1 (args := [_, _, _]) rfl (C.hInstParamsFvars _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
      all_goals
        try (refine pwp_call1 (args := [_, _, _, 1]) rfl (C.hInstAuxApp _ _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg)
        try (refine pwp_call1 (args := [_, _, _]) rfl (C.hMkConst _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg;
             refine pwp_call1 (args := [_, _, _]) rfl (C.hAppFvars _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg)
        all_goals
          apply hInner
          · exact ⟨rfl, by simp [setAt, hR5]⟩
          · intro s3 ⟨hS3, h53⟩
            rcases s3 with ⟨l3, g3, m3, stk3⟩; dsimp only at hS3 h53 ⊢; subst hS3
            pwp_vcg
            refine pwp_call1 (args := [_]) rfl (C.hMkSort _ _ _) ?_; intro _ _ _ _; pwp_vcg
            refine pwp_call1 (args := [0, _, _, 0]) rfl (C.hMkForall _ _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
            refine pwp_call1 (args := [_, _, _, 0, 1]) rfl (C.hAbsFvars _ _ _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
            refine pwp_call1 (args := [0, _, 0, 1]) rfl (C.hLctxPush _ _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
          · intro s3 hS3; exact Or.inl ⟨rfl, hS3⟩

/-- Real-bytecode `PWP` for Phase C (`recBuildPhaseCInstrs`, bytes `587..1185`). -/
theorem recBuild_phaseC_pwp {env envV recMeta a5}
    (C : RecBuildContracts env envV recMeta a5) (st : ByteState) (hOk : RecStateOk a5 st) :
    PWP env recBuildPhaseCInstrs st
      (fun c s' => (c = .br 0 ∧ s'.stack = []) ∨ (c = .normal ∧ RecStateOk a5 s')) := by
  rcases st with ⟨l, g, m, stk⟩; rcases hOk with ⟨hS, h5⟩; dsimp only at hS h5; subst hS
  have hTailC : ∀ (s0 : ByteState), RecStateOk a5 s0 →
      PWP env (recBuildPhaseCI2Instrs ++ recBuildPhaseCI3Instrs) s0
        (fun c s' =>
          (c = .br 4 ∧ s'.stack = []) ∨ (c = .br 0 ∧ RecStateOk a5 s') ∨
          (c = .normal ∧ RecStateOk a5 s')) := by
    intro s0 ⟨hS0, h50⟩; rcases s0 with ⟨l0, g0, m0, stk0⟩; dsimp only at hS0 h50; subst hS0
    unfold recBuildPhaseCI2Instrs recBuildPhaseCI3Instrs RecStateOk
    simp only [List.cons_append, List.nil_append]
    pwp_vcg
    pwp_loop (RecStateOk a5)
    · exact ⟨rfl, by simp [setAt, h50]⟩
    · intro s3 ⟨hS3, h53⟩; rcases s3 with ⟨l3, g3, m3, stk3⟩; dsimp only at hS3 h53; subst hS3
      pwp_vcg
      refine pwp_call1 (args := [_]) rfl (C.hWhnf _ _ _) ?_; intro _ _ _ _; pwp_vcg
      refine pwp_call1 (args := [_]) rfl (C.hExprTag _ _ _) ?_; intro _ _ _ _; pwp_vcg
      · pwp_vcg
        pwp_loop (RecStateOk a5)
        · exact ⟨rfl, by simp [setAt, h53]⟩
        · intro s4 ⟨hS4, h54⟩; rcases s4 with ⟨l4, g4, m4, stk4⟩; dsimp only at hS4 h54; subst hS4
          pwp_vcg
          · pwp_vcg
            refine pwp_call1 (args := [_]) rfl (C.hUnwindApp _ _ _) ?_; intro _ _ _ _; pwp_vcg
            refine pwp_call1 (args := [_]) rfl (C.hMkFvar _ _ _) ?_; intro _ _ _ _; pwp_vcg
            refine pwp_call1 (args := [_, _, _]) rfl (C.hAppExprs _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
            refine pwp_call1 (args := [_, _]) rfl (C.hMkApp _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
            refine pwp_call1 (args := [_, _, _, 0, 1]) rfl (C.hAbsFvars _ _ _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
            refine pwp_call1 (args := [_, _, _, 0, 1]) rfl (C.hAbsFvars _ _ _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
            refine pwp_call1 (args := [_, _, 0, 0]) rfl (C.hLctxPush _ _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
            exact Or.inr (Or.inl h54)
          · refine pwp_call1 (args := [_]) rfl (C.hLctxGetType _ _ _) ?_; intro _ _ _ _; pwp_vcg
            refine pwp_call1 (args := [_, _, _, _, _]) rfl (C.hFieldRecInd _ _ _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
            refine pwp_call1 (args := [_]) rfl (C.hMkFvar _ _ _) ?_; intro _ _ _ _; pwp_vcg
            refine pwp_call1 (args := [_]) rfl (C.hMkFvar _ _ _) ?_; intro _ _ _ _; pwp_vcg
            refine pwp_call1 (args := [_, _, _, _, _, 0]) rfl (C.hBuildIh _ _ _ _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
            refine pwp_call1 (args := [0, _, 0, 0]) rfl (C.hLctxPush _ _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
            refine pwp_call1 (args := [_]) rfl (C.hSpbPush _ _ _) ?_; intro _ _ _ _; pwp_vcg
      · refine pwp_call1 (args := [_]) rfl (C.hPushBinder _ _ _) ?_; intro _ _ _ _; pwp_vcg
        refine pwp_call1 (args := [_]) rfl (C.hSpbPush _ _ _) ?_; intro _ _ _ _; pwp_vcg
        refine pwp_call1 (args := [_]) rfl (C.hMkFvar _ _ _) ?_; intro _ _ _ _; pwp_vcg
        refine pwp_call1 (args := [_, _]) rfl (C.hMkApp _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
        refine pwp_call1 (args := [_]) rfl (C.hExprC _ _ _) ?_; intro _ _ _ _; pwp_vcg
        refine pwp_call1 (args := [_]) rfl (C.hMkFvar _ _ _) ?_; intro _ _ _ _; pwp_vcg
        refine pwp_call1 (args := [_, _]) rfl (C.hInst1 _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
  unfold recBuildPhaseCInstrs recBuildPhaseCHeadInstrs recBuildPhaseCOuterBody
    recBuildPhaseCOuterPreInstrs recBuildPhaseCOuterPostInstrs recBuildPhaseCInnerBody RecStateOk
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  pwp_vcg
  refine pwp_call1 (args := [_]) rfl (C.hSpbReserve _ _ _) ?_; intro _ _ _ _; pwp_vcg
  pwp_loop (RecStateOk a5)
  · exact ⟨rfl, by simp [setAt, h5]⟩
  · intro s ⟨hRS, hR5⟩; rcases s with ⟨l1, g1, m1, stk1⟩; dsimp only at hRS hR5; subst hRS
    pwp_vcg
    · pwp_vcg; exact Or.inr hR5
    · pwp_loop (RecStateOk a5)
      · exact ⟨rfl, by simp [setAt, hR5]⟩
      · intro s2 ⟨hS2, h52⟩; rcases s2 with ⟨l2, g2, m2, stk2⟩; dsimp only at hS2 h52; subst hS2
        refine pwp_seq (is1 := recBuildPhaseCI1Instrs) ?_
        have hI1 : PWP env recBuildPhaseCI1Instrs ⟨l2, g2, m2, []⟩
            (fun c s' => (c = .br 1 ∧ RecStateOk a5 s') ∨ (c = .normal ∧ RecStateOk a5 s')) := by
          unfold recBuildPhaseCI1Instrs RecStateOk
          pwp_vcg
          · exact Or.inl h52
          · refine pwp_call1 (args := [_, _, _]) rfl (C.hInstParamsFvars _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
            · refine pwp_call1 (args := [_, _, _]) rfl (C.hMkConst _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
              refine pwp_call1 (args := [_, _, _, 1]) rfl (C.hInstAuxApp _ _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
              refine pwp_call1 (args := [_]) rfl (C.hUnwindApp _ _ _) ?_; intro _ _ _ _; pwp_vcg
              refine pwp_call1 (args := [_, _, _]) rfl (C.hAppExprs _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
              exact Or.inr h52
            · refine pwp_call1 (args := [_, _, _]) rfl (C.hMkConst _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
              refine pwp_call1 (args := [_, _, _]) rfl (C.hAppFvars _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
              exact Or.inr h52
        refine pwp_conseq hI1 ?_
        rintro cI1 sI1 (⟨rfl, hOk1⟩ | ⟨rfl, hOk1⟩)
        · rcases sI1 with ⟨lI, gI, mI, stkI⟩; rcases hOk1 with ⟨hSI, h5I⟩; dsimp only at hSI h5I ⊢; subst hSI
          pwp_vcg
        · refine pwp_conseq (hTailC sI1 hOk1) ?_
          rintro cI2 sI2 (⟨rfl, hS2'⟩ | ⟨rfl, hOk2⟩ | ⟨rfl, hOk2⟩)
          · exact Or.inl ⟨rfl, hS2'⟩
          · exact hOk2
          · rcases sI2 with ⟨lI, gI, mI, stkI⟩; rcases hOk2 with ⟨hSI, h5I⟩; dsimp only at hSI h5I ⊢; subst hSI
            pwp_vcg; pwp_vcg

/-- Real-bytecode `PWP` for Phase D (`recBuildPhaseDInstrs`, bytes `1185..1590`). -/
theorem recBuild_phaseD_pwp {env envV recMeta a5}
    (C : RecBuildContracts env envV recMeta a5) (st : ByteState) (hOk : RecStateOk a5 st) :
    PWP env recBuildPhaseDInstrs st
      (fun c s' => (c = .br 0 ∧ s'.stack = []) ∨ (c = .normal ∧ RecStateOk a5 s')) := by
  rcases st with ⟨l, g, m, stk⟩; rcases hOk with ⟨hS, h5⟩; dsimp only at hS h5; subst hS
  unfold recBuildPhaseDInstrs recBuildPhaseDHeadInstrs recBuildPhaseDLoopBody
    recBuildPhaseD1Instrs recBuildPhaseD2Instrs recBuildPhaseD3Instrs RecStateOk
  simp only [List.cons_append, List.nil_append]
  pwp_vcg
  pwp_loop (RecStateOk a5)
  · exact ⟨rfl, by simp [setAt, h5]⟩
  · intro s ⟨hRS, hR5⟩; rcases s with ⟨l1, g1, m1, stk1⟩; dsimp only at hRS hR5; subst hRS
    pwp_vcg
    · pwp_vcg; exact Or.inr hR5
    · refine pwp_call1 (args := [_, _, _]) rfl (C.hInstParamsFvars _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
      refine pwp_call1 (args := [_]) rfl (C.hMkFvar _ _ _) ?_; intro _ _ _ _; pwp_vcg
      pwp_loop (RecStateOk a5)
      · exact ⟨rfl, by simp [setAt, hR5]⟩
      · intro s2 ⟨hS2, h52⟩; rcases s2 with ⟨l2, g2, m2, stk2⟩; dsimp only at hS2 h52; subst hS2
        pwp_vcg
        refine pwp_call1 (args := [_]) rfl (C.hWhnf _ _ _) ?_; intro _ _ _ _; pwp_vcg
        refine pwp_call1 (args := [_]) rfl (C.hExprTag _ _ _) ?_; intro _ _ _ _; pwp_vcg
        · pwp_vcg
          pwp_loop (RecStateOk a5)
          · exact ⟨rfl, by simp [setAt, h52]⟩
          · intro s3 ⟨hS3, h53⟩; rcases s3 with ⟨l3, g3, m3, stk3⟩; dsimp only at hS3 h53; subst hS3
            pwp_vcg
            · pwp_vcg
              refine pwp_call1 (args := [_, _, _, 1, 1]) rfl (C.hAbsFvars _ _ _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
              refine pwp_call1 (args := [_, _, _, 1, 0]) rfl (C.hAbsFvars _ _ _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
              refine pwp_call1 (args := [_, _, _, 1, 0]) rfl (C.hAbsFvars _ _ _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
              refine pwp_call1 (args := [_, _, _, 1, 0]) rfl (C.hAbsFvars _ _ _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
            · refine pwp_call1 (args := [_]) rfl (C.hLctxGetType _ _ _) ?_; intro _ _ _ _; pwp_vcg
              refine pwp_call1 (args := [_, _, _, _, _]) rfl (C.hFieldRecInd _ _ _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
              refine pwp_call1 (args := [_, _, _, _, _, _, _, _, _]) rfl (C.hBuildRecPrefix _ _ _ _ _ _ _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
              refine pwp_call1 (args := [_]) rfl (C.hMkFvar _ _ _) ?_; intro _ _ _ _; pwp_vcg
              refine pwp_call1 (args := [_, _, _, _, _, 1]) rfl (C.hBuildIh _ _ _ _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
              refine pwp_call1 (args := [_, _]) rfl (C.hMkApp _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
        · refine pwp_call1 (args := [_]) rfl (C.hPushBinder _ _ _) ?_; intro _ _ _ _; pwp_vcg
          refine pwp_call1 (args := [_]) rfl (C.hSpbPush _ _ _) ?_; intro _ _ _ _; pwp_vcg
          refine pwp_call1 (args := [_]) rfl (C.hMkFvar _ _ _) ?_; intro _ _ _ _; pwp_vcg
          refine pwp_call1 (args := [_, _]) rfl (C.hMkApp _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
          refine pwp_call1 (args := [_]) rfl (C.hExprC _ _ _) ?_; intro _ _ _ _; pwp_vcg
          refine pwp_call1 (args := [_]) rfl (C.hMkFvar _ _ _) ?_; intro _ _ _ _; pwp_vcg
          refine pwp_call1 (args := [_, _]) rfl (C.hInst1 _ _ _ _) ?_; intro _ _ _ _; pwp_vcg

end Proofs.E4InductQuot
