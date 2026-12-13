import Kernel
import Spec.TypeTheory
import Wasm.Hoare
import Wasm.VCG
import Proofs.E4InductQuot.MutualDecode
import Proofs.E4InductQuot.RecursorRules

/-!
  `Proofs.E4InductQuot.MutualPhaseAB` — Real-Bytecode `PWP` Soundness for
  `$add_mutual_inductive` (`spec_281`) Prelude, Phase A (Inductive Type Validation &
  Parameter Matching), and Phase B (Provisional `kind = 6` `Induct` Registration).

  Every theorem targets the exact decoded instruction lists from `MutualDecode.lean`
  (`mutualPreludeInstrs`, `mutualPhaseAInstrs`, `mutualPhaseBInstrs`) using `pwp_vcg`,
  `pwp_loop`, and `pwp_seq` with zero custom axioms and default heartbeat limits.
-/

namespace Proofs.E4InductQuot

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated.All Generated.Vertical

-- =============================================================================
-- 1. Uniform `PWP` Callee Contract Wrappers (`Call1Ok`, `Call0Ok`)
-- =============================================================================

/-- A 1-result callee contract on `ModuleEnv` in terms of `PWP`. -/
def Call1Ok (env : ModuleEnv) (fidx : Nat) (args : List UInt32)
    (g : Nat → UInt32) (m : ByteMem)
    (Post : UInt32 → (Nat → UInt32) → ByteMem → Prop) : Prop :=
  ∃ spec body, env fidx = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
    spec.numParams = args.length ∧ spec.numResults = 1 ∧
    PWP env body.instrs ⟨initLocals args, g, m, []⟩
      (FuncPost (fun st' => ∃ r, st'.stack = [r] ∧ Post r st'.globals st'.mem))

/-- A 0-result callee contract on `ModuleEnv` in terms of `PWP`. -/
def Call0Ok (env : ModuleEnv) (fidx : Nat) (args : List UInt32)
    (g : Nat → UInt32) (m : ByteMem)
    (Post : (Nat → UInt32) → ByteMem → Prop) : Prop :=
  ∃ spec body, env fidx = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
    spec.numParams = args.length ∧ spec.numResults = 0 ∧
    PWP env body.instrs ⟨initLocals args, g, m, []⟩
      (FuncPost (fun st' => st'.stack = [] ∧ Post st'.globals st'.mem))

/-- Single-line `PWP` rule for calling a 1-result callee via `Call1Ok`. -/
theorem pwp_call1 {env fidx is locals globals mem stack args callerStack Post Q}
    (hpop : popArgs args.length stack = some (args, callerStack))
    (hc : Call1Ok env fidx args globals mem Post)
    (hcont : ∀ r g1 m1, Post r g1 m1 →
      PWP env is ⟨locals, g1, m1, r :: callerStack⟩ Q) :
    PWP env (.call fidx :: is) ⟨locals, globals, mem, stack⟩ Q := by
  obtain ⟨spec, body, henv, hdec, hnp, hnr, hbody⟩ := hc
  rw [← hnp] at hpop
  exact pwp_call henv hdec hpop hbody fun st1 ⟨r, hstk, hp⟩ rv htr => by
    rw [hnr, hstk] at htr
    simp only [takeResults_one_cons, Option.some.injEq] at htr
    subst htr; exact hcont r st1.globals st1.mem hp

/-- Single-line `PWP` rule for calling a 0-result callee via `Call0Ok`. -/
theorem pwp_call0 {env fidx is locals globals mem stack args callerStack Post Q}
    (hpop : popArgs args.length stack = some (args, callerStack))
    (hc : Call0Ok env fidx args globals mem Post)
    (hcont : ∀ g1 m1, Post g1 m1 →
      PWP env is ⟨locals, g1, m1, callerStack⟩ Q) :
    PWP env (.call fidx :: is) ⟨locals, globals, mem, stack⟩ Q := by
  obtain ⟨spec, body, henv, hdec, hnp, hnr, hbody⟩ := hc
  rw [← hnp] at hpop
  exact pwp_call henv hdec hpop hbody fun st1 ⟨hstk, hp⟩ rv htr => by
    rw [hnr] at htr
    rw [takeResults_zero_eq htr]
    exact hcont st1.globals st1.mem hp

/-- Single-instruction `pwp_seq` wrapper for `i :: is2`. -/
theorem pwp_cons_seq {env i is2 st} {Q : CtrlPred}
    (h : PWP env [i] st (fun c st1 =>
      match c with
      | .normal => PWP env is2 st1 Q
      | .br d => Q (.br d) st1
      | .ret => Q .ret st1)) :
    PWP env (i :: is2) st Q :=
  pwp_seq (is1 := [i]) (is2 := is2) h

-- =============================================================================
-- 2. Mutual Inductive Block Entry Specification & Phase A/B Contracts
-- =============================================================================

/-- Logical specification of the `k`-th inductive type in a mutual inductive block. -/
structure InductBlockEntry where
  indName    : VName
  indTy      : VExpr
  indLvl     : VLevel
  numIndices : Nat
  ctors      : List (VName × VExpr × Nat)
  recMeta    : RecDeclMeta

/-- Preserved parameter locals (`0..5`) with empty stack. -/
def ParamsPreserved (lpOff lpLen numParams indsOff numInds isRec : UInt32) (s : ByteState) : Prop :=
  s.stack = [] ∧ s.locals 0 = lpOff ∧ s.locals 1 = lpLen ∧ s.locals 2 = numParams ∧
  s.locals 3 = indsOff ∧ s.locals 4 = numInds ∧ s.locals 5 = isRec

/-- Callee contracts for Prelude, Phase A, and Phase B of `$add_mutual_inductive` (`spec_281`). -/
structure MutualABContracts (env : ModuleEnv) (envV : VEnv) (lparams : List VName)
    (numParamsN : Nat) (indSpec : Nat → InductBlockEntry)
    (lpOff lpLen indsOff numInds : UInt32) where
  hSetError : ∀ code a b g m, Call0Ok env FuncId.set_error [code, a, b] g m (fun _ _ => True)
  hLparamsUnique : ∀ g m,
    Call1Ok env FuncId.chk_lparams_unique [lpOff, lpLen] g m
      (fun r _ _ => r ≠ 0 → lparams.Nodup)
  hValIndDecl : ∀ (k : Nat) indName indTy g m,
    k < numInds.toNat →
    Call1Ok env FuncId.chk_validate_type_decl [indName, indTy, lpOff, lpLen] g m
      (fun r _ _ => r ≠ 0 → lparams.Nodup →
        ValidDecl envV (.induct (indSpec k).indName lparams (indSpec k).indTy
          numParamsN (indSpec k).numIndices))
  hWhnf : ∀ e g m, Call1Ok env FuncId.whnf [e] g m (fun _ _ _ => True)
  hExprTag : ∀ e g m, Call1Ok env FuncId.chk_expr_tag [e] g m (fun _ _ _ => True)
  hExprA : ∀ e g m, Call1Ok env FuncId.chk_expr_a [e] g m (fun _ _ _ => True)
  hExprB : ∀ e g m, Call1Ok env FuncId.chk_expr_b [e] g m (fun _ _ _ => True)
  hExprC : ∀ e g m, Call1Ok env FuncId.chk_expr_c [e] g m (fun _ _ _ => True)
  hPushBinder : ∀ e g m, Call1Ok env FuncId.chk_lctx_push_binder [e] g m (fun _ _ _ => True)
  hMkFvar : ∀ id g m, Call1Ok env FuncId.expr_mk_fvar [id] g m (fun _ _ _ => True)
  hInst1 : ∀ b a g m, Call1Ok env FuncId.expr_instantiate1 [b, a] g m (fun _ _ _ => True)
  hLvlNonzero : ∀ l g m, Call1Ok env FuncId.level_is_nonzero [l] g m (fun _ _ _ => True)
  hMkName : ∀ base w0 w1 len g m,
    Call1Ok env FuncId.chk_mk_name_u32x2 [base, w0, w1, len] g m (fun _ _ _ => True)
  hDefEq : ∀ a b g m, Call1Ok env FuncId.is_def_eq [a, b] g m (fun _ _ _ => True)
  hDeclAlloc : ∀ g m, Call1Ok env FuncId.chk_decl_alloc [] g m (fun _ _ _ => True)
  hDeclAddr : ∀ id g m, Call1Ok env FuncId.chk_decl_addr [id] g m (fun _ _ _ => True)
  hEnvInsert : ∀ id g m, Call1Ok env FuncId.env_insert [id] g m (fun _ _ _ => True)
  hBumpEpoch : ∀ g m, Call0Ok env FuncId.bump_cache_epoch [] g m (fun _ _ => True)

-- =============================================================================
-- 3. Phase 0 (Prelude, bytes `3..126`) `PWP` Soundness
-- =============================================================================

/-- Postcondition after `mutualPreludeInstrs`: either early `.ret` with `[0]`, or
    `.normal` with `1 ≤ numInds ≤ 64`, `lparams.Nodup`, and preserved parameter locals. -/
def MutualPreludePost (lparams : List VName) (lpOff lpLen numParams indsOff numInds isRec : UInt32)
    (ctrl : Control) (st : ByteState) : Prop :=
  (ctrl = .ret ∧ st.stack = [0]) ∨
  (ctrl = .normal ∧ 1 ≤ numInds.toNat ∧ numInds.toNat ≤ 64 ∧ lparams.Nodup ∧
   ParamsPreserved lpOff lpLen numParams indsOff numInds isRec st)

/-- **Real-Bytecode `PWP` for `$add_mutual_inductive` Prelude (`mutualPreludeInstrs`, bytes `3..126`)**. -/
theorem mutual_prelude_pwp {env : ModuleEnv} {envV : VEnv} {lparams : List VName}
    {numParamsN : Nat} {indSpec : Nat → InductBlockEntry}
    {lpOff lpLen numParams indsOff numInds isRec : UInt32}
    (C : MutualABContracts env envV lparams numParamsN indSpec lpOff lpLen indsOff numInds)
    (g : Nat → UInt32) (m : ByteMem) :
    PWP env mutualPreludeInstrs
      ⟨initLocals [lpOff, lpLen, numParams, indsOff, numInds, isRec], g, m, []⟩
      (MutualPreludePost lparams lpOff lpLen numParams indsOff numInds isRec) := by
  unfold mutualPreludeInstrs MutualPreludePost ParamsPreserved
  pwp_vcg
  · refine pwp_call0 (args := [9, numInds, 0]) rfl (C.hSetError _ _ _ _ _) ?_
    intro g1 m1 _; pwp_vcg
  · rename_i hbounds
    have hnumGe1 : 1 ≤ numInds.toNat := by
      have hne : numInds ≠ 0 := by
        intro h0; subst h0
        simp only [beq_self_eq_true, Bool.true_or] at hbounds
        exact absurd hbounds (by decide)
      have : numInds.toNat ≠ 0 := fun hz => hne (UInt32.toNat_inj.mp hz)
      omega
    have hnumLe64 : numInds.toNat ≤ 64 := by
      if hle : numInds.toNat ≤ 64 then exact hle
      else
        have hgtU : (64 : UInt32) < numInds := by show (64 : Nat) < numInds.toNat; omega
        have hdec : decide ((64 : UInt32) < numInds) = true := decide_eq_true hgtU
        simp only [hdec, Bool.or_true] at hbounds
        exact absurd hbounds (by decide)
    refine pwp_call1 (args := [lpOff, lpLen]) rfl (C.hLparamsUnique g m) ?_
    intro r g1 m1 huniq
    have h0 : initLocals [lpOff, lpLen, numParams, indsOff, numInds, isRec] 0 = lpOff := rfl
    have h1 : initLocals [lpOff, lpLen, numParams, indsOff, numInds, isRec] 1 = lpLen := rfl
    have h2 : initLocals [lpOff, lpLen, numParams, indsOff, numInds, isRec] 2 = numParams := rfl
    have h3 : initLocals [lpOff, lpLen, numParams, indsOff, numInds, isRec] 3 = indsOff := rfl
    have h4 : initLocals [lpOff, lpLen, numParams, indsOff, numInds, isRec] 4 = numInds := rfl
    have h5 : initLocals [lpOff, lpLen, numParams, indsOff, numInds, isRec] 5 = isRec := rfl
    generalize initLocals [lpOff, lpLen, numParams, indsOff, numInds, isRec] = l0 at h0 h1 h2 h3 h4 h5 ⊢
    pwp_step; pwp_step
    · pwp_vcg
    · rename_i hrNe
      have hrNe0 : r ≠ 0 := fun h0 => by subst h0; exact absurd hrNe (by decide)
      have hnodup : lparams.Nodup := huniq hrNe0
      pwp_step; pwp_step; pwp_step; pwp_step; pwp_step; pwp_step; pwp_step
      pwp_step; pwp_step; pwp_step; pwp_step; pwp_step; pwp_step; pwp_step
      pwp_step; pwp_step; pwp_step; pwp_step; pwp_step; pwp_step; pwp_step
      · pwp_step; pwp_step; pwp_step
        simp only [h4]
        refine pwp_call0 (args := [13, numInds, 0]) rfl (C.hSetError _ _ _ _ _) ?_
        intro g2 m2 _; pwp_vcg
      · pwp_step; pwp_step; pwp_step; pwp_step; pwp_step; pwp_step; pwp_step
        pwp_step; pwp_step; pwp_step; pwp_step; pwp_step; pwp_step; pwp_step
        pwp_step; pwp_step; pwp_step
        exact Or.inr ⟨rfl, hnumGe1, hnumLe64, hnodup, rfl,
          by simp [setAt, h0], by simp [setAt, h1], by simp [setAt, h2],
          by simp [setAt, h3], by simp [setAt, h4], by simp [setAt, h5]⟩

-- =============================================================================
-- 4. Phase A Helpers & Full Phase A `PWP` (bytes `128..580`)
-- =============================================================================

/-- Standalone `PWP` for the inner `$it_lp` telescope loop inside Phase A. -/
private theorem phaseA_it_loop_pwp {env : ModuleEnv} {envV : VEnv} {lparams : List VName}
    {numParamsN : Nat} {indSpec : Nat → InductBlockEntry}
    {lpOff lpLen numParams indsOff numInds isRec kVal : UInt32}
    (C : MutualABContracts env envV lparams numParamsN indSpec lpOff lpLen indsOff numInds)
    (st : ByteState)
    (hP : ParamsPreserved lpOff lpLen numParams indsOff numInds isRec st) (hk : st.locals 11 = kVal) :
    PWP env
      [.loop .empty [
        .localGet 23, .call FuncId.whnf, .localSet 23,
        .localGet 23, .call FuncId.chk_expr_tag, .i32Const 6, .i32Ne, .brIf 1,
        .localGet 23, .call FuncId.chk_lctx_push_binder, .localSet 41,
        .localGet 41, .i32Eqz, .ifElse .empty [.br 5] [],
        .localGet 23, .call FuncId.chk_expr_c, .localGet 41, .call FuncId.expr_mk_fvar,
        .call FuncId.expr_instantiate1, .localSet 23,
        .localGet 25, .i32Const 1, .i32Add, .localSet 25, .br 0]]
      st
      (fun ctrl s' => (ctrl = .br 3 ∧ s'.stack = []) ∨
        (ctrl = .br 0 ∧ ParamsPreserved lpOff lpLen numParams indsOff numInds isRec s' ∧
         s'.locals 11 = kVal)) := by
  let Inv : ByteState → Prop := fun s =>
    ParamsPreserved lpOff lpLen numParams indsOff numInds isRec s ∧ s.locals 11 = kVal
  pwp_loop Inv
  · exact ⟨hP, hk⟩
  · intro s ⟨⟨hStk, h0, h1, h2, h3, h4, h5⟩, hkS⟩
    rcases s with ⟨l, g, m, stk⟩; dsimp only at hStk h0 h1 h2 h3 h4 h5 hkS; subst hStk
    pwp_vcg
    refine pwp_call1 (args := [_]) rfl (C.hWhnf _ _ _) ?_; intro cur1 g1 m1 _
    pwp_vcg
    refine pwp_call1 (args := [_]) rfl (C.hExprTag _ _ _) ?_; intro tag1 g2 m2 _
    pwp_vcg
    · exact Or.inr ⟨⟨rfl, by simp [setAt, h0], by simp [setAt, h1], by simp [setAt, h2],
        by simp [setAt, h3], by simp [setAt, h4], by simp [setAt, h5]⟩, by simp [hkS]⟩
    · refine pwp_call1 (args := [_]) rfl (C.hPushBinder _ _ _) ?_; intro fv g3 m3 _
      pwp_vcg
      refine pwp_call1 (args := [_]) rfl (C.hExprC _ _ _) ?_; intro cc g4 m4 _
      pwp_vcg
      refine pwp_call1 (args := [_]) rfl (C.hMkFvar _ _ _) ?_; intro fve g5 m5 _
      pwp_vcg
      refine pwp_call1 (args := [_, _]) rfl (C.hInst1 _ _ _ _) ?_; intro nxt g6 m6 _
      pwp_vcg

/-- Standalone `PWP` for the inner `$pm_lp` parameter-matching loop inside Phase A. -/
private theorem phaseA_pm_loop_pwp {env : ModuleEnv} {envV : VEnv} {lparams : List VName}
    {numParamsN : Nat} {indSpec : Nat → InductBlockEntry}
    {lpOff lpLen numParams indsOff numInds isRec kVal : UInt32}
    (C : MutualABContracts env envV lparams numParamsN indSpec lpOff lpLen indsOff numInds)
    (st : ByteState)
    (hP : ParamsPreserved lpOff lpLen numParams indsOff numInds isRec st) (hk : st.locals 11 = kVal) :
    PWP env
      [.loop .empty [
        .localGet 13, .localGet 2, .i32GeU, .brIf 1,
        .localGet 24, .call FuncId.whnf, .localSet 24,
        .localGet 23, .call FuncId.whnf, .localSet 23,
        .localGet 24, .call FuncId.chk_expr_b, .localGet 23, .call FuncId.chk_expr_b,
        .call FuncId.is_def_eq, .i32Eqz,
        .ifElse .empty [.i32Const 9, .localGet 17, .localGet 13, .call FuncId.set_error, .br 6] [],
        .localGet 24, .call FuncId.chk_lctx_push_binder, .localSet 41,
        .localGet 41, .i32Eqz, .ifElse .empty [.br 6] [],
        .localGet 41, .call FuncId.expr_mk_fvar, .localSet 43,
        .localGet 24, .call FuncId.chk_expr_c, .localGet 43, .call FuncId.expr_instantiate1, .localSet 24,
        .localGet 23, .call FuncId.chk_expr_c, .localGet 43, .call FuncId.expr_instantiate1, .localSet 23,
        .localGet 13, .i32Const 1, .i32Add, .localSet 13, .br 0]]
      st
      (fun ctrl s' => (ctrl = .br 4 ∧ s'.stack = []) ∨
        (ctrl = .br 0 ∧ ParamsPreserved lpOff lpLen numParams indsOff numInds isRec s' ∧
         s'.locals 11 = kVal)) := by
  let Inv : ByteState → Prop := fun s =>
    ParamsPreserved lpOff lpLen numParams indsOff numInds isRec s ∧ s.locals 11 = kVal
  pwp_loop Inv
  · exact ⟨hP, hk⟩
  · intro s ⟨⟨hStk, h0, h1, h2, h3, h4, h5⟩, hkS⟩
    rcases s with ⟨l, g, m, stk⟩; dsimp only at hStk h0 h1 h2 h3 h4 h5 hkS; subst hStk
    pwp_vcg
    · exact Or.inr ⟨⟨rfl, h0, h1, h2, h3, h4, h5⟩, hkS⟩
    · refine pwp_call1 (args := [_]) rfl (C.hWhnf _ _ _) ?_; intro c0 g1 m1 _
      pwp_vcg
      refine pwp_call1 (args := [_]) rfl (C.hWhnf _ _ _) ?_; intro c1 g2 m2 _
      pwp_vcg
      refine pwp_call1 (args := [_]) rfl (C.hExprB _ _ _) ?_; intro b0 g3 m3 _
      pwp_vcg
      refine pwp_call1 (args := [_]) rfl (C.hExprB _ _ _) ?_; intro b1 g4 m4 _
      pwp_vcg
      refine pwp_call1 (args := [_, _]) rfl (C.hDefEq _ _ _ _) ?_; intro eqR g5 m5 _
      pwp_vcg
      · refine pwp_call0 (args := [_, _, _]) rfl (C.hSetError _ _ _ _ _) ?_
        intro g6 m6 _; pwp_vcg
      · refine pwp_call1 (args := [_]) rfl (C.hPushBinder _ _ _) ?_; intro fv g6 m6 _
        pwp_vcg
        refine pwp_call1 (args := [_]) rfl (C.hMkFvar _ _ _) ?_; intro fve g7 m7 _
        pwp_vcg
        refine pwp_call1 (args := [_]) rfl (C.hExprC _ _ _) ?_; intro cc0 g8 m8 _
        pwp_vcg
        refine pwp_call1 (args := [_, _]) rfl (C.hInst1 _ _ _ _) ?_; intro ic0 g9 m9 _
        pwp_vcg
        refine pwp_call1 (args := [_]) rfl (C.hExprC _ _ _) ?_; intro cc1 g10 m10 _
        pwp_vcg
        refine pwp_call1 (args := [_, _]) rfl (C.hInst1 _ _ _ _) ?_; intro ic1 g11 m11 _
        pwp_vcg

/-- Standalone `PWP` for the post-`level_is_nonzero` tail of `$val_lp` (`chk_mk_name_u32x2`
    + `meta[k]` fill/stores + `$pm_lp` + `k := k + 1`). -/
private theorem phaseA_tail_pwp {env : ModuleEnv} {envV : VEnv} {lparams : List VName}
    {numParamsN : Nat} {indSpec : Nat → InductBlockEntry}
    {lpOff lpLen numParams indsOff numInds isRec kVal : UInt32}
    (C : MutualABContracts env envV lparams numParamsN indSpec lpOff lpLen indsOff numInds)
    {l g : Nat → UInt32} {m : ByteMem} {a0 a1 a2 a3 : UInt32}
    (h0 : l 0 = lpOff) (h1 : l 1 = lpLen) (h2 : l 2 = numParams)
    (h3 : l 3 = indsOff) (h4 : l 4 = numInds) (h5 : l 5 = isRec) (hk : l 11 = kVal) :
    PWP env
      [.call FuncId.chk_mk_name_u32x2, .localSet 21,
       .localGet 21, .i32Eqz, .ifElse .empty [.br 3] [],
       .localGet 16, .i32Const 0, .i32Const 64, .memoryFill,
       .localGet 16, .localGet 17, .i32Store 2 0, .localGet 16, .localGet 26, .i32Store 2 4,
       .localGet 16, .localGet 27, .i32Store 2 8, .localGet 16, .localGet 31, .i32Store 2 24,
       .localGet 16, .localGet 21, .i32Store 2 28, .localGet 16, .localGet 18, .i32Store 2 32,
       .localGet 16, .localGet 19, .i32Store 2 36, .localGet 16, .localGet 20, .i32Store 2 40,
       .localGet 31, .localGet 20, .i32Add, .localSet 31,
       .localGet 11, .i32Const 0, .i32Ne, .localGet 2, .i32Const 0, .i32Ne, .i32And,
       .ifElse .empty [
         .localGet 3, .i32Load 2 4, .localSet 24, .localGet 18, .localSet 23, .i32Const 0, .localSet 13,
         .block .empty [.loop .empty [
           .localGet 13, .localGet 2, .i32GeU, .brIf 1,
           .localGet 24, .call FuncId.whnf, .localSet 24, .localGet 23, .call FuncId.whnf, .localSet 23,
           .localGet 24, .call FuncId.chk_expr_b, .localGet 23, .call FuncId.chk_expr_b,
           .call FuncId.is_def_eq, .i32Eqz,
           .ifElse .empty [.i32Const 9, .localGet 17, .localGet 13, .call FuncId.set_error, .br 6] [],
           .localGet 24, .call FuncId.chk_lctx_push_binder, .localSet 41,
           .localGet 41, .i32Eqz, .ifElse .empty [.br 6] [],
           .localGet 41, .call FuncId.expr_mk_fvar, .localSet 43,
           .localGet 24, .call FuncId.chk_expr_c, .localGet 43, .call FuncId.expr_instantiate1, .localSet 24,
           .localGet 23, .call FuncId.chk_expr_c, .localGet 43, .call FuncId.expr_instantiate1, .localSet 23,
           .localGet 13, .i32Const 1, .i32Add, .localSet 13, .br 0]],
         .localGet 7, .globalSet 6] [],
       .localGet 11, .i32Const 1, .i32Add, .localSet 11, .br 0]
      ⟨l, g, m, [a3, a2, a1, a0]⟩
      (fun ctrl s' => (ctrl = .br 2 ∧ s'.stack = []) ∨
        (ctrl = .br 0 ∧ ParamsPreserved lpOff lpLen numParams indsOff numInds isRec s' ∧
         s'.locals 11 = kVal + 1)) := by
  refine pwp_call1 (args := [a0, a1, a2, a3]) rfl (C.hMkName _ _ _ _ _ _) ?_; intro recN g1 m1 _
  pwp_vcg
  · -- Branch: `k != 0 && num_params != 0` -> run `$pm_lp` via `phaseA_pm_loop_pwp`
    refine pwp_conseq (phaseA_pm_loop_pwp (numParams := numParams) (isRec := isRec) (kVal := kVal) C _
      ⟨rfl, by simp [setAt, h0], by simp [setAt, h1], by simp [setAt, h2],
       by simp [setAt, h3], by simp [setAt, h4], by simp [setAt, h5]⟩ (by simp [setAt, hk])) ?_
    rintro c s1 (⟨rfl, hS1⟩ | ⟨rfl, ⟨hS1, hp0, hp1, hp2, hp3, hp4, hp5⟩, hpk⟩)
    · dsimp only; exact Or.inl ⟨rfl, hS1⟩
    · dsimp only; rcases s1 with ⟨l1, g2, m2, stk1⟩; dsimp only at hS1 hp0 hp1 hp2 hp3 hp4 hp5 hpk; subst hS1
      pwp_vcg
      exact Or.inr ⟨⟨rfl, by simp [setAt, hp0], by simp [setAt, hp1], by simp [setAt, hp2],
        by simp [setAt, hp3], by simp [setAt, hp4], by simp [setAt, hp5]⟩, by simp [hpk]⟩
  · -- Branch: skipped `$pm_lp`
    exact Or.inr ⟨⟨rfl, by simp [setAt, h0], by simp [setAt, h1], by simp [setAt, h2],
      by simp [setAt, h3], by simp [setAt, h4], by simp [setAt, h5]⟩, by simp [hk]⟩

/-- Postcondition after Phase A: either `.br 0` (to rollback) or `.normal` with
    `ValidDecl envV (.induct ...)` established for EVERY `k < numInds.toNat`! -/
def MutualPhaseAPost (envV : VEnv) (lparams : List VName) (numParamsN : Nat)
    (indSpec : Nat → InductBlockEntry)
    (lpOff lpLen numParams indsOff numInds isRec : UInt32)
    (ctrl : Control) (st : ByteState) : Prop :=
  (ctrl = .br 0 ∧ st.stack = []) ∨
  (ctrl = .normal ∧ ParamsPreserved lpOff lpLen numParams indsOff numInds isRec st ∧
   ∀ k, k < numInds.toNat →
     ValidDecl envV (.induct (indSpec k).indName lparams (indSpec k).indTy
       numParamsN (indSpec k).numIndices))

/-- **Real-Bytecode `PWP` for Phase A (`mutualPhaseAInstrs`, bytes `128..580`)**:
    Validates every inductive type `k < numInds` via `$chk_validate_type_decl`,
    walks the inductive telescope (`$it_lp`), checks `Sort(ind_lvl)` & `total_binders ≥ num_params`,
    populates `meta[k]`, and checks parameter matching (`$pm_lp`). -/
theorem mutual_phaseA_pwp {env : ModuleEnv} {envV : VEnv} {lparams : List VName}
    {numParamsN : Nat} {indSpec : Nat → InductBlockEntry}
    {lpOff lpLen numParams indsOff numInds isRec : UInt32}
    (C : MutualABContracts env envV lparams numParamsN indSpec lpOff lpLen indsOff numInds)
    (hnodup : lparams.Nodup) (st : ByteState)
    (hP : ParamsPreserved lpOff lpLen numParams indsOff numInds isRec st) :
    PWP env mutualPhaseAInstrs st
      (MutualPhaseAPost envV lparams numParamsN indSpec lpOff lpLen numParams indsOff numInds isRec) := by
  rcases st with ⟨locs, gls, mem, stk⟩; rcases hP with ⟨hstk, hl0, hl1, hl2, hl3, hl4, hl5⟩
  dsimp only at hstk hl0 hl1 hl2 hl3 hl4 hl5; subst hstk
  unfold mutualPhaseAInstrs MutualPhaseAPost
  pwp_vcg
  let Inv : ByteState → Prop := fun s =>
    ParamsPreserved lpOff lpLen numParams indsOff numInds isRec s ∧
    ∀ j, j < (s.locals 11).toNat →
      ValidDecl envV (.induct (indSpec j).indName lparams (indSpec j).indTy
        numParamsN (indSpec j).numIndices)
  pwp_loop Inv
  · refine ⟨⟨rfl, by simp [setAt, hl0], by simp [setAt, hl1], by simp [setAt, hl2],
      by simp [setAt, hl3], by simp [setAt, hl4], by simp [setAt, hl5]⟩,
      fun j hj => by simp only [setAt_self, UInt32.toNat_zero] at hj; omega⟩
  · intro s ⟨⟨hsStk, hs0, hs1, hs2, hs3, hs4, hs5⟩, hValPrev⟩
    rcases s with ⟨l, g, m, stk⟩; dsimp only at hsStk hs0 hs1 hs2 hs3 hs4 hs5 hValPrev; subst hsStk
    pwp_vcg
    · rename_i hge
      rw [hs4] at hge
      have hgeNat : numInds.toNat ≤ (l 11).toNat := of_decide_eq_true hge
      apply pwp_nil
      exact Or.inr ⟨rfl, ⟨rfl, hs0, hs1, hs2, hs3, hs4, hs5⟩,
        fun k hk => hValPrev k (Nat.lt_of_lt_of_le hk hgeNat)⟩
    · rename_i hlt _ _ _ _ _ _ _
      rw [hs4] at hlt
      have hkLt : (l 11).toNat < numInds.toNat := Nat.lt_of_not_le (of_decide_eq_false hlt)
      rw [hs0, hs1]
      refine pwp_call1 (args := [_, _, lpOff, lpLen]) rfl
        (C.hValIndDecl (l 11).toNat _ _ _ _ hkLt) ?_
      intro rVal g1 m1 hValK
      pwp_vcg
      rename_i hrValNe
      have hrValNe0 : rVal ≠ 0 := fun h0 => by subst h0; exact absurd hrValNe (by decide)
      have hDeclK : ValidDecl envV (.induct (indSpec (l 11).toNat).indName lparams
          (indSpec (l 11).toNat).indTy numParamsN (indSpec (l 11).toNat).numIndices) :=
        hValK hrValNe0 hnodup
      -- Run `$it_lp` via `phaseA_it_loop_pwp`
      refine pwp_conseq (phaseA_it_loop_pwp (numParams := numParams) (isRec := isRec) (kVal := l 11) C _
        ⟨rfl, by simp [setAt, hs0], by simp [setAt, hs1], by simp [setAt, hs2],
         by simp [setAt, hs3], by simp [setAt, hs4], by simp [setAt, hs5]⟩ (by simp [setAt])) ?_
      rintro c s1 (⟨rfl, hS1⟩ | ⟨rfl, ⟨hS1, h10, h11, h12, h13, h14, h15⟩, hk1⟩)
      · dsimp only; exact Or.inl ⟨rfl, hS1⟩
      · dsimp only; rcases s1 with ⟨l1, g2, m2, stk1⟩
        dsimp only at hS1 h10 h11 h12 h13 h14 h15 hk1; subst hS1
        pwp_vcg
        refine pwp_call1 (args := [_]) rfl (C.hExprTag _ _ _) ?_; intro tag2 g3 m3 _
        pwp_vcg
        · refine pwp_call0 (args := [_, _, _]) rfl (C.hSetError _ _ _ _ _) ?_
          intro g4 m4 _; pwp_vcg
        · refine pwp_call1 (args := [_]) rfl (C.hExprA _ _ _) ?_; intro lvl1 g4 m4 _
          pwp_vcg
          refine pwp_call1 (args := [_]) rfl (C.hLvlNonzero _ _ _) ?_; intro nz1 g5 m5 _
          pwp_vcg
          all_goals
            refine pwp_conseq (phaseA_tail_pwp (numParams := numParams) (isRec := isRec) (kVal := l 11) C
              (by simp [setAt, h10]) (by simp [setAt, h11]) (by simp [setAt, h12])
              (by simp [setAt, h13]) (by simp [setAt, h14]) (by simp [setAt, h15])
              (by simp [setAt, hk1])) ?_
            rintro cT sT (⟨rfl, hST⟩ | ⟨rfl, hPT, hkT⟩)
            · dsimp only; exact Or.inl ⟨rfl, hST⟩
            · dsimp only; refine ⟨hPT, fun j hj => ?_⟩
              rw [hkT] at hj
              have hnoWrap : (l 11).toNat + 1 < 2 ^ 32 := by have := numInds.toNat_lt; omega
              have hadd : (l 11 + 1).toNat = (l 11).toNat + 1 := by
                rw [UInt32.toNat_add]; exact Nat.mod_eq_of_lt hnoWrap
              rw [hadd] at hj
              rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hltj | rfl
              · exact hValPrev j hltj
              · exact hDeclK

-- =============================================================================
-- 5. Phase B (Provisional `kind = 6` `Induct` Registration, bytes `580..781`)
-- =============================================================================

/-- Postcondition after Phase B: either `.br 0` (to rollback) or `.normal` with
    all `numInds` `Induct` decls (`kind = 6`) allocated and inserted into the environment. -/
def MutualPhaseBPost (lpOff lpLen numParams indsOff numInds isRec : UInt32)
    (ctrl : Control) (st : ByteState) : Prop :=
  (ctrl = .br 0 ∧ st.stack = []) ∨
  (ctrl = .normal ∧ ParamsPreserved lpOff lpLen numParams indsOff numInds isRec st)

/-- **Real-Bytecode `PWP` for Phase B (`mutualPhaseBInstrs`, bytes `580..781`)**:
    Provisionally allocates and inserts all `num_inds` `Induct` (`kind = 6`) declarations
    and bumps the cache epoch. -/
theorem mutual_phaseB_pwp {env : ModuleEnv} {envV : VEnv} {lparams : List VName}
    {numParamsN : Nat} {indSpec : Nat → InductBlockEntry}
    {lpOff lpLen numParams indsOff numInds isRec : UInt32}
    (C : MutualABContracts env envV lparams numParamsN indSpec lpOff lpLen indsOff numInds)
    (st : ByteState)
    (hP : ParamsPreserved lpOff lpLen numParams indsOff numInds isRec st) :
    PWP env mutualPhaseBInstrs st
      (MutualPhaseBPost lpOff lpLen numParams indsOff numInds isRec) := by
  rcases st with ⟨locs, gls, mem, stk⟩; rcases hP with ⟨hstk, hl0, hl1, hl2, hl3, hl4, hl5⟩
  dsimp only at hstk hl0 hl1 hl2 hl3 hl4 hl5; subst hstk
  unfold mutualPhaseBInstrs MutualPhaseBPost
  pwp_vcg
  let Inv : ByteState → Prop := ParamsPreserved lpOff lpLen numParams indsOff numInds isRec
  pwp_loop Inv
  · exact ⟨rfl, by simp [setAt, hl0], by simp [setAt, hl1], by simp [setAt, hl2],
      by simp [setAt, hl3], by simp [setAt, hl4], by simp [setAt, hl5]⟩
  · intro s ⟨hsStk, hs0, hs1, hs2, hs3, hs4, hs5⟩
    rcases s with ⟨l, g, m, stk⟩; dsimp only at hsStk hs0 hs1 hs2 hs3 hs4 hs5; subst hsStk
    pwp_vcg
    · refine pwp_call0 (args := []) rfl (C.hBumpEpoch g m) ?_
      intro g1 m1 _; pwp_vcg
      exact Or.inr ⟨rfl, hs0, hs1, hs2, hs3, hs4, hs5⟩
    · refine pwp_call1 (args := []) rfl (C.hDeclAlloc g m) ?_; intro id1 g1 m1 _
      pwp_vcg
      refine pwp_call1 (args := [_]) rfl (C.hDeclAddr id1 g1 m1) ?_; intro addr1 g2 m2 _
      pwp_vcg
      refine pwp_call1 (args := [_]) rfl (C.hEnvInsert id1 _ _) ?_; intro insR g3 m3 _
      pwp_vcg

end Proofs.E4InductQuot
