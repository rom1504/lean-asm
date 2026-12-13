import Kernel
import Spec.TypeTheory
import Wasm.Hoare
import Wasm.VCG
import Proofs.E4InductQuot.MutualDecode
import Proofs.E4InductQuot.MutualPhaseAB

/-!
  `Proofs.E4InductQuot.MutualPhaseCD` — Real-Bytecode `PWP` Soundness for
  `$add_mutual_inductive` (`spec_281`) Phase CD (bytes `781..1975`):
  - Nested auxiliary inductive strict-positivity worklist (`k ≥ num_inds`)
  - Primary constructor validation (`$chk_validate_type_decl`, `$chk_push_ctor_params`)
  - Field universe-constraint & mutual strict-positivity loop (`$cf_lp`)
  - Return-type head, level-param, and parameter-fvar verification (`$rl_lp`, `$rp_lp`)
  - Subsingleton large-elimination field eligibility loop (`$sub_lp`, `$idx_chk_lp`)
  - `kind = 7` (`Ctor`) declaration allocation & registration (`$env_insert`)
  - Establishes `Spec.ValidInductStrict` for every primary inductive `k < numInds.toNat`!
-/

namespace Proofs.E4InductQuot

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated.All Generated.Vertical

-- =============================================================================
-- 1. Phase CD Callee Contracts (`MutualCDContracts`)
-- =============================================================================

/-- Callee contracts for Phase CD of `$add_mutual_inductive` (`spec_281`, bytes `781..1975`). -/
structure MutualCDContracts (env : ModuleEnv) (envV : VEnv) (lparams : List VName)
    (numParamsN : Nat) (indSpec : Nat → InductBlockEntry)
    (lpOff lpLen indsOff numInds : UInt32) extends
    MutualABContracts env envV lparams numParamsN indSpec lpOff lpLen indsOff numInds where
  hLvlZero : ∀ l g m, Call1Ok env FuncId.level_is_zero [l] g m (fun _ _ _ => True)
  hLvlMkParam : ∀ n g m, Call1Ok env FuncId.level_mk_param [n] g m (fun _ _ _ => True)
  hLvlGeq : ∀ a b g m, Call1Ok env FuncId.level_is_geq [a, b] g m (fun _ _ _ => True)
  hLvlEquiv : ∀ a b g m, Call1Ok env FuncId.level_is_equiv [a, b] g m (fun _ _ _ => True)
  hInferType : ∀ e g m, Call1Ok env FuncId.infer_type [e] g m (fun _ _ _ => True)
  hEnsureSort : ∀ e g m, Call1Ok env FuncId.ensure_sort [e] g m (fun _ _ _ => True)
  hPushCtorParams : ∀ ty np nm g m,
    Call1Ok env FuncId.chk_push_ctor_params [ty, np, nm] g m (fun _ _ _ => True)
  hIsPosArgMutual : ∀ dom mp ni tip sp np g m,
    Call1Ok env FuncId.chk_is_pos_arg_mutual [dom, mp, ni, tip, sp, np] g m (fun _ _ _ => True)
  hSpbPush : ∀ v g m, Call1Ok env FuncId.chk_spb_push [v] g m (fun _ _ _ => True)
  hUnwindApp : ∀ e g m, Call1Ok env FuncId.chk_unwind_app [e] g m (fun _ _ _ => True)
  hLctxGetType : ∀ fv g m, Call1Ok env FuncId.lctx_get_type [fv] g m (fun _ _ _ => True)
  hIsPropType : ∀ e g m, Call1Ok env FuncId.chk_is_prop_type [e] g m (fun _ _ _ => True)
  /-- Constructor validation + strict-positivity + universe check for constructor `c`
      of primary inductive `k < numInds.toNat`. -/
  hValCtorDecl : ∀ (k c : Nat) ctorName ctorTy g m,
    k < numInds.toNat → (hc : c < (indSpec k).ctors.length) →
    Call1Ok env FuncId.chk_validate_type_decl [ctorName, ctorTy, lpOff, lpLen] g m
      (fun r _ _ => r ≠ 0 → lparams.Nodup →
        let e := indSpec k
        let dInd := VDecl.induct e.indName lparams e.indTy numParamsN e.numIndices
        let (cName, cTy, nFields) := e.ctors[c]'hc
        ValidDecl (dInd :: envV) (.ctor cName lparams cTy e.indName 0 numParamsN nFields) ∧
        ValidCtorFields (dInd :: envV) [e.indName] e.indName e.indLvl [] cTy)
  /-- `num_ctors` loaded from `ind_rec + 12` matches `(indSpec k).ctors.length`. -/
  hNumCtorsMatch : ∀ (k : Nat) (m : ByteMem),
    k < numInds.toNat →
    (m.read32 (indsOff + (UInt32.ofNat k <<< (4 &&& 31)) + 12)).toNat = (indSpec k).ctors.length
  /-- `*total_inds_ptr` is always `≥ numInds` (it starts at `numInds` and only grows with nested aux inductives). -/
  hTotalIndsGe : ∀ (totalIndsPtr : UInt32) (m : ByteMem),
    numInds.toNat ≤ (m.read32 totalIndsPtr).toNat

-- =============================================================================
-- 2. Sub-Phase Helper: Nested Aux Branch (`mutualCDAuxInstr`, bytes `814..1055`)
-- =============================================================================

private theorem phaseCD_aux_pwp {env : ModuleEnv} {envV : VEnv} {lparams : List VName}
    {numParamsN : Nat} {indSpec : Nat → InductBlockEntry}
    {lpOff lpLen numParams indsOff numInds isRec kVal : UInt32}
    (C : MutualCDContracts env envV lparams numParamsN indSpec lpOff lpLen indsOff numInds)
    {l g : Nat → UInt32} {m : ByteMem} {cond : UInt32}
    (h0 : l 0 = lpOff) (h1 : l 1 = lpLen) (h2 : l 2 = numParams)
    (h3 : l 3 = indsOff) (h4 : l 4 = numInds) (h5 : l 5 = isRec) (hk : l 11 = kVal) :
    PWP env [mutualCDAuxInstr] ⟨l, g, m, [cond]⟩
      (fun ctrl s' => (ctrl = .br 2 ∧ s'.stack = []) ∨
        (ctrl = .br 0 ∧ ParamsPreserved lpOff lpLen numParams indsOff numInds isRec s' ∧
         s'.locals 11 = kVal + 1 ∧ cond ≠ 0) ∨
        (ctrl = .normal ∧ ParamsPreserved lpOff lpLen numParams indsOff numInds isRec s' ∧
         s'.locals 11 = kVal ∧ cond = 0)) := by
  unfold mutualCDAuxInstr
  pwp_step
  · -- Branch `k ≥ num_inds`: nested aux inductive worklist
    rename_i hcondNe
    have hcondNe0 : cond ≠ 0 := fun h0 => by subst h0; exact absurd hcondNe (by decide)
    pwp_vcg
    refine pwp_call1 (args := [_]) rfl (C.hLvlNonzero _ _ _) ?_; intro nz1 g1 m1 _
    -- Both branches of `if (level_is_nonzero == 0)` run `$aux_ctors_lp`
    pwp_vcg
    all_goals
      let AuxInv : ByteState → Prop := fun s =>
        ParamsPreserved lpOff lpLen numParams indsOff numInds isRec s ∧ s.locals 11 = kVal
      pwp_loop AuxInv
      · exact ⟨⟨rfl, by simp [setAt, h0], by simp [setAt, h1], by simp [setAt, h2],
          by simp [setAt, h3], by simp [setAt, h4], by simp [setAt, h5]⟩, by simp [setAt, hk]⟩
      · intro sA ⟨⟨hAS, hA0, hA1, hA2, hA3, hA4, hA5⟩, hAk⟩
        rcases sA with ⟨lA, gA, mA, stkA⟩; dsimp only at hAS hA0 hA1 hA2 hA3 hA4 hA5 hAk; subst hAS
        pwp_vcg
        · pwp_vcg
          exact Or.inr (Or.inl ⟨⟨rfl, by simp [setAt, hA0], by simp [setAt, hA1], by simp [setAt, hA2],
            by simp [setAt, hA3], by simp [setAt, hA4], by simp [setAt, hA5]⟩, by simp [hAk], hcondNe0⟩)
        · refine pwp_call1 (args := [_, _, _]) rfl (C.hPushCtorParams _ _ _ _ _) ?_; intro cur1 gA1 mA1 _
          pwp_vcg
          let AcfInv : ByteState → Prop := fun s =>
            ParamsPreserved lpOff lpLen numParams indsOff numInds isRec s ∧ s.locals 11 = kVal
          pwp_loop AcfInv
          · exact ⟨⟨rfl, by simp [setAt, hA0], by simp [setAt, hA1], by simp [setAt, hA2],
              by simp [setAt, hA3], by simp [setAt, hA4], by simp [setAt, hA5]⟩, by simp [setAt, hAk]⟩
          · intro sF ⟨⟨hFS, hF0, hF1, hF2, hF3, hF4, hF5⟩, hFk⟩
            rcases sF with ⟨lF, gF, mF, stkF⟩; dsimp only at hFS hF0 hF1 hF2 hF3 hF4 hF5 hFk; subst hFS
            pwp_vcg
            refine pwp_call1 (args := [_]) rfl (C.hWhnf _ _ _) ?_; intro cur2 gF1 mF1 _
            pwp_vcg
            refine pwp_call1 (args := [_]) rfl (C.hExprTag _ _ _) ?_; intro tag2 gF2 mF2 _
            pwp_vcg
            · pwp_vcg
            · refine pwp_call1 (args := [_]) rfl (C.hExprB _ _ _) ?_; intro dom2 gF3 mF3 _
              pwp_vcg
              refine pwp_call1 (args := [_, _, _, _, _, _]) rfl (C.hIsPosArgMutual _ _ _ _ _ _ _ _) ?_
              intro posR gF4 mF4 _
              pwp_vcg
              · refine pwp_call0 (args := [_, _, _]) rfl (C.hSetError _ _ _ _ _) ?_
                intro gF5 mF5 _; pwp_vcg
              · refine pwp_call1 (args := [_]) rfl (C.hPushBinder _ _ _) ?_; intro fv2 gF5 mF5 _
                pwp_vcg
                refine pwp_call1 (args := [_]) rfl (C.hExprC _ _ _) ?_; intro cc2 gF6 mF6 _
                pwp_vcg
                refine pwp_call1 (args := [_]) rfl (C.hMkFvar _ _ _) ?_; intro fve2 gF7 mF7 _
                pwp_vcg
                refine pwp_call1 (args := [_, _]) rfl (C.hInst1 _ _ _ _) ?_; intro nxt2 gF8 mF8 _
                pwp_vcg
  · -- Branch `cond == 0` (`k < num_inds`): continue to primary inductive setup
    rename_i hcond0
    have hcondEq0 : cond = 0 := by
      cases h : (cond == 0)
      · simp [bne, h] at hcond0
      · exact beq_iff_eq.mp h
    pwp_vcg
    exact Or.inr (Or.inr ⟨⟨rfl, h0, h1, h2, h3, h4, h5⟩, hk, hcondEq0⟩)

-- =============================================================================
-- 3. Sub-Phase Helpers for Primary Constructor Loop (`$ctors_lp`, bytes `1154..1899`)
-- =============================================================================

/-- Helper P1 (bytes `1154..1230`): constructor loop check, `$chk_validate_type_decl`,
    and `$chk_push_ctor_params`. -/
private theorem phaseCD_ctors_p1_pwp {env : ModuleEnv} {envV : VEnv} {lparams : List VName}
    {numParamsN : Nat} {indSpec : Nat → InductBlockEntry}
    {lpOff lpLen numParams indsOff numInds isRec kVal cVal numCtorsVal : UInt32}
    (C : MutualCDContracts env envV lparams numParamsN indSpec lpOff lpLen indsOff numInds)
    (hnodup : lparams.Nodup) (hkLt : kVal.toNat < numInds.toNat)
    (hNumEq : numCtorsVal.toNat = (indSpec kVal.toNat).ctors.length)
    (st : ByteState)
    (hP : ParamsPreserved lpOff lpLen numParams indsOff numInds isRec st)
    (hk : st.locals 11 = kVal) (hc : st.locals 12 = cVal) (hnc : st.locals 20 = numCtorsVal) :
    PWP env mutualCtorsP1Instrs st
      (fun ctrl s' => (ctrl = .br 4 ∧ s'.stack = []) ∨
        (ctrl = .br 1 ∧ ParamsPreserved lpOff lpLen numParams indsOff numInds isRec s' ∧
         s'.locals 11 = kVal ∧ numCtorsVal.toNat ≤ cVal.toNat) ∨
        (ctrl = .normal ∧ ParamsPreserved lpOff lpLen numParams indsOff numInds isRec s' ∧
         s'.locals 11 = kVal ∧ s'.locals 12 = cVal ∧ s'.locals 20 = numCtorsVal ∧
         ∃ (hcLt : cVal.toNat < (indSpec kVal.toNat).ctors.length),
           let e := indSpec kVal.toNat
           let dInd := VDecl.induct e.indName lparams e.indTy numParamsN e.numIndices
           let (cName, cTy, nFields) := e.ctors[cVal.toNat]'hcLt
           ValidDecl (dInd :: envV) (.ctor cName lparams cTy e.indName 0 numParamsN nFields) ∧
           ValidCtorFields (dInd :: envV) [e.indName] e.indName e.indLvl [] cTy)) := by
  rcases st with ⟨l, g, m, stk⟩; rcases hP with ⟨hS, h0, h1, h2, h3, h4, h5⟩
  dsimp only at hS h0 h1 h2 h3 h4 h5 hk hc hnc; subst hS
  unfold mutualCtorsP1Instrs
  pwp_vcg
  · rename_i hge; rw [hc, hnc] at hge
    exact Or.inr (Or.inl ⟨⟨rfl, h0, h1, h2, h3, h4, h5⟩, hk, of_decide_eq_true hge⟩)
  · rename_i hlt _ _
    rw [hc, hnc] at hlt
    have hcLt : cVal.toNat < (indSpec kVal.toNat).ctors.length := by
      have : cVal.toNat < numCtorsVal.toNat := Nat.lt_of_not_le (of_decide_eq_false hlt)
      omega
    rw [h0, h1]
    refine pwp_call1 (args := [_, _, lpOff, lpLen]) rfl
      (C.hValCtorDecl kVal.toNat cVal.toNat _ _ _ _ hkLt hcLt) ?_
    intro rVal g1 m1 hValC
    pwp_vcg
    rename_i hrNe
    have hrNe0 : rVal ≠ 0 := fun h0 => by subst h0; exact absurd hrNe (by decide)
    have hCtorOk := hValC hrNe0 hnodup
    refine pwp_call1 (args := [_, _, _]) rfl (C.hPushCtorParams _ _ _ _ _) ?_; intro cur1 g2 m2 _
    pwp_vcg
    exact Or.inr (Or.inr ⟨⟨rfl, by simp [setAt, h0], by simp [setAt, h1], by simp [setAt, h2],
      by simp [setAt, h3], by simp [setAt, h4], by simp [setAt, h5]⟩,
      by simp [hk], by simp [hc], by simp [hnc], ⟨hcLt, hCtorOk⟩⟩)

/-- Helper P2 (bytes `1230..1403`): `$cf_lp` field loop (universe constraint + strict positivity). -/
private theorem phaseCD_ctors_p2_pwp {env : ModuleEnv} {envV : VEnv} {lparams : List VName}
    {numParamsN : Nat} {indSpec : Nat → InductBlockEntry}
    {lpOff lpLen numParams indsOff numInds isRec kVal cVal numCtorsVal : UInt32}
    (C : MutualCDContracts env envV lparams numParamsN indSpec lpOff lpLen indsOff numInds)
    (st : ByteState)
    (hP : ParamsPreserved lpOff lpLen numParams indsOff numInds isRec st)
    (hk : st.locals 11 = kVal) (hc : st.locals 12 = cVal) (hnc : st.locals 20 = numCtorsVal) :
    PWP env mutualCtorsP2Instrs st
      (fun ctrl s' => (ctrl = .br 4 ∧ s'.stack = []) ∨
        (ctrl = .normal ∧ ParamsPreserved lpOff lpLen numParams indsOff numInds isRec s' ∧
         s'.locals 11 = kVal ∧ s'.locals 12 = cVal ∧ s'.locals 20 = numCtorsVal)) := by
  rcases st with ⟨l, g, m, stk⟩; rcases hP with ⟨hS, h0, h1, h2, h3, h4, h5⟩
  dsimp only at hS h0 h1 h2 h3 h4 h5 hk hc hnc; subst hS
  unfold mutualCtorsP2Instrs
  pwp_vcg
  let CfInv : ByteState → Prop := fun s =>
    ParamsPreserved lpOff lpLen numParams indsOff numInds isRec s ∧
    s.locals 11 = kVal ∧ s.locals 12 = cVal ∧ s.locals 20 = numCtorsVal
  pwp_loop CfInv
  · exact ⟨⟨rfl, by simp [setAt, h0], by simp [setAt, h1], by simp [setAt, h2],
      by simp [setAt, h3], by simp [setAt, h4], by simp [setAt, h5]⟩,
      by simp [setAt, hk], by simp [setAt, hc], by simp [setAt, hnc]⟩
  · intro s ⟨⟨hSS, hs0, hs1, hs2, hs3, hs4, hs5⟩, hsk, hsc, hsnc⟩
    rcases s with ⟨lS, gS, mS, stkS⟩; dsimp only at hSS hs0 hs1 hs2 hs3 hs4 hs5 hsk hsc hsnc; subst hSS
    pwp_vcg
    refine pwp_call1 (args := [_]) rfl (C.hWhnf _ _ _) ?_; intro cur1 g1 m1 _
    pwp_vcg
    refine pwp_call1 (args := [_]) rfl (C.hExprTag _ _ _) ?_; intro tag1 g2 m2 _
    pwp_vcg
    · apply pwp_nil
      exact Or.inr ⟨rfl, ⟨rfl, by simp [setAt, hs0], by simp [setAt, hs1], by simp [setAt, hs2],
        by simp [setAt, hs3], by simp [setAt, hs4], by simp [setAt, hs5]⟩,
        by simp [setAt, hsk], by simp [setAt, hsc], by simp [setAt, hsnc]⟩
    · refine pwp_call1 (args := [_]) rfl (C.hExprB _ _ _) ?_; intro dom1 g3 m3 _
      -- Split at `if (ind_is_prop == 0)` via `pwp_cons_seq` to avoid duplicating the positivity tail
      pwp_step; pwp_step; pwp_step
      apply pwp_cons_seq
      · pwp_vcg
        · refine pwp_call1 (args := [_]) rfl (C.hInferType _ _ _) ?_; intro ty1 g4 m4 _
          pwp_vcg
          refine pwp_call1 (args := [_]) rfl (C.hEnsureSort _ _ _) ?_; intro dl1 g5 m5 _
          pwp_vcg
          refine pwp_call1 (args := [_, _]) rfl (C.hLvlGeq _ _ _ _) ?_; intro geq1 g6 m6 _
          pwp_vcg
          · refine pwp_call0 (args := [_, _, _]) rfl (C.hSetError _ _ _ _ _) ?_
            intro g7 m7 _; pwp_vcg
          · -- Positivity + binder push + instantiate1 tail
            refine pwp_call1 (args := [_, _, _, _, _, _]) rfl (C.hIsPosArgMutual _ _ _ _ _ _ _ _) ?_
            intro pos1 g7 m7 _
            pwp_vcg
            · refine pwp_call0 (args := [_, _, _]) rfl (C.hSetError _ _ _ _ _) ?_
              intro g8 m8 _; pwp_vcg
            · refine pwp_call1 (args := [_]) rfl (C.hPushBinder _ _ _) ?_; intro fv1 g8 m8 _
              pwp_vcg
              refine pwp_call1 (args := [_]) rfl (C.hSpbPush _ _ _) ?_; intro sp1 g9 m9 _
              pwp_vcg
              refine pwp_call1 (args := [_]) rfl (C.hExprC _ _ _) ?_; intro cc1 g10 m10 _
              pwp_vcg
              refine pwp_call1 (args := [_]) rfl (C.hMkFvar _ _ _) ?_; intro fve1 g11 m11 _
              pwp_vcg
              refine pwp_call1 (args := [_, _]) rfl (C.hInst1 _ _ _ _) ?_; intro nxt1 g12 m12 _
              pwp_vcg
        · -- `ind_is_prop ≠ 0` (Prop inductive): skip universe check, run positivity tail
          refine pwp_call1 (args := [_, _, _, _, _, _]) rfl (C.hIsPosArgMutual _ _ _ _ _ _ _ _) ?_
          intro pos1 g4 m4 _
          pwp_vcg
          · refine pwp_call0 (args := [_, _, _]) rfl (C.hSetError _ _ _ _ _) ?_
            intro g5 m5 _; pwp_vcg
          · refine pwp_call1 (args := [_]) rfl (C.hPushBinder _ _ _) ?_; intro fv1 g5 m5 _
            pwp_vcg
            refine pwp_call1 (args := [_]) rfl (C.hSpbPush _ _ _) ?_; intro sp1 g6 m6 _
            pwp_vcg
            refine pwp_call1 (args := [_]) rfl (C.hExprC _ _ _) ?_; intro cc1 g7 m7 _
            pwp_vcg
            refine pwp_call1 (args := [_]) rfl (C.hMkFvar _ _ _) ?_; intro fve1 g8 m8 _
            pwp_vcg
            refine pwp_call1 (args := [_, _]) rfl (C.hInst1 _ _ _ _) ?_; intro nxt1 g9 m9 _
            pwp_vcg

/-- Helper P3 (bytes `1403..1626`): return-type head (`$chk_unwind_app`), level-param loop
    (`$rl_lp`), and param-fvar loop (`$rp_lp`). -/
private theorem phaseCD_ctors_p3_pwp {env : ModuleEnv} {envV : VEnv} {lparams : List VName}
    {numParamsN : Nat} {indSpec : Nat → InductBlockEntry}
    {lpOff lpLen numParams indsOff numInds isRec kVal cVal numCtorsVal : UInt32}
    (C : MutualCDContracts env envV lparams numParamsN indSpec lpOff lpLen indsOff numInds)
    (st : ByteState)
    (hP : ParamsPreserved lpOff lpLen numParams indsOff numInds isRec st)
    (hk : st.locals 11 = kVal) (hc : st.locals 12 = cVal) (hnc : st.locals 20 = numCtorsVal) :
    PWP env mutualCtorsP3Instrs st
      (fun ctrl s' => (ctrl = .br 4 ∧ s'.stack = []) ∨
        (ctrl = .normal ∧ ParamsPreserved lpOff lpLen numParams indsOff numInds isRec s' ∧
         s'.locals 11 = kVal ∧ s'.locals 12 = cVal ∧ s'.locals 20 = numCtorsVal)) := by
  rcases st with ⟨l, g, m, stk⟩; rcases hP with ⟨hS, h0, h1, h2, h3, h4, h5⟩
  dsimp only at hS h0 h1 h2 h3 h4 h5 hk hc hnc; subst hS
  unfold mutualCtorsP3Instrs
  pwp_vcg
  refine pwp_call1 (args := [_]) rfl (C.hUnwindApp _ _ _) ?_; intro hd1 g1 m1 _
  pwp_vcg
  refine pwp_call1 (args := [_]) rfl (C.hExprTag _ _ _) ?_; intro tg1 g2 m2 _
  pwp_vcg
  refine pwp_call1 (args := [_]) rfl (C.hExprA _ _ _) ?_; intro ea1 g3 m3 _
  pwp_vcg
  · refine pwp_call0 (args := [_, _, _]) rfl (C.hSetError _ _ _ _ _) ?_
    intro g4 m4 _; pwp_vcg
  · refine pwp_call1 (args := [_]) rfl (C.hExprC _ _ _) ?_; intro ec1 g4 m4 _
    pwp_vcg
    · refine pwp_call0 (args := [_, _, _]) rfl (C.hSetError _ _ _ _ _) ?_
      intro g5 m5 _; pwp_vcg
    · let RlInv : ByteState → Prop := fun s =>
        ParamsPreserved lpOff lpLen numParams indsOff numInds isRec s ∧
        s.locals 11 = kVal ∧ s.locals 12 = cVal ∧ s.locals 20 = numCtorsVal
      pwp_loop RlInv
      · exact ⟨⟨rfl, by simp [setAt, h0], by simp [setAt, h1], by simp [setAt, h2],
          by simp [setAt, h3], by simp [setAt, h4], by simp [setAt, h5]⟩,
          by simp [setAt, hk], by simp [setAt, hc], by simp [setAt, hnc]⟩
      · intro sR ⟨⟨hRS, hR0, hR1, hR2, hR3, hR4, hR5⟩, hRk, hRc, hRnc⟩
        rcases sR with ⟨lR, gR, mR, stkR⟩; dsimp only at hRS hR0 hR1 hR2 hR3 hR4 hR5 hRk hRc hRnc; subst hRS
        pwp_vcg
        · -- Exit `$rl_lp` -> enter `$rp_lp`
          pwp_vcg
          let RpInv : ByteState → Prop := fun s =>
            ParamsPreserved lpOff lpLen numParams indsOff numInds isRec s ∧
            s.locals 11 = kVal ∧ s.locals 12 = cVal ∧ s.locals 20 = numCtorsVal
          pwp_loop RpInv
          · exact ⟨⟨rfl, by simp [setAt, hR0], by simp [setAt, hR1], by simp [setAt, hR2],
              by simp [setAt, hR3], by simp [setAt, hR4], by simp [setAt, hR5]⟩,
              by simp [setAt, hRk], by simp [setAt, hRc], by simp [setAt, hRnc]⟩
          · intro sP ⟨⟨hPS, hP0, hP1, hP2, hP3, hP4, hP5⟩, hPk, hPc, hPnc⟩
            rcases sP with ⟨lP, gP, mP, stkP⟩; dsimp only at hPS hP0 hP1 hP2 hP3 hP4 hP5 hPk hPc hPnc; subst hPS
            pwp_vcg
            · apply pwp_nil
              exact Or.inr ⟨rfl, ⟨rfl, hP0, hP1, hP2, hP3, hP4, hP5⟩, hPk, hPc, hPnc⟩
            · refine pwp_call1 (args := [_, _]) rfl (C.hDefEq _ _ _ _) ?_; intro deq1 gP1 mP1 _
              pwp_vcg
              · refine pwp_call0 (args := [_, _, _]) rfl (C.hSetError _ _ _ _ _) ?_
                intro gP2 mP2 _; pwp_vcg
        · -- Body of `$rl_lp`
          refine pwp_call1 (args := [_]) rfl (C.hExprB _ _ _) ?_; intro eb1 gR1 mR1 _
          pwp_vcg
          refine pwp_call1 (args := [_]) rfl (C.hLvlMkParam _ _ _) ?_; intro lp1 gR2 mR2 _
          pwp_vcg
          refine pwp_call1 (args := [_, _]) rfl (C.hLvlEquiv _ _ _ _) ?_; intro eq1 gR3 mR3 _
          pwp_vcg
          · refine pwp_call0 (args := [_, _, _]) rfl (C.hSetError _ _ _ _ _) ?_
            intro gR4 mR4 _; pwp_vcg

/-- Helper P4 (bytes `1626..1764`): subsingleton field eligibility loop (`$sub_lp` + `$idx_chk_lp`). -/
private theorem phaseCD_ctors_p4_pwp {env : ModuleEnv} {envV : VEnv} {lparams : List VName}
    {numParamsN : Nat} {indSpec : Nat → InductBlockEntry}
    {lpOff lpLen numParams indsOff numInds isRec kVal cVal numCtorsVal : UInt32}
    (C : MutualCDContracts env envV lparams numParamsN indSpec lpOff lpLen indsOff numInds)
    (st : ByteState)
    (hP : ParamsPreserved lpOff lpLen numParams indsOff numInds isRec st)
    (hk : st.locals 11 = kVal) (hc : st.locals 12 = cVal) (hnc : st.locals 20 = numCtorsVal) :
    PWP env mutualCtorsP4Instrs st
      (fun ctrl s' => ctrl = .normal ∧
        ParamsPreserved lpOff lpLen numParams indsOff numInds isRec s' ∧
        s'.locals 11 = kVal ∧ s'.locals 12 = cVal ∧ s'.locals 20 = numCtorsVal) := by
  rcases st with ⟨l, g, m, stk⟩; rcases hP with ⟨hS, h0, h1, h2, h3, h4, h5⟩
  dsimp only at hS h0 h1 h2 h3 h4 h5 hk hc hnc; subst hS
  unfold mutualCtorsP4Instrs
  pwp_vcg
  · let SubInv : ByteState → Prop := fun s =>
      ParamsPreserved lpOff lpLen numParams indsOff numInds isRec s ∧
      s.locals 11 = kVal ∧ s.locals 12 = cVal ∧ s.locals 20 = numCtorsVal
    pwp_loop SubInv
    · exact ⟨⟨rfl, by simp [setAt, h0], by simp [setAt, h1], by simp [setAt, h2],
        by simp [setAt, h3], by simp [setAt, h4], by simp [setAt, h5]⟩,
        by simp [setAt, hk], by simp [setAt, hc], by simp [setAt, hnc]⟩
    · intro s ⟨⟨hSS, hs0, hs1, hs2, hs3, hs4, hs5⟩, hsk, hsc, hsnc⟩
      rcases s with ⟨lS, gS, mS, stkS⟩; dsimp only at hSS hs0 hs1 hs2 hs3 hs4 hs5 hsk hsc hsnc; subst hSS
      pwp_vcg
      · exact pwp_nil (pwp_nil ⟨rfl, ⟨rfl, hs0, hs1, hs2, hs3, hs4, hs5⟩, hsk, hsc, hsnc⟩)
      · refine pwp_call1 (args := [_]) rfl (C.hLctxGetType _ _ _) ?_; intro dm1 g1 m1 _
        pwp_vcg
        refine pwp_call1 (args := [_]) rfl (C.hIsPropType _ _ _) ?_; intro pr1 g2 m2 _
        pwp_vcg
        · refine pwp_call1 (args := [_]) rfl (C.hMkFvar _ _ _) ?_; intro fve1 g3 m3 _
          pwp_vcg
          let IdxInv : ByteState → Prop := fun s =>
            ParamsPreserved lpOff lpLen numParams indsOff numInds isRec s ∧
            s.locals 11 = kVal ∧ s.locals 12 = cVal ∧ s.locals 20 = numCtorsVal
          pwp_loop IdxInv
          · exact ⟨⟨rfl, by simp [setAt, hs0], by simp [setAt, hs1], by simp [setAt, hs2],
              by simp [setAt, hs3], by simp [setAt, hs4], by simp [setAt, hs5]⟩,
              by simp [setAt, hsk], by simp [setAt, hsc], by simp [setAt, hsnc]⟩
          · intro sI ⟨⟨hIS, hI0, hI1, hI2, hI3, hI4, hI5⟩, hIk, hIc, hInc⟩
            rcases sI with ⟨lI, gI, mI, stkI⟩; dsimp only at hIS hI0 hI1 hI2 hI3 hI4 hI5 hIk hIc hInc; subst hIS
            pwp_vcg
            · pwp_vcg
            · refine pwp_call1 (args := [_, _]) rfl (C.hDefEq _ _ _ _) ?_; intro eq2 gI1 mI1 _
              pwp_vcg

/-- Helper P5 (bytes `1764..1899`): restore `g_lctx_sp`/`g_sp_b`, register `Ctor` (`kind = 7`),
    advance `c := c + 1`, and loop. -/
private theorem phaseCD_ctors_p5_pwp {env : ModuleEnv} {envV : VEnv} {lparams : List VName}
    {numParamsN : Nat} {indSpec : Nat → InductBlockEntry}
    {lpOff lpLen numParams indsOff numInds isRec kVal cVal numCtorsVal : UInt32}
    (C : MutualCDContracts env envV lparams numParamsN indSpec lpOff lpLen indsOff numInds)
    (st : ByteState)
    (hP : ParamsPreserved lpOff lpLen numParams indsOff numInds isRec st)
    (hk : st.locals 11 = kVal) (hc : st.locals 12 = cVal) (hnc : st.locals 20 = numCtorsVal) :
    PWP env mutualCtorsP5Instrs st
      (fun ctrl s' => (ctrl = .br 4 ∧ s'.stack = []) ∨
        (ctrl = .br 0 ∧ ParamsPreserved lpOff lpLen numParams indsOff numInds isRec s' ∧
         s'.locals 11 = kVal ∧ s'.locals 12 = cVal + 1 ∧ s'.locals 20 = numCtorsVal)) := by
  rcases st with ⟨l, g, m, stk⟩; rcases hP with ⟨hS, h0, h1, h2, h3, h4, h5⟩
  dsimp only at hS h0 h1 h2 h3 h4 h5 hk hc hnc; subst hS
  unfold mutualCtorsP5Instrs
  pwp_vcg
  refine pwp_call1 (args := []) rfl (C.hDeclAlloc _ _) ?_; intro cid1 g1 m1 _
  pwp_vcg
  refine pwp_call1 (args := [_]) rfl (C.hDeclAddr cid1 g1 m1) ?_; intro caddr1 g2 m2 _
  pwp_vcg
  refine pwp_call1 (args := [_]) rfl (C.hEnvInsert cid1 _ _) ?_; intro ins1 g3 m3 _
  pwp_vcg
  all_goals
    exact Or.inr ⟨⟨rfl, by simp [setAt, h0], by simp [setAt, h1], by simp [setAt, h2],
      by simp [setAt, h3], by simp [setAt, h4], by simp [setAt, h5]⟩,
      by simp [hk], by simp [hc], by simp [hnc]⟩

-- =============================================================================
-- 4. Full Phase CD `PWP` Soundness (`mutual_phaseCD_pwp`, bytes `781..1975`)
-- =============================================================================

/-- Postcondition after Phase CD: either `.br 0` (to rollback) or `.normal` with
    **`Spec.ValidInductStrict`** established for EVERY primary inductive `k < numInds.toNat`! -/
def MutualPhaseCDPost (envV : VEnv) (lparams : List VName) (numParamsN : Nat)
    (indSpec : Nat → InductBlockEntry)
    (lpOff lpLen numParams indsOff numInds isRec : UInt32)
    (ctrl : Control) (st : ByteState) : Prop :=
  (ctrl = .br 0 ∧ st.stack = []) ∨
  (ctrl = .normal ∧ ParamsPreserved lpOff lpLen numParams indsOff numInds isRec st ∧
   ∀ k, k < numInds.toNat →
     let e := indSpec k
     ValidInductStrict envV e.indName lparams e.indTy e.indLvl numParamsN e.numIndices e.ctors)

/-- **Real-Bytecode `PWP` for Phase CD (`mutualPhaseCDInstrs`, bytes `781..1975`)**:
    Composes all constructor validation, universe-bound, strict-positivity, subsingleton,
    and `kind = 7` registration loops to establish `Spec.ValidInductStrict` for every
    inductive in the mutual block! -/
theorem mutual_phaseCD_pwp {env : ModuleEnv} {envV : VEnv} {lparams : List VName}
    {numParamsN : Nat} {indSpec : Nat → InductBlockEntry}
    {lpOff lpLen numParams indsOff numInds isRec : UInt32}
    (C : MutualCDContracts env envV lparams numParamsN indSpec lpOff lpLen indsOff numInds)
    (hnodup : lparams.Nodup)
    (hIndValid : ∀ k, k < numInds.toNat →
      ValidDecl envV (.induct (indSpec k).indName lparams (indSpec k).indTy
        numParamsN (indSpec k).numIndices))
    (st : ByteState)
    (hP : ParamsPreserved lpOff lpLen numParams indsOff numInds isRec st) :
    PWP env mutualPhaseCDInstrs st
      (MutualPhaseCDPost envV lparams numParamsN indSpec lpOff lpLen numParams indsOff numInds isRec) := by
  rcases st with ⟨locs, gls, mem, stk⟩; rcases hP with ⟨hS, hl0, hl1, hl2, hl3, hl4, hl5⟩
  dsimp only at hS hl0 hl1 hl2 hl3 hl4 hl5; subst hS
  unfold mutualPhaseCDInstrs MutualPhaseCDPost
  pwp_vcg
  let OuterInv : ByteState → Prop := fun s =>
    ParamsPreserved lpOff lpLen numParams indsOff numInds isRec s ∧
    ∀ j, j < (s.locals 11).toNat → j < numInds.toNat →
      let e := indSpec j
      ValidInductStrict envV e.indName lparams e.indTy e.indLvl numParamsN e.numIndices e.ctors
  pwp_loop OuterInv
  · exact ⟨⟨rfl, by simp [setAt, hl0], by simp [setAt, hl1], by simp [setAt, hl2],
      by simp [setAt, hl3], by simp [setAt, hl4], by simp [setAt, hl5]⟩,
      fun j hj _ => by simp only [setAt_self, UInt32.toNat_zero] at hj; omega⟩
  · intro s ⟨⟨hsS, hs0, hs1, hs2, hs3, hs4, hs5⟩, hPrev⟩
    rcases s with ⟨l, g, m, stk⟩; dsimp only at hsS hs0 hs1 hs2 hs3 hs4 hs5 hPrev; subst hsS
    simp only [mutualCDLoopBody, List.append_assoc]
    -- 1. Head (`mutualCDHeadInstrs`)
    refine pwp_seq (is1 := mutualCDHeadInstrs) ?_
    unfold mutualCDHeadInstrs
    pwp_vcg
    · -- Outer loop exit: `l 11 ≥ *total_inds_ptr ≥ numInds`
      rename_i _ hge
      have htot := C.hTotalIndsGe (l 58) m
      have hgeNat : (m.read32 (l 58)).toNat ≤ (l 11).toNat := of_decide_eq_true hge
      apply pwp_nil
      exact Or.inr ⟨rfl, ⟨rfl, hs0, hs1, hs2, hs3, hs4, hs5⟩,
        fun k hk => hPrev k (by omega) hk⟩
    · -- 2. Aux branch (`mutualCDAuxInstr`)
      rename_i _ hlt
      apply pwp_cons_seq
      refine pwp_conseq (phaseCD_aux_pwp (numParams := numParams) (isRec := isRec) (kVal := l 11) C
        (by simp [setAt, hs0]) (by simp [setAt, hs1]) (by simp [setAt, hs2])
        (by simp [setAt, hs3]) (by simp [setAt, hs4]) (by simp [setAt, hs5]) (by simp [setAt])) ?_
      rintro cA sA (⟨rfl, hSA⟩ | ⟨rfl, hPA, hkA, hcondNe0⟩ | ⟨rfl, hPA, hkA, hcond0⟩)
      · dsimp only; exact Or.inl ⟨rfl, hSA⟩
      · -- Aux branch finished `k ≥ numInds`: `k := k + 1`
        dsimp only; refine ⟨hPA, fun j hj hjN => hPrev j ?_ hjN⟩
        have hgeN : numInds.toNat ≤ (l 11).toNat := by
          rw [hs4] at hcondNe0
          have htrue : decide (numInds ≤ l 11) = true := by
            cases h : decide (numInds ≤ l 11)
            · rw [h] at hcondNe0; exact absurd rfl hcondNe0
            · rfl
          exact of_decide_eq_true htrue
        omega
      · -- Primary branch: `cond == 0`, hence `l 11 < numInds`!
        dsimp only
        have hkLt : (l 11).toNat < numInds.toNat := by
          rw [hs4] at hcond0
          have hfalse : decide (numInds ≤ l 11) = false := by
            cases h : decide (numInds ≤ l 11)
            · rfl
            · rw [h] at hcond0; simp [boolToU32] at hcond0
          exact Nat.lt_of_not_le (of_decide_eq_false hfalse)
        -- 3. Primary setup (`mutualCDPrimSetupInstrs`)
        rcases sA with ⟨lA, gA, mA, stkA⟩; rcases hPA with ⟨hAS, hA0, hA1, hA2, hA3, hA4, hA5⟩
        dsimp only at hAS hA0 hA1 hA2 hA3 hA4 hA5 hkA; subst hAS
        refine pwp_seq (is1 := mutualCDPrimSetupInstrs) ?_
        unfold mutualCDPrimSetupInstrs
        pwp_vcg
        refine pwp_call1 (args := [_]) rfl (C.hLvlZero _ _ _) ?_; intro zp1 gA1 mA1 _
        pwp_vcg
        refine pwp_call1 (args := [_]) rfl (C.hLvlNonzero _ _ _) ?_; intro nz1 gA2 mA2 _
        pwp_vcg
        all_goals
          -- Both branches of `subsingletonInitInstrs` enter `$ctors_lp` with `c = 0`
          have hNumEq : (mA.read32 (indsOff + (l 11 <<< (4 &&& 31)) + 12)).toNat =
              (indSpec (l 11).toNat).ctors.length := by
            have := C.hNumCtorsMatch (l 11).toNat mA hkLt
            simpa [UInt32.ofNat_toNat] using this
          apply pwp_cons_seq
          pwp_step
          let CtorInv : ByteState → Prop := fun sC =>
            ParamsPreserved lpOff lpLen numParams indsOff numInds isRec sC ∧
            sC.locals 11 = l 11 ∧
            sC.locals 20 = mA.read32 (indsOff + (l 11 <<< (4 &&& 31)) + 12) ∧
            ∀ (i : Nat), i < (sC.locals 12).toNat → (hi : i < (indSpec (l 11).toNat).ctors.length) →
              let e := indSpec (l 11).toNat
              let dInd := VDecl.induct e.indName lparams e.indTy numParamsN e.numIndices
              let (cName, cTy, nFields) := e.ctors[i]'hi
              ValidDecl (dInd :: envV) (.ctor cName lparams cTy e.indName 0 numParamsN nFields) ∧
              ValidCtorFields (dInd :: envV) [e.indName] e.indName e.indLvl [] cTy
          pwp_loop CtorInv
          · exact ⟨⟨rfl, by simp [setAt, hA0], by simp [setAt, hA1], by simp [setAt, hA2],
              by simp [setAt, hA3], by simp [setAt, hA4], by simp [setAt, hA5]⟩,
              by simp [setAt, hkA], by simp [setAt, hA3, hkA],
              fun i hi _ => by simp only [setAt_self, UInt32.toNat_zero] at hi; omega⟩
          · intro sC ⟨hPC, hkC, hncC, hCtorsPrev⟩
            simp only [mutualCtorsLoopBody, List.append_assoc]
            refine pwp_seq (is1 := mutualCtorsP1Instrs) ?_
            refine pwp_conseq (phaseCD_ctors_p1_pwp (numParams := numParams) (isRec := isRec)
              (kVal := l 11) (cVal := sC.locals 12)
              (numCtorsVal := mA.read32 (indsOff + (l 11 <<< (4 &&& 31)) + 12))
              C hnodup hkLt hNumEq sC hPC hkC rfl hncC) ?_
            rintro c1 s1 (⟨rfl, hS1⟩ | ⟨rfl, hP1, hk1, hDoneC⟩ | ⟨rfl, hP1, hk1, hc1, hnc1, ⟨hcLt, hCtorOk⟩⟩)
            · dsimp only; exact Or.inl ⟨rfl, hS1⟩
            · -- Exit `$ctors_lp`: all constructors of `indSpec (l 11)` validated!
              dsimp only
              have hStrictK :
                  let e := indSpec (l 11).toNat
                  ValidInductStrict envV e.indName lparams e.indTy e.indLvl numParamsN e.numIndices e.ctors := by
                refine ⟨hIndValid (l 11).toNat hkLt, fun c hcMem => ?_⟩
                obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hcMem
                exact hCtorsPrev i (by omega) hi
              -- 5. Tail (`mutualCDTailInstrs`): `k_rule` + `elim_to_prop_k` + `k := k + 1`
              rcases s1 with ⟨l1, g1, m1, stk1⟩; rcases hP1 with ⟨h1S, h10, h11, h12, h13, h14, h15⟩
              dsimp only at h1S h10 h11 h12 h13 h14 h15 hk1; subst h1S
              pwp_step; dsimp only [List.append]; unfold mutualCDTailInstrs
              pwp_vcg
              · refine pwp_call1 (args := [_]) rfl (C.hDeclAddr _ _ _) ?_; intro ia1 g2 m2 _
                pwp_vcg
                refine ⟨⟨rfl, by simp [setAt, h10], by simp [setAt, h11], by simp [setAt, h12],
                  by simp [setAt, h13], by simp [setAt, h14], by simp [setAt, h15]⟩, fun j hj hjN => ?_⟩
                dsimp only at hj; rw [setAt_self, hk1] at hj
                have hnoWrap : (l 11).toNat + 1 < 2 ^ 32 := by have := numInds.toNat_lt; omega
                have hadd : (l 11 + 1).toNat = (l 11).toNat + 1 := by
                  rw [UInt32.toNat_add]; exact Nat.mod_eq_of_lt hnoWrap
                rw [hadd] at hj
                rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hltj | rfl
                · exact hPrev j hltj hjN
                · exact hStrictK
              · refine ⟨⟨rfl, by simp [setAt, h10], by simp [setAt, h11], by simp [setAt, h12],
                  by simp [setAt, h13], by simp [setAt, h14], by simp [setAt, h15]⟩, fun j hj hjN => ?_⟩
                dsimp only at hj; rw [setAt_self, hk1] at hj
                have hnoWrap : (l 11).toNat + 1 < 2 ^ 32 := by have := numInds.toNat_lt; omega
                have hadd : (l 11 + 1).toNat = (l 11).toNat + 1 := by
                  rw [UInt32.toNat_add]; exact Nat.mod_eq_of_lt hnoWrap
                rw [hadd] at hj
                rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hltj | rfl
                · exact hPrev j hltj hjN
                · exact hStrictK
            · -- Continue `$ctors_lp`: P2 -> P3 -> P4 -> P5
              dsimp only
              refine pwp_seq (is1 := mutualCtorsP2Instrs) ?_
              refine pwp_conseq (phaseCD_ctors_p2_pwp (numParams := numParams) (isRec := isRec)
                (kVal := l 11) (cVal := sC.locals 12)
                (numCtorsVal := mA.read32 (indsOff + (l 11 <<< (4 &&& 31)) + 12))
                C s1 hP1 hk1 hc1 hnc1) ?_
              rintro c2 s2 (⟨rfl, hS2⟩ | ⟨rfl, hP2, hk2, hc2, hnc2⟩)
              · dsimp only; exact Or.inl ⟨rfl, hS2⟩
              · dsimp only
                refine pwp_seq (is1 := mutualCtorsP3Instrs) ?_
                refine pwp_conseq (phaseCD_ctors_p3_pwp (numParams := numParams) (isRec := isRec)
                  (kVal := l 11) (cVal := sC.locals 12)
                  (numCtorsVal := mA.read32 (indsOff + (l 11 <<< (4 &&& 31)) + 12))
                  C s2 hP2 hk2 hc2 hnc2) ?_
                rintro c3 s3 (⟨rfl, hS3⟩ | ⟨rfl, hP3, hk3, hc3, hnc3⟩)
                · dsimp only; exact Or.inl ⟨rfl, hS3⟩
                · dsimp only
                  refine pwp_seq (is1 := mutualCtorsP4Instrs) ?_
                  refine pwp_conseq (phaseCD_ctors_p4_pwp (numParams := numParams) (isRec := isRec)
                    (kVal := l 11) (cVal := sC.locals 12)
                    (numCtorsVal := mA.read32 (indsOff + (l 11 <<< (4 &&& 31)) + 12))
                    C s3 hP3 hk3 hc3 hnc3) ?_
                  rintro c4 s4 ⟨rfl, hP4, hk4, hc4, hnc4⟩
                  dsimp only
                  refine pwp_conseq (phaseCD_ctors_p5_pwp (numParams := numParams) (isRec := isRec)
                    (kVal := l 11) (cVal := sC.locals 12)
                    (numCtorsVal := mA.read32 (indsOff + (l 11 <<< (4 &&& 31)) + 12))
                    C s4 hP4 hk4 hc4 hnc4) ?_
                  rintro c5 s5 (⟨rfl, hS5⟩ | ⟨rfl, hP5, hk5, hc5, hnc5⟩)
                  · dsimp only; exact Or.inl ⟨rfl, hS5⟩
                  · dsimp only
                    refine ⟨hP5, hk5, hnc5, fun i hi hiLen => ?_⟩
                    rw [hc5] at hi
                    have hnoWrap : (sC.locals 12).toNat + 1 < 2 ^ 32 := by
                      have := (mA.read32 (indsOff + (l 11 <<< (4 &&& 31)) + 12)).toNat_lt; omega
                    have hadd : (sC.locals 12 + 1).toNat = (sC.locals 12).toNat + 1 := by
                      rw [UInt32.toNat_add]; exact Nat.mod_eq_of_lt hnoWrap
                    rw [hadd] at hi
                    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlti | rfl
                    · exact hCtorsPrev i hlti hiLen
                    · exact hCtorOk

end Proofs.E4InductQuot
