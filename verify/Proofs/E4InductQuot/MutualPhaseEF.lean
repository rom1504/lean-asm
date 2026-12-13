import Kernel
import Spec.TypeTheory
import Wasm.Hoare
import Wasm.VCG
import Proofs.E4InductQuot.MutualDecode
import Proofs.E4InductQuot.MutualPhaseAB
import Proofs.E4InductQuot.MutualPhaseCD

/-!
  `Proofs.E4InductQuot.MutualPhaseEF` — Real-Bytecode `PWP` Soundness for
  `$add_mutual_inductive` (`spec_281`, 2,281 bytes):
  - `mutual_phaseE_pwp` (bytes `1975..2071`): recursor construction loop (`$recs_lp`)
    calling `$chk_build_mutual_recursor` → establishes `ValidDeclStrict` (`ValidDecl` ∧ `1 ≤ numMotives`)
    for every recursor, restores `g_sp_b`, bumps cache epoch, and returns `1`.
  - `mutual_rollback_pwp` (bytes `2072..2280`): transactional rollback removing partial
    recursors, constructors, and inductives (`$rbr_lp`, `$rbc_lp`, `$rbi_lp`), restoring
    globals, and returning `0`.
  - **`add_mutual_inductive_pwp`**: full end-to-end composition of ALL 2,281 bytes of
    `spec_281` directly from `Decode.decodeBody spec_281.rawBytes`!
-/

namespace Proofs.E4InductQuot

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated.All Generated.Vertical

-- =============================================================================
-- 1. Full Contracts for `$add_mutual_inductive` (`MutualFullContracts`)
-- =============================================================================

/-- Full callee contract bundle for all 6 phases of `$add_mutual_inductive` (`spec_281`). -/
structure MutualFullContracts (env : ModuleEnv) (envV envV' : VEnv) (lparams : List VName)
    (numParamsN : Nat) (indSpec : Nat → InductBlockEntry)
    (lpOff lpLen indsOff numInds : UInt32) extends
    MutualCDContracts env envV lparams numParamsN indSpec lpOff lpLen indsOff numInds where
  /-- `$chk_build_mutual_recursor` returning `r ≠ 0` on primary inductive `k < numInds.toNat`
      establishes `ValidDeclStrict envV' (indSpec k).recMeta.toVDecl`. -/
  hBuildMutualRec : ∀ (k : Nat) a0 a1 a2 a3 a4 a5 a6 a7 a8 g m,
    a0.toNat = k →
    Call1Ok env FuncId.chk_build_mutual_recursor [a0, a1, a2, a3, a4, a5, a6, a7, a8] g m
      (fun r _ _ => r ≠ 0 → k < numInds.toNat →
        ValidDeclStrict envV' (indSpec k).recMeta.toVDecl)
  /-- `$chk_env_remove` removes a partially inserted declaration during rollback. -/
  hEnvRemove : ∀ name g m, Call0Ok env FuncId.chk_env_remove [name] g m (fun _ _ => True)

-- =============================================================================
-- 2. Phase E (Recursor Registration & `return 1`, bytes `1975..2071`)
-- =============================================================================

/-- Postcondition after Phase E: either `.br 0` (to rollback) or `.ret` with `[1]`
    and `ValidDeclStrict envV' (indSpec k).recMeta.toVDecl` for every `k < numInds.toNat`! -/
def MutualPhaseEPost (envV' : VEnv) (indSpec : Nat → InductBlockEntry) (numInds : UInt32)
    (ctrl : Control) (st : ByteState) : Prop :=
  (ctrl = .br 0 ∧ st.stack = []) ∨
  (ctrl = .ret ∧ st.stack = [1] ∧
   ∀ k, k < numInds.toNat → ValidDeclStrict envV' (indSpec k).recMeta.toVDecl)

/-- **Real-Bytecode `PWP` for Phase E (`mutualPhaseEInstrs`, bytes `1975..2071`)**. -/
theorem mutual_phaseE_pwp {env : ModuleEnv} {envV envV' : VEnv} {lparams : List VName}
    {numParamsN : Nat} {indSpec : Nat → InductBlockEntry}
    {lpOff lpLen numParams indsOff numInds isRec : UInt32}
    (C : MutualFullContracts env envV envV' lparams numParamsN indSpec lpOff lpLen indsOff numInds)
    (st : ByteState)
    (hP : ParamsPreserved lpOff lpLen numParams indsOff numInds isRec st) :
    PWP env mutualPhaseEInstrs st (MutualPhaseEPost envV' indSpec numInds) := by
  rcases st with ⟨locs, gls, mem, stk⟩; rcases hP with ⟨hS, hl0, hl1, hl2, hl3, hl4, hl5⟩
  dsimp only at hS hl0 hl1 hl2 hl3 hl4 hl5; subst hS
  unfold mutualPhaseEInstrs MutualPhaseEPost
  pwp_vcg
  all_goals
    -- Both branches of `if (total_inds == 1)` converge to `$recs_lp` with `k = 0`
    have hTotGe : numInds.toNat ≤ (mem.read32 (locs 58)).toNat := C.hTotalIndsGe (locs 58) mem
    let RecInv : ByteState → Prop := fun s =>
      s.stack = [] ∧ s.locals 59 = mem.read32 (locs 58) ∧
      ∀ j, j < (s.locals 11).toNat → j < numInds.toNat →
        ValidDeclStrict envV' (indSpec j).recMeta.toVDecl
    pwp_loop RecInv
    · exact ⟨rfl, by simp [setAt], fun j hj _ => by
        simp only [setAt_self, UInt32.toNat_zero] at hj; omega⟩
    · intro s ⟨hRS, hTotEq, hRecPrev⟩
      rcases s with ⟨l, g, m, stk⟩; dsimp only at hRS hTotEq hRecPrev; subst hRS
      pwp_vcg
      · -- Exit `$recs_lp`: `l 11 ≥ total_inds ≥ numInds`, restore `g_sp_b`, bump epoch, return `1`
        rename_i hge
        have hgeNat : (l 59).toNat ≤ (l 11).toNat := of_decide_eq_true hge
        rw [hTotEq] at hgeNat
        pwp_vcg
        refine pwp_call0 (args := []) rfl (C.hBumpEpoch _ _) ?_
        intro g1 m1 _; pwp_vcg
        exact Or.inr (fun k hk => hRecPrev k (by omega) hk)
      · -- Body of `$recs_lp`: call `$chk_build_mutual_recursor` for `k = l 11`
        rename_i hlt
        have hkLtTot : (l 11).toNat < (l 59).toNat := Nat.lt_of_not_le (of_decide_eq_false hlt)
        refine pwp_call1 (args := [l 11, _, _, _, _, _, _, _, _]) rfl
          (C.hBuildMutualRec (l 11).toNat (l 11) _ _ _ _ _ _ _ _ _ _ rfl) ?_
        intro rRec g1 m1 hRecK
        pwp_vcg
        rename_i hrNe
        have hrNe0 : rRec ≠ 0 := fun h0 => by subst h0; exact absurd hrNe (by decide)
        refine ⟨rfl, by simp [setAt, hTotEq], fun j hj hjN => ?_⟩
        dsimp only at hj; rw [setAt_self] at hj
        have hnoWrap : (l 11).toNat + 1 < 2 ^ 32 := by have := (l 59).toNat_lt; omega
        have hadd : (l 11 + 1).toNat = (l 11).toNat + 1 := by
          rw [UInt32.toNat_add]; exact Nat.mod_eq_of_lt hnoWrap
        rw [hadd] at hj
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hltj | rfl
        · exact hRecPrev j hltj hjN
        · exact hRecK hrNe0 hjN

-- =============================================================================
-- 3. Phase F (Transactional Rollback & `return 0`, bytes `2072..2280`)
-- =============================================================================

/-- **Real-Bytecode `PWP` for Phase F Rollback (`mutualRollbackInstrs`, bytes `2072..2280`)**:
    Removes any partially registered recursors, constructors, and inductives via
    `$chk_env_remove`, restores `g_lctx_sp`, `g_sp_b`, `g_decl_cnt`, bumps cache epoch,
    and returns `[0]`. -/
theorem mutual_rollback_pwp {env : ModuleEnv} {envV envV' : VEnv} {lparams : List VName}
    {numParamsN : Nat} {indSpec : Nat → InductBlockEntry}
    {lpOff lpLen indsOff numInds : UInt32}
    (C : MutualFullContracts env envV envV' lparams numParamsN indSpec lpOff lpLen indsOff numInds)
    (st : ByteState) (hS : st.stack = []) :
    PWP env mutualRollbackInstrs st (FuncPost (fun st' => st'.stack = [0])) := by
  rcases st with ⟨locs, gls, mem, stk⟩; dsimp only at hS; subst hS
  unfold mutualRollbackInstrs FuncPost
  pwp_vcg
  -- Loop 1: remove inserted Rec decls (`$rbr_lp`)
  let Inv1 : ByteState → Prop := fun s => s.stack = []
  pwp_loop Inv1
  · rfl
  · intro s1 hS1; rcases s1 with ⟨l1, g1, m1, stk1⟩; subst hS1
    pwp_vcg
    · -- Exit `$rbr_lp` -> Loop 2: remove inserted Ctor decls (`$rbc_lp`)
      pwp_vcg
      let Inv2 : ByteState → Prop := fun s => s.stack = []
      pwp_loop Inv2
      · rfl
      · intro s2 hS2; rcases s2 with ⟨l2, g2, m2, stk2⟩; subst hS2
        pwp_vcg
        · -- Exit `$rbc_lp` -> Loop 3: remove inserted Induct decls (`$rbi_lp`)
          pwp_vcg
          let Inv3 : ByteState → Prop := fun s => s.stack = []
          pwp_loop Inv3
          · rfl
          · intro s3 hS3; rcases s3 with ⟨l3, g3, m3, stk3⟩; subst hS3
            pwp_vcg
            · -- Exit `$rbi_lp`: restore `g_sp_b`, `g_decl_cnt`, call `$bump_cache_epoch`, return `0`
              pwp_vcg
              refine pwp_call0 (args := []) rfl (C.hBumpEpoch _ _) ?_
              intro g4 m4 _; pwp_vcg
            · -- Body of `$rbi_lp`
              refine pwp_call0 (args := [_]) rfl (C.hEnvRemove _ _ _) ?_
              intro g4 m4 _; pwp_vcg
        · -- Body of `$rbc_lp`: inner loop `$rbc_inner_lp`
          let Inv2i : ByteState → Prop := fun s => s.stack = []
          pwp_loop Inv2i
          · rfl
          · intro s2i hS2i; rcases s2i with ⟨l2i, g2i, m2i, stk2i⟩; subst hS2i
            pwp_vcg
            · pwp_vcg
            · refine pwp_call0 (args := [_]) rfl (C.hEnvRemove _ _ _) ?_
              intro g3 m3 _; pwp_vcg
    · -- Body of `$rbr_lp`
      refine pwp_call0 (args := [_]) rfl (C.hEnvRemove _ _ _) ?_
      intro g2 m2 _; pwp_vcg

-- =============================================================================
-- 4. End-to-End Real-Bytecode `add_mutual_inductive_pwp` (`spec_281`, 2,281 B)
-- =============================================================================

/-- **End-to-End Real-Bytecode `PWP` Soundness of `$add_mutual_inductive` (`spec_281`, 2,281 B)**:
    Directly against `Decode.decodeBody spec_281.rawBytes` (verified byte-for-byte via
    `decode_add_mutual_inductive`), proves that whenever `$add_mutual_inductive` completes
    with return value `r`:
    - Either `r = 0` (clean rejection in Prelude or transactional rollback in Phase F), OR
    - `r = 1`, `1 ≤ numInds ≤ 64`, `lparams.Nodup`, AND for every primary inductive
      `k < numInds.toNat`:
      1. **`Spec.ValidInductStrict envV (indSpec k).indName lparams ...`** (well-typed inductive,
         well-typed constructors, strict positivity, universe bounds), AND
      2. **`Spec.ValidDeclStrict envV' (indSpec k).recMeta.toVDecl`** (well-typed recursor with
         `1 ≤ numMotives`). -/
theorem add_mutual_inductive_pwp {env : ModuleEnv} {body : FuncBody}
    (hDec : Decode.decodeBody spec_281.rawBytes = some body)
    {envV envV' : VEnv} {lparams : List VName}
    {numParamsN : Nat} {indSpec : Nat → InductBlockEntry}
    {lpOff lpLen numParams indsOff numInds isRec : UInt32}
    (C : MutualFullContracts env envV envV' lparams numParamsN indSpec lpOff lpLen indsOff numInds)
    (g : Nat → UInt32) (m : ByteMem) :
    PartialTriple env
      (fun st => st = ⟨initLocals [lpOff, lpLen, numParams, indsOff, numInds, isRec], g, m, []⟩)
      body.instrs
      (FuncPost (fun st' =>
        ∃ r, st'.stack = [r] ∧
          (r ≠ 0 →
            r = 1 ∧ 1 ≤ numInds.toNat ∧ numInds.toNat ≤ 64 ∧ lparams.Nodup ∧
            ∀ k, k < numInds.toNat →
              let e := indSpec k
              ValidInductStrict envV e.indName lparams e.indTy e.indLvl
                numParamsN e.numIndices e.ctors ∧
              ValidDeclStrict envV' e.recMeta.toVDecl))) := by
  have hBody := decode_add_mutual_inductive hDec
  subst hBody
  rintro _ rfl
  simp only [mutualBodyInstrs, List.append_assoc]
  -- Step 1: Prelude (`mutualPreludeInstrs`)
  refine pwp_seq (is1 := mutualPreludeInstrs) ?_
  refine pwp_conseq (mutual_prelude_pwp C.toMutualABContracts g m) ?_
  rintro cPre sPre (⟨rfl, hStk0⟩ | ⟨rfl, hGe1, hLe64, hNodup, hPPre⟩)
  · -- Early rejection in Prelude: returns `[0]`
    exact ⟨Or.inr rfl, 0, hStk0, fun h => absurd rfl h⟩
  · -- Passed Prelude: enter `.block .empty (Phase A ++ Phase B ++ Phase CD ++ Phase E)` then Rollback
    dsimp only
    refine pwp_cons_seq ?_
    pwp_step
    -- Step 2: Phase A (`mutualPhaseAInstrs`)
    refine pwp_seq (is1 := mutualPhaseAInstrs) ?_
    refine pwp_conseq (mutual_phaseA_pwp C.toMutualABContracts hNodup sPre hPPre) ?_
    rintro cA sA (⟨rfl, hSA⟩ | ⟨rfl, hPA, hIndValid⟩)
    · -- Phase A rolled back (`.br 0`) -> Phase F Rollback returns `[0]`
      dsimp only; pwp_step
      refine pwp_conseq (mutual_rollback_pwp C sA hSA) ?_
      rintro cRb sRb ⟨hOk, hStk0⟩
      exact ⟨hOk, 0, hStk0, fun h => absurd rfl h⟩
    · -- Step 3: Phase B (`mutualPhaseBInstrs`)
      dsimp only
      refine pwp_seq (is1 := mutualPhaseBInstrs) ?_
      refine pwp_conseq (mutual_phaseB_pwp C.toMutualABContracts sA hPA) ?_
      rintro cB sB (⟨rfl, hSB⟩ | ⟨rfl, hPB⟩)
      · dsimp only; pwp_step
        refine pwp_conseq (mutual_rollback_pwp C sB hSB) ?_
        rintro cRb sRb ⟨hOk, hStk0⟩
        exact ⟨hOk, 0, hStk0, fun h => absurd rfl h⟩
      · -- Step 4: Phase CD (`mutualPhaseCDInstrs`)
        dsimp only
        refine pwp_seq (is1 := mutualPhaseCDInstrs) ?_
        refine pwp_conseq (mutual_phaseCD_pwp C.toMutualCDContracts hNodup hIndValid sB hPB) ?_
        rintro cCD sCD (⟨rfl, hSCD⟩ | ⟨rfl, hPCD, hStrictAll⟩)
        · dsimp only; pwp_step
          refine pwp_conseq (mutual_rollback_pwp C sCD hSCD) ?_
          rintro cRb sRb ⟨hOk, hStk0⟩
          exact ⟨hOk, 0, hStk0, fun h => absurd rfl h⟩
        · -- Step 5: Phase E (`mutualPhaseEInstrs`)
          dsimp only
          refine pwp_conseq (mutual_phaseE_pwp C sCD hPCD) ?_
          rintro cE sE (⟨rfl, hSE⟩ | ⟨rfl, hStk1, hRecAll⟩)
          · dsimp only; pwp_step
            refine pwp_conseq (mutual_rollback_pwp C sE hSE) ?_
            rintro cRb sRb ⟨hOk, hStk0⟩
            exact ⟨hOk, 0, hStk0, fun h => absurd rfl h⟩
          · -- Phase E succeeded: returns `[1]` with `ValidInductStrict` + `ValidDeclStrict`!
            exact ⟨Or.inr rfl, 1, hStk1, fun _ =>
              ⟨rfl, hGe1, hLe64, hNodup, fun k hk => ⟨hStrictAll k hk, hRecAll k hk⟩⟩⟩

end Proofs.E4InductQuot
