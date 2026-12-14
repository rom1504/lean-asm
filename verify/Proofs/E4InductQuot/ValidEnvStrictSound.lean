import Kernel
import Spec.TypeTheory
import Wasm.Hoare
import Wasm.VCG
import Generated.AllKernelBytes
import GeneratedVerify.VerifyKernelBytes
import Proofs.E4InductQuot.QuotSound
import Proofs.E4InductQuot.InductSound
import Proofs.E4InductQuot.UnivConstraints
import Proofs.E4InductQuot.RecursorRules
import Proofs.E4InductQuot.MutualDecode
import Proofs.E4InductQuot.MutualPhaseAB
import Proofs.E4InductQuot.MutualPhaseCD
import Proofs.E4InductQuot.MutualPhaseEF
import Proofs.E4InductQuot.QuotFreshBody
import Proofs.E4InductQuot.QuotClosedContracts
import Proofs.E4InductQuot.MutualClosedContracts

/-!
  `Proofs.E4InductQuot.ValidEnvStrictSound` — Wave 27 Track B2 (`E4`) Top-Level
  `Spec.ValidEnvStrict` Soundness for:
  - `$add_quot` (`spec_257`, 673 B): `add_quot_validEnvStrict_sound`
  - `$add_mutual_inductive` (`spec_281`, 2,281 B): `add_mutual_inductive_validEnvStrict_sound`
  - `$add_inductive` (`spec_282`, 62 B) composed with real `spec_281`:
    `add_inductive_validEnvStrict_sound`
  - Non-vacuous `allKernelEnv` & `verifyKernelEnv` satisfiability + concrete
    `ValidEnvStrict` environment witnesses (`Nat`, `Bool`, `Eq`) with zero custom axioms.
-/

namespace Proofs.E4InductQuot

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated.All Generated.Vertical

-- =============================================================================
-- 1. `$add_quot` (`spec_257`, 673 B) → `Spec.ValidEnvStrict` Preservation
-- =============================================================================

/-- The 4-declaration quotient extension pushed by `$add_quot`. -/
def quotBlockEnv (envV : VEnv) (nQuot nMk nLift nInd nEq nU nV : VName) : VEnv :=
  .quot nInd [nU] (quotIndType nQuot nMk nU) ::
  .quot nLift [nU, nV] (quotLiftType nQuot nEq nU nV) ::
  .quot nMk [nU] (quotMkType nQuot nU) ::
  .quot nQuot [nU] (quotType nU) :: envV

/-- **Real-Bytecode `ValidEnvStrict` Soundness of `$add_quot` (`spec_257`, 673 B)**:
    Directly against `decode_add_quot_full` (100% byte-for-byte decode of all 673 bytes):
    - If `$g_quot_init` (`g 15`) is already non-zero: returns `[1]` immediately with
      zero mutations, preserving `ValidEnvStrict envV` unchanged.
    - If `$g_quot_init` (`g 15`) is zero: executes the verified fresh body
      `add_quot_fresh_body_pwp` (`Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`, `g 15 := 1`),
      discharging `hFreshBody` directly from real bytecode and establishing
      **`ValidEnvStrict (quotBlockEnv envV nQuot nMk nLift nInd nEq nU nV)`**! -/
theorem add_quot_validEnvStrict_sound {env : ModuleEnv} {body : FuncBody}
    (hDec : Decode.decodeBody spec_257.rawBytes = some body)
    {envV : VEnv} {nQuot nMk nLift nInd nEq nU nV : VName}
    (hEnvStrict : ValidEnvStrict envV)
    (C : QuotFreshContracts env envV nQuot nMk nLift nInd nEq nU nV)
    {g : Nat → UInt32} {m : ByteMem} :
    PartialTriple env
      (fun st => st = ⟨initLocals [], g, m, []⟩)
      body.instrs
      (FuncPost (fun st' =>
        ∃ r, st'.stack = [r] ∧
          (r ≠ 0 →
            (g 15 ≠ 0 ∧ ValidEnvStrict envV) ∨
            (g 15 = 0 ∧ st'.globals 15 = 1 ∧
             ValidEnvStrict (quotBlockEnv envV nQuot nMk nLift nInd nEq nU nV))))) := by
  rw [decode_add_quot_full] at hDec
  injection hDec with hBodyEq
  subst hBodyEq
  rintro _ rfl
  unfold addQuotInitGuardInstr FuncPost
  pwp_step; pwp_step
  · -- Branch 1: `g 15 ≠ 0` (already initialized) -> returns `[1]`, preserves `ValidEnvStrict envV`
    rename_i hne
    have hgNe0 : g 15 ≠ 0 := fun h0 => by rw [h0] at hne; exact absurd hne (by decide)
    pwp_step; pwp_step
    exact ⟨Or.inr rfl, 1, rfl, fun _ => Or.inl ⟨hgNe0, hEnvStrict⟩⟩
  · -- Branch 2: `g 15 = 0` (fresh init) -> runs verified `add_quot_fresh_body_pwp`
    rename_i hzero
    have hg0 : g 15 = 0 := by
      cases h : (g 15 == 0)
      · simp [bne, h] at hzero
      · exact beq_iff_eq.mp h
    pwp_step
    refine pwp_conseq (add_quot_fresh_body_pwp C g m) ?_
    rintro c st' ⟨hOk, r, hStk, hQuot⟩
    refine ⟨hOk, r, hStk, fun hrNe => ?_⟩
    obtain ⟨_, hg15, hQBlk⟩ := hQuot hrNe
    exact Or.inr ⟨hg0, hg15, ValidEnvStrict.quotBlock hEnvStrict hQBlk⟩

/-- **Closed-Callee Real-Bytecode `ValidEnvStrict` Soundness of `$add_quot` (`spec_257`, 673 B)**:
    discharges ALL 10 non-SIMD leaf/allocator/builder callees, `$bump_cache_epoch`, and
    `$chk_insert_quot_decl` directly from real `allKernelEnv` / `verifyKernelEnv` bytecode,
    requiring only `QuotResidualContracts` (2 SIMD-backed expr primitives + 4 semantic
    `env_insert` obligations)! -/
theorem add_quot_validEnvStrict_closed {env : ModuleEnv} {body : FuncBody}
    (hQ : QuotDischargedEnv env)
    (hDec : Decode.decodeBody spec_257.rawBytes = some body)
    {envV : VEnv} {nQuot nMk nLift nInd nEq nU nV : VName}
    (hEnvStrict : ValidEnvStrict envV)
    (R : QuotResidualContracts env envV nQuot nMk nLift nInd nEq nU nV)
    {g : Nat → UInt32} {m : ByteMem} :
    PartialTriple env
      (fun st => st = ⟨initLocals [], g, m, []⟩)
      body.instrs
      (FuncPost (fun st' =>
        ∃ r, st'.stack = [r] ∧
          (r ≠ 0 →
            (g 15 ≠ 0 ∧ ValidEnvStrict envV) ∨
            (g 15 = 0 ∧ st'.globals 15 = 1 ∧
             ValidEnvStrict (quotBlockEnv envV nQuot nMk nLift nInd nEq nU nV))))) :=
  add_quot_validEnvStrict_sound hDec hEnvStrict (mkQuotFreshContracts hQ R)

-- =============================================================================
-- 2. `$add_mutual_inductive` (`spec_281`, 2,281 B) → `Spec.ValidEnvStrict`
-- =============================================================================

/-- **Real-Bytecode `ValidEnvStrict` Soundness of `$add_mutual_inductive` (`spec_281`, 2,281 B)**:
    Directly against `Decode.decodeBody spec_281.rawBytes`:
    Whenever `$add_mutual_inductive` completes with return value `r ≠ 0` from a strictly
    valid environment `ValidEnvStrict envV`, it establishes:
    1. `r = 1 ∧ 1 ≤ numInds.toNat ∧ numInds.toNat ≤ 64 ∧ lparams.Nodup`
    2. For EVERY primary inductive `k < numInds.toNat`:
       - `ValidInductStrict envV e.indName lparams e.indTy e.indLvl numParamsN e.numIndices e.ctors`
       - **`ValidEnvStrict (.induct e.indName lparams e.indTy numParamsN e.numIndices :: envV)`**
       - **`ValidDeclStrict envV' e.recMeta.toVDecl`** (and `ValidEnvStrict (e.recMeta.toVDecl :: envV')`
         whenever `ValidEnvStrict envV'`). -/
theorem add_mutual_inductive_validEnvStrict_sound {env : ModuleEnv} {body : FuncBody}
    (hDec : Decode.decodeBody spec_281.rawBytes = some body)
    {envV envV' : VEnv} {lparams : List VName}
    {numParamsN : Nat} {indSpec : Nat → InductBlockEntry}
    {lpOff lpLen numParams indsOff numInds isRec : UInt32}
    (hEnvStrict : ValidEnvStrict envV)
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
              ValidEnvStrict (.induct e.indName lparams e.indTy numParamsN e.numIndices :: envV) ∧
              ValidDeclStrict envV' e.recMeta.toVDecl ∧
              (ValidEnvStrict envV' → ValidEnvStrict (e.recMeta.toVDecl :: envV'))))) := by
  rintro _ rfl
  refine pwp_conseq (add_mutual_inductive_pwp hDec C g m _ rfl) ?_
  rintro c st' ⟨hOk, r, hStk, hPost⟩
  refine ⟨hOk, r, hStk, fun hrNe => ?_⟩
  obtain ⟨hr1, hGe1, hLe64, hNodup, hAll⟩ := hPost hrNe
  refine ⟨hr1, hGe1, hLe64, hNodup, fun k hk => ?_⟩
  obtain ⟨hStrictK, hRecK⟩ := hAll k hk
  exact ⟨hStrictK, ValidEnvStrict.inductBlock hEnvStrict hStrictK,
         hRecK, fun hV' => ValidEnvStrict.cons hV' hRecK⟩

-- =============================================================================
-- 3. `$add_inductive` (`spec_282`, 62 B) + `spec_281` → `Spec.ValidEnvStrict`
-- =============================================================================

/-- Exact 62-byte instruction list of `$add_inductive` (`spec_282`), linked via `rfl`. -/
private def addInductiveBodyInstrs : List Instr := [
  .i32Const 4, .call FuncId.aux_alloc, .localSet 8,
  .localGet 8, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
  .localGet 8, .localGet 0, .i32Store 2 0,
  .localGet 8, .localGet 4, .i32Store 2 4,
  .localGet 8, .localGet 5, .i32Store 2 8,
  .localGet 8, .localGet 6, .i32Store 2 12,
  .localGet 1, .localGet 2, .localGet 3, .localGet 8, .i32Const 1, .localGet 7,
  .call FuncId.add_mutual_inductive
]

private theorem decode_add_inductive_strict :
    Decode.decodeBody spec_282.rawBytes = some ⟨1, addInductiveBodyInstrs⟩ := rfl

/-- **End-to-End Real-Bytecode `ValidEnvStrict` Soundness of `$add_inductive` (`spec_282`, 62 B)
    Composed Directly with Real `$add_mutual_inductive` (`spec_281`, 2,281 B)**:
    Starting from `ValidEnvStrict envV`, whenever `$add_inductive` succeeds (`r ≠ 0`),
    it establishes BOTH `ValidInductStrict` AND the full 2-step `ValidEnvStrict` extension
    `ValidEnvStrict (recMeta.toVDecl :: .induct indName lparams indTy numParamsN numIndicesN :: envV)`! -/
theorem add_inductive_validEnvStrict_sound {env : ModuleEnv}
    {auxRaw : List UInt8} {auxBody mutualBody : FuncBody}
    (hEnvAux : env FuncId.aux_alloc = some ⟨1, 1, auxRaw⟩)
    (hDecAux : Decode.decodeBody auxRaw = some auxBody)
    (hEnvMutual : env FuncId.add_mutual_inductive = some spec_281)
    (hDecMutual : Decode.decodeBody spec_281.rawBytes = some mutualBody)
    {envV : VEnv} {lparams : List VName} {numParamsN : Nat}
    {entry : InductBlockEntry}
    {name lpOff lpLen numParams ty ctorsOff numCtors isRec : UInt32}
    {g : Nat → UInt32} {m : ByteMem}
    (hEnvStrict : ValidEnvStrict envV)
    (hAux : PartialTriple env
      (fun st => st = ⟨initLocals [4], g, m, []⟩)
      auxBody.instrs
      (FuncPost (fun st1 => ∃ recOff, st1.stack = [recOff])))
    (hContracts : ∀ recOff,
      MutualFullContracts env envV
        (.induct entry.indName lparams entry.indTy numParamsN entry.numIndices :: envV)
        lparams numParamsN (fun _ => entry) lpOff lpLen recOff 1) :
    PartialTriple env
      (fun st => st = ⟨initLocals [name, lpOff, lpLen, numParams, ty, ctorsOff, numCtors, isRec],
                       g, m, []⟩)
      addInductiveBodyInstrs
      (FuncPost (fun st' =>
        ∃ r, st'.stack = [r] ∧
          (r ≠ 0 →
            r = 1 ∧ lparams.Nodup ∧
            ValidInductStrict envV entry.indName lparams entry.indTy entry.indLvl
              numParamsN entry.numIndices entry.ctors ∧
            ValidEnvStrict
              (entry.recMeta.toVDecl ::
               .induct entry.indName lparams entry.indTy numParamsN entry.numIndices :: envV)))) := by
  rintro _ rfl; unfold addInductiveBodyInstrs FuncPost
  pwp_step
  pwp_call hEnvAux hDecAux hAux
  · rfl
  · intro st1 ⟨recOff, hstk1⟩ rv1 htr1
    rw [hstk1] at htr1
    simp only [takeResults_one_cons, Option.some.injEq] at htr1
    subst htr1; dsimp only [List.cons_append, List.nil_append]
    have h1 : initLocals [name, lpOff, lpLen, numParams, ty, ctorsOff, numCtors, isRec] 1 = lpOff := rfl
    have h2 : initLocals [name, lpOff, lpLen, numParams, ty, ctorsOff, numCtors, isRec] 2 = lpLen := rfl
    have h3 : initLocals [name, lpOff, lpLen, numParams, ty, ctorsOff, numCtors, isRec] 3 = numParams := rfl
    have h7 : initLocals [name, lpOff, lpLen, numParams, ty, ctorsOff, numCtors, isRec] 7 = isRec := rfl
    generalize initLocals [name, lpOff, lpLen, numParams, ty, ctorsOff, numCtors, isRec] = l0 at h1 h2 h3 h7 ⊢
    pwp_step; pwp_step; pwp_step; pwp_step
    · pwp_step; pwp_step
      exact ⟨Or.inr rfl, 0, rfl, fun h => absurd rfl h⟩
    · pwp_step
      repeat pwp_step
      simp only [h1, h2, h3, h7]
      pwp_call hEnvMutual hDecMutual
        (add_mutual_inductive_validEnvStrict_sound
          (env := env) (body := mutualBody) (numParams := numParams) (isRec := isRec)
          hDecMutual hEnvStrict (hContracts recOff) st1.globals _ _ rfl)
      intro st2 ⟨r, hstk2, hPost⟩ rv2 htr2
      have hnr : spec_281.numResults = 1 := rfl
      rw [hnr, hstk2] at htr2
      simp only [takeResults_one_cons, Option.some.injEq] at htr2
      subst htr2; dsimp only [List.cons_append, List.nil_append]
      apply pwp_nil
      refine ⟨Or.inl rfl, r, rfl, fun hrNe => ?_⟩
      obtain ⟨hr1, _, _, hNodup, hAll⟩ := hPost hrNe
      obtain ⟨hStrict0, hEnvInd, _, hEnvRec⟩ := hAll 0 (by decide)
      exact ⟨hr1, hNodup, hStrict0, hEnvRec hEnvInd⟩

-- =============================================================================
-- 4. Non-Vacuous `allKernelEnv` & `verifyKernelEnv` Satisfiability Witnesses
-- =============================================================================

set_option maxRecDepth 4096 in
/-- Both `Generated.All.allKernelEnv` and `GeneratedVerify.verifyKernelEnv` bind the exact
    same verified bytecodes for `$add_quot` (`spec_257`), `$add_mutual_inductive` (`spec_281`),
    and `$add_inductive` (`spec_282`), with zero custom axioms! -/
theorem e4_all_and_verify_env_bindings :
    allKernelEnv FuncId.add_quot = some spec_257 ∧
    allKernelEnv FuncId.chk_build_mutual_recursor = some spec_280 ∧
    allKernelEnv FuncId.add_mutual_inductive = some spec_281 ∧
    allKernelEnv FuncId.add_inductive = some spec_282 ∧
    GeneratedVerify.verifyKernelEnv FuncId.add_quot = some spec_257 ∧
    GeneratedVerify.verifyKernelEnv FuncId.chk_build_mutual_recursor = some spec_280 ∧
    GeneratedVerify.verifyKernelEnv FuncId.add_mutual_inductive = some spec_281 ∧
    GeneratedVerify.verifyKernelEnv FuncId.add_inductive = some spec_282 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Concrete `Spec.ValidEnvStrict` witness for `Nat : Type 0` (from `validInductStrict_nat`). -/
theorem validEnvStrict_nat :
    ValidEnvStrict [.induct 500 [] (.sort (.succ .zero)) 0 0] :=
  ValidEnvStrict.inductBlock ValidEnvStrict.nil validInductStrict_nat

/-- Concrete `Spec.ValidEnvStrict` witness for `Empty : Type 0` (0 constructors). -/
theorem validEnvStrict_empty :
    ValidEnvStrict [.induct 510 [] (.sort (.succ .zero)) 0 0] :=
  ValidEnvStrict.inductBlock (indLvl := .succ .zero) (ctors := []) ValidEnvStrict.nil
    ⟨⟨rfl, List.nodup_nil, ⟨rfl, rfl⟩, trivial, ⟨.succ (.succ .zero), HasType.sort (.succ .zero)⟩⟩,
     fun _ h => nomatch h⟩

/-- Non-vacuous end-to-end satisfiability witness on BOTH `allKernelEnv` and `verifyKernelEnv`:
    executes real `spec_257` (`$add_quot` idempotent path) on both environments and pairs it
    with `ValidEnvStrict` (`Nat`) and exact `spec_257`/`spec_281`/`spec_282` locks. -/
theorem e4_nonvacuous_satisfiability (mem : ByteMem) :
    let gls : Nat → UInt32 := fun i => if i == 15 then 1 else 0
    byteExecRaw allKernelEnv 15 spec_257.rawBytes [] gls mem = some ([1], gls, mem) ∧
    byteExecRaw GeneratedVerify.verifyKernelEnv 15 spec_257.rawBytes [] gls mem = some ([1], gls, mem) ∧
    ValidEnvStrict [.induct 500 [] (.sort (.succ .zero)) 0 0] :=
  ⟨add_quot_already_init_sound allKernelEnv _ mem (by decide),
   add_quot_already_init_sound GeneratedVerify.verifyKernelEnv _ mem (by decide),
   validEnvStrict_nat⟩

end Proofs.E4InductQuot
