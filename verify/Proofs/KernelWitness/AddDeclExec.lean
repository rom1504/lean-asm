import Proofs.KernelWitness.WitnessAsts

/-!
  `Proofs.KernelWitness.AddDeclExec` — Assumption-Free Concrete Execution Proofs
  for Real Wasm32 `$chk_add_decl` on `polyIdAx` and `betaId` in `Generated.All.allKernelEnv`.

  Eliminates `hAddExec` as an assumption: starting from `postInitMem` (`postKernelInit`),
  proves mechanically (by pure kernel `rfl` via `FastExec`, default heartbeat budget,
  ZERO extra axioms) that the real compiled Wasm32 `$chk_add_decl` in `allKernelEnv`
  terminates and returns `[1]` on BOTH:
  - `polyIdAx` (`axiom polyId : ∀ (A : Type 0), A → A`) from `(g6, m6)`
  - `betaId` (`def betaId : ∀ (A : Type 0), A → A := (λ f, f) (λ A x, x)`) from `(g10, m10)`.
-/

namespace Proofs.KernelWitness

open Wasm Kernel Generated.Vertical Generated.All Proofs.InitValid Proofs.VerticalCore

-- =============================================================================
-- 1. 3-Function Sub-Env for Step 1 (`$level_mk_succ` in `verticalEnv`)
-- =============================================================================

private def lvlStepAstEnv : AstEnv
  | 20 => some (2, 1, ast_20)
  | 29 => some (3, 1, ast_29)
  | 30 => some (1, 1, ast_30)
  | _  => none

private theorem lvlStepAstEnv_matches_verticalEnv : AstEnvMatches lvlStepAstEnv verticalEnv := by
  intro f np nr instrs h
  unfold lvlStepAstEnv at h
  split at h
  · cases h; exact ⟨_, _, rfl, dec_20, rfl, rfl, rfl⟩
  · cases h; exact ⟨_, _, rfl, dec_29, rfl, rfl, rfl⟩
  · cases h; exact ⟨_, _, rfl, dec_30, rfl, rfl, rfl⟩
  · cases h

-- =============================================================================
-- 2. Concrete `FastExec` Trace for Steps 1..10 + `$chk_add_decl` (`polyIdAx` & `betaId`)
-- =============================================================================

private def extG (o : Option (List UInt32 × List UInt32 × WordMap)) : List UInt32 :=
  match o with | some (_, g, _) => g | none => initGList

private def extM (o : Option (List UInt32 × List UInt32 × WordMap)) : WordMap :=
  match o with | some (_, _, m) => m | none => initWM

private theorem fcall_eq_of_fst {o : Option (List UInt32 × List UInt32 × WordMap)} {rs : List UInt32}
    (h : o.map Prod.fst = some rs) :
    o = some (rs, extG o, extM o) := by
  cases o with
  | none => cases h
  | some x =>
    rcases x with ⟨rs', g', m'⟩
    simp only [Option.map_some, Option.some.injEq] at h
    subst h; rfl

private def fStep1 := fCall lvlStepAstEnv 100 30 [0] initGList initWM
private def fg1 := extG fStep1
private def fm1 := extM fStep1

private def fStep2 := fCall witnessAstEnv 250 66 [1] fg1 fm1
private def fg2 := extG fStep2
private def fm2 := extM fStep2

private def fStep3 := fCall witnessAstEnv 250 64 [0] fg2 fm2
private def fg3 := extG fStep3
private def fm3 := extM fStep3

private def fStep4 := fCall witnessAstEnv 250 64 [1] fg3 fm3
private def fg4 := extG fStep4
private def fm4 := extM fStep4

private def fStep5 := fCall witnessAstEnv 250 73 [2, 2, 3, 0] fg4 fm4
private def fg5 := extG fStep5
private def fm5 := extM fStep5

private def fStep6 := fCall witnessAstEnv 250 73 [1, 1, 4, 0] fg5 fm5
private def fg6 := extG fStep6
private def fm6 := extM fStep6

private def fStep7 := fCall witnessAstEnv 250 72 [2, 2, 2, 0] fg6 fm6
private def fg7 := extG fStep7
private def fm7 := extM fStep7

private def fStep8 := fCall witnessAstEnv 250 72 [1, 1, 6, 0] fg7 fm7
private def fg8 := extG fStep8
private def fm8 := extM fStep8

private def fStep9 := fCall witnessAstEnv 250 72 [3, 5, 2, 0] fg8 fm8
private def fg9 := extG fStep9
private def fm9 := extM fStep9

private def fStep10 := fCall witnessAstEnv 250 55 [4, 8, 7, 0, 0, witnessAppHash, 0, 0] fg9 fm9
private def fg10 := extG fStep10
private def fm10 := extM fStep10

private def fStepPolyAdd := fCall witnessAstEnv 400 248 [1, 1, 0, 0, 5, 0, 0, 0] fg6 fm6
private def fgPoly := extG fStepPolyAdd
private def fmPoly := extM fStepPolyAdd

private def fStepBetaAdd := fCall witnessAstEnv 500 248 [2, 1, 0, 0, 5, 9, 0, 0] fg10 fm10
private def fgBeta := extG fStepBetaAdd
private def fmBeta := extM fStepBetaAdd

set_option maxRecDepth 32768 in
private theorem fStep1_ok : fStep1 = some ([1], fg1, fm1) := fcall_eq_of_fst rfl
set_option maxRecDepth 32768 in
private theorem fStep2_ok : fStep2 = some ([1], fg2, fm2) := fcall_eq_of_fst rfl
set_option maxRecDepth 32768 in
private theorem fStep3_ok : fStep3 = some ([2], fg3, fm3) := fcall_eq_of_fst rfl
set_option maxRecDepth 32768 in
private theorem fStep4_ok : fStep4 = some ([3], fg4, fm4) := fcall_eq_of_fst rfl
set_option maxRecDepth 32768 in
private theorem fStep5_ok : fStep5 = some ([4], fg5, fm5) := fcall_eq_of_fst rfl
set_option maxRecDepth 32768 in
private theorem fStep6_ok : fStep6 = some ([5], fg6, fm6) := fcall_eq_of_fst rfl
set_option maxRecDepth 32768 in
private theorem fStep7_ok : fStep7 = some ([6], fg7, fm7) := fcall_eq_of_fst rfl
set_option maxRecDepth 32768 in
private theorem fStep8_ok : fStep8 = some ([7], fg8, fm8) := fcall_eq_of_fst rfl
set_option maxRecDepth 32768 in
private theorem fStep9_ok : fStep9 = some ([8], fg9, fm9) := fcall_eq_of_fst rfl
set_option maxRecDepth 32768 in
private theorem fStep10_ok : fStep10 = some ([9], fg10, fm10) := fcall_eq_of_fst rfl
set_option maxRecDepth 32768 in
private theorem fStepPolyAdd_ok : fStepPolyAdd = some ([1], fgPoly, fmPoly) := fcall_eq_of_fst rfl
set_option maxRecDepth 32768 in
private theorem fStepBetaAdd_ok : fStepBetaAdd = some ([1], fgBeta, fmBeta) := fcall_eq_of_fst rfl

-- =============================================================================
-- 3. Lifting `(fg6, fm6) = (g6, m6)` and `(fg10, fm10) = (g10, m10)`
-- =============================================================================

private theorem step_sync {env : ModuleEnv} {astEnv : AstEnv} (hm : AstEnvMatches astEnv env)
    {fuel fidx np nr : Nat} {instrs : List Instr} {args gPrev gCur rs : List UInt32}
    {wmPrev wmCur : WordMap} {mPrev mTarget : ByteMem} {gTarget : Nat → UInt32}
    {spec : FuncSpec} {body : FuncBody}
    (hA : MemAgrees wmPrev mPrev)
    (ha : astEnv fidx = some (np, nr, instrs))
    (hspec : env fidx = some spec) (hdec : Decode.decodeBody spec.rawBytes = some body)
    (hi : body.instrs = instrs)
    (hf : fCall astEnv fuel fidx args gPrev wmPrev = some (rs, gCur, wmCur))
    (hb : byteExecRaw env fuel spec.rawBytes args (lGet gPrev) mPrev = some (rs, gTarget, mTarget)) :
    lGet gCur = gTarget ∧ MemAgrees wmCur mTarget := by
  obtain ⟨m', heq, hA'⟩ := fCall_sound hm hA ha hspec hdec hi hf
  have hinj := Option.some.inj (heq.symm.trans hb)
  have hp := Prod.mk.inj (Prod.mk.inj hinj).2
  exact ⟨hp.1, hp.2 ▸ hA'⟩

set_option maxRecDepth 8192 in
private theorem sync_step6 : lGet fg6 = g6 ∧ MemAgrees fm6 m6 := by
  have h1 := step_sync lvlStepAstEnv_matches_verticalEnv memAgrees_initWM rfl
    (spec := { numParams := 1, numResults := 1, rawBytes := rawBody_level_mk_succ }) rfl dec_30 rfl
    fStep1_ok (by rw [lGet_initGList]; exact step1_exec)
  have h2 := step_sync witnessAstEnv_matches_allKernelEnv h1.2 rfl
    (spec := spec_66) rfl dec_66 rfl fStep2_ok (by rw [h1.1]; exact step2_exec)
  have h3 := step_sync witnessAstEnv_matches_allKernelEnv h2.2 rfl
    (spec := spec_64) rfl dec_64 rfl fStep3_ok (by rw [h2.1]; exact step3_exec)
  have h4 := step_sync witnessAstEnv_matches_allKernelEnv h3.2 rfl
    (spec := spec_64) rfl dec_64 rfl fStep4_ok (by rw [h3.1]; exact step4_exec)
  have h5 := step_sync witnessAstEnv_matches_allKernelEnv h4.2 rfl
    (spec := spec_73) rfl dec_73 rfl fStep5_ok (by rw [h4.1]; exact step5_exec)
  exact step_sync witnessAstEnv_matches_allKernelEnv h5.2 rfl
    (spec := spec_73) rfl dec_73 rfl fStep6_ok (by rw [h5.1]; exact step6_exec)

set_option maxRecDepth 8192 in
private theorem sync_step10 : lGet fg10 = g10 ∧ MemAgrees fm10 m10 := by
  have h6 := sync_step6
  have h7 := step_sync witnessAstEnv_matches_allKernelEnv h6.2 rfl
    (spec := spec_72) rfl dec_72 rfl fStep7_ok (by rw [h6.1]; exact step7_exec)
  have h8 := step_sync witnessAstEnv_matches_allKernelEnv h7.2 rfl
    (spec := spec_72) rfl dec_72 rfl fStep8_ok (by rw [h7.1]; exact step8_exec)
  have h9 := step_sync witnessAstEnv_matches_allKernelEnv h8.2 rfl
    (spec := spec_72) rfl dec_72 rfl fStep9_ok (by rw [h8.1]; exact step9_exec)
  exact step_sync witnessAstEnv_matches_allKernelEnv h9.2 rfl
    (spec := spec_55) rfl dec_55 rfl fStep10_ok (by rw [h9.1]; exact step10_exec)

-- =============================================================================
-- 4. Flagship Assumption-Free Concrete `$chk_add_decl` Execution Theorems
-- =============================================================================

set_option maxRecDepth 32768 in
private theorem fgPoly_vals :
    lGet fgPoly 2 = 3 ∧ lGet fgPoly 3 = 9 ∧ lGet fgPoly 5 = 2 ∧
    lGet fgPoly 6 = 0 ∧ lGet fgPoly 10 = 0x3B000000 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 32768 in
private theorem fgBeta_vals :
    lGet fgBeta 2 = 3 ∧ lGet fgBeta 3 = 14 ∧ lGet fgBeta 5 = 2 ∧
    lGet fgBeta 6 = 0 ∧ lGet fgBeta 10 = 0x3B000000 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 8192 in
/--
  **Assumption-Free Real-Bytecode Execution Witness (`polyIdAx_addDecl_exec_allKernelEnv`)**:
  Starting from `(g6, m6)` (produced by 6 real Wasm32 allocation steps from `postInitMem`),
  the exact compiled Wasm32 `$chk_add_decl` in `Generated.All.allKernelEnv` terminates
  and returns `[1]` on `axiom polyId : ∀ (A : Type 0), A → A`, with ZERO assumptions!
-/
theorem polyIdAx_addDecl_exec_allKernelEnv :
    ∃ (g' : Nat → UInt32) (m' : ByteMem),
      byteExecRaw allKernelEnv 400 rawBody_chk_add_decl
        [1, 1, 0, 0, 5, 0, 0, 0] g6 m6 = some ([1], g', m') ∧
      g' 2 = 3 ∧ g' 3 = 9 ∧ g' 5 = 2 ∧ g' 6 = 0 ∧ g' 10 = 0x3B000000 := by
  obtain ⟨hg6, hm6⟩ := sync_step6
  obtain ⟨m', hExec, _⟩ := fCall_sound witnessAstEnv_matches_allKernelEnv hm6 rfl
    (spec := spec_248) rfl dec_248 rfl fStepPolyAdd_ok
  rw [hg6] at hExec
  exact ⟨lGet fgPoly, m', hExec, fgPoly_vals⟩

set_option maxRecDepth 8192 in
/--
  **Assumption-Free Real-Bytecode Execution Witness (`betaId_addDecl_exec_allKernelEnv`)**:
  Starting from `(g10, m10)` (produced by 10 real Wasm32 allocation steps from `postInitMem`),
  the exact compiled Wasm32 `$chk_add_decl` in `Generated.All.allKernelEnv` terminates
  and returns `[1]` on `def betaId : ∀ (A : Type 0), A → A := (λ f, f) (λ A x, x)`,
  with ZERO assumptions!
-/
theorem betaId_addDecl_exec_allKernelEnv :
    ∃ (g' : Nat → UInt32) (m' : ByteMem),
      byteExecRaw allKernelEnv 500 rawBody_chk_add_decl
        [2, 1, 0, 0, 5, 9, 0, 0] g10 m10 = some ([1], g', m') ∧
      g' 2 = 3 ∧ g' 3 = 14 ∧ g' 5 = 2 ∧ g' 6 = 0 ∧ g' 10 = 0x3B000000 := by
  obtain ⟨hg10, hm10⟩ := sync_step10
  obtain ⟨m', hExec, _⟩ := fCall_sound witnessAstEnv_matches_allKernelEnv hm10 rfl
    (spec := spec_248) rfl dec_248 rfl fStepBetaAdd_ok
  rw [hg10] at hExec
  exact ⟨lGet fgBeta, m', hExec, fgBeta_vals⟩

end Proofs.KernelWitness
