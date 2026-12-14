import Proofs.VerifyProfile.Init
import Proofs.VerifyProfile.InferTypePwpn
import Proofs.VerifyProfile.WhnfEvalPwpn
import Proofs.VerifyProfile.VerifyDefEqCachedPwpn
import Proofs.VerifyProfile.VerifyDefEqCorePwpn
import Proofs.VerifyProfile.VerifyAppBinderLet
import Proofs.VerifyProfile.AuxNoEscapeBr
import Proofs.VerifyProfile.InferAppBinderLetSteps
import Proofs.VerifyProfile.AuxAddDeclVerify
import Proofs.WhnfDefEqSound.RealDefEqCorePwpn
import Proofs.VerticalF3Split.MonoAddDecl
import Proofs.CoreDttSound.ZeroContracts

/-!
  `Proofs.VerifyProfile.CoreDttKnot` — Wave 27 Track B1 Flagship Assembly:
  Closes the 16-function Core DTT mutual-recursion knot on BOTH:
  1. `Generated.All.allKernelEnv` (**0 open recursive steps** in `CoreDttKnotStepContracts` —
     all 16/16 mutually recursive functions discharged from real decoded Wasm32 bytecode!).
  2. `GeneratedVerify.verifyKernelEnv` (359/359 auto-decoded, **0 `call_indirect`**,
     **0 NbE**, **0 VM-Nat**!), culminating in:
     - `verifyKernelEnv_core_dtt_knot_sound` (all 16 functions for all fuels `n : Nat`)
     - `verifyKernelEnv_chk_add_decl_sound` (`$chk_add_decl` acceptance -> `Spec.ValidEnv (d :: env)`)
-/

namespace Proofs.VerifyProfile

open Wasm Wasm.Hoare Kernel Spec Generated.All Generated.Vertical Generated.Decoded
open Proofs.VerticalCore Proofs.VerticalLeaf Proofs.DeclAlloc Proofs.VerticalF2 VerticalSoundnessF2 Proofs.SubstRec Proofs.VerticalF3 VerticalSoundnessF3
open Proofs.CoreDttSound
open Proofs.InferAppBinder (ArenaMono chkInferAppInstrs chkInferBinderInstrs decode_spec_234 decode_spec_240)
open Proofs.WhnfDefEqSound (DefEqCachedInvOps NbeTryDefEqPwpn RealDefEqCorePwpnCallees
  step_defEqCached_of_pwpn step_defEqCore_of_pwpn SpaArgsLayout whnfInstrs)

-- =============================================================================
-- 1. Part A: Closed 16-Function Core DTT Knot on `allKernelEnv` (0 Open Recursive Steps!)
-- =============================================================================

/-- Non-recursive auxiliary/leaf contracts closing ALL 16/16 mutually recursive functions of
    `CoreDttKnotStepContracts` on `Generated.All.allKernelEnv` (**0 open recursive steps**!). -/
structure AllKernelEnvClosedKnotOps (env : VEnv) (Inv : KnotInv env) where
  knotAux         : CoreDttKnotAuxOps env Inv
  inferTypeAux    : InferTypeAuxOps allKernelEnv env Inv
  whnfEvalAux     : WhnfEvalAuxOps allKernelEnv env Inv
  hSpaStat        : ∀ {m m' : ByteMem} {g : Nat → UInt32} {lctx} (A : ArenaValid m g env lctx) (A' : ArenaValid m' g env lctx)
    {spRec spEnd : UInt32} {args : List VExpr},
    SpaArgsLayout A spRec spEnd args → A'.exprValid = A.exprValid → A'.denoteExpr = A.denoteExpr →
    (∀ x : UInt32, 0x2C ≤ x.toNat → m'.read8 x = m.read8 x) → SpaArgsLayout A' spRec spEnd args
  defEqCacheOps   : DefEqCachedInvOps env Inv
  defEqCoreCallees : ∀ n, RealDefEqCorePwpnCallees env Inv n
  nbeHook         : ∀ n, NbeTryDefEqPwpn env Inv n

/-- **Zero-Open-Recursive-Step `CoreDttKnotStepContracts` on `allKernelEnv`**:
    Plugs all four Track A3 + Track B1 real-bytecode step transformers
    (`step_inferType_of_pwpn`, `step_defEqCore_of_pwpn`, `step_defEqCached_of_pwpn`,
    `step_whnfEval_of_pwpn`) into `CoreDttKnotStepContracts`! -/
def allKernelEnv_closed_step_contracts {env : VEnv} {Inv : KnotInv env}
    (O : AllKernelEnvClosedKnotOps env Inv) : CoreDttKnotStepContracts env Inv where
  aux              := O.knotAux
  step_inferType   := step_inferType_of_pwpn O.inferTypeAux
  step_defEqCore   := step_defEqCore_of_pwpn O.defEqCoreCallees
  step_defEqCached := step_defEqCached_of_pwpn O.defEqCacheOps O.nbeHook
  step_whnfEval    := step_whnfEval_of_pwpn O.whnfEvalAux O.hSpaStat

/-- **Flagship `allKernelEnv` Closed-Knot Theorem**:
    Closes all 16/16 mutually recursive Core DTT functions on `Generated.All.allKernelEnv`
    for ALL fuels `n : Nat` with **0 open recursive steps**! -/
theorem allKernelEnv_core_dtt_knot_closed {env : VEnv} {Inv : KnotInv env}
    (O : AllKernelEnvClosedKnotOps env Inv) :
    KnotBytecodeEnv allKernelEnv ∧ ∀ n : Nat, CoreDttKnotState env Inv n :=
  ⟨allKernelEnv_satisfies_knotBytecodeEnv,
   core_dtt_mutual_recursion_knot (allKernelEnv_closed_step_contracts O)⟩

-- =============================================================================
-- 2. Part B: Flagship Core DTT Knot on `GeneratedVerify.verifyKernelEnv`
--    (359/359 Decoded, 0 `call_indirect`, 0 NbE, 0 VM-Nat!)
-- =============================================================================

/-- Minimal non-recursive leaf/auxiliary hypotheses closing ALL **16/16** mutually recursive
    functions of the `VERIFY_PROFILE=1` Core DTT knot on `GeneratedVerify.verifyKernelEnv`:
    - **0 open recursive steps** (all 16/16 functions proved from real decoded Wasm32 bytecode!)
    - **ZERO `NbeTryDefEqPwpn`** (eliminated by `GeneratedVerify.spec_{202,205}`)
    - **ZERO `VmTryEvalNatRecPwpn`** (eliminated by `GeneratedVerify.spec_183`)
    - **ZERO `call_indirect`** (certified by `verifyKernelEnv_no_callIndirect`) -/
structure VerifyKernelEnvKnotOps (env : VEnv) (Inv : KnotInv env) where
  knotAux          : VerifyKnotAuxOps env Inv
  inferTypeAux     : InferTypeAuxOps GeneratedVerify.verifyKernelEnv env Inv
  whnfEvalAux      : WhnfEvalAuxOps GeneratedVerify.verifyKernelEnv env Inv
  hSpaStat         : ∀ {m m' : ByteMem} {g : Nat → UInt32} {lctx} (A : ArenaValid m g env lctx) (A' : ArenaValid m' g env lctx)
    {spRec spEnd : UInt32} {args : List VExpr},
    SpaArgsLayout A spRec spEnd args → A'.exprValid = A.exprValid → A'.denoteExpr = A.denoteExpr →
    (∀ x : UInt32, 0x2C ≤ x.toNat → m'.read8 x = m.read8 x) → SpaArgsLayout A' spRec spEnd args
  defEqCacheOps    : DefEqCachedInvOps env Inv
  defEqCoreCallees : ∀ n, VerifyDefEqCoreCallees env Inv n

/-- **Flagship Theorem (`verifyKernelEnv_core_dtt_knot_sound`)**:
    Closes ALL **16/16** mutually recursive Core DTT functions (**0 open recursive steps**)
    directly on real **`GeneratedVerify.verifyKernelEnv`** (359/359 auto-decoded,
    **0 `call_indirect`**, **0 NbE**, **0 VM-Nat**) for ALL fuels `n : Nat`! -/
theorem verifyKernelEnv_core_dtt_knot_sound {env : VEnv} {Inv : KnotInv env}
    (O : VerifyKernelEnvKnotOps env Inv) :
    ∀ n : Nat, VerifyKnotState env Inv n
  | 0 => verifyKnotState_zero env Inv
  | n + 1 =>
    let ih := verifyKernelEnv_core_dtt_knot_sound O n
    { inferType := fun A hI e heV heR body hdec => by
        have hEq : body = ⟨9, Proofs.KernelWitness.ast_244⟩ := Option.some.inj (hdec.symm.trans Proofs.KernelWitness.dec_244); subst hEq
        exact infer_type_pwpn verifyKernelEnv_inferTypeBytecodeEnv O.inferTypeAux
          ⟨fun A hI e heV heR => ih.inferType A hI e heV heR _ Proofs.KernelWitness.dec_244, ih.inferApp, ih.inferLam, ih.inferForall, ih.inferLet⟩
          A hI e heV heR
      inferApp := v_step_infer_app O.knotAux ih
      inferBinder := v_step_infer_binder O.knotAux ih
      inferLam := v_step_infer_lam ih
      inferForall := v_step_infer_forall ih
      inferLet := v_step_infer_let O.knotAux ih
      defEqCore := fun A hI e1 e2 isType h1V h2V body hdec => by
        have hEq : body = body_verify_def_eq_core := Option.some.inj (hdec.symm.trans decode_verify_def_eq_core); subst hEq
        exact verify_r2_is_def_eq_core_pwpn ⟨ih.whnfCore, ih.isDefEq, ih.isDefEqTypes⟩ (O.defEqCoreCallees n) A hI e1 e2 isType h1V h2V
      defEqCached := fun A hI e1 e2 isType h1V h2V body hdec => by
        have hEq : body = body_verify_def_eq_cached := Option.some.inj (hdec.symm.trans decode_verify_def_eq_cached); subst hEq
        exact verify_r2_is_def_eq_cached_pwpn O.defEqCacheOps ih.defEqCore A hI e1 e2 isType h1V h2V
      isDefEq := v_step_is_def_eq ih
      isDefEqTypes := v_step_is_def_eq_types ih
      whnfEval := fun A hI e mode heV _ hdec => verify_whnf_eval_pwpn O.whnfEvalAux O.hSpaStat A hI e mode heV hdec
      whnfCore := v_step_whnf_core ih
      whnf := v_step_whnf ih
      ensureSort := v_step_ensure_sort ih
      inferSort := v_step_infer_sort ih
      reqDefEqTy := v_step_require_def_eq_types ih }

-- =============================================================================
-- 3. Arbitrary-Fuel `$infer_type`, `$is_def_eq_types`, `$whnf` & `$chk_add_decl`
--    on `GeneratedVerify.verifyKernelEnv`
-- =============================================================================

/-- Arbitrary-fuel `$infer_type` (`spec_244`) soundness on `GeneratedVerify.verifyKernelEnv`. -/
theorem verifyKernelEnv_infer_type_sound {env : VEnv} {Inv : KnotInv env}
    (O : VerifyKernelEnvKnotOps env Inv)
    {f : Nat} {m m' : ByteMem} {g g' : Nat → UInt32} {lctx : VLctx} (A : ArenaValid m g env lctx) (hInv : Inv A)
    {e ty : UInt32} (heV : A.exprValid e) (heR : InferReady g (A.denoteExpr e)) (hty : ty ≠ 0)
    (hExec : byteExecRaw GeneratedVerify.verifyKernelEnv f spec_244.rawBytes [e] g m = some ([ty], g', m')) :
    ∃ A' : ArenaValid m' g' env lctx, KnotFrame A A' ∧ Inv A' ∧ A'.exprValid ty ∧ Spec.HasType env lctx (A.denoteExpr e) (A'.denoteExpr ty) := by
  unfold byteExecRaw at hExec
  cases hdec : Decode.decodeBody spec_244.rawBytes with
  | none => rw [hdec] at hExec; cases hExec
  | some body =>
    rw [hdec] at hExec; dsimp only at hExec
    cases hev : byteEvalInstrs GeneratedVerify.verifyKernelEnv f body.instrs ⟨initLocals [e], g, m, []⟩ with
    | trap _ => rw [hev] at hExec; cases hExec
    | ok c st' =>
      rw [hev] at hExec
      have hPost := (verifyKernelEnv_core_dtt_knot_sound O f).inferType A hInv e heV (inferReady_to0 heR) body hdec f (Nat.le_refl f) c st' hev
      cases c with | br _ => cases hExec | normal | ret =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hExec; obtain ⟨hstk, rfl, rfl⟩ := hExec
        exact hPost (by simp) ty (by simp [hstk, takeResults]) hty

/-- Zero-assumption `DeclAllocContract` directly on `GeneratedVerify.verifyKernelEnv`. -/
private theorem v_spec4_eq : spec_4 = { numParams := 3, numResults := 0, rawBytes := rawBody_set_error } := rfl
private theorem v_spec213_eq : spec_213 = { numParams := 1, numResults := 1, rawBytes := rawBody_chk_decl_addr } := rfl
private theorem v_spec216_eq : spec_216 = { numParams := 0, numResults := 1, rawBytes := rawBody_chk_decl_alloc } := rfl
set_option maxRecDepth 8192 in private theorem v_h213 : GeneratedVerify.verifyKernelEnv FuncId.chk_decl_addr = some spec_213 := rfl
set_option maxRecDepth 8192 in private theorem v_h216 : GeneratedVerify.verifyKernelEnv FuncId.chk_decl_alloc = some spec_216 := rfl

theorem verifyKernelEnv_declAllocContract : DeclAllocContract GeneratedVerify.verifyKernelEnv := by
  have h4 : GeneratedVerify.verifyKernelEnv FuncId.set_error = some { numParams := 3, numResults := 0, rawBytes := rawBody_set_error } := by rw [v_h4, v_spec4_eq]
  have h213 : GeneratedVerify.verifyKernelEnv FuncId.chk_decl_addr = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_decl_addr } := by rw [v_h213, v_spec213_eq]
  have h216 : GeneratedVerify.verifyKernelEnv 216 = some { numParams := 0, numResults := 1, rawBytes := rawBody_chk_decl_alloc } := by
    change GeneratedVerify.verifyKernelEnv FuncId.chk_decl_alloc = _; rw [v_h216, v_spec216_eq]
  exact ⟨fun spec hsp => by rw [h216] at hsp; cases hsp; exact ⟨rfl, rfl⟩,
    fun f m g spec body cc st' did hsp hdec hsz hgInit hev htake hne0 =>
      Proofs.DeclAlloc.chk_decl_alloc_sound h4 h213 h216 hsp hdec hsz hgInit hev htake hne0⟩

private theorem v_subEnv_ite {f k : Nat} {s s0 : FuncSpec} {rest : Option FuncSpec}
    (h1 : GeneratedVerify.verifyKernelEnv k = some s0)
    (hrest : rest = some s → GeneratedVerify.verifyKernelEnv f = some s)
    (h : (if (f == k) = true then some s0 else rest) = some s) :
    GeneratedVerify.verifyKernelEnv f = some s := by
  by_cases hfk : (f == k) = true
  · simp only [hfk, ↓reduceIte, Option.some.injEq] at h; rw [beq_iff_eq.mp hfk, ← h]; exact h1
  · simp only [hfk] at h; exact hrest h

private theorem v_subEnv_ite_skip {f k : Nat} {s s0 : FuncSpec} {rest : Option FuncSpec}
    (hne : f ≠ k) (hrest : rest = some s → GeneratedVerify.verifyKernelEnv f = some s)
    (h : (if (f == k) = true then some s0 else rest) = some s) :
    GeneratedVerify.verifyKernelEnv f = some s := by
  simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte] at h; exact hrest h

set_option maxRecDepth 16384 in
/-- Zero-assumption inclusion of ALL 89 identical functions (`f ∉ {90, 183, 202, 205}`, where
    `VERIFY_PROFILE=1` replaces WASI `v128` SIMD / `call_indirect` with scalar / no-op bytecode)
    from `verticalEnvCore` into `GeneratedVerify.verifyKernelEnv`. -/
theorem subEnv_verticalEnvCore_verify_core :
    ∀ f s, f ≠ 90 → f ≠ 183 → f ≠ 202 → f ≠ 205 → verticalEnvCore f = some s → GeneratedVerify.verifyKernelEnv f = some s := by
  intro f s h90 h183 h202 h205 h; unfold verticalEnvCore at h
  by_cases h131 : f = 131
  · subst h131; simp at h
  · by_cases h135 : f = 135
    · subst h135; simp at h
    · simp only [beq_false_of_ne h131, beq_false_of_ne h135, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at h
      unfold verticalEnv at h; revert h
      repeat (first | refine v_subEnv_ite rfl ?_ | refine v_subEnv_ite_skip h90 ?_ | refine v_subEnv_ite_skip h183 ?_ | refine v_subEnv_ite_skip h202 ?_ | refine v_subEnv_ite_skip h205 ?_ | refine v_subEnv_ite_skip h131 ?_ | refine v_subEnv_ite_skip h135 ?_)
      intro h; cases h

private theorem knotFrame_to_declMonoInv {m0 m1 m2 : ByteMem} {g0 g1 g2 : Nat → UInt32} {env : VEnv}
    {A1 : ArenaValid m1 g1 env []} {A2 : ArenaValid m2 g2 env []}
    (hI : DeclMonoInv m0 g0 A1) (hF : KnotFrame A1 A2) : DeclMonoInv m0 g0 A2 :=
  ⟨hF.2.2.1.trans hI.1, hF.2.2.2.2.2.1.trans hI.2.1,
   memAgreeOn_trans hI.2.2.1 hF.2.2.2.2.2.2.2.1,
   memAgreeOn_trans hI.2.2.2.1 hF.2.2.2.2.2.2.2.2.1,
   hF.2.2.2.2.2.2.2.2.2.2 hI.2.2.2.2⟩

private theorem v_spec243_eq : spec_243.rawBytes = rawBody_chk_infer_let := rfl

/-- Lift `VerifyKernelEnvKnotOps` to `F3MonoContractsFor GeneratedVerify.verifyKernelEnv env (DeclMonoInv m0 g0)`.
    Uses `noEscapeBr_verify_183` (0 `hNoBr183` assumption!). -/
theorem verifyKernelEnv_f3MonoContracts {env : VEnv} {Inv : KnotInv env} {m0 : ByteMem} {g0 : Nat → UInt32}
    (O : VerifyKernelEnvKnotOps env Inv)
    (hInvOfDecl : ∀ {m g} (A : ArenaValid m g env []), DeclMonoInv m0 g0 A → Inv A) :
    F3MonoContractsFor GeneratedVerify.verifyKernelEnv env (DeclMonoInv m0 g0) where
  declAlloc := verifyKernelEnv_declAllocContract
  whnfEval := ⟨fun spec hsp => by rw [show GeneratedVerify.verifyKernelEnv 183 = some GeneratedVerify.spec_183 from v_h183] at hsp; cases hsp; exact ⟨rfl, rfl⟩,
    fun f m g A e w spec body cc st' hsp hdec hDM heV hev htk _ => by
      rw [show GeneratedVerify.verifyKernelEnv 183 = some GeneratedVerify.spec_183 from v_h183] at hsp; cases hsp
      have hcc := noEscapeBr_normal_or_ret (noEscapeBr_verify_183 body hdec) hev
      have hP := (verifyKernelEnv_core_dtt_knot_sound O f).whnfEval A (hInvOfDecl A hDM) e 1 heV body hdec f (Nat.le_refl f) cc st' hev
      obtain ⟨A', hF, _, hwV, hDeq⟩ := hP hcc w htk
      exact ⟨hF.2.2.2.1, hF.2.2.2.2.1, hF.2.2.2.2.2.2.1, A', hF.1, knotFrame_to_declMonoInv hDM hF, hwV, hDeq⟩⟩
  defEqCached := ⟨fun spec hsp => by rw [show GeneratedVerify.verifyKernelEnv 205 = some GeneratedVerify.spec_205 from v_h205] at hsp; cases hsp; exact ⟨rfl, rfl⟩,
    fun f m g A e1 e2 isType r spec body cc st' hsp hdec hDM h1V h2V hev htk hrNe => by
      rw [show GeneratedVerify.verifyKernelEnv 205 = some GeneratedVerify.spec_205 from v_h205] at hsp; cases hsp
      have hEq : body = body_verify_def_eq_cached := Option.some.inj (hdec.symm.trans decode_verify_def_eq_cached); subst hEq
      have hcc := noEscapeBr_normal_or_ret noEscapeBr_verify_205 hev
      have hP := (verifyKernelEnv_core_dtt_knot_sound O f).defEqCached A (hInvOfDecl A hDM) e1 e2 isType h1V h2V _ decode_verify_def_eq_cached f (Nat.le_refl f) cc st' hev
      obtain ⟨A', hF, _, hDeq⟩ := hP hcc r htk
      exact ⟨hF.2.2.2.1, hF.2.2.2.2.1, hF.2.2.2.2.2.2.1, ⟨A', hF.1, knotFrame_to_declMonoInv hDM hF⟩, hDeq hrNe⟩⟩
  inferApp := ⟨fun spec hsp => by rw [show GeneratedVerify.verifyKernelEnv 234 = some spec_234 from v_h234] at hsp; cases hsp; exact ⟨rfl, rfl⟩,
    fun f m g A e ty spec body cc st' hsp hdec hDM heV _ heR hcc hev htk hne => by
      rw [show GeneratedVerify.verifyKernelEnv 234 = some spec_234 from v_h234] at hsp; cases hsp
      have hEq : body = ⟨17, chkInferAppInstrs⟩ := Option.some.inj (hdec.symm.trans decode_spec_234); subst hEq
      have hP := (verifyKernelEnv_core_dtt_knot_sound O f).inferApp A (hInvOfDecl A hDM) e heV (inferReady_to0 heR) f (Nat.le_refl f) cc st' hev
      obtain ⟨A', hF, _, htyV, hHas⟩ := hP hcc ty htk hne
      exact ⟨hF.2.2.2.1, hF.2.2.2.2.1, hF.2.2.2.2.2.2.1, A', hF.1, knotFrame_to_declMonoInv hDM hF, htyV, hHas⟩⟩
  inferBinder := ⟨fun spec hsp => by rw [show GeneratedVerify.verifyKernelEnv 240 = some spec_240 from v_h240] at hsp; cases hsp; exact ⟨rfl, rfl⟩,
    fun f m g A e isF ty spec body cc st' hsp hdec hDM heV _ heR hcc hev htk hne => by
      rw [show GeneratedVerify.verifyKernelEnv 240 = some spec_240 from v_h240] at hsp; cases hsp
      have hEq : body = ⟨14, chkInferBinderInstrs⟩ := Option.some.inj (hdec.symm.trans decode_spec_240); subst hEq
      have hP := (verifyKernelEnv_core_dtt_knot_sound O f).inferBinder A (hInvOfDecl A hDM) e isF heV heR f (Nat.le_refl f) cc st' hev
      obtain ⟨A', hF, _, htyV, hHas⟩ := hP hcc ty htk hne
      exact ⟨hF.2.2.2.1, hF.2.2.2.2.1, hF.2.2.2.2.2.2.1, A', hF.1, knotFrame_to_declMonoInv hDM hF, htyV, hHas⟩⟩
  inferLet := ⟨fun spec hsp => by rw [show GeneratedVerify.verifyKernelEnv 243 = some spec_243 from v_h243] at hsp; cases hsp; exact ⟨rfl, rfl⟩,
    fun f m g A e ty spec body cc st' hsp hdec hDM heV _ heR hcc hev htk hne => by
      rw [show GeneratedVerify.verifyKernelEnv 243 = some spec_243 from v_h243] at hsp; cases hsp
      rw [v_spec243_eq] at hdec
      have hEq : body = body_chk_infer_let := Option.some.inj (hdec.symm.trans decode_chk_infer_let); subst hEq
      have hP := (verifyKernelEnv_core_dtt_knot_sound O f).inferLet A (hInvOfDecl A hDM) e heV heR f (Nat.le_refl f) cc st' hev
      obtain ⟨A', hF, _, htyV, hHas⟩ := hP hcc ty htk hne
      exact ⟨hF.2.2.2.1, hF.2.2.2.2.1, hF.2.2.2.2.2.2.1, A', hF.1, knotFrame_to_declMonoInv hDM hF, htyV, hHas⟩⟩

/-- Arbitrary-fuel `$is_def_eq_types` (`spec_204`) soundness on `GeneratedVerify.verifyKernelEnv`. -/
theorem verifyKernelEnv_is_def_eq_types_sound {env : VEnv} {Inv : KnotInv env}
    (O : VerifyKernelEnvKnotOps env Inv)
    {f : Nat} {m m' : ByteMem} {g g' : Nat → UInt32} {lctx : VLctx} (A : ArenaValid m g env lctx) (hInv : Inv A)
    {e1 e2 r : UInt32} (h1V : A.exprValid e1) (h2V : A.exprValid e2) (hr : r ≠ 0)
    (hExec : byteExecRaw GeneratedVerify.verifyKernelEnv f spec_204.rawBytes [e1, e2] g m = some ([r], g', m')) :
    ∃ A' : ArenaValid m' g' env lctx, KnotFrame A A' ∧ Inv A' ∧ Spec.IsDefEq env lctx (A.denoteExpr e1) (A.denoteExpr e2) := by
  have hdec204 : Decode.decodeBody spec_204.rawBytes = some ⟨0, [.localGet 0, .localGet 1, .i32Const 1, .call FuncId.r2_is_def_eq_cached]⟩ := rfl
  obtain ⟨c, st', hc, hstk, rfl, rfl, hPost⟩ := byteExecRaw_of_forall_pwpn
    (fun b hb => Option.some.inj (hb.symm.trans hdec204))
    (fun n => (verifyKernelEnv_core_dtt_knot_sound O n).isDefEqTypes A hInv e1 e2 h1V h2V) hExec
  obtain ⟨A', hF, hInv', hDeq⟩ := hPost hc r (by simp [hstk, takeResults]); exact ⟨A', hF, hInv', hDeq hr⟩

/-- Arbitrary-fuel `$whnf` (`spec_187`) soundness on `GeneratedVerify.verifyKernelEnv`. -/
theorem verifyKernelEnv_whnf_sound {env : VEnv} {Inv : KnotInv env}
    (O : VerifyKernelEnvKnotOps env Inv)
    {f : Nat} {m m' : ByteMem} {g g' : Nat → UInt32} {lctx : VLctx} (A : ArenaValid m g env lctx) (hInv : Inv A)
    {e w : UInt32} (heV : A.exprValid e)
    (hExec : byteExecRaw GeneratedVerify.verifyKernelEnv f spec_187.rawBytes [e] g m = some ([w], g', m')) :
    ∃ A' : ArenaValid m' g' env lctx, KnotFrame A A' ∧ Inv A' ∧ A'.exprValid w ∧ Spec.IsDefEq env lctx (A.denoteExpr e) (A'.denoteExpr w) := by
  have hdec187 : Decode.decodeBody spec_187.rawBytes = some ⟨0, Proofs.WhnfDefEqSound.whnfInstrs⟩ := rfl
  obtain ⟨c, st', hc, hstk, rfl, rfl, hPost⟩ := byteExecRaw_of_forall_pwpn
    (fun b hb => Option.some.inj (hb.symm.trans hdec187))
    (fun n => (verifyKernelEnv_core_dtt_knot_sound O n).whnf A hInv e heV) hExec
  exact hPost hc w (by simp [hstk, takeResults])

/-- Helper environment agreeing with `GeneratedVerify.verifyKernelEnv` on ALL functions outside
    `{90, 183, 202, 205}` and with `verticalEnvCore` on `{90, 183, 202, 205}`. -/
def verifyEnvCompat : ModuleEnv :=
  fun f => if f == 90 || f == 183 || f == 202 || f == 205 then verticalEnvCore f else GeneratedVerify.verifyKernelEnv f

theorem subEnv_verticalEnvCore_verifyEnvCompat : SubEnv verticalEnvCore verifyEnvCompat := by
  intro f s h; unfold verifyEnvCompat
  by_cases h90 : f = 90
  · subst h90; simpa using h
  · by_cases h183 : f = 183
    · subst h183; simpa using h
    · by_cases h202 : f = 202
      · subst h202; simpa using h
      · by_cases h205 : f = 205
        · subst h205; simpa using h
        · simp only [beq_false_of_ne h90, beq_false_of_ne h183, beq_false_of_ne h202, beq_false_of_ne h205, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
          exact subEnv_verticalEnvCore_verify_core f s h90 h183 h202 h205 h

theorem verifyEnvCompat_declAllocContract : DeclAllocContract verifyEnvCompat := by
  have h4 : verifyEnvCompat FuncId.set_error = some { numParams := 3, numResults := 0, rawBytes := rawBody_set_error } := by
    unfold verifyEnvCompat; rw [ite_eq_right (by decide)]; rw [v_h4, v_spec4_eq]
  have h213 : verifyEnvCompat FuncId.chk_decl_addr = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_decl_addr } := by
    unfold verifyEnvCompat; rw [ite_eq_right (by decide)]; rw [v_h213, v_spec213_eq]
  have h216 : verifyEnvCompat 216 = some { numParams := 0, numResults := 1, rawBytes := rawBody_chk_decl_alloc } := by
    unfold verifyEnvCompat; rw [ite_eq_right (by decide)]
    change GeneratedVerify.verifyKernelEnv FuncId.chk_decl_alloc = _; rw [v_h216, v_spec216_eq]
  exact ⟨fun spec hsp => by rw [h216] at hsp; cases hsp; exact ⟨rfl, rfl⟩,
    fun f m g spec body cc st' did hsp hdec hsz hgInit hev htake hne0 =>
      Proofs.DeclAlloc.chk_decl_alloc_sound h4 h213 h216 hsp hdec hsz hgInit hev htake hne0⟩

/-- **Flagship End-to-End `$chk_add_decl` Theorem on `GeneratedVerify.verifyKernelEnv`**:
    Connects `verifyKernelEnv_core_dtt_knot_sound` (16/16 closed, 0 open recursive steps,
    0 `call_indirect`, 0 NbE, 0 VM-Nat) directly to real Wasm32 `$chk_add_decl` (`spec_248`) ->
    `Spec.ValidDecl env d ∧ (Spec.ValidEnv env → Spec.ValidEnv (d :: env))`!
    **ZERO `hNoBr183`**, **ZERO `hCompatF3`**, **ZERO `hCompatExec`**, **ZERO `IsMonoF3Expr`**! -/
theorem verifyKernelEnv_chk_add_decl_sound
    {env : VEnv} {Inv : KnotInv env} {f : Nat} {m m' : ByteMem} {g g' : Nat → UInt32}
    (O : VerifyKernelEnvKnotOps env Inv)
    (hInvOfDecl : ∀ {m1 g1} (A1 : ArenaValid m1 g1 env []), DeclMonoInv m g A1 → Inv A1)
    (A : ArenaValid m g env [])
    {kind name lpsOff lpsLen typeE valE hints reqProp : UInt32}
    (hkind : kind = 1 ∨ kind = 2 ∨ (kind = 3 ∧ reqProp = 1))
    (hnameLt : name.toNat < 2097151)
    (hgInit : 1 < (g 5).toNat ∨ g 40 = 65535)
    (hclean60 : m.read32 60 = 0)
    (htV : A.exprValid typeE)
    (htReady : InferReady g (A.denoteExpr typeE))
    (htNoLp : exprHasLpBit m typeE = false)
    (hvInfo : kind ≠ 1 →
      A.exprValid valE ∧ InferReady g (A.denoteExpr valE) ∧ exprHasLpBit m valE = false ∧
      ((A.denoteExpr valE).tag ≠ 5 ∨ (A.denoteExpr typeE).tag ≠ 6))
    (hlpBuf : lpsLen.toNat = 0 ∨ (0x3C ≤ lpsOff.toNat ∧ lpsOff.toNat + lpsLen.toNat * 4 ≤ 0x05000000))
    (hAux : AuxDisjExpr A)
    (hAuxDecl : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat →
      let did' := m.read32 (envHtAddr slot)
      did' ≠ 0 → (m.read32 (declAddr did' + 12)).toNat = 0 ∨
        (m.read32 (declAddr did' + 8)).toNat + (m.read32 (declAddr did' + 12)).toNat * 4 ≤ 0x32800000)
    (hdidFresh : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat → m.read32 (envHtAddr slot) ≠ g 5)
    (hgCntGt1 : ¬(g 5 + 1 ≤ 1)) (hgCntBound : (g 5 + 1).toNat ≤ declMaxEntries)
    (hnoGrow : ¬(g 40 < 0xFFFFF ∧ g 40 >>> 1 < g 5 + 1))
    (hExec : byteExecRaw GeneratedVerify.verifyKernelEnv f rawBody_chk_add_decl
      [kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp] g m = some ([1], g', m')) :
    let lps := readU32ListFrom m lpsOff 0 lpsLen.toNat
    let d := mkDeclOfKind kind name lps (A.denoteExpr typeE) (A.denoteExpr valE) hints
    Spec.ValidDecl env d ∧ (Spec.ValidEnv env → Spec.ValidEnv (d :: env)) ∧
    g' 5 = g 5 + 1 ∧ g' 40 = g 40 ∧
    ∃ A' : ArenaValid m' g' (d :: env) [],
      (∀ e, A.exprValid e → A'.exprValid e ∧ A'.denoteExpr e = A.denoteExpr e) ∧
      (∀ l, A.lvlValid l → A'.lvlValid l ∧ A'.denoteLevel l = A.denoteLevel l) := by
  obtain ⟨_, st', _, hev, hstk, hg', hm'⟩ := Proofs.ByteSteps.byteExecRaw_inv decode_chk_add_decl hExec
  rw [← hg', ← hm']
  have hstk1 : takeResults 1 st'.stack = some [1] := by simp [hstk, takeResults]
  obtain ⟨hfreshName, htypeClosed, hvalClosedFn, hlpsNodup, htypeLpOk, f5, hev5⟩ :=
    eval_chk_add_decl_header_verify A hnameLt hgInit htV htNoLp (fun hk => (hvInfo hk).1) hev hstk1
  obtain ⟨f6, loc6, g6, m6, A6, hloc6, hMono6, hInv6, hValid, hev6⟩ :=
    eval_chk_add_decl_typing_verify (verifyKernelEnv_core_dtt_knot_sound O) hInvOfDecl A
      (DeclMonoInv.init A hAux) hkind htV htReady hvInfo hfreshName htypeClosed hvalClosedFn hlpsNodup htypeLpOk hev5 hstk1
  have hagreeTail : ∀ fidx, isAddDeclTailFn fidx = true → GeneratedVerify.verifyKernelEnv fidx = verifyEnvCompat fidx := by
    intro fidx hid; unfold verifyEnvCompat
    have hnot : (fidx == 90 || fidx == 183 || fidx == 202 || fidx == 205) = false := by
      simp only [isAddDeclTailFn, Bool.or_eq_true, beq_iff_eq] at hid
      repeat (rcases hid with hid | rfl)
      all_goals ((try cases hid); rfl)
    simp only [hnot, Bool.false_eq_true, ↓reduceIte]
  rw [byteEvalInstrs_addDeclTail_congr hagreeTail] at hev6
  obtain ⟨did, mS6, hdid0, hdidEq, hdidLt, gA, hgA, hm1Size, hm1Agree,
      hdName, hdLpOff, hdLpLen, hdTy, hdLpsEq, hdTyEq, hdNameEq, f8, hev8⟩ :=
    eval_chk_add_decl_alloc_store_mono subEnv_verticalEnvCore_verifyEnvCompat verifyEnvCompat_declAllocContract
      A A6 hkind hInv6.1 hInv6.2.1 hgInit hloc6 hev6 hstk1
  exact eval_chk_add_decl_insert_finish_mono subEnv_verticalEnvCore_verifyEnvCompat A A6 hMono6 hInv6
    hnameLt hclean60 htV hlpBuf hAuxDecl hdidFresh hgCntGt1 hgCntBound hnoGrow hfreshName hValid
    hdid0 hdidEq hdidLt hgA hm1Size hm1Agree hdName hdLpOff hdLpLen hdTy hdLpsEq hdTyEq hdNameEq hev8 hstk1

end Proofs.VerifyProfile
