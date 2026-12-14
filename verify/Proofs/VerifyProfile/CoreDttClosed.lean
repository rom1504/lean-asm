import Proofs.VerifyProfile.CoreDttClosedOps

/-!
  `Proofs.VerifyProfile.CoreDttClosed` — Wave 28 Track B1 Flagship Assembly:
  Assembles all Phase A + Phase B real-bytecode discharges on `GeneratedVerify.verifyKernelEnv`
  (359/359 auto-decoded, **0 `call_indirect`**, **0 NbE**, **0 VM-Nat**):
  - **16/16** recursive Core DTT steps closed (0 open recursive steps!)
  - **10/18** `VerifyDefEqCoreCallees` discharged from real bytecode:
    `hBudget56`, `hWhnfCoreNonZero`, `hLeaf`, `hLevelsEquiv`, `hSpine`,
    `hNotProof`, `hMatchNatOp`, `hInferOnly`, `hIsProp`, `hGetDefDecl`
  - **4/11** `WhnfEvalAuxOps` + `hSetErr` discharged from real bytecode:
    `r2CtxFor_pwp`, `spaPush_pwp`, `rebuildApp_pwp`, `hBetaBlock`, `hSetErr`
  - `VerifyKnotAuxOps.cachePut_pwp` discharged + all cross-bundle duplicates
    (`statInc_inv`, `lvlSucc_pwp`, `mkSort_pwp`, `hSpaStat`) unified!

  Flagship Theorems:
  - `verifyKernelEnv_core_dtt_closed_sound`
  - `verifyKernelEnv_chk_add_decl_closed_sound`
-/

namespace Proofs.VerifyProfile

open Wasm Wasm.Hoare Kernel Spec Generated.All Generated.Vertical Generated.Decoded
open Proofs.VerticalCore Proofs.VerticalLeaf Proofs.DeclAlloc Proofs.VerticalF2 VerticalSoundnessF2
open Proofs.SubstRec Proofs.VerticalF3 VerticalSoundnessF3 Proofs.CoreDttSound

set_option maxRecDepth 8192 in
private theorem v_h128_closed : GeneratedVerify.verifyKernelEnv FuncId.r2_expr_lbr = some spec_128 := rfl

-- =============================================================================
-- 1. Assemble `VerifyKnotAuxOps`, `InferTypeAuxOps`, `WhnfEvalAuxOps`, & `VerifyDefEqCoreCallees`
-- =============================================================================

def VerifyClosedOps.knotAux {env : VEnv} {Inv : KnotInv env} (O : VerifyClosedOps env Inv) :
    VerifyKnotAuxOps env Inv where
  inv_wsB               := O.inv.inv_wsB
  lctxRestore_arena     := O.inv.lctxRestore_arena
  inv_expr_ready_bounds := O.inv.inv_expr_ready_bounds
  freshEpoch            := O.inv.freshEpoch
  substCtor             := O.inv.substCtor
  substCtor_init        := O.inv.substCtor_init
  substCtor_out         := O.inv.substCtor_out
  hasType_sort          := O.inv.hasType_sort
  forall_dom_sort       := O.inv.forall_dom_sort
  whnf_type_sort        := O.inv.whnf_type_sort
  hasType_closed        := O.inv.hasType_closed
  defEq_weaken          := O.inv.defEq_weaken
  statInc_inv           := O.inv.statInc_inv
  cacheGet_pwp          := O.alc.cacheGet_pwp
  cacheLookup_pwp       := O.alc.cacheLookup_pwp
  cachePut_pwp          := v_cachePut_pwp_verify (fun A hI => (O.inv.hSpBBounds A hI).2) O.inv.cachePut_inv
  instEq_pwp            := O.alc.instEq_pwp
  lctxPush_pwp          := O.alc.lctxPush_pwp
  lctxPushLet_pwp       := O.alc.lctxPushLet_pwp
  mkFVar_pwp            := O.alc.mkFVar_pwp
  mkSort_pwp            := O.alc.mkSort_pwp
  mkForall_pwp          := O.alc.mkForall_pwp
  lvlSucc_pwp           := O.alc.lvlSucc_pwp
  lvlEquiv_pwp          := O.alc.lvlEquiv_pwp
  lvlImax_pwp           := O.alc.lvlImax_pwp
  abstract1_pwp         := O.alc.abstract1_pwp
  instantiate1_pwp      := O.alc.instantiate1_pwp
  checkType_pwpn        := O.alc.checkType_pwpn

theorem VerifyClosedOps.inferTypeAux {env : VEnv} {Inv : KnotInv env} (O : VerifyClosedOps env Inv) :
    InferTypeAuxOps GeneratedVerify.verifyKernelEnv env Inv where
  statInc_inv     := O.inv.statInc_inv
  cachePut_inv    := O.inv.cachePut_inv
  lvlSucc_pwp     := O.alc.lvlSucc_pwp
  mkSort_pwp      := O.alc.mkSort_pwp
  substLevels_pwp := O.alc.substLevels_pwp
  mkNameU32x2_pwp := O.alc.mkNameU32x2_pwp
  mkConst_pwp     := O.alc.mkConst_pwp
  inferProj_pwpn  := O.alc.inferProj_pwpn

theorem VerifyClosedOps.whnfEvalAux {env : VEnv} {Inv : KnotInv env} (O : VerifyClosedOps env Inv) :
    WhnfEvalAuxOps GeneratedVerify.verifyKernelEnv env Inv :=
  WhnfEvalAuxOps.ofDischarge
    verifyKernelEnv_whnfEvalBytecodeEnv verifyKernelEnv_whnfAuxHelperEnv v_h128_closed
    O.inv.hWhnfCache O.inv.hScratchMod O.inv.hSpABounds (fun A hI => (O.inv.hSpBBounds A hI).1)
    (v_call_set_error_whnf O.inv.defEqCacheOps) O.alc.mkApp_spa_pwp O.inv.hSpaStat
    O.alc.instRevClosed_spa_pwp O.inv.hWsBMod
    O.wd.cacheStore_pwp O.alc.inst1_spa_pwp O.inv.lctxVal_sound O.wd.hProjConstBlock O.wd.hLoopRest

private theorem v_whnf_call_of_knot {env : VEnv} {Inv : KnotInv env} {n : Nat}
    (ih : VerifyKnotState env Inv n) :
    ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ {e : UInt32}, A.exprValid e →
      ∀ {locs rest is Q},
        (∀ m' g' (A' : ArenaValid m' g' env lctx) w, KnotFrame A A' → Inv A' →
          A'.exprValid w → Spec.IsDefEq env lctx (A.denoteExpr e) (A'.denoteExpr w) →
          PWPn GeneratedVerify.verifyKernelEnv n is ⟨locs, g', m', w :: rest⟩ Q) →
        PWPn GeneratedVerify.verifyKernelEnv n (.call FuncId.whnf :: is) ⟨locs, g, m, e :: rest⟩ Q := by
  intro m g lctx A hI e heV locs rest is Q hk
  refine pwpn_call_step_le v_h187 (fun b hb => Option.some.inj (hb.symm.trans v_dec_187')) rfl (ih.whnf A hI e heV) ?_
  intro cb st' hcb hPost rv hrv
  cases hstk : st'.stack with
  | nil => rw [hstk] at hrv; cases hrv
  | cons w _ =>
    rw [hstk, show spec_187.numResults = 1 from rfl] at hrv
    simp only [takeResults, Option.some.injEq] at hrv; subst hrv
    obtain ⟨A', hF', hI', hwV, hDeq⟩ := hPost hcb w (by simp [hstk, takeResults])
    exact hk st'.mem st'.globals A' w hF' hI' hwV hDeq

theorem VerifyClosedOps.defEqCoreCallees {env : VEnv} {Inv : KnotInv env} (O : VerifyClosedOps env Inv)
    {n : Nat} (ih : VerifyKnotState env Inv n) : VerifyDefEqCoreCallees env Inv n :=
  VerifyDefEqCoreCallees.ofDischarge
    ⟨ih.whnfCore, ih.isDefEq, ih.isDefEqTypes⟩
    O.inv.defEqCacheOps O.inv.hgInit (O.wd.hLvl n) (O.wd.hNat n) (O.wd.hStr n)
    O.inv.hConstLvls O.inv.hG41Mod (O.wd.hInferType n) (O.wd.hBinding n)
    (v_call_is_prop (v_whnf_call_of_knot ih) (v_call_infer_type_only O.inv.hG41Mod (O.wd.hInferType n)) (O.wd.hUninst n))
    (v_call_r2_get_def_decl O.inv.hConstFound O.inv.hDefValValid)
    (O.wd.hUnfoldDef n) (O.wd.hEta n) (O.wd.hLitNat n) (O.wd.hLitStr n)
    (O.wd.hStructEta n) (O.wd.hUnit n) O.inv.hProjCong

-- =============================================================================
-- 2. Flagship Closed-Knot Theorems on `GeneratedVerify.verifyKernelEnv`
-- =============================================================================

/-- **Flagship Theorem (`verifyKernelEnv_core_dtt_closed_sound`)**:
    Closes ALL **16/16** mutually recursive Core DTT functions (**0 open recursive steps**,
    **10/18** `DefEqCore` discharged, **4/11** `WhnfEval` + `hSetErr` discharged, `cachePut_pwp`
    discharged, **0 `call_indirect`**, **0 NbE**, **0 VM-Nat**) on real
    **`GeneratedVerify.verifyKernelEnv`** for ALL fuels `n : Nat`! -/
theorem verifyKernelEnv_core_dtt_closed_sound {env : VEnv} {Inv : KnotInv env}
    (O : VerifyClosedOps env Inv) :
    ∀ n : Nat, VerifyKnotState env Inv n
  | 0 => verifyKnotState_zero env Inv
  | n + 1 =>
    let ih := verifyKernelEnv_core_dtt_closed_sound O n
    { inferType := fun A hI e heV heR body hdec => by
        have hEq : body = ⟨9, Proofs.KernelWitness.ast_244⟩ := Option.some.inj (hdec.symm.trans Proofs.KernelWitness.dec_244); subst hEq
        exact infer_type_pwpn verifyKernelEnv_inferTypeBytecodeEnv O.inferTypeAux
          ⟨fun A hI e heV heR => ih.inferType A hI e heV heR _ Proofs.KernelWitness.dec_244, ih.inferApp, ih.inferLam, ih.inferForall, ih.inferLet⟩
          A hI e heV heR
      inferApp    := v_step_infer_app O.knotAux ih
      inferBinder := v_step_infer_binder O.knotAux ih
      inferLam    := v_step_infer_lam ih
      inferForall := v_step_infer_forall ih
      inferLet    := v_step_infer_let O.knotAux ih
      defEqCore   := fun A hI e1 e2 isType h1V h2V body hdec => by
        have hEq : body = body_verify_def_eq_core := Option.some.inj (hdec.symm.trans decode_verify_def_eq_core); subst hEq
        exact verify_r2_is_def_eq_core_pwpn ⟨ih.whnfCore, ih.isDefEq, ih.isDefEqTypes⟩ (O.defEqCoreCallees ih) A hI e1 e2 isType h1V h2V
      defEqCached := fun A hI e1 e2 isType h1V h2V body hdec => by
        have hEq : body = body_verify_def_eq_cached := Option.some.inj (hdec.symm.trans decode_verify_def_eq_cached); subst hEq
        exact verify_r2_is_def_eq_cached_pwpn O.inv.defEqCacheOps ih.defEqCore A hI e1 e2 isType h1V h2V
      isDefEq     := v_step_is_def_eq ih
      isDefEqTypes := v_step_is_def_eq_types ih
      whnfEval    := fun A hI e mode heV _ hdec => verify_whnf_eval_pwpn O.whnfEvalAux O.inv.hSpaStat A hI e mode heV hdec
      whnfCore    := v_step_whnf_core ih
      whnf        := v_step_whnf ih
      ensureSort  := v_step_ensure_sort ih
      inferSort   := v_step_infer_sort ih
      reqDefEqTy  := v_step_require_def_eq_types ih }

/-- Lift `VerifyClosedOps` to `VerifyKernelEnvKnotOps` via `verifyKernelEnv_core_dtt_closed_sound`. -/
def VerifyClosedOps.toKnotOps {env : VEnv} {Inv : KnotInv env} (O : VerifyClosedOps env Inv) :
    VerifyKernelEnvKnotOps env Inv where
  knotAux          := O.knotAux
  inferTypeAux     := O.inferTypeAux
  whnfEvalAux      := O.whnfEvalAux
  hSpaStat         := O.inv.hSpaStat
  defEqCacheOps    := O.inv.defEqCacheOps
  defEqCoreCallees := fun n => O.defEqCoreCallees (verifyKernelEnv_core_dtt_closed_sound O n)

/-- Arbitrary-fuel `$infer_type` (`spec_244`) soundness from `VerifyClosedOps`. -/
theorem verifyKernelEnv_infer_type_closed_sound {env : VEnv} {Inv : KnotInv env}
    (O : VerifyClosedOps env Inv)
    {f : Nat} {m m' : ByteMem} {g g' : Nat → UInt32} {lctx : VLctx} (A : ArenaValid m g env lctx) (hInv : Inv A)
    {e ty : UInt32} (heV : A.exprValid e) (heR : InferReady g (A.denoteExpr e)) (hty : ty ≠ 0)
    (hExec : byteExecRaw GeneratedVerify.verifyKernelEnv f spec_244.rawBytes [e] g m = some ([ty], g', m')) :
    ∃ A' : ArenaValid m' g' env lctx, KnotFrame A A' ∧ Inv A' ∧ A'.exprValid ty ∧ Spec.HasType env lctx (A.denoteExpr e) (A'.denoteExpr ty) :=
  verifyKernelEnv_infer_type_sound O.toKnotOps A hInv heV heR hty hExec

/-- Arbitrary-fuel `$is_def_eq_types` (`spec_204`) soundness from `VerifyClosedOps`. -/
theorem verifyKernelEnv_is_def_eq_types_closed_sound {env : VEnv} {Inv : KnotInv env}
    (O : VerifyClosedOps env Inv)
    {f : Nat} {m m' : ByteMem} {g g' : Nat → UInt32} {lctx : VLctx} (A : ArenaValid m g env lctx) (hInv : Inv A)
    {e1 e2 r : UInt32} (h1V : A.exprValid e1) (h2V : A.exprValid e2) (hr : r ≠ 0)
    (hExec : byteExecRaw GeneratedVerify.verifyKernelEnv f spec_204.rawBytes [e1, e2] g m = some ([r], g', m')) :
    ∃ A' : ArenaValid m' g' env lctx, KnotFrame A A' ∧ Inv A' ∧ Spec.IsDefEq env lctx (A.denoteExpr e1) (A.denoteExpr e2) :=
  verifyKernelEnv_is_def_eq_types_sound O.toKnotOps A hInv h1V h2V hr hExec

/-- Arbitrary-fuel `$whnf` (`spec_187`) soundness from `VerifyClosedOps`. -/
theorem verifyKernelEnv_whnf_closed_sound {env : VEnv} {Inv : KnotInv env}
    (O : VerifyClosedOps env Inv)
    {f : Nat} {m m' : ByteMem} {g g' : Nat → UInt32} {lctx : VLctx} (A : ArenaValid m g env lctx) (hInv : Inv A)
    {e w : UInt32} (heV : A.exprValid e)
    (hExec : byteExecRaw GeneratedVerify.verifyKernelEnv f spec_187.rawBytes [e] g m = some ([w], g', m')) :
    ∃ A' : ArenaValid m' g' env lctx, KnotFrame A A' ∧ Inv A' ∧ A'.exprValid w ∧ Spec.IsDefEq env lctx (A.denoteExpr e) (A'.denoteExpr w) :=
  verifyKernelEnv_whnf_sound O.toKnotOps A hInv heV hExec

/-- **Flagship End-to-End `$chk_add_decl` Theorem (`verifyKernelEnv_chk_add_decl_closed_sound`)**:
    Connects `VerifyClosedOps` directly to real Wasm32 `$chk_add_decl` (`spec_248`) on
    `GeneratedVerify.verifyKernelEnv` -> `Spec.ValidDecl env d ∧ (Spec.ValidEnv env → Spec.ValidEnv (d :: env))`! -/
theorem verifyKernelEnv_chk_add_decl_closed_sound
    {env : VEnv} {Inv : KnotInv env} {f : Nat} {m m' : ByteMem} {g g' : Nat → UInt32}
    (O : VerifyClosedOps env Inv)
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
      (∀ l, A.lvlValid l → A'.lvlValid l ∧ A'.denoteLevel l = A.denoteLevel l) :=
  verifyKernelEnv_chk_add_decl_sound O.toKnotOps hInvOfDecl A hkind hnameLt hgInit hclean60
    htV htReady htNoLp hvInfo hlpBuf hAux hAuxDecl hdidFresh hgCntGt1 hgCntBound hnoGrow hExec

end Proofs.VerifyProfile
