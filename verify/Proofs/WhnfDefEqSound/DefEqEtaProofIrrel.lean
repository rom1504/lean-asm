import Wasm.Hoare
import Wasm.VCG
import Generated.Decoded.DefEqCache
import Proofs.WhnfDefEqSound.WhnfCore

/-!
  `Proofs.WhnfDefEqSound.DefEqEtaProofIrrel` — Wave 24 Track 3 (`E2`):
  Real Wasm32 Bytecode Soundness for `Spec.IsDefEq.proofIrrel` and `Spec.IsDefEq.eta`
  directly on auto-decoded `Generated.Decoded.body_r2_is_def_eq_core` (func 202) and
  `$r2_def_eq_eta` (`spec_201`, 91 bytes).

  1. Pure mathematical Eta lemmas (`instantiate1At_liftBVars_eq`, `occursFVar_liftBVars`,
     `isDefEq_of_eta_body` deriving `IsDefEq env lctx (.lam nm dom body bi') other`
     directly from `Spec.IsDefEq.eta` + `Spec.IsDefEq.lam`).
  2. Exact `rfl` decode (`decode_r2_def_eq_eta`) and real-bytecode `PWP` soundness
     (`r2_def_eq_eta_pwp`) for `$r2_def_eq_eta` (`spec_201`).
  3. Exact `rfl` slice verification (`body_r2_is_def_eq_core_has_proof_irrel`) and
     real-bytecode `PWP` soundness (`r2_def_eq_proof_irrel_branch_pwp`) for the
     proof-irrelevance branch of `Generated.Decoded.body_r2_is_def_eq_core` →
     **`Spec.IsDefEq.proofIrrel`**.
  4. Exact `rfl` slice verification (`body_r2_is_def_eq_core_has_eta_branches`) and
     real-bytecode `PWP` soundness (`r2_def_eq_eta_branches_pwp`) for BOTH symmetric
     Eta branches of `Generated.Decoded.body_r2_is_def_eq_core` → **`Spec.IsDefEq.eta`**.
-/

namespace Proofs.WhnfDefEqSound

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated.All Generated.Vertical Generated.Decoded
open Proofs.VerticalCore Proofs.VerticalLeaf Proofs.DeclAlloc

-- =============================================================================
-- 1. Pure Mathematical Eta Lemmas (`Spec.IsDefEq.eta` + `Spec.IsDefEq.lam`)
-- =============================================================================

/-- Instantiating at depth `d` cancels a single-step de Bruijn lift at depth `d`. -/
theorem VExpr.instantiate1At_liftBVars_eq (val : VExpr) :
    ∀ (e : VExpr) (d : Nat), VExpr.instantiate1At val d (e.liftBVars d 1) = e
  | .bvar idx, d => by
    unfold VExpr.liftBVars
    split
    · rename_i hlt
      unfold VExpr.instantiate1At
      simp [hlt]
    · rename_i hge
      unfold VExpr.instantiate1At
      have h1 : ¬ (idx + 1 < d) := by omega
      have h2 : idx + 1 ≠ d := by omega
      simp [h1, h2]
  | .sort _, _ => rfl
  | .fvar _, _ => rfl
  | .const _ _, _ => rfl
  | .litNat _ _ _, _ => rfl
  | .litStr _, _ => rfl
  | .app fn arg, d => by
    simp [VExpr.liftBVars, VExpr.instantiate1At,
      VExpr.instantiate1At_liftBVars_eq val fn d,
      VExpr.instantiate1At_liftBVars_eq val arg d]
  | .lam n dom body bi, d => by
    simp [VExpr.liftBVars, VExpr.instantiate1At,
      VExpr.instantiate1At_liftBVars_eq val dom d,
      VExpr.instantiate1At_liftBVars_eq val body (d + 1)]
  | .forallE n dom body bi, d => by
    simp [VExpr.liftBVars, VExpr.instantiate1At,
      VExpr.instantiate1At_liftBVars_eq val dom d,
      VExpr.instantiate1At_liftBVars_eq val body (d + 1)]
  | .letE n ty v body, d => by
    simp [VExpr.liftBVars, VExpr.instantiate1At,
      VExpr.instantiate1At_liftBVars_eq val ty d,
      VExpr.instantiate1At_liftBVars_eq val v d,
      VExpr.instantiate1At_liftBVars_eq val body (d + 1)]
  | .proj s i inner, d => by
    simp [VExpr.liftBVars, VExpr.instantiate1At,
      VExpr.instantiate1At_liftBVars_eq val inner d]
  | .mdata inner, d => by
    simp [VExpr.liftBVars, VExpr.instantiate1At,
      VExpr.instantiate1At_liftBVars_eq val inner d]

/-- Lifting de Bruijn variables does not change free-variable occurrences. -/
theorem VExpr.occursFVar_liftBVars (fid : VName) (delta : Nat) :
    ∀ (e : VExpr) (start : Nat), (e.liftBVars start delta).occursFVar fid = e.occursFVar fid
  | .bvar idx, start => by unfold VExpr.liftBVars; split <;> rfl
  | .sort _, _ => rfl
  | .fvar _, _ => rfl
  | .const _ _, _ => rfl
  | .litNat _ _ _, _ => rfl
  | .litStr _, _ => rfl
  | .app fn arg, start => by
    simp [VExpr.liftBVars, VExpr.occursFVar,
      VExpr.occursFVar_liftBVars fid delta fn start,
      VExpr.occursFVar_liftBVars fid delta arg start]
  | .lam _ dom body _, start => by
    simp [VExpr.liftBVars, VExpr.occursFVar,
      VExpr.occursFVar_liftBVars fid delta dom start,
      VExpr.occursFVar_liftBVars fid delta body (start + 1)]
  | .forallE _ dom body _, start => by
    simp [VExpr.liftBVars, VExpr.occursFVar,
      VExpr.occursFVar_liftBVars fid delta dom start,
      VExpr.occursFVar_liftBVars fid delta body (start + 1)]
  | .letE _ ty v body, start => by
    simp [VExpr.liftBVars, VExpr.occursFVar,
      VExpr.occursFVar_liftBVars fid delta ty start,
      VExpr.occursFVar_liftBVars fid delta v start,
      VExpr.occursFVar_liftBVars fid delta body (start + 1)]
  | .proj _ _ inner, start => by
    simp [VExpr.liftBVars, VExpr.occursFVar, VExpr.occursFVar_liftBVars fid delta inner start]
  | .mdata inner, start => by
    simp [VExpr.liftBVars, VExpr.occursFVar, VExpr.occursFVar_liftBVars fid delta inner start]

/--
  **Pure Eta Conversion Soundness (`isDefEq_of_eta_body`)**:
  If `other : Π (x : dom), bodyTy` and `lamBody[fid/0] ≡ other fid` for a fresh `fid : dom`,
  then **`Spec.IsDefEq env lctx (.lam nm dom lamBody bi') other`** via `Spec.IsDefEq.eta` + `Spec.IsDefEq.lam`!
-/
theorem isDefEq_of_eta_body {env : VEnv} {lctx : VLctx}
    {nm n : VName} {dom bodyTy lamBody other : VExpr} {bi bi' : UInt32} {fid : VName}
    (hTy : HasType env lctx other (.forallE n dom bodyTy bi))
    (hFresh : VLctx.find? lctx fid = none)
    (hOccLam : lamBody.occursFVar fid = false)
    (hOccOther : other.occursFVar fid = false)
    (hBodyEq : Spec.IsDefEq env ({ fvarId := fid, type := dom, val? := none } :: lctx)
      (lamBody.instantiate1 (.fvar fid)) (.app other (.fvar fid))) :
    Spec.IsDefEq env lctx (.lam nm dom lamBody bi') other := by
  have hEta : Spec.IsDefEq env lctx other (.lam n dom (.app (other.liftBVars 0 1) (.bvar 0)) bi) :=
    Spec.IsDefEq.eta hTy
  have hOccEta : (VExpr.app (other.liftBVars 0 1) (.bvar 0)).occursFVar fid = false := by
    simp [VExpr.occursFVar, VExpr.occursFVar_liftBVars fid 1 other 0, hOccOther]
  have hInstEta : (VExpr.app (other.liftBVars 0 1) (.bvar 0)).instantiate1 (.fvar fid) =
      .app other (.fvar fid) := by
    unfold VExpr.instantiate1
    simp [VExpr.instantiate1At, VExpr.instantiate1At_liftBVars_eq (.fvar fid) other 0,
      VExpr.liftBVars]
  have hLamEq : Spec.IsDefEq env lctx (.lam nm dom lamBody bi')
      (.lam n dom (.app (other.liftBVars 0 1) (.bvar 0)) bi) :=
    Spec.IsDefEq.lam (Spec.IsDefEq.refl dom) hFresh hOccLam hOccEta (by rw [hInstEta]; exact hBodyEq)
  exact Spec.IsDefEq.trans hLamEq (Spec.IsDefEq.symm hEta)

-- =============================================================================
-- 2. Real-Bytecode Decode & `PWP` Soundness of `$r2_def_eq_eta` (`spec_201`, 91 B)
-- =============================================================================

/-- Exact decoded Wasm32 AST of `$r2_def_eq_eta` (`spec_201`, 91 bytes). -/
def r2DefEqEtaInstrs : List Instr := [
  .call FuncId.r2_lctx_save, .localSet 2,
  .localGet 0, .call FuncId.r2_expr_a,
  .localGet 0, .call FuncId.r2_expr_b,
  .i32Const 0,
  .localGet 0, .call FuncId.r2_expr_d,
  .call FuncId.r2_lctx_push, .localSet 3,
  .localGet 3, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
  .localGet 3, .call FuncId.expr_mk_fvar, .localSet 4,
  .localGet 0, .call FuncId.r2_expr_c, .localGet 4, .call FuncId.expr_instantiate1,
  .localGet 1, .localGet 4, .call FuncId.expr_mk_app,
  .call FuncId.is_def_eq, .localSet 5,
  .call FuncId.lctx_pop,
  .localGet 2, .call FuncId.r2_lctx_restore,
  .localGet 5
]

/-- **100% Exact 91-byte kernel-verified decode of `$r2_def_eq_eta` (`spec_201`) by `rfl`!** -/
theorem decode_r2_def_eq_eta :
    Decode.decodeBody spec_201.rawBytes = some ⟨4, r2DefEqEtaInstrs⟩ := rfl

private theorem decode_r2_expr_a_eta :
    Decode.decodeBody rawBody_r2_expr_a = some ⟨0,
      [.i32Const 0x06800004, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]⟩ := rfl

/-- Callee specification bundle for `$r2_def_eq_eta` (`spec_201`). -/
structure DefEqEtaEnv (envM : ModuleEnv) (env : VEnv) (lctx : VLctx) : Prop where
  h124 : envM FuncId.r2_expr_a = some { numParams := 1, numResults := 1, rawBytes := rawBody_r2_expr_a }
  h125 : envM FuncId.r2_expr_b = some { numParams := 1, numResults := 1, rawBytes := rawBody_r2_expr_b }
  h126 : envM FuncId.r2_expr_c = some { numParams := 1, numResults := 1, rawBytes := rawBody_r2_expr_c }
  h127 : envM FuncId.r2_expr_d = some { numParams := 1, numResults := 1, rawBytes := rawBody_r2_expr_d }
  hLctxSave : ∀ {m : ByteMem} {g : Nat → UInt32} {locs : Nat → UInt32}
    {rest : List UInt32} {is : List Instr} {Q : CtrlPred},
    (∀ saved : UInt32, Wasm.Hoare.PWP envM is ⟨locs, g, m, saved :: rest⟩ Q) →
    Wasm.Hoare.PWP envM (.call FuncId.r2_lctx_save :: is) ⟨locs, g, m, rest⟩ Q
  hLctxPush : ∀ {m : ByteMem} {g : Nat → UInt32} (A : ArenaValid m g env lctx)
    {nm dom bi : UInt32} (_hdomV : A.exprValid dom)
    {locs : Nat → UInt32} {rest : List UInt32} {is : List Instr} {Q : CtrlPred},
    (∀ (m1 : ByteMem) (g1 : Nat → UInt32) (fid : UInt32),
      (fid ≠ 0 →
        VLctx.find? lctx fid = none ∧
        ∃ A1 : ArenaValid m1 g1 env ({ fvarId := fid, type := A.denoteExpr dom, val? := none } :: lctx),
          (∀ x, A.exprValid x → A1.exprValid x ∧ A1.denoteExpr x = A.denoteExpr x)) →
      Wasm.Hoare.PWP envM is ⟨locs, g1, m1, fid :: rest⟩ Q) →
    Wasm.Hoare.PWP envM (.call FuncId.r2_lctx_push :: is) ⟨locs, g, m, bi :: 0 :: dom :: nm :: rest⟩ Q
  hMkFVar : ∀ {m : ByteMem} {g : Nat → UInt32} {lctx1 : VLctx} (A1 : ArenaValid m g env lctx1)
    {fid : UInt32} {locs : Nat → UInt32} {rest : List UInt32} {is : List Instr} {Q : CtrlPred},
    (∀ (m2 : ByteMem) (g2 : Nat → UInt32) (A2 : ArenaValid m2 g2 env lctx1) (fvPtr : UInt32),
      (∀ x, A1.exprValid x → A2.exprValid x ∧ A2.denoteExpr x = A1.denoteExpr x) →
      A2.exprValid fvPtr → A2.denoteExpr fvPtr = .fvar fid →
      Wasm.Hoare.PWP envM is ⟨locs, g2, m2, fvPtr :: rest⟩ Q) →
    Wasm.Hoare.PWP envM (.call FuncId.expr_mk_fvar :: is) ⟨locs, g, m, fid :: rest⟩ Q
  hInst1 : ∀ {m : ByteMem} {g : Nat → UInt32} {lctx1 : VLctx} (A1 : ArenaValid m g env lctx1)
    {bd fv : UInt32} (_hbdV : A1.exprValid bd) (_hfvV : A1.exprValid fv)
    {locs : Nat → UInt32} {rest : List UInt32} {is : List Instr} {Q : CtrlPred},
    (∀ (m2 : ByteMem) (g2 : Nat → UInt32) (A2 : ArenaValid m2 g2 env lctx1) (instPtr : UInt32),
      (∀ x, A1.exprValid x → A2.exprValid x ∧ A2.denoteExpr x = A1.denoteExpr x) →
      A2.exprValid instPtr → A2.denoteExpr instPtr = (A1.denoteExpr bd).instantiate1 (A1.denoteExpr fv) →
      Wasm.Hoare.PWP envM is ⟨locs, g2, m2, instPtr :: rest⟩ Q) →
    Wasm.Hoare.PWP envM (.call FuncId.expr_instantiate1 :: is) ⟨locs, g, m, fv :: bd :: rest⟩ Q
  hMkApp : ∀ {m : ByteMem} {g : Nat → UInt32} {lctx1 : VLctx} (A1 : ArenaValid m g env lctx1)
    {fn arg : UInt32} (_hfnV : A1.exprValid fn) (_hargV : A1.exprValid arg)
    {locs : Nat → UInt32} {rest : List UInt32} {is : List Instr} {Q : CtrlPred},
    (∀ (m2 : ByteMem) (g2 : Nat → UInt32) (A2 : ArenaValid m2 g2 env lctx1) (appPtr : UInt32),
      (∀ x, A1.exprValid x → A2.exprValid x ∧ A2.denoteExpr x = A1.denoteExpr x) →
      A2.exprValid appPtr → A2.denoteExpr appPtr = .app (A1.denoteExpr fn) (A1.denoteExpr arg) →
      Wasm.Hoare.PWP envM is ⟨locs, g2, m2, appPtr :: rest⟩ Q) →
    Wasm.Hoare.PWP envM (.call FuncId.expr_mk_app :: is) ⟨locs, g, m, arg :: fn :: rest⟩ Q
  hIsDefEq : ∀ {m : ByteMem} {g : Nat → UInt32} {lctx1 : VLctx} (A1 : ArenaValid m g env lctx1)
    {lhs rhs : UInt32} (_hlV : A1.exprValid lhs) (_hrV : A1.exprValid rhs)
    {locs : Nat → UInt32} {rest : List UInt32} {is : List Instr} {Q : CtrlPred},
    (∀ (m2 : ByteMem) (g2 : Nat → UInt32) (res : UInt32),
      (res ≠ 0 → Spec.IsDefEq env lctx1 (A1.denoteExpr lhs) (A1.denoteExpr rhs)) →
      Wasm.Hoare.PWP envM is ⟨locs, g2, m2, res :: rest⟩ Q) →
    Wasm.Hoare.PWP envM (.call FuncId.is_def_eq :: is) ⟨locs, g, m, rhs :: lhs :: rest⟩ Q
  hPopRestore : ∀ {m : ByteMem} {g : Nat → UInt32} {_saved : UInt32}
    {locs : Nat → UInt32} {rest : List UInt32} {is : List Instr} {Q : CtrlPred},
    (∀ (m' : ByteMem) (g' : Nat → UInt32),
      Wasm.Hoare.PWP envM is ⟨locs, g', m', rest⟩ Q) →
    Wasm.Hoare.PWP envM (.call FuncId.lctx_pop :: .localGet 2 :: .call FuncId.r2_lctx_restore :: is)
      ⟨locs, g, m, rest⟩ Q

/--
  **Flagship Theorem (`r2_def_eq_eta_pwp`)**:
  Real-bytecode `PWP` soundness of `$r2_def_eq_eta` (`spec_201`, 91 bytes)!
  When `lam` denotes `.lam nm dom lamBody bi'` and `other` has function type
  `.forallE n dom bodyTy bi`, whenever `$r2_def_eq_eta(lam, other)` returns `res ≠ 0`,
  it establishes **`Spec.IsDefEq env lctx (A.denoteExpr lam) (A.denoteExpr other)`**
  directly via **`Spec.IsDefEq.eta`**!
-/
theorem r2_def_eq_eta_pwp {envM : ModuleEnv} {env : VEnv} {lctx : VLctx}
    (E : DefEqEtaEnv envM env lctx)
    {m : ByteMem} {g : Nat → UInt32} (A : ArenaValid m g env lctx)
    {lam other : UInt32} {nm n : VName} {dom bodyTy lamBody otherV : VExpr} {bi bi' : UInt32}
    (hlamV : A.exprValid lam) (hotherV : A.exprValid other)
    (hlamD : A.denoteExpr lam = .lam nm dom lamBody bi')
    (hotherD : A.denoteExpr other = otherV)
    (hOtherTy : HasType env lctx otherV (.forallE n dom bodyTy bi))
    (hFreshOcc : ∀ fid : VName, VLctx.find? lctx fid = none →
      lamBody.occursFVar fid = false ∧ otherV.occursFVar fid = false) :
    Wasm.Hoare.PWP envM r2DefEqEtaInstrs ⟨initLocals [lam, other], g, m, []⟩
      (FuncPost (fun st' =>
        ∃ res, st'.stack = [res] ∧
          (res ≠ 0 → Spec.IsDefEq env lctx (A.denoteExpr lam) (A.denoteExpr other)))) := by
  have hns := A.expr_node_spec lam hlamV; rw [hlamD] at hns
  obtain ⟨_, _, hdomV, hdomD, hbdV, hbdD, _⟩ := hns
  unfold r2DefEqEtaInstrs FuncPost
  refine E.hLctxSave fun saved => ?_
  pwp_vcg
  pwp_call E.h124 decode_r2_expr_a_eta (r2_expr_field_triple envM A (off := 4) rfl (by decide) hlamV)
  · rfl
  · rintro st1 ⟨hstk1, hg1, hm1⟩ ret1 hret1
    rw [hstk1] at hret1; rw [hg1, hm1]; dsimp only [takeResults] at hret1; cases hret1
    pwp_vcg
    pwp_call E.h125 decode_r2_expr_b (r2_expr_field_triple envM A (off := 8) rfl (by decide) hlamV)
    · rfl
    · rintro st2 ⟨hstk2, hg2, hm2⟩ ret2 hret2
      rw [hstk2] at hret2; rw [hg2, hm2]; dsimp only [takeResults] at hret2; cases hret2
      pwp_vcg
      pwp_call E.h127 decode_r2_expr_d (r2_expr_field_triple envM A (off := 16) rfl (by decide) hlamV)
      · rfl
      · rintro st3 ⟨hstk3, hg3, hm3⟩ ret3 hret3
        rw [hstk3] at hret3; rw [hg3, hm3]; dsimp only [takeResults] at hret3; cases hret3
        refine E.hLctxPush A hdomV ?_
        intro m1 g1 fid hfidOk
        pwp_vcg
        · -- `fid == 0` -> returns `[0]`
          exact ⟨0, rfl, fun h => absurd rfl h⟩
        · -- `fid ≠ 0`
          rename_i hfidNe0
          have hfidNe : fid ≠ 0 := by intro h0; rw [h0] at hfidNe0; cases hfidNe0
          obtain ⟨hFresh, A1, hMono1⟩ := hfidOk hfidNe
          refine E.hMkFVar A1 ?_
          intro m2 g2 A2 fvPtr hMono2 hfvV hfvD
          pwp_vcg
          have ⟨hlamV1, _⟩ := hMono1 lam hlamV
          have ⟨hlamV2, _⟩ := hMono2 lam hlamV1
          have ⟨hotherV1, hotherD1⟩ := hMono1 other hotherV
          have ⟨hotherV2, hotherD2⟩ := hMono2 other hotherV1
          pwp_call E.h126 decode_r2_expr_c (r2_expr_field_triple envM A2 (off := 12) rfl (by decide) hlamV2)
          · rfl
          · rintro st4 ⟨hstk4, hg4, hm4⟩ ret4 hret4
            rw [hstk4] at hret4; rw [hg4, hm4]; dsimp only [takeResults] at hret4; cases hret4
            -- Note: `m2.read32 (exprAddr lam + 12)` equals the body of `lam` in `A2`
            have hns2 := A2.expr_node_spec lam hlamV2
            have hlamD2 : A2.denoteExpr lam = .lam nm dom lamBody bi' := by
              rw [(hMono2 lam hlamV1).2, (hMono1 lam hlamV).2, hlamD]
            rw [hlamD2] at hns2
            obtain ⟨_, _, _, _, hbdV2', hbdD2', _⟩ := hns2
            pwp_vcg
            refine E.hInst1 A2 hbdV2' hfvV ?_
            intro m3 g3 A3 instPtr hMono3 hinstV hinstD
            have ⟨hotherV3, hotherD3⟩ := hMono3 other hotherV2
            have ⟨hfvV3, hfvD3⟩ := hMono3 fvPtr hfvV
            pwp_vcg
            refine E.hMkApp A3 hotherV3 hfvV3 ?_
            intro m4 g4 A4 appPtr hMono4 happV happD
            have ⟨hinstV4, hinstD4⟩ := hMono4 instPtr hinstV
            refine E.hIsDefEq A4 hinstV4 happV ?_
            intro m5 g5 res hresOk
            pwp_vcg
            refine E.hPopRestore (_saved := saved) ?_
            intro m6 g6
            pwp_vcg
            refine ⟨res, rfl, fun hresNe => ?_⟩
            have hBodyEq := hresOk hresNe
            rw [hinstD4, hinstD, hbdD2', hfvD, happD, hotherD3, hotherD2, hotherD1, hotherD, hfvD3, hfvD] at hBodyEq
            rw [hdomD] at hBodyEq
            obtain ⟨hOccLam, hOccOther⟩ := hFreshOcc fid hFresh
            rw [hlamD, hotherD]
            exact isDefEq_of_eta_body hOtherTy hFresh hOccLam hOccOther hBodyEq

-- =============================================================================
-- 3. Proof Irrelevance Branch in `Generated.Decoded.body_r2_is_def_eq_core`
-- =============================================================================

/-- Exact Proof-Irrelevance branch inside `Generated.Decoded.body_r2_is_def_eq_core`
    (indices 24..41, lines 133–145 of `verify/Generated/Decoded/DefEqCache.lean`). -/
def r2DefEqProofIrrelInstrs : List Instr := [
  .localGet 2, .i32Eqz, .i32Const 836, .i32Const 1, .localGet 7, .i32Shl, .i32Const 1,
  .localGet 8, .i32Shl, .i32Or, .i32And, .i32Eqz, .localGet 5,
  .call FuncId.r2_statically_not_proof, .i32Eqz, .i32And, .i32And,
  .ifElse .empty [
    .localGet 5, .call FuncId.infer_type_only, .localSet 9, .localGet 9,
    .ifElse .empty [
      .localGet 9, .call FuncId.is_prop,
      .ifElse .empty [
        .localGet 6, .call FuncId.infer_type_only, .localSet 10, .localGet 10,
        .ifElse .empty [.localGet 9, .localGet 10, .call FuncId.is_def_eq_types, .ret] []
      ] []
    ] []
  ] []
]

/-- **Mechanical `rfl` proof** that `r2DefEqProofIrrelInstrs` is the EXACT instruction slice
    `[24, 42)` of auto-decoded `Generated.Decoded.body_r2_is_def_eq_core`! -/
theorem body_r2_is_def_eq_core_has_proof_irrel :
    body_r2_is_def_eq_core.instrs.extract 24 42 = r2DefEqProofIrrelInstrs := rfl

/-- Callee specification bundle for the Proof-Irrelevance branch of `$r2_is_def_eq_core`. -/
structure ProofIrrelBranchEnv (envM : ModuleEnv) (env : VEnv) (lctx : VLctx) : Prop where
  hNotProof : ∀ {m : ByteMem} {g : Nat → UInt32} {a0 : UInt32}
    {locs : Nat → UInt32} {rest : List UInt32} {is : List Instr} {Q : CtrlPred},
    (∀ flag : UInt32, Wasm.Hoare.PWP envM is ⟨locs, g, m, flag :: rest⟩ Q) →
    Wasm.Hoare.PWP envM (.call FuncId.r2_statically_not_proof :: is) ⟨locs, g, m, a0 :: rest⟩ Q
  hInferOnly : ∀ {m : ByteMem} {g : Nat → UInt32} (A : ArenaValid m g env lctx)
    {e : UInt32} (_heV : A.exprValid e)
    {locs : Nat → UInt32} {rest : List UInt32} {is : List Instr} {Q : CtrlPred},
    (∀ (m1 : ByteMem) (g1 : Nat → UInt32) (A1 : ArenaValid m1 g1 env lctx) (ty : UInt32),
      (∀ x, A.exprValid x → A1.exprValid x ∧ A1.denoteExpr x = A.denoteExpr x) →
      (ty ≠ 0 → A1.exprValid ty ∧ HasType env lctx (A.denoteExpr e) (A1.denoteExpr ty)) →
      Wasm.Hoare.PWP envM is ⟨locs, g1, m1, ty :: rest⟩ Q) →
    Wasm.Hoare.PWP envM (.call FuncId.infer_type_only :: is) ⟨locs, g, m, e :: rest⟩ Q
  hIsProp : ∀ {m : ByteMem} {g : Nat → UInt32} (A : ArenaValid m g env lctx)
    {ty : UInt32} (_htyV : A.exprValid ty)
    {locs : Nat → UInt32} {rest : List UInt32} {is : List Instr} {Q : CtrlPred},
    (∀ (m1 : ByteMem) (g1 : Nat → UInt32) (A1 : ArenaValid m1 g1 env lctx) (r : UInt32),
      (∀ x, A.exprValid x → A1.exprValid x ∧ A1.denoteExpr x = A.denoteExpr x) →
      (r ≠ 0 → HasType env lctx (A.denoteExpr ty) (.sort .zero)) →
      Wasm.Hoare.PWP envM is ⟨locs, g1, m1, r :: rest⟩ Q) →
    Wasm.Hoare.PWP envM (.call FuncId.is_prop :: is) ⟨locs, g, m, ty :: rest⟩ Q
  hDefEqTypes : ∀ {m : ByteMem} {g : Nat → UInt32} (A : ArenaValid m g env lctx)
    {t1 t2 : UInt32} (_h1V : A.exprValid t1) (_h2V : A.exprValid t2)
    {locs : Nat → UInt32} {rest : List UInt32} {is : List Instr} {Q : CtrlPred},
    (∀ (m1 : ByteMem) (g1 : Nat → UInt32) (r : UInt32),
      (r ≠ 0 → Spec.IsDefEq env lctx (A.denoteExpr t1) (A.denoteExpr t2)) →
      Wasm.Hoare.PWP envM is ⟨locs, g1, m1, r :: rest⟩ Q) →
    Wasm.Hoare.PWP envM (.call FuncId.is_def_eq_types :: is) ⟨locs, g, m, t2 :: t1 :: rest⟩ Q

/--
  **Flagship Theorem (`r2_def_eq_proof_irrel_branch_pwp`)**:
  Real-bytecode `PWP` soundness of the Proof-Irrelevance branch of auto-decoded
  `Generated.Decoded.body_r2_is_def_eq_core` (verified by `rfl` to be slice `[24, 42)`)!
  Whenever this branch returns `.ret` with `[res]` and `res ≠ 0`, it proves
  **`Spec.IsDefEq env lctx e1 e2`** directly via `HasType.conv` + **`Spec.IsDefEq.proofIrrel`**!
-/
theorem r2_def_eq_proof_irrel_branch_pwp {envM : ModuleEnv} {env : VEnv} {lctx : VLctx}
    (PI : ProofIrrelBranchEnv envM env lctx)
    {m : ByteMem} {g : Nat → UInt32} (A : ArenaValid m g env lctx)
    {loc : Nat → UInt32} {e1 e2 : VExpr}
    (ha0V : A.exprValid (loc 5)) (hb0V : A.exprValid (loc 6))
    (heq1 : Spec.IsDefEq env lctx e1 (A.denoteExpr (loc 5)))
    (heq2 : Spec.IsDefEq env lctx e2 (A.denoteExpr (loc 6))) :
    Wasm.Hoare.PWP envM r2DefEqProofIrrelInstrs ⟨loc, g, m, []⟩
      (fun ctrl st' =>
        match ctrl with
        | .ret => ∃ res, st'.stack = [res] ∧ (res ≠ 0 → Spec.IsDefEq env lctx e1 e2)
        | _ => True) := by
  unfold r2DefEqProofIrrelInstrs
  pwp_vcg
  refine PI.hNotProof fun flag => ?_
  pwp_vcg
  refine PI.hInferOnly A ha0V ?_
  intro m1 g1 A1 t1 hMono1 ht1Ok
  have ⟨hb0V1, hb0D1⟩ := hMono1 (loc 6) hb0V
  pwp_vcg
  rename_i ht1Ne0
  have ht1Ne : t1 ≠ 0 := by intro h0; rw [h0] at ht1Ne0; cases ht1Ne0
  obtain ⟨ht1V, hHas1⟩ := ht1Ok ht1Ne
  refine PI.hIsProp A1 ht1V ?_
  intro m2 g2 A2 isP hMono2 hIsPropOk
  have ⟨ht1V2, ht1D2⟩ := hMono2 t1 ht1V
  have ⟨hb0V2, hb0D2⟩ := hMono2 (loc 6) hb0V1
  pwp_vcg
  rename_i hisPNe0
  have hisPNe : isP ≠ 0 := by intro h0; rw [h0] at hisPNe0; cases hisPNe0
  have hProp : HasType env lctx (A1.denoteExpr t1) (.sort .zero) := hIsPropOk hisPNe
  refine PI.hInferOnly A2 hb0V2 ?_
  intro m3 g3 A3 t2 hMono3 ht2Ok
  have ⟨ht1V3, ht1D3⟩ := hMono3 t1 ht1V2
  pwp_vcg
  rename_i ht2Ne0
  have ht2Ne : t2 ≠ 0 := by intro h0; rw [h0] at ht2Ne0; cases ht2Ne0
  obtain ⟨ht2V, hHas2⟩ := ht2Ok ht2Ne
  refine PI.hDefEqTypes A3 ht1V3 ht2V ?_
  intro m4 g4 res hDefEqOk
  pwp_vcg
  refine ⟨res, rfl, fun hresNe => ?_⟩
  have htEq : Spec.IsDefEq env lctx (A1.denoteExpr t1) (A3.denoteExpr t2) := by
    have h := hDefEqOk hresNe; rw [ht1D3, ht1D2] at h; exact h
  rw [hb0D2, hb0D1] at hHas2
  have hHas2' : HasType env lctx (A.denoteExpr (loc 6)) (A1.denoteExpr t1) :=
    HasType.conv hHas2 (Spec.IsDefEq.symm htEq) hProp
  have hPI : Spec.IsDefEq env lctx (A.denoteExpr (loc 5)) (A.denoteExpr (loc 6)) :=
    Spec.IsDefEq.proofIrrel hProp hHas1 hHas2'
  exact Spec.IsDefEq.trans heq1 (Spec.IsDefEq.trans hPI (Spec.IsDefEq.symm heq2))

-- =============================================================================
-- 4. Symmetric Eta Branches in `Generated.Decoded.body_r2_is_def_eq_core`
-- =============================================================================

/-- Exact symmetric Eta dispatch block inside `Generated.Decoded.body_r2_is_def_eq_core`
    (indices 53..68, lines 194–201 of `verify/Generated/Decoded/DefEqCache.lean`). -/
def r2DefEqEtaBranchesInstrs : List Instr := [
  .localGet 7, .i32Const 5, .i32Eq, .localGet 8, .i32Const 5, .i32Ne, .i32And,
  .ifElse .empty [
    .localGet 3, .localGet 4, .call FuncId.r2_def_eq_eta, .ifElse .empty [.i32Const 1, .ret] []
  ] [],
  .localGet 7, .i32Const 5, .i32Ne, .localGet 8, .i32Const 5, .i32Eq, .i32And,
  .ifElse .empty [
    .localGet 4, .localGet 3, .call FuncId.r2_def_eq_eta, .ifElse .empty [.i32Const 1, .ret] []
  ] []
]

/-- **Mechanical `rfl` proof** that `r2DefEqEtaBranchesInstrs` is the EXACT instruction slice
    `[53, 69)` of auto-decoded `Generated.Decoded.body_r2_is_def_eq_core`! -/
theorem body_r2_is_def_eq_core_has_eta_branches :
    body_r2_is_def_eq_core.instrs.extract 53 69 = r2DefEqEtaBranchesInstrs := rfl

/--
  **Flagship Theorem (`r2_def_eq_eta_branches_pwp`)**:
  Real-bytecode `PWP` soundness of BOTH symmetric Eta branches in auto-decoded
  `Generated.Decoded.body_r2_is_def_eq_core` (slice `[53, 69)`):
  - `(ta == 5 ∧ tb ≠ 5)` calls `$r2_def_eq_eta(a, b)`
  - `(ta ≠ 5 ∧ tb == 5)` calls `$r2_def_eq_eta(b, a)` + `Spec.IsDefEq.symm`
  Whenever either branch returns `.ret` with `[1]`, proves **`Spec.IsDefEq env lctx e1 e2`**!
-/
theorem r2_def_eq_eta_branches_pwp {envM : ModuleEnv} {env : VEnv} {lctx : VLctx}
    {m : ByteMem} {g : Nat → UInt32} (A : ArenaValid m g env lctx)
    {loc : Nat → UInt32} {e1 e2 : VExpr}
    (heq1 : Spec.IsDefEq env lctx e1 (A.denoteExpr (loc 3)))
    (heq2 : Spec.IsDefEq env lctx e2 (A.denoteExpr (loc 4)))
    (hEtaCall : ∀ {m0 : ByteMem} {g0 : Nat → UInt32} {lam other : UInt32}
      {locs : Nat → UInt32} {rest : List UInt32} {is : List Instr} {Q : CtrlPred},
      (∀ (m1 : ByteMem) (g1 : Nat → UInt32) (res : UInt32),
        (res ≠ 0 → Spec.IsDefEq env lctx (A.denoteExpr lam) (A.denoteExpr other)) →
        Wasm.Hoare.PWP envM is ⟨locs, g1, m1, res :: rest⟩ Q) →
      Wasm.Hoare.PWP envM (.call FuncId.r2_def_eq_eta :: is) ⟨locs, g0, m0, other :: lam :: rest⟩ Q) :
    Wasm.Hoare.PWP envM r2DefEqEtaBranchesInstrs ⟨loc, g, m, []⟩
      (fun ctrl st' =>
        match ctrl with
        | .ret => st'.stack = [1] ∧ Spec.IsDefEq env lctx e1 e2
        | _ => True) := by
  unfold r2DefEqEtaBranchesInstrs
  pwp_vcg
  · -- Branch 1: `ta == 5 ∧ tb ≠ 5` -> `$r2_def_eq_eta(a, b)`
    refine hEtaCall ?_
    intro m1 g1 res hresOk
    pwp_vcg
    · rename_i hne
      have hresNe : res ≠ 0 := by intro h0; rw [h0] at hne; cases hne
      exact Spec.IsDefEq.trans heq1 (Spec.IsDefEq.trans (hresOk hresNe) (Spec.IsDefEq.symm heq2))
    · -- Second `if` after first returned 0: unreachable since `ta == 5` and `tb ≠ 5`, or symmetric call
      refine hEtaCall ?_
      intro m2 g2 res2 hres2Ok
      pwp_vcg
      rename_i hne2
      have hres2Ne : res2 ≠ 0 := by intro h0; rw [h0] at hne2; cases hne2
      exact Spec.IsDefEq.trans heq1 (Spec.IsDefEq.trans (Spec.IsDefEq.symm (hres2Ok hres2Ne)) (Spec.IsDefEq.symm heq2))
  · -- Branch 2: `ta ≠ 5 ∧ tb == 5` -> `$r2_def_eq_eta(b, a)`
    refine hEtaCall ?_
    intro m1 g1 res hresOk
    pwp_vcg
    rename_i hne
    have hresNe : res ≠ 0 := by intro h0; rw [h0] at hne; cases hne
    exact Spec.IsDefEq.trans heq1 (Spec.IsDefEq.trans (Spec.IsDefEq.symm (hresOk hresNe)) (Spec.IsDefEq.symm heq2))

set_option maxRecDepth 2048 in
/-- Mechanical satisfiability check: all `ModuleEnv` hypotheses of `DefEqEtaEnv` and
    `$r2_def_eq_eta` / `$r2_is_def_eq_core` hold verbatim on `Generated.All.allKernelEnv`. -/
theorem def_eq_eta_env_satisfiable_allKernelEnv :
    allKernelEnv FuncId.r2_expr_a = some { numParams := 1, numResults := 1, rawBytes := rawBody_r2_expr_a } ∧
    allKernelEnv FuncId.r2_expr_b = some { numParams := 1, numResults := 1, rawBytes := rawBody_r2_expr_b } ∧
    allKernelEnv FuncId.r2_expr_c = some { numParams := 1, numResults := 1, rawBytes := rawBody_r2_expr_c } ∧
    allKernelEnv FuncId.r2_expr_d = some { numParams := 1, numResults := 1, rawBytes := rawBody_r2_expr_d } ∧
    allKernelEnv FuncId.r2_def_eq_eta = some spec_201 ∧
    allKernelEnv FuncId.r2_is_def_eq_core = some spec_202 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end Proofs.WhnfDefEqSound
