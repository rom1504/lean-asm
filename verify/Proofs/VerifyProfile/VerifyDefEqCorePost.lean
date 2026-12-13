import Proofs.VerifyProfile.VerifyDefEqBodies
import Proofs.WhnfDefEqSound.RealDefEqCorePwpnPost

/-!
  `Proofs.VerifyProfile.VerifyDefEqCorePost` — Wave 27 Track B1:
  `VERIFY_PROFILE=1` Callee Bundle (`VerifyDefEqCoreCallees` — **ZERO `NbeTryDefEqPwpn`**!)
  and Post-Loop Structural Dispatch for real 1,091-byte `GeneratedVerify.spec_202`
  on `GeneratedVerify.verifyKernelEnv`.
-/

namespace Proofs.VerifyProfile

open Wasm Wasm.Hoare Kernel Spec Generated.All Generated.Vertical Generated.Decoded
open Proofs.VerticalCore Proofs.VerticalLeaf Proofs.DeclAlloc Proofs.VerticalF2 Proofs.SubstRec Proofs.VerticalF3
open Proofs.CoreDttSound
open Proofs.WhnfDefEqSound (whnfCoreInstrs pwpn_denote_tag1 pwpn_denote_tag3 pwpn_denote_tag5_body pwpn_denote_tag10
  pwpn_eq_of_bool_true pwpn_ne0_of_bne_true pwpn_eq_and_ne0 pwpn_toInt32_ge0 pwpn_defEqPost_single)

-- 1. `VERIFY_PROFILE=1` Callee Bundle (ZERO `NbeTryDefEqPwpn`!)
abbrev VDefEqBinPwpn (env : VEnv) (Inv : KnotInv env) (n fid : Nat) : Prop :=
  ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A →
    ∀ {e1 e2 : UInt32} (_ : A.exprValid e1) (_ : A.exprValid e2) {locs rest is Q},
      (∀ m' g' (A' : ArenaValid m' g' env lctx) r, KnotFrame A A' → Inv A' →
        (r ≠ 0 → Spec.IsDefEq env lctx (A.denoteExpr e1) (A.denoteExpr e2)) →
        PWPn GeneratedVerify.verifyKernelEnv n is ⟨locs, g', m', r :: rest⟩ Q) →
      PWPn GeneratedVerify.verifyKernelEnv n (.call fid :: is) ⟨locs, g, m, e2 :: e1 :: rest⟩ Q
abbrev VDefEqBin3Pwpn (env : VEnv) (Inv : KnotInv env) (n fid : Nat) : Prop :=
  ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A →
    ∀ {e1 e2 a3 : UInt32} (_ : A.exprValid e1) (_ : A.exprValid e2) {locs rest is Q},
      (∀ m' g' (A' : ArenaValid m' g' env lctx) r, KnotFrame A A' → Inv A' →
        (r ≠ 0 → Spec.IsDefEq env lctx (A.denoteExpr e1) (A.denoteExpr e2)) →
        PWPn GeneratedVerify.verifyKernelEnv n is ⟨locs, g', m', r :: rest⟩ Q) →
      PWPn GeneratedVerify.verifyKernelEnv n (.call fid :: is) ⟨locs, g, m, a3 :: e2 :: e1 :: rest⟩ Q
abbrev VDefEqPure1Pwpn (env : VEnv) (Inv : KnotInv env) (n fid : Nat) : Prop :=
  ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ {a0 : UInt32} {locs rest is Q},
    (∀ m' g' (A' : ArenaValid m' g' env lctx) r, KnotFrame A A' → Inv A' →
      PWPn GeneratedVerify.verifyKernelEnv n is ⟨locs, g', m', r :: rest⟩ Q) →
    PWPn GeneratedVerify.verifyKernelEnv n (.call fid :: is) ⟨locs, g, m, a0 :: rest⟩ Q

/-- Recursive knot callees used by `$r2_is_def_eq_core` (`whnf_core`, `is_def_eq`, `is_def_eq_types`)
    on `GeneratedVerify.verifyKernelEnv`. -/
structure VerifyDefEqCoreKnotCallees (env : VEnv) (Inv : KnotInv env) (n : Nat) : Prop where
  whnfCore     : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ (e : UInt32), A.exprValid e →
    PWPn GeneratedVerify.verifyKernelEnv n whnfCoreInstrs ⟨initLocals [e], g, m, []⟩ (WhnfPost Inv A e)
  isDefEq      : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ (e1 e2 : UInt32), A.exprValid e1 → A.exprValid e2 →
    PWPn GeneratedVerify.verifyKernelEnv n [.localGet 0, .localGet 1, .i32Const 0, .call FuncId.r2_is_def_eq_cached]
      ⟨initLocals [e1, e2], g, m, []⟩ (DefEqPost Inv A e1 e2)
  isDefEqTypes : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ (e1 e2 : UInt32), A.exprValid e1 → A.exprValid e2 →
    PWPn GeneratedVerify.verifyKernelEnv n [.localGet 0, .localGet 1, .i32Const 1, .call FuncId.r2_is_def_eq_cached]
      ⟨initLocals [e1, e2], g, m, []⟩ (DefEqPost Inv A e1 e2)

/-- Non-recursive callee contracts for `VERIFY_PROFILE=1` `$r2_is_def_eq_core` (`GeneratedVerify.spec_202`).
    Notice: **ZERO `NbeTryDefEqPwpn`**! -/
structure VerifyDefEqCoreCallees (env : VEnv) (Inv : KnotInv env) (n : Nat) : Prop where
  hBudget56 : ∀ {m m' g lctx} (A : ArenaValid m g env lctx), Inv A → m'.sizeBytes = m.sizeBytes →
    (∀ x : UInt32, ¬ (56 ≤ x.toNat ∧ x.toNat < 60) → m'.read8 x = m.read8 x) →
    ∃ A' : ArenaValid m' g env lctx, KnotFrame A A' ∧ Inv A'
  hWhnfCoreNonZero : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ e, A.exprValid e →
    PWPn GeneratedVerify.verifyKernelEnv n whnfCoreInstrs ⟨initLocals [e], g, m, []⟩
      (fun c st' => (c = .normal ∨ c = .ret) → ∀ w, takeResults 1 st'.stack = some [w] → w ≠ 0)
  hLeaf : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A →
    ∀ {e1 e2 : UInt32} (_ : A.exprValid e1) (_ : A.exprValid e2) (_ : (A.denoteExpr e1).tag = (A.denoteExpr e2).tag) {locs rest is Q},
      (∀ m' g' (A' : ArenaValid m' g' env lctx) r, KnotFrame A A' → Inv A' →
        (toInt32 r ≥ 0 → r ≠ 0 → Spec.IsDefEq env lctx (A.denoteExpr e1) (A.denoteExpr e2)) →
        PWPn GeneratedVerify.verifyKernelEnv n is ⟨locs, g', m', r :: rest⟩ Q) →
      PWPn GeneratedVerify.verifyKernelEnv n (.call FuncId.r2_def_eq_leaf :: is)
        ⟨locs, g, m, (A.denoteExpr e1).tag :: e2 :: e1 :: rest⟩ Q
  hLevelsEquiv : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A →
    ∀ {e1 e2 : UInt32} (_ : A.exprValid e1) (_ : A.exprValid e2) {n1 n2 ls1 ls2},
      A.denoteExpr e1 = .const n1 ls1 → A.denoteExpr e2 = .const n2 ls2 → ∀ {locs rest is Q},
      (∀ r, (r ≠ 0 → VLevel.listEquiv ls1 ls2) →
        PWPn GeneratedVerify.verifyKernelEnv n is ⟨locs, g, m, r :: rest⟩ Q) →
      PWPn GeneratedVerify.verifyKernelEnv n (.call FuncId.r2_levels_equiv :: is)
        ⟨locs, g, m, m.read32 (exprAddr e2 + 12) :: m.read32 (exprAddr e2 + 8) :: m.read32 (exprAddr e1 + 12) :: m.read32 (exprAddr e1 + 8) :: rest⟩ Q
  hBinding    : VDefEqBin3Pwpn env Inv n FuncId.r2_is_def_eq_binding
  hSpine      : VDefEqBin3Pwpn env Inv n FuncId.r2_is_def_eq_spine
  hNotProof   : VDefEqPure1Pwpn env Inv n FuncId.r2_statically_not_proof
  hMatchNatOp : VDefEqPure1Pwpn env Inv n FuncId.red_match_nat_op
  hInferOnly  : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ {e : UInt32} (_ : A.exprValid e) {locs rest is Q},
    (∀ m' g' (A' : ArenaValid m' g' env lctx) ty, KnotFrame A A' → Inv A' →
      (ty ≠ 0 → A'.exprValid ty ∧ HasType env lctx (A.denoteExpr e) (A'.denoteExpr ty)) →
      PWPn GeneratedVerify.verifyKernelEnv n is ⟨locs, g', m', ty :: rest⟩ Q) →
    PWPn GeneratedVerify.verifyKernelEnv n (.call FuncId.infer_type_only :: is) ⟨locs, g, m, e :: rest⟩ Q
  hIsProp     : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ {ty : UInt32} (_ : A.exprValid ty) {locs rest is Q},
    (∀ m' g' (A' : ArenaValid m' g' env lctx) r, KnotFrame A A' → Inv A' →
      (r ≠ 0 → HasType env lctx (A.denoteExpr ty) (.sort .zero)) →
      PWPn GeneratedVerify.verifyKernelEnv n is ⟨locs, g', m', r :: rest⟩ Q) →
    PWPn GeneratedVerify.verifyKernelEnv n (.call FuncId.is_prop :: is) ⟨locs, g, m, ty :: rest⟩ Q
  hGetDefDecl : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ {e : UInt32} (_ : A.exprValid e) {locs rest is Q},
    (∀ m' g' (A' : ArenaValid m' g' env lctx) did, KnotFrame A A' → Inv A' → did.toNat < declMaxEntries →
      (did ≠ 0 → A'.exprValid (m'.read32 (declAddr did + 20))) →
      PWPn GeneratedVerify.verifyKernelEnv n is ⟨locs, g', m', did :: rest⟩ Q) →
    PWPn GeneratedVerify.verifyKernelEnv n (.call FuncId.r2_get_def_decl :: is) ⟨locs, g, m, e :: rest⟩ Q
  hUnfoldDef  : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ {e : UInt32} (_ : A.exprValid e) {locs rest is Q},
    (∀ m' g' (A' : ArenaValid m' g' env lctx) u, KnotFrame A A' → Inv A' →
      (u ≠ 0 → A'.exprValid u ∧ Spec.IsDefEq env lctx (A.denoteExpr e) (A'.denoteExpr u)) →
      PWPn GeneratedVerify.verifyKernelEnv n is ⟨locs, g', m', u :: rest⟩ Q) →
    PWPn GeneratedVerify.verifyKernelEnv n (.call FuncId.r2_unfold_def_step :: is) ⟨locs, g, m, e :: rest⟩ Q
  hEta        : VDefEqBinPwpn env Inv n FuncId.r2_def_eq_eta
  hLitNat     : VDefEqBinPwpn env Inv n FuncId.r2_def_eq_lit_nat
  hLitStr     : VDefEqBinPwpn env Inv n FuncId.r2_def_eq_lit_str
  hStructEta  : VDefEqBinPwpn env Inv n FuncId.r2_try_struct_eta
  hUnit       : VDefEqBinPwpn env Inv n FuncId.r2_try_def_eq_unit
  hProjCong   : ∀ {lctx : VLctx} {s idx : UInt32} {i1 i2 : VExpr},
    Spec.IsDefEq env lctx i1 i2 → Spec.IsDefEq env lctx (.proj s idx i1) (.proj s idx i2)

-- 2. Knot Call Adapters on `GeneratedVerify.verifyKernelEnv`
private theorem v_dec_184 : Decode.decodeBody spec_184.rawBytes = some ⟨0, whnfCoreInstrs⟩ := rfl
private theorem v_dec_203 : Decode.decodeBody spec_203.rawBytes = some ⟨0, [.localGet 0, .localGet 1, .i32Const 0, .call FuncId.r2_is_def_eq_cached]⟩ := rfl
private theorem v_dec_204 : Decode.decodeBody spec_204.rawBytes = some ⟨0, [.localGet 0, .localGet 1, .i32Const 1, .call FuncId.r2_is_def_eq_cached]⟩ := rfl
theorem v_call_whnf_core_knot {env Inv n} (ih : VerifyDefEqCoreKnotCallees env Inv n) (C : VerifyDefEqCoreCallees env Inv n)
    {m g lctx} (A : ArenaValid m g env lctx) (hI : Inv A) {e : UInt32} (heV : A.exprValid e) {locs rest is Q}
    (hk : ∀ m' g' (A' : ArenaValid m' g' env lctx) w, KnotFrame A A' → Inv A' → A'.exprValid w →
      Spec.IsDefEq env lctx (A.denoteExpr e) (A'.denoteExpr w) →
      PWPn GeneratedVerify.verifyKernelEnv n is ⟨locs, g', m', w :: rest⟩ Q) :
    PWPn GeneratedVerify.verifyKernelEnv n (.call FuncId.whnf_core :: is) ⟨locs, g, m, e :: rest⟩ Q := by
  have hboth : PWPn GeneratedVerify.verifyKernelEnv n whnfCoreInstrs ⟨initLocals [e], g, m, []⟩
      (fun c st' => WhnfPost Inv A e c st' ∧ ((c = .normal ∨ c = .ret) → ∀ w, takeResults 1 st'.stack = some [w] → w ≠ 0)) :=
    fun f hf c st' hev => ⟨ih.whnfCore A hI e heV f hf c st' hev, C.hWhnfCoreNonZero A hI e heV f hf c st' hev⟩
  refine pwpn_call_step_le v_h184 (fun b hb => Option.some.inj (hb.symm.trans v_dec_184)) rfl hboth ?_
  intro cb resSt hcb ⟨hPost, _⟩ rv hrv
  cases hstk : resSt.stack with | nil => rw [hstk] at hrv; cases hrv | cons w _ =>
    rw [hstk, show spec_184.numResults = 1 from rfl] at hrv; simp only [takeResults, Option.some.injEq] at hrv; subst hrv
    obtain ⟨A', hF, hI', hwV, hDeq⟩ := hPost hcb w (by simp [hstk, takeResults]); exact hk resSt.mem resSt.globals A' w hF hI' hwV hDeq
theorem v_call_is_def_eq_knot {env Inv n} (ih : VerifyDefEqCoreKnotCallees env Inv n)
    {m g lctx} (A : ArenaValid m g env lctx) (hI : Inv A) {e1 e2 : UInt32} (h1V : A.exprValid e1) (h2V : A.exprValid e2) {locs rest is Q}
    (hk : ∀ m' g' (A' : ArenaValid m' g' env lctx) r, KnotFrame A A' → Inv A' →
      (r ≠ 0 → Spec.IsDefEq env lctx (A.denoteExpr e1) (A.denoteExpr e2)) →
      PWPn GeneratedVerify.verifyKernelEnv n is ⟨locs, g', m', r :: rest⟩ Q) :
    PWPn GeneratedVerify.verifyKernelEnv n (.call FuncId.is_def_eq :: is) ⟨locs, g, m, e2 :: e1 :: rest⟩ Q := by
  refine pwpn_call_step_le v_h203 (fun b hb => Option.some.inj (hb.symm.trans v_dec_203)) rfl (ih.isDefEq A hI e1 e2 h1V h2V) ?_
  intro cb resSt hcb hPost rv hrv
  cases hstk : resSt.stack with | nil => rw [hstk] at hrv; cases hrv | cons r _ =>
    rw [hstk, show spec_203.numResults = 1 from rfl] at hrv; simp only [takeResults, Option.some.injEq] at hrv; subst hrv
    obtain ⟨A', hF, hI', hDeq⟩ := hPost hcb r (by simp [hstk, takeResults]); exact hk resSt.mem resSt.globals A' r hF hI' hDeq
theorem v_call_is_def_eq_types_knot {env Inv n} (ih : VerifyDefEqCoreKnotCallees env Inv n)
    {m g lctx} (A : ArenaValid m g env lctx) (hI : Inv A) {e1 e2 : UInt32} (h1V : A.exprValid e1) (h2V : A.exprValid e2) {locs rest is Q}
    (hk : ∀ m' g' (A' : ArenaValid m' g' env lctx) r, KnotFrame A A' → Inv A' →
      (r ≠ 0 → Spec.IsDefEq env lctx (A.denoteExpr e1) (A.denoteExpr e2)) →
      PWPn GeneratedVerify.verifyKernelEnv n is ⟨locs, g', m', r :: rest⟩ Q) :
    PWPn GeneratedVerify.verifyKernelEnv n (.call FuncId.is_def_eq_types :: is) ⟨locs, g, m, e2 :: e1 :: rest⟩ Q := by
  refine pwpn_call_step_le v_h204 (fun b hb => Option.some.inj (hb.symm.trans v_dec_204)) rfl (ih.isDefEqTypes A hI e1 e2 h1V h2V) ?_
  intro cb resSt hcb hPost rv hrv
  cases hstk : resSt.stack with | nil => rw [hstk] at hrv; cases hrv | cons r _ =>
    rw [hstk, show spec_204.numResults = 1 from rfl] at hrv; simp only [takeResults, Option.some.injEq] at hrv; subst hrv
    obtain ⟨A', hF, hI', hDeq⟩ := hPost hcb r (by simp [hstk, takeResults]); exact hk resSt.mem resSt.globals A' r hF hI' hDeq
-- 3. Post-Loop Structural Dispatch of `body_verify_def_eq_core` (indices 43..)

private abbrev vSuInstrs : List Instr :=
  [.call FuncId.r2_try_struct_eta, .ifElse .empty [.i32Const 1, .ret] [],
   .localGet 4, .localGet 3, .call FuncId.r2_try_struct_eta, .ifElse .empty [.i32Const 1, .ret] [],
   .localGet 3, .localGet 4, .call FuncId.r2_try_def_eq_unit, .ifElse .empty [.i32Const 1, .ret] []]

theorem verify_def_eq_core_post_loop_pwpn {env : VEnv} {Inv : KnotInv env} {n : Nat}
    (ih : VerifyDefEqCoreKnotCallees env Inv n) (C : VerifyDefEqCoreCallees env Inv n)
    {m0 m : ByteMem} {g0 g : Nat → UInt32} {lctx : VLctx}
    (A0 : ArenaValid m0 g0 env lctx) (A : ArenaValid m g env lctx) (hF0 : KnotFrame A0 A) (hI : Inv A)
    {e1 e2 : UInt32} {locs : Nat → UInt32} (hw1V : A.exprValid (locs 3)) (hw2V : A.exprValid (locs 4))
    (hEq1 : Spec.IsDefEq env lctx (A0.denoteExpr e1) (A.denoteExpr (locs 3)))
    (hEq2 : Spec.IsDefEq env lctx (A0.denoteExpr e2) (A.denoteExpr (locs 4))) :
    PWPn GeneratedVerify.verifyKernelEnv n (body_verify_def_eq_core.instrs.drop 43) ⟨locs, g, m, []⟩ (DefEqPost Inv A0 e1 e2) := by
  have hcl : Spec.IsDefEq env lctx (A.denoteExpr (locs 3)) (A.denoteExpr (locs 4)) → Spec.IsDefEq env lctx (A0.denoteExpr e1) (A0.denoteExpr e2) :=
    fun h => Spec.IsDefEq.trans hEq1 (Spec.IsDefEq.trans h (Spec.IsDefEq.symm hEq2))
  let suQ : CtrlPred := fun c st1 => match c with
    | .normal | .br 0 => PWPn GeneratedVerify.verifyKernelEnv n [.i32Const 0] st1 (DefEqPost Inv A0 e1 e2)
    | .br (d + 1) => DefEqPost Inv A0 e1 e2 (.br d) st1 | .ret => DefEqPost Inv A0 e1 e2 .ret st1
  have hStructUnit : ∀ {mT gT} (AT : ArenaValid mT gT env lctx), KnotFrame A AT → Inv AT → ∀ (lT : Nat → UInt32),
      lT 3 = locs 3 → lT 4 = locs 4 → PWPn GeneratedVerify.verifyKernelEnv n vSuInstrs ⟨lT, gT, mT, [lT 4, lT 3]⟩ suQ := by
    intro mT gT AT hFT hIT lT hl3 hl4; dsimp only [vSuInstrs, suQ]
    have ⟨h1V, h1D⟩ := hFT.1.1 (locs 3) hw1V; have ⟨h2V, h2D⟩ := hFT.1.1 (locs 4) hw2V
    rw [hl3, hl4]; refine C.hStructEta AT hIT h1V h2V fun m1 g1 A1 r1 hF1 hI1 hr1 => ?_
    apply pwpn_ifElse
    · intro hnz; apply pwpn_i32Const; apply pwpn_ret; exact pwpn_defEqPost_single A1 (KnotFrame.trans hF0 (KnotFrame.trans hFT hF1)) hI1 (fun _ => hcl (by rw [← h1D, ← h2D]; exact hr1 (pwpn_ne0_of_bne_true hnz)))
    · intro _; apply pwpn_nil; apply pwpn_localGet; apply pwpn_localGet; rw [hl3, hl4]
      have ⟨h1V1, h1D1⟩ := hF1.1.1 (locs 3) h1V; have ⟨h2V1, h2D1⟩ := hF1.1.1 (locs 4) h2V
      refine C.hStructEta A1 hI1 h2V1 h1V1 fun m2 g2 A2 r2 hF2 hI2 hr2 => ?_; apply pwpn_ifElse
      · intro hnz; apply pwpn_i32Const; apply pwpn_ret; exact pwpn_defEqPost_single A2 (KnotFrame.trans hF0 (KnotFrame.trans hFT (KnotFrame.trans hF1 hF2))) hI2 (fun _ => hcl (Spec.IsDefEq.symm (by rw [← h1D, ← h2D, ← h1D1, ← h2D1]; exact hr2 (pwpn_ne0_of_bne_true hnz))))
      · intro _; apply pwpn_nil; apply pwpn_localGet; apply pwpn_localGet; rw [hl3, hl4]
        have ⟨h1V2, h1D2⟩ := hF2.1.1 (locs 3) h1V1; have ⟨h2V2, h2D2⟩ := hF2.1.1 (locs 4) h2V1
        refine C.hUnit A2 hI2 h1V2 h2V2 fun m3 g3 A3 r3 hF3 hI3 hr3 => ?_; apply pwpn_ifElse
        · intro hnz; apply pwpn_i32Const; apply pwpn_ret; exact pwpn_defEqPost_single A3 (KnotFrame.trans hF0 (KnotFrame.trans hFT (KnotFrame.trans hF1 (KnotFrame.trans hF2 hF3)))) hI3 (fun _ => hcl (by rw [← h1D, ← h2D, ← h1D1, ← h2D1, ← h1D2, ← h2D2]; exact hr3 (pwpn_ne0_of_bne_true hnz)))
        · intro _; apply pwpn_nil; apply pwpn_nil; apply pwpn_i32Const; apply pwpn_nil; exact pwpn_defEqPost_single A3 (KnotFrame.trans hF0 (KnotFrame.trans hFT (KnotFrame.trans hF1 (KnotFrame.trans hF2 hF3)))) hI3 (fun h => absurd rfl h)
  have hTail : ∀ {mS gS} (AS : ArenaValid mS gS env lctx), KnotFrame A AS → Inv AS → ∀ (lS : Nat → UInt32),
      lS 3 = locs 3 → lS 4 = locs 4 → PWPn GeneratedVerify.verifyKernelEnv n (body_verify_def_eq_core.instrs.drop 105) ⟨lS, gS, mS, []⟩ (DefEqPost Inv A0 e1 e2) := by
    intro mS gS AS hFS hIS lS hl3 hl4; dsimp only [body_verify_def_eq_core, List.drop]
    apply pwpn_localGet; apply pwpn_i32Eqz; apply pwpn_ifElse
    · intro _; apply pwpn_localGet; apply pwpn_localGet; exact hStructUnit AS hFS hIS lS hl3 hl4
    · intro _; apply pwpn_nil; apply pwpn_i32Const; apply pwpn_nil
      exact pwpn_defEqPost_single AS (KnotFrame.trans hF0 hFS) hIS (fun h => absurd rfl h)
  have hSameBody : ∀ {mS gS} (AS : ArenaValid mS gS env lctx), KnotFrame A AS → Inv AS → ∀ (lS : Nat → UInt32),
      lS 3 = locs 3 → lS 4 = locs 4 → lS 7 = (A.denoteExpr (locs 3)).tag → (A.denoteExpr (locs 3)).tag = (A.denoteExpr (locs 4)).tag →
      PWPn GeneratedVerify.verifyKernelEnv n ((match body_verify_def_eq_core.instrs.getD 104 .nop with | Instr.ifElse _ tb _ => tb | _ => []).drop 3)
        ⟨lS, gS, mS, [lS 7, lS 4, lS 3]⟩ (fun c st1 => match c with
          | .normal | .br 0 => PWPn GeneratedVerify.verifyKernelEnv n (body_verify_def_eq_core.instrs.drop 105) st1 (DefEqPost Inv A0 e1 e2)
          | .br (d + 1) => DefEqPost Inv A0 e1 e2 (.br d) st1 | .ret => DefEqPost Inv A0 e1 e2 .ret st1) := by
    intro mS gS AS hFS hIS lS hl3 hl4 hl7 htagEq0
    dsimp only [body_verify_def_eq_core, List.getD, List.drop, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    have ⟨h1VS, h1DS⟩ := hFS.1.1 (locs 3) hw1V; have ⟨h2VS, h2DS⟩ := hFS.1.1 (locs 4) hw2V
    have htagEq : (AS.denoteExpr (locs 3)).tag = (AS.denoteExpr (locs 4)).tag := by rw [h1DS, h2DS, htagEq0]
    rw [hl3, hl4, hl7, ← h1DS]
    refine C.hLeaf AS hIS h1VS h2VS htagEq fun m1 g1 A1 r1 hF1 hI1 hr1 => ?_
    have ⟨h1V1, h1D1⟩ := hF1.1.1 (locs 3) h1VS; have ⟨h2V1, h2D1⟩ := hF1.1.1 (locs 4) h2VS
    have hL3 : setAt lS 15 r1 3 = locs 3 := by simp [setAt, hl3]
    have hL4 : setAt lS 15 r1 4 = locs 4 := by simp [setAt, hl4]
    have hL7 : setAt lS 15 r1 7 = (A1.denoteExpr (locs 3)).tag := by simp [setAt, hl7, h1D1, h1DS]
    apply pwpn_localSet; apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32GeS; apply pwpn_ifElse
    · intro hge; apply pwpn_localGet; apply pwpn_ret; simp only [setAt, beq_self_eq_true, ↓reduceIte] at hge ⊢
      exact pwpn_defEqPost_single A1 (KnotFrame.trans hF0 (KnotFrame.trans hFS hF1)) hI1
        (fun hnz => hcl (by rw [← h1DS, ← h2DS]; exact hr1 (pwpn_toInt32_ge0 hge) hnz))
    · intro _; apply pwpn_nil
      have hAfter1 : PWPn GeneratedVerify.verifyKernelEnv n
          [.localGet 7, .i32Const 3, .i32Eq, .ifElse .empty [.localGet 3, .call FuncId.r2_expr_a, .localGet 4, .call FuncId.r2_expr_a, .i32Eq,
             .localGet 3, .call FuncId.r2_expr_b, .localGet 3, .call FuncId.r2_expr_c, .localGet 4, .call FuncId.r2_expr_b, .localGet 4, .call FuncId.r2_expr_c, .call FuncId.r2_levels_equiv,
             .i32And, .ifElse .empty [.i32Const 1, .ret] []] [],
           .localGet 7, .i32Const 4, .i32Eq, .ifElse .empty [.localGet 3, .localGet 4, .i32Const 0, .call FuncId.r2_is_def_eq_spine, .ifElse .empty [.i32Const 1, .ret] []] [],
           .localGet 7, .i32Const 5, .i32Eq, .localGet 7, .i32Const 6, .i32Eq, .i32Or,
           .ifElse .empty [.localGet 3, .localGet 4, .localGet 7, .call FuncId.r2_is_def_eq_binding, .ifElse .empty [.i32Const 1, .ret] [],
             .localGet 7, .i32Const 6, .i32Eq, .ifElse .empty [.i32Const 0, .ret] []] [],
           .localGet 7, .i32Const 10, .i32Eq, .ifElse .empty [.localGet 3, .call FuncId.r2_expr_a, .localGet 4, .call FuncId.r2_expr_a, .i32Eq,
             .localGet 3, .call FuncId.r2_expr_b, .localGet 4, .call FuncId.r2_expr_b, .i32Eq, .i32And,
             .ifElse .empty [.localGet 3, .call FuncId.r2_expr_c, .localGet 4, .call FuncId.r2_expr_c, .call FuncId.is_def_eq, .ifElse .empty [.i32Const 1, .ret] []] []] []]
          ⟨setAt lS 15 r1, g1, m1, []⟩ (fun c st1 => match c with
            | .normal | .br 0 => PWPn GeneratedVerify.verifyKernelEnv n (body_verify_def_eq_core.instrs.drop 105) st1 (DefEqPost Inv A0 e1 e2)
            | .br (d + 1) => DefEqPost Inv A0 e1 e2 (.br d) st1 | .ret => DefEqPost Inv A0 e1 e2 .ret st1) := by
        have hAfter3 : ∀ {m3 g3} (A3 : ArenaValid m3 g3 env lctx), KnotFrame A1 A3 → Inv A3 →
            PWPn GeneratedVerify.verifyKernelEnv n
              [.localGet 7, .i32Const 4, .i32Eq, .ifElse .empty [.localGet 3, .localGet 4, .i32Const 0, .call FuncId.r2_is_def_eq_spine, .ifElse .empty [.i32Const 1, .ret] []] [],
               .localGet 7, .i32Const 5, .i32Eq, .localGet 7, .i32Const 6, .i32Eq, .i32Or,
               .ifElse .empty [.localGet 3, .localGet 4, .localGet 7, .call FuncId.r2_is_def_eq_binding, .ifElse .empty [.i32Const 1, .ret] [],
                 .localGet 7, .i32Const 6, .i32Eq, .ifElse .empty [.i32Const 0, .ret] []] [],
               .localGet 7, .i32Const 10, .i32Eq, .ifElse .empty [.localGet 3, .call FuncId.r2_expr_a, .localGet 4, .call FuncId.r2_expr_a, .i32Eq,
                 .localGet 3, .call FuncId.r2_expr_b, .localGet 4, .call FuncId.r2_expr_b, .i32Eq, .i32And,
                 .ifElse .empty [.localGet 3, .call FuncId.r2_expr_c, .localGet 4, .call FuncId.r2_expr_c, .call FuncId.is_def_eq, .ifElse .empty [.i32Const 1, .ret] []] []] []]
              ⟨setAt lS 15 r1, g3, m3, []⟩ (fun c st1 => match c with
                | .normal | .br 0 => PWPn GeneratedVerify.verifyKernelEnv n (body_verify_def_eq_core.instrs.drop 105) st1 (DefEqPost Inv A0 e1 e2)
                | .br (d + 1) => DefEqPost Inv A0 e1 e2 (.br d) st1 | .ret => DefEqPost Inv A0 e1 e2 .ret st1) := by
          intro m3 g3 A3 hF3 hI3
          have hFA3 := KnotFrame.trans hFS (KnotFrame.trans hF1 hF3)
          have ⟨h1V3, h1D3⟩ := hFA3.1.1 (locs 3) hw1V; have ⟨h2V3, h2D3⟩ := hFA3.1.1 (locs 4) hw2V
          have hAfter4 : ∀ {m4 g4} (A4 : ArenaValid m4 g4 env lctx), KnotFrame A3 A4 → Inv A4 →
              PWPn GeneratedVerify.verifyKernelEnv n
                [.localGet 7, .i32Const 5, .i32Eq, .localGet 7, .i32Const 6, .i32Eq, .i32Or,
                 .ifElse .empty [.localGet 3, .localGet 4, .localGet 7, .call FuncId.r2_is_def_eq_binding, .ifElse .empty [.i32Const 1, .ret] [],
                   .localGet 7, .i32Const 6, .i32Eq, .ifElse .empty [.i32Const 0, .ret] []] [],
                 .localGet 7, .i32Const 10, .i32Eq, .ifElse .empty [.localGet 3, .call FuncId.r2_expr_a, .localGet 4, .call FuncId.r2_expr_a, .i32Eq,
                   .localGet 3, .call FuncId.r2_expr_b, .localGet 4, .call FuncId.r2_expr_b, .i32Eq, .i32And,
                   .ifElse .empty [.localGet 3, .call FuncId.r2_expr_c, .localGet 4, .call FuncId.r2_expr_c, .call FuncId.is_def_eq, .ifElse .empty [.i32Const 1, .ret] []] []] []]
                ⟨setAt lS 15 r1, g4, m4, []⟩ (fun c st1 => match c with
                  | .normal | .br 0 => PWPn GeneratedVerify.verifyKernelEnv n (body_verify_def_eq_core.instrs.drop 105) st1 (DefEqPost Inv A0 e1 e2)
                  | .br (d + 1) => DefEqPost Inv A0 e1 e2 (.br d) st1 | .ret => DefEqPost Inv A0 e1 e2 .ret st1) := by
            intro m4 g4 A4 hF4 hI4
            have hFA4 := KnotFrame.trans hFA3 hF4
            have ⟨h1V4, h1D4⟩ := hFA4.1.1 (locs 3) hw1V; have ⟨h2V4, h2D4⟩ := hFA4.1.1 (locs 4) hw2V
            have hAfter56 : ∀ {m5 g5} (A5 : ArenaValid m5 g5 env lctx), KnotFrame A4 A5 → Inv A5 →
                PWPn GeneratedVerify.verifyKernelEnv n
                  [.localGet 7, .i32Const 10, .i32Eq, .ifElse .empty [.localGet 3, .call FuncId.r2_expr_a, .localGet 4, .call FuncId.r2_expr_a, .i32Eq,
                     .localGet 3, .call FuncId.r2_expr_b, .localGet 4, .call FuncId.r2_expr_b, .i32Eq, .i32And,
                     .ifElse .empty [.localGet 3, .call FuncId.r2_expr_c, .localGet 4, .call FuncId.r2_expr_c, .call FuncId.is_def_eq, .ifElse .empty [.i32Const 1, .ret] []] []] []]
                  ⟨setAt lS 15 r1, g5, m5, []⟩ (fun c st1 => match c with
                    | .normal | .br 0 => PWPn GeneratedVerify.verifyKernelEnv n (body_verify_def_eq_core.instrs.drop 105) st1 (DefEqPost Inv A0 e1 e2)
                    | .br (d + 1) => DefEqPost Inv A0 e1 e2 (.br d) st1 | .ret => DefEqPost Inv A0 e1 e2 .ret st1) := by
              intro m5 g5 A5 hF5 hI5
              have hFA5 := KnotFrame.trans hFA4 hF5
              have ⟨h1V5, h1D5⟩ := hFA5.1.1 (locs 3) hw1V; have ⟨h2V5, h2D5⟩ := hFA5.1.1 (locs 4) hw2V
              apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Eq; apply pwpn_ifElse
              · intro ht10
                have ht10E1 : (A5.denoteExpr (locs 3)).tag = 10 := by rw [h1D5, ← h1DS, ← h1D1, ← hL7]; exact pwpn_eq_of_bool_true ht10
                have ht10E2 : (A5.denoteExpr (locs 4)).tag = 10 := by rw [h2D5, ← htagEq0, ← h1D5, ht10E1]
                obtain ⟨hc1V, hd1P⟩ := pwpn_denote_tag10 A5 h1V5 ht10E1; obtain ⟨hc2V, hd2P⟩ := pwpn_denote_tag10 A5 h2V5 ht10E2
                apply pwpn_localGet; rw [hL3]; refine v_call_expr_a A5 h1V5 ?_
                apply pwpn_localGet; rw [hL4]; refine v_call_expr_a A5 h2V5 ?_; apply pwpn_i32Eq
                apply pwpn_localGet; rw [hL3]; refine v_call_expr_b A5 h1V5 ?_
                apply pwpn_localGet; rw [hL4]; refine v_call_expr_b A5 h2V5 ?_; apply pwpn_i32Eq; apply pwpn_i32And; apply pwpn_ifElse
                · intro hsp
                  have ⟨hsEq, hiEq⟩ : m5.read32 (exprAddr (locs 3) + 4) = m5.read32 (exprAddr (locs 4) + 4) ∧
                      m5.read32 (exprAddr (locs 3) + 8) = m5.read32 (exprAddr (locs 4) + 8) := by
                    cases hb1 : (m5.read32 (exprAddr (locs 3) + 4) == m5.read32 (exprAddr (locs 4) + 4)) <;>
                      cases hb2 : (m5.read32 (exprAddr (locs 3) + 8) == m5.read32 (exprAddr (locs 4) + 8)) <;>
                      simp [hb1, hb2, boolToU32] at hsp; exact ⟨beq_iff_eq.mp hb1, beq_iff_eq.mp hb2⟩
                  apply pwpn_localGet; rw [hL3]; refine v_call_expr_c A5 h1V5 ?_
                  apply pwpn_localGet; rw [hL4]; refine v_call_expr_c A5 h2V5 ?_
                  refine v_call_is_def_eq_knot ih A5 hI5 hc1V hc2V fun m6 g6 A6 r6 hF6 hI6 hr6 => ?_; apply pwpn_ifElse
                  · intro hnz; apply pwpn_i32Const; apply pwpn_ret
                    exact pwpn_defEqPost_single A6 (KnotFrame.trans hF0 (KnotFrame.trans hFA5 hF6)) hI6
                      (fun _ => hcl (by rw [← h1D5, ← h2D5, hd1P, hd2P, hsEq, hiEq]; exact C.hProjCong (hr6 (pwpn_ne0_of_bne_true hnz))))
                  · intro _; (repeat apply pwpn_nil); exact hTail A6 (KnotFrame.trans hFA5 hF6) hI6 _ hL3 hL4
                · intro _; (repeat apply pwpn_nil); exact hTail A5 hFA5 hI5 _ hL3 hL4
              · intro _; apply pwpn_nil; apply pwpn_nil; exact hTail A5 hFA5 hI5 _ hL3 hL4
            apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Eq; apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Eq; apply pwpn_i32Or; apply pwpn_ifElse
            · intro _; apply pwpn_localGet; apply pwpn_localGet; apply pwpn_localGet; rw [hL3, hL4]
              refine C.hBinding A4 hI4 h1V4 h2V4 fun m5 g5 A5 r5 hF5 hI5 hr5 => ?_; apply pwpn_ifElse
              · intro hnz; apply pwpn_i32Const; apply pwpn_ret
                exact pwpn_defEqPost_single A5 (KnotFrame.trans hF0 (KnotFrame.trans hFA4 hF5)) hI5
                  (fun _ => hcl (by rw [← h1D4, ← h2D4]; exact hr5 (pwpn_ne0_of_bne_true hnz)))
              · intro _; apply pwpn_nil; apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Eq; apply pwpn_ifElse
                · intro _; apply pwpn_i32Const; apply pwpn_ret
                  exact pwpn_defEqPost_single A5 (KnotFrame.trans hF0 (KnotFrame.trans hFA4 hF5)) hI5 (fun h => absurd rfl h)
                · intro _; apply pwpn_nil; apply pwpn_nil; exact hAfter56 A5 hF5 hI5
            · intro _; apply pwpn_nil; exact hAfter56 A4 (KnotFrame.refl A4) hI4
          apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Eq; apply pwpn_ifElse
          · intro _; apply pwpn_localGet; apply pwpn_localGet; apply pwpn_i32Const; rw [hL3, hL4]
            refine C.hSpine A3 hI3 h1V3 h2V3 fun m4 g4 A4 r4 hF4 hI4 hr4 => ?_; apply pwpn_ifElse
            · intro hnz; apply pwpn_i32Const; apply pwpn_ret
              exact pwpn_defEqPost_single A4 (KnotFrame.trans hF0 (KnotFrame.trans hFA3 hF4)) hI4
                (fun _ => hcl (by rw [← h1D3, ← h2D3]; exact hr4 (pwpn_ne0_of_bne_true hnz)))
            · intro _; apply pwpn_nil; apply pwpn_nil; exact hAfter4 A4 hF4 hI4
          · intro _; apply pwpn_nil; exact hAfter4 A3 (KnotFrame.refl A3) hI3
        apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Eq; apply pwpn_ifElse
        · intro ht3
          have ht3E1 : (A1.denoteExpr (locs 3)).tag = 3 := by rw [← hL7]; exact pwpn_eq_of_bool_true ht3
          have ht3E2 : (A1.denoteExpr (locs 4)).tag = 3 := by rw [h2D1, h2DS, ← htagEq0, ← h1DS, ← h1D1, ht3E1]
          obtain ⟨_, ls1, hd1C⟩ := pwpn_denote_tag3 A1 h1V1 ht3E1; obtain ⟨_, ls2, hd2C⟩ := pwpn_denote_tag3 A1 h2V1 ht3E2
          apply pwpn_localGet; rw [hL3]; refine v_call_expr_a A1 h1V1 ?_
          apply pwpn_localGet; rw [hL4]; refine v_call_expr_a A1 h2V1 ?_; apply pwpn_i32Eq
          apply pwpn_localGet; rw [hL3]; refine v_call_expr_b A1 h1V1 ?_
          apply pwpn_localGet; rw [hL3]; refine v_call_expr_c A1 h1V1 ?_
          apply pwpn_localGet; rw [hL4]; refine v_call_expr_b A1 h2V1 ?_
          apply pwpn_localGet; rw [hL4]; refine v_call_expr_c A1 h2V1 ?_
          refine C.hLevelsEquiv A1 hI1 h1V1 h2V1 hd1C hd2C fun rL hrL => ?_
          apply pwpn_i32And; apply pwpn_ifElse
          · intro hboth; apply pwpn_i32Const; apply pwpn_ret; obtain ⟨hnmEq, hrLne⟩ := pwpn_eq_and_ne0 hboth
            exact pwpn_defEqPost_single A1 (KnotFrame.trans hF0 (KnotFrame.trans hFS hF1)) hI1
              (fun _ => hcl (by rw [← h1DS, ← h2DS, ← h1D1, ← h2D1, hd1C, hd2C, hnmEq]; exact Spec.IsDefEq.const (hrL hrLne)))
          · intro _; apply pwpn_nil; apply pwpn_nil; exact hAfter3 A1 (KnotFrame.refl A1) hI1
        · intro _; apply pwpn_nil; exact hAfter3 A1 (KnotFrame.refl A1) hI1
      apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Eq; apply pwpn_ifElse
      · intro ht1
        have ht1E1 : (A1.denoteExpr (locs 3)).tag = 1 := by rw [← hL7]; exact pwpn_eq_of_bool_true ht1
        have ht1E2 : (A1.denoteExpr (locs 4)).tag = 1 := by rw [h2D1, h2DS, ← htagEq0, ← h1DS, ← h1D1, ht1E1]
        apply pwpn_localGet; rw [hL3]; refine v_call_expr_a A1 h1V1 ?_
        apply pwpn_localGet; rw [hL4]; refine v_call_expr_a A1 h2V1 ?_; apply pwpn_i32Eq; apply pwpn_ifElse
        · intro hfv; apply pwpn_i32Const; apply pwpn_ret
          exact pwpn_defEqPost_single A1 (KnotFrame.trans hF0 (KnotFrame.trans hFS hF1)) hI1
            (fun _ => hcl (by rw [← h1DS, ← h2DS, ← h1D1, ← h2D1, pwpn_denote_tag1 A1 h1V1 ht1E1, pwpn_denote_tag1 A1 h2V1 ht1E2, pwpn_eq_of_bool_true hfv]; exact Spec.IsDefEq.refl _))
        · intro _; apply pwpn_nil; apply pwpn_nil; exact hAfter1
      · intro _; apply pwpn_nil; exact hAfter1
  -- Main entry at drop 43: equality check, tags, eta/lit dispatches, same-tag block, tail
  dsimp only [body_verify_def_eq_core, List.drop]
  apply pwpn_localGet; apply pwpn_localGet; apply pwpn_i32Eq; apply pwpn_ifElse
  · intro heq; apply pwpn_i32Const; apply pwpn_ret
    exact pwpn_defEqPost_single A hF0 hI (fun _ => hcl (by rw [pwpn_eq_of_bool_true heq]; exact Spec.IsDefEq.refl _))
  · intro _; apply pwpn_nil
    apply pwpn_localGet; refine v_call_expr_tag A hw1V ?_; apply pwpn_localSet
    apply pwpn_localGet; simp only [setAt, show (4 == 7) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    refine v_call_expr_tag A hw2V ?_; apply pwpn_localSet
    have hAfterEta : ∀ {mE gE} (AE : ArenaValid mE gE env lctx), KnotFrame A AE → Inv AE →
        PWPn GeneratedVerify.verifyKernelEnv n (body_verify_def_eq_core.instrs.drop 69) ⟨setAt (setAt locs 7 (A.denoteExpr (locs 3)).tag) 8 (A.denoteExpr (locs 4)).tag, gE, mE, []⟩ (DefEqPost Inv A0 e1 e2) := by
      intro mE gE AE hFE hIE; dsimp only [body_verify_def_eq_core, List.drop]
      have ⟨h1VE, h1DE⟩ := hFE.1.1 (locs 3) hw1V; have ⟨h2VE, h2DE⟩ := hFE.1.1 (locs 4) hw2V
      have hB : ∀ (t : UInt32) (fid : Nat) (hF : VDefEqBinPwpn env Inv n fid) (restIs : List Instr),
          PWPn GeneratedVerify.verifyKernelEnv n restIs ⟨setAt (setAt locs 7 (A.denoteExpr (locs 3)).tag) 8 (A.denoteExpr (locs 4)).tag, gE, mE, []⟩ (DefEqPost Inv A0 e1 e2) →
          PWPn GeneratedVerify.verifyKernelEnv n (.localGet 7 :: .i32Const t :: .i32Eq :: .localGet 8 :: .i32Const t :: .i32Ne :: .i32And ::
            .ifElse .empty [.localGet 3, .localGet 4, .call fid, .ret] [] ::
            .localGet 7 :: .i32Const t :: .i32Ne :: .localGet 8 :: .i32Const t :: .i32Eq :: .i32And ::
            .ifElse .empty [.localGet 4, .localGet 3, .call fid, .ret] [] :: restIs)
            ⟨setAt (setAt locs 7 (A.denoteExpr (locs 3)).tag) 8 (A.denoteExpr (locs 4)).tag, gE, mE, []⟩ (DefEqPost Inv A0 e1 e2) := by
        intro t fid hF restIs hNext
        apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Eq; apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Ne; apply pwpn_i32And; apply pwpn_ifElse
        · intro _; apply pwpn_localGet; apply pwpn_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
          refine hF AE hIE h1VE h2VE fun m1 g1 A1 r1 hF1 hI1 hr1 => ?_; apply pwpn_ret
          exact pwpn_defEqPost_single A1 (KnotFrame.trans hF0 (KnotFrame.trans hFE hF1)) hI1 (fun hnz => hcl (by rw [← h1DE, ← h2DE]; exact hr1 hnz))
        · intro _; apply pwpn_nil; apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Ne; apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Eq; apply pwpn_i32And; apply pwpn_ifElse
          · intro _; apply pwpn_localGet; apply pwpn_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
            refine hF AE hIE h2VE h1VE fun m1 g1 A1 r1 hF1 hI1 hr1 => ?_; apply pwpn_ret
            exact pwpn_defEqPost_single A1 (KnotFrame.trans hF0 (KnotFrame.trans hFE hF1)) hI1 (fun hnz => hcl (Spec.IsDefEq.symm (by rw [← h1DE, ← h2DE]; exact hr1 hnz)))
          · intro _; apply pwpn_nil; exact hNext
      refine hB 8 FuncId.r2_def_eq_lit_nat C.hLitNat _ (hB 9 FuncId.r2_def_eq_lit_str C.hLitStr _ ?_)
      apply pwpn_localGet; apply pwpn_localGet; apply pwpn_i32Eq; apply pwpn_ifElse
      · intro hteq; apply pwpn_localGet; apply pwpn_localGet; apply pwpn_localGet
        have hteq0 : (A.denoteExpr (locs 3)).tag = (A.denoteExpr (locs 4)).tag := by
          simp only [setAt, show (7 == 8) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hteq; exact pwpn_eq_of_bool_true hteq
        exact hSameBody AE hFE hIE _ (by simp [setAt]) (by simp [setAt]) (by simp [setAt]) hteq0
      · intro _; apply pwpn_nil; exact hTail AE hFE hIE _ (by simp [setAt]) (by simp [setAt])
    have hAfterEta1 : ∀ {m1 g1} (A1 : ArenaValid m1 g1 env lctx), KnotFrame A A1 → Inv A1 →
        PWPn GeneratedVerify.verifyKernelEnv n (body_verify_def_eq_core.instrs.drop 61) ⟨setAt (setAt locs 7 (A.denoteExpr (locs 3)).tag) 8 (A.denoteExpr (locs 4)).tag, g1, m1, []⟩ (DefEqPost Inv A0 e1 e2) := by
      intro m1 g1 A1 hF1 hI1; dsimp only [body_verify_def_eq_core, List.drop]
      have ⟨h1V1, h1D1⟩ := hF1.1.1 (locs 3) hw1V; have ⟨h2V1, h2D1⟩ := hF1.1.1 (locs 4) hw2V
      apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Ne; apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Eq; apply pwpn_i32And; apply pwpn_ifElse
      · intro _; apply pwpn_localGet; apply pwpn_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
        refine C.hEta A1 hI1 h2V1 h1V1 fun m2 g2 A2 r2 hF2 hI2 hr2 => ?_; apply pwpn_ifElse
        · intro hnz; apply pwpn_i32Const; apply pwpn_ret
          exact pwpn_defEqPost_single A2 (KnotFrame.trans hF0 (KnotFrame.trans hF1 hF2)) hI2
            (fun _ => hcl (Spec.IsDefEq.symm (by rw [← h1D1, ← h2D1]; exact hr2 (pwpn_ne0_of_bne_true hnz))))
        · intro _; apply pwpn_nil; apply pwpn_nil; exact hAfterEta A2 (KnotFrame.trans hF1 hF2) hI2
      · intro _; apply pwpn_nil; exact hAfterEta A1 hF1 hI1
    apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Eq; apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Ne; apply pwpn_i32And; apply pwpn_ifElse
    · intro _; apply pwpn_localGet; apply pwpn_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
      refine C.hEta A hI hw1V hw2V fun m1 g1 A1 r1 hF1 hI1 hr1 => ?_; apply pwpn_ifElse
      · intro hnz; apply pwpn_i32Const; apply pwpn_ret
        exact pwpn_defEqPost_single A1 (KnotFrame.trans hF0 hF1) hI1 (fun _ => hcl (hr1 (pwpn_ne0_of_bne_true hnz)))
      · intro _; apply pwpn_nil; apply pwpn_nil; exact hAfterEta1 A1 hF1 hI1
    · intro _; apply pwpn_nil; exact hAfterEta1 A (KnotFrame.refl A) hI

end Proofs.VerifyProfile
