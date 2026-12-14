import Proofs.VerifyProfile.AllocExpr
import Proofs.InferAppBinder.InstWrapper

/-!
  `Proofs.VerifyProfile.AllocSubst` — Wave 29 Track A2:
  Real-bytecode `PWP` / `PWPn` discharges for substitution helpers on `GeneratedVerify.verifyKernelEnv`:
  1. `v_inst1_spa_pwp` (`spec_86`, `$expr_instantiate1` preserving `SpaArgsLayout`)
  2. `v_instRevClosed_spa_pwp` (`spec_132`, `$r2_inst_rev_closed` preserving `SpaArgsLayout`,
     directly lifting `Proofs.InferAppBinder.r2_inst_rev_closed_triple` with 0 assumed subst contracts!)
  3. `v_substLevels_pwp` (`spec_148`, `$r2_subst_levels` real-bytecode wrapper around `$expr_subst_levels`)
-/

namespace Proofs.VerifyProfile

open Wasm Wasm.Hoare Kernel Spec Generated.All Generated.Vertical Generated.Decoded
open Proofs.VerticalCore Proofs.VerticalLeaf Proofs.DeclAlloc Proofs.VerticalF2 Proofs.SubstRec Proofs.VerticalF3
open Proofs.CoreDttSound Proofs.WhnfDefEqSound
open Proofs.InferAppBinder (r2_inst_rev_closed_triple decode_spec_132)

-- =============================================================================
-- 1. `v_inst1_spa_pwp` (`spec_86`, `$expr_instantiate1` preserving `SpaArgsLayout`)
-- =============================================================================

set_option maxRecDepth 8192 in theorem v_h80  : GeneratedVerify.verifyKernelEnv FuncId.subst_next_epoch = some spec_80 := rfl
set_option maxRecDepth 8192 in theorem v_h86  : GeneratedVerify.verifyKernelEnv FuncId.expr_instantiate1 = some spec_86 := rfl
set_option maxRecDepth 8192 in theorem v_h90  : GeneratedVerify.verifyKernelEnv FuncId.expr_subst_levels = some GeneratedVerify.spec_90 := rfl
set_option maxRecDepth 8192 in theorem v_h130 : GeneratedVerify.verifyKernelEnv FuncId.r2_subst_bvar_leaf = some spec_130 := rfl
set_option maxRecDepth 8192 in theorem v_h131 : GeneratedVerify.verifyKernelEnv FuncId.r2_inst_rev_closed_rec = some spec_131 := rfl
set_option maxRecDepth 8192 in theorem v_h132 : GeneratedVerify.verifyKernelEnv FuncId.r2_inst_rev_closed = some spec_132 := rfl
set_option maxRecDepth 8192 in theorem v_h148 : GeneratedVerify.verifyKernelEnv FuncId.r2_subst_levels = some spec_148 := rfl

/-- Lifts any `$expr_instantiate1` (`spec_86`) `PWP` that preserves `g 9` and Work Stack A
    `[0x3A000000, 0x3B000000)` directly into `VerifyClosedAllocSubstOps.inst1_spa_pwp`! -/
theorem v_inst1_spa_pwp {env : VEnv} {Inv : KnotInv env}
    (hSpABounds : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → 0x3A000000 ≤ (g 9).toNat ∧ (g 9).toNat ≤ 0x3B000000)
    (hInst1 : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ (bd val : UInt32), A.exprValid bd → A.exprValid val →
      ∃ spec body, GeneratedVerify.verifyKernelEnv FuncId.expr_instantiate1 = some spec ∧
        Decode.decodeBody spec.rawBytes = some body ∧ spec.numParams = 2 ∧ spec.numResults = 1 ∧
        PWP GeneratedVerify.verifyKernelEnv body.instrs ⟨initLocals [bd, val], g, m, []⟩
          (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
            st1.globals 9 = g 9 ∧ memAgreeOn m st1.mem 0x3A000000 0x3B000000 ∧
            ∃ A1 : ArenaValid st1.mem st1.globals env lctx, KnotFrame A A1 ∧ Inv A1 ∧
              A1.exprValid r ∧ A1.denoteExpr r = (A.denoteExpr bd).instantiate1 (A.denoteExpr val))) :
    ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A →
      ∀ (bd val spRec : UInt32) (args : List VExpr),
        A.exprValid bd → A.exprValid val → 0x3A000000 ≤ spRec.toNat → SpaArgsLayout A spRec (g 9) args →
        ∃ spec body, GeneratedVerify.verifyKernelEnv FuncId.expr_instantiate1 = some spec ∧
          Decode.decodeBody spec.rawBytes = some body ∧ spec.numParams = 2 ∧ spec.numResults = 1 ∧
          PWP GeneratedVerify.verifyKernelEnv body.instrs ⟨initLocals [bd, val], g, m, []⟩
            (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
              ∃ A1 : ArenaValid st1.mem st1.globals env lctx, KnotFrame A A1 ∧ Inv A1 ∧
                SpaArgsLayout A1 spRec (st1.globals 9) args ∧
                A1.exprValid r ∧ A1.denoteExpr r = (A.denoteExpr bd).instantiate1 (A.denoteExpr val)) := by
  intro m g lctx A hI bd val spRec args hbd hval hSpLo hSpa
  obtain ⟨sp, bdI, hE, hD, hP, hR, hPwp⟩ := hInst1 A hI bd val hbd hval
  refine ⟨sp, bdI, hE, hD, hP, hR, hPwp.weaken fun cc st1 hPost hcc r htk => ?_⟩
  obtain ⟨hg9, hAgA, A1, hKF, hI1, hrV, hrD⟩ := hPost hcc r htk
  have hSpa1 : SpaArgsLayout A1 spRec (st1.globals 9) args := by
    rw [hg9]; exact SpaArgsLayout.of_knotFrame_spA hKF hAgA hSpLo (hSpABounds A hI).2 hSpa
  exact ⟨A1, hKF, hI1, hSpa1, hrV, hrD⟩

-- =============================================================================
-- 2. `v_instRevClosed_spa_pwp` (`spec_132`, `$r2_inst_rev_closed` on `verifyKernelEnv`)
-- =============================================================================

/-- Real-bytecode `PWPn` for `$r2_inst_rev_closed` (`spec_132`) on `GeneratedVerify.verifyKernelEnv`
    preserving `SpaArgsLayout`, directly lifting `Proofs.InferAppBinder.r2_inst_rev_closed_triple`! -/
theorem v_instRevClosed_spa_pwp {env : VEnv} {Inv : KnotInv env}
    (hSpABounds : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → 0x3A000000 ≤ (g 9).toNat ∧ (g 9).toNat ≤ 0x3B000000)
    (hFreshEp : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A →
      ∀ s : Nat, s < 4096 → m.read32 ((0x38000000 : UInt32) + UInt32.ofNat (s * 16) + 12) ≠ nextEpochVal (g 21))
    (hSzBound : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ e, A.exprValid e → sizeOf (A.denoteExpr e) < 2 ^ 28)
    (substCtor : ∀ {m_a g_a lctx_a} (_Aa : ArenaValid m_a g_a env lctx_a) (lctx : VLctx)
      (roBase : UInt32) (roLen : Nat), SubstCtorContract GeneratedVerify.verifyKernelEnv env lctx roBase roLen)
    (substCtor_init : ∀ {m g lctx} (A : ArenaValid m g env lctx) (roBase : UInt32) (roLen : Nat),
      Inv A → (substCtor A lctx roBase roLen).inv A)
    (substCtor_out : ∀ {m0 g0 m1 g1 lctx} (A0 : ArenaValid m0 g0 env lctx) (A1 : ArenaValid m1 g1 env lctx)
      (roBase : UInt32) (roLen : Nat),
      (substCtor A0 lctx roBase roLen).inv A1 →
      KnotFrame A0 A1 ∧ Inv A1 ∧ g1 9 = g0 9 ∧ g1 10 = g0 10 ∧ memAgreeOn m0 m1 0x3A000000 0x3B000000) :
    ∀ (n : Nat) {m g lctx} (A : ArenaValid m g env lctx), Inv A →
      ∀ (bd spB0 cnt spRec : UInt32) (pushed remArgs : List VExpr),
        A.exprValid bd → 0x3B000000 ≤ spB0.toNat → ArgsValid A spB0 cnt.toNat pushed →
        0x3A000000 ≤ spRec.toNat → SpaArgsLayout A spRec (g 9) remArgs →
        ∀ {locs rest is Q},
          (∀ m' g' (A' : ArenaValid m' g' env lctx) r, KnotFrame A A' → Inv A' → g' 10 = g 10 →
            SpaArgsLayout A' spRec (g' 9) remArgs →
            A'.exprValid r ∧ A'.denoteExpr r = VExpr.instantiateRevClosed pushed 0 (A.denoteExpr bd) →
            PWPn GeneratedVerify.verifyKernelEnv n is ⟨locs, g', m', r :: rest⟩ Q) →
          PWPn GeneratedVerify.verifyKernelEnv n (.call FuncId.r2_inst_rev_closed :: is)
            ⟨locs, g, m, (0 : UInt32) :: cnt :: spB0 :: bd :: rest⟩ Q := by
  intro n m g lctx A hI bd spB0 cnt spRec pushed remArgs hbdV hSpBLo hArgs hSpRecLo hSpa locs rest is Q hk
  have hTr := r2_inst_rev_closed_triple GeneratedVerify.verifyKernelEnv env lctx spB0 cnt pushed
    (substCtor A lctx spB0 cnt.toNat) v_h80 v_h130 v_h131 (Or.inr (by omega))
    A bd 0 (by have := hSzBound A hI bd hbdV; rw [show (0 : UInt32).toNat = 0 from rfl]; omega)
    (substCtor_init A spB0 cnt.toNat hI) hArgs (hFreshEp A hI) hbdV
  refine Wasm.Hoare.pwpn_call_pwp v_h132 decode_spec_132 rfl ((hTr _ rfl).toPWP) ?_
  rintro st1 ⟨r, hstk, A1, hCInv1, _, _, hrV, hrD⟩ rv hrv
  rw [hstk, show spec_132.numResults = 1 from rfl] at hrv
  simp only [takeResults, Option.some.injEq] at hrv; subst hrv
  obtain ⟨hKF, hI1, hg9, hg10, hAgA⟩ := substCtor_out A A1 spB0 cnt.toNat hCInv1
  have hSpa1 : SpaArgsLayout A1 spRec (st1.globals 9) remArgs := by
    rw [hg9]; exact SpaArgsLayout.of_knotFrame_spA hKF hAgA hSpRecLo (hSpABounds A hI).2 hSpa
  exact hk st1.mem st1.globals A1 r hKF hI1 hg10 hSpa1 ⟨hrV, by simpa using hrD⟩

-- =============================================================================
-- 3. `v_substLevels_pwp` (`spec_148`, `$r2_subst_levels` on `verifyKernelEnv`)
-- =============================================================================

def r2SubstLevelsInstrs : List Instr :=
  [.globalGet 3, .localSet 4,
   .globalGet 4, .localSet 5,
   .localGet 0, .localGet 1, .localGet 2, .localGet 3, .call FuncId.expr_subst_levels, .localSet 6,
   .globalGet 3, .localGet 4, .i32Eq, .ifElse .empty [.localGet 5, .globalSet 4] [],
   .localGet 6]

theorem v_dec_148 :
    Decode.decodeBody spec_148.rawBytes = some ⟨3, r2SubstLevelsInstrs⟩ := rfl

/-- Real-bytecode `PWP` for `$r2_subst_levels` (`spec_148`) on `GeneratedVerify.verifyKernelEnv`:
    discharges the `g_expr_cnt` / `g_aux_ptr` save-restore wrapper around `$expr_subst_levels`
    (`GeneratedVerify.spec_90`) directly from real bytecode! -/
theorem v_substLevels_pwp {env : VEnv} {Inv : KnotInv env}
    (hG4Mod : ∀ {m : ByteMem} {g : Nat → UInt32} {lctx} (A : ArenaValid m g env lctx), Inv A → ∀ (v : UInt32),
      ∃ A' : ArenaValid m (setAt g 4 v) env lctx,
        KnotFrame A A' ∧ Inv A' ∧ A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr)
    (hExprSubstLevels : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A →
      ∀ (tyIdx lpOff lvlsOff lvlsLen : UInt32) (d : VDecl) (ls : List VLevel),
        A.exprValid tyIdx → A.denoteExpr tyIdx = d.type → ls.length = d.lparams.length → lvlsLen.toNat = ls.length →
        ∃ body, Decode.decodeBody GeneratedVerify.spec_90.rawBytes = some body ∧
          PWP GeneratedVerify.verifyKernelEnv body.instrs ⟨initLocals [tyIdx, lpOff, lvlsOff, lvlsLen], g, m, []⟩
            (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
              ∃ A1 : ArenaValid st1.mem st1.globals env lctx, KnotFrame A A1 ∧ Inv A1 ∧
                (r ≠ 0 → A1.exprValid r ∧ A1.denoteExpr r = d.type.substLevels d.lparams ls))) :
    ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A →
      ∀ (tyIdx lpOff lvlsOff lvlsLen : UInt32) (d : VDecl) (ls : List VLevel),
        A.exprValid tyIdx → A.denoteExpr tyIdx = d.type → ls.length = d.lparams.length → lvlsLen.toNat = ls.length →
        ∃ spec body, GeneratedVerify.verifyKernelEnv FuncId.r2_subst_levels = some spec ∧
          Decode.decodeBody spec.rawBytes = some body ∧ spec.numParams = 4 ∧ spec.numResults = 1 ∧
          PWP GeneratedVerify.verifyKernelEnv body.instrs ⟨initLocals [tyIdx, lpOff, lvlsOff, lvlsLen], g, m, []⟩
            (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
              ∃ A1 : ArenaValid st1.mem st1.globals env lctx, KnotFrame A A1 ∧ Inv A1 ∧
                (r ≠ 0 → A1.exprValid r ∧ A1.denoteExpr r = d.type.substLevels d.lparams ls)) := by
  intro m g lctx A hI tyIdx lpOff lvlsOff lvlsLen d ls htyV htyD hlen hlenN
  refine ⟨spec_148, ⟨3, r2SubstLevelsInstrs⟩, v_h148, v_dec_148, rfl, rfl, ?_⟩
  unfold r2SubstLevelsInstrs
  apply pwp_globalGet; apply pwp_localSet; apply pwp_globalGet; apply pwp_localSet
  apply pwp_localGet; apply pwp_localGet; apply pwp_localGet; apply pwp_localGet
  simp only [setAt, initLocals, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨bd90, hDec90, hPwp90⟩ := hExprSubstLevels A hI tyIdx lpOff lvlsOff lvlsLen d ls htyV htyD hlen hlenN
  refine pwp_call_raw v_h90 hDec90 rfl (hPwp90.weaken fun cb st1 hPost hcb rv hrv => ?_)
  cases hstk : st1.stack with
  | nil => rw [hstk, show GeneratedVerify.spec_90.numResults = 1 from rfl] at hrv; cases hrv
  | cons res _ =>
    rw [hstk, show GeneratedVerify.spec_90.numResults = 1 from rfl] at hrv
    simp only [takeResults, Option.some.injEq] at hrv; subst hrv
    obtain ⟨A1, hKF1, hI1, hResOk⟩ := hPost hcb res (by simp [hstk, takeResults])
    apply pwp_localSet; apply pwp_globalGet; apply pwp_localGet; apply pwp_i32Eq; apply pwp_ifElse
    · intro _
      apply pwp_localGet; apply pwp_globalSet; apply pwp_nil; apply pwp_localGet; apply pwp_nil
      intro _ r htk
      simp only [setAt, beq_self_eq_true, ↓reduceIte,
        takeResults, Option.some.injEq, List.cons.injEq, and_true] at htk; subst htk
      obtain ⟨A2, hKF2, hI2, hEV2, hDE2⟩ := hG4Mod A1 hI1 (g 4)
      refine ⟨A2, KnotFrame.trans hKF1 hKF2, hI2, fun hne => ?_⟩
      obtain ⟨hV, hD⟩ := hResOk hne
      exact ⟨by rw [hEV2]; exact hV, by rw [hDE2]; exact hD⟩
    · intro _; apply pwp_nil; apply pwp_localGet; apply pwp_nil
      intro _ r htk
      simp only [setAt, beq_self_eq_true, ↓reduceIte,
        takeResults, Option.some.injEq, List.cons.injEq, and_true] at htk; subst htk
      exact ⟨A1, hKF1, hI1, hResOk⟩

end Proofs.VerifyProfile
