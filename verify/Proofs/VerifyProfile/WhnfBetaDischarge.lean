import Proofs.VerifyProfile.WhnfBetaHelpers

/-!
  `Proofs.VerifyProfile.WhnfBetaDischarge` — Wave 28 Track A2:
  Real-bytecode `PWPn` discharge of **`hBetaBlock`** (`whnfBetaInstrs`, 241B)
  on BOTH `allKernelEnv` and `GeneratedVerify.verifyKernelEnv`!
-/

namespace Proofs.VerifyProfile

open Wasm Wasm.Hoare Kernel Spec Generated.All Generated.Vertical Generated.Decoded
open Proofs.VerticalCore Proofs.VerticalLeaf Proofs.DeclAlloc Proofs.VerticalF2 Proofs.SubstRec Proofs.VerticalF3
open Proofs.CoreDttSound
open Proofs.WhnfDefEqSound (SpaArgsLayout WhnfScratchRegion whnfBetaInstrs)

/-- **Discharged `hBetaBlock` (`whnfBetaInstrs`, 241B)** directly from real Wasm32 bytecode on
    BOTH `allKernelEnv` and `GeneratedVerify.verifyKernelEnv`!
    Discharges:
    - Non-Lam fallthrough (`Q .normal`, 0 hyp)
    - Lam with 0 args exit (`Q (.br 1)`, 0 hyp)
    - Fast single-beta path (`$expr_instantiate1` + `$stat_inc` + `.br 3` → `Q (.br 0)`)
    - Multi-Lam batch-beta loop pushing closed args onto Work Stack B + `$r2_inst_rev_closed` + `$stat_inc` + `.br 2` → `Q (.br 0)`. -/
theorem hBetaBlock_discharged {envM : ModuleEnv} {env : VEnv} {Inv : KnotInv env}
    (B : WhnfEvalBytecodeEnv envM) (h128 : envM FuncId.r2_expr_lbr = some spec_128)
    (hScratchMod : ∀ {m m' : ByteMem} {g g' : Nat → UInt32} {lctx} (A : ArenaValid m g env lctx), Inv A →
      m'.sizeBytes = m.sizeBytes →
      (∀ x : UInt32, ¬ WhnfScratchRegion x.toNat → m'.read8 x = m.read8 x) →
      (∀ i : Nat, i ≠ 9 → i ≠ 10 → i ≠ 33 → i ≠ 34 → g' i = g i) →
      g' 10 = g 10 →
      (∀ x : UInt32, 0x3B000000 ≤ x.toNat → x.toNat < (g 10).toNat → m'.read8 x = m.read8 x) →
      ∃ A' : ArenaValid m' g' env lctx, KnotFrame A A' ∧ Inv A' ∧ A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr)
    (hStatMod : ∀ {m m' : ByteMem} {g : Nat → UInt32} {lctx} (A : ArenaValid m g env lctx) (A' : ArenaValid m' g env lctx)
      {spRec spEnd : UInt32} {args : List VExpr},
      SpaArgsLayout A spRec spEnd args → A'.exprValid = A.exprValid → A'.denoteExpr = A.denoteExpr →
      (∀ x : UInt32, 0x2C ≤ x.toNat → m'.read8 x = m.read8 x) → SpaArgsLayout A' spRec spEnd args)
    (inst1_pwp : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A →
      ∀ (bd val spRec : UInt32) (args : List VExpr), A.exprValid bd → A.exprValid val → SpaArgsLayout A spRec (g 9) args →
      ∃ spec body, envM FuncId.expr_instantiate1 = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
        spec.numParams = 2 ∧ spec.numResults = 1 ∧
        PWP envM body.instrs ⟨initLocals [bd, val], g, m, []⟩
          (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
            ∃ A1 : ArenaValid st1.mem st1.globals env lctx, KnotFrame A A1 ∧ Inv A1 ∧
              SpaArgsLayout A1 spRec (st1.globals 9) args ∧
              A1.exprValid r ∧ A1.denoteExpr r = (A.denoteExpr bd).instantiate1 (A.denoteExpr val)))
    (hInstRevClosed : ∀ (n : Nat) {m g lctx} (A : ArenaValid m g env lctx), Inv A →
      ∀ (bd spB0 cnt spRec : UInt32) (pushed remArgs : List VExpr),
        A.exprValid bd → SpaArgsLayout A spRec (g 9) remArgs → cnt.toNat = pushed.length →
        (∀ x ∈ pushed, x.looseBVarRange = 0) →
        ∀ {locs rest is Q},
          (∀ m' g' (A' : ArenaValid m' g' env lctx) r, KnotFrame A A' → Inv A' →
            g' 10 = g 10 → SpaArgsLayout A' spRec (g' 9) remArgs →
            A'.exprValid r ∧ A'.denoteExpr r = VExpr.instantiateRevClosed pushed 0 (A.denoteExpr bd) →
            PWPn envM n is ⟨locs, g', m', r :: rest⟩ Q) →
          PWPn envM n (.call FuncId.r2_inst_rev_closed :: is) ⟨locs, g, m, (0 : UInt32) :: cnt :: spB0 :: bd :: rest⟩ Q)
    (hWsBMod : ∀ {m m' : ByteMem} {g g' : Nat → UInt32} {lctx} (A : ArenaValid m g env lctx), Inv A →
      m'.sizeBytes = m.sizeBytes →
      (∀ x : UInt32, ¬ WhnfScratchRegion x.toNat → m'.read8 x = m.read8 x) →
      (∀ i : Nat, i ≠ 9 → i ≠ 10 → g' i = g i) →
      (∀ x : UInt32, 0x3B000000 ≤ x.toNat → x.toNat < (g 10).toNat → m'.read8 x = m.read8 x) →
      ∃ A' : ArenaValid m' g' env lctx, Proofs.InferAppBinder.ArenaMono A A' ∧ Inv A' ∧ A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr ∧
        m'.sizeBytes = m.sizeBytes ∧ g' 5 = g 5 ∧ g' 6 = g 6 ∧ g' 40 = g 40 ∧ g' 41 = g 41 ∧
        memAgreeOn m m' 0x3C 0x05000000 ∧ memAgreeOn m m' 0x32800000 0x35000000 ∧ (AuxDisjExpr A → AuxDisjExpr A'))
    (hSpBLo : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → 0x3B000000 ≤ (g 10).toNat)
    (hSpAHi : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → (g 9).toNat ≤ 0x3B000000) :
    ∀ (n : Nat) {m0 m g0 g lctx} (A0 : ArenaValid m0 g0 env lctx) (A : ArenaValid m g env lctx)
      (e0 : UInt32) (locs : Nat → UInt32) (Q : CtrlPred),
      WhnfMainState Inv A0 A e0 locs → locs 11 = (A.denoteExpr (locs 10)).tag →
      locs 12 = (g 9 - locs 9) >>> 2 →
      (∀ st' (A' : ArenaValid st'.mem st'.globals env lctx), WhnfMainState Inv A0 A' e0 st'.locals → st'.stack = [] →
        (st'.locals 11 = (A'.denoteExpr (st'.locals 10)).tag → Q .normal st') ∧ Q (.br 0) st' ∧ Q (.br 1) st') →
      PWPn envM n whnfBetaInstrs ⟨locs, g, m, []⟩ Q := by
  intro n m0 m g0 g lctx A0 A e0 locs Q hMS hl11 hl12 hCont
  obtain ⟨hFA, hIA, hl2A, h8VA, h10VA, hfpA, argsA, hSpaA, hAppEqA⟩ := hMS
  -- Helper: `$stat_inc(0x18)` using `hScratchMod` + `hStatMod`
  have hStat18 : ∀ {mS gS} (AS : ArenaValid mS gS env lctx), Inv AS → ∀ {lS : Nat → UInt32} {argsS : List VExpr},
      SpaArgsLayout AS (lS 9) (gS 9) argsS → ∀ {isS QS},
      (∀ m' (A' : ArenaValid m' gS env lctx), KnotFrame AS A' → Inv A' →
        A'.exprValid = AS.exprValid → A'.denoteExpr = AS.denoteExpr → SpaArgsLayout A' (lS 9) (gS 9) argsS →
        PWPn envM n isS ⟨lS, gS, m', []⟩ QS) →
      PWPn envM n (.call FuncId.stat_inc :: isS) ⟨lS, gS, mS, (0x18 : UInt32) :: []⟩ QS := by
    intro mS gS AS hIS lS argsS hSpaS isS QS hkS
    have hP : PWP envM [.localGet 0, .localGet 0, .i32Load 2 0, .i32Const 1, .i32Add, .i32Store 2 0]
        ⟨initLocals [0x18], gS, mS, []⟩
        (fun c st' => (c = .normal ∨ c = .ret) → st'.stack = [] ∧ st'.globals = gS ∧ st'.mem.sizeBytes = mS.sizeBytes ∧
          (∀ a : UInt32, (a.toNat < 0x18 ∨ 0x18 + 4 ≤ a.toNat) → st'.mem.read8 a = mS.read8 a)) := by
      apply pwp_localGet; apply pwp_localGet; apply pwp_i32Load; intro _ _ _
      apply pwp_i32Const; apply pwp_i32Add; apply pwp_i32Store; intro ea hea _ m' hm'
      have heaEq : ea = 0x18 := by simp [effectiveAddr, initLocals] at hea; exact hea.symm
      subst heaEq; apply pwp_nil
      exact fun _ => ⟨rfl, rfl, ByteMem.store32_sizeBytes hm', fun a ha => ByteMem.read8_store32_disjoint hm' (by decide) ha⟩
    refine pwpn_call_step_le B.h7 (fun bd h => Option.some.inj (h.symm.trans dec_7_we)) rfl (fun f _ => hP f) ?_
    intro cb st' hcb hPost rv hrv
    obtain ⟨_, hg, hsz, hdisj⟩ := hPost hcb; simp only [spec_7, takeResults, Option.some.injEq] at hrv; subst hrv; cases hg
    obtain ⟨A', hKF, hI', hEV, hDE⟩ := hScratchMod AS hIS hsz (fun x hx => hdisj x (by unfold WhnfScratchRegion at hx; omega))
      (fun _ _ _ _ _ => rfl) rfl (fun x hx _ => hdisj x (Or.inr (by omega)))
    exact hkS st'.mem A' hKF hI' hEV hDE (hStatMod AS A' hSpaS hEV hDE (fun x hx => hdisj x (Or.inr (by omega))))
  -- Single-beta helper: pops 1 arg from `g 9`, calls `expr_instantiate1(expr_c(cur), arg)`, sets `loc 10 := res`
  have hSingleBeta : ∀ {mS gS} (AS : ArenaValid mS gS env lctx) (lS : Nat → UInt32) (a : VExpr) (tl : List VExpr),
      KnotFrame A0 AS → Inv AS → lS 2 = e0 → AS.exprValid (lS 8) → AS.exprValid (lS 10) →
      (lS 4 = 0 → Spec.IsDefEq env lctx (A0.denoteExpr e0) (AS.denoteExpr (lS 8))) →
      SpaArgsLayout AS (lS 9) (gS 9) (a :: tl) →
      Spec.IsDefEq env lctx (AS.denoteExpr (lS 8)) (VExpr.mkAppList (AS.denoteExpr (lS 10)) (a :: tl)) →
      (AS.denoteExpr (lS 10)).tag = 5 →
      ∀ {isTail : List Instr} {QT : CtrlPred},
        (∀ {mR gR} (AR : ArenaValid mR gR env lctx) (lR : Nat → UInt32),
          WhnfMainState Inv A0 AR e0 lR →
          PWPn envM n isTail ⟨lR, gR, mR, []⟩ QT) →
        PWPn envM n ([.globalGet 9, .i32Const 4, .i32Sub, .globalSet 9,
                      .globalGet 9, .i32Load 2 0, .localSet 15,
                      .localGet 10, .call FuncId.r2_expr_c, .localGet 15, .call FuncId.expr_instantiate1, .localSet 10] ++ isTail)
          ⟨lS, gS, mS, []⟩ QT := by
    intro mS gS AS lS a tl hFS hIS hl2S h8VS h10VS hfpS hSpaS hAppEqS ht5S isTail QT hkT
    simp only [List.cons_append, List.nil_append]
    obtain ⟨_, haV, haD, hSpaPop⟩ := spa_pop1 hSpaS
    obtain ⟨hbdV, nm, dom, bi, hLamD⟩ := denote_tag5_lam AS h10VS ht5S
    apply Wasm.Hoare.pwpn_globalGet; apply pwpn_i32Const; apply Wasm.Hoare.pwpn_i32Sub; apply Wasm.Hoare.pwpn_globalSet
    obtain ⟨A1, hF1, hI1, hEV1, hDE1⟩ := hScratchMod (g' := setAt gS 9 (gS 9 - 4)) AS hIS rfl (fun _ _ => rfl)
      (fun i h9 _ _ _ => by dsimp only [setAt]; rw [beq_false_of_ne h9]; rfl) rfl (fun _ _ _ => rfl)
    have hSpa1 : SpaArgsLayout A1 (lS 9) (setAt gS 9 (gS 9 - 4) 9) tl := hSpaPop A1 hEV1 hDE1 (fun _ _ _ => rfl) (by simp [setAt])
    apply Wasm.Hoare.pwpn_globalGet; apply pwpn_i32Load; intro ea hea _; apply pwpn_localSet
    have heaEq : ea = gS 9 - 4 := (effAddr_eq_we hea).trans (by simp [setAt, UInt32.add_zero]); subst heaEq
    apply pwpn_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    refine pwpn_call_exprField_we A1 (by rw [hEV1]; exact h10VS) (off := 12) (by decide) B.h126 dec_126_we rfl rfl ?_
    apply pwpn_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
    obtain ⟨spI, bdI, hEI, hDI, hPI, hRI, hPwpI⟩ := inst1_pwp A1 hI1 _ _ (lS 9) tl (by rw [hEV1]; exact hbdV) (by rw [hEV1]; exact haV) hSpa1
    refine pwpn_call_step_le hEI (fun b h => Option.some.inj (h.symm.trans hDI)) (by rw [hPI]; rfl) (fun f _ => hPwpI f) ?_
    intro cbI stI hcbI hPostI rvI hrvI
    cases hstkI : stI.stack with | nil => rw [hstkI, hRI] at hrvI; cases hrvI | cons rI _ =>
      rw [hstkI, hRI] at hrvI; simp only [takeResults, Option.some.injEq] at hrvI; subst hrvI
      obtain ⟨AI, hFI, hII, hSpaI, hrIV, hrID⟩ := hPostI hcbI rI (by simp [hstkI, takeResults])
      apply pwpn_localSet
      have ⟨h8VI, h8DI⟩ := hFI.1.1 (lS 8) (by rw [hEV1]; exact h8VS)
      refine hkT AI _ ⟨KnotFrame.trans hFS (KnotFrame.trans hF1 hFI), hII, by simp [setAt, hl2S],
        by simp [setAt, h8VI], by simp [setAt, hrIV],
        fun h4z => by simp [setAt, h8DI, hDE1]; exact hfpS (by simpa [setAt] using h4z),
        tl, by simp [setAt]; exact hSpaI, ?_⟩
      simp only [setAt, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, h8DI, hrID, hDE1, haD]
      have hStep : Spec.IsDefEq env lctx (.app (AS.denoteExpr (lS 10)) a) ((AS.denoteExpr (mS.read32 (exprAddr (lS 10) + 12))).instantiate1 a) := by
        rw [hLamD]; exact Spec.IsDefEq.beta nm dom _ a bi
      exact Spec.IsDefEq.trans hAppEqS (isDefEq_mkAppList_congr hStep)
  -- Step through `whnfBetaInstrs`
  unfold whnfBetaInstrs
  apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Eq; apply pwpn_ifElse
  · intro ht5
    have htag5 : (A.denoteExpr (locs 10)).tag = 5 := by rw [← hl11]; exact eq_of_bool_we ht5
    apply pwpn_localGet; apply pwpn_i32Const; apply Wasm.Hoare.pwpn_i32GtU; apply pwpn_ifElse
    · intro hgt0
      have h12Pos : 0 < (locs 12).toNat := by
        have hgt : (0 : UInt32) < locs 12 := of_decide_eq_true (by cases hb : decide (locs 12 > 0) <;> simp [hb, boolToU32] at hgt0 ⊢)
        exact UInt32.lt_iff_toNat_lt.mp hgt
      have h12Len : (locs 12).toNat = argsA.length := by
        obtain ⟨hLe, hDiff, hLen, _⟩ := hSpaA
        rw [hl12, UInt32.toNat_shiftRight, show (2 : UInt32).toNat % 32 = 2 by decide,
            UInt32.toNat_sub_of_le (g 9) (locs 9) (UInt32.le_iff_toNat_le.mpr hLe), hDiff, Nat.shiftRight_eq_div_pow]; omega
      cases hArgs : argsA with
      | nil => simp [hArgs] at h12Len; omega
      | cons a0 tl0 =>
        subst hArgs
        obtain ⟨hbd0V, _, _, _, _⟩ := denote_tag5_lam A h10VA htag5
        apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Eq
        apply pwpn_localGet; refine pwpn_call_exprField_we A h10VA (off := 12) (by decide) B.h126 dec_126_we rfl rfl ?_
        refine pwpn_call_exprField_we A hbd0V (off := 0) (by decide) B.h123 dec_123_we rfl rfl ?_
        apply pwpn_i32Const; apply pwpn_i32Ne; apply Wasm.Hoare.pwpn_i32Or
        apply pwpn_i32Const; apply pwpn_localGet; apply pwpn_i32Const; apply Wasm.Hoare.pwpn_i32Shl; apply pwpn_i32Add
        apply pwpn_i32Load; intro _ _ _; apply pwpn_i32Eqz; apply Wasm.Hoare.pwpn_i32Or; apply pwpn_ifElse
        · intro _
          exact hSingleBeta A locs a0 tl0 hFA hIA hl2A h8VA h10VA hfpA hSpaA hAppEqA htag5
            (isTail := [.i32Const 1, .localSet 13, .i32Const 0x18, .call FuncId.stat_inc, .br 3])
            fun AR lR hMR => by
              obtain ⟨hFR, hIR, hl2R, h8VR, h10VR, hfpR, argsR, hSpaR, hAppEqR⟩ := hMR
              apply pwpn_i32Const; apply pwpn_localSet; apply pwpn_i32Const
              refine hStat18 AR hIR (by simp [setAt]; exact hSpaR) fun m' A' hF' hI' hEV' hDE' hSpa' => ?_
              apply Wasm.Hoare.pwpn_br
              exact (hCont _ A' ⟨KnotFrame.trans hFR hF', hI', by simp [setAt, hl2R], by simp [setAt, hEV', h8VR],
                by simp [setAt, hEV', h10VR], fun h4z => by simp [setAt, hDE']; exact hfpR (by simpa [setAt] using h4z),
                argsR, hSpa', by simp [setAt, hDE']; exact hAppEqR⟩ rfl).2.1
        · intro _; apply pwpn_nil
          apply Wasm.Hoare.pwpn_globalGet; apply pwpn_localSet; apply pwpn_i32Const; apply pwpn_localSet; apply pwpn_block
          let spB0 := g 10
          let BatchInv : StatePred := fun s =>
            ∃ (AB : ArenaValid s.mem s.globals env lctx) (pushed remArgs : List VExpr),
              Proofs.InferAppBinder.ArenaMono A0 AB ∧ Inv AB ∧ s.mem.sizeBytes = m0.sizeBytes ∧
              s.globals 5 = g0 5 ∧ s.globals 6 = g0 6 ∧ s.globals 40 = g0 40 ∧ s.globals 41 = g0 41 ∧
              memAgreeOn m0 s.mem 0x3C 0x05000000 ∧ memAgreeOn m0 s.mem 0x32800000 0x35000000 ∧
              memAgreeOn m0 s.mem 0x3B000000 (g0 10).toNat ∧
              (AuxDisjExpr A0 → AuxDisjExpr AB) ∧
              s.stack = [] ∧ s.locals 2 = e0 ∧ s.locals 12 = locs 12 ∧ s.locals 34 = spB0 ∧
              (g0 10).toNat ≤ spB0.toNat ∧ spB0.toNat ≤ (s.globals 10).toNat ∧
              AB.exprValid (s.locals 8) ∧ AB.exprValid (s.locals 10) ∧
              (s.locals 4 = 0 → Spec.IsDefEq env lctx (A0.denoteExpr e0) (AB.denoteExpr (s.locals 8))) ∧
              SpaArgsLayout AB (s.locals 9) (s.globals 9) remArgs ∧
              (s.locals 50).toNat = pushed.length ∧
              (∀ x ∈ pushed, x.looseBVarRange = 0) ∧
              (s.locals 50 = 0 → remArgs = a0 :: tl0 ∧ (AB.denoteExpr (s.locals 10)).tag = 5 ∧ s.globals 10 = spB0) ∧
              (s.locals 50).toNat + remArgs.length = (a0 :: tl0).length ∧
              Spec.IsDefEq env lctx (AB.denoteExpr (s.locals 8))
                (VExpr.mkAppList (VExpr.instantiateRevClosed pushed 0 (AB.denoteExpr (s.locals 10))) remArgs)
          have hSpB0Ge : (g0 10).toNat ≤ spB0.toNat := by
            have := hFA.2.2.2.2.1; rw [show spB0 = g 10 from rfl, this]; exact Nat.le_refl _
          have hInitBatch : BatchInv ⟨setAt (setAt locs 34 (g 10)) 50 0, g, m, []⟩ := by
            refine ⟨A, [], a0 :: tl0, hFA.1, hIA, hFA.2.1, hFA.2.2.1, hFA.2.2.2.1, hFA.2.2.2.2.2.1, hFA.2.2.2.2.2.2.1,
              hFA.2.2.2.2.2.2.2.1, hFA.2.2.2.2.2.2.2.2.1, hFA.2.2.2.2.2.2.2.2.2.1, hFA.2.2.2.2.2.2.2.2.2.2,
              rfl, by simp [setAt, hl2A], by simp [setAt], by simp [setAt, spB0], hSpB0Ge, Nat.le_refl _,
              by simp [setAt, h8VA], by simp [setAt, h10VA],
              fun h4z => by simp [setAt]; exact hfpA (by simpa [setAt] using h4z),
              by simp [setAt]; exact hSpaA, by simp [setAt], by simp, fun _ => ⟨rfl, by simp [setAt, htag5], rfl⟩,
              by simp [setAt], by simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; rw [instantiateRevClosed_nil]; exact hAppEqA⟩
          have hAfterBatch : ∀ {QB : CtrlPred}
              (hBr2 : ∀ st' (A' : ArenaValid st'.mem st'.globals env lctx),
                WhnfMainState Inv A0 A' e0 st'.locals → st'.stack = [] → QB (.br 2) st')
              (sE : ByteState), BatchInv sE →
              PWPn envM n [.localGet 50, .i32Eqz,
                .ifElse .empty [.globalGet 9, .i32Const 4, .i32Sub, .globalSet 9, .globalGet 9, .i32Load 2 0, .localSet 15,
                  .localGet 10, .call FuncId.r2_expr_c, .localGet 15, .call FuncId.expr_instantiate1, .localSet 10]
                  [.localGet 10, .localGet 34, .localGet 50, .i32Const 0, .call FuncId.r2_inst_rev_closed, .localSet 10,
                   .localGet 34, .globalSet 10],
                .i32Const 1, .localSet 13, .i32Const 0x18, .call FuncId.stat_inc, .br 2] sE QB := by
            intro QB hBr2 sE hBE
            obtain ⟨AB, pushed, remArgs, hM0B, hIB, hszB, hg5B, hg6B, hg40B, hg41B, hm1B, hm2B, hm3B, hauxB,
              hstkB, hl2B, _, hl34B, hspB0Le, hspBLe, h8VB, h10VB, hfpB, hSpaB, h50Len, hpClosed, h50Zero, _, hEqB⟩ := hBE
            rcases sE with ⟨lE, gE, mE, stkE⟩
            dsimp only at hszB hg5B hg6B hg40B hg41B hm1B hm2B hm3B hstkB hl2B hl34B hspBLe h8VB h10VB hfpB hSpaB h50Len h50Zero hEqB; subst hstkB
            have hFinish : ∀ {mR gR} (AR : ArenaValid mR gR env lctx) (lR : Nat → UInt32),
                WhnfMainState Inv A0 AR e0 lR →
                PWPn envM n [.i32Const 1, .localSet 13, .i32Const 0x18, .call FuncId.stat_inc, .br 2] ⟨lR, gR, mR, []⟩ QB := fun AR lR hMR => by
              obtain ⟨hFR, hIR, hl2R, h8VR, h10VR, hfpR, argsR, hSpaR, hAppEqR⟩ := hMR
              apply pwpn_i32Const; apply pwpn_localSet; apply pwpn_i32Const
              refine hStat18 AR hIR (by simp [setAt]; exact hSpaR) fun m' A' hF' hI' hEV' hDE' hSpa' => ?_
              apply Wasm.Hoare.pwpn_br
              exact hBr2 _ A' ⟨KnotFrame.trans hFR hF', hI', by simp [setAt, hl2R], by simp [setAt, hEV', h8VR],
                by simp [setAt, hEV', h10VR], fun h4z => by simp [setAt, hDE']; exact hfpR (by simpa [setAt] using h4z),
                argsR, hSpa', by simp [setAt, hDE']; exact hAppEqR⟩ rfl
            apply pwpn_localGet; apply pwpn_i32Eqz; apply pwpn_ifElse
            · intro h50z
              have h50eq : lE 50 = 0 := beq_iff_eq.mp (by cases hb : (lE 50 == 0) <;> simp [hb, boolToU32] at h50z ⊢)
              obtain ⟨hremEq, ht5E, hg10Sp⟩ := h50Zero h50eq; subst hremEq
              have hpNil : pushed = [] := List.eq_nil_of_length_eq_zero (by rw [← h50Len, h50eq]; rfl)
              subst hpNil; rw [instantiateRevClosed_nil] at hEqB
              have hF0B : KnotFrame A0 AB := ⟨hM0B, hszB, hg5B, hg6B, hg10Sp.trans hFA.2.2.2.2.1, hg40B, hg41B, hm1B, hm2B, hm3B, hauxB⟩
              exact hSingleBeta AB lE a0 tl0 hF0B hIB hl2B h8VB h10VB hfpB hSpaB hEqB ht5E (isTail := []) (fun AR lR hMR => pwpn_nil (hFinish AR lR hMR))
            · intro _
              apply pwpn_localGet; apply pwpn_localGet; apply pwpn_localGet; apply pwpn_i32Const
              refine hInstRevClosed n AB hIB (lE 10) (lE 34) (lE 50) (lE 9) pushed remArgs h10VB hSpaB h50Len hpClosed fun mI gI AI rI hFI hII hg10I hSpaI ⟨hrIV, hrID⟩ => ?_
              apply pwpn_localSet; apply pwpn_localGet; apply Wasm.Hoare.pwpn_globalSet
              obtain ⟨AR, hMR_m, hIR, hEVR, hDER, hszR, hg5R, hg6R, hg40R, hg41R, hm1R, hm2R, hauxR⟩ :=
                hWsBMod (g' := setAt gI 10 (lE 34)) AI hII rfl (fun _ _ => rfl)
                  (fun i _ h10 => by dsimp only [setAt]; rw [beq_false_of_ne h10]; rfl) (fun _ _ _ => rfl)
              have hF0R : KnotFrame A0 AR :=
                ⟨Proofs.InferAppBinder.ArenaMono.trans (Proofs.InferAppBinder.ArenaMono.trans hM0B hFI.1) hMR_m, hszR.trans (hFI.2.1.trans hszB),
                 hg5R.trans (hFI.2.2.1.trans hg5B), hg6R.trans (hFI.2.2.2.1.trans hg6B),
                 by simp [setAt, hl34B, spB0, hFA.2.2.2.2.1],
                 hg40R.trans (hFI.2.2.2.2.2.1.trans hg40B), hg41R.trans (hFI.2.2.2.2.2.2.1.trans hg41B),
                 memAgreeOn_trans (memAgreeOn_trans hm1B hFI.2.2.2.2.2.2.2.1) hm1R,
                 memAgreeOn_trans (memAgreeOn_trans hm2B hFI.2.2.2.2.2.2.2.2.1) hm2R,
                 memAgreeOn_trans hm3B (fun a ha1 ha2 => hFI.2.2.2.2.2.2.2.2.2.1 a ha1 (Nat.lt_of_lt_of_le ha2 (Nat.le_trans hspB0Le hspBLe))),
                 fun h => hauxR (hFI.2.2.2.2.2.2.2.2.2.2 (hauxB h))⟩
              have ⟨h8VI, h8DI⟩ := hFI.1.1 (lE 8) h8VB
              have hSpaR : SpaArgsLayout AR (lE 9) (setAt gI 10 (lE 34) 9) remArgs := by
                simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
                obtain ⟨h1, h2, h3, h4⟩ := hSpaI
                exact ⟨h1, h2, h3, fun k v hk => by rw [hEVR, hDER]; exact h4 k v hk⟩
              apply pwpn_nil
              exact hFinish AR _ ⟨hF0R, hIR, by simp [setAt, hl2B], by simp [setAt, hEVR, h8VI],
                by simp [setAt, hEVR, hrIV], fun h4z => by simp [setAt, hDER, h8DI]; exact hfpB (by simpa [setAt] using h4z),
                remArgs, by simp [setAt]; exact hSpaR, by simp only [setAt, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hDER, h8DI, hrID]; exact hEqB⟩
          refine pwpn_loop BatchInv hInitBatch fun sB hIB => ?_
          obtain ⟨AB, pushed, remArgs, hM0B, hIB', hszB, hg5B, hg6B, hg40B, hg41B, hm1B, hm2B, hm3B, hauxB,
            hstkB, hl2B, hl12B, hl34B, hspB0Le, hspBLe, h8VB, h10VB, hfpB, hSpaB, h50Len, hpClosed, h50Zero, hSumLen, hEqB⟩ := hIB
          rcases sB with ⟨lB, gB, mB, stkB⟩
          dsimp only at hszB hg5B hg6B hg40B hg41B hm1B hm2B hm3B hstkB hl2B hl12B hl34B hspBLe h8VB h10VB hfpB hSpaB h50Len h50Zero hSumLen hEqB; subst hstkB
          have hExit : BatchInv ⟨lB, gB, mB, []⟩ := ⟨AB, pushed, remArgs, hM0B, hIB', hszB, hg5B, hg6B, hg40B, hg41B, hm1B, hm2B, hm3B, hauxB,
            rfl, hl2B, hl12B, hl34B, hspB0Le, hspBLe, h8VB, h10VB, hfpB, hSpaB, h50Len, hpClosed, h50Zero, hSumLen, hEqB⟩
          apply pwpn_localGet; apply pwpn_localGet; apply pwpn_i32GeU; apply pwpn_brIf
          · intro _; exact hAfterBatch (fun st' A' hM hS => (hCont st' A' hM hS).2.1) _ hExit
          · intro hlt12
            apply pwpn_localGet; refine pwpn_call_exprField_we AB h10VB (off := 0) (by decide) B.h123 dec_123_we rfl rfl ?_
            rw [UInt32.add_zero, AB.expr_tag_eq _ h10VB]; apply pwpn_i32Const; apply pwpn_i32Ne; apply pwpn_brIf
            · intro _; exact hAfterBatch (fun st' A' hM hS => (hCont st' A' hM hS).2.1) _ hExit
            · intro ht5F
              have ht5B : (AB.denoteExpr (lB 10)).tag = 5 := Classical.byContradiction fun hne => by
                have hb : ((AB.denoteExpr (lB 10)).tag != 5) = true := bne_iff_ne.mpr hne; simp [hb, boolToU32] at ht5F
              apply Wasm.Hoare.pwpn_globalGet; apply pwpn_i32Const; apply pwpn_i32GeU; apply pwpn_brIf
              · intro _; exact hAfterBatch (fun st' A' hM hS => (hCont st' A' hM hS).2.1) _ hExit
              · intro hspBLtF
                have hspBHi : (gB 10).toNat < 0x3BFFFFF0 := by
                  have hnot : ¬ ((0x3BFFFFF0 : UInt32) ≤ gB 10) := fun h => by simp [decide_eq_true h, boolToU32] at hspBLtF
                  rw [UInt32.le_iff_toNat_le, show (0x3BFFFFF0 : UInt32).toNat = 0x3BFFFFF0 by decide] at hnot; omega
                have h50Lt : (lB 50).toNat < (a0 :: tl0).length := by
                  have hnot : ¬ (lB 50 ≥ lB 12) := fun h => by simp [decide_eq_true h, boolToU32] at hlt12
                  rw [hl12B] at hnot; have hnot2 : ¬ ((locs 12).toNat ≤ (lB 50).toNat) := fun h => hnot (UInt32.le_iff_toNat_le.mpr h)
                  omega
                cases hRem : remArgs with
                | nil => simp [hRem] at hSumLen h50Lt; omega
                | cons aR tlR =>
                  subst hRem
                  obtain ⟨hSub4, haV, haD, hSpaPop⟩ := spa_pop1 hSpaB
                  obtain ⟨hbdV, nm, dom, bi, hLamD⟩ := denote_tag5_lam AB h10VB ht5B
                  apply Wasm.Hoare.pwpn_globalGet; apply pwpn_i32Const; apply pwpn_i32Sub; apply pwpn_i32Load; intro eaA heaA _; apply pwpn_localSet
                  have heaAEq : eaA = gB 9 - 4 := (effAddr_eq_we heaA).trans (UInt32.add_zero _); subst heaAEq
                  apply pwpn_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
                  refine pwpn_call_exprField_we AB haV (off := 24) (by decide) h128 dec_128_we rfl rfl ?_
                  apply pwpn_i32Const; apply pwpn_i32Ne; apply pwpn_brIf
                  · intro _; exact hAfterBatch (fun st' A' hM hS => (hCont st' A' hM hS).2.1) _
                      ⟨AB, pushed, aR :: tlR, hM0B, hIB', hszB, hg5B, hg6B, hg40B, hg41B, hm1B, hm2B, hm3B, hauxB,
                       rfl, by simp [setAt, hl2B], by simp [setAt, hl12B], by simp [setAt, hl34B], hspB0Le, hspBLe, by simp [setAt, h8VB], by simp [setAt, h10VB],
                       fun h4z => by simp [setAt]; exact hfpB (by simpa [setAt] using h4z),
                       by simp [setAt]; exact hSpaB, by simp [setAt, h50Len], hpClosed,
                       fun h0 => by simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h0 ⊢; exact h50Zero h0,
                       by simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; exact hSumLen,
                       by simp [setAt]; exact hEqB⟩
                  · intro hlbrF
                    have hlbr0 : mB.read32 (exprAddr (mB.read32 (gB 9 - 4)) + 24) = 0 := Classical.byContradiction fun hne => by
                      have hb : (mB.read32 (exprAddr (mB.read32 (gB 9 - 4)) + 24) != 0) = true := bne_iff_ne.mpr hne; simp [hb, boolToU32] at hlbrF
                    have haClosed : aR.looseBVarRange = 0 := by
                      have := AB.expr_lbr_sound _ haV; rw [haD, hlbr0] at this; exact this.symm
                    apply Wasm.Hoare.pwpn_globalGet; apply pwpn_i32Const; apply Wasm.Hoare.pwpn_i32Sub; apply Wasm.Hoare.pwpn_globalSet
                    apply Wasm.Hoare.pwpn_globalGet; apply pwpn_localGet; apply pwpn_i32Store; intro eaB heaB _ mB1 hmB1
                    have heaBEq : eaB = gB 10 := (effAddr_eq_we heaB).trans (by simp [setAt, UInt32.add_zero]); subst heaBEq
                    apply Wasm.Hoare.pwpn_globalGet; apply pwpn_i32Const; apply pwpn_i32Add; apply Wasm.Hoare.pwpn_globalSet
                    have hSpBLoB : 0x3B000000 ≤ (gB 10).toNat := hSpBLo AB hIB'
                    have hSpAHiB : (gB 9).toNat ≤ 0x3B000000 := hSpAHi AB hIB'
                    have hdisjB : ∀ x : UInt32, ¬ WhnfScratchRegion x.toNat → mB1.read8 x = mB.read8 x := fun x hx =>
                      ByteMem.read8_store32_disjoint hmB1 (by omega) (by unfold WhnfScratchRegion at hx; omega)
                    have hwsBAgree : ∀ x : UInt32, 0x3B000000 ≤ x.toNat → x.toNat < (gB 10).toNat → mB1.read8 x = mB.read8 x := fun x _ hx =>
                      ByteMem.read8_store32_disjoint hmB1 (by omega) (Or.inl hx)
                    obtain ⟨AB1, hM1, hIB1, hEV1, hDE1, hsz1, hg5_1, hg6_1, hg40_1, hg41_1, hm1_1, hm2_1, haux1⟩ :=
                      hWsBMod (g' := setAt (setAt gB 9 (gB 9 - 4)) 10 (gB 10 + 4)) AB hIB' (ByteMem.store32_sizeBytes hmB1)
                        hdisjB (fun i h9 h10 => by simp [setAt, beq_false_of_ne h9, beq_false_of_ne h10]) hwsBAgree
                    apply pwpn_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
                    refine pwpn_call_exprField_we AB1 (by rw [hEV1]; exact h10VB) (off := 12) (by decide) B.h126 dec_126_we rfl rfl ?_
                    apply pwpn_localSet; apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Add; apply pwpn_localSet; apply Wasm.Hoare.pwpn_br
                    have hmB1Read12 : mB1.read32 (exprAddr (lB 10) + 12) = mB.read32 (exprAddr (lB 10) + 12) := by
                      have hlt := AB.expr_valid_lt _ h10VB; have hea := exprAddr_toNat _ hlt
                      have h12a : (exprAddr (lB 10) + 12).toNat = 0x06800000 + (lB 10).toNat * 32 + 12 := by
                        rw [UInt32.toNat_add, hea, show (12 : UInt32).toNat = 12 from rfl]; unfold exprMaxEntries at hlt; omega
                      exact ByteMem.read32_store32_disjoint hmB1 (by omega) (by rw [h12a]; unfold exprMaxEntries at hlt; omega) (Or.inr (by rw [h12a]; unfold exprMaxEntries at hlt; omega))
                    have hSpaNext : SpaArgsLayout AB1 (lB 9) (setAt (setAt gB 9 (gB 9 - 4)) 10 (gB 10 + 4) 9) tlR :=
                      hSpaPop AB1 hEV1 hDE1 (fun x _ hx => ByteMem.read8_store32_disjoint hmB1 (by omega) (Or.inl (by omega))) (by simp [setAt])
                    have h50Add : (lB 50 + 1).toNat = (lB 50).toNat + 1 := by
                      rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl]; have := hSpaA.2.2.1; omega
                    have hspBAdd : (gB 10 + 4).toNat = (gB 10).toNat + 4 := by
                      rw [UInt32.toNat_add, show (4 : UInt32).toNat = 4 from rfl]; omega
                    refine ⟨AB1, pushed ++ [aR], tlR, Proofs.InferAppBinder.ArenaMono.trans hM0B hM1, hIB1, hsz1.trans hszB,
                      hg5_1.trans hg5B, hg6_1.trans hg6B, hg40_1.trans hg40B, hg41_1.trans hg41B,
                      memAgreeOn_trans hm1B hm1_1, memAgreeOn_trans hm2B hm2_1,
                      memAgreeOn_trans hm3B (fun a ha1 ha2 => (hwsBAgree a ha1 (Nat.lt_of_lt_of_le ha2 (Nat.le_trans hspB0Le hspBLe))).symm),
                      fun h => haux1 (hauxB h), rfl, by simp [setAt, hl2B], by simp [setAt, hl12B], by simp [setAt, hl34B], hspB0Le,
                      by simp [setAt, hspBAdd]; omega, by simp [setAt, hEV1, h8VB], by simp [setAt, hmB1Read12, hEV1, hbdV],
                      fun h4z => by simp [setAt, hDE1]; exact hfpB (by simpa [setAt] using h4z),
                      by simp [setAt]; exact hSpaNext, by simp [setAt, h50Add, h50Len],
                      fun x hx => by rcases List.mem_append.mp hx with hp | ha; exact hpClosed x hp; simp at ha; subst ha; exact haClosed,
                      fun h0 => by
                        simp only [setAt, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at h0
                        have h0n : (lB 50 + 1).toNat = 0 := by rw [h0]; rfl
                        omega,
                      by simp [setAt, h50Add]; simp at hSumLen; omega, ?_⟩
                    simp only [setAt, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hmB1Read12, hDE1]
                    have hStepB : Spec.IsDefEq env lctx
                        (.app (VExpr.instantiateRevClosed pushed 0 (AB.denoteExpr (lB 10))) aR)
                        (VExpr.instantiateRevClosed (pushed ++ [aR]) 0 (AB.denoteExpr (mB.read32 (exprAddr (lB 10) + 12)))) := by
                      rw [hLamD]; exact isDefEq_batch_beta_step hpClosed haClosed
                    exact Spec.IsDefEq.trans hEqB (isDefEq_mkAppList_congr hStepB)
    · intro _; apply pwpn_nil; apply Wasm.Hoare.pwpn_br
      exact (hCont ⟨locs, g, m, []⟩ A ⟨hFA, hIA, hl2A, h8VA, h10VA, hfpA, argsA, hSpaA, hAppEqA⟩ rfl).2.2
  · intro _; apply pwpn_nil; apply pwpn_nil
    exact (hCont ⟨locs, g, m, []⟩ A ⟨hFA, hIA, hl2A, h8VA, h10VA, hfpA, argsA, hSpaA, hAppEqA⟩ rfl).1 hl11

end Proofs.VerifyProfile
