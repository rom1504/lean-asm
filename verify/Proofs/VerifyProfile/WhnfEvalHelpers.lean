import Proofs.VerifyProfile.WhnfEvalOps

/-!
  `Proofs.VerifyProfile.WhnfEvalHelpers` — Wave 27 Track B1:
  Real-bytecode `PWPn` leaf call helpers (`$stat_inc`, `$cache_epoch_valid`, `$lctx_get_val`,
  `$r2_expr_{tag,a,b,c,d}`) and arithmetic/DefEq helpers for `WhnfEvalPwpn`.
-/

namespace Proofs.VerifyProfile

open Wasm Wasm.Hoare Kernel Spec Generated.All Generated.Vertical Generated.Decoded
open Proofs.VerticalCore Proofs.VerticalLeaf Proofs.DeclAlloc Proofs.VerticalF2 Proofs.VerticalF3
open Proofs.CoreDttSound
open Proofs.WhnfDefEqSound (WhnfScratchRegion cache_epoch_valid_triple lctxGetValInstrs)

def cacheEpochValidInstrsWe : List Instr :=
  [.localGet 0, .globalGet 11, .i32Const 1, .i32Shl, .i32Eq,
   .localGet 0, .globalGet 12, .i32Const 1, .i32Shl, .i32Const 1, .i32Or, .i32Eq, .i32Or]

theorem dec_7_we   : Decode.decodeBody spec_7.rawBytes   = some ⟨0, [.localGet 0, .localGet 0, .i32Load 2 0, .i32Const 1, .i32Add, .i32Store 2 0]⟩ := rfl
theorem dec_13_we  : Decode.decodeBody spec_13.rawBytes  = some ⟨0, cacheEpochValidInstrsWe⟩ := rfl
theorem dec_19_we  : Decode.decodeBody spec_19.rawBytes  = some ⟨0, lctxGetValInstrs⟩ := rfl
theorem dec_123_we : Decode.decodeBody spec_123.rawBytes = some ⟨0, [.i32Const 0x06800000, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]⟩ := rfl
theorem dec_124_we : Decode.decodeBody spec_124.rawBytes = some ⟨0, [.i32Const 0x06800004, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]⟩ := rfl
theorem dec_125_we : Decode.decodeBody spec_125.rawBytes = some ⟨0, [.i32Const 0x06800008, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]⟩ := rfl
theorem dec_126_we : Decode.decodeBody spec_126.rawBytes = some ⟨0, [.i32Const 0x0680000C, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]⟩ := rfl
theorem dec_127_we : Decode.decodeBody spec_127.rawBytes = some ⟨0, [.i32Const 0x06800010, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]⟩ := rfl

theorem pwpn_call_exprField_we {envM env lctx m g n fidx spec off e locs rest is Q}
    (A : ArenaValid m g env lctx) (heV : A.exprValid e) (hoff : off.toNat ≤ 28)
    (henv : envM fidx = some spec)
    (hdec : Decode.decodeBody spec.rawBytes = some ⟨0, [.i32Const ((0x06800000 : UInt32) + off), .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]⟩)
    (hp : spec.numParams = 1) (hr : spec.numResults = 1)
    (hk : PWPn envM n is ⟨locs, g, m, m.read32 (exprAddr e + off) :: rest⟩ Q) :
    PWPn envM n (.call fidx :: is) ⟨locs, g, m, e :: rest⟩ Q := by
  have hP : PWPn envM n [.i32Const ((0x06800000 : UInt32) + off), .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]
      ⟨initLocals [e], g, m, []⟩ (fun _ s => s.globals = g ∧ s.mem = m ∧ s.stack = [m.read32 (exprAddr e + off)]) :=
    fun f _ => Proofs.InferAppBinder.exprField_pwp A heV off hoff ⟨rfl, rfl, rfl⟩ f
  refine pwpn_call_step_le henv (fun bd h => Option.some.inj (h.symm.trans hdec)) (by rw [hp]; rfl) hP ?_
  intro _ st' _ ⟨hg, hm, hstk⟩ rv hrv
  rw [hstk, hr] at hrv; simp only [takeResults, Option.some.injEq] at hrv; subst hrv hg hm; exact hk

theorem pwpn_call_cache_epoch_valid_we {envM m g n ep locs rest is Q}
    (h13 : envM FuncId.cache_epoch_valid = some spec_13)
    (hk : PWPn envM n is ⟨locs, g, m, boolToU32 (cacheEpochValid g ep) :: rest⟩ Q) :
    PWPn envM n (.call FuncId.cache_epoch_valid :: is) ⟨locs, g, m, ep :: rest⟩ Q := by
  have hP : PWP envM cacheEpochValidInstrsWe ⟨initLocals [ep], g, m, []⟩
      (fun _ s => s.globals = g ∧ s.mem = m ∧ s.stack = [boolToU32 (cacheEpochValid g ep)]) := by
    unfold cacheEpochValidInstrsWe
    apply pwp_localGet; apply pwp_globalGet; apply pwp_i32Const; apply pwp_i32Shl; apply pwp_i32Eq
    apply pwp_localGet; apply pwp_globalGet; apply pwp_i32Const; apply pwp_i32Shl; apply pwp_i32Const; apply pwp_i32Or; apply pwp_i32Eq
    apply pwp_i32Or; apply pwp_nil
    refine ⟨rfl, rfl, ?_⟩
    simp only [initLocals, List.getD, List.getElem?_cons_zero, Option.getD_some, cacheEpochValid,
      show ((1 : UInt32) &&& 31) = 1 from rfl]
    cases (ep == g 11 <<< 1) <;> cases (ep == (g 12 <<< 1 ||| 1)) <;> rfl
  refine pwpn_call_step_le h13 (fun bd h => Option.some.inj (h.symm.trans dec_13_we)) rfl (fun f _ => hP f) ?_
  intro _ st' _ ⟨hg, hm, hstk⟩ rv hrv
  rw [hstk] at hrv; simp only [spec_13, takeResults, Option.some.injEq] at hrv; subst hrv hg hm; exact hk

theorem pwpn_call_lctx_get_val_we {envM m g n id locs rest is Q}
    (h19 : envM FuncId.lctx_get_val = some spec_19)
    (hk : PWPn envM n is ⟨locs, g, m, m.read32 (lctxAddr id + 4) :: rest⟩ Q) :
    PWPn envM n (.call FuncId.lctx_get_val :: is) ⟨locs, g, m, id :: rest⟩ Q := by
  have hP : PWP envM lctxGetValInstrs ⟨initLocals [id], g, m, []⟩
      (fun _ s => s.globals = g ∧ s.mem = m ∧ s.stack = [m.read32 (lctxAddr id + 4)]) := by
    unfold lctxGetValInstrs
    apply pwp_i32Const; apply pwp_localGet; apply pwp_i32Const; apply pwp_i32Shl; apply pwp_i32Add; apply pwp_i32Load
    intro ea hea _; apply pwp_nil
    have heaEq : ea = lctxAddr id + 4 := by
      unfold effectiveAddr at hea; split at hea <;> cases hea
      rw [UInt32.zero_add]; unfold lctxAddr
      have h2 : (0x39000004 : UInt32) = (0x39000000 : UInt32) + 4 := rfl
      simp only [initLocals, List.getD, List.getElem?_cons_zero, Option.getD_some]
      rw [h2, UInt32.add_assoc, UInt32.add_comm 4, ← UInt32.add_assoc]; rfl
    subst heaEq; exact ⟨rfl, rfl, rfl⟩
  refine pwpn_call_step_le h19 (fun bd h => Option.some.inj (h.symm.trans dec_19_we)) rfl (fun f _ => hP f) ?_
  intro _ st' _ ⟨hg, hm, hstk⟩ rv hrv
  rw [hstk] at hrv; simp only [spec_19, takeResults, Option.some.injEq] at hrv; subst hrv hg hm; exact hk

theorem pwpn_call_stat_inc_we {envM env Inv n m g lctx}
    (h7 : envM FuncId.stat_inc = some spec_7)
    (aux : WhnfEvalAuxOps envM env Inv) (A : ArenaValid m g env lctx) (hI : Inv A)
    {addr : UInt32} (hlo : 0x18 ≤ addr.toNat) (hhi : addr.toNat + 4 ≤ 0x2C) {locs rest is Q}
    (hk : ∀ m' (A' : ArenaValid m' g env lctx), KnotFrame A A' → Inv A' →
      A'.exprValid = A.exprValid → A'.denoteExpr = A.denoteExpr →
      (∀ x : UInt32, 0x2C ≤ x.toNat → m'.read8 x = m.read8 x) →
      PWPn envM n is ⟨locs, g, m', rest⟩ Q) :
    PWPn envM n (.call FuncId.stat_inc :: is) ⟨locs, g, m, addr :: rest⟩ Q := by
  have hP : PWP envM [.localGet 0, .localGet 0, .i32Load 2 0, .i32Const 1, .i32Add, .i32Store 2 0]
      ⟨initLocals [addr], g, m, []⟩
      (fun c st' => (c = .normal ∨ c = .ret) → st'.stack = [] ∧ st'.globals = g ∧
        st'.mem.sizeBytes = m.sizeBytes ∧
        (∀ a : UInt32, (a.toNat < addr.toNat ∨ addr.toNat + 4 ≤ a.toNat) → st'.mem.read8 a = m.read8 a)) := by
    apply pwp_localGet; apply pwp_localGet; apply pwp_i32Load; intro _ _ _
    apply pwp_i32Const; apply pwp_i32Add; apply pwp_i32Store; intro ea hea _ m' hm'
    have heaEq : ea = addr := by simp [effectiveAddr, initLocals] at hea; exact hea.2.symm
    subst heaEq; apply pwp_nil
    exact fun _ => ⟨rfl, rfl, ByteMem.store32_sizeBytes hm', fun a ha => ByteMem.read8_store32_disjoint hm' (by omega) ha⟩
  refine pwpn_call_step_le h7 (fun bd h => Option.some.inj (h.symm.trans dec_7_we)) rfl (fun f _ => hP f) ?_
  intro cb st' hcb hPost rv hrv
  obtain ⟨_, hg, hsz, hdisj⟩ := hPost hcb
  simp only [spec_7, takeResults, Option.some.injEq] at hrv; subst hrv; cases hg
  obtain ⟨A', hKF, hI', hEV, hDE⟩ := aux.hScratchMod A hI hsz
    (fun x hx => hdisj x (by unfold WhnfScratchRegion at hx; omega)) (fun _ _ _ _ _ => rfl) rfl
    (fun x hx1 _ => hdisj x (Or.inr (by omega)))
  exact hk st'.mem A' hKF hI' hEV hDE (fun x hx => hdisj x (Or.inr (by omega)))

theorem isDefEq_mkAppList_congr {env lctx} {f1 f2 : VExpr} {args : List VExpr}
    (hf : Spec.IsDefEq env lctx f1 f2) :
    Spec.IsDefEq env lctx (VExpr.mkAppList f1 args) (VExpr.mkAppList f2 args) := by
  induction args generalizing f1 f2 with
  | nil => exact hf
  | cons a tl ih => exact ih (Spec.IsDefEq.app hf (Spec.IsDefEq.refl a))

theorem whnfPost_single {env Inv m g lctx} {A : ArenaValid m g env lctx} {e w : UInt32}
    {m' : ByteMem} {g' : Nat → UInt32} {locs : Nat → UInt32} {c : Control}
    (A' : ArenaValid m' g' env lctx) (hF : KnotFrame A A') (hI : Inv A')
    (hwV : A'.exprValid w) (hDeq : Spec.IsDefEq env lctx (A.denoteExpr e) (A'.denoteExpr w)) :
    WhnfPost Inv A e c ⟨locs, g', m', [w]⟩ := by
  intro _ w' htk; simp only [takeResults, Option.some.injEq, List.cons.injEq, and_true] at htk; subst htk
  exact ⟨A', hF, hI, hwV, hDeq⟩

theorem setIdx_lt_8192 (x : UInt32) : (x &&& 0x1fff).toNat < 8192 := by
  have : (x &&& 0x1fff).toNat ≤ (0x1fff : UInt32).toNat := by
    simpa [UInt32.toNat_and] using Nat.and_le_right (n := x.toNat) (m := (0x1fff : UInt32).toNat)
  have h1 : (0x1fff : UInt32).toNat = 8191 := rfl; omega

theorem effAddr_eq_we {b off ea : UInt32} (h : effectiveAddr b off = some ea) : ea = b + off := by
  unfold effectiveAddr at h; split at h <;> cases h; exact UInt32.add_comm _ _

theorem eq_of_bool_we {a b : UInt32} (h : (boolToU32 (a == b) != 0) = true) : a = b :=
  beq_iff_eq.mp (by cases hb : (a == b) <;> simp [hb, boolToU32] at h ⊢)

theorem and2_true_we {b1 b2 : Bool}
    (h : ((boolToU32 b1 &&& boolToU32 b2) != 0) = true) : b1 = true ∧ b2 = true := by
  cases b1 <;> cases b2 <;> simp [boolToU32] at h ⊢

/-- Modular `PWPn` soundness of `whnfEpilogueInstrs` (`$r2_rebuild_app` + `g 33` restore + `$r2_whnf_cache_store`). -/
theorem whnfEpilogue_pwpn {envM : ModuleEnv} {env : VEnv} {Inv : KnotInv env} {n : Nat}
    (aux : WhnfEvalAuxOps envM env Inv) {m0 g0 lctx} (A0 : ArenaValid m0 g0 env lctx) (e0 : UInt32)
    {AfterFR : CtrlPred}
    (hExitFR : ∀ {mR gR} (AR : ArenaValid mR gR env lctx), KnotFrame A0 AR → Inv AR → ∀ (lR : Nat → UInt32),
      lR 2 = e0 →
      (lR 4 = 0 → AR.exprValid (lR 14) ∧ Spec.IsDefEq env lctx (A0.denoteExpr e0) (AR.denoteExpr (lR 14))) →
      AfterFR .normal ⟨lR, gR, mR, []⟩)
    {mE gE} (AE : ArenaValid mE gE env lctx) (lE : Nat → UInt32)
    (hME : WhnfMainState Inv A0 AE e0 lE) :
    PWPn envM n Proofs.WhnfDefEqSound.whnfEpilogueInstrs ⟨lE, gE, mE, []⟩ AfterFR := by
  obtain ⟨hFE, hIE, hl2E, h8VE, h10VE, hfpE, argsE, hSpaE, hAppEqE⟩ := hME
  have hAfterRebuild : ∀ {m1 g1} (A1 : ArenaValid m1 g1 env lctx), KnotFrame A0 A1 → Inv A1 → ∀ (l1 : Nat → UInt32),
      l1 2 = e0 → A1.exprValid (l1 8) → A1.exprValid (l1 14) →
      Spec.IsDefEq env lctx (A1.denoteExpr (l1 8)) (A1.denoteExpr (l1 14)) →
      (l1 4 = 0 → Spec.IsDefEq env lctx (A0.denoteExpr e0) (A1.denoteExpr (l1 8))) →
      PWPn envM n (Proofs.WhnfDefEqSound.whnfEpilogueInstrs.drop 3) ⟨l1, g1, m1, []⟩ AfterFR := by
    intro m1 g1 A1 hF1 hI1 l1 hl2_1 h8V1 h14V1 h814Eq hfp1
    dsimp only [Proofs.WhnfDefEqSound.whnfEpilogueInstrs, List.drop]
    apply pwpn_localGet; apply pwpn_ifElse
    · intro _
      apply pwpn_globalGet; apply pwpn_localSet; apply pwpn_localGet; apply pwpn_localGet; apply pwpn_i32Or; apply pwpn_globalSet
      obtain ⟨A2, hF2, hI2, hEV2, hDE2⟩ := aux.hScratchMod (g' := setAt g1 33 (l1 20 ||| g1 33)) A1 hI1 rfl (fun _ _ => rfl)
        (fun i _ _ h33 _ => by dsimp only [setAt]; rw [beq_false_of_ne h33]; rfl) rfl (fun _ _ _ => rfl)
      have hF02 := KnotFrame.trans hF1 hF2
      have h8V2 : A2.exprValid (l1 8) := by rw [hEV2]; exact h8V1
      have h14V2 : A2.exprValid (l1 14) := by rw [hEV2]; exact h14V1
      apply pwpn_localGet; apply pwpn_i32Eqz; apply pwpn_localGet; apply pwpn_i32Eqz; apply pwpn_localGet
      simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨spC, bdC, hEC, hDC, hPC, hRC, hPwpC⟩ := aux.r2CtxFor_pwp A2 hI2 (l1 8) h8V2
      refine pwpn_call_step_le hEC (fun b h => Option.some.inj (h.symm.trans hDC)) (by rw [hPC]; rfl) (fun f _ => hPwpC f) ?_
      intro cbC stC hcbC hPostC rvC hrvC
      cases hstkC : stC.stack with | nil => rw [hstkC, hRC] at hrvC; cases hrvC | cons rC _ =>
        rw [hstkC, hRC] at hrvC; simp only [takeResults, Option.some.injEq] at hrvC; subst hrvC
        obtain ⟨hmC, hgC, _⟩ := hPostC hcbC rC (by simp [hstkC, takeResults]); rw [hmC, hgC]
        apply pwpn_localGet; apply pwpn_i32Eq; apply pwpn_i32Or; apply pwpn_i32And; apply pwpn_ifElse
        · intro _; apply pwpn_localGet; apply pwpn_localGet; apply pwpn_localGet
          simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨spS, bdS, hES, hDS, hPS, hRS, hPwpS⟩ :=
            aux.cacheStore_pwp A2 hI2 (l1 8) (l1 14) (l1 22) h8V2 h14V2 (by rw [hDE2]; exact h814Eq)
          refine pwpn_call_step_le hES (fun b h => Option.some.inj (h.symm.trans hDS)) (by rw [hPS]; rfl) (fun f _ => hPwpS f) ?_
          intro cbS stS hcbS hPostS rvS hrvS
          obtain ⟨hstkS, A3, hF3, hI3⟩ := hPostS hcbS
          rw [hstkS, hRS] at hrvS; simp only [takeResults, Option.some.injEq] at hrvS; subst hrvS
          apply pwpn_nil; apply pwpn_nil; apply pwpn_nil
          have ⟨h14V3, h14D3⟩ := hF3.1.1 (l1 14) h14V2
          exact hExitFR A3 (KnotFrame.trans hF02 hF3) hI3 _ (by simp [setAt, hl2_1])
            (fun h4z => ⟨by simp [setAt, h14V3], by simp [setAt, h14D3, hDE2]; exact Spec.IsDefEq.trans (hfp1 (by simpa [setAt] using h4z)) h814Eq⟩)
        · intro _; apply pwpn_nil; apply pwpn_nil; apply pwpn_nil
          exact hExitFR A2 hF02 hI2 _ (by simp [setAt, hl2_1])
            (fun h4z => ⟨by simp [setAt, h14V2], by simp [setAt, hDE2]; exact Spec.IsDefEq.trans (hfp1 (by simpa [setAt] using h4z)) h814Eq⟩)
    · intro _; apply pwpn_nil; apply pwpn_nil
      exact hExitFR A1 hF1 hI1 l1 hl2_1 (fun h4z => ⟨h14V1, Spec.IsDefEq.trans (hfp1 h4z) h814Eq⟩)
  unfold Proofs.WhnfDefEqSound.whnfEpilogueInstrs
  apply pwpn_localGet; apply pwpn_i32Eqz; apply pwpn_ifElse
  · intro _
    apply pwpn_localGet; apply pwpn_globalSet
    obtain ⟨A1, hF1, hI1, hEV1, hDE1⟩ := aux.hScratchMod (g' := setAt gE 9 (lE 9)) AE hIE rfl (fun _ _ => rfl)
      (fun i h9 _ _ _ => by dsimp only [setAt]; rw [beq_false_of_ne h9]; rfl) rfl (fun _ _ _ => rfl)
    apply pwpn_localGet; apply pwpn_localSet; apply pwpn_nil
    exact hAfterRebuild A1 (KnotFrame.trans hFE hF1) hI1 _ (by simp [setAt, hl2E])
      (by simp [setAt, hEV1, h8VE]) (by simp [setAt, hEV1, h8VE])
      (by simp [setAt, hDE1]; exact Spec.IsDefEq.refl _)
      (fun h4z => by simp [setAt, hDE1]; exact hfpE (by simpa [setAt] using h4z))
  · intro _
    apply pwpn_localGet; apply pwpn_localGet
    obtain ⟨spR, bdR, hER, hDR, hPR, hRR, hPwpR⟩ := aux.rebuildApp_pwp AE hIE (lE 10) (lE 9) argsE h10VE hSpaE
    refine pwpn_call_step_le hER (fun b h => Option.some.inj (h.symm.trans hDR)) (by rw [hPR]; rfl) (fun f _ => hPwpR f) ?_
    intro cbR stR hcbR hPostR rvR hrvR
    cases hstkR : stR.stack with | nil => rw [hstkR, hRR] at hrvR; cases hrvR | cons rR _ =>
      rw [hstkR, hRR] at hrvR; simp only [takeResults, Option.some.injEq] at hrvR; subst hrvR
      obtain ⟨A1, hF1, hI1, hrV, hrD⟩ := hPostR hcbR rR (by simp [hstkR, takeResults])
      apply pwpn_localSet; apply pwpn_nil
      have ⟨h8V1, h8D1⟩ := hF1.1.1 (lE 8) h8VE
      exact hAfterRebuild A1 (KnotFrame.trans hFE hF1) hI1 _ (by simp [setAt, hl2E])
        (by simp [setAt, h8V1]) (by simp [setAt, hrV])
        (by simp [setAt, h8D1, hrD]; exact hAppEqE)
        (fun h4z => by simp [setAt, h8D1]; exact hfpE (by simpa [setAt] using h4z))

end Proofs.VerifyProfile
