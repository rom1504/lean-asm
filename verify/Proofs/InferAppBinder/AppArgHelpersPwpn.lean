import Proofs.InferAppBinder.AppRevPwpn

/-!
  `Proofs.InferAppBinder.AppArgHelpersPwpn` — Fuel-Indexed `PWPn` Helpers for
  `$chk_infer_app`'s Inner `$arg_loop` (func 234):
  - `pwpn_call_inst_rev_closed`: calls `$r2_inst_rev_closed` (132 -> `Proofs.SubstRec`)
  - `chk_app_check_dom_ops_pwpn`: calls `$chk_app_check_dom` (233) + `O.reqDefEqTy_pwpn`
  - `app_step_advance_pwpn`: domain-check + advance (`fTy := chk_expr_c fTy; i := i + 1; br d`)
-/

namespace Proofs.InferAppBinder

open Wasm Wasm.Hoare Wasm.VCG Spec Generated.All Generated.Vertical
open Proofs.VerticalCore Proofs.SubstRec

/-- Real-bytecode `PWPn` wrapper for calling `$r2_inst_rev_closed` (func 132 -> `Proofs.SubstRec`)
    on a Work Stack B slice `args[j..k)` with below-SP preservation. -/
theorem pwpn_call_inst_rev_closed {env : ModuleEnv} {envV : VEnv} {lctx : VLctx} {fuelN k : Nat}
    (O : AppOpsN env envV lctx fuelN) {m g} (A : ArenaValid m g envV lctx)
    {e spArgs j idxK : UInt32} {n : Nat} {args : List VExpr} {is locals rest Q}
    (hInv : O.inv A) (heV : A.exprValid e) (hSz : sizeOf (A.denoteExpr e) < 2 ^ 31)
    (hSpLo : 0x3B000000 ≤ spArgs.toNat) (hSpHi : spArgs.toNat + n * 4 ≤ 0x3C000000)
    (hjk : j.toNat ≤ idxK.toNat) (hkn : idxK.toNat ≤ n)
    (hArgs : ArgsValid A spArgs n args)
    (hcont : ∀ m' g' (A' : ArenaValid m' g' envV lctx) (res : UInt32),
      ArenaMono A A' → O.inv A' → memAgreeOn m m' 0x3B000000 (g 10).toNat →
      g' 6 = g 6 → g' 10 = g 10 → g' 41 = g 41 →
      A'.exprValid res →
      A'.denoteExpr res =
        VExpr.instantiateRevClosed ((args.drop j.toNat).take (idxK.toNat - j.toNat)) 0 (A.denoteExpr e) →
      PWPn env (k + 1) is ⟨locals, g', m', res :: rest⟩ Q) :
    PWPn env (k + 1) (.call FuncId.r2_inst_rev_closed :: is)
      ⟨locals, g, m, 0 :: (idxK - j) :: (spArgs + (j <<< ((2 : UInt32) &&& 31))) :: e :: rest⟩ Q := by
  let ptr := spArgs + (j <<< ((2 : UInt32) &&& 31))
  let len := idxK - j
  let batch := (args.drop j.toNat).take (idxK.toNat - j.toNat)
  have hPtrNat : ptr.toNat = spArgs.toNat + j.toNat * 4 := wsB_shl2_toNat (by omega)
  have hArgsSlice : ArgsValid A ptr len.toNat batch := ArgsValid.slice hArgs hSpHi hjk hkn
  refine pwpn_call_raw (args := [e, ptr, len, 0]) (callerStack := rest) O.hEnv132 decode_spec_132 rfl ?_
  have hTr := r2_inst_rev_closed_triple env envV lctx ptr len batch (O.substCtor m g ptr len.toNat)
    O.hEnv80 O.hEnv130 O.hEnv131 (Or.inr (by omega)) A e 0 (by simp; omega)
    (O.substCtor_init A ptr len.toNat hInv) hArgsSlice (O.freshEpoch A hInv) heV
  refine ((PWP.of_wp (hTr _ rfl)).to_pwpn k).weaken (fun c1 st1 h1 _ res1 hres1 => ?_)
  obtain ⟨_, res, hstk1, A1, hCInv1, hExt1, _, hresV1, hresD1⟩ := h1
  obtain ⟨r1, rfl⟩ := takeResults_one_eq hres1
  change takeResults 1 st1.stack = some [r1] at hres1
  rw [hstk1] at hres1; simp [takeResults] at hres1; subst hres1
  obtain ⟨hInv1, hWsB1, hG6_1, hG10_1, hG41_1⟩ := O.substCtor_out A1 ptr len.toNat hCInv1
  exact hcont st1.mem st1.globals A1 res (ArenaMono.of_ext hExt1) hInv1 hWsB1
    hG6_1 hG10_1 hG41_1 hresV1 (by simpa using hresD1)

/-- Real-bytecode `PWPn` for `$chk_app_check_dom` (func 233) at fuel `fuelN` using `AppOpsN`. -/
theorem chk_app_check_dom_ops_pwpn {env : ModuleEnv} {envV : VEnv} {lctx : VLctx} {fuelN : Nat}
    (O : AppOpsN env envV lctx fuelN) {m g} (A : ArenaValid m g envV lctx)
    (hInv : O.inv A) {argTy dom spArgs idxI idxJ : UInt32} {n : Nat} {args : List VExpr}
    (hargV : A.exprValid argTy) (hdomV : A.exprValid dom) (hdomSz : sizeOf (A.denoteExpr dom) < 2 ^ 31)
    (hSpLo : 0x3B000000 ≤ spArgs.toNat) (hSpHi : spArgs.toNat + n * 4 ≤ 0x3C000000)
    (hji : idxJ.toNat ≤ idxI.toNat) (hin : idxI.toNat ≤ n)
    (hArgs : ArgsValid A spArgs n args) :
    PWPn env fuelN chkAppCheckDomInstrs ⟨initLocals [argTy, dom, spArgs, idxI, idxJ], g, m, []⟩
      (fun c st1 => (c = .normal ∨ c = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
        r ≠ 0 → ∃ A1 : ArenaValid st1.mem st1.globals envV lctx,
          ArenaMono A A1 ∧ O.inv A1 ∧ memAgreeOn m st1.mem 0x3B000000 (g 10).toNat ∧
          st1.globals 6 = g 6 ∧ st1.globals 10 = g 10 ∧ st1.globals 41 = g 41 ∧
          IsDefEq envV lctx (A.denoteExpr argTy)
            (VExpr.instantiateRevClosed ((args.drop idxJ.toNat).take (idxI.toNat - idxJ.toNat)) 0
              (A.denoteExpr dom))) := by
  cases fuelN with
  | zero => exact pwpn_zero _ _ _ _
  | succ k =>
    let batch := (args.drop idxJ.toNat).take (idxI.toNat - idxJ.toNat)
    unfold chkAppCheckDomInstrs
    apply pwpn_localGet; apply pwpn_localGet; apply pwpn_i32GtU
    apply pwpn_localGet
    simp only [Wasm.VCG.initLocals_zero, initLocals_succ]
    have hDec211 : Decode.decodeBody spec_211.rawBytes = some ⟨0,
        [.i32Const ((0x06800000 : UInt32) + 24), .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]⟩ :=
      decode_spec_211
    refine pwpn_call_exprField A O.hEnv211 hDec211 rfl rfl hdomV (by decide) ?_
    apply pwpn_i32Const; apply pwpn_i32GtU; apply pwpn_i32And
    apply pwpn_ifElse
    · intro _
      apply pwpn_localGet; apply pwpn_localGet; apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Shl; apply pwpn_i32Add
      apply pwpn_localGet; apply pwpn_localGet; apply pwpn_i32Sub; apply pwpn_i32Const; apply pwpn_localGet
      simp only [Wasm.VCG.initLocals_zero, initLocals_succ]
      have hArgsSl : ArgsValid A (spArgs + (idxJ <<< ((2 : UInt32) &&& 31))) (idxI - idxJ).toNat batch :=
        ArgsValid.slice hArgs hSpHi hji hin
      obtain ⟨spEq, bEq, hspEq, hbEq, hpEq, hrEq, hPwpEq⟩ :=
        O.instEq_pwp A hInv dom (spArgs + (idxJ <<< ((2 : UInt32) &&& 31))) (idxI - idxJ) argTy batch hArgsSl
      refine pwpn_call_raw (args := [dom, spArgs + (idxJ <<< ((2 : UInt32) &&& 31)), idxI - idxJ, 0, argTy]) (callerStack := [])
        hspEq hbEq (by rw [hpEq]; rfl) ?_
      refine (hPwpEq.to_pwpn k).weaken (fun c1 st1 h1 hcc1 res1 hres1 => ?_)
      obtain ⟨rEq, rfl⟩ := takeResults_one_eq (by simpa [hrEq] using hres1)
      obtain ⟨hMem1, hGlob1, hEqSound⟩ := h1 hcc1 rEq (by simpa [hrEq] using hres1)
      rw [hMem1, hGlob1]
      apply pwpn_ifElse
      · intro hEqNe
        have hrEqNe : rEq ≠ 0 := fun h => by subst h; simp at hEqNe
        apply pwpn_i32Const; apply pwpn_ret
        intro _ r hr _
        refine ⟨A, ArenaMono.refl A, hInv, memAgreeOn_refl _ _ _, rfl, rfl, rfl, ?_⟩
        rw [hEqSound hrEqNe]; exact IsDefEq.refl _
      · intro _
        apply pwpn_nil
        apply pwpn_localGet; apply pwpn_localGet; apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Shl; apply pwpn_i32Add
        apply pwpn_localGet; apply pwpn_localGet; apply pwpn_i32Sub; apply pwpn_i32Const
        simp only [Wasm.VCG.initLocals_zero, initLocals_succ]
        refine pwpn_call_inst_rev_closed O A hInv hdomV hdomSz hSpLo hSpHi hji hin hArgs ?_
        intro m2 g2 A2 dom' hMono2 hInv2 hWsB2 hG6_2 hG10_2 hG41_2 hdom'V hdom'D
        apply pwpn_localSet; apply pwpn_nil
        apply pwpn_localGet; apply pwpn_localGet
        simp only [setAt, show (0 == 1) = false by decide, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte,
          Wasm.VCG.initLocals_zero]
        refine pwpn_call_raw (args := [argTy, dom']) (callerStack := []) O.hEnv237 decode_spec_237 rfl ?_
        refine (pwpn_mono (Nat.le_succ k) (O.reqDefEqTy_pwpn A2 hInv2 argTy dom' (hMono2.1 _ hargV).1 hdom'V)).weaken ?_
        intro c3 st3 h3 hcc3 res3 hres3
        obtain ⟨r3, rfl⟩ := takeResults_one_eq hres3
        apply pwpn_nil
        intro _ r hr hrne
        simp [takeResults] at hr; subst hr
        obtain ⟨_, hWsB3, hG6_3, hG10_3, hG41_3, A3, hMono3, hInv3, hDeq⟩ := h3 hcc3 r3 hres3 hrne
        rw [(hMono2.1 _ hargV).2, hdom'D] at hDeq
        exact ⟨A3, ArenaMono.trans hMono2 hMono3, hInv3,
          memAgreeOn_trans hWsB2 (by rw [← hG10_2]; exact hWsB3),
          hG6_3.trans hG6_2, hG10_3.trans hG10_2, hG41_3.trans hG41_2, hDeq⟩
    · intro hSkip
      have hInstId : VExpr.instantiateRevClosed batch 0 (A.denoteExpr dom) = A.denoteExpr dom := by
        by_cases h1 : idxI > idxJ
        · have hLbr0 : m.read32 (exprAddr dom + 24) = 0 := by
            by_cases h2 : m.read32 (exprAddr dom + 24) > 0
            · simp [h1, h2, boolToU32] at hSkip
            · apply u32_eq_of_toNat
              have : ¬ (0 : UInt32).toNat < (m.read32 (exprAddr dom + 24)).toNat :=
                fun h => h2 (UInt32.lt_iff_toNat_lt.mpr h)
              have h0 : (0 : UInt32).toNat = 0 := rfl; omega
          have hLbrNat : (A.denoteExpr dom).looseBVarRange ≤ 0 := by
            rw [← A.expr_lbr_sound dom hdomV, hLbr0]; exact Nat.le_refl 0
          exact VExpr.instantiateRevClosed_of_lbr_le batch _ 0 hLbrNat
        · have hEqIJ : idxI.toNat - idxJ.toNat = 0 := by
            have : ¬ idxJ.toNat < idxI.toNat := fun h => h1 (UInt32.lt_iff_toNat_lt.mpr h)
            omega
          simp [batch, hEqIJ, VExpr.instantiateRevClosed_nil]
      apply pwpn_nil; apply pwpn_localGet; apply pwpn_localGet
      simp only [Wasm.VCG.initLocals_zero, Wasm.VCG.initLocals_one]
      refine pwpn_call_raw (args := [argTy, dom]) (callerStack := []) O.hEnv237 decode_spec_237 rfl ?_
      refine (pwpn_mono (Nat.le_succ k) (O.reqDefEqTy_pwpn A hInv argTy dom hargV hdomV)).weaken ?_
      intro c3 st3 h3 hcc3 res3 hres3
      obtain ⟨r3, rfl⟩ := takeResults_one_eq hres3
      apply pwpn_nil
      intro _ r hr hrne
      simp [takeResults] at hr; subst hr
      obtain ⟨_, hW3, hG6, hG10, hG41, A3, hM3, hI3, hDeq⟩ := h3 hcc3 r3 hres3 hrne
      rw [hInstId]
      exact ⟨A3, hM3, hI3, hW3, hG6, hG10, hG41, hDeq⟩

/-- Shared tail of `$arg_loop` in `PWPn env (fuelN + 1)`: checks `chk_app_check_dom`,
    advances `fTy := chk_expr_c fTy` and `i := i + 1`, and branches (`br depth`) back to `AppArgInvN`. -/
theorem app_step_advance_pwpn {env : ModuleEnv} {envV : VEnv} {lctx : VLctx} {fuelN : Nat}
    (O : AppOpsN env envV lctx fuelN) {m0 g0} (A0 : ArenaValid m0 g0 envV lctx)
    {origRoot spBase : UInt32} {depth : Nat} {locals globals : Nat → UInt32} {mem : ByteMem}
    {A : ArenaValid mem globals envV lctx}
    {frames : List AppFrame} {head : VExpr} {args : List VExpr} {nm : VName} {body : VExpr} {bi : UInt32}
    {Q : CtrlPred}
    (hL1 : locals 1 = spBase) (hBaseLo : 0x3B000000 ≤ spBase.toNat)
    (hG6 : globals 6 = g0 6) (hG41 : globals 41 = 0)
    (hAgBase : memAgreeOn m0 mem 0x3B000000 spBase.toNat)
    (hSpLo : 0x3B000000 ≤ (locals 2).toNat)
    (hSpHi : (locals 2).toNat + (locals 4).toNat * 4 ≤ 0x3C000000)
    (hG10 : globals 10 = locals 2 + (locals 4 <<< ((2 : UInt32) &&& 31)))
    (hji : (locals 6).toNat ≤ (locals 5).toNat) (hiLt : (locals 5).toNat < (locals 4).toNat)
    (hMono : ArenaMono A0 A) (hInv : O.inv A)
    (hFr : FramesValid A origRoot spBase frames (locals 2) (locals 0))
    (hFrFresh : FramesFresh (sizeOf (A0.denoteExpr origRoot)) (g0 6) frames)
    (hRtV : A.exprValid (locals 0))
    (hRtSz : sizeOf (A.denoteExpr (locals 0)) ≤ sizeOf (A0.denoteExpr origRoot))
    (hRtFresh : ∀ id : VName, (g0 6).toNat < id.toNat → (A.denoteExpr (locals 0)).occursFVar id = false)
    (hRtD : A.denoteExpr (locals 0) = mkAppSpine head args)
    (hArgs : ArgsValid A (locals 2) (locals 4).toNat args)
    (hArgsCl : ∀ x ∈ args, x.looseBVarRange = 0)
    (hfV : A.exprValid (locals 10)) (hfSz : sizeOf (A.denoteExpr (locals 10)) < 2 ^ 31)
    (hfD : A.denoteExpr (locals 10) = .forallE nm (A.denoteExpr (locals 11)) body bi)
    (hdomV : A.exprValid (locals 11)) (hdomSz : sizeOf (A.denoteExpr (locals 11)) < 2 ^ 31)
    (hargTyV : A.exprValid (locals 13))
    (hTy : HasType envV lctx (mkAppSpine head (args.take (locals 5).toNat))
      (VExpr.instantiateRevClosed ((args.drop (locals 6).toNat).take ((locals 5).toNat - (locals 6).toNat)) 0
        (A.denoteExpr (locals 10))))
    (hArgTy : HasType envV lctx (args[(locals 5).toNat]'(by have := hArgs.1; omega))
      (A.denoteExpr (locals 13)))
    (hBr : ∀ st, AppArgInvN O A0 origRoot spBase st → Q (.br depth) st)
    (hRet0 : ∀ st, takeResults 1 st.stack = some [0] → Q .ret st) :
    PWPn env (fuelN + 1)
      [.localGet 13, .localGet 11, .localGet 2, .localGet 5, .localGet 6,
       .call FuncId.chk_app_check_dom, .i32Eqz,
       .ifElse .empty [.localGet 1, .globalSet 10, .i32Const 0, .ret] [],
       .localGet 10, .call FuncId.chk_expr_c, .localSet 10,
       .localGet 5, .i32Const 1, .i32Add, .localSet 5,
       .br depth]
      ⟨locals, globals, mem, []⟩ Q := by
  have hG10Nat : (globals 10).toNat = (locals 2).toNat + (locals 4).toNat * 4 := by
    rw [hG10]; exact wsB_shl2_toNat hSpHi
  have hBaseLeSp : spBase.toNat ≤ (locals 2).toNat := hFr.spBase_le
  apply pwpn_localGet; apply pwpn_localGet; apply pwpn_localGet; apply pwpn_localGet; apply pwpn_localGet
  refine pwpn_call_raw (args := [locals 13, locals 11, locals 2, locals 5, locals 6]) (callerStack := [])
    O.hEnv233 decode_spec_233 rfl ?_
  refine (chk_app_check_dom_ops_pwpn O A hInv hargTyV hdomV hdomSz hSpLo hSpHi hji (by omega) hArgs).weaken ?_
  intro c1 st1 h1 hcc1 res1 hres1
  obtain ⟨rDom, rfl⟩ := takeResults_one_eq hres1
  apply pwpn_i32Eqz; apply pwpn_ifElse
  · intro _
    apply pwpn_localGet; apply pwpn_globalSet; apply pwpn_i32Const; apply pwpn_ret
    exact hRet0 _ (by simp [takeResults])
  · intro hDomOk
    have hrDomNe : rDom ≠ 0 := by
      simp only [boolToU32] at hDomOk; intro h; subst h; simp at hDomOk
    obtain ⟨A1, hMono1, hInv1, hWsB1, hG6_1, hG10_1, hG41_1, hDeq⟩ := h1 hcc1 rDom hres1 hrDomNe
    apply pwpn_nil; apply pwpn_localGet
    refine pwpn_call_exprField A1 O.hEnv209 decode_spec_209 rfl rfl (hMono1.1 _ hfV).1 (by decide) ?_
    apply pwpn_localSet; apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Add; apply pwpn_localSet
    apply pwpn_br
    have hSpec1 := A1.expr_node_spec (locals 10) (hMono1.1 _ hfV).1
    have hfD1 : A1.denoteExpr (locals 10) = .forallE nm (A.denoteExpr (locals 11)) body bi :=
      (hMono1.1 _ hfV).2.trans hfD
    simp only [hfD1] at hSpec1
    rcases hSpec1 with ⟨_, _, _, _, hBodyV, hBodyD, _⟩
    have hBodySz : sizeOf body < 2 ^ 31 := by
      rw [hfD] at hfSz
      have : sizeOf body < sizeOf (VExpr.forallE nm (A.denoteExpr (locals 11)) body bi) := by
        simp [VExpr.forallE.sizeOf_spec]; omega
      omega
    let batch := (args.drop (locals 6).toNat).take ((locals 5).toNat - (locals 6).toNat)
    have hBatchCl : ∀ x ∈ batch, x.looseBVarRange = 0 := fun x hx =>
      hArgsCl x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
    have hLen := hArgs.1
    have hArgMem : args[(locals 5).toNat]'(by omega) ∈ args := List.getElem_mem _
    have hArgCl : (args[(locals 5).toNat]'(by omega)).looseBVarRange = 0 := hArgsCl _ hArgMem
    rw [hfD] at hTy
    have hInstForall : VExpr.instantiateRevClosed batch 0 (.forallE nm (A.denoteExpr (locals 11)) body bi) =
        .forallE nm (VExpr.instantiateRevClosed batch 0 (A.denoteExpr (locals 11)))
          (VExpr.instantiateRevClosed batch 1 body) bi := rfl
    have ⟨uF, hFSort⟩ := O.hasType_sort (hInstForall ▸ hTy)
    have ⟨uD, hDomSort⟩ := O.forall_dom_sort hFSort
    have hStep := HasType.app_spine_step hBatchCl hArgCl hTy hArgTy hDeq hDomSort
    have hi1Nat : (locals 5 + 1).toNat = (locals 5).toNat + 1 := by
      rw [UInt32.toNat_add]; have : (1 : UInt32).toNat = 1 := rfl; rw [this]; omega
    have hTakeSucc : args.take ((locals 5).toNat + 1) =
        args.take (locals 5).toNat ++ [args[(locals 5).toNat]'(by omega)] := by
      rw [List.take_succ_eq_append_getElem (by omega)]
    have hBatchSucc : (args.drop (locals 6).toNat).take ((locals 5).toNat + 1 - (locals 6).toNat) =
        batch ++ [args[(locals 5).toNat]'(by omega)] := by
      have hsub : (locals 5).toNat + 1 - (locals 6).toNat = ((locals 5).toNat - (locals 6).toNat) + 1 := by omega
      rw [hsub, List.take_succ_eq_append_getElem (by simp [hLen]; omega)]
      simp [batch, List.getElem_drop, show (locals 6).toNat + ((locals 5).toNat - (locals 6).toNat) = (locals 5).toNat by omega]
    have hAgBase1 : memAgreeOn m0 st1.mem 0x3B000000 spBase.toNat :=
      memAgreeOn_trans hAgBase (fun x hx1 hx2 => hWsB1 x hx1 (by omega))
    have hFr1 := hFr.of_mono_below hMono1 hWsB1 hBaseLo (by omega)
    have hArgs1 := ArgsValid.of_mono_below hMono1 hWsB1 hSpLo (by omega) (by omega) hArgs
    apply hBr
    refine ⟨rfl, by simp [setAt, hL1], hG6_1.trans hG6, hG41_1.trans hG41, hAgBase1,
      A1, ArenaMono.trans hMono hMono1, hInv1,
      by simp [setAt]; exact hSpLo, by simp [setAt]; exact hSpHi,
      by simp [setAt, hG10_1, hG10], by simp [setAt, hi1Nat]; omega, by simp [setAt, hi1Nat]; omega,
      by simp [setAt]; exact (hMono1.1 _ hRtV).1,
      by simp [setAt, (hMono1.1 _ hRtV).2]; exact hRtSz,
      by simp [setAt, (hMono1.1 _ hRtV).2]; exact hRtFresh,
      by simp [setAt]; exact hBodyV,
      by simp [setAt, hBodyD]; exact hBodySz,
      frames, head, args, by simp [setAt]; exact hFr1, hFrFresh,
      by simp [setAt, (hMono1.1 _ hRtV).2, hRtD],
      by simp [setAt]; exact hArgs1, hArgsCl, ?_⟩
    simp only [setAt, show (5 == 10) = false by decide, show (6 == 5) = false by decide,
      show (6 == 10) = false by decide, show (10 == 5) = false by decide,
      Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, hi1Nat, hBodyD, hTakeSucc, hBatchSucc]
    exact hStep

end Proofs.InferAppBinder
