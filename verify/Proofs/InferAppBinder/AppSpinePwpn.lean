import Proofs.InferAppBinder.AppOpsN

/-!
  `Proofs.InferAppBinder.AppSpinePwpn` — Fuel-Indexed `PWPn` Proof for the
  Spine-Walk Loop (`chkInferAppSpineBlock`) of `$chk_infer_app` (func 234).
-/

namespace Proofs.InferAppBinder

open Wasm Wasm.Hoare Wasm.VCG Spec Generated.All Generated.Vertical
open Proofs.VerticalCore Proofs.SubstRec

/-- Fuel-indexed loop invariant for `chkInferAppSpineBlock` (while `loc 10 = 0`). -/
def AppSpineInvN {env : ModuleEnv} {envV : VEnv} {lctx : VLctx} {fuelN : Nat}
    (O : AppOpsN env envV lctx fuelN) {m0 g0} (A0 : ArenaValid m0 g0 envV lctx)
    (origRoot spBase curRoot spArgs : UInt32) (frames : List AppFrame) : StatePred := fun s =>
  s.stack = [] ∧
  s.locals 0 = curRoot ∧ s.locals 1 = spBase ∧ s.locals 2 = spArgs ∧ s.locals 10 = 0 ∧
  s.globals 6 = g0 6 ∧ s.globals 41 = 0 ∧
  memAgreeOn m0 s.mem 0x3B000000 spBase.toNat ∧
  0x3B000000 ≤ spArgs.toNat ∧
  spArgs.toNat + (s.locals 4).toNat * 4 ≤ 0x3C000000 ∧
  s.globals 10 = spArgs + (s.locals 4 <<< (2 &&& 31)) ∧
  ∃ (A : ArenaValid s.mem s.globals envV lctx) (argsRev : List VExpr),
    ArenaMono A0 A ∧ O.inv A ∧
    FramesValid A origRoot spBase frames spArgs curRoot ∧
    A.exprValid curRoot ∧ A.exprValid (s.locals 3) ∧
    (A.denoteExpr (s.locals 3)).looseBVarRange = 0 ∧
    sizeOf (A.denoteExpr (s.locals 3)) < 2 ^ 31 ∧
    mkAppSpine (A.denoteExpr (s.locals 3)) argsRev.reverse = A.denoteExpr curRoot ∧
    ArgsValid A spArgs (s.locals 4).toNat argsRev ∧
    (∀ x ∈ argsRev, x.looseBVarRange = 0)

/-- Fuel-indexed postcondition upon exiting `chkInferAppSpineBlock`. -/
def AppSpinePostN {env : ModuleEnv} {envV : VEnv} {lctx : VLctx} {fuelN : Nat}
    (O : AppOpsN env envV lctx fuelN) {m0 g0} (A0 : ArenaValid m0 g0 envV lctx)
    (origRoot spBase curRoot spArgs : UInt32) (frames : List AppFrame) : StatePred := fun s =>
  s.stack = [] ∧
  s.locals 0 = curRoot ∧ s.locals 1 = spBase ∧ s.locals 2 = spArgs ∧
  s.globals 6 = g0 6 ∧ s.globals 41 = 0 ∧
  memAgreeOn m0 s.mem 0x3B000000 spBase.toNat ∧
  0x3B000000 ≤ spArgs.toNat ∧
  spArgs.toNat + (s.locals 4).toNat * 4 ≤ 0x3C000000 ∧
  s.globals 10 = spArgs + (s.locals 4 <<< (2 &&& 31)) ∧
  ∃ (A : ArenaValid s.mem s.globals envV lctx) (argsRev : List VExpr),
    ArenaMono A0 A ∧ O.inv A ∧
    FramesValid A origRoot spBase frames spArgs curRoot ∧
    A.exprValid curRoot ∧ A.exprValid (s.locals 3) ∧
    (A.denoteExpr (s.locals 3)).looseBVarRange = 0 ∧
    sizeOf (A.denoteExpr (s.locals 3)) < 2 ^ 31 ∧
    mkAppSpine (A.denoteExpr (s.locals 3)) argsRev.reverse = A.denoteExpr curRoot ∧
    ArgsValid A spArgs (s.locals 4).toNat argsRev ∧
    (∀ x ∈ argsRev, x.looseBVarRange = 0) ∧
    (s.locals 10 ≠ 0 →
      A.exprValid (s.locals 10) ∧
      sizeOf (A.denoteExpr (s.locals 10)) < 2 ^ 31 ∧
      HasType envV lctx (A.denoteExpr (s.locals 3)) (A.denoteExpr (s.locals 10)))

/-- Real-bytecode `PWPn` for `chkInferAppSpineBlock` (lines 135–153 of `spec_234`). -/
theorem chk_infer_app_spine_loop_pwpn {env : ModuleEnv} {envV : VEnv} {lctx : VLctx} {fuelN : Nat}
    (O : AppOpsN env envV lctx fuelN) {m0 g0} (A0 : ArenaValid m0 g0 envV lctx)
    {origRoot spBase curRoot spArgs : UInt32} {frames : List AppFrame} {s0 : ByteState}
    {is : List Instr} {Q : CtrlPred}
    (hFloorEq : O.spFloor = spBase)
    (hInit : AppSpineInvN O A0 origRoot spBase curRoot spArgs frames s0)
    (hCont : ∀ s1, AppSpinePostN O A0 origRoot spBase curRoot spArgs frames s1 → PWPn env (fuelN + 1) is s1 Q)
    (hRet0 : ∀ st, takeResults 1 st.stack = some [0] → Q .ret st) :
    PWPn env (fuelN + 1) (chkInferAppSpineBlock :: is) s0 Q := by
  let Inv := AppSpineInvN O A0 origRoot spBase curRoot spArgs frames
  apply pwpn_block
  refine pwpn_loop Inv hInit ?_
  intro s hI
  cases s with | mk locals globals mem stack =>
  dsimp only [Inv, AppSpineInvN] at hI
  rcases hI with ⟨hSt, hL0, hL1, hL2, hL10, hG6, hG41, hAgBase, hSpLo, hSpHi, hG10,
    A, argsRev, hMono, hInv, hFr, hRtV, hCurV, hCurCl, hCurSz, hSpine, hArgs, hArgsCl⟩
  subst hSt
  have hBaseLeSp : spBase.toNat ≤ spArgs.toNat := hFr.spBase_le
  apply pwpn_localGet
  refine pwpn_call_exprField A O.hEnv206 decode_spec_206 rfl rfl hCurV (by decide) ?_
  apply pwpn_i32Const; apply pwpn_i32Ne
  apply pwpn_brIf
  · intro _
    exact hCont _ ⟨rfl, hL0, hL1, hL2, hG6, hG41, hAgBase, hSpLo, hSpHi, hG10,
      A, argsRev, hMono, hInv, hFr, hRtV, hCurV, hCurCl, hCurSz, hSpine, hArgs, hArgsCl,
      fun h => absurd hL10 h⟩
  · intro hTagEq
    have hTag4 : mem.read32 (exprAddr (locals 3)) = 4 := by
      rw [show exprAddr (locals 3) + 0 = exprAddr (locals 3) by simp] at hTagEq
      simp only [boolToU32] at hTagEq
      by_cases h : (mem.read32 (exprAddr (locals 3)) != 4) = true
      · simp [h] at hTagEq
      · exact beq_iff_eq.mp (by simpa using h)
    have hSpec := A.expr_node_spec (locals 3) hCurV
    have hAppEx : ∃ fn arg, A.denoteExpr (locals 3) = .app fn arg ∧
        A.exprValid (mem.read32 (exprAddr (locals 3) + 4)) ∧
        A.denoteExpr (mem.read32 (exprAddr (locals 3) + 4)) = fn ∧
        A.exprValid (mem.read32 (exprAddr (locals 3) + 8)) ∧
        A.denoteExpr (mem.read32 (exprAddr (locals 3) + 8)) = arg := by
      cases hd : A.denoteExpr (locals 3) with
      | app fn arg =>
        simp only [hd] at hSpec
        rcases hSpec with ⟨_, hvA, hdA, hvB, hdB⟩
        exact ⟨fn, arg, rfl, hvA, hdA, hvB, hdB⟩
      | bvar _ | fvar _ | sort _ | const _ _ | lam _ _ _ _ | forallE _ _ _ _
      | letE _ _ _ _ | litNat _ _ _ | litStr _ | proj _ _ _ | mdata _ =>
        simp only [hd] at hSpec; rcases hSpec with ⟨ht, _⟩; rw [hTag4] at ht; cases ht
    rcases hAppEx with ⟨fn, arg, hApp, _, _, hCurB, hDenB⟩
    have hFnCl : fn.looseBVarRange = 0 := by
      rw [hApp] at hCurCl; simp only [VExpr.looseBVarRange, Nat.max_eq_zero_iff] at hCurCl; exact hCurCl.1
    have hArgCl : arg.looseBVarRange = 0 := by
      rw [hApp] at hCurCl; simp only [VExpr.looseBVarRange, Nat.max_eq_zero_iff] at hCurCl; exact hCurCl.2
    have hFnSz : sizeOf fn < 2 ^ 31 := by
      rw [hApp] at hCurSz
      have : sizeOf fn < sizeOf (VExpr.app fn arg) := by simp [VExpr.app.sizeOf_spec]; omega
      omega
    have hAfterCache : ∀ (locals' : Nat → UInt32),
        locals' 0 = curRoot → locals' 1 = spBase → locals' 2 = spArgs →
        locals' 3 = locals 3 → locals' 4 = locals 4 → locals' 10 = 0 →
        PWPn env (fuelN + 1)
          [.globalGet 10, .i32Const 1006632944, .i32GeU,
           .ifElse .empty
             [.localGet 1, .globalSet 10,
              .i32Const 13, .localGet 3, .i32Const 0, .call FuncId.set_error,
              .i32Const 0, .ret] [],
           .globalGet 10, .localGet 3, .call FuncId.chk_expr_b, .i32Store 2 0,
           .globalGet 10, .i32Const 4, .i32Add, .globalSet 10,
           .localGet 4, .i32Const 1, .i32Add, .localSet 4,
           .localGet 3, .call FuncId.chk_expr_a, .localSet 3,
           .br 0]
          ⟨locals', globals, mem, []⟩
          (fun c s' => match c with
            | .normal => PWPn env (fuelN + 1) [] s' (fun c1 s1 => match c1 with
                | .normal => PWPn env (fuelN + 1) is s1 Q | .br 0 => PWPn env (fuelN + 1) is s1 Q
                | .br (d + 1) => Q (.br d) s1 | .ret => Q .ret s1)
            | .br 0 => Inv s'
            | .br (d + 1) => match Control.br d with
                | .normal => PWPn env (fuelN + 1) is s' Q | .br 0 => PWPn env (fuelN + 1) is s' Q
                | .br (d' + 1) => Q (.br d') s' | .ret => Q .ret s'
            | .ret => match Control.ret with
                | .normal => PWPn env (fuelN + 1) is s' Q | .br 0 => PWPn env (fuelN + 1) is s' Q
                | .br (d' + 1) => Q (.br d') s' | .ret => Q .ret s') := by
      intro locals' h0' h1' h2' h3' h4' h10'
      apply pwpn_globalGet; apply pwpn_i32Const; apply pwpn_i32GeU
      apply pwpn_ifElse
      · intro _
        apply pwpn_localGet; apply pwpn_globalSet
        apply pwpn_i32Const; apply pwpn_localGet; apply pwpn_i32Const
        obtain ⟨spE, bE, hspE, hbE, hpE, hrE, hPwpE⟩ :=
          O.setError_pwp mem (setAt globals 10 (locals' 1)) 13 (locals' 3) 0
        refine pwpn_call_raw (args := [13, locals' 3, 0]) (callerStack := []) hspE hbE (by simp [popArgs, hpE]) ?_
        refine (hPwpE.to_pwpn fuelN).weaken (fun c1 st1 h1 hcc res hres => ?_)
        have _ := h1 hcc; simp only [hrE, takeResults] at hres; cases hres
        apply pwpn_i32Const; apply pwpn_ret
        exact hRet0 _ (by simp [takeResults])
      · intro hNoOv
        apply pwpn_nil
        have hG10Nat : (globals 10).toNat = spArgs.toNat + (locals 4).toNat * 4 := by
          rw [hG10]; exact wsB_shl2_toNat hSpHi
        have hG10Lt : (globals 10).toNat < 1006632944 := by
          simp only [boolToU32] at hNoOv
          by_cases h : globals 10 ≥ 1006632944
          · simp [h] at hNoOv
          · have : ¬ (1006632944 ≤ (globals 10).toNat) := fun h' => h (UInt32.le_iff_toNat_le.mpr h')
            omega
        apply pwpn_globalGet; apply pwpn_localGet
        rw [h3']
        refine pwpn_call_exprField A O.hEnv208 decode_spec_208 rfl rfl hCurV (by decide) ?_
        apply pwpn_i32Store_raw
        intro addr heff hBnd
        rw [effectiveAddr_zero] at heff; cases heff
        let m' := write32Raw mem (globals 10) (mem.read32 (exprAddr (locals 3) + 8))
        have hStoreEq : mem.store32 (globals 10) (mem.read32 (exprAddr (locals 3) + 8)) = some m' :=
          store32_eq_some_write32Raw hBnd
        have hSz' : m'.sizeBytes = mem.sizeBytes := ByteMem.store32_sizeBytes hStoreEq
        have hMemOutFloor : ∀ x : UInt32, (x.toNat < O.spFloor.toNat ∨ 0x3C000000 ≤ x.toNat) →
            m'.read8 x = mem.read8 x := fun x hx => by
          rw [hFloorEq] at hx
          exact ByteMem.read8_store32_disjoint hStoreEq (by omega)
            (Or.elim hx (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
        let g' := setAt globals 10 (globals 10 + 4)
        have hGOut : ∀ k, k ≠ 10 → g' k = globals k := fun k hk => by simp [g', setAt, hk]
        let A' : ArenaValid m' g' envV lctx := ArenaValid.of_workStackB_mod (m' := m') A hSz' hGOut
          (fun x hx => hMemOutFloor x (Or.elim hx (fun h => Or.inl (by have := O.hFloorLo; omega)) Or.inr))
        have hMonoStep : ArenaMono A A' := ⟨fun _ hv => ⟨hv, rfl⟩, fun _ hv => ⟨hv, rfl⟩⟩
        have hInv' : O.inv A' := O.inv_wsB (m' := m') A hSz' hGOut hMemOutFloor hInv
        apply pwpn_globalGet; apply pwpn_i32Const; apply pwpn_i32Add; apply pwpn_globalSet
        apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Add; apply pwpn_localSet
        apply pwpn_localGet
        have hloc3' : setAt locals' 4 (locals' 4 + 1) 3 = locals 3 := by simp [setAt, h3']
        rw [hloc3']
        refine pwpn_call_exprField A' O.hEnv207 decode_spec_207 rfl rfl (hMonoStep.1 _ hCurV).1 (by decide) ?_
        apply pwpn_localSet; apply pwpn_br
        have hSpec' := A'.expr_node_spec (locals 3) (hMonoStep.1 _ hCurV).1
        have hApp' : A'.denoteExpr (locals 3) = .app fn arg := (hMonoStep.1 _ hCurV).2.trans hApp
        simp only [hApp'] at hSpec'
        rcases hSpec' with ⟨_, hCurA', hDenA', _, _⟩
        have hArgc1 : (locals 4 + 1).toNat = (locals 4).toNat + 1 := by
          rw [UInt32.toNat_add]; have : (1 : UInt32).toNat = 1 := rfl; rw [this]; omega
        have hAgBase' : memAgreeOn m0 m' 0x3B000000 spBase.toNat :=
          memAgreeOn_trans hAgBase (fun x _ hx2 => (hMemOutFloor x (Or.inl (by rw [hFloorEq]; omega))).symm)
        have hSliceFr : memSliceAgree mem m' spBase.toNat spArgs.toNat := fun x hx1 hx2 =>
          ByteMem.read8_store32_disjoint hStoreEq (by omega) (Or.inl (by omega))
        have hFr' : FramesValid A' origRoot spBase frames spArgs curRoot :=
          hFr.of_mono_slice hMonoStep hSliceFr
        have hArgs' : ArgsValid A' spArgs (locals 4 + 1).toNat (argsRev ++ [arg]) := by
          rw [hArgc1]
          have hSlotEq : spArgs + UInt32.ofNat ((locals 4).toNat * 4) = globals 10 := by
            apply u32_eq_of_toNat
            rw [UInt32.toNat_add, ofNat_toNat_lt (by omega), hG10Nat]; omega
          refine ⟨by simp [hArgs.1], by omega, by unfold Kernel.memSizeBytes; omega, fun k hk => ?_⟩
          by_cases hkl : k < argsRev.length
          · have hget : (argsRev ++ [arg])[k]'hk = argsRev[k]'hkl := List.getElem_append_left hkl
            rw [hget]
            have hkLt : k < (locals 4).toNat := by rw [← hArgs.1]; exact hkl
            have hSlotK : (spArgs + UInt32.ofNat (k * 4)).toNat = spArgs.toNat + k * 4 := by
              rw [UInt32.toNat_add, ofNat_toNat_lt (by omega)]; omega
            rw [ByteMem.read32_store32_disjoint hStoreEq (by omega) (by omega) (by omega)]
            have ⟨hv, hd⟩ := hArgs.2.2.2 k hkl
            exact ⟨(hMonoStep.1 _ hv).1, (hMonoStep.1 _ hv).2.trans hd⟩
          · have hkeq : k = (locals 4).toNat := by
              have hlen : (argsRev ++ [arg]).length = argsRev.length + 1 := by simp
              have := hArgs.1; omega
            subst hkeq
            have hget : (argsRev ++ [arg])[(locals 4).toNat]'hk = arg := by simp [hArgs.1]
            rw [hget, hSlotEq, ByteMem.read32_store32_same hStoreEq (by omega)]
            exact ⟨(hMonoStep.1 _ hCurB).1, (hMonoStep.1 _ hCurB).2.trans hDenB⟩
        refine ⟨rfl, by simp [setAt, h0'], by simp [setAt, h1'], by simp [setAt, h2'],
          by simp [setAt, h10'], by simp [g', setAt, hG6], by simp [g', setAt, hG41], hAgBase', hSpLo, ?_, ?_,
          A', argsRev ++ [arg], ArenaMono.trans hMono hMonoStep, hInv', hFr',
          (hMonoStep.1 _ hRtV).1, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [setAt, show (4 == 3) = false by decide, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, h4']
          omega
        · simp only [g', setAt, show (4 == 3) = false by decide, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, h4', hG10]
          exact wsB_shl2_succ (by omega)
        · simp only [setAt, beq_self_eq_true, ↓reduceIte]; exact hCurA'
        · simp only [setAt, beq_self_eq_true, ↓reduceIte]; rw [hDenA']; exact hFnCl
        · simp only [setAt, beq_self_eq_true, ↓reduceIte]; rw [hDenA']; exact hFnSz
        · simp only [setAt, beq_self_eq_true, ↓reduceIte]
          rw [hDenA', (hMonoStep.1 _ hRtV).2, mkAppSpine_rev_snoc, ← hApp]; exact hSpine
        · simp only [setAt, show (4 == 3) = false by decide, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, h4']
          exact hArgs'
        · intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · exact hArgsCl x hx
          · exact hArgCl
    apply pwpn_localGet; apply pwpn_localGet; apply pwpn_i32Ne
    apply pwpn_ifElse
    · intro _
      apply pwpn_localGet
      obtain ⟨spC, bC, hspC, hbC, hpC, hrC, hPwpC⟩ := O.r2CtxFor_pwp mem globals (locals 3)
      refine pwpn_call_raw (args := [locals 3]) (callerStack := []) hspC hbC (by simp [popArgs, hpC]) ?_
      refine (hPwpC.to_pwpn fuelN).weaken (fun c1 st1 h1 hcc res hres => ?_)
      obtain ⟨ctxKey, rfl⟩ := takeResults_one_eq (by simpa [hrC] using hres)
      obtain ⟨hMemC, hGlobC⟩ := h1 hcc ctxKey (by simpa [hrC] using hres)
      rw [hMemC, hGlobC]
      apply pwpn_localSet; apply pwpn_localGet; apply pwpn_localGet
      simp only [setAt, show (3 == 14) = false by decide, beq_self_eq_true, ↓reduceIte]
      obtain ⟨spG, bG, hspG, hbG, hpG, hrG, hPwpG⟩ := O.cacheGet_pwp A hInv (locals 3) ctxKey hCurV
      refine pwpn_call_raw (args := [locals 3, ctxKey]) (callerStack := []) hspG hbG (by simp [popArgs, hpG]) ?_
      refine (hPwpG.to_pwpn fuelN).weaken (fun c2 st2 h2 hcc2 res2 hres2 => ?_)
      obtain ⟨tyHit, rfl⟩ := takeResults_one_eq (by simpa [hrG] using hres2)
      obtain ⟨hMemG, hGlobG, hHit⟩ := h2 hcc2 tyHit (by simpa [hrG] using hres2)
      rw [hMemG, hGlobG]
      apply pwpn_localSet; apply pwpn_localGet
      apply pwpn_ifElse
      · intro hHitNe
        have hNe0 : tyHit ≠ 0 := by
          simp only [setAt, beq_self_eq_true, ↓reduceIte] at hHitNe
          exact fun h => by simp [h] at hHitNe
        apply pwpn_i32Const
        obtain ⟨spS, bS, hspS, hbS, hpS, hrS, hPwpS⟩ := O.statInc_pwp A hInv 40 (by decide)
        refine pwpn_call_raw (args := [40]) (callerStack := []) hspS hbS (by simp [popArgs, hpS]) ?_
        refine (hPwpS.to_pwpn fuelN).weaken (fun c3 st3 h3 hcc3 res3 hres3 => ?_)
        obtain ⟨_, hGlobS, _, hMemOutS, A1, hMono1, hInv1⟩ := h3 hcc3
        simp only [hrS, takeResults] at hres3; cases hres3
        have hWsBS : memSliceAgree mem st3.mem 0x3B000000 0x3C000000 :=
          fun x hx1 _ => hMemOutS x (Or.inr (by have h40 : (40 : UInt32).toNat = 40 := rfl; omega))
        have hAgBaseS : memAgreeOn m0 st3.mem 0x3B000000 spBase.toNat :=
          memAgreeOn_trans hAgBase (fun x hx1 _ => (hMemOutS x (Or.inr (by have h40 : (40 : UInt32).toNat = 40 := rfl; omega))).symm)
        have hFr1 : FramesValid A1 origRoot spBase frames spArgs curRoot :=
          hFr.of_mono_wsB hMono1 hWsBS
        have hArgs1 : ArgsValid A1 spArgs (locals 4).toNat argsRev := by
          refine ⟨hArgs.1, hArgs.2.1, hArgs.2.2.1, fun k hk => ?_⟩
          have hkLt : k < (locals 4).toNat := by rw [← hArgs.1]; exact hk
          have hSlot : (spArgs + UInt32.ofNat (k * 4)).toNat = spArgs.toNat + k * 4 := by
            rw [UInt32.toNat_add, ofNat_toNat_lt (by omega)]; omega
          rw [read32_eq_of_memSliceAgree hWsBS (by omega) (by omega) (by omega)]
          have ⟨hv, hd⟩ := hArgs.2.2.2 k hk
          exact ⟨(hMono1.1 _ hv).1, (hMono1.1 _ hv).2.trans hd⟩
        have hHit1 := hHit hNe0
        apply pwpn_br
        refine hCont _ ⟨rfl, by simp [setAt, hL0], by simp [setAt, hL1], by simp [setAt, hL2],
          by rw [hGlobS]; exact hG6, by rw [hGlobS]; exact hG41, hAgBaseS, hSpLo, hSpHi,
          by rw [hGlobS]; exact hG10,
          A1, argsRev, ArenaMono.trans hMono hMono1, hInv1, hFr1,
          (hMono1.1 _ hRtV).1,
          by simp [setAt]; exact (hMono1.1 _ hCurV).1,
          by simp [setAt]; rw [(hMono1.1 _ hCurV).2]; exact hCurCl,
          by simp [setAt]; rw [(hMono1.1 _ hCurV).2]; exact hCurSz,
          by simp [setAt]; rw [(hMono1.1 _ hRtV).2, (hMono1.1 _ hCurV).2]; exact hSpine,
          by simp [setAt]; exact hArgs1, hArgsCl,
          fun _ => by
            simp only [setAt, beq_self_eq_true, show (3 == 10) = false by decide,
              show (3 == 14) = false by decide, Bool.false_eq_true, ↓reduceIte]
            exact ⟨(hMono1.1 _ hHit1.1).1,
              by rw [(hMono1.1 _ hHit1.1).2]; exact hHit1.2.1,
              by rw [(hMono1.1 _ hCurV).2, (hMono1.1 _ hHit1.1).2]; exact hHit1.2.2⟩⟩
      · intro hHitEq
        have hEq0 : tyHit = 0 := by
          simp only [setAt, beq_self_eq_true, ↓reduceIte] at hHitEq
          exact beq_iff_eq.mp (by simpa using hHitEq)
        exact pwpn_nil (pwpn_nil (hAfterCache _ (by simp [setAt, hL0]) (by simp [setAt, hL1]) (by simp [setAt, hL2])
          (by simp [setAt]) (by simp [setAt]) (by simp [setAt, hEq0])))
    · intro _
      exact pwpn_nil (hAfterCache _ hL0 hL1 hL2 rfl rfl hL10)

end Proofs.InferAppBinder
