import Proofs.InferAppBinder.AppSpineLoops

/-!
  `Proofs.InferAppBinder.AppRevLoop` — Real-Bytecode `PWP` Proof for the
  In-Place Reversal Loop of `$chk_infer_app` (func 234, lines 154–166).
-/

namespace Proofs.InferAppBinder

open Wasm Wasm.Hoare Wasm.VCG Spec Generated.All Generated.Vertical
open Proofs.VerticalCore Proofs.SubstRec

/-- Exact in-place reversal `ifElse` block of `$chk_infer_app` (lines 154–166). -/
def chkInferAppRevInstrs : List Instr :=
  [.localGet 4, .i32Const 1, .i32GtU,
   .ifElse .empty
     [.localGet 2, .localSet 7,
      .globalGet 10, .i32Const 4, .i32Sub, .localSet 8,
      .block .empty
        [.loop .empty
          [.localGet 7, .localGet 8, .i32GeU, .brIf 1,
           .localGet 7, .i32Load 2 0, .localSet 9,
           .localGet 7, .localGet 8, .i32Load 2 0, .i32Store 2 0,
           .localGet 8, .localGet 9, .i32Store 2 0,
           .localGet 7, .i32Const 4, .i32Add, .localSet 7,
           .localGet 8, .i32Const 4, .i32Sub, .localSet 8,
           .br 0]]] []]

/-- Reversal loop invariant on `[spArgs, spArgs + argc * 4)`. -/
def AppRevInv {env : ModuleEnv} {envV : VEnv} {lctx : VLctx}
    (O : AppOps env envV lctx) {mA gA} (AA : ArenaValid mA gA envV lctx)
    (origRoot spBase curRoot spArgs cur argc fTy : UInt32)
    (frames : List AppFrame) (argsRev : List VExpr)
    (hLen : argsRev.length = argc.toNat) : StatePred := fun s =>
  s.stack = [] ∧
  s.locals 0 = curRoot ∧ s.locals 1 = spBase ∧ s.locals 2 = spArgs ∧
  s.locals 3 = cur ∧ s.locals 4 = argc ∧ s.locals 10 = fTy ∧
  s.globals 6 = gA 6 ∧ s.globals 41 = 0 ∧
  0x3B000000 ≤ spArgs.toNat ∧
  spArgs.toNat + argc.toNat * 4 ≤ 0x3C000000 ∧
  s.globals 10 = spArgs + (argc <<< ((2 : UInt32) &&& 31)) ∧
  1 < argc.toNat ∧
  ∃ (A : ArenaValid s.mem s.globals envV lctx) (step : Nat),
    ArenaMono AA A ∧ O.inv A ∧
    FramesValid A origRoot spBase frames spArgs curRoot ∧
    2 * step ≤ argc.toNat ∧
    s.locals 7 = spArgs + UInt32.ofNat (step * 4) ∧
    s.locals 8 = spArgs + UInt32.ofNat ((argc.toNat - 1 - step) * 4) ∧
    ∀ k (hk : k < argc.toNat),
      let v := s.mem.read32 (spArgs + UInt32.ofNat (k * 4))
      A.exprValid v ∧
      A.denoteExpr v =
        if k < step ∨ argc.toNat - step ≤ k
        then argsRev[argc.toNat - 1 - k]'(by omega)
        else argsRev[k]'(by omega)

/-- Real-bytecode `PWP` for `chkInferAppRevInstrs` (lines 154–166 of `spec_234`). -/
theorem chk_infer_app_rev_pwp {env : ModuleEnv} {envV : VEnv} {lctx : VLctx}
    (O : AppOps env envV lctx) {m0 g0} (A0 : ArenaValid m0 g0 envV lctx)
    {origRoot spBase curRoot spArgs : UInt32} {frames : List AppFrame} {s0 : ByteState}
    {is : List Instr} {Q : CtrlPred}
    (hPre : AppSpinePost O A0 origRoot spBase curRoot spArgs frames s0)
    (hCont : ∀ s1,
      s1.stack = [] ∧
      s1.locals 0 = curRoot ∧ s1.locals 1 = spBase ∧ s1.locals 2 = spArgs ∧
      s1.locals 3 = s0.locals 3 ∧ s1.locals 4 = s0.locals 4 ∧ s1.locals 10 = s0.locals 10 ∧
      s1.globals 6 = g0 6 ∧ s1.globals 41 = 0 ∧
      0x3B000000 ≤ spArgs.toNat ∧
      spArgs.toNat + (s1.locals 4).toNat * 4 ≤ 0x3C000000 ∧
      s1.globals 10 = spArgs + (s1.locals 4 <<< ((2 : UInt32) &&& 31)) ∧
      (∃ (A : ArenaValid s1.mem s1.globals envV lctx) (args : List VExpr),
        ArenaMono A0 A ∧ O.inv A ∧
        FramesValid A origRoot spBase frames spArgs curRoot ∧
        A.exprValid curRoot ∧ A.exprValid (s1.locals 3) ∧
        (A.denoteExpr (s1.locals 3)).looseBVarRange = 0 ∧
        sizeOf (A.denoteExpr (s1.locals 3)) < 2 ^ 31 ∧
        mkAppSpine (A.denoteExpr (s1.locals 3)) args = A.denoteExpr curRoot ∧
        ArgsValid A spArgs (s1.locals 4).toNat args ∧
        (∀ x ∈ args, x.looseBVarRange = 0) ∧
        (s1.locals 10 ≠ 0 →
          A.exprValid (s1.locals 10) ∧
          sizeOf (A.denoteExpr (s1.locals 10)) < 2 ^ 31 ∧
          HasType envV lctx (A.denoteExpr (s1.locals 3)) (A.denoteExpr (s1.locals 10)))) →
      PWP env is s1 Q) :
    PWP env (chkInferAppRevInstrs ++ is) s0 Q := by
  cases s0 with | mk locals globals mem stack =>
  dsimp only [AppSpinePost] at hPre
  rcases hPre with ⟨hSt, hL0, hL1, hL2, hG6, hG41, hSpLo, hSpHi, hG10,
    A, argsRev, hMono, hInv, hFr, hRtV, hCurV, hCurCl, hCurSz, hSpine, hArgs, hArgsCl, hHit⟩
  subst hSt
  unfold chkInferAppRevInstrs; simp only [List.cons_append, List.nil_append]
  apply pwp_localGet; apply pwp_i32Const; apply pwp_i32GtU
  apply pwp_ifElse
  · -- `argc > 1`: run in-place reversal loop
    intro hGt1
    have hGt1N : 1 < (locals 4).toNat := by
      simp only [boolToU32] at hGt1
      by_cases h : locals 4 > 1
      · exact UInt32.lt_iff_toNat_lt.mp h
      · simp [h] at hGt1
    apply pwp_localGet; apply pwp_localSet
    apply pwp_globalGet; apply pwp_i32Const; apply pwp_i32Sub; apply pwp_localSet
    have hSub4 : globals 10 - 4 = spArgs + UInt32.ofNat (((locals 4).toNat - 1 - 0) * 4) := by
      have hG10N : (globals 10).toNat = spArgs.toNat + (locals 4).toNat * 4 := by
        rw [hG10]; exact wsB_shl2_toNat hSpHi
      apply u32_eq_of_toNat
      rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by have : (4 : UInt32).toNat = 4 := rfl; omega)),
        UInt32.toNat_add, ofNat_toNat_lt (by omega), hG10N]
      have : (4 : UInt32).toNat = 4 := rfl; omega
    let RInv := AppRevInv O A origRoot spBase curRoot spArgs (locals 3) (locals 4) (locals 10)
      frames argsRev hArgs.1
    have hRInit : RInv ⟨setAt (setAt locals 7 (locals 2)) 8 (globals 10 - 4), globals, mem, []⟩ := by
      refine ⟨rfl, by simp [setAt, hL0], by simp [setAt, hL1], by simp [setAt, hL2],
        by simp [setAt], by simp [setAt], by simp [setAt], rfl, hG41, hSpLo, hSpHi, hG10,
        hGt1N, A, 0, ArenaMono.refl A, hInv, hFr, by omega,
        by simp [setAt, hL2], by simp [setAt, hSub4], fun k hk => ?_⟩
      have hCond : ¬ (k < 0 ∨ (locals 4).toNat - 0 ≤ k) := by omega
      simp only [hCond, ↓reduceIte]
      have hLen := hArgs.1
      exact hArgs.2.2.2 k (by omega)
    apply pwp_block
    refine pwp_loop RInv hRInit ?_
    intro s hRI
    cases s with | mk locR globR memR stkR =>
    dsimp only [RInv, AppRevInv] at hRI
    rcases hRI with ⟨hStR, hL0R, hL1R, hL2R, hL3R, hL4R, hL10R, hG6R, hG41R, hSpLoR, hSpHiR, hG10R,
      hGt1R, AR, step, hMonoR, hInvR, hFrR, h2Step, hL7, hL8, hSlots⟩
    subst hStR
    have hL7N : (locR 7).toNat = spArgs.toNat + step * 4 := by
      rw [hL7, UInt32.toNat_add, ofNat_toNat_lt (by omega)]; omega
    have hL8N : (locR 8).toNat = spArgs.toNat + ((locals 4).toNat - 1 - step) * 4 := by
      rw [hL8, UInt32.toNat_add, ofNat_toNat_lt (by omega)]; omega
    apply pwp_localGet; apply pwp_localGet; apply pwp_i32GeU
    apply pwp_brIf
    · -- Exit loop: `loc 7 >= loc 8`, so `step >= n - 1 - step` -> every slot holds `argsRev.reverse`!
      intro hGe
      have hGeN : (locR 8).toNat ≤ (locR 7).toNat := by
        simp only [boolToU32] at hGe
        by_cases h : locR 7 ≥ locR 8
        · exact UInt32.le_iff_toNat_le.mp h
        · simp [h] at hGe
      have hArgsFinal : ArgsValid AR spArgs (locals 4).toNat argsRev.reverse := by
        have hLen := hArgs.1
        refine ⟨by simp [hLen], by omega, by unfold Kernel.memSizeBytes; omega, fun k hk => ?_⟩
        have hkN : k < (locals 4).toNat := by simp [hLen] at hk; exact hk
        have ⟨hv, hd⟩ := hSlots k hkN
        have hRevGet : argsRev.reverse[k]'hk = argsRev[(locals 4).toNat - 1 - k]'(by omega) := by
          simp [List.getElem_reverse, hLen]
        rw [hRevGet]
        refine ⟨hv, ?_⟩
        rw [hd]
        by_cases hc : k < step ∨ (locals 4).toNat - step ≤ k
        · simp only [hc, ↓reduceIte]
        · simp only [hc, ↓reduceIte]
          congr 1; omega
      exact pwp_nil (hCont _ ⟨rfl, hL0R, hL1R, hL2R, hL3R, hL4R, hL10R, hG6R.trans hG6, hG41R, hSpLoR,
        by dsimp only; rw [hL4R]; exact hSpHiR, by dsimp only; rw [hL4R]; exact hG10R,
        AR, argsRev.reverse, ArenaMono.trans hMono hMonoR, hInvR, hFrR,
        (hMonoR.1 _ hRtV).1, by dsimp only; rw [hL3R]; exact (hMonoR.1 _ hCurV).1,
        by dsimp only; rw [hL3R, (hMonoR.1 _ hCurV).2]; exact hCurCl,
        by dsimp only; rw [hL3R, (hMonoR.1 _ hCurV).2]; exact hCurSz,
        by dsimp only; rw [hL3R, (hMonoR.1 _ hCurV).2, (hMonoR.1 _ hRtV).2]; exact hSpine,
        by dsimp only; rw [hL4R]; exact hArgsFinal,
        fun x hx => hArgsCl x (List.mem_reverse.mp hx),
        fun h10 => by
          dsimp only at h10 ⊢
          rw [hL10R] at h10 ⊢
          have ⟨h10V, h10Sz, h10Ty⟩ := hHit h10
          rw [hL3R, (hMonoR.1 _ hCurV).2, (hMonoR.1 _ h10V).2]
          exact ⟨(hMonoR.1 _ h10V).1, h10Sz, h10Ty⟩⟩)
    · -- Loop body: `loc 7 < loc 8`, swap `memR[loc 7]` and `memR[loc 8]`, advance pointers!
      intro hLt
      have hLtN : (locR 7).toNat < (locR 8).toNat := by
        simp only [boolToU32] at hLt
        by_cases h : locR 7 ≥ locR 8
        · simp [h] at hLt
        · have : ¬ ((locR 8).toNat ≤ (locR 7).toNat) := fun h' => h (UInt32.le_iff_toNat_le.mpr h')
          omega
      have hStepLt : step < (locals 4).toNat - 1 - step := by omega
      apply pwp_localGet; apply pwp_i32Load
      intro a7 he7 _; rw [effectiveAddr_zero] at he7; cases he7
      apply pwp_localSet
      apply pwp_localGet; apply pwp_localGet
      simp only [setAt, show (7 == 9) = false by decide, show (8 == 9) = false by decide,
        Bool.false_eq_true, ↓reduceIte]
      apply pwp_i32Load
      intro a8 he8 _; rw [effectiveAddr_zero] at he8; cases he8
      apply pwp_i32Store
      intro a7' he7' hBnd7; rw [effectiveAddr_zero] at he7'; cases he7'
      let m1 := write32Raw memR (locR 7) (memR.read32 (locR 8))
      have hSt1 : memR.store32 (locR 7) (memR.read32 (locR 8)) = some m1 :=
        store32_eq_some_write32Raw hBnd7
      apply pwp_localGet; apply pwp_localGet
      simp only [setAt, show (8 == 9) = false by decide, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
      apply pwp_i32Store
      intro a8' he8' hBnd8; rw [effectiveAddr_zero] at he8'; cases he8'
      let m2 := write32Raw m1 (locR 8) (memR.read32 (locR 7))
      have hSt2 : m1.store32 (locR 8) (memR.read32 (locR 7)) = some m2 :=
        store32_eq_some_write32Raw hBnd8
      apply pwp_localGet; apply pwp_i32Const; apply pwp_i32Add; apply pwp_localSet
      apply pwp_localGet; apply pwp_i32Const; apply pwp_i32Sub; apply pwp_localSet
      apply pwp_br
      -- Lift `ArenaValid` across the two Work Stack B stores (`m1`, `m2`)
      have hSz2 : m2.sizeBytes = memR.sizeBytes :=
        (ByteMem.store32_sizeBytes hSt2).trans (ByteMem.store32_sizeBytes hSt1)
      have hMemOut2 : ∀ x : UInt32, (x.toNat < 0x3B000000 ∨ 0x3C000000 ≤ x.toNat) →
          m2.read8 x = memR.read8 x := fun x hx =>
        (ByteMem.read8_store32_disjoint hSt2 (by omega) (by omega)).trans
          (ByteMem.read8_store32_disjoint hSt1 (by omega) (by omega))
      let AR2 : ArenaValid m2 globR envV lctx :=
        ArenaValid.of_workStackB_mod AR hSz2 (fun _ _ => rfl) hMemOut2
      have hMono2 : ArenaMono AR AR2 := ⟨fun _ hv => ⟨hv, rfl⟩, fun _ hv => ⟨hv, rfl⟩⟩
      have hInv2 : O.inv AR2 := O.inv_wsB AR hSz2 (fun _ _ => rfl) hMemOut2 hInvR
      have hSliceFr2 : memSliceAgree memR m2 spBase.toNat spArgs.toNat := fun x hx1 hx2 =>
        (ByteMem.read8_store32_disjoint hSt2 (by omega) (by omega)).trans
          (ByteMem.read8_store32_disjoint hSt1 (by omega) (by omega))
      have hFr2 : FramesValid AR2 origRoot spBase frames spArgs curRoot :=
        hFrR.of_mono_slice hMono2 hSliceFr2
      have hNext7 : locR 7 + 4 = spArgs + UInt32.ofNat ((step + 1) * 4) := by
        apply u32_eq_of_toNat
        rw [UInt32.toNat_add, hL7N, UInt32.toNat_add, ofNat_toNat_lt (by omega)]
        have : (4 : UInt32).toNat = 4 := rfl; rw [this]; omega
      have hNext8 : locR 8 - 4 = spArgs + UInt32.ofNat (((locals 4).toNat - 1 - (step + 1)) * 4) := by
        apply u32_eq_of_toNat
        rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by have : (4 : UInt32).toNat = 4 := rfl; omega)),
          hL8N, UInt32.toNat_add, ofNat_toNat_lt (by omega)]
        have : (4 : UInt32).toNat = 4 := rfl; rw [this]; omega
      refine ⟨rfl, by simp [setAt, hL0R], by simp [setAt, hL1R], by simp [setAt, hL2R],
        by simp [setAt, hL3R], by simp [setAt, hL4R], by simp [setAt, hL10R],
        hG6R, hG41R, hSpLoR, hSpHiR, hG10R, hGt1R, AR2, step + 1,
        ArenaMono.trans hMonoR hMono2, hInv2, hFr2, by omega,
        by simp [setAt, hNext7], by simp [setAt, hNext8], fun k hk => ?_⟩
      have hSlotK : (spArgs + UInt32.ofNat (k * 4)).toNat = spArgs.toNat + k * 4 := by
        rw [UInt32.toNat_add, ofNat_toNat_lt (by omega)]; omega
      by_cases hkStep : k = step
      · subst hkStep
        have hEq7 : spArgs + UInt32.ofNat (k * 4) = locR 7 := hL7.symm
        have hRd2 : m2.read32 (locR 7) = memR.read32 (locR 8) :=
          (ByteMem.read32_store32_disjoint hSt2 (by omega) (by omega) (by omega)).trans
            (ByteMem.read32_store32_same hSt1 (by omega))
        rw [hEq7, hRd2]
        have ⟨hv8, hd8⟩ := hSlots ((locals 4).toNat - 1 - k) (by omega)
        rw [← hL8] at hv8 hd8
        have hNotOld : ¬ ((locals 4).toNat - 1 - k < k ∨ (locals 4).toNat - k ≤ (locals 4).toNat - 1 - k) := by omega
        have hInNew : k < k + 1 ∨ (locals 4).toNat - (k + 1) ≤ k := Or.inl (by omega)
        simp only [hNotOld, hInNew, ↓reduceIte] at hd8 ⊢
        exact ⟨(hMono2.1 _ hv8).1, (hMono2.1 _ hv8).2.trans hd8⟩
      · by_cases hkHi : k = (locals 4).toNat - 1 - step
        · subst hkHi
          have hEq8 : spArgs + UInt32.ofNat (((locals 4).toNat - 1 - step) * 4) = locR 8 := hL8.symm
          rw [hEq8, ByteMem.read32_store32_same hSt2 (by omega)]
          have ⟨hv7, hd7⟩ := hSlots step (by omega)
          rw [← hL7] at hv7 hd7
          have hNotOld : ¬ (step < step ∨ (locals 4).toNat - step ≤ step) := by omega
          have hInNew : (locals 4).toNat - 1 - step < step + 1 ∨
              (locals 4).toNat - (step + 1) ≤ (locals 4).toNat - 1 - step := Or.inr (by omega)
          simp only [hNotOld, hInNew, ↓reduceIte] at hd7 ⊢
          exact ⟨(hMono2.1 _ hv7).1, ((hMono2.1 _ hv7).2.trans hd7).trans (by congr 1; omega)⟩
        · have hRd2 : m2.read32 (spArgs + UInt32.ofNat (k * 4)) =
              memR.read32 (spArgs + UInt32.ofNat (k * 4)) :=
            (ByteMem.read32_store32_disjoint hSt2 (by omega) (by omega) (by omega)).trans
              (ByteMem.read32_store32_disjoint hSt1 (by omega) (by omega) (by omega))
          rw [hRd2]
          have ⟨hvk, hdk⟩ := hSlots k hk
          have hIff : (k < step + 1 ∨ (locals 4).toNat - (step + 1) ≤ k) ↔
              (k < step ∨ (locals 4).toNat - step ≤ k) := by omega
          simp only [hIff]
          exact ⟨(hMono2.1 _ hvk).1, (hMono2.1 _ hvk).2.trans hdk⟩
  · -- `argc ≤ 1`: `argsRev.reverse = argsRev`!
    intro hLe1
    apply pwp_nil
    have hLe1N : (locals 4).toNat ≤ 1 := by
      simp only [boolToU32] at hLe1
      by_cases h : locals 4 > 1
      · simp [h] at hLe1
      · have : ¬ (1 < (locals 4).toNat) := fun h' => h (UInt32.lt_iff_toNat_lt.mpr h')
        omega
    have hRevEq : argsRev.reverse = argsRev := by
      cases argsRev with
      | nil => rfl
      | cons a tl =>
        cases tl with
        | nil => rfl
        | cons b tl' => have hlen := hArgs.1; simp at hlen; omega
    exact hCont _ ⟨rfl, hL0, hL1, hL2, rfl, rfl, rfl, hG6, hG41, hSpLo, hSpHi, hG10,
      A, argsRev.reverse, hMono, hInv, hFr, hRtV, hCurV, hCurCl, hCurSz, hSpine,
      by rw [hRevEq]; exact hArgs,
      fun x hx => hArgsCl x (List.mem_reverse.mp hx), hHit⟩

end Proofs.InferAppBinder
