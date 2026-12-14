import Proofs.VerifyProfile.AuxAddDeclHeader

/-!
  `Proofs.VerifyProfile.AuxAddDeclVerify` — Wave 28 Track A1:
  Phase 2 (`$chk_add_decl` typing) directly on real **`GeneratedVerify.verifyKernelEnv`**
  using the closed 16/16 `VerifyKnotState` (**ZERO `IsMonoF3Expr`** restriction!).
-/

namespace Proofs.VerifyProfile

open Wasm Wasm.Hoare Kernel Spec Generated.All Generated.Vertical Generated.Decoded
open Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf Proofs.VerticalMid
open VerticalSoundness Proofs.VerticalF2 Proofs.VerticalF2Entry VerticalSoundnessF2
open Proofs.VerticalF3 VerticalSoundnessF3 Proofs.CoreDttSound
open Proofs.InferAppBinder (ArenaMono decode_spec_226 decode_spec_235 decode_spec_237)

private theorem v_knotFrame_to_declMonoInv {m0 m1 m2 : ByteMem} {g0 g1 g2 : Nat → UInt32} {env : VEnv}
    {A1 : ArenaValid m1 g1 env []} {A2 : ArenaValid m2 g2 env []}
    (hI : DeclMonoInv m0 g0 A1) (hF : KnotFrame A1 A2) : DeclMonoInv m0 g0 A2 :=
  ⟨hF.2.2.1.trans hI.1, hF.2.2.2.2.2.1.trans hI.2.1,
   memAgreeOn_trans hI.2.2.1 hF.2.2.2.2.2.2.2.1,
   memAgreeOn_trans hI.2.2.2.1 hF.2.2.2.2.2.2.2.2.1,
   hF.2.2.2.2.2.2.2.2.2.2 hI.2.2.2.2⟩

private theorem eval_chk_check_type_verify {env : VEnv} {Inv : KnotInv env} {m0 : ByteMem} {g0 : Nat → UInt32}
    (hKnot : ∀ n, VerifyKnotState env Inv n)
    (hInvOfDecl : ∀ {m1 g1} (A1 : ArenaValid m1 g1 env []), DeclMonoInv m0 g0 A1 → Inv A1)
    {f : Nat} {m : ByteMem} {g : Nat → UInt32} (A : ArenaValid m g env []) (hInv : DeclMonoInv m0 g0 A)
    {valE typeE res : UInt32} {rest : List Instr} {cc : Control} {st' : ByteState}
    (hvV : A.exprValid valE) (hvReady : InferReady g (A.denoteExpr valE)) (htV : A.exprValid typeE)
    (htSort : ∃ u : VLevel, Spec.HasType env [] (A.denoteExpr typeE) (.sort u))
    (hnotPair : (A.denoteExpr valE).tag ≠ 5 ∨ (A.denoteExpr typeE).tag ≠ 6)
    (hev : byteEvalInstrs GeneratedVerify.verifyKernelEnv f (chkCheckTypePrefix ++ rest)
      ⟨initLocals [valE, typeE], g, m, []⟩ = .ok cc st')
    (hresNe0 : res ≠ 0) (htake : takeResults 1 st'.stack = some [res]) :
    (∃ A' : ArenaValid st'.mem st'.globals env [], ArenaMono A A' ∧ DeclMonoInv m0 g0 A') ∧
    Spec.HasType env [] (A.denoteExpr valE) (A.denoteExpr typeE) := by
  unfold chkCheckTypePrefix at hev; simp only [List.cons_append] at hev
  have hl0 : initLocals [valE, typeE] 0 = valE := rfl; have hl1 : initLocals [valE, typeE] 1 = typeE := rfl
  obtain ⟨_, _, hev⟩ := step_localGet hev; rw [hl0] at hev
  obtain ⟨_, _, hev⟩ := step_localGet hev; rw [hl1] at hev
  obtain ⟨_, _, args1, _, _, _, _, _, _, hp1, _, hc1, ht1, hev⟩ := step_call v_sub_238 decode_chk_count_lam_forall hev
  simp only [popArgs] at hp1; obtain ⟨hargs1, hcs1⟩ := Prod.mk.inj (Option.some.inj hp1)
  rw [← hargs1] at hc1; rw [← hcs1] at hev; simp only [List.nil_append, List.cons_append] at hc1
  obtain ⟨_, hstk1, hg1, hm1⟩ := eval_chk_count_lam_forall_zero v_sub_206 A hvV htV hnotPair hc1
  rw [hstk1] at ht1; simp only [takeResults] at ht1; cases ht1; rw [hg1, hm1] at hev; dsimp only at hev
  obtain ⟨_, _, hev⟩ := step_localSet hev; obtain ⟨_, _, hev⟩ := step_localGet hev
  simp only [setAt, beq_self_eq_true, ↓reduceIte] at hev; obtain ⟨_, _, hev⟩ := step_i32Eqz hev
  obtain ⟨_, _, _, _, _, _, hth, hrest⟩ := step_ifElse_true (by decide) hev
  obtain ⟨_, _, hth⟩ := step_localGet hth
  simp only [setAt, beq_iff_eq, show (0 : Nat) ≠ 7 by decide, ↓reduceIte] at hth; rw [hl0] at hth
  obtain ⟨fcI, _, _, _, resI, _, ccI, _, _, hpI, hccI, hcI, htI, hth⟩ := step_call v_h244 Proofs.KernelWitness.dec_244 hth
  cases hpI; simp only [List.nil_append] at hcI
  obtain ⟨ty0, rfl⟩ := takeResults_one_eq_some htI
  obtain ⟨_, _, hth⟩ := step_localSet hth; obtain ⟨_, _, hth⟩ := step_localGet hth
  simp only [setAt, beq_self_eq_true, ↓reduceIte] at hth; obtain ⟨_, _, hth⟩ := step_i32Eqz hth
  by_cases hty0 : ty0 = 0
  · subst hty0
    obtain ⟨hc1, hs1⟩ := ifElse_ret0_inner (by decide) hth
    obtain ⟨_, rfl⟩ := ifElse_ret_cont hc1 hrest
    rw [hs1] at htake; exact absurd (by simpa [takeResults] using htake : (0 : UInt32) = res).symm hresNe0
  · obtain ⟨_, _, hth⟩ := step_ifElse_false_empty (by rw [beq_false_of_ne hty0]; decide) hth
    obtain ⟨AI, hFI, _, htyV, hTyp⟩ :=
      (hKnot fcI).inferType A (hInvOfDecl A hInv) valE hvV (inferReady_to0 hvReady) _ Proofs.KernelWitness.dec_244 fcI (Nat.le_refl _) ccI resI hcI hccI ty0 htI hty0
    have hInvI := v_knotFrame_to_declMonoInv hInv hFI
    obtain ⟨_, _, hth⟩ := step_localGet hth; simp only [setAt, beq_self_eq_true, ↓reduceIte] at hth
    obtain ⟨_, _, hth⟩ := step_localGet hth
    simp only [setAt, beq_iff_eq, show (1 : Nat) ≠ 13 by decide, show (1 : Nat) ≠ 7 by decide, ↓reduceIte] at hth; rw [hl1] at hth
    obtain ⟨fcD, _, argsD, _, resStD, _, ccD, _, _, hpD, hccD, hcD, htD, hth⟩ := step_call v_h237 decode_spec_237 hth
    simp only [popArgs] at hpD; obtain ⟨hargsD, hcsD⟩ := Prod.mk.inj (Option.some.inj hpD)
    rw [← hargsD] at hcD; rw [← hcsD] at hth; obtain ⟨rD, rfl⟩ := takeResults_one_eq_some htD
    obtain ⟨rfl, rfl⟩ := step_ret hth
    obtain ⟨_, rfl⟩ := ifElse_ret_cont rfl hrest
    have hrEq : rD = res := by simpa [takeResults] using htake
    subst hrEq; simp only [List.nil_append, List.cons_append] at hcD
    obtain ⟨htVI, htDI⟩ := hFI.1.1 typeE htV
    obtain ⟨AD, hFD, _, hDeq⟩ :=
      (hKnot fcD).reqDefEqTy AI (hInvOfDecl AI hInvI) ty0 typeE htyV htVI fcD (Nat.le_refl _) ccD resStD hcD hccD rD htD hresNe0
    rw [htDI] at hDeq; obtain ⟨u, hSort⟩ := htSort
    exact ⟨⟨AD, ArenaMono.trans hFI.1 hFD.1, v_knotFrame_to_declMonoInv hInvI hFD⟩, Spec.HasType.conv hTyp hDeq hSort⟩

private theorem chk_verify_decl_pair_verify {env : VEnv} {Inv : KnotInv env} {m0 : ByteMem} {g0 : Nat → UInt32}
    (hKnot : ∀ n, VerifyKnotState env Inv n)
    (hInvOfDecl : ∀ {m1 g1} (A1 : ArenaValid m1 g1 env []), DeclMonoInv m0 g0 A1 → Inv A1)
    {f : Nat} {m : ByteMem} {g : Nat → UInt32} (A : ArenaValid m g env []) (hInv : DeclMonoInv m0 g0 A)
    {valE typeE reqProp res : UInt32} {rest : List Instr} {cc : Control} {st' : ByteState}
    (htV : A.exprValid typeE) (htReady : InferReady g (A.denoteExpr typeE))
    (hvV : A.exprValid valE) (hvReady : InferReady g (A.denoteExpr valE))
    (hnotPair : (A.denoteExpr valE).tag ≠ 5 ∨ (A.denoteExpr typeE).tag ≠ 6)
    (hev : byteEvalInstrs GeneratedVerify.verifyKernelEnv f (chkVerifyDeclPairPrefix ++ rest)
      ⟨initLocals [valE, typeE, reqProp], g, m, []⟩ = .ok cc st')
    (hresNe0 : res ≠ 0) (htake : takeResults 1 st'.stack = some [res]) :
    (∃ A' : ArenaValid st'.mem st'.globals env [], ArenaMono A A' ∧ DeclMonoInv m0 g0 A') ∧
    (∃ u : VLevel, Spec.HasType env [] (A.denoteExpr typeE) (.sort u) ∧ (reqProp = 1 → u = .zero)) ∧
    Spec.HasType env [] (A.denoteExpr valE) (A.denoteExpr typeE) := by
  unfold chkVerifyDeclPairPrefix at hev; simp only [List.cons_append] at hev
  have hl0 : initLocals [valE, typeE, reqProp] 0 = valE := rfl
  have hl1 : initLocals [valE, typeE, reqProp] 1 = typeE := rfl
  have hl2 : initLocals [valE, typeE, reqProp] 2 = reqProp := rfl
  obtain ⟨_, _, hev⟩ := step_localGet hev; rw [hl0] at hev
  obtain ⟨_, _, hev⟩ := step_localGet hev; rw [hl1] at hev
  obtain ⟨_, _, args1, _, _, _, _, _, _, hp1, _, hc1, ht1, hev⟩ := step_call v_sub_238 decode_chk_count_lam_forall hev
  simp only [popArgs] at hp1; obtain ⟨hargs1, hcs1⟩ := Prod.mk.inj (Option.some.inj hp1)
  rw [← hargs1] at hc1; rw [← hcs1] at hev; simp only [List.nil_append, List.cons_append] at hc1
  obtain ⟨_, hstk1, hg1, hm1⟩ := eval_chk_count_lam_forall_zero v_sub_206 A hvV htV hnotPair hc1
  rw [hstk1] at ht1; simp only [takeResults] at ht1; cases ht1; rw [hg1, hm1] at hev; dsimp only at hev
  obtain ⟨_, _, hev⟩ := step_localSet hev; obtain ⟨_, _, hev⟩ := step_localGet hev
  simp only [setAt, beq_self_eq_true, ↓reduceIte] at hev; obtain ⟨_, _, hev⟩ := step_i32Eqz hev
  obtain ⟨_, _, _, _, _, _, hth, hrest⟩ := step_ifElse_true (by decide) hev
  obtain ⟨_, _, hth⟩ := step_localGet hth
  simp only [setAt, beq_iff_eq, show (1 : Nat) ≠ 8 by decide, ↓reduceIte] at hth; rw [hl1] at hth
  obtain ⟨fcS, _, _, _, resS, _, ccS, _, _, hpS, hccS, hcS, htS, hth⟩ := step_call v_h235 decode_spec_235 hth
  cases hpS; simp only [List.nil_append] at hcS
  obtain ⟨lvl, rfl⟩ := takeResults_one_eq_some htS
  obtain ⟨_, _, hth⟩ := step_localSet hth; obtain ⟨_, _, hth⟩ := step_localGet hth
  simp only [setAt, beq_self_eq_true, ↓reduceIte] at hth; obtain ⟨_, _, hth⟩ := step_i32Const hth; obtain ⟨_, _, hth⟩ := step_i32LtS hth
  by_cases hneg : toInt32 lvl < 0
  · have hltT : (boolToU32 (decide (toInt32 lvl < toInt32 (0 : UInt32))) != 0) = true := by
      have hz : toInt32 (0 : UInt32) = 0 := rfl; simp [hz, hneg, boolToU32]
    obtain ⟨hc1, hs1⟩ := ifElse_ret0_inner hltT hth
    obtain ⟨_, rfl⟩ := ifElse_ret_cont hc1 hrest
    rw [hs1] at htake; exact absurd (by simpa [takeResults] using htake : (0 : UInt32) = res).symm hresNe0
  · have hlvlNe : lvl ≠ 4294967295 := by intro heq; subst heq; exact hneg (by decide)
    have hltF : (boolToU32 (decide (toInt32 lvl < toInt32 (0 : UInt32))) != 0) = false := by
      have hz : toInt32 (0 : UInt32) = 0 := rfl; simp [hz, hneg, boolToU32]
    obtain ⟨_, _, hth⟩ := step_ifElse_false_empty hltF hth
    obtain ⟨AS, hFS, _, hlvlV, hTySort⟩ :=
      (hKnot fcS).inferSort A (hInvOfDecl A hInv) typeE htV htReady fcS (Nat.le_refl _) ccS resS hcS hccS lvl htS hlvlNe
    have hInvS := v_knotFrame_to_declMonoInv hInv hFS
    obtain ⟨_, _, hth⟩ := step_localGet hth
    simp only [setAt, beq_iff_eq, show (2 : Nat) ≠ 13 by decide, show (2 : Nat) ≠ 8 by decide, ↓reduceIte] at hth; rw [hl2] at hth
    obtain ⟨_, _, hth⟩ := step_localGet hth; simp only [setAt, beq_self_eq_true, ↓reduceIte] at hth
    have hdecZ : Decode.decodeBody rawBody_level_is_zero = some ⟨0, [.localGet 0, .i32Eqz]⟩ := rfl
    obtain ⟨_, _, _, _, _, _, _, _, _, hpZ, _, hcZ, htZ, hth⟩ := step_call v_sub_32 hdecZ hth
    simp only [popArgs] at hpZ; cases hpZ; simp only [List.nil_append] at hcZ
    obtain ⟨_, _, hcZ⟩ := step_localGet hcZ; obtain ⟨_, _, hcZ⟩ := step_i32Eqz hcZ; obtain ⟨_, rfl⟩ := step_nil hcZ
    have hzl0 : initLocals [lvl] 0 = lvl := rfl
    rw [hzl0] at htZ; simp only [takeResults] at htZ; cases htZ
    obtain ⟨_, _, hth⟩ := step_i32Eqz hth; obtain ⟨_, _, hth⟩ := step_i32And hth
    have hcondNotTrue : ((reqProp &&& boolToU32 (boolToU32 (lvl == 0) == 0)) != 0) = true → False := by
      intro hcond
      obtain ⟨_, _, _, _, _, _, hthE, hrestE⟩ := step_ifElse_true hcond hth
      obtain ⟨_, _, hthE⟩ := step_i32Const hthE; obtain ⟨_, _, hthE⟩ := step_localGet hthE; obtain ⟨_, _, hthE⟩ := step_localGet hthE
      obtain ⟨_, _, _, _, _, _, _, _, _, hpE, _, _, htE, hthE⟩ := step_call v_sub_4 decode_set_error hthE
      simp only [popArgs] at hpE; obtain ⟨_, hcsE⟩ := Prod.mk.inj (Option.some.inj hpE)
      rw [← hcsE] at hthE; simp only [takeResults] at htE; cases htE
      obtain ⟨_, _, hthE⟩ := step_i32Const hthE; obtain ⟨rfl, rfl⟩ := step_ret hthE
      obtain ⟨hc1, rfl⟩ := ifElse_ret_cont rfl hrestE
      obtain ⟨_, rfl⟩ := ifElse_ret_cont hc1 hrest
      exact hresNe0 (by simpa [takeResults] using htake : (0 : UInt32) = res).symm
    have hpropOk : reqProp = 1 → lvl = 0 := fun hreq => Decidable.byContradiction fun hne0 =>
      hcondNotTrue (by rw [hreq, beq_false_of_ne hne0]; decide)
    have hcondF : ((reqProp &&& boolToU32 (boolToU32 (lvl == 0) == 0)) != 0) = false :=
      Bool.eq_false_iff.mpr hcondNotTrue
    obtain ⟨_, _, hth⟩ := step_ifElse_false_empty hcondF hth
    obtain ⟨_, _, hth⟩ := step_localGet hth
    simp only [setAt, beq_iff_eq, show (0 : Nat) ≠ 13 by decide, show (0 : Nat) ≠ 8 by decide, ↓reduceIte] at hth; rw [hl0] at hth
    obtain ⟨_, _, hth⟩ := step_localGet hth
    simp only [setAt, beq_iff_eq, show (1 : Nat) ≠ 13 by decide, show (1 : Nat) ≠ 8 by decide, ↓reduceIte] at hth; rw [hl1] at hth
    obtain ⟨restC, hdecC⟩ := decode_chk_check_type_prefix
    obtain ⟨_, _, argsC, _, resStC, _, _, _, _, hpC, _, hcC, htC, hth⟩ := step_call v_sub_246 hdecC hth
    simp only [popArgs] at hpC; obtain ⟨hargsC, hcsC⟩ := Prod.mk.inj (Option.some.inj hpC)
    rw [← hargsC] at hcC; rw [← hcsC] at hth; obtain ⟨rC, rfl⟩ := takeResults_one_eq_some htC
    obtain ⟨rfl, rfl⟩ := step_ret hth
    obtain ⟨_, rfl⟩ := ifElse_ret_cont rfl hrest
    have hrEq : rC = res := by simpa [takeResults] using htake
    subst hrEq; simp only [List.nil_append, List.cons_append] at hcC
    obtain ⟨hvVS, hvDS⟩ := hFS.1.1 valE hvV; obtain ⟨htVS, htDS⟩ := hFS.1.1 typeE htV
    have hvReadyS : InferReady resS.globals (AS.denoteExpr valE) := by
      rw [hvDS]; exact ⟨hvReady.1, hvReady.2.1, by rw [hFS.2.2.2.2.1]; exact hvReady.2.2.1,
        by rw [hFS.2.2.2.2.1]; exact hvReady.2.2.2.1, by rw [hFS.2.2.2.1]; exact hvReady.2.2.2.2.1,
        by rw [hFS.2.2.2.2.2.2.1]; exact hvReady.2.2.2.2.2.1, by rw [hFS.2.2.2.1]; exact hvReady.2.2.2.2.2.2⟩
    obtain ⟨⟨AC, hMonoC, hInvC⟩, hValTyp⟩ :=
      eval_chk_check_type_verify hKnot hInvOfDecl AS hInvS hvVS hvReadyS htVS
        ⟨AS.denoteLevel lvl, by rw [htDS]; exact hTySort⟩ (by rw [hvDS, htDS]; exact hnotPair) hcC hresNe0 htC
    rw [hvDS, htDS] at hValTyp
    exact ⟨⟨AC, ArenaMono.trans hFS.1 hMonoC, hInvC⟩,
      ⟨AS.denoteLevel lvl, hTySort, fun hreq => by rw [hpropOk hreq, AS.lvl_zero_eq]⟩, hValTyp⟩

theorem eval_chk_add_decl_typing_verify {env : VEnv} {Inv : KnotInv env} {m0 : ByteMem} {g0 : Nat → UInt32}
    (hKnot : ∀ n, VerifyKnotState env Inv n)
    (hInvOfDecl : ∀ {m1 g1} (A1 : ArenaValid m1 g1 env []), DeclMonoInv m0 g0 A1 → Inv A1)
    {f5 : Nat} {m : ByteMem} {g : Nat → UInt32} (A : ArenaValid m g env []) (hInv : DeclMonoInv m0 g0 A)
    {kind name lpsOff lpsLen typeE valE hints reqProp : UInt32} {c : Control} {st' : ByteState}
    (hkind : kind = 1 ∨ kind = 2 ∨ (kind = 3 ∧ reqProp = 1))
    (htV : A.exprValid typeE) (htReady : InferReady g (A.denoteExpr typeE))
    (hvInfo : kind ≠ 1 → A.exprValid valE ∧ InferReady g (A.denoteExpr valE) ∧
      exprHasLpBit m valE = false ∧ ((A.denoteExpr valE).tag ≠ 5 ∨ (A.denoteExpr typeE).tag ≠ 6))
    (hfreshName : VEnv.find? env name = none) (htypeClosed : (A.denoteExpr typeE).isClosed)
    (hvalClosedFn : kind ≠ 1 → (A.denoteExpr valE).isClosed)
    (hlpsNodup : (readU32ListFrom m lpsOff 0 lpsLen.toNat).Nodup)
    (htypeLpOk : (A.denoteExpr typeE).lparamsOk (readU32ListFrom m lpsOff 0 lpsLen.toNat))
    (hev : byteEvalInstrs GeneratedVerify.verifyKernelEnv f5 chkAddDeclAfterHeaderInstrs
      ⟨initLocals [kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp], g, m, []⟩ = .ok c st')
    (hstk : takeResults 1 st'.stack = some [1]) :
    let lps := readU32ListFrom m lpsOff 0 lpsLen.toNat
    let d := mkDeclOfKind kind name lps (A.denoteExpr typeE) (A.denoteExpr valE) hints
    ∃ (f6 : Nat) (loc6 : Nat → UInt32) (g6 : Nat → UInt32) (m6 : ByteMem) (A6 : ArenaValid m6 g6 env []),
      (∀ i < 8, loc6 i = initLocals [kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp] i) ∧
      ArenaMono A A6 ∧ DeclMonoInv m0 g0 A6 ∧ Spec.ValidDecl env d ∧
      byteEvalInstrs GeneratedVerify.verifyKernelEnv f6 chkAddDeclAllocStoreInstrs
        { locals := loc6, globals := g6, mem := m6, stack := [] } = .ok c st' := by
  intro lps d; unfold chkAddDeclAfterHeaderInstrs at hev
  have hl0 : initLocals [kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp] 0 = kind := rfl
  have hl2 : initLocals [kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp] 2 = lpsOff := rfl
  have hl3 : initLocals [kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp] 3 = lpsLen := rfl
  have hl4 : initLocals [kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp] 4 = typeE := rfl
  have hl5 : initLocals [kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp] 5 = valE := rfl
  have hl7 : initLocals [kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp] 7 = reqProp := rfl
  obtain ⟨_, _, hev⟩ := step_localGet hev; rw [hl0] at hev
  obtain ⟨_, _, hev⟩ := step_i32Const hev; obtain ⟨_, _, hev⟩ := step_i32Eq hev
  by_cases hk1 : kind = 1
  · obtain ⟨_, _, _, _, _, _, hth, hrest⟩ := step_ifElse_true (by rw [hk1]; decide) hev
    obtain ⟨_, _, hth⟩ := step_localGet hth; rw [hl4] at hth
    obtain ⟨fcI, _, _, _, resI, _, ccI, _, _, hpI, hccI, hcI, htI, hth⟩ := step_call v_h244 Proofs.KernelWitness.dec_244 hth
    cases hpI; simp only [List.nil_append] at hcI
    obtain ⟨ty0, rfl⟩ := takeResults_one_eq_some htI
    obtain ⟨_, _, hth⟩ := step_localSet hth; obtain ⟨_, _, hth⟩ := step_localGet hth
    simp only [setAt, beq_self_eq_true, ↓reduceIte] at hth; obtain ⟨_, _, hth⟩ := step_i32Eqz hth
    by_cases hty0 : ty0 = 0
    · subst hty0
      obtain ⟨hc1, hs1⟩ := ifElse_ret0_inner (by decide) hth
      obtain ⟨_, rfl⟩ := ifElse_ret_cont hc1 hrest
      rw [hs1] at hstk; simp [takeResults] at hstk
    · obtain ⟨AI, hFI, _, htyV, hTyp⟩ :=
        (hKnot fcI).inferType A (hInvOfDecl A hInv) typeE htV (inferReady_to0 htReady) _ Proofs.KernelWitness.dec_244 fcI (Nat.le_refl _) ccI resI hcI hccI ty0 htI hty0
      have hInvI := v_knotFrame_to_declMonoInv hInv hFI
      obtain ⟨_, _, hth⟩ := step_ifElse_false_empty (by rw [beq_false_of_ne hty0]; decide) hth
      obtain ⟨_, _, hth⟩ := step_localGet hth; simp only [setAt, beq_self_eq_true, ↓reduceIte] at hth
      obtain ⟨fcS, _, _, _, resS, _, ccS, _, _, hpS, hccS, hcS, htS, hth⟩ := step_call v_h226 decode_spec_226 hth
      cases hpS; simp only [List.nil_append] at hcS
      obtain ⟨lvl, rfl⟩ := takeResults_one_eq_some htS
      obtain ⟨_, _, hth⟩ := step_i32Const hth; obtain ⟨_, _, hth⟩ := step_i32LtS hth
      by_cases hneg : toInt32 lvl < 0
      · have hltT : (boolToU32 (decide (toInt32 lvl < toInt32 0)) != 0) = true := by
          have : toInt32 0 = 0 := rfl; rw [this]; simp [hneg, boolToU32]
        obtain ⟨hc1, hs1⟩ := ifElse_ret0_inner hltT hth
        obtain ⟨_, rfl⟩ := ifElse_ret_cont hc1 hrest
        rw [hs1] at hstk; simp [takeResults] at hstk
      · have hlvlNe : lvl ≠ 4294967295 := by intro heq; subst heq; exact hneg (by decide)
        have hltF : (boolToU32 (decide (toInt32 lvl < toInt32 0)) != 0) = false := by
          have : toInt32 0 = 0 := rfl; rw [this]; simp [hneg, boolToU32]
        obtain ⟨_, _, hth⟩ := step_ifElse_false_empty hltF hth; obtain ⟨hcb, rfl⟩ := step_nil hth
        obtain ⟨AS, hFS, _, _, hDefEq⟩ :=
          (hKnot fcS).ensureSort AI (hInvOfDecl AI hInvI) ty0 htyV fcS (Nat.le_refl _) ccS resS hcS hccS lvl htS hlvlNe
        have hValid : Spec.ValidDecl env d := by
          dsimp only [d, mkDeclOfKind]; rw [hk1]; simp only [beq_self_eq_true, ↓reduceIte, Spec.ValidDecl]
          exact ⟨hfreshName, hlpsNodup, htypeClosed, htypeLpOk, AS.denoteLevel lvl, Spec.HasType.conv hTyp hDefEq (Spec.HasType.sort _)⟩
        exact ⟨_, _, resS.globals, resS.mem, AS, fun i hi => by simp [setAt, beq_false_of_ne (by omega : i ≠ 8)],
          ArenaMono.trans hFI.1 hFS.1, v_knotFrame_to_declMonoInv hInvI hFS, hValid, ifElse_normal_cont hcb hrest⟩
  · obtain ⟨hvV, hvReady, hvNoLp, hnotPair⟩ := hvInfo hk1
    obtain ⟨_, _, _, _, _, _, hel, hrest⟩ := step_ifElse hev
    rw [show (boolToU32 (kind == 1) != 0) = false by rw [beq_false_of_ne hk1]; decide] at hel
    simp only [Bool.false_eq_true, ↓reduceIte] at hel
    obtain ⟨_, _, hel⟩ := step_localGet hel; rw [hl5] at hel
    obtain ⟨_, _, hel⟩ := step_localGet hel; rw [hl2] at hel
    obtain ⟨_, _, hel⟩ := step_localGet hel; rw [hl3] at hel
    obtain ⟨restLpV, hdecLpV⟩ := decode_chk_expr_lparams_ok_prefix
    obtain ⟨_, _, argsLpV, _, resLpV, _, _, _, _, hpLpV, _, hcLpV, htLpV, hel⟩ := step_call v_sub_220 hdecLpV hel
    simp only [popArgs] at hpLpV; obtain ⟨hargsLpV, hcsLpV⟩ := Prod.mk.inj (Option.some.inj hpLpV)
    rw [← hargsLpV] at hcLpV; rw [← hcsLpV] at hel; simp only [List.nil_append, List.cons_append] at hcLpV
    obtain ⟨lpVRes, rfl⟩ := takeResults_one_eq_some htLpV; obtain ⟨_, _, hel⟩ := step_i32Eqz hel
    obtain ⟨rfl, hglpV, hmlpV⟩ := eval_lparams_fast_verify A hdecLpV hvV hvNoLp hcLpV htLpV
    have hvalLpOk : (A.denoteExpr valE).lparamsOk lps :=
      VExpr.lparamsOk_of_no_lp lps (A.denoteExpr valE) (by rw [← A.expr_lp_sound valE hvV]; exact hvNoLp)
    rw [hglpV, hmlpV] at hel; dsimp only at hel
    obtain ⟨_, _, hel⟩ := step_ifElse_false_empty (by decide) hel
    obtain ⟨_, _, hel⟩ := step_localGet hel; rw [hl5] at hel
    obtain ⟨_, _, hel⟩ := step_localGet hel; rw [hl4] at hel
    obtain ⟨_, _, hel⟩ := step_localGet hel; rw [hl7] at hel
    obtain ⟨restP, hdecP⟩ := decode_chk_verify_decl_pair_prefix
    obtain ⟨_, _, argsP, _, resP, _, _, _, _, hpP, _, hcP, htP, hel⟩ := step_call v_sub_247 hdecP hel
    simp only [popArgs] at hpP; obtain ⟨hargsP, hcsP⟩ := Prod.mk.inj (Option.some.inj hpP)
    rw [← hargsP] at hcP; rw [← hcsP] at hel; simp only [List.nil_append, List.cons_append] at hcP
    obtain ⟨pRes, rfl⟩ := takeResults_one_eq_some htP; obtain ⟨_, _, hel⟩ := step_i32Eqz hel
    by_cases hp0 : pRes = 0
    · subst hp0
      obtain ⟨hc1, hs1⟩ := ifElse_ret0_inner (by decide) hel
      obtain ⟨_, rfl⟩ := ifElse_ret_cont hc1 hrest
      rw [hs1] at hstk; simp [takeResults] at hstk
    · obtain ⟨_, _, hel⟩ := step_ifElse_false_empty (by rw [beq_false_of_ne hp0]; decide) hel
      obtain ⟨hcb, rfl⟩ := step_nil hel
      obtain ⟨⟨AP, hMonoP, hInvP⟩, ⟨u, hTySort, hPropSort⟩, hValTyp⟩ :=
        chk_verify_decl_pair_verify hKnot hInvOfDecl A hInv htV htReady hvV hvReady hnotPair hcP hp0 htP
      have hValid : Spec.ValidDecl env d := by
        rcases hkind with rfl | rfl | ⟨rfl, rfl⟩
        · exact absurd rfl hk1
        · dsimp only [d, mkDeclOfKind]; exact ⟨hfreshName, hlpsNodup, htypeClosed, hvalClosedFn hk1, htypeLpOk, hvalLpOk, ⟨u, hTySort⟩, hValTyp⟩
        · dsimp only [d, mkDeclOfKind]; exact ⟨hfreshName, hlpsNodup, htypeClosed, hvalClosedFn hk1, htypeLpOk, hvalLpOk, by rw [← hPropSort rfl]; exact hTySort, hValTyp⟩
      exact ⟨_, _, resP.globals, resP.mem, AP, fun _ _ => rfl, hMonoP, hInvP, hValid, ifElse_normal_cont hcb hrest⟩

end Proofs.VerifyProfile
