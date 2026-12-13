import Proofs.VerticalF3Split.MonoAddDeclPhases

/-!
  `Proofs.VerticalF3Split.MonoAddDecl` — Wave 25 Flagship Monotone-Arena `$chk_add_decl`
  Soundness (`chk_add_decl_f3_mono_sound`) under `SubEnv verticalEnv envM` + `F3MonoContractsFor`!

  Generalizes `chk_add_decl_f3_sound` from `ExtendsVerticalEnv` + no-allocation
  (`st'.globals = g ∧ A'.exprValid = A.exprValid`) to:
  - `SubEnv verticalEnv envM` (mechanically satisfied by real `Generated.All.allKernelEnv`!),
  - Monotone arena growth (`ArenaMono A A'`) allowing level & expr allocation during
    type inference, WHNF, and definitional equality!
-/

namespace VerticalSoundnessF3

open Wasm Kernel Spec Generated.Vertical
open Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf Proofs.VerticalMid
open VerticalSoundness Proofs.VerticalF2 Proofs.VerticalF2Entry VerticalSoundnessF2
open Proofs.VerticalF3
open Proofs.InferAppBinder (ArenaMono)

-- =============================================================================
-- 1. Phase 2: Monotone F3 Typing Branch (`kind == 1` Axiom vs `kind ≠ 1` Def/Thm)
-- =============================================================================

/-- Phase 2 of `$chk_add_decl` under `SubEnv verticalEnv envM` + `F3MonoContractsFor`. -/
theorem eval_chk_add_decl_typing_mono
    {envM : ModuleEnv} (hsub : SubEnv verticalEnvCore envM)
    {m0 : ByteMem} {g0 : Nat → UInt32} {env : VEnv}
    (hc : F3MonoContractsFor envM env (DeclMonoInv m0 g0))
    {f5 : Nat} {m : ByteMem} {g : Nat → UInt32}
    (A : ArenaValid m g env []) (hInv : DeclMonoInv m0 g0 A)
    {kind name lpsOff lpsLen typeE valE hints reqProp : UInt32}
    {c : Control} {st' : ByteState}
    (hkind : kind = 1 ∨ kind = 2 ∨ (kind = 3 ∧ reqProp = 1))
    (htV : A.exprValid typeE) (htF3 : IsMonoF3Expr (A.denoteExpr typeE))
    (htReady : InferReady g (A.denoteExpr typeE))
    (hvInfo : kind ≠ 1 →
      A.exprValid valE ∧ IsMonoF3Expr (A.denoteExpr valE) ∧
      InferReady g (A.denoteExpr valE) ∧ exprHasLpBit m valE = false ∧
      ((A.denoteExpr valE).tag ≠ 5 ∨ (A.denoteExpr typeE).tag ≠ 6))
    (hfreshName : VEnv.find? env name = none)
    (htypeClosed : (A.denoteExpr typeE).isClosed)
    (hvalClosedFn : kind ≠ 1 → (A.denoteExpr valE).isClosed)
    (hlpsNodup : (readU32ListFrom m lpsOff 0 lpsLen.toNat).Nodup)
    (htypeLpOk : (A.denoteExpr typeE).lparamsOk (readU32ListFrom m lpsOff 0 lpsLen.toNat))
    (hev : byteEvalInstrs envM f5 chkAddDeclAfterHeaderInstrs
      ⟨initLocals [kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp], g, m, []⟩ = .ok c st')
    (hstk : takeResults 1 st'.stack = some [1]) :
    let lps := readU32ListFrom m lpsOff 0 lpsLen.toNat
    let d := mkDeclOfKind kind name lps (A.denoteExpr typeE) (A.denoteExpr valE) hints
    ∃ (f6 : Nat) (loc6 : Nat → UInt32) (g6 : Nat → UInt32) (m6 : ByteMem) (A6 : ArenaValid m6 g6 env []),
      (∀ i < 8, loc6 i = initLocals [kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp] i) ∧
      ArenaMono A A6 ∧ DeclMonoInv m0 g0 A6 ∧
      Spec.ValidDecl env d ∧
      byteEvalInstrs envM f6 chkAddDeclAllocStoreInstrs
        { locals := loc6, globals := g6, mem := m6, stack := [] } = .ok c st' := by
  intro lps d
  unfold chkAddDeclAfterHeaderInstrs at hev
  have hl0 : initLocals [kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp] 0 = kind := rfl
  have hl2 : initLocals [kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp] 2 = lpsOff := rfl
  have hl3 : initLocals [kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp] 3 = lpsLen := rfl
  have hl4 : initLocals [kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp] 4 = typeE := rfl
  have hl5 : initLocals [kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp] 5 = valE := rfl
  have hl7 : initLocals [kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp] 7 = reqProp := rfl
  have henv220 : envM 220 = some { numParams := 3, numResults := 1, rawBytes := rawBody_chk_expr_lparams_ok } := hsub 220 _ rfl
  have henv226 : envM 226 = some { numParams := 1, numResults := 1, rawBytes := rawBody_ensure_sort } := hsub 226 _ rfl
  have henv244 : envM 244 = some { numParams := 1, numResults := 1, rawBytes := rawBody_infer_type } := hsub 244 _ rfl
  have henv247 : envM 247 = some { numParams := 3, numResults := 1, rawBytes := rawBody_chk_verify_decl_pair } := hsub 247 _ rfl
  obtain ⟨_, _, hev⟩ := step_localGet hev; rw [hl0] at hev
  obtain ⟨_, _, hev⟩ := step_i32Const hev; obtain ⟨_, _, hev⟩ := step_i32Eq hev
  by_cases hk1 : kind = 1
  · -- Axiom branch (`kind == 1`): `$infer_type(typeE)` + `$ensure_sort(ty0)`
    have hcondT : (boolToU32 (kind == 1) != 0) = true := by rw [hk1]; decide
    obtain ⟨_, _, _, _, _, _, hth, hrest⟩ := step_ifElse_true hcondT hev
    obtain ⟨_, _, hth⟩ := step_localGet hth; rw [hl4] at hth
    obtain ⟨litNatB, litStrB, projB, hdecInf⟩ := decode_infer_type_f3
    obtain ⟨_, _, _, _, resI, _, _, _, _, hpI, _, hcI, htI, hth⟩ := step_call henv244 hdecInf hth
    simp only [popArgs] at hpI; cases hpI; simp only [List.nil_append] at hcI
    obtain ⟨ty0, rfl⟩ := takeResults_one_eq_some htI
    obtain ⟨_, _, hth⟩ := step_localSet hth
    obtain ⟨_, _, hth⟩ := step_localGet hth; simp only [setAt, beq_self_eq_true, ↓reduceIte] at hth
    obtain ⟨_, _, hth⟩ := step_i32Eqz hth
    by_cases hty0 : ty0 = 0
    · subst hty0
      obtain ⟨_, _, _, _, _, _, hthZ, hrestZ⟩ := step_ifElse_true (by decide) hth
      obtain ⟨_, _, hthZ⟩ := step_i32Const hthZ; obtain ⟨rfl, rfl⟩ := step_ret hthZ
      rcases hrestZ with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
      · cases h1
      · cases h1
      · cases h1
      · rcases hrest with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
        · cases h1
        · cases h1
        · cases h1
        · have h01 : (0 : UInt32) = 1 := by simpa [takeResults] using hstk
          cases h01
    · obtain ⟨_, _, _, AI, hMonoI, hInvI, htyV, hTyp⟩ :=
        eval_infer_type_f3_mono hsub hc hdecInf A hInv htV htF3 htReady hcI htI hty0
      have hty0F : (boolToU32 (ty0 == 0) != 0) = false := by rw [beq_false_of_ne hty0]; decide
      obtain ⟨_, _, hth⟩ := step_ifElse_false_empty hty0F hth
      obtain ⟨_, _, hth⟩ := step_localGet hth; simp only [setAt, beq_self_eq_true, ↓reduceIte] at hth
      obtain ⟨_, _, _, _, resS, _, _, _, _, hpS, _, hcS, htS, hth⟩ :=
        step_call henv226 decode_ensure_sort hth
      simp only [popArgs] at hpS; cases hpS; simp only [List.nil_append] at hcS
      obtain ⟨lvl, rfl⟩ := takeResults_one_eq_some htS
      obtain ⟨_, _, hth⟩ := step_i32Const hth; obtain ⟨_, _, hth⟩ := step_i32LtS hth
      by_cases hneg : toInt32 lvl < 0
      · have hltT : (boolToU32 (decide (toInt32 lvl < toInt32 0)) != 0) = true := by
          have : toInt32 0 = 0 := rfl; rw [this]; simp [hneg, boolToU32]
        obtain ⟨_, _, _, _, _, _, hthZ, hrestZ⟩ := step_ifElse_true hltT hth
        obtain ⟨_, _, hthZ⟩ := step_i32Const hthZ; obtain ⟨rfl, rfl⟩ := step_ret hthZ
        rcases hrestZ with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
        · cases h1
        · cases h1
        · cases h1
        · rcases hrest with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
          · cases h1
          · cases h1
          · cases h1
          · have h01 : (0 : UInt32) = 1 := by simpa [takeResults] using hstk
            cases h01
      · have hltF : (boolToU32 (decide (toInt32 lvl < toInt32 0)) != 0) = false := by
          have : toInt32 0 = 0 := rfl; rw [this]; simp [hneg, boolToU32]
        obtain ⟨_, _, hth⟩ := step_ifElse_false_empty hltF hth
        obtain ⟨hcb, rfl⟩ := step_nil hth
        obtain ⟨_, _, _, AS, hMonoS, hInvS, _, hDefEq⟩ :=
          ensure_sort_mono_sound hsub hc.whnfEval AI hInvI htyV hcS htS hneg
        have hTySort : Spec.HasType env [] (A.denoteExpr typeE) (.sort (AS.denoteLevel lvl)) :=
          Spec.HasType.conv hTyp hDefEq (Spec.HasType.sort (AS.denoteLevel lvl))
        have hValid : Spec.ValidDecl env d := by
          dsimp only [d, mkDeclOfKind]; rw [hk1]; simp only [beq_self_eq_true, ↓reduceIte, Spec.ValidDecl]
          exact ⟨hfreshName, hlpsNodup, htypeClosed, htypeLpOk, AS.denoteLevel lvl, hTySort⟩
        rcases hrest with ⟨_, hev6⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨h1, _⟩
        · refine ⟨_, _, resS.globals, resS.mem, AS, ?_, ArenaMono.trans hMonoI hMonoS, hInvS, hValid, hev6⟩
          intro i hi; simp [setAt, beq_false_of_ne (by omega : i ≠ 8)]
        · cases hcb.symm.trans h1
        · cases hcb.symm.trans h1
        · cases hcb.symm.trans h1
  · -- Def / Thm branch (`kind ≠ 1`): `$chk_expr_lparams_ok(valE)` + `$chk_verify_decl_pair`
    obtain ⟨hvV, hvF3, hvReady, hvNoLp, hnotPair⟩ := hvInfo hk1
    have hcondF : (boolToU32 (kind == 1) != 0) = false := by rw [beq_false_of_ne hk1]; decide
    obtain ⟨_, _, _, _, _, _, hel, hrest⟩ := step_ifElse hev
    rw [hcondF] at hel; simp only [Bool.false_eq_true, ↓reduceIte] at hel
    obtain ⟨_, _, hel⟩ := step_localGet hel; rw [hl5] at hel
    obtain ⟨_, _, hel⟩ := step_localGet hel; rw [hl2] at hel
    obtain ⟨_, _, hel⟩ := step_localGet hel; rw [hl3] at hel
    obtain ⟨restLpV, hdecLpV⟩ := decode_chk_expr_lparams_ok_prefix
    obtain ⟨_, _, argsLpV, _, resLpV, _, _, _, _, hpLpV, _, hcLpV, htLpV, hel⟩ :=
      step_call henv220 hdecLpV hel
    simp only [popArgs] at hpLpV
    obtain ⟨hargsLpV, hcsLpV⟩ := Prod.mk.inj (Option.some.inj hpLpV)
    rw [← hargsLpV] at hcLpV; rw [← hcsLpV] at hel; simp only [List.nil_append, List.cons_append] at hcLpV
    obtain ⟨lpVRes, rfl⟩ := takeResults_one_eq_some htLpV
    obtain ⟨_, _, hel⟩ := step_i32Eqz hel
    have hlpV1 : lpVRes = 1 ∧ resLpV.globals = g ∧ resLpV.mem = m := by
      have hok220 : instrsCallsOnly isInferHelperFn
          ([.localGet 0, .i32Eqz, .ifElse .empty [.i32Const 1, .ret] [],
            .localGet 0, .call FuncId.expr_get_has_lp, .i32Eqz, .ifElse .empty [.i32Const 1, .ret] []] ++ restLpV) = true :=
        inferHelperFn_closed 220 _ _ (by rfl) rfl hdecLpV
      simp only [List.cons_append, List.nil_append] at hok220
      rw [byteEvalInstrs_inferHelper_to_vertical_sub hsub hok220] at hcLpV
      have hl0v : initLocals [valE, lpsOff, lpsLen] 0 = valE := rfl
      obtain ⟨_, _, hcLpV⟩ := step_localGet hcLpV; rw [hl0v] at hcLpV
      obtain ⟨_, _, hcLpV⟩ := step_i32Eqz hcLpV
      have hvNe0F : (boolToU32 (valE == 0) != 0) = false := by rw [beq_false_of_ne (A.expr_valid_ne0 valE hvV)]; decide
      obtain ⟨_, _, hcLpV⟩ := step_ifElse_false_empty hvNe0F hcLpV
      obtain ⟨_, _, hcLpV⟩ := step_localGet hcLpV; rw [hl0v] at hcLpV
      obtain ⟨_, _, _, _, _, _, _, _, _, hp49, _, hc49, ht49, hcLpV⟩ :=
        step_call (by rfl : verticalEnv 49 = some _) decode_expr_get_has_lp hcLpV
      simp only [popArgs] at hp49; cases hp49; simp only [List.nil_append] at hc49
      obtain ⟨_, hs49, hg49, hm49⟩ := eval_expr_get_has_lp hc49
      have hbit0 : (((m.read8 ((0x62000000 : UInt32) + (valE >>> 3))).toUInt32 >>> (valE &&& 7)) &&& 1) = 0 := by
        unfold exprHasLpBit at hvNoLp; simpa [bne_eq_false_iff_eq] using hvNoLp
      rw [hs49, hbit0] at ht49; simp only [takeResults] at ht49; cases ht49
      rw [hg49, hm49] at hcLpV; dsimp only at hcLpV
      obtain ⟨_, _, hcLpV⟩ := step_i32Eqz hcLpV
      obtain ⟨_, _, _, _, _, _, hthL, hrestL⟩ := step_ifElse_true (by decide) hcLpV
      obtain ⟨_, _, hthL⟩ := step_i32Const hthL; obtain ⟨rfl, rfl⟩ := step_ret hthL
      rcases hrestL with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
      · cases h1
      · cases h1
      · cases h1
      · simp only [takeResults] at htLpV
        exact ⟨(List.cons.inj (Option.some.inj htLpV)).1.symm, rfl, rfl⟩
    obtain ⟨rfl, hglpV, hmlpV⟩ := hlpV1
    have hvalLpOk : (A.denoteExpr valE).lparamsOk lps :=
      VExpr.lparamsOk_of_no_lp lps (A.denoteExpr valE) (by rw [← A.expr_lp_sound valE hvV]; exact hvNoLp)
    rw [hglpV, hmlpV] at hel; dsimp only at hel
    obtain ⟨_, _, hel⟩ := step_ifElse_false_empty (by decide) hel
    obtain ⟨_, _, hel⟩ := step_localGet hel; rw [hl5] at hel
    obtain ⟨_, _, hel⟩ := step_localGet hel; rw [hl4] at hel
    obtain ⟨_, _, hel⟩ := step_localGet hel; rw [hl7] at hel
    obtain ⟨restP, hdecP⟩ := decode_chk_verify_decl_pair_prefix
    obtain ⟨_, _, argsP, _, resP, _, _, _, _, hpP, _, hcP, htP, hel⟩ := step_call henv247 hdecP hel
    simp only [popArgs] at hpP
    obtain ⟨hargsP, hcsP⟩ := Prod.mk.inj (Option.some.inj hpP)
    rw [← hargsP] at hcP; rw [← hcsP] at hel; simp only [List.nil_append, List.cons_append] at hcP
    obtain ⟨pRes, rfl⟩ := takeResults_one_eq_some htP
    obtain ⟨_, _, hel⟩ := step_i32Eqz hel
    by_cases hp0 : pRes = 0
    · subst hp0
      obtain ⟨_, _, _, _, _, _, hthZ, hrestZ⟩ := step_ifElse_true (by decide) hel
      obtain ⟨_, _, hthZ⟩ := step_i32Const hthZ; obtain ⟨rfl, rfl⟩ := step_ret hthZ
      rcases hrestZ with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
      · cases h1
      · cases h1
      · cases h1
      · rcases hrest with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
        · cases h1
        · cases h1
        · cases h1
        · have h01 : (0 : UInt32) = 1 := by simpa [takeResults] using hstk
          cases h01
    · have hpF : (boolToU32 (pRes == 0) != 0) = false := by rw [beq_false_of_ne hp0]; decide
      obtain ⟨_, _, hel⟩ := step_ifElse_false_empty hpF hel
      obtain ⟨hcb, rfl⟩ := step_nil hel
      obtain ⟨_, _, _, ⟨AP, hMonoP, hInvP⟩, ⟨u, hTySort, hPropSort⟩, hValTyp⟩ :=
        chk_verify_decl_pair_mono_sound hsub hc A hInv hdecP
          htV htF3 htReady hvV hvF3 hvReady hnotPair hcP hp0 htP
      have hValid : Spec.ValidDecl env d := by
        rcases hkind with rfl | rfl | ⟨rfl, rfl⟩
        · exact absurd rfl hk1
        · dsimp only [d, mkDeclOfKind]; simp only [Spec.ValidDecl]
          exact ⟨hfreshName, hlpsNodup, htypeClosed, hvalClosedFn hk1, htypeLpOk, hvalLpOk,
            ⟨u, hTySort⟩, hValTyp⟩
        · dsimp only [d, mkDeclOfKind]; simp only [Spec.ValidDecl]
          exact ⟨hfreshName, hlpsNodup, htypeClosed, hvalClosedFn hk1, htypeLpOk, hvalLpOk,
            by rw [← hPropSort rfl]; exact hTySort, hValTyp⟩
      rcases hrest with ⟨_, hev6⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨h1, _⟩
      · exact ⟨_, _, resP.globals, resP.mem, AP, fun _ _ => rfl, hMonoP, hInvP, hValid, hev6⟩
      · cases hcb.symm.trans h1
      · cases hcb.symm.trans h1
      · cases hcb.symm.trans h1

-- =============================================================================
-- 2. Flagship Wave 25 Theorem: Monotone `$chk_add_decl` Soundness on `SubEnv`
-- =============================================================================

/--
  **Flagship Wave 25 Theorem (`chk_add_decl_f3_mono_sound`)**:
  Executing the **ACTUAL Wasm32 `$chk_add_decl` (func 248)** bytecode (`rawBody_chk_add_decl`)
  in ANY `envM` satisfying `SubEnv verticalEnv envM` (including `Generated.All.allKernelEnv`!)
  with monotone arena-allocating contracts `F3MonoContractsFor envM env (DeclMonoInv m g)`:
  If `$chk_add_decl` returns `[1]`, then:
  1. **`Spec.ValidDecl env d`** AND **`Spec.ValidEnv env → Spec.ValidEnv (d :: env)`**,
  2. `g' 5 = g 5 + 1 ∧ g' 40 = g 40` (while `g 2` and `g 3` may grow freely!), AND
  3. **`ArenaValid m' g' (d :: env) []`** extending `A` monotonically (**`ArenaMono`**)!
-/
theorem chk_add_decl_f3_mono_sound
    {envM : ModuleEnv} (hsub : SubEnv verticalEnvCore envM)
    {f : Nat} {m m' : ByteMem} {g g' : Nat → UInt32} {env : VEnv}
    (hc : F3MonoContractsFor envM env (DeclMonoInv m g))
    (A : ArenaValid m g env [])
    {kind name lpsOff lpsLen typeE valE hints reqProp : UInt32}
    (hkind : kind = 1 ∨ kind = 2 ∨ (kind = 3 ∧ reqProp = 1))
    (hnameLt : name.toNat < 2097151)
    (hgInit : 1 < (g 5).toNat ∨ g 40 = 65535)
    (hclean60 : m.read32 60 = 0)
    (htV : A.exprValid typeE) (htF3 : IsMonoF3Expr (A.denoteExpr typeE))
    (htReady : InferReady g (A.denoteExpr typeE))
    (htNoLp : exprHasLpBit m typeE = false)
    (hvInfo : kind ≠ 1 →
      A.exprValid valE ∧ IsMonoF3Expr (A.denoteExpr valE) ∧
      InferReady g (A.denoteExpr valE) ∧ exprHasLpBit m valE = false ∧
      ((A.denoteExpr valE).tag ≠ 5 ∨ (A.denoteExpr typeE).tag ≠ 6))
    (hlpBuf : lpsLen.toNat = 0 ∨ (0x2C ≤ lpsOff.toNat ∧ lpsOff.toNat + lpsLen.toNat * 4 ≤ 0x05000000))
    (hAuxDisjExpr : AuxDisjExpr A)
    (hAuxDisjDecl : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat →
      let did' := m.read32 (envHtAddr slot)
      did' ≠ 0 →
        (m.read32 (declAddr did' + 12)).toNat = 0 ∨
        (m.read32 (declAddr did' + 8)).toNat + (m.read32 (declAddr did' + 12)).toNat * 4 ≤ 0x32800000)
    (hdidFreshSlot : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat → m.read32 (envHtAddr slot) ≠ g 5)
    (hgCntGt1 : ¬(g 5 + 1 ≤ 1))
    (hgCntBound : (g 5 + 1).toNat ≤ declMaxEntries)
    (hnoGrow : ¬(g 40 < 0xFFFFF ∧ g 40 >>> 1 < g 5 + 1))
    (hExec : byteExecRaw envM f rawBody_chk_add_decl
      [kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp] g m = some ([1], g', m')) :
    let lps := readU32ListFrom m lpsOff 0 lpsLen.toNat
    let d := mkDeclOfKind kind name lps (A.denoteExpr typeE) (A.denoteExpr valE) hints
    Spec.ValidDecl env d ∧
    (Spec.ValidEnv env → Spec.ValidEnv (d :: env)) ∧
    g' 5 = g 5 + 1 ∧
    g' 40 = g 40 ∧
    ∃ A' : ArenaValid m' g' (d :: env) [],
      (∀ e, A.exprValid e → A'.exprValid e ∧ A'.denoteExpr e = A.denoteExpr e) ∧
      (∀ l, A.lvlValid l → A'.lvlValid l ∧ A'.denoteLevel l = A.denoteLevel l) := by
  obtain ⟨_, st', _, hev, hstk, hg', hm'⟩ := byteExecRaw_inv decode_chk_add_decl hExec
  rw [← hg', ← hm']
  have hstk1 : takeResults 1 st'.stack = some [1] := by simp [hstk, takeResults]
  obtain ⟨hfreshName, htypeClosed, hvalClosedFn, hlpsNodup, htypeLpOk, f5, hev5⟩ :=
    eval_chk_add_decl_header_sub hsub A hnameLt hgInit htV htNoLp (fun hk => (hvInfo hk).1) hev hstk1
  obtain ⟨f6, loc6, g6, m6, A6, hloc6, hMono6, hInv6, hValid, hev6⟩ :=
    eval_chk_add_decl_typing_mono hsub hc A (DeclMonoInv.init A hAuxDisjExpr)
      hkind htV htF3 htReady hvInfo hfreshName htypeClosed hvalClosedFn hlpsNodup htypeLpOk hev5 hstk1
  obtain ⟨did, mS6, hdid0, hdidEq, hdidLt, gA, hgA, hm1Size, hm1Agree,
      hdName, hdLpOff, hdLpLen, hdTy, hdLpsEq, hdTyEq, hdNameEq, f8, hev8⟩ :=
    eval_chk_add_decl_alloc_store_mono hsub hc.declAlloc A A6 hkind hInv6.1 hInv6.2.1 hgInit hloc6 hev6 hstk1
  exact eval_chk_add_decl_insert_finish_mono hsub A A6 hMono6 hInv6 hnameLt hclean60 htV hlpBuf
    hAuxDisjDecl hdidFreshSlot hgCntGt1 hgCntBound hnoGrow hfreshName hValid hdid0 hdidEq hdidLt
    hgA hm1Size hm1Agree hdName hdLpOff hdLpLen hdTy hdLpsEq hdTyEq hdNameEq hev8 hstk1

/-- Universal corollary taking anchor-independent `F3MonoContracts envM`. -/
theorem chk_add_decl_f3_mono_sound_universal
    {envM : ModuleEnv} (hsub : SubEnv verticalEnvCore envM) (hc : F3MonoContracts envM)
    {f : Nat} {m m' : ByteMem} {g g' : Nat → UInt32} {env : VEnv}
    (A : ArenaValid m g env [])
    {kind name lpsOff lpsLen typeE valE hints reqProp : UInt32}
    (hkind : kind = 1 ∨ kind = 2 ∨ (kind = 3 ∧ reqProp = 1))
    (hnameLt : name.toNat < 2097151)
    (hgInit : 1 < (g 5).toNat ∨ g 40 = 65535)
    (hclean60 : m.read32 60 = 0)
    (htV : A.exprValid typeE) (htF3 : IsMonoF3Expr (A.denoteExpr typeE))
    (htReady : InferReady g (A.denoteExpr typeE))
    (htNoLp : exprHasLpBit m typeE = false)
    (hvInfo : kind ≠ 1 →
      A.exprValid valE ∧ IsMonoF3Expr (A.denoteExpr valE) ∧
      InferReady g (A.denoteExpr valE) ∧ exprHasLpBit m valE = false ∧
      ((A.denoteExpr valE).tag ≠ 5 ∨ (A.denoteExpr typeE).tag ≠ 6))
    (hlpBuf : lpsLen.toNat = 0 ∨ (0x2C ≤ lpsOff.toNat ∧ lpsOff.toNat + lpsLen.toNat * 4 ≤ 0x05000000))
    (hAuxDisjExpr : AuxDisjExpr A)
    (hAuxDisjDecl : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat →
      let did' := m.read32 (envHtAddr slot)
      did' ≠ 0 →
        (m.read32 (declAddr did' + 12)).toNat = 0 ∨
        (m.read32 (declAddr did' + 8)).toNat + (m.read32 (declAddr did' + 12)).toNat * 4 ≤ 0x32800000)
    (hdidFreshSlot : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat → m.read32 (envHtAddr slot) ≠ g 5)
    (hgCntGt1 : ¬(g 5 + 1 ≤ 1))
    (hgCntBound : (g 5 + 1).toNat ≤ declMaxEntries)
    (hnoGrow : ¬(g 40 < 0xFFFFF ∧ g 40 >>> 1 < g 5 + 1))
    (hExec : byteExecRaw envM f rawBody_chk_add_decl
      [kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp] g m = some ([1], g', m')) :
    let lps := readU32ListFrom m lpsOff 0 lpsLen.toNat
    let d := mkDeclOfKind kind name lps (A.denoteExpr typeE) (A.denoteExpr valE) hints
    Spec.ValidDecl env d ∧
    (Spec.ValidEnv env → Spec.ValidEnv (d :: env)) ∧
    g' 5 = g 5 + 1 ∧
    g' 40 = g 40 ∧
    ∃ A' : ArenaValid m' g' (d :: env) [],
      (∀ e, A.exprValid e → A'.exprValid e ∧ A'.denoteExpr e = A.denoteExpr e) ∧
      (∀ l, A.lvlValid l → A'.lvlValid l ∧ A'.denoteLevel l = A.denoteLevel l) :=
  chk_add_decl_f3_mono_sound hsub (hc env m g) A hkind hnameLt hgInit hclean60
    htV htF3 htReady htNoLp hvInfo hlpBuf hAuxDisjExpr hAuxDisjDecl
    hdidFreshSlot hgCntGt1 hgCntBound hnoGrow hExec

end VerticalSoundnessF3
