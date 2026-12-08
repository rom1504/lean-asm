import Proofs.InferAppBinder.BinderOps

/-!
  `Proofs.InferAppBinder.BinderUpLoops` — Up-Loop Bytecode Proofs for `$chk_infer_binder` (func 240):
  - `chk_infer_binder_up_forall_pwp`: real-bytecode `PWP` for the `ForallE` up-loop (lines 82–91 of `spec_240`)
  - `chk_infer_binder_up_lam_pwp`: real-bytecode `PWP` for the `Lam` up-loop (lines 92–104 of `spec_240`),
    composing `Proofs.SubstAbstract.r2_abstract_range_triple` (func 136, ZERO assumed abstraction!)
-/

namespace Proofs.InferAppBinder

open Wasm Wasm.Hoare Wasm.VCG Spec Generated.All Generated.Vertical
open Proofs.VerticalCore Proofs.SubstRec Proofs.SubstAbstract

/-- **ForallE Up-Loop Bytecode Theorem (lines 82–91 of `spec_240`)**:
    Directly verifies the real Wasm32 bytecode of the `ForallE` universe-level folding loop
    over `ByteMem`, composing `level_mk_succ`, `level_is_equiv`, `level_mk_imax`, `expr_mk_sort`,
    and `level_fold_imax_step`. -/
theorem chk_infer_binder_up_forall_pwp
    {env : ModuleEnv} {envV : VEnv} {lctx : VLctx}
    (O : BinderOps env envV)
    {m g} (A : ArenaValid m g envV lctx) (hInv : O.inv A)
    (loc : Nat → UInt32) (spAux n : UInt32) (us : List VLevel) (v : VLevel)
    (hl3 : loc 3 = spAux) (hl7 : loc 7 = n)
    (husLen : us.length = n.toNat)
    (hAuxLo : 0x3B000000 ≤ spAux.toNat)
    (hAuxHi : spAux.toNat + n.toNat * 4 ≤ 0x3C000000)
    (hAuxValid : ∀ (j : Nat) (hj : j < n.toNat),
      let uId := m.read32 (spAux + (UInt32.ofNat j <<< (2 &&& 31)))
      A.lvlValid uId ∧ A.denoteLevel uId = us[j]'(by omega))
    (hvV : A.lvlValid (loc 11)) (hvEq : v.isEquiv (A.denoteLevel (loc 11)))
    {tail : List Instr} {Q : CtrlPred}
    (hCont : ∀ {m' g'} (A' : ArenaValid m' g' envV lctx) (loc' : Nat → UInt32),
      ArenaMono A A' → O.inv A' → workStackBAgree m m' →
      g' 6 = g 6 → g' 10 = g 10 → g' 41 = g 41 →
      (∀ k, k ≠ 7 → k ≠ 10 → k ≠ 11 → k ≠ 13 → loc' k = loc k) →
      A'.exprValid (loc' 13) →
      (∃ vOut, A'.denoteExpr (loc' 13) = .sort vOut ∧ (us.foldr VLevel.imax v).isEquiv vOut) →
      PWP env tail ⟨loc', g', m', []⟩ Q) :
    PWP env
      (.block .empty
        [.loop .empty
          [.localGet 7, .i32Eqz, .brIf 1,
           .localGet 7, .i32Const 1, .i32Sub, .localSet 7,
           .localGet 3, .localGet 7, .i32Const 2, .i32Shl, .i32Add, .i32Load 2 0, .localSet 10,
           .localGet 10, .i32Const 0, .call FuncId.level_mk_succ, .call FuncId.level_is_equiv, .i32Eqz,
           .ifElse .empty
             [.localGet 10, .localGet 11, .call FuncId.level_mk_imax, .localSet 11] [],
           .br 0]] ::
       .localGet 11 :: .call FuncId.expr_mk_sort :: .localSet 13 :: tail)
      ⟨loc, g, m, []⟩ Q := by
  let Inv : StatePred := fun s =>
    s.stack = [] ∧ s.globals 6 = g 6 ∧ s.globals 10 = g 10 ∧ s.globals 41 = g 41 ∧
    workStackBAgree m s.mem ∧
    (∀ k, k ≠ 7 → k ≠ 10 → k ≠ 11 → s.locals k = loc k) ∧
    (s.locals 7).toNat ≤ n.toNat ∧
    ∃ A' : ArenaValid s.mem s.globals envV lctx,
      ArenaMono A A' ∧ O.inv A' ∧
      A'.lvlValid (s.locals 11) ∧
      ((us.drop (s.locals 7).toNat).foldr VLevel.imax v).isEquiv (A'.denoteLevel (s.locals 11))
  apply pwp_block
  refine pwp_loop Inv ?_ ?_
  · refine ⟨rfl, rfl, rfl, rfl, workStackBAgree_refl m, fun _ _ _ _ => rfl,
      by dsimp only; rw [hl7]; exact Nat.le_refl _,
      A, ArenaMono.refl A, hInv, hvV, ?_⟩
    dsimp only; rw [hl7, List.drop_eq_nil_of_le (by omega)]; exact hvEq
  · intro s ⟨hstk, hg6, hg10, hg41, hws, hlocK, hjLe, A1, hExt1, hInv1, hl11V, hl11Eq⟩
    cases s with | mk sloc sglob smem sstk =>
    dsimp only at hstk hg6 hg10 hg41 hws hlocK hjLe hl11V hl11Eq
    subst hstk
    apply pwp_localGet; apply pwp_i32Eqz
    apply pwp_brIf
    · intro hj0
      have hjZero : (sloc 7).toNat = 0 := by
        simp [Wasm.boolToU32] at hj0; rw [hj0]; rfl
      rw [hjZero, List.drop_zero] at hl11Eq
      apply pwp_localGet
      obtain ⟨spS, bdS, hES, hDS, hPS, hRS, hPwpS⟩ := O.mkSort_pwp A1 hInv1 (sloc 11) hl11V
      refine pwp_call hES hDS (by rw [hPS]; rfl) ?_
      simp only [List.nil_append]
      refine hPwpS.weaken ?_
      intro c1 st1 h1 hok1 res1 htr1
      rw [hRS] at htr1
      obtain ⟨sId, rfl⟩ := takeResults_one_eq htr1
      obtain ⟨_, hwsS, hg6S, hg10S, hg41S, A2, hExt2, hInv2, hsV, hsD⟩ := h1 hok1 sId htr1
      simp only [List.cons_append, List.nil_append]
      apply pwp_localSet
      refine hCont A2 (setAt sloc 13 sId) (ArenaMono.trans hExt1 hExt2) hInv2
        (workStackBAgree_trans hws hwsS) (hg6S.trans hg6) (hg10S.trans hg10) (hg41S.trans hg41)
        (fun k hk7 hk10 hk11 hk13 => by simp [setAt, hk13, hlocK k hk7 hk10 hk11])
        (by simp [setAt, hsV]) ⟨A1.denoteLevel (sloc 11), by simp [setAt, hsD], hl11Eq⟩
    · intro hjNz
      have hjPos : 0 < (sloc 7).toNat := by
        simp [Wasm.boolToU32] at hjNz
        cases h0 : (sloc 7).toNat with
        | zero => exact absurd (UInt32.toNat_inj.mp h0) hjNz
        | succ _ => omega
      have hj'Nat : (sloc 7 - 1).toNat = (sloc 7).toNat - 1 := u32_sub1_toNat hjPos
      have hj'Lt : (sloc 7 - 1).toNat < n.toNat := by omega
      have hsp3 : sloc 3 = spAux := by rw [hlocK 3 (by decide) (by decide) (by decide), hl3]
      apply pwp_localGet; apply pwp_i32Const; apply pwp_i32Sub; apply pwp_localSet
      apply pwp_localGet; apply pwp_localGet; apply pwp_i32Const; apply pwp_i32Shl; apply pwp_i32Add
      apply pwp_i32Load
      intro addr heff _
      have hloc3' : setAt sloc 7 (sloc 7 - 1) 3 = spAux := by simp [setAt, hsp3]
      have hloc7' : setAt sloc 7 (sloc 7 - 1) 7 = sloc 7 - 1 := by simp [setAt]
      rw [hloc3', hloc7'] at heff
      have ⟨_, hAddrLo, hAddrHi⟩ := wsB_slot_addr (base := spAux) (idx := sloc 7 - 1) hAuxLo (by omega)
      have h0 : effectiveAddr (spAux + ((sloc 7 - 1) <<< (2 &&& 31))) 0 =
          some (spAux + ((sloc 7 - 1) <<< (2 &&& 31))) := by
        unfold effectiveAddr; simp; omega
      rw [h0] at heff; cases heff
      let uId := smem.read32 (spAux + ((sloc 7 - 1) <<< (2 &&& 31)))
      have huRead : uId = m.read32 (spAux + (UInt32.ofNat (sloc 7 - 1).toNat <<< (2 &&& 31))) := by
        simp only [uId, UInt32.ofNat_toNat]
        exact read32_eq_of_workStackBAgree hws hAddrLo hAddrHi
      obtain ⟨huV0, huD0⟩ := hAuxValid (sloc 7 - 1).toNat hj'Lt
      have huV1 : A1.lvlValid uId := by rw [huRead]; exact (hExt1.2 _ huV0).1
      have huD1 : A1.denoteLevel uId = us[(sloc 7 - 1).toNat]'(by omega) := by
        rw [huRead, (hExt1.2 _ huV0).2, huD0]
      apply pwp_localSet
      apply pwp_localGet; apply pwp_i32Const
      obtain ⟨sp1, bd1, hE1, hD1, hP1, hR1, hPwp1⟩ := O.lvlSucc_pwp A1 hInv1 0 A1.lvl_zero_valid
      refine pwp_call hE1 hD1 (by rw [hP1]; rfl) ?_
      simp only [List.nil_append]
      refine hPwp1.weaken ?_
      intro c1 st1 h1 hok1 res1 htr1
      rw [hR1] at htr1
      obtain ⟨lOne, rfl⟩ := takeResults_one_eq htr1
      obtain ⟨_, hws1, hg61, hg101, hg411, A2, hExt2, hInv2, hlOneV, hlOneD⟩ := h1 hok1 lOne htr1
      simp only [List.cons_append, List.nil_append]
      have huV2 : A2.lvlValid uId := (hExt2.2 _ huV1).1
      obtain ⟨spE, bdE, hEE, hDE, hPE, hRE, hPwpE⟩ := O.lvlEquiv_pwp A2 hInv2 uId lOne huV2 hlOneV
      refine pwp_call hEE hDE (by rw [hPE]; rfl) ?_
      simp only [setAt, beq_self_eq_true, ↓reduceIte, List.nil_append]
      refine hPwpE.weaken ?_
      intro c2 st2 h2 hok2 res2 htr2
      rw [hRE] at htr2
      obtain ⟨eqR, rfl⟩ := takeResults_one_eq htr2
      obtain ⟨_, hws2, hg62, hg102, hg412, A3, hExt3, hInv3, hEqSound⟩ := h2 hok2 eqR htr2
      simp only [List.cons_append, List.nil_append]
      have hDropStep : us.drop (sloc 7 - 1).toNat = us[(sloc 7 - 1).toNat]'(by omega) :: us.drop (sloc 7).toNat := by
        have hEqIdx : (sloc 7).toNat = (sloc 7 - 1).toNat + 1 := by omega
        rw [hEqIdx, List.drop_eq_getElem_cons (by omega)]
      have hl11V2 : A2.lvlValid (sloc 11) := (hExt2.2 _ hl11V).1
      have hl11V3 : A3.lvlValid (sloc 11) := (hExt3.2 _ hl11V2).1
      have hl11D3 : A3.denoteLevel (sloc 11) = A1.denoteLevel (sloc 11) := by
        rw [(hExt3.2 _ hl11V2).2, (hExt2.2 _ hl11V).2]
      have huD2 : A2.denoteLevel uId = us[(sloc 7 - 1).toNat]'(by omega) := by
        rw [(hExt2.2 _ huV1).2, huD1]
      apply pwp_i32Eqz
      apply pwp_ifElse
      · intro _
        apply pwp_localGet; apply pwp_localGet
        obtain ⟨spI, bdI, hEI, hDI, hPI, hRI, hPwpI⟩ :=
          O.lvlImax_pwp A3 hInv3 uId (sloc 11) (hExt3.2 _ huV2).1 hl11V3
        refine pwp_call hEI hDI (by rw [hPI]; rfl) ?_
        simp only [setAt, show (11 == 10) = false by decide, show (11 == 7) = false by decide,
          beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, List.nil_append]
        refine hPwpI.weaken ?_
        intro c3 st3 h3 hok3 res3 htr3
        rw [hRI] at htr3
        obtain ⟨imId, rfl⟩ := takeResults_one_eq htr3
        obtain ⟨_, hws3, hg63, hg103, hg413, A4, hExt4, hInv4, himV, himD⟩ := h3 hok3 imId htr3
        simp only [List.cons_append, List.nil_append]
        apply pwp_localSet; apply pwp_nil; apply pwp_br
        refine ⟨rfl, hg63.trans (hg62.trans (hg61.trans hg6)),
          hg103.trans (hg102.trans (hg101.trans hg10)),
          hg413.trans (hg412.trans (hg411.trans hg41)),
          workStackBAgree_trans hws (workStackBAgree_trans hws1 (workStackBAgree_trans hws2 hws3)),
          fun k hk7 hk10 hk11 => by simp [setAt, hk7, hk10, hk11, hlocK k hk7 hk10 hk11],
          by dsimp only; simp [setAt]; omega,
          A4, ArenaMono.trans hExt1 (ArenaMono.trans hExt2 (ArenaMono.trans hExt3 hExt4)), hInv4,
          by dsimp only; simp [setAt, himV], ?_⟩
        dsimp only
        simp only [setAt, show (7 == 11) = false by decide, show (7 == 10) = false by decide,
          beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, himD]
        rw [hDropStep, List.foldr_cons, (hExt3.2 _ huV2).2, huD2, hl11D3]
        exact level_fold_imax_step hl11Eq (Or.inr rfl)
      · intro hIsEquiv
        have hEqNz : eqR ≠ 0 := by simp [Wasm.boolToU32] at hIsEquiv; exact hIsEquiv
        have huOne : (us[(sloc 7 - 1).toNat]'(by omega)).isEquiv (.succ .zero) := by
          have h := hEqSound hEqNz
          rw [huD2, hlOneD, A1.lvl_zero_eq] at h; exact h
        apply pwp_nil; apply pwp_br
        refine ⟨rfl, hg62.trans (hg61.trans hg6), hg102.trans (hg101.trans hg10),
          hg412.trans (hg411.trans hg41),
          workStackBAgree_trans hws (workStackBAgree_trans hws1 hws2),
          fun k hk7 hk10 hk11 => by simp [setAt, hk7, hk10, hlocK k hk7 hk10 hk11],
          by dsimp only; simp [setAt]; omega,
          A3, ArenaMono.trans hExt1 (ArenaMono.trans hExt2 hExt3), hInv3,
          by dsimp only; simp [setAt, hl11V3], ?_⟩
        dsimp only
        simp only [setAt, show (7 == 10) = false by decide, show (11 == 10) = false by decide,
          show (11 == 7) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hl11D3]
        rw [hDropStep, List.foldr_cons]
        exact level_fold_imax_step hl11Eq (Or.inl ⟨huOne, rfl⟩)

/-- **Lam Up-Loop Bytecode Theorem (lines 92–104 of `spec_240`)**:
    Directly verifies the real Wasm32 bytecode of the `Lam` abstraction + `ForallE`-wrapping loop
    over `ByteMem`, composing `Proofs.SubstAbstract.r2_abstract_range_triple` (func 136, ZERO
    assumed abstraction!) and `expr_mk_forall`. -/
theorem chk_infer_binder_up_lam_pwp
    {env : ModuleEnv} {envV : VEnv} {lctx : VLctx}
    (O : BinderOps env envV)
    {m g} (A : ArenaValid m g envV lctx) (hInv : O.inv A)
    (loc : Nat → UInt32) (spAux lctxBase n : UInt32) (bs : List (VName × VExpr × UInt32))
    (hl3 : loc 3 = spAux) (hl4 : loc 4 = lctxBase) (hl6 : loc 6 = n)
    (hbsLen : bs.length = n.toNat)
    (hAuxLo : 0x3B000000 ≤ spAux.toNat)
    (hAuxHi : spAux.toNat + n.toNat * 4 ≤ 0x3C000000)
    (hBaseBnd : lctxBase.toNat + n.toNat < 2 ^ 32)
    (hSzBnd : sizeOf (A.denoteExpr (loc 13)) + n.toNat < 2 ^ 32)
    (hAuxValid : ∀ (j : Nat) (hj : j < n.toNat),
      let bId := m.read32 (spAux + (UInt32.ofNat j <<< (2 &&& 31)))
      A.exprValid bId ∧
      ∃ bd, A.denoteExpr bId = .lam (bs[j]'(by omega)).1 (bs[j]'(by omega)).2.1 bd (bs[j]'(by omega)).2.2)
    (hresV : A.exprValid (loc 13))
    {tail : List Instr} {Q : CtrlPred}
    (hCont : ∀ {m' g'} (A' : ArenaValid m' g' envV lctx) (loc' : Nat → UInt32),
      ArenaMono A A' → O.inv A' → workStackBAgree m m' →
      g' 6 = g 6 → g' 10 = g 10 → g' 41 = g 41 →
      (∀ k, k ≠ 7 → k ≠ 13 → k ≠ 14 → loc' k = loc k) →
      A'.exprValid (loc' 13) →
      A'.denoteExpr (loc' 13) = wrapForall bs (abstractRange lctxBase.toNat n.toNat (A.denoteExpr (loc 13))) →
      PWP env tail ⟨loc', g', m', []⟩ Q) :
    PWP env
      (.localGet 13 :: .localGet 4 :: .localGet 6 :: .call FuncId.r2_abstract_range :: .localSet 13 ::
       .localGet 6 :: .localSet 7 ::
       .block .empty
         [.loop .empty
           [.localGet 7, .i32Eqz, .brIf 1,
            .localGet 7, .i32Const 1, .i32Sub, .localSet 7,
            .localGet 3, .localGet 7, .i32Const 2, .i32Shl, .i32Add, .i32Load 2 0, .localSet 14,
            .localGet 14, .call FuncId.chk_expr_a,
            .localGet 14, .call FuncId.chk_expr_b,
            .localGet 13,
            .localGet 14, .call FuncId.chk_expr_d,
            .call FuncId.expr_mk_forall, .localSet 13,
            .br 0]] :: tail)
      ⟨loc, g, m, []⟩ Q := by
  let resExpr := A.denoteExpr (loc 13)
  apply pwp_localGet; apply pwp_localGet; apply pwp_localGet
  refine pwp_call O.hEnv136 decode_spec_136 rfl ?_
  rw [hl4, hl6]
  have hAbsWP := r2_abstract_range_triple env envV lctx spAux n.toNat
    (O.substCtor lctx m g spAux n.toNat) O.hEnv80 O.hEnv135 (Or.inr (by omega))
    A (loc 13) lctxBase n hBaseBnd hSzBnd (O.substCtor_init A spAux n.toNat hInv)
    (O.freshEpoch A hInv) hresV _ rfl
  refine (PWP.of_wp hAbsWP).weaken ?_
  intro c0 st0 ⟨_, rAbs, hstk0, A0, hCInv0, hExt0, _, hrAbsV, hrAbsD⟩ _ res0 htr0
  obtain ⟨r0, rfl⟩ := takeResults_one_eq htr0
  change takeResults 1 st0.stack = some [r0] at htr0
  rw [hstk0] at htr0; simp [takeResults] at htr0; subst htr0
  obtain ⟨hInv0, hws0, hg60, hg100, hg410⟩ := O.substCtor_out A0 spAux n.toNat hCInv0
  simp only [List.cons_append, List.nil_append]
  apply pwp_localSet; apply pwp_localGet; apply pwp_localSet
  let Inv : StatePred := fun s =>
    s.stack = [] ∧ s.globals 6 = g 6 ∧ s.globals 10 = g 10 ∧ s.globals 41 = g 41 ∧
    workStackBAgree m s.mem ∧
    (∀ k, k ≠ 7 → k ≠ 13 → k ≠ 14 → s.locals k = loc k) ∧
    (s.locals 7).toNat ≤ n.toNat ∧
    ∃ A' : ArenaValid s.mem s.globals envV lctx,
      ArenaMono A A' ∧ O.inv A' ∧
      A'.exprValid (s.locals 13) ∧
      A'.denoteExpr (s.locals 13) =
        wrapForall (bs.drop (s.locals 7).toNat) (abstractRange lctxBase.toNat n.toNat resExpr)
  apply pwp_block
  refine pwp_loop Inv ?_ ?_
  · refine ⟨rfl, hg60, hg100, hg410, hws0,
      fun k hk7 hk13 _ => by simp [setAt, hk7, hk13],
      by dsimp only; simp [setAt, hl6], A0, ArenaMono.of_arenaExt hExt0, hInv0,
      by dsimp only; simp [setAt, hrAbsV], ?_⟩
    dsimp only
    simp only [setAt, show (13 == 7) = false by decide, show (6 == 13) = false by decide,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hl6]
    rw [List.drop_eq_nil_of_le (by omega), wrapForall]
    exact hrAbsD
  · intro s ⟨hstk, hg6, hg10, hg41, hws, hlocK, hjLe, A1, hExt1, hInv1, hr13V, hr13D⟩
    cases s with | mk sloc sglob smem sstk =>
    dsimp only at hstk hg6 hg10 hg41 hws hlocK hjLe hr13V hr13D
    subst hstk
    apply pwp_localGet; apply pwp_i32Eqz
    apply pwp_brIf
    · intro hj0
      have hjZero : (sloc 7).toNat = 0 := by simp [Wasm.boolToU32] at hj0; rw [hj0]; rfl
      rw [hjZero, List.drop_zero] at hr13D
      exact hCont A1 sloc hExt1 hInv1 hws hg6 hg10 hg41 hlocK hr13V hr13D
    · intro hjNz
      have hjPos : 0 < (sloc 7).toNat := by
        simp [Wasm.boolToU32] at hjNz
        cases h0 : (sloc 7).toNat with
        | zero => exact absurd (UInt32.toNat_inj.mp h0) hjNz
        | succ _ => omega
      have hj'Nat : (sloc 7 - 1).toNat = (sloc 7).toNat - 1 := u32_sub1_toNat hjPos
      have hj'Lt : (sloc 7 - 1).toNat < n.toNat := by omega
      have hsp3 : sloc 3 = spAux := by rw [hlocK 3 (by decide) (by decide) (by decide), hl3]
      apply pwp_localGet; apply pwp_i32Const; apply pwp_i32Sub; apply pwp_localSet
      apply pwp_localGet; apply pwp_localGet; apply pwp_i32Const; apply pwp_i32Shl; apply pwp_i32Add
      apply pwp_i32Load
      intro addr heff _
      have hloc3' : setAt sloc 7 (sloc 7 - 1) 3 = spAux := by simp [setAt, hsp3]
      have hloc7' : setAt sloc 7 (sloc 7 - 1) 7 = sloc 7 - 1 := by simp [setAt]
      rw [hloc3', hloc7'] at heff
      have ⟨_, hAddrLo, hAddrHi⟩ := wsB_slot_addr (base := spAux) (idx := sloc 7 - 1) hAuxLo (by omega)
      have h0 : effectiveAddr (spAux + ((sloc 7 - 1) <<< (2 &&& 31))) 0 =
          some (spAux + ((sloc 7 - 1) <<< (2 &&& 31))) := by
        unfold effectiveAddr; simp; omega
      rw [h0] at heff; cases heff
      let bId := smem.read32 (spAux + ((sloc 7 - 1) <<< (2 &&& 31)))
      have hbRead : bId = m.read32 (spAux + (UInt32.ofNat (sloc 7 - 1).toNat <<< (2 &&& 31))) := by
        simp only [bId, UInt32.ofNat_toNat]
        exact read32_eq_of_workStackBAgree hws hAddrLo hAddrHi
      obtain ⟨hbV0, bd0, hbD0⟩ := hAuxValid (sloc 7 - 1).toNat hj'Lt
      have hbV1 : A1.exprValid bId := by rw [hbRead]; exact (hExt1.1 _ hbV0).1
      have hbD1 : A1.denoteExpr bId =
          .lam (bs[(sloc 7 - 1).toNat]'(by omega)).1 (bs[(sloc 7 - 1).toNat]'(by omega)).2.1 bd0
            (bs[(sloc 7 - 1).toNat]'(by omega)).2.2 := by
        rw [hbRead, (hExt1.1 _ hbV0).2, hbD0]
      have hns := A1.expr_node_spec bId hbV1
      rw [hbD1] at hns
      obtain ⟨_, hnmEq, hdomV, hdomD, _, _, hbiEq⟩ := hns
      apply pwp_localSet
      apply pwp_localGet
      refine pwp_call O.hEnv207 decode_spec_207 rfl ?_
      simp only [setAt, beq_self_eq_true, ↓reduceIte, List.nil_append]
      refine exprField_pwp A1 hbV1 4 (by decide) ?_
      intro _ resA htrA
      obtain ⟨aVal, rfl⟩ := takeResults_one_eq htrA
      change takeResults 1 [smem.read32 (exprAddr bId + 4)] = some [aVal] at htrA
      simp [takeResults] at htrA; subst htrA
      simp only [List.cons_append, List.nil_append]
      apply pwp_localGet
      refine pwp_call O.hEnv208 decode_spec_208 rfl ?_
      simp only [setAt, beq_self_eq_true, ↓reduceIte, List.nil_append]
      refine exprField_pwp A1 hbV1 8 (by decide) ?_
      intro _ resB htrB
      obtain ⟨bVal, rfl⟩ := takeResults_one_eq htrB
      change takeResults 1 [smem.read32 (exprAddr bId + 8)] = some [bVal] at htrB
      simp [takeResults] at htrB; subst htrB
      simp only [List.cons_append, List.nil_append]
      apply pwp_localGet; apply pwp_localGet
      refine pwp_call O.hEnv210 decode_spec_210 rfl ?_
      simp only [setAt, beq_self_eq_true, ↓reduceIte, List.nil_append]
      refine exprField_pwp A1 hbV1 16 (by decide) ?_
      intro _ resD htrD
      obtain ⟨dVal, rfl⟩ := takeResults_one_eq htrD
      change takeResults 1 [smem.read32 (exprAddr bId + 16)] = some [dVal] at htrD
      simp [takeResults] at htrD; subst htrD
      simp only [List.cons_append, List.nil_append,
        show (13 == 14) = false by decide, show (13 == 7) = false by decide, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨spF, bdF, hEF, hDF, hPF, hRF, hPwpF⟩ :=
        O.mkForall_pwp A1 hInv1 (smem.read32 (exprAddr bId + 4)) (smem.read32 (exprAddr bId + 8))
          (sloc 13) (smem.read32 (exprAddr bId + 16)) hdomV hr13V
      refine pwp_call hEF hDF (by rw [hPF]; rfl) ?_
      simp only [List.nil_append]
      refine hPwpF.weaken ?_
      intro c2 st2 h2 hok2 res2 htr2
      rw [hRF] at htr2
      obtain ⟨fId, rfl⟩ := takeResults_one_eq htr2
      obtain ⟨_, hws2, hg62, hg102, hg412, A2, hExt2, hInv2, hfV, hfD⟩ := h2 hok2 fId htr2
      simp only [List.cons_append, List.nil_append]
      apply pwp_localSet; apply pwp_br
      have hDropStep : bs.drop (sloc 7 - 1).toNat = bs[(sloc 7 - 1).toNat]'(by omega) :: bs.drop (sloc 7).toNat := by
        have hEqIdx : (sloc 7).toNat = (sloc 7 - 1).toNat + 1 := by omega
        rw [hEqIdx, List.drop_eq_getElem_cons (by omega)]
      refine ⟨rfl, hg62.trans hg6, hg102.trans hg10, hg412.trans hg41,
        workStackBAgree_trans hws hws2,
        fun k hk7 hk13 hk14 => by simp [setAt, hk7, hk13, hk14, hlocK k hk7 hk13 hk14],
        by dsimp only; simp [setAt]; omega,
        A2, ArenaMono.trans hExt1 hExt2, hInv2, by dsimp only; simp [setAt, hfV], ?_⟩
      dsimp only
      simp only [setAt, show (7 == 13) = false by decide, show (7 == 14) = false by decide,
        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hfD, hnmEq, hdomD, hr13D, hbiEq]
      rw [hDropStep, wrapForall]

end Proofs.InferAppBinder
