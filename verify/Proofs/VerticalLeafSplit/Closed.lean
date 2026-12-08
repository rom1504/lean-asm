import Proofs.VerticalLeafSplit.Basic

namespace Proofs.VerticalLeaf

open Wasm Kernel Spec Generated.Vertical Proofs.VerticalCore Proofs.ByteSteps

theorem eval_chk_is_closed_sound {fuel : Nat} {m : ByteMem} {g : Nat → UInt32}
    {env : VEnv} {lctx : VLctx} (A : ArenaValid m g env lctx)
    {e : UInt32} (he : A.exprValid e)
    {c : Control} {st' : ByteState}
    (h : byteEvalInstrs verticalEnv fuel chkIsClosedInstrs
          { locals := initLocals [e], globals := g, mem := m, stack := [] } = .ok c st')
    (hres : st'.stack = [1]) :
    (A.denoteExpr e).isClosed ∧ st'.globals = g ∧ st'.mem = m := by
  unfold chkIsClosedInstrs at h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  simp only [initLocals, List.getD, List.getElem?_cons_zero, Option.getD_some] at h
  obtain ⟨fuel, _, h⟩ := step_i32Eqz h
  have hne0 : (e == 0) = false := beq_false_of_ne (A.expr_valid_ne0 e he)
  rw [hne0] at h
  obtain ⟨fb0, fuel, cb0, st0, _, _, hb0, hcont0⟩ := step_ifElse h
  rw [boolToU32_ne_zero] at hb0; simp only [Bool.false_eq_true, ↓reduceIte] at hb0
  obtain ⟨hcb0, rfl⟩ := step_nil hb0
  rcases hcont0 with ⟨_, h⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _⟩
  · obtain ⟨fuel, _, h⟩ := step_localGet h
    simp only [initLocals, List.getD, List.getElem?_cons_zero, Option.getD_some] at h
    obtain ⟨fc1, fuel, args1, cs1, res1, rv1, cc1, _, _, hpop1, _, hev1, htake1, h⟩ :=
      step_call (show verticalEnv 211 = some _ from rfl) decode_chk_expr_loose_bvar h
    simp only [popArgs] at hpop1; cases hpop1
    obtain ⟨_, hs1, hg1, hm1⟩ := eval_exprField (off := 24) (by decide) hev1
    rw [hs1] at htake1; simp only [takeResults] at htake1; cases htake1
    rw [hg1, hm1] at h; simp only [List.cons_append, List.nil_append] at h
    obtain ⟨fb1, fuel, cb1, st1, _, _, hb1, hcont1⟩ := step_ifElse h
    by_cases hlbr : (m.read32 (exprAddr e + 24) != 0) = true
    · rw [hlbr] at hb1; simp only [↓reduceIte] at hb1
      exfalso
      obtain ⟨fb1, _, hb1⟩ := step_i32Const hb1
      obtain ⟨fb1, _, hb1⟩ := step_localGet hb1
      obtain ⟨fb1, _, hb1⟩ := step_localGet hb1
      simp only [initLocals, List.getD, List.getElem?_cons_zero, Option.getD_some] at hb1
      obtain ⟨_, fb1, _, _, _, _, _, _, _, hpop2, _, hev2, htake2, hb1⟩ :=
        step_call (show verticalEnv 211 = some _ from rfl) decode_chk_expr_loose_bvar hb1
      simp only [popArgs] at hpop2; cases hpop2
      obtain ⟨_, hs2, _, _⟩ := eval_exprField (off := 24) (by decide) hev2
      rw [hs2] at htake2; simp only [takeResults] at htake2; cases htake2
      simp only [List.cons_append] at hb1
      obtain ⟨_, fb1, _, _, _, _, _, _, _, hpop3, _, _, htake3, hb1⟩ :=
        step_call (show verticalEnv 4 = some _ from rfl) decode_set_error hb1
      simp only [popArgs] at hpop3; cases hpop3
      simp only [takeResults] at htake3; cases htake3
      simp only [List.nil_append] at hb1
      obtain ⟨fb1, _, hb1⟩ := step_i32Const hb1
      obtain ⟨hcb1, rfl⟩ := step_ret hb1
      rcases hcont1 with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, _, rfl⟩
      · cases hcb1.symm.trans h0
      · cases hcb1.symm.trans h0
      · cases hcb1.symm.trans h0
      · simp at hres
    · simp only [Bool.not_eq_true] at hlbr
      rw [hlbr] at hb1; simp only [Bool.false_eq_true, ↓reduceIte] at hb1
      have hlbr0 : m.read32 (exprAddr e + 24) = 0 := Decidable.byContradiction fun hne => by
        have := bne_iff_ne.mpr hne; rw [this] at hlbr; cases hlbr
      obtain ⟨hcb1, rfl⟩ := step_nil hb1
      rcases hcont1 with ⟨_, h⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _⟩
      · obtain ⟨fuel, _, h⟩ := step_localGet h
        simp only [initLocals, List.getD, List.getElem?_cons_zero, Option.getD_some] at h
        obtain ⟨fc2, fuel, args2, cs2, res2, rv2, cc2, _, _, hpop2, _, hev2, htake2, h⟩ :=
          step_call (show verticalEnv 212 = some _ from rfl) decode_chk_expr_flags h
        simp only [popArgs] at hpop2; cases hpop2
        obtain ⟨_, hs2, hg2, hm2⟩ := eval_exprField (off := 28) (by decide) hev2
        rw [hs2] at htake2; simp only [takeResults] at htake2; cases htake2
        rw [hg2, hm2] at h; simp only [List.cons_append, List.nil_append] at h
        obtain ⟨fuel, _, h⟩ := step_i32Const h
        obtain ⟨fuel, _, h⟩ := step_i32And h
        obtain ⟨fb2, fuel, cb2, st2, _, _, hb2, hcont2⟩ := step_ifElse h
        by_cases hfv : ((m.read32 (exprAddr e + 28) &&& 1) != 0) = true
        · rw [hfv] at hb2; simp only [↓reduceIte] at hb2
          exfalso
          obtain ⟨fb2, _, hb2⟩ := step_i32Const hb2
          obtain ⟨fb2, _, hb2⟩ := step_localGet hb2
          obtain ⟨fb2, _, hb2⟩ := step_i32Const hb2
          obtain ⟨_, fb2, _, _, _, _, _, _, _, hpop3, _, _, htake3, hb2⟩ :=
            step_call (show verticalEnv 4 = some _ from rfl) decode_set_error hb2
          simp only [popArgs] at hpop3; cases hpop3
          simp only [takeResults] at htake3; cases htake3
          simp only [List.nil_append] at hb2
          obtain ⟨fb2, _, hb2⟩ := step_i32Const hb2
          obtain ⟨hcb2, rfl⟩ := step_ret hb2
          rcases hcont2 with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, _, rfl⟩
          · cases hcb2.symm.trans h0
          · cases hcb2.symm.trans h0
          · cases hcb2.symm.trans h0
          · simp at hres
        · simp only [Bool.not_eq_true] at hfv
          rw [hfv] at hb2; simp only [Bool.false_eq_true, ↓reduceIte] at hb2
          have hfv0 : (m.read32 (exprAddr e + 28) &&& 1) = 0 := Decidable.byContradiction fun hne => by
            have := bne_iff_ne.mpr hne; rw [this] at hfv; cases hfv
          obtain ⟨hcb2, rfl⟩ := step_nil hb2
          rcases hcont2 with ⟨_, h⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _⟩
          · obtain ⟨fuel, _, h⟩ := step_i32Const h
            obtain ⟨_, rfl⟩ := step_nil h
            exact ⟨⟨(A.lbr_eq_zero_iff e he).mp hlbr0, (A.fvar_eq_zero_iff e he).mp hfv0⟩, rfl, rfl⟩
          · cases hcb2.symm.trans h0
          · cases hcb2.symm.trans h0
          · cases hcb2.symm.trans h0
      · cases hcb1.symm.trans h0
      · cases hcb1.symm.trans h0
      · cases hcb1.symm.trans h0
  · cases hcb0.symm.trans h0
  · cases hcb0.symm.trans h0
  · cases hcb0.symm.trans h0

/-- Top-level `byteExecRaw` soundness of `$chk_is_closed` (func 218) over `ByteMem`. -/
theorem chk_is_closed_sound {fuel : Nat} {m m' : ByteMem} {g g' : Nat → UInt32}
    {env : VEnv} {lctx : VLctx} (A : ArenaValid m g env lctx)
    {e : UInt32} (he : A.exprValid e)
    (h : byteExecRaw verticalEnv fuel rawBody_chk_is_closed [e] g m = some ([1], g', m')) :
    (A.denoteExpr e).isClosed ∧ g' = g ∧ m' = m := by
  obtain ⟨_, st', _, hev, hst, hg, hm⟩ := byteExecRaw_inv decode_chk_is_closed h
  obtain ⟨hcl, hg', hm'⟩ := eval_chk_is_closed_sound A he hev hst
  exact ⟨hcl, hg.symm.trans hg', hm.symm.trans hm'⟩

end Proofs.VerticalLeaf
