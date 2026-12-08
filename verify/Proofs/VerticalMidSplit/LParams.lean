import Proofs.VerticalMidSplit.Decode

namespace Proofs.VerticalMid

open Wasm Kernel Spec Generated.Vertical Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf

-- =============================================================================
-- 4. `$chk_lparams_unique` (func 219): Nested-Loop `Nodup` Soundness
-- =============================================================================

/-- Inner loop of `$chk_lparams_unique`: either returns `[0]` on a duplicate, or
    exits with `c = .br 0` and `x ∉ readU32ListFrom m off j n.toNat`. -/
theorem eval_chk_lparams_unique_inner {m : ByteMem} {g : Nat → UInt32} (off n x : UInt32) :
    ∀ (fuel : Nat) (j : Nat) (loc : Nat → UInt32) (c : Control) (st' : ByteState),
      loc 0 = off →
      loc 1 = n →
      loc 3 = UInt32.ofNat j →
      loc 4 = x →
      j ≤ n.toNat →
      byteEvalInstr verticalEnv fuel (.loop .empty lparamsInnerBody) ⟨loc, g, m, []⟩ = .ok c st' →
      (c = .ret ∧ st'.stack = [0]) ∨
      (c = .br 0 ∧ st'.globals = g ∧ st'.mem = m ∧ st'.stack = [] ∧
       st'.locals 0 = off ∧ st'.locals 1 = n ∧ st'.locals 2 = loc 2 ∧
       x ∉ readU32ListFrom m off j n.toNat) := by
  intro fuel
  refine Nat.strongRecOn fuel ?_
  intro fuel ih j loc c st' hl0 hl1 hl3 hl4 hjLe hloop
  obtain ⟨fb, cb, st1, hlt, hb, hcont⟩ := step_loop_instr hloop
  unfold lparamsInnerBody at hb
  obtain ⟨fb, _, hb⟩ := step_localGet hb
  obtain ⟨fb, _, hb⟩ := step_localGet hb
  rw [hl1, hl3] at hb
  obtain ⟨fb, _, hb⟩ := step_i32GeU hb
  have hnLt : n.toNat < 2 ^ 32 := n.toBitVec.isLt
  have hjNat : (UInt32.ofNat j).toNat = j := by
    rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  by_cases hjEq : j = n.toNat
  · subst hjEq
    have hge : decide (n ≤ UInt32.ofNat n.toNat) = true := by
      rw [decide_eq_true_iff]; show n.toNat ≤ (UInt32.ofNat n.toNat).toNat; omega
    rw [hge] at hb
    rcases step_brIf hb with ⟨_, rfl, rfl⟩ | ⟨habs, _, _, _⟩
    · rcases hcont with ⟨h0, _, _⟩ | ⟨h0, _⟩ | ⟨d, hd, rfl, rfl⟩ | ⟨h0, _, _⟩
      · cases h0
      · cases h0
      · cases hd
        right; refine ⟨rfl, rfl, rfl, rfl, hl0, hl1, rfl, ?_⟩
        unfold readU32ListFrom; simp
      · cases h0
    · simp [boolToU32] at habs
  · have hgeF : decide (n ≤ UInt32.ofNat j) = false := by
      rw [decide_eq_false_iff_not]; show ¬(n.toNat ≤ (UInt32.ofNat j).toNat); omega
    rw [hgeF] at hb
    rcases step_brIf hb with ⟨habs, _, _⟩ | ⟨_, fb, _, hb⟩
    · simp [boolToU32] at habs
    · obtain ⟨fb, _, hb⟩ := step_localGet hb; rw [hl4] at hb
      obtain ⟨fb, _, hb⟩ := step_localGet hb; rw [hl0] at hb
      obtain ⟨fb, _, hb⟩ := step_localGet hb; rw [hl3] at hb
      obtain ⟨fb, _, hb⟩ := step_i32Const hb
      obtain ⟨fb, _, hb⟩ := step_i32Shl hb
      obtain ⟨fb, _, hb⟩ := step_i32Add hb
      have h2 : (2 &&& 31 : UInt32) = 2 := rfl
      rw [h2] at hb
      obtain ⟨fb, _, hb⟩ := step_i32Load0 hb
      obtain ⟨fb, _, hb⟩ := step_i32Eq hb
      obtain ⟨fb1, fb, cb1, st2, _, _, hb1, hcont1⟩ := step_ifElse hb
      rw [boolToU32_ne_zero] at hb1
      let y := m.read32 (off + (UInt32.ofNat j <<< 2))
      by_cases hxy : (x == y) = true
      · rw [hxy] at hb1; simp only [↓reduceIte] at hb1
        obtain ⟨fb1, _, hb1⟩ := step_i32Const hb1
        obtain ⟨fb1, _, hb1⟩ := step_localGet hb1
        obtain ⟨fb1, _, hb1⟩ := step_localGet hb1
        -- `.call FuncId.set_error` (`$set_error`, 3 params -> 0 results) followed by `.i32Const 0, .ret`
        rcases fb1 with _ | _ | fb1'
        · simp [byteEvalInstrs] at hb1
        · simp [byteEvalInstrs, byteEvalInstr] at hb1
        · simp only [byteEvalInstrs, byteEvalInstr] at hb1
          have h4spec : verticalEnv FuncId.set_error =
              some { numParams := 3, numResults := 0, rawBytes := rawBody_set_error } := rfl
          rw [h4spec] at hb1; dsimp only at hb1
          simp only [popArgs] at hb1
          cases hdec4 : Decode.decodeBody rawBody_set_error with
          | none => rw [hdec4] at hb1; simp at hb1
          | some body4 =>
            rw [hdec4] at hb1; dsimp only at hb1
            cases hev4 : byteEvalInstrs verticalEnv fb1' body4.instrs _ with
            | trap msg => rw [hev4] at hb1; simp at hb1
            | ok c4 st4 =>
              rw [hev4] at hb1
              cases c4 with
              | br d => simp at hb1
              | normal =>
                simp only [takeResults, List.nil_append] at hb1
                change byteEvalInstrs verticalEnv (fb1' + 1) [.i32Const 0, .ret] _ = _ at hb1
                obtain ⟨fb1', _, hb1⟩ := step_i32Const hb1
                obtain ⟨hcb1, rfl⟩ := step_ret hb1
                rcases hcont1 with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, rfl, rfl⟩
                · cases hcb1.symm.trans h0
                · cases hcb1.symm.trans h0
                · cases hcb1.symm.trans h0
                · rcases hcont with ⟨h0, _, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, rfl, rfl⟩
                  · cases h0
                  · cases h0
                  · cases h0
                  · exact Or.inl ⟨rfl, rfl⟩
              | ret =>
                simp only [takeResults, List.nil_append] at hb1
                change byteEvalInstrs verticalEnv (fb1' + 1) [.i32Const 0, .ret] _ = _ at hb1
                obtain ⟨fb1', _, hb1⟩ := step_i32Const hb1
                obtain ⟨hcb1, rfl⟩ := step_ret hb1
                rcases hcont1 with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, rfl, rfl⟩
                · cases hcb1.symm.trans h0
                · cases hcb1.symm.trans h0
                · cases hcb1.symm.trans h0
                · rcases hcont with ⟨h0, _, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, rfl, rfl⟩
                  · cases h0
                  · cases h0
                  · cases h0
                  · exact Or.inl ⟨rfl, rfl⟩
      · simp only [Bool.not_eq_true] at hxy
        rw [hxy] at hb1; simp only [Bool.false_eq_true, ↓reduceIte] at hb1
        have hneXY : x ≠ y := fun h => by rw [h, beq_self_eq_true] at hxy; cases hxy
        obtain ⟨hcb1, rfl⟩ := step_nil hb1
        rcases hcont1 with ⟨_, hb⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _⟩
        · obtain ⟨fb, _, hb⟩ := step_localGet hb; rw [hl3] at hb
          obtain ⟨fb, _, hb⟩ := step_i32Const hb
          obtain ⟨fb, _, hb⟩ := step_i32Add hb
          obtain ⟨fb, _, hb⟩ := step_localSet hb
          obtain ⟨hcb, rfl⟩ := step_br hb
          rcases hcont with ⟨h0, _, _⟩ | ⟨_, hrec⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _⟩
          · cases hcb.symm.trans h0
          · have hj1 : UInt32.ofNat j + 1 = UInt32.ofNat (j + 1) := by
              apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
              change (UInt32.ofNat j + 1).toNat = (UInt32.ofNat (j + 1)).toNat
              rw [UInt32.toNat_add, hjNat, UInt32.toNat_ofNat']
              have h1 : (1 : UInt32).toNat = 1 := rfl
              rw [h1, Nat.mod_eq_of_lt (by omega)]
            rcases ih _ hlt (j + 1) _ c st'
                (by simp only [setAt, hl0]; rfl)
                (by simp only [setAt, hl1]; rfl)
                (by show UInt32.ofNat j + 1 = UInt32.ofNat (j + 1); exact hj1)
                (by simp only [setAt, hl4]; rfl)
                (by omega) hrec with hret0 | ⟨hc', hg', hm', hstk', hl0', hl1', hl2', hnotmem⟩
            · exact Or.inl hret0
            · right; refine ⟨hc', hg', hm', hstk', hl0', hl1', hl2', ?_⟩
              unfold readU32ListFrom
              rw [dif_pos (by omega : j < n.toNat)]
              simp only [List.mem_cons, not_or]
              exact ⟨hneXY, hnotmem⟩
          · cases hcb.symm.trans h0
          · cases hcb.symm.trans h0
        · cases hcb1.symm.trans h0
        · cases hcb1.symm.trans h0
        · cases hcb1.symm.trans h0

/-- Outer loop of `$chk_lparams_unique`: either returns `[0]` on a duplicate, or
    exits with `c = .br 0` and `(readU32ListFrom m off i n.toNat).Nodup`! -/
theorem eval_chk_lparams_unique_outer {m : ByteMem} {g : Nat → UInt32} (off n : UInt32) :
    ∀ (fuel : Nat) (i : Nat) (loc : Nat → UInt32) (c : Control) (st' : ByteState),
      loc 0 = off →
      loc 1 = n →
      loc 2 = UInt32.ofNat i →
      i ≤ n.toNat →
      byteEvalInstr verticalEnv fuel (.loop .empty lparamsOuterBody) ⟨loc, g, m, []⟩ = .ok c st' →
      (c = .ret ∧ st'.stack = [0]) ∨
      (c = .br 0 ∧ st'.globals = g ∧ st'.mem = m ∧ st'.stack = [] ∧
       (readU32ListFrom m off i n.toNat).Nodup) := by
  intro fuel
  refine Nat.strongRecOn fuel ?_
  intro fuel ih i loc c st' hl0 hl1 hl2 hiLe hloop
  obtain ⟨fb, cb, st1, hlt, hb, hcont⟩ := step_loop_instr hloop
  unfold lparamsOuterBody at hb
  obtain ⟨fb, _, hb⟩ := step_localGet hb
  obtain ⟨fb, _, hb⟩ := step_localGet hb
  rw [hl1, hl2] at hb
  obtain ⟨fb, _, hb⟩ := step_i32GeU hb
  have hnLt : n.toNat < 2 ^ 32 := n.toBitVec.isLt
  have hiNat : (UInt32.ofNat i).toNat = i := by
    rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  by_cases hiEq : i = n.toNat
  · subst hiEq
    have hge : decide (n ≤ UInt32.ofNat n.toNat) = true := by
      rw [decide_eq_true_iff]; show n.toNat ≤ (UInt32.ofNat n.toNat).toNat; omega
    rw [hge] at hb
    rcases step_brIf hb with ⟨_, rfl, rfl⟩ | ⟨habs, _, _, _⟩
    · rcases hcont with ⟨h0, _, _⟩ | ⟨h0, _⟩ | ⟨d, hd, rfl, rfl⟩ | ⟨h0, _, _⟩
      · cases h0
      · cases h0
      · cases hd
        right; refine ⟨rfl, rfl, rfl, rfl, ?_⟩
        unfold readU32ListFrom; simp
      · cases h0
    · simp [boolToU32] at habs
  · have hgeF : decide (n ≤ UInt32.ofNat i) = false := by
      rw [decide_eq_false_iff_not]; show ¬(n.toNat ≤ (UInt32.ofNat i).toNat); omega
    rw [hgeF] at hb
    rcases step_brIf hb with ⟨habs, _, _⟩ | ⟨_, fb, _, hb⟩
    · simp [boolToU32] at habs
    · obtain ⟨fb, _, hb⟩ := step_localGet hb; rw [hl0] at hb
      obtain ⟨fb, _, hb⟩ := step_localGet hb; rw [hl2] at hb
      obtain ⟨fb, _, hb⟩ := step_i32Const hb
      obtain ⟨fb, _, hb⟩ := step_i32Shl hb
      obtain ⟨fb, _, hb⟩ := step_i32Add hb
      have h2 : (2 &&& 31 : UInt32) = 2 := rfl
      rw [h2] at hb
      obtain ⟨fb, _, hb⟩ := step_i32Load0 hb
      obtain ⟨fb, _, hb⟩ := step_localSet hb
      let x := m.read32 (off + (UInt32.ofNat i <<< 2))
      let loc4 := setAt loc 4 x
      obtain ⟨fb, _, hb⟩ := step_localGet hb
      have hl4_2 : setAt loc 4 x 2 = UInt32.ofNat i := hl2
      rw [hl4_2] at hb
      obtain ⟨fb, _, hb⟩ := step_i32Const hb
      obtain ⟨fb, _, hb⟩ := step_i32Add hb
      obtain ⟨fb, _, hb⟩ := step_localSet hb
      have hi1 : UInt32.ofNat i + 1 = UInt32.ofNat (i + 1) := by
        apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        change (UInt32.ofNat i + 1).toNat = (UInt32.ofNat (i + 1)).toNat
        rw [UInt32.toNat_add, hiNat, UInt32.toNat_ofNat']
        have h1 : (1 : UInt32).toNat = 1 := rfl
        rw [h1, Nat.mod_eq_of_lt (by omega)]
      obtain ⟨fbb, fb, cbb, stb, _, _, hbb, hcontb⟩ := step_block hb
      obtain ⟨fl, _, cl, stl, _, _, hlp, hcontl⟩ := step_loop_head hbb
      rcases eval_chk_lparams_unique_inner off n x fl (i + 1) _ cl stl
          (by simp only [setAt, loc4, hl0]; rfl)
          (by simp only [setAt, loc4, hl1]; rfl)
          (by show UInt32.ofNat i + 1 = UInt32.ofNat (i + 1); exact hi1)
          (by simp only [setAt, loc4]; rfl)
          (by omega) hlp with ⟨rfl, hst0⟩ | ⟨hcl, hgl, hml, hstkl, hl0', hl1', hl2', hnotmem⟩
      · rcases hcontl with ⟨h0, _⟩ | ⟨_, rfl, rfl⟩
        · cases h0
        · rcases hcontb with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, rfl, rfl⟩
          · cases h0
          · cases h0
          · cases h0
          · rcases hcont with ⟨h0, _, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, rfl, rfl⟩
            · cases h0
            · cases h0
            · cases h0
            · exact Or.inl ⟨rfl, hst0⟩
      · subst hcl
        rcases hcontl with ⟨h0, _⟩ | ⟨_, rfl, rfl⟩
        · cases h0
        · rcases hcontb with ⟨h0, _⟩ | ⟨_, hb⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _⟩
          · cases h0
          · rcases stb with ⟨locl, gl, ml, stkl⟩
            simp only at hgl hml hstkl hl0' hl1' hl2'
            subst hgl; subst hml; subst hstkl
            obtain ⟨fb, _, hb⟩ := step_localGet hb; rw [hl2'] at hb
            obtain ⟨fb, _, hb⟩ := step_i32Const hb
            obtain ⟨fb, _, hb⟩ := step_i32Add hb
            obtain ⟨fb, _, hb⟩ := step_localSet hb
            obtain ⟨hcb, rfl⟩ := step_br hb
            rcases hcont with ⟨h0, _, _⟩ | ⟨_, hrec⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _⟩
            · cases hcb.symm.trans h0
            · rcases ih _ hlt (i + 1) _ c st'
                  (by simp only [setAt, hl0']; rfl)
                  (by simp only [setAt, hl1']; rfl)
                  (by simp only [setAt, hl2]; exact hi1)
                  (by omega) hrec with hret0 | ⟨hc', hg', hm', hstk', hnodup⟩
              · exact Or.inl hret0
              · right; refine ⟨hc', hg', hm', hstk', ?_⟩
                unfold readU32ListFrom
                rw [dif_pos (by omega : i < n.toNat)]
                exact List.nodup_cons.mpr ⟨hnotmem, hnodup⟩
            · cases hcb.symm.trans h0
            · cases hcb.symm.trans h0
          · cases h0
          · cases h0

/-- Top-level `byteExecRaw` soundness for `$chk_lparams_unique` (func 219):
    if it returns `[1]`, then `(readU32ListFrom m off 0 n.toNat).Nodup` holds! -/
theorem chk_lparams_unique_sound {fuel : Nat} {m m' : ByteMem} {g g' : Nat → UInt32}
    {off n : UInt32}
    (h : byteExecRaw verticalEnv fuel rawBody_chk_lparams_unique [off, n] g m = some ([1], g', m')) :
    (readU32ListFrom m off 0 n.toNat).Nodup ∧ g' = g ∧ m' = m := by
  obtain ⟨c, st', _, hev, hstk, rfl, rfl⟩ := byteExecRaw_inv decode_chk_lparams_unique h
  unfold chkLparamsUniqueInstrs at hev
  obtain ⟨fuel, _, hev⟩ := step_i32Const hev
  obtain ⟨fuel, _, hev⟩ := step_localSet hev
  obtain ⟨fbb, fuel, cbb, stb, _, _, hbb, hcontb⟩ := step_block hev
  obtain ⟨fl, _, cl, stl, _, _, hlp, hcontl⟩ := step_loop_head hbb
  rcases eval_chk_lparams_unique_outer off n fl 0 _ cl stl
      (by rfl) (by rfl) (by rfl) (Nat.zero_le _) hlp with ⟨rfl, hst0⟩ | ⟨hcl, hgl, hml, hstkl, hnodup⟩
  · rcases hcontl with ⟨h0, _⟩ | ⟨_, rfl, rfl⟩
    · cases h0
    · rcases hcontb with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, rfl, rfl⟩
      · cases h0
      · cases h0
      · cases h0
      · rw [hst0] at hstk; cases hstk
  · subst hcl
    rcases hcontl with ⟨h0, _⟩ | ⟨_, rfl, rfl⟩
    · cases h0
    · rcases hcontb with ⟨h0, _⟩ | ⟨_, hev⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _⟩
      · cases h0
      · rcases stb with ⟨locl, gl, ml, stkl⟩
        simp only at hgl hml hstkl
        subst hgl; subst hml; subst hstkl
        obtain ⟨fuel, _, hev⟩ := step_i32Const hev
        obtain ⟨_, rfl⟩ := step_nil hev
        exact ⟨hnodup, rfl, rfl⟩
      · cases h0
      · cases h0

-- =============================================================================
-- 5. `$chk_expr_lparams_ok` (func 221): Non-Level-Param Fast Path
-- =============================================================================

/-- `$chk_expr_lparams_ok` (func 221): when `exprHasLpBit m e = false` (no level params),
    if `byteExecRaw` returns `[1]`, then `VExpr.lparamsOk lps (A.denoteExpr e)`
    for ANY `lps : List VName` and state is unchanged! -/
theorem chk_expr_lparams_ok_no_lp {fuel : Nat} {m m' : ByteMem} {g g' : Nat → UInt32}
    {env : VEnv} {lctx : VLctx} (A : ArenaValid m g env lctx)
    {e lpsOff lpsCnt : UInt32} (hv : A.exprValid e) (hnoLp : exprHasLpBit m e = false)
    (lps : List VName)
    (h : byteExecRaw verticalEnv fuel rawBody_chk_expr_lparams_ok [e, lpsOff, lpsCnt] g m =
          some ([1], g', m')) :
    VExpr.lparamsOk lps (A.denoteExpr e) ∧ g' = g ∧ m' = m := by
  obtain ⟨rest, hdec⟩ := decode_chk_expr_lparams_ok_prefix
  obtain ⟨c, st', _, hev, hstk, rfl, rfl⟩ := byteExecRaw_inv hdec h
  have hhasLpF : (A.denoteExpr e).hasLevelParam = false := by
    rw [← A.expr_lp_sound e hv]; exact hnoLp
  have hok : VExpr.lparamsOk lps (A.denoteExpr e) :=
    VExpr.lparamsOk_of_no_lp lps (A.denoteExpr e) hhasLpF
  simp only [List.cons_append, List.nil_append] at hev
  obtain ⟨fuel, _, hev⟩ := step_localGet hev
  have hl0 : initLocals [e, lpsOff, lpsCnt] 0 = e := rfl
  rw [hl0] at hev
  obtain ⟨fuel, _, hev⟩ := step_i32Eqz hev
  obtain ⟨fb0, fuel, cb0, st0, _, _, hb0, hcont0⟩ := step_ifElse hev
  rw [boolToU32_ne_zero] at hb0
  by_cases he0 : (e == 0) = true
  · rw [he0] at hb0; simp only [↓reduceIte] at hb0
    obtain ⟨fb0, _, hb0⟩ := step_i32Const hb0
    obtain ⟨hcb0, rfl⟩ := step_ret hb0
    rcases hcont0 with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, _, rfl⟩
    · cases hcb0.symm.trans h0
    · cases hcb0.symm.trans h0
    · cases hcb0.symm.trans h0
    · exact ⟨hok, rfl, rfl⟩
  · simp only [Bool.not_eq_true] at he0
    rw [he0] at hb0; simp only [Bool.false_eq_true, ↓reduceIte] at hb0
    obtain ⟨hcb0, rfl⟩ := step_nil hb0
    rcases hcont0 with ⟨_, hev⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _⟩
    · obtain ⟨fuel, _, hev⟩ := step_localGet hev
      rw [hl0] at hev
      obtain ⟨_, fuel, _, _, _, _, _, _, _, hpop, _, hev47, htake47, hev⟩ :=
        step_call (show verticalEnv 49 = some _ from rfl) decode_expr_get_has_lp hev
      simp only [popArgs] at hpop; cases hpop
      obtain ⟨_, hs47, hg47, hm47⟩ := eval_expr_get_has_lp hev47
      rw [hs47] at htake47; simp only [takeResults] at htake47; cases htake47
      rw [hg47, hm47] at hev; simp only [List.cons_append, List.nil_append] at hev
      obtain ⟨fuel, _, hev⟩ := step_i32Eqz hev
      obtain ⟨fb1, fuel, cb1, st1, _, _, hb1, hcont1⟩ := step_ifElse hev
      rw [boolToU32_ne_zero] at hb1
      have hbit0 : ((((m.read8 ((0x62000000 : UInt32) + (e >>> 3))).toUInt32 >>> (e &&& 7)) &&& 1) == 0) = true := by
        unfold exprHasLpBit at hnoLp
        cases hb : (((m.read8 ((0x62000000 : UInt32) + (e >>> 3))).toUInt32 >>> (e &&& 7)) &&& 1 == 0)
        · have hne : (((m.read8 ((0x62000000 : UInt32) + (e >>> 3))).toUInt32 >>> (e &&& 7)) &&& 1 != 0) = true := by
            simp [bne, hb]
          rw [hne] at hnoLp; cases hnoLp
        · rfl
      rw [hbit0] at hb1; simp only [↓reduceIte] at hb1
      obtain ⟨fb1, _, hb1⟩ := step_i32Const hb1
      obtain ⟨hcb1, rfl⟩ := step_ret hb1
      rcases hcont1 with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, _, rfl⟩
      · cases hcb1.symm.trans h0
      · cases hcb1.symm.trans h0
      · cases hcb1.symm.trans h0
      · exact ⟨hok, rfl, rfl⟩
    · cases hcb0.symm.trans h0
    · cases hcb0.symm.trans h0
    · cases hcb0.symm.trans h0

-- =============================================================================
-- 6. `$r2_subst_levels` (func 141) → `$expr_subst_levels` (func 85)
-- =============================================================================

/-- `$expr_subst_levels` (func 85) fast path: when `n = 0` or `exprHasLpBit m e = false`,
    returns `[e]` with unchanged globals & memory! -/
theorem eval_expr_subst_levels_no_lp {fuel : Nat} {m : ByteMem} {g : Nat → UInt32}
    {e paramsOff lvlsOff n : UInt32}
    (hfast : n = 0 ∨ exprHasLpBit m e = false)
    {c : Control} {st' : ByteState} {rest : List Instr}
    (h : byteEvalInstrs verticalEnv fuel
          ([.localGet 3, .i32Eqz, .ifElse .empty [.localGet 0, .ret] [],
            .i32Const 0x06800000, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .localSet 4,
            .localGet 0, .call FuncId.expr_get_has_lp, .i32Eqz, .ifElse .empty [.localGet 0, .ret] []] ++ rest)
          { locals := initLocals [e, paramsOff, lvlsOff, n], globals := g, mem := m, stack := [] } =
          .ok c st') :
    c = .ret ∧ st'.stack = [e] ∧ st'.globals = g ∧ st'.mem = m := by
  simp only [List.cons_append, List.nil_append] at h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  have hl3 : initLocals [e, paramsOff, lvlsOff, n] 3 = n := rfl
  rw [hl3] at h
  obtain ⟨fuel, _, h⟩ := step_i32Eqz h
  obtain ⟨fb0, fuel, cb0, st0, _, _, hb0, hcont0⟩ := step_ifElse h
  rw [boolToU32_ne_zero] at hb0
  by_cases hn0 : (n == 0) = true
  · rw [hn0] at hb0; simp only [↓reduceIte] at hb0
    obtain ⟨fb0, _, hb0⟩ := step_localGet hb0
    obtain ⟨hcb0, rfl⟩ := step_ret hb0
    rcases hcont0 with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, rfl, rfl⟩
    · cases hcb0.symm.trans h0
    · cases hcb0.symm.trans h0
    · cases hcb0.symm.trans h0
    · exact ⟨rfl, rfl, rfl, rfl⟩
  · simp only [Bool.not_eq_true] at hn0
    rw [hn0] at hb0; simp only [Bool.false_eq_true, ↓reduceIte] at hb0
    have hnoLp : exprHasLpBit m e = false := by
      rcases hfast with rfl | hf
      · cases hn0
      · exact hf
    obtain ⟨hcb0, rfl⟩ := step_nil hb0
    rcases hcont0 with ⟨_, h⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _⟩
    · obtain ⟨fuel, _, h⟩ := step_i32Const h
      obtain ⟨fuel, _, h⟩ := step_localGet h
      obtain ⟨fuel, _, h⟩ := step_i32Const h
      obtain ⟨fuel, _, h⟩ := step_i32Shl h
      obtain ⟨fuel, _, h⟩ := step_i32Add h
      obtain ⟨fuel, _, h⟩ := step_localSet h
      obtain ⟨fuel, _, h⟩ := step_localGet h
      have hl0 : setAt (initLocals [e, paramsOff, lvlsOff, n]) 4
          ((0x06800000 : UInt32) + (initLocals [e, paramsOff, lvlsOff, n] 0 <<< (5 &&& 31))) 0 = e := rfl
      rw [hl0] at h
      obtain ⟨_, fuel, _, _, _, _, _, _, _, hpop, _, hev47, htake47, h⟩ :=
        step_call (show verticalEnv 49 = some _ from rfl) decode_expr_get_has_lp h
      simp only [popArgs] at hpop; cases hpop
      obtain ⟨_, hs47, hg47, hm47⟩ := eval_expr_get_has_lp hev47
      rw [hs47] at htake47; simp only [takeResults] at htake47; cases htake47
      rw [hg47, hm47] at h; simp only [List.cons_append, List.nil_append] at h
      obtain ⟨fuel, _, h⟩ := step_i32Eqz h
      obtain ⟨fb1, fuel, cb1, st1, _, _, hb1, hcont1⟩ := step_ifElse h
      rw [boolToU32_ne_zero] at hb1
      have hbit0 : ((((m.read8 ((0x62000000 : UInt32) + (e >>> 3))).toUInt32 >>> (e &&& 7)) &&& 1) == 0) = true := by
        unfold exprHasLpBit at hnoLp
        cases hb : (((m.read8 ((0x62000000 : UInt32) + (e >>> 3))).toUInt32 >>> (e &&& 7)) &&& 1 == 0)
        · have hne : (((m.read8 ((0x62000000 : UInt32) + (e >>> 3))).toUInt32 >>> (e &&& 7)) &&& 1 != 0) = true := by
            simp [bne, hb]
          rw [hne] at hnoLp; cases hnoLp
        · rfl
      rw [hbit0] at hb1; simp only [↓reduceIte] at hb1
      obtain ⟨fb1, _, hb1⟩ := step_localGet hb1; rw [hl0] at hb1
      obtain ⟨hcb1, rfl⟩ := step_ret hb1
      rcases hcont1 with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, rfl, rfl⟩
      · cases hcb1.symm.trans h0
      · cases hcb1.symm.trans h0
      · cases hcb1.symm.trans h0
      · exact ⟨rfl, rfl, rfl, rfl⟩
    · cases hcb0.symm.trans h0
    · cases hcb0.symm.trans h0
    · cases hcb0.symm.trans h0

/-- `$r2_subst_levels` (func 141 → 85): when `n = 0` or `exprHasLpBit m e = false`,
    returns `[e]` and preserves `g` and `m` identically! -/
theorem eval_r2_subst_levels_no_lp {fuel : Nat} {m : ByteMem} {g : Nat → UInt32}
    {e paramsOff lvlsOff n : UInt32}
    (hfast : n = 0 ∨ exprHasLpBit m e = false)
    {c : Control} {st' : ByteState}
    (h : byteEvalInstrs verticalEnv fuel r2SubstLevelsInstrs
          { locals := initLocals [e, paramsOff, lvlsOff, n], globals := g, mem := m, stack := [] } =
          .ok c st') :
    c = .normal ∧ st'.stack = [e] ∧ st'.globals = g ∧ st'.mem = m := by
  unfold r2SubstLevelsInstrs at h
  obtain ⟨fuel, _, h⟩ := step_globalGet h
  obtain ⟨fuel, _, h⟩ := step_localSet h
  obtain ⟨fuel, _, h⟩ := step_globalGet h
  obtain ⟨fuel, _, h⟩ := step_localSet h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  obtain ⟨rest85, hdec85⟩ := decode_expr_subst_levels_prefix
  obtain ⟨_, fuel, _, _, _, _, _, _, _, hpop, _, hev85, htake85, h⟩ :=
    step_call (show verticalEnv 90 = some _ from rfl) hdec85 h
  simp only [popArgs] at hpop; cases hpop
  obtain ⟨_, hs85, hg85, hm85⟩ := eval_expr_subst_levels_no_lp hfast hev85
  rw [hs85] at htake85; simp only [takeResults] at htake85; cases htake85
  rw [hg85, hm85] at h; simp only [List.cons_append, List.nil_append] at h
  obtain ⟨fuel, _, h⟩ := step_localSet h
  obtain ⟨fuel, _, h⟩ := step_globalGet h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  have hl4 : setAt (setAt (setAt (initLocals [e, paramsOff, lvlsOff, n]) 4 (g 3)) 5 (g 4)) 6 e 4 = g 3 := rfl
  have hl5 : setAt (setAt (setAt (initLocals [e, paramsOff, lvlsOff, n]) 4 (g 3)) 5 (g 4)) 6 e 5 = g 4 := rfl
  have hl6 : setAt (setAt (setAt (initLocals [e, paramsOff, lvlsOff, n]) 4 (g 3)) 5 (g 4)) 6 e 6 = e := rfl
  rw [hl4] at h
  obtain ⟨fuel, _, h⟩ := step_i32Eq h
  obtain ⟨fb0, fuel, cb0, st0, _, _, hb0, hcont0⟩ := step_ifElse h
  rw [boolToU32_ne_zero, beq_self_eq_true] at hb0; simp only [↓reduceIte] at hb0
  obtain ⟨fb0, _, hb0⟩ := step_localGet hb0; rw [hl5] at hb0
  obtain ⟨fb0, _, hb0⟩ := step_globalSet hb0
  obtain ⟨hcb0, rfl⟩ := step_nil hb0
  have hgEq : setAt g 4 (g 4) = g := by funext k; unfold setAt; split <;> simp_all
  rw [hgEq] at hcont0
  rcases hcont0 with ⟨_, h⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _⟩
  · obtain ⟨fuel, _, h⟩ := step_localGet h; rw [hl6] at h
    obtain ⟨hc, rfl⟩ := step_nil h
    exact ⟨hc, rfl, rfl, rfl⟩
  · cases hcb0.symm.trans h0
  · cases hcb0.symm.trans h0
  · cases hcb0.symm.trans h0


end Proofs.VerticalMid
