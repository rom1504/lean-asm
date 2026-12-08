import Proofs.VerticalF2Split.F1LiftPrefix
import VerticalSoundness

namespace VerticalSoundnessF2

open Wasm Kernel Spec Generated.Vertical Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf Proofs.VerticalMid VerticalSoundness Proofs.VerticalF2

def instrsAlwaysRetOrBrGe1 : List Instr → Bool
  | [] => false
  | [.ret] => true
  | [.br d] => d ≥ 1
  | [_] => false
  | i :: i2 :: rest => instrNoBr i && instrsAlwaysRetOrBrGe1 (i2 :: rest)

theorem byteEvalInstrs_alwaysRetOrBrGe1 {envM : ModuleEnv} :
    ∀ (is : List Instr) (f : Nat) (st : ByteState) (c : Control) (st' : ByteState),
      instrsAlwaysRetOrBrGe1 is = true →
      byteEvalInstrs envM f is st = .ok c st' →
      c = .ret ∨ ∃ d, c = .br (d + 1)
  | [], _, _, _, _, hok, _ => by simp [instrsAlwaysRetOrBrGe1] at hok
  | [i], f, st, c, st', hok, h => by
    cases i with
    | ret => obtain ⟨rfl, _⟩ := step_ret h; exact Or.inl rfl
    | br d =>
      simp only [instrsAlwaysRetOrBrGe1, decide_eq_true_eq] at hok
      obtain ⟨rfl, _⟩ := step_br h
      cases d with
      | zero => omega
      | succ d' => exact Or.inr ⟨d', rfl⟩
    | _ => simp [instrsAlwaysRetOrBrGe1] at hok
  | i :: i2 :: rest, f, st, c, st', hok, h => by
    simp only [instrsAlwaysRetOrBrGe1, Bool.and_eq_true] at hok
    cases f with
    | zero => cases h
    | succ f' =>
      simp only [byteEvalInstrs] at h
      cases hev : byteEvalInstr envM f' i st with
      | trap _ => rw [hev] at h; cases h
      | ok ci st1 =>
        rw [hev] at h
        rcases byteEvalInstr_noBr f' i st ci st1 hok.1 hev with rfl | rfl
        · exact byteEvalInstrs_alwaysRetOrBrGe1 (i2 :: rest) f' st1 c st' hok.2 h
        · cases h; exact Or.inl rfl

/--
  Lift `eval_infer_type_f1` from `verticalEnv` to ANY `envM` satisfying `ExtendsVerticalEnv envM`
  for `FVar`/`Sort`/`Const` expressions (`tag ≤ 3`): since none of those paths invoke `192` or `225`,
  execution in `envM` is identical to execution in `verticalEnv`!
-/
theorem eval_infer_type_f1_ext
    {envM : ModuleEnv} (hext : ExtendsVerticalEnv envM)
    {appB lamB piB letB litNatB litStrB projB : List Instr}
    (hdec : Decode.decodeBody rawBody_infer_type = some ⟨9,
      inferTypePrefix ++ [.block .empty (inferTypeDispatch appB lamB piB letB litNatB litStrB projB)] ++
      inferTypeEpilogue⟩)
    {f : Nat} {m : ByteMem} {g : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx) {e ty : UInt32} {cc : Control} {st' : ByteState}
    (heV : A.exprValid e) (heF1 : FragmentF1 A e)
    (htagLe3 : (A.denoteExpr e).tag = 1 ∨ (A.denoteExpr e).tag = 2 ∨ (A.denoteExpr e).tag = 3)
    (h : byteEvalInstrs envM f
          (inferTypePrefix ++ [.block .empty (inferTypeDispatch appB lamB piB letB litNatB litStrB projB)] ++
           inferTypeEpilogue)
          { locals := initLocals [e], globals := g, mem := m, stack := [] } = .ok cc st')
    (htake : takeResults 1 st'.stack = some [ty])
    (hty : ty ≠ 0) :
    st'.globals = g ∧
    memAgreeOn m st'.mem 0x2C 0x35000000 ∧
    memAgreeOn m st'.mem 0x35201800 0x35202000 ∧
    (∃ A' : ArenaValid st'.mem g env lctx,
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr ∧
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel) ∧
    A.exprValid ty ∧
    Spec.HasType env lctx (A.denoteExpr e) (A.denoteExpr ty) := by
  have hagree : ∀ idx, isF1HelperFn idx = true → verticalEnv idx = envM idx := by
    intro idx hh
    unfold isF1HelperFn at hh
    simp only [Bool.and_eq_true, bne_iff_ne] at hh
    exact (hext idx hh.1.1 hh.1.2).symm
  -- Split `inferTypePrefix` right after setting local 2 := `chk_expr_tag(e)`!
  let prefHead : List Instr :=
    [.localGet 0, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
     .i32Const 36, .call FuncId.stat_inc, .localGet 0, .call FuncId.chk_expr_tag, .localSet 2]
  let prefTail : List Instr :=
    [.localGet 2, .i32Const 1, .i32LeU, .ifElse .empty inferTypeFvarBranch [],
     .localGet 0, .call FuncId.r2_ctx_for, .localSet 1,
     .localGet 0, .localGet 1, .call FuncId.chk_infer_cache_get, .localSet 3,
     .localGet 3, .ifElse .empty [.i32Const 40, .call FuncId.stat_inc, .localGet 3, .ret] [],
     .localGet 0, .call FuncId.chk_expr_a, .localSet 4,
     .localGet 0, .call FuncId.chk_expr_b, .localSet 5,
     .localGet 0, .call FuncId.chk_expr_c, .localSet 6,
     .localGet 0, .call FuncId.chk_expr_d, .localSet 7,
     .i32Const 0, .localSet 3]
  have hsplit : inferTypePrefix ++ [.block .empty (inferTypeDispatch appB lamB piB letB litNatB litStrB projB)] ++
      inferTypeEpilogue =
      prefHead ++ (prefTail ++ ([.block .empty (inferTypeDispatch appB lamB piB letB litNatB litStrB projB)] ++
        inferTypeEpilogue)) := rfl
  rw [hsplit] at h
  -- Step `prefHead` directly in `envM` to learn `stH.locals 2 = (A.denoteExpr e).tag`
  have hvEq : byteEvalInstrs verticalEnv f
      (prefHead ++ (prefTail ++ ([.block .empty (inferTypeDispatch appB lamB piB letB litNatB litStrB projB)] ++
        inferTypeEpilogue)))
      { locals := initLocals [e], globals := g, mem := m, stack := [] } = .ok cc st' := by
    have hprefTailOk : instrsCallsOnly isF1HelperFn prefTail = true := rfl
    have hepiOk : instrsCallsOnly isF1HelperFn inferTypeEpilogue = true := rfl
    have hsortOk : instrsCallsOnly isF1HelperFn inferTypeSortBranch = true := rfl
    have hconstOk : instrsCallsOnly isF1HelperFn inferTypeConstBranch = true := rfl
    have hl0 : initLocals [e] 0 = e := rfl
    have heNe0 : (boolToU32 (e == 0) != 0) = false := by rw [beq_false_of_ne (A.expr_valid_ne0 e heV)]; decide
    -- Peel the 8 instructions of `prefHead` with `cases f` so `envM` and `verticalEnv` stay in lockstep
    -- and we obtain `resSt7.mem.read32 (exprAddr e + 0) = (A.denoteExpr e).tag` in local 2!
    dsimp only [prefHead] at h ⊢
    simp only [List.cons_append, List.nil_append] at h ⊢
    cases f with | zero => cases h | succ f1 =>
    cases f1 with | zero => simp [byteEvalInstrs, byteEvalInstr] at h | succ f2 =>
    simp only [byteEvalInstrs, byteEvalInstr, hl0] at h ⊢
    cases f2 with | zero => simp [byteEvalInstrs, byteEvalInstr] at h | succ f3 =>
    simp only [byteEvalInstrs, byteEvalInstr] at h ⊢
    cases f3 with | zero => simp [byteEvalInstrs, byteEvalInstr] at h | succ f4 =>
    simp only [byteEvalInstrs, byteEvalInstr, heNe0, Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases f4 with | zero => simp [byteEvalInstrs, byteEvalInstr] at h | succ f5 =>
    simp only [byteEvalInstrs, byteEvalInstr] at h ⊢
    rw [← byteEvalInstr_congr hagree f1HelperFn_closed f5 (.call FuncId.stat_inc) _ (by rfl)] at h
    cases h7 : byteEvalInstr verticalEnv f5 (.call FuncId.stat_inc) _ with
    | trap _ => rw [h7] at h; cases h
    | ok c7 st7 =>
      rw [h7] at h
      cases c7 with
      | br _ | ret => exact h
      | normal =>
        have h7m : memAgreeOn m st7.mem 0x05000000 0x37400000 := by
          cases f5 with
          | zero => simp [byteEvalInstr] at h7
          | succ f5' =>
            simp only [byteEvalInstr] at h7
            have hsp7 : verticalEnv FuncId.stat_inc = some { numParams := 1, numResults := 0, rawBytes := rawBody_stat_inc } := rfl
            simp only [hsp7, decode_stat_inc, popArgs, List.nil_append] at h7
            cases h7e : byteEvalInstrs verticalEnv f5'
                [.localGet 0, .localGet 0, .i32Load 2 0, .i32Const 1, .i32Add, .i32Store 2 0]
                { locals := initLocals [36], globals := g, mem := m, stack := [] } with
            | trap _ => rw [h7e] at h7; cases h7
            | ok cc7 res7 =>
              rw [h7e] at h7
              obtain ⟨_, _, _, hm7st⟩ := eval_stat_inc h7e
              have hm7Lo : memAgreeOn m res7.mem 0x05000000 0x37400000 :=
                memAgreeOn_store32_disjoint hm7st (by decide) (Or.inl (by decide))
              cases cc7 with
              | normal | ret => simp only [takeResults] at h7; cases h7; exact hm7Lo
              | br _ => simp at h7
        have hst7l0 : st7.locals 0 = e ∧ st7.stack = [] := by
          cases f5 with
          | zero => simp [byteEvalInstr] at h7
          | succ f5' =>
            simp only [byteEvalInstr] at h7
            have hsp7 : verticalEnv FuncId.stat_inc = some { numParams := 1, numResults := 0, rawBytes := rawBody_stat_inc } := rfl
            simp only [hsp7, decode_stat_inc, popArgs, List.nil_append] at h7
            cases h7e : byteEvalInstrs verticalEnv f5'
                [.localGet 0, .localGet 0, .i32Load 2 0, .i32Const 1, .i32Add, .i32Store 2 0]
                { locals := initLocals [36], globals := g, mem := m, stack := [] } with
            | trap _ => rw [h7e] at h7; cases h7
            | ok cc7 res7 =>
              rw [h7e] at h7
              cases cc7 with
              | normal | ret => simp only [takeResults] at h7; cases h7; exact ⟨hl0, rfl⟩
              | br _ => simp at h7
        cases f5 with | zero => cases h | succ f7 =>
        cases f7 with | zero => simp [byteEvalInstrs, byteEvalInstr] at h | succ f8 =>
        simp only [byteEvalInstrs, byteEvalInstr, hst7l0.1, hst7l0.2] at h ⊢
        rw [← byteEvalInstr_congr hagree f1HelperFn_closed f8 (.call FuncId.chk_expr_tag) _ (by rfl)] at h
        cases h215 : byteEvalInstr verticalEnv f8 (.call FuncId.chk_expr_tag) _ with
        | trap _ => rw [h215] at h; cases h
        | ok c215 st215 =>
          rw [h215] at h
          cases c215 with
          | br _ | ret => exact h
          | normal =>
            have hst215stk : st215.stack = [(A.denoteExpr e).tag] := by
              cases f8 with
              | zero => simp [byteEvalInstr] at h215
              | succ f8' =>
                simp only [byteEvalInstr] at h215
                have hsp215 : verticalEnv FuncId.chk_expr_tag = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_tag } := rfl
                simp only [hsp215, decode_chk_expr_tag, popArgs, List.nil_append] at h215
                cases h215e : byteEvalInstrs verticalEnv f8' (exprFieldInstrs 109051904)
                    { locals := initLocals [e], globals := st7.globals, mem := st7.mem, stack := [] } with
                | trap _ => rw [h215e] at h215; cases h215
                | ok cc215 res215 =>
                  rw [h215e] at h215
                  obtain ⟨hcc215, hs215, _, _⟩ := eval_r2_expr_field (off := 0) rfl h215e
                  subst hcc215
                  dsimp only at h215
                  rw [hs215] at h215
                  simp only [takeResults, List.nil_append, hst7l0.2] at h215
                  cases h215
                  have he0 : initLocals [e] 0 = e := rfl
                  rw [he0, UInt32.add_zero]
                  have hlt := A.expr_valid_lt e heV
                  have hea := exprAddr_toNat e hlt
                  have heq := (read32_eq_of_memAgreeOn h7m (c := exprAddr e) (by omega) (by unfold exprMaxEntries at hlt; omega) (by unfold exprMaxEntries at hlt; omega)).symm
                  rw [heq, A.expr_tag_eq e heV]
                  rfl
            cases f8 with | zero => cases h | succ f10 =>
            cases f10 with | zero => simp [byteEvalInstrs, byteEvalInstr] at h | succ f11 =>
            simp only [byteEvalInstrs, byteEvalInstr, hst215stk] at h ⊢
            rcases htagLe3 with h1t | h23t
            · dsimp only [prefTail] at h ⊢
              simp only [List.cons_append, List.nil_append] at h ⊢
              have hfvOk : instrsCallsOnly isF1HelperFn inferTypeFvarBranch = true := rfl
              cases f11 with | zero => cases h | succ fa =>
              cases fa with | zero => simp [byteEvalInstrs, byteEvalInstr] at h | succ fb =>
              simp only [byteEvalInstrs, byteEvalInstr, setAt, beq_self_eq_true, ↓reduceIte, h1t] at h ⊢
              cases fb with | zero => simp [byteEvalInstrs, byteEvalInstr] at h | succ fc =>
              simp only [byteEvalInstrs, byteEvalInstr] at h ⊢
              cases fc with | zero => simp [byteEvalInstrs, byteEvalInstr] at h | succ fd =>
              simp only [byteEvalInstrs, byteEvalInstr] at h ⊢
              have hc1 : (boolToU32 ((1 : UInt32) ≤ 1) != 0) = true := by decide
              simp only [hc1, ↓reduceIte] at h ⊢
              rw [byteEvalInstrs_f1Helper_to_vertical hext hfvOk] at h
              cases hfv : byteEvalInstrs verticalEnv fd inferTypeFvarBranch
                  { locals := setAt st215.locals 2 1, globals := st215.globals, mem := st215.mem, stack := [] } with
              | trap _ => rw [hfv] at h; cases h
              | ok cf stf =>
                rw [hfv] at h
                rcases byteEvalInstrs_alwaysRetOrBrGe1 inferTypeFvarBranch fd _ cf stf rfl hfv with rfl | ⟨d, rfl⟩
                · exact h
                · exact h
            · have hpres : ∀ (is1 is2 : List Instr) (fk : Nat) (stk : ByteState),
                  instrsCallsOnly isF1HelperFn is1 = true →
                  instrsPreservesLocal 2 is1 = true →
                  stk.locals 2 = (A.denoteExpr e).tag →
                  byteEvalInstrs envM fk (is1 ++ is2) stk = .ok cc st' →
                  (∀ f2 st2, st2.locals 2 = (A.denoteExpr e).tag →
                    byteEvalInstrs envM f2 is2 st2 = .ok cc st' →
                    byteEvalInstrs verticalEnv f2 is2 st2 = .ok cc st') →
                  byteEvalInstrs verticalEnv fk (is1 ++ is2) stk = .ok cc st' := by
                intro is1 is2
                induction is1 with
                | nil => intro fk stk _ _ hl2 hk hcont; exact hcont fk stk hl2 hk
                | cons ii rr ih =>
                  intro fk stk hok hpr hl2 hk hcont
                  simp only [instrsCallsOnly, Bool.and_eq_true] at hok
                  simp only [instrsPreservesLocal, Bool.and_eq_true] at hpr
                  cases fk with
                  | zero => cases hk
                  | succ fk' =>
                    simp only [List.cons_append, byteEvalInstrs] at hk ⊢
                    rw [← byteEvalInstr_congr hagree f1HelperFn_closed fk' ii stk hok.1] at hk
                    cases hevi : byteEvalInstr verticalEnv fk' ii stk with
                    | trap _ => rw [hevi] at hk; cases hk
                    | ok ci st1 =>
                      rw [hevi] at hk
                      cases ci with
                      | normal =>
                        have hl2' : st1.locals 2 = (A.denoteExpr e).tag :=
                          (byteEvalInstr_preservesLocal fk' ii stk .normal st1 hpr.1 hevi).trans hl2
                        exact ih fk' st1 hok.2 hpr.2 hl2' hk hcont
                      | br _ | ret => exact hk
              refine hpres prefTail _ (f11 + 1) _ hprefTailOk rfl (by simp [setAt]) h ?_
              intro f2 st2 hl2 hblkEpi
              cases f2 with
              | zero => cases hblkEpi
              | succ f2' =>
                simp only [List.cons_append, List.nil_append, byteEvalInstrs] at hblkEpi ⊢
                cases f2' with
                | zero => simp [byteEvalInstr] at hblkEpi
                | succ f2'' =>
                  simp only [byteEvalInstr] at hblkEpi ⊢
                  have hdispEq : byteEvalInstrs envM f2''
                      (inferTypeDispatch appB lamB piB letB litNatB litStrB projB) st2 =
                      byteEvalInstrs verticalEnv f2''
                      (inferTypeDispatch appB lamB piB letB litNatB litStrB projB) st2 := by
                    rcases h23t with h2t | h3t
                    · unfold inferTypeDispatch
                      cases f2'' with | zero => rfl | succ fa =>
                      cases fa with | zero => rfl | succ fb =>
                      simp only [byteEvalInstrs, byteEvalInstr, hl2, h2t]
                      cases fb with | zero => rfl | succ fc =>
                      simp only [byteEvalInstrs, byteEvalInstr]
                      cases fc with | zero => rfl | succ fd =>
                      simp only [byteEvalInstrs, byteEvalInstr]
                      cases fd with | zero => rfl | succ fe =>
                      simp only [byteEvalInstrs, byteEvalInstr]
                      have hcond2 : (boolToU32 ((2 : UInt32) == 2) != 0) = true := by decide
                      simp only [hcond2, ↓reduceIte]
                      rw [byteEvalInstrs_f1Helper_to_vertical hext hsortOk]
                      cases hsb : byteEvalInstrs verticalEnv fe inferTypeSortBranch _ with
                      | trap _ => rfl
                      | ok cs sts =>
                        rcases byteEvalInstrs_alwaysRetOrBrGe1 inferTypeSortBranch fe _ cs sts rfl hsb with rfl | ⟨d, rfl⟩
                        · rfl
                        · rfl
                    · unfold inferTypeDispatch
                      cases f2'' with | zero => rfl | succ fa =>
                      cases fa with | zero => rfl | succ fb =>
                      simp only [byteEvalInstrs, byteEvalInstr, hl2, h3t]
                      cases fb with | zero => rfl | succ fc =>
                      simp only [byteEvalInstrs, byteEvalInstr]
                      cases fc with | zero => rfl | succ fd =>
                      simp only [byteEvalInstrs, byteEvalInstr]
                      cases fd with | zero => rfl | succ fe =>
                      simp only [byteEvalInstrs, byteEvalInstr]
                      have hcond2 : (boolToU32 ((3 : UInt32) == 2) != 0) = false := by decide
                      simp only [hcond2, Bool.false_eq_true, ↓reduceIte]
                      cases fe with | zero => rfl | succ ff =>
                      simp only [byteEvalInstrs, byteEvalInstr, hl2, h3t]
                      cases ff with | zero => rfl | succ fg =>
                      simp only [byteEvalInstrs, byteEvalInstr]
                      cases fg with | zero => rfl | succ fh =>
                      simp only [byteEvalInstrs, byteEvalInstr]
                      cases fh with | zero => rfl | succ fi =>
                      simp only [byteEvalInstrs, byteEvalInstr]
                      have hcond3 : (boolToU32 ((3 : UInt32) == 3) != 0) = true := by decide
                      simp only [hcond3, ↓reduceIte]
                      rw [byteEvalInstrs_f1Helper_to_vertical hext hconstOk]
                      cases hcb : byteEvalInstrs verticalEnv fi inferTypeConstBranch _ with
                      | trap _ => rfl
                      | ok cs sts =>
                        rcases byteEvalInstrs_alwaysRetOrBrGe1 inferTypeConstBranch fi _ cs sts rfl hcb with rfl | ⟨d, rfl⟩
                        · rfl
                        · rfl
                  rw [hdispEq] at hblkEpi
                  cases hdb : byteEvalInstrs verticalEnv f2''
                      (inferTypeDispatch appB lamB piB letB litNatB litStrB projB) st2 with
                  | trap _ => rw [hdb] at hblkEpi; cases hblkEpi
                  | ok cd std =>
                    rw [hdb] at hblkEpi
                    cases cd with
                    | normal =>
                      dsimp only at hblkEpi ⊢
                      rw [byteEvalInstrs_f1Helper_to_vertical hext hepiOk] at hblkEpi
                      exact hblkEpi
                    | ret => exact hblkEpi
                    | br d =>
                      cases d with
                      | zero =>
                        dsimp only at hblkEpi ⊢
                        rw [byteEvalInstrs_f1Helper_to_vertical hext hepiOk] at hblkEpi
                        exact hblkEpi
                      | succ _ => exact hblkEpi
  rw [← hsplit] at hvEq
  obtain ⟨hg, hmag, hmag2, _, hA', htyV, hTyp⟩ :=
    eval_infer_type_f1 hdec f m g env lctx A e ty cc st' heV heF1 hvEq htake hty
  exact ⟨hg, hmag, hmag2, hA', htyV, hTyp⟩


end VerticalSoundnessF2
