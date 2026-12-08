import Proofs.VerticalF2Split.F1Lift

namespace VerticalSoundnessF2

open Wasm Kernel Spec Generated.Vertical Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf Proofs.VerticalMid Proofs.VerticalF2

/-- Prefix congruence: if `is1` only calls `isF1HelperFn` functions, then `envM` and `verticalEnv`
    behave identically on `is1 ++ is2` whenever they agree on the continuation `is2`. -/
theorem byteEvalInstrs_prefix_to_vertical {envM : ModuleEnv} (hext : ExtendsVerticalEnv envM)
    {is1 is2 : List Instr} (hok : instrsCallsOnly isF1HelperFn is1 = true) :
    ∀ (f : Nat) (st : ByteState) (c : Control) (st' : ByteState),
      byteEvalInstrs envM f (is1 ++ is2) st = .ok c st' →
      (∀ f2 st2, f2 ≤ f →
        byteEvalInstrs envM f2 is2 st2 = .ok c st' →
        byteEvalInstrs verticalEnv f2 is2 st2 = .ok c st') →
      byteEvalInstrs verticalEnv f (is1 ++ is2) st = .ok c st' := by
  induction is1 with
  | nil =>
    intro f st c st' h hcont
    exact hcont f st (Nat.le_refl _) h
  | cons i rest ih =>
    intro f st c st' h hcont
    simp only [instrsCallsOnly, Bool.and_eq_true] at hok
    cases f with
    | zero => cases h
    | succ f' =>
      simp only [List.cons_append, byteEvalInstrs] at h ⊢
      have hagree : ∀ idx, isF1HelperFn idx = true → verticalEnv idx = envM idx := by
        intro idx hh
        unfold isF1HelperFn at hh
        simp only [Bool.and_eq_true, bne_iff_ne] at hh
        exact (hext idx hh.1.1 hh.1.2).symm
      rw [← byteEvalInstr_congr hagree f1HelperFn_closed f' i st hok.1] at h
      cases hev : byteEvalInstr verticalEnv f' i st with
      | trap _ => rw [hev] at h; cases h
      | ok ci st1 =>
        rw [hev] at h
        cases ci with
        | normal =>
          exact ih hok.2 f' st1 c st' h (fun f2 st2 hle h2 => hcont f2 st2 (Nat.le_trans hle (Nat.le_succ _)) h2)
        | br _ | ret => exact h

-- Check that an instruction list never mutates local `k`.
mutual
  def instrPreservesLocal (k : Nat) : Instr → Bool
    | .localSet j | .localTee j => j != k
    | .block _ body | .loop _ body => instrsPreservesLocal k body
    | .ifElse _ th el => instrsPreservesLocal k th && instrsPreservesLocal k el
    | _ => true

  def instrsPreservesLocal (k : Nat) : List Instr → Bool
    | [] => true
    | i :: is => instrPreservesLocal k i && instrsPreservesLocal k is
end

mutual
  theorem byteEvalInstr_preservesLocal {envM : ModuleEnv} {k : Nat} :
      ∀ (f : Nat) (i : Instr) (st : ByteState) (c : Control) (st' : ByteState),
        instrPreservesLocal k i = true →
        byteEvalInstr envM f i st = .ok c st' →
        st'.locals k = st.locals k
    | 0, _, _, _, _, _, h => by cases h
    | f + 1, .localSet j, st, c, st', hok, h => by
      simp only [instrPreservesLocal, bne_iff_ne] at hok
      simp only [byteEvalInstr] at h
      cases hst : st.stack with
      | nil => simp [hst] at h
      | cons v rest =>
        simp only [hst] at h; cases h
        simp [setAt, beq_false_of_ne (Ne.symm hok)]
    | f + 1, .localTee j, st, c, st', hok, h => by
      simp only [instrPreservesLocal, bne_iff_ne] at hok
      simp only [byteEvalInstr] at h
      cases hst : st.stack with
      | nil => simp [hst] at h
      | cons v rest =>
        simp only [hst] at h; cases h
        simp [setAt, beq_false_of_ne (Ne.symm hok)]
    | f + 1, .block _ body, st, c, st', hok, h => by
      simp only [instrPreservesLocal] at hok
      simp only [byteEvalInstr] at h
      cases hev : byteEvalInstrs envM f body st with
      | trap _ => simp [hev] at h
      | ok cb st1 =>
        simp only [hev] at h
        have hl := byteEvalInstrs_preservesLocal f body st cb st1 hok hev
        cases cb with
        | normal | ret => cases h; exact hl
        | br d => cases d <;> (cases h; exact hl)
    | f + 1, .loop bt body, st, c, st', hok, h => by
      simp only [instrPreservesLocal] at hok
      simp only [byteEvalInstr] at h
      cases hev : byteEvalInstrs envM f body st with
      | trap _ => simp [hev] at h
      | ok cb st1 =>
        simp only [hev] at h
        have hl1 := byteEvalInstrs_preservesLocal f body st cb st1 hok hev
        cases cb with
        | normal | ret => cases h; exact hl1
        | br d =>
          cases d with
          | succ _ => cases h; exact hl1
          | zero => exact (byteEvalInstr_preservesLocal f (.loop bt body) st1 c st' hok h).trans hl1
    | f + 1, .ifElse _ th el, st, c, st', hok, h => by
      simp only [instrPreservesLocal, Bool.and_eq_true] at hok
      simp only [byteEvalInstr] at h
      cases hst : st.stack with
      | nil => simp [hst] at h
      | cons cond rest =>
        simp only [hst] at h
        by_cases hc : (cond != 0) = true
        · simp only [hc, ↓reduceIte] at h
          cases hev : byteEvalInstrs envM f th { st with stack := rest } with
          | trap _ => simp [hev] at h
          | ok cb st1 =>
            simp only [hev] at h
            have hl := byteEvalInstrs_preservesLocal f th _ cb st1 hok.1 hev
            cases cb with
            | normal | ret => cases h; exact hl
            | br d => cases d <;> (cases h; exact hl)
        · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
          cases hev : byteEvalInstrs envM f el { st with stack := rest } with
          | trap _ => simp [hev] at h
          | ok cb st1 =>
            simp only [hev] at h
            have hl := byteEvalInstrs_preservesLocal f el _ cb st1 hok.2 hev
            cases cb with
            | normal | ret => cases h; exact hl
            | br d => cases d <;> (cases h; exact hl)
    | f + 1, .call fidx, st, c, st', _, h => by
      simp only [byteEvalInstr] at h
      cases hsp : envM fidx with
      | none => simp [hsp] at h
      | some spec =>
        simp only [hsp] at h
        cases hdec : Decode.decodeBody spec.rawBytes with
        | none => simp [hdec] at h
        | some body =>
          simp only [hdec] at h
          cases hpop : popArgs spec.numParams st.stack with
          | none => simp [hpop] at h
          | some p =>
            simp only [hpop] at h
            cases hev : byteEvalInstrs envM f body.instrs
                { locals := initLocals p.1, globals := st.globals, mem := st.mem, stack := [] } with
            | trap _ => simp [hev] at h
            | ok cc resSt =>
              simp only [hev] at h
              cases cc with
              | normal | ret =>
                dsimp only at h
                cases ht : takeResults spec.numResults resSt.stack with
                | none => rw [ht] at h; cases h
                | some ret => rw [ht] at h; cases h; rfl
              | br _ => simp at h
    | f + 1, .unreachable, _, _, _, _, h => by cases h
    | f + 1, .nop, _, _, _, _, h
    | f + 1, .drop, _, _, _, _, h | f + 1, .select, _, _, _, _, h
    | f + 1, .ret, _, _, _, _, h | f + 1, .br _, _, _, _, _, h
    | f + 1, .brIf _, _, _, _, _, h | f + 1, .localGet _, _, _, _, _, h
    | f + 1, .globalGet _, _, _, _, _, h | f + 1, .globalSet _, _, _, _, _, h
    | f + 1, .i32Load _ _, _, _, _, _, h | f + 1, .i64Load _ _, _, _, _, _, h
    | f + 1, .i32Load8U _ _, _, _, _, _, h
    | f + 1, .i32Store _ _, _, _, _, _, h | f + 1, .i64Store _ _, _, _, _, _, h
    | f + 1, .i32Store8 _ _, _, _, _, _, h
    | f + 1, .memoryCopy, _, _, _, _, h | f + 1, .memoryFill, _, _, _, _, h
    | f + 1, .i32Const _, _, _, _, _, h | f + 1, .i64Const _, _, _, _, _, h
    | f + 1, .i32Eqz, _, _, _, _, h | f + 1, .i32Eq, _, _, _, _, h
    | f + 1, .i32Ne, _, _, _, _, h | f + 1, .i32LtS, _, _, _, _, h
    | f + 1, .i32LtU, _, _, _, _, h | f + 1, .i32GtS, _, _, _, _, h
    | f + 1, .i32GtU, _, _, _, _, h | f + 1, .i32LeS, _, _, _, _, h
    | f + 1, .i32LeU, _, _, _, _, h | f + 1, .i32GeS, _, _, _, _, h
    | f + 1, .i32GeU, _, _, _, _, h | f + 1, .i64Eq, _, _, _, _, h
    | f + 1, .i64Ne, _, _, _, _, h | f + 1, .i32Add, _, _, _, _, h
    | f + 1, .i32Sub, _, _, _, _, h | f + 1, .i32Mul, _, _, _, _, h
    | f + 1, .i32And, _, _, _, _, h | f + 1, .i32Or, _, _, _, _, h
    | f + 1, .i32Xor, _, _, _, _, h | f + 1, .i32Shl, _, _, _, _, h
    | f + 1, .i32ShrS, _, _, _, _, h | f + 1, .i32ShrU, _, _, _, _, h
    | f + 1, .i64Or, _, _, _, _, h | f + 1, .i64Shl, _, _, _, _, h
    | f + 1, .i64ExtendI32U, _, _, _, _, h => by
      simp only [byteEvalInstr] at h
      repeat (split at h <;> try cases h)
      all_goals (try (cases h; rfl))
      all_goals rfl
    | f + 1, .callIndirect _ tableIdx, st, _, _, _, h => by
      simp only [byteEvalInstr] at h
      cases hstk : st.stack with
      | nil => simp [hstk] at h
      | cons slot stk' =>
        simp only [hstk] at h
        cases hsp : envM (tableSlotKey tableIdx slot.toNat) with
        | none => simp [hsp] at h
        | some spec =>
          simp only [hsp] at h
          cases hdec : Decode.decodeBody spec.rawBytes with
          | none => simp [hdec] at h
          | some body =>
            simp only [hdec] at h
            cases hpop : popArgs spec.numParams stk' with
            | none => simp [hpop] at h
            | some p =>
              simp only [hpop] at h
              cases hev : byteEvalInstrs envM f body.instrs
                  { locals := initLocals p.1, globals := st.globals, mem := st.mem, stack := [] } with
              | trap _ => simp [hev] at h
              | ok cc resSt =>
                simp only [hev] at h
                cases cc with
                | normal | ret =>
                  dsimp only at h
                  cases ht : takeResults spec.numResults resSt.stack with
                  | none => rw [ht] at h; cases h
                  | some ret => rw [ht] at h; cases h; rfl
                | br _ => simp at h

  theorem byteEvalInstrs_preservesLocal {envM : ModuleEnv} {k : Nat} :
      ∀ (f : Nat) (is : List Instr) (st : ByteState) (c : Control) (st' : ByteState),
        instrsPreservesLocal k is = true →
        byteEvalInstrs envM f is st = .ok c st' →
        st'.locals k = st.locals k
    | 0, _, _, _, _, _, h => by cases h
    | f + 1, [], _, _, _, _, h => by simp [byteEvalInstrs] at h; rcases h with ⟨_, rfl⟩; rfl
    | f + 1, i :: is, st, c, st', hok, h => by
      simp only [instrsPreservesLocal, Bool.and_eq_true] at hok
      simp only [byteEvalInstrs] at h
      cases hev : byteEvalInstr envM f i st with
      | trap _ => simp [hev] at h
      | ok ci st1 =>
        simp only [hev] at h
        have hl1 := byteEvalInstr_preservesLocal f i st ci st1 hok.1 hev
        cases ci with
        | normal => exact (byteEvalInstrs_preservesLocal f is st1 c st' hok.2 h).trans hl1
        | br _ | ret => cases h; exact hl1
end

-- Syntactic check that an instruction never exits with `.br d` (only `.normal` or `.ret`).
mutual
  def instrNoBr : Instr → Bool
    | .br _ | .brIf _ => false
    | .block _ body | .loop _ body => instrsNoBr body
    | .ifElse _ th el => instrsNoBr th && instrsNoBr el
    | _ => true

  def instrsNoBr : List Instr → Bool
    | [] => true
    | i :: is => instrNoBr i && instrsNoBr is
end

mutual
  theorem byteEvalInstr_noBr {envM : ModuleEnv} :
      ∀ (f : Nat) (i : Instr) (st : ByteState) (c : Control) (st' : ByteState),
        instrNoBr i = true →
        byteEvalInstr envM f i st = .ok c st' →
        c = .normal ∨ c = .ret
    | 0, _, _, _, _, _, h => by cases h
    | f + 1, .br _, _, _, _, hok, _ => by simp [instrNoBr] at hok
    | f + 1, .brIf _, _, _, _, hok, _ => by simp [instrNoBr] at hok
    | f + 1, .block _ body, st, c, st', hok, h => by
      simp only [instrNoBr] at hok; simp only [byteEvalInstr] at h
      cases hev : byteEvalInstrs envM f body st with
      | trap _ => simp [hev] at h
      | ok cb st1 =>
        simp only [hev] at h
        rcases byteEvalInstrs_noBr f body st cb st1 hok hev with rfl | rfl <;> (cases h; simp)
    | f + 1, .loop _ body, st, c, st', hok, h => by
      simp only [instrNoBr] at hok; simp only [byteEvalInstr] at h
      cases hev : byteEvalInstrs envM f body st with
      | trap _ => simp [hev] at h
      | ok cb st1 =>
        simp only [hev] at h
        rcases byteEvalInstrs_noBr f body st cb st1 hok hev with rfl | rfl <;> (cases h; simp)
    | f + 1, .ifElse _ th el, st, c, st', hok, h => by
      simp only [instrNoBr, Bool.and_eq_true] at hok; simp only [byteEvalInstr] at h
      cases hst : st.stack with
      | nil => simp [hst] at h
      | cons cond rest =>
        simp only [hst] at h
        by_cases hc : (cond != 0) = true
        · simp only [hc, ↓reduceIte] at h
          cases hev : byteEvalInstrs envM f th { st with stack := rest } with
          | trap _ => simp [hev] at h
          | ok cb st1 =>
            simp only [hev] at h
            rcases byteEvalInstrs_noBr f th _ cb st1 hok.1 hev with rfl | rfl <;> (cases h; simp)
        · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
          cases hev : byteEvalInstrs envM f el { st with stack := rest } with
          | trap _ => simp [hev] at h
          | ok cb st1 =>
            simp only [hev] at h
            rcases byteEvalInstrs_noBr f el _ cb st1 hok.2 hev with rfl | rfl <;> (cases h; simp)
    | f + 1, .call fidx, st, c, st', _, h => by
      simp only [byteEvalInstr] at h
      cases hsp : envM fidx with
      | none => simp [hsp] at h
      | some spec =>
        simp only [hsp] at h
        cases hdec : Decode.decodeBody spec.rawBytes with
        | none => simp [hdec] at h
        | some body =>
          simp only [hdec] at h
          cases hpop : popArgs spec.numParams st.stack with
          | none => simp [hpop] at h
          | some p =>
            simp only [hpop] at h
            cases hev : byteEvalInstrs envM f body.instrs
                { locals := initLocals p.1, globals := st.globals, mem := st.mem, stack := [] } with
            | trap _ => simp [hev] at h
            | ok cc resSt =>
              simp only [hev] at h
              cases cc with
              | normal | ret =>
                dsimp only at h
                cases ht : takeResults spec.numResults resSt.stack with
                | none => rw [ht] at h; cases h
                | some ret => rw [ht] at h; cases h; exact Or.inl rfl
              | br _ => simp at h
    | f + 1, .ret, _, _, _, _, h => by simp [byteEvalInstr] at h; rcases h with ⟨rfl, _⟩; exact Or.inr rfl
    | f + 1, .unreachable, _, _, _, _, h => by cases h
    | f + 1, .nop, _, _, _, _, h
    | f + 1, .drop, _, _, _, _, h | f + 1, .select, _, _, _, _, h
    | f + 1, .localGet _, _, _, _, _, h | f + 1, .localSet _, _, _, _, _, h
    | f + 1, .localTee _, _, _, _, _, h | f + 1, .globalGet _, _, _, _, _, h
    | f + 1, .globalSet _, _, _, _, _, h | f + 1, .i32Load _ _, _, _, _, _, h
    | f + 1, .i64Load _ _, _, _, _, _, h
    | f + 1, .i32Load8U _ _, _, _, _, _, h | f + 1, .i32Store _ _, _, _, _, _, h
    | f + 1, .i64Store _ _, _, _, _, _, h
    | f + 1, .i32Store8 _ _, _, _, _, _, h | f + 1, .memoryCopy, _, _, _, _, h
    | f + 1, .memoryFill, _, _, _, _, h
    | f + 1, .i32Const _, _, _, _, _, h | f + 1, .i64Const _, _, _, _, _, h
    | f + 1, .i32Eqz, _, _, _, _, h
    | f + 1, .i32Eq, _, _, _, _, h | f + 1, .i32Ne, _, _, _, _, h
    | f + 1, .i32LtS, _, _, _, _, h | f + 1, .i32LtU, _, _, _, _, h
    | f + 1, .i32GtS, _, _, _, _, h | f + 1, .i32GtU, _, _, _, _, h
    | f + 1, .i32LeS, _, _, _, _, h | f + 1, .i32LeU, _, _, _, _, h
    | f + 1, .i32GeS, _, _, _, _, h | f + 1, .i32GeU, _, _, _, _, h
    | f + 1, .i64Eq, _, _, _, _, h | f + 1, .i64Ne, _, _, _, _, h
    | f + 1, .i32Add, _, _, _, _, h | f + 1, .i32Sub, _, _, _, _, h
    | f + 1, .i32Mul, _, _, _, _, h | f + 1, .i32And, _, _, _, _, h
    | f + 1, .i32Or, _, _, _, _, h | f + 1, .i32Xor, _, _, _, _, h
    | f + 1, .i32Shl, _, _, _, _, h | f + 1, .i32ShrS, _, _, _, _, h
    | f + 1, .i32ShrU, _, _, _, _, h | f + 1, .i64Or, _, _, _, _, h
    | f + 1, .i64Shl, _, _, _, _, h | f + 1, .i64ExtendI32U, _, _, _, _, h => by
      simp only [byteEvalInstr] at h
      repeat (split at h <;> try cases h)
      all_goals (try (cases h; exact Or.inl rfl))
      all_goals exact Or.inl rfl
    | f + 1, .callIndirect _ tableIdx, st, _, _, _, h => by
      simp only [byteEvalInstr] at h
      cases hstk : st.stack with
      | nil => simp [hstk] at h
      | cons slot stk' =>
        simp only [hstk] at h
        cases hsp : envM (tableSlotKey tableIdx slot.toNat) with
        | none => simp [hsp] at h
        | some spec =>
          simp only [hsp] at h
          cases hdec : Decode.decodeBody spec.rawBytes with
          | none => simp [hdec] at h
          | some body =>
            simp only [hdec] at h
            cases hpop : popArgs spec.numParams stk' with
            | none => simp [hpop] at h
            | some p =>
              simp only [hpop] at h
              cases hev : byteEvalInstrs envM f body.instrs
                  { locals := initLocals p.1, globals := st.globals, mem := st.mem, stack := [] } with
              | trap _ => simp [hev] at h
              | ok cc resSt =>
                simp only [hev] at h
                cases cc with
                | normal | ret =>
                  dsimp only at h
                  cases ht : takeResults spec.numResults resSt.stack with
                  | none => rw [ht] at h; cases h
                  | some ret => rw [ht] at h; cases h; exact Or.inl rfl
                | br _ => simp at h

  theorem byteEvalInstrs_noBr {envM : ModuleEnv} :
      ∀ (f : Nat) (is : List Instr) (st : ByteState) (c : Control) (st' : ByteState),
        instrsNoBr is = true →
        byteEvalInstrs envM f is st = .ok c st' →
        c = .normal ∨ c = .ret
    | 0, _, _, _, _, _, h => by cases h
    | f + 1, [], _, _, _, _, h => by simp [byteEvalInstrs] at h; rcases h with ⟨rfl, _⟩; exact Or.inl rfl
    | f + 1, i :: is, st, c, st', hok, h => by
      simp only [instrsNoBr, Bool.and_eq_true] at hok
      simp only [byteEvalInstrs] at h
      cases hev : byteEvalInstr envM f i st with
      | trap _ => simp [hev] at h
      | ok ci st1 =>
        simp only [hev] at h
        rcases byteEvalInstr_noBr f i st ci st1 hok.1 hev with rfl | rfl
        · exact byteEvalInstrs_noBr f is st1 c st' hok.2 h
        · cases h; exact Or.inr rfl
end


end VerticalSoundnessF2
