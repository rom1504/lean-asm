import Kernel

namespace Proofs.LevelOrder

open Wasm Kernel

theorem boolToU32_ne_zero (b : Bool) : (boolToU32 b != 0) = b := by
  cases b <;> rfl

theorem eff_add_zero (x : UInt32) : effectiveAddr x 0 = some x := by
  unfold effectiveAddr
  have hx : x.toNat < 2 ^ 32 := x.toBitVec.isLt
  have h0 : (0 : UInt32).toNat = 0 := rfl
  simp [h0, hx]

/-- Monotone extension of a `LevelArena` (new nodes may be allocated, existing nodes keep their denotation). -/

theorem byteEvalInstrs_append_elim {env : ModuleEnv} {xs ys : List Instr} :
    ∀ {fuel : Nat} {st : ByteState} {ctrl : Control} {st' : ByteState},
      byteEvalInstrs env fuel (xs ++ ys) st = .ok ctrl st' →
      (ctrl ≠ .normal ∧ byteEvalInstrs env fuel xs st = .ok ctrl st') ∨
      (∃ st1 f2, f2 ≤ fuel ∧
        byteEvalInstrs env fuel xs st = .ok .normal st1 ∧
        byteEvalInstrs env f2 ys st1 = .ok ctrl st') := by
  induction xs with
  | nil =>
    intro fuel st ctrl st' h
    cases fuel with
    | zero => simp [byteEvalInstrs] at h
    | succ f =>
      right
      exact ⟨st, f + 1, Nat.le_refl _, rfl, h⟩
  | cons i is ih =>
    intro fuel st ctrl st' h
    cases fuel with
    | zero => simp [byteEvalInstrs] at h
    | succ f =>
      simp only [List.cons_append, byteEvalInstrs] at h
      cases hi : byteEvalInstr env f i st with
      | trap msg => rw [hi] at h; cases h
      | ok c1 st1 =>
        rw [hi] at h
        cases c1 with
        | normal =>
          rcases ih h with ⟨hne, hev1⟩ | ⟨st2, f2, hf2, hev1, hev2⟩
          · left; exact ⟨hne, by simp [byteEvalInstrs, hi, hev1]⟩
          · right; exact ⟨st2, f2, by omega, by simp [byteEvalInstrs, hi, hev1], hev2⟩
        | br d =>
          cases h; left; exact ⟨(fun hc => by cases hc), by simp [byteEvalInstrs, hi]⟩
        | ret =>
          cases h; left; exact ⟨(fun hc => by cases hc), by simp [byteEvalInstrs, hi]⟩

/-- Single-instruction deterministic step inversion for `byteEvalInstrs`. -/
theorem byteEvalInstrs_step {env : ModuleEnv} {fuel : Nat} {i : Instr} {is : List Instr}
    {st st1 : ByteState} {ctrl : Control} {st' : ByteState}
    (hstep : ∀ f, byteEvalInstr env (f + 1) i st = .ok .normal st1)
    (h : byteEvalInstrs env fuel (i :: is) st = .ok ctrl st') :
    ∃ f, fuel = f + 2 ∧ byteEvalInstrs env (f + 1) is st1 = .ok ctrl st' := by
  cases fuel with
  | zero => simp [byteEvalInstrs] at h
  | succ f1 =>
    cases f1 with
    | zero => simp [byteEvalInstrs, byteEvalInstr] at h
    | succ f =>
      simp only [byteEvalInstrs, hstep f] at h
      exact ⟨f, rfl, h⟩

/-- Inversion for `byteEvalInstr` on `.call fidx`. -/
theorem byteEvalInstr_call_elim {env : ModuleEnv} {fuel fidx : Nat}
    {st : ByteState} {ctrl : Control} {st' : ByteState}
    (h : byteEvalInstr env fuel (.call fidx) st = .ok ctrl st') :
    ctrl = .normal ∧
    ∃ f spec body args callerStack ctrlC resSt retVals,
      fuel = f + 1 ∧
      env fidx = some spec ∧
      Decode.decodeBody spec.rawBytes = some body ∧
      popArgs spec.numParams st.stack = some (args, callerStack) ∧
      (ctrlC = .normal ∨ ctrlC = .ret) ∧
      byteEvalInstrs env f body.instrs
        { locals := initLocals args, globals := st.globals, mem := st.mem, stack := [] } = .ok ctrlC resSt ∧
      takeResults spec.numResults resSt.stack = some retVals ∧
      st' = { locals := st.locals, globals := resSt.globals, mem := resSt.mem, stack := retVals ++ callerStack } := by
  cases fuel with
  | zero => simp [byteEvalInstr] at h
  | succ f =>
    simp only [byteEvalInstr] at h
    cases henv : env fidx with
    | none => simp [henv] at h
    | some spec =>
      simp only [henv] at h
      cases hdec : Decode.decodeBody spec.rawBytes with
      | none => simp [hdec] at h
      | some body =>
        simp only [hdec] at h
        cases hpop : popArgs spec.numParams st.stack with
        | none => simp [hpop] at h
        | some pair =>
          rcases pair with ⟨args, callerStack⟩
          simp only [hpop] at h
          cases hev : byteEvalInstrs env f body.instrs
              { locals := initLocals args, globals := st.globals, mem := st.mem, stack := [] } with
          | trap _ => simp [hev] at h
          | ok ctrlC resSt =>
            simp only [hev] at h
            cases ctrlC with
            | br _ => cases h
            | normal =>
              cases htake : takeResults spec.numResults resSt.stack with
              | none => simp [htake] at h
              | some retVals =>
                simp only [htake] at h; cases h
                exact ⟨rfl, f, spec, body, args, callerStack, .normal, resSt, retVals,
                  by simp_all⟩
            | ret =>
              cases htake : takeResults spec.numResults resSt.stack with
              | none => simp [htake] at h
              | some retVals =>
                simp only [htake] at h; cases h
                exact ⟨rfl, f, spec, body, args, callerStack, .ret, resSt, retVals,
                  by simp_all⟩

/-- Inversion for `byteEvalInstrs` on a single `.call` followed by `is`. -/
theorem byteEvalInstrs_call_cons_elim {env : ModuleEnv} {fuel fidx : Nat} {is : List Instr}
    {st : ByteState} {ctrl : Control} {st' : ByteState}
    (h : byteEvalInstrs env fuel (.call fidx :: is) st = .ok ctrl st') :
    ∃ f st1, fuel = f + 1 ∧
      byteEvalInstr env f (.call fidx) st = .ok .normal st1 ∧
      byteEvalInstrs env f is st1 = .ok ctrl st' := by
  cases fuel with
  | zero => simp [byteEvalInstrs] at h
  | succ f =>
    simp only [byteEvalInstrs] at h
    cases hc : byteEvalInstr env f (.call fidx) st with
    | trap _ => simp [hc] at h
    | ok c1 st1 =>
      obtain ⟨rfl, _⟩ := byteEvalInstr_call_elim hc
      simp only [hc] at h
      exact ⟨f, st1, rfl, hc, h⟩

/-- Inversion for `byteEvalInstrs` on `.ifElse .empty thenBody [] :: is` with condition `c` on stack. -/
theorem byteEvalInstrs_ifEmpty_elim {env : ModuleEnv} {fuel : Nat} {thenBody is : List Instr}
    {locs gls : Nat → UInt32} {mem : ByteMem} {c : UInt32} {rest : List UInt32}
    {ctrl : Control} {st' : ByteState}
    (h : byteEvalInstrs env fuel (.ifElse .empty thenBody [] :: is)
      { locals := locs, globals := gls, mem := mem, stack := c :: rest } = .ok ctrl st') :
    (c ≠ 0 ∧ ∃ f, fuel = f + 2 ∧
      ((∃ st1, (byteEvalInstrs env f thenBody { locals := locs, globals := gls, mem := mem, stack := rest } = .ok .normal st1 ∨
                byteEvalInstrs env f thenBody { locals := locs, globals := gls, mem := mem, stack := rest } = .ok (.br 0) st1) ∧
               byteEvalInstrs env (f + 1) is st1 = .ok ctrl st') ∨
       (ctrl = .ret ∧ byteEvalInstrs env f thenBody { locals := locs, globals := gls, mem := mem, stack := rest } = .ok .ret st') ∨
       (∃ d, ctrl = .br d ∧ byteEvalInstrs env f thenBody { locals := locs, globals := gls, mem := mem, stack := rest } = .ok (.br (d + 1)) st'))) ∨
    (c = 0 ∧ ∃ f, fuel = f + 2 ∧
      byteEvalInstrs env (f + 1) is { locals := locs, globals := gls, mem := mem, stack := rest } = .ok ctrl st') := by
  cases fuel with
  | zero => simp [byteEvalInstrs] at h
  | succ f1 =>
    cases f1 with
    | zero => simp [byteEvalInstrs, byteEvalInstr] at h
    | succ f =>
      by_cases hc : c = 0
      · subst hc
        have hcb : ((0 : UInt32) != 0) = false := rfl
        simp only [byteEvalInstrs, byteEvalInstr, hcb, Bool.false_eq_true, ↓reduceIte] at h
        cases f with
        | zero => simp [byteEvalInstrs] at h
        | succ f' =>
          simp only [byteEvalInstrs] at h
          exact Or.inr ⟨rfl, f' + 1, rfl, h⟩
      · have hcb : (c != 0) = true := bne_iff_ne.mpr hc
        simp only [byteEvalInstrs, byteEvalInstr, hcb, ↓reduceIte] at h
        left
        refine ⟨hc, f, rfl, ?_⟩
        cases ht : byteEvalInstrs env f thenBody { locals := locs, globals := gls, mem := mem, stack := rest } with
        | trap _ => rw [ht] at h; cases h
        | ok ct st1 =>
          rw [ht] at h
          cases ct with
          | normal => exact Or.inl ⟨st1, Or.inl rfl, h⟩
          | br d =>
            cases d with
            | zero => exact Or.inl ⟨st1, Or.inr rfl, h⟩
            | succ d' => cases h; exact Or.inr (Or.inr ⟨d', rfl, rfl⟩)
          | ret => cases h; exact Or.inr (Or.inl ⟨rfl, rfl⟩)

/-- Fuel monotonicity of Wasm32 evaluation: if an instruction/sequence succeeds at fuel `f1`,
    it produces the exact same `.ok ctrl st'` at any fuel `f2 ≥ f1`. -/
theorem eval_fuel_mono (env : ModuleEnv) :
    ∀ (f1 : Nat),
      (∀ (i : Instr) (st : ByteState) (ctrl : Control) (st' : ByteState) (f2 : Nat),
        f1 ≤ f2 → byteEvalInstr env f1 i st = .ok ctrl st' → byteEvalInstr env f2 i st = .ok ctrl st') ∧
      (∀ (is : List Instr) (st : ByteState) (ctrl : Control) (st' : ByteState) (f2 : Nat),
        f1 ≤ f2 → byteEvalInstrs env f1 is st = .ok ctrl st' → byteEvalInstrs env f2 is st = .ok ctrl st')
  | 0 => ⟨fun _ _ _ _ _ _ h => by simp [byteEvalInstr] at h,
          fun _ _ _ _ _ _ h => by simp [byteEvalInstrs] at h⟩
  | f1 + 1 => by
    have ⟨ihI, ihIs⟩ := eval_fuel_mono env f1
    constructor
    · intro i st ctrl st' f2 hle h
      obtain ⟨f2', rfl⟩ : ∃ f2', f2 = f2' + 1 := ⟨f2 - 1, by omega⟩
      have hle' : f1 ≤ f2' := by omega
      cases i with
      | nop | unreachable | drop | select | ret | br _ | brIf _
      | localGet _ | localSet _ | localTee _ | globalGet _ | globalSet _
      | i32Const _ | i64Const _
      | i32Load _ _ | i64Load _ _ | i32Load8U _ _
      | i32Store _ _ | i64Store _ _ | i32Store8 _ _ | memoryCopy | memoryFill
      | i32Eqz | i32Eq | i32Ne | i32LtS | i32LtU | i32GtS | i32GtU
      | i32LeS | i32LeU | i32GeS | i32GeU | i64Eq | i64Ne
      | i32Add | i32Sub | i32Mul
      | i32And | i32Or | i32Xor | i32Shl | i32ShrS | i32ShrU
      | i64Or | i64Shl | i64ExtendI32U =>
        simpa [byteEvalInstr] using h
      | block bt body =>
        simp only [byteEvalInstr] at h ⊢
        cases hb : byteEvalInstrs env f1 body st with
        | trap _ => rw [hb] at h; cases h
        | ok c1 st1 =>
          rw [hb] at h
          rw [ihIs body st c1 st1 f2' hle' hb]
          exact h
      | loop bt body =>
        simp only [byteEvalInstr] at h ⊢
        cases hb : byteEvalInstrs env f1 body st with
        | trap _ => rw [hb] at h; cases h
        | ok c1 st1 =>
          rw [hb] at h
          rw [ihIs body st c1 st1 f2' hle' hb]
          cases c1 with
          | normal => exact h
          | br d =>
            cases d with
            | zero => exact ihI (.loop bt body) st1 ctrl st' f2' hle' h
            | succ d' => exact h
          | ret => exact h
      | ifElse bt thenBody elseBody =>
        simp only [byteEvalInstr] at h ⊢
        cases hs : st.stack with
        | nil => rw [hs] at h; cases h
        | cons c rest =>
          rw [hs] at h
          dsimp only at h ⊢
          cases hb : byteEvalInstrs env f1 (if (c != 0) = true then thenBody else elseBody) { st with stack := rest } with
          | trap _ => rw [hb] at h; cases h
          | ok c1 st1 =>
            rw [hb] at h
            rw [ihIs _ _ c1 st1 f2' hle' hb]
            exact h
      | call fidx =>
        simp only [byteEvalInstr] at h ⊢
        cases henv : env fidx with
        | none => simp [henv] at h
        | some spec =>
          simp only [henv] at h ⊢
          cases hdec : Decode.decodeBody spec.rawBytes with
          | none => simp [hdec] at h
          | some body =>
            simp only [hdec] at h ⊢
            cases hpop : popArgs spec.numParams st.stack with
            | none => simp [hpop] at h
            | some pair =>
              rcases pair with ⟨args, callerStack⟩
              simp only [hpop] at h ⊢
              cases hb : byteEvalInstrs env f1 body.instrs
                  { locals := initLocals args, globals := st.globals, mem := st.mem, stack := [] } with
              | trap _ => simp [hb] at h
              | ok c1 st1 =>
                simp only [hb] at h
                rw [ihIs _ _ c1 st1 f2' hle' hb]
                exact h
      | callIndirect _ tableIdx =>
        simp only [byteEvalInstr] at h ⊢
        cases hstk : st.stack with
        | nil => simp [hstk] at h
        | cons slot stkAfterSlot =>
          simp only [hstk] at h ⊢
          cases henv : env (tableSlotKey tableIdx slot.toNat) with
          | none => simp [henv] at h
          | some spec =>
            simp only [henv] at h ⊢
            cases hdec : Decode.decodeBody spec.rawBytes with
            | none => simp [hdec] at h
            | some body =>
              simp only [hdec] at h ⊢
              cases hpop : popArgs spec.numParams stkAfterSlot with
              | none => simp [hpop] at h
              | some pair =>
                rcases pair with ⟨args, callerStack⟩
                simp only [hpop] at h ⊢
                cases hb : byteEvalInstrs env f1 body.instrs
                    { locals := initLocals args, globals := st.globals, mem := st.mem, stack := [] } with
                | trap _ => simp [hb] at h
                | ok c1 st1 =>
                  simp only [hb] at h
                  rw [ihIs _ _ c1 st1 f2' hle' hb]
                  exact h
    · intro is st ctrl st' f2 hle h
      obtain ⟨f2', rfl⟩ : ∃ f2', f2 = f2' + 1 := ⟨f2 - 1, by omega⟩
      have hle' : f1 ≤ f2' := by omega
      cases is with
      | nil => simpa [byteEvalInstrs] using h
      | cons i rest =>
        simp only [byteEvalInstrs] at h ⊢
        cases hi : byteEvalInstr env f1 i st with
        | trap _ => rw [hi] at h; cases h
        | ok c1 st1 =>
          rw [hi] at h
          rw [ihI i st c1 st1 f2' hle' hi]
          cases c1 with
          | normal => exact ihIs rest st1 ctrl st' f2' hle' h
          | br _ | ret => exact h

theorem byteEvalInstr_fuel_mono {env : ModuleEnv} {f1 f2 : Nat} {i : Instr} {st : ByteState} {ctrl : Control} {st' : ByteState}
    (hle : f1 ≤ f2) (h : byteEvalInstr env f1 i st = .ok ctrl st') :
    byteEvalInstr env f2 i st = .ok ctrl st' :=
  (eval_fuel_mono env f1).1 i st ctrl st' f2 hle h

theorem byteEvalInstrs_fuel_mono {env : ModuleEnv} {f1 f2 : Nat} {is : List Instr} {st : ByteState} {ctrl : Control} {st' : ByteState}
    (hle : f1 ≤ f2) (h : byteEvalInstrs env f1 is st = .ok ctrl st') :
    byteEvalInstrs env f2 is st = .ok ctrl st' :=
  (eval_fuel_mono env f1).2 is st ctrl st' f2 hle h

/-- Deterministic uniqueness of `byteEvalInstrs` across different fuel levels. -/
theorem byteEvalInstrs_det {env : ModuleEnv} {f1 f2 : Nat} {is : List Instr} {st : ByteState}
    {c1 c2 : Control} {st1 st2 : ByteState}
    (h1 : byteEvalInstrs env f1 is st = .ok c1 st1)
    (h2 : byteEvalInstrs env f2 is st = .ok c2 st2) :
    c1 = c2 ∧ st1 = st2 := by
  have h1' := byteEvalInstrs_fuel_mono (Nat.le_max_left f1 f2) h1
  have h2' := byteEvalInstrs_fuel_mono (Nat.le_max_right f1 f2) h2
  rw [h1'] at h2'
  injection h2' with hc hs
  exact ⟨hc, hs⟩


theorem byteEvalInstrs_det_prefix {env : ModuleEnv} {xs ys : List Instr} {fuel f0 : Nat}
    {st st1 : ByteState} {ctrl : Control} {st' : ByteState}
    (hpre : byteEvalInstrs env f0 xs st = .ok .normal st1)
    (h : byteEvalInstrs env fuel (xs ++ ys) st = .ok ctrl st') :
    ∃ f2, f2 ≤ fuel ∧ byteEvalInstrs env f2 ys st1 = .ok ctrl st' := by
  rcases byteEvalInstrs_append_elim h with ⟨hne, hev1⟩ | ⟨st2, f2, hf2, hev1, hev2⟩
  · obtain ⟨hc, _⟩ := byteEvalInstrs_det hev1 hpre
    exact absurd hc hne
  · obtain ⟨_, rfl⟩ := byteEvalInstrs_det hev1 hpre
    exact ⟨f2, hf2, hev2⟩

/-- Soundness postcondition for a chunk of `$level_is_geq_core`. -/

theorem byteEvalInstrs_ret_elim {env : ModuleEnv} {fuel : Nat} {st : ByteState} {ctrl : Control} {st' : ByteState}
    (h : byteEvalInstrs env fuel [.ret] st = .ok ctrl st') : ctrl = .ret ∧ st' = st := by
  cases fuel with
  | zero => simp [byteEvalInstrs] at h
  | succ f =>
    cases f with
    | zero => simp [byteEvalInstrs, byteEvalInstr] at h
    | succ f' => simp [byteEvalInstrs, byteEvalInstr] at h; exact ⟨h.1.symm, h.2.symm⟩

theorem byteEvalInstrs_const_ret_elim {env : ModuleEnv} {fuel : Nat} {v : UInt32} {st : ByteState}
    {ctrl : Control} {st' : ByteState}
    (h : byteEvalInstrs env fuel [.i32Const v, .ret] st = .ok ctrl st') :
    ctrl = .ret ∧ st' = { st with stack := v :: st.stack } := by
  have h1 : ∀ f, byteEvalInstr env (f + 1) (.i32Const v) st = .ok .normal { st with stack := v :: st.stack } :=
    fun _ => rfl
  obtain ⟨f, _, h2⟩ := byteEvalInstrs_step h1 h
  exact byteEvalInstrs_ret_elim h2

theorem byteEvalInstrs_nil_elim {env : ModuleEnv} {fuel : Nat} {st : ByteState} {ctrl : Control} {st' : ByteState}
    (h : byteEvalInstrs env fuel [] st = .ok ctrl st') : ctrl = .normal ∧ st' = st := by
  cases fuel with
  | zero => simp [byteEvalInstrs] at h
  | succ _ => simp [byteEvalInstrs] at h; exact ⟨h.1.symm, h.2.symm⟩

theorem boolToU32_eq_zero_iff (b : Bool) : boolToU32 b = 0 ↔ b = false := by
  cases b <;> decide

theorem boolToU32_ne_zero_iff (b : Bool) : boolToU32 b ≠ 0 ↔ b = true := by
  cases b <;> decide

theorem u32_and_bool_ne_zero (b1 b2 : Bool) :
    (boolToU32 b1 &&& boolToU32 b2) ≠ 0 ↔ b1 = true ∧ b2 = true := by
  cases b1 <;> cases b2 <;> decide

theorem u32_and_ne_zero_imp {a b : UInt32} (h : (a &&& b) ≠ 0) : a ≠ 0 ∧ b ≠ 0 := by
  constructor
  · intro ha; subst ha; exact h (by simp)
  · intro hb; subst hb; exact h (by simp)

/-- Soundness of Chunk 1 of `$level_is_geq_core` (reflexivity, `Zero` bottom, and tag loading). -/

theorem byteEvalInstrs_ret_ne_normal {env : ModuleEnv} {fuel : Nat} {st st' : ByteState}
    (h : byteEvalInstrs env fuel [.ret] st = .ok .normal st') : False := by
  cases fuel with | zero => simp [byteEvalInstrs] at h | succ f1 =>
  cases f1 with | zero => simp [byteEvalInstrs, byteEvalInstr] at h | succ _ =>
  simp [byteEvalInstrs, byteEvalInstr] at h

theorem byteEvalInstrs_snoc_ret_ne_normal {env : ModuleEnv} :
    ∀ {xs : List Instr} {fuel : Nat} {st st' : ByteState},
      byteEvalInstrs env fuel (xs ++ [.ret]) st = .ok .normal st' → False
  | [], _, _, _, h => byteEvalInstrs_ret_ne_normal h
  | i :: is, fuel, st, st', h => by
    cases fuel with
    | zero => simp [byteEvalInstrs] at h
    | succ f =>
      simp only [List.cons_append, byteEvalInstrs] at h
      cases hi : byteEvalInstr env f i st with
      | ok c st1 =>
        rw [hi] at h
        cases c with
        | normal => exact byteEvalInstrs_snoc_ret_ne_normal h
        | ret => simp at h
        | br d => simp at h
      | trap _ => rw [hi] at h; cases h

def instrNoBr : Instr → Bool
  | .br _ | .brIf _ | .block _ _ | .loop _ _ => false
  | .ifElse _ t e => t.all instrNoBr && e.all instrNoBr
  | _ => true

theorem byteEval_noBr_ne_br {env : ModuleEnv} :
    ∀ fuel,
      (∀ i st d st', instrNoBr i = true → byteEvalInstr env fuel i st = .ok (.br d) st' → False) ∧
      (∀ is st d st', is.all instrNoBr = true → byteEvalInstrs env fuel is st = .ok (.br d) st' → False)
  | 0 => ⟨fun _ _ _ _ _ h => by simp [byteEvalInstr] at h,
          fun is _ _ _ _ h => by cases is <;> simp [byteEvalInstrs] at h⟩
  | fuel + 1 => by
    obtain ⟨ihI, ihIs⟩ := byteEval_noBr_ne_br fuel
    refine ⟨?_, ?_⟩
    · intro i st d st' hnb h
      cases i with
      | br _ | brIf _ | block _ _ | loop _ _ => simp [instrNoBr] at hnb
      | ifElse bt t e =>
        simp only [instrNoBr, Bool.and_eq_true] at hnb
        simp only [byteEvalInstr] at h
        cases hst : st.stack with
        | nil => rw [hst] at h; cases h
        | cons c rest =>
          rw [hst] at h; dsimp only at h
          by_cases hc : (c != 0) = true
          · simp only [hc, ↓reduceIte] at h
            cases hr : byteEvalInstrs env fuel t { st with stack := rest } with
            | ok ctrl st1 =>
              rw [hr] at h
              cases ctrl with
              | normal => simp at h
              | ret => simp at h
              | br k => exact ihIs t _ k st1 hnb.1 hr
            | trap _ => rw [hr] at h; cases h
          · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
            cases hr : byteEvalInstrs env fuel e { st with stack := rest } with
            | ok ctrl st1 =>
              rw [hr] at h
              cases ctrl with
              | normal => simp at h
              | ret => simp at h
              | br k => exact ihIs e _ k st1 hnb.2 hr
            | trap _ => rw [hr] at h; cases h
      | _ =>
        simp only [byteEvalInstr] at h
        repeat (first | cases h | (split at h))
    · intro is st d st' hnb h
      cases is with
      | nil => simp [byteEvalInstrs] at h
      | cons i rest =>
        simp only [List.all_cons, Bool.and_eq_true] at hnb
        simp only [byteEvalInstrs] at h
        cases hi : byteEvalInstr env fuel i st with
        | ok c st1 =>
          rw [hi] at h
          cases c with
          | normal => exact ihIs rest st1 d st' hnb.2 h
          | ret => simp at h
          | br k => exact ihI i st k st1 hnb.1 hi
        | trap _ => rw [hi] at h; cases h

theorem byteEvalInstrs_noBr_ne_br {env : ModuleEnv} {fuel d : Nat} {is : List Instr}
    {st st' : ByteState}
    (h : byteEvalInstrs env fuel is st = .ok (.br d) st')
    (hnb : is.all instrNoBr = true := by simp [instrNoBr]) : False :=
  (byteEval_noBr_ne_br fuel).2 is st d st' hnb h


end Proofs.LevelOrder
