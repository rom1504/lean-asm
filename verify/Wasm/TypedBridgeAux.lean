import Wasm.TypedEval

/-!
  `Wasm.TypedBridgeAux` — Lifting maps, static `i32`-only stack-exactness
  checker (`checkExactInstr` / `checkExactInstrs`), frame-suffix invariants,
  and atomic instruction agreement for `Wasm.TypedBridge`.
-/

namespace Wasm

-- =============================================================================
-- Lifting Maps (`ByteState` / `ModuleEnv` → `TypedState` / `TypedModuleEnv`)
-- =============================================================================

/-- Lift an `i32` local/global map into a typed `Val` map. -/
def liftLocals (f : Nat → UInt32) : Nat → Val := fun i => .i32 (f i)
/-- Lift an `i32` operand stack into a typed `Val` stack. -/
def liftStack (s : List UInt32) : List Val := s.map .i32
/-- Lift a `ByteState` into a `TypedState`. -/
def liftState (st : ByteState) : TypedState :=
  { locals := liftLocals st.locals, globals := liftLocals st.globals, mem := st.mem, stack := liftStack st.stack }
/-- Lift an `i32`-only `FuncSpec` into a `TypedFuncSpec`. -/
def liftSpec (s : FuncSpec) : TypedFuncSpec :=
  { sig := { paramTypes := List.replicate s.numParams .i32, resultTypes := List.replicate s.numResults .i32 }
    rawBytes := s.rawBytes }
/-- Canonical lifting of a `ModuleEnv` into a `TypedModuleEnv`. -/
def liftModuleEnv (env : ModuleEnv) (types : Nat → Option FuncSig := fun _ => none) : TypedModuleEnv :=
  { funcs := fun f => (env f).map liftSpec
    table := fun slot => (env (tableSlotKey 0 slot)).map fun _ => tableSlotKey 0 slot
    types := types }
/-- Bidirectional agreement between a `TypedEvalResult` and a `ByteEvalResult`. -/
def ResultAgrees : TypedEvalResult → ByteEvalResult → Prop
  | .ok c1 st1, .ok c2 st2 => c1 = c2 ∧ st1 = liftState st2
  | .trap _,    .trap _    => True
  | _,          _          => False

-- =============================================================================
-- Elementary Lifting Lemmas
-- =============================================================================

theorem liftLocals_setAt (f : Nat → UInt32) (idx : Nat) (v : UInt32) :
    setValAt (liftLocals f) idx (.i32 v) = liftLocals (setAt f idx v) := by
  funext i; unfold setValAt setAt liftLocals; dsimp only; split <;> rfl

theorem initTypedLocals_lift (args : List UInt32) (n : Nat) :
    initTypedLocals (args.map .i32) (List.replicate n .i32) = liftLocals (initLocals args) := by
  funext i
  unfold initTypedLocals initLocals liftLocals
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
  by_cases hi : i < args.length
  · have hi' : i < (args.map Val.i32).length := by simpa using hi
    simp only [hi', ↓reduceIte, List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hi]
    simp
  · simp only [List.length_map, hi, ↓reduceIte, List.getElem?_eq_none (Nat.le_of_not_lt hi),
      Option.getD_none, List.map_replicate, ValType.defaultVal]
    by_cases hj : i - args.length < n
    · rw [List.getElem?_eq_getElem (by simpa using hj)]; simp
    · rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_lt hj)]; rfl

theorem popTypedArgs_lift :
    ∀ (n : Nat) (stk : List UInt32),
      popTypedArgs n (liftStack stk) =
        (popArgs n stk).map (fun p => (p.1.map .i32, liftStack p.2))
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, v :: rest => by
    simp only [liftStack, List.map_cons, popTypedArgs, popArgs]
    have ih := popTypedArgs_lift n rest
    simp only [liftStack] at ih; rw [ih]
    cases popArgs n rest <;> simp

theorem takeTypedVals_lift :
    ∀ (n : Nat) (stk : List UInt32),
      takeTypedVals n (liftStack stk) = (takeResults n stk).map liftStack
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, v :: rest => by
    simp only [liftStack, List.map_cons, takeTypedVals, takeResults]
    have ih := takeTypedVals_lift n rest
    simp only [liftStack] at ih; rw [ih]
    cases takeResults n rest <;> simp [liftStack]

theorem checkValTypes_map_i32 (xs : List UInt32) (n : Nat) :
    checkValTypes (xs.map .i32) (List.replicate n .i32) = (xs.length == n) := by
  unfold checkValTypes
  have hmap : (xs.map Val.i32).map Val.valType = List.replicate xs.length .i32 := by
    induction xs with
    | nil => rfl
    | cons _ tl ih => simp [Val.valType, List.replicate_succ, ih]
  rw [hmap]
  cases h : (xs.length == n) with
  | true =>
    have heq : xs.length = n := by simpa using h
    rw [heq]; simp
  | false =>
    have hne : xs.length ≠ n := by simpa using h
    exact beq_false_of_ne (fun heq => hne (by simpa using congrArg List.length heq))

theorem popArgs_len : ∀ {n : Nat} {stk args stk' : List UInt32},
    popArgs n stk = some (args, stk') → args.length = n ∧ stk.length = n + stk'.length
  | 0, _, _, _, h => by
    simp only [popArgs, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; simp
  | _ + 1, [], _, _, h => by simp [popArgs] at h
  | n + 1, _ :: rest, _, _, h => by
    simp only [popArgs] at h
    cases hp : popArgs n rest with
    | none => simp [hp] at h
    | some p =>
      rcases p with ⟨a, s⟩
      simp only [hp, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have ⟨h1, h2⟩ := popArgs_len hp
      exact ⟨by simp [h1], by simp [h2]; omega⟩

theorem takeResults_len : ∀ {n : Nat} {stk vals : List UInt32},
    takeResults n stk = some vals → vals.length = n
  | 0, _, _, h => by simp only [takeResults, Option.some.injEq] at h; subst h; rfl
  | _ + 1, [], _, h => by simp [takeResults] at h
  | n + 1, _ :: rest, _, h => by
    simp only [takeResults] at h
    cases ht : takeResults n rest with
    | none => simp [ht] at h
    | some vs => simp only [ht, Option.some.injEq] at h; subst h; simp [takeResults_len ht]

theorem takeResults_append_exact : ∀ (pref suf : List UInt32),
    takeResults pref.length (pref ++ suf) = some pref
  | [], _ => rfl
  | _ :: tl, suf => by simp [takeResults, takeResults_append_exact tl suf]

-- =============================================================================
-- Static `i32`-Only Stack-Exactness Checker & Frame Suffix Invariant
-- =============================================================================

/-- Result arity of `Wasm.BlockType`. -/
def BlockType.arity : BlockType → Nat
  | .empty => 0
  | .i32   => 1

-- Check that a `Wasm.Instr` is `i32`-only, direct-call only, and stack-exact on `br`.
mutual
  def checkExactInstr (sigOf : Nat → Option (Nat × Nat))
      (minH : Nat) (labels : List Nat) (i : Instr) : Option Nat → Option (Option Nat)
    | none => some none
    | some h =>
      match i with
      | .nop => some (some h)
      | .unreachable | .ret => some none
      | .br d => if labels[d]? == some h then some none else none
      | .brIf d =>
        if h ≥ minH + 1 && labels[d]? == some (h - 1) then some (some (h - 1)) else none
      | .i32Const _ | .localGet _ | .globalGet _ => some (some (h + 1))
      | .drop | .localSet _ | .globalSet _ =>
        if h ≥ minH + 1 then some (some (h - 1)) else none
      | .localTee _ | .i32Load _ _ | .i32Load8U _ _ | .i32Eqz =>
        if h ≥ minH + 1 then some (some h) else none
      | .i32Store _ _ | .i32Store8 _ _ =>
        if h ≥ minH + 2 then some (some (h - 2)) else none
      | .i32Eq | .i32Ne | .i32LtS | .i32LtU | .i32GtS | .i32GtU
      | .i32LeS | .i32LeU | .i32GeS | .i32GeU
      | .i32Add | .i32Sub | .i32Mul | .i32And | .i32Or | .i32Xor
      | .i32Shl | .i32ShrS | .i32ShrU =>
        if h ≥ minH + 2 then some (some (h - 1)) else none
      | .select => if h ≥ minH + 3 then some (some (h - 2)) else none
      | .memoryCopy | .memoryFill => if h ≥ minH + 3 then some (some (h - 3)) else none
      | .call f =>
        match sigOf f with
        | some (np, nr) => if h ≥ minH + np then some (some (h - np + nr)) else none
        | none => none
      | .block bt body =>
        let hOut := h + bt.arity
        match checkExactInstrs sigOf h (hOut :: labels) body (some h) with
        | some (some hEnd) => if hEnd == hOut then some (some hOut) else none
        | some none => some (some hOut)
        | none => none
      | .loop bt body =>
        let hOut := h + bt.arity
        match checkExactInstrs sigOf h (h :: labels) body (some h) with
        | some (some hEnd) => if hEnd == hOut then some (some hOut) else none
        | some none => some (some hOut)
        | none => none
      | .ifElse bt tb eb =>
        if h ≥ minH + 1 then
          let hIn := h - 1
          let hOut := hIn + bt.arity
          match checkExactInstrs sigOf hIn (hOut :: labels) tb (some hIn),
                checkExactInstrs sigOf hIn (hOut :: labels) eb (some hIn) with
          | some r1, some r2 =>
            let ok1 := match r1 with | some h1 => h1 == hOut | none => true
            let ok2 := match r2 with | some h2 => h2 == hOut | none => true
            if ok1 && ok2 then some (some hOut) else none
          | _, _ => none
        else none
      | .callIndirect _ _
      | .i64Const _ | .i64Load _ _ | .i64Store _ _
      | .i64Eq | .i64Ne | .i64Or | .i64Shl | .i64ExtendI32U => none

  def checkExactInstrs (sigOf : Nat → Option (Nat × Nat))
      (minH : Nat) (labels : List Nat) : List Instr → Option Nat → Option (Option Nat)
    | [], hs => some hs
    | i :: is, hs =>
      match checkExactInstr sigOf minH labels i hs with
      | some hs' => checkExactInstrs sigOf minH labels is hs'
      | none => none
end

/-- Decidable check that a function body is `i32`-only and stack-exact on branches. -/
def isI32ExactBody (sigOf : Nat → Option (Nat × Nat)) (instrs : List Instr) : Bool :=
  (checkExactInstrs sigOf 0 [] instrs (some 0)).isSome

/-- Extract `(numParams, numResults)` signature map from `ModuleEnv`. -/
def envSigOf (env : ModuleEnv) (f : Nat) : Option (Nat × Nat) :=
  (env f).map fun s => (s.numParams, s.numResults)

/-- Environment-wide `i32`-only stack-exactness agreement between `tenv` and `env`. -/
structure EnvI32Exact (tenv : TypedModuleEnv) (env : ModuleEnv) : Prop where
  funcs_eq : ∀ f, tenv.funcs f = (env f).map liftSpec
  callees_exact : ∀ f s, env f = some s →
    ∃ body, Decode.decodeBody s.rawBytes = some body ∧
      isI32ExactBody (envSigOf env) body.instrs = true

/-- `suf` is a suffix of `stk`. -/
def HasSuffix (stk suf : List UInt32) : Prop :=
  ∃ pref, stk = pref ++ suf

theorem HasSuffix.refl (s : List UInt32) : HasSuffix s s := ⟨[], rfl⟩

theorem HasSuffix.cons {a b : List UInt32} (v : UInt32) (h : HasSuffix a b) :
    HasSuffix (v :: a) b := by
  rcases h with ⟨p, rfl⟩; exact ⟨v :: p, rfl⟩

theorem HasSuffix.tail_of_gt {v : UInt32} {a b : List UInt32}
    (h : HasSuffix (v :: a) b) (hlt : b.length ≤ a.length) : HasSuffix a b := by
  rcases h with ⟨p, heq⟩
  cases p with
  | nil => simp at heq; have := congrArg List.length heq; simp at this; omega
  | cons _ tl => simp at heq; exact ⟨tl, heq.2⟩

theorem HasSuffix.append_left {p a b : List UInt32} (h : HasSuffix a b) :
    HasSuffix (p ++ a) b := by
  rcases h with ⟨q, rfl⟩; exact ⟨p ++ q, by simp [List.append_assoc]⟩

def FramesOk (frames : List (Nat × List UInt32)) (stk : List UInt32) : Prop :=
  ∀ fr ∈ frames, HasSuffix stk fr.2

def framesMinH : List (Nat × List UInt32) → Nat
  | [] => 0
  | fr :: _ => fr.2.length

def framesLabels (frames : List (Nat × List UInt32)) : List Nat :=
  frames.map fun fr => fr.2.length + fr.1

theorem framesOk_cons {frames : List (Nat × List UInt32)} {stk : List UInt32}
    (h : FramesOk frames stk) (v : UInt32) : FramesOk frames (v :: stk) :=
  fun fr hmem => (h fr hmem).cons v

theorem framesOk_tail {frames : List (Nat × List UInt32)} {v : UInt32} {stk : List UInt32}
    (h : FramesOk frames (v :: stk)) (hlen : ∀ fr ∈ frames, fr.2.length ≤ stk.length) :
    FramesOk frames stk :=
  fun fr hmem => (h fr hmem).tail_of_gt (hlen fr hmem)

def FramesNested : List (Nat × List UInt32) → Prop
  | [] => True
  | fr :: rest => FramesOk rest fr.2 ∧ FramesNested rest

theorem framesNested_le : ∀ {frames : List (Nat × List UInt32)} {fr : Nat × List UInt32},
    FramesNested frames → fr ∈ frames → fr.2.length ≤ framesMinH frames
  | [], _, _, hmem => nomatch hmem
  | _ :: _, _, ⟨hok, _⟩, hmem => by
    simp only [List.mem_cons] at hmem
    rcases hmem with rfl | hmem'
    · exact Nat.le_refl _
    · rcases hok _ hmem' with ⟨_, heq⟩
      have := congrArg List.length heq; simp only [List.length_append] at this
      simp only [framesMinH]; omega

def CtrlStackOk (frames : List (Nat × List UInt32)) (outH : Option Nat) :
    Control → List UInt32 → Prop
  | .normal, stk => FramesOk frames stk ∧ ∃ h, outH = some h ∧ stk.length = h
  | .br d, stk =>
    FramesOk frames stk ∧
      match frames[d]? with
      | some fr => stk.length = fr.2.length + fr.1
      | none => False
  | .ret, _ => True

theorem popArgs_framesOk {frames : List (Nat × List UInt32)} {n : Nat}
    {stk args stk' : List UInt32}
    (hnest : FramesNested frames) (hok : FramesOk frames stk)
    (hp : popArgs n stk = some (args, stk')) (hle : framesMinH frames + n ≤ stk.length) :
    FramesOk frames stk' := by
  induction n generalizing stk args with
  | zero =>
    simp only [popArgs, Option.some.injEq, Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, rfl⟩; exact hok
  | succ k ih =>
    cases stk with
    | nil => simp [popArgs] at hp
    | cons _ rest =>
      simp only [popArgs] at hp
      cases hp' : popArgs k rest with
      | none => simp [hp'] at hp
      | some p =>
        rcases p with ⟨a, s⟩
        simp only [hp', Option.some.injEq, Prod.mk.injEq] at hp
        rcases hp with ⟨rfl, rfl⟩
        have hlen : ∀ fr ∈ frames, fr.2.length ≤ rest.length := fun fr hm => by
          have := framesNested_le hnest hm; simp at hle; omega
        exact ih (framesOk_tail hok hlen) hp' (by simp at hle; omega)

theorem br0_unwind_eq {arity : Nat} {entry stk : List UInt32}
    (hsuf : HasSuffix stk entry) (hlen : stk.length = entry.length + arity) :
    ∃ vals, takeTypedVals arity (liftStack stk) = some vals ∧
      vals ++ liftStack entry = liftStack stk := by
  rcases hsuf with ⟨pref, rfl⟩
  have hplen : pref.length = arity := by simp at hlen; omega
  rw [takeTypedVals_lift, ← hplen, takeResults_append_exact]
  exact ⟨liftStack pref, rfl, by simp [liftStack]⟩

/-- Agreement between `typedEvalInstr` and `byteEvalInstr` for all atomic `i32` instructions. -/
theorem atomic_step_agrees (tenv : TypedModuleEnv) (env : ModuleEnv)
    (fuel : Nat) (frames : List (Nat × List UInt32)) (i : Instr) (st : ByteState)
    (outH : Option Nat)
    (hnest : FramesNested frames) (hok : FramesOk frames st.stack)
    (hchk : checkExactInstr (envSigOf env)
      (framesMinH frames) (framesLabels frames) i (some st.stack.length) = some outH)
    (hnotctrl : ∀ bt b, i ≠ .block bt b ∧ i ≠ .loop bt b)
    (hnotif : ∀ bt tb eb, i ≠ .ifElse bt tb eb)
    (hnotcall : ∀ f, i ≠ .call f) :
    ResultAgrees
      (typedEvalInstr tenv (fuel + 1) (liftInstr i) (liftState st))
      (byteEvalInstr env (fuel + 1) i st) ∧
    (∀ c st', byteEvalInstr env (fuel + 1) i st = .ok c st' →
      CtrlStackOk frames outH c st'.stack) := by
  have htail1 : ∀ (v : UInt32) (rest : List UInt32), st.stack = v :: rest →
      framesMinH frames + 1 ≤ st.stack.length → FramesOk frames rest := by
    intro v rest hst hge; rw [hst] at hok hge
    exact framesOk_tail hok (fun fr hm => by have := framesNested_le hnest hm; simp at hge; omega)
  have htail2 : ∀ (b a : UInt32) (rest : List UInt32), st.stack = b :: a :: rest →
      framesMinH frames + 2 ≤ st.stack.length → FramesOk frames rest := by
    intro b a rest hst hge; rw [hst] at hok hge
    have h1 := framesOk_tail hok (fun fr hm => by have := framesNested_le hnest hm; simp at hge ⊢; omega)
    exact framesOk_tail h1 (fun fr hm => by have := framesNested_le hnest hm; simp at hge ⊢; omega)
  have htail3 : ∀ (c b a : UInt32) (rest : List UInt32), st.stack = c :: b :: a :: rest →
      framesMinH frames + 3 ≤ st.stack.length → FramesOk frames rest := by
    intro c b a rest hst hge; rw [hst] at hok hge
    have h1 := framesOk_tail hok (fun fr hm => by have := framesNested_le hnest hm; simp at hge ⊢; omega)
    have h2 := framesOk_tail h1 (fun fr hm => by have := framesNested_le hnest hm; simp at hge ⊢; omega)
    exact framesOk_tail h2 (fun fr hm => by have := framesNested_le hnest hm; simp at hge ⊢; omega)
  cases i with
  | block bt b => exact absurd rfl (hnotctrl bt b).1
  | loop bt b => exact absurd rfl (hnotctrl bt b).2
  | ifElse bt tb eb => exact absurd rfl (hnotif bt tb eb)
  | call f => exact absurd rfl (hnotcall f)
  | callIndirect _ _ | i64Const _ | i64Load _ _ | i64Store _ _
  | i64Eq | i64Ne | i64Or | i64Shl | i64ExtendI32U => simp [checkExactInstr] at hchk
  | nop =>
    simp only [checkExactInstr, Option.some.injEq] at hchk; subst hchk
    refine ⟨by simp [typedEvalInstr, evalTypedPrim, liftInstr, byteEvalInstr, ResultAgrees], fun c st' h => ?_⟩
    simp only [byteEvalInstr, ByteEvalResult.ok.injEq] at h
    rcases h with ⟨rfl, rfl⟩; exact ⟨hok, st.stack.length, rfl, rfl⟩
  | unreachable =>
    exact ⟨by simp [typedEvalInstr, evalTypedPrim, liftInstr, byteEvalInstr, ResultAgrees],
      fun _ _ h => by simp [byteEvalInstr] at h⟩
  | ret =>
    refine ⟨by simp [typedEvalInstr, evalTypedPrim, liftInstr, byteEvalInstr, ResultAgrees], fun c st' h => ?_⟩
    simp only [byteEvalInstr, ByteEvalResult.ok.injEq] at h; rcases h with ⟨rfl, rfl⟩; trivial
  | br d =>
    simp only [checkExactInstr] at hchk
    split at hchk
    · rename_i hd; simp only [Option.some.injEq] at hchk; subst hchk
      refine ⟨by simp [typedEvalInstr, evalTypedPrim, liftInstr, byteEvalInstr, ResultAgrees], fun c st' h => ?_⟩
      simp only [byteEvalInstr, ByteEvalResult.ok.injEq] at h; rcases h with ⟨rfl, rfl⟩
      refine ⟨hok, ?_⟩
      simp only [framesLabels, List.getElem?_map, beq_iff_eq] at hd
      cases hf : frames[d]? with
      | none => simp [hf] at hd
      | some fr => simp [hf] at hd; omega
    · cases hchk
  | brIf d =>
    simp only [checkExactInstr] at hchk
    split at hchk
    · rename_i hd
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hd
      simp only [Option.some.injEq] at hchk; subst hchk
      rcases hstk : st.stack with _ | ⟨c, rest⟩
      · simp [hstk] at hd
      · have hok' := htail1 c rest hstk hd.1
        simp only [typedEvalInstr, evalTypedPrim, liftInstr, liftState, liftStack,
          byteEvalInstr, hstk, List.map_cons]
        split
        · refine ⟨⟨rfl, rfl⟩, fun ctrl st' h => ?_⟩
          simp only [ByteEvalResult.ok.injEq] at h; rcases h with ⟨rfl, rfl⟩
          refine ⟨hok', ?_⟩
          have hd2 := hd.2; simp only [framesLabels, List.getElem?_map, hstk] at hd2
          cases hf : frames[d]? with
          | none => simp [hf] at hd2
          | some fr => simp [hf] at hd2; simp; omega
        · refine ⟨⟨rfl, rfl⟩, fun ctrl st' h => ?_⟩
          simp only [ByteEvalResult.ok.injEq] at h; rcases h with ⟨rfl, rfl⟩
          exact ⟨hok', rest.length, by simp, rfl⟩
    · cases hchk
  | drop | localSet _ | globalSet _ =>
    simp only [checkExactInstr] at hchk; split at hchk
    · rename_i hge; simp only [Option.some.injEq] at hchk; subst hchk
      rcases hstk : st.stack with _ | ⟨v, rest⟩; · simp [hstk] at hge
      refine ⟨by simp [typedEvalInstr, evalTypedPrim, liftInstr, liftState, liftStack,
          liftLocals_setAt, byteEvalInstr, hstk, ResultAgrees], fun c st' h => ?_⟩
      simp only [byteEvalInstr, hstk, ByteEvalResult.ok.injEq] at h; rcases h with ⟨rfl, rfl⟩
      exact ⟨htail1 v rest hstk hge, _, rfl, by simp⟩
    · cases hchk
  | select =>
    simp only [checkExactInstr] at hchk; split at hchk
    · rename_i hge; simp only [Option.some.injEq] at hchk; subst hchk
      rcases hstk : st.stack with _ | ⟨c, _ | ⟨v2, _ | ⟨v1, rest⟩⟩⟩
      · simp [hstk] at hge
      · simp [hstk] at hge
      · simp [hstk] at hge
      refine ⟨by simp [typedEvalInstr, evalTypedPrim, liftInstr, liftState, liftStack,
          byteEvalInstr, hstk, Val.valType, ResultAgrees]; split <;> rfl, fun ctrl st' h => ?_⟩
      simp only [byteEvalInstr, hstk, ByteEvalResult.ok.injEq] at h; rcases h with ⟨rfl, rfl⟩
      exact ⟨framesOk_cons (htail3 c v2 v1 rest hstk hge) _, _, rfl, by simp⟩
    · cases hchk
  | localGet _ | globalGet _ | i32Const _ =>
    simp only [checkExactInstr, Option.some.injEq] at hchk; subst hchk
    refine ⟨by simp [typedEvalInstr, evalTypedPrim, liftInstr, liftState, liftStack,
        liftLocals, byteEvalInstr, ResultAgrees], fun c st' h => ?_⟩
    simp only [byteEvalInstr, ByteEvalResult.ok.injEq] at h; rcases h with ⟨rfl, rfl⟩
    exact ⟨framesOk_cons hok _, _, rfl, by simp⟩
  | localTee _ | i32Eqz =>
    simp only [checkExactInstr] at hchk; split at hchk
    · rename_i hge; simp only [Option.some.injEq] at hchk; subst hchk
      rcases hstk : st.stack with _ | ⟨v, rest⟩; · simp [hstk] at hge
      refine ⟨by simp [typedEvalInstr, evalTypedPrim, liftInstr, liftState, liftStack,
          liftLocals_setAt, byteEvalInstr, hstk, ResultAgrees], fun c st' h => ?_⟩
      simp only [byteEvalInstr, hstk, ByteEvalResult.ok.injEq] at h; rcases h with ⟨rfl, rfl⟩
      exact ⟨framesOk_cons (htail1 v rest hstk hge) _, _, rfl, by simp⟩
    · cases hchk
  | i32Load _ off =>
    simp only [checkExactInstr] at hchk; split at hchk
    · rename_i hge; simp only [Option.some.injEq] at hchk; subst hchk
      rcases hstk : st.stack with _ | ⟨base, rest⟩; · simp [hstk] at hge
      simp only [typedEvalInstr, evalTypedPrim, liftInstr, liftState, liftStack, byteEvalInstr, hstk, List.map_cons]
      cases effectiveAddr base off with
      | none => exact ⟨trivial, fun _ _ h => by cases h⟩
      | some ea =>
        dsimp only; cases st.mem.load32 ea with
        | none => exact ⟨trivial, fun _ _ h => by cases h⟩
        | some v =>
          refine ⟨⟨rfl, rfl⟩, fun c st' h => ?_⟩
          simp only [ByteEvalResult.ok.injEq] at h; rcases h with ⟨rfl, rfl⟩
          exact ⟨framesOk_cons (htail1 base rest hstk hge) v, _, rfl, by simp⟩
    · cases hchk
  | i32Load8U _ off =>
    simp only [checkExactInstr] at hchk; split at hchk
    · rename_i hge; simp only [Option.some.injEq] at hchk; subst hchk
      rcases hstk : st.stack with _ | ⟨base, rest⟩; · simp [hstk] at hge
      simp only [typedEvalInstr, evalTypedPrim, liftInstr, liftState, liftStack, byteEvalInstr, hstk, List.map_cons]
      cases effectiveAddr base off with
      | none => exact ⟨trivial, fun _ _ h => by cases h⟩
      | some ea =>
        dsimp only; cases st.mem.load8U ea with
        | none => exact ⟨trivial, fun _ _ h => by cases h⟩
        | some v =>
          refine ⟨⟨rfl, rfl⟩, fun c st' h => ?_⟩
          simp only [ByteEvalResult.ok.injEq] at h; rcases h with ⟨rfl, rfl⟩
          exact ⟨framesOk_cons (htail1 base rest hstk hge) v, _, rfl, by simp⟩
    · cases hchk
  | i32Store _ off =>
    simp only [checkExactInstr] at hchk; split at hchk
    · rename_i hge; simp only [Option.some.injEq] at hchk; subst hchk
      rcases hstk : st.stack with _ | ⟨val, _ | ⟨base, rest⟩⟩
      · simp [hstk] at hge
      · simp [hstk] at hge
      simp only [typedEvalInstr, evalTypedPrim, liftInstr, liftState, liftStack, byteEvalInstr, hstk, List.map_cons]
      cases effectiveAddr base off with
      | none => exact ⟨trivial, fun _ _ h => by cases h⟩
      | some ea =>
        dsimp only; cases st.mem.store32 ea val with
        | none => exact ⟨trivial, fun _ _ h => by cases h⟩
        | some _ =>
          refine ⟨⟨rfl, rfl⟩, fun c st' h => ?_⟩
          simp only [ByteEvalResult.ok.injEq] at h; rcases h with ⟨rfl, rfl⟩
          exact ⟨htail2 val base rest hstk hge, _, rfl, by simp⟩
    · cases hchk
  | i32Store8 _ off =>
    simp only [checkExactInstr] at hchk; split at hchk
    · rename_i hge; simp only [Option.some.injEq] at hchk; subst hchk
      rcases hstk : st.stack with _ | ⟨val, _ | ⟨base, rest⟩⟩
      · simp [hstk] at hge
      · simp [hstk] at hge
      simp only [typedEvalInstr, evalTypedPrim, liftInstr, liftState, liftStack, byteEvalInstr, hstk, List.map_cons]
      cases effectiveAddr base off with
      | none => exact ⟨trivial, fun _ _ h => by cases h⟩
      | some ea =>
        dsimp only; cases st.mem.store8 ea val with
        | none => exact ⟨trivial, fun _ _ h => by cases h⟩
        | some _ =>
          refine ⟨⟨rfl, rfl⟩, fun c st' h => ?_⟩
          simp only [ByteEvalResult.ok.injEq] at h; rcases h with ⟨rfl, rfl⟩
          exact ⟨htail2 val base rest hstk hge, _, rfl, by simp⟩
    · cases hchk
  | memoryCopy =>
    simp only [checkExactInstr] at hchk; split at hchk
    · rename_i hge; simp only [Option.some.injEq] at hchk; subst hchk
      rcases hstk : st.stack with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
      · simp [hstk] at hge
      · simp [hstk] at hge
      · simp [hstk] at hge
      simp only [typedEvalInstr, evalTypedPrim, liftInstr, liftState, liftStack, byteEvalInstr, hstk, List.map_cons]
      cases st.mem.copyBytes c b a with
      | none => exact ⟨trivial, fun _ _ h => by cases h⟩
      | some _ =>
        refine ⟨⟨rfl, rfl⟩, fun ctrl st' h => ?_⟩
        simp only [ByteEvalResult.ok.injEq] at h; rcases h with ⟨rfl, rfl⟩
        exact ⟨htail3 a b c rest hstk hge, _, rfl, by simp⟩
    · cases hchk
  | memoryFill =>
    simp only [checkExactInstr] at hchk; split at hchk
    · rename_i hge; simp only [Option.some.injEq] at hchk; subst hchk
      rcases hstk : st.stack with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
      · simp [hstk] at hge
      · simp [hstk] at hge
      · simp [hstk] at hge
      simp only [typedEvalInstr, evalTypedPrim, liftInstr, liftState, liftStack, byteEvalInstr, hstk, List.map_cons]
      cases st.mem.fillBytes c b a with
      | none => exact ⟨trivial, fun _ _ h => by cases h⟩
      | some _ =>
        refine ⟨⟨rfl, rfl⟩, fun ctrl st' h => ?_⟩
        simp only [ByteEvalResult.ok.injEq] at h; rcases h with ⟨rfl, rfl⟩
        exact ⟨htail3 a b c rest hstk hge, _, rfl, by simp⟩
    · cases hchk
  | i32Eq | i32Ne | i32LtS | i32LtU | i32GtS | i32GtU
  | i32LeS | i32LeU | i32GeS | i32GeU
  | i32Add | i32Sub | i32Mul | i32And | i32Or | i32Xor
  | i32Shl | i32ShrS | i32ShrU =>
    simp only [checkExactInstr] at hchk; split at hchk
    · rename_i hge; simp only [Option.some.injEq] at hchk; subst hchk
      rcases hstk : st.stack with _ | ⟨b, _ | ⟨a, rest⟩⟩
      · simp [hstk] at hge
      · simp [hstk] at hge
      refine ⟨by simp [typedEvalInstr, evalTypedPrim, liftInstr, liftState, liftStack,
          byteEvalInstr, hstk, ResultAgrees], fun c st' h => ?_⟩
      simp only [byteEvalInstr, hstk, ByteEvalResult.ok.injEq] at h; rcases h with ⟨rfl, rfl⟩
      exact ⟨framesOk_cons (htail2 b a rest hstk hge) _, _, rfl, by simp⟩
    · cases hchk

end Wasm
