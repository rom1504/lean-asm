import Wasm.TypedBridgeAux

/-!
  `Wasm.TypedBridge` — Zero-axiom bidirectional equivalence between
  `Wasm.Eval` (`byteEvalInstrs` / `byteExecRaw`) and `Wasm.TypedEval`
  (`typedEvalInstrs` / `typedExecRaw`) on `i32`-typed, stack-exact functions.

  Provides both directions:
  - `byteExecRaw_of_typedExecRaw` / `byteExecRaw_accept_of_typedExecRaw`:
    lifts universal soundness proofs over `byteExecRaw` directly to `typedExecRaw`.
  - `typedExecRaw_of_byteExecRaw`:
    lifts concrete `byteExecRaw` execution witnesses directly to `typedExecRaw`.
-/

namespace Wasm

mutual
  /-- Bidirectional simulation for a single `i32`-only stack-exact instruction. -/
  theorem typedEvalInstr_agrees (tenv : TypedModuleEnv) (env : ModuleEnv)
      (henv : EnvI32Exact tenv env) :
      ∀ (fuel : Nat) (frames : List (Nat × List UInt32)) (i : Instr) (st : ByteState)
        (outH : Option Nat),
        FramesNested frames → FramesOk frames st.stack →
        checkExactInstr (envSigOf env)
          (framesMinH frames) (framesLabels frames) i (some st.stack.length) = some outH →
        ResultAgrees
          (typedEvalInstr tenv fuel (liftInstr i) (liftState st))
          (byteEvalInstr env fuel i st) ∧
        (∀ c st', byteEvalInstr env fuel i st = .ok c st' →
          CtrlStackOk frames outH c st'.stack)
    | 0, _, _, _, _, _, _, _ => ⟨trivial, fun _ _ h => by simp [byteEvalInstr] at h⟩
    | fuel + 1, frames, i, st, outH, hnest, hok, hchk => by
      cases i with
      | block bt body =>
        simp only [checkExactInstr] at hchk
        cases hbc : checkExactInstrs (envSigOf env)
            st.stack.length ((st.stack.length + bt.arity) :: framesLabels frames)
            body (some st.stack.length) with
        | none => simp [hbc] at hchk
        | some r =>
          simp only [hbc] at hchk
          have hr_ok : (∀ hEnd, r = some hEnd → hEnd = st.stack.length + bt.arity) ∧
              outH = some (st.stack.length + bt.arity) := by
            cases r with
            | none => simp at hchk; exact ⟨(fun _ h => nomatch h), hchk.symm⟩
            | some hEnd =>
              simp only at hchk
              split at hchk
              · rename_i heq; simp only [beq_iff_eq] at heq
                simp only [Option.some.injEq] at hchk
                exact ⟨(fun _ h => by cases h; exact heq), hchk.symm⟩
              · cases hchk
          rcases hr_ok with ⟨hrend, rfl⟩
          let frames' := (bt.arity, st.stack) :: frames
          have hnest' : FramesNested frames' := ⟨hok, hnest⟩
          have hok' : FramesOk frames' st.stack := fun fr hm => by
            simp only [frames', List.mem_cons] at hm
            rcases hm with rfl | hm'; exact HasSuffix.refl _; exact hok fr hm'
          have ⟨hag, hctrl⟩ := typedEvalInstrs_agrees tenv env henv fuel frames' body st r
            hnest' hok' hbc
          simp only [typedEvalInstr, evalTypedPrim, liftInstr, byteEvalInstr]
          cases hbe : byteEvalInstrs env fuel body st with
          | trap _ =>
            cases hte : typedEvalInstrs tenv fuel (body.map liftInstr) (liftState st) with
            | trap _ => exact ⟨trivial, fun _ _ h => by cases h⟩
            | ok _ _ => rw [hte, hbe] at hag; exact False.elim hag
          | ok c st' =>
            cases hte : typedEvalInstrs tenv fuel (body.map liftInstr) (liftState st) with
            | trap _ => rw [hte, hbe] at hag; exact False.elim hag
            | ok ct stt =>
              rw [hte, hbe] at hag; rcases hag with ⟨rfl, rfl⟩
              have hc := hctrl ct st' hbe
              cases ct with
              | normal =>
                rcases hc with ⟨hok1, h1, hr1, hlen1⟩
                have := hrend h1 hr1
                refine ⟨⟨rfl, rfl⟩, fun c0 s0 h0 => ?_⟩
                simp only [ByteEvalResult.ok.injEq] at h0; rcases h0 with ⟨rfl, rfl⟩
                exact ⟨fun fr hm => hok1 fr (List.mem_cons_of_mem _ hm), _, rfl, by omega⟩
              | ret =>
                refine ⟨⟨rfl, rfl⟩, fun c0 s0 h0 => ?_⟩
                simp only [ByteEvalResult.ok.injEq] at h0; rcases h0 with ⟨rfl, rfl⟩; trivial
              | br d =>
                cases d with
                | zero =>
                  rcases hc with ⟨hok1, hlen1⟩
                  simp only [frames', List.getElem?_cons_zero] at hlen1
                  have hsuf0 : HasSuffix st'.stack st.stack := hok1 _ (List.mem_cons_self ..)
                  have ⟨vals, htake, happ⟩ := br0_unwind_eq hsuf0 hlen1
                  have harity : (liftBlockType bt).arity = bt.arity := by cases bt <;> rfl
                  dsimp only; simp only [liftState]; rw [harity, htake]; dsimp only
                  refine ⟨⟨rfl, ?_⟩, fun c0 s0 h0 => ?_⟩
                  · simp only [liftState]; rw [happ]
                  · simp only [ByteEvalResult.ok.injEq] at h0; rcases h0 with ⟨rfl, rfl⟩
                    exact ⟨fun fr hm => hok1 fr (List.mem_cons_of_mem _ hm), _, rfl, hlen1⟩
                | succ d' =>
                  rcases hc with ⟨hok1, hlen1⟩
                  simp only [frames', List.getElem?_cons_succ] at hlen1
                  refine ⟨⟨rfl, rfl⟩, fun c0 s0 h0 => ?_⟩
                  simp only [ByteEvalResult.ok.injEq] at h0; rcases h0 with ⟨rfl, rfl⟩
                  exact ⟨fun fr hm => hok1 fr (List.mem_cons_of_mem _ hm), hlen1⟩
      | loop bt body =>
        simp only [checkExactInstr] at hchk
        cases hbc : checkExactInstrs (envSigOf env)
            st.stack.length (st.stack.length :: framesLabels frames)
            body (some st.stack.length) with
        | none => simp [hbc] at hchk
        | some r =>
          simp only [hbc] at hchk
          have hr_ok : (∀ hEnd, r = some hEnd → hEnd = st.stack.length + bt.arity) ∧
              outH = some (st.stack.length + bt.arity) := by
            cases r with
            | none => simp at hchk; exact ⟨(fun _ h => nomatch h), hchk.symm⟩
            | some hEnd =>
              simp only at hchk
              split at hchk
              · rename_i heq; simp only [beq_iff_eq] at heq
                simp only [Option.some.injEq] at hchk
                exact ⟨(fun _ h => by cases h; exact heq), hchk.symm⟩
              · cases hchk
          rcases hr_ok with ⟨hrend, rfl⟩
          let frames' := (0, st.stack) :: frames
          have hnest' : FramesNested frames' := ⟨hok, hnest⟩
          have hok' : FramesOk frames' st.stack := fun fr hm => by
            simp only [frames', List.mem_cons] at hm
            rcases hm with rfl | hm'; exact HasSuffix.refl _; exact hok fr hm'
          have hlbl' : framesLabels frames' = st.stack.length :: framesLabels frames := by
            simp [frames', framesLabels]
          rw [← hlbl'] at hbc
          have ⟨hag, hctrl⟩ := typedEvalInstrs_agrees tenv env henv fuel frames' body st r
            hnest' hok' hbc
          simp only [typedEvalInstr, evalTypedPrim, liftInstr, byteEvalInstr]
          cases hbe : byteEvalInstrs env fuel body st with
          | trap _ =>
            cases hte : typedEvalInstrs tenv fuel (body.map liftInstr) (liftState st) with
            | trap _ => exact ⟨trivial, fun _ _ h => by cases h⟩
            | ok _ _ => rw [hte, hbe] at hag; exact False.elim hag
          | ok c st' =>
            cases hte : typedEvalInstrs tenv fuel (body.map liftInstr) (liftState st) with
            | trap _ => rw [hte, hbe] at hag; exact False.elim hag
            | ok ct stt =>
              rw [hte, hbe] at hag; rcases hag with ⟨rfl, rfl⟩
              have hc := hctrl ct st' hbe
              cases ct with
              | normal =>
                rcases hc with ⟨hok1, h1, hr1, hlen1⟩
                have := hrend h1 hr1
                refine ⟨⟨rfl, rfl⟩, fun c0 s0 h0 => ?_⟩
                simp only [ByteEvalResult.ok.injEq] at h0; rcases h0 with ⟨rfl, rfl⟩
                exact ⟨fun fr hm => hok1 fr (List.mem_cons_of_mem _ hm), _, rfl, by omega⟩
              | ret =>
                refine ⟨⟨rfl, rfl⟩, fun c0 s0 h0 => ?_⟩
                simp only [ByteEvalResult.ok.injEq] at h0; rcases h0 with ⟨rfl, rfl⟩; trivial
              | br d =>
                cases d with
                | zero =>
                  rcases hc with ⟨hok1, hlen1⟩
                  simp only [frames', List.getElem?_cons_zero, Nat.add_zero] at hlen1
                  have hsuf0 : HasSuffix st'.stack st.stack := hok1 _ (List.mem_cons_self ..)
                  rcases hsuf0 with ⟨pref, hpeq⟩
                  have hpnil : pref = [] := by
                    have := congrArg List.length hpeq
                    simp only [List.length_append] at this
                    exact List.eq_nil_of_length_eq_zero (by omega)
                  subst hpnil; simp only [List.nil_append] at hpeq
                  have hst'eq : (TypedState.mk (liftState st').locals (liftState st').globals (liftState st').mem (liftState st).stack) =
                      liftState st' := by simp [liftState, hpeq]
                  dsimp only; rw [hst'eq]
                  have hchk_re : checkExactInstr (envSigOf env)
                      (framesMinH frames) (framesLabels frames) (.loop bt body)
                      (some st'.stack.length) = some (some (st.stack.length + bt.arity)) := by
                    rw [hpeq]; simp only [checkExactInstr, hlbl'] at *
                    rw [hbc]; cases r with
                    | none => rfl
                    | some hEnd => have := hrend hEnd rfl; subst this; simp
                  have hrec := typedEvalInstr_agrees tenv env henv fuel frames (.loop bt body) st'
                    (some (st.stack.length + bt.arity)) hnest
                    (fun fr hm => hok1 fr (List.mem_cons_of_mem _ hm)) hchk_re
                  simpa [liftInstr] using hrec
                | succ d' =>
                  rcases hc with ⟨hok1, hlen1⟩
                  simp only [frames', List.getElem?_cons_succ] at hlen1
                  refine ⟨⟨rfl, rfl⟩, fun c0 s0 h0 => ?_⟩
                  simp only [ByteEvalResult.ok.injEq] at h0; rcases h0 with ⟨rfl, rfl⟩
                  exact ⟨fun fr hm => hok1 fr (List.mem_cons_of_mem _ hm), hlen1⟩
      | ifElse bt tb eb =>
        simp only [checkExactInstr] at hchk
        split at hchk
        · rename_i hge
          rcases hstk : st.stack with _ | ⟨c, rest⟩
          · simp [hstk] at hge
          · have hrest_len : rest.length = st.stack.length - 1 := by simp [hstk]
            have hok_rest : FramesOk frames rest := by
              rw [hstk] at hok hge
              exact framesOk_tail hok (fun fr hm => by have := framesNested_le hnest hm; simp at hge; omega)
            rw [← hrest_len] at hchk
            cases h1 : checkExactInstrs (envSigOf env)
                rest.length ((rest.length + bt.arity) :: framesLabels frames) tb (some rest.length) with
            | none => simp [h1] at hchk
            | some r1 =>
              cases h2 : checkExactInstrs (envSigOf env)
                  rest.length ((rest.length + bt.arity) :: framesLabels frames) eb (some rest.length) with
              | none => simp [h1, h2] at hchk
              | some r2 =>
                simp only [h1, h2] at hchk
                have ⟨hok1, hok2, hout⟩ :
                    (∀ h1', r1 = some h1' → h1' = rest.length + bt.arity) ∧
                    (∀ h2', r2 = some h2' → h2' = rest.length + bt.arity) ∧
                    outH = some (rest.length + bt.arity) := by
                  cases r1 with
                  | none =>
                    cases r2 with
                    | none => simp at hchk; exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), hchk.symm⟩
                    | some h2' =>
                      simp at hchk; rcases hchk with ⟨heq2, rfl⟩
                      exact ⟨(fun _ h => nomatch h), (fun _ h => by cases h; exact heq2), rfl⟩
                  | some h1' =>
                    cases r2 with
                    | none =>
                      simp at hchk; rcases hchk with ⟨heq1, rfl⟩
                      exact ⟨(fun _ h => by cases h; exact heq1), (fun _ h => nomatch h), rfl⟩
                    | some h2' =>
                      simp at hchk; rcases hchk with ⟨⟨heq1, heq2⟩, rfl⟩
                      exact ⟨(fun _ h => by cases h; exact heq1), (fun _ h => by cases h; exact heq2), rfl⟩
                subst hout
                let frames' := (bt.arity, rest) :: frames
                have hnest' : FramesNested frames' := ⟨hok_rest, hnest⟩
                have hok' : FramesOk frames' rest := fun fr hm => by
                  simp only [frames', List.mem_cons] at hm
                  rcases hm with rfl | hm'; exact HasSuffix.refl _; exact hok_rest fr hm'
                simp only [typedEvalInstr, evalTypedPrim, liftInstr, liftState, liftStack,
                  byteEvalInstr, hstk, List.map_cons]
                let branch := if c != 0 then tb else eb
                let rBr := if c != 0 then r1 else r2
                have hbr_chk : checkExactInstrs (envSigOf env)
                    (framesMinH frames') (framesLabels frames') branch (some rest.length) = some rBr := by
                  have hfl : framesLabels frames' = (rest.length + bt.arity) :: framesLabels frames := rfl
                  rw [hfl]
                  by_cases hc0 : (c != 0) = true
                  · simp only [branch, rBr, hc0, ↓reduceIte, frames', framesMinH]; exact h1
                  · simp only [branch, rBr, hc0, Bool.false_eq_true, ↓reduceIte, frames', framesMinH]; exact h2
                have hbr_end : ∀ hEnd, rBr = some hEnd → hEnd = rest.length + bt.arity := by
                  intro hEnd heq
                  by_cases hc0 : (c != 0) = true
                  · simp only [rBr, hc0, ↓reduceIte] at heq; exact hok1 hEnd heq
                  · simp only [rBr, hc0, Bool.false_eq_true, ↓reduceIte] at heq; exact hok2 hEnd heq
                have hbr_map : (if (c != 0) = true then tb.map liftInstr else eb.map liftInstr) =
                    branch.map liftInstr := by by_cases hc0 : (c != 0) = true <;> simp [branch, hc0]
                have hstR : (TypedState.mk (liftLocals st.locals) (liftLocals st.globals) st.mem (List.map Val.i32 rest)) =
                    liftState { st with stack := rest } := rfl
                rw [hbr_map, hstR]
                have ⟨hag, hctrl⟩ := typedEvalInstrs_agrees tenv env henv fuel frames' branch
                  { st with stack := rest } rBr hnest' hok' hbr_chk
                cases hbe : byteEvalInstrs env fuel branch { st with stack := rest } with
                | trap _ =>
                  cases hte : typedEvalInstrs tenv fuel (branch.map liftInstr) (liftState { st with stack := rest }) with
                  | trap _ => exact ⟨trivial, fun _ _ h => by cases h⟩
                  | ok _ _ => rw [hte, hbe] at hag; exact False.elim hag
                | ok ctrl st' =>
                  cases hte : typedEvalInstrs tenv fuel (branch.map liftInstr) (liftState { st with stack := rest }) with
                  | trap _ => rw [hte, hbe] at hag; exact False.elim hag
                  | ok ct stt =>
                    rw [hte, hbe] at hag; rcases hag with ⟨rfl, rfl⟩
                    have hc := hctrl ct st' hbe
                    cases ct with
                    | normal =>
                      rcases hc with ⟨hok1', h1', hr1', hlen1⟩
                      have := hbr_end h1' hr1'
                      refine ⟨⟨rfl, rfl⟩, fun c0 s0 h0 => ?_⟩
                      simp only [ByteEvalResult.ok.injEq] at h0; rcases h0 with ⟨rfl, rfl⟩
                      exact ⟨fun fr hm => hok1' fr (List.mem_cons_of_mem _ hm), _, rfl, by omega⟩
                    | ret =>
                      refine ⟨⟨rfl, rfl⟩, fun c0 s0 h0 => ?_⟩
                      simp only [ByteEvalResult.ok.injEq] at h0; rcases h0 with ⟨rfl, rfl⟩; trivial
                    | br d =>
                      cases d with
                      | zero =>
                        rcases hc with ⟨hok1', hlen1⟩
                        simp only [frames', List.getElem?_cons_zero] at hlen1
                        have hsuf0 : HasSuffix st'.stack rest := hok1' _ (List.mem_cons_self ..)
                        have ⟨vals, htake, happ⟩ := br0_unwind_eq hsuf0 hlen1
                        have harity : (liftBlockType bt).arity = bt.arity := by cases bt <;> rfl
                        dsimp only; simp only [liftState]; rw [harity, htake]; dsimp only
                        refine ⟨⟨rfl, ?_⟩, fun c0 s0 h0 => ?_⟩
                        · simp only [liftState, liftStack] at happ ⊢; rw [happ]
                        · simp only [ByteEvalResult.ok.injEq] at h0; rcases h0 with ⟨rfl, rfl⟩
                          exact ⟨fun fr hm => hok1' fr (List.mem_cons_of_mem _ hm), _, rfl, hlen1⟩
                      | succ d' =>
                        rcases hc with ⟨hok1', hlen1⟩
                        simp only [frames', List.getElem?_cons_succ] at hlen1
                        refine ⟨⟨rfl, rfl⟩, fun c0 s0 h0 => ?_⟩
                        simp only [ByteEvalResult.ok.injEq] at h0; rcases h0 with ⟨rfl, rfl⟩
                        exact ⟨fun fr hm => hok1' fr (List.mem_cons_of_mem _ hm), hlen1⟩
        · cases hchk
      | call funcIdx =>
        simp only [checkExactInstr, envSigOf] at hchk
        cases hfn : env funcIdx with
        | none => simp [hfn] at hchk
        | some spec =>
          simp only [hfn, Option.map_some] at hchk
          split at hchk
          · rename_i hge; simp only [Option.some.injEq] at hchk; subst hchk
            have ⟨body, hdec, hexact⟩ := henv.callees_exact funcIdx spec hfn
            have hdecT := TypedDecode.decodeBody_implies_typed hdec
            simp only [typedEvalInstr, evalTypedPrim, liftInstr, byteEvalInstr,
              henv.funcs_eq funcIdx, hfn, Option.map_some, liftSpec, hdec, hdecT, liftBody,
              List.length_replicate, liftState, popTypedArgs_lift]
            cases hp : popArgs spec.numParams st.stack with
            | none => exact ⟨trivial, fun _ _ h => by cases h⟩
            | some p =>
              rcases p with ⟨args, callerStk⟩
              have ⟨halen, hstklen⟩ := popArgs_len hp
              have hchkT : checkValTypes (args.map Val.i32) (List.replicate spec.numParams .i32) = true := by
                rw [checkValTypes_map_i32]; simp [halen]
              simp only [Option.map_some, hchkT, ↓reduceIte, initTypedLocals_lift]
              unfold isI32ExactBody at hexact
              cases hce : checkExactInstrs (envSigOf env) 0 [] body.instrs (some 0) with
              | none => simp [hce] at hexact
              | some rOut =>
                let calleeSt : ByteState := { locals := initLocals args, globals := st.globals, mem := st.mem, stack := [] }
                have ⟨hag, _⟩ := typedEvalInstrs_agrees tenv env henv fuel [] body.instrs calleeSt rOut
                  trivial (fun _ hm => nomatch hm) hce
                have hcsT : ({ locals := liftLocals (initLocals args), globals := liftLocals st.globals, mem := st.mem, stack := [] } : TypedState) = liftState calleeSt := rfl
                rw [hcsT]
                cases hbe : byteEvalInstrs env fuel body.instrs calleeSt with
                | trap _ =>
                  cases hte : typedEvalInstrs tenv fuel (body.instrs.map liftInstr) (liftState calleeSt) with
                  | trap _ => exact ⟨trivial, fun _ _ h => by cases h⟩
                  | ok _ _ => rw [hte, hbe] at hag; exact False.elim hag
                | ok ctrl resSt =>
                  cases hte : typedEvalInstrs tenv fuel (body.instrs.map liftInstr) (liftState calleeSt) with
                  | trap _ => rw [hte, hbe] at hag; exact False.elim hag
                  | ok ct stt =>
                    rw [hte, hbe] at hag; rcases hag with ⟨rfl, rfl⟩
                    cases ct with
                    | br _ => exact ⟨trivial, fun _ _ h => by cases h⟩
                    | normal | ret =>
                      dsimp only; simp only [liftState, takeTypedVals_lift]
                      cases htr : takeResults spec.numResults resSt.stack with
                      | none => exact ⟨trivial, fun _ _ h => by cases h⟩
                      | some retVals =>
                        have hrlen := takeResults_len htr
                        have hrev : (liftStack retVals).reverse = retVals.reverse.map .i32 := by simp [liftStack]
                        have hretT : checkValTypes (liftStack retVals).reverse
                            (List.replicate spec.numResults .i32) = true := by
                          rw [hrev, checkValTypes_map_i32]; simp [hrlen]
                        simp only [Option.map_some, hretT, ↓reduceIte]
                        refine ⟨⟨rfl, by simp [liftState, liftStack]⟩, fun c0 s0 h0 => ?_⟩
                        simp only [ByteEvalResult.ok.injEq] at h0; rcases h0 with ⟨rfl, rfl⟩
                        have hok_c := popArgs_framesOk hnest hok hp hge
                        refine ⟨fun fr hm => (hok_c fr hm).append_left, _, rfl, ?_⟩
                        simp [hrlen]; omega
          · cases hchk
      | _ =>
        exact atomic_step_agrees tenv env fuel frames _ st outH hnest hok hchk
          (fun _ _ => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩)
          (fun _ _ _ h => nomatch h)
          (fun _ h => nomatch h)

  /-- Bidirectional simulation for an `i32`-only stack-exact instruction list. -/
  theorem typedEvalInstrs_agrees (tenv : TypedModuleEnv) (env : ModuleEnv)
      (henv : EnvI32Exact tenv env) :
      ∀ (fuel : Nat) (frames : List (Nat × List UInt32)) (instrs : List Instr)
        (st : ByteState) (outH : Option Nat),
        FramesNested frames → FramesOk frames st.stack →
        checkExactInstrs (envSigOf env)
          (framesMinH frames) (framesLabels frames) instrs (some st.stack.length) = some outH →
        ResultAgrees
          (typedEvalInstrs tenv fuel (instrs.map liftInstr) (liftState st))
          (byteEvalInstrs env fuel instrs st) ∧
        (∀ c st', byteEvalInstrs env fuel instrs st = .ok c st' →
          CtrlStackOk frames outH c st'.stack)
    | 0, _, _, _, _, _, _, _ => ⟨trivial, fun _ _ h => by simp [byteEvalInstrs] at h⟩
    | _ + 1, frames, [], st, outH, _, hok, hchk => by
      simp only [checkExactInstrs, Option.some.injEq] at hchk; subst hchk
      refine ⟨⟨rfl, rfl⟩, fun c st' h => ?_⟩
      simp only [byteEvalInstrs, ByteEvalResult.ok.injEq] at h; rcases h with ⟨rfl, rfl⟩
      exact ⟨hok, st.stack.length, rfl, rfl⟩
    | fuel + 1, frames, i :: is, st, outH, hnest, hok, hchk => by
      simp only [checkExactInstrs] at hchk
      cases h1 : checkExactInstr (envSigOf env)
          (framesMinH frames) (framesLabels frames) i (some st.stack.length) with
      | none => simp [h1] at hchk
      | some midH =>
        simp only [h1] at hchk
        have ⟨hag1, hctrl1⟩ := typedEvalInstr_agrees tenv env henv fuel frames i st midH hnest hok h1
        simp only [List.map_cons, typedEvalInstrs, byteEvalInstrs]
        cases hbe1 : byteEvalInstr env fuel i st with
        | trap _ =>
          cases hte1 : typedEvalInstr tenv fuel (liftInstr i) (liftState st) with
          | trap _ => exact ⟨trivial, fun _ _ h => by cases h⟩
          | ok _ _ => rw [hte1, hbe1] at hag1; exact False.elim hag1
        | ok c1 st1 =>
          cases hte1 : typedEvalInstr tenv fuel (liftInstr i) (liftState st) with
          | trap _ => rw [hte1, hbe1] at hag1; exact False.elim hag1
          | ok ct1 stt1 =>
            rw [hte1, hbe1] at hag1; rcases hag1 with ⟨rfl, rfl⟩
            have hc1 := hctrl1 ct1 st1 hbe1
            cases ct1 with
            | normal =>
              rcases hc1 with ⟨hok1, h1', rfl, hlen1⟩
              rw [← hlen1] at hchk
              exact typedEvalInstrs_agrees tenv env henv fuel frames is st1 outH hnest hok1 hchk
            | br _ =>
              refine ⟨⟨rfl, rfl⟩, fun c0 s0 h0 => ?_⟩
              simp only [ByteEvalResult.ok.injEq] at h0; rcases h0 with ⟨rfl, rfl⟩; exact hc1
            | ret =>
              refine ⟨⟨rfl, rfl⟩, fun c0 s0 h0 => ?_⟩
              simp only [ByteEvalResult.ok.injEq] at h0; rcases h0 with ⟨rfl, rfl⟩; trivial
end

-- =============================================================================
-- Top-Level Bidirectional Bridge Theorems (`typedExecRaw` ↔ `byteExecRaw`)
-- =============================================================================

/-- Concrete witness lifting: if `byteExecRaw` succeeds on an `i32`-only stack-exact function,
    then `typedExecRaw` succeeds with the exact same lifted results, globals, and memory. -/
theorem typedExecRaw_of_byteExecRaw
    {tenv : TypedModuleEnv} {env : ModuleEnv} {fuel : Nat}
    {rawBytes : List UInt8} {body : FuncBody}
    {args : List UInt32} {g : Nat → UInt32} {m : ByteMem}
    {res : List UInt32} {g' : Nat → UInt32} {m' : ByteMem}
    (henv : EnvI32Exact tenv env)
    (hdec : Decode.decodeBody rawBytes = some body)
    (hexact : isI32ExactBody (envSigOf env) body.instrs = true)
    (hbyte : byteExecRaw env fuel rawBytes args g m = some (res, g', m')) :
    typedExecRaw tenv fuel rawBytes (args.map .i32) (liftLocals g) m =
      some (res.map .i32, liftLocals g', m') := by
  unfold byteExecRaw at hbyte; rw [hdec] at hbyte; dsimp only at hbyte
  unfold typedExecRaw
  rw [TypedDecode.decodeBody_implies_typed hdec]; dsimp only [liftBody]
  rw [initTypedLocals_lift]
  unfold isI32ExactBody at hexact
  cases hce : checkExactInstrs (envSigOf env) 0 [] body.instrs (some 0) with
  | none => simp [hce] at hexact
  | some rOut =>
    let st0 : ByteState := { locals := initLocals args, globals := g, mem := m, stack := [] }
    have hst0T : ({ locals := liftLocals (initLocals args), globals := liftLocals g, mem := m, stack := [] } : TypedState) = liftState st0 := rfl
    rw [hst0T]
    have ⟨hag, _⟩ := typedEvalInstrs_agrees tenv env henv fuel [] body.instrs st0 rOut
      trivial (fun _ hm => nomatch hm) hce
    cases hbe : byteEvalInstrs env fuel body.instrs st0 with
    | trap _ => rw [show ({ locals := initLocals args, globals := g, mem := m, stack := [] } : ByteState) = st0 from rfl, hbe] at hbyte; cases hbyte
    | ok c st' =>
      cases hte : typedEvalInstrs tenv fuel (body.instrs.map liftInstr) (liftState st0) with
      | trap _ => rw [hte, hbe] at hag; exact False.elim hag
      | ok ct stt =>
        rw [hte, hbe] at hag; rcases hag with ⟨rfl, rfl⟩
        rw [show ({ locals := initLocals args, globals := g, mem := m, stack := [] } : ByteState) = st0 from rfl, hbe] at hbyte
        cases ct with
        | br _ => cases hbyte
        | normal | ret =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hbyte
          rcases hbyte with ⟨rfl, rfl, rfl⟩; rfl

/-- Universal soundness direction: if `typedExecRaw` succeeds on an `i32`-only stack-exact
    function, then `byteExecRaw` succeeds with the exact same unlifted results, globals, and memory. -/
theorem byteExecRaw_of_typedExecRaw
    {tenv : TypedModuleEnv} {env : ModuleEnv} {fuel : Nat}
    {rawBytes : List UInt8} {body : FuncBody}
    {args : List UInt32} {g : Nat → UInt32} {m : ByteMem}
    {resV : List Val} {gV' : Nat → Val} {m' : ByteMem}
    (henv : EnvI32Exact tenv env)
    (hdec : Decode.decodeBody rawBytes = some body)
    (hexact : isI32ExactBody (envSigOf env) body.instrs = true)
    (htyped : typedExecRaw tenv fuel rawBytes (args.map .i32) (liftLocals g) m =
      some (resV, gV', m')) :
    ∃ res g', resV = res.map .i32 ∧ gV' = liftLocals g' ∧
      byteExecRaw env fuel rawBytes args g m = some (res, g', m') := by
  unfold typedExecRaw at htyped
  rw [TypedDecode.decodeBody_implies_typed hdec] at htyped
  dsimp only [liftBody] at htyped; rw [initTypedLocals_lift] at htyped
  unfold byteExecRaw; rw [hdec]; dsimp only
  unfold isI32ExactBody at hexact
  cases hce : checkExactInstrs (envSigOf env) 0 [] body.instrs (some 0) with
  | none => simp [hce] at hexact
  | some rOut =>
    let st0 : ByteState := { locals := initLocals args, globals := g, mem := m, stack := [] }
    have hst0T : ({ locals := liftLocals (initLocals args), globals := liftLocals g, mem := m, stack := [] } : TypedState) = liftState st0 := rfl
    rw [hst0T] at htyped
    have ⟨hag, _⟩ := typedEvalInstrs_agrees tenv env henv fuel [] body.instrs st0 rOut
      trivial (fun _ hm => nomatch hm) hce
    cases hte : typedEvalInstrs tenv fuel (body.instrs.map liftInstr) (liftState st0) with
    | trap _ => rw [hte] at htyped; cases htyped
    | ok ct stt =>
      cases hbe : byteEvalInstrs env fuel body.instrs st0 with
      | trap _ => rw [hte, hbe] at hag; exact False.elim hag
      | ok c st' =>
        rw [hte, hbe] at hag; rcases hag with ⟨rfl, rfl⟩
        rw [hte] at htyped
        cases ct with
        | br _ => cases htyped
        | normal | ret =>
          simp only [Option.some.injEq, Prod.mk.injEq] at htyped
          rcases htyped with ⟨rfl, rfl, rfl⟩
          exact ⟨st'.stack, st'.globals, rfl, rfl, rfl⟩

/-- Acceptance soundness corollary: if `typedExecRaw` returns `[.i32 1]`, then `byteExecRaw`
    returns `[1]` with the exact same globals and memory. -/
theorem byteExecRaw_accept_of_typedExecRaw
    {tenv : TypedModuleEnv} {env : ModuleEnv} {fuel : Nat}
    {rawBytes : List UInt8} {body : FuncBody}
    {args : List UInt32} {g : Nat → UInt32} {m : ByteMem}
    {gV' : Nat → Val} {m' : ByteMem}
    (henv : EnvI32Exact tenv env)
    (hdec : Decode.decodeBody rawBytes = some body)
    (hexact : isI32ExactBody (envSigOf env) body.instrs = true)
    (htyped : typedExecRaw tenv fuel rawBytes (args.map .i32) (liftLocals g) m =
      some ([.i32 1], gV', m')) :
    ∃ g', gV' = liftLocals g' ∧
      byteExecRaw env fuel rawBytes args g m = some ([1], g', m') := by
  obtain ⟨res, g', hres, hg', hbyte⟩ :=
    byteExecRaw_of_typedExecRaw henv hdec hexact htyped
  cases res with
  | nil => cases hres
  | cons v tl =>
    cases tl with
    | cons _ _ => cases hres
    | nil =>
      simp only [List.map_cons, List.map_nil, List.cons.injEq, Val.i32.injEq, and_true] at hres
      subst hres; exact ⟨g', hg', hbyte⟩

end Wasm
