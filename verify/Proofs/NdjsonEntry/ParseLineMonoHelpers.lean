import Proofs.NdjsonEntry.VerifyParseLine

/-!
  `Proofs.NdjsonEntry.ParseLineMonoHelpers` — Wave 28 Track B3:
  Reusable `CalleeMonoNdjInv` infrastructure for `$ndj_parse_line` callees on
  `verifyTypedKernelEnv`:
  - `calleeMonoNdjInv_of_checkSpec_selfRec`: self-recursive safe-calls induction
    (discharges recursive `$ndj_skip_value` `spec_314` in 1 line by `rfl`).
  - `tpwp_store32_ndj` & `ndjKernelInv_store32`: `NdjWriteRegion` store frame helpers.
  - `verify_set_error_mono` (`spec_4`): real-bytecode `CalleeMonoNdjInv` for `$set_error`.
-/

namespace Proofs.NdjsonEntry

open Wasm Wasm.Hoare Wasm.TypedDecode Kernel Spec Generated.Vertical GeneratedVerify
open Proofs.VerticalCore Proofs.VerticalF3

theorem checkSpecSafeCalls_eq_fast (callOk : Nat → Bool) (rawBytes : List UInt8) :
    checkSpecSafeCalls callOk rawBytes =
      match decodeTypedBodyFast rawBytes with
      | some body => tInstrsSafeCalls callOk body.instrs
      | none => false := by
  unfold checkSpecSafeCalls; rw [decodeTypedBodyFast_eq]; rfl

private theorem evalPrim_mono_ndj {callOk : Nat → Bool} {i : TInstr} {st st' : TypedState}
    {c : Control} {env0 : VEnv}
    (hsafe : tInstrSafeCalls callOk i = true)
    (hInv0 : NdjKernelInv st.mem (unliftGlobals st.globals) env0)
    (hp : evalTypedPrim i st = some (.ok c st')) :
    NdjKernelInv st'.mem (unliftGlobals st'.globals) env0 := by
  cases i with
  | i32Store _ _ | i32Store8 _ _ | i32Store16 _ _ | i64Store _ _
  | memoryCopy | memoryFill | callIndirect _ _ => simp [tInstrSafeCalls] at hsafe
  | globalSet idx =>
    simp only [tInstrSafeCalls, decide_eq_true_eq] at hsafe
    simp only [evalTypedPrim] at hp
    cases hstk : st.stack with
    | nil => simp [hstk] at hp
    | cons v rest =>
      rw [hstk] at hp; simp only [Option.some.injEq, TypedEvalResult.ok.injEq] at hp
      rcases hp with ⟨_, rfl⟩
      have hMod : Modifies NdjWriteRegion NdjGlobals
          ⟨fun _ => 0, unliftGlobals st.globals, st.mem, []⟩
          ⟨fun _ => 0, unliftGlobals (setValAt st.globals idx v), st.mem, []⟩ := by
        refine ⟨rfl, fun _ _ => rfl, fun j hj => ?_⟩
        have hne : j ≠ idx := fun h => by subst h; exact hj hsafe
        simp [unliftGlobals, setValAt, beq_false_of_ne hne]
      obtain ⟨A⟩ := hInv0.arena
      exact ⟨canariesIntact_of_mem_eq rfl hInv0.canaries, hInv0.validEnv, ⟨arenaValid_of_modifies_ndj hMod A⟩⟩
  | _ =>
    simp only [evalTypedPrim] at hp
    repeat (split at hp)
    all_goals (try (simp only [Option.some.injEq] at hp; split at hp))
    all_goals (try (simp only [Option.some.injEq, TypedEvalResult.ok.injEq] at hp; rcases hp with ⟨_, rfl⟩; exact hInv0))
    all_goals cases hp

/-- Extends `calleeMonoNdjInv_of_checkSpec` to allow self-recursion (`f == fidx`),
    discharging recursive lexers like `$ndj_skip_value` (`spec_314`) in 1 line by `rfl`. -/
theorem calleeMonoNdjInv_of_checkSpec_selfRec {tenv : TypedModuleEnv} {fidx : Nat} {spec : TypedFuncSpec}
    {callOk : Nat → Bool}
    (hfn : tenv.funcs fidx = some spec)
    (hchk : checkSpecSafeCalls (fun f => f == fidx || callOk f) spec.rawBytes = true)
    (hCalls : ∀ f, callOk f = true → CalleeMonoNdjInv tenv f) :
    CalleeMonoNdjInv tenv fidx := by
  have hFuel : ∀ bound, ∀ fuel ≤ bound, ∀ spec' body args gv0 m0 env0 c st',
      tenv.funcs fidx = some spec' → TypedDecode.decodeTypedBody spec'.rawBytes = some body →
      NdjKernelInv m0 (unliftGlobals gv0) env0 →
      typedEvalInstrs tenv fuel body.instrs
        { locals := initTypedLocals args body.localTypes, globals := gv0, mem := m0, stack := [] } = .ok c st' →
      (c = .normal ∨ c = .ret) →
      ∃ ext : List VDecl, NdjKernelInv st'.mem (unliftGlobals st'.globals) (ext ++ env0) := by
    intro bound
    induction bound with
    | zero =>
      intro fuel hle _ _ _ _ _ _ _ _ _ _ _ hev _
      have hf0 : fuel = 0 := by omega
      subst hf0; simp [typedEvalInstrs] at hev
    | succ n ih =>
      intro fuel hle spec' body args gv0 m0 env0 c st' hfn' hdec hInv0 hev _
      rw [hfn] at hfn'; cases hfn'
      unfold checkSpecSafeCalls at hchk; rw [hdec] at hchk
      have hStep : ∀ k ≤ n + 1,
          (∀ i st env1 c1 st1, tInstrSafeCalls (fun f => f == fidx || callOk f) i = true →
            NdjKernelInv st.mem (unliftGlobals st.globals) env1 →
            typedEvalInstr tenv k i st = .ok c1 st1 →
            ∃ ext, NdjKernelInv st1.mem (unliftGlobals st1.globals) (ext ++ env1)) ∧
          (∀ is st env1 c1 st1, tInstrsSafeCalls (fun f => f == fidx || callOk f) is = true →
            NdjKernelInv st.mem (unliftGlobals st.globals) env1 →
            typedEvalInstrs tenv k is st = .ok c1 st1 →
            ∃ ext, NdjKernelInv st1.mem (unliftGlobals st1.globals) (ext ++ env1)) := by
        intro k
        induction k with
        | zero =>
          intro _
          exact ⟨fun _ _ _ _ _ _ _ h => by simp [typedEvalInstr] at h,
                 fun _ _ _ _ _ _ _ h => by simp [typedEvalInstrs] at h⟩
        | succ m ihm =>
          intro hkle; have ⟨ihI, ihIs⟩ := ihm (by omega)
          constructor
          · intro i st env1 c1 st1 hsafe hInv1 hev1
            simp only [typedEvalInstr] at hev1
            cases hp : evalTypedPrim i st with
            | some res =>
              rw [hp] at hev1; cases res with
              | trap _ => cases hev1
              | ok c0 s0 =>
                simp only [TypedEvalResult.ok.injEq] at hev1; rcases hev1 with ⟨rfl, rfl⟩
                exact ⟨[], evalPrim_mono_ndj hsafe hInv1 hp⟩
            | none =>
              rw [hp] at hev1
              cases i with
              | ret | br _ => simp only [TypedEvalResult.ok.injEq] at hev1; rcases hev1 with ⟨rfl, rfl⟩; exact ⟨[], hInv1⟩
              | brIf _ =>
                cases hstk : st.stack with
                | nil => simp [hstk] at hev1
                | cons v rest => cases v with
                  | i64 _ => simp [hstk] at hev1
                  | i32 cond =>
                    rw [hstk] at hev1; dsimp only at hev1; split at hev1 <;>
                    · simp only [TypedEvalResult.ok.injEq] at hev1; rcases hev1 with ⟨rfl, rfl⟩; exact ⟨[], hInv1⟩
              | brTable _ _ =>
                cases hstk : st.stack with
                | nil => simp [hstk] at hev1
                | cons v rest => cases v with
                  | i64 _ => simp [hstk] at hev1
                  | i32 idx =>
                    rw [hstk] at hev1; simp only [TypedEvalResult.ok.injEq] at hev1; rcases hev1 with ⟨rfl, rfl⟩; exact ⟨[], hInv1⟩
              | block bt bdy =>
                simp only [tInstrSafeCalls] at hsafe; dsimp only at hev1
                cases hb : typedEvalInstrs tenv m bdy st with
                | trap _ => rw [hb] at hev1; cases hev1
                | ok cb stb =>
                  rw [hb] at hev1; obtain ⟨ext, hInvB⟩ := ihIs bdy st env1 cb stb hsafe hInv1 hb
                  cases cb with
                  | normal | ret => simp only [TypedEvalResult.ok.injEq] at hev1; rcases hev1 with ⟨rfl, rfl⟩; exact ⟨ext, hInvB⟩
                  | br d => cases d with
                    | zero => cases htk : takeTypedVals bt.arity stb.stack with
                      | none => simp [htk] at hev1
                      | some _ => simp [htk] at hev1; rcases hev1 with ⟨rfl, rfl⟩; exact ⟨ext, hInvB⟩
                    | succ _ => simp only [TypedEvalResult.ok.injEq] at hev1; rcases hev1 with ⟨rfl, rfl⟩; exact ⟨ext, hInvB⟩
              | loop bt bdy =>
                simp only [tInstrSafeCalls] at hsafe; dsimp only at hev1
                cases hb : typedEvalInstrs tenv m bdy st with
                | trap _ => rw [hb] at hev1; cases hev1
                | ok cb stb =>
                  rw [hb] at hev1; obtain ⟨ext1, hInvB⟩ := ihIs bdy st env1 cb stb hsafe hInv1 hb
                  cases cb with
                  | normal | ret => simp only [TypedEvalResult.ok.injEq] at hev1; rcases hev1 with ⟨rfl, rfl⟩; exact ⟨ext1, hInvB⟩
                  | br d => cases d with
                    | zero =>
                      obtain ⟨ext2, hInv2⟩ := ihI (.loop bt bdy) { stb with stack := st.stack } (ext1 ++ env1) c1 st1 hsafe hInvB hev1
                      exact ⟨ext2 ++ ext1, by simpa [List.append_assoc] using hInv2⟩
                    | succ _ => simp only [TypedEvalResult.ok.injEq] at hev1; rcases hev1 with ⟨rfl, rfl⟩; exact ⟨ext1, hInvB⟩
              | ifElse bt tb eb =>
                simp only [tInstrSafeCalls, Bool.and_eq_true] at hsafe
                cases hstk : st.stack with
                | nil => simp [hstk] at hev1
                | cons v rest => cases v with
                  | i64 _ => simp [hstk] at hev1
                  | i32 cond =>
                    rw [hstk] at hev1; dsimp only at hev1
                    have hbrSafe : tInstrsSafeCalls (fun f => f == fidx || callOk f) (if (cond != 0) = true then tb else eb) = true := by
                      split; exact hsafe.1; exact hsafe.2
                    cases hb : typedEvalInstrs tenv m (if (cond != 0) = true then tb else eb) { st with stack := rest } with
                    | trap _ => rw [hb] at hev1; cases hev1
                    | ok cb stb =>
                      rw [hb] at hev1; obtain ⟨ext, hInvB⟩ := ihIs _ { st with stack := rest } env1 cb stb hbrSafe hInv1 hb
                      cases cb with
                      | normal | ret => simp only [TypedEvalResult.ok.injEq] at hev1; rcases hev1 with ⟨rfl, rfl⟩; exact ⟨ext, hInvB⟩
                      | br d => cases d with
                        | zero => cases htk : takeTypedVals bt.arity stb.stack with
                          | none => simp [htk] at hev1
                          | some _ => simp [htk] at hev1; rcases hev1 with ⟨rfl, rfl⟩; exact ⟨ext, hInvB⟩
                        | succ _ => simp only [TypedEvalResult.ok.injEq] at hev1; rcases hev1 with ⟨rfl, rfl⟩; exact ⟨ext, hInvB⟩
              | call f =>
                simp only [tInstrSafeCalls, Bool.or_eq_true, beq_iff_eq] at hsafe; dsimp only at hev1
                cases hfnC : tenv.funcs f with
                | none => rw [hfnC] at hev1; cases hev1
                | some spC =>
                  rw [hfnC] at hev1; dsimp only at hev1
                  cases hdecC : TypedDecode.decodeTypedBody spC.rawBytes with
                  | none => rw [hdecC] at hev1; cases hev1
                  | some bdC =>
                    rw [hdecC] at hev1; dsimp only at hev1
                    cases hpop : popTypedArgs spC.sig.paramTypes.length st.stack with
                    | none => rw [hpop] at hev1; cases hev1
                    | some p =>
                      rw [hpop] at hev1; rcases p with ⟨argsC, callerStk⟩; dsimp only at hev1
                      cases hchkC : checkValTypes argsC spC.sig.paramTypes with
                      | false => simp [hchkC] at hev1
                      | true =>
                        simp only [hchkC, ↓reduceIte] at hev1
                        cases hb : typedEvalInstrs tenv m bdC.instrs
                            { locals := initTypedLocals argsC bdC.localTypes, globals := st.globals, mem := st.mem, stack := [] } with
                        | trap _ => rw [hb] at hev1; cases hev1
                        | ok cb stb =>
                          rw [hb] at hev1; cases cb with
                          | br _ => simp at hev1
                          | normal | ret =>
                            dsimp only at hev1
                            have hExt : ∃ ext, NdjKernelInv stb.mem (unliftGlobals stb.globals) (ext ++ env1) := by
                              rcases hsafe with rfl | hfOk
                              · exact ih m (by omega) spC bdC argsC st.globals st.mem env1 _ stb hfnC hdecC hInv1 hb (by simp)
                              · exact hCalls f hfOk spC bdC argsC st.globals st.mem env1 hfnC hdecC hInv1 m _ stb hb (by simp)
                            cases htk : takeTypedVals spC.sig.resultTypes.length stb.stack with
                            | none => simp [htk] at hev1
                            | some retVals =>
                              rw [htk] at hev1; dsimp only at hev1
                              cases hrt : checkValTypes retVals.reverse spC.sig.resultTypes with
                              | false => simp [hrt] at hev1
                              | true =>
                                simp only [hrt, ↓reduceIte, TypedEvalResult.ok.injEq] at hev1
                                rcases hev1 with ⟨rfl, rfl⟩; exact hExt
              | callIndirect _ _ => simp [tInstrSafeCalls] at hsafe
              | _ => cases hev1
          · intro is st env1 c1 st1 hsafe hInv1 hev1
            cases is with
            | nil => simp only [typedEvalInstrs, TypedEvalResult.ok.injEq] at hev1; rcases hev1 with ⟨rfl, rfl⟩; exact ⟨[], hInv1⟩
            | cons i rest =>
              simp only [tInstrsSafeCalls, Bool.and_eq_true] at hsafe; simp only [typedEvalInstrs] at hev1
              cases h1 : typedEvalInstr tenv m i st with
              | trap _ => rw [h1] at hev1; cases hev1
              | ok c2 st2 =>
                rw [h1] at hev1; obtain ⟨ext1, hInv2⟩ := ihI i st env1 c2 st2 hsafe.1 hInv1 h1
                cases c2 with
                | br _ | ret => simp only [TypedEvalResult.ok.injEq] at hev1; rcases hev1 with ⟨rfl, rfl⟩; exact ⟨ext1, hInv2⟩
                | normal =>
                  obtain ⟨ext2, hInv3⟩ := ihIs rest st2 (ext1 ++ env1) c1 st1 hsafe.2 hInv2 hev1
                  exact ⟨ext2 ++ ext1, by simpa [List.append_assoc] using hInv3⟩
      exact (hStep fuel hle).2 body.instrs _ env0 c st' hchk hInv0 hev
  intro spec' body args gv0 m0 env0 hfn' hdec hInv0 fuel c st' hev hc
  exact hFuel fuel fuel (Nat.le_refl _) spec' body args gv0 m0 env0 c st' hfn' hdec hInv0 hev hc

theorem verifyTyped_funcs_of_eq {f : Nat} {s : FuncSpec}
    (h : verifyKernelEnv f = some s) : verifyTypedKernelEnv.funcs f = some (liftSpec s) := by
  simp only [verifyTypedKernelEnv, liftModuleEnv, h, Option.map_some]

local macro "tstep" : tactic => `(tactic| (refine tpwp_prim rfl ?_; dsimp only))

theorem tpwp_store32_ndj {tenv is loc gv m addr off val Q}
    (h : ∀ ea m', effectiveAddr addr off = some ea → m.store32 ea val = some m' →
      TPWP tenv is { locals := loc, globals := gv, mem := m', stack := [] } Q) :
    TPWP tenv (.i32Store 2 off :: is)
      { locals := loc, globals := gv, mem := m, stack := [.i32 val, .i32 addr] } Q := by
  apply tpwp_cons; intro fuel c1 st1 hev
  cases fuel with | zero => simp [typedEvalInstr] at hev | succ _ =>
  simp only [typedEvalInstr, evalTypedPrim] at hev
  cases hea : effectiveAddr addr off with
  | none => rw [hea] at hev; cases hev
  | some ea =>
    rw [hea] at hev; dsimp only at hev
    cases hst : m.store32 ea val with
    | none => rw [hst] at hev; cases hev
    | some m' =>
      rw [hst] at hev; simp only [TypedEvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
      exact h ea m' hea hst

theorem ndjKernelInv_store32 {m m' : ByteMem} {gv : Nat → Val} {env : VEnv}
    {addr val : UInt32} (hst : m.store32 addr val = some m')
    (hnw : addr.toNat + 4 ≤ 2 ^ 32) (hReg : ∀ k < 4, NdjWriteRegion (addr.toNat + k))
    (hInv : NdjKernelInv m (unliftGlobals gv) env) :
    NdjKernelInv m' (unliftGlobals gv) env := by
  have hMod : Modifies NdjWriteRegion NdjGlobals
      ⟨fun _ => 0, unliftGlobals gv, m, []⟩ ⟨fun _ => 0, unliftGlobals gv, m', []⟩ :=
    Modifies.store32 hst hnw hReg
  obtain ⟨A⟩ := hInv.arena
  exact ⟨canariesIntact_of_modifies_ndj hMod hInv.canaries, hInv.validEnv, ⟨arenaValid_of_modifies_ndj hMod A⟩⟩

private theorem tpwp_load32_any {tenv is loc gv m addr stk Q}
    (h : ∀ v : UInt32, m.load32 addr = some v →
      TPWP tenv is { locals := loc, globals := gv, mem := m, stack := .i32 v :: stk } Q) :
    TPWP tenv (.i32Load 2 0 :: is)
      { locals := loc, globals := gv, mem := m, stack := .i32 addr :: stk } Q := by
  apply tpwp_cons; intro fuel c1 st1 hev
  cases fuel with | zero => simp [typedEvalInstr] at hev | succ _ =>
  simp only [typedEvalInstr, evalTypedPrim] at hev
  cases hea : effectiveAddr addr 0 with
  | none => rw [hea] at hev; cases hev
  | some ea =>
    have hEq : ea = addr := by
      unfold effectiveAddr at hea; split at hea
      · simp only [UInt32.zero_add, Option.some.injEq] at hea; exact hea.symm
      · cases hea
    subst hEq; rw [hea] at hev; dsimp only at hev
    cases hld : m.load32 ea with
    | none => rw [hld] at hev; cases hev
    | some v =>
      rw [hld] at hev; simp only [TypedEvalResult.ok.injEq] at hev; rcases hev with ⟨rfl, rfl⟩
      exact h v hld

/-- `$set_error` (`spec_4`) satisfies `TypedFuncPost` preserving `NdjKernelInv`. -/
theorem verify_set_error_tpwp_ndj (args : List Val) (gv0 : Nat → Val) (m0 : ByteMem) (env0 : VEnv)
    (hInv0 : NdjKernelInv m0 (unliftGlobals gv0) env0) :
    TPWP verifyTypedKernelEnv
      [.i32Const 0, .i32Load 2 0, .i32Eqz, .localGet 0, .i32Eqz, .i32Or,
        .ifElse .empty [.i32Const 0, .localGet 0, .i32Store 2 0, .i32Const 4, .localGet 1, .i32Store 2 0,
          .i32Const 8, .localGet 2, .i32Store 2 0] []]
      { locals := initTypedLocals args [], globals := gv0, mem := m0, stack := [] }
      (TypedFuncPost (fun st' => NdjKernelInv st'.mem (unliftGlobals st'.globals) env0)) := by
  tstep; apply tpwp_load32_any; intro _ _; tstep; tstep
  cases h0 : initTypedLocals args [] 0 with
  | i64 _ =>
    apply tpwp_cons; intro fuel _ _ hev
    cases fuel with | zero => simp [typedEvalInstr] at hev | succ _ => simp [typedEvalInstr, evalTypedPrim] at hev
  | i32 _ =>
    tstep; tstep; apply tpwp_ifElse_void
    · intro _
      tstep; tstep; rw [h0]; apply tpwp_store32_ndj; intro ea1 m1 hea1 hst1
      have hEa1 : ea1 = 0 := by unfold effectiveAddr at hea1; split at hea1 <;> simp_all
      subst hEa1; have hI1 := ndjKernelInv_store32 hst1 (by decide) (fun k hk => Or.inl (by simp [ErrorRegion]; omega)) hInv0
      tstep; tstep
      cases h1 : initTypedLocals args [] 1 with
      | i64 _ =>
        apply tpwp_cons; intro fuel _ _ hev
        cases fuel with | zero => simp [typedEvalInstr] at hev | succ _ => simp [typedEvalInstr, evalTypedPrim] at hev
      | i32 _ =>
        apply tpwp_store32_ndj; intro ea2 m2 hea2 hst2
        have hEa2 : ea2 = 4 := by unfold effectiveAddr at hea2; split at hea2 <;> simp_all
        subst hEa2; have hI2 := ndjKernelInv_store32 hst2 (by decide) (fun k hk => Or.inl (by simp [ErrorRegion]; omega)) hI1
        tstep; tstep
        cases h2 : initTypedLocals args [] 2 with
        | i64 _ =>
          apply tpwp_cons; intro fuel _ _ hev
          cases fuel with | zero => simp [typedEvalInstr] at hev | succ _ => simp [typedEvalInstr, evalTypedPrim] at hev
        | i32 _ =>
          apply tpwp_store32_ndj; intro ea3 m3 hea3 hst3
          have hEa3 : ea3 = 8 := by unfold effectiveAddr at hea3; split at hea3 <;> simp_all
          subst hEa3; have hI3 := ndjKernelInv_store32 hst3 (by decide) (fun k hk => Or.inl (by simp [ErrorRegion]; omega)) hI2
          apply tpwp_nil; apply tpwp_nil; exact hI3
    · intro _; apply tpwp_nil; apply tpwp_nil; exact hInv0

/-- `$set_error` (`spec_4`) satisfies `CalleeMonoNdjInv verifyTypedKernelEnv 4`. -/
theorem verify_set_error_mono : CalleeMonoNdjInv verifyTypedKernelEnv FuncId.set_error := by
  intro spec body args gv0 m0 env0 hfn hdec hInv0
  have h4fn := verifyTyped_funcs_of_eq verifyKernelEnv_set_error
  rw [h4fn] at hfn; cases hfn
  have h4dec : TypedDecode.decodeTypedBody GeneratedVerify.spec_4.rawBytes =
      some ⟨[], [.i32Const 0, .i32Load 2 0, .i32Eqz, .localGet 0, .i32Eqz, .i32Or,
        .ifElse .empty [.i32Const 0, .localGet 0, .i32Store 2 0, .i32Const 4, .localGet 1, .i32Store 2 0,
          .i32Const 8, .localGet 2, .i32Store 2 0] []]⟩ := by
    simpa [liftBody, liftInstr, liftBlockType] using
      TypedDecode.decodeBody_implies_typed (rfl : Decode.decodeBody GeneratedVerify.spec_4.rawBytes = _)
  dsimp only [liftSpec] at hdec; rw [h4dec] at hdec; cases hdec
  refine tpwp_conseq (verify_set_error_tpwp_ndj args gv0 m0 env0 hInv0) ?_
  intro c st' h hc; cases c with
  | br _ => exact False.elim h
  | normal | ret => exact ⟨[], h⟩

end Proofs.NdjsonEntry
