import Proofs.NdjsonEntry.WasiStartPwp

/-!
  `Proofs.NdjsonEntry.WasiNoCallLift` — Wave 28 Track B3:
  Universal no-call `TPWP → WasiPWP` lift, `IoNdjGlobals` `WasiArenaInv` frame lemma,
  and real-bytecode `WasiPWP` contracts on `verifyTypedKernelEnv` for:
  - `$set_error` (`spec_4`), `$get_error` (`spec_5`), `$check_canaries` (`spec_9`),
    `$ndj_stream_init` (`spec_341`), and `$get_ndjson_decls_checked` (`spec_344`).
-/

namespace Proofs.NdjsonEntry

open Wasm Wasm.Hoare Wasm.TypedDecode Kernel Spec Generated.Vertical GeneratedVerify
open Proofs.VerticalCore Proofs.VerticalF3

local macro "wstep" : tactic => `(tactic| (refine wpwp_prim rfl ?_; dsimp only))

-- =============================================================================
-- 1. Universal No-Call `TPWP → WasiPWP` Lift & `IoNdjGlobals` Frame Lemma
-- =============================================================================

mutual
  private theorem wasiEvalInstr_nocall_eq (host : WasiHost) (tenv : TypedModuleEnv) :
      ∀ fuel i st, tInstrNoCall i = true →
        (∀ code st', wasiEvalInstr host tenv fuel i st ≠ .exited code st') ∧
        (∀ c st', wasiEvalInstr host tenv fuel i st = .ok c st' →
          typedEvalInstr tenv fuel i st = .ok c st')
    | 0, _, _, _ => ⟨fun _ _ h => by simp [wasiEvalInstr] at h, fun _ _ h => by simp [wasiEvalInstr] at h⟩
    | fuel + 1, i, st, hnc => by
      constructor
      · intro code st' h
        simp only [wasiEvalInstr] at h
        cases hp : evalTypedPrim i st with
        | some res => rw [hp] at h; cases res <;> cases h
        | none =>
          rw [hp] at h
          cases i with
          | call _ => simp [tInstrNoCall] at hnc
          | ret | br _ => cases h
          | brIf _ =>
            cases hstk : st.stack with
            | nil => simp [hstk] at h
            | cons v rest => cases v with
              | i64 _ => simp [hstk] at h
              | i32 c => rw [hstk] at h; dsimp only at h; split at h <;> cases h
          | block bt body =>
            simp only [tInstrNoCall] at hnc
            have ih := wasiEvalInstrs_nocall_eq host tenv fuel body st hnc
            dsimp only at h
            cases hb : wasiEvalInstrs host tenv fuel body st with
            | trap _ => simp [hb] at h
            | exited c' s' => exact ih.1 c' s' hb
            | ok cb stb =>
              simp only [hb] at h; cases cb with
              | normal | ret => cases h
              | br d => cases d with
                | zero => cases htk : takeTypedVals bt.arity stb.stack <;> simp [htk] at h
                | succ _ => cases h
          | loop bt body =>
            simp only [tInstrNoCall] at hnc
            have ih := wasiEvalInstrs_nocall_eq host tenv fuel body st hnc
            dsimp only at h
            cases hb : wasiEvalInstrs host tenv fuel body st with
            | trap _ => simp [hb] at h
            | exited c' s' => exact ih.1 c' s' hb
            | ok cb stb =>
              simp only [hb] at h; cases cb with
              | normal | ret => cases h
              | br d => cases d with
                | zero => exact (wasiEvalInstr_nocall_eq host tenv fuel (.loop bt body) { stb with stack := st.stack } hnc).1 code st' h
                | succ _ => cases h
          | ifElse bt tb eb =>
            simp only [tInstrNoCall, Bool.and_eq_true] at hnc
            cases hstk : st.stack with
            | nil => simp [hstk] at h
            | cons v rest => cases v with
              | i64 _ => simp [hstk] at h
              | i32 c =>
                rw [hstk] at h; dsimp only at h
                have hbr : tInstrsNoCall (if (c != 0) = true then tb else eb) = true := by
                  split; exact hnc.1; exact hnc.2
                have ih := wasiEvalInstrs_nocall_eq host tenv fuel _ { st with stack := rest } hbr
                cases hb : wasiEvalInstrs host tenv fuel (if (c != 0) = true then tb else eb) { st with stack := rest } with
                | trap _ => rw [hb] at h; cases h
                | exited c' s' => exact ih.1 c' s' hb
                | ok cb stb =>
                  rw [hb] at h; cases cb with
                  | normal | ret => cases h
                  | br d => cases d with
                    | zero => cases htk : takeTypedVals bt.arity stb.stack <;> simp [htk] at h
                    | succ _ => cases h
          | _ => cases h
      · intro c st' h
        simp only [wasiEvalInstr] at h
        simp only [typedEvalInstr]
        cases hp : evalTypedPrim i st with
        | some res =>
          rw [hp] at h
          cases res with
          | trap _ => cases h
          | ok c0 s0 => simp only [WasiEvalResult.ok.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl
        | none =>
          rw [hp] at h
          cases i with
          | call _ => simp [tInstrNoCall] at hnc
          | ret | br _ => simp only [WasiEvalResult.ok.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl
          | brIf _ =>
            cases hstk : st.stack with
            | nil => simp [hstk] at h
            | cons v rest => cases v with
              | i64 _ => simp [hstk] at h
              | i32 cond =>
                rw [hstk] at h; dsimp only at h ⊢
                split at h <;> rename_i hc <;> simp only [hc, ↓reduceIte]
                · simp only [WasiEvalResult.ok.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl
                · simp only [WasiEvalResult.ok.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl
          | block bt body =>
            simp only [tInstrNoCall] at hnc
            have ih := wasiEvalInstrs_nocall_eq host tenv fuel body st hnc
            dsimp only at h ⊢
            cases hb : wasiEvalInstrs host tenv fuel body st with
            | trap _ => simp [hb] at h
            | exited c' s' => exact False.elim (ih.1 c' s' hb)
            | ok cb stb =>
              simp only [hb] at h; rw [ih.2 cb stb hb]
              cases cb with
              | normal | ret => simp only [WasiEvalResult.ok.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl
              | br d => cases d with
                | zero =>
                  cases htk : takeTypedVals bt.arity stb.stack with
                  | none => simp [htk] at h
                  | some vals => simp only [htk, WasiEvalResult.ok.injEq] at h ⊢; rcases h with ⟨rfl, rfl⟩; rfl
                | succ _ => simp only [WasiEvalResult.ok.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl
          | loop bt body =>
            simp only [tInstrNoCall] at hnc
            have ih := wasiEvalInstrs_nocall_eq host tenv fuel body st hnc
            dsimp only at h ⊢
            cases hb : wasiEvalInstrs host tenv fuel body st with
            | trap _ => simp [hb] at h
            | exited c' s' => exact False.elim (ih.1 c' s' hb)
            | ok cb stb =>
              simp only [hb] at h; rw [ih.2 cb stb hb]
              cases cb with
              | normal | ret => simp only [WasiEvalResult.ok.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl
              | br d => cases d with
                | zero => exact (wasiEvalInstr_nocall_eq host tenv fuel (.loop bt body) { stb with stack := st.stack } hnc).2 c st' h
                | succ _ => simp only [WasiEvalResult.ok.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl
          | ifElse bt tb eb =>
            simp only [tInstrNoCall, Bool.and_eq_true] at hnc
            cases hstk : st.stack with
            | nil => simp [hstk] at h
            | cons v rest => cases v with
              | i64 _ => simp [hstk] at h
              | i32 cond =>
                rw [hstk] at h; dsimp only at h ⊢
                have hbr : tInstrsNoCall (if (cond != 0) = true then tb else eb) = true := by
                  split; exact hnc.1; exact hnc.2
                have ih := wasiEvalInstrs_nocall_eq host tenv fuel _ { st with stack := rest } hbr
                cases hb : wasiEvalInstrs host tenv fuel (if (cond != 0) = true then tb else eb) { st with stack := rest } with
                | trap _ => rw [hb] at h; cases h
                | exited c' s' => exact False.elim (ih.1 c' s' hb)
                | ok cb stb =>
                  rw [hb] at h; rw [ih.2 cb stb hb]
                  cases cb with
                  | normal | ret => simp only [WasiEvalResult.ok.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl
                  | br d => cases d with
                    | zero =>
                      cases htk : takeTypedVals bt.arity stb.stack with
                      | none => simp [htk] at h
                      | some vals => simp only [htk, WasiEvalResult.ok.injEq] at h ⊢; rcases h with ⟨rfl, rfl⟩; rfl
                    | succ _ => simp only [WasiEvalResult.ok.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl
          | _ => cases h

  private theorem wasiEvalInstrs_nocall_eq (host : WasiHost) (tenv : TypedModuleEnv) :
      ∀ fuel is st, tInstrsNoCall is = true →
        (∀ code st', wasiEvalInstrs host tenv fuel is st ≠ .exited code st') ∧
        (∀ c st', wasiEvalInstrs host tenv fuel is st = .ok c st' →
          typedEvalInstrs tenv fuel is st = .ok c st')
    | 0, _, _, _ => ⟨fun _ _ h => by simp [wasiEvalInstrs] at h, fun _ _ h => by simp [wasiEvalInstrs] at h⟩
    | _ + 1, [], _, _ =>
      ⟨fun _ _ h => by simp [wasiEvalInstrs] at h,
       fun c st' h => by simp only [wasiEvalInstrs, WasiEvalResult.ok.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl⟩
    | fuel + 1, i :: is, st, hnc => by
      simp only [tInstrsNoCall, Bool.and_eq_true] at hnc
      have ih1 := wasiEvalInstr_nocall_eq host tenv fuel i st hnc.1
      constructor
      · intro code st' h
        simp only [wasiEvalInstrs] at h
        cases h1 : wasiEvalInstr host tenv fuel i st with
        | trap _ => simp [h1] at h
        | exited c1 s1 => exact ih1.1 c1 s1 h1
        | ok c1 s1 =>
          simp only [h1] at h; cases c1 with
          | br _ | ret => cases h
          | normal => exact (wasiEvalInstrs_nocall_eq host tenv fuel is s1 hnc.2).1 code st' h
      · intro c st' h
        simp only [wasiEvalInstrs] at h; simp only [typedEvalInstrs]
        cases h1 : wasiEvalInstr host tenv fuel i st with
        | trap _ => simp [h1] at h
        | exited c1 s1 => exact False.elim (ih1.1 c1 s1 h1)
        | ok c1 s1 =>
          simp only [h1] at h; rw [ih1.2 c1 s1 h1]
          cases c1 with
          | br _ | ret => simp only [WasiEvalResult.ok.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl
          | normal => exact (wasiEvalInstrs_nocall_eq host tenv fuel is s1 hnc.2).2 c st' h
end

/-- Universal lift: any no-call `TPWP` immediately implies `WasiPWP` with any `QExit`. -/
theorem wasiPWP_of_tpwp_nocall {host tenv instrs st0 Q QExit}
    (hnc : tInstrsNoCall instrs = true) (ht : TPWP tenv instrs st0 Q) :
    WasiPWP host tenv instrs st0 Q QExit := by
  intro fuel
  have heq := wasiEvalInstrs_nocall_eq host tenv fuel instrs st0 hnc
  cases hev : wasiEvalInstrs host tenv fuel instrs st0 with
  | trap _ => trivial
  | exited code st' => exact False.elim (heq.1 code st' hev)
  | ok c st' => exact ht fuel c st' (heq.2 c st' hev)

/-- `Modifies NdjWriteRegion IoNdjGlobals` preserves `WasiArenaInv`. -/
theorem wasiArenaInv_of_modifies_io_ndj {m0 m1 : ByteMem} {g0 g1 : Nat → UInt32} {env : VEnv}
    (hMod : Modifies NdjWriteRegion IoNdjGlobals ⟨fun _ => 0, g0, m0, []⟩ ⟨fun _ => 0, g1, m1, []⟩)
    (hInv : WasiArenaInv m0 g0 env) : WasiArenaInv m1 g1 env := by
  have hCan1 := canariesIntact_of_modifies_io_ndj hMod hInv.canaries
  obtain ⟨mA0, hA0Sz, hA0Ag, ⟨A0⟩⟩ := hInv.arena
  let mA1 : ByteMem :=
    { sizeBytes := m1.sizeBytes
      read8 := fun a => if 0x00000100 ≤ a.toNat ∧ a.toNat < 0x00000190 then mA0.read8 a else m1.read8 a
      writeLog := mA0.writeLog }
  have hModA : Modifies NdjWriteRegion IoNdjGlobals ⟨fun _ => 0, g0, mA0, []⟩ ⟨fun _ => 0, g1, mA1, []⟩ := by
    refine ⟨hMod.1.trans hA0Sz.symm, fun a ha => ?_, hMod.2.2⟩
    simp only [mA1]; split
    · rfl
    · rename_i hNotScr; rw [hMod.2.1 a ha, hA0Ag a hNotScr]
  exact ⟨hCan1, hInv.validEnv, mA1, rfl, fun a ha => by
    simp only [mA1, WasiScratchRegion] at ha ⊢; simp [ha],
    ⟨arenaValid_of_modifies_io_ndj hModA A0⟩⟩

-- =============================================================================
-- 2. Real-Bytecode Lookups & Simple No-Call Kernel Helpers (`4, 5, 9, 341, 344`)
-- =============================================================================

section ExtraVerifyLookups
set_option maxRecDepth 2048
theorem verifyKernelEnv_get_error : verifyKernelEnv FuncId.get_error = some GeneratedVerify.spec_5 := rfl
theorem verifyKernelEnv_write_canaries : verifyKernelEnv 8 = some GeneratedVerify.spec_8 := rfl
theorem verifyKernelEnv_kernel_init : verifyKernelEnv FuncId.kernel_init = some GeneratedVerify.spec_10 := rfl
theorem verifyKernelEnv_wasi_fmt_u32 : verifyKernelEnv VerifyFuncId.wasi_fmt_u32 = some GeneratedVerify.spec_359 := rfl
theorem verifyKernelEnv_wasi_write_all : verifyKernelEnv VerifyFuncId.wasi_write_all = some GeneratedVerify.spec_360 := rfl
theorem verifyKernelEnv_wasi_fail : verifyKernelEnv VerifyFuncId.wasi_fail = some GeneratedVerify.spec_361 := rfl
theorem verify_spec_5_raw : GeneratedVerify.spec_5.rawBytes = Generated.rawBody_get_error := rfl
theorem verify_spec_8_raw : GeneratedVerify.spec_8.rawBytes = Generated.rawBody_write_canaries := rfl
theorem verify_spec_9_raw : GeneratedVerify.spec_9.rawBytes = Generated.rawBody_check_canaries := rfl
end ExtraVerifyLookups

theorem verifyTyped_funcs {f : Nat} {s : FuncSpec}
    (h : verifyKernelEnv f = some s) : verifyTypedKernelEnv.funcs f = some (liftSpec s) := by
  simp only [verifyTypedKernelEnv, liftModuleEnv, h, Option.map_some]

/-- 1. `$set_error` (`spec_4`) contract on `verifyTypedKernelEnv`. -/
theorem verify_set_error_wpwp (host : WasiHost) (code a b : UInt32) (m0 : ByteMem) (g0 : Nat → UInt32) :
    ∃ spec body, verifyTypedKernelEnv.funcs FuncId.set_error = some spec ∧
      spec.sig = { paramTypes := [.i32, .i32, .i32], resultTypes := [] } ∧
      TypedDecode.decodeTypedBody spec.rawBytes = some body ∧
      WasiPWP host verifyTypedKernelEnv body.instrs
        { locals := initTypedLocals [.i32 code, .i32 a, .i32 b] body.localTypes,
          globals := liftLocals g0, mem := m0, stack := [] }
        (fun c st' => (c = .normal ∨ c = .ret) ∧ st'.stack = [] ∧ st'.globals = liftLocals g0)
        (fun ec _ => ec ≠ 0) := by
  obtain ⟨body, hdec, htpwp⟩ := verify_set_error_tpwp code a b g0 m0
  refine ⟨liftSpec GeneratedVerify.spec_4, body, verifyTyped_funcs verifyKernelEnv_set_error, rfl, hdec, ?_⟩
  have hnc : tInstrsNoCall body.instrs = true := by
    have h4 : TypedDecode.decodeTypedBody GeneratedVerify.spec_4.rawBytes =
        some (liftBody ⟨0, [.i32Const 0, .i32Load 2 0, .i32Eqz, .localGet 0, .i32Eqz, .i32Or,
          .ifElse .empty [.i32Const 0, .localGet 0, .i32Store 2 0, .i32Const 4, .localGet 1, .i32Store 2 0,
            .i32Const 8, .localGet 2, .i32Store 2 0] []]⟩) :=
      TypedDecode.decodeBody_implies_typed (rfl : Decode.decodeBody GeneratedVerify.spec_4.rawBytes = _)
    rw [h4] at hdec; cases hdec
    simp [liftBody, liftInstr, tInstrsNoCall, tInstrNoCall]
  refine wpwp_conseq (wasiPWP_of_tpwp_nocall hnc htpwp) ?_ (fun _ _ h => h)
  intro c st' h; cases c with
  | br _ => exact False.elim h
  | normal => exact ⟨Or.inl rfl, h.1, h.2.1⟩
  | ret => exact ⟨Or.inr rfl, h.1, h.2.1⟩

/-- 2. `$get_error` (`spec_5`) contract on `verifyTypedKernelEnv`. -/
theorem verify_get_error_wpwp (host : WasiHost) (m0 : ByteMem) (g0 : Nat → UInt32) :
    ∃ spec body, verifyTypedKernelEnv.funcs FuncId.get_error = some spec ∧
      spec.sig = { paramTypes := [], resultTypes := [.i32] } ∧
      TypedDecode.decodeTypedBody spec.rawBytes = some body ∧
      WasiPWP host verifyTypedKernelEnv body.instrs
        { locals := initTypedLocals [] body.localTypes, globals := liftLocals g0, mem := m0, stack := [] }
        (fun c st' => (c = .normal ∨ c = .ret) ∧ (∃ v : UInt32, st'.stack = [.i32 v]) ∧
          st'.globals = liftLocals g0 ∧ st'.mem = m0)
        (fun ec _ => ec ≠ 0) := by
  have hdec : TypedDecode.decodeTypedBody GeneratedVerify.spec_5.rawBytes =
      some ⟨[], [.i32Const 0, .i32Load 2 0]⟩ := by
    rw [verify_spec_5_raw]
    simpa [liftBody, liftInstr] using TypedDecode.decodeBody_implies_typed Proofs.MemorySafety.decode_get_error
  refine ⟨liftSpec GeneratedVerify.spec_5, _, verifyTyped_funcs verifyKernelEnv_get_error, rfl, hdec, ?_⟩
  wstep; apply wpwp_load32; intro v _; apply wpwp_nil; exact ⟨Or.inl rfl, ⟨v, rfl⟩, rfl, rfl⟩

/-- 3. `$get_ndjson_decls_checked` (`spec_344`) contract on `verifyTypedKernelEnv`. -/
theorem verify_decls_checked_wpwp (host : WasiHost) (m0 : ByteMem) (g0 : Nat → UInt32) :
    ∃ spec body, verifyTypedKernelEnv.funcs FuncId.get_ndjson_decls_checked = some spec ∧
      spec.sig = { paramTypes := [], resultTypes := [.i32] } ∧
      TypedDecode.decodeTypedBody spec.rawBytes = some body ∧
      WasiPWP host verifyTypedKernelEnv body.instrs
        { locals := initTypedLocals [] body.localTypes, globals := liftLocals g0, mem := m0, stack := [] }
        (fun c st' => (c = .normal ∨ c = .ret) ∧ (∃ v : UInt32, st'.stack = [.i32 v]) ∧
          st'.globals = liftLocals g0 ∧ st'.mem = m0)
        (fun ec _ => ec ≠ 0) := by
  have hdec : TypedDecode.decodeTypedBody GeneratedVerify.spec_344.rawBytes =
      some ⟨[], [.globalGet 43]⟩ := by
    simpa [liftBody, liftInstr] using
      TypedDecode.decodeBody_implies_typed (rfl : Decode.decodeBody GeneratedVerify.spec_344.rawBytes = some ⟨0, [.globalGet 43]⟩)
  refine ⟨liftSpec GeneratedVerify.spec_344, _, verifyTyped_funcs verifyKernelEnv_get_ndjson_decls_checked,
    rfl, hdec, ?_⟩
  wstep; apply wpwp_nil; exact ⟨Or.inl rfl, ⟨g0 43, rfl⟩, rfl, rfl⟩

/-- 4. `$check_canaries` (`spec_9`) contract on `verifyTypedKernelEnv`. -/
private theorem checkCanaries_wpwp_aux {host tenv loc g m QExit} :
    ∀ addrs : List UInt32,
      WasiPWP host tenv ((Proofs.MemorySafety.checkCanaryInstrs addrs).map liftInstr)
        { locals := loc, globals := liftLocals g, mem := m, stack := [] }
        (fun c st' => (c = .normal ∨ c = .ret) ∧ (∃ v : UInt32, st'.stack = [.i32 v]) ∧
          st'.globals = liftLocals g ∧ st'.mem = m) QExit
  | [] => by
    simp only [Proofs.MemorySafety.checkCanaryInstrs, List.map_cons, List.map_nil, liftInstr]
    wstep; apply wpwp_nil; exact ⟨Or.inl rfl, ⟨1, rfl⟩, rfl, rfl⟩
  | a :: rest => by
    simp only [Proofs.MemorySafety.checkCanaryInstrs, List.map_cons, List.map_nil, liftInstr, liftBlockType]
    wstep; apply wpwp_load32; intro v _; wstep; wstep
    apply wpwp_ifElse_void
    · intro _; wstep; apply wpwp_ret; exact ⟨Or.inr rfl, ⟨0, rfl⟩, rfl, rfl⟩
    · intro _; apply wpwp_nil; exact checkCanaries_wpwp_aux rest

theorem verify_check_canaries_wpwp (host : WasiHost) (m0 : ByteMem) (g0 : Nat → UInt32) :
    ∃ spec body, verifyTypedKernelEnv.funcs FuncId.check_canaries = some spec ∧
      spec.sig = { paramTypes := [], resultTypes := [.i32] } ∧
      TypedDecode.decodeTypedBody spec.rawBytes = some body ∧
      WasiPWP host verifyTypedKernelEnv body.instrs
        { locals := initTypedLocals [] body.localTypes, globals := liftLocals g0, mem := m0, stack := [] }
        (fun c st' => (c = .normal ∨ c = .ret) ∧ (∃ v : UInt32, st'.stack = [.i32 v]) ∧
          st'.globals = liftLocals g0 ∧ st'.mem = m0)
        (fun ec _ => ec ≠ 0) := by
  have hdec : TypedDecode.decodeTypedBody GeneratedVerify.spec_9.rawBytes =
      some (liftBody ⟨0, Proofs.MemorySafety.checkCanaryInstrs Kernel.canaryAddrs⟩) := by
    rw [verify_spec_9_raw]; exact TypedDecode.decodeBody_implies_typed Proofs.MemorySafety.decode_check_canaries
  refine ⟨liftSpec GeneratedVerify.spec_9, _, verifyTyped_funcs verifyKernelEnv_check_canaries, rfl, hdec,
    checkCanaries_wpwp_aux Kernel.canaryAddrs⟩

/-- 5. `$ndj_stream_init` (`spec_341`) contract on `verifyTypedKernelEnv` under `WasiArenaInv`. -/
theorem verify_ndj_stream_init_wpwp (host : WasiHost) (m0 : ByteMem) (g0 : Nat → UInt32) (env0 : VEnv)
    (hInv : WasiArenaInv m0 g0 env0) :
    ∃ spec body, verifyTypedKernelEnv.funcs FuncId.ndj_stream_init = some spec ∧
      spec.sig = { paramTypes := [], resultTypes := [] } ∧
      TypedDecode.decodeTypedBody spec.rawBytes = some body ∧
      WasiPWP host verifyTypedKernelEnv body.instrs
        { locals := initTypedLocals [] body.localTypes, globals := liftLocals g0, mem := m0, stack := [] }
        (fun c st' => (c = .normal ∨ c = .ret) ∧ st'.stack = [] ∧
          ∃ g', st'.globals = liftLocals g' ∧ WasiArenaInv st'.mem g' env0)
        (fun ec _ => ec ≠ 0) := by
  have hdec : TypedDecode.decodeTypedBody GeneratedVerify.spec_341.rawBytes =
      some (liftBody ⟨1, verifyNdjStreamInitInstrs⟩) :=
    TypedDecode.decodeBody_implies_typed decode_verify_ndj_stream_init
  refine ⟨liftSpec GeneratedVerify.spec_341, _, verifyTyped_funcs verifyKernelEnv_ndj_stream_init, rfl, hdec, ?_⟩
  have hnc : tInstrsNoCall (verifyNdjStreamInitInstrs.map liftInstr) = true := by
    simp [verifyNdjStreamInitInstrs, liftInstr, tInstrsNoCall, tInstrNoCall]
  have hexact : isI32ExactBody (envSigOf (fun _ => none)) verifyNdjStreamInitInstrs = true := by decide
  have hst0 : ({ locals := initTypedLocals [] [.i32], globals := liftLocals g0, mem := m0, stack := [] } : TypedState) =
      liftState { locals := initLocals [], globals := g0, mem := m0, stack := [] } := by
    simp only [liftState, liftStack, List.map_nil]
    have hloc := initTypedLocals_lift [] 1
    simpa [List.replicate] using congrArg (fun l => TypedState.mk l (liftLocals g0) m0 []) hloc
  dsimp only [liftBody, List.replicate]; rw [hst0]
  refine wpwp_conseq (wasiPWP_of_tpwp_nocall hnc
    (tpwp_of_pwp_nocall verifyTypedKernelEnv hnc hexact rfl (verify_ndj_stream_init_pwp (fun _ => none) g0 m0))) ?_ (fun _ _ h => h)
  intro c st' ⟨bs', hst, hpost⟩; subst hst
  cases c with
  | br _ => simp [FuncPost] at hpost
  | normal =>
    simp only [FuncPost] at hpost; obtain ⟨_, hstk, hmod⟩ := hpost
    have hmod' : Modifies NdjWriteRegion IoNdjGlobals ⟨fun _ => 0, g0, m0, []⟩ ⟨fun _ => 0, bs'.globals, bs'.mem, []⟩ :=
      ⟨hmod.1, hmod.2.1, hmod.2.2⟩
    exact ⟨Or.inl rfl, by simp [liftState, liftStack, hstk], bs'.globals, rfl, wasiArenaInv_of_modifies_io_ndj hmod' hInv⟩
  | ret =>
    simp only [FuncPost] at hpost; obtain ⟨_, hstk, hmod⟩ := hpost
    have hmod' : Modifies NdjWriteRegion IoNdjGlobals ⟨fun _ => 0, g0, m0, []⟩ ⟨fun _ => 0, bs'.globals, bs'.mem, []⟩ :=
      ⟨hmod.1, hmod.2.1, hmod.2.2⟩
    exact ⟨Or.inr rfl, by simp [liftState, liftStack, hstk], bs'.globals, rfl, wasiArenaInv_of_modifies_io_ndj hmod' hInv⟩

end Proofs.NdjsonEntry
