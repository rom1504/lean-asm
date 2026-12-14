import Proofs.NdjsonEntry.WasiStartStep
import Proofs.NdjsonEntry.WasiKernelInit

/-!
  `Proofs.NdjsonEntry.WasiStartClosed` — Wave 28 Track B3:
  Closes ALL 10 fields of `WasiStartContracts host verifyTypedKernelEnv` from real
  `build/lean_kernel_verify.wasm` bytecode:
  - `$kernel_init` (`spec_10`) + `$write_canaries` (`spec_8`)
  - `$ndj_stream_init` (`spec_341`), `$ndj_process_line` (`spec_342`),
    `$ndj_skip_ws` (`spec_305`), `$set_error` (`spec_4`), `$get_error` (`spec_5`),
    `$check_canaries` (`spec_9`), `$get_ndjson_decls_checked` (`spec_344`),
    `$wasi_fmt_u32` (`spec_359`), `$wasi_write_all` (`spec_360`), `$wasi_fail` (`spec_361`).

  Flagship theorem **`verify_wasi_start_closed_sound`**:
  End-to-end WASI Preview 1 `_start` (`GeneratedVerify.spec_362`, 591 B) soundness on
  `verifyTypedKernelEnv` starting from fresh Wasm32 memory (`initMem`, `initGlobals`),
  parameterized ONLY by `WasiHostSound host` and `WasiParseLineStepSound host verifyTypedKernelEnv`!
-/

namespace Proofs.NdjsonEntry

open Wasm Wasm.Hoare Wasm.TypedDecode Kernel Spec Generated.Vertical GeneratedVerify
open Proofs.VerticalCore Proofs.VerticalF3

local macro "wstep" : tactic => `(tactic| (refine wpwp_prim rfl ?_; dsimp only))

-- =============================================================================
-- 1. `$ndj_process_line` (`spec_342`) under `WasiPWP`
-- =============================================================================

/-- WASI-aware typed single-line `$ndj_parse_line` (`spec_340`) contract on `tenv`. -/
def WasiParseLineStepSound (host : WasiHost) (tenv : TypedModuleEnv) : Prop :=
  ∀ (env0 : VEnv) (m0 : ByteMem) (g0 : Nat → UInt32),
    WasiArenaInv m0 g0 env0 →
    ∃ spec body,
      tenv.funcs FuncId.ndj_parse_line = some spec ∧
      spec.sig = { paramTypes := [], resultTypes := [.i32] } ∧
      TypedDecode.decodeTypedBody spec.rawBytes = some body ∧
      WasiPWP host tenv body.instrs
        { locals := initTypedLocals [] body.localTypes, globals := liftLocals g0, mem := m0, stack := [] }
        (fun c st' => (c = .normal ∨ c = .ret) ∧
          (st'.stack = [.i32 0] ∨ st'.stack = [.i32 1]) ∧
          ∃ (g' : Nat → UInt32) (ext : List VDecl),
            st'.globals = liftLocals g' ∧ WasiArenaInv st'.mem g' (ext ++ env0))
        (fun code _ => code ≠ 0)

private theorem wasiArenaInv_set_ndj_global {m : ByteMem} {g : Nat → UInt32} {env : VEnv}
    {idx : Nat} {v : UInt32} (hIdx : NdjGlobals idx) (hInv : WasiArenaInv m g env) :
    WasiArenaInv m (setAt g idx v) env := by
  have hMod : Modifies NdjWriteRegion IoNdjGlobals ⟨fun _ => 0, g, m, []⟩ ⟨fun _ => 0, setAt g idx v, m, []⟩ := by
    refine ⟨rfl, fun _ _ => rfl, fun i hi => ?_⟩
    have hne : i ≠ idx := fun h => by subst h; exact hi ⟨by simp only [NdjGlobals] at hIdx; omega, hIdx.2⟩
    simp [setAt, beq_false_of_ne hne]
  exact wasiArenaInv_of_modifies_io_ndj hMod hInv

/-- 10. `$ndj_process_line` (`spec_342`) real-bytecode `WasiPWP` contract on `verifyTypedKernelEnv`. -/
theorem verify_ndj_process_line_wpwp (host : WasiHost)
    (hStep : WasiParseLineStepSound host verifyTypedKernelEnv)
    (bufPtr byteLen : UInt32) (m0 : ByteMem) (g0 : Nat → UInt32) (env0 : VEnv)
    (hInv0 : WasiArenaInv m0 g0 env0) :
    ∃ spec body, verifyTypedKernelEnv.funcs FuncId.ndj_process_line = some spec ∧
      spec.sig = { paramTypes := [.i32, .i32], resultTypes := [.i32] } ∧
      TypedDecode.decodeTypedBody spec.rawBytes = some body ∧
      WasiPWP host verifyTypedKernelEnv body.instrs
        { locals := initTypedLocals [.i32 bufPtr, .i32 byteLen] body.localTypes,
          globals := liftLocals g0, mem := m0, stack := [] }
        (fun c st' => (c = .normal ∨ c = .ret) ∧
          (st'.stack = [.i32 0] ∨ st'.stack = [.i32 1]) ∧
          ∃ g' ext, st'.globals = liftLocals g' ∧ WasiArenaInv st'.mem g' (ext ++ env0))
        (fun code _ => code ≠ 0) := by
  have hdec : TypedDecode.decodeTypedBody GeneratedVerify.spec_342.rawBytes =
      some (liftBody ⟨3, verifyNdjProcessLineInstrs⟩) :=
    TypedDecode.decodeBody_implies_typed decode_verify_ndj_process_line
  refine ⟨liftSpec GeneratedVerify.spec_342, _, verifyTyped_funcs verifyKernelEnv_ndj_process_line, rfl, hdec, ?_⟩
  dsimp only [liftBody, List.replicate]; unfold verifyNdjProcessLineInstrs
  simp only [List.map_cons, List.map_nil, liftInstr, liftBlockType]
  have hloc0 : initTypedLocals [.i32 bufPtr, .i32 byteLen] [.i32, .i32, .i32] 0 = .i32 bufPtr := rfl
  have hloc1 : initTypedLocals [.i32 bufPtr, .i32 byteLen] [.i32, .i32, .i32] 1 = .i32 byteLen := rfl
  wstep; wstep; wstep; simp only [setValAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hloc0]
  wstep; simp only [setValAt, beq_self_eq_true, ↓reduceIte]; wstep
  wstep; simp only [setValAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hloc1]
  wstep; simp only [setValAt, beq_self_eq_true, ↓reduceIte]
  wstep; simp only [setValAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hloc0]
  wstep; wstep; wstep
  apply wpwp_ifElse_void
  · intro _
    wstep; wstep; wstep; simp only [setValAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hloc1]
    obtain ⟨seBody, hSeDec, hSeTpwp⟩ := verify_set_error_tpwp 12 200 byteLen g0 m0
    have hSeNc : tInstrsNoCall seBody.instrs = true := by
      have h4 : TypedDecode.decodeTypedBody GeneratedVerify.spec_4.rawBytes =
          some (liftBody ⟨0, [.i32Const 0, .i32Load 2 0, .i32Eqz, .localGet 0, .i32Eqz, .i32Or,
            .ifElse .empty [.i32Const 0, .localGet 0, .i32Store 2 0, .i32Const 4, .localGet 1, .i32Store 2 0,
              .i32Const 8, .localGet 2, .i32Store 2 0] []]⟩) :=
        TypedDecode.decodeBody_implies_typed (rfl : Decode.decodeBody GeneratedVerify.spec_4.rawBytes = _)
      rw [h4] at hSeDec; cases hSeDec; simp [liftBody, liftInstr, tInstrsNoCall, tInstrNoCall]
    refine wpwp_call_defined (by decide) (args := [.i32 byteLen, .i32 200, .i32 12]) (callerStk := [])
      (verifyTyped_funcs verifyKernelEnv_set_error) hSeDec rfl rfl
      (wpwp_conseq (wasiPWP_of_tpwp_nocall hSeNc hSeTpwp) ?_ (fun _ _ h => h))
    intro c st' hpost; cases c with
    | br _ => exact False.elim hpost
    | normal | ret =>
      obtain ⟨hstk, hg, hmod⟩ := hpost
      refine ⟨by simp, fun retVals htk _ => ?_⟩
      have hnr4 : GeneratedVerify.spec_4.numResults = 0 := rfl
      simp only [liftSpec, List.length_replicate, hnr4, takeTypedVals, Option.some.injEq] at htk; subst htk
      wstep; apply wpwp_ret
      have hmod' : Modifies NdjWriteRegion IoNdjGlobals ⟨fun _ => 0, g0, m0, []⟩ ⟨fun _ => 0, g0, st'.mem, []⟩ :=
        ⟨hmod.1, hmod.2.1, fun _ _ => rfl⟩
      exact ⟨Or.inr trivial, Or.inl rfl, g0, [], hg, wasiArenaInv_of_modifies_io_ndj hmod' hInv0⟩
  · intro _; apply wpwp_nil
    wstep; simp only [setValAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hloc0]
    wstep; simp only [setValAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hloc1]
    wstep; wstep
    wstep; simp only [setValAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hloc0]
    wstep; rw [liftLocals_setAt]
    wstep; simp only [setValAt, beq_self_eq_true, ↓reduceIte]
    wstep; rw [liftLocals_setAt]
    let LoopInv : TypedState → Prop := fun st =>
      st.stack = [] ∧ (∃ e : UInt32, st.locals 4 = .i32 e) ∧
      ∃ (g : Nat → UInt32) (ext : List VDecl),
        st.globals = liftLocals g ∧ WasiArenaInv st.mem g (ext ++ env0)
    have hInvStart : LoopInv
        { locals := setValAt (setValAt (initTypedLocals [.i32 bufPtr, .i32 byteLen] [.i32, .i32, .i32]) 2 (.i32 2147483648)) 4 (.i32 (bufPtr + byteLen)),
          globals := liftLocals (setAt (setAt g0 NdjGlobal.pos bufPtr) NdjGlobal.endPos (bufPtr + byteLen)),
          mem := m0, stack := [] } :=
      ⟨rfl, ⟨bufPtr + byteLen, by simp [setValAt]⟩, _, [], rfl,
       wasiArenaInv_set_ndj_global ⟨by decide, by decide⟩
         (wasiArenaInv_set_ndj_global ⟨by decide, by decide⟩ hInv0)⟩
    apply wpwp_block_void
    refine wpwp_loop_void LoopInv hInvStart ?_
    intro st ⟨hstkL, ⟨eVal, he4⟩, gL, extL, hgL, hInvL⟩
    rcases st with ⟨locL, globL, memL, stkL⟩; dsimp only at *; subst hstkL hgL
    unfold verifyNdjProcessLineLoopBody
    simp only [List.map_cons, List.map_nil, liftInstr, liftBlockType]
    wstep; simp only [liftLocals]; wstep
    wstep; simp only [setValAt, beq_self_eq_true, ↓reduceIte]
    wstep; simp only [setValAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, he4]; wstep
    apply wpwp_brIf
    · intro _; wstep; apply wpwp_nil; exact ⟨Or.inl rfl, Or.inr rfl, gL, extL, rfl, hInvL⟩
    · intro _
      wstep; simp only [setValAt, beq_self_eq_true, ↓reduceIte]
      apply wpwp_load8U; intro _ _; wstep; wstep
      let QFinal : Control → TypedState → Prop := fun c st' =>
        (c = .normal ∨ c = .ret) ∧ (st'.stack = [.i32 0] ∨ st'.stack = [.i32 1]) ∧
        ∃ (g' : Nat → UInt32) (ext : List VDecl),
          st'.globals = liftLocals g' ∧ WasiArenaInv st'.mem g' (ext ++ env0)
      let QBlk : Control → TypedState → Prop := fun c st' => match c with
        | .normal => WasiPWP host verifyTypedKernelEnv [.i32Const 1] st' QFinal (fun ec _ => ec ≠ 0)
        | .br 0 => WasiPWP host verifyTypedKernelEnv [.i32Const 1] { st' with stack := [] } QFinal (fun ec _ => ec ≠ 0)
        | .br (d + 1) => QFinal (.br d) st'
        | .ret => QFinal .ret st'
      let QLoop : Control → TypedState → Prop := fun c st' => match c with
        | .normal => WasiPWP host verifyTypedKernelEnv [] st' QBlk (fun ec _ => ec ≠ 0)
        | .br 0 => LoopInv { st' with stack := [] }
        | .br (d + 1) => QBlk (.br d) st'
        | .ret => QBlk .ret st'
      have hAfterNl : ∀ (loc1 : Nat → Val) (p1 : UInt32) (g1 : Nat → UInt32),
          loc1 3 = .i32 p1 → loc1 4 = .i32 eVal → WasiArenaInv memL g1 (extL ++ env0) →
          WasiPWP host verifyTypedKernelEnv
            [ .localGet 3, .i32Load8U 0 0, .i32Const 32, .i32LeU,
              .ifElse .empty [ .call FuncId.ndj_skip_ws, .globalGet NdjGlobal.pos, .localGet 4, .i32GeU, .brIf 2 ] [],
              .globalGet NdjGlobal.line, .i32Const 1, .i32Add, .globalSet NdjGlobal.line,
              .call FuncId.ndj_parse_line, .i32Eqz,
              .ifElse .empty [.i32Const 0, .ret] [], .br 0 ]
            { locals := loc1, globals := liftLocals g1, mem := memL, stack := [] } QLoop (fun ec _ => ec ≠ 0) := by
        intro loc1 p1 g1 hp1 he1 hInv1
        wstep; rw [hp1]; apply wpwp_load8U; intro _ _; wstep; wstep
        have hAfterWs : ∀ (g2 : Nat → UInt32), WasiArenaInv memL g2 (extL ++ env0) →
            WasiPWP host verifyTypedKernelEnv
              [ .globalGet NdjGlobal.line, .i32Const 1, .i32Add, .globalSet NdjGlobal.line,
                .call FuncId.ndj_parse_line, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [], .br 0 ]
              { locals := loc1, globals := liftLocals g2, mem := memL, stack := [] } QLoop (fun ec _ => ec ≠ 0) := by
          intro g2 hInv2
          wstep; simp only [liftLocals]; wstep; wstep; wstep; rw [liftLocals_setAt]
          have hInv3 := wasiArenaInv_set_ndj_global (idx := NdjGlobal.line) (v := g2 NdjGlobal.line + 1) ⟨by decide, by decide⟩ hInv2
          obtain ⟨plSpec, plBody, hPlFn, hPlSig, hPlDec, hPlPwp⟩ := hStep (extL ++ env0) memL _ hInv3
          refine wpwp_call_defined (by decide) (args := []) (callerStk := []) hPlFn hPlDec
            (by rw [hPlSig]; rfl) (by rw [hPlSig]; rfl)
            (wpwp_conseq hPlPwp (fun _ stp ⟨hcp, hstkp, gp, extp, hgp, hInvp⟩ => ⟨hcp, fun retVals htk _ => ?_⟩) (fun _ _ h => h))
          rw [hPlSig] at htk
          rcases hstkp with h0 | h1
          · rw [h0] at htk; simp [takeTypedVals] at htk; subst htk
            wstep; apply wpwp_ifElse_void
            · intro _; wstep; apply wpwp_ret
              exact ⟨Or.inr rfl, Or.inl rfl, gp, extp ++ extL, hgp, by simpa [List.append_assoc] using hInvp⟩
            · intro hne; simp [boolToU32] at hne
          · rw [h1] at htk; simp [takeTypedVals] at htk; subst htk
            wstep; apply wpwp_ifElse_void
            · intro hne; simp [boolToU32] at hne
            · intro _; apply wpwp_nil; apply wpwp_br
              exact ⟨rfl, ⟨eVal, he1⟩, gp, extp ++ extL, hgp, by simpa [List.append_assoc] using hInvp⟩
        apply wpwp_ifElse_void
        · intro _
          have hSwNc : tInstrsNoCall verifyNdjSkipWsTInstrs = true := by
            simp [verifyNdjSkipWsTInstrs, verifyNdjSkipWsLoopBody, tInstrsNoCall, tInstrNoCall]
          refine wpwp_call_defined (by decide) (args := []) (callerStk := [])
            (verifyTyped_funcs verifyKernelEnv_ndj_skip_ws) decode_verify_ndj_skip_ws rfl rfl
            (wpwp_conseq (wasiPWP_of_tpwp_nocall hSwNc (verify_ndj_skip_ws_tpwp verifyTypedKernelEnv g1 memL))
              ?_ (fun _ _ h => h))
          intro cs sts ⟨hcs, hstkS, hmS, pos', hgS⟩
          refine ⟨hcs, fun retVals htk _ => ?_⟩
          have hnr305 : GeneratedVerify.spec_305.numResults = 0 := rfl
          simp only [liftSpec, List.length_replicate, hnr305, takeTypedVals, Option.some.injEq] at htk; subst htk
          have hgS' : sts.globals = liftLocals (setAt g1 NdjGlobal.pos pos') := by
            rw [hgS, ← liftLocals_setAt]; rfl
          rw [hgS', hmS]
          have hInvWs := wasiArenaInv_set_ndj_global (idx := NdjGlobal.pos) (v := pos') ⟨by decide, by decide⟩ hInv1
          wstep; simp only [liftLocals]; wstep; rw [he1]; wstep
          apply wpwp_brIf
          · intro _; wstep; apply wpwp_nil; exact ⟨Or.inl rfl, Or.inr rfl, _, extL, rfl, hInvWs⟩
          · intro _; apply wpwp_nil; exact hAfterWs _ hInvWs
        · intro _; apply wpwp_nil; exact hAfterWs g1 hInv1
      apply wpwp_ifElse_void
      · intro _
        wstep; simp only [setValAt, beq_self_eq_true, ↓reduceIte]; wstep; wstep; wstep
        wstep; simp only [setValAt, beq_self_eq_true, ↓reduceIte]; wstep; rw [liftLocals_setAt]
        have hInvNl := wasiArenaInv_set_ndj_global (idx := NdjGlobal.pos) (v := gL NdjGlobal.pos + 1) ⟨by decide, by decide⟩ hInvL
        wstep; simp only [setValAt, beq_self_eq_true, ↓reduceIte]
        wstep; simp only [setValAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, he4]; wstep
        apply wpwp_brIf
        · intro _; wstep; apply wpwp_nil; exact ⟨Or.inl rfl, Or.inr rfl, _, extL, rfl, hInvNl⟩
        · intro _; apply wpwp_nil
          refine wpwp_conseq (hAfterNl _ (gL NdjGlobal.pos + 1) _ (by simp [setValAt]) (by simp [setValAt, he4]) hInvNl) ?_ (fun _ _ h => h)
          intro c st' h; cases c with
          | normal => exact wpwp_conseq h (fun c' s' h' => by cases c' with
            | normal | ret => simpa [QBlk, QFinal] using h'
            | br d => cases d with | zero => exact h' | succ _ => simp [QBlk, QFinal] at h') (fun _ _ h' => h')
          | ret => simpa [QLoop, QBlk, QFinal] using h
          | br d => cases d with | zero => exact h | succ d' => cases d' with
            | zero => exact h
            | succ _ => simp [QLoop, QBlk, QFinal] at h
      · intro _; apply wpwp_nil
        refine wpwp_conseq (hAfterNl _ (gL NdjGlobal.pos) gL (by simp [setValAt]) (by simp [setValAt, he4]) hInvL) ?_ (fun _ _ h => h)
        intro c st' h; cases c with
        | normal => exact wpwp_conseq h (fun c' s' h' => by cases c' with
          | normal | ret => simpa [QBlk, QFinal] using h'
          | br d => cases d with | zero => exact h' | succ _ => simp [QBlk, QFinal] at h') (fun _ _ h' => h')
        | ret => simpa [QLoop, QBlk, QFinal] using h
        | br d => cases d with | zero => exact h | succ d' => cases d' with
          | zero => exact h
          | succ _ => simp [QLoop, QBlk, QFinal] at h

-- =============================================================================
-- 2. Full Instantiation of `WasiStartContracts` & Flagship Closed `_start` Theorem
-- =============================================================================

/-- Complete instantiation of ALL 10 fields of `WasiStartContracts host verifyTypedKernelEnv`
    from real `build/lean_kernel_verify.wasm` bytecode! -/
theorem verifyWasiStartContracts {host : WasiHost} (hHost : WasiHostSound host)
    (hStep : WasiParseLineStepSound host verifyTypedKernelEnv) :
    WasiStartContracts host verifyTypedKernelEnv where
  kernelInit_ok := fun m0 g0 hSz hZ hg0 => verify_kernel_init_wpwp host m0 g0 hSz hZ hg0
  streamInit_ok := fun m0 g0 env0 hInv => verify_ndj_stream_init_wpwp host m0 g0 env0 hInv
  processLine_ok := fun lp ll m0 g0 env0 hInv => verify_ndj_process_line_wpwp host hStep lp ll m0 g0 env0 hInv
  wasiFail_exits_nonzero := fun code m0 g0 => verify_wasi_fail_wpwp host code m0 g0
  checkCanaries_ok := fun m0 g0 _ _ => verify_check_canaries_wpwp host m0 g0
  declsChecked_ok := fun m0 g0 => verify_decls_checked_wpwp host m0 g0
  fmtU32_ok := fun val dst m0 g0 env0 hInv hlo hhi => verify_wasi_fmt_u32_wpwp host val dst m0 g0 env0 hInv hlo hhi
  writeAll_ok := fun fd ptr len m0 g0 env0 hInv => verify_wasi_write_all_wpwp host hHost fd ptr len m0 g0 env0 hInv
  setError_ok := fun code a b m0 g0 => verify_set_error_wpwp host code a b m0 g0
  getError_ok := fun m0 g0 => verify_get_error_wpwp host m0 g0

/-- **Flagship Closed End-to-End WASI Preview 1 `_start` (`spec_362`, 591 B) Soundness on `verifyTypedKernelEnv`**:
    Zero `WasiStartContracts` fields remain open! Starting from fresh Wasm32 linear memory
    (`Proofs.InitValid.initMem`) and module globals (`Proofs.InitValid.initGlobals`), if
    real compiled `_start` (`GeneratedVerify.spec_362`) exits cleanly with `wasi_proc_exit(0)`,
    there exists a validated environment `ext : List VDecl` with `Spec.ValidEnv ext`,
    all 19 kernel guard canaries intact (`CanariesIntact`), and `WasiArenaInv`! -/
theorem verify_wasi_start_closed_sound {host : WasiHost} (hHost : WasiHostSound host)
    (hStep : WasiParseLineStepSound host verifyTypedKernelEnv) :
    WasiPWP host verifyTypedKernelEnv verifyWasiStartTInstrs
      { locals := initTypedLocals [] wasiStartLocalTypes,
        globals := liftLocals Proofs.InitValid.initGlobals,
        mem := Proofs.InitValid.initMem, stack := [] }
      (fun _ _ => False)
      (fun code st' => code = 0 →
        ∃ (g' : Nat → UInt32) (ext : List VDecl),
          st'.globals = liftLocals g' ∧ WasiArenaInv st'.mem g' ext) :=
  verify_wasi_start_full_sound hHost (verifyWasiStartContracts hHost hStep)

end Proofs.NdjsonEntry
