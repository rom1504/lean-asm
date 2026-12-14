import Proofs.NdjsonEntry.WasiStartPwp

/-!
  `Proofs.NdjsonEntry.WasiStartPostEof` — Wave 28 Track A4:
  Post-EOF continuation stepping for the decoded 591-byte WASI Preview 1 `_start`
  (`GeneratedVerify.spec_362`, `wasiStartPostEofTInstrs`):
  1. Optional final partial-line `$ndj_process_line` (`spec_342`),
  2. End timestamp (`wasi_clock_time_get(0x188)`), elapsed-ms computation,
  3. `$check_canaries`, `"OK <decls> (<ms> ms)\n"` formatting + `wasi_write_all`,
  4. `wasi_proc_exit(0)` establishing `WasiArenaInv` (`Spec.ValidEnv ext` + `CanariesIntact`).
-/

namespace Proofs.NdjsonEntry

open Wasm Wasm.Hoare Wasm.TypedDecode Kernel Spec Generated.Vertical GeneratedVerify
open Proofs.VerticalCore Proofs.VerticalF3

local macro "wstep" : tactic => `(tactic| (refine wpwp_prim rfl ?_; dsimp only))

/-- Post-EOF continuation soundness for `wasiStartPostEofTInstrs` (`spec_362`). -/
theorem verify_wasi_start_post_eof_sound {host : WasiHost} (hHost : WasiHostSound host)
    {tenv : TypedModuleEnv} (hc : WasiStartContracts host tenv)
    (loc : Nat → Val) (gE : Nat → UInt32) (mE : ByteMem) (extE : List VDecl)
    (vlen : UInt32) (hv0 : loc 0 = .i32 vlen) (hInvE : WasiArenaInv mE gE extE) :
    WasiPWP host tenv wasiStartPostEofTInstrs
      { locals := loc, globals := liftLocals gE, mem := mE, stack := [] }
      (fun _ _ => False)
      (fun code st' => code = 0 →
        ∃ (g' : Nat → UInt32) (ext : List VDecl),
          st'.globals = liftLocals g' ∧ WasiArenaInv st'.mem g' ext) := by
  let QExit : UInt32 → TypedState → Prop := fun code st' =>
    code = 0 → ∃ (g' : Nat → UInt32) (ext : List VDecl),
      st'.globals = liftLocals g' ∧ WasiArenaInv st'.mem g' ext
  have hNZ : ∀ ec st', ec ≠ 0 → QExit ec st' := fun _ _ hne h0 => absurd h0 hne
  unfold wasiStartPostEofTInstrs
  wstep; rw [hv0]; wstep; wstep
  have hReport : ∀ (locR : Nat → Val) (gR : Nat → UInt32) (mR : ByteMem) (extR : List VDecl),
      WasiArenaInv mR gR extR →
      WasiPWP host tenv
        [ .i32Const 1, .i64Const 0, .i32Const 0x00000188, .call WasiImportId.clock_time_get, .drop,
          .i32Const 0x00000180, .i64Load 3 0, .localSet 11,
          .i32Const 0x00000188, .i64Load 3 0, .localSet 12,
          .localGet 12, .localGet 11, .i64GeU,
          .ifElse .empty
            [ .localGet 12, .localGet 11, .i64Sub, .i64Const 1000000, .i64DivU, .i32WrapI64, .localSet 13 ]
            [ .i32Const 0, .localSet 13 ],
          .call FuncId.check_canaries, .localSet 10,
          .localGet 10, .i32Const 1, .i32Eq,
          .ifElse .empty
            [ .i32Const 0x00000120, .i32Const 79, .i32Store8 0 0,
              .i32Const 0x00000121, .i32Const 75, .i32Store8 0 0,
              .i32Const 0x00000122, .i32Const 32, .i32Store8 0 0,
              .i32Const 0x00000123, .localSet 14,
              .localGet 14, .call FuncId.get_ndjson_decls_checked, .localGet 14,
              .call VerifyFuncId.wasi_fmt_u32, .i32Add, .localSet 14,
              .localGet 14, .i32Const 32, .i32Store8 0 0,
              .localGet 14, .i32Const 1, .i32Add, .i32Const 40, .i32Store8 0 0,
              .localGet 14, .i32Const 2, .i32Add, .localSet 14,
              .localGet 14, .localGet 13, .localGet 14,
              .call VerifyFuncId.wasi_fmt_u32, .i32Add, .localSet 14,
              .localGet 14, .i32Const 32, .i32Store8 0 0,
              .localGet 14, .i32Const 1, .i32Add, .i32Const 109, .i32Store8 0 0,
              .localGet 14, .i32Const 2, .i32Add, .i32Const 115, .i32Store8 0 0,
              .localGet 14, .i32Const 3, .i32Add, .i32Const 41, .i32Store8 0 0,
              .localGet 14, .i32Const 4, .i32Add, .i32Const 10, .i32Store8 0 0,
              .localGet 14, .i32Const 5, .i32Add, .localSet 14,
              .i32Const 1, .i32Const 0x00000120, .localGet 14, .i32Const 0x00000120, .i32Sub,
              .call VerifyFuncId.wasi_write_all,
              .i32Const 0, .call WasiImportId.proc_exit ]
            [ .i32Const 99, .call VerifyFuncId.wasi_fail ] ]
        { locals := locR, globals := liftLocals gR, mem := mR, stack := [] }
        (fun _ _ => False) QExit := by
    intro locR gR mR extR hInvR
    wstep; wstep; wstep
    apply wpwp_cons; intro fclk
    cases fclk with | zero => trivial | succ _ =>
    simp only [wasiEvalInstr, evalTypedPrim,
      show (WasiImportId.clock_time_get == WasiImportId.fd_read) = false by decide,
      show (WasiImportId.clock_time_get == WasiImportId.fd_write) = false by decide,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    cases hclk2 : host.clockTimeGet 1 0 0x00000188 mR with
    | none => trivial
    | some p2 =>
      rcases p2 with ⟨_, mR1⟩
      have hInvR1 := wasi_clock_preserves_inv hHost (Or.inr rfl) hclk2 hInvR
      wstep
      wstep; apply wpwp_load64; intro t0 _; wstep
      wstep; apply wpwp_load64; intro t1 _; wstep
      wstep; simp only [setValAt, beq_self_eq_true, ↓reduceIte]
      wstep; simp only [setValAt, Nat.reduceBEq, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
      wstep
      have hAfterElapsed : ∀ (locE : Nat → Val) (ms : UInt32), locE 13 = .i32 ms →
          WasiPWP host tenv
            [ .call FuncId.check_canaries, .localSet 10,
              .localGet 10, .i32Const 1, .i32Eq,
              .ifElse .empty
                [ .i32Const 0x00000120, .i32Const 79, .i32Store8 0 0,
                  .i32Const 0x00000121, .i32Const 75, .i32Store8 0 0,
                  .i32Const 0x00000122, .i32Const 32, .i32Store8 0 0,
                  .i32Const 0x00000123, .localSet 14,
                  .localGet 14, .call FuncId.get_ndjson_decls_checked, .localGet 14,
                  .call VerifyFuncId.wasi_fmt_u32, .i32Add, .localSet 14,
                  .localGet 14, .i32Const 32, .i32Store8 0 0,
                  .localGet 14, .i32Const 1, .i32Add, .i32Const 40, .i32Store8 0 0,
                  .localGet 14, .i32Const 2, .i32Add, .localSet 14,
                  .localGet 14, .localGet 13, .localGet 14,
                  .call VerifyFuncId.wasi_fmt_u32, .i32Add, .localSet 14,
                  .localGet 14, .i32Const 32, .i32Store8 0 0,
                  .localGet 14, .i32Const 1, .i32Add, .i32Const 109, .i32Store8 0 0,
                  .localGet 14, .i32Const 2, .i32Add, .i32Const 115, .i32Store8 0 0,
                  .localGet 14, .i32Const 3, .i32Add, .i32Const 41, .i32Store8 0 0,
                  .localGet 14, .i32Const 4, .i32Add, .i32Const 10, .i32Store8 0 0,
                  .localGet 14, .i32Const 5, .i32Add, .localSet 14,
                  .i32Const 1, .i32Const 0x00000120, .localGet 14, .i32Const 0x00000120, .i32Sub,
                  .call VerifyFuncId.wasi_write_all,
                  .i32Const 0, .call WasiImportId.proc_exit ]
                [ .i32Const 99, .call VerifyFuncId.wasi_fail ] ]
            { locals := locE, globals := liftLocals gR, mem := mR1, stack := [] }
            (fun _ _ => False) QExit := by
        intro locE ms hms
        obtain ⟨ccSpec, ccBody, hCcFn, hCcSig, hCcDec, hCcPwp⟩ := hc.checkCanaries_ok mR1 gR extR hInvR1
        refine wpwp_call_defined (by decide) (args := []) (callerStk := []) hCcFn hCcDec
          (by rw [hCcSig]; rfl) (by rw [hCcSig]; rfl)
          (wpwp_conseq hCcPwp (fun _ _ ⟨hctrlc, ⟨cv, hstkc⟩, hgc, hmc⟩ =>
            ⟨hctrlc, fun retVals htk _ => ?_⟩) hNZ)
        rw [hCcSig, hstkc] at htk; simp [takeTypedVals] at htk; subst htk; rw [hgc, hmc]
        wstep; wstep; simp only [setValAt, beq_self_eq_true, ↓reduceIte]
        wstep; wstep
        apply wpwp_ifElse_void
        · intro _
          wstep; wstep; apply wpwp_store8; intro mS1 hS1
          have hInvS1 := wasiArenaInv_store8_scratch (by decide) hS1 hInvR1
          wstep; wstep; apply wpwp_store8; intro mS2 hS2
          have hInvS2 := wasiArenaInv_store8_scratch (by decide) hS2 hInvS1
          wstep; wstep; apply wpwp_store8; intro mS3 hS3
          have hInvS3 := wasiArenaInv_store8_scratch (by decide) hS3 hInvS2
          wstep; wstep; wstep; simp only [setValAt, beq_self_eq_true, ↓reduceIte]
          obtain ⟨dcSpec, dcBody, hDcFn, hDcSig, hDcDec, hDcPwp⟩ := hc.declsChecked_ok mS3 gR
          refine wpwp_call_defined (by decide) (args := []) (callerStk := [.i32 0x123]) hDcFn hDcDec
            (by rw [hDcSig]; rfl) (by rw [hDcSig]; rfl)
            (wpwp_conseq hDcPwp (fun _ _ ⟨hctrld, ⟨dv, hstkd⟩, hgd, hmd⟩ =>
              ⟨hctrld, fun retVals htk _ => ?_⟩) hNZ)
          rw [hDcSig, hstkd] at htk; simp [takeTypedVals] at htk; subst htk; rw [hgd, hmd]
          wstep; simp only [setValAt, beq_self_eq_true, ↓reduceIte]
          obtain ⟨f1Spec, f1Body, hF1Fn, hF1Sig, hF1Dec, hF1Pwp⟩ :=
            hc.fmtU32_ok dv 0x123 mS3 gR extR hInvS3 (by decide) (by decide)
          refine wpwp_call_defined (by decide) (args := [.i32 0x123, .i32 dv]) (callerStk := [.i32 0x123])
            hF1Fn hF1Dec (by rw [hF1Sig]; rfl) (by rw [hF1Sig]; rfl)
            (wpwp_conseq hF1Pwp (fun _ stf1 ⟨hctrlf1, ⟨len1, hstkf1, hlen1⟩, hgf1, hInvF1⟩ =>
              ⟨hctrlf1, fun retVals htk _ => ?_⟩) hNZ)
          rw [hF1Sig, hstkf1] at htk; simp [takeTypedVals] at htk; subst htk; rw [hgf1]
          wstep; wstep
          have hp1 : ((0x123 : UInt32) + len1).toNat = 0x123 + len1.toNat := by
            rw [UInt32.toNat_add]
            have h123 : (0x123 : UInt32).toNat = 0x123 := by decide
            omega
          wstep; simp only [setValAt, beq_self_eq_true, ↓reduceIte]; wstep
          apply wpwp_store8; intro mS4 hS4
          have hInvS4 := wasiArenaInv_store8_scratch (by omega) hS4 hInvF1
          wstep; simp only [setValAt, beq_self_eq_true, ↓reduceIte]; wstep; wstep; wstep
          apply wpwp_store8; intro mS5 hS5
          have hInvS5 := wasiArenaInv_store8_scratch (by
            rw [UInt32.toNat_add, hp1]; have : (1 : UInt32).toNat = 1 := rfl; omega) hS5 hInvS4
          wstep; simp only [setValAt, beq_self_eq_true, ↓reduceIte]; wstep; wstep; wstep
          have hp2 : ((0x123 : UInt32) + len1 + 2).toNat = 0x123 + len1.toNat + 2 := by
            rw [UInt32.toNat_add, hp1]; have : (2 : UInt32).toNat = 2 := rfl; omega
          wstep; simp only [setValAt, beq_self_eq_true, ↓reduceIte]
          wstep; simp only [setValAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hms]
          wstep; simp only [setValAt, beq_self_eq_true, ↓reduceIte]
          obtain ⟨f2Spec, f2Body, hF2Fn, hF2Sig, hF2Dec, hF2Pwp⟩ :=
            hc.fmtU32_ok ms ((0x123 : UInt32) + len1 + 2) mS5 gR extR hInvS5 (by omega) (by omega)
          refine wpwp_call_defined (by decide)
            (args := [.i32 ((0x123 : UInt32) + len1 + 2), .i32 ms])
            (callerStk := [.i32 ((0x123 : UInt32) + len1 + 2)])
            hF2Fn hF2Dec (by rw [hF2Sig]; rfl) (by rw [hF2Sig]; rfl)
            (wpwp_conseq hF2Pwp (fun _ stf2 ⟨hctrlf2, ⟨len2, hstkf2, hlen2⟩, hgf2, hInvF2⟩ =>
              ⟨hctrlf2, fun retVals htk _ => ?_⟩) hNZ)
          rw [hF2Sig, hstkf2] at htk; simp [takeTypedVals] at htk; subst htk; rw [hgf2]
          wstep; wstep
          have hp3 : ((0x123 : UInt32) + len1 + 2 + len2).toNat = 0x123 + len1.toNat + 2 + len2.toNat := by
            rw [UInt32.toNat_add, hp2]; omega
          wstep; simp only [setValAt, beq_self_eq_true, ↓reduceIte]; wstep
          apply wpwp_store8; intro mS6 hS6
          have hInvS6 := wasiArenaInv_store8_scratch (by omega) hS6 hInvF2
          wstep; simp only [setValAt, beq_self_eq_true, ↓reduceIte]; wstep; wstep; wstep
          apply wpwp_store8; intro mS7 hS7
          have hInvS7 := wasiArenaInv_store8_scratch (by
            rw [UInt32.toNat_add, hp3]; have : (1 : UInt32).toNat = 1 := rfl; omega) hS7 hInvS6
          wstep; simp only [setValAt, beq_self_eq_true, ↓reduceIte]; wstep; wstep; wstep
          apply wpwp_store8; intro mS8 hS8
          have hInvS8 := wasiArenaInv_store8_scratch (by
            rw [UInt32.toNat_add, hp3]; have : (2 : UInt32).toNat = 2 := rfl; omega) hS8 hInvS7
          wstep; simp only [setValAt, beq_self_eq_true, ↓reduceIte]; wstep; wstep; wstep
          apply wpwp_store8; intro mS9 hS9
          have hInvS9 := wasiArenaInv_store8_scratch (by
            rw [UInt32.toNat_add, hp3]; have : (3 : UInt32).toNat = 3 := rfl; omega) hS9 hInvS8
          wstep; simp only [setValAt, beq_self_eq_true, ↓reduceIte]; wstep; wstep; wstep
          apply wpwp_store8; intro mS10 hS10
          have hInvS10 := wasiArenaInv_store8_scratch (by
            rw [UInt32.toNat_add, hp3]; have : (4 : UInt32).toNat = 4 := rfl; omega) hS10 hInvS9
          wstep; simp only [setValAt, beq_self_eq_true, ↓reduceIte]; wstep; wstep; wstep
          wstep; wstep
          wstep; simp only [setValAt, beq_self_eq_true, ↓reduceIte]; wstep; wstep
          obtain ⟨waSpec, waBody, hWaFn, hWaSig, hWaDec, hWaPwp⟩ :=
            hc.writeAll_ok 1 0x120 _ mS10 gR extR hInvS10
          refine wpwp_call_defined (by decide)
            (args := [.i32 _, .i32 0x120, .i32 1]) (callerStk := [])
            hWaFn hWaDec (by rw [hWaSig]; rfl) (by rw [hWaSig]; rfl)
            (wpwp_conseq hWaPwp (fun _ stwa ⟨hctrlw, hstkw, hgw, hInvW⟩ =>
              ⟨hctrlw, fun retVals htk _ => ?_⟩) hNZ)
          rw [hWaSig, hstkw] at htk; simp [takeTypedVals] at htk; subst htk; rw [hgw]
          wstep
          apply wpwp_cons; intro fex
          cases fex with | zero => trivial | succ _ =>
          simp only [wasiEvalInstr, evalTypedPrim,
            show (WasiImportId.proc_exit == WasiImportId.fd_read) = false by decide,
            show (WasiImportId.proc_exit == WasiImportId.fd_write) = false by decide,
            show (WasiImportId.proc_exit == WasiImportId.clock_time_get) = false by decide,
            beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
          intro _; exact ⟨gR, extR, rfl, hInvW⟩
        · intro _; wstep; exact wpwp_call_wasi_fail hc hNZ
      apply wpwp_ifElse_void
      · intro _; wstep; simp only [setValAt, beq_self_eq_true, ↓reduceIte]
        wstep; simp only [setValAt, Nat.reduceBEq, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
        wstep; wstep; wstep; wstep; wstep; apply wpwp_nil
        exact hAfterElapsed _ ((t1 - t0) / 1000000).toUInt32 (by simp only [setValAt, beq_self_eq_true, ↓reduceIte])
      · intro _; wstep; wstep; apply wpwp_nil
        exact hAfterElapsed _ 0 (by simp only [setValAt, beq_self_eq_true, ↓reduceIte])
  apply wpwp_ifElse_void
  · intro _
    wstep; wstep; rw [hv0]
    obtain ⟨plSpec, plBody, hPlFn, hPlSig, hPlDec, hPlPwp⟩ :=
      hc.processLine_ok 0x42000000 vlen mE gE extE hInvE
    refine wpwp_call_defined (by decide) (args := [.i32 vlen, .i32 0x42000000]) (callerStk := [])
      hPlFn hPlDec (by rw [hPlSig]; rfl) (by rw [hPlSig]; rfl)
      (wpwp_conseq hPlPwp (fun _ stpl ⟨hctrlpl, hstkpl, gpl, extpl, hgpl, hInvpl⟩ =>
        ⟨hctrlpl, fun retVals htk _ => ?_⟩) hNZ)
    rcases hstkpl with h0 | h1
    · rw [hPlSig, h0] at htk; simp [takeTypedVals] at htk; subst htk; rw [hgpl]
      wstep; wstep; simp only [setValAt, beq_self_eq_true, ↓reduceIte]; wstep
      apply wpwp_ifElse_void
      · intro _; exact wpwp_canaries_or_error_fail hc hInvpl hNZ
      · intro hne; simp [boolToU32] at hne
    · rw [hPlSig, h1] at htk; simp [takeTypedVals] at htk; subst htk; rw [hgpl]
      wstep; wstep; simp only [setValAt, beq_self_eq_true, ↓reduceIte]; wstep
      apply wpwp_ifElse_void
      · intro hne; simp [boolToU32] at hne
      · intro _; apply wpwp_nil; apply wpwp_nil
        exact hReport _ gpl stpl.mem (extpl ++ extE) hInvpl
  · intro _; apply wpwp_nil; exact hReport loc gE mE extE hInvE

end Proofs.NdjsonEntry
