import Proofs.NdjsonEntry.WasiStartPostEof

/-!
  `Proofs.NdjsonEntry.WasiStartStep` — Wave 28 Track A4:
  Full Symbolic Stepping of the Decoded 591-Byte WASI Preview 1 `_start`
  (`GeneratedVerify.spec_362`, `verifyWasiStartTInstrs`) under `wasiEvalInstrs`.

  Steps through every phase of the real compiled `_start` body:
  1. `wasi_clock_time_get(0x180)` → `$kernel_init` → `$ndj_stream_init` (`spec_341`),
  2. Outer 256 KiB chunk-read loop (`iov` setup at `0x100..0x108` → `wasi_fd_read` →
     inner `\n`-scan loop calling `$ndj_process_line` `spec_342` → `memory.copy` tail shift),
  3. Post-EOF partial-line `$ndj_process_line` (`spec_342`), end timestamp (`0x188`),
     `$check_canaries`, `"OK <decls> (<ms> ms)\n"` stdout write, and `wasi_proc_exit(0)`.

  Flagship theorem `verify_wasi_start_full_sound`: if real compiled `_start` (`spec_362`)
  exits with status `0`, there exists `ext : List VDecl` with `Spec.ValidEnv ext`,
  `CanariesIntact`, and `WasiArenaInv`!
-/

namespace Proofs.NdjsonEntry

open Wasm Wasm.Hoare Wasm.TypedDecode Kernel Spec Generated.Vertical GeneratedVerify
open Proofs.VerticalCore Proofs.VerticalF3

local macro "wstep" : tactic => `(tactic| (refine wpwp_prim rfl ?_; dsimp only))

/-- **Flagship WASI Preview 1 `_start` Real-Bytecode Execution Soundness (`spec_362`, 591 B)**:
    Steps through the exact decoded 591-byte `verifyWasiStartTInstrs` (`decode_verify_wasi_start`)
    under `wasiEvalInstrs`. If `_start` exits cleanly with `wasi_proc_exit(0)`, there exists
    a validated environment `ext : List VDecl` with `Spec.ValidEnv ext`, `CanariesIntact`,
    and `WasiArenaInv`! -/
theorem verify_wasi_start_full_sound {host : WasiHost} (hHost : WasiHostSound host)
    {tenv : TypedModuleEnv} (hc : WasiStartContracts host tenv) :
    WasiPWP host tenv verifyWasiStartTInstrs
      { locals := initTypedLocals [] wasiStartLocalTypes,
        globals := liftLocals Proofs.InitValid.initGlobals,
        mem := Proofs.InitValid.initMem, stack := [] }
      (fun _ _ => False)
      (fun code st' => code = 0 →
        ∃ (g' : Nat → UInt32) (ext : List VDecl),
          st'.globals = liftLocals g' ∧ WasiArenaInv st'.mem g' ext) := by
  let QExit : UInt32 → TypedState → Prop := fun code st' =>
    code = 0 → ∃ (g' : Nat → UInt32) (ext : List VDecl),
      st'.globals = liftLocals g' ∧ WasiArenaInv st'.mem g' ext
  have hNZ : ∀ ec st', ec ≠ 0 → QExit ec st' := fun _ _ hne h0 => absurd h0 hne
  unfold verifyWasiStartTInstrs
  simp only [List.cons_append, List.nil_append]
  -- 1. `wasi_clock_time_get(1, 0, 0x180)` + `drop`
  wstep; wstep; wstep
  apply wpwp_cons; intro fuel
  cases fuel with | zero => trivial | succ _ =>
  simp only [wasiEvalInstr, evalTypedPrim,
    show (WasiImportId.clock_time_get == WasiImportId.fd_read) = false by decide,
    show (WasiImportId.clock_time_get == WasiImportId.fd_write) = false by decide,
    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  cases hclk : host.clockTimeGet 1 0 0x00000180 Proofs.InitValid.initMem with
  | none => trivial
  | some p =>
    rcases p with ⟨errno0, m1⟩
    wstep
    -- 2. `$kernel_init` (func 10)
    obtain ⟨hm1Sz, hm1Ag⟩ := hHost.clockTimeGet_sound 1 0 0x00000180 Proofs.InitValid.initMem errno0 m1 hclk
    have hm1Zero : ∀ a : UInt32, ¬ WasiScratchRegion a.toNat → m1.read8 a = 0 := fun a ha => by
      have hne : ¬ ((0x00000180 : UInt32).toNat ≤ a.toNat ∧ a.toNat < (0x00000180 : UInt32).toNat + 8) := by
        intro h; apply ha; simp only [WasiScratchRegion, UInt32.toNat_ofNat] at h ⊢; omega
      exact hm1Ag a hne
    obtain ⟨kiSpec, kiBody, hKiFn, hKiSig, hKiDec, hKiPwp⟩ :=
      hc.kernelInit_ok m1 Proofs.InitValid.initGlobals hm1Sz hm1Zero rfl
    refine wpwp_call_defined (by decide) (args := []) (callerStk := []) hKiFn hKiDec
      (by rw [hKiSig]; rfl) (by rw [hKiSig]; rfl)
      (wpwp_conseq hKiPwp (fun _ st1 ⟨hctrl1, hstk1, g1, hg1, hInv1⟩ =>
        ⟨hctrl1, fun retVals htk _ => ?_⟩) hNZ)
    rw [hKiSig, hstk1] at htk; simp [takeTypedVals] at htk; subst htk; rw [hg1]
    -- 3. `$ndj_stream_init` (func 341)
    obtain ⟨siSpec, siBody, hSiFn, hSiSig, hSiDec, hSiPwp⟩ := hc.streamInit_ok st1.mem g1 [] hInv1
    refine wpwp_call_defined (by decide) (args := []) (callerStk := []) hSiFn hSiDec
      (by rw [hSiSig]; rfl) (by rw [hSiSig]; rfl)
      (wpwp_conseq hSiPwp (fun _ st2 ⟨hctrl2, hstk2, g2, hg2, hInv2⟩ =>
        ⟨hctrl2, fun retVals2 htk2 _ => ?_⟩) hNZ)
    rw [hSiSig, hstk2] at htk2; simp [takeTypedVals] at htk2; subst htk2; rw [hg2]
    simp only [List.nil_append]
    -- 4. `valid_len := 0`, enter outer read loop
    wstep; wstep
    -- Post-EOF continuation (proved in `WasiStartPostEof.lean`)
    have hPostEof := verify_wasi_start_post_eof_sound hHost hc
    -- 5. Outer 256 KiB chunk-read loop (`wasiStartReadLoopTInstrs`)
    let ReadInv : TypedState → Prop := fun st =>
      st.stack = [] ∧
      (∃ vlen : UInt32, st.locals 0 = .i32 vlen ∧ vlen.toNat ≤ 0x01FFFFF0) ∧
      ∃ (g : Nat → UInt32) (ext : List VDecl),
        st.globals = liftLocals g ∧ WasiArenaInv st.mem g ext
    have hRead0 : ReadInv
        { locals := setValAt (initTypedLocals [] wasiStartLocalTypes) 0 (.i32 0),
          globals := liftLocals g2, mem := st2.mem, stack := [] } :=
      ⟨rfl, ⟨0, by simp [setValAt], by decide⟩, g2, [], rfl, hInv2⟩
    apply wpwp_block_void
    refine wpwp_loop_void ReadInv hRead0 ?_
    intro stR ⟨hstkR, ⟨vlen, hv0, hvLe⟩, gR, extR, hgR, hInvR⟩
    rcases stR with ⟨locR, globR, memR, stkR⟩
    dsimp only at hstkR hv0 hvLe hgR hInvR; subst hstkR hgR
    unfold wasiStartReadLoopTInstrs
    wstep; wstep; rw [hv0]; wstep; wstep
    wstep; simp only [setValAt, beq_self_eq_true, ↓reduceIte]; wstep
    apply wpwp_ifElse_void
    · intro _
      wstep; wstep; simp only [setValAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hv0]; wstep
      exact wpwp_set_error_then_fail hc hNZ
    · intro _
      apply wpwp_nil
      wstep; wstep
      wstep; simp only [setValAt, Nat.reduceBEq, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
      wstep; simp only [setValAt, beq_self_eq_true, ↓reduceIte]; wstep
      have hAfterChunk : ∀ (locC : Nat → Val) (chunk : UInt32),
          locC 0 = .i32 vlen → locC 2 = .i32 chunk →
          vlen.toNat + chunk.toNat ≤ 0x01FFFFF0 →
          WasiPWP host tenv
            [ .i32Const 0x00000100, .i32Const 0x42000000, .localGet 0, .i32Add, .i32Store 2 0,
              .i32Const 0x00000104, .localGet 2, .i32Store 2 0,
              .i32Const 0x00000108, .i32Const 0, .i32Store 2 0,
              .i32Const 0, .i32Const 0x00000100, .i32Const 1, .i32Const 0x00000108,
              .call WasiImportId.fd_read, .localSet 3,
              .localGet 3, .i32Const 0, .i32Ne,
              .ifElse .empty
                [ .i32Const 98, .localGet 3, .localGet 0,
                  .call FuncId.set_error, .i32Const 98, .call VerifyFuncId.wasi_fail, .ret ]
                [],
              .i32Const 0x00000108, .i32Load 2 0, .localSet 4,
              .localGet 4, .i32Eqz, .brIf 1,
              .i32Const 0x42000000, .localSet 5,
              .i32Const 0x42000000, .localGet 0, .i32Add, .localSet 6,
              .localGet 6, .localGet 4, .i32Add, .localSet 7,
              .block .empty [ .loop .empty wasiStartScanLoopTInstrs ],
              .localGet 7, .localGet 5, .i32Sub, .localSet 8,
              .localGet 8, .i32Const 0, .i32GtU,
              .localGet 5, .i32Const 0x42000000, .i32Ne, .i32And,
              .ifElse .empty [ .i32Const 0x42000000, .localGet 5, .localGet 8, .memoryCopy ] [],
              .localGet 8, .localSet 0, .br 0 ]
            { locals := locC, globals := liftLocals gR, mem := memR, stack := [] }
            (fun c st' => match c with
              | .normal => WasiPWP host tenv [] st'
                  (fun c' s' => match c' with
                    | .normal => WasiPWP host tenv wasiStartPostEofTInstrs s' (fun _ _ => False) QExit
                    | .br 0 => WasiPWP host tenv wasiStartPostEofTInstrs { s' with stack := [] } (fun _ _ => False) QExit
                    | .br (_ + 1) => False
                    | .ret => False) QExit
              | .br 0 => ReadInv { st' with stack := [] }
              | .br (d + 1) => match d with
                | 0 => WasiPWP host tenv wasiStartPostEofTInstrs { st' with stack := [] } (fun _ _ => False) QExit
                | _ + 1 => False
              | .ret => False) QExit := by
        intro locC chunk hc0 hc2 hCap
        wstep; wstep; wstep; rw [hc0]; wstep
        apply wpwp_store32; intro mem1 hst1
        have hInvM1 := wasiArenaInv_store32_scratch (by decide) hst1 hInvR
        wstep; wstep; rw [hc2]
        apply wpwp_store32; intro mem2 hst2
        have hInvM2 := wasiArenaInv_store32_scratch (by decide) hst2 hInvM1
        wstep; wstep
        apply wpwp_store32; intro mem3 hst3
        have hInvM3 := wasiArenaInv_store32_scratch (by decide) hst3 hInvM2
        wstep; wstep; wstep; wstep
        apply wpwp_cons; intro frd
        cases frd with | zero => trivial | succ _ =>
        simp only [wasiEvalInstr, evalTypedPrim, beq_self_eq_true, ↓reduceIte]
        cases hrd : host.fdRead 0 0x00000100 1 0x00000108 mem3 with
        | none => trivial
        | some prd =>
          rcases prd with ⟨errnoRd, mem4⟩
          have hBufPtr3 : mem3.read32 0x00000100 = 0x42000000 + vlen := by
            rw [ByteMem.read32_store32_disjoint hst3 (by decide) (by decide) (by decide),
                ByteMem.read32_store32_disjoint hst2 (by decide) (by decide) (by decide),
                ByteMem.read32_store32_same hst1 (by decide)]
          have hBufLen3 : mem3.read32 0x00000104 = chunk := by
            rw [ByteMem.read32_store32_disjoint hst3 (by decide) (by decide) (by decide),
                ByteMem.read32_store32_same hst2 (by decide)]
          have hInvM4 := wasi_fd_read_preserves_inv hHost hBufPtr3 hBufLen3 hCap hrd hInvM3
          have hNreadLe : errnoRd = 0 → (mem4.read32 0x00000108).toNat ≤ chunk.toNat := by
            intro he0
            have h := (hHost.fdRead_sound 0 0x00000100 1 0x00000108 mem3 errnoRd mem4 hrd).2.2 he0
            have h104 : (0x00000100 + 4 : UInt32) = 0x00000104 := by decide
            rw [h104, hBufLen3] at h; exact h
          wstep; wstep; simp only [setValAt, beq_self_eq_true, ↓reduceIte]; wstep; wstep
          apply wpwp_ifElse_void
          · intro _
            wstep; wstep; simp only [setValAt, beq_self_eq_true, ↓reduceIte]
            wstep; simp only [setValAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hc0]
            exact wpwp_set_error_then_fail hc hNZ
          · intro hEq0
            have hErr0 : errnoRd = 0 := by
              have hnot : ¬ (errnoRd != 0) = true := by
                simp only [boolToU32] at hEq0; split at hEq0 <;> simp_all
              simpa using hnot
            have hNrLe := hNreadLe hErr0
            apply wpwp_nil
            wstep; apply wpwp_load32; intro nread hldNr
            have hNrEq : nread = mem4.read32 0x00000108 := by
              unfold ByteMem.load32 at hldNr; split at hldNr <;> simp_all
            subst hNrEq
            wstep; wstep; simp only [setValAt, beq_self_eq_true, ↓reduceIte]; wstep
            apply wpwp_brIf
            · intro _; exact hPostEof _ gR mem4 extR vlen (by simp [setValAt, hc0]) hInvM4
            · intro _
              wstep; wstep; wstep; wstep
              simp only [setValAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hc0]
              wstep; wstep; wstep; simp only [setValAt, beq_self_eq_true, ↓reduceIte]
              wstep; simp only [setValAt, Nat.reduceBEq, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
              wstep; wstep
              let endAddr : UInt32 := 0x42000000 + vlen + mem4.read32 0x00000108
              have hEndBound : endAddr.toNat = 0x42000000 + vlen.toNat + (mem4.read32 0x00000108).toNat := by
                have hb : (0x42000000 : UInt32).toNat = 0x42000000 := by decide
                rw [UInt32.toNat_add, UInt32.toNat_add, hb]; omega
              let ScanInv : TypedState → Prop := fun stS =>
                stS.stack = [] ∧ stS.locals 7 = .i32 endAddr ∧
                (∃ ls cur : UInt32, stS.locals 5 = .i32 ls ∧ stS.locals 6 = .i32 cur ∧
                  0x42000000 ≤ ls.toNat ∧ ls.toNat ≤ endAddr.toNat ∧ 0x42000000 ≤ cur.toNat) ∧
                ∃ (gS : Nat → UInt32) (extS : List VDecl),
                  stS.globals = liftLocals gS ∧ WasiArenaInv stS.mem gS extS
              have hAfterScan : ∀ stS, ScanInv stS →
                  WasiPWP host tenv
                    [ .localGet 7, .localGet 5, .i32Sub, .localSet 8,
                      .localGet 8, .i32Const 0, .i32GtU,
                      .localGet 5, .i32Const 0x42000000, .i32Ne, .i32And,
                      .ifElse .empty [ .i32Const 0x42000000, .localGet 5, .localGet 8, .memoryCopy ] [],
                      .localGet 8, .localSet 0, .br 0 ] stS
                    (fun c st' => match c with
                      | .normal => WasiPWP host tenv [] st'
                          (fun c' s' => match c' with
                            | .normal => WasiPWP host tenv wasiStartPostEofTInstrs s' (fun _ _ => False) QExit
                            | .br 0 => WasiPWP host tenv wasiStartPostEofTInstrs { s' with stack := [] } (fun _ _ => False) QExit
                            | .br (_ + 1) => False
                            | .ret => False) QExit
                      | .br 0 => ReadInv { st' with stack := [] }
                      | .br (d + 1) => match d with
                        | 0 => WasiPWP host tenv wasiStartPostEofTInstrs { st' with stack := [] } (fun _ _ => False) QExit
                        | _ + 1 => False
                      | .ret => False) QExit := by
                intro stS ⟨hstkS, h7S, ⟨lsS, curS, h5S, _, hlsLo, hlsHi, _⟩, gS, extS, hgS, hInvS⟩
                rcases stS with ⟨locS, globS, memS, stkS⟩
                dsimp only at hstkS h7S h5S hgS hInvS; subst hstkS hgS
                wstep; rw [h7S]; wstep; rw [h5S]; wstep; wstep
                have hTailLe : (endAddr - lsS).toNat ≤ 0x01FFFFF0 := by
                  rw [UInt32.toNat_sub_of_le endAddr lsS (UInt32.le_iff_toNat_le.mpr hlsHi)]; omega
                wstep; simp only [setValAt, beq_self_eq_true, ↓reduceIte]; wstep; wstep
                wstep; simp only [setValAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h5S]
                wstep; wstep; wstep
                apply wpwp_ifElse_void
                · intro _
                  wstep; wstep; simp only [setValAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h5S]
                  wstep; simp only [setValAt, beq_self_eq_true, ↓reduceIte]
                  apply wpwp_cons; intro fcp
                  cases fcp with | zero => trivial | succ _ =>
                  simp only [wasiEvalInstr, evalTypedPrim]
                  cases hcp : memS.copyBytes 0x42000000 lsS (endAddr - lsS) with
                  | none => trivial
                  | some memCp =>
                    have hInvCp := wasi_tail_copy_preserves_inv hTailLe hcp hInvS
                    apply wpwp_nil; wstep; simp only [setValAt, beq_self_eq_true, ↓reduceIte]
                    wstep; apply wpwp_br
                    exact ⟨rfl, ⟨endAddr - lsS, by simp [setValAt], hTailLe⟩, gS, extS, rfl, hInvCp⟩
                · intro _; apply wpwp_nil
                  wstep; simp only [setValAt, beq_self_eq_true, ↓reduceIte]
                  wstep; apply wpwp_br
                  exact ⟨rfl, ⟨endAddr - lsS, by simp [setValAt], hTailLe⟩, gS, extS, rfl, hInvS⟩
              apply wpwp_block_void
              refine wpwp_loop_void ScanInv
                ⟨rfl, by simp [setValAt, endAddr],
                 ⟨0x42000000, 0x42000000 + vlen, by simp [setValAt], by simp [setValAt],
                  by decide,
                  by rw [hEndBound]
                     have hb : (0x42000000 : UInt32).toNat = 0x42000000 := by decide
                     omega,
                  by rw [UInt32.toNat_add]
                     have hb : (0x42000000 : UInt32).toNat = 0x42000000 := by decide
                     omega⟩,
                 gR, extR, rfl, hInvM4⟩ ?_
              intro stI ⟨hstkI, h7I, ⟨lsI, curI, h5I, h6I, hlsLo, hlsHi, hcurLo⟩, gI, extI, hgI, hInvI⟩
              rcases stI with ⟨locI, globI, memI, stkI⟩
              dsimp only at hstkI h7I h5I h6I hgI hInvI; subst hstkI hgI
              unfold wasiStartScanLoopTInstrs
              wstep; rw [h6I]; wstep; rw [h7I]; wstep
              apply wpwp_brIf
              · intro _; exact hAfterScan _ ⟨rfl, h7I, ⟨lsI, curI, h5I, h6I, hlsLo, hlsHi, hcurLo⟩, gI, extI, rfl, hInvI⟩
              · intro hCurLt
                have hCurLtNat : curI.toNat < endAddr.toNat := by
                  have hnot : ¬ endAddr ≤ curI := by
                    simp only [boolToU32] at hCurLt
                    split at hCurLt
                    · simp at hCurLt
                    · rename_i h; exact of_decide_eq_false (by simpa using h)
                  rw [UInt32.le_iff_toNat_le] at hnot; omega
                wstep; rw [h6I]; apply wpwp_load8U; intro ch _; wstep; wstep
                apply wpwp_ifElse_void
                · intro _
                  wstep; rw [h5I]; wstep; rw [h6I]; wstep; rw [h5I]; wstep
                  obtain ⟨plSpec, plBody, hPlFn, hPlSig, hPlDec, hPlPwp⟩ :=
                    hc.processLine_ok lsI (curI - lsI) memI gI extI hInvI
                  refine wpwp_call_defined (by decide) (args := [.i32 (curI - lsI), .i32 lsI]) (callerStk := [])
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
                    · intro _; apply wpwp_nil
                      wstep; simp only [setValAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h6I]
                      wstep; wstep; wstep
                      wstep; simp only [setValAt, beq_self_eq_true, ↓reduceIte]; wstep
                      apply wpwp_br
                      have hCur1 : (curI + 1).toNat = curI.toNat + 1 := by
                        rw [UInt32.toNat_add]; have : (1 : UInt32).toNat = 1 := rfl; omega
                      have hCurGe : 0x42000000 ≤ (curI + 1).toNat := by omega
                      exact ⟨rfl, by simp [setValAt, h7I],
                        ⟨curI + 1, curI + 1, by simp [setValAt], by simp [setValAt],
                         hCurGe, by omega, hCurGe⟩,
                        gpl, extpl ++ extI, rfl, hInvpl⟩
                · intro _; apply wpwp_nil
                  wstep; rw [h6I]; wstep; wstep; wstep; apply wpwp_br
                  have hCur1 : (curI + 1).toNat = curI.toNat + 1 := by
                    rw [UInt32.toNat_add]; have : (1 : UInt32).toNat = 1 := rfl; omega
                  exact ⟨rfl, by simp [setValAt, h7I],
                    ⟨lsI, curI + 1, by simp [setValAt, h5I], by simp [setValAt], hlsLo, hlsHi, by omega⟩,
                    gI, extI, rfl, hInvI⟩
      apply wpwp_ifElse_void
      · intro _
        wstep; simp only [setValAt, Nat.reduceBEq, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
        wstep; apply wpwp_nil
        refine wpwp_conseq (hAfterChunk _ ((0x01FFFFF0 : UInt32) - vlen)
          (by simp only [setValAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hv0])
          (by simp only [setValAt, beq_self_eq_true, ↓reduceIte]) ?_)
          (fun c st h => by cases c with | normal | ret => exact h | br d => cases d with | zero => exact h | succ d' => cases d' <;> exact h)
          (fun _ _ h => h)
        have hle : vlen ≤ (0x01FFFFF0 : UInt32) := UInt32.le_iff_toNat_le.mpr (by
          have hc : (0x01FFFFF0 : UInt32).toNat = 0x01FFFFF0 := by decide
          omega)
        have hAv : ((0x01FFFFF0 : UInt32) - vlen).toNat = 0x01FFFFF0 - vlen.toNat := by
          rw [UInt32.toNat_sub_of_le (0x01FFFFF0 : UInt32) vlen hle]
          have hc : (0x01FFFFF0 : UInt32).toNat = 0x01FFFFF0 := by decide
          omega
        omega
      · intro hGe
        apply wpwp_nil
        refine wpwp_conseq (hAfterChunk _ 262144
          (by simp only [setValAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hv0])
          (by simp only [setValAt, beq_self_eq_true, ↓reduceIte]) ?_)
          (fun c st h => by cases c with | normal | ret => exact h | br d => cases d with | zero => exact h | succ d' => cases d' <;> exact h)
          (fun _ _ h => h)
        have hNotLt : ¬ (0x01FFFFF0 : UInt32) - vlen < 262144 := by
          simp only [boolToU32] at hGe
          split at hGe
          · simp at hGe
          · rename_i h; exact of_decide_eq_false (by simpa using h)
        have hle : vlen ≤ (0x01FFFFF0 : UInt32) := UInt32.le_iff_toNat_le.mpr (by
          have hc : (0x01FFFFF0 : UInt32).toNat = 0x01FFFFF0 := by decide
          omega)
        rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_sub_of_le (0x01FFFFF0 : UInt32) vlen hle] at hNotLt
        have h1 : (0x01FFFFF0 : UInt32).toNat = 0x01FFFFF0 := by decide
        have h2 : (262144 : UInt32).toNat = 262144 := by decide
        omega

end Proofs.NdjsonEntry
