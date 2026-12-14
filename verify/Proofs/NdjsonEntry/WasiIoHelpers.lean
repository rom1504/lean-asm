import Proofs.NdjsonEntry.WasiNoCallLift

/-!
  `Proofs.NdjsonEntry.WasiIoHelpers` — Wave 28 Track B3:
  Zero-hypothesis real-bytecode `WasiPWP` contracts on `verifyTypedKernelEnv` for
  the 3 WASI Preview 1 formatting/write/fail helpers in `wat/06_wasi.wat`:
  - `$wasi_fmt_u32` (`GeneratedVerify.spec_359`)
  - `$wasi_write_all` (`GeneratedVerify.spec_360`)
  - `$wasi_fail` (`GeneratedVerify.spec_361`)
-/

namespace Proofs.NdjsonEntry

open Wasm Wasm.Hoare Wasm.TypedDecode Kernel Spec Generated.Vertical GeneratedVerify
open Proofs.VerticalCore Proofs.VerticalF3

local macro "wstep" : tactic => `(tactic| (refine wpwp_prim rfl ?_; dsimp only))

-- =============================================================================
-- 1. `$wasi_fmt_u32` (`GeneratedVerify.spec_359`)
-- =============================================================================

/-- Decoded `TInstr` body of `$wasi_fmt_u32` (`GeneratedVerify.spec_359`). -/
def wasiFmtU32TInstrs : List TInstr :=
  [ .localGet 0, .i32Eqz,
    .ifElse .empty [ .localGet 1, .i32Const 48, .i32Store8 0 0, .i32Const 1, .ret ] [],
    .i32Const 0, .localSet 2,
    .block .empty
      [ .loop .empty
          [ .localGet 0, .i32Eqz, .brIf 1,
            .localGet 0, .i32Const 10, .i32RemU, .localSet 4,
            .localGet 0, .i32Const 10, .i32DivU, .localSet 0,
            .i32Const 0x00000110, .localGet 2, .i32Add, .localGet 4, .i32Const 48, .i32Add, .i32Store8 0 0,
            .localGet 2, .i32Const 1, .i32Add, .localSet 2,
            .br 0 ] ],
    .i32Const 0, .localSet 3,
    .block .empty
      [ .loop .empty
          [ .localGet 3, .localGet 2, .i32GeU, .brIf 1,
            .localGet 1, .localGet 3, .i32Add,
            .i32Const 0x00000110, .localGet 2, .i32Const 1, .i32Sub, .localGet 3, .i32Sub, .i32Add,
            .i32Load8U 0 0, .i32Store8 0 0,
            .localGet 3, .i32Const 1, .i32Add, .localSet 3,
            .br 0 ] ],
    .localGet 2 ]

theorem decode_wasi_fmt_u32 :
    TypedDecode.decodeTypedBody GeneratedVerify.spec_359.rawBytes =
      some ⟨[.i32, .i32, .i32], wasiFmtU32TInstrs⟩ := by
  rw [← decodeTypedBodyFast_eq]; rfl

/-- Generic `WasiPWP` for `$wasi_fmt_u32` parameterized by any `WasiScratchRegion`-invariant `P`. -/
theorem wasi_fmt_u32_wpwp_gen (host : WasiHost) (P : ByteMem → Prop)
    (hP : ∀ m m' addr v, 0x00000100 ≤ addr.toNat → addr.toNat < 0x00000190 →
      m.store8 addr v = some m' → P m → P m')
    (val dst : UInt32) (m0 : ByteMem) (g0 : Nat → UInt32) (hP0 : P m0)
    (hdstLo : 0x00000120 ≤ dst.toNat) (hdstHi : dst.toNat + 16 ≤ 0x00000180) :
    WasiPWP host verifyTypedKernelEnv wasiFmtU32TInstrs
      { locals := initTypedLocals [.i32 val, .i32 dst] [.i32, .i32, .i32],
        globals := liftLocals g0, mem := m0, stack := [] }
      (fun c st' => (c = .normal ∨ c = .ret) ∧
        (∃ len : UInt32, st'.stack = [.i32 len] ∧ len.toNat ≤ 10) ∧
        st'.globals = liftLocals g0 ∧ P st'.mem)
      (fun ec _ => ec ≠ 0) := by
  unfold wasiFmtU32TInstrs
  have hloc0 : initTypedLocals [.i32 val, .i32 dst] [.i32, .i32, .i32] 0 = .i32 val := rfl
  have hloc1 : initTypedLocals [.i32 val, .i32 dst] [.i32, .i32, .i32] 1 = .i32 dst := rfl
  wstep; rw [hloc0]; wstep
  apply wpwp_ifElse_void
  · intro _
    wstep; rw [hloc1]; wstep
    apply wpwp_store8; intro m1 hst1
    wstep; apply wpwp_ret
    exact ⟨Or.inr rfl, ⟨1, rfl, by decide⟩, rfl, hP m0 m1 dst 48 (by omega) (by omega) hst1 hP0⟩
  · intro _; apply wpwp_nil
    wstep; wstep
    let DigInv : TypedState → Prop := fun st =>
      st.stack = [] ∧ st.globals = liftLocals g0 ∧ st.locals 1 = .i32 dst ∧ P st.mem ∧
      ∃ v len : UInt32, st.locals 0 = .i32 v ∧ st.locals 2 = .i32 len ∧
        len.toNat ≤ 10 ∧ v.toNat < 10 ^ (10 - len.toNat)
    have hDig0 : DigInv { locals := setValAt (initTypedLocals [.i32 val, .i32 dst] [.i32, .i32, .i32]) 2 (.i32 0),
                          globals := liftLocals g0, mem := m0, stack := [] } := by
      refine ⟨rfl, rfl, by simp [setValAt, hloc1], hP0, val, 0, by simp [setValAt, hloc0], by simp [setValAt],
        by decide, ?_⟩
      have hv : val.toNat < 2 ^ 32 := val.toBitVec.isLt
      have h10 : 10 ^ (10 - (0 : UInt32).toNat) = 10000000000 := by decide
      omega
    have hAfterDig : ∀ (stD : TypedState), stD.stack = [] → stD.globals = liftLocals g0 →
        stD.locals 1 = .i32 dst → P stD.mem →
        ∀ len : UInt32, stD.locals 2 = .i32 len → len.toNat ≤ 10 →
        WasiPWP host verifyTypedKernelEnv
          [ .i32Const 0, .localSet 3,
            .block .empty
              [ .loop .empty
                  [ .localGet 3, .localGet 2, .i32GeU, .brIf 1,
                    .localGet 1, .localGet 3, .i32Add,
                    .i32Const 0x00000110, .localGet 2, .i32Const 1, .i32Sub, .localGet 3, .i32Sub, .i32Add,
                    .i32Load8U 0 0, .i32Store8 0 0,
                    .localGet 3, .i32Const 1, .i32Add, .localSet 3,
                    .br 0 ] ],
            .localGet 2 ] stD
          (fun c st' => (c = .normal ∨ c = .ret) ∧
            (∃ l : UInt32, st'.stack = [.i32 l] ∧ l.toNat ≤ 10) ∧
            st'.globals = liftLocals g0 ∧ P st'.mem)
          (fun ec _ => ec ≠ 0) := by
      intro stD hstkD hgD hd1 hPD len hl2 hlenLe
      rcases stD with ⟨locD, globD, memD, stkD⟩; dsimp only at *; subst hstkD hgD
      wstep; wstep
      let RevInv : TypedState → Prop := fun st =>
        st.stack = [] ∧ st.globals = liftLocals g0 ∧ st.locals 1 = .i32 dst ∧
        st.locals 2 = .i32 len ∧ P st.mem ∧ ∃ i : UInt32, st.locals 3 = .i32 i
      have hRev0 : RevInv { locals := setValAt locD 3 (.i32 0), globals := liftLocals g0, mem := memD, stack := [] } :=
        ⟨rfl, rfl, by simp [setValAt, hd1], by simp [setValAt, hl2], hPD, 0, by simp [setValAt]⟩
      apply wpwp_block_void
      refine wpwp_loop_void RevInv hRev0 ?_
      intro stR ⟨hstkR, hgR, hr1, hr2, hPR, i, hr3⟩
      rcases stR with ⟨locR, globR, memR, stkR⟩; dsimp only at *; subst hstkR hgR
      wstep; rw [hr3]; wstep; rw [hr2]; wstep
      apply wpwp_brIf
      · intro _; wstep; rw [hr2]; apply wpwp_nil; exact ⟨Or.inl rfl, ⟨len, rfl, hlenLe⟩, rfl, hPR⟩
      · intro hlt
        have hiLt : i.toNat < len.toNat := by
          have hge : ¬ (len ≤ i) := by intro h; simp [boolToU32, h] at hlt
          exact Nat.lt_of_not_ge (fun h => hge (UInt32.le_iff_toNat_le.mpr h))
        wstep; rw [hr1]; wstep; rw [hr3]; wstep
        wstep; wstep; rw [hr2]; wstep; wstep; wstep; rw [hr3]; wstep; wstep
        apply wpwp_load8U; intro b _
        apply wpwp_store8; intro memR' hstR'
        have haddr : (dst + i).toNat = dst.toNat + i.toNat := by rw [UInt32.toNat_add]; omega
        have hPR' := hP memR memR' (dst + i) b (by omega) (by omega) hstR' hPR
        wstep; rw [hr3]; wstep; wstep; wstep; apply wpwp_br
        exact ⟨rfl, rfl, by simp [setValAt, hr1], by simp [setValAt, hr2], hPR', i + 1, by simp [setValAt]⟩
    apply wpwp_block_void
    refine wpwp_loop_void DigInv hDig0 ?_
    intro stD ⟨hstkD, hgD, hd1, hPD, v, len, hv0, hl2, hlenLe, hvLt⟩
    rcases stD with ⟨locD, globD, memD, stkD⟩; dsimp only at *; subst hstkD hgD
    wstep; rw [hv0]; wstep
    apply wpwp_brIf
    · intro _; exact hAfterDig _ rfl rfl hd1 hPD len hl2 hlenLe
    · intro hnz
      have hvPos : 0 < v.toNat := by
        have hne : v ≠ 0 := fun h => by subst h; simp [boolToU32] at hnz
        exact Nat.pos_of_ne_zero (fun h0 => hne (UInt32.toNat_inj.mp h0))
      have hlenLt10 : len.toNat < 10 := Nat.lt_of_not_ge (fun hge => by
        have heq : 10 - len.toNat = 0 := by omega
        rw [heq] at hvLt; omega)
      wstep; rw [hv0]; wstep; wstep; wstep
      wstep; simp only [setValAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hv0]; wstep; wstep; wstep
      wstep; wstep; simp only [setValAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl2]; wstep
      wstep; simp only [setValAt, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
      wstep; wstep
      apply wpwp_store8; intro memD' hstD'
      have haddr : ((0x00000110 : UInt32) + len).toNat = 0x00000110 + len.toNat := by
        rw [UInt32.toNat_add]; have h272 : (0x00000110 : UInt32).toNat = 0x00000110 := by decide
        rw [h272]; omega
      have hPD' := hP memD memD' (0x00000110 + len) _ (by omega) (by omega) hstD' hPD
      wstep; simp only [setValAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl2]; wstep; wstep; wstep
      apply wpwp_br
      refine ⟨rfl, rfl, by simp [setValAt, hd1], hPD', v / 10, len + 1,
        by simp [setValAt], by simp [setValAt], ?_, ?_⟩
      · rw [UInt32.toNat_add]; have : (1 : UInt32).toNat = 1 := rfl; omega
      · have hlen1 : (len + 1).toNat = len.toNat + 1 := by
          rw [UInt32.toNat_add]; have : (1 : UInt32).toNat = 1 := rfl; omega
        have hdiv : (v / 10).toNat = v.toNat / 10 := by rw [UInt32.toNat_div]; rfl
        rw [hlen1, hdiv]
        have hpow : 10 ^ (10 - len.toNat) = 10 * 10 ^ (10 - (len.toNat + 1)) := by
          have : 10 - len.toNat = (10 - (len.toNat + 1)) + 1 := by omega
          rw [this, Nat.pow_succ, Nat.mul_comm]
        rw [hpow] at hvLt; omega

/-- 6. `$wasi_fmt_u32` (`spec_359`) contract on `verifyTypedKernelEnv`. -/
theorem verify_wasi_fmt_u32_wpwp (host : WasiHost) (val dst : UInt32) (m0 : ByteMem) (g0 : Nat → UInt32)
    (env0 : VEnv) (hInv : WasiArenaInv m0 g0 env0)
    (hdstLo : 0x00000120 ≤ dst.toNat) (hdstHi : dst.toNat + 16 ≤ 0x00000180) :
    ∃ spec body, verifyTypedKernelEnv.funcs VerifyFuncId.wasi_fmt_u32 = some spec ∧
      spec.sig = { paramTypes := [.i32, .i32], resultTypes := [.i32] } ∧
      TypedDecode.decodeTypedBody spec.rawBytes = some body ∧
      WasiPWP host verifyTypedKernelEnv body.instrs
        { locals := initTypedLocals [.i32 val, .i32 dst] body.localTypes,
          globals := liftLocals g0, mem := m0, stack := [] }
        (fun c st' => (c = .normal ∨ c = .ret) ∧
          (∃ len : UInt32, st'.stack = [.i32 len] ∧ len.toNat ≤ 10) ∧
          st'.globals = liftLocals g0 ∧ WasiArenaInv st'.mem g0 env0)
        (fun ec _ => ec ≠ 0) :=
  ⟨liftSpec GeneratedVerify.spec_359, _, verifyTyped_funcs verifyKernelEnv_wasi_fmt_u32, rfl, decode_wasi_fmt_u32,
   wasi_fmt_u32_wpwp_gen host (fun m => WasiArenaInv m g0 env0)
     (fun _ _ _ _ h1 h2 hst hI => wasiArenaInv_store8_scratch ⟨h1, h2⟩ hst hI)
     val dst m0 g0 hInv hdstLo hdstHi⟩

-- =============================================================================
-- 2. `$wasi_write_all` (`GeneratedVerify.spec_360`)
-- =============================================================================

/-- Decoded `TInstr` body of `$wasi_write_all` (`GeneratedVerify.spec_360`). -/
def wasiWriteAllTInstrs : List TInstr :=
  [ .block .empty
      [ .loop .empty
          [ .localGet 2, .i32Eqz, .brIf 1,
            .i32Const 0x00000100, .localGet 1, .i32Store 2 0,
            .i32Const 0x00000104, .localGet 2, .i32Store 2 0,
            .i32Const 0x00000108, .i32Const 0, .i32Store 2 0,
            .localGet 0, .i32Const 0x00000100, .i32Const 1, .i32Const 0x00000108,
            .call WasiImportId.fd_write, .localSet 3,
            .localGet 3, .i32Const 0, .i32Ne, .brIf 1,
            .i32Const 0x00000108, .i32Load 2 0, .localSet 4,
            .localGet 4, .i32Eqz, .brIf 1,
            .localGet 1, .localGet 4, .i32Add, .localSet 1,
            .localGet 2, .localGet 4, .i32Sub, .localSet 2,
            .br 0 ] ] ]

theorem decode_wasi_write_all :
    TypedDecode.decodeTypedBody GeneratedVerify.spec_360.rawBytes =
      some ⟨[.i32, .i32], wasiWriteAllTInstrs⟩ := by
  rw [← decodeTypedBodyFast_eq]; rfl

/-- Generic `WasiPWP` for `$wasi_write_all` parameterized by any `WasiScratchRegion`-invariant `P`. -/
theorem wasi_write_all_wpwp_gen (host : WasiHost) (P : ByteMem → Prop)
    (hStore : ∀ m m' addr v, 0x00000100 ≤ addr.toNat → addr.toNat + 4 ≤ 0x00000190 →
      m.store32 addr v = some m' → P m → P m')
    (hWrite : ∀ fd m errno m', host.fdWrite fd 0x00000100 1 0x00000108 m = some (errno, m') → P m → P m')
    (fd ptr len : UInt32) (m0 : ByteMem) (g0 : Nat → UInt32) (hP0 : P m0) :
    WasiPWP host verifyTypedKernelEnv wasiWriteAllTInstrs
      { locals := initTypedLocals [.i32 fd, .i32 ptr, .i32 len] [.i32, .i32],
        globals := liftLocals g0, mem := m0, stack := [] }
      (fun c st' => (c = .normal ∨ c = .ret) ∧ st'.stack = [] ∧ st'.globals = liftLocals g0 ∧ P st'.mem)
      (fun ec _ => ec ≠ 0) := by
  unfold wasiWriteAllTInstrs
  let WInv : TypedState → Prop := fun st =>
    st.stack = [] ∧ st.globals = liftLocals g0 ∧ P st.mem ∧
    (∃ f : UInt32, st.locals 0 = .i32 f) ∧ (∃ p : UInt32, st.locals 1 = .i32 p) ∧
    (∃ l : UInt32, st.locals 2 = .i32 l)
  have hW0 : WInv { locals := initTypedLocals [.i32 fd, .i32 ptr, .i32 len] [.i32, .i32],
                    globals := liftLocals g0, mem := m0, stack := [] } :=
    ⟨rfl, rfl, hP0, ⟨fd, rfl⟩, ⟨ptr, rfl⟩, ⟨len, rfl⟩⟩
  apply wpwp_block_void
  refine wpwp_loop_void WInv hW0 ?_
  intro stW ⟨hstkW, hgW, hPW, ⟨f, hf0⟩, ⟨p, hp1⟩, ⟨l, hl2⟩⟩
  rcases stW with ⟨locW, globW, memW, stkW⟩; dsimp only at *; subst hstkW hgW
  wstep; rw [hl2]; wstep
  apply wpwp_brIf
  · intro _; apply wpwp_nil; exact ⟨Or.inl rfl, rfl, rfl, hPW⟩
  · intro _
    wstep; wstep; rw [hp1]; apply wpwp_store32; intro m1 hst1
    have hP1 := hStore memW m1 0x00000100 p (by decide) (by decide) hst1 hPW
    wstep; wstep; rw [hl2]; apply wpwp_store32; intro m2 hst2
    have hP2 := hStore m1 m2 0x00000104 l (by decide) (by decide) hst2 hP1
    wstep; wstep; apply wpwp_store32; intro m3 hst3
    have hP3 := hStore m2 m3 0x00000108 0 (by decide) (by decide) hst3 hP2
    wstep; rw [hf0]; wstep; wstep; wstep
    apply wpwp_cons; intro fuel
    cases fuel with | zero => trivial | succ _ =>
    simp only [wasiEvalInstr, evalTypedPrim,
      show (WasiImportId.fd_write == WasiImportId.fd_read) = false by decide,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    cases hfw : host.fdWrite f 0x00000100 1 0x00000108 m3 with
    | none => trivial
    | some pair =>
      rcases pair with ⟨errno, m4⟩
      have hP4 := hWrite f m3 errno m4 hfw hP3
      wstep; wstep; simp only [setValAt, beq_self_eq_true, ↓reduceIte]; wstep; wstep
      apply wpwp_brIf
      · intro _; apply wpwp_nil; exact ⟨Or.inl rfl, rfl, rfl, hP4⟩
      · intro _
        wstep; apply wpwp_load32; intro nw _
        wstep; wstep; simp only [setValAt, beq_self_eq_true, ↓reduceIte]; wstep
        apply wpwp_brIf
        · intro _; apply wpwp_nil; exact ⟨Or.inl rfl, rfl, rfl, hP4⟩
        · intro _
          wstep; simp only [setValAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hp1]
          wstep; simp only [setValAt, beq_self_eq_true, ↓reduceIte]; wstep; wstep
          wstep; simp only [setValAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl2]
          wstep; simp only [setValAt, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]; wstep; wstep
          apply wpwp_br
          exact ⟨rfl, rfl, hP4, ⟨f, by simp [setValAt, hf0]⟩, ⟨p + nw, by simp [setValAt]⟩, ⟨l - nw, by simp [setValAt]⟩⟩

/-- 7. `$wasi_write_all` (`spec_360`) contract on `verifyTypedKernelEnv`. -/
theorem verify_wasi_write_all_wpwp (host : WasiHost) (hHost : WasiHostSound host)
    (fd ptr len : UInt32) (m0 : ByteMem) (g0 : Nat → UInt32) (env0 : VEnv)
    (hInv : WasiArenaInv m0 g0 env0) :
    ∃ spec body, verifyTypedKernelEnv.funcs VerifyFuncId.wasi_write_all = some spec ∧
      spec.sig = { paramTypes := [.i32, .i32, .i32], resultTypes := [] } ∧
      TypedDecode.decodeTypedBody spec.rawBytes = some body ∧
      WasiPWP host verifyTypedKernelEnv body.instrs
        { locals := initTypedLocals [.i32 fd, .i32 ptr, .i32 len] body.localTypes,
          globals := liftLocals g0, mem := m0, stack := [] }
        (fun c st' => (c = .normal ∨ c = .ret) ∧ st'.stack = [] ∧
          st'.globals = liftLocals g0 ∧ WasiArenaInv st'.mem g0 env0)
        (fun ec _ => ec ≠ 0) :=
  ⟨liftSpec GeneratedVerify.spec_360, _, verifyTyped_funcs verifyKernelEnv_wasi_write_all, rfl, decode_wasi_write_all,
   wasi_write_all_wpwp_gen host (fun m => WasiArenaInv m g0 env0)
     (fun _ _ _ _ h1 h2 hst hI => wasiArenaInv_store32_scratch ⟨h1, h2⟩ hst hI)
     (fun fd m errno m' hfw hI => by
       obtain ⟨hSz, hMem⟩ := hHost.fdWrite_sound fd 0x00000100 1 0x00000108 m errno m' hfw
       refine wasiArenaInv_of_modifies_wasiWrite hSz (fun a ha => hMem a ?_) hI
       intro hIn; apply ha; right; simp only [WasiScratchRegion, UInt32.toNat_ofNat] at hIn ⊢; omega)
     fd ptr len m0 g0 hInv⟩

-- =============================================================================
-- 3. `$wasi_fail` (`GeneratedVerify.spec_361`)
-- =============================================================================

/-- Decoded `TInstr` body of `$wasi_fail` (`GeneratedVerify.spec_361`). -/
def wasiFailTInstrs : List TInstr :=
  [ .i32Const 0x00000120, .i32Const 69, .i32Store8 0 0,
    .i32Const 0x00000121, .i32Const 82, .i32Store8 0 0,
    .i32Const 0x00000122, .i32Const 82, .i32Store8 0 0,
    .i32Const 0x00000123, .i32Const 32, .i32Store8 0 0,
    .localGet 0, .i32Const 0x00000124, .call VerifyFuncId.wasi_fmt_u32, .localSet 1,
    .i32Const 0x00000124, .localGet 1, .i32Add, .i32Const 10, .i32Store8 0 0,
    .i32Const 2, .i32Const 0x00000120, .i32Const 5, .localGet 1, .i32Add,
    .call VerifyFuncId.wasi_write_all,
    .i32Const 1, .call WasiImportId.proc_exit ]

theorem decode_wasi_fail :
    TypedDecode.decodeTypedBody GeneratedVerify.spec_361.rawBytes =
      some ⟨[.i32], wasiFailTInstrs⟩ := by
  rw [← decodeTypedBodyFast_eq]; rfl

/-- 8. `$wasi_fail` (`spec_361`) contract on `verifyTypedKernelEnv` (always exits with `1 ≠ 0`). -/
theorem verify_wasi_fail_wpwp (host : WasiHost) (code : UInt32) (m0 : ByteMem) (g0 : Nat → UInt32) :
    ∃ spec body, verifyTypedKernelEnv.funcs VerifyFuncId.wasi_fail = some spec ∧
      spec.sig = { paramTypes := [.i32], resultTypes := [] } ∧
      TypedDecode.decodeTypedBody spec.rawBytes = some body ∧
      WasiPWP host verifyTypedKernelEnv body.instrs
        { locals := initTypedLocals [.i32 code] body.localTypes,
          globals := liftLocals g0, mem := m0, stack := [] }
        (fun _ _ => False)
        (fun ec _ => ec ≠ 0) := by
  refine ⟨liftSpec GeneratedVerify.spec_361, _, verifyTyped_funcs verifyKernelEnv_wasi_fail, rfl, decode_wasi_fail, ?_⟩
  unfold wasiFailTInstrs
  wstep; wstep; apply wpwp_store8; intro m1 _
  wstep; wstep; apply wpwp_store8; intro m2 _
  wstep; wstep; apply wpwp_store8; intro m3 _
  wstep; wstep; apply wpwp_store8; intro m4 _
  wstep; wstep
  have hFmt := wasi_fmt_u32_wpwp_gen host (fun _ => True) (fun _ _ _ _ _ _ _ _ => trivial)
    code 0x00000124 m4 g0 trivial (by decide) (by decide)
  refine wpwp_call_defined (by decide) (args := [.i32 0x00000124, .i32 code]) (callerStk := [])
    (verifyTyped_funcs verifyKernelEnv_wasi_fmt_u32) decode_wasi_fmt_u32 rfl rfl
    (wpwp_conseq hFmt (fun _ st1 ⟨hctrl, ⟨n, hstk, _⟩, hg1, _⟩ => ⟨hctrl, fun retVals htk _ => ?_⟩) (fun _ _ h => h))
  have hnr359 : GeneratedVerify.spec_359.numResults = 1 := rfl
  rw [hstk] at htk; simp only [liftSpec, List.length_replicate, hnr359, takeTypedVals, Option.some.injEq] at htk
  subst htk; rw [hg1]
  wstep; wstep; wstep; simp only [setValAt, beq_self_eq_true, ↓reduceIte]; wstep; wstep
  apply wpwp_store8; intro m5 _
  wstep; wstep; wstep; wstep; simp only [setValAt, beq_self_eq_true, ↓reduceIte]; wstep
  have hWr := wasi_write_all_wpwp_gen host (fun _ => True)
    (fun _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial) 2 0x00000120 (5 + n) m5 g0 trivial
  refine wpwp_call_defined (by decide) (args := [.i32 (5 + n), .i32 0x00000120, .i32 2]) (callerStk := [])
    (verifyTyped_funcs verifyKernelEnv_wasi_write_all) decode_wasi_write_all rfl rfl
    (wpwp_conseq hWr (fun _ st2 ⟨hctrl2, hstk2, _, _⟩ => ⟨hctrl2, fun retVals2 htk2 _ => ?_⟩) (fun _ _ h => h))
  have hnr360 : GeneratedVerify.spec_360.numResults = 0 := rfl
  rw [hstk2] at htk2; simp only [liftSpec, List.length_replicate, hnr360, takeTypedVals, Option.some.injEq] at htk2
  subst htk2
  wstep
  apply wpwp_cons; intro fuel
  cases fuel with | zero => trivial | succ _ =>
  simp only [wasiEvalInstr, evalTypedPrim,
    show (WasiImportId.proc_exit == WasiImportId.fd_read) = false by decide,
    show (WasiImportId.proc_exit == WasiImportId.fd_write) = false by decide,
    show (WasiImportId.proc_exit == WasiImportId.clock_time_get) = false by decide,
    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  decide

end Proofs.NdjsonEntry
