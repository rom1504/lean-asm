import Proofs.NdjsonEntry.VerifySkipWs
import Proofs.NdjsonEntry.LineToAddDecl

/-!
  `Proofs.NdjsonEntry.VerifyStreamInit` — Wave 28 Track A4: Real-Bytecode `PWP`
  Soundness & Frame Preservation for `$ndj_stream_init` (`GeneratedVerify.spec_341`, 193 B)
  on `GeneratedVerify.verifyKernelEnv`.

  Proves directly on real extracted Wasm32 bytecode (`GeneratedVerify.spec_341`):
  1. `decode_verify_ndj_stream_init`: exact `rfl`-decoded `Wasm.Instr` body.
  2. `verify_ndj_stream_init_pwp`: unconditional `PWP` showing `Modifies NdjWriteRegion IoNdjGlobals`
     (zero function calls, all 4 `memory.fill` regions + `i32.store 0x54000000` strictly inside
     `NdjScratchRegion ⊆ NdjWriteRegion`, all global writes inside `IoNdjGlobals = [42..51]`).
  3. `verify_ndj_stream_init_preserves_inv`: preserves `NdjKernelInv m g env0`
     (`CanariesIntact`, `Spec.ValidEnv env0`, `Nonempty (ArenaValid m g env0 [])`).
-/

namespace Proofs.NdjsonEntry

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated.Vertical GeneratedVerify Proofs.VerticalCore

-- =============================================================================
-- 1. Exact `rfl`-Decoded Body of `$ndj_stream_init` (`spec_341`, 193 B)
-- =============================================================================

/-- Exact decoded `Wasm.Instr` body of `$ndj_stream_init` (`GeneratedVerify.spec_341`). -/
def verifyNdjStreamInitInstrs : List Instr :=
  [ .i32Const 0, .globalSet NdjGlobal.decls,
    .i32Const 0, .globalSet NdjGlobal.quotEmitted,
    .i32Const 0, .globalSet NdjGlobal.line,
    .globalGet 42,
    .ifElse .empty
      [ .i32Const 0x3C000000, .i32Const 0, .i32Const 0x00C00000, .memoryFill,
        .i32Const 0x40400000, .i32Const 0, .i32Const 0x00800000, .memoryFill,
        .globalGet NdjGlobal.maxIe,
        .ifElse .empty
          [ .globalGet NdjGlobal.maxIe, .i32Const 33554431, .i32GeU,
            .ifElse .empty
              [ .i32Const 0x54000000, .i32Const 0, .i32Const 0x07FFFFFC, .memoryFill,
                .globalGet NdjGlobal.maxIe, .i32Const 1, .i32Add,
                .i32Const 33554431, .i32Sub, .i32Const 2, .i32Shl, .localSet 0,
                .localGet 0, .i32Const 0x03800000, .i32GtU,
                .ifElse .empty [.i32Const 0x03800000, .localSet 0] [],
                .i32Const 0x3CC00000, .i32Const 0, .localGet 0, .memoryFill ]
              [ .globalGet NdjGlobal.maxIe, .i32Const 1, .i32Add,
                .i32Const 2, .i32Shl, .localSet 0,
                .localGet 0, .i32Const 0x07FFFFFC, .i32GtU,
                .ifElse .empty [.i32Const 0x07FFFFFC, .localSet 0] [],
                .i32Const 0x54000000, .i32Const 0, .localGet 0, .memoryFill ] ]
          [],
        .i32Const 0x54000000, .i32Const 0, .i32Store 2 0 ]
      [],
    .i32Const 0, .globalSet NdjGlobal.maxIe,
    .i32Const 1, .globalSet 42 ]

set_option maxRecDepth 2048 in
theorem decode_verify_ndj_stream_init :
    Decode.decodeBody GeneratedVerify.spec_341.rawBytes =
      some ⟨1, verifyNdjStreamInitInstrs⟩ := rfl

-- =============================================================================
-- 2. Real-Bytecode `PWP` Frame Preservation for `$ndj_stream_init`
-- =============================================================================

private theorem mod_io_trans_global {st0 : ByteState} {l : Nat → UInt32} {g : Nat → UInt32}
    {m : ByteMem} {stk : List UInt32} {idx : Nat} {v : UInt32}
    (hMod : Modifies NdjWriteRegion IoNdjGlobals st0 ⟨l, g, m, stk⟩)
    (hIdx : IoNdjGlobals idx) :
    Modifies NdjWriteRegion IoNdjGlobals st0 ⟨l, setAt g idx v, m, stk⟩ := by
  refine ⟨hMod.1, hMod.2.1, fun i hi => ?_⟩
  have hne : i ≠ idx := fun h => by subst h; exact hi hIdx
  simp only [setAt, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
  exact hMod.2.2 i hi

private theorem mod_io_trans_fill {st0 : ByteState} {l : Nat → UInt32} {g : Nat → UInt32}
    {m m' : ByteMem} {stk : List UInt32} {dst val len : UInt32}
    (hMod : Modifies NdjWriteRegion IoNdjGlobals st0 ⟨l, g, m, stk⟩)
    (hfl : m.fillBytes dst val len = some m')
    (hreg : ∀ a, dst.toNat ≤ a → a < dst.toNat + len.toNat → NdjWriteRegion a) :
    Modifies NdjWriteRegion IoNdjGlobals st0 ⟨l, g, m', stk⟩ :=
  Modifies.trans hMod (Modifies.fillBytes hfl hreg)

private theorem mod_io_trans_store54 {st0 : ByteState} {l : Nat → UInt32} {g : Nat → UInt32}
    {m m' : ByteMem} {stk : List UInt32} {v : UInt32}
    (hMod : Modifies NdjWriteRegion IoNdjGlobals st0 ⟨l, g, m, stk⟩)
    (hst : m.store32 0x54000000 v = some m') :
    Modifies NdjWriteRegion IoNdjGlobals st0 ⟨l, g, m', stk⟩ :=
  Modifies.trans hMod (Modifies.store32 hst (by decide) (fun k hk =>
    Or.inr (Or.inr (by simp only [UInt32.toNat_ofNat]; omega))))

private theorem mod_io_reLocal {st0 : ByteState} {l1 l2 : Nat → UInt32} {g : Nat → UInt32}
    {m : ByteMem} {stk1 stk2 : List UInt32}
    (hMod : Modifies NdjWriteRegion IoNdjGlobals st0 ⟨l1, g, m, stk1⟩) :
    Modifies NdjWriteRegion IoNdjGlobals st0 ⟨l2, g, m, stk2⟩ :=
  ⟨hMod.1, hMod.2.1, hMod.2.2⟩

private theorem mod_io_finish {st0 : ByteState} {l : Nat → UInt32} {g : Nat → UInt32}
    {m : ByteMem} (hMod : Modifies NdjWriteRegion IoNdjGlobals st0 ⟨l, g, m, []⟩) :
    Modifies NdjWriteRegion IoNdjGlobals st0
      ⟨l, setAt (setAt g NdjGlobal.maxIe 0) 42 1, m, []⟩ :=
  mod_io_trans_global
    (mod_io_trans_global hMod ⟨by decide, by decide⟩)
    ⟨by decide, by decide⟩

/-- **Real-Bytecode `PWP` for `$ndj_stream_init` (`GeneratedVerify.spec_341`, 193 B)**:
    unconditionally modifies only `NdjWriteRegion` and `IoNdjGlobals` (`42..51`), with zero calls. -/
theorem verify_ndj_stream_init_pwp (env : ModuleEnv) (g0 : Nat → UInt32) (m0 : ByteMem) :
    PWP env verifyNdjStreamInitInstrs
      { locals := initLocals [], globals := g0, mem := m0, stack := [] }
      (FuncPost (fun st' =>
        st'.stack = [] ∧
        Modifies NdjWriteRegion IoNdjGlobals
          { locals := initLocals [], globals := g0, mem := m0, stack := [] } st')) := by
  let st0 : ByteState := { locals := initLocals [], globals := g0, mem := m0, stack := [] }
  have hG0 : Modifies NdjWriteRegion IoNdjGlobals st0
      ⟨initLocals [], setAt (setAt (setAt g0 NdjGlobal.decls 0) NdjGlobal.quotEmitted 0) NdjGlobal.line 0, m0, []⟩ :=
    mod_io_trans_global
      (mod_io_trans_global
        (mod_io_trans_global (Modifies.refl _ _ st0) ⟨by decide, by decide⟩)
        ⟨by decide, by decide⟩)
      ⟨by decide, by decide⟩
  unfold verifyNdjStreamInitInstrs FuncPost
  pwp_vcg
  · -- Branch 1a: dirty, maxIe != 0, maxIe >= 33554431, esz > 0x03800000
    rename_i _ _ m1 hm1 _ _ m2 hm2 _ _ _ _ m3 hm3 _ _ _ m4 hm4 _ _ m5 hst5 _
    have hM1 := mod_io_trans_fill hG0 hm1 (fun a h1 h2 =>
      Or.inr (Or.inl (by simp only [UInt32.toNat_ofNat] at h1 h2; omega)))
    have hM2 := mod_io_trans_fill hM1 hm2 (fun a h1 h2 =>
      Or.inr (Or.inl (by simp only [UInt32.toNat_ofNat] at h1 h2; omega)))
    have hM3 := mod_io_trans_fill hM2 hm3 (fun a h1 h2 =>
      Or.inr (Or.inr (by simp only [UInt32.toNat_ofNat] at h1 h2; omega)))
    have hM4 := mod_io_trans_fill hM3 hm4 (fun a h1 h2 =>
      Or.inr (Or.inl (by simp only [UInt32.toNat_ofNat] at h1 h2; omega)))
    exact mod_io_reLocal (mod_io_finish (mod_io_trans_store54 hM4 hst5))
  · -- Branch 1b: dirty, maxIe != 0, maxIe >= 33554431, esz <= 0x03800000
    rename_i _ _ m1 hm1 _ _ m2 hm2 _ _ _ _ m3 hm3 _ hle _ m4 hm4 _ _ m5 hst5 _
    have hM1 := mod_io_trans_fill hG0 hm1 (fun a h1 h2 =>
      Or.inr (Or.inl (by simp only [UInt32.toNat_ofNat] at h1 h2; omega)))
    have hM2 := mod_io_trans_fill hM1 hm2 (fun a h1 h2 =>
      Or.inr (Or.inl (by simp only [UInt32.toNat_ofNat] at h1 h2; omega)))
    have hM3 := mod_io_trans_fill hM2 hm3 (fun a h1 h2 =>
      Or.inr (Or.inr (by simp only [UInt32.toNat_ofNat] at h1 h2; omega)))
    have hEsz : ∀ x : UInt32, decide ((58720256 : UInt32) < x) = false → x.toNat ≤ 0x03800000 := by
      intro x hx
      have hnot : ¬ (58720256 : UInt32) < x := of_decide_eq_false hx
      rw [UInt32.lt_iff_toNat_lt] at hnot
      have hc : (58720256 : UInt32).toNat = 0x03800000 := by decide
      omega
    have hLe := hEsz _ hle
    have hM4 := mod_io_trans_fill hM3 hm4 (fun a h1 h2 =>
      Or.inr (Or.inl (by
        have hc : (0x3CC00000 : UInt32).toNat = 0x3CC00000 := by decide
        omega)))
    exact mod_io_reLocal (mod_io_finish (mod_io_trans_store54 hM4 hst5))
  · -- Branch 2a: dirty, maxIe != 0, maxIe < 33554431, esz > 0x07FFFFFC
    rename_i _ _ m1 hm1 _ _ m2 hm2 _ _ _ _ _ m3 hm3 _ _ m4 hst4 _
    have hM1 := mod_io_trans_fill hG0 hm1 (fun a h1 h2 =>
      Or.inr (Or.inl (by simp only [UInt32.toNat_ofNat] at h1 h2; omega)))
    have hM2 := mod_io_trans_fill hM1 hm2 (fun a h1 h2 =>
      Or.inr (Or.inl (by simp only [UInt32.toNat_ofNat] at h1 h2; omega)))
    have hM3 := mod_io_trans_fill hM2 hm3 (fun a h1 h2 =>
      Or.inr (Or.inr (by simp only [UInt32.toNat_ofNat] at h1 h2; omega)))
    exact mod_io_reLocal (mod_io_finish (mod_io_trans_store54 hM3 hst4))
  · -- Branch 2b: dirty, maxIe != 0, maxIe < 33554431, esz <= 0x07FFFFFC
    rename_i _ _ m1 hm1 _ _ m2 hm2 _ _ _ hle _ m3 hm3 _ _ m4 hst4 _
    have hM1 := mod_io_trans_fill hG0 hm1 (fun a h1 h2 =>
      Or.inr (Or.inl (by simp only [UInt32.toNat_ofNat] at h1 h2; omega)))
    have hM2 := mod_io_trans_fill hM1 hm2 (fun a h1 h2 =>
      Or.inr (Or.inl (by simp only [UInt32.toNat_ofNat] at h1 h2; omega)))
    have hEsz : ∀ x : UInt32, decide ((134217724 : UInt32) < x) = false → x.toNat ≤ 0x07FFFFFC := by
      intro x hx
      have hnot : ¬ (134217724 : UInt32) < x := of_decide_eq_false hx
      rw [UInt32.lt_iff_toNat_lt] at hnot
      have hc : (134217724 : UInt32).toNat = 0x07FFFFFC := by decide
      omega
    have hLe := hEsz _ hle
    have hM3 := mod_io_trans_fill hM2 hm3 (fun a h1 h2 =>
      Or.inr (Or.inr (by
        have hc : (0x54000000 : UInt32).toNat = 0x54000000 := by decide
        omega)))
    exact mod_io_reLocal (mod_io_finish (mod_io_trans_store54 hM3 hst4))
  · -- Branch 3: dirty, maxIe = 0
    rename_i _ _ m1 hm1 _ _ m2 hm2 _ _ _ m3 hst3 _
    have hM1 := mod_io_trans_fill hG0 hm1 (fun a h1 h2 =>
      Or.inr (Or.inl (by simp only [UInt32.toNat_ofNat] at h1 h2; omega)))
    have hM2 := mod_io_trans_fill hM1 hm2 (fun a h1 h2 =>
      Or.inr (Or.inl (by simp only [UInt32.toNat_ofNat] at h1 h2; omega)))
    exact mod_io_finish (mod_io_trans_store54 hM2 hst3)
  · -- Branch 4: not dirty
    exact mod_io_finish hG0

/-- **Zero-Hypothesis Real-Bytecode Discharge of `$ndj_stream_init` (`spec_341`)**:
    preserves `NdjKernelInv m g env0` (`CanariesIntact`, `Spec.ValidEnv env0`, `ArenaValid`)
    directly on `GeneratedVerify.verifyKernelEnv`! -/
theorem verify_ndj_stream_init_preserves_inv (env : ModuleEnv) (env0 : VEnv)
    (m0 : ByteMem) (g0 : Nat → UInt32) (hInv : NdjKernelInv m0 g0 env0) :
    PWP env verifyNdjStreamInitInstrs
      { locals := initLocals [], globals := g0, mem := m0, stack := [] }
      (FuncPost (fun st' => st'.stack = [] ∧ NdjKernelInv st'.mem st'.globals env0)) := by
  refine pwp_conseq (verify_ndj_stream_init_pwp env g0 m0) ?_
  intro ctrl st' hPost
  cases ctrl with
  | br _ => simp [FuncPost] at hPost
  | normal =>
    simp only [FuncPost] at hPost ⊢
    obtain ⟨_, hStk, hMod⟩ := hPost
    have hCan0 : CanariesIntact { locals := initLocals [], globals := g0, mem := m0, stack := [] } :=
      canariesIntact_of_mem_eq rfl hInv.canaries
    have hCan' := canariesIntact_of_modifies_io_ndj hMod hCan0
    obtain ⟨A0⟩ := hInv.arena
    exact ⟨Or.inl trivial, hStk, canariesIntact_of_mem_eq rfl hCan', hInv.validEnv,
           ⟨arenaValid_of_modifies_io_ndj hMod A0⟩⟩
  | ret =>
    simp only [FuncPost] at hPost ⊢
    obtain ⟨_, hStk, hMod⟩ := hPost
    have hCan0 : CanariesIntact { locals := initLocals [], globals := g0, mem := m0, stack := [] } :=
      canariesIntact_of_mem_eq rfl hInv.canaries
    have hCan' := canariesIntact_of_modifies_io_ndj hMod hCan0
    obtain ⟨A0⟩ := hInv.arena
    exact ⟨Or.inr trivial, hStk, canariesIntact_of_mem_eq rfl hCan', hInv.validEnv,
           ⟨arenaValid_of_modifies_io_ndj hMod A0⟩⟩

end Proofs.NdjsonEntry
