import Proofs.VerifyProfile.LeafBundleDischarge

/-!
  `Proofs.VerifyProfile.AllocCache` — Wave 29 Track A2:
  Zero-bytecode-assumption real-bytecode `PWP` discharges on `GeneratedVerify.verifyKernelEnv`:
  1. `v_cacheGet_pwp` (`spec_230`, `$chk_infer_cache_get`)
  2. `v_cacheLookup_pwp` (`spec_232`, `$chk_infer_cache_lookup`) with relaxed `[0x18, 0x2C)` stat-region framing
-/

namespace Proofs.VerifyProfile

open Wasm Wasm.Hoare Kernel Spec Generated.All Generated.Vertical Generated.Decoded
open Proofs.VerticalCore Proofs.VerticalLeaf Proofs.DeclAlloc Proofs.VerticalF2 Proofs.VerticalF3
open Proofs.CoreDttSound Proofs.WhnfDefEqSound

-- =============================================================================
-- 1. `$chk_infer_cache_get` (`spec_230`) on `GeneratedVerify.verifyKernelEnv`
-- =============================================================================

/-- Real-bytecode `PWP` for `$chk_infer_cache_get` (`spec_230`) on `GeneratedVerify.verifyKernelEnv`. -/
theorem v_cacheGet_pwp {env : VEnv} {m : ByteMem} {g : Nat → UInt32} {lctx : VLctx}
    (A : ArenaValid m g env lctx) (e ctx : UInt32) (he : A.exprValid e)
    (hlk : ctx = r2CtxForKey m g e) :
    ∃ spec body, GeneratedVerify.verifyKernelEnv FuncId.chk_infer_cache_get = some spec ∧
      Decode.decodeBody spec.rawBytes = some body ∧
      spec.numParams = 2 ∧ spec.numResults = 1 ∧
      PWP GeneratedVerify.verifyKernelEnv body.instrs ⟨initLocals [e, ctx], g, m, []⟩
        (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
          st1.mem = m ∧ st1.globals = g ∧
          (r ≠ 0 → A.exprValid r ∧ Spec.HasType env lctx (A.denoteExpr e) (A.denoteExpr r))) :=
  cacheGet_pwp_real subInferHelperEnv_verifyKernelEnv A e ctx he hlk

-- =============================================================================
-- 2. `$chk_infer_cache_lookup` (`spec_232`) with `[0x18, 0x2C)` Stat Framing
-- =============================================================================

set_option maxRecDepth 8192 in
theorem v_h232 : GeneratedVerify.verifyKernelEnv FuncId.chk_infer_cache_lookup = some spec_232 := rfl

def chkInferCacheLookupInstrs : List Instr :=
  [.localGet 0, .call FuncId.r2_ctx_for, .localSet 1,
   .localGet 0, .localGet 1, .call FuncId.chk_infer_cache_get, .localSet 2,
   .localGet 2, .ifElse .empty [.i32Const 40, .call FuncId.stat_inc] [],
   .localGet 2]

theorem v_dec_232 :
    Decode.decodeBody spec_232.rawBytes = some ⟨2, chkInferCacheLookupInstrs⟩ := rfl

/-- Real-bytecode `PWP` for `$chk_infer_cache_lookup` (`spec_232`) on `GeneratedVerify.verifyKernelEnv`.
    On cache hit (`r ≠ 0`), `$stat_inc 0x28` increments `[0x28, 0x2C)` within `[0x18, 0x2C)`,
    preserving `KnotFrame A A1`, `Inv A1`, `st1.globals = g`, and all memory outside `[0x18, 0x2C)`. -/
theorem v_cacheLookup_pwp {env : VEnv} {Inv : KnotInv env}
    (hStatInv : ∀ {m m' : ByteMem} {g g' : Nat → UInt32} {lctx} (A : ArenaValid m g env lctx), Inv A →
      ∀ (idx : UInt32), 0x18 ≤ idx.toNat ∧ idx.toNat + 4 ≤ 0x2C → g' = g →
      ∀ (A' : ArenaValid m' g' env lctx), KnotFrame A A' →
      (∀ a : UInt32, (a.toNat < idx.toNat ∨ idx.toNat + 4 ≤ a.toNat) → m'.read8 a = m.read8 a) → Inv A')
    {m g lctx} (A : ArenaValid m g env lctx) (hI : Inv A) (e : UInt32) (he : A.exprValid e) :
    ∃ spec body, GeneratedVerify.verifyKernelEnv FuncId.chk_infer_cache_lookup = some spec ∧
      Decode.decodeBody spec.rawBytes = some body ∧
      spec.numParams = 1 ∧ spec.numResults = 1 ∧
      PWP GeneratedVerify.verifyKernelEnv body.instrs ⟨initLocals [e], g, m, []⟩
        (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
          st1.globals = g ∧ st1.mem.sizeBytes = m.sizeBytes ∧
          (∀ a : UInt32, (a.toNat < 0x18 ∨ 0x2C ≤ a.toNat) → st1.mem.read8 a = m.read8 a) ∧
          ∃ A1 : ArenaValid st1.mem st1.globals env lctx,
            KnotFrame A A1 ∧ Inv A1 ∧
            (r ≠ 0 → A1.exprValid r ∧ Spec.HasType env lctx (A.denoteExpr e) (A1.denoteExpr r))) := by
  refine ⟨spec_232, ⟨2, chkInferCacheLookupInstrs⟩, v_h232, v_dec_232, rfl, rfl, ?_⟩
  unfold chkInferCacheLookupInstrs
  apply pwp_localGet
  obtain ⟨spF, bdF, hEF, hDF, hPF, hRF, hPwpF⟩ := r2CtxFor_pwp_real subInferHelperEnv_verifyKernelEnv m g e
  refine pwp_call_raw hEF hDF (by rw [hPF]; rfl) (hPwpF.weaken fun cbF stF hPostF hcbF rvF hrvF => ?_)
  cases hstkF : stF.stack with
  | nil => rw [hstkF, hRF] at hrvF; cases hrvF
  | cons lk _ =>
    rw [hstkF, hRF] at hrvF; simp only [takeResults, Option.some.injEq] at hrvF; subst hrvF
    obtain ⟨hlk, hmF, hgF⟩ := hPostF hcbF lk (by simp [hstkF, takeResults])
    rw [hmF, hgF]
    apply pwp_localSet; apply pwp_localGet; apply pwp_localGet
    simp only [setAt, initLocals, List.getD, List.getElem?_cons_zero, Option.getD_some,
      Nat.reduceBEq, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
    obtain ⟨spG, bdG, hEG, hDG, hPG, hRG, hPwpG⟩ := v_cacheGet_pwp A e lk he hlk
    refine pwp_call_raw hEG hDG (by rw [hPG]; rfl) (hPwpG.weaken fun cbG stG hPostG hcbG rvG hrvG => ?_)
    cases hstkG : stG.stack with
    | nil => rw [hstkG, hRG] at hrvG; cases hrvG
    | cons res _ =>
      rw [hstkG, hRG] at hrvG; simp only [takeResults, Option.some.injEq] at hrvG; subst hrvG
      obtain ⟨hmG, hgG, hHitG⟩ := hPostG hcbG res (by simp [hstkG, takeResults])
      rw [hmG, hgG]
      apply pwp_localSet; apply pwp_localGet
      simp only [setAt, beq_self_eq_true, ↓reduceIte]
      apply pwp_ifElse
      · intro hResNz
        have hne : res ≠ 0 := bne_iff_ne.mp hResNz
        apply pwp_i32Const
        refine pwp_call_raw v_h7 v_dec_7' rfl
          ((stat_inc_pwp_knotFrame_verify A (addr := 40) (by decide)).weaken fun cbS stS hPostS hcbS rvS hrvS => ?_)
        obtain ⟨_, hgS, hdisjS, AS, hKFS⟩ := hPostS hcbS
        simp only [spec_7, takeResults, Option.some.injEq] at hrvS; subst hrvS
        apply pwp_nil; apply pwp_localGet; apply pwp_nil
        intro _ r htk
        simp only [setAt, beq_self_eq_true, ↓reduceIte, takeResults, Option.some.injEq, List.cons.injEq, and_true] at htk
        subst htk
        have hIS : Inv AS := hStatInv A hI 40 (by decide) hgS AS hKFS hdisjS
        refine ⟨hgS, hKFS.2.1, fun a ha => hdisjS a (by rw [show (40 : UInt32).toNat = 40 from rfl]; rcases ha with h | h <;> omega), AS, hKFS, hIS, fun _ => ?_⟩
        obtain ⟨hrV, hrTy⟩ := hHitG hne
        obtain ⟨hrVS, hrDS⟩ := hKFS.1.1 res hrV
        exact ⟨hrVS, by rw [hrDS]; exact hrTy⟩
      · intro _; apply pwp_nil; apply pwp_localGet; apply pwp_nil
        intro _ r htk
        simp only [setAt, beq_self_eq_true, ↓reduceIte, takeResults, Option.some.injEq, List.cons.injEq, and_true] at htk
        subst htk
        exact ⟨rfl, rfl, fun _ _ => rfl, A, KnotFrame.refl A, hI, hHitG⟩

end Proofs.VerifyProfile
