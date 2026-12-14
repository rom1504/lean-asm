import Proofs.Completeness.AppComplete
import Proofs.Completeness.AuditDischarge

/-!
  `Proofs.Completeness.MultiAppComplete` — Multi-Argument (`n ≥ 1`) Spine Completeness for
  847-byte `$chk_infer_app` (`spec_234`, `chkInferAppInstrs`) on `Generated.All.allKernelEnv`
  under `ArenaBudget` + `ArenaMono` + `CompleteState`.

  Generalizes `AppComplete` from `n = 1` to arbitrary spine depth `n ≥ 1` by loop induction
  across all three loops:
  1. Spine-collection loop (`k = 0 .. n`, storing `n` arguments on Work Stack B).
  2. In-place Work Stack B argument reversal loop (when `n > 1`).
  3. `n`-argument type-checking & domain-checking loop (`i = 0 .. n`, supporting both
     syntactic `ForallE` and `$whnf` reduction at every step, plus final `$r2_inst_rev_closed`
     + `$chk_infer_cache_put`).
-/

namespace Proofs.Completeness

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated.Vertical Generated.All
open Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf Proofs.VerticalMid
open VerticalSoundness Proofs.VerticalF2 VerticalSoundnessF2
open Proofs.VerticalF3 VerticalSoundnessF3 Proofs.DeclAlloc Proofs.ArenaAlloc
open Proofs.InitValid Proofs.InferAppBinder

-- =============================================================================
-- 1. Arbitrary-Depth `App` Spine Witness & In-Place Reversal Helper
-- =============================================================================

/-- Witness that `nodeAt 0` unwinds `n ≥ 1` nested `App` nodes (`tag = 4`) to a non-`App`
    head `nodeAt n`, with each argument `m.read32 (exprAddr (nodeAt k) + 8)` valid and
    non-`App`/non-`Lam`, and intermediate nodes `0 < k < n` missing the infer cache. -/
structure AppSpine {m g env} (A : ArenaValid m g env []) (n : Nat) (nodeAt : Nat → UInt32) : Prop where
  nodeValid : ∀ k ≤ n, A.exprValid (nodeAt k)
  nodeApp : ∀ k < n, m.read32 (exprAddr (nodeAt k)) = 4
  nodeStep : ∀ k < n, nodeAt (k + 1) = m.read32 (exprAddr (nodeAt k) + 4)
  headNotApp : m.read32 (exprAddr (nodeAt n)) ≠ 4
  argValid : ∀ k < n, A.exprValid (m.read32 (exprAddr (nodeAt k) + 8))
  argNotApp : ∀ k < n, m.read32 (exprAddr (m.read32 (exprAddr (nodeAt k) + 8))) ≠ 4
  argNotLam : ∀ k < n, m.read32 (exprAddr (m.read32 (exprAddr (nodeAt k) + 8))) ≠ 5
  interMiss : ∀ k, 0 < k → k < n →
    m.read32 (inferCacheSlotAddr (nodeAt k)) ≠ nodeAt k ∨
    m.read32 (inferCacheSlotAddr (nodeAt k) + 4) ≠ 0 ∨
    cacheEpochValid g (m.read32 (inferCacheSlotAddr (nodeAt k) + 12)) = false

theorem workStackB_reverse_wp {loc : Nat → UInt32} {g : Nat → UInt32} {m : ByteMem}
    {sp0 : UInt32} {n : Nat} (hnGt1 : 1 < n) (hsz : Kernel.memSizeBytes ≤ m.sizeBytes)
    (hSpLo : 0x3B000000 ≤ sp0.toNat) (hSpHi : sp0.toNat + n * 4 ≤ 1006632944)
    (hl2 : loc 2 = sp0) (hg10 : g 10 = sp0 + UInt32.ofNat n <<< 2) :
    WasmWP allKernelEnv
      [.localGet 2, .localSet 7, .globalGet 10, .i32Const 4, .i32Sub, .localSet 8,
       .block .empty [.loop .empty [
         .localGet 7, .localGet 8, .i32GeU, .brIf 1,
         .localGet 7, .i32Load 2 0, .localSet 9,
         .localGet 7, .localGet 8, .i32Load 2 0, .i32Store 2 0,
         .localGet 8, .localGet 9, .i32Store 2 0,
         .localGet 7, .i32Const 4, .i32Add, .localSet 7,
         .localGet 8, .i32Const 4, .i32Sub, .localSet 8, .br 0]]]
      ⟨loc, g, m, []⟩
      (fun c st' => c = .normal ∧ st'.stack = [] ∧ st'.globals = g ∧
        st'.mem.sizeBytes = m.sizeBytes ∧
        (∀ x : UInt32, (x.toNat < 0x3B000000 ∨ 0x3C000000 ≤ x.toNat) → st'.mem.read8 x = m.read8 x) ∧
        (∀ i : Nat, i ≠ 7 → i ≠ 8 → i ≠ 9 → st'.locals i = loc i)) := by
  have hms : Kernel.memSizeBytes = 2147483648 := rfl
  have hnNat : (UInt32.ofNat n).toNat = n := by change n % 2 ^ 32 = n; exact Nat.mod_eq_of_lt (by omega)
  have hnShl : (UInt32.ofNat n <<< 2).toNat = n * 4 := by
    rw [UInt32.toNat_shiftLeft, hnNat]; have h2 : (2 : UInt32).toNat % 32 = 2 := (by decide); rw [h2, Nat.shiftLeft_eq]; omega
  have hg10Nat : (g 10).toNat = sp0.toNat + n * 4 := by rw [hg10, UInt32.toNat_add, hnShl, Nat.mod_eq_of_lt (by omega)]
  have h4n : (4 : UInt32).toNat = 4 := rfl
  have hhi0 : (g 10 - 4).toNat = sp0.toNat + n * 4 - 4 := by
    rw [UInt32.toNat_sub, hg10Nat, h4n]; omega
  apply wp_localGet; rw [hl2]; apply wp_localSet; apply wp_globalGet; apply wp_i32Const; apply wp_i32Sub; apply wp_localSet
  apply wp_block
  let Inv : ByteState → Prop := fun s =>
    s.stack = [] ∧ s.globals = g ∧ s.mem.sizeBytes = m.sizeBytes ∧
    (∀ x : UInt32, (x.toNat < 0x3B000000 ∨ 0x3C000000 ≤ x.toNat) → s.mem.read8 x = m.read8 x) ∧
    (∀ i : Nat, i ≠ 7 → i ≠ 8 → i ≠ 9 → s.locals i = loc i) ∧
    sp0.toNat ≤ (s.locals 7).toNat ∧ (s.locals 7).toNat ≤ sp0.toNat + n * 4 ∧
    sp0.toNat ≤ (s.locals 8).toNat ∧ (s.locals 8).toNat + 4 ≤ sp0.toNat + n * 4 ∧
    (s.locals 7).toNat % 4 = sp0.toNat % 4 ∧ (s.locals 8).toNat % 4 = sp0.toNat % 4
  let Meas : ByteState → Nat := fun s => (s.locals 8).toNat - (s.locals 7).toNat
  refine wp_loop Inv Meas ⟨rfl, rfl, rfl, fun _ _ => rfl,
    fun i hi7 hi8 _ => by simp [setAt, beq_false_of_ne hi7, beq_false_of_ne hi8],
    by simp [setAt], by simp [setAt], by simp [setAt, hhi0]; omega, by simp [setAt, hhi0]; omega,
    by simp [setAt], by simp [setAt, hhi0]; omega⟩ ?_
  intro _ s ⟨⟨hstk, hg, hszS, hmemS, hlocS, h7Lo, h7Hi, h8Lo, h8Hi, h7Mod, h8Mod⟩, hmeas⟩
  cases s with | mk sl sg sm ss =>
  dsimp only at hstk hg hszS hmemS hlocS h7Lo h7Hi h8Lo h8Hi h7Mod h8Mod hmeas; cases hstk; cases hg
  apply wp_localGet; apply wp_localGet; apply wp_i32GeU
  by_cases hge : sl 8 ≤ sl 7
  · apply wp_brIf (fun _ => by apply wp_nil; exact ⟨rfl, rfl, rfl, hszS, hmemS, hlocS⟩)
      (fun h => by simp [hge, boolToU32] at h)
  · have hlt : (sl 7).toNat < (sl 8).toNat := by
      have hnot := mt UInt32.le_iff_toNat_le.mpr hge; omega
    apply wp_brIf (fun h => by simp [hge, boolToU32] at h); intro _
    apply wp_localGet; apply wp_i32Load0 (by omega); apply wp_localSet
    apply wp_localGet; apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    apply wp_i32Load0 (by omega); apply wp_i32Store0 (by omega); intro m1 hm1; have hs1 := ByteMem.store32_sizeBytes hm1
    apply wp_localGet; apply wp_localGet; simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    apply wp_i32Store0 (by rw [hs1]; omega); intro m2 hm2; have hs2 := ByteMem.store32_sizeBytes hm2
    apply wp_localGet; apply wp_i32Const; apply wp_i32Add; apply wp_localSet
    apply wp_localGet; apply wp_i32Const; apply wp_i32Sub; apply wp_localSet
    simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; apply wp_br
    have h7p4 : (sl 7 + 4).toNat = (sl 7).toNat + 4 := by rw [UInt32.toNat_add, h4n, Nat.mod_eq_of_lt (by omega)]
    have h8m4 : (sl 8 - 4).toNat = (sl 8).toNat - 4 := by
      rw [UInt32.toNat_sub, h4n]; omega
    refine ⟨⟨rfl, rfl, hs2.trans (hs1.trans hszS), fun x hx => ?_, fun i hi7 hi8 hi9 => ?_,
      by simp [setAt, h7p4]; omega, by simp [setAt, h7p4]; omega,
      by simp [setAt, h8m4]; omega, by simp [setAt, h8m4]; omega,
      by simp [setAt, h7p4]; omega, by simp [setAt, h8m4]; omega⟩, ?_⟩
    · rw [ByteMem.read8_store32_disjoint hm2 (by omega) (by omega),
          ByteMem.read8_store32_disjoint hm1 (by omega) (by omega), hmemS x hx]
    · simp [setAt, beq_false_of_ne hi7, beq_false_of_ne hi8, beq_false_of_ne hi9, hlocS i hi7 hi8 hi9]
    · dsimp only [Meas] at hmeas ⊢; simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h7p4, h8m4] at hmeas ⊢; omega

-- =============================================================================
-- 2. Multi-Argument (`n ≥ 1`) `$chk_infer_app` Body Completeness
-- =============================================================================

/-- Step invariant contract for the `n`-argument checking loop of `$chk_infer_app` (`spec_234`):
    - At `i = n`: provides `$r2_inst_rev_closed` (when `start < n`) + `$chk_infer_cache_put`
      yielding `ArenaBudget` + `CompleteState` + `ArenaMono` + `Spec.HasType`.
    - At `i < n`: provides optional `$whnf` (when `tag(curTy) ≠ 6`), `$infer_type(arg_i)`,
      and `$chk_app_check_dom`, advancing the loop invariant from `i` to `i + 1`. -/
def MultiAppLoopContract {m0 g0 env} {l2 e2 l3 e3 dRem : Nat}
    (S0 : CompleteState m0 g0 env) (e : UInt32) (n : Nat)
    (InvI : Nat → Nat → UInt32 → (Nat → UInt32) → ByteMem → Prop) : Prop :=
  (∀ start curTy gF mF, start ≤ n → InvI n start curTy gF mF →
    (start < n →
      ∃ bodyInst : FuncBody, allKernelEnv FuncId.r2_inst_rev_closed = some { numParams := 4, numResults := 1, rawBytes := spec_132.rawBytes } ∧
      Decode.decodeBody spec_132.rawBytes = some bodyInst ∧
      WasmTriple allKernelEnv (fun st => st = ⟨initLocals [curTy, g0 10 + UInt32.ofNat start <<< 2, UInt32.ofNat (n - start), 0], gF, mF, []⟩)
        bodyInst.instrs
        (FuncPost (fun st4 => ∃ resTy : UInt32, resTy ≠ 0 ∧ st4.stack = [resTy] ∧
          ArenaBudget st4.mem st4.globals l2 e2 dRem ∧
          ∃ S2 : CompleteState st4.mem st4.globals env,
            ArenaMono S0.f3.arena S2.f3.arena ∧ S2.f3.arena.exprValid resTy ∧
            Spec.HasType env [] (S0.f3.arena.denoteExpr e) (S2.f3.arena.denoteExpr resTy) ∧
            WasmTriple allKernelEnv (fun st => st = ⟨initLocals [e, 0, resTy], setAt st4.globals 10 (g0 10), st4.mem, []⟩)
              chkInferCachePutInstrs
              (FuncPost (fun st5 => st5.stack = [] ∧ st5.globals = setAt st4.globals 10 (g0 10) ∧
                ArenaBudget st5.mem st5.globals l3 e3 dRem ∧
                ∃ S3 : CompleteState st5.mem st5.globals env, ArenaMono S2.f3.arena S3.f3.arena))))) ∧
    (start = n →
      curTy ≠ 0 ∧ ArenaBudget mF gF l2 e2 dRem ∧
      ∃ S2 : CompleteState mF gF env,
        ArenaMono S0.f3.arena S2.f3.arena ∧ S2.f3.arena.exprValid curTy ∧
        Spec.HasType env [] (S0.f3.arena.denoteExpr e) (S2.f3.arena.denoteExpr curTy) ∧
        WasmTriple allKernelEnv (fun st => st = ⟨initLocals [e, 0, curTy], setAt gF 10 (g0 10), mF, []⟩)
          chkInferCachePutInstrs
          (FuncPost (fun st5 => st5.stack = [] ∧ st5.globals = setAt gF 10 (g0 10) ∧
            ArenaBudget st5.mem st5.globals l3 e3 dRem ∧
            ∃ S3 : CompleteState st5.mem st5.globals env, ArenaMono S2.f3.arena S3.f3.arena)))) ∧
  (∀ i < n, ∀ start ≤ i, ∀ curTy gI mI, InvI i start curTy gI mI →
    ∃ AI : ArenaValid mI gI env [], ArenaMono S0.f3.arena AI ∧ AI.exprValid curTy ∧
    let AfterPi := fun (start' : Nat) (piTy : UInt32) (gP : Nat → UInt32) (mP : ByteMem) =>
      start' ≤ i ∧ ∃ AP : ArenaValid mP gP env [], ArenaMono AI AP ∧ AP.exprValid piTy ∧
      mP.read32 (exprAddr piTy) = 6 ∧ gP 41 = 0 ∧
      let argE := mP.read32 (g0 10 + UInt32.ofNat i <<< 2)
      let domE := mP.read32 (exprAddr piTy + 8)
      AP.exprValid argE ∧ mP.read32 (exprAddr argE) ≠ 4 ∧ mP.read32 (exprAddr argE) ≠ 5 ∧
      ∃ bodyI : FuncBody, Decode.decodeBody rawBody_infer_type = some bodyI ∧
      WasmTriple allKernelEnv (fun st => st = ⟨initLocals [argE], gP, mP, []⟩) bodyI.instrs
        (FuncPost (fun st2 => ∃ argTy : UInt32, argTy ≠ 0 ∧ st2.stack = [argTy] ∧
          ∃ bodyDom : FuncBody, allKernelEnv FuncId.chk_app_check_dom = some { numParams := 5, numResults := 1, rawBytes := spec_233.rawBytes } ∧
          Decode.decodeBody spec_233.rawBytes = some bodyDom ∧
          WasmTriple allKernelEnv (fun st => st = ⟨initLocals [argTy, domE, g0 10, UInt32.ofNat i, UInt32.ofNat start'], st2.globals, st2.mem, []⟩)
            bodyDom.instrs
            (FuncPost (fun st3 => ∃ ok : UInt32, ok ≠ 0 ∧ st3.stack = [ok] ∧
              ∃ A3 : ArenaValid st3.mem st3.globals env [], ArenaMono AP A3 ∧
              InvI (i + 1) start' (st3.mem.read32 (exprAddr piTy + 12)) st3.globals st3.mem))))
    (mI.read32 (exprAddr curTy) = 6 → AfterPi start curTy gI mI) ∧
    (mI.read32 (exprAddr curTy) ≠ 6 →
      (start = i →
        WasmTriple allKernelEnv (fun st => st = ⟨initLocals [curTy], gI, mI, []⟩) whnfInstrs
          (FuncPost (fun stW => ∃ piTy : UInt32, stW.stack = [piTy] ∧ AfterPi i piTy stW.globals stW.mem))) ∧
      (start < i →
        ∃ bodyInst : FuncBody, allKernelEnv FuncId.r2_inst_rev_closed = some { numParams := 4, numResults := 1, rawBytes := spec_132.rawBytes } ∧
        Decode.decodeBody spec_132.rawBytes = some bodyInst ∧
        WasmTriple allKernelEnv (fun st => st = ⟨initLocals [curTy, g0 10 + UInt32.ofNat start <<< 2, UInt32.ofNat (i - start), 0], gI, mI, []⟩)
          bodyInst.instrs
          (FuncPost (fun stR => ∃ instTy : UInt32, stR.stack = [instTy] ∧
            WasmTriple allKernelEnv (fun st => st = ⟨initLocals [instTy], stR.globals, stR.mem, []⟩) whnfInstrs
              (FuncPost (fun stW => ∃ piTy : UInt32, stW.stack = [piTy] ∧ AfterPi i piTy stW.globals stW.mem)))))))


/-- Helper WP for the post-`ForallE` arg-checking step inside `$chk_infer_app`. -/
theorem app_after_pi_wp {m g env} {n i start' : Nat} {g0 : Nat → UInt32} {nodeAt0 piTy : UInt32}
    {gP : Nat → UInt32} {mP : ByteMem} {locP : Nat → UInt32}
    {AI : ArenaValid m g env []}
    {InvI : Nat → Nat → UInt32 → (Nat → UInt32) → ByteMem → Prop}
    (hnLt : n < 2 ^ 20) (hiLt : i < n) (_hst' : start' ≤ i)
    (_hSpLo : 0x3B000000 ≤ (g0 10).toNat) (hSpHi : (g0 10).toNat + n * 4 ≤ 1006632944)
    (hAP : ∃ AP : ArenaValid mP gP env [], ArenaMono AI AP ∧ AP.exprValid piTy ∧
      mP.read32 (exprAddr piTy) = 6 ∧ gP 41 = 0 ∧
      let argE := mP.read32 (g0 10 + UInt32.ofNat i <<< 2); let domE := mP.read32 (exprAddr piTy + 8)
      AP.exprValid argE ∧ mP.read32 (exprAddr argE) ≠ 4 ∧ mP.read32 (exprAddr argE) ≠ 5 ∧
      ∃ bodyI : FuncBody, Decode.decodeBody rawBody_infer_type = some bodyI ∧
      WasmTriple allKernelEnv (fun st => st = ⟨initLocals [argE], gP, mP, []⟩) bodyI.instrs
        (FuncPost (fun st2 => ∃ argTy : UInt32, argTy ≠ 0 ∧ st2.stack = [argTy] ∧
          ∃ bodyDom : FuncBody, allKernelEnv FuncId.chk_app_check_dom = some { numParams := 5, numResults := 1, rawBytes := spec_233.rawBytes } ∧
          Decode.decodeBody spec_233.rawBytes = some bodyDom ∧
          WasmTriple allKernelEnv (fun st => st = ⟨initLocals [argTy, domE, g0 10, UInt32.ofNat i, UInt32.ofNat start'], st2.globals, st2.mem, []⟩)
            bodyDom.instrs
            (FuncPost (fun st3 => ∃ ok : UInt32, ok ≠ 0 ∧ st3.stack = [ok] ∧
              ∃ A3 : ArenaValid st3.mem st3.globals env [], ArenaMono AP A3 ∧
              InvI (i + 1) start' (st3.mem.read32 (exprAddr piTy + 12)) st3.globals st3.mem)))))
    (hp0 : locP 0 = nodeAt0) (hp1 : locP 1 = g0 10) (hp2 : locP 2 = g0 10)
    (hp4 : locP 4 = UInt32.ofNat n) (hp5 : locP 5 = UInt32.ofNat i)
    (hp6 : locP 6 = UInt32.ofNat start') (hp10 : locP 10 = piTy) :
    WasmWP allKernelEnv
      [.globalGet 41, .ifElse .empty [.localGet 10, .call FuncId.chk_expr_c, .localSet 10, .localGet 5, .i32Const 1, .i32Add, .localSet 5, .br 1] [],
       .localGet 10, .call FuncId.chk_expr_b, .localSet 11,
       .localGet 2, .localGet 5, .i32Const 2, .i32Shl, .i32Add, .i32Load 2 0, .localSet 12,
       .localGet 12, .call FuncId.chk_expr_tag, .i32Const 4, .i32Eq,
       .ifElse .empty [.localGet 12, .call FuncId.chk_infer_cache_lookup, .localSet 13, .localGet 13, .i32Eqz,
         .ifElse .empty [.globalGet 10, .localSet 17, .localGet 17, .i32Const 28, .i32Add, .i32Const 1006632944, .i32GtU,
           .ifElse .empty [.localGet 1, .globalSet 10, .i32Const 13, .localGet 12, .i32Const 0, .call FuncId.set_error, .i32Const 0, .ret] [],
           .localGet 17, .localGet 0, .i32Store 2 0, .localGet 17, .localGet 2, .i32Store 2 4, .localGet 17, .localGet 4, .i32Store 2 8,
           .localGet 17, .localGet 5, .i32Store 2 12, .localGet 17, .localGet 6, .i32Store 2 16, .localGet 17, .localGet 10, .i32Store 2 20,
           .localGet 17, .localGet 11, .i32Store 2 24, .localGet 17, .i32Const 28, .i32Add, .globalSet 10, .localGet 12, .localSet 0, .br 3] []]
         [.localGet 12, .call FuncId.chk_expr_tag, .i32Const 5, .i32Eq, .localGet 11, .call FuncId.chk_expr_tag, .i32Const 6, .i32Eq, .i32And,
          .ifElse .empty [.localGet 12, .call FuncId.chk_infer_cache_lookup, .localSet 13, .localGet 13, .i32Eqz,
            .ifElse .empty [.localGet 5, .localGet 6, .i32GtU, .localGet 11, .call FuncId.chk_expr_loose_bvar, .i32Const 0, .i32GtU, .i32And,
              .ifElse .empty [.localGet 11, .localGet 2, .localGet 6, .i32Const 2, .i32Shl, .i32Add, .localGet 5, .localGet 6, .i32Sub, .i32Const 0, .call FuncId.r2_inst_rev_closed, .localSet 11] [],
              .localGet 12, .localGet 11, .call FuncId.chk_check_type, .i32Eqz, .ifElse .empty [.localGet 1, .globalSet 10, .i32Const 0, .ret] [],
              .globalGet 11, .localSet 15, .localGet 10, .call FuncId.chk_expr_c, .localSet 10, .localGet 5, .i32Const 1, .i32Add, .localSet 5, .br 3] []]
            [.localGet 12, .call FuncId.infer_type, .localSet 13, .localGet 13, .i32Eqz, .ifElse .empty [.localGet 1, .globalSet 10, .i32Const 0, .ret] [],
             .globalGet 11, .localSet 15]],
       .localGet 13, .localGet 11, .localGet 2, .localGet 5, .localGet 6, .call FuncId.chk_app_check_dom, .i32Eqz,
       .ifElse .empty [.localGet 1, .globalSet 10, .i32Const 0, .ret] [],
       .localGet 10, .call FuncId.chk_expr_c, .localSet 10, .localGet 5, .i32Const 1, .i32Add, .localSet 5, .br 0]
      ⟨locP, gP, mP, []⟩
      (fun c s' => match c with
        | .br 0 =>
          (s'.stack = [] ∧ s'.locals 0 = nodeAt0 ∧ s'.locals 1 = g0 10 ∧ s'.locals 2 = g0 10 ∧
           s'.locals 4 = UInt32.ofNat n ∧ s'.locals 5 = UInt32.ofNat (i + 1) ∧
           s'.locals 6 = UInt32.ofNat start' ∧ InvI (i + 1) start' (s'.locals 10) s'.globals s'.mem) ∧
          n - (s'.locals 5).toNat < n - i
        | _ => False) := by
  have hsub := subVertical_allKernelEnv
  have h206 : allKernelEnv FuncId.chk_expr_tag = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_tag } := hsub.get (by decide) rfl
  have h208 : allKernelEnv FuncId.chk_expr_b = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_b } := hsub.get (by decide) rfl
  have h209 : allKernelEnv FuncId.chk_expr_c = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_c } := hsub.get (by decide) rfl
  have h244 : allKernelEnv FuncId.infer_type = some { numParams := 1, numResults := 1, rawBytes := rawBody_infer_type } := hsub.get (by decide) rfl
  have hms : Kernel.memSizeBytes = 2147483648 := rfl
  have h2s : (2 : UInt32) &&& 31 = 2 := by decide
  have hiNat : (UInt32.ofNat i).toNat = i := by change i % 2 ^ 32 = i; exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨AP, _, hpiV, hpiTag, hgP41, hargV, hargNe4, hargNe5, bodyI', hdecI', hTrArg⟩ := hAP
  apply wp_globalGet; rw [hgP41]; apply wp_ifElse_false (by decide); apply wp_nil
  apply wp_localGet; rw [hp10]
  refine wp_call h208 decode_chk_expr_b (by rfl) (chk_expr_field_triple' AP hpiV 8 ⟨rfl, by decide⟩ _ rfl) ?_
  rintro stB ⟨hstkB, hgB, hmB⟩; rw [hgB, hmB]; refine ⟨[mP.read32 (exprAddr piTy + 8)], by rw [hstkB]; rfl, ?_⟩
  apply wp_localSet; apply wp_localGet; apply wp_localGet; apply wp_i32Const; apply wp_i32Shl; apply wp_i32Add
  simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hp2, hp5, h2s]
  have hiShl : (UInt32.ofNat i <<< 2).toNat = i * 4 := by
    rw [UInt32.toNat_shiftLeft, hiNat]; have h2 : (2 : UInt32).toNat % 32 = 2 := (by decide); rw [h2, Nat.shiftLeft_eq]; omega
  apply wp_i32Load0 (by rw [UInt32.toNat_add, hiShl, Nat.mod_eq_of_lt (by omega)]; have := AP.mem_size; omega)
  apply wp_localSet; apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
  refine wp_call h206 decode_chk_expr_tag (by rfl) (chk_expr_field_triple' AP hargV 0 ⟨rfl, by decide⟩ _ rfl) ?_
  rintro stAT ⟨hstkAT, hgAT, hmAT⟩; rw [hgAT, hmAT]; refine ⟨[mP.read32 (exprAddr (mP.read32 (g0 10 + UInt32.ofNat i <<< 2)) + 0)], by rw [hstkAT]; rfl, ?_⟩
  apply wp_i32Const; apply wp_i32Eq
  apply wp_ifElse_false (by simp only [UInt32.add_zero]; rw [beq_false_of_ne hargNe4]; decide)
  apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
  refine wp_call h206 decode_chk_expr_tag (by rfl) (chk_expr_field_triple' AP hargV 0 ⟨rfl, by decide⟩ _ rfl) ?_
  rintro stAT2 ⟨hstkAT2, hgAT2, hmAT2⟩; rw [hgAT2, hmAT2]; refine ⟨[mP.read32 (exprAddr (mP.read32 (g0 10 + UInt32.ofNat i <<< 2)) + 0)], by rw [hstkAT2]; rfl, ?_⟩
  apply wp_i32Const; apply wp_i32Eq
  have hdomV : AP.exprValid (mP.read32 (exprAddr piTy + 8)) := by
    have hs := AP.expr_node_spec piTy hpiV; cases hd : AP.denoteExpr piTy <;> rw [hd] at hs
    case forallE _ _ _ _ => exact hs.2.2.1
    all_goals exact absurd hs.1 (by rw [hpiTag]; decide)
  apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  refine wp_call h206 decode_chk_expr_tag (by rfl) (chk_expr_field_triple' AP hdomV 0 ⟨rfl, by decide⟩ _ rfl) ?_
  rintro stDT ⟨hstkDT, hgDT, hmDT⟩; rw [hgDT, hmDT]; refine ⟨[mP.read32 (exprAddr (mP.read32 (exprAddr piTy + 8)) + 0)], by rw [hstkDT]; rfl, ?_⟩
  apply wp_i32Const; apply wp_i32Eq; apply wp_i32And
  apply wp_ifElse_false (by simp only [UInt32.add_zero]; rw [beq_false_of_ne hargNe5]; simp [boolToU32])
  apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
  refine wp_call h244 hdecI' (by rfl) (hTrArg _ rfl) ?_
  rintro st2 ⟨argTy, hargTy0, hstk2, bodyDom, h233, hdecDom, hTrDom⟩; refine ⟨[argTy], by rw [hstk2]; rfl, ?_⟩
  apply wp_localSet; apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]; apply wp_i32Eqz
  apply wp_ifElse_false (by simp [beq_false_of_ne hargTy0, boolToU32]); apply wp_nil
  apply wp_globalGet; apply wp_localSet; apply wp_nil; apply wp_nil
  apply wp_localGet; apply wp_localGet; apply wp_localGet; apply wp_localGet; apply wp_localGet
  simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hp2, hp5, hp6]
  refine wp_call h233 hdecDom (by rfl) (hTrDom _ rfl) ?_
  rintro st3 ⟨ok, hok0, hstk3, A3, hMono3, hInvNext⟩; refine ⟨[ok], by rw [hstk3]; rfl, ?_⟩
  apply wp_i32Eqz; apply wp_ifElse_false (by simp [beq_false_of_ne hok0, boolToU32]); apply wp_nil
  apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hp10]
  refine wp_call h209 decode_chk_expr_c (by rfl) (chk_expr_field_triple' A3 (hMono3.1 piTy hpiV).1 12 ⟨rfl, by decide⟩ _ rfl) ?_
  rintro stC ⟨hstkC, hgC, hmC⟩; rw [hgC, hmC]; refine ⟨[st3.mem.read32 (exprAddr piTy + 12)], by rw [hstkC]; rfl, ?_⟩
  apply wp_localSet; apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hp5]
  apply wp_i32Const; apply wp_i32Add; apply wp_localSet; apply wp_br
  have hip1 : UInt32.ofNat i + 1 = UInt32.ofNat (i + 1) := by
    apply u32_eq_of_toNat; rw [UInt32.toNat_add, hiNat]; have : (1 : UInt32).toNat = 1 := rfl; rw [this]; rfl
  have hip1Nat : (UInt32.ofNat (i + 1)).toNat = i + 1 := by change (i + 1) % 2 ^ 32 = i + 1; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨⟨rfl, by simp [setAt, hp0], by simp [setAt, hp1], by simp [setAt, hp2], by simp [setAt, hp4],
    by simp only [setAt, beq_self_eq_true, ↓reduceIte, hip1],
    by simp [setAt, hp6], by simpa [setAt] using hInvNext⟩, ?_⟩
  simp only [setAt, beq_self_eq_true, ↓reduceIte, hip1, hip1Nat]; omega

/-- Helper WP for the `$chk_infer_app` cache-put + return epilogue. -/
theorem app_tail_return_wp {m g env} {l2 e2 l3 e3 dRem : Nat} (S : CompleteState m g env)
    {nodeAt0 resTy : UInt32} {g4 : Nat → UInt32} {m4 : ByteMem} {loc4 : Nat → UInt32}
    (hres0 : resTy ≠ 0) (B2 : ArenaBudget m4 g4 l2 e2 dRem)
    (hS2 : ∃ S2 : CompleteState m4 g4 env, ArenaMono S.f3.arena S2.f3.arena ∧ S2.f3.arena.exprValid resTy ∧
      Spec.HasType env [] (S.f3.arena.denoteExpr nodeAt0) (S2.f3.arena.denoteExpr resTy) ∧
      WasmTriple allKernelEnv (fun st => st = ⟨initLocals [nodeAt0, 0, resTy], setAt g4 10 (g 10), m4, []⟩)
        chkInferCachePutInstrs
        (FuncPost (fun st5 => st5.stack = [] ∧ st5.globals = setAt g4 10 (g 10) ∧
          ArenaBudget st5.mem st5.globals l3 e3 dRem ∧
          ∃ S3 : CompleteState st5.mem st5.globals env, ArenaMono S2.f3.arena S3.f3.arena)))
    (hl0' : loc4 0 = nodeAt0) (hl1' : loc4 1 = g 10) (hl2' : loc4 2 = g 10) (hl10' : loc4 10 = resTy) :
    WasmWP allKernelEnv
      [.localGet 2, .globalSet 10, .localGet 0, .call FuncId.r2_ctx_for, .localSet 14,
       .localGet 0, .localGet 14, .localGet 10, .call FuncId.chk_infer_cache_put,
       .globalGet 10, .localGet 1, .i32Eq, .ifElse .empty [.localGet 10, .ret] []]
      ⟨loc4, g4, m4, []⟩
      (fun c st' => c = .ret ∧ ∃ ty : UInt32, ty ≠ 0 ∧ st'.stack = [ty] ∧
        ArenaBudget st'.mem st'.globals l3 e3 dRem ∧
        ∃ S' : CompleteState st'.mem st'.globals env,
          ArenaMono S.f3.arena S'.f3.arena ∧ S'.f3.arena.exprValid ty ∧
          Spec.HasType env [] (S.f3.arena.denoteExpr nodeAt0) (S'.f3.arena.denoteExpr ty)) := by
  have hsub := subVertical_allKernelEnv
  have h121 : allKernelEnv FuncId.r2_ctx_for = some { numParams := 1, numResults := 1, rawBytes := rawBody_r2_ctx_for } := hsub.get (by decide) rfl
  have h231 : allKernelEnv FuncId.chk_infer_cache_put = some { numParams := 3, numResults := 0, rawBytes := rawBody_chk_infer_cache_put } := hsub.get (by decide) rfl
  obtain ⟨S2, hMono2, hresV2, hTyp2, hTrPut⟩ := hS2
  apply wp_localGet; rw [hl2']; apply wp_globalSet; apply wp_localGet; rw [hl0']
  refine wp_call h121 decode_r2_ctx_for (by rfl) (r2_ctx_for_empty_triple nodeAt0 (by simp [setAt, B2.lctxEmpty]) _ rfl) ?_
  rintro stCF ⟨hstkCF, hgCF, hmCF⟩; rw [hgCF, hmCF]; refine ⟨[0], by rw [hstkCF]; rfl, ?_⟩
  apply wp_localSet; apply wp_localGet; apply wp_localGet; apply wp_localGet
  simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl0', hl10']
  refine wp_call h231 decode_chk_infer_cache_put (by rfl) (hTrPut _ rfl) ?_
  rintro ⟨loc5, g5, m5, stk5⟩ ⟨_, hg5, B3, S3, hMono3⟩; dsimp only at hg5 B3 S3 hMono3 ⊢; subst hg5
  refine ⟨[], by simp [takeResults], ?_⟩
  apply wp_globalGet; apply wp_localGet; simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl1']
  apply wp_i32Eq; apply wp_ifElse_true (by simp [boolToU32])
  apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl10']; apply wp_ret
  obtain ⟨hresV3, hresD3⟩ := hMono3.1 resTy hresV2
  exact ⟨trivial, resTy, hres0, rfl, B3, S3, hMono2.trans hMono3, hresV3, by rw [hresD3]; exact hTyp2⟩

end Proofs.Completeness
