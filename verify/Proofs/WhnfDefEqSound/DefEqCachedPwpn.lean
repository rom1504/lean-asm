import Proofs.WhnfDefEqSound.PwpnRules

/-!
  `Proofs.WhnfDefEqSound.DefEqCachedPwpn` — Wave 27 Track A3:
  Fuel-Indexed `PWPn` Soundness of Real 506-byte **`$r2_is_def_eq_cached`** (`spec_205`)
  over `PWPn` and `KnotFrame` directly on `Generated.All.allKernelEnv`.

  Discharges ALL non-recursive cache/context/stat helpers directly from `allKernelEnv` bytecode:
  - `$stat_inc` (`spec_7`, at stat counters 28 & 32)
  - `$cache_epoch_valid` (`spec_13`) & `$cache_epoch_for` (`spec_12`)
  - `$r2_ctx_for2` (`spec_122`, read-only via `instrsReadOnly`)
  - `$r2_is_redex_root` (`spec_116`, read-only via `instrsReadOnly`)
  leaving ONLY `FuelDefEqCoreSound env Inv n` (from `CoreDttKnotState`) and `NbeTryDefEqPwpn`!
-/

namespace Proofs.WhnfDefEqSound

open Wasm Wasm.Hoare Kernel Spec Generated.All Generated.Vertical Generated.Decoded
open Proofs.VerticalCore Proofs.VerticalLeaf Proofs.DeclAlloc Proofs.VerticalF2 Proofs.SubstRec Proofs.VerticalF3
open Proofs.CoreDttSound
open Proofs.InferAppBinder (ArenaMono)

-- =============================================================================
-- 1. Knot Invariant Ops & NbE Hook Specification for `PWPn`
-- =============================================================================

/-- Default `KnotInv` carrying the 2-way DefEq cache validity and `[56, 60)` budget disjointness. -/
def DefEqCacheKnotInv (env : VEnv) : KnotInv env :=
  fun {_ _ _} A => DefEqCacheInv A

/-- Minimal invariant-preservation obligations for lifting `$r2_is_def_eq_cached` (`spec_205`)
    into `PWPn` over an arbitrary `Inv : KnotInv env`. Satisfied with zero axioms by
    `DefEqCacheKnotInv env` (`defEqCacheKnotInv_ops`). -/
structure DefEqCachedInvOps (env : VEnv) (Inv : KnotInv env) : Prop where
  hDefEq : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → DefEqCacheInv A
  hStatInc : ∀ {m m' g lctx} (A : ArenaValid m g env lctx) (A' : ArenaValid m' g env lctx),
    Inv A → KnotFrame A A' → A'.exprValid = A.exprValid → A'.denoteExpr = A.denoteExpr →
    m'.sizeBytes = m.sizeBytes → (∀ x : UInt32, 0x2C ≤ x.toNat → m'.read8 x = m.read8 x) → Inv A'
  hBudget56 : ∀ {m m' g g' lctx} (A : ArenaValid m g env lctx), Inv A →
    m'.sizeBytes = m.sizeBytes →
    (∀ x : UInt32, ¬ (56 ≤ x.toNat ∧ x.toNat < 60) → m'.read8 x = m.read8 x) →
    (∀ i : Nat, i ≠ 37 → g' i = g i) →
    ∃ A' : ArenaValid m' g' env lctx, KnotFrame A A' ∧ Inv A' ∧ A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr
  hCacheRegion : ∀ {m m' g lctx} (A : ArenaValid m g env lctx) (A' : ArenaValid m' g env lctx),
    Inv A → KnotFrame A A' → DefEqCacheValid A' →
    A'.exprValid = A.exprValid → A'.denoteExpr = A.denoteExpr →
    m'.sizeBytes = m.sizeBytes → (∀ x : UInt32, ¬ DefEqCacheRegion x.toNat → m'.read8 x = m.read8 x) → Inv A'

/-- Explicit fuel-indexed `PWPn` contract for the indirect NbE hook (`call_indirect 0 0`). -/
def NbeTryDefEqPwpn (env : VEnv) (Inv : KnotInv env) (n : Nat) : Prop :=
  ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A →
    ∀ {e1 e2 : UInt32} (_ : A.exprValid e1) (_ : A.exprValid e2) {locs rest is Q},
      (∀ m' g' (A' : ArenaValid m' g' env lctx) r, KnotFrame A A' → Inv A' →
        (toInt32 r ≥ 0 → r ≠ 0 → Spec.IsDefEq env lctx (A.denoteExpr e1) (A.denoteExpr e2)) →
        PWPn allKernelEnv n is ⟨locs, g', m', r :: rest⟩ Q) →
      PWPn allKernelEnv n (.callIndirect 0 0 :: is) ⟨locs, g, m, 0 :: e2 :: e1 :: rest⟩ Q

/-- Zero-axiom satisfiability of `DefEqCachedInvOps` for `DefEqCacheKnotInv env`. -/
theorem defEqCacheKnotInv_ops (env : VEnv) : DefEqCachedInvOps env (DefEqCacheKnotInv env) where
  hDefEq _ h := h
  hStatInc A A' hI _ hEV hDE _ hge :=
    ⟨defEqCacheValid_of_disjoint_mod hI.1 A' hEV hDE rfl rfl (fun x hx => hge x (by unfold DefEqCacheRegion at hx; omega)),
     budget56Disjoint_of_agree_pwpn hI.2 A' hEV rfl (fun a h1 _ => (hge a (by omega)).symm)⟩
  hBudget56 A hI hsz hmem hglob := by
    let A' := ArenaValid.of_budget56_g37_mod A hI.2 hsz hmem hglob
    have hF : KnotFrame A A' := by
      refine ⟨ArenaMono.refl A, hsz, hglob 5 (by decide), hglob 6 (by decide), hglob 10 (by decide),
        hglob 40 (by decide), hglob 41 (by decide), fun x hx _ => (hmem x (by omega)).symm,
        fun x hx _ => (hmem x (by omega)).symm, fun x hx _ => (hmem x (by omega)).symm, fun hAux e he nm ls hde => ?_⟩
      have hlt := A.expr_valid_lt e he; have hea := exprAddr_toNat e hlt
      have hr32 : ∀ c : UInt32, 60 ≤ c.toNat → c.toNat + 4 ≤ 2 ^ 32 → _ = _ := fun c hc hnw =>
        ByteMem.read32_eq_of_read8_eq (hmem c (by omega))
          (hmem (c + 1) (by rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl]; omega))
          (hmem (c + 2) (by rw [UInt32.toNat_add, show (2 : UInt32).toNat = 2 from rfl]; omega))
          (hmem (c + 3) (by rw [UInt32.toNat_add, show (3 : UInt32).toNat = 3 from rfl]; omega))
      have h8 : (exprAddr e + 8).toNat = (exprAddr e).toNat + 8 := by
        rw [UInt32.toNat_add, show (8 : UInt32).toNat = 8 from rfl]; unfold exprMaxEntries at hlt; omega
      have h12 : (exprAddr e + 12).toNat = (exprAddr e).toNat + 12 := by
        rw [UInt32.toNat_add, show (12 : UInt32).toNat = 12 from rfl]; unfold exprMaxEntries at hlt; omega
      rw [hr32 (exprAddr e + 8) (by omega) (by unfold exprMaxEntries at hlt; omega),
          hr32 (exprAddr e + 12) (by omega) (by unfold exprMaxEntries at hlt; omega)]
      exact hAux e he nm ls hde
    refine ⟨A', hF, ⟨defEqCacheValid_of_disjoint_mod hI.1 A' rfl rfl (hglob 11 (by decide)) (hglob 12 (by decide))
      (fun x hx => hmem x (by unfold DefEqCacheRegion at hx; omega)),
      budget56Disjoint_of_agree_pwpn hI.2 A' rfl (hglob 40 (by decide)) (fun a h1 _ => (hmem a (by omega)).symm)⟩, rfl, rfl⟩
  hCacheRegion A A' hI _ hC' hEV _ _ hdisj :=
    ⟨hC', budget56Disjoint_of_agree_pwpn hI.2 A' hEV rfl (fun a _ h2 => (hdisj a (by unfold DefEqCacheRegion; omega)).symm)⟩

-- =============================================================================
-- 2. Small Arithmetic / Cache Helpers
-- =============================================================================

private theorem cache_hit_and5_pwpn {b1 b2 b3 b4 b5 : Bool}
    (h : (((boolToU32 b1 &&& boolToU32 b2) &&& (boolToU32 b3 &&& (boolToU32 b4 &&& boolToU32 b5))) != 0) = true) :
    b1 = true ∧ b2 = true ∧ b3 = true ∧ b4 = true ∧ b5 = true := by
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> simp [boolToU32] at h ⊢

private theorem setIdx_lt_4096 (x : UInt32) : (x &&& 4095).toNat < 4096 := by
  have : (x &&& 4095).toNat ≤ (4095 : UInt32).toNat := by
    simpa [UInt32.toNat_and] using Nat.and_le_right (n := x.toNat) (m := (4095 : UInt32).toNat)
  have h4095 : (4095 : UInt32).toNat = 4095 := rfl; omega

private theorem effAddr_eq_pwpn {b off ea : UInt32} (h : effectiveAddr b off = some ea) : ea = b + off := by
  unfold effectiveAddr at h; split at h <;> cases h; exact UInt32.add_comm _ _

private theorem packed_ne0_res_ne0 (ep res : UInt32) (h : (((ep <<< 2) ||| (res + 1)) &&& 3) - 1 ≠ 0) : res ≠ 0 := by
  intro h0; subst h0; apply h
  have h1 : (((ep <<< 2) ||| (0 + 1)) &&& 3).toNat = 1 := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [UInt32.zero_add, UInt32.toNat_and, UInt32.toNat_or, UInt32.toNat_shiftLeft,
      Nat.testBit_and, Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, show (2 : UInt32).toNat % 32 = 2 by decide]
    match i with
    | 0 => simp [show (3 : UInt32).toNat = 3 from rfl, show (1 : UInt32).toNat = 1 from rfl]
    | 1 => simp [show (3 : UInt32).toNat = 3 from rfl, show (1 : UInt32).toNat = 1 from rfl, show ¬ (2 ≤ 1) by decide]; decide
    | n + 2 =>
      have h3 : (3 : UInt32).toNat = 3 := rfl; rw [h3]
      have h4 : 4 ≤ 2 ^ (n + 2) := Nat.pow_le_pow_right (n := 2) (by decide) (show 2 ≤ n + 2 by omega)
      simp [Nat.testBit_lt_two_pow (show 3 < 2 ^ (n + 2) by omega), Nat.testBit_lt_two_pow (show 1 < 2 ^ (n + 2) by omega)]
  have h2 : (((ep <<< 2) ||| (0 + 1)) &&& 3) = 1 := UInt32.toNat_inj.mp h1; rw [h2]; rfl

private theorem defEqPost_of_single {env Inv m g lctx} {A : ArenaValid m g env lctx} {e1 e2 r : UInt32}
    {m' : ByteMem} {g' : Nat → UInt32} {locs : Nat → UInt32} {c : Control}
    (A' : ArenaValid m' g' env lctx) (hF : KnotFrame A A') (hInv : Inv A')
    (hDeq : r ≠ 0 → Spec.IsDefEq env lctx (A.denoteExpr e1) (A.denoteExpr e2)) :
    DefEqPost Inv A e1 e2 c ⟨locs, g', m', [r]⟩ := by
  intro _ r' htk; simp only [takeResults, Option.some.injEq, List.cons.injEq, and_true] at htk; subst htk
  exact ⟨A', hF, hInv, hDeq⟩

-- =============================================================================
-- 3. Flagship Theorem: `r2_is_def_eq_cached_pwpn` & `step_defEqCached_of_pwpn`
-- =============================================================================

/-- **Flagship Fuel-Indexed `PWPn` Theorem (`r2_is_def_eq_cached_pwpn`)**:
    Proves `FuelDefEqCachedSound env Inv (n + 1)` directly on real 506-byte
    `Generated.Decoded.body_r2_is_def_eq_cached` (`spec_205`) and `Generated.All.allKernelEnv`,
    taking ONLY `FuelDefEqCoreSound env Inv n` and `NbeTryDefEqPwpn env Inv n`.
    All cache/stat/context helpers (`$stat_inc`, `$r2_ctx_for2`, `$r2_is_redex_root`,
    `$cache_epoch_valid`, `$cache_epoch_for`) are discharged directly from `allKernelEnv` bytecode! -/
theorem r2_is_def_eq_cached_pwpn {env : VEnv} {Inv : KnotInv env} {n : Nat}
    (ops : DefEqCachedInvOps env Inv)
    (hCore : FuelDefEqCoreSound env Inv n)
    (hNbe : NbeTryDefEqPwpn env Inv n) :
    FuelDefEqCachedSound env Inv (n + 1) := by
  intro m g lctx A hI e1 e2 isType h1V h2V
  dsimp only [body_r2_is_def_eq_cached]
  apply pwpn_i32Const_step
  refine pwpn_call_stat_inc_knotFrame A (by decide) fun m1 A1 hF1 hEV1 hDE1 hsz1 hge1 => ?_
  have hI1 : Inv A1 := ops.hStatInc A A1 hI hF1 hEV1 hDE1 hsz1 hge1
  have hAfterBudget : ∀ {mB} (AB : ArenaValid mB g env lctx), KnotFrame A AB → Inv AB → ∀ (lB : Nat → UInt32),
      lB 0 = e1 → lB 1 = e2 → lB 2 = isType →
      PWPn allKernelEnv n (body_r2_is_def_eq_cached.instrs.drop 7) ⟨lB, g, mB, []⟩ (DefEqPost Inv A e1 e2) := by
    intro mB AB hFB hIB lB hl0 hl1 hl2
    have ⟨h1VB, h1DB⟩ := hFB.1.1 e1 h1V; have ⟨h2VB, h2DB⟩ := hFB.1.1 e2 h2V
    have hAfterSwap : ∀ (a0 a1 : UInt32) (lS : Nat → UInt32),
        lS 0 = a0 → lS 1 = a1 → lS 2 = isType → AB.exprValid a0 → AB.exprValid a1 →
        (Spec.IsDefEq env lctx (AB.denoteExpr a0) (AB.denoteExpr a1) → Spec.IsDefEq env lctx (A.denoteExpr e1) (A.denoteExpr e2)) →
        PWPn allKernelEnv n (body_r2_is_def_eq_cached.instrs.drop 23) ⟨lS, g, mB, [a1, a0]⟩ (DefEqPost Inv A e1 e2) := by
      intro a0 a1 lS hs0 hs1 hs2 ha0V ha1V hcl; dsimp only [body_r2_is_def_eq_cached, List.drop]
      refine pwpn_call_r2_ctx_for2 fun ck => ?_
      apply pwpn_localSet; apply pwpn_globalGet; apply pwpn_localSet
      apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Mul
      apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Mul; apply pwpn_i32Xor
      apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Mul; apply pwpn_i32Xor; apply pwpn_localSet
      apply pwpn_localGet; apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32ShrU; apply pwpn_i32Xor
      apply pwpn_i32Const; apply pwpn_i32And; apply pwpn_localSet
      apply pwpn_i32Const; apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Shl; apply pwpn_i32Add; apply pwpn_localSet
      apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Add; apply pwpn_localSet
      let hHash : UInt32 := (a0 * 0x9E3779B1) ^^^ (a1 * 0x85EBCA6B) ^^^ (ck * 0xC2B2AE35)
      let setIdx : UInt32 := (hHash ^^^ (hHash >>> 16)) &&& 4095
      have hsetLt : setIdx.toNat < 4096 := setIdx_lt_4096 _
      have hsl0Eq : (0x37000000 : UInt32) + (setIdx <<< 5) = defEqSlotAddr setIdx 0 := by
        unfold defEqSlotAddr; have h0 : (0 : UInt32) <<< 4 = 0 := rfl; rw [h0, UInt32.add_zero]
      have hsl1Eq : (0x37000000 : UInt32) + (setIdx <<< 5) + 16 = defEqSlotAddr setIdx 1 := by
        unfold defEqSlotAddr; have h1 : (1 : UInt32) <<< 4 = 16 := rfl; rw [h1]
      have hHit : ∀ (way : UInt32) (hw : way.toNat < 2) (ea0 ea4 ea8 ea12 : UInt32),
          effectiveAddr (defEqSlotAddr setIdx way) 0 = some ea0 → effectiveAddr (defEqSlotAddr setIdx way) 4 = some ea4 →
          effectiveAddr (defEqSlotAddr setIdx way) 8 = some ea8 → effectiveAddr (defEqSlotAddr setIdx way) 12 = some ea12 →
          let pk := mB.read32 ea12
          (((boolToU32 (cacheEpochValid g (pk >>> 2)) &&& boolToU32 ((pk &&& 3) != 0)) &&&
            (boolToU32 (mB.read32 ea0 == a0) &&& (boolToU32 (mB.read32 ea4 == a1) &&& boolToU32 (mB.read32 ea8 == ck)))) != 0) = true →
          ((pk &&& 3) - 1 ≠ 0 → Spec.IsDefEq env lctx (A.denoteExpr e1) (A.denoteExpr e2)) := fun way hw ea0 ea4 ea8 ea12 h0 h4 _ h12 hcond hres => by
        have he0 : ea0 = defEqSlotAddr setIdx way := (effAddr_eq_pwpn h0).trans (UInt32.add_zero _)
        have he4 : ea4 = defEqSlotAddr setIdx way + 4 := effAddr_eq_pwpn h4
        have he12 : ea12 = defEqSlotAddr setIdx way + 12 := effAddr_eq_pwpn h12
        obtain ⟨hep, hne0, ha0E, ha1E, _⟩ := cache_hit_and5_pwpn hcond
        rw [he12] at hep hne0 hres; rw [he0] at ha0E; rw [he4] at ha1E
        have heq0 : mB.read32 (defEqSlotAddr setIdx way) = a0 := beq_iff_eq.mp ha0E
        have heq1 : mB.read32 (defEqSlotAddr setIdx way + 4) = a1 := beq_iff_eq.mp ha1E
        have hdeq := (ops.hDefEq AB hIB).1 setIdx way hsetLt hw hep (fun h0 => by rw [h0] at hne0; cases hne0) hres (heq0.symm ▸ ha0V) (heq1.symm ▸ ha1V)
        rw [heq0, heq1] at hdeq; exact hcl hdeq
      have hCheckWay : ∀ (locSlot : Nat) (hne9 : locSlot ≠ 9) (way : UInt32) (hw : way.toNat < 2) (lW : Nat → UInt32) (restIs : List Instr),
          lW 0 = a0 → lW 1 = a1 → lW 8 = ck → lW locSlot = defEqSlotAddr setIdx way →
          (∀ pk, PWPn allKernelEnv n restIs ⟨setAt lW 9 pk, g, mB, []⟩ (DefEqPost Inv A e1 e2)) →
          PWPn allKernelEnv n (.localGet locSlot :: .i32Load 2 12 :: .localSet 9 :: .localGet 9 :: .i32Const 2 :: .i32ShrU :: .call FuncId.cache_epoch_valid ::
            .localGet 9 :: .i32Const 3 :: .i32And :: .i32Const 0 :: .i32Ne :: .i32And :: .localGet locSlot :: .i32Load 2 0 :: .localGet 0 :: .i32Eq ::
            .localGet locSlot :: .i32Load 2 4 :: .localGet 1 :: .i32Eq :: .localGet locSlot :: .i32Load 2 8 :: .localGet 8 :: .i32Eq ::
            .i32And :: .i32And :: .i32And :: .ifElse .empty [.i32Const 32, .call FuncId.stat_inc, .localGet 9, .i32Const 3, .i32And, .i32Const 1, .i32Sub, .ret] [] :: restIs)
            ⟨lW, g, mB, []⟩ (DefEqPost Inv A e1 e2) := by
        intro locSlot hne9 way hw lW restIs hw0 hw1 hw8 hwS hMiss
        apply pwpn_localGet; apply pwpn_i32Load; intro ea12 hea12 _; apply pwpn_localSet
        apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32ShrU; refine pwpn_call_cache_epoch_valid ?_
        apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32And; apply pwpn_i32Const; apply pwpn_i32Ne; apply pwpn_i32And
        apply pwpn_localGet; apply pwpn_i32Load; intro ea0 hea0 _; apply pwpn_localGet; apply pwpn_i32Eq
        apply pwpn_localGet; apply pwpn_i32Load; intro ea4 hea4 _; apply pwpn_localGet; apply pwpn_i32Eq
        apply pwpn_localGet; apply pwpn_i32Load; intro ea8 hea8 _; apply pwpn_localGet; apply pwpn_i32Eq
        apply pwpn_i32And; apply pwpn_i32And; apply pwpn_i32And; apply pwpn_ifElse
        · intro hcond
          have hS9 : setAt lW 9 (mB.read32 ea12) locSlot = defEqSlotAddr setIdx way := by simp [setAt, beq_false_of_ne hne9, hwS]
          rw [hwS] at hea12; rw [hS9] at hea0 hea4 hea8
          rw [show setAt lW 9 (mB.read32 ea12) 0 = a0 by simp [setAt, hw0],
              show setAt lW 9 (mB.read32 ea12) 1 = a1 by simp [setAt, hw1],
              show setAt lW 9 (mB.read32 ea12) 8 = ck by simp [setAt, hw8],
              show setAt lW 9 (mB.read32 ea12) 9 = mB.read32 ea12 by simp [setAt]] at hcond
          apply pwpn_i32Const
          refine pwpn_call_stat_inc_knotFrame AB (by decide) fun mH AH hFH hEVH hDEH hszH hgeH => ?_
          apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32And; apply pwpn_i32Const; apply pwpn_i32Sub; apply pwpn_ret
          exact defEqPost_of_single AH (KnotFrame.trans hFB hFH) (ops.hStatInc AB AH hIB hFH hEVH hDEH hszH hgeH)
            (by simp only [setAt, beq_self_eq_true, ↓reduceIte]; exact hHit way hw ea0 ea4 ea8 ea12 hea0 hea4 hea8 hea12 hcond)
        · intro _; apply pwpn_nil; exact hMiss (mB.read32 ea12)
      refine hCheckWay 5 (by decide) 0 (by decide) _ _ (by simp [setAt, hs0]) (by simp [setAt, hs1]) (by simp [setAt]) (by simp [setAt, hs0, hs1]; exact hsl0Eq) fun _ => ?_
      refine hCheckWay 6 (by decide) 1 (by decide) _ _ (by simp [setAt, hs0]) (by simp [setAt, hs1]) (by simp [setAt]) (by simp [setAt, hs0, hs1]; exact hsl1Eq) fun _ => ?_
      have hAfterHook : ∀ {mK gK} (AK : ArenaValid mK gK env lctx), KnotFrame AB AK → Inv AK → ∀ (lK : Nat → UInt32) (r0 : UInt32),
          lK 0 = a0 → lK 1 = a1 → lK 2 = isType → lK 5 = defEqSlotAddr setIdx 0 → lK 6 = defEqSlotAddr setIdx 1 → lK 11 = r0 →
          (toInt32 r0 ≥ 0 → r0 ≠ 0 → Spec.IsDefEq env lctx (AK.denoteExpr a0) (AK.denoteExpr a1)) →
          PWPn allKernelEnv n (body_r2_is_def_eq_cached.instrs.drop 123) ⟨lK, gK, mK, []⟩ (DefEqPost Inv A e1 e2) := by
        intro mK gK AK hFK hIK lK r0 hk0 hk1 hk2 hk5 hk6 hk11 hr0; dsimp only [body_r2_is_def_eq_cached, List.drop]
        have hF0K := KnotFrame.trans hFB hFK; have ⟨ha0VK, ha0DK⟩ := hFK.1.1 a0 ha0V; have ⟨ha1VK, ha1DK⟩ := hFK.1.1 a1 ha1V
        have hAfterCore : ∀ {mC gC} (AC : ArenaValid mC gC env lctx), KnotFrame AK AC → Inv AC → ∀ (lC : Nat → UInt32) (res : UInt32),
            lC 0 = a0 → lC 1 = a1 → lC 5 = defEqSlotAddr setIdx 0 → lC 6 = defEqSlotAddr setIdx 1 → lC 11 = res →
            (res ≠ 0 → Spec.IsDefEq env lctx (AK.denoteExpr a0) (AK.denoteExpr a1)) →
            PWPn allKernelEnv n (body_r2_is_def_eq_cached.instrs.drop 127) ⟨lC, gC, mC, []⟩ (DefEqPost Inv A e1 e2) := by
          intro mC gC AC hFC hIC lC res hc0 hc1 hc5 hc6 hc11 hresSound; dsimp only [body_r2_is_def_eq_cached, List.drop]
          have hF0C := KnotFrame.trans hF0K hFC
          have hresEq : res ≠ 0 → Spec.IsDefEq env lctx (A.denoteExpr e1) (A.denoteExpr e2) := fun hnz => by
            have h := hresSound hnz; rw [ha0DK, ha1DK] at h; exact hcl h
          have ⟨ha0VC, ha0DC⟩ := hFC.1.1 a0 ha0VK; have ⟨ha1VC, ha1DC⟩ := hFC.1.1 a1 ha1VK
          apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Load; intro _ _ _; apply pwpn_i32Const; apply pwpn_i32Ne; apply pwpn_i32Or
          apply pwpn_localGet; apply pwpn_i32Eqz; apply pwpn_localGet; apply pwpn_localGet; rw [hc0, hc1]
          refine pwpn_call_r2_ctx_for2 fun _ => ?_
          apply pwpn_localGet; apply pwpn_i32Eq; apply pwpn_i32Or; apply pwpn_i32And; apply pwpn_ifElse
          · intro _; apply pwpn_localGet; apply pwpn_localGet; rw [hc0, hc1]
            refine pwpn_call_cache_epoch_for ?_
            apply pwpn_localSet; apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Shl
            apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Add; apply pwpn_i32Or; apply pwpn_localSet
            let ep := cacheEpochFor gC a0 a1; let pk := (ep <<< 2) ||| (res + 1)
            have hWrite4 : ∀ {mT} (AT : ArenaValid mT gC env lctx), KnotFrame AC AT → Inv AT → ∀ (way : UInt32), way.toNat < 2 → ∀ (lT : Nat → UInt32),
                lT 0 = a0 → lT 1 = a1 → lT 9 = pk → lT 10 = defEqSlotAddr setIdx way → lT 11 = res →
                PWPn allKernelEnv n [.localGet 10, .localGet 0, .i32Store 2 0, .localGet 10, .localGet 1, .i32Store 2 4, .localGet 10, .localGet 8, .i32Store 2 8, .localGet 10, .localGet 9, .i32Store 2 12]
                  ⟨lT, gC, mT, []⟩ (fun c st1 => match c with
                    | .normal | .br 0 => PWPn allKernelEnv n [.localGet 11] st1 (DefEqPost Inv A e1 e2)
                    | .br (d + 1) => DefEqPost Inv A e1 e2 (.br d) st1 | .ret => DefEqPost Inv A e1 e2 .ret st1) := by
              intro mT AT hFT hIT way hw lT ht0 ht1 ht9 ht10 ht11
              apply pwpn_localGet; apply pwpn_localGet; apply pwpn_i32Store; intro ea0 hea0 _ mS1 hmS1
              apply pwpn_localGet; apply pwpn_localGet; apply pwpn_i32Store; intro ea4 hea4 _ mS2 hmS2
              apply pwpn_localGet; apply pwpn_localGet; apply pwpn_i32Store; intro ea8 hea8 _ mS3 hmS3
              apply pwpn_localGet; apply pwpn_localGet; apply pwpn_i32Store; intro ea12 hea12 _ mS4 hmS4
              rw [ht10] at hea0 hea4 hea8 hea12; rw [ht0] at hmS1; rw [ht1] at hmS2; rw [ht9] at hmS4
              have h0e : ea0 = defEqSlotAddr setIdx way := (effAddr_eq_pwpn hea0).trans (UInt32.add_zero _)
              have h4e : ea4 = defEqSlotAddr setIdx way + 4 := effAddr_eq_pwpn hea4
              have h8e : ea8 = defEqSlotAddr setIdx way + 8 := effAddr_eq_pwpn hea8
              have h12e : ea12 = defEqSlotAddr setIdx way + 12 := effAddr_eq_pwpn hea12
              subst h0e h4e h8e h12e; have ⟨_, ha0DT⟩ := hFT.1.1 a0 ha0VC; have ⟨_, ha1DT⟩ := hFT.1.1 a1 ha1VC
              have hSoundPk : (pk &&& 3) ≠ 0 → (pk &&& 3) - 1 ≠ 0 → AT.exprValid a0 → AT.exprValid a1 → Spec.IsDefEq env lctx (AT.denoteExpr a0) (AT.denoteExpr a1) := fun _ hpk _ _ => by
                have h := hresSound (packed_ne0_res_ne0 ep res hpk); rw [ha0DT, ha1DT, ha0DC, ha1DC]; exact h
              obtain ⟨hsz4, hdisj4, hC4⟩ := defEqCache_write_slot_preserves AT (ops.hDefEq AT hIT).1 hsetLt hw hmS1 hmS2 hmS3 hmS4 hSoundPk
              let AS4 := ArenaValid.of_whnf_scratch_mod AT hsz4 (fun x hx => hdisj4 x (fun hc => hx (defEqCacheRegion_sub_scratch hc))) (fun _ _ _ _ _ => rfl)
              obtain ⟨hFS4, hEV4, hDE4⟩ := knotFrame_of_defEqCache_mod AT hsz4 hdisj4
              have hIS4 : Inv AS4 := ops.hCacheRegion AT AS4 hIT hFS4 (hC4 AS4 hEV4 hDE4) hEV4 hDE4 hsz4 hdisj4
              apply pwpn_nil; apply pwpn_localGet; apply pwpn_nil; rw [ht11]
              exact defEqPost_of_single AS4 (KnotFrame.trans hF0C (KnotFrame.trans hFT hFS4)) hIS4 hresEq
            apply pwpn_localGet; apply pwpn_i32Load; intro _ _ _; apply pwpn_i32Const; apply pwpn_i32ShrU
            refine pwpn_call_cache_epoch_valid ?_; apply pwpn_i32Eqz; apply pwpn_ifElse
            · intro _; apply pwpn_localGet; apply pwpn_localSet; apply pwpn_nil
              exact hWrite4 AC (KnotFrame.refl AC) hIC 0 (by decide) _ (by simp [setAt, hc0]) (by simp [setAt, hc1]) (by simp [setAt, hc11, pk, ep]) (by simp [setAt, hc5]) (by simp [setAt, hc11])
            · intro _; apply pwpn_localGet; apply pwpn_i32Load; intro _ _ _; apply pwpn_i32Const; apply pwpn_i32ShrU
              refine pwpn_call_cache_epoch_valid ?_; apply pwpn_i32Eqz; apply pwpn_ifElse
              · intro _; apply pwpn_localGet; apply pwpn_localSet; apply pwpn_nil; apply pwpn_nil
                exact hWrite4 AC (KnotFrame.refl AC) hIC 1 (by decide) _ (by simp [setAt, hc0]) (by simp [setAt, hc1]) (by simp [setAt, hc11, pk, ep]) (by simp [setAt, hc6]) (by simp [setAt, hc11])
              · intro _; apply pwpn_localGet; apply pwpn_localGet; apply pwpn_i64Load; intro eaL0 heaL0 _
                apply pwpn_i64Store; intro eaS0 heaS0 _ mC1 hmC1
                apply pwpn_localGet; apply pwpn_localGet; apply pwpn_i64Load; intro eaL8 heaL8 _
                apply pwpn_i64Store; intro eaS8 heaS8 _ mC2 hmC2; apply pwpn_localGet; apply pwpn_localSet; apply pwpn_nil; apply pwpn_nil
                simp only [setAt, show (5 == 9) = false from rfl, show (5 == 7) = false from rfl, show (6 == 9) = false from rfl, show (6 == 7) = false from rfl, hc5, hc6] at heaL0 heaS0 heaL8 heaS8
                have hL0 : eaL0 = defEqSlotAddr setIdx 0 := (effAddr_eq_pwpn heaL0).trans (UInt32.add_zero _)
                have hS0 : eaS0 = defEqSlotAddr setIdx 1 := (effAddr_eq_pwpn heaS0).trans (UInt32.add_zero _)
                have hL8 : eaL8 = defEqSlotAddr setIdx 0 + 8 := effAddr_eq_pwpn heaL8
                have hS8 : eaS8 = defEqSlotAddr setIdx 1 + 8 := effAddr_eq_pwpn heaS8; subst hL0 hS0 hL8 hS8
                obtain ⟨hszC, hdisjC, hCC⟩ := defEqCache_copy_slot_preserves AC (ops.hDefEq AC hIC).1 hsetLt hmC1 hmC2
                let AC2 := ArenaValid.of_whnf_scratch_mod AC hszC (fun x hx => hdisjC x (fun hc => hx (defEqCacheRegion_sub_scratch hc))) (fun _ _ _ _ _ => rfl)
                obtain ⟨hFC2, hEVC2, hDEC2⟩ := knotFrame_of_defEqCache_mod AC hszC hdisjC
                have hIC2 : Inv AC2 := ops.hCacheRegion AC AC2 hIC hFC2 (hCC AC2 hEVC2 hDEC2) hEVC2 hDEC2 hszC hdisjC
                exact hWrite4 AC2 hFC2 hIC2 0 (by decide) _ (by simp [setAt, hc0]) (by simp [setAt, hc1]) (by simp [setAt, hc11, pk, ep]) (by simp [setAt, hc5]) (by simp [setAt, hc11])
          · intro _; apply pwpn_nil; apply pwpn_localGet; apply pwpn_nil; rw [hc11]; exact defEqPost_of_single AC hF0C hIC hresEq
        apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32LtS; apply pwpn_ifElse
        · intro _; apply pwpn_globalGet; apply pwpn_i32Const; apply pwpn_i32Add; apply pwpn_globalSet
          obtain ⟨AInc, hFInc, hIInc, hEVInc, hDEInc⟩ := ops.hBudget56 (g' := setAt gK 37 (gK 37 + 1)) AK hIK rfl (fun _ _ => rfl) (fun i hi => by dsimp only [setAt]; rw [beq_false_of_ne hi]; rfl)
          apply pwpn_localGet; apply pwpn_localGet; apply pwpn_localGet; rw [hk0, hk1, hk2]
          refine pwpn_call_step_le allKernelEnv_satisfies_knotBytecodeEnv.h202 (fun _ => decode_r2_is_def_eq_core) rfl
            (hCore AInc hIInc a0 a1 isType (hEVInc.symm ▸ ha0VK) (hEVInc.symm ▸ ha1VK)) ?_
          intro cb stCore hcb hPost rv hrv
          cases hstkC : stCore.stack with
          | nil => rw [hstkC] at hrv; cases hrv
          | cons res _ =>
            rw [hstkC, show spec_202.numResults = 1 from rfl] at hrv; simp only [takeResults, Option.some.injEq] at hrv; subst hrv
            obtain ⟨ACore, hFCore, hICore, hresSound⟩ := hPost hcb res (by simp [hstkC, takeResults])
            apply pwpn_localSet; apply pwpn_globalGet; apply pwpn_i32Const; apply pwpn_i32Sub; apply pwpn_globalSet; apply pwpn_nil
            obtain ⟨ADec, hFDec, hIDec, _, _⟩ := ops.hBudget56 (g' := setAt stCore.globals 37 (stCore.globals 37 - 1)) ACore hICore rfl (fun _ _ => rfl) (fun i hi => by dsimp only [setAt]; rw [beq_false_of_ne hi]; rfl)
            exact hAfterCore ADec (KnotFrame.trans hFInc (KnotFrame.trans hFCore hFDec)) hIDec _ res
              (by simp [setAt, hk0]) (by simp [setAt, hk1]) (by simp [setAt, hk5]) (by simp [setAt, hk6]) (by simp [setAt])
              (fun hnz => by rw [← hDEInc]; exact hresSound hnz)
        · intro hltF; apply pwpn_nil; rw [hk11] at hltF
          have hge0 : toInt32 r0 ≥ 0 := by
            have h0 : toInt32 0 = 0 := rfl
            have hnot : ¬ (toInt32 r0 < toInt32 0) := fun h => by have hd : decide (toInt32 r0 < toInt32 0) = true := decide_eq_true h; simp [hd, boolToU32] at hltF
            omega
          exact hAfterCore AK (KnotFrame.refl AK) hIK lK r0 hk0 hk1 hk5 hk6 hk11 (hr0 hge0)
      apply pwpn_i32Const; apply pwpn_localSet; apply pwpn_localGet; apply pwpn_i32Eqz; apply pwpn_globalGet; apply pwpn_i32Eqz; apply pwpn_i32And; apply pwpn_ifElse
      · intro _; apply pwpn_localGet; refine pwpn_call_r2_is_redex_root fun _ => ?_
        apply pwpn_localGet; refine pwpn_call_r2_is_redex_root fun _ => ?_; apply pwpn_i32Or; apply pwpn_ifElse
        · intro _; apply pwpn_localGet; apply pwpn_localGet; apply pwpn_i32Const
          simp only [setAt, hs0, hs1, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
          refine hNbe AB hIB ha0V ha1V fun mN gN AN rN hFN hIN hrN => ?_
          apply pwpn_localSet; apply pwpn_nil; apply pwpn_nil
          exact hAfterHook AN hFN hIN _ rN (by simp [setAt, hs0]) (by simp [setAt, hs1]) (by simp [setAt, hs2])
            (by simp [setAt]; exact hsl0Eq) (by simp [setAt]; exact hsl1Eq) (by simp [setAt])
            (fun hge hnz => by rw [(hFN.1.1 a0 ha0V).2, (hFN.1.1 a1 ha1V).2]; exact hrN hge hnz)
        · intro _; apply pwpn_nil; apply pwpn_nil
          exact hAfterHook AB (KnotFrame.refl AB) hIB _ 0xFFFFFFFF (by simp [setAt, hs0]) (by simp [setAt, hs1]) (by simp [setAt, hs2])
            (by simp [setAt, hs0, hs1]; exact hsl0Eq) (by simp [setAt, hs0, hs1]; exact hsl1Eq) (by simp [setAt]) (fun hge => absurd hge (by decide))
      · intro _; apply pwpn_nil
        exact hAfterHook AB (KnotFrame.refl AB) hIB _ 0xFFFFFFFF (by simp [setAt, hs0]) (by simp [setAt, hs1]) (by simp [setAt, hs2])
          (by simp [setAt, hs0, hs1]; exact hsl0Eq) (by simp [setAt, hs0, hs1]; exact hsl1Eq) (by simp [setAt]) (fun hge => absurd hge (by decide))
    dsimp only [body_r2_is_def_eq_cached, List.drop]
    apply pwpn_localGet; apply pwpn_localGet; apply pwpn_i32Eq; apply pwpn_ifElse
    · intro heq; rw [hl0, hl1] at heq; apply pwpn_i32Const; apply pwpn_ret
      have hEq : e1 = e2 := beq_iff_eq.mp (by cases hb : (e1 == e2) <;> simp [hb, boolToU32] at heq ⊢)
      exact defEqPost_of_single AB hFB hIB (fun _ => by rw [hEq]; exact Spec.IsDefEq.refl _)
    · intro _; apply pwpn_nil; apply pwpn_localGet; apply pwpn_i32Eqz; apply pwpn_localGet; apply pwpn_i32Eqz; apply pwpn_i32Or; apply pwpn_ifElse
      · intro _; apply pwpn_i32Const; apply pwpn_ret; exact defEqPost_of_single AB hFB hIB (fun h => absurd rfl h)
      · intro _; apply pwpn_nil; apply pwpn_localGet; apply pwpn_localGet; apply pwpn_i32GtU; apply pwpn_ifElse
        · intro _; apply pwpn_localGet; apply pwpn_localSet; apply pwpn_localGet; apply pwpn_localSet; apply pwpn_localGet; apply pwpn_localSet
          apply pwpn_nil; apply pwpn_localGet; apply pwpn_localGet; simp only [setAt, hl0, hl1]
          exact hAfterSwap e2 e1 _ (by simp [setAt]) (by simp [setAt]) (by simp [setAt, hl2]) h2VB h1VB (fun h => by rw [h1DB, h2DB] at h; exact Spec.IsDefEq.symm h)
        · intro _; apply pwpn_nil; apply pwpn_localGet; apply pwpn_localGet; rw [hl0, hl1]
          exact hAfterSwap e1 e2 _ hl0 hl1 hl2 h1VB h2VB (fun h => by rw [h1DB, h2DB] at h; exact h)
  apply pwpn_i32Const; apply pwpn_i32Load; intro _ _ _; apply pwpn_localSet; apply pwpn_localGet; apply pwpn_ifElse
  · intro _; apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32LeU; apply pwpn_ifElse
    · intro _; apply pwpn_i32Const; apply pwpn_ret; exact defEqPost_of_single A1 hF1 hI1 (fun h => absurd rfl h)
    · intro _; apply pwpn_nil; apply pwpn_i32Const; apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Sub; apply pwpn_i32Store
      intro ea hea _ mB hmB; have hea56 : ea = 56 := Option.some.inj (hea.symm.trans (by decide)); subst hea56
      have hdisj56 : ∀ x : UInt32, ¬ (56 ≤ x.toNat ∧ x.toNat < 60) → mB.read8 x = m1.read8 x := fun x hx =>
        ByteMem.read8_store32_disjoint hmB (by decide) (by have : (56 : UInt32).toNat = 56 := rfl; omega)
      obtain ⟨AB, hFB, hIB, _, _⟩ := ops.hBudget56 A1 hI1 (ByteMem.store32_sizeBytes hmB) hdisj56 (fun _ _ => rfl)
      apply pwpn_nil; exact hAfterBudget AB (KnotFrame.trans hF1 hFB) hIB _ (by simp [setAt, initLocals]) (by simp [setAt, initLocals]) (by simp [setAt, initLocals])
  · intro _; apply pwpn_nil; exact hAfterBudget A1 hF1 hI1 _ (by simp [setAt, initLocals]) (by simp [setAt, initLocals]) (by simp [setAt, initLocals])

/-- **Step Transformer matching `CoreDttKnotStepContracts.step_defEqCached`**:
    Takes `CoreDttKnotState env Inv n` and produces `FuelDefEqCachedSound env Inv (n + 1)`
    on real `Generated.All.allKernelEnv`. -/
theorem step_defEqCached_of_pwpn {env : VEnv} {Inv : KnotInv env}
    (ops : DefEqCachedInvOps env Inv) (hNbe : ∀ n, NbeTryDefEqPwpn env Inv n) :
    ∀ n, CoreDttKnotState env Inv n → FuelDefEqCachedSound env Inv (n + 1) :=
  fun n ih => r2_is_def_eq_cached_pwpn ops ih.defEqCore (hNbe n)

end Proofs.WhnfDefEqSound
