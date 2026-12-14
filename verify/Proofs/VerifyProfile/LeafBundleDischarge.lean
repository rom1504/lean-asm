import Proofs.VerifyProfile.DefEqReadOnlyDischarge
import Proofs.VerifyProfile.InferVerifyKnotAux
import Proofs.WhnfDefEqSound.DefEqCachedPwpn

/-!
  `Proofs.VerifyProfile.LeafBundleDischarge` — Wave 28 Track B1:
  Real-bytecode `PWP` / `PWPn` leaf discharges on `GeneratedVerify.verifyKernelEnv`:
  1. `v_call_set_error_whnf`: `$set_error` (`spec_4`) for `WhnfEvalAuxOps.ofDischarge` (`hSetErr`).
  2. `v_cachePut_pwp_verify`: `$chk_infer_cache_put` (`spec_231`) for `VerifyKnotAuxOps.cachePut_pwp`.
  3. `v_call_level_is_zero`: `$level_is_zero` (`spec_32`, 4B) — 0 assumptions.
  4. `v_call_level_is_nonzero_ro`: `$level_is_nonzero` (`spec_33`) read-only `PWPn` — 0 assumptions.
  5. `v_call_r2_app_head`: `$r2_app_head` (`spec_196`, 37B) — 0 assumptions, preserving `A.exprValid`.
-/

namespace Proofs.VerifyProfile

open Wasm Wasm.Hoare Kernel Spec Generated.All Generated.Vertical Generated.Decoded
open Proofs.VerticalCore Proofs.VerticalLeaf Proofs.DeclAlloc Proofs.VerticalF2 Proofs.VerticalF3
open Proofs.CoreDttSound Proofs.WhnfDefEqSound
open Proofs.InferAppBinder (ArenaMono)

-- =============================================================================
-- 1. `$set_error` (`spec_4`) -> `hSetErr` for `WhnfEvalAuxOps.ofDischarge`
-- =============================================================================

private theorem arenaValid_of_lo_mod {env : VEnv} {lctx : VLctx} {m m' : ByteMem} {g : Nat → UInt32}
    (A : ArenaValid m g env lctx) (hsz : m'.sizeBytes = m.sizeBytes)
    (hdisj : ∀ x : UInt32, 0x2C ≤ x.toNat → m'.read8 x = m.read8 x) :
    ∃ A' : ArenaValid m' g env lctx,
      KnotFrame A A' ∧ A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr := by
  have hr32 : ∀ c : UInt32, 0x2C ≤ c.toNat → c.toNat + 4 ≤ 2 ^ 32 → m'.read32 c = m.read32 c := fun c hc hnw =>
    ByteMem.read32_eq_of_read8_eq (hdisj c hc)
      (hdisj (c + 1) (by rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl]; omega))
      (hdisj (c + 2) (by rw [UInt32.toNat_add, show (2 : UInt32).toNat = 2 from rfl]; omega))
      (hdisj (c + 3) (by rw [UInt32.toNat_add, show (3 : UInt32).toNat = 3 from rfl]; omega))
  let A' : ArenaValid m' g env lctx :=
    A.preserveDisjoint hsz
      (fun x hx _ => (hdisj x hx).symm) (fun x hx _ => (hdisj x (by omega)).symm)
      (fun x hx _ => (hdisj x (by omega)).symm) (fun s hs => by
        dsimp only
        have hsh : (s <<< 4).toNat = s.toNat * 16 := by
          rw [UInt32.toNat_shiftLeft, show (4 : UInt32).toNat % 32 = 4 by decide, Nat.shiftLeft_eq]; omega
        have hbase : ((0x36000000 : UInt32) + (s <<< 4)).toNat = 0x36000000 + s.toNat * 16 := by
          rw [UInt32.toNat_add, hsh, show (0x36000000 : UInt32).toNat = 0x36000000 from rfl]; omega
        have hc0 := hr32 ((0x36000000 : UInt32) + (s <<< 4)) (by omega) (by omega)
        have hcOff : ∀ off : UInt32, off.toNat ≤ 12 → m'.read32 ((0x36000000 : UInt32) + (s <<< 4) + off) =
            m.read32 ((0x36000000 : UInt32) + (s <<< 4) + off) := fun off hoff =>
          hr32 _ (by rw [UInt32.toNat_add, hbase]; omega) (by rw [UInt32.toNat_add, hbase]; omega)
        intro heV hep hlk hval hty
        rw [hc0] at heV hlk; rw [hcOff 4 (by decide)] at hlk; rw [hcOff 8 (by decide)] at hval hty
        rw [hcOff 12 (by decide)] at hep
        rw [r2CtxForKey_eq_of_memAgreeOn (A.expr_valid_lt _ heV) A.lctx_sp_bound
          (fun x hx _ => (hdisj x hx).symm) (fun x hx _ => (hdisj x (by omega)).symm)] at hlk
        rw [hc0, hcOff 8 (by decide)]; exact A.infer_cache_sound s hs heV hep hlk hval hty)
  refine ⟨A', ⟨ArenaMono.refl A, hsz, rfl, rfl, rfl, rfl, rfl,
    fun x hx _ => (hdisj x (by omega)).symm, fun x hx _ => (hdisj x (by omega)).symm,
    fun x hx _ => (hdisj x (by omega)).symm, fun hAux e he nm ls hde => ?_⟩, rfl, rfl⟩
  have hlt := A.expr_valid_lt e he; have hea2 := exprAddr_toNat e hlt
  have h8 : (exprAddr e + 8).toNat = (exprAddr e).toNat + 8 := by
    rw [UInt32.toNat_add, show (8 : UInt32).toNat = 8 from rfl]; unfold exprMaxEntries at hlt; omega
  have h12 : (exprAddr e + 12).toNat = (exprAddr e).toNat + 12 := by
    rw [UInt32.toNat_add, show (12 : UInt32).toNat = 12 from rfl]; unfold exprMaxEntries at hlt; omega
  rw [hr32 (exprAddr e + 8) (by omega) (by unfold exprMaxEntries at hlt; omega),
      hr32 (exprAddr e + 12) (by omega) (by unfold exprMaxEntries at hlt; omega)]
  exact hAux e he nm ls hde

/-- Real Wasm32 `$set_error` (`spec_4`) only writes `[0, 12)` (`< 0x2C`), preserving `ArenaValid`,
    `KnotFrame`, and `Inv` via `DefEqCachedInvOps.hStatInc`! Discharges `hSetErr` with 0 extra hyps. -/
theorem v_call_set_error_whnf {env : VEnv} {Inv : KnotInv env}
    (D : DefEqCachedInvOps env Inv) :
    ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ (c a1 a2 : UInt32) {locs rest is Q},
      (∀ m' (A' : ArenaValid m' g env lctx), KnotFrame A A' → Inv A' →
        PWP GeneratedVerify.verifyKernelEnv is ⟨locs, g, m', rest⟩ Q) →
      PWP GeneratedVerify.verifyKernelEnv (.call FuncId.set_error :: is) ⟨locs, g, m, a2 :: a1 :: c :: rest⟩ Q := by
  intro m g lctx A hI c a1 a2 locs rest is Q hk
  have hBody : PWP GeneratedVerify.verifyKernelEnv Proofs.DeclAlloc.setErrorInstrs ⟨initLocals [c, a1, a2], g, m, []⟩
      (fun cc st1 => (cc = .normal ∨ cc = .ret) → st1.stack = [] ∧ st1.globals = g ∧
        st1.mem.sizeBytes = m.sizeBytes ∧ ∀ x : UInt32, 0x2C ≤ x.toNat → st1.mem.read8 x = m.read8 x) := by
    unfold Proofs.DeclAlloc.setErrorInstrs
    apply pwp_i32Const; apply pwp_i32Load; intro _ _ _
    apply pwp_i32Eqz; apply pwp_localGet; apply pwp_i32Eqz; apply pwp_i32Or; apply pwp_ifElse
    · intro _
      apply pwp_i32Const; apply pwp_localGet; apply pwp_i32Store; intro ea1 hea1 _ m1 hm1
      have h1 : ea1 = 0 := by simp [effectiveAddr] at hea1; exact hea1.symm
      subst h1
      apply pwp_i32Const; apply pwp_localGet; apply pwp_i32Store; intro ea2 hea2 _ m2 hm2
      have h2 : ea2 = 4 := by simp [effectiveAddr] at hea2; exact hea2.symm
      subst h2
      apply pwp_i32Const; apply pwp_localGet; apply pwp_i32Store; intro ea3 hea3 _ m3 hm3
      have h3 : ea3 = 8 := by simp [effectiveAddr] at hea3; exact hea3.symm
      subst h3
      apply pwp_nil; apply pwp_nil
      refine fun _ => ⟨rfl, rfl,
        (ByteMem.store32_sizeBytes hm3).trans ((ByteMem.store32_sizeBytes hm2).trans (ByteMem.store32_sizeBytes hm1)),
        fun x hx => ?_⟩
      have hd3 := ByteMem.read8_store32_disjoint hm3 (a := x) (by decide) (Or.inr (by rw [show (8 : UInt32).toNat = 8 from rfl]; omega))
      have hd2 := ByteMem.read8_store32_disjoint hm2 (a := x) (by decide) (Or.inr (by rw [show (4 : UInt32).toNat = 4 from rfl]; omega))
      have hd1 := ByteMem.read8_store32_disjoint hm1 (a := x) (by decide) (Or.inr (by rw [show (0 : UInt32).toNat = 0 from rfl]; omega))
      exact hd3.trans (hd2.trans hd1)
    · intro _; apply pwp_nil; apply pwp_nil; exact fun _ => ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
  refine pwp_call_raw v_h4 v_dec_4' rfl (hBody.weaken fun cb st' hPost hcb rv hrv => ?_)
  obtain ⟨hstk, hg, hsz, hdisj⟩ := hPost hcb
  simp only [spec_4, takeResults, Option.some.injEq] at hrv; subst hrv; cases hg
  obtain ⟨A', hKF, hEV, hDE⟩ := arenaValid_of_lo_mod A hsz hdisj
  exact hk st'.mem A' hKF (D.hStatInc A A' hI hKF hEV hDE hsz hdisj)

-- =============================================================================
-- 2. `$chk_infer_cache_put` (`spec_231`) -> `VerifyKnotAuxOps.cachePut_pwp`
-- =============================================================================

/-- Discharges `VerifyKnotAuxOps.cachePut_pwp` directly from `cachePut_pwp_real` (`AuxLeafVerify`). -/
theorem v_cachePut_pwp_verify {env : VEnv} {Inv : KnotInv env}
    (hSpBHi : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → (g 10).toNat ≤ 0x3C000000)
    (hCachePutInv : ∀ {m m' : ByteMem} {g : Nat → UInt32} {lctx} (A : ArenaValid m g env lctx),
      Inv A → ∀ (A' : ArenaValid m' g env lctx), KnotFrame A A' →
        memAgreeOn m m' 0x2C 0x36000000 → memAgreeOn m m' 0x37400000 Kernel.memSizeBytes → Inv A') :
    ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ (e ctx ty : UInt32),
      A.exprValid e → A.exprValid ty → Spec.HasType env lctx (A.denoteExpr e) (A.denoteExpr ty) →
      ∃ spec body, GeneratedVerify.verifyKernelEnv FuncId.chk_infer_cache_put = some spec ∧
        Decode.decodeBody spec.rawBytes = some body ∧ spec.numParams = 3 ∧ spec.numResults = 0 ∧
        PWP GeneratedVerify.verifyKernelEnv body.instrs ⟨initLocals [e, ctx, ty], g, m, []⟩
          (fun cc st1 => (cc = .normal ∨ cc = .ret) → st1.stack = [] ∧ st1.globals = g ∧
            ∃ A1 : ArenaValid st1.mem st1.globals env lctx, KnotFrame A A1 ∧ Inv A1) :=
  fun A hI e ctx ty _ hty hHas =>
    cachePut_pwp_real subInferHelperEnv_verifyKernelEnv A (hSpBHi A hI) (hCachePutInv A hI) e ctx ty hty hHas

-- =============================================================================
-- 3. `$level_is_zero` (`spec_32`) & `$level_is_nonzero` (`spec_33`)
-- =============================================================================

set_option maxRecDepth 8192 in
theorem v_h32 : GeneratedVerify.verifyKernelEnv 32 = some spec_32 := rfl

theorem v_dec_32 : Decode.decodeBody spec_32.rawBytes = some ⟨0, [.localGet 0, .i32Eqz]⟩ := rfl

/-- Zero-assumption real-bytecode `PWPn` for `$level_is_zero` (`spec_32`, 4B) on `verifyKernelEnv`. -/
theorem v_call_level_is_zero {env : VEnv} {n : Nat} {m : ByteMem} {g : Nat → UInt32} {lctx : VLctx}
    (A : ArenaValid m g env lctx) {l : UInt32} {locs rest is Q}
    (hk : ∀ r : UInt32, (r ≠ 0 → A.denoteLevel l = .zero) →
      PWPn GeneratedVerify.verifyKernelEnv n is ⟨locs, g, m, r :: rest⟩ Q) :
    PWPn GeneratedVerify.verifyKernelEnv n (.call 32 :: is) ⟨locs, g, m, l :: rest⟩ Q := by
  have hBody : PWPn GeneratedVerify.verifyKernelEnv n [.localGet 0, .i32Eqz] ⟨initLocals [l], g, m, []⟩
      (fun _ st' => st'.mem = m ∧ st'.globals = g ∧ st'.stack = [boolToU32 (l == 0)]) := by
    apply pwpn_localGet; apply pwpn_i32Eqz; apply pwpn_nil
    simp [initLocals, List.getD]
  refine pwpn_call_step_le v_h32 (fun b hb => Option.some.inj (hb.symm.trans v_dec_32)) rfl hBody ?_
  intro _ st' _ ⟨hm, hg, hstk⟩ rv hrv
  rw [hstk, show spec_32.numResults = 1 from rfl] at hrv
  simp only [takeResults, Option.some.injEq] at hrv; subst hrv; rw [hm, hg]
  refine hk (boolToU32 (l == 0)) (fun hnz => ?_)
  have hl0 : l = 0 := by
    cases h : (l == 0)
    · simp [h, boolToU32] at hnz
    · exact beq_iff_eq.mp h
  rw [hl0]; exact A.lvl_zero_eq

private theorem v_ero_33_self : (Decode.decodeBody spec_33.rawBytes).map (fun b => instrsReadOnly (fun f => f == 33) b.instrs) = some true := rfl
set_option maxRecDepth 8192 in
theorem v_h33_lb : GeneratedVerify.verifyKernelEnv 33 = some spec_33 := rfl

/-- Zero-assumption read-only `PWPn` for `$level_is_nonzero` (`spec_33`) on `verifyKernelEnv`. -/
theorem v_call_level_is_nonzero_ro {n : Nat} {m : ByteMem} {g : Nat → UInt32} {l : UInt32} {locs rest is Q}
    (hk : ∀ r : UInt32, PWPn GeneratedVerify.verifyKernelEnv n is ⟨locs, g, m, r :: rest⟩ Q) :
    PWPn GeneratedVerify.verifyKernelEnv n (.call 33 :: is) ⟨locs, g, m, l :: rest⟩ Q := by
  have hPres := v_readOnly_preserves (fun f => f == 33) (fun _ => True) fun f ih fidx spec body _ _ _ _ _ hf _ hsp hdec hcal => by
    have hfEq : fidx = 33 := beq_iff_eq.mp hf; subst hfEq
    rw [v_h33_lb] at hsp; cases hsp
    have h := v_ero_33_self; rw [hdec] at h
    exact ih f (Nat.le_refl f) _ _ _ _ trivial (Option.some.inj h) hcal
  refine pwpn_call_step_any_le (Qcallee := fun _ st' => st'.mem = m ∧ st'.globals = g) v_h33_lb rfl
    (fun body hdec => fun f _ cb resSt hev => by
      have h := v_ero_33_self; rw [hdec] at h
      exact (hPres f).2 f (Nat.le_refl f) body.instrs _ cb resSt trivial (Option.some.inj h) hev) ?_
  intro _ resSt _ ⟨hm, hg⟩ rv hrv
  cases hstk : resSt.stack with
  | nil => rw [hstk] at hrv; cases hrv
  | cons r _ =>
    rw [hstk, show spec_33.numResults = 1 from rfl] at hrv
    simp only [takeResults, Option.some.injEq] at hrv; subst hrv; rw [hm, hg]; exact hk r

-- =============================================================================
-- 4. `$r2_app_head` (`spec_196`, 37B) — Zero-Assumption Real-Bytecode `PWPn`
-- =============================================================================

set_option maxRecDepth 8192 in
theorem v_h196 : GeneratedVerify.verifyKernelEnv 196 = some spec_196 := rfl

def r2AppHeadLoopBody : List Instr :=
  [.localGet 0, .call 123, .localSet 1,
   .localGet 1, .i32Const 4, .i32Ne, .localGet 1, .i32Const 11, .i32Ne, .i32And, .brIf 1,
   .localGet 0, .call 124, .localSet 0, .br 0]

theorem v_dec_196 :
    Decode.decodeBody spec_196.rawBytes =
      some ⟨1, [.block .empty [.loop .empty r2AppHeadLoopBody], .localGet 0]⟩ := rfl

/-- Zero-assumption real-bytecode `PWPn` for `$r2_app_head` (`spec_196`, 37B) on `verifyKernelEnv`. -/
theorem v_call_r2_app_head {env : VEnv} {n : Nat} {m : ByteMem} {g : Nat → UInt32} {lctx : VLctx}
    (A : ArenaValid m g env lctx) {e : UInt32} (heV : A.exprValid e) {locs rest is Q}
    (hk : ∀ cur : UInt32, A.exprValid cur →
      PWPn GeneratedVerify.verifyKernelEnv n is ⟨locs, g, m, cur :: rest⟩ Q) :
    PWPn GeneratedVerify.verifyKernelEnv n (.call 196 :: is) ⟨locs, g, m, e :: rest⟩ Q := by
  have hBody : PWPn GeneratedVerify.verifyKernelEnv n [.block .empty [.loop .empty r2AppHeadLoopBody], .localGet 0]
      ⟨initLocals [e], g, m, []⟩
      (fun c st' => (c = .normal ∨ c = .ret) → st'.mem = m ∧ st'.globals = g ∧
        ∃ cur, st'.stack = [cur] ∧ A.exprValid cur) := by
    refine Proofs.WhnfDefEqSound.pwpn_block ?_
    refine Proofs.WhnfDefEqSound.pwpn_loop
      (Inv := fun st => st.mem = m ∧ st.globals = g ∧ st.stack = [] ∧ A.exprValid (st.locals 0))
      ⟨rfl, rfl, rfl, by simp [initLocals, List.getD, heV]⟩ ?_
    intro s ⟨hm, hg, hstk, hcurV⟩
    rcases s with ⟨l0, g0, m0, s0⟩; simp only at hm hg hstk hcurV; subst hm hg hstk
    unfold r2AppHeadLoopBody
    apply pwpn_localGet
    refine v_call_expr_tag A hcurV ?_
    apply pwpn_localSet; apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Ne
    apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Ne; apply Wasm.Hoare.pwpn_i32And
    simp only [setAt, beq_self_eq_true, ↓reduceIte]
    apply Proofs.WhnfDefEqSound.pwpn_brIf
    · intro _
      apply pwpn_localGet; apply pwpn_nil
      exact fun _ => ⟨rfl, rfl, setAt l0 1 (A.denoteExpr (l0 0)).tag 0, rfl, by simp [setAt, hcurV]⟩
    · intro hcond
      have hTag : (A.denoteExpr (l0 0)).tag = 4 ∨ (A.denoteExpr (l0 0)).tag = 11 := by
        by_cases h4 : (A.denoteExpr (l0 0)).tag = 4
        · exact Or.inl h4
        · by_cases h11 : (A.denoteExpr (l0 0)).tag = 11
          · exact Or.inr h11
          · have h1 : ((A.denoteExpr (l0 0)).tag != 4) = true := by simp [bne, beq_false_of_ne h4]
            have h2 : ((A.denoteExpr (l0 0)).tag != 11) = true := by simp [bne, beq_false_of_ne h11]
            simp [h1, h2, boolToU32] at hcond
      have haV : A.exprValid (m0.read32 (exprAddr (l0 0) + 4)) := by
        have hns := A.expr_node_spec (l0 0) hcurV
        cases hde : A.denoteExpr (l0 0) <;> rw [hde] at hns hTag
        all_goals try (rcases hTag with ht | ht <;> cases ht)
        · exact hns.2.1
        · exact hns.2.1
      apply pwpn_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
      refine v_call_expr_a A hcurV ?_
      apply pwpn_localSet; apply Proofs.WhnfDefEqSound.pwpn_br
      exact ⟨rfl, rfl, rfl, by simp [setAt, haV]⟩
  refine pwpn_call_step_le v_h196 (fun b hb => Option.some.inj (hb.symm.trans v_dec_196)) rfl hBody ?_
  intro cb st' hcb hPost rv hrv
  obtain ⟨hm, hg, cur, hstk, hV'⟩ := hPost hcb
  rw [hstk, show spec_196.numResults = 1 from rfl] at hrv
  simp only [takeResults, Option.some.injEq] at hrv; subst hrv; rw [hm, hg]
  exact hk cur hV'

end Proofs.VerifyProfile
