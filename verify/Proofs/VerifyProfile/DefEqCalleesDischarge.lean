import Proofs.VerifyProfile.DefEqReadOnlyDischarge
import Proofs.VerifyProfile.DefEqLeafDischarge
import Proofs.VerifyProfile.DefEqStructDischarge

/-!
  `Proofs.VerifyProfile.DefEqCalleesDischarge` — Wave 28 Track A2:
  1. Real-bytecode `PWPn` discharge of **`hInferOnly`** (`$infer_type_only`, func 245, 25B)
     on `GeneratedVerify.verifyKernelEnv`.
  2. Clean constructor bundle **`VerifyDefEqCoreCallees.ofDischarge`** assembling ALL 18
     fields of `VerifyDefEqCoreCallees` from our 8 discharged real-bytecode proofs
     (`hBudget56`, `hWhnfCoreNonZero`, `hLeaf`, `hLevelsEquiv`, `hSpine`, `hNotProof`,
     `hMatchNatOp`, `hInferOnly`) + the 10 remaining open fields for Track B1/B2.
-/

namespace Proofs.VerifyProfile

open Wasm Wasm.Hoare Kernel Spec Generated.All Generated.Vertical Generated.Decoded
open Proofs.VerticalCore Proofs.VerticalLeaf Proofs.DeclAlloc Proofs.VerticalF2 Proofs.SubstRec Proofs.VerticalF3
open Proofs.CoreDttSound

-- =============================================================================
-- 1. Real-Bytecode Discharge of `$infer_type_only` (`spec_245`, 25B)
-- =============================================================================

set_option maxRecDepth 8192 in
private theorem v_h245 :
    GeneratedVerify.verifyKernelEnv FuncId.infer_type_only = some GeneratedVerify.spec_245 := rfl

private theorem v_dec_245 :
    Decode.decodeBody GeneratedVerify.spec_245.rawBytes =
      some ⟨2, [.globalGet 41, .localSet 1, .i32Const 1, .globalSet 41,
                .localGet 0, .call FuncId.infer_type, .localSet 2,
                .localGet 1, .globalSet 41, .localGet 2]⟩ := rfl

/-- **Discharged `hInferOnly` (`$infer_type_only`, func 245, 25B)** directly from real
    `GeneratedVerify.verifyKernelEnv` bytecode: saves `g 41`, sets `g 41 := 1`, calls
    `$infer_type`, and restores `g 41` (restoring full `KnotFrame A A'`). -/
theorem v_call_infer_type_only {env : VEnv} {Inv : KnotInv env} {n : Nat}
    (hG41Mod : ∀ {m : ByteMem} {g : Nat → UInt32} {lctx} (A : ArenaValid m g env lctx), Inv A →
      ∀ (v : UInt32),
        ∃ A' : ArenaValid m (setAt g 41 v) env lctx,
          Proofs.InferAppBinder.ArenaMono A A' ∧ Inv A' ∧
          A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr ∧
          (AuxDisjExpr A → AuxDisjExpr A'))
    (hInferType : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A →
      ∀ {e : UInt32}, A.exprValid e → ∀ {locs rest is Q},
        (∀ m' g' (A' : ArenaValid m' g' env lctx) ty, KnotFrame A A' → Inv A' →
          (ty ≠ 0 → A'.exprValid ty ∧ HasType env lctx (A.denoteExpr e) (A'.denoteExpr ty)) →
          PWPn GeneratedVerify.verifyKernelEnv n is ⟨locs, g', m', ty :: rest⟩ Q) →
        PWPn GeneratedVerify.verifyKernelEnv n (.call FuncId.infer_type :: is) ⟨locs, g, m, e :: rest⟩ Q) :
    ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ {e : UInt32}, A.exprValid e → ∀ {locs rest is Q},
      (∀ m' g' (A' : ArenaValid m' g' env lctx) ty, KnotFrame A A' → Inv A' →
        (ty ≠ 0 → A'.exprValid ty ∧ HasType env lctx (A.denoteExpr e) (A'.denoteExpr ty)) →
        PWPn GeneratedVerify.verifyKernelEnv n is ⟨locs, g', m', ty :: rest⟩ Q) →
      PWPn GeneratedVerify.verifyKernelEnv n (.call FuncId.infer_type_only :: is) ⟨locs, g, m, e :: rest⟩ Q := by
  intro m g lctx A hI e heV locs rest is Q hk
  have hBody : PWPn GeneratedVerify.verifyKernelEnv n
      [.globalGet 41, .localSet 1, .i32Const 1, .globalSet 41,
       .localGet 0, .call FuncId.infer_type, .localSet 2,
       .localGet 1, .globalSet 41, .localGet 2]
      ⟨initLocals [e], g, m, []⟩
      (fun c st' => (c = .normal ∨ c = .ret) → ∀ ty, takeResults 1 st'.stack = some [ty] →
        ∃ A' : ArenaValid st'.mem st'.globals env lctx, KnotFrame A A' ∧ Inv A' ∧
          (ty ≠ 0 → A'.exprValid ty ∧ HasType env lctx (A.denoteExpr e) (A'.denoteExpr ty))) := by
    apply pwpn_globalGet; apply pwpn_localSet; apply pwpn_i32Const; apply pwpn_globalSet
    obtain ⟨A1, hM1, hI1, hEV1, hDE1, haux1⟩ := hG41Mod A hI 1
    apply pwpn_localGet
    simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, initLocals, List.getD,
      List.getElem?_cons_zero, Option.getD_some]
    refine hInferType A1 hI1 (by rw [hEV1]; exact heV) fun m2 g2 A2 ty hF2 hI2 hty2 => ?_
    apply pwpn_localSet; apply pwpn_localGet; apply pwpn_globalSet; apply pwpn_localGet; apply pwpn_nil
    simp only [setAt, Nat.reduceBEq, beq_self_eq_true, ↓reduceIte]
    obtain ⟨A3, hM3, hI3, hEV3, hDE3, haux3⟩ := hG41Mod A2 hI2 (g 41)
    intro _ r hr; simp only [takeResults, Option.some.injEq, List.cons.injEq, and_true] at hr; subst hr
    have hKF : KnotFrame A A3 :=
      ⟨Proofs.InferAppBinder.ArenaMono.trans (Proofs.InferAppBinder.ArenaMono.trans hM1 hF2.1) hM3,
       hF2.2.1,
       by simp [setAt, hF2.2.2.1], by simp [setAt, hF2.2.2.2.1], by simp [setAt, hF2.2.2.2.2.1],
       by simp [setAt, hF2.2.2.2.2.2.1], by simp [setAt],
       hF2.2.2.2.2.2.2.2.1, hF2.2.2.2.2.2.2.2.2.1,
       fun a ha1 ha2 => hF2.2.2.2.2.2.2.2.2.2.1 a ha1 (by simp [setAt]; exact ha2),
       fun h => haux3 (hF2.2.2.2.2.2.2.2.2.2.2 (haux1 h))⟩
    refine ⟨A3, hKF, hI3, fun hnz => ?_⟩
    obtain ⟨htyV, htyT⟩ := hty2 hnz
    rw [hDE1] at htyT; rw [hEV3, hDE3]; exact ⟨htyV, htyT⟩
  refine pwpn_call_step_le v_h245 (fun b hb => Option.some.inj (hb.symm.trans v_dec_245)) rfl hBody ?_
  intro cb st' hcb hPost rv hrv
  cases hstk : st'.stack with
  | nil => rw [hstk] at hrv; cases hrv
  | cons ty _ =>
    rw [hstk, show GeneratedVerify.spec_245.numResults = 1 from rfl] at hrv
    simp only [takeResults, Option.some.injEq] at hrv; subst hrv
    obtain ⟨A', hF', hI', hty'⟩ := hPost hcb ty (by simp [hstk, takeResults])
    exact hk st'.mem st'.globals A' ty hF' hI' hty'

-- =============================================================================
-- 2. Clean Constructor Bundle `VerifyDefEqCoreCallees.ofDischarge`
-- =============================================================================

/-- Assembles ALL 18 fields of `VerifyDefEqCoreCallees` on `GeneratedVerify.verifyKernelEnv`
    from our **8 discharged real-bytecode proofs**:
    1. `hBudget56` (`DefEqCachedInvOps.hBudget56`)
    2. `hWhnfCoreNonZero` (0-hyp from `ih.whnfCore`)
    3. `hLeaf` (real 75B `$r2_def_eq_leaf`, `spec_193`)
    4. `hLevelsEquiv` (real 91B `$r2_levels_equiv`, `spec_178`)
    5. `hSpine` (real 301B `$r2_is_def_eq_spine`, `spec_192`, using `ih.isDefEq` + `hLevelsEquiv`)
    6. `hNotProof` (real 68B `$r2_statically_not_proof`, `spec_191`)
    7. `hMatchNatOp` (0-hyp, real 404B `$red_match_nat_op`, `spec_164`)
    8. `hInferOnly` (real 25B `$infer_type_only`, `spec_245`, using `hInferType` + `hG41Mod`)
    leaving only the 10 remaining domain/typing-dependent callees for Track B1/B2. -/
theorem VerifyDefEqCoreCallees.ofDischarge {env : VEnv} {Inv : KnotInv env} {n : Nat}
    (ih : VerifyDefEqCoreKnotCallees env Inv n)
    (D : Proofs.WhnfDefEqSound.DefEqCachedInvOps env Inv)
    (hgInit : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → 1 < (g 5).toNat ∨ g 40 = 65535)
    (hLvl : VerifyLevelIsEquivPwpn env n)
    (hNat : VerifyNatBeqPwpn env Inv n)
    (hStr : VerifyStrEqPwpn env Inv n)
    (hConstLvls : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ e c ls,
      A.exprValid e → A.denoteExpr e = .const c ls →
      ∀ l ∈ readU32ListFrom m (m.read32 (exprAddr e + 8)) 0 (m.read32 (exprAddr e + 12)).toNat, A.lvlValid l)
    (hG41Mod : ∀ {m : ByteMem} {g : Nat → UInt32} {lctx} (A : ArenaValid m g env lctx), Inv A →
      ∀ (v : UInt32),
        ∃ A' : ArenaValid m (setAt g 41 v) env lctx,
          Proofs.InferAppBinder.ArenaMono A A' ∧ Inv A' ∧
          A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr ∧
          (AuxDisjExpr A → AuxDisjExpr A'))
    (hInferType : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A →
      ∀ {e : UInt32}, A.exprValid e → ∀ {locs rest is Q},
        (∀ m' g' (A' : ArenaValid m' g' env lctx) ty, KnotFrame A A' → Inv A' →
          (ty ≠ 0 → A'.exprValid ty ∧ HasType env lctx (A.denoteExpr e) (A'.denoteExpr ty)) →
          PWPn GeneratedVerify.verifyKernelEnv n is ⟨locs, g', m', ty :: rest⟩ Q) →
        PWPn GeneratedVerify.verifyKernelEnv n (.call FuncId.infer_type :: is) ⟨locs, g, m, e :: rest⟩ Q)
    (hBinding   : VDefEqBin3Pwpn env Inv n FuncId.r2_is_def_eq_binding)
    (hIsProp    : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ {ty : UInt32} (_ : A.exprValid ty) {locs rest is Q},
      (∀ m' g' (A' : ArenaValid m' g' env lctx) r, KnotFrame A A' → Inv A' →
        (r ≠ 0 → HasType env lctx (A.denoteExpr ty) (.sort .zero)) →
        PWPn GeneratedVerify.verifyKernelEnv n is ⟨locs, g', m', r :: rest⟩ Q) →
      PWPn GeneratedVerify.verifyKernelEnv n (.call FuncId.is_prop :: is) ⟨locs, g, m, ty :: rest⟩ Q)
    (hGetDefDecl : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ {e : UInt32} (_ : A.exprValid e) {locs rest is Q},
      (∀ m' g' (A' : ArenaValid m' g' env lctx) did, KnotFrame A A' → Inv A' → did.toNat < declMaxEntries →
        (did ≠ 0 → A'.exprValid (m'.read32 (declAddr did + 20))) →
        PWPn GeneratedVerify.verifyKernelEnv n is ⟨locs, g', m', did :: rest⟩ Q) →
      PWPn GeneratedVerify.verifyKernelEnv n (.call FuncId.r2_get_def_decl :: is) ⟨locs, g, m, e :: rest⟩ Q)
    (hUnfoldDef : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ {e : UInt32} (_ : A.exprValid e) {locs rest is Q},
      (∀ m' g' (A' : ArenaValid m' g' env lctx) u, KnotFrame A A' → Inv A' →
        (u ≠ 0 → A'.exprValid u ∧ Spec.IsDefEq env lctx (A.denoteExpr e) (A'.denoteExpr u)) →
        PWPn GeneratedVerify.verifyKernelEnv n is ⟨locs, g', m', u :: rest⟩ Q) →
      PWPn GeneratedVerify.verifyKernelEnv n (.call FuncId.r2_unfold_def_step :: is) ⟨locs, g, m, e :: rest⟩ Q)
    (hEta       : VDefEqBinPwpn env Inv n FuncId.r2_def_eq_eta)
    (hLitNat    : VDefEqBinPwpn env Inv n FuncId.r2_def_eq_lit_nat)
    (hLitStr    : VDefEqBinPwpn env Inv n FuncId.r2_def_eq_lit_str)
    (hStructEta : VDefEqBinPwpn env Inv n FuncId.r2_try_struct_eta)
    (hUnit      : VDefEqBinPwpn env Inv n FuncId.r2_try_def_eq_unit)
    (hProjCong  : ∀ {lctx : VLctx} {s idx : UInt32} {i1 i2 : VExpr},
      Spec.IsDefEq env lctx i1 i2 → Spec.IsDefEq env lctx (.proj s idx i1) (.proj s idx i2)) :
    VerifyDefEqCoreCallees env Inv n where
  hBudget56        := v_budget56_of_defEqCacheOps D
  hWhnfCoreNonZero := v_whnfCoreNonZero_of_knot ih
  hLeaf            := v_call_r2_def_eq_leaf hLvl hNat hStr
  hLevelsEquiv     := v_call_r2_levels_equiv hLvl hConstLvls
  hBinding         := hBinding
  hSpine           := v_call_r2_is_def_eq_spine ih (v_call_r2_levels_equiv hLvl hConstLvls)
  hNotProof        := v_call_r2_statically_not_proof hgInit
  hMatchNatOp      := v_call_red_match_nat_op
  hInferOnly       := v_call_infer_type_only hG41Mod hInferType
  hIsProp          := hIsProp
  hGetDefDecl      := hGetDefDecl
  hUnfoldDef       := hUnfoldDef
  hEta             := hEta
  hLitNat          := hLitNat
  hLitStr          := hLitStr
  hStructEta       := hStructEta
  hUnit            := hUnit
  hProjCong        := hProjCong

end Proofs.VerifyProfile
