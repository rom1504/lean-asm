import Proofs.VerifyProfile.LeafBundleDischarge
import Proofs.VerifyProfile.DefEqCalleesDischarge
import Proofs.VerifyProfile.AuxAddDeclHeader

/-!
  `Proofs.VerifyProfile.DefEqIsPropDischarge` — Wave 28 Track B1:
  Real-bytecode `PWPn` discharges on `GeneratedVerify.verifyKernelEnv` for TWO more
  fields of `VerifyDefEqCoreCallees`:
  1. **`v_call_is_prop`** (`$is_prop`, func 188, `spec_188`) — discharges `hIsProp`
     using `v_call_infer_type_only`, `ih.whnf`, `v_call_level_is_zero`, `v_call_level_is_nonzero_ro`.
  2. **`v_call_r2_get_def_decl`** (`$r2_get_def_decl`, func 185, `spec_185`) — discharges
     `hGetDefDecl` using `v_call_r2_app_head`, `envFind_pwp_real`, and `$r2_decl_{kind,hints}`.
-/

namespace Proofs.VerifyProfile

open Wasm Wasm.Hoare Kernel Spec Generated.All Generated.Vertical Generated.Decoded
open Proofs.VerticalCore Proofs.VerticalLeaf Proofs.VerticalMid Proofs.DeclAlloc Proofs.VerticalF2 VerticalSoundnessF2 Proofs.VerticalF3
open Proofs.CoreDttSound Proofs.WhnfDefEqSound

-- =============================================================================
-- 1. Real-Bytecode Discharge of `$is_prop` (`spec_188`, func 188)
-- =============================================================================

set_option maxRecDepth 8192 in
theorem v_h188 : GeneratedVerify.verifyKernelEnv FuncId.is_prop = some spec_188 := rfl

def isPropInstrs : List Instr := [
  .localGet 0, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
  .localGet 0, .call 123, .localSet 1,
  .localGet 1, .i32Const 2, .i32Eq,
  .localGet 1, .i32Const 8, .i32Eq, .localGet 1, .i32Const 9, .i32Eq, .i32Or, .i32Or,
  .ifElse .empty [.i32Const 0, .ret] [],
  .localGet 0, .call 190, .localSet 2,
  .localGet 2, .i32Const 0, .i32Ne, .localGet 2, .call 123, .i32Const 2, .i32Eq, .i32And,
  .ifElse .empty [
    .localGet 2, .call 124, .call 32, .ifElse .empty [.i32Const 1, .ret] [],
    .localGet 2, .call 124, .call 33, .ifElse .empty [.i32Const 0, .ret] []
  ] [],
  .localGet 0, .call FuncId.infer_type_only, .localSet 2,
  .localGet 2, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
  .localGet 2, .call FuncId.whnf, .localSet 2,
  .localGet 2, .call 123, .i32Const 2, .i32Eq,
  .ifElse .empty [.localGet 2, .call 124, .call 32, .ret] [],
  .i32Const 0
]

set_option maxRecDepth 8192 in
theorem v_dec_188 : Decode.decodeBody spec_188.rawBytes = some ⟨2, isPropInstrs⟩ := rfl

/-- Soundness contract for the read-only fast-path helper `$r2_uninst_type` (`spec_190`):
    returns `ty` without mutating state; if `ty ≠ 0`, `ty` is valid, and if `ty` denotes
    `.sort .zero` then `HasType env lctx (A.denoteExpr e) (.sort .zero)`. -/
def VerifyUninstTypePwpn (env : VEnv) (Inv : KnotInv env) (n : Nat) : Prop :=
  ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A →
    ∀ {e : UInt32} (_ : A.exprValid e) {locs rest is Q},
      (∀ ty : UInt32, (ty ≠ 0 → A.exprValid ty ∧
          (A.denoteExpr ty = .sort .zero → HasType env lctx (A.denoteExpr e) (.sort .zero))) →
        PWPn GeneratedVerify.verifyKernelEnv n is ⟨locs, g, m, ty :: rest⟩ Q) →
      PWPn GeneratedVerify.verifyKernelEnv n (.call 190 :: is) ⟨locs, g, m, e :: rest⟩ Q

/-- **Discharged `hIsProp` (`$is_prop`, func 188)** directly from real `GeneratedVerify.verifyKernelEnv`
    bytecode: fast-paths Sort/LitNat/LitStr and `$r2_uninst_type`, then invokes `$infer_type_only` +
    `$whnf` + `$level_is_zero`, establishing `HasType env lctx (A.denoteExpr e) (.sort .zero)` via
    `Spec.HasType.conv`! -/
theorem v_call_is_prop {env : VEnv} {Inv : KnotInv env} {n : Nat}
    (hWhnf : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ {e : UInt32}, A.exprValid e →
      ∀ {locs rest is Q},
        (∀ m' g' (A' : ArenaValid m' g' env lctx) w, KnotFrame A A' → Inv A' →
          A'.exprValid w → Spec.IsDefEq env lctx (A.denoteExpr e) (A'.denoteExpr w) →
          PWPn GeneratedVerify.verifyKernelEnv n is ⟨locs, g', m', w :: rest⟩ Q) →
        PWPn GeneratedVerify.verifyKernelEnv n (.call FuncId.whnf :: is) ⟨locs, g, m, e :: rest⟩ Q)
    (hInferOnly : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ {e : UInt32}, A.exprValid e →
      ∀ {locs rest is Q},
        (∀ m' g' (A' : ArenaValid m' g' env lctx) ty, KnotFrame A A' → Inv A' →
          (ty ≠ 0 → A'.exprValid ty ∧ HasType env lctx (A.denoteExpr e) (A'.denoteExpr ty)) →
          PWPn GeneratedVerify.verifyKernelEnv n is ⟨locs, g', m', ty :: rest⟩ Q) →
        PWPn GeneratedVerify.verifyKernelEnv n (.call FuncId.infer_type_only :: is) ⟨locs, g, m, e :: rest⟩ Q)
    (hUninst : VerifyUninstTypePwpn env Inv n) :
    ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ {ty : UInt32} (_ : A.exprValid ty) {locs rest is Q},
      (∀ m' g' (A' : ArenaValid m' g' env lctx) r, KnotFrame A A' → Inv A' →
        (r ≠ 0 → HasType env lctx (A.denoteExpr ty) (.sort .zero)) →
        PWPn GeneratedVerify.verifyKernelEnv n is ⟨locs, g', m', r :: rest⟩ Q) →
      PWPn GeneratedVerify.verifyKernelEnv n (.call FuncId.is_prop :: is) ⟨locs, g, m, ty :: rest⟩ Q := by
  intro m g lctx A hI e heV locs rest is Q hk
  let Post : CtrlPred := fun c st' => (c = .normal ∨ c = .ret) →
    ∀ r, takeResults 1 st'.stack = some [r] →
      ∃ A' : ArenaValid st'.mem st'.globals env lctx, KnotFrame A A' ∧ Inv A' ∧
        (r ≠ 0 → HasType env lctx (A.denoteExpr e) (.sort .zero))
  have hRet0 : ∀ {l' g' m' Q'} (A' : ArenaValid m' g' env lctx), KnotFrame A A' → Inv A' →
      (∀ st, Post .ret st → Q' .ret st) →
      PWPn GeneratedVerify.verifyKernelEnv n [.i32Const 0, .ret] ⟨l', g', m', []⟩ Q' := by
    intro l' g' m' Q' A' hF' hI' hQ
    apply pwpn_i32Const; apply pwpn_ret; apply hQ
    intro _ r hr; simp only [takeResults, Option.some.injEq, List.cons.injEq, and_true] at hr; subst hr
    exact ⟨A', hF', hI', fun h => absurd rfl h⟩
  have hTail : ∀ (l' : Nat → UInt32), l' 0 = e →
      PWPn GeneratedVerify.verifyKernelEnv n
        [.localGet 0, .call FuncId.infer_type_only, .localSet 2,
         .localGet 2, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
         .localGet 2, .call FuncId.whnf, .localSet 2,
         .localGet 2, .call 123, .i32Const 2, .i32Eq,
         .ifElse .empty [.localGet 2, .call 124, .call 32, .ret] [],
         .i32Const 0] ⟨l', g, m, []⟩ Post := by
    intro l' hl0
    apply pwpn_localGet; rw [hl0]
    refine hInferOnly A hI heV fun m1 g1 A1 ty1 hF1 hI1 hty1 => ?_
    apply pwpn_localSet; apply pwpn_localGet; apply pwpn_i32Eqz
    simp only [setAt, beq_self_eq_true, ↓reduceIte]
    apply pwpn_ifElse
    · intro _; exact hRet0 A1 hF1 hI1 (fun _ h => h)
    · intro hne0
      have hty1Ne : ty1 ≠ 0 := fun h => by subst h; simp [boolToU32] at hne0
      obtain ⟨hty1V, hty1Has⟩ := hty1 hty1Ne
      apply pwpn_nil; apply pwpn_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
      refine hWhnf A1 hI1 hty1V fun m2 g2 A2 ty2 hF2 hI2 hty2V hty2Deq => ?_
      have hF02 := KnotFrame.trans hF1 hF2
      apply pwpn_localSet; apply pwpn_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
      refine v_call_expr_tag A2 hty2V ?_
      apply pwpn_i32Const; apply pwpn_i32Eq; apply pwpn_ifElse
      · intro htag2
        have hSortTag : (A2.denoteExpr ty2).tag = 2 := by
          cases hb : ((A2.denoteExpr ty2).tag == 2)
          · simp [hb, boolToU32] at htag2
          · exact beq_iff_eq.mp hb
        have hns := A2.expr_node_spec ty2 hty2V
        cases hde : A2.denoteExpr ty2 with
        | sort u =>
          rw [hde] at hns
          apply pwpn_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
          refine v_call_expr_a A2 hty2V ?_
          refine v_call_level_is_zero A2 fun r hr => ?_
          apply pwpn_ret
          intro _ rv hrv; simp only [takeResults, Option.some.injEq, List.cons.injEq, and_true] at hrv; subst hrv
          refine ⟨A2, hF02, hI2, fun hnz => ?_⟩
          have hu0 : u = .zero := by rw [← hns.2.2]; exact hr hnz
          rw [hu0] at hde; rw [hde] at hty2Deq
          exact Spec.HasType.conv hty1Has hty2Deq (Spec.HasType.sort .zero)
        | _ => rw [hde] at hSortTag; cases hSortTag
      · intro _; apply pwpn_nil; apply pwpn_i32Const; apply pwpn_nil
        intro _ r hr; simp only [takeResults, Option.some.injEq, List.cons.injEq, and_true] at hr; subst hr
        exact ⟨A2, hF02, hI2, fun h => absurd rfl h⟩
  have hBody : PWPn GeneratedVerify.verifyKernelEnv n isPropInstrs ⟨initLocals [e], g, m, []⟩ Post := by
    unfold isPropInstrs
    apply pwpn_localGet; apply pwpn_i32Eqz
    simp only [initLocals, List.getD, List.getElem?_cons_zero, Option.getD_some]
    apply pwpn_ifElse
    · intro _; exact hRet0 A (KnotFrame.refl A) hI (fun _ h => h)
    · intro _; apply pwpn_nil
      apply pwpn_localGet; simp only [initLocals, List.getD, List.getElem?_cons_zero, Option.getD_some]
      refine v_call_expr_tag A heV ?_
      apply pwpn_localSet
      apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Eq
      apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Eq
      apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Eq
      apply Wasm.Hoare.pwpn_i32Or; apply Wasm.Hoare.pwpn_i32Or; apply pwpn_ifElse
      · intro _; exact hRet0 A (KnotFrame.refl A) hI (fun _ h => h)
      · intro _; apply pwpn_nil
        apply pwpn_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
          initLocals, List.getD, List.getElem?_cons_zero, Option.getD_some]
        refine hUninst A hI heV fun ty0 hty0 => ?_
        apply pwpn_localSet
        apply pwpn_localGet; apply pwpn_i32Const; apply pwpn_i32Ne
        apply pwpn_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
        by_cases hty0z : ty0 = 0
        · subst hty0z
          -- `ty0 = 0`: `0 != 0` is 0, so `0 &&& _` is 0 regardless of `$r2_expr_tag 0` (which is read-only)
          refine pwpn_call_step_any_le (Qcallee := fun _ s => s.mem = m ∧ s.globals = g) v_h123 rfl
            (fun body hdec => fun f _ cb resSt hev => by
              have hEq : body = ⟨0, [.i32Const 0x06800000, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]⟩ :=
                Option.some.inj (hdec.symm.trans (by rfl : Decode.decodeBody spec_123.rawBytes = some _))
              subst hEq
              have hP : PWP GeneratedVerify.verifyKernelEnv [.i32Const 0x06800000, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]
                  ⟨initLocals [0], g, m, []⟩ (fun _ s => s.mem = m ∧ s.globals = g) := by
                apply pwp_i32Const; apply pwp_localGet; apply pwp_i32Const; apply pwp_i32Shl; apply pwp_i32Add; apply pwp_i32Load
                intro _ _ _; apply pwp_nil; exact ⟨rfl, rfl⟩
              exact hP f cb resSt hev) ?_
          intro _ resSt _ ⟨hm, hg⟩ rv hrv
          cases hstk : resSt.stack with
          | nil => rw [hstk] at hrv; cases hrv
          | cons t0 _ =>
            rw [hstk, show spec_123.numResults = 1 from rfl] at hrv; simp only [takeResults, Option.some.injEq] at hrv; subst hrv; rw [hm, hg]
            apply pwpn_i32Const; apply pwpn_i32Eq; apply Wasm.Hoare.pwpn_i32And; apply pwpn_ifElse
            · intro hc; simp [boolToU32] at hc
            · intro _; apply pwpn_nil
              exact hTail _ (by simp [setAt, initLocals, List.getD])
        · obtain ⟨hty0V, hty0Prop⟩ := hty0 hty0z
          refine v_call_expr_tag A hty0V ?_
          apply pwpn_i32Const; apply pwpn_i32Eq; apply Wasm.Hoare.pwpn_i32And; apply pwpn_ifElse
          · intro hc
            have hTag2 : (A.denoteExpr ty0).tag = 2 := by
              cases hb : ((A.denoteExpr ty0).tag == 2)
              · simp [hb, boolToU32] at hc
              · exact beq_iff_eq.mp hb
            have hns := A.expr_node_spec ty0 hty0V
            cases hde : A.denoteExpr ty0 with
            | sort u =>
              rw [hde] at hns
              apply pwpn_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
              refine v_call_expr_a A hty0V ?_
              refine v_call_level_is_zero A fun r0 hr0 => ?_
              apply pwpn_ifElse
              · intro hnz
                have hu0 : u = .zero := by rw [← hns.2.2]; exact hr0 (by intro h; subst h; simp at hnz)
                apply pwpn_i32Const; apply pwpn_ret
                intro _ r hr; simp only [takeResults, Option.some.injEq, List.cons.injEq, and_true] at hr; subst hr
                exact ⟨A, KnotFrame.refl A, hI, fun _ => hty0Prop (by rw [hde, hu0])⟩
              · intro _; apply pwpn_nil
                apply pwpn_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
                refine v_call_expr_a A hty0V ?_
                refine v_call_level_is_nonzero_ro fun _ => ?_
                apply pwpn_ifElse
                · intro _; exact hRet0 A (KnotFrame.refl A) hI (fun _ h => h)
                · intro _; apply pwpn_nil; apply pwpn_nil
                  exact hTail _ (by simp [setAt, initLocals, List.getD])
            | _ => rw [hde] at hTag2; cases hTag2
          · intro _; apply pwpn_nil
            exact hTail _ (by simp [setAt, initLocals, List.getD])
  refine pwpn_call_step_le v_h188 (fun b hb => Option.some.inj (hb.symm.trans v_dec_188)) rfl hBody ?_
  intro cb st' hcb hPost rv hrv
  cases hstk : st'.stack with
  | nil => rw [hstk] at hrv; cases hrv
  | cons r _ =>
    rw [hstk, show spec_188.numResults = 1 from rfl] at hrv
    simp only [takeResults, Option.some.injEq] at hrv; subst hrv
    obtain ⟨A', hF', hI', hP'⟩ := hPost hcb r (by simp [hstk, takeResults])
    exact hk st'.mem st'.globals A' r hF' hI' hP'

-- =============================================================================
-- 2. Real-Bytecode Discharge of `$r2_get_def_decl` (`spec_185`, func 185)
-- =============================================================================

set_option maxRecDepth 8192 in private theorem v_h137_dp : GeneratedVerify.verifyKernelEnv 137 = some spec_137 := rfl
set_option maxRecDepth 8192 in private theorem v_h141_dp : GeneratedVerify.verifyKernelEnv 141 = some spec_141 := rfl
set_option maxRecDepth 8192 in theorem v_h185 : GeneratedVerify.verifyKernelEnv FuncId.r2_get_def_decl = some spec_185 := rfl

theorem v_dec_137 : Decode.decodeBody spec_137.rawBytes = some ⟨0, [.i32Const 0x32800000, .localGet 0, .i32Const 6, .i32Shl, .i32Add, .i32Load 2 0]⟩ := rfl
theorem v_dec_141 : Decode.decodeBody spec_141.rawBytes = some ⟨0, [.i32Const 0x32800018, .localGet 0, .i32Const 6, .i32Shl, .i32Add, .i32Load 2 0]⟩ := rfl

def r2GetDefDeclInstrs : List Instr := [
  .localGet 0, .call 196, .localSet 1,
  .localGet 1, .call 123, .i32Const 3, .i32Ne,
  .ifElse .empty [.i32Const 0, .ret] [],
  .localGet 1, .call 124, .call FuncId.env_find, .localSet 2,
  .localGet 2, .i32Eqz,
  .ifElse .empty [.i32Const 60, .i32Const 1, .i32Store 2 0, .i32Const 0, .ret] [],
  .localGet 2, .call 137, .i32Const 2, .i32Ne,
  .localGet 2, .call 141, .i32Eqz, .i32Or,
  .ifElse .empty [.i32Const 0, .ret] [],
  .localGet 2
]

theorem v_dec_185 : Decode.decodeBody spec_185.rawBytes = some ⟨2, r2GetDefDeclInstrs⟩ := rfl

/-- **Discharged `hGetDefDecl` (`$r2_get_def_decl`, func 185)** directly from real
    `GeneratedVerify.verifyKernelEnv` bytecode when all valid `Const` heads exist in `env`
    (`hConstFound`, making the `0x3C := 1` missing-const store unreachable) and `kind == 2`
    definitions have valid value expressions (`hDefValValid`). -/
theorem v_call_r2_get_def_decl {env : VEnv} {Inv : KnotInv env} {n : Nat}
    (hConstFound : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ cur c ls,
      A.exprValid cur → A.denoteExpr cur = .const c ls → c.toNat < 2097151 ∧ ∃ d, VEnv.find? env c = some d)
    (hDefValValid : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ did : UInt32,
      did ≠ 0 → did.toNat < declMaxEntries → m.read32 (declAddr did) = 2 →
      A.exprValid (m.read32 (declAddr did + 20))) :
    ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ {e : UInt32} (_ : A.exprValid e) {locs rest is Q},
      (∀ m' g' (A' : ArenaValid m' g' env lctx) did, KnotFrame A A' → Inv A' → did.toNat < declMaxEntries →
        (did ≠ 0 → A'.exprValid (m'.read32 (declAddr did + 20))) →
        PWPn GeneratedVerify.verifyKernelEnv n is ⟨locs, g', m', did :: rest⟩ Q) →
      PWPn GeneratedVerify.verifyKernelEnv n (.call FuncId.r2_get_def_decl :: is) ⟨locs, g, m, e :: rest⟩ Q := by
  intro m g lctx A hI e heV locs rest is Q hk
  let Post : CtrlPred := fun c st' => (c = .normal ∨ c = .ret) →
    ∀ did, takeResults 1 st'.stack = some [did] →
      st'.mem = m ∧ st'.globals = g ∧ did.toNat < declMaxEntries ∧
      (did ≠ 0 → A.exprValid (m.read32 (declAddr did + 20)))
  have hRet0 : ∀ {l' Q'}, (∀ st, Post .ret st → Q' .ret st) →
      PWPn GeneratedVerify.verifyKernelEnv n [.i32Const 0, .ret] ⟨l', g, m, []⟩ Q' := by
    intro l' Q' hQ; apply pwpn_i32Const; apply pwpn_ret; apply hQ
    intro _ did hdid; simp only [takeResults, Option.some.injEq, List.cons.injEq, and_true] at hdid; subst hdid
    exact ⟨rfl, rfl, by decide, fun h => absurd rfl h⟩
  have hBody : PWPn GeneratedVerify.verifyKernelEnv n r2GetDefDeclInstrs ⟨initLocals [e], g, m, []⟩ Post := by
    unfold r2GetDefDeclInstrs
    apply pwpn_localGet; simp only [initLocals, List.getD, List.getElem?_cons_zero, Option.getD_some]
    refine v_call_r2_app_head A heV fun cur hcurV => ?_
    apply pwpn_localSet; apply pwpn_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
    refine v_call_expr_tag A hcurV ?_
    apply pwpn_i32Const; apply pwpn_i32Ne; apply pwpn_ifElse
    · intro _; exact hRet0 (fun _ h => h)
    · intro hne3
      have hTag3 : (A.denoteExpr cur).tag = 3 := by
        by_cases h3 : (A.denoteExpr cur).tag = 3
        · exact h3
        · have hb : ((A.denoteExpr cur).tag != 3) = true := by simp [bne, beq_false_of_ne h3]
          simp [hb, boolToU32] at hne3
      have hns := A.expr_node_spec cur hcurV
      cases hde : A.denoteExpr cur with
      | const nm ls =>
        rw [hde] at hns
        apply pwpn_nil; apply pwpn_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
        refine v_call_expr_a A hcurV ?_
        rw [hns.2.1]
        obtain ⟨hnmLt, d0, hd0⟩ := hConstFound A hI cur nm ls hcurV hde
        have hEnvFind : PWP GeneratedVerify.verifyKernelEnv envFindInstrs ⟨initLocals [nm], g, m, []⟩
            (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ did, takeResults 1 st1.stack = some [did] →
              did ≠ 0 ∧ st1.mem = m ∧ st1.globals = g ∧ did.toNat < declMaxEntries) := by
          intro f c st1 hev hcc did htk
          have hevV := hev
          rw [byteEvalInstrs_inferHelper_eq subInferHelperEnv_verifyKernelEnv (by rfl : instrsCallsOnly isInferHelperFn envFindInstrs = true)] at hevV
          by_cases hdid0 : did = 0
          · subst hdid0
            obtain ⟨vf, hstkF⟩ := eval_env_find_stack_singleton A hevV
            rw [hstkF] at htk; have hv0 : vf = 0 := by simpa [takeResults] using htk
            subst hv0
            have hraw : byteExecRaw verticalEnv f rawBody_env_find [nm] g m = some ([0], st1.globals, st1.mem) := by
              unfold byteExecRaw; rw [decode_env_find]; dsimp only; rw [hevV]
              rcases hcc with rfl | rfl <;> simp [hstkF]
            have hnone := Proofs.VerticalMid.env_find_zero_fresh A hnmLt hraw
            rw [hd0] at hnone; cases hnone
          · obtain ⟨hgE, hmE, hdidLt, _⟩ := eval_env_find_found A hevV htk hdid0
            exact ⟨hdid0, hmE, hgE, hdidLt⟩
        refine pwpn_call_step_le (show GeneratedVerify.verifyKernelEnv FuncId.env_find = some { numParams := 1, numResults := 1, rawBytes := rawBody_env_find } from subInferHelperEnv_verifyKernelEnv 223 (by decide))
          (fun b hb => Option.some.inj (hb.symm.trans decode_env_find)) rfl (fun f _ => hEnvFind f) ?_
        intro cbE stE hcbE hPostE rvE hrvE
        cases hstkE : stE.stack with
        | nil => rw [hstkE] at hrvE; cases hrvE
        | cons did _ =>
          rw [hstkE] at hrvE; simp only [takeResults, Option.some.injEq] at hrvE; subst hrvE
          obtain ⟨hdidNe, hmE, hgE, hdidLt⟩ := hPostE hcbE did (by simp [hstkE, takeResults])
          rw [hmE, hgE]
          apply pwpn_localSet; apply pwpn_localGet; apply pwpn_i32Eqz
          simp only [setAt, beq_self_eq_true, ↓reduceIte]
          apply pwpn_ifElse
          · intro hdz
            have h0 : did = 0 := by
              cases hb : (did == 0)
              · simp [hb, boolToU32] at hdz
              · exact beq_iff_eq.mp hb
            exact absurd h0 hdidNe
          · intro _
            apply pwpn_nil
            apply pwpn_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
            have hCall137 : PWPn GeneratedVerify.verifyKernelEnv n
                [.i32Const 0x32800000, .localGet 0, .i32Const 6, .i32Shl, .i32Add, .i32Load 2 0]
                ⟨initLocals [did], g, m, []⟩
                (fun _ s => s.mem = m ∧ s.globals = g ∧ s.stack = [m.read32 (declAddr did)]) := by
              apply pwpn_i32Const; apply pwpn_localGet; apply pwpn_i32Const; apply Wasm.Hoare.pwpn_i32Shl; apply Wasm.Hoare.pwpn_i32Add; apply Wasm.Hoare.pwpn_i32Load
              intro ea hea _; apply pwpn_nil
              have heaEq : ea = declAddr did := by
                unfold effectiveAddr at hea
                simp only [initLocals, List.getD, List.getElem?_cons_zero, Option.getD_some,
                  show (0 : UInt32).toNat = 0 from rfl] at hea
                split at hea <;> cases hea; rw [UInt32.zero_add]; rfl
              subst heaEq; exact ⟨rfl, rfl, rfl⟩
            refine pwpn_call_step_le v_h137_dp (fun b hb => Option.some.inj (hb.symm.trans v_dec_137)) rfl hCall137 ?_
            intro _ stK _ ⟨hmK, hgK, hstkK⟩ rvK hrvK
            rw [hstkK, show spec_137.numResults = 1 from rfl] at hrvK
            simp only [takeResults, Option.some.injEq] at hrvK; subst hrvK; rw [hmK, hgK]
            apply pwpn_i32Const; apply pwpn_i32Ne
            apply pwpn_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
            have hCall141 : PWPn GeneratedVerify.verifyKernelEnv n
                [.i32Const 0x32800018, .localGet 0, .i32Const 6, .i32Shl, .i32Add, .i32Load 2 0]
                ⟨initLocals [did], g, m, []⟩
                (fun _ s => s.mem = m ∧ s.globals = g ∧ ∃ hv, s.stack = [hv]) := by
              apply pwpn_i32Const; apply pwpn_localGet; apply pwpn_i32Const; apply Wasm.Hoare.pwpn_i32Shl; apply Wasm.Hoare.pwpn_i32Add; apply Wasm.Hoare.pwpn_i32Load
              intro _ _ _; apply pwpn_nil; exact ⟨rfl, rfl, _, rfl⟩
            refine pwpn_call_step_le v_h141_dp (fun b hb => Option.some.inj (hb.symm.trans v_dec_141)) rfl hCall141 ?_
            intro _ stH _ ⟨hmH, hgH, hv, hstkH⟩ rvH hrvH
            rw [hstkH, show spec_141.numResults = 1 from rfl] at hrvH
            simp only [takeResults, Option.some.injEq] at hrvH; subst hrvH; rw [hmH, hgH]
            apply pwpn_i32Eqz; apply Wasm.Hoare.pwpn_i32Or; apply pwpn_ifElse
            · intro _; exact hRet0 (fun _ h => h)
            · intro hok
              have hKind2 : m.read32 (declAddr did) = 2 := by
                by_cases hk2 : m.read32 (declAddr did) = 2
                · exact hk2
                · have hb : (m.read32 (declAddr did) != 2) = true := by simp [bne, beq_false_of_ne hk2]
                  simp [hb, boolToU32] at hok
              apply pwpn_nil; apply pwpn_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
              apply pwpn_nil
              intro _ r hr; simp only [takeResults, Option.some.injEq, List.cons.injEq, and_true] at hr; subst hr
              exact ⟨rfl, rfl, hdidLt, fun _ => hDefValValid A hI did hdidNe hdidLt hKind2⟩
      | _ => rw [hde] at hTag3; cases hTag3
  refine pwpn_call_step_le v_h185 (fun b hb => Option.some.inj (hb.symm.trans v_dec_185)) rfl hBody ?_
  intro cb st' hcb hPost rv hrv
  cases hstk : st'.stack with
  | nil => rw [hstk] at hrv; cases hrv
  | cons did _ =>
    rw [hstk, show spec_185.numResults = 1 from rfl] at hrv
    simp only [takeResults, Option.some.injEq] at hrv; subst hrv
    obtain ⟨hm, hg, hlt, hval⟩ := hPost hcb did (by simp [hstk, takeResults])
    rw [hm, hg]
    exact hk m g A did (KnotFrame.refl A) hI hlt hval

end Proofs.VerifyProfile
