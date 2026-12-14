import Proofs.VerifyProfile.AllocSubst
import Proofs.VerifyProfile.CoreDttKnot

/-!
  `Proofs.VerifyProfile.AllocCheck` — Wave 29 Track A2:
  Real-bytecode `PWP` / `PWPn` discharges on `GeneratedVerify.verifyKernelEnv`:
  1. `v_mkConst_pwp` (`spec_67`, `$expr_mk_const(nm, 0, 0)`) — real-bytecode L2 cache hit + miss
     calling `$hash_mix` × 2 and `$expr_intern(3, nm, 0, 0, 0, h, 0, 0)`!
  2. `v_checkType_fast_pwpn` (`spec_246`, `$chk_check_type`) — real-bytecode fast path
     (`$chk_count_lam_forall = 0`) calling `$infer_type` and `$chk_require_def_eq_types`
     directly from `VerifyKnotState env Inv n`!
-/

namespace Proofs.VerifyProfile

open Wasm Wasm.Hoare Kernel Spec Generated.All Generated.Vertical Generated.Decoded
open Proofs.VerticalCore Proofs.VerticalLeaf Proofs.DeclAlloc Proofs.VerticalF2 VerticalSoundnessF2
open Proofs.SubstRec Proofs.VerticalF3 Proofs.CoreDttSound Proofs.WhnfDefEqSound

-- =============================================================================
-- 1. `$expr_mk_const` (`spec_67`, `lvls_len = 0`) on `GeneratedVerify.verifyKernelEnv`
-- =============================================================================

set_option maxRecDepth 8192 in theorem v_h67  : GeneratedVerify.verifyKernelEnv FuncId.expr_mk_const = some spec_67 := rfl
set_option maxRecDepth 8192 in theorem v_h246 : GeneratedVerify.verifyKernelEnv FuncId.chk_check_type = some spec_246 := rfl

/-- L2 0-arg Const cache write region `[0x35210000, 0x35230000)` (8,192 entries × 16 B). -/
def ConstL2CacheRegion : ByteRegion := fun a => 0x35210000 ≤ a ∧ a < 0x35230000

/-- Exact decoded `lvls_len == 0` fast-path prefix of `$expr_mk_const` (`spec_67`). -/
def exprMkConstZeroPrefix : List Instr :=
  [.localGet 2, .i32Eqz,
   .ifElse .empty
     [.i32Const 0x35210000, .localGet 0, .i32Const 0x9E3779B1, .i32Mul,
      .i32Const 0x1FFF, .i32And, .i32Const 4, .i32Shl, .i32Add, .localSet 7,
      .globalGet 14, .i32Const 1, .i32Shl, .localSet 8,
      .localGet 7, .i32Load 2 0, .localGet 0, .i32Eq,
      .ifElse .empty
        [.localGet 7, .i32Load 2 8, .localSet 9,
         .localGet 9, .i32Const 1, .i32Eq, .localGet 9, .localGet 8, .i32Eq, .i32Or,
         .ifElse .empty [.localGet 7, .i32Load 2 4, .ret] []] [],
      .i32Const 0x103, .localGet 0, .call FuncId.hash_mix, .localSet 3,
      .localGet 3, .i32Const 0, .call FuncId.hash_mix, .localSet 3,
      .i32Const 3, .localGet 0, .i32Const 0, .i32Const 0, .i32Const 0,
      .localGet 3, .i32Const 0, .i32Const 0, .call FuncId.expr_intern, .localSet 10,
      .localGet 10,
      .ifElse .empty
        [.localGet 7, .localGet 0, .i32Store 2 0,
         .localGet 7, .localGet 10, .i32Store 2 4,
         .localGet 7, .i32Const 1, .localGet 8, .localGet 10, .globalGet 13, .i32LtU, .select, .i32Store 2 8] [],
      .localGet 10, .ret] []]

set_option maxRecDepth 16384 in
theorem v_dec_67_prefix :
    ∃ rest : List Instr, Decode.decodeBody spec_67.rawBytes = some ⟨8, exprMkConstZeroPrefix ++ rest⟩ :=
  ⟨_, rfl⟩

/-- Real-bytecode `PWP` for `$expr_mk_const(nm, 0, 0)` (`spec_67`) on `GeneratedVerify.verifyKernelEnv`:
    handles BOTH L2 Const cache hit (`0x35210000`) AND miss (`$hash_mix` × 2 + `$expr_intern` + L2 store)! -/
theorem v_mkConst_pwp {env : VEnv} {Inv : KnotInv env}
    (hL2Valid : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ (nm caddr : UInt32),
      0x35210000 ≤ caddr.toNat → caddr.toNat + 16 ≤ 0x35230000 →
      m.read32 caddr = nm →
      (m.read32 (caddr + 8) == 1 || m.read32 (caddr + 8) == (g 14 <<< 1)) = true →
      m.read32 (caddr + 4) ≠ 0 →
      A.exprValid (m.read32 (caddr + 4)) ∧ A.denoteExpr (m.read32 (caddr + 4)) = .const nm [])
    (hL2Mod : ∀ {m m' : ByteMem} {g : Nat → UInt32} {lctx} (A : ArenaValid m g env lctx), Inv A →
      m'.sizeBytes = m.sizeBytes →
      (∀ x : UInt32, ¬ ConstL2CacheRegion x.toNat → m'.read8 x = m.read8 x) →
      ∃ A' : ArenaValid m' g env lctx, KnotFrame A A' ∧ Inv A' ∧ A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr)
    (hInternConst : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ (nm h : UInt32),
      ∃ body, Decode.decodeBody spec_55.rawBytes = some body ∧
        PWP GeneratedVerify.verifyKernelEnv body.instrs ⟨initLocals [3, nm, 0, 0, 0, h, 0, 0], g, m, []⟩
          (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
            ∃ A1 : ArenaValid st1.mem st1.globals env lctx, KnotFrame A A1 ∧ Inv A1 ∧
              (r ≠ 0 → A1.exprValid r ∧ A1.denoteExpr r = .const nm []))) :
    ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ (nm : UInt32),
      ∃ spec body, GeneratedVerify.verifyKernelEnv FuncId.expr_mk_const = some spec ∧
        Decode.decodeBody spec.rawBytes = some body ∧ spec.numParams = 3 ∧ spec.numResults = 1 ∧
        PWP GeneratedVerify.verifyKernelEnv body.instrs ⟨initLocals [nm, 0, 0], g, m, []⟩
          (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
            ∃ A1 : ArenaValid st1.mem st1.globals env lctx, KnotFrame A A1 ∧ Inv A1 ∧
              (r ≠ 0 → A1.exprValid r ∧ A1.denoteExpr r = .const nm [])) := by
  intro m g lctx A hI nm
  obtain ⟨rest, hDec⟩ := v_dec_67_prefix
  refine ⟨spec_67, ⟨8, exprMkConstZeroPrefix ++ rest⟩, v_h67, hDec, rfl, rfl, ?_⟩
  simp only [exprMkConstZeroPrefix, List.cons_append, List.nil_append]
  apply pwp_localGet; apply pwp_i32Eqz; apply pwp_ifElse
  · intro _
    apply pwp_i32Const; apply pwp_localGet; apply pwp_i32Const; apply pwp_i32Mul
    apply pwp_i32Const; apply pwp_i32And; apply pwp_i32Const; apply pwp_i32Shl; apply pwp_i32Add; apply pwp_localSet
    apply pwp_globalGet; apply pwp_i32Const; apply pwp_i32Shl; apply pwp_localSet
    let ca : UInt32 := (0x35210000 : UInt32) + (((nm * 0x9E3779B1) &&& 0x1FFF) <<< (4 &&& 31))
    have hcaBnd : 0x35210000 ≤ ca.toNat ∧ ca.toNat + 16 ≤ 0x35230000 := by
      have hm : ((nm * 0x9E3779B1) &&& (0x1FFF : UInt32)).toNat ≤ 0x1FFF := Nat.le_trans Nat.and_le_right (by decide)
      have hsh : (((nm * 0x9E3779B1) &&& (0x1FFF : UInt32)) <<< ((4 : UInt32) &&& 31)).toNat =
          ((nm * 0x9E3779B1) &&& (0x1FFF : UInt32)).toNat * 16 := by
        rw [UInt32.toNat_shiftLeft, show ((4 : UInt32) &&& 31).toNat % 32 = 4 by decide, Nat.shiftLeft_eq]; omega
      dsimp only [ca]; rw [UInt32.toNat_add, hsh, show (0x35210000 : UInt32).toNat = 0x35210000 from rfl]; omega
    have hEff : ∀ {ea base off : UInt32}, effectiveAddr base off = some ea → ea.toNat = base.toNat + off.toNat := by
      intro ea base off h; unfold effectiveAddr at h; split at h
      · cases h; rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega
      · cases h
    -- Shared miss path: `$hash_mix` × 2 -> `$expr_intern` -> L2 cache store -> return
    have hMiss : ∀ {locs : Nat → UInt32}, locs 0 = nm → locs 7 = ca →
        PWP GeneratedVerify.verifyKernelEnv
          [.i32Const 0x103, .localGet 0, .call FuncId.hash_mix, .localSet 3,
           .localGet 3, .i32Const 0, .call FuncId.hash_mix, .localSet 3,
           .i32Const 3, .localGet 0, .i32Const 0, .i32Const 0, .i32Const 0,
           .localGet 3, .i32Const 0, .i32Const 0, .call FuncId.expr_intern, .localSet 10,
           .localGet 10,
           .ifElse .empty
             [.localGet 7, .localGet 0, .i32Store 2 0,
              .localGet 7, .localGet 10, .i32Store 2 4,
              .localGet 7, .i32Const 1, .localGet 8, .localGet 10, .globalGet 13, .i32LtU, .select, .i32Store 2 8] [],
           .localGet 10, .ret] ⟨locs, g, m, []⟩
          (fun c st1 => match c with
            | .normal | .br 0 => PWP GeneratedVerify.verifyKernelEnv rest st1 (fun cc st2 => (cc = .normal ∨ cc = .ret) →
                ∀ r, takeResults 1 st2.stack = some [r] → ∃ A1 : ArenaValid st2.mem st2.globals env lctx, KnotFrame A A1 ∧ Inv A1 ∧ (r ≠ 0 → A1.exprValid r ∧ A1.denoteExpr r = .const nm []))
            | .br (d + 1) => (Control.br d = Control.normal ∨ Control.br d = Control.ret) → ∀ r, takeResults 1 st1.stack = some [r] → ∃ A1 : ArenaValid st1.mem st1.globals env lctx, KnotFrame A A1 ∧ Inv A1 ∧ (r ≠ 0 → A1.exprValid r ∧ A1.denoteExpr r = .const nm [])
            | .ret => (Control.ret = Control.normal ∨ Control.ret = Control.ret) → ∀ r, takeResults 1 st1.stack = some [r] → ∃ A1 : ArenaValid st1.mem st1.globals env lctx, KnotFrame A A1 ∧ Inv A1 ∧ (r ≠ 0 → A1.exprValid r ∧ A1.denoteExpr r = .const nm [])) := by
      intro locs hl0 hl7
      apply pwp_i32Const; apply pwp_localGet; refine v_call_hash_mix fun _ => ?_; apply pwp_localSet
      apply pwp_localGet; apply pwp_i32Const; refine v_call_hash_mix fun h2 => ?_; apply pwp_localSet
      apply pwp_i32Const; apply pwp_localGet; apply pwp_i32Const; apply pwp_i32Const; apply pwp_i32Const
      apply pwp_localGet; apply pwp_i32Const; apply pwp_i32Const
      simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl0]
      obtain ⟨bd55, hDec55, hPwp55⟩ := hInternConst A hI nm h2
      refine pwp_call_raw v_h55 hDec55 rfl (hPwp55.weaken fun cb st1 hPost hcb rv hrv => ?_)
      cases hstk : st1.stack with
      | nil => rw [hstk, show spec_55.numResults = 1 from rfl] at hrv; cases hrv
      | cons res _ =>
        rw [hstk, show spec_55.numResults = 1 from rfl] at hrv
        simp only [takeResults, Option.some.injEq] at hrv; subst hrv
        obtain ⟨A1, hKF1, hI1, hResOk⟩ := hPost hcb res (by simp [hstk, takeResults])
        apply pwp_localSet; apply pwp_localGet; apply pwp_ifElse
        · intro _
          apply pwp_localGet; apply pwp_localGet; apply pwp_i32Store; intro ea0 hea0 _ m1 hm1
          apply pwp_localGet; apply pwp_localGet; apply pwp_i32Store; intro ea4 hea4 _ m2 hm2
          apply pwp_localGet; apply pwp_i32Const; apply pwp_localGet; apply pwp_localGet; apply pwp_globalGet
          apply pwp_i32LtU; apply pwp_select; apply pwp_i32Store; intro ea8 hea8 _ m3 hm3
          apply pwp_nil; apply pwp_localGet; apply pwp_ret
          intro _ r htk
          simp only [setAt, beq_self_eq_true, ↓reduceIte,
            takeResults, Option.some.injEq, List.cons.injEq, and_true] at htk; subst htk
          have h0 := hEff hea0; have h4 := hEff hea4; have h8 := hEff hea8
          simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl7,
            show (0 : UInt32).toNat = 0 from rfl, show (4 : UInt32).toNat = 4 from rfl,
            show (8 : UInt32).toNat = 8 from rfl] at h0 h4 h8
          have hsz3 : m3.sizeBytes = st1.mem.sizeBytes :=
            (ByteMem.store32_sizeBytes hm3).trans ((ByteMem.store32_sizeBytes hm2).trans (ByteMem.store32_sizeBytes hm1))
          have hdisj3 : ∀ x : UInt32, ¬ ConstL2CacheRegion x.toNat → m3.read8 x = st1.mem.read8 x := fun x hx => by
            unfold ConstL2CacheRegion at hx
            exact (ByteMem.read8_store32_disjoint hm3 (a := x) (by omega) (by omega)).trans
              ((ByteMem.read8_store32_disjoint hm2 (a := x) (by omega) (by omega)).trans
               (ByteMem.read8_store32_disjoint hm1 (a := x) (by omega) (by omega)))
          obtain ⟨A2, hKF2, hI2, hEV2, hDE2⟩ := hL2Mod A1 hI1 hsz3 hdisj3
          refine ⟨A2, KnotFrame.trans hKF1 hKF2, hI2, fun hne => ?_⟩
          obtain ⟨hV, hD⟩ := hResOk hne
          exact ⟨by rw [hEV2]; exact hV, by rw [hDE2]; exact hD⟩
        · intro _; apply pwp_nil; apply pwp_localGet; apply pwp_ret
          intro _ r htk
          simp only [setAt, beq_self_eq_true, ↓reduceIte,
            takeResults, Option.some.injEq, List.cons.injEq, and_true] at htk; subst htk
          exact ⟨A1, hKF1, hI1, hResOk⟩
    apply pwp_localGet; apply pwp_i32Load; intro eaC heaC _; apply pwp_localGet; apply pwp_i32Eq; apply pwp_ifElse
    · intro hNmEq
      have hEaC : eaC = ca := by
        unfold effectiveAddr at heaC; split at heaC <;> cases heaC
        simp only [setAt, initLocals, List.getD, List.getElem?_cons_zero, Option.getD_some,
          beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, UInt32.zero_add]; rfl
      subst hEaC
      have hReadNm : m.read32 ca = nm := by
        simp only [setAt, initLocals, List.getD, List.getElem?_cons_zero, Option.getD_some,
          Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, boolToU32] at hNmEq
        cases hb : (m.read32 ca == nm) with
        | true => exact beq_iff_eq.mp hb
        | false => simp [hb] at hNmEq
      apply pwp_localGet; apply pwp_i32Load; intro ea8 hea8 _; apply pwp_localSet
      apply pwp_localGet; apply pwp_i32Const; apply pwp_i32Eq
      apply pwp_localGet; apply pwp_localGet; apply pwp_i32Eq; apply pwp_i32Or; apply pwp_ifElse
      · intro hEpOk
        have hEa8 : ea8 = ca + 8 := by
          unfold effectiveAddr at hea8; split at hea8 <;> cases hea8
          rw [UInt32.add_comm]; simp only [setAt, initLocals, List.getD, List.getElem?_cons_zero, Option.getD_some,
            beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; rfl
        subst hEa8
        have hEpB : (m.read32 (ca + 8) == 1 || m.read32 (ca + 8) == (g 14 <<< 1)) = true := by
          have h1 : ((1 : UInt32) &&& 31) = 1 := rfl
          simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, h1] at hEpOk
          cases hb1 : (m.read32 (ca + 8) == 1) <;> cases hb2 : (m.read32 (ca + 8) == (g 14 <<< 1)) <;> simp [hb1, hb2, boolToU32] at hEpOk ⊢
        apply pwp_localGet; apply pwp_i32Load; intro ea4 hea4 _; apply pwp_ret
        have hEa4 : ea4 = ca + 4 := by
          unfold effectiveAddr at hea4; split at hea4 <;> cases hea4
          rw [UInt32.add_comm]; simp only [setAt, initLocals, List.getD, List.getElem?_cons_zero, Option.getD_some,
            beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; rfl
        subst hEa4
        intro _ r htk
        simp only [takeResults, Option.some.injEq, List.cons.injEq, and_true] at htk; subst htk
        exact ⟨A, KnotFrame.refl A, hI, fun hne => hL2Valid A hI nm ca hcaBnd.1 hcaBnd.2 hReadNm hEpB hne⟩
      · intro _; apply pwp_nil; apply pwp_nil
        refine hMiss ?_ ?_ <;> rfl
    · intro _; apply pwp_nil
      refine hMiss ?_ ?_ <;> rfl
  · intro hNe0
    simp [initLocals, List.getD, boolToU32] at hNe0

-- =============================================================================
-- 2. `$chk_check_type` (`spec_246`) Non-(Lam, ForallE) Fast-Path `PWPn`
-- =============================================================================

private theorem v_spec246_raw : spec_246.rawBytes = rawBody_chk_check_type := rfl

/-- Real-bytecode `PWPn` for the non-(Lam, ForallE) fast path of `$chk_check_type` (`spec_246`)
    on `GeneratedVerify.verifyKernelEnv`: calls `$infer_type(e)` and `$chk_require_def_eq_types(valTy, ty)`
    directly from `VerifyKnotState env Inv n`! -/
theorem v_checkType_fast_pwpn {env : VEnv} {Inv : KnotInv env} {n : Nat}
    (KS : VerifyKnotState env Inv n)
    (hCount0 : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ (e ty : UInt32),
      A.exprValid e → A.exprValid ty →
      (A.denoteExpr e).tag ≠ 5 ∨ (A.denoteExpr ty).tag ≠ 6 →
      ∀ {locs rest is Q},
        PWPn GeneratedVerify.verifyKernelEnv (n + 1) is ⟨locs, g, m, (0 : UInt32) :: rest⟩ Q →
        PWPn GeneratedVerify.verifyKernelEnv (n + 1) (.call FuncId.chk_count_lam_forall :: is) ⟨locs, g, m, ty :: e :: rest⟩ Q)
    (hReqDefEq : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ (t1 t2 : UInt32),
      A.exprValid t1 → A.exprValid t2 →
      ∀ {locs rest is Q},
        (∀ m1 g1 r, (r ≠ 0 → ∃ A1 : ArenaValid m1 g1 env lctx, KnotFrame A A1 ∧ Inv A1 ∧
            Spec.IsDefEq env lctx (A.denoteExpr t1) (A.denoteExpr t2)) →
          PWPn GeneratedVerify.verifyKernelEnv n is ⟨locs, g1, m1, r :: rest⟩ Q) →
        PWPn GeneratedVerify.verifyKernelEnv n (.call FuncId.chk_require_def_eq_types :: is) ⟨locs, g, m, t2 :: t1 :: rest⟩ Q)
    {m g lctx} (A : ArenaValid m g env lctx) (hI : Inv A) (e ty : UInt32)
    (heV : A.exprValid e) (htyV : A.exprValid ty)
    (htySort : ∃ u : VLevel, Spec.HasType env lctx (A.denoteExpr ty) (.sort u))
    (hReady : InferReady0 g (A.denoteExpr e))
    (hNotPair : (A.denoteExpr e).tag ≠ 5 ∨ (A.denoteExpr ty).tag ≠ 6) :
    ∃ spec body, GeneratedVerify.verifyKernelEnv FuncId.chk_check_type = some spec ∧
      Decode.decodeBody spec.rawBytes = some body ∧ spec.numParams = 2 ∧ spec.numResults = 1 ∧
      PWPn GeneratedVerify.verifyKernelEnv (n + 1) body.instrs ⟨initLocals [e, ty], g, m, []⟩
        (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] → r ≠ 0 →
          ∃ A1 : ArenaValid st1.mem st1.globals env lctx, KnotFrame A A1 ∧ Inv A1 ∧
            Spec.HasType env lctx (A.denoteExpr e) (A.denoteExpr ty)) := by
  obtain ⟨rest, hDec⟩ := decode_chk_check_type_prefix
  refine ⟨spec_246, ⟨12, chkCheckTypePrefix ++ rest⟩, v_h246, by rw [v_spec246_raw]; exact hDec, rfl, rfl, ?_⟩
  simp only [chkCheckTypePrefix, List.cons_append, List.nil_append]
  apply pwpn_localGet; apply pwpn_localGet
  simp only [initLocals, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  refine hCount0 A hI e ty heV htyV hNotPair ?_
  apply pwpn_localSet; apply pwpn_localGet; apply pwpn_i32Eqz; apply pwpn_ifElse
  · intro _
    apply pwpn_localGet
    simp only [setAt, initLocals, List.getD, List.getElem?_cons_zero, Option.getD_some,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    refine pwpn_call_step_any v_h244 rfl (fun bd hdec => KS.inferType A hI e heV hReady bd hdec) ?_
    intro cbI stI hcbI hPostI rvI hrvI
    cases hstkI : stI.stack with
    | nil => rw [hstkI, show spec_244.numResults = 1 from rfl] at hrvI; cases hrvI
    | cons valTy _ =>
      rw [hstkI, show spec_244.numResults = 1 from rfl] at hrvI; simp only [takeResults, Option.some.injEq] at hrvI; subst hrvI
      apply pwpn_localSet; apply pwpn_localGet; apply pwpn_i32Eqz; apply pwpn_ifElse
      · intro _; apply pwpn_i32Const; apply pwpn_ret
        intro _ r htk hne
        simp only [takeResults, Option.some.injEq, List.cons.injEq, and_true] at htk; exact absurd htk.symm hne
      · intro hValNz
        have hValNe : valTy ≠ 0 := by
          simp only [setAt, beq_self_eq_true, ↓reduceIte, boolToU32] at hValNz
          intro h0; subst h0; simp at hValNz
        obtain ⟨A1, hKF1, hI1, hValV1, hHas1⟩ := hPostI hcbI valTy (by simp [hstkI, takeResults]) hValNe
        obtain ⟨htyV1, htyD1⟩ := hKF1.1.1 ty htyV
        apply pwpn_nil; apply pwpn_localGet; apply pwpn_localGet
        simp only [setAt, initLocals, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
        refine hReqDefEq A1 hI1 valTy ty hValV1 htyV1 fun m2 g2 r hEq => ?_
        apply pwpn_ret
        intro _ r' htk hne
        simp only [takeResults, Option.some.injEq, List.cons.injEq, and_true] at htk; subst htk
        obtain ⟨A2, hKF2, hI2, hDefEq⟩ := hEq hne
        rw [htyD1] at hDefEq
        obtain ⟨u, hu⟩ := htySort
        exact ⟨A2, KnotFrame.trans hKF1 hKF2, hI2, Spec.HasType.conv hHas1 hDefEq hu⟩
  · intro h0; simp [setAt, boolToU32] at h0

end Proofs.VerifyProfile
