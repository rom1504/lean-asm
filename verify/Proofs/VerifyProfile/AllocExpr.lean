import Proofs.VerifyProfile.AllocLevel
import Proofs.ArenaAlloc.ExprHelpers

/-!
  `Proofs.VerifyProfile.AllocExpr` — Wave 29 Track A2:
  Real-bytecode `PWP` discharges for expression constructors & `SpaArgsLayout` lifting
  on `GeneratedVerify.verifyKernelEnv`:
  1. `SpaArgsLayout.of_knotFrame_spA` — universal Work-Stack-A `[0x3A000000, 0x3B000000)` frame lift
  2. `v_call_hash_mix` (`spec_20`, `$hash_mix`) — 0-assumption pure arithmetic `PWP`
  3. `v_mkFVar_pwp` (`spec_65`, `$expr_mk_fvar`)
  4. `v_mkSort_pwp` (`spec_66`, `$expr_mk_sort`)
  5. `v_mkForall_pwp` (`spec_73`, `$expr_mk_forall`)
  6. `v_mkApp_spa_pwp` (`spec_70`, `$expr_mk_app` preserving `SpaArgsLayout`)
-/

namespace Proofs.VerifyProfile

open Wasm Wasm.Hoare Kernel Spec Generated.All Generated.Vertical Generated.Decoded
open Proofs.VerticalCore Proofs.VerticalLeaf Proofs.DeclAlloc Proofs.VerticalF2 Proofs.VerticalF3
open Proofs.CoreDttSound Proofs.WhnfDefEqSound

-- =============================================================================
-- 1. Universal `SpaArgsLayout` Preservation Across Any Non-Work-Stack-A Write
-- =============================================================================

/-- Any `KnotFrame A A'` whose memory agrees on Work Stack A `[0x3A000000, 0x3B000000)`
    preserves `SpaArgsLayout`! Immediately lifts `mkApp`, `instantiate1`, and `instRevClosed`
    into their `_spa_pwp` forms. -/
theorem SpaArgsLayout.of_knotFrame_spA {m m' : ByteMem} {g g' : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    {A : ArenaValid m g env lctx} {A' : ArenaValid m' g' env lctx}
    (hKF : KnotFrame A A') (hAgA : memAgreeOn m m' 0x3A000000 0x3B000000)
    {spRec spEnd : UInt32} {args : List VExpr}
    (hLo : 0x3A000000 ≤ spRec.toNat) (hHi : spEnd.toNat ≤ 0x3B000000)
    (hSpa : SpaArgsLayout A spRec spEnd args) :
    SpaArgsLayout A' spRec spEnd args := by
  obtain ⟨hLe, hDiff, hLen, hSlots⟩ := hSpa
  refine ⟨hLe, hDiff, hLen, fun k v hk => ?_⟩
  have hkLt : k < args.length := by
    cases h : args[k]? with
    | none => rw [h] at hk; cases hk
    | some _ => exact (List.getElem?_eq_some_iff.mp hk).1
  have hSh : (UInt32.ofNat (k + 1) <<< 2).toNat = (k + 1) * 4 := by
    have hk1 : (UInt32.ofNat (k + 1)).toNat = k + 1 := by simp; omega
    rw [UInt32.toNat_shiftLeft, show (2 : UInt32).toNat % 32 = 2 by decide, Nat.shiftLeft_eq, hk1]; omega
  have hSubLe : UInt32.ofNat (k + 1) <<< 2 ≤ spEnd :=
    UInt32.le_iff_toNat_le.mpr (by rw [hSh]; omega)
  have hAddrNat : (spEnd - (UInt32.ofNat (k + 1) <<< 2)).toNat = spEnd.toNat - (k + 1) * 4 := by
    rw [UInt32.toNat_sub_of_le _ _ hSubLe, hSh]
  have hr32 : m'.read32 (spEnd - (UInt32.ofNat (k + 1) <<< 2)) =
      m.read32 (spEnd - (UInt32.ofNat (k + 1) <<< 2)) := by
    have h8 : ∀ off : UInt32, off.toNat < 4 →
        m'.read8 (spEnd - (UInt32.ofNat (k + 1) <<< 2) + off) =
        m.read8 (spEnd - (UInt32.ofNat (k + 1) <<< 2) + off) := fun off hoff =>
      (hAgA _ (by rw [UInt32.toNat_add, hAddrNat]; omega) (by rw [UInt32.toNat_add, hAddrNat]; omega)).symm
    have h0 := h8 0 (by decide); simp only [UInt32.add_zero] at h0
    exact ByteMem.read32_eq_of_read8_eq h0 (h8 1 (by decide)) (h8 2 (by decide)) (h8 3 (by decide))
  obtain ⟨hne, hv, hd⟩ := hSlots k v hk
  rw [hr32]
  obtain ⟨hv', hd'⟩ := hKF.1.1 _ hv
  exact ⟨hne, hv', hd'.trans hd⟩

-- =============================================================================
-- 2. `$hash_mix` (`spec_20`) — 0-Assumption Pure Arithmetic `PWP`
-- =============================================================================

set_option maxRecDepth 8192 in theorem v_h20 : GeneratedVerify.verifyKernelEnv FuncId.hash_mix = some spec_20 := rfl
set_option maxRecDepth 8192 in theorem v_h55 : GeneratedVerify.verifyKernelEnv FuncId.expr_intern = some spec_55 := rfl
set_option maxRecDepth 8192 in theorem v_h63 : GeneratedVerify.verifyKernelEnv FuncId.expr_mk_unary_cached = some spec_63 := rfl
set_option maxRecDepth 8192 in theorem v_h65 : GeneratedVerify.verifyKernelEnv FuncId.expr_mk_fvar = some spec_65 := rfl
set_option maxRecDepth 8192 in theorem v_h66 : GeneratedVerify.verifyKernelEnv FuncId.expr_mk_sort = some spec_66 := rfl
set_option maxRecDepth 8192 in theorem v_h70 : GeneratedVerify.verifyKernelEnv FuncId.expr_mk_app = some GeneratedVerify.spec_70 := rfl
set_option maxRecDepth 8192 in theorem v_h73 : GeneratedVerify.verifyKernelEnv FuncId.expr_mk_forall = some spec_73 := rfl

/-- Zero-assumption real-bytecode `PWP` for `$hash_mix` (`spec_20`) on `GeneratedVerify.verifyKernelEnv`. -/
theorem v_call_hash_mix {m : ByteMem} {g : Nat → UInt32} {a b : UInt32} {locs rest is Q}
    (hk : ∀ h : UInt32, PWP GeneratedVerify.verifyKernelEnv is ⟨locs, g, m, h :: rest⟩ Q) :
    PWP GeneratedVerify.verifyKernelEnv (.call FuncId.hash_mix :: is) ⟨locs, g, m, b :: a :: rest⟩ Q := by
  refine pwp_call v_h20 Proofs.ArenaAlloc.decode_spec_20 rfl
    ((Proofs.ArenaAlloc.hash_mix_triple GeneratedVerify.verifyKernelEnv a b g m _ rfl).toPWP) ?_
  rintro st1 ⟨hstk, hg, hm⟩ rv hrv
  rw [hstk, show spec_20.numResults = 1 from rfl] at hrv
  simp only [takeResults, Option.some.injEq] at hrv; subst hrv; rw [hg, hm]; exact hk _

-- =============================================================================
-- 3. Unified `$expr_mk_unary_cached` (`spec_63`) & `$expr_intern` (`spec_55`) Contracts
-- =============================================================================

/-- Unified `$expr_mk_unary_cached` (`spec_63`) contract over `KnotFrame` + `Inv` on `verifyKernelEnv`. -/
def ExprMkUnaryCachedKF (env : VEnv) (Inv : KnotInv env) : Prop :=
  ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A →
    ∀ (tag arg lbr flags cacheBase cacheCap : UInt32) (resExpr : VExpr),
      ((tag = 1 ∧ lbr = 0 ∧ flags = 1 ∧ cacheBase = 0x35200000 ∧ cacheCap = 512 ∧ resExpr = .fvar arg) ∨
       (tag = 2 ∧ A.lvlValid arg ∧ lbr = 0 ∧
        flags = ((m.read8 ((0x37400000 : UInt32) + arg)).toUInt32 <<< 1) ∧
        cacheBase = 0x35201800 ∧ cacheCap = 256 ∧ resExpr = .sort (A.denoteLevel arg))) →
      ∃ body, Decode.decodeBody spec_63.rawBytes = some body ∧
        PWP GeneratedVerify.verifyKernelEnv body.instrs ⟨initLocals [tag, arg, lbr, flags, cacheBase, cacheCap], g, m, []⟩
          (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
            ∃ A1 : ArenaValid st1.mem st1.globals env lctx,
              KnotFrame A A1 ∧ Inv A1 ∧ A1.exprValid r ∧ A1.denoteExpr r = resExpr)

/-- Unified `$expr_intern` (`spec_55`) contract over `KnotFrame` + `Inv` on `verifyKernelEnv`. -/
def ExprInternKF (env : VEnv) (Inv : KnotInv env) : Prop :=
  ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A →
    ∀ (tag a b c d h lbr flags : UInt32) (resExpr : VExpr),
      (tag = 6 ∧ A.exprValid b ∧ A.exprValid c ∧ lbr = 0 ∧ flags = 0 ∧
       resExpr = .forallE a (A.denoteExpr b) (A.denoteExpr c) d) →
      ∃ body, Decode.decodeBody spec_55.rawBytes = some body ∧
        PWP GeneratedVerify.verifyKernelEnv body.instrs ⟨initLocals [tag, a, b, c, d, h, lbr, flags], g, m, []⟩
          (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
            ∃ A1 : ArenaValid st1.mem st1.globals env lctx,
              KnotFrame A A1 ∧ Inv A1 ∧ A1.exprValid r ∧ A1.denoteExpr r = resExpr)

-- =============================================================================
-- 4. `$expr_mk_fvar` (`spec_65`), `$expr_mk_sort` (`spec_66`), `$expr_mk_forall` (`spec_73`)
-- =============================================================================

theorem v_dec_65 : Decode.decodeBody spec_65.rawBytes =
    some ⟨0, [.i32Const 1, .localGet 0, .i32Const 0, .i32Const 1, .i32Const 0x35200000, .i32Const 512,
              .call FuncId.expr_mk_unary_cached]⟩ := rfl

theorem v_dec_66 : Decode.decodeBody spec_66.rawBytes =
    some ⟨0, [.i32Const 2, .localGet 0, .i32Const 0,
              .localGet 0, .i32Load8U 0 0x37400000, .i32Const 1, .i32Shl,
              .i32Const 0x35201800, .i32Const 256,
              .call FuncId.expr_mk_unary_cached]⟩ := rfl

theorem v_dec_73 : Decode.decodeBody spec_73.rawBytes =
    some ⟨1, [.i32Const 0x106, .localGet 0, .call FuncId.hash_mix, .localSet 4,
              .localGet 4, .localGet 1, .call FuncId.hash_mix, .localSet 4,
              .localGet 4, .localGet 2, .call FuncId.hash_mix, .localSet 4,
              .localGet 4, .localGet 3, .call FuncId.hash_mix, .localSet 4,
              .i32Const 6, .localGet 0, .localGet 1, .localGet 2, .localGet 3,
              .localGet 4, .i32Const 0, .i32Const 0, .call FuncId.expr_intern]⟩ := rfl

/-- Real-bytecode `PWP` for `$expr_mk_fvar` (`spec_65`, 19 B) on `GeneratedVerify.verifyKernelEnv`. -/
theorem v_mkFVar_pwp {env : VEnv} {Inv : KnotInv env} (hU : ExprMkUnaryCachedKF env Inv) :
    ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ (fid : UInt32),
      ∃ spec body, GeneratedVerify.verifyKernelEnv FuncId.expr_mk_fvar = some spec ∧
        Decode.decodeBody spec.rawBytes = some body ∧ spec.numParams = 1 ∧ spec.numResults = 1 ∧
        PWP GeneratedVerify.verifyKernelEnv body.instrs ⟨initLocals [fid], g, m, []⟩
          (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
            ∃ A1 : ArenaValid st1.mem st1.globals env lctx, KnotFrame A A1 ∧ Inv A1 ∧
              A1.exprValid r ∧ A1.denoteExpr r = .fvar fid) := by
  intro m g lctx A hI fid
  refine ⟨spec_65, _, v_h65, v_dec_65, rfl, rfl, ?_⟩
  apply pwp_i32Const; apply pwp_localGet; apply pwp_i32Const; apply pwp_i32Const; apply pwp_i32Const; apply pwp_i32Const
  obtain ⟨bd, hDec, hPwp⟩ := hU A hI 1 fid 0 1 0x35200000 512 (.fvar fid) (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
  refine pwp_call_raw v_h63 hDec rfl (hPwp.weaken fun cb st1 hPost hcb rv hrv => ?_)
  cases hstk : st1.stack with
  | nil => rw [hstk, show spec_63.numResults = 1 from rfl] at hrv; cases hrv
  | cons r _ =>
    rw [hstk, show spec_63.numResults = 1 from rfl] at hrv
    simp only [takeResults, Option.some.injEq] at hrv; subst hrv
    apply pwp_nil; intro _ r' htk
    simp only [List.append_nil, takeResults, Option.some.injEq, List.cons.injEq, and_true] at htk; subst htk
    exact hPost hcb r (by simp [hstk, takeResults])

/-- Real-bytecode `PWP` for `$expr_mk_sort` (`spec_66`, 24 B) on `GeneratedVerify.verifyKernelEnv`. -/
theorem v_mkSort_pwp {env : VEnv} {Inv : KnotInv env} (hU : ExprMkUnaryCachedKF env Inv) :
    ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ (u : UInt32), A.lvlValid u →
      ∃ spec body, GeneratedVerify.verifyKernelEnv FuncId.expr_mk_sort = some spec ∧
        Decode.decodeBody spec.rawBytes = some body ∧ spec.numParams = 1 ∧ spec.numResults = 1 ∧
        PWP GeneratedVerify.verifyKernelEnv body.instrs ⟨initLocals [u], g, m, []⟩
          (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
            ∃ A1 : ArenaValid st1.mem st1.globals env lctx, KnotFrame A A1 ∧ Inv A1 ∧
              A1.exprValid r ∧ A1.denoteExpr r = .sort (A.denoteLevel u)) := by
  intro m g lctx A hI u huV
  refine ⟨spec_66, _, v_h66, v_dec_66, rfl, rfl, ?_⟩
  apply pwp_i32Const; apply pwp_localGet; apply pwp_i32Const
  apply pwp_localGet; apply pwp_i32Load8U; intro ea hea _
  have heaEq : ea = (0x37400000 : UInt32) + u := by
    unfold effectiveAddr at hea; split at hea <;> cases hea; rfl
  subst heaEq
  apply pwp_i32Const; apply pwp_i32Shl; apply pwp_i32Const; apply pwp_i32Const
  have h1 : ((1 : UInt32) &&& 31) = 1 := rfl
  simp only [initLocals, List.getD, List.getElem?_cons_zero, Option.getD_some, h1]
  obtain ⟨bd, hDec, hPwp⟩ := hU A hI 2 u 0 ((m.read8 ((0x37400000 : UInt32) + u)).toUInt32 <<< 1)
    0x35201800 256 (.sort (A.denoteLevel u)) (Or.inr ⟨rfl, huV, rfl, rfl, rfl, rfl, rfl⟩)
  refine pwp_call_raw v_h63 hDec rfl (hPwp.weaken fun cb st1 hPost hcb rv hrv => ?_)
  cases hstk : st1.stack with
  | nil => rw [hstk, show spec_63.numResults = 1 from rfl] at hrv; cases hrv
  | cons r _ =>
    rw [hstk, show spec_63.numResults = 1 from rfl] at hrv
    simp only [takeResults, Option.some.injEq] at hrv; subst hrv
    apply pwp_nil; intro _ r' htk
    simp only [List.append_nil, takeResults, Option.some.injEq, List.cons.injEq, and_true] at htk; subst htk
    exact hPost hcb r (by simp [hstk, takeResults])

/-- Real-bytecode `PWP` for `$expr_mk_forall` (`spec_73`, 43 B) on `GeneratedVerify.verifyKernelEnv`. -/
theorem v_mkForall_pwp {env : VEnv} {Inv : KnotInv env} (hEI : ExprInternKF env Inv) :
    ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ (nm dom bd bi : UInt32), A.exprValid dom → A.exprValid bd →
      ∃ spec body, GeneratedVerify.verifyKernelEnv FuncId.expr_mk_forall = some spec ∧
        Decode.decodeBody spec.rawBytes = some body ∧ spec.numParams = 4 ∧ spec.numResults = 1 ∧
        PWP GeneratedVerify.verifyKernelEnv body.instrs ⟨initLocals [nm, dom, bd, bi], g, m, []⟩
          (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
            ∃ A1 : ArenaValid st1.mem st1.globals env lctx, KnotFrame A A1 ∧ Inv A1 ∧
              A1.exprValid r ∧ A1.denoteExpr r = .forallE nm (A.denoteExpr dom) (A.denoteExpr bd) bi) := by
  intro m g lctx A hI nm dom bd bi hdom hbd
  refine ⟨spec_73, _, v_h73, v_dec_73, rfl, rfl, ?_⟩
  apply pwp_i32Const; apply pwp_localGet; refine v_call_hash_mix fun _ => ?_; apply pwp_localSet
  apply pwp_localGet; apply pwp_localGet; refine v_call_hash_mix fun _ => ?_; apply pwp_localSet
  apply pwp_localGet; apply pwp_localGet; refine v_call_hash_mix fun _ => ?_; apply pwp_localSet
  apply pwp_localGet; apply pwp_localGet; refine v_call_hash_mix fun h4 => ?_; apply pwp_localSet
  apply pwp_i32Const; apply pwp_localGet; apply pwp_localGet; apply pwp_localGet; apply pwp_localGet
  apply pwp_localGet; apply pwp_i32Const; apply pwp_i32Const
  simp only [setAt, initLocals, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨bd55, hDec55, hPwp55⟩ := hEI A hI 6 nm dom bd bi h4 0 0 (.forallE nm (A.denoteExpr dom) (A.denoteExpr bd) bi)
    ⟨rfl, hdom, hbd, rfl, rfl, rfl⟩
  refine pwp_call_raw v_h55 hDec55 rfl (hPwp55.weaken fun cb st1 hPost hcb rv hrv => ?_)
  cases hstk : st1.stack with
  | nil => rw [hstk, show spec_55.numResults = 1 from rfl] at hrv; cases hrv
  | cons r _ =>
    rw [hstk, show spec_55.numResults = 1 from rfl] at hrv
    simp only [takeResults, Option.some.injEq] at hrv; subst hrv
    apply pwp_nil; intro _ r' htk
    simp only [List.append_nil, takeResults, Option.some.injEq, List.cons.injEq, and_true] at htk; subst htk
    exact hPost hcb r (by simp [hstk, takeResults])

-- =============================================================================
-- 5. `mkApp_spa_pwp` Lift via `SpaArgsLayout.of_knotFrame_spA`
-- =============================================================================

/-- Lifts any `$expr_mk_app` (`spec_70`) `PWP` that preserves `g 9` and Work Stack A
    `[0x3A000000, 0x3B000000)` directly into `VerifyClosedAllocSubstOps.mkApp_spa_pwp`! -/
theorem v_mkApp_spa_pwp {env : VEnv} {Inv : KnotInv env}
    (hSpABounds : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → 0x3A000000 ≤ (g 9).toNat ∧ (g 9).toNat ≤ 0x3B000000)
    (hMkApp : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ (fn arg : UInt32), A.exprValid fn → A.exprValid arg →
      ∃ body, Decode.decodeBody GeneratedVerify.spec_70.rawBytes = some body ∧
        PWP GeneratedVerify.verifyKernelEnv body.instrs ⟨initLocals [fn, arg], g, m, []⟩
          (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
            st1.globals 9 = g 9 ∧ memAgreeOn m st1.mem 0x3A000000 0x3B000000 ∧
            ∃ A1 : ArenaValid st1.mem st1.globals env lctx, KnotFrame A A1 ∧ Inv A1 ∧
              A1.exprValid r ∧ A1.denoteExpr r = .app (A.denoteExpr fn) (A.denoteExpr arg))) :
    ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A →
      ∀ (fn arg baseSp : UInt32) (restArgs : List VExpr),
        A.exprValid fn → A.exprValid arg → 0x3A000000 ≤ baseSp.toNat → SpaArgsLayout A baseSp (g 9) restArgs →
        ∀ {locs rest is Q},
          (∀ m' g' (A' : ArenaValid m' g' env lctx) r, KnotFrame A A' → Inv A' →
            SpaArgsLayout A' baseSp (g' 9) restArgs → A'.exprValid r →
            A'.denoteExpr r = .app (A.denoteExpr fn) (A.denoteExpr arg) →
            PWP GeneratedVerify.verifyKernelEnv is ⟨locs, g', m', r :: rest⟩ Q) →
          PWP GeneratedVerify.verifyKernelEnv (.call FuncId.expr_mk_app :: is) ⟨locs, g, m, arg :: fn :: rest⟩ Q := by
  intro m g lctx A hI fn arg baseSp restArgs hfn harg hBaseLo hSpa locs rest is Q hk
  obtain ⟨bd, hDec, hPwp⟩ := hMkApp A hI fn arg hfn harg
  refine pwp_call_raw v_h70 hDec rfl (hPwp.weaken fun cb st1 hPost hcb rv hrv => ?_)
  cases hstk : st1.stack with
  | nil => rw [hstk, show GeneratedVerify.spec_70.numResults = 1 from rfl] at hrv; cases hrv
  | cons r _ =>
    rw [hstk, show GeneratedVerify.spec_70.numResults = 1 from rfl] at hrv
    simp only [takeResults, Option.some.injEq] at hrv; subst hrv
    obtain ⟨hg9, hAgA, A1, hKF, hI1, hrV, hrD⟩ := hPost hcb r (by simp [hstk, takeResults])
    have hSpa1 : SpaArgsLayout A1 baseSp (st1.globals 9) restArgs := by
      rw [hg9]; exact SpaArgsLayout.of_knotFrame_spA hKF hAgA hBaseLo (hSpABounds A hI).2 hSpa
    exact hk st1.mem st1.globals A1 r hKF hI1 hSpa1 hrV hrD

end Proofs.VerifyProfile
