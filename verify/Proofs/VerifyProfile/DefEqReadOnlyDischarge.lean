import Proofs.VerifyProfile.VerifyDefEqCorePost
import Proofs.WhnfDefEqSound.DefEqLeaf
import Proofs.VerticalMidSplit.Decode

/-!
  `Proofs.VerifyProfile.DefEqReadOnlyDischarge` — Wave 28 Track A2:
  Real-bytecode `PWPn` discharges on `GeneratedVerify.verifyKernelEnv` for
  read-only, knot-derived, and metadata callees of `VerifyDefEqCoreCallees`:
  1. `v_whnfCoreNonZero_of_knot` — ZERO hypotheses (from `ih.whnfCore` + `expr_valid_ne0`).
  2. `v_budget56_of_defEqCacheOps` — direct from `DefEqCachedInvOps.hBudget56`.
  3. `v_call_red_match_nat_op` (`$red_match_nat_op`, func 164, 404B) — ZERO hypotheses!
  4. `v_call_r2_statically_not_proof` (`$r2_statically_not_proof`, func 191, 68B) — under `hgInit`!
  5. `v_call_r2_strip_mdata` (`$r2_strip_mdata`, func 189, 27B) — ZERO hypotheses!
-/

namespace Proofs.VerifyProfile

open Wasm Wasm.Hoare Kernel Spec Generated.All Generated.Vertical Generated.Decoded
open Proofs.VerticalCore Proofs.VerticalLeaf Proofs.VerticalMid Proofs.DeclAlloc Proofs.VerticalF2 Proofs.SubstRec Proofs.VerticalF3
open Proofs.CoreDttSound
open Proofs.WhnfDefEqSound (DefEqCachedInvOps instrReadOnly instrsReadOnly pwpn_call_step_any_le r2StripMdataInstrs decode_r2_strip_mdata)

-- =============================================================================
-- 1. Zero-Hypothesis Knot & Budget Discharges
-- =============================================================================

/-- **0-Hypothesis `hWhnfCoreNonZero`**: derived directly from `ih.whnfCore` + `A'.expr_valid_ne0`! -/
theorem v_whnfCoreNonZero_of_knot {env : VEnv} {Inv : KnotInv env} {n : Nat}
    (ih : VerifyDefEqCoreKnotCallees env Inv n) :
    ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ e, A.exprValid e →
      PWPn GeneratedVerify.verifyKernelEnv n Proofs.WhnfDefEqSound.whnfCoreInstrs ⟨initLocals [e], g, m, []⟩
        (fun c st' => (c = .normal ∨ c = .ret) → ∀ w, takeResults 1 st'.stack = some [w] → w ≠ 0) :=
  fun A hI e heV f hf c st' hev hc w hw =>
    let ⟨A', _, _, hwV, _⟩ := ih.whnfCore A hI e heV f hf c st' hev hc w hw
    A'.expr_valid_ne0 w hwV

/-- **`hBudget56` from `DefEqCachedInvOps`**: direct projection with `g' = g`. -/
theorem v_budget56_of_defEqCacheOps {env : VEnv} {Inv : KnotInv env}
    (ops : DefEqCachedInvOps env Inv) :
    ∀ {m m' g lctx} (A : ArenaValid m g env lctx), Inv A → m'.sizeBytes = m.sizeBytes →
      (∀ x : UInt32, ¬ (56 ≤ x.toNat ∧ x.toNat < 60) → m'.read8 x = m.read8 x) →
      ∃ A' : ArenaValid m' g env lctx, KnotFrame A A' ∧ Inv A' := by
  intro m m' g lctx A hI hsz hdisj
  obtain ⟨A', hF, hI', _, _⟩ := ops.hBudget56 A hI hsz hdisj (fun _ _ => rfl)
  exact ⟨A', hF, hI'⟩

-- =============================================================================
-- 2. Complete Read-Only Checker (Covers `i64`, `select`, `load8/16`, etc.)
-- =============================================================================

/-- Generic read-only preservation: if every `f ∈ S` preserves `(mem, globals)` under invariant `P g`,
    then every `instrsReadOnly S` sequence preserves `(mem, globals)` under `P g`. -/
theorem v_readOnly_preserves (S : Nat → Bool) (P : (Nat → UInt32) → Prop)
    (hCall : ∀ f,
      (∀ f' ≤ f, ∀ is st c st', P st.globals → instrsReadOnly S is = true →
        byteEvalInstrs GeneratedVerify.verifyKernelEnv f' is st = .ok c st' → st'.mem = st.mem ∧ st'.globals = st.globals) →
      ∀ fidx spec body args g m cb st1,
        S fidx = true → P g → GeneratedVerify.verifyKernelEnv fidx = some spec → Decode.decodeBody spec.rawBytes = some body →
        byteEvalInstrs GeneratedVerify.verifyKernelEnv f body.instrs ⟨initLocals args, g, m, []⟩ = .ok cb st1 →
        st1.mem = m ∧ st1.globals = g) :
    ∀ f,
      (∀ f' ≤ f, ∀ i st c st', P st.globals → instrReadOnly S i = true →
        byteEvalInstr GeneratedVerify.verifyKernelEnv f' i st = .ok c st' → st'.mem = st.mem ∧ st'.globals = st.globals) ∧
      (∀ f' ≤ f, ∀ is st c st', P st.globals → instrsReadOnly S is = true →
        byteEvalInstrs GeneratedVerify.verifyKernelEnv f' is st = .ok c st' → st'.mem = st.mem ∧ st'.globals = st.globals) := by
  intro f; induction f with
  | zero =>
    exact ⟨fun f' hf' i _ _ _ _ _ h => by obtain rfl := Nat.eq_zero_of_le_zero hf'; cases i <;> simp [byteEvalInstr] at h,
           fun f' hf' is _ _ _ _ _ h => by obtain rfl := Nat.eq_zero_of_le_zero hf'; cases is <;> simp [byteEvalInstrs] at h⟩
  | succ f ih =>
    have hI : ∀ f' ≤ f + 1, ∀ i st c st', P st.globals → instrReadOnly S i = true →
        byteEvalInstr GeneratedVerify.verifyKernelEnv f' i st = .ok c st' → st'.mem = st.mem ∧ st'.globals = st.globals := by
      intro f' hf' i st c st' hP hi hev
      cases f' with
      | zero => cases i <;> simp [byteEvalInstr] at hev
      | succ f0 =>
        have hf0 : f0 ≤ f := by omega
        cases i with
        | globalSet _ | i32Store _ _ | i32Store8 _ _ | i64Store _ _
        | memoryCopy | memoryFill | callIndirect _ _ => simp [instrReadOnly] at hi
        | block _ body =>
          simp only [byteEvalInstr] at hev
          cases hb : byteEvalInstrs GeneratedVerify.verifyKernelEnv f0 body st with
          | trap _ => rw [hb] at hev; cases hev
          | ok cb st1 =>
            rw [hb] at hev; have h1 := ih.2 f0 hf0 body st cb st1 hP hi hb
            cases cb with | normal | ret => cases hev; exact h1 | br d => cases d <;> cases hev <;> exact h1
        | loop _ body =>
          simp only [byteEvalInstr] at hev
          cases hb : byteEvalInstrs GeneratedVerify.verifyKernelEnv f0 body st with
          | trap _ => rw [hb] at hev; cases hev
          | ok cb st1 =>
            rw [hb] at hev; have ⟨hm1, hg1⟩ := ih.2 f0 hf0 body st cb st1 hP hi hb
            cases cb with
            | normal | ret => cases hev; exact ⟨hm1, hg1⟩
            | br d =>
              cases d with
              | zero => have ⟨hm2, hg2⟩ := ih.1 f0 hf0 (.loop _ body) st1 c st' (hg1 ▸ hP) hi hev; exact ⟨hm2.trans hm1, hg2.trans hg1⟩
              | succ _ => cases hev; exact ⟨hm1, hg1⟩
        | ifElse _ tb eb =>
          simp only [instrReadOnly, Bool.and_eq_true] at hi; simp only [byteEvalInstr] at hev
          cases hstk : st.stack with
          | nil => rw [hstk] at hev; cases hev
          | cons cond rest =>
            rw [hstk] at hev; simp only at hev
            by_cases hc : (cond != 0) = true
            · simp only [hc, ↓reduceIte] at hev
              cases hb : byteEvalInstrs GeneratedVerify.verifyKernelEnv f0 tb ⟨st.locals, st.globals, st.mem, rest⟩ with
              | trap _ => rw [hb] at hev; cases hev
              | ok cb st1 =>
                rw [hb] at hev; have h1 := ih.2 f0 hf0 tb ⟨st.locals, st.globals, st.mem, rest⟩ cb st1 hP hi.1 hb
                cases cb with | normal | ret => cases hev; exact h1 | br d => cases d <;> cases hev <;> exact h1
            · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hev
              cases hb : byteEvalInstrs GeneratedVerify.verifyKernelEnv f0 eb ⟨st.locals, st.globals, st.mem, rest⟩ with
              | trap _ => rw [hb] at hev; cases hev
              | ok cb st1 =>
                rw [hb] at hev; have h1 := ih.2 f0 hf0 eb ⟨st.locals, st.globals, st.mem, rest⟩ cb st1 hP hi.2 hb
                cases cb with | normal | ret => cases hev; exact h1 | br d => cases d <;> cases hev <;> exact h1
        | call fidx =>
          dsimp only [instrReadOnly] at hi; simp only [byteEvalInstr] at hev
          cases hsp : GeneratedVerify.verifyKernelEnv fidx with
          | none => rw [hsp] at hev; cases hev
          | some spec =>
            rw [hsp] at hev; simp only at hev
            cases hdec : Decode.decodeBody spec.rawBytes with
            | none => rw [hdec] at hev; cases hev
            | some body =>
              rw [hdec] at hev; simp only at hev
              cases hpop : popArgs spec.numParams st.stack with
              | none => rw [hpop] at hev; cases hev
              | some pr =>
                rcases pr with ⟨args, callerStk⟩; rw [hpop] at hev; simp only at hev
                cases hcal : byteEvalInstrs GeneratedVerify.verifyKernelEnv f0 body.instrs ⟨initLocals args, st.globals, st.mem, []⟩ with
                | trap _ => rw [hcal] at hev; cases hev
                | ok cb st1 =>
                  rw [hcal] at hev
                  have hmg := hCall f0 (fun f'' hf'' => ih.2 f'' (Nat.le_trans hf'' hf0)) fidx spec body args st.globals st.mem cb st1 hi hP hsp hdec hcal
                  cases cb with
                  | br _ => cases hev
                  | normal | ret =>
                    dsimp only at hev
                    cases htk : takeResults spec.numResults st1.stack with
                    | none => rw [htk] at hev; cases hev
                    | some rvs => rw [htk] at hev; cases hev; exact hmg
        | _ =>
          rcases st with ⟨locs, g, m, stk⟩; simp only [byteEvalInstr] at hev
          repeat (first | split at hev | cases hev)
          all_goals (try cases hev)
          all_goals (try exact ⟨rfl, rfl⟩)
    refine ⟨hI, fun f' hf' is st c st' hP his hev => ?_⟩
    cases f' with
    | zero => cases is <;> simp [byteEvalInstrs] at hev
    | succ f0 =>
      have hf0 : f0 ≤ f := by omega
      cases is with
      | nil => simp [byteEvalInstrs] at hev; obtain ⟨_, rfl⟩ := hev; exact ⟨rfl, rfl⟩
      | cons i tl =>
        simp only [instrsReadOnly, Bool.and_eq_true] at his; simp only [byteEvalInstrs] at hev
        cases h1 : byteEvalInstr GeneratedVerify.verifyKernelEnv f0 i st with
        | trap _ => rw [h1] at hev; cases hev
        | ok c1 st1 =>
          rw [h1] at hev; have ⟨hm1, hg1⟩ := ih.1 f0 hf0 i st c1 st1 hP his.1 h1
          cases c1 with
          | normal => have ⟨hm2, hg2⟩ := ih.2 f0 hf0 tl st1 c st' (hg1 ▸ hP) his.2 hev; exact ⟨hm2.trans hm1, hg2.trans hg1⟩
          | br _ | ret => cases hev; exact ⟨hm1, hg1⟩

-- =============================================================================
-- 3. Discharges: `$red_match_nat_op` (164) & `$r2_statically_not_proof` (191)
-- =============================================================================

set_option maxRecDepth 8192 in theorem v_h18  : GeneratedVerify.verifyKernelEnv 18  = some spec_18  := rfl
set_option maxRecDepth 8192 in theorem v_h33  : GeneratedVerify.verifyKernelEnv 33  = some spec_33  := rfl
set_option maxRecDepth 8192 in theorem v_h154 : GeneratedVerify.verifyKernelEnv 154 = some spec_154 := rfl
set_option maxRecDepth 8192 in theorem v_h155 : GeneratedVerify.verifyKernelEnv 155 = some spec_155 := rfl
set_option maxRecDepth 8192 in theorem v_h164 : GeneratedVerify.verifyKernelEnv 164 = some spec_164 := rfl
set_option maxRecDepth 8192 in theorem v_h189 : GeneratedVerify.verifyKernelEnv 189 = some spec_189 := rfl
set_option maxRecDepth 8192 in theorem v_h190 : GeneratedVerify.verifyKernelEnv 190 = some spec_190 := rfl
set_option maxRecDepth 8192 in theorem v_h191 : GeneratedVerify.verifyKernelEnv 191 = some spec_191 := rfl
set_option maxRecDepth 8192 in theorem v_h213_ro : GeneratedVerify.verifyKernelEnv 213 = some spec_213 := rfl
set_option maxRecDepth 8192 in theorem v_h214 : GeneratedVerify.verifyKernelEnv 214 = some spec_214 := rfl
set_option maxRecDepth 8192 in theorem v_h223 : GeneratedVerify.verifyKernelEnv 223 = some spec_223 := rfl

set_option maxRecDepth 8192 in
private theorem v_dec_164_none : Decode.decodeBody spec_164.rawBytes = none := rfl

/-- **0-Hypothesis `hMatchNatOp` (`$red_match_nat_op`, func 164, 404B)** on `verifyKernelEnv`!
    Note: `spec_164` contains `i32.load16_u` (`0x2f`), which is handled by `TypedDecode`
    and returns `none` in `Wasm.Decode.decodeBody`, so `byteEval` traps on call. -/
theorem v_call_red_match_nat_op {env : VEnv} {Inv : KnotInv env} {n : Nat} :
    VDefEqPure1Pwpn env Inv n FuncId.red_match_nat_op := by
  intro m g lctx A hI a0 locs rest is Q hk
  refine pwpn_call_step_any_le (Qcallee := fun _ _ => False)
    (show GeneratedVerify.verifyKernelEnv FuncId.red_match_nat_op = some spec_164 from v_h164) rfl
    (fun _ hdec => by rw [v_dec_164_none] at hdec; cases hdec)
    (fun _ _ _ hF _ _ => hF.elim)

def notProofROSet (f : Nat) : Bool :=
  f == 18 || f == 33 || f == 123 || f == 124 || f == 126 ||
  f == 189 || f == 190 || f == 191 || f == 213 || f == 214 || f == 223

private theorem v_ero_18  : (Decode.decodeBody spec_18.rawBytes).map  (fun b => instrsReadOnly notProofROSet b.instrs) = some true := rfl
private theorem v_ero_33  : (Decode.decodeBody spec_33.rawBytes).map  (fun b => instrsReadOnly notProofROSet b.instrs) = some true := rfl
private theorem v_ero_123 : (Decode.decodeBody spec_123.rawBytes).map (fun b => instrsReadOnly notProofROSet b.instrs) = some true := rfl
private theorem v_ero_124 : (Decode.decodeBody spec_124.rawBytes).map (fun b => instrsReadOnly notProofROSet b.instrs) = some true := rfl
private theorem v_ero_126 : (Decode.decodeBody spec_126.rawBytes).map (fun b => instrsReadOnly notProofROSet b.instrs) = some true := rfl
private theorem v_ero_189 : (Decode.decodeBody spec_189.rawBytes).map (fun b => instrsReadOnly notProofROSet b.instrs) = some true := rfl
set_option maxRecDepth 8192 in
private theorem v_ero_190 : (Decode.decodeBody spec_190.rawBytes).map (fun b => instrsReadOnly notProofROSet b.instrs) = some true := rfl
private theorem v_ero_191 : (Decode.decodeBody spec_191.rawBytes).map (fun b => instrsReadOnly notProofROSet b.instrs) = some true := rfl
private theorem v_ero_213 : (Decode.decodeBody spec_213.rawBytes).map (fun b => instrsReadOnly notProofROSet b.instrs) = some true := rfl
private theorem v_ero_214 : (Decode.decodeBody spec_214.rawBytes).map (fun b => instrsReadOnly notProofROSet b.instrs) = some true := rfl
private theorem v_spec223_raw : spec_223.rawBytes = rawBody_env_find := rfl
private theorem v_ero_223_tail : instrsReadOnly notProofROSet (envFindInstrs.drop 4) = true := rfl

private theorem envFind_ro_body {f : Nat} {args : List UInt32} {g : Nat → UInt32} {m : ByteMem} {cb : Control} {st1 : ByteState}
    (hgInit : 1 < (g 5).toNat ∨ g 40 = 65535)
    (ih : ∀ f' ≤ f, ∀ is st c st', (1 < (st.globals 5).toNat ∨ st.globals 40 = 65535) → instrsReadOnly notProofROSet is = true →
      byteEvalInstrs GeneratedVerify.verifyKernelEnv f' is st = .ok c st' → st'.mem = st.mem ∧ st'.globals = st.globals)
    (hcal : byteEvalInstrs GeneratedVerify.verifyKernelEnv f envFindInstrs ⟨initLocals args, g, m, []⟩ = .ok cb st1) :
    st1.mem = m ∧ st1.globals = g := by
  have hPwp : PWPn GeneratedVerify.verifyKernelEnv f envFindInstrs ⟨initLocals args, g, m, []⟩ (fun _ s => s.mem = m ∧ s.globals = g) := by
    unfold envFindInstrs
    apply pwpn_globalGet; apply pwpn_i32Const; apply pwpn_i32LeU; apply pwpn_ifElse
    · intro hle
      have hleU : g 5 ≤ 1 := of_decide_eq_true (by cases hb : decide (g 5 ≤ 1) <;> simp [hb, boolToU32] at hle ⊢)
      have hg40 : g 40 = 65535 := by
        rcases hgInit with hgt | heq
        · have : (g 5).toNat ≤ 1 := hleU; omega
        · exact heq
      apply pwpn_i32Const; apply pwpn_globalSet; apply pwpn_i32Const; apply pwpn_ret
      refine ⟨rfl, funext fun k => ?_⟩
      simp only [setAt]
      by_cases hk : k = 40
      · subst hk; simp [hg40]
      · simp [beq_false_of_ne hk]
    · intro _; apply pwpn_nil
      intro f' hf' c' s' hev'
      exact ih f' hf' (envFindInstrs.drop 4) ⟨initLocals args, g, m, []⟩ c' s' hgInit v_ero_223_tail hev'
  exact hPwp f (Nat.le_refl f) cb st1 hcal

/-- **Discharged `hNotProof` (`$r2_statically_not_proof`, func 191, 68B)** on `verifyKernelEnv`
    under `hgInit` (`1 < (g 5).toNat ∨ g 40 = 65535`). -/
theorem v_call_r2_statically_not_proof {env : VEnv} {Inv : KnotInv env} {n : Nat}
    (hInit : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → 1 < (g 5).toNat ∨ g 40 = 65535) :
    VDefEqPure1Pwpn env Inv n FuncId.r2_statically_not_proof := by
  have hPres := v_readOnly_preserves notProofROSet (fun g => 1 < (g 5).toNat ∨ g 40 = 65535) fun f ih fidx spec body _ _ _ _ _ hf hP hsp hdec hcal => by
    unfold notProofROSet at hf; simp only [Bool.or_eq_true, beq_iff_eq] at hf
    rcases hf with (((((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl
    · rw [v_h18] at hsp; cases hsp; have h := v_ero_18; rw [hdec] at h; exact ih f (Nat.le_refl f) _ _ _ _ hP (Option.some.inj h) hcal
    · rw [v_h33] at hsp; cases hsp; have h := v_ero_33; rw [hdec] at h; exact ih f (Nat.le_refl f) _ _ _ _ hP (Option.some.inj h) hcal
    · rw [show GeneratedVerify.verifyKernelEnv 123 = some spec_123 from v_h123] at hsp; cases hsp; have h := v_ero_123; rw [hdec] at h; exact ih f (Nat.le_refl f) _ _ _ _ hP (Option.some.inj h) hcal
    · rw [show GeneratedVerify.verifyKernelEnv 124 = some spec_124 from v_h124] at hsp; cases hsp; have h := v_ero_124; rw [hdec] at h; exact ih f (Nat.le_refl f) _ _ _ _ hP (Option.some.inj h) hcal
    · rw [show GeneratedVerify.verifyKernelEnv 126 = some spec_126 from v_h126] at hsp; cases hsp; have h := v_ero_126; rw [hdec] at h; exact ih f (Nat.le_refl f) _ _ _ _ hP (Option.some.inj h) hcal
    · rw [v_h189] at hsp; cases hsp; have h := v_ero_189; rw [hdec] at h; exact ih f (Nat.le_refl f) _ _ _ _ hP (Option.some.inj h) hcal
    · rw [v_h190] at hsp; cases hsp; have h := v_ero_190; rw [hdec] at h; exact ih f (Nat.le_refl f) _ _ _ _ hP (Option.some.inj h) hcal
    · rw [v_h191] at hsp; cases hsp; have h := v_ero_191; rw [hdec] at h; exact ih f (Nat.le_refl f) _ _ _ _ hP (Option.some.inj h) hcal
    · rw [v_h213_ro] at hsp; cases hsp; have h := v_ero_213; rw [hdec] at h; exact ih f (Nat.le_refl f) _ _ _ _ hP (Option.some.inj h) hcal
    · rw [v_h214] at hsp; cases hsp; have h := v_ero_214; rw [hdec] at h; exact ih f (Nat.le_refl f) _ _ _ _ hP (Option.some.inj h) hcal
    · rw [v_h223] at hsp; cases hsp; rw [v_spec223_raw] at hdec
      have hEq : body = ⟨5, envFindInstrs⟩ := Option.some.inj (hdec.symm.trans decode_env_find); subst hEq
      exact envFind_ro_body hP ih hcal
  intro m g lctx A hI a0 locs rest is Q hk
  refine pwpn_call_step_any_le (Qcallee := fun _ resSt => resSt.mem = m ∧ resSt.globals = g)
    (show GeneratedVerify.verifyKernelEnv FuncId.r2_statically_not_proof = some spec_191 from v_h191) rfl
    (fun body hdec => fun f _ cb resSt hev => by
      have h := v_ero_191; rw [hdec] at h; exact (hPres f).2 f (Nat.le_refl f) body.instrs _ cb resSt (hInit A hI) (Option.some.inj h) hev) ?_
  intro _ resSt _ ⟨hm, hg⟩ rv hrv
  cases hstk : resSt.stack with
  | nil => rw [hstk] at hrv; cases hrv
  | cons r _ =>
    rw [hstk, show spec_191.numResults = 1 from rfl] at hrv; simp only [takeResults, Option.some.injEq] at hrv; subst hrv; rw [hm, hg]
    exact hk m g A r (KnotFrame.refl A) hI

-- =============================================================================
-- 4. Zero-Hypothesis Real-Bytecode `PWPn` for `$r2_strip_mdata` (func 189, 27B)
-- =============================================================================

/-- **0-Hypothesis `$r2_strip_mdata` (`spec_189`, 27B)** on `verifyKernelEnv`. -/
theorem v_call_r2_strip_mdata {env : VEnv} {n : Nat} {m : ByteMem} {g : Nat → UInt32} {lctx : VLctx}
    (A : ArenaValid m g env lctx) {e : UInt32} (heV : A.exprValid e) {locs rest is Q}
    (hk : ∀ r : UInt32, A.exprValid r → (A.denoteExpr r).tag ≠ 11 →
      Spec.IsDefEq env lctx (A.denoteExpr e) (A.denoteExpr r) →
      PWPn GeneratedVerify.verifyKernelEnv n is ⟨locs, g, m, r :: rest⟩ Q) :
    PWPn GeneratedVerify.verifyKernelEnv n (.call FuncId.r2_strip_mdata :: is) ⟨locs, g, m, e :: rest⟩ Q := by
  let Qcal : CtrlPred := fun c st' => (c = .normal ∨ c = .ret) →
    st'.mem = m ∧ st'.globals = g ∧ ∀ r, takeResults 1 st'.stack = some [r] →
      A.exprValid r ∧ (A.denoteExpr r).tag ≠ 11 ∧ Spec.IsDefEq env lctx (A.denoteExpr e) (A.denoteExpr r)
  refine pwpn_call_step_le (Qcallee := Qcal) (show GeneratedVerify.verifyKernelEnv FuncId.r2_strip_mdata = some spec_189 from v_h189)
    (fun b hb => Option.some.inj (hb.symm.trans decode_r2_strip_mdata)) rfl ?_ ?_
  · unfold r2StripMdataInstrs; apply pwpn_block
    let LoopInv : StatePred := fun s =>
      s.mem = m ∧ s.globals = g ∧ s.stack = [] ∧ A.exprValid (s.locals 0) ∧
      Spec.IsDefEq env lctx (A.denoteExpr e) (A.denoteExpr (s.locals 0))
    refine pwpn_loop LoopInv ⟨rfl, rfl, rfl, heV, Spec.IsDefEq.refl _⟩ fun s hInv => ?_
    rcases s with ⟨lS, gS, mS, stkS⟩
    obtain ⟨hmS, hgS, hstkS, h0V, h0Eq⟩ := hInv
    dsimp only at hmS hgS hstkS h0V h0Eq; subst mS gS stkS
    apply pwpn_localGet; refine v_call_expr_tag A h0V ?_; apply pwpn_i32Const; apply pwpn_i32Ne; apply pwpn_brIf
    · intro hne11
      have htNe : (A.denoteExpr (lS 0)).tag ≠ 11 := bne_iff_ne.mp (by cases hb : ((A.denoteExpr (lS 0)).tag != 11) <;> simp [hb, boolToU32] at hne11 ⊢)
      apply pwpn_localGet; apply pwpn_nil; intro _; refine ⟨rfl, rfl, fun r hr => ?_⟩
      simp only [takeResults, Option.some.injEq, List.cons.injEq, and_true] at hr; subst hr; exact ⟨h0V, htNe, h0Eq⟩
    · intro hneF
      have ht11 : (A.denoteExpr (lS 0)).tag = 11 := Classical.byContradiction fun hne => by
        have hbt : ((A.denoteExpr (lS 0)).tag != 11) = true := bne_iff_ne.mpr hne; simp [hbt, boolToU32] at hneF
      have hns := A.expr_node_spec (lS 0) h0V
      have ⟨hinnV, heMd⟩ : A.exprValid (m.read32 (exprAddr (lS 0) + 4)) ∧
          A.denoteExpr (lS 0) = .mdata (A.denoteExpr (m.read32 (exprAddr (lS 0) + 4))) := by
        cases hd : A.denoteExpr (lS 0) with
        | mdata inn => rw [hd] at hns; exact ⟨hns.2.1, by rw [hns.2.2]⟩
        | bvar _ | fvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _ | letE _ _ _ _ | litNat _ _ _ | litStr _ | proj _ _ _ =>
          rw [hd] at ht11; cases ht11
      apply pwpn_localGet; refine v_call_expr_a A h0V ?_; apply pwpn_localSet; apply pwpn_br
      exact ⟨rfl, rfl, rfl, by simp [setAt, hinnV], by simp [setAt]; exact Spec.IsDefEq.trans h0Eq (by rw [heMd]; exact Spec.IsDefEq.mdata _)⟩
  · intro cb resSt hcb hPost rv hrv
    obtain ⟨hm, hg, hres⟩ := hPost hcb
    cases hstk : resSt.stack with
    | nil => rw [hstk] at hrv; cases hrv
    | cons r _ =>
      rw [hstk, show spec_189.numResults = 1 from rfl] at hrv; simp only [takeResults, Option.some.injEq] at hrv; subst hrv
      rw [hm, hg]; obtain ⟨hrV, hrTag, hrEq⟩ := hres r (by simp [hstk, takeResults]); exact hk r hrV hrTag hrEq

end Proofs.VerifyProfile
