import Proofs.VerifyProfile.InferAppBinderLetSteps
import Proofs.VerticalF3Split.MonoAddDecl

/-!
  `Proofs.VerifyProfile.AuxAddDeclHeader` — Wave 28 Track A1:
  Phase 1 (`$chk_add_decl` header) and Phase 3+4 tail congruence directly on
  real **`GeneratedVerify.verifyKernelEnv`** (0 `hCompatF3`, 0 `hCompatExec`).
-/

namespace Proofs.VerifyProfile

open Wasm Wasm.Hoare Kernel Spec Generated.All Generated.Vertical Generated.Decoded
open Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf Proofs.VerticalMid
open VerticalSoundness Proofs.VerticalF2 Proofs.VerticalF2Entry VerticalSoundnessF2
open Proofs.VerticalF3 VerticalSoundnessF3 Proofs.CoreDttSound

-- =============================================================================
-- 1. Direct `GeneratedVerify.verifyKernelEnv` Lookups + Small Step Helpers
-- =============================================================================

set_option maxRecDepth 8192 in theorem v_sub_4   : GeneratedVerify.verifyKernelEnv 4   = some { numParams := 3, numResults := 0, rawBytes := rawBody_set_error } := rfl
set_option maxRecDepth 8192 in theorem v_sub_32  : GeneratedVerify.verifyKernelEnv 32  = some { numParams := 1, numResults := 1, rawBytes := rawBody_level_is_zero } := rfl
set_option maxRecDepth 8192 in theorem v_sub_206 : GeneratedVerify.verifyKernelEnv 206 = verticalEnv 206 := rfl
set_option maxRecDepth 8192 in theorem v_sub_217 : GeneratedVerify.verifyKernelEnv 217 = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_is_closed } := rfl
set_option maxRecDepth 8192 in theorem v_sub_218 : GeneratedVerify.verifyKernelEnv 218 = some { numParams := 2, numResults := 1, rawBytes := rawBody_chk_lparams_unique } := rfl
set_option maxRecDepth 8192 in theorem v_sub_220 : GeneratedVerify.verifyKernelEnv 220 = some { numParams := 3, numResults := 1, rawBytes := rawBody_chk_expr_lparams_ok } := rfl
set_option maxRecDepth 8192 in theorem v_sub_223 : GeneratedVerify.verifyKernelEnv 223 = some { numParams := 1, numResults := 1, rawBytes := rawBody_env_find } := rfl
set_option maxRecDepth 8192 in theorem v_sub_238 : GeneratedVerify.verifyKernelEnv 238 = some { numParams := 2, numResults := 1, rawBytes := rawBody_chk_count_lam_forall } := rfl
set_option maxRecDepth 8192 in theorem v_sub_246 : GeneratedVerify.verifyKernelEnv 246 = some { numParams := 2, numResults := 1, rawBytes := rawBody_chk_check_type } := rfl
set_option maxRecDepth 8192 in theorem v_sub_247 : GeneratedVerify.verifyKernelEnv 247 = some { numParams := 3, numResults := 1, rawBytes := rawBody_chk_verify_decl_pair } := rfl

theorem ifElse_ret0_inner {envM : ModuleEnv} {f : Nat} {v : UInt32} {el rest : List Instr}
    {loc : Nat → UInt32} {g : Nat → UInt32} {m : ByteMem} {stk : List UInt32}
    {c : Control} {st' : ByteState}
    (hv : (v != 0) = true)
    (hev : byteEvalInstrs envM f (.ifElse .empty [.i32Const 0, .ret] el :: rest) ⟨loc, g, m, v :: stk⟩ = .ok c st') :
    c = .ret ∧ st'.stack = 0 :: stk := by
  obtain ⟨_, _, _, _, _, _, hth, hrest⟩ := step_ifElse_true hv hev
  obtain ⟨_, _, hth⟩ := step_i32Const hth
  obtain ⟨rfl, rfl⟩ := step_ret hth
  rcases hrest with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
  · cases h1
  · cases h1
  · cases h1
  · exact ⟨rfl, rfl⟩

theorem ifElse_ret0_absurd {envM : ModuleEnv} {f : Nat} {v : UInt32} {el rest : List Instr}
    {loc : Nat → UInt32} {g : Nat → UInt32} {m : ByteMem} {stk : List UInt32}
    {c : Control} {st' : ByteState} {res : UInt32}
    (hv : (v != 0) = true) (hresNe0 : res ≠ 0)
    (hev : byteEvalInstrs envM f (.ifElse .empty [.i32Const 0, .ret] el :: rest) ⟨loc, g, m, v :: stk⟩ = .ok c st')
    (htk : takeResults 1 st'.stack = some [res]) : False := by
  obtain ⟨_, hstk⟩ := ifElse_ret0_inner hv hev
  rw [hstk] at htk; exact hresNe0 (by simpa [takeResults] using htk : (0 : UInt32) = res).symm

theorem ifElse_ret_cont {envM : ModuleEnv} {f : Nat} {rest : List Instr}
    {c c1 : Control} {st1 st' : ByteState}
    (hc1 : c1 = .ret)
    (hrest : (c1 = .normal ∧ byteEvalInstrs envM f rest st1 = .ok c st') ∨
             (c1 = .br 0 ∧ byteEvalInstrs envM f rest st1 = .ok c st') ∨
             (∃ k, c1 = .br (k + 1) ∧ c = .br k ∧ st' = st1) ∨
             (c1 = .ret ∧ c = .ret ∧ st' = st1)) :
    c = .ret ∧ st' = st1 := by
  subst hc1
  rcases hrest with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
  · cases h1
  · cases h1
  · cases h1
  · exact ⟨rfl, rfl⟩

theorem ifElse_normal_cont {envM : ModuleEnv} {f : Nat} {rest : List Instr}
    {c c1 : Control} {st1 st' : ByteState}
    (hc1 : c1 = .normal)
    (hrest : (c1 = .normal ∧ byteEvalInstrs envM f rest st1 = .ok c st') ∨
             (c1 = .br 0 ∧ byteEvalInstrs envM f rest st1 = .ok c st') ∨
             (∃ k, c1 = .br (k + 1) ∧ c = .br k ∧ st' = st1) ∨
             (c1 = .ret ∧ c = .ret ∧ st' = st1)) :
    byteEvalInstrs envM f rest st1 = .ok c st' := by
  subst hc1
  rcases hrest with ⟨_, hev⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨h1, _⟩
  · exact hev
  · cases h1
  · cases h1
  · cases h1

-- =============================================================================
-- 2. Phase 3 + Phase 4 Tail Congruence (`chkAddDeclAllocStoreInstrs`)
-- =============================================================================

def isAddDeclTailFn (f : Nat) : Bool :=
  f == 4 || f == 11 || f == 213 || f == 214 || f == 216 || f == 222 || f == 224

set_option maxRecDepth 16384 in
private theorem addDeclTailFn_closed :
    ∀ fidx spec body, isAddDeclTailFn fidx = true → GeneratedVerify.verifyKernelEnv fidx = some spec →
      Decode.decodeBody spec.rawBytes = some body → instrsCallsOnly isAddDeclTailFn body.instrs = true := by
  intro fidx spec body hok hv hdec
  have hmain : ∀ id, isAddDeclTailFn id = true →
      (match GeneratedVerify.verifyKernelEnv id with
       | some s => match Decode.decodeBody s.rawBytes with | some b => instrsCallsOnly isAddDeclTailFn b.instrs | none => false
       | none => false) = true := by
    intro id hid; simp only [isAddDeclTailFn, Bool.or_eq_true, beq_iff_eq] at hid
    repeat (rcases hid with hid | rfl)
    all_goals ((try cases hid); rfl)
  have hm := hmain fidx hok; simp only [hv, hdec] at hm; exact hm

/-- Phase 3 + Phase 4 (`chkAddDeclAllocStoreInstrs`) only calls `{4, 11, 213, 214, 216, 222, 224}`,
    which is disjoint from `{90, 183, 202, 205}`! Hence execution in `GeneratedVerify.verifyKernelEnv`
    is byte-for-byte identical to any environment agreeing on `isAddDeclTailFn`. -/
theorem byteEvalInstrs_addDeclTail_congr {env2 : ModuleEnv}
    (hagree : ∀ fidx, isAddDeclTailFn fidx = true → GeneratedVerify.verifyKernelEnv fidx = env2 fidx)
    {f : Nat} {st : ByteState} :
    byteEvalInstrs GeneratedVerify.verifyKernelEnv f chkAddDeclAllocStoreInstrs st =
    byteEvalInstrs env2 f chkAddDeclAllocStoreInstrs st :=
  byteEvalInstrs_congr hagree addDeclTailFn_closed f chkAddDeclAllocStoreInstrs st
    (by rfl : instrsCallsOnly isAddDeclTailFn chkAddDeclAllocStoreInstrs = true)

-- =============================================================================
-- 3. Phase 1 (Header) Directly on `GeneratedVerify.verifyKernelEnv`
-- =============================================================================

theorem eval_lparams_fast_verify {f : Nat} {m : ByteMem} {g : Nat → UInt32} {env : VEnv}
    (A : ArenaValid m g env []) {e lpsOff lpsLen res : UInt32} {rest : List Instr} {cc : Control} {st' : ByteState}
    (hdec : Decode.decodeBody rawBody_chk_expr_lparams_ok =
      some ⟨8, [.localGet 0, .i32Eqz, .ifElse .empty [.i32Const 1, .ret] [],
               .localGet 0, .call FuncId.expr_get_has_lp, .i32Eqz, .ifElse .empty [.i32Const 1, .ret] []] ++ rest⟩)
    (heV : A.exprValid e) (hNoLp : exprHasLpBit m e = false)
    (hc : byteEvalInstrs GeneratedVerify.verifyKernelEnv f
      ([.localGet 0, .i32Eqz, .ifElse .empty [.i32Const 1, .ret] [],
        .localGet 0, .call FuncId.expr_get_has_lp, .i32Eqz, .ifElse .empty [.i32Const 1, .ret] []] ++ rest)
      ⟨initLocals [e, lpsOff, lpsLen], g, m, []⟩ = .ok cc st')
    (htk : takeResults 1 st'.stack = some [res]) :
    res = 1 ∧ st'.globals = g ∧ st'.mem = m := by
  have hok220 : instrsCallsOnly isInferHelperFn
      ([.localGet 0, .i32Eqz, .ifElse .empty [.i32Const 1, .ret] [],
        .localGet 0, .call FuncId.expr_get_has_lp, .i32Eqz, .ifElse .empty [.i32Const 1, .ret] []] ++ rest) = true :=
    inferHelperFn_closed 220 _ _ (by rfl) rfl hdec
  rw [byteEvalInstrs_inferHelper_eq subInferHelperEnv_verifyKernelEnv hok220] at hc
  simp only [List.cons_append, List.nil_append] at hc
  have hl0 : initLocals [e, lpsOff, lpsLen] 0 = e := rfl
  obtain ⟨_, _, hc⟩ := step_localGet hc; rw [hl0] at hc
  obtain ⟨_, _, hc⟩ := step_i32Eqz hc
  have hne0F : (boolToU32 (e == 0) != 0) = false := by rw [beq_false_of_ne (A.expr_valid_ne0 e heV)]; decide
  obtain ⟨_, _, hc⟩ := step_ifElse_false_empty hne0F hc
  obtain ⟨_, _, hc⟩ := step_localGet hc; rw [hl0] at hc
  obtain ⟨_, _, _, _, _, _, _, _, _, hp49, _, hc49, ht49, hc⟩ :=
    step_call (by rfl : verticalEnv 49 = some _) decode_expr_get_has_lp hc
  simp only [popArgs] at hp49; cases hp49; simp only [List.nil_append] at hc49
  obtain ⟨_, hs49, hg49, hm49⟩ := eval_expr_get_has_lp hc49
  have hbit0 : (((m.read8 ((0x62000000 : UInt32) + (e >>> 3))).toUInt32 >>> (e &&& 7)) &&& 1) = 0 := by
    unfold exprHasLpBit at hNoLp; simpa [bne_eq_false_iff_eq] using hNoLp
  rw [hs49, hbit0] at ht49; simp only [takeResults] at ht49; cases ht49
  rw [hg49, hm49] at hc; dsimp only at hc
  obtain ⟨_, _, hc⟩ := step_i32Eqz hc
  obtain ⟨_, _, _, _, _, _, hthL, hrestL⟩ := step_ifElse_true (by decide) hc
  obtain ⟨_, _, hthL⟩ := step_i32Const hthL; obtain ⟨rfl, rfl⟩ := step_ret hthL
  obtain ⟨_, rfl⟩ := ifElse_ret_cont rfl hrestL
  simp only [takeResults] at htk; exact ⟨(List.cons.inj (Option.some.inj htk)).1.symm, rfl, rfl⟩

theorem eval_chk_add_decl_header_verify
    {f : Nat} {m : ByteMem} {g : Nat → UInt32} {env : VEnv}
    (A : ArenaValid m g env [])
    {kind name lpsOff lpsLen typeE valE hints reqProp : UInt32} {c : Control} {st' : ByteState}
    (hnameLt : name.toNat < 2097151) (hgInit : 1 < (g 5).toNat ∨ g 40 = 65535)
    (htV : A.exprValid typeE) (htNoLp : exprHasLpBit m typeE = false) (hvVFn : kind ≠ 1 → A.exprValid valE)
    (hev : byteEvalInstrs GeneratedVerify.verifyKernelEnv f chkAddDeclInstrs
      ⟨initLocals [kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp], g, m, []⟩ = .ok c st')
    (hstk : takeResults 1 st'.stack = some [1]) :
    let lps := readU32ListFrom m lpsOff 0 lpsLen.toNat
    VEnv.find? env name = none ∧ (A.denoteExpr typeE).isClosed ∧
    (kind ≠ 1 → (A.denoteExpr valE).isClosed) ∧ lps.Nodup ∧ (A.denoteExpr typeE).lparamsOk lps ∧
    ∃ f5, byteEvalInstrs GeneratedVerify.verifyKernelEnv f5 chkAddDeclAfterHeaderInstrs
      ⟨initLocals [kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp], g, m, []⟩ = .ok c st' := by
  intro lps; unfold chkAddDeclInstrs at hev
  have hl0 : initLocals [kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp] 0 = kind := rfl
  have hl1 : initLocals [kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp] 1 = name := rfl
  have hl2 : initLocals [kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp] 2 = lpsOff := rfl
  have hl3 : initLocals [kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp] 3 = lpsLen := rfl
  have hl4 : initLocals [kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp] 4 = typeE := rfl
  have hl5 : initLocals [kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp] 5 = valE := rfl
  obtain ⟨_, _, hev⟩ := step_localGet hev; rw [hl1] at hev
  obtain ⟨fcF, _, _, _, resF, _, ccF, _, _, hpF, hccF, hcF, htF, hev⟩ := step_call v_sub_223 decode_env_find hev
  simp only [popArgs] at hpF; cases hpF; simp only [List.nil_append] at hcF
  obtain ⟨fRes, rfl⟩ := takeResults_one_eq_some htF
  rw [byteEvalInstrs_inferHelper_eq subInferHelperEnv_verifyKernelEnv (by rfl : instrsCallsOnly isInferHelperFn envFindInstrs = true)] at hcF
  obtain ⟨hgF, hmF⟩ := eval_env_find_readOnly (fun _ _ _ => rfl) hgInit hcF
  rw [hgF, hmF] at hev; dsimp only at hev
  by_cases hf0 : fRes = 0
  · subst hf0
    have hfreshName : VEnv.find? env name = none := by
      obtain ⟨vf, hstkF⟩ := eval_env_find_stack_singleton A hcF
      rw [hstkF] at htF; have hv0 : vf = 0 := by simpa [takeResults] using htF
      subst hv0
      have hExecF : byteExecRaw verticalEnv fcF rawBody_env_find [name] g m = some ([0], g, m) := by
        unfold byteExecRaw; rw [decode_env_find]; dsimp only; rw [hcF]; rcases hccF with rfl | rfl <;> simp [hstkF, hgF, hmF]
      exact env_find_zero_fresh A hnameLt hExecF
    obtain ⟨_, _, hev⟩ := step_ifElse_false_empty (by decide) hev
    obtain ⟨_, _, hev⟩ := step_localGet hev; rw [hl4] at hev
    obtain ⟨_, _, _, _, resClT, _, _, _, _, hpClT, _, hcClT, htClT, hev⟩ := step_call v_sub_217 decode_chk_is_closed hev
    simp only [popArgs] at hpClT; cases hpClT; simp only [List.nil_append] at hcClT
    obtain ⟨clT, rfl⟩ := takeResults_one_eq_some htClT
    obtain ⟨_, _, hev⟩ := step_i32Eqz hev
    by_cases hclT0 : clT = 0
    · subst hclT0; exact False.elim (ifElse_ret0_absurd (by decide) (by decide) hev hstk)
    · rw [byteEvalInstrs_inferHelper_eq subInferHelperEnv_verifyKernelEnv (by rfl : instrsCallsOnly isInferHelperFn chkIsClosedInstrs = true)] at hcClT
      obtain ⟨htypeClosed, hgClT, hmClT⟩ := eval_chk_is_closed_ne0 A htV hclT0 hcClT htClT
      rw [hgClT, hmClT] at hev; dsimp only at hev
      obtain ⟨_, _, hev⟩ := step_ifElse_false_empty (by rw [beq_false_of_ne hclT0]; decide) hev
      obtain ⟨_, _, hev⟩ := step_localGet hev; rw [hl0] at hev
      obtain ⟨_, _, hev⟩ := step_i32Const hev; obtain ⟨_, _, hev⟩ := step_i32Ne hev
      have hstep3 : (kind ≠ 1 → (A.denoteExpr valE).isClosed) ∧
          ∃ f3, byteEvalInstrs GeneratedVerify.verifyKernelEnv f3
            ([.localGet 2, .localGet 3, .call FuncId.chk_lparams_unique, .i32Eqz,
              .ifElse .empty [.i32Const 0, .ret] [],
              .localGet 4, .localGet 2, .localGet 3, .call FuncId.chk_expr_lparams_ok, .i32Eqz,
              .ifElse .empty [.i32Const 0, .ret] []] ++ chkAddDeclAfterHeaderInstrs)
            ⟨initLocals [kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp], g, m, []⟩ = .ok c st' := by
        by_cases hk1 : kind = 1
        · subst hk1; obtain ⟨_, _, hev⟩ := step_ifElse_false_empty (by decide) hev; exact ⟨fun h => absurd rfl h, _, hev⟩
        · obtain ⟨_, _, _, _, _, _, hth3, hrest3⟩ := step_ifElse_true (by simp [bne, beq_false_of_ne hk1, boolToU32]) hev
          obtain ⟨_, _, hth3⟩ := step_localGet hth3; rw [hl5] at hth3
          obtain ⟨_, _, _, _, resClV, _, _, _, _, hpClV, _, hcClV, htClV, hth3⟩ := step_call v_sub_217 decode_chk_is_closed hth3
          simp only [popArgs] at hpClV; cases hpClV; simp only [List.nil_append] at hcClV
          obtain ⟨clV, rfl⟩ := takeResults_one_eq_some htClV; obtain ⟨_, _, hth3⟩ := step_i32Eqz hth3
          by_cases hclV0 : clV = 0
          · subst hclV0
            obtain ⟨hc1, hs1⟩ := ifElse_ret0_inner (by decide) hth3
            obtain ⟨_, rfl⟩ := ifElse_ret_cont hc1 hrest3
            rw [hs1] at hstk; simp [takeResults] at hstk
          · rw [byteEvalInstrs_inferHelper_eq subInferHelperEnv_verifyKernelEnv (by rfl : instrsCallsOnly isInferHelperFn chkIsClosedInstrs = true)] at hcClV
            obtain ⟨hvalClosed, hgClV, hmClV⟩ := eval_chk_is_closed_ne0 A (hvVFn hk1) hclV0 hcClV htClV
            rw [hgClV, hmClV] at hth3; dsimp only at hth3
            obtain ⟨_, _, hth3⟩ := step_ifElse_false_empty (by rw [beq_false_of_ne hclV0]; decide) hth3
            obtain ⟨hcb3, rfl⟩ := step_nil hth3
            exact ⟨fun _ => hvalClosed, _, ifElse_normal_cont hcb3 hrest3⟩
      obtain ⟨hvalClosedFn, f3, hev3⟩ := hstep3; simp only [List.cons_append] at hev3
      obtain ⟨_, _, hev3⟩ := step_localGet hev3; rw [hl2] at hev3
      obtain ⟨_, _, hev3⟩ := step_localGet hev3; rw [hl3] at hev3
      obtain ⟨fcU, _, argsU, _, resU, _, ccU, _, _, hpU, hccU, hcU, htU, hev3⟩ := step_call v_sub_218 decode_chk_lparams_unique hev3
      simp only [popArgs] at hpU; obtain ⟨hargsU, hcsU⟩ := Prod.mk.inj (Option.some.inj hpU)
      rw [← hargsU] at hcU; rw [← hcsU] at hev3; simp only [List.nil_append, List.cons_append] at hcU
      obtain ⟨uRes, rfl⟩ := takeResults_one_eq_some htU; obtain ⟨_, _, hev3⟩ := step_i32Eqz hev3
      by_cases hu0 : uRes = 0
      · subst hu0; exact False.elim (ifElse_ret0_absurd (by decide) (by decide) hev3 hstk)
      · rw [byteEvalInstrs_inferHelper_eq subInferHelperEnv_verifyKernelEnv (by rfl : instrsCallsOnly isInferHelperFn chkLparamsUniqueInstrs = true)] at hcU
        have hu1 : uRes = 1 ∧ resU.stack = [1] := by
          unfold chkLparamsUniqueInstrs at hcU
          obtain ⟨_, _, hcU⟩ := step_i32Const hcU; obtain ⟨_, _, hcU⟩ := step_localSet hcU
          obtain ⟨_, _, _, _, _, _, hbb, hcb⟩ := step_block hcU; obtain ⟨_, _, _, _, _, _, hlp, hcl⟩ := step_loop_head hbb
          rcases eval_chk_lparams_unique_outer lpsOff lpsLen _ 0 _ _ _ rfl rfl rfl (Nat.zero_le _) hlp with ⟨rfl, hst0⟩ | ⟨hcl0, _, _, hstkl, _⟩
          · rcases hcl with ⟨h0, _⟩ | ⟨_, rfl, rfl⟩
            · cases h0
            · obtain ⟨_, rfl⟩ := ifElse_ret_cont rfl hcb
              rw [hst0] at htU; simp only [takeResults] at htU; exact absurd (List.cons.inj (Option.some.inj htU)).1.symm hu0
          · rcases hcl with ⟨h0, _⟩ | ⟨_, rfl, rfl⟩
            · cases hcl0.symm.trans h0
            · rcases hcb with ⟨h0, _⟩ | ⟨_, htail⟩ | ⟨_, h0, _⟩ | ⟨h0, _⟩
              · cases hcl0.symm.trans h0
              · obtain ⟨_, _, htail⟩ := step_i32Const htail; obtain ⟨_, rfl⟩ := step_nil htail
                simp only [takeResults] at htU; exact ⟨(List.cons.inj (Option.some.inj htU)).1.symm, by simp [hstkl]⟩
              · cases hcl0.symm.trans h0
              · cases hcl0.symm.trans h0
        obtain ⟨rfl, hstkU⟩ := hu1
        have hExecU : byteExecRaw verticalEnv fcU rawBody_chk_lparams_unique [lpsOff, lpsLen] g m = some ([1], resU.globals, resU.mem) := by
          unfold byteExecRaw; rw [decode_chk_lparams_unique]; dsimp only; rw [hcU]; rcases hccU with rfl | rfl <;> simp [hstkU]
        obtain ⟨hlpsNodup, hgU, hmU⟩ := chk_lparams_unique_sound hExecU
        rw [hgU, hmU] at hev3; dsimp only at hev3
        obtain ⟨_, _, hev3⟩ := step_ifElse_false_empty (by decide) hev3
        obtain ⟨_, _, hev3⟩ := step_localGet hev3; rw [hl4] at hev3
        obtain ⟨_, _, hev3⟩ := step_localGet hev3; rw [hl2] at hev3
        obtain ⟨_, _, hev3⟩ := step_localGet hev3; rw [hl3] at hev3
        obtain ⟨restLpT, hdecLpT⟩ := decode_chk_expr_lparams_ok_prefix
        obtain ⟨_, _, argsLpT, _, resLpT, _, _, _, _, hpLpT, _, hcLpT, htLpT, hev3⟩ := step_call v_sub_220 hdecLpT hev3
        simp only [popArgs] at hpLpT; obtain ⟨hargsLpT, hcsLpT⟩ := Prod.mk.inj (Option.some.inj hpLpT)
        rw [← hargsLpT] at hcLpT; rw [← hcsLpT] at hev3; simp only [List.nil_append, List.cons_append] at hcLpT
        obtain ⟨lpTRes, rfl⟩ := takeResults_one_eq_some htLpT; obtain ⟨_, _, hev3⟩ := step_i32Eqz hev3
        obtain ⟨rfl, hgLpT, hmLpT⟩ := eval_lparams_fast_verify A hdecLpT htV htNoLp hcLpT htLpT
        rw [hgLpT, hmLpT] at hev3; dsimp only at hev3
        obtain ⟨_, _, hev3⟩ := step_ifElse_false_empty (by decide) hev3
        exact ⟨hfreshName, htypeClosed, hvalClosedFn, hlpsNodup,
          VExpr.lparamsOk_of_no_lp lps (A.denoteExpr typeE) (by rw [← A.expr_lp_sound typeE htV]; exact htNoLp), _, hev3⟩
  · obtain ⟨_, _, _, _, _, _, hth, hrest⟩ := step_ifElse_true (by simp [bne, beq_false_of_ne hf0, boolToU32]) hev
    obtain ⟨_, _, hth⟩ := step_i32Const hth; obtain ⟨_, _, hth⟩ := step_localGet hth; obtain ⟨_, _, hth⟩ := step_i32Const hth
    obtain ⟨_, _, _, _, _, _, _, _, _, hpE, _, _, htE, hth⟩ := step_call v_sub_4 decode_set_error hth
    simp only [popArgs] at hpE; obtain ⟨_, hcsE⟩ := Prod.mk.inj (Option.some.inj hpE)
    rw [← hcsE] at hth; simp only [takeResults] at htE; cases htE
    obtain ⟨_, _, hth⟩ := step_i32Const hth; obtain ⟨rfl, rfl⟩ := step_ret hth
    obtain ⟨_, rfl⟩ := ifElse_ret_cont rfl hrest
    simp [takeResults] at hstk

end Proofs.VerifyProfile
