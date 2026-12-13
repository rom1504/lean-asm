import Proofs.VerticalF3Split.MonoDeclCheck
import Proofs.VerticalF3Split.AddDeclPhases

/-!
  `Proofs.VerticalF3Split.MonoAddDeclPhases` — Wave 25 Monotone-Arena `$chk_add_decl`
  Phases 1 (Header), 3 (Decl Alloc + Store), and 4 (`$env_insert` + Finish) under
  `SubEnv verticalEnv envM` + `ArenaMono` + `DeclMonoInv`.
-/

namespace VerticalSoundnessF3

open Wasm Kernel Spec Generated.Vertical
open Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf Proofs.VerticalMid
open VerticalSoundness Proofs.VerticalF2 Proofs.VerticalF2Entry VerticalSoundnessF2
open Proofs.VerticalF3
open Proofs.InferAppBinder (ArenaMono)

-- =============================================================================
-- 1. Phase 1: Header Validation under `SubEnv verticalEnv envM`
-- =============================================================================

/-- Phase 1 of `$chk_add_decl` under `SubEnv verticalEnv envM`:
    `$env_find`, `$chk_is_closed`, `$chk_lparams_unique`, `$chk_expr_lparams_ok`. -/
theorem eval_chk_add_decl_header_sub
    {envM : ModuleEnv} (hsub : SubEnv verticalEnvCore envM)
    {f : Nat} {m : ByteMem} {g : Nat → UInt32} {env : VEnv}
    (A : ArenaValid m g env [])
    {kind name lpsOff lpsLen typeE valE hints reqProp : UInt32}
    {c : Control} {st' : ByteState}
    (hnameLt : name.toNat < 2097151)
    (hgInit : 1 < (g 5).toNat ∨ g 40 = 65535)
    (htV : A.exprValid typeE)
    (htNoLp : exprHasLpBit m typeE = false)
    (hvVFn : kind ≠ 1 → A.exprValid valE)
    (hev : byteEvalInstrs envM f chkAddDeclInstrs
      ⟨initLocals [kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp], g, m, []⟩ = .ok c st')
    (hstk : takeResults 1 st'.stack = some [1]) :
    let lps := readU32ListFrom m lpsOff 0 lpsLen.toNat
    VEnv.find? env name = none ∧
    (A.denoteExpr typeE).isClosed ∧
    (kind ≠ 1 → (A.denoteExpr valE).isClosed) ∧
    lps.Nodup ∧
    (A.denoteExpr typeE).lparamsOk lps ∧
    ∃ f5, byteEvalInstrs envM f5 chkAddDeclAfterHeaderInstrs
      ⟨initLocals [kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp], g, m, []⟩ = .ok c st' := by
  intro lps
  unfold chkAddDeclInstrs at hev
  have hl0 : initLocals [kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp] 0 = kind := rfl
  have hl1 : initLocals [kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp] 1 = name := rfl
  have hl2 : initLocals [kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp] 2 = lpsOff := rfl; have hl3 : initLocals [kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp] 3 = lpsLen := rfl
  have hl4 : initLocals [kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp] 4 = typeE := rfl; have hl5 : initLocals [kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp] 5 = valE := rfl
  have henv4 : envM 4 = some { numParams := 3, numResults := 0, rawBytes := rawBody_set_error } := hsub 4 _ rfl
  have henv217 : envM 217 = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_is_closed } := hsub 217 _ rfl
  have henv218 : envM 218 = some { numParams := 2, numResults := 1, rawBytes := rawBody_chk_lparams_unique } := hsub 218 _ rfl
  have henv220 : envM 220 = some { numParams := 3, numResults := 1, rawBytes := rawBody_chk_expr_lparams_ok } := hsub 220 _ rfl
  have henv223 : envM 223 = some { numParams := 1, numResults := 1, rawBytes := rawBody_env_find } := hsub 223 _ rfl
  -- Step 1: `$env_find(name)`
  obtain ⟨_, _, hev⟩ := step_localGet hev; rw [hl1] at hev
  obtain ⟨fcF, _, _, _, resF, _, ccF, _, _, hpF, hccF, hcF, htF, hev⟩ :=
    step_call henv223 decode_env_find hev
  simp only [popArgs] at hpF; cases hpF; simp only [List.nil_append] at hcF
  obtain ⟨fRes, rfl⟩ := takeResults_one_eq_some htF
  have hokF : instrsCallsOnly isInferHelperFn envFindInstrs = true := rfl
  rw [byteEvalInstrs_inferHelper_to_vertical_sub hsub hokF] at hcF
  obtain ⟨hgF, hmF⟩ := eval_env_find_readOnly (fun _ _ _ => rfl) hgInit hcF
  rw [hgF, hmF] at hev; dsimp only at hev
  by_cases hf0 : fRes = 0
  · subst hf0
    have hfreshName : VEnv.find? env name = none := by
      obtain ⟨vf, hstkF⟩ := eval_env_find_stack_singleton A hcF
      rw [hstkF] at htF
      have hv0 : vf = 0 := by simpa [takeResults] using htF
      subst hv0
      have hExecF : byteExecRaw verticalEnv fcF rawBody_env_find [name] g m = some ([0], g, m) := by
        unfold byteExecRaw; rw [decode_env_find]; dsimp only
        rw [hcF]; rcases hccF with rfl | rfl <;> simp [hstkF, hgF, hmF]
      exact env_find_zero_fresh A hnameLt hExecF
    obtain ⟨_, _, hev⟩ := step_ifElse_false_empty (by decide) hev
    -- Step 2: `$chk_is_closed(typeE)`
    obtain ⟨_, _, hev⟩ := step_localGet hev; rw [hl4] at hev
    obtain ⟨_, _, _, _, resClT, _, _, _, _, hpClT, _, hcClT, htClT, hev⟩ :=
      step_call henv217 decode_chk_is_closed hev
    simp only [popArgs] at hpClT; cases hpClT; simp only [List.nil_append] at hcClT
    obtain ⟨clT, rfl⟩ := takeResults_one_eq_some htClT
    obtain ⟨_, _, hev⟩ := step_i32Eqz hev
    have hokCl : instrsCallsOnly isInferHelperFn chkIsClosedInstrs = true := rfl
    by_cases hclT0 : clT = 0
    · subst hclT0
      obtain ⟨_, _, _, _, _, _, hthZ, hrestZ⟩ := step_ifElse_true (by decide) hev
      obtain ⟨_, _, hthZ⟩ := step_i32Const hthZ; obtain ⟨rfl, rfl⟩ := step_ret hthZ
      rcases hrestZ with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
      · cases h1
      · cases h1
      · cases h1
      · have h01 : (0 : UInt32) = 1 := by simp [takeResults] at hstk
        cases h01
    · rw [byteEvalInstrs_inferHelper_to_vertical_sub hsub hokCl] at hcClT
      obtain ⟨htypeClosed, hgClT, hmClT⟩ := eval_chk_is_closed_ne0 A htV hclT0 hcClT htClT
      rw [hgClT, hmClT] at hev; dsimp only at hev
      have hclTF : (boolToU32 (clT == 0) != 0) = false := by rw [beq_false_of_ne hclT0]; decide
      obtain ⟨_, _, hev⟩ := step_ifElse_false_empty hclTF hev
      -- Step 3: `if kind ≠ 1 then $chk_is_closed(valE)`
      obtain ⟨_, _, hev⟩ := step_localGet hev; rw [hl0] at hev
      obtain ⟨_, _, hev⟩ := step_i32Const hev; obtain ⟨_, _, hev⟩ := step_i32Ne hev
      have hstep3 : (kind ≠ 1 → (A.denoteExpr valE).isClosed) ∧
          ∃ f3, byteEvalInstrs envM f3
            ([.localGet 2, .localGet 3, .call FuncId.chk_lparams_unique, .i32Eqz,
              .ifElse .empty [.i32Const 0, .ret] [],
              .localGet 4, .localGet 2, .localGet 3, .call FuncId.chk_expr_lparams_ok, .i32Eqz,
              .ifElse .empty [.i32Const 0, .ret] []] ++ chkAddDeclAfterHeaderInstrs)
            ⟨initLocals [kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp], g, m, []⟩ = .ok c st' := by
        by_cases hk1 : kind = 1
        · subst hk1
          obtain ⟨_, _, hev⟩ := step_ifElse_false_empty (by decide) hev
          exact ⟨fun h => absurd rfl h, _, hev⟩
        · have hneT : (boolToU32 (kind != 1) != 0) = true := by
            simp [bne, beq_false_of_ne hk1, boolToU32]
          obtain ⟨_, _, _, _, _, _, hth3, hrest3⟩ := step_ifElse_true hneT hev
          obtain ⟨_, _, hth3⟩ := step_localGet hth3; rw [hl5] at hth3
          obtain ⟨_, _, _, _, resClV, _, _, _, _, hpClV, _, hcClV, htClV, hth3⟩ :=
            step_call henv217 decode_chk_is_closed hth3
          simp only [popArgs] at hpClV; cases hpClV; simp only [List.nil_append] at hcClV
          obtain ⟨clV, rfl⟩ := takeResults_one_eq_some htClV
          obtain ⟨_, _, hth3⟩ := step_i32Eqz hth3
          by_cases hclV0 : clV = 0
          · subst hclV0
            obtain ⟨_, _, _, _, _, _, hthZ, hrestZ⟩ := step_ifElse_true (by decide) hth3
            obtain ⟨_, _, hthZ⟩ := step_i32Const hthZ; obtain ⟨rfl, rfl⟩ := step_ret hthZ
            rcases hrestZ with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
            · cases h1
            · cases h1
            · cases h1
            · rcases hrest3 with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
              · cases h1
              · cases h1
              · cases h1
              · have h01 : (0 : UInt32) = 1 := by simp [takeResults] at hstk
                cases h01
          · rw [byteEvalInstrs_inferHelper_to_vertical_sub hsub hokCl] at hcClV
            obtain ⟨hvalClosed, hgClV, hmClV⟩ := eval_chk_is_closed_ne0 A (hvVFn hk1) hclV0 hcClV htClV
            rw [hgClV, hmClV] at hth3; dsimp only at hth3
            have hclVF : (boolToU32 (clV == 0) != 0) = false := by rw [beq_false_of_ne hclV0]; decide
            obtain ⟨_, _, hth3⟩ := step_ifElse_false_empty hclVF hth3
            obtain ⟨hcb3, rfl⟩ := step_nil hth3
            rcases hrest3 with ⟨_, hev3⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨h1, _⟩
            · exact ⟨fun _ => hvalClosed, _, hev3⟩
            · cases hcb3.symm.trans h1
            · cases hcb3.symm.trans h1
            · cases hcb3.symm.trans h1
      obtain ⟨hvalClosedFn, f3, hev3⟩ := hstep3
      -- Step 4: `$chk_lparams_unique(lpsOff, lpsLen)`
      simp only [List.cons_append] at hev3
      obtain ⟨_, _, hev3⟩ := step_localGet hev3; rw [hl2] at hev3
      obtain ⟨_, _, hev3⟩ := step_localGet hev3; rw [hl3] at hev3
      obtain ⟨fcU, _, argsU, _, resU, _, ccU, _, _, hpU, hccU, hcU, htU, hev3⟩ :=
        step_call henv218 decode_chk_lparams_unique hev3
      simp only [popArgs] at hpU
      obtain ⟨hargsU, hcsU⟩ := Prod.mk.inj (Option.some.inj hpU)
      rw [← hargsU] at hcU; rw [← hcsU] at hev3; simp only [List.nil_append, List.cons_append] at hcU
      obtain ⟨uRes, rfl⟩ := takeResults_one_eq_some htU
      obtain ⟨_, _, hev3⟩ := step_i32Eqz hev3
      by_cases hu0 : uRes = 0
      · subst hu0
        obtain ⟨_, _, _, _, _, _, hthZ, hrestZ⟩ := step_ifElse_true (by decide) hev3
        obtain ⟨_, _, hthZ⟩ := step_i32Const hthZ; obtain ⟨rfl, rfl⟩ := step_ret hthZ
        rcases hrestZ with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
        · cases h1
        · cases h1
        · cases h1
        · have h01 : (0 : UInt32) = 1 := by simp [takeResults] at hstk
          cases h01
      · have hokU : instrsCallsOnly isInferHelperFn chkLparamsUniqueInstrs = true := rfl
        rw [byteEvalInstrs_inferHelper_to_vertical_sub hsub hokU] at hcU
        have hu1 : uRes = 1 ∧ resU.stack = [1] := by
          unfold chkLparamsUniqueInstrs at hcU
          obtain ⟨_, _, hcU⟩ := step_i32Const hcU; obtain ⟨_, _, hcU⟩ := step_localSet hcU
          obtain ⟨_, _, _, _, _, _, hbb, hcb⟩ := step_block hcU
          obtain ⟨_, _, _, _, _, _, hlp, hcl⟩ := step_loop_head hbb
          rcases eval_chk_lparams_unique_outer lpsOff lpsLen _ 0 _ _ _ rfl rfl rfl (Nat.zero_le _) hlp with
            ⟨rfl, hst0⟩ | ⟨hcl0, _, _, hstkl, _⟩
          · rcases hcl with ⟨h0, _⟩ | ⟨_, rfl, rfl⟩
            · cases h0
            · rcases hcb with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _⟩ | ⟨_, rfl, rfl⟩
              · cases h0
              · cases h0
              · cases h0
              · rw [hst0] at htU; simp only [takeResults] at htU
                exact absurd (List.cons.inj (Option.some.inj htU)).1.symm hu0
          · rcases hcl with ⟨h0, _⟩ | ⟨_, rfl, rfl⟩
            · cases hcl0.symm.trans h0
            · rcases hcb with ⟨h0, _⟩ | ⟨_, htail⟩ | ⟨_, h0, _⟩ | ⟨h0, _⟩
              · cases hcl0.symm.trans h0
              · obtain ⟨_, _, htail⟩ := step_i32Const htail; obtain ⟨_, rfl⟩ := step_nil htail
                simp only [takeResults] at htU
                exact ⟨(List.cons.inj (Option.some.inj htU)).1.symm, by simp [hstkl]⟩
              · cases hcl0.symm.trans h0
              · cases hcl0.symm.trans h0
        obtain ⟨rfl, hstkU⟩ := hu1
        have hExecU : byteExecRaw verticalEnv fcU rawBody_chk_lparams_unique [lpsOff, lpsLen] g m =
            some ([1], resU.globals, resU.mem) := by
          unfold byteExecRaw; rw [decode_chk_lparams_unique]; dsimp only
          rw [hcU]; rcases hccU with rfl | rfl <;> simp [hstkU]
        obtain ⟨hlpsNodup, hgU, hmU⟩ := chk_lparams_unique_sound hExecU
        rw [hgU, hmU] at hev3; dsimp only at hev3
        obtain ⟨_, _, hev3⟩ := step_ifElse_false_empty (by decide) hev3
        -- Step 5: `$chk_expr_lparams_ok(typeE, lpsOff, lpsLen)` (fast path `htNoLp`)
        obtain ⟨_, _, hev3⟩ := step_localGet hev3; rw [hl4] at hev3
        obtain ⟨_, _, hev3⟩ := step_localGet hev3; rw [hl2] at hev3
        obtain ⟨_, _, hev3⟩ := step_localGet hev3; rw [hl3] at hev3
        obtain ⟨restLpT, hdecLpT⟩ := decode_chk_expr_lparams_ok_prefix
        obtain ⟨_, _, argsLpT, _, resLpT, _, _, _, _, hpLpT, _, hcLpT, htLpT, hev3⟩ :=
          step_call henv220 hdecLpT hev3
        simp only [popArgs] at hpLpT
        obtain ⟨hargsLpT, hcsLpT⟩ := Prod.mk.inj (Option.some.inj hpLpT)
        rw [← hargsLpT] at hcLpT; rw [← hcsLpT] at hev3
        simp only [List.nil_append, List.cons_append] at hcLpT
        obtain ⟨lpTRes, rfl⟩ := takeResults_one_eq_some htLpT
        obtain ⟨_, _, hev3⟩ := step_i32Eqz hev3
        have hok220 : instrsCallsOnly isInferHelperFn
            ([.localGet 0, .i32Eqz, .ifElse .empty [.i32Const 1, .ret] [],
              .localGet 0, .call FuncId.expr_get_has_lp, .i32Eqz, .ifElse .empty [.i32Const 1, .ret] []] ++ restLpT) = true :=
          inferHelperFn_closed 220 _ _ (by rfl) rfl hdecLpT
        simp only [List.cons_append, List.nil_append] at hok220
        rw [byteEvalInstrs_inferHelper_to_vertical_sub hsub hok220] at hcLpT
        have hl0t : initLocals [typeE, lpsOff, lpsLen] 0 = typeE := rfl
        obtain ⟨_, _, hcLpT⟩ := step_localGet hcLpT; rw [hl0t] at hcLpT
        obtain ⟨_, _, hcLpT⟩ := step_i32Eqz hcLpT
        have htNe0F : (boolToU32 (typeE == 0) != 0) = false := by rw [beq_false_of_ne (A.expr_valid_ne0 typeE htV)]; decide
        obtain ⟨_, _, hcLpT⟩ := step_ifElse_false_empty htNe0F hcLpT
        obtain ⟨_, _, hcLpT⟩ := step_localGet hcLpT; rw [hl0t] at hcLpT
        obtain ⟨_, _, _, _, _, _, _, _, _, hp49, _, hc49, ht49, hcLpT⟩ :=
          step_call (by rfl : verticalEnv 49 = some _) decode_expr_get_has_lp hcLpT
        simp only [popArgs] at hp49; cases hp49; simp only [List.nil_append] at hc49
        obtain ⟨_, hs49, hg49, hm49⟩ := eval_expr_get_has_lp hc49
        have hbit0 : (((m.read8 ((0x62000000 : UInt32) + (typeE >>> 3))).toUInt32 >>> (typeE &&& 7)) &&& 1) = 0 := by
          unfold exprHasLpBit at htNoLp; simpa [bne_eq_false_iff_eq] using htNoLp
        rw [hs49, hbit0] at ht49; simp only [takeResults] at ht49; cases ht49
        rw [hg49, hm49] at hcLpT; dsimp only at hcLpT
        obtain ⟨_, _, hcLpT⟩ := step_i32Eqz hcLpT
        obtain ⟨_, _, _, _, _, _, hthL, hrestL⟩ := step_ifElse_true (by decide) hcLpT
        obtain ⟨_, _, hthL⟩ := step_i32Const hthL; obtain ⟨rfl, rfl⟩ := step_ret hthL
        rcases hrestL with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
        · cases h1
        · cases h1
        · cases h1
        · have hlp1 : lpTRes = 1 := by simp only [takeResults] at htLpT; exact (List.cons.inj (Option.some.inj htLpT)).1.symm
          subst hlp1
          obtain ⟨_, _, hev3⟩ := step_ifElse_false_empty (by decide) hev3
          have htypeLpOk : (A.denoteExpr typeE).lparamsOk lps :=
            VExpr.lparamsOk_of_no_lp lps (A.denoteExpr typeE) (by rw [← A.expr_lp_sound typeE htV]; exact htNoLp)
          exact ⟨hfreshName, htypeClosed, hvalClosedFn, hlpsNodup, htypeLpOk, _, hev3⟩
  · have hfT : (fRes != 0) = true := by simp [bne, beq_false_of_ne hf0]
    obtain ⟨_, _, _, _, _, _, hth, hrest⟩ := step_ifElse_true hfT hev
    obtain ⟨_, _, hth⟩ := step_i32Const hth; obtain ⟨_, _, hth⟩ := step_localGet hth
    obtain ⟨_, _, hth⟩ := step_i32Const hth
    obtain ⟨_, _, _, _, _, _, _, _, _, hpE, _, _, htE, hth⟩ := step_call henv4 decode_set_error hth
    simp only [popArgs] at hpE; obtain ⟨_, hcsE⟩ := Prod.mk.inj (Option.some.inj hpE)
    rw [← hcsE] at hth; simp only [takeResults] at htE; cases htE
    obtain ⟨_, _, hth⟩ := step_i32Const hth; obtain ⟨rfl, rfl⟩ := step_ret hth
    rcases hrest with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
    · cases h1
    · cases h1
    · cases h1
    · have h01 : (0 : UInt32) = 1 := by simpa [takeResults] using hstk
      cases h01

-- =============================================================================
-- 2. Phase 3: Decl Alloc & Store under `SubEnv` + arbitrary post-typing `g6`
-- =============================================================================

/-- Phase 3 of `$chk_add_decl` allowing arbitrary monotone post-typing globals `g6`
    (with `g6 5 = g 5` and `g6 40 = g 40` from `DeclMonoInv`). -/
theorem eval_chk_add_decl_alloc_store_mono
    {envM : ModuleEnv} (hsub : SubEnv verticalEnvCore envM) (halloc : DeclAllocContract envM)
    {f6 : Nat} {loc6 : Nat → UInt32} {m m6 : ByteMem} {g g6 : Nat → UInt32} {env : VEnv}
    (A : ArenaValid m g env []) (A6 : ArenaValid m6 g6 env [])
    {kind name lpsOff lpsLen typeE valE hints reqProp : UInt32}
    {c : Control} {st' : ByteState}
    (hkind : kind = 1 ∨ kind = 2 ∨ (kind = 3 ∧ reqProp = 1))
    (hg6_5 : g6 5 = g 5) (hg6_40 : g6 40 = g 40)
    (hgInit : 1 < (g 5).toNat ∨ g 40 = 65535)
    (hloc6 : ∀ i < 8, loc6 i = initLocals [kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp] i)
    (hev : byteEvalInstrs envM f6 chkAddDeclAllocStoreInstrs
      { locals := loc6, globals := g6, mem := m6, stack := [] } = .ok c st')
    (hstk : takeResults 1 st'.stack = some [1]) :
    let lps := readU32ListFrom m lpsOff 0 lpsLen.toNat
    let d := mkDeclOfKind kind name lps (A.denoteExpr typeE) (A.denoteExpr valE) hints
    ∃ (did : UInt32) (mS6 : ByteMem),
      did ≠ 0 ∧ did = g 5 ∧ did.toNat < declMaxEntries ∧
      ∃ (gA : Nat → UInt32), gA = setAt g6 5 (did + 1) ∧
      mS6.sizeBytes = m6.sizeBytes ∧
      (∀ a : UInt32, a.toNat < (declAddr did).toNat ∨ (declAddr did).toNat + 64 ≤ a.toNat →
        mS6.read8 a = m6.read8 a) ∧
      mS6.read32 (declAddr did + 4) = d.name ∧
      mS6.read32 (declAddr did + 8) = lpsOff ∧
      mS6.read32 (declAddr did + 12) = lpsLen ∧
      mS6.read32 (declAddr did + 16) = typeE ∧
      d.lparams = lps ∧ d.type = A.denoteExpr typeE ∧ d.name = name ∧
      ∃ f8, byteEvalInstrs envM f8 chkAddDeclInsertTailInstrs
        { locals := setAt (setAt loc6 9 did) 10 (declAddr did), globals := gA, mem := mS6, stack := [] } = .ok c st' := by
  intro lps d
  unfold chkAddDeclAllocStoreInstrs at hev
  have hl0 : initLocals [kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp] 0 = kind := rfl
  have hl1 : initLocals [kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp] 1 = name := rfl
  have hl2 : initLocals [kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp] 2 = lpsOff := rfl; have hl3 : initLocals [kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp] 3 = lpsLen := rfl
  have hl4 : initLocals [kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp] 4 = typeE := rfl; have hl5 : initLocals [kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp] 5 = valE := rfl
  have hl6 : initLocals [kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp] 6 = hints := rfl
  have henv213 : envM 213 = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_decl_addr } := hsub 213 _ rfl
  obtain ⟨spec216, body216, hsp216, hdec216⟩ := call_inv_spec_body hev
  obtain ⟨hnp0, hnr1⟩ := halloc.1 spec216 hsp216
  obtain ⟨fc216, _, args216, _, resA, _, cc216, _, _, hp216, _, hc216, ht216, hev⟩ :=
    step_call hsp216 hdec216 hev
  rw [hnp0] at hp216; simp only [popArgs] at hp216; cases hp216; rw [hnr1] at ht216
  obtain ⟨did, rfl⟩ := takeResults_one_eq_some ht216
  obtain ⟨_, _, hev⟩ := step_localSet hev
  obtain ⟨_, _, hev⟩ := step_localGet hev; simp only [setAt, beq_self_eq_true, ↓reduceIte] at hev
  obtain ⟨_, _, hev⟩ := step_i32Eqz hev
  by_cases hdid0 : did = 0
  · subst hdid0
    obtain ⟨_, _, _, _, _, _, hthZ, hrestZ⟩ := step_ifElse_true (by decide) hev
    obtain ⟨_, _, hthZ⟩ := step_i32Const hthZ; obtain ⟨rfl, rfl⟩ := step_ret hthZ
    rcases hrestZ with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
    · cases h1
    · cases h1
    · cases h1
    · simp [takeResults] at hstk
  · have ht216' : takeResults spec216.numResults resA.stack = some [did] := by rw [hnr1]; exact ht216
    have hgInit6 : 1 < (g6 5).toNat ∨ g6 40 = 65535 := by rw [hg6_5, hg6_40]; exact hgInit
    obtain ⟨hdidEq6, hdidLt, hgA, hmASize, hmAAgree⟩ :=
      halloc.2 fc216 m6 g6 spec216 body216 cc216 resA did hsp216 hdec216 A6.mem_size hgInit6 hc216 ht216' hdid0
    have hdidEq : did = g 5 := hdidEq6.trans hg6_5
    have hdidF : (boolToU32 (did == 0) != 0) = false := by rw [beq_false_of_ne hdid0]; decide
    obtain ⟨_, _, hev⟩ := step_ifElse_false_empty hdidF hev
    obtain ⟨_, _, hev⟩ := step_localGet hev; simp only [setAt, beq_self_eq_true, ↓reduceIte] at hev
    obtain ⟨_, _, _, _, _, _, _, _, _, hp213, _, hc213, ht213, hev⟩ := step_call henv213 decode_chk_decl_addr hev
    simp only [popArgs] at hp213; cases hp213; simp only [List.nil_append] at hc213
    obtain ⟨_, hs213, hg213, hm213⟩ := eval_chk_decl_addr_any hc213
    rw [hs213] at ht213; simp only [takeResults] at ht213; cases ht213
    rw [hg213, hm213] at hev; dsimp only at hev
    obtain ⟨_, _, hev⟩ := step_localSet hev
    have hloc10 : ∀ i < 8, (setAt (setAt loc6 9 did) 10 (declAddr did)) i =
        initLocals [kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp] i := fun i hi => by
      simp [setAt, beq_false_of_ne (by omega : i ≠ 10), beq_false_of_ne (by omega : i ≠ 9), hloc6 i hi]
    have hda := declAddr_toNat did hdidLt
    have h0n : (0 : UInt32).toNat = 0 := rfl; have h4n : (4 : UInt32).toNat = 4 := rfl
    have h8n : (8 : UInt32).toNat = 8 := rfl; have h12n : (12 : UInt32).toNat = 12 := rfl
    have h16n : (16 : UInt32).toNat = 16 := rfl; have h20n : (20 : UInt32).toNat = 20 := rfl
    have h24n : (24 : UInt32).toNat = 24 := rfl
    -- 7 stores: kind, name, lpsOff, lpsLen, typeE, valE, hints
    obtain ⟨_, _, hev⟩ := step_localGet hev; simp only [setAt, beq_self_eq_true, ↓reduceIte] at hev
    obtain ⟨_, _, hev⟩ := step_localGet hev; rw [hloc10 0 (by decide), hl0] at hev
    obtain ⟨_, _, mS0, _, hea0, hst0, hev⟩ := step_i32Store hev
    rw [effectiveAddr_eq_add hea0 (by unfold declMaxEntries at hdidLt; omega)] at hst0
    obtain ⟨hsz0, hag0, _, _⟩ := store32_decl_field_facts hdidLt (by decide) hst0
    obtain ⟨_, _, hev⟩ := step_localGet hev; simp only [setAt, beq_self_eq_true, ↓reduceIte] at hev
    obtain ⟨_, _, hev⟩ := step_localGet hev; rw [hloc10 1 (by decide), hl1] at hev
    obtain ⟨_, _, mS1, _, hea1, hst1, hev⟩ := step_i32Store hev
    rw [effectiveAddr_eq_add hea1 (by unfold declMaxEntries at hdidLt; omega)] at hst1
    obtain ⟨hsz1, hag1, hr1_4, _⟩ := store32_decl_field_facts hdidLt (by decide) hst1
    obtain ⟨_, _, hev⟩ := step_localGet hev; simp only [setAt, beq_self_eq_true, ↓reduceIte] at hev
    obtain ⟨_, _, hev⟩ := step_localGet hev; rw [hloc10 2 (by decide), hl2] at hev
    obtain ⟨_, _, mS2, _, hea2, hst2, hev⟩ := step_i32Store hev
    rw [effectiveAddr_eq_add hea2 (by unfold declMaxEntries at hdidLt; omega)] at hst2
    obtain ⟨hsz2, hag2, hr2_8, hpr2⟩ := store32_decl_field_facts hdidLt (by decide) hst2
    obtain ⟨_, _, hev⟩ := step_localGet hev; simp only [setAt, beq_self_eq_true, ↓reduceIte] at hev
    obtain ⟨_, _, hev⟩ := step_localGet hev; rw [hloc10 3 (by decide), hl3] at hev
    obtain ⟨_, _, mS3, _, hea3, hst3, hev⟩ := step_i32Store hev
    rw [effectiveAddr_eq_add hea3 (by unfold declMaxEntries at hdidLt; omega)] at hst3
    obtain ⟨hsz3, hag3, hr3_12, hpr3⟩ := store32_decl_field_facts hdidLt (by decide) hst3
    obtain ⟨_, _, hev⟩ := step_localGet hev; simp only [setAt, beq_self_eq_true, ↓reduceIte] at hev
    obtain ⟨_, _, hev⟩ := step_localGet hev; rw [hloc10 4 (by decide), hl4] at hev
    obtain ⟨_, _, mS4, _, hea4, hst4, hev⟩ := step_i32Store hev
    rw [effectiveAddr_eq_add hea4 (by unfold declMaxEntries at hdidLt; omega)] at hst4
    obtain ⟨hsz4, hag4, hr4_16, hpr4⟩ := store32_decl_field_facts hdidLt (by decide) hst4
    obtain ⟨_, _, hev⟩ := step_localGet hev; simp only [setAt, beq_self_eq_true, ↓reduceIte] at hev
    obtain ⟨_, _, hev⟩ := step_localGet hev; rw [hloc10 5 (by decide), hl5] at hev
    obtain ⟨_, _, mS5, _, hea5, hst5, hev⟩ := step_i32Store hev
    rw [effectiveAddr_eq_add hea5 (by unfold declMaxEntries at hdidLt; omega)] at hst5
    obtain ⟨hsz5, hag5, _, hpr5⟩ := store32_decl_field_facts hdidLt (by decide) hst5
    obtain ⟨_, _, hev⟩ := step_localGet hev; simp only [setAt, beq_self_eq_true, ↓reduceIte] at hev
    obtain ⟨_, _, hev⟩ := step_localGet hev; rw [hloc10 6 (by decide), hl6] at hev
    obtain ⟨_, _, mS6, _, hea6, hst6, hev⟩ := step_i32Store hev
    rw [effectiveAddr_eq_add hea6 (by unfold declMaxEntries at hdidLt; omega)] at hst6
    obtain ⟨hsz6, hag6, _, hpr6⟩ := store32_decl_field_facts hdidLt (by decide) hst6
    exact ⟨did, mS6, hdid0, hdidEq, hdidLt, resA.globals, hgA, by omega,
      fun a ha => by rw [hag6 a ha, hag5 a ha, hag4 a ha, hag3 a ha, hag2 a ha, hag1 a ha, hag0 a ha, hmAAgree a ha],
      by rw [hpr6 4 (by decide) (by decide), hpr5 4 (by decide) (by decide), hpr4 4 (by decide) (by decide),
             hpr3 4 (by decide) (by decide), hpr2 4 (by decide) (by decide), hr1_4]
         rcases hkind with rfl | rfl | ⟨rfl, _⟩ <;> rfl,
      by rw [hpr6 8 (by decide) (by decide), hpr5 8 (by decide) (by decide), hpr4 8 (by decide) (by decide),
             hpr3 8 (by decide) (by decide), hr2_8],
      by rw [hpr6 12 (by decide) (by decide), hpr5 12 (by decide) (by decide), hpr4 12 (by decide) (by decide), hr3_12],
      by rw [hpr6 16 (by decide) (by decide), hpr5 16 (by decide) (by decide), hr4_16],
      by rcases hkind with rfl | rfl | ⟨rfl, _⟩ <;> rfl,
      by rcases hkind with rfl | rfl | ⟨rfl, _⟩ <;> rfl,
      by rcases hkind with rfl | rfl | ⟨rfl, _⟩ <;> rfl, _, hev⟩

-- =============================================================================
-- 3. Phase 4: `$env_insert` + Clean60 + Monotone Post-State `ArenaMono A A'`
-- =============================================================================

/-- Phase 4 of `$chk_add_decl` under `SubEnv verticalEnv envM` + `ArenaMono` + `DeclMonoInv`. -/
theorem eval_chk_add_decl_insert_finish_mono
    {envM : ModuleEnv} (hsub : SubEnv verticalEnvCore envM)
    {f8 : Nat} {loc6 : Nat → UInt32} {m m6 mS6 : ByteMem} {g g6 gA : Nat → UInt32} {env : VEnv}
    (A : ArenaValid m g env []) (A6 : ArenaValid m6 g6 env [])
    (hMono6 : ArenaMono A A6) (hInv6 : DeclMonoInv m g A6)
    {kind name lpsOff lpsLen typeE valE hints did : UInt32}
    {c : Control} {st' : ByteState}
    (hnameLt : name.toNat < 2097151)
    (hclean60 : m.read32 60 = 0)
    (htV : A.exprValid typeE)
    (hlpBuf : lpsLen.toNat = 0 ∨ (0x3C ≤ lpsOff.toNat ∧ lpsOff.toNat + lpsLen.toNat * 4 ≤ 0x05000000))
    (hAuxDisjDecl : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat →
      let did' := m.read32 (envHtAddr slot)
      did' ≠ 0 →
        (m.read32 (declAddr did' + 12)).toNat = 0 ∨
        (m.read32 (declAddr did' + 8)).toNat + (m.read32 (declAddr did' + 12)).toNat * 4 ≤ 0x32800000)
    (hdidFreshSlot : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat → m.read32 (envHtAddr slot) ≠ g 5)
    (hgCntGt1 : ¬(g 5 + 1 ≤ 1))
    (hgCntBound : (g 5 + 1).toNat ≤ declMaxEntries)
    (hnoGrow : ¬(g 40 < 0xFFFFF ∧ g 40 >>> 1 < g 5 + 1))
    (hfreshName : VEnv.find? env name = none)
    (hValid : Spec.ValidDecl env (mkDeclOfKind kind name (readU32ListFrom m lpsOff 0 lpsLen.toNat) (A.denoteExpr typeE) (A.denoteExpr valE) hints))
    (hdid0 : did ≠ 0) (hdidEq : did = g 5) (hdidLt : did.toNat < declMaxEntries)
    (hgA : gA = setAt g6 5 (did + 1))
    (hm1Size : mS6.sizeBytes = m6.sizeBytes)
    (hm1Agree : ∀ a : UInt32, a.toNat < (declAddr did).toNat ∨ (declAddr did).toNat + 64 ≤ a.toNat →
      mS6.read8 a = m6.read8 a)
    (hdName : mS6.read32 (declAddr did + 4) = (mkDeclOfKind kind name (readU32ListFrom m lpsOff 0 lpsLen.toNat) (A.denoteExpr typeE) (A.denoteExpr valE) hints).name)
    (hdLpOff : mS6.read32 (declAddr did + 8) = lpsOff)
    (hdLpLen : mS6.read32 (declAddr did + 12) = lpsLen)
    (hdTy : mS6.read32 (declAddr did + 16) = typeE)
    (hdLpsEq : (mkDeclOfKind kind name (readU32ListFrom m lpsOff 0 lpsLen.toNat) (A.denoteExpr typeE) (A.denoteExpr valE) hints).lparams = readU32ListFrom m lpsOff 0 lpsLen.toNat)
    (hdTyEq : (mkDeclOfKind kind name (readU32ListFrom m lpsOff 0 lpsLen.toNat) (A.denoteExpr typeE) (A.denoteExpr valE) hints).type = A.denoteExpr typeE)
    (hdNameEq : (mkDeclOfKind kind name (readU32ListFrom m lpsOff 0 lpsLen.toNat) (A.denoteExpr typeE) (A.denoteExpr valE) hints).name = name)
    (hev : byteEvalInstrs envM f8 chkAddDeclInsertTailInstrs
      { locals := setAt (setAt loc6 9 did) 10 (declAddr did), globals := gA, mem := mS6, stack := [] } = .ok c st')
    (hstk : takeResults 1 st'.stack = some [1]) :
    let lps := readU32ListFrom m lpsOff 0 lpsLen.toNat
    let d := mkDeclOfKind kind name lps (A.denoteExpr typeE) (A.denoteExpr valE) hints
    Spec.ValidDecl env d ∧
    (Spec.ValidEnv env → Spec.ValidEnv (d :: env)) ∧
    st'.globals 5 = g 5 + 1 ∧
    st'.globals 40 = g 40 ∧
    ∃ A' : ArenaValid st'.mem st'.globals (d :: env) [],
      (∀ e, A.exprValid e → A'.exprValid e ∧ A'.denoteExpr e = A.denoteExpr e) ∧
      (∀ l, A.lvlValid l → A'.lvlValid l ∧ A'.denoteLevel l = A.denoteLevel l) := by
  intro lps d
  unfold chkAddDeclInsertTailInstrs at hev
  obtain ⟨hg6_5, hg6_40, _, hmagMid, hmagDeclEnv, hAuxE6⟩ := hInv6
  have henv224 : envM 224 = some { numParams := 1, numResults := 1, rawBytes := rawBody_env_insert } := hsub 224 _ rfl
  have hda := declAddr_toNat did hdidLt
  have h8n : (8 : UInt32).toNat = 8 := rfl
  have h12n : (12 : UInt32).toNat = 12 := rfl
  obtain ⟨_, _, hev⟩ := step_localGet hev
  simp only [setAt, beq_iff_eq, show (9 : Nat) ≠ 10 by decide, beq_self_eq_true, ↓reduceIte] at hev
  obtain ⟨_, _, _, _, resIns, _, _, _, _, hpIns, hccIns, hcIns, htIns, hev⟩ :=
    step_call henv224 decode_env_insert hev
  simp only [popArgs] at hpIns; cases hpIns; simp only [List.nil_append] at hcIns
  obtain ⟨insRes, rfl⟩ := takeResults_one_eq_some htIns
  obtain ⟨_, _, hev⟩ := step_i32Eqz hev
  by_cases hins0 : insRes = 0
  · subst hins0
    obtain ⟨_, _, _, _, _, _, hthZ, hrestZ⟩ := step_ifElse_true (by decide) hev
    obtain ⟨_, _, hthZ⟩ := step_i32Const hthZ; obtain ⟨rfl, rfl⟩ := step_ret hthZ
    rcases hrestZ with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
    · cases h1
    · cases h1
    · cases h1
    · simp [takeResults] at hstk
  · have hinsF : (boolToU32 (insRes == 0) != 0) = false := by rw [beq_false_of_ne hins0]; decide
    obtain ⟨_, _, hev⟩ := step_ifElse_false_empty hinsF hev
    have hdidFresh6 : ∀ slot : UInt32, slot.toNat ≤ (g6 40).toNat → m6.read32 (envHtAddr slot) ≠ did := by
      intro slot hs; rw [hg6_40] at hs
      have hlt := Nat.le_trans hs A.env_mask_bound
      have hea := envHtAddr_toNat slot hlt
      have heq := (read32_eq_of_memAgreeOn hmagDeclEnv (c := envHtAddr slot) (by omega) (by omega) (by omega)).symm
      rw [heq, hdidEq]; exact hdidFreshSlot slot hs
    have hAuxD6 : ∀ slot : UInt32, slot.toNat ≤ (g6 40).toNat →
        let did' := m6.read32 (envHtAddr slot)
        did' ≠ 0 →
          (m6.read32 (declAddr did' + 12)).toNat = 0 ∨
          (m6.read32 (declAddr did' + 8)).toNat + (m6.read32 (declAddr did' + 12)).toNat * 4 ≤ 0x32800000 := by
      intro slot hs; rw [hg6_40] at hs
      have hlt := Nat.le_trans hs A.env_mask_bound
      have hea := envHtAddr_toNat slot hlt
      have heq := (read32_eq_of_memAgreeOn hmagDeclEnv (c := envHtAddr slot) (by omega) (by omega) (by omega)).symm
      dsimp only; rw [heq]; intro hne
      have hdlt := (A.env_ht_sound slot hs hne).1
      have hda' := declAddr_toNat _ hdlt
      have h8eq : (declAddr (m.read32 (envHtAddr slot)) + 8).toNat = (declAddr (m.read32 (envHtAddr slot))).toNat + 8 := by
        rw [UInt32.toNat_add, hda', h8n]; unfold declMaxEntries at hdlt; exact Nat.mod_eq_of_lt (by omega)
      have h12eq : (declAddr (m.read32 (envHtAddr slot)) + 12).toNat = (declAddr (m.read32 (envHtAddr slot))).toNat + 12 := by
        rw [UInt32.toNat_add, hda', h12n]; unfold declMaxEntries at hdlt; exact Nat.mod_eq_of_lt (by omega)
      have hr8 : m6.read32 (declAddr (m.read32 (envHtAddr slot)) + 8) = m.read32 (declAddr (m.read32 (envHtAddr slot)) + 8) :=
        (read32_eq_of_memAgreeOn hmagDeclEnv (c := declAddr (m.read32 (envHtAddr slot)) + 8)
          (by omega) (by unfold declMaxEntries at hdlt; omega) (by unfold declMaxEntries at hdlt; omega)).symm
      have hr12 : m6.read32 (declAddr (m.read32 (envHtAddr slot)) + 12) = m.read32 (declAddr (m.read32 (envHtAddr slot)) + 12) :=
        (read32_eq_of_memAgreeOn hmagDeclEnv (c := declAddr (m.read32 (envHtAddr slot)) + 12)
          (by omega) (by unfold declMaxEntries at hdlt; omega) (by unfold declMaxEntries at hdlt; omega)).symm
      rw [hr8, hr12]; exact hAuxDisjDecl slot hs hne
    have hdLpList : d.lparams.length = 0 ∨
        (0x2C ≤ (mS6.read32 (declAddr did + 8)).toNat ∧
         (mS6.read32 (declAddr did + 8)).toNat + d.lparams.length * 4 ≤ 0x32800000 ∧
         readU32ListFrom mS6 (mS6.read32 (declAddr did + 8)) 0 d.lparams.length = d.lparams) := by
      rw [hdLpOff, hdLpsEq, readU32ListFrom_length m lpsOff 0 lpsLen.toNat]
      rcases hlpBuf with h0 | ⟨hlo, hhi⟩
      · exact Or.inl h0
      · refine Or.inr ⟨by omega, by omega, ?_⟩
        have hagBuf : memAgreeOn mS6 m 0x3C 0x05000000 := fun a ha1 ha2 =>
          (hm1Agree a (Or.inl (by omega))).trans (hmagMid a ha1 ha2).symm
        exact readU32ListFrom_eq_of_memAgreeOn hagBuf 0 lpsLen.toNat hlo hhi (by decide)
    obtain ⟨htV6, htD6⟩ := hMono6.1 typeE htV
    obtain ⟨hgIns, hmagIns, A2, hA2lV, hA2lD, hA2eV, hA2eD⟩ :=
      eval_env_insert_preserves_arena
        (hsub 4 _ rfl) (hsub 213 _ rfl) (hsub 214 _ rfl)
        A6 hdid0 hdidLt hdidFresh6 (by rw [hdNameEq]; exact hfreshName) (by rw [hdNameEq]; exact hnameLt)
        hm1Size hm1Agree hdName
        (by rw [hdLpLen, hdLpsEq]; exact (readU32ListFrom_length m lpsOff 0 lpsLen.toNat).symm)
        hdLpList hAuxE6 hAuxD6
        (by rw [hdTy]; exact htV6)
        (by rw [hdTy, htD6, hdTyEq])
        hgA (by rw [hgA, hdidEq]; simp only [setAt, beq_self_eq_true, ↓reduceIte]; exact hgCntGt1)
        (by rw [hgA, hdidEq]; simp only [setAt, beq_self_eq_true, ↓reduceIte]; exact hgCntBound)
        (by rw [hgA, hdidEq]; simp only [setAt, beq_self_eq_true, beq_iff_eq, show (40 : Nat) ≠ 5 by decide, ↓reduceIte]; rw [hg6_40]; exact hnoGrow)
        hccIns hins0 hcIns htIns
    obtain ⟨_, _, hev⟩ := step_i32Const hev
    obtain ⟨_, ea60, _, hea60, hev⟩ := step_i32Load hev
    have hea60Eq : ea60 = 60 := by rw [effectiveAddr_zero] at hea60; exact Option.some.inj hea60.symm
    rw [hea60Eq] at hev
    have h60_0 : resIns.mem.read32 60 = 0 := by
      have h60_6 : m6.read32 60 = m.read32 60 :=
        (read32_eq_of_memAgreeOn hmagMid (c := 60) (by decide) (by decide) (by decide)).symm
      have h60_ins : resIns.mem.read32 60 = m6.read32 60 :=
        (read32_eq_of_memAgreeOn hmagIns (c := 60) (by decide) (by decide) (by decide)).symm
      rw [h60_ins, h60_6, hclean60]
    rw [h60_0] at hev
    obtain ⟨_, _, hev⟩ := step_ifElse_false_empty (by decide) hev
    obtain ⟨_, _, hev⟩ := step_i32Const hev
    obtain ⟨_, rfl⟩ := step_nil hev
    refine ⟨hValid, fun hve => Spec.ValidEnv.cons hve hValid,
      by rw [hgIns, hgA, hdidEq]; simp [setAt],
      by rw [hgIns, hgA]; simp [setAt, hg6_40],
      A2,
      fun e he => let ⟨he6, hd6⟩ := hMono6.1 e he; ⟨by rw [hA2eV]; exact he6, by rw [hA2eD, hd6]⟩,
      fun l hl => let ⟨hl6, hd6⟩ := hMono6.2 l hl; ⟨by rw [hA2lV]; exact hl6, by rw [hA2lD, hd6]⟩⟩

end VerticalSoundnessF3
