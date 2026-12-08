import Proofs.VerticalF2Split.DeclCheck
import Proofs.VerticalF2Split.AddDeclHelpers
import Proofs.VerticalF2Entry

namespace VerticalSoundnessF2

open Wasm Kernel Spec Generated.Vertical Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf Proofs.VerticalMid VerticalSoundness Proofs.VerticalF2 Proofs.VerticalF2Entry
open Proofs.DeclAlloc (WhnfFastPath)

/--
  Internal `byteEvalInstrs` form of `chk_add_decl_f2_sound` (takes `takeResults 1 st'.stack = some [1]`,
  allowing direct composition from `$add_axiom`, `$add_def`, and `$add_thm`).
-/
theorem eval_chk_add_decl_f2_sound
    {envM : ModuleEnv} (hext : ExtendsVerticalEnv envM)
    (hwhnf : WhnfEvalContract envM) (halloc : DeclAllocContract envM)
    {f : Nat} {m : ByteMem} {g : Nat → UInt32} {env : VEnv}
    (A : ArenaValid m g env [])
    {kind name lpsOff lpsLen typeE valE hints reqProp : UInt32}
    (hkind : kind = 1 ∨ kind = 2 ∨ (kind = 3 ∧ reqProp = 1))
    (hnameLt : name.toNat < 2097151)
    (hgInit : 1 < (g 5).toNat ∨ g 40 = 65535)
    (hclean60 : m.read32 60 = 0)
    (htV : A.exprValid typeE) (htF1 : FragmentF1 A typeE)
    (htTag : (A.denoteExpr typeE).tag = 1 ∨ (A.denoteExpr typeE).tag = 2 ∨ (A.denoteExpr typeE).tag = 3)
    (htNoLp : exprHasLpBit m typeE = false)
    (htTyWhnf : ∀ t, Spec.HasType env [] (A.denoteExpr typeE) (A.denoteExpr t) →
      A.exprValid t → WhnfFastPath (A.denoteExpr t))
    (hvInfo : kind ≠ 1 →
      A.exprValid valE ∧ FragmentF1 A valE ∧
      ((A.denoteExpr valE).tag = 1 ∨ (A.denoteExpr valE).tag = 2 ∨ (A.denoteExpr valE).tag = 3) ∧
      exprHasLpBit m valE = false ∧
      (∀ ty', Spec.HasType env [] (A.denoteExpr valE) (A.denoteExpr ty') → A.exprValid ty' → ty' = typeE))
    (hlpBuf : lpsLen.toNat = 0 ∨ (0x2C ≤ lpsOff.toNat ∧ lpsOff.toNat + lpsLen.toNat * 4 ≤ 0x32800000))
    (hAuxDisjExpr : ∀ e : UInt32, A.exprValid e → ∀ n ls, A.denoteExpr e = .const n ls →
      (m.read32 (exprAddr e + 12)).toNat = 0 ∨
      (m.read32 (exprAddr e + 8)).toNat + (m.read32 (exprAddr e + 12)).toNat * 4 ≤ 0x32800000)
    (hAuxDisjDecl : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat →
      let did' := m.read32 (envHtAddr slot)
      did' ≠ 0 →
        (m.read32 (declAddr did' + 12)).toNat = 0 ∨
        (m.read32 (declAddr did' + 8)).toNat + (m.read32 (declAddr did' + 12)).toNat * 4 ≤ 0x32800000)
    (hdidFreshSlot : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat → m.read32 (envHtAddr slot) ≠ g 5)
    (hgCntGt1 : ¬(g 5 + 1 ≤ 1))
    (hgCntBound : (g 5 + 1).toNat ≤ declMaxEntries)
    (hnoGrow : ¬(g 40 < 0xFFFFF ∧ g 40 >>> 1 < g 5 + 1))
    {c : Control} {st' : ByteState}
    (hev : byteEvalInstrs envM f chkAddDeclInstrs
      { locals := initLocals [kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp],
        globals := g, mem := m, stack := [] } = .ok c st')
    (hstk : takeResults 1 st'.stack = some [1]) :
    let lps := readU32ListFrom m lpsOff 0 lpsLen.toNat
    let d := mkDeclOfKind kind name lps (A.denoteExpr typeE) (A.denoteExpr valE) hints
    Spec.ValidDecl env d ∧
    (Spec.ValidEnv env → Spec.ValidEnv (d :: env)) ∧
    st'.globals = setAt g 5 (g 5 + 1) ∧
    ∃ A' : ArenaValid st'.mem st'.globals (d :: env) [],
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel ∧
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr := by
  intro lps d
  unfold chkAddDeclInstrs at hev
  have hl0 : initLocals [kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp] 0 = kind := rfl
  have hl1 : initLocals [kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp] 1 = name := rfl
  have hl2 : initLocals [kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp] 2 = lpsOff := rfl
  have hl3 : initLocals [kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp] 3 = lpsLen := rfl
  have hl4 : initLocals [kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp] 4 = typeE := rfl
  have hl5 : initLocals [kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp] 5 = valE := rfl
  have hl6 : initLocals [kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp] 6 = hints := rfl
  have hl7 : initLocals [kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp] 7 = reqProp := rfl
  have henv4 : envM 4 = some { numParams := 3, numResults := 0, rawBytes := rawBody_set_error } := by
    rw [hext 4 (by decide) (by decide)]; rfl
  have henv222 : envM 213 = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_decl_addr } := by
    rw [hext 213 (by decide) (by decide)]; rfl
  have henv226 : envM 217 = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_is_closed } := by
    rw [hext 217 (by decide) (by decide)]; rfl
  have henv227 : envM 218 = some { numParams := 2, numResults := 1, rawBytes := rawBody_chk_lparams_unique } := by
    rw [hext 218 (by decide) (by decide)]; rfl
  have henv229 : envM 220 = some { numParams := 3, numResults := 1, rawBytes := rawBody_chk_expr_lparams_ok } := by
    rw [hext 220 (by decide) (by decide)]; rfl
  have henv232 : envM 223 = some { numParams := 1, numResults := 1, rawBytes := rawBody_env_find } := by
    rw [hext 223 (by decide) (by decide)]; rfl
  have henv233 : envM 224 = some { numParams := 1, numResults := 1, rawBytes := rawBody_env_insert } := by
    rw [hext 224 (by decide) (by decide)]; rfl
  have henv235 : envM 226 = some { numParams := 1, numResults := 1, rawBytes := rawBody_ensure_sort } := by
    rw [hext 226 (by decide) (by decide)]; rfl
  have henv253 : envM 244 = some { numParams := 1, numResults := 1, rawBytes := rawBody_infer_type } := by
    rw [hext 244 (by decide) (by decide)]; rfl
  have henv256 : envM 247 = some { numParams := 3, numResults := 1, rawBytes := rawBody_chk_verify_decl_pair } := by
    rw [hext 247 (by decide) (by decide)]; rfl
  -- Step 1: `$env_find(name)` == 0 -> `VEnv.find? env name = none`
  obtain ⟨_, _, hev⟩ := step_localGet hev; rw [hl1] at hev
  obtain ⟨fcF, _, _, _, resF, _, ccF, _, _, hpF, hccF, hcF, htF, hev⟩ :=
    step_call henv232 decode_env_find hev
  simp only [popArgs] at hpF; cases hpF
  simp only [List.nil_append] at hcF
  obtain ⟨found, rfl⟩ := takeResults_one_eq_some htF
  obtain ⟨hgF, hmF⟩ := eval_env_find_readOnly hext hgInit hcF
  rw [hgF, hmF] at hev; dsimp only at hev
  have hfound0 : found = 0 := by
    refine Decidable.byContradiction fun hne => ?_
    have hcondT : (found != 0) = true := bne_iff_ne.mpr hne
    obtain ⟨_, _, _, _, _, _, hth, hrest⟩ := step_ifElse_true hcondT hev
    obtain ⟨_, _, hth⟩ := step_i32Const hth
    obtain ⟨_, _, hth⟩ := step_localGet hth
    obtain ⟨_, _, hth⟩ := step_i32Const hth
    obtain ⟨_, _, _, _, _, _, _, _, _, hpE, _, _, htE, hth⟩ := step_call henv4 decode_set_error hth
    simp only [popArgs] at hpE
    obtain ⟨_, hcsE⟩ := Prod.mk.inj (Option.some.inj hpE)
    rw [← hcsE] at hth
    simp only [takeResults] at htE; cases htE
    obtain ⟨_, _, hth⟩ := step_i32Const hth
    obtain ⟨rfl, rfl⟩ := step_ret hth
    rcases hrest with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
    · cases h1
    · cases h1
    · cases h1
    · have h01 : (0 : UInt32) = 1 := (by simpa [takeResults] using hstk); cases h01
  subst hfound0
  have hfreshName : VEnv.find? env name = none := by
    rw [byteEvalInstrs_f1Helper_to_vertical hext (by rfl)] at hcF
    obtain ⟨vf, hstkF⟩ := eval_env_find_stack_singleton A hcF
    rw [hstkF] at htF
    have hv0 : vf = 0 := by simpa [takeResults] using htF
    subst hv0
    have hExecF : byteExecRaw verticalEnv fcF rawBody_env_find [name] g m = some ([0], g, m) := by
      unfold byteExecRaw; rw [decode_env_find]; dsimp only
      rw [hcF]; rcases hccF with rfl | rfl <;> simp [hstkF, hgF, hmF]
    exact env_find_zero_fresh A hnameLt hExecF
  obtain ⟨_, _, hev⟩ := step_ifElse_false_empty (by decide) hev
  -- Step 2: `$chk_is_closed(typeE)` == 1 -> `(A.denoteExpr typeE).isClosed`
  obtain ⟨_, _, hev⟩ := step_localGet hev; rw [hl4] at hev
  obtain ⟨fcClT, _, _, _, resClT, _, ccClT, _, _, hpClT, hccClT, hcClT, htClT, hev⟩ :=
    step_call henv226 decode_chk_is_closed hev
  simp only [popArgs] at hpClT; cases hpClT
  simp only [List.nil_append] at hcClT
  obtain ⟨clT, rfl⟩ := takeResults_one_eq_some htClT
  obtain ⟨_, _, hev⟩ := step_i32Eqz hev
  have hclTNe0 : clT ≠ 0 := by
    intro h0; subst h0
    obtain ⟨_, _, _, _, _, _, hth, hrest⟩ := step_ifElse_true (by decide) hev
    obtain ⟨_, _, hth⟩ := step_i32Const hth
    obtain ⟨rfl, rfl⟩ := step_ret hth
    rcases hrest with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
    · cases h1
    · cases h1
    · cases h1
    · have h01 : (0 : UInt32) = 1 := (by simpa [takeResults] using hstk); cases h01
  have htypeClosed : (A.denoteExpr typeE).isClosed ∧ resClT.globals = g ∧ resClT.mem = m := by
    rw [byteEvalInstrs_f1Helper_to_vertical hext (by rfl)] at hcClT
    exact eval_chk_is_closed_ne0 A htV hclTNe0 hcClT htClT
  rw [htypeClosed.2.1, htypeClosed.2.2] at hev; dsimp only at hev
  have hclTF : (boolToU32 (clT == 0) != 0) = false := by rw [beq_false_of_ne hclTNe0]; decide
  obtain ⟨_, _, hev⟩ := step_ifElse_false_empty hclTF hev
  -- Step 3: if `kind ≠ 1`, `$chk_is_closed(valE)` == 1 -> `(A.denoteExpr valE).isClosed`
  obtain ⟨_, _, hev⟩ := step_localGet hev; rw [hl0] at hev
  obtain ⟨_, _, hev⟩ := step_i32Const hev
  obtain ⟨_, _, hev⟩ := step_i32Ne hev
  have hstep3 : (kind ≠ 1 → (A.denoteExpr valE).isClosed) ∧
      ∃ f3, byteEvalInstrs envM f3
        [.localGet 2, .localGet 3, .call FuncId.chk_lparams_unique, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
         .localGet 4, .localGet 2, .localGet 3, .call FuncId.chk_expr_lparams_ok, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
         .localGet 0, .i32Const 1, .i32Eq,
         .ifElse .empty
           [.localGet 4, .call FuncId.infer_type, .localSet 8,
            .localGet 8, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
            .localGet 8, .call FuncId.ensure_sort, .i32Const 0, .i32LtS, .ifElse .empty [.i32Const 0, .ret] []]
           [.localGet 5, .localGet 2, .localGet 3, .call FuncId.chk_expr_lparams_ok, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
            .localGet 5, .localGet 4, .localGet 7, .call FuncId.chk_verify_decl_pair, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] []],
         .call FuncId.chk_decl_alloc, .localSet 9,
         .localGet 9, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
         .localGet 9, .call FuncId.chk_decl_addr, .localSet 10,
         .localGet 10, .localGet 0, .i32Store 2 0,
         .localGet 10, .localGet 1, .i32Store 2 4,
         .localGet 10, .localGet 2, .i32Store 2 8,
         .localGet 10, .localGet 3, .i32Store 2 12,
         .localGet 10, .localGet 4, .i32Store 2 16,
         .localGet 10, .localGet 5, .i32Store 2 20,
         .localGet 10, .localGet 6, .i32Store 2 24,
         .localGet 9, .call FuncId.env_insert, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
         .i32Const 60, .i32Load 2 0,
         .ifElse .empty [.i32Const 60, .i32Const 0, .i32Store 2 0, .call FuncId.bump_cache_epoch] [],
         .i32Const 1]
        { locals := initLocals [kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp],
          globals := g, mem := m, stack := [] } = .ok c st' := by
    by_cases hk1 : kind = 1
    · subst hk1
      obtain ⟨f3, _, hev⟩ := step_ifElse_false_empty (by decide) hev
      exact ⟨fun hne => absurd rfl hne, f3, hev⟩
    · have hneT : (boolToU32 (kind != 1) != 0) = true := by rw [bne_iff_ne.mpr hk1]; decide
      obtain ⟨_, _, _, _, _, _, hth, hrest⟩ := step_ifElse_true hneT hev
      obtain ⟨_, _, hth⟩ := step_localGet hth; rw [hl5] at hth
      obtain ⟨fcClV, _, _, _, resClV, _, ccClV, _, _, hpClV, hccClV, hcClV, htClV, hth⟩ :=
        step_call henv226 decode_chk_is_closed hth
      simp only [popArgs] at hpClV; cases hpClV
      simp only [List.nil_append] at hcClV
      obtain ⟨clV, rfl⟩ := takeResults_one_eq_some htClV
      obtain ⟨_, _, hth⟩ := step_i32Eqz hth
      have hclVNe0 : clV ≠ 0 := by
        intro h0; subst h0
        obtain ⟨_, _, _, _, _, _, hthZ, hrestZ⟩ := step_ifElse_true (by decide) hth
        obtain ⟨_, _, hthZ⟩ := step_i32Const hthZ
        obtain ⟨rfl, rfl⟩ := step_ret hthZ
        rcases hrestZ with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
        · cases h1
        · cases h1
        · cases h1
        · rcases hrest with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
          · cases h1
          · cases h1
          · cases h1
          · have h01 : (0 : UInt32) = 1 := (by simpa [takeResults] using hstk); cases h01
      have hvalClosed : (A.denoteExpr valE).isClosed ∧ resClV.globals = g ∧ resClV.mem = m := by
        rw [byteEvalInstrs_f1Helper_to_vertical hext (by rfl)] at hcClV
        exact eval_chk_is_closed_ne0 A (hvInfo hk1).1 hclVNe0 hcClV htClV
      rw [hvalClosed.2.1, hvalClosed.2.2] at hth; dsimp only at hth
      have hclVF : (boolToU32 (clV == 0) != 0) = false := by rw [beq_false_of_ne hclVNe0]; decide
      obtain ⟨_, _, hth⟩ := step_ifElse_false_empty hclVF hth
      obtain ⟨hcb, rfl⟩ := step_nil hth
      rcases hrest with ⟨_, hev⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨h1, _⟩
      · exact ⟨fun _ => hvalClosed.1, _, hev⟩
      · cases hcb.symm.trans h1
      · cases hcb.symm.trans h1
      · cases hcb.symm.trans h1
  obtain ⟨hvalClosedFn, f3, hev⟩ := hstep3
  -- Step 4: `$chk_lparams_unique(lpsOff, lpsLen)` == 1 -> `lps.Nodup`
  obtain ⟨_, _, hev⟩ := step_localGet hev; rw [hl2] at hev
  obtain ⟨_, _, hev⟩ := step_localGet hev; rw [hl3] at hev
  obtain ⟨fcU, _, argsU, _, resU, _, ccU, _, _, hpU, hccU, hcU, htU, hev⟩ :=
    step_call henv227 decode_chk_lparams_unique hev
  simp only [popArgs] at hpU
  obtain ⟨hargsU, hcsU⟩ := Prod.mk.inj (Option.some.inj hpU)
  rw [← hargsU] at hcU; rw [← hcsU] at hev
  simp only [List.nil_append, List.cons_append] at hcU
  obtain ⟨uRes, rfl⟩ := takeResults_one_eq_some htU
  obtain ⟨_, _, hev⟩ := step_i32Eqz hev
  have huNe0 : uRes ≠ 0 := by
    intro h0; subst h0
    obtain ⟨_, _, _, _, _, _, hth, hrest⟩ := step_ifElse_true (by decide) hev
    obtain ⟨_, _, hth⟩ := step_i32Const hth
    obtain ⟨rfl, rfl⟩ := step_ret hth
    rcases hrest with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
    · cases h1
    · cases h1
    · cases h1
    · have h01 : (0 : UInt32) = 1 := (by simpa [takeResults] using hstk); cases h01
  have hu1 : uRes = 1 ∧ resU.stack = [1] := by
    rw [byteEvalInstrs_f1Helper_to_vertical hext (by rfl)] at hcU
    unfold chkLparamsUniqueInstrs at hcU
    obtain ⟨_, _, hcU⟩ := step_i32Const hcU
    obtain ⟨_, _, hcU⟩ := step_localSet hcU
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
          have h0 := (List.cons.inj (Option.some.inj htU)).1
          exact absurd h0.symm huNe0
    · rcases hcl with ⟨h0, _⟩ | ⟨_, rfl, rfl⟩
      · cases hcl0.symm.trans h0
      · rcases hcb with ⟨h0, _⟩ | ⟨_, htail⟩ | ⟨_, h0, _⟩ | ⟨h0, _⟩
        · cases hcl0.symm.trans h0
        · obtain ⟨_, _, htail⟩ := step_i32Const htail
          obtain ⟨_, rfl⟩ := step_nil htail
          simp only [takeResults] at htU
          exact ⟨(List.cons.inj (Option.some.inj htU)).1.symm, by simp [hstkl]⟩
        · cases hcl0.symm.trans h0
        · cases hcl0.symm.trans h0
  obtain ⟨rfl, hstkU⟩ := hu1
  have hlpsNodup : lps.Nodup ∧ resU.globals = g ∧ resU.mem = m := by
    rw [byteEvalInstrs_f1Helper_to_vertical hext (by rfl)] at hcU
    have hExecU : byteExecRaw verticalEnv fcU rawBody_chk_lparams_unique [lpsOff, lpsLen] g m =
        some ([1], resU.globals, resU.mem) := by
      unfold byteExecRaw; rw [decode_chk_lparams_unique]; dsimp only
      rw [hcU]; rcases hccU with rfl | rfl <;> simp [hstkU]
    exact chk_lparams_unique_sound hExecU
  rw [hlpsNodup.2.1, hlpsNodup.2.2] at hev; dsimp only at hev
  obtain ⟨_, _, hev⟩ := step_ifElse_false_empty (by decide) hev
  -- Step 5: `$chk_expr_lparams_ok(typeE, lpsOff, lpsLen)` == 1 -> `(A.denoteExpr typeE).lparamsOk lps`
  obtain ⟨_, _, hev⟩ := step_localGet hev; rw [hl4] at hev
  obtain ⟨_, _, hev⟩ := step_localGet hev; rw [hl2] at hev
  obtain ⟨_, _, hev⟩ := step_localGet hev; rw [hl3] at hev
  obtain ⟨restLpT, hdecLpT⟩ := decode_chk_expr_lparams_ok_prefix
  obtain ⟨fcLpT, _, argsLpT, _, resLpT, _, ccLpT, _, _, hpLpT, hccLpT, hcLpT, htLpT, hev⟩ :=
    step_call henv229 hdecLpT hev
  simp only [popArgs] at hpLpT
  obtain ⟨hargsLpT, hcsLpT⟩ := Prod.mk.inj (Option.some.inj hpLpT)
  rw [← hargsLpT] at hcLpT; rw [← hcsLpT] at hev
  simp only [List.nil_append, List.cons_append] at hcLpT
  obtain ⟨lpTRes, rfl⟩ := takeResults_one_eq_some htLpT
  obtain ⟨_, _, hev⟩ := step_i32Eqz hev
  have hlpTNe0 : lpTRes ≠ 0 := by
    intro h0; subst h0
    obtain ⟨_, _, _, _, _, _, hth, hrest⟩ := step_ifElse_true (by decide) hev
    obtain ⟨_, _, hth⟩ := step_i32Const hth
    obtain ⟨rfl, rfl⟩ := step_ret hth
    rcases hrest with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
    · cases h1
    · cases h1
    · cases h1
    · have h01 : (0 : UInt32) = 1 := (by simpa [takeResults] using hstk); cases h01
  -- Since `htNoLp : exprHasLpBit m typeE = false`, `chk_expr_lparams_ok` immediately returns `[1]`!
  have hlpT1 : lpTRes = 1 ∧ resLpT.globals = g ∧ resLpT.mem = m := by
    have hok229 : instrsCallsOnly isF1HelperFn
        ([.localGet 0, .i32Eqz, .ifElse .empty [.i32Const 1, .ret] [],
          .localGet 0, .call FuncId.expr_get_has_lp, .i32Eqz, .ifElse .empty [.i32Const 1, .ret] []] ++ restLpT) = true := by
      have hv229 : verticalEnv 220 = some { numParams := 3, numResults := 1, rawBytes := rawBody_chk_expr_lparams_ok } := rfl
      exact f1HelperFn_closed 220 _ _ (by rfl) hv229 hdecLpT
    simp only [List.cons_append, List.nil_append] at hok229
    rw [byteEvalInstrs_f1Helper_to_vertical hext hok229] at hcLpT
    have hl0t : initLocals [typeE, lpsOff, lpsLen] 0 = typeE := rfl
    obtain ⟨_, _, hcLpT⟩ := step_localGet hcLpT; rw [hl0t] at hcLpT
    obtain ⟨_, _, hcLpT⟩ := step_i32Eqz hcLpT
    have htNe0F : (boolToU32 (typeE == 0) != 0) = false := by rw [beq_false_of_ne (A.expr_valid_ne0 typeE htV)]; decide
    obtain ⟨_, _, hcLpT⟩ := step_ifElse_false_empty htNe0F hcLpT
    obtain ⟨_, _, hcLpT⟩ := step_localGet hcLpT; rw [hl0t] at hcLpT
    obtain ⟨_, _, _, _, _, _, _, _, _, hp49, _, hc49, ht49, hcLpT⟩ :=
      step_call (by rfl : verticalEnv 49 = some _) decode_expr_get_has_lp hcLpT
    simp only [popArgs] at hp49; cases hp49
    simp only [List.nil_append] at hc49
    obtain ⟨_, hs49, hg49, hm49⟩ := eval_expr_get_has_lp hc49
    have hbit0 : (((m.read8 ((0x62000000 : UInt32) + (typeE >>> 3))).toUInt32 >>> (typeE &&& 7)) &&& 1) = 0 := by
      unfold exprHasLpBit at htNoLp
      simpa [bne_eq_false_iff_eq] using htNoLp
    rw [hs49, hbit0] at ht49; simp only [takeResults] at ht49; cases ht49
    rw [hg49, hm49] at hcLpT; dsimp only at hcLpT
    obtain ⟨_, _, hcLpT⟩ := step_i32Eqz hcLpT
    obtain ⟨_, _, _, _, _, _, hthL, hrestL⟩ := step_ifElse_true (by decide) hcLpT
    obtain ⟨_, _, hthL⟩ := step_i32Const hthL
    obtain ⟨rfl, rfl⟩ := step_ret hthL
    rcases hrestL with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
    · cases h1
    · cases h1
    · cases h1
    · simp only [takeResults] at htLpT
      exact ⟨(List.cons.inj (Option.some.inj htLpT)).1.symm, rfl, rfl⟩
  obtain ⟨rfl, hglpT, hmlpT⟩ := hlpT1
  have htypeLpOk : (A.denoteExpr typeE).lparamsOk lps :=
    VExpr.lparamsOk_of_no_lp lps (A.denoteExpr typeE) (by rw [← A.expr_lp_sound typeE htV]; exact htNoLp)
  rw [hglpT, hmlpT] at hev; dsimp only at hev
  obtain ⟨_, _, hev⟩ := step_ifElse_false_empty (by decide) hev
  -- Step 6: Branch on `kind == 1` (Axiom) vs `kind ≠ 1` (Def / Thm)
  obtain ⟨_, _, hev⟩ := step_localGet hev; rw [hl0] at hev
  obtain ⟨_, _, hev⟩ := step_i32Const hev
  obtain ⟨_, _, hev⟩ := step_i32Eq hev
  have hstep6 : ∃ (f6 : Nat) (loc6 : Nat → UInt32) (m6 : ByteMem) (A6 : ArenaValid m6 g env []),
      (∀ i < 8, loc6 i = initLocals [kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp] i) ∧
      A6.exprValid = A.exprValid ∧ A6.denoteExpr = A.denoteExpr ∧
      A6.lvlValid = A.lvlValid ∧ A6.denoteLevel = A.denoteLevel ∧
      memAgreeOn m m6 0x2C 0x35000000 ∧
      Spec.ValidDecl env d ∧
      byteEvalInstrs envM f6
        [.call FuncId.chk_decl_alloc, .localSet 9,
         .localGet 9, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
         .localGet 9, .call FuncId.chk_decl_addr, .localSet 10,
         .localGet 10, .localGet 0, .i32Store 2 0,
         .localGet 10, .localGet 1, .i32Store 2 4,
         .localGet 10, .localGet 2, .i32Store 2 8,
         .localGet 10, .localGet 3, .i32Store 2 12,
         .localGet 10, .localGet 4, .i32Store 2 16,
         .localGet 10, .localGet 5, .i32Store 2 20,
         .localGet 10, .localGet 6, .i32Store 2 24,
         .localGet 9, .call FuncId.env_insert, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
         .i32Const 60, .i32Load 2 0,
         .ifElse .empty [.i32Const 60, .i32Const 0, .i32Store 2 0, .call FuncId.bump_cache_epoch] [],
         .i32Const 1]
        { locals := loc6, globals := g, mem := m6, stack := [] } = .ok c st' := by
    by_cases hk1 : kind = 1
    · -- Axiom branch (`kind == 1`): `$infer_type(typeE)` + `$ensure_sort(ty0)`
      have hcondT : (boolToU32 (kind == 1) != 0) = true := by rw [hk1]; decide
      obtain ⟨_, _, _, _, _, _, hth, hrest⟩ := step_ifElse_true hcondT hev
      obtain ⟨_, _, hth⟩ := step_localGet hth; rw [hl4] at hth
      obtain ⟨appB, lamB, piB, letB, litNatB, litStrB, projB, hdecInf⟩ := decode_infer_type
      obtain ⟨_, _, _, _, resI, _, _, _, _, hpI, _, hcI, htI, hth⟩ := step_call henv253 hdecInf hth
      simp only [popArgs] at hpI; cases hpI
      simp only [List.nil_append] at hcI
      obtain ⟨ty0, rfl⟩ := takeResults_one_eq_some htI
      obtain ⟨_, _, hth⟩ := step_localSet hth
      obtain ⟨_, _, hth⟩ := step_localGet hth
      simp only [setAt, beq_self_eq_true, ↓reduceIte] at hth
      obtain ⟨_, _, hth⟩ := step_i32Eqz hth
      by_cases hty0 : ty0 = 0
      · subst hty0
        obtain ⟨_, _, _, _, _, _, hthZ, hrestZ⟩ := step_ifElse_true (by decide) hth
        obtain ⟨_, _, hthZ⟩ := step_i32Const hthZ
        obtain ⟨rfl, rfl⟩ := step_ret hthZ
        rcases hrestZ with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
        · cases h1
        · cases h1
        · cases h1
        · rcases hrest with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
          · cases h1
          · cases h1
          · cases h1
          · have h01 : (0 : UInt32) = 1 := (by simpa [takeResults] using hstk); cases h01
      · obtain ⟨hgI, hmagI, _, ⟨AI, hAIeV, hAIeD, hAIlV, hAIlD⟩, htyV, hTyp⟩ :=
          eval_infer_type_f1_ext hext hdecInf A htV htF1 htTag hcI htI hty0
        have hty0F : (boolToU32 (ty0 == 0) != 0) = false := by rw [beq_false_of_ne hty0]; decide
        obtain ⟨_, _, hth⟩ := step_ifElse_false_empty hty0F hth
        obtain ⟨_, _, hth⟩ := step_localGet hth
        simp only [setAt, beq_self_eq_true, ↓reduceIte] at hth
        obtain ⟨_, _, _, _, resS, _, _, _, _, hpS, _, hcS, htS, hth⟩ :=
          step_call henv235 decode_ensure_sort hth
        simp only [popArgs] at hpS; cases hpS
        simp only [List.nil_append] at hcS
        obtain ⟨lvl, rfl⟩ := takeResults_one_eq_some htS
        obtain ⟨_, _, hth⟩ := step_i32Const hth
        obtain ⟨_, _, hth⟩ := step_i32LtS hth
        by_cases hneg : toInt32 lvl < 0
        · have hltT : (boolToU32 (decide (toInt32 lvl < toInt32 0)) != 0) = true := by
            have : toInt32 0 = 0 := rfl
            rw [this]; simp [hneg, boolToU32]
          obtain ⟨_, _, _, _, _, _, hthZ, hrestZ⟩ := step_ifElse_true hltT hth
          obtain ⟨_, _, hthZ⟩ := step_i32Const hthZ
          obtain ⟨rfl, rfl⟩ := step_ret hthZ
          rcases hrestZ with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
          · cases h1
          · cases h1
          · cases h1
          · rcases hrest with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
            · cases h1
            · cases h1
            · cases h1
            · have h01 : (0 : UInt32) = 1 := (by simpa [takeResults] using hstk); cases h01
        · have hltF : (boolToU32 (decide (toInt32 lvl < toInt32 0)) != 0) = false := by
            have : toInt32 0 = 0 := rfl
            rw [this]; simp [hneg, boolToU32]
          obtain ⟨_, _, hth⟩ := step_ifElse_false_empty hltF hth
          obtain ⟨hcb, rfl⟩ := step_nil hth
          have htyV' : AI.exprValid ty0 := by rw [hAIeV]; exact htyV
          have htyFast : WhnfFastPath (AI.denoteExpr ty0) := by rw [hAIeD]; exact htTyWhnf ty0 hTyp htyV
          rw [hgI] at hcS
          obtain ⟨hgS, hmagS, _, ⟨AS, hASeV, hASeD, hASlV, hASlD⟩, hlvlV, hDefEq⟩ :=
            ensure_sort_f2_sound hext hwhnf AI htyV' htyFast hcS htS hneg
          rw [hAIeD, hAIlD] at hDefEq
          have hTySort : Spec.HasType env [] (A.denoteExpr typeE) (.sort (A.denoteLevel lvl)) :=
            Spec.HasType.conv hTyp hDefEq (Spec.HasType.sort (A.denoteLevel lvl))
          have hValid : Spec.ValidDecl env d := by
            dsimp only [d, mkDeclOfKind]
            rw [hk1]; simp only [beq_self_eq_true, ↓reduceIte, Spec.ValidDecl]
            exact ⟨hfreshName, hlpsNodup.1, htypeClosed.1, htypeLpOk, A.denoteLevel lvl, hTySort⟩
          rcases hrest with ⟨_, hev6⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨h1, _⟩
          · have hAS' : ∃ A6 : ArenaValid resS.mem g env [],
                A6.exprValid = A.exprValid ∧ A6.denoteExpr = A.denoteExpr ∧
                A6.lvlValid = A.lvlValid ∧ A6.denoteLevel = A.denoteLevel := by
              cases hgS
              exact ⟨AS, hASeV.trans hAIeV, hASeD.trans hAIeD, hASlV.trans hAIlV, hASlD.trans hAIlD⟩
            obtain ⟨A6, hA6eV, hA6eD, hA6lV, hA6lD⟩ := hAS'
            rw [hgS] at hev6
            refine ⟨_, _, resS.mem, A6, ?_, hA6eV, hA6eD, hA6lV, hA6lD, memAgreeOn_trans hmagI hmagS, hValid, hev6⟩
            intro i hi; simp [setAt, beq_false_of_ne (by omega : i ≠ 8)]
          · cases hcb.symm.trans h1
          · cases hcb.symm.trans h1
          · cases hcb.symm.trans h1
    · -- Def / Thm branch (`kind ≠ 1`): `$chk_expr_lparams_ok(valE, ...)` + `$chk_verify_decl_pair(valE, typeE, reqProp)`
      obtain ⟨hvV, hvF1, hvTag, hvNoLp, hvalInferEq⟩ := hvInfo hk1
      have hcondF : (boolToU32 (kind == 1) != 0) = false := by rw [beq_false_of_ne hk1]; decide
      obtain ⟨_, _, _, _, _, _, hel, hrest⟩ := step_ifElse hev
      rw [hcondF] at hel; simp only [Bool.false_eq_true, ↓reduceIte] at hel
      obtain ⟨_, _, hel⟩ := step_localGet hel; rw [hl5] at hel
      obtain ⟨_, _, hel⟩ := step_localGet hel; rw [hl2] at hel
      obtain ⟨_, _, hel⟩ := step_localGet hel; rw [hl3] at hel
      obtain ⟨restLpV, hdecLpV⟩ := decode_chk_expr_lparams_ok_prefix
      obtain ⟨_, _, argsLpV, _, resLpV, _, _, _, _, hpLpV, _, hcLpV, htLpV, hel⟩ :=
        step_call henv229 hdecLpV hel
      simp only [popArgs] at hpLpV
      obtain ⟨hargsLpV, hcsLpV⟩ := Prod.mk.inj (Option.some.inj hpLpV)
      rw [← hargsLpV] at hcLpV; rw [← hcsLpV] at hel
      simp only [List.nil_append, List.cons_append] at hcLpV
      obtain ⟨lpVRes, rfl⟩ := takeResults_one_eq_some htLpV
      obtain ⟨_, _, hel⟩ := step_i32Eqz hel
      have hlpV1 : lpVRes = 1 ∧ resLpV.globals = g ∧ resLpV.mem = m := by
        have hok229 : instrsCallsOnly isF1HelperFn
            ([.localGet 0, .i32Eqz, .ifElse .empty [.i32Const 1, .ret] [],
              .localGet 0, .call FuncId.expr_get_has_lp, .i32Eqz, .ifElse .empty [.i32Const 1, .ret] []] ++ restLpV) = true := by
          have hv229 : verticalEnv 220 = some { numParams := 3, numResults := 1, rawBytes := rawBody_chk_expr_lparams_ok } := rfl
          exact f1HelperFn_closed 220 _ _ (by rfl) hv229 hdecLpV
        simp only [List.cons_append, List.nil_append] at hok229
        rw [byteEvalInstrs_f1Helper_to_vertical hext hok229] at hcLpV
        have hl0v : initLocals [valE, lpsOff, lpsLen] 0 = valE := rfl
        obtain ⟨_, _, hcLpV⟩ := step_localGet hcLpV; rw [hl0v] at hcLpV
        obtain ⟨_, _, hcLpV⟩ := step_i32Eqz hcLpV
        have hvNe0F : (boolToU32 (valE == 0) != 0) = false := by rw [beq_false_of_ne (A.expr_valid_ne0 valE hvV)]; decide
        obtain ⟨_, _, hcLpV⟩ := step_ifElse_false_empty hvNe0F hcLpV
        obtain ⟨_, _, hcLpV⟩ := step_localGet hcLpV; rw [hl0v] at hcLpV
        obtain ⟨_, _, _, _, _, _, _, _, _, hp49, _, hc49, ht49, hcLpV⟩ :=
          step_call (by rfl : verticalEnv 49 = some _) decode_expr_get_has_lp hcLpV
        simp only [popArgs] at hp49; cases hp49
        simp only [List.nil_append] at hc49
        obtain ⟨_, hs49, hg49, hm49⟩ := eval_expr_get_has_lp hc49
        have hbit0 : (((m.read8 ((0x62000000 : UInt32) + (valE >>> 3))).toUInt32 >>> (valE &&& 7)) &&& 1) = 0 := by
          unfold exprHasLpBit at hvNoLp
          simpa [bne_eq_false_iff_eq] using hvNoLp
        rw [hs49, hbit0] at ht49; simp only [takeResults] at ht49; cases ht49
        rw [hg49, hm49] at hcLpV; dsimp only at hcLpV
        obtain ⟨_, _, hcLpV⟩ := step_i32Eqz hcLpV
        obtain ⟨_, _, _, _, _, _, hthL, hrestL⟩ := step_ifElse_true (by decide) hcLpV
        obtain ⟨_, _, hthL⟩ := step_i32Const hthL
        obtain ⟨rfl, rfl⟩ := step_ret hthL
        rcases hrestL with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
        · cases h1
        · cases h1
        · cases h1
        · simp only [takeResults] at htLpV
          exact ⟨(List.cons.inj (Option.some.inj htLpV)).1.symm, rfl, rfl⟩
      obtain ⟨rfl, hglpV, hmlpV⟩ := hlpV1
      have hvalLpOk : (A.denoteExpr valE).lparamsOk lps :=
        VExpr.lparamsOk_of_no_lp lps (A.denoteExpr valE) (by rw [← A.expr_lp_sound valE hvV]; exact hvNoLp)
      rw [hglpV, hmlpV] at hel; dsimp only at hel
      obtain ⟨_, _, hel⟩ := step_ifElse_false_empty (by decide) hel
      -- Call `$chk_verify_decl_pair(valE, typeE, reqProp)` (256)
      obtain ⟨_, _, hel⟩ := step_localGet hel; rw [hl5] at hel
      obtain ⟨_, _, hel⟩ := step_localGet hel; rw [hl4] at hel
      obtain ⟨_, _, hel⟩ := step_localGet hel; rw [hl7] at hel
      obtain ⟨restP, hdecP⟩ := decode_chk_verify_decl_pair_prefix
      obtain ⟨_, _, argsP, _, resP, _, _, _, _, hpP, _, hcP, htP, hel⟩ :=
        step_call henv256 hdecP hel
      simp only [popArgs] at hpP
      obtain ⟨hargsP, hcsP⟩ := Prod.mk.inj (Option.some.inj hpP)
      rw [← hargsP] at hcP; rw [← hcsP] at hel
      simp only [List.nil_append, List.cons_append] at hcP
      obtain ⟨pRes, rfl⟩ := takeResults_one_eq_some htP
      obtain ⟨_, _, hel⟩ := step_i32Eqz hel
      by_cases hp0 : pRes = 0
      · subst hp0
        obtain ⟨_, _, _, _, _, _, hthZ, hrestZ⟩ := step_ifElse_true (by decide) hel
        obtain ⟨_, _, hthZ⟩ := step_i32Const hthZ
        obtain ⟨rfl, rfl⟩ := step_ret hthZ
        rcases hrestZ with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
        · cases h1
        · cases h1
        · cases h1
        · rcases hrest with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
          · cases h1
          · cases h1
          · cases h1
          · have h01 : (0 : UInt32) = 1 := (by simpa [takeResults] using hstk); cases h01
      · have hpF : (boolToU32 (pRes == 0) != 0) = false := by rw [beq_false_of_ne hp0]; decide
        obtain ⟨_, _, hel⟩ := step_ifElse_false_empty hpF hel
        obtain ⟨hcb, rfl⟩ := step_nil hel
        obtain ⟨hgP, hmagP, ⟨AP, hAPeV, hAPeD, hAPlV, hAPlD⟩, hTySort, hPropSort, hValTyp⟩ :=
          chk_verify_decl_pair_f2_sound hext hwhnf hdecP A hvV hvF1 hvTag htV htF1 htTag htTyWhnf hvalInferEq hcP hp0 htP
        have hValid : Spec.ValidDecl env d := by
          rcases hkind with rfl | rfl | ⟨rfl, rfl⟩
          · exact absurd rfl hk1
          · dsimp only [d, mkDeclOfKind]; simp only [Spec.ValidDecl]
            exact ⟨hfreshName, hlpsNodup.1, htypeClosed.1, hvalClosedFn hk1, htypeLpOk, hvalLpOk, hTySort, hValTyp⟩
          · dsimp only [d, mkDeclOfKind]; simp only [Spec.ValidDecl]
            exact ⟨hfreshName, hlpsNodup.1, htypeClosed.1, hvalClosedFn hk1, htypeLpOk, hvalLpOk, hPropSort rfl, hValTyp⟩
        rcases hrest with ⟨_, hev6⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨h1, _⟩
        · have hAP' : ∃ A6 : ArenaValid resP.mem g env [],
              A6.exprValid = A.exprValid ∧ A6.denoteExpr = A.denoteExpr ∧
              A6.lvlValid = A.lvlValid ∧ A6.denoteLevel = A.denoteLevel := by
            cases hgP; exact ⟨AP, hAPeV, hAPeD, hAPlV, hAPlD⟩
          obtain ⟨A6, hA6eV, hA6eD, hA6lV, hA6lD⟩ := hAP'
          rw [hgP] at hev6
          exact ⟨_, _, resP.mem, A6, fun _ _ => rfl, hA6eV, hA6eD, hA6lV, hA6lD, hmagP, hValid, hev6⟩
        · cases hcb.symm.trans h1
        · cases hcb.symm.trans h1
        · cases hcb.symm.trans h1
  obtain ⟨f6, loc6, m6, A6, hloc6, hA6eV, hA6eD, hA6lV, hA6lD, hmag6, hValid, hev⟩ := hstep6
  -- Step 7: Call `$chk_decl_alloc()` (225) via `DeclAllocContract`
  obtain ⟨spec225, body225, hsp225, hdec225⟩ := call_inv_spec_body hev
  obtain ⟨hnp0, hnr1⟩ := halloc.1 spec225 hsp225
  obtain ⟨fc225, _, args225, _, resA, retA, cc225, _, _, hp225, _, hc225, ht225, hev⟩ :=
    step_call hsp225 hdec225 hev
  rw [hnp0] at hp225; simp only [popArgs] at hp225; cases hp225
  rw [hnr1] at ht225
  obtain ⟨did, rfl⟩ := takeResults_one_eq_some ht225
  obtain ⟨_, _, hev⟩ := step_localSet hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  simp only [setAt, beq_self_eq_true, ↓reduceIte] at hev
  obtain ⟨_, _, hev⟩ := step_i32Eqz hev
  by_cases hdid0 : did = 0
  · subst hdid0
    obtain ⟨_, _, _, _, _, _, hthZ, hrestZ⟩ := step_ifElse_true (by decide) hev
    obtain ⟨_, _, hthZ⟩ := step_i32Const hthZ
    obtain ⟨rfl, rfl⟩ := step_ret hthZ
    rcases hrestZ with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
    · cases h1
    · cases h1
    · cases h1
    · have h01 : (0 : UInt32) = 1 := (by simpa [takeResults] using hstk); cases h01
  · have ht225' : takeResults spec225.numResults resA.stack = some [did] := by rw [hnr1]; exact ht225
    obtain ⟨hdidEq, hdidLt, hgA, hmASize, hmAAgree⟩ :=
      halloc.2 fc225 m6 g spec225 body225 cc225 resA did hsp225 hdec225 A6.mem_size hgInit hc225 ht225' hdid0
    have hdidF : (boolToU32 (did == 0) != 0) = false := by rw [beq_false_of_ne hdid0]; decide
    obtain ⟨_, _, hev⟩ := step_ifElse_false_empty hdidF hev
    -- Step 8: `addr := $chk_decl_addr(did)` (222) and 7 `i32.store`s at `addr + 0..24`!
    obtain ⟨_, _, hev⟩ := step_localGet hev
    simp only [setAt, beq_self_eq_true, ↓reduceIte] at hev
    obtain ⟨_, _, _, _, _, _, _, _, _, hp222, _, hc222, ht222, hev⟩ :=
      step_call henv222 decode_chk_decl_addr hev
    simp only [popArgs] at hp222; cases hp222
    simp only [List.nil_append] at hc222
    obtain ⟨_, hs222, hg222, hm222⟩ := eval_chk_decl_addr_any hc222
    rw [hs222] at ht222; simp only [takeResults] at ht222; cases ht222
    rw [hg222, hm222] at hev; dsimp only at hev
    obtain ⟨_, _, hev⟩ := step_localSet hev
    have hloc10 : ∀ i < 8, (setAt (setAt loc6 9 did) 10 (declAddr did)) i =
        initLocals [kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp] i := by
      intro i hi; simp [setAt, beq_false_of_ne (by omega : i ≠ 10), beq_false_of_ne (by omega : i ≠ 9), hloc6 i hi]
    have hda := declAddr_toNat did hdidLt
    have h0n : (0 : UInt32).toNat = 0 := rfl
    have h4n : (4 : UInt32).toNat = 4 := rfl
    have h8n : (8 : UInt32).toNat = 8 := rfl
    have h12n : (12 : UInt32).toNat = 12 := rfl
    have h16n : (16 : UInt32).toNat = 16 := rfl
    have h20n : (20 : UInt32).toNat = 20 := rfl
    have h24n : (24 : UInt32).toNat = 24 := rfl
    -- Store 0: `addr + 0 := kind`
    obtain ⟨_, _, hev⟩ := step_localGet hev; simp only [setAt, beq_self_eq_true, ↓reduceIte] at hev
    obtain ⟨_, _, hev⟩ := step_localGet hev; rw [hloc10 0 (by decide), hl0] at hev
    obtain ⟨_, ea0, mS0, _, hea0, hst0, hev⟩ := step_i32Store hev
    have hea0Eq : ea0 = declAddr did + 0 := effectiveAddr_eq_add hea0 (by unfold declMaxEntries at hdidLt; omega)
    rw [hea0Eq] at hst0
    obtain ⟨hsz0, hag0, _, _⟩ := store32_decl_field_facts hdidLt (by decide) hst0
    -- Store 1: `addr + 4 := name`
    obtain ⟨_, _, hev⟩ := step_localGet hev; simp only [setAt, beq_self_eq_true, ↓reduceIte] at hev
    obtain ⟨_, _, hev⟩ := step_localGet hev; rw [hloc10 1 (by decide), hl1] at hev
    obtain ⟨_, ea1, mS1, _, hea1, hst1, hev⟩ := step_i32Store hev
    have hea1Eq : ea1 = declAddr did + 4 := effectiveAddr_eq_add hea1 (by unfold declMaxEntries at hdidLt; omega)
    rw [hea1Eq] at hst1
    obtain ⟨hsz1, hag1, hr1_4, _⟩ := store32_decl_field_facts hdidLt (by decide) hst1
    -- Store 2: `addr + 8 := lpsOff`
    obtain ⟨_, _, hev⟩ := step_localGet hev; simp only [setAt, beq_self_eq_true, ↓reduceIte] at hev
    obtain ⟨_, _, hev⟩ := step_localGet hev; rw [hloc10 2 (by decide), hl2] at hev
    obtain ⟨_, ea2, mS2, _, hea2, hst2, hev⟩ := step_i32Store hev
    have hea2Eq : ea2 = declAddr did + 8 := effectiveAddr_eq_add hea2 (by unfold declMaxEntries at hdidLt; omega)
    rw [hea2Eq] at hst2
    obtain ⟨hsz2, hag2, hr2_8, hpr2⟩ := store32_decl_field_facts hdidLt (by decide) hst2
    -- Store 3: `addr + 12 := lpsLen`
    obtain ⟨_, _, hev⟩ := step_localGet hev; simp only [setAt, beq_self_eq_true, ↓reduceIte] at hev
    obtain ⟨_, _, hev⟩ := step_localGet hev; rw [hloc10 3 (by decide), hl3] at hev
    obtain ⟨_, ea3, mS3, _, hea3, hst3, hev⟩ := step_i32Store hev
    have hea3Eq : ea3 = declAddr did + 12 := effectiveAddr_eq_add hea3 (by unfold declMaxEntries at hdidLt; omega)
    rw [hea3Eq] at hst3
    obtain ⟨hsz3, hag3, hr3_12, hpr3⟩ := store32_decl_field_facts hdidLt (by decide) hst3
    -- Store 4: `addr + 16 := typeE`
    obtain ⟨_, _, hev⟩ := step_localGet hev; simp only [setAt, beq_self_eq_true, ↓reduceIte] at hev
    obtain ⟨_, _, hev⟩ := step_localGet hev; rw [hloc10 4 (by decide), hl4] at hev
    obtain ⟨_, ea4, mS4, _, hea4, hst4, hev⟩ := step_i32Store hev
    have hea4Eq : ea4 = declAddr did + 16 := effectiveAddr_eq_add hea4 (by unfold declMaxEntries at hdidLt; omega)
    rw [hea4Eq] at hst4
    obtain ⟨hsz4, hag4, hr4_16, hpr4⟩ := store32_decl_field_facts hdidLt (by decide) hst4
    -- Store 5: `addr + 20 := valE`
    obtain ⟨_, _, hev⟩ := step_localGet hev; simp only [setAt, beq_self_eq_true, ↓reduceIte] at hev
    obtain ⟨_, _, hev⟩ := step_localGet hev; rw [hloc10 5 (by decide), hl5] at hev
    obtain ⟨_, ea5, mS5, _, hea5, hst5, hev⟩ := step_i32Store hev
    have hea5Eq : ea5 = declAddr did + 20 := effectiveAddr_eq_add hea5 (by unfold declMaxEntries at hdidLt; omega)
    rw [hea5Eq] at hst5
    obtain ⟨hsz5, hag5, _, hpr5⟩ := store32_decl_field_facts hdidLt (by decide) hst5
    -- Store 6: `addr + 24 := hints`
    obtain ⟨_, _, hev⟩ := step_localGet hev; simp only [setAt, beq_self_eq_true, ↓reduceIte] at hev
    obtain ⟨_, _, hev⟩ := step_localGet hev; rw [hloc10 6 (by decide), hl6] at hev
    obtain ⟨_, ea6, mS6, _, hea6, hst6, hev⟩ := step_i32Store hev
    have hea6Eq : ea6 = declAddr did + 24 := effectiveAddr_eq_add hea6 (by unfold declMaxEntries at hdidLt; omega)
    rw [hea6Eq] at hst6
    obtain ⟨hsz6, hag6, _, hpr6⟩ := store32_decl_field_facts hdidLt (by decide) hst6
    -- Combine the 7 store facts into `mS6`!
    have hm1Size : mS6.sizeBytes = m6.sizeBytes := by omega
    have hm1Agree : ∀ a : UInt32, a.toNat < (declAddr did).toNat ∨ (declAddr did).toNat + 64 ≤ a.toNat →
        mS6.read8 a = m6.read8 a := fun a ha => by
      rw [hag6 a ha, hag5 a ha, hag4 a ha, hag3 a ha, hag2 a ha, hag1 a ha, hag0 a ha, hmAAgree a ha]
    have hdName : mS6.read32 (declAddr did + 4) = d.name := by
      rw [hpr6 4 (by decide) (by decide), hpr5 4 (by decide) (by decide),
          hpr4 4 (by decide) (by decide), hpr3 4 (by decide) (by decide),
          hpr2 4 (by decide) (by decide), hr1_4]
      rcases hkind with rfl | rfl | ⟨rfl, _⟩ <;> rfl
    have hdLpOff : mS6.read32 (declAddr did + 8) = lpsOff := by
      rw [hpr6 8 (by decide) (by decide), hpr5 8 (by decide) (by decide),
          hpr4 8 (by decide) (by decide), hpr3 8 (by decide) (by decide), hr2_8]
    have hdLpLen : mS6.read32 (declAddr did + 12) = lpsLen := by
      rw [hpr6 12 (by decide) (by decide), hpr5 12 (by decide) (by decide),
          hpr4 12 (by decide) (by decide), hr3_12]
    have hdTy : mS6.read32 (declAddr did + 16) = typeE := by
      rw [hpr6 16 (by decide) (by decide), hpr5 16 (by decide) (by decide), hr4_16]
    have hdLpsEq : d.lparams = lps := by rcases hkind with rfl | rfl | ⟨rfl, _⟩ <;> rfl
    have hdTyEq : d.type = A.denoteExpr typeE := by rcases hkind with rfl | rfl | ⟨rfl, _⟩ <;> rfl
    have hdNameEq : d.name = name := by rcases hkind with rfl | rfl | ⟨rfl, _⟩ <;> rfl
    -- Step 9: Call `$env_insert(did)` (233) -> `ArenaValid m2 g2 (d :: env) []`!
    obtain ⟨_, _, hev⟩ := step_localGet hev
    simp only [setAt, beq_iff_eq, show (9 : Nat) ≠ 10 by decide, beq_self_eq_true, ↓reduceIte] at hev
    obtain ⟨fcIns, _, _, _, resIns, _, ccIns, _, _, hpIns, hccIns, hcIns, htIns, hev⟩ :=
      step_call henv233 decode_env_insert hev
    simp only [popArgs] at hpIns; cases hpIns
    simp only [List.nil_append] at hcIns
    obtain ⟨insRes, rfl⟩ := takeResults_one_eq_some htIns
    obtain ⟨_, _, hev⟩ := step_i32Eqz hev
    by_cases hins0 : insRes = 0
    · subst hins0
      obtain ⟨_, _, _, _, _, _, hthZ, hrestZ⟩ := step_ifElse_true (by decide) hev
      obtain ⟨_, _, hthZ⟩ := step_i32Const hthZ
      obtain ⟨rfl, rfl⟩ := step_ret hthZ
      rcases hrestZ with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
      · cases h1
      · cases h1
      · cases h1
      · have h01 : (0 : UInt32) = 1 := (by simpa [takeResults] using hstk); cases h01
    · have hinsF : (boolToU32 (insRes == 0) != 0) = false := by rw [beq_false_of_ne hins0]; decide
      obtain ⟨_, _, hev⟩ := step_ifElse_false_empty hinsF hev
      -- Apply `eval_env_insert_preserves_arena` directly on `A6`!
      have hdidFresh6 : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat → m6.read32 (envHtAddr slot) ≠ did := by
        intro slot hs
        have hlt := Nat.le_trans hs A.env_mask_bound
        have hea := envHtAddr_toNat slot hlt
        have heq := (read32_eq_of_memAgreeOn hmag6 (c := envHtAddr slot) (by omega) (by omega) (by omega)).symm
        rw [heq, hdidEq]; exact hdidFreshSlot slot hs
      have hAuxE6 : ∀ e : UInt32, A6.exprValid e → ∀ n ls, A6.denoteExpr e = .const n ls →
          (m6.read32 (exprAddr e + 12)).toNat = 0 ∨
          (m6.read32 (exprAddr e + 8)).toNat + (m6.read32 (exprAddr e + 12)).toNat * 4 ≤ 0x32800000 := by
        intro e he n ls hde
        rw [hA6eV] at he; rw [hA6eD] at hde
        have hlt := A.expr_valid_lt e he
        have hea := exprAddr_toNat e hlt
        have h8eq : (exprAddr e + 8).toNat = (exprAddr e).toNat + 8 := by
          rw [UInt32.toNat_add, hea, h8n]; unfold exprMaxEntries at hlt; exact Nat.mod_eq_of_lt (by omega)
        have h12eq : (exprAddr e + 12).toNat = (exprAddr e).toNat + 12 := by
          rw [UInt32.toNat_add, hea, h12n]; unfold exprMaxEntries at hlt; exact Nat.mod_eq_of_lt (by omega)
        have hr8 : m6.read32 (exprAddr e + 8) = m.read32 (exprAddr e + 8) :=
          (read32_eq_of_memAgreeOn hmag6 (c := exprAddr e + 8) (by omega) (by unfold exprMaxEntries at hlt; omega) (by unfold exprMaxEntries at hlt; omega)).symm
        have hr12 : m6.read32 (exprAddr e + 12) = m.read32 (exprAddr e + 12) :=
          (read32_eq_of_memAgreeOn hmag6 (c := exprAddr e + 12) (by omega) (by unfold exprMaxEntries at hlt; omega) (by unfold exprMaxEntries at hlt; omega)).symm
        rw [hr8, hr12]; exact hAuxDisjExpr e he n ls hde
      have hAuxD6 : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat →
          let did' := m6.read32 (envHtAddr slot)
          did' ≠ 0 →
            (m6.read32 (declAddr did' + 12)).toNat = 0 ∨
            (m6.read32 (declAddr did' + 8)).toNat + (m6.read32 (declAddr did' + 12)).toNat * 4 ≤ 0x32800000 := by
        intro slot hs
        have hlt := Nat.le_trans hs A.env_mask_bound
        have hea := envHtAddr_toNat slot hlt
        have heq := (read32_eq_of_memAgreeOn hmag6 (c := envHtAddr slot) (by omega) (by omega) (by omega)).symm
        dsimp only; rw [heq]; intro hne
        have hdlt := (A.env_ht_sound slot hs hne).1
        have hda' := declAddr_toNat _ hdlt
        have h8eq : (declAddr (m.read32 (envHtAddr slot)) + 8).toNat = (declAddr (m.read32 (envHtAddr slot))).toNat + 8 := by
          rw [UInt32.toNat_add, hda', h8n]; unfold declMaxEntries at hdlt; exact Nat.mod_eq_of_lt (by omega)
        have h12eq : (declAddr (m.read32 (envHtAddr slot)) + 12).toNat = (declAddr (m.read32 (envHtAddr slot))).toNat + 12 := by
          rw [UInt32.toNat_add, hda', h12n]; unfold declMaxEntries at hdlt; exact Nat.mod_eq_of_lt (by omega)
        have hr8 : m6.read32 (declAddr (m.read32 (envHtAddr slot)) + 8) = m.read32 (declAddr (m.read32 (envHtAddr slot)) + 8) :=
          (read32_eq_of_memAgreeOn hmag6 (c := declAddr _ + 8) (by omega) (by unfold declMaxEntries at hdlt; omega) (by unfold declMaxEntries at hdlt; omega)).symm
        have hr12 : m6.read32 (declAddr (m.read32 (envHtAddr slot)) + 12) = m.read32 (declAddr (m.read32 (envHtAddr slot)) + 12) :=
          (read32_eq_of_memAgreeOn hmag6 (c := declAddr _ + 12) (by omega) (by unfold declMaxEntries at hdlt; omega) (by unfold declMaxEntries at hdlt; omega)).symm
        rw [hr8, hr12]; exact hAuxDisjDecl slot hs hne
      have hdLpList : d.lparams.length = 0 ∨
          (0x2C ≤ (mS6.read32 (declAddr did + 8)).toNat ∧
           (mS6.read32 (declAddr did + 8)).toNat + d.lparams.length * 4 ≤ 0x32800000 ∧
           readU32ListFrom mS6 (mS6.read32 (declAddr did + 8)) 0 d.lparams.length = d.lparams) := by
        rw [hdLpOff, hdLpsEq]
        have hlenEq : lps.length = lpsLen.toNat := readU32ListFrom_length m lpsOff 0 lpsLen.toNat
        rw [hlenEq]
        rcases hlpBuf with h0 | ⟨hlo, hhi⟩
        · exact Or.inl h0
        · refine Or.inr ⟨hlo, hhi, ?_⟩
          have hagBuf : memAgreeOn mS6 m 0x2C 0x32800000 := fun a ha1 ha2 => by
            have h1 := hm1Agree a (Or.inl (by omega))
            have h2 := (hmag6 a ha1 (by omega)).symm
            exact h1.trans h2
          exact readU32ListFrom_eq_of_memAgreeOn hagBuf 0 lpsLen.toNat hlo hhi (by decide)
      obtain ⟨hgIns, hmagIns, A2, hA2lV, hA2lD, hA2eV, hA2eD⟩ :=
        eval_env_insert_preserves_arena
          (hext 4 (by decide) (by decide)) (hext 213 (by decide) (by decide)) (hext 214 (by decide) (by decide))
          A6 hdid0 hdidLt hdidFresh6 (by rw [hdNameEq]; exact hfreshName) (by rw [hdNameEq]; exact hnameLt)
          hm1Size hm1Agree hdName
          (by rw [hdLpLen, hdLpsEq]; exact (readU32ListFrom_length m lpsOff 0 lpsLen.toNat).symm)
          hdLpList hAuxE6 hAuxD6
          (by rw [hdTy, hA6eV]; exact htV)
          (by rw [hdTy, hA6eD, hdTyEq])
          hgA (by rw [hgA, hdidEq]; simp only [setAt, beq_self_eq_true, ↓reduceIte]; exact hgCntGt1)
          (by rw [hgA, hdidEq]; simp only [setAt, beq_self_eq_true, ↓reduceIte]; exact hgCntBound)
          (by rw [hgA, hdidEq]; simp only [setAt, beq_self_eq_true, beq_iff_eq, show (40 : Nat) ≠ 5 by decide, ↓reduceIte]; exact hnoGrow)
          hccIns hins0 hcIns htIns
      -- Step 10: Check `mem[60] == 0` -> returns `[1]`!
      obtain ⟨_, _, hev⟩ := step_i32Const hev
      obtain ⟨_, ea60, _, hea60, hev⟩ := step_i32Load hev
      have hea60Eq : ea60 = 60 := by rw [effectiveAddr_zero] at hea60; exact Option.some.inj hea60.symm
      rw [hea60Eq] at hev
      have h60_0 : resIns.mem.read32 60 = 0 := by
        have h60_6 : m6.read32 60 = m.read32 60 :=
          (read32_eq_of_memAgreeOn hmag6 (c := 60) (by decide) (by decide) (by decide)).symm
        have h60_ins : resIns.mem.read32 60 = m6.read32 60 :=
          (read32_eq_of_memAgreeOn hmagIns (c := 60) (by decide) (by decide) (by decide)).symm
        rw [h60_ins, h60_6, hclean60]
      rw [h60_0] at hev
      obtain ⟨_, _, hev⟩ := step_ifElse_false_empty (by decide) hev
      obtain ⟨_, _, hev⟩ := step_i32Const hev
      obtain ⟨_, rfl⟩ := step_nil hev
      exact ⟨hValid, fun hEnv => Spec.ValidEnv.cons hEnv hValid,
        hgIns.trans (by rw [hgA, hdidEq]),
        A2, hA2lV.trans hA6lV, hA2lD.trans hA6lD, hA2eV.trans hA6eV, hA2eD.trans hA6eD⟩

/--
  **Flagship Theorem F2-3 (`chk_add_decl_f2_sound`)**:
  Executing the **ACTUAL Wasm32 declaration-acceptance kernel entry point `$chk_add_decl` (func 257)**
  (`rawBody_chk_add_decl`) on `(kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp)`
  for `kind ∈ {1 (Axiom), 2 (Def), 3 (Thm)}` in a valid `ByteMem` (`ArenaValid m g env []`):
  If `$chk_add_decl` returns `[1]`, then for `d := mkDeclOfKind kind name lps (denoteExpr typeE) (denoteExpr valE) hints`:
  1. **`Spec.ValidDecl env d`** (and if `Spec.ValidEnv env`, then **`Spec.ValidEnv (d :: env)`**), AND
  2. **`ArenaValid m' g' (d :: env) []`** is **PRESERVED** in the post-state `ByteMem`
     (with identical `lvlValid`, `denoteLevel`, `exprValid`, `denoteExpr`)!
-/
theorem chk_add_decl_f2_sound
    {envM : ModuleEnv} (hext : ExtendsVerticalEnv envM)
    (hwhnf : WhnfEvalContract envM) (halloc : DeclAllocContract envM)
    {f : Nat} {m m' : ByteMem} {g g' : Nat → UInt32} {env : VEnv}
    (A : ArenaValid m g env [])
    {kind name lpsOff lpsLen typeE valE hints reqProp : UInt32}
    (hkind : kind = 1 ∨ kind = 2 ∨ (kind = 3 ∧ reqProp = 1))
    (hnameLt : name.toNat < 2097151)
    (hgInit : 1 < (g 5).toNat ∨ g 40 = 65535)
    (hclean60 : m.read32 60 = 0)
    (htV : A.exprValid typeE) (htF1 : FragmentF1 A typeE)
    (htTag : (A.denoteExpr typeE).tag = 1 ∨ (A.denoteExpr typeE).tag = 2 ∨ (A.denoteExpr typeE).tag = 3)
    (htNoLp : exprHasLpBit m typeE = false)
    (htTyWhnf : ∀ t, Spec.HasType env [] (A.denoteExpr typeE) (A.denoteExpr t) →
      A.exprValid t → WhnfFastPath (A.denoteExpr t))
    (hvInfo : kind ≠ 1 →
      A.exprValid valE ∧ FragmentF1 A valE ∧
      ((A.denoteExpr valE).tag = 1 ∨ (A.denoteExpr valE).tag = 2 ∨ (A.denoteExpr valE).tag = 3) ∧
      exprHasLpBit m valE = false ∧
      (∀ ty', Spec.HasType env [] (A.denoteExpr valE) (A.denoteExpr ty') → A.exprValid ty' → ty' = typeE))
    (hlpBuf : lpsLen.toNat = 0 ∨ (0x2C ≤ lpsOff.toNat ∧ lpsOff.toNat + lpsLen.toNat * 4 ≤ 0x32800000))
    (hAuxDisjExpr : ∀ e : UInt32, A.exprValid e → ∀ n ls, A.denoteExpr e = .const n ls →
      (m.read32 (exprAddr e + 12)).toNat = 0 ∨
      (m.read32 (exprAddr e + 8)).toNat + (m.read32 (exprAddr e + 12)).toNat * 4 ≤ 0x32800000)
    (hAuxDisjDecl : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat →
      let did' := m.read32 (envHtAddr slot)
      did' ≠ 0 →
        (m.read32 (declAddr did' + 12)).toNat = 0 ∨
        (m.read32 (declAddr did' + 8)).toNat + (m.read32 (declAddr did' + 12)).toNat * 4 ≤ 0x32800000)
    (hdidFreshSlot : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat → m.read32 (envHtAddr slot) ≠ g 5)
    (hgCntGt1 : ¬(g 5 + 1 ≤ 1))
    (hgCntBound : (g 5 + 1).toNat ≤ declMaxEntries)
    (hnoGrow : ¬(g 40 < 0xFFFFF ∧ g 40 >>> 1 < g 5 + 1))
    (hExec : byteExecRaw envM f rawBody_chk_add_decl
      [kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp] g m = some ([1], g', m')) :
    let lps := readU32ListFrom m lpsOff 0 lpsLen.toNat
    let d := mkDeclOfKind kind name lps (A.denoteExpr typeE) (A.denoteExpr valE) hints
    Spec.ValidDecl env d ∧
    (Spec.ValidEnv env → Spec.ValidEnv (d :: env)) ∧
    g' = setAt g 5 (g 5 + 1) ∧
    ∃ A' : ArenaValid m' g' (d :: env) [],
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel ∧
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr := by
  obtain ⟨_, st', _, hev, hstk, hg', hm'⟩ := byteExecRaw_inv decode_chk_add_decl hExec
  rw [← hg', ← hm']
  exact eval_chk_add_decl_f2_sound hext hwhnf halloc A hkind hnameLt hgInit hclean60
    htV htF1 htTag htNoLp htTyWhnf hvInfo hlpBuf hAuxDisjExpr hAuxDisjDecl
    hdidFreshSlot hgCntGt1 hgCntBound hnoGrow hev (by simp [hstk, takeResults])


end VerticalSoundnessF2
