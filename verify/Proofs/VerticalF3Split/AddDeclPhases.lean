import Proofs.VerticalF2Split.AddDeclHelpers
import Proofs.VerticalF2Split.F1Lift
import Proofs.VerticalF2Split.Contracts
import Proofs.VerticalMidSplit.LParams
import Proofs.VerticalF2Entry
import VerticalSoundness

namespace VerticalSoundnessF3

open Wasm Kernel Spec Generated.Vertical
open Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf Proofs.VerticalMid
open VerticalSoundness Proofs.VerticalF2 Proofs.VerticalF2Entry VerticalSoundnessF2

/-- Remaining instructions of `$chk_add_decl` after Phase 1 (Steps 1-5 header checks). -/
def chkAddDeclAfterHeaderInstrs : List Instr :=
  [.localGet 0, .i32Const 1, .i32Eq,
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

/-- Remaining instructions of `$chk_add_decl` after Phase 2 (Step 6 typing). -/
def chkAddDeclAllocStoreInstrs : List Instr :=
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

/-- Remaining instructions of `$chk_add_decl` after Phase 3 (Steps 7-8 decl alloc & field stores). -/
def chkAddDeclInsertTailInstrs : List Instr :=
  [.localGet 9, .call FuncId.env_insert, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
   .i32Const 60, .i32Load 2 0,
   .ifElse .empty [.i32Const 60, .i32Const 0, .i32Store 2 0, .call FuncId.bump_cache_epoch] [],
   .i32Const 1]

theorem eval_env_insert_store_slot
    {envM : ModuleEnv} (h4 : envM 4 = verticalEnv 4)
    (h222 : envM 213 = verticalEnv 213) (h223 : envM 214 = verticalEnv 214)
    {f : Nat} {m1 : ByteMem} {g1 : Nat → UInt32} {did dname res : UInt32}
    {c : Control} {st' : ByteState}
    (hmaskLe : (g1 40).toNat ≤ 0x1FFFFF)
    (hdName : m1.read32 (declAddr did + 4) = dname)
    (hg1CntGt1 : ¬(g1 5 ≤ 1))
    (hnoGrow : ¬(g1 40 < 0xFFFFF ∧ g1 5 > g1 40 >>> 1))
    (hc : c = .normal ∨ c = .ret) (hresNe0 : res ≠ 0)
    (hev : byteEvalInstrs envM f envInsertInstrs ⟨initLocals [did], g1, m1, []⟩ = .ok c st')
    (hstk : takeResults 1 st'.stack = some [res]) :
    ∃ slotStar : UInt32, slotStar.toNat ≤ (g1 40).toNat ∧
      m1.store32 (envHtAddr slotStar) did = some st'.mem := by
  unfold envInsertInstrs at hev
  have hl0 : initLocals [did] 0 = did := rfl
  obtain ⟨_, _, hev⟩ := step_globalGet hev
  obtain ⟨_, _, hev⟩ := step_i32Const hev
  obtain ⟨_, _, hev⟩ := step_i32LeU hev
  have hf1 : (boolToU32 (decide (g1 5 ≤ 1)) != 0) = false := by simp [hg1CntGt1, boolToU32]
  obtain ⟨_, _, hev⟩ := step_ifElse_false_empty hf1 hev
  obtain ⟨_, _, hev⟩ := step_globalGet hev
  obtain ⟨_, _, hev⟩ := step_i32Const hev
  obtain ⟨_, _, hev⟩ := step_i32LtU hev
  obtain ⟨_, _, hev⟩ := step_globalGet hev
  obtain ⟨_, _, hev⟩ := step_globalGet hev
  obtain ⟨_, _, hev⟩ := step_i32Const hev
  obtain ⟨_, _, hev⟩ := step_i32ShrU hev
  obtain ⟨_, _, hev⟩ := step_i32GtU hev
  obtain ⟨_, _, hev⟩ := step_i32And hev
  have hf2 : ((boolToU32 (decide (g1 40 < 1048575)) &&&
      boolToU32 (decide (g1 40 >>> (1 &&& 31) < g1 5))) != 0) = false := by
    rw [boolToU32_and, boolToU32_ne_zero]
    have h1 : (1 : UInt32) &&& 31 = 1 := by decide
    have h2 : (1048575 : UInt32) = 0xFFFFF := by decide
    rw [h1, h2]
    cases hb1 : decide (g1 40 < 0xFFFFF)
    · rfl
    · cases hb2 : decide (g1 40 >>> 1 < g1 5)
      · rfl
      · exfalso; exact hnoGrow ⟨of_decide_eq_true hb1, of_decide_eq_true hb2⟩
  obtain ⟨_, _, hev⟩ := step_ifElse_false_empty hf2 hev
  obtain ⟨_, _, hev⟩ := step_globalGet hev
  obtain ⟨_, _, hev⟩ := step_localSet hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  simp only [setAt, beq_iff_eq, show (0 : Nat) ≠ 2 by decide, ↓reduceIte] at hev; rw [hl0] at hev
  have henv222 : envM 213 = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_decl_addr } := by
    rw [h222]; rfl
  obtain ⟨_, _, _, _, _, _, _, _, _, hp222, _, hc222, ht222, hev⟩ :=
    step_call henv222 decode_chk_decl_addr hev
  simp only [popArgs] at hp222; cases hp222
  simp only [List.nil_append] at hc222
  obtain ⟨_, hs222, hg222, hm222⟩ := eval_chk_decl_addr_any hc222
  rw [hs222] at ht222; simp only [takeResults] at ht222; cases ht222
  rw [hg222, hm222] at hev; dsimp only at hev
  obtain ⟨_, _, hev⟩ := step_i32Const hev
  obtain ⟨_, _, hev⟩ := step_i32Add hev
  obtain ⟨_, eaN, _, heaN, hev⟩ := step_i32Load hev
  have heaNEq : eaN = declAddr did + 4 := by rw [effectiveAddr_zero] at heaN; exact Option.some.inj heaN.symm
  rw [heaNEq, hdName] at hev
  obtain ⟨_, _, hev⟩ := step_localSet hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  simp only [setAt, beq_self_eq_true, ↓reduceIte] at hev
  have henv223 : envM 214 = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_name_hash } := by
    rw [h223]; rfl
  obtain ⟨_, _, _, _, _, _, _, _, _, hp223, _, hc223, ht223, hev⟩ :=
    step_call henv223 decode_chk_name_hash hev
  simp only [popArgs] at hp223; cases hp223
  simp only [List.nil_append] at hc223
  obtain ⟨_, hs223, hg223, hm223⟩ := eval_chk_name_hash_any hc223
  rw [hs223] at ht223; simp only [takeResults] at ht223; cases ht223
  rw [hg223, hm223] at hev; dsimp only at hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  simp only [setAt, beq_iff_eq, show (2 : Nat) ≠ 1 by decide, beq_self_eq_true, ↓reduceIte] at hev
  obtain ⟨_, _, hev⟩ := step_i32And hev
  obtain ⟨_, _, hev⟩ := step_localSet hev
  obtain ⟨_, _, hev⟩ := step_i32Const hev
  obtain ⟨_, _, hev⟩ := step_localSet hev
  obtain ⟨_, _, cb, stB, _, _, hblk, hrestB⟩ := step_block hev
  obtain ⟨fl, _, cl, stL, _, _, hloop, hrestL⟩ := step_loop_head hblk
  have henv4 : envM 4 = some { numParams := 3, numResults := 0, rawBytes := rawBody_set_error } := by
    rw [h4]; rfl
  have hretL : cl = .ret ∧ takeResults 1 stL.stack = some [res] ∧ stL = st' := by
    rcases hrestL with ⟨rfl, hnil⟩ | ⟨hne, rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := step_nil hnil
      rcases hrestB with ⟨_, htail⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨h1, _⟩
      · exfalso
        obtain ⟨_, _, htail⟩ := step_i32Const htail
        obtain ⟨_, _, htail⟩ := step_localGet htail
        obtain ⟨_, _, htail⟩ := step_localGet htail
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, htail⟩ := step_call henv4 decode_set_error htail
        obtain ⟨_, _, htail⟩ := step_i32Const htail
        obtain ⟨rfl, rfl⟩ := step_nil htail
        have h0r : (0 : UInt32) = res := by simpa [takeResults] using hstk
        exact absurd h0r.symm hresNe0
      · cases h1
      · cases h1
      · cases h1
    · rcases hrestB with ⟨h1, _⟩ | ⟨rfl, htail⟩ | ⟨_, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact absurd h1 hne
      · exfalso
        obtain ⟨_, _, htail⟩ := step_i32Const htail
        obtain ⟨_, _, htail⟩ := step_localGet htail
        obtain ⟨_, _, htail⟩ := step_localGet htail
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, htail⟩ := step_call henv4 decode_set_error htail
        obtain ⟨_, _, htail⟩ := step_i32Const htail
        obtain ⟨rfl, rfl⟩ := step_nil htail
        have h0r : (0 : UInt32) = res := by simpa [takeResults] using hstk
        exact absurd h0r.symm hresNe0
      · cases hc <;> cases ‹_›
      · exact ⟨rfl, hstk, rfl⟩
  obtain ⟨hcl, hstkL, hstEq⟩ := hretL
  have hstartLe : (chkNameHash m1 dname &&& g1 40).toNat ≤ (g1 40).toNat := by
    rw [UInt32.toNat_and]; exact Nat.and_le_right
  obtain ⟨j, _, _, _, _, hstM2, _⟩ := eval_env_insert_loop h4 h222 hstartLe hmaskLe
    (did := did) (dname := dname) (mask := g1 40) (startSlot := chkNameHash m1 dname &&& g1 40) (k := 0)
    rfl rfl rfl rfl rfl (Nat.zero_le _) hloop ⟨hcl, hstkL, hresNe0⟩
  rw [hstEq] at hstM2
  exact ⟨probeSlot (chkNameHash m1 dname &&& g1 40) (g1 40) j,
    probeSlot_le _ _ hstartLe j, hstM2⟩


/-- Phase 1 of `$chk_add_decl`: header validation (Steps 1-5: `env_find`, `chk_is_closed`, `chk_lparams_unique`, `chk_expr_lparams_ok`). -/
theorem eval_chk_add_decl_header_f3
    {envM : ModuleEnv} (hext : ExtendsVerticalEnv envM)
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
        exact eval_chk_is_closed_ne0 A (hvVFn hk1) hclVNe0 hcClV htClV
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
  exact ⟨hfreshName, htypeClosed.1, hvalClosedFn, hlpsNodup.1, htypeLpOk, _, hev⟩


/-- Phase 3 of `$chk_add_decl`: `$chk_decl_alloc` + `$chk_decl_addr` + 7 declaration field stores (Steps 7-8). -/
theorem eval_chk_add_decl_alloc_store_f3
    {envM : ModuleEnv} (hext : ExtendsVerticalEnv envM) (halloc : DeclAllocContract envM)
    {f6 : Nat} {loc6 : Nat → UInt32} {m m6 : ByteMem} {g : Nat → UInt32} {env : VEnv}
    (A : ArenaValid m g env []) (A6 : ArenaValid m6 g env [])
    {kind name lpsOff lpsLen typeE valE hints reqProp : UInt32}
    {c : Control} {st' : ByteState}
    (hkind : kind = 1 ∨ kind = 2 ∨ (kind = 3 ∧ reqProp = 1))
    (hgInit : 1 < (g 5).toNat ∨ g 40 = 65535)
    (hloc6 : ∀ i < 8, loc6 i = initLocals [kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp] i)
    (hev : byteEvalInstrs envM f6 chkAddDeclAllocStoreInstrs
      { locals := loc6, globals := g, mem := m6, stack := [] } = .ok c st')
    (hstk : takeResults 1 st'.stack = some [1]) :
    let lps := readU32ListFrom m lpsOff 0 lpsLen.toNat
    let d := mkDeclOfKind kind name lps (A.denoteExpr typeE) (A.denoteExpr valE) hints
    ∃ (did : UInt32) (mS6 : ByteMem),
      did ≠ 0 ∧ did = g 5 ∧ did.toNat < declMaxEntries ∧
      ∃ (gA : Nat → UInt32), gA = setAt g 5 (did + 1) ∧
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
  have hl2 : initLocals [kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp] 2 = lpsOff := rfl
  have hl3 : initLocals [kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp] 3 = lpsLen := rfl
  have hl4 : initLocals [kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp] 4 = typeE := rfl
  have hl5 : initLocals [kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp] 5 = valE := rfl
  have hl6 : initLocals [kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp] 6 = hints := rfl
  have henv222 : envM 213 = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_decl_addr } := by
    rw [hext 213 (by decide) (by decide)]; rfl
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
    exact ⟨did, mS6, hdid0, hdidEq, hdidLt, resA.globals, hgA, hm1Size, hm1Agree,
      hdName, hdLpOff, hdLpLen, hdTy, hdLpsEq, hdTyEq, hdNameEq, _, hev⟩

end VerticalSoundnessF3
