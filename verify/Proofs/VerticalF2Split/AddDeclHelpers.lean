import Proofs.VerticalF2Split.Env
import Proofs.VerticalF2Split.CoreSubst
import Proofs.VerticalF2Split.EntryHelpers
import Proofs.VerticalMidSplit.EnvFind
import Proofs.VerticalLeafSplit.Closed

namespace VerticalSoundnessF2

open Wasm Kernel Spec Generated.Vertical Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf Proofs.VerticalMid Proofs.VerticalF2 Proofs.VerticalF2Entry

theorem store32_decl_field_facts {m m' : ByteMem} {did off v : UInt32}
    (hdidLt : did.toNat < declMaxEntries) (hoff : off.toNat ≤ 24)
    (hs : m.store32 (declAddr did + off) v = some m') :
    m'.sizeBytes = m.sizeBytes ∧
    (∀ a : UInt32, a.toNat < (declAddr did).toNat ∨ (declAddr did).toNat + 64 ≤ a.toNat →
      m'.read8 a = m.read8 a) ∧
    m'.read32 (declAddr did + off) = v ∧
    (∀ off' : UInt32, off'.toNat ≤ 24 → (off'.toNat + 4 ≤ off.toNat ∨ off.toNat + 4 ≤ off'.toNat) →
      m'.read32 (declAddr did + off') = m.read32 (declAddr did + off')) := by
  have hda := declAddr_toNat did hdidLt
  have hnoWrap : (declAddr did + off).toNat + 4 ≤ 2 ^ 32 := by
    rw [UInt32.toNat_add, hda]; unfold declMaxEntries at hdidLt; omega
  have hsum : (declAddr did + off).toNat = (declAddr did).toNat + off.toNat := by
    rw [UInt32.toNat_add, hda]; unfold declMaxEntries at hdidLt
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨by unfold ByteMem.store32 at hs; split at hs <;> cases hs; rfl, ?_, ByteMem.read32_store32_same hs hnoWrap, ?_⟩
  · intro a ha
    exact ByteMem.read8_store32_disjoint hs hnoWrap (by omega)
  · intro off' hoff' hdisj
    have hsum' : (declAddr did + off').toNat = (declAddr did).toNat + off'.toNat := by
      rw [UInt32.toNat_add, hda]; unfold declMaxEntries at hdidLt
      exact Nat.mod_eq_of_lt (by omega)
    have hnoWrap' : (declAddr did + off').toNat + 4 ≤ 2 ^ 32 := by omega
    exact ByteMem.read32_store32_disjoint hs hnoWrap hnoWrap' (by omega)

/-- Helper: `$env_find` (232) starting from empty stack always leaves a 1-element stack `[v]`. -/
theorem eval_env_find_stack_singleton {f : Nat} {m : ByteMem} {g : Nat → UInt32}
    {env : VEnv} {lctx : VLctx} (A : ArenaValid m g env lctx)
    {name : UInt32} {c : Control} {st' : ByteState}
    (h : byteEvalInstrs verticalEnv f envFindInstrs
          { locals := initLocals [name], globals := g, mem := m, stack := [] } = .ok c st') :
    ∃ v : UInt32, st'.stack = [v] := by
  unfold envFindInstrs at h
  obtain ⟨_, _, h⟩ := step_globalGet h
  obtain ⟨_, _, h⟩ := step_i32Const h
  obtain ⟨_, _, h⟩ := step_i32LeU h
  by_cases hle : g 5 ≤ 1
  · have ht : (boolToU32 (decide (g 5 ≤ 1)) != 0) = true := by simp [hle, boolToU32]
    obtain ⟨_, _, _, _, _, _, hth, hrest⟩ := step_ifElse_true ht h
    obtain ⟨_, _, hth⟩ := step_i32Const hth
    obtain ⟨_, _, hth⟩ := step_globalSet hth
    obtain ⟨_, _, hth⟩ := step_i32Const hth
    obtain ⟨rfl, rfl⟩ := step_ret hth
    rcases hrest with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
    · cases h1
    · cases h1
    · cases h1
    · exact ⟨0, rfl⟩
  · have hf : (boolToU32 (decide (g 5 ≤ 1)) != 0) = false := by simp [hle, boolToU32]
    obtain ⟨_, _, h⟩ := step_ifElse_false_empty hf h
    obtain ⟨_, _, h⟩ := step_globalGet h
    obtain ⟨_, _, h⟩ := step_localSet h
    obtain ⟨_, _, h⟩ := step_localGet h
    have hl0 : setAt (initLocals [name]) 1 (g 40) 0 = name := rfl
    rw [hl0] at h
    obtain ⟨_, _, _, _, _, _, _, _, _, hp, _, hcH, htH, h⟩ :=
      step_call (by rfl : verticalEnv 214 = some _) decode_chk_name_hash h
    simp only [popArgs] at hp; cases hp
    simp only [List.nil_append] at hcH
    obtain ⟨_, hsH, hgH, hmH⟩ := eval_chk_name_hash_any hcH
    rw [hsH] at htH; simp only [takeResults] at htH; cases htH
    rw [hgH, hmH] at h; dsimp only at h
    obtain ⟨_, _, h⟩ := step_localGet h
    have hl1 : setAt (initLocals [name]) 1 (g 40) 1 = g 40 := rfl
    rw [hl1] at h
    obtain ⟨_, _, h⟩ := step_i32And h
    obtain ⟨_, _, h⟩ := step_localSet h
    obtain ⟨_, _, h⟩ := step_i32Const h
    obtain ⟨_, _, h⟩ := step_localSet h
    obtain ⟨_, _, cb, stB, _, _, hblk, hrestB⟩ := step_block h
    obtain ⟨_, _, cl, stL, _, _, hloop, hrestL⟩ := step_loop_head hblk
    have hloc2Le : (chkNameHash m name &&& g 40).toNat ≤ (g 40).toNat := by
      rw [UInt32.toNat_and]; exact Nat.and_le_right
    obtain ⟨_, _, hresL⟩ := eval_env_find_loop A name _ _ cl stL rfl rfl hloc2Le hloop
    rcases hresL with ⟨rfl, did, hstkL, _⟩ | ⟨rfl, hstkL⟩
    · rcases hrestL with ⟨h1, _⟩ | ⟨_, rfl, rfl⟩
      · cases h1
      · rcases hrestB with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
        · cases h1
        · cases h1
        · cases h1
        · exact ⟨did, hstkL⟩
    · rcases hrestL with ⟨h1, _⟩ | ⟨_, rfl, rfl⟩
      · cases h1
      · rcases hrestB with ⟨h1, _⟩ | ⟨_, htail⟩ | ⟨_, h1, _⟩ | ⟨h1, _⟩
        · cases h1
        · obtain ⟨_, _, htail⟩ := step_i32Const htail
          obtain ⟨_, rfl⟩ := step_nil htail
          exact ⟨0, by simp [hstkL]⟩
        · cases h1
        · cases h1

theorem eval_chk_is_closed_ne0 {f : Nat} {m : ByteMem} {g : Nat → UInt32}
    {env : VEnv} {lctx : VLctx} (A : ArenaValid m g env lctx)
    {e cl : UInt32} {c : Control} {st' : ByteState}
    (he : A.exprValid e) (hne0 : cl ≠ 0)
    (h : byteEvalInstrs verticalEnv f chkIsClosedInstrs
          { locals := initLocals [e], globals := g, mem := m, stack := [] } = .ok c st')
    (htake : takeResults 1 st'.stack = some [cl]) :
    (A.denoteExpr e).isClosed ∧ st'.globals = g ∧ st'.mem = m := by
  have hstk1 : st'.stack = [1] := by
    unfold chkIsClosedInstrs at h
    have hl0 : initLocals [e] 0 = e := rfl
    obtain ⟨_, _, h⟩ := step_localGet h; rw [hl0] at h
    obtain ⟨_, _, h⟩ := step_i32Eqz h
    have heF : (boolToU32 (e == 0) != 0) = false := by rw [beq_false_of_ne (A.expr_valid_ne0 e he)]; decide
    obtain ⟨_, _, h⟩ := step_ifElse_false_empty heF h
    obtain ⟨_, _, h⟩ := step_localGet h; rw [hl0] at h
    obtain ⟨_, _, _, _, _, _, _, _, _, hp1, _, hc1, ht1, h⟩ :=
      step_call (by rfl : verticalEnv 211 = some _) decode_chk_expr_loose_bvar h
    simp only [popArgs] at hp1; cases hp1; simp only [List.nil_append] at hc1
    obtain ⟨_, hs1, hg1, hm1⟩ := eval_r2_expr_field (off := 24) rfl hc1
    rw [hs1, hl0] at ht1; simp only [takeResults] at ht1; cases ht1
    rw [hg1, hm1] at h; simp only [List.cons_append, List.nil_append] at h
    by_cases h1 : (m.read32 (exprAddr e + 24) != 0) = true
    · obtain ⟨_, _, _, _, _, _, hth, hrest⟩ := step_ifElse_true h1 h
      obtain ⟨_, _, hth⟩ := step_i32Const hth
      obtain ⟨_, _, hth⟩ := step_localGet hth
      obtain ⟨_, _, hth⟩ := step_localGet hth
      obtain ⟨_, _, _, _, _, _, _, _, _, hpL, _, hcL, htL, hth⟩ :=
        step_call (by rfl : verticalEnv 211 = some _) decode_chk_expr_loose_bvar hth
      obtain ⟨_, _, _, _, _, _, _, _, _, hpE, _, hcE, htE, hth⟩ :=
        step_call (by rfl : verticalEnv 4 = some _) decode_set_error hth
      obtain ⟨_, _, hth⟩ := step_i32Const hth
      obtain ⟨rfl, rfl⟩ := step_ret hth
      rcases hrest with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _⟩ | ⟨_, rfl, rfl⟩
      · cases h0
      · cases h0
      · cases h0
      · have h0c : (0 : UInt32) = cl := by simpa [takeResults] using htake
        exact absurd h0c.symm hne0
    · have h1F : (m.read32 (exprAddr e + 24) != 0) = false := by
        cases hb : (m.read32 (exprAddr e + 24) != 0) with
        | false => rfl
        | true => exact absurd hb h1
      obtain ⟨_, _, h⟩ := step_ifElse_false_empty h1F h
      obtain ⟨_, _, h⟩ := step_localGet h; rw [hl0] at h
      obtain ⟨_, _, _, _, _, _, _, _, _, hp2, _, hc2, ht2, h⟩ :=
        step_call (by rfl : verticalEnv 212 = some _) decode_chk_expr_flags h
      simp only [popArgs] at hp2; cases hp2; simp only [List.nil_append] at hc2
      obtain ⟨_, hs2, hg2, hm2⟩ := eval_r2_expr_field (off := 28) rfl hc2
      rw [hs2, hl0] at ht2; simp only [takeResults] at ht2; cases ht2
      rw [hg2, hm2] at h; simp only [List.cons_append, List.nil_append] at h
      obtain ⟨_, _, h⟩ := step_i32Const h
      obtain ⟨_, _, h⟩ := step_i32And h
      by_cases h2 : ((m.read32 (exprAddr e + 28) &&& 1) != 0) = true
      · obtain ⟨_, _, _, _, _, _, hth, hrest⟩ := step_ifElse_true h2 h
        obtain ⟨_, _, hth⟩ := step_i32Const hth
        obtain ⟨_, _, hth⟩ := step_localGet hth
        obtain ⟨_, _, hth⟩ := step_i32Const hth
        obtain ⟨_, _, _, _, _, _, _, _, _, hpE, _, hcE, htE, hth⟩ :=
          step_call (by rfl : verticalEnv 4 = some _) decode_set_error hth
        obtain ⟨_, _, hth⟩ := step_i32Const hth
        obtain ⟨rfl, rfl⟩ := step_ret hth
        rcases hrest with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _⟩ | ⟨_, rfl, rfl⟩
        · cases h0
        · cases h0
        · cases h0
        · have h0c : (0 : UInt32) = cl := by simpa [takeResults] using htake
          exact absurd h0c.symm hne0
      · have h2F : ((m.read32 (exprAddr e + 28) &&& 1) != 0) = false := by
          cases hb : ((m.read32 (exprAddr e + 28) &&& 1) != 0) with
          | false => rfl
          | true => exact absurd hb h2
        obtain ⟨_, _, h⟩ := step_ifElse_false_empty h2F h
        obtain ⟨_, _, h⟩ := step_i32Const h
        obtain ⟨_, rfl⟩ := step_nil h
        rfl
  exact eval_chk_is_closed_sound A he h hstk1


end VerticalSoundnessF2
