import Proofs.VerticalMidSplit.Decode

namespace Proofs.VerticalMid

open Wasm Kernel Spec Generated.Vertical Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf

-- =============================================================================
-- 3. `$env_find` (func 224): Found-Decl Soundness & Zero-Return Freshness
-- =============================================================================

/-- Loop invariant for `$env_find` (func 224) proved by strong induction on `fuel`. -/
theorem eval_env_find_loop {m : ByteMem} {g : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx) (name : UInt32) :
    ∀ (fuel : Nat) (loc : Nat → UInt32) (c : Control) (st' : ByteState),
      loc 0 = name →
      loc 1 = g 40 →
      (loc 2).toNat ≤ (g 40).toNat →
      byteEvalInstr verticalEnv fuel (.loop .empty envFindLoopBody) ⟨loc, g, m, []⟩ = .ok c st' →
      st'.globals = g ∧ st'.mem = m ∧
      ((c = .ret ∧ ∃ did : UInt32, st'.stack = [did] ∧
          (did ≠ 0 →
            did.toNat < declMaxEntries ∧
            ∃ d : VDecl,
              VEnv.find? env name = some d ∧
              d.name = name ∧
              d.lparams.length = (m.read32 (declAddr did + 12)).toNat ∧
              (d.lparams.length = 0 ∨
                (0x2C ≤ (m.read32 (declAddr did + 8)).toNat ∧
                 (m.read32 (declAddr did + 8)).toNat + d.lparams.length * 4 ≤ 0x36000000 ∧
                 readU32ListFrom m (m.read32 (declAddr did + 8)) 0 d.lparams.length = d.lparams)) ∧
              A.exprValid (m.read32 (declAddr did + 16)) ∧
              A.denoteExpr (m.read32 (declAddr did + 16)) = d.type)) ∨
       (c = .br 0 ∧ st'.stack = [])) := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro loc c st' hl0 hl1 hl2 hloop
    obtain ⟨fb, cb, st1, hlt, hb, hcont⟩ := step_loop_instr hloop
    unfold envFindLoopBody at hb
    obtain ⟨fb, _, hb⟩ := step_localGet hb
    obtain ⟨fb, _, hb⟩ := step_localGet hb
    rw [hl1] at hb
    obtain ⟨fb, _, hb⟩ := step_i32GtU hb
    rcases step_brIf hb with ⟨_, rfl, rfl⟩ | ⟨_, fb, _, hb⟩
    · -- brIf 1 -> exits loop with .br 1 -> .br 0
      rcases hcont with ⟨h0, _, _⟩ | ⟨h0, _⟩ | ⟨d, hd, rfl, rfl⟩ | ⟨h0, _, _⟩
      · cases h0
      · cases h0
      · cases hd; exact ⟨rfl, rfl, Or.inr ⟨rfl, rfl⟩⟩
      · cases h0
    · obtain ⟨fb, _, hb⟩ := step_i32Const hb
      obtain ⟨fb, _, hb⟩ := step_localGet hb
      obtain ⟨fb, _, hb⟩ := step_i32Const hb
      obtain ⟨fb, _, hb⟩ := step_i32Shl hb
      obtain ⟨fb, _, hb⟩ := step_i32Add hb
      have h2 : (2 &&& 31 : UInt32) = 2 := rfl
      rw [h2] at hb
      obtain ⟨fb, _, hb⟩ := step_i32Load0 hb
      obtain ⟨fb, _, hb⟩ := step_localSet hb
      let did : UInt32 := m.read32 (envHtAddr (loc 2))
      let loc4 := setAt loc 4 did
      have hl4_4 : loc4 4 = did := rfl
      have hl4_0 : loc4 0 = name := by simp [loc4, setAt, hl0]
      have hl4_1 : loc4 1 = g 40 := by simp [loc4, setAt, hl1]
      have hl4_2 : loc4 2 = loc 2 := by simp [loc4, setAt]
      obtain ⟨fb, _, hb⟩ := step_localGet hb
      change byteEvalInstrs verticalEnv fb _ ⟨loc4, g, m, loc4 4 :: []⟩ = _ at hb
      rw [hl4_4] at hb
      obtain ⟨fb, _, hb⟩ := step_i32Eqz hb
      obtain ⟨fb1, fb, cb1, st2, _, _, hb1, hcont1⟩ := step_ifElse hb
      rw [boolToU32_ne_zero] at hb1
      by_cases hdid0 : (did == 0) = true
      · rw [hdid0] at hb1; simp only [↓reduceIte] at hb1
        obtain ⟨fb1, _, hb1⟩ := step_i32Const hb1
        obtain ⟨hcb1, rfl⟩ := step_ret hb1
        rcases hcont1 with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, rfl, rfl⟩
        · cases hcb1.symm.trans h0
        · cases hcb1.symm.trans h0
        · cases hcb1.symm.trans h0
        · rcases hcont with ⟨h0, _, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, rfl, rfl⟩
          · cases h0
          · cases h0
          · cases h0
          · exact ⟨rfl, rfl, Or.inl ⟨rfl, 0, rfl, fun h => absurd rfl h⟩⟩
      · simp only [Bool.not_eq_true] at hdid0
        rw [hdid0] at hb1; simp only [Bool.false_eq_true, ↓reduceIte] at hb1
        have hdidNe0 : did ≠ 0 := fun h => by rw [h] at hdid0; cases hdid0
        obtain ⟨hcb1, rfl⟩ := step_nil hb1
        rcases hcont1 with ⟨_, hb⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _⟩
        · obtain ⟨fb, _, hb⟩ := step_localGet hb; rw [hl4_4] at hb
          obtain ⟨_, fb, _, _, _, _, _, _, _, hpop, _, hev209, htake, hb⟩ :=
            step_call (show verticalEnv 213 = some _ from rfl) decode_chk_decl_addr hb
          simp only [popArgs] at hpop; cases hpop
          obtain ⟨_, hs209, hg209, hm209⟩ := eval_chk_decl_addr hev209
          rw [hs209] at htake; simp only [takeResults] at htake; cases htake
          rw [hg209, hm209] at hb; simp only [List.cons_append, List.nil_append] at hb
          obtain ⟨fb, _, hb⟩ := step_i32Const hb
          obtain ⟨fb, _, hb⟩ := step_i32Add hb
          obtain ⟨fb, _, hb⟩ := step_i32Load0 hb
          obtain ⟨fb, _, hb⟩ := step_localSet hb
          let dname := m.read32 (declAddr did + 4)
          let loc5 := setAt loc4 5 dname
          have hl5_5 : loc5 5 = dname := rfl
          have hl5_0 : loc5 0 = name := by simp [loc5, setAt, hl4_0]
          have hl5_1 : loc5 1 = g 40 := by simp [loc5, setAt, hl4_1]
          have hl5_2 : loc5 2 = loc 2 := by simp [loc5, setAt, hl4_2]
          have hl5_4 : loc5 4 = did := by simp [loc5, setAt, hl4_4]
          obtain ⟨fb, _, hb⟩ := step_localGet hb
          obtain ⟨fb, _, hb⟩ := step_localGet hb
          change byteEvalInstrs verticalEnv fb _ ⟨loc5, g, m, loc5 0 :: loc5 5 :: []⟩ = _ at hb
          rw [hl5_0, hl5_5] at hb
          obtain ⟨fb, _, hb⟩ := step_i32Eq hb
          obtain ⟨fb2, fb, cb2, st3, _, _, hb2, hcont2⟩ := step_ifElse hb
          rw [boolToU32_ne_zero] at hb2
          by_cases hnameEq : (dname == name) = true
          · rw [hnameEq] at hb2; simp only [↓reduceIte] at hb2
            have hdn : m.read32 (declAddr did + 4) = name := eq_of_beq hnameEq
            obtain ⟨fb2, _, hb2⟩ := step_localGet hb2; rw [hl5_4] at hb2
            obtain ⟨hcb2, rfl⟩ := step_ret hb2
            rcases hcont2 with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, rfl, rfl⟩
            · cases hcb2.symm.trans h0
            · cases hcb2.symm.trans h0
            · cases hcb2.symm.trans h0
            · rcases hcont with ⟨h0, _, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, rfl, rfl⟩
              · cases h0
              · cases h0
              · cases h0
              · refine ⟨rfl, rfl, Or.inl ⟨rfl, did, rfl, fun _ => ?_⟩⟩
                have hs := A.env_ht_sound (loc 2) hl2 hdidNe0
                dsimp only at hs
                change did.toNat < declMaxEntries ∧ _ at hs
                rw [hdn] at hs
                exact hs
          · simp only [Bool.not_eq_true] at hnameEq
            rw [hnameEq] at hb2; simp only [Bool.false_eq_true, ↓reduceIte] at hb2
            obtain ⟨hcb2, rfl⟩ := step_nil hb2
            rcases hcont2 with ⟨_, hb⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _⟩
            · obtain ⟨fb, _, hb⟩ := step_localGet hb; rw [hl5_2] at hb
              obtain ⟨fb, _, hb⟩ := step_i32Const hb
              obtain ⟨fb, _, hb⟩ := step_i32Add hb
              obtain ⟨fb, _, hb⟩ := step_localGet hb; rw [hl5_1] at hb
              obtain ⟨fb, _, hb⟩ := step_i32And hb
              obtain ⟨fb, _, hb⟩ := step_localSet hb
              obtain ⟨fb, _, hb⟩ := step_localGet hb
              obtain ⟨fb, _, hb⟩ := step_i32Const hb
              obtain ⟨fb, _, hb⟩ := step_i32Add hb
              obtain ⟨fb, _, hb⟩ := step_localSet hb
              obtain ⟨hcb, rfl⟩ := step_br hb
              rcases hcont with ⟨h0, _, _⟩ | ⟨_, hrec⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _⟩
              · cases hcb.symm.trans h0
              · have hnext2 : ((loc 2 + 1) &&& g 40).toNat ≤ (g 40).toNat := by
                  rw [UInt32.toNat_and]; exact Nat.and_le_right
                exact ih _ hlt _ c st'
                  (by simp [setAt, hl5_0])
                  (by simp [setAt, hl5_1])
                  (by simp [setAt]; exact hnext2)
                  hrec
              · cases hcb.symm.trans h0
              · cases hcb.symm.trans h0
            · cases hcb2.symm.trans h0
            · cases hcb2.symm.trans h0
            · cases hcb2.symm.trans h0
        · cases hcb1.symm.trans h0
        · cases hcb1.symm.trans h0
        · cases hcb1.symm.trans h0

/-- `$env_find` (func 224) found-decl soundness: if it returns `[did]` with `did ≠ 0`,
    then `did` encodes a declaration `d` with `VEnv.find? env name = some d`, zero writes! -/
theorem eval_env_find_found {fuel : Nat} {m : ByteMem} {g : Nat → UInt32}
    {env : VEnv} {lctx : VLctx} (A : ArenaValid m g env lctx)
    {name did : UInt32} {c : Control} {st' : ByteState}
    (h : byteEvalInstrs verticalEnv fuel envFindInstrs
          { locals := initLocals [name], globals := g, mem := m, stack := [] } = .ok c st')
    (hres : takeResults 1 st'.stack = some [did]) (hne : did ≠ 0) :
    st'.globals = g ∧ st'.mem = m ∧
    did.toNat < declMaxEntries ∧
    ∃ d : VDecl,
      VEnv.find? env name = some d ∧
      d.name = name ∧
      d.lparams.length = (m.read32 (declAddr did + 12)).toNat ∧
      (d.lparams.length = 0 ∨
        (0x2C ≤ (m.read32 (declAddr did + 8)).toNat ∧
         (m.read32 (declAddr did + 8)).toNat + d.lparams.length * 4 ≤ 0x36000000 ∧
         readU32ListFrom m (m.read32 (declAddr did + 8)) 0 d.lparams.length = d.lparams)) ∧
      A.exprValid (m.read32 (declAddr did + 16)) ∧
      A.denoteExpr (m.read32 (declAddr did + 16)) = d.type := by
  unfold envFindInstrs at h
  obtain ⟨fuel, _, h⟩ := step_globalGet h
  obtain ⟨fuel, _, h⟩ := step_i32Const h
  obtain ⟨fuel, _, h⟩ := step_i32LeU h
  obtain ⟨fb0, fuel, cb0, st0, _, _, hb0, hcont0⟩ := step_ifElse h
  rw [boolToU32_ne_zero] at hb0
  by_cases hle1 : decide (g 5 ≤ 1) = true
  · rw [hle1] at hb0; simp only [↓reduceIte] at hb0
    obtain ⟨fb0, _, hb0⟩ := step_i32Const hb0
    obtain ⟨fb0, _, hb0⟩ := step_globalSet hb0
    obtain ⟨fb0, _, hb0⟩ := step_i32Const hb0
    obtain ⟨hcb0, rfl⟩ := step_ret hb0
    rcases hcont0 with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, _, rfl⟩
    · cases hcb0.symm.trans h0
    · cases hcb0.symm.trans h0
    · cases hcb0.symm.trans h0
    · simp only [takeResults] at hres; cases hres; exact absurd rfl hne
  · simp only [Bool.not_eq_true] at hle1
    rw [hle1] at hb0; simp only [Bool.false_eq_true, ↓reduceIte] at hb0
    obtain ⟨hcb0, rfl⟩ := step_nil hb0
    rcases hcont0 with ⟨_, h⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _⟩
    · obtain ⟨fuel, _, h⟩ := step_globalGet h
      obtain ⟨fuel, _, h⟩ := step_localSet h
      obtain ⟨fuel, _, h⟩ := step_localGet h
      have hl0 : setAt (initLocals [name]) 1 (g 40) 0 = name := rfl
      rw [hl0] at h
      obtain ⟨_, fuel, _, _, _, _, _, _, _, hpop, _, hev210, htake, h⟩ :=
        step_call (show verticalEnv 214 = some _ from rfl) decode_chk_name_hash h
      simp only [popArgs] at hpop; cases hpop
      obtain ⟨_, hs210, hg210, hm210⟩ := eval_chk_name_hash hev210
      rw [hs210] at htake; simp only [takeResults] at htake; cases htake
      rw [hg210, hm210] at h; simp only [List.cons_append, List.nil_append] at h
      obtain ⟨fuel, _, h⟩ := step_localGet h
      have hl1 : setAt (initLocals [name]) 1 (g 40) 1 = g 40 := rfl
      rw [hl1] at h
      obtain ⟨fuel, _, h⟩ := step_i32And h
      obtain ⟨fuel, _, h⟩ := step_localSet h
      obtain ⟨fuel, _, h⟩ := step_i32Const h
      obtain ⟨fuel, _, h⟩ := step_localSet h
      obtain ⟨fbb, fuel, cbb, stb, _, _, hbb, hcontb⟩ := step_block h
      obtain ⟨fl, _, cl, stl, _, _, hlp, hcontl⟩ := step_loop_head hbb
      have hstartLe : (chkNameHash m name &&& g 40).toNat ≤ (g 40).toNat := by
        rw [UInt32.toNat_and]; exact Nat.and_le_right
      obtain ⟨hgl, hml, ⟨rfl, did', hstl, hfound⟩ | ⟨rfl, _⟩⟩ :=
        eval_env_find_loop A name fl _ cl stl (by rfl) (by rfl) (by simpa [setAt] using hstartLe) hlp
      · rcases hcontl with ⟨h0, _⟩ | ⟨_, rfl, rfl⟩
        · cases h0
        · rcases hcontb with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, _, rfl⟩
          · cases h0
          · cases h0
          · cases h0
          · rw [hstl] at hres; simp only [takeResults] at hres; cases hres
            exact ⟨hgl, hml, hfound hne⟩
      · rcases hcontl with ⟨h0, _⟩ | ⟨_, rfl, rfl⟩
        · cases h0
        · rcases hcontb with ⟨h0, _⟩ | ⟨_, hrest⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _⟩
          · cases h0
          · obtain ⟨fuel, _, hrest⟩ := step_i32Const hrest
            obtain ⟨_, rfl⟩ := step_nil hrest
            simp only [takeResults] at hres; cases hres; exact absurd rfl hne
          · cases h0
          · cases h0
    · cases hcb0.symm.trans h0
    · cases hcb0.symm.trans h0
    · cases hcb0.symm.trans h0

/-- Loop freshness invariant for `$env_find` (func 224): if linear probing from
    `probeSlot startSlot (g 40) p` returns `0` (via `.ret` with `[0]` or `.br 0`
    exhausting all slots), then any probe offset `k ≥ p` where `name` occurs must
    have an empty slot at some earlier offset `j` with `p ≤ j < k`. -/
theorem eval_env_find_loop_fresh {m : ByteMem} {g : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx) (name startSlot : UInt32) :
    ∀ (fuel : Nat) (p : Nat) (loc : Nat → UInt32) (c : Control) (st' : ByteState),
      loc 0 = name →
      loc 1 = g 40 →
      loc 2 = probeSlot startSlot (g 40) p →
      loc 3 = UInt32.ofNat p →
      p ≤ (g 40).toNat + 1 →
      byteEvalInstr verticalEnv fuel (.loop .empty envFindLoopBody) ⟨loc, g, m, []⟩ = .ok c st' →
      ((c = .ret ∧ st'.stack = [0]) ∨ c = .br 0) →
      ∀ k : Nat, p ≤ k → k ≤ (g 40).toNat →
        m.read32 (envHtAddr (probeSlot startSlot (g 40) k)) ≠ 0 →
        m.read32 (declAddr (m.read32 (envHtAddr (probeSlot startSlot (g 40) k))) + 4) = name →
        ∃ j : Nat, p ≤ j ∧ j < k ∧ m.read32 (envHtAddr (probeSlot startSlot (g 40) j)) = 0 := by
  intro fuel
  refine Nat.strongRecOn fuel ?_
  intro fuel ih p loc c st' hl0 hl1 hl2 hl3 hpLe hloop hzero k hpk hkLe hdidK hnameK
  obtain ⟨fb, cb, st1, hlt, hb, hcont⟩ := step_loop_instr hloop
  unfold envFindLoopBody at hb
  obtain ⟨fb, _, hb⟩ := step_localGet hb
  obtain ⟨fb, _, hb⟩ := step_localGet hb
  rw [hl1, hl3] at hb
  obtain ⟨fb, _, hb⟩ := step_i32GtU hb
  have hmask := A.env_mask_bound
  have hpNat : (UInt32.ofNat p).toNat = p := by
    rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have hgtF : decide (g 40 < UInt32.ofNat p) = false := by
    rw [decide_eq_false_iff_not]; show ¬((g 40).toNat < (UInt32.ofNat p).toNat); omega
  rw [hgtF] at hb
  rcases step_brIf hb with ⟨habs, _, _⟩ | ⟨_, fb, _, hb⟩
  · simp [boolToU32] at habs
  · obtain ⟨fb, _, hb⟩ := step_i32Const hb
    obtain ⟨fb, _, hb⟩ := step_localGet hb
    obtain ⟨fb, _, hb⟩ := step_i32Const hb
    obtain ⟨fb, _, hb⟩ := step_i32Shl hb
    obtain ⟨fb, _, hb⟩ := step_i32Add hb
    have h2 : (2 &&& 31 : UInt32) = 2 := rfl
    rw [h2, hl2] at hb
    obtain ⟨fb, _, hb⟩ := step_i32Load0 hb
    obtain ⟨fb, _, hb⟩ := step_localSet hb
    let curSlot := probeSlot startSlot (g 40) p
    let did : UInt32 := m.read32 (envHtAddr curSlot)
    let loc4 := setAt loc 4 did
    have hl4_4 : loc4 4 = did := rfl
    have hl4_0 : loc4 0 = name := by simp [loc4, setAt, hl0]
    have hl4_1 : loc4 1 = g 40 := by simp [loc4, setAt, hl1]
    have hl4_2 : loc4 2 = curSlot := hl2
    have hl4_3 : loc4 3 = UInt32.ofNat p := by simp [loc4, setAt, hl3]
    obtain ⟨fb, _, hb⟩ := step_localGet hb
    change byteEvalInstrs verticalEnv fb _ ⟨loc4, g, m, loc4 4 :: []⟩ = _ at hb
    rw [hl4_4] at hb
    obtain ⟨fb, _, hb⟩ := step_i32Eqz hb
    obtain ⟨fb1, fb, cb1, st2, _, _, hb1, hcont1⟩ := step_ifElse hb
    rw [boolToU32_ne_zero] at hb1
    by_cases hdid0 : (did == 0) = true
    · have hd0 : m.read32 (envHtAddr curSlot) = 0 := eq_of_beq hdid0
      by_cases hkeq : k = p
      · subst hkeq; exact absurd hd0 hdidK
      · exact ⟨p, Nat.le_refl _, by omega, hd0⟩
    · simp only [Bool.not_eq_true] at hdid0
      rw [hdid0] at hb1; simp only [Bool.false_eq_true, ↓reduceIte] at hb1
      have hdidNe0 : did ≠ 0 := fun h => by rw [h] at hdid0; cases hdid0
      obtain ⟨hcb1, rfl⟩ := step_nil hb1
      rcases hcont1 with ⟨_, hb⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _⟩
      · obtain ⟨fb, _, hb⟩ := step_localGet hb; rw [hl4_4] at hb
        obtain ⟨_, fb, _, _, _, _, _, _, _, hpop, _, hev209, htake, hb⟩ :=
          step_call (show verticalEnv 213 = some _ from rfl) decode_chk_decl_addr hb
        simp only [popArgs] at hpop; cases hpop
        obtain ⟨_, hs209, hg209, hm209⟩ := eval_chk_decl_addr hev209
        rw [hs209] at htake; simp only [takeResults] at htake; cases htake
        rw [hg209, hm209] at hb; simp only [List.cons_append, List.nil_append] at hb
        obtain ⟨fb, _, hb⟩ := step_i32Const hb
        obtain ⟨fb, _, hb⟩ := step_i32Add hb
        obtain ⟨fb, _, hb⟩ := step_i32Load0 hb
        obtain ⟨fb, _, hb⟩ := step_localSet hb
        let dname := m.read32 (declAddr did + 4)
        let loc5 := setAt loc4 5 dname
        have hl5_5 : loc5 5 = dname := rfl
        have hl5_0 : loc5 0 = name := by simp [loc5, setAt, hl4_0]
        have hl5_1 : loc5 1 = g 40 := by simp [loc5, setAt, hl4_1]
        have hl5_2 : loc5 2 = curSlot := by simp [loc5, setAt, hl4_2]
        have hl5_3 : loc5 3 = UInt32.ofNat p := by simp [loc5, setAt, hl4_3]
        have hl5_4 : loc5 4 = did := by simp [loc5, setAt, hl4_4]
        obtain ⟨fb, _, hb⟩ := step_localGet hb
        obtain ⟨fb, _, hb⟩ := step_localGet hb
        change byteEvalInstrs verticalEnv fb _ ⟨loc5, g, m, loc5 0 :: loc5 5 :: []⟩ = _ at hb
        rw [hl5_0, hl5_5] at hb
        obtain ⟨fb, _, hb⟩ := step_i32Eq hb
        obtain ⟨fb2, fb, cb2, st3, _, _, hb2, hcont2⟩ := step_ifElse hb
        rw [boolToU32_ne_zero] at hb2
        by_cases hnameEq : (dname == name) = true
        · rw [hnameEq] at hb2; simp only [↓reduceIte] at hb2
          obtain ⟨fb2, _, hb2⟩ := step_localGet hb2; rw [hl5_4] at hb2
          obtain ⟨hcb2, rfl⟩ := step_ret hb2
          rcases hcont2 with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, rfl, rfl⟩
          · cases hcb2.symm.trans h0
          · cases hcb2.symm.trans h0
          · cases hcb2.symm.trans h0
          · rcases hcont with ⟨h0, _, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, rfl, rfl⟩
            · cases h0
            · cases h0
            · cases h0
            · rcases hzero with ⟨_, hst0⟩ | hbr
              · exact absurd (List.cons.inj hst0).1 hdidNe0
              · cases hbr
        · simp only [Bool.not_eq_true] at hnameEq
          rw [hnameEq] at hb2; simp only [Bool.false_eq_true, ↓reduceIte] at hb2
          have hneName : dname ≠ name := fun h => by rw [h, beq_self_eq_true] at hnameEq; cases hnameEq
          by_cases hkeq : k = p
          · subst hkeq; exact absurd hnameK hneName
          · obtain ⟨hcb2, rfl⟩ := step_nil hb2
            rcases hcont2 with ⟨_, hb⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _⟩
            · obtain ⟨fb, _, hb⟩ := step_localGet hb; rw [hl5_2] at hb
              obtain ⟨fb, _, hb⟩ := step_i32Const hb
              obtain ⟨fb, _, hb⟩ := step_i32Add hb
              obtain ⟨fb, _, hb⟩ := step_localGet hb; rw [hl5_1] at hb
              obtain ⟨fb, _, hb⟩ := step_i32And hb
              obtain ⟨fb, _, hb⟩ := step_localSet hb
              obtain ⟨fb, _, hb⟩ := step_localGet hb
              have hloc3' : setAt loc5 2 ((curSlot + 1) &&& g 40) 3 = UInt32.ofNat p := by
                simp [setAt, hl5_3]
              rw [hloc3'] at hb
              obtain ⟨fb, _, hb⟩ := step_i32Const hb
              obtain ⟨fb, _, hb⟩ := step_i32Add hb
              obtain ⟨fb, _, hb⟩ := step_localSet hb
              obtain ⟨hcb, rfl⟩ := step_br hb
              rcases hcont with ⟨h0, _, _⟩ | ⟨_, hrec⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _⟩
              · cases hcb.symm.trans h0
              · have hp1 : UInt32.ofNat p + 1 = UInt32.ofNat (p + 1) := by
                  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
                  change (UInt32.ofNat p + 1).toNat = (UInt32.ofNat (p + 1)).toNat
                  rw [UInt32.toNat_add, hpNat, UInt32.toNat_ofNat']
                  have h1 : (1 : UInt32).toNat = 1 := rfl
                  rw [h1, Nat.mod_eq_of_lt (by omega)]
                obtain ⟨j, hjge, hjlt, hj0⟩ :=
                  ih _ hlt (p + 1) _ c st'
                    (by simp only [setAt, hl5_0]; rfl)
                    (by simp only [setAt, hl5_1]; rfl)
                    (by show ((curSlot + 1) &&& g 40) = probeSlot startSlot (g 40) (p + 1); rfl)
                    (by show UInt32.ofNat p + 1 = UInt32.ofNat (p + 1); exact hp1)
                    (by omega) hrec hzero k (by omega) hkLe hdidK hnameK
                exact ⟨j, by omega, hjlt, hj0⟩
              · cases hcb.symm.trans h0
              · cases hcb.symm.trans h0
            · cases hcb2.symm.trans h0
            · cases hcb2.symm.trans h0
            · cases hcb2.symm.trans h0
      · cases hcb1.symm.trans h0
      · cases hcb1.symm.trans h0
      · cases hcb1.symm.trans h0

/-- `$env_find` (func 224) zero-return freshness: if `byteExecRaw` on `$env_find`
    returns `[0]`, then `VEnv.find? env name = none` (the name is genuinely fresh!). -/
theorem env_find_zero_fresh {fuel : Nat} {m : ByteMem} {g : Nat → UInt32}
    {env : VEnv} {lctx : VLctx} (A : ArenaValid m g env lctx)
    {name : VName} (hname : name.toNat < 2097151)
    {g' : Nat → UInt32} {m' : ByteMem}
    (h : byteExecRaw verticalEnv fuel rawBody_env_find [name] g m = some ([0], g', m')) :
    VEnv.find? env name = none := by
  obtain ⟨c, st', _, hev, hstk, _, _⟩ := byteExecRaw_inv decode_env_find h
  unfold envFindInstrs at hev
  obtain ⟨fuel, _, hev⟩ := step_globalGet hev
  obtain ⟨fuel, _, hev⟩ := step_i32Const hev
  obtain ⟨fuel, _, hev⟩ := step_i32LeU hev
  obtain ⟨fb0, fuel, cb0, st0, _, _, hb0, hcont0⟩ := step_ifElse hev
  rw [boolToU32_ne_zero] at hb0
  by_cases hle1 : decide (g 5 ≤ 1) = true
  · exact (A.env_ht_complete name hname).1 (of_decide_eq_true hle1)
  · simp only [Bool.not_eq_true] at hle1
    rw [hle1] at hb0; simp only [Bool.false_eq_true, ↓reduceIte] at hb0
    obtain ⟨hcb0, rfl⟩ := step_nil hb0
    rcases hcont0 with ⟨_, hev⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _⟩
    · obtain ⟨fuel, _, hev⟩ := step_globalGet hev
      obtain ⟨fuel, _, hev⟩ := step_localSet hev
      obtain ⟨fuel, _, hev⟩ := step_localGet hev
      have hl0 : setAt (initLocals [name]) 1 (g 40) 0 = name := rfl
      rw [hl0] at hev
      obtain ⟨_, fuel, _, _, _, _, _, _, _, hpop, _, hev210, htake210, hev⟩ :=
        step_call (show verticalEnv 214 = some _ from rfl) decode_chk_name_hash hev
      simp only [popArgs] at hpop; cases hpop
      obtain ⟨_, hs210, hg210, hm210⟩ := eval_chk_name_hash hev210
      rw [hs210] at htake210; simp only [takeResults] at htake210; cases htake210
      rw [hg210, hm210] at hev; simp only [List.cons_append, List.nil_append] at hev
      obtain ⟨fuel, _, hev⟩ := step_localGet hev
      have hl1 : setAt (initLocals [name]) 1 (g 40) 1 = g 40 := rfl
      rw [hl1] at hev
      obtain ⟨fuel, _, hev⟩ := step_i32And hev
      obtain ⟨fuel, _, hev⟩ := step_localSet hev
      obtain ⟨fuel, _, hev⟩ := step_i32Const hev
      obtain ⟨fuel, _, hev⟩ := step_localSet hev
      obtain ⟨fbb, fuel, cbb, stb, _, _, hbb, hcontb⟩ := step_block hev
      obtain ⟨fl, _, cl, stl, _, _, hlp, hcontl⟩ := step_loop_head hbb
      have hstartLe : (chkNameHash m name &&& g 40).toNat ≤ (g 40).toNat := by
        rw [UInt32.toNat_and]; exact Nat.and_le_right
      have hzero : (cl = .ret ∧ stl.stack = [0]) ∨ cl = .br 0 := by
        obtain ⟨_, _, ⟨rfl, did', hstl, _⟩ | ⟨rfl, _⟩⟩ :=
          eval_env_find_loop A name fl _ cl stl (by rfl) (by rfl) (by simpa [setAt] using hstartLe) hlp
        · rcases hcontl with ⟨h0, _⟩ | ⟨_, rfl, rfl⟩
          · cases h0
          · rcases hcontb with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, _, rfl⟩
            · cases h0
            · cases h0
            · cases h0
            · rw [hstl] at hstk; cases hstk
              exact Or.inl ⟨rfl, hstl⟩
        · exact Or.inr rfl
      cases hf : VEnv.find? env name with
      | none => rfl
      | some d =>
        obtain ⟨k, hkLe, hdidK, hnameK, hnoZero⟩ := (A.env_ht_complete name hname).2 d hf
        obtain ⟨j, _, hjlt, hj0⟩ :=
          eval_env_find_loop_fresh A name (chkNameHash m name &&& g 40) fl 0 _ cl stl
            (by rfl) (by rfl) (by rfl) (by rfl) (Nat.zero_le _) hlp hzero
            k (Nat.zero_le _) hkLe hdidK hnameK
        exact absurd hj0 (hnoZero j hjlt)
    · cases hcb0.symm.trans h0
    · cases hcb0.symm.trans h0
    · cases hcb0.symm.trans h0


end Proofs.VerticalMid
