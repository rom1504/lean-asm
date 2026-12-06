import Proofs.VerticalLeaf

/-!
  `Proofs.VerticalMid` — Arbitrary-Fuel `ByteMem` Soundness Proofs for Mid-Level
  Kernel Functions in Fragment F1 (ZERO unproven callee hypotheses):

  - `$hash_mix` (20)
  - `$env_find` (224): both found-decl soundness and zero-return freshness
  - `$chk_lparams_unique` (219): nested-loop `Nodup` soundness
  - `$chk_expr_lparams_ok` (221): level-param validity soundness
  - `$r2_subst_levels` (141) → `$expr_subst_levels` (85): level-substitution soundness
  - `$level_mk_succ` (30) → `$level_intern` (29): successor universe soundness
  - `$level_mk_imax` (35): impredicative-max universe soundness
  - `$expr_mk_sort` (63): `Sort` constructor soundness
-/

namespace Proofs.VerticalMid

open Wasm Kernel Spec Generated.Vertical Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf

-- =============================================================================
-- 1. Exact Decoded ASTs (Proved by `rfl`!)
-- =============================================================================

def hashMixInstrs : List Instr :=
  [.localGet 0, .localGet 1, .i32Const 0x9E3779B1, .i32Mul, .i32Xor, .localSet 2,
   .localGet 2, .localGet 2, .i32Const 16, .i32ShrU, .i32Xor, .i32Const 0x85EBCA6B, .i32Mul, .localSet 2,
   .localGet 2, .localGet 2, .i32Const 13, .i32ShrU, .i32Xor]

theorem decode_hash_mix : Decode.decodeBody rawBody_hash_mix = some ⟨1, hashMixInstrs⟩ := rfl

def envFindLoopBody : List Instr :=
  [.localGet 3, .localGet 1, .i32GtU, .brIf 1,
   .i32Const 0x34800000, .localGet 2, .i32Const 2, .i32Shl, .i32Add, .i32Load 2 0, .localSet 4,
   .localGet 4, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
   .localGet 4, .call 222, .i32Const 4, .i32Add, .i32Load 2 0, .localSet 5,
   .localGet 5, .localGet 0, .i32Eq, .ifElse .empty [.localGet 4, .ret] [],
   .localGet 2, .i32Const 1, .i32Add, .localGet 1, .i32And, .localSet 2,
   .localGet 3, .i32Const 1, .i32Add, .localSet 3,
   .br 0]

def envFindInstrs : List Instr :=
  [.globalGet 5, .i32Const 1, .i32LeU,
   .ifElse .empty [.i32Const 0xFFFF, .globalSet 40, .i32Const 0, .ret] [],
   .globalGet 40, .localSet 1,
   .localGet 0, .call 223, .localGet 1, .i32And, .localSet 2,
   .i32Const 0, .localSet 3,
   .block .empty [.loop .empty envFindLoopBody],
   .i32Const 0]

theorem decode_env_find : Decode.decodeBody rawBody_env_find = some ⟨5, envFindInstrs⟩ := rfl

def lparamsInnerBody : List Instr :=
  [.localGet 3, .localGet 1, .i32GeU, .brIf 1,
   .localGet 4, .localGet 0, .localGet 3, .i32Const 2, .i32Shl, .i32Add, .i32Load 2 0, .i32Eq,
   .ifElse .empty [.i32Const 6, .localGet 4, .localGet 3, .call 4, .i32Const 0, .ret] [],
   .localGet 3, .i32Const 1, .i32Add, .localSet 3,
   .br 0]

def lparamsOuterBody : List Instr :=
  [.localGet 2, .localGet 1, .i32GeU, .brIf 1,
   .localGet 0, .localGet 2, .i32Const 2, .i32Shl, .i32Add, .i32Load 2 0, .localSet 4,
   .localGet 2, .i32Const 1, .i32Add, .localSet 3,
   .block .empty [.loop .empty lparamsInnerBody],
   .localGet 2, .i32Const 1, .i32Add, .localSet 2,
   .br 0]

def chkLparamsUniqueInstrs : List Instr :=
  [.i32Const 0, .localSet 2,
   .block .empty [.loop .empty lparamsOuterBody],
   .i32Const 1]

theorem decode_chk_lparams_unique :
    Decode.decodeBody rawBody_chk_lparams_unique = some ⟨3, chkLparamsUniqueInstrs⟩ := rfl

set_option maxRecDepth 8192 in
theorem decode_chk_expr_lparams_ok_prefix :
    ∃ rest, Decode.decodeBody rawBody_chk_expr_lparams_ok = some ⟨8,
      [.localGet 0, .i32Eqz, .ifElse .empty [.i32Const 1, .ret] [],
       .localGet 0, .call 49, .i32Eqz, .ifElse .empty [.i32Const 1, .ret] []] ++ rest⟩ :=
  ⟨_, rfl⟩

def r2SubstLevelsInstrs : List Instr :=
  [.globalGet 3, .localSet 4,
   .globalGet 4, .localSet 5,
   .localGet 0, .localGet 1, .localGet 2, .localGet 3, .call 90, .localSet 6,
   .globalGet 3, .localGet 4, .i32Eq,
   .ifElse .empty [.localGet 5, .globalSet 4] [],
   .localGet 6]

theorem decode_r2_subst_levels :
    Decode.decodeBody rawBody_r2_subst_levels = some ⟨3, r2SubstLevelsInstrs⟩ := rfl

set_option maxRecDepth 8192 in
theorem decode_expr_subst_levels_prefix :
    ∃ rest, Decode.decodeBody rawBody_expr_subst_levels = some ⟨16,
      [.localGet 3, .i32Eqz, .ifElse .empty [.localGet 0, .ret] [],
       .i32Const 0x06800000, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .localSet 4,
       .localGet 0, .call 49, .i32Eqz, .ifElse .empty [.localGet 0, .ret] []] ++ rest⟩ :=
  ⟨_, rfl⟩

theorem decode_level_mk_succ :
    Decode.decodeBody rawBody_level_mk_succ = some ⟨0, [.i32Const 1, .localGet 0, .i32Const 0, .call 29]⟩ := rfl

set_option maxRecDepth 8192 in
theorem decode_level_intern_struct :
    ∃ allocBranch, Decode.decodeBody rawBody_level_intern = some ⟨7,
      [.localGet 0, .localGet 1, .call 20, .localSet 3,
       .localGet 3, .localGet 2, .call 20, .localSet 3,
       .globalGet 18, .localSet 4,
       .localGet 3, .localGet 4, .i32And, .localSet 5,
       .localGet 5, .i32Const 0x1FFFFF, .i32Eq,
       .ifElse .empty [.i32Const 0, .localSet 5] [],
       .loop .empty
         [.i32Const 0x06000000, .localGet 5, .i32Const 2, .i32Shl, .i32Add, .localSet 6,
          .localGet 6, .i32Load 2 0, .localSet 7,
          .localGet 7, .i32Eqz, .ifElse .empty allocBranch [],
          .i32Const 0x05000000, .localGet 7, .i32Const 4, .i32Shl, .i32Add, .localSet 8,
          .localGet 8, .i32Load 2 0, .localGet 0, .i32Eq,
          .localGet 8, .i32Const 4, .i32Add, .i32Load 2 0, .localGet 1, .i32Eq,
          .localGet 8, .i32Const 8, .i32Add, .i32Load 2 0, .localGet 2, .i32Eq,
          .i32And, .i32And,
          .ifElse .empty [.localGet 7, .ret] [],
          .localGet 5, .i32Const 1, .i32Add, .localGet 4, .i32And, .localSet 5,
          .localGet 5, .i32Const 0x1FFFFF, .i32Eq,
          .ifElse .empty [.i32Const 0, .localSet 5] [],
          .br 0],
       .i32Const 0]⟩ :=
  ⟨_, rfl⟩

def exprMkSortInstrs : List Instr :=
  [.i32Const 2, .localGet 0, .i32Const 0,
   .localGet 0, .i32Load8U 0 0x37400000, .i32Const 1, .i32Shl,
   .i32Const 0x35201800, .i32Const 256, .call 63]

theorem decode_expr_mk_sort :
    Decode.decodeBody rawBody_expr_mk_sort = some ⟨0, exprMkSortInstrs⟩ := rfl

set_option maxRecDepth 8192 in
theorem decode_expr_mk_unary_cached_l1_struct :
    ∃ missBranch tail, Decode.decodeBody rawBody_expr_mk_unary_cached = some ⟨5,
      [.localGet 1, .localGet 5, .i32LtU,
       .ifElse .empty
         ([.localGet 4, .localGet 1, .i32Const 3, .i32Shl, .i32Add, .localSet 7,
           .globalGet 14, .i32Const 1, .i32Shl, .localSet 8,
           .localGet 7, .i32Load 2 0, .localSet 9,
           .localGet 9, .i32Const 1, .i32Eq,
           .localGet 9, .localGet 8, .i32Eq, .i32Or,
           .ifElse .empty [.localGet 7, .i32Load 2 4, .ret] []] ++ missBranch)
         []] ++ tail⟩ :=
  ⟨_, _, rfl⟩

def levelIsNonzeroInstrs : List Instr :=
  [.i32Const 0x05000000, .localGet 0, .i32Const 4, .i32Shl, .i32Add, .localSet 1,
   .localGet 1, .i32Load 2 0, .localSet 2,
   .localGet 2, .i32Const 1, .i32Eq, .ifElse .empty [.i32Const 1, .ret] [],
   .localGet 2, .i32Const 2, .i32Eq,
   .ifElse .empty
     [.localGet 1, .i32Const 4, .i32Add, .i32Load 2 0, .call 33,
      .ifElse .empty [.i32Const 1, .ret] [],
      .localGet 1, .i32Const 8, .i32Add, .i32Load 2 0, .call 33, .ret] [],
   .localGet 2, .i32Const 3, .i32Eq,
   .ifElse .empty [.localGet 1, .i32Const 8, .i32Add, .i32Load 2 0, .call 33, .ret] [],
   .i32Const 0]

theorem decode_level_is_nonzero :
    Decode.decodeBody rawBody_level_is_nonzero = some ⟨2, levelIsNonzeroInstrs⟩ := rfl

def levelMkImaxInstrs : List Instr :=
  [.localGet 1, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
   .localGet 1, .call 33,
   .ifElse .empty [.localGet 0, .localGet 1, .call 34, .ret] [],
   .localGet 0, .i32Eqz, .ifElse .empty [.localGet 1, .ret] [],
   .i32Const 0x05000000, .localGet 0, .i32Const 4, .i32Shl, .i32Add, .localSet 2,
   .localGet 2, .i32Load 2 0, .i32Const 1, .i32Eq,
   .localGet 2, .i32Const 4, .i32Add, .i32Load 2 0, .i32Eqz, .i32And,
   .ifElse .empty [.localGet 1, .ret] [],
   .localGet 0, .localGet 1, .i32Eq, .ifElse .empty [.localGet 0, .ret] [],
   .i32Const 3, .localGet 0, .localGet 1, .call 29]

theorem decode_level_mk_imax :
    Decode.decodeBody rawBody_level_mk_imax = some ⟨1, levelMkImaxInstrs⟩ := rfl

-- =============================================================================
-- 2. `$hash_mix` (func 20): Pure Arithmetic
-- =============================================================================

theorem eval_hash_mix_pure {fuel : Nat} {a b : UInt32} {g : Nat → UInt32} {m : ByteMem}
    {c : Control} {st' : ByteState}
    (h : byteEvalInstrs verticalEnv fuel hashMixInstrs
          { locals := initLocals [a, b], globals := g, mem := m, stack := [] } = .ok c st') :
    c = .normal ∧ st'.globals = g ∧ st'.mem = m ∧ ∃ r : UInt32, st'.stack = [r] := by
  unfold hashMixInstrs at h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  obtain ⟨fuel, _, h⟩ := step_i32Const h
  obtain ⟨fuel, _, h⟩ := step_i32Mul h
  obtain ⟨fuel, _, h⟩ := step_i32Xor h
  obtain ⟨fuel, _, h⟩ := step_localSet h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  obtain ⟨fuel, _, h⟩ := step_i32Const h
  obtain ⟨fuel, _, h⟩ := step_i32ShrU h
  obtain ⟨fuel, _, h⟩ := step_i32Xor h
  obtain ⟨fuel, _, h⟩ := step_i32Const h
  obtain ⟨fuel, _, h⟩ := step_i32Mul h
  obtain ⟨fuel, _, h⟩ := step_localSet h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  obtain ⟨fuel, _, h⟩ := step_i32Const h
  obtain ⟨fuel, _, h⟩ := step_i32ShrU h
  obtain ⟨fuel, _, h⟩ := step_i32Xor h
  obtain ⟨hc, rfl⟩ := step_nil h
  exact ⟨hc, rfl, rfl, _, rfl⟩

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
            step_call (show verticalEnv 222 = some _ from rfl) decode_chk_decl_addr hb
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
        step_call (show verticalEnv 223 = some _ from rfl) decode_chk_name_hash h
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
          step_call (show verticalEnv 222 = some _ from rfl) decode_chk_decl_addr hb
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
        step_call (show verticalEnv 223 = some _ from rfl) decode_chk_name_hash hev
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

-- =============================================================================
-- 4. `$chk_lparams_unique` (func 219): Nested-Loop `Nodup` Soundness
-- =============================================================================

/-- Inner loop of `$chk_lparams_unique`: either returns `[0]` on a duplicate, or
    exits with `c = .br 0` and `x ∉ readU32ListFrom m off j n.toNat`. -/
theorem eval_chk_lparams_unique_inner {m : ByteMem} {g : Nat → UInt32} (off n x : UInt32) :
    ∀ (fuel : Nat) (j : Nat) (loc : Nat → UInt32) (c : Control) (st' : ByteState),
      loc 0 = off →
      loc 1 = n →
      loc 3 = UInt32.ofNat j →
      loc 4 = x →
      j ≤ n.toNat →
      byteEvalInstr verticalEnv fuel (.loop .empty lparamsInnerBody) ⟨loc, g, m, []⟩ = .ok c st' →
      (c = .ret ∧ st'.stack = [0]) ∨
      (c = .br 0 ∧ st'.globals = g ∧ st'.mem = m ∧ st'.stack = [] ∧
       st'.locals 0 = off ∧ st'.locals 1 = n ∧ st'.locals 2 = loc 2 ∧
       x ∉ readU32ListFrom m off j n.toNat) := by
  intro fuel
  refine Nat.strongRecOn fuel ?_
  intro fuel ih j loc c st' hl0 hl1 hl3 hl4 hjLe hloop
  obtain ⟨fb, cb, st1, hlt, hb, hcont⟩ := step_loop_instr hloop
  unfold lparamsInnerBody at hb
  obtain ⟨fb, _, hb⟩ := step_localGet hb
  obtain ⟨fb, _, hb⟩ := step_localGet hb
  rw [hl1, hl3] at hb
  obtain ⟨fb, _, hb⟩ := step_i32GeU hb
  have hnLt : n.toNat < 2 ^ 32 := n.toBitVec.isLt
  have hjNat : (UInt32.ofNat j).toNat = j := by
    rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  by_cases hjEq : j = n.toNat
  · subst hjEq
    have hge : decide (n ≤ UInt32.ofNat n.toNat) = true := by
      rw [decide_eq_true_iff]; show n.toNat ≤ (UInt32.ofNat n.toNat).toNat; omega
    rw [hge] at hb
    rcases step_brIf hb with ⟨_, rfl, rfl⟩ | ⟨habs, _, _, _⟩
    · rcases hcont with ⟨h0, _, _⟩ | ⟨h0, _⟩ | ⟨d, hd, rfl, rfl⟩ | ⟨h0, _, _⟩
      · cases h0
      · cases h0
      · cases hd
        right; refine ⟨rfl, rfl, rfl, rfl, hl0, hl1, rfl, ?_⟩
        unfold readU32ListFrom; simp
      · cases h0
    · simp [boolToU32] at habs
  · have hgeF : decide (n ≤ UInt32.ofNat j) = false := by
      rw [decide_eq_false_iff_not]; show ¬(n.toNat ≤ (UInt32.ofNat j).toNat); omega
    rw [hgeF] at hb
    rcases step_brIf hb with ⟨habs, _, _⟩ | ⟨_, fb, _, hb⟩
    · simp [boolToU32] at habs
    · obtain ⟨fb, _, hb⟩ := step_localGet hb; rw [hl4] at hb
      obtain ⟨fb, _, hb⟩ := step_localGet hb; rw [hl0] at hb
      obtain ⟨fb, _, hb⟩ := step_localGet hb; rw [hl3] at hb
      obtain ⟨fb, _, hb⟩ := step_i32Const hb
      obtain ⟨fb, _, hb⟩ := step_i32Shl hb
      obtain ⟨fb, _, hb⟩ := step_i32Add hb
      have h2 : (2 &&& 31 : UInt32) = 2 := rfl
      rw [h2] at hb
      obtain ⟨fb, _, hb⟩ := step_i32Load0 hb
      obtain ⟨fb, _, hb⟩ := step_i32Eq hb
      obtain ⟨fb1, fb, cb1, st2, _, _, hb1, hcont1⟩ := step_ifElse hb
      rw [boolToU32_ne_zero] at hb1
      let y := m.read32 (off + (UInt32.ofNat j <<< 2))
      by_cases hxy : (x == y) = true
      · rw [hxy] at hb1; simp only [↓reduceIte] at hb1
        obtain ⟨fb1, _, hb1⟩ := step_i32Const hb1
        obtain ⟨fb1, _, hb1⟩ := step_localGet hb1
        obtain ⟨fb1, _, hb1⟩ := step_localGet hb1
        -- `.call 4` (`$set_error`, 3 params -> 0 results) followed by `.i32Const 0, .ret`
        rcases fb1 with _ | _ | fb1'
        · simp [byteEvalInstrs] at hb1
        · simp [byteEvalInstrs, byteEvalInstr] at hb1
        · simp only [byteEvalInstrs, byteEvalInstr] at hb1
          have h4spec : verticalEnv (4 : Nat) =
              some { numParams := 3, numResults := 0, rawBytes := rawBody_set_error } := rfl
          rw [h4spec] at hb1; dsimp only at hb1
          simp only [popArgs] at hb1
          cases hdec4 : Decode.decodeBody rawBody_set_error with
          | none => rw [hdec4] at hb1; simp at hb1
          | some body4 =>
            rw [hdec4] at hb1; dsimp only at hb1
            cases hev4 : byteEvalInstrs verticalEnv fb1' body4.instrs _ with
            | trap msg => rw [hev4] at hb1; simp at hb1
            | ok c4 st4 =>
              rw [hev4] at hb1
              cases c4 with
              | br d => simp at hb1
              | normal =>
                simp only [takeResults, List.nil_append] at hb1
                change byteEvalInstrs verticalEnv (fb1' + 1) [.i32Const 0, .ret] _ = _ at hb1
                obtain ⟨fb1', _, hb1⟩ := step_i32Const hb1
                obtain ⟨hcb1, rfl⟩ := step_ret hb1
                rcases hcont1 with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, rfl, rfl⟩
                · cases hcb1.symm.trans h0
                · cases hcb1.symm.trans h0
                · cases hcb1.symm.trans h0
                · rcases hcont with ⟨h0, _, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, rfl, rfl⟩
                  · cases h0
                  · cases h0
                  · cases h0
                  · exact Or.inl ⟨rfl, rfl⟩
              | ret =>
                simp only [takeResults, List.nil_append] at hb1
                change byteEvalInstrs verticalEnv (fb1' + 1) [.i32Const 0, .ret] _ = _ at hb1
                obtain ⟨fb1', _, hb1⟩ := step_i32Const hb1
                obtain ⟨hcb1, rfl⟩ := step_ret hb1
                rcases hcont1 with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, rfl, rfl⟩
                · cases hcb1.symm.trans h0
                · cases hcb1.symm.trans h0
                · cases hcb1.symm.trans h0
                · rcases hcont with ⟨h0, _, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, rfl, rfl⟩
                  · cases h0
                  · cases h0
                  · cases h0
                  · exact Or.inl ⟨rfl, rfl⟩
      · simp only [Bool.not_eq_true] at hxy
        rw [hxy] at hb1; simp only [Bool.false_eq_true, ↓reduceIte] at hb1
        have hneXY : x ≠ y := fun h => by rw [h, beq_self_eq_true] at hxy; cases hxy
        obtain ⟨hcb1, rfl⟩ := step_nil hb1
        rcases hcont1 with ⟨_, hb⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _⟩
        · obtain ⟨fb, _, hb⟩ := step_localGet hb; rw [hl3] at hb
          obtain ⟨fb, _, hb⟩ := step_i32Const hb
          obtain ⟨fb, _, hb⟩ := step_i32Add hb
          obtain ⟨fb, _, hb⟩ := step_localSet hb
          obtain ⟨hcb, rfl⟩ := step_br hb
          rcases hcont with ⟨h0, _, _⟩ | ⟨_, hrec⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _⟩
          · cases hcb.symm.trans h0
          · have hj1 : UInt32.ofNat j + 1 = UInt32.ofNat (j + 1) := by
              apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
              change (UInt32.ofNat j + 1).toNat = (UInt32.ofNat (j + 1)).toNat
              rw [UInt32.toNat_add, hjNat, UInt32.toNat_ofNat']
              have h1 : (1 : UInt32).toNat = 1 := rfl
              rw [h1, Nat.mod_eq_of_lt (by omega)]
            rcases ih _ hlt (j + 1) _ c st'
                (by simp only [setAt, hl0]; rfl)
                (by simp only [setAt, hl1]; rfl)
                (by show UInt32.ofNat j + 1 = UInt32.ofNat (j + 1); exact hj1)
                (by simp only [setAt, hl4]; rfl)
                (by omega) hrec with hret0 | ⟨hc', hg', hm', hstk', hl0', hl1', hl2', hnotmem⟩
            · exact Or.inl hret0
            · right; refine ⟨hc', hg', hm', hstk', hl0', hl1', hl2', ?_⟩
              unfold readU32ListFrom
              rw [dif_pos (by omega : j < n.toNat)]
              simp only [List.mem_cons, not_or]
              exact ⟨hneXY, hnotmem⟩
          · cases hcb.symm.trans h0
          · cases hcb.symm.trans h0
        · cases hcb1.symm.trans h0
        · cases hcb1.symm.trans h0
        · cases hcb1.symm.trans h0

/-- Outer loop of `$chk_lparams_unique`: either returns `[0]` on a duplicate, or
    exits with `c = .br 0` and `(readU32ListFrom m off i n.toNat).Nodup`! -/
theorem eval_chk_lparams_unique_outer {m : ByteMem} {g : Nat → UInt32} (off n : UInt32) :
    ∀ (fuel : Nat) (i : Nat) (loc : Nat → UInt32) (c : Control) (st' : ByteState),
      loc 0 = off →
      loc 1 = n →
      loc 2 = UInt32.ofNat i →
      i ≤ n.toNat →
      byteEvalInstr verticalEnv fuel (.loop .empty lparamsOuterBody) ⟨loc, g, m, []⟩ = .ok c st' →
      (c = .ret ∧ st'.stack = [0]) ∨
      (c = .br 0 ∧ st'.globals = g ∧ st'.mem = m ∧ st'.stack = [] ∧
       (readU32ListFrom m off i n.toNat).Nodup) := by
  intro fuel
  refine Nat.strongRecOn fuel ?_
  intro fuel ih i loc c st' hl0 hl1 hl2 hiLe hloop
  obtain ⟨fb, cb, st1, hlt, hb, hcont⟩ := step_loop_instr hloop
  unfold lparamsOuterBody at hb
  obtain ⟨fb, _, hb⟩ := step_localGet hb
  obtain ⟨fb, _, hb⟩ := step_localGet hb
  rw [hl1, hl2] at hb
  obtain ⟨fb, _, hb⟩ := step_i32GeU hb
  have hnLt : n.toNat < 2 ^ 32 := n.toBitVec.isLt
  have hiNat : (UInt32.ofNat i).toNat = i := by
    rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  by_cases hiEq : i = n.toNat
  · subst hiEq
    have hge : decide (n ≤ UInt32.ofNat n.toNat) = true := by
      rw [decide_eq_true_iff]; show n.toNat ≤ (UInt32.ofNat n.toNat).toNat; omega
    rw [hge] at hb
    rcases step_brIf hb with ⟨_, rfl, rfl⟩ | ⟨habs, _, _, _⟩
    · rcases hcont with ⟨h0, _, _⟩ | ⟨h0, _⟩ | ⟨d, hd, rfl, rfl⟩ | ⟨h0, _, _⟩
      · cases h0
      · cases h0
      · cases hd
        right; refine ⟨rfl, rfl, rfl, rfl, ?_⟩
        unfold readU32ListFrom; simp
      · cases h0
    · simp [boolToU32] at habs
  · have hgeF : decide (n ≤ UInt32.ofNat i) = false := by
      rw [decide_eq_false_iff_not]; show ¬(n.toNat ≤ (UInt32.ofNat i).toNat); omega
    rw [hgeF] at hb
    rcases step_brIf hb with ⟨habs, _, _⟩ | ⟨_, fb, _, hb⟩
    · simp [boolToU32] at habs
    · obtain ⟨fb, _, hb⟩ := step_localGet hb; rw [hl0] at hb
      obtain ⟨fb, _, hb⟩ := step_localGet hb; rw [hl2] at hb
      obtain ⟨fb, _, hb⟩ := step_i32Const hb
      obtain ⟨fb, _, hb⟩ := step_i32Shl hb
      obtain ⟨fb, _, hb⟩ := step_i32Add hb
      have h2 : (2 &&& 31 : UInt32) = 2 := rfl
      rw [h2] at hb
      obtain ⟨fb, _, hb⟩ := step_i32Load0 hb
      obtain ⟨fb, _, hb⟩ := step_localSet hb
      let x := m.read32 (off + (UInt32.ofNat i <<< 2))
      let loc4 := setAt loc 4 x
      obtain ⟨fb, _, hb⟩ := step_localGet hb
      have hl4_2 : setAt loc 4 x 2 = UInt32.ofNat i := hl2
      rw [hl4_2] at hb
      obtain ⟨fb, _, hb⟩ := step_i32Const hb
      obtain ⟨fb, _, hb⟩ := step_i32Add hb
      obtain ⟨fb, _, hb⟩ := step_localSet hb
      have hi1 : UInt32.ofNat i + 1 = UInt32.ofNat (i + 1) := by
        apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        change (UInt32.ofNat i + 1).toNat = (UInt32.ofNat (i + 1)).toNat
        rw [UInt32.toNat_add, hiNat, UInt32.toNat_ofNat']
        have h1 : (1 : UInt32).toNat = 1 := rfl
        rw [h1, Nat.mod_eq_of_lt (by omega)]
      obtain ⟨fbb, fb, cbb, stb, _, _, hbb, hcontb⟩ := step_block hb
      obtain ⟨fl, _, cl, stl, _, _, hlp, hcontl⟩ := step_loop_head hbb
      rcases eval_chk_lparams_unique_inner off n x fl (i + 1) _ cl stl
          (by simp only [setAt, loc4, hl0]; rfl)
          (by simp only [setAt, loc4, hl1]; rfl)
          (by show UInt32.ofNat i + 1 = UInt32.ofNat (i + 1); exact hi1)
          (by simp only [setAt, loc4]; rfl)
          (by omega) hlp with ⟨rfl, hst0⟩ | ⟨hcl, hgl, hml, hstkl, hl0', hl1', hl2', hnotmem⟩
      · rcases hcontl with ⟨h0, _⟩ | ⟨_, rfl, rfl⟩
        · cases h0
        · rcases hcontb with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, rfl, rfl⟩
          · cases h0
          · cases h0
          · cases h0
          · rcases hcont with ⟨h0, _, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, rfl, rfl⟩
            · cases h0
            · cases h0
            · cases h0
            · exact Or.inl ⟨rfl, hst0⟩
      · subst hcl
        rcases hcontl with ⟨h0, _⟩ | ⟨_, rfl, rfl⟩
        · cases h0
        · rcases hcontb with ⟨h0, _⟩ | ⟨_, hb⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _⟩
          · cases h0
          · rcases stb with ⟨locl, gl, ml, stkl⟩
            simp only at hgl hml hstkl hl0' hl1' hl2'
            subst hgl; subst hml; subst hstkl
            obtain ⟨fb, _, hb⟩ := step_localGet hb; rw [hl2'] at hb
            obtain ⟨fb, _, hb⟩ := step_i32Const hb
            obtain ⟨fb, _, hb⟩ := step_i32Add hb
            obtain ⟨fb, _, hb⟩ := step_localSet hb
            obtain ⟨hcb, rfl⟩ := step_br hb
            rcases hcont with ⟨h0, _, _⟩ | ⟨_, hrec⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _⟩
            · cases hcb.symm.trans h0
            · rcases ih _ hlt (i + 1) _ c st'
                  (by simp only [setAt, hl0']; rfl)
                  (by simp only [setAt, hl1']; rfl)
                  (by simp only [setAt, hl2]; exact hi1)
                  (by omega) hrec with hret0 | ⟨hc', hg', hm', hstk', hnodup⟩
              · exact Or.inl hret0
              · right; refine ⟨hc', hg', hm', hstk', ?_⟩
                unfold readU32ListFrom
                rw [dif_pos (by omega : i < n.toNat)]
                exact List.nodup_cons.mpr ⟨hnotmem, hnodup⟩
            · cases hcb.symm.trans h0
            · cases hcb.symm.trans h0
          · cases h0
          · cases h0

/-- Top-level `byteExecRaw` soundness for `$chk_lparams_unique` (func 219):
    if it returns `[1]`, then `(readU32ListFrom m off 0 n.toNat).Nodup` holds! -/
theorem chk_lparams_unique_sound {fuel : Nat} {m m' : ByteMem} {g g' : Nat → UInt32}
    {off n : UInt32}
    (h : byteExecRaw verticalEnv fuel rawBody_chk_lparams_unique [off, n] g m = some ([1], g', m')) :
    (readU32ListFrom m off 0 n.toNat).Nodup ∧ g' = g ∧ m' = m := by
  obtain ⟨c, st', _, hev, hstk, rfl, rfl⟩ := byteExecRaw_inv decode_chk_lparams_unique h
  unfold chkLparamsUniqueInstrs at hev
  obtain ⟨fuel, _, hev⟩ := step_i32Const hev
  obtain ⟨fuel, _, hev⟩ := step_localSet hev
  obtain ⟨fbb, fuel, cbb, stb, _, _, hbb, hcontb⟩ := step_block hev
  obtain ⟨fl, _, cl, stl, _, _, hlp, hcontl⟩ := step_loop_head hbb
  rcases eval_chk_lparams_unique_outer off n fl 0 _ cl stl
      (by rfl) (by rfl) (by rfl) (Nat.zero_le _) hlp with ⟨rfl, hst0⟩ | ⟨hcl, hgl, hml, hstkl, hnodup⟩
  · rcases hcontl with ⟨h0, _⟩ | ⟨_, rfl, rfl⟩
    · cases h0
    · rcases hcontb with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, rfl, rfl⟩
      · cases h0
      · cases h0
      · cases h0
      · rw [hst0] at hstk; cases hstk
  · subst hcl
    rcases hcontl with ⟨h0, _⟩ | ⟨_, rfl, rfl⟩
    · cases h0
    · rcases hcontb with ⟨h0, _⟩ | ⟨_, hev⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _⟩
      · cases h0
      · rcases stb with ⟨locl, gl, ml, stkl⟩
        simp only at hgl hml hstkl
        subst hgl; subst hml; subst hstkl
        obtain ⟨fuel, _, hev⟩ := step_i32Const hev
        obtain ⟨_, rfl⟩ := step_nil hev
        exact ⟨hnodup, rfl, rfl⟩
      · cases h0
      · cases h0

-- =============================================================================
-- 5. `$chk_expr_lparams_ok` (func 221): Non-Level-Param Fast Path
-- =============================================================================

/-- `$chk_expr_lparams_ok` (func 221): when `exprHasLpBit m e = false` (no level params),
    if `byteExecRaw` returns `[1]`, then `VExpr.lparamsOk lps (A.denoteExpr e)`
    for ANY `lps : List VName` and state is unchanged! -/
theorem chk_expr_lparams_ok_no_lp {fuel : Nat} {m m' : ByteMem} {g g' : Nat → UInt32}
    {env : VEnv} {lctx : VLctx} (A : ArenaValid m g env lctx)
    {e lpsOff lpsCnt : UInt32} (hv : A.exprValid e) (hnoLp : exprHasLpBit m e = false)
    (lps : List VName)
    (h : byteExecRaw verticalEnv fuel rawBody_chk_expr_lparams_ok [e, lpsOff, lpsCnt] g m =
          some ([1], g', m')) :
    VExpr.lparamsOk lps (A.denoteExpr e) ∧ g' = g ∧ m' = m := by
  obtain ⟨rest, hdec⟩ := decode_chk_expr_lparams_ok_prefix
  obtain ⟨c, st', _, hev, hstk, rfl, rfl⟩ := byteExecRaw_inv hdec h
  have hhasLpF : (A.denoteExpr e).hasLevelParam = false := by
    rw [← A.expr_lp_sound e hv]; exact hnoLp
  have hok : VExpr.lparamsOk lps (A.denoteExpr e) :=
    VExpr.lparamsOk_of_no_lp lps (A.denoteExpr e) hhasLpF
  simp only [List.cons_append, List.nil_append] at hev
  obtain ⟨fuel, _, hev⟩ := step_localGet hev
  have hl0 : initLocals [e, lpsOff, lpsCnt] 0 = e := rfl
  rw [hl0] at hev
  obtain ⟨fuel, _, hev⟩ := step_i32Eqz hev
  obtain ⟨fb0, fuel, cb0, st0, _, _, hb0, hcont0⟩ := step_ifElse hev
  rw [boolToU32_ne_zero] at hb0
  by_cases he0 : (e == 0) = true
  · rw [he0] at hb0; simp only [↓reduceIte] at hb0
    obtain ⟨fb0, _, hb0⟩ := step_i32Const hb0
    obtain ⟨hcb0, rfl⟩ := step_ret hb0
    rcases hcont0 with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, _, rfl⟩
    · cases hcb0.symm.trans h0
    · cases hcb0.symm.trans h0
    · cases hcb0.symm.trans h0
    · exact ⟨hok, rfl, rfl⟩
  · simp only [Bool.not_eq_true] at he0
    rw [he0] at hb0; simp only [Bool.false_eq_true, ↓reduceIte] at hb0
    obtain ⟨hcb0, rfl⟩ := step_nil hb0
    rcases hcont0 with ⟨_, hev⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _⟩
    · obtain ⟨fuel, _, hev⟩ := step_localGet hev
      rw [hl0] at hev
      obtain ⟨_, fuel, _, _, _, _, _, _, _, hpop, _, hev47, htake47, hev⟩ :=
        step_call (show verticalEnv 49 = some _ from rfl) decode_expr_get_has_lp hev
      simp only [popArgs] at hpop; cases hpop
      obtain ⟨_, hs47, hg47, hm47⟩ := eval_expr_get_has_lp hev47
      rw [hs47] at htake47; simp only [takeResults] at htake47; cases htake47
      rw [hg47, hm47] at hev; simp only [List.cons_append, List.nil_append] at hev
      obtain ⟨fuel, _, hev⟩ := step_i32Eqz hev
      obtain ⟨fb1, fuel, cb1, st1, _, _, hb1, hcont1⟩ := step_ifElse hev
      rw [boolToU32_ne_zero] at hb1
      have hbit0 : ((((m.read8 ((0x62000000 : UInt32) + (e >>> 3))).toUInt32 >>> (e &&& 7)) &&& 1) == 0) = true := by
        unfold exprHasLpBit at hnoLp
        cases hb : (((m.read8 ((0x62000000 : UInt32) + (e >>> 3))).toUInt32 >>> (e &&& 7)) &&& 1 == 0)
        · have hne : (((m.read8 ((0x62000000 : UInt32) + (e >>> 3))).toUInt32 >>> (e &&& 7)) &&& 1 != 0) = true := by
            simp [bne, hb]
          rw [hne] at hnoLp; cases hnoLp
        · rfl
      rw [hbit0] at hb1; simp only [↓reduceIte] at hb1
      obtain ⟨fb1, _, hb1⟩ := step_i32Const hb1
      obtain ⟨hcb1, rfl⟩ := step_ret hb1
      rcases hcont1 with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, _, rfl⟩
      · cases hcb1.symm.trans h0
      · cases hcb1.symm.trans h0
      · cases hcb1.symm.trans h0
      · exact ⟨hok, rfl, rfl⟩
    · cases hcb0.symm.trans h0
    · cases hcb0.symm.trans h0
    · cases hcb0.symm.trans h0

-- =============================================================================
-- 6. `$r2_subst_levels` (func 141) → `$expr_subst_levels` (func 85)
-- =============================================================================

/-- `$expr_subst_levels` (func 85) fast path: when `n = 0` or `exprHasLpBit m e = false`,
    returns `[e]` with unchanged globals & memory! -/
theorem eval_expr_subst_levels_no_lp {fuel : Nat} {m : ByteMem} {g : Nat → UInt32}
    {e paramsOff lvlsOff n : UInt32}
    (hfast : n = 0 ∨ exprHasLpBit m e = false)
    {c : Control} {st' : ByteState} {rest : List Instr}
    (h : byteEvalInstrs verticalEnv fuel
          ([.localGet 3, .i32Eqz, .ifElse .empty [.localGet 0, .ret] [],
            .i32Const 0x06800000, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .localSet 4,
            .localGet 0, .call 49, .i32Eqz, .ifElse .empty [.localGet 0, .ret] []] ++ rest)
          { locals := initLocals [e, paramsOff, lvlsOff, n], globals := g, mem := m, stack := [] } =
          .ok c st') :
    c = .ret ∧ st'.stack = [e] ∧ st'.globals = g ∧ st'.mem = m := by
  simp only [List.cons_append, List.nil_append] at h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  have hl3 : initLocals [e, paramsOff, lvlsOff, n] 3 = n := rfl
  rw [hl3] at h
  obtain ⟨fuel, _, h⟩ := step_i32Eqz h
  obtain ⟨fb0, fuel, cb0, st0, _, _, hb0, hcont0⟩ := step_ifElse h
  rw [boolToU32_ne_zero] at hb0
  by_cases hn0 : (n == 0) = true
  · rw [hn0] at hb0; simp only [↓reduceIte] at hb0
    obtain ⟨fb0, _, hb0⟩ := step_localGet hb0
    obtain ⟨hcb0, rfl⟩ := step_ret hb0
    rcases hcont0 with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, rfl, rfl⟩
    · cases hcb0.symm.trans h0
    · cases hcb0.symm.trans h0
    · cases hcb0.symm.trans h0
    · exact ⟨rfl, rfl, rfl, rfl⟩
  · simp only [Bool.not_eq_true] at hn0
    rw [hn0] at hb0; simp only [Bool.false_eq_true, ↓reduceIte] at hb0
    have hnoLp : exprHasLpBit m e = false := by
      rcases hfast with rfl | hf
      · cases hn0
      · exact hf
    obtain ⟨hcb0, rfl⟩ := step_nil hb0
    rcases hcont0 with ⟨_, h⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _⟩
    · obtain ⟨fuel, _, h⟩ := step_i32Const h
      obtain ⟨fuel, _, h⟩ := step_localGet h
      obtain ⟨fuel, _, h⟩ := step_i32Const h
      obtain ⟨fuel, _, h⟩ := step_i32Shl h
      obtain ⟨fuel, _, h⟩ := step_i32Add h
      obtain ⟨fuel, _, h⟩ := step_localSet h
      obtain ⟨fuel, _, h⟩ := step_localGet h
      have hl0 : setAt (initLocals [e, paramsOff, lvlsOff, n]) 4
          ((0x06800000 : UInt32) + (initLocals [e, paramsOff, lvlsOff, n] 0 <<< (5 &&& 31))) 0 = e := rfl
      rw [hl0] at h
      obtain ⟨_, fuel, _, _, _, _, _, _, _, hpop, _, hev47, htake47, h⟩ :=
        step_call (show verticalEnv 49 = some _ from rfl) decode_expr_get_has_lp h
      simp only [popArgs] at hpop; cases hpop
      obtain ⟨_, hs47, hg47, hm47⟩ := eval_expr_get_has_lp hev47
      rw [hs47] at htake47; simp only [takeResults] at htake47; cases htake47
      rw [hg47, hm47] at h; simp only [List.cons_append, List.nil_append] at h
      obtain ⟨fuel, _, h⟩ := step_i32Eqz h
      obtain ⟨fb1, fuel, cb1, st1, _, _, hb1, hcont1⟩ := step_ifElse h
      rw [boolToU32_ne_zero] at hb1
      have hbit0 : ((((m.read8 ((0x62000000 : UInt32) + (e >>> 3))).toUInt32 >>> (e &&& 7)) &&& 1) == 0) = true := by
        unfold exprHasLpBit at hnoLp
        cases hb : (((m.read8 ((0x62000000 : UInt32) + (e >>> 3))).toUInt32 >>> (e &&& 7)) &&& 1 == 0)
        · have hne : (((m.read8 ((0x62000000 : UInt32) + (e >>> 3))).toUInt32 >>> (e &&& 7)) &&& 1 != 0) = true := by
            simp [bne, hb]
          rw [hne] at hnoLp; cases hnoLp
        · rfl
      rw [hbit0] at hb1; simp only [↓reduceIte] at hb1
      obtain ⟨fb1, _, hb1⟩ := step_localGet hb1; rw [hl0] at hb1
      obtain ⟨hcb1, rfl⟩ := step_ret hb1
      rcases hcont1 with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, rfl, rfl⟩
      · cases hcb1.symm.trans h0
      · cases hcb1.symm.trans h0
      · cases hcb1.symm.trans h0
      · exact ⟨rfl, rfl, rfl, rfl⟩
    · cases hcb0.symm.trans h0
    · cases hcb0.symm.trans h0
    · cases hcb0.symm.trans h0

/-- `$r2_subst_levels` (func 141 → 85): when `n = 0` or `exprHasLpBit m e = false`,
    returns `[e]` and preserves `g` and `m` identically! -/
theorem eval_r2_subst_levels_no_lp {fuel : Nat} {m : ByteMem} {g : Nat → UInt32}
    {e paramsOff lvlsOff n : UInt32}
    (hfast : n = 0 ∨ exprHasLpBit m e = false)
    {c : Control} {st' : ByteState}
    (h : byteEvalInstrs verticalEnv fuel r2SubstLevelsInstrs
          { locals := initLocals [e, paramsOff, lvlsOff, n], globals := g, mem := m, stack := [] } =
          .ok c st') :
    c = .normal ∧ st'.stack = [e] ∧ st'.globals = g ∧ st'.mem = m := by
  unfold r2SubstLevelsInstrs at h
  obtain ⟨fuel, _, h⟩ := step_globalGet h
  obtain ⟨fuel, _, h⟩ := step_localSet h
  obtain ⟨fuel, _, h⟩ := step_globalGet h
  obtain ⟨fuel, _, h⟩ := step_localSet h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  obtain ⟨rest85, hdec85⟩ := decode_expr_subst_levels_prefix
  obtain ⟨_, fuel, _, _, _, _, _, _, _, hpop, _, hev85, htake85, h⟩ :=
    step_call (show verticalEnv 90 = some _ from rfl) hdec85 h
  simp only [popArgs] at hpop; cases hpop
  obtain ⟨_, hs85, hg85, hm85⟩ := eval_expr_subst_levels_no_lp hfast hev85
  rw [hs85] at htake85; simp only [takeResults] at htake85; cases htake85
  rw [hg85, hm85] at h; simp only [List.cons_append, List.nil_append] at h
  obtain ⟨fuel, _, h⟩ := step_localSet h
  obtain ⟨fuel, _, h⟩ := step_globalGet h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  have hl4 : setAt (setAt (setAt (initLocals [e, paramsOff, lvlsOff, n]) 4 (g 3)) 5 (g 4)) 6 e 4 = g 3 := rfl
  have hl5 : setAt (setAt (setAt (initLocals [e, paramsOff, lvlsOff, n]) 4 (g 3)) 5 (g 4)) 6 e 5 = g 4 := rfl
  have hl6 : setAt (setAt (setAt (initLocals [e, paramsOff, lvlsOff, n]) 4 (g 3)) 5 (g 4)) 6 e 6 = e := rfl
  rw [hl4] at h
  obtain ⟨fuel, _, h⟩ := step_i32Eq h
  obtain ⟨fb0, fuel, cb0, st0, _, _, hb0, hcont0⟩ := step_ifElse h
  rw [boolToU32_ne_zero, beq_self_eq_true] at hb0; simp only [↓reduceIte] at hb0
  obtain ⟨fb0, _, hb0⟩ := step_localGet hb0; rw [hl5] at hb0
  obtain ⟨fb0, _, hb0⟩ := step_globalSet hb0
  obtain ⟨hcb0, rfl⟩ := step_nil hb0
  have hgEq : setAt g 4 (g 4) = g := by funext k; unfold setAt; split <;> simp_all
  rw [hgEq] at hcont0
  rcases hcont0 with ⟨_, h⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _⟩
  · obtain ⟨fuel, _, h⟩ := step_localGet h; rw [hl6] at h
    obtain ⟨hc, rfl⟩ := step_nil h
    exact ⟨hc, rfl, rfl, rfl⟩
  · cases hcb0.symm.trans h0
  · cases hcb0.symm.trans h0
  · cases hcb0.symm.trans h0

-- =============================================================================
-- 7. `$level_mk_succ` (func 30) → `$level_intern` (func 29): Cache-Hit Soundness
-- =============================================================================

/-- Exact mirror of `$hash_mix` (func 20). -/
def hashMixVal (a b : UInt32) : UInt32 :=
  let h := a ^^^ (b * (0x9E3779B1 : UInt32))
  let h := (h ^^^ (h >>> 16)) * (0x85EBCA6B : UInt32)
  h ^^^ (h >>> 13)

theorem eval_hash_mix_exact {fuel : Nat} {a b : UInt32} {g : Nat → UInt32} {m : ByteMem}
    {c : Control} {st' : ByteState}
    (h : byteEvalInstrs verticalEnv fuel hashMixInstrs
          { locals := initLocals [a, b], globals := g, mem := m, stack := [] } = .ok c st') :
    c = .normal ∧ st'.stack = [hashMixVal a b] ∧ st'.globals = g ∧ st'.mem = m := by
  unfold hashMixInstrs at h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  obtain ⟨fuel, _, h⟩ := step_i32Const h
  obtain ⟨fuel, _, h⟩ := step_i32Mul h
  obtain ⟨fuel, _, h⟩ := step_i32Xor h
  obtain ⟨fuel, _, h⟩ := step_localSet h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  obtain ⟨fuel, _, h⟩ := step_i32Const h
  obtain ⟨fuel, _, h⟩ := step_i32ShrU h
  obtain ⟨fuel, _, h⟩ := step_i32Xor h
  obtain ⟨fuel, _, h⟩ := step_i32Const h
  obtain ⟨fuel, _, h⟩ := step_i32Mul h
  obtain ⟨fuel, _, h⟩ := step_localSet h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  obtain ⟨fuel, _, h⟩ := step_i32Const h
  obtain ⟨fuel, _, h⟩ := step_i32ShrU h
  obtain ⟨fuel, _, h⟩ := step_i32Xor h
  obtain ⟨hc, rfl⟩ := step_nil h
  have h16 : (16 &&& 31 : UInt32) = 16 := rfl
  have h13 : (13 &&& 31 : UInt32) = 13 := rfl
  refine ⟨hc, ?_, rfl, rfl⟩
  rw [h16, h13]; rfl

def levelHashSlot (g : Nat → UInt32) (tag a b : UInt32) : UInt32 :=
  let s := hashMixVal (hashMixVal tag a) b &&& g 18
  if s == 0x1FFFFF then 0 else s

def levelNextSlot (g : Nat → UInt32) (s : UInt32) : UInt32 :=
  let s' := (s + 1) &&& g 18
  if s' == 0x1FFFFF then 0 else s'

def levelProbeChain (g : Nat → UInt32) (tag a b : UInt32) : Nat → UInt32
  | 0     => levelHashSlot g tag a b
  | k + 1 => levelNextSlot g (levelProbeChain g tag a b k)

theorem levelProbeChain_le (g : Nat → UInt32) (tag a b : UInt32) :
    ∀ k : Nat, (levelProbeChain g tag a b k).toNat ≤ (g 18).toNat
  | 0 => by
    dsimp only [levelProbeChain, levelHashSlot]
    split
    · exact Nat.zero_le _
    · rw [UInt32.toNat_and]; exact Nat.and_le_right
  | k + 1 => by
    dsimp only [levelProbeChain, levelNextSlot]
    split
    · exact Nat.zero_le _
    · rw [UInt32.toNat_and]; exact Nat.and_le_right

/-- `levelInternCached m g tag a b`: `(tag, a, b)` is already interned in the level
    hash table along its probe chain before any empty (`0`) slot. -/
def levelInternCached (m : ByteMem) (g : Nat → UInt32) (tag a b : UInt32) : Prop :=
  ∃ k : Nat,
    (∀ j : Nat, j ≤ k → m.read32 (lvlHtAddr (levelProbeChain g tag a b j)) ≠ 0) ∧
    let r := m.read32 (lvlHtAddr (levelProbeChain g tag a b k))
    m.read32 (levelAddr r) = tag ∧
    m.read32 (levelAddr r + 4) = a ∧
    m.read32 (levelAddr r + 8) = b

theorem eval_level_intern_loop_cached {m : ByteMem} {g : Nat → UInt32} (tag a b : UInt32)
    (allocBranch : List Instr) (k : Nat)
    (hnoZero : ∀ j : Nat, j ≤ k → m.read32 (lvlHtAddr (levelProbeChain g tag a b j)) ≠ 0)
    (hmatchK : let r := m.read32 (lvlHtAddr (levelProbeChain g tag a b k))
               m.read32 (levelAddr r) = tag ∧
               m.read32 (levelAddr r + 4) = a ∧
               m.read32 (levelAddr r + 8) = b) :
    ∀ (fuel : Nat) (p : Nat) (loc : Nat → UInt32) (c : Control) (st' : ByteState),
      p ≤ k →
      loc 0 = tag → loc 1 = a → loc 2 = b → loc 4 = g 18 →
      loc 5 = levelProbeChain g tag a b p →
      byteEvalInstr verticalEnv fuel
        (.loop .empty
          [.i32Const 0x06000000, .localGet 5, .i32Const 2, .i32Shl, .i32Add, .localSet 6,
           .localGet 6, .i32Load 2 0, .localSet 7,
           .localGet 7, .i32Eqz, .ifElse .empty allocBranch [],
           .i32Const 0x05000000, .localGet 7, .i32Const 4, .i32Shl, .i32Add, .localSet 8,
           .localGet 8, .i32Load 2 0, .localGet 0, .i32Eq,
           .localGet 8, .i32Const 4, .i32Add, .i32Load 2 0, .localGet 1, .i32Eq,
           .localGet 8, .i32Const 8, .i32Add, .i32Load 2 0, .localGet 2, .i32Eq,
           .i32And, .i32And,
           .ifElse .empty [.localGet 7, .ret] [],
           .localGet 5, .i32Const 1, .i32Add, .localGet 4, .i32And, .localSet 5,
           .localGet 5, .i32Const 0x1FFFFF, .i32Eq,
           .ifElse .empty [.i32Const 0, .localSet 5] [],
           .br 0])
        ⟨loc, g, m, []⟩ = .ok c st' →
      c = .ret ∧ st'.globals = g ∧ st'.mem = m ∧
      ∃ r : UInt32, st'.stack = [r] ∧ r ≠ 0 ∧
        (∃ s : UInt32, s.toNat ≤ (g 18).toNat ∧ m.read32 (lvlHtAddr s) = r) ∧
        m.read32 (levelAddr r) = tag ∧
        m.read32 (levelAddr r + 4) = a ∧
        m.read32 (levelAddr r + 8) = b := by
  intro fuel
  refine Nat.strongRecOn fuel ?_
  intro fuel ih p loc c st' hpLe hl0 hl1 hl2 hl4 hl5 hloop
  obtain ⟨fb, cb, st1, hlt, hb, hcont⟩ := step_loop_instr hloop
  obtain ⟨fb, _, hb⟩ := step_i32Const hb
  obtain ⟨fb, _, hb⟩ := step_localGet hb; rw [hl5] at hb
  obtain ⟨fb, _, hb⟩ := step_i32Const hb
  obtain ⟨fb, _, hb⟩ := step_i32Shl hb
  obtain ⟨fb, _, hb⟩ := step_i32Add hb
  have h2 : (2 &&& 31 : UInt32) = 2 := rfl
  rw [h2] at hb
  obtain ⟨fb, _, hb⟩ := step_localSet hb
  obtain ⟨fb, _, hb⟩ := step_localGet hb
  obtain ⟨fb, _, hb⟩ := step_i32Load0 hb
  obtain ⟨fb, _, hb⟩ := step_localSet hb
  let curSlot := levelProbeChain g tag a b p
  let r : UInt32 := m.read32 (lvlHtAddr curSlot)
  have hrNe0 : r ≠ 0 := hnoZero p hpLe
  let loc7 := setAt (setAt loc 6 (lvlHtAddr curSlot)) 7 r
  have hl7_7 : loc7 7 = r := rfl
  have hl7_0 : loc7 0 = tag := by simp only [loc7, setAt, hl0]; rfl
  have hl7_1 : loc7 1 = a := by simp only [loc7, setAt, hl1]; rfl
  have hl7_2 : loc7 2 = b := by simp only [loc7, setAt, hl2]; rfl
  have hl7_4 : loc7 4 = g 18 := by simp only [loc7, setAt, hl4]; rfl
  have hl7_5 : loc7 5 = curSlot := hl5
  obtain ⟨fb, _, hb⟩ := step_localGet hb
  change byteEvalInstrs verticalEnv fb _ ⟨loc7, g, m, loc7 7 :: []⟩ = _ at hb
  rw [hl7_7] at hb
  obtain ⟨fb, _, hb⟩ := step_i32Eqz hb
  obtain ⟨fb1, fb, cb1, st2, _, _, hb1, hcont1⟩ := step_ifElse hb
  rw [boolToU32_ne_zero] at hb1
  have hr0F : (r == 0) = false := beq_false_of_ne hrNe0
  rw [hr0F] at hb1; simp only [Bool.false_eq_true, ↓reduceIte] at hb1
  obtain ⟨hcb1, rfl⟩ := step_nil hb1
  rcases hcont1 with ⟨_, hb⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _⟩
  · obtain ⟨fb, _, hb⟩ := step_i32Const hb
    obtain ⟨fb, _, hb⟩ := step_localGet hb; rw [hl7_7] at hb
    obtain ⟨fb, _, hb⟩ := step_i32Const hb
    obtain ⟨fb, _, hb⟩ := step_i32Shl hb
    obtain ⟨fb, _, hb⟩ := step_i32Add hb
    have h4 : (4 &&& 31 : UInt32) = 4 := rfl
    rw [h4] at hb
    obtain ⟨fb, _, hb⟩ := step_localSet hb
    let loc8 := setAt loc7 8 (levelAddr r)
    have hl8_8 : loc8 8 = levelAddr r := rfl
    have hl8_0 : loc8 0 = tag := by simp only [loc8, setAt, hl7_0]; rfl
    have hl8_1 : loc8 1 = a := by simp only [loc8, setAt, hl7_1]; rfl
    have hl8_2 : loc8 2 = b := by simp only [loc8, setAt, hl7_2]; rfl
    have hl8_4 : loc8 4 = g 18 := by simp only [loc8, setAt, hl7_4]; rfl
    have hl8_5 : loc8 5 = curSlot := hl7_5
    have hl8_7 : loc8 7 = r := hl7_7
    obtain ⟨fb, _, hb⟩ := step_localGet hb
    change byteEvalInstrs verticalEnv fb _ ⟨loc8, g, m, loc8 8 :: []⟩ = _ at hb
    rw [hl8_8] at hb
    obtain ⟨fb, _, hb⟩ := step_i32Load0 hb
    obtain ⟨fb, _, hb⟩ := step_localGet hb; rw [hl8_0] at hb
    obtain ⟨fb, _, hb⟩ := step_i32Eq hb
    obtain ⟨fb, _, hb⟩ := step_localGet hb; rw [hl8_8] at hb
    obtain ⟨fb, _, hb⟩ := step_i32Const hb
    obtain ⟨fb, _, hb⟩ := step_i32Add hb
    obtain ⟨fb, _, hb⟩ := step_i32Load0 hb
    obtain ⟨fb, _, hb⟩ := step_localGet hb; rw [hl8_1] at hb
    obtain ⟨fb, _, hb⟩ := step_i32Eq hb
    obtain ⟨fb, _, hb⟩ := step_localGet hb; rw [hl8_8] at hb
    obtain ⟨fb, _, hb⟩ := step_i32Const hb
    obtain ⟨fb, _, hb⟩ := step_i32Add hb
    obtain ⟨fb, _, hb⟩ := step_i32Load0 hb
    obtain ⟨fb, _, hb⟩ := step_localGet hb; rw [hl8_2] at hb
    obtain ⟨fb, _, hb⟩ := step_i32Eq hb
    obtain ⟨fb, _, hb⟩ := step_i32And hb
    obtain ⟨fb, _, hb⟩ := step_i32And hb
    obtain ⟨fb2, fb, cb2, st3, _, _, hb2, hcont2⟩ := step_ifElse hb
    let c0 := m.read32 (levelAddr r) == tag
    let c1 := m.read32 (levelAddr r + 4) == a
    let c2 := m.read32 (levelAddr r + 8) == b
    by_cases hmatch : (boolToU32 c0 &&& (boolToU32 c1 &&& boolToU32 c2)) != 0
    · rw [if_pos hmatch] at hb2
      obtain ⟨fb2, _, hb2⟩ := step_localGet hb2; rw [hl8_7] at hb2
      obtain ⟨hcb2, rfl⟩ := step_ret hb2
      have hc012 : c0 = true ∧ c1 = true ∧ c2 = true := by
        cases hc0 : c0 <;> cases hc1 : c1 <;> cases hc2 : c2 <;>
          simp [hc0, hc1, hc2, boolToU32] at hmatch ⊢
      rcases hcont2 with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, rfl, rfl⟩
      · cases hcb2.symm.trans h0
      · cases hcb2.symm.trans h0
      · cases hcb2.symm.trans h0
      · rcases hcont with ⟨h0, _, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, rfl, rfl⟩
        · cases h0
        · cases h0
        · cases h0
        · exact ⟨rfl, rfl, rfl, r, rfl, hrNe0,
            ⟨curSlot, levelProbeChain_le g tag a b p, rfl⟩,
            eq_of_beq hc012.1, eq_of_beq hc012.2.1, eq_of_beq hc012.2.2⟩
    · have hpLt : p < k := Decidable.byContradiction fun hge => by
        have hpEq : p = k := by omega
        subst hpEq
        apply hmatch
        obtain ⟨hm0, hm1, hm2⟩ := hmatchK
        simp [c0, c1, c2, r, curSlot, hm0, hm1, hm2, boolToU32]
      rw [if_neg hmatch] at hb2
      obtain ⟨hcb2, rfl⟩ := step_nil hb2
      rcases hcont2 with ⟨_, hb⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _⟩
      · obtain ⟨fb, _, hb⟩ := step_localGet hb; rw [hl8_5] at hb
        obtain ⟨fb, _, hb⟩ := step_i32Const hb
        obtain ⟨fb, _, hb⟩ := step_i32Add hb
        obtain ⟨fb, _, hb⟩ := step_localGet hb; rw [hl8_4] at hb
        obtain ⟨fb, _, hb⟩ := step_i32And hb
        obtain ⟨fb, _, hb⟩ := step_localSet hb
        let nxt := (curSlot + 1) &&& g 18
        let locN := setAt loc8 5 nxt
        obtain ⟨fb, _, hb⟩ := step_localGet hb
        obtain ⟨fb, _, hb⟩ := step_i32Const hb
        obtain ⟨fb, _, hb⟩ := step_i32Eq hb
        obtain ⟨fb3, fb, cb3, st4, _, _, hb3, hcont3⟩ := step_ifElse hb
        rw [boolToU32_ne_zero] at hb3
        change byteEvalInstrs verticalEnv fb3 (if (nxt == 0x1FFFFF) = true then _ else _) _ = _ at hb3
        by_cases hwrap : (nxt == 0x1FFFFF) = true
        · rw [hwrap] at hb3; simp only [↓reduceIte] at hb3
          obtain ⟨fb3, _, hb3⟩ := step_i32Const hb3
          obtain ⟨fb3, _, hb3⟩ := step_localSet hb3
          obtain ⟨hcb3, rfl⟩ := step_nil hb3
          rcases hcont3 with ⟨_, hb⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _⟩
          · obtain ⟨hcb, rfl⟩ := step_br hb
            rcases hcont with ⟨h0, _, _⟩ | ⟨_, hrec⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _⟩
            · cases hcb.symm.trans h0
            · exact ih _ hlt (p + 1) _ c st' (by omega)
                (by simp only [setAt, locN, hl8_0]; rfl)
                (by simp only [setAt, locN, hl8_1]; rfl)
                (by simp only [setAt, locN, hl8_2]; rfl)
                (by simp only [setAt, locN, hl8_4]; rfl)
                (by show (0 : UInt32) = levelProbeChain g tag a b (p + 1)
                    simp only [levelProbeChain, levelNextSlot]; rw [if_pos hwrap])
                hrec
            · cases hcb.symm.trans h0
            · cases hcb.symm.trans h0
          · cases hcb3.symm.trans h0
          · cases hcb3.symm.trans h0
          · cases hcb3.symm.trans h0
        · simp only [Bool.not_eq_true] at hwrap
          rw [hwrap] at hb3; simp only [Bool.false_eq_true, ↓reduceIte] at hb3
          obtain ⟨hcb3, rfl⟩ := step_nil hb3
          rcases hcont3 with ⟨_, hb⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _⟩
          · obtain ⟨hcb, rfl⟩ := step_br hb
            rcases hcont with ⟨h0, _, _⟩ | ⟨_, hrec⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _⟩
            · cases hcb.symm.trans h0
            · exact ih _ hlt (p + 1) _ c st' (by omega)
                (by simp only [locN, setAt, hl8_0]; rfl)
                (by simp only [locN, setAt, hl8_1]; rfl)
                (by simp only [locN, setAt, hl8_2]; rfl)
                (by simp only [locN, setAt, hl8_4]; rfl)
                (by show nxt = levelProbeChain g tag a b (p + 1)
                    simp only [levelProbeChain, levelNextSlot]; rw [if_neg (by rw [hwrap]; decide)])
                hrec
            · cases hcb.symm.trans h0
            · cases hcb.symm.trans h0
          · cases hcb3.symm.trans h0
          · cases hcb3.symm.trans h0
          · cases hcb3.symm.trans h0
      · cases hcb2.symm.trans h0
      · cases hcb2.symm.trans h0
      · cases hcb2.symm.trans h0
  · cases hcb1.symm.trans h0
  · cases hcb1.symm.trans h0
  · cases hcb1.symm.trans h0

/-- `$level_intern` (func 29) on a cached `(tag, a, b)`: returns `[r]` with exact
    fields `(tag, a, b)`, `A.levelValid r`, and unchanged `g, m`! -/
theorem eval_level_intern_cached {fuel : Nat} {m : ByteMem} {g : Nat → UInt32}
    {env : VEnv} {lctx : VLctx} (A : ArenaValid m g env lctx)
    {tag a b : UInt32} (hcached : levelInternCached m g tag a b)
    {allocBranch : List Instr} {c : Control} {st' : ByteState}
    (h : byteEvalInstrs verticalEnv fuel
          [.localGet 0, .localGet 1, .call 20, .localSet 3,
           .localGet 3, .localGet 2, .call 20, .localSet 3,
           .globalGet 18, .localSet 4,
           .localGet 3, .localGet 4, .i32And, .localSet 5,
           .localGet 5, .i32Const 0x1FFFFF, .i32Eq,
           .ifElse .empty [.i32Const 0, .localSet 5] [],
           .loop .empty
             [.i32Const 0x06000000, .localGet 5, .i32Const 2, .i32Shl, .i32Add, .localSet 6,
              .localGet 6, .i32Load 2 0, .localSet 7,
              .localGet 7, .i32Eqz, .ifElse .empty allocBranch [],
              .i32Const 0x05000000, .localGet 7, .i32Const 4, .i32Shl, .i32Add, .localSet 8,
              .localGet 8, .i32Load 2 0, .localGet 0, .i32Eq,
              .localGet 8, .i32Const 4, .i32Add, .i32Load 2 0, .localGet 1, .i32Eq,
              .localGet 8, .i32Const 8, .i32Add, .i32Load 2 0, .localGet 2, .i32Eq,
              .i32And, .i32And,
              .ifElse .empty [.localGet 7, .ret] [],
              .localGet 5, .i32Const 1, .i32Add, .localGet 4, .i32And, .localSet 5,
              .localGet 5, .i32Const 0x1FFFFF, .i32Eq,
              .ifElse .empty [.i32Const 0, .localSet 5] [],
              .br 0],
           .i32Const 0]
          { locals := initLocals [tag, a, b], globals := g, mem := m, stack := [] } = .ok c st') :
    c = .ret ∧ st'.globals = g ∧ st'.mem = m ∧
    ∃ r : UInt32, st'.stack = [r] ∧ r ≠ 0 ∧ A.lvlValid r ∧
      m.read32 (levelAddr r) = tag ∧
      m.read32 (levelAddr r + 4) = a ∧
      m.read32 (levelAddr r + 8) = b := by
  obtain ⟨k, hnoZero, hmatchK⟩ := hcached
  obtain ⟨fuel, _, h⟩ := step_localGet h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  obtain ⟨_, fuel, _, _, _, _, _, _, _, hpop1, _, hev1, htake1, h⟩ :=
    step_call (show verticalEnv 20 = some _ from rfl) decode_hash_mix h
  simp only [popArgs] at hpop1; cases hpop1
  obtain ⟨_, hs1, hg1, hm1⟩ := eval_hash_mix_exact hev1
  rw [hs1] at htake1; simp only [takeResults] at htake1; cases htake1
  rw [hg1, hm1] at h; simp only [List.cons_append, List.nil_append] at h
  obtain ⟨fuel, _, h⟩ := step_localSet h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  obtain ⟨_, fuel, _, _, _, _, _, _, _, hpop2, _, hev2, htake2, h⟩ :=
    step_call (show verticalEnv 20 = some _ from rfl) decode_hash_mix h
  simp only [popArgs] at hpop2; cases hpop2
  obtain ⟨_, hs2, hg2, hm2⟩ := eval_hash_mix_exact hev2
  rw [hs2] at htake2; simp only [takeResults] at htake2; cases htake2
  rw [hg2, hm2] at h; simp only [List.cons_append, List.nil_append] at h
  obtain ⟨fuel, _, h⟩ := step_localSet h
  obtain ⟨fuel, _, h⟩ := step_globalGet h
  obtain ⟨fuel, _, h⟩ := step_localSet h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  obtain ⟨fuel, _, h⟩ := step_i32And h
  obtain ⟨fuel, _, h⟩ := step_localSet h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  obtain ⟨fuel, _, h⟩ := step_i32Const h
  obtain ⟨fuel, _, h⟩ := step_i32Eq h
  obtain ⟨fb0, fuel, cb0, st0, _, _, hb0, hcont0⟩ := step_ifElse h
  rw [boolToU32_ne_zero] at hb0
  let s0 := hashMixVal (hashMixVal tag a) b &&& g 18
  change byteEvalInstrs verticalEnv fb0 (if (s0 == 0x1FFFFF) = true then _ else _) _ = _ at hb0
  have hrunLoop : ∀ locF : Nat → UInt32,
      locF 0 = tag → locF 1 = a → locF 2 = b → locF 4 = g 18 →
      locF 5 = levelProbeChain g tag a b 0 →
      byteEvalInstrs verticalEnv fuel
        [.loop .empty
           [.i32Const 0x06000000, .localGet 5, .i32Const 2, .i32Shl, .i32Add, .localSet 6,
            .localGet 6, .i32Load 2 0, .localSet 7,
            .localGet 7, .i32Eqz, .ifElse .empty allocBranch [],
            .i32Const 0x05000000, .localGet 7, .i32Const 4, .i32Shl, .i32Add, .localSet 8,
            .localGet 8, .i32Load 2 0, .localGet 0, .i32Eq,
            .localGet 8, .i32Const 4, .i32Add, .i32Load 2 0, .localGet 1, .i32Eq,
            .localGet 8, .i32Const 8, .i32Add, .i32Load 2 0, .localGet 2, .i32Eq,
            .i32And, .i32And,
            .ifElse .empty [.localGet 7, .ret] [],
            .localGet 5, .i32Const 1, .i32Add, .localGet 4, .i32And, .localSet 5,
            .localGet 5, .i32Const 0x1FFFFF, .i32Eq,
            .ifElse .empty [.i32Const 0, .localSet 5] [],
            .br 0],
         .i32Const 0]
        ⟨locF, g, m, []⟩ = .ok c st' →
      c = .ret ∧ st'.globals = g ∧ st'.mem = m ∧
      ∃ r : UInt32, st'.stack = [r] ∧ r ≠ 0 ∧ A.lvlValid r ∧
        m.read32 (levelAddr r) = tag ∧
        m.read32 (levelAddr r + 4) = a ∧
        m.read32 (levelAddr r + 8) = b := by
    intro locF hf0 hf1 hf2 hf4 hf5 htail
    obtain ⟨fl, _, cl, stl, _, _, hlp, hcontl⟩ := step_loop_head htail
    obtain ⟨rfl, hgl, hml, r, hstkr, hrNe0, ⟨s, hsLe, hsr⟩, hrt, hra, hrb⟩ :=
      eval_level_intern_loop_cached tag a b allocBranch k hnoZero hmatchK fl 0 locF cl stl
        (Nat.zero_le _) hf0 hf1 hf2 hf4 hf5 hlp
    rcases hcontl with ⟨h0, _⟩ | ⟨_, rfl, rfl⟩
    · cases h0
    · have hvr : A.lvlValid r := by
        have hlv := A.lvl_ht_sound s hsLe (by rw [hsr]; exact hrNe0)
        rw [hsr] at hlv; exact hlv
      exact ⟨rfl, hgl, hml, r, hstkr, hrNe0, hvr, hrt, hra, hrb⟩
  by_cases hwrap : (s0 == 0x1FFFFF) = true
  · rw [if_pos hwrap] at hb0
    obtain ⟨fb0, _, hb0⟩ := step_i32Const hb0
    obtain ⟨fb0, _, hb0⟩ := step_localSet hb0
    obtain ⟨hcb0, rfl⟩ := step_nil hb0
    rcases hcont0 with ⟨_, h⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _⟩
    · exact hrunLoop _ rfl rfl rfl rfl
        (by show (0 : UInt32) = levelProbeChain g tag a b 0
            simp only [levelProbeChain, levelHashSlot]; rw [if_pos hwrap]) h
    · cases hcb0.symm.trans h0
    · cases hcb0.symm.trans h0
    · cases hcb0.symm.trans h0
  · simp only [Bool.not_eq_true] at hwrap
    rw [hwrap] at hb0; simp only [Bool.false_eq_true, ↓reduceIte] at hb0
    obtain ⟨hcb0, rfl⟩ := step_nil hb0
    rcases hcont0 with ⟨_, h⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _⟩
    · exact hrunLoop _ rfl rfl rfl rfl
        (by show s0 = levelProbeChain g tag a b 0
            simp only [levelProbeChain, levelHashSlot]; rw [if_neg (by rw [hwrap]; decide)]) h
    · cases hcb0.symm.trans h0
    · cases hcb0.symm.trans h0
    · cases hcb0.symm.trans h0

/-- `$level_mk_succ` (func 30 → 29) on a cached `Succ u`: returns `[r]` with
    `A.lvlValid r`, `A.denoteLevel r = .succ (A.denoteLevel u)`, and unchanged `g, m`! -/
theorem eval_level_mk_succ_cached {fuel : Nat} {m : ByteMem} {g : Nat → UInt32}
    {env : VEnv} {lctx : VLctx} (A : ArenaValid m g env lctx)
    {u : UInt32} (hcached : levelInternCached m g 1 u 0)
    {c : Control} {st' : ByteState}
    (h : byteEvalInstrs verticalEnv fuel [.i32Const 1, .localGet 0, .i32Const 0, .call 29]
          { locals := initLocals [u], globals := g, mem := m, stack := [] } = .ok c st') :
    c = .normal ∧ st'.globals = g ∧ st'.mem = m ∧
    ∃ r : UInt32, st'.stack = [r] ∧ A.lvlValid r ∧ A.denoteLevel r = .succ (A.denoteLevel u) := by
  obtain ⟨fuel, _, h⟩ := step_i32Const h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  obtain ⟨fuel, _, h⟩ := step_i32Const h
  obtain ⟨allocBranch, hdec29⟩ := decode_level_intern_struct
  obtain ⟨_, fuel, _, _, _, _, _, _, _, hpop, _, hev29, htake29, h⟩ :=
    step_call (show verticalEnv 29 = some _ from rfl) hdec29 h
  simp only [popArgs] at hpop; cases hpop
  obtain ⟨_, hg29, hm29, r, hs29, hrNe0, hvr, hrt, hra, _⟩ := eval_level_intern_cached A hcached hev29
  rw [hs29] at htake29; simp only [takeResults] at htake29; cases htake29
  rw [hg29, hm29] at h; simp only [List.cons_append, List.nil_append] at h
  obtain ⟨hc, rfl⟩ := step_nil h
  have hden : A.denoteLevel r = .succ (A.denoteLevel u) := by
    have hns := A.lvl_node_spec r hvr
    dsimp only at hns
    cases hd : A.denoteLevel r with
    | zero => rw [hd] at hns; exact absurd hns hrNe0
    | succ sub =>
      rw [hd] at hns
      obtain ⟨_, _, _, hsub⟩ := hns
      rw [hra] at hsub; rw [hsub]
    | max _ _ => rw [hd] at hns; rw [hrt] at hns; cases hns.2.1
    | imax _ _ => rw [hd] at hns; rw [hrt] at hns; cases hns.2.1
    | param _ => rw [hd] at hns; rw [hrt] at hns; cases hns.2.1
  exact ⟨hc, rfl, rfl, r, rfl, hvr, hden⟩

-- =============================================================================
-- 8. `$level_is_nonzero` (33), `$level_mk_imax` (35), `$expr_mk_sort` (63)
-- =============================================================================

/-- `$level_is_nonzero` (func 33) on a `Param` level: returns `[0]` and preserves `g, m`. -/
theorem eval_level_is_nonzero_param {fuel : Nat} {m : ByteMem} {g : Nat → UInt32}
    {env : VEnv} {lctx : VLctx} (A : ArenaValid m g env lctx)
    {lvl : UInt32} {p : VName} (hvalid : A.lvlValid lvl) (hparam : A.denoteLevel lvl = .param p)
    {c : Control} {st' : ByteState}
    (h : byteEvalInstrs verticalEnv fuel levelIsNonzeroInstrs
          { locals := initLocals [lvl], globals := g, mem := m, stack := [] } = .ok c st') :
    c = .normal ∧ st'.stack = [0] ∧ st'.globals = g ∧ st'.mem = m := by
  have htag4 : m.read32 (levelAddr lvl) = 4 := by
    have hs := A.lvl_node_spec lvl hvalid; rw [hparam] at hs; exact hs.2.1
  unfold levelIsNonzeroInstrs at h
  obtain ⟨fuel, _, h⟩ := step_i32Const h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  obtain ⟨fuel, _, h⟩ := step_i32Const h
  obtain ⟨fuel, _, h⟩ := step_i32Shl h
  obtain ⟨fuel, _, h⟩ := step_i32Add h
  have h4 : (4 &&& 31 : UInt32) = 4 := rfl
  rw [h4] at h
  obtain ⟨fuel, _, h⟩ := step_localSet h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  obtain ⟨fuel, _, h⟩ := step_i32Load0 h
  change byteEvalInstrs verticalEnv fuel _ ⟨_, g, m, m.read32 (levelAddr lvl) :: []⟩ = _ at h
  rw [htag4] at h
  obtain ⟨fuel, _, h⟩ := step_localSet h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  obtain ⟨fuel, _, h⟩ := step_i32Const h
  obtain ⟨fuel, _, h⟩ := step_i32Eq h
  obtain ⟨fb1, fuel, cb1, st1, _, _, hb1, hcont1⟩ := step_ifElse h
  rw [boolToU32_ne_zero] at hb1
  change byteEvalInstrs verticalEnv fb1 (if ((4 : UInt32) == 1) = true then _ else _) _ = _ at hb1
  rw [if_neg (by decide)] at hb1
  obtain ⟨hcb1, rfl⟩ := step_nil hb1
  rcases hcont1 with ⟨_, h⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _⟩
  · obtain ⟨fuel, _, h⟩ := step_localGet h
    obtain ⟨fuel, _, h⟩ := step_i32Const h
    obtain ⟨fuel, _, h⟩ := step_i32Eq h
    obtain ⟨fb2, fuel, cb2, st2, _, _, hb2, hcont2⟩ := step_ifElse h
    rw [boolToU32_ne_zero] at hb2
    change byteEvalInstrs verticalEnv fb2 (if ((4 : UInt32) == 2) = true then _ else _) _ = _ at hb2
    rw [if_neg (by decide)] at hb2
    obtain ⟨hcb2, rfl⟩ := step_nil hb2
    rcases hcont2 with ⟨_, h⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _⟩
    · obtain ⟨fuel, _, h⟩ := step_localGet h
      obtain ⟨fuel, _, h⟩ := step_i32Const h
      obtain ⟨fuel, _, h⟩ := step_i32Eq h
      obtain ⟨fb3, fuel, cb3, st3, _, _, hb3, hcont3⟩ := step_ifElse h
      rw [boolToU32_ne_zero] at hb3
      change byteEvalInstrs verticalEnv fb3 (if ((4 : UInt32) == 3) = true then _ else _) _ = _ at hb3
      rw [if_neg (by decide)] at hb3
      obtain ⟨hcb3, rfl⟩ := step_nil hb3
      rcases hcont3 with ⟨_, h⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _⟩
      · obtain ⟨fuel, _, h⟩ := step_i32Const h
        obtain ⟨hc, rfl⟩ := step_nil h
        exact ⟨hc, rfl, rfl, rfl⟩
      · cases hcb3.symm.trans h0
      · cases hcb3.symm.trans h0
      · cases hcb3.symm.trans h0
    · cases hcb2.symm.trans h0
    · cases hcb2.symm.trans h0
    · cases hcb2.symm.trans h0
  · cases hcb1.symm.trans h0
  · cases hcb1.symm.trans h0
  · cases hcb1.symm.trans h0

/-- `$level_mk_imax` (func 35) fast-path soundness:
    Covers `v = 0` (`imax u 0 ≡ 0`), and when `v` is a `Param` level and
    `u = 0 ∨ u = v ∨ (u = Succ 0)` (`imax 0 v ≡ v`, `imax v v ≡ v`, `imax 1 v ≡ v`).
    In all cases, returns `[r]` with `A.lvlValid r`,
    `VLevel.isEquiv (A.denoteLevel r) (.imax (A.denoteLevel u) (A.denoteLevel v))`,
    and unchanged `g, m`! -/
theorem level_mk_imax_fast_sound {fuel : Nat} {m m' : ByteMem} {g g' : Nat → UInt32}
    {env : VEnv} {lctx : VLctx} (A : ArenaValid m g env lctx)
    {u v r : UInt32} (hu : A.lvlValid u) (hv : A.lvlValid v)
    (hfast : v = 0 ∨ ((∃ p, A.denoteLevel v = .param p) ∧
      (u = 0 ∨ u = v ∨ (m.read32 (levelAddr u) = 1 ∧ m.read32 (levelAddr u + 4) = 0))))
    (h : byteExecRaw verticalEnv fuel rawBody_level_mk_imax [u, v] g m = some ([r], g', m')) :
    A.lvlValid r ∧
    VLevel.isEquiv (A.denoteLevel r) (.imax (A.denoteLevel u) (A.denoteLevel v)) ∧
    g' = g ∧ m' = m := by
  obtain ⟨c, st', _, hev, hstk, rfl, rfl⟩ := byteExecRaw_inv decode_level_mk_imax h
  unfold levelMkImaxInstrs at hev
  obtain ⟨fuel, _, hev⟩ := step_localGet hev
  have hl0 : initLocals [u, v] 0 = u := rfl
  have hl1 : initLocals [u, v] 1 = v := rfl
  rw [hl1] at hev
  obtain ⟨fuel, _, hev⟩ := step_i32Eqz hev
  obtain ⟨fb0, fuel, cb0, st0, _, _, hb0, hcont0⟩ := step_ifElse hev
  rw [boolToU32_ne_zero] at hb0
  by_cases hv0 : (v == 0) = true
  · have hvEq0 : v = 0 := eq_of_beq hv0
    rw [hv0] at hb0; simp only [↓reduceIte] at hb0
    obtain ⟨fb0, _, hb0⟩ := step_i32Const hb0
    obtain ⟨hcb0, rfl⟩ := step_ret hb0
    rcases hcont0 with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, _, rfl⟩
    · cases hcb0.symm.trans h0
    · cases hcb0.symm.trans h0
    · cases hcb0.symm.trans h0
    · cases hstk
      refine ⟨A.lvl_zero_valid, ?_, rfl, rfl⟩
      rw [hvEq0, A.lvl_zero_eq]
      exact VLevel.isEquiv_symm (VLevel.imax_zero_right _)
  · simp only [Bool.not_eq_true] at hv0
    rw [hv0] at hb0; simp only [Bool.false_eq_true, ↓reduceIte] at hb0
    have hvNe0 : v ≠ 0 := fun h => by rw [h] at hv0; cases hv0
    obtain ⟨⟨p, hp⟩, hucase⟩ := hfast.resolve_left hvNe0
    obtain ⟨hcb0, rfl⟩ := step_nil hb0
    rcases hcont0 with ⟨_, hev⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _⟩
    · obtain ⟨fuel, _, hev⟩ := step_localGet hev; rw [hl1] at hev
      obtain ⟨_, fuel, _, _, _, _, _, _, _, hpop, _, hev33, htake33, hev⟩ :=
        step_call (show verticalEnv 33 = some _ from rfl) decode_level_is_nonzero hev
      simp only [popArgs] at hpop; cases hpop
      obtain ⟨_, hs33, hg33, hm33⟩ := eval_level_is_nonzero_param A hv hp hev33
      rw [hs33] at htake33; simp only [takeResults] at htake33; cases htake33
      rw [hg33, hm33] at hev; simp only [List.cons_append, List.nil_append] at hev
      obtain ⟨fb1, fuel, cb1, st1, _, _, hb1, hcont1⟩ := step_ifElse hev
      have h0f : ((0 : UInt32) != 0) = false := rfl
      rw [if_neg (by rw [h0f]; decide)] at hb1
      obtain ⟨hcb1, rfl⟩ := step_nil hb1
      rcases hcont1 with ⟨_, hev⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _⟩
      · obtain ⟨fuel, _, hev⟩ := step_localGet hev; rw [hl0] at hev
        obtain ⟨fuel, _, hev⟩ := step_i32Eqz hev
        obtain ⟨fb2, fuel, cb2, st2, _, _, hb2, hcont2⟩ := step_ifElse hev
        rw [boolToU32_ne_zero] at hb2
        by_cases hu0 : (u == 0) = true
        · have huEq0 : u = 0 := eq_of_beq hu0
          rw [hu0] at hb2; simp only [↓reduceIte] at hb2
          obtain ⟨fb2, _, hb2⟩ := step_localGet hb2
          obtain ⟨hcb2, rfl⟩ := step_ret hb2
          rcases hcont2 with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, _, rfl⟩
          · cases hcb2.symm.trans h0
          · cases hcb2.symm.trans h0
          · cases hcb2.symm.trans h0
          · cases hstk
            refine ⟨hv, ?_, rfl, rfl⟩
            rw [huEq0, A.lvl_zero_eq]
            exact VLevel.isEquiv_symm (VLevel.imax_zero_left _)
        · simp only [Bool.not_eq_true] at hu0
          rw [hu0] at hb2; simp only [Bool.false_eq_true, ↓reduceIte] at hb2
          have huNe0 : u ≠ 0 := fun h => by rw [h] at hu0; cases hu0
          obtain ⟨hcb2, rfl⟩ := step_nil hb2
          rcases hcont2 with ⟨_, hev⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _⟩
          · obtain ⟨fuel, _, hev⟩ := step_i32Const hev
            obtain ⟨fuel, _, hev⟩ := step_localGet hev
            obtain ⟨fuel, _, hev⟩ := step_i32Const hev
            obtain ⟨fuel, _, hev⟩ := step_i32Shl hev
            obtain ⟨fuel, _, hev⟩ := step_i32Add hev
            have h4 : (4 &&& 31 : UInt32) = 4 := rfl
            rw [h4] at hev
            obtain ⟨fuel, _, hev⟩ := step_localSet hev
            obtain ⟨fuel, _, hev⟩ := step_localGet hev
            obtain ⟨fuel, _, hev⟩ := step_i32Load0 hev
            obtain ⟨fuel, _, hev⟩ := step_i32Const hev
            obtain ⟨fuel, _, hev⟩ := step_i32Eq hev
            obtain ⟨fuel, _, hev⟩ := step_localGet hev
            obtain ⟨fuel, _, hev⟩ := step_i32Const hev
            obtain ⟨fuel, _, hev⟩ := step_i32Add hev
            obtain ⟨fuel, _, hev⟩ := step_i32Load0 hev
            obtain ⟨fuel, _, hev⟩ := step_i32Eqz hev
            obtain ⟨fuel, _, hev⟩ := step_i32And hev
            obtain ⟨fb3, fuel, cb3, st3, _, _, hb3, hcont3⟩ := step_ifElse hev
            let c1 := m.read32 (levelAddr u) == 1
            let c2 := m.read32 (levelAddr u + 4) == 0
            change byteEvalInstrs verticalEnv fb3 (if ((boolToU32 c1 &&& boolToU32 c2) != 0) = true then _ else _) _ = _ at hb3
            by_cases huOne : (boolToU32 c1 &&& boolToU32 c2) != 0
            · rw [if_pos huOne] at hb3
              obtain ⟨fb3, _, hb3⟩ := step_localGet hb3
              obtain ⟨hcb3, rfl⟩ := step_ret hb3
              rcases hcont3 with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, _, rfl⟩
              · cases hcb3.symm.trans h0
              · cases hcb3.symm.trans h0
              · cases hcb3.symm.trans h0
              · cases hstk
                have hc12 : c1 = true ∧ c2 = true := by
                  cases h1 : c1 <;> cases h2 : c2 <;> simp [h1, h2, boolToU32] at huOne ⊢
                have huTag1 : m.read32 (levelAddr u) = 1 := eq_of_beq hc12.1
                have huSub0 : m.read32 (levelAddr u + 4) = 0 := eq_of_beq hc12.2
                have huDen : A.denoteLevel u = .succ .zero := by
                  have hs := A.lvl_node_spec u hu
                  dsimp only at hs
                  cases hd : A.denoteLevel u with
                  | zero => rw [hd] at hs; exact absurd hs huNe0
                  | succ sub =>
                    rw [hd] at hs
                    obtain ⟨_, _, _, hsub⟩ := hs
                    rw [huSub0, A.lvl_zero_eq] at hsub
                    rw [← hsub]
                  | max _ _ => rw [hd] at hs; rw [huTag1] at hs; cases hs.2.1
                  | imax _ _ => rw [hd] at hs; rw [huTag1] at hs; cases hs.2.1
                  | param _ => rw [hd] at hs; rw [huTag1] at hs; cases hs.2.1
                refine ⟨hv, ?_, rfl, rfl⟩
                rw [huDen]
                exact VLevel.isEquiv_symm (VLevel.imax_one_left _)
            · rw [if_neg huOne] at hb3
              obtain ⟨hcb3, rfl⟩ := step_nil hb3
              rcases hcont3 with ⟨_, hev⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _⟩
              · have huv : u = v := by
                  rcases hucase with rfl | huv | ⟨ht1, hs0⟩
                  · exact absurd rfl huNe0
                  · exact huv
                  · exfalso; apply huOne; simp [c1, c2, ht1, hs0, boolToU32]
                obtain ⟨fuel, _, hev⟩ := step_localGet hev
                obtain ⟨fuel, _, hev⟩ := step_localGet hev
                obtain ⟨fuel, _, hev⟩ := step_i32Eq hev
                obtain ⟨fb4, fuel, cb4, st4, _, _, hb4, hcont4⟩ := step_ifElse hev
                rw [boolToU32_ne_zero] at hb4
                change byteEvalInstrs verticalEnv fb4 (if (u == v) = true then _ else _) _ = _ at hb4
                have huvB : (u == v) = true := beq_iff_eq.mpr huv
                rw [huvB] at hb4; simp only [↓reduceIte] at hb4
                obtain ⟨fb4, _, hb4⟩ := step_localGet hb4
                obtain ⟨hcb4, rfl⟩ := step_ret hb4
                rcases hcont4 with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, _, rfl⟩
                · cases hcb4.symm.trans h0
                · cases hcb4.symm.trans h0
                · cases hcb4.symm.trans h0
                · change [u] = [r] at hstk; cases hstk
                  refine ⟨hu, ?_, rfl, rfl⟩
                  rw [huv]
                  intro σ; simp [VLevel.eval]
              · cases hcb3.symm.trans h0
              · cases hcb3.symm.trans h0
              · cases hcb3.symm.trans h0
          · cases hcb2.symm.trans h0
          · cases hcb2.symm.trans h0
          · cases hcb2.symm.trans h0
      · cases hcb1.symm.trans h0
      · cases hcb1.symm.trans h0
      · cases hcb1.symm.trans h0
    · cases hcb0.symm.trans h0
    · cases hcb0.symm.trans h0
    · cases hcb0.symm.trans h0

/-- `$expr_mk_unary_cached` (func 63) L1 cache-hit soundness specialized to Sort (`tag=2`, `cache_base=0x35201800`, `cache_cap=256`). -/
theorem eval_expr_mk_unary_cached_sort_l1 {fuel : Nat} {m : ByteMem} {g : Nat → UInt32}
    {env : VEnv} {lctx : VLctx} (A : ArenaValid m g env lctx)
    {lvl fl : UInt32} (hlvl : lvl.toNat < 256) (hlvlV : A.lvlValid lvl)
    (hlive : (m.read32 (sortL1Addr lvl) == 1 || m.read32 (sortL1Addr lvl) == (g 14 <<< 1)) = true)
    {c : Control} {st' : ByteState} {missBranch tail : List Instr}
    (h : byteEvalInstrs verticalEnv fuel
          ([.localGet 1, .localGet 5, .i32LtU,
            .ifElse .empty
              ([.localGet 4, .localGet 1, .i32Const 3, .i32Shl, .i32Add, .localSet 7,
                .globalGet 14, .i32Const 1, .i32Shl, .localSet 8,
                .localGet 7, .i32Load 2 0, .localSet 9,
                .localGet 9, .i32Const 1, .i32Eq,
                .localGet 9, .localGet 8, .i32Eq, .i32Or,
                .ifElse .empty [.localGet 7, .i32Load 2 4, .ret] []] ++ missBranch)
              []] ++ tail)
          { locals := initLocals [2, lvl, 0, fl, 0x35201800, 256], globals := g, mem := m, stack := [] } = .ok c st') :
    c = .ret ∧ st'.globals = g ∧ st'.mem = m ∧
    ∃ r : UInt32, st'.stack = [r] ∧ A.exprValid r ∧ A.denoteExpr r = .sort (A.denoteLevel lvl) := by
  simp only [List.cons_append, List.nil_append] at h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  have hl1 : initLocals [2, lvl, 0, fl, 0x35201800, 256] 1 = lvl := rfl
  have hl4 : initLocals [2, lvl, 0, fl, 0x35201800, 256] 4 = 0x35201800 := rfl
  have hl5 : initLocals [2, lvl, 0, fl, 0x35201800, 256] 5 = 256 := rfl
  rw [hl1, hl5] at h
  obtain ⟨fuel, _, h⟩ := step_i32LtU h
  obtain ⟨fb0, fuel, cb0, st0, _, _, hb0, hcont0⟩ := step_ifElse h
  rw [boolToU32_ne_zero] at hb0
  have hlt256 : decide (lvl < 256) = true := by
    rw [decide_eq_true_iff]; show lvl.toNat < (256 : UInt32).toNat; exact hlvl
  rw [hlt256] at hb0; simp only [↓reduceIte] at hb0
  obtain ⟨fb0, _, hb0⟩ := step_localGet hb0; rw [hl4] at hb0
  obtain ⟨fb0, _, hb0⟩ := step_localGet hb0; rw [hl1] at hb0
  obtain ⟨fb0, _, hb0⟩ := step_i32Const hb0
  obtain ⟨fb0, _, hb0⟩ := step_i32Shl hb0
  obtain ⟨fb0, _, hb0⟩ := step_i32Add hb0
  have h3 : (3 &&& 31 : UInt32) = 3 := rfl
  rw [h3] at hb0
  obtain ⟨fb0, _, hb0⟩ := step_localSet hb0
  obtain ⟨fb0, _, hb0⟩ := step_globalGet hb0
  obtain ⟨fb0, _, hb0⟩ := step_i32Const hb0
  obtain ⟨fb0, _, hb0⟩ := step_i32Shl hb0
  have h1 : (1 &&& 31 : UInt32) = 1 := rfl
  rw [h1] at hb0
  obtain ⟨fb0, _, hb0⟩ := step_localSet hb0
  obtain ⟨fb0, _, hb0⟩ := step_localGet hb0
  obtain ⟨fb0, _, hb0⟩ := step_i32Load0 hb0
  obtain ⟨fb0, _, hb0⟩ := step_localSet hb0
  let saddr := sortL1Addr lvl
  let cep := m.read32 saddr
  let loc9 := setAt (setAt (setAt (initLocals [2, lvl, 0, fl, 0x35201800, 256]) 7 saddr) 8 (g 14 <<< 1)) 9 cep
  have hl9_7 : loc9 7 = saddr := rfl
  have hl9_8 : loc9 8 = g 14 <<< 1 := rfl
  have hl9_9 : loc9 9 = cep := rfl
  obtain ⟨fb0, _, hb0⟩ := step_localGet hb0
  change byteEvalInstrs verticalEnv fb0 _ ⟨loc9, g, m, loc9 9 :: []⟩ = _ at hb0
  rw [hl9_9] at hb0
  obtain ⟨fb0, _, hb0⟩ := step_i32Const hb0
  obtain ⟨fb0, _, hb0⟩ := step_i32Eq hb0
  obtain ⟨fb0, _, hb0⟩ := step_localGet hb0; rw [hl9_9] at hb0
  obtain ⟨fb0, _, hb0⟩ := step_localGet hb0; rw [hl9_8] at hb0
  obtain ⟨fb0, _, hb0⟩ := step_i32Eq hb0
  obtain ⟨fb0, _, hb0⟩ := step_i32Or hb0
  obtain ⟨fb1, fb0, cb1, st1, _, _, hb1, hcont1⟩ := step_ifElse hb0
  have horTrue : ((boolToU32 (cep == 1) ||| boolToU32 (cep == (g 14 <<< 1))) != 0) = true := by
    cases h1b : (cep == 1) <;> cases h2b : (cep == (g 14 <<< 1))
    · change (cep == 1 || cep == (g 14 <<< 1)) = true at hlive
      rw [h1b, h2b] at hlive; cases hlive
    · rfl
    · rfl
    · rfl
  rw [if_pos horTrue] at hb1
  obtain ⟨fb1, _, hb1⟩ := step_localGet hb1; rw [hl9_7] at hb1
  obtain ⟨fb1, ea, _, hea, hb1⟩ := step_i32Load hb1
  have hea4 : ea = saddr + 4 := by
    unfold effectiveAddr at hea
    have h4n : (4 : UInt32).toNat = 4 := rfl
    have hlt : saddr.toNat + 4 < 2 ^ 32 := by
      unfold saddr sortL1Addr
      rw [UInt32.toNat_add, UInt32.toNat_shiftLeft]
      have h3m : (3 : UInt32).toNat % 32 = 3 := by decide
      rw [h3m]; simp only [Nat.shiftLeft_eq]
      have hbase : (0x35201800 : UInt32).toNat = 0x35201800 := rfl
      rw [hbase, Nat.mod_eq_of_lt (by omega)]; omega
    rw [if_pos (by omega)] at hea; cases hea
    exact UInt32.add_comm 4 saddr
  subst hea4
  obtain ⟨hcb1, rfl⟩ := step_ret hb1
  rcases hcont1 with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, rfl, rfl⟩
  · cases hcb1.symm.trans h0
  · cases hcb1.symm.trans h0
  · cases hcb1.symm.trans h0
  · rcases hcont0 with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, rfl, rfl⟩
    · cases h0
    · cases h0
    · cases h0
    · have ⟨hv, hd⟩ := A.sort_l1_sound lvl hlvl hlvlV hlive
      exact ⟨rfl, rfl, rfl, m.read32 (sortL1Addr lvl + 4), rfl, hv, hd⟩

/-- `$expr_mk_sort` (func 66 → `$expr_mk_unary_cached` func 63) L1 cache-hit soundness:
    when `lvl.toNat < 256`, `A.lvlValid lvl`, and the L1 Sort cache entry is live
    (`cep == 1 || cep == (g 14 <<< 1)`), `$expr_mk_sort` returns `[r]` with
    `A.exprValid r`, `A.denoteExpr r = .sort (A.denoteLevel lvl)`, and unchanged `g, m`! -/
theorem eval_expr_mk_sort_l1 {fuel : Nat} {m : ByteMem} {g : Nat → UInt32}
    {env : VEnv} {lctx : VLctx} (A : ArenaValid m g env lctx)
    {lvl : UInt32} (hlvl : lvl.toNat < 256) (hlvlV : A.lvlValid lvl)
    (hlive : (m.read32 (sortL1Addr lvl) == 1 || m.read32 (sortL1Addr lvl) == (g 14 <<< 1)) = true)
    {c : Control} {st' : ByteState}
    (h : byteEvalInstrs verticalEnv fuel exprMkSortInstrs
          { locals := initLocals [lvl], globals := g, mem := m, stack := [] } = .ok c st') :
    c = .normal ∧ st'.globals = g ∧ st'.mem = m ∧
    ∃ r : UInt32, st'.stack = [r] ∧ A.exprValid r ∧ A.denoteExpr r = .sort (A.denoteLevel lvl) := by
  unfold exprMkSortInstrs at h
  have hl0 : initLocals [lvl] 0 = lvl := rfl
  obtain ⟨fuel, _, h⟩ := step_i32Const h
  obtain ⟨fuel, _, h⟩ := step_localGet h; rw [hl0] at h
  obtain ⟨fuel, _, h⟩ := step_i32Const h
  obtain ⟨fuel, _, h⟩ := step_localGet h; rw [hl0] at h
  obtain ⟨fuel, ea, _, hea, h⟩ := step_i32Load8U h
  obtain ⟨fuel, _, h⟩ := step_i32Const h
  obtain ⟨fuel, _, h⟩ := step_i32Shl h
  obtain ⟨fuel, _, h⟩ := step_i32Const h
  obtain ⟨fuel, _, h⟩ := step_i32Const h
  obtain ⟨miss, tail, hdec63⟩ := decode_expr_mk_unary_cached_l1_struct
  obtain ⟨_, fuel, _, _, _, _, _, _, _, hpop, _, hev63, htake63, h⟩ :=
    step_call (show verticalEnv 63 = some _ from rfl) hdec63 h
  simp only [popArgs] at hpop; cases hpop
  obtain ⟨_, hg63, hm63, r, hr, hv, hd⟩ := eval_expr_mk_unary_cached_sort_l1 A hlvl hlvlV hlive hev63
  rw [hr] at htake63; simp only [takeResults] at htake63; cases htake63
  rw [hg63, hm63] at h; simp only [List.cons_append, List.nil_append] at h
  obtain ⟨hc, rfl⟩ := step_nil h
  exact ⟨hc, rfl, rfl, r, rfl, hv, hd⟩

/-- Top-level `byteExecRaw` soundness for `$expr_mk_sort` (func 66) on L1 cache hits. -/
theorem expr_mk_sort_l1_sound {fuel : Nat} {m m' : ByteMem} {g g' : Nat → UInt32}
    {env : VEnv} {lctx : VLctx} (A : ArenaValid m g env lctx)
    {lvl r : UInt32} (hlvl : lvl.toNat < 256) (hlvlV : A.lvlValid lvl)
    (hlive : (m.read32 (sortL1Addr lvl) == 1 || m.read32 (sortL1Addr lvl) == (g 14 <<< 1)) = true)
    (h : byteExecRaw verticalEnv fuel rawBody_expr_mk_sort [lvl] g m = some ([r], g', m')) :
    A.exprValid r ∧ A.denoteExpr r = .sort (A.denoteLevel lvl) ∧ g' = g ∧ m' = m := by
  obtain ⟨c, st', _, hev, hstk, rfl, rfl⟩ := byteExecRaw_inv decode_expr_mk_sort h
  obtain ⟨_, hg, hm, r', hr', hv, hd⟩ := eval_expr_mk_sort_l1 A hlvl hlvlV hlive hev
  rw [hr'] at hstk; cases hstk
  exact ⟨hv, hd, hg, hm⟩

end Proofs.VerticalMid
