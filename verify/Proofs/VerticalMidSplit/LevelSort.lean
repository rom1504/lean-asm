import Proofs.VerticalMidSplit.LevelIntern

namespace Proofs.VerticalMid

open Wasm Kernel Spec Generated.Vertical Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf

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
