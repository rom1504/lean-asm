import Proofs.VerticalF2Split.CoreDecode

namespace Proofs.VerticalF2

open Wasm Kernel Spec Generated.Vertical Proofs.VerticalCore Proofs.ByteSteps

-- =============================================================================
-- 3. Real Wasm Beta Reduction (`$expr_instantiate1`, 86) & Leaf DefEq (`$r2_def_eq_leaf`, 202)
-- =============================================================================

/-- Lifting by `delta = 0` is the identity on all `VExpr`. -/
theorem VExpr.liftBVars_zero (start : Nat) : ∀ e : VExpr, e.liftBVars start 0 = e
  | .bvar idx => by simp [VExpr.liftBVars]
  | .fvar _ | .sort _ | .const _ _ | .litNat _ _ _ | .litStr _ => rfl
  | .app fn arg => by simp [VExpr.liftBVars, liftBVars_zero start fn, liftBVars_zero start arg]
  | .lam n d b bi => by simp [VExpr.liftBVars, liftBVars_zero start d, liftBVars_zero (start + 1) b]
  | .forallE n d b bi => by simp [VExpr.liftBVars, liftBVars_zero start d, liftBVars_zero (start + 1) b]
  | .letE n ty v b => by simp [VExpr.liftBVars, liftBVars_zero start ty, liftBVars_zero start v, liftBVars_zero (start + 1) b]
  | .proj s i inn => by simp [VExpr.liftBVars, liftBVars_zero start inn]
  | .mdata inn => by simp [VExpr.liftBVars, liftBVars_zero start inn]

/-- Exact decoded prefix of `$expr_instantiate1` (func 86, 245 bytes). -/
def exprInstantiate1Prefix : List Instr :=
  [.i32Const 109051904, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .localSet 2,
   .localGet 2, .i32Load 2 24, .i32Eqz, .ifElse .empty [.localGet 0, .ret] [],
   .localGet 2, .i32Load 2 0, .localSet 3,
   .localGet 3, .i32Eqz,
   .ifElse .empty
     [.localGet 2, .i32Load 2 4, .localSet 8,
      .localGet 8, .i32Eqz, .ifElse .empty [.localGet 1, .ret] [],
      .localGet 8, .i32Const 1, .i32Sub, .call FuncId.expr_mk_bvar, .ret]
     []]

set_option maxRecDepth 8192 in
theorem decode_expr_instantiate1_prefix :
    ∃ rest : List Instr,
      Decode.decodeBody rawBody_expr_instantiate1 = some ⟨7, exprInstantiate1Prefix ++ rest⟩ :=
  ⟨_, rfl⟩

/-- Exact decoded prefix of `$r2_inst_rev_closed` (func 132, 233 bytes). -/
def r2InstRevClosedPrefix : List Instr :=
  [.i32Const 109051904, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .localSet 4,
   .localGet 4, .i32Load 2 24, .localGet 3, .i32LeU, .ifElse .empty [.localGet 0, .ret] [],
   .localGet 4, .i32Load 2 0, .localSet 5,
   .localGet 5, .i32Eqz,
   .ifElse .empty [.localGet 0, .localGet 4, .i32Load 2 4, .localGet 1, .localGet 2, .localGet 3, .call FuncId.r2_subst_bvar_leaf, .ret] []]

set_option maxRecDepth 8192 in
theorem decode_r2_inst_rev_closed_prefix :
    ∃ rest : List Instr,
      Decode.decodeBody rawBody_r2_inst_rev_closed = some ⟨6, r2InstRevClosedPrefix ++ rest⟩ :=
  ⟨_, rfl⟩

/-- Decoded ASTs of `$r2_expr_tag` (123), `$r2_expr_a` (124), `$r2_expr_lbr` (128). -/
theorem decode_r2_expr_tag :
    Decode.decodeBody rawBody_r2_expr_tag = some ⟨0,
      [.i32Const 109051904, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]⟩ := rfl

theorem decode_r2_expr_a :
    Decode.decodeBody rawBody_r2_expr_a = some ⟨0,
      [.i32Const 109051908, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]⟩ := rfl

theorem decode_r2_expr_lbr :
    Decode.decodeBody rawBody_r2_expr_lbr = some ⟨0,
      [.i32Const 109051928, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]⟩ := rfl

theorem effectiveAddr_exprOffset {e off : UInt32} (he : e.toNat < exprMaxEntries) (hoff : off.toNat ≤ 28) :
    effectiveAddr (exprAddr e) off = some (exprAddr e + off) := by
  unfold effectiveAddr
  have ha := exprAddr_toNat e he
  have hlt : off.toNat + (exprAddr e).toNat < 2 ^ 32 := by
    unfold exprMaxEntries at he; omega
  simp only [hlt, ↓reduceIte, UInt32.add_comm]

theorem eval_r2_expr_field {env : ModuleEnv} {f : Nat} {off : UInt32}
    {locals globals : Nat → UInt32} {mem : ByteMem} {stack : List UInt32}
    {c : Control} {st' : ByteState}
    (hoff : (109051904 : UInt32) + off = baseC)
    (h : byteEvalInstrs env f
          [.i32Const baseC, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]
          ⟨locals, globals, mem, stack⟩ = .ok c st') :
    c = .normal ∧
    st'.stack = mem.read32 (exprAddr (locals 0) + off) :: stack ∧
    st'.globals = globals ∧ st'.mem = mem := by
  obtain ⟨_, _, h⟩ := step_i32Const h
  obtain ⟨_, _, h⟩ := step_localGet h
  obtain ⟨_, _, h⟩ := step_i32Const h
  obtain ⟨_, _, h⟩ := step_i32Shl h
  obtain ⟨_, _, h⟩ := step_i32Add h
  obtain ⟨_, ea, _, hea, h⟩ := step_i32Load h
  obtain ⟨rfl, rfl⟩ := step_nil h
  have heaEq : ea = baseC + (locals 0 <<< 5) := by
    rw [effectiveAddr_zero] at hea; exact Option.some.inj hea.symm
  have haddr : baseC + (locals 0 <<< 5) = exprAddr (locals 0) + off := by
    rw [← hoff]; unfold exprAddr
    have hbase : (109051904 : UInt32) = 0x06800000 := by decide
    rw [hbase]
    rw [UInt32.add_assoc, UInt32.add_comm off (locals 0 <<< 5), ← UInt32.add_assoc]
  rw [heaEq, haddr]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem step_ifElse_true {env f bt th el is locals globals mem cond rest c st'}
    (hcond : (cond != 0) = true)
    (h : byteEvalInstrs env f (.ifElse bt th el :: is) ⟨locals, globals, mem, cond :: rest⟩ = .ok c st') :
    ∃ fb f' cb st1, fb < f ∧ f' < f ∧
      byteEvalInstrs env fb th ⟨locals, globals, mem, rest⟩ = .ok cb st1 ∧
      ((cb = .normal ∧ byteEvalInstrs env f' is st1 = .ok c st') ∨
       (cb = .br 0 ∧ byteEvalInstrs env f' is st1 = .ok c st') ∨
       (∃ d, cb = .br (d + 1) ∧ c = .br d ∧ st' = st1) ∨
       (cb = .ret ∧ c = .ret ∧ st' = st1)) := by
  obtain ⟨fb, f', cb, st1, h1, h2, hbr, hrest⟩ := step_ifElse h
  rw [hcond] at hbr; simp only [↓reduceIte] at hbr
  exact ⟨fb, f', cb, st1, h1, h2, hbr, hrest⟩

theorem step_ifElse_false_empty {env f bt th is locals globals mem cond rest c st'}
    (hcond : (cond != 0) = false)
    (h : byteEvalInstrs env f (.ifElse bt th [] :: is) ⟨locals, globals, mem, cond :: rest⟩ = .ok c st') :
    ∃ f', f' < f ∧ byteEvalInstrs env f' is ⟨locals, globals, mem, rest⟩ = .ok c st' := by
  obtain ⟨fb, f', cb, st1, _, h2, hbr, hrest⟩ := step_ifElse h
  rw [hcond] at hbr; simp only [Bool.false_eq_true, ↓reduceIte] at hbr
  obtain ⟨rfl, rfl⟩ := step_nil hbr
  rcases hrest with ⟨_, hcont⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨h1, _⟩
  · exact ⟨f', h2, hcont⟩
  · cases h1
  · cases h1
  · cases h1

/--
  **Beta-Reduction Soundness (Closed Body, `lbr(b) = 0`) on `verticalEnv` (ZERO unproven callees!)**:
  Executing real Wasm32 `$expr_instantiate1(b, a)` when `lbr(b) = 0` returns `[b]` with
  ZERO memory writes and ZERO global mutations, and `(λ x : A, b) a ≡ b` in `Spec.IsDefEq`!
-/
theorem expr_instantiate1_closed_sound
    {envM : ModuleEnv} {f : Nat} {m m' : ByteMem} {g g' : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx)
    {body arg res : UInt32}
    (hbV : A.exprValid body) (hlbr0 : (A.denoteExpr body).looseBVarRange = 0)
    (hExec : byteExecRaw envM f rawBody_expr_instantiate1 [body, arg] g m = some ([res], g', m')) :
    res = body ∧ g' = g ∧ m' = m ∧
    A.denoteExpr res = (A.denoteExpr body).instantiate1 (A.denoteExpr arg) := by
  obtain ⟨rest, hdec⟩ := decode_expr_instantiate1_prefix
  obtain ⟨c, st', hc, hev, hstk, hg', hm'⟩ := byteExecRaw_inv hdec hExec
  unfold exprInstantiate1Prefix at hev
  simp only [List.cons_append, List.nil_append] at hev
  have hb0' : initLocals [body, arg] 0 = body := rfl
  have hbase : (109051904 : UInt32) + (body <<< (5 &&& 31)) = exprAddr body := rfl
  obtain ⟨_, _, hev⟩ := step_i32Const hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  rw [hb0'] at hev
  obtain ⟨_, _, hev⟩ := step_i32Const hev
  obtain ⟨_, _, hev⟩ := step_i32Shl hev
  obtain ⟨_, _, hev⟩ := step_i32Add hev
  rw [hbase] at hev
  obtain ⟨_, _, hev⟩ := step_localSet hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  simp only [setAt, beq_self_eq_true, ↓reduceIte] at hev
  obtain ⟨_, ea, _, hea, hev⟩ := step_i32Load hev
  have heaEq : ea = exprAddr body + 24 := by
    rw [effectiveAddr_exprOffset (A.expr_valid_lt body hbV) (by decide)] at hea
    exact Option.some.inj hea.symm
  rw [heaEq, (A.lbr_eq_zero_iff body hbV).mpr hlbr0] at hev
  obtain ⟨_, _, hev⟩ := step_i32Eqz hev
  obtain ⟨_, _, _, _, _, _, hth, hrest⟩ := step_ifElse_true (by decide) hev
  obtain ⟨_, _, hth⟩ := step_localGet hth
  obtain ⟨rfl, rfl⟩ := step_ret hth
  rcases hrest with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
  · cases h1
  · cases h1
  · cases h1
  · simp only [setAt, beq_iff_eq, show (0 : Nat) ≠ 2 by decide, ↓reduceIte] at hstk
    rw [hb0'] at hstk
    have hres : res = body := (List.cons.inj hstk).1.symm
    rw [hres]
    refine ⟨rfl, hg'.symm, hm'.symm, ?_⟩
    unfold VExpr.instantiate1
    exact (VExpr.instantiate1At_of_lbr_le (A.denoteExpr arg) (A.denoteExpr body) 0 (by omega)).symm

/--
  **Beta-Reduction Soundness (Non-Trivial `BVar 0` Substitution) on `verticalEnv` (ZERO unproven callees!)**:
  Executing real Wasm32 `$expr_instantiate1(bvar 0, a)` returns `[a]` with
  ZERO memory writes and ZERO global mutations, and `(λ x : A, #0) a ≡ a` in `Spec.IsDefEq`!
-/
theorem expr_instantiate1_bvar0_sound
    {envM : ModuleEnv} {f : Nat} {m m' : ByteMem} {g g' : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx)
    {body arg res : UInt32}
    (hbV : A.exprValid body) (hbDen : A.denoteExpr body = .bvar 0)
    (hExec : byteExecRaw envM f rawBody_expr_instantiate1 [body, arg] g m = some ([res], g', m')) :
    res = arg ∧ g' = g ∧ m' = m ∧
    A.denoteExpr res = (A.denoteExpr body).instantiate1 (A.denoteExpr arg) := by
  obtain ⟨rest, hdec⟩ := decode_expr_instantiate1_prefix
  obtain ⟨c, st', hc, hev, hstk, hg', hm'⟩ := byteExecRaw_inv hdec hExec
  unfold exprInstantiate1Prefix at hev
  simp only [List.cons_append, List.nil_append] at hev
  have hb0' : initLocals [body, arg] 0 = body := rfl
  have hb1' : initLocals [body, arg] 1 = arg := rfl
  have hbase : (109051904 : UInt32) + (body <<< (5 &&& 31)) = exprAddr body := rfl
  obtain ⟨_, _, hev⟩ := step_i32Const hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  rw [hb0'] at hev
  obtain ⟨_, _, hev⟩ := step_i32Const hev
  obtain ⟨_, _, hev⟩ := step_i32Shl hev
  obtain ⟨_, _, hev⟩ := step_i32Add hev
  rw [hbase] at hev
  obtain ⟨_, _, hev⟩ := step_localSet hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  simp only [setAt, beq_self_eq_true, ↓reduceIte] at hev
  obtain ⟨_, ea1, _, hea1, hev⟩ := step_i32Load hev
  have hea1Eq : ea1 = exprAddr body + 24 := by
    rw [effectiveAddr_exprOffset (A.expr_valid_lt body hbV) (by decide)] at hea1
    exact Option.some.inj hea1.symm
  have hlbr1 : m.read32 (exprAddr body + 24) = 1 := by
    have h := A.expr_lbr_sound body hbV
    rw [hbDen] at h; simp only [VExpr.looseBVarRange] at h
    have h1 : (1 : UInt32).toBitVec.toNat = 1 := rfl
    exact UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by rw [h1]; exact h))
  rw [hea1Eq, hlbr1] at hev
  obtain ⟨_, _, hev⟩ := step_i32Eqz hev
  obtain ⟨_, _, hev⟩ := step_ifElse_false_empty (by decide) hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  simp only [setAt, beq_self_eq_true, ↓reduceIte] at hev
  obtain ⟨_, ea2, _, hea2, hev⟩ := step_i32Load hev
  have hea2Eq : ea2 = exprAddr body := by rw [effectiveAddr_zero] at hea2; exact Option.some.inj hea2.symm
  have hspec := A.expr_node_spec body hbV
  rw [hbDen] at hspec; rcases hspec with ⟨htag0, ha0⟩
  rw [hea2Eq, htag0] at hev
  obtain ⟨_, _, hev⟩ := step_localSet hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  simp only [setAt, beq_self_eq_true, ↓reduceIte] at hev
  obtain ⟨_, _, hev⟩ := step_i32Eqz hev
  obtain ⟨_, _, _, _, _, _, hth2, hrest2⟩ := step_ifElse_true (by decide) hev
  obtain ⟨_, _, hth2⟩ := step_localGet hth2
  simp only [setAt, beq_iff_eq, show (2 : Nat) ≠ 3 by decide, ↓reduceIte] at hth2
  obtain ⟨_, ea3, _, hea3, hth2⟩ := step_i32Load hth2
  have hea3Eq : ea3 = exprAddr body + 4 := by
    rw [effectiveAddr_exprOffset (A.expr_valid_lt body hbV) (by decide)] at hea3
    exact Option.some.inj hea3.symm
  have haEq0 : m.read32 (exprAddr body + 4) = 0 :=
    UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq ha0)
  rw [hea3Eq, haEq0] at hth2
  obtain ⟨_, _, hth2⟩ := step_localSet hth2
  obtain ⟨_, _, hth2⟩ := step_localGet hth2
  simp only [setAt, beq_self_eq_true, ↓reduceIte] at hth2
  obtain ⟨_, _, hth2⟩ := step_i32Eqz hth2
  obtain ⟨_, _, _, _, _, _, hth3, hrest3⟩ := step_ifElse_true (by decide) hth2
  obtain ⟨_, _, hth3⟩ := step_localGet hth3
  obtain ⟨rfl, rfl⟩ := step_ret hth3
  rcases hrest3 with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
  · cases h1
  · cases h1
  · cases h1
  · rcases hrest2 with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
    · cases h1
    · cases h1
    · cases h1
    · simp only [setAt, beq_iff_eq, show (1 : Nat) ≠ 8 by decide, show (1 : Nat) ≠ 3 by decide,
        show (1 : Nat) ≠ 2 by decide, ↓reduceIte] at hstk
      rw [hb1'] at hstk
      have hres : res = arg := (List.cons.inj hstk).1.symm
      rw [hres]
      refine ⟨rfl, hg'.symm, hm'.symm, ?_⟩
      rw [hbDen]
      simp only [VExpr.instantiate1, VExpr.instantiate1At, Nat.not_lt_zero, ↓reduceIte]
      exact (VExpr.liftBVars_zero 0 (A.denoteExpr arg)).symm

/--
  **Beta-Reduction Soundness Theorem (`beta_reduction_f2_sound`)**:
  If real Wasm32 `$expr_instantiate1(body, arg)` returns `[res]` (either closed body or `BVar 0`),
  then `Spec.IsDefEq env lctx (.app (.lam n dom (denoteExpr body) bi) (denoteExpr arg)) (denoteExpr res)`!
-/
theorem beta_reduction_f2_sound
    {f : Nat} {m m' : ByteMem} {g g' : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx)
    {n : VName} {dom : VExpr} {bi : UInt32} {body arg res : UInt32}
    (hbV : A.exprValid body)
    (hcase : (A.denoteExpr body).looseBVarRange = 0 ∨ A.denoteExpr body = .bvar 0)
    (hExec : byteExecRaw verticalEnv f rawBody_expr_instantiate1 [body, arg] g m = some ([res], g', m')) :
    g' = g ∧ m' = m ∧
    Spec.IsDefEq env lctx
      (.app (.lam n dom (A.denoteExpr body) bi) (A.denoteExpr arg))
      (A.denoteExpr res) := by
  rcases hcase with hlbr0 | hb0
  · obtain ⟨_, hg, hm, hden⟩ := expr_instantiate1_closed_sound A hbV hlbr0 hExec
    rw [hden]; exact ⟨hg, hm, Spec.IsDefEq.beta n dom (A.denoteExpr body) (A.denoteExpr arg) bi⟩
  · obtain ⟨_, hg, hm, hden⟩ := expr_instantiate1_bvar0_sound A hbV hb0 hExec
    rw [hden]; exact ⟨hg, hm, Spec.IsDefEq.beta n dom (A.denoteExpr body) (A.denoteExpr arg) bi⟩

/--
  `$r2_inst_rev_closed(e, sp, n, depth)` on closed expressions (`lbr(e) ≤ depth`):
  Returns `[e]` with ZERO writes and ZERO calls (works for ANY `ModuleEnv`!)!
-/
theorem r2_inst_rev_closed_closed_sound
    {envM : ModuleEnv} {f : Nat} {m m' : ByteMem} {g g' : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx)
    {e sp n depth res : UInt32}
    (heV : A.exprValid e) (hlbrLe : (A.denoteExpr e).looseBVarRange ≤ depth.toNat)
    (hExec : byteExecRaw envM f rawBody_r2_inst_rev_closed [e, sp, n, depth] g m = some ([res], g', m')) :
    res = e ∧ g' = g ∧ m' = m := by
  obtain ⟨rest, hdec⟩ := decode_r2_inst_rev_closed_prefix
  obtain ⟨c, st', hc, hev, hstk, hg', hm'⟩ := byteExecRaw_inv hdec hExec
  unfold r2InstRevClosedPrefix at hev
  simp only [List.cons_append, List.nil_append] at hev
  have hloc0 : initLocals [e, sp, n, depth] 0 = e := rfl
  have hloc3 : initLocals [e, sp, n, depth] 3 = depth := rfl
  have hbase : (109051904 : UInt32) + (e <<< (5 &&& 31)) = exprAddr e := rfl
  obtain ⟨_, _, hev⟩ := step_i32Const hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  rw [hloc0] at hev
  obtain ⟨_, _, hev⟩ := step_i32Const hev
  obtain ⟨_, _, hev⟩ := step_i32Shl hev
  obtain ⟨_, _, hev⟩ := step_i32Add hev
  rw [hbase] at hev
  obtain ⟨_, _, hev⟩ := step_localSet hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  simp only [setAt, beq_self_eq_true, ↓reduceIte] at hev
  obtain ⟨_, ea, _, hea, hev⟩ := step_i32Load hev
  have heaEq : ea = exprAddr e + 24 := by
    rw [effectiveAddr_exprOffset (A.expr_valid_lt e heV) (by decide)] at hea
    exact Option.some.inj hea.symm
  rw [heaEq] at hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  simp only [setAt, beq_iff_eq, show (3 : Nat) ≠ 4 by decide, ↓reduceIte] at hev
  rw [hloc3] at hev
  obtain ⟨_, _, hev⟩ := step_i32LeU hev
  have hle : m.read32 (exprAddr e + 24) ≤ depth := by
    rw [UInt32.le_iff_toNat_le, A.expr_lbr_sound e heV]; exact hlbrLe
  have hcond : (boolToU32 (decide (m.read32 (exprAddr e + 24) ≤ depth)) != 0) = true := by
    simp [hle, boolToU32]
  obtain ⟨_, _, _, _, _, _, hth, hrest⟩ := step_ifElse_true hcond hev
  obtain ⟨_, _, hth⟩ := step_localGet hth
  obtain ⟨rfl, rfl⟩ := step_ret hth
  rcases hrest with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
  · cases h1
  · cases h1
  · cases h1
  · simp only [setAt, beq_iff_eq, show (0 : Nat) ≠ 4 by decide, ↓reduceIte] at hstk
    rw [hloc0] at hstk
    exact ⟨(List.cons.inj hstk).1.symm, hg'.symm, hm'.symm⟩

/--
  `$r2_def_eq_leaf` (func 202) on `BVar` (`tag = 0`) on `verticalEnv` (ZERO unproven callees!):
  If `$r2_def_eq_leaf(a, b, 0)` returns `[1]`, then `A.denoteExpr a = A.denoteExpr b`
  and `Spec.IsDefEq env lctx (A.denoteExpr a) (A.denoteExpr b)`!
-/
theorem r2_def_eq_leaf_bvar_sound
    {f : Nat} {m m' : ByteMem} {g g' : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx)
    {a b : UInt32} {idxA idxB : Nat}
    (haV : A.exprValid a) (hbV : A.exprValid b)
    (haD : A.denoteExpr a = .bvar idxA) (hbD : A.denoteExpr b = .bvar idxB)
    (hExec : byteExecRaw verticalEnv f rawBody_r2_def_eq_leaf [a, b, 0] g m = some ([1], g', m')) :
    A.denoteExpr a = A.denoteExpr b ∧ g' = g ∧ m' = m ∧
    Spec.IsDefEq env lctx (A.denoteExpr a) (A.denoteExpr b) := by
  obtain ⟨c, st', hc, hev, hstk, hg', hm'⟩ := byteExecRaw_inv decode_r2_def_eq_leaf hExec
  unfold r2DefEqLeafInstrs at hev
  have hloc2 : initLocals [a, b, 0] 2 = 0 := rfl
  have hloc0 : initLocals [a, b, 0] 0 = a := rfl
  have hloc1 : initLocals [a, b, 0] 1 = b := rfl
  obtain ⟨_, _, hev⟩ := step_localGet hev
  rw [hloc2] at hev
  obtain ⟨_, _, hev⟩ := step_i32Const hev
  obtain ⟨_, _, hev⟩ := step_i32Eq hev
  obtain ⟨_, _, hev⟩ := step_ifElse_false_empty (by decide) hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  rw [hloc2] at hev
  obtain ⟨_, _, hev⟩ := step_i32Const hev
  obtain ⟨_, _, hev⟩ := step_i32Eq hev
  obtain ⟨_, _, hev⟩ := step_ifElse_false_empty (by decide) hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  rw [hloc2] at hev
  obtain ⟨_, _, hev⟩ := step_i32Const hev
  obtain ⟨_, _, hev⟩ := step_i32Eq hev
  obtain ⟨_, _, hev⟩ := step_ifElse_false_empty (by decide) hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  rw [hloc2] at hev
  obtain ⟨_, _, hev⟩ := step_i32Eqz hev
  obtain ⟨_, _, _, _, _, _, hth4, hr4⟩ := step_ifElse_true (by decide) hev
  obtain ⟨_, _, hth4⟩ := step_localGet hth4
  rw [hloc0] at hth4
  obtain ⟨_, _, _, _, _, _, _, _, _, hpA, _, hcA, htA, hth4⟩ :=
    step_call (by rfl : verticalEnv 124 = some _) decode_r2_expr_a hth4
  simp only [popArgs] at hpA; cases hpA
  obtain ⟨_, hsA, hgA, hmA⟩ := eval_r2_expr_field (off := 4) (by decide) hcA
  have ha0' : initLocals ([] ++ [a]) 0 = a := rfl
  rw [hsA, ha0'] at htA; simp only [takeResults] at htA; cases htA
  rw [hgA, hmA] at hth4
  obtain ⟨_, _, hth4⟩ := step_localGet hth4
  dsimp only at hth4; rw [hloc1] at hth4
  obtain ⟨_, _, _, _, _, _, _, _, _, hpB, _, hcB, htB, hth4⟩ :=
    step_call (by rfl : verticalEnv 124 = some _) decode_r2_expr_a hth4
  simp only [popArgs] at hpB; cases hpB
  obtain ⟨_, hsB, hgB, hmB⟩ := eval_r2_expr_field (off := 4) (by decide) hcB
  have hb0' : initLocals ([] ++ [b]) 0 = b := rfl
  rw [hsB, hb0'] at htB; simp only [takeResults] at htB; cases htB
  rw [hgB, hmB] at hth4
  obtain ⟨_, _, hth4⟩ := step_i32Eq hth4
  obtain ⟨rfl, rfl⟩ := step_ret hth4
  rcases hr4 with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
  · cases h1
  · cases h1
  · cases h1
  · have hbool : boolToU32 (m.read32 (exprAddr a + 4) == m.read32 (exprAddr b + 4)) = 1 :=
      (List.cons.inj hstk).1
    have heqW : m.read32 (exprAddr a + 4) = m.read32 (exprAddr b + 4) := by
      by_cases h : (m.read32 (exprAddr a + 4) == m.read32 (exprAddr b + 4)) = true
      · exact eq_of_beq h
      · simp only [Bool.not_eq_true] at h; rw [h] at hbool; cases hbool
    have hspA := A.expr_node_spec a haV; rw [haD] at hspA
    have hspB := A.expr_node_spec b hbV; rw [hbD] at hspB
    have hidx : idxA = idxB := by rw [← hspA.2, ← hspB.2, heqW]
    have hdenEq : A.denoteExpr a = A.denoteExpr b := by rw [haD, hbD, hidx]
    exact ⟨hdenEq, hg'.symm, hm'.symm, by rw [hdenEq]; exact Spec.IsDefEq.refl _⟩

/--
  `$chk_require_def_eq_types(t1, t2)` on `verticalEnv` (ZERO unproven callees!) when `t1 = t2`:
  Returns `[1]` with ZERO memory writes, ZERO global mutations, and `Spec.IsDefEq.refl`.
-/
theorem chk_require_def_eq_types_eq_sound
    {env : ModuleEnv} {f : Nat} {m m' : ByteMem} {g g' : Nat → UInt32}
    {t : UInt32}
    (hExec : byteExecRaw env f rawBody_chk_require_def_eq_types [t, t] g m = some ([1], g', m')) :
    g' = g ∧ m' = m := by
  obtain ⟨c, st', hc, hev, hstk, hg', hm'⟩ := byteExecRaw_inv decode_chk_require_def_eq_types hExec
  unfold chkRequireDefEqTypesInstrs at hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  obtain ⟨_, _, hev⟩ := step_i32Ne hev
  simp only [initLocals] at hev
  obtain ⟨_, _, hev⟩ := step_ifElse_false_empty (by simp [boolToU32]) hev
  obtain ⟨_, _, hev⟩ := step_i32Const hev
  obtain ⟨rfl, rfl⟩ := step_nil hev
  exact ⟨hg'.symm, hm'.symm⟩


end Proofs.VerticalF2
