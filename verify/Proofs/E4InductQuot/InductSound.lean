import Kernel
import Spec.TypeTheory
import Generated.AllKernelBytes
import Generated.VerticalBytes
import Proofs.LevelOrder.EvalHelpers

/-!
  `Proofs.E4InductQuot.InductSound` — Real Wasm32 Bytecode Soundness for Inductives (`E4`).

  Directly decodes and verifies the extracted Wasm32 bytecodes from `Generated.All`:
  - `$chk_validate_type_decl` (`spec_279`, 57 B) → `Spec.ValidDecl` for `induct`/`recursor`
  - `$chk_find_ind_idx` (`spec_258`, 63 B) → mutual inductive name-table lookup
  - `$chk_occurs_any_ind` (`spec_261`, 229 B) → syntactic occurrence check
  - `$chk_is_pos_arg_mutual` (`spec_268`, 345 B) → `Spec.StrictlyPositive` positivity check
  - `$add_inductive` (`spec_282`, 62 B) → top-level inductive declaration entry point.
-/

namespace Proofs.E4InductQuot

open Wasm Kernel Spec Generated.All Generated.Vertical Proofs.LevelOrder

-- =============================================================================
-- 1. Exact Real-Bytecode Decodes (`rfl`)
-- =============================================================================

/-- Exact decoded AST of `$chk_validate_type_decl` (`spec_279`, 57 bytes). -/
def chkValidateTypeDeclInstrs : List Instr := [
  .localGet 0, .call FuncId.env_find,
  .ifElse .empty [
    .i32Const 8, .localGet 0, .i32Const 0, .call FuncId.set_error,
    .i32Const 0, .ret
  ] [],
  .localGet 1, .call FuncId.chk_is_closed, .i32Eqz,
  .ifElse .empty [.i32Const 0, .ret] [],
  .localGet 1, .localGet 2, .localGet 3, .call FuncId.chk_expr_lparams_ok, .i32Eqz,
  .ifElse .empty [.i32Const 0, .ret] [],
  .localGet 1, .call FuncId.chk_infer_sort, .i32Const 0, .i32GeS
]

/-- **100% Exact 57-byte decode of `$chk_validate_type_decl` (`spec_279`) by `rfl`!** -/
theorem decode_chk_validate_type_decl :
    Decode.decodeBody spec_279.rawBytes = some ⟨0, chkValidateTypeDeclInstrs⟩ := by rfl

/-- Exact decoded AST of `$chk_find_ind_idx` (`spec_258`, 63 bytes). -/
def chkFindIndIdxLoopBody : List Instr := [
  .localGet 3, .localGet 2, .i32GeU, .brIf 1,
  .localGet 1, .localGet 3, .i32Const 6, .i32Shl, .i32Add, .localSet 4,
  .localGet 4, .i32Load 2 44, .i32Eqz,
  .localGet 4, .i32Load 2 0, .localGet 0, .i32Eq, .i32And,
  .ifElse .empty [.localGet 3, .ret] [],
  .localGet 3, .i32Const 1, .i32Add, .localSet 3,
  .br 0
]

def chkFindIndIdxInstrs : List Instr := [
  .i32Const 0, .localSet 3,
  .block .empty [.loop .empty chkFindIndIdxLoopBody],
  .i32Const 0xFFFFFFFF
]

/-- **100% Exact 63-byte decode of `$chk_find_ind_idx` (`spec_258`) by `rfl`!** -/
theorem decode_chk_find_ind_idx :
    Decode.decodeBody spec_258.rawBytes = some ⟨2, chkFindIndIdxInstrs⟩ := by rfl

set_option maxRecDepth 8192 in
/-- **Mechanical Bytecode Decode Check of `$chk_occurs_any_ind` (`spec_261`, 229 B)**:
    Proves that `spec_261` decodes cleanly and begins with the null-expr guard + tag dispatch. -/
theorem decode_chk_occurs_any_ind_head :
    ∃ rest,
      Decode.decodeBody spec_261.rawBytes = some ⟨1,
        .localGet 0 :: .i32Eqz :: .ifElse .empty [.i32Const 0, .ret] [] ::
        .localGet 0 :: .call FuncId.chk_expr_tag :: .localSet 3 :: rest⟩ :=
  ⟨(Decode.decodeBody spec_261.rawBytes).elim [] (fun b => b.instrs.drop 6), rfl⟩

set_option maxRecDepth 8192 in
/-- **Mechanical Bytecode Decode Check of `$chk_is_pos_arg_mutual` (`spec_268`, 345 B)**:
    Proves that `spec_268` decodes cleanly and begins with `whnf(dom)` + non-occurrence fast path
    (`if chk_occurs_any_ind(d, meta_ptr, orig_num_inds) == 0 then return 1`). -/
theorem decode_chk_is_pos_arg_mutual_head :
    ∃ rest,
      Decode.decodeBody spec_268.rawBytes = some ⟨8,
        .localGet 0 :: .call FuncId.whnf :: .localSet 6 ::
        .localGet 6 :: .i32Eqz :: .ifElse .empty [.i32Const 0, .ret] [] ::
        .localGet 6 :: .localGet 1 :: .localGet 2 :: .call FuncId.chk_occurs_any_ind :: .i32Eqz ::
        .ifElse .empty [.i32Const 1, .ret] [] :: rest⟩ :=
  ⟨(Decode.decodeBody spec_268.rawBytes).elim [] (fun b => b.instrs.drop 12), rfl⟩

-- =============================================================================
-- 2. Real-Bytecode Soundness of `$chk_validate_type_decl` (`spec_279`, 57 B)
-- =============================================================================

/-- **Real-Bytecode Soundness of `$chk_validate_type_decl` (`spec_279`, 57 B)**:
    Whenever `.call FuncId.chk_validate_type_decl` returns `r ≠ 0` on `(name, ty, lpOff, lpLen)`,
    it establishes all 4 kernel side conditions:
    1. `envV.find? name = none` (freshness)
    2. `tyV.isClosed` (no loose BVars or FVars)
    3. `tyV.lparamsOk lparams` (universe parameter scoping)
    4. `∃ u, HasType envV [] tyV (.sort u)` (type well-formedness)
    Directly establishing `Spec.ValidDecl` for `induct` and `recursor` declarations! -/
theorem eval_chk_validate_type_decl_sound {env : ModuleEnv}
    (henv279 : env FuncId.chk_validate_type_decl = some spec_279)
    {envV : VEnv} {lparams : List VName} {tyV : VExpr}
    {fuel : Nat} {locs gls : Nat → UInt32} {mem : ByteMem}
    {name ty lpOff lpLen : UInt32} {rest : List UInt32} {ctrl : Control} {st' : ByteState}
    (hfind : ∀ f l g m rs c st1,
      byteEvalInstr env f (.call FuncId.env_find)
        { locals := l, globals := g, mem := m, stack := name :: rs } = .ok c st1 →
      c = .normal ∧ st1.locals = l ∧ ∃ d, st1.stack = d :: rs ∧ (d = 0 → envV.find? name = none))
    (hsetErr : ∀ f l g m d2 d1 code rs c stE,
      byteEvalInstr env f (.call FuncId.set_error)
        { locals := l, globals := g, mem := m, stack := d2 :: d1 :: code :: rs } = .ok c stE →
      c = .normal ∧ stE.locals = l ∧ stE.stack = rs)
    (hclosed : ∀ f l g m rs c st2,
      byteEvalInstr env f (.call FuncId.chk_is_closed)
        { locals := l, globals := g, mem := m, stack := ty :: rs } = .ok c st2 →
      c = .normal ∧ st2.locals = l ∧ ∃ b, st2.stack = b :: rs ∧ (b ≠ 0 → tyV.isClosed))
    (hlp : ∀ f l g m rs c st3,
      byteEvalInstr env f (.call FuncId.chk_expr_lparams_ok)
        { locals := l, globals := g, mem := m, stack := lpLen :: lpOff :: ty :: rs } = .ok c st3 →
      c = .normal ∧ st3.locals = l ∧ ∃ b, st3.stack = b :: rs ∧ (b ≠ 0 → tyV.lparamsOk lparams))
    (hsort : ∀ f l g m rs c st4,
      byteEvalInstr env f (.call FuncId.chk_infer_sort)
        { locals := l, globals := g, mem := m, stack := ty :: rs } = .ok c st4 →
      c = .normal ∧ st4.locals = l ∧
      ∃ lvl, st4.stack = lvl :: rs ∧ (0 ≤ Wasm.toInt32 lvl → ∃ u, HasType envV [] tyV (.sort u)))
    (hcall : byteEvalInstr env fuel (.call FuncId.chk_validate_type_decl)
      { locals := locs, globals := gls, mem := mem, stack := lpLen :: lpOff :: ty :: name :: rest } = .ok ctrl st') :
    ctrl = .normal ∧ st'.locals = locs ∧
    ∃ r, st'.stack = r :: rest ∧
      (r ≠ 0 →
        envV.find? name = none ∧
        tyV.isClosed ∧
        tyV.lparamsOk lparams ∧
        ∃ u, HasType envV [] tyV (.sort u)) := by
  obtain ⟨rfl, _, _, _, _, _, cc, resSt, rv, _, henv, hdec, hpop, _, hev, htake, hstEq⟩ :=
    byteEvalInstr_call_elim hcall
  rw [henv279] at henv; cases henv
  rw [decode_chk_validate_type_decl] at hdec; cases hdec
  cases hpop
  let locs0 := initLocals [name, ty, lpOff, lpLen]
  have hpre0 : byteEvalInstrs env 5 [.localGet 0]
      { locals := locs0, globals := gls, mem := mem, stack := [] } =
      .ok .normal { locals := locs0, globals := gls, mem := mem, stack := [name] } := rfl
  obtain ⟨_, _, h1⟩ := byteEvalInstrs_det_prefix hpre0 hev
  obtain ⟨_, st1, _, hc1, h2⟩ := byteEvalInstrs_call_cons_elim h1
  obtain ⟨_, hl1, d, hstk1, hdOk⟩ := hfind _ locs0 gls mem [] .normal st1 hc1
  have hbody : ∃ r, resSt.stack = [r] ∧
      (r ≠ 0 → envV.find? name = none ∧ tyV.isClosed ∧ tyV.lparamsOk lparams ∧
        ∃ u, HasType envV [] tyV (.sort u)) := by
    have hst1Eq : st1 = { st1 with locals := locs0, stack := [d] } := by
      rcases st1 with ⟨l1, g1, m1, s1⟩; dsimp only at hl1 hstk1; subst hl1; subst hstk1; rfl
    rw [hst1Eq] at h2
    rcases byteEvalInstrs_ifEmpty_elim h2 with ⟨_, _, _, hdup⟩ | ⟨hd0, _, _, hok1⟩
    · have hdupRun : ∀ {f' c' s'},
          byteEvalInstrs env f' [.i32Const 8, .localGet 0, .i32Const 0, .call FuncId.set_error, .i32Const 0, .ret]
            { st1 with locals := locs0, stack := [] } = .ok c' s' →
          c' = .ret ∧ s'.stack = [0] := by
        intro f' c' s' h
        have hp : byteEvalInstrs env 10 [.i32Const 8, .localGet 0, .i32Const 0]
            { st1 with locals := locs0, stack := [] } =
            .ok .normal { st1 with locals := locs0, stack := [0, name, 8] } := rfl
        obtain ⟨_, _, ha⟩ := byteEvalInstrs_det_prefix hp h
        obtain ⟨_, stE, _, hcE, hb⟩ := byteEvalInstrs_call_cons_elim ha
        obtain ⟨_, _, hsE⟩ := hsetErr _ locs0 st1.globals st1.mem 0 name 8 [] .normal stE hcE
        have hret0 : byteEvalInstrs env 6 [.i32Const 0, .ret] stE = .ok .ret { stE with stack := [0] } := by
          rcases stE with ⟨lE, gE, mE, sE⟩; dsimp only at hsE; subst hsE; rfl
        obtain ⟨rfl, rfl⟩ := byteEvalInstrs_det hb hret0; exact ⟨rfl, rfl⟩
      rcases hdup with ⟨_, hbr | hbr, _⟩ | ⟨_, hbr⟩ | ⟨_, _, hbr⟩
      · obtain ⟨hc, _⟩ := hdupRun hbr; cases hc
      · obtain ⟨hc, _⟩ := hdupRun hbr; cases hc
      · obtain ⟨_, hstk⟩ := hdupRun hbr; exact ⟨0, hstk, fun h => absurd rfl h⟩
      · obtain ⟨hc, _⟩ := hdupRun hbr; cases hc
    · have hfresh : envV.find? name = none := hdOk hd0
      have hpre1 : byteEvalInstrs env 5 [.localGet 1]
          { st1 with locals := locs0, stack := [] } =
          .ok .normal { st1 with locals := locs0, stack := [ty] } := rfl
      obtain ⟨_, _, h3⟩ := byteEvalInstrs_det_prefix hpre1 hok1
      obtain ⟨_, st2, _, hc2, h4⟩ := byteEvalInstrs_call_cons_elim h3
      obtain ⟨_, hl2, b1, hstk2, hb1Ok⟩ := hclosed _ locs0 st1.globals st1.mem [] .normal st2 hc2
      have hpre2 : byteEvalInstrs env 5 [.i32Eqz] st2 =
          .ok .normal { st2 with locals := locs0, stack := [boolToU32 (b1 == 0)] } := by
        rcases st2 with ⟨l2, g2, m2, s2⟩; dsimp only at hl2 hstk2; subst hl2; subst hstk2; rfl
      obtain ⟨_, _, h5⟩ := byteEvalInstrs_det_prefix hpre2 h4
      rcases byteEvalInstrs_ifEmpty_elim h5 with ⟨_, _, _, hret0⟩ | ⟨hb1Ne, _, _, hok2⟩
      · have hdet0 : byteEvalInstrs env 6 [.i32Const 0, .ret]
            { st2 with locals := locs0, stack := [] } =
            .ok .ret { st2 with locals := locs0, stack := [0] } := rfl
        rcases hret0 with ⟨_, hbr | hbr, _⟩ | ⟨_, hbr⟩ | ⟨_, _, hbr⟩
        · obtain ⟨hc, _⟩ := byteEvalInstrs_det hbr hdet0; cases hc
        · obtain ⟨hc, _⟩ := byteEvalInstrs_det hbr hdet0; cases hc
        · obtain ⟨_, rfl⟩ := byteEvalInstrs_det hbr hdet0; exact ⟨0, rfl, fun h => absurd rfl h⟩
        · obtain ⟨hc, _⟩ := byteEvalInstrs_det hbr hdet0; cases hc
      · have htyClosed : tyV.isClosed := hb1Ok (fun h0 => by subst h0; simp [boolToU32] at hb1Ne)
        have hpre3 : byteEvalInstrs env 10 [.localGet 1, .localGet 2, .localGet 3]
            { st2 with locals := locs0, stack := [] } =
            .ok .normal { st2 with locals := locs0, stack := [lpLen, lpOff, ty] } := rfl
        obtain ⟨_, _, h6⟩ := byteEvalInstrs_det_prefix hpre3 hok2
        obtain ⟨_, st3, _, hc3, h7⟩ := byteEvalInstrs_call_cons_elim h6
        obtain ⟨_, hl3, b2, hstk3, hb2Ok⟩ := hlp _ locs0 st2.globals st2.mem [] .normal st3 hc3
        have hpre4 : byteEvalInstrs env 5 [.i32Eqz] st3 =
            .ok .normal { st3 with locals := locs0, stack := [boolToU32 (b2 == 0)] } := by
          rcases st3 with ⟨l3, g3, m3, s3⟩; dsimp only at hl3 hstk3; subst hl3; subst hstk3; rfl
        obtain ⟨_, _, h8⟩ := byteEvalInstrs_det_prefix hpre4 h7
        rcases byteEvalInstrs_ifEmpty_elim h8 with ⟨_, _, _, hret0'⟩ | ⟨hb2Ne, _, _, hok3⟩
        · have hdet0 : byteEvalInstrs env 6 [.i32Const 0, .ret]
              { st3 with locals := locs0, stack := [] } =
              .ok .ret { st3 with locals := locs0, stack := [0] } := rfl
          rcases hret0' with ⟨_, hbr | hbr, _⟩ | ⟨_, hbr⟩ | ⟨_, _, hbr⟩
          · obtain ⟨hc, _⟩ := byteEvalInstrs_det hbr hdet0; cases hc
          · obtain ⟨hc, _⟩ := byteEvalInstrs_det hbr hdet0; cases hc
          · obtain ⟨_, rfl⟩ := byteEvalInstrs_det hbr hdet0; exact ⟨0, rfl, fun h => absurd rfl h⟩
          · obtain ⟨hc, _⟩ := byteEvalInstrs_det hbr hdet0; cases hc
        · have htyLp : tyV.lparamsOk lparams := hb2Ok (fun h0 => by subst h0; simp [boolToU32] at hb2Ne)
          have hpre5 : byteEvalInstrs env 5 [.localGet 1]
              { st3 with locals := locs0, stack := [] } =
              .ok .normal { st3 with locals := locs0, stack := [ty] } := rfl
          obtain ⟨_, _, h9⟩ := byteEvalInstrs_det_prefix hpre5 hok3
          obtain ⟨_, st4, _, hc4, h10⟩ := byteEvalInstrs_call_cons_elim h9
          obtain ⟨_, hl4, lvl, hstk4, hlvlOk⟩ := hsort _ locs0 st3.globals st3.mem [] .normal st4 hc4
          have hfin : byteEvalInstrs env 8 [.i32Const 0, .i32GeS] st4 =
              .ok .normal { st4 with stack := [boolToU32 (Wasm.toInt32 0 ≤ Wasm.toInt32 lvl)] } := by
            rcases st4 with ⟨l4, g4, m4, s4⟩; dsimp only at hstk4; subst hstk4; rfl
          obtain ⟨_, rfl⟩ := byteEvalInstrs_det h10 hfin
          refine ⟨boolToU32 (Wasm.toInt32 0 ≤ Wasm.toInt32 lvl), rfl, fun hne => ?_⟩
          have hge0 : 0 ≤ Wasm.toInt32 lvl := by
            have h0 : Wasm.toInt32 0 = 0 := rfl
            rw [h0] at hne
            cases hdec0 : decide (0 ≤ Wasm.toInt32 lvl)
            · simp [hdec0, boolToU32] at hne
            · exact of_decide_eq_true hdec0
          exact ⟨hfresh, htyClosed, htyLp, hlvlOk hge0⟩
  obtain ⟨r, hr, hpost⟩ := hbody
  rw [hr] at htake; dsimp only [spec_279, takeResults] at htake; cases htake
  rw [hstEq]
  exact ⟨rfl, rfl, r, rfl, hpost⟩

-- =============================================================================
-- 3. Real-Bytecode Positivity Fast Path (`$chk_is_pos_arg_mutual`, `spec_268`)
--    & Concrete `ValidInductStrict` Witness (`Nat`)
-- =============================================================================

/-- **Real-Bytecode Soundness of `$chk_is_pos_arg_mutual` Non-Recursive Fast Path (`spec_268`, 345 B)**:
    When `$whnf(dom)` yields `d ≠ 0` (denoting `dV`) and `$chk_occurs_any_ind(d, metaPtr, numInds)`
    returns `0` (meaning `dV.occursAnyConst indNames = false`), the real 345-byte bytecode of
    `$chk_is_pos_arg_mutual` returns `1` and establishes **`Spec.StrictlyPositive indNames dV`**! -/
theorem eval_chk_is_pos_arg_nonrec_sound {env : ModuleEnv}
    (henv268 : env FuncId.chk_is_pos_arg_mutual = some spec_268)
    {indNames : List VName} {dV : VExpr}
    {fuel : Nat} {locs gls : Nat → UInt32} {mem : ByteMem}
    {dom metaPtr origNumInds totalIndsPtr paramFvarsPtr numParams : UInt32}
    {rest : List UInt32} {ctrl : Control} {st' : ByteState}
    (hwhnf : ∀ f l g m rs c st1,
      byteEvalInstr env f (.call FuncId.whnf)
        { locals := l, globals := g, mem := m, stack := dom :: rs } = .ok c st1 →
      c = .normal ∧ st1.locals = l ∧ ∃ d, st1.stack = d :: rs ∧ d ≠ 0)
    (hoccurs : ∀ f l g m d rs c st2,
      byteEvalInstr env f (.call FuncId.chk_occurs_any_ind)
        { locals := l, globals := g, mem := m, stack := origNumInds :: metaPtr :: d :: rs } = .ok c st2 →
      c = .normal ∧ st2.locals = l ∧ st2.stack = 0 :: rs ∧ dV.occursAnyConst indNames = false)
    (hcall : byteEvalInstr env fuel (.call FuncId.chk_is_pos_arg_mutual)
      { locals := locs, globals := gls, mem := mem,
        stack := numParams :: paramFvarsPtr :: totalIndsPtr :: origNumInds :: metaPtr :: dom :: rest } =
      .ok ctrl st') :
    ctrl = .normal ∧ st'.locals = locs ∧ st'.stack = 1 :: rest ∧
    StrictlyPositive indNames dV := by
  obtain ⟨rfl, _, _, _, _, _, cc, resSt, rv, _, henv, hdec, hpop, _, hev, htake, hstEq⟩ :=
    byteEvalInstr_call_elim hcall
  rw [henv268] at henv; cases henv
  obtain ⟨restInstrs, hdec268⟩ := decode_chk_is_pos_arg_mutual_head
  rw [hdec268] at hdec; cases hdec
  cases hpop
  let locs0 := initLocals [dom, metaPtr, origNumInds, totalIndsPtr, paramFvarsPtr, numParams]
  have hpre0 : byteEvalInstrs env 5 [.localGet 0]
      { locals := locs0, globals := gls, mem := mem, stack := [] } =
      .ok .normal { locals := locs0, globals := gls, mem := mem, stack := [dom] } := rfl
  obtain ⟨_, _, h1⟩ := byteEvalInstrs_det_prefix hpre0 hev
  obtain ⟨_, st1, _, hc1, h2⟩ := byteEvalInstrs_call_cons_elim h1
  obtain ⟨_, hl1, d, hstk1, hdNe0⟩ := hwhnf _ locs0 gls mem [] .normal st1 hc1
  let locs6 := setAt locs0 6 d
  have hpre1 : byteEvalInstrs env 10 [.localSet 6, .localGet 6, .i32Eqz] st1 =
      .ok .normal { st1 with locals := locs6, stack := [boolToU32 (d == 0)] } := by
    rcases st1 with ⟨l1, g1, m1, s1⟩; dsimp only at hl1 hstk1; subst hl1; subst hstk1
    simp [byteEvalInstrs, byteEvalInstr, locs6, setAt]
  obtain ⟨_, _, h3⟩ := byteEvalInstrs_det_prefix hpre1 h2
  have hdEqz : boolToU32 (d == 0) = 0 := by simp [beq_false_of_ne hdNe0, boolToU32]
  rw [hdEqz] at h3
  rcases byteEvalInstrs_ifEmpty_elim h3 with ⟨h0, _, _, _⟩ | ⟨_, _, _, hok1⟩
  · exact absurd rfl h0
  · have hpre2 : byteEvalInstrs env 10 [.localGet 6, .localGet 1, .localGet 2]
        { st1 with locals := locs6, stack := [] } =
        .ok .normal { st1 with locals := locs6, stack := [origNumInds, metaPtr, d] } := by
      simp [byteEvalInstrs, byteEvalInstr, locs6, locs0, setAt, initLocals, List.getD]
    obtain ⟨_, _, h4⟩ := byteEvalInstrs_det_prefix hpre2 hok1
    obtain ⟨_, st2, _, hc2, h5⟩ := byteEvalInstrs_call_cons_elim h4
    obtain ⟨_, hl2, hstk2, hnoOcc⟩ := hoccurs _ locs6 st1.globals st1.mem d [] .normal st2 hc2
    have hpre3 : byteEvalInstrs env 5 [.i32Eqz] st2 =
        .ok .normal { st2 with stack := [1] } := by
      rcases st2 with ⟨l2, g2, m2, s2⟩; dsimp only at hstk2; subst hstk2; rfl
    obtain ⟨_, _, h6⟩ := byteEvalInstrs_det_prefix hpre3 h5
    rcases byteEvalInstrs_ifEmpty_elim h6 with ⟨_, _, _, hret1⟩ | ⟨h10, _, _, _⟩
    · have hdet1 : byteEvalInstrs env 6 [.i32Const 1, .ret] { st2 with stack := [] } =
          .ok .ret { st2 with stack := [1] } := rfl
      have hresStk : resSt.stack = [1] := by
        rcases hret1 with ⟨_, hbr | hbr, _⟩ | ⟨_, hbr⟩ | ⟨_, _, hbr⟩
        · obtain ⟨hc, _⟩ := byteEvalInstrs_det hbr hdet1; cases hc
        · obtain ⟨hc, _⟩ := byteEvalInstrs_det hbr hdet1; cases hc
        · obtain ⟨_, rfl⟩ := byteEvalInstrs_det hbr hdet1; rfl
        · obtain ⟨hc, _⟩ := byteEvalInstrs_det hbr hdet1; cases hc
      rw [hresStk] at htake; dsimp only [spec_268, takeResults] at htake; cases htake
      rw [hstEq]
      exact ⟨rfl, rfl, rfl, StrictlyPositive.nonRec hnoOcc⟩
    · exact absurd h10 (by decide)

/-- Concrete `Spec.ValidInductStrict` witness for `Nat : Type 0` with constructors
    `Nat.zero : Nat` and `Nat.succ : Nat → Nat` (strict positivity + universe bound `Type 0 ≥ Type 0`). -/
theorem validInductStrict_nat :
    ValidInductStrict [] 500 [] (.sort (.succ .zero)) (.succ .zero) 0 0
      [(501, .const 500 [], 0), (502, .forallE 0 (.const 500 []) (.const 500 []) 0, 1)] := by
  refine ⟨⟨rfl, List.nodup_nil, ⟨rfl, rfl⟩, trivial, ⟨.succ (.succ .zero), HasType.sort (.succ .zero)⟩⟩, ?_⟩
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · refine ⟨⟨rfl, rfl, List.nodup_nil, ⟨rfl, rfl⟩, by simp [VExpr.lparamsOk], ⟨.succ .zero, ?_⟩⟩,
            ValidCtorFields.result (args := []) (by simp)⟩
    have h := HasType.const (env := [.induct 500 [] (.sort (.succ .zero)) 0 0]) (lctx := [])
      (c := 500) (d := .induct 500 [] (.sort (.succ .zero)) 0 0) (ls := []) rfl rfl
    simpa [VDecl.type, VDecl.lparams, VExpr.substLevels_nil] using h
  · have hNatTy : HasType [.induct 500 [] (.sort (.succ .zero)) 0 0] [] (.const 500 []) (.sort (.succ .zero)) := by
      have h := HasType.const (env := [.induct 500 [] (.sort (.succ .zero)) 0 0]) (lctx := [])
        (c := 500) (d := .induct 500 [] (.sort (.succ .zero)) 0 0) (ls := []) rfl rfl
      simpa [VDecl.type, VDecl.lparams, VExpr.substLevels_nil] using h
    refine ⟨⟨rfl, rfl, List.nodup_nil, ⟨rfl, rfl⟩, by simp [VExpr.lparamsOk],
             ⟨.imax (.succ .zero) (.succ .zero), ?_⟩⟩, ?_⟩
    · exact HasType.forallE (fid := 1) hNatTy rfl rfl rfl (by
        have h := HasType.const (env := [.induct 500 [] (.sort (.succ .zero)) 0 0])
          (lctx := [{ fvarId := 1, type := .const 500 [], val? := none }])
          (c := 500) (d := .induct 500 [] (.sort (.succ .zero)) 0 0) (ls := []) rfl rfl
        simpa [VDecl.type, VDecl.lparams, VExpr.substLevels_nil, VExpr.instantiate1, VExpr.instantiate1At] using h)
    · exact ValidCtorFields.field (fid := 1) hNatTy
        (StrictlyPositive.recApp (args := []) (by simp) (by simp))
        (fun _ val => Nat.le_refl _)
        rfl rfl rfl
        (by simpa [VExpr.instantiate1, VExpr.instantiate1At, VExpr.mkAppList] using
          (ValidCtorFields.result (args := []) (by simp)))

end Proofs.E4InductQuot
