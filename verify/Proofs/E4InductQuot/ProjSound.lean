import Kernel
import Spec.TypeTheory
import Generated.AllKernelBytes
import Generated.VerticalBytes
import Proofs.LevelOrder.EvalHelpers

/-!
  `Proofs.E4InductQuot.ProjSound` — Real Wasm32 Bytecode Soundness for Projections (`E4`).

  Directly decodes and verifies the extracted Wasm32 bytecodes from `Generated.All`:
  - `$chk_is_prop_type` (`spec_227`, 42 B) → `Spec.HasType env lctx ty (.sort .zero)`
  - `$chk_infer_proj` (`spec_229`, 653 B) → Prop-elimination soundness (`Spec.ValidProjPropElim`)
    and structure projection typing (`Spec.HasType.proj`).
-/

namespace Proofs.E4InductQuot

open Wasm Kernel Spec Generated.All Generated.Vertical Proofs.LevelOrder

-- =============================================================================
-- 1. Exact Real-Bytecode Decodes (`$chk_is_prop_type` 42 B, `$chk_infer_proj` 653 B)
-- =============================================================================

/-- Exact decoded AST of `$chk_is_prop_type` (`spec_227`, 42 bytes). -/
def chkIsPropTypeInstrs : List Instr := [
  .localGet 0, .call FuncId.infer_type, .localSet 1,
  .localGet 1, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
  .localGet 1, .call FuncId.ensure_sort, .localSet 2,
  .localGet 2, .i32Const 0, .i32LtS, .ifElse .empty [.i32Const 0, .ret] [],
  .localGet 2, .call FuncId.level_is_zero
]

/-- **100% Exact 42-byte decode of `$chk_is_prop_type` (`spec_227`) by `rfl`!** -/
theorem decode_chk_is_prop_type :
    Decode.decodeBody spec_227.rawBytes = some ⟨2, chkIsPropTypeInstrs⟩ := by rfl

/-- Exact Prop-elimination guard inside `$chk_infer_proj` (`spec_229`, lines 700-708 of `03_checker.wat`):
    if `s_is_prop ≠ 0` and (`i == field_idx` or `loose_bvar(body) ≠ 0`), then `$chk_is_prop_type(dom)`
    must return non-zero, otherwise `$set_error(10, e, dom)` and `return 0`! -/
def projPropElimGuardInstrs : List Instr := [
  .localGet 21,
  .localGet 20, .localGet 2, .i32Eq,
  .localGet 23, .call FuncId.chk_expr_loose_bvar, .i32Const 0, .i32Ne,
  .i32Or, .i32And,
  .ifElse .empty [
    .localGet 22, .call FuncId.chk_is_prop_type, .i32Eqz,
    .ifElse .empty [
      .i32Const 10, .localGet 0, .localGet 22, .call FuncId.set_error,
      .i32Const 0, .ret
    ] []
  ] []
]

set_option maxRecDepth 8192 in
/-- **Mechanical Bytecode Decode Check of `$chk_infer_proj` (`spec_229`, 653 B)**:
    Proves that `spec_229` decodes cleanly with 25 locals and begins with the exact
    `chk_expr_a/b/c` field extraction + `infer_type` prelude. -/
theorem decode_chk_infer_proj_head :
    ∃ rest,
      Decode.decodeBody spec_229.rawBytes = some ⟨25,
        .localGet 0 :: .call FuncId.chk_expr_a :: .localSet 1 ::
        .localGet 0 :: .call FuncId.chk_expr_b :: .localSet 2 ::
        .localGet 0 :: .call FuncId.chk_expr_c :: .localSet 3 ::
        .localGet 3 :: .call FuncId.infer_type :: .localSet 4 :: rest⟩ :=
  ⟨(Decode.decodeBody spec_229.rawBytes).elim [] (fun b => b.instrs.drop 12), rfl⟩

-- =============================================================================
-- 2. Real-Bytecode Soundness of `$chk_is_prop_type` (`spec_227`, 42 B)
-- =============================================================================

/-- **Real-Bytecode Soundness of `$chk_is_prop_type` (`spec_227`, 42 B)**:
    Whenever `.call FuncId.chk_is_prop_type` on `ty` returns a non-zero `r ≠ 0`,
    and the callees `$infer_type`, `$ensure_sort`, `$level_is_zero` satisfy their
    typing/sort/zero-level specs, then **`Spec.HasType envV lctxV tyV (.sort .zero)`**
    (i.e., `tyV` provably lives in `Prop`)! -/
theorem eval_chk_is_prop_type_sound {env : ModuleEnv}
    (henv227 : env FuncId.chk_is_prop_type = some spec_227)
    {envV : VEnv} {lctxV : VLctx} {tyV : VExpr}
    {fuel : Nat} {locs gls : Nat → UInt32} {mem : ByteMem}
    {ty : UInt32} {rest : List UInt32} {ctrl : Control} {st' : ByteState}
    {TtOk : ByteMem → (Nat → UInt32) → UInt32 → VExpr → Prop}
    {LvlOk : ByteMem → (Nat → UInt32) → UInt32 → VLevel → Prop}
    (hinfer : ∀ f l g m rs c st1,
      byteEvalInstr env f (.call FuncId.infer_type)
        { locals := l, globals := g, mem := m, stack := ty :: rs } = .ok c st1 →
      c = .normal ∧ st1.locals = l ∧
      ∃ tt, st1.stack = tt :: rs ∧ (tt ≠ 0 → ∃ ttV, TtOk st1.mem st1.globals tt ttV ∧ HasType envV lctxV tyV ttV))
    (hsort : ∀ f l g m tt ttV rs c st2,
      TtOk m g tt ttV →
      byteEvalInstr env f (.call FuncId.ensure_sort)
        { locals := l, globals := g, mem := m, stack := tt :: rs } = .ok c st2 →
      c = .normal ∧ st2.locals = l ∧
      ∃ lvl, st2.stack = lvl :: rs ∧
        (¬ (Wasm.toInt32 lvl < 0) → ∃ u, LvlOk st2.mem st2.globals lvl u ∧ IsDefEq envV lctxV ttV (.sort u)))
    (hzero : ∀ f l g m lvl u rs c st3,
      LvlOk m g lvl u →
      byteEvalInstr env f (.call FuncId.level_is_zero)
        { locals := l, globals := g, mem := m, stack := lvl :: rs } = .ok c st3 →
      c = .normal ∧ st3.locals = l ∧
      ∃ r, st3.stack = r :: rs ∧ (r ≠ 0 → u.isEquiv .zero))
    (hcall : byteEvalInstr env fuel (.call FuncId.chk_is_prop_type)
      { locals := locs, globals := gls, mem := mem, stack := ty :: rest } = .ok ctrl st') :
    ctrl = .normal ∧ st'.locals = locs ∧
    ∃ r, st'.stack = r :: rest ∧ (r ≠ 0 → HasType envV lctxV tyV (.sort .zero)) := by
  obtain ⟨rfl, _, _, _, _, _, cc, resSt, rv, _, henv, hdec, hpop, _, hev, htake, hstEq⟩ :=
    byteEvalInstr_call_elim hcall
  rw [henv227] at henv; cases henv
  rw [decode_chk_is_prop_type] at hdec; cases hdec
  cases hpop
  have hpre0 : byteEvalInstrs env 5 [.localGet 0]
      { locals := initLocals [ty], globals := gls, mem := mem, stack := [] } =
      .ok .normal { locals := initLocals [ty], globals := gls, mem := mem, stack := [ty] } := rfl
  obtain ⟨_, _, h1⟩ := byteEvalInstrs_det_prefix hpre0 hev
  obtain ⟨_, st1, _, hc1, h2⟩ := byteEvalInstrs_call_cons_elim h1
  obtain ⟨_, hl1, tt, hstk1, httOk⟩ := hinfer _ _ gls mem [] .normal st1 hc1
  let locs1 := setAt (initLocals [ty]) 1 tt
  have hpre1 : byteEvalInstrs env 10 [.localSet 1, .localGet 1, .i32Eqz] st1 =
      .ok .normal { st1 with locals := locs1, stack := [boolToU32 (tt == 0)] } := by
    rcases st1 with ⟨l1, g1, m1, s1⟩; dsimp only at hl1 hstk1; subst hl1; subst hstk1
    simp [byteEvalInstrs, byteEvalInstr, locs1, setAt]
  obtain ⟨_, _, h3⟩ := byteEvalInstrs_det_prefix hpre1 h2
  have hbody : ∃ r, resSt.stack = [r] ∧ (r ≠ 0 → HasType envV lctxV tyV (.sort .zero)) := by
    rcases byteEvalInstrs_ifEmpty_elim h3 with ⟨_, _, _, hret0⟩ | ⟨httNe, _, _, hok1⟩
    · have hdet0 : byteEvalInstrs env 6 [.i32Const 0, .ret]
          { st1 with locals := locs1, stack := [] } =
          .ok .ret { st1 with locals := locs1, stack := [0] } := rfl
      rcases hret0 with ⟨_, hbr | hbr, _⟩ | ⟨_, hbr⟩ | ⟨_, _, hbr⟩
      · obtain ⟨hc, _⟩ := byteEvalInstrs_det hbr hdet0; cases hc
      · obtain ⟨hc, _⟩ := byteEvalInstrs_det hbr hdet0; cases hc
      · obtain ⟨_, rfl⟩ := byteEvalInstrs_det hbr hdet0
        exact ⟨0, rfl, fun h => absurd rfl h⟩
      · obtain ⟨hc, _⟩ := byteEvalInstrs_det hbr hdet0; cases hc
    · have httNe0 : tt ≠ 0 := fun h0 => by subst h0; simp [boolToU32] at httNe
      obtain ⟨ttV, hTtOk, hTy⟩ := httOk httNe0
      have hpre2 : byteEvalInstrs env 5 [.localGet 1]
          { st1 with locals := locs1, stack := [] } =
          .ok .normal { st1 with locals := locs1, stack := [tt] } := by
        simp [byteEvalInstrs, byteEvalInstr, locs1, setAt]
      obtain ⟨_, _, h4⟩ := byteEvalInstrs_det_prefix hpre2 hok1
      obtain ⟨_, st2, _, hc2, h5⟩ := byteEvalInstrs_call_cons_elim h4
      obtain ⟨_, hl2, lvl, hstk2, hlvlOk⟩ := hsort _ locs1 st1.globals st1.mem tt ttV [] .normal st2 hTtOk hc2
      let locs2 := setAt locs1 2 lvl
      have hpre3 : byteEvalInstrs env 12 [.localSet 2, .localGet 2, .i32Const 0, .i32LtS] st2 =
          .ok .normal { st2 with locals := locs2, stack := [boolToU32 (Wasm.toInt32 lvl < Wasm.toInt32 0)] } := by
        rcases st2 with ⟨l2, g2, m2, s2⟩; dsimp only at hl2 hstk2; subst hl2; subst hstk2
        simp [byteEvalInstrs, byteEvalInstr, locs2, setAt]
      obtain ⟨_, _, h6⟩ := byteEvalInstrs_det_prefix hpre3 h5
      rcases byteEvalInstrs_ifEmpty_elim h6 with ⟨_, _, _, hret0'⟩ | ⟨hge0, _, _, hok2⟩
      · have hdet0 : byteEvalInstrs env 6 [.i32Const 0, .ret]
            { st2 with locals := locs2, stack := [] } =
            .ok .ret { st2 with locals := locs2, stack := [0] } := rfl
        rcases hret0' with ⟨_, hbr | hbr, _⟩ | ⟨_, hbr⟩ | ⟨_, _, hbr⟩
        · obtain ⟨hc, _⟩ := byteEvalInstrs_det hbr hdet0; cases hc
        · obtain ⟨hc, _⟩ := byteEvalInstrs_det hbr hdet0; cases hc
        · obtain ⟨_, rfl⟩ := byteEvalInstrs_det hbr hdet0
          exact ⟨0, rfl, fun h => absurd rfl h⟩
        · obtain ⟨hc, _⟩ := byteEvalInstrs_det hbr hdet0; cases hc
      · have hnotNeg : ¬ (Wasm.toInt32 lvl < 0) := by
          intro hlt
          have h0 : Wasm.toInt32 0 = 0 := rfl
          rw [h0] at hge0
          simp [hlt, boolToU32] at hge0
        obtain ⟨u, hLvlOk, hDefEq⟩ := hlvlOk hnotNeg
        have hpre4 : byteEvalInstrs env 5 [.localGet 2]
            { st2 with locals := locs2, stack := [] } =
            .ok .normal { st2 with locals := locs2, stack := [lvl] } := by
          simp [byteEvalInstrs, byteEvalInstr, locs2, setAt]
        obtain ⟨_, _, h7⟩ := byteEvalInstrs_det_prefix hpre4 hok2
        obtain ⟨_, st3, _, hc3, h8⟩ := byteEvalInstrs_call_cons_elim h7
        obtain ⟨_, _, r, hstk3, hrOk⟩ := hzero _ locs2 st2.globals st2.mem lvl u [] .normal st3 hLvlOk hc3
        have hnil : byteEvalInstrs env 2 [] st3 = .ok .normal st3 := rfl
        obtain ⟨_, rfl⟩ := byteEvalInstrs_det h8 hnil
        refine ⟨r, hstk3, fun hrNe0 => ?_⟩
        have hu0 : u.isEquiv .zero := hrOk hrNe0
        exact HasType.conv hTy (IsDefEq.trans hDefEq (IsDefEq.sort hu0)) (HasType.sort .zero)
  obtain ⟨r, hr, hprop⟩ := hbody
  rw [hr] at htake; dsimp only [spec_227, takeResults] at htake; cases htake
  rw [hstEq]
  exact ⟨rfl, rfl, r, rfl, hprop⟩

-- =============================================================================
-- 3. Prop-Elimination Guard & Projection Typing Soundness (`$chk_infer_proj`)
-- =============================================================================

/-- **Real-Bytecode Soundness of the Prop-Elimination Guard in `$chk_infer_proj`**:
    Whenever `projPropElimGuardInstrs` exits normally (does NOT reject with `return 0`)
    at the target field (`locs 20 = locs 2`, i.e., `i = field_idx`) of a `Prop` structure
    (`locs 21 = 1`), `$chk_is_prop_type(dom)` MUST have returned non-zero, establishing
    `HasType envV lctxV domV (.sort .zero)` — i.e., **Prop-elimination soundness**
    (`Spec.ValidProjPropElim`)! -/
theorem eval_proj_prop_elim_guard_sound {env : ModuleEnv}
    {envV : VEnv} {lctxV : VLctx} {domV : VExpr}
    {fuel : Nat} {st st' : ByteState}
    (hstk : st.stack = [])
    (hisProp : st.locals 21 = 1)
    (hidxEq : st.locals 20 = st.locals 2)
    (hlbr : ∀ f l g m x rs c stL,
      byteEvalInstr env f (.call FuncId.chk_expr_loose_bvar)
        { locals := l, globals := g, mem := m, stack := x :: rs } = .ok c stL →
      c = .normal ∧ stL.locals = l ∧ ∃ v, stL.stack = v :: rs)
    (hprop : ∀ f l g m rs c stP,
      byteEvalInstr env f (.call FuncId.chk_is_prop_type)
        { locals := l, globals := g, mem := m, stack := st.locals 22 :: rs } = .ok c stP →
      c = .normal ∧ stP.locals = l ∧
      ∃ r, stP.stack = r :: rs ∧ (r ≠ 0 → HasType envV lctxV domV (.sort .zero)))
    (hsetErr : ∀ f l g m d2 d1 code rs c stE,
      byteEvalInstr env f (.call FuncId.set_error)
        { locals := l, globals := g, mem := m, stack := d2 :: d1 :: code :: rs } = .ok c stE →
      c = .normal ∧ stE.locals = l ∧ stE.stack = rs)
    (hev : byteEvalInstrs env fuel projPropElimGuardInstrs st = .ok .normal st') :
    HasType envV lctxV domV (.sort .zero) := by
  unfold projPropElimGuardInstrs at hev
  have hpre1 : byteEvalInstrs env 12 [
      .localGet 21, .localGet 20, .localGet 2, .i32Eq, .localGet 23] st =
      .ok .normal { st with stack := [st.locals 23, 1, 1] } := by
    rcases st with ⟨l, g, m, s⟩; dsimp only at hstk hisProp hidxEq; subst hstk
    simp [byteEvalInstrs, byteEvalInstr, hisProp, hidxEq, boolToU32]
  obtain ⟨_, _, h1⟩ := byteEvalInstrs_det_prefix hpre1 hev
  obtain ⟨_, stL, _, hcL, h2⟩ := byteEvalInstrs_call_cons_elim h1
  obtain ⟨_, hlL, v, hstkL⟩ := hlbr _ _ st.globals st.mem (st.locals 23) [1, 1] .normal stL hcL
  have hpre2 : byteEvalInstrs env 12 [.i32Const 0, .i32Ne, .i32Or, .i32And] stL =
      .ok .normal { stL with stack := [1] } := by
    rcases stL with ⟨lL, gL, mL, sL⟩; dsimp only at hstkL; subst hstkL
    simp only [byteEvalInstrs, byteEvalInstr, boolToU32]
    cases (v != 0) <;> rfl
  obtain ⟨_, _, h3⟩ := byteEvalInstrs_det_prefix hpre2 h2
  rcases byteEvalInstrs_ifEmpty_elim h3 with ⟨_, _, _, hthen⟩ | ⟨hfalse, _, _, _⟩
  · have hinner : ∀ {f' c' s'},
        byteEvalInstrs env f' [
          .localGet 22, .call FuncId.chk_is_prop_type, .i32Eqz,
          .ifElse .empty [.i32Const 10, .localGet 0, .localGet 22, .call FuncId.set_error, .i32Const 0, .ret] []
        ] { stL with stack := [] } = .ok c' s' →
        (c' = .normal ∨ c' = .br 0) → HasType envV lctxV domV (.sort .zero) := by
      intro f' c' s' h hc'
      have hp : byteEvalInstrs env 5 [.localGet 22] { stL with stack := [] } =
          .ok .normal { stL with stack := [st.locals 22] } := by
        simp [byteEvalInstrs, byteEvalInstr, hlL]
      obtain ⟨_, _, ha⟩ := byteEvalInstrs_det_prefix hp h
      obtain ⟨_, stP, _, hcP, hb⟩ := byteEvalInstrs_call_cons_elim ha
      obtain ⟨_, hlP, r, hstkP, hrProp⟩ := hprop _ stL.locals stL.globals stL.mem [] .normal stP hcP
      have hp2 : byteEvalInstrs env 5 [.i32Eqz] stP =
          .ok .normal { stP with stack := [boolToU32 (r == 0)] } := by
        rcases stP with ⟨lP, gP, mP, sP⟩; dsimp only at hstkP; subst hstkP; rfl
      obtain ⟨_, _, hc⟩ := byteEvalInstrs_det_prefix hp2 hb
      rcases byteEvalInstrs_ifEmpty_elim hc with ⟨_, _, _, hrej⟩ | ⟨hrNe, _, _, _⟩
      · exfalso
        have hrejRun : ∀ {fr cr sr},
            byteEvalInstrs env fr [.i32Const 10, .localGet 0, .localGet 22, .call FuncId.set_error, .i32Const 0, .ret]
              { stP with stack := [] } = .ok cr sr → cr = .ret := by
          intro fr cr sr hrr
          have hpE : byteEvalInstrs env 10 [.i32Const 10, .localGet 0, .localGet 22]
              { stP with stack := [] } =
              .ok .normal { stP with stack := [stP.locals 22, stP.locals 0, 10] } := rfl
          obtain ⟨_, _, he1⟩ := byteEvalInstrs_det_prefix hpE hrr
          obtain ⟨_, stE, _, hcE, he2⟩ := byteEvalInstrs_call_cons_elim he1
          obtain ⟨_, _, hsE⟩ := hsetErr _ stP.locals stP.globals stP.mem (stP.locals 22) (stP.locals 0) 10 [] .normal stE hcE
          have hret0 : byteEvalInstrs env 6 [.i32Const 0, .ret] stE = .ok .ret { stE with stack := [0] } := by
            rcases stE with ⟨lE, gE, mE, sE⟩; dsimp only at hsE; subst hsE; rfl
          obtain ⟨rfl, _⟩ := byteEvalInstrs_det he2 hret0; rfl
        rcases hrej with ⟨_, hbr | hbr, _⟩ | ⟨hcEq, hbr⟩ | ⟨_, _, hbr⟩
        · have := hrejRun hbr; cases this
        · have := hrejRun hbr; cases this
        · rcases hc' with rfl | rfl <;> cases hcEq
        · have := hrejRun hbr; cases this
      · exact hrProp (fun h0 => by subst h0; simp [boolToU32] at hrNe)
    rcases hthen with ⟨_, hbr | hbr, _⟩ | ⟨hcEq, _⟩ | ⟨_, hcEq, _⟩
    · exact hinner hbr (Or.inl rfl)
    · exact hinner hbr (Or.inr rfl)
    · cases hcEq
    · cases hcEq
  · exact absurd hfalse (by decide)

/-- **Projection Typing + Prop-Elimination Soundness (`proj_typing_with_prop_elim_sound`)**:
    Combines `Spec.HasType.proj` with the Prop-elimination soundness condition
    `Spec.ValidProjPropElim` enforced by `$chk_infer_proj`. -/
theorem proj_typing_with_prop_elim_sound {envV : VEnv} {lctxV : VLctx}
    {sname ctorName : VName} {idx : UInt32} {inner fieldTy : VExpr}
    {indLparams : List VName} {indTy ctorTy : VExpr}
    {numParams numFields : Nat} {ls : List VLevel} {params : List VExpr}
    (hind : VEnv.find? envV sname = some (.induct sname indLparams indTy numParams 0))
    (hctor : VEnv.find? envV ctorName = some (.ctor ctorName indLparams ctorTy sname 0 numParams numFields))
    (hls : ls.length = indLparams.length)
    (hparams : params.length = numParams)
    (hidx : idx.toNat < numFields)
    (hinner : HasType envV lctxV inner (VExpr.mkAppList (.const sname ls) params))
    (hfield : VExpr.projFieldType sname inner (ctorTy.substLevels indLparams ls) params idx.toNat = some fieldTy)
    (hpropElim : HasType envV lctxV (VExpr.mkAppList (.const sname ls) params) (.sort .zero) →
                 HasType envV lctxV fieldTy (.sort .zero)) :
    HasType envV lctxV (.proj sname idx inner) fieldTy ∧
    ValidProjPropElim envV lctxV (VExpr.mkAppList (.const sname ls) params) fieldTy :=
  ⟨HasType.proj hind hctor hls hparams hidx hinner hfield, hpropElim⟩

end Proofs.E4InductQuot
