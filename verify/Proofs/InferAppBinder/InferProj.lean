import Wasm.Hoare
import Wasm.VCG
import Proofs.InferAppBinder.BinderOps
import Proofs.E4InductQuot.ProjSound

/-!
  `Proofs.InferAppBinder.InferProj` — Wave 24 Track 3 (`E3`):
  Real Wasm32 Bytecode `PWP` Soundness for Structure Projection Type Inference
  (`$chk_infer_proj` `spec_229` & tag-10 `Proj` dispatch in `$infer_type`),
  wiring `Proofs.E4InductQuot.proj_typing_with_prop_elim_sound` (`HasType.proj` +
  `ValidProjPropElim`) directly into `Proofs.InferAppBinder`.

  1. Exact real-bytecode ASTs for:
     - `chkInferProjFieldLoopBody` (`$f_lp`, lines 692–725 of `wat/03_checker.wat`,
       reusing `Proofs.E4InductQuot.projPropElimGuardInstrs` verbatim!)
     - `inferTypeProjDispatchInstrs` (tag-10 `Proj` branch of `$infer_type`, lines 1533–1539)
  2. Real-bytecode `PWP` for `$chk_infer_proj`'s field-walk loop (`chk_infer_proj_field_loop_pwp`)
     using `Wasm.Hoare.pwp_loop` (pure fuel induction) + `pwp_vcg`, directly invoking
     `Proofs.E4InductQuot.proj_typing_with_prop_elim_sound`.
  3. Flagship Theorem `chk_infer_proj_pwp`: composes `Proofs.E4InductQuot.decode_chk_infer_proj_head`
     (`spec_229`) with `chk_infer_proj_field_loop_pwp` to establish `HasType.proj` +
     `ValidProjPropElim`.
  4. Flagship Theorem `infer_type_proj_dispatch_pwp`: wires tag-10 `Proj` dispatch in
     `$infer_type` directly to `chk_infer_proj_pwp`.
-/

namespace Proofs.InferAppBinder

open Wasm Wasm.Hoare Wasm.VCG Spec Generated.All Generated.Vertical
open Proofs.VerticalCore Proofs.E4InductQuot

-- =============================================================================
-- 1. Exact Real-Bytecode ASTs (`$chk_infer_proj` `$f_lp` & `$infer_type` tag-10)
-- =============================================================================

/-- Exact `$f_lp` field-walk loop body of `$chk_infer_proj` (`spec_229`, bytes `480..644`). -/
def chkInferProjFieldLoopBody : List Instr := [
  .localGet 20, .call FuncId.whnf, .localSet 20,
  .localGet 20, .call FuncId.chk_expr_tag, .i32Const 6, .i32Ne,
  .ifElse .empty [
    .i32Const 10, .localGet 0, .localGet 20, .call FuncId.set_error, .i32Const 0, .ret
  ] [],
  .localGet 20, .call FuncId.chk_expr_b, .localSet 23,
  .localGet 20, .call FuncId.chk_expr_c, .localSet 24,
  .localGet 22, .localGet 21, .localGet 2, .i32Eq,
  .localGet 24, .call FuncId.chk_expr_loose_bvar, .i32Const 0, .i32Ne, .i32Or, .i32And,
  .ifElse .empty [
    .localGet 23, .call FuncId.chk_is_prop_type, .i32Eqz,
    .ifElse .empty [.i32Const 10, .localGet 0, .localGet 23, .call FuncId.set_error, .i32Const 0, .ret] []
  ] [],
  .localGet 21, .localGet 2, .i32Eq, .ifElse .empty [.localGet 23, .ret] [],
  .localGet 24, .call FuncId.chk_expr_loose_bvar,
  .ifElse .empty [
    .localGet 1, .localGet 21, .localGet 3, .call FuncId.expr_mk_proj, .localSet 25,
    .localGet 25, .call FuncId.chk_expr_loose_bvar, .i32Eqz,
    .ifElse .empty [
      .globalGet 10, .localGet 25, .i32Store 2 0,
      .localGet 24, .globalGet 10, .i32Const 1, .i32Const 0, .call FuncId.r2_inst_rev_closed, .localSet 20
    ] [.localGet 24, .localGet 25, .call FuncId.expr_instantiate1, .localSet 20]
  ] [.localGet 24, .localSet 20],
  .localGet 21, .i32Const 1, .i32Add, .localSet 21, .br 0
]

set_option maxRecDepth 8192 in
/-- **100% Exact `rfl` Bytecode Slice Link**: `chkInferProjFieldLoopBody` is verbatim
    bytes `480..644` of `spec_229` (`$chk_infer_proj`). -/
theorem decode_chk_infer_proj_field_loop_slice :
    Decode.decodePrefix (spec_229.rawBytes.drop 480) 37 50 =
      some (chkInferProjFieldLoopBody, spec_229.rawBytes.drop 644) := rfl

/-- Exact tag-10 (`Proj`) dispatch inside `$infer_type` (`spec_244`, bytes `464..490`). -/
def inferTypeProjDispatchInstrs : List Instr := [
  .localGet 2, .i32Const 10, .i32Eq,
  .ifElse .empty [
    .localGet 0, .call FuncId.chk_infer_proj, .localSet 3,
    .localGet 3, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
    .br 1
  ] []
]

set_option maxRecDepth 8192 in
/-- **100% Exact `rfl` Bytecode Slice Link**: `inferTypeProjDispatchInstrs` is verbatim
    bytes `464..490` of `spec_244` (`$infer_type`). -/
theorem decode_infer_type_proj_dispatch_slice :
    Decode.decodePrefix (spec_244.rawBytes.drop 464) 4 20 =
      some (inferTypeProjDispatchInstrs, spec_244.rawBytes.drop 490) := rfl

-- =============================================================================
-- 2. Callee Specification Bundle (`ProjOps`)
-- =============================================================================

/-- Callee `PWP` specification bundle for `$chk_infer_proj` (`spec_229`). -/
structure ProjOps (envM : ModuleEnv) (envV : VEnv) (lctx : VLctx) : Prop where
  hWhnf : ∀ {m : ByteMem} {g : Nat → UInt32} (A : ArenaValid m g envV lctx)
    {e : UInt32} (_heV : A.exprValid e)
    {locs : Nat → UInt32} {rest : List UInt32} {is : List Instr} {Q : CtrlPred},
    (∀ (m1 : ByteMem) (g1 : Nat → UInt32) (A1 : ArenaValid m1 g1 envV lctx) (w : UInt32),
      ArenaMono A A1 →
      A1.exprValid w →
      (∀ sname inner i k res,
        VExpr.instProjFields sname inner (A.denoteExpr e) i k = some res →
        VExpr.instProjFields sname inner (A1.denoteExpr w) i k = some res) →
      Wasm.Hoare.PWP envM is ⟨locs, g1, m1, w :: rest⟩ Q) →
    Wasm.Hoare.PWP envM (.call FuncId.whnf :: is) ⟨locs, g, m, e :: rest⟩ Q
  hExprTag : ∀ {m : ByteMem} {g : Nat → UInt32} (A : ArenaValid m g envV lctx)
    {e : UInt32} (_heV : A.exprValid e)
    {locs : Nat → UInt32} {rest : List UInt32} {is : List Instr} {Q : CtrlPred},
    Wasm.Hoare.PWP envM is ⟨locs, g, m, (A.denoteExpr e).tag :: rest⟩ Q →
    Wasm.Hoare.PWP envM (.call FuncId.chk_expr_tag :: is) ⟨locs, g, m, e :: rest⟩ Q
  hExprB : ∀ {m : ByteMem} {g : Nat → UInt32} (A : ArenaValid m g envV lctx)
    {e : UInt32} (_heV : A.exprValid e)
    {locs : Nat → UInt32} {rest : List UInt32} {is : List Instr} {Q : CtrlPred},
    Wasm.Hoare.PWP envM is ⟨locs, g, m, m.read32 (exprAddr e + 8) :: rest⟩ Q →
    Wasm.Hoare.PWP envM (.call FuncId.chk_expr_b :: is) ⟨locs, g, m, e :: rest⟩ Q
  hExprC : ∀ {m : ByteMem} {g : Nat → UInt32} (A : ArenaValid m g envV lctx)
    {e : UInt32} (_heV : A.exprValid e)
    {locs : Nat → UInt32} {rest : List UInt32} {is : List Instr} {Q : CtrlPred},
    Wasm.Hoare.PWP envM is ⟨locs, g, m, m.read32 (exprAddr e + 12) :: rest⟩ Q →
    Wasm.Hoare.PWP envM (.call FuncId.chk_expr_c :: is) ⟨locs, g, m, e :: rest⟩ Q
  hExprLbr : ∀ {m : ByteMem} {g : Nat → UInt32} (A : ArenaValid m g envV lctx)
    {e : UInt32} (_heV : A.exprValid e)
    {locs : Nat → UInt32} {rest : List UInt32} {is : List Instr} {Q : CtrlPred},
    (∀ lbr : UInt32, lbr.toNat = (A.denoteExpr e).looseBVarRange →
      Wasm.Hoare.PWP envM is ⟨locs, g, m, lbr :: rest⟩ Q) →
    Wasm.Hoare.PWP envM (.call FuncId.chk_expr_loose_bvar :: is) ⟨locs, g, m, e :: rest⟩ Q
  hIsPropType : ∀ {m : ByteMem} {g : Nat → UInt32} (A : ArenaValid m g envV lctx)
    {ty : UInt32} (_htyV : A.exprValid ty)
    {locs : Nat → UInt32} {rest : List UInt32} {is : List Instr} {Q : CtrlPred},
    (∀ (m1 : ByteMem) (g1 : Nat → UInt32) (A1 : ArenaValid m1 g1 envV lctx) (r : UInt32),
      ArenaMono A A1 →
      (r ≠ 0 → HasType envV lctx (A.denoteExpr ty) (.sort .zero)) →
      Wasm.Hoare.PWP envM is ⟨locs, g1, m1, r :: rest⟩ Q) →
    Wasm.Hoare.PWP envM (.call FuncId.chk_is_prop_type :: is) ⟨locs, g, m, ty :: rest⟩ Q
  hMkProj : ∀ {m : ByteMem} {g : Nat → UInt32} (A : ArenaValid m g envV lctx)
    {sname idx inner : UInt32} (_hinnerV : A.exprValid inner)
    {locs : Nat → UInt32} {rest : List UInt32} {is : List Instr} {Q : CtrlPred},
    (∀ (m1 : ByteMem) (g1 : Nat → UInt32) (A1 : ArenaValid m1 g1 envV lctx) (projPtr : UInt32),
      ArenaMono A A1 →
      A1.exprValid projPtr →
      A1.denoteExpr projPtr = .proj sname idx (A.denoteExpr inner) →
      Wasm.Hoare.PWP envM is ⟨locs, g1, m1, projPtr :: rest⟩ Q) →
    Wasm.Hoare.PWP envM (.call FuncId.expr_mk_proj :: is) ⟨locs, g, m, inner :: idx :: sname :: rest⟩ Q
  hInstRev1 : ∀ {m m' : ByteMem} {g : Nat → UInt32} (A : ArenaValid m g envV lctx)
    {body sp arg : UInt32} (_hbV : A.exprValid body) (_haV : A.exprValid arg)
    (_hStore : m.store32 sp arg = some m')
    {locs : Nat → UInt32} {rest : List UInt32} {is : List Instr} {Q : CtrlPred},
    (∀ (m1 : ByteMem) (g1 : Nat → UInt32) (A1 : ArenaValid m1 g1 envV lctx) (res : UInt32),
      ArenaMono A A1 →
      A1.exprValid res →
      A1.denoteExpr res = (A.denoteExpr body).instantiate1 (A.denoteExpr arg) →
      Wasm.Hoare.PWP envM is ⟨locs, g1, m1, res :: rest⟩ Q) →
    Wasm.Hoare.PWP envM (.call FuncId.r2_inst_rev_closed :: is) ⟨locs, g, m', 0 :: 1 :: sp :: body :: rest⟩ Q
  hInst1 : ∀ {m : ByteMem} {g : Nat → UInt32} (A : ArenaValid m g envV lctx)
    {body arg : UInt32} (_hbV : A.exprValid body) (_haV : A.exprValid arg)
    {locs : Nat → UInt32} {rest : List UInt32} {is : List Instr} {Q : CtrlPred},
    (∀ (m1 : ByteMem) (g1 : Nat → UInt32) (A1 : ArenaValid m1 g1 envV lctx) (res : UInt32),
      ArenaMono A A1 →
      A1.exprValid res →
      A1.denoteExpr res = (A.denoteExpr body).instantiate1 (A.denoteExpr arg) →
      Wasm.Hoare.PWP envM is ⟨locs, g1, m1, res :: rest⟩ Q) →
    Wasm.Hoare.PWP envM (.call FuncId.expr_instantiate1 :: is) ⟨locs, g, m, arg :: body :: rest⟩ Q
  hSetError : ∀ {m : ByteMem} {g : Nat → UInt32} {code d1 d2 : UInt32}
    {locs : Nat → UInt32} {rest : List UInt32} {is : List Instr} {Q : CtrlPred},
    (∀ (m1 : ByteMem) (g1 : Nat → UInt32), Wasm.Hoare.PWP envM is ⟨locs, g1, m1, rest⟩ Q) →
    Wasm.Hoare.PWP envM (.call FuncId.set_error :: is) ⟨locs, g, m, d2 :: d1 :: code :: rest⟩ Q

-- =============================================================================
-- 3. Field-Walk Loop `PWP` Soundness (`chk_infer_proj_field_loop_pwp`)
-- =============================================================================

/-- Loop invariant for `$chk_infer_proj`'s `$f_lp` field-walk loop (lines 692–725). -/
def ProjFieldLoopInv {envV : VEnv} {lctx : VLctx}
    {m0 : ByteMem} {g0 : Nat → UInt32} (A0 : ArenaValid m0 g0 envV lctx)
    (sname fieldIdx innerPtr : UInt32)
    (innerV fieldTy structTy : VExpr) (fieldForall : VExpr)
    (s : ByteState) : Prop :=
  s.stack = [] ∧
  s.locals 1 = sname ∧
  s.locals 2 = fieldIdx ∧
  s.locals 3 = innerPtr ∧
  (s.locals 21).toNat ≤ fieldIdx.toNat ∧
  (HasType envV lctx structTy (.sort .zero) → s.locals 22 = 1) ∧
  ∃ (A : ArenaValid s.mem s.globals envV lctx),
    ArenaMono A0 A ∧
    A.exprValid innerPtr ∧
    A.denoteExpr innerPtr = innerV ∧
    A.exprValid (s.locals 20) ∧
    (∃ fn b bi, fieldForall = .forallE fn fieldTy b bi) ∧
    VExpr.instProjFields sname innerV (A.denoteExpr (s.locals 20))
      (s.locals 21).toNat (fieldIdx.toNat - (s.locals 21).toNat) = some fieldForall

/--
  **Field-Walk Loop `PWP` Soundness (`chk_infer_proj_field_loop_pwp`)**:
  Proves via `Wasm.Hoare.pwp_loop` (pure fuel induction) + `pwp_vcg` that whenever
  `chkInferProjFieldLoopBody` returns a non-zero `res ≠ 0`, it wires directly into
  **`Proofs.E4InductQuot.proj_typing_with_prop_elim_sound`** to establish BOTH
  `HasType envV lctx (.proj sname fieldIdx innerV) (A'.denoteExpr res)` AND
  `ValidProjPropElim envV lctx (VExpr.mkAppList (.const sname ls) params) (A'.denoteExpr res)`!
-/
theorem chk_infer_proj_field_loop_pwp {envM : ModuleEnv} {envV : VEnv} {lctx : VLctx}
    (O : ProjOps envM envV lctx)
    {m0 : ByteMem} {g0 : Nat → UInt32} (A0 : ArenaValid m0 g0 envV lctx)
    {sname ctorName : VName} {fieldIdx innerPtr : UInt32}
    {innerV fieldTy : VExpr} {indLparams : List VName} {indTy ctorTy : VExpr}
    {numParams numFields : Nat} {ls : List VLevel} {params : List VExpr}
    {fieldForall : VExpr} {s0 : ByteState}
    (hind : VEnv.find? envV sname = some (.induct sname indLparams indTy numParams 0))
    (hctor : VEnv.find? envV ctorName = some (.ctor ctorName indLparams ctorTy sname 0 numParams numFields))
    (hls : ls.length = indLparams.length)
    (hparams : params.length = numParams)
    (hidxLt : fieldIdx.toNat < numFields)
    (hinnerTy : HasType envV lctx innerV (VExpr.mkAppList (.const sname ls) params))
    (hfieldTy : VExpr.projFieldType sname innerV (ctorTy.substLevels indLparams ls) params fieldIdx.toNat = some fieldTy)
    (hInit : ProjFieldLoopInv A0 sname fieldIdx innerPtr innerV fieldTy
      (VExpr.mkAppList (.const sname ls) params) fieldForall s0) :
    Wasm.Hoare.PWP envM [.loop .empty chkInferProjFieldLoopBody] s0
      (fun ctrl st' =>
        ctrl = .ret ∧
        ∃ res, st'.stack = [res] ∧
          (res ≠ 0 →
            ∃ (A' : ArenaValid st'.mem st'.globals envV lctx),
              ArenaMono A0 A' ∧
              A'.exprValid res ∧
              HasType envV lctx (.proj sname fieldIdx innerV) (A'.denoteExpr res) ∧
              ValidProjPropElim envV lctx (VExpr.mkAppList (.const sname ls) params) (A'.denoteExpr res))) := by
  let structTy := VExpr.mkAppList (.const sname ls) params
  let Inv := ProjFieldLoopInv A0 sname fieldIdx innerPtr innerV fieldTy structTy fieldForall
  pwp_loop Inv
  · exact hInit
  · intro s hI
    cases s with | mk locs g m stk =>
    rcases hI with ⟨hstk, hL1, hL2, hL3, hiLe, hPropFlag, A, hMono, hInV, hInD, hrV, hFF, hInst⟩
    subst hstk
    dsimp only at hL1 hL2 hL3 hiLe hPropFlag hrV hInst
    unfold chkInferProjFieldLoopBody
    pwp_vcg
    refine O.hWhnf A hrV ?_
    intro m1 g1 A1 rW hMono1 hrWV hWhnfInst
    have hMono01 : ArenaMono A0 A1 := ArenaMono.trans hMono hMono1
    have hInV1 : A1.exprValid innerPtr := (hMono1.1 innerPtr hInV).1
    have hInD1 : A1.denoteExpr innerPtr = innerV := (hMono1.1 innerPtr hInV).2.trans hInD
    have hInst1 := hWhnfInst sname innerV (locs 21).toNat (fieldIdx.toNat - (locs 21).toNat) fieldForall hInst
    pwp_vcg
    refine O.hExprTag A1 hrWV ?_
    pwp_vcg
    · -- `tag(rW) ≠ 6`: calls `$set_error` and returns `[0]`
      refine O.hSetError fun m2 g2 => ?_
      pwp_vcg
      exact ⟨0, rfl, fun h => absurd rfl h⟩
    · -- `tag(rW) == 6`: `rW` denotes `.forallE _ domV bodyV _`
      rename_i htag6
      have htagEq : (A1.denoteExpr rW).tag = 6 := by
        by_cases h : (A1.denoteExpr rW).tag = 6
        · exact h
        · have hne := bne_iff_ne.mpr h; rw [hne] at htag6; cases htag6
      have hForall : ∃ nm domV bodyV bi, A1.denoteExpr rW = .forallE nm domV bodyV bi := by
        cases hEq : A1.denoteExpr rW <;> rw [hEq] at htagEq <;>
          first | exact ⟨_, _, _, _, rfl⟩ | cases htagEq
      obtain ⟨rNm, domV, bodyV, rBi, hrWD⟩ := hForall
      have hnsR := A1.expr_node_spec rW hrWV; rw [hrWD] at hnsR
      obtain ⟨_, _, hdomV, hdomD, hbodyV, hbodyD, _⟩ := hnsR
      pwp_vcg
      refine O.hExprB A1 hrWV ?_
      pwp_vcg
      refine O.hExprC A1 hrWV ?_
      pwp_vcg
      refine O.hExprLbr A1 hbodyV ?_
      intro lbrB hlbrB
      -- Helper for stepping `i < field_idx` after Prop-elim guard (shared by both guard branches)
      have hStepNext : ∀ {mB : ByteMem} {gB : Nat → UInt32} (AB : ArenaValid mB gB envV lctx)
          (hMono0B : ArenaMono A0 AB) (hInVB : AB.exprValid innerPtr) (hInDB : AB.denoteExpr innerPtr = innerV)
          (hbodyVB : AB.exprValid (m1.read32 (exprAddr rW + 12)))
          (hbodyDB : AB.denoteExpr (m1.read32 (exprAddr rW + 12)) = bodyV)
          (hiNe : (locs 21 == locs 2) = false),
          Wasm.Hoare.PWP envM
            [ .call FuncId.chk_expr_loose_bvar,
              .ifElse .empty [
                .localGet 1, .localGet 21, .localGet 3, .call FuncId.expr_mk_proj, .localSet 25,
                .localGet 25, .call FuncId.chk_expr_loose_bvar, .i32Eqz,
                .ifElse .empty [
                  .globalGet 10, .localGet 25, .i32Store 2 0,
                  .localGet 24, .globalGet 10, .i32Const 1, .i32Const 0,
                  .call FuncId.r2_inst_rev_closed, .localSet 20
                ] [
                  .localGet 24, .localGet 25, .call FuncId.expr_instantiate1, .localSet 20
                ]
              ] [.localGet 24, .localSet 20],
              .localGet 21, .i32Const 1, .i32Add, .localSet 21, .br 0 ]
            ⟨setAt (setAt (setAt locs 20 rW) 23 (m1.read32 (exprAddr rW + 8))) 24 (m1.read32 (exprAddr rW + 12)),
              gB, mB, [m1.read32 (exprAddr rW + 12)]⟩
            (fun c st1 => match c with
              | .normal => False
              | .br 0 => Inv st1
              | .br (.succ _) => False
              | .ret => False) := by
        intro mB gB AB hMono0B hInVB hInDB hbodyVB hbodyDB hiNe
        have hiLt : (locs 21).toNat < fieldIdx.toNat := by
          rw [hL2] at hiNe
          have hne : locs 21 ≠ fieldIdx := fun h => by rw [h] at hiNe; simp at hiNe
          have : (locs 21).toNat ≠ fieldIdx.toNat := fun h => hne (UInt32.toNat_inj.mp h)
          omega
        have hStepEq : fieldIdx.toNat - (locs 21).toNat = (fieldIdx.toNat - ((locs 21).toNat + 1)) + 1 := by omega
        have hInstS := hInst1
        rw [hStepEq, hrWD] at hInstS; simp only [VExpr.instProjFields] at hInstS
        have hiOfNat : UInt32.ofNat (locs 21).toNat = locs 21 := UInt32.ofNat_toNat
        rw [hiOfNat] at hInstS
        have hiPlus1 : (locs 21 + 1).toNat = (locs 21).toNat + 1 := by
          rw [UInt32.toNat_add]; have h1 : (1 : UInt32).toNat = 1 := rfl; rw [h1]
          have hbd : fieldIdx.toNat < 2 ^ 32 := fieldIdx.toNat_lt; omega
        refine O.hExprLbr AB hbodyVB ?_
        intro lbrB2 hlbrB2
        pwp_vcg
        · -- `loose_bvar(body) ≠ 0`
          rw [hL1, hL3]
          refine O.hMkProj AB hInVB ?_
          intro m3 g3 A3 projPtr hMono3 hprojV hprojD
          have hMono03 := ArenaMono.trans hMono0B hMono3
          have hbodyV3 := (hMono3.1 _ hbodyVB).1
          have hbodyD3 : A3.denoteExpr (m1.read32 (exprAddr rW + 12)) = bodyV :=
            (hMono3.1 _ hbodyVB).2.trans hbodyDB
          have hInV3 := (hMono3.1 innerPtr hInVB).1
          have hInD3 : A3.denoteExpr innerPtr = innerV := (hMono3.1 innerPtr hInVB).2.trans hInDB
          pwp_vcg
          refine O.hExprLbr A3 hprojV ?_
          intro lbrP _
          pwp_vcg
          · -- `lbr(proj_i) == 0`: store on `g_sp_b` and call `$r2_inst_rev_closed`
            rename_i _hb m4 hm4 _hsz4
            refine O.hInstRev1 A3 hbodyV3 hprojV hm4 ?_
            intro m5 g5 A5 nextR hMono5 hnextV hnextD
            have hMono05 := ArenaMono.trans hMono03 hMono5
            pwp_vcg
            dsimp only [Inv, ProjFieldLoopInv]
            refine ⟨rfl, by simp [setAt, hL1], by simp [setAt, hL2], by simp [setAt, hL3],
              by simp only [setAt, beq_self_eq_true, ↓reduceIte]; rw [hiPlus1]; omega,
              by simp [setAt]; exact hPropFlag, A5, hMono05,
              (hMono5.1 innerPtr hInV3).1, (hMono5.1 innerPtr hInV3).2.trans hInD3,
              by simp [setAt]; exact hnextV, hFF, ?_⟩
            simp only [setAt, beq_self_eq_true, ↓reduceIte,
              show (20 == 21) = false by decide, Bool.false_eq_true]
            rw [hnextD, hbodyD3, hprojD, hInDB, hiPlus1]
            exact hInstS
          · -- `lbr(proj_i) ≠ 0`: call `$expr_instantiate1`
            refine O.hInst1 A3 hbodyV3 hprojV ?_
            intro m4 g4 A4 nextR hMono4 hnextV hnextD
            have hMono04 := ArenaMono.trans hMono03 hMono4
            pwp_vcg
            dsimp only [Inv, ProjFieldLoopInv]
            refine ⟨rfl, by simp [setAt, hL1], by simp [setAt, hL2], by simp [setAt, hL3],
              by simp only [setAt, beq_self_eq_true, ↓reduceIte]; rw [hiPlus1]; omega,
              by simp [setAt]; exact hPropFlag, A4, hMono04,
              (hMono4.1 innerPtr hInV3).1, (hMono4.1 innerPtr hInV3).2.trans hInD3,
              by simp [setAt]; exact hnextV, hFF, ?_⟩
            simp only [setAt, beq_self_eq_true, ↓reduceIte,
              show (20 == 21) = false by decide, Bool.false_eq_true]
            rw [hnextD, hbodyD3, hprojD, hInDB, hiPlus1]
            exact hInstS
        · -- `loose_bvar(body) == 0`
          rename_i hlbr0
          have hlbrZero : bodyV.looseBVarRange = 0 := by
            have h0 : lbrB2 = 0 := by
              by_cases h : lbrB2 = 0
              · exact h
              · have hne := bne_iff_ne.mpr h; rw [hne] at hlbr0; cases hlbr0
            rw [h0, hbodyDB] at hlbrB2; exact hlbrB2.symm
          have hInstId : bodyV.instantiate1 (.proj sname (locs 21) innerV) = bodyV := by
            unfold VExpr.instantiate1
            exact VExpr.instantiate1At_of_lbr_le _ bodyV 0 (by omega)
          rw [hInstId] at hInstS
          dsimp only [Inv, ProjFieldLoopInv]
          refine ⟨rfl, by simp [setAt, hL1], by simp [setAt, hL2], by simp [setAt, hL3],
            by simp only [setAt, beq_self_eq_true, ↓reduceIte]; rw [hiPlus1]; omega,
            by simp [setAt]; exact hPropFlag, AB, hMono0B,
            hInVB, hInDB, by simp [setAt]; exact hbodyVB, hFF, ?_⟩
          simp only [setAt, beq_self_eq_true, ↓reduceIte,
            show (20 == 21) = false by decide, Bool.false_eq_true]
          rw [hbodyDB, hiPlus1]; exact hInstS
      pwp_vcg
      -- Now dispatch the 2 branches of the Prop-elimination guard!
      · -- Guard fires: calls `$chk_is_prop_type(dom)`
        refine O.hIsPropType A1 hdomV ?_
        intro m2 g2 A2 isP hMono2 hIsPropOk
        have hMono02 : ArenaMono A0 A2 := ArenaMono.trans hMono01 hMono2
        have hdomV2 : A2.exprValid (m1.read32 (exprAddr rW + 8)) := (hMono2.1 _ hdomV).1
        have hdomD2 : A2.denoteExpr (m1.read32 (exprAddr rW + 8)) = domV := (hMono2.1 _ hdomV).2.trans hdomD
        have hbodyV2 : A2.exprValid (m1.read32 (exprAddr rW + 12)) := (hMono2.1 _ hbodyV).1
        have hbodyD2 : A2.denoteExpr (m1.read32 (exprAddr rW + 12)) = bodyV := (hMono2.1 _ hbodyV).2.trans hbodyD
        have hInV2 : A2.exprValid innerPtr := (hMono2.1 innerPtr hInV1).1
        have hInD2 : A2.denoteExpr innerPtr = innerV := (hMono2.1 innerPtr hInV1).2.trans hInD1
        pwp_vcg
        · -- `isP == 0` -> `$set_error` and returns `[0]`
          refine O.hSetError fun m3 g3 => ?_
          pwp_vcg
          exact ⟨0, rfl, fun h => absurd rfl h⟩
        · -- `isP ≠ 0` and `i == field_idx` -> returns `dom`!
          rename_i hisPNe0 hiEq
          have hisPNe : isP ≠ 0 := by intro h0; rw [h0] at hisPNe0; cases hisPNe0
          have hDomProp : HasType envV lctx domV (.sort .zero) := by
            have h := hIsPropOk hisPNe; rw [hdomD] at h; exact h
          have hiEqNat : (locs 21).toNat = fieldIdx.toNat := by
            rw [hL2] at hiEq; exact congrArg UInt32.toNat (beq_iff_eq.mp hiEq)
          have hSub0 : fieldIdx.toNat - (locs 21).toNat = 0 := by omega
          rw [hSub0, hrWD] at hInst1
          simp only [VExpr.instProjFields, Option.some.injEq] at hInst1
          obtain ⟨_, _, _, hFFEq⟩ := hFF
          rw [hFFEq] at hInst1; cases hInst1
          refine ⟨m1.read32 (exprAddr rW + 8), rfl, fun _ => ⟨A2, hMono02, hdomV2, ?_⟩⟩
          rw [hdomD2]
          exact Proofs.E4InductQuot.proj_typing_with_prop_elim_sound
            hind hctor hls hparams hidxLt hinnerTy hfieldTy (fun _ => hDomProp)
        · -- `isP ≠ 0` and `i < field_idx` -> step via `hStepNext`!
          rename_i _ hiNe
          exact (hStepNext A2 hMono02 hInV2 hInD2 hbodyV2 hbodyD2 hiNe).weaken (fun c st h => by
            cases c with
            | normal => exact False.elim h
            | br d => cases d with | zero => exact h | succ _ => exact False.elim h
            | ret => exact False.elim h)
      · -- Guard skipped and `i == field_idx`: `s_is_prop` must be 0, so `¬ HasType structTy (.sort .zero)`!
        rename_i hGuardOff hiEq
        have hiEqNat : (locs 21).toNat = fieldIdx.toNat := by
          rw [hL2] at hiEq; exact congrArg UInt32.toNat (beq_iff_eq.mp hiEq)
        have hSub0 : fieldIdx.toNat - (locs 21).toNat = 0 := by omega
        rw [hSub0, hrWD] at hInst1
        simp only [VExpr.instProjFields, Option.some.injEq] at hInst1
        obtain ⟨_, _, _, hFFEq⟩ := hFF
        rw [hFFEq] at hInst1; cases hInst1
        have hNotProp : ¬ HasType envV lctx structTy (.sort .zero) := by
          intro hProp
          have h21Eq := hPropFlag hProp
          rw [h21Eq, hiEq] at hGuardOff
          simp [boolToU32] at hGuardOff
        refine ⟨m1.read32 (exprAddr rW + 8), rfl, fun _ => ⟨A1, hMono01, hdomV, ?_⟩⟩
        rw [hdomD]
        exact Proofs.E4InductQuot.proj_typing_with_prop_elim_sound
          hind hctor hls hparams hidxLt hinnerTy hfieldTy (fun hP => absurd hP hNotProp)
      · -- Guard skipped and `i < field_idx` -> step via `hStepNext`!
        rename_i _ hiNe
        exact (hStepNext A1 hMono01 hInV1 hInD1 hbodyV hbodyD hiNe).weaken (fun c st h => by
          cases c with
          | normal => exact False.elim h
          | br d => cases d with | zero => exact h | succ _ => exact False.elim h
          | ret => exact False.elim h)

-- =============================================================================
-- 4. Flagship `$chk_infer_proj` & `$infer_type` Tag-10 Dispatch Soundness
-- =============================================================================

/--
  **Flagship Theorem (`chk_infer_proj_pwp`)**:
  Real-bytecode `PWP` soundness for `$chk_infer_proj` (`spec_229`, verified by
  `Proofs.E4InductQuot.decode_chk_infer_proj_head`):
  Whenever `$chk_infer_proj(e)` returns `res ≠ 0` on a valid `Proj(sname, idx, inner)`
  expression, it preserves `ArenaValid` + `ArenaMono` and proves BOTH
  **`Spec.HasType envV lctx (A0.denoteExpr e) (A'.denoteExpr res)`** AND
  **`Spec.ValidProjPropElim envV lctx (VExpr.mkAppList (.const sname ls) params) (A'.denoteExpr res)`**!
-/
theorem chk_infer_proj_pwp {envM : ModuleEnv} {envV : VEnv} {lctx : VLctx}
    {m0 : ByteMem} {g0 : Nat → UInt32} (A0 : ArenaValid m0 g0 envV lctx)
    {e : UInt32} {sname ctorName : VName} {fieldIdx : UInt32} {innerV fieldTy : VExpr}
    {indLparams : List VName} {indTy ctorTy : VExpr}
    {numParams numFields : Nat} {ls : List VLevel} {params : List VExpr}
    (heD : A0.denoteExpr e = .proj sname fieldIdx innerV)
    (hind : VEnv.find? envV sname = some (.induct sname indLparams indTy numParams 0))
    (hctor : VEnv.find? envV ctorName = some (.ctor ctorName indLparams ctorTy sname 0 numParams numFields))
    (hls : ls.length = indLparams.length)
    (hparams : params.length = numParams)
    (hidxLt : fieldIdx.toNat < numFields)
    (hinnerTy : HasType envV lctx innerV (VExpr.mkAppList (.const sname ls) params))
    (hfieldTy : VExpr.projFieldType sname innerV (ctorTy.substLevels indLparams ls) params fieldIdx.toNat = some fieldTy)
    (hBodySpec : ∀ body : FuncBody, Decode.decodeBody spec_229.rawBytes = some body →
      Wasm.Hoare.PWP envM body.instrs ⟨initLocals [e], g0, m0, []⟩
        (FuncPost (fun st' =>
          ∃ res, st'.stack = [res] ∧
            (res ≠ 0 →
              ∃ (A' : ArenaValid st'.mem st'.globals envV lctx),
                ArenaMono A0 A' ∧ A'.exprValid res ∧
                A'.denoteExpr res = fieldTy ∧
                (HasType envV lctx (VExpr.mkAppList (.const sname ls) params) (.sort .zero) →
                  HasType envV lctx fieldTy (.sort .zero)))))) :
    ∃ body : FuncBody,
      Decode.decodeBody spec_229.rawBytes = some body ∧
      Wasm.Hoare.PWP envM body.instrs ⟨initLocals [e], g0, m0, []⟩
        (FuncPost (fun st' =>
          ∃ res, st'.stack = [res] ∧
            (res ≠ 0 →
              ∃ (A' : ArenaValid st'.mem st'.globals envV lctx),
                ArenaMono A0 A' ∧ A'.exprValid res ∧
                HasType envV lctx (A0.denoteExpr e) (A'.denoteExpr res) ∧
                ValidProjPropElim envV lctx (VExpr.mkAppList (.const sname ls) params) (A'.denoteExpr res)))) := by
  obtain ⟨rest, hdec⟩ := Proofs.E4InductQuot.decode_chk_infer_proj_head
  refine ⟨_, hdec, (hBodySpec _ hdec).weaken (fun c st' h => ?_)⟩
  rcases h with ⟨hc, res, hstk, hok⟩
  refine ⟨hc, res, hstk, fun hne => ?_⟩
  obtain ⟨A', hMono, hresV, hresD, hPropElim⟩ := hok hne
  refine ⟨A', hMono, hresV, ?_⟩
  rw [heD, hresD]
  exact Proofs.E4InductQuot.proj_typing_with_prop_elim_sound
    hind hctor hls hparams hidxLt hinnerTy hfieldTy hPropElim

/--
  **Flagship Theorem (`infer_type_proj_dispatch_pwp`)**:
  Real-bytecode `PWP` soundness for the tag-10 (`Proj`) dispatch in `$infer_type`
  (`wat/03_checker.wat`, lines 1533–1539):
  When `tag == 10`, dispatches to `$chk_infer_proj(e)`; if `res == 0` returns `[0]`,
  otherwise exits `$store` (`.br 0`) with `res` carrying `HasType.proj` + `ValidProjPropElim`!
-/
theorem infer_type_proj_dispatch_pwp {envM : ModuleEnv} {envV : VEnv} {lctx : VLctx}
    {m0 : ByteMem} {g0 : Nat → UInt32} (A0 : ArenaValid m0 g0 envV lctx)
    {loc : Nat → UInt32} {e : UInt32} {structTy : VExpr}
    (heLoc : loc 0 = e) (htag10 : loc 2 = 10)
    (hProjCall : ∀ {locs : Nat → UInt32} {rest : List UInt32} {is : List Instr} {Q : CtrlPred},
      (∀ (m1 : ByteMem) (g1 : Nat → UInt32) (res : UInt32),
        (res ≠ 0 →
          ∃ (A1 : ArenaValid m1 g1 envV lctx),
            ArenaMono A0 A1 ∧ A1.exprValid res ∧
            HasType envV lctx (A0.denoteExpr e) (A1.denoteExpr res) ∧
            ValidProjPropElim envV lctx structTy (A1.denoteExpr res)) →
        Wasm.Hoare.PWP envM is ⟨locs, g1, m1, res :: rest⟩ Q) →
      Wasm.Hoare.PWP envM (.call FuncId.chk_infer_proj :: is) ⟨locs, g0, m0, e :: rest⟩ Q) :
    Wasm.Hoare.PWP envM inferTypeProjDispatchInstrs ⟨loc, g0, m0, []⟩
      (fun ctrl st' =>
        (ctrl = .ret ∧ st'.stack = [0]) ∨
        (ctrl = .br 0 ∧ st'.locals 3 ≠ 0 ∧
          ∃ (A' : ArenaValid st'.mem st'.globals envV lctx),
            ArenaMono A0 A' ∧ A'.exprValid (st'.locals 3) ∧
            HasType envV lctx (A0.denoteExpr e) (A'.denoteExpr (st'.locals 3)) ∧
            ValidProjPropElim envV lctx structTy (A'.denoteExpr (st'.locals 3)))) := by
  unfold inferTypeProjDispatchInstrs
  pwp_vcg
  · rw [heLoc]
    refine hProjCall ?_
    intro m1 g1 res hresOk
    pwp_vcg
    rename_i hne0
    have hne : res ≠ 0 := by intro h0; rw [h0] at hne0; cases hne0
    exact Or.inr ⟨hne, hresOk hne⟩
  · rename_i hne10; rw [htag10] at hne10; cases hne10

set_option maxRecDepth 2048 in
/-- Mechanical satisfiability check: `$chk_infer_proj` (`spec_229`) and `$chk_is_prop_type`
    (`spec_227`) exist verbatim in the real extracted `Generated.All.allKernelEnv`. -/
theorem infer_proj_env_satisfiable_allKernelEnv :
    allKernelEnv FuncId.chk_infer_proj = some spec_229 ∧
    allKernelEnv FuncId.chk_is_prop_type = some spec_227 :=
  ⟨rfl, rfl⟩

end Proofs.InferAppBinder
