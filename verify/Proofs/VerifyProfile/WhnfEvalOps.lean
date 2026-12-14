import Proofs.CoreDttSound.RecursionKnot
import Proofs.WhnfDefEqSound.PwpnRules
import Proofs.WhnfDefEqSound.WhnfDecode
import Proofs.WhnfDefEqSound.WhnfCache
import Proofs.VerifyProfile.Init

/-!
  `Proofs.VerifyProfile.WhnfEvalOps` — Wave 27 Track B1:
  Bytecode environment (`WhnfEvalBytecodeEnv`), composable `verifyKernelEnv` prefix
  decoding (`decode_verify_whnf_eval_core` for `GeneratedVerify.spec_183`), and auxiliary
  helper contracts (`WhnfEvalAuxOps`) for `$whnf_eval` (`spec_183`) over `PWPn` and `KnotFrame`.
-/

namespace Proofs.VerifyProfile

open Wasm Wasm.Hoare Kernel Spec Generated.All Generated.Vertical Generated.Decoded
open Proofs.VerticalCore Proofs.VerticalLeaf Proofs.DeclAlloc Proofs.VerticalF2 Proofs.VerticalF3
open Proofs.CoreDttSound Proofs.WhnfDefEqSound
open Proofs.InferAppBinder (ArenaMono)

-- =============================================================================
-- 1. Bytecode Environment (`WhnfEvalBytecodeEnv`) — Identical on `all` & `verify`
-- =============================================================================

/-- Purely syntactic Wasm32 bytecode bindings for `$whnf_eval` (`spec_183`) leaf helpers.
    Satisfied by `rfl` on BOTH `allKernelEnv` and `verifyKernelEnv`. -/
structure WhnfEvalBytecodeEnv (envM : ModuleEnv) : Prop where
  h7   : envM FuncId.stat_inc = some spec_7
  h13  : envM FuncId.cache_epoch_valid = some spec_13
  h19  : envM FuncId.lctx_get_val = some spec_19
  h123 : envM FuncId.r2_expr_tag = some spec_123
  h124 : envM FuncId.r2_expr_a = some spec_124
  h125 : envM FuncId.r2_expr_b = some spec_125
  h126 : envM FuncId.r2_expr_c = some spec_126
  h127 : envM FuncId.r2_expr_d = some spec_127

set_option maxRecDepth 8192 in
theorem allKernelEnv_whnfEvalBytecodeEnv : WhnfEvalBytecodeEnv allKernelEnv where
  h7 := rfl; h13 := rfl; h19 := rfl; h123 := rfl; h124 := rfl; h125 := rfl; h126 := rfl; h127 := rfl

set_option maxRecDepth 8192 in
theorem verifyKernelEnv_whnfEvalBytecodeEnv :
    WhnfEvalBytecodeEnv GeneratedVerify.verifyKernelEnv where
  h7 := rfl; h13 := rfl; h19 := rfl; h123 := rfl; h124 := rfl; h125 := rfl; h126 := rfl; h127 := rfl

-- =============================================================================
-- 2. Composable Prefix Decoding of `GeneratedVerify.spec_183` (0 `call_indirect`)
-- =============================================================================

private theorem decodeInstrs_if_no_else_v {rest r1 rEnd sAfter : List UInt8} {bt : BlockType}
    {fuel steps : Nat} {instrs : List Instr} {term : UInt8}
    (hbt : Decode.decodeBlockType rest = some (bt, r1))
    (hd : Decode.decodeInstrs (0x04 :: rest) fuel = some (instrs, term, rEnd))
    (hskip : Decode.skipSteps steps 0 r1 = some (0, 0x0b :: sAfter)) :
    ∃ (thenBody more : List Instr) (f1 f2 : Nat),
      instrs = .ifElse bt thenBody [] :: more ∧
      Decode.decodeInstrs r1 f1 = some (thenBody, 0x0b, sAfter) ∧
      Decode.decodeInstrs sAfter f2 = some (more, term, rEnd) := by
  cases fuel with
  | zero => simp [Decode.decodeInstrs] at hd
  | succ f =>
    simp only [Decode.decodeInstrs, hbt] at hd
    rw [show ((0x04 : UInt8) == 0x0b || (0x04 : UInt8) == 0x05) = false by decide,
        show ((0x04 : UInt8) == 0x02) = false by decide,
        show ((0x04 : UInt8) == 0x03) = false by decide,
        show ((0x04 : UInt8) == 0x04) = true by decide] at hd
    simp only [Bool.false_eq_true, ↓reduceIte] at hd
    cases h1 : Decode.decodeInstrs r1 f with
    | none => rw [h1] at hd; cases hd
    | some p1 =>
      rcases p1 with ⟨thenBody, t1, rMid⟩; rw [h1] at hd
      have ⟨ht1, hrMid⟩ := Decode.decodeInstrs_skipSteps_eq h1 hskip (by decide)
      cases ht1; cases hrMid; simp only at hd
      cases h2 : Decode.decodeInstrs sAfter f with
      | none => rw [h2] at hd; cases hd
      | some p2 =>
        rcases p2 with ⟨more, t2, rEnd'⟩; rw [h2] at hd
        simp only [Option.some.injEq, Prod.mk.injEq] at hd
        rcases hd with ⟨rfl, rfl, rfl⟩; exact ⟨thenBody, more, f, f, rfl, h1, h2⟩

/-- Exact structured AST shape of `$whnf_eval` (`spec_183`), identical on `allKernelEnv` and `verifyKernelEnv`
    through Prologue, Phase A, Phase B (Unwind, Beta, Zeta/FVar, Proj, Const), Epilogue, and `fp == 0` return. -/
def whnfEvalStructuredInstrs (projBody constBody loopRest afterLoop : List Instr) : List Instr :=
  .localGet 0 :: .localSet 2 ::
  .globalGet 9 :: .localSet 3 ::
  .i32Const 0 :: .localSet 4 ::
  .i32Const 0 :: .localSet 6 ::
  .loop .empty (
    .block .empty (
      .localGet 6 :: .i32Eqz ::
      .ifElse .empty whnfPhaseAInstrs [] ::
      .localGet 6 :: .i32Const 2 :: .i32Ne ::
      .ifElse .empty [
        .block .empty [
          .loop .empty (
            whnfUnwindInstrs ++ whnfBetaInstrs ++ whnfZetaFVarInstrs ++ [
              .localGet 11, .i32Const 10, .i32Eq, .ifElse .empty projBody [],
              .localGet 11, .i32Const 3, .i32Eq, .ifElse .empty constBody [],
              .br 1
            ]
          )
        ]
      ] [] ::
      whnfEpilogueInstrs
    ) ::
    .localGet 4 :: .i32Eqz ::
    .ifElse .empty [.localGet 14, .ret] [] ::
    loopRest
  ) ::
  afterLoop

private def vRaw183 := GeneratedVerify.spec_183.rawBytes
private def vS0 := ((vRaw183.drop 3).drop 16).drop 4
private def vSPhaseBBody := ((vS0.drop 223).drop 5).drop 2
private def vSDoneBody := vSPhaseBBody.drop 2
private def vSMainBody := vSDoneBody.drop 2
private def vSProjBody := ((((vSMainBody.drop 84).drop 241).drop 85).drop 5).drop 2
private def vSConstBody := ((Decode.dropFast 61 vSProjBody).drop 5).drop 2
private def vSEpilogue := Decode.dropFast 1103 vSPhaseBBody
private def vSAfterBlock2 := Decode.dropFast 1401 vS0

private theorem v_hskipPB8 : (match Decode.skipSteps8 74 0 vSPhaseBBody with
    | some (d', b') => Decode.skipSteps 2 d' b' | none => none) = some (0, 0x0b :: vSEpilogue) := rfl
private theorem v_hskipMain8 : (match Decode.skipSteps8 73 0 vSMainBody with
    | some (d', b') => Decode.skipSteps 6 d' b' | none => none) = some (0, 0x0b :: Decode.dropFast 1097 vSMainBody) := rfl
private theorem v_hskipDone8 : (match Decode.skipSteps8 74 0 vSDoneBody with
    | some (d', b') => Decode.skipSteps 0 d' b' | none => none) = some (0, 0x0b :: Decode.dropFast 1100 vSDoneBody) := rfl
private theorem v_hskipProj8 : (match Decode.skipSteps8 3 0 vSProjBody with
    | some (d', b') => Decode.skipSteps 7 d' b' | none => none) = some (0, 0x0b :: Decode.dropFast 61 vSProjBody) := rfl
private theorem v_hskipConst8 : (match Decode.skipSteps8 40 0 vSConstBody with
    | some (d', b') => Decode.skipSteps 7 d' b' | none => none) = some (0, 0x0b :: Decode.dropFast 609 vSConstBody) := rfl
private theorem v_hskip8 : (match Decode.skipSteps8 93 0 vS0 with
    | some (d', b') => Decode.skipSteps 7 d' b' | none => none) = some (0, 0x0b :: vSAfterBlock2) := rfl

/-- **Composable Prefix Decoding of `VERIFY_PROFILE=1` 2,793-Byte `$whnf_eval` (`GeneratedVerify.spec_183`)**:
    Produces the exact same `whnfEvalStructuredInstrs` decomposition as `decode_whnf_eval_core`
    with zero heartbeat overrides (bytes 0..1499 are byte-for-byte identical!). -/
theorem decode_verify_whnf_eval_core {body : FuncBody}
    (hdec : Decode.decodeBody GeneratedVerify.spec_183.rawBytes = some body) :
    ∃ (projBody constBody loopRest afterLoop : List Instr),
      body = ⟨58, whnfEvalStructuredInstrs projBody constBody loopRest afterLoop⟩ := by
  have hloc : Decode.decodeLocals vRaw183 = some (58, vRaw183.drop 3) := rfl
  obtain ⟨hnl, f0, hd0⟩ := Decode.decodeBody_elim hdec hloc
  have hp1 : Decode.decodePrefix (vRaw183.drop 3) 8 10 = some ([
      .localGet 0, .localSet 2, .globalGet 9, .localSet 3,
      .i32Const 0, .localSet 4, .i32Const 0, .localSet 6
    ], (vRaw183.drop 3).drop 16) := rfl
  obtain ⟨rest1, f1, hinstrs1, hd1⟩ := Decode.decodeInstrs_of_decodePrefix hp1 hd0
  have hsLoop : (vRaw183.drop 3).drop 16 = 0x03 :: 0x40 :: ((vRaw183.drop 3).drop 16).drop 2 := rfl
  rw [hsLoop] at hd1
  obtain ⟨loopBody, afterLoop, _, f2, _, hrest1, hdLoop, _⟩ :=
    Decode.decodeInstrs_loop_head (bt := .empty) rfl hd1
  have hsLoopBody : ((vRaw183.drop 3).drop 16).drop 2 = 0x02 :: 0x40 :: vS0 := rfl
  rw [hsLoopBody] at hdLoop
  obtain ⟨blockBody, afterBlock, _, f3, f4, hloopBody, hdBlock, hdAfterBlock⟩ :=
    Decode.decodeInstrs_block_head (bt := .empty) rfl hdLoop
  have hpPhaseA : Decode.decodePrefix vS0 3 160 = some ([
      .localGet 6, .i32Eqz, .ifElse .empty whnfPhaseAInstrs []
    ], vS0.drop 223) := rfl
  obtain ⟨blockRest1, f5, hblockBody, hdPhaseBHead⟩ := Decode.decodeInstrs_of_decodePrefix hpPhaseA hdBlock
  have hpPhaseBHdr : Decode.decodePrefix (vS0.drop 223) 3 10 = some ([
      .localGet 6, .i32Const 2, .i32Ne
    ], (vS0.drop 223).drop 5) := rfl
  obtain ⟨blockRest2, f6, hblockRest1, hdPhaseBIf⟩ := Decode.decodeInstrs_of_decodePrefix hpPhaseBHdr hdPhaseBHead
  have hsPhaseBIf : (vS0.drop 223).drop 5 = 0x04 :: 0x40 :: vSPhaseBBody := rfl
  rw [hsPhaseBIf] at hdPhaseBIf
  have hskipPB : Decode.skipSteps (8 * 74 + 2) 0 vSPhaseBBody = some (0, 0x0b :: vSEpilogue) := by
    rw [Decode.skipSteps_add (8 * 74) 2, ← Decode.skipSteps8_eq 74 0 vSPhaseBBody]; exact v_hskipPB8
  obtain ⟨phaseBThen, epilogueInstrs, f7, f8, hblockRest2, hdPhaseBThen, hdEpilogue⟩ :=
    decodeInstrs_if_no_else_v (bt := .empty) rfl hdPhaseBIf hskipPB
  have hsPhaseBBody : vSPhaseBBody = 0x02 :: 0x40 :: vSDoneBody := rfl
  rw [hsPhaseBBody] at hdPhaseBThen
  obtain ⟨doneBody, phaseBRest, _, f9, f9b, hphaseBThen, hdDone, hdPhaseBRest⟩ :=
    Decode.decodeInstrs_block_head (bt := .empty) rfl hdPhaseBThen
  have hsDoneBody : vSDoneBody = 0x03 :: 0x40 :: vSMainBody := rfl
  rw [hsDoneBody] at hdDone
  obtain ⟨mainBody, doneRest, _, f10, f10b, hdoneBody, hdMain, hdDoneRest⟩ :=
    Decode.decodeInstrs_loop_head (bt := .empty) rfl hdDone
  have hskipMain : Decode.skipSteps (8 * 73 + 6) 0 vSMainBody = some (0, 0x0b :: Decode.dropFast 1097 vSMainBody) := by
    rw [Decode.skipSteps_add (8 * 73) 6, ← Decode.skipSteps8_eq 73 0 vSMainBody]; exact v_hskipMain8
  have ⟨_, hrAfterMain⟩ := Decode.decodeInstrs_skipSteps_eq hdMain hskipMain (by decide)
  rw [hrAfterMain] at hdDoneRest
  have hsAfterMain : Decode.dropFast 1097 vSMainBody = 0x0b :: (Decode.dropFast 1097 vSMainBody).drop 1 := rfl
  rw [hsAfterMain] at hdDoneRest
  have hdoneRestNil : doneRest = [] := by
    cases f10b with | zero => simp [Decode.decodeInstrs] at hdDoneRest | succ _ =>
      simp only [Decode.decodeInstrs, show ((0x0b : UInt8) == 0x0b || (0x0b : UInt8) == 0x05) = true by decide,
        ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hdDoneRest; exact hdDoneRest.1.symm
  have hskipDone : Decode.skipSteps (8 * 74 + 0) 0 vSDoneBody = some (0, 0x0b :: Decode.dropFast 1100 vSDoneBody) := by
    rw [Decode.skipSteps_add (8 * 74) 0, ← Decode.skipSteps8_eq 74 0 vSDoneBody]; exact v_hskipDone8
  have ⟨_, hrAfterDone⟩ := Decode.decodeInstrs_skipSteps_eq hdDone hskipDone (by decide)
  rw [hrAfterDone] at hdPhaseBRest
  have hsAfterDone : Decode.dropFast 1100 vSDoneBody = 0x0b :: (Decode.dropFast 1100 vSDoneBody).drop 1 := rfl
  rw [hsAfterDone] at hdPhaseBRest
  have hphaseBRestNil : phaseBRest = [] := by
    cases f9b with | zero => simp [Decode.decodeInstrs] at hdPhaseBRest | succ _ =>
      simp only [Decode.decodeInstrs, show ((0x0b : UInt8) == 0x0b || (0x0b : UInt8) == 0x05) = true by decide,
        ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hdPhaseBRest; exact hdPhaseBRest.1.symm
  have hpUnwind : Decode.decodePrefix vSMainBody 10 60 = some (whnfUnwindInstrs, vSMainBody.drop 84) := rfl
  obtain ⟨mainAfterUnwind, f11, hmainBody, hdBeta⟩ := Decode.decodeInstrs_of_decodePrefix hpUnwind hdMain
  have hpBeta : Decode.decodePrefix (vSMainBody.drop 84) 4 160 = some (whnfBetaInstrs, (vSMainBody.drop 84).drop 241) := rfl
  obtain ⟨mainAfterBeta, f12, hmainAfterUnwind, hdZeta⟩ := Decode.decodeInstrs_of_decodePrefix hpBeta hdBeta
  have hpZeta : Decode.decodePrefix ((vSMainBody.drop 84).drop 241) 8 70 = some (whnfZetaFVarInstrs, ((vSMainBody.drop 84).drop 241).drop 85) := rfl
  obtain ⟨mainRest1, f13a, hmainAfterBeta, hdProjHead⟩ := Decode.decodeInstrs_of_decodePrefix hpZeta hdZeta
  have hpProjHdr : Decode.decodePrefix (((vSMainBody.drop 84).drop 241).drop 85) 3 10 =
      some ([.localGet 11, .i32Const 10, .i32Eq], (((vSMainBody.drop 84).drop 241).drop 85).drop 5) := rfl
  obtain ⟨mainAfterProjHdr, f13b, hmainRest1, hdProjIf⟩ := Decode.decodeInstrs_of_decodePrefix hpProjHdr hdProjHead
  have hsProjIf : (((vSMainBody.drop 84).drop 241).drop 85).drop 5 = 0x04 :: 0x40 :: vSProjBody := rfl
  rw [hsProjIf] at hdProjIf
  have hskipProj : Decode.skipSteps (8 * 3 + 7) 0 vSProjBody = some (0, 0x0b :: Decode.dropFast 61 vSProjBody) := by
    rw [Decode.skipSteps_add (8 * 3) 7, ← Decode.skipSteps8_eq 3 0 vSProjBody]; exact v_hskipProj8
  obtain ⟨projBody, mainAfterProj, _, f13c, hmainAfterProjHdr, _, hdConstHead⟩ :=
    decodeInstrs_if_no_else_v (bt := .empty) rfl hdProjIf hskipProj
  have hpConstHdr : Decode.decodePrefix (Decode.dropFast 61 vSProjBody) 3 10 =
      some ([.localGet 11, .i32Const 3, .i32Eq], (Decode.dropFast 61 vSProjBody).drop 5) := rfl
  obtain ⟨mainAfterConstHdr, f13d, hmainAfterProj, hdConstIf⟩ := Decode.decodeInstrs_of_decodePrefix hpConstHdr hdConstHead
  have hsConstIf : (Decode.dropFast 61 vSProjBody).drop 5 = 0x04 :: 0x40 :: vSConstBody := rfl
  rw [hsConstIf] at hdConstIf
  have hskipConst : Decode.skipSteps (8 * 40 + 7) 0 vSConstBody = some (0, 0x0b :: Decode.dropFast 609 vSConstBody) := by
    rw [Decode.skipSteps_add (8 * 40) 7, ← Decode.skipSteps8_eq 40 0 vSConstBody]; exact v_hskipConst8
  obtain ⟨constBody, mainTrail, _, f13e, hmainAfterConstHdr, _, hdBr1⟩ :=
    decodeInstrs_if_no_else_v (bt := .empty) rfl hdConstIf hskipConst
  have hpBr1 : Decode.decodePrefix (Decode.dropFast 609 vSConstBody) 1 5 =
      some ([.br 1], 0x0b :: ((Decode.dropFast 609 vSConstBody).drop 2).drop 1) := rfl
  obtain ⟨trailRest, f13f, hmainTrail, hdMainEnd⟩ := Decode.decodeInstrs_of_decodePrefix hpBr1 hdBr1
  have htrailRestNil : trailRest = [] := by
    cases f13f with | zero => simp [Decode.decodeInstrs] at hdMainEnd | succ _ =>
      simp only [Decode.decodeInstrs, show ((0x0b : UInt8) == 0x0b || (0x0b : UInt8) == 0x05) = true by decide,
        ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hdMainEnd; exact hdMainEnd.1.symm
  have hpEpi : Decode.decodePrefix vSEpilogue 5 60 = some (whnfEpilogueInstrs, 0x0b :: vSEpilogue.drop 68) := rfl
  obtain ⟨epiRest, f13, hepiInstrs, hdEpiEnd⟩ := Decode.decodeInstrs_of_decodePrefix hpEpi hdEpilogue
  have hepiRestNil : epiRest = [] := by
    cases f13 with | zero => simp [Decode.decodeInstrs] at hdEpiEnd | succ _ =>
      simp only [Decode.decodeInstrs, show ((0x0b : UInt8) == 0x0b || (0x0b : UInt8) == 0x05) = true by decide,
        ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hdEpiEnd; exact hdEpiEnd.1.symm
  have hskip : Decode.skipSteps (8 * 93 + 7) 0 vS0 = some (0, 0x0b :: vSAfterBlock2) := by
    rw [Decode.skipSteps_add (8 * 93) 7, ← Decode.skipSteps8_eq 93 0 vS0]; exact v_hskip8
  have ⟨_, hrAfterBlock⟩ := Decode.decodeInstrs_skipSteps_eq hdBlock hskip (by decide)
  rw [hrAfterBlock] at hdAfterBlock
  have hp4 : Decode.decodePrefix vSAfterBlock2 3 10 = some ([
      .localGet 4, .i32Eqz, .ifElse .empty [.localGet 14, .ret] []
    ], vSAfterBlock2.drop 9) := rfl
  obtain ⟨loopRest, _, hafterBlock, _⟩ := Decode.decodeInstrs_of_decodePrefix hp4 hdAfterBlock
  cases body with | mk numLocals instrs =>
    simp only at hnl hinstrs1; subst hnl
    refine ⟨projBody, constBody, loopRest, afterLoop, ?_⟩
    rw [hinstrs1, hrest1, hloopBody, hblockBody, hblockRest1, hblockRest2,
        hphaseBThen, hphaseBRestNil, hdoneBody, hdoneRestNil, hmainBody, hmainAfterUnwind, hmainAfterBeta,
        hmainRest1, hmainAfterProjHdr, hmainAfterProj, hmainAfterConstHdr,
        hmainTrail, htrailRestNil, hepiInstrs, hepiRestNil, hafterBlock]
    simp [whnfEvalStructuredInstrs, List.append_assoc]

-- =============================================================================
-- 3. Auxiliary Helper Bundle (`WhnfEvalAuxOps`) for `$whnf_eval` in `PWPn`
-- =============================================================================

/-- Uniform outer `$dispatch` loop invariant for `$whnf_eval` (`spec_183`):
    every active frame (whether `fp = 0` or `fp ≠ 0`) carries a valid expression and
    `KnotFrame A0 A`; when `fp = 0`, its expression is def-eq to `A0.denoteExpr e0`. -/
def WhnfDispInv {m0 : ByteMem} {g0 : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (Inv : KnotInv env) (A0 : ArenaValid m0 g0 env lctx) (e0 : UInt32) : StatePred := fun s =>
  ∃ (A : ArenaValid s.mem s.globals env lctx), KnotFrame A0 A ∧ Inv A ∧ s.stack = [] ∧
    s.locals 2 = e0 ∧
    (s.locals 6 = 0 → A.exprValid (s.locals 0) ∧
      (s.locals 4 = 0 → Spec.IsDefEq env lctx (A0.denoteExpr e0) (A.denoteExpr (s.locals 0)))) ∧
    (s.locals 6 ≠ 0 → A.exprValid (s.locals 8) ∧ A.exprValid (s.locals 10) ∧
      (∃ args, SpaArgsLayout A (s.locals 9) (s.globals 9) args ∧
        Spec.IsDefEq env lctx (A.denoteExpr (s.locals 8)) (VExpr.mkAppList (A.denoteExpr (s.locals 10)) args)) ∧
      (s.locals 4 = 0 → Spec.IsDefEq env lctx (A0.denoteExpr e0) (A.denoteExpr (s.locals 8))))

/-- Work Stack A argument spine invariant above `baseSp`:
    every pushed argument `args[k]` is valid in `A` and `mkAppList cur args` is def-eq to `orig_e`. -/
def WhnfMainState {m0 m : ByteMem} {g0 g : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (Inv : KnotInv env) (A0 : ArenaValid m0 g0 env lctx) (A : ArenaValid m g env lctx)
    (e0 : UInt32) (locs : Nat → UInt32) : Prop :=
  KnotFrame A0 A ∧ Inv A ∧ locs 2 = e0 ∧
  A.exprValid (locs 8) ∧ A.exprValid (locs 10) ∧
  (locs 4 = 0 → Spec.IsDefEq env lctx (A0.denoteExpr e0) (A.denoteExpr (locs 8))) ∧
  ∃ args : List VExpr,
    SpaArgsLayout A (locs 9) (g 9) args ∧
    Spec.IsDefEq env lctx (A.denoteExpr (locs 8)) (VExpr.mkAppList (A.denoteExpr (locs 10)) args)

/-- Explicit, minimal auxiliary helper contracts for `$whnf_eval` (`spec_183`) in `PWPn`
    over `KnotFrame`, parameterized by `envM` (works on BOTH `allKernelEnv` and `verifyKernelEnv`). -/
structure WhnfEvalAuxOps (envM : ModuleEnv) (env : VEnv) (Inv : KnotInv env) where
  hWhnfCache : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → WhnfCacheValid A
  hScratchMod : ∀ {m m' : ByteMem} {g g' : Nat → UInt32} {lctx} (A : ArenaValid m g env lctx), Inv A →
    m'.sizeBytes = m.sizeBytes →
    (∀ x : UInt32, ¬ WhnfScratchRegion x.toNat → m'.read8 x = m.read8 x) →
    (∀ i : Nat, i ≠ 9 → i ≠ 10 → i ≠ 33 → i ≠ 34 → g' i = g i) →
    g' 10 = g 10 →
    (∀ x : UInt32, 0x3B000000 ≤ x.toNat → x.toNat < (g 10).toNat → m'.read8 x = m.read8 x) →
    ∃ A' : ArenaValid m' g' env lctx, KnotFrame A A' ∧ Inv A' ∧ A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr
  r2CtxFor_pwp : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ (e : UInt32), A.exprValid e →
    ∃ spec body, envM FuncId.r2_ctx_for = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
      spec.numParams = 1 ∧ spec.numResults = 1 ∧
      PWP envM body.instrs ⟨initLocals [e], g, m, []⟩
        (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
          st1.mem = m ∧ st1.globals = g ∧ r = r2CtxForKey m g e)
  spaPush_pwp : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A →
    ∀ (baseSp arg : UInt32) (args : List VExpr), A.exprValid arg → SpaArgsLayout A baseSp (g 9) args →
    ∃ spec body, envM FuncId.r2_spa_push = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
      spec.numParams = 1 ∧ spec.numResults = 1 ∧
      PWP envM body.instrs ⟨initLocals [arg], g, m, []⟩
        (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
          ∃ A1 : ArenaValid st1.mem st1.globals env lctx, KnotFrame A A1 ∧ Inv A1 ∧
            (r ≠ 0 → SpaArgsLayout A1 baseSp (st1.globals 9) (A.denoteExpr arg :: args)))
  rebuildApp_pwp : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A →
    ∀ (cur baseSp : UInt32) (args : List VExpr), A.exprValid cur → SpaArgsLayout A baseSp (g 9) args →
    ∃ spec body, envM FuncId.r2_rebuild_app = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
      spec.numParams = 2 ∧ spec.numResults = 1 ∧
      PWP envM body.instrs ⟨initLocals [cur, baseSp], g, m, []⟩
        (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
          ∃ A1 : ArenaValid st1.mem st1.globals env lctx, KnotFrame A A1 ∧ Inv A1 ∧
            A1.exprValid r ∧ A1.denoteExpr r = VExpr.mkAppList (A.denoteExpr cur) args)
  cacheStore_pwp : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A →
    ∀ (orig res ctx : UInt32), A.exprValid orig → A.exprValid res →
    Spec.IsDefEq env lctx (A.denoteExpr orig) (A.denoteExpr res) →
    ∃ spec body, envM FuncId.r2_whnf_cache_store = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
      spec.numParams = 3 ∧ spec.numResults = 0 ∧
      PWP envM body.instrs ⟨initLocals [orig, res, ctx], g, m, []⟩
        (fun cc st1 => (cc = .normal ∨ cc = .ret) → st1.stack = [] ∧
          ∃ A1 : ArenaValid st1.mem st1.globals env lctx, KnotFrame A A1 ∧ Inv A1)
  inst1_pwp : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A →
    ∀ (bd val spRec : UInt32) (args : List VExpr), A.exprValid bd → A.exprValid val → SpaArgsLayout A spRec (g 9) args →
    ∃ spec body, envM FuncId.expr_instantiate1 = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
      spec.numParams = 2 ∧ spec.numResults = 1 ∧
      PWP envM body.instrs ⟨initLocals [bd, val], g, m, []⟩
        (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
          ∃ A1 : ArenaValid st1.mem st1.globals env lctx, KnotFrame A A1 ∧ Inv A1 ∧
            SpaArgsLayout A1 spRec (st1.globals 9) args ∧
            A1.exprValid r ∧ A1.denoteExpr r = (A.denoteExpr bd).instantiate1 (A.denoteExpr val))
  lctxVal_sound : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A →
    ∀ (id : UInt32), 1 ≤ id.toNat → id ≤ g 6 →
      let v := m.read32 (lctxAddr id + 4)
      v ≠ 0 → A.exprValid v ∧ Spec.IsDefEq env lctx (.fvar id) (A.denoteExpr v)
  /-- Phase B sub-blocks (`whnfBetaInstrs`, `projBody`, `constBody`) preserving `WhnfMainState`
      (with `projBody`/`constBody` optionally pushing a WHNF frame via `.br 2` to outer `$dispatch`). -/
  hBetaBlock : ∀ (n : Nat) {m0 m g0 g lctx} (A0 : ArenaValid m0 g0 env lctx) (A : ArenaValid m g env lctx)
    (e0 : UInt32) (locs : Nat → UInt32) (Q : CtrlPred),
    WhnfMainState Inv A0 A e0 locs → locs 11 = (A.denoteExpr (locs 10)).tag →
    locs 12 = (g 9 - locs 9) >>> 2 →
    (∀ st' (A' : ArenaValid st'.mem st'.globals env lctx), WhnfMainState Inv A0 A' e0 st'.locals → st'.stack = [] →
      (st'.locals 11 = (A'.denoteExpr (st'.locals 10)).tag → Q .normal st') ∧ Q (.br 0) st' ∧ Q (.br 1) st') →
    PWPn envM n whnfBetaInstrs ⟨locs, g, m, []⟩ Q
  hProjConstBlock : ∀ (n : Nat) (projBody constBody : List Instr)
    {m0 m g0 g lctx} (A0 : ArenaValid m0 g0 env lctx) (A : ArenaValid m g env lctx)
    (e0 : UInt32) (locs : Nat → UInt32) (Q : CtrlPred),
    WhnfMainState Inv A0 A e0 locs →
    (∀ st' (A' : ArenaValid st'.mem st'.globals env lctx), WhnfMainState Inv A0 A' e0 st'.locals → st'.stack = [] →
      Q .normal st' ∧ Q (.br 0) st' ∧ Q (.br 1) st') →
    (∀ st', WhnfDispInv Inv A0 e0 st' → Q (.br 4) st') →
    PWPn envM n [.localGet 11, .i32Const 10, .i32Eq, .ifElse .empty projBody [],
      .localGet 11, .i32Const 3, .i32Eq, .ifElse .empty constBody [], .br 1] ⟨locs, g, m, []⟩ Q
  hLoopRest : ∀ (n : Nat) (loopRest : List Instr)
    {m0 m g0 g lctx} (A0 : ArenaValid m0 g0 env lctx) (A : ArenaValid m g env lctx)
    (e0 : UInt32) (locs : Nat → UInt32) (Q : CtrlPred),
    KnotFrame A0 A → Inv A → locs 2 = e0 → locs 4 ≠ 0 →
    (∀ st', WhnfDispInv Inv A0 e0 st' → Q (.br 0) st') →
    (∀ st', WhnfPost Inv A0 e0 .ret st' → Q .ret st') →
    PWPn envM n loopRest ⟨locs, g, m, []⟩ Q

end Proofs.VerifyProfile
