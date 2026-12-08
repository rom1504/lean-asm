import Wasm.Decode
import Generated.AllKernelBytes
import Generated.VerticalBytes

/-!
  `Proofs.WhnfDefEqSound.WhnfDecode` — Fast Composable Bytecode Decoding for WHNF Engine.

  Decodes the real 2,798-byte Wasm32 `$whnf_eval` (func 183) through Phase A (fast-path +
  2-way WHNF cache probe), Phase B (MData/App unwind, single & multi-Lam beta reduction,
  LetE zeta reduction, FVar local-let zeta reduction), Epilogue (`$r2_rebuild_app` +
  `$r2_whnf_cache_store`), and Phase C (`fp == 0` return), using `Decode.decodePrefix` +
  `Decode.skipSteps8` in milliseconds with zero heartbeat overrides.

  Also decodes `$whnf_core` (184), `$whnf` (187), `$r2_spa_push` (149),
  `$r2_rebuild_app` (152), `$r2_expr_b`..`$r2_expr_d` (125..127), `$lctx_get_val` (19).
-/

namespace Proofs.WhnfDefEqSound

open Wasm Generated.All Generated.Vertical

-- =============================================================================
-- 1. Small Helper Function Decodings (Real Wasm32 Bytecode, `:= rfl`)
-- =============================================================================

def whnfCoreInstrs : List Instr :=
  [.localGet 0, .i32Const 0, .call FuncId.whnf_eval]

theorem decode_whnf_core :
    Decode.decodeBody rawBody_whnf_core = some ⟨0, whnfCoreInstrs⟩ := rfl

def whnfInstrs : List Instr :=
  [.localGet 0, .i32Const 1, .call FuncId.whnf_eval]

theorem decode_whnf :
    Decode.decodeBody rawBody_whnf = some ⟨0, whnfInstrs⟩ := rfl

def r2SpaPushInstrs : List Instr := [
  .globalGet 9, .localSet 1,
  .localGet 1, .i32Const 0x3afffff0, .i32GeU,
  .ifElse .empty [.i32Const 13, .localGet 1, .localGet 0, .call FuncId.set_error, .i32Const 0, .ret] [],
  .localGet 1, .localGet 0, .i32Store 2 0,
  .localGet 1, .i32Const 4, .i32Add, .globalSet 9,
  .i32Const 1
]

theorem decode_r2_spa_push :
    Decode.decodeBody spec_149.rawBytes = some ⟨1, r2SpaPushInstrs⟩ := rfl

def r2RebuildAppInstrs : List Instr := [
  .block .empty [
    .loop .empty [
      .globalGet 9, .localGet 1, .i32LeU, .brIf 1,
      .globalGet 9, .i32Const 4, .i32Sub, .globalSet 9,
      .localGet 0, .globalGet 9, .i32Load 2 0, .call FuncId.expr_mk_app, .localSet 0,
      .br 0
    ]
  ],
  .localGet 0
]

theorem decode_r2_rebuild_app :
    Decode.decodeBody spec_152.rawBytes = some ⟨0, r2RebuildAppInstrs⟩ := rfl

def lctxGetValInstrs : List Instr :=
  [.i32Const 0x39000004, .localGet 0, .i32Const 4, .i32Shl, .i32Add, .i32Load 2 0]

theorem decode_lctx_get_val :
    Decode.decodeBody rawBody_lctx_get_val = some ⟨0, lctxGetValInstrs⟩ := rfl

theorem decode_r2_expr_b :
    Decode.decodeBody rawBody_r2_expr_b = some ⟨0,
      [.i32Const 0x06800008, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]⟩ := rfl

theorem decode_r2_expr_c :
    Decode.decodeBody rawBody_r2_expr_c = some ⟨0,
      [.i32Const 0x0680000C, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]⟩ := rfl

theorem decode_r2_expr_d :
    Decode.decodeBody rawBody_r2_expr_d = some ⟨0,
      [.i32Const 0x06800010, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]⟩ := rfl

-- =============================================================================
-- 2. Structured ASTs for Real 2,798-Byte `$whnf_eval` (func 183)
-- =============================================================================

/-- Phase A of `$whnf_eval`: null check, syntactic WHNF fast-path, 2-way WHNF cache probe,
    and initialization of `orig_e`, `base_sp`, `cur`, `reduced`. -/
def whnfPhaseAInstrs : List Instr := [
  .localGet 0, .i32Eqz,
  .ifElse .empty [.i32Const 0, .localSet 14, .br 2] [],
  .i32Const 0x365, .i32Const 1, .localGet 0, .call FuncId.r2_expr_tag, .i32Shl, .i32And,
  .ifElse .empty [.localGet 0, .localSet 14, .br 2] [],
  .i32Const 0, .localSet 19,
  .i32Const 0, .localSet 22,
  .i32Const 0, .localSet 20,
  .localGet 1,
  .ifElse .empty [
    .localGet 0, .call FuncId.r2_ctx_for, .localSet 22,
    .localGet 0, .i32Const 0x9e3779b1, .i32Mul,
    .localGet 22, .i32Const 0x85ebca6b, .i32Mul, .i32Xor, .localSet 23,
    .localGet 23, .localGet 23, .i32Const 16, .i32ShrU, .i32Xor,
    .i32Const 0x1fff, .i32And, .localSet 24,
    .i32Const 0x35000000, .localGet 24, .i32Const 5, .i32Shl, .i32Add, .localSet 25,
    .localGet 25, .i32Const 16, .i32Add, .localSet 26,
    .localGet 25, .i32Load 2 0, .localGet 0, .i32Eq,
    .ifElse .empty [
      .localGet 25, .i32Load 2 12, .localGet 22, .i32Eq,
      .localGet 25, .i32Load 2 8, .call FuncId.cache_epoch_valid, .i32And,
      .ifElse .empty [.localGet 25, .i32Load 2 4, .localSet 14, .br 4] []
    ] [],
    .localGet 26, .i32Load 2 0, .localGet 0, .i32Eq,
    .ifElse .empty [
      .localGet 26, .i32Load 2 12, .localGet 22, .i32Eq,
      .localGet 26, .i32Load 2 8, .call FuncId.cache_epoch_valid, .i32And,
      .ifElse .empty [.localGet 26, .i32Load 2 4, .localSet 14, .br 4] []
    ] [],
    .globalGet 33, .localSet 20,
    .i32Const 0, .globalSet 33,
    .i32Const 1, .localSet 19
  ] [],
  .localGet 0, .localSet 8,
  .globalGet 9, .localSet 9,
  .localGet 0, .localSet 10,
  .i32Const 0, .localSet 13
]

/-- Phase B unwind loop: strips `MData (11)` and pushes `App (4)` args onto Work Stack A. -/
def whnfUnwindInstrs : List Instr := [
  .block .empty [
    .loop .empty [
      .localGet 10, .call FuncId.r2_expr_tag, .localSet 11,
      .localGet 11, .i32Const 11, .i32Eq,
      .ifElse .empty [
        .localGet 10, .call FuncId.r2_expr_a, .localSet 10,
        .i32Const 1, .localSet 13,
        .br 1
      ] [],
      .localGet 11, .i32Const 4, .i32Eq,
      .ifElse .empty [
        .localGet 10, .call FuncId.r2_expr_b, .call FuncId.r2_spa_push, .i32Eqz,
        .ifElse .empty [.localGet 3, .globalSet 9, .localGet 2, .ret] [],
        .localGet 10, .call FuncId.r2_expr_a, .localSet 10,
        .br 1
      ] [],
      .br 1
    ]
  ],
  .globalGet 9, .localGet 9, .i32Sub, .i32Const 2, .i32ShrU, .localSet 12,
  .localGet 10, .call FuncId.r2_expr_tag, .localSet 11
]

/-- Phase B Beta reduction (`Lam`, tag 5): single-beta via `$expr_instantiate1` and
    multi-Lam batch beta via `$r2_inst_rev_closed`. -/
def whnfBetaInstrs : List Instr := [
  .localGet 11, .i32Const 5, .i32Eq,
  .ifElse .empty [
    .localGet 12, .i32Const 0, .i32GtU,
    .ifElse .empty [
      .localGet 12, .i32Const 1, .i32Eq,
      .localGet 10, .call FuncId.r2_expr_c, .call FuncId.r2_expr_tag, .i32Const 5, .i32Ne, .i32Or,
      .i32Const 0x06800014, .localGet 10, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0, .i32Eqz, .i32Or,
      .ifElse .empty [
        .globalGet 9, .i32Const 4, .i32Sub, .globalSet 9,
        .globalGet 9, .i32Load 2 0, .localSet 15,
        .localGet 10, .call FuncId.r2_expr_c, .localGet 15, .call FuncId.expr_instantiate1, .localSet 10,
        .i32Const 1, .localSet 13,
        .i32Const 0x18, .call FuncId.stat_inc,
        .br 3
      ] [],
      .globalGet 10, .localSet 34,
      .i32Const 0, .localSet 50,
      .block .empty [
        .loop .empty [
          .localGet 50, .localGet 12, .i32GeU, .brIf 1,
          .localGet 10, .call FuncId.r2_expr_tag, .i32Const 5, .i32Ne, .brIf 1,
          .globalGet 10, .i32Const 0x3bfffff0, .i32GeU, .brIf 1,
          .globalGet 9, .i32Const 4, .i32Sub, .i32Load 2 0, .localSet 15,
          .localGet 15, .call FuncId.r2_expr_lbr, .i32Const 0, .i32Ne, .brIf 1,
          .globalGet 9, .i32Const 4, .i32Sub, .globalSet 9,
          .globalGet 10, .localGet 15, .i32Store 2 0,
          .globalGet 10, .i32Const 4, .i32Add, .globalSet 10,
          .localGet 10, .call FuncId.r2_expr_c, .localSet 10,
          .localGet 50, .i32Const 1, .i32Add, .localSet 50,
          .br 0
        ]
      ],
      .localGet 50, .i32Eqz,
      .ifElse .empty [
        .globalGet 9, .i32Const 4, .i32Sub, .globalSet 9,
        .globalGet 9, .i32Load 2 0, .localSet 15,
        .localGet 10, .call FuncId.r2_expr_c, .localGet 15, .call FuncId.expr_instantiate1, .localSet 10
      ] [
        .localGet 10, .localGet 34, .localGet 50, .i32Const 0, .call FuncId.r2_inst_rev_closed, .localSet 10,
        .localGet 34, .globalSet 10
      ],
      .i32Const 1, .localSet 13,
      .i32Const 0x18, .call FuncId.stat_inc,
      .br 2
    ] [],
    .br 2
  ] []
]

/-- Phase B Zeta reduction (`LetE`, tag 7) and local-let `FVar` (tag 1). -/
def whnfZetaFVarInstrs : List Instr := [
  .localGet 11, .i32Const 7, .i32Eq,
  .ifElse .empty [
    .localGet 10, .call FuncId.r2_expr_d,
    .localGet 10, .call FuncId.r2_expr_c,
    .call FuncId.expr_instantiate1, .localSet 10,
    .i32Const 1, .localSet 13,
    .i32Const 0x18, .call FuncId.stat_inc,
    .br 1
  ] [],
  .localGet 11, .i32Const 1, .i32Eq,
  .ifElse .empty [
    .localGet 10, .call FuncId.r2_expr_a, .localSet 15,
    .localGet 15, .i32Const 1, .i32GeU,
    .localGet 15, .globalGet 6, .i32LeU, .i32And,
    .ifElse .empty [
      .localGet 15, .call FuncId.lctx_get_val, .localSet 15,
      .localGet 15,
      .ifElse .empty [
        .localGet 15, .localSet 10,
        .i32Const 1, .localSet 13,
        .i32Const 0x18, .call FuncId.stat_inc,
        .br 3
      ] []
    ] [],
    .br 2
  ] []
]

/-- Epilogue of `$frame_return`: rebuild app spine (if `reduced != 0`) and optional
    2-way WHNF cache store (if `do_cache != 0`). -/
def whnfEpilogueInstrs : List Instr := [
  .localGet 13, .i32Eqz,
  .ifElse .empty [
    .localGet 9, .globalSet 9,
    .localGet 8, .localSet 14
  ] [
    .localGet 10, .localGet 9, .call FuncId.r2_rebuild_app, .localSet 14
  ],
  .localGet 19,
  .ifElse .empty [
    .globalGet 33, .localSet 21,
    .localGet 20, .localGet 21, .i32Or, .globalSet 33,
    .localGet 21, .i32Eqz,
    .localGet 22, .i32Eqz,
    .localGet 8, .call FuncId.r2_ctx_for, .localGet 22, .i32Eq, .i32Or, .i32And,
    .ifElse .empty [
      .localGet 8, .localGet 14, .localGet 22, .call FuncId.r2_whnf_cache_store
    ] []
  ] []
]

private theorem decodeInstrs_if_no_else {rest r1 rEnd sAfter : List UInt8} {bt : BlockType}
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
      rcases p1 with ⟨thenBody, t1, rMid⟩
      rw [h1] at hd
      have ⟨ht1, hrMid⟩ := Decode.decodeInstrs_skipSteps_eq h1 hskip (by decide)
      subst ht1; rw [hrMid] at hd h1
      simp only at hd
      cases h2 : Decode.decodeInstrs sAfter f with
      | none => rw [h2] at hd; cases hd
      | some p2 =>
        rcases p2 with ⟨more, t2, rEnd'⟩
        rw [h2] at hd
        simp only [Option.some.injEq, Prod.mk.injEq] at hd
        rcases hd with ⟨rfl, rfl, rfl⟩
        exact ⟨thenBody, more, f, f, rfl, h1, h2⟩

/--
  **Composable Prefix Decoding of Real 2,798-Byte `$whnf_eval` (func 183)**:
  Decodes the full preamble, Phase A (fast-path + 2-way WHNF cache probe), Phase B
  (MData/App unwind, single & multi-Lam beta, LetE zeta, FVar local-let zeta), Epilogue
  (`$r2_rebuild_app` + `$r2_whnf_cache_store`), and Phase C (`fp == 0` return), using
  `Decode.decodePrefix` + `Decode.skipSteps8` with zero heartbeat overrides!
-/
theorem decode_whnf_eval_core {body : FuncBody}
    (hdec : Decode.decodeBody rawBody_whnf_eval = some body) :
    ∃ (projBody constBody loopRest afterLoop : List Instr),
      body = ⟨58,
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
        afterLoop⟩ := by
  -- Step 1: Decode locals (3 bytes) and preamble (16 bytes)
  let sExpr := rawBody_whnf_eval.drop 3
  have hloc : Decode.decodeLocals rawBody_whnf_eval = some (58, sExpr) := rfl
  obtain ⟨hnl, f0, hd0⟩ := Decode.decodeBody_elim hdec hloc
  let sLoop := sExpr.drop 16
  have hp1 : Decode.decodePrefix sExpr 8 10 = some ([
      .localGet 0, .localSet 2,
      .globalGet 9, .localSet 3,
      .i32Const 0, .localSet 4,
      .i32Const 0, .localSet 6
    ], sLoop) := rfl
  obtain ⟨rest1, f1, hinstrs1, hd1⟩ := Decode.decodeInstrs_of_decodePrefix hp1 hd0
  -- Step 2: Unpack `.loop .empty` and `.block .empty`
  let sLoopBody := sLoop.drop 2
  have hsLoop : sLoop = 0x03 :: 0x40 :: sLoopBody := rfl
  rw [hsLoop] at hd1
  obtain ⟨loopBody, afterLoop, rAfterLoop, f2, _, hrest1, hdLoop, _⟩ :=
    Decode.decodeInstrs_loop_head (bt := .empty) (r1 := sLoopBody) rfl hd1
  let s0 := sLoopBody.drop 2
  have hsLoopBody : sLoopBody = 0x02 :: 0x40 :: s0 := rfl
  rw [hsLoopBody] at hdLoop
  obtain ⟨blockBody, afterBlock, rAfterBlock, f3, f4, hloopBody, hdBlock, hdAfterBlock⟩ :=
    Decode.decodeInstrs_block_head (bt := .empty) (r1 := s0) rfl hdLoop
  -- Step 3: Decode Phase A (`localGet 6, i32Eqz, ifElse whnfPhaseAInstrs []`)
  let sAfterPhaseA := s0.drop 223
  have hpPhaseA : Decode.decodePrefix s0 3 160 = some ([
      .localGet 6, .i32Eqz, .ifElse .empty whnfPhaseAInstrs []
    ], sAfterPhaseA) := rfl
  obtain ⟨blockRest1, f5, hblockBody, hdPhaseBHead⟩ :=
    Decode.decodeInstrs_of_decodePrefix hpPhaseA hdBlock
  -- Step 4: Decode Phase B header (`localGet 6, i32Const 2, i32Ne, ifElse ... []`)
  let sPhaseBIf := sAfterPhaseA.drop 5
  have hpPhaseBHdr : Decode.decodePrefix sAfterPhaseA 3 10 = some ([
      .localGet 6, .i32Const 2, .i32Ne
    ], sPhaseBIf) := rfl
  obtain ⟨blockRest2, f6, hblockRest1, hdPhaseBIf⟩ :=
    Decode.decodeInstrs_of_decodePrefix hpPhaseBHdr hdPhaseBHead
  let sPhaseBBody := sPhaseBIf.drop 2
  have hsPhaseBIf : sPhaseBIf = 0x04 :: 0x40 :: sPhaseBBody := rfl
  rw [hsPhaseBIf] at hdPhaseBIf
  -- Skip from `sPhaseBBody` to `0x0b :: sEpilogue` using `skipSteps8` (74*8 + 2 = 594 steps)
  let sEpilogue := Decode.dropFast 1103 sPhaseBBody
  have hskipPB8 : (match Decode.skipSteps8 74 0 sPhaseBBody with
      | some (d', b') => Decode.skipSteps 2 d' b'
      | none => none) = some (0, 0x0b :: sEpilogue) := rfl
  have hskipPB : Decode.skipSteps (8 * 74 + 2) 0 sPhaseBBody = some (0, 0x0b :: sEpilogue) := by
    rw [Decode.skipSteps_add (8 * 74) 2, ← Decode.skipSteps8_eq 74 0 sPhaseBBody]
    exact hskipPB8
  obtain ⟨phaseBThen, epilogueInstrs, f7, f8, hblockRest2, hdPhaseBThen, hdEpilogue⟩ :=
    decodeInstrs_if_no_else (bt := .empty) (r1 := sPhaseBBody) rfl hdPhaseBIf hskipPB
  -- Step 5: Unpack `.block .empty ($done)` and `.loop .empty ($main)` inside `phaseBThen`
  let sDoneBody := sPhaseBBody.drop 2
  have hsPhaseBBody : sPhaseBBody = 0x02 :: 0x40 :: sDoneBody := rfl
  rw [hsPhaseBBody] at hdPhaseBThen
  obtain ⟨doneBody, phaseBRest, rAfterDone, f9, f9b, hphaseBThen, hdDone, hdPhaseBRest⟩ :=
    Decode.decodeInstrs_block_head (bt := .empty) (r1 := sDoneBody) rfl hdPhaseBThen
  let sMainBody := sDoneBody.drop 2
  have hsDoneBody : sDoneBody = 0x03 :: 0x40 :: sMainBody := rfl
  rw [hsDoneBody] at hdDone
  obtain ⟨mainBody, doneRest, rAfterMain, f10, f10b, hdoneBody, hdMain, hdDoneRest⟩ :=
    Decode.decodeInstrs_loop_head (bt := .empty) (r1 := sMainBody) rfl hdDone
  -- Show `doneRest = []` and `phaseBRest = []` via `skipSteps8`
  let sAfterMain := Decode.dropFast 1097 sMainBody
  have hskipMain8 : (match Decode.skipSteps8 73 0 sMainBody with
      | some (d', b') => Decode.skipSteps 6 d' b' | none => none) = some (0, 0x0b :: sAfterMain) := rfl
  have hskipMain : Decode.skipSteps (8 * 73 + 6) 0 sMainBody = some (0, 0x0b :: sAfterMain) := by
    rw [Decode.skipSteps_add (8 * 73) 6, ← Decode.skipSteps8_eq 73 0 sMainBody]; exact hskipMain8
  have ⟨_, hrAfterMain⟩ := Decode.decodeInstrs_skipSteps_eq hdMain hskipMain (by decide)
  rw [hrAfterMain] at hdDoneRest
  have hsAfterMain : sAfterMain = 0x0b :: sAfterMain.drop 1 := rfl
  rw [hsAfterMain] at hdDoneRest
  have hdoneRestNil : doneRest = [] := by
    cases f10b with
    | zero => simp [Decode.decodeInstrs] at hdDoneRest
    | succ _ =>
      simp only [Decode.decodeInstrs] at hdDoneRest
      have h0b : ((0x0b : UInt8) == 0x0b || (0x0b : UInt8) == 0x05) = true := by decide
      rw [h0b] at hdDoneRest; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hdDoneRest
      exact hdDoneRest.1.symm
  let sAfterDone := Decode.dropFast 1100 sDoneBody
  have hskipDone8 : (match Decode.skipSteps8 74 0 sDoneBody with
      | some (d', b') => Decode.skipSteps 0 d' b' | none => none) = some (0, 0x0b :: sAfterDone) := rfl
  have hskipDone : Decode.skipSteps (8 * 74 + 0) 0 sDoneBody = some (0, 0x0b :: sAfterDone) := by
    rw [Decode.skipSteps_add (8 * 74) 0, ← Decode.skipSteps8_eq 74 0 sDoneBody]; exact hskipDone8
  have ⟨_, hrAfterDone⟩ := Decode.decodeInstrs_skipSteps_eq hdDone hskipDone (by decide)
  rw [hrAfterDone] at hdPhaseBRest
  have hsAfterDone : sAfterDone = 0x0b :: sAfterDone.drop 1 := rfl
  rw [hsAfterDone] at hdPhaseBRest
  have hphaseBRestNil : phaseBRest = [] := by
    cases f9b with
    | zero => simp [Decode.decodeInstrs] at hdPhaseBRest
    | succ _ =>
      simp only [Decode.decodeInstrs] at hdPhaseBRest
      have h0b : ((0x0b : UInt8) == 0x0b || (0x0b : UInt8) == 0x05) = true := by decide
      rw [h0b] at hdPhaseBRest; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hdPhaseBRest
      exact hdPhaseBRest.1.symm
  -- Step 6: Decode Unwind + Beta + Zeta/FVar prefix inside `mainBody`
  let sAfterUnwind := sMainBody.drop 84
  have hpUnwind : Decode.decodePrefix sMainBody 10 60 = some (whnfUnwindInstrs, sAfterUnwind) := rfl
  obtain ⟨mainAfterUnwind, f11, hmainBody, hdBeta⟩ :=
    Decode.decodeInstrs_of_decodePrefix hpUnwind hdMain
  let sAfterBeta := sAfterUnwind.drop 241
  have hpBeta : Decode.decodePrefix sAfterUnwind 4 160 = some (whnfBetaInstrs, sAfterBeta) := rfl
  obtain ⟨mainAfterBeta, f12, hmainAfterUnwind, hdZeta⟩ :=
    Decode.decodeInstrs_of_decodePrefix hpBeta hdBeta
  let sAfterZeta := sAfterBeta.drop 85
  have hpZeta : Decode.decodePrefix sAfterBeta 8 70 = some (whnfZetaFVarInstrs, sAfterZeta) := rfl
  obtain ⟨mainRest, f13a, hmainAfterBeta, hdProjHead⟩ :=
    Decode.decodeInstrs_of_decodePrefix hpZeta hdZeta
  -- Decode `tag == 10` (Proj) and `tag == 3` (Const) guards + trailing `.br 1`
  let sProjIf := sAfterZeta.drop 5
  have hpProjHdr : Decode.decodePrefix sAfterZeta 3 10 = some ([.localGet 11, .i32Const 10, .i32Eq], sProjIf) := rfl
  obtain ⟨mainAfterProjHdr, f13b, hmainRest1, hdProjIf⟩ :=
    Decode.decodeInstrs_of_decodePrefix hpProjHdr hdProjHead
  let sProjBody := sProjIf.drop 2
  have hsProjIf : sProjIf = 0x04 :: 0x40 :: sProjBody := rfl
  rw [hsProjIf] at hdProjIf
  let sConstHead := Decode.dropFast 61 sProjBody
  have hskipProj8 : (match Decode.skipSteps8 3 0 sProjBody with
      | some (d', b') => Decode.skipSteps 7 d' b' | none => none) = some (0, 0x0b :: sConstHead) := rfl
  have hskipProj : Decode.skipSteps (8 * 3 + 7) 0 sProjBody = some (0, 0x0b :: sConstHead) := by
    rw [Decode.skipSteps_add (8 * 3) 7, ← Decode.skipSteps8_eq 3 0 sProjBody]; exact hskipProj8
  obtain ⟨projBody, mainAfterProj, _, f13c, hmainAfterProjHdr, _, hdConstHead⟩ :=
    decodeInstrs_if_no_else (bt := .empty) (r1 := sProjBody) rfl hdProjIf hskipProj
  let sConstIf := sConstHead.drop 5
  have hpConstHdr : Decode.decodePrefix sConstHead 3 10 = some ([.localGet 11, .i32Const 3, .i32Eq], sConstIf) := rfl
  obtain ⟨mainAfterConstHdr, f13d, hmainAfterProj, hdConstIf⟩ :=
    Decode.decodeInstrs_of_decodePrefix hpConstHdr hdConstHead
  let sConstBody := sConstIf.drop 2
  have hsConstIf : sConstIf = 0x04 :: 0x40 :: sConstBody := rfl
  rw [hsConstIf] at hdConstIf
  let sBr1 := Decode.dropFast 609 sConstBody
  have hskipConst8 : (match Decode.skipSteps8 40 0 sConstBody with
      | some (d', b') => Decode.skipSteps 7 d' b' | none => none) = some (0, 0x0b :: sBr1) := rfl
  have hskipConst : Decode.skipSteps (8 * 40 + 7) 0 sConstBody = some (0, 0x0b :: sBr1) := by
    rw [Decode.skipSteps_add (8 * 40) 7, ← Decode.skipSteps8_eq 40 0 sConstBody]; exact hskipConst8
  obtain ⟨constBody, mainTrail, _, f13e, hmainAfterConstHdr, _, hdBr1⟩ :=
    decodeInstrs_if_no_else (bt := .empty) (r1 := sConstBody) rfl hdConstIf hskipConst
  let sMainEnd := sBr1.drop 2
  have hpBr1 : Decode.decodePrefix sBr1 1 5 = some ([.br 1], 0x0b :: sMainEnd.drop 1) := rfl
  obtain ⟨trailRest, f13f, hmainTrail, hdMainEnd⟩ := Decode.decodeInstrs_of_decodePrefix hpBr1 hdBr1
  have htrailRestNil : trailRest = [] := by
    cases f13f with
    | zero => simp [Decode.decodeInstrs] at hdMainEnd
    | succ f13f' =>
      simp only [Decode.decodeInstrs] at hdMainEnd
      have h0b : ((0x0b : UInt8) == 0x0b || (0x0b : UInt8) == 0x05) = true := by decide
      rw [h0b] at hdMainEnd; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hdMainEnd
      exact hdMainEnd.1.symm
  -- Step 7: Decode Epilogue (67 bytes -> `0x0b :: sAfterBlock`)
  let sAfterBlock := sEpilogue.drop 68
  have hpEpi : Decode.decodePrefix sEpilogue 5 60 = some (whnfEpilogueInstrs, 0x0b :: sAfterBlock) := rfl
  obtain ⟨epiRest, f13, hepiInstrs, hdEpiEnd⟩ := Decode.decodeInstrs_of_decodePrefix hpEpi hdEpilogue
  have hepiRestNil : epiRest = [] := by
    cases f13 with
    | zero => simp [Decode.decodeInstrs] at hdEpiEnd
    | succ f13' =>
      simp only [Decode.decodeInstrs] at hdEpiEnd
      have h0b : ((0x0b : UInt8) == 0x0b || (0x0b : UInt8) == 0x05) = true := by decide
      rw [h0b] at hdEpiEnd
      simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hdEpiEnd
      exact hdEpiEnd.1.symm
  -- Step 8: Skip from `s0` to `0x0b :: sAfterBlock2` (93*8 + 7 = 751 steps)
  let sAfterBlock2 := Decode.dropFast 1401 s0
  have hskip8 : (match Decode.skipSteps8 93 0 s0 with
      | some (d', b') => Decode.skipSteps 7 d' b'
      | none => none) = some (0, 0x0b :: sAfterBlock2) := rfl
  have hskip : Decode.skipSteps (8 * 93 + 7) 0 s0 = some (0, 0x0b :: sAfterBlock2) := by
    rw [Decode.skipSteps_add (8 * 93) 7, ← Decode.skipSteps8_eq 93 0 s0]
    exact hskip8
  have ⟨_, hrAfterBlock⟩ := Decode.decodeInstrs_skipSteps_eq hdBlock hskip (by decide)
  rw [hrAfterBlock] at hdAfterBlock
  let sLoopRest := sAfterBlock2.drop 9
  have hp4 : Decode.decodePrefix sAfterBlock2 3 10 = some ([
      .localGet 4, .i32Eqz,
      .ifElse .empty [.localGet 14, .ret] []
    ], sLoopRest) := rfl
  obtain ⟨loopRest, _, hafterBlock, _⟩ := Decode.decodeInstrs_of_decodePrefix hp4 hdAfterBlock
  cases body with
  | mk numLocals instrs =>
    simp only at hnl hinstrs1
    subst hnl
    refine ⟨projBody, constBody, loopRest, afterLoop, ?_⟩
    rw [hinstrs1, hrest1, hloopBody, hblockBody, hblockRest1, hblockRest2,
        hphaseBThen, hphaseBRestNil, hdoneBody, hdoneRestNil, hmainBody, hmainAfterUnwind, hmainAfterBeta,
        hmainRest1, hmainAfterProjHdr, hmainAfterProj, hmainAfterConstHdr,
        hmainTrail, htrailRestNil, hepiInstrs, hepiRestNil, hafterBlock]
    simp [List.append_assoc]

end Proofs.WhnfDefEqSound
