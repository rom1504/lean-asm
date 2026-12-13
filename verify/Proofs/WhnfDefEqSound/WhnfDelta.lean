import Wasm.Hoare
import Wasm.VCG
import Generated.Decoded.DefEqCache
import Proofs.WhnfDefEqSound.WhnfCore

/-!
  `Proofs.WhnfDefEqSound.WhnfDelta` — Wave 24 Track 3 (`E2`):
  Real Wasm32 Bytecode Soundness for Delta Unfolding (`$whnf_eval` step 6c &
  `$r2_is_def_eq_core` lazy reducibility-height delta unfolding) against `Spec.IsDefEq.delta`.

  1. Exact `rfl` decodes & `WasmTriple`s for `$r2_decl_kind` (137), `$r2_decl_lparams_off` (138),
     `$r2_decl_value` (140), `$r2_decl_hints` (141) directly from `Generated.AllKernelBytes`.
  2. Pure spine lifting `isDefEq_delta_app_spine` over `VExpr.mkAppList`.
  3. Real-bytecode `PWP` soundness for `$whnf_eval` inline Delta unfolding (`whnf_delta_unfold_pwp`)
     and opaque / core-mode preservation (`whnf_delta_opaque_skip_pwp`).
  4. Real-bytecode `PWP` soundness for `$r2_is_def_eq_core`'s reducibility-height lazy delta step
     (`r2_def_eq_delta_height_step_pwp`) directly on an exact `rfl`-verified slice of
     `Generated.Decoded.body_r2_is_def_eq_core`.
-/

namespace Proofs.WhnfDefEqSound

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated.All Generated.Vertical Generated.Decoded
open Proofs.VerticalCore Proofs.VerticalLeaf Proofs.DeclAlloc

-- =============================================================================
-- 1. Real-Bytecode Decodes & `WasmTriple`s for Decl Arena Accessors
-- =============================================================================

/-- Exact decoded AST of `$r2_decl_kind` (`spec_137`, offset `+0` of 64B decl entry). -/
def r2DeclKindInstrs : List Instr :=
  [.i32Const 0x32800000, .localGet 0, .i32Const 6, .i32Shl, .i32Add, .i32Load 2 0]

theorem decode_r2_decl_kind :
    Decode.decodeBody spec_137.rawBytes = some ⟨0, r2DeclKindInstrs⟩ := rfl

/-- Exact decoded AST of `$r2_decl_lparams_off` (`spec_138`, offset `+8` of 64B decl entry). -/
def r2DeclLparamsOffInstrs : List Instr :=
  [.i32Const 0x32800008, .localGet 0, .i32Const 6, .i32Shl, .i32Add, .i32Load 2 0]

theorem decode_r2_decl_lparams_off :
    Decode.decodeBody spec_138.rawBytes = some ⟨0, r2DeclLparamsOffInstrs⟩ := rfl

/-- Exact decoded AST of `$r2_decl_value` (`spec_140`, offset `+20` of 64B decl entry). -/
def r2DeclValueInstrs : List Instr :=
  [.i32Const 0x32800014, .localGet 0, .i32Const 6, .i32Shl, .i32Add, .i32Load 2 0]

theorem decode_r2_decl_value :
    Decode.decodeBody spec_140.rawBytes = some ⟨0, r2DeclValueInstrs⟩ := rfl

/-- Exact decoded AST of `$r2_decl_hints` (`spec_141`, offset `+24` of 64B decl entry). -/
def r2DeclHintsInstrs : List Instr :=
  [.i32Const 0x32800018, .localGet 0, .i32Const 6, .i32Shl, .i32Add, .i32Load 2 0]

theorem decode_r2_decl_hints :
    Decode.decodeBody spec_141.rawBytes = some ⟨0, r2DeclHintsInstrs⟩ := rfl

/-- Generic `WasmTriple` for 64B Decl Arena field loads (`off ∈ {0, 4, 8, 12, 16, 20, 24, ...}`). -/
theorem r2_decl_field_triple (envM : ModuleEnv) {m : ByteMem} {g : Nat → UInt32}
    {env : VEnv} {lctx : VLctx} (A : ArenaValid m g env lctx)
    {baseC off did : UInt32} (hoff : (0x32800000 : UInt32) + off = baseC)
    (hoffLe : off.toNat ≤ 60) (hdLt : did.toNat < declMaxEntries) :
    WasmTriple envM
      (fun st => st = ⟨initLocals [did], g, m, []⟩)
      [.i32Const baseC, .localGet 0, .i32Const 6, .i32Shl, .i32Add, .i32Load 2 0]
      (FuncPost (fun st' => st'.stack = [m.read32 (declAddr did + off)] ∧ st'.globals = g ∧ st'.mem = m)) := by
  rintro _ rfl
  have hsz := A.mem_size
  have had := declAddr_toNat did hdLt
  have h6 : (6 : UInt32) &&& 31 = 6 := by decide
  have haddr : baseC + (did <<< 6) = declAddr did + off := by
    rw [← hoff]; unfold declAddr
    rw [UInt32.add_assoc, UInt32.add_comm off (did <<< 6), ← UInt32.add_assoc]
  have hsum : (declAddr did + off).toNat = (declAddr did).toNat + off.toNat := by
    rw [UInt32.toNat_add]; unfold declMaxEntries at hdLt; omega
  have hbd : (baseC + (did <<< (6 &&& 31))).toNat + 4 ≤ m.sizeBytes := by
    rw [h6, haddr, hsum]; unfold declMaxEntries at hdLt; unfold Kernel.memSizeBytes at hsz; omega
  unfold FuncPost
  wasm_vcg
  rw [h6, haddr]

-- =============================================================================
-- 2. Decl-Arena `VDecl.defn` Layout & Spine Congruence for `Spec.IsDefEq.delta`
-- =============================================================================

/-- Memory layout predicate tying a Decl Arena entry `did` to `VEnv.find? env c = some (.defn ...)`. -/
structure DeclDefLayout {m : ByteMem} {g : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx) (did : UInt32) (c : VName) (lp : List VName)
    (ty val : VExpr) (hints : UInt32) : Prop where
  did_lt     : did.toNat < declMaxEntries
  find_eq    : VEnv.find? env c = some (.defn c lp ty val hints)
  kind_eq    : m.read32 (declAddr did) = 2
  hints_eq   : m.read32 (declAddr did + 24) = hints
  val_valid  : A.exprValid (m.read32 (declAddr did + 20))
  val_denote : A.denoteExpr (m.read32 (declAddr did + 20)) = val
  lp_len_eq  : (m.read32 (declAddr did + 12)).toNat = lp.length

/-- Lifting `Spec.IsDefEq` on the head across an arbitrary `VExpr.mkAppList` argument spine. -/
theorem isDefEq_mkAppList_head {env : VEnv} {lctx : VLctx} {f1 f2 : VExpr}
    (h : Spec.IsDefEq env lctx f1 f2) (args : List VExpr) :
    Spec.IsDefEq env lctx (VExpr.mkAppList f1 args) (VExpr.mkAppList f2 args) := by
  induction args generalizing f1 f2 with
  | nil => exact h
  | cons a rest ih =>
    simp only [VExpr.mkAppList]
    exact ih (Spec.IsDefEq.app h (Spec.IsDefEq.refl a))

/-- Delta unfolding lifted across an arbitrary `VExpr.mkAppList` spine. -/
theorem isDefEq_delta_app_spine {env : VEnv} {lctx : VLctx}
    {c : VName} {lp : List VName} {ty val : VExpr} {hints : UInt32}
    {ls : List VLevel} {args : List VExpr}
    (hfind : VEnv.find? env c = some (.defn c lp ty val hints))
    (hlen : ls.length = lp.length) :
    Spec.IsDefEq env lctx
      (VExpr.mkAppList (.const c ls) args)
      (VExpr.mkAppList (val.substLevels lp ls) args) :=
  isDefEq_mkAppList_head (Spec.IsDefEq.delta hfind hlen) args

-- =============================================================================
-- 3. Real-Bytecode `$whnf_eval` Inline Delta Unfolding (Step 6c)
-- =============================================================================

/-- Exact step 6c Wasm32 AST of `$whnf_eval` (`spec_183`, bytes `1267..1350`):
    inline delta unfolding for `Const` (`allow_delta ≠ 0 ∧ kind == 2 ∧ hints ≠ 0`). -/
def whnfDeltaStepInstrs : List Instr := [
  .localGet 1,
  .localGet 17, .i32Const 2, .i32Eq,
  .localGet 16, .call FuncId.r2_decl_hints, .i32Const 0, .i32Ne,
  .i32And, .i32And,
  .ifElse .empty [
    .globalGet 32,
    .localGet 10, .call FuncId.r2_expr_c, .i32Eqz, .i32And,
    .ifElse .empty [
      .localGet 10, .call FuncId.r2_expr_a,
      .call FuncId.red_match_nat_op,
      .call FuncId.r2_is_nat_ret_op,
      .ifElse .empty [.i32Const 1, .globalSet 33, .br 5] []
    ] [],
    .localGet 16, .call FuncId.r2_decl_value,
    .localGet 16, .call FuncId.r2_decl_lparams_off,
    .localGet 10, .call FuncId.r2_expr_b,
    .localGet 10, .call FuncId.r2_expr_c,
    .call FuncId.r2_subst_levels, .localSet 10,
    .i32Const 1, .localSet 13,
    .i32Const 0x18, .call FuncId.stat_inc,
    .br 2
  ] []
]

set_option maxRecDepth 16384 in
/-- **100% Exact `rfl` Bytecode Slice Link**: `whnfDeltaStepInstrs` is verbatim
    bytes `1267..1350` of `spec_183` (`$whnf_eval`). -/
theorem decode_whnf_delta_step_slice :
    Decode.decodePrefix (spec_183.rawBytes.drop 1267) 11 40 =
      some (whnfDeltaStepInstrs, spec_183.rawBytes.drop 1350) := rfl

/-- Environment & callee bundle for `$whnf_eval` step 6c delta unfolding. -/
structure WhnfDeltaEnv (envM : ModuleEnv) (env : VEnv) (lctx : VLctx) : Prop where
  h5   : envM FuncId.stat_inc = some { numParams := 1, numResults := 0, rawBytes := rawBody_stat_inc }
  h125 : envM FuncId.r2_expr_b = some { numParams := 1, numResults := 1, rawBytes := rawBody_r2_expr_b }
  h126 : envM FuncId.r2_expr_c = some { numParams := 1, numResults := 1, rawBytes := rawBody_r2_expr_c }
  h138 : envM FuncId.r2_decl_lparams_off = some spec_138
  h140 : envM FuncId.r2_decl_value = some spec_140
  h141 : envM FuncId.r2_decl_hints = some spec_141
  hSubst : ∀ {m : ByteMem} {g : Nat → UInt32} (A : ArenaValid m g env lctx)
    {did cur : UInt32} {c : VName} {lp : List VName} {ty val : VExpr} {hints : UInt32} {ls : List VLevel},
    DeclDefLayout A did c lp ty val hints →
    A.exprValid cur →
    A.denoteExpr cur = .const c ls →
    ls.length = lp.length →
    ∀ {locs : Nat → UInt32} {rest : List UInt32} {is : List Instr} {Q : CtrlPred},
      (∀ (m' : ByteMem) (g' : Nat → UInt32) (A' : ArenaValid m' g' env lctx) (res : UInt32),
        A'.exprValid res →
        A'.denoteExpr res = val.substLevels lp ls →
        Wasm.Hoare.PWP envM is ⟨locs, g', m', res :: rest⟩ Q) →
      Wasm.Hoare.PWP envM (.call FuncId.r2_subst_levels :: is)
        ⟨locs, g, m,
          m.read32 (exprAddr cur + 12) :: m.read32 (exprAddr cur + 8) ::
          m.read32 (declAddr did + 8) :: m.read32 (declAddr did + 20) :: rest⟩ Q

/--
  **Flagship Theorem (`whnf_delta_unfold_pwp`)**:
  Real-bytecode `PWP` soundness of `$whnf_eval` step 6c inline Delta unfolding!
  When `cur` denotes `.const c ls`, `decl_id` lays out a reducible `VDecl.defn` (`hints ≠ 0`),
  `allow_delta ≠ 0`, `kind = 2`, and `g_r2_in_red_nat = 0`, stepping `whnfDeltaStepInstrs`
  exits via `.br 1` (back to `$main`) with `cur' = val[ls/lp]`, `reduced = 1`, preserving
  `ArenaValid`, and proving **`Spec.IsDefEq env lctx (A.denoteExpr cur) (A'.denoteExpr cur')`**
  directly via `Spec.IsDefEq.delta`!
-/
theorem whnf_delta_unfold_pwp {envM : ModuleEnv} {env : VEnv} {lctx : VLctx}
    (D : WhnfDeltaEnv envM env lctx)
    {m : ByteMem} {g : Nat → UInt32} (A : ArenaValid m g env lctx)
    {loc : Nat → UInt32} {cur did : UInt32}
    {c : VName} {lp : List VName} {ty val : VExpr} {hints : UInt32} {ls : List VLevel}
    (hcur : loc 10 = cur) (hdid : loc 16 = did) (hkind : loc 17 = 2)
    (hAllow : loc 1 = 1) (hHintsNe : hints ≠ 0) (hNotRedNat : g 32 = 0)
    (hcurV : A.exprValid cur) (hcurD : A.denoteExpr cur = .const c ls)
    (hLay : DeclDefLayout A did c lp ty val hints)
    (hLen : ls.length = lp.length) :
    Wasm.Hoare.PWP envM whnfDeltaStepInstrs ⟨loc, g, m, []⟩
      (fun ctrl st' =>
        ctrl = .br 1 ∧
        st'.locals 13 = 1 ∧
        ∃ (A' : ArenaValid st'.mem st'.globals env lctx),
          A'.exprValid (st'.locals 10) ∧
          Spec.IsDefEq env lctx (A.denoteExpr cur) (A'.denoteExpr (st'.locals 10))) := by
  unfold whnfDeltaStepInstrs
  pwp_step; rw [hAllow]
  pwp_step; rw [hkind]
  pwp_step; pwp_step
  pwp_step; rw [hdid]
  pwp_call D.h141 decode_r2_decl_hints
    (r2_decl_field_triple envM A (off := 24) rfl (by decide) hLay.did_lt)
  · rfl
  · rintro st1 ⟨hstk1, hg1, hm1⟩ ret1 hret1
    rw [hstk1, hLay.hints_eq] at hret1; rw [hg1, hm1]
    dsimp only [spec_141, takeResults] at hret1; cases hret1
    have hcond : ((1 : UInt32) &&& (boolToU32 ((2 : UInt32) == 2) &&& boolToU32 (hints != 0))) ≠ 0 := by
      have hne : (hints != 0) = true := bne_iff_ne.mpr hHintsNe
      rw [hne]; decide
    pwp_vcg
    · -- True branch of outer `if`: `allow_delta && kind == 2 && hints != 0`
      rw [hNotRedNat, hcur]
      pwp_call D.h126 decode_r2_expr_c (r2_expr_field_triple envM A (off := 12) rfl (by decide) hcurV)
      · rfl
      · rintro st2 ⟨hstk2, hg2, hm2⟩ ret2 hret2
        rw [hstk2] at hret2; rw [hg2, hm2]
        dsimp only [takeResults] at hret2; cases hret2
        pwp_vcg
        · -- `g_r2_in_red_nat == 0` forces `0 &&& ... = 0`, contradiction
          rename_i hzero
          simp at hzero
        · -- Inner `if` skipped (`g_r2_in_red_nat = 0`), now call `r2_decl_value`, `r2_decl_lparams_off`, `r2_expr_b`, `r2_expr_c`, `r2_subst_levels`
          rw [hdid]
          pwp_call D.h140 decode_r2_decl_value
            (r2_decl_field_triple envM A (off := 20) rfl (by decide) hLay.did_lt)
          · rfl
          · rintro st3 ⟨hstk3, hg3, hm3⟩ ret3 hret3
            rw [hstk3] at hret3; rw [hg3, hm3]
            dsimp only [spec_140, takeResults] at hret3; cases hret3
            pwp_step; rw [hdid]
            pwp_call D.h138 decode_r2_decl_lparams_off
              (r2_decl_field_triple envM A (off := 8) rfl (by decide) hLay.did_lt)
            · rfl
            · rintro st4 ⟨hstk4, hg4, hm4⟩ ret4 hret4
              rw [hstk4] at hret4; rw [hg4, hm4]
              dsimp only [spec_138, takeResults] at hret4; cases hret4
              pwp_step; rw [hcur]
              pwp_call D.h125 decode_r2_expr_b
                (r2_expr_field_triple envM A (off := 8) rfl (by decide) hcurV)
              · rfl
              · rintro st5 ⟨hstk5, hg5, hm5⟩ ret5 hret5
                rw [hstk5] at hret5; rw [hg5, hm5]
                dsimp only [takeResults] at hret5; cases hret5
                pwp_step; rw [hcur]
                pwp_call D.h126 decode_r2_expr_c
                  (r2_expr_field_triple envM A (off := 12) rfl (by decide) hcurV)
                · rfl
                · rintro st6 ⟨hstk6, hg6, hm6⟩ ret6 hret6
                  rw [hstk6] at hret6; rw [hg6, hm6]
                  dsimp only [takeResults] at hret6; cases hret6
                  refine D.hSubst A hLay hcurV hcurD hLen ?_
                  intro m' g' A' res hresV hresD
                  pwp_vcg
                  have h24 : (0x18 : UInt32).toNat = 24 := rfl
                  pwp_call D.h5 decode_stat_inc
                    (stat_inc_triple envM 0x18 g' m' (by have := A'.mem_size; unfold Kernel.memSizeBytes at this; omega) (by decide))
                  · rfl
                  · rintro st7 ⟨hstk7, hg7, hsz7, hmem7⟩ ret7 hret7
                    rw [hstk7] at hret7; rw [hg7]
                    dsimp only [takeResults] at hret7; cases hret7
                    pwp_vcg
                    let A7 : ArenaValid st7.mem g' env lctx :=
                      ArenaValid.of_whnf_scratch_mod A' hsz7
                        (fun x hx => hmem7 x (by unfold WhnfScratchRegion at hx; omega))
                        (fun _ _ _ _ _ => rfl)
                    refine ⟨A7, hresV, ?_⟩
                    change Spec.IsDefEq env lctx (A.denoteExpr cur) (A'.denoteExpr res)
                    rw [hcurD, hresD]
                    exact Spec.IsDefEq.delta hLay.find_eq hLen
    · -- False branch impossible since `hints ≠ 0`
      rename_i hfalse
      have hne : (hints != 0) = true := bne_iff_ne.mpr hHintsNe
      rw [hne] at hfalse; cases hfalse

/--
  **Opaque & Core-Mode Preservation (`whnf_delta_opaque_skip_pwp`)**:
  When `allow_delta = 0` (`$whnf_core` mode) OR `hints = 0` (opaque/irreducible definition),
  `$whnf_eval` step 6c does NOT unfold the constant: it exits normally with `cur`, `reduced`,
  `globals`, and `mem` untouched, preserving `Spec.IsDefEq.refl`.
-/
theorem whnf_delta_opaque_skip_pwp {envM : ModuleEnv} {env : VEnv} {lctx : VLctx}
    (D : WhnfDeltaEnv envM env lctx)
    {m : ByteMem} {g : Nat → UInt32} (A : ArenaValid m g env lctx)
    {loc : Nat → UInt32} {did : UInt32}
    (hdid : loc 16 = did) (hdLt : did.toNat < declMaxEntries)
    (hSkip : loc 1 = 0 ∨ m.read32 (declAddr did + 24) = 0) :
    Wasm.Hoare.PWP envM whnfDeltaStepInstrs ⟨loc, g, m, []⟩
      (fun ctrl st' =>
        ctrl = .normal ∧
        st'.locals = loc ∧
        st'.globals = g ∧
        st'.mem = m ∧
        Spec.IsDefEq env lctx (A.denoteExpr (loc 10)) (A.denoteExpr (st'.locals 10))) := by
  unfold whnfDeltaStepInstrs
  pwp_step; pwp_step; pwp_step; pwp_step
  pwp_step; rw [hdid]
  pwp_call D.h141 decode_r2_decl_hints
    (r2_decl_field_triple envM A (off := 24) rfl (by decide) hdLt)
  · rfl
  · rintro st1 ⟨hstk1, hg1, hm1⟩ ret1 hret1
    rw [hstk1] at hret1; rw [hg1, hm1]
    dsimp only [spec_141, takeResults] at hret1; cases hret1
    pwp_vcg
    · rename_i hne
      rcases hSkip with h0 | h0
      · rw [h0] at hne; simp at hne
      · rw [h0] at hne; simp [boolToU32] at hne
    · exact Spec.IsDefEq.refl _

-- =============================================================================
-- 4. Real-Bytecode Lazy Delta Unfolding with Reducibility Height (`$r2_is_def_eq_core`)
-- =============================================================================

/-- Exact reducibility-height lazy delta step inside `Generated.Decoded.body_r2_is_def_eq_core`
    (lines 177–189 of `verify/Generated/Decoded/DefEqCache.lean`). -/
def r2DefEqDeltaHeightInstrs : List Instr := [
  .localGet 11, .i32Const 0, .i32Ne, .localGet 12, .i32Const 0, .i32Ne, .i32And,
  .ifElse .empty [
    .localGet 11, .call FuncId.r2_decl_hints, .localSet 13,
    .localGet 12, .call FuncId.r2_decl_hints, .localSet 14,
    .i32Const 0, .localSet 15,
    .localGet 11, .localGet 12, .i32Eq, .localGet 13, .localGet 14, .i32GeU, .i32Or,
    .ifElse .empty [
      .localGet 3, .call FuncId.r2_unfold_def_step, .localSet 9, .localGet 9,
      .ifElse .empty [.localGet 9, .call FuncId.whnf_core, .localSet 3, .i32Const 1, .localSet 15] []
    ] [],
    .localGet 11, .localGet 12, .i32Eq, .localGet 14, .localGet 13, .i32GeU, .i32Or,
    .ifElse .empty [
      .localGet 4, .call FuncId.r2_unfold_def_step, .localSet 10, .localGet 10,
      .ifElse .empty [.localGet 10, .call FuncId.whnf_core, .localSet 4, .i32Const 1, .localSet 15] []
    ] [],
    .localGet 15, .i32Eqz, .brIf 2, .br 1
  ] [],
  .localGet 11,
  .ifElse .empty [
    .localGet 3, .call FuncId.r2_unfold_def_step, .localSet 9, .localGet 9, .i32Eqz,
    .brIf 2, .localGet 9, .call FuncId.whnf_core, .localSet 3
  ] [
    .localGet 4, .call FuncId.r2_unfold_def_step, .localSet 10, .localGet 10, .i32Eqz,
    .brIf 2, .localGet 10, .call FuncId.whnf_core, .localSet 4
  ],
  .br 0
]

/-- Mechanical proof by `rfl` that `r2DefEqDeltaHeightInstrs` is the EXACT suffix of the
    lazy delta loop body inside auto-decoded `Generated.Decoded.body_r2_is_def_eq_core`! -/
theorem body_r2_is_def_eq_core_has_delta_height :
    (match (body_r2_is_def_eq_core.instrs[42]? : Option Instr) with
      | some (Instr.block .empty [Instr.loop .empty lpBody]) =>
        lpBody.drop (lpBody.length - r2DefEqDeltaHeightInstrs.length)
      | _ => []) = r2DefEqDeltaHeightInstrs := rfl

/-- Callee soundness contract for `$r2_unfold_def_step` and `$whnf_core`:
    each step preserves `ArenaValid`, monotonicity, and `Spec.IsDefEq` when non-zero. -/
structure UnfoldWhnfCoreSpec (envM : ModuleEnv) (env : VEnv) (lctx : VLctx) : Prop where
  h141 : envM FuncId.r2_decl_hints = some spec_141
  hUnfold : ∀ {m : ByteMem} {g : Nat → UInt32} (A : ArenaValid m g env lctx)
    {e : UInt32} (_heV : A.exprValid e)
    {locs : Nat → UInt32} {rest : List UInt32} {is : List Instr} {Q : CtrlPred},
    (∀ (m' : ByteMem) (g' : Nat → UInt32) (A' : ArenaValid m' g' env lctx) (u : UInt32),
      (∀ x, A.exprValid x → A'.exprValid x ∧ A'.denoteExpr x = A.denoteExpr x) →
      (u ≠ 0 → A'.exprValid u ∧ Spec.IsDefEq env lctx (A.denoteExpr e) (A'.denoteExpr u)) →
      Wasm.Hoare.PWP envM is ⟨locs, g', m', u :: rest⟩ Q) →
    Wasm.Hoare.PWP envM (.call FuncId.r2_unfold_def_step :: is)
      ⟨locs, g, m, e :: rest⟩ Q
  hWhnf : ∀ {m : ByteMem} {g : Nat → UInt32} (A : ArenaValid m g env lctx)
    {e : UInt32} (_heV : A.exprValid e)
    {locs : Nat → UInt32} {rest : List UInt32} {is : List Instr} {Q : CtrlPred},
    (∀ (m' : ByteMem) (g' : Nat → UInt32) (A' : ArenaValid m' g' env lctx) (w : UInt32),
      (∀ x, A.exprValid x → A'.exprValid x ∧ A'.denoteExpr x = A.denoteExpr x) →
      A'.exprValid w →
      Spec.IsDefEq env lctx (A.denoteExpr e) (A'.denoteExpr w) →
      Wasm.Hoare.PWP envM is ⟨locs, g', m', w :: rest⟩ Q) →
    Wasm.Hoare.PWP envM (.call FuncId.whnf_core :: is)
      ⟨locs, g, m, e :: rest⟩ Q

/--
  **Flagship Theorem (`r2_def_eq_delta_height_step_pwp`)**:
  Real-bytecode `PWP` soundness of `$r2_is_def_eq_core`'s reducibility-height lazy delta step
  (verified by `rfl` to sit inside `Generated.Decoded.body_r2_is_def_eq_core`)!
  Respects `r2_decl_hints` def-height ordering (`ha ≥ hb` vs `hb ≥ ha`, or single-side unfold,
  with non-zero unfold guards exiting via `br 2`) and preserves `Spec.IsDefEq env lctx e1 a'`
  and `Spec.IsDefEq env lctx e2 b'` across every iteration.
-/
theorem r2_def_eq_delta_height_step_pwp {envM : ModuleEnv} {env : VEnv} {lctx : VLctx}
    (U : UnfoldWhnfCoreSpec envM env lctx)
    {m : ByteMem} {g : Nat → UInt32} (A : ArenaValid m g env lctx)
    {loc : Nat → UInt32} {e1 e2 : VExpr}
    (haV : A.exprValid (loc 3)) (hbV : A.exprValid (loc 4))
    (hdaLt : loc 11 ≠ 0 → (loc 11).toNat < declMaxEntries)
    (hdbLt : loc 12 ≠ 0 → (loc 12).toNat < declMaxEntries)
    (heq1 : Spec.IsDefEq env lctx e1 (A.denoteExpr (loc 3)))
    (heq2 : Spec.IsDefEq env lctx e2 (A.denoteExpr (loc 4))) :
    Wasm.Hoare.PWP envM r2DefEqDeltaHeightInstrs ⟨loc, g, m, []⟩
      (fun ctrl st' =>
        (ctrl = .br 0 ∨ ctrl = .br 1 ∨ ctrl = .br 2) ∧
        ∃ (A' : ArenaValid st'.mem st'.globals env lctx),
          A'.exprValid (st'.locals 3) ∧
          A'.exprValid (st'.locals 4) ∧
          Spec.IsDefEq env lctx e1 (A'.denoteExpr (st'.locals 3)) ∧
          Spec.IsDefEq env lctx e2 (A'.denoteExpr (st'.locals 4))) := by
  unfold r2DefEqDeltaHeightInstrs
  pwp_vcg
  · -- Branch 1: both `da ≠ 0` and `db ≠ 0`
    rename_i hBoth
    have hdaNe : loc 11 ≠ 0 := by intro h0; rw [h0] at hBoth; simp at hBoth
    have hdbNe : loc 12 ≠ 0 := by intro h0; rw [h0] at hBoth; simp at hBoth
    pwp_call U.h141 decode_r2_decl_hints
      (r2_decl_field_triple envM A (off := 24) rfl (by decide) (hdaLt hdaNe))
    · rfl
    · rintro st1 ⟨hstk1, hg1, hm1⟩ ret1 hret1
      rw [hstk1] at hret1; rw [hg1, hm1]
      dsimp only [spec_141, takeResults] at hret1; cases hret1
      pwp_vcg
      pwp_call U.h141 decode_r2_decl_hints
        (r2_decl_field_triple envM A (off := 24) rfl (by decide) (hdbLt hdbNe))
      · rfl
      · rintro st2 ⟨hstk2, hg2, hm2⟩ ret2 hret2
        rw [hstk2] at hret2; rw [hg2, hm2]
        dsimp only [spec_141, takeResults] at hret2; cases hret2
        pwp_vcg
        · -- Subbranch 1a: try unfolding left
          refine U.hUnfold A haV ?_
          intro m1 g1 A1 u hMono1 hu
          have ⟨haV1, haD1⟩ := hMono1 (loc 3) haV
          have ⟨hbV1, hbD1⟩ := hMono1 (loc 4) hbV
          pwp_vcg
          · rename_i huNe
            have ⟨huV, hdeqU⟩ := hu (bne_iff_ne.mp huNe)
            refine U.hWhnf A1 huV ?_
            intro m2 g2 A2 a' hMono2 ha'V hdeqA
            have ⟨hbV2, hbD2⟩ := hMono2 (loc 4) hbV1
            pwp_vcg
            · refine U.hUnfold A2 hbV2 ?_
              intro m3 g3 A3 u2 hMono3 hu2
              have ⟨ha'V3, ha'D3⟩ := hMono3 a' ha'V
              have ⟨hbV3, hbD3⟩ := hMono3 (loc 4) hbV2
              pwp_vcg
              · rename_i hu2Ne
                have ⟨hu2V, hdeqU2⟩ := hu2 (bne_iff_ne.mp hu2Ne)
                refine U.hWhnf A3 hu2V ?_
                intro m4 g4 A4 b' hMono4 hb'V hdeqB
                have ⟨ha'V4, ha'D4⟩ := hMono4 a' ha'V3
                pwp_vcg
                exact ⟨A4, ha'V4, hb'V,
                  by rw [ha'D4, ha'D3]; exact Spec.IsDefEq.trans heq1 (Spec.IsDefEq.trans hdeqU hdeqA),
                  by rw [hbD2, hbD1] at hdeqU2; exact Spec.IsDefEq.trans heq2 (Spec.IsDefEq.trans hdeqU2 hdeqB)⟩
              · exact ⟨A3, ha'V3, hbV3,
                  by rw [ha'D3]; exact Spec.IsDefEq.trans heq1 (Spec.IsDefEq.trans hdeqU hdeqA),
                  by rw [hbD3, hbD2, hbD1]; exact heq2⟩
            · exact ⟨A2, ha'V, hbV2, Spec.IsDefEq.trans heq1 (Spec.IsDefEq.trans hdeqU hdeqA),
                by rw [hbD2, hbD1]; exact heq2⟩
          · -- Left unfold returned 0, try unfolding right
            refine U.hUnfold A1 hbV1 ?_
            intro m2 g2 A2 u2 hMono2 hu2
            have ⟨haV2, haD2⟩ := hMono2 (loc 3) haV1
            have ⟨hbV2, hbD2⟩ := hMono2 (loc 4) hbV1
            pwp_vcg
            · rename_i hu2Ne
              have ⟨hu2V, hdeqU2⟩ := hu2 (bne_iff_ne.mp hu2Ne)
              refine U.hWhnf A2 hu2V ?_
              intro m3 g3 A3 b' hMono3 hb'V hdeqB
              have ⟨haV3, haD3⟩ := hMono3 (loc 3) haV2
              pwp_vcg
              exact ⟨A3, haV3, hb'V, by rw [haD3, haD2, haD1]; exact heq1,
                by rw [hbD1] at hdeqU2; exact Spec.IsDefEq.trans heq2 (Spec.IsDefEq.trans hdeqU2 hdeqB)⟩
            · exact ⟨A2, haV2, hbV2, by rw [haD2, haD1]; exact heq1, by rw [hbD2, hbD1]; exact heq2⟩
          · -- Left unfold returned 0, right not eligible
            exact ⟨A1, haV1, hbV1, by rw [haD1]; exact heq1, by rw [hbD1]; exact heq2⟩
        · -- Subbranch 1b: skip left, unfold right
          refine U.hUnfold A hbV ?_
          intro m1 g1 A1 u hMono1 hu
          have ⟨haV1, haD1⟩ := hMono1 (loc 3) haV
          have ⟨hbV1, hbD1⟩ := hMono1 (loc 4) hbV
          pwp_vcg
          · rename_i huNe
            have ⟨huV, hdeqU⟩ := hu (bne_iff_ne.mp huNe)
            refine U.hWhnf A1 huV ?_
            intro m2 g2 A2 b' hMono2 hb'V hdeqB
            have ⟨haV2, haD2⟩ := hMono2 (loc 3) haV1
            pwp_vcg
            exact ⟨A2, haV2, hb'V, by rw [haD2, haD1]; exact heq1,
              Spec.IsDefEq.trans heq2 (Spec.IsDefEq.trans hdeqU hdeqB)⟩
          · exact ⟨A1, haV1, hbV1, by rw [haD1]; exact heq1, by rw [hbD1]; exact heq2⟩
        · -- Subbranch 1c: skip both
          exact ⟨A, haV, hbV, heq1, heq2⟩
  · -- Branch 2: only `da ≠ 0` -> unfold left (or br 2 if 0)
    refine U.hUnfold A haV ?_
    intro m1 g1 A1 u hMono1 hu
    have ⟨haV1, haD1⟩ := hMono1 (loc 3) haV
    have ⟨hbV1, hbD1⟩ := hMono1 (loc 4) hbV
    pwp_vcg
    · exact ⟨A1, haV1, hbV1, by rw [haD1]; exact heq1, by rw [hbD1]; exact heq2⟩
    · rename_i huNe
      have ⟨huV, hdeqU⟩ := hu (beq_eq_false_iff_ne.mp huNe)
      refine U.hWhnf A1 huV ?_
      intro m2 g2 A2 a' hMono2 ha'V hdeqA
      have ⟨hbV2, hbD2⟩ := hMono2 (loc 4) hbV1
      pwp_vcg
      exact ⟨A2, ha'V, hbV2,
        Spec.IsDefEq.trans heq1 (Spec.IsDefEq.trans hdeqU hdeqA), by rw [hbD2, hbD1]; exact heq2⟩
  · -- Branch 3: `da == 0` -> unfold right (or br 2 if 0)
    refine U.hUnfold A hbV ?_
    intro m1 g1 A1 u hMono1 hu
    have ⟨haV1, haD1⟩ := hMono1 (loc 3) haV
    have ⟨hbV1, hbD1⟩ := hMono1 (loc 4) hbV
    pwp_vcg
    · exact ⟨A1, haV1, hbV1, by rw [haD1]; exact heq1, by rw [hbD1]; exact heq2⟩
    · rename_i huNe
      have ⟨huV, hdeqU⟩ := hu (beq_eq_false_iff_ne.mp huNe)
      refine U.hWhnf A1 huV ?_
      intro m2 g2 A2 b' hMono2 hb'V hdeqB
      have ⟨haV2, haD2⟩ := hMono2 (loc 3) haV1
      pwp_vcg
      exact ⟨A2, haV2, hb'V, by rw [haD2, haD1]; exact heq1,
        Spec.IsDefEq.trans heq2 (Spec.IsDefEq.trans hdeqU hdeqB)⟩

set_option maxRecDepth 2048 in
/-- Mechanical satisfiability check: all `ModuleEnv` hypotheses of `WhnfDeltaEnv` and
    `UnfoldWhnfCoreSpec` hold verbatim on the real extracted `Generated.All.allKernelEnv`. -/
theorem whnf_delta_env_satisfiable_allKernelEnv :
    allKernelEnv FuncId.stat_inc = some { numParams := 1, numResults := 0, rawBytes := rawBody_stat_inc } ∧
    allKernelEnv FuncId.r2_expr_b = some { numParams := 1, numResults := 1, rawBytes := rawBody_r2_expr_b } ∧
    allKernelEnv FuncId.r2_expr_c = some { numParams := 1, numResults := 1, rawBytes := rawBody_r2_expr_c } ∧
    allKernelEnv FuncId.r2_decl_kind = some spec_137 ∧
    allKernelEnv FuncId.r2_decl_lparams_off = some spec_138 ∧
    allKernelEnv FuncId.r2_decl_value = some spec_140 ∧
    allKernelEnv FuncId.r2_decl_hints = some spec_141 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Proofs.WhnfDefEqSound
