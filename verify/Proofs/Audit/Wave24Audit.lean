import Generated.AllKernelBytes
import Generated.Decoded.DefEqCache
import Proofs.InitValid
import Proofs.VerticalCore
import Proofs.VerticalF2Split.Env
import Proofs.LevelOrder.BytecodeEnv
import Proofs.ParAcyclicity.Main
import Proofs.WhnfDefEqSound.WhnfCore
import Proofs.WhnfDefEqSound.DefEqLeaf
import Proofs.WhnfDefEqSound.DefEqStruct
import Proofs.WhnfDefEqSound.DefEqCached
import Proofs.WhnfDefEqSound.WhnfDelta
import Proofs.WhnfDefEqSound.WhnfProjIota
import Proofs.WhnfDefEqSound.DefEqEtaProofIrrel
import Proofs.InferAppBinder.AppOps
import Proofs.InferAppBinder.BinderOps
import Proofs.InferAppBinder.InferProj
import Proofs.CoreDttSound.LetTyping
import Proofs.CoreDttSound.ZeroContracts
import Proofs.E4InductQuot
import Proofs.NdjsonEntry.LineToAddDecl
import Proofs.Completeness.AuditDischarge

/-!
  `Proofs.Audit.Wave24Audit` — Wave 25 Track 7 Adversarial Proof Audit of Wave 24.

  Mechanically proves (with **0 axioms** outside `{propext, Classical.choice, Quot.sound}`):

  ### Part 1: Satisfiable on `Generated.All.allKernelEnv`
  - `allKernelEnv_satisfies_whnfCoreEnv` (`WhnfCoreEnv`)
  - `allKernelEnv_satisfies_defEqLeafEnv` (`DefEqLeafEnv`)
  - `allKernelEnv_satisfies_defEqSpineEnv` (`DefEqSpineEnv`)
  - `allKernelEnv_ndjEnv_ndj_bindings` (all 19 NDJSON `FuncId`s in `ndjEnv`)
  - `allKernelEnv_e4InductQuot_bindings` (all 24 `E4InductQuot` `FuncId`s)
  - `allKernelEnv_levelOrder_syntactic_bindings` (all 11 syntactic `LevelOrderBytecodeEnv` `FuncId`s)
  - `allKernelEnv_parEnv_syntactic_bindings` (all 3 syntactic `ParEnv` `FuncId`s)
  - `allKernelEnv_ops_syntactic_bindings` (all 21 syntactic `AppOps`/`BinderOps`/`LetOps` `FuncId`s)

  ### Part 2: Mechanically Disproved (Vacuous, Unsatisfiable, or Mismatched on `allKernelEnv`)
  1. `par_arenaValid_hallValid_unsatisfiable` (`ParAcyclicity/Main.lean:470`, `CheckAxioms:185`):
     `hallValid : ∀ x, x.toNat < 0x015FFFF0 → x ≠ 0 → av.exprValid x` implies `False` for EVERY
     `ArenaValid` (since `exprMaxEntries = 20971519 < 0x015FFFF0 = 23068656`).
  2. `not_extendsVerticalEnv_allKernelEnv`, `extendsVerticalEnv_contradicts_ndjProcessLine`,
     `extendsVerticalEnv_contradicts_ndjPeek` (`NdjsonEntry/LineToAddDecl.lean`, `CheckAxioms:225–226`):
     `ExtendsVerticalEnv envM` forces `envM 342 = none` and `envM 306 = none`, contradicting
     `NdjProcessLineCoreContract` and `Callee01 envM FuncId.ndj_peek` for EVERY `envM`.
  3. `not_defEqCachedBytecodeEnv_allKernelEnv` (`DefEqCached.lean:263`, `CheckAxioms:167–168`):
     Synthetic stubs `r2IsDefEqCoreStructInstrs` / `r2IsDefEqCachedStructInstrs` do not match
     real `spec_202` / `spec_205`.
  4. `not_appOps_allKernelEnv` (`AppOps.lean:76–80`, `CheckAxioms:161`):
     `AppOps.statInc_pwp` requires `$stat_inc` to leave `st1.mem = m`, but real `spec_7`
     increments `m.read32 idx` in memory (`st1.mem ≠ m`).
  5. `not_whnfProjEnv_allKernelEnv` (`WhnfProjIota.lean:106–109`, `CheckAxioms:195`):
     `WhnfProjEnv.hEnvFind` universally quantifies `did : UInt32` with zero constraint tying
     `did` to `(nm, m, g)`, contradicting deterministic `$env_find` on `initMem`.
  6. `not_whnfIotaEnv_allKernelEnv` (`WhnfProjIota.lean:406–411`, `CheckAxioms:197`):
     `WhnfIotaEnv.hFindRule` universally quantifies `rAddr : UInt32` with zero constraint,
     contradicting deterministic `$r2_rec_find_rule` (`spec_179`) when `numRules = 0`.
  7. `not_subEnv_verticalEnv_allKernelEnv` (`VerticalCore.lean:164,172`):
     `verticalEnv` has wrong `numParams := 4` (real Wasm32 `spec_131` / `spec_135` have `5`)
     for `$r2_inst_rev_closed_rec` (131) and `$r2_abstract_range_rec` (135)!

  ### Part 3: Remaining Open / Over-Constrained Contracts & Unlinked Hand-Transcribed Snippets
  - `ParEnv.h_env_find` (`ParAcyclicity/CacheMem.lean:181`): fixes `E.envFind nm` across ALL
    `gls`/`mem`, unsatisfiable on `allKernelEnv` because `$env_find` reads `mem` and `gls 40`.
  - `WhnfQuotEnv.hIsQuotMk` (`WhnfProjIota.lean:282`): asserts `$r2_name_is_quot_mk` returns `1`
    for any `VDecl.quot` entry (fails for `Quot`, `Quot.lift`, `Quot.ind`).
  - `TypingCompletenessContracts` (`Completeness/DeclStep.lean:31`) and `F3Contracts`
    (`VerticalF3Split/CoreContracts.lean:124`): over-constrained `st'.globals = g` postconditions
    on allocating functions (`infer_type`, `chk_infer_app`, `chk_infer_binder`, `chk_infer_let`).
  - Hand-transcribed instruction snippets without `rfl` slice theorems against extracted `spec_*`:
    `whnfDeltaStepInstrs`, `whnfProjContInstrs`, `whnfQuotContInstrs`, `whnfIotaMatchInstrs`,
    `chkInferProjFieldLoopBody`, `inferTypeProjDispatchInstrs`, `ctorFieldUnivGuardInstrs`,
    `subsingletonInitInstrs`, `recRuleStoreInstrs`, `recDeclStoreInstrs`.
-/

namespace Proofs.Audit.Wave24Audit

open Wasm Wasm.Hoare Kernel Spec Generated.All Generated.Vertical Generated.Decoded
open Proofs.VerticalCore Proofs.VerticalF2 VerticalSoundnessF2 Proofs.InitValid
open Proofs.WhnfDefEqSound Proofs.InferAppBinder Proofs.CoreDttSound
open Proofs.ParAcyclicity Proofs.NdjsonEntry

-- =============================================================================
-- 1. Mechanical `allKernelEnv` Satisfiability Proofs (Positive, 0 Axioms)
-- =============================================================================

set_option maxRecDepth 8192 in
/-- Every field of `WhnfCoreEnv` holds verbatim on `Generated.All.allKernelEnv`. -/
theorem allKernelEnv_satisfies_whnfCoreEnv : WhnfCoreEnv allKernelEnv where
  h5   := rfl
  h84  := rfl
  h123 := rfl
  h124 := rfl
  h125 := rfl
  h126 := rfl
  h127 := rfl
  h149 := rfl
  h152 := rfl
  h183 := rfl

set_option maxRecDepth 8192 in
/-- Every field of `DefEqLeafEnv` holds verbatim on `Generated.All.allKernelEnv`. -/
theorem allKernelEnv_satisfies_defEqLeafEnv : DefEqLeafEnv allKernelEnv where
  h123 := rfl
  h124 := rfl
  h177 := rfl
  h178 := rfl
  h189 := rfl
  h193 := rfl

set_option maxRecDepth 8192 in
/-- Every field of `DefEqSpineEnv` holds verbatim on `Generated.All.allKernelEnv`. -/
theorem allKernelEnv_satisfies_defEqSpineEnv : DefEqSpineEnv allKernelEnv where
  toDefEqLeafEnv := allKernelEnv_satisfies_defEqLeafEnv
  h125 := rfl
  h126 := rfl
  h192 := rfl

set_option maxRecDepth 8192 in
/-- All 19 NDJSON-specific functions in `ndjEnv` agree verbatim with `Generated.All.allKernelEnv`. -/
theorem allKernelEnv_ndjEnv_ndj_bindings :
    allKernelEnv FuncId.ndj_err = some spec_295 ∧
    allKernelEnv FuncId.ndj_name_get = some spec_296 ∧
    allKernelEnv FuncId.ndj_name_set = some spec_297 ∧
    allKernelEnv FuncId.ndj_lvl_get = some spec_298 ∧
    allKernelEnv FuncId.ndj_lvl_set = some spec_299 ∧
    allKernelEnv FuncId.ndj_expr_get = some spec_300 ∧
    allKernelEnv FuncId.ndj_expr_set = some spec_301 ∧
    allKernelEnv FuncId.ndj_read_name = some spec_302 ∧
    allKernelEnv FuncId.ndj_read_lvl = some spec_303 ∧
    allKernelEnv FuncId.ndj_read_expr = some spec_304 ∧
    allKernelEnv FuncId.ndj_peek = some spec_306 ∧
    allKernelEnv FuncId.ndj_expect = some spec_307 ∧
    allKernelEnv FuncId.ndj_obj_next = some spec_308 ∧
    allKernelEnv FuncId.ndj_read_u32 = some spec_312 ∧
    allKernelEnv FuncId.ndj_parse_lvl_pair = some spec_324 ∧
    allKernelEnv FuncId.ndj_parse_decl_one = some spec_338 ∧
    allKernelEnv FuncId.ndj_parse_decl = some spec_339 ∧
    allKernelEnv FuncId.check_ndjson = some spec_343 ∧
    allKernelEnv FuncId.get_ndjson_decls_checked = some spec_344 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 8192 in
/-- All 24 `E4InductQuot` `FuncId` bindings hold verbatim on `Generated.All.allKernelEnv`. -/
theorem allKernelEnv_e4InductQuot_bindings :
    allKernelEnv FuncId.aux_alloc = some spec_14 ∧
    allKernelEnv FuncId.level_is_zero = some spec_32 ∧
    allKernelEnv FuncId.ensure_sort = some spec_226 ∧
    allKernelEnv FuncId.chk_is_prop_type = some spec_227 ∧
    allKernelEnv FuncId.chk_infer_proj = some spec_229 ∧
    allKernelEnv FuncId.chk_infer_sort = some spec_235 ∧
    allKernelEnv FuncId.chk_insert_quot_decl = some spec_253 ∧
    allKernelEnv FuncId.chk_aux1 = some spec_254 ∧
    allKernelEnv FuncId.chk_mk_pi = some spec_255 ∧
    allKernelEnv FuncId.chk_mk_app2 = some spec_256 ∧
    allKernelEnv FuncId.add_quot = some spec_257 ∧
    allKernelEnv FuncId.chk_find_ind_idx = some spec_258 ∧
    allKernelEnv FuncId.chk_occurs_any_ind = some spec_261 ∧
    allKernelEnv FuncId.chk_app_exprs = some spec_262 ∧
    allKernelEnv FuncId.chk_app_fvars = some spec_263 ∧
    allKernelEnv FuncId.chk_is_pos_arg_mutual = some spec_268 ∧
    allKernelEnv FuncId.chk_build_rec_prefix = some spec_270 ∧
    allKernelEnv FuncId.chk_name_in_list = some spec_271 ∧
    allKernelEnv FuncId.chk_lctx_push_binder = some spec_273 ∧
    allKernelEnv FuncId.chk_alloc_param_lvls = some spec_274 ∧
    allKernelEnv FuncId.chk_spb_reserve_zeros = some spec_275 ∧
    allKernelEnv FuncId.chk_validate_type_decl = some spec_279 ∧
    allKernelEnv FuncId.add_mutual_inductive = some spec_281 ∧
    allKernelEnv FuncId.add_inductive = some spec_282 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 8192 in
/-- All 11 syntactic `FuncId` bindings of `LevelOrderBytecodeEnv` hold on `allKernelEnv`. -/
theorem allKernelEnv_levelOrder_syntactic_bindings :
    allKernelEnv Generated.Deep.FuncId.level_is_geq_core =
      some { numParams := 2, numResults := 1, rawBytes := Generated.Deep.rawBody_level_is_geq_core } ∧
    allKernelEnv Generated.Deep.FuncId.level_is_geq =
      some { numParams := 2, numResults := 1, rawBytes := Generated.Deep.rawBody_level_is_geq } ∧
    allKernelEnv Generated.Deep.FuncId.level_is_equiv =
      some { numParams := 2, numResults := 1, rawBytes := Generated.Deep.rawBody_level_is_equiv } ∧
    allKernelEnv Generated.FuncId.level_get_base =
      some { numParams := 1, numResults := 1, rawBytes := Generated.rawBody_level_get_base } ∧
    allKernelEnv Generated.FuncId.level_get_offset =
      some { numParams := 1, numResults := 1, rawBytes := Generated.rawBody_level_get_offset } ∧
    allKernelEnv Generated.Deep.FuncId.level_mk_succ_n =
      some { numParams := 2, numResults := 1, rawBytes := Generated.Deep.rawBody_level_mk_succ_n } ∧
    allKernelEnv Generated.Deep.FuncId.level_mk_succ =
      some { numParams := 1, numResults := 1, rawBytes := rawBody_level_mk_succ } ∧
    allKernelEnv Generated.FuncId.level_is_nonzero =
      some { numParams := 1, numResults := 1, rawBytes := Generated.rawBody_level_is_nonzero } ∧
    allKernelEnv Generated.FuncId.level_mk_max =
      some { numParams := 2, numResults := 1, rawBytes := Generated.rawBody_level_mk_max } ∧
    allKernelEnv Generated.FuncId.level_mk_imax =
      some { numParams := 2, numResults := 1, rawBytes := Generated.rawBody_level_mk_imax } ∧
    allKernelEnv Generated.Deep.FuncId.level_normalize =
      some { numParams := 1, numResults := 1, rawBytes := Generated.Deep.rawBody_level_normalize } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 8192 in
/-- All 3 syntactic `FuncId` bindings of `ParEnv` hold verbatim on `allKernelEnv`. -/
theorem allKernelEnv_parEnv_syntactic_bindings :
    allKernelEnv Generated.Deep.FuncId.chk_spb_push =
      some { numParams := 1, numResults := 1, rawBytes := Generated.Deep.rawBody_chk_spb_push } ∧
    allKernelEnv Generated.Deep.FuncId.chk_expr_a =
      some { numParams := 1, numResults := 1, rawBytes := Generated.Deep.rawBody_chk_expr_a } ∧
    allKernelEnv Generated.Deep.FuncId.chk_expr_c =
      some { numParams := 1, numResults := 1, rawBytes := Generated.Deep.rawBody_chk_expr_c } :=
  ⟨rfl, rfl, rfl⟩

set_option maxRecDepth 8192 in
/-- All 21 syntactic `FuncId` bindings of `AppOps`/`BinderOps`/`LetOps` hold on `allKernelEnv`. -/
theorem allKernelEnv_ops_syntactic_bindings :
    allKernelEnv FuncId.subst_next_epoch = some spec_80 ∧
    allKernelEnv FuncId.r2_lctx_save = some spec_118 ∧
    allKernelEnv FuncId.r2_lctx_restore = some spec_120 ∧
    allKernelEnv FuncId.r2_subst_bvar_leaf = some spec_130 ∧
    allKernelEnv FuncId.r2_inst_rev_closed_rec = some spec_131 ∧
    allKernelEnv FuncId.r2_inst_rev_closed = some spec_132 ∧
    allKernelEnv FuncId.r2_abstract_range_rec = some spec_135 ∧
    allKernelEnv FuncId.r2_abstract_range = some spec_136 ∧
    allKernelEnv FuncId.chk_expr_tag = some spec_206 ∧
    allKernelEnv FuncId.chk_expr_a = some spec_207 ∧
    allKernelEnv FuncId.chk_expr_b = some spec_208 ∧
    allKernelEnv FuncId.chk_expr_c = some spec_209 ∧
    allKernelEnv FuncId.chk_expr_d = some spec_210 ∧
    allKernelEnv FuncId.chk_expr_loose_bvar = some spec_211 ∧
    allKernelEnv FuncId.chk_expr_flags = some spec_212 ∧
    allKernelEnv FuncId.ensure_sort = some spec_226 ∧
    allKernelEnv FuncId.chk_infer_sort = some spec_235 ∧
    allKernelEnv FuncId.chk_inst_if_loose = some spec_236 ∧
    allKernelEnv FuncId.chk_lctx_cleanup = some spec_239 ∧
    allKernelEnv FuncId.chk_app_check_dom = some spec_233 ∧
    allKernelEnv FuncId.chk_require_def_eq_types = some spec_237 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

-- =============================================================================
-- 2. Mechanical Unsatisfiability & Vacuity Disproofs (Adversarial, 0 Axioms)
-- =============================================================================

/-- **FINDING 1 (CRITICAL — VACUOUS THEOREM IN `CheckAxioms.lean:185`)**:
    `Proofs.ParAcyclicity.par_expr_decls_lt_arenaValid_sound` assumes
    `hallValid : ∀ x, x.toNat < 0x015FFFF0 → x ≠ 0 → av.exprValid x`.
    Because `exprMaxEntries = 20971519 < 0x015FFFF0 = 23068656`, instantiating at `x = 20971519`
    violates `av.expr_valid_lt`, proving `False` for **EVERY** `ArenaValid`! -/
theorem par_arenaValid_hallValid_unsatisfiable
    {mem : ByteMem} {gls : Nat → UInt32} {envV : VEnv} {lctx : VLctx}
    (av : ArenaValid mem gls envV lctx) :
    ¬ (∀ x : UInt32, x.toNat < 0x015FFFF0 → x ≠ 0 → av.exprValid x) := by
  intro hall
  have hv := hall 20971519 (by decide) (by decide)
  have hlt := av.expr_valid_lt 20971519 hv
  unfold exprMaxEntries at hlt
  exact Nat.lt_irrefl 20971519 hlt

set_option maxRecDepth 8192 in
/-- **FINDING 2a (CRITICAL)**: `Generated.All.allKernelEnv` does NOT satisfy
    `ExtendsVerticalEnv`, because `ExtendsVerticalEnv` requires strict equality with
    `verticalEnv` outside `{183, 216}`, whereas `verticalEnv 295 = none` and
    `allKernelEnv 295 = some spec_295`. -/
theorem not_extendsVerticalEnv_allKernelEnv : ¬ ExtendsVerticalEnv allKernelEnv := by
  intro hext
  have h := hext 295 (by decide) (by decide)
  have hL : allKernelEnv 295 = some spec_295 := rfl
  have hR : verticalEnv 295 = none := rfl
  rw [hL, hR] at h
  cases h

/-- **FINDING 2b (CRITICAL — VACUOUS THEOREMS IN `CheckAxioms.lean:225–226`)**:
    `ndj_process_line_core_decl_sound` and `check_ndjson_core_decl_sound` both assume
    `ExtendsVerticalEnv envM` AND `NdjProcessLineCoreContract envM env` on a state with
    `NdjKernelInv m0 g0 env`. Those hypotheses are **mutually contradictory for EVERY `envM`**:
    `ExtendsVerticalEnv envM` forces `envM 342 = verticalEnv 342 = none`, while
    `NdjProcessLineCoreContract` requires `∃ raw, envM 342 = some ...`! -/
theorem extendsVerticalEnv_contradicts_ndjProcessLine
    {envM : ModuleEnv} {env : VEnv} {m0 : ByteMem} {g0 : Nat → UInt32}
    (hext : ExtendsVerticalEnv envM)
    (hProc : NdjProcessLineCoreContract envM env)
    (hInv : NdjKernelInv m0 g0 env) : False := by
  have hnone : envM FuncId.ndj_process_line = none := by
    rw [hext FuncId.ndj_process_line (by decide) (by decide)]
    rfl
  obtain ⟨_, hsome, _⟩ := hProc 0 0 m0 g0 hInv
  rw [hnone] at hsome
  cases hsome

/-- **FINDING 2c (CRITICAL — VACUOUS THEOREM `ndj_parse_decl_core_sound`)**:
    `ExtendsVerticalEnv envM` forces `envM FuncId.ndj_peek = none`, contradicting
    `Callee01 envM FuncId.ndj_peek Inv Post` on any state satisfying `Inv`! -/
theorem extendsVerticalEnv_contradicts_ndjPeek
    {envM : ModuleEnv} {Inv : ByteMem → (Nat → UInt32) → Prop}
    {Post : UInt32 → ByteMem → (Nat → UInt32) → Prop}
    {m0 : ByteMem} {g0 : Nat → UInt32}
    (hext : ExtendsVerticalEnv envM)
    (hPeek : Callee01 envM FuncId.ndj_peek Inv Post)
    (hInv : Inv m0 g0) : False := by
  have hnone : envM FuncId.ndj_peek = none := by
    rw [hext FuncId.ndj_peek (by decide) (by decide)]
    rfl
  obtain ⟨_, hsome, _⟩ := hPeek m0 g0 hInv
  rw [hnone] at hsome
  cases hsome

set_option maxRecDepth 8192 in
/-- Exact decode of real `$r2_is_def_eq_cached` (`spec_205`) to `body_r2_is_def_eq_cached`. -/
private theorem decode_spec_205_real :
    Decode.decodeBody spec_205.rawBytes = some body_r2_is_def_eq_cached := rfl

set_option maxRecDepth 8192 in
/-- **FINDING 3 (CRITICAL — SYNTHETIC STUB IN `CheckAxioms.lean:167–168`)**:
    `DefEqCachedBytecodeEnv allKernelEnv` is **UNSATISFIABLE**: `h205` demands that
    `spec_205` decode to the synthetic 17-instruction `r2IsDefEqCachedStructInstrs`,
    which does NOT match the real extracted `body_r2_is_def_eq_cached`! -/
theorem not_defEqCachedBytecodeEnv_allKernelEnv : ¬ DefEqCachedBytecodeEnv allKernelEnv := by
  intro H
  have h205 : allKernelEnv FuncId.r2_is_def_eq_cached = some spec_205 := rfl
  have ⟨_, _, hEq⟩ := H.h205 spec_205 body_r2_is_def_eq_cached h205 decode_spec_205_real
  have hLen := congrArg List.length hEq
  exact absurd hLen (by decide)

set_option maxRecDepth 8192 in
/-- **FINDING 4 (CRITICAL — UNSATISFIABLE `AppOps` IN `CheckAxioms.lean:161`)**:
    `AppOps allKernelEnv envV lctx` is **UNSATISFIABLE** for EVERY `(envV, lctx)`:
    `AppOps.statInc_pwp` requires `$stat_inc(0)` to leave `st1.mem = m`, but real
    `spec_7` (`$stat_inc`) increments `m.read32 0` from `0` to `1`! -/
theorem not_appOps_allKernelEnv {envV : VEnv} {lctx : VLctx} :
    ¬ Nonempty (AppOps allKernelEnv envV lctx) := by
  rintro ⟨ops⟩
  let m0 : ByteMem := { sizeBytes := 4, read8 := fun _ => 0 }
  let g0 : Nat → UInt32 := fun _ => 0
  obtain ⟨spec, body, hEnv, hDec, _, _, hPwp⟩ := ops.statInc_pwp m0 g0 0
  have h7 : allKernelEnv FuncId.stat_inc = some spec_7 := rfl
  rw [h7] at hEnv; cases hEnv
  have hDec7 : Decode.decodeBody spec_7.rawBytes =
      some ⟨0, [.localGet 0, .localGet 0, .i32Load 2 0, .i32Const 1, .i32Add, .i32Store 2 0]⟩ := rfl
  rw [hDec7] at hDec; cases hDec
  have hst : m0.store32 0 1 = some (write32Raw m0 0 1) := rfl
  have hld : m0.load32 0 = some 0 := by decide
  have hEvalConcrete :
      byteEvalInstrs allKernelEnv 10
        [.localGet 0, .localGet 0, .i32Load 2 0, .i32Const 1, .i32Add, .i32Store 2 0]
        ⟨initLocals [0], g0, m0, []⟩ =
      .ok .normal ⟨initLocals [0], g0, write32Raw m0 0 1, []⟩ := by
    simp only [byteEvalInstrs, byteEvalInstr, initLocals, List.getD, List.getElem?_cons_zero,
      Option.getD_some, effectiveAddr, show (0 : UInt32).toNat + (0 : UInt32).toNat < 2 ^ 32 by decide,
      ↓reduceIte, UInt32.add_zero, hld, UInt32.zero_add, hst]
  have hEqMem : write32Raw m0 0 1 = m0 := (hPwp 10 .normal _ hEvalConcrete (Or.inl rfl)).2.1
  have hR := congrArg (fun mem => mem.read32 0) hEqMem
  have hL : (write32Raw m0 0 1).read32 0 = 1 := ByteMem.read32_store32_same hst (by decide)
  have hR0 : m0.read32 0 = 0 := by decide
  rw [hL, hR0] at hR
  exact absurd hR (by decide)

set_option maxRecDepth 8192 in
/-- **FINDING 5 (CRITICAL — UNSATISFIABLE `WhnfProjEnv` IN `CheckAxioms.lean:195`)**:
    `WhnfProjEnv allKernelEnv [] []` is **UNSATISFIABLE**: `WhnfProjEnv.hEnvFind`
    universally quantifies `{did : UInt32}` with ZERO constraint tying `did` to `(nm, m, g)`,
    so instantiating with `did := 1` on `initMem` (where `$env_find(0)` returns `[0]`)
    forces `[0] = [1]`! -/
theorem not_whnfProjEnv_allKernelEnv : ¬ WhnfProjEnv allKernelEnv [] [] := by
  intro P
  let A := initMem_arenaValid
  have h1 : Wasm.Hoare.PWP allKernelEnv [.call FuncId.env_find]
      ⟨fun _ => 0, initGlobals, initMem, [0]⟩ (fun _ st => st.stack = [1]) :=
    P.hEnvFind A (nm := 0) (did := 1) (locs := fun _ => 0) (rest := []) (is := [])
      (fun _ h => by subst h; intro f c st' hev; cases f with | zero => cases hev | succ _ => cases hev; rfl)
  have hEnv223 : allKernelEnv FuncId.env_find =
      some { numParams := 1, numResults := 1, rawBytes := rawBody_env_find } := rfl
  have hDec223 := Proofs.VerticalMid.decode_env_find
  have hEvCall : byteEvalInstrs allKernelEnv 25 [.call FuncId.env_find]
      ⟨fun _ => 0, initGlobals, initMem, [0]⟩ =
      .ok .normal ⟨fun _ => 0, setAt initGlobals 40 65535, initMem, [0]⟩ := by
    simp only [byteEvalInstrs, byteEvalInstr, hEnv223, hDec223, Proofs.VerticalMid.envFindInstrs,
      popArgs, initGlobals, boolToU32]
    rfl
  have hs1 := h1 _ _ _ hEvCall
  dsimp only at hs1
  exact absurd hs1 (by decide)

set_option maxRecDepth 8192 in
/-- **FINDING 6 (CRITICAL — UNSATISFIABLE `WhnfIotaEnv` IN `CheckAxioms.lean:197`)**:
    `WhnfIotaEnv allKernelEnv [] []` is **UNSATISFIABLE**: `WhnfIotaEnv.hFindRule`
    universally quantifies `{rAddr : UInt32}` with ZERO constraint, so instantiating
    with `rAddr := 1` on `numRules = 0` (`spec_179`) forces `[0] = [1]`! -/
theorem not_whnfIotaEnv_allKernelEnv : ¬ WhnfIotaEnv allKernelEnv [] [] := by
  intro I
  let A := initMem_arenaValid
  have h1 : Wasm.Hoare.PWP allKernelEnv [.call FuncId.r2_rec_find_rule]
      ⟨fun _ => 0, initGlobals, initMem, [0, 0, 0, 0]⟩ (fun _ st => st.stack = [1]) :=
    I.hFindRule A (rulesOff := 0) (numRules := 0) (ctorName := 0) (rAddr := 1)
      (locs := fun _ => 0) (rest := []) (is := [])
      (fun f c st' hev => by cases f with | zero => cases hev | succ _ => cases hev; rfl)
  have hEnv179 : allKernelEnv FuncId.r2_rec_find_rule = some spec_179 := rfl
  have hDec179 : ∃ rest, Decode.decodeBody spec_179.rawBytes =
      some ⟨3, [.block .empty [.loop .empty (.localGet 4 :: .localGet 1 :: .i32GeU :: .brIf 1 :: rest)],
                .i32Const 0]⟩ := ⟨_, rfl⟩
  obtain ⟨rest, hDec⟩ := hDec179
  have hEvCall : byteEvalInstrs allKernelEnv 20 [.call FuncId.r2_rec_find_rule]
      ⟨fun _ => 0, initGlobals, initMem, [0, 0, 0, 0]⟩ =
      .ok .normal ⟨fun _ => 0, initGlobals, initMem, [0]⟩ := by
    simp only [byteEvalInstrs, byteEvalInstr, hEnv179, hDec]
    dsimp only [spec_179]
    simp [popArgs, initLocals, List.getD, boolToU32, takeResults]
  have hs1 := h1 _ _ _ hEvCall
  dsimp only at hs1
  exact absurd hs1 (by decide)

set_option maxRecDepth 8192 in
/-- **FINDING 7 (BUG IN `VerticalCore.lean:164,172`)**:
    `verticalEnv` is NOT a `SubEnv` of `Generated.All.allKernelEnv` because
    `verticalEnv FuncId.r2_inst_rev_closed_rec` (idx 131) declares `numParams := 4`
    whereas the real compiled Wasm32 `spec_131` has `numParams := 5` (same for idx 135)! -/
theorem not_subEnv_verticalEnv_allKernelEnv :
    ¬ (∀ f s, verticalEnv f = some s → allKernelEnv f = some s) := by
  intro hsub
  have hv : verticalEnv FuncId.r2_inst_rev_closed_rec =
      some { numParams := 4, numResults := 1, rawBytes := rawBody_r2_inst_rev_closed_rec } := rfl
  have ha : allKernelEnv FuncId.r2_inst_rev_closed_rec = some spec_131 := rfl
  have heq := hsub FuncId.r2_inst_rev_closed_rec _ hv
  rw [ha] at heq
  have hnp := congrArg (fun o => o.map FuncSpec.numParams) heq
  exact absurd hnp (by decide)

end Proofs.Audit.Wave24Audit
