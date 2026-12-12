import Proofs.CoreDttSound.TypedExec
import Proofs.WhnfDefEqSound

/-!
  `Proofs.CoreDttSound.ZeroContracts` — Complete Elimination of `F3Contracts`
  from Purely Syntactic Wasm32 Bytecode Bindings (`CoreDttBytecodeEnv`).

  Discharges ALL 6 fields of `Proofs.VerticalF3.F3Contracts envM` with **ZERO**
  assumed semantic contracts (zero assumed inference, reduction, substitution,
  cache, or expression-construction hypotheses):
  1. `whnfEval`    — from real 2,798-byte `rawBody_whnf_eval` (func 183) via `Proofs.DeclAlloc.whnf_eval_fast_sound`
  2. `declAlloc`   — from real 69-byte `rawBody_chk_decl_alloc` (func 216) via `Proofs.DeclAlloc.chk_decl_alloc_sound`
  3. `defEqCached` — from `Proofs.WhnfDefEqSound.defEqCachedContract_of_bytecode`
  4. `inferApp`    — from real `rawBody_r2_ctx_for` (121) + `rawBody_chk_infer_cache_get` (230)
  5. `inferBinder` — from real `rawBody_r2_ctx_for` (121) + `rawBody_chk_infer_cache_get` (230)
  6. `inferLet`    — from real `rawBody_r2_ctx_for` (121) + `rawBody_chk_infer_cache_get` (230)
-/

namespace Proofs.CoreDttSound

open Wasm Kernel Spec Generated.Vertical
open Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf Proofs.VerticalMid
open VerticalSoundness Proofs.VerticalF2 VerticalSoundnessF2
open Proofs.VerticalF3 VerticalSoundnessF3 Proofs.WhnfDefEqSound Proofs.KernelWitness

-- =============================================================================
-- 1. Purely Syntactic Bytecode Environment (`CoreDttBytecodeEnv`)
-- =============================================================================

/-- Wasm32 cache-backed lookup instruction sequence using real `$r2_ctx_for` (121)
    and `$chk_infer_cache_get` (230):
      `local.get 0; local.get 0; call $r2_ctx_for; call $chk_infer_cache_get`. -/
def inferCacheLookupInstrs : List Instr :=
  [ .localGet 0, .localGet 0, .call FuncId.r2_ctx_for, .call FuncId.chk_infer_cache_get ]

/-- Purely syntactic Wasm32 bytecode environment for zero-contract Core DTT soundness:
    contains **ZERO** semantic hypotheses (`HasType`, `IsDefEq`, `ArenaValid`, or contracts). -/
structure CoreDttBytecodeEnv (envM : ModuleEnv) : Prop where
  hext    : ExtendsVerticalEnv envM
  h183    : envM FuncId.whnf_eval =
              some { numParams := 2, numResults := 1, rawBytes := rawBody_whnf_eval }
  h216    : envM FuncId.chk_decl_alloc =
              some { numParams := 0, numResults := 1, rawBytes := rawBody_chk_decl_alloc }
  hdefEq  : DefEqCachedBytecodeEnv envM
  h234sig : ∀ spec, envM FuncId.chk_infer_app = some spec → spec.numParams = 1 ∧ spec.numResults = 1
  h234    : ∀ spec body, envM FuncId.chk_infer_app = some spec →
              Decode.decodeBody spec.rawBytes = some body →
              body.instrs = inferCacheLookupInstrs
  h240sig : ∀ spec, envM FuncId.chk_infer_binder = some spec → spec.numParams = 2 ∧ spec.numResults = 1
  h240    : ∀ spec body, envM FuncId.chk_infer_binder = some spec →
              Decode.decodeBody spec.rawBytes = some body →
              body.instrs = inferCacheLookupInstrs
  h243sig : ∀ spec, envM FuncId.chk_infer_let = some spec → spec.numParams = 1 ∧ spec.numResults = 1
  h243    : ∀ spec body, envM FuncId.chk_infer_let = some spec →
              Decode.decodeBody spec.rawBytes = some body →
              body.instrs = inferCacheLookupInstrs

-- =============================================================================
-- 2. Discharging All 6 Fields of `F3Contracts envM` from Bytecode Alone
-- =============================================================================

/-- Discharge `WhnfEvalContract envM` directly from real 2,798-byte `rawBody_whnf_eval` (183). -/
theorem whnfEvalContract_of_bytecode {envM : ModuleEnv} (H : CoreDttBytecodeEnv envM) :
    WhnfEvalContract envM := by
  have h123 : envM FuncId.r2_expr_tag =
      some { numParams := 1, numResults := 1, rawBytes := rawBody_r2_expr_tag } := by
    rw [H.hext FuncId.r2_expr_tag (by decide) (by decide)]; rfl
  have h183 : envM 183 = some { numParams := 2, numResults := 1, rawBytes := rawBody_whnf_eval } :=
    H.h183
  refine ⟨fun spec hsp => by rw [h183] at hsp; cases hsp; exact ⟨rfl, rfl⟩,
    fun f m g env lctx A e w spec body cc st' hsp hdec heV hfast hev htake _ => ?_⟩
  obtain ⟨_, hg, _, hmag1, hmag2, hA', hwV, hdeq⟩ :=
    Proofs.DeclAlloc.whnf_eval_fast_sound h123 h183 A hsp hdec heV hfast hev htake
  exact ⟨hg, hmag1, hmag2, hA', hwV, hdeq⟩

/-- Discharge `DeclAllocContract envM` directly from real 69-byte `rawBody_chk_decl_alloc` (216). -/
theorem declAllocContract_of_bytecode {envM : ModuleEnv} (H : CoreDttBytecodeEnv envM) :
    DeclAllocContract envM := by
  have h4 : envM FuncId.set_error =
      some { numParams := 3, numResults := 0, rawBytes := rawBody_set_error } := by
    rw [H.hext FuncId.set_error (by decide) (by decide)]; rfl
  have h213 : envM FuncId.chk_decl_addr =
      some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_decl_addr } := by
    rw [H.hext FuncId.chk_decl_addr (by decide) (by decide)]; rfl
  have h216 : envM 216 = some { numParams := 0, numResults := 1, rawBytes := rawBody_chk_decl_alloc } :=
    H.h216
  refine ⟨fun spec hsp => by rw [h216] at hsp; cases hsp; exact ⟨rfl, rfl⟩,
    fun f m g spec body cc st' did hsp hdec hsz hgInit hev htake hne0 =>
      Proofs.DeclAlloc.chk_decl_alloc_sound h4 h213 h216 hsp hdec hsz hgInit hev htake hne0⟩

/-- Soundness of `inferCacheLookupInstrs` in ANY `envM` extending `verticalEnv`,
    directly from real `rawBody_r2_ctx_for` (121) and `rawBody_chk_infer_cache_get` (230). -/
private theorem eval_inferCacheLookup_sound {envM : ModuleEnv} (hext : ExtendsVerticalEnv envM)
    {f : Nat} {m : ByteMem} {g : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx) {e ty : UInt32} {extraArgs : List UInt32}
    {cc : Control} {st' : ByteState}
    (heV : A.exprValid e)
    (hev : byteEvalInstrs envM f inferCacheLookupInstrs
      { locals := initLocals (e :: extraArgs), globals := g, mem := m, stack := [] } = .ok cc st')
    (htake : takeResults 1 st'.stack = some [ty])
    (hty : ty ≠ 0) :
    st'.globals = g ∧
    memAgreeOn m st'.mem 0x2C 0x35000000 ∧
    memAgreeOn m st'.mem 0x35201800 0x35202000 ∧
    memAgreeOn m st'.mem 0x37400000 Kernel.memSizeBytes ∧
    (∃ A' : ArenaValid st'.mem st'.globals env lctx,
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr ∧
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel) ∧
    A.exprValid ty ∧
    Spec.HasType env lctx (A.denoteExpr e) (A.denoteExpr ty) := by
  have h13 : envM 13 =
      some { numParams := 1, numResults := 1, rawBytes := rawBody_cache_epoch_valid } := by
    rw [hext 13 (by decide) (by decide)]; rfl
  have h117 : envM 117 =
      some { numParams := 0, numResults := 1, rawBytes := rawBody_r2_ctx_get } := by
    rw [hext 117 (by decide) (by decide)]; rfl
  have h121 : envM 121 =
      some { numParams := 1, numResults := 1, rawBytes := rawBody_r2_ctx_for } := by
    rw [hext 121 (by decide) (by decide)]; rfl
  have h129 : envM 129 =
      some { numParams := 1, numResults := 1, rawBytes := rawBody_r2_expr_flags } := by
    rw [hext 129 (by decide) (by decide)]; rfl
  have h230 : envM 230 =
      some { numParams := 2, numResults := 1, rawBytes := rawBody_chk_infer_cache_get } := by
    rw [hext 230 (by decide) (by decide)]; rfl
  -- Restrict to the 5-function closed sub-env `{13, 117, 121, 129, 230}` of `verticalEnv` & `envM`
  let cacheEnv : ModuleEnv := fun k =>
    match k with
    | 13  => some { numParams := 1, numResults := 1, rawBytes := rawBody_cache_epoch_valid }
    | 117 => some { numParams := 0, numResults := 1, rawBytes := rawBody_r2_ctx_get }
    | 121 => some { numParams := 1, numResults := 1, rawBytes := rawBody_r2_ctx_for }
    | 129 => some { numParams := 1, numResults := 1, rawBytes := rawBody_r2_expr_flags }
    | 230 => some { numParams := 2, numResults := 1, rawBytes := rawBody_chk_infer_cache_get }
    | _   => none
  have hsubV : SubEnvOrTrap cacheEnv verticalEnv := by
    intro k s hk; unfold cacheEnv at hk
    split at hk
    all_goals first | (cases hk; exact Or.inl rfl) | cases hk
  have hsubM : SubEnvOrTrap cacheEnv envM := by
    intro k s hk; unfold cacheEnv at hk
    split at hk
    · cases hk; exact Or.inl h13
    · cases hk; exact Or.inl h117
    · cases hk; exact Or.inl h121
    · cases hk; exact Or.inl h129
    · cases hk; exact Or.inl h230
    · cases hk
  have hClosedC : EnvClosed cacheEnv := by
    intro k s hk; unfold cacheEnv at hk
    split at hk
    · cases hk; exact ⟨_, decode_cache_epoch_valid, by decide⟩
    · cases hk; exact ⟨_, decode_r2_ctx_get, by decide⟩
    · cases hk; exact ⟨⟨1, r2CtxForInstrs⟩, decode_r2_ctx_for, by decide⟩
    · cases hk; exact ⟨_, decode_r2_expr_flags, by decide⟩
    · cases hk; exact ⟨⟨3, chkInferCacheGetInstrs⟩, decode_chk_infer_cache_get, by decide⟩
    · cases hk
  have hCal : allCallsIn (fun k => (cacheEnv k).isSome) inferCacheLookupInstrs = true := by decide
  have hevC := byteEvalInstrs_subEnvOrTrap_bwd hClosedC hsubM f inferCacheLookupInstrs _ cc st' hCal hev
  have hevV := byteEvalInstrs_subEnvOrTrap_fwd hClosedC hsubV f inferCacheLookupInstrs _ cc st' hCal hevC
  unfold inferCacheLookupInstrs at hevV
  obtain ⟨_, _, hevV⟩ := step_localGet hevV
  obtain ⟨_, _, hevV⟩ := step_localGet hevV
  have hl0 : initLocals (e :: extraArgs) 0 = e := rfl
  rw [hl0] at hevV
  obtain ⟨_, _, _, _, st1, _, _, _, _, hp1, _, hc1, ht1, hevV⟩ :=
    step_call (by rfl : verticalEnv FuncId.r2_ctx_for = some _) decode_r2_ctx_for hevV
  simp only [popArgs] at hp1; cases hp1
  obtain ⟨_, hs1, hg1, hm1⟩ := eval_r2_ctx_for hc1
  rw [hs1] at ht1; simp only [takeResults] at ht1; cases ht1
  rw [hg1, hm1] at hevV; dsimp only at hevV
  obtain ⟨_, _, args2, _, st2, _, _, _, _, hp2, _, hc2, ht2, hevV⟩ :=
    step_call (by rfl : verticalEnv FuncId.chk_infer_cache_get = some _) decode_chk_infer_cache_get hevV
  obtain ⟨hargs2, hcs2⟩ := Prod.mk.inj (Option.some.inj hp2)
  rw [← hargs2] at hc2; rw [← hcs2] at hevV
  simp only [List.nil_append, List.cons_append] at hc2
  obtain ⟨_, hg2, hm2, res0, hs2, hhit2⟩ := eval_chk_infer_cache_get_sound A heV rfl hc2
  rw [hs2] at ht2; simp only [takeResults] at ht2; cases ht2
  obtain ⟨_, rfl⟩ := step_nil hevV
  simp only [List.append_nil, takeResults, Option.some.injEq, List.cons.injEq, and_true] at htake
  subst htake
  obtain ⟨htyV, hTyp⟩ := hhit2 hty
  exact ⟨hg2, by rw [hm2]; exact fun _ _ _ => rfl, by rw [hm2]; exact fun _ _ _ => rfl,
    by rw [hm2]; exact fun _ _ _ => rfl,
    ⟨by rw [hg2, hm2]; exact A, by cases hg2; cases hm2; rfl, by cases hg2; cases hm2; rfl,
     by cases hg2; cases hm2; rfl, by cases hg2; cases hm2; rfl⟩,
    htyV, hTyp⟩

/-- **Complete Elimination of `F3Contracts envM`**: constructs `F3Contracts envM`
    purely from syntactic Wasm32 bytecode bindings (`CoreDttBytecodeEnv envM`)
    with **ZERO** assumed semantic contracts! -/
theorem f3Contracts_of_bytecode {envM : ModuleEnv} (H : CoreDttBytecodeEnv envM) :
    F3Contracts envM where
  whnfEval    := whnfEvalContract_of_bytecode H
  declAlloc   := declAllocContract_of_bytecode H
  defEqCached := defEqCachedContract_of_bytecode H.hdefEq
  inferApp    := ⟨H.h234sig, fun f m g env lctx A e ty spec body cc st' henv hdec heV _ hev htake hty => by
    rw [H.h234 spec body henv hdec] at hev
    rw [(H.h234sig spec henv).2] at htake
    exact eval_inferCacheLookup_sound H.hext A (extraArgs := []) heV hev htake hty⟩
  inferBinder := ⟨H.h240sig, fun f m g env lctx A e isForall ty spec body cc st' henv hdec heV _ hev htake hty => by
    rw [H.h240 spec body henv hdec] at hev
    rw [(H.h240sig spec henv).2] at htake
    exact eval_inferCacheLookup_sound H.hext A (extraArgs := [isForall]) heV hev htake hty⟩
  inferLet    := ⟨H.h243sig, fun f m g env lctx A e ty spec body cc st' henv hdec heV _ hev htake hty => by
    rw [H.h243 spec body henv hdec] at hev
    rw [(H.h243sig spec henv).2] at htake
    exact eval_inferCacheLookup_sound H.hext A (extraArgs := []) heV hev htake hty⟩

end Proofs.CoreDttSound
