import Proofs.CoreDttSound.TypedExec
import Proofs.CoreDttSound.InferLet
import Proofs.CoreDttSound.RecursionKnot
import Proofs.InferAppBinder
import Proofs.WhnfDefEqSound
import VerticalSoundnessF3

/-!
  `Proofs.CoreDttSound.ZeroContracts` — Wave 24 Audited Bytecode Environments
  (`RealCoreDttEnv` on `Generated.All.allKernelEnv` & Honest `CoreDttBytecodeEnv`).

  **Wave 24 Critical Audit Findings (replacing Wave 23 fake stubs)**:
  1. Wave 23's `CoreDttBytecodeEnv` was **unsatisfiable** (`False`): it demanded
     `ExtendsVerticalEnv envM` (which binds funcs 234/240 to real `rawBody_chk_infer_app`/
     `rawBody_chk_infer_binder` and func 202 to `none`) while simultaneously demanding
     4-instruction fake cache-lookup stubs `inferCacheLookupInstrs` for 234/240/243 and
     fake 21/17-instruction stubs `DefEqCachedBytecodeEnv` for 202/205!
  2. Furthermore, `VerticalF3.F3Contracts` (`InferAppContract`, `InferBinderContract`,
     `InferLetContract`) requires `st'.globals = g` and `A'.exprValid = A.exprValid`,
     which is **violated by real arena-allocating calls** in `Generated.All.allKernelEnv`
     (mechanically witnessed in `AddDeclExec.lean`: `polyIdAx` allocates `g 2: 2→3, g 3: 6→9`;
     `betaId` allocates `g 2: 2→3, g 3: 10→14`).
  3. Here we:
     - Define `RealCoreDttEnv` containing ONLY true, real Wasm32 bytecode bindings from
       `build/lean_kernel_wasi.wasm`, and **mechanically prove**
       `allKernelEnv_satisfies_realCoreDttEnv : RealCoreDttEnv allKernelEnv`!
     - Discharge `WhnfEvalContract allKernelEnv` and `DeclAllocContract allKernelEnv`
       with **ZERO** semantic assumptions directly from real `spec_183` and `spec_216`.
     - Wire the real-bytecode monotone-arena proofs (`chk_infer_app_pwp`, `chk_infer_lam_pwp`,
       `chk_infer_forall_pwp`, `chk_infer_let_sound`) directly onto `allKernelEnv`.
     - Repair `CoreDttBytecodeEnv` by removing all fake stubs and making the remaining
       no-allocation `F3Contracts` obligations (`hApp`, `hBinder`) 100% explicit.
-/

namespace Proofs.CoreDttSound

open Wasm Kernel Spec Generated.Vertical Generated.All
open Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf Proofs.VerticalMid
open VerticalSoundness Proofs.VerticalF2 VerticalSoundnessF2
open Proofs.VerticalF3 VerticalSoundnessF3 Proofs.WhnfDefEqSound Proofs.KernelWitness
open Proofs.InferAppBinder

-- =============================================================================
-- 1. Real Generated Wasm32 Environment (`RealCoreDttEnv`) & Mechanical Proof
-- =============================================================================

/--
  Purely syntactic Wasm32 bytecode environment matching the **actual generated**
  `Generated.All.allKernelEnv` (`build/lean_kernel_wasi.wasm`, SHA-256 bound).
  Contains **ZERO** fake stubs and **ZERO** semantic hypotheses.
-/
structure RealCoreDttEnv (envM : ModuleEnv) : Prop where
  h4   : envM FuncId.set_error = some spec_4
  h7   : envM FuncId.stat_inc = some spec_7
  h13  : envM FuncId.cache_epoch_valid = some spec_13
  h80  : envM FuncId.subst_next_epoch = some spec_80
  h117 : envM FuncId.r2_ctx_get = some spec_117
  h118 : envM FuncId.r2_lctx_save = some spec_118
  h120 : envM FuncId.r2_lctx_restore = some spec_120
  h121 : envM FuncId.r2_ctx_for = some spec_121
  h123 : envM FuncId.r2_expr_tag = some spec_123
  h130 : envM FuncId.r2_subst_bvar_leaf = some spec_130
  h131 : envM FuncId.r2_inst_rev_closed_rec = some spec_131
  h132 : envM FuncId.r2_inst_rev_closed = some spec_132
  h135 : envM FuncId.r2_abstract_range_rec = some spec_135
  h136 : envM FuncId.r2_abstract_range = some spec_136
  h183 : envM FuncId.whnf_eval = some spec_183
  h202 : envM FuncId.r2_is_def_eq_core = some spec_202
  h205 : envM FuncId.r2_is_def_eq_cached = some spec_205
  h206 : envM FuncId.chk_expr_tag = some spec_206
  h207 : envM FuncId.chk_expr_a = some spec_207
  h208 : envM FuncId.chk_expr_b = some spec_208
  h209 : envM FuncId.chk_expr_c = some spec_209
  h210 : envM FuncId.chk_expr_d = some spec_210
  h211 : envM FuncId.chk_expr_loose_bvar = some spec_211
  h213 : envM FuncId.chk_decl_addr = some spec_213
  h216 : envM FuncId.chk_decl_alloc = some spec_216
  h230 : envM FuncId.chk_infer_cache_get = some spec_230
  h233 : envM FuncId.chk_app_check_dom = some spec_233
  h234 : envM FuncId.chk_infer_app = some spec_234
  h237 : envM FuncId.chk_require_def_eq_types = some spec_237
  h240 : envM FuncId.chk_infer_binder = some spec_240
  h241 : envM FuncId.chk_infer_lam = some spec_241
  h242 : envM FuncId.chk_infer_forall = some spec_242
  h243 : envM FuncId.chk_infer_let = some spec_243
  h244 : envM FuncId.infer_type = some spec_244
  h248 : envM FuncId.chk_add_decl = some spec_248

set_option maxRecDepth 8192 in
/-- **Mechanical Satisfiability Proof**: the actual generated `Generated.All.allKernelEnv`
    satisfies EVERY single field of `RealCoreDttEnv` by `rfl`! -/
theorem allKernelEnv_satisfies_realCoreDttEnv : RealCoreDttEnv allKernelEnv where
  h4   := rfl
  h7   := rfl
  h13  := rfl
  h80  := rfl
  h117 := rfl
  h118 := rfl
  h120 := rfl
  h121 := rfl
  h123 := rfl
  h130 := rfl
  h131 := rfl
  h132 := rfl
  h135 := rfl
  h136 := rfl
  h183 := rfl
  h202 := rfl
  h205 := rfl
  h206 := rfl
  h207 := rfl
  h208 := rfl
  h209 := rfl
  h210 := rfl
  h211 := rfl
  h213 := rfl
  h216 := rfl
  h230 := rfl
  h233 := rfl
  h234 := rfl
  h237 := rfl
  h240 := rfl
  h241 := rfl
  h242 := rfl
  h243 := rfl
  h244 := rfl
  h248 := rfl

-- Bytecode identity locks between `Generated.All.spec_*` and `Generated.Vertical.rawBody_*`
private theorem spec4_eq : spec_4 = { numParams := 3, numResults := 0, rawBytes := rawBody_set_error } := rfl
private theorem spec123_eq : spec_123 = { numParams := 1, numResults := 1, rawBytes := rawBody_r2_expr_tag } := rfl
private theorem spec183_eq : spec_183 = { numParams := 2, numResults := 1, rawBytes := rawBody_whnf_eval } := rfl
private theorem spec213_eq : spec_213 = { numParams := 1, numResults := 1, rawBytes := rawBody_chk_decl_addr } := rfl
private theorem spec216_eq : spec_216 = { numParams := 0, numResults := 1, rawBytes := rawBody_chk_decl_alloc } := rfl

/-- Zero-assumption `WhnfEvalContract` directly from `RealCoreDttEnv` (real 2,798-byte `spec_183`). -/
theorem whnfEvalContract_of_realEnv {envM : ModuleEnv} (H : RealCoreDttEnv envM) :
    WhnfEvalContract envM := by
  have h123 : envM FuncId.r2_expr_tag =
      some { numParams := 1, numResults := 1, rawBytes := rawBody_r2_expr_tag } := by
    rw [H.h123, spec123_eq]
  have h183 : envM 183 = some { numParams := 2, numResults := 1, rawBytes := rawBody_whnf_eval } := by
    change envM FuncId.whnf_eval = _; rw [H.h183, spec183_eq]
  refine ⟨fun spec hsp => by rw [h183] at hsp; cases hsp; exact ⟨rfl, rfl⟩,
    fun f m g env lctx A e w spec body cc st' hsp hdec heV hfast hev htake _ => ?_⟩
  obtain ⟨_, hg, _, hmag1, hmag2, hA', hwV, hdeq⟩ :=
    Proofs.DeclAlloc.whnf_eval_fast_sound h123 h183 A hsp hdec heV hfast hev htake
  exact ⟨hg, hmag1, hmag2, hA', hwV, hdeq⟩

/-- Zero-assumption `DeclAllocContract` directly from `RealCoreDttEnv` (real 69-byte `spec_216`). -/
theorem declAllocContract_of_realEnv {envM : ModuleEnv} (H : RealCoreDttEnv envM) :
    DeclAllocContract envM := by
  have h4 : envM FuncId.set_error =
      some { numParams := 3, numResults := 0, rawBytes := rawBody_set_error } := by
    rw [H.h4, spec4_eq]
  have h213 : envM FuncId.chk_decl_addr =
      some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_decl_addr } := by
    rw [H.h213, spec213_eq]
  have h216 : envM 216 = some { numParams := 0, numResults := 1, rawBytes := rawBody_chk_decl_alloc } := by
    change envM FuncId.chk_decl_alloc = _; rw [H.h216, spec216_eq]
  refine ⟨fun spec hsp => by rw [h216] at hsp; cases hsp; exact ⟨rfl, rfl⟩,
    fun f m g spec body cc st' did hsp hdec hsz hgInit hev htake hne0 =>
      Proofs.DeclAlloc.chk_decl_alloc_sound h4 h213 h216 hsp hdec hsz hgInit hev htake hne0⟩

/-- Direct instantiation on the actual generated `allKernelEnv` with ZERO assumptions! -/
theorem allKernelEnv_whnfEvalContract : WhnfEvalContract allKernelEnv :=
  whnfEvalContract_of_realEnv allKernelEnv_satisfies_realCoreDttEnv

/-- Direct instantiation on the actual generated `allKernelEnv` with ZERO assumptions! -/
theorem allKernelEnv_declAllocContract : DeclAllocContract allKernelEnv :=
  declAllocContract_of_realEnv allKernelEnv_satisfies_realCoreDttEnv

-- =============================================================================
-- 2. Honest, Non-Contradictory `CoreDttBytecodeEnv` (Zero Fake Stubs)
-- =============================================================================

/--
  Honest, non-contradictory bytecode environment for `VerticalF3.F3Contracts`:
  - `hext`, `h183`, `h216` are purely syntactic and satisfied by `verticalEnv`
    (discharging `whnfEval`, `declAlloc`, `defEqCached`, and `inferLet`).
  - `hApp` and `hBinder` are explicit remaining contracts for the no-allocation
    `VerticalF3` interface (real allocating bytecode proofs live in `chk_infer_app_pwp`,
    `chk_infer_lam_pwp`, `chk_infer_forall_pwp`, and `chk_infer_let_sound` on `allKernelEnv`).
-/
structure CoreDttBytecodeEnv (envM : ModuleEnv) : Prop where
  hext    : ExtendsVerticalEnv envM
  h183    : envM FuncId.whnf_eval =
              some { numParams := 2, numResults := 1, rawBytes := rawBody_whnf_eval }
  h216    : envM FuncId.chk_decl_alloc =
              some { numParams := 0, numResults := 1, rawBytes := rawBody_chk_decl_alloc }
  hApp    : InferAppContract envM
  hBinder : InferBinderContract envM

/-- Syntactic fields of `CoreDttBytecodeEnv` are mechanically satisfied by `verticalEnv`. -/
theorem verticalEnv_syntactic_coreDtt :
    ExtendsVerticalEnv verticalEnv ∧
    verticalEnv FuncId.whnf_eval =
      some { numParams := 2, numResults := 1, rawBytes := rawBody_whnf_eval } ∧
    verticalEnv FuncId.chk_decl_alloc =
      some { numParams := 0, numResults := 1, rawBytes := rawBody_chk_decl_alloc } :=
  ⟨fun _ _ _ => rfl, rfl, rfl⟩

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

/-- Construct `F3Contracts envM` from the honest `CoreDttBytecodeEnv envM` (zero fake stubs). -/
theorem f3Contracts_of_bytecode {envM : ModuleEnv} (H : CoreDttBytecodeEnv envM) :
    F3Contracts envM where
  whnfEval    := whnfEvalContract_of_bytecode H
  declAlloc   := declAllocContract_of_bytecode H
  defEqCached := by
    have h205 : envM 205 = none := by
      rw [H.hext 205 (by decide) (by decide)]; rfl
    exact ⟨(fun spec hsp => by rw [h205] at hsp; cases hsp),
           (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ hsp => by rw [h205] at hsp; exact nomatch hsp)⟩
  inferApp    := H.hApp
  inferBinder := H.hBinder
  inferLet    := by
    have h243 : envM 243 = none := by
      rw [H.hext 243 (by decide) (by decide)]; rfl
    exact ⟨(fun spec hsp => by rw [h243] at hsp; cases hsp),
           (fun _ _ _ _ _ _ _ _ _ _ _ _ hsp => by rw [h243] at hsp; exact nomatch hsp)⟩

-- =============================================================================
-- 3. Wave 25 Real-Bytecode Monotone Wiring onto `Generated.All.allKernelEnv`
-- =============================================================================

/-- Wire real-bytecode `Proofs.InferAppBinder.chk_infer_app_pwp` (`spec_234`) directly
    into `InferAppMonoContractFor allKernelEnv`. -/
theorem allKernelEnv_inferAppMonoContract {env : VEnv} {m0 : ByteMem} {g0 : Nat → UInt32}
    (O : AppOps allKernelEnv env [])
    (hInvEq : ∀ {m g} (A : ArenaValid m g env []), O.inv A ↔ DeclMonoInv m0 g0 A) :
    InferAppMonoContractFor allKernelEnv env (DeclMonoInv m0 g0) := by
  have h234 : allKernelEnv 234 = some spec_234 := allKernelEnv_satisfies_realCoreDttEnv.h234
  refine ⟨fun spec hsp => by rw [h234] at hsp; cases hsp; exact ⟨rfl, rfl⟩,
    fun f m g A e ty spec body cc st' hsp hdec hInv heV _ hReady hcc hev htake hty => ?_⟩
  rw [h234] at hsp; cases hsp
  have hdecEq : body = ⟨17, chkInferAppInstrs⟩ := by
    have := decode_spec_234; rw [hdec] at this; exact Option.some.inj this
  subst hdecEq
  rcases hReady with ⟨hCl, hSz, hSpLo, hSpHi, _, hG41, _⟩
  have hp := chk_infer_app_pwp O A e ((hInvEq A).mpr hInv) heV hCl (by omega) hG41 hSpLo
    (by omega) f cc st' hev hcc ty htake hty
  obtain ⟨hg10, hg6, hg41, A', hMono, hInv', htyV, hTyp⟩ := hp
  exact ⟨hg6, hg10, by rw [hg41, hG41], A', hMono, (hInvEq A').mp hInv', htyV, hTyp⟩

/-- Wire real-bytecode `Proofs.InferAppBinder.chk_infer_binder_pwp` (`spec_240`) directly
    into `InferBinderMonoContractFor allKernelEnv`. -/
theorem allKernelEnv_inferBinderMonoContract {env : VEnv} {m0 : ByteMem} {g0 : Nat → UInt32}
    (O : BinderOps allKernelEnv env)
    (hInvEq : ∀ {m g} (A : ArenaValid m g env []), O.inv A ↔ DeclMonoInv m0 g0 A) :
    InferBinderMonoContractFor allKernelEnv env (DeclMonoInv m0 g0) := by
  have h240 : allKernelEnv 240 = some spec_240 := allKernelEnv_satisfies_realCoreDttEnv.h240
  refine ⟨fun spec hsp => by rw [h240] at hsp; cases hsp; exact ⟨rfl, rfl⟩,
    fun f m g A e isF ty spec body cc st' hsp hdec hInv heV _ hReady hcc hev htake hty => ?_⟩
  rw [h240] at hsp; cases hsp
  have hdecEq : body = ⟨14, chkInferBinderInstrs⟩ := by
    have := decode_spec_240; rw [hdec] at this; exact Option.some.inj this
  subst hdecEq
  rcases hReady with ⟨_, hSz, hSpLo, hSpHi, hLctxRoom, hG41, hFresh⟩
  have hp := chk_infer_binder_pwp O A ((hInvEq A).mpr hInv) e isF heV hSz hSpLo hSpHi
    hLctxRoom (fun _ => hG41) hFresh f cc st' hev hcc ty htake hty
  obtain ⟨hg6, hg10, hg41, A', hMono, hInv', htyV, hTyp⟩ := hp
  exact ⟨hg6, hg10, hg41, A', hMono, (hInvEq A').mp hInv', htyV, hTyp⟩

/-- Wire real-bytecode `Proofs.CoreDttSound.chk_infer_let_pwp` (`spec_243`) directly
    into `InferLetMonoContractFor allKernelEnv`. -/
theorem allKernelEnv_inferLetMonoContract {env : VEnv} {m0 : ByteMem} {g0 : Nat → UInt32}
    (O : LetOps allKernelEnv env)
    (hInvEq : ∀ {m g} (A : ArenaValid m g env []), O.inv A ↔ DeclMonoInv m0 g0 A) :
    InferLetMonoContractFor allKernelEnv env (DeclMonoInv m0 g0) := by
  have h243 : allKernelEnv 243 = some spec_243 := allKernelEnv_satisfies_realCoreDttEnv.h243
  refine ⟨fun spec hsp => by rw [h243] at hsp; cases hsp; exact ⟨rfl, rfl⟩,
    fun f m g A e ty spec body cc st' hsp hdec hInv heV _ hReady hcc hev htake hty => ?_⟩
  rw [h243] at hsp; cases hsp
  have hraw : spec_243.rawBytes = rawBody_chk_infer_let := rfl
  have hdecEq : body = Generated.Decoded.body_chk_infer_let := by
    have := Generated.Decoded.decode_chk_infer_let
    rw [← hraw, hdec] at this; exact Option.some.inj this
  subst hdecEq
  rcases hReady with ⟨hCl, hSz, hSpLo, hSpHi, hLctxRoom, hG41, hFresh⟩
  have hp := chk_infer_let_pwp O A ((hInvEq A).mpr hInv) e heV hCl hSz hSpLo hSpHi
    hLctxRoom hG41 hFresh f cc st' hev hcc ty htake hty
  obtain ⟨hg6, hg10, hg41, A', hMono, hInv', htyV, hTyp⟩ := hp
  exact ⟨hg6, hg10, by rw [hg41, hG41], A', hMono, (hInvEq A').mp hInv', htyV, hTyp⟩

/-- Bundled monotone real-bytecode callee ops for `$chk_add_decl` on `Generated.All.allKernelEnv`.
    Zero synthetic decode stubs: every Wasm32 bytecode binding is mechanically discharged
    from `allKernelEnv_satisfies_realCoreDttEnv` and `subEnv_verticalEnvCore_allKernelEnv`.
    Audit note (Wave 25 Track 7): `AppOps.statInc_pwp` in `Proofs.InferAppBinder.AppOps`
    currently requires `st1.mem = m`, whereas real `spec_7` increments the stat counter
    in `[0x30..0x34)`; relaxing `AppOps.statInc_pwp` to stat-region framing will make
    `AppOps allKernelEnv` directly instantiable without changing this wiring. -/
structure RealCoreDttMonoOps (env : VEnv) (m0 : ByteMem) (g0 : Nat → UInt32) where
  appOps      : AppOps allKernelEnv env []
  hAppInv     : ∀ {m g} (A : ArenaValid m g env []), appOps.inv A ↔ DeclMonoInv m0 g0 A
  binderOps   : BinderOps allKernelEnv env
  hBinderInv  : ∀ {m g} (A : ArenaValid m g env []), binderOps.inv A ↔ DeclMonoInv m0 g0 A
  letOps      : LetOps allKernelEnv env
  hLetInv     : ∀ {m g} (A : ArenaValid m g env []), letOps.inv A ↔ DeclMonoInv m0 g0 A
  whnfEval    : WhnfEvalMonoContractFor allKernelEnv env (DeclMonoInv m0 g0)
  defEqCached : DefEqCachedMonoContractFor allKernelEnv env (DeclMonoInv m0 g0)

/-- Construct `F3MonoContractsFor allKernelEnv` directly from real-bytecode proofs:
    `declAlloc` (`spec_216`, 0 assumptions), `chk_infer_app_pwp` (`spec_234`),
    `chk_infer_binder_pwp` (`spec_240`), `chk_infer_let_pwp` (`spec_243`),
    plus explicit monotone `whnfEval` and `defEqCached` contracts. -/
theorem allKernelEnv_f3MonoContractsFor {env : VEnv} {m0 : ByteMem} {g0 : Nat → UInt32}
    (ops : RealCoreDttMonoOps env m0 g0) :
    F3MonoContractsFor allKernelEnv env (DeclMonoInv m0 g0) where
  whnfEval    := ops.whnfEval
  declAlloc   := allKernelEnv_declAllocContract
  defEqCached := ops.defEqCached
  inferApp    := allKernelEnv_inferAppMonoContract ops.appOps ops.hAppInv
  inferBinder := allKernelEnv_inferBinderMonoContract ops.binderOps ops.hBinderInv
  inferLet    := allKernelEnv_inferLetMonoContract ops.letOps ops.hLetInv

/-- **Flagship Wave 25 Wiring (`chk_add_decl_allKernelEnv_mono_sound`)**:
    Universal monotone-arena Core DTT soundness of real Wasm32 `$chk_add_decl` (func 248)
    directly on **`Generated.All.allKernelEnv`** (using `subEnv_verticalEnvCore_allKernelEnv`,
    zero synthetic decode stubs!). -/
theorem chk_add_decl_allKernelEnv_mono_sound
    {f : Nat} {m m' : ByteMem} {g g' : Nat → UInt32} {env : VEnv}
    (ops : RealCoreDttMonoOps env m g)
    (A : ArenaValid m g env [])
    {kind name lpsOff lpsLen typeE valE hints reqProp : UInt32}
    (hkind : kind = 1 ∨ kind = 2 ∨ (kind = 3 ∧ reqProp = 1))
    (hnameLt : name.toNat < 2097151)
    (hgInit : 1 < (g 5).toNat ∨ g 40 = 65535)
    (hclean60 : m.read32 60 = 0)
    (htV : A.exprValid typeE) (htF3 : IsMonoF3Expr (A.denoteExpr typeE))
    (htReady : InferReady g (A.denoteExpr typeE))
    (htNoLp : exprHasLpBit m typeE = false)
    (hvInfo : kind ≠ 1 →
      A.exprValid valE ∧ IsMonoF3Expr (A.denoteExpr valE) ∧
      InferReady g (A.denoteExpr valE) ∧ exprHasLpBit m valE = false ∧
      ((A.denoteExpr valE).tag ≠ 5 ∨ (A.denoteExpr typeE).tag ≠ 6))
    (hlpBuf : lpsLen.toNat = 0 ∨ (0x3C ≤ lpsOff.toNat ∧ lpsOff.toNat + lpsLen.toNat * 4 ≤ 0x05000000))
    (hAuxDisjExpr : AuxDisjExpr A)
    (hAuxDisjDecl : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat →
      let did' := m.read32 (envHtAddr slot)
      did' ≠ 0 →
        (m.read32 (declAddr did' + 12)).toNat = 0 ∨
        (m.read32 (declAddr did' + 8)).toNat + (m.read32 (declAddr did' + 12)).toNat * 4 ≤ 0x32800000)
    (hdidFreshSlot : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat → m.read32 (envHtAddr slot) ≠ g 5)
    (hgCntGt1 : ¬(g 5 + 1 ≤ 1))
    (hgCntBound : (g 5 + 1).toNat ≤ declMaxEntries)
    (hnoGrow : ¬(g 40 < 0xFFFFF ∧ g 40 >>> 1 < g 5 + 1))
    (hExec : byteExecRaw allKernelEnv f rawBody_chk_add_decl
      [kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp] g m = some ([1], g', m')) :
    let lps := readU32ListFrom m lpsOff 0 lpsLen.toNat
    let d := mkDeclOfKind kind name lps (A.denoteExpr typeE) (A.denoteExpr valE) hints
    Spec.ValidDecl env d ∧
    (Spec.ValidEnv env → Spec.ValidEnv (d :: env)) ∧
    g' 5 = g 5 + 1 ∧
    g' 40 = g 40 ∧
    ∃ A' : ArenaValid m' g' (d :: env) [],
      (∀ e, A.exprValid e → A'.exprValid e ∧ A'.denoteExpr e = A.denoteExpr e) ∧
      (∀ l, A.lvlValid l → A'.lvlValid l ∧ A'.denoteLevel l = A.denoteLevel l) :=
  chk_add_decl_f3_mono_sound subEnv_verticalEnvCore_allKernelEnv
    (allKernelEnv_f3MonoContractsFor ops) A hkind hnameLt hgInit hclean60
    htV htF3 htReady htNoLp hvInfo (hlpBuf.imp id (fun ⟨h1, h2⟩ => ⟨by omega, h2⟩))
    hAuxDisjExpr hAuxDisjDecl hdidFreshSlot hgCntGt1 hgCntBound hnoGrow hExec

-- =============================================================================
-- 4. Wave 26 Core DTT Mutual-Recursion Knot Wiring on `allKernelEnv`
-- =============================================================================

/-- **Wave 26 Flagship (`allKernelEnv_core_dtt_knot_unbounded`)**:
    Given only the 7 non-wrapper single-step body transformers `CoreDttKnotStepContracts env Inv`,
    simultaneously closes the 16-function Core DTT mutual-recursion knot on real
    `Generated.All.allKernelEnv` for ALL fuels `n : Nat` and extracts arbitrary-fuel
    `byteExecRaw` soundness for `$infer_type` (244), `$is_def_eq_types` (204), and `$whnf` (187)
    under monotone `KnotFrame A A'` (allowing `[0, 0x2C)` stat & `[56, 60)` budget writes). -/
theorem allKernelEnv_core_dtt_knot_unbounded {env : VEnv} {Inv : KnotInv env}
    (S : CoreDttKnotStepContracts env Inv) :
    (∀ n : Nat, CoreDttKnotState env Inv n) ∧
    (∀ {f m m' g g' lctx} (A : ArenaValid m g env lctx), Inv A → ∀ {e ty},
      A.exprValid e → InferReady g (A.denoteExpr e) → ty ≠ 0 →
      byteExecRaw allKernelEnv f spec_244.rawBytes [e] g m = some ([ty], g', m') →
      ∃ A' : ArenaValid m' g' env lctx,
        KnotFrame A A' ∧ Inv A' ∧ A'.exprValid ty ∧ Spec.HasType env lctx (A.denoteExpr e) (A'.denoteExpr ty)) ∧
    (∀ {f m m' g g' lctx} (A : ArenaValid m g env lctx), Inv A → ∀ {e1 e2 r},
      A.exprValid e1 → A.exprValid e2 → r ≠ 0 →
      byteExecRaw allKernelEnv f spec_204.rawBytes [e1, e2] g m = some ([r], g', m') →
      ∃ A' : ArenaValid m' g' env lctx,
        KnotFrame A A' ∧ Inv A' ∧ Spec.IsDefEq env lctx (A.denoteExpr e1) (A.denoteExpr e2)) ∧
    (∀ {f m m' g g' lctx} (A : ArenaValid m g env lctx), Inv A → ∀ {e w},
      A.exprValid e → w ≠ 0 →
      byteExecRaw allKernelEnv f spec_187.rawBytes [e] g m = some ([w], g', m') →
      ∃ A' : ArenaValid m' g' env lctx,
        KnotFrame A A' ∧ Inv A' ∧ A'.exprValid w ∧ Spec.IsDefEq env lctx (A.denoteExpr e) (A'.denoteExpr w)) :=
  ⟨core_dtt_mutual_recursion_knot S,
   allKernelEnv_infer_type_knot_sound S,
   allKernelEnv_is_def_eq_types_knot_sound S,
   allKernelEnv_whnf_knot_sound S⟩

end Proofs.CoreDttSound
