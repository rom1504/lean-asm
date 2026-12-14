import Proofs.Completeness.DeclComplete
import Proofs.Completeness.LetComplete
import Proofs.Completeness.AppComplete
import Proofs.Completeness.BinderComplete
import Proofs.Completeness.FusedDeclPairComplete
import Proofs.Completeness.DefEqComplete
import Proofs.Completeness.DefEqStructComplete
import Proofs.Completeness.DefEqCacheMissComplete
import Proofs.Completeness.DefEqBindingEtaComplete
import Proofs.Completeness.WhnfComplete
import Proofs.Completeness.WhnfDeltaConstComplete
import Proofs.Completeness.WhnfStepsComplete
import Proofs.Completeness.MultiFusedDeclPairComplete
import Proofs.Completeness.MultiBinderComplete
import Proofs.Completeness.MultiLetComplete
import Proofs.KernelWitness.WitnessAsts
import Generated.AllKernelBytes

/-!
  `Proofs.Completeness.AuditDischarge` — Wave 26–28 Real-Bytecode Discharges on
  `Generated.All.allKernelEnv` & Candid `C1` Audit.

  **Wave 28 Status of `C1` (`TypingCompletenessContractsMono` over size-indexed `VExpr → Nat`)**:
  1. **Size-Indexed Budgets**: `TypingCompletenessContractsMono envM (lStep eStep : VExpr → Nat)`
     eliminates Option B's constant-budget vacuity warning while keeping legacy wrappers 100% green.
  2. **`declAllocSpec`**: DISCHARGED on `allKernelEnv` & `verticalEnv`.
  3. **`ensureSortComplete`**: DISCHARGED for `$ensure_sort` over `ArenaMono` + `ArenaBudget`,
     and ZERO-CONTRACT DISCHARGED on syntactic `.sort u` (`ensureSortComplete_sort_mono_allKernelEnv`).
     Open: `$whnf` completeness on iota/proj/quotient/general-beta terms def-eq to `.sort u`.
  4. **`inferTypeComplete`**: DISCHARGED on `allKernelEnv` (real Wasm32 bytecode, zero synthetic stubs):
     - Cache-hit (`tag ≥ 2`, `inferTypeComplete_cache_hit_mono_allKernelEnv`) & `FVar` (`tag = 1`).
     - Cache-miss `Sort` (`tag = 2`): L1 hit (`inferTypeComplete_sort_miss_mono_allKernelEnv`) AND
       **`$expr_mk_sort` (`spec_66`) L1-miss allocation** (`expr_mk_sort_miss_complete_allKernelEnv`
       in `SortMissComplete.lean`, consuming 1 expr from `ArenaBudget` and extending `CompleteState`).
     - Cache-miss `Const` (`tag = 3`): mono & no-lp poly (`inferTypeComplete_const_miss_mono_allKernelEnv`)
       AND **polymorphic `Const` with level params** (`$r2_subst_levels` `r2_subst_levels_poly_triple`
       + `$expr_subst_levels` `Sort` branch `expr_subst_levels_sort_complete_allKernelEnv` in `PolyConstComplete.lean`).
     - `MData` (`tag = 11` structural step).
     - **Multi-arg `App` (`tag = 4`, arbitrary `n ≥ 1`)**: `$infer_type` dispatch+epilogue AND full 847-byte
       **`$chk_infer_app` (`spec_234`) arbitrary-depth `n ≥ 1` completeness**
       (`chk_infer_app_n_complete_allKernelEnv` in `MultiAppComplete.lean` + `MultiAppSpine.lean`, covering
       spine collection, in-place Work Stack B reversal for `n > 1`, lazy `$r2_inst_rev_closed`,
       both syntactic `ForallE` and `$whnf` paths, `$chk_app_check_dom`, and `$chk_infer_cache_put`).
     - **Multi-binder `Lam` (`tag = 5`) & `ForallE` (`tag = 6`, arbitrary `n ≥ 1`)**: `$infer_type`
       dispatch+epilogue AND full 479-byte **`$chk_infer_binder` (`spec_240`) arbitrary-depth `n ≥ 1`
       completeness** (`chk_infer_binder_n_complete_allKernelEnv` in `MultiBinderComplete.lean` +
       `MultiBinderSpine.lean`, covering count loop, down loop, body inference, and both `Lam`/`ForallE` up loops).
     - **Multi-binder `LetE` (`tag = 7`, arbitrary `n ≥ 1`)**: full 403-byte **`$chk_infer_let` (`spec_243`)
       arbitrary-depth `n ≥ 1` completeness** (`chk_infer_let_n_complete_allKernelEnv` in
       `MultiLetComplete.lean` + `MultiLetSpine.lean`, covering count loop, down loop, body inference,
       no-fvar early exit at any `j > 0`, and `expr_abstract1` + `expr_instantiate1` up-loop).
  5. **`verifyPairComplete`** (`$chk_verify_decl_pair`, `spec_247`, 391 bytes):
     - Non-`(Lam, ForallE)` fallback path DISCHARGED (`verifyPairComplete_nonlam_mono_allKernelEnv`).
     - **Multi-binder (`n ≥ 1`) fused `(Lam, ForallE)` peeling loop** DISCHARGED
       (`chk_count_lam_forall_n_triple` + `verifyPairComplete_fused_lam_forall_n_allKernelEnv`
       in `MultiFusedDeclPairComplete.lean`, covering both `vDom = tDom` fast path and `vDom ≠ tDom`
       DefEq domain check at every iteration `k < n`, plus `def` `reqProp = 0` and `thm` `reqProp = 1`).
  6. **`$is_def_eq_types` (`spec_204`), `$r2_is_def_eq_cached` (`spec_205`, 506B), `$r2_is_def_eq_core` (`spec_202`, 1,098B)**:
     - **Pointer-identical fast path (`e1 = e2`)**: ZERO-CONTRACT DISCHARGED (`r2_is_def_eq_cached_refl_allKernelEnv`,
       `is_def_eq_types_refl_allKernelEnv` in `DefEqComplete.lean`, zero allocations).
     - **2-way DefEq cache hit path**: ZERO-CONTRACT DISCHARGED (`r2_is_def_eq_cached_hit_allKernelEnv`,
       `is_def_eq_types_hit_allKernelEnv` in `DefEqComplete.lean`, zero allocations).
     - **2-way DefEq cache-miss write path (16-byte `i64` LRU eviction + store)**: DISCHARGED
       (`defeq_cache_store_block_wp` in `DefEqCacheStore.lean`; `r2_is_def_eq_cached_miss_allKernelEnv` &
       `is_def_eq_types_miss_allKernelEnv` in `DefEqCacheMissComplete.lean`, covering way-0 empty,
       way-1 empty, and 16-byte `i64Load`/`i64Store` way-0→way-1 eviction).
     - **Syntactic `Sort`/`Const`/`App`/`Lam`/`ForallE` structural equivalence**: DISCHARGED on real 1,098-byte
       `$r2_is_def_eq_core` (`r2_is_def_eq_core_struct_allKernelEnv` in `DefEqStructComplete.lean`, under `ArenaBudget` + `ArenaMono`).
     - **DefEq Sub-Helpers (`DefEqHelpersComplete.lean`, `DefEqBindingEtaComplete.lean`)**: DISCHARGED on `allKernelEnv`
       under `ArenaBudget` + `ArenaMono` + `CompleteState`: `$r2_def_eq_leaf` (non-leaf `-1`, `Sort` equal-ptr & general
       `$r2_level_is_equiv`, `BVar`), `$r2_levels_equiv` (equal-ptr & general), `$r2_is_def_eq_spine` (301B `App`-spine
       congruence), `$r2_is_def_eq_binding` (351B `Lam`/`ForallE`), and `$r2_def_eq_eta` (91B eta equivalence).
  7. **`$whnf` (`spec_187`), `$whnf_core` (`spec_184`), `$whnf_eval` (`spec_183`, 2,798B), `$r2_whnf_cache_store` (`spec_171`, 429B)**:
     - **Already-WHNF fast-path normal forms (`Sort`, `Lam`, `ForallE`, `BVar`, `LitNat`, `LitStr`)**:
       ZERO-CONTRACT DISCHARGED (`whnf_core_fast_complete_allKernelEnv`, `whnf_fast_complete_allKernelEnv`).
     - **Already-WHNF `FVar` (`tag = 1`, empty `lctx`) & non-unfoldable `Const` (`tag = 3`)**: DISCHARGED.
     - **Beta-reduction, `MData` stripping, and `LetE` Zeta-reduction**: ZERO-CONTRACT DISCHARGED
       (`whnf_core_beta_complete_allKernelEnv`, `whnf_core_mdata_complete_allKernelEnv`, `whnf_core_zeta_complete_allKernelEnv`).
     - **WHNF L1/L2 cache-frame preservation & 429-byte `$r2_whnf_cache_store`**: DISCHARGED
       (`arenaValid_of_whnf_all_cache_write`, `completeState_of_whnf_cache_write` in `WhnfCacheFrame.lean`;
       `r2_whnf_cache_store_complete_allKernelEnv` in `WhnfDeltaComplete.lean`).
     - **General `$whnf` (`allowDelta = 1`) 2-way cache hit & transparent `Def` delta-unfolding**: DISCHARGED
       (`whnf_cache_hit_complete_allKernelEnv` in `WhnfDeltaComplete.lean`;
       `whnf_delta_const_complete_allKernelEnv` in `WhnfDeltaConstComplete.lean`, covering cache-miss +
       transparent `Def` constant delta-unfolding + `$r2_rebuild_app` + `$r2_whnf_cache_store`).
     - **Non-empty `App`-spine delta-unfolding & allocating `$expr_instantiate1` (`Inst1AllocComplete.lean`, `WhnfStepsComplete.lean`)**:
       DISCHARGED on `allKernelEnv`: arbitrary `n ≥ 0` `$r2_rebuild_app` (`spec_152`, via `$expr_mk_app` `spec_70`),
       allocating `$expr_instantiate1` (`spec_86`, 245B: `BVar (k+1)` via `$expr_mk_bvar`, `App f (BVar 0)` via `$expr_mk_app`,
       and general `$expr_traverse` fallback), and `whnf_delta_app_spine_complete_allKernelEnv` (cache-miss `App f arg`
       with `$r2_spa_push` + transparent `Def` delta-unfolding + `$r2_rebuild_app` + `$r2_whnf_cache_store`).
  8. **Unified Core DTT Assembly & Closed Structural Induction**:
     - `CoreDttAssembly.lean` bundles all discharged Core DTT theorems (`core_dtt_completeness_allKernelEnv`,
       `typingCompletenessContractsMono_allKernelEnv_of_core`).
     - `CoreDttClosedComplete.lean` closes Core DTT structural induction (`infer_type_core_dtt_ind_allKernelEnv`,
       `ensure_sort_core_dtt_allKernelEnv`, `core_dtt_typing_contracts_mono_allKernelEnv`,
       `kernel_init_core_dtt_completeness_allKernelEnv`), constructing `TypingCompletenessContractsMono allKernelEnv`
       from minimal explicit `CoreDttResidualContracts`.
  9. **`C2` Migration onto Size-Indexed `TypingCompletenessContractsMono`**:
     - `QuotProjInduct.lean` (all 6 `Quot`/`Proj`/Inductive theorems) and `NdjsonComplete.lean`
       (`ndjson_decl_line_complete`, `ndjson_stream_completeness`, `kernel_init_ndjson_completeness`) are
       upgraded from `ExtendsVerticalEnv` + constant-budget `TypingCompletenessContracts` to
       `SubVerticalNonTyping` + size-indexed `TypingCompletenessContractsMono` + `ArenaBudget` + `ArenaMono`.

  **Exact Remaining `C1`/`C2` Gaps**:
  - DefEq core sub-helpers: delta-height unfolding (`$r2_def_eq_delta_step`), proof-irrelevance, and
    multi-arg (`n > 1`) recursive `$r2_is_def_eq_spine` loop.
  - General `$whnf` (`allowDelta = 1`): iota/recursor, quotient, and projection reduction completeness.
  - General non-`Sort` branches of `$expr_subst_levels` (`Const`/`App`/`Lam`/`ForallE`/`LetE`), `$level_subst`,
    `$r2_inst_rev_closed`/`$r2_abstract_range`/`$expr_mk_*`, and `LitNat`/`LitStr`/`Proj` branches of `$infer_type`.
  - Discharging the remaining explicit fields of `CoreDttResidualContracts` (cache-miss non-`MData` `$infer_type`
    branches, non-syntactic-`Sort` `$ensure_sort`, fused `(Lam, ForallE)` `$chk_verify_decl_pair`, and full
    mutual induction over `Spec.IsDefEq` derivations) to obtain a zero-hypothesis
    `TypingCompletenessContractsMono allKernelEnv lStep eStep`.
-/

namespace Proofs.Completeness

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated.Vertical Generated.All
open Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf Proofs.VerticalMid
open VerticalSoundness Proofs.VerticalF2 VerticalSoundnessF2
open Proofs.VerticalF3 VerticalSoundnessF3 Proofs.DeclAlloc Proofs.ArenaAlloc
open Proofs.InitValid Proofs.KernelWitness

-- 1. Field 1 (`declAllocSpec`) & Field 2 (`ensureSortComplete`)

set_option maxRecDepth 8192 in
theorem declAllocSpec_allKernelEnv : allKernelEnv FuncId.chk_decl_alloc = some { numParams := 0, numResults := 1, rawBytes := rawBody_chk_decl_alloc } := rfl
theorem declAllocSpec_verticalEnv : verticalEnv FuncId.chk_decl_alloc = some { numParams := 0, numResults := 1, rawBytes := rawBody_chk_decl_alloc } := rfl

theorem ensureSortComplete_sort_fast
    {envM : ModuleEnv}
    (h123 : envM 123 = some { numParams := 1, numResults := 1, rawBytes := rawBody_r2_expr_tag })
    (h183 : envM FuncId.whnf_eval = some { numParams := 2, numResults := 1, rawBytes := rawBody_whnf_eval })
    (h185 : envM FuncId.whnf = some { numParams := 1, numResults := 1, rawBytes := rawBody_whnf })
    (h206 : envM FuncId.chk_expr_tag = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_tag })
    (h207 : envM FuncId.chk_expr_a = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_a })
    {m g env} (S : CompleteState m g env) {ty : UInt32} {u : VLevel}
    (htyV : S.f3.arena.exprValid ty) (htySort : S.f3.arena.denoteExpr ty = .sort u)
    (hlvlSigned : (m.read32 (exprAddr ty + 4)).toNat < 2 ^ 31) :
    WasmTriple envM (fun st => st = ⟨initLocals [ty], g, m, []⟩) ensureSortInstrs
      (FuncPost (fun st' => ∃ lvl : UInt32, st'.stack = [lvl] ∧ ¬(toInt32 lvl < 0) ∧
        st'.globals = g ∧ memAgreeOn m st'.mem 0x2C 0x35000000 ∧ st'.mem.sizeBytes = m.sizeBytes ∧
        ∃ S1 : CompleteState st'.mem g env,
          S1.f3.arena.exprValid = S.f3.arena.exprValid ∧ S1.f3.arena.denoteExpr = S.f3.arena.denoteExpr ∧
          S1.f3.arena.lvlValid = S.f3.arena.lvlValid ∧ S1.f3.arena.denoteLevel = S.f3.arena.denoteLevel)) := by
  rintro _ rfl
  have htyBeqF : (ty == 0) = false := beq_false_of_ne (S.f3.arena.expr_valid_ne0 ty htyV)
  have hspec := S.f3.arena.expr_node_spec ty htyV; rw [htySort] at hspec
  have htag : m.read32 (exprAddr ty + 0) = 2 := by simpa using hspec.1
  have hfast : WhnfFastPath (S.f3.arena.denoteExpr ty) := Or.inr (Or.inl (by rw [htySort]; rfl))
  have hwhnfTr : WasmTriple envM (fun st => st = ⟨initLocals [ty], g, m, []⟩) whnfInstrs
      (FuncPost (fun st' => st'.stack = [ty] ∧ st'.globals = g ∧ st'.mem = m)) := by
    rintro _ rfl; unfold whnfInstrs; apply wp_localGet; wasm_norm; apply wp_i32Const
    wasm_call h183 Proofs.KernelWitness.dec_183 (whnf_eval_fast_triple (allowDelta := 1) h123 S.f3.arena htyV hfast Proofs.KernelWitness.dec_183)
    · rfl
    · rintro st1 ⟨hstk1, hg1, hm1⟩; rw [hstk1, hg1, hm1]; exact ⟨[ty], rfl, wp_nil ⟨Or.inl rfl, rfl, rfl, rfl⟩⟩
  unfold ensureSortInstrs; apply wp_localGet; wasm_norm; apply wp_i32Eqz; wasm_norm
  refine wp_ifElse (fun h => by simp [boolToU32, htyBeqF] at h) (fun _ => ?_)
  apply wp_nil; dsimp only; apply wp_localGet; wasm_norm
  wasm_call h185 decode_whnf hwhnfTr
  · rfl
  · rintro st1 ⟨hstk1, hg1, hm1⟩; rw [hstk1, hg1, hm1]; refine ⟨[ty], rfl, ?_⟩
    apply wp_localSet; apply wp_localGet; wasm_norm; apply wp_i32Eqz; wasm_norm
    refine wp_ifElse (fun h => by simp [boolToU32, htyBeqF] at h) (fun _ => ?_)
    apply wp_nil; dsimp only; apply wp_localGet; wasm_norm
    wasm_call h206 decode_chk_expr_tag (chk_expr_field_triple' S.f3.arena htyV 0 ⟨rfl, by decide⟩)
    · rfl
    · rintro st2 ⟨hstk2, hg2, hm2⟩; rw [hstk2, hg2, hm2, htag]; refine ⟨[2], rfl, ?_⟩
      apply wp_i32Const; apply wp_i32Eq; wasm_norm
      refine wp_ifElse (fun _ => ?_) (fun h => by cases h)
      apply wp_localGet; wasm_norm
      wasm_call h207 decode_chk_expr_a (chk_expr_field_triple' S.f3.arena htyV 4 ⟨rfl, by decide⟩)
      · rfl
      · rintro st3 ⟨hstk3, hg3, hm3⟩; rw [hstk3, hg3, hm3]
        refine ⟨[m.read32 (exprAddr ty + 4)], rfl, ?_⟩; apply wp_ret
        have hnonneg : ¬(toInt32 (m.read32 (exprAddr ty + 4)) < 0) := by unfold toInt32; split <;> omega
        exact ⟨Or.inr rfl, m.read32 (exprAddr ty + 4), rfl, hnonneg, rfl, fun _ _ _ => rfl, rfl, S, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 8192 in
theorem ensureSortComplete_sort_fast_allKernelEnv
    {m g env} (S : CompleteState m g env) {ty : UInt32} {u : VLevel}
    (htyV : S.f3.arena.exprValid ty) (htySort : S.f3.arena.denoteExpr ty = .sort u)
    (hlvlSigned : (m.read32 (exprAddr ty + 4)).toNat < 2 ^ 31) :
    WasmTriple allKernelEnv (fun st => st = ⟨initLocals [ty], g, m, []⟩) ensureSortInstrs
      (FuncPost (fun st' => ∃ lvl : UInt32, st'.stack = [lvl] ∧ ¬(toInt32 lvl < 0) ∧
        st'.globals = g ∧ memAgreeOn m st'.mem 0x2C 0x35000000 ∧ st'.mem.sizeBytes = m.sizeBytes ∧
        ∃ S1 : CompleteState st'.mem g env,
          S1.f3.arena.exprValid = S.f3.arena.exprValid ∧ S1.f3.arena.denoteExpr = S.f3.arena.denoteExpr ∧
          S1.f3.arena.lvlValid = S.f3.arena.lvlValid ∧ S1.f3.arena.denoteLevel = S.f3.arena.denoteLevel)) :=
  ensureSortComplete_sort_fast rfl rfl rfl rfl rfl S htyV htySort hlvlSigned

set_option maxRecDepth 8192 in
theorem ensureSortComplete_sort_mono_allKernelEnv
    {m g env lRem eRem dRem} (S : CompleteState m g env) (B : ArenaBudget m g lRem eRem dRem)
    {ty : UInt32} {u : VLevel} (htyV : S.f3.arena.exprValid ty) (htySort : S.f3.arena.denoteExpr ty = .sort u) :
    WasmTriple allKernelEnv (fun st => st = ⟨initLocals [ty], g, m, []⟩) ensureSortInstrs
      (FuncPost (fun st' => ∃ lvl : UInt32, st'.stack = [lvl] ∧ ¬(toInt32 lvl < 0) ∧
        ArenaBudget st'.mem st'.globals lRem eRem dRem ∧
        ∃ S1 : CompleteState st'.mem st'.globals env, ArenaMono S.f3.arena S1.f3.arena ∧
          S1.f3.arena.lvlValid lvl ∧ S1.f3.arena.denoteLevel lvl = u)) := by
  have h123 : allKernelEnv 123 = some { numParams := 1, numResults := 1, rawBytes := rawBody_r2_expr_tag } := rfl
  have h183 : allKernelEnv FuncId.whnf_eval = some { numParams := 2, numResults := 1, rawBytes := rawBody_whnf_eval } := rfl
  have hfast : WhnfFastPath (S.f3.arena.denoteExpr ty) := Or.inr (Or.inl (by rw [htySort]; rfl))
  refine ensureSortComplete_of_whnf_sort subVertical_allKernelEnv S htyV ?_
  rintro _ rfl; unfold whnfInstrs; apply wp_localGet; wasm_norm; apply wp_i32Const
  wasm_call h183 Proofs.KernelWitness.dec_183 (whnf_eval_fast_triple (allowDelta := 1) h123 S.f3.arena htyV hfast Proofs.KernelWitness.dec_183)
  · rfl
  · rintro st1 ⟨hstk1, hg1, hm1⟩; rw [hstk1, hg1, hm1]
    exact ⟨[ty], rfl, wp_nil ⟨Or.inl rfl, ty, rfl, B, S, ArenaMono.refl S.f3.arena, htyV, htySort⟩⟩

-- 2. Unified Non-Arena State Preservation (`stat_inc` & `chk_infer_cache_put`)

theorem completeState_of_non_arena_write {m m' : ByteMem} {g : Nat → UInt32} {env : VEnv}
    {l e d : Nat} (S : CompleteState m g env) (B : ArenaBudget m g l e d)
    (hsz : m'.sizeBytes = m.sizeBytes)
    (hagLo : memAgreeOn m m' 0x2C 0x36000000) (hagHi : memAgreeOn m m' 0x36040000 0x62800000)
    (hInfSound : ∀ s : UInt32, s.toNat < 16384 →
      let caddr := (0x36000000 : UInt32) + (s <<< 4); let ce := m'.read32 caddr
      let clk := m'.read32 (caddr + 4); let cval := m'.read32 (caddr + 8); let cep := m'.read32 (caddr + 12)
      S.f3.arena.exprValid ce → cacheEpochValid g cep = true → clk = r2CtxForKey m' g ce →
      (toInt32 cval ≥ 0 ∨ g 41 ≠ 0) → let ty := cval &&& 0x7FFFFFFF
      ty ≠ 0 → S.f3.arena.exprValid ty ∧ Spec.HasType env [] (S.f3.arena.denoteExpr ce) (S.f3.arena.denoteExpr ty))
    (hInfFresh : ∀ id : UInt32, (g 3).toNat ≤ id.toNat → ∀ s : UInt32, s.toNat < 16384 →
      let caddr := (0x36000000 : UInt32) + (s <<< 4)
      cacheEpochValid g (m'.read32 (caddr + 12)) = true → m'.read32 caddr ≠ id) :
    ArenaBudget m' g l e d ∧ ∃ S' : CompleteState m' g env, ArenaMono S.f3.arena S'.f3.arena := by
  have h60 : m'.read32 60 = m.read32 60 := (read32_eq_of_memAgreeOn hagLo (c := 60) (by decide) (by decide) (by decide)).symm
  have hB' : ArenaBudget m' g l e d :=
    { memSize := by rw [hsz]; exact B.memSize, lvlCap := B.lvlCap, lvlNoRehash := B.lvlNoRehash, lvlMaskLe := B.lvlMaskLe,
      exprCap := B.exprCap, exprNoRehash := B.exprNoRehash, exprMaskLe := B.exprMaskLe, declCap := B.declCap,
      declNoGrow := B.declNoGrow, envMaskLe := B.envMaskLe, persistent := B.persistent, lctxEmpty := B.lctxEmpty,
      clean60 := by rw [h60]; exact B.clean60, g5Pos := B.g5Pos, gInit := B.gInit }
  let hA' : ArenaValid m' g env [] := S.f3.arena.preserveDisjoint hsz
    (fun x h1 h2 => hagLo x h1 (by omega)) (fun x h1 h2 => hagHi x (by omega) (by omega)) (fun x h1 h2 => hagHi x (by omega) h2) hInfSound
  have hrExpr : ∀ e off : UInt32, S.f3.arena.exprValid e → off.toNat ≤ 28 → m'.read32 (exprAddr e + off) = m.read32 (exprAddr e + off) := by
    intro e off he hoff; have hlt := S.f3.arena.expr_valid_lt e he; have hea := exprAddr_toNat e hlt; have hmax : exprMaxEntries = 20971519 := rfl
    exact (read32_eq_of_memAgreeOn hagLo (c := exprAddr e + off) (by rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega)
      (by rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega) (by rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega)).symm
  have hrEnv : ∀ sl : UInt32, sl.toNat ≤ (g 40).toNat → m'.read32 (envHtAddr sl) = m.read32 (envHtAddr sl) := by
    intro sl hsl; have hml := B.envMaskLe; have ha := envHtAddr_toNat sl (by omega)
    exact (read32_eq_of_memAgreeOn hagLo (c := envHtAddr sl) (by omega) (by omega) (by omega)).symm
  have hrDecl : ∀ did off : UInt32, did.toNat < declMaxEntries → off.toNat ≤ 16 → m'.read32 (declAddr did + off) = m.read32 (declAddr did + off) := by
    intro did off hd hoff; have hda := declAddr_toNat did hd; have hdm : declMaxEntries = 524287 := rfl
    exact (read32_eq_of_memAgreeOn hagLo (c := declAddr did + off) (by rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega)
      (by rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega) (by rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega)).symm
  let hF3' : F3KernelState m' g env :=
    { arena := hA', validEnv := S.f3.validEnv, hgInit := S.f3.hgInit, hclean60 := by rw [h60]; exact S.f3.hclean60,
      hdidLtCnt := fun sl hsl => by rw [hrEnv sl hsl]; exact S.f3.hdidLtCnt sl hsl,
      hAuxDisjExpr := fun e he n ls hde => by rw [hrExpr e 8 he (by decide), hrExpr e 12 he (by decide)]; exact S.f3.hAuxDisjExpr e he n ls hde,
      hAuxDisjDecl := fun sl hsl => by
        dsimp only; rw [hrEnv sl hsl]; intro hne; have hlt := (S.f3.arena.env_ht_sound sl hsl hne).1
        rw [hrDecl _ 8 hlt (by decide), hrDecl _ 12 hlt (by decide)]; exact S.f3.hAuxDisjDecl sl hsl hne }
  let hS' : CompleteState m' g env :=
    { f3 := hF3', hidNe0 := S.hidNe0, hidLt := S.hidLt, hfresh := S.hfresh, hg18Pow2 := S.hg18Pow2, hg40Pow2 := S.hg40Pow2,
      hfmaxAll := fun e he => by unfold FmaxBitInv; rw [hrExpr e 28 he (by decide)]; exact S.hfmaxAll e he,
      hlvlOcc := by
        have heq : lvlHtOccupied m' (g 18) = lvlHtOccupied m (g 18) := by
          unfold lvlHtOccupied; apply List.countP_congr; intro i hi; rw [List.mem_range] at hi
          have hml := B.lvlMaskLe; have hiu : (UInt32.ofNat i).toNat = i := by change i % 2 ^ 32 = i; exact Nat.mod_eq_of_lt (by omega)
          have ha := lvlHtAddr_toNat (UInt32.ofNat i) (by omega)
          rw [(read32_eq_of_memAgreeOn hagLo (c := lvlHtAddr (UInt32.ofNat i)) (by omega) (by omega) (by omega)).symm]
        rw [heq]; exact S.hlvlOcc,
      henvOcc := by
        have heq : envHtOccupied m' (g 40) = envHtOccupied m (g 40) := by
          unfold envHtOccupied; apply List.countP_congr; intro i hi; rw [List.mem_range] at hi
          have hml := B.envMaskLe; have hiu : (UInt32.ofNat i).toNat = i := by change i % 2 ^ 32 = i; exact Nat.mod_eq_of_lt (by omega)
          rw [hrEnv (UInt32.ofNat i) (by omega)]
        rw [heq]; exact S.henvOcc,
      hSortL1Fresh := fun id hid1 hid2 => by
        have ha := sortL1Addr_toNat id hid2
        rw [(read32_eq_of_memAgreeOn hagLo (c := sortL1Addr id) (by omega) (by omega) (by omega)).symm]; exact S.hSortL1Fresh id hid1 hid2,
      hInferFresh := hInfFresh,
      hConstLo := fun e he n ls hde => by
        dsimp only; rw [hrExpr e 8 he (by decide), hrExpr e 12 he (by decide)]
        rcases S.hConstLo e he n ls hde with h0 | ⟨hlo, hhi, hltL⟩
        · exact Or.inl h0
        · refine Or.inr ⟨hlo, hhi, fun l hl => ?_⟩
          have he3 := exprAddr_toNat (g 3) S.hidLt; have hidLtN : (g 3).toNat < 20971519 := S.hidLt
          rw [← readU32ListFrom_eq_of_memAgreeOn hagLo 0 _ (by omega) (by omega) (by omega)] at hl; exact hltL l hl,
      hDeclLo := fun sl hsl => by
        dsimp only; rw [hrEnv sl hsl]; intro hne; have hlt := (S.f3.arena.env_ht_sound sl hsl hne).1
        rw [hrDecl _ 8 hlt (by decide), hrDecl _ 12 hlt (by decide)]; exact S.hDeclLo sl hsl hne }
  exact ⟨hB', hS', ⟨fun _ h => ⟨h, rfl⟩, fun _ h => ⟨h, rfl⟩⟩⟩

theorem completeState_of_stat_write {m m' : ByteMem} {g : Nat → UInt32} {env : VEnv}
    {l e d : Nat} (S : CompleteState m g env) (B : ArenaBudget m g l e d)
    (hsz : m'.sizeBytes = m.sizeBytes) (hag : memAgreeOn m m' 0x2C 0x62800000) :
    ArenaBudget m' g l e d ∧ ∃ S' : CompleteState m' g env, ArenaMono S.f3.arena S'.f3.arena := by
  have hce : ∀ s off : UInt32, s.toNat < 16384 → off.toNat ≤ 12 →
      m'.read32 ((0x36000000 : UInt32) + (s <<< 4) + off) = m.read32 ((0x36000000 : UInt32) + (s <<< 4) + off) := by
    intro s off hs hoff
    have hca : ((0x36000000 : UInt32) + (s <<< 4)).toNat = 0x36000000 + s.toNat * 16 := by
      rw [UInt32.toNat_add, UInt32.toNat_shiftLeft]; have h4 : (4 : UInt32).toNat % 32 = 4 := (by decide)
      have h36 : (0x36000000 : UInt32).toNat = 0x36000000 := (by decide); rw [h4, h36, Nat.shiftLeft_eq]; simp only [Nat.pow_succ, Nat.pow_zero]; omega
    exact (read32_eq_of_memAgreeOn hag (c := (0x36000000 : UInt32) + (s <<< 4) + off)
      (by rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega) (by rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega)
      (by rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega)).symm
  refine completeState_of_non_arena_write S B hsz (fun x h1 h2 => hag x h1 (by omega)) (fun x h1 h2 => hag x (by omega) h2) ?_ ?_
  · intro s hs; dsimp only
    have h0 : m'.read32 ((0x36000000 : UInt32) + (s <<< 4)) = m.read32 ((0x36000000 : UInt32) + (s <<< 4)) := by simpa using hce s 0 hs (by decide)
    rw [h0, hce s 4 hs (by decide), hce s 8 hs (by decide), hce s 12 hs (by decide)]; intro heV hep hlk hfl hty0
    have hr2 := r2CtxForKey_eq_of_memAgreeOn (S.f3.arena.expr_valid_lt _ heV) S.f3.arena.lctx_sp_bound
      (fun x h1 h2 => hag x h1 (by omega)) (fun x h1 h2 => hag x (by omega) (by omega))
    rw [hr2] at hlk; exact S.f3.arena.infer_cache_sound s hs heV hep hlk hfl hty0
  · intro id hid s hs; dsimp only
    have h0 : m'.read32 ((0x36000000 : UInt32) + (s <<< 4)) = m.read32 ((0x36000000 : UInt32) + (s <<< 4)) := by simpa using hce s 0 hs (by decide)
    rw [h0, hce s 12 hs (by decide)]; exact S.hInferFresh id hid s hs

-- 3. Infer-Cache Helpers (Hit, Miss, Put) & Cache-Hit Discharge

theorem stat_inc_low_triple {envM : ModuleEnv} {m : ByteMem} {g : Nat → UInt32}
    (addr : UInt32) (hlo : addr.toNat + 4 ≤ 0x2C) (hsz : Kernel.memSizeBytes ≤ m.sizeBytes) :
    WasmTriple envM (fun st => st = ⟨initLocals [addr], g, m, []⟩)
      [.localGet 0, .localGet 0, .i32Load 2 0, .i32Const 1, .i32Add, .i32Store 2 0]
      (FuncPost (fun st' => st'.stack = [] ∧ st'.globals = g ∧ st'.mem.sizeBytes = m.sizeBytes ∧ memAgreeOn m st'.mem 0x2C 0x62800000)) := by
  rintro _ rfl; unfold FuncPost; have hms : Kernel.memSizeBytes = 2147483648 := rfl
  apply wp_localGet; apply wp_localGet; wasm_norm; apply wp_i32Load0 (by omega); apply wp_i32Const; apply wp_i32Add
  apply wp_i32Store0 (by omega); intro m1 hm1; apply wp_nil
  exact ⟨Or.inl rfl, rfl, rfl, ByteMem.store32_sizeBytes hm1, fun x hx1 _ => (ByteMem.read8_store32_disjoint hm1 (by omega) (Or.inr (by omega))).symm⟩

theorem r2_ctx_for_empty_triple {envM : ModuleEnv} {m : ByteMem} {g : Nat → UInt32} (e : UInt32) (hg6 : g 6 = 0) :
    WasmTriple envM (fun st => st = ⟨initLocals [e], g, m, []⟩) r2CtxForInstrs
      (FuncPost (fun st' => st'.stack = [0] ∧ st'.globals = g ∧ st'.mem = m)) := by
  rintro _ rfl; unfold r2CtxForInstrs FuncPost; apply wp_globalGet; rw [hg6]; apply wp_i32Eqz; apply wp_ifElse_true (by decide); apply wp_i32Const; apply wp_ret; exact ⟨Or.inr rfl, rfl, rfl, rfl⟩

theorem r2_ctx_get_empty_triple {envM : ModuleEnv} {m : ByteMem} {g : Nat → UInt32} (hg6 : g 6 = 0) :
    WasmTriple envM (fun st => st = ⟨initLocals [], g, m, []⟩) ctxGetInstrs
      (FuncPost (fun st' => st'.stack = [0] ∧ st'.globals = g ∧ st'.mem = m)) := by
  rintro _ rfl; unfold ctxGetInstrs FuncPost; apply wp_globalGet; rw [hg6]; apply wp_i32Eqz; apply wp_ifElse_true (by decide); apply wp_i32Const; apply wp_ret; exact ⟨Or.inr rfl, rfl, rfl, rfl⟩

theorem cache_epoch_valid_triple {envM : ModuleEnv} {m : ByteMem} {g : Nat → UInt32} (ep : UInt32) :
    WasmTriple envM (fun st => st = ⟨initLocals [ep], g, m, []⟩)
      [.localGet 0, .globalGet 11, .i32Const 1, .i32Shl, .i32Eq, .localGet 0, .globalGet 12, .i32Const 1, .i32Shl, .i32Const 1, .i32Or, .i32Eq, .i32Or]
      (FuncPost (fun st' => st'.stack = [boolToU32 (cacheEpochValid g ep)] ∧ st'.globals = g ∧ st'.mem = m)) := by
  rintro _ rfl; unfold FuncPost; apply wp_localGet; apply wp_globalGet; apply wp_i32Const; apply wp_i32Shl; apply wp_i32Eq
  apply wp_localGet; apply wp_globalGet; apply wp_i32Const; apply wp_i32Shl; apply wp_i32Const; apply wp_i32Or; apply wp_i32Eq; apply wp_i32Or; apply wp_nil; wasm_norm
  have h1 : (1 : UInt32) &&& 31 = 1 := by decide
  refine ⟨Or.inl trivial, ?_, trivial, trivial⟩; unfold cacheEpochValid; rw [h1]

theorem cache_epoch_for_triple {envM : ModuleEnv} {m : ByteMem} {g : Nat → UInt32} (a b : UInt32) :
    WasmTriple envM (fun st => st = ⟨initLocals [a, b], g, m, []⟩)
      [.globalGet 13, .localSet 2, .localGet 0, .localGet 2, .i32LtU, .localGet 1, .localGet 2, .i32LtU, .i32And,
       .ifElse .empty [.globalGet 11, .i32Const 1, .i32Shl, .ret] [], .globalGet 12, .i32Const 1, .i32Shl, .i32Const 1, .i32Or]
      (FuncPost (fun st' => ∃ ep : UInt32, st'.stack = [ep] ∧ cacheEpochValid g ep = true ∧ st'.globals = g ∧ st'.mem = m)) := by
  rintro _ rfl; unfold FuncPost; have h1 : (1 : UInt32) &&& 31 = 1 := by decide
  apply wp_globalGet; apply wp_localSet; apply wp_localGet; apply wp_localGet; apply wp_i32LtU
  apply wp_localGet; apply wp_localGet; apply wp_i32LtU; apply wp_i32And; wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  by_cases hc : (boolToU32 (decide (a < g 13) && decide (b < g 13)) != 0) = true
  · apply wp_ifElse_true hc; apply wp_globalGet; apply wp_i32Const; apply wp_i32Shl; apply wp_ret
    exact ⟨Or.inr rfl, g 11 <<< 1, by rw [h1], by simp [cacheEpochValid], rfl, rfl⟩
  · apply wp_ifElse_false (by simpa using hc); apply wp_nil; apply wp_globalGet; apply wp_i32Const; apply wp_i32Shl; apply wp_i32Const; apply wp_i32Or; apply wp_nil
    exact ⟨Or.inl rfl, (g 12 <<< 1) ||| 1, by rw [h1], by simp [cacheEpochValid], rfl, rfl⟩

def inferCacheSlotAddr (e : UInt32) : UInt32 :=
  let h := (e * 0x9E3779B1) ^^^ ((0 : UInt32) * 0x85EBCA6B)
  (0x36000000 : UInt32) + ((((h ^^^ (h >>> 16)) &&& 0x3FFF) <<< 4))

theorem inferCacheSlotAddr_bounds (e : UInt32) :
    0x36000000 ≤ (inferCacheSlotAddr e).toNat ∧ (inferCacheSlotAddr e).toNat + 16 ≤ 0x36040000 := by
  have hslotLt : (((((e * (0x9E3779B1 : UInt32)) ^^^ ((0 : UInt32) * (0x85EBCA6B : UInt32))) ^^^
      (((e * (0x9E3779B1 : UInt32)) ^^^ ((0 : UInt32) * (0x85EBCA6B : UInt32))) >>> 16)) &&& (0x3FFF : UInt32))).toNat < 16384 := by
    rw [UInt32.toNat_and]; have h3f : (0x3FFF : UInt32).toNat = 16383 := rfl; rw [h3f]
    have := Nat.and_le_right (n := (((e * (0x9E3779B1 : UInt32)) ^^^ ((0 : UInt32) * (0x85EBCA6B : UInt32))) ^^^
      (((e * (0x9E3779B1 : UInt32)) ^^^ ((0 : UInt32) * (0x85EBCA6B : UInt32))) >>> 16)).toNat) (m := 16383); omega
  have hca : (inferCacheSlotAddr e).toNat = 0x36000000 +
      (((((e * (0x9E3779B1 : UInt32)) ^^^ ((0 : UInt32) * (0x85EBCA6B : UInt32))) ^^^
        (((e * (0x9E3779B1 : UInt32)) ^^^ ((0 : UInt32) * (0x85EBCA6B : UInt32))) >>> 16)) &&& (0x3FFF : UInt32))).toNat * 16 := by
    unfold inferCacheSlotAddr; rw [UInt32.toNat_add, UInt32.toNat_shiftLeft]
    have h4 : (4 : UInt32).toNat % 32 = 4 := (by decide); have h36 : (0x36000000 : UInt32).toNat = 0x36000000 := (by decide)
    rw [h4, h36, Nat.shiftLeft_eq]; simp only [Nat.pow_succ, Nat.pow_zero]; omega
  omega

theorem chk_infer_cache_get_hit_triple
    {envM : ModuleEnv} (hsub : SubVerticalNonTyping envM) {m : ByteMem} {g : Nat → UInt32} {e : UInt32}
    (hsz : Kernel.memSizeBytes ≤ m.sizeBytes) (hKey0 : m.read32 (inferCacheSlotAddr e) = e)
    (hKey1 : m.read32 (inferCacheSlotAddr e + 4) = 0) (hEp : cacheEpochValid g (m.read32 (inferCacheSlotAddr e + 12)) = true)
    (hFlag : ¬(toInt32 (m.read32 (inferCacheSlotAddr e + 8)) < 0) ∨ g 41 ≠ 0) :
    WasmTriple envM (fun st => st = ⟨initLocals [e, 0], g, m, []⟩) chkInferCacheGetInstrs
      (FuncPost (fun st' => st'.stack = [m.read32 (inferCacheSlotAddr e + 8) &&& 0x7FFFFFFF] ∧ st'.globals = g ∧ st'.mem = m)) := by
  have hCEV : envM FuncId.cache_epoch_valid = some { numParams := 1, numResults := 1, rawBytes := rawBody_cache_epoch_valid } := hsub.get (by decide) rfl
  rintro _ rfl; unfold chkInferCacheGetInstrs FuncPost; have hms : Kernel.memSizeBytes = 2147483648 := rfl
  obtain ⟨hcaLo, hcaHi⟩ := inferCacheSlotAddr_bounds e
  apply wp_localGet; apply wp_i32Const; apply wp_i32Mul; apply wp_localGet; apply wp_i32Const; apply wp_i32Mul; apply wp_i32Xor; apply wp_localSet
  apply wp_i32Const; apply wp_localGet; apply wp_localGet; apply wp_i32Const; apply wp_i32ShrU; apply wp_i32Xor
  apply wp_i32Const; apply wp_i32And; apply wp_i32Const; apply wp_i32Shl; apply wp_i32Add; apply wp_localSet; wasm_norm
  have h16 : (16 : UInt32) &&& 31 = 16 := (by decide); have h4s : (4 : UInt32) &&& 31 = 4 := (by decide)
  have h4n : (4 : UInt32).toNat = 4 := rfl; have h8n : (8 : UInt32).toNat = 8 := rfl; have h12n : (12 : UInt32).toNat = 12 := rfl
  have hcaEq : (905969664 : UInt32) + ((e * (2654435761 : UInt32) ^^^ (0 : UInt32) * (2246822507 : UInt32) ^^^
      (e * (2654435761 : UInt32) ^^^ (0 : UInt32) * (2246822507 : UInt32)) >>> (16 : UInt32)) &&& (16383 : UInt32)) <<< (4 : UInt32) = inferCacheSlotAddr e := rfl
  apply wp_localGet; wasm_norm; rw [h16, h4s, hcaEq]; apply wp_i32Load0 (by omega); rw [hKey0]
  apply wp_localGet; wasm_norm; apply wp_i32Eq; apply wp_ifElse_true (by simp [boolToU32])
  apply wp_localGet; wasm_norm; apply wp_i32Load_add (by omega) (by omega); rw [hKey1]
  apply wp_localGet; wasm_norm; apply wp_i32Eq; apply wp_localGet; wasm_norm; apply wp_i32Load_add (by omega) (by omega)
  refine wp_call hCEV decode_cache_epoch_valid (by rfl) (cache_epoch_valid_triple _ _ rfl) ?_
  rintro stC ⟨hstkC, hgC, hmC⟩; rw [hEp] at hstkC; refine ⟨[1], by simp [hstkC, boolToU32, takeResults], ?_⟩; rw [hgC, hmC]
  apply wp_i32And; apply wp_ifElse_true (by simp [boolToU32])
  apply wp_localGet; wasm_norm; apply wp_i32Load_add (by omega) (by omega); apply wp_localSet
  apply wp_localGet; wasm_norm; apply wp_i32Const; apply wp_i32GeS; apply wp_globalGet; apply wp_i32Or
  have hFlagT : ((boolToU32 (decide (toInt32 (m.read32 (inferCacheSlotAddr e + 8)) ≥ toInt32 0)) ||| g 41) != 0) = true := by
    have h0 : toInt32 0 = 0 := rfl; rw [h0]
    have hne1 : ∀ x : UInt32, (1 : UInt32) ||| x ≠ 0 := fun x h => by
      have htb := congrArg (fun n => Nat.testBit n 0) (congrArg UInt32.toNat h); simp [UInt32.toNat_or] at htb
    rcases hFlag with hge | h41
    · have hge' : toInt32 (m.read32 (inferCacheSlotAddr e + 8)) ≥ 0 := by omega
      simp [hge', boolToU32, bne_iff_ne, hne1]
    · simp only [bne_iff_ne]; intro h0'; by_cases hge : toInt32 (m.read32 (inferCacheSlotAddr e + 8)) ≥ 0
      · simp [hge, boolToU32, hne1] at h0'
      · simp [hge, boolToU32, h41] at h0'
  apply wp_ifElse_true hFlagT; apply wp_localGet; wasm_norm; apply wp_i32Const; apply wp_i32And; apply wp_ret
  exact ⟨Or.inr trivial, rfl, rfl, rfl⟩

theorem chk_infer_cache_get_miss_triple
    {envM : ModuleEnv} (hsub : SubVerticalNonTyping envM) {m : ByteMem} {g : Nat → UInt32} {e : UInt32}
    (hsz : Kernel.memSizeBytes ≤ m.sizeBytes)
    (hMiss : m.read32 (inferCacheSlotAddr e) ≠ e ∨ m.read32 (inferCacheSlotAddr e + 4) ≠ 0 ∨
      cacheEpochValid g (m.read32 (inferCacheSlotAddr e + 12)) = false) :
    WasmTriple envM (fun st => st = ⟨initLocals [e, 0], g, m, []⟩) chkInferCacheGetInstrs
      (FuncPost (fun st' => st'.stack = [0] ∧ st'.globals = g ∧ st'.mem = m)) := by
  have hCEV : envM FuncId.cache_epoch_valid = some { numParams := 1, numResults := 1, rawBytes := rawBody_cache_epoch_valid } := hsub.get (by decide) rfl
  rintro _ rfl; unfold chkInferCacheGetInstrs FuncPost; have hms : Kernel.memSizeBytes = 2147483648 := rfl
  obtain ⟨hcaLo, hcaHi⟩ := inferCacheSlotAddr_bounds e
  apply wp_localGet; apply wp_i32Const; apply wp_i32Mul; apply wp_localGet; apply wp_i32Const; apply wp_i32Mul; apply wp_i32Xor; apply wp_localSet
  apply wp_i32Const; apply wp_localGet; apply wp_localGet; apply wp_i32Const; apply wp_i32ShrU; apply wp_i32Xor
  apply wp_i32Const; apply wp_i32And; apply wp_i32Const; apply wp_i32Shl; apply wp_i32Add; apply wp_localSet; wasm_norm
  have h16 : (16 : UInt32) &&& 31 = 16 := (by decide); have h4s : (4 : UInt32) &&& 31 = 4 := (by decide)
  have h4n : (4 : UInt32).toNat = 4 := rfl; have h12n : (12 : UInt32).toNat = 12 := rfl
  have hcaEq : (905969664 : UInt32) + ((e * (2654435761 : UInt32) ^^^ (0 : UInt32) * (2246822507 : UInt32) ^^^
      (e * (2654435761 : UInt32) ^^^ (0 : UInt32) * (2246822507 : UInt32)) >>> (16 : UInt32)) &&& (16383 : UInt32)) <<< (4 : UInt32) = inferCacheSlotAddr e := rfl
  apply wp_localGet; wasm_norm; rw [h16, h4s, hcaEq]; apply wp_i32Load0 (by omega); apply wp_localGet; wasm_norm; apply wp_i32Eq
  by_cases hk0 : m.read32 (inferCacheSlotAddr e) = e
  · apply wp_ifElse_true (by simp [hk0, boolToU32])
    apply wp_localGet; wasm_norm; apply wp_i32Load_add (by omega) (by omega); apply wp_localGet; wasm_norm; apply wp_i32Eq
    apply wp_localGet; wasm_norm; apply wp_i32Load_add (by omega) (by omega)
    refine wp_call hCEV decode_cache_epoch_valid (by rfl) (cache_epoch_valid_triple _ _ rfl) ?_
    rintro stC ⟨hstkC, hgC, hmC⟩; refine ⟨[boolToU32 (cacheEpochValid g (m.read32 (inferCacheSlotAddr e + 12)))], by simp [hstkC, takeResults], ?_⟩; rw [hgC, hmC]
    apply wp_i32And
    have hf : ((boolToU32 (m.read32 (inferCacheSlotAddr e + 4) == 0) &&&
        boolToU32 (cacheEpochValid g (m.read32 (inferCacheSlotAddr e + 12)))) != 0) = false := by
      rcases hMiss with h | h | h
      · exact absurd hk0 h
      · rw [beq_false_of_ne h]; cases cacheEpochValid g _ <;> decide
      · rw [h]; cases (m.read32 (inferCacheSlotAddr e + 4) == 0) <;> decide
    apply wp_ifElse_false hf; apply wp_nil; apply wp_nil; apply wp_i32Const; apply wp_nil; exact ⟨Or.inl rfl, rfl, rfl, rfl⟩
  · apply wp_ifElse_false (by simp [beq_false_of_ne hk0, boolToU32]); apply wp_nil; apply wp_i32Const; apply wp_nil; exact ⟨Or.inl rfl, rfl, rfl, rfl⟩

/-- Real-bytecode triple for `$chk_infer_cache_put(e, 0, ty)` preserving `ArenaBudget`, `CompleteState`, `ArenaMono`. -/
theorem chk_infer_cache_put_triple
    {envM : ModuleEnv} (hsub : SubVerticalNonTyping envM)
    {m g env lRem eRem dRem} (S : CompleteState m g env) (B : ArenaBudget m g lRem eRem dRem)
    {e ty : UInt32} (heV : S.f3.arena.exprValid e) (htyV : S.f3.arena.exprValid ty)
    (hTyp : Spec.HasType env [] (S.f3.arena.denoteExpr e) (S.f3.arena.denoteExpr ty)) :
    WasmTriple envM (fun st => st = ⟨initLocals [e, 0, ty], g, m, []⟩) chkInferCachePutInstrs
      (FuncPost (fun st' => st'.stack = [] ∧ st'.globals = g ∧
        ArenaBudget st'.mem g lRem eRem dRem ∧ ∃ S1 : CompleteState st'.mem g env, ArenaMono S.f3.arena S1.f3.arena)) := by
  have hCEF : envM FuncId.cache_epoch_for = some { numParams := 2, numResults := 1, rawBytes := rawBody_cache_epoch_for } := hsub.get (by decide) rfl
  rintro _ rfl; unfold chkInferCachePutInstrs FuncPost; have hms : Kernel.memSizeBytes = 2147483648 := rfl
  have hsz := S.f3.arena.mem_size; obtain ⟨hcaLo, hcaHi⟩ := inferCacheSlotAddr_bounds e
  apply wp_localGet; apply wp_i32Const; apply wp_i32Mul; apply wp_localGet; apply wp_i32Const; apply wp_i32Mul; apply wp_i32Xor; apply wp_localSet
  apply wp_i32Const; apply wp_localGet; apply wp_localGet; apply wp_i32Const; apply wp_i32ShrU; apply wp_i32Xor
  apply wp_i32Const; apply wp_i32And; apply wp_i32Const; apply wp_i32Shl; apply wp_i32Add; apply wp_localSet; wasm_norm
  have h16 : (16 : UInt32) &&& 31 = 16 := (by decide); have h4s : (4 : UInt32) &&& 31 = 4 := (by decide); have h31s : (31 : UInt32) &&& 31 = 31 := (by decide)
  have h4n : (4 : UInt32).toNat = 4 := rfl; have h8n : (8 : UInt32).toNat = 8 := rfl; have h12n : (12 : UInt32).toNat = 12 := rfl
  have hcaEq : (905969664 : UInt32) + ((e * (2654435761 : UInt32) ^^^ (0 : UInt32) * (2246822507 : UInt32) ^^^
      (e * (2654435761 : UInt32) ^^^ (0 : UInt32) * (2246822507 : UInt32)) >>> (16 : UInt32)) &&& (16383 : UInt32)) <<< (4 : UInt32) = inferCacheSlotAddr e := rfl
  rw [h16, h4s, hcaEq]
  apply wp_localGet; apply wp_localGet; wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  apply wp_i32Store0 (by omega); intro m1 hm1; have hs1 := ByteMem.store32_sizeBytes hm1
  apply wp_localGet; apply wp_localGet; wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  apply wp_i32Store_add (by omega) (by rw [hs1]; omega); intro m2 hm2; have hs2 := ByteMem.store32_sizeBytes hm2
  apply wp_localGet; apply wp_localGet; apply wp_globalGet; apply wp_i32Const; apply wp_i32Shl; apply wp_i32Or; wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  apply wp_i32Store_add (by omega) (by rw [hs2, hs1]; omega); intro m3 hm3; have hs3 := ByteMem.store32_sizeBytes hm3
  apply wp_localGet; apply wp_localGet; apply wp_localGet; wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  refine wp_call hCEF decode_cache_epoch_for (by rfl) (cache_epoch_for_triple e ty _ rfl) ?_
  rintro stE ⟨ep, hstkE, hepV, hgE, hmE⟩; refine ⟨[ep], by simp [hstkE, takeResults], ?_⟩; rw [hgE, hmE]
  apply wp_i32Store_add (by omega) (by rw [hs3, hs2, hs1]; omega); intro m4 hm4; have hs4 := ByteMem.store32_sizeBytes hm4; apply wp_nil
  have hsz4 : m4.sizeBytes = m.sizeBytes := by rw [hs4, hs3, hs2, hs1]
  have h4a : (inferCacheSlotAddr e + 4).toNat = (inferCacheSlotAddr e).toNat + 4 := by rw [UInt32.toNat_add, h4n, Nat.mod_eq_of_lt (by omega)]
  have h8a : (inferCacheSlotAddr e + 8).toNat = (inferCacheSlotAddr e).toNat + 8 := by rw [UInt32.toNat_add, h8n, Nat.mod_eq_of_lt (by omega)]
  have h12a : (inferCacheSlotAddr e + 12).toNat = (inferCacheSlotAddr e).toNat + 12 := by rw [UInt32.toNat_add, h12n, Nat.mod_eq_of_lt (by omega)]
  have hagOut : ∀ x : UInt32, x.toNat < (inferCacheSlotAddr e).toNat ∨ (inferCacheSlotAddr e).toNat + 16 ≤ x.toNat → m4.read8 x = m.read8 x := fun x hx => by
    rw [ByteMem.read8_store32_disjoint hm4 (by omega) (by omega), ByteMem.read8_store32_disjoint hm3 (by omega) (by omega),
        ByteMem.read8_store32_disjoint hm2 (by omega) (by omega), ByteMem.read8_store32_disjoint hm1 (by omega) (by omega)]
  have hagLo : memAgreeOn m m4 0x2C 0x36000000 := fun x _ hx => (hagOut x (Or.inl (by omega))).symm
  have hagHi : memAgreeOn m m4 0x36040000 0x62800000 := fun x hx _ => (hagOut x (Or.inr (by omega))).symm
  have hdisjW : ∀ {ma mb : ByteMem} {a1 a2 v : UInt32}, ma.store32 a1 v = some mb →
      a1.toNat + 4 ≤ 2 ^ 32 → a2.toNat + 4 ≤ 2 ^ 32 → (a2.toNat + 4 ≤ a1.toNat ∨ a1.toNat + 4 ≤ a2.toNat) → mb.read32 a2 = ma.read32 a2 := by
    intro ma mb a1 a2 v hst h1 h2 hd
    have hr : ∀ k : UInt32, k.toNat < 4 → mb.read8 (a2 + k) = ma.read8 (a2 + k) := fun k hk =>
      ByteMem.read8_store32_disjoint hst h1 (by rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega)
    unfold ByteMem.read32; have h0 := hr 0 (by decide); simp only [UInt32.add_zero] at h0; rw [h0, hr 1 (by decide), hr 2 (by decide), hr 3 (by decide)]
  have hr0 : m4.read32 (inferCacheSlotAddr e) = e := by
    rw [hdisjW hm4 (by omega) (by omega) (by omega), hdisjW hm3 (by omega) (by omega) (by omega), hdisjW hm2 (by omega) (by omega) (by omega), read32_store32_self' hm1 (by omega)]
  have hr8 : m4.read32 (inferCacheSlotAddr e + 8) = ty ||| (g 41 <<< (31 &&& 31)) := by
    rw [hdisjW hm4 (by omega) (by omega) (by omega), read32_store32_self' hm3 (by omega)]
  have htyMask : (ty ||| (g 41 <<< (31 &&& 31))) &&& 0x7FFFFFFF = ty := by
    have hlt := S.f3.arena.expr_valid_lt ty htyV; unfold exprMaxEntries at hlt
    apply u32_eq_of_toNat; rw [UInt32.toNat_and, UInt32.toNat_or, UInt32.toNat_shiftLeft, h31s]
    have h7f : (0x7FFFFFFF : UInt32).toNat = 2 ^ 31 - 1 := rfl; have h31n : (31 : UInt32).toNat % 32 = 31 := (by decide)
    rw [h7f, h31n, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq]
    have h1 : (g 41).toNat * 2 ^ 31 % 2 ^ 32 = ((g 41).toNat % 2) * 2 ^ 31 := by omega
    rw [h1]; rcases Nat.mod_two_eq_zero_or_one (g 41).toNat with hm | hm <;> rw [hm]
    · simp; omega
    · have hor : (ty.toNat ||| 1 * 2 ^ 31) = 2 ^ 31 * 1 + ty.toNat := by
        rw [Nat.one_mul, Nat.or_comm]; exact (Nat.two_pow_add_eq_or_of_lt (by omega : ty.toNat < 2 ^ 31) 1).symm
      rw [hor]; omega
  have hdiffSlot : ∀ s : UInt32, s.toNat < 16384 → (0x36000000 : UInt32) + (s <<< 4) ≠ inferCacheSlotAddr e →
      ∀ off : UInt32, off.toNat ≤ 12 → m4.read32 ((0x36000000 : UInt32) + (s <<< 4) + off) = m.read32 ((0x36000000 : UInt32) + (s <<< 4) + off) := by
    intro s hs hne off hoff
    have hsn : ((0x36000000 : UInt32) + (s <<< 4)).toNat = 0x36000000 + s.toNat * 16 := by
      rw [UInt32.toNat_add, UInt32.toNat_shiftLeft]; have h4 : (4 : UInt32).toNat % 32 = 4 := (by decide)
      have h36 : (0x36000000 : UInt32).toNat = 0x36000000 := (by decide); rw [h4, h36, Nat.shiftLeft_eq]; simp only [Nat.pow_succ, Nat.pow_zero]; omega
    have hneN : ((0x36000000 : UInt32) + (s <<< 4)).toNat ≠ (inferCacheSlotAddr e).toNat := fun h => hne (u32_eq_of_toNat h)
    have hmul : (inferCacheSlotAddr e).toNat % 16 = 0 := by
      unfold inferCacheSlotAddr; rw [UInt32.toNat_add, UInt32.toNat_shiftLeft]; have h4 : (4 : UInt32).toNat % 32 = 4 := (by decide)
      have h36 : (0x36000000 : UInt32).toNat = 0x36000000 := (by decide); rw [h4, h36, Nat.shiftLeft_eq]; simp only [Nat.pow_succ, Nat.pow_zero]
      have : ((((e * (2654435761 : UInt32) ^^^ (0 : UInt32) * (2246822507 : UInt32)) ^^^ (e * (2654435761 : UInt32) ^^^ (0 : UInt32) * (2246822507 : UInt32)) >>> 16) &&& (16383 : UInt32))).toNat < 16384 := by
        rw [UInt32.toNat_and]; have : (16383 : UInt32).toNat = 16383 := rfl; rw [this]; exact Nat.lt_succ_of_le Nat.and_le_right
      omega
    have hr : ∀ k : UInt32, k.toNat < 4 → m4.read8 ((0x36000000 : UInt32) + (s <<< 4) + off + k) = m.read8 ((0x36000000 : UInt32) + (s <<< 4) + off + k) := fun k hk =>
      hagOut _ (by rw [UInt32.toNat_add, UInt32.toNat_add, hsn, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega)
    unfold ByteMem.read32; have h0 := hr 0 (by decide); simp only [UInt32.add_zero] at h0; rw [h0, hr 1 (by decide), hr 2 (by decide), hr 3 (by decide)]
  obtain ⟨B', S', hMono'⟩ := completeState_of_non_arena_write S B hsz4 hagLo hagHi
    (fun s hs => by
      dsimp only; by_cases hEq : (0x36000000 : UInt32) + (s <<< 4) = inferCacheSlotAddr e
      · rw [hEq, hr0, hr8, htyMask]; intro _ _ _ _ _; exact ⟨htyV, hTyp⟩
      · have h0 : m4.read32 ((0x36000000 : UInt32) + (s <<< 4)) = m.read32 ((0x36000000 : UInt32) + (s <<< 4)) := by simpa using hdiffSlot s hs hEq 0 (by decide)
        rw [h0, hdiffSlot s hs hEq 4 (by decide), hdiffSlot s hs hEq 8 (by decide), hdiffSlot s hs hEq 12 (by decide)]; intro heV' hep hlk hfl hty0
        have hr2 := r2CtxForKey_eq_of_memAgreeOn (S.f3.arena.expr_valid_lt _ heV') S.f3.arena.lctx_sp_bound
          (fun x h1 h2 => hagLo x h1 (by omega)) (fun x h1 h2 => hagHi x (by omega) (by omega))
        rw [hr2] at hlk; exact S.f3.arena.infer_cache_sound s hs heV' hep hlk hfl hty0)
    (fun id hid s hs => by
      dsimp only; by_cases hEq : (0x36000000 : UInt32) + (s <<< 4) = inferCacheSlotAddr e
      · rw [hEq, hr0]; intro _ hE; have := S.hfresh e heV; rw [hE] at this; omega
      · have h0 : m4.read32 ((0x36000000 : UInt32) + (s <<< 4)) = m.read32 ((0x36000000 : UInt32) + (s <<< 4)) := by simpa using hdiffSlot s hs hEq 0 (by decide)
        rw [h0, hdiffSlot s hs hEq 12 (by decide)]; exact S.hInferFresh id hid s hs)
  exact ⟨Or.inl rfl, rfl, rfl, B', S', hMono'⟩

theorem inferTypeComplete_cache_hit_mono
    {envM : ModuleEnv} (hsub : SubVerticalNonTyping envM)
    {m g env lRem eRem dRem} (S : CompleteState m g env) (B : ArenaBudget m g lRem eRem dRem)
    {e : UInt32} (heV : S.f3.arena.exprValid e) (htagGe2 : 2 ≤ (m.read32 (exprAddr e)).toNat)
    (hKey0 : m.read32 (inferCacheSlotAddr e) = e) (hKey1 : m.read32 (inferCacheSlotAddr e + 4) = 0)
    (hEp : cacheEpochValid g (m.read32 (inferCacheSlotAddr e + 12)) = true)
    (hFlag : ¬(toInt32 (m.read32 (inferCacheSlotAddr e + 8)) < 0) ∨ g 41 ≠ 0)
    (htyNe0 : m.read32 (inferCacheSlotAddr e + 8) &&& 0x7FFFFFFF ≠ 0)
    (htySound : let ty := m.read32 (inferCacheSlotAddr e + 8) &&& 0x7FFFFFFF
      S.f3.arena.exprValid ty ∧ Spec.HasType env [] (S.f3.arena.denoteExpr e) (S.f3.arena.denoteExpr ty)) :
    let ty := m.read32 (inferCacheSlotAddr e + 8) &&& 0x7FFFFFFF
    ∃ body : FuncBody, Decode.decodeBody rawBody_infer_type = some body ∧
      WasmTriple envM (fun st => st = ⟨initLocals [e], g, m, []⟩) body.instrs
        (FuncPost (fun st' => st'.stack = [ty] ∧ ArenaBudget st'.mem st'.globals lRem eRem dRem ∧
          ∃ S1 : CompleteState st'.mem st'.globals env, ArenaMono S.f3.arena S1.f3.arena ∧
            S1.f3.arena.exprValid ty ∧ Spec.HasType env [] (S.f3.arena.denoteExpr e) (S1.f3.arena.denoteExpr ty))) := by
  dsimp only
  have h7 : envM FuncId.stat_inc = some { numParams := 1, numResults := 0, rawBytes := rawBody_stat_inc } := hsub.get (by decide) rfl
  have h206 : envM FuncId.chk_expr_tag = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_tag } := hsub.get (by decide) rfl
  have h121 : envM FuncId.r2_ctx_for = some { numParams := 1, numResults := 1, rawBytes := rawBody_r2_ctx_for } := hsub.get (by decide) rfl
  have h230 : envM FuncId.chk_infer_cache_get = some { numParams := 2, numResults := 1, rawBytes := rawBody_chk_infer_cache_get } := hsub.get (by decide) rfl
  obtain ⟨litNatB, litStrB, projB, hdec⟩ := decode_infer_type_f3; refine ⟨_, hdec, ?_⟩
  rintro _ rfl; unfold inferTypePrefix FuncPost; simp only [List.cons_append, List.nil_append]
  have heNe0 : e ≠ 0 := S.f3.arena.expr_valid_ne0 e heV
  apply wp_localGet; wasm_norm; apply wp_i32Eqz; apply wp_ifElse_false (by rw [beq_false_of_ne heNe0]; rfl); apply wp_nil
  apply wp_i32Const; refine wp_call h7 decode_stat_inc (by rfl) (stat_inc_low_triple 36 (by decide) S.f3.arena.mem_size _ rfl) ?_
  rintro st1 ⟨_, hg1, hsz1, hag1⟩; refine ⟨[], by simp [takeResults], ?_⟩; rw [hg1]
  obtain ⟨B1, S1, hMono1⟩ := completeState_of_stat_write S B hsz1 hag1
  have heV1 : S1.f3.arena.exprValid e := (hMono1.1 e heV).1
  have htag1 : st1.mem.read32 (exprAddr e + 0) = m.read32 (exprAddr e) := by
    have hlt := S.f3.arena.expr_valid_lt e heV; have hea := exprAddr_toNat e hlt; have hmax : exprMaxEntries = 20971519 := rfl
    simpa only [UInt32.add_zero] using (read32_eq_of_memAgreeOn hag1 (c := exprAddr e) (by omega) (by omega) (by omega)).symm
  apply wp_localGet; wasm_norm; refine wp_call h206 decode_chk_expr_tag (by rfl) (chk_expr_field_triple' S1.f3.arena heV1 0 ⟨rfl, by decide⟩ _ rfl) ?_
  rintro st2 ⟨hstk2, hg2, hm2⟩; refine ⟨[st1.mem.read32 (exprAddr e + 0)], by simp [hstk2, takeResults], ?_⟩; rw [hg2, hm2, htag1]
  apply wp_localSet; apply wp_localGet; wasm_norm; apply wp_i32Const; apply wp_i32LeU
  have hleF : (boolToU32 (m.read32 (exprAddr e) ≤ 1) != 0) = false := by
    have hnot : ¬(m.read32 (exprAddr e) ≤ 1) := by rw [UInt32.le_iff_toNat_le]; have : (1 : UInt32).toNat = 1 := rfl; omega
    simp [hnot, boolToU32]
  apply wp_ifElse_false hleF; apply wp_nil; apply wp_localGet; wasm_norm
  refine wp_call h121 decode_r2_ctx_for (by rfl) (r2_ctx_for_empty_triple e B1.lctxEmpty _ rfl) ?_
  rintro st3 ⟨hstk3, hg3, hm3⟩; refine ⟨[0], by simp [hstk3, takeResults], ?_⟩; rw [hg3, hm3]
  apply wp_localSet; apply wp_localGet; apply wp_localGet; wasm_norm; obtain ⟨hcaLo, hcaHi⟩ := inferCacheSlotAddr_bounds e
  have hce : ∀ off : UInt32, off.toNat ≤ 12 → st1.mem.read32 (inferCacheSlotAddr e + off) = m.read32 (inferCacheSlotAddr e + off) := fun off hoff =>
    (read32_eq_of_memAgreeOn hag1 (c := inferCacheSlotAddr e + off) (by rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega)
      (by rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega) (by rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega)).symm
  have hce0 : st1.mem.read32 (inferCacheSlotAddr e) = e := by simpa using (hce 0 (by decide)).trans (by simpa using hKey0)
  have hce4 : st1.mem.read32 (inferCacheSlotAddr e + 4) = 0 := (hce 4 (by decide)).trans hKey1
  have hce8 := hce 8 (by decide); have hce12 := hce 12 (by decide)
  refine wp_call h230 decode_chk_infer_cache_get (by rfl)
    (chk_infer_cache_get_hit_triple hsub S1.f3.arena.mem_size hce0 hce4 (by rw [hce12]; exact hEp) (by rw [hce8]; exact hFlag) _ rfl) ?_
  rintro st4 ⟨hstk4, hg4, hm4⟩; rw [hce8] at hstk4; refine ⟨[m.read32 (inferCacheSlotAddr e + 8) &&& 0x7FFFFFFF], by simp [hstk4, takeResults], ?_⟩; rw [hg4, hm4]
  apply wp_localSet; apply wp_localGet; wasm_norm; apply wp_ifElse_true (by simp [bne_iff_ne, htyNe0])
  apply wp_i32Const; refine wp_call h7 decode_stat_inc (by rfl) (stat_inc_low_triple 40 (by decide) S1.f3.arena.mem_size _ rfl) ?_
  rintro st5 ⟨_, hg5, hsz5, hag5⟩; refine ⟨[], by simp [takeResults], ?_⟩; rw [hg5]
  obtain ⟨B2, S2, hMono2⟩ := completeState_of_stat_write S1 B1 hsz5 hag5
  apply wp_localGet; wasm_norm; apply wp_ret
  have hMono := hMono1.trans hMono2; obtain ⟨htyV2, htyD2⟩ := hMono.1 _ htySound.1
  exact ⟨Or.inr trivial, rfl, B2, S2, hMono, htyV2, by rw [htyD2]; exact htySound.2⟩

theorem inferTypeComplete_cache_hit_mono_allKernelEnv
    {m g env lRem eRem dRem} (S : CompleteState m g env) (B : ArenaBudget m g lRem eRem dRem)
    {e : UInt32} (heV : S.f3.arena.exprValid e) (htagGe2 : 2 ≤ (m.read32 (exprAddr e)).toNat)
    (hKey0 : m.read32 (inferCacheSlotAddr e) = e) (hKey1 : m.read32 (inferCacheSlotAddr e + 4) = 0)
    (hEp : cacheEpochValid g (m.read32 (inferCacheSlotAddr e + 12)) = true)
    (hFlag : ¬(toInt32 (m.read32 (inferCacheSlotAddr e + 8)) < 0) ∨ g 41 ≠ 0)
    (htyNe0 : m.read32 (inferCacheSlotAddr e + 8) &&& 0x7FFFFFFF ≠ 0)
    (htySound : let ty := m.read32 (inferCacheSlotAddr e + 8) &&& 0x7FFFFFFF
      S.f3.arena.exprValid ty ∧ Spec.HasType env [] (S.f3.arena.denoteExpr e) (S.f3.arena.denoteExpr ty)) :
    let ty := m.read32 (inferCacheSlotAddr e + 8) &&& 0x7FFFFFFF
    ∃ body : FuncBody, Decode.decodeBody rawBody_infer_type = some body ∧
      WasmTriple allKernelEnv (fun st => st = ⟨initLocals [e], g, m, []⟩) body.instrs
        (FuncPost (fun st' => st'.stack = [ty] ∧ ArenaBudget st'.mem st'.globals lRem eRem dRem ∧
          ∃ S1 : CompleteState st'.mem st'.globals env, ArenaMono S.f3.arena S1.f3.arena ∧
            S1.f3.arena.exprValid ty ∧ Spec.HasType env [] (S.f3.arena.denoteExpr e) (S1.f3.arena.denoteExpr ty))) :=
  inferTypeComplete_cache_hit_mono subVertical_allKernelEnv S B heV htagGe2 hKey0 hKey1 hEp hFlag htyNe0 htySound

-- 4. Direct `allKernelEnv` Instantiations (Zero Axioms)

theorem verifyPairComplete_nonlam_mono_allKernelEnv
    {m g env l1 e1 l2 e2 dRem} (S : CompleteState m g env) {valE typeE reqProp : UInt32} {u : VLevel}
    (hvV : S.f3.arena.exprValid valE) (htV : S.f3.arena.exprValid typeE)
    (hNotPair : m.read32 (exprAddr valE) ≠ 5 ∨ m.read32 (exprAddr typeE) ≠ 6)
    (hReqProp : reqProp = 0 ∨ (reqProp = 1 ∧ u = .zero))
    (hSortAndCheck : WasmTriple allKernelEnv (fun st => st = ⟨initLocals [typeE], g, m, []⟩) chkInferSortInstrs
        (FuncPost (fun st1 => ∃ lvl : UInt32, st1.stack = [lvl] ∧ ¬(toInt32 lvl < 0) ∧ ArenaBudget st1.mem st1.globals l1 e1 dRem ∧
          ∃ S1 : CompleteState st1.mem st1.globals env, ArenaMono S.f3.arena S1.f3.arena ∧ S1.f3.arena.lvlValid lvl ∧ S1.f3.arena.denoteLevel lvl = u ∧
            ∃ bodyC : FuncBody, Decode.decodeBody rawBody_chk_check_type = some bodyC ∧
              WasmTriple allKernelEnv (fun st => st = ⟨initLocals [valE, typeE], st1.globals, st1.mem, []⟩) bodyC.instrs
                (FuncPost (fun st2 => st2.stack = [1] ∧ ArenaBudget st2.mem st2.globals l2 e2 dRem ∧
                  ∃ S2 : CompleteState st2.mem st2.globals env, ArenaMono S1.f3.arena S2.f3.arena))))) :
    ∃ body : FuncBody, Decode.decodeBody rawBody_chk_verify_decl_pair = some body ∧
      WasmTriple allKernelEnv (fun st => st = ⟨initLocals [valE, typeE, reqProp], g, m, []⟩) body.instrs
        (FuncPost (fun st' => st'.stack = [1] ∧ ArenaBudget st'.mem st'.globals l2 e2 dRem ∧ ∃ S2 : CompleteState st'.mem st'.globals env, ArenaMono S.f3.arena S2.f3.arena)) :=
  verifyPairComplete_nonlam_mono subVertical_allKernelEnv S hvV htV hNotPair hReqProp hSortAndCheck

theorem kernel_init_completeness_mono_allKernelEnv
    {lStep eStep : VExpr → Nat} (htc : TypingCompletenessContractsMono allKernelEnv lStep eStep)
    (ds : List VDecl) (hCoreAll : ∀ d ∈ ds, CoreDttDecl d) (hValidEnv : Spec.ValidEnv ds.reverse)
    (hLvlBnd : declsLvlNeed ds + declsTypingLvlNeed lStep ds ≤ 32766)
    (hExprBnd : declsExprNeed ds + declsTypingExprNeed eStep ds ≤ 196606) (hDeclBnd : ds.length ≤ 32766) :
    ∃ m' g', ExecComplete allKernelEnv postInitMem postInitGlobals [] ds m' g' ds.reverse ∧ Nonempty (F3KernelState m' g' ds.reverse) :=
  kernel_init_completeness_mono subVertical_allKernelEnv htc ds hCoreAll hValidEnv hLvlBnd hExprBnd hDeclBnd

end Proofs.Completeness
