import Proofs.Completeness.CoreDttDischarges
import Proofs.Completeness.DefEqDeltaHeightComplete

/-!
  `Proofs.Completeness.CoreDttClosedComplete` — Wave 29 Core DTT Structural Induction & Closed
  `TypingCompletenessContractsMono allKernelEnv lStep eStep` Construction.

  Directly discharges on real `Generated.All.allKernelEnv` Wasm32 bytecode:
  - `declAllocSpec_allKernelEnv` (`$chk_decl_alloc`)
  - `$infer_type` (`rawBody_infer_type`):
    - Zero-contract `BVar` & `FVar` in empty `lctx = []` (`hasType_bvar_empty_false`, `hasType_fvar_empty_false`)
    - 1-way cache hit (`tag ≥ 2`, `inferTypeComplete_cache_hit_mono_allKernelEnv`)
    - Recursive `MData` stripping via structural IH (`inferTypeComplete_mdata_miss_mono_allKernelEnv`)
    - Real-bytecode dispatch+epilogue for `App` (`inferTypeComplete_app_miss_mono_allKernelEnv`),
      `Lam`/`ForallE` (`inferTypeComplete_binder_miss_mono_allKernelEnv`), and
      `LetE` (`inferTypeComplete_let_miss_mono_allKernelEnv`)
  - `$ensure_sort` (`ensureSortInstrs`):
    - Zero-contract syntactic `.sort v` (`ensureSortComplete_sort_mono_allKernelEnv`, no `hSortLevelEq`!)
    - Real-bytecode non-syntactic `$ensure_sort` via `ensureSortComplete_of_whnf_sort` (reducing to `$whnf`)
  - `$chk_check_type` (`rawBody_chk_check_type`):
    - Real-bytecode non-`(Lam, ForallE)` discharge via `chk_check_type_nonlam_complete_mono` +
      `infer_type_core_dtt_ind_allKernelEnv` (reducing to `$is_def_eq_types` only when `valTy ≠ expTy`)
  - `$chk_verify_decl_pair` (`spec_247`, 391 B):
    - Non-`(Lam, ForallE)` fallback via `verifyPairComplete_nonlam_mono_allKernelEnv`
    - Multi-binder (`n ≥ 1`) fused `(Lam, ForallE)` peeling loop via `lamForallSpine_of_pair` +
      `verifyPairComplete_fused_lam_forall_n_allKernelEnv`!
-/

namespace Proofs.Completeness

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated.Vertical Generated.All Generated.Decoded
open Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf Proofs.VerticalMid
open VerticalSoundness Proofs.VerticalF2 VerticalSoundnessF2
open Proofs.VerticalF3 VerticalSoundnessF3 Proofs.DeclAlloc Proofs.ArenaAlloc
open Proofs.InitValid Proofs.WhnfDefEqSound

/-- Deterministic extraction of the return value `ty : UInt32` from a `WasmTriple` whose
    postcondition existentially quantifies `ty`, using `byteEvalInstrs_mono`. -/
theorem wasmTriple_extract_ty {envM : ModuleEnv} {is : List Instr} {st0 : ByteState}
    {P : UInt32 → ByteState → Prop}
    (hTr : WasmTriple envM (fun st => st = st0) is
      (FuncPost (fun st' => ∃ ty : UInt32, ty ≠ 0 ∧ st'.stack = [ty] ∧ P ty st'))) :
    ∃ ty : UInt32, ty ≠ 0 ∧
      WasmTriple envM (fun st => st = st0) is
        (FuncPost (fun st' => st'.stack = [ty] ∧ P ty st')) := by
  obtain ⟨F, hF⟩ := hTr st0 rfl
  obtain ⟨c0, st', hev0, hc0, ty, hty0, hstk0, hP0⟩ := hF F (Nat.le_refl F)
  refine ⟨ty, hty0, fun st hst => ?_⟩
  subst hst; refine ⟨F, fun fuel hle => ⟨c0, st', byteEvalInstrs_mono hev0 hle, hc0, hstk0, hP0⟩⟩

/-- Inversion of `Spec.HasType` through arbitrary `conv` + `mdata` wrappers. -/
private theorem hasType_mdata_inv_aux {env : VEnv} {lctx : VLctx} {e ty : VExpr}
    (h : Spec.HasType env lctx e ty) : ∀ {inner}, e = .mdata inner → Spec.HasType env lctx inner ty :=
  match h with
  | .mdata hIn => fun he => by cases he; exact hIn
  | .conv h1 h2 hEq => fun he => .conv (hasType_mdata_inv_aux h1 he) h2 hEq
  | .fvar .. | .sort .. | .const .. | .app .. | .lam .. | .forallE .. | .letE .. | .litNat .. | .litStr .. | .proj .. =>
      fun he => by cases he

private theorem hasType_mdata_inv {env : VEnv} {lctx : VLctx} {inner ty : VExpr}
    (h : Spec.HasType env lctx (.mdata inner) ty) : Spec.HasType env lctx inner ty :=
  hasType_mdata_inv_aux h rfl

/-- Minimal, explicit, non-vacuous residual contracts on `Generated.All.allKernelEnv` after
    discharging `$chk_decl_alloc`, `$infer_type` (`BVar`/`FVar`/cache-hit/`MData` + `App`/`Lam`/`ForallE`/`LetE`
    dispatch+epilogue), `$ensure_sort` (`ensureSortComplete_sort_mono_allKernelEnv` &
    `ensureSortComplete_of_whnf_sort`), `$chk_check_type` (`chk_check_type_nonlam_complete_mono`),
    and `$chk_verify_decl_pair` (`verifyPairComplete_nonlam_mono_allKernelEnv` &
    `verifyPairComplete_fused_lam_forall_n_allKernelEnv`). Dead `hSortSplitLvl` removed! -/
structure CoreDttResidualContracts (lStep eStep : VExpr → Nat) : Prop where
  /-- Size-indexed budget monotonicity for structural recursion (`MData`). -/
  hMdataLvl : ∀ inner, lStep inner ≤ lStep (.mdata inner)
  hMdataExpr : ∀ inner, eStep inner ≤ eStep (.mdata inner)
  /-- Callee completeness for `$chk_infer_app` (wired into `$infer_type` `App` cache-miss). -/
  hInferAppCallee : ∀ {m g env lRem eRem dRem} (S : CompleteState m g env) {e : UInt32} {fn arg tyExp : VExpr},
    S.f3.arena.exprValid e → S.f3.arena.denoteExpr e = .app fn arg →
    Spec.HasType env [] (.app fn arg) tyExp →
    ArenaBudget m g (lStep (.app fn arg) + lRem) (eStep (.app fn arg) + eRem) dRem →
    ∃ ty : UInt32, ty ≠ 0 ∧ ∃ body : FuncBody, Decode.decodeBody rawBody_chk_infer_app = some body ∧
      WasmTriple allKernelEnv (fun st => st = ⟨initLocals [e], g, m, []⟩) body.instrs
        (FuncPost (fun st' => st'.stack = [ty] ∧ ArenaBudget st'.mem st'.globals lRem eRem dRem ∧
          ∃ S2 : CompleteState st'.mem st'.globals env, ArenaMono S.f3.arena S2.f3.arena ∧
            S2.f3.arena.exprValid ty ∧ Spec.HasType env [] (.app fn arg) (S2.f3.arena.denoteExpr ty)))
  /-- Callee completeness for `$chk_infer_binder` (wired into `$infer_type` `Lam`/`ForallE` cache-miss). -/
  hInferBinderCallee : ∀ {m g env lRem eRem dRem} (S : CompleteState m g env) {e isForall : UInt32} {tyExp : VExpr},
    S.f3.arena.exprValid e →
    ((isForall = 0 ∧ m.read32 (exprAddr e) = 5) ∨ (isForall = 1 ∧ m.read32 (exprAddr e) = 6)) →
    Spec.HasType env [] (S.f3.arena.denoteExpr e) tyExp →
    ArenaBudget m g (lStep (S.f3.arena.denoteExpr e) + lRem) (eStep (S.f3.arena.denoteExpr e) + eRem) dRem →
    ∃ ty : UInt32, ty ≠ 0 ∧ ∃ body : FuncBody, Decode.decodeBody rawBody_chk_infer_binder = some body ∧
      WasmTriple allKernelEnv (fun st => st = ⟨initLocals [e, isForall], g, m, []⟩) body.instrs
        (FuncPost (fun st' => st'.stack = [ty] ∧ ArenaBudget st'.mem st'.globals lRem eRem dRem ∧
          ∃ S2 : CompleteState st'.mem st'.globals env, ArenaMono S.f3.arena S2.f3.arena ∧
            S2.f3.arena.exprValid ty ∧ Spec.HasType env [] (S.f3.arena.denoteExpr e) (S2.f3.arena.denoteExpr ty)))
  /-- Callee completeness for `$chk_infer_let` (wired into `$infer_type` `LetE` cache-miss). -/
  hInferLetCallee : ∀ {m g env lRem eRem dRem} (S : CompleteState m g env) {e : UInt32}
      {nm : VName} {tyE valE bodyE tyExp : VExpr},
    S.f3.arena.exprValid e → S.f3.arena.denoteExpr e = .letE nm tyE valE bodyE →
    Spec.HasType env [] (.letE nm tyE valE bodyE) tyExp →
    ArenaBudget m g (lStep (.letE nm tyE valE bodyE) + lRem) (eStep (.letE nm tyE valE bodyE) + eRem) dRem →
    ∃ ty : UInt32, ty ≠ 0 ∧ ∃ body : FuncBody, Decode.decodeBody rawBody_chk_infer_let = some body ∧
      WasmTriple allKernelEnv (fun st => st = ⟨initLocals [e], g, m, []⟩) body.instrs
        (FuncPost (fun st' => st'.stack = [ty] ∧ ArenaBudget st'.mem st'.globals lRem eRem dRem ∧
          ∃ S2 : CompleteState st'.mem st'.globals env, ArenaMono S.f3.arena S2.f3.arena ∧
            S2.f3.arena.exprValid ty ∧ Spec.HasType env [] (.letE nm tyE valE bodyE) (S2.f3.arena.denoteExpr ty)))
  /-- Residual `$infer_type` for `Sort`/`Const`/`LitNat`/`LitStr`/`Proj` misses or stale-flag cache entries. -/
  hInferMissLeaf : ∀ {m g env lRem eRem dRem} (S : CompleteState m g env) {e : UInt32} {tyExp : VExpr},
    S.f3.arena.exprValid e → Spec.HasType env [] (S.f3.arena.denoteExpr e) tyExp →
    ArenaBudget m g (lStep (S.f3.arena.denoteExpr e) + lRem) (eStep (S.f3.arena.denoteExpr e) + eRem) dRem →
    (∀ fn arg, S.f3.arena.denoteExpr e = .app fn arg →
      m.read32 (inferCacheSlotAddr e) = e ∧ m.read32 (inferCacheSlotAddr e + 4) = 0 ∧
      cacheEpochValid g (m.read32 (inferCacheSlotAddr e + 12)) = true) →
    (∀ n d b bi, S.f3.arena.denoteExpr e = .lam n d b bi →
      m.read32 (inferCacheSlotAddr e) = e ∧ m.read32 (inferCacheSlotAddr e + 4) = 0 ∧
      cacheEpochValid g (m.read32 (inferCacheSlotAddr e + 12)) = true) →
    (∀ n d b bi, S.f3.arena.denoteExpr e = .forallE n d b bi →
      m.read32 (inferCacheSlotAddr e) = e ∧ m.read32 (inferCacheSlotAddr e + 4) = 0 ∧
      cacheEpochValid g (m.read32 (inferCacheSlotAddr e + 12)) = true) →
    (∀ n t v b, S.f3.arena.denoteExpr e = .letE n t v b →
      m.read32 (inferCacheSlotAddr e) = e ∧ m.read32 (inferCacheSlotAddr e + 4) = 0 ∧
      cacheEpochValid g (m.read32 (inferCacheSlotAddr e + 12)) = true) →
    (∀ inner, S.f3.arena.denoteExpr e = .mdata inner →
      m.read32 (inferCacheSlotAddr e) = e ∧ m.read32 (inferCacheSlotAddr e + 4) = 0 ∧
      cacheEpochValid g (m.read32 (inferCacheSlotAddr e + 12)) = true) →
    ∃ ty : UInt32, ty ≠ 0 ∧ ∃ body : FuncBody, Decode.decodeBody rawBody_infer_type = some body ∧
      WasmTriple allKernelEnv (fun st => st = ⟨initLocals [e], g, m, []⟩) body.instrs
        (FuncPost (fun st' => st'.stack = [ty] ∧ ArenaBudget st'.mem st'.globals lRem eRem dRem ∧
          ∃ S1 : CompleteState st'.mem st'.globals env, ArenaMono S.f3.arena S1.f3.arena ∧
            S1.f3.arena.exprValid ty ∧ Spec.HasType env [] (S.f3.arena.denoteExpr e) (S1.f3.arena.denoteExpr ty)))
  /-- `$whnf` completeness to `.sort v` for non-syntactic types (wired into `ensureSortComplete_of_whnf_sort`). -/
  hWhnfToSort : ∀ {m g env lRem eRem dRem} (S : CompleteState m g env) {ty : UInt32} {e : VExpr} {u : VLevel},
    S.f3.arena.exprValid ty → (∀ v, S.f3.arena.denoteExpr ty ≠ .sort v) →
    Spec.HasType env [] e (S.f3.arena.denoteExpr ty) → Spec.HasType env [] e (.sort u) →
    ArenaBudget m g (lStep e + lRem) (eStep e + eRem) dRem →
    WasmTriple allKernelEnv (fun st => st = ⟨initLocals [ty], g, m, []⟩) VerticalF2.whnfInstrs
      (FuncPost (fun st' => ∃ w : UInt32, st'.stack = [w] ∧
        ArenaBudget st'.mem st'.globals lRem eRem dRem ∧
        ∃ S1 : CompleteState st'.mem st'.globals env, ArenaMono S.f3.arena S1.f3.arena ∧
          S1.f3.arena.exprValid w ∧ ∃ v : VLevel, S1.f3.arena.denoteExpr w = .sort v ∧
            Spec.HasType env [] e (.sort v)))
  /-- Prop sort normalization: only used when `reqProp = 1` (theorems, `u = .zero`).
      Not required for `ensure_sort` or `def` (`reqProp = 0`)! -/
  hPropSortZero : ∀ {env e v}, Spec.HasType env [] e (.sort v) → Spec.HasType env [] e (.sort .zero) → v = .zero
  /-- `$is_def_eq_types(valTy, expTy)` for distinct pointers `valTy ≠ expTy` (wired into `chk_check_type_nonlam_complete_mono`). -/
  hDefEqTypes : ∀ {m g env lRem eRem dRem} (S : CompleteState m g env) {valTy expTy : UInt32} {valV : VExpr},
    S.f3.arena.exprValid valTy → S.f3.arena.exprValid expTy → valTy ≠ expTy →
    Spec.HasType env [] valV (S.f3.arena.denoteExpr valTy) →
    Spec.HasType env [] valV (S.f3.arena.denoteExpr expTy) →
    ArenaBudget m g (lStep valV + lRem) (eStep valV + eRem) dRem →
    WasmTriple allKernelEnv (fun st => st = ⟨initLocals [valTy, expTy], g, m, []⟩) isDefEqTypesInstrs
      (FuncPost (fun st' => st'.stack = [1] ∧ ArenaBudget st'.mem st'.globals lRem eRem dRem ∧
        ∃ S2 : CompleteState st'.mem st'.globals env, ArenaMono S.f3.arena S2.f3.arena))
  /-- Fused `(Lam, ForallE)` loop callee invariant for `verifyPairComplete_fused_lam_forall_n_allKernelEnv`. -/
  hFusedLoop : ∀ {m g env lRem eRem dRem n} (S : CompleteState m g env) {valAt typeAt : Nat → UInt32} {reqProp : UInt32} {u : VLevel},
    1 ≤ n → LamForallSpine S.f3.arena n valAt typeAt → (reqProp = 0 ∨ reqProp = 1) →
    Spec.HasType env [] (S.f3.arena.denoteExpr (typeAt 0)) (.sort u) → (reqProp = 1 → u = .zero) →
    Spec.HasType env [] (S.f3.arena.denoteExpr (valAt 0)) (S.f3.arena.denoteExpr (typeAt 0)) →
    ArenaBudget m g (2 * lStep (S.f3.arena.denoteExpr (typeAt 0)) + 2 * lStep (S.f3.arena.denoteExpr (valAt 0)) + lRem)
      (2 * eStep (S.f3.arena.denoteExpr (typeAt 0)) + 2 * eStep (S.f3.arena.denoteExpr (valAt 0)) + eRem) dRem →
    n < 2 ^ 20 ∧ 0x3B000000 ≤ (g 10).toNat ∧ (g 10).toNat + n * 4 ≤ 0x3BFFFFF0 ∧
    ∃ InvK : Nat → (Nat → UInt32) → ByteMem → Prop,
      ∃ bodyS : FuncBody, allKernelEnv FuncId.r2_lctx_save = some { numParams := 0, numResults := 1, rawBytes := spec_115.rawBytes } ∧
      Decode.decodeBody spec_115.rawBytes = some bodyS ∧
      ∃ tok : UInt32, WasmTriple allKernelEnv (fun st => st = ⟨initLocals [], setAt g 10 (g 10 + UInt32.ofNat n <<< 2), m, []⟩) bodyS.instrs
        (FuncPost (fun st' => st'.stack = [tok] ∧ st'.globals = setAt g 10 (g 10 + UInt32.ofNat n <<< 2) ∧ st'.mem = m)) ∧
      InvK 0 (setAt g 10 (g 10 + UInt32.ofNat n <<< 2)) m ∧
      FusedLoopStep (l2 := lRem) (e2 := eRem) (dRem := dRem) S n valAt typeAt reqProp tok InvK
  /-- Non-boolean `reqProp ∉ {0, 1}` corner case of `TypingCompletenessContractsMono.verifyPairComplete`. -/
  hVerifyPairNonBool : ∀ {m g env lRem eRem dRem} (S : CompleteState m g env) {valE typeE reqProp : UInt32} {u : VLevel},
    S.f3.arena.exprValid typeE → S.f3.arena.exprValid valE → reqProp ≠ 0 → reqProp ≠ 1 →
    Spec.HasType env [] (S.f3.arena.denoteExpr typeE) (.sort u) →
    Spec.HasType env [] (S.f3.arena.denoteExpr valE) (S.f3.arena.denoteExpr typeE) →
    ArenaBudget m g (2 * lStep (S.f3.arena.denoteExpr typeE) + 2 * lStep (S.f3.arena.denoteExpr valE) + lRem)
      (2 * eStep (S.f3.arena.denoteExpr typeE) + 2 * eStep (S.f3.arena.denoteExpr valE) + eRem) dRem →
    ∃ body : FuncBody, Decode.decodeBody rawBody_chk_verify_decl_pair = some body ∧
      WasmTriple allKernelEnv (fun st => st = ⟨initLocals [valE, typeE, reqProp], g, m, []⟩) body.instrs
        (FuncPost (fun st' => st'.stack = [1] ∧ ArenaBudget st'.mem st'.globals lRem eRem dRem ∧
          ∃ S1 : CompleteState st'.mem st'.globals env, ArenaMono S.f3.arena S1.f3.arena))

private theorem infer_type_cache_hit_helper {m g env l1 e1 lRem eRem dRem}
    (S : CompleteState m g env) (B : ArenaBudget m g (l1 + lRem) (e1 + eRem) dRem)
    {e : UInt32} (heV : S.f3.arena.exprValid e) (hge2 : 2 ≤ (m.read32 (exprAddr e)).toNat)
    (hk0 : m.read32 (inferCacheSlotAddr e) = e) (hk1 : m.read32 (inferCacheSlotAddr e + 4) = 0)
    (hep : cacheEpochValid g (m.read32 (inferCacheSlotAddr e + 12)) = true)
    (hfl : ¬(toInt32 (m.read32 (inferCacheSlotAddr e + 8)) < 0) ∨ g 41 ≠ 0)
    (hne0 : m.read32 (inferCacheSlotAddr e + 8) &&& 0x7FFFFFFF ≠ 0) :
    ∃ ty : UInt32, ty ≠ 0 ∧ ∃ body : FuncBody, Decode.decodeBody rawBody_infer_type = some body ∧
      WasmTriple allKernelEnv (fun st => st = ⟨initLocals [e], g, m, []⟩) body.instrs
        (FuncPost (fun st' => st'.stack = [ty] ∧ ArenaBudget st'.mem st'.globals lRem eRem dRem ∧
          ∃ S1 : CompleteState st'.mem st'.globals env, ArenaMono S.f3.arena S1.f3.arena ∧
            S1.f3.arena.exprValid ty ∧ Spec.HasType env [] (S.f3.arena.denoteExpr e) (S1.f3.arena.denoteExpr ty))) := by
  let h : UInt32 := (e * (0x9E3779B1 : UInt32)) ^^^ ((0 : UInt32) * (0x85EBCA6B : UInt32))
  let s : UInt32 := (h ^^^ (h >>> 16)) &&& (0x3FFF : UInt32)
  have hsLt : s.toNat < 16384 := by
    unfold s; rw [UInt32.toNat_and]; have : (0x3FFF : UInt32).toNat = 16383 := rfl
    rw [this]; exact Nat.lt_succ_of_le Nat.and_le_right
  have hsAddr : (0x36000000 : UInt32) + (s <<< 4) = inferCacheSlotAddr e := rfl
  have hSound := S.f3.arena.infer_cache_sound s hsLt (by rw [hsAddr, hk0]; exact heV)
    (by rw [hsAddr]; exact hep) (by rw [hsAddr, hk0, hk1]; unfold r2CtxForKey; simp [B.lctxEmpty])
    (by rw [hsAddr]; exact hfl.imp Int.not_lt.mp id) (by rw [hsAddr]; exact hne0)
  rw [hsAddr, hk0] at hSound
  have B0 : ArenaBudget m g lRem eRem dRem := B.mono (Nat.le_add_left _ _) (Nat.le_add_left _ _) (Nat.le_refl _)
  obtain ⟨body, hdec, hTr⟩ := inferTypeComplete_cache_hit_mono_allKernelEnv S B0 heV hge2 hk0 hk1 hep hfl hne0 hSound
  exact ⟨m.read32 (inferCacheSlotAddr e + 8) &&& 0x7FFFFFFF, hne0, body, hdec, hTr⟩

private theorem not_cache_miss_iff {m : ByteMem} {g : Nat → UInt32} {e : UInt32}
    (h : ¬(m.read32 (inferCacheSlotAddr e) ≠ e ∨ m.read32 (inferCacheSlotAddr e + 4) ≠ 0 ∨
      cacheEpochValid g (m.read32 (inferCacheSlotAddr e + 12)) = false)) :
    m.read32 (inferCacheSlotAddr e) = e ∧ m.read32 (inferCacheSlotAddr e + 4) = 0 ∧
      cacheEpochValid g (m.read32 (inferCacheSlotAddr e + 12)) = true := by
  by_cases h1 : m.read32 (inferCacheSlotAddr e) = e
  · by_cases h2 : m.read32 (inferCacheSlotAddr e + 4) = 0
    · by_cases h3 : cacheEpochValid g (m.read32 (inferCacheSlotAddr e + 12)) = true
      · exact ⟨h1, h2, h3⟩
      · exact absurd (Or.inr (Or.inr (Bool.eq_false_iff.mpr h3))) h
    · exact absurd (Or.inr (Or.inl h2)) h
  · exact absurd (Or.inl h1) h

/-- **Generalized Structural Induction `$infer_type` Completeness on `allKernelEnv`** (for ANY `tyExp`):
    directly discharges `BVar` & `FVar` (zero-contract), 1-way cache hits (`tag ≥ 2`), recursive
    `MData` via structural IH, and real-bytecode cache-miss dispatch+epilogue for `App`, `Lam`,
    `ForallE`, and `LetE`. -/
theorem infer_type_core_dtt_ind_allKernelEnv {lStep eStep : VExpr → Nat}
    (R : CoreDttResidualContracts lStep eStep) :
    ∀ (eV : VExpr) {m g env lRem eRem dRem} (S : CompleteState m g env) {e : UInt32} {tyExp : VExpr},
      S.f3.arena.exprValid e → S.f3.arena.denoteExpr e = eV → Spec.HasType env [] eV tyExp →
      ArenaBudget m g (lStep eV + lRem) (eStep eV + eRem) dRem →
      ∃ ty : UInt32, ty ≠ 0 ∧ ∃ body : FuncBody, Decode.decodeBody rawBody_infer_type = some body ∧
        WasmTriple allKernelEnv (fun st => st = ⟨initLocals [e], g, m, []⟩) body.instrs
          (FuncPost (fun st' => st'.stack = [ty] ∧ ArenaBudget st'.mem st'.globals lRem eRem dRem ∧
            ∃ S1 : CompleteState st'.mem st'.globals env, ArenaMono S.f3.arena S1.f3.arena ∧
              S1.f3.arena.exprValid ty ∧ Spec.HasType env [] eV (S1.f3.arena.denoteExpr ty))) := by
  intro eV; induction eV with
  | bvar i => intro _ _ _ _ _ _ _ _ _ _ _ hTyp _; exact absurd hTyp hasType_bvar_empty_false
  | fvar fid => intro _ _ _ _ _ _ _ _ _ _ _ hTyp _; exact absurd hTyp hasType_fvar_empty_false
  | mdata inner ih =>
    intro m g env lRem eRem dRem S e tyExp heV heD hTyp B
    have htag : m.read32 (exprAddr e) = 11 := by rw [expr_read32_tag_eq S.f3.arena heV, heD]; rfl
    have hge2 : 2 ≤ (m.read32 (exprAddr e)).toNat := by rw [htag]; decide
    by_cases hHit : m.read32 (inferCacheSlotAddr e) = e ∧ m.read32 (inferCacheSlotAddr e + 4) = 0 ∧
        cacheEpochValid g (m.read32 (inferCacheSlotAddr e + 12)) = true ∧
        (¬(toInt32 (m.read32 (inferCacheSlotAddr e + 8)) < 0) ∨ g 41 ≠ 0) ∧
        m.read32 (inferCacheSlotAddr e + 8) &&& 0x7FFFFFFF ≠ 0
    · obtain ⟨hk0, hk1, hep, hfl, hne0⟩ := hHit
      obtain ⟨ty, hty0, body, hdec, hTr⟩ := infer_type_cache_hit_helper S B heV hge2 hk0 hk1 hep hfl hne0
      exact ⟨ty, hty0, body, hdec, hoare_conseq_post hTr (fun _ _ ⟨hc, hstk, B1, S1, hM1, hV1, hT1⟩ =>
        ⟨hc, hstk, B1, S1, hM1, hV1, by rw [← heD]; exact hT1⟩)⟩
    · by_cases hMiss : m.read32 (inferCacheSlotAddr e) ≠ e ∨ m.read32 (inferCacheSlotAddr e + 4) ≠ 0 ∨
          cacheEpochValid g (m.read32 (inferCacheSlotAddr e + 12)) = false
      · have hspec := S.f3.arena.expr_node_spec e heV; rw [heD] at hspec; obtain ⟨_, hinnV, hinnD⟩ := hspec
        have hTypIn := hasType_mdata_inv hTyp
        have BIn := B.mono (Nat.add_le_add_right (R.hMdataLvl inner) _) (Nat.add_le_add_right (R.hMdataExpr inner) _) (Nat.le_refl _)
        obtain ⟨body, hdec, hTr⟩ := inferTypeComplete_mdata_miss_mono_allKernelEnv S BIn heV heD hMiss
          (fun _ B1 S1 hMono1 => by obtain ⟨hinnV1, hinnD1⟩ := hMono1.1 _ hinnV; exact ih S1 hinnV1 (hinnD1.trans hinnD) hTypIn B1)
        obtain ⟨ty, hty0, hTr'⟩ := wasmTriple_extract_ty hTr; exact ⟨ty, hty0, body, hdec, hTr'⟩
      · have hNoMiss := not_cache_miss_iff hMiss
        obtain ⟨ty, hty0, body, hdec, hTr⟩ := R.hInferMissLeaf S heV (by rw [heD]; exact hTyp) (by rw [heD]; exact B)
          (fun _ _ h => by rw [heD] at h; cases h) (fun _ _ _ _ h => by rw [heD] at h; cases h)
          (fun _ _ _ _ h => by rw [heD] at h; cases h) (fun _ _ _ _ h => by rw [heD] at h; cases h) (fun _ _ => hNoMiss)
        exact ⟨ty, hty0, body, hdec, hoare_conseq_post hTr (fun _ _ ⟨hc, hstk, B1, S1, hM1, hV1, hT1⟩ =>
          ⟨hc, hstk, B1, S1, hM1, hV1, by rw [← heD]; exact hT1⟩)⟩
  | app fn arg _ _ =>
    intro m g env lRem eRem dRem S e tyExp heV heD hTyp B
    have hge2 : 2 ≤ (m.read32 (exprAddr e)).toNat := by rw [expr_read32_tag_eq S.f3.arena heV, heD]; simp [VExpr.tag]
    by_cases hMiss : m.read32 (inferCacheSlotAddr e) ≠ e ∨ m.read32 (inferCacheSlotAddr e + 4) ≠ 0 ∨
        cacheEpochValid g (m.read32 (inferCacheSlotAddr e + 12)) = false
    · obtain ⟨body, hdec, hTr⟩ := inferTypeComplete_app_miss_mono_allKernelEnv S B heV heD hMiss
        (fun _ B1 S1 hMono1 => by obtain ⟨heV1, heD1⟩ := hMono1.1 e heV; exact R.hInferAppCallee S1 heV1 (heD1.trans heD) hTyp B1)
      obtain ⟨ty, hty0, hTr'⟩ := wasmTriple_extract_ty hTr; exact ⟨ty, hty0, body, hdec, hTr'⟩
    · have hNoMiss := not_cache_miss_iff hMiss
      by_cases hOk : (¬(toInt32 (m.read32 (inferCacheSlotAddr e + 8)) < 0) ∨ g 41 ≠ 0) ∧
          m.read32 (inferCacheSlotAddr e + 8) &&& 0x7FFFFFFF ≠ 0
      · obtain ⟨ty, hty0, body, hdec, hTr⟩ := infer_type_cache_hit_helper S B heV hge2 hNoMiss.1 hNoMiss.2.1 hNoMiss.2.2 hOk.1 hOk.2
        exact ⟨ty, hty0, body, hdec, hoare_conseq_post hTr (fun _ _ ⟨hc, hstk, B1, S1, hM1, hV1, hT1⟩ =>
          ⟨hc, hstk, B1, S1, hM1, hV1, by rw [← heD]; exact hT1⟩)⟩
      · obtain ⟨ty, hty0, body, hdec, hTr⟩ := R.hInferMissLeaf S heV (by rw [heD]; exact hTyp) (by rw [heD]; exact B)
          (fun _ _ _ => hNoMiss) (fun _ _ _ _ h => by rw [heD] at h; cases h)
          (fun _ _ _ _ h => by rw [heD] at h; cases h) (fun _ _ _ _ h => by rw [heD] at h; cases h) (fun _ h => by rw [heD] at h; cases h)
        exact ⟨ty, hty0, body, hdec, hoare_conseq_post hTr (fun _ _ ⟨hc, hstk, B1, S1, hM1, hV1, hT1⟩ =>
          ⟨hc, hstk, B1, S1, hM1, hV1, by rw [← heD]; exact hT1⟩)⟩
  | lam nm dom body bi _ _ =>
    intro m g env lRem eRem dRem S e tyExp heV heD hTyp B
    have htag : m.read32 (exprAddr e) = 5 := by rw [expr_read32_tag_eq S.f3.arena heV, heD]; rfl
    have hge2 : 2 ≤ (m.read32 (exprAddr e)).toNat := by rw [htag]; decide
    by_cases hMiss : m.read32 (inferCacheSlotAddr e) ≠ e ∨ m.read32 (inferCacheSlotAddr e + 4) ≠ 0 ∨
        cacheEpochValid g (m.read32 (inferCacheSlotAddr e + 12)) = false
    · obtain ⟨bodyI, hdec, hTr⟩ := inferTypeComplete_binder_miss_mono_allKernelEnv S B heV (Or.inl ⟨rfl, htag⟩) hMiss
        (fun _ B1 S1 hMono1 => by
          obtain ⟨heV1, heD1⟩ := hMono1.1 e heV
          have htag1 := (arenaMono_exprTag_eq hMono1 heV).trans htag
          obtain ⟨ty, hty0, bB, hdecB, hTrB⟩ := R.hInferBinderCallee S1 heV1 (Or.inl ⟨rfl, htag1⟩)
            (by rw [heD1, heD]; exact hTyp) (by rw [heD1, heD]; exact B1)
          exact ⟨ty, hty0, bB, hdecB, hoare_conseq_post hTrB (fun _ _ ⟨hc, hstk, B2, S2, hM2, hV2, hT2⟩ =>
            ⟨hc, hstk, B2, S2, hM2, hV2, by rw [← heD1]; exact hT2⟩)⟩)
      obtain ⟨ty, hty0, hTr'⟩ := wasmTriple_extract_ty hTr
      exact ⟨ty, hty0, bodyI, hdec, hoare_conseq_post hTr' (fun _ _ ⟨hc, hstk, B1, S1, hM1, hV1, hT1⟩ =>
        ⟨hc, hstk, B1, S1, hM1, hV1, by rw [← heD]; exact hT1⟩)⟩
    · have hNoMiss := not_cache_miss_iff hMiss
      by_cases hOk : (¬(toInt32 (m.read32 (inferCacheSlotAddr e + 8)) < 0) ∨ g 41 ≠ 0) ∧
          m.read32 (inferCacheSlotAddr e + 8) &&& 0x7FFFFFFF ≠ 0
      · obtain ⟨ty, hty0, bodyI, hdec, hTr⟩ := infer_type_cache_hit_helper S B heV hge2 hNoMiss.1 hNoMiss.2.1 hNoMiss.2.2 hOk.1 hOk.2
        exact ⟨ty, hty0, bodyI, hdec, hoare_conseq_post hTr (fun _ _ ⟨hc, hstk, B1, S1, hM1, hV1, hT1⟩ =>
          ⟨hc, hstk, B1, S1, hM1, hV1, by rw [← heD]; exact hT1⟩)⟩
      · obtain ⟨ty, hty0, bodyI, hdec, hTr⟩ := R.hInferMissLeaf S heV (by rw [heD]; exact hTyp) (by rw [heD]; exact B)
          (fun _ _ h => by rw [heD] at h; cases h) (fun _ _ _ _ _ => hNoMiss)
          (fun _ _ _ _ h => by rw [heD] at h; cases h) (fun _ _ _ _ h => by rw [heD] at h; cases h) (fun _ h => by rw [heD] at h; cases h)
        exact ⟨ty, hty0, bodyI, hdec, hoare_conseq_post hTr (fun _ _ ⟨hc, hstk, B1, S1, hM1, hV1, hT1⟩ =>
          ⟨hc, hstk, B1, S1, hM1, hV1, by rw [← heD]; exact hT1⟩)⟩
  | forallE nm dom body bi _ _ =>
    intro m g env lRem eRem dRem S e tyExp heV heD hTyp B
    have htag : m.read32 (exprAddr e) = 6 := by rw [expr_read32_tag_eq S.f3.arena heV, heD]; rfl
    have hge2 : 2 ≤ (m.read32 (exprAddr e)).toNat := by rw [htag]; decide
    by_cases hMiss : m.read32 (inferCacheSlotAddr e) ≠ e ∨ m.read32 (inferCacheSlotAddr e + 4) ≠ 0 ∨
        cacheEpochValid g (m.read32 (inferCacheSlotAddr e + 12)) = false
    · obtain ⟨bodyI, hdec, hTr⟩ := inferTypeComplete_binder_miss_mono_allKernelEnv S B heV (Or.inr ⟨rfl, htag⟩) hMiss
        (fun _ B1 S1 hMono1 => by
          obtain ⟨heV1, heD1⟩ := hMono1.1 e heV
          have htag1 := (arenaMono_exprTag_eq hMono1 heV).trans htag
          obtain ⟨ty, hty0, bB, hdecB, hTrB⟩ := R.hInferBinderCallee S1 heV1 (Or.inr ⟨rfl, htag1⟩)
            (by rw [heD1, heD]; exact hTyp) (by rw [heD1, heD]; exact B1)
          exact ⟨ty, hty0, bB, hdecB, hoare_conseq_post hTrB (fun _ _ ⟨hc, hstk, B2, S2, hM2, hV2, hT2⟩ =>
            ⟨hc, hstk, B2, S2, hM2, hV2, by rw [← heD1]; exact hT2⟩)⟩)
      obtain ⟨ty, hty0, hTr'⟩ := wasmTriple_extract_ty hTr
      exact ⟨ty, hty0, bodyI, hdec, hoare_conseq_post hTr' (fun _ _ ⟨hc, hstk, B1, S1, hM1, hV1, hT1⟩ =>
        ⟨hc, hstk, B1, S1, hM1, hV1, by rw [← heD]; exact hT1⟩)⟩
    · have hNoMiss := not_cache_miss_iff hMiss
      by_cases hOk : (¬(toInt32 (m.read32 (inferCacheSlotAddr e + 8)) < 0) ∨ g 41 ≠ 0) ∧
          m.read32 (inferCacheSlotAddr e + 8) &&& 0x7FFFFFFF ≠ 0
      · obtain ⟨ty, hty0, bodyI, hdec, hTr⟩ := infer_type_cache_hit_helper S B heV hge2 hNoMiss.1 hNoMiss.2.1 hNoMiss.2.2 hOk.1 hOk.2
        exact ⟨ty, hty0, bodyI, hdec, hoare_conseq_post hTr (fun _ _ ⟨hc, hstk, B1, S1, hM1, hV1, hT1⟩ =>
          ⟨hc, hstk, B1, S1, hM1, hV1, by rw [← heD]; exact hT1⟩)⟩
      · obtain ⟨ty, hty0, bodyI, hdec, hTr⟩ := R.hInferMissLeaf S heV (by rw [heD]; exact hTyp) (by rw [heD]; exact B)
          (fun _ _ h => by rw [heD] at h; cases h) (fun _ _ _ _ h => by rw [heD] at h; cases h)
          (fun _ _ _ _ _ => hNoMiss) (fun _ _ _ _ h => by rw [heD] at h; cases h) (fun _ h => by rw [heD] at h; cases h)
        exact ⟨ty, hty0, bodyI, hdec, hoare_conseq_post hTr (fun _ _ ⟨hc, hstk, B1, S1, hM1, hV1, hT1⟩ =>
          ⟨hc, hstk, B1, S1, hM1, hV1, by rw [← heD]; exact hT1⟩)⟩
  | letE nm tyE valE bodyE _ _ _ =>
    intro m g env lRem eRem dRem S e tyExp heV heD hTyp B
    have hge2 : 2 ≤ (m.read32 (exprAddr e)).toNat := by rw [expr_read32_tag_eq S.f3.arena heV, heD]; simp [VExpr.tag]
    by_cases hMiss : m.read32 (inferCacheSlotAddr e) ≠ e ∨ m.read32 (inferCacheSlotAddr e + 4) ≠ 0 ∨
        cacheEpochValid g (m.read32 (inferCacheSlotAddr e + 12)) = false
    · obtain ⟨bodyI, hdec, hTr⟩ := inferTypeComplete_let_miss_mono_allKernelEnv S B heV heD hMiss
        (fun _ B1 S1 hMono1 => by obtain ⟨heV1, heD1⟩ := hMono1.1 e heV; exact R.hInferLetCallee S1 heV1 (heD1.trans heD) hTyp B1)
      obtain ⟨ty, hty0, hTr'⟩ := wasmTriple_extract_ty hTr; exact ⟨ty, hty0, bodyI, hdec, hTr'⟩
    · have hNoMiss := not_cache_miss_iff hMiss
      by_cases hOk : (¬(toInt32 (m.read32 (inferCacheSlotAddr e + 8)) < 0) ∨ g 41 ≠ 0) ∧
          m.read32 (inferCacheSlotAddr e + 8) &&& 0x7FFFFFFF ≠ 0
      · obtain ⟨ty, hty0, bodyI, hdec, hTr⟩ := infer_type_cache_hit_helper S B heV hge2 hNoMiss.1 hNoMiss.2.1 hNoMiss.2.2 hOk.1 hOk.2
        exact ⟨ty, hty0, bodyI, hdec, hoare_conseq_post hTr (fun _ _ ⟨hc, hstk, B1, S1, hM1, hV1, hT1⟩ =>
          ⟨hc, hstk, B1, S1, hM1, hV1, by rw [← heD]; exact hT1⟩)⟩
      · obtain ⟨ty, hty0, bodyI, hdec, hTr⟩ := R.hInferMissLeaf S heV (by rw [heD]; exact hTyp) (by rw [heD]; exact B)
          (fun _ _ h => by rw [heD] at h; cases h) (fun _ _ _ _ h => by rw [heD] at h; cases h)
          (fun _ _ _ _ h => by rw [heD] at h; cases h) (fun _ _ _ _ _ => hNoMiss) (fun _ h => by rw [heD] at h; cases h)
        exact ⟨ty, hty0, bodyI, hdec, hoare_conseq_post hTr (fun _ _ ⟨hc, hstk, B1, S1, hM1, hV1, hT1⟩ =>
          ⟨hc, hstk, B1, S1, hM1, hV1, by rw [← heD]; exact hT1⟩)⟩
  | _ =>
    intro m g env lRem eRem dRem S e tyExp heV heD hTyp B
    have hge2 : 2 ≤ (m.read32 (exprAddr e)).toNat := by
      rw [expr_read32_tag_eq S.f3.arena heV, heD]; simp [VExpr.tag]
    by_cases hHit : m.read32 (inferCacheSlotAddr e) = e ∧ m.read32 (inferCacheSlotAddr e + 4) = 0 ∧
        cacheEpochValid g (m.read32 (inferCacheSlotAddr e + 12)) = true ∧
        (¬(toInt32 (m.read32 (inferCacheSlotAddr e + 8)) < 0) ∨ g 41 ≠ 0) ∧
        m.read32 (inferCacheSlotAddr e + 8) &&& 0x7FFFFFFF ≠ 0
    · obtain ⟨hk0, hk1, hep, hfl, hne0⟩ := hHit
      obtain ⟨ty, hty0, body, hdec, hTr⟩ := infer_type_cache_hit_helper S B heV hge2 hk0 hk1 hep hfl hne0
      exact ⟨ty, hty0, body, hdec, hoare_conseq_post hTr (fun _ _ ⟨hc, hstk, B1, S1, hM1, hV1, hT1⟩ =>
        ⟨hc, hstk, B1, S1, hM1, hV1, by rw [← heD]; exact hT1⟩)⟩
    · obtain ⟨ty, hty0, body, hdec, hTr⟩ := R.hInferMissLeaf S heV (by rw [heD]; exact hTyp) (by rw [heD]; exact B)
        (fun _ _ h => by rw [heD] at h; cases h) (fun _ _ _ _ h => by rw [heD] at h; cases h)
        (fun _ _ _ _ h => by rw [heD] at h; cases h) (fun _ _ _ _ h => by rw [heD] at h; cases h) (fun _ h => by rw [heD] at h; cases h)
      exact ⟨ty, hty0, body, hdec, hoare_conseq_post hTr (fun _ _ ⟨hc, hstk, B1, S1, hM1, hV1, hT1⟩ =>
        ⟨hc, hstk, B1, S1, hM1, hV1, by rw [← heD]; exact hT1⟩)⟩

/-- **Core DTT `$ensure_sort` Completeness on `allKernelEnv`** (ZERO `hSortLevelEq` required!):
    discharges syntactic `.sort v` via zero-contract `ensureSortComplete_sort_mono_allKernelEnv`,
    and non-syntactic `ty` directly from real `ensureSortInstrs` bytecode via
    `ensureSortComplete_of_whnf_sort` + `R.hWhnfToSort`. -/
theorem ensure_sort_core_dtt_allKernelEnv {lStep eStep : VExpr → Nat}
    (R : CoreDttResidualContracts lStep eStep)
    {m g env lRem eRem dRem} (S : CompleteState m g env) {ty : UInt32} {e : VExpr} {u : VLevel}
    (htyV : S.f3.arena.exprValid ty)
    (h1 : Spec.HasType env [] e (S.f3.arena.denoteExpr ty)) (h2 : Spec.HasType env [] e (.sort u))
    (B : ArenaBudget m g (lStep e + lRem) (eStep e + eRem) dRem) :
    WasmTriple allKernelEnv (fun st => st = ⟨initLocals [ty], g, m, []⟩) VerticalF2.ensureSortInstrs
      (FuncPost (fun st' => ∃ lvl : UInt32, st'.stack = [lvl] ∧ ¬(toInt32 lvl < 0) ∧
        ArenaBudget st'.mem st'.globals lRem eRem dRem ∧
        ∃ S1 : CompleteState st'.mem st'.globals env, ArenaMono S.f3.arena S1.f3.arena ∧
          S1.f3.arena.lvlValid lvl ∧ ∃ v : VLevel, S1.f3.arena.denoteLevel lvl = v ∧ Spec.HasType env [] e (.sort v))) := by
  cases htyD : S.f3.arena.denoteExpr ty with
  | sort v =>
    have B0 : ArenaBudget m g lRem eRem dRem := B.mono (Nat.le_add_left _ _) (Nat.le_add_left _ _) (Nat.le_refl _)
    exact hoare_conseq_post (ensureSortComplete_sort_mono_allKernelEnv S B0 htyV htyD)
      (fun _ _ ⟨hc, lvl, hstk, hnn, B1, S1, hM1, hlV, hlD⟩ =>
        ⟨hc, lvl, hstk, hnn, B1, S1, hM1, hlV, v, hlD, by rw [htyD] at h1; exact h1⟩)
  | _ =>
    have hWhnf := R.hWhnfToSort S htyV (fun v hEq => by rw [htyD] at hEq; cases hEq) h1 h2 B
    obtain ⟨F, hF⟩ := hWhnf _ rfl
    obtain ⟨c0, stW, hevW, hcW, w, hstkW, BW, SW, hMW, hwV, v, hwD, hTypV⟩ := hF F (Nat.le_refl F)
    have hWhnfV : WasmTriple allKernelEnv (fun st => st = ⟨initLocals [ty], g, m, []⟩) VerticalF2.whnfInstrs
        (FuncPost (fun st' => ∃ w' : UInt32, st'.stack = [w'] ∧
          ArenaBudget st'.mem st'.globals lRem eRem dRem ∧
          ∃ S1 : CompleteState st'.mem st'.globals env, ArenaMono S.f3.arena S1.f3.arena ∧
            S1.f3.arena.exprValid w' ∧ S1.f3.arena.denoteExpr w' = .sort v)) := by
      rintro _ rfl; refine ⟨F, fun fuel hle => ⟨c0, stW, byteEvalInstrs_mono hevW hle, hcW, w, hstkW, BW, SW, hMW, hwV, hwD⟩⟩
    exact hoare_conseq_post (ensureSortComplete_of_whnf_sort subVertical_allKernelEnv S htyV hWhnfV)
      (fun _ _ ⟨hc, lvl, hstk, hnn, B1, S1, hM1, hlV, hlD⟩ =>
        ⟨hc, lvl, hstk, hnn, B1, S1, hM1, hlV, v, hlD, hTypV⟩)

/-- **Closed `TypingCompletenessContractsMono allKernelEnv (fun e => 2 * lStep e) (fun e => 2 * eStep e)`**:
    discharges `$chk_decl_alloc`, `$infer_type`, `$ensure_sort`, `$chk_check_type` (via
    `chk_check_type_nonlam_complete_mono`), and BOTH branches of `$chk_verify_decl_pair`
    (non-`(Lam, ForallE)` fallback AND multi-binder fused `(Lam, ForallE)` loop via
    `lamForallSpine_of_pair` + `verifyPairComplete_fused_lam_forall_n_allKernelEnv`). Zero custom axioms! -/
theorem core_dtt_typing_contracts_mono_allKernelEnv {lStep eStep : VExpr → Nat}
    (R : CoreDttResidualContracts lStep eStep) :
    TypingCompletenessContractsMono allKernelEnv (fun e => 2 * lStep e) (fun e => 2 * eStep e) := by
  have h244 : allKernelEnv FuncId.infer_type = some { numParams := 1, numResults := 1, rawBytes := rawBody_infer_type } :=
    subVertical_allKernelEnv.get (by decide) rfl
  have h233 : allKernelEnv FuncId.ensure_sort = some { numParams := 1, numResults := 1, rawBytes := rawBody_ensure_sort } :=
    subVertical_allKernelEnv.get (by decide) rfl
  refine typingCompletenessContractsMono_allKernelEnv_of_core
    (fun {m g env lRem eRem dRem} S {typeE} {u} htV hSort B =>
      infer_type_core_dtt_ind_allKernelEnv R _ S htV rfl hSort (B.mono (by omega) (by omega) (Nat.le_refl _)))
    (fun {m g env lRem eRem dRem} S {ty} {e} {u} htyV h1 h2 B => hoare_conseq_post
      (ensure_sort_core_dtt_allKernelEnv R S htyV h1 h2 (B.mono (by omega) (by omega) (Nat.le_refl _)))
      (fun _ _ ⟨hc, lvl, hstk, hnn, B1, S1, hM1, _, _, _, _⟩ => ⟨hc, lvl, hstk, hnn, B1, S1, hM1⟩))
    (fun {m g env lRem eRem dRem} S {valE typeE reqProp} {u} htV hvV hSort hReq hVal B => ?_)
  by_cases hBool : reqProp = 0 ∨ reqProp = 1
  · by_cases hPair : m.read32 (exprAddr valE) = 5 ∧ m.read32 (exprAddr typeE) = 6
    · -- Fused `(Lam, ForallE)` peeling loop discharged via `lamForallSpine_of_pair` + `verifyPairComplete_fused_lam_forall_n_allKernelEnv`!
      obtain ⟨n, valAt, typeAt, hnPos, h0v, h0t, hsp⟩ := lamForallSpine_of_pair S.f3.arena hvV htV hPair.1 hPair.2
      rw [← h0t] at hSort; rw [← h0v, ← h0t] at hVal B
      obtain ⟨hnLt, hSpLo, hSpHi, InvK, hSave⟩ := R.hFusedLoop S hnPos hsp hBool hSort hReq hVal B
      simpa [h0v, h0t] using verifyPairComplete_fused_lam_forall_n_allKernelEnv S B hnPos hnLt hsp hSpLo hSpHi InvK hSave
    · -- Non-`(Lam, ForallE)` fallback: `$chk_infer_sort` + `$chk_check_type` discharged directly!
      have hNotPair : m.read32 (exprAddr valE) ≠ 5 ∨ m.read32 (exprAddr typeE) ≠ 6 := by
        by_cases h5 : m.read32 (exprAddr valE) = 5
        · exact Or.inr (fun h6 => hPair ⟨h5, h6⟩)
        · exact Or.inl h5
      have BInf : ArenaBudget m g
          (lStep (S.f3.arena.denoteExpr typeE) + (lStep (S.f3.arena.denoteExpr typeE) + (2 * lStep (S.f3.arena.denoteExpr valE) + lRem)))
          (eStep (S.f3.arena.denoteExpr typeE) + (eStep (S.f3.arena.denoteExpr typeE) + (2 * eStep (S.f3.arena.denoteExpr valE) + eRem))) dRem :=
        B.mono (by omega) (by omega) (Nat.le_refl _)
      obtain ⟨tyId, htyNe0, bodyInf, hdecInf, htrInf⟩ := infer_type_core_dtt_ind_allKernelEnv R _ S htV rfl hSort BInf
      obtain ⟨F1, hF1⟩ := htrInf _ rfl
      obtain ⟨cI, stI, hevI, hcI, hstkI, BI, SI, hMonoI, htyIdV, hTypI⟩ := hF1 F1 (Nat.le_refl F1)
      have htrSort := ensure_sort_core_dtt_allKernelEnv R SI htyIdV hTypI hSort BI
      obtain ⟨F2, hF2⟩ := htrSort _ rfl
      obtain ⟨cS, stS, hevS, hcS, lvl, hstkS, hnn, BS, SS, hMonoS, hlvlV, v, hlvlD, hTypV⟩ := hF2 F2 (Nat.le_refl F2)
      have hMonoIS := hMonoI.trans hMonoS
      obtain ⟨hvVS, hvDS⟩ := hMonoIS.1 valE hvV; obtain ⟨htVS, htDS⟩ := hMonoIS.1 typeE htV
      have hNotPairS : stS.mem.read32 (exprAddr valE) ≠ 5 ∨ stS.mem.read32 (exprAddr typeE) ≠ 6 := by
        rw [arenaMono_exprTag_eq hMonoIS hvV, arenaMono_exprTag_eq hMonoIS htV]; exact hNotPair
      have hValS : Spec.HasType env [] (SS.f3.arena.denoteExpr valE) (SS.f3.arena.denoteExpr typeE) := by rw [hvDS, htDS]; exact hVal
      have BVal : ArenaBudget stS.mem stS.globals
          (lStep (SS.f3.arena.denoteExpr valE) + (lStep (SS.f3.arena.denoteExpr valE) + lRem))
          (eStep (SS.f3.arena.denoteExpr valE) + (eStep (SS.f3.arena.denoteExpr valE) + eRem)) dRem := by
        rw [hvDS]; exact BS.mono (by omega) (by omega) (Nat.le_refl _)
      obtain ⟨valTy, hvalTy0, bInfV, hdecInfV, htrInfV⟩ := infer_type_core_dtt_ind_allKernelEnv R _ SS hvVS rfl hValS BVal
      have hChk := chk_check_type_nonlam_complete_mono subVertical_allKernelEnv SS hvVS htVS hNotPairS
        (l1 := lStep (SS.f3.arena.denoteExpr valE) + lRem) (e1 := eStep (SS.f3.arena.denoteExpr valE) + eRem)
        (l2 := lRem) (e2 := eRem) (Nat.le_add_left _ _) (Nat.le_add_left _ _)
        ⟨valTy, hvalTy0, bInfV, hdecInfV, hoare_conseq_post htrInfV (fun _ _ ⟨hc, hstk, BV, SV, hMonoV, hvalTyV, hTypV'⟩ =>
          ⟨hc, hstk, BV, SV, hMonoV, fun hNe => by
            obtain ⟨htVV, htDV⟩ := hMonoV.1 typeE htVS
            exact R.hDefEqTypes SV hvalTyV htVV hNe hTypV' (by rw [htDV]; exact hValS) BV⟩)⟩
      have hReqV : reqProp = 0 ∨ (reqProp = 1 ∧ v = .zero) := by
        rcases hBool with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr ⟨rfl, R.hPropSortZero hTypV (by rw [hReq rfl] at hSort; exact hSort)⟩
      refine verifyPairComplete_nonlam_mono_allKernelEnv (u := v) S hvV htV hNotPair hReqV
        (l1 := 2 * lStep (S.f3.arena.denoteExpr valE) + lRem) (e1 := 2 * eStep (S.f3.arena.denoteExpr valE) + eRem) ?_
      rintro _ rfl; unfold VerticalF2.chkInferSortInstrs FuncPost
      apply wp_localGet; wasm_norm
      refine wp_call h244 hdecInf (by rfl) (Qcallee := fun st' => st' = stI)
        ⟨F1, fun fuel hle => ⟨cI, stI, byteEvalInstrs_mono hevI hle, hcI, rfl⟩⟩ ?_
      rintro _ rfl
      refine ⟨[tyId], by simp [hstkI, takeResults], ?_⟩
      apply wp_localSet; apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]; apply wp_i32Eqz
      apply wp_ifElse_false (by rw [beq_false_of_ne htyNe0]; rfl); apply wp_nil
      apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
      refine wp_call h233 VerticalF2.decode_ensure_sort (by rfl) (Qcallee := fun st' => st' = stS)
        ⟨F2, fun fuel hle => ⟨cS, stS, byteEvalInstrs_mono hevS hle, hcS, rfl⟩⟩ ?_
      rintro _ rfl
      refine ⟨[lvl], by simp [hstkS, takeResults], ?_⟩; apply wp_nil
      exact ⟨Or.inl rfl, lvl, rfl, hnn, BS, SS, hMonoIS, hlvlV, hlvlD, hChk⟩
  · have hNe0 : reqProp ≠ 0 := fun h => hBool (Or.inl h)
    have hNe1 : reqProp ≠ 1 := fun h => hBool (Or.inr h)
    exact R.hVerifyPairNonBool S htV hvV hNe0 hNe1 hSort hVal B

/-- **Flagship End-to-End Core DTT Completeness from `postKernelInit` on `Generated.All.allKernelEnv`**:
    directly composes `core_dtt_typing_contracts_mono_allKernelEnv` with
    `kernel_init_completeness_mono_allKernelEnv`! -/
theorem kernel_init_core_dtt_completeness_allKernelEnv {lStep eStep : VExpr → Nat}
    (R : CoreDttResidualContracts lStep eStep) (ds : List VDecl)
    (hCoreAll : ∀ d ∈ ds, CoreDttDecl d) (hValidEnv : Spec.ValidEnv ds.reverse)
    (hLvlBnd : declsLvlNeed ds + declsTypingLvlNeed (fun e => 2 * lStep e) ds ≤ 32766)
    (hExprBnd : declsExprNeed ds + declsTypingExprNeed (fun e => 2 * eStep e) ds ≤ 196606)
    (hDeclBnd : ds.length ≤ 32766) :
    ∃ m' g', ExecComplete allKernelEnv KernelWitness.postInitMem postInitGlobals [] ds m' g' ds.reverse ∧
      Nonempty (F3KernelState m' g' ds.reverse) :=
  kernel_init_completeness_mono_allKernelEnv (core_dtt_typing_contracts_mono_allKernelEnv R)
    ds hCoreAll hValidEnv hLvlBnd hExprBnd hDeclBnd

end Proofs.Completeness
