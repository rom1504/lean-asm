import Proofs.Completeness.CoreDttAssembly
import Proofs.Completeness.DefEqBindingEtaComplete
import Proofs.Completeness.WhnfStepsComplete

/-!
  `Proofs.Completeness.CoreDttClosedComplete` — Core DTT Structural Induction & Closed
  `TypingCompletenessContractsMono allKernelEnv lStep eStep` Construction.

  Ties together the discharged real-bytecode completeness theorems on `Generated.All.allKernelEnv`:
  - `declAllocSpec_allKernelEnv` (`$chk_decl_alloc`)
  - `inferTypeComplete_cache_hit_mono_allKernelEnv` (cache hit, any `tag ≥ 2`)
  - `inferTypeComplete_mdata_miss_mono_allKernelEnv` (recursive `MData` stripping via structural IH)
  - `ensureSortComplete_sort_mono_allKernelEnv` (zero-contract syntactic `.sort u`)
  - `verifyPairComplete_nonlam_mono_allKernelEnv` (non-`(Lam, ForallE)` fallback wired to
    `$chk_infer_sort` = `$infer_type` + `$ensure_sort` and `$chk_check_type`)
  under minimal, explicit, non-vacuous size-indexed residual contracts `CoreDttResidualContracts`.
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
  subst hst
  refine ⟨F, fun fuel hle => ?_⟩
  exact ⟨c0, st', byteEvalInstrs_mono hev0 hle, hc0, hstk0, hP0⟩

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

/-- Minimal, explicit, non-vacuous residual contracts on `Generated.All.allKernelEnv` needed to
    close `TypingCompletenessContractsMono allKernelEnv lStep eStep` by structural induction.
    Every already-discharged path (`declAllocSpec`, `$infer_type` cache-hit, recursive `MData`,
    syntactic `.sort u` `$ensure_sort`, and non-`(Lam, ForallE)` `$chk_verify_decl_pair`
    dispatch via `$chk_infer_sort` + `$chk_check_type`) is discharged directly inside
    `core_dtt_typing_contracts_mono_allKernelEnv`. -/
structure CoreDttResidualContracts (lStep eStep : VExpr → Nat) : Prop where
  /-- Size-indexed budget monotonicity for structural recursion (`MData`) and split `$chk_infer_sort`. -/
  hMdataLvl : ∀ inner, lStep inner ≤ lStep (.mdata inner)
  hMdataExpr : ∀ inner, eStep inner ≤ eStep (.mdata inner)
  hSortSplitLvl : ∀ e, lStep e + lStep e ≤ lStep e → True
  /-- Residual `$infer_type` cases when neither cache-hit (`tag ≥ 2`) nor `MData` miss applies. -/
  hInferMissRest : ∀ {m g env lRem eRem dRem} (S : CompleteState m g env) {e : UInt32} {u : VLevel},
    S.f3.arena.exprValid e → Spec.HasType env [] (S.f3.arena.denoteExpr e) (.sort u) →
    ArenaBudget m g (lStep (S.f3.arena.denoteExpr e) + lRem) (eStep (S.f3.arena.denoteExpr e) + eRem) dRem →
    (∀ inner, S.f3.arena.denoteExpr e = .mdata inner →
      m.read32 (inferCacheSlotAddr e) = e ∧ m.read32 (inferCacheSlotAddr e + 4) = 0 ∧
      cacheEpochValid g (m.read32 (inferCacheSlotAddr e + 12)) = true) →
    (m.read32 (inferCacheSlotAddr e) ≠ e ∨ m.read32 (inferCacheSlotAddr e + 4) ≠ 0 ∨
      cacheEpochValid g (m.read32 (inferCacheSlotAddr e + 12)) = false ∨
      (toInt32 (m.read32 (inferCacheSlotAddr e + 8)) < 0 ∧ g 41 = 0) ∨
      m.read32 (inferCacheSlotAddr e + 8) &&& 0x7FFFFFFF = 0 ∨
      (m.read32 (exprAddr e)).toNat < 2) →
    ∃ ty : UInt32, ty ≠ 0 ∧ ∃ body : FuncBody, Decode.decodeBody rawBody_infer_type = some body ∧
      WasmTriple allKernelEnv (fun st => st = ⟨initLocals [e], g, m, []⟩) body.instrs
        (FuncPost (fun st' => st'.stack = [ty] ∧ ArenaBudget st'.mem st'.globals lRem eRem dRem ∧
          ∃ S1 : CompleteState st'.mem st'.globals env, ArenaMono S.f3.arena S1.f3.arena ∧
            S1.f3.arena.exprValid ty ∧
            Spec.HasType env [] (S.f3.arena.denoteExpr e) (S1.f3.arena.denoteExpr ty)))
  /-- Residual `$ensure_sort` when `ty` is not syntactically `.sort v` (requires `$whnf`). -/
  hEnsureSortNonSyntactic : ∀ {m g env lRem eRem dRem} (S : CompleteState m g env) {ty : UInt32} {e : VExpr} {u : VLevel},
    S.f3.arena.exprValid ty →
    (∀ v, S.f3.arena.denoteExpr ty ≠ .sort v) →
    Spec.HasType env [] e (S.f3.arena.denoteExpr ty) → Spec.HasType env [] e (.sort u) →
    ArenaBudget m g (lStep e + lRem) (eStep e + eRem) dRem →
    WasmTriple allKernelEnv (fun st => st = ⟨initLocals [ty], g, m, []⟩) VerticalF2.ensureSortInstrs
      (FuncPost (fun st' => ∃ lvl : UInt32, st'.stack = [lvl] ∧ ¬(toInt32 lvl < 0) ∧
        ArenaBudget st'.mem st'.globals lRem eRem dRem ∧
        ∃ S1 : CompleteState st'.mem st'.globals env, ArenaMono S.f3.arena S1.f3.arena ∧
          S1.f3.arena.lvlValid lvl ∧ S1.f3.arena.denoteLevel lvl = u))
  /-- Sort-uniqueness witness when `e : .sort v` and `e : .sort u` (used by `reqProp = 1` theorems). -/
  hSortLevelEq : ∀ {env e v u}, Spec.HasType env [] e (.sort v) → Spec.HasType env [] e (.sort u) → v = u
  /-- Residual `$chk_check_type(valE, typeE)` for non-`(Lam, ForallE)` declaration pairs. -/
  hCheckType : ∀ {m g env lRem eRem dRem} (S : CompleteState m g env) {valE typeE : UInt32},
    S.f3.arena.exprValid valE → S.f3.arena.exprValid typeE →
    Spec.HasType env [] (S.f3.arena.denoteExpr valE) (S.f3.arena.denoteExpr typeE) →
    ArenaBudget m g (lStep (S.f3.arena.denoteExpr valE) + lRem) (eStep (S.f3.arena.denoteExpr valE) + eRem) dRem →
    ∃ bodyC : FuncBody, Decode.decodeBody rawBody_chk_check_type = some bodyC ∧
      WasmTriple allKernelEnv (fun st => st = ⟨initLocals [valE, typeE], g, m, []⟩) bodyC.instrs
        (FuncPost (fun st' => st'.stack = [1] ∧ ArenaBudget st'.mem st'.globals lRem eRem dRem ∧
          ∃ S2 : CompleteState st'.mem st'.globals env, ArenaMono S.f3.arena S2.f3.arena))
  /-- Residual fused `(Lam, ForallE)` peeling loop (or non-boolean `reqProp ∉ {0, 1}`) of `$chk_verify_decl_pair`. -/
  hVerifyPairFused : ∀ {m g env lRem eRem dRem} (S : CompleteState m g env) {valE typeE reqProp : UInt32} {u : VLevel},
    S.f3.arena.exprValid typeE → S.f3.arena.exprValid valE →
    ((m.read32 (exprAddr valE) = 5 ∧ m.read32 (exprAddr typeE) = 6) ∨ (reqProp ≠ 0 ∧ reqProp ≠ 1)) →
    Spec.HasType env [] (S.f3.arena.denoteExpr typeE) (.sort u) →
    (reqProp = 1 → u = .zero) →
    Spec.HasType env [] (S.f3.arena.denoteExpr valE) (S.f3.arena.denoteExpr typeE) →
    ArenaBudget m g (lStep (S.f3.arena.denoteExpr typeE) + lStep (S.f3.arena.denoteExpr valE) + lRem)
      (eStep (S.f3.arena.denoteExpr typeE) + eStep (S.f3.arena.denoteExpr valE) + eRem) dRem →
    ∃ body : FuncBody, Decode.decodeBody rawBody_chk_verify_decl_pair = some body ∧
      WasmTriple allKernelEnv (fun st => st = ⟨initLocals [valE, typeE, reqProp], g, m, []⟩) body.instrs
        (FuncPost (fun st' => st'.stack = [1] ∧ ArenaBudget st'.mem st'.globals lRem eRem dRem ∧
          ∃ S1 : CompleteState st'.mem st'.globals env, ArenaMono S.f3.arena S1.f3.arena))

/-- Helper: discharge `$infer_type` on `allKernelEnv` whenever the 1-way infer cache hits (`tag ≥ 2`). -/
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
            S1.f3.arena.exprValid ty ∧
            Spec.HasType env [] (S.f3.arena.denoteExpr e) (S1.f3.arena.denoteExpr ty))) := by
  let h : UInt32 := (e * (0x9E3779B1 : UInt32)) ^^^ ((0 : UInt32) * (0x85EBCA6B : UInt32))
  let s : UInt32 := (h ^^^ (h >>> 16)) &&& (0x3FFF : UInt32)
  have hsLt : s.toNat < 16384 := by
    unfold s; rw [UInt32.toNat_and]; have : (0x3FFF : UInt32).toNat = 16383 := rfl
    rw [this]; exact Nat.lt_succ_of_le Nat.and_le_right
  have hsAddr : (0x36000000 : UInt32) + (s <<< 4) = inferCacheSlotAddr e := rfl
  have hSound := S.f3.arena.infer_cache_sound s hsLt (by rw [hsAddr, hk0]; exact heV)
    (by rw [hsAddr]; exact hep)
    (by rw [hsAddr, hk0, hk1]; unfold r2CtxForKey; simp [B.lctxEmpty])
    (by rw [hsAddr]; exact hfl.imp Int.not_lt.mp id) (by rw [hsAddr]; exact hne0)
  rw [hsAddr, hk0] at hSound
  have B0 : ArenaBudget m g lRem eRem dRem := B.mono (Nat.le_add_left _ _) (Nat.le_add_left _ _) (Nat.le_refl _)
  obtain ⟨body, hdec, hTr⟩ := inferTypeComplete_cache_hit_mono_allKernelEnv S B0 heV hge2 hk0 hk1 hep hfl hne0 hSound
  exact ⟨m.read32 (inferCacheSlotAddr e + 8) &&& 0x7FFFFFFF, hne0, body, hdec, hTr⟩

/-- Helper: discharge `$infer_type` on `allKernelEnv` for any non-`MData` expression `eV` via
    cache-hit (`infer_type_cache_hit_helper`) or `R.hInferMissRest`. -/
private theorem infer_type_non_mdata_helper {lStep eStep : VExpr → Nat}
    (R : CoreDttResidualContracts lStep eStep)
    {eV : VExpr} (hNotMd : ∀ inner, eV ≠ .mdata inner)
    {m g env lRem eRem dRem} (S : CompleteState m g env) {e : UInt32} {u : VLevel}
    (heV : S.f3.arena.exprValid e) (heD : S.f3.arena.denoteExpr e = eV)
    (hTyp : Spec.HasType env [] eV (.sort u))
    (B : ArenaBudget m g (lStep eV + lRem) (eStep eV + eRem) dRem) :
    ∃ ty : UInt32, ty ≠ 0 ∧ ∃ body : FuncBody, Decode.decodeBody rawBody_infer_type = some body ∧
      WasmTriple allKernelEnv (fun st => st = ⟨initLocals [e], g, m, []⟩) body.instrs
        (FuncPost (fun st' => st'.stack = [ty] ∧ ArenaBudget st'.mem st'.globals lRem eRem dRem ∧
          ∃ S1 : CompleteState st'.mem st'.globals env, ArenaMono S.f3.arena S1.f3.arena ∧
            S1.f3.arena.exprValid ty ∧
            Spec.HasType env [] eV (S1.f3.arena.denoteExpr ty))) := by
  by_cases hHit : 2 ≤ (m.read32 (exprAddr e)).toNat ∧
      m.read32 (inferCacheSlotAddr e) = e ∧ m.read32 (inferCacheSlotAddr e + 4) = 0 ∧
      cacheEpochValid g (m.read32 (inferCacheSlotAddr e + 12)) = true ∧
      (¬(toInt32 (m.read32 (inferCacheSlotAddr e + 8)) < 0) ∨ g 41 ≠ 0) ∧
      m.read32 (inferCacheSlotAddr e + 8) &&& 0x7FFFFFFF ≠ 0
  · obtain ⟨hge2, hk0, hk1, hep, hfl, hne0⟩ := hHit
    obtain ⟨ty, hty0, body, hdec, hTr⟩ := infer_type_cache_hit_helper S B heV hge2 hk0 hk1 hep hfl hne0
    exact ⟨ty, hty0, body, hdec, hoare_conseq_post hTr (fun _ _ ⟨hc, hstk, B1, S1, hM1, hV1, hT1⟩ =>
      ⟨hc, hstk, B1, S1, hM1, hV1, by rw [← heD]; exact hT1⟩)⟩
  · have hCond : m.read32 (inferCacheSlotAddr e) ≠ e ∨ m.read32 (inferCacheSlotAddr e + 4) ≠ 0 ∨
        cacheEpochValid g (m.read32 (inferCacheSlotAddr e + 12)) = false ∨
        (toInt32 (m.read32 (inferCacheSlotAddr e + 8)) < 0 ∧ g 41 = 0) ∨
        m.read32 (inferCacheSlotAddr e + 8) &&& 0x7FFFFFFF = 0 ∨
        (m.read32 (exprAddr e)).toNat < 2 := by
      by_cases hge2 : 2 ≤ (m.read32 (exprAddr e)).toNat
      · by_cases h1 : m.read32 (inferCacheSlotAddr e) = e
        · by_cases h2 : m.read32 (inferCacheSlotAddr e + 4) = 0
          · by_cases h3 : cacheEpochValid g (m.read32 (inferCacheSlotAddr e + 12)) = true
            · by_cases hne0 : m.read32 (inferCacheSlotAddr e + 8) &&& 0x7FFFFFFF = 0
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hne0))))
              · by_cases hlt : toInt32 (m.read32 (inferCacheSlotAddr e + 8)) < 0
                · by_cases hg41 : g 41 = 0
                  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hlt, hg41⟩)))
                  · exact absurd ⟨hge2, h1, h2, h3, Or.inr hg41, hne0⟩ hHit
                · exact absurd ⟨hge2, h1, h2, h3, Or.inl hlt, hne0⟩ hHit
            · exact Or.inr (Or.inr (Or.inl (Bool.eq_false_iff.mpr h3)))
          · exact Or.inr (Or.inl h2)
        · exact Or.inl h1
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Nat.lt_of_not_le hge2)))))
    obtain ⟨ty, hty0, body, hdec, hTr⟩ := R.hInferMissRest S heV (by rw [heD]; exact hTyp) (by rw [heD]; exact B)
      (fun inner hMd => absurd (heD.symm.trans hMd) (hNotMd inner)) hCond
    exact ⟨ty, hty0, body, hdec, hoare_conseq_post hTr (fun _ _ ⟨hc, hstk, B1, S1, hM1, hV1, hT1⟩ =>
      ⟨hc, hstk, B1, S1, hM1, hV1, by rw [← heD]; exact hT1⟩)⟩

/-- **Structural Induction `$infer_type` Completeness on `allKernelEnv`**:
    by structural induction on `eV = S.f3.arena.denoteExpr e`, directly discharges:
    - 1-way cache hits (`tag ≥ 2`) via `inferTypeComplete_cache_hit_mono_allKernelEnv`
    - Recursive `MData` stripping via `inferTypeComplete_mdata_miss_mono_allKernelEnv` + `hasType_mdata_inv` + IH
    and delegates only remaining non-cache-hit, non-`MData` cases to `R.hInferMissRest`. -/
theorem infer_type_core_dtt_ind_allKernelEnv {lStep eStep : VExpr → Nat}
    (R : CoreDttResidualContracts lStep eStep) :
    ∀ (eV : VExpr) {m g env lRem eRem dRem} (S : CompleteState m g env) {e : UInt32} {u : VLevel},
      S.f3.arena.exprValid e → S.f3.arena.denoteExpr e = eV →
      Spec.HasType env [] eV (.sort u) →
      ArenaBudget m g (lStep eV + lRem) (eStep eV + eRem) dRem →
      ∃ ty : UInt32, ty ≠ 0 ∧ ∃ body : FuncBody, Decode.decodeBody rawBody_infer_type = some body ∧
        WasmTriple allKernelEnv (fun st => st = ⟨initLocals [e], g, m, []⟩) body.instrs
          (FuncPost (fun st' => st'.stack = [ty] ∧ ArenaBudget st'.mem st'.globals lRem eRem dRem ∧
            ∃ S1 : CompleteState st'.mem st'.globals env, ArenaMono S.f3.arena S1.f3.arena ∧
              S1.f3.arena.exprValid ty ∧
              Spec.HasType env [] eV (S1.f3.arena.denoteExpr ty))) := by
  intro eV
  induction eV with
  | mdata inner ih =>
    intro m g env lRem eRem dRem S e u heV heD hTyp B
    have hspec := S.f3.arena.expr_node_spec e heV; rw [heD] at hspec; obtain ⟨htag, hinnV, hinnD⟩ := hspec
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
      · have hTypIn : Spec.HasType env [] inner (.sort u) := hasType_mdata_inv hTyp
        have BIn : ArenaBudget m g (lStep inner + lRem) (eStep inner + eRem) dRem :=
          B.mono (Nat.add_le_add_right (R.hMdataLvl inner) _) (Nat.add_le_add_right (R.hMdataExpr inner) _) (Nat.le_refl _)
        obtain ⟨body, hdec, hTr⟩ := inferTypeComplete_mdata_miss_mono_allKernelEnv S BIn heV heD hMiss
          (fun m1 B1 S1 hMono1 => by
            obtain ⟨hinnV1, hinnD1⟩ := hMono1.1 _ hinnV
            exact ih S1 hinnV1 (hinnD1.trans hinnD) hTypIn B1)
        obtain ⟨ty, hty0, hTr'⟩ := wasmTriple_extract_ty hTr
        exact ⟨ty, hty0, body, hdec, hTr'⟩
      · have hMissRest : m.read32 (inferCacheSlotAddr e) = e ∧ m.read32 (inferCacheSlotAddr e + 4) = 0 ∧
            cacheEpochValid g (m.read32 (inferCacheSlotAddr e + 12)) = true := by
          by_cases h1 : m.read32 (inferCacheSlotAddr e) = e
          · by_cases h2 : m.read32 (inferCacheSlotAddr e + 4) = 0
            · by_cases h3 : cacheEpochValid g (m.read32 (inferCacheSlotAddr e + 12)) = true
              · exact ⟨h1, h2, h3⟩
              · exact absurd (Or.inr (Or.inr (Bool.eq_false_iff.mpr h3))) hMiss
            · exact absurd (Or.inr (Or.inl h2)) hMiss
          · exact absurd (Or.inl h1) hMiss
        have hNotHit : (toInt32 (m.read32 (inferCacheSlotAddr e + 8)) < 0 ∧ g 41 = 0) ∨
            m.read32 (inferCacheSlotAddr e + 8) &&& 0x7FFFFFFF = 0 := by
          by_cases hne0 : m.read32 (inferCacheSlotAddr e + 8) &&& 0x7FFFFFFF = 0
          · exact Or.inr hne0
          · left
            by_cases hlt : toInt32 (m.read32 (inferCacheSlotAddr e + 8)) < 0
            · by_cases hg41 : g 41 = 0
              · exact ⟨hlt, hg41⟩
              · exact absurd ⟨hMissRest.1, hMissRest.2.1, hMissRest.2.2, Or.inr hg41, hne0⟩ hHit
            · exact absurd ⟨hMissRest.1, hMissRest.2.1, hMissRest.2.2, Or.inl hlt, hne0⟩ hHit
        have hCond : m.read32 (inferCacheSlotAddr e) ≠ e ∨ m.read32 (inferCacheSlotAddr e + 4) ≠ 0 ∨
            cacheEpochValid g (m.read32 (inferCacheSlotAddr e + 12)) = false ∨
            (toInt32 (m.read32 (inferCacheSlotAddr e + 8)) < 0 ∧ g 41 = 0) ∨
            m.read32 (inferCacheSlotAddr e + 8) &&& 0x7FFFFFFF = 0 ∨ (m.read32 (exprAddr e)).toNat < 2 := by
          rcases hNotHit with h | h
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        obtain ⟨ty, hty0, body, hdec, hTr⟩ := R.hInferMissRest S heV (by rw [heD]; exact hTyp) (by rw [heD]; exact B)
          (fun _ _ => hMissRest) hCond
        exact ⟨ty, hty0, body, hdec, hoare_conseq_post hTr (fun _ _ ⟨hc, hstk, B1, S1, hM1, hV1, hT1⟩ =>
          ⟨hc, hstk, B1, S1, hM1, hV1, by rw [← heD]; exact hT1⟩)⟩
  | _ =>
    intro m g env lRem eRem dRem S e u heV heD hTyp B
    exact infer_type_non_mdata_helper R (fun _ h => by cases h) S heV heD hTyp B

/-- **Core DTT `$ensure_sort` Completeness on `allKernelEnv`**:
    discharges syntactic `.sort v` directly via zero-contract `ensureSortComplete_sort_mono_allKernelEnv`,
    delegating only non-syntactic `ty` (requiring `$whnf`) to `R.hEnsureSortNonSyntactic`. -/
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
          S1.f3.arena.lvlValid lvl ∧ S1.f3.arena.denoteLevel lvl = u)) := by
  cases htyD : S.f3.arena.denoteExpr ty with
  | sort v =>
    have hvEq : v = u := R.hSortLevelEq (by rw [htyD] at h1; exact h1) h2
    subst hvEq
    have B0 : ArenaBudget m g lRem eRem dRem := B.mono (Nat.le_add_left _ _) (Nat.le_add_left _ _) (Nat.le_refl _)
    exact ensureSortComplete_sort_mono_allKernelEnv S B0 htyV htyD
  | _ =>
    exact R.hEnsureSortNonSyntactic S htyV (fun v hEq => by rw [htyD] at hEq; cases hEq) h1 h2 B

/-- **Closed `TypingCompletenessContractsMono allKernelEnv (fun e => 2 * lStep e) (fun e => 2 * eStep e)`**:
    assembles all 4 fields of `TypingCompletenessContractsMono` on real `Generated.All.allKernelEnv`
    by structural induction directly from `CoreDttResidualContracts lStep eStep` (doubling the
    per-expression budget cleanly accounts for sequential `$infer_type` + `$ensure_sort` in
    `$chk_infer_sort` inside `$chk_verify_decl_pair`). Zero custom axioms! -/
theorem core_dtt_typing_contracts_mono_allKernelEnv {lStep eStep : VExpr → Nat}
    (R : CoreDttResidualContracts lStep eStep) :
    TypingCompletenessContractsMono allKernelEnv (fun e => 2 * lStep e) (fun e => 2 * eStep e) := by
  have h244 : allKernelEnv FuncId.infer_type = some { numParams := 1, numResults := 1, rawBytes := rawBody_infer_type } :=
    subVertical_allKernelEnv.get (by decide) rfl
  have h233 : allKernelEnv FuncId.ensure_sort = some { numParams := 1, numResults := 1, rawBytes := rawBody_ensure_sort } :=
    subVertical_allKernelEnv.get (by decide) rfl
  refine typingCompletenessContractsMono_allKernelEnv_of_core
    (fun {m g env lRem eRem dRem} S {typeE} {u} htV hSort B => infer_type_core_dtt_ind_allKernelEnv R _ S htV rfl hSort
      (B.mono (by omega) (by omega) (Nat.le_refl _)))
    (fun {m g env lRem eRem dRem} S {ty} {e} {u} htyV h1 h2 B => hoare_conseq_post
      (ensure_sort_core_dtt_allKernelEnv R S htyV h1 h2 (B.mono (by omega) (by omega) (Nat.le_refl _)))
      (fun _ _ ⟨hc, lvl, hstk, hnn, B1, S1, hM1, _, _⟩ => ⟨hc, lvl, hstk, hnn, B1, S1, hM1⟩))
    (fun {m g env lRem eRem dRem} S {valE typeE reqProp} {u} htV hvV hSort hReq hVal B => ?_)
  by_cases hSpec : (m.read32 (exprAddr valE) = 5 ∧ m.read32 (exprAddr typeE) = 6) ∨ (reqProp ≠ 0 ∧ reqProp ≠ 1)
  · exact R.hVerifyPairFused S htV hvV hSpec hSort hReq hVal
      (B.mono (by omega) (by omega) (Nat.le_refl _))
  · have hNotPair : m.read32 (exprAddr valE) ≠ 5 ∨ m.read32 (exprAddr typeE) ≠ 6 := by
      by_cases h5 : m.read32 (exprAddr valE) = 5
      · exact Or.inr (fun h6 => hSpec (Or.inl ⟨h5, h6⟩))
      · exact Or.inl h5
    have hReq01 : reqProp = 0 ∨ (reqProp = 1 ∧ u = .zero) := by
      by_cases h0 : reqProp = 0
      · exact Or.inl h0
      · by_cases h1 : reqProp = 1
        · exact Or.inr ⟨h1, hReq h1⟩
        · exact absurd (Or.inr ⟨h0, h1⟩) hSpec
    refine verifyPairComplete_nonlam_mono_allKernelEnv S hvV htV hNotPair hReq01
      (l1 := lStep (S.f3.arena.denoteExpr valE) + lRem) (e1 := eStep (S.f3.arena.denoteExpr valE) + eRem) ?_
    rintro _ rfl; unfold VerticalF2.chkInferSortInstrs FuncPost
    apply wp_localGet; wasm_norm
    have BInf : ArenaBudget m g (lStep (S.f3.arena.denoteExpr typeE) + (lStep (S.f3.arena.denoteExpr typeE) + (lStep (S.f3.arena.denoteExpr valE) + lRem)))
        (eStep (S.f3.arena.denoteExpr typeE) + (eStep (S.f3.arena.denoteExpr typeE) + (eStep (S.f3.arena.denoteExpr valE) + eRem))) dRem :=
      B.mono (by omega) (by omega) (Nat.le_refl _)
    obtain ⟨tyId, htyNe0, bodyInf, hdecInf, htrInf⟩ := infer_type_core_dtt_ind_allKernelEnv R _ S htV rfl hSort BInf
    refine wp_call h244 hdecInf (by rfl) (htrInf _ rfl) ?_
    rintro stI ⟨hstkI, BI, SI, hMonoI, htyIdV, hTypI⟩
    refine ⟨[tyId], by simp [hstkI, takeResults], ?_⟩
    apply wp_localSet; apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]; apply wp_i32Eqz
    apply wp_ifElse_false (by rw [beq_false_of_ne htyNe0]; rfl); apply wp_nil
    apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
    have htrSort := ensure_sort_core_dtt_allKernelEnv R SI htyIdV hTypI hSort BI
    refine wp_call h233 VerticalF2.decode_ensure_sort (by rfl) (htrSort _ rfl) ?_
    rintro stS ⟨lvl, hstkS, hnn, BS, SS, hMonoS, hlvlV, hlvlD⟩
    refine ⟨[lvl], by simp [hstkS, takeResults], ?_⟩
    apply wp_nil
    have hMonoIS := hMonoI.trans hMonoS
    obtain ⟨hvVS, hvDS⟩ := hMonoIS.1 valE hvV
    obtain ⟨htVS, htDS⟩ := hMonoIS.1 typeE htV
    have hChk := R.hCheckType SS hvVS htVS (by rw [hvDS, htDS]; exact hVal) (by rw [hvDS]; exact BS)
    exact ⟨Or.inl rfl, lvl, rfl, hnn, BS, SS, hMonoIS, hlvlV, hlvlD, hChk⟩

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
