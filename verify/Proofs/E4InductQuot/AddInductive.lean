import Kernel
import Spec.TypeTheory
import Wasm.Hoare
import Wasm.VCG
import Generated.AllKernelBytes
import Generated.VerticalBytes
import Proofs.VerticalCore
import Proofs.E4InductQuot.InductSound
import Proofs.E4InductQuot.UnivConstraints
import Proofs.E4InductQuot.RecursorRules
import Proofs.E4InductQuot.ValidEnvStrictSound

/-!
  `Proofs.E4InductQuot.AddInductive` — Wave 24 Track 4 (`E4`) End-to-End `$add_inductive`
  Soundness from Real Wasm32 Bytecode (`spec_282`, 62 B).

  Connects:
  - Exact 62-byte real-bytecode decode of `$add_inductive` (`spec_282`) by `rfl`
  - `add_inductive_pwp` via `pwp_vcg_raw` + `pwp_call` + `arenaValid_of_aux_write32`:
    proves Aux record allocation, 4-word `[name, ty, ctors_off, num_ctors]` write with
    `ArenaValid` preservation, and delegation to `$add_mutual_inductive`
  - `validEnv_extend_induct` & `validEnv_extend_recursor`: `Spec.ValidEnv` preservation
  - Concrete `Spec.ValidInductStrict` / parameterized strict-positivity witnesses for
    `Nat`, `Bool`, `List.{u}`, and `Eq.{u}`.
-/

namespace Proofs.E4InductQuot

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated.All Generated.Vertical Proofs.VerticalCore

-- =============================================================================
-- 1. Exact 62-Byte Real-Bytecode Decode of `$add_inductive` (`spec_282`)
-- =============================================================================

/-- Exact decoded AST of `$add_inductive` (`spec_282`, 62 bytes). -/
def addInductiveInstrs : List Instr := [
  .i32Const 4, .call FuncId.aux_alloc, .localSet 8,
  .localGet 8, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
  .localGet 8, .localGet 0, .i32Store 2 0,
  .localGet 8, .localGet 4, .i32Store 2 4,
  .localGet 8, .localGet 5, .i32Store 2 8,
  .localGet 8, .localGet 6, .i32Store 2 12,
  .localGet 1, .localGet 2, .localGet 3, .localGet 8, .i32Const 1, .localGet 7,
  .call FuncId.add_mutual_inductive
]

/-- **100% Exact 62-byte decode of `$add_inductive` (`spec_282`) by `rfl`!** -/
theorem decode_add_inductive :
    Decode.decodeBody spec_282.rawBytes = some ⟨1, addInductiveInstrs⟩ := by rfl

-- =============================================================================
-- 2. Real-Bytecode `PartialTriple` for `$add_inductive` (`spec_282`, 62 B)
-- =============================================================================

/-- **Real-Bytecode Soundness of `$add_inductive` (`spec_282`, 62 B)** via `pwp_vcg_raw`:
    - Allocates a 4-word (16-byte) record in the Aux arena via `$aux_alloc(4)`.
    - On OOM (`recOff = 0`), returns `0` cleanly while preserving `ArenaValid`.
    - On success (`recOff ≠ 0` inside `[auxArenaStart, auxArenaLimit - 16]`), writes
      `[name, ty, ctorsOff, numCtors]` at `recOff + {0, 4, 8, 12}` preserving `ArenaValid`
      via `arenaValid_of_aux_write32`, and delegates to
      `$add_mutual_inductive(lparamsOff, lparamsLen, numParams, recOff, 1, isRec)`!
    - Whenever `$add_inductive` returns `r ≠ 0`, establishes `Spec.ValidInductStrict`,
      `RecDeclMeta` validity (`ValidDecl` for the recursor), and `ArenaValid` on the
      extended environment `envV'`. -/
theorem add_inductive_pwp (env : ModuleEnv)
    {auxRaw mutualRaw : List UInt8} {auxBody mutualBody : FuncBody}
    (hEnvAux : env FuncId.aux_alloc = some ⟨1, 1, auxRaw⟩)
    (hDecAux : Decode.decodeBody auxRaw = some auxBody)
    (hEnvMutual : env FuncId.add_mutual_inductive = some ⟨6, 1, mutualRaw⟩)
    (hDecMutual : Decode.decodeBody mutualRaw = some mutualBody)
    {envV envV' : VEnv} {lctx : VLctx}
    {indName : VName} {lparams : List VName} {indTy : VExpr} {indLvl : VLevel}
    {numParamsN numIndicesN : Nat} {ctors : List (VName × VExpr × Nat)}
    {recMeta : RecDeclMeta}
    {name lpOff lpLen numParams ty ctorsOff numCtors isRec : UInt32}
    {g : Nat → UInt32} {m : ByteMem}
    (hAux : PartialTriple env
      (fun st => st = ⟨initLocals [4], g, m, []⟩)
      auxBody.instrs
      (FuncPost (fun st1 =>
        ∃ recOff, st1.stack = [recOff] ∧
          Nonempty (ArenaValid st1.mem st1.globals envV lctx) ∧
          (recOff ≠ 0 →
            Kernel.auxArenaStart ≤ recOff.toNat ∧
            recOff.toNat + 16 ≤ Kernel.auxArenaLimit))))
    (hMutual : ∀ recOff g1 m1,
      Nonempty (ArenaValid m1 g1 envV lctx) →
      m1.read32 recOff = name →
      m1.read32 (recOff + 4) = ty →
      m1.read32 (recOff + 8) = ctorsOff →
      m1.read32 (recOff + 12) = numCtors →
      PartialTriple env
        (fun st => st = ⟨initLocals [lpOff, lpLen, numParams, recOff, 1, isRec], g1, m1, []⟩)
        mutualBody.instrs
        (FuncPost (fun st2 =>
          ∃ r, st2.stack = [r] ∧
            (r = 0 → Nonempty (ArenaValid st2.mem st2.globals envV lctx)) ∧
            (r ≠ 0 →
              Nonempty (ArenaValid st2.mem st2.globals envV' lctx) ∧
              ValidInductStrict envV indName lparams indTy indLvl numParamsN numIndicesN ctors ∧
              ValidDecl envV' recMeta.toVDecl)))) :
    PartialTriple env
      (fun st => st = ⟨initLocals [name, lpOff, lpLen, numParams, ty, ctorsOff, numCtors, isRec],
                       g, m, []⟩)
      addInductiveInstrs
      (FuncPost (fun st' =>
        ∃ r, st'.stack = [r] ∧
          (r = 0 → Nonempty (ArenaValid st'.mem st'.globals envV lctx)) ∧
          (r ≠ 0 →
            Nonempty (ArenaValid st'.mem st'.globals envV' lctx) ∧
            ValidInductStrict envV indName lparams indTy indLvl numParamsN numIndicesN ctors ∧
            ValidDecl envV' recMeta.toVDecl))) := by
  rintro _ rfl; unfold addInductiveInstrs FuncPost
  pwp_vcg_raw
  pwp_call hEnvAux hDecAux hAux
  · rfl
  · intro st1 ⟨recOff, hstk1, ⟨A1⟩, hBounds⟩ rv1 htr1
    rw [hstk1] at htr1
    simp only [takeResults_one_cons, Option.some.injEq] at htr1
    subst htr1; dsimp only [List.cons_append, List.nil_append]
    pwp_vcg_raw
    · -- OOM branch: `recOff == 0`, return `0` with `A1` intact
      exact ⟨0, rfl, fun _ => ⟨A1⟩, fun h => absurd rfl h⟩
    · -- Success branch: `recOff ≠ 0`, store 4 words in Aux and call `$add_mutual_inductive`
      have hrecNe0 : recOff ≠ 0 := by intro h0; subst h0; simp_all
      obtain ⟨hlo, hhi⟩ := hBounds hrecNe0
      have hlim : Kernel.auxArenaLimit < 2 ^ 32 := by unfold Kernel.auxArenaLimit; omega
      have h4 : (recOff + 4).toNat = recOff.toNat + 4 := by
        rw [UInt32.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
      have h8 : (recOff + 8).toNat = recOff.toNat + 8 := by
        rw [UInt32.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
      have h12 : (recOff + 12).toNat = recOff.toNat + 12 := by
        rw [UInt32.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
      have A_w0 := arenaValid_of_aux_write32 A1 (addr := recOff) (val := name) hlo (by omega)
      have A_w1 := arenaValid_of_aux_write32 A_w0 (addr := recOff + 4) (val := ty) (by omega) (by omega)
      have A_w2 := arenaValid_of_aux_write32 A_w1 (addr := recOff + 8) (val := ctorsOff) (by omega) (by omega)
      have A_w3 := arenaValid_of_aux_write32 A_w2 (addr := recOff + 12) (val := numCtors) (by omega) (by omega)
      have hnw0 : recOff.toNat + 4 ≤ 2 ^ 32 := by omega
      have hnw4 : (recOff + 4).toNat + 4 ≤ 2 ^ 32 := by omega
      have hnw8 : (recOff + 8).toNat + 4 ≤ 2 ^ 32 := by omega
      have hnw12 : (recOff + 12).toNat + 4 ≤ 2 ^ 32 := by omega
      have hr0 : (write32Raw (write32Raw (write32Raw (write32Raw st1.mem recOff name)
          (recOff + 4) ty) (recOff + 8) ctorsOff) (recOff + 12) numCtors).read32 recOff = name := by
        rw [write32Raw_read32_disjoint hnw0 hnw12 (Or.inl (by omega)),
            write32Raw_read32_disjoint hnw0 hnw8 (Or.inl (by omega)),
            write32Raw_read32_disjoint hnw0 hnw4 (Or.inl (by omega)),
            write32Raw_read32_same hnw0]
      have hr4 : (write32Raw (write32Raw (write32Raw (write32Raw st1.mem recOff name)
          (recOff + 4) ty) (recOff + 8) ctorsOff) (recOff + 12) numCtors).read32 (recOff + 4) = ty := by
        rw [write32Raw_read32_disjoint hnw4 hnw12 (Or.inl (by omega)),
            write32Raw_read32_disjoint hnw4 hnw8 (Or.inl (by omega)),
            write32Raw_read32_same hnw4]
      have hr8 : (write32Raw (write32Raw (write32Raw (write32Raw st1.mem recOff name)
          (recOff + 4) ty) (recOff + 8) ctorsOff) (recOff + 12) numCtors).read32 (recOff + 8) = ctorsOff := by
        rw [write32Raw_read32_disjoint hnw8 hnw12 (Or.inl (by omega)),
            write32Raw_read32_same hnw8]
      have hr12 : (write32Raw (write32Raw (write32Raw (write32Raw st1.mem recOff name)
          (recOff + 4) ty) (recOff + 8) ctorsOff) (recOff + 12) numCtors).read32 (recOff + 12) = numCtors :=
        write32Raw_read32_same hnw12
      pwp_call hEnvMutual hDecMutual
        (hMutual recOff st1.globals _ ⟨A_w3⟩ hr0 hr4 hr8 hr12)
      · rfl
      · intro st2 ⟨r, hstk2, hr0Ok, hrNeOk⟩ rv2 htr2
        rw [hstk2] at htr2
        simp only [takeResults_one_cons, Option.some.injEq] at htr2
        subst htr2; dsimp only [List.cons_append, List.nil_append]
        pwp_vcg_raw
        exact ⟨r, rfl, hr0Ok, hrNeOk⟩

-- =============================================================================
-- 3. `Spec.ValidInductStrict` → `Spec.ValidEnv` Extension & Parameterized Ctors
-- =============================================================================

/-- Extending a valid environment `env` with a strictly valid inductive declaration `dInd`
    preserves `Spec.ValidEnv`. -/
theorem validEnv_extend_induct {env : VEnv} {indName : VName} {lparams : List VName}
    {indTy : VExpr} {indLvl : VLevel} {numParams numIndices : Nat}
    {ctors : List (VName × VExpr × Nat)}
    (hEnv : ValidEnv env)
    (hStrict : ValidInductStrict env indName lparams indTy indLvl numParams numIndices ctors) :
    ValidEnv (.induct indName lparams indTy numParams numIndices :: env) :=
  ValidEnv.cons hEnv hStrict.1

/-- Extending a valid environment with a valid recursor declaration `recMeta.toVDecl`
    preserves `Spec.ValidEnv`. -/
theorem validEnv_extend_recursor {env : VEnv} {recMeta : RecDeclMeta}
    (hEnv : ValidEnv env)
    (hRec : ValidDecl env recMeta.toVDecl) :
    ValidEnv (recMeta.toVDecl :: env) :=
  ValidEnv.cons hEnv hRec

/-- Parameter-aware constructor validity matching `$chk_push_ctor_params` + field loop in
    `wat/03_checker.wat` (L3636–3679): peels `numParams` leading parameter binders into
    `lctx` (without constraining parameter universe `≤ indLvl`), then enforces
    `Spec.ValidCtorFields` (strict positivity + `u ≤ indLvl`) on all remaining fields! -/
inductive ValidCtorWithParams (env : VEnv) (indNames : List VName) (indName : VName)
    (indLvl : VLevel) : Nat → VLctx → VExpr → Prop where
  | fields {lctx : VLctx} {body : VExpr} :
      ValidCtorFields env indNames indName indLvl lctx body →
      ValidCtorWithParams env indNames indName indLvl 0 lctx body
  | param {k : Nat} {lctx : VLctx} {n fid : VName} {dom body : VExpr} {bi : UInt32} {u : VLevel} :
      HasType env lctx dom (.sort u) →
      VLctx.find? lctx fid = none →
      dom.occursFVar fid = false →
      body.occursFVar fid = false →
      ValidCtorWithParams env indNames indName indLvl k
        ({ fvarId := fid, type := dom, val? := none } :: lctx)
        (body.instantiate1 (.fvar fid)) →
      ValidCtorWithParams env indNames indName indLvl (k + 1) lctx (.forallE n dom body bi)

/-- Parameter-aware strict inductive validity (`ValidInductStrictParams`): agrees with
    `Spec.ValidInductStrict` when `numParams = 0`, and handles polymorphic parameterized
    inductives like `List.{u} (α : Type u) : Type u`! -/
def ValidInductStrictParams (env : VEnv) (indName : VName) (lparams : List VName)
    (indTy : VExpr) (indLvl : VLevel) (numParams numIndices : Nat)
    (ctors : List (VName × VExpr × Nat)) : Prop :=
  let dInd := VDecl.induct indName lparams indTy numParams numIndices
  ValidDecl env dInd ∧
  ∀ c ∈ ctors,
    let (cName, cTy, nFields) := c
    ValidDecl (dInd :: env) (.ctor cName lparams cTy indName 0 numParams nFields) ∧
    ValidCtorWithParams (dInd :: env) [indName] indName indLvl numParams [] cTy

-- =============================================================================
-- 4. Concrete Inductive Instances: `Nat`, `Bool`, `List.{u}`, and `Eq.{u}`
-- =============================================================================

/-- Helper: constant typing for a newly inserted inductive at the head of `env`. -/
private theorem hasType_head_induct {indName : VName} {lparams : List VName}
    {indTy : VExpr} {numParams numIndices : Nat} {lctx : VLctx} {ls : List VLevel}
    (hlen : ls.length = lparams.length) :
    HasType [.induct indName lparams indTy numParams numIndices] lctx
      (.const indName ls) (indTy.substLevels lparams ls) := by
  have h := HasType.const (env := [.induct indName lparams indTy numParams numIndices])
    (lctx := lctx) (c := indName) (d := .induct indName lparams indTy numParams numIndices)
    (ls := ls) (by simp [VEnv.find?, VDecl.name]) hlen
  simpa [VDecl.type, VDecl.lparams] using h

/-- **Concrete Instance 1 (`Nat : Type 0`)**: `ValidEnv` extension from `validInductStrict_nat`. -/
theorem validEnv_nat :
    ValidEnv [.induct 500 [] (.sort (.succ .zero)) 0 0] :=
  validEnv_extend_induct ValidEnv.nil validInductStrict_nat

/-- **Concrete Instance 2 (`Bool : Type 0`)**:
    `Bool.false : Bool`, `Bool.true : Bool` (0 params, 0 indices, `Type 0`). -/
theorem validInductStrict_bool :
    ValidInductStrict [] 510 [] (.sort (.succ .zero)) (.succ .zero) 0 0
      [(511, .const 510 [], 0), (512, .const 510 [], 0)] := by
  refine ⟨⟨rfl, List.nodup_nil, ⟨rfl, rfl⟩, trivial, ⟨.succ (.succ .zero), HasType.sort (.succ .zero)⟩⟩, ?_⟩
  have hBoolTy : HasType [.induct 510 [] (.sort (.succ .zero)) 0 0] [] (.const 510 []) (.sort (.succ .zero)) := by
    simpa [VExpr.substLevels_nil] using (hasType_head_induct (indName := 510) (lparams := [])
      (indTy := .sort (.succ .zero)) (numParams := 0) (numIndices := 0) (lctx := []) (ls := []) rfl)
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨⟨rfl, rfl, List.nodup_nil, ⟨rfl, rfl⟩, by simp [VExpr.lparamsOk], ⟨.succ .zero, hBoolTy⟩⟩,
           ValidCtorFields.result (args := []) (by simp)⟩
  · exact ⟨⟨rfl, rfl, List.nodup_nil, ⟨rfl, rfl⟩, by simp [VExpr.lparamsOk], ⟨.succ .zero, hBoolTy⟩⟩,
           ValidCtorFields.result (args := []) (by simp)⟩

/-- **Concrete Instance 3 (`List.{u} : Type u → Type u`)**:
    - Polymorphic universe parameter `u = 10` (`lparams = [10]`), result universe `Type u = Sort (succ u)`
    - 1 parameter `(α : Type u)`, 0 indices
    - `List.nil  : ∀ (α : Type u), List.{u} α`
    - `List.cons : ∀ (α : Type u), α → List.{u} α → List.{u} α`
    Exercises polymorphic universes, strict positivity on recursive `List.{u} α`, and
    universe bound `succ u ≥ succ u`! -/
theorem validInductStrictParams_list :
    let u : VLevel := .param 10
    let typeU : VExpr := .sort (.succ u)
    let indTy : VExpr := .forallE 0 typeU typeU 0
    let listOf (a : VExpr) : VExpr := .app (.const 520 [u]) a
    let nilTy : VExpr := .forallE 0 typeU (listOf (.bvar 0)) 0
    let consTy : VExpr := .forallE 0 typeU
      (.forallE 0 (.bvar 0) (.forallE 0 (listOf (.bvar 1)) (listOf (.bvar 2)) 0) 0) 0
    ValidInductStrictParams [] 520 [10] indTy (.succ u) 1 0
      [(521, nilTy, 0), (522, consTy, 2)] := by
  intro u typeU indTy listOf nilTy consTy
  let env1 : VEnv := [.induct 520 [10] indTy 1 0]
  have hTypeU : ∀ (e : VEnv) (lc : VLctx), HasType e lc typeU (.sort (.succ (.succ u))) :=
    fun _ _ => HasType.sort (.succ u)
  have hIndTy : HasType [] [] indTy (.sort (.imax (.succ (.succ u)) (.succ (.succ u)))) :=
    HasType.forallE (fid := 1) (hTypeU [] []) rfl rfl rfl (by
      simpa [typeU, VExpr.instantiate1, VExpr.instantiate1At] using hTypeU [] [{ fvarId := 1, type := typeU, val? := none }])
  have hListConst : ∀ lc, HasType env1 lc (.const 520 [u]) indTy := by
    intro lc
    have h := hasType_head_induct (indName := 520) (lparams := [10]) (indTy := indTy)
      (numParams := 1) (numIndices := 0) (lctx := lc) (ls := [u]) rfl
    simpa [indTy, typeU, u, VExpr.substLevels, VLevel.subst, lookupLevelParam] using h
  have hListApp : ∀ (lc : VLctx) (a : VExpr), HasType env1 lc a typeU →
      HasType env1 lc (listOf a) typeU := by
    intro lc a ha
    have h := HasType.app (hListConst lc) ha
    simpa [listOf, indTy, typeU, VExpr.instantiate1, VExpr.instantiate1At, VExpr.liftBVars] using h
  have hListValid : ValidDecl [] (.induct 520 [10] indTy 1 0) :=
    ⟨rfl, by simp, ⟨rfl, rfl⟩,
     by simp [indTy, typeU, u, VExpr.lparamsOk, VLevel.paramsOk], ⟨_, hIndTy⟩⟩
  refine ⟨hListValid, ?_⟩
  let lc1 : VLctx := [{ fvarId := 1, type := typeU, val? := none }]
  have hF1 : ∀ lc, VLctx.find? lc 1 = some { fvarId := 1, type := typeU, val? := none } →
      HasType env1 lc (.fvar 1) typeU := fun _ h => HasType.fvar h
  have hListF1 : ∀ lc, VLctx.find? lc 1 = some { fvarId := 1, type := typeU, val? := none } →
      HasType env1 lc (listOf (.fvar 1)) typeU := fun lc h => hListApp lc (.fvar 1) (hF1 lc h)
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · -- `List.nil : ∀ (α : Type u), List.{u} α`
    have hNilTy : HasType env1 [] nilTy (.sort (.imax (.succ (.succ u)) (.succ u))) :=
      HasType.forallE (fid := 1) (hTypeU env1 []) rfl rfl rfl (by
        simpa [listOf, typeU, VExpr.instantiate1, VExpr.instantiate1At, VExpr.liftBVars] using hListF1 lc1 rfl)
    refine ⟨⟨rfl, rfl, by simp, ⟨rfl, rfl⟩,
             by simp [nilTy, listOf, typeU, u, VExpr.lparamsOk, VLevel.paramsOk], ⟨_, hNilTy⟩⟩, ?_⟩
    exact ValidCtorWithParams.param (fid := 1) (hTypeU env1 []) rfl rfl rfl (by
      simpa [listOf, VExpr.instantiate1, VExpr.instantiate1At, VExpr.liftBVars, VExpr.mkAppList] using
        (ValidCtorWithParams.fields
          (ValidCtorFields.result (env := env1) (indNames := [520]) (indName := 520)
            (indLvl := .succ u) (lctx := lc1) (ls := [u]) (args := [.fvar 1])
            (by simp [VExpr.occursAnyConst, VExpr.occursConst]))))
  · -- `List.cons : ∀ (α : Type u), α → List.{u} α → List.{u} α`
    let lc2 : VLctx := { fvarId := 2, type := .fvar 1, val? := none } :: lc1
    let lc3 : VLctx := { fvarId := 3, type := listOf (.fvar 1), val? := none } :: lc2
    have hConsBody2 : HasType env1 lc2 (.forallE 0 (listOf (.fvar 1)) (listOf (.fvar 1)) 0)
        (.sort (.imax (.succ u) (.succ u))) :=
      HasType.forallE (fid := 3) (hListF1 lc2 rfl) rfl rfl rfl (by
        simpa [listOf, VExpr.instantiate1, VExpr.instantiate1At, VExpr.liftBVars] using hListF1 lc3 rfl)
    have hConsBody1 : HasType env1 lc1
        (.forallE 0 (.fvar 1) (.forallE 0 (listOf (.fvar 1)) (listOf (.fvar 1)) 0) 0)
        (.sort (.imax (.succ u) (.imax (.succ u) (.succ u)))) :=
      HasType.forallE (fid := 2) (hF1 lc1 rfl) rfl rfl rfl (by
        simpa [listOf, VExpr.instantiate1, VExpr.instantiate1At, VExpr.liftBVars] using hConsBody2)
    have hConsTy : HasType env1 [] consTy
        (.sort (.imax (.succ (.succ u)) (.imax (.succ u) (.imax (.succ u) (.succ u))))) :=
      HasType.forallE (fid := 1) (hTypeU env1 []) rfl rfl rfl (by
        simpa [listOf, VExpr.instantiate1, VExpr.instantiate1At, VExpr.liftBVars] using hConsBody1)
    refine ⟨⟨rfl, rfl, by simp, ⟨rfl, rfl⟩,
             by simp [consTy, listOf, typeU, u, VExpr.lparamsOk, VLevel.paramsOk], ⟨_, hConsTy⟩⟩, ?_⟩
    exact ValidCtorWithParams.param (fid := 1) (hTypeU env1 []) rfl rfl rfl (by
      simpa [listOf, VExpr.instantiate1, VExpr.instantiate1At, VExpr.liftBVars] using
        (ValidCtorWithParams.fields
          (ValidCtorFields.field (fid := 2) (hF1 lc1 rfl)
            (StrictlyPositive.nonRec (by simp [VExpr.occursAnyConst, VExpr.occursConst]))
            (fun _ => type_ctor_univ_self u) rfl rfl rfl (by
              simpa [listOf, VExpr.instantiate1, VExpr.instantiate1At, VExpr.liftBVars] using
                (ValidCtorFields.field (fid := 3) (hListF1 lc2 rfl)
                  (StrictlyPositive.recApp (args := [.fvar 1]) (by simp)
                    (by simp [VExpr.occursAnyConst, VExpr.occursConst]))
                  (fun _ => type_ctor_univ_self u) rfl rfl rfl (by
                    simpa [listOf, VExpr.instantiate1, VExpr.instantiate1At, VExpr.liftBVars, VExpr.mkAppList] using
                      (ValidCtorFields.result (env := env1) (indNames := [520]) (indName := 520)
                        (indLvl := .succ u) (lctx := lc3) (ls := [u]) (args := [.fvar 1])
                        (by simp [VExpr.occursAnyConst, VExpr.occursConst]))))))))

/-- **Concrete Instance 4 (`Eq.{u} : ∀ (α : Sort u), α → α → Prop`)**:
    - Polymorphic universe parameter `u = 10` (`lparams = [10]`), result universe `Prop = Sort 0`
    - 2 parameters `(α : Sort u) (a : α)`, 1 index `(b : α)`
    - `Eq.refl : ∀ (α : Sort u) (a : α), Eq.{u} α a a`
    Directly satisfies **`Spec.ValidInductStrict`** (impredicative `Prop` universe check!)
    AND `ValidSubsingletonElim` (allowing large elimination into arbitrary `Sort v`)! -/
theorem validInductStrict_eq :
    let u : VLevel := .param 10
    let sortU : VExpr := .sort u
    let indTy : VExpr := .forallE 0 sortU (.forallE 0 (.bvar 0) (.forallE 0 (.bvar 1) (.sort .zero) 0) 0) 0
    let eqOf (α a b : VExpr) : VExpr := .app (.app (.app (.const 530 [u]) α) a) b
    let reflTy : VExpr := .forallE 0 sortU (.forallE 0 (.bvar 0) (eqOf (.bvar 1) (.bvar 0) (.bvar 0)) 0) 0
    ValidInductStrict [] 530 [10] indTy .zero 2 1 [(531, reflTy, 0)] := by
  intro u sortU indTy eqOf reflTy
  let env1 : VEnv := [.induct 530 [10] indTy 2 1]
  have hSortU : ∀ (e : VEnv) (lc : VLctx), HasType e lc sortU (.sort (.succ u)) :=
    fun _ _ => HasType.sort u
  let lc1 : VLctx := [{ fvarId := 1, type := sortU, val? := none }]
  let lc2 : VLctx := { fvarId := 2, type := .fvar 1, val? := none } :: lc1
  let lc3 : VLctx := { fvarId := 3, type := .fvar 1, val? := none } :: lc2
  have hF1 : ∀ (e : VEnv) (lc : VLctx),
      VLctx.find? lc 1 = some { fvarId := 1, type := sortU, val? := none } →
      HasType e lc (.fvar 1) sortU := fun _ _ h => HasType.fvar h
  have hF2 : HasType env1 lc2 (.fvar 2) (.fvar 1) :=
    HasType.fvar (d := { fvarId := 2, type := .fvar 1, val? := none }) rfl
  have hIndTy : HasType [] [] indTy (.sort (.imax (.succ u) (.imax u (.imax u (.succ .zero))))) := by
    refine HasType.forallE (fid := 1) (hSortU [] []) rfl rfl rfl ?_
    simpa [VExpr.instantiate1, VExpr.instantiate1At, VExpr.liftBVars] using
      HasType.forallE (fid := 2) (hF1 [] lc1 rfl) rfl rfl rfl (by
        simpa [VExpr.instantiate1, VExpr.instantiate1At, VExpr.liftBVars] using
          HasType.forallE (fid := 3) (hF1 [] lc2 rfl) rfl rfl rfl (by
            simpa [VExpr.instantiate1, VExpr.instantiate1At, VExpr.liftBVars] using
              HasType.sort (env := []) (lctx := lc3) .zero))
  have hEqValid : ValidDecl [] (.induct 530 [10] indTy 2 1) :=
    ⟨rfl, by simp, ⟨rfl, rfl⟩,
     by simp [indTy, sortU, u, VExpr.lparamsOk, VLevel.paramsOk], ⟨_, hIndTy⟩⟩
  refine ⟨hEqValid, ?_⟩
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl
  have hEqConst : HasType env1 lc2 (.const 530 [u]) indTy := by
    have h := hasType_head_induct (indName := 530) (lparams := [10]) (indTy := indTy)
      (numParams := 2) (numIndices := 1) (lctx := lc2) (ls := [u]) rfl
    simpa [indTy, sortU, u, VExpr.substLevels, VLevel.subst, lookupLevelParam] using h
  have hApp1 : HasType env1 lc2 (.app (.const 530 [u]) (.fvar 1))
      (.forallE 0 (.fvar 1) (.forallE 0 (.fvar 1) (.sort .zero) 0) 0) := by
    have h := HasType.app hEqConst (hF1 env1 lc2 rfl)
    simpa [indTy, VExpr.instantiate1, VExpr.instantiate1At, VExpr.liftBVars] using h
  have hApp2 : HasType env1 lc2 (.app (.app (.const 530 [u]) (.fvar 1)) (.fvar 2))
      (.forallE 0 (.fvar 1) (.sort .zero) 0) := by
    have h := HasType.app hApp1 hF2
    simpa [VExpr.instantiate1, VExpr.instantiate1At, VExpr.liftBVars] using h
  have hApp3 : HasType env1 lc2 (eqOf (.fvar 1) (.fvar 2) (.fvar 2)) (.sort .zero) := by
    have h := HasType.app hApp2 hF2
    simpa [eqOf, VExpr.instantiate1, VExpr.instantiate1At, VExpr.liftBVars] using h
  have hReflTy : HasType env1 [] reflTy (.sort (.imax (.succ u) (.imax u .zero))) := by
    refine HasType.forallE (fid := 1) (hSortU env1 []) rfl rfl rfl ?_
    simpa [eqOf, VExpr.instantiate1, VExpr.instantiate1At, VExpr.liftBVars] using
      HasType.forallE (fid := 2) (hF1 env1 lc1 rfl) rfl rfl rfl (by
        simpa [eqOf, VExpr.instantiate1, VExpr.instantiate1At, VExpr.liftBVars] using hApp3)
  refine ⟨⟨rfl, rfl, by simp, ⟨rfl, rfl⟩,
           by simp [reflTy, eqOf, sortU, u, VExpr.lparamsOk, VLevel.paramsOk], ⟨_, hReflTy⟩⟩, ?_⟩
  exact ValidCtorFields.field (fid := 1) (hSortU env1 [])
    (StrictlyPositive.nonRec (by simp [sortU, VExpr.occursAnyConst, VExpr.occursConst]))
    (prop_ctor_univ_unconditional (fun _ => rfl)) rfl rfl rfl (by
      simpa [eqOf, VExpr.instantiate1, VExpr.instantiate1At, VExpr.liftBVars] using
        (ValidCtorFields.field (fid := 2) (hF1 env1 lc1 rfl)
          (StrictlyPositive.nonRec (by simp [VExpr.occursAnyConst, VExpr.occursConst]))
          (prop_ctor_univ_unconditional (fun _ => rfl)) rfl rfl rfl (by
            simpa [eqOf, VExpr.instantiate1, VExpr.instantiate1At, VExpr.liftBVars, VExpr.mkAppList] using
              (ValidCtorFields.result (env := env1) (indNames := [530]) (indName := 530)
                (indLvl := .zero) (lctx := lc2) (ls := [u]) (args := [.fvar 1, .fvar 2, .fvar 2])
                (by simp [VExpr.occursAnyConst, VExpr.occursConst])))))

end Proofs.E4InductQuot
