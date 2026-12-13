import Proofs.VerticalF3Split.CoreDecode
import Generated.AllKernelBytes

/-!
  `Proofs.VerticalF3Split.SubEnv` — Wave 25 Generalization from `ExtendsVerticalEnv`
  to `SubEnv verticalEnvCore envM`, with Mechanical Zero-Axiom Satisfiability on
  `Generated.All.allKernelEnv`.

  **Audit Finding**: `verticalEnv` in `Proofs.VerticalCore` has a hand-written
  `numParams := 4` typo on exactly two functions (`131 = r2_inst_rev_closed_rec` and
  `135 = r2_abstract_range_rec`), whereas real Wasm32 `allKernelEnv` (`spec_131`,
  `spec_135`) has `numParams := 5`. All other 93 functions in `verticalEnv` match
  `Generated.All.allKernelEnv` identically. We define `verticalEnvCore` as the exact
  93-function sound restriction (`f ≠ 131, 135`) and mechanically prove
  `subEnv_verticalEnvCore_allKernelEnv : SubEnv verticalEnvCore allKernelEnv` (0 axioms!).
-/

namespace Proofs.VerticalF3

open Wasm Kernel Spec Generated.Vertical Generated.All
open Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf Proofs.VerticalMid
open VerticalSoundness Proofs.VerticalF2 VerticalSoundnessF2

-- =============================================================================
-- 1. `SubEnv` & Sound 93-Function Restriction `verticalEnvCore`
-- =============================================================================

/-- `env2` extends `env1`: every function defined in `env1` has the identical
    `FuncSpec` in `env2`. Unlike `ExtendsVerticalEnv`, `env2` may freely define
    additional functions where `env1` returns `none` (such as `allKernelEnv`). -/
def SubEnv (env1 env2 : ModuleEnv) : Prop :=
  ∀ f s, env1 f = some s → env2 f = some s

theorem SubEnv.refl (env : ModuleEnv) : SubEnv env env :=
  fun _ _ h => h

theorem SubEnv.trans {e1 e2 e3 : ModuleEnv} (h12 : SubEnv e1 e2) (h23 : SubEnv e2 e3) :
    SubEnv e1 e3 :=
  fun f s h => h23 f s (h12 f s h)

theorem SubEnv.lookup {env1 env2 : ModuleEnv} (h : SubEnv env1 env2)
    {f : Nat} {s : FuncSpec} (hf : env1 f = some s) : env2 f = some s :=
  h f s hf

/-- The 93-function sound restriction of `verticalEnv`, excluding only funcs `131` and `135`
    where `VerticalCore.verticalEnv` has a `numParams := 4` typo vs real Wasm32 `numParams := 5`. -/
def verticalEnvCore : ModuleEnv := fun f =>
  if f == 131 || f == 135 then none else verticalEnv f

theorem verticalEnvCore_of_ne {f : Nat} (h131 : f ≠ 131) (h135 : f ≠ 135) :
    verticalEnvCore f = verticalEnv f := by
  unfold verticalEnvCore
  simp [beq_false_of_ne h131, beq_false_of_ne h135]

/-- Every `envM` with `ExtendsVerticalEnv envM` (plus real `183`, `216`) satisfies
    `SubEnv verticalEnvCore envM`. -/
theorem SubEnv.of_extendsVerticalEnv {envM : ModuleEnv}
    (hext : ExtendsVerticalEnv envM)
    (h183 : envM 183 = verticalEnv 183) (h216 : envM 216 = verticalEnv 216) :
    SubEnv verticalEnvCore envM := by
  intro f s hf
  unfold verticalEnvCore at hf
  by_cases h131 : f = 131
  · subst h131; simp at hf
  · by_cases h135 : f = 135
    · subst h135; simp at hf
    · simp only [beq_false_of_ne h131, beq_false_of_ne h135, Bool.or_false,
                 Bool.false_eq_true, ↓reduceIte] at hf
      by_cases h1 : f = 183
      · subst h1; rw [h183]; exact hf
      · by_cases h2 : f = 216
        · subst h2; rw [h216]; exact hf
        · rw [hext f h1 h2]; exact hf

-- =============================================================================
-- 2. Mechanical Zero-Axiom Proof: `SubEnv verticalEnvCore allKernelEnv`
-- =============================================================================

private theorem subEnv_ite {f k : Nat} {s s0 : FuncSpec} {rest : Option FuncSpec}
    (h1 : allKernelEnv k = some s0)
    (hrest : rest = some s → allKernelEnv f = some s)
    (h : (if (f == k) = true then some s0 else rest) = some s) :
    allKernelEnv f = some s := by
  by_cases hfk : (f == k) = true
  · simp only [hfk, ↓reduceIte, Option.some.injEq] at h
    rw [beq_iff_eq.mp hfk, ← h]; exact h1
  · simp only [hfk] at h
    exact hrest h

private theorem subEnv_ite_skip {f k : Nat} {s s0 : FuncSpec} {rest : Option FuncSpec}
    (hne : f ≠ k)
    (hrest : rest = some s → allKernelEnv f = some s)
    (h : (if (f == k) = true then some s0 else rest) = some s) :
    allKernelEnv f = some s := by
  simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte] at h
  exact hrest h

set_option maxRecDepth 16384 in
/-- **Mechanical Satisfiability Proof (0 axioms)**:
    Every single one of the 93 functions in `verticalEnvCore` is identically present
    in the real auto-extracted `Generated.All.allKernelEnv` (`build/lean_kernel_wasi.wasm`). -/
theorem subEnv_verticalEnvCore_allKernelEnv : SubEnv verticalEnvCore allKernelEnv := by
  intro f s h
  unfold verticalEnvCore at h
  by_cases h131 : f = 131
  · subst h131; simp at h
  · by_cases h135 : f = 135
    · subst h135; simp at h
    · simp only [beq_false_of_ne h131, beq_false_of_ne h135, Bool.or_false,
                 Bool.false_eq_true, ↓reduceIte] at h
      unfold verticalEnv at h
      revert h
      repeat (first
        | refine subEnv_ite rfl ?_
        | refine subEnv_ite_skip h131 ?_
        | refine subEnv_ite_skip h135 ?_)
      intro h; cases h

-- =============================================================================
-- 3. Closed-Subset Congruence Lifting Under `SubEnv verticalEnvCore envM`
-- =============================================================================

/-- Lift any closed subset `ok` of functions that are ALL defined in `verticalEnvCore`
    from `envM` (with `SubEnv verticalEnvCore envM`) to `verticalEnv`. -/
theorem byteEvalInstrs_closedVertical_to_vertical
    {envM : ModuleEnv} (hsub : SubEnv verticalEnvCore envM)
    {ok : Nat → Bool}
    (hdefined : ∀ fidx, ok fidx = true → ∃ s, verticalEnvCore fidx = some s ∧ verticalEnv fidx = some s)
    (hclosed : ∀ fidx spec body, ok fidx = true → verticalEnv fidx = some spec →
      Decode.decodeBody spec.rawBytes = some body → instrsCallsOnly ok body.instrs = true)
    {is : List Instr} (hok : instrsCallsOnly ok is = true)
    {f : Nat} {st : ByteState} :
    byteEvalInstrs envM f is st = byteEvalInstrs verticalEnv f is st := by
  have hagree : ∀ idx, ok idx = true → verticalEnv idx = envM idx := by
    intro idx h
    obtain ⟨s, hsc, hsv⟩ := hdefined idx h
    rw [hsv, hsub idx s hsc]
  exact (byteEvalInstrs_congr hagree hclosed f is st hok).symm

/-- Every `isPureCheckFn` function is defined identically in `verticalEnvCore` and `verticalEnv`. -/
theorem pureCheckFn_defined :
    ∀ fidx, isPureCheckFn fidx = true → ∃ s, verticalEnvCore fidx = some s ∧ verticalEnv fidx = some s := by
  intro fidx h
  simp only [isPureCheckFn, Bool.or_eq_true, beq_iff_eq] at h
  repeat (rcases h with h | rfl)
  all_goals ((try cases h); exact ⟨_, rfl, rfl⟩)

/-- Lift any `isPureCheckFn` instruction list from `envM` (`SubEnv verticalEnvCore envM`)
    to `verticalEnv`. -/
theorem byteEvalInstrs_pureCheck_to_vertical_sub
    {envM : ModuleEnv} (hsub : SubEnv verticalEnvCore envM)
    {is : List Instr} (hok : instrsCallsOnly isPureCheckFn is = true)
    {f : Nat} {st : ByteState} :
    byteEvalInstrs envM f is st = byteEvalInstrs verticalEnv f is st :=
  byteEvalInstrs_closedVertical_to_vertical hsub pureCheckFn_defined pureCheckFn_closed hok

/-- Closed set of functions called by `inferTypePrefix`, `inferTypeEpilogue`,
    and `$chk_add_decl` header validation (ALL present in `verticalEnvCore`, zero `none`!). -/
def isInferHelperFn (fidx : Nat) : Bool :=
  fidx == 4 || fidx == 7 || fidx == 12 || fidx == 13 || fidx == 18 ||
  fidx == 49 || fidx == 117 || fidx == 121 || fidx == 129 ||
  fidx == 206 || fidx == 207 || fidx == 208 || fidx == 209 || fidx == 210 ||
  fidx == 211 || fidx == 212 || fidx == 213 || fidx == 214 || fidx == 215 ||
  fidx == 217 || fidx == 218 || fidx == 219 || fidx == 220 || fidx == 223 ||
  fidx == 230 || fidx == 231 || fidx == 271

theorem inferHelperFn_defined :
    ∀ fidx, isInferHelperFn fidx = true → ∃ s, verticalEnvCore fidx = some s ∧ verticalEnv fidx = some s := by
  intro fidx h
  simp only [isInferHelperFn, Bool.or_eq_true, beq_iff_eq] at h
  repeat (rcases h with h | rfl)
  all_goals ((try cases h); exact ⟨_, rfl, rfl⟩)

set_option maxRecDepth 32768 in
theorem inferHelperFn_closed :
    ∀ fidx spec body, isInferHelperFn fidx = true → verticalEnv fidx = some spec →
      Decode.decodeBody spec.rawBytes = some body →
      instrsCallsOnly isInferHelperFn body.instrs = true := by
  intro fidx spec body hok hv hdec
  have hmain : ∀ id, isInferHelperFn id = true →
      (match verticalEnv id with
       | some s => match Decode.decodeBody s.rawBytes with
         | some b => instrsCallsOnly isInferHelperFn b.instrs
         | none => false
       | none => false) = true := by
    intro id hid
    simp only [isInferHelperFn, Bool.or_eq_true, beq_iff_eq] at hid
    repeat (rcases hid with hid | rfl)
    all_goals ((try cases hid); rfl)
  have hm := hmain fidx hok
  simp only [hv, hdec] at hm
  exact hm

/-- Lift any `isInferHelperFn` instruction list (`inferTypePrefix`, `inferTypeEpilogue`,
    `env_find`, `chk_is_closed`, `chk_lparams_unique`, `chk_expr_lparams_ok`, etc.)
    from `envM` (`SubEnv verticalEnvCore envM`) directly to `verticalEnv`. -/
theorem byteEvalInstrs_inferHelper_to_vertical_sub
    {envM : ModuleEnv} (hsub : SubEnv verticalEnvCore envM)
    {is : List Instr} (hok : instrsCallsOnly isInferHelperFn is = true)
    {f : Nat} {st : ByteState} :
    byteEvalInstrs envM f is st = byteEvalInstrs verticalEnv f is st :=
  byteEvalInstrs_closedVertical_to_vertical hsub inferHelperFn_defined inferHelperFn_closed hok

end Proofs.VerticalF3
