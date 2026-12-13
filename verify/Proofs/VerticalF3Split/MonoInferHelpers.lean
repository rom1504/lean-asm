import Proofs.VerticalF3Split.MonoContracts
import Proofs.VerticalF3Split.InferTypeHelpers

/-!
  `Proofs.VerticalF3Split.MonoInferHelpers` — `SubEnv verticalEnvCore envM` Lifts
  for `inferTypePrefix`, `inferTypeEpilogue`, and Branch-Exit Helpers for
  Monotone-Arena `$infer_type` (func 244).
-/

namespace Proofs.VerticalF3

open Wasm Kernel Spec Generated.Vertical
open Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf Proofs.VerticalMid
open VerticalSoundness Proofs.VerticalF2 VerticalSoundnessF2 VerticalSoundnessF3
open Proofs.InferAppBinder (ArenaMono)

private theorem inferTypePrefix_calls_inferHelper :
    instrsCallsOnly isInferHelperFn inferTypePrefix = true := rfl

private theorem inferTypeEpilogue_calls_inferHelper :
    instrsCallsOnly isInferHelperFn inferTypeEpilogue = true := rfl

/-- Lift `eval_infer_type_prefix_gt1` from `ExtendsVerticalEnv` to `SubEnv verticalEnvCore envM`. -/
theorem eval_infer_type_prefix_gt1_sub
    {envM : ModuleEnv} (hsub : SubEnv verticalEnvCore envM)
    {f : Nat} {m : ByteMem} {g : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx) {e : UInt32} {cp : Control} {stP : ByteState}
    (heV : A.exprValid e) (hgt1 : (A.denoteExpr e).tag > 1)
    (h : byteEvalInstrs envM f inferTypePrefix
          { locals := initLocals [e], globals := g, mem := m, stack := [] } = .ok cp stP) :
    stP.globals = g ∧
    memAgreeOn m stP.mem 0x2C 0x35000000 ∧
    memAgreeOn m stP.mem 0x35201800 0x35202000 ∧
    (∃ A' : ArenaValid stP.mem g env lctx,
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr ∧
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel) ∧
    ((cp = .ret ∧ ∃ r, stP.stack = [r] ∧ r ≠ 0 ∧ A.exprValid r ∧
        Spec.HasType env lctx (A.denoteExpr e) (A.denoteExpr r)) ∨
     (cp = .normal ∧ stP.stack = [] ∧
      stP.locals 0 = e ∧ stP.locals 1 = r2CtxForKey stP.mem g e ∧
      stP.locals 2 = (A.denoteExpr e).tag ∧ stP.locals 3 = 0 ∧
      stP.locals 4 = stP.mem.read32 (exprAddr e + 4) ∧
      stP.locals 5 = stP.mem.read32 (exprAddr e + 8) ∧
      stP.locals 6 = stP.mem.read32 (exprAddr e + 12) ∧
      stP.locals 7 = stP.mem.read32 (exprAddr e + 16))) := by
  rw [byteEvalInstrs_inferHelper_to_vertical_sub hsub inferTypePrefix_calls_inferHelper] at h
  exact eval_infer_type_prefix_gt1 (fun _ _ _ => rfl) A heV hgt1 h

/-- Lift `eval_infer_type_epilogue_ext` from `ExtendsVerticalEnv` to `SubEnv verticalEnvCore envM`,
    preserving `ArenaMono` and `DeclMonoInv`. Works for arbitrary `lk = loc 1`. -/
theorem eval_infer_type_epilogue_mono
    {envM : ModuleEnv} (hsub : SubEnv verticalEnvCore envM)
    {f : Nat} {m0 m : ByteMem} {g0 g : Nat → UInt32} {env : VEnv}
    (A : ArenaValid m g env []) (hInv : DeclMonoInv m0 g0 A)
    {e lk res ty : UInt32} {loc : Nat → UInt32} {c : Control} {st' : ByteState}
    (hl0 : loc 0 = e) (hl1 : loc 1 = lk) (hl3 : loc 3 = res)
    (heV : A.exprValid e) (hresV : A.exprValid res)
    (hresTyp : Spec.HasType env [] (A.denoteExpr e) (A.denoteExpr res))
    (h : byteEvalInstrs envM f inferTypeEpilogue ⟨loc, g, m, []⟩ = .ok c st')
    (htake : takeResults 1 st'.stack = some [ty]) :
    ty = res ∧ st'.globals = g ∧
    ∃ A' : ArenaValid st'.mem st'.globals env [],
      ArenaMono A A' ∧ DeclMonoInv m0 g0 A' ∧ A'.exprValid ty ∧
      Spec.HasType env [] (A.denoteExpr e) (A'.denoteExpr ty) := by
  rw [byteEvalInstrs_inferHelper_to_vertical_sub hsub inferTypeEpilogue_calls_inferHelper] at h
  obtain ⟨_, hstk, hg, hm1, _, ⟨A', hAeV, hAeD, hAlV, hAlD⟩⟩ :=
    eval_infer_type_epilogue_ext (fun _ _ _ => rfl) A hl0 hl1 hl3 heV hresV hresTyp h
  rw [hstk] at htake; simp only [takeResults] at htake
  have htyEq : res = ty := (List.cons.inj (Option.some.inj htake)).1
  subst htyEq
  have hMono : ArenaMono A (hg ▸ A') := by
    cases hg
    exact ⟨fun x hx => ⟨by rw [hAeV]; exact hx, by rw [hAeD]⟩,
           fun l hl => ⟨by rw [hAlV]; exact hl, by rw [hAlD]⟩⟩
  have hInv' : DeclMonoInv m0 g0 (hg ▸ A') := by
    cases hg
    exact DeclMonoInv.of_coreFrame hInv hm1 hAeV hAeD
  refine ⟨rfl, hg, hg ▸ A', hMono, hInv', ?_, ?_⟩
  · cases hg; rw [hAeV]; exact hresV
  · cases hg; rw [hAeD]; exact hresTyp

theorem mdata_inferReady {g : Nat → UInt32} {inner : VExpr}
    (h : InferReady g (.mdata inner)) : InferReady g inner := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7⟩
  have hsz : sizeOf inner < sizeOf (VExpr.mdata inner) := by simp
  exact ⟨by simpa [VExpr.looseBVarRange] using h1, by omega, h3, h4, by omega, h6,
         fun id hid => by simpa [VExpr.occursFVar] using h7 id hid⟩

/-- Helper: finish any branch that sets `local 3 := r`, checks `r == 0`, executes `br 1`,
    and exits to `inferTypeEpilogue` (`Lam`, `ForallE`, `LetE`, `MData`). -/
theorem finish_infer_branch_epilogue
    {envM : ModuleEnv} (hsub : SubEnv verticalEnvCore envM)
    {m0 mP mR : ByteMem} {g0 gP gR : Nat → UInt32} {env : VEnv}
    {A : ArenaValid mP gP env []} {AR : ArenaValid mR gR env []}
    (hMono : ArenaMono A AR) (hInvR : DeclMonoInv m0 g0 AR)
    {e lk r ty : UInt32} {locP : Nat → UInt32} {fb fIf fEpi : Nat}
    {cb cb2 cc : Control} {stB stB2 st' : ByteState} {tailIf : List Instr}
    (hl0 : locP 0 = e) (hl1 : locP 1 = lk)
    (heV : A.exprValid e) (hrV : AR.exprValid r)
    (hTyp : Spec.HasType env [] (A.denoteExpr e) (AR.denoteExpr r))
    (hgR6 : gR 6 = gP 6) (hgR10 : gR 10 = gP 10) (hgR41 : gR 41 = gP 41)
    (hrNe0 : r ≠ 0)
    (hth : byteEvalInstrs envM fb
      [.localGet 3, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [], .br 1]
      ⟨setAt locP 3 r, gR, mR, []⟩ = .ok cb stB)
    (hrestIf : (cb = .normal ∧ byteEvalInstrs envM fIf tailIf stB = .ok cb2 stB2) ∨
               (cb = .br 0 ∧ byteEvalInstrs envM fIf tailIf stB = .ok cb2 stB2) ∨
               (∃ d, cb = .br (d + 1) ∧ cb2 = .br d ∧ stB2 = stB) ∨
               (cb = .ret ∧ cb2 = .ret ∧ stB2 = stB))
    (hblkCont : (cb2 = .normal ∧ byteEvalInstrs envM fEpi inferTypeEpilogue stB2 = .ok cc st') ∨
                (cb2 = .br 0 ∧ byteEvalInstrs envM fEpi inferTypeEpilogue stB2 = .ok cc st') ∨
                (∃ d, cb2 = .br (d + 1) ∧ cc = .br d ∧ st' = stB2) ∨
                (cb2 = .ret ∧ cc = .ret ∧ st' = stB2))
    (htake : takeResults 1 st'.stack = some [ty]) :
    st'.globals 6 = gP 6 ∧ st'.globals 10 = gP 10 ∧ st'.globals 41 = gP 41 ∧
    ∃ A' : ArenaValid st'.mem st'.globals env [],
      ArenaMono A A' ∧ DeclMonoInv m0 g0 A' ∧ A'.exprValid ty ∧
      Spec.HasType env [] (A.denoteExpr e) (A'.denoteExpr ty) := by
  obtain ⟨_, _, hth⟩ := step_localGet hth
  simp only [setAt, beq_self_eq_true, ↓reduceIte] at hth
  obtain ⟨_, _, hth⟩ := step_i32Eqz hth
  have hrF : (boolToU32 (r == 0) != 0) = false := by rw [beq_false_of_ne hrNe0]; decide
  obtain ⟨_, _, hth⟩ := step_ifElse_false_empty hrF hth
  obtain ⟨rfl, rfl⟩ := step_br hth
  rcases hrestIf with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, hbr, rfl, rfl⟩ | ⟨h1, _⟩
  · cases h1
  · cases h1
  · cases hbr
    rcases hblkCont with ⟨h1, _⟩ | ⟨_, hepi⟩ | ⟨_, h1, _⟩ | ⟨h1, _⟩
    · cases h1
    · obtain ⟨heVR, heDR⟩ := hMono.1 e heV
      have hTypR : Spec.HasType env [] (AR.denoteExpr e) (AR.denoteExpr r) := by
        rw [heDR]; exact hTyp
      obtain ⟨rfl, hgE, AE, hMonoE, hInvE, hrVE, hTypE⟩ :=
        eval_infer_type_epilogue_mono hsub AR hInvR (lk := lk)
          (by simp only [setAt, beq_iff_eq, show (0 : Nat) ≠ 3 by decide, ↓reduceIte, hl0])
          (by simp only [setAt, beq_iff_eq, show (1 : Nat) ≠ 3 by decide, ↓reduceIte, hl1])
          (by simp only [setAt, beq_self_eq_true, ↓reduceIte])
          heVR hrV hTypR hepi htake
      rw [heDR] at hTypE
      exact ⟨by rw [hgE, hgR6], by rw [hgE, hgR10], by rw [hgE, hgR41],
             AE, ArenaMono.trans hMono hMonoE, hInvE, hrVE, hTypE⟩
    · cases h1
    · cases h1
  · cases h1

/-- Helper: eliminate the `r == 0` early-return branch inside `inferTypeDispatch`. -/
theorem elim_infer_zero_return
    {envM : ModuleEnv} {fb fIf fEpi : Nat} {locP : Nat → UInt32} {gR : Nat → UInt32} {mR : ByteMem}
    {cb cb2 cc : Control} {stB stB2 st' : ByteState} {tailIf : List Instr} {ty : UInt32}
    (hth : byteEvalInstrs envM fb
      [.localGet 3, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [], .br 1]
      ⟨setAt locP 3 0, gR, mR, []⟩ = .ok cb stB)
    (hrestIf : (cb = .normal ∧ byteEvalInstrs envM fIf tailIf stB = .ok cb2 stB2) ∨
               (cb = .br 0 ∧ byteEvalInstrs envM fIf tailIf stB = .ok cb2 stB2) ∨
               (∃ d, cb = .br (d + 1) ∧ cb2 = .br d ∧ stB2 = stB) ∨
               (cb = .ret ∧ cb2 = .ret ∧ stB2 = stB))
    (hblkCont : (cb2 = .normal ∧ byteEvalInstrs envM fEpi inferTypeEpilogue stB2 = .ok cc st') ∨
                (cb2 = .br 0 ∧ byteEvalInstrs envM fEpi inferTypeEpilogue stB2 = .ok cc st') ∨
                (∃ d, cb2 = .br (d + 1) ∧ cc = .br d ∧ st' = stB2) ∨
                (cb2 = .ret ∧ cc = .ret ∧ st' = stB2))
    (htake : takeResults 1 st'.stack = some [ty]) (hty : ty ≠ 0) : False := by
  obtain ⟨_, _, hth⟩ := step_localGet hth
  simp only [setAt, beq_self_eq_true, ↓reduceIte] at hth
  obtain ⟨_, _, hth⟩ := step_i32Eqz hth
  obtain ⟨_, _, _, _, _, _, hthZ, hrestZ⟩ := step_ifElse_true (by decide) hth
  obtain ⟨_, _, hthZ⟩ := step_i32Const hthZ; obtain ⟨rfl, rfl⟩ := step_ret hthZ
  rcases hrestZ with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
  · cases h1
  · cases h1
  · cases h1
  · rcases hrestIf with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
    · cases h1
    · cases h1
    · cases h1
    · rcases hblkCont with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
      · cases h1
      · cases h1
      · cases h1
      · simp only [takeResults] at htake
        exact hty (List.cons.inj (Option.some.inj htake)).1.symm

end Proofs.VerticalF3
