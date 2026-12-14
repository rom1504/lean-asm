import Proofs.SubstRec.SubstLevelsCases2
import GeneratedVerify.VerifyKernelBytes

/-!
  `Proofs.SubstRec.SubstLevelsSound` — **E1 Closure: General Real-Bytecode Soundness of
  `$expr_subst_levels_rec` (`spec_89`, 946 bytes) for ALL 12 `VExpr` Constructors**.

  Proves total-correctness (`WasmTriple`) AND partial-correctness (`PartialTriple` / `PWP`)
  soundness of the real decoded Wasm32 bytecode of `$expr_subst_levels_rec` (`spec_89`) over
  `ArenaExt` (monotonic Expr/Level/Aux arena extension), covering:
  - `BVar` (tag 0), `FVar` (tag 1), `Sort` (tag 2), `Const` (tag 3), `App` (tag 4),
    `Lam` (tag 5), `ForallE` (tag 6), `LetE` (tag 7), `LitNat` (tag 8), `LitStr` (tag 9),
    `Proj` (tag 10), `MData` (tag 11),
  - O(1) `has_lp == 0` pruning,
  - L2 Subst Cache (`0x38000000`) hit & store memoization.

  Instantiated on both `allKernelEnv` and `verifyKernelEnv` with zero custom axioms.
-/

namespace Proofs.SubstRec

open Wasm Wasm.VCG Wasm.Hoare Spec Generated.All Generated.Vertical Proofs.VerticalCore

/-- Helper: `sizeOf` of any `VExpr` is at least 1, so `sizeOf v ≤ 0` is impossible. -/
private theorem sizeOf_vexpr_pos (v : VExpr) : 0 < sizeOf v := by
  cases v <;> simp <;> omega

/-- Structural induction proving total-correctness `WasmTriple` soundness of
    `$expr_subst_levels_rec` (`spec_89`, 946 B) for all 12 `VExpr` constructors. -/
theorem expr_subst_levels_rec_sound_aux {env : ModuleEnv} {envV : VEnv} {lctx : VLctx}
    {paramsOff argsOff len : UInt32} {lparams : List VName} {lvls : List VLevel}
    (C : SubstLevelsContract env envV lctx paramsOff argsOff len lparams lvls)
    (hEnv89 : env fid_expr_subst_levels_rec = some spec_89)
    (epoch : UInt32) :
    ∀ bound : Nat, SlRecIH env envV lctx paramsOff argsOff len lparams lvls C epoch bound := by
  intro bound
  induction bound with
  | zero =>
    intro m g A e hBnd
    exact absurd hBnd (by have := sizeOf_vexpr_pos (A.denoteExpr e); omega)
  | succ bound ih =>
    intro m g A e hBnd hInv hSC heV st hst
    subst hst
    refine wp_sl_rec_prefix C A e epoch hInv hSC heV ?_
    intro loc hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hNotSort
    apply wp_block
    cases hDen : A.denoteExpr e with
    | bvar idx =>
      have hns := A.expr_node_spec e heV; rw [hDen] at hns
      exact sl_case_leaf C A e epoch loc hl0 hl6
        (by rw [hns.1]; decide) (by rw [hns.1]; decide) (by rw [hns.1]; decide) (by rw [hns.1]; decide)
        (by rw [hns.1]; decide) (by rw [hns.1]; decide) (by rw [hns.1]; decide)
        (by rw [hDen, VExpr.substLevels]) hInv hSC heV
    | fvar id =>
      have hns := A.expr_node_spec e heV; rw [hDen] at hns
      exact sl_case_leaf C A e epoch loc hl0 hl6
        (by rw [hns.1]; decide) (by rw [hns.1]; decide) (by rw [hns.1]; decide) (by rw [hns.1]; decide)
        (by rw [hns.1]; decide) (by rw [hns.1]; decide) (by rw [hns.1]; decide)
        (by rw [hDen, VExpr.substLevels]) hInv hSC heV
    | sort lvl =>
      have hns := A.expr_node_spec e heV; rw [hDen] at hns
      exact absurd hns.1 hNotSort
    | const n ls =>
      exact sl_case_const C A e epoch loc hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hDen hInv hSC heV
    | app fnV argV =>
      exact sl_case_app C hEnv89 A e epoch loc hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hDen hBnd hInv hSC heV ih
    | lam nm domV bdV bi =>
      exact sl_case_lam_forall (isForall := false) C hEnv89 A e epoch loc hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7
        (by simpa using hDen) hBnd hInv hSC heV ih
    | forallE nm domV bdV bi =>
      exact sl_case_lam_forall (isForall := true) C hEnv89 A e epoch loc hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7
        (by simpa using hDen) hBnd hInv hSC heV ih
    | letE nm tyV valV bdV =>
      exact sl_case_let C hEnv89 A e epoch loc hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hDen hBnd hInv hSC heV ih
    | litNat n =>
      have hns := A.expr_node_spec e heV; rw [hDen] at hns
      exact sl_case_leaf C A e epoch loc hl0 hl6
        (by rw [hns.1]; decide) (by rw [hns.1]; decide) (by rw [hns.1]; decide) (by rw [hns.1]; decide)
        (by rw [hns.1]; decide) (by rw [hns.1]; decide) (by rw [hns.1]; decide)
        (by rw [hDen, VExpr.substLevels]) hInv hSC heV
    | litStr s =>
      have hns := A.expr_node_spec e heV; rw [hDen] at hns
      exact sl_case_leaf C A e epoch loc hl0 hl6
        (by rw [hns.1]; decide) (by rw [hns.1]; decide) (by rw [hns.1]; decide) (by rw [hns.1]; decide)
        (by rw [hns.1]; decide) (by rw [hns.1]; decide) (by rw [hns.1]; decide)
        (by rw [hDen, VExpr.substLevels]) hInv hSC heV
    | proj sn idx sV =>
      exact sl_case_proj C hEnv89 A e epoch loc hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hDen hBnd hInv hSC heV ih
    | mdata innV =>
      exact sl_case_mdata C hEnv89 A e epoch loc hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hDen hBnd hInv hSC heV ih

/-- **Flagship E1 Theorem (Total-Correctness `WasmTriple`)**:
    For ANY expression `e` (all 12 constructors: `BVar`, `FVar`, `Sort`, `Const`, `App`, `Lam`,
    `ForallE`, `LetE`, `LitNat`, `LitStr`, `Proj`, `MData`), the real 946-byte Wasm32 bytecode
    of `$expr_subst_levels_rec` (`spec_89`) terminates cleanly with `res` satisfying:
    1. `ArenaExt A A'` (monotonic arena extension — existing Expr/Level denotations preserved),
    2. `A'.exprValid res`,
    3. `A'.denoteExpr res = (A.denoteExpr e).substLevels lparams lvls`,
    4. `SubstCacheValid A' epoch (fun ex _ => ex.substLevels lparams lvls)`. -/
theorem expr_subst_levels_rec_sound {env : ModuleEnv} {envV : VEnv} {lctx : VLctx}
    {paramsOff argsOff len : UInt32} {lparams : List VName} {lvls : List VLevel}
    (C : SubstLevelsContract env envV lctx paramsOff argsOff len lparams lvls)
    (hEnv89 : env fid_expr_subst_levels_rec = some spec_89)
    {m g} (A : ArenaValid m g envV lctx) (e epoch : UInt32)
    (hInv : C.inv A)
    (hSC : SubstCacheValid A epoch (fun ex _ => ex.substLevels lparams lvls))
    (heV : A.exprValid e) :
    WasmTriple env
      (fun st => st = ⟨initLocals [e, paramsOff, argsOff, len, epoch], g, m, []⟩)
      slRecInstrs
      (SlRecPost env paramsOff argsOff len lparams lvls C A e epoch) :=
  expr_subst_levels_rec_sound_aux C hEnv89 epoch (sizeOf (A.denoteExpr e)) A e (Nat.le_refl _) hInv hSC heV

/-- **Flagship E1 Theorem (Partial-Correctness `PWP` / `PartialTriple`)**:
    Lifts `expr_subst_levels_rec_sound` directly to `PWP` over `spec_89.rawBytes`. -/
theorem expr_subst_levels_rec_pwp {env : ModuleEnv} {envV : VEnv} {lctx : VLctx}
    {paramsOff argsOff len : UInt32} {lparams : List VName} {lvls : List VLevel}
    (C : SubstLevelsContract env envV lctx paramsOff argsOff len lparams lvls)
    (hEnv89 : env fid_expr_subst_levels_rec = some spec_89)
    {m g} (A : ArenaValid m g envV lctx) (e epoch : UInt32)
    (hInv : C.inv A)
    (hSC : SubstCacheValid A epoch (fun ex _ => ex.substLevels lparams lvls))
    (heV : A.exprValid e) :
    ∃ fb, Decode.decodeBody spec_89.rawBytes = some fb ∧
      PWP env fb.instrs ⟨initLocals [e, paramsOff, argsOff, len, epoch], g, m, []⟩
        (SlRecPost env paramsOff argsOff len lparams lvls C A e epoch) :=
  ⟨⟨19, slRecInstrs⟩, decode_spec_89,
    (expr_subst_levels_rec_sound C hEnv89 A e epoch hInv hSC heV _ rfl).toPWP⟩

set_option maxRecDepth 2048 in
theorem allKernelEnv_89 : allKernelEnv fid_expr_subst_levels_rec = some spec_89 := by rfl

set_option maxRecDepth 2048 in
theorem verifyKernelEnv_89 :
    GeneratedVerify.verifyKernelEnv fid_expr_subst_levels_rec = some spec_89 := by rfl

/-- Direct instantiation on `allKernelEnv`. -/
theorem expr_subst_levels_rec_sound_allKernel {envV : VEnv} {lctx : VLctx}
    {paramsOff argsOff len : UInt32} {lparams : List VName} {lvls : List VLevel}
    (C : SubstLevelsContract allKernelEnv envV lctx paramsOff argsOff len lparams lvls)
    {m g} (A : ArenaValid m g envV lctx) (e epoch : UInt32)
    (hInv : C.inv A)
    (hSC : SubstCacheValid A epoch (fun ex _ => ex.substLevels lparams lvls))
    (heV : A.exprValid e) :
    WasmTriple allKernelEnv
      (fun st => st = ⟨initLocals [e, paramsOff, argsOff, len, epoch], g, m, []⟩)
      slRecInstrs
      (SlRecPost allKernelEnv paramsOff argsOff len lparams lvls C A e epoch) :=
  expr_subst_levels_rec_sound C allKernelEnv_89 A e epoch hInv hSC heV

/-- Direct instantiation on `verifyKernelEnv`. -/
theorem expr_subst_levels_rec_sound_verifyKernel {envV : VEnv} {lctx : VLctx}
    {paramsOff argsOff len : UInt32} {lparams : List VName} {lvls : List VLevel}
    (C : SubstLevelsContract GeneratedVerify.verifyKernelEnv envV lctx paramsOff argsOff len lparams lvls)
    {m g} (A : ArenaValid m g envV lctx) (e epoch : UInt32)
    (hInv : C.inv A)
    (hSC : SubstCacheValid A epoch (fun ex _ => ex.substLevels lparams lvls))
    (heV : A.exprValid e) :
    WasmTriple GeneratedVerify.verifyKernelEnv
      (fun st => st = ⟨initLocals [e, paramsOff, argsOff, len, epoch], g, m, []⟩)
      slRecInstrs
      (SlRecPost GeneratedVerify.verifyKernelEnv paramsOff argsOff len lparams lvls C A e epoch) :=
  expr_subst_levels_rec_sound C verifyKernelEnv_89 A e epoch hInv hSC heV

end Proofs.SubstRec
