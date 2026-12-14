import Kernel
import Spec.TypeTheory
import Wasm.Hoare
import Wasm.VCG
import Proofs.E4InductQuot.MutualPhaseAB
import Proofs.E4InductQuot.RecursorBuildDecode
import Proofs.E4InductQuot.RecursorBuildPhases

/-!
  `Proofs.E4InductQuot.RecursorBuild` — End-to-End Real-Bytecode `PWP` Soundness of
  `$chk_build_mutual_recursor` (`spec_280`, 1,973 B):
  - `recBuild_phaseE1_pwp` (bytes `1590..1739`): target app & primary index fvars loop.
  - `recBuild_phaseE2_pwp` (bytes `1739..1961`): final recursor type abstraction,
    `kind = 8` (`Rec`) metadata stores, and `env_insert` → establishes
    `Spec.ValidDeclStrict envV recMeta.toVDecl` (`ValidDecl` ∧ `1 ≤ numMotives`).
  - `recBuild_cleanup_pwp` (bytes `1962..1972`): restores `g_lctx_sp` and `g_sp_b`, returns `[0]`.
  - **`chk_build_mutual_recursor_pwp`**: full end-to-end composition of ALL 1,973 bytes of
    `spec_280` directly from `Decode.decodeBody spec_280.rawBytes`.
  - **`chk_build_mutual_recursor_call1`**: `Call1Ok env FuncId.chk_build_mutual_recursor ...`
    directly discharging `hBuildMutualRec` in `MutualFullContracts`!
-/

namespace Proofs.E4InductQuot

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated.All Generated.Vertical

/-- Real-bytecode `PWP` for Phase E1 (`recBuildPhaseE1Instrs`, bytes `1590..1739`). -/
theorem recBuild_phaseE1_pwp {env envV recMeta a5}
    (C : RecBuildContracts env envV recMeta a5) (st : ByteState) (hOk : RecStateOk a5 st) :
    PWP env recBuildPhaseE1Instrs st
      (fun c s' => (c = .br 0 ∧ s'.stack = []) ∨ (c = .normal ∧ RecStateOk a5 s')) := by
  rcases st with ⟨l, g, m, stk⟩; rcases hOk with ⟨hS, h5⟩; dsimp only at hS h5; subst hS
  have hLoop : ∀ (s0 : ByteState), RecStateOk a5 s0 →
      PWP env [.loop .empty [
        .localGet 37, .localGet 11, .i32GeU, .brIf 1, .localGet 33, .call FuncId.whnf, .localSet 33,
        .localGet 33, .call FuncId.chk_lctx_push_binder, .localSet 47, .localGet 47,
        .call FuncId.chk_spb_push, .i32Eqz, .ifElse .empty [.br 3] [], .localGet 50, .localGet 47,
        .call FuncId.expr_mk_fvar, .call FuncId.expr_mk_app, .localSet 50, .localGet 58, .localGet 47,
        .call FuncId.expr_mk_fvar, .call FuncId.expr_mk_app, .localSet 58, .localGet 33,
        .call FuncId.chk_expr_c, .localGet 47, .call FuncId.expr_mk_fvar,
        .call FuncId.expr_instantiate1, .localSet 33, .localGet 37, .i32Const 1, .i32Add,
        .localSet 37, .br 0]] s0
        (fun c s' =>
          match c with
          | .normal => PWP env [] s' (fun c s' => (c = .br 0 ∧ s'.stack = []) ∨ (c = .normal ∧ RecStateOk a5 s'))
          | .br 0 => PWP env [] s' (fun c s' => (c = .br 0 ∧ s'.stack = []) ∨ (c = .normal ∧ RecStateOk a5 s'))
          | .br (d + 1) => ((Control.br d = .br 0 ∧ s'.stack = []) ∨ (False ∧ RecStateOk a5 s'))
          | .ret => False ∧ s'.stack = [] ∨ False ∧ RecStateOk a5 s') := by
    intro s0 h0
    pwp_loop (RecStateOk a5)
    · exact h0
    · intro s1 ⟨hS1, h51⟩; rcases s1 with ⟨l1, g1, m1, stk1⟩; dsimp only at hS1 h51; subst hS1
      pwp_vcg
      · pwp_vcg; exact Or.inr ⟨rfl, h51⟩
      · refine pwp_call1 (args := [_]) rfl (C.hWhnf _ _ _) ?_; intro _ _ _ _; pwp_vcg
        refine pwp_call1 (args := [_]) rfl (C.hPushBinder _ _ _) ?_; intro _ _ _ _; pwp_vcg
        refine pwp_call1 (args := [_]) rfl (C.hSpbPush _ _ _) ?_; intro _ _ _ _; pwp_vcg
        refine pwp_call1 (args := [_]) rfl (C.hMkFvar _ _ _) ?_; intro _ _ _ _; pwp_vcg
        refine pwp_call1 (args := [_, _]) rfl (C.hMkApp _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
        refine pwp_call1 (args := [_]) rfl (C.hMkFvar _ _ _) ?_; intro _ _ _ _; pwp_vcg
        refine pwp_call1 (args := [_, _]) rfl (C.hMkApp _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
        refine pwp_call1 (args := [_]) rfl (C.hExprC _ _ _) ?_; intro _ _ _ _; pwp_vcg
        refine pwp_call1 (args := [_]) rfl (C.hMkFvar _ _ _) ?_; intro _ _ _ _; pwp_vcg
        refine pwp_call1 (args := [_, _]) rfl (C.hInst1 _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
  unfold recBuildPhaseE1Instrs
  pwp_vcg
  · refine pwp_call1 (args := [_, _, _, 1]) rfl (C.hInstAuxApp _ _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
    refine pwp_call1 (args := [_]) rfl (C.hMkFvar _ _ _) ?_; intro _ _ _ _; pwp_vcg
    exact hLoop _ ⟨rfl, by simp [setAt, h5]⟩
  · refine pwp_call1 (args := [_, _, _]) rfl (C.hMkConst _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
    refine pwp_call1 (args := [_, _, _]) rfl (C.hAppFvars _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
    refine pwp_call1 (args := [_]) rfl (C.hMkFvar _ _ _) ?_; intro _ _ _ _; pwp_vcg
    exact hLoop _ ⟨rfl, by simp [setAt, h5]⟩

/-- Real-bytecode `PWP` for Phase E2 (`recBuildPhaseE2Instrs`, bytes `1739..1961`):
    abstracts recursor type, allocates & writes `kind = 8` (`Rec`), calls `env_insert`,
    and establishes `Spec.ValidDeclStrict envV recMeta.toVDecl` whenever `r ≠ 0`! -/
theorem recBuild_phaseE2_pwp {env envV recMeta a5}
    (C : RecBuildContracts env envV recMeta a5) (hGe1 : 1 ≤ a5.toNat)
    (st : ByteState) (hOk : RecStateOk a5 st) :
    PWP env recBuildPhaseE2Instrs st
      (fun c s' => (c = .br 0 ∧ s'.stack = []) ∨
        (c = .ret ∧ ∃ r, s'.stack = [r] ∧ (r ≠ 0 → ValidDeclStrict envV recMeta.toVDecl))) := by
  rcases st with ⟨l, g, m, stk⟩; rcases hOk with ⟨hS, h5⟩; dsimp only at hS h5; subst hS
  unfold recBuildPhaseE2Instrs
  pwp_vcg
  refine pwp_call1 (args := [0, _, 0, 0]) rfl (C.hLctxPush _ _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [_]) rfl (C.hMkFvar _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [_, _]) rfl (C.hMkApp _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [_, _]) rfl (C.hAbs1 _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [0, _, _, 0]) rfl (C.hMkForall _ _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call0 (args := []) rfl (C.hLctxPop _ _) ?_; intro _ _ _; pwp_vcg
  refine pwp_call1 (args := [_, _, _, 0, 1]) rfl (C.hAbsFvars _ _ _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [_, _, _, 0, 1]) rfl (C.hAbsFvars _ _ _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [_, _, _, 0, 1]) rfl (C.hAbsFvars _ _ _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [_, _, _, 0, 1]) rfl (C.hAbsFvars _ _ _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := []) rfl (C.hDeclAlloc _ _) ?_; intro _ _ _ _; pwp_vcg
  · exact Or.inr ⟨0, rfl, fun h => absurd rfl h⟩
  · refine pwp_call1 (args := [_]) rfl (C.hDeclAddr _ _ _) ?_; intro _ _ _ _; pwp_vcg
    refine pwp_call1 (args := [_]) rfl (C.hEnvInsertRec _ _ _) ?_; intro r _ _ hIns
    pwp_vcg
    refine Or.inr ⟨r, rfl, fun hrNe => ?_⟩
    exact ⟨hIns hrNe, by rw [C.hNumMotives]; exact hGe1⟩

/-- Real-bytecode `PWP` for Cleanup (`recBuildCleanupInstrs`, bytes `1962..1972`). -/
theorem recBuild_cleanup_pwp {env} (st : ByteState) (hS : st.stack = []) :
    PWP env recBuildCleanupInstrs st (FuncPost (fun st' => st'.stack = [0])) := by
  rcases st with ⟨l, g, m, stk⟩; dsimp only at hS; subst hS
  unfold recBuildCleanupInstrs FuncPost; pwp_vcg

/-- **End-to-End Real-Bytecode `PWP` Soundness of `$chk_build_mutual_recursor`
    (`spec_280`, 1,973 B)**:
    Directly against `Decode.decodeBody spec_280.rawBytes`, proves that whenever
    `$chk_build_mutual_recursor` completes with return value `r ≠ 0` and `1 ≤ a5.toNat`,
    it establishes **`Spec.ValidDeclStrict envV recMeta.toVDecl`** (`ValidDecl` ∧ `1 ≤ numMotives`)! -/
theorem chk_build_mutual_recursor_pwp {env : ModuleEnv} {body : FuncBody}
    (hDec : Decode.decodeBody spec_280.rawBytes = some body)
    {envV : VEnv} {recMeta : RecDeclMeta} {a0 a1 a2 a3 a4 a5 a6 a7 a8 : UInt32}
    (C : RecBuildContracts env envV recMeta a5) (hGe1 : 1 ≤ a5.toNat)
    (g : Nat → UInt32) (m : ByteMem) :
    PartialTriple env
      (fun st => st = ⟨initLocals [a0, a1, a2, a3, a4, a5, a6, a7, a8], g, m, []⟩)
      body.instrs
      (FuncPost (fun st' =>
        ∃ r, st'.stack = [r] ∧ (r ≠ 0 → ValidDeclStrict envV recMeta.toVDecl))) := by
  have hBody := decode_chk_build_mutual_recursor hDec
  subst hBody; rintro _ rfl
  simp only [recBuildBodyInstrs, recBuildPhaseEInstrs, List.append_assoc]
  refine pwp_seq (is1 := recBuildPreludeInstrs) (pwp_conseq (recBuild_prelude_pwp C g m) ?_)
  rintro cPre sPre (⟨rfl, hStk0⟩ | ⟨rfl, hOkPre⟩)
  · exact ⟨Or.inr rfl, 0, hStk0, fun h => absurd rfl h⟩
  · refine pwp_cons_seq ?_; pwp_step
    refine pwp_seq (is1 := recBuildPhaseAInstrs) (pwp_conseq (recBuild_phaseA_pwp C sPre hOkPre) ?_)
    rintro cA sA (⟨rfl, hSA⟩ | ⟨rfl, hOkA⟩)
    · dsimp only; pwp_step
      refine pwp_conseq (recBuild_cleanup_pwp sA hSA) ?_
      rintro cCln sCln ⟨hOk, hStk0⟩; exact ⟨hOk, 0, hStk0, fun h => absurd rfl h⟩
    · refine pwp_seq (is1 := recBuildPhaseBInstrs) (pwp_conseq (recBuild_phaseB_pwp C sA hOkA) ?_)
      rintro cB sB (⟨rfl, hSB⟩ | ⟨rfl, hOkB⟩)
      · dsimp only; pwp_step
        refine pwp_conseq (recBuild_cleanup_pwp sB hSB) ?_
        rintro cCln sCln ⟨hOk, hStk0⟩; exact ⟨hOk, 0, hStk0, fun h => absurd rfl h⟩
      · refine pwp_seq (is1 := recBuildPhaseCInstrs) (pwp_conseq (recBuild_phaseC_pwp C sB hOkB) ?_)
        rintro cC sC (⟨rfl, hSC⟩ | ⟨rfl, hOkC⟩)
        · dsimp only; pwp_step
          refine pwp_conseq (recBuild_cleanup_pwp sC hSC) ?_
          rintro cCln sCln ⟨hOk, hStk0⟩; exact ⟨hOk, 0, hStk0, fun h => absurd rfl h⟩
        · refine pwp_seq (is1 := recBuildPhaseDInstrs) (pwp_conseq (recBuild_phaseD_pwp C sC hOkC) ?_)
          rintro cD sD (⟨rfl, hSD⟩ | ⟨rfl, hOkD⟩)
          · dsimp only; pwp_step
            refine pwp_conseq (recBuild_cleanup_pwp sD hSD) ?_
            rintro cCln sCln ⟨hOk, hStk0⟩; exact ⟨hOk, 0, hStk0, fun h => absurd rfl h⟩
          · refine pwp_seq (is1 := recBuildPhaseE1Instrs) (pwp_conseq (recBuild_phaseE1_pwp C sD hOkD) ?_)
            rintro cE1 sE1 (⟨rfl, hSE1⟩ | ⟨rfl, hOkE1⟩)
            · dsimp only; pwp_step
              refine pwp_conseq (recBuild_cleanup_pwp sE1 hSE1) ?_
              rintro cCln sCln ⟨hOk, hStk0⟩; exact ⟨hOk, 0, hStk0, fun h => absurd rfl h⟩
            · refine pwp_conseq (recBuild_phaseE2_pwp C hGe1 sE1 hOkE1) ?_
              rintro cE2 sE2 (⟨rfl, hSE2⟩ | ⟨rfl, r, hStkR, hStrict⟩)
              · dsimp only; pwp_step
                refine pwp_conseq (recBuild_cleanup_pwp sE2 hSE2) ?_
                rintro cCln sCln ⟨hOk, hStk0⟩; exact ⟨hOk, 0, hStk0, fun h => absurd rfl h⟩
              · exact ⟨Or.inr rfl, r, hStkR, hStrict⟩

/-- **`Call1Ok` Bridge Discharging `hBuildMutualRec` in `MutualFullContracts`** directly from
    real `spec_280` bytecode on `allKernelEnv` / `verifyKernelEnv`! -/
theorem chk_build_mutual_recursor_call1 {env : ModuleEnv} {body : FuncBody}
    (hEnv280 : env FuncId.chk_build_mutual_recursor = some spec_280)
    (hDec280 : Decode.decodeBody spec_280.rawBytes = some body)
    {envV : VEnv} {recMeta : RecDeclMeta} {a0 a1 a2 a3 a4 a5 a6 a7 a8 : UInt32}
    (C : RecBuildContracts env envV recMeta a5) (hGe1 : 1 ≤ a5.toNat)
    (g : Nat → UInt32) (m : ByteMem) :
    Call1Ok env FuncId.chk_build_mutual_recursor [a0, a1, a2, a3, a4, a5, a6, a7, a8] g m
      (fun r _ _ => r ≠ 0 → ValidDeclStrict envV recMeta.toVDecl) :=
  ⟨spec_280, body, hEnv280, hDec280, rfl, rfl,
    chk_build_mutual_recursor_pwp hDec280 C hGe1 g m _ rfl⟩

end Proofs.E4InductQuot
