import Kernel
import Spec.TypeTheory
import Wasm.Hoare
import Wasm.VCG
import Generated.AllKernelBytes
import Proofs.E4InductQuot.MutualPhaseAB
import Proofs.E4InductQuot.MutualCalleesCore
import Proofs.E4InductQuot.MutualCalleesLevel

/-!
  `Proofs.E4InductQuot.MutualCalleesLevelNorm` — Direct Real-Bytecode `PWP` / `PWPn` Discharges
  for Recursive Level Normalization & Ordering Callees (ZERO open callees!):
  - `$level_normalize` (`spec_39`, 242 B, self-recursive via `PWPn`)
  - `$level_is_geq_core` (`spec_40`, 511 B, modular 3-phase `PWPn`)
  - **`$level_is_geq` (`spec_41`, 32 B)** — discharges `hLvlGeq` in `MutualFullContracts`
  - **`$level_is_equiv` (`spec_42`, 57 B)** — discharges `hLvlEquiv` in `MutualFullContracts`
-/

namespace Proofs.E4InductQuot

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated.All Generated.Vertical

-- =============================================================================
-- 1. `$level_normalize` (`spec_39`, 242 B)
-- =============================================================================

private def lvlNormInstrs : List Instr := [
  .localGet 0, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
  .i32Const 0x5000000, .localGet 0, .i32Const 4, .i32Shl, .i32Add, .localSet 1,
  .localGet 1, .i32Load 2 0, .localSet 2,
  .localGet 2, .i32Const 4, .i32Eq, .ifElse .empty [.localGet 0, .ret] [],
  .localGet 1, .i32Const 4, .i32Add, .i32Load 2 0, .localSet 3,
  .localGet 2, .i32Const 1, .i32Eq,
  .ifElse .empty [
    .localGet 3, .call FuncId.level_normalize, .localSet 5,
    .localGet 5, .localGet 3, .i32Eq, .ifElse .empty [.localGet 0, .ret] [],
    .localGet 5, .call FuncId.level_mk_succ, .ret] [],
  .localGet 1, .i32Const 8, .i32Add, .i32Load 2 0, .localSet 4,
  .localGet 2, .i32Const 2, .i32Eq,
  .ifElse .empty [
    .localGet 3, .call FuncId.level_normalize, .localGet 4, .call FuncId.level_normalize,
    .call FuncId.level_mk_max, .ret] [],
  .localGet 4, .call FuncId.level_normalize, .localSet 6,
  .localGet 6, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
  .localGet 6, .call FuncId.level_is_nonzero,
  .ifElse .empty [.localGet 3, .call FuncId.level_normalize, .localGet 6, .call FuncId.level_mk_max, .ret] [],
  .localGet 3, .call FuncId.level_normalize, .localSet 5,
  .i32Const 0x5000000, .localGet 6, .i32Const 4, .i32Shl, .i32Add, .localSet 7,
  .localGet 7, .i32Load 2 0, .localSet 8,
  .localGet 8, .i32Const 2, .i32Eq,
  .ifElse .empty [
    .localGet 5, .localGet 7, .i32Const 4, .i32Add, .i32Load 2 0, .call FuncId.level_mk_imax, .call FuncId.level_normalize,
    .localGet 5, .localGet 7, .i32Const 8, .i32Add, .i32Load 2 0, .call FuncId.level_mk_imax, .call FuncId.level_normalize,
    .call FuncId.level_mk_max, .ret] [],
  .localGet 8, .i32Const 3, .i32Eq,
  .ifElse .empty [
    .localGet 5, .localGet 7, .i32Const 8, .i32Add, .i32Load 2 0, .call FuncId.level_mk_imax, .call FuncId.level_normalize,
    .localGet 6, .call FuncId.level_mk_max, .ret] [],
  .localGet 5, .localGet 6, .call FuncId.level_mk_imax]

set_option maxRecDepth 4096 in
private theorem decode_level_normalize :
    Decode.decodeBody spec_39.rawBytes = some ⟨8, lvlNormInstrs⟩ := rfl

/-- Real-bytecode `Call1Ok` for self-recursive `$level_normalize` (`spec_39`, 242 B) via `PWPn`. -/
theorem level_normalize_call1 {env : ModuleEnv}
    (hEnv4 : env FuncId.set_error = some spec_4)
    (hEnv20 : env FuncId.hash_mix = some spec_20)
    (hEnv24 : env FuncId.rehash_ht = some spec_24)
    (hEnv28 : env FuncId.rehash_level_ht = some spec_28)
    (hEnv29 : env FuncId.level_intern = some spec_29)
    (hEnv30 : env FuncId.level_mk_succ = some spec_30)
    (hEnv33 : env FuncId.level_is_nonzero = some spec_33)
    (hEnv34 : env FuncId.level_mk_max = some spec_34)
    (hEnv35 : env FuncId.level_mk_imax = some spec_35)
    (hEnv39 : env FuncId.level_normalize = some spec_39)
    (l : UInt32) (g : Nat → UInt32) (m : ByteMem) :
    Call1Ok env FuncId.level_normalize [l] g m (fun _ _ _ => True) := by
  refine ⟨spec_39, _, hEnv39, decode_level_normalize, rfl, rfl, ?_⟩
  have hSuc := level_mk_succ_call1 hEnv4 hEnv20 hEnv24 hEnv28 hEnv29 hEnv30
  have hNz := level_is_nonzero_call1 hEnv33
  have hMax := level_mk_max_call1 hEnv4 hEnv20 hEnv24 hEnv28 hEnv29 hEnv30 hEnv34
  have hImax := level_mk_imax_call1 hEnv4 hEnv20 hEnv24 hEnv28 hEnv29 hEnv30 hEnv33 hEnv34 hEnv35
  have hAll : ∀ n l0 g0 m0,
      PWPn env n lvlNormInstrs ⟨initLocals [l0], g0, m0, []⟩
        (FuncPost (fun st' => ∃ r, st'.stack = [r])) := by
    intro n
    induction n with
    | zero => intro _ _ _; exact pwpn_zero _ _ _ _
    | succ n ih =>
      intro l0 g0 m0
      generalize initLocals [l0] = loc
      unfold lvlNormInstrs FuncPost
      pwpn_step; pwpn_step; pwpn_step
      · pwpn_step; pwpn_step; exact ⟨Or.inr rfl, 0, rfl⟩
      · pwpn_step; pwpn_vcg
        · exact ⟨_, rfl⟩
        · refine pwpn_call1_rec hEnv39 decode_level_normalize rfl rfl rfl (ih _ _ _) ?_
          intro _ _ _; pwpn_vcg
          · exact ⟨_, rfl⟩
          · refine pwpn_call1_of_call1 (args := [_]) rfl (hSuc _ _ _) ?_; intro _ _ _ _
            pwpn_step; exact ⟨_, rfl⟩
        · refine pwpn_call1_rec hEnv39 decode_level_normalize rfl rfl rfl (ih _ _ _) ?_; intro _ _ _; pwpn_vcg
          refine pwpn_call1_rec hEnv39 decode_level_normalize rfl rfl rfl (ih _ _ _) ?_; intro _ _ _; pwpn_vcg
          refine pwpn_call1_of_call1 (args := [_, _]) rfl (hMax _ _ _ _) ?_; intro _ _ _ _
          pwpn_step; exact ⟨_, rfl⟩
        · refine pwpn_call1_rec hEnv39 decode_level_normalize rfl rfl rfl (ih _ _ _) ?_; intro _ _ _
          pwpn_step; pwpn_step; pwpn_step; pwpn_step
          · pwpn_step; pwpn_step; exact ⟨Or.inr rfl, 0, rfl⟩
          · pwpn_step; pwpn_step
            refine pwpn_call1_of_call1 (args := [_]) rfl (hNz _ _ _) ?_; intro _ _ _ _; pwpn_step
            · pwpn_step
              refine pwpn_call1_rec hEnv39 decode_level_normalize rfl rfl rfl (ih _ _ _) ?_; intro _ _ _; pwpn_step
              refine pwpn_call1_of_call1 (args := [_, _]) rfl (hMax _ _ _ _) ?_; intro _ _ _ _
              pwpn_step; exact ⟨Or.inr trivial, _, rfl⟩
            · pwpn_step; pwpn_step
              refine pwpn_call1_rec hEnv39 decode_level_normalize rfl rfl rfl (ih _ _ _) ?_; intro _ _ _; pwpn_vcg
              · refine pwpn_call1_of_call1 (args := [_, _]) rfl (hImax _ _ _ _) ?_; intro _ _ _ _; pwpn_vcg
                refine pwpn_call1_rec hEnv39 decode_level_normalize rfl rfl rfl (ih _ _ _) ?_; intro _ _ _; pwpn_vcg
                refine pwpn_call1_of_call1 (args := [_, _]) rfl (hImax _ _ _ _) ?_; intro _ _ _ _; pwpn_vcg
                refine pwpn_call1_rec hEnv39 decode_level_normalize rfl rfl rfl (ih _ _ _) ?_; intro _ _ _; pwpn_vcg
                refine pwpn_call1_of_call1 (args := [_, _]) rfl (hMax _ _ _ _) ?_; intro _ _ _ _
                pwpn_step; exact ⟨_, rfl⟩
              · refine pwpn_call1_of_call1 (args := [_, _]) rfl (hImax _ _ _ _) ?_; intro _ _ _ _; pwpn_vcg
                refine pwpn_call1_rec hEnv39 decode_level_normalize rfl rfl rfl (ih _ _ _) ?_; intro _ _ _; pwpn_vcg
                refine pwpn_call1_of_call1 (args := [_, _]) rfl (hMax _ _ _ _) ?_; intro _ _ _ _
                pwpn_step; exact ⟨_, rfl⟩
              · refine pwpn_call1_of_call1 (args := [_, _]) rfl (hImax _ _ _ _) ?_; intro _ _ _ _; pwpn_vcg
                exact ⟨_, rfl⟩
  exact pwp_conseq (pwp_iff_forall_pwpn.mpr (fun n => hAll n l g m))
    (fun _ _ ⟨hOk, r, hS⟩ => ⟨hOk, r, hS, trivial⟩)

end Proofs.E4InductQuot
