import Kernel
import Spec.TypeTheory
import Wasm.Hoare
import Wasm.VCG
import Generated.AllKernelBytes
import Proofs.E4InductQuot.MutualPhaseAB
import Proofs.E4InductQuot.MutualCalleesCore
import Proofs.E4InductQuot.MutualCalleesLevelCore

namespace Proofs.E4InductQuot

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated.All Generated.Vertical

private def lvlNonzeroInstrs : List Instr := [
  .i32Const 0x5000000, .localGet 0, .i32Const 4, .i32Shl, .i32Add, .localSet 1,
  .localGet 1, .i32Load 2 0, .localSet 2,
  .localGet 2, .i32Const 1, .i32Eq, .ifElse .empty [.i32Const 1, .ret] [],
  .localGet 2, .i32Const 2, .i32Eq,
  .ifElse .empty [
    .localGet 1, .i32Const 4, .i32Add, .i32Load 2 0, .call FuncId.level_is_nonzero,
    .ifElse .empty [.i32Const 1, .ret] [],
    .localGet 1, .i32Const 8, .i32Add, .i32Load 2 0, .call FuncId.level_is_nonzero, .ret] [],
  .localGet 2, .i32Const 3, .i32Eq,
  .ifElse .empty [.localGet 1, .i32Const 8, .i32Add, .i32Load 2 0, .call FuncId.level_is_nonzero, .ret] [],
  .i32Const 0]

private theorem decode_level_is_nonzero :
    Decode.decodeBody spec_33.rawBytes = some ⟨2, lvlNonzeroInstrs⟩ := rfl

/-- Real-bytecode `Call1Ok` for self-recursive `$level_is_nonzero` (`spec_33`, 91 B) via `PWPn`. -/
theorem level_is_nonzero_call1 {env : ModuleEnv}
    (hEnv33 : env FuncId.level_is_nonzero = some spec_33)
    (l : UInt32) (g : Nat → UInt32) (m : ByteMem) :
    Call1Ok env FuncId.level_is_nonzero [l] g m (fun _ _ _ => True) := by
  refine ⟨spec_33, _, hEnv33, decode_level_is_nonzero, rfl, rfl, ?_⟩
  have hAll : ∀ n l0 g0 m0,
      PWPn env n lvlNonzeroInstrs
        ⟨initLocals [l0], g0, m0, []⟩ (FuncPost (fun st' => ∃ r, st'.stack = [r])) := by
    intro n
    induction n with
    | zero => intro _ _ _; exact pwpn_zero _ _ _ _
    | succ n ih =>
      intro l0 g0 m0
      generalize initLocals [l0] = loc
      unfold lvlNonzeroInstrs FuncPost
      pwpn_step; pwpn_step; pwpn_step; pwpn_step; pwpn_step; pwpn_step
      pwpn_step; pwpn_step; pwpn_step
      pwpn_step; pwpn_step; pwpn_step; pwpn_step
      · pwpn_step; pwpn_step; exact ⟨Or.inr rfl, 1, rfl⟩
      · pwpn_step; pwpn_step; pwpn_step; pwpn_step; pwpn_step
        · pwpn_step; pwpn_step; pwpn_step; pwpn_step
          refine pwpn_call1_rec hEnv33 decode_level_is_nonzero rfl rfl rfl (ih _ _ _) ?_
          intro _ _ _; pwpn_step
          · pwpn_step; pwpn_step; exact ⟨Or.inr trivial, 1, rfl⟩
          · pwpn_step; pwpn_step; pwpn_step; pwpn_step; pwpn_step
            refine pwpn_call1_rec hEnv33 decode_level_is_nonzero rfl rfl rfl (ih _ _ _) ?_
            intro _ _ _; pwpn_step; exact ⟨Or.inr trivial, _, rfl⟩
        · pwpn_step; pwpn_step; pwpn_step; pwpn_step; pwpn_step
          · pwpn_step; pwpn_step; pwpn_step; pwpn_step
            refine pwpn_call1_rec hEnv33 decode_level_is_nonzero rfl rfl rfl (ih _ _ _) ?_
            intro _ _ _; pwpn_step; exact ⟨Or.inr trivial, _, rfl⟩
          · pwpn_step; pwpn_step; pwpn_step; exact ⟨Or.inl rfl, 0, rfl⟩
  exact pwp_conseq (pwp_iff_forall_pwpn.mpr (fun n => hAll n l g m))
    (fun _ _ ⟨hOk, r, hS⟩ => ⟨hOk, r, hS, trivial⟩)

private def lvlMaxInstrs : List Instr := [
  .localGet 0, .i32Eqz, .ifElse .empty [.localGet 1, .ret] [],
  .localGet 1, .i32Eqz, .ifElse .empty [.localGet 0, .ret] [],
  .localGet 0, .localGet 1, .i32Eq, .ifElse .empty [.localGet 0, .ret] [],
  .i32Const 0x5000000, .localGet 0, .i32Const 4, .i32Shl, .i32Add, .localSet 2,
  .i32Const 0x5000000, .localGet 1, .i32Const 4, .i32Shl, .i32Add, .localSet 3,
  .localGet 2, .i32Load 2 0, .i32Const 1, .i32Eq,
  .localGet 3, .i32Load 2 0, .i32Const 1, .i32Eq, .i32And,
  .ifElse .empty [
    .localGet 2, .i32Const 4, .i32Add, .i32Load 2 0,
    .localGet 3, .i32Const 4, .i32Add, .i32Load 2 0,
    .call FuncId.level_mk_max, .call FuncId.level_mk_succ, .ret] [],
  .i32Const 2, .localGet 0, .localGet 1, .call FuncId.level_intern]

private theorem decode_level_mk_max :
    Decode.decodeBody spec_34.rawBytes = some ⟨2, lvlMaxInstrs⟩ := rfl

/-- Real-bytecode `Call1Ok` for self-recursive `$level_mk_max` (`spec_34`, 108 B) via `PWPn`. -/
theorem level_mk_max_call1 {env : ModuleEnv}
    (hEnv4 : env FuncId.set_error = some spec_4)
    (hEnv20 : env FuncId.hash_mix = some spec_20)
    (hEnv24 : env FuncId.rehash_ht = some spec_24)
    (hEnv28 : env FuncId.rehash_level_ht = some spec_28)
    (hEnv29 : env FuncId.level_intern = some spec_29)
    (hEnv30 : env FuncId.level_mk_succ = some spec_30)
    (hEnv34 : env FuncId.level_mk_max = some spec_34)
    (a b : UInt32) (g : Nat → UInt32) (m : ByteMem) :
    Call1Ok env FuncId.level_mk_max [a, b] g m (fun _ _ _ => True) := by
  refine ⟨spec_34, _, hEnv34, decode_level_mk_max, rfl, rfl, ?_⟩
  have hInt := level_intern_call1 hEnv4 hEnv20 hEnv24 hEnv28 hEnv29
  have hSuc := level_mk_succ_call1 hEnv4 hEnv20 hEnv24 hEnv28 hEnv29 hEnv30
  have hAll : ∀ n a0 b0 g0 m0,
      PWPn env n lvlMaxInstrs
        ⟨initLocals [a0, b0], g0, m0, []⟩ (FuncPost (fun st' => ∃ r, st'.stack = [r])) := by
    intro n
    induction n with
    | zero => intro _ _ _ _; exact pwpn_zero _ _ _ _
    | succ n ih =>
      intro a0 b0 g0 m0
      generalize initLocals [a0, b0] = loc
      unfold lvlMaxInstrs FuncPost; pwpn_vcg
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
      · refine pwpn_call1_rec hEnv34 decode_level_mk_max rfl rfl rfl (ih _ _ _ _) ?_
        intro _ _ _
        refine pwpn_call1_of_call1 (args := [_]) rfl (hSuc _ _ _) ?_
        intro _ _ _ _; pwpn_vcg; exact ⟨_, rfl⟩
      · refine pwpn_call1_of_call1 (args := [2, _, _]) rfl (hInt _ _ _ _ _) ?_
        intro _ _ _ _; pwpn_vcg; exact ⟨_, rfl⟩
  exact pwp_conseq (pwp_iff_forall_pwpn.mpr (fun n => hAll n a b g m))
    (fun _ _ ⟨hOk, r, hS⟩ => ⟨hOk, r, hS, trivial⟩)

private theorem decode_level_mk_imax :
    Decode.decodeBody spec_35.rawBytes = some ⟨1, [
      .localGet 1, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
      .localGet 1, .call FuncId.level_is_nonzero,
      .ifElse .empty [.localGet 0, .localGet 1, .call FuncId.level_mk_max, .ret] [],
      .localGet 0, .i32Eqz, .ifElse .empty [.localGet 1, .ret] [],
      .i32Const 0x5000000, .localGet 0, .i32Const 4, .i32Shl, .i32Add, .localSet 2,
      .localGet 2, .i32Load 2 0, .i32Const 1, .i32Eq,
      .localGet 2, .i32Const 4, .i32Add, .i32Load 2 0, .i32Eqz, .i32And,
      .ifElse .empty [.localGet 1, .ret] [],
      .localGet 0, .localGet 1, .i32Eq, .ifElse .empty [.localGet 0, .ret] [],
      .i32Const 3, .localGet 0, .localGet 1, .call FuncId.level_intern]⟩ := rfl

/-- Real-bytecode `Call1Ok` for `$level_mk_imax` (`spec_35`, 92 B). -/
theorem level_mk_imax_call1 {env : ModuleEnv}
    (hEnv4 : env FuncId.set_error = some spec_4)
    (hEnv20 : env FuncId.hash_mix = some spec_20)
    (hEnv24 : env FuncId.rehash_ht = some spec_24)
    (hEnv28 : env FuncId.rehash_level_ht = some spec_28)
    (hEnv29 : env FuncId.level_intern = some spec_29)
    (hEnv30 : env FuncId.level_mk_succ = some spec_30)
    (hEnv33 : env FuncId.level_is_nonzero = some spec_33)
    (hEnv34 : env FuncId.level_mk_max = some spec_34)
    (hEnv35 : env FuncId.level_mk_imax = some spec_35)
    (a b : UInt32) (g : Nat → UInt32) (m : ByteMem) :
    Call1Ok env FuncId.level_mk_imax [a, b] g m (fun _ _ _ => True) := by
  refine ⟨spec_35, _, hEnv35, decode_level_mk_imax, rfl, rfl, ?_⟩
  have hInt := level_intern_call1 hEnv4 hEnv20 hEnv24 hEnv28 hEnv29
  have hNz := level_is_nonzero_call1 hEnv33
  have hMax := level_mk_max_call1 hEnv4 hEnv20 hEnv24 hEnv28 hEnv29 hEnv30 hEnv34
  generalize initLocals [a, b] = l0
  dsimp only; unfold FuncPost
  pwp_step; pwp_step; pwp_step
  · pwp_step; pwp_step; exact ⟨Or.inr rfl, 0, rfl, trivial⟩
  · pwp_step; pwp_step
    refine pwp_call1 (args := [_]) rfl (hNz _ _ _) ?_; intro _ _ _ _
    pwp_step
    · pwp_step; pwp_step
      refine pwp_call1 (args := [_, _]) rfl (hMax _ _ _ _) ?_; intro _ _ _ _
      pwp_step; exact ⟨Or.inr trivial, _, rfl, trivial⟩
    · pwp_step; pwp_vcg
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
      · refine pwp_call1 (args := [3, _, _]) rfl (hInt _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
        exact ⟨_, rfl⟩

/-- Real-bytecode `Call1Ok` for `$level_mk_succ_n` (`spec_36`, 30 B). -/
theorem level_mk_succ_n_call1 {env : ModuleEnv}
    (hEnv4 : env FuncId.set_error = some spec_4)
    (hEnv20 : env FuncId.hash_mix = some spec_20)
    (hEnv24 : env FuncId.rehash_ht = some spec_24)
    (hEnv28 : env FuncId.rehash_level_ht = some spec_28)
    (hEnv29 : env FuncId.level_intern = some spec_29)
    (hEnv30 : env FuncId.level_mk_succ = some spec_30)
    (hEnv36 : env FuncId.level_mk_succ_n = some spec_36)
    (l n : UInt32) (g : Nat → UInt32) (m : ByteMem) :
    Call1Ok env FuncId.level_mk_succ_n [l, n] g m (fun _ _ _ => True) := by
  have hDec : Decode.decodeBody spec_36.rawBytes = some ⟨0, [
    .block .empty [.loop .empty [
      .localGet 1, .i32Eqz, .brIf 1,
      .localGet 0, .call FuncId.level_mk_succ, .localSet 0,
      .localGet 1, .i32Const 1, .i32Sub, .localSet 1, .br 0]],
    .localGet 0]⟩ := rfl
  refine ⟨spec_36, _, hEnv36, hDec, rfl, rfl, ?_⟩
  have hSuc := level_mk_succ_call1 hEnv4 hEnv20 hEnv24 hEnv28 hEnv29 hEnv30
  generalize initLocals [l, n] = l0
  dsimp only; unfold FuncPost; pwp_vcg
  pwp_loop (fun s => s.stack = [])
  · rfl
  · intro s1 hS1; rcases s1 with ⟨l1, g2, m2, stk2⟩; subst hS1; pwp_vcg
    · pwp_vcg; exact ⟨_, rfl⟩
    · refine pwp_call1 (args := [_]) rfl (hSuc _ _ _) ?_; intro _ _ _ _; pwp_vcg

/-- Real-bytecode `Call1Ok` for `$level_get_base` (`spec_37`, 45 B). -/
theorem level_get_base_call1 {env : ModuleEnv}
    (hEnv37 : env FuncId.level_get_base = some spec_37)
    (l : UInt32) (g : Nat → UInt32) (m : ByteMem) :
    Call1Ok env FuncId.level_get_base [l] g m (fun _ _ _ => True) := by
  have hDec : Decode.decodeBody spec_37.rawBytes = some ⟨1, [
    .loop .empty [
      .i32Const 0x5000000, .localGet 0, .i32Const 4, .i32Shl, .i32Add, .localSet 1,
      .localGet 1, .i32Load 2 0, .i32Const 1, .i32Eq,
      .ifElse .empty [.localGet 1, .i32Const 4, .i32Add, .i32Load 2 0, .localSet 0, .br 1] []],
    .localGet 0]⟩ := rfl
  refine ⟨spec_37, _, hEnv37, hDec, rfl, rfl, ?_⟩
  generalize initLocals [l] = l0
  dsimp only; unfold FuncPost; pwp_vcg
  pwp_loop (fun s => s.stack = [])
  · rfl
  · intro s1 hS1; rcases s1 with ⟨l1, g2, m2, stk2⟩; subst hS1; pwp_vcg
    pwp_vcg; exact ⟨_, rfl⟩

/-- Real-bytecode `Call1Ok` for `$level_get_offset` (`spec_38`, 52 B). -/
theorem level_get_offset_call1 {env : ModuleEnv}
    (hEnv38 : env FuncId.level_get_offset = some spec_38)
    (l : UInt32) (g : Nat → UInt32) (m : ByteMem) :
    Call1Ok env FuncId.level_get_offset [l] g m (fun _ _ _ => True) := by
  have hDec : Decode.decodeBody spec_38.rawBytes = some ⟨2, [
    .loop .empty [
      .i32Const 0x5000000, .localGet 0, .i32Const 4, .i32Shl, .i32Add, .localSet 1,
      .localGet 1, .i32Load 2 0, .i32Const 1, .i32Eq,
      .ifElse .empty [
        .localGet 1, .i32Const 4, .i32Add, .i32Load 2 0, .localSet 0,
        .localGet 2, .i32Const 1, .i32Add, .localSet 2, .br 1] []],
    .localGet 2]⟩ := rfl
  refine ⟨spec_38, _, hEnv38, hDec, rfl, rfl, ?_⟩
  generalize initLocals [l] = l0
  dsimp only; unfold FuncPost; pwp_vcg
  pwp_loop (fun s => s.stack = [])
  · rfl
  · intro s1 hS1; rcases s1 with ⟨l1, g2, m2, stk2⟩; subst hS1; pwp_vcg
    pwp_vcg; exact ⟨_, rfl⟩

end Proofs.E4InductQuot
