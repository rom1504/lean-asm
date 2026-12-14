import Kernel
import Spec.TypeTheory
import Wasm.Hoare
import Wasm.VCG
import Generated.AllKernelBytes
import Proofs.E4InductQuot.MutualPhaseAB
import Proofs.E4InductQuot.MutualCalleesCore
import Proofs.E4InductQuot.MutualCalleesLevelCore
import Proofs.E4InductQuot.MutualCalleesLevel
import Proofs.E4InductQuot.MutualCalleesLevelNorm

namespace Proofs.E4InductQuot

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated.All Generated.Vertical

-- =============================================================================
-- 2. `$level_is_geq_core` (`spec_40`, 511 B, 3-phase modular `PWPn`)
-- =============================================================================

private def lvlGeqAInstrs : List Instr := [
  .localGet 0, .localGet 1, .i32Eq, .ifElse .empty [.i32Const 1, .ret] [],
  .localGet 1, .i32Eqz, .ifElse .empty [.i32Const 1, .ret] [],
  .i32Const 0x5000000, .localGet 0, .i32Const 4, .i32Shl, .i32Add, .localSet 2,
  .i32Const 0x5000000, .localGet 1, .i32Const 4, .i32Shl, .i32Add, .localSet 3,
  .localGet 2, .i32Load 2 0, .localSet 4, .localGet 3, .i32Load 2 0, .localSet 5,
  .localGet 4, .i32Const 1, .i32Eq, .localGet 5, .i32Const 1, .i32Eq, .i32And,
  .ifElse .empty [
    .localGet 2, .i32Const 4, .i32Add, .i32Load 2 0,
    .localGet 3, .i32Const 4, .i32Add, .i32Load 2 0,
    .call FuncId.level_is_geq_core, .ret] [],
  .localGet 5, .i32Const 2, .i32Eq,
  .ifElse .empty [
    .localGet 0, .localGet 3, .i32Const 4, .i32Add, .i32Load 2 0, .call FuncId.level_is_geq_core,
    .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
    .localGet 0, .localGet 3, .i32Const 8, .i32Add, .i32Load 2 0, .call FuncId.level_is_geq_core, .ret] []]

private def lvlGeqB1Instrs : List Instr := [
  .localGet 5, .i32Const 1, .i32Eq,
  .ifElse .empty [
    .localGet 1, .call FuncId.level_get_base, .localSet 7,
    .i32Const 0x5000000, .localGet 7, .i32Const 4, .i32Shl, .i32Add, .localSet 10,
    .localGet 10, .i32Load 2 0, .i32Const 2, .i32Eq,
    .ifElse .empty [
      .localGet 1, .call FuncId.level_get_offset, .localSet 9,
      .localGet 0, .localGet 10, .i32Const 4, .i32Add, .i32Load 2 0, .localGet 9,
      .call FuncId.level_mk_succ_n, .call FuncId.level_is_geq_core,
      .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
      .localGet 0, .localGet 10, .i32Const 8, .i32Add, .i32Load 2 0, .localGet 9,
      .call FuncId.level_mk_succ_n, .call FuncId.level_is_geq_core, .ret] []] []]

private def lvlGeqB2Instrs : List Instr := [
  .localGet 5, .i32Const 3, .i32Eq,
  .ifElse .empty [
    .localGet 4, .i32Const 3, .i32Eq,
    .ifElse .empty [
      .localGet 2, .i32Const 4, .i32Add, .i32Load 2 0, .localGet 3, .i32Const 4, .i32Add, .i32Load 2 0,
      .call FuncId.level_is_geq_core,
      .localGet 2, .i32Const 8, .i32Add, .i32Load 2 0, .localGet 3, .i32Const 8, .i32Add, .i32Load 2 0,
      .call FuncId.level_is_geq_core, .i32And, .ifElse .empty [.i32Const 1, .ret] []] [],
    .localGet 0, .localGet 3, .i32Const 4, .i32Add, .i32Load 2 0, .call FuncId.level_is_geq_core,
    .localGet 0, .localGet 3, .i32Const 8, .i32Add, .i32Load 2 0, .call FuncId.level_is_geq_core,
    .i32And, .ifElse .empty [.i32Const 1, .ret] []] []]

private def lvlGeqB3Instrs : List Instr := [
  .localGet 4, .i32Const 2, .i32Eq,
  .ifElse .empty [
    .localGet 2, .i32Const 4, .i32Add, .i32Load 2 0, .localGet 1, .call FuncId.level_is_geq_core,
    .ifElse .empty [.i32Const 1, .ret] [],
    .localGet 2, .i32Const 8, .i32Add, .i32Load 2 0, .localGet 1, .call FuncId.level_is_geq_core, .ret] [],
  .localGet 4, .i32Const 3, .i32Eq,
  .ifElse .empty [
    .localGet 2, .i32Const 8, .i32Add, .i32Load 2 0, .localGet 1, .call FuncId.level_is_geq_core, .ret] []]

private def lvlGeqCInstrs : List Instr := [
  .localGet 0, .call FuncId.level_get_base, .localSet 6,
  .localGet 0, .call FuncId.level_get_offset, .localSet 8,
  .localGet 1, .call FuncId.level_get_base, .localSet 7,
  .localGet 1, .call FuncId.level_get_offset, .localSet 9,
  .localGet 6, .localGet 7, .i32Eq, .ifElse .empty [.localGet 8, .localGet 9, .i32GeU, .ret] [],
  .localGet 7, .i32Eqz, .ifElse .empty [.localGet 8, .localGet 9, .i32GeU, .ifElse .empty [.i32Const 1, .ret] []] [],
  .localGet 8, .i32Const 0, .i32GtU,
  .ifElse .empty [
    .localGet 6, .localGet 1, .call FuncId.level_is_geq_core, .ifElse .empty [.i32Const 1, .ret] [],
    .i32Const 0x5000000, .localGet 6, .i32Const 4, .i32Shl, .i32Add, .localSet 10,
    .localGet 10, .i32Load 2 0, .i32Const 2, .i32Eq,
    .ifElse .empty [
      .localGet 10, .i32Const 4, .i32Add, .i32Load 2 0, .localGet 8, .call FuncId.level_mk_succ_n,
      .localGet 1, .call FuncId.level_is_geq_core, .ifElse .empty [.i32Const 1, .ret] [],
      .localGet 10, .i32Const 8, .i32Add, .i32Load 2 0, .localGet 8, .call FuncId.level_mk_succ_n,
      .localGet 1, .call FuncId.level_is_geq_core, .ret] []] [],
  .i32Const 0]

private def lvlGeqCoreInstrs : List Instr :=
  lvlGeqAInstrs ++ lvlGeqB1Instrs ++ lvlGeqB2Instrs ++ lvlGeqB3Instrs ++ lvlGeqCInstrs

set_option maxRecDepth 4096 in
private theorem decode_level_is_geq_core :
    Decode.decodeBody spec_40.rawBytes = some ⟨9, lvlGeqCoreInstrs⟩ := rfl

private abbrev GeqMidPost : CtrlPred :=
  fun c s' => (c = .ret ∧ ∃ r, s'.stack = [r]) ∨ (c = .normal ∧ s'.stack = [])

private theorem lvlGeqA_pwpn {env n}
    (hEnv40 : env FuncId.level_is_geq_core = some spec_40)
    (ih : ∀ a0 b0 g0 m0, PWPn env n lvlGeqCoreInstrs ⟨initLocals [a0, b0], g0, m0, []⟩
      (FuncPost (fun st' => ∃ r, st'.stack = [r])))
    (s : ByteState) (hS : s.stack = []) :
    PWPn env (n + 1) lvlGeqAInstrs s GeqMidPost := by
  rcases s with ⟨l, g1, m1, stk⟩; subst hS; unfold lvlGeqAInstrs GeqMidPost
  pwpn_step; pwpn_step; pwpn_step; pwpn_step
  · pwpn_step; pwpn_step; exact Or.inl ⟨rfl, 1, rfl⟩
  · pwpn_step; pwpn_step; pwpn_step; pwpn_step
    · pwpn_step; pwpn_step; exact Or.inl ⟨rfl, 1, rfl⟩
    · pwpn_step; pwpn_vcg
      · refine pwpn_call1_rec hEnv40 decode_level_is_geq_core rfl rfl rfl (ih _ _ _ _) ?_
        intro _ _ _; pwpn_step; exact Or.inl ⟨_, rfl⟩
      · refine pwpn_call1_rec hEnv40 decode_level_is_geq_core rfl rfl rfl (ih _ _ _ _) ?_
        intro _ _ _; pwpn_step; pwpn_step
        · pwpn_step; pwpn_step; exact Or.inl ⟨0, rfl⟩
        · pwpn_step; pwpn_vcg
          refine pwpn_call1_rec hEnv40 decode_level_is_geq_core rfl rfl rfl (ih _ _ _ _) ?_
          intro _ _ _; pwpn_step; exact Or.inl ⟨_, rfl⟩

private theorem lvlGeqB1_pwpn {env n}
    (hEnv40 : env FuncId.level_is_geq_core = some spec_40)
    (hBase : ∀ l g m, Call1Ok env FuncId.level_get_base [l] g m (fun _ _ _ => True))
    (hOff : ∀ l g m, Call1Ok env FuncId.level_get_offset [l] g m (fun _ _ _ => True))
    (hSucN : ∀ l k g m, Call1Ok env FuncId.level_mk_succ_n [l, k] g m (fun _ _ _ => True))
    (ih : ∀ a0 b0 g0 m0, PWPn env n lvlGeqCoreInstrs ⟨initLocals [a0, b0], g0, m0, []⟩
      (FuncPost (fun st' => ∃ r, st'.stack = [r])))
    (s : ByteState) (hS : s.stack = []) :
    PWPn env (n + 1) lvlGeqB1Instrs s GeqMidPost := by
  rcases s with ⟨l, g1, m1, stk⟩; subst hS; unfold lvlGeqB1Instrs GeqMidPost; pwpn_vcg
  refine pwpn_call1_of_call1 (args := [_]) rfl (hBase _ _ _) ?_; intro _ _ _ _; pwpn_vcg
  refine pwpn_call1_of_call1 (args := [_]) rfl (hOff _ _ _) ?_; intro _ _ _ _; pwpn_vcg
  refine pwpn_call1_of_call1 (args := [_, _]) rfl (hSucN _ _ _ _) ?_; intro _ _ _ _
  refine pwpn_call1_rec hEnv40 decode_level_is_geq_core rfl rfl rfl (ih _ _ _ _) ?_; intro _ _ _
  pwpn_step; pwpn_step
  · pwpn_step; pwpn_step; exact Or.inl ⟨0, rfl⟩
  · pwpn_step; pwpn_vcg
    refine pwpn_call1_of_call1 (args := [_, _]) rfl (hSucN _ _ _ _) ?_; intro _ _ _ _
    refine pwpn_call1_rec hEnv40 decode_level_is_geq_core rfl rfl rfl (ih _ _ _ _) ?_; intro _ _ _
    pwpn_step; exact Or.inl ⟨_, rfl⟩

private theorem lvlGeqB2_pwpn {env n}
    (hEnv40 : env FuncId.level_is_geq_core = some spec_40)
    (ih : ∀ a0 b0 g0 m0, PWPn env n lvlGeqCoreInstrs ⟨initLocals [a0, b0], g0, m0, []⟩
      (FuncPost (fun st' => ∃ r, st'.stack = [r])))
    (s : ByteState) (hS : s.stack = []) :
    PWPn env (n + 1) lvlGeqB2Instrs s GeqMidPost := by
  rcases s with ⟨l, g1, m1, stk⟩; subst hS; unfold lvlGeqB2Instrs GeqMidPost; pwpn_vcg
  · refine pwpn_call1_rec hEnv40 decode_level_is_geq_core rfl rfl rfl (ih _ _ _ _) ?_; intro _ _ _; pwpn_vcg
    refine pwpn_call1_rec hEnv40 decode_level_is_geq_core rfl rfl rfl (ih _ _ _ _) ?_; intro _ _ _
    pwpn_step; pwpn_step
    · pwpn_step; pwpn_step; exact Or.inl ⟨1, rfl⟩
    · pwpn_step; pwpn_vcg
      refine pwpn_call1_rec hEnv40 decode_level_is_geq_core rfl rfl rfl (ih _ _ _ _) ?_; intro _ _ _; pwpn_vcg
      refine pwpn_call1_rec hEnv40 decode_level_is_geq_core rfl rfl rfl (ih _ _ _ _) ?_; intro _ _ _
      pwpn_step; pwpn_step
      · pwpn_step; pwpn_step; exact Or.inl ⟨1, rfl⟩
      · pwpn_step; pwpn_step; pwpn_step; exact Or.inr ⟨rfl, rfl⟩
  · refine pwpn_call1_rec hEnv40 decode_level_is_geq_core rfl rfl rfl (ih _ _ _ _) ?_; intro _ _ _; pwpn_vcg
    refine pwpn_call1_rec hEnv40 decode_level_is_geq_core rfl rfl rfl (ih _ _ _ _) ?_; intro _ _ _
    pwpn_step; pwpn_step
    · pwpn_step; pwpn_step; exact Or.inl ⟨1, rfl⟩
    · pwpn_step; pwpn_step; pwpn_step; exact Or.inr ⟨rfl, rfl⟩

private theorem lvlGeqB3_pwpn {env n}
    (hEnv40 : env FuncId.level_is_geq_core = some spec_40)
    (ih : ∀ a0 b0 g0 m0, PWPn env n lvlGeqCoreInstrs ⟨initLocals [a0, b0], g0, m0, []⟩
      (FuncPost (fun st' => ∃ r, st'.stack = [r])))
    (s : ByteState) (hS : s.stack = []) :
    PWPn env (n + 1) lvlGeqB3Instrs s GeqMidPost := by
  rcases s with ⟨l, g1, m1, stk⟩; subst hS; unfold lvlGeqB3Instrs GeqMidPost; pwpn_vcg
  · refine pwpn_call1_rec hEnv40 decode_level_is_geq_core rfl rfl rfl (ih _ _ _ _) ?_; intro _ _ _
    pwpn_step
    · pwpn_step; pwpn_step; exact Or.inl ⟨1, rfl⟩
    · pwpn_step; pwpn_vcg
      refine pwpn_call1_rec hEnv40 decode_level_is_geq_core rfl rfl rfl (ih _ _ _ _) ?_; intro _ _ _
      pwpn_step; exact Or.inl ⟨_, rfl⟩
  · refine pwpn_call1_rec hEnv40 decode_level_is_geq_core rfl rfl rfl (ih _ _ _ _) ?_; intro _ _ _
    pwpn_step; exact Or.inl ⟨_, rfl⟩

private theorem lvlGeqC_pwpn {env n}
    (hEnv40 : env FuncId.level_is_geq_core = some spec_40)
    (hBase : ∀ l g m, Call1Ok env FuncId.level_get_base [l] g m (fun _ _ _ => True))
    (hOff : ∀ l g m, Call1Ok env FuncId.level_get_offset [l] g m (fun _ _ _ => True))
    (hSucN : ∀ l k g m, Call1Ok env FuncId.level_mk_succ_n [l, k] g m (fun _ _ _ => True))
    (ih : ∀ a0 b0 g0 m0, PWPn env n lvlGeqCoreInstrs ⟨initLocals [a0, b0], g0, m0, []⟩
      (FuncPost (fun st' => ∃ r, st'.stack = [r])))
    (s : ByteState) (hS : s.stack = []) :
    PWPn env (n + 1) lvlGeqCInstrs s (FuncPost (fun st' => ∃ r, st'.stack = [r])) := by
  have hTail : ∀ s1 : ByteState, s1.stack = [] →
      PWPn env (n + 1) [
        .localGet 8, .i32Const 0, .i32GtU,
        .ifElse .empty [
          .localGet 6, .localGet 1, .call FuncId.level_is_geq_core, .ifElse .empty [.i32Const 1, .ret] [],
          .i32Const 0x5000000, .localGet 6, .i32Const 4, .i32Shl, .i32Add, .localSet 10,
          .localGet 10, .i32Load 2 0, .i32Const 2, .i32Eq,
          .ifElse .empty [
            .localGet 10, .i32Const 4, .i32Add, .i32Load 2 0, .localGet 8, .call FuncId.level_mk_succ_n,
            .localGet 1, .call FuncId.level_is_geq_core, .ifElse .empty [.i32Const 1, .ret] [],
            .localGet 10, .i32Const 8, .i32Add, .i32Load 2 0, .localGet 8, .call FuncId.level_mk_succ_n,
            .localGet 1, .call FuncId.level_is_geq_core, .ret] []] [],
        .i32Const 0] s1 (FuncPost (fun st' => ∃ r, st'.stack = [r])) := by
    intro s1 hS1; rcases s1 with ⟨l1, g2, m2, stk2⟩; subst hS1; unfold FuncPost
    pwpn_step; pwpn_step; pwpn_step; pwpn_step
    · pwpn_step; pwpn_step
      refine pwpn_call1_rec hEnv40 decode_level_is_geq_core rfl rfl rfl (ih _ _ _ _) ?_; intro _ _ _
      pwpn_step
      · pwpn_step; pwpn_step; exact ⟨Or.inr trivial, 1, rfl⟩
      · pwpn_step; pwpn_step; pwpn_step; pwpn_step; pwpn_step; pwpn_step; pwpn_step
        pwpn_step; pwpn_step; pwpn_step; pwpn_step; pwpn_step
        · pwpn_step; pwpn_step; pwpn_step; pwpn_step; pwpn_step
          refine pwpn_call1_of_call1 (args := [_, _]) rfl (hSucN _ _ _ _) ?_; intro _ _ _ _; pwpn_step
          refine pwpn_call1_rec hEnv40 decode_level_is_geq_core rfl rfl rfl (ih _ _ _ _) ?_; intro _ _ _
          pwpn_step
          · pwpn_step; pwpn_step; exact ⟨Or.inr trivial, 1, rfl⟩
          · pwpn_step; pwpn_step; pwpn_step; pwpn_step; pwpn_step; pwpn_step
            refine pwpn_call1_of_call1 (args := [_, _]) rfl (hSucN _ _ _ _) ?_; intro _ _ _ _; pwpn_step
            refine pwpn_call1_rec hEnv40 decode_level_is_geq_core rfl rfl rfl (ih _ _ _ _) ?_; intro _ _ _
            pwpn_step; exact ⟨Or.inr trivial, _, rfl⟩
        · pwpn_step; pwpn_step; pwpn_step; pwpn_step; exact ⟨Or.inl rfl, 0, rfl⟩
    · pwpn_step; pwpn_step; pwpn_step; exact ⟨Or.inl rfl, 0, rfl⟩
  rcases s with ⟨l, g1, m1, stk⟩; subst hS; unfold lvlGeqCInstrs FuncPost; pwpn_vcg
  refine pwpn_call1_of_call1 (args := [_]) rfl (hBase _ _ _) ?_; intro _ _ _ _; pwpn_vcg
  refine pwpn_call1_of_call1 (args := [_]) rfl (hOff _ _ _) ?_; intro _ _ _ _; pwpn_vcg
  refine pwpn_call1_of_call1 (args := [_]) rfl (hBase _ _ _) ?_; intro _ _ _ _; pwpn_vcg
  refine pwpn_call1_of_call1 (args := [_]) rfl (hOff _ _ _) ?_; intro _ _ _ _
  pwpn_step; pwpn_step; pwpn_step; pwpn_step; pwpn_step
  · pwpn_step; pwpn_step; pwpn_step; pwpn_step; exact ⟨Or.inr trivial, _, rfl⟩
  · pwpn_step; pwpn_step; pwpn_step; pwpn_step
    · pwpn_step; pwpn_step; pwpn_step; pwpn_step
      · pwpn_step; pwpn_step; exact ⟨Or.inr trivial, 1, rfl⟩
      · pwpn_step; pwpn_step; exact hTail _ rfl
    · pwpn_step; exact hTail _ rfl

/-- Real-bytecode `Call1Ok` for self-recursive `$level_is_geq_core` (`spec_40`, 511 B) via `PWPn`. -/
theorem level_is_geq_core_call1 {env : ModuleEnv}
    (hEnv4 : env FuncId.set_error = some spec_4)
    (hEnv20 : env FuncId.hash_mix = some spec_20)
    (hEnv24 : env FuncId.rehash_ht = some spec_24)
    (hEnv28 : env FuncId.rehash_level_ht = some spec_28)
    (hEnv29 : env FuncId.level_intern = some spec_29)
    (hEnv30 : env FuncId.level_mk_succ = some spec_30)
    (hEnv36 : env FuncId.level_mk_succ_n = some spec_36)
    (hEnv37 : env FuncId.level_get_base = some spec_37)
    (hEnv38 : env FuncId.level_get_offset = some spec_38)
    (hEnv40 : env FuncId.level_is_geq_core = some spec_40)
    (a b : UInt32) (g : Nat → UInt32) (m : ByteMem) :
    Call1Ok env FuncId.level_is_geq_core [a, b] g m (fun _ _ _ => True) := by
  refine ⟨spec_40, _, hEnv40, decode_level_is_geq_core, rfl, rfl, ?_⟩
  have hSucN := level_mk_succ_n_call1 hEnv4 hEnv20 hEnv24 hEnv28 hEnv29 hEnv30 hEnv36
  have hBase := level_get_base_call1 hEnv37
  have hOff := level_get_offset_call1 hEnv38
  have hAll : ∀ n a0 b0 g0 m0,
      PWPn env n lvlGeqCoreInstrs ⟨initLocals [a0, b0], g0, m0, []⟩
        (FuncPost (fun st' => ∃ r, st'.stack = [r])) := by
    intro n
    induction n with
    | zero => intro _ _ _ _; exact pwpn_zero _ _ _ _
    | succ n ih =>
      intro a0 b0 g0 m0
      simp only [lvlGeqCoreInstrs, List.append_assoc]
      refine pwpn_seq (is1 := lvlGeqAInstrs) (pwpn_conseq (lvlGeqA_pwpn hEnv40 ih _ rfl) ?_)
      rintro c1 s1 (⟨rfl, r, hStk⟩ | ⟨rfl, hS1⟩)
      · exact ⟨Or.inr rfl, r, hStk⟩
      · refine pwpn_seq (is1 := lvlGeqB1Instrs)
          (pwpn_conseq (lvlGeqB1_pwpn hEnv40 hBase hOff hSucN ih s1 hS1) ?_)
        rintro c2 s2 (⟨rfl, r, hStk⟩ | ⟨rfl, hS2⟩)
        · exact ⟨Or.inr rfl, r, hStk⟩
        · refine pwpn_seq (is1 := lvlGeqB2Instrs)
            (pwpn_conseq (lvlGeqB2_pwpn hEnv40 ih s2 hS2) ?_)
          rintro c3 s3 (⟨rfl, r, hStk⟩ | ⟨rfl, hS3⟩)
          · exact ⟨Or.inr rfl, r, hStk⟩
          · refine pwpn_seq (is1 := lvlGeqB3Instrs)
              (pwpn_conseq (lvlGeqB3_pwpn hEnv40 ih s3 hS3) ?_)
            rintro c4 s4 (⟨rfl, r, hStk⟩ | ⟨rfl, hS4⟩)
            · exact ⟨Or.inr rfl, r, hStk⟩
            · exact lvlGeqC_pwpn hEnv40 hBase hOff hSucN ih s4 hS4
  exact pwp_conseq (pwp_iff_forall_pwpn.mpr (fun n => hAll n a b g m))
    (fun _ _ ⟨hOk, r, hS⟩ => ⟨hOk, r, hS, trivial⟩)

-- =============================================================================
-- 3. `$level_is_geq` (`spec_41`, 32 B) & `$level_is_equiv` (`spec_42`, 57 B)
-- =============================================================================

/-- Real-bytecode `Call1Ok` for `$level_is_geq` (`spec_41`, 32 B). -/
theorem level_is_geq_call1 {env : ModuleEnv}
    (hEnv4 : env FuncId.set_error = some spec_4)
    (hEnv20 : env FuncId.hash_mix = some spec_20)
    (hEnv24 : env FuncId.rehash_ht = some spec_24)
    (hEnv28 : env FuncId.rehash_level_ht = some spec_28)
    (hEnv29 : env FuncId.level_intern = some spec_29)
    (hEnv30 : env FuncId.level_mk_succ = some spec_30)
    (hEnv33 : env FuncId.level_is_nonzero = some spec_33)
    (hEnv34 : env FuncId.level_mk_max = some spec_34)
    (hEnv35 : env FuncId.level_mk_imax = some spec_35)
    (hEnv36 : env FuncId.level_mk_succ_n = some spec_36)
    (hEnv37 : env FuncId.level_get_base = some spec_37)
    (hEnv38 : env FuncId.level_get_offset = some spec_38)
    (hEnv39 : env FuncId.level_normalize = some spec_39)
    (hEnv40 : env FuncId.level_is_geq_core = some spec_40)
    (hEnv41 : env FuncId.level_is_geq = some spec_41)
    (a b : UInt32) (g : Nat → UInt32) (m : ByteMem) :
    Call1Ok env FuncId.level_is_geq [a, b] g m (fun _ _ _ => True) := by
  have hDec : Decode.decodeBody spec_41.rawBytes = some ⟨0, [
    .localGet 0, .localGet 1, .i32Eq, .ifElse .empty [.i32Const 1, .ret] [],
    .localGet 1, .i32Eqz, .ifElse .empty [.i32Const 1, .ret] [],
    .localGet 0, .call FuncId.level_normalize,
    .localGet 1, .call FuncId.level_normalize,
    .call FuncId.level_is_geq_core]⟩ := rfl
  refine ⟨spec_41, _, hEnv41, hDec, rfl, rfl, ?_⟩
  have hNorm := level_normalize_call1 hEnv4 hEnv20 hEnv24 hEnv28 hEnv29 hEnv30 hEnv33 hEnv34 hEnv35 hEnv39
  have hCore := level_is_geq_core_call1 hEnv4 hEnv20 hEnv24 hEnv28 hEnv29 hEnv30 hEnv36 hEnv37 hEnv38 hEnv40
  generalize initLocals [a, b] = l0
  dsimp only; unfold FuncPost
  pwp_step; pwp_step; pwp_step; pwp_step
  · pwp_step; pwp_step; exact ⟨Or.inr rfl, 1, rfl, trivial⟩
  · pwp_step; pwp_step; pwp_step; pwp_step
    · pwp_step; pwp_step; exact ⟨Or.inr rfl, 1, rfl, trivial⟩
    · pwp_step; pwp_step
      refine pwp_call1 (args := [_]) rfl (hNorm _ _ _) ?_; intro _ _ _ _; pwp_step
      refine pwp_call1 (args := [_]) rfl (hNorm _ _ _) ?_; intro _ _ _ _
      refine pwp_call1 (args := [_, _]) rfl (hCore _ _ _ _) ?_; intro _ _ _ _
      pwp_step; exact ⟨Or.inl rfl, _, rfl, trivial⟩

/-- Real-bytecode `Call1Ok` for `$level_is_equiv` (`spec_42`, 57 B). -/
theorem level_is_equiv_call1 {env : ModuleEnv}
    (hEnv4 : env FuncId.set_error = some spec_4)
    (hEnv20 : env FuncId.hash_mix = some spec_20)
    (hEnv24 : env FuncId.rehash_ht = some spec_24)
    (hEnv28 : env FuncId.rehash_level_ht = some spec_28)
    (hEnv29 : env FuncId.level_intern = some spec_29)
    (hEnv30 : env FuncId.level_mk_succ = some spec_30)
    (hEnv33 : env FuncId.level_is_nonzero = some spec_33)
    (hEnv34 : env FuncId.level_mk_max = some spec_34)
    (hEnv35 : env FuncId.level_mk_imax = some spec_35)
    (hEnv36 : env FuncId.level_mk_succ_n = some spec_36)
    (hEnv37 : env FuncId.level_get_base = some spec_37)
    (hEnv38 : env FuncId.level_get_offset = some spec_38)
    (hEnv39 : env FuncId.level_normalize = some spec_39)
    (hEnv40 : env FuncId.level_is_geq_core = some spec_40)
    (hEnv42 : env FuncId.level_is_equiv = some spec_42)
    (a b : UInt32) (g : Nat → UInt32) (m : ByteMem) :
    Call1Ok env FuncId.level_is_equiv [a, b] g m (fun _ _ _ => True) := by
  have hDec : Decode.decodeBody spec_42.rawBytes = some ⟨2, [
    .localGet 0, .localGet 1, .i32Eq, .ifElse .empty [.i32Const 1, .ret] [],
    .localGet 0, .call FuncId.level_normalize, .localSet 2,
    .localGet 1, .call FuncId.level_normalize, .localSet 3,
    .localGet 2, .localGet 3, .i32Eq, .ifElse .empty [.i32Const 1, .ret] [],
    .localGet 2, .localGet 3, .call FuncId.level_is_geq_core, .i32Eqz,
    .ifElse .empty [.i32Const 0, .ret] [],
    .localGet 3, .localGet 2, .call FuncId.level_is_geq_core]⟩ := rfl
  refine ⟨spec_42, _, hEnv42, hDec, rfl, rfl, ?_⟩
  have hNorm := level_normalize_call1 hEnv4 hEnv20 hEnv24 hEnv28 hEnv29 hEnv30 hEnv33 hEnv34 hEnv35 hEnv39
  have hCore := level_is_geq_core_call1 hEnv4 hEnv20 hEnv24 hEnv28 hEnv29 hEnv30 hEnv36 hEnv37 hEnv38 hEnv40
  generalize initLocals [a, b] = l0
  dsimp only; unfold FuncPost
  pwp_step; pwp_step; pwp_step; pwp_step
  · pwp_step; pwp_step; exact ⟨Or.inr rfl, 1, rfl, trivial⟩
  · pwp_step; pwp_step
    refine pwp_call1 (args := [_]) rfl (hNorm _ _ _) ?_; intro _ _ _ _
    pwp_step; pwp_step
    refine pwp_call1 (args := [_]) rfl (hNorm _ _ _) ?_; intro _ _ _ _
    pwp_step; pwp_step; pwp_step; pwp_step; pwp_step
    · pwp_step; pwp_step; exact ⟨Or.inr rfl, 1, rfl, trivial⟩
    · pwp_step; pwp_step; pwp_step
      refine pwp_call1 (args := [_, _]) rfl (hCore _ _ _ _) ?_; intro _ _ _ _
      pwp_step; pwp_step
      · pwp_step; pwp_step; exact ⟨Or.inr rfl, 0, rfl, trivial⟩
      · pwp_step; pwp_step; pwp_step
        refine pwp_call1 (args := [_, _]) rfl (hCore _ _ _ _) ?_; intro _ _ _ _
        pwp_step; exact ⟨Or.inl rfl, _, rfl, trivial⟩

end Proofs.E4InductQuot
