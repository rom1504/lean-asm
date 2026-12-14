import Kernel
import Spec.TypeTheory
import Wasm.Hoare
import Wasm.VCG
import Generated.AllKernelBytes
import Proofs.E4InductQuot.MutualPhaseAB
import Proofs.E4InductQuot.MutualCalleesCore
import Proofs.E4InductQuot.MutualCalleesLctx
import Proofs.E4InductQuot.MutualCalleesHash

namespace Proofs.E4InductQuot

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated.All Generated.Vertical

set_option maxRecDepth 4096 in
private theorem decode_name_mk_str :
    Decode.decodeBody spec_26.rawBytes = some ⟨7, [
      .i32Const 1, .localGet 0, .call FuncId.hash_mix, .localSet 2,
      .localGet 2, .localGet 1, .call FuncId.str_hash, .call FuncId.hash_mix, .localSet 2,
      .globalGet 17, .localSet 3, .localGet 2, .localGet 3, .i32And, .localSet 4,
      .localGet 4, .i32Const 0x3fffff, .i32Eq, .ifElse .empty [.i32Const 0, .localSet 4] [],
      .loop .empty [
        .i32Const 0x4000000, .localGet 4, .i32Const 2, .i32Shl, .i32Add, .localSet 5,
        .localGet 5, .i32Load 2 0, .localSet 6,
        .localGet 6, .i32Eqz,
        .ifElse .empty [
          .globalGet 1, .localSet 8,
          .localGet 8, .i32Const 0x1ffffe, .i32Eq,
          .ifElse .empty [.i32Const 0x4600000, .localSet 8]
            [.localGet 8, .i32Const 0x46ffff0, .i32GeU,
             .ifElse .empty [.i32Const 1, .localGet 8, .i32Const 1, .call FuncId.set_error, .i32Const 0, .ret] []],
          .localGet 8, .i32Const 1, .i32Add, .globalSet 1,
          .i32Const 0x2000000, .localGet 8, .i32Const 4, .i32Shl, .i32Add, .localSet 7,
          .localGet 7, .i32Const 1, .i32Store 2 0,
          .localGet 7, .i32Const 4, .i32Add, .localGet 0, .i32Store 2 0,
          .localGet 7, .i32Const 8, .i32Add, .localGet 1, .i32Store 2 0,
          .localGet 7, .i32Const 12, .i32Add, .localGet 2, .i32Store 2 0,
          .globalGet 1, .i32Const 1, .i32Shl, .localGet 3, .i32GeU,
          .localGet 3, .i32Const 0x3fffff, .i32LtU, .i32And,
          .ifElse .empty [.call FuncId.rehash_name_ht] [.localGet 5, .localGet 8, .i32Store 2 0],
          .localGet 8, .ret] [],
        .i32Const 0x2000000, .localGet 6, .i32Const 4, .i32Shl, .i32Add, .localSet 7,
        .localGet 7, .i32Load 2 0, .i32Const 1, .i32Eq,
        .localGet 7, .i32Const 4, .i32Add, .i32Load 2 0, .localGet 0, .i32Eq, .i32And,
        .ifElse .empty [
          .localGet 7, .i32Const 8, .i32Add, .i32Load 2 0, .localGet 1, .call FuncId.str_eq,
          .ifElse .empty [.localGet 6, .ret] []] [],
        .localGet 4, .i32Const 1, .i32Add, .localGet 3, .i32And, .localSet 4,
        .localGet 4, .i32Const 0x3fffff, .i32Eq, .ifElse .empty [.i32Const 0, .localSet 4] [],
        .br 0],
      .i32Const 0]⟩ := rfl

/-- Real-bytecode `Call1Ok` for `$name_mk_str` (`spec_26`, 295 B). -/
theorem name_mk_str_call1 {env : ModuleEnv}
    (hEnv4 : env FuncId.set_error = some spec_4)
    (hEnv20 : env FuncId.hash_mix = some spec_20)
    (hEnv22 : env FuncId.str_hash = some spec_22)
    (hEnv23 : env FuncId.str_eq = some spec_23)
    (hEnv24 : env FuncId.rehash_ht = some spec_24)
    (hEnv25 : env FuncId.rehash_name_ht = some spec_25)
    (hEnv26 : env FuncId.name_mk_str = some spec_26)
    (parent strOff : UInt32) (g : Nat → UInt32) (m : ByteMem) :
    Call1Ok env FuncId.name_mk_str [parent, strOff] g m (fun _ _ _ => True) := by
  refine ⟨spec_26, _, hEnv26, decode_name_mk_str, rfl, rfl, ?_⟩
  have hErr := set_error_call0 hEnv4
  have hMix := hash_mix_call1 hEnv20
  have hSH := str_hash_call1 hEnv22
  have hSE := str_eq_call1 hEnv23
  have hReh := rehash_name_ht_call0 hEnv24 hEnv25
  have hInsertTail : ∀ (s : ByteState), s.stack = [] →
      PWP env [
        .localGet 8, .i32Const 1, .i32Add, .globalSet 1,
        .i32Const 0x2000000, .localGet 8, .i32Const 4, .i32Shl, .i32Add, .localSet 7,
        .localGet 7, .i32Const 1, .i32Store 2 0,
        .localGet 7, .i32Const 4, .i32Add, .localGet 0, .i32Store 2 0,
        .localGet 7, .i32Const 8, .i32Add, .localGet 1, .i32Store 2 0,
        .localGet 7, .i32Const 12, .i32Add, .localGet 2, .i32Store 2 0,
        .globalGet 1, .i32Const 1, .i32Shl, .localGet 3, .i32GeU,
        .localGet 3, .i32Const 0x3fffff, .i32LtU, .i32And,
        .ifElse .empty [.call FuncId.rehash_name_ht] [.localGet 5, .localGet 8, .i32Store 2 0],
        .localGet 8, .ret] s (fun c st' => c = .ret ∧ ∃ r, st'.stack = [r]) := by
    intro s hS; rcases s with ⟨l, g1, m1, stk⟩; subst hS; pwp_vcg
    · refine pwp_call0 (args := []) rfl (hReh _ _) ?_; intro _ _ _
      pwp_step; pwp_step; pwp_step; exact ⟨rfl, _, rfl⟩
    · exact ⟨_, rfl⟩
  have hLoop : ∀ (s : ByteState), s.stack = [] →
      PWP env [
        .loop .empty [
          .i32Const 0x4000000, .localGet 4, .i32Const 2, .i32Shl, .i32Add, .localSet 5,
          .localGet 5, .i32Load 2 0, .localSet 6,
          .localGet 6, .i32Eqz,
          .ifElse .empty [
            .globalGet 1, .localSet 8,
            .localGet 8, .i32Const 0x1ffffe, .i32Eq,
            .ifElse .empty [.i32Const 0x4600000, .localSet 8]
              [.localGet 8, .i32Const 0x46ffff0, .i32GeU,
               .ifElse .empty [.i32Const 1, .localGet 8, .i32Const 1, .call FuncId.set_error, .i32Const 0, .ret] []],
            .localGet 8, .i32Const 1, .i32Add, .globalSet 1,
            .i32Const 0x2000000, .localGet 8, .i32Const 4, .i32Shl, .i32Add, .localSet 7,
            .localGet 7, .i32Const 1, .i32Store 2 0,
            .localGet 7, .i32Const 4, .i32Add, .localGet 0, .i32Store 2 0,
            .localGet 7, .i32Const 8, .i32Add, .localGet 1, .i32Store 2 0,
            .localGet 7, .i32Const 12, .i32Add, .localGet 2, .i32Store 2 0,
            .globalGet 1, .i32Const 1, .i32Shl, .localGet 3, .i32GeU,
            .localGet 3, .i32Const 0x3fffff, .i32LtU, .i32And,
            .ifElse .empty [.call FuncId.rehash_name_ht] [.localGet 5, .localGet 8, .i32Store 2 0],
            .localGet 8, .ret] [],
          .i32Const 0x2000000, .localGet 6, .i32Const 4, .i32Shl, .i32Add, .localSet 7,
          .localGet 7, .i32Load 2 0, .i32Const 1, .i32Eq,
          .localGet 7, .i32Const 4, .i32Add, .i32Load 2 0, .localGet 0, .i32Eq, .i32And,
          .ifElse .empty [
            .localGet 7, .i32Const 8, .i32Add, .i32Load 2 0, .localGet 1, .call FuncId.str_eq,
            .ifElse .empty [.localGet 6, .ret] []] [],
          .localGet 4, .i32Const 1, .i32Add, .localGet 3, .i32And, .localSet 4,
          .localGet 4, .i32Const 0x3fffff, .i32Eq, .ifElse .empty [.i32Const 0, .localSet 4] [],
          .br 0],
        .i32Const 0] s (fun c st' => (c = .normal ∨ c = .ret) ∧ ∃ r, st'.stack = [r]) := by
    intro s hS; rcases s with ⟨l, g1, m1, stk⟩; subst hS; pwp_vcg
    pwp_loop (fun s => s.stack = [])
    · rfl
    · intro s1 hS1; rcases s1 with ⟨l1, g2, m2, stk2⟩; subst hS1
      pwp_step; pwp_step; pwp_step; pwp_step; pwp_step; pwp_step; pwp_step; pwp_step; pwp_step
      pwp_step; pwp_step; pwp_step
      · pwp_step; pwp_step; pwp_step; pwp_step; pwp_step; pwp_step
        · pwp_step; pwp_step; pwp_step
          exact pwp_conseq (hInsertTail _ rfl) (by rintro _ s2 ⟨rfl, r, h⟩; exact ⟨Or.inr trivial, r, h⟩)
        · pwp_step; pwp_step; pwp_step; pwp_step
          · pwp_step; pwp_step; pwp_step
            refine pwp_call0 (args := [1, _, 1]) rfl (hErr _ _ _ _ _) ?_; intro _ _ _
            pwp_step; pwp_step; exact ⟨Or.inr trivial, 0, rfl⟩
          · pwp_step; pwp_step
            exact pwp_conseq (hInsertTail _ rfl) (by rintro _ s2 ⟨rfl, r, h⟩; exact ⟨Or.inr trivial, r, h⟩)
      · pwp_step; pwp_vcg
        refine pwp_call1 (args := [_, _]) rfl (hSE _ _ _ _) ?_; intro _ _ _ _
        pwp_step
        · pwp_step; pwp_step; exact ⟨_, rfl⟩
        · pwp_step; pwp_vcg
  generalize initLocals [parent, strOff] = l0
  dsimp only; unfold FuncPost
  refine pwp_conseq (Q1 := fun c st' => (c = .normal ∨ c = .ret) ∧ ∃ r, st'.stack = [r]) ?_
    (fun _ _ ⟨hOk, r, hS⟩ => ⟨hOk, r, hS, trivial⟩)
  refine pwp_seq (is1 := [
    .i32Const 1, .localGet 0, .call FuncId.hash_mix, .localSet 2,
    .localGet 2, .localGet 1, .call FuncId.str_hash, .call FuncId.hash_mix, .localSet 2,
    .globalGet 17, .localSet 3, .localGet 2, .localGet 3, .i32And, .localSet 4,
    .localGet 4, .i32Const 0x3fffff, .i32Eq, .ifElse .empty [.i32Const 0, .localSet 4] []])
    (pwp_conseq (Q1 := fun c s' => c = .normal ∧ s'.stack = []) ?_ ?_)
  · pwp_vcg
    refine pwp_call1 (args := [1, _]) rfl (hMix _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
    refine pwp_call1 (args := [_]) rfl (hSH _ _ _) ?_; intro _ _ _ _; pwp_vcg
    refine pwp_call1 (args := [_, _]) rfl (hMix _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
  · rintro c s ⟨rfl, hS⟩; exact hLoop s hS

/-- Real-bytecode `Call1Ok` for `$chk_mk_name_u32x2` (`spec_221`, 68 B). -/
theorem chk_mk_name_u32x2_call1 {env : ModuleEnv}
    (hEnv4 : env FuncId.set_error = some spec_4)
    (hEnv15 : env FuncId.str_intern = some spec_15)
    (hEnv20 : env FuncId.hash_mix = some spec_20)
    (hEnv22 : env FuncId.str_hash = some spec_22)
    (hEnv23 : env FuncId.str_eq = some spec_23)
    (hEnv24 : env FuncId.rehash_ht = some spec_24)
    (hEnv25 : env FuncId.rehash_name_ht = some spec_25)
    (hEnv26 : env FuncId.name_mk_str = some spec_26)
    (hEnv221 : env FuncId.chk_mk_name_u32x2 = some spec_221)
    (base w0 w1 len : UInt32) (g : Nat → UInt32) (m : ByteMem) :
    Call1Ok env FuncId.chk_mk_name_u32x2 [base, w0, w1, len] g m (fun _ _ _ => True) := by
  have hDec : Decode.decodeBody spec_221.rawBytes = some ⟨2, [
    .globalGet 10, .localSet 4,
    .localGet 4, .i32Const 0x3bffffe0, .i32GeU,
    .ifElse .empty [.i32Const 13, .localGet 4, .i32Const 0, .call FuncId.set_error, .i32Const 0, .ret] [],
    .localGet 4, .localGet 1, .i32Store 2 0,
    .localGet 4, .localGet 2, .i32Store 2 4,
    .localGet 4, .localGet 3, .call FuncId.str_intern, .localSet 5,
    .localGet 5, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
    .localGet 0, .localGet 5, .call FuncId.name_mk_str]⟩ := rfl
  refine ⟨spec_221, _, hEnv221, hDec, rfl, rfl, ?_⟩
  have hErr := set_error_call0 hEnv4
  have hStr := str_intern_call1 hEnv4 hEnv15
  have hNm := name_mk_str_call1 hEnv4 hEnv20 hEnv22 hEnv23 hEnv24 hEnv25 hEnv26
  generalize initLocals [base, w0, w1, len] = l0
  dsimp only; unfold FuncPost; pwp_vcg
  · refine pwp_call0 (args := [13, _, 0]) rfl (hErr _ _ _ _ _) ?_; intro _ _ _
    pwp_step; pwp_step; exact ⟨0, rfl⟩
  · refine pwp_call1 (args := [_, _]) rfl (hStr _ _ _ _) ?_; intro _ _ _ _
    pwp_step; pwp_step; pwp_step; pwp_step
    · pwp_step; pwp_step; exact ⟨Or.inr rfl, 0, rfl⟩
    · pwp_step; pwp_step; pwp_step
      refine pwp_call1 (args := [_, _]) rfl (hNm _ _ _ _) ?_; intro _ _ _ _
      pwp_step; exact ⟨Or.inl rfl, _, rfl⟩

/-- Real-bytecode `Call1Ok` for `$chk_fresh_u_name` (`spec_272`, 114 B). -/
theorem chk_fresh_u_name_call1 {env : ModuleEnv}
    (hEnv4 : env FuncId.set_error = some spec_4)
    (hEnv15 : env FuncId.str_intern = some spec_15)
    (hEnv20 : env FuncId.hash_mix = some spec_20)
    (hEnv22 : env FuncId.str_hash = some spec_22)
    (hEnv23 : env FuncId.str_eq = some spec_23)
    (hEnv24 : env FuncId.rehash_ht = some spec_24)
    (hEnv25 : env FuncId.rehash_name_ht = some spec_25)
    (hEnv26 : env FuncId.name_mk_str = some spec_26)
    (hEnv221 : env FuncId.chk_mk_name_u32x2 = some spec_221)
    (hEnv271 : env FuncId.chk_name_in_list = some spec_271)
    (hEnv272 : env FuncId.chk_fresh_u_name = some spec_272)
    (lp len : UInt32) (g : Nat → UInt32) (m : ByteMem) :
    Call1Ok env FuncId.chk_fresh_u_name [lp, len] g m (fun _ _ _ => True) := by
  have hDec : Decode.decodeBody spec_272.rawBytes = some ⟨2, [
    .i32Const 0, .i32Const 0x315f75, .i32Const 0, .i32Const 3, .call FuncId.chk_mk_name_u32x2, .localSet 2,
    .localGet 2, .localGet 0, .localGet 1, .call FuncId.chk_name_in_list, .i32Eqz,
    .ifElse .empty [.localGet 2, .ret] [],
    .i32Const 2, .localSet 3,
    .block .empty [.loop .empty [
      .localGet 3, .i32Const 9, .i32GtU, .brIf 1,
      .i32Const 0, .i32Const 0x305f75, .localGet 3, .i32Const 16, .i32Shl, .i32Or,
      .i32Const 0, .i32Const 3, .call FuncId.chk_mk_name_u32x2, .localSet 2,
      .localGet 2, .localGet 0, .localGet 1, .call FuncId.chk_name_in_list, .i32Eqz,
      .ifElse .empty [.localGet 2, .ret] [],
      .localGet 3, .i32Const 1, .i32Add, .localSet 3, .br 0]],
    .i32Const 0, .i32Const 0x6d5f75, .i32Const 0, .i32Const 3, .call FuncId.chk_mk_name_u32x2]⟩ := rfl
  refine ⟨spec_272, _, hEnv272, hDec, rfl, rfl, ?_⟩
  have hMk := chk_mk_name_u32x2_call1 hEnv4 hEnv15 hEnv20 hEnv22 hEnv23 hEnv24 hEnv25 hEnv26 hEnv221
  have hIn := chk_name_in_list_call1 hEnv271
  generalize initLocals [lp, len] = l0
  dsimp only; unfold FuncPost
  pwp_step; pwp_step; pwp_step; pwp_step
  refine pwp_call1 (args := [0, 0x315f75, 0, 3]) rfl (hMk _ _ _ _ _ _) ?_; intro _ _ _ _
  pwp_step; pwp_step; pwp_step; pwp_step
  refine pwp_call1 (args := [_, _, _]) rfl (hIn _ _ _ _ _) ?_; intro _ _ _ _
  pwp_step; pwp_step
  · pwp_step; pwp_step; exact ⟨Or.inr trivial, _, rfl, trivial⟩
  · pwp_step; pwp_step; pwp_step; pwp_step
    pwp_loop (fun s => s.stack = [])
    · rfl
    · intro s1 hS1; rcases s1 with ⟨l1, g2, m2, stk2⟩; subst hS1
      pwp_step; pwp_step; pwp_step; pwp_step
      · dsimp only; pwp_step; pwp_step; pwp_step; pwp_step
        refine pwp_call1 (args := [0, 0x6d5f75, 0, 3]) rfl (hMk _ _ _ _ _ _) ?_; intro _ _ _ _
        pwp_step; exact ⟨Or.inl rfl, _, rfl, trivial⟩
      · pwp_step; pwp_step; pwp_step; pwp_step; pwp_step; pwp_step; pwp_step; pwp_step
        refine pwp_call1 (args := [0, _, 0, 3]) rfl (hMk _ _ _ _ _ _) ?_; intro _ _ _ _
        pwp_step; pwp_step; pwp_step; pwp_step
        refine pwp_call1 (args := [_, _, _]) rfl (hIn _ _ _ _ _) ?_; intro _ _ _ _
        pwp_step; pwp_step
        · pwp_step; pwp_step; exact ⟨Or.inr trivial, _, rfl, trivial⟩
        · pwp_step; pwp_vcg

end Proofs.E4InductQuot
