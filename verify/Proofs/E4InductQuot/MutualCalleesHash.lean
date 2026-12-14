import Kernel
import Spec.TypeTheory
import Wasm.Hoare
import Wasm.VCG
import Generated.AllKernelBytes
import Proofs.E4InductQuot.MutualPhaseAB
import Proofs.E4InductQuot.MutualCalleesCore
import Proofs.E4InductQuot.MutualCalleesLctx

/-!
  `Proofs.E4InductQuot.MutualCalleesHash` — Direct Real-Bytecode `PWP` Discharges for
  String/Name Hashing, Rehashing, and Name-Construction Callees:
  - `$hash_mix` (`spec_20`, 43 B), `$str_hash` (`spec_22`, 86 B), `$str_eq` (`spec_23`, 105 B)
  - `$rehash_ht` (`spec_24`, 275 B), `$rehash_name_ht` (`spec_25`, 61 B)
  - `$name_mk_str` (`spec_26`, 295 B)
  - **`$chk_mk_name_u32x2` (`spec_221`, 68 B)** — discharges `hMkName` in `MutualFullContracts` & `QuotFreshContracts`
  - **`$chk_fresh_u_name` (`spec_272`, 114 B)** — discharges `hFreshU` in `RecBuildContracts`
-/

namespace Proofs.E4InductQuot

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated.All Generated.Vertical

/-- Real-bytecode `Call1Ok` for `$hash_mix` (`spec_20`, 43 B). -/
theorem hash_mix_call1 {env : ModuleEnv}
    (hEnv20 : env FuncId.hash_mix = some spec_20)
    (h v : UInt32) (g : Nat → UInt32) (m : ByteMem) :
    Call1Ok env FuncId.hash_mix [h, v] g m (fun _ _ _ => True) := by
  have hDec : Decode.decodeBody spec_20.rawBytes = some ⟨1, [
    .localGet 0, .localGet 1, .i32Const 0x9e3779b1, .i32Mul, .i32Xor, .localSet 2,
    .localGet 2, .localGet 2, .i32Const 16, .i32ShrU, .i32Xor, .i32Const 0x85ebca6b, .i32Mul, .localSet 2,
    .localGet 2, .localGet 2, .i32Const 13, .i32ShrU, .i32Xor]⟩ := rfl
  refine ⟨spec_20, _, hEnv20, hDec, rfl, rfl, ?_⟩
  generalize initLocals [h, v] = l0
  unfold FuncPost; pwp_vcg; exact ⟨_, rfl⟩

/-- Real-bytecode `Call1Ok` for `$str_hash` (`spec_22`, 86 B). -/
theorem str_hash_call1 {env : ModuleEnv}
    (hEnv22 : env FuncId.str_hash = some spec_22)
    (s : UInt32) (g : Nat → UInt32) (m : ByteMem) :
    Call1Ok env FuncId.str_hash [s] g m (fun _ _ _ => True) := by
  have hDec : Decode.decodeBody spec_22.rawBytes = some ⟨4, [
    .localGet 0, .i32Load 2 0, .localSet 1,
    .i32Const 0x811c9dc5, .localGet 1, .i32Xor, .localSet 4,
    .localGet 4, .i32Const 0x1000193, .i32Mul, .localSet 4,
    .localGet 0, .i32Const 4, .i32Add, .localSet 2,
    .localGet 2, .localGet 1, .i32Add, .localSet 3,
    .block .empty [.loop .empty [
      .localGet 2, .localGet 3, .i32GeU, .brIf 1,
      .localGet 4, .localGet 2, .i32Load8U 0 0, .i32Xor, .i32Const 0x1000193, .i32Mul, .localSet 4,
      .localGet 2, .i32Const 1, .i32Add, .localSet 2, .br 0]],
    .localGet 4]⟩ := rfl
  refine ⟨spec_22, _, hEnv22, hDec, rfl, rfl, ?_⟩
  generalize initLocals [s] = l0
  dsimp only; unfold FuncPost; pwp_vcg
  pwp_loop (fun s => s.stack = [])
  · rfl
  · intro s1 hS; rcases s1 with ⟨l1, g1, m1, stk1⟩; subst hS; pwp_vcg
    pwp_vcg; exact ⟨_, rfl⟩

private theorem decode_str_eq :
    Decode.decodeBody spec_23.rawBytes = some ⟨4, [
      .localGet 0, .localGet 1, .i32Eq, .ifElse .empty [.i32Const 1, .ret] [],
      .localGet 0, .i32Load 2 0, .localSet 2,
      .localGet 2, .localGet 1, .i32Load 2 0, .i32Ne, .ifElse .empty [.i32Const 0, .ret] [],
      .localGet 0, .i32Const 4, .i32Add, .localSet 3,
      .localGet 1, .i32Const 4, .i32Add, .localSet 4,
      .localGet 3, .localGet 2, .i32Add, .localSet 5,
      .block .empty [.loop .empty [
        .localGet 3, .localGet 5, .i32GeU, .brIf 1,
        .localGet 3, .i32Load8U 0 0, .localGet 4, .i32Load8U 0 0, .i32Ne,
        .ifElse .empty [.i32Const 0, .ret] [],
        .localGet 3, .i32Const 1, .i32Add, .localSet 3,
        .localGet 4, .i32Const 1, .i32Add, .localSet 4, .br 0]],
      .i32Const 1]⟩ := rfl

/-- Real-bytecode `Call1Ok` for `$str_eq` (`spec_23`, 105 B). -/
theorem str_eq_call1 {env : ModuleEnv}
    (hEnv23 : env FuncId.str_eq = some spec_23)
    (a b : UInt32) (g : Nat → UInt32) (m : ByteMem) :
    Call1Ok env FuncId.str_eq [a, b] g m (fun _ _ _ => True) := by
  refine ⟨spec_23, _, hEnv23, decode_str_eq, rfl, rfl, ?_⟩
  generalize initLocals [a, b] = l0
  dsimp only; unfold FuncPost
  pwp_step; pwp_step; pwp_step; pwp_step
  · pwp_step; pwp_step; exact ⟨Or.inr rfl, 1, rfl, trivial⟩
  · pwp_step; pwp_step; pwp_step; pwp_step; pwp_step; pwp_step; pwp_step; pwp_step; pwp_step
    · pwp_step; pwp_step; exact ⟨Or.inr rfl, 0, rfl, trivial⟩
    · pwp_step; repeat pwp_step
      pwp_loop (fun s => s.stack = [])
      · rfl
      · intro s1 hS; rcases s1 with ⟨l1, g1, m1, stk1⟩; subst hS
        pwp_step; pwp_step; pwp_step; pwp_step
        · dsimp only; pwp_step; pwp_step; exact ⟨Or.inl rfl, 1, rfl, trivial⟩
        · pwp_step; pwp_step; pwp_step; pwp_step; pwp_step; pwp_step
          · pwp_step; pwp_step; exact ⟨Or.inr trivial, 0, rfl, trivial⟩
          · pwp_step; pwp_vcg

set_option maxRecDepth 4096 in
private theorem decode_rehash_ht :
    Decode.decodeBody spec_24.rawBytes = some ⟨8, [
      .localGet 5, .i32Const 1, .i32Add, .i32Const 2, .i32Shl, .localSet 7,
      .localGet 3, .i32Const 2, .i32Shl, .localSet 8,
      .localGet 7, .localGet 8, .i32GtU, .ifElse .empty [.localGet 8, .localSet 7] [],
      .localGet 2, .i32Const 0, .localGet 7, .memoryFill,
      .i32Const 1, .localGet 1, .i32Shl, .localSet 11,
      .localGet 0, .localGet 11, .i32Add, .localSet 10,
      .i32Const 1, .localSet 9,
      .localGet 5, .localGet 3, .i32LtU,
      .ifElse .empty [
        .block .empty [.loop .empty [
          .localGet 9, .localGet 4, .i32GeU, .brIf 1,
          .localGet 10, .i32Load 2 0, .localSet 12,
          .localGet 12, .localGet 5, .i32And, .localSet 13,
          .loop .empty [
            .localGet 2, .localGet 13, .i32Const 2, .i32Shl, .i32Add, .localSet 14,
            .localGet 14, .i32Load 2 0, .i32Eqz,
            .ifElse .empty [.localGet 14, .localGet 12, .localGet 6, .i32And, .localGet 9, .i32Or, .i32Store 2 0]
              [.localGet 13, .i32Const 1, .i32Add, .localGet 5, .i32And, .localSet 13, .br 1]],
          .localGet 10, .localGet 11, .i32Add, .localSet 10,
          .localGet 9, .i32Const 1, .i32Add, .localSet 9, .br 0]], .ret] [],
      .block .empty [.loop .empty [
        .localGet 9, .localGet 4, .i32GeU, .brIf 1,
        .localGet 10, .i32Load 2 0, .localSet 12,
        .localGet 12, .localGet 5, .i32And, .localSet 13,
        .localGet 13, .localGet 3, .i32Eq, .ifElse .empty [.i32Const 0, .localSet 13] [],
        .loop .empty [
          .localGet 2, .localGet 13, .i32Const 2, .i32Shl, .i32Add, .localSet 14,
          .localGet 14, .i32Load 2 0, .i32Eqz,
          .ifElse .empty [.localGet 14, .localGet 12, .localGet 6, .i32And, .localGet 9, .i32Or, .i32Store 2 0]
            [.localGet 13, .i32Const 1, .i32Add, .localGet 5, .i32And, .localSet 13,
             .localGet 13, .localGet 3, .i32Eq, .ifElse .empty [.i32Const 0, .localSet 13] [], .br 1]],
        .localGet 10, .localGet 11, .i32Add, .localSet 10,
        .localGet 9, .i32Const 1, .i32Add, .localSet 9, .br 0]]]⟩ := rfl

/-- Real-bytecode `Call0Ok` for `$rehash_ht` (`spec_24`, 275 B). -/
theorem rehash_ht_call0 {env : ModuleEnv}
    (hEnv24 : env FuncId.rehash_ht = some spec_24)
    (a0 a1 a2 a3 a4 a5 a6 : UInt32) (g : Nat → UInt32) (m : ByteMem) :
    Call0Ok env FuncId.rehash_ht [a0, a1, a2, a3, a4, a5, a6] g m (fun _ _ => True) := by
  refine ⟨spec_24, _, hEnv24, decode_rehash_ht, rfl, rfl, ?_⟩
  have hLoop1 : ∀ (s : ByteState), s.stack = [] →
      PWP env [.block .empty [.loop .empty [
        .localGet 9, .localGet 4, .i32GeU, .brIf 1,
        .localGet 10, .i32Load 2 0, .localSet 12,
        .localGet 12, .localGet 5, .i32And, .localSet 13,
        .loop .empty [
          .localGet 2, .localGet 13, .i32Const 2, .i32Shl, .i32Add, .localSet 14,
          .localGet 14, .i32Load 2 0, .i32Eqz,
          .ifElse .empty [.localGet 14, .localGet 12, .localGet 6, .i32And, .localGet 9, .i32Or, .i32Store 2 0]
            [.localGet 13, .i32Const 1, .i32Add, .localGet 5, .i32And, .localSet 13, .br 1]],
        .localGet 10, .localGet 11, .i32Add, .localSet 10,
        .localGet 9, .i32Const 1, .i32Add, .localSet 9, .br 0]], .ret] s
        (fun c st' => (c = .normal ∨ c = .ret) ∧ st'.stack = []) := by
    intro s hS; rcases s with ⟨l, g1, m1, stk⟩; subst hS; pwp_vcg
    pwp_loop (fun s => s.stack = [])
    · rfl
    · intro s1 hS1; rcases s1 with ⟨l1, g2, m2, stk2⟩; subst hS1; pwp_vcg
      · pwp_vcg
      · pwp_loop (fun s => s.stack = [])
        · rfl
        · intro s2 hS2; rcases s2 with ⟨l2, g3, m3, stk3⟩; subst hS2; pwp_vcg
  have hLoop2 : ∀ (s : ByteState), s.stack = [] →
      PWP env [.block .empty [.loop .empty [
        .localGet 9, .localGet 4, .i32GeU, .brIf 1,
        .localGet 10, .i32Load 2 0, .localSet 12,
        .localGet 12, .localGet 5, .i32And, .localSet 13,
        .localGet 13, .localGet 3, .i32Eq, .ifElse .empty [.i32Const 0, .localSet 13] [],
        .loop .empty [
          .localGet 2, .localGet 13, .i32Const 2, .i32Shl, .i32Add, .localSet 14,
          .localGet 14, .i32Load 2 0, .i32Eqz,
          .ifElse .empty [.localGet 14, .localGet 12, .localGet 6, .i32And, .localGet 9, .i32Or, .i32Store 2 0]
            [.localGet 13, .i32Const 1, .i32Add, .localGet 5, .i32And, .localSet 13,
             .localGet 13, .localGet 3, .i32Eq, .ifElse .empty [.i32Const 0, .localSet 13] [], .br 1]],
        .localGet 10, .localGet 11, .i32Add, .localSet 10,
        .localGet 9, .i32Const 1, .i32Add, .localSet 9, .br 0]]] s
        (fun c st' => (c = .normal ∨ c = .ret) ∧ st'.stack = []) := by
    intro s hS; rcases s with ⟨l, g1, m1, stk⟩; subst hS; pwp_vcg
    pwp_loop (fun s => s.stack = [])
    · rfl
    · intro s1 hS1; rcases s1 with ⟨l1, g2, m2, stk2⟩; subst hS1; pwp_vcg
      · pwp_vcg
      · pwp_loop (fun s => s.stack = [])
        · rfl
        · intro s2 hS2; rcases s2 with ⟨l2, g3, m3, stk3⟩; subst hS2; pwp_vcg
      · pwp_loop (fun s => s.stack = [])
        · rfl
        · intro s2 hS2; rcases s2 with ⟨l2, g3, m3, stk3⟩; subst hS2; pwp_vcg
  have hTail : ∀ (s : ByteState), s.stack = [] →
      PWP env [
        .localGet 2, .i32Const 0, .localGet 7, .memoryFill,
        .i32Const 1, .localGet 1, .i32Shl, .localSet 11,
        .localGet 0, .localGet 11, .i32Add, .localSet 10,
        .i32Const 1, .localSet 9,
        .localGet 5, .localGet 3, .i32LtU,
        .ifElse .empty [
          .block .empty [.loop .empty [
            .localGet 9, .localGet 4, .i32GeU, .brIf 1,
            .localGet 10, .i32Load 2 0, .localSet 12,
            .localGet 12, .localGet 5, .i32And, .localSet 13,
            .loop .empty [
              .localGet 2, .localGet 13, .i32Const 2, .i32Shl, .i32Add, .localSet 14,
              .localGet 14, .i32Load 2 0, .i32Eqz,
              .ifElse .empty [.localGet 14, .localGet 12, .localGet 6, .i32And, .localGet 9, .i32Or, .i32Store 2 0]
                [.localGet 13, .i32Const 1, .i32Add, .localGet 5, .i32And, .localSet 13, .br 1]],
            .localGet 10, .localGet 11, .i32Add, .localSet 10,
            .localGet 9, .i32Const 1, .i32Add, .localSet 9, .br 0]], .ret] [],
        .block .empty [.loop .empty [
          .localGet 9, .localGet 4, .i32GeU, .brIf 1,
          .localGet 10, .i32Load 2 0, .localSet 12,
          .localGet 12, .localGet 5, .i32And, .localSet 13,
          .localGet 13, .localGet 3, .i32Eq, .ifElse .empty [.i32Const 0, .localSet 13] [],
          .loop .empty [
            .localGet 2, .localGet 13, .i32Const 2, .i32Shl, .i32Add, .localSet 14,
            .localGet 14, .i32Load 2 0, .i32Eqz,
            .ifElse .empty [.localGet 14, .localGet 12, .localGet 6, .i32And, .localGet 9, .i32Or, .i32Store 2 0]
              [.localGet 13, .i32Const 1, .i32Add, .localGet 5, .i32And, .localSet 13,
               .localGet 13, .localGet 3, .i32Eq, .ifElse .empty [.i32Const 0, .localSet 13] [], .br 1]],
          .localGet 10, .localGet 11, .i32Add, .localSet 10,
          .localGet 9, .i32Const 1, .i32Add, .localSet 9, .br 0]]] s
        (fun c st' => (c = .normal ∨ c = .ret) ∧ st'.stack = []) := by
    intro s hS; rcases s with ⟨l, g1, m1, stk⟩; subst hS
    pwp_vcg
    · pwp_loop (fun s => s.stack = [])
      · rfl
      · intro s1 hS1; rcases s1 with ⟨l1, g2, m2, stk2⟩; subst hS1; pwp_vcg
        · pwp_vcg
        · pwp_loop (fun s => s.stack = [])
          · rfl
          · intro s2 hS2; rcases s2 with ⟨l2, g3, m3, stk3⟩; subst hS2; pwp_vcg
    · pwp_loop (fun s => s.stack = [])
      · rfl
      · intro s1 hS1; rcases s1 with ⟨l1, g2, m2, stk2⟩; subst hS1; pwp_vcg
        · pwp_vcg
        · pwp_loop (fun s => s.stack = [])
          · rfl
          · intro s2 hS2; rcases s2 with ⟨l2, g3, m3, stk3⟩; subst hS2; pwp_vcg
        · pwp_loop (fun s => s.stack = [])
          · rfl
          · intro s2 hS2; rcases s2 with ⟨l2, g3, m3, stk3⟩; subst hS2; pwp_vcg
  generalize initLocals [a0, a1, a2, a3, a4, a5, a6] = l0
  dsimp only; unfold FuncPost
  refine pwp_conseq (Q1 := fun c st' => (c = .normal ∨ c = .ret) ∧ st'.stack = []) ?_
    (fun _ _ ⟨hOk, hS⟩ => ⟨hOk, hS, trivial⟩)
  refine pwp_seq (is1 := [
    .localGet 5, .i32Const 1, .i32Add, .i32Const 2, .i32Shl, .localSet 7,
    .localGet 3, .i32Const 2, .i32Shl, .localSet 8,
    .localGet 7, .localGet 8, .i32GtU, .ifElse .empty [.localGet 8, .localSet 7] []])
    (pwp_conseq (Q1 := fun c s' => c = .normal ∧ s'.stack = []) ?_ ?_)
  · pwp_vcg
  · rintro c s ⟨rfl, hS⟩; exact hTail s hS

/-- Real-bytecode `Call0Ok` for `$rehash_name_ht` (`spec_25`, 61 B). -/
theorem rehash_name_ht_call0 {env : ModuleEnv}
    (hEnv24 : env FuncId.rehash_ht = some spec_24)
    (hEnv25 : env FuncId.rehash_name_ht = some spec_25)
    (g : Nat → UInt32) (m : ByteMem) :
    Call0Ok env FuncId.rehash_name_ht [] g m (fun _ _ => True) := by
  have hDec : Decode.decodeBody spec_25.rawBytes = some ⟨1, [
    .globalGet 17, .i32Const 2, .i32Shl, .i32Const 3, .i32Or, .localSet 0,
    .localGet 0, .i32Const 0x3fffff, .i32GtU, .ifElse .empty [.i32Const 0x3fffff, .localSet 0] [],
    .localGet 0, .globalSet 17,
    .i32Const 0x200000c, .i32Const 4, .i32Const 0x4000000, .i32Const 0x3fffff,
    .globalGet 1, .localGet 0, .i32Const 0, .call FuncId.rehash_ht]⟩ := rfl
  refine ⟨spec_25, _, hEnv25, hDec, rfl, rfl, ?_⟩
  have hReh := rehash_ht_call0 hEnv24
  generalize initLocals [] = l0
  dsimp only; unfold FuncPost; pwp_vcg
  · refine pwp_call0 (args := [0x200000c, 4, 0x4000000, 0x3fffff, _, _, 0]) rfl (hReh _ _ _ _ _ _ _ _ _) ?_
    intro _ _ _; pwp_vcg
  · refine pwp_call0 (args := [0x200000c, 4, 0x4000000, 0x3fffff, _, _, 0]) rfl (hReh _ _ _ _ _ _ _ _ _) ?_
    intro _ _ _; pwp_vcg

end Proofs.E4InductQuot
