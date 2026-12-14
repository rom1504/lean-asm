import Kernel
import Spec.TypeTheory
import Wasm.Hoare
import Wasm.VCG
import Generated.AllKernelBytes
import Proofs.E4InductQuot.MutualPhaseAB
import Proofs.E4InductQuot.MutualCalleesCore
import Proofs.E4InductQuot.MutualCalleesLctx
import Proofs.E4InductQuot.MutualCalleesHash

/-!
  `Proofs.E4InductQuot.MutualCalleesLevelCore` — Direct Real-Bytecode `PWP` / `PWPn` Discharges
  for Level Interning, Construction, Algebra, and Recursive Predicates (ZERO open callees!):
  - `$rehash_level_ht` (`spec_28`, 43 B), `$level_intern` (`spec_29`, 344 B)
  - `$level_mk_succ` (`spec_30`, 10 B), `$level_mk_param` (`spec_31`, 10 B)
  - `$level_is_nonzero` (`spec_33`, 91 B, self-recursive via `PWPn`)
  - `$level_mk_max` (`spec_34`, 108 B, self-recursive via `PWPn`)
  - `$level_mk_imax` (`spec_35`, 92 B), `$level_mk_succ_n` (`spec_36`, 30 B)
  - `$level_get_base` (`spec_37`, 45 B), `$level_get_offset` (`spec_38`, 52 B)
  - `$chk_alloc_param_lvls` (`spec_274`, 76 B)
-/

namespace Proofs.E4InductQuot

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated.All Generated.Vertical

/-- `PWPn` 1-result call rule from a fuel-`n` recursive hypothesis (`n + 1 → n`). -/
theorem pwpn_call1_rec {env : ModuleEnv} {n fidx : Nat} {spec : FuncSpec} {body : FuncBody}
    {is : List Instr} {locals : Nat → UInt32} {globals : Nat → UInt32} {mem : ByteMem}
    {stack args callerStack : List UInt32} {Q : CtrlPred}
    (henv : env fidx = some spec) (hdec : Decode.decodeBody spec.rawBytes = some body)
    (hnp : spec.numParams = args.length) (hnr : spec.numResults = 1)
    (hpop : popArgs args.length stack = some (args, callerStack))
    (hcallee : PWPn env n body.instrs ⟨initLocals args, globals, mem, []⟩
      (FuncPost (fun st' => ∃ r, st'.stack = [r])))
    (hcont : ∀ r g' m', PWPn env (n + 1) is ⟨locals, g', m', r :: callerStack⟩ Q) :
    PWPn env (n + 1) (.call fidx :: is) ⟨locals, globals, mem, stack⟩ Q := by
  refine pwpn_call henv hdec (by rw [hnp]; exact hpop) hcallee ?_
  intro resSt ⟨r, hstk⟩ retVals htr
  rw [hnr, hstk] at htr
  simp only [takeResults_one_cons, Option.some.injEq] at htr
  subst htr; exact hcont r resSt.globals resSt.mem

/-- `PWPn` 1-result call rule from any fuel-universal `Call1Ok`. -/
theorem pwpn_call1_of_call1 {env : ModuleEnv} {n fidx : Nat}
    {is : List Instr} {locals : Nat → UInt32} {globals : Nat → UInt32} {mem : ByteMem}
    {stack args callerStack : List UInt32} {P : UInt32 → (Nat → UInt32) → ByteMem → Prop}
    {Q : CtrlPred}
    (hpop : popArgs args.length stack = some (args, callerStack))
    (hc : Call1Ok env fidx args globals mem P)
    (hcont : ∀ r g' m', P r g' m' → PWPn env (n + 1) is ⟨locals, g', m', r :: callerStack⟩ Q) :
    PWPn env (n + 1) (.call fidx :: is) ⟨locals, globals, mem, stack⟩ Q := by
  obtain ⟨spec, body, henv, hdec, hnp, hnr, hpwp⟩ := hc
  refine pwpn_call henv hdec (by rw [hnp]; exact hpop) (hpwp.toPWPn n) ?_
  intro resSt ⟨r, hstk, hP⟩ retVals htr
  rw [hnr, hstk] at htr
  simp only [takeResults_one_cons, Option.some.injEq] at htr
  subst htr; exact hcont r resSt.globals resSt.mem hP

/-- Real-bytecode `Call0Ok` for `$rehash_level_ht` (`spec_28`, 43 B). -/
theorem rehash_level_ht_call0 {env : ModuleEnv}
    (hEnv24 : env FuncId.rehash_ht = some spec_24)
    (hEnv28 : env FuncId.rehash_level_ht = some spec_28)
    (g : Nat → UInt32) (m : ByteMem) :
    Call0Ok env FuncId.rehash_level_ht [] g m (fun _ _ => True) := by
  have hDec : Decode.decodeBody spec_28.rawBytes = some ⟨1, [
    .globalGet 18, .i32Const 1, .i32Shl, .i32Const 1, .i32Or, .localSet 0,
    .localGet 0, .globalSet 18,
    .i32Const 0x500000c, .i32Const 4, .i32Const 0x6000000, .i32Const 0x1fffff,
    .globalGet 2, .localGet 0, .i32Const 0, .call FuncId.rehash_ht]⟩ := rfl
  refine ⟨spec_28, _, hEnv28, hDec, rfl, rfl, ?_⟩
  have hReh := rehash_ht_call0 hEnv24
  generalize initLocals [] = l0
  dsimp only; unfold FuncPost; pwp_vcg
  refine pwp_call0 (args := [0x500000c, 4, 0x6000000, 0x1fffff, _, _, 0]) rfl (hReh _ _ _ _ _ _ _ _ _) ?_
  intro _ _ _; pwp_vcg

set_option maxRecDepth 4096 in
private theorem decode_level_intern :
    Decode.decodeBody spec_29.rawBytes = some ⟨7, [
      .localGet 0, .localGet 1, .call FuncId.hash_mix, .localSet 3,
      .localGet 3, .localGet 2, .call FuncId.hash_mix, .localSet 3,
      .globalGet 18, .localSet 4, .localGet 3, .localGet 4, .i32And, .localSet 5,
      .localGet 5, .i32Const 0x1fffff, .i32Eq, .ifElse .empty [.i32Const 0, .localSet 5] [],
      .loop .empty [
        .i32Const 0x6000000, .localGet 5, .i32Const 2, .i32Shl, .i32Add, .localSet 6,
        .localGet 6, .i32Load 2 0, .localSet 7,
        .localGet 7, .i32Eqz,
        .ifElse .empty [
          .globalGet 2, .localSet 9,
          .localGet 9, .i32Const 0xffffe, .i32GeU,
          .ifElse .empty [.i32Const 1, .localGet 9, .i32Const 3, .call FuncId.set_error, .i32Const 0, .ret] [],
          .localGet 9, .i32Const 1, .i32Add, .globalSet 2,
          .i32Const 0x5000000, .localGet 9, .i32Const 4, .i32Shl, .i32Add, .localSet 8,
          .localGet 8, .localGet 0, .i32Store 2 0,
          .localGet 8, .i32Const 4, .i32Add, .localGet 1, .i32Store 2 0,
          .localGet 8, .i32Const 8, .i32Add, .localGet 2, .i32Store 2 0,
          .localGet 8, .i32Const 12, .i32Add, .localGet 3, .i32Store 2 0,
          .localGet 9,
          .localGet 0, .i32Const 4, .i32Eq,
          .ifElse .i32 [.i32Const 1] [
            .localGet 0, .i32Const 1, .i32Eq,
            .ifElse .i32 [.localGet 1, .i32Load8U 0 926941184] [
              .localGet 0, .i32Const 2, .i32Eq, .localGet 0, .i32Const 3, .i32Eq, .i32Or,
              .ifElse .i32 [.localGet 1, .i32Load8U 0 926941184, .localGet 2, .i32Load8U 0 926941184, .i32Or]
                [.i32Const 0]]],
          .i32Store8 0 926941184,
          .globalGet 2, .i32Const 1, .i32Shl, .localGet 4, .i32GeU,
          .localGet 4, .i32Const 0x1fffff, .i32LtU, .i32And,
          .ifElse .empty [.call FuncId.rehash_level_ht] [.localGet 6, .localGet 9, .i32Store 2 0],
          .localGet 9, .ret] [],
        .i32Const 0x5000000, .localGet 7, .i32Const 4, .i32Shl, .i32Add, .localSet 8,
        .localGet 8, .i32Load 2 0, .localGet 0, .i32Eq,
        .localGet 8, .i32Const 4, .i32Add, .i32Load 2 0, .localGet 1, .i32Eq,
        .localGet 8, .i32Const 8, .i32Add, .i32Load 2 0, .localGet 2, .i32Eq, .i32And, .i32And,
        .ifElse .empty [.localGet 7, .ret] [],
        .localGet 5, .i32Const 1, .i32Add, .localGet 4, .i32And, .localSet 5,
        .localGet 5, .i32Const 0x1fffff, .i32Eq, .ifElse .empty [.i32Const 0, .localSet 5] [],
        .br 0],
      .i32Const 0]⟩ := rfl

/-- Real-bytecode `Call1Ok` for `$level_intern` (`spec_29`, 344 B). -/
theorem level_intern_call1 {env : ModuleEnv}
    (hEnv4 : env FuncId.set_error = some spec_4)
    (hEnv20 : env FuncId.hash_mix = some spec_20)
    (hEnv24 : env FuncId.rehash_ht = some spec_24)
    (hEnv28 : env FuncId.rehash_level_ht = some spec_28)
    (hEnv29 : env FuncId.level_intern = some spec_29)
    (tag a b : UInt32) (g : Nat → UInt32) (m : ByteMem) :
    Call1Ok env FuncId.level_intern [tag, a, b] g m (fun _ _ _ => True) := by
  refine ⟨spec_29, _, hEnv29, decode_level_intern, rfl, rfl, ?_⟩
  have hErr := set_error_call0 hEnv4
  have hMix := hash_mix_call1 hEnv20
  have hReh := rehash_level_ht_call0 hEnv24 hEnv28
  have hRehTail : ∀ (s : ByteState), s.stack = [] →
      PWP env [
        .globalGet 2, .i32Const 1, .i32Shl, .localGet 4, .i32GeU,
        .localGet 4, .i32Const 0x1fffff, .i32LtU, .i32And,
        .ifElse .empty [.call FuncId.rehash_level_ht] [.localGet 6, .localGet 9, .i32Store 2 0],
        .localGet 9, .ret] s (fun c st' => c = .ret ∧ ∃ r, st'.stack = [r]) := by
    intro s hS; rcases s with ⟨l, g1, m1, stk⟩; subst hS; pwp_vcg
    · refine pwp_call0 (args := []) rfl (hReh _ _) ?_; intro _ _ _
      pwp_step; pwp_step; pwp_step; exact ⟨rfl, _, rfl⟩
    · exact ⟨_, rfl⟩
  have hLoop : ∀ (s : ByteState), s.stack = [] →
      PWP env [
        .loop .empty [
          .i32Const 0x6000000, .localGet 5, .i32Const 2, .i32Shl, .i32Add, .localSet 6,
          .localGet 6, .i32Load 2 0, .localSet 7,
          .localGet 7, .i32Eqz,
          .ifElse .empty [
            .globalGet 2, .localSet 9,
            .localGet 9, .i32Const 0xffffe, .i32GeU,
            .ifElse .empty [.i32Const 1, .localGet 9, .i32Const 3, .call FuncId.set_error, .i32Const 0, .ret] [],
            .localGet 9, .i32Const 1, .i32Add, .globalSet 2,
            .i32Const 0x5000000, .localGet 9, .i32Const 4, .i32Shl, .i32Add, .localSet 8,
            .localGet 8, .localGet 0, .i32Store 2 0,
            .localGet 8, .i32Const 4, .i32Add, .localGet 1, .i32Store 2 0,
            .localGet 8, .i32Const 8, .i32Add, .localGet 2, .i32Store 2 0,
            .localGet 8, .i32Const 12, .i32Add, .localGet 3, .i32Store 2 0,
            .localGet 9,
            .localGet 0, .i32Const 4, .i32Eq,
            .ifElse .i32 [.i32Const 1] [
              .localGet 0, .i32Const 1, .i32Eq,
              .ifElse .i32 [.localGet 1, .i32Load8U 0 926941184] [
                .localGet 0, .i32Const 2, .i32Eq, .localGet 0, .i32Const 3, .i32Eq, .i32Or,
                .ifElse .i32 [.localGet 1, .i32Load8U 0 926941184, .localGet 2, .i32Load8U 0 926941184, .i32Or]
                  [.i32Const 0]]],
            .i32Store8 0 926941184,
            .globalGet 2, .i32Const 1, .i32Shl, .localGet 4, .i32GeU,
            .localGet 4, .i32Const 0x1fffff, .i32LtU, .i32And,
            .ifElse .empty [.call FuncId.rehash_level_ht] [.localGet 6, .localGet 9, .i32Store 2 0],
            .localGet 9, .ret] [],
          .i32Const 0x5000000, .localGet 7, .i32Const 4, .i32Shl, .i32Add, .localSet 8,
          .localGet 8, .i32Load 2 0, .localGet 0, .i32Eq,
          .localGet 8, .i32Const 4, .i32Add, .i32Load 2 0, .localGet 1, .i32Eq,
          .localGet 8, .i32Const 8, .i32Add, .i32Load 2 0, .localGet 2, .i32Eq, .i32And, .i32And,
          .ifElse .empty [.localGet 7, .ret] [],
          .localGet 5, .i32Const 1, .i32Add, .localGet 4, .i32And, .localSet 5,
          .localGet 5, .i32Const 0x1fffff, .i32Eq, .ifElse .empty [.i32Const 0, .localSet 5] [],
          .br 0],
        .i32Const 0] s (fun c st' => (c = .normal ∨ c = .ret) ∧ ∃ r, st'.stack = [r]) := by
    intro s hS; rcases s with ⟨l, g1, m1, stk⟩; subst hS; pwp_vcg
    pwp_loop (fun s => s.stack = [])
    · rfl
    · intro s1 hS1; rcases s1 with ⟨l1, g2, m2, stk2⟩; subst hS1; pwp_vcg
      · refine pwp_call0 (args := [1, _, 3]) rfl (hErr _ _ _ _ _) ?_; intro _ _ _
        pwp_step; pwp_step; exact ⟨0, rfl⟩
      all_goals
        first
        | (refine pwp_call0 (args := []) rfl (hReh _ _) ?_; intro _ _ _; pwp_step; pwp_step; pwp_step; exact ⟨_, rfl⟩)
        | exact ⟨_, rfl⟩
  generalize initLocals [tag, a, b] = l0
  dsimp only; unfold FuncPost
  refine pwp_conseq (Q1 := fun c st' => (c = .normal ∨ c = .ret) ∧ ∃ r, st'.stack = [r]) ?_
    (fun _ _ ⟨hOk, r, hS⟩ => ⟨hOk, r, hS, trivial⟩)
  refine pwp_seq (is1 := [
    .localGet 0, .localGet 1, .call FuncId.hash_mix, .localSet 3,
    .localGet 3, .localGet 2, .call FuncId.hash_mix, .localSet 3,
    .globalGet 18, .localSet 4, .localGet 3, .localGet 4, .i32And, .localSet 5,
    .localGet 5, .i32Const 0x1fffff, .i32Eq, .ifElse .empty [.i32Const 0, .localSet 5] []])
    (pwp_conseq (Q1 := fun c s' => c = .normal ∧ s'.stack = []) ?_ ?_)
  · pwp_vcg
    refine pwp_call1 (args := [_, _]) rfl (hMix _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
    refine pwp_call1 (args := [_, _]) rfl (hMix _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
  · rintro c s ⟨rfl, hS⟩; exact hLoop s hS

/-- Real-bytecode `Call1Ok` for `$level_mk_succ` (`spec_30`, 10 B). -/
theorem level_mk_succ_call1 {env : ModuleEnv}
    (hEnv4 : env FuncId.set_error = some spec_4)
    (hEnv20 : env FuncId.hash_mix = some spec_20)
    (hEnv24 : env FuncId.rehash_ht = some spec_24)
    (hEnv28 : env FuncId.rehash_level_ht = some spec_28)
    (hEnv29 : env FuncId.level_intern = some spec_29)
    (hEnv30 : env FuncId.level_mk_succ = some spec_30)
    (l : UInt32) (g : Nat → UInt32) (m : ByteMem) :
    Call1Ok env FuncId.level_mk_succ [l] g m (fun _ _ _ => True) := by
  have hDec : Decode.decodeBody spec_30.rawBytes = some ⟨0, [
    .i32Const 1, .localGet 0, .i32Const 0, .call FuncId.level_intern]⟩ := rfl
  refine ⟨spec_30, _, hEnv30, hDec, rfl, rfl, ?_⟩
  have hInt := level_intern_call1 hEnv4 hEnv20 hEnv24 hEnv28 hEnv29
  generalize initLocals [l] = l0
  dsimp only; unfold FuncPost; pwp_vcg
  refine pwp_call1 (args := [1, _, 0]) rfl (hInt _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
  exact ⟨_, rfl⟩

/-- Real-bytecode `Call1Ok` for `$level_mk_param` (`spec_31`, 10 B). -/
theorem level_mk_param_call1 {env : ModuleEnv}
    (hEnv4 : env FuncId.set_error = some spec_4)
    (hEnv20 : env FuncId.hash_mix = some spec_20)
    (hEnv24 : env FuncId.rehash_ht = some spec_24)
    (hEnv28 : env FuncId.rehash_level_ht = some spec_28)
    (hEnv29 : env FuncId.level_intern = some spec_29)
    (hEnv31 : env FuncId.level_mk_param = some spec_31)
    (nm : UInt32) (g : Nat → UInt32) (m : ByteMem) :
    Call1Ok env FuncId.level_mk_param [nm] g m (fun _ _ _ => True) := by
  have hDec : Decode.decodeBody spec_31.rawBytes = some ⟨0, [
    .i32Const 4, .localGet 0, .i32Const 0, .call FuncId.level_intern]⟩ := rfl
  refine ⟨spec_31, _, hEnv31, hDec, rfl, rfl, ?_⟩
  have hInt := level_intern_call1 hEnv4 hEnv20 hEnv24 hEnv28 hEnv29
  generalize initLocals [nm] = l0
  dsimp only; unfold FuncPost; pwp_vcg
  refine pwp_call1 (args := [4, _, 0]) rfl (hInt _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
  exact ⟨_, rfl⟩

/-- Real-bytecode `Call1Ok` for `$chk_alloc_param_lvls` (`spec_274`, 76 B). -/
theorem chk_alloc_param_lvls_call1 {env : ModuleEnv}
    (hEnv4 : env FuncId.set_error = some spec_4)
    (hEnv14 : env FuncId.aux_alloc = some spec_14)
    (hEnv20 : env FuncId.hash_mix = some spec_20)
    (hEnv24 : env FuncId.rehash_ht = some spec_24)
    (hEnv28 : env FuncId.rehash_level_ht = some spec_28)
    (hEnv29 : env FuncId.level_intern = some spec_29)
    (hEnv31 : env FuncId.level_mk_param = some spec_31)
    (hEnv274 : env FuncId.chk_alloc_param_lvls = some spec_274)
    (lp len : UInt32) (g : Nat → UInt32) (m : ByteMem) :
    Call1Ok env FuncId.chk_alloc_param_lvls [lp, len] g m (fun _ _ _ => True) := by
  have hDec : Decode.decodeBody spec_274.rawBytes = some ⟨2, [
    .localGet 1, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
    .localGet 1, .call FuncId.aux_alloc, .localSet 2,
    .localGet 2, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
    .block .empty [.loop .empty [
      .localGet 3, .localGet 1, .i32GeU, .brIf 1,
      .localGet 2, .localGet 3, .i32Const 2, .i32Shl, .i32Add,
      .localGet 0, .localGet 3, .i32Const 2, .i32Shl, .i32Add, .i32Load 2 0,
      .call FuncId.level_mk_param, .i32Store 2 0,
      .localGet 3, .i32Const 1, .i32Add, .localSet 3, .br 0]],
    .localGet 2]⟩ := rfl
  refine ⟨spec_274, _, hEnv274, hDec, rfl, rfl, ?_⟩
  have hAux := aux_alloc_call1 hEnv4 hEnv14
  have hPar := level_mk_param_call1 hEnv4 hEnv20 hEnv24 hEnv28 hEnv29 hEnv31
  generalize initLocals [lp, len] = l0
  dsimp only; unfold FuncPost
  pwp_step; pwp_step; pwp_step
  · pwp_step; pwp_step; exact ⟨Or.inr rfl, 0, rfl, trivial⟩
  · pwp_step; pwp_step
    refine pwp_call1 (args := [_]) rfl (hAux _ _ _) ?_; intro _ _ _ _
    pwp_step; pwp_step; pwp_step; pwp_step
    · pwp_step; pwp_step; exact ⟨Or.inr rfl, 0, rfl, trivial⟩
    · pwp_step; pwp_step
      pwp_loop (fun s => s.stack = [])
      · rfl
      · intro s1 hS1; rcases s1 with ⟨l1, g2, m2, stk2⟩; subst hS1
        pwp_step; pwp_step; pwp_step; pwp_step
        · dsimp only; pwp_step; pwp_step; exact ⟨Or.inl rfl, _, rfl, trivial⟩
        · pwp_step; pwp_vcg
          refine pwp_call1 (args := [_]) rfl (hPar _ _ _) ?_; intro _ _ _ _; pwp_vcg

end Proofs.E4InductQuot
