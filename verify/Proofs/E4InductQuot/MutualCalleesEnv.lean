import Kernel
import Spec.TypeTheory
import Wasm.Hoare
import Wasm.VCG
import Generated.AllKernelBytes
import GeneratedVerify.VerifyKernelBytes
import Proofs.E4InductQuot.MutualPhaseAB
import Proofs.E4InductQuot.MutualCalleesCore

/-!
  `Proofs.E4InductQuot.MutualCalleesEnv` — Direct Real-Bytecode `PWP` Discharges for
  Environment & Constructor-Parameter Callees in `MutualFullContracts`:
  - `$chk_env_grow` (`spec_222`, 202 B)
  - **`$env_insert` (`spec_224`, 182 B)** → discharges `hEnvInsert`
  - **`$chk_env_remove` (`spec_225`, 248 B)** → discharges `hEnvRemove`
  - **`$chk_push_ctor_params` (`spec_266`, 102 B)** → discharges `hPushCtorParams`
  - `e4_callees_verify_eq`: `rfl` lock confirming all 15 discharged callee specs are
    identical in BOTH `allKernelEnv` and `verifyKernelEnv`.
-/

namespace Proofs.E4InductQuot

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated.All Generated.Vertical

set_option maxRecDepth 4096 in
/-- Real-bytecode `Call0Ok` for `$chk_env_grow` (`spec_222`, 202 B). -/
theorem chk_env_grow_call0 {env : ModuleEnv}
    (hEnv213 : env FuncId.chk_decl_addr = some spec_213)
    (hEnv214 : env FuncId.chk_name_hash = some spec_214)
    (hEnv222 : env FuncId.chk_env_grow = some spec_222)
    (g : Nat → UInt32) (m : ByteMem) :
    Call0Ok env FuncId.chk_env_grow [] g m (fun _ _ => True) := by
  have hDec : Decode.decodeBody spec_222.rawBytes = some ⟨9, [
    .globalGet 40, .localSet 0, .localGet 0, .i32Const 0xFFFFF, .i32GeU,
    .ifElse .empty [.ret] [],
    .localGet 0, .i32Const 1, .i32Add, .localSet 1, .localGet 1, .i32Const 2, .i32Shl, .localSet 2,
    .localGet 0, .i32Const 1, .i32Shl, .i32Const 1, .i32Or, .localSet 3,
    .i32Const 0x34C00000, .i32Const 0x34800000, .localGet 2, .memoryCopy,
    .i32Const 0x34800000, .i32Const 0, .localGet 2, .i32Const 1, .i32Shl, .memoryFill,
    .localGet 3, .globalSet 40, .i32Const 0, .localSet 4,
    .block .empty [.loop .empty [
      .localGet 4, .localGet 1, .i32GeU, .brIf 1,
      .i32Const 0x34C00000, .localGet 4, .i32Const 2, .i32Shl, .i32Add, .i32Load 2 0, .localSet 5,
      .localGet 5, .ifElse .empty [
        .localGet 5, .call FuncId.chk_decl_addr, .i32Const 4, .i32Add, .i32Load 2 0, .localSet 6,
        .localGet 6, .call FuncId.chk_name_hash, .localGet 3, .i32And, .localSet 7,
        .block .empty [.loop .empty [
          .i32Const 0x34800000, .localGet 7, .i32Const 2, .i32Shl, .i32Add, .localSet 8,
          .localGet 8, .i32Load 2 0, .i32Eqz,
          .ifElse .empty [.localGet 8, .localGet 5, .i32Store 2 0, .br 2] [],
          .localGet 7, .i32Const 1, .i32Add, .localGet 3, .i32And, .localSet 7, .br 0]]] [],
      .localGet 4, .i32Const 1, .i32Add, .localSet 4, .br 0]]]⟩ := rfl
  refine ⟨spec_222, _, hEnv222, hDec, rfl, rfl, ?_⟩
  have hAddr := chk_decl_addr_call1 hEnv213
  have hHash := chk_name_hash_call1 hEnv214
  dsimp only; unfold FuncPost; pwp_vcg
  pwp_loop (fun s => s.stack = [])
  · rfl
  · intro s hS; rcases s with ⟨l, g1, m1, stk⟩; subst hS; pwp_vcg
    · pwp_vcg
    · refine pwp_call1 (args := [_]) rfl (hAddr _ _ _) ?_; intro _ _ _ _; pwp_vcg
      refine pwp_call1 (args := [_]) rfl (hHash _ _ _) ?_; intro _ _ _ _; pwp_vcg
      pwp_loop (fun s => s.stack = [])
      · rfl
      · intro s2 hS2; rcases s2 with ⟨l2, g2, m2, stk2⟩; subst hS2; pwp_vcg

set_option maxRecDepth 4096 in
/-- **Real-Bytecode `Call1Ok` for `$env_insert` (`spec_224`, 182 B)** — discharges `hEnvInsert`! -/
theorem env_insert_call1 {env : ModuleEnv}
    (hEnv4 : env FuncId.set_error = some spec_4)
    (hEnv213 : env FuncId.chk_decl_addr = some spec_213)
    (hEnv214 : env FuncId.chk_name_hash = some spec_214)
    (hEnv222 : env FuncId.chk_env_grow = some spec_222)
    (hEnv224 : env FuncId.env_insert = some spec_224)
    (id : UInt32) (g : Nat → UInt32) (m : ByteMem) :
    Call1Ok env FuncId.env_insert [id] g m (fun _ _ _ => True) := by
  have hDec : Decode.decodeBody spec_224.rawBytes = some ⟨7, [
    .globalGet 5, .i32Const 1, .i32LeU, .ifElse .empty [.i32Const 65535, .globalSet 40] [],
    .globalGet 40, .i32Const 0xFFFFF, .i32LtU, .globalGet 5, .globalGet 40, .i32Const 1, .i32ShrU,
    .i32GtU, .i32And, .ifElse .empty [.call FuncId.chk_env_grow] [],
    .globalGet 40, .localSet 2, .localGet 0, .call FuncId.chk_decl_addr, .i32Const 4, .i32Add,
    .i32Load 2 0, .localSet 1, .localGet 1, .call FuncId.chk_name_hash, .localGet 2, .i32And,
    .localSet 3, .i32Const 0, .localSet 4,
    .block .empty [.loop .empty [
      .localGet 4, .localGet 2, .i32GtU, .brIf 1,
      .i32Const 0x34800000, .localGet 3, .i32Const 2, .i32Shl, .i32Add, .localSet 7,
      .localGet 7, .i32Load 2 0, .localSet 5, .localGet 5, .i32Eqz,
      .ifElse .empty [.localGet 7, .localGet 0, .i32Store 2 0, .i32Const 1, .ret] [],
      .localGet 5, .call FuncId.chk_decl_addr, .i32Const 4, .i32Add, .i32Load 2 0, .localSet 6,
      .localGet 6, .localGet 1, .i32Eq,
      .ifElse .empty [.i32Const 8, .localGet 1, .localGet 0, .call FuncId.set_error, .i32Const 0, .ret] [],
      .localGet 3, .i32Const 1, .i32Add, .localGet 2, .i32And, .localSet 3,
      .localGet 4, .i32Const 1, .i32Add, .localSet 4, .br 0]],
    .i32Const 1, .localGet 1, .localGet 0, .call FuncId.set_error, .i32Const 0]⟩ := rfl
  refine ⟨spec_224, _, hEnv224, hDec, rfl, rfl, ?_⟩
  have hErr := set_error_call0 hEnv4
  have hAddr := chk_decl_addr_call1 hEnv213
  have hHash := chk_name_hash_call1 hEnv214
  have hGrow := chk_env_grow_call0 hEnv213 hEnv214 hEnv222
  have hTail : ∀ (s : ByteState), s.stack = [] →
      PWP env [
        .globalGet 40, .localSet 2, .localGet 0, .call FuncId.chk_decl_addr, .i32Const 4, .i32Add,
        .i32Load 2 0, .localSet 1, .localGet 1, .call FuncId.chk_name_hash, .localGet 2, .i32And,
        .localSet 3, .i32Const 0, .localSet 4,
        .block .empty [.loop .empty [
          .localGet 4, .localGet 2, .i32GtU, .brIf 1,
          .i32Const 0x34800000, .localGet 3, .i32Const 2, .i32Shl, .i32Add, .localSet 7,
          .localGet 7, .i32Load 2 0, .localSet 5, .localGet 5, .i32Eqz,
          .ifElse .empty [.localGet 7, .localGet 0, .i32Store 2 0, .i32Const 1, .ret] [],
          .localGet 5, .call FuncId.chk_decl_addr, .i32Const 4, .i32Add, .i32Load 2 0, .localSet 6,
          .localGet 6, .localGet 1, .i32Eq,
          .ifElse .empty [.i32Const 8, .localGet 1, .localGet 0, .call FuncId.set_error, .i32Const 0, .ret] [],
          .localGet 3, .i32Const 1, .i32Add, .localGet 2, .i32And, .localSet 3,
          .localGet 4, .i32Const 1, .i32Add, .localSet 4, .br 0]],
        .i32Const 1, .localGet 1, .localGet 0, .call FuncId.set_error, .i32Const 0] s
      (FuncPost (fun st' => ∃ r, st'.stack = [r] ∧ True)) := by
    intro s hS; rcases s with ⟨l, g1, m1, stk⟩; subst hS; unfold FuncPost; pwp_vcg
    refine pwp_call1 (args := [_]) rfl (hAddr _ _ _) ?_; intro _ _ _ _; pwp_vcg
    refine pwp_call1 (args := [_]) rfl (hHash _ _ _) ?_; intro _ _ _ _; pwp_vcg
    pwp_loop (fun s => s.stack = [])
    · rfl
    · intro s2 hS2; rcases s2 with ⟨l2, g2, m2, stk2⟩; subst hS2
      pwp_step; pwp_step; pwp_step; pwp_step
      · dsimp only; pwp_step; pwp_step; pwp_step
        refine pwp_call0 (args := [1, l2 1, l2 0]) rfl (hErr _ _ _ _ _) ?_
        intro _ _ _; pwp_step; pwp_step; exact ⟨Or.inl rfl, 0, rfl⟩
      · pwp_step; pwp_step; pwp_step; pwp_step; pwp_step; pwp_step; pwp_step; pwp_step; pwp_step
        pwp_step; pwp_step; pwp_step
        · pwp_step; pwp_step; pwp_step; pwp_step; pwp_step; exact ⟨1, rfl⟩
        · pwp_step; pwp_step
          refine pwp_call1 (args := [_]) rfl (hAddr _ _ _) ?_; intro _ _ _ _
          pwp_step; pwp_step; pwp_step; pwp_step; pwp_step; pwp_step; pwp_step; pwp_step
          · pwp_step; pwp_step; pwp_step
            refine pwp_call0 (args := [8, l2 1, l2 0]) rfl (hErr _ _ _ _ _) ?_
            intro _ _ _; pwp_step; pwp_step; exact ⟨0, rfl⟩
          · pwp_step; pwp_vcg
  dsimp only
  refine pwp_seq (is1 := [
    .globalGet 5, .i32Const 1, .i32LeU, .ifElse .empty [.i32Const 65535, .globalSet 40] [],
    .globalGet 40, .i32Const 0xFFFFF, .i32LtU, .globalGet 5, .globalGet 40, .i32Const 1, .i32ShrU,
    .i32GtU, .i32And, .ifElse .empty [.call FuncId.chk_env_grow] []]) ?_
  have hPre : PWP env [
    .globalGet 5, .i32Const 1, .i32LeU, .ifElse .empty [.i32Const 65535, .globalSet 40] [],
    .globalGet 40, .i32Const 0xFFFFF, .i32LtU, .globalGet 5, .globalGet 40, .i32Const 1, .i32ShrU,
    .i32GtU, .i32And, .ifElse .empty [.call FuncId.chk_env_grow] []]
    ⟨initLocals [id], g, m, []⟩ (fun c s' => c = .normal ∧ s'.stack = []) := by
    pwp_step; pwp_step; pwp_step; pwp_step
    · pwp_step; pwp_step; pwp_step
      pwp_step; pwp_step; pwp_step; pwp_step; pwp_step; pwp_step; pwp_step; pwp_step; pwp_step; pwp_step
      · refine pwp_call0 (args := []) rfl (hGrow _ _) ?_; intro _ _ _; pwp_step; pwp_step; exact ⟨rfl, rfl⟩
      · pwp_step; pwp_step; exact ⟨rfl, rfl⟩
    · pwp_step
      pwp_step; pwp_step; pwp_step; pwp_step; pwp_step; pwp_step; pwp_step; pwp_step; pwp_step; pwp_step
      · refine pwp_call0 (args := []) rfl (hGrow _ _) ?_; intro _ _ _; pwp_step; pwp_step; exact ⟨rfl, rfl⟩
      · pwp_step; pwp_step; exact ⟨rfl, rfl⟩
  refine pwp_conseq hPre ?_
  rintro c s' ⟨rfl, hS'⟩; exact hTail s' hS'

set_option maxRecDepth 4096 in
/-- **Real-Bytecode `Call0Ok` for `$chk_env_remove` (`spec_225`, 248 B)** — discharges `hEnvRemove`! -/
theorem chk_env_remove_call0 {env : ModuleEnv}
    (hEnv213 : env FuncId.chk_decl_addr = some spec_213)
    (hEnv214 : env FuncId.chk_name_hash = some spec_214)
    (hEnv225 : env FuncId.chk_env_remove = some spec_225)
    (nm : UInt32) (g : Nat → UInt32) (m : ByteMem) :
    Call0Ok env FuncId.chk_env_remove [nm] g m (fun _ _ => True) := by
  have hDec : Decode.decodeBody spec_225.rawBytes = some ⟨7, [
    .globalGet 40, .localSet 1, .localGet 0, .call FuncId.chk_name_hash, .localGet 1, .i32And,
    .localSet 2, .i32Const 0, .localSet 7,
    .block .empty [.loop .empty [
      .localGet 7, .localGet 1, .i32GtU, .ifElse .empty [.ret] [],
      .i32Const 0x34800000, .localGet 2, .i32Const 2, .i32Shl, .i32Add, .i32Load 2 0, .localSet 5,
      .localGet 5, .i32Eqz, .ifElse .empty [.ret] [],
      .localGet 5, .call FuncId.chk_decl_addr, .i32Const 4, .i32Add, .i32Load 2 0, .localSet 6,
      .localGet 6, .localGet 0, .i32Eq, .brIf 1,
      .localGet 2, .i32Const 1, .i32Add, .localGet 1, .i32And, .localSet 2,
      .localGet 7, .i32Const 1, .i32Add, .localSet 7, .br 0]],
    .i32Const 0x34800000, .localGet 2, .i32Const 2, .i32Shl, .i32Add, .i32Const 0, .i32Store 2 0,
    .localGet 2, .i32Const 1, .i32Add, .localGet 1, .i32And, .localSet 3,
    .block .empty [.loop .empty [
      .i32Const 0x34800000, .localGet 3, .i32Const 2, .i32Shl, .i32Add, .i32Load 2 0, .localSet 5,
      .localGet 5, .i32Eqz, .brIf 1,
      .localGet 5, .call FuncId.chk_decl_addr, .i32Const 4, .i32Add, .i32Load 2 0, .localSet 6,
      .localGet 6, .call FuncId.chk_name_hash, .localGet 1, .i32And, .localSet 4,
      .localGet 3, .localGet 4, .i32Sub, .localGet 1, .i32And,
      .localGet 3, .localGet 2, .i32Sub, .localGet 1, .i32And, .i32GeU,
      .ifElse .empty [
        .i32Const 0x34800000, .localGet 2, .i32Const 2, .i32Shl, .i32Add, .localGet 5, .i32Store 2 0,
        .i32Const 0x34800000, .localGet 3, .i32Const 2, .i32Shl, .i32Add, .i32Const 0, .i32Store 2 0,
        .localGet 3, .localSet 2] [],
      .localGet 3, .i32Const 1, .i32Add, .localGet 1, .i32And, .localSet 3, .br 0]]]⟩ := rfl
  refine ⟨spec_225, _, hEnv225, hDec, rfl, rfl, ?_⟩
  have hAddr := chk_decl_addr_call1 hEnv213
  have hHash := chk_name_hash_call1 hEnv214
  dsimp only; unfold FuncPost; pwp_vcg
  refine pwp_call1 (args := [_]) rfl (hHash _ _ _) ?_; intro _ _ _ _; pwp_vcg
  pwp_loop (fun s => s.stack = [])
  · rfl
  · intro s hS; rcases s with ⟨l, g1, m1, stk⟩; subst hS; pwp_vcg
    refine pwp_call1 (args := [_]) rfl (hAddr _ _ _) ?_; intro _ _ _ _; pwp_vcg
    pwp_vcg
    pwp_loop (fun s => s.stack = [])
    · rfl
    · intro s2 hS2; rcases s2 with ⟨l2, g2, m2, stk2⟩; subst hS2; pwp_vcg
      · pwp_vcg
      · refine pwp_call1 (args := [_]) rfl (hAddr _ _ _) ?_; intro _ _ _ _; pwp_vcg
        refine pwp_call1 (args := [_]) rfl (hHash _ _ _) ?_; intro _ _ _ _; pwp_vcg

/-- **Real-Bytecode `Call1Ok` for `$chk_push_ctor_params` (`spec_266`, 102 B)** —
    discharges `hPushCtorParams`! -/
theorem chk_push_ctor_params_call1 {env : ModuleEnv}
    (hEnv4 : env FuncId.set_error = some spec_4)
    (hEnv206 : env FuncId.chk_expr_tag = some spec_206)
    (hEnv209 : env FuncId.chk_expr_c = some spec_209)
    (hEnv215 : env FuncId.chk_spb_push = some spec_215)
    (hEnv266 : env FuncId.chk_push_ctor_params = some spec_266)
    (hWhnf : ∀ e g m, Call1Ok env FuncId.whnf [e] g m (fun _ _ _ => True))
    (hPushBinder : ∀ e g m, Call1Ok env FuncId.chk_lctx_push_binder [e] g m (fun _ _ _ => True))
    (hMkFvar : ∀ id g m, Call1Ok env FuncId.expr_mk_fvar [id] g m (fun _ _ _ => True))
    (hInst1 : ∀ b a g m, Call1Ok env FuncId.expr_instantiate1 [b, a] g m (fun _ _ _ => True))
    (ty np nm : UInt32) (g : Nat → UInt32) (m : ByteMem) :
    Call1Ok env FuncId.chk_push_ctor_params [ty, np, nm] g m (fun _ _ _ => True) := by
  have hDec : Decode.decodeBody spec_266.rawBytes = some ⟨3, [
    .block .empty [.loop .empty [
      .localGet 3, .localGet 1, .i32GeU, .brIf 1,
      .localGet 0, .call FuncId.whnf, .localSet 0,
      .localGet 0, .call FuncId.chk_expr_tag, .i32Const 6, .i32Ne,
      .ifElse .empty [.i32Const 9, .localGet 2, .localGet 3, .call FuncId.set_error, .i32Const 0, .ret] [],
      .localGet 0, .call FuncId.chk_lctx_push_binder, .localSet 4,
      .localGet 4, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
      .localGet 4, .call FuncId.expr_mk_fvar, .localSet 5,
      .localGet 5, .call FuncId.chk_spb_push, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
      .localGet 0, .call FuncId.chk_expr_c, .localGet 5, .call FuncId.expr_instantiate1, .localSet 0,
      .localGet 3, .i32Const 1, .i32Add, .localSet 3, .br 0]],
    .localGet 0]⟩ := rfl
  refine ⟨spec_266, _, hEnv266, hDec, rfl, rfl, ?_⟩
  have hErr := set_error_call0 hEnv4
  have hTag := chk_expr_tag_call1 hEnv206
  have hC := chk_expr_c_call1 hEnv209
  have hSpb := chk_spb_push_call1 hEnv4 hEnv215
  dsimp only; unfold FuncPost; pwp_step
  pwp_loop (fun s => s.stack = [])
  · rfl
  · intro s hS; rcases s with ⟨l, g1, m1, stk⟩; subst hS; pwp_vcg
    · pwp_vcg; exact ⟨_, rfl⟩
    · refine pwp_call1 (args := [l 0]) rfl (hWhnf _ _ _) ?_; intro rW gW mW _; pwp_vcg
      refine pwp_call1 (args := [rW]) rfl (hTag _ _ _) ?_; intro rT gT mT _; pwp_vcg
      · refine pwp_call0 (args := [9, l 2, l 3]) rfl (hErr _ _ _ _ _) ?_
        intro _ _ _; pwp_step; pwp_step; exact ⟨0, rfl⟩
      · refine pwp_call1 (args := [rW]) rfl (hPushBinder _ _ _) ?_; intro rB gB mB _
        pwp_step; pwp_step; pwp_step; pwp_step
        · pwp_step; pwp_step; exact ⟨0, rfl⟩
        · pwp_step; pwp_step
          refine pwp_call1 (args := [rB]) rfl (hMkFvar _ _ _) ?_; intro rF gF mF _
          pwp_step; pwp_step
          refine pwp_call1 (args := [rF]) rfl (hSpb _ _ _) ?_; intro rS gS mS _
          pwp_step; pwp_step
          · pwp_step; pwp_step; exact ⟨0, rfl⟩
          · pwp_step; pwp_step
            refine pwp_call1 (args := [rW]) rfl (hC _ _ _) ?_; intro rC gC mC _
            pwp_step
            refine pwp_call1 (args := [rC, rF]) rfl (hInst1 _ _ _ _) ?_; intro _ _ _ _; pwp_vcg

set_option maxRecDepth 4096 in
/-- All 15 discharged callee specs are identically bound in BOTH `allKernelEnv` and `verifyKernelEnv`. -/
theorem e4_callees_verify_eq :
    GeneratedVerify.spec_4 = spec_4 ∧ GeneratedVerify.spec_11 = spec_11 ∧
    GeneratedVerify.spec_206 = spec_206 ∧ GeneratedVerify.spec_207 = spec_207 ∧
    GeneratedVerify.spec_208 = spec_208 ∧ GeneratedVerify.spec_209 = spec_209 ∧
    GeneratedVerify.spec_213 = spec_213 ∧ GeneratedVerify.spec_214 = spec_214 ∧
    GeneratedVerify.spec_215 = spec_215 ∧ GeneratedVerify.spec_216 = spec_216 ∧
    GeneratedVerify.spec_218 = spec_218 ∧ GeneratedVerify.spec_222 = spec_222 ∧
    GeneratedVerify.spec_224 = spec_224 ∧ GeneratedVerify.spec_225 = spec_225 ∧
    GeneratedVerify.spec_266 = spec_266 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Proofs.E4InductQuot
