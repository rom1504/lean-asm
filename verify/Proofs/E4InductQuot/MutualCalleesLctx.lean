import Kernel
import Spec.TypeTheory
import Wasm.Hoare
import Wasm.VCG
import Generated.AllKernelBytes
import Proofs.E4InductQuot.MutualPhaseAB
import Proofs.E4InductQuot.MutualCalleesCore

/-!
  `Proofs.E4InductQuot.MutualCalleesLctx` — Direct Real-Bytecode `PWP` Discharges for
  Allocator, Local-Context, App-Unwind, Environment-Lookup, and Sort/Prop Callees:
  - `$aux_alloc` (`spec_14`, 47 B), `$chk_aux1` (`spec_254`, 24 B)
  - `$str_intern` (`spec_15`, 76 B), `$chk_expr_d` (`spec_210`, 16 B)
  - `$lctx_push` (`spec_16`, 194 B), `$lctx_pop` (`spec_17`, 17 B), `$lctx_get_type` (`spec_18`, 17 B)
  - `$chk_lctx_push_binder` (`spec_273`, 21 B), `$chk_unwind_app` (`spec_228`, 118 B)
  - `$env_find` (`spec_223`, 123 B), `$chk_spb_reserve_zeros` (`spec_275`, 40 B)
  - `$chk_name_in_list` (`spec_271`, 52 B), `$level_is_zero` (`spec_32`, 5 B)
  - `$ensure_sort` (`spec_226`, 72 B), `$chk_is_prop_type` (`spec_227`, 42 B)
-/

namespace Proofs.E4InductQuot

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated.All Generated.Vertical

/-- Real-bytecode `Call1Ok` for `$aux_alloc` (`spec_14`, 47 B). -/
theorem aux_alloc_call1 {env : ModuleEnv}
    (hEnv4 : env FuncId.set_error = some spec_4)
    (hEnv14 : env FuncId.aux_alloc = some spec_14)
    (n : UInt32) (g : Nat → UInt32) (m : ByteMem) :
    Call1Ok env FuncId.aux_alloc [n] g m (fun _ _ _ => True) := by
  have hDec : Decode.decodeBody spec_14.rawBytes = some ⟨2, [
    .globalGet 4, .localSet 1, .localGet 1, .localGet 0, .i32Const 2, .i32Shl, .i32Add, .localSet 2,
    .localGet 2, .i32Const 0x61fffff0, .i32GtU,
    .ifElse .empty [.i32Const 1, .localGet 1, .localGet 0, .call FuncId.set_error, .i32Const 0, .ret] [],
    .localGet 2, .globalSet 4, .localGet 1]⟩ := rfl
  refine ⟨spec_14, _, hEnv14, hDec, rfl, rfl, ?_⟩
  have hErr := set_error_call0 hEnv4
  generalize initLocals [n] = l0
  dsimp only; unfold FuncPost; pwp_vcg
  · refine pwp_call0 (args := [1, _, _]) rfl (hErr _ _ _ _ _) ?_; intro _ _ _
    pwp_step; pwp_step; exact ⟨0, rfl⟩
  · exact ⟨_, rfl⟩

/-- Real-bytecode `Call1Ok` for `$chk_aux1` (`spec_254`, 24 B). -/
theorem chk_aux1_call1 {env : ModuleEnv}
    (hEnv4 : env FuncId.set_error = some spec_4)
    (hEnv14 : env FuncId.aux_alloc = some spec_14)
    (hEnv254 : env FuncId.chk_aux1 = some spec_254)
    (v : UInt32) (g : Nat → UInt32) (m : ByteMem) :
    Call1Ok env FuncId.chk_aux1 [v] g m (fun _ _ _ => True) := by
  have hDec : Decode.decodeBody spec_254.rawBytes = some ⟨1, [
    .i32Const 1, .call FuncId.aux_alloc, .localSet 1,
    .localGet 1, .ifElse .empty [.localGet 1, .localGet 0, .i32Store 2 0] [], .localGet 1]⟩ := rfl
  refine ⟨spec_254, _, hEnv254, hDec, rfl, rfl, ?_⟩
  have hAux := aux_alloc_call1 hEnv4 hEnv14
  generalize initLocals [v] = l0
  dsimp only; unfold FuncPost; pwp_vcg
  refine pwp_call1 (args := [1]) rfl (hAux _ _ _) ?_; intro _ _ _ _; pwp_vcg
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- Real-bytecode `Call1Ok` for `$str_intern` (`spec_15`, 76 B). -/
theorem str_intern_call1 {env : ModuleEnv}
    (hEnv4 : env FuncId.set_error = some spec_4)
    (hEnv15 : env FuncId.str_intern = some spec_15)
    (ptr len : UInt32) (g : Nat → UInt32) (m : ByteMem) :
    Call1Ok env FuncId.str_intern [ptr, len] g m (fun _ _ _ => True) := by
  have hDec : Decode.decodeBody spec_15.rawBytes = some ⟨3, [
    .globalGet 0, .localSet 2, .localGet 1, .i32Const 3, .i32Add, .i32Const 0xfffffffc, .i32And, .localSet 3,
    .localGet 2, .i32Const 4, .i32Add, .localGet 3, .i32Add, .localSet 4,
    .localGet 4, .i32Const 0x1fffff0, .i32GtU,
    .ifElse .empty [.i32Const 1, .localGet 2, .localGet 1, .call FuncId.set_error, .i32Const 0, .ret] [],
    .localGet 2, .localGet 1, .i32Store 2 0,
    .localGet 2, .i32Const 4, .i32Add, .localGet 0, .localGet 1, .memoryCopy,
    .localGet 4, .globalSet 0, .localGet 2]⟩ := rfl
  refine ⟨spec_15, _, hEnv15, hDec, rfl, rfl, ?_⟩
  have hErr := set_error_call0 hEnv4
  generalize initLocals [ptr, len] = l0
  dsimp only; unfold FuncPost; pwp_vcg
  · refine pwp_call0 (args := [1, _, _]) rfl (hErr _ _ _ _ _) ?_; intro _ _ _
    pwp_step; pwp_step; exact ⟨0, rfl⟩
  · exact ⟨_, rfl⟩

/-- Real-bytecode `Call1Ok` for `$chk_expr_d` (`spec_210`, 16 B). -/
theorem chk_expr_d_call1 {env : ModuleEnv}
    (hEnv210 : env FuncId.chk_expr_d = some spec_210)
    (e : UInt32) (g : Nat → UInt32) (m : ByteMem) :
    Call1Ok env FuncId.chk_expr_d [e] g m (fun _ _ _ => True) := by
  have hDec : Decode.decodeBody spec_210.rawBytes = some ⟨0, [
    .i32Const 0x6800010, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]⟩ := rfl
  refine ⟨spec_210, _, hEnv210, hDec, rfl, rfl, ?_⟩
  unfold FuncPost; pwp_vcg; exact ⟨_, rfl⟩

set_option maxRecDepth 4096 in
/-- Real-bytecode `Call1Ok` for `$lctx_push` (`spec_16`, 194 B). -/
theorem lctx_push_call1 {env : ModuleEnv}
    (hEnv4 : env FuncId.set_error = some spec_4)
    (hEnv16 : env FuncId.lctx_push = some spec_16)
    (nm ty val bi : UInt32) (g : Nat → UInt32) (m : ByteMem) :
    Call1Ok env FuncId.lctx_push [nm, ty, val, bi] g m (fun _ _ _ => True) := by
  have hDec : Decode.decodeBody spec_16.rawBytes = some ⟨5, [
    .globalGet 6, .i32Const 1, .i32Add, .localSet 4,
    .localGet 4, .i32Const 0xbfffe, .i32GeU,
    .ifElse .empty [.i32Const 13, .localGet 4, .i32Const 0, .call FuncId.set_error, .i32Const 0, .ret] [],
    .localGet 4, .globalSet 6,
    .i32Const 0x39000000, .localGet 4, .i32Const 4, .i32Shl, .i32Add, .localSet 5,
    .localGet 4, .i32Const 2, .i32Shl, .i32Load 2 968884224, .localSet 7,
    .localGet 4, .i32Const 1, .i32Sub, .i32Const 2, .i32Shl, .i32Load 2 968884224, .localSet 8,
    .localGet 7, .globalGet 8, .i32GtU, .localGet 7, .localGet 8, .i32GtU, .i32And,
    .localGet 5, .i32Load 2 0, .localGet 1, .i32Eq,
    .localGet 5, .i32Load 2 4, .localGet 2, .i32Eq, .i32And, .i32And,
    .ifElse .empty [.localGet 5, .localGet 0, .i32Store 2 8, .localGet 5, .localGet 3, .i32Store 2 12, .localGet 4, .ret] [],
    .globalGet 7, .i32Const 1, .i32Add, .localSet 6, .localGet 6, .globalSet 7,
    .localGet 4, .i32Const 2, .i32Shl, .localGet 6, .i32Store 2 968884224,
    .localGet 5, .localGet 1, .i32Store 2 0,
    .localGet 5, .i32Const 4, .i32Add, .localGet 2, .i32Store 2 0,
    .localGet 5, .i32Const 8, .i32Add, .localGet 0, .i32Store 2 0,
    .localGet 5, .i32Const 12, .i32Add, .localGet 3, .i32Store 2 0, .localGet 4]⟩ := rfl
  refine ⟨spec_16, _, hEnv16, hDec, rfl, rfl, ?_⟩
  have hErr := set_error_call0 hEnv4
  generalize initLocals [nm, ty, val, bi] = l0
  dsimp only; unfold FuncPost; pwp_vcg
  · refine pwp_call0 (args := [13, _, 0]) rfl (hErr _ _ _ _ _) ?_; intro _ _ _
    pwp_step; pwp_step; exact ⟨0, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- Real-bytecode `Call0Ok` for `$lctx_pop` (`spec_17`, 17 B). -/
theorem lctx_pop_call0 {env : ModuleEnv}
    (hEnv17 : env FuncId.lctx_pop = some spec_17) (g : Nat → UInt32) (m : ByteMem) :
    Call0Ok env FuncId.lctx_pop [] g m (fun _ _ => True) := by
  have hDec : Decode.decodeBody spec_17.rawBytes = some ⟨0, [
    .globalGet 6, .i32Const 0, .i32GtU,
    .ifElse .empty [.globalGet 6, .i32Const 1, .i32Sub, .globalSet 6] []]⟩ := rfl
  refine ⟨spec_17, _, hEnv17, hDec, rfl, rfl, ?_⟩
  unfold FuncPost; pwp_vcg

/-- Real-bytecode `Call1Ok` for `$lctx_get_type` (`spec_18`, 17 B). -/
theorem lctx_get_type_call1 {env : ModuleEnv}
    (hEnv18 : env FuncId.lctx_get_type = some spec_18)
    (fv : UInt32) (g : Nat → UInt32) (m : ByteMem) :
    Call1Ok env FuncId.lctx_get_type [fv] g m (fun _ _ _ => True) := by
  have hDec : Decode.decodeBody spec_18.rawBytes = some ⟨0, [
    .i32Const 0x39000000, .localGet 0, .i32Const 4, .i32Shl, .i32Add, .i32Load 2 0]⟩ := rfl
  refine ⟨spec_18, _, hEnv18, hDec, rfl, rfl, ?_⟩
  unfold FuncPost; pwp_vcg; exact ⟨_, rfl⟩

/-- Real-bytecode `Call1Ok` for `$chk_lctx_push_binder` (`spec_273`, 21 B). -/
theorem chk_lctx_push_binder_call1 {env : ModuleEnv}
    (hEnv4 : env FuncId.set_error = some spec_4)
    (hEnv16 : env FuncId.lctx_push = some spec_16)
    (hEnv207 : env FuncId.chk_expr_a = some spec_207)
    (hEnv208 : env FuncId.chk_expr_b = some spec_208)
    (hEnv210 : env FuncId.chk_expr_d = some spec_210)
    (hEnv273 : env FuncId.chk_lctx_push_binder = some spec_273)
    (e : UInt32) (g : Nat → UInt32) (m : ByteMem) :
    Call1Ok env FuncId.chk_lctx_push_binder [e] g m (fun _ _ _ => True) := by
  have hDec : Decode.decodeBody spec_273.rawBytes = some ⟨0, [
    .localGet 0, .call FuncId.chk_expr_a, .localGet 0, .call FuncId.chk_expr_b,
    .i32Const 0, .localGet 0, .call FuncId.chk_expr_d, .call FuncId.lctx_push]⟩ := rfl
  refine ⟨spec_273, _, hEnv273, hDec, rfl, rfl, ?_⟩
  have hA := chk_expr_a_call1 hEnv207
  have hB := chk_expr_b_call1 hEnv208
  have hD := chk_expr_d_call1 hEnv210
  have hPush := lctx_push_call1 hEnv4 hEnv16
  generalize initLocals [e] = l0
  dsimp only; unfold FuncPost; pwp_vcg
  refine pwp_call1 (args := [_]) rfl (hA _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [_]) rfl (hB _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [_]) rfl (hD _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [_, _, 0, _]) rfl (hPush _ _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
  exact ⟨_, rfl⟩

private theorem decode_chk_unwind_app :
    Decode.decodeBody spec_228.rawBytes = some ⟨5, [
      .globalGet 10, .localSet 2, .localGet 0, .localSet 1,
      .block .empty [.loop .empty [
        .localGet 1, .call FuncId.chk_expr_tag, .i32Const 4, .i32Ne, .brIf 1,
        .localGet 1, .call FuncId.chk_expr_b, .call FuncId.chk_spb_push, .i32Eqz,
        .ifElse .empty [.i32Const 0, .ret] [],
        .localGet 1, .call FuncId.chk_expr_a, .localSet 1, .br 0]],
      .localGet 2, .localSet 3, .globalGet 10, .i32Const 4, .i32Sub, .localSet 4,
      .block .empty [.loop .empty [
        .localGet 3, .localGet 4, .i32GeU, .brIf 1,
        .localGet 3, .i32Load 2 0, .localSet 5,
        .localGet 3, .localGet 4, .i32Load 2 0, .i32Store 2 0,
        .localGet 4, .localGet 5, .i32Store 2 0,
        .localGet 3, .i32Const 4, .i32Add, .localSet 3,
        .localGet 4, .i32Const 4, .i32Sub, .localSet 4, .br 0]],
      .localGet 1]⟩ := rfl

/-- Real-bytecode `Call1Ok` for `$chk_unwind_app` (`spec_228`, 118 B). -/
theorem chk_unwind_app_call1 {env : ModuleEnv}
    (hEnv4 : env FuncId.set_error = some spec_4)
    (hEnv206 : env FuncId.chk_expr_tag = some spec_206)
    (hEnv207 : env FuncId.chk_expr_a = some spec_207)
    (hEnv208 : env FuncId.chk_expr_b = some spec_208)
    (hEnv215 : env FuncId.chk_spb_push = some spec_215)
    (hEnv228 : env FuncId.chk_unwind_app = some spec_228)
    (e : UInt32) (g : Nat → UInt32) (m : ByteMem) :
    Call1Ok env FuncId.chk_unwind_app [e] g m (fun _ _ _ => True) := by
  refine ⟨spec_228, _, hEnv228, decode_chk_unwind_app, rfl, rfl, ?_⟩
  have hTag := chk_expr_tag_call1 hEnv206
  have hA := chk_expr_a_call1 hEnv207
  have hB := chk_expr_b_call1 hEnv208
  have hSpb := chk_spb_push_call1 hEnv4 hEnv215
  have hLoop2 : ∀ (s : ByteState), s.stack = [] →
      PWP env [
        .localGet 2, .localSet 3, .globalGet 10, .i32Const 4, .i32Sub, .localSet 4,
        .block .empty [.loop .empty [
          .localGet 3, .localGet 4, .i32GeU, .brIf 1,
          .localGet 3, .i32Load 2 0, .localSet 5,
          .localGet 3, .localGet 4, .i32Load 2 0, .i32Store 2 0,
          .localGet 4, .localGet 5, .i32Store 2 0,
          .localGet 3, .i32Const 4, .i32Add, .localSet 3,
          .localGet 4, .i32Const 4, .i32Sub, .localSet 4, .br 0]],
        .localGet 1] s (fun c st' => (c = .normal ∨ c = .ret) ∧ ∃ r, st'.stack = [r]) := by
    intro s hS; rcases s with ⟨l, g1, m1, stk⟩; subst hS; pwp_vcg
    pwp_loop (fun s => s.stack = [])
    · rfl
    · intro s1 hS1; rcases s1 with ⟨l1, g2, m2, stk2⟩; subst hS1; pwp_vcg
      pwp_vcg; exact ⟨_, rfl⟩
  generalize initLocals [e] = l0
  dsimp only; unfold FuncPost; pwp_vcg
  pwp_loop (fun s => s.stack = [])
  · rfl
  · intro s hS; rcases s with ⟨l, g1, m1, stk⟩; subst hS; pwp_vcg
    refine pwp_call1 (args := [_]) rfl (hTag _ _ _) ?_; intro _ _ _ _
    pwp_step; pwp_step; pwp_step
    · dsimp only; exact hLoop2 ⟨l, _, _, []⟩ rfl
    · pwp_step
      refine pwp_call1 (args := [_]) rfl (hB _ _ _) ?_; intro _ _ _ _
      refine pwp_call1 (args := [_]) rfl (hSpb _ _ _) ?_; intro _ _ _ _
      pwp_step; pwp_step
      · pwp_step; pwp_step; exact ⟨0, rfl⟩
      · pwp_step; pwp_step
        refine pwp_call1 (args := [_]) rfl (hA _ _ _) ?_; intro _ _ _ _
        pwp_vcg

private theorem decode_env_find :
    Decode.decodeBody spec_223.rawBytes = some ⟨5, [
      .globalGet 5, .i32Const 1, .i32LeU,
      .ifElse .empty [.i32Const 65535, .globalSet 40, .i32Const 0, .ret] [],
      .globalGet 40, .localSet 1,
      .localGet 0, .call FuncId.chk_name_hash, .localGet 1, .i32And, .localSet 2,
      .i32Const 0, .localSet 3,
      .block .empty [.loop .empty [
        .localGet 3, .localGet 1, .i32GtU, .brIf 1,
        .i32Const 0x34800000, .localGet 2, .i32Const 2, .i32Shl, .i32Add, .i32Load 2 0, .localSet 4,
        .localGet 4, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
        .localGet 4, .call FuncId.chk_decl_addr, .i32Const 4, .i32Add, .i32Load 2 0, .localSet 5,
        .localGet 5, .localGet 0, .i32Eq, .ifElse .empty [.localGet 4, .ret] [],
        .localGet 2, .i32Const 1, .i32Add, .localGet 1, .i32And, .localSet 2,
        .localGet 3, .i32Const 1, .i32Add, .localSet 3, .br 0]],
      .i32Const 0]⟩ := rfl

/-- Real-bytecode `Call1Ok` for `$env_find` (`spec_223`, 123 B). -/
theorem env_find_call1 {env : ModuleEnv}
    (hEnv213 : env FuncId.chk_decl_addr = some spec_213)
    (hEnv214 : env FuncId.chk_name_hash = some spec_214)
    (hEnv223 : env FuncId.env_find = some spec_223)
    (nm : UInt32) (g : Nat → UInt32) (m : ByteMem) :
    Call1Ok env FuncId.env_find [nm] g m (fun _ _ _ => True) := by
  refine ⟨spec_223, _, hEnv223, decode_env_find, rfl, rfl, ?_⟩
  have hAddr := chk_decl_addr_call1 hEnv213
  have hHash := chk_name_hash_call1 hEnv214
  generalize initLocals [nm] = l0
  dsimp only; unfold FuncPost
  pwp_step; pwp_step; pwp_step; pwp_step
  · pwp_step; pwp_step; pwp_step; pwp_step; exact ⟨Or.inr rfl, 0, rfl, trivial⟩
  · pwp_step; pwp_step; pwp_step; pwp_step
    refine pwp_call1 (args := [_]) rfl (hHash _ _ _) ?_; intro _ _ _ _
    pwp_step; pwp_step; pwp_step; pwp_step; pwp_step; pwp_step
    pwp_loop (fun s => s.stack = [])
    · rfl
    · intro s hS; rcases s with ⟨l, g1, m1, stk⟩; subst hS
      pwp_step; pwp_step; pwp_step; pwp_step
      · dsimp only; pwp_step; pwp_step; exact ⟨Or.inl rfl, 0, rfl, trivial⟩
      · pwp_step; pwp_step; pwp_step; pwp_step; pwp_step; pwp_step; pwp_step; pwp_step; pwp_step; pwp_step
        · pwp_step; pwp_step; exact ⟨Or.inr trivial, 0, rfl, trivial⟩
        · pwp_step; pwp_step
          refine pwp_call1 (args := [_]) rfl (hAddr _ _ _) ?_; intro _ _ _ _
          pwp_step; pwp_step; pwp_step; pwp_step; pwp_step; pwp_step; pwp_step; pwp_step
          · pwp_step; pwp_step; exact ⟨Or.inr trivial, _, rfl, trivial⟩
          · pwp_step; pwp_vcg

/-- Real-bytecode `Call1Ok` for `$chk_spb_reserve_zeros` (`spec_275`, 40 B). -/
theorem chk_spb_reserve_zeros_call1 {env : ModuleEnv}
    (hEnv4 : env FuncId.set_error = some spec_4)
    (hEnv215 : env FuncId.chk_spb_push = some spec_215)
    (hEnv275 : env FuncId.chk_spb_reserve_zeros = some spec_275)
    (n : UInt32) (g : Nat → UInt32) (m : ByteMem) :
    Call1Ok env FuncId.chk_spb_reserve_zeros [n] g m (fun _ _ _ => True) := by
  have hDec : Decode.decodeBody spec_275.rawBytes = some ⟨1, [
    .block .empty [.loop .empty [
      .localGet 1, .localGet 0, .i32GeU, .brIf 1,
      .i32Const 0, .call FuncId.chk_spb_push, .i32Eqz,
      .ifElse .empty [.i32Const 0, .ret] [],
      .localGet 1, .i32Const 1, .i32Add, .localSet 1, .br 0]],
    .i32Const 1]⟩ := rfl
  refine ⟨spec_275, _, hEnv275, hDec, rfl, rfl, ?_⟩
  have hSpb := chk_spb_push_call1 hEnv4 hEnv215
  generalize initLocals [n] = l0
  dsimp only; unfold FuncPost; pwp_vcg
  pwp_loop (fun s => s.stack = [])
  · rfl
  · intro s hS; rcases s with ⟨l, g1, m1, stk⟩; subst hS
    pwp_step; pwp_step; pwp_step; pwp_step
    · dsimp only; pwp_step; pwp_step; exact ⟨Or.inl rfl, 1, rfl⟩
    · pwp_step
      refine pwp_call1 (args := [0]) rfl (hSpb _ _ _) ?_; intro _ _ _ _
      pwp_step; pwp_step
      · pwp_step; pwp_step; exact ⟨0, rfl⟩
      · pwp_step; pwp_vcg

/-- Real-bytecode `Call1Ok` for `$chk_name_in_list` (`spec_271`, 52 B). -/
theorem chk_name_in_list_call1 {env : ModuleEnv}
    (hEnv271 : env FuncId.chk_name_in_list = some spec_271)
    (nm arr len : UInt32) (g : Nat → UInt32) (m : ByteMem) :
    Call1Ok env FuncId.chk_name_in_list [nm, arr, len] g m (fun _ _ _ => True) := by
  have hDec : Decode.decodeBody spec_271.rawBytes = some ⟨1, [
    .i32Const 0, .localSet 3,
    .block .empty [.loop .empty [
      .localGet 3, .localGet 2, .i32GeU, .brIf 1,
      .localGet 1, .localGet 3, .i32Const 2, .i32Shl, .i32Add, .i32Load 2 0,
      .localGet 0, .i32Eq, .ifElse .empty [.i32Const 1, .ret] [],
      .localGet 3, .i32Const 1, .i32Add, .localSet 3, .br 0]],
    .i32Const 0]⟩ := rfl
  refine ⟨spec_271, _, hEnv271, hDec, rfl, rfl, ?_⟩
  generalize initLocals [nm, arr, len] = l0
  dsimp only; unfold FuncPost; pwp_vcg
  pwp_loop (fun s => s.stack = [])
  · rfl
  · intro s hS; rcases s with ⟨l, g1, m1, stk⟩; subst hS
    pwp_step; pwp_step; pwp_step; pwp_step
    · dsimp only; pwp_step; pwp_step; exact ⟨Or.inl rfl, 0, rfl⟩
    · pwp_step; pwp_step; pwp_step; pwp_step; pwp_step; pwp_step; pwp_step; pwp_step; pwp_step
      · pwp_step; pwp_step; exact ⟨1, rfl⟩
      · pwp_step; pwp_vcg

/-- Real-bytecode `Call1Ok` for `$level_is_zero` (`spec_32`, 5 B). -/
theorem level_is_zero_call1 {env : ModuleEnv}
    (hEnv32 : env FuncId.level_is_zero = some spec_32)
    (l : UInt32) (g : Nat → UInt32) (m : ByteMem) :
    Call1Ok env FuncId.level_is_zero [l] g m (fun _ _ _ => True) := by
  have hDec : Decode.decodeBody spec_32.rawBytes = some ⟨0, [.localGet 0, .i32Eqz]⟩ := rfl
  refine ⟨spec_32, _, hEnv32, hDec, rfl, rfl, ?_⟩
  unfold FuncPost; pwp_vcg; exact ⟨_, rfl⟩

end Proofs.E4InductQuot
