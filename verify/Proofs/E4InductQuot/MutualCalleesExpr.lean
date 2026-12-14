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
  `Proofs.E4InductQuot.MutualCalleesExpr` — Direct Real-Bytecode `PWP` Discharges for
  Expr Constructors, Quotient Helpers, and Recursor-Building Expr Callees
  (modulo only the two SIMD-backed allocator primitives `expr_intern` and `expr_mk_app`):
  - `$expr_mk_unary_cached` (`spec_63`), `$expr_mk_bvar` (`spec_64`), `$expr_mk_fvar` (`spec_65`),
    `$expr_mk_sort` (`spec_66`), `$expr_mk_const` (`spec_67`), `$expr_mk_lam` (`spec_72`),
    `$expr_mk_forall` (`spec_73`)
  - `$chk_mk_pi` (`spec_255`), `$chk_mk_app2` (`spec_256`), `$chk_insert_quot_decl` (`spec_253`)
  - `$chk_app_exprs` (`spec_262`), `$chk_app_fvars` (`spec_263`), `$chk_build_rec_prefix` (`spec_270`)
  - `$chk_inst_params_fvars` (`spec_278`), `$chk_inst_aux_app` (`spec_260`), `$chk_abstract_fvars` (`spec_276`)
-/

namespace Proofs.E4InductQuot

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated.All Generated.Vertical

set_option maxRecDepth 4096 in
/-- Real-bytecode `Call1Ok` for `$expr_mk_unary_cached` (`spec_63`, 148 B). -/
theorem expr_mk_unary_cached_call1 {env : ModuleEnv}
    (hEnv20 : env FuncId.hash_mix = some spec_20)
    (hEnv63 : env FuncId.expr_mk_unary_cached = some spec_63)
    (hIntern : ∀ a0 a1 a2 a3 a4 a5 a6 a7 g m,
      Call1Ok env FuncId.expr_intern [a0, a1, a2, a3, a4, a5, a6, a7] g m (fun _ _ _ => True))
    (a0 a1 a2 a3 a4 a5 : UInt32) (g : Nat → UInt32) (m : ByteMem) :
    Call1Ok env FuncId.expr_mk_unary_cached [a0, a1, a2, a3, a4, a5] g m (fun _ _ _ => True) := by
  have hDec : Decode.decodeBody spec_63.rawBytes = some ⟨5, [
    .localGet 1, .localGet 5, .i32LtU,
    .ifElse .empty [
      .localGet 4, .localGet 1, .i32Const 3, .i32Shl, .i32Add, .localSet 7,
      .globalGet 14, .i32Const 1, .i32Shl, .localSet 8,
      .localGet 7, .i32Load 2 0, .localSet 9,
      .localGet 9, .i32Const 1, .i32Eq, .localGet 9, .localGet 8, .i32Eq, .i32Or,
      .ifElse .empty [.localGet 7, .i32Load 2 4, .ret] [],
      .i32Const 256, .localGet 0, .i32Add, .localGet 1, .call FuncId.hash_mix, .localSet 6,
      .localGet 0, .localGet 1, .i32Const 0, .i32Const 0, .i32Const 0, .localGet 6,
      .localGet 2, .localGet 3, .call FuncId.expr_intern, .localSet 10,
      .localGet 10, .ifElse .empty [
        .localGet 7, .i32Const 1, .localGet 8, .localGet 10, .globalGet 13, .i32LtU, .select,
        .i32Store 2 0, .localGet 7, .localGet 10, .i32Store 2 4] [],
      .localGet 10, .ret] [],
    .i32Const 256, .localGet 0, .i32Add, .localGet 1, .call FuncId.hash_mix, .localSet 6,
    .localGet 0, .localGet 1, .i32Const 0, .i32Const 0, .i32Const 0, .localGet 6,
    .localGet 2, .localGet 3, .call FuncId.expr_intern]⟩ := rfl
  refine ⟨spec_63, _, hEnv63, hDec, rfl, rfl, ?_⟩
  have hMix := hash_mix_call1 hEnv20
  generalize initLocals [a0, a1, a2, a3, a4, a5] = l0
  dsimp only; unfold FuncPost; pwp_vcg
  · exact ⟨_, rfl⟩
  · refine pwp_call1 (args := [_, _]) rfl (hMix _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
    refine pwp_call1 (args := [_, _, 0, 0, 0, _, _, _]) rfl (hIntern _ _ _ _ _ _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  · refine pwp_call1 (args := [_, _]) rfl (hMix _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
    refine pwp_call1 (args := [_, _, 0, 0, 0, _, _, _]) rfl (hIntern _ _ _ _ _ _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
    exact ⟨_, rfl⟩

/-- Real-bytecode `Call1Ok` for `$expr_mk_bvar` (`spec_64`, 24 B). -/
theorem expr_mk_bvar_call1 {env : ModuleEnv}
    (hEnv20 : env FuncId.hash_mix = some spec_20)
    (hEnv63 : env FuncId.expr_mk_unary_cached = some spec_63)
    (hEnv64 : env FuncId.expr_mk_bvar = some spec_64)
    (hIntern : ∀ a0 a1 a2 a3 a4 a5 a6 a7 g m,
      Call1Ok env FuncId.expr_intern [a0, a1, a2, a3, a4, a5, a6, a7] g m (fun _ _ _ => True))
    (i : UInt32) (g : Nat → UInt32) (m : ByteMem) :
    Call1Ok env FuncId.expr_mk_bvar [i] g m (fun _ _ _ => True) := by
  have hDec : Decode.decodeBody spec_64.rawBytes = some ⟨0, [
    .i32Const 0, .localGet 0, .localGet 0, .i32Const 1, .i32Add, .i32Const 0,
    .i32Const 0x35201000, .i32Const 256, .call FuncId.expr_mk_unary_cached]⟩ := rfl
  refine ⟨spec_64, _, hEnv64, hDec, rfl, rfl, ?_⟩
  have hU := expr_mk_unary_cached_call1 hEnv20 hEnv63 hIntern
  generalize initLocals [i] = l0
  dsimp only; unfold FuncPost; pwp_vcg
  refine pwp_call1 (args := [0, _, _, 0, 0x35201000, 256]) rfl (hU _ _ _ _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
  exact ⟨_, rfl⟩

/-- Real-bytecode `Call1Ok` for `$expr_mk_fvar` (`spec_65`, 21 B). -/
theorem expr_mk_fvar_call1 {env : ModuleEnv}
    (hEnv20 : env FuncId.hash_mix = some spec_20)
    (hEnv63 : env FuncId.expr_mk_unary_cached = some spec_63)
    (hEnv65 : env FuncId.expr_mk_fvar = some spec_65)
    (hIntern : ∀ a0 a1 a2 a3 a4 a5 a6 a7 g m,
      Call1Ok env FuncId.expr_intern [a0, a1, a2, a3, a4, a5, a6, a7] g m (fun _ _ _ => True))
    (id : UInt32) (g : Nat → UInt32) (m : ByteMem) :
    Call1Ok env FuncId.expr_mk_fvar [id] g m (fun _ _ _ => True) := by
  have hDec : Decode.decodeBody spec_65.rawBytes = some ⟨0, [
    .i32Const 1, .localGet 0, .i32Const 0, .i32Const 1,
    .i32Const 0x35200000, .i32Const 512, .call FuncId.expr_mk_unary_cached]⟩ := rfl
  refine ⟨spec_65, _, hEnv65, hDec, rfl, rfl, ?_⟩
  have hU := expr_mk_unary_cached_call1 hEnv20 hEnv63 hIntern
  generalize initLocals [id] = l0
  dsimp only; unfold FuncPost; pwp_vcg
  refine pwp_call1 (args := [1, _, 0, 1, 0x35200000, 512]) rfl (hU _ _ _ _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
  exact ⟨_, rfl⟩

/-- Real-bytecode `Call1Ok` for `$expr_mk_sort` (`spec_66`, 31 B). -/
theorem expr_mk_sort_call1 {env : ModuleEnv}
    (hEnv20 : env FuncId.hash_mix = some spec_20)
    (hEnv63 : env FuncId.expr_mk_unary_cached = some spec_63)
    (hEnv66 : env FuncId.expr_mk_sort = some spec_66)
    (hIntern : ∀ a0 a1 a2 a3 a4 a5 a6 a7 g m,
      Call1Ok env FuncId.expr_intern [a0, a1, a2, a3, a4, a5, a6, a7] g m (fun _ _ _ => True))
    (l : UInt32) (g : Nat → UInt32) (m : ByteMem) :
    Call1Ok env FuncId.expr_mk_sort [l] g m (fun _ _ _ => True) := by
  have hDec : Decode.decodeBody spec_66.rawBytes = some ⟨0, [
    .i32Const 2, .localGet 0, .i32Const 0, .localGet 0, .i32Load8U 0 926941184,
    .i32Const 1, .i32Shl, .i32Const 0x35201800, .i32Const 256, .call FuncId.expr_mk_unary_cached]⟩ := rfl
  refine ⟨spec_66, _, hEnv66, hDec, rfl, rfl, ?_⟩
  have hU := expr_mk_unary_cached_call1 hEnv20 hEnv63 hIntern
  generalize initLocals [l] = l0
  dsimp only; unfold FuncPost; pwp_vcg
  refine pwp_call1 (args := [2, _, 0, _, 0x35201800, 256]) rfl (hU _ _ _ _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
  exact ⟨_, rfl⟩

set_option maxRecDepth 4096 in
/-- Real-bytecode `Call1Ok` for `$expr_mk_const` (`spec_67`, 249 B). -/
theorem expr_mk_const_call1 {env : ModuleEnv}
    (hEnv20 : env FuncId.hash_mix = some spec_20)
    (hEnv67 : env FuncId.expr_mk_const = some spec_67)
    (hIntern : ∀ a0 a1 a2 a3 a4 a5 a6 a7 g m,
      Call1Ok env FuncId.expr_intern [a0, a1, a2, a3, a4, a5, a6, a7] g m (fun _ _ _ => True))
    (nm ls len : UInt32) (g : Nat → UInt32) (m : ByteMem) :
    Call1Ok env FuncId.expr_mk_const [nm, ls, len] g m (fun _ _ _ => True) := by
  have hDec : Decode.decodeBody spec_67.rawBytes = some ⟨8, [
    .localGet 2, .i32Eqz,
    .ifElse .empty [
      .i32Const 0x35210000, .localGet 0, .i32Const 0x9e3779b1, .i32Mul, .i32Const 8191, .i32And,
      .i32Const 4, .i32Shl, .i32Add, .localSet 7,
      .globalGet 14, .i32Const 1, .i32Shl, .localSet 8,
      .localGet 7, .i32Load 2 0, .localGet 0, .i32Eq,
      .ifElse .empty [
        .localGet 7, .i32Load 2 8, .localSet 9,
        .localGet 9, .i32Const 1, .i32Eq, .localGet 9, .localGet 8, .i32Eq, .i32Or,
        .ifElse .empty [.localGet 7, .i32Load 2 4, .ret] []] [],
      .i32Const 259, .localGet 0, .call FuncId.hash_mix, .localSet 3,
      .localGet 3, .i32Const 0, .call FuncId.hash_mix, .localSet 3,
      .i32Const 3, .localGet 0, .i32Const 0, .i32Const 0, .i32Const 0, .localGet 3,
      .i32Const 0, .i32Const 0, .call FuncId.expr_intern, .localSet 10,
      .localGet 10, .ifElse .empty [
        .localGet 7, .localGet 0, .i32Store 2 0, .localGet 7, .localGet 10, .i32Store 2 4,
        .localGet 7, .i32Const 1, .localGet 8, .localGet 10, .globalGet 13, .i32LtU, .select,
        .i32Store 2 8] [],
      .localGet 10, .ret] [],
    .i32Const 259, .localGet 0, .call FuncId.hash_mix, .localSet 3,
    .localGet 3, .localGet 2, .call FuncId.hash_mix, .localSet 3,
    .block .empty [.loop .empty [
      .localGet 4, .localGet 2, .i32GeU, .brIf 1,
      .localGet 1, .localGet 4, .i32Const 2, .i32Shl, .i32Add, .i32Load 2 0, .localSet 5,
      .localGet 6, .localGet 5, .i32Load8U 0 926941184, .i32Or, .localSet 6,
      .localGet 3, .localGet 5, .call FuncId.hash_mix, .localSet 3,
      .localGet 4, .i32Const 1, .i32Add, .localSet 4, .br 0]],
    .i32Const 3, .localGet 0, .localGet 1, .localGet 2, .i32Const 0, .localGet 3,
    .i32Const 0, .localGet 6, .i32Const 1, .i32Shl, .call FuncId.expr_intern]⟩ := rfl
  refine ⟨spec_67, _, hEnv67, hDec, rfl, rfl, ?_⟩
  have hMix := hash_mix_call1 hEnv20
  generalize initLocals [nm, ls, len] = l0
  dsimp only; unfold FuncPost; pwp_vcg
  · exact ⟨_, rfl⟩
  · refine pwp_call1 (args := [259, _]) rfl (hMix _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
    refine pwp_call1 (args := [_, 0]) rfl (hMix _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
    refine pwp_call1 (args := [3, _, 0, 0, 0, _, 0, 0]) rfl (hIntern _ _ _ _ _ _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  · refine pwp_call1 (args := [259, _]) rfl (hMix _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
    refine pwp_call1 (args := [_, 0]) rfl (hMix _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
    refine pwp_call1 (args := [3, _, 0, 0, 0, _, 0, 0]) rfl (hIntern _ _ _ _ _ _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  · refine pwp_call1 (args := [259, _]) rfl (hMix _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
    refine pwp_call1 (args := [_, _]) rfl (hMix _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
    pwp_loop (fun s => s.stack = [])
    · rfl
    · intro s1 hS1; rcases s1 with ⟨l1, g2, m2, stk2⟩; subst hS1; pwp_vcg
      · pwp_vcg
        refine pwp_call1 (args := [3, _, _, _, 0, _, 0, _]) rfl (hIntern _ _ _ _ _ _ _ _ _ _) ?_
        intro _ _ _ _; pwp_vcg; exact ⟨_, rfl⟩
      · refine pwp_call1 (args := [_, _]) rfl (hMix _ _ _ _) ?_; intro _ _ _ _; pwp_vcg

/-- Real-bytecode `Call1Ok` for `$expr_mk_lam` (`spec_72`, 55 B). -/
theorem expr_mk_lam_call1 {env : ModuleEnv}
    (hEnv20 : env FuncId.hash_mix = some spec_20)
    (hEnv72 : env FuncId.expr_mk_lam = some spec_72)
    (hIntern : ∀ a0 a1 a2 a3 a4 a5 a6 a7 g m,
      Call1Ok env FuncId.expr_intern [a0, a1, a2, a3, a4, a5, a6, a7] g m (fun _ _ _ => True))
    (n d b bi : UInt32) (g : Nat → UInt32) (m : ByteMem) :
    Call1Ok env FuncId.expr_mk_lam [n, d, b, bi] g m (fun _ _ _ => True) := by
  have hDec : Decode.decodeBody spec_72.rawBytes = some ⟨1, [
    .i32Const 261, .localGet 0, .call FuncId.hash_mix, .localSet 4,
    .localGet 4, .localGet 1, .call FuncId.hash_mix, .localSet 4,
    .localGet 4, .localGet 2, .call FuncId.hash_mix, .localSet 4,
    .localGet 4, .localGet 3, .call FuncId.hash_mix, .localSet 4,
    .i32Const 5, .localGet 0, .localGet 1, .localGet 2, .localGet 3, .localGet 4,
    .i32Const 0, .i32Const 0, .call FuncId.expr_intern]⟩ := rfl
  refine ⟨spec_72, _, hEnv72, hDec, rfl, rfl, ?_⟩
  have hMix := hash_mix_call1 hEnv20
  generalize initLocals [n, d, b, bi] = l0
  dsimp only; unfold FuncPost; pwp_vcg
  refine pwp_call1 (args := [261, _]) rfl (hMix _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [_, _]) rfl (hMix _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [_, _]) rfl (hMix _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [_, _]) rfl (hMix _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [5, _, _, _, _, _, 0, 0]) rfl (hIntern _ _ _ _ _ _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
  exact ⟨_, rfl⟩

/-- Real-bytecode `Call1Ok` for `$expr_mk_forall` (`spec_73`, 55 B). -/
theorem expr_mk_forall_call1 {env : ModuleEnv}
    (hEnv20 : env FuncId.hash_mix = some spec_20)
    (hEnv73 : env FuncId.expr_mk_forall = some spec_73)
    (hIntern : ∀ a0 a1 a2 a3 a4 a5 a6 a7 g m,
      Call1Ok env FuncId.expr_intern [a0, a1, a2, a3, a4, a5, a6, a7] g m (fun _ _ _ => True))
    (n d b bi : UInt32) (g : Nat → UInt32) (m : ByteMem) :
    Call1Ok env FuncId.expr_mk_forall [n, d, b, bi] g m (fun _ _ _ => True) := by
  have hDec : Decode.decodeBody spec_73.rawBytes = some ⟨1, [
    .i32Const 262, .localGet 0, .call FuncId.hash_mix, .localSet 4,
    .localGet 4, .localGet 1, .call FuncId.hash_mix, .localSet 4,
    .localGet 4, .localGet 2, .call FuncId.hash_mix, .localSet 4,
    .localGet 4, .localGet 3, .call FuncId.hash_mix, .localSet 4,
    .i32Const 6, .localGet 0, .localGet 1, .localGet 2, .localGet 3, .localGet 4,
    .i32Const 0, .i32Const 0, .call FuncId.expr_intern]⟩ := rfl
  refine ⟨spec_73, _, hEnv73, hDec, rfl, rfl, ?_⟩
  have hMix := hash_mix_call1 hEnv20
  generalize initLocals [n, d, b, bi] = l0
  dsimp only; unfold FuncPost; pwp_vcg
  refine pwp_call1 (args := [262, _]) rfl (hMix _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [_, _]) rfl (hMix _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [_, _]) rfl (hMix _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [_, _]) rfl (hMix _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [6, _, _, _, _, _, 0, 0]) rfl (hIntern _ _ _ _ _ _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
  exact ⟨_, rfl⟩

/-- Real-bytecode `Call1Ok` for `$chk_mk_pi` (`spec_255`, 12 B). -/
theorem chk_mk_pi_call1 {env : ModuleEnv}
    (hEnv20 : env FuncId.hash_mix = some spec_20)
    (hEnv73 : env FuncId.expr_mk_forall = some spec_73)
    (hEnv255 : env FuncId.chk_mk_pi = some spec_255)
    (hIntern : ∀ a0 a1 a2 a3 a4 a5 a6 a7 g m,
      Call1Ok env FuncId.expr_intern [a0, a1, a2, a3, a4, a5, a6, a7] g m (fun _ _ _ => True))
    (d b bi : UInt32) (g : Nat → UInt32) (m : ByteMem) :
    Call1Ok env FuncId.chk_mk_pi [d, b, bi] g m (fun _ _ _ => True) := by
  have hDec : Decode.decodeBody spec_255.rawBytes = some ⟨0, [
    .i32Const 0, .localGet 0, .localGet 1, .localGet 2, .call FuncId.expr_mk_forall]⟩ := rfl
  refine ⟨spec_255, _, hEnv255, hDec, rfl, rfl, ?_⟩
  have hF := expr_mk_forall_call1 hEnv20 hEnv73 hIntern
  generalize initLocals [d, b, bi] = l0
  dsimp only; unfold FuncPost; pwp_vcg
  refine pwp_call1 (args := [0, _, _, _]) rfl (hF _ _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
  exact ⟨_, rfl⟩

/-- Real-bytecode `Call1Ok` for `$chk_mk_app2` (`spec_256`, 12 B). -/
theorem chk_mk_app2_call1 {env : ModuleEnv}
    (hEnv256 : env FuncId.chk_mk_app2 = some spec_256)
    (hMkApp : ∀ f a g m, Call1Ok env FuncId.expr_mk_app [f, a] g m (fun _ _ _ => True))
    (f a b : UInt32) (g : Nat → UInt32) (m : ByteMem) :
    Call1Ok env FuncId.chk_mk_app2 [f, a, b] g m (fun _ _ _ => True) := by
  have hDec : Decode.decodeBody spec_256.rawBytes = some ⟨0, [
    .localGet 0, .localGet 1, .call FuncId.expr_mk_app, .localGet 2, .call FuncId.expr_mk_app]⟩ := rfl
  refine ⟨spec_256, _, hEnv256, hDec, rfl, rfl, ?_⟩
  generalize initLocals [f, a, b] = l0
  dsimp only; unfold FuncPost; pwp_vcg
  refine pwp_call1 (args := [_, _]) rfl (hMkApp _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [_, _]) rfl (hMkApp _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
  exact ⟨_, rfl⟩

/-- Real-bytecode `Call1Ok` for `$chk_insert_quot_decl` (`spec_253`, 65 B):
    reduces any postcondition `r ≠ 0 → P` directly to `env_insert`! -/
theorem chk_insert_quot_decl_call1 {env : ModuleEnv} {P : Prop}
    (hEnv4 : env FuncId.set_error = some spec_4)
    (hEnv213 : env FuncId.chk_decl_addr = some spec_213)
    (hEnv216 : env FuncId.chk_decl_alloc = some spec_216)
    (hEnv253 : env FuncId.chk_insert_quot_decl = some spec_253)
    (hEnvIns : ∀ id g m, Call1Ok env FuncId.env_insert [id] g m (fun r _ _ => r ≠ 0 → P))
    (nm lp len ty : UInt32) (g : Nat → UInt32) (m : ByteMem) :
    Call1Ok env FuncId.chk_insert_quot_decl [nm, lp, len, ty] g m (fun r _ _ => r ≠ 0 → P) := by
  have hDec : Decode.decodeBody spec_253.rawBytes = some ⟨2, [
    .call FuncId.chk_decl_alloc, .localSet 4,
    .localGet 4, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
    .localGet 4, .call FuncId.chk_decl_addr, .localSet 5,
    .localGet 5, .i32Const 5, .i32Store 2 0,
    .localGet 5, .localGet 0, .i32Store 2 4,
    .localGet 5, .localGet 1, .i32Store 2 8,
    .localGet 5, .localGet 2, .i32Store 2 12,
    .localGet 5, .localGet 3, .i32Store 2 16,
    .localGet 4, .call FuncId.env_insert]⟩ := rfl
  refine ⟨spec_253, _, hEnv253, hDec, rfl, rfl, ?_⟩
  have hAlloc := chk_decl_alloc_call1 hEnv4 hEnv213 hEnv216
  have hAddr := chk_decl_addr_call1 hEnv213
  generalize initLocals [nm, lp, len, ty] = l0
  dsimp only; unfold FuncPost; pwp_vcg
  refine pwp_call1 (args := []) rfl (hAlloc _ _) ?_; intro _ _ _ _; pwp_vcg
  · exact ⟨0, rfl, fun h => absurd rfl h⟩
  · refine pwp_call1 (args := [_]) rfl (hAddr _ _ _) ?_; intro _ _ _ _; pwp_vcg
    refine pwp_call1 (args := [_]) rfl (hEnvIns _ _ _) ?_; intro r _ _ hP; pwp_vcg
    exact ⟨r, rfl, hP⟩

end Proofs.E4InductQuot
