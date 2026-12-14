import Kernel
import Spec.TypeTheory
import Wasm.Hoare
import Wasm.VCG
import Generated.AllKernelBytes
import Proofs.E4InductQuot.MutualPhaseAB

/-!
  `Proofs.E4InductQuot.MutualCalleesCore` — Direct Real-Bytecode `PWP` Discharges for
  Core Leaf/Allocator Callees & `$chk_lparams_unique` (`spec_218`, 102 B) in `MutualFullContracts`:
  - `$set_error` (`spec_4`, 36 B), `$bump_cache_epoch` (`spec_11`, 16 B, preserving `g 15`)
  - `$chk_expr_tag/a/b/c` (`spec_206..209`, 16 B each)
  - `$chk_decl_addr` (`spec_213`, 14 B), `$chk_name_hash` (`spec_214`, 32 B)
  - `$chk_spb_push` (`spec_215`, 47 B), `$chk_decl_alloc` (`spec_216`, 69 B)
  - **`$chk_lparams_unique` (`spec_218`, 102 B)** → proves `r ≠ 0 → (readLparams m lpOff lpLen).Nodup`!
-/

namespace Proofs.E4InductQuot

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated.All Generated.Vertical

/-- Real-bytecode `Call0Ok` for `$set_error` (`spec_4`, 36 B). -/
theorem set_error_call0 {env : ModuleEnv}
    (hEnv : env FuncId.set_error = some spec_4) (code a b : UInt32) (g : Nat → UInt32) (m : ByteMem) :
    Call0Ok env FuncId.set_error [code, a, b] g m (fun _ _ => True) := by
  have hDec : Decode.decodeBody spec_4.rawBytes = some ⟨0, [
    .i32Const 0, .i32Load 2 0, .i32Eqz, .localGet 0, .i32Eqz, .i32Or,
    .ifElse .empty [.i32Const 0, .localGet 0, .i32Store 2 0, .i32Const 4, .localGet 1,
      .i32Store 2 0, .i32Const 8, .localGet 2, .i32Store 2 0] []]⟩ := rfl
  refine ⟨spec_4, _, hEnv, hDec, rfl, rfl, ?_⟩
  unfold FuncPost; pwp_vcg

/-- Real-bytecode `Call0Ok` for `$bump_cache_epoch` (`spec_11`, 16 B), preserving `g 15`. -/
theorem bump_cache_epoch_call0 {env : ModuleEnv}
    (hEnv : env FuncId.bump_cache_epoch = some spec_11) (g : Nat → UInt32) (m : ByteMem) :
    Call0Ok env FuncId.bump_cache_epoch [] g m (fun g' _ => g' 15 = g 15) := by
  have hDec : Decode.decodeBody spec_11.rawBytes = some ⟨0, [
    .globalGet 11, .i32Const 1, .i32Add, .globalSet 11,
    .globalGet 12, .i32Const 1, .i32Add, .globalSet 12]⟩ := rfl
  refine ⟨spec_11, _, hEnv, hDec, rfl, rfl, ?_⟩
  unfold FuncPost; pwp_vcg

/-- Real-bytecode `Call1Ok` for `$chk_expr_tag` (`spec_206`, 16 B). -/
theorem chk_expr_tag_call1 {env : ModuleEnv}
    (hEnv : env FuncId.chk_expr_tag = some spec_206) (e : UInt32) (g : Nat → UInt32) (m : ByteMem) :
    Call1Ok env FuncId.chk_expr_tag [e] g m (fun _ _ _ => True) := by
  have hDec : Decode.decodeBody spec_206.rawBytes = some ⟨0, [
    .i32Const 0x6800000, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]⟩ := rfl
  refine ⟨spec_206, _, hEnv, hDec, rfl, rfl, ?_⟩
  unfold FuncPost; pwp_vcg; exact ⟨_, rfl⟩

/-- Real-bytecode `Call1Ok` for `$chk_expr_a` (`spec_207`, 16 B). -/
theorem chk_expr_a_call1 {env : ModuleEnv}
    (hEnv : env FuncId.chk_expr_a = some spec_207) (e : UInt32) (g : Nat → UInt32) (m : ByteMem) :
    Call1Ok env FuncId.chk_expr_a [e] g m (fun _ _ _ => True) := by
  have hDec : Decode.decodeBody spec_207.rawBytes = some ⟨0, [
    .i32Const 0x6800004, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]⟩ := rfl
  refine ⟨spec_207, _, hEnv, hDec, rfl, rfl, ?_⟩
  unfold FuncPost; pwp_vcg; exact ⟨_, rfl⟩

/-- Real-bytecode `Call1Ok` for `$chk_expr_b` (`spec_208`, 16 B). -/
theorem chk_expr_b_call1 {env : ModuleEnv}
    (hEnv : env FuncId.chk_expr_b = some spec_208) (e : UInt32) (g : Nat → UInt32) (m : ByteMem) :
    Call1Ok env FuncId.chk_expr_b [e] g m (fun _ _ _ => True) := by
  have hDec : Decode.decodeBody spec_208.rawBytes = some ⟨0, [
    .i32Const 0x6800008, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]⟩ := rfl
  refine ⟨spec_208, _, hEnv, hDec, rfl, rfl, ?_⟩
  unfold FuncPost; pwp_vcg; exact ⟨_, rfl⟩

/-- Real-bytecode `Call1Ok` for `$chk_expr_c` (`spec_209`, 16 B). -/
theorem chk_expr_c_call1 {env : ModuleEnv}
    (hEnv : env FuncId.chk_expr_c = some spec_209) (e : UInt32) (g : Nat → UInt32) (m : ByteMem) :
    Call1Ok env FuncId.chk_expr_c [e] g m (fun _ _ _ => True) := by
  have hDec : Decode.decodeBody spec_209.rawBytes = some ⟨0, [
    .i32Const 0x680000C, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]⟩ := rfl
  refine ⟨spec_209, _, hEnv, hDec, rfl, rfl, ?_⟩
  unfold FuncPost; pwp_vcg; exact ⟨_, rfl⟩

/-- Real-bytecode `Call1Ok` for `$chk_decl_addr` (`spec_213`, 14 B). -/
theorem chk_decl_addr_call1 {env : ModuleEnv}
    (hEnv : env FuncId.chk_decl_addr = some spec_213) (id : UInt32) (g : Nat → UInt32) (m : ByteMem) :
    Call1Ok env FuncId.chk_decl_addr [id] g m (fun _ _ _ => True) := by
  have hDec : Decode.decodeBody spec_213.rawBytes = some ⟨0, [
    .i32Const 0x32800000, .localGet 0, .i32Const 6, .i32Shl, .i32Add]⟩ := rfl
  refine ⟨spec_213, _, hEnv, hDec, rfl, rfl, ?_⟩
  unfold FuncPost; pwp_vcg; exact ⟨_, rfl⟩

/-- Real-bytecode `Call1Ok` for `$chk_name_hash` (`spec_214`, 32 B). -/
theorem chk_name_hash_call1 {env : ModuleEnv}
    (hEnv : env FuncId.chk_name_hash = some spec_214) (nm : UInt32) (g : Nat → UInt32) (m : ByteMem) :
    Call1Ok env FuncId.chk_name_hash [nm] g m (fun _ _ _ => True) := by
  have hDec : Decode.decodeBody spec_214.rawBytes = some ⟨1, [
    .i32Const 0x200000C, .localGet 0, .i32Const 4, .i32Shl, .i32Add, .i32Load 2 0,
    .localSet 1, .localGet 1, .localGet 0, .i32Xor, .i32Const 0x9E3779B1, .i32Mul]⟩ := rfl
  refine ⟨spec_214, _, hEnv, hDec, rfl, rfl, ?_⟩
  unfold FuncPost; pwp_vcg; exact ⟨_, rfl⟩

/-- Real-bytecode `Call1Ok` for `$chk_spb_push` (`spec_215`, 47 B). -/
theorem chk_spb_push_call1 {env : ModuleEnv}
    (hEnv4 : env FuncId.set_error = some spec_4)
    (hEnv215 : env FuncId.chk_spb_push = some spec_215)
    (v : UInt32) (g : Nat → UInt32) (m : ByteMem) :
    Call1Ok env FuncId.chk_spb_push [v] g m (fun _ _ _ => True) := by
  have hDec : Decode.decodeBody spec_215.rawBytes = some ⟨1, [
    .globalGet 10, .localSet 1, .localGet 1, .i32Const 0x3BFFFFF0, .i32GeU,
    .ifElse .empty [.i32Const 13, .localGet 1, .i32Const 0, .call FuncId.set_error, .i32Const 0, .ret] [],
    .localGet 1, .localGet 0, .i32Store 2 0, .localGet 1, .i32Const 4, .i32Add, .globalSet 10, .i32Const 1]⟩ := rfl
  refine ⟨spec_215, _, hEnv215, hDec, rfl, rfl, ?_⟩
  have hErr := set_error_call0 hEnv4
  dsimp only; unfold FuncPost
  pwp_step; pwp_step; pwp_step; pwp_step; pwp_step; pwp_step
  · pwp_step; pwp_step; pwp_step
    refine pwp_call0 (args := [13, g 10, 0]) rfl (hErr _ _ _ _ _) ?_
    intro _ _ _; pwp_step; pwp_step; exact ⟨Or.inr trivial, 0, rfl, trivial⟩
  · pwp_step; pwp_step; pwp_step; pwp_step; pwp_step; pwp_step; pwp_step; pwp_step; pwp_step; pwp_step
    exact ⟨Or.inl rfl, 1, rfl, trivial⟩

/-- Real-bytecode `Call1Ok` for `$chk_decl_alloc` (`spec_216`, 69 B). -/
theorem chk_decl_alloc_call1 {env : ModuleEnv}
    (hEnv4 : env FuncId.set_error = some spec_4)
    (hEnv213 : env FuncId.chk_decl_addr = some spec_213)
    (hEnv216 : env FuncId.chk_decl_alloc = some spec_216)
    (g : Nat → UInt32) (m : ByteMem) :
    Call1Ok env FuncId.chk_decl_alloc [] g m (fun _ _ _ => True) := by
  have hDec : Decode.decodeBody spec_216.rawBytes = some ⟨2, [
    .globalGet 5, .localSet 0, .localGet 0, .i32Const 1, .i32Eq,
    .ifElse .empty [.i32Const 65535, .globalSet 40] [],
    .localGet 0, .i32Const 0x7FFFF, .i32GeU,
    .ifElse .empty [.i32Const 1, .localGet 0, .i32Const 0, .call FuncId.set_error, .i32Const 0, .ret] [],
    .localGet 0, .i32Const 1, .i32Add, .globalSet 5, .localGet 0, .call FuncId.chk_decl_addr,
    .localSet 1, .localGet 1, .i32Const 0, .i32Const 64, .memoryFill, .localGet 0]⟩ := rfl
  refine ⟨spec_216, _, hEnv216, hDec, rfl, rfl, ?_⟩
  have hErr := set_error_call0 hEnv4
  have hAddr := chk_decl_addr_call1 hEnv213
  dsimp only; unfold FuncPost
  pwp_step; pwp_step; pwp_step; pwp_step; pwp_step; pwp_step
  · pwp_step; pwp_step; pwp_step; pwp_step; pwp_step; pwp_step; pwp_step
    · pwp_step; pwp_step; pwp_step
      refine pwp_call0 (args := [1, g 5, 0]) rfl (hErr _ _ _ _ _) ?_
      intro _ _ _; pwp_step; pwp_step; exact ⟨Or.inr trivial, 0, rfl, trivial⟩
    · pwp_step; pwp_step; pwp_step; pwp_step; pwp_step; pwp_step
      refine pwp_call1 (args := [g 5]) rfl (hAddr _ _ _) ?_
      intro _ _ _ _; pwp_step; pwp_step; pwp_step; pwp_step; pwp_step; pwp_step; pwp_step
      exact ⟨Or.inl rfl, _, rfl, trivial⟩
  · pwp_step; pwp_step; pwp_step; pwp_step; pwp_step
    · pwp_step; pwp_step; pwp_step
      refine pwp_call0 (args := [1, g 5, 0]) rfl (hErr _ _ _ _ _) ?_
      intro _ _ _; pwp_step; pwp_step; exact ⟨Or.inr trivial, 0, rfl, trivial⟩
    · pwp_step; pwp_step; pwp_step; pwp_step; pwp_step; pwp_step
      refine pwp_call1 (args := [g 5]) rfl (hAddr _ _ _) ?_
      intro _ _ _ _; pwp_step; pwp_step; pwp_step; pwp_step; pwp_step; pwp_step; pwp_step
      exact ⟨Or.inl rfl, _, rfl, trivial⟩

-- =============================================================================
-- `$chk_lparams_unique` (`spec_218`, 102 B) → Discharges `hLparamsUnique`!
-- =============================================================================

/-- Level parameter list read from Wasm memory at `lpOff[0..lpLen)`. -/
def readLparams (m : ByteMem) (lpOff lpLen : UInt32) : List VName :=
  (List.range lpLen.toNat).map (fun i =>
    m.read32 (lpOff + (UInt32.ofNat i <<< (2 &&& 31))))

/-- **Real-Bytecode `PWP` Soundness of `$chk_lparams_unique` (`spec_218`, 102 B)**:
    Proves directly against `spec_218.rawBytes` that whenever `$chk_lparams_unique(lpOff, lpLen)`
    returns `r ≠ 0`, `readLparams m lpOff lpLen` has NO duplicates (`Nodup`)!
    Discharges `hLparamsUnique` in `MutualFullContracts`. -/
theorem chk_lparams_unique_call1 {env : ModuleEnv}
    (hEnv4 : env FuncId.set_error = some spec_4)
    (hEnv218 : env FuncId.chk_lparams_unique = some spec_218)
    (lpOff lpLen : UInt32) (g : Nat → UInt32) (m : ByteMem) :
    Call1Ok env FuncId.chk_lparams_unique [lpOff, lpLen] g m
      (fun r _ _ => r ≠ 0 → (readLparams m lpOff lpLen).Nodup) := by
  have hDec : Decode.decodeBody spec_218.rawBytes = some ⟨3, [
    .i32Const 0, .localSet 2,
    .block .empty [.loop .empty [
      .localGet 2, .localGet 1, .i32GeU, .brIf 1,
      .localGet 0, .localGet 2, .i32Const 2, .i32Shl, .i32Add, .i32Load 2 0, .localSet 4,
      .localGet 2, .i32Const 1, .i32Add, .localSet 3,
      .block .empty [.loop .empty [
        .localGet 3, .localGet 1, .i32GeU, .brIf 1,
        .localGet 4, .localGet 0, .localGet 3, .i32Const 2, .i32Shl, .i32Add, .i32Load 2 0, .i32Eq,
        .ifElse .empty [.i32Const 6, .localGet 4, .localGet 3, .call FuncId.set_error, .i32Const 0, .ret] [],
        .localGet 3, .i32Const 1, .i32Add, .localSet 3, .br 0]],
      .localGet 2, .i32Const 1, .i32Add, .localSet 2, .br 0]],
    .i32Const 1]⟩ := rfl
  refine ⟨spec_218, _, hEnv218, hDec, rfl, rfl, ?_⟩
  let rd : Nat → UInt32 := fun idx => m.read32 (lpOff + (UInt32.ofNat idx <<< (2 &&& 31)))
  let OuterInv : ByteState → Prop := fun s =>
    s.stack = [] ∧ s.mem = m ∧ s.locals 0 = lpOff ∧ s.locals 1 = lpLen ∧
    ∀ i j, i < (s.locals 2).toNat → i < j → j < lpLen.toNat → rd i ≠ rd j
  unfold FuncPost; pwp_vcg
  pwp_loop OuterInv
  · exact ⟨rfl, rfl, rfl, rfl, fun i _ hi => by simp only [setAt_self, UInt32.toNat_zero] at hi; omega⟩
  · intro s ⟨hS, hM, hL0, hL1, hPrev⟩
    rcases s with ⟨l, g1, m1, stk⟩; dsimp only at hS hM hL0 hL1 hPrev; subst hS; subst hM
    pwp_vcg
    · rename_i hge
      have hgeN : lpLen.toNat ≤ (l 2).toNat := by rw [← hL1]; exact of_decide_eq_true hge
      pwp_vcg
      refine ⟨1, rfl, fun _ => ?_⟩
      unfold readLparams
      rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [List.length_map, List.length_range] at hi hj
      simp only [List.getElem_map, List.getElem_range]
      exact hPrev i j (by omega) hij hj
    · rename_i hlt _hb
      have hltN : (l 2).toNat < lpLen.toNat := by
        rw [← hL1]; exact Nat.lt_of_not_le (of_decide_eq_false hlt)
      have hNoWrap2 : (l 2).toNat + 1 < 2 ^ 32 := by have := lpLen.toNat_lt; omega
      have hSucc2 : (l 2 + 1).toNat = (l 2).toNat + 1 := by
        rw [UInt32.toNat_add]; exact Nat.mod_eq_of_lt hNoWrap2
      let InnerInv : ByteState → Prop := fun s =>
        s.stack = [] ∧ s.mem = m1 ∧ s.locals 0 = lpOff ∧ s.locals 1 = lpLen ∧
        s.locals 2 = l 2 ∧ s.locals 4 = rd (l 2).toNat ∧
        ∀ j, (l 2).toNat < j → j < (s.locals 3).toNat → rd (l 2).toNat ≠ rd j
      pwp_loop InnerInv
      · refine ⟨rfl, rfl, by simp [setAt, hL0], by simp [setAt, hL1], by simp [setAt], ?_, ?_⟩
        · simp [setAt, rd, hL0, UInt32.ofNat_toNat]
        · intro j hj1 hj2; simp only [setAt_self, hSucc2] at hj2; omega
      · intro sI ⟨hSI, hMI, hI0, hI1, hI2, hI4, hIPrev⟩
        rcases sI with ⟨lI, gI, mI, stkI⟩
        dsimp only at hSI hMI hI0 hI1 hI2 hI4 hIPrev; subst hSI; subst hMI
        pwp_vcg
        · rename_i hgeI
          have hgeIN : lpLen.toNat ≤ (lI 3).toNat := by rw [← hI1]; exact of_decide_eq_true hgeI
          pwp_vcg
          refine ⟨rfl, rfl, by simp [setAt, hI0], by simp [setAt, hI1], fun i j hi hij hj => ?_⟩
          simp only [setAt_self, hI2, hSucc2] at hi
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlti | rfl
          · exact hPrev i j hlti hij hj
          · exact hIPrev j hij (by omega)
        · refine pwp_call0 (args := [6, _, _]) rfl (set_error_call0 hEnv4 _ _ _ _ _) ?_
          intro _ _ _; pwp_vcg; exact ⟨0, rfl, fun h => absurd rfl h⟩
        · rename_i hltI _hbI hneI
          have hltIN : (lI 3).toNat < lpLen.toNat := by
            rw [← hI1]; exact Nat.lt_of_not_le (of_decide_eq_false hltI)
          have hNoWrap3 : (lI 3).toNat + 1 < 2 ^ 32 := by have := lpLen.toNat_lt; omega
          have hSucc3 : (lI 3 + 1).toNat = (lI 3).toNat + 1 := by
            rw [UInt32.toNat_add]; exact Nat.mod_eq_of_lt hNoWrap3
          have hneVal : rd (l 2).toNat ≠ rd (lI 3).toNat := by
            intro heq
            simp only [hI4, hI0, rd, UInt32.ofNat_toNat] at heq hneI
            rw [heq] at hneI
            simp only [beq_self_eq_true] at hneI
            exact absurd hneI (by decide)
          refine ⟨rfl, rfl, by simp [setAt, hI0], by simp [setAt, hI1], by simp [setAt, hI2],
            by simp [setAt, hI4], fun j hj1 hj2 => ?_⟩
          simp only [setAt_self, hSucc3] at hj2
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj2) with hltj | rfl
          · exact hIPrev j hj1 hltj
          · exact hneVal

end Proofs.E4InductQuot
