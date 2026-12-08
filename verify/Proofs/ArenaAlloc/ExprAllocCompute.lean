import Proofs.ArenaAlloc.ExprExtend
import Proofs.ArenaAlloc.ExprHelpers

namespace Proofs.ArenaAlloc

open Wasm Kernel Spec Generated.Vertical Proofs.ByteSteps Proofs.VerticalCore Proofs.VerticalMid
open Wasm.Hoare Wasm.VCG Generated.All

/-- Phase 1 of `$expr_alloc_node`: compute `(lbr, fmax, has_lp)` into locals `(6, 16, 17)` (zero writes). -/
def exprAllocComputeInstrs : List Instr :=
  [.localGet 0, .i32Const 1, .i32Eq,
   .ifElse .empty [
     .localGet 1, .i32Const 1, .i32Shl, .i32Const 1, .i32Or, .localSet 16,
     .i32Const 0, .localSet 17
   ] [
     .i32Const 0, .localSet 16,
     .localGet 7, .i32Const 1, .i32ShrU, .i32Const 1, .i32And, .localSet 17
   ],
   .localGet 0, .i32Const 4, .i32Eq,
   .ifElse .empty [
     .localGet 1, .i32Const 5, .i32Shl, .localSet 11,
     .localGet 2, .i32Const 5, .i32Shl, .localSet 12,
     .localGet 11, .i32Load 2 0x06800018, .localSet 14,
     .localGet 12, .i32Load 2 0x06800018, .localSet 15,
     .localGet 14, .localGet 15, .localGet 14, .localGet 15, .i32GeU, .select, .localSet 6,
     .localGet 11, .i32Load 2 0x0680001C, .localSet 14,
     .localGet 12, .i32Load 2 0x0680001C, .localSet 15,
     .localGet 14, .localGet 15, .localGet 14, .localGet 15, .i32GeU, .select, .localSet 16,
     .localGet 1, .call FuncId.expr_get_has_lp, .localGet 2, .call FuncId.expr_get_has_lp, .i32Or, .localSet 17
   ] [
     .localGet 0, .i32Const 5, .i32Eq, .localGet 0, .i32Const 6, .i32Eq, .i32Or,
     .ifElse .empty [
       .localGet 2, .i32Const 5, .i32Shl, .localSet 11,
       .localGet 3, .i32Const 5, .i32Shl, .localSet 12,
       .localGet 12, .i32Load 2 0x06800018, .localSet 15,
       .localGet 15, .ifElse .empty [.localGet 15, .i32Const 1, .i32Sub, .localSet 15] [],
       .localGet 11, .i32Load 2 0x06800018, .localSet 14,
       .localGet 14, .localGet 15, .localGet 14, .localGet 15, .i32GeU, .select, .localSet 6,
       .localGet 11, .i32Load 2 0x0680001C, .localSet 14,
       .localGet 12, .i32Load 2 0x0680001C, .localSet 15,
       .localGet 14, .localGet 15, .localGet 14, .localGet 15, .i32GeU, .select, .localSet 16,
       .localGet 2, .call FuncId.expr_get_has_lp, .localGet 3, .call FuncId.expr_get_has_lp, .i32Or, .localSet 17
     ] [
       .localGet 0, .i32Const 7, .i32Eq,
       .ifElse .empty [
         .localGet 2, .i32Const 5, .i32Shl, .localSet 11,
         .localGet 3, .i32Const 5, .i32Shl, .localSet 12,
         .localGet 4, .i32Const 5, .i32Shl, .localSet 13,
         .localGet 13, .i32Load 2 0x06800018, .localSet 15,
         .localGet 15, .ifElse .empty [.localGet 15, .i32Const 1, .i32Sub, .localSet 15] [],
         .localGet 11, .i32Load 2 0x06800018, .localGet 12, .i32Load 2 0x06800018, .call fid_u32_max, .localSet 14,
         .localGet 14, .localGet 15, .localGet 14, .localGet 15, .i32GeU, .select, .localSet 6,
         .localGet 11, .i32Load 2 0x0680001C, .localGet 12, .i32Load 2 0x0680001C, .call fid_u32_max,
         .localGet 13, .i32Load 2 0x0680001C, .call fid_u32_max, .localSet 16,
         .localGet 2, .call FuncId.expr_get_has_lp, .localGet 3, .call FuncId.expr_get_has_lp, .i32Or,
         .localGet 4, .call FuncId.expr_get_has_lp, .i32Or, .localSet 17
       ] [
         .localGet 0, .i32Const 10, .i32Eq,
         .ifElse .empty [
           .localGet 3, .i32Const 5, .i32Shl, .localSet 11,
           .localGet 11, .i32Load 2 0x06800018, .localSet 6,
           .localGet 11, .i32Load 2 0x0680001C, .localSet 16,
           .localGet 3, .call FuncId.expr_get_has_lp, .localSet 17
         ] [
           .localGet 0, .i32Const 11, .i32Eq,
           .ifElse .empty [
             .localGet 1, .i32Const 5, .i32Shl, .localSet 11,
             .localGet 11, .i32Load 2 0x06800018, .localSet 6,
             .localGet 11, .i32Load 2 0x0680001C, .localSet 16,
             .localGet 1, .call FuncId.expr_get_has_lp, .localSet 17
           ] []
         ]
       ]
     ]
   ]]

/-- Phase 2 of `$expr_alloc_node`: LitNat bignum copy (skipped when `tag ≠ 8`). -/
def exprAllocLitNatInstrs : List Instr :=
  [.localGet 0, .i32Const 8, .i32Eq,
   .ifElse .empty [
     .localGet 3,
     .ifElse .empty [
       .localGet 1, .i32Const 0x5C000000, .i32LtU,
       .localGet 1, .i32Const 0x62000000, .i32GeU, .i32Or,
       .ifElse .empty [
         .localGet 3, .call fid_aux_alloc, .localSet 10,
         .localGet 10, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
         .localGet 10, .localGet 1, .localGet 3, .i32Const 2, .i32Shl, .memoryCopy,
         .localGet 10, .localSet 1
       ] []
     ] []
   ] []]

/-- Phase 3 of `$expr_alloc_node`: bump `g 3`, write 8-word node at `exprAddr id`, call `$expr_set_has_lp`, return `id`. -/
def exprAllocWriteInstrs : List Instr :=
  [.i32Const 20, .i32Const 20, .i32Load 2 0, .i32Const 1, .i32Add, .i32Store 2 0,
   .globalGet 3, .localSet 8,
   .localGet 8, .i32Const 0x015FFFF0, .i32Eq,
   .ifElse .empty [.i32Const 0x02140000, .localSet 8] [
     .localGet 8, .i32Const 0x026BFFF0, .i32Eq,
     .ifElse .empty [.i32Const 0x02E00000, .localSet 8] [
       .localGet 8, .i32Const 0x03CBFFF0, .i32GeU,
       .ifElse .empty [.i32Const 1, .localGet 8, .i32Const 4, .call FuncId.set_error, .i32Const 0, .ret] []
     ]
   ],
   .localGet 8, .i32Const 1, .i32Add, .globalSet 3,
   .localGet 8, .i32Const 5, .i32Shl, .localSet 9,
   .localGet 9, .localGet 0, .i32Store 2 0x06800000,
   .localGet 9, .localGet 1, .i32Store 2 0x06800004,
   .localGet 9, .localGet 2, .i32Store 2 0x06800008,
   .localGet 9, .localGet 3, .i32Store 2 0x0680000C,
   .localGet 9, .localGet 4, .i32Store 2 0x06800010,
   .localGet 9, .localGet 5, .i32Store 2 0x06800014,
   .localGet 9, .localGet 6, .i32Store 2 0x06800018,
   .localGet 9, .localGet 16, .i32Store 2 0x0680001C,
   .localGet 8, .localGet 17, .call fid_expr_set_has_lp,
   .localGet 8]

def exprAllocNodeInstrs : List Instr :=
  exprAllocComputeInstrs ++ exprAllocLitNatInstrs ++ exprAllocWriteInstrs

set_option maxRecDepth 4096 in
theorem decode_spec_52 :
    Decode.decodeBody spec_52.rawBytes = some ⟨10, exprAllocNodeInstrs⟩ := rfl

/-- Canonical `fmax` word invariant: either `0` (no FVar) or odd `(max_fvar << 1) | 1`. -/
def FmaxBitInv (m : ByteMem) (e : UInt32) : Prop :=
  let fm := m.read32 (exprAddr e + 28)
  fm = 0 ∨ (fm &&& 1) = 1

private theorem fmax_select_inv {x y : UInt32}
    (hx : x = 0 ∨ (x &&& 1) = 1) (hy : y = 0 ∨ (y &&& 1) = 1) :
    let z := if y ≤ x then x else y
    (z = 0 ∨ (z &&& 1) = 1) ∧ (((z &&& 1) != 0) = (((x &&& 1) != 0) || ((y &&& 1) != 0))) := by
  dsimp only
  have hodd_pos : ∀ u : UInt32, (u &&& 1) = 1 → u.toNat ≥ 1 := fun u hu =>
    Classical.byContradiction fun h0 => by
      have : u = 0 := UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by change u.toNat = 0; omega))
      subst this; simp at hu
  rcases hx with rfl | hx1 <;> rcases hy with rfl | hy1
  · simp
  · have hypos := hodd_pos y hy1
    have hnot : ¬ (y ≤ (0 : UInt32)) := by
      rw [UInt32.le_iff_toNat_le]; change ¬ (y.toNat ≤ 0); omega
    simp [hnot, hy1]
  · have hxpos := hodd_pos x hx1
    have hle : (0 : UInt32) ≤ x := by rw [UInt32.le_iff_toNat_le]; change 0 ≤ x.toNat; omega
    simp [hle, hx1]
  · split <;> simp [hx1, hy1]

private theorem u32_select_max_toNat (x y : UInt32) :
    (if y ≤ x then x else y).toNat = Nat.max x.toNat y.toNat := by
  by_cases h : y ≤ x
  · have h' : y.toNat ≤ x.toNat := UInt32.le_iff_toNat_le.mp h
    simp [h, Nat.max_eq_left h']
  · have h' : x.toNat ≤ y.toNat := by
      have := mt UInt32.le_iff_toNat_le.mpr h; omega
    simp [h, Nat.max_eq_right h']

private theorem u32_sub1_if_nz (x : UInt32) :
    (if (x != 0) = true then x - 1 else x).toNat = x.toNat - 1 := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hne : (x != 0) = true := bne_iff_ne.mpr hx
    have hpos : (1 : UInt32).toNat ≤ x.toNat := Classical.byContradiction fun h0 =>
      hx (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by change x.toNat = 0; have : (1 : UInt32).toNat = 1 := rfl; omega)))
    simp only [hne, ↓reduceIte, UInt32.toNat_sub_of_le x 1 (UInt32.le_iff_toNat_le.mpr hpos)]
    rfl

/-- Pruned VCG tactic: closes statically dead `ifElse` branches immediately using `wp_ifElse_true`/`wp_ifElse_false`. -/
local macro "wasm_vcg_prune" : tactic =>
  `(tactic| (
    repeat (any_goals (
      first
      | (apply wp_ifElse_true; focus (simp [Wasm.VCG.boolToU32_ne_zero, Wasm.VCG.boolToU32_eq_zero,
            Wasm.VCG.boolToU32_or, Wasm.VCG.boolToU32_and, setAt, initLocals]; first | done | decide))
      | (apply wp_ifElse_false; focus (simp [Wasm.VCG.boolToU32_ne_zero, Wasm.VCG.boolToU32_eq_zero,
            Wasm.VCG.boolToU32_or, Wasm.VCG.boolToU32_and, setAt, initLocals]; first | done | decide))
      | wasm_step
    ))
    all_goals try wasm_norm
    all_goals try simp only [true_and, and_true, and_self, or_true, true_or]
    all_goals try trivial
  ))

private theorem bool_or_u32_bne (b1 b2 : Bool) :
    (((if b1 then (1 : UInt32) else 0) ||| (if b2 then (1 : UInt32) else 0)) != 0) = (b1 || b2) := by
  cases b1 <;> cases b2 <;> decide

private theorem bool_or3_u32_bne (b1 b2 b3 : Bool) :
    ((((if b1 then (1 : UInt32) else 0) ||| (if b2 then (1 : UInt32) else 0)) |||
      (if b3 then (1 : UInt32) else 0)) != 0) = (b1 || b2 || b3) := by
  cases b1 <;> cases b2 <;> cases b3 <;> decide

private theorem expr_shl5_load_bnd {m : ByteMem} {e off : UInt32}
    (hmem : Kernel.memSizeBytes ≤ m.sizeBytes) (heLt : e.toNat < exprMaxEntries)
    (hoff : off.toNat ≤ 0x0680001C) :
    (e <<< (5 &&& 31)).toNat + off.toNat < 2 ^ 32 ∧
    (e <<< (5 &&& 31)).toNat + off.toNat + 4 ≤ m.sizeBytes := by
  rw [expr_shl5_toNat e heLt]; unfold exprMaxEntries Kernel.memSizeBytes at *; omega

private abbrev ExprAllocComputePost (tag a b c d h : UInt32) (g : Nat → UInt32) (m : ByteMem)
    (newExpr : VExpr) : Control → ByteState → Prop :=
  NormalPost (fun st' =>
    st'.stack = [] ∧ st'.globals = g ∧ st'.mem = m ∧
    st'.locals 0 = tag ∧ st'.locals 1 = a ∧ st'.locals 2 = b ∧
    st'.locals 3 = c ∧ st'.locals 4 = d ∧ st'.locals 5 = h ∧
    (st'.locals 6).toNat = newExpr.looseBVarRange ∧
    ((st'.locals 16) = 0 ∨ (st'.locals 16 &&& 1) = 1) ∧
    (((st'.locals 16) &&& 1) != 0) = newExpr.containsFVar ∧
    ((st'.locals 17) != 0) = newExpr.hasLevelParam)

private theorem compute_bvar_triple {m g} (a h : UInt32) (hlt32 : a.toNat + 1 < 2 ^ 32) :
    WasmWP allKernelEnv exprAllocComputeInstrs
      ⟨initLocals [0, a, 0, 0, 0, h, a + 1, 0], g, m, []⟩
      (ExprAllocComputePost 0 a 0 0 0 h g m (.bvar a.toNat)) := by
  unfold exprAllocComputeInstrs ExprAllocComputePost NormalPost
  wasm_vcg_prune
  repeat' (apply And.intro)
  all_goals try (simp [setAt, initLocals]; done)
  · simp only [setAt, initLocals, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
               Option.getD_some, show ((6 : Nat) == 17) = false by decide,
               show ((6 : Nat) == 16) = false by decide, Bool.false_eq_true, ↓reduceIte]
    rw [UInt32.toNat_add]; have : (1 : UInt32).toNat = 1 := rfl
    rw [this, Nat.mod_eq_of_lt hlt32]; rfl
  · simp [setAt, VExpr.containsFVar]
  · simp [setAt, VExpr.hasLevelParam]

private theorem compute_fvar_triple {m g} (a h flags : UInt32) :
    WasmWP allKernelEnv exprAllocComputeInstrs
      ⟨initLocals [1, a, 0, 0, 0, h, 0, flags], g, m, []⟩
      (ExprAllocComputePost 1 a 0 0 0 h g m (.fvar a)) := by
  unfold exprAllocComputeInstrs ExprAllocComputePost NormalPost
  wasm_vcg_prune
  have hodd : (((a <<< 1) ||| 1) &&& 1) = 1 := by
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [UInt32.toBitVec_and, UInt32.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or,
               UInt32.toBitVec_ofNat, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
    cases i with
    | zero => simp
    | succ k => simp [Nat.testBit_one_eq_true_iff_self_eq_zero]
  repeat' (apply And.intro)
  all_goals try (simp [setAt, initLocals]; done)
  · simp [setAt, initLocals, VExpr.looseBVarRange]
  · right; simpa [setAt] using hodd
  · simp [setAt, hodd, VExpr.containsFVar]
  · simp [setAt, VExpr.hasLevelParam]

private theorem compute_sort_triple {m g envV lctx} (A : ArenaValid m g envV lctx)
    (a h flags : UInt32) (hflp : (((flags >>> 1) &&& 1) != 0) = (A.denoteLevel a).hasParam) :
    WasmWP allKernelEnv exprAllocComputeInstrs
      ⟨initLocals [2, a, 0, 0, 0, h, 0, flags], g, m, []⟩
      (ExprAllocComputePost 2 a 0 0 0 h g m (.sort (A.denoteLevel a))) := by
  unfold exprAllocComputeInstrs ExprAllocComputePost NormalPost
  wasm_vcg_prune
  repeat' (apply And.intro)
  all_goals try (simp [setAt, initLocals]; done)
  · simp [setAt, initLocals, VExpr.looseBVarRange]
  · simp [setAt, VExpr.containsFVar]
  · have h1 : (1 : UInt32) &&& 31 = 1 := by decide
    simpa [setAt, h1, VExpr.hasLevelParam] using hflp

set_option maxRecDepth 8192 in
private theorem compute_app_triple {m g envV lctx} (A : ArenaValid m g envV lctx)
    (a b h lbr flags : UInt32)
    (haV : A.exprValid a) (hbV : A.exprValid b)
    (hfmaxAll : ∀ e, A.exprValid e → FmaxBitInv m e) :
    WasmWP allKernelEnv exprAllocComputeInstrs
      ⟨initLocals [4, a, b, 0, 0, h, lbr, flags], g, m, []⟩
      (ExprAllocComputePost 4 a b 0 0 h g m (.app (A.denoteExpr a) (A.denoteExpr b))) := by
  have hmem := A.mem_size
  have hcall49 : allKernelEnv FuncId.expr_get_has_lp = some spec_49 := rfl
  have haLt := A.expr_valid_lt a haV; have hbLt := A.expr_valid_lt b hbV
  have := (expr_shl5_load_bnd hmem haLt (off := 0x06800018) (by decide)).1
  have := (expr_shl5_load_bnd hmem haLt (off := 0x06800018) (by decide)).2
  have := (expr_shl5_load_bnd hmem hbLt (off := 0x06800018) (by decide)).1
  have := (expr_shl5_load_bnd hmem hbLt (off := 0x06800018) (by decide)).2
  have := (expr_shl5_load_bnd hmem haLt (off := 0x0680001C) (by decide)).1
  have := (expr_shl5_load_bnd hmem haLt (off := 0x0680001C) (by decide)).2
  have := (expr_shl5_load_bnd hmem hbLt (off := 0x0680001C) (by decide)).1
  have := (expr_shl5_load_bnd hmem hbLt (off := 0x0680001C) (by decide)).2
  unfold exprAllocComputeInstrs ExprAllocComputePost NormalPost
  wasm_vcg_prune
  wasm_call hcall49 decode_spec_49 (expr_get_has_lp_triple allKernelEnv a g m haLt hmem)
  · simp [setAt, initLocals]
  · intro st1 ⟨hstk1, hg1, hm1⟩
    refine ⟨[if exprHasLpBit m a then 1 else 0], by rw [hstk1]; rfl, ?_⟩
    rw [hg1, hm1]; wasm_vcg
    wasm_call hcall49 decode_spec_49 (expr_get_has_lp_triple allKernelEnv b g m hbLt hmem)
    · simp
    · intro st2 ⟨hstk2, hg2, hm2⟩
      refine ⟨[if exprHasLpBit m b then 1 else 0], by rw [hstk2]; rfl, ?_⟩
      rw [hg2, hm2]; wasm_vcg
      have ha24 : (a <<< 5) + 0x06800018 = exprAddr a + 24 := expr_off_comm5 a 24 haLt (by decide)
      have hb24 : (b <<< 5) + 0x06800018 = exprAddr b + 24 := expr_off_comm5 b 24 hbLt (by decide)
      have ha28 : (a <<< 5) + 0x0680001C = exprAddr a + 28 := expr_off_comm5 a 28 haLt (by decide)
      have hb28 : (b <<< 5) + 0x0680001C = exprAddr b + 28 := expr_off_comm5 b 28 hbLt (by decide)
      have hf := fmax_select_inv (hfmaxAll a haV) (hfmaxAll b hbV)
      repeat' (apply And.intro)
      all_goals try (simp [setAt, initLocals]; done)
      · simp [ha24, hb24, u32_select_max_toNat, A.expr_lbr_sound a haV, A.expr_lbr_sound b hbV, VExpr.looseBVarRange]
      · simpa [ha28, hb28] using hf.1
      · simpa [ha28, hb28, A.expr_fvar_sound a haV, A.expr_fvar_sound b hbV, VExpr.containsFVar] using hf.2
      · simp [bool_or_u32_bne, A.expr_lp_sound a haV, A.expr_lp_sound b hbV, VExpr.hasLevelParam]

set_option maxRecDepth 8192 in
private theorem compute_lam_triple {m g envV lctx} (A : ArenaValid m g envV lctx)
    (a b c d h lbr flags : UInt32)
    (hbV : A.exprValid b) (hcV : A.exprValid c)
    (hfmaxAll : ∀ e, A.exprValid e → FmaxBitInv m e) :
    WasmWP allKernelEnv exprAllocComputeInstrs
      ⟨initLocals [5, a, b, c, d, h, lbr, flags], g, m, []⟩
      (ExprAllocComputePost 5 a b c d h g m (.lam a (A.denoteExpr b) (A.denoteExpr c) d)) := by
  have hmem := A.mem_size
  have hcall49 : allKernelEnv FuncId.expr_get_has_lp = some spec_49 := rfl
  have hbLt := A.expr_valid_lt b hbV; have hcLt := A.expr_valid_lt c hcV
  have := (expr_shl5_load_bnd hmem hbLt (off := 0x06800018) (by decide)).1
  have := (expr_shl5_load_bnd hmem hbLt (off := 0x06800018) (by decide)).2
  have := (expr_shl5_load_bnd hmem hcLt (off := 0x06800018) (by decide)).1
  have := (expr_shl5_load_bnd hmem hcLt (off := 0x06800018) (by decide)).2
  have := (expr_shl5_load_bnd hmem hbLt (off := 0x0680001C) (by decide)).1
  have := (expr_shl5_load_bnd hmem hbLt (off := 0x0680001C) (by decide)).2
  have := (expr_shl5_load_bnd hmem hcLt (off := 0x0680001C) (by decide)).1
  have := (expr_shl5_load_bnd hmem hcLt (off := 0x0680001C) (by decide)).2
  have hb24 : (b <<< 5) + 0x06800018 = exprAddr b + 24 := expr_off_comm5 b 24 hbLt (by decide)
  have hc24 : (c <<< 5) + 0x06800018 = exprAddr c + 24 := expr_off_comm5 c 24 hcLt (by decide)
  have hb28 : (b <<< 5) + 0x0680001C = exprAddr b + 28 := expr_off_comm5 b 28 hbLt (by decide)
  have hc28 : (c <<< 5) + 0x0680001C = exprAddr c + 28 := expr_off_comm5 c 28 hcLt (by decide)
  unfold exprAllocComputeInstrs ExprAllocComputePost NormalPost
  wasm_vcg_prune
  all_goals
    rename_i hnz
    wasm_call hcall49 decode_spec_49 (expr_get_has_lp_triple allKernelEnv b g m hbLt hmem)
    · simp
    · intro st1 ⟨hstk1, hg1, hm1⟩
      refine ⟨[if exprHasLpBit m b then 1 else 0], by rw [hstk1]; rfl, ?_⟩
      rw [hg1, hm1]; wasm_vcg
      wasm_call hcall49 decode_spec_49 (expr_get_has_lp_triple allKernelEnv c g m hcLt hmem)
      · simp
      · intro st2 ⟨hstk2, hg2, hm2⟩
        refine ⟨[if exprHasLpBit m c then 1 else 0], by rw [hstk2]; rfl, ?_⟩
        rw [hg2, hm2]; wasm_vcg
        have hf := fmax_select_inv (hfmaxAll b hbV) (hfmaxAll c hcV)
        repeat' (apply And.intro)
        all_goals try (simp [setAt, initLocals]; done)
        · simp [hb24, hc24, u32_select_max_toNat, A.expr_lbr_sound b hbV]
          have hsub := u32_sub1_if_nz (m.read32 (exprAddr c + 24))
          rw [A.expr_lbr_sound c hcV] at hsub
          simp [hc24] at hnz
          first
          | (have h1 : (m.read32 (exprAddr c + 24) != 0) = true := bne_iff_ne.mpr hnz
             simp only [h1, ↓reduceIte] at hsub; simp [hsub, VExpr.looseBVarRange])
          | (simp only [hnz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hsub; simp [hnz, hsub, VExpr.looseBVarRange])
        · simpa [hb28, hc28] using hf.1
        · simpa [hb28, hc28, A.expr_fvar_sound b hbV, A.expr_fvar_sound c hcV, VExpr.containsFVar] using hf.2
        · simp [bool_or_u32_bne, A.expr_lp_sound b hbV, A.expr_lp_sound c hcV, VExpr.hasLevelParam]

set_option maxRecDepth 8192 in
private theorem compute_forall_triple {m g envV lctx} (A : ArenaValid m g envV lctx)
    (a b c d h lbr flags : UInt32)
    (hbV : A.exprValid b) (hcV : A.exprValid c)
    (hfmaxAll : ∀ e, A.exprValid e → FmaxBitInv m e) :
    WasmWP allKernelEnv exprAllocComputeInstrs
      ⟨initLocals [6, a, b, c, d, h, lbr, flags], g, m, []⟩
      (ExprAllocComputePost 6 a b c d h g m (.forallE a (A.denoteExpr b) (A.denoteExpr c) d)) := by
  have hmem := A.mem_size
  have hcall49 : allKernelEnv FuncId.expr_get_has_lp = some spec_49 := rfl
  have hbLt := A.expr_valid_lt b hbV; have hcLt := A.expr_valid_lt c hcV
  have := (expr_shl5_load_bnd hmem hbLt (off := 0x06800018) (by decide)).1
  have := (expr_shl5_load_bnd hmem hbLt (off := 0x06800018) (by decide)).2
  have := (expr_shl5_load_bnd hmem hcLt (off := 0x06800018) (by decide)).1
  have := (expr_shl5_load_bnd hmem hcLt (off := 0x06800018) (by decide)).2
  have := (expr_shl5_load_bnd hmem hbLt (off := 0x0680001C) (by decide)).1
  have := (expr_shl5_load_bnd hmem hbLt (off := 0x0680001C) (by decide)).2
  have := (expr_shl5_load_bnd hmem hcLt (off := 0x0680001C) (by decide)).1
  have := (expr_shl5_load_bnd hmem hcLt (off := 0x0680001C) (by decide)).2
  have hb24 : (b <<< 5) + 0x06800018 = exprAddr b + 24 := expr_off_comm5 b 24 hbLt (by decide)
  have hc24 : (c <<< 5) + 0x06800018 = exprAddr c + 24 := expr_off_comm5 c 24 hcLt (by decide)
  have hb28 : (b <<< 5) + 0x0680001C = exprAddr b + 28 := expr_off_comm5 b 28 hbLt (by decide)
  have hc28 : (c <<< 5) + 0x0680001C = exprAddr c + 28 := expr_off_comm5 c 28 hcLt (by decide)
  unfold exprAllocComputeInstrs ExprAllocComputePost NormalPost
  wasm_vcg_prune
  all_goals
    rename_i hnz
    wasm_call hcall49 decode_spec_49 (expr_get_has_lp_triple allKernelEnv b g m hbLt hmem)
    · simp
    · intro st1 ⟨hstk1, hg1, hm1⟩
      refine ⟨[if exprHasLpBit m b then 1 else 0], by rw [hstk1]; rfl, ?_⟩
      rw [hg1, hm1]; wasm_vcg
      wasm_call hcall49 decode_spec_49 (expr_get_has_lp_triple allKernelEnv c g m hcLt hmem)
      · simp
      · intro st2 ⟨hstk2, hg2, hm2⟩
        refine ⟨[if exprHasLpBit m c then 1 else 0], by rw [hstk2]; rfl, ?_⟩
        rw [hg2, hm2]; wasm_vcg
        have hf := fmax_select_inv (hfmaxAll b hbV) (hfmaxAll c hcV)
        repeat' (apply And.intro)
        all_goals try (simp [setAt, initLocals]; done)
        · simp [hb24, hc24, u32_select_max_toNat, A.expr_lbr_sound b hbV]
          have hsub := u32_sub1_if_nz (m.read32 (exprAddr c + 24))
          rw [A.expr_lbr_sound c hcV] at hsub
          simp [hc24] at hnz
          first
          | (have h1 : (m.read32 (exprAddr c + 24) != 0) = true := bne_iff_ne.mpr hnz
             simp only [h1, ↓reduceIte] at hsub; simp [hsub, VExpr.looseBVarRange])
          | (simp only [hnz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hsub; simp [hnz, hsub, VExpr.looseBVarRange])
        · simpa [hb28, hc28] using hf.1
        · simpa [hb28, hc28, A.expr_fvar_sound b hbV, A.expr_fvar_sound c hcV, VExpr.containsFVar] using hf.2
        · simp [bool_or_u32_bne, A.expr_lp_sound b hbV, A.expr_lp_sound c hcV, VExpr.hasLevelParam]

set_option maxRecDepth 8192 in
private theorem compute_let_triple {m g envV lctx} (A : ArenaValid m g envV lctx)
    (a b c d h lbr flags : UInt32)
    (hbV : A.exprValid b) (hcV : A.exprValid c) (hdV : A.exprValid d)
    (hfmaxAll : ∀ e, A.exprValid e → FmaxBitInv m e) :
    WasmWP allKernelEnv exprAllocComputeInstrs
      ⟨initLocals [7, a, b, c, d, h, lbr, flags], g, m, []⟩
      (ExprAllocComputePost 7 a b c d h g m (.letE a (A.denoteExpr b) (A.denoteExpr c) (A.denoteExpr d))) := by
  have hmem := A.mem_size
  have hcall49 : allKernelEnv FuncId.expr_get_has_lp = some spec_49 := rfl
  have hcall21 : allKernelEnv fid_u32_max = some spec_21 := rfl
  have hbLt := A.expr_valid_lt b hbV; have hcLt := A.expr_valid_lt c hcV; have hdLt := A.expr_valid_lt d hdV
  have := (expr_shl5_load_bnd hmem hbLt (off := 0x06800018) (by decide)).1
  have := (expr_shl5_load_bnd hmem hbLt (off := 0x06800018) (by decide)).2
  have := (expr_shl5_load_bnd hmem hcLt (off := 0x06800018) (by decide)).1
  have := (expr_shl5_load_bnd hmem hcLt (off := 0x06800018) (by decide)).2
  have := (expr_shl5_load_bnd hmem hdLt (off := 0x06800018) (by decide)).1
  have := (expr_shl5_load_bnd hmem hdLt (off := 0x06800018) (by decide)).2
  have := (expr_shl5_load_bnd hmem hbLt (off := 0x0680001C) (by decide)).1
  have := (expr_shl5_load_bnd hmem hbLt (off := 0x0680001C) (by decide)).2
  have := (expr_shl5_load_bnd hmem hcLt (off := 0x0680001C) (by decide)).1
  have := (expr_shl5_load_bnd hmem hcLt (off := 0x0680001C) (by decide)).2
  have := (expr_shl5_load_bnd hmem hdLt (off := 0x0680001C) (by decide)).1
  have := (expr_shl5_load_bnd hmem hdLt (off := 0x0680001C) (by decide)).2
  have hb24 : (b <<< 5) + 0x06800018 = exprAddr b + 24 := expr_off_comm5 b 24 hbLt (by decide)
  have hc24 : (c <<< 5) + 0x06800018 = exprAddr c + 24 := expr_off_comm5 c 24 hcLt (by decide)
  have hd24 : (d <<< 5) + 0x06800018 = exprAddr d + 24 := expr_off_comm5 d 24 hdLt (by decide)
  have hb28 : (b <<< 5) + 0x0680001C = exprAddr b + 28 := expr_off_comm5 b 28 hbLt (by decide)
  have hc28 : (c <<< 5) + 0x0680001C = exprAddr c + 28 := expr_off_comm5 c 28 hcLt (by decide)
  have hd28 : (d <<< 5) + 0x0680001C = exprAddr d + 28 := expr_off_comm5 d 28 hdLt (by decide)
  unfold exprAllocComputeInstrs ExprAllocComputePost NormalPost
  wasm_vcg_prune
  all_goals
    rename_i hnz
    wasm_call hcall21 decode_spec_21
      (u32_max_triple allKernelEnv (m.read32 ((b <<< 5) + 0x06800018)) (m.read32 ((c <<< 5) + 0x06800018)) g m)
    · simp [setAt, initLocals]
    · intro st1 ⟨hstk1, hg1, hm1⟩
      refine ⟨[_], by rw [hstk1]; rfl, ?_⟩
      rw [hg1, hm1]; wasm_vcg
      wasm_call hcall21 decode_spec_21
        (u32_max_triple allKernelEnv (m.read32 ((b <<< 5) + 0x0680001C)) (m.read32 ((c <<< 5) + 0x0680001C)) g m)
      · simp [setAt, initLocals]
      · intro st2 ⟨hstk2, hg2, hm2⟩
        refine ⟨[_], by rw [hstk2]; rfl, ?_⟩
        rw [hg2, hm2]; wasm_vcg
        wasm_call hcall21 decode_spec_21
          (u32_max_triple allKernelEnv
            (if m.read32 ((c <<< 5) + 0x0680001C) ≤ m.read32 ((b <<< 5) + 0x0680001C)
             then m.read32 ((b <<< 5) + 0x0680001C) else m.read32 ((c <<< 5) + 0x0680001C))
            (m.read32 ((d <<< 5) + 0x0680001C)) g m)
        · simp [setAt, initLocals]
        · intro st3 ⟨hstk3, hg3, hm3⟩
          refine ⟨[_], by rw [hstk3]; rfl, ?_⟩
          rw [hg3, hm3]; wasm_vcg
          wasm_call hcall49 decode_spec_49 (expr_get_has_lp_triple allKernelEnv b g m hbLt hmem)
          · simp [setAt, initLocals]
          · intro st4 ⟨hstk4, hg4, hm4⟩
            refine ⟨[_], by rw [hstk4]; rfl, ?_⟩
            rw [hg4, hm4]; wasm_vcg
            wasm_call hcall49 decode_spec_49 (expr_get_has_lp_triple allKernelEnv c g m hcLt hmem)
            · simp [setAt, initLocals]
            · intro st5 ⟨hstk5, hg5, hm5⟩
              refine ⟨[_], by rw [hstk5]; rfl, ?_⟩
              rw [hg5, hm5]; wasm_vcg
              wasm_call hcall49 decode_spec_49 (expr_get_has_lp_triple allKernelEnv d g m hdLt hmem)
              · simp [setAt, initLocals]
              · intro st6 ⟨hstk6, hg6, hm6⟩
                refine ⟨[_], by rw [hstk6]; rfl, ?_⟩
                rw [hg6, hm6]; wasm_vcg
                have hf12 := fmax_select_inv (hfmaxAll b hbV) (hfmaxAll c hcV)
                have hf123 := fmax_select_inv hf12.1 (hfmaxAll d hdV)
                repeat' (apply And.intro)
                all_goals try (simp [setAt, initLocals]; done)
                · simp [hb24, hc24, hd24, u32_select_max_toNat, A.expr_lbr_sound b hbV, A.expr_lbr_sound c hcV]
                  have hsub := u32_sub1_if_nz (m.read32 (exprAddr d + 24))
                  rw [A.expr_lbr_sound d hdV] at hsub
                  simp [hd24] at hnz
                  first
                  | (have h1 : (m.read32 (exprAddr d + 24) != 0) = true := bne_iff_ne.mpr hnz
                     simp only [h1, ↓reduceIte] at hsub; simp [hsub, VExpr.looseBVarRange])
                  | (simp only [hnz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hsub; simp [hnz, hsub, VExpr.looseBVarRange])
                · simpa [setAt, hb28, hc28, hd28] using hf123.1
                · simp only [setAt, hb28, hc28, hd28, VExpr.containsFVar]
                  simpa [hf12.2, A.expr_fvar_sound b hbV, A.expr_fvar_sound c hcV, A.expr_fvar_sound d hdV] using hf123.2
                · simp [setAt, bool_or3_u32_bne, A.expr_lp_sound b hbV, A.expr_lp_sound c hcV,
                        A.expr_lp_sound d hdV, VExpr.hasLevelParam]

set_option maxRecDepth 8192 in
private theorem compute_proj_triple {m g envV lctx} (A : ArenaValid m g envV lctx)
    (a b c h lbr flags : UInt32) (hcV : A.exprValid c)
    (hfmaxAll : ∀ e, A.exprValid e → FmaxBitInv m e) :
    WasmWP allKernelEnv exprAllocComputeInstrs
      ⟨initLocals [10, a, b, c, 0, h, lbr, flags], g, m, []⟩
      (ExprAllocComputePost 10 a b c 0 h g m (.proj a b (A.denoteExpr c))) := by
  have hmem := A.mem_size
  have hcall49 : allKernelEnv FuncId.expr_get_has_lp = some spec_49 := rfl
  have hcLt := A.expr_valid_lt c hcV
  have := (expr_shl5_load_bnd hmem hcLt (off := 0x06800018) (by decide)).1
  have := (expr_shl5_load_bnd hmem hcLt (off := 0x06800018) (by decide)).2
  have := (expr_shl5_load_bnd hmem hcLt (off := 0x0680001C) (by decide)).1
  have := (expr_shl5_load_bnd hmem hcLt (off := 0x0680001C) (by decide)).2
  unfold exprAllocComputeInstrs ExprAllocComputePost NormalPost
  wasm_vcg_prune
  wasm_call hcall49 decode_spec_49 (expr_get_has_lp_triple allKernelEnv c g m hcLt hmem)
  · simp
  · intro st1 ⟨hstk1, hg1, hm1⟩
    refine ⟨[_], by rw [hstk1]; rfl, ?_⟩
    rw [hg1, hm1]; wasm_vcg
    have hc24 : (c <<< 5) + 0x06800018 = exprAddr c + 24 := expr_off_comm5 c 24 hcLt (by decide)
    have hc28 : (c <<< 5) + 0x0680001C = exprAddr c + 28 := expr_off_comm5 c 28 hcLt (by decide)
    repeat' (apply And.intro)
    all_goals try (simp [setAt, initLocals]; done)
    · simp [hc24, A.expr_lbr_sound c hcV, VExpr.looseBVarRange]
    · simpa [hc28, FmaxBitInv] using hfmaxAll c hcV
    · simp [hc28, A.expr_fvar_sound c hcV, VExpr.containsFVar]
    · cases hlp : exprHasLpBit m c <;> simp [← A.expr_lp_sound c hcV, hlp, VExpr.hasLevelParam]

set_option maxRecDepth 8192 in
private theorem compute_mdata_triple {m g envV lctx} (A : ArenaValid m g envV lctx)
    (a h lbr flags : UInt32) (haV : A.exprValid a)
    (hfmaxAll : ∀ e, A.exprValid e → FmaxBitInv m e) :
    WasmWP allKernelEnv exprAllocComputeInstrs
      ⟨initLocals [11, a, 0, 0, 0, h, lbr, flags], g, m, []⟩
      (ExprAllocComputePost 11 a 0 0 0 h g m (.mdata (A.denoteExpr a))) := by
  have hmem := A.mem_size
  have hcall49 : allKernelEnv FuncId.expr_get_has_lp = some spec_49 := rfl
  have haLt := A.expr_valid_lt a haV
  have := (expr_shl5_load_bnd hmem haLt (off := 0x06800018) (by decide)).1
  have := (expr_shl5_load_bnd hmem haLt (off := 0x06800018) (by decide)).2
  have := (expr_shl5_load_bnd hmem haLt (off := 0x0680001C) (by decide)).1
  have := (expr_shl5_load_bnd hmem haLt (off := 0x0680001C) (by decide)).2
  unfold exprAllocComputeInstrs ExprAllocComputePost NormalPost
  wasm_vcg_prune
  wasm_call hcall49 decode_spec_49 (expr_get_has_lp_triple allKernelEnv a g m haLt hmem)
  · simp
  · intro st1 ⟨hstk1, hg1, hm1⟩
    refine ⟨[_], by rw [hstk1]; rfl, ?_⟩
    rw [hg1, hm1]; wasm_vcg
    have ha24 : (a <<< 5) + 0x06800018 = exprAddr a + 24 := expr_off_comm5 a 24 haLt (by decide)
    have ha28 : (a <<< 5) + 0x0680001C = exprAddr a + 28 := expr_off_comm5 a 28 haLt (by decide)
    repeat' (apply And.intro)
    all_goals try (simp [setAt, initLocals]; done)
    · simp [ha24, A.expr_lbr_sound a haV, VExpr.looseBVarRange]
    · simpa [ha28, FmaxBitInv] using hfmaxAll a haV
    · simp [ha28, A.expr_fvar_sound a haV, VExpr.containsFVar]
    · cases hlp : exprHasLpBit m a <;> simp [← A.expr_lp_sound a haV, hlp, VExpr.hasLevelParam]

/-- Phase 1 Hoare triple for `$expr_alloc_node`: computes `(lbr', fmax', hasLp')` with zero memory writes. -/
theorem expr_alloc_compute_triple {m g envV lctx} (A : ArenaValid m g envV lctx)
    (tag a b c d h lbr flags : UInt32) {newExpr : VExpr}
    (hspec : ValidNewExpr A tag a b c d lbr flags newExpr)
    (hfmaxAll : ∀ e, A.exprValid e → FmaxBitInv m e) :
    WasmTriple allKernelEnv
      (fun st => st = ⟨initLocals [tag, a, b, c, d, h, lbr, flags], g, m, []⟩)
      exprAllocComputeInstrs
      (NormalPost (fun st' =>
        st'.stack = [] ∧ st'.globals = g ∧ st'.mem = m ∧
        st'.locals 0 = tag ∧ st'.locals 1 = a ∧ st'.locals 2 = b ∧
        st'.locals 3 = c ∧ st'.locals 4 = d ∧ st'.locals 5 = h ∧
        (st'.locals 6).toNat = newExpr.looseBVarRange ∧
        ((st'.locals 16) = 0 ∨ (st'.locals 16 &&& 1) = 1) ∧
        (((st'.locals 16) &&& 1) != 0) = newExpr.containsFVar ∧
        ((st'.locals 17) != 0) = newExpr.hasLevelParam)) := by
  rintro _ rfl
  rcases hspec with
    ⟨rfl, rfl, rfl, rfl, rfl, hlt32, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl, _, hflp, rfl⟩ |
    ⟨rfl, rfl, rfl, haV, hbV, rfl⟩ |
    ⟨rfl, hbV, hcV, rfl⟩ |
    ⟨rfl, hbV, hcV, rfl⟩ |
    ⟨rfl, hbV, hcV, hdV, rfl⟩ |
    ⟨rfl, rfl, hcV, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, haV, rfl⟩
  · exact compute_bvar_triple a h hlt32
  · exact compute_fvar_triple a h flags
  · exact compute_sort_triple A a h flags hflp
  · exact compute_app_triple A a b h lbr flags haV hbV hfmaxAll
  · exact compute_lam_triple A a b c d h lbr flags hbV hcV hfmaxAll
  · exact compute_forall_triple A a b c d h lbr flags hbV hcV hfmaxAll
  · exact compute_let_triple A a b c d h lbr flags hbV hcV hdV hfmaxAll
  · exact compute_proj_triple A a b c h lbr flags hcV hfmaxAll
  · exact compute_mdata_triple A a h lbr flags haV hfmaxAll

end Proofs.ArenaAlloc
