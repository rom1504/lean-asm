import Wasm.Eval
import Wasm.Hoare
import Wasm.VCG
import Kernel
import Spec.TypeTheory
import Generated.KernelBytes
import Generated.VerticalBytes
import Generated.AllKernelBytes
import Proofs.ByteSteps
import Proofs.VerticalCore
import Proofs.VerticalMid
import Proofs.MemorySafety

namespace Proofs.ArenaAlloc

open Wasm Kernel Spec Generated.Vertical Proofs.ByteSteps Proofs.VerticalCore Proofs.VerticalMid
open Wasm.Hoare Wasm.VCG Generated.All

/-- Local function-ID abbreviations for callees not yet listed in `Generated.Vertical.FuncId`. -/
abbrev fid_aux_alloc : Nat := 14
abbrev fid_u32_max : Nat := 21
abbrev fid_str_eq : Nat := 23
abbrev fid_expr_live_count : Nat := 44
abbrev fid_expr_span_count : Nat := 45
abbrev fid_rehash_expr_ht : Nat := 46
abbrev fid_rehash_expr_tmp_ht : Nat := 47
abbrev fid_lvl_list_eq : Nat := 48
abbrev fid_expr_set_has_lp : Nat := 50
abbrev fid_expr_node_eq : Nat := 51
abbrev fid_expr_ht_probe_intern_simd : Nat := 53

-- =============================================================================
-- 1. `step_i32Store8` & `step_i32Sub` Helpers + `allocEnv`
-- =============================================================================

theorem step_i32Store8 {env f align off is locals globals mem val base rest c st'}
    (h : byteEvalInstrs env f (.i32Store8 align off :: is)
          { locals := locals, globals := globals, mem := mem, stack := val :: base :: rest } = .ok c st') :
    ∃ f' ea mem', f' < f ∧ effectiveAddr base off = some ea ∧ mem.store8 ea val = some mem' ∧
      byteEvalInstrs env f' is
        { locals := locals, globals := globals, mem := mem', stack := rest } = .ok c st' := by
  rcases f with _ | _ | f
  · simp [byteEvalInstrs] at h
  · simp [byteEvalInstrs, byteEvalInstr] at h
  · simp only [byteEvalInstrs, byteEvalInstr] at h
    cases hea : effectiveAddr base off with
    | none => rw [hea] at h; simp at h
    | some ea =>
      rw [hea] at h; dsimp only at h
      cases hst : mem.store8 ea val with
      | none => rw [hst] at h; simp at h
      | some mem' => rw [hst] at h; dsimp only at h; exact ⟨f + 1, ea, mem', by omega, rfl, hst, h⟩

theorem step_i32Sub {env f is locals globals mem b a rest c st'}
    (h : byteEvalInstrs env f (.i32Sub :: is)
          { locals := locals, globals := globals, mem := mem, stack := b :: a :: rest } = .ok c st') :
    ∃ f', f' < f ∧
      byteEvalInstrs env f' is
        { locals := locals, globals := globals, mem := mem, stack := (a - b) :: rest } = .ok c st' := by
  rcases f with _ | _ | f
  · simp [byteEvalInstrs] at h
  · simp [byteEvalInstrs, byteEvalInstr] at h
  · simp only [byteEvalInstrs, byteEvalInstr] at h; exact ⟨f + 1, by omega, h⟩

/-- Concrete `ModuleEnv` extending `verticalEnv` with `$expr_set_has_lp` (func 50) from `KernelBytes`. -/
def allocEnv : ModuleEnv := fun fidx =>
  if fidx == 50 then
    some { numParams := 2, numResults := 0, rawBytes := Generated.rawBody_expr_set_has_lp }
  else
    verticalEnv fidx


theorem r2CtxForKey_eq_of_splitAgree {m m' : ByteMem} {g : Nat → UInt32} {e : UInt32}
    (he : e.toNat < exprMaxEntries)
    (hsp : (g 6).toNat ≤ Kernel.lctxMaxEntries)
    (hstat : memAgreeOn m m' 0x2C 0x38)
    (hexpr : memAgreeOn m m' 0x06800000 0x36000000)
    (hlctx : memAgreeOn m m' 0x39000000 0x5C000000) :
    r2CtxForKey m' g e = r2CtxForKey m g e := by
  have hea := exprAddr_toNat e he
  have h28 : (exprAddr e + 28).toNat = 0x06800000 + e.toNat * 32 + 28 := by
    rw [UInt32.toNat_add, hea]; have : (28 : UInt32).toNat = 28 := rfl; unfold exprMaxEntries at he; omega
  have h20 : (exprAddr e + 20).toNat = 0x06800000 + e.toNat * 32 + 20 := by
    rw [UInt32.toNat_add, hea]; have : (20 : UInt32).toNat = 20 := rfl; unfold exprMaxEntries at he; omega
  have hr28 : m'.read32 (exprAddr e + 28) = m.read32 (exprAddr e + 28) :=
    (read32_eq_of_memAgreeOn hexpr (by omega) (by unfold exprMaxEntries at he; omega) (by unfold exprMaxEntries at he; omega)).symm
  have hr20 : m'.read32 (exprAddr e + 20) = m.read32 (exprAddr e + 20) :=
    (read32_eq_of_memAgreeOn hexpr (by omega) (by unfold exprMaxEntries at he; omega) (by unfold exprMaxEntries at he; omega)).symm
  have hr2c : m'.read32 0x2C = m.read32 0x2C :=
    (read32_eq_of_memAgreeOn hstat (by decide) (by decide) (by decide)).symm
  have hr30 : m'.read32 0x30 = m.read32 0x30 :=
    (read32_eq_of_memAgreeOn hstat (by decide) (by decide) (by decide)).symm
  have hr34 : m'.read32 0x34 = m.read32 0x34 :=
    (read32_eq_of_memAgreeOn hstat (by decide) (by decide) (by decide)).symm
  unfold r2CtxForKey r2CtxKey
  rw [hr28, hr20, hr2c, hr30, hr34]
  by_cases h0 : (g 6 == 0) = true
  · simp [h0]
  · simp only [h0]
    by_cases hmf : ((m.read32 (exprAddr e + 28) >>> 1) != 0) = true
    · simp only [hmf, ↓reduceIte]
      by_cases hle : m.read32 (exprAddr e + 28) >>> 1 ≤ g 6
      · simp only [hle, ↓reduceIte]
        have hmfLe : (m.read32 (exprAddr e + 28) >>> 1).toNat ≤ Kernel.lctxMaxEntries :=
          Nat.le_trans (UInt32.le_iff_toNat_le.mp hle) hsp
        have hsh : ((m.read32 (exprAddr e + 28) >>> 1) <<< 2).toNat =
            (m.read32 (exprAddr e + 28) >>> 1).toNat * 4 := by
          rw [UInt32.toNat_shiftLeft]
          have h2 : (2 : UInt32).toNat % 32 = 2 := by decide
          rw [h2]; unfold Kernel.lctxMaxEntries at hmfLe; omega
        have hga : ((0x39C00000 : UInt32) + ((m.read32 (exprAddr e + 28) >>> 1) <<< 2)).toNat =
            0x39C00000 + (m.read32 (exprAddr e + 28) >>> 1).toNat * 4 := by
          rw [UInt32.toNat_add, hsh]
          have hb : (0x39C00000 : UInt32).toNat = 0x39C00000 := by decide
          rw [hb]; unfold Kernel.lctxMaxEntries at hmfLe; omega
        exact (read32_eq_of_memAgreeOn hlctx (by omega) (by unfold Kernel.lctxMaxEntries at hmfLe; omega)
          (by unfold Kernel.lctxMaxEntries at hmfLe; omega)).symm
      · simp [hle]
    · simp [hmf]

/-- Byte region modified by expression allocation, HT insertion, and L1 cache update. -/
def ExprAllocModRegion (id : UInt32) : ByteRegion := fun a =>
  (0x10 ≤ a ∧ a < 0x18) ∨
  ((exprAddr id).toNat ≤ a ∧ a < (exprAddr id).toNat + 32) ∨
  (0x35200000 ≤ a ∧ a < 0x35202000) ∨
  (0x35400000 ≤ a ∧ a < 0x35C00000) ∨
  (0x44000000 ≤ a ∧ a < 0x54000000) ∨
  (a = 0x62000000 + (id >>> 3).toNat)

/-- Tighter byte region modified by `$expr_alloc_node` & `$expr_intern` (excludes L1 caches `0x35200000..0x35202000`). -/
def ExprNodeModRegion (id : UInt32) : ByteRegion := fun a =>
  (0x10 ≤ a ∧ a < 0x18) ∨
  ((exprAddr id).toNat ≤ a ∧ a < (exprAddr id).toNat + 32) ∨
  (0x35400000 ≤ a ∧ a < 0x35C00000) ∨
  (0x44000000 ≤ a ∧ a < 0x54000000) ∨
  (a = 0x62000000 + (id >>> 3).toNat)

theorem exprNodeMod_sub_allocMod (id : UInt32) :
    ∀ a, ExprNodeModRegion id a → ExprAllocModRegion id a := by
  intro a h
  rcases h with h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))

/-- Byte region modified on a pure cache/HT hit (hit counter at `0x10..0x14` only). -/
def ExprHitModRegion : ByteRegion := fun a => 0x10 ≤ a ∧ a < 0x18

theorem exprHitMod_sub_allocMod (id : UInt32) :
    ∀ a, ExprHitModRegion a → ExprAllocModRegion id a :=
  fun _ h => Or.inl h

/-- Extract `memAgreeOn` on `[lo, hi)` from a `Modifies W G` bound whenever `[lo, hi)` is disjoint from `W`. -/
theorem memAgreeOn_of_modifies {W : ByteRegion} {G : GlobalSet} {st0 st1 : ByteState}
    (hmod : Modifies W G st0 st1) {lo hi : Nat}
    (hdisj : ∀ a : Nat, lo ≤ a → a < hi → ¬ W a) :
    memAgreeOn st0.mem st1.mem lo hi := by
  intro a hlo hhi
  exact (hmod.2.1 a (hdisj a.toNat hlo hhi)).symm

theorem expr_off_comm (e off : UInt32) (_he : e.toNat < exprMaxEntries) (_hoff : off.toNat ≤ 28) :
    (e <<< (5 &&& 31)) + ((0x06800000 : UInt32) + off) = exprAddr e + off := by
  have h5 : (5 : UInt32) &&& 31 = 5 := by decide
  rw [h5]; unfold exprAddr
  rw [UInt32.add_comm (e <<< 5), UInt32.add_assoc, UInt32.add_comm off (e <<< 5), ← UInt32.add_assoc]

theorem expr_shl5_toNat (e : UInt32) (he : e.toNat < exprMaxEntries) :
    (e <<< (5 &&& 31)).toNat = e.toNat * 32 := by
  rw [UInt32.toNat_shiftLeft]
  have h5 : ((5 : UInt32) &&& 31).toNat % 32 = 5 := by decide
  rw [h5, Nat.shiftLeft_eq]; unfold exprMaxEntries at he; omega

/-- Helper to step past a dead `ifElse` (takes the `else` branch directly). -/
theorem wp_ifElse_false {env bt tb eb is locals globals mem} {cond : UInt32} {rest Q}
    (hc : (cond != 0) = false)
    (h : WasmWP env eb ⟨locals, globals, mem, rest⟩ (fun cb st1 =>
      match cb with
      | .normal => WasmWP env is st1 Q
      | .br 0 => WasmWP env is st1 Q
      | .br (d + 1) => Q (.br d) st1
      | .ret => Q .ret st1)) :
    WasmWP env (.ifElse bt tb eb :: is) ⟨locals, globals, mem, cond :: rest⟩ Q :=
  wp_ifElse (fun ht => by rw [hc] at ht; cases ht) (fun _ => h)

/-- Helper to step into a live `ifElse` (takes the `then` branch directly). -/
theorem wp_ifElse_true {env bt tb eb is locals globals mem} {cond : UInt32} {rest Q}
    (hc : (cond != 0) = true)
    (h : WasmWP env tb ⟨locals, globals, mem, rest⟩ (fun cb st1 =>
      match cb with
      | .normal => WasmWP env is st1 Q
      | .br 0 => WasmWP env is st1 Q
      | .br (d + 1) => Q (.br d) st1
      | .ret => Q .ret st1)) :
    WasmWP env (.ifElse bt tb eb :: is) ⟨locals, globals, mem, cond :: rest⟩ Q :=
  wp_ifElse (fun _ => h) (fun hf => by rw [hc] at hf; cases hf)


theorem expr_off_comm5 (e off : UInt32) (hLt : e.toNat < exprMaxEntries) (hOff : off.toNat ≤ 28) :
    (e <<< 5) + (0x06800000 + off) = exprAddr e + off := by
  have h5 : (5 : UInt32) &&& 31 = 5 := by decide
  rw [← h5]; exact expr_off_comm e off hLt hOff


theorem u32_eq_of_toNat {a b : UInt32} (h : a.toNat = b.toNat) : a = b :=
  UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)


/-- Specification of a newly allocated Expr node `(tag, a, b, c, d, lbr, flags) ↦ newExpr`
    covering all 9 core non-Const/non-Lit constructors (`BVar`, `FVar`, `Sort`, `App`,
    `Lam`, `ForallE`, `LetE`, `Proj`, `MData`). -/
def ValidNewExpr {m g env lctx} (A : ArenaValid m g env lctx)
    (tag a b c d lbr flags : UInt32) (newExpr : VExpr) : Prop :=
  (tag = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ lbr = a + 1 ∧ a.toNat + 1 < 2 ^ 32 ∧ flags = 0 ∧
    newExpr = .bvar a.toNat) ∨
  (tag = 1 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ lbr = 0 ∧
    newExpr = .fvar a) ∨
  (tag = 2 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ lbr = 0 ∧ A.lvlValid a ∧
    (((flags >>> 1) &&& 1) != 0) = (A.denoteLevel a).hasParam ∧
    newExpr = .sort (A.denoteLevel a)) ∨
  (tag = 4 ∧ c = 0 ∧ d = 0 ∧ A.exprValid a ∧ A.exprValid b ∧
    newExpr = .app (A.denoteExpr a) (A.denoteExpr b)) ∨
  (tag = 5 ∧ A.exprValid b ∧ A.exprValid c ∧
    newExpr = .lam a (A.denoteExpr b) (A.denoteExpr c) d) ∨
  (tag = 6 ∧ A.exprValid b ∧ A.exprValid c ∧
    newExpr = .forallE a (A.denoteExpr b) (A.denoteExpr c) d) ∨
  (tag = 7 ∧ A.exprValid b ∧ A.exprValid c ∧ A.exprValid d ∧
    newExpr = .letE a (A.denoteExpr b) (A.denoteExpr c) (A.denoteExpr d)) ∨
  (tag = 10 ∧ d = 0 ∧ A.exprValid c ∧
    newExpr = .proj a b (A.denoteExpr c)) ∨
  (tag = 11 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ A.exprValid a ∧
    newExpr = .mdata (A.denoteExpr a))

end Proofs.ArenaAlloc
