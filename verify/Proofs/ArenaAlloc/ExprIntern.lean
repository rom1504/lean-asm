import Proofs.ArenaAlloc.ExprAllocNode

namespace Proofs.ArenaAlloc

open Wasm Kernel Spec Generated.Vertical Proofs.ByteSteps Proofs.VerticalCore Proofs.VerticalMid
open Wasm.Hoare Wasm.VCG Generated.All

/-! ### `$expr_intern` (func 55) — Persistent Hit & Miss/Insert Hoare Triples -/

/-- Bundled arena-allocation preconditions for `$expr_alloc_node` / `$expr_intern` miss paths. -/
structure ExprAllocReady {m g envV lctx} (A : ArenaValid m g envV lctx) : Prop where
  hfmaxAll : ∀ e, A.exprValid e → FmaxBitInv m e
  hidNe0 : g 3 ≠ 0
  hidLt : (g 3).toNat < exprMaxEntries
  hfresh : ∀ e, A.exprValid e → e.toNat < (g 3).toNat
  hconstList : ∀ e, A.exprValid e → ∀ n ls, A.denoteExpr e = .const n ls →
    let cLen := m.read32 (exprAddr e + 12)
    let bOff := m.read32 (exprAddr e + 8)
    cLen = 0 ∨ (0x2C ≤ bOff.toNat ∧ bOff.toNat + cLen.toNat * 4 ≤ (exprAddr (g 3)).toNat)
  hdeclList : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat →
    let did := m.read32 (envHtAddr slot)
    did ≠ 0 →
      let daddr := declAddr did
      let off := m.read32 (daddr + 8)
      let len := (m.read32 (daddr + 12)).toNat
      len = 0 ∨ (0x2C ≤ off.toNat ∧ off.toNat + len * 4 ≤ (exprAddr (g 3)).toNat)
  hInferFresh : ∀ s : UInt32, s.toNat < 16384 →
    let caddr := (0x36000000 : UInt32) + (s <<< 4)
    cacheEpochValid g (m.read32 (caddr + 12)) = true →
    m.read32 caddr ≠ g 3

/-- Transient-mode branch of `$expr_intern` (skipped in persistent mode `g 13 = 0x7FFFFFFF`). -/
def exprInternTransientBranch : List Instr :=
  [.globalGet 22, .localSet 10, .localGet 5, .localGet 10, .i32And, .localSet 11,
   .localGet 11, .i32Const 2, .i32Shl, .localSet 12,
   .localGet 12, .i32Load 2 893386752, .localSet 13,
   .localGet 13, .ifElse .empty
     [.localGet 13, .i32Const 4227858432, .i32And, .localGet 14, .i32Eq, .ifElse .empty
       [.localGet 13, .i32Const 67108863, .i32And, .localSet 15,
        .localGet 15, .localGet 0, .localGet 1, .localGet 2, .localGet 3, .localGet 4, .localGet 5, .call fid_expr_node_eq,
        .ifElse .empty [.i32Const 16, .i32Const 16, .i32Load 2 0, .i32Const 1, .i32Add, .i32Store 2 0, .localGet 15, .ret] []] [],
      .localGet 11, .i32Const 1, .i32Add, .localGet 10, .i32And, .localSet 11,
      .i32Const 893386752, .localGet 10, .localGet 14, .localGet 11,
      .localGet 0, .localGet 1, .localGet 2, .localGet 3, .localGet 4, .localGet 5, .call fid_expr_ht_probe_intern_simd, .localSet 15,
      .localGet 15, .i32Const 0, .i32GeS, .ifElse .empty
        [.i32Const 16, .i32Const 16, .i32Load 2 0, .i32Const 1, .i32Add, .i32Store 2 0, .localGet 15, .ret] [],
      .localGet 15, .i32Const 2147483647, .i32And, .localSet 12] [],
   .i32Const 1, .localSet 9,
   .localGet 0, .i32Const 1, .i32Eq, .localGet 0, .i32Const 4, .i32Eq, .i32Or, .ifElse .empty
     [.i32Const 0, .localSet 9]
     [.localGet 0, .i32Const 5, .i32Eq, .localGet 0, .i32Const 6, .i32Eq, .i32Or, .ifElse .empty
       [.localGet 2, .localGet 8, .i32LtU, .localGet 3, .localGet 8, .i32LtU, .i32And, .localSet 9]
       [.localGet 0, .i32Const 7, .i32Eq, .ifElse .empty
         [.localGet 2, .localGet 8, .i32LtU, .localGet 3, .localGet 8, .i32LtU, .localGet 4, .localGet 8, .i32LtU, .i32And, .i32And, .localSet 9]
         [.localGet 0, .i32Const 10, .i32Eq, .ifElse .empty
           [.localGet 3, .localGet 8, .i32LtU, .localSet 9]
           [.localGet 0, .i32Const 11, .i32Eq, .ifElse .empty
             [.localGet 1, .localGet 8, .i32LtU, .localSet 9] []]]]],
   .localGet 9, .ifElse .empty
     [.globalGet 19, .localSet 15, .localGet 5, .localGet 15, .i32And, .localSet 11,
      .localGet 11, .i32Const 2, .i32Shl, .i32Load 2 1140850688, .localSet 13,
      .localGet 13, .ifElse .empty
        [.localGet 13, .i32Const 4227858432, .i32And, .localGet 14, .i32Eq, .ifElse .empty
          [.localGet 13, .i32Const 67108863, .i32And, .localSet 16,
           .localGet 16, .localGet 0, .localGet 1, .localGet 2, .localGet 3, .localGet 4, .localGet 5, .call fid_expr_node_eq,
           .ifElse .empty [.i32Const 16, .i32Const 16, .i32Load 2 0, .i32Const 1, .i32Add, .i32Store 2 0, .localGet 16, .ret] []] [],
         .localGet 11, .i32Const 1, .i32Add, .localGet 15, .i32And, .localSet 11,
         .i32Const 1140850688, .localGet 15, .localGet 14, .localGet 11,
         .localGet 0, .localGet 1, .localGet 2, .localGet 3, .localGet 4, .localGet 5, .call fid_expr_ht_probe_intern_simd, .localSet 16,
         .localGet 16, .i32Const 0, .i32GeS, .ifElse .empty
           [.i32Const 16, .i32Const 16, .i32Load 2 0, .i32Const 1, .i32Add, .i32Store 2 0, .localGet 16, .ret] []] []] [],
   .localGet 0, .localGet 1, .localGet 2, .localGet 3, .localGet 4, .localGet 5, .localGet 6, .localGet 7, .call FuncId.expr_alloc_node, .localSet 16,
   .localGet 16, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
   .localGet 8, .globalGet 3, .call fid_expr_span_count, .i32Const 1, .i32Shl, .localGet 10, .i32GeU,
   .localGet 10, .i32Const 2097151, .i32LtU, .i32And, .ifElse .empty
     [.call fid_rehash_expr_tmp_ht]
     [.localGet 12, .localGet 14, .localGet 16, .i32Or, .i32Store 2 893386752],
   .localGet 16, .ret]

/-- Persistent-mode body of `$expr_intern`. -/
def exprInternPersistentInstrs : List Instr :=
  [.globalGet 19, .localSet 10, .localGet 5, .localGet 10, .i32And, .localSet 11,
   .localGet 11, .i32Const 2, .i32Shl, .localSet 12,
   .localGet 12, .i32Load 2 1140850688, .localSet 13,
   .localGet 13, .ifElse .empty
     [.localGet 13, .i32Const 4227858432, .i32And, .localGet 14, .i32Eq, .ifElse .empty
       [.localGet 13, .i32Const 67108863, .i32And, .localSet 15,
        .localGet 15, .localGet 0, .localGet 1, .localGet 2, .localGet 3, .localGet 4, .localGet 5, .call fid_expr_node_eq,
        .ifElse .empty [.i32Const 16, .i32Const 16, .i32Load 2 0, .i32Const 1, .i32Add, .i32Store 2 0, .localGet 15, .ret] []] [],
      .localGet 11, .i32Const 1, .i32Add, .localGet 10, .i32And, .localSet 11,
      .i32Const 1140850688, .localGet 10, .localGet 14, .localGet 11,
      .localGet 0, .localGet 1, .localGet 2, .localGet 3, .localGet 4, .localGet 5, .call fid_expr_ht_probe_intern_simd, .localSet 15,
      .localGet 15, .i32Const 0, .i32GeS, .ifElse .empty
        [.i32Const 16, .i32Const 16, .i32Load 2 0, .i32Const 1, .i32Add, .i32Store 2 0, .localGet 15, .ret] [],
      .localGet 15, .i32Const 2147483647, .i32And, .localSet 12] [],
   .localGet 0, .localGet 1, .localGet 2, .localGet 3, .localGet 4, .localGet 5, .localGet 6, .localGet 7, .call FuncId.expr_alloc_node, .localSet 16,
   .localGet 16, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
   .globalGet 3, .call fid_expr_live_count,
   .localGet 10, .localGet 10, .i32Const 2, .i32ShrU, .i32Sub, .i32GeU,
   .localGet 10, .i32Const 16777215, .i32LtU, .i32And, .ifElse .empty
     [.call fid_rehash_expr_ht]
     [.localGet 12, .localGet 14, .localGet 16, .i32Or, .i32Store 2 1140850688],
   .localGet 16]

def exprInternInstrs : List Instr :=
  [.localGet 5, .i32Const 4227858432, .i32And, .localSet 14,
   .globalGet 13, .localSet 8, .localGet 8, .i32Const 2147483647, .i32Ne,
   .ifElse .empty exprInternTransientBranch []] ++ exprInternPersistentInstrs

set_option maxRecDepth 16384 in
theorem decode_spec_55 :
    Decode.decodeBody spec_55.rawBytes = some ⟨9, exprInternInstrs⟩ := rfl

/-- Persistent hash-table slot index for hash `h` and mask `mask`. -/
def exprHtSlotIdx (h mask : UInt32) : UInt32 :=
  h &&& mask


private theorem exprHtSlotIdx_lt (h mask : UInt32) (hmask : mask.toNat ≤ 16777215) :
    (exprHtSlotIdx h mask).toNat < 67108863 := by
  unfold exprHtSlotIdx
  have hle : (h &&& mask).toNat ≤ mask.toNat := by
    rw [UInt32.toNat_and]; exact Nat.and_le_right
  omega

private theorem exprHtSlot_shl2_toNat (idx : UInt32) (hLt : idx.toNat < 67108863) :
    (idx <<< (2 &&& 31)).toNat = idx.toNat * 4 := by
  have h2 : (2 : UInt32) &&& 31 = 2 := by decide
  rw [h2, UInt32.toNat_shiftLeft]
  have h2n : (2 : UInt32).toNat % 32 = 2 := by decide
  rw [h2n, Nat.shiftLeft_eq]; simp only [Nat.pow_succ, Nat.pow_zero]
  rw [Nat.mod_eq_of_lt (by omega)]

/-- Helper: in persistent mode (`g 13 = 2147483647`), `$expr_intern` skips `exprInternTransientBranch`
    and enters `exprInternPersistentInstrs` with `local 14 = h &&& 4227858432` and `local 8 = 2147483647`. -/
private theorem wp_expr_intern_pers {env : ModuleEnv} {Q}
    {tag a b c d h lbr flags : UInt32} {g : Nat → UInt32} {m : ByteMem}
    (hPers : g 13 = 2147483647)
    (hRest : WasmWP env exprInternPersistentInstrs
      ⟨setAt (setAt (initLocals [tag, a, b, c, d, h, lbr, flags]) 14 (h &&& 4227858432)) 8 2147483647, g, m, []⟩ Q) :
    WasmWP env exprInternInstrs ⟨initLocals [tag, a, b, c, d, h, lbr, flags], g, m, []⟩ Q := by
  unfold exprInternInstrs
  simp only [List.cons_append, List.nil_append]
  apply wp_localGet; apply wp_i32Const; apply wp_i32And; apply wp_localSet
  apply wp_globalGet; apply wp_localSet; apply wp_localGet; apply wp_i32Const; apply wp_i32Ne
  apply wp_ifElse_false (by simp [setAt, initLocals, hPers, Wasm.boolToU32])
  apply wp_nil
  simpa [setAt, initLocals, hPers] using hRest

/-- Tail of persistent-mode `$expr_intern` starting at the `entry != 0` branch. -/
def exprInternPersistentTail : List Instr :=
  [.ifElse .empty
     [.localGet 13, .i32Const 4227858432, .i32And, .localGet 14, .i32Eq, .ifElse .empty
       [.localGet 13, .i32Const 67108863, .i32And, .localSet 15,
        .localGet 15, .localGet 0, .localGet 1, .localGet 2, .localGet 3, .localGet 4, .localGet 5, .call fid_expr_node_eq,
        .ifElse .empty [.i32Const 16, .i32Const 16, .i32Load 2 0, .i32Const 1, .i32Add, .i32Store 2 0, .localGet 15, .ret] []] [],
      .localGet 11, .i32Const 1, .i32Add, .localGet 10, .i32And, .localSet 11,
      .i32Const 1140850688, .localGet 10, .localGet 14, .localGet 11,
      .localGet 0, .localGet 1, .localGet 2, .localGet 3, .localGet 4, .localGet 5, .call fid_expr_ht_probe_intern_simd, .localSet 15,
      .localGet 15, .i32Const 0, .i32GeS, .ifElse .empty
        [.i32Const 16, .i32Const 16, .i32Load 2 0, .i32Const 1, .i32Add, .i32Store 2 0, .localGet 15, .ret] [],
      .localGet 15, .i32Const 2147483647, .i32And, .localSet 12] [],
   .localGet 0, .localGet 1, .localGet 2, .localGet 3, .localGet 4, .localGet 5, .localGet 6, .localGet 7, .call FuncId.expr_alloc_node, .localSet 16,
   .localGet 16, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
   .globalGet 3, .call fid_expr_live_count,
   .localGet 10, .localGet 10, .i32Const 2, .i32ShrU, .i32Sub, .i32GeU,
   .localGet 10, .i32Const 16777215, .i32LtU, .i32And, .ifElse .empty
     [.call fid_rehash_expr_ht]
     [.localGet 12, .localGet 14, .localGet 16, .i32Or, .i32Store 2 1140850688],
   .localGet 16]

/-- Shared prefix lemma for persistent-mode `$expr_intern`: computes `slotIdx`, `slotOff`, and `entry`,
    leaving `[entry]` on the stack ready for `exprInternPersistentTail`. -/
private theorem wp_expr_intern_slot {env : ModuleEnv} {Q}
    {tag a b c d h lbr flags : UInt32} {g : Nat → UInt32} {m : ByteMem}
    (hPers : g 13 = 2147483647)
    (hMask : (g 19).toNat ≤ 16777215)
    (hmem : Kernel.memSizeBytes ≤ m.sizeBytes)
    (hRest : ∀ loc : Nat → UInt32,
      loc 0 = tag → loc 1 = a → loc 2 = b → loc 3 = c → loc 4 = d →
      loc 5 = h → loc 6 = lbr → loc 7 = flags →
      loc 10 = g 19 →
      loc 12 = (exprHtSlotIdx h (g 19)) <<< 2 →
      loc 13 = m.read32 (((exprHtSlotIdx h (g 19)) <<< 2) + 1140850688) →
      loc 14 = h &&& 4227858432 →
      WasmWP env exprInternPersistentTail ⟨loc, g, m, [m.read32 (((exprHtSlotIdx h (g 19)) <<< 2) + 1140850688)]⟩ Q) :
    WasmWP env exprInternInstrs ⟨initLocals [tag, a, b, c, d, h, lbr, flags], g, m, []⟩ Q := by
  have hIdxLt := exprHtSlotIdx_lt h (g 19) hMask
  have h2 : (2 : UInt32) &&& 31 = 2 := by decide
  have hSh2 : ((exprHtSlotIdx h (g 19)) <<< 2).toNat = (exprHtSlotIdx h (g 19)).toNat * 4 := by
    rw [← h2]; exact exprHtSlot_shl2_toNat (exprHtSlotIdx h (g 19)) hIdxLt
  have hSlotBnd : ((exprHtSlotIdx h (g 19)) <<< 2).toNat + (1140850688 : UInt32).toNat < 2 ^ 32 ∧
      ((exprHtSlotIdx h (g 19)) <<< 2).toNat + (1140850688 : UInt32).toNat + 4 ≤ m.sizeBytes := by
    rw [hSh2]; have : (1140850688 : UInt32).toNat = 0x44000000 := rfl
    unfold Kernel.memSizeBytes at hmem; omega
  have hIdxEq : exprHtSlotIdx h (g 19) = h &&& g 19 := rfl
  apply wp_expr_intern_pers hPers
  unfold exprInternPersistentInstrs
  apply wp_globalGet; apply wp_localSet; apply wp_localGet; apply wp_localGet; apply wp_i32And; apply wp_localSet
  apply wp_localGet; apply wp_i32Const; apply wp_i32Shl; apply wp_localSet
  apply wp_localGet
  apply Wasm.VCG.wp_i32Load_add
  · simp only [setAt, initLocals, h2, show ((12 : Nat) == 12) = true by decide,
               show ((11 : Nat) == 11) = true by decide, show ((5 : Nat) == 14) = false by decide,
               show ((5 : Nat) == 8) = false by decide, show ((5 : Nat) == 10) = false by decide,
               show ((10 : Nat) == 10) = true by decide, Bool.false_eq_true, ↓reduceIte,
               List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    rw [← hIdxEq]; exact hSlotBnd.1
  · simp only [setAt, initLocals, h2, show ((12 : Nat) == 12) = true by decide,
               show ((11 : Nat) == 11) = true by decide, show ((5 : Nat) == 14) = false by decide,
               show ((5 : Nat) == 8) = false by decide, show ((5 : Nat) == 10) = false by decide,
               show ((10 : Nat) == 10) = true by decide, Bool.false_eq_true, ↓reduceIte,
               List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    rw [← hIdxEq]; exact hSlotBnd.2
  apply wp_localSet; apply wp_localGet
  let loc2 := setAt (setAt (setAt (setAt (setAt (setAt (initLocals [tag, a, b, c, d, h, lbr, flags])
      14 (h &&& 4227858432)) 8 2147483647) 10 (g 19)) 11 (h &&& g 19))
      12 ((h &&& g 19) <<< (2 &&& 31))) 13
      (m.read32 ((h &&& g 19) <<< (2 &&& 31) + 1140850688))
  have hRes := hRest loc2 (by simp [loc2, setAt, initLocals]) (by simp [loc2, setAt, initLocals]) (by simp [loc2, setAt, initLocals])
    (by simp [loc2, setAt, initLocals]) (by simp [loc2, setAt, initLocals]) (by simp [loc2, setAt, initLocals])
    (by simp [loc2, setAt, initLocals]) (by simp [loc2, setAt, initLocals]) (by simp [loc2, setAt])
    (by simp [loc2, setAt, initLocals, hIdxEq, h2]) (by simp [loc2, setAt, initLocals, hIdxEq, h2]) (by simp [loc2, setAt])
  have hStk : loc2 13 = m.read32 (exprHtSlotIdx h (g 19) <<< 2 + 1140850688) := by simp [loc2, setAt, initLocals, hIdxEq, h2]
  have hW : ∀ x, x = m.read32 (exprHtSlotIdx h (g 19) <<< 2 + 1140850688) →
      WasmWP env exprInternPersistentTail ⟨loc2, g, m, [x]⟩ Q := by rintro _ rfl; exact hRes
  exact hW _ hStk

/-- Positive equality triple for `$expr_node_eq` (func 51): when all 6 fields match, returns `1`. -/
private theorem expr_node_eq_true_triple (env : ModuleEnv) {m g envV lctx} (A : ArenaValid m g envV lctx)
    (cur tag a b c d h lbr flags : UInt32) {newExpr : VExpr}
    (hcur : A.exprValid cur) (hspec : ValidNewExpr A tag a b c d lbr flags newExpr)
    (hH : m.read32 (exprAddr cur + 20) = h) (hT : m.read32 (exprAddr cur) = tag)
    (hA : m.read32 (exprAddr cur + 4) = a) (hB : m.read32 (exprAddr cur + 8) = b)
    (hC : m.read32 (exprAddr cur + 12) = c) (hD : m.read32 (exprAddr cur + 16) = d) :
    WasmTriple env
      (fun st => st = ⟨initLocals [cur, tag, a, b, c, d, h], g, m, []⟩)
      exprNodeEqInstrs
      (FuncPost (fun st' => st'.stack = [1] ∧ st'.globals = g ∧ st'.mem = m)) := by
  have hlt := A.expr_valid_lt cur hcur
  have hmem := A.mem_size
  have hsh := expr_shl5_toNat cur hlt
  have hmaskZero : (((1 : UInt32) <<< (tag &&& 31)) &&& 776) = 0 := by
    rcases hspec with
      ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
      ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have hbd : ∀ off : UInt32, off.toNat ≤ 0x06800014 →
      (cur <<< (5 &&& 31)).toNat + off.toNat < 2 ^ 32 ∧
      (cur <<< (5 &&& 31)).toNat + off.toNat + 4 ≤ m.sizeBytes := by
    intro off hoff; rw [hsh]; unfold exprMaxEntries Kernel.memSizeBytes at *; omega
  have h5 : (5 : UInt32) &&& 31 = 5 := by decide
  have h0 : (cur <<< 5) + 109051904 = exprAddr cur := by simpa using expr_off_comm5 cur 0 hlt (by decide)
  have h4 : (cur <<< 5) + 109051908 = exprAddr cur + 4 := expr_off_comm5 cur 4 hlt (by decide)
  have h8 : (cur <<< 5) + 109051912 = exprAddr cur + 8 := expr_off_comm5 cur 8 hlt (by decide)
  have h12 : (cur <<< 5) + 109051916 = exprAddr cur + 12 := expr_off_comm5 cur 12 hlt (by decide)
  have h16 : (cur <<< 5) + 109051920 = exprAddr cur + 16 := expr_off_comm5 cur 16 hlt (by decide)
  have h20 : (cur <<< 5) + 109051924 = exprAddr cur + 20 := expr_off_comm5 cur 20 hlt (by decide)
  rintro _ rfl; unfold exprNodeEqInstrs FuncPost
  apply wp_localGet; apply wp_i32Const; apply wp_i32Shl; apply wp_localSet
  apply wp_localGet
  apply Wasm.VCG.wp_i32Load_add (by simp [setAt, initLocals]; exact (hbd 109051924 (by decide)).1)
    (by simp [setAt, initLocals]; exact (hbd 109051924 (by decide)).2)
  apply wp_localGet; apply wp_i32Ne
  apply wp_ifElse_false (by simp [setAt, initLocals, h5, h20, hH, Wasm.boolToU32])
  apply wp_nil; apply wp_localGet
  apply Wasm.VCG.wp_i32Load_add (by simp [setAt, initLocals]; exact (hbd 109051904 (by decide)).1)
    (by simp [setAt, initLocals]; exact (hbd 109051904 (by decide)).2)
  apply wp_localGet; apply wp_i32Ne
  apply wp_ifElse_false (by simp [setAt, initLocals, h5, h0, hT, Wasm.boolToU32])
  apply wp_nil; apply wp_i32Const; apply wp_localGet; apply wp_i32Shl; apply wp_i32Const; apply wp_i32And; apply wp_i32Eqz
  apply wp_ifElse_true (by simp [setAt, initLocals, hmaskZero, Wasm.boolToU32])
  wasm_vcg
  · exact (hbd 109051908 (by decide)).1
  · exact (hbd 109051908 (by decide)).2
  · exact (hbd 109051912 (by decide)).1
  · exact (hbd 109051912 (by decide)).2
  · exact (hbd 109051916 (by decide)).1
  · exact (hbd 109051916 (by decide)).2
  · exact (hbd 109051920 (by decide)).1
  · exact (hbd 109051920 (by decide)).2
  · simp [h5, h4, h8, h12, h16, hA, hB, hC, hD, Wasm.boolToU32]

set_option maxRecDepth 8192 in
/-- Persistent-mode slot-0 HIT Hoare triple for `$expr_intern` (func 55). -/
theorem expr_intern_hit_triple {m g envV lctx} (A : ArenaValid m g envV lctx)
    (tag a b c d h lbr flags : UInt32) {newExpr : VExpr}
    (hspec : ValidNewExpr A tag a b c d lbr flags newExpr)
    (hPers : g 13 = 2147483647)
    (hMask : (g 19).toNat ≤ 16777215)
    (hHit : let slotOff := (exprHtSlotIdx h (g 19)) <<< 2
            let entry := m.read32 (slotOff + 0x44000000)
            let cand := entry &&& 67108863
            entry ≠ 0 ∧ (entry &&& 4227858432) = (h &&& 4227858432) ∧
            A.exprValid cand ∧
            m.read32 (exprAddr cand + 20) = h ∧
            m.read32 (exprAddr cand) = tag ∧
            m.read32 (exprAddr cand + 4) = a ∧
            m.read32 (exprAddr cand + 8) = b ∧
            m.read32 (exprAddr cand + 12) = c ∧
            m.read32 (exprAddr cand + 16) = d) :
    let cand := (m.read32 (((exprHtSlotIdx h (g 19)) <<< 2) + 0x44000000)) &&& 67108863
    WasmTriple allKernelEnv
      (fun st => st = ⟨initLocals [tag, a, b, c, d, h, lbr, flags], g, m, []⟩)
      exprInternInstrs
      (FuncPost (fun st' =>
        st'.stack = [cand] ∧ st'.globals = g ∧
        Modifies ExprHitModRegion (fun _ => False) ⟨initLocals [tag, a, b, c, d, h, lbr, flags], g, m, []⟩ st' ∧
        A.exprValid cand ∧ A.denoteExpr cand = newExpr)) := by
  have hmem := A.mem_size
  have hcall51 : allKernelEnv 51 = some spec_51 := rfl
  have h16Bnd : (16 : UInt32).toNat + (0 : UInt32).toNat < 2 ^ 32 ∧
      (16 : UInt32).toNat + (0 : UInt32).toNat + 4 ≤ m.sizeBytes := by
    unfold Kernel.memSizeBytes at hmem; simp only [UInt32.toNat_ofNat]; omega
  obtain ⟨hNe0, hTagEq, hCandV, hH, hT, hA, hB, hC, hD⟩ := hHit
  have hDen := denoteExpr_eq_of_fields A hCandV hspec hT hA hB hC hD
  dsimp only; rintro _ rfl
  apply wp_expr_intern_slot hPers hMask hmem
  intro loc hl0 hl1 hl2 hl3 hl4 hl5 _ _ _ _ hl13 hl14
  unfold exprInternPersistentTail FuncPost
  apply wp_ifElse_true (by simpa [bne_iff_ne] using hNe0)
  apply wp_localGet; apply wp_i32Const; apply wp_i32And; apply wp_localGet; apply wp_i32Eq
  apply wp_ifElse_true (by simp [hl13, hl14, hTagEq, Wasm.boolToU32])
  apply wp_localGet; apply wp_i32Const; apply wp_i32And; apply wp_localSet
  apply wp_localGet; apply wp_localGet; apply wp_localGet; apply wp_localGet
  apply wp_localGet; apply wp_localGet; apply wp_localGet
  wasm_call hcall51 decode_spec_51
    (expr_node_eq_true_triple allKernelEnv A _ tag a b c d h lbr flags hCandV hspec hH hT hA hB hC hD)
  · simp [setAt, hl0, hl1, hl2, hl3, hl4, hl5, hl13]
  · intro st1 ⟨hstk1, hg1, hm1⟩
    refine ⟨[1], by rw [hstk1]; rfl, ?_⟩
    rw [hg1, hm1]
    apply wp_ifElse_true (by decide)
    apply wp_i32Const; apply wp_i32Const
    apply Wasm.VCG.wp_i32Load_add h16Bnd.1 h16Bnd.2
    apply wp_i32Const; apply wp_i32Add
    apply Wasm.VCG.wp_i32Store0 (by unfold Kernel.memSizeBytes at hmem; simp only [UInt32.toNat_ofNat]; omega)
    intro m1 hm1s
    apply wp_localGet; apply wp_ret
    refine ⟨Or.inr rfl, by simp [setAt, hl13], rfl, ?_, hCandV, hDen⟩
    refine ⟨ByteMem.store32_sizeBytes hm1s, ?_, fun _ _ => rfl⟩
    intro x hx
    exact ByteMem.read8_store32_disjoint (a := x) hm1s (by simp only [UInt32.toNat_ofNat]; omega)
      (by simp only [UInt32.toNat_ofNat]; unfold ExprHitModRegion at hx; omega)

/-- **Flagship A0 Theorem (`$expr_intern` HIT)**: Real compiled `spec_55` bytecode over `ByteMem`
    on a persistent HT slot-0 hit returns the existing valid node denoting `newExpr` and preserves `ArenaValid`. -/
theorem expr_intern_hit_sound {m g envV lctx} (A : ArenaValid m g envV lctx)
    (tag a b c d h lbr flags res : UInt32) (fuel : Nat) (g' : Nat → UInt32) (m' : ByteMem)
    {newExpr : VExpr}
    (hspec : ValidNewExpr A tag a b c d lbr flags newExpr)
    (hPers : g 13 = 2147483647)
    (hMask : (g 19).toNat ≤ 16777215)
    (hHit : let slotOff := (exprHtSlotIdx h (g 19)) <<< 2
            let entry := m.read32 (slotOff + 0x44000000)
            let cand := entry &&& 67108863
            entry ≠ 0 ∧ (entry &&& 4227858432) = (h &&& 4227858432) ∧
            A.exprValid cand ∧
            m.read32 (exprAddr cand + 20) = h ∧
            m.read32 (exprAddr cand) = tag ∧
            m.read32 (exprAddr cand + 4) = a ∧
            m.read32 (exprAddr cand + 8) = b ∧
            m.read32 (exprAddr cand + 12) = c ∧
            m.read32 (exprAddr cand + 16) = d)
    (hExec : byteExecRaw allKernelEnv fuel spec_55.rawBytes
               [tag, a, b, c, d, h, lbr, flags] g m = some ([res], g', m')) :
    g' = g ∧
    ∃ A' : ArenaValid m' g' envV lctx,
      A'.exprValid res ∧ A'.denoteExpr res = newExpr ∧
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr ∧
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel := by
  have ⟨st', hstk, hg, hm, hst0, hg0, hmod, hcV, hcDen⟩ :=
    byteExecRaw_partial_of_triple decode_spec_55
      (expr_intern_hit_triple A tag a b c d h lbr flags hspec hPers hMask hHit) rfl hExec
  rw [hst0] at hstk; cases hstk
  rw [hg0] at hg; subst hg; subst hm
  have hmod' : Modifies ExprHitModRegion (fun _ => False)
      ⟨fun _ => 0, g, m, []⟩ ⟨fun _ => 0, g, st'.mem, []⟩ :=
    ⟨hmod.1, hmod.2.1, fun _ _ => rfl⟩
  let A' : ArenaValid st'.mem g envV lctx := ArenaValid.of_hit_mod A hmod'
  refine ⟨rfl, A', hcV, hcDen, rfl, rfl, rfl, rfl⟩

/-- Memory region modified by `$expr_intern` on a persistent miss:
    `ExprNodeModRegion id` plus persistent Expr HT `[0x44000000, 0x54000000)`.
    Strictly disjoint from L1 BVar/Sort caches `[0x35201000, 0x35202000)`. -/
def ExprInternModRegion (id : UInt32) (a : Nat) : Prop :=
  ExprNodeModRegion id a ∨ (0x44000000 ≤ a ∧ a < 0x54000000)

theorem exprInternMod_sub_allocMod (id : UInt32) (a : Nat)
    (h : ExprInternModRegion id a) : ExprAllocModRegion id a := by
  rcases h with hN | hHT
  · exact exprNodeMod_sub_allocMod id a hN
  · unfold ExprAllocModRegion; omega

set_option maxRecDepth 8192 in
/-- Persistent-mode slot-0 MISS / INSERT Hoare triple for `$expr_intern` (func 55).
    Proves the real allocation + hash-table insertion path: calls `$expr_alloc_node`,
    verifies no rehash is triggered via `$expr_live_count`, writes `(h &&& 0xFC000000) ||| id`
    into `exprHtBase + slotOff`, and returns `id = g 3`. -/
theorem expr_intern_miss_triple {m g envV lctx} (A : ArenaValid m g envV lctx)
    (tag a b c d h lbr flags : UInt32) {newExpr : VExpr}
    (hspec : ValidNewExpr A tag a b c d lbr flags newExpr)
    (hReady : ExprAllocReady A)
    (hPers : g 13 = 2147483647)
    (hMask : (g 19).toNat ≤ 16777215)
    (hEmpty : m.read32 (((exprHtSlotIdx h (g 19)) <<< 2) + 0x44000000) = 0)
    (hNoRehash : (g 19).toNat = 16777215 ∨ (g 3 + 1).toNat < (g 19 - (g 19 >>> 2)).toNat) :
    let id := g 3
    WasmTriple allKernelEnv
      (fun st => st = ⟨initLocals [tag, a, b, c, d, h, lbr, flags], g, m, []⟩)
      exprInternInstrs
      (FuncPost (fun st' =>
        st'.stack = [id] ∧ st'.globals = setAt g 3 (id + 1) ∧
        Modifies (ExprInternModRegion id) (fun i => i = 3)
          ⟨initLocals [tag, a, b, c, d, h, lbr, flags], g, m, []⟩ st' ∧
        st'.mem.read32 (exprAddr id) = tag ∧
        st'.mem.read32 (exprAddr id + 4) = a ∧
        st'.mem.read32 (exprAddr id + 8) = b ∧
        st'.mem.read32 (exprAddr id + 12) = c ∧
        st'.mem.read32 (exprAddr id + 16) = d ∧
        (st'.mem.read32 (exprAddr id + 24)).toNat = newExpr.looseBVarRange ∧
        FmaxBitInv st'.mem id ∧
        ((st'.mem.read32 (exprAddr id + 28) &&& 1) != 0) = newExpr.containsFVar ∧
        exprHasLpBit st'.mem id = newExpr.hasLevelParam ∧
        (∀ e : UInt32, e.toNat < exprMaxEntries → e ≠ id → exprHasLpBit st'.mem e = exprHasLpBit m e))) := by
  have hmem := A.mem_size
  have hcall52 : allKernelEnv 52 = some spec_52 := rfl
  have hcall44 : allKernelEnv 44 = some spec_44 := rfl
  have hidLt := hReady.hidLt
  have hIdxLt := exprHtSlotIdx_lt h (g 19) hMask
  have hSh := exprHtSlot_shl2_toNat (exprHtSlotIdx h (g 19)) hIdxLt
  have h2 : (2 : UInt32) &&& 31 = 2 := by decide
  have hSh2 : ((exprHtSlotIdx h (g 19)) <<< 2).toNat = (exprHtSlotIdx h (g 19)).toNat * 4 := by
    rw [← h2]; exact hSh
  have hSlotBnd : ((exprHtSlotIdx h (g 19)) <<< 2).toNat + (1140850688 : UInt32).toNat < 2 ^ 32 ∧
      ((exprHtSlotIdx h (g 19)) <<< 2).toNat + (1140850688 : UInt32).toNat + 4 ≤ m.sizeBytes := by
    rw [hSh2]; have : (1140850688 : UInt32).toNat = 0x44000000 := rfl
    unfold Kernel.memSizeBytes at hmem; omega
  have hLive : (if (0x02E00000 : UInt32) ≤ g 3 + 1 then (g 3 + 1) - 0x01280020
                else if (0x02140000 : UInt32) ≤ g 3 + 1 then (g 3 + 1) - 0x00B40010 else g 3 + 1) = g 3 + 1 := by
    have hsum : (g 3 + 1).toNat = (g 3).toNat + 1 := by
      rw [UInt32.toNat_add]; have : (1 : UInt32).toNat = 1 := rfl
      unfold exprMaxEntries at hidLt; omega
    have hnot1 : ¬ ((0x02E00000 : UInt32) ≤ g 3 + 1) := by
      rw [UInt32.le_iff_toNat_le, hsum]; unfold exprMaxEntries at hidLt; simp only [UInt32.toNat_ofNat]; omega
    have hnot2 : ¬ ((0x02140000 : UInt32) ≤ g 3 + 1) := by
      rw [UInt32.le_iff_toNat_le, hsum]; unfold exprMaxEntries at hidLt; simp only [UInt32.toNat_ofNat]; omega
    simp [hnot1, hnot2]
  have hRehashFalse : (Wasm.boolToU32 (decide (g 19 - g 19 >>> (2 &&& 31) ≤ g 3 + 1)) &&&
      Wasm.boolToU32 (decide (g 19 < 16777215))) = 0 := by
    have h2' : (2 : UInt32) &&& 31 = 2 := by decide
    rw [h2']
    rcases hNoRehash with hEq | hLt
    · have hnot : ¬ (g 19 < 16777215) := by
        rw [UInt32.lt_iff_toNat_lt]; simp only [UInt32.toNat_ofNat]; omega
      simp [hnot, Wasm.boolToU32]
    · have hnot : ¬ (g 19 - g 19 >>> 2 ≤ g 3 + 1) := by
        rw [UInt32.le_iff_toNat_le]; omega
      simp [hnot, Wasm.boolToU32]
  have hIdAddr := exprAddr_toNat (g 3) hidLt
  have hCont : ∀ (slotOff : UInt32),
      slotOff.toNat + 4 ≤ 0x10000000 →
      ∀ st1 : ByteState, ∀ m2 : ByteMem,
        st1.mem.store32 (slotOff + 1140850688) ((h &&& 4227858432) ||| g 3) = some m2 →
        (st1.stack = [g 3] ∧ st1.globals = setAt g 3 (g 3 + 1) ∧
         Modifies (ExprNodeModRegion (g 3)) (fun i => i = 3)
           ⟨initLocals [tag, a, b, c, d, h, lbr, flags], g, m, []⟩ st1 ∧
         st1.mem.read32 (exprAddr (g 3)) = tag ∧
         st1.mem.read32 (exprAddr (g 3) + 4) = a ∧
         st1.mem.read32 (exprAddr (g 3) + 8) = b ∧
         st1.mem.read32 (exprAddr (g 3) + 12) = c ∧
         st1.mem.read32 (exprAddr (g 3) + 16) = d ∧
         (st1.mem.read32 (exprAddr (g 3) + 24)).toNat = newExpr.looseBVarRange ∧
         FmaxBitInv st1.mem (g 3) ∧
         ((st1.mem.read32 (exprAddr (g 3) + 28) &&& 1) != 0) = newExpr.containsFVar ∧
         exprHasLpBit st1.mem (g 3) = newExpr.hasLevelParam ∧
         (∀ e : UInt32, e.toNat < exprMaxEntries → e ≠ g 3 → exprHasLpBit st1.mem e = exprHasLpBit m e)) →
        Modifies (ExprInternModRegion (g 3)) (fun i => i = 3)
          ⟨initLocals [tag, a, b, c, d, h, lbr, flags], g, m, []⟩ ⟨st1.locals, st1.globals, m2, [g 3]⟩ ∧
        m2.read32 (exprAddr (g 3)) = tag ∧
        m2.read32 (exprAddr (g 3) + 4) = a ∧
        m2.read32 (exprAddr (g 3) + 8) = b ∧
        m2.read32 (exprAddr (g 3) + 12) = c ∧
        m2.read32 (exprAddr (g 3) + 16) = d ∧
        (m2.read32 (exprAddr (g 3) + 24)).toNat = newExpr.looseBVarRange ∧
        FmaxBitInv m2 (g 3) ∧
        ((m2.read32 (exprAddr (g 3) + 28) &&& 1) != 0) = newExpr.containsFVar ∧
        exprHasLpBit m2 (g 3) = newExpr.hasLevelParam ∧
        (∀ e : UInt32, e.toNat < exprMaxEntries → e ≠ g 3 → exprHasLpBit m2 e = exprHasLpBit m e) := by
    intro slotOff hSLt st1 m2 hm2s ⟨_, hg1, hmod1, ht1, ha1, hb1, hc1, hd1, hlbr1, hf1, hfv1, hlp1, hlpO1⟩
    have hWAddr : (slotOff + 1140850688).toNat = slotOff.toNat + 0x44000000 := by
      rw [UInt32.toNat_add]; have : (1140850688 : UInt32).toNat = 0x44000000 := rfl; omega
    have hDisjNode : ∀ off : UInt32, off.toNat ≤ 28 →
        m2.read32 (exprAddr (g 3) + off) = st1.mem.read32 (exprAddr (g 3) + off) := by
      intro off hoff
      have hA : (exprAddr (g 3) + off).toNat = 0x06800000 + (g 3).toNat * 32 + off.toNat := by
        rw [UInt32.toNat_add, hIdAddr]; unfold exprMaxEntries at hidLt; omega
      exact ByteMem.read32_store32_disjoint hm2s (by rw [hWAddr]; omega)
        (by rw [hA]; unfold exprMaxEntries at hidLt; omega)
        (Or.inr (by rw [hA, hWAddr]; unfold exprMaxEntries at hidLt; omega))
    have hDisjLp : ∀ e : UInt32, e.toNat < exprMaxEntries →
        exprHasLpBit m2 e = exprHasLpBit st1.mem e := by
      intro e he; unfold exprHasLpBit
      have hLpAddr : ((0x62000000 : UInt32) + (e >>> 3)).toNat = 0x62000000 + e.toNat / 8 := by
        rw [UInt32.toNat_add, UInt32.toNat_shiftRight]
        have h3 : (3 : UInt32).toNat % 32 = 3 := by decide
        have hbase : (0x62000000 : UInt32).toNat = 0x62000000 := rfl
        rw [h3, hbase, Nat.shiftRight_eq_div_pow]; unfold exprMaxEntries at he; omega
      have hr8 : m2.read8 ((0x62000000 : UInt32) + (e >>> 3)) = st1.mem.read8 ((0x62000000 : UInt32) + (e >>> 3)) :=
        ByteMem.read8_store32_disjoint hm2s (by rw [hWAddr]; omega)
          (by rw [hLpAddr, hWAddr]; omega)
      rw [hr8]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨by rw [ByteMem.store32_sizeBytes hm2s]; exact hmod1.1, ?_, fun i hi => hmod1.2.2 i hi⟩
      intro x hx
      have hDisjX : x.toNat < (slotOff + 1140850688).toNat ∨ (slotOff + 1140850688).toNat + 4 ≤ x.toNat := by
        by_cases h1 : x.toNat < (slotOff + 1140850688).toNat
        · exact Or.inl h1
        · right
          by_cases h2 : (slotOff + 1140850688).toNat + 4 ≤ x.toNat
          · exact h2
          · exfalso; apply hx; exact Or.inr (by rw [hWAddr] at *; omega)
      rw [ByteMem.read8_store32_disjoint (a := x) hm2s (by rw [hWAddr]; omega) hDisjX]
      exact hmod1.2.1 x (fun hN => hx (Or.inl hN))
    · rw [← UInt32.add_zero (exprAddr (g 3)), hDisjNode 0 (by decide)]; simpa using ht1
    · rw [hDisjNode 4 (by decide)]; exact ha1
    · rw [hDisjNode 8 (by decide)]; exact hb1
    · rw [hDisjNode 12 (by decide)]; exact hc1
    · rw [hDisjNode 16 (by decide)]; exact hd1
    · rw [hDisjNode 24 (by decide)]; exact hlbr1
    · unfold FmaxBitInv; rw [hDisjNode 28 (by decide)]; exact hf1
    · rw [hDisjNode 28 (by decide)]; exact hfv1
    · rw [hDisjLp (g 3) hidLt]; exact hlp1
    · intro e he hne; rw [hDisjLp e he]; exact hlpO1 e he hne
  dsimp only; rintro _ rfl
  apply wp_expr_intern_slot hPers hMask hmem
  intro loc hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl10 hl12 _ hl14
  unfold exprInternPersistentTail FuncPost
  apply wp_ifElse_false (by simp [hEmpty])
  apply wp_nil
  apply wp_localGet; apply wp_localGet; apply wp_localGet; apply wp_localGet
  apply wp_localGet; apply wp_localGet; apply wp_localGet; apply wp_localGet
  wasm_call hcall52 decode_spec_52
    (expr_alloc_node_triple A tag a b c d h lbr flags hspec hReady.hfmaxAll hidLt)
  · simp [hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7]
  · intro st1 hst1
    refine ⟨[g 3], by rw [hst1.1]; rfl, ?_⟩
    rw [hst1.2.1]
    apply wp_localSet; apply wp_localGet; apply wp_i32Eqz
    apply wp_ifElse_false (by simp [setAt, hReady.hidNe0, Wasm.boolToU32])
    apply wp_nil; apply wp_globalGet
    wasm_call hcall44 decode_spec_44 (expr_live_count_triple allKernelEnv (g 3 + 1) (setAt g 3 (g 3 + 1)) st1.mem)
    · simp [setAt]
    · intro st2 ⟨hstk2, hg2, hm2⟩
      rw [hLive] at hstk2
      refine ⟨[g 3 + 1], by rw [hstk2]; rfl, ?_⟩
      rw [hg2, hm2]
      apply wp_localGet; apply wp_localGet; apply wp_i32Const; apply wp_i32ShrU
      apply wp_i32Sub; apply wp_i32GeU
      apply wp_localGet; apply wp_i32Const; apply wp_i32LtU; apply wp_i32And
      apply wp_ifElse_false (by
        simp only [setAt, hl10, show ((10 : Nat) == 16) = false by decide, Bool.false_eq_true, ↓reduceIte]
        rw [hRehashFalse]; rfl)
      apply wp_localGet; apply wp_localGet; apply wp_localGet; apply wp_i32Or
      apply Wasm.VCG.wp_i32Store_add (by simp [setAt, hl12]; exact hSlotBnd.1)
        (by simp [setAt, hl12, hst1.2.2.1.1]; exact hSlotBnd.2)
      intro m2 hm2s
      apply wp_nil; apply wp_localGet; apply wp_nil
      have hSLt : ((exprHtSlotIdx h (g 19)) <<< 2).toNat + 4 ≤ 0x10000000 := by omega
      simp only [setAt, hl12, hl14] at hm2s
      have hc := hCont ((exprHtSlotIdx h (g 19)) <<< 2) hSLt st1 m2 hm2s hst1
      simp only [setAt, hst1.2.1] at hc ⊢
      refine ⟨Or.inl trivial, by simp [setAt], trivial, ⟨hc.1.1, hc.1.2.1, hc.1.2.2⟩, hc.2⟩

/-- Helper: build `ArenaValid` extension from `ExprInternModRegion` postcondition (reused by all constructors!). -/
theorem ArenaValid.of_intern_miss {m m' : ByteMem} {g envV lctx} (A : ArenaValid m g envV lctx)
    {tag a b c d lbr flags : UInt32} {newExpr : VExpr}
    (hspec : ValidNewExpr A tag a b c d lbr flags newExpr)
    (hReady : ExprAllocReady A)
    (hmod : Modifies (ExprInternModRegion (g 3)) (fun i => i = 3)
      ⟨fun _ => 0, g, m, []⟩ ⟨fun _ => 0, setAt g 3 (g 3 + 1), m', []⟩)
    (ht : m'.read32 (exprAddr (g 3)) = tag)
    (ha' : m'.read32 (exprAddr (g 3) + 4) = a)
    (hb' : m'.read32 (exprAddr (g 3) + 8) = b)
    (hc' : m'.read32 (exprAddr (g 3) + 12) = c)
    (hd' : m'.read32 (exprAddr (g 3) + 16) = d)
    (hlbr : (m'.read32 (exprAddr (g 3) + 24)).toNat = newExpr.looseBVarRange)
    (hfmax : FmaxBitInv m' (g 3))
    (hfv : ((m'.read32 (exprAddr (g 3) + 28) &&& 1) != 0) = newExpr.containsFVar)
    (hlp : exprHasLpBit m' (g 3) = newExpr.hasLevelParam)
    (hlpO : ∀ e : UInt32, e.toNat < exprMaxEntries → e ≠ g 3 → exprHasLpBit m' e = exprHasLpBit m e) :
    ∃ A' : ArenaValid m' (setAt g 3 (g 3 + 1)) envV lctx,
      A'.exprValid (g 3) ∧ A'.denoteExpr (g 3) = newExpr ∧
      (∀ e, A.exprValid e → A'.exprValid e ∧ A'.denoteExpr e = A.denoteExpr e) ∧
      (∀ e, A'.exprValid e → FmaxBitInv m' e) ∧
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel := by
  have hidLt := hReady.hidLt
  have hidAddr := exprAddr_toNat (g 3) hidLt
  have hpreId : memAgreeOn m m' 0x2C (exprAddr (g 3)).toNat :=
    memAgreeOn_of_modifies hmod (fun x hx1 hx2 hW => by
      rcases hW with hN | hHT
      · simp only [ExprNodeModRegion] at hN; unfold exprMaxEntries at hidLt; omega
      · unfold exprMaxEntries at hidLt; omega)
  have hSortL1Agree : memAgreeOn m m' 0x35201800 0x35202000 :=
    memAgreeOn_of_modifies hmod (fun x hx1 hx2 hW => by
      rcases hW with hN | hHT
      · simp only [ExprNodeModRegion] at hN; unfold exprMaxEntries at hidLt; omega
      · omega)
  have hSortL1 : ∀ lvl : UInt32, lvl.toNat < 256 → A.lvlValid lvl →
      let caddr := sortL1Addr lvl
      let cep := m'.read32 caddr
      let res' := m'.read32 (caddr + 4)
      (cep == 1 || cep == (g 14 <<< 1)) = true →
      (A.exprValid res' ∨ res' = g 3) ∧
      (if res' = g 3 then newExpr else A.denoteExpr res') = .sort (A.denoteLevel lvl) := by
    intro lvl hl hlv
    have ha := sortL1Addr_toNat lvl hl
    have h0 : m'.read32 (sortL1Addr lvl) = m.read32 (sortL1Addr lvl) :=
      (read32_eq_of_memAgreeOn hSortL1Agree (by omega) (by omega) (by omega)).symm
    have h4 : m'.read32 (sortL1Addr lvl + 4) = m.read32 (sortL1Addr lvl + 4) := by
      have hsum : (sortL1Addr lvl + 4).toNat = 0x35201800 + lvl.toNat * 8 + 4 := by
        rw [UInt32.toNat_add, ha]; have : (4 : UInt32).toNat = 4 := rfl; omega
      exact (read32_eq_of_memAgreeOn hSortL1Agree (by omega) (by omega) (by omega)).symm
    dsimp only; rw [h0, h4]
    intro hlive
    obtain ⟨hv, hd⟩ := A.sort_l1_sound lvl hl hlv hlive
    have hne : m.read32 (sortL1Addr lvl + 4) ≠ g 3 := fun heq => by
      have := hReady.hfresh _ hv; rw [heq] at this; omega
    exact ⟨Or.inl hv, by simp [hne, hd]⟩
  have hmodAlloc : Modifies (ExprAllocModRegion (g 3)) (fun i => i = 3)
      ⟨fun _ => 0, g, m, []⟩ ⟨fun _ => 0, setAt g 3 (g 3 + 1), m', []⟩ :=
    ⟨hmod.1, fun x hx => hmod.2.1 x (fun hI => hx (exprInternMod_sub_allocMod (g 3) x.toNat hI)), hmod.2.2⟩
  let A' : ArenaValid m' (setAt g 3 (g 3 + 1)) envV lctx :=
    ArenaValid.extendExpr A rfl hReady.hidNe0 hidLt hReady.hfresh hspec hmodAlloc
      (fun e he n ls hd => by
        rcases hReady.hconstList e he n ls hd with h0 | ⟨hlo, hhi⟩
        · exact Or.inl (by rw [h0]; rfl)
        · exact Or.inr (readU32ListFrom_eq_of_memAgreeOn hpreId 0 _ hlo hhi (by unfold exprMaxEntries at hidLt; omega)).symm)
      (fun slot hs hne => by
        rcases hReady.hdeclList slot hs hne with h0 | ⟨hlo, hhi⟩
        · exact Or.inl h0
        · exact Or.inr (readU32ListFrom_eq_of_memAgreeOn hpreId 0 _ hlo hhi (by unfold exprMaxEntries at hidLt; omega)).symm)
      hSortL1 hReady.hInferFresh ht ha' hb' hc' hd' rfl rfl hlbr hfv hlp
      (fun e he => hlpO e (A.expr_valid_lt e he) (fun heq => by have := hReady.hfresh e he; rw [heq] at this; omega))
  refine ⟨A', Or.inr rfl, by simp [A', ArenaValid.extendExpr], ?_, ?_, rfl, rfl⟩
  · intro e he
    have hne : e ≠ g 3 := fun heq => by have := hReady.hfresh e he; rw [heq] at this; omega
    exact ⟨Or.inl he, by simp [A', ArenaValid.extendExpr, hne]⟩
  · intro e he
    rcases he with he | rfl
    · have hlt := hReady.hfresh e he
      have hea := exprAddr_toNat e (Nat.lt_trans hlt hidLt)
      have h28 : (exprAddr e + 28).toNat = 0x06800000 + e.toNat * 32 + 28 := by
        rw [UInt32.toNat_add, hea]; have : (28 : UInt32).toNat = 28 := rfl; unfold exprMaxEntries at hidLt; omega
      have hr28 : m'.read32 (exprAddr e + 28) = m.read32 (exprAddr e + 28) :=
        (read32_eq_of_memAgreeOn hpreId (by omega) (by omega) (by unfold exprMaxEntries at hidLt; omega)).symm
      unfold FmaxBitInv; rw [hr28]; exact hReady.hfmaxAll e he
    · exact hfmax

/-- **Flagship A0 Theorem (`$expr_intern` MISS/INSERT)**: Real compiled `spec_55` bytecode over `ByteMem`
    on a persistent HT slot-0 miss allocates a new node at `g 3`, inserts into the Expr HT,
    extends `ArenaValid`, and returns `res = g 3` denoting `newExpr`. -/
theorem expr_intern_miss_sound {m g envV lctx} (A : ArenaValid m g envV lctx)
    (tag a b c d h lbr flags res : UInt32) (fuel : Nat) (g' : Nat → UInt32) (m' : ByteMem)
    {newExpr : VExpr}
    (hspec : ValidNewExpr A tag a b c d lbr flags newExpr)
    (hReady : ExprAllocReady A)
    (hPers : g 13 = 2147483647)
    (hMask : (g 19).toNat ≤ 16777215)
    (hEmpty : m.read32 (((exprHtSlotIdx h (g 19)) <<< 2) + 0x44000000) = 0)
    (hNoRehash : (g 19).toNat = 16777215 ∨ (g 3 + 1).toNat < (g 19 - (g 19 >>> 2)).toNat)
    (hExec : byteExecRaw allKernelEnv fuel spec_55.rawBytes
               [tag, a, b, c, d, h, lbr, flags] g m = some ([res], g', m')) :
    res = g 3 ∧ g' = setAt g 3 (g 3 + 1) ∧
    ∃ A' : ArenaValid m' g' envV lctx,
      A'.exprValid res ∧ A'.denoteExpr res = newExpr ∧
      (∀ e, A.exprValid e → A'.exprValid e ∧ A'.denoteExpr e = A.denoteExpr e) ∧
      (∀ e, A'.exprValid e → FmaxBitInv m' e) ∧
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel := by
  have ⟨st', hstk, hg, hm, hst0, hg0, hmod, ht, ha', hb', hc', hd', hlbr, hfmax, hfv, hlp, hlpO⟩ :=
    byteExecRaw_partial_of_triple decode_spec_55
      (expr_intern_miss_triple A tag a b c d h lbr flags hspec hReady hPers hMask hEmpty hNoRehash) rfl hExec
  rw [hst0] at hstk; cases hstk
  rw [hg0] at hg; subst hg; subst hm
  have hmod' : Modifies (ExprInternModRegion (g 3)) (fun i => i = 3)
      ⟨fun _ => 0, g, m, []⟩ ⟨fun _ => 0, setAt g 3 (g 3 + 1), st'.mem, []⟩ :=
    ⟨hmod.1, hmod.2.1, fun i hi => by rw [← hg0]; exact hmod.2.2 i hi⟩
  exact ⟨rfl, rfl, ArenaValid.of_intern_miss A hspec hReady hmod' ht ha' hb' hc' hd' hlbr hfmax hfv hlp hlpO⟩


end Proofs.ArenaAlloc
