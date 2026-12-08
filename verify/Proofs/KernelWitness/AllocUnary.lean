import Proofs.KernelWitness.AllocSteps

/-!
  `Proofs.KernelWitness.AllocUnary` — Single-Step `KernelExecState` Preservation
  for Unary L1-Cached Expression Allocators (`$expr_mk_bvar` 64, `$expr_mk_sort` 66)
  and `$level_mk_succ` (30).
-/

namespace Proofs.KernelWitness

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated.Vertical Generated.All
open Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf Proofs.VerticalMid
open VerticalSoundness Proofs.VerticalF2 VerticalSoundnessF2
open Proofs.VerticalF3 VerticalSoundnessF3 Proofs.InitValid Proofs.ArenaAlloc

set_option maxRecDepth 8192 in
/-- Real Wasm32 `$expr_mk_bvar` (func 64) preserves `KernelExecState`. -/
theorem kernelExecState_expr_mk_bvar
    {m m' : ByteMem} {g g' : Nat → UInt32} {env : VEnv} {lvls : List VLevel} {exprs : List VExpr}
    (S : KernelExecState m g env lvls exprs) {idx res : UInt32} {fuel : Nat}
    (hlt32 : idx.toNat + 1 < 2 ^ 32)
    (hSide : ExprStepSide S.f3.arena)
    (hEmpty : m.read32 (((exprHtSlotIdx (unaryHash 0 idx) (g 19)) <<< 2) + 0x44000000) = 0)
    (hL1Miss : idx < 256 →
      let caddr := (891293696 : UInt32) + (idx <<< 3)
      m.read32 caddr ≠ 1 ∧ m.read32 caddr ≠ (g 14 <<< 1))
    (hExec : byteExecRaw allKernelEnv fuel spec_64.rawBytes [idx] g m = some ([res], g', m')) :
    res = g 3 ∧ g' = setAt g 3 (g 3 + 1) ∧
    Nonempty (KernelExecState m' g' env lvls (exprs ++ [.bvar idx.toNat])) := by
  have hReady := S.toAllocReady hSide.hInferFresh hSide.hConstLo hSide.hDeclLo
  have hidLt := S.hidLt
  have hspec : ValidNewExpr S.f3.arena 0 idx 0 0 0 (idx + 1) 0 (.bvar idx.toNat) :=
    Or.inl ⟨rfl, rfl, rfl, rfl, rfl, hlt32, rfl, rfl⟩
  have hcall63 : allKernelEnv FuncId.expr_mk_unary_cached = some spec_63 := rfl
  have hTr : WasmTriple allKernelEnv
      (fun st => st = ⟨initLocals [idx], g, m, []⟩)
      [.i32Const 0, .localGet 0, .localGet 0, .i32Const 1, .i32Add,
       .i32Const 0, .i32Const 891293696, .i32Const 256, .call FuncId.expr_mk_unary_cached]
      (FuncPost (fun st' =>
        st'.stack = [g 3] ∧ st'.globals = setAt g 3 (g 3 + 1) ∧
        Modifies (ExprAllocModRegion (g 3)) (fun i => i = 3)
          ⟨initLocals [idx], g, m, []⟩ st' ∧
        (∀ x : UInt32, (0x35201800 ≤ x.toNat ∧ x.toNat < 0x35202000) → st'.mem.read8 x = m.read8 x) ∧
        st'.mem.read32 (exprAddr (g 3)) = 0 ∧
        st'.mem.read32 (exprAddr (g 3) + 4) = idx ∧
        st'.mem.read32 (exprAddr (g 3) + 8) = 0 ∧
        st'.mem.read32 (exprAddr (g 3) + 12) = 0 ∧
        st'.mem.read32 (exprAddr (g 3) + 16) = 0 ∧
        (st'.mem.read32 (exprAddr (g 3) + 24)).toNat = (VExpr.bvar idx.toNat).looseBVarRange ∧
        FmaxBitInv st'.mem (g 3) ∧
        ((st'.mem.read32 (exprAddr (g 3) + 28) &&& 1) != 0) = (VExpr.bvar idx.toNat).containsFVar ∧
        exprHasLpBit st'.mem (g 3) = (VExpr.bvar idx.toNat).hasLevelParam ∧
        (∀ e : UInt32, e.toNat < exprMaxEntries → e ≠ g 3 → exprHasLpBit st'.mem e = exprHasLpBit m e))) := by
    rintro _ rfl; unfold FuncPost; wasm_vcg
    wasm_call hcall63 decode_spec_63
      (expr_mk_unary_cached_miss_triple S.f3.arena 0 idx (idx + 1) 0 891293696 256
        hspec hReady S.hg13 S.hg19 hEmpty hSide.hNoRehash (Or.inl rfl) rfl hL1Miss)
    · simp
    · intro st1 ⟨hstk1, hg1, hmod1, hSortAgree1, _, ht1, ha1, hb1, hc1, hd1, hlbr1, hf1, hfv1, hlp1, hlpO1⟩
      refine ⟨[g 3], by rw [hstk1]; rfl, ?_⟩
      rw [hg1]; wasm_vcg
      exact ⟨rfl, ⟨hmod1.1, hmod1.2.1, fun i hi => by rw [← hg1]; exact hmod1.2.2 i hi⟩,
             fun x hx => hSortAgree1 x hx (by intro ⟨_, hEq, _⟩; simp only [UInt32.toNat_ofNat] at hEq; omega),
             ht1, ha1, hb1, hc1, hd1, hlbr1, hf1, hfv1, hlp1, hlpO1⟩
  have ⟨st', hstk, hg, hm, hst0, hg0, hmod, hSortAgree, ht, ha', hb', hc', hd', hlbr, hfmax, hfv, hlp, hlpO⟩ :=
    byteExecRaw_partial_of_triple decode_spec_64 hTr rfl hExec
  rw [hst0] at hstk; cases hstk; rw [hg0] at hg; subst hg; subst hm
  have hidAddr := exprAddr_toNat (g 3) hidLt
  have hpreId : memAgreeOn m st'.mem 0x2C (exprAddr (g 3)).toNat :=
    memAgreeOn_of_modifies hmod (fun x hx1 hx2 hW => by
      simp only [ExprAllocModRegion] at hW; unfold exprMaxEntries at hidLt; omega)
  have hSortL1Agree : memAgreeOn m st'.mem 0x35201800 0x35202000 :=
    fun a ha1 ha2 => (hSortAgree a ⟨ha1, ha2⟩).symm
  have hSortL1 : ∀ lvl : UInt32, lvl.toNat < 256 → S.f3.arena.lvlValid lvl →
      let caddr := sortL1Addr lvl
      let cep := st'.mem.read32 caddr
      let res' := st'.mem.read32 (caddr + 4)
      (cep == 1 || cep == (g 14 <<< 1)) = true →
      (S.f3.arena.exprValid res' ∨ res' = g 3) ∧
      (if res' = g 3 then VExpr.bvar idx.toNat else S.f3.arena.denoteExpr res') =
        .sort (S.f3.arena.denoteLevel lvl) := by
    intro lvl hl hlv
    have ha := sortL1Addr_toNat lvl hl
    have h0 : st'.mem.read32 (sortL1Addr lvl) = m.read32 (sortL1Addr lvl) :=
      (read32_eq_of_memAgreeOn hSortL1Agree (by omega) (by omega) (by omega)).symm
    have h4 : st'.mem.read32 (sortL1Addr lvl + 4) = m.read32 (sortL1Addr lvl + 4) := by
      have hsum : (sortL1Addr lvl + 4).toNat = 0x35201800 + lvl.toNat * 8 + 4 := by
        rw [UInt32.toNat_add, ha]; have : (4 : UInt32).toNat = 4 := rfl; omega
      exact (read32_eq_of_memAgreeOn hSortL1Agree (by omega) (by omega) (by omega)).symm
    dsimp only; rw [h0, h4]; intro hlive
    obtain ⟨hv, hd⟩ := S.f3.arena.sort_l1_sound lvl hl hlv hlive
    have hne : m.read32 (sortL1Addr lvl + 4) ≠ g 3 := fun heq => by
      have := S.hfresh _ hv; rw [heq] at this; omega
    exact ⟨Or.inl hv, by simp [hne, hd]⟩
  have hmodA : Modifies (ExprAllocModRegion (g 3)) (fun i => i = 3)
      ⟨fun _ => 0, g, m, []⟩ ⟨fun _ => 0, setAt g 3 (g 3 + 1), st'.mem, []⟩ :=
    ⟨hmod.1, hmod.2.1, fun i hi => by rw [← hg0]; exact hmod.2.2 i hi⟩
  let A' : ArenaValid st'.mem (setAt g 3 (g 3 + 1)) env [] :=
    ArenaValid.extendExpr S.f3.arena rfl S.hidNe0 hidLt S.hfresh hspec hmodA
      (fun e he n ls hd => by
        rcases hSide.hConstLo e he n ls hd with h0 | ⟨hlo, hhi⟩
        · exact Or.inl (by rw [h0]; rfl)
        · exact Or.inr (readU32ListFrom_eq_of_memAgreeOn hpreId 0 _ hlo hhi (by unfold exprMaxEntries at hidLt; omega)).symm)
      (fun slot hs hne => by
        rcases hSide.hDeclLo slot hs hne with h0 | ⟨hlo, hhi⟩
        · exact Or.inl h0
        · exact Or.inr (readU32ListFrom_eq_of_memAgreeOn hpreId 0 _ hlo hhi (by unfold exprMaxEntries at hidLt; omega)).symm)
      hSortL1 hSide.hInferFresh ht ha' hb' hc' hd' rfl rfl hlbr hfv hlp
      (fun e he => hlpO e (S.f3.arena.expr_valid_lt e he) (fun heq => by have := S.hfresh e he; rw [heq] at this; omega))
  refine ⟨rfl, rfl, kernelExecState_of_exprAlloc S hSide.hnextLt hmodA A' rfl rfl (Or.inr rfl)
    (by simp [A', ArenaValid.extendExpr]) (fun _ => Iff.rfl)
    (fun e he => by
      have hne : e ≠ g 3 := fun heq => by have := S.hfresh e he; rw [heq] at this; omega
      simp [A', ArenaValid.extendExpr, hne])
    (fun _ _ h => by cases h)
    (fun e he => by
      rcases he with he | rfl
      · have hlt := S.hfresh e he
        have hea := exprAddr_toNat e (Nat.lt_trans hlt hidLt)
        have h28 : (exprAddr e + 28).toNat = 0x06800000 + e.toNat * 32 + 28 := by
          rw [UInt32.toNat_add, hea]; have : (28 : UInt32).toNat = 28 := rfl; unfold exprMaxEntries at hidLt; omega
        have hr28 : st'.mem.read32 (exprAddr e + 28) = m.read32 (exprAddr e + 28) :=
          (read32_eq_of_memAgreeOn hpreId (by omega) (by omega) (by unfold exprMaxEntries at hidLt; omega)).symm
        unfold FmaxBitInv; rw [hr28]; exact S.hfmaxAll e he
      · exact hfmax)⟩

set_option maxRecDepth 8192 in
/-- Real Wasm32 `$expr_mk_sort` (func 66) preserves `KernelExecState`. -/
theorem kernelExecState_expr_mk_sort
    {m m' : ByteMem} {g g' : Nat → UInt32} {env : VEnv} {lvls : List VLevel} {exprs : List VExpr}
    (S : KernelExecState m g env lvls exprs) {lvl res : UInt32} {fuel : Nat}
    (hlV : S.f3.arena.lvlValid lvl)
    (hlp01 : (m.read8 (0x37400000 + lvl)).toNat ≤ 1)
    (hSide : ExprStepSide S.f3.arena)
    (hEmpty : m.read32 (((exprHtSlotIdx (unaryHash 2 lvl) (g 19)) <<< 2) + 0x44000000) = 0)
    (hL1Miss : lvl < 256 →
      let caddr := sortL1Addr lvl
      m.read32 caddr ≠ 1 ∧ m.read32 caddr ≠ (g 14 <<< 1))
    (hExec : byteExecRaw allKernelEnv fuel spec_66.rawBytes [lvl] g m = some ([res], g', m')) :
    res = g 3 ∧ g' = setAt g 3 (g 3 + 1) ∧
    Nonempty (KernelExecState m' g' env lvls (exprs ++ [.sort (S.f3.arena.denoteLevel lvl)])) := by
  have hReady := S.toAllocReady hSide.hInferFresh hSide.hConstLo hSide.hDeclLo
  have hidLt := S.hidLt
  have hmem := S.f3.arena.mem_size
  have hlvlLt := Nat.lt_of_lt_of_le (S.f3.arena.lvl_valid_lt lvl hlV) S.f3.arena.lvl_cnt_bound
  have hlpByte : (m.read8 (0x37400000 + lvl) != 0) = (S.f3.arena.denoteLevel lvl).hasParam :=
    S.f3.arena.lvl_has_param lvl hlV
  let flags : UInt32 := (m.read8 (0x37400000 + lvl)).toUInt32 <<< 1
  have hflagsSpec : (((flags >>> 1) &&& 1) != 0) = (S.f3.arena.denoteLevel lvl).hasParam := by
    rw [← hlpByte]
    have h01 : (m.read8 (0x37400000 + lvl)).toNat = 0 ∨ (m.read8 (0x37400000 + lvl)).toNat = 1 := by omega
    rcases h01 with h0 | h1
    · have hb0 : m.read8 (0x37400000 + lvl) = 0 := UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h0)
      simp [flags, hb0]
    · have hb1 : m.read8 (0x37400000 + lvl) = 1 := UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h1)
      simp [flags, hb1]
  have hspec : ValidNewExpr S.f3.arena 2 lvl 0 0 0 0 flags (.sort (S.f3.arena.denoteLevel lvl)) :=
    Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, hlV, hflagsSpec, rfl⟩))
  have hcall63 : allKernelEnv FuncId.expr_mk_unary_cached = some spec_63 := rfl
  have hTr : WasmTriple allKernelEnv
      (fun st => st = ⟨initLocals [lvl], g, m, []⟩)
      [.i32Const 2, .localGet 0, .i32Const 0,
       .localGet 0, .i32Load8U 0 926941184, .i32Const 1, .i32Shl,
       .i32Const 891295744, .i32Const 256, .call FuncId.expr_mk_unary_cached]
      (FuncPost (fun st' =>
        st'.stack = [g 3] ∧ st'.globals = setAt g 3 (g 3 + 1) ∧
        Modifies (ExprAllocModRegion (g 3)) (fun i => i = 3)
          ⟨initLocals [lvl], g, m, []⟩ st' ∧
        (∀ x : UInt32, (0x35201800 ≤ x.toNat ∧ x.toNat < 0x35202000) →
          ¬(lvl < 256 ∧ ((sortL1Addr lvl).toNat ≤ x.toNat ∧ x.toNat < (sortL1Addr lvl).toNat + 8)) →
          st'.mem.read8 x = m.read8 x) ∧
        (lvl < 256 →
          st'.mem.read32 (sortL1Addr lvl) = 1 ∧
          st'.mem.read32 (sortL1Addr lvl + 4) = g 3) ∧
        st'.mem.read32 (exprAddr (g 3)) = 2 ∧
        st'.mem.read32 (exprAddr (g 3) + 4) = lvl ∧
        st'.mem.read32 (exprAddr (g 3) + 8) = 0 ∧
        st'.mem.read32 (exprAddr (g 3) + 12) = 0 ∧
        st'.mem.read32 (exprAddr (g 3) + 16) = 0 ∧
        (st'.mem.read32 (exprAddr (g 3) + 24)).toNat = (VExpr.sort (S.f3.arena.denoteLevel lvl)).looseBVarRange ∧
        FmaxBitInv st'.mem (g 3) ∧
        ((st'.mem.read32 (exprAddr (g 3) + 28) &&& 1) != 0) = (VExpr.sort (S.f3.arena.denoteLevel lvl)).containsFVar ∧
        exprHasLpBit st'.mem (g 3) = (VExpr.sort (S.f3.arena.denoteLevel lvl)).hasLevelParam ∧
        (∀ e : UInt32, e.toNat < exprMaxEntries → e ≠ g 3 → exprHasLpBit st'.mem e = exprHasLpBit m e))) := by
    rintro _ rfl; unfold FuncPost; wasm_vcg
    · simp only [UInt32.toNat_ofNat]; unfold Kernel.levelMaxEntries at hlvlLt; unfold Kernel.memSizeBytes at hmem; omega
    · have hload : m.read8 (lvl + (926941184 : UInt32)) = m.read8 (0x37400000 + lvl) :=
        congrArg m.read8 (UInt32.add_comm lvl 0x37400000)
      rw [hload]
      wasm_call hcall63 decode_spec_63
        (expr_mk_unary_cached_miss_triple S.f3.arena 2 lvl 0 flags 891295744 256
          hspec hReady S.hg13 S.hg19 hEmpty hSide.hNoRehash (Or.inr rfl) rfl hL1Miss)
      · simp [flags]
      · intro st1 ⟨hstk1, hg1, hmod1, hSortAgree1, hSortWr1, ht1, ha1, hb1, hc1, hd1, hlbr1, hf1, hfv1, hlp1, hlpO1⟩
        refine ⟨[g 3], by rw [hstk1]; rfl, ?_⟩
        rw [hg1]; wasm_vcg
        exact ⟨rfl, ⟨hmod1.1, hmod1.2.1, fun i hi => by rw [← hg1]; exact hmod1.2.2 i hi⟩,
               fun x hx hnot => hSortAgree1 x hx (by
                 intro ⟨hl, _, hlo, hhi⟩
                 exact hnot ⟨hl, by simpa [sortL1Addr] using hlo, by simpa [sortL1Addr] using hhi⟩),
               fun hl => by simpa [sortL1Addr] using hSortWr1 hl,
               ht1, ha1, hb1, hc1, hd1, hlbr1, hf1, hfv1, hlp1, hlpO1⟩
    · simp only [UInt32.toNat_ofNat]; unfold Kernel.levelMaxEntries at hlvlLt; omega
  have ⟨st', hstk, hg, hm, hst0, hg0, hmod, hSortAgree, hSortWr, ht, ha', hb', hc', hd', hlbr, hfmax, hfv, hlp, hlpO⟩ :=
    byteExecRaw_partial_of_triple decode_spec_66 hTr rfl hExec
  rw [hst0] at hstk; cases hstk; rw [hg0] at hg; subst hg; subst hm
  have hidAddr := exprAddr_toNat (g 3) hidLt
  have hpreId : memAgreeOn m st'.mem 0x2C (exprAddr (g 3)).toNat :=
    memAgreeOn_of_modifies hmod (fun x hx1 hx2 hW => by
      simp only [ExprAllocModRegion] at hW; unfold exprMaxEntries at hidLt; omega)
  have hSortL1 : ∀ lvl' : UInt32, lvl'.toNat < 256 → S.f3.arena.lvlValid lvl' →
      let caddr := sortL1Addr lvl'
      let cep := st'.mem.read32 caddr
      let res' := st'.mem.read32 (caddr + 4)
      (cep == 1 || cep == (g 14 <<< 1)) = true →
      (S.f3.arena.exprValid res' ∨ res' = g 3) ∧
      (if res' = g 3 then VExpr.sort (S.f3.arena.denoteLevel lvl) else S.f3.arena.denoteExpr res') =
        .sort (S.f3.arena.denoteLevel lvl') := by
    intro lvl' hl' hlv'
    dsimp only
    by_cases heq : lvl' = lvl
    · subst heq
      have hlt256 : lvl' < 256 := hl'
      have ⟨_, hr4⟩ := hSortWr hlt256
      rw [hr4]; intro _; exact ⟨Or.inr rfl, by simp⟩
    · have ha' := sortL1Addr_toNat lvl' hl'
      have hdisj : ∀ k : Nat, k < 8 →
          st'.mem.read8 (sortL1Addr lvl' + UInt32.ofNat k) = m.read8 (sortL1Addr lvl' + UInt32.ofNat k) := by
        intro k hk
        have hsum : (sortL1Addr lvl' + UInt32.ofNat k).toNat = 0x35201800 + lvl'.toNat * 8 + k := by
          rw [UInt32.toNat_add, ha', UInt32.toNat_ofNat']; omega
        apply hSortAgree _ (by omega)
        intro ⟨hl256, hlo, hhi⟩
        have ha := sortL1Addr_toNat lvl hl256
        have hneNat : lvl'.toNat ≠ lvl.toNat := fun h => heq (u32_eq_of_toNat h)
        omega
      have h0 : st'.mem.read32 (sortL1Addr lvl') = m.read32 (sortL1Addr lvl') := by
        simp only [ByteMem.read32]
        have b0 : st'.mem.read8 (sortL1Addr lvl') = m.read8 (sortL1Addr lvl') := by
          simpa using hdisj 0 (by omega)
        have b1 : st'.mem.read8 (sortL1Addr lvl' + 1) = m.read8 (sortL1Addr lvl' + 1) := hdisj 1 (by omega)
        have b2 : st'.mem.read8 (sortL1Addr lvl' + 2) = m.read8 (sortL1Addr lvl' + 2) := hdisj 2 (by omega)
        have b3 : st'.mem.read8 (sortL1Addr lvl' + 3) = m.read8 (sortL1Addr lvl' + 3) := hdisj 3 (by omega)
        rw [b0, b1, b2, b3]
      have h4 : st'.mem.read32 (sortL1Addr lvl' + 4) = m.read32 (sortL1Addr lvl' + 4) := by
        simp only [ByteMem.read32]
        have hadd : ∀ j : UInt32, (sortL1Addr lvl' + 4) + j = sortL1Addr lvl' + (4 + j) := fun j => UInt32.add_assoc _ _ _
        rw [hadd 1, hadd 2, hadd 3]
        have b4 : st'.mem.read8 (sortL1Addr lvl' + 4) = m.read8 (sortL1Addr lvl' + 4) := hdisj 4 (by omega)
        have b5 : st'.mem.read8 (sortL1Addr lvl' + (4 + 1)) = m.read8 (sortL1Addr lvl' + (4 + 1)) := hdisj 5 (by omega)
        have b6 : st'.mem.read8 (sortL1Addr lvl' + (4 + 2)) = m.read8 (sortL1Addr lvl' + (4 + 2)) := hdisj 6 (by omega)
        have b7 : st'.mem.read8 (sortL1Addr lvl' + (4 + 3)) = m.read8 (sortL1Addr lvl' + (4 + 3)) := hdisj 7 (by omega)
        rw [b4, b5, b6, b7]
      rw [h0, h4]; intro hlive
      obtain ⟨hv, hd⟩ := S.f3.arena.sort_l1_sound lvl' hl' hlv' hlive
      have hne : m.read32 (sortL1Addr lvl' + 4) ≠ g 3 := fun hEq => by
        have := S.hfresh _ hv; rw [hEq] at this; omega
      exact ⟨Or.inl hv, by simp [hne, hd]⟩
  have hmodA : Modifies (ExprAllocModRegion (g 3)) (fun i => i = 3)
      ⟨fun _ => 0, g, m, []⟩ ⟨fun _ => 0, setAt g 3 (g 3 + 1), st'.mem, []⟩ :=
    ⟨hmod.1, hmod.2.1, fun i hi => by rw [← hg0]; exact hmod.2.2 i hi⟩
  let A' : ArenaValid st'.mem (setAt g 3 (g 3 + 1)) env [] :=
    ArenaValid.extendExpr S.f3.arena rfl S.hidNe0 hidLt S.hfresh hspec hmodA
      (fun e he n ls hd => by
        rcases hSide.hConstLo e he n ls hd with h0 | ⟨hlo, hhi⟩
        · exact Or.inl (by rw [h0]; rfl)
        · exact Or.inr (readU32ListFrom_eq_of_memAgreeOn hpreId 0 _ hlo hhi (by unfold exprMaxEntries at hidLt; omega)).symm)
      (fun slot hs hne => by
        rcases hSide.hDeclLo slot hs hne with h0 | ⟨hlo, hhi⟩
        · exact Or.inl h0
        · exact Or.inr (readU32ListFrom_eq_of_memAgreeOn hpreId 0 _ hlo hhi (by unfold exprMaxEntries at hidLt; omega)).symm)
      hSortL1 hSide.hInferFresh ht ha' hb' hc' hd' rfl rfl hlbr hfv hlp
      (fun e he => hlpO e (S.f3.arena.expr_valid_lt e he) (fun heq => by have := S.hfresh e he; rw [heq] at this; omega))
  refine ⟨rfl, rfl, kernelExecState_of_exprAlloc S hSide.hnextLt hmodA A' rfl rfl (Or.inr rfl)
    (by simp [A', ArenaValid.extendExpr]) (fun _ => Iff.rfl)
    (fun e he => by
      have hne : e ≠ g 3 := fun heq => by have := S.hfresh e he; rw [heq] at this; omega
      simp [A', ArenaValid.extendExpr, hne])
    (fun _ _ h => by cases h)
    (fun e he => by
      rcases he with he | rfl
      · have hlt := S.hfresh e he
        have hea := exprAddr_toNat e (Nat.lt_trans hlt hidLt)
        have h28 : (exprAddr e + 28).toNat = 0x06800000 + e.toNat * 32 + 28 := by
          rw [UInt32.toNat_add, hea]; have : (28 : UInt32).toNat = 28 := rfl; unfold exprMaxEntries at hidLt; omega
        have hr28 : st'.mem.read32 (exprAddr e + 28) = m.read32 (exprAddr e + 28) :=
          (read32_eq_of_memAgreeOn hpreId (by omega) (by omega) (by unfold exprMaxEntries at hidLt; omega)).symm
        unfold FmaxBitInv; rw [hr28]; exact S.hfmaxAll e he
      · exact hfmax)⟩

end Proofs.KernelWitness
