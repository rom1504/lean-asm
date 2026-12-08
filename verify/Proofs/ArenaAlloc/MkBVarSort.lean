import Proofs.ArenaAlloc.UnaryCached

namespace Proofs.ArenaAlloc

open Wasm Kernel Spec Generated.Vertical Proofs.ByteSteps Proofs.VerticalCore Proofs.VerticalMid
open Wasm.Hoare Wasm.VCG Generated.All

theorem decode_spec_64 :
    Decode.decodeBody spec_64.rawBytes = some ⟨0,
      [.i32Const 0, .localGet 0, .localGet 0, .i32Const 1, .i32Add,
       .i32Const 0, .i32Const 891293696, .i32Const 256, .call FuncId.expr_mk_unary_cached]⟩ := rfl

theorem decode_spec_66 :
    Decode.decodeBody spec_66.rawBytes = some ⟨0,
      [.i32Const 2, .localGet 0, .i32Const 0,
       .localGet 0, .i32Load8U 0 926941184, .i32Const 1, .i32Shl,
       .i32Const 891295744, .i32Const 256, .call FuncId.expr_mk_unary_cached]⟩ := rfl


set_option maxRecDepth 8192 in
/-- **Flagship A0 Theorem (`$expr_mk_bvar` MISS/ALLOC)**: Real compiled `spec_64` bytecode over `ByteMem`
    on a cache miss allocates a new `BVar idx` node at `g 3`, updates the L1 BVar cache (if `idx < 256`),
    extends `ArenaValid`, and returns `res = g 3` denoting `.bvar idx.toNat`. -/
theorem expr_mk_bvar_miss_sound {m g envV lctx} (A : ArenaValid m g envV lctx)
    (idx res : UInt32) (fuel : Nat) (g' : Nat → UInt32) (m' : ByteMem)
    (hlt32 : idx.toNat + 1 < 2 ^ 32)
    (hReady : ExprAllocReady A)
    (hPers : g 13 = 2147483647)
    (hMask : (g 19).toNat ≤ 16777215)
    (hEmpty : m.read32 (((exprHtSlotIdx (unaryHash 0 idx) (g 19)) <<< 2) + 0x44000000) = 0)
    (hNoRehash : (g 19).toNat = 16777215 ∨ (g 3 + 1).toNat < (g 19 - (g 19 >>> 2)).toNat)
    (hL1Miss : idx < 256 →
      let caddr := (891293696 : UInt32) + (idx <<< 3)
      m.read32 caddr ≠ 1 ∧ m.read32 caddr ≠ (g 14 <<< 1))
    (hExec : byteExecRaw allKernelEnv fuel spec_64.rawBytes [idx] g m = some ([res], g', m')) :
    res = g 3 ∧ g' = setAt g 3 (g 3 + 1) ∧
    ∃ A' : ArenaValid m' g' envV lctx,
      A'.exprValid res ∧ A'.denoteExpr res = .bvar idx.toNat ∧
      (∀ e, A.exprValid e → A'.exprValid e ∧ A'.denoteExpr e = A.denoteExpr e) ∧
      (∀ e, A'.exprValid e → FmaxBitInv m' e) ∧
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel := by
  have hidLt := hReady.hidLt
  have hspec : ValidNewExpr A 0 idx 0 0 0 (idx + 1) 0 (.bvar idx.toNat) :=
    Or.inl ⟨rfl, rfl, rfl, rfl, rfl, hlt32, rfl, rfl⟩
  have hcall63 : allKernelEnv 63 = some spec_63 := rfl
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
      (expr_mk_unary_cached_miss_triple A 0 idx (idx + 1) 0 891293696 256
        hspec hReady hPers hMask hEmpty hNoRehash (Or.inl rfl) rfl hL1Miss)
    · simp [initLocals]
    · intro st1 ⟨hstk1, hg1, hmod1, hSortAgree1, _, ht1, ha1, hb1, hc1, hd1, hlbr1, hf1, hfv1, hlp1, hlpO1⟩
      refine ⟨[g 3], by rw [hstk1]; rfl, ?_⟩
      rw [hg1]; wasm_vcg
      refine ⟨rfl, ⟨hmod1.1, hmod1.2.1, fun i hi => by rw [← hg1]; exact hmod1.2.2 i hi⟩,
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
  have hSortL1 : ∀ lvl : UInt32, lvl.toNat < 256 → A.lvlValid lvl →
      let caddr := sortL1Addr lvl
      let cep := st'.mem.read32 caddr
      let res' := st'.mem.read32 (caddr + 4)
      (cep == 1 || cep == (g 14 <<< 1)) = true →
      (A.exprValid res' ∨ res' = g 3) ∧
      (if res' = g 3 then VExpr.bvar idx.toNat else A.denoteExpr res') = .sort (A.denoteLevel lvl) := by
    intro lvl hl hlv
    have ha := sortL1Addr_toNat lvl hl
    have h0 : st'.mem.read32 (sortL1Addr lvl) = m.read32 (sortL1Addr lvl) :=
      (read32_eq_of_memAgreeOn hSortL1Agree (by omega) (by omega) (by omega)).symm
    have h4 : st'.mem.read32 (sortL1Addr lvl + 4) = m.read32 (sortL1Addr lvl + 4) := by
      have hsum : (sortL1Addr lvl + 4).toNat = 0x35201800 + lvl.toNat * 8 + 4 := by
        rw [UInt32.toNat_add, ha]; have : (4 : UInt32).toNat = 4 := rfl; omega
      exact (read32_eq_of_memAgreeOn hSortL1Agree (by omega) (by omega) (by omega)).symm
    dsimp only; rw [h0, h4]; intro hlive
    obtain ⟨hv, hd⟩ := A.sort_l1_sound lvl hl hlv hlive
    have hne : m.read32 (sortL1Addr lvl + 4) ≠ g 3 := fun heq => by
      have := hReady.hfresh _ hv; rw [heq] at this; omega
    exact ⟨Or.inl hv, by simp [hne, hd]⟩
  have hmodAlloc : Modifies (ExprAllocModRegion (g 3)) (fun i => i = 3)
      ⟨fun _ => 0, g, m, []⟩ ⟨fun _ => 0, setAt g 3 (g 3 + 1), st'.mem, []⟩ :=
    ⟨hmod.1, hmod.2.1, fun i hi => by rw [← hg0]; exact hmod.2.2 i hi⟩
  let A' : ArenaValid st'.mem (setAt g 3 (g 3 + 1)) envV lctx :=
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
  refine ⟨rfl, rfl, A', Or.inr rfl, by simp [A', ArenaValid.extendExpr], ?_, ?_, rfl, rfl⟩
  · intro e he
    have hne : e ≠ g 3 := fun heq => by have := hReady.hfresh e he; rw [heq] at this; omega
    exact ⟨Or.inl he, by simp [A', ArenaValid.extendExpr, hne]⟩
  · intro e he
    rcases he with he | rfl
    · have hlt := hReady.hfresh e he
      have hea := exprAddr_toNat e (Nat.lt_trans hlt hidLt)
      have h28 : (exprAddr e + 28).toNat = 0x06800000 + e.toNat * 32 + 28 := by
        rw [UInt32.toNat_add, hea]; have : (28 : UInt32).toNat = 28 := rfl; unfold exprMaxEntries at hidLt; omega
      have hr28 : st'.mem.read32 (exprAddr e + 28) = m.read32 (exprAddr e + 28) :=
        (read32_eq_of_memAgreeOn hpreId (by omega) (by omega) (by unfold exprMaxEntries at hidLt; omega)).symm
      unfold FmaxBitInv; rw [hr28]; exact hReady.hfmaxAll e he
    · exact hfmax

set_option maxRecDepth 8192 in
/-- **Flagship A0 Theorem (`$expr_mk_sort` MISS/ALLOC)**: Real compiled `spec_66` bytecode over `ByteMem`
    on a cache miss reads `level_has_param` at `0x37400000 + lvl`, allocates a new `Sort lvl` node at `g 3`,
    populates the L1 Sort cache at `0x35201800 + lvl * 8` (preserving `sort_l1_sound`!),
    extends `ArenaValid`, and returns `res = g 3` denoting `.sort (A.denoteLevel lvl)`. -/
theorem expr_mk_sort_miss_sound {m g envV lctx} (A : ArenaValid m g envV lctx)
    (lvl res : UInt32) (fuel : Nat) (g' : Nat → UInt32) (m' : ByteMem)
    (hlV : A.lvlValid lvl)
    (hlp01 : (m.read8 (0x37400000 + lvl)).toNat ≤ 1)
    (hReady : ExprAllocReady A)
    (hPers : g 13 = 2147483647)
    (hMask : (g 19).toNat ≤ 16777215)
    (hEmpty : m.read32 (((exprHtSlotIdx (unaryHash 2 lvl) (g 19)) <<< 2) + 0x44000000) = 0)
    (hNoRehash : (g 19).toNat = 16777215 ∨ (g 3 + 1).toNat < (g 19 - (g 19 >>> 2)).toNat)
    (hL1Miss : lvl < 256 →
      let caddr := sortL1Addr lvl
      m.read32 caddr ≠ 1 ∧ m.read32 caddr ≠ (g 14 <<< 1))
    (hExec : byteExecRaw allKernelEnv fuel spec_66.rawBytes [lvl] g m = some ([res], g', m')) :
    res = g 3 ∧ g' = setAt g 3 (g 3 + 1) ∧
    ∃ A' : ArenaValid m' g' envV lctx,
      A'.exprValid res ∧ A'.denoteExpr res = .sort (A.denoteLevel lvl) ∧
      (∀ e, A.exprValid e → A'.exprValid e ∧ A'.denoteExpr e = A.denoteExpr e) ∧
      (∀ e, A'.exprValid e → FmaxBitInv m' e) ∧
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel := by
  have hmem := A.mem_size
  have hidLt := hReady.hidLt
  have hlLt := Nat.lt_of_lt_of_le (A.lvl_valid_lt lvl hlV) A.lvl_cnt_bound
  have hLpByte := A.lvl_has_param lvl hlV
  have hByteComm : lvl + (926941184 : UInt32) = (0x37400000 : UInt32) + lvl :=
    UInt32.add_comm lvl 926941184
  let lpByte : UInt32 := (m.read8 (lvl + 926941184)).toUInt32
  have hLpNat : lpByte.toNat ≤ 1 := by
    have : lpByte.toNat = (m.read8 (lvl + 926941184)).toNat := UInt8.toNat_toUInt32 _
    rw [this, hByteComm]; exact hlp01
  have hFlp : (((lpByte <<< 1) >>> 1) &&& 1 != 0) = (A.denoteLevel lvl).hasParam := by
    have hsh : ((lpByte <<< 1) >>> 1) = lpByte := by
      apply u32_eq_of_toNat
      rw [UInt32.toNat_shiftRight, UInt32.toNat_shiftLeft]
      have h1 : (1 : UInt32).toNat % 32 = 1 := by decide
      rw [h1, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
      simp only [Nat.pow_one]; rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [hsh]
    have hEq01 : (lpByte &&& 1 != 0) = (m.read8 (0x37400000 + lvl) != 0) := by
      have hNat : lpByte.toNat = (m.read8 (0x37400000 + lvl)).toNat := by
        rw [← hByteComm]; exact UInt8.toNat_toUInt32 _
      have hAnd : (lpByte &&& 1).toNat = lpByte.toNat := by
        rw [UInt32.toNat_and]; have : (1 : UInt32).toNat = 1 := rfl; rw [this]
        have h01 : lpByte.toNat = 0 ∨ lpByte.toNat = 1 := by omega
        rcases h01 with hz | ho
        · simp [hz]
        · simp [ho]
      cases hc1 : (lpByte &&& 1 != 0) <;> cases hc2 : (m.read8 (0x37400000 + lvl) != 0)
      · rfl
      · exfalso
        have h1eq : lpByte &&& 1 = 0 := by
          have := hc1; simp only [bne_eq_false_iff_eq] at this; exact this
        have h2ne : m.read8 (0x37400000 + lvl) ≠ 0 := by
          have := hc2; simp only [bne_iff_ne] at this; exact this
        have h1' : (lpByte &&& 1).toNat = 0 := by rw [h1eq]; rfl
        have h2' : (m.read8 (0x37400000 + lvl)).toNat ≠ 0 := fun hz =>
          h2ne (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hz))
        omega
      · exfalso
        have h1ne : lpByte &&& 1 ≠ 0 := by
          have := hc1; simp only [bne_iff_ne] at this; exact this
        have h2eq : m.read8 (0x37400000 + lvl) = 0 := by
          have := hc2; simp only [bne_eq_false_iff_eq] at this; exact this
        have h2' : (m.read8 (0x37400000 + lvl)).toNat = 0 := by rw [h2eq]; rfl
        exact h1ne (u32_eq_of_toNat (by rw [hAnd, hNat, h2']; rfl))
      · rfl
    rw [hEq01]; exact hLpByte
  have hspec : ValidNewExpr A 2 lvl 0 0 0 0 (lpByte <<< 1) (.sort (A.denoteLevel lvl)) :=
    Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, hlV, hFlp, rfl⟩))
  have hcall63 : allKernelEnv 63 = some spec_63 := rfl
  have hLpBnd : lvl.toNat + (926941184 : UInt32).toNat < 2 ^ 32 ∧
      lvl.toNat + (926941184 : UInt32).toNat + 1 ≤ m.sizeBytes := by
    have : (926941184 : UInt32).toNat = 0x37400000 := rfl
    unfold Kernel.levelMaxEntries at hlLt; unfold Kernel.memSizeBytes at hmem; omega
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
          (¬ (lvl < 256 ∧ (sortL1Addr lvl).toNat ≤ x.toNat ∧ x.toNat < (sortL1Addr lvl).toNat + 8)) →
          st'.mem.read8 x = m.read8 x) ∧
        (lvl < 256 → st'.mem.read32 (sortL1Addr lvl) = 1 ∧ st'.mem.read32 (sortL1Addr lvl + 4) = g 3) ∧
        st'.mem.read32 (exprAddr (g 3)) = 2 ∧
        st'.mem.read32 (exprAddr (g 3) + 4) = lvl ∧
        st'.mem.read32 (exprAddr (g 3) + 8) = 0 ∧
        st'.mem.read32 (exprAddr (g 3) + 12) = 0 ∧
        st'.mem.read32 (exprAddr (g 3) + 16) = 0 ∧
        (st'.mem.read32 (exprAddr (g 3) + 24)).toNat = (VExpr.sort (A.denoteLevel lvl)).looseBVarRange ∧
        FmaxBitInv st'.mem (g 3) ∧
        ((st'.mem.read32 (exprAddr (g 3) + 28) &&& 1) != 0) = (VExpr.sort (A.denoteLevel lvl)).containsFVar ∧
        exprHasLpBit st'.mem (g 3) = (VExpr.sort (A.denoteLevel lvl)).hasLevelParam ∧
        (∀ e : UInt32, e.toNat < exprMaxEntries → e ≠ g 3 → exprHasLpBit st'.mem e = exprHasLpBit m e))) := by
    rintro _ rfl; unfold FuncPost; wasm_vcg
    · exact hLpBnd.1
    · exact hLpBnd.2
    · wasm_call hcall63 decode_spec_63
        (expr_mk_unary_cached_miss_triple A 2 lvl 0 (lpByte <<< 1) 891295744 256
          hspec hReady hPers hMask hEmpty hNoRehash (Or.inr rfl) rfl
          (fun hlt => by simpa [sortL1Addr] using hL1Miss hlt))
      · simp [initLocals, lpByte, show (1 : UInt32) &&& 31 = 1 by decide]
      · intro st1 ⟨hstk1, hg1, hmod1, hSortAgree1, hL1Wr, ht1, ha1, hb1, hc1, hd1, hlbr1, hf1, hfv1, hlp1, hlpO1⟩
        refine ⟨[g 3], by rw [hstk1]; rfl, ?_⟩
        rw [hg1]; wasm_vcg
        refine ⟨rfl, ⟨hmod1.1, hmod1.2.1, fun i hi => by rw [← hg1]; exact hmod1.2.2 i hi⟩,
                fun x hx hnot => hSortAgree1 x hx (fun ⟨hlt, _, h1, h2⟩ => hnot ⟨hlt, h1, h2⟩),
                fun hlt => by simpa [sortL1Addr] using hL1Wr hlt,
                ht1, ha1, hb1, hc1, hd1, hlbr1, hf1, hfv1, hlp1, hlpO1⟩
  have ⟨st', hstk, hg, hm, hst0, hg0, hmod, hSortAgree, hL1Wr, ht, ha', hb', hc', hd', hlbr, hfmax, hfv, hlp, hlpO⟩ :=
    byteExecRaw_partial_of_triple decode_spec_66 hTr rfl hExec
  rw [hst0] at hstk; cases hstk; rw [hg0] at hg; subst hg; subst hm
  have hidAddr := exprAddr_toNat (g 3) hidLt
  have hpreId : memAgreeOn m st'.mem 0x2C (exprAddr (g 3)).toNat :=
    memAgreeOn_of_modifies hmod (fun x hx1 hx2 hW => by
      simp only [ExprAllocModRegion] at hW; unfold exprMaxEntries at hidLt; omega)
  have hSortL1 : ∀ lvl' : UInt32, lvl'.toNat < 256 → A.lvlValid lvl' →
      let caddr := sortL1Addr lvl'
      let cep := st'.mem.read32 caddr
      let res' := st'.mem.read32 (caddr + 4)
      (cep == 1 || cep == (g 14 <<< 1)) = true →
      (A.exprValid res' ∨ res' = g 3) ∧
      (if res' = g 3 then VExpr.sort (A.denoteLevel lvl) else A.denoteExpr res') = .sort (A.denoteLevel lvl') := by
    intro lvl' hl' hlv'
    by_cases hEq : lvl' = lvl
    · subst hEq
      have hlt256 : lvl' < 256 := by rw [UInt32.lt_iff_toNat_lt]; simpa using hl'
      obtain ⟨hwr0, hwr4⟩ := hL1Wr hlt256
      dsimp only; rw [hwr0, hwr4]; intro _
      exact ⟨Or.inr rfl, by simp⟩
    · have ha' := sortL1Addr_toNat lvl' hl'
      have hAgreeSlot : memAgreeOn m st'.mem (0x35201800 + lvl'.toNat * 8) (0x35201800 + lvl'.toNat * 8 + 8) := by
        intro a ha1 ha2
        symm; apply hSortAgree a ⟨by omega, by omega⟩
        rintro ⟨hlt256, h1, h2⟩
        have hl256 : lvl.toNat < 256 := by rw [UInt32.lt_iff_toNat_lt] at hlt256; simpa using hlt256
        have ha := sortL1Addr_toNat lvl hl256
        rw [ha] at h1 h2
        have : lvl'.toNat = lvl.toNat := by omega
        exact hEq (u32_eq_of_toNat this)
      have h0 : st'.mem.read32 (sortL1Addr lvl') = m.read32 (sortL1Addr lvl') :=
        (read32_eq_of_memAgreeOn hAgreeSlot (by omega) (by omega) (by omega)).symm
      have h4 : st'.mem.read32 (sortL1Addr lvl' + 4) = m.read32 (sortL1Addr lvl' + 4) := by
        have hsum : (sortL1Addr lvl' + 4).toNat = 0x35201800 + lvl'.toNat * 8 + 4 := by
          rw [UInt32.toNat_add, ha']; have : (4 : UInt32).toNat = 4 := rfl; omega
        exact (read32_eq_of_memAgreeOn hAgreeSlot (by omega) (by omega) (by omega)).symm
      dsimp only; rw [h0, h4]; intro hlive
      obtain ⟨hv, hd⟩ := A.sort_l1_sound lvl' hl' hlv' hlive
      have hne : m.read32 (sortL1Addr lvl' + 4) ≠ g 3 := fun heq => by
        have := hReady.hfresh _ hv; rw [heq] at this; omega
      exact ⟨Or.inl hv, by simp [hne, hd]⟩
  have hmodAlloc : Modifies (ExprAllocModRegion (g 3)) (fun i => i = 3)
      ⟨fun _ => 0, g, m, []⟩ ⟨fun _ => 0, setAt g 3 (g 3 + 1), st'.mem, []⟩ :=
    ⟨hmod.1, hmod.2.1, fun i hi => by rw [← hg0]; exact hmod.2.2 i hi⟩
  let A' : ArenaValid st'.mem (setAt g 3 (g 3 + 1)) envV lctx :=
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
  refine ⟨rfl, rfl, A', Or.inr rfl, by simp [A', ArenaValid.extendExpr], ?_, ?_, rfl, rfl⟩
  · intro e he
    have hne : e ≠ g 3 := fun heq => by have := hReady.hfresh e he; rw [heq] at this; omega
    exact ⟨Or.inl he, by simp [A', ArenaValid.extendExpr, hne]⟩
  · intro e he
    rcases he with he | rfl
    · have hlt := hReady.hfresh e he
      have hea := exprAddr_toNat e (Nat.lt_trans hlt hidLt)
      have h28 : (exprAddr e + 28).toNat = 0x06800000 + e.toNat * 32 + 28 := by
        rw [UInt32.toNat_add, hea]; have : (28 : UInt32).toNat = 28 := rfl; unfold exprMaxEntries at hidLt; omega
      have hr28 : st'.mem.read32 (exprAddr e + 28) = m.read32 (exprAddr e + 28) :=
        (read32_eq_of_memAgreeOn hpreId (by omega) (by omega) (by unfold exprMaxEntries at hidLt; omega)).symm
      unfold FmaxBitInv; rw [hr28]; exact hReady.hfmaxAll e he
    · exact hfmax


end Proofs.ArenaAlloc
