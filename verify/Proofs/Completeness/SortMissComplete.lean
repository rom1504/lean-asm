import Proofs.Completeness.DeclComplete
import Proofs.ArenaAlloc.MkBVarSort

/-!
  `Proofs.Completeness.SortMissComplete` — Real-Bytecode `$expr_mk_sort` (`spec_66`)
  L1-Miss Completeness on `Generated.All.allKernelEnv` under `ArenaBudget` + `ArenaMono`.
-/

namespace Proofs.Completeness

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated.Vertical Generated.All
open Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf Proofs.VerticalMid
open VerticalSoundness Proofs.VerticalF2 VerticalSoundnessF2
open Proofs.VerticalF3 VerticalSoundnessF3 Proofs.DeclAlloc Proofs.ArenaAlloc
open Proofs.InitValid

/-- Build `ExprAllocReady` directly from `CompleteState`. -/
theorem completeState_exprAllocReady {m g env} (S : CompleteState m g env) :
    ExprAllocReady S.f3.arena where
  hfmaxAll := S.hfmaxAll
  hidNe0 := S.hidNe0
  hidLt := S.hidLt
  hfresh := S.hfresh
  hconstList := fun e he n ls hde => by
    rcases S.hConstLo e he n ls hde with h0 | ⟨hlo, hhi, _⟩
    · exact Or.inl h0
    · exact Or.inr ⟨by omega, hhi⟩
  hdeclList := fun slot hs hne => by
    rcases S.hDeclLo slot hs hne with h0 | ⟨hlo, hhi⟩
    · exact Or.inl h0
    · exact Or.inr ⟨by omega, hhi⟩
  hInferFresh := S.hInferFresh (g 3) (Nat.le_refl _)

set_option maxRecDepth 8192 in
/-- **Real-Bytecode `$expr_mk_sort` (`spec_66`) L1-Miss Completeness on `allKernelEnv`**:
    Under `ArenaBudget m g lRem (eRem + 1) dRem`, when `lvl` misses the L1 Sort cache
    and its expression hash-table slot is empty, `$expr_mk_sort(lvl)` allocates a fresh
    `Sort (denoteLevel lvl)` node at `g 3`, populates the L1 Sort cache (if `lvl < 256`),
    consumes 1 expression slot from `ArenaBudget`, preserves `CompleteState` + `ArenaMono`,
    and returns non-zero `e = g 3` with `denoteExpr e = .sort (denoteLevel lvl)`. -/
theorem expr_mk_sort_miss_complete_allKernelEnv
    {m g env lRem eRem dRem} (S : CompleteState m g env)
    (B : ArenaBudget m g lRem (eRem + 1) dRem)
    {lvl : UInt32} (hlV : S.f3.arena.lvlValid lvl)
    (hlp01 : (m.read8 (0x37400000 + lvl)).toNat ≤ 1)
    (hEmpty : m.read32 (((exprHtSlotIdx (unaryHash 2 lvl) (g 19)) <<< 2) + 0x44000000) = 0)
    (hL1Miss : lvl < 256 →
      let caddr := sortL1Addr lvl
      m.read32 caddr ≠ 1 ∧ m.read32 caddr ≠ (g 14 <<< 1)) :
    WasmTriple allKernelEnv
      (fun st => st = ⟨initLocals [lvl], g, m, []⟩)
      exprMkSortInstrs
      (FuncPost (fun st' =>
        ∃ e : UInt32, e ≠ 0 ∧ st'.stack = [e] ∧
          ArenaBudget st'.mem st'.globals lRem eRem dRem ∧
          ∃ S' : CompleteState st'.mem st'.globals env,
            ArenaMono S.f3.arena S'.f3.arena ∧
            S'.f3.arena.exprValid e ∧
            S'.f3.arena.denoteExpr e = .sort (S.f3.arena.denoteLevel lvl))) := by
  have hReady := completeState_exprAllocReady S
  have hmem := S.f3.arena.mem_size
  have hidLt := S.hidLt
  have hlLt := Nat.lt_of_lt_of_le (S.f3.arena.lvl_valid_lt lvl hlV) S.f3.arena.lvl_cnt_bound
  have hLpByte := S.f3.arena.lvl_has_param lvl hlV
  have hByteComm : lvl + (926941184 : UInt32) = (0x37400000 : UInt32) + lvl :=
    UInt32.add_comm lvl 926941184
  let lpByte : UInt32 := (m.read8 (lvl + 926941184)).toUInt32
  have hLpNat : lpByte.toNat ≤ 1 := by
    have : lpByte.toNat = (m.read8 (lvl + 926941184)).toNat := UInt8.toNat_toUInt32 _
    rw [this, hByteComm]; exact hlp01
  have hFlp : (((lpByte <<< 1) >>> 1) &&& 1 != 0) = (S.f3.arena.denoteLevel lvl).hasParam := by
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
        rcases (by omega : lpByte.toNat = 0 ∨ lpByte.toNat = 1) with hz | ho
        · simp [hz]
        · simp [ho]
      cases hc1 : (lpByte &&& 1 != 0) <;> cases hc2 : (m.read8 (0x37400000 + lvl) != 0)
      · rfl
      · exfalso
        have h1eq : lpByte &&& 1 = 0 := by simpa [bne_eq_false_iff_eq] using hc1
        have h2ne : m.read8 (0x37400000 + lvl) ≠ 0 := by simpa [bne_iff_ne] using hc2
        have h1' : (lpByte &&& 1).toNat = 0 := by rw [h1eq]; rfl
        have h2' : (m.read8 (0x37400000 + lvl)).toNat ≠ 0 := fun hz =>
          h2ne (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hz))
        omega
      · exfalso
        have h1ne : lpByte &&& 1 ≠ 0 := by simpa [bne_iff_ne] using hc1
        have h2eq : m.read8 (0x37400000 + lvl) = 0 := by simpa [bne_eq_false_iff_eq] using hc2
        have h2' : (m.read8 (0x37400000 + lvl)).toNat = 0 := by rw [h2eq]; rfl
        exact h1ne (u32_eq_of_toNat (by rw [hAnd, hNat, h2']; rfl))
      · rfl
    rw [hEq01]; exact hLpByte
  have hspec : ValidNewExpr S.f3.arena 2 lvl 0 0 0 0 (lpByte <<< 1) (.sort (S.f3.arena.denoteLevel lvl)) :=
    Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, hlV, hFlp, rfl⟩))
  obtain ⟨_, hNoRehash⟩ := B.exprStepBounds
  have hcall63 : allKernelEnv 63 = some spec_63 := rfl
  have hLpBnd : lvl.toNat + (926941184 : UInt32).toNat < 2 ^ 32 ∧
      lvl.toNat + (926941184 : UInt32).toNat + 1 ≤ m.sizeBytes := by
    have : (926941184 : UInt32).toNat = 0x37400000 := rfl
    unfold Kernel.levelMaxEntries at hlLt; unfold Kernel.memSizeBytes at hmem; omega
  rintro _ rfl; unfold exprMkSortInstrs FuncPost
  apply wp_i32Const; apply wp_localGet; apply wp_i32Const; apply wp_localGet; wasm_norm
  apply wp_i32Load8U_add hLpBnd.1 hLpBnd.2; apply wp_i32Const; apply wp_i32Shl
  apply wp_i32Const; apply wp_i32Const
  refine wp_call hcall63 decode_spec_63
    (by rw [show (1 : UInt32) &&& 31 = 1 by decide]; rfl)
    (expr_mk_unary_cached_miss_triple S.f3.arena 2 lvl 0 (lpByte <<< 1) 891295744 256
      hspec hReady B.persistent B.exprMaskLe hEmpty hNoRehash (Or.inr rfl) rfl
      (fun hlt => by simpa [sortL1Addr] using hL1Miss hlt) _ rfl) ?_
  intro st1 ⟨hstk1, hg1, hmod1, hSortAgree1, hL1Wr, ht1, ha1, hb1, hc1, hd1, hlbr1, hf1, hfv1, hlp1, hlpO1⟩
  refine ⟨[g 3], by rw [hstk1]; rfl, ?_⟩
  rw [hg1]; apply wp_nil
  have hmax : exprMaxEntries = 20971519 := rfl
  have he3 := exprAddr_toNat (g 3) hidLt
  have hg3p1 : (g 3 + 1).toNat = (g 3).toNat + 1 := by
    rw [UInt32.toNat_add]; have : (1 : UInt32).toNat = 1 := rfl; omega
  have hmodAlloc : Modifies (ExprAllocModRegion (g 3)) (fun i => i = 3)
      ⟨fun _ => 0, g, m, []⟩ ⟨fun _ => 0, setAt g 3 (g 3 + 1), st1.mem, []⟩ :=
    ⟨hmod1.1, hmod1.2.1, fun i hi => by rw [← hg1]; exact hmod1.2.2 i hi⟩
  have hpreId : memAgreeOn m st1.mem 0x2C (exprAddr (g 3)).toNat :=
    memAgreeOn_of_modifies hmod1 (fun x hx1 hx2 hW => by simp only [ExprAllocModRegion] at hW; omega)
  have hagMid : memAgreeOn m st1.mem ((exprAddr (g 3)).toNat + 32) 0x35200000 :=
    memAgreeOn_of_modifies hmod1 (fun x hx1 hx2 hW => by simp only [ExprAllocModRegion] at hW; omega)
  have hagInf : memAgreeOn m st1.mem 0x36000000 0x36040000 :=
    memAgreeOn_of_modifies hmod1 (fun x hx1 hx2 hW => by simp only [ExprAllocModRegion] at hW; omega)
  have h60 : st1.mem.read32 60 = m.read32 60 :=
    (read32_eq_of_memAgreeOn hpreId (c := 60) (by decide) (by have : (60 : UInt32).toNat = 60 := rfl; omega) (by decide)).symm
  have hSortL1 : ∀ lvl' : UInt32, lvl'.toNat < 256 → S.f3.arena.lvlValid lvl' →
      let caddr := sortL1Addr lvl'
      let cep := st1.mem.read32 caddr
      let res' := st1.mem.read32 (caddr + 4)
      (cep == 1 || cep == (g 14 <<< 1)) = true →
      (S.f3.arena.exprValid res' ∨ res' = g 3) ∧
      (if res' = g 3 then VExpr.sort (S.f3.arena.denoteLevel lvl) else S.f3.arena.denoteExpr res') =
        .sort (S.f3.arena.denoteLevel lvl') := by
    intro lvl' hl' hlv'
    by_cases hEq : lvl' = lvl
    · subst hEq
      have hlt256 : lvl' < 256 := by rw [UInt32.lt_iff_toNat_lt]; simpa using hl'
      obtain ⟨hwr0, hwr4⟩ := hL1Wr hlt256
      dsimp only; rw [show sortL1Addr lvl' = (891295744 : UInt32) + (lvl' <<< 3) from rfl]
      rw [hwr0, hwr4]; intro _; exact ⟨Or.inr rfl, by simp⟩
    · have ha' := sortL1Addr_toNat lvl' hl'
      have hAgreeSlot : memAgreeOn m st1.mem (0x35201800 + lvl'.toNat * 8) (0x35201800 + lvl'.toNat * 8 + 8) := by
        intro a ha1 ha2; symm
        apply hSortAgree1 a ⟨by omega, by omega⟩
        rintro ⟨hlt256, _, h1, h2⟩
        have hl256 : lvl.toNat < 256 := by rw [UInt32.lt_iff_toNat_lt] at hlt256; simpa using hlt256
        have ha := sortL1Addr_toNat lvl hl256
        have hce : (891295744 : UInt32) + (lvl <<< 3) = sortL1Addr lvl := rfl
        rw [hce, ha] at h1 h2
        exact hEq (u32_eq_of_toNat (by omega))
      have h0 : st1.mem.read32 (sortL1Addr lvl') = m.read32 (sortL1Addr lvl') :=
        (read32_eq_of_memAgreeOn hAgreeSlot (by omega) (by omega) (by omega)).symm
      have h4 : st1.mem.read32 (sortL1Addr lvl' + 4) = m.read32 (sortL1Addr lvl' + 4) := by
        have hsum : (sortL1Addr lvl' + 4).toNat = 0x35201800 + lvl'.toNat * 8 + 4 := by
          rw [UInt32.toNat_add, ha']; have : (4 : UInt32).toNat = 4 := rfl; omega
        exact (read32_eq_of_memAgreeOn hAgreeSlot (by omega) (by omega) (by omega)).symm
      dsimp only; rw [h0, h4]; intro hlive
      obtain ⟨hv, hd⟩ := S.f3.arena.sort_l1_sound lvl' hl' hlv' hlive
      have hne : m.read32 (sortL1Addr lvl' + 4) ≠ g 3 := fun heq => by
        have := S.hfresh _ hv; rw [heq] at this; omega
      exact ⟨Or.inl hv, by simp [hne, hd]⟩
  let A' : ArenaValid st1.mem (setAt g 3 (g 3 + 1)) env [] :=
    ArenaValid.extendExpr S.f3.arena rfl S.hidNe0 hidLt S.hfresh hspec hmodAlloc
      (fun e he n ls hde => by
        rcases S.hConstLo e he n ls hde with h0 | ⟨hlo, hhi, _⟩
        · exact Or.inl (by rw [h0]; rfl)
        · exact Or.inr (readU32ListFrom_eq_of_memAgreeOn hpreId 0 _ (by omega) hhi (by omega)).symm)
      (fun slot hs hne => by
        rcases S.hDeclLo slot hs hne with h0 | ⟨hlo, hhi⟩
        · exact Or.inl h0
        · exact Or.inr (readU32ListFrom_eq_of_memAgreeOn hpreId 0 _ (by omega) hhi (by omega)).symm)
      hSortL1 (S.hInferFresh (g 3) (Nat.le_refl _))
      ht1 ha1 hb1 hc1 hd1 rfl rfl hlbr1 hfv1 hlp1
      (fun e he => hlpO1 e (S.f3.arena.expr_valid_lt e he) (fun heq => by have := S.hfresh e he; rw [heq] at this; omega))
  have hrEnv : ∀ sl : UInt32, sl.toNat ≤ (g 40).toNat → st1.mem.read32 (envHtAddr sl) = m.read32 (envHtAddr sl) := by
    intro sl hsl; have hml := B.envMaskLe; have ha := envHtAddr_toNat sl (by omega)
    exact (read32_eq_of_memAgreeOn hagMid (c := envHtAddr sl) (by omega) (by omega) (by omega)).symm
  have hrDecl : ∀ did off : UInt32, did.toNat < declMaxEntries → off.toNat ≤ 16 →
      st1.mem.read32 (declAddr did + off) = m.read32 (declAddr did + off) := by
    intro did off hd hoff; have hda := declAddr_toNat did hd; have hdm : declMaxEntries = 524287 := rfl
    exact (read32_eq_of_memAgreeOn hagMid (c := declAddr did + off)
      (by rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega)
      (by rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega)
      (by rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega)).symm
  have hrOldExpr : ∀ e off : UInt32, S.f3.arena.exprValid e → off.toNat ≤ 28 →
      st1.mem.read32 (exprAddr e + off) = m.read32 (exprAddr e + off) := by
    intro e off he hoff; have hlt := S.hfresh e he; have hea := exprAddr_toNat e (Nat.lt_trans hlt hidLt)
    exact (read32_eq_of_memAgreeOn hpreId (c := exprAddr e + off)
      (by rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega)
      (by rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega)
      (by rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega)).symm
  let hF3' : F3KernelState st1.mem (setAt g 3 (g 3 + 1)) env := {
    arena := A'
    validEnv := S.f3.validEnv
    hgInit := by simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; exact S.f3.hgInit
    hclean60 := by rw [h60]; exact S.f3.hclean60
    hdidLtCnt := fun sl hsl => by
      simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hsl ⊢
      rw [hrEnv sl hsl]; exact S.f3.hdidLtCnt sl hsl
    hAuxDisjExpr := fun e he n ls hde => by
      rcases he with heOld | rfl
      · have hne : e ≠ g 3 := fun h => by have := S.hfresh e heOld; rw [h] at this; omega
        have hdeOld : S.f3.arena.denoteExpr e = .const n ls := by simpa [A', ArenaValid.extendExpr, hne] using hde
        rw [hrOldExpr e 8 heOld (by decide), hrOldExpr e 12 heOld (by decide)]
        exact S.f3.hAuxDisjExpr e heOld n ls hdeOld
      · simp [A', ArenaValid.extendExpr] at hde
    hAuxDisjDecl := fun sl hsl => by
      simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hsl ⊢
      rw [hrEnv sl hsl]; intro hne; have hlt := (S.f3.arena.env_ht_sound sl hsl hne).1
      rw [hrDecl _ 8 hlt (by decide), hrDecl _ 12 hlt (by decide)]
      exact S.f3.hAuxDisjDecl sl hsl hne
  }
  have hidLt' : (g 3 + 1).toNat < exprMaxEntries := by
    have := B.exprCap; rw [hg3p1]; omega
  let hS' : CompleteState st1.mem (setAt g 3 (g 3 + 1)) env := {
    f3 := hF3'
    hfmaxAll := fun e he => by
      rcases he with heOld | rfl
      · unfold FmaxBitInv; rw [hrOldExpr e 28 heOld (by decide)]; exact S.hfmaxAll e heOld
      · exact hf1
    hidNe0 := by
      simp only [setAt, beq_self_eq_true, ↓reduceIte]
      intro h0; have := congrArg UInt32.toNat h0; rw [hg3p1] at this; simp at this
    hidLt := by simp only [setAt, beq_self_eq_true, ↓reduceIte]; exact hidLt'
    hfresh := fun e he => by
      simp only [setAt, beq_self_eq_true, ↓reduceIte, hg3p1]
      rcases he with heOld | rfl
      · have := S.hfresh e heOld; omega
      · omega
    hg18Pow2 := by simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; exact S.hg18Pow2
    hg40Pow2 := by simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; exact S.hg40Pow2
    hlvlOcc := by
      simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
      have heq : lvlHtOccupied st1.mem (g 18) = lvlHtOccupied m (g 18) := by
        unfold lvlHtOccupied; apply List.countP_congr; intro i hi; rw [List.mem_range] at hi
        have hml := B.lvlMaskLe
        have hiu : (UInt32.ofNat i).toNat = i := by change i % 2 ^ 32 = i; exact Nat.mod_eq_of_lt (by omega)
        have ha := lvlHtAddr_toNat (UInt32.ofNat i) (by omega)
        rw [(read32_eq_of_memAgreeOn hpreId (c := lvlHtAddr (UInt32.ofNat i)) (by omega) (by omega) (by omega)).symm]
      rw [heq]; exact S.hlvlOcc
    henvOcc := by
      simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
      have heq : envHtOccupied st1.mem (g 40) = envHtOccupied m (g 40) := by
        unfold envHtOccupied; apply List.countP_congr; intro i hi; rw [List.mem_range] at hi
        have hml := B.envMaskLe
        have hiu : (UInt32.ofNat i).toNat = i := by change i % 2 ^ 32 = i; exact Nat.mod_eq_of_lt (by omega)
        rw [hrEnv (UInt32.ofNat i) (by omega)]
      rw [heq]; exact S.henvOcc
    hSortL1Fresh := fun id hid1 hid2 => by
      simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hid1 ⊢
      have hne : id ≠ lvl := fun heq => by
        subst heq; have := S.f3.arena.lvl_valid_lt id hlV; omega
      have ha' := sortL1Addr_toNat id hid2
      have h0 : st1.mem.read32 (sortL1Addr id) = m.read32 (sortL1Addr id) := by
        have hAgreeSlot : memAgreeOn m st1.mem (0x35201800 + id.toNat * 8) (0x35201800 + id.toNat * 8 + 8) := by
          intro a ha1 ha2; symm
          apply hSortAgree1 a ⟨by omega, by omega⟩
          rintro ⟨hlt256, _, h1, h2⟩
          have hl256 : lvl.toNat < 256 := by rw [UInt32.lt_iff_toNat_lt] at hlt256; simpa using hlt256
          have ha := sortL1Addr_toNat lvl hl256
          have hce : (891295744 : UInt32) + (lvl <<< 3) = sortL1Addr lvl := rfl
          rw [hce, ha] at h1 h2
          exact hne (u32_eq_of_toNat (by omega))
        exact (read32_eq_of_memAgreeOn hAgreeSlot (by omega) (by omega) (by omega)).symm
      rw [h0]; exact S.hSortL1Fresh id hid1 hid2
    hInferFresh := fun id hid s hs => by
      simp only [setAt, beq_self_eq_true, ↓reduceIte, hg3p1] at hid ⊢
      have hca : ((0x36000000 : UInt32) + (s <<< 4)).toNat = 0x36000000 + s.toNat * 16 := by
        rw [UInt32.toNat_add, UInt32.toNat_shiftLeft]
        have h4 : (4 : UInt32).toNat % 32 = 4 := (by decide)
        have h36 : (0x36000000 : UInt32).toNat = 0x36000000 := (by decide)
        rw [h4, h36, Nat.shiftLeft_eq]; simp only [Nat.pow_succ, Nat.pow_zero]; omega
      have h12 : ((0x36000000 : UInt32) + (s <<< 4) + 12).toNat = 0x36000000 + s.toNat * 16 + 12 := by
        rw [UInt32.toNat_add, hca]; have : (12 : UInt32).toNat = 12 := rfl; omega
      have hep : cacheEpochValid (setAt g 3 (g 3 + 1)) (m.read32 ((0x36000000 : UInt32) + (s <<< 4) + 12)) =
          cacheEpochValid g (m.read32 ((0x36000000 : UInt32) + (s <<< 4) + 12)) := by
        unfold cacheEpochValid; simp [setAt]
      rw [(read32_eq_of_memAgreeOn hagInf (c := (0x36000000 : UInt32) + (s <<< 4)) (by omega) (by omega) (by omega)).symm,
          (read32_eq_of_memAgreeOn hagInf (c := (0x36000000 : UInt32) + (s <<< 4) + 12) (by omega) (by omega) (by omega)).symm, hep]
      exact S.hInferFresh id (by omega) s hs
    hConstLo := fun e he n ls hde => by
      change A'.exprValid e at he; change A'.denoteExpr e = .const n ls at hde
      rcases he with heOld | rfl
      · have hne : e ≠ g 3 := fun h => by have := S.hfresh e heOld; rw [h] at this; omega
        have hdeOld : S.f3.arena.denoteExpr e = .const n ls := by simpa [A', ArenaValid.extendExpr, hne] using hde
        dsimp only; rw [hrOldExpr e 8 heOld (by decide), hrOldExpr e 12 heOld (by decide)]
        simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
        have he3p1 := exprAddr_toNat (g 3 + 1) hidLt'
        rcases S.hConstLo e heOld n ls hdeOld with h0 | ⟨hlo, hhi, hltL⟩
        · exact Or.inl h0
        · refine Or.inr ⟨hlo, by omega, fun l hl => ?_⟩
          rw [← readU32ListFrom_eq_of_memAgreeOn hpreId 0 _ (by omega) hhi (by omega)] at hl
          exact hltL l hl
      · simp [A', ArenaValid.extendExpr] at hde
    hDeclLo := fun sl hsl => by
      simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hsl ⊢
      rw [hrEnv sl hsl]; intro hne; have hlt := (S.f3.arena.env_ht_sound sl hsl hne).1
      rw [hrDecl _ 8 hlt (by decide), hrDecl _ 12 hlt (by decide)]
      have he3p1 := exprAddr_toNat (g 3 + 1) hidLt'
      rcases S.hDeclLo sl hsl hne with h0 | ⟨hlo, hhi⟩
      · exact Or.inl h0
      · exact Or.inr ⟨hlo, by omega⟩
  }
  refine ⟨Or.inl rfl, g 3, S.hidNe0, rfl, B.consumeExpr hmod1.1 h60, hS', ?_, Or.inr rfl, by simp [hS', hF3', A', ArenaValid.extendExpr]⟩
  exact ⟨fun e he => by
    have hne : e ≠ g 3 := fun h => by have := S.hfresh e he; rw [h] at this; omega
    exact ⟨Or.inl he, by simp [hS', hF3', A', ArenaValid.extendExpr, hne]⟩,
    fun l hl => ⟨hl, rfl⟩⟩

end Proofs.Completeness
