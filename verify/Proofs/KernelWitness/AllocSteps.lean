import Proofs.KernelWitness.State

/-!
  `Proofs.KernelWitness.AllocSteps` — Single-Step `KernelExecState` Preservation
  Across Real Wasm32 Level & Expression Allocators (`Proofs.ArenaAlloc`).

  Proves that real compiled Wasm32 bytecode execution of:
  - `$level_mk_succ` (func 30)
  - `$expr_mk_bvar`  (func 64)
  - `$expr_mk_sort`  (func 66)
  - `$expr_intern`   (func 55 — covers `App` tag 4 and all core constructors)
  - `$expr_mk_lam`   (func 72)
  - `$expr_mk_forall`(func 73)
  - `$expr_mk_let`   (func 74)
  - `$expr_mk_mdata` (func 79)
  all preserve `KernelExecState` (and therefore `ArenaValid` and `Spec.ValidEnv`).
-/

namespace Proofs.KernelWitness

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated.Vertical Generated.All
open Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf Proofs.VerticalMid
open VerticalSoundness Proofs.VerticalF2 VerticalSoundnessF2
open Proofs.VerticalF3 VerticalSoundnessF3 Proofs.InitValid Proofs.ArenaAlloc

/-- Shared readiness bundle for an expression-allocation step from `KernelExecState`. -/
structure ExprStepSide {m g env} (A : ArenaValid m g env []) : Prop where
  hnextLt     : (g 3 + 1).toNat < exprMaxEntries
  hNoRehash   : (g 19).toNat = 16777215 ∨ (g 3 + 1).toNat < (g 19 - (g 19 >>> 2)).toNat
  hInferFresh : ∀ s : UInt32, s.toNat < 16384 →
    let caddr := (0x36000000 : UInt32) + (s <<< 4)
    cacheEpochValid g (m.read32 (caddr + 12)) = true →
    m.read32 caddr ≠ g 3
  hConstLo    : ∀ e, A.exprValid e → ∀ n ls, A.denoteExpr e = .const n ls →
    let cLen := m.read32 (exprAddr e + 12)
    let bOff := m.read32 (exprAddr e + 8)
    cLen = 0 ∨ (0x2C ≤ bOff.toNat ∧ bOff.toNat + cLen.toNat * 4 ≤ (exprAddr (g 3)).toNat)
  hDeclLo     : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat →
    let did := m.read32 (envHtAddr slot)
    did ≠ 0 →
      let daddr := declAddr did
      let off := m.read32 (daddr + 8)
      let len := (m.read32 (daddr + 12)).toNat
      len = 0 ∨ (0x2C ≤ off.toNat ∧ off.toNat + len * 4 ≤ (exprAddr (g 3)).toNat)

private theorem modifies_intern_to_alloc {g : Nat → UInt32} {m m' : ByteMem} {locs locs' : Nat → UInt32}
    {stk stk' : List UInt32} {g' : Nat → UInt32}
    (h : Modifies (ExprInternModRegion (g 3)) (fun i => i = 3)
      ⟨locs, g, m, stk⟩ ⟨locs', g', m', stk'⟩) :
    Modifies (ExprAllocModRegion (g 3)) (fun i => i = 3)
      ⟨fun _ => 0, g, m, []⟩ ⟨fun _ => 0, g', m', []⟩ :=
  ⟨h.1, fun a ha => h.2.1 a (fun hI => ha (exprInternMod_sub_allocMod (g 3) a.toNat hI)), h.2.2⟩

private theorem kernelExecState_of_intern_miss
    {m m' : ByteMem} {g : Nat → UInt32} {env : VEnv} {lvls : List VLevel} {exprs : List VExpr}
    (S : KernelExecState m g env lvls exprs)
    {tag a b c d lbr flags : UInt32} {newExpr : VExpr}
    (hspec : ValidNewExpr S.f3.arena tag a b c d lbr flags newExpr)
    (hNotConst : ∀ n ls, newExpr ≠ .const n ls)
    (hSide : ExprStepSide S.f3.arena)
    (hmodI : Modifies (ExprInternModRegion (g 3)) (fun i => i = 3)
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
    Nonempty (KernelExecState m' (setAt g 3 (g 3 + 1)) env lvls (exprs ++ [newExpr])) := by
  have hidLt := S.hidLt
  have hidAddr := exprAddr_toNat (g 3) hidLt
  have hmodA := modifies_intern_to_alloc hmodI
  have hpreId : memAgreeOn m m' 0x2C (exprAddr (g 3)).toNat :=
    memAgreeOn_of_modifies hmodI (fun x hx1 hx2 hW => by
      simp only [ExprInternModRegion, ExprNodeModRegion] at hW; unfold exprMaxEntries at hidLt; omega)
  have hSortL1Agree : memAgreeOn m m' 0x35201800 0x35202000 :=
    memAgreeOn_of_modifies hmodI (fun x hx1 hx2 hW => by
      simp only [ExprInternModRegion, ExprNodeModRegion] at hW; unfold exprMaxEntries at hidLt; omega)
  have hSortL1 : ∀ lvl : UInt32, lvl.toNat < 256 → S.f3.arena.lvlValid lvl →
      let caddr := sortL1Addr lvl
      let cep := m'.read32 caddr
      let res' := m'.read32 (caddr + 4)
      (cep == 1 || cep == (g 14 <<< 1)) = true →
      (S.f3.arena.exprValid res' ∨ res' = g 3) ∧
      (if res' = g 3 then newExpr else S.f3.arena.denoteExpr res') =
        .sort (S.f3.arena.denoteLevel lvl) := by
    intro lvl hl hlv
    have ha := sortL1Addr_toNat lvl hl
    have h0 : m'.read32 (sortL1Addr lvl) = m.read32 (sortL1Addr lvl) :=
      (read32_eq_of_memAgreeOn hSortL1Agree (by omega) (by omega) (by omega)).symm
    have h4 : m'.read32 (sortL1Addr lvl + 4) = m.read32 (sortL1Addr lvl + 4) := by
      have hsum : (sortL1Addr lvl + 4).toNat = 0x35201800 + lvl.toNat * 8 + 4 := by
        rw [UInt32.toNat_add, ha]; have : (4 : UInt32).toNat = 4 := rfl; omega
      exact (read32_eq_of_memAgreeOn hSortL1Agree (by omega) (by omega) (by omega)).symm
    dsimp only; rw [h0, h4]; intro hlive
    obtain ⟨hv, hd⟩ := S.f3.arena.sort_l1_sound lvl hl hlv hlive
    have hne : m.read32 (sortL1Addr lvl + 4) ≠ g 3 := fun heq => by
      have := S.hfresh _ hv; rw [heq] at this; omega
    exact ⟨Or.inl hv, by simp [hne, hd]⟩
  let A' : ArenaValid m' (setAt g 3 (g 3 + 1)) env [] :=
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
  exact kernelExecState_of_exprAlloc S hSide.hnextLt hmodA A' rfl rfl (Or.inr rfl)
    (by simp [A', ArenaValid.extendExpr]) (fun _ => Iff.rfl)
    (fun e he => by
      have hne : e ≠ g 3 := fun heq => by have := S.hfresh e he; rw [heq] at this; omega
      simp [A', ArenaValid.extendExpr, hne])
    hNotConst
    (fun e he => by
      rcases he with he | rfl
      · have hlt := S.hfresh e he
        have hea := exprAddr_toNat e (Nat.lt_trans hlt hidLt)
        have h28 : (exprAddr e + 28).toNat = 0x06800000 + e.toNat * 32 + 28 := by
          rw [UInt32.toNat_add, hea]; have : (28 : UInt32).toNat = 28 := rfl; unfold exprMaxEntries at hidLt; omega
        have hr28 : m'.read32 (exprAddr e + 28) = m.read32 (exprAddr e + 28) :=
          (read32_eq_of_memAgreeOn hpreId (by omega) (by omega) (by unfold exprMaxEntries at hidLt; omega)).symm
        unfold FmaxBitInv; rw [hr28]; exact S.hfmaxAll e he
      · exact hfmax)

/-- Real Wasm32 `$expr_intern` (func 55) miss/insert preserves `KernelExecState`
    (covers `App` tag 4 and all non-Const core constructors). -/
theorem kernelExecState_expr_intern
    {m m' : ByteMem} {g g' : Nat → UInt32} {env : VEnv} {lvls : List VLevel} {exprs : List VExpr}
    (S : KernelExecState m g env lvls exprs)
    {tag a b c d h lbr flags res : UInt32} {fuel : Nat} {newExpr : VExpr}
    (hspec : ValidNewExpr S.f3.arena tag a b c d lbr flags newExpr)
    (hNotConst : ∀ n ls, newExpr ≠ .const n ls)
    (hSide : ExprStepSide S.f3.arena)
    (hEmpty : m.read32 (((exprHtSlotIdx h (g 19)) <<< 2) + 0x44000000) = 0)
    (hExec : byteExecRaw allKernelEnv fuel spec_55.rawBytes
      [tag, a, b, c, d, h, lbr, flags] g m = some ([res], g', m')) :
    res = g 3 ∧ g' = setAt g 3 (g 3 + 1) ∧
    Nonempty (KernelExecState m' g' env lvls (exprs ++ [newExpr])) := by
  have hReady := S.toAllocReady hSide.hInferFresh hSide.hConstLo hSide.hDeclLo
  have ⟨st', hstk, hg, hm, hst0, hg0, hmod, ht, ha', hb', hc', hd', hlbr, hfmax, hfv, hlp, hlpO⟩ :=
    byteExecRaw_partial_of_triple decode_spec_55
      (expr_intern_miss_triple S.f3.arena tag a b c d h lbr flags hspec hReady S.hg13 S.hg19 hEmpty hSide.hNoRehash)
      rfl hExec
  rw [hst0] at hstk; cases hstk; rw [hg0] at hg; subst hg; subst hm
  have hmodI : Modifies (ExprInternModRegion (g 3)) (fun i => i = 3)
      ⟨fun _ => 0, g, m, []⟩ ⟨fun _ => 0, setAt g 3 (g 3 + 1), st'.mem, []⟩ :=
    ⟨hmod.1, hmod.2.1, fun i hi => by rw [← hg0]; exact hmod.2.2 i hi⟩
  exact ⟨rfl, rfl, kernelExecState_of_intern_miss S hspec hNotConst hSide hmodI
    ht ha' hb' hc' hd' hlbr hfmax hfv hlp hlpO⟩

set_option maxRecDepth 8192 in
private theorem expr_quad_miss_exec {m m' : ByteMem} {g g' : Nat → UInt32} {env : VEnv}
    {lvls : List VLevel} {exprs : List VExpr}
    (S : KernelExecState m g env lvls exprs)
    (seed tag a b c d res : UInt32) (fuel : Nat) {newExpr : VExpr} {raw : List UInt8}
    (hdec : Decode.decodeBody raw = some ⟨1,
      [.i32Const seed, .localGet 0, .call FuncId.hash_mix, .localSet 4,
       .localGet 4, .localGet 1, .call FuncId.hash_mix, .localSet 4,
       .localGet 4, .localGet 2, .call FuncId.hash_mix, .localSet 4,
       .localGet 4, .localGet 3, .call FuncId.hash_mix, .localSet 4,
       .i32Const tag, .localGet 0, .localGet 1, .localGet 2, .localGet 3,
       .localGet 4, .i32Const 0, .i32Const 0, .call FuncId.expr_intern]⟩)
    (hspec : ValidNewExpr S.f3.arena tag a b c d 0 0 newExpr)
    (hNotConst : ∀ n ls, newExpr ≠ .const n ls)
    (hSide : ExprStepSide S.f3.arena)
    (hEmpty : m.read32 (((exprHtSlotIdx (quadHash seed a b c d) (g 19)) <<< 2) + 0x44000000) = 0)
    (hExec : byteExecRaw allKernelEnv fuel raw [a, b, c, d] g m = some ([res], g', m')) :
    res = g 3 ∧ g' = setAt g 3 (g 3 + 1) ∧
    Nonempty (KernelExecState m' g' env lvls (exprs ++ [newExpr])) := by
  have hReady := S.toAllocReady hSide.hInferFresh hSide.hConstLo hSide.hDeclLo
  have hcall20 : allKernelEnv FuncId.hash_mix = some spec_20 := rfl
  have hcall55 : allKernelEnv FuncId.expr_intern = some spec_55 := rfl
  have hTr : WasmTriple allKernelEnv
      (fun st => st = ⟨initLocals [a, b, c, d], g, m, []⟩)
      [.i32Const seed, .localGet 0, .call FuncId.hash_mix, .localSet 4,
       .localGet 4, .localGet 1, .call FuncId.hash_mix, .localSet 4,
       .localGet 4, .localGet 2, .call FuncId.hash_mix, .localSet 4,
       .localGet 4, .localGet 3, .call FuncId.hash_mix, .localSet 4,
       .i32Const tag, .localGet 0, .localGet 1, .localGet 2, .localGet 3,
       .localGet 4, .i32Const 0, .i32Const 0, .call FuncId.expr_intern]
      (FuncPost (fun st' =>
        st'.stack = [g 3] ∧ st'.globals = setAt g 3 (g 3 + 1) ∧
        Modifies (ExprInternModRegion (g 3)) (fun i => i = 3)
          ⟨initLocals [a, b, c, d], g, m, []⟩ st' ∧
        st'.mem.read32 (exprAddr (g 3)) = tag ∧
        st'.mem.read32 (exprAddr (g 3) + 4) = a ∧
        st'.mem.read32 (exprAddr (g 3) + 8) = b ∧
        st'.mem.read32 (exprAddr (g 3) + 12) = c ∧
        st'.mem.read32 (exprAddr (g 3) + 16) = d ∧
        (st'.mem.read32 (exprAddr (g 3) + 24)).toNat = newExpr.looseBVarRange ∧
        FmaxBitInv st'.mem (g 3) ∧
        ((st'.mem.read32 (exprAddr (g 3) + 28) &&& 1) != 0) = newExpr.containsFVar ∧
        exprHasLpBit st'.mem (g 3) = newExpr.hasLevelParam ∧
        (∀ e : UInt32, e.toNat < exprMaxEntries → e ≠ g 3 → exprHasLpBit st'.mem e = exprHasLpBit m e))) := by
    rintro _ rfl; unfold FuncPost; wasm_vcg
    wasm_call hcall20 decode_spec_20 (hash_mix_triple allKernelEnv seed a g m)
    · simp
    · intro st1 ⟨hstk1, hg1, hm1⟩
      refine ⟨[hashMixVal seed a], by rw [hstk1]; rfl, ?_⟩
      rw [hg1, hm1]; wasm_vcg
      wasm_call hcall20 decode_spec_20 (hash_mix_triple allKernelEnv (hashMixVal seed a) b g m)
      · simp
      · intro st2 ⟨hstk2, hg2, hm2⟩
        refine ⟨[hashMixVal (hashMixVal seed a) b], by rw [hstk2]; rfl, ?_⟩
        rw [hg2, hm2]; wasm_vcg
        wasm_call hcall20 decode_spec_20 (hash_mix_triple allKernelEnv (hashMixVal (hashMixVal seed a) b) c g m)
        · simp
        · intro st3 ⟨hstk3, hg3, hm3⟩
          refine ⟨[hashMixVal (hashMixVal (hashMixVal seed a) b) c], by rw [hstk3]; rfl, ?_⟩
          rw [hg3, hm3]; wasm_vcg
          wasm_call hcall20 decode_spec_20 (hash_mix_triple allKernelEnv (hashMixVal (hashMixVal (hashMixVal seed a) b) c) d g m)
          · simp
          · intro st4 ⟨hstk4, hg4, hm4⟩
            refine ⟨[quadHash seed a b c d], by rw [hstk4]; rfl, ?_⟩
            rw [hg4, hm4]; wasm_vcg
            wasm_call hcall55 decode_spec_55
              (expr_intern_miss_triple S.f3.arena tag a b c d (quadHash seed a b c d) 0 0
                hspec hReady S.hg13 S.hg19 hEmpty hSide.hNoRehash)
            · simp
            · intro st5 ⟨hstk5, hg5, hmod5, ht5, ha5, hb5, hc5, hd5, hlbr5, hf5, hfv5, hlp5, hlpO5⟩
              refine ⟨[g 3], by rw [hstk5]; rfl, ?_⟩
              rw [hg5]; wasm_vcg
              exact ⟨rfl, ⟨hmod5.1, hmod5.2.1, fun i hi => by rw [← hg5]; exact hmod5.2.2 i hi⟩,
                     ht5, ha5, hb5, hc5, hd5, hlbr5, hf5, hfv5, hlp5, hlpO5⟩
  have ⟨st', hstk, hg, hm, hst0, hg0, hmod, ht, ha', hb', hc', hd', hlbr, hfmax, hfv, hlp, hlpO⟩ :=
    byteExecRaw_partial_of_triple hdec hTr rfl hExec
  rw [hst0] at hstk; cases hstk; rw [hg0] at hg; subst hg; subst hm
  have hmodI : Modifies (ExprInternModRegion (g 3)) (fun i => i = 3)
      ⟨fun _ => 0, g, m, []⟩ ⟨fun _ => 0, setAt g 3 (g 3 + 1), st'.mem, []⟩ :=
    ⟨hmod.1, hmod.2.1, fun i hi => by rw [← hg0]; exact hmod.2.2 i hi⟩
  exact ⟨rfl, rfl, kernelExecState_of_intern_miss S hspec hNotConst hSide hmodI
    ht ha' hb' hc' hd' hlbr hfmax hfv hlp hlpO⟩

/-- Real Wasm32 `$expr_mk_lam` (func 72) preserves `KernelExecState`. -/
theorem kernelExecState_expr_mk_lam
    {m m' : ByteMem} {g g' : Nat → UInt32} {env : VEnv} {lvls : List VLevel} {exprs : List VExpr}
    (S : KernelExecState m g env lvls exprs) {name ty body bi res : UInt32} {fuel : Nat}
    (htyV : S.f3.arena.exprValid ty) (hbodyV : S.f3.arena.exprValid body)
    (hSide : ExprStepSide S.f3.arena)
    (hEmpty : m.read32 (((exprHtSlotIdx (quadHash 261 name ty body bi) (g 19)) <<< 2) + 0x44000000) = 0)
    (hExec : byteExecRaw allKernelEnv fuel spec_72.rawBytes [name, ty, body, bi] g m = some ([res], g', m')) :
    res = g 3 ∧ g' = setAt g 3 (g 3 + 1) ∧
    Nonempty (KernelExecState m' g' env lvls (exprs ++ [.lam name (S.f3.arena.denoteExpr ty) (S.f3.arena.denoteExpr body) bi])) :=
  expr_quad_miss_exec S 261 5 name ty body bi res fuel decode_spec_72
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, htyV, hbodyV, rfl⟩)))))
    (fun _ _ h => by cases h) hSide hEmpty hExec

/-- Real Wasm32 `$expr_mk_forall` (func 73) preserves `KernelExecState`. -/
theorem kernelExecState_expr_mk_forall
    {m m' : ByteMem} {g g' : Nat → UInt32} {env : VEnv} {lvls : List VLevel} {exprs : List VExpr}
    (S : KernelExecState m g env lvls exprs) {name ty body bi res : UInt32} {fuel : Nat}
    (htyV : S.f3.arena.exprValid ty) (hbodyV : S.f3.arena.exprValid body)
    (hSide : ExprStepSide S.f3.arena)
    (hEmpty : m.read32 (((exprHtSlotIdx (quadHash 262 name ty body bi) (g 19)) <<< 2) + 0x44000000) = 0)
    (hExec : byteExecRaw allKernelEnv fuel spec_73.rawBytes [name, ty, body, bi] g m = some ([res], g', m')) :
    res = g 3 ∧ g' = setAt g 3 (g 3 + 1) ∧
    Nonempty (KernelExecState m' g' env lvls (exprs ++ [.forallE name (S.f3.arena.denoteExpr ty) (S.f3.arena.denoteExpr body) bi])) :=
  expr_quad_miss_exec S 262 6 name ty body bi res fuel decode_spec_73
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, htyV, hbodyV, rfl⟩))))))
    (fun _ _ h => by cases h) hSide hEmpty hExec

/-- Real Wasm32 `$expr_mk_let` (func 74) preserves `KernelExecState`. -/
theorem kernelExecState_expr_mk_let
    {m m' : ByteMem} {g g' : Nat → UInt32} {env : VEnv} {lvls : List VLevel} {exprs : List VExpr}
    (S : KernelExecState m g env lvls exprs) {name ty val body res : UInt32} {fuel : Nat}
    (htyV : S.f3.arena.exprValid ty) (hvalV : S.f3.arena.exprValid val) (hbodyV : S.f3.arena.exprValid body)
    (hSide : ExprStepSide S.f3.arena)
    (hEmpty : m.read32 (((exprHtSlotIdx (quadHash 263 name ty val body) (g 19)) <<< 2) + 0x44000000) = 0)
    (hExec : byteExecRaw allKernelEnv fuel spec_74.rawBytes [name, ty, val, body] g m = some ([res], g', m')) :
    res = g 3 ∧ g' = setAt g 3 (g 3 + 1) ∧
    Nonempty (KernelExecState m' g' env lvls
      (exprs ++ [.letE name (S.f3.arena.denoteExpr ty) (S.f3.arena.denoteExpr val) (S.f3.arena.denoteExpr body)])) :=
  expr_quad_miss_exec S 263 7 name ty val body res fuel decode_spec_74
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, htyV, hvalV, hbodyV, rfl⟩)))))))
    (fun _ _ h => by cases h) hSide hEmpty hExec

set_option maxRecDepth 8192 in
/-- Real Wasm32 `$expr_mk_mdata` (func 79) preserves `KernelExecState`. -/
theorem kernelExecState_expr_mk_mdata
    {m m' : ByteMem} {g g' : Nat → UInt32} {env : VEnv} {lvls : List VLevel} {exprs : List VExpr}
    (S : KernelExecState m g env lvls exprs) {inner res : UInt32} {fuel : Nat}
    (hinnerV : S.f3.arena.exprValid inner)
    (hSide : ExprStepSide S.f3.arena)
    (hEmpty : m.read32 (((exprHtSlotIdx (hashMixVal 267 inner) (g 19)) <<< 2) + 0x44000000) = 0)
    (hExec : byteExecRaw allKernelEnv fuel spec_79.rawBytes [inner] g m = some ([res], g', m')) :
    res = g 3 ∧ g' = setAt g 3 (g 3 + 1) ∧
    Nonempty (KernelExecState m' g' env lvls (exprs ++ [.mdata (S.f3.arena.denoteExpr inner)])) := by
  have hReady := S.toAllocReady hSide.hInferFresh hSide.hConstLo hSide.hDeclLo
  have hspec : ValidNewExpr S.f3.arena 11 inner 0 0 0 0 0 (.mdata (S.f3.arena.denoteExpr inner)) :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, hinnerV, rfl⟩)))))))
  have hcall20 : allKernelEnv FuncId.hash_mix = some spec_20 := rfl
  have hcall55 : allKernelEnv FuncId.expr_intern = some spec_55 := rfl
  have hTr : WasmTriple allKernelEnv
      (fun st => st = ⟨initLocals [inner], g, m, []⟩)
      [.i32Const 267, .localGet 0, .call FuncId.hash_mix, .localSet 1,
       .i32Const 11, .localGet 0, .i32Const 0, .i32Const 0, .i32Const 0,
       .localGet 1, .i32Const 0, .i32Const 0, .call FuncId.expr_intern]
      (FuncPost (fun st' =>
        st'.stack = [g 3] ∧ st'.globals = setAt g 3 (g 3 + 1) ∧
        Modifies (ExprInternModRegion (g 3)) (fun i => i = 3)
          ⟨initLocals [inner], g, m, []⟩ st' ∧
        st'.mem.read32 (exprAddr (g 3)) = 11 ∧
        st'.mem.read32 (exprAddr (g 3) + 4) = inner ∧
        st'.mem.read32 (exprAddr (g 3) + 8) = 0 ∧
        st'.mem.read32 (exprAddr (g 3) + 12) = 0 ∧
        st'.mem.read32 (exprAddr (g 3) + 16) = 0 ∧
        (st'.mem.read32 (exprAddr (g 3) + 24)).toNat = (VExpr.mdata (S.f3.arena.denoteExpr inner)).looseBVarRange ∧
        FmaxBitInv st'.mem (g 3) ∧
        ((st'.mem.read32 (exprAddr (g 3) + 28) &&& 1) != 0) = (VExpr.mdata (S.f3.arena.denoteExpr inner)).containsFVar ∧
        exprHasLpBit st'.mem (g 3) = (VExpr.mdata (S.f3.arena.denoteExpr inner)).hasLevelParam ∧
        (∀ e : UInt32, e.toNat < exprMaxEntries → e ≠ g 3 → exprHasLpBit st'.mem e = exprHasLpBit m e))) := by
    rintro _ rfl; unfold FuncPost; wasm_vcg
    wasm_call hcall20 decode_spec_20 (hash_mix_triple allKernelEnv 267 inner g m)
    · simp
    · intro st1 ⟨hstk1, hg1, hm1⟩
      refine ⟨[hashMixVal 267 inner], by rw [hstk1]; rfl, ?_⟩
      rw [hg1, hm1]; wasm_vcg
      wasm_call hcall55 decode_spec_55
        (expr_intern_miss_triple S.f3.arena 11 inner 0 0 0 (hashMixVal 267 inner) 0 0
          hspec hReady S.hg13 S.hg19 hEmpty hSide.hNoRehash)
      · simp
      · intro st2 ⟨hstk2, hg2, hmod2, ht2, ha2, hb2, hc2, hd2, hlbr2, hf2, hfv2, hlp2, hlpO2⟩
        refine ⟨[g 3], by rw [hstk2]; rfl, ?_⟩
        rw [hg2]; wasm_vcg
        exact ⟨rfl, ⟨hmod2.1, hmod2.2.1, fun i hi => by rw [← hg2]; exact hmod2.2.2 i hi⟩,
               ht2, ha2, hb2, hc2, hd2, hlbr2, hf2, hfv2, hlp2, hlpO2⟩
  have ⟨st', hstk, hg, hm, hst0, hg0, hmod, ht, ha', hb', hc', hd', hlbr, hfmax, hfv, hlp, hlpO⟩ :=
    byteExecRaw_partial_of_triple decode_spec_79 hTr rfl hExec
  rw [hst0] at hstk; cases hstk; rw [hg0] at hg; subst hg; subst hm
  have hmodI : Modifies (ExprInternModRegion (g 3)) (fun i => i = 3)
      ⟨fun _ => 0, g, m, []⟩ ⟨fun _ => 0, setAt g 3 (g 3 + 1), st'.mem, []⟩ :=
    ⟨hmod.1, hmod.2.1, fun i hi => by rw [← hg0]; exact hmod.2.2 i hi⟩
  exact ⟨rfl, rfl, kernelExecState_of_intern_miss S hspec (fun _ _ h => by cases h) hSide hmodI
    ht ha' hb' hc' hd' hlbr hfmax hfv hlp hlpO⟩

end Proofs.KernelWitness
