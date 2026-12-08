import Proofs.KernelWitness.Trace

/-!
  `Proofs.KernelWitness.Prefix` — Concrete 6-Step (`polyIdAxDecl`) and 10-Step
  (`betaIdDecl`) `ExecKernelTrace` Prefixes from `postInitMem` (`postKernelInit`).

  Mechanically proves every side condition (`levelInternMiss`, `ConcreteExprSide`,
  HT empty slots, L1 cache misses) for all 10 real Wasm32 allocation steps
  (`$level_mk_succ`, `$expr_mk_sort`, `$expr_mk_bvar`, `$expr_mk_forall`,
  `$expr_mk_lam`, `$expr_intern` [App]) and constructs the concrete `ExecKernelTrace`
  prefixes ready to compose with `$chk_add_decl` and instantiate `execKernelTrace_sound`.
-/

namespace Proofs.KernelWitness

open Wasm Wasm.Hoare Kernel Spec Generated.Vertical Generated.All
open Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf Proofs.VerticalMid
open VerticalSoundness Proofs.VerticalF2 VerticalSoundnessF2
open Proofs.VerticalF3 VerticalSoundnessF3 Proofs.InitValid Proofs.ArenaAlloc

/-- Concrete level list after Step 1 (`$level_mk_succ 0`). -/
def witnessLvls : List VLevel := [.zero, .succ .zero]

/-- Concrete expression list after Steps 2..6 (all 5 expressions satisfy `WhnfFastPath`). -/
def witnessExprs6 : List VExpr := [
  .sort (.succ .zero),
  .bvar 0,
  .bvar 1,
  .forallE 2 (.bvar 0) (.bvar 1) 0,
  betaIdType
]

/-- Concrete expression list after Steps 2..10 (adds the 3 lambdas and beta-redex `App`). -/
def witnessExprs10 : List VExpr :=
  witnessExprs6 ++ [
    .lam 2 (.bvar 0) (.bvar 0) 0,
    .lam 1 (.sort (.succ .zero)) (.lam 2 (.bvar 0) (.bvar 0) 0) 0,
    .lam 3 betaIdType (.bvar 0) 0,
    betaIdVal
  ]

/-- Generic builder of `ConcreteExprSide` from `KernelExecState` on empty env (`g 5 = 1`, `g 11 = 1`, `g 12 = 1`). -/
theorem concreteExprSide_of_state {m : ByteMem} {g : Nat → UInt32} {lvls : List VLevel} {exprs : List VExpr}
    (S : KernelExecState m g [] lvls exprs)
    (hg3 : (g 3).toNat < 100) (hg5 : g 5 = 1) (hg11 : g 11 = 1) (hg12 : g 12 = 1) (hg19 : g 19 = 0x3FFFF)
    (hNoConst : ∀ (i : Nat) (hi : i < exprs.length) (n : VName) (ls : List VLevel), exprs[i] ≠ .const n ls) :
    ConcreteExprSide m g exprs where
  hnextLt := by
    rw [UInt32.toNat_add]; have h1 : (1 : UInt32).toNat = 1 := rfl
    unfold exprMaxEntries; rw [h1, Nat.mod_eq_of_lt (by omega)]; omega
  hNoRehash := Or.inr (by
    rw [hg19, UInt32.toNat_add]; have h1 : (1 : UInt32).toNat = 1 := rfl
    have hr : ((0x3FFFF : UInt32) - ((0x3FFFF : UInt32) >>> 2)).toNat = 196608 := by decide
    rw [hr, h1, Nat.mod_eq_of_lt (by omega)]; omega)
  hInferFresh := fun s hs hvalid => by
    have hshl : (s <<< 4).toNat = s.toNat * 16 := by
      rw [UInt32.toNat_shiftLeft]; have : (4 : UInt32).toNat % 32 = 4 := rfl
      rw [this, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
    have hbase : ((0x36000000 : UInt32) + (s <<< 4)).toNat = 0x36000000 + s.toNat * 16 := by
      rw [UInt32.toNat_add, hshl]; have : (0x36000000 : UInt32).toNat = 0x36000000 := by decide
      rw [this, Nat.mod_eq_of_lt (by omega)]
    have h12 : (((0x36000000 : UInt32) + (s <<< 4)) + 12).toNat = 0x36000000 + s.toNat * 16 + 12 := by
      rw [UInt32.toNat_add, hbase]; have : (12 : UInt32).toNat = 12 := rfl
      rw [this, Nat.mod_eq_of_lt (by omega)]
    have hzero : m.read32 (((0x36000000 : UInt32) + (s <<< 4)) + 12) = 0 := by
      have hb : ∀ k : Nat, k < 4 → m.read8 (((0x36000000 : UInt32) + (s <<< 4)) + 12 + UInt32.ofNat k) = 0 := by
        intro k hk
        have hak : (((0x36000000 : UInt32) + (s <<< 4)) + 12 + UInt32.ofNat k).toNat =
            0x36000000 + s.toNat * 16 + 12 + k := by
          rw [UInt32.toNat_add, h12, UInt32.toNat_ofNat']
          have : k % 2 ^ 32 = k := Nat.mod_eq_of_lt (by omega)
          rw [this, Nat.mod_eq_of_lt (by omega)]
        exact S.hInferZero rfl _ ⟨by omega, by omega⟩
      simp only [ByteMem.read32]
      have b0 : m.read8 (((0x36000000 : UInt32) + (s <<< 4)) + 12) = 0 := by simpa using hb 0 (by omega)
      have b1 : m.read8 (((0x36000000 : UInt32) + (s <<< 4)) + 12 + 1) = 0 := hb 1 (by omega)
      have b2 : m.read8 (((0x36000000 : UInt32) + (s <<< 4)) + 12 + 2) = 0 := hb 2 (by omega)
      have b3 : m.read8 (((0x36000000 : UInt32) + (s <<< 4)) + 12 + 3) = 0 := hb 3 (by omega)
      rw [b0, b1, b2, b3]; rfl
    rw [hzero] at hvalid
    simp [cacheEpochValid, hg11, hg12] at hvalid
  hConstLo := fun e h n ls hEq => absurd hEq (hNoConst (e.toNat - 1) (by omega) n ls)
  hDeclLo := fun slot hs hne => by
    have hlt := S.f3.hdidLtCnt slot hs
    rw [hg5] at hlt
    have h0 : m.read32 (envHtAddr slot) = 0 := u32_eq_of_toNat (by
      have h1 : (1 : UInt32).toNat = 1 := rfl
      have h0n : (0 : UInt32).toNat = 0 := rfl; omega)
    exact absurd h0 hne

-- Concrete HT-empty and L1-miss checks (all single concrete `read32` evaluations by `rfl`).
set_option maxRecDepth 8192 in
private theorem step1_miss : levelInternMiss postInitMem postInitGlobals 1 0 0 :=
  ⟨0, fun _ h => absurd h (Nat.not_lt_zero _), rfl⟩

set_option maxRecDepth 8192 in
private theorem step2_hlp01 : (m1.read8 (0x37400000 + 1)).toNat ≤ 1 := by decide
set_option maxRecDepth 8192 in
private theorem step2_empty : m1.read32 (((exprHtSlotIdx (unaryHash 2 1) (g1 19)) <<< 2) + 0x44000000) = 0 := rfl
set_option maxRecDepth 8192 in
private theorem step2_l1 : (1 : UInt32) < 256 →
    m1.read32 (sortL1Addr 1) ≠ 1 ∧ m1.read32 (sortL1Addr 1) ≠ (g1 14 <<< 1) := by decide

set_option maxRecDepth 8192 in
private theorem step3_empty : m2.read32 (((exprHtSlotIdx (unaryHash 0 0) (g2 19)) <<< 2) + 0x44000000) = 0 := rfl
set_option maxRecDepth 8192 in
private theorem step3_l1 : (0 : UInt32) < 256 →
    m2.read32 ((891293696 : UInt32) + ((0 : UInt32) <<< 3)) ≠ 1 ∧
    m2.read32 ((891293696 : UInt32) + ((0 : UInt32) <<< 3)) ≠ (g2 14 <<< 1) := by decide

set_option maxRecDepth 8192 in
private theorem step4_empty : m3.read32 (((exprHtSlotIdx (unaryHash 0 1) (g3 19)) <<< 2) + 0x44000000) = 0 := rfl
set_option maxRecDepth 8192 in
private theorem step4_l1 : (1 : UInt32) < 256 →
    m3.read32 ((891293696 : UInt32) + ((1 : UInt32) <<< 3)) ≠ 1 ∧
    m3.read32 ((891293696 : UInt32) + ((1 : UInt32) <<< 3)) ≠ (g3 14 <<< 1) := by decide

set_option maxRecDepth 8192 in
private theorem step5_empty : m4.read32 (((exprHtSlotIdx (quadHash 262 2 2 3 0) (g4 19)) <<< 2) + 0x44000000) = 0 := rfl
set_option maxRecDepth 8192 in
private theorem step6_empty : m5.read32 (((exprHtSlotIdx (quadHash 262 1 1 4 0) (g5 19)) <<< 2) + 0x44000000) = 0 := rfl
set_option maxRecDepth 8192 in
private theorem step7_empty : m6.read32 (((exprHtSlotIdx (quadHash 261 2 2 2 0) (g6 19)) <<< 2) + 0x44000000) = 0 := rfl
set_option maxRecDepth 8192 in
private theorem step8_empty : m7.read32 (((exprHtSlotIdx (quadHash 261 1 1 6 0) (g7 19)) <<< 2) + 0x44000000) = 0 := rfl
set_option maxRecDepth 8192 in
private theorem step9_empty : m8.read32 (((exprHtSlotIdx (quadHash 261 3 5 2 0) (g8 19)) <<< 2) + 0x44000000) = 0 := rfl
set_option maxRecDepth 8192 in
private theorem step10_empty : m9.read32 (((exprHtSlotIdx witnessAppHash (g9 19)) <<< 2) + 0x44000000) = 0 := rfl

private def isNotConst : VExpr → Bool
  | .const _ _ => false
  | _          => true

private theorem noConst_of_all {exprs : List VExpr} (h : exprs.all isNotConst = true) :
    ∀ (i : Nat) (hi : i < exprs.length) (n : VName) (ls : List VLevel), exprs[i] ≠ .const n ls := by
  intro i hi n ls heq
  rw [List.all_eq_true] at h
  have hm := h exprs[i] (List.getElem_mem hi)
  rw [heq] at hm; cases hm

-- Concrete global-value equalities after Steps 1..10 (propagated via `setAt` from `postInitGlobals`).
private theorem g_step_eqs :
    g1 = setAt postInitGlobals 2 2 ∧
    g2 = setAt g1 3 2 ∧
    g3 = setAt g2 3 3 ∧
    g4 = setAt g3 3 4 ∧
    g5 = setAt g4 3 5 ∧
    g6 = setAt g5 3 6 ∧
    g7 = setAt g6 3 7 ∧
    g8 = setAt g7 3 8 ∧
    g9 = setAt g8 3 9 ∧
    g10 = setAt g9 3 10 ∧
    Nonempty (KernelExecState m1 g1 [] witnessLvls []) ∧
    Nonempty (KernelExecState m2 g2 [] witnessLvls [.sort (.succ .zero)]) ∧
    Nonempty (KernelExecState m3 g3 [] witnessLvls [.sort (.succ .zero), .bvar 0]) ∧
    Nonempty (KernelExecState m4 g4 [] witnessLvls [.sort (.succ .zero), .bvar 0, .bvar 1]) ∧
    Nonempty (KernelExecState m5 g5 [] witnessLvls [.sort (.succ .zero), .bvar 0, .bvar 1, .forallE 2 (.bvar 0) (.bvar 1) 0]) ∧
    Nonempty (KernelExecState m6 g6 [] witnessLvls witnessExprs6) ∧
    Nonempty (KernelExecState m7 g7 [] witnessLvls (witnessExprs6 ++ [.lam 2 (.bvar 0) (.bvar 0) 0])) ∧
    Nonempty (KernelExecState m8 g8 [] witnessLvls (witnessExprs6 ++ [.lam 2 (.bvar 0) (.bvar 0) 0, .lam 1 (.sort (.succ .zero)) (.lam 2 (.bvar 0) (.bvar 0) 0) 0])) ∧
    Nonempty (KernelExecState m9 g9 [] witnessLvls (witnessExprs6 ++ [.lam 2 (.bvar 0) (.bvar 0) 0, .lam 1 (.sort (.succ .zero)) (.lam 2 (.bvar 0) (.bvar 0) 0) 0, .lam 3 betaIdType (.bvar 0) 0])) ∧
    Nonempty (KernelExecState m10 g10 [] witnessLvls witnessExprs10) := by
  obtain ⟨m1', m2', m_init, hm1, hm2, hwc, _, ⟨S0⟩⟩ := postKernelInit_kernelExecState
  have hmEq : m_init = postInitMem := postInitMem_eq_of_init hm1 hm2 hwc
  subst hmEq
  -- Step 1
  obtain ⟨_, hg1, ⟨S1⟩⟩ := kernelExecState_level_mk_succ S0 ((S0.hMatch.hLvlV 0).mpr (by decide))
    step1_miss (by decide) (by decide)
    (fun _ h => by have ⟨h1, h2⟩ := (S0.hMatch.hExprV _).mp h; simp at h2; omega)
    (fun slot hs => by
      have hlt := S0.f3.hdidLtCnt slot hs
      have h0 : postInitMem.read32 (envHtAddr slot) = 0 := u32_eq_of_toNat (by
        have h1 : (postInitGlobals 5).toNat = 1 := rfl; have h0n : (0 : UInt32).toNat = 0 := rfl; omega)
      dsimp only; rw [h0]; intro hne; exact absurd rfl hne)
    (fun _ => rfl) step1_exec
  rw [S0.hMatch.hLvlD 0 (by decide)] at S1
  have hg1' : g1 = setAt postInitGlobals 2 2 := by simpa [postInitGlobals, initGlobals] using hg1
  -- Step 2
  have hS1 : ConcreteExprSide m1 g1 [] :=
    concreteExprSide_of_state S1 (by rw [hg1']; simp [setAt, postInitGlobals, initGlobals])
      (by rw [hg1']; simp [setAt, postInitGlobals, initGlobals])
      (by rw [hg1']; simp [setAt, postInitGlobals, initGlobals])
      (by rw [hg1']; simp [setAt, postInitGlobals, initGlobals])
      (by rw [hg1']; simp [setAt, postInitGlobals, initGlobals]) (noConst_of_all rfl)
  obtain ⟨_, hg2, ⟨S2⟩⟩ := kernelExecState_expr_mk_sort S1 ((S1.hMatch.hLvlV 1).mpr (by decide))
    step2_hlp01 (hS1.toExprStepSide S1.hMatch) step2_empty step2_l1 step2_exec
  rw [S1.hMatch.hLvlD 1 (by decide)] at S2
  have hg2' : g2 = setAt g1 3 2 := by
    rw [hg2, show g1 3 + 1 = 2 by rw [hg1']; simp [setAt, postInitGlobals, initGlobals]]
  -- Step 3
  have hS2 : ConcreteExprSide m2 g2 [.sort (.succ .zero)] :=
    concreteExprSide_of_state S2 (by rw [hg2']; simp [setAt])
      (by rw [hg2', hg1']; simp [setAt, postInitGlobals, initGlobals]) (by rw [hg2', hg1']; simp [setAt, postInitGlobals, initGlobals])
      (by rw [hg2', hg1']; simp [setAt, postInitGlobals, initGlobals]) (by rw [hg2', hg1']; simp [setAt, postInitGlobals, initGlobals])
      (noConst_of_all rfl)
  obtain ⟨_, hg3, ⟨S3⟩⟩ := kernelExecState_expr_mk_bvar S2 (by decide)
    (hS2.toExprStepSide S2.hMatch) step3_empty step3_l1 step3_exec
  have hg3' : g3 = setAt g2 3 3 := by
    rw [hg3, show g2 3 + 1 = 3 by rw [hg2']; simp [setAt]]
  -- Step 4
  have hS3 : ConcreteExprSide m3 g3 [.sort (.succ .zero), .bvar 0] :=
    concreteExprSide_of_state S3 (by rw [hg3']; simp [setAt])
      (by rw [hg3', hg2', hg1']; simp [setAt, postInitGlobals, initGlobals]) (by rw [hg3', hg2', hg1']; simp [setAt, postInitGlobals, initGlobals])
      (by rw [hg3', hg2', hg1']; simp [setAt, postInitGlobals, initGlobals]) (by rw [hg3', hg2', hg1']; simp [setAt, postInitGlobals, initGlobals])
      (noConst_of_all rfl)
  obtain ⟨_, hg4, ⟨S4⟩⟩ := kernelExecState_expr_mk_bvar S3 (by decide)
    (hS3.toExprStepSide S3.hMatch) step4_empty step4_l1 step4_exec
  have hg4' : g4 = setAt g3 3 4 := by
    rw [hg4, show g3 3 + 1 = 4 by rw [hg3']; simp [setAt]]
  -- Step 5
  have hS4 : ConcreteExprSide m4 g4 [.sort (.succ .zero), .bvar 0, .bvar 1] :=
    concreteExprSide_of_state S4 (by rw [hg4']; simp [setAt])
      (by rw [hg4', hg3', hg2', hg1']; simp [setAt, postInitGlobals, initGlobals]) (by rw [hg4', hg3', hg2', hg1']; simp [setAt, postInitGlobals, initGlobals])
      (by rw [hg4', hg3', hg2', hg1']; simp [setAt, postInitGlobals, initGlobals]) (by rw [hg4', hg3', hg2', hg1']; simp [setAt, postInitGlobals, initGlobals])
      (noConst_of_all rfl)
  obtain ⟨_, hg5, ⟨S5⟩⟩ := kernelExecState_expr_mk_forall S4 ((S4.hMatch.hExprV 2).mpr (by decide))
    ((S4.hMatch.hExprV 3).mpr (by decide)) (hS4.toExprStepSide S4.hMatch) step5_empty step5_exec
  rw [S4.hMatch.hExprD 2 (by decide), S4.hMatch.hExprD 3 (by decide)] at S5
  have hg5' : g5 = setAt g4 3 5 := by
    rw [hg5, show g4 3 + 1 = 5 by rw [hg4']; simp [setAt]]
  -- Step 6
  have hS5 : ConcreteExprSide m5 g5 [.sort (.succ .zero), .bvar 0, .bvar 1, .forallE 2 (.bvar 0) (.bvar 1) 0] :=
    concreteExprSide_of_state S5 (by rw [hg5']; simp [setAt])
      (by rw [hg5', hg4', hg3', hg2', hg1']; simp [setAt, postInitGlobals, initGlobals]) (by rw [hg5', hg4', hg3', hg2', hg1']; simp [setAt, postInitGlobals, initGlobals])
      (by rw [hg5', hg4', hg3', hg2', hg1']; simp [setAt, postInitGlobals, initGlobals]) (by rw [hg5', hg4', hg3', hg2', hg1']; simp [setAt, postInitGlobals, initGlobals])
      (noConst_of_all rfl)
  obtain ⟨_, hg6, ⟨S6⟩⟩ := kernelExecState_expr_mk_forall S5 ((S5.hMatch.hExprV 1).mpr (by decide))
    ((S5.hMatch.hExprV 4).mpr (by decide)) (hS5.toExprStepSide S5.hMatch) step6_empty step6_exec
  rw [S5.hMatch.hExprD 1 (by decide), S5.hMatch.hExprD 4 (by decide)] at S6
  have hg6' : g6 = setAt g5 3 6 := by
    rw [hg6, show g5 3 + 1 = 6 by rw [hg5']; simp [setAt]]
  -- Step 7
  have hS6 : ConcreteExprSide m6 g6 witnessExprs6 :=
    concreteExprSide_of_state S6 (by rw [hg6']; simp [setAt])
      (by rw [hg6', hg5', hg4', hg3', hg2', hg1']; simp [setAt, postInitGlobals, initGlobals]) (by rw [hg6', hg5', hg4', hg3', hg2', hg1']; simp [setAt, postInitGlobals, initGlobals])
      (by rw [hg6', hg5', hg4', hg3', hg2', hg1']; simp [setAt, postInitGlobals, initGlobals]) (by rw [hg6', hg5', hg4', hg3', hg2', hg1']; simp [setAt, postInitGlobals, initGlobals])
      (noConst_of_all rfl)
  obtain ⟨_, hg7, ⟨S7⟩⟩ := kernelExecState_expr_mk_lam S6 ((S6.hMatch.hExprV 2).mpr (by decide))
    ((S6.hMatch.hExprV 2).mpr (by decide)) (hS6.toExprStepSide S6.hMatch) step7_empty step7_exec
  have hS6d2 : S6.f3.arena.denoteExpr 2 = .bvar 0 := by simpa [witnessExprs6] using S6.hMatch.hExprD 2 (by decide)
  rw [hS6d2] at S7
  have hg7' : g7 = setAt g6 3 7 := by
    rw [hg7, show g6 3 + 1 = 7 by rw [hg6']; simp [setAt]]
  -- Step 8
  have hS7 : ConcreteExprSide m7 g7 (witnessExprs6 ++ [.lam 2 (.bvar 0) (.bvar 0) 0]) :=
    concreteExprSide_of_state S7 (by rw [hg7']; simp [setAt])
      (by rw [hg7', hg6', hg5', hg4', hg3', hg2', hg1']; simp [setAt, postInitGlobals, initGlobals]) (by rw [hg7', hg6', hg5', hg4', hg3', hg2', hg1']; simp [setAt, postInitGlobals, initGlobals])
      (by rw [hg7', hg6', hg5', hg4', hg3', hg2', hg1']; simp [setAt, postInitGlobals, initGlobals]) (by rw [hg7', hg6', hg5', hg4', hg3', hg2', hg1']; simp [setAt, postInitGlobals, initGlobals])
      (noConst_of_all rfl)
  obtain ⟨_, hg8, ⟨S8⟩⟩ := kernelExecState_expr_mk_lam S7 ((S7.hMatch.hExprV 1).mpr (by decide))
    ((S7.hMatch.hExprV 6).mpr (by decide)) (hS7.toExprStepSide S7.hMatch) step8_empty step8_exec
  have hS7d1 : S7.f3.arena.denoteExpr 1 = .sort (.succ .zero) := by simpa [witnessExprs6] using S7.hMatch.hExprD 1 (by decide)
  have hS7d6 : S7.f3.arena.denoteExpr 6 = .lam 2 (.bvar 0) (.bvar 0) 0 := by simpa [witnessExprs6] using S7.hMatch.hExprD 6 (by decide)
  rw [hS7d1, hS7d6, List.append_assoc] at S8
  have hg8' : g8 = setAt g7 3 8 := by
    rw [hg8, show g7 3 + 1 = 8 by rw [hg7']; simp [setAt]]
  -- Step 9
  have hS8 : ConcreteExprSide m8 g8 (witnessExprs6 ++ [.lam 2 (.bvar 0) (.bvar 0) 0, .lam 1 (.sort (.succ .zero)) (.lam 2 (.bvar 0) (.bvar 0) 0) 0]) :=
    concreteExprSide_of_state S8 (by rw [hg8']; simp [setAt])
      (by rw [hg8', hg7', hg6', hg5', hg4', hg3', hg2', hg1']; simp [setAt, postInitGlobals, initGlobals]) (by rw [hg8', hg7', hg6', hg5', hg4', hg3', hg2', hg1']; simp [setAt, postInitGlobals, initGlobals])
      (by rw [hg8', hg7', hg6', hg5', hg4', hg3', hg2', hg1']; simp [setAt, postInitGlobals, initGlobals]) (by rw [hg8', hg7', hg6', hg5', hg4', hg3', hg2', hg1']; simp [setAt, postInitGlobals, initGlobals])
      (noConst_of_all rfl)
  obtain ⟨_, hg9, ⟨S9⟩⟩ := kernelExecState_expr_mk_lam S8 ((S8.hMatch.hExprV 5).mpr (by decide))
    ((S8.hMatch.hExprV 2).mpr (by decide)) (hS8.toExprStepSide S8.hMatch) step9_empty step9_exec
  have hS8d5 : S8.f3.arena.denoteExpr 5 = betaIdType := by simpa [witnessExprs6, betaIdType] using S8.hMatch.hExprD 5 (by decide)
  have hS8d2 : S8.f3.arena.denoteExpr 2 = .bvar 0 := by simpa [witnessExprs6] using S8.hMatch.hExprD 2 (by decide)
  rw [hS8d5, hS8d2, List.append_assoc] at S9
  have hg9' : g9 = setAt g8 3 9 := by
    rw [hg9, show g8 3 + 1 = 9 by rw [hg8']; simp [setAt]]
  -- Step 10
  have hS9 : ConcreteExprSide m9 g9 (witnessExprs6 ++ [.lam 2 (.bvar 0) (.bvar 0) 0, .lam 1 (.sort (.succ .zero)) (.lam 2 (.bvar 0) (.bvar 0) 0) 0, .lam 3 betaIdType (.bvar 0) 0]) :=
    concreteExprSide_of_state S9 (by rw [hg9']; simp [setAt])
      (by rw [hg9', hg8', hg7', hg6', hg5', hg4', hg3', hg2', hg1']; simp [setAt, postInitGlobals, initGlobals]) (by rw [hg9', hg8', hg7', hg6', hg5', hg4', hg3', hg2', hg1']; simp [setAt, postInitGlobals, initGlobals])
      (by rw [hg9', hg8', hg7', hg6', hg5', hg4', hg3', hg2', hg1']; simp [setAt, postInitGlobals, initGlobals]) (by rw [hg9', hg8', hg7', hg6', hg5', hg4', hg3', hg2', hg1']; simp [setAt, postInitGlobals, initGlobals])
      (noConst_of_all rfl)
  have hspec10 : ValidNewExpr S9.f3.arena 4 8 7 0 0 0 0 (.app (S9.f3.arena.denoteExpr 8) (S9.f3.arena.denoteExpr 7)) :=
    Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, (S9.hMatch.hExprV 8).mpr (by decide), (S9.hMatch.hExprV 7).mpr (by decide), rfl⟩)))
  obtain ⟨_, hg10, ⟨S10⟩⟩ := kernelExecState_expr_intern S9 hspec10 (fun _ _ h => by cases h)
    (hS9.toExprStepSide S9.hMatch) step10_empty step10_exec
  have hS9d8 : S9.f3.arena.denoteExpr 8 = .lam 3 betaIdType (.bvar 0) 0 := by simpa [witnessExprs6] using S9.hMatch.hExprD 8 (by decide)
  have hS9d7 : S9.f3.arena.denoteExpr 7 = .lam 1 (.sort (.succ .zero)) (.lam 2 (.bvar 0) (.bvar 0) 0) 0 := by simpa [witnessExprs6] using S9.hMatch.hExprD 7 (by decide)
  rw [hS9d8, hS9d7, List.append_assoc] at S10
  have hg10' : g10 = setAt g9 3 10 := by
    rw [hg10, show g9 3 + 1 = 10 by rw [hg9']; simp [setAt]]
  exact ⟨hg1', hg2', hg3', hg4', hg5', hg6', hg7', hg8', hg9', hg10',
         ⟨S1⟩, ⟨S2⟩, ⟨S3⟩, ⟨S4⟩, ⟨S5⟩, ⟨S6⟩, ⟨S7⟩, ⟨S8⟩, ⟨S9⟩, ⟨S10⟩⟩

/-- Concrete 6-step `ExecKernel` prefix from `postInitMem` to `(m6, g6)` containing `betaIdType` at id `5`. -/
theorem witness_polyIdAx_prefix {envM : ModuleEnv} {ds : List VDecl} {m' : ByteMem} {g' : Nat → UInt32} {env' : VEnv}
    (hRest : ExecKernelTrace envM witnessLvls witnessExprs6 m6 g6 [] ds m' g' env') :
    ExecKernel envM postInitMem postInitGlobals [] ds m' g' env' := by
  obtain ⟨hg1, hg2, hg3, hg4, hg5, hg6, _, _, _, _, ⟨S1⟩, ⟨S2⟩, ⟨S3⟩, ⟨S4⟩, ⟨S5⟩, _, _, _, _, _⟩ := g_step_eqs
  have hS1 := concreteExprSide_of_state S1 (by rw [hg1]; simp [setAt, postInitGlobals, initGlobals])
    (by rw [hg1]; simp [setAt, postInitGlobals, initGlobals]) (by rw [hg1]; simp [setAt, postInitGlobals, initGlobals])
    (by rw [hg1]; simp [setAt, postInitGlobals, initGlobals]) (by rw [hg1]; simp [setAt, postInitGlobals, initGlobals]) (noConst_of_all rfl)
  have hS2 := concreteExprSide_of_state S2 (by rw [hg2]; simp [setAt])
    (by rw [hg2, hg1]; simp [setAt, postInitGlobals, initGlobals]) (by rw [hg2, hg1]; simp [setAt, postInitGlobals, initGlobals])
    (by rw [hg2, hg1]; simp [setAt, postInitGlobals, initGlobals]) (by rw [hg2, hg1]; simp [setAt, postInitGlobals, initGlobals]) (noConst_of_all rfl)
  have hS3 := concreteExprSide_of_state S3 (by rw [hg3]; simp [setAt])
    (by rw [hg3, hg2, hg1]; simp [setAt, postInitGlobals, initGlobals]) (by rw [hg3, hg2, hg1]; simp [setAt, postInitGlobals, initGlobals])
    (by rw [hg3, hg2, hg1]; simp [setAt, postInitGlobals, initGlobals]) (by rw [hg3, hg2, hg1]; simp [setAt, postInitGlobals, initGlobals]) (noConst_of_all rfl)
  have hS4 := concreteExprSide_of_state S4 (by rw [hg4]; simp [setAt])
    (by rw [hg4, hg3, hg2, hg1]; simp [setAt, postInitGlobals, initGlobals]) (by rw [hg4, hg3, hg2, hg1]; simp [setAt, postInitGlobals, initGlobals])
    (by rw [hg4, hg3, hg2, hg1]; simp [setAt, postInitGlobals, initGlobals]) (by rw [hg4, hg3, hg2, hg1]; simp [setAt, postInitGlobals, initGlobals]) (noConst_of_all rfl)
  have hS5 := concreteExprSide_of_state S5 (by rw [hg5]; simp [setAt])
    (by rw [hg5, hg4, hg3, hg2, hg1]; simp [setAt, postInitGlobals, initGlobals]) (by rw [hg5, hg4, hg3, hg2, hg1]; simp [setAt, postInitGlobals, initGlobals])
    (by rw [hg5, hg4, hg3, hg2, hg1]; simp [setAt, postInitGlobals, initGlobals]) (by rw [hg5, hg4, hg3, hg2, hg1]; simp [setAt, postInitGlobals, initGlobals]) (noConst_of_all rfl)
  exact
    ExecKernelTrace.allocLevelSucc (by decide) step1_miss (by decide) (by decide)
      (fun _ h => by simp at h; omega)
      (fun slot hs => by
        obtain ⟨m1', m2', m_init, hm1, hm2, hwc, _, ⟨S0⟩⟩ := postKernelInit_kernelExecState
        rw [postInitMem_eq_of_init hm1 hm2 hwc] at S0
        have hlt := S0.f3.hdidLtCnt slot hs
        have h0 : postInitMem.read32 (envHtAddr slot) = 0 := u32_eq_of_toNat (by
          have h1 : (postInitGlobals 5).toNat = 1 := rfl; have h0n : (0 : UInt32).toNat = 0 := rfl; omega)
        dsimp only; rw [h0]; intro hne; exact absurd rfl hne)
      (fun _ => rfl) step1_exec <|
    ExecKernelTrace.allocExprSort (by decide) step2_hlp01 hS1 step2_empty step2_l1 step2_exec <|
    ExecKernelTrace.allocExprBVar (by decide) hS2 step3_empty step3_l1 step3_exec <|
    ExecKernelTrace.allocExprBVar (by decide) hS3 step4_empty step4_l1 step4_exec <|
    ExecKernelTrace.allocExprForall (by decide) (by decide) hS4 step5_empty step5_exec <|
    ExecKernelTrace.allocExprForall (by decide) (by decide) hS5 step6_empty step6_exec <|
    hRest

/-- Concrete 10-step `ExecKernel` prefix from `postInitMem` to `(m10, g10)` containing
    `betaIdType` at id `5` and `betaIdVal` at id `9`. -/
theorem witness_betaId_prefix {envM : ModuleEnv} {ds : List VDecl} {m' : ByteMem} {g' : Nat → UInt32} {env' : VEnv}
    (hRest : ExecKernelTrace envM witnessLvls witnessExprs10 m10 g10 [] ds m' g' env') :
    ExecKernel envM postInitMem postInitGlobals [] ds m' g' env' := by
  obtain ⟨hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8, hg9, _, _, _, _, _, _, ⟨S6⟩, ⟨S7⟩, ⟨S8⟩, ⟨S9⟩, _⟩ := g_step_eqs
  have hS6 := concreteExprSide_of_state S6 (by rw [hg6]; simp [setAt])
    (by rw [hg6, hg5, hg4, hg3, hg2, hg1]; simp [setAt, postInitGlobals, initGlobals]) (by rw [hg6, hg5, hg4, hg3, hg2, hg1]; simp [setAt, postInitGlobals, initGlobals])
    (by rw [hg6, hg5, hg4, hg3, hg2, hg1]; simp [setAt, postInitGlobals, initGlobals]) (by rw [hg6, hg5, hg4, hg3, hg2, hg1]; simp [setAt, postInitGlobals, initGlobals]) (noConst_of_all rfl)
  have hS7 := concreteExprSide_of_state S7 (by rw [hg7]; simp [setAt])
    (by rw [hg7, hg6, hg5, hg4, hg3, hg2, hg1]; simp [setAt, postInitGlobals, initGlobals]) (by rw [hg7, hg6, hg5, hg4, hg3, hg2, hg1]; simp [setAt, postInitGlobals, initGlobals])
    (by rw [hg7, hg6, hg5, hg4, hg3, hg2, hg1]; simp [setAt, postInitGlobals, initGlobals]) (by rw [hg7, hg6, hg5, hg4, hg3, hg2, hg1]; simp [setAt, postInitGlobals, initGlobals]) (noConst_of_all rfl)
  have hS8 := concreteExprSide_of_state S8 (by rw [hg8]; simp [setAt])
    (by rw [hg8, hg7, hg6, hg5, hg4, hg3, hg2, hg1]; simp [setAt, postInitGlobals, initGlobals]) (by rw [hg8, hg7, hg6, hg5, hg4, hg3, hg2, hg1]; simp [setAt, postInitGlobals, initGlobals])
    (by rw [hg8, hg7, hg6, hg5, hg4, hg3, hg2, hg1]; simp [setAt, postInitGlobals, initGlobals]) (by rw [hg8, hg7, hg6, hg5, hg4, hg3, hg2, hg1]; simp [setAt, postInitGlobals, initGlobals]) (noConst_of_all rfl)
  have hS9 := concreteExprSide_of_state S9 (by rw [hg9]; simp [setAt])
    (by rw [hg9, hg8, hg7, hg6, hg5, hg4, hg3, hg2, hg1]; simp [setAt, postInitGlobals, initGlobals]) (by rw [hg9, hg8, hg7, hg6, hg5, hg4, hg3, hg2, hg1]; simp [setAt, postInitGlobals, initGlobals])
    (by rw [hg9, hg8, hg7, hg6, hg5, hg4, hg3, hg2, hg1]; simp [setAt, postInitGlobals, initGlobals]) (by rw [hg9, hg8, hg7, hg6, hg5, hg4, hg3, hg2, hg1]; simp [setAt, postInitGlobals, initGlobals]) (noConst_of_all rfl)
  exact witness_polyIdAx_prefix <|
    ExecKernelTrace.allocExprLam (by decide) (by decide) hS6 step7_empty step7_exec <|
    ExecKernelTrace.allocExprLam (by decide) (by decide) hS7 step8_empty step8_exec <|
    ExecKernelTrace.allocExprLam (by decide) (by decide) hS8 step9_empty step9_exec <|
    ExecKernelTrace.allocExprApp (by decide) (by decide) hS9 step10_empty step10_exec <|
    hRest

theorem g6_decl_bounds :
    ¬((g6 5 + 1 : UInt32) ≤ 1) ∧ (g6 5 + 1).toNat ≤ declMaxEntries ∧
    ¬(g6 40 < (0xFFFFF : UInt32) ∧ g6 40 >>> (1 : UInt32) < g6 5 + 1) := by
  obtain ⟨hg1, hg2, hg3, hg4, hg5, hg6, _⟩ := g_step_eqs
  rw [hg6, hg5, hg4, hg3, hg2, hg1]; simp [setAt, postInitGlobals, initGlobals, declMaxEntries]

theorem g10_decl_bounds :
    ¬((g10 5 + 1 : UInt32) ≤ 1) ∧ (g10 5 + 1).toNat ≤ declMaxEntries ∧
    ¬(g10 40 < (0xFFFFF : UInt32) ∧ g10 40 >>> (1 : UInt32) < g10 5 + 1) := by
  obtain ⟨hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8, hg9, hg10, _⟩ := g_step_eqs
  rw [hg10, hg9, hg8, hg7, hg6, hg5, hg4, hg3, hg2, hg1]; simp [setAt, postInitGlobals, initGlobals, declMaxEntries]

set_option maxRecDepth 8192 in
theorem m6_noLp_5 : exprHasLpBit m6 5 = false := rfl
set_option maxRecDepth 8192 in
theorem m10_noLp_5 : exprHasLpBit m10 5 = false := rfl
set_option maxRecDepth 8192 in
theorem m10_noLp_9 : exprHasLpBit m10 9 = false := rfl

end Proofs.KernelWitness
