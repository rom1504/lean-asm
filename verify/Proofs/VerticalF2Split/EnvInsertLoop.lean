import Proofs.VerticalF2Split.EntryHelpers
import Proofs.VerticalF2Split.CoreMem

namespace Proofs.VerticalF2Entry

open Wasm Kernel Spec Generated.Vertical Proofs.VerticalCore Proofs.ByteSteps
open Proofs.VerticalLeaf Proofs.VerticalF2

-- =============================================================================
-- 2. `ArenaValid` Preservation across `$env_insert` (func 233) — ZERO Unproven Callees!
-- =============================================================================

/--
  Helper: stepping the `$env_insert` linear-probing loop (`envInsertLoop`) starting from
  `(slot = probeSlot startSlot mask k, probes = k)`.
  If it returns `[1]` (via `.ret`), there exists `j ≥ k` with `j ≤ mask.toNat` such that:
  - every slot `probeSlot startSlot mask t` for `k ≤ t < j` was non-empty (`≠ 0`),
  - `slot* = probeSlot startSlot mask j` was empty (`= 0`),
  - `m'` is obtained from `m` by `m.store32 (envHtAddr slot*) did = some m'`,
  - `g' = g`!
-/
theorem eval_env_insert_loop
    {envM : ModuleEnv} (h4 : envM 4 = verticalEnv 4) (h222 : envM 213 = verticalEnv 213)
    {f : Nat} {did dname mask startSlot : UInt32} {g : Nat → UInt32} {m : ByteMem}
    (_hstartLe : startSlot.toNat ≤ mask.toNat) (hmaskLe : mask.toNat ≤ 0x1FFFFF)
    {k : Nat} {locals : Nat → UInt32} {c : Control} {st' : ByteState} {res : UInt32}
    (hl0 : locals 0 = did) (hl1 : locals 1 = dname) (hl2 : locals 2 = mask)
    (hl3 : locals 3 = probeSlot startSlot mask k) (hl4 : locals 4 = UInt32.ofNat k)
    (hkLe : k ≤ mask.toNat + 1)
    (hloop : byteEvalInstr envM f (.loop .empty envInsertLoop) ⟨locals, g, m, []⟩ = .ok c st')
    (hret : c = .ret ∧ takeResults 1 st'.stack = some [res] ∧ res ≠ 0) :
    ∃ j : Nat, k ≤ j ∧ j ≤ mask.toNat ∧
      (∀ t : Nat, k ≤ t → t < j → m.read32 (envHtAddr (probeSlot startSlot mask t)) ≠ 0) ∧
      m.read32 (envHtAddr (probeSlot startSlot mask j)) = 0 ∧
      m.store32 (envHtAddr (probeSlot startSlot mask j)) did = some st'.mem ∧
      st'.globals = g := by
  induction f using Nat.strongRecOn generalizing k locals with
  | ind f ih =>
    obtain ⟨fb, cb, st1, hlt, hbody, hcont⟩ := step_loop_instr hloop
    unfold envInsertLoop at hbody
    obtain ⟨_, _, hbody⟩ := step_localGet hbody; rw [hl4] at hbody
    obtain ⟨_, _, hbody⟩ := step_localGet hbody; rw [hl2] at hbody
    obtain ⟨_, _, hbody⟩ := step_i32GtU hbody
    rcases step_brIf hbody with ⟨_, rfl, rfl⟩ | ⟨hnotGt, _, _, hbody⟩
    · -- `brIf 1` taken -> `cb = .br 1`, so `c = .br 0`, contradicting `c = .ret`!
      rcases hcont with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, rfl, _⟩ | ⟨h1, _⟩
      · cases h1
      · cases h1
      · cases hret.1
      · cases h1
    · -- `k ≤ mask.toNat`
      have hkLeM : k ≤ mask.toNat := Decidable.byContradiction fun hgt => by
        have hgt' : mask.toNat < k := by omega
        have hof : (UInt32.ofNat k).toNat = k := by
          rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
        have hltU : mask < UInt32.ofNat k := by rw [UInt32.lt_iff_toNat_lt, hof]; exact hgt'
        simp [hltU, boolToU32] at hnotGt
      obtain ⟨_, _, hbody⟩ := step_i32Const hbody
      obtain ⟨_, _, hbody⟩ := step_localGet hbody; rw [hl3] at hbody
      obtain ⟨_, _, hbody⟩ := step_i32Const hbody
      obtain ⟨_, _, hbody⟩ := step_i32Shl hbody
      obtain ⟨_, _, hbody⟩ := step_i32Add hbody
      have hslotAddr : (880803840 : UInt32) + (probeSlot startSlot mask k <<< (2 &&& 31)) =
          envHtAddr (probeSlot startSlot mask k) := rfl
      rw [hslotAddr] at hbody
      obtain ⟨_, _, hbody⟩ := step_localSet hbody
      obtain ⟨_, _, hbody⟩ := step_localGet hbody
      simp only [setAt, beq_self_eq_true, ↓reduceIte] at hbody
      obtain ⟨_, ea, _, hea, hbody⟩ := step_i32Load hbody
      have heaEq : ea = envHtAddr (probeSlot startSlot mask k) := by
        rw [effectiveAddr_zero] at hea; exact Option.some.inj hea.symm
      rw [heaEq] at hbody
      obtain ⟨_, _, hbody⟩ := step_localSet hbody
      obtain ⟨_, _, hbody⟩ := step_localGet hbody
      simp only [setAt, beq_self_eq_true, ↓reduceIte] at hbody
      obtain ⟨_, _, hbody⟩ := step_i32Eqz hbody
      by_cases hcur0 : m.read32 (envHtAddr (probeSlot startSlot mask k)) = 0
      · -- Found empty slot at `j = k`!
        rw [hcur0] at hbody
        obtain ⟨_, _, _, _, _, _, hth, hrest⟩ := step_ifElse_true (by decide) hbody
        obtain ⟨_, _, hth⟩ := step_localGet hth
        simp only [setAt, beq_iff_eq, show (7 : Nat) ≠ 5 by decide, beq_self_eq_true, ↓reduceIte] at hth
        obtain ⟨_, _, hth⟩ := step_localGet hth
        simp only [setAt, beq_iff_eq, show (0 : Nat) ≠ 5 by decide, show (0 : Nat) ≠ 7 by decide, ↓reduceIte] at hth
        rw [hl0] at hth
        obtain ⟨_, eaS, mS, _, heaS, hstS, hth⟩ := step_i32Store hth
        have heaSEq : eaS = envHtAddr (probeSlot startSlot mask k) := by
          rw [effectiveAddr_zero] at heaS; exact Option.some.inj heaS.symm
        rw [heaSEq] at hstS
        obtain ⟨_, _, hth⟩ := step_i32Const hth
        obtain ⟨rfl, rfl⟩ := step_ret hth
        rcases hrest with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
        · cases h1
        · cases h1
        · cases h1
        · rcases hcont with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, _, rfl⟩
          · cases h1
          · cases h1
          · cases h1
          · exact ⟨k, Nat.le_refl _, hkLeM, fun t h1 h2 => by omega, hcur0, hstS, rfl⟩
      · -- Slot `k` is occupied (`cur ≠ 0`), check duplicate name then advance to `k + 1`
        have hcondF : (boolToU32 (m.read32 (envHtAddr (probeSlot startSlot mask k)) == 0) != 0) = false := by
          have hb : (m.read32 (envHtAddr (probeSlot startSlot mask k)) == 0) = false := beq_false_of_ne hcur0
          rw [hb]; decide
        obtain ⟨_, _, hbody⟩ := step_ifElse_false_empty hcondF hbody
        obtain ⟨_, _, hbody⟩ := step_localGet hbody
        simp only [setAt, beq_self_eq_true, ↓reduceIte] at hbody
        have henv222 : envM 213 = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_decl_addr } := by
          rw [h222]; rfl
        obtain ⟨_, _, _, _, _, _, _, _, _, hp222, _, hc222, ht222, hbody⟩ :=
          step_call henv222 decode_chk_decl_addr hbody
        simp only [popArgs] at hp222; cases hp222
        simp only [List.nil_append] at hc222
        obtain ⟨_, hs222, hg222, hm222⟩ := eval_chk_decl_addr_any hc222
        rw [hs222] at ht222; simp only [takeResults] at ht222; cases ht222
        rw [hg222, hm222] at hbody; dsimp only at hbody
        obtain ⟨_, _, hbody⟩ := step_i32Const hbody
        obtain ⟨_, _, hbody⟩ := step_i32Add hbody
        obtain ⟨_, eaN, _, heaN, hbody⟩ := step_i32Load hbody
        obtain ⟨_, _, hbody⟩ := step_localSet hbody
        obtain ⟨_, _, hbody⟩ := step_localGet hbody
        simp only [setAt, beq_self_eq_true, ↓reduceIte] at hbody
        obtain ⟨_, _, hbody⟩ := step_localGet hbody
        simp only [setAt, beq_iff_eq, show (1 : Nat) ≠ 6 by decide, show (1 : Nat) ≠ 5 by decide,
          show (1 : Nat) ≠ 7 by decide, ↓reduceIte] at hbody
        rw [hl1] at hbody
        obtain ⟨_, _, hbody⟩ := step_i32Eq hbody
        by_cases hdup : m.read32 eaN = dname
        · -- Duplicate branch returns `[0]`, contradicting `st'.stack = [1]`!
          rw [hdup] at hbody
          obtain ⟨_, _, _, _, _, _, hthD, hrestD⟩ := step_ifElse_true (by simp [boolToU32]) hbody
          -- Trace `set_error; i32.const 0; ret`:
          obtain ⟨_, _, hthD⟩ := step_i32Const hthD
          obtain ⟨_, _, hthD⟩ := step_localGet hthD
          obtain ⟨_, _, hthD⟩ := step_localGet hthD
          have henv4 : envM 4 = some { numParams := 3, numResults := 0, rawBytes := rawBody_set_error } := by
            rw [h4]; rfl
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hthD⟩ := step_call henv4 decode_set_error hthD
          obtain ⟨_, _, hthD⟩ := step_i32Const hthD
          obtain ⟨rfl, rfl⟩ := step_ret hthD
          rcases hrestD with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
          · cases h1
          · cases h1
          · cases h1
          · rcases hcont with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, _, rfl⟩
            · cases h1
            · cases h1
            · cases h1
            · have h0r : (0 : UInt32) = res := by simpa [takeResults] using hret.2.1
              exact absurd h0r.symm hret.2.2
        · -- Not duplicate -> advance `slot` and `probes`, `br 0`
          have hdupF : (boolToU32 (m.read32 eaN == dname) != 0) = false := by
            have hb : (m.read32 eaN == dname) = false := beq_false_of_ne hdup
            rw [hb]; decide
          obtain ⟨_, _, hbody⟩ := step_ifElse_false_empty hdupF hbody
          obtain ⟨_, _, hbody⟩ := step_localGet hbody
          simp only [setAt, beq_iff_eq, show (3 : Nat) ≠ 6 by decide, show (3 : Nat) ≠ 5 by decide,
            show (3 : Nat) ≠ 7 by decide, ↓reduceIte] at hbody; rw [hl3] at hbody
          obtain ⟨_, _, hbody⟩ := step_i32Const hbody
          obtain ⟨_, _, hbody⟩ := step_i32Add hbody
          obtain ⟨_, _, hbody⟩ := step_localGet hbody
          simp only [setAt, beq_iff_eq, show (2 : Nat) ≠ 6 by decide, show (2 : Nat) ≠ 5 by decide,
            show (2 : Nat) ≠ 7 by decide, ↓reduceIte] at hbody; rw [hl2] at hbody
          obtain ⟨_, _, hbody⟩ := step_i32And hbody
          obtain ⟨_, _, hbody⟩ := step_localSet hbody
          obtain ⟨_, _, hbody⟩ := step_localGet hbody
          simp only [setAt, beq_iff_eq, show (4 : Nat) ≠ 3 by decide, show (4 : Nat) ≠ 6 by decide,
            show (4 : Nat) ≠ 5 by decide, show (4 : Nat) ≠ 7 by decide, ↓reduceIte] at hbody; rw [hl4] at hbody
          obtain ⟨_, _, hbody⟩ := step_i32Const hbody
          obtain ⟨_, _, hbody⟩ := step_i32Add hbody
          obtain ⟨_, _, hbody⟩ := step_localSet hbody
          obtain ⟨rfl, rfl⟩ := step_br hbody
          rcases hcont with ⟨h1, _⟩ | ⟨_, hnext⟩ | ⟨_, h1, _⟩ | ⟨h1, _⟩
          · cases h1
          · have hnext4 : UInt32.ofNat k + 1 = UInt32.ofNat (k + 1) := by
              rw [show (1 : UInt32) = UInt32.ofNat 1 from rfl, ← UInt32.ofNat_add]
            have hl3' : setAt (setAt (setAt (setAt (setAt locals 7 (envHtAddr (probeSlot startSlot mask k))) 5
                (m.read32 (envHtAddr (probeSlot startSlot mask k)))) 6 (m.read32 eaN)) 3
                ((probeSlot startSlot mask k + 1) &&& mask)) 4 (UInt32.ofNat k + 1) 3 =
                probeSlot startSlot mask (k + 1) := by
              simp only [setAt, beq_iff_eq, show (3 : Nat) ≠ 4 by decide, beq_self_eq_true, ↓reduceIte]; rfl
            have hl4' : setAt (setAt (setAt (setAt (setAt locals 7 (envHtAddr (probeSlot startSlot mask k))) 5
                (m.read32 (envHtAddr (probeSlot startSlot mask k)))) 6 (m.read32 eaN)) 3
                ((probeSlot startSlot mask k + 1) &&& mask)) 4 (UInt32.ofNat k + 1) 4 =
                UInt32.ofNat (k + 1) := by
              simp only [setAt, beq_self_eq_true, ↓reduceIte, hnext4]
            obtain ⟨j, hkj, hjM, hprev, hj0, hst, hge⟩ := @ih fb hlt (k + 1) _
              (by simp [setAt, hl0]) (by simp [setAt, hl1]) (by simp [setAt, hl2])
              hl3' hl4' (by omega) hnext
            refine ⟨j, by omega, hjM, fun t ht1 ht2 => ?_, hj0, hst, hge⟩
            by_cases htk : t = k
            · subst htk; exact hcur0
            · exact hprev t (by omega) ht2
          · cases h1
          · cases h1

end Proofs.VerticalF2Entry
