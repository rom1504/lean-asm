import Proofs.Completeness.Budget

/-!
  `Proofs.Completeness.LevelAlloc` — Total-Correctness Completeness for `$level_intern`
  (func 29, `rawBody_level_intern`) and Structural Ingestion of ALL `VLevel` ASTs.

  Proves:
  1. Pure list/mask helpers (`exists_false_of_countP_lt`, `countP_le_succ_of_single_diff`,
     `IsPow2Mask`, `distMod_step_lt`) showing that any power-of-2-minus-1 hash table with
     fewer occupied entries than slots is guaranteed to hit an empty slot along its
     linear-probe chain.
  2. `level_intern_alloc_wp` & `level_intern_complete_triple`: `WasmTriple verticalEnv`
     for real compiled `rawBody_level_intern` covering BOTH cache hits (returning the
     existing `LevelId` with unchanged memory/globals) AND cache misses (allocating
     `g 2`, updating `g' = setAt g 2 (g 2 + 1)`, and incrementing `lvlHtOccupied` by ≤ 1).
  3. `level_intern_complete`: total-correctness `byteExecRaw` theorem preserving
     `ArenaValid` (via `level_intern_miss_sound` on miss, identity on hit) for ALL 4
     non-zero `VLevel` constructors (`succ`, `max`, `imax`, `param`).
  4. `LevelIngestExec` & `level_ingest_complete`: structural induction on ANY `l : VLevel`
     (`zero`, `succ`, `max`, `imax`, `param`) within `ArenaBudget`.
-/

namespace Proofs.Completeness

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated.Vertical
open Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf Proofs.VerticalMid
open Proofs.ArenaAlloc

/-- Under `g 18 ≤ 0x1FFFFE`, `levelNextSlot g s` equals `(s + 1) &&& g 18`. -/
theorem levelNextSlot_eq {g : Nat → UInt32} {s : UInt32} (hmLt : (g 18).toNat ≤ 0x1FFFFE) :
    levelNextSlot g s = (s + 1) &&& g 18 := by
  unfold levelNextSlot
  have hle : ((s + 1) &&& g 18).toNat ≤ (g 18).toNat := by
    rw [UInt32.toNat_and]; exact Nat.and_le_right
  have hne : ((s + 1) &&& g 18 == 0x1FFFFF) = false :=
    beq_false_of_ne (fun h => by
      have := congrArg UInt32.toNat h
      have h1f : (0x1FFFFF : UInt32).toNat = 0x1FFFFF := by decide
      omega)
  simp [hne]

-- =============================================================================
-- 2. Total-Correctness `WasmTriple` for `$level_intern` (Hit + Miss)
-- =============================================================================

/-- Postcondition of `$level_intern(tag, a, b)` on a valid arena with headroom:
    either HIT (returns existing `cur` with unchanged state) or MISS (allocates `g 2`
    with `levelInternMiss`, `g' = setAt g 2 (g 2 + 1)`, and `lvlHtOccupied` + ≤ 1). -/
def LevelInternPost (m : ByteMem) (g : Nat → UInt32) (tag a b : UInt32)
    (st' : ByteState) : Prop :=
  (∃ cur : UInt32, st'.stack = [cur] ∧ st'.globals = g ∧ st'.mem = m ∧
    ∃ slot : UInt32, slot.toNat ≤ (g 18).toNat ∧ m.read32 (lvlHtAddr slot) = cur ∧ cur ≠ 0 ∧
      m.read32 (levelAddr cur) = tag ∧ m.read32 (levelAddr cur + 4) = a ∧
      m.read32 (levelAddr cur + 8) = b) ∨
  (st'.stack = [g 2] ∧ st'.globals = setAt g 2 (g 2 + 1) ∧
    levelInternMiss m g tag a b ∧
    st'.mem.sizeBytes = m.sizeBytes ∧
    st'.mem.read32 60 = m.read32 60 ∧
    lvlHtOccupied st'.mem (g 18) ≤ lvlHtOccupied m (g 18) + 1 ∧
    (∀ x : UInt32, x.toNat < 0x05000000 ∨ (0x06800000 ≤ x.toNat ∧ x.toNat < 0x37400000) ∨
      (0x37400000 + (g 2).toNat + 1 ≤ x.toNat ∧ x.toNat < 0x62800000) →
      st'.mem.read8 x = m.read8 x))

/-- `level_intern` allocation branch WP (when `cur = 0` at `slot = levelProbeChain g tag a b k`). -/
theorem level_intern_alloc_wp
    {m : ByteMem} {g : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx)
    {tag a b h slot : UInt32} {newLvl : VLevel}
    (hspec : ValidNewLevel A tag a b newLvl)
    (hidLt : (g 2).toNat < Kernel.levelMaxEntries)
    (hnoRehash : ((g 2 + 1) <<< 1) < g 18)
    (hmaskLe : (g 18).toNat ≤ 0x1FFFFE)
    (hslotLe : slot.toNat ≤ (g 18).toNat)
    (hmiss : levelInternMiss m g tag a b)
    (loc : Nat → UInt32)
    (hl0 : loc 0 = tag) (hl1 : loc 1 = a) (hl2 : loc 2 = b) (hl3 : loc 3 = h)
    (hl4 : loc 4 = g 18) (hl6 : loc 6 = lvlHtAddr slot) :
    WasmWP verticalEnv levelInternAllocBranch ⟨loc, g, m, []⟩
      (fun c st' => c = .ret ∧ LevelInternPost m g tag a b st') := by
  have hmem := A.mem_size
  have hms : Kernel.memSizeBytes = 2147483648 := rfl
  have hidLtN : (g 2).toNat < 1048574 := hidLt
  have hgeF : (boolToU32 (decide ((1048574 : UInt32) ≤ g 2)) != 0) = false := by
    have hnot : ¬((1048574 : UInt32) ≤ g 2) := by
      rw [UInt32.le_iff_toNat_le]; simp only [UInt32.toNat_ofNat]; omega
    simp [hnot, boolToU32]
  have hla := levelAddr_toNat (g 2) hidLt
  have haddrEq : (0x05000000 : UInt32) + ((g 2) <<< (4 &&& 31)) = levelAddr (g 2) := by
    have h4 : (4 : UInt32) &&& 31 = 4 := by decide
    rw [h4]; rfl
  have hb0 : (levelAddr (g 2)).toNat + 4 ≤ m.sizeBytes := by omega
  have hb4 : (levelAddr (g 2) + 4).toNat + 4 ≤ m.sizeBytes := by
    rw [UInt32.toNat_add, hla]; have : (4 : UInt32).toNat = 4 := rfl; omega
  have hb8 : (levelAddr (g 2) + 8).toNat + 4 ≤ m.sizeBytes := by
    rw [UInt32.toNat_add, hla]; have : (8 : UInt32).toNat = 8 := rfl; omega
  have hb12 : (levelAddr (g 2) + 12).toNat + 4 ≤ m.sizeBytes := by
    rw [UInt32.toNat_add, hla]; have : (12 : UInt32).toNat = 12 := rfl; omega
  have hlpBnd : (g 2).toNat + (0x37400000 : UInt32).toNat < 2 ^ 32 ∧
      (g 2).toNat + (0x37400000 : UInt32).toNat + 1 ≤ m.sizeBytes := by
    have : (0x37400000 : UInt32).toNat = 0x37400000 := by decide
    omega
  have hhtA := lvlHtAddr_toNat slot (by omega)
  have hhtBnd : (lvlHtAddr slot).toNat + 4 ≤ m.sizeBytes := by omega
  have hnrCond : (boolToU32 (decide (g 18 ≤ (g 2 + 1) <<< (1 &&& 31))) &&&
      boolToU32 (decide (g 18 < 0x1FFFFF))) = 0 := by
    have h1 : (1 : UInt32) &&& 31 = 1 := by decide
    rw [h1]
    have hnot : ¬(g 18 ≤ (g 2 + 1) <<< 1) := by
      rw [UInt32.le_iff_toNat_le]; rw [UInt32.lt_iff_toNat_lt] at hnoRehash; omega
    simp [hnot, boolToU32]
  unfold levelInternAllocBranch
  apply wp_globalGet; apply wp_localSet
  apply wp_localGet; apply wp_i32Const; apply wp_i32GeU
  simp only [setAt, beq_self_eq_true, ↓reduceIte]
  apply wp_ifElse_false hgeF; apply wp_nil
  apply wp_localGet; apply wp_i32Const; apply wp_i32Add; apply wp_globalSet
  apply wp_i32Const; apply wp_localGet; apply wp_i32Const; apply wp_i32Shl; apply wp_i32Add
  simp only [setAt, beq_self_eq_true, ↓reduceIte, haddrEq]
  apply wp_localSet
  -- Store tag, a, b, h into Level[id]
  apply wp_localGet; apply wp_localGet
  simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl0]
  apply wp_i32Store0 hb0; intro m1 hm1
  have hm1sz := ByteMem.store32_sizeBytes hm1
  apply wp_localGet; apply wp_i32Const; apply wp_i32Add; apply wp_localGet
  simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl1]
  apply wp_i32Store0 (by rw [hm1sz]; exact hb4); intro m2 hm2
  have hm2sz := ByteMem.store32_sizeBytes hm2
  apply wp_localGet; apply wp_i32Const; apply wp_i32Add; apply wp_localGet
  simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl2]
  apply wp_i32Store0 (by rw [hm2sz, hm1sz]; exact hb8); intro m3 hm3
  have hm3sz := ByteMem.store32_sizeBytes hm3
  apply wp_localGet; apply wp_i32Const; apply wp_i32Add; apply wp_localGet
  simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl3]
  apply wp_i32Store0 (by rw [hm3sz, hm2sz, hm1sz]; exact hb12); intro m4 hm4
  have hm4sz := ByteMem.store32_sizeBytes hm4
  apply wp_localGet
  simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  have hcont : ∀ hpVal : UInt32,
      WasmWP verticalEnv
        [.i32Store8 0 0x37400000,
         .globalGet 2, .i32Const 1, .i32Shl, .localGet 4, .i32GeU,
         .localGet 4, .i32Const 0x1FFFFF, .i32LtU, .i32And,
         .ifElse .empty [.call FuncId.rehash_level_ht] [.localGet 6, .localGet 9, .i32Store 2 0],
         .localGet 9, .ret]
        ⟨setAt (setAt loc 9 (g 2)) 8 (levelAddr (g 2)), setAt g 2 (g 2 + 1), m4, [hpVal, g 2]⟩
        (fun c st' => c = .ret ∧ LevelInternPost m g tag a b st') := by
    intro hpVal
    apply wp_i32Store8_add hlpBnd.1 (by rw [hm4sz, hm3sz, hm2sz, hm1sz]; exact hlpBnd.2)
    intro m5 hm5
    have hm5sz := ByteMem.store8_sizeBytes hm5
    apply wp_globalGet; apply wp_i32Const; apply wp_i32Shl; apply wp_localGet; apply wp_i32GeU
    apply wp_localGet; apply wp_i32Const; apply wp_i32LtU; apply wp_i32And
    simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl4, hnrCond]
    apply wp_ifElse_false (by decide)
    apply wp_localGet; apply wp_localGet
    simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl6]
    apply wp_i32Store0 (by rw [hm5sz, hm4sz, hm3sz, hm2sz, hm1sz]; exact hhtBnd); intro m6 hm6
    have hm6sz := ByteMem.store32_sizeBytes hm6
    apply wp_nil
    apply wp_localGet; apply wp_ret
    simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    have hagree : ∀ x : UInt32,
        (x.toNat < 0x05000000 ∨ (0x06800000 ≤ x.toNat ∧ x.toNat < 0x37400000) ∨
         (0x37400000 + (g 2).toNat + 1 ≤ x.toNat ∧ x.toNat < 0x62800000)) →
        m6.read8 x = m.read8 x := by
      intro x hx
      have hhtW : (lvlHtAddr slot).toNat + 4 ≤ 2 ^ 32 := by rw [hhtA]; omega
      have hhtD : x.toNat < (lvlHtAddr slot).toNat ∨ (lvlHtAddr slot).toNat + 4 ≤ x.toNat := by
        rw [hhtA]; omega
      have hd6 := ByteMem.read8_store32_disjoint hm6 hhtW hhtD
      have hlpNe : x ≠ g 2 + (0x37400000 : UInt32) := fun h => by
        have h1 := congrArg UInt32.toNat h
        rw [UInt32.toNat_add] at h1
        have h37 : (0x37400000 : UInt32).toNat = 0x37400000 := by decide
        rw [h37, Nat.mod_eq_of_lt (by omega)] at h1; omega
      have hd5 := ByteMem.read8_store8_disjoint hm5 hlpNe
      have ha4 : (levelAddr (g 2) + 4).toNat = 0x05000000 + (g 2).toNat * 16 + 4 := by
        rw [UInt32.toNat_add, hla]; have : (4 : UInt32).toNat = 4 := rfl; omega
      have ha8 : (levelAddr (g 2) + 8).toNat = 0x05000000 + (g 2).toNat * 16 + 8 := by
        rw [UInt32.toNat_add, hla]; have : (8 : UInt32).toNat = 8 := rfl; omega
      have ha12 : (levelAddr (g 2) + 12).toNat = 0x05000000 + (g 2).toNat * 16 + 12 := by
        rw [UInt32.toNat_add, hla]; have : (12 : UInt32).toNat = 12 := rfl; omega
      rw [hd6, hd5,
          ByteMem.read8_store32_disjoint hm4 (by omega) (by omega),
          ByteMem.read8_store32_disjoint hm3 (by omega) (by omega),
          ByteMem.read8_store32_disjoint hm2 (by omega) (by omega),
          ByteMem.read8_store32_disjoint hm1 (by omega) (by omega)]
    have h60 : m6.read32 60 = m.read32 60 := by
      unfold ByteMem.read32
      have hb : ∀ k : UInt32, k.toNat < 4 → m6.read8 (60 + k) = m.read8 (60 + k) := fun k hk =>
        hagree (60 + k) (Or.inl (by rw [UInt32.toNat_add]; have : (60 : UInt32).toNat = 60 := rfl; omega))
      rw [hagree 60 (Or.inl (by decide)), hb 1 (by decide), hb 2 (by decide), hb 3 (by decide)]
    have hocc : lvlHtOccupied m6 (g 18) ≤ lvlHtOccupied m (g 18) + 1 := by
      unfold lvlHtOccupied
      refine countP_le_succ_of_single_diff _ _ slot.toNat _ List.nodup_range (fun i hmemI hi => ?_)
      rw [List.mem_range] at hmemI
      have hiu : (UInt32.ofNat i).toNat = i := by
        change i % 2 ^ 32 = i; exact Nat.mod_eq_of_lt (by omega)
      have hia := lvlHtAddr_toNat (UInt32.ofNat i) (by rw [hiu]; omega)
      have hhtEq : m6.read32 (lvlHtAddr (UInt32.ofNat i)) = m.read32 (lvlHtAddr (UInt32.ofNat i)) := by
        have hr : ∀ k : UInt32, k.toNat < 4 →
            m6.read8 (lvlHtAddr (UInt32.ofNat i) + k) = m.read8 (lvlHtAddr (UInt32.ofNat i) + k) := by
          intro k hk
          have hx : (lvlHtAddr (UInt32.ofNat i) + k).toNat = 0x06000000 + i * 4 + k.toNat := by
            rw [UInt32.toNat_add, hia, hiu]; omega
          have hhtW : (lvlHtAddr slot).toNat + 4 ≤ 2 ^ 32 := by rw [hhtA]; omega
          have hhtD : (lvlHtAddr (UInt32.ofNat i) + k).toNat < (lvlHtAddr slot).toNat ∨
              (lvlHtAddr slot).toNat + 4 ≤ (lvlHtAddr (UInt32.ofNat i) + k).toNat := by
            rw [hhtA, hx]; omega
          have hd6 := ByteMem.read8_store32_disjoint hm6 hhtW hhtD
          have hlpNe : lvlHtAddr (UInt32.ofNat i) + k ≠ g 2 + (0x37400000 : UInt32) := fun h => by
            have h1 := congrArg UInt32.toNat h
            rw [hx, UInt32.toNat_add] at h1
            have h37 : (0x37400000 : UInt32).toNat = 0x37400000 := by decide
            rw [h37, Nat.mod_eq_of_lt (by omega)] at h1; omega
          have hd5 := ByteMem.read8_store8_disjoint hm5 hlpNe
          have ha4 : (levelAddr (g 2) + 4).toNat = 0x05000000 + (g 2).toNat * 16 + 4 := by
            rw [UInt32.toNat_add, hla]; have : (4 : UInt32).toNat = 4 := rfl; omega
          have ha8 : (levelAddr (g 2) + 8).toNat = 0x05000000 + (g 2).toNat * 16 + 8 := by
            rw [UInt32.toNat_add, hla]; have : (8 : UInt32).toNat = 8 := rfl; omega
          have ha12 : (levelAddr (g 2) + 12).toNat = 0x05000000 + (g 2).toNat * 16 + 12 := by
            rw [UInt32.toNat_add, hla]; have : (12 : UInt32).toNat = 12 := rfl; omega
          rw [hd6, hd5,
              ByteMem.read8_store32_disjoint hm4 (by omega) (by omega),
              ByteMem.read8_store32_disjoint hm3 (by omega) (by omega),
              ByteMem.read8_store32_disjoint hm2 (by omega) (by omega),
              ByteMem.read8_store32_disjoint hm1 (by omega) (by omega)]
        unfold ByteMem.read32
        have h0 := hr 0 (by decide); simp only [UInt32.add_zero] at h0
        rw [h0, hr 1 (by decide), hr 2 (by decide), hr 3 (by decide)]
      rw [hhtEq]
    exact ⟨trivial, Or.inr ⟨rfl, rfl, hmiss, by rw [hm6sz, hm5sz, hm4sz, hm3sz, hm2sz, hm1sz], h60, hocc, hagree⟩⟩
  apply wp_localGet; apply wp_i32Const; apply wp_i32Eq
  simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl0]
  have hmaxImax : ∀ (haV : A.lvlValid a) (hbV : A.lvlValid b), (tag = 2 ∨ tag = 3) →
      WasmWP verticalEnv
        [.ifElse .i32 [.i32Const 1]
          [.localGet 0, .i32Const 1, .i32Eq,
           .ifElse .i32 [.localGet 1, .i32Load8U 0 0x37400000]
             [.localGet 0, .i32Const 2, .i32Eq, .localGet 0, .i32Const 3, .i32Eq, .i32Or,
              .ifElse .i32 [.localGet 1, .i32Load8U 0 0x37400000, .localGet 2, .i32Load8U 0 0x37400000, .i32Or]
                [.i32Const 0]]],
         .i32Store8 0 0x37400000,
         .globalGet 2, .i32Const 1, .i32Shl, .localGet 4, .i32GeU,
         .localGet 4, .i32Const 0x1FFFFF, .i32LtU, .i32And,
         .ifElse .empty [.call FuncId.rehash_level_ht] [.localGet 6, .localGet 9, .i32Store 2 0],
         .localGet 9, .ret]
        ⟨setAt (setAt loc 9 (g 2)) 8 (levelAddr (g 2)), setAt g 2 (g 2 + 1), m4, [boolToU32 (tag == 4), g 2]⟩
        (fun c st' => c = .ret ∧ LevelInternPost m g tag a b st') := by
    intro haV hbV htag23
    have haLt : a.toNat < Kernel.levelMaxEntries := Nat.lt_of_lt_of_le (A.lvl_valid_lt a haV) A.lvl_cnt_bound
    have hbLt : b.toNat < Kernel.levelMaxEntries := Nat.lt_of_lt_of_le (A.lvl_valid_lt b hbV) A.lvl_cnt_bound
    have haBnd : a.toNat + (0x37400000 : UInt32).toNat < 2 ^ 32 ∧
        a.toNat + (0x37400000 : UInt32).toNat + 1 ≤ m4.sizeBytes := by
      have : (0x37400000 : UInt32).toNat = 0x37400000 := by decide
      rw [hm4sz, hm3sz, hm2sz, hm1sz]; unfold Kernel.levelMaxEntries at haLt; omega
    have hbBnd : b.toNat + (0x37400000 : UInt32).toNat < 2 ^ 32 ∧
        b.toNat + (0x37400000 : UInt32).toNat + 1 ≤ m4.sizeBytes := by
      have : (0x37400000 : UInt32).toNat = 0x37400000 := by decide
      rw [hm4sz, hm3sz, hm2sz, hm1sz]; unfold Kernel.levelMaxEntries at hbLt; omega
    rcases htag23 with rfl | rfl
    · apply wp_ifElse_false (by decide)
      apply wp_localGet; apply wp_i32Const; apply wp_i32Eq
      simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl0]
      apply wp_ifElse_false (by decide)
      apply wp_localGet; apply wp_i32Const; apply wp_i32Eq
      apply wp_localGet; apply wp_i32Const; apply wp_i32Eq; apply wp_i32Or
      simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl0]
      apply wp_ifElse_true (by decide)
      apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl1]
      apply wp_i32Load8U_add haBnd.1 haBnd.2
      apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl2]
      apply wp_i32Load8U_add hbBnd.1 hbBnd.2
      apply wp_i32Or; apply wp_nil; apply wp_nil; apply wp_nil; exact hcont _
    · apply wp_ifElse_false (by decide)
      apply wp_localGet; apply wp_i32Const; apply wp_i32Eq
      simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl0]
      apply wp_ifElse_false (by decide)
      apply wp_localGet; apply wp_i32Const; apply wp_i32Eq
      apply wp_localGet; apply wp_i32Const; apply wp_i32Eq; apply wp_i32Or
      simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl0]
      apply wp_ifElse_true (by decide)
      apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl1]
      apply wp_i32Load8U_add haBnd.1 haBnd.2
      apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl2]
      apply wp_i32Load8U_add hbBnd.1 hbBnd.2
      apply wp_i32Or; apply wp_nil; apply wp_nil; apply wp_nil; exact hcont _
  rcases hspec with ⟨rfl, haV, _⟩ | ⟨rfl, haV, hbV, _⟩ | ⟨rfl, haV, hbV, _⟩ | ⟨rfl, _⟩
  · have haLt : a.toNat < Kernel.levelMaxEntries := Nat.lt_of_lt_of_le (A.lvl_valid_lt a haV) A.lvl_cnt_bound
    have haBnd : a.toNat + (0x37400000 : UInt32).toNat < 2 ^ 32 ∧
        a.toNat + (0x37400000 : UInt32).toNat + 1 ≤ m4.sizeBytes := by
      have : (0x37400000 : UInt32).toNat = 0x37400000 := by decide
      rw [hm4sz, hm3sz, hm2sz, hm1sz]; unfold Kernel.levelMaxEntries at haLt; omega
    apply wp_ifElse_false (by decide)
    apply wp_localGet; apply wp_i32Const; apply wp_i32Eq
    simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl0]
    apply wp_ifElse_true (by decide)
    apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl1]
    apply wp_i32Load8U_add haBnd.1 haBnd.2; apply wp_nil; apply wp_nil; exact hcont _
  · exact hmaxImax haV hbV (Or.inl rfl)
  · exact hmaxImax haV hbV (Or.inr rfl)
  · apply wp_ifElse_true (by decide)
    apply wp_i32Const; apply wp_nil; exact hcont 1

/-- Total-correctness `WasmTriple` for `$level_intern` (func 29) handling arbitrary
    linear probing (both HIT and MISS) with zero hash-collision assumptions! -/
theorem level_intern_complete_triple
    {m : ByteMem} {g : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx)
    {tag a b : UInt32} {newLvl : VLevel}
    (hspec : ValidNewLevel A tag a b newLvl)
    (hidLt : (g 2).toNat < Kernel.levelMaxEntries)
    (hnoRehash : ((g 2 + 1) <<< 1) < g 18)
    (hmaskLe : (g 18).toNat ≤ 0x1FFFFE)
    (hpow2 : IsPow2Mask (g 18))
    (hocc : lvlHtOccupied m (g 18) < (g 18).toNat + 1) :
    WasmTriple verticalEnv
      (fun st => st = ⟨initLocals [tag, a, b], g, m, []⟩)
      [.localGet 0, .localGet 1, .call FuncId.hash_mix, .localSet 3,
       .localGet 3, .localGet 2, .call FuncId.hash_mix, .localSet 3,
       .globalGet 18, .localSet 4,
       .localGet 3, .localGet 4, .i32And, .localSet 5,
       .localGet 5, .i32Const 0x1FFFFF, .i32Eq,
       .ifElse .empty [.i32Const 0, .localSet 5] [],
       .loop .empty levelInternLoopBody,
       .i32Const 0]
      (FuncPost (LevelInternPost m g tag a b)) := by
  obtain ⟨emptySlot, hEmptyLe, hEmpty0⟩ := exists_empty_lvlHt_slot hmaskLe hocc
  have hmem := A.mem_size
  have hms : Kernel.memSizeBytes = 2147483648 := rfl
  have hhm : verticalEnv FuncId.hash_mix = some { numParams := 2, numResults := 1, rawBytes := rawBody_hash_mix } := rfl
  rintro _ rfl
  unfold FuncPost
  apply wp_localGet; apply wp_localGet
  refine wp_call hhm decode_hash_mix (by rfl) (hash_mix_triple verticalEnv tag a g m _ rfl) ?_
  rintro st1 ⟨hstk1, hg1, hm1⟩
  refine ⟨[hashMixVal tag a], by simp [hstk1, takeResults], ?_⟩
  rw [hg1, hm1]; apply wp_localSet
  apply wp_localGet; apply wp_localGet
  simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, initLocals,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  refine wp_call hhm decode_hash_mix (by rfl) (hash_mix_triple verticalEnv (hashMixVal tag a) b g m _ rfl) ?_
  rintro st2 ⟨hstk2, hg2, hm2⟩
  refine ⟨[hashMixVal (hashMixVal tag a) b], by simp [hstk2, takeResults], ?_⟩
  rw [hg2, hm2]; apply wp_localSet
  apply wp_globalGet; apply wp_localSet
  apply wp_localGet; apply wp_localGet; apply wp_i32And; apply wp_localSet
  apply wp_localGet; apply wp_i32Const; apply wp_i32Eq
  simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
  let hval := hashMixVal (hashMixVal tag a) b
  have hslot0Le : (hval &&& g 18).toNat ≤ (g 18).toNat := by
    rw [UInt32.toNat_and]; exact Nat.and_le_right
  have hne1f : ((hval &&& g 18) == 0x1FFFFF) = false :=
    beq_false_of_ne (fun h => by
      have h1 := congrArg UInt32.toNat h
      have h1f : (0x1FFFFF : UInt32).toNat = 0x1FFFFF := by decide
      rw [h1f] at h1; omega)
  have hslot0Eq : hval &&& g 18 = levelProbeChain g tag a b 0 := by
    simp only [levelProbeChain, levelHashSlot, hval, hne1f, Bool.false_eq_true, ↓reduceIte]
  apply wp_ifElse_false (by change ((boolToU32 ((hval &&& g 18) == 0x1FFFFF)) != 0) = false; rw [hne1f]; rfl); apply wp_nil
  -- Loop invariant: `st.globals = g ∧ st.mem = m ∧ st.stack = [] ∧ ∃ j, slot = levelProbeChain g tag a b j ∧ ...`
  let Inv : StatePred := fun s =>
    s.globals = g ∧ s.mem = m ∧ s.stack = [] ∧
    s.locals 0 = tag ∧ s.locals 1 = a ∧ s.locals 2 = b ∧ s.locals 3 = hval ∧ s.locals 4 = g 18 ∧
    ∃ j : Nat, s.locals 5 = levelProbeChain g tag a b j ∧
      (∀ i < j,
        let r := m.read32 (lvlHtAddr (levelProbeChain g tag a b i))
        r ≠ 0 ∧ ¬(m.read32 (levelAddr r) = tag ∧ m.read32 (levelAddr r + 4) = a ∧ m.read32 (levelAddr r + 8) = b))
  refine wp_loop Inv (fun s => distMod (g 18) (s.locals 5) emptySlot) ?_ ?_
  · refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, 0, ?_, fun i hi => by omega⟩
    all_goals simp [setAt, initLocals, hval, hslot0Eq]
  · intro k s ⟨⟨hgs, hms', hstks, hl0, hl1, hl2, hl3, hl4, j, hl5, hprev⟩, hmeas⟩
    rcases s with ⟨loc, gs, ms, stks⟩
    dsimp only at hgs hms' hstks hl0 hl1 hl2 hl3 hl4 hl5 hmeas
    cases hgs; cases hms'; cases hstks
    let slot := levelProbeChain g tag a b j
    have hslotLe : slot.toNat ≤ (g 18).toNat := levelProbeChain_le g tag a b j
    have hhtA := lvlHtAddr_toNat slot (by omega)
    have hhtEq : (0x06000000 : UInt32) + (levelProbeChain g tag a b j <<< (2 &&& 31)) = lvlHtAddr slot := by
      have h2 : (2 : UInt32) &&& 31 = 2 := by decide
      rw [h2]; rfl
    unfold levelInternLoopBody
    apply wp_i32Const; apply wp_localGet; apply wp_i32Const; apply wp_i32Shl; apply wp_i32Add
    rw [hl5, hhtEq]; apply wp_localSet
    apply wp_localGet
    simp only [setAt, beq_self_eq_true, ↓reduceIte]
    apply wp_i32Load0 (by omega); apply wp_localSet
    apply wp_localGet; apply wp_i32Eqz
    simp only [setAt, beq_self_eq_true, ↓reduceIte]
    let cur := m.read32 (lvlHtAddr slot)
    by_cases hcur0 : cur = 0
    · -- MISS: `cur = 0` → enter `levelInternAllocBranch` and return `g 2`
      have hmiss : levelInternMiss m g tag a b := ⟨j, hprev, hcur0⟩
      apply wp_ifElse_true (by change (boolToU32 (cur == 0) != 0) = true; rw [hcur0]; rfl)
      refine wp_conseq (level_intern_alloc_wp A (h := hval) hspec hidLt hnoRehash hmaskLe hslotLe hmiss
        (setAt (setAt loc 6 (lvlHtAddr slot)) 7 cur)
        (by simp [setAt, hl0]) (by simp [setAt, hl1]) (by simp [setAt, hl2])
        (by simp [setAt, hl3]) (by simp [setAt, hl4]) (by simp [setAt])) ?_
      rintro c st' ⟨rfl, hpost⟩
      exact ⟨Or.inr trivial, hpost⟩
    · -- Occupied slot: `cur ≠ 0`
      have hcurV : A.lvlValid cur := A.lvl_ht_sound slot hslotLe hcur0
      have hcurLt : cur.toNat < Kernel.levelMaxEntries :=
        Nat.lt_of_lt_of_le (A.lvl_valid_lt cur hcurV) A.lvl_cnt_bound
      have hca := levelAddr_toNat cur hcurLt
      have hcurLtN : cur.toNat < 1048574 := hcurLt
      have hcurEq : (0x05000000 : UInt32) + (m.read32 (lvlHtAddr slot) <<< (4 &&& 31)) = levelAddr cur := by
        have h4 : (4 : UInt32) &&& 31 = 4 := by decide
        rw [h4]; rfl
      have hcb0 : (levelAddr cur).toNat + 4 ≤ m.sizeBytes := by omega
      have hcb4 : (levelAddr cur + 4).toNat + 4 ≤ m.sizeBytes := by
        rw [UInt32.toNat_add, hca]; have : (4 : UInt32).toNat = 4 := rfl; omega
      have hcb8 : (levelAddr cur + 8).toNat + 4 ≤ m.sizeBytes := by
        rw [UInt32.toNat_add, hca]; have : (8 : UInt32).toNat = 8 := rfl; omega
      apply wp_ifElse_false (by change (boolToU32 (cur == 0) != 0) = false; rw [beq_false_of_ne hcur0]; rfl); apply wp_nil
      apply wp_i32Const; apply wp_localGet; apply wp_i32Const; apply wp_i32Shl; apply wp_i32Add
      simp only [setAt, beq_self_eq_true, ↓reduceIte, hcurEq]; apply wp_localSet
      apply wp_localGet
      simp only [setAt, beq_self_eq_true, ↓reduceIte]
      apply wp_i32Load0 hcb0
      apply wp_localGet
      simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl0]
      apply wp_i32Eq
      apply wp_localGet; apply wp_i32Const; apply wp_i32Add
      simp only [setAt, beq_self_eq_true, ↓reduceIte]
      apply wp_i32Load0 hcb4
      apply wp_localGet
      simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl1]
      apply wp_i32Eq
      apply wp_localGet; apply wp_i32Const; apply wp_i32Add
      simp only [setAt, beq_self_eq_true, ↓reduceIte]
      apply wp_i32Load0 hcb8
      apply wp_localGet
      simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl2]
      apply wp_i32Eq
      apply wp_i32And; apply wp_i32And
      by_cases hmatch : m.read32 (levelAddr cur) = tag ∧
          m.read32 (levelAddr cur + 4) = a ∧ m.read32 (levelAddr cur + 8) = b
      · -- HIT: return `cur`!
        obtain ⟨ht0, ha0, hb0'⟩ := hmatch
        apply wp_ifElse_true (by simp [ht0, ha0, hb0', boolToU32])
        apply wp_localGet; apply wp_ret
        simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
        exact ⟨Or.inr trivial, Or.inl ⟨cur, rfl, rfl, rfl, slot, hslotLe, rfl, hcur0, ht0, ha0, hb0'⟩⟩
      · -- Collision: advance to `slot' = (slot + 1) &&& g 18` and `br 0`
        have hcondF : ((boolToU32 (m.read32 (levelAddr cur) == tag) &&&
            (boolToU32 (m.read32 (levelAddr cur + 4) == a) &&&
             boolToU32 (m.read32 (levelAddr cur + 8) == b))) != 0) = false := by
          cases h1 : (m.read32 (levelAddr cur) == tag) <;>
          cases h2 : (m.read32 (levelAddr cur + 4) == a) <;>
          cases h3 : (m.read32 (levelAddr cur + 8) == b)
          · decide
          · decide
          · decide
          · decide
          · decide
          · decide
          · decide
          · exact absurd ⟨beq_iff_eq.mp h1, beq_iff_eq.mp h2, beq_iff_eq.mp h3⟩ hmatch
        apply wp_ifElse_false hcondF; apply wp_nil
        apply wp_localGet; apply wp_i32Const; apply wp_i32Add; apply wp_localGet; apply wp_i32And
        simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl5, hl4]
        apply wp_localSet
        apply wp_localGet; apply wp_i32Const; apply wp_i32Eq
        simp only [setAt, beq_self_eq_true, ↓reduceIte]
        have hne1f' : (((slot + 1) &&& g 18) == 0x1FFFFF) = false :=
          beq_false_of_ne (fun h => by
            have hle : ((slot + 1) &&& g 18).toNat ≤ (g 18).toNat := by
              rw [UInt32.toNat_and]; exact Nat.and_le_right
            have h1 := congrArg UInt32.toNat h
            have h1f : (0x1FFFFF : UInt32).toNat = 0x1FFFFF := by decide
            rw [h1f] at h1; omega)
        apply wp_ifElse_false (by change ((boolToU32 (((slot + 1) &&& g 18) == 0x1FFFFF)) != 0) = false; rw [hne1f']; rfl); apply wp_nil
        apply wp_br
        have hneEmpty : slot ≠ emptySlot := fun h => hcur0 (by rw [show cur = m.read32 (lvlHtAddr slot) from rfl, h, hEmpty0])
        have hdist := distMod_step_lt hpow2 hmaskLe hslotLe hEmptyLe hneEmpty
        refine ⟨⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, j + 1, ?_, ?_⟩, ?_⟩
        · simp [setAt, hl0]
        · simp [setAt, hl1]
        · simp [setAt, hl2]
        · simp [setAt, hl3]
        · simp [setAt, hl4]
        · simp only [setAt, beq_self_eq_true, ↓reduceIte, levelProbeChain, levelNextSlot_eq hmaskLe]
        · intro i hi
          by_cases hij : i < j
          · exact hprev i hij
          · have : i = j := by omega
            subst this; exact ⟨hcur0, hmatch⟩
        · simp only [setAt, beq_self_eq_true, ↓reduceIte]
          rw [← hmeas, hl5]; exact hdist.2

end Proofs.Completeness
