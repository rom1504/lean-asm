import Proofs.VerticalLeafSplit.Decode

namespace Proofs.VerticalLeaf

open Wasm Kernel Spec Generated.Vertical Proofs.VerticalCore Proofs.ByteSteps

-- =============================================================================
-- 2. `ByteMem` Frame Corollaries (`$stat_inc` & `$chk_infer_cache_put`)
-- =============================================================================

/-- Writing a stat word at `addr` with `addr + 4 ≤ 0x2C` preserves `ArenaValid` completely. -/
def ArenaValid.preserveStatStore {m m' : ByteMem} {g : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx) {addr val : UInt32}
    (haddr : addr.toNat + 4 ≤ 0x2C)
    (hs : m.store32 addr val = some m') :
    ArenaValid m' g env lctx := by
  have hsize : m'.sizeBytes = m.sizeBytes := by
    unfold ByteMem.store32 at hs; split at hs <;> cases hs; rfl
  have hlo : memAgreeOn m m' 0x2C 0x36000000 :=
    memAgreeOn_store32_disjoint hs (by omega) (Or.inl haddr)
  have hhi : memAgreeOn m m' 0x36200000 0x5C000000 :=
    memAgreeOn_store32_disjoint hs (by omega) (Or.inl (by omega))
  have hlp : memAgreeOn m m' 0x62000000 0x62800000 :=
    memAgreeOn_store32_disjoint hs (by omega) (Or.inl (by omega))
  have hcacheMem : memAgreeOn m m' 0x36000000 0x36200000 :=
    memAgreeOn_store32_disjoint hs (by omega) (Or.inl (by omega))
  refine A.preserveDisjoint hsize hlo hhi hlp (fun s hlt => ?_)
  have hc0 : ((0x36000000 : UInt32) + (s <<< 4)).toNat = 0x36000000 + s.toNat * 16 := by
    rw [UInt32.toNat_add, UInt32.toNat_shiftLeft]
    have h4 : (4 : UInt32).toNat % 32 = 4 := by decide
    have hb : (0x36000000 : UInt32).toNat = 0x36000000 := by decide
    rw [h4, hb]; omega
  have hr : ∀ off : UInt32, off.toNat ≤ 12 →
      m'.read32 (((0x36000000 : UInt32) + (s <<< 4)) + off) =
      m.read32 (((0x36000000 : UInt32) + (s <<< 4)) + off) := by
    intro off hoff
    have ha : (((0x36000000 : UInt32) + (s <<< 4)) + off).toNat = 0x36000000 + s.toNat * 16 + off.toNat := by
      rw [UInt32.toNat_add, hc0]; omega
    exact (read32_eq_of_memAgreeOn hcacheMem (by omega) (by omega) (by omega)).symm
  have h0 : m'.read32 ((0x36000000 : UInt32) + (s <<< 4)) = m.read32 ((0x36000000 : UInt32) + (s <<< 4)) := by
    simpa using hr 0 (by decide)
  have h4 := hr 4 (by decide)
  have h8 := hr 8 (by decide)
  have h12 := hr 12 (by decide)
  dsimp only
  rw [h0, h4, h8, h12]
  intro hev hep hlk hmode hne
  rw [r2CtxForKey_eq_of_memAgreeOn (A.expr_valid_lt _ hev) A.lctx_sp_bound
    (fun a h1 h2 => hlo a h1 (by omega)) (fun a h1 h2 => hhi a (by omega) h2)] at hlk
  exact A.infer_cache_sound s hlt hev hep hlk hmode hne

-- =============================================================================
-- 3. Fast Arbitrary-Fuel `ByteMem` Proofs for All Leaf & Cache Functions
-- =============================================================================

/-- `$stat_inc` (func 7): increments 32-bit stat word at `addr`, leaves globals unchanged. -/
theorem eval_stat_inc {fuel : Nat} {addr : UInt32} {g : Nat → UInt32} {m : ByteMem}
    {c : Control} {st' : ByteState}
    (h : byteEvalInstrs verticalEnv fuel
          [.localGet 0, .localGet 0, .i32Load 2 0, .i32Const 1, .i32Add, .i32Store 2 0]
          { locals := initLocals [addr], globals := g, mem := m, stack := [] } = .ok c st') :
    c = .normal ∧ st'.stack = [] ∧ st'.globals = g ∧
    m.store32 addr (m.read32 addr + 1) = some st'.mem := by
  obtain ⟨fuel, _, h⟩ := step_localGet h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  simp only [initLocals, List.getD, List.getElem?_cons_zero, Option.getD_some] at h
  obtain ⟨fuel, _, h⟩ := step_i32Load0 h
  obtain ⟨fuel, _, h⟩ := step_i32Const h
  obtain ⟨fuel, _, h⟩ := step_i32Add h
  obtain ⟨fuel, ea, m', _, hea, hst, h⟩ := step_i32Store h
  rw [effectiveAddr_zero] at hea; cases hea
  obtain ⟨hc, rfl⟩ := step_nil h
  exact ⟨hc, rfl, rfl, hst⟩

/-- Unified arbitrary-fuel proof for all 7 `$chk_expr_*` field accessors (`202..208`). -/
theorem eval_exprField {fuel : Nat} {base off e : UInt32} {g : Nat → UInt32} {m : ByteMem}
    {c : Control} {st' : ByteState}
    (hbase : base = (0x06800000 : UInt32) + off)
    (h : byteEvalInstrs verticalEnv fuel (exprFieldInstrs base)
          { locals := initLocals [e], globals := g, mem := m, stack := [] } = .ok c st') :
    c = .normal ∧ st'.stack = [m.read32 (exprAddr e + off)] ∧ st'.globals = g ∧ st'.mem = m := by
  unfold exprFieldInstrs at h
  obtain ⟨fuel, _, h⟩ := step_i32Const h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  simp only [initLocals, List.getD, List.getElem?_cons_zero, Option.getD_some] at h
  obtain ⟨fuel, _, h⟩ := step_i32Const h
  obtain ⟨fuel, _, h⟩ := step_i32Shl h
  obtain ⟨fuel, _, h⟩ := step_i32Add h
  obtain ⟨fuel, _, h⟩ := step_i32Load0 h
  obtain ⟨hc, rfl⟩ := step_nil h
  have haddr : base + (e <<< (5 &&& 31 : UInt32)) = exprAddr e + off := by
    subst hbase; unfold exprAddr
    have h5 : (5 &&& 31 : UInt32) = 5 := by decide
    rw [h5, UInt32.add_assoc, UInt32.add_comm off (e <<< 5), ← UInt32.add_assoc]
  exact ⟨hc, by rw [haddr], rfl, rfl⟩

/-- `$chk_decl_addr` (func 209): pure arithmetic `declAddr d`, zero memory writes. -/
theorem eval_chk_decl_addr {fuel : Nat} {d : UInt32} {g : Nat → UInt32} {m : ByteMem}
    {c : Control} {st' : ByteState}
    (h : byteEvalInstrs verticalEnv fuel
          [.i32Const 0x32800000, .localGet 0, .i32Const 6, .i32Shl, .i32Add]
          { locals := initLocals [d], globals := g, mem := m, stack := [] } = .ok c st') :
    c = .normal ∧ st'.stack = [declAddr d] ∧ st'.globals = g ∧ st'.mem = m := by
  obtain ⟨fuel, _, h⟩ := step_i32Const h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  simp only [initLocals, List.getD, List.getElem?_cons_zero, Option.getD_some] at h
  obtain ⟨fuel, _, h⟩ := step_i32Const h
  obtain ⟨fuel, _, h⟩ := step_i32Shl h
  obtain ⟨fuel, _, h⟩ := step_i32Add h
  obtain ⟨hc, rfl⟩ := step_nil h
  have h6 : (6 &&& 31 : UInt32) = 6 := by decide
  exact ⟨hc, by simp [declAddr, h6], rfl, rfl⟩

/-- `$lctx_get_type` (func 18): reads `m.read32 (lctxAddr id)`, zero memory writes. -/
theorem eval_lctx_get_type {fuel : Nat} {id : UInt32} {g : Nat → UInt32} {m : ByteMem}
    {c : Control} {st' : ByteState}
    (h : byteEvalInstrs verticalEnv fuel
          [.i32Const 0x39000000, .localGet 0, .i32Const 4, .i32Shl, .i32Add, .i32Load 2 0]
          { locals := initLocals [id], globals := g, mem := m, stack := [] } = .ok c st') :
    c = .normal ∧ st'.stack = [m.read32 (lctxAddr id)] ∧ st'.globals = g ∧ st'.mem = m := by
  obtain ⟨fuel, _, h⟩ := step_i32Const h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  simp only [initLocals, List.getD, List.getElem?_cons_zero, Option.getD_some] at h
  obtain ⟨fuel, _, h⟩ := step_i32Const h
  obtain ⟨fuel, _, h⟩ := step_i32Shl h
  obtain ⟨fuel, _, h⟩ := step_i32Add h
  obtain ⟨fuel, _, h⟩ := step_i32Load0 h
  obtain ⟨hc, rfl⟩ := step_nil h
  have h4 : (4 &&& 31 : UInt32) = 4 := by decide
  exact ⟨hc, by simp [lctxAddr, h4], rfl, rfl⟩

/-- `$chk_name_hash` (func 210): returns `chkNameHash m name`, zero memory writes. -/
theorem eval_chk_name_hash {fuel : Nat} {name : UInt32} {g : Nat → UInt32} {m : ByteMem}
    {c : Control} {st' : ByteState}
    (h : byteEvalInstrs verticalEnv fuel
          [.i32Const 0x0200000C, .localGet 0, .i32Const 4, .i32Shl, .i32Add, .i32Load 2 0,
           .localSet 1, .localGet 1, .localGet 0, .i32Xor, .i32Const 0x9E3779B1, .i32Mul]
          { locals := initLocals [name], globals := g, mem := m, stack := [] } = .ok c st') :
    c = .normal ∧ st'.stack = [chkNameHash m name] ∧ st'.globals = g ∧ st'.mem = m := by
  obtain ⟨fuel, _, h⟩ := step_i32Const h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  simp only [initLocals, List.getD, List.getElem?_cons_zero, Option.getD_some] at h
  obtain ⟨fuel, _, h⟩ := step_i32Const h
  obtain ⟨fuel, _, h⟩ := step_i32Shl h
  obtain ⟨fuel, _, h⟩ := step_i32Add h
  obtain ⟨fuel, _, h⟩ := step_i32Load0 h
  obtain ⟨fuel, _, h⟩ := step_localSet h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  simp only [setAt, initLocals, List.getD, List.getElem?_cons_zero, Option.getD_some] at h
  obtain ⟨fuel, _, h⟩ := step_i32Xor h
  obtain ⟨fuel, _, h⟩ := step_i32Const h
  obtain ⟨fuel, _, h⟩ := step_i32Mul h
  obtain ⟨hc, rfl⟩ := step_nil h
  have h4 : (4 &&& 31 : UInt32) = 4 := by decide
  exact ⟨hc, by simp [chkNameHash, h4], rfl, rfl⟩

/-- `$expr_get_has_lp` (func 49): returns `(((m.read8 (0x62000000 + (e >>> 3))).toUInt32 >>> (e &&& 7)) &&& 1)`. -/
theorem eval_expr_get_has_lp {fuel : Nat} {e : UInt32} {g : Nat → UInt32} {m : ByteMem}
    {c : Control} {st' : ByteState}
    (h : byteEvalInstrs verticalEnv fuel
          [.localGet 0, .i32Const 3, .i32ShrU, .i32Load8U 0 0x62000000,
           .localGet 0, .i32Const 7, .i32And, .i32ShrU, .i32Const 1, .i32And]
          { locals := initLocals [e], globals := g, mem := m, stack := [] } = .ok c st') :
    c = .normal ∧
    st'.stack = [(((m.read8 ((0x62000000 : UInt32) + (e >>> 3))).toUInt32 >>> (e &&& 7)) &&& 1)] ∧
    st'.globals = g ∧ st'.mem = m := by
  obtain ⟨fuel, _, h⟩ := step_localGet h
  simp only [initLocals, List.getD, List.getElem?_cons_zero, Option.getD_some] at h
  obtain ⟨fuel, _, h⟩ := step_i32Const h
  obtain ⟨fuel, _, h⟩ := step_i32ShrU h
  obtain ⟨fuel, ea, _, hea, h⟩ := step_i32Load8U h
  have hea_eq : ea = (0x62000000 : UInt32) + (e >>> 3) := by
    unfold effectiveAddr at hea; split at hea <;> cases hea
    have h3 : (3 &&& 31 : UInt32) = 3 := by decide
    rw [h3]
  subst hea_eq
  obtain ⟨fuel, _, h⟩ := step_localGet h
  simp only [initLocals, List.getD, List.getElem?_cons_zero, Option.getD_some] at h
  obtain ⟨fuel, _, h⟩ := step_i32Const h
  obtain ⟨fuel, _, h⟩ := step_i32And h
  obtain ⟨fuel, _, h⟩ := step_i32ShrU h
  obtain ⟨fuel, _, h⟩ := step_i32Const h
  obtain ⟨fuel, _, h⟩ := step_i32And h
  obtain ⟨hc, rfl⟩ := step_nil h
  have h7 : ((e &&& 7) &&& 31 : UInt32) = (e &&& 7) := by
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (((e &&& 7) &&& 31 : UInt32).toNat) = (e &&& 7).toNat
    rw [UInt32.toNat_and, UInt32.toNat_and]
    have h7n : (7 : UInt32).toNat = 7 := rfl
    have h31n : (31 : UInt32).toNat = 31 := rfl
    rw [h7n, h31n]
    have hlt : e.toNat &&& 7 < 8 := Nat.lt_of_le_of_lt Nat.and_le_right (by omega)
    have h31eq : (e.toNat &&& 7) &&& 31 = (e.toNat &&& 7) % 32 := Nat.and_two_pow_sub_one_eq_mod _ 5
    rw [h31eq, Nat.mod_eq_of_lt (by omega)]
  exact ⟨hc, by simp [h7], rfl, rfl⟩

/-- `$cache_epoch_valid` (func 13): returns `boolToU32 (cacheEpochValid g ep)`, zero memory writes. -/
theorem eval_cache_epoch_valid {fuel : Nat} {ep : UInt32} {g : Nat → UInt32} {m : ByteMem}
    {c : Control} {st' : ByteState}
    (h : byteEvalInstrs verticalEnv fuel
          [.localGet 0, .globalGet 11, .i32Const 1, .i32Shl, .i32Eq,
           .localGet 0, .globalGet 12, .i32Const 1, .i32Shl, .i32Const 1, .i32Or, .i32Eq,
           .i32Or]
          { locals := initLocals [ep], globals := g, mem := m, stack := [] } = .ok c st') :
    c = .normal ∧ st'.stack = [boolToU32 (cacheEpochValid g ep)] ∧ st'.globals = g ∧ st'.mem = m := by
  have hi0 : initLocals [ep] 0 = ep := rfl
  obtain ⟨fuel, _, h⟩ := step_localGet h; rw [hi0] at h
  obtain ⟨fuel, _, h⟩ := step_globalGet h
  obtain ⟨fuel, _, h⟩ := step_i32Const h
  obtain ⟨fuel, _, h⟩ := step_i32Shl h
  obtain ⟨fuel, _, h⟩ := step_i32Eq h
  obtain ⟨fuel, _, h⟩ := step_localGet h; rw [hi0] at h
  obtain ⟨fuel, _, h⟩ := step_globalGet h
  obtain ⟨fuel, _, h⟩ := step_i32Const h
  obtain ⟨fuel, _, h⟩ := step_i32Shl h
  obtain ⟨fuel, _, h⟩ := step_i32Const h
  obtain ⟨fuel, _, h⟩ := step_i32Or h
  obtain ⟨fuel, _, h⟩ := step_i32Eq h
  obtain ⟨fuel, _, h⟩ := step_i32Or h
  obtain ⟨hc, rfl⟩ := step_nil h
  have h1 : (1 &&& 31 : UInt32) = 1 := rfl
  exact ⟨hc, by simp only [cacheEpochValid, h1, boolToU32_or], rfl, rfl⟩

/-- `$cache_epoch_for` (func 12): returns `cacheEpochFor g a b`, zero memory writes. -/
theorem eval_cache_epoch_for {fuel : Nat} {a b : UInt32} {g : Nat → UInt32} {m : ByteMem}
    {c : Control} {st' : ByteState}
    (h : byteEvalInstrs verticalEnv fuel
          [.globalGet 13, .localSet 2,
           .localGet 0, .localGet 2, .i32LtU,
           .localGet 1, .localGet 2, .i32LtU, .i32And,
           .ifElse .empty [.globalGet 11, .i32Const 1, .i32Shl, .ret] [],
           .globalGet 12, .i32Const 1, .i32Shl, .i32Const 1, .i32Or]
          { locals := initLocals [a, b], globals := g, mem := m, stack := [] } = .ok c st') :
    (c = .normal ∨ c = .ret) ∧ st'.stack = [cacheEpochFor g a b] ∧ st'.globals = g ∧ st'.mem = m := by
  obtain ⟨fuel, _, h⟩ := step_globalGet h
  obtain ⟨fuel, _, h⟩ := step_localSet h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  have hl0 : setAt (initLocals [a, b]) 2 (g 13) 0 = a := rfl
  have hl1 : setAt (initLocals [a, b]) 2 (g 13) 1 = b := rfl
  have hl2 : setAt (initLocals [a, b]) 2 (g 13) 2 = g 13 := rfl
  rw [hl0, hl2] at h
  obtain ⟨fuel, _, h⟩ := step_i32LtU h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  obtain ⟨fuel, _, h⟩ := step_localGet h
  rw [hl1, hl2] at h
  obtain ⟨fuel, _, h⟩ := step_i32LtU h
  obtain ⟨fuel, _, h⟩ := step_i32And h
  rw [boolToU32_and] at h
  obtain ⟨fb, f', cb, st1, _, _, hb, hcont⟩ := step_ifElse h
  rw [boolToU32_ne_zero] at hb
  have h1 : (1 &&& 31 : UInt32) = 1 := by decide
  by_cases hcond : (decide (a < g 13) && decide (b < g 13)) = true
  · rw [hcond] at hb; simp only [↓reduceIte] at hb
    obtain ⟨fb, _, hb⟩ := step_globalGet hb
    obtain ⟨fb, _, hb⟩ := step_i32Const hb
    obtain ⟨fb, _, hb⟩ := step_i32Shl hb
    obtain ⟨hcb, rfl⟩ := step_ret hb
    rcases hcont with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, rfl, rfl⟩
    · cases hcb.symm.trans h0
    · cases hcb.symm.trans h0
    · cases hcb.symm.trans h0
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      exact ⟨Or.inr rfl, by simp [cacheEpochFor, h1, hcond.1, hcond.2], rfl, rfl⟩
  · simp only [Bool.not_eq_true] at hcond
    rw [hcond] at hb; simp only [Bool.false_eq_true, ↓reduceIte] at hb
    obtain ⟨hcb, rfl⟩ := step_nil hb
    rcases hcont with ⟨_, hrest⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _⟩
    · obtain ⟨f', _, hrest⟩ := step_globalGet hrest
      obtain ⟨f', _, hrest⟩ := step_i32Const hrest
      obtain ⟨f', _, hrest⟩ := step_i32Shl hrest
      obtain ⟨f', _, hrest⟩ := step_i32Const hrest
      obtain ⟨f', _, hrest⟩ := step_i32Or hrest
      obtain ⟨hc, rfl⟩ := step_nil hrest
      have hnot : ¬(a < g 13 ∧ b < g 13) := fun ⟨h1, h2⟩ => by simp [h1, h2] at hcond
      refine ⟨Or.inl hc, ?_, rfl, rfl⟩
      simp only [cacheEpochFor, h1]
      split
      · next ht => simp only [Bool.and_eq_true, decide_eq_true_eq] at ht; exact absurd ht hnot
      · rfl
    · cases hcb.symm.trans h0
    · cases hcb.symm.trans h0
    · cases hcb.symm.trans h0

/-- `$r2_ctx_get` (func 112) & `$chk_ctx_get` (func 212): returns `r2CtxKey m g`, zero writes. -/
theorem eval_ctx_get {fuel : Nat} {g : Nat → UInt32} {m : ByteMem}
    {c : Control} {st' : ByteState}
    (h : byteEvalInstrs verticalEnv fuel ctxGetInstrs
          { locals := initLocals [], globals := g, mem := m, stack := [] } = .ok c st') :
    (c = .normal ∨ c = .ret) ∧ st'.stack = [r2CtxKey m g] ∧ st'.globals = g ∧ st'.mem = m := by
  unfold ctxGetInstrs at h
  obtain ⟨fuel, _, h⟩ := step_globalGet h
  obtain ⟨fuel, _, h⟩ := step_i32Eqz h
  obtain ⟨fb, f', cb, st1, _, _, hb, hcont⟩ := step_ifElse h
  rw [boolToU32_ne_zero] at hb
  by_cases hg6 : (g 6 == 0) = true
  · rw [hg6] at hb; simp only [↓reduceIte] at hb
    obtain ⟨fb, _, hb⟩ := step_i32Const hb
    obtain ⟨hcb, rfl⟩ := step_ret hb
    rcases hcont with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, rfl, rfl⟩
    · cases hcb.symm.trans h0
    · cases hcb.symm.trans h0
    · cases hcb.symm.trans h0
    · exact ⟨Or.inr rfl, by simp [r2CtxKey, hg6], rfl, rfl⟩
  · simp only [Bool.not_eq_true] at hg6
    rw [hg6] at hb; simp only [Bool.false_eq_true, ↓reduceIte] at hb
    obtain ⟨hcb, rfl⟩ := step_nil hb
    rcases hcont with ⟨_, hrest⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _⟩
    · obtain ⟨f', _, hrest⟩ := step_i32Const hrest
      obtain ⟨f', _, hrest⟩ := step_i32Load0 hrest
      obtain ⟨f', _, hrest⟩ := step_globalGet hrest
      obtain ⟨f', _, hrest⟩ := step_i32Eq hrest
      obtain ⟨f', _, hrest⟩ := step_i32Const hrest
      obtain ⟨f', _, hrest⟩ := step_i32Load0 hrest
      obtain ⟨f', _, hrest⟩ := step_globalGet hrest
      obtain ⟨f', _, hrest⟩ := step_i32Eq hrest
      obtain ⟨f', _, hrest⟩ := step_i32And hrest
      rw [boolToU32_and] at hrest
      obtain ⟨fb2, f2, cb2, st2, _, _, hb2, hcont2⟩ := step_ifElse hrest
      rw [boolToU32_ne_zero] at hb2
      by_cases hm : ((m.read32 48 == g 6) && (m.read32 52 == g 11)) = true
      · rw [hm] at hb2; simp only [↓reduceIte] at hb2
        obtain ⟨fb2, _, hb2⟩ := step_i32Const hb2
        obtain ⟨fb2, _, hb2⟩ := step_i32Load0 hb2
        obtain ⟨hcb2, rfl⟩ := step_ret hb2
        rcases hcont2 with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, rfl, rfl⟩
        · cases hcb2.symm.trans h0
        · cases hcb2.symm.trans h0
        · cases hcb2.symm.trans h0
        · exact ⟨Or.inr rfl, by simp [r2CtxKey, hg6, hm], rfl, rfl⟩
      · simp only [Bool.not_eq_true] at hm
        rw [hm] at hb2; simp only [Bool.false_eq_true, ↓reduceIte] at hb2
        obtain ⟨hcb2, rfl⟩ := step_nil hb2
        rcases hcont2 with ⟨_, hrest2⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _⟩
        · obtain ⟨f2, _, hrest2⟩ := step_globalGet hrest2
          obtain ⟨hc, rfl⟩ := step_nil hrest2
          exact ⟨Or.inl hc, by simp [r2CtxKey, hg6, hm], rfl, rfl⟩
        · cases hcb2.symm.trans h0
        · cases hcb2.symm.trans h0
        · cases hcb2.symm.trans h0
    · cases hcb.symm.trans h0
    · cases hcb.symm.trans h0
    · cases hcb.symm.trans h0

/-- `$r2_ctx_for` (func 121): returns `r2CtxForKey m g e`, zero writes. -/
theorem eval_r2_ctx_for {fuel : Nat} {e : UInt32} {g : Nat → UInt32} {m : ByteMem}
    {c : Control} {st' : ByteState}
    (h : byteEvalInstrs verticalEnv fuel r2CtxForInstrs
          { locals := initLocals [e], globals := g, mem := m, stack := [] } = .ok c st') :
    (c = .normal ∨ c = .ret) ∧ st'.stack = [r2CtxForKey m g e] ∧ st'.globals = g ∧ st'.mem = m := by
  unfold r2CtxForInstrs at h
  obtain ⟨fuel, _, h⟩ := step_globalGet h
  obtain ⟨fuel, _, h⟩ := step_i32Eqz h
  obtain ⟨fb, f', cb, st1, _, _, hb, hcont⟩ := step_ifElse h
  rw [boolToU32_ne_zero] at hb
  by_cases hg6 : (g 6 == 0) = true
  · rw [hg6] at hb; simp only [↓reduceIte] at hb
    obtain ⟨fb, _, hb⟩ := step_i32Const hb
    obtain ⟨hcb, rfl⟩ := step_ret hb
    rcases hcont with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, rfl, rfl⟩
    · cases hcb.symm.trans h0
    · cases hcb.symm.trans h0
    · cases hcb.symm.trans h0
    · exact ⟨Or.inr rfl, by simp [r2CtxForKey, hg6], rfl, rfl⟩
  · simp only [Bool.not_eq_true] at hg6
    rw [hg6] at hb; simp only [Bool.false_eq_true, ↓reduceIte] at hb
    obtain ⟨hcb, rfl⟩ := step_nil hb
    rcases hcont with ⟨_, h⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _⟩
    · obtain ⟨f', _, h⟩ := step_localGet h
      have hi0 : initLocals [e] 0 = e := rfl
      rw [hi0] at h
      obtain ⟨_, f', _, _, _, _, _, _, _, hpop, _, hev, htake, h⟩ :=
        step_call (show verticalEnv 129 = some _ from rfl) decode_r2_expr_flags h
      simp only [popArgs] at hpop; cases hpop
      obtain ⟨_, hsF, hgF, hmF⟩ := eval_exprField (off := 28) (by decide) hev
      rw [hsF] at htake; simp only [takeResults] at htake; cases htake
      rw [hgF, hmF] at h; simp only [List.cons_append, List.nil_append] at h
      obtain ⟨f', _, h⟩ := step_i32Const h
      obtain ⟨f', _, h⟩ := step_i32ShrU h
      have h1 : (1 &&& 31 : UInt32) = 1 := rfl
      rw [h1] at h
      obtain ⟨f', _, h⟩ := step_localSet h
      let mf : UInt32 := m.read32 (exprAddr e + 28) >>> 1
      let loc1 := setAt (initLocals [e]) 1 mf
      have hl1_0 : loc1 0 = e := rfl
      have hl1_1 : loc1 1 = mf := rfl
      obtain ⟨f', _, h⟩ := step_localGet h
      change byteEvalInstrs verticalEnv f' _ ⟨loc1, g, m, loc1 1 :: []⟩ = _ at h
      rw [hl1_1] at h
      obtain ⟨fb2, f2, cb2, st2, _, _, hb2, hcont2⟩ := step_ifElse h
      by_cases hmf : (mf != 0) = true
      · rw [hmf] at hb2; simp only [↓reduceIte] at hb2
        obtain ⟨fb2, _, hb2⟩ := step_localGet hb2; rw [hl1_1] at hb2
        obtain ⟨fb2, _, hb2⟩ := step_globalGet hb2
        obtain ⟨fb2, _, hb2⟩ := step_i32LeU hb2
        obtain ⟨fb3, f3, cb3, st3, _, _, hb3, hcont3⟩ := step_ifElse hb2
        rw [boolToU32_ne_zero] at hb3
        by_cases hle : mf ≤ g 6
        · simp only [hle, decide_true, ↓reduceIte] at hb3
          obtain ⟨fb3, _, hb3⟩ := step_localGet hb3; rw [hl1_1] at hb3
          obtain ⟨fb3, _, hb3⟩ := step_i32Const hb3
          obtain ⟨fb3, _, hb3⟩ := step_i32Shl hb3
          have h2 : (2 &&& 31 : UInt32) = 2 := rfl
          rw [h2] at hb3
          obtain ⟨fb3, ea, _, hea, hb3⟩ := step_i32Load hb3
          have hea_eq : ea = (0x39C00000 : UInt32) + (mf <<< 2) := by
            unfold effectiveAddr at hea; split at hea <;> cases hea; rfl
          subst hea_eq
          obtain ⟨hcb3, rfl⟩ := step_ret hb3
          rcases hcont3 with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, rfl, rfl⟩
          · cases hcb3.symm.trans h0
          · cases hcb3.symm.trans h0
          · cases hcb3.symm.trans h0
          · rcases hcont2 with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, rfl, rfl⟩
            · cases h0
            · cases h0
            · cases h0
            · exact ⟨Or.inr rfl, by simp [r2CtxForKey, hg6, mf, hmf, hle], rfl, rfl⟩
        · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte] at hb3
          obtain ⟨hcb3, rfl⟩ := step_nil hb3
          rcases hcont3 with ⟨_, h3⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _⟩
          · obtain ⟨f3, _, h3⟩ := step_globalGet h3
            obtain ⟨hcb2, rfl⟩ := step_ret h3
            rcases hcont2 with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, rfl, rfl⟩
            · cases hcb2.symm.trans h0
            · cases hcb2.symm.trans h0
            · cases hcb2.symm.trans h0
            · exact ⟨Or.inr rfl, by simp [r2CtxForKey, hg6, mf, hmf, hle], rfl, rfl⟩
          · cases hcb3.symm.trans h0
          · cases hcb3.symm.trans h0
          · cases hcb3.symm.trans h0
      · simp only [Bool.not_eq_true] at hmf
        rw [hmf] at hb2; simp only [Bool.false_eq_true, ↓reduceIte] at hb2
        obtain ⟨hcb2, rfl⟩ := step_nil hb2
        rcases hcont2 with ⟨_, h2⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _⟩
        · obtain ⟨f2, _, h2⟩ := step_i32Const h2
          obtain ⟨f2, _, h2⟩ := step_localGet h2; rw [hl1_0] at h2
          obtain ⟨f2, _, h2⟩ := step_i32Const h2
          obtain ⟨f2, _, h2⟩ := step_i32Shl h2
          obtain ⟨f2, _, h2⟩ := step_i32Add h2
          have h5 : (5 &&& 31 : UInt32) = 5 := rfl
          rw [h5] at h2
          have ha20 : (0x06800014 : UInt32) + (e <<< 5) = exprAddr e + 20 := by
            unfold exprAddr
            rw [show (0x06800014 : UInt32) = (0x06800000 : UInt32) + 20 from by decide]
            rw [UInt32.add_assoc, UInt32.add_comm 20 (e <<< 5), ← UInt32.add_assoc]
          rw [ha20] at h2
          obtain ⟨f2, _, h2⟩ := step_i32Load0 h2
          obtain ⟨f2, _, h2⟩ := step_i32Eqz h2
          obtain ⟨fb3, f3, cb3, st3, _, _, hb3, hcont3⟩ := step_ifElse h2
          rw [boolToU32_ne_zero] at hb3
          by_cases h20 : (m.read32 (exprAddr e + 20) == 0) = true
          · rw [h20] at hb3; simp only [↓reduceIte] at hb3
            obtain ⟨_, fb3, _, _, _, _, _, _, _, hpop2, _, hev2, htake2, hb3⟩ :=
              step_call (show verticalEnv 117 = some _ from rfl) decode_r2_ctx_get hb3
            simp only [popArgs] at hpop2; cases hpop2
            obtain ⟨_, hs2, hg2, hm2⟩ := eval_ctx_get hev2
            rw [hs2] at htake2; simp only [takeResults] at htake2; cases htake2
            rw [hg2, hm2] at hb3; simp only [List.cons_append, List.nil_append] at hb3
            obtain ⟨hcb3, rfl⟩ := step_ret hb3
            rcases hcont3 with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, rfl, rfl⟩
            · cases hcb3.symm.trans h0
            · cases hcb3.symm.trans h0
            · cases hcb3.symm.trans h0
            · exact ⟨Or.inr rfl, by simp [r2CtxForKey, hg6, mf, hmf, h20], rfl, rfl⟩
          · simp only [Bool.not_eq_true] at h20
            rw [h20] at hb3; simp only [Bool.false_eq_true, ↓reduceIte] at hb3
            obtain ⟨hcb3, rfl⟩ := step_nil hb3
            rcases hcont3 with ⟨_, h3⟩ | ⟨h0, _⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _⟩
            · obtain ⟨f3, _, h3⟩ := step_i32Const h3
              obtain ⟨hc, rfl⟩ := step_nil h3
              exact ⟨Or.inl hc, by simp [r2CtxForKey, hg6, mf, hmf, h20], rfl, rfl⟩
            · cases hcb3.symm.trans h0
            · cases hcb3.symm.trans h0
            · cases hcb3.symm.trans h0
        · cases hcb2.symm.trans h0
        · cases hcb2.symm.trans h0
        · cases hcb2.symm.trans h0
    · cases hcb.symm.trans h0
    · cases hcb.symm.trans h0
    · cases hcb.symm.trans h0

end Proofs.VerticalLeaf
