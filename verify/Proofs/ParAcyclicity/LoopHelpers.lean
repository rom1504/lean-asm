import Proofs.ParAcyclicity.CacheMem

namespace Proofs.ParAcyclicity

open Wasm Kernel Generated Generated.Deep Proofs.LevelOrder

theorem eff_add_four {x : UInt32} (hx : x.toNat + 4 < 2 ^ 32) :
    effectiveAddr x 4 = some (4 + x) := by
  unfold effectiveAddr
  have h4 : (4 : UInt32).toNat = 4 := rfl
  simp [h4, Nat.add_comm 4 x.toNat, hx]

theorem u32_add4_comm (x : UInt32) : (4 : UInt32) + x = x + 4 := UInt32.add_comm 4 x

theorem onStack_pop {spBase sp : UInt32} {mem : ByteMem} {y : UInt32}
    (hge : 0x3B000000 ≤ spBase.toNat)
    (hlt : spBase.toNat < sp.toNat)
    (halign : (sp.toNat - spBase.toNat) % 4 = 0)
    (h : OnStack spBase sp mem y) :
    OnStack spBase (sp - 4) mem y ∨ y = mem.read32 (sp - 4) := by
  obtain ⟨a, hlo, hhi, hal, hrd⟩ := h
  have h4 : (4 : UInt32).toNat = 4 := rfl
  have hsp4 : (sp - 4).toNat = sp.toNat - 4 := by
    rw [UInt32.toNat_sub_of_le sp 4 (UInt32.le_iff_toNat_le.mpr (by omega)), h4]
  by_cases ha : a.toNat < sp.toNat - 4
  · left; exact ⟨a, hlo, by omega, hal, hrd⟩
  · right
    have haeq : a.toNat = sp.toNat - 4 := by omega
    have hEqU : a = sp - 4 := u32_eq_of_toNat_eq (by omega)
    rw [← hrd, hEqU]

theorem onStack_push_old {spBase sp v : UInt32} {mem mem' : ByteMem} {y : UInt32}
    (hle : spBase.toNat ≤ sp.toNat) (hlim : sp.toNat < 0x3BFFFFF0)
    (halign : (sp.toNat - spBase.toNat) % 4 = 0)
    (hst : mem.store32 sp v = some mem')
    (h : OnStack spBase sp mem y) :
    OnStack spBase (sp + 4) mem' y := by
  obtain ⟨a, hlo, hhi, hal, hrd⟩ := h
  have hsp4 : (sp + 4).toNat = sp.toNat + 4 := by
    rw [UInt32.toNat_add]; have h4 : (4 : UInt32).toNat = 4 := rfl
    rw [h4, Nat.mod_eq_of_lt (by omega)]
  refine ⟨a, hlo, by omega, hal, ?_⟩
  rw [ByteMem.read32_store32_disjoint hst (by omega) (by omega) (by omega)]
  exact hrd

theorem onStack_push_new {spBase sp v : UInt32} {mem mem' : ByteMem}
    (hle : spBase.toNat ≤ sp.toNat) (hlim : sp.toNat < 0x3BFFFFF0)
    (halign : (sp.toNat - spBase.toNat) % 4 = 0)
    (hst : mem.store32 sp v = some mem') :
    OnStack spBase (sp + 4) mem' v := by
  have hsp4 : (sp + 4).toNat = sp.toNat + 4 := by
    rw [UInt32.toNat_add]; have h4 : (4 : UInt32).toNat = 4 := rfl
    rw [h4, Nat.mod_eq_of_lt (by omega)]
  refine ⟨sp, hle, by omega, halign, ?_⟩
  exact ByteMem.read32_store32_same hst (by omega)

theorem cacheInv_of_store_spb {E : ExprGraph} {maxDecl sp v : UInt32} {S : UInt32 → Prop}
    {mem mem' : ByteMem}
    (hsp : 0x3B000000 ≤ sp.toNat) (hspLim : sp.toNat < 0x3BFFFFF0)
    (hst : mem.store32 sp v = some mem')
    (hinv : CacheInv E maxDecl S mem) :
    CacheInv E maxDecl S mem' := by
  intro e he hne
  have ⟨hlo, hhi, _⟩ := parCacheAddr_bounds e
  have h4 := parCacheAddr_add4_toNat e
  rw [ByteMem.read32_store32_disjoint hst (by omega) (by omega) (by omega)] at he
  rw [ByteMem.read32_store32_disjoint hst (by omega) (by omega) (by omega)]
  exact hinv e he hne

theorem onStack_of_store_cache {spBase sp e v1 v2 : UInt32} {mem mem1 mem2 : ByteMem} {y : UInt32}
    (hspBase : 0x3B000000 ≤ spBase.toNat) (hspLim : sp.toNat ≤ 0x3C000000)
    (hs1 : mem.store32 (parCacheAddr e) v1 = some mem1)
    (hs2 : mem1.store32 (parCacheAddr e + 4) v2 = some mem2)
    (h : OnStack spBase sp mem y) :
    OnStack spBase sp mem2 y := by
  have ⟨heLo, heHi, _⟩ := parCacheAddr_bounds e
  have he4 := parCacheAddr_add4_toNat e
  obtain ⟨a, hlo, hhi, hal, hrd⟩ := h
  refine ⟨a, hlo, hhi, hal, ?_⟩
  rw [ByteMem.read32_store32_disjoint hs2 (by omega) (by omega) (by omega)]
  rw [ByteMem.read32_store32_disjoint hs1 (by omega) (by omega) (by omega)]
  exact hrd

theorem cacheInv_of_memAgree {E : ExprGraph} {maxDecl : UInt32} {S : UInt32 → Prop}
    {m1 m2 : ByteMem} (hag : MemAgreeCacheAndStack m1 m2) (hinv : CacheInv E maxDecl S m1) :
    CacheInv E maxDecl S m2 := by
  intro e he hne
  have ⟨hlo, hhi, _⟩ := parCacheAddr_bounds e
  have h4 := parCacheAddr_add4_toNat e
  have ha0 : m1.read32 (parCacheAddr e) = m2.read32 (parCacheAddr e) :=
    hag (parCacheAddr e) (Or.inr (Or.inl ⟨hlo, by omega⟩))
  have ha4 : m1.read32 (parCacheAddr e + 4) = m2.read32 (parCacheAddr e + 4) :=
    hag (parCacheAddr e + 4) (Or.inr (Or.inl ⟨by omega, by omega⟩))
  rw [← ha0] at he; rw [← ha4]
  exact hinv e he hne

theorem onStack_of_memAgree {spBase sp : UInt32} {m1 m2 : ByteMem} {y : UInt32}
    (hspBase : 0x3B000000 ≤ spBase.toNat) (hspLim : sp.toNat ≤ 0x3BFFFFF0)
    (hag : MemAgreeCacheAndStack m1 m2) (h : OnStack spBase sp m1 y) :
    OnStack spBase sp m2 y := by
  obtain ⟨a, hlo, hhi, hal, hrd⟩ := h
  have ha : m1.read32 a = m2.read32 a := hag a (Or.inr (Or.inr ⟨by omega, by omega⟩))
  exact ⟨a, hlo, hhi, hal, ha ▸ hrd⟩

/-- Inversion for `byteEvalInstrs` on `[.br d]`. -/
theorem byteEvalInstrs_br_elim {env : ModuleEnv} {fuel d : Nat} {st : ByteState} {ctrl : Control} {st' : ByteState}
    (h : byteEvalInstrs env fuel [.br d] st = .ok ctrl st') : ctrl = .br d ∧ st' = st := by
  cases fuel with
  | zero => simp [byteEvalInstrs] at h
  | succ f =>
    cases f with
    | zero => simp [byteEvalInstrs, byteEvalInstr] at h
    | succ _ => simp [byteEvalInstrs, byteEvalInstr] at h; exact ⟨h.1.symm, h.2.symm⟩

/-- Inversion for the child-push pattern via callee (`Proj` / `MData`):
    `[.localGet 3, .call getField, .call chk_spb_push, .i32Eqz, .ifElse .empty [.br 4] []] ++ rest`. -/
theorem parPushChild_elim {env : ModuleEnv} {E : ExprGraph} (H : ParEnv env E)
    {getField : Nat} {childVal : UInt32}
    {fuel : Nat} {rest : List Instr} {st : ByteState} {ctrl : Control} {st' : ByteState}
    (hfield : ∀ f ctrl1 st1,
      byteEvalInstr env f (.call getField)
        { locals := st.locals, globals := st.globals, mem := st.mem, stack := [st.locals 3] } = .ok ctrl1 st1 →
      ctrl1 = .normal ∧ st1 = { locals := st.locals, globals := st.globals, mem := st.mem, stack := [childVal] })
    (hstk : st.stack = [])
    (h : byteEvalInstrs env fuel
      ([.localGet 3, .call getField, .call Deep.FuncId.chk_spb_push, .i32Eqz,
        .ifElse .empty [.br 4] []] ++ rest) st = .ok ctrl st') :
    ctrl = .br 3 ∨
    ∃ f2 mem', f2 ≤ fuel ∧
      (st.globals Deep.GlobalId.g_sp_b).toNat < 0x3BFFFFF0 ∧
      st.mem.store32 (st.globals Deep.GlobalId.g_sp_b) childVal = some mem' ∧
      byteEvalInstrs env f2 rest
        { locals := st.locals,
          globals := setAt st.globals Deep.GlobalId.g_sp_b (st.globals Deep.GlobalId.g_sp_b + 4),
          mem := mem', stack := [] } = .ok ctrl st' := by
  rcases st with ⟨locs, gls, mem, stk⟩; dsimp only at hstk; subst hstk
  have hs0 : ∀ f, byteEvalInstr env (f + 1) (.localGet 3) { locals := locs, globals := gls, mem := mem, stack := [] } =
      .ok .normal { locals := locs, globals := gls, mem := mem, stack := [locs 3] } := fun _ => rfl
  obtain ⟨f1, rfl, h1⟩ := byteEvalInstrs_step hs0 h
  obtain ⟨f2, st1, hf2, hcF, h2⟩ := byteEvalInstrs_call_cons_elim h1
  obtain ⟨_, rfl⟩ := hfield f2 .normal st1 hcF
  obtain ⟨f3, st2, hf3, hcP, h3⟩ := byteEvalInstrs_call_cons_elim h2
  obtain ⟨_, hloc2, r, hstk2, hpush⟩ := eval_chk_spb_push_sound H hcP
  have hsEqz : ∀ f, byteEvalInstr env (f + 1) .i32Eqz st2 =
      .ok .normal { st2 with stack := [boolToU32 (r == 0)] } := by
    intro f; simp [byteEvalInstr, hstk2]
  obtain ⟨f4, rfl, h4⟩ := byteEvalInstrs_step hsEqz h3
  rcases byteEvalInstrs_ifEmpty_elim h4 with ⟨hr0, f5, hf5, hbr⟩ | ⟨hrne, f5, hf5, hcont⟩
  · rcases hbr with ⟨_, hb | hb, _⟩ | ⟨rfl, hb⟩ | ⟨d, rfl, hb⟩
    · obtain ⟨hc, _⟩ := byteEvalInstrs_br_elim hb; cases hc
    · obtain ⟨hc, _⟩ := byteEvalInstrs_br_elim hb; cases hc
    · obtain ⟨hc, _⟩ := byteEvalInstrs_br_elim hb; cases hc
    · obtain ⟨hc, _⟩ := byteEvalInstrs_br_elim hb; cases hc; exact Or.inl rfl
  · have hrNe0 : r ≠ 0 := by
      intro h0; subst h0; exact absurd hrne (by decide)
    obtain ⟨hlt, hst, hgl2⟩ := hpush hrNe0
    right
    refine ⟨f5 + 1, st2.mem, by omega, hlt, hst, ?_⟩
    rw [← hloc2, ← hgl2]; exact hcont

/-- Inversion for the inlined Expr-arena field-load child-push pattern (`App`, `Lam`/`ForallE`, `LetE`):
    `[.localGet 4, .i32Load 2 off, .call chk_spb_push, .i32Eqz, .ifElse .empty [.br 4] []] ++ rest`. -/
theorem parPushChildLoad_elim {env : ModuleEnv} {E : ExprGraph} (H : ParEnv env E)
    {off childVal : UInt32}
    {fuel : Nat} {rest : List Instr} {st : ByteState} {ctrl : Control} {st' : ByteState}
    (heff : effectiveAddr (st.locals 4) off = some (off + st.locals 4))
    (hrd : st.mem.read32 (off + st.locals 4) = childVal)
    (hstk : st.stack = [])
    (h : byteEvalInstrs env fuel
      ([.localGet 4, .i32Load 2 off, .call Deep.FuncId.chk_spb_push, .i32Eqz,
        .ifElse .empty [.br 4] []] ++ rest) st = .ok ctrl st') :
    ctrl = .br 3 ∨
    ∃ f2 mem', f2 ≤ fuel ∧
      (st.globals Deep.GlobalId.g_sp_b).toNat < 0x3BFFFFF0 ∧
      st.mem.store32 (st.globals Deep.GlobalId.g_sp_b) childVal = some mem' ∧
      byteEvalInstrs env f2 rest
        { locals := st.locals,
          globals := setAt st.globals Deep.GlobalId.g_sp_b (st.globals Deep.GlobalId.g_sp_b + 4),
          mem := mem', stack := [] } = .ok ctrl st' := by
  rcases st with ⟨locs, gls, mem, stk⟩; dsimp only at heff hrd hstk; subst hstk
  have hs0 : ∀ f, byteEvalInstr env (f + 1) (.localGet 4) { locals := locs, globals := gls, mem := mem, stack := [] } =
      .ok .normal { locals := locs, globals := gls, mem := mem, stack := [locs 4] } := fun _ => rfl
  obtain ⟨f1, rfl, h1⟩ := byteEvalInstrs_step hs0 h
  cases hld : mem.load32 (off + locs 4) with
  | none =>
    exact False.elim (byteEvalInstrs_load32_none_absurd heff hld h1)
  | some v =>
    have hv : v = childVal := by
      unfold ByteMem.load32 at hld; split at hld <;> cases hld; exact hrd
    have hsLd : ∀ f, byteEvalInstr env (f + 1) (.i32Load 2 off)
        { locals := locs, globals := gls, mem := mem, stack := [locs 4] } =
        .ok .normal { locals := locs, globals := gls, mem := mem, stack := [childVal] } := by
      intro _; simp [byteEvalInstr, heff, hld, hv]
    obtain ⟨f2, hf2, h2⟩ := byteEvalInstrs_step hsLd h1
    obtain ⟨f3, st2, hf3, hcP, h3⟩ := byteEvalInstrs_call_cons_elim h2
    obtain ⟨_, hloc2, r, hstk2, hpush⟩ := eval_chk_spb_push_sound H hcP
    have hsEqz : ∀ f, byteEvalInstr env (f + 1) .i32Eqz st2 =
        .ok .normal { st2 with stack := [boolToU32 (r == 0)] } := by
      intro f; simp [byteEvalInstr, hstk2]
    obtain ⟨f4, hf4, h4⟩ := byteEvalInstrs_step hsEqz h3
    rcases byteEvalInstrs_ifEmpty_elim h4 with ⟨hr0, f5, hf5, hbr⟩ | ⟨hrne, f5, hf5, hcont⟩
    · rcases hbr with ⟨_, hb | hb, _⟩ | ⟨rfl, hb⟩ | ⟨d, rfl, hb⟩
      · obtain ⟨hc, _⟩ := byteEvalInstrs_br_elim hb; cases hc
      · obtain ⟨hc, _⟩ := byteEvalInstrs_br_elim hb; cases hc
      · obtain ⟨hc, _⟩ := byteEvalInstrs_br_elim hb; cases hc
      · obtain ⟨hc, _⟩ := byteEvalInstrs_br_elim hb; cases hc; exact Or.inl rfl
    · have hrNe0 : r ≠ 0 := by
        intro h0; subst h0; exact absurd hrne (by decide)
      obtain ⟨hlt, hst, hgl2⟩ := hpush hrNe0
      right
      refine ⟨f5 + 1, st2.mem, by omega, hlt, hst, ?_⟩
      rw [← hloc2, ← hgl2]; exact hcont

/-- Inversion for the reusable declaration-ID bound check:
    `[.localGet dIdx, .i32Eqz, .localGet dIdx, .localGet 1, .i32GeU, .i32Or,
      .ifElse .empty [.i32Const 2, .localGet errIdx, .localGet 1, .call set_error, .br 4] []] ++ rest`. -/
theorem parCheckDeclLt_elim {env : ModuleEnv}
    {dIdx errIdx fuel : Nat} {rest : List Instr} {st : ByteState} {ctrl : Control} {st' : ByteState}
    (hstk : st.stack = [])
    (h : byteEvalInstrs env fuel
      ([.localGet dIdx, .i32Eqz, .localGet dIdx, .localGet 1, .i32GeU, .i32Or,
        .ifElse .empty [.i32Const 2, .localGet errIdx, .localGet 1, .call Generated.FuncId.set_error, .br 4] []] ++ rest)
      st = .ok ctrl st') :
    ctrl = .br 3 ∨
    (0 < (st.locals dIdx).toNat ∧ (st.locals dIdx).toNat < (st.locals 1).toNat ∧
      ∃ f2, f2 ≤ fuel ∧ byteEvalInstrs env f2 rest st = .ok ctrl st') := by
  rcases st with ⟨locs, gls, mem, stk⟩; dsimp only at hstk; subst hstk
  let cond := boolToU32 (locs dIdx == 0) ||| boolToU32 (locs 1 ≤ locs dIdx)
  have hpre : byteEvalInstrs env 15
      [.localGet dIdx, .i32Eqz, .localGet dIdx, .localGet 1, .i32GeU, .i32Or]
      { locals := locs, globals := gls, mem := mem, stack := [] } =
      .ok .normal { locals := locs, globals := gls, mem := mem, stack := [cond] } := by
    simp [byteEvalInstrs, byteEvalInstr, cond]
  obtain ⟨f1, hf1, h1⟩ := byteEvalInstrs_det_prefix hpre h
  rcases byteEvalInstrs_ifEmpty_elim h1 with ⟨hc, f2, hf2, hfail⟩ | ⟨hc0, f2, hf2, hcont⟩
  · have hpreErr : byteEvalInstrs env 10 [.i32Const 2, .localGet errIdx, .localGet 1]
        { locals := locs, globals := gls, mem := mem, stack := [] } =
        .ok .normal { locals := locs, globals := gls, mem := mem, stack := [locs 1, locs errIdx, 2] } := by
      simp [byteEvalInstrs, byteEvalInstr]
    have hfailBr : ∀ {cb stb},
        byteEvalInstrs env f2 [.i32Const 2, .localGet errIdx, .localGet 1, .call Generated.FuncId.set_error, .br 4]
          { locals := locs, globals := gls, mem := mem, stack := [] } = .ok cb stb →
        cb = .br 4 := by
      intro cb stb hb
      obtain ⟨f3, _, h3⟩ := byteEvalInstrs_det_prefix hpreErr hb
      obtain ⟨f4, stE, _, _, h4⟩ := byteEvalInstrs_call_cons_elim h3
      exact (byteEvalInstrs_br_elim h4).1
    rcases hfail with ⟨_, hb | hb, _⟩ | ⟨rfl, hb⟩ | ⟨d, rfl, hb⟩
    · exact absurd (hfailBr hb) (by decide)
    · exact absurd (hfailBr hb) (by decide)
    · exact absurd (hfailBr hb) (by decide)
    · have := hfailBr hb; cases this; exact Or.inl rfl
  · have hpos : 0 < (locs dIdx).toNat := by
      cases h0 : (locs dIdx == 0) with
      | true =>
        simp only [cond, h0, boolToU32, ↓reduceIte] at hc0
        cases hle : decide (locs 1 ≤ locs dIdx) <;> simp [hle] at hc0
      | false =>
        have hne : locs dIdx ≠ 0 := beq_eq_false_iff_ne.mp h0
        have : (locs dIdx).toNat ≠ 0 := fun hz => hne (by
          cases hloc : locs dIdx; congr; rw [hloc] at hz; exact BitVec.eq_of_toNat_eq hz)
        omega
    have hlt : (locs dIdx).toNat < (locs 1).toNat := by
      cases hle : decide (locs 1 ≤ locs dIdx) with
      | true =>
        simp only [cond, hle, boolToU32, ↓reduceIte] at hc0
        cases h0 : (locs dIdx == 0) <;> simp [h0] at hc0
      | false =>
        have hnotle : ¬(locs 1 ≤ locs dIdx) := of_decide_eq_false hle
        have : ¬((locs 1).toNat ≤ (locs dIdx).toNat) := fun h => hnotle (UInt32.le_iff_toNat_le.mpr h)
        omega
    exact Or.inr ⟨hpos, hlt, f2 + 1, by omega, hcont⟩

-- =============================================================================
-- 6. Loop Invariant & Soundness of `$par_expr_decls_lt` (569 bytes)
-- =============================================================================

/-- Pushing `v` onto Work Stack B preserves the Seg-0 bound on all stack entries. -/
theorem onStack_push_seg0 {spBase sp v : UInt32} {mem mem' : ByteMem}
    (hle : spBase.toNat ≤ sp.toNat) (hlim : sp.toNat < 0x3BFFFFF0)
    (halign : (sp.toNat - spBase.toNat) % 4 = 0)
    (hst : mem.store32 sp v = some mem')
    (hold : ∀ y, OnStack spBase sp mem y → y.toNat < 0x015FFFF0)
    (hv : v.toNat < 0x015FFFF0) :
    ∀ y, OnStack spBase (sp + 4) mem' y → y.toNat < 0x015FFFF0 := by
  intro y ⟨a, hlo, hhi, hal, hrd⟩
  have hsp4 : (sp + 4).toNat = sp.toNat + 4 := by
    rw [UInt32.toNat_add]; have h4 : (4 : UInt32).toNat = 4 := rfl
    rw [h4, Nat.mod_eq_of_lt (by omega)]
  by_cases ha : a.toNat < sp.toNat
  · have hrd0 : mem.read32 a = y := by
      rw [← ByteMem.read32_store32_disjoint hst (by omega) (by omega) (by omega)]; exact hrd
    exact hold y ⟨a, hlo, ha, hal, hrd0⟩
  · have haEq : a = sp := u32_eq_of_toNat_eq (by omega)
    rw [haEq, ByteMem.read32_store32_same hst (by omega)] at hrd
    subst hrd; exact hv

/-- Worklist + Monotonic DAG Cache loop invariant for `$par_expr_decls_lt` (606 bytes). -/
structure ParLoopInv (E : ExprGraph) (root maxDecl spBase : UInt32)
    (S : UInt32 → Prop) (st : ByteState) : Prop where
  spBase_ge   : 0x3B000000 ≤ spBase.toNat
  spBase_al   : spBase.toNat % 4 = 0
  spBase_le   : spBase.toNat ≤ (st.globals Deep.GlobalId.g_sp_b).toNat
  sp_le_lim   : (st.globals Deep.GlobalId.g_sp_b).toNat ≤ 0x3BFFFFF0
  sp_align    : ((st.globals Deep.GlobalId.g_sp_b).toNat - spBase.toNat) % 4 = 0
  loc_max     : st.locals 1 = maxDecl
  loc_spBase  : st.locals 2 = spBase
  loc_nat_d   : st.locals 9 ≠ 0xFFFFFFFF → st.locals 9 = E.envFind E.natName
  loc_str_d   : st.locals 10 ≠ 0xFFFFFFFF → st.locals 10 = E.envFind E.strName
  stk_empty   : st.stack = []
  expr_mem    : MemMatchesExprGraph E st.mem
  seg0_closed : ∀ x y, x.toNat < 0x015FFFF0 → ExprChild E x y → y.toNat < 0x015FFFF0
  stk_seg0    : ∀ y, OnStack spBase (st.globals Deep.GlobalId.g_sp_b) st.mem y → y.toNat < 0x015FFFF0
  cache_inv   : CacheInv E maxDecl S st.mem
  root_cov    : root = 0 ∨ OnStack spBase (st.globals Deep.GlobalId.g_sp_b) st.mem root ∨
                S root ∨ AllDeclsLt E maxDecl root
  s_node      : ∀ x, S x → x ≠ 0 → NodeDeclLt E maxDecl x
  s_closed    : ∀ x y, S x → ExprChild E x y →
                y = 0 ∨ OnStack spBase (st.globals Deep.GlobalId.g_sp_b) st.mem y ∨
                S y ∨ AllDeclsLt E maxDecl y

/-- Helper: when the work stack is empty (`g_sp_b ≤ spBase`), `ParLoopInv` immediately implies
    BOTH `AllDeclsLt E maxDecl root` AND `CacheValid E st.mem`! -/
theorem parLoopInv_done {E : ExprGraph} {root maxDecl spBase : UInt32}
    {S : UInt32 → Prop} {st : ByteState}
    (hinv : ParLoopInv E root maxDecl spBase S st)
    (hempty : st.globals Deep.GlobalId.g_sp_b ≤ spBase) :
    AllDeclsLt E maxDecl root ∧ CacheValid E st.mem := by
  have hspEq : (st.globals Deep.GlobalId.g_sp_b).toNat = spBase.toNat := by
    have := UInt32.le_iff_toNat_le.mp hempty; have := hinv.spBase_le; omega
  have hnoStk : ∀ y, ¬ OnStack spBase (st.globals Deep.GlobalId.g_sp_b) st.mem y := by
    intro y ⟨a, hlo, hhi, _, _⟩; omega
  have hSall : ∀ x, S x → AllDeclsLt E maxDecl x :=
    allDeclsLt_of_closed hinv.s_node (fun x y hSx hxy => by
      rcases hinv.s_closed x y hSx hxy with rfl | hstk | hSy | hall
      · exact Or.inl rfl
      · exact absurd hstk (hnoStk y)
      · exact Or.inr (Or.inl hSy)
      · exact Or.inr (Or.inr hall))
  constructor
  · rcases hinv.root_cov with rfl | hstk | hS | hall
    · exact AllDeclsLt.zero E maxDecl
    · exact absurd hstk (hnoStk root)
    · exact hSall root hS
    · exact hall
  · intro e he hne
    rcases hinv.cache_inv e he hne with hall | ⟨hm, hSe⟩
    · exact hall
    · rw [hm]; exact hSall e hSe

/-- Helper to construct the updated `ParLoopInv` after processing a non-zero cache-miss node `e`
    whose `NodeDeclLt E maxDecl e` holds and whose children are all on stack. -/
theorem mk_next_inv {E : ExprGraph} {root maxDecl spBase e : UInt32}
    {S : UInt32 → Prop} {st0 st1 : ByteState}
    (hinv : ParLoopInv E root maxDecl spBase S st0)
    (hpop_stk : ∀ y, OnStack spBase (st0.globals Deep.GlobalId.g_sp_b) st0.mem y →
        OnStack spBase (st1.globals Deep.GlobalId.g_sp_b) st1.mem y ∨ y = e)
    (hspBase_le : spBase.toNat ≤ (st1.globals Deep.GlobalId.g_sp_b).toNat)
    (hsp_le_lim : (st1.globals Deep.GlobalId.g_sp_b).toNat ≤ 0x3BFFFFF0)
    (hsp_align : ((st1.globals Deep.GlobalId.g_sp_b).toNat - spBase.toNat) % 4 = 0)
    (hloc1 : st1.locals 1 = maxDecl)
    (hloc2 : st1.locals 2 = spBase)
    (hloc9 : st1.locals 9 ≠ 0xFFFFFFFF → st1.locals 9 = E.envFind E.natName)
    (hloc10 : st1.locals 10 ≠ 0xFFFFFFFF → st1.locals 10 = E.envFind E.strName)
    (hstk : st1.stack = [])
    (hexpr : MemMatchesExprGraph E st1.mem)
    (hstkSeg0 : ∀ y, OnStack spBase (st1.globals Deep.GlobalId.g_sp_b) st1.mem y → y.toNat < 0x015FFFF0)
    (hcache : CacheInv E maxDecl (fun z => S z ∨ z = e) st1.mem)
    (henode : NodeDeclLt E maxDecl e)
    (hechild : ∀ y, ExprChild E e y → OnStack spBase (st1.globals Deep.GlobalId.g_sp_b) st1.mem y) :
    ParLoopInv E root maxDecl spBase (fun z => S z ∨ z = e) st1 where
  spBase_ge := hinv.spBase_ge
  spBase_al := hinv.spBase_al
  spBase_le := hspBase_le
  sp_le_lim := hsp_le_lim
  sp_align := hsp_align
  loc_max := hloc1
  loc_spBase := hloc2
  loc_nat_d := hloc9
  loc_str_d := hloc10
  stk_empty := hstk
  expr_mem := hexpr
  seg0_closed := hinv.seg0_closed
  stk_seg0 := hstkSeg0
  cache_inv := hcache
  root_cov := by
    rcases hinv.root_cov with rfl | hst | hS | hall
    · exact Or.inl rfl
    · rcases hpop_stk root hst with hst1 | rfl
      · exact Or.inr (Or.inl hst1)
      · exact Or.inr (Or.inr (Or.inl (Or.inr rfl)))
    · exact Or.inr (Or.inr (Or.inl (Or.inl hS)))
    · exact Or.inr (Or.inr (Or.inr hall))
  s_node := by
    intro x hx hne
    rcases hx with hSx | rfl
    · exact hinv.s_node x hSx hne
    · exact henode
  s_closed := by
    intro x y hx hxy
    rcases hx with hSx | rfl
    · rcases hinv.s_closed x y hSx hxy with rfl | hst | hSy | hall
      · exact Or.inl rfl
      · rcases hpop_stk y hst with hst1 | rfl
        · exact Or.inr (Or.inl hst1)
        · exact Or.inr (Or.inr (Or.inl (Or.inr rfl)))
      · exact Or.inr (Or.inr (Or.inl (Or.inl hSy)))
      · exact Or.inr (Or.inr (Or.inr hall))
    · exact Or.inr (Or.inl (hechild y hxy))

theorem MemAgreeCacheAndStack.symm {m1 m2 : ByteMem} (h : MemAgreeCacheAndStack m1 m2) :
    MemAgreeCacheAndStack m2 m1 := fun a ha => (h a ha).symm

theorem MemAgreeCacheAndStack.refl (m : ByteMem) : MemAgreeCacheAndStack m m :=
  fun _ _ => rfl


/-- Helper for `effectiveAddr (e <<< 5) base` on Expr Arena Seg 0 (`e < 0x015FFFF0`). -/
theorem eff_exprSeg0 {e base : UInt32} (he : e.toNat < 0x015FFFF0)
    (hlo : 0x06800000 ≤ base.toNat) (hhi : base.toNat ≤ 0x06800010) :
    effectiveAddr (e <<< (5 &&& 31)) base = some (base + (e <<< (5 &&& 31))) := by
  have hb := exprSeg0_addr_bounds he hlo hhi
  unfold effectiveAddr
  simp only [hb.2.1, ↓reduceIte]


end Proofs.ParAcyclicity
