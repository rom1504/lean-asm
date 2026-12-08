import Proofs.ParAcyclicity.LoopTags3_7

namespace Proofs.ParAcyclicity

open Wasm Kernel Generated Generated.Deep Proofs.LevelOrder

private theorem eval_cache_st1_prefix (env : ModuleEnv) (locs gls : Nat → UInt32) (mem mem1 : ByteMem)
    (e maxDecl caddr : UInt32)
    (hl1 : locs 1 = maxDecl) (hl3 : locs 3 = e) (hl5 : locs 5 = caddr)
    (hst1 : mem.store32 caddr e = some mem1) :
    byteEvalInstrs env 10 [.localGet 5, .localGet 3, .i32Store 2 0, .localGet 5, .localGet 1]
      { locals := locs, globals := gls, mem := mem, stack := [] } =
      .ok .normal { locals := locs, globals := gls, mem := mem1, stack := [maxDecl, caddr] } := by
  simp only [byteEvalInstrs, byteEvalInstr, hl1, hl3, hl5, eff_add_zero, hst1]

/-- Standalone evaluation of the 6-instruction cache-write prefix in the cache-miss path. -/
private theorem eval_cache_store_prefix (env : ModuleEnv) (locs gls : Nat → UInt32) (mem mem1 mem2 : ByteMem)
    (e maxDecl caddr : UInt32)
    (hl1 : locs 1 = maxDecl) (hl3 : locs 3 = e) (hl5 : locs 5 = caddr)
    (heff4 : effectiveAddr caddr 4 = some (caddr + 4))
    (hst1 : mem.store32 caddr e = some mem1)
    (hst2 : mem1.store32 (caddr + 4) maxDecl = some mem2) :
    byteEvalInstrs env 12
      [.localGet 5, .localGet 3, .i32Store 2 0,
       .localGet 5, .localGet 1, .i32Store 2 4]
      { locals := locs, globals := gls, mem := mem, stack := [] } =
      .ok .normal { locals := locs, globals := gls, mem := mem2, stack := [] } := by
  simp only [byteEvalInstrs, byteEvalInstr, hl1, hl3, hl5, eff_add_zero, heff4, hst1, hst2]

/-- Helper for the cache-miss branch of `par_loop_body_step` (store `(e, maxDecl)` + dispatch). -/
private theorem par_loop_cache_miss {env : ModuleEnv} {E : ExprGraph} (H : ParEnv env E)
    {root maxDecl spBase e : UInt32} {S : UInt32 → Prop}
    {locs gls locs2 : Nat → UInt32} {mem : ByteMem} {f7 : Nat} {ctrl : Control} {st' : ByteState}
    (hinv : ParLoopInv E root maxDecl spBase S { locals := locs, globals := gls, mem := mem, stack := [] })
    (hltSp : spBase.toNat < (gls Deep.GlobalId.g_sp_b).toNat)
    (hsp4 : (gls Deep.GlobalId.g_sp_b - 4).toNat = (gls Deep.GlobalId.g_sp_b).toNat - 4)
    (heEq : e = mem.read32 (gls Deep.GlobalId.g_sp_b - 4))
    (he0 : e ≠ 0) (heSeg0 : e.toNat < 0x015FFFF0)
    (hl1 : locs2 1 = maxDecl) (hl2 : locs2 2 = spBase)
    (hl3 : locs2 3 = e) (hl4 : locs2 4 = e <<< (5 &&& 31))
    (hl5 : locs2 5 = parCacheAddr e) (hl6 : locs2 6 = E.tag e)
    (hl9 : locs2 9 ≠ 0xFFFFFFFF → locs2 9 = E.envFind E.natName)
    (hl10 : locs2 10 ≠ 0xFFFFFFFF → locs2 10 = E.envFind E.strName)
    (hmiss : byteEvalInstrs env (f7 + 1)
      ([.localGet 5, .localGet 3, .i32Store 2 0,
        .localGet 5, .localGet 1, .i32Store 2 4] ++ parLoopTagsAll)
      { locals := locs2, globals := setAt gls Deep.GlobalId.g_sp_b (gls Deep.GlobalId.g_sp_b - 4),
        mem := mem, stack := [] } = .ok ctrl st') :
    (ctrl = .br 1 ∧ AllDeclsLt E maxDecl root ∧ CacheValid E st'.mem ∧
      st'.locals 2 = spBase ∧ st'.stack = []) ∨
    (ctrl = .br 0 ∧ ∃ S', ParLoopInv E root maxDecl spBase S' st') ∨
    ctrl = .br 2 := by
  have hspBaseGe := hinv.spBase_ge
  have hspLim := hinv.sp_le_lim; dsimp only at hspLim
  have hspAl := hinv.sp_align; dsimp only at hspAl
  let gls1 := setAt gls Deep.GlobalId.g_sp_b (gls Deep.GlobalId.g_sp_b - 4)
  have hcb : (parCacheAddr e).toNat + 8 ≤ 0x38800000 := (parCacheAddr_bounds e).2.1
  have heff4 : effectiveAddr (parCacheAddr e) 4 = some (parCacheAddr e + 4) := by
    rw [← u32_add4_comm]; exact eff_add_four (by omega)
  cases hst1 : mem.store32 (parCacheAddr e) e with
  | none =>
    have hpreA : byteEvalInstrs env 5 [.localGet 5, .localGet 3]
        { locals := locs2, globals := gls1, mem := mem, stack := [] } =
        .ok .normal { locals := locs2, globals := gls1, mem := mem, stack := [e, parCacheAddr e] } := by
      rw [← hl5, ← hl3]; rfl
    obtain ⟨fA, _, hA⟩ := byteEvalInstrs_det_prefix hpreA hmiss
    exact False.elim (byteEvalInstrs_store32_none_absurd (eff_add_zero (parCacheAddr e)) hst1 hA)
  | some mem1 =>
    cases hst2 : mem1.store32 (parCacheAddr e + 4) maxDecl with
    | none =>
      have hpreSt1 := eval_cache_st1_prefix env locs2 gls1 mem mem1 e maxDecl (parCacheAddr e) hl1 hl3 hl5 hst1
      obtain ⟨f7', _, h7'⟩ := byteEvalInstrs_det_prefix hpreSt1 hmiss
      exact False.elim (byteEvalInstrs_store32_none_absurd heff4 hst2 h7')
    | some mem2 =>
      have hpreStore := eval_cache_store_prefix env locs2 gls1 mem mem1 mem2 e maxDecl (parCacheAddr e)
        hl1 hl3 hl5 heff4 hst1 hst2
      obtain ⟨f8, _, h8⟩ := byteEvalInstrs_det_prefix hpreStore hmiss
      have hcache2 : CacheInv E maxDecl (fun z => S z ∨ z = e) mem2 :=
        cacheInv_write_pair hinv.cache_inv hst1 hst2
      have hexpr2 : MemMatchesExprGraph E mem2 :=
        memMatchesExprGraph_of_store_cache hst1 hst2 hinv.expr_mem
      have hpop2 : ∀ y, OnStack spBase (gls Deep.GlobalId.g_sp_b) mem y →
          OnStack spBase (gls Deep.GlobalId.g_sp_b - 4) mem2 y ∨ y = e := by
        intro y hy
        rcases onStack_pop hspBaseGe hltSp hspAl hy with hy1 | hye
        · exact Or.inl (onStack_of_store_cache hspBaseGe (by omega) hst1 hst2 hy1)
        · exact Or.inr (hye.trans heEq.symm)
      have hstkSeg0 : ∀ y, OnStack spBase (gls Deep.GlobalId.g_sp_b - 4) mem2 y → y.toNat < 0x015FFFF0 := by
        intro y ⟨a, hlo, hhi, hal, hrd⟩
        have ⟨heLo, heHi, _⟩ := parCacheAddr_bounds e
        have he4 := parCacheAddr_add4_toNat e
        have hrd0 : mem.read32 a = y := by
          rw [← ByteMem.read32_store32_disjoint hst1 (by omega) (by omega) (by omega),
              ← ByteMem.read32_store32_disjoint hst2 (by omega) (by omega) (by omega)]
          exact hrd
        have hstk0 := hinv.stk_seg0; dsimp only at hstk0
        exact hstk0 y ⟨a, hlo, by omega, hal, hrd0⟩
      exact par_loop_tags_3_7 (locs3 := locs2) H hinv hltSp hsp4
        hl1 hl2 hl3 hl4 hl6 hl9 hl10 he0 heSeg0 hexpr2 hstkSeg0 hcache2 hpop2 h8

/-- Standalone evaluation of the loop-header stack-empty check (`g_sp_b ≤ spBase`). -/
private theorem eval_loop_hdr_check (env : ModuleEnv) (locs gls : Nat → UInt32) (mem : ByteMem)
    (spBase : UInt32) (hl2 : locs 2 = spBase) :
    byteEvalInstrs env 10 [.globalGet Deep.GlobalId.g_sp_b, .localGet 2, .i32LeU]
      { locals := locs, globals := gls, mem := mem, stack := [] } =
      .ok .normal { locals := locs, globals := gls, mem := mem,
                    stack := [boolToU32 (gls Deep.GlobalId.g_sp_b ≤ spBase)] } := by
  rw [← hl2]; rfl

/-- Standalone evaluation of popping `g_sp_b := sp - 4` when `¬(sp ≤ spBase)`. -/
private theorem eval_loop_pop_sp (env : ModuleEnv) (locs gls : Nat → UInt32) (mem : ByteMem)
    (spBase : UInt32) (hdone : ¬(gls Deep.GlobalId.g_sp_b ≤ spBase)) :
    byteEvalInstrs env 12
      [.brIf 1, .globalGet Deep.GlobalId.g_sp_b, .i32Const 4, .i32Sub, .globalSet Deep.GlobalId.g_sp_b,
       .globalGet Deep.GlobalId.g_sp_b]
      { locals := locs, globals := gls, mem := mem, stack := [boolToU32 (gls Deep.GlobalId.g_sp_b ≤ spBase)] } =
      .ok .normal { locals := locs, globals := setAt gls Deep.GlobalId.g_sp_b (gls Deep.GlobalId.g_sp_b - 4),
                    mem := mem, stack := [gls Deep.GlobalId.g_sp_b - 4] } := by
  simp only [byteEvalInstrs, byteEvalInstr, hdone, decide_false, boolToU32_ne_zero, Bool.false_eq_true,
    ↓reduceIte, setAt, beq_self_eq_true]

/-- Standalone evaluation of loading `e` into local 3 from `sp - 4` and testing `e == 0`. -/
private theorem eval_loop_load_e (env : ModuleEnv) (locs gls1 : Nat → UInt32) (mem : ByteMem)
    (addr e : UInt32) (hld : mem.load32 addr = some e) :
    byteEvalInstrs env 10 [.i32Load 2 0, .localSet 3, .localGet 3, .i32Eqz]
      { locals := locs, globals := gls1, mem := mem, stack := [addr] } =
      .ok .normal { locals := setAt locs 3 e, globals := gls1, mem := mem, stack := [boolToU32 (e == 0)] } := by
  simp only [byteEvalInstrs, byteEvalInstr, eff_add_zero, hld, setAt, beq_self_eq_true, ↓reduceIte]

/-- Standalone evaluation of computing `eoff = e <<< 5` into local 4 when `e ≠ 0`. -/
private theorem eval_loop_eoff (env : ModuleEnv) (locs1 gls1 : Nat → UInt32) (mem : ByteMem) (e : UInt32)
    (hl3 : locs1 3 = e) (he0 : e ≠ 0) :
    byteEvalInstrs env 12
      [.brIf 0, .localGet 3, .i32Const 5, .i32Shl, .localSet 4, .localGet 4]
      { locals := locs1, globals := gls1, mem := mem, stack := [boolToU32 (e == 0)] } =
      .ok .normal { locals := setAt locs1 4 (e <<< (5 &&& 31)), globals := gls1, mem := mem,
                    stack := [e <<< (5 &&& 31)] } := by
  have he0F : (e == 0) = false := beq_eq_false_iff_ne.mpr he0
  simp only [byteEvalInstrs, byteEvalInstr, he0F, boolToU32_ne_zero, Bool.false_eq_true, ↓reduceIte,
    hl3, setAt, beq_self_eq_true]

/-- Standalone evaluation of loading `tag` into local 6 and testing `tag ≤ 2`. -/
private theorem eval_loop_load_tag (env : ModuleEnv) (locsEoff gls1 : Nat → UInt32) (mem : ByteMem)
    (eoff tag : UInt32)
    (heff0 : effectiveAddr eoff 0x06800000 = some ((0x06800000 : UInt32) + eoff))
    (hldTag : mem.load32 ((0x06800000 : UInt32) + eoff) = some tag) :
    byteEvalInstrs env 12
      [.i32Load 2 0x06800000, .localSet 6, .localGet 6, .i32Const 2, .i32LeU]
      { locals := locsEoff, globals := gls1, mem := mem, stack := [eoff] } =
      .ok .normal { locals := setAt locsEoff 6 tag, globals := gls1, mem := mem,
                    stack := [boolToU32 (tag ≤ 2)] } := by
  simp only [byteEvalInstrs, byteEvalInstr, heff0, hldTag, setAt, beq_self_eq_true, ↓reduceIte]

/-- Standalone evaluation of loading cache entry word 0 (`ce`) and comparing `ce == e`. -/
private theorem eval_loop_load_c0 (env : ModuleEnv) (locs2 gls1 : Nat → UInt32) (mem : ByteMem)
    (caddr ce e : UInt32) (hl3 : locs2 3 = e) (hl5 : locs2 5 = caddr)
    (hldC0 : mem.load32 caddr = some ce) :
    byteEvalInstrs env 12 [.i32Load 2 0, .localGet 3, .i32Eq, .localGet 5]
      { locals := locs2, globals := gls1, mem := mem, stack := [caddr] } =
      .ok .normal { locals := locs2, globals := gls1, mem := mem, stack := [caddr, boolToU32 (ce == e)] } := by
  simp only [byteEvalInstrs, byteEvalInstr, eff_add_zero, hldC0, hl3, hl5]

/-- Standalone evaluation of loading cache entry word 1 (`cm`) and computing `hitCond`. -/
private theorem eval_loop_load_c4 (env : ModuleEnv) (locs2 gls1 : Nat → UInt32) (mem : ByteMem)
    (caddr ce e cm maxDecl : UInt32) (hl1 : locs2 1 = maxDecl)
    (heff4 : effectiveAddr caddr 4 = some (caddr + 4))
    (hldC4 : mem.load32 (caddr + 4) = some cm) :
    byteEvalInstrs env 12 [.i32Load 2 4, .localGet 1, .i32LeU, .i32And]
      { locals := locs2, globals := gls1, mem := mem, stack := [caddr, boolToU32 (ce == e)] } =
      .ok .normal { locals := locs2, globals := gls1, mem := mem,
                    stack := [boolToU32 (ce == e) &&& boolToU32 (cm ≤ maxDecl)] } := by
  simp only [byteEvalInstrs, byteEvalInstr, heff4, hldC4, hl1]

/-- Standalone evaluation of the 12-instruction cache-address calculation prefix (when `¬(tag ≤ 2)`). -/
private theorem eval_caddr_prefix (env : ModuleEnv) (locsTag gls1 : Nat → UInt32) (mem : ByteMem)
    (e tag : UInt32) (hl3 : locsTag 3 = e) (hgt2 : ¬(tag ≤ 2)) :
    byteEvalInstrs env 15
      [.brIf 0, .i32Const 0x38400000,
       .localGet 3, .i32Const 0x9E3779B1, .i32Mul, .i32Const 0x7FFFF, .i32And,
       .i32Const 3, .i32Shl, .i32Add, .localSet 5, .localGet 5]
      { locals := locsTag, globals := gls1, mem := mem, stack := [boolToU32 (tag ≤ 2)] } =
      .ok .normal { locals := setAt locsTag 5 (parCacheAddr e), globals := gls1, mem := mem, stack := [parCacheAddr e] } := by
  simp only [byteEvalInstrs, byteEvalInstr, hgt2, decide_false, boolToU32_ne_zero, Bool.false_eq_true, ↓reduceIte,
    hl3, setAt, beq_self_eq_true, parCacheAddr]

/-- Single-iteration soundness of `parExprDeclsLtLoopBody` (606-byte real bytecode). -/
theorem par_loop_body_step {env : ModuleEnv} {E : ExprGraph} (H : ParEnv env E)
    {root maxDecl spBase : UInt32} {S : UInt32 → Prop} {fuel : Nat} {st : ByteState}
    {ctrl : Control} {st' : ByteState}
    (hinv : ParLoopInv E root maxDecl spBase S st)
    (hev : byteEvalInstrs env fuel parExprDeclsLtLoopBody st = .ok ctrl st') :
    (ctrl = .br 1 ∧ AllDeclsLt E maxDecl root ∧ CacheValid E st'.mem ∧
      st'.locals 2 = spBase ∧ st'.stack = []) ∨
    (ctrl = .br 0 ∧ ∃ S', ParLoopInv E root maxDecl spBase S' st') ∨
    ctrl = .br 2 := by
  rcases st with ⟨locs, gls, mem, stk⟩
  have hstk0 := hinv.stk_empty; dsimp only at hstk0; subst hstk0
  have hlocMax := hinv.loc_max; have hlocSp := hinv.loc_spBase
  have hspBaseLe := hinv.spBase_le; have hspLim := hinv.sp_le_lim
  have hspAl := hinv.sp_align; have hspBaseGe := hinv.spBase_ge; have hspBaseAl := hinv.spBase_al
  dsimp only at hlocMax hlocSp hspBaseLe hspLim hspAl
  let sp := gls Deep.GlobalId.g_sp_b
  have hspEqG : sp = gls Deep.GlobalId.g_sp_b := rfl
  rw [← hspEqG] at hspBaseLe hspLim hspAl
  -- 1. Check `g_sp_b ≤ sp_base` -> `br_if 1` (`$done`)
  have hpre0 := eval_loop_hdr_check env locs gls mem spBase hlocSp
  have hbodySplit : byteEvalInstrs env fuel
      ([.globalGet Deep.GlobalId.g_sp_b, .localGet 2, .i32LeU] ++
        (.brIf 1 ::
          [.globalGet Deep.GlobalId.g_sp_b, .i32Const 4, .i32Sub, .globalSet Deep.GlobalId.g_sp_b,
           .globalGet Deep.GlobalId.g_sp_b, .i32Load 2 0, .localSet 3,
           .localGet 3, .i32Eqz, .brIf 0,
           .localGet 3, .i32Const 5, .i32Shl, .localSet 4,
           .localGet 4, .i32Load 2 0x06800000, .localSet 6,
           .localGet 6, .i32Const 2, .i32LeU, .brIf 0,
           .i32Const 0x38400000,
           .localGet 3, .i32Const 0x9E3779B1, .i32Mul, .i32Const 0x7FFFF, .i32And,
           .i32Const 3, .i32Shl, .i32Add, .localSet 5,
           .localGet 5, .i32Load 2 0, .localGet 3, .i32Eq,
           .localGet 5, .i32Load 2 4, .localGet 1, .i32LeU, .i32And,
           .ifElse .empty [.br 1] [],
           .localGet 5, .localGet 3, .i32Store 2 0,
           .localGet 5, .localGet 1, .i32Store 2 4] ++
          parLoopTagsAll))
      { locals := locs, globals := gls, mem := mem, stack := [] } = .ok ctrl st' := hev
  obtain ⟨f1, _, h1⟩ := byteEvalInstrs_det_prefix hpre0 hbodySplit
  by_cases hdone : sp ≤ spBase
  · -- Exits via `br_if 1` -> `.br 1` (`$done`)!
    have hdetDone : byteEvalInstrs env 5 [.brIf 1]
        { locals := locs, globals := gls, mem := mem, stack := [boolToU32 (gls Deep.GlobalId.g_sp_b ≤ spBase)] } =
        .ok (.br 1) { locals := locs, globals := gls, mem := mem, stack := [] } := by
      have ht : decide (gls Deep.GlobalId.g_sp_b ≤ spBase) = true := decide_eq_true hdone
      rw [ht]; rfl
    rcases byteEvalInstrs_append_elim (xs := [.brIf 1]) h1 with ⟨_, hbr⟩ | ⟨_, _, _, hbr, _⟩
    · obtain ⟨rfl, rfl⟩ := byteEvalInstrs_det hbr hdetDone
      obtain ⟨hall, hcv⟩ := parLoopInv_done hinv hdone
      exact Or.inl ⟨rfl, hall, hcv, hlocSp, rfl⟩
    · obtain ⟨hc, _⟩ := byteEvalInstrs_det hbr hdetDone; cases hc
  · -- `spBase < sp`: pop `e = mem.read32 (sp - 4)`
    have hltSp : spBase.toNat < sp.toNat := by
      have hnotle : ¬(sp.toNat ≤ spBase.toNat) := fun h => hdone (UInt32.le_iff_toNat_le.mpr h)
      omega
    have hsp4 : (sp - 4).toNat = sp.toNat - 4 := by
      have h4 : (4 : UInt32).toNat = 4 := rfl
      rw [UInt32.toNat_sub_of_le sp 4 (UInt32.le_iff_toNat_le.mpr (by omega)), h4]
    let gls1 := setAt gls Deep.GlobalId.g_sp_b (sp - 4)
    have hprePop := eval_loop_pop_sp env locs gls mem spBase hdone
    obtain ⟨f2, _, h2⟩ := byteEvalInstrs_det_prefix hprePop h1
    cases hldE : mem.load32 (sp - 4) with
    | none =>
      exact False.elim (byteEvalInstrs_load32_none_absurd (eff_add_zero (sp - 4)) hldE h2)
    | some e =>
      have heEq : e = mem.read32 (sp - 4) := by
        unfold ByteMem.load32 at hldE; split at hldE <;> cases hldE; rfl
      have heOnStk : OnStack spBase sp mem e :=
        ⟨sp - 4, by omega, by omega, by omega, heEq.symm⟩
      have hstk0 := hinv.stk_seg0; dsimp only at hstk0; rw [← hspEqG] at hstk0
      have heSeg0 : e.toNat < 0x015FFFF0 := hstk0 e heOnStk
      have hstkSeg0Pop : ∀ y, OnStack spBase (sp - 4) mem y → y.toNat < 0x015FFFF0 := by
        intro y ⟨a, hlo, hhi, hal, hrd⟩
        exact hstk0 y ⟨a, hlo, by omega, hal, hrd⟩
      let locs1 := setAt locs 3 e
      have hpreE := eval_loop_load_e env locs gls1 mem (sp - 4) e hldE
      obtain ⟨f3, _, h3⟩ := byteEvalInstrs_det_prefix hpreE h2
      by_cases he0 : e = 0
      · -- `e = 0`: `br_if 0` fires -> continues loop with same `S`!
        subst he0
        have hdet0 : byteEvalInstrs env 5 [.brIf 0]
            { locals := locs1, globals := gls1, mem := mem, stack := [boolToU32 ((0 : UInt32) == 0)] } =
            .ok (.br 0) { locals := locs1, globals := gls1, mem := mem, stack := [] } := rfl
        rcases byteEvalInstrs_append_elim (xs := [.brIf 0]) h3 with ⟨_, hbr⟩ | ⟨_, _, _, hbr, _⟩
        · obtain ⟨rfl, rfl⟩ := byteEvalInstrs_det hbr hdet0
          right; left; refine ⟨rfl, S, ?_⟩
          refine {
            spBase_ge := hspBaseGe
            spBase_al := hspBaseAl
            spBase_le := by simp [gls1, setAt]; omega
            sp_le_lim := by simp [gls1, setAt]; omega
            sp_align := by simp [gls1, setAt]; omega
            loc_max := by simp [locs1, setAt, hlocMax]
            loc_spBase := by simp [locs1, setAt, hlocSp]
            loc_nat_d := by simp [locs1, setAt]; exact hinv.loc_nat_d
            loc_str_d := by simp [locs1, setAt]; exact hinv.loc_str_d
            stk_empty := rfl
            expr_mem := hinv.expr_mem
            seg0_closed := hinv.seg0_closed
            stk_seg0 := by simpa [gls1, setAt] using hstkSeg0Pop
            cache_inv := hinv.cache_inv
            root_cov := by
              rcases hinv.root_cov with rfl | hst | hS | hall
              · exact Or.inl rfl
              · rcases onStack_pop hspBaseGe hltSp hspAl hst with hst1 | hr0
                · exact Or.inr (Or.inl (by simpa [gls1, setAt] using hst1))
                · exact Or.inl (hr0.trans heEq.symm)
              · exact Or.inr (Or.inr (Or.inl hS))
              · exact Or.inr (Or.inr (Or.inr hall))
            s_node := hinv.s_node
            s_closed := by
              intro x y hSx hxy
              rcases hinv.s_closed x y hSx hxy with rfl | hst | hSy | hall
              · exact Or.inl rfl
              · rcases onStack_pop hspBaseGe hltSp hspAl hst with hst1 | hy0
                · exact Or.inr (Or.inl (by simpa [gls1, setAt] using hst1))
                · exact Or.inl (hy0.trans heEq.symm)
              · exact Or.inr (Or.inr (Or.inl hSy))
              · exact Or.inr (Or.inr (Or.inr hall))
          }
        · obtain ⟨hc, _⟩ := byteEvalInstrs_det hbr hdet0; cases hc
      · -- `e ≠ 0`: compute `eoff = e <<< 5` (local 4) and load `tag = E.tag e` (local 6)
        let eoff : UInt32 := e <<< (5 &&& 31)
        let locsEoff := setAt locs1 4 eoff
        have hpreEoff := eval_loop_eoff env locs1 gls1 mem e (by simp [locs1, setAt]) he0
        obtain ⟨f3a, _, h3a⟩ := byteEvalInstrs_det_prefix hpreEoff h3
        have heff0 : effectiveAddr eoff 0x06800000 = some ((0x06800000 : UInt32) + eoff) :=
          eff_exprSeg0 heSeg0 (by decide) (by decide)
        cases hldTag : mem.load32 ((0x06800000 : UInt32) + eoff) with
        | none =>
          exact False.elim (byteEvalInstrs_load32_none_absurd heff0 hldTag h3a)
        | some tag =>
          have htagEq : tag = E.tag e := by
            unfold ByteMem.load32 at hldTag; split at hldTag <;> cases hldTag
            exact (hinv.expr_mem e heSeg0).1
          let locsTag := setAt locsEoff 6 tag
          have hpreTag := eval_loop_load_tag env locsEoff gls1 mem eoff tag heff0 hldTag
          obtain ⟨f3b, _, h3b⟩ := byteEvalInstrs_det_prefix hpreTag h3a
          by_cases hleaf : tag ≤ 2
          · -- Fast leaf skip: `tag ∈ {0, 1, 2}` (BVar, FVar, Sort) has no Consts and no children!
            have htagLe2 : (E.tag e).toNat ≤ 2 := by
              rw [← htagEq]; exact UInt32.le_iff_toNat_le.mp hleaf
            have hdetLeaf : byteEvalInstrs env 5 [.brIf 0]
                { locals := locsTag, globals := gls1, mem := mem, stack := [boolToU32 (tag ≤ 2)] } =
                .ok (.br 0) { locals := locsTag, globals := gls1, mem := mem, stack := [] } := by
              have ht : decide (tag ≤ 2) = true := decide_eq_true hleaf
              rw [ht]; rfl
            rcases byteEvalInstrs_append_elim (xs := [.brIf 0]) h3b with ⟨_, hbr⟩ | ⟨_, _, _, hbr, _⟩
            · obtain ⟨rfl, rfl⟩ := byteEvalInstrs_det hbr hdetLeaf
              right; left; refine ⟨rfl, fun z => S z ∨ z = e, ?_⟩
              have hcacheExt : CacheInv E maxDecl (fun z => S z ∨ z = e) mem := by
                intro x hx hne
                rcases hinv.cache_inv x hx hne with hall | ⟨hm, hSx⟩
                · exact Or.inl hall
                · exact Or.inr ⟨hm, Or.inl hSx⟩
              exact mk_next_inv hinv
                (fun y hy => by
                  rcases onStack_pop hspBaseGe hltSp hspAl hy with hy1 | hye
                  · exact Or.inl (by simpa [gls1, setAt] using hy1)
                  · exact Or.inr (hye.trans heEq.symm))
                (by simp [gls1, setAt]; omega) (by simp [gls1, setAt]; omega)
                (by simp [gls1, setAt]; omega)
                (by simp [locsTag, locsEoff, locs1, setAt, hlocMax])
                (by simp [locsTag, locsEoff, locs1, setAt, hlocSp])
                (by simp [locsTag, locsEoff, locs1, setAt]; exact hinv.loc_nat_d)
                (by simp [locsTag, locsEoff, locs1, setAt]; exact hinv.loc_str_d)
                rfl hinv.expr_mem (by simpa [gls1, setAt] using hstkSeg0Pop) hcacheExt
                ⟨fun ht => by rw [ht] at htagLe2; exact absurd htagLe2 (by decide),
                 fun ht => by rw [ht] at htagLe2; exact absurd htagLe2 (by decide),
                 fun ht => by rw [ht] at htagLe2; exact absurd htagLe2 (by decide),
                 fun ht => by rw [ht] at htagLe2; exact absurd htagLe2 (by decide)⟩
                (fun y hxy => by
                  rcases hxy with ⟨_, ⟨h4, _⟩ | ⟨h56, _⟩ | ⟨h7, _⟩ | ⟨h10, _⟩ | ⟨h11, _⟩⟩
                  · rw [h4] at htagLe2; exact absurd htagLe2 (by decide)
                  · rcases h56 with h | h <;> rw [h] at htagLe2 <;> exact absurd htagLe2 (by decide)
                  · rw [h7] at htagLe2; exact absurd htagLe2 (by decide)
                  · rw [h10] at htagLe2; exact absurd htagLe2 (by decide)
                  · rw [h11] at htagLe2; exact absurd htagLe2 (by decide))
            · obtain ⟨hc, _⟩ := byteEvalInstrs_det hbr hdetLeaf; cases hc
          · -- `tag > 2`: compute `caddr = parCacheAddr e` and check cache hit
            let caddr := parCacheAddr e
            let locs2 := setAt locsTag 5 caddr
            have hpreCaddr := eval_caddr_prefix env locsTag gls1 mem e tag
              (by simp [locsTag, locsEoff, locs1, setAt]) hleaf
            obtain ⟨f4, _, h4⟩ := byteEvalInstrs_det_prefix hpreCaddr h3b
            cases hldC0 : mem.load32 caddr with
            | none =>
              exact False.elim (byteEvalInstrs_load32_none_absurd (eff_add_zero caddr) hldC0 h4)
            | some ce =>
              have hceEq : ce = mem.read32 caddr := by unfold ByteMem.load32 at hldC0; split at hldC0 <;> cases hldC0; rfl
              have hcb : caddr.toNat + 8 ≤ 0x38800000 := (parCacheAddr_bounds e).2.1
              have heff4 : effectiveAddr caddr 4 = some (caddr + 4) := by
                rw [← u32_add4_comm]; exact eff_add_four (by omega)
              have hpreC1 := eval_loop_load_c0 env locs2 gls1 mem caddr ce e
                (by simp only [locs2, locsTag, locsEoff, locs1, setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte])
                (by simp only [locs2, setAt, beq_self_eq_true, ↓reduceIte])
                hldC0
              obtain ⟨f5, _, h5⟩ := byteEvalInstrs_det_prefix hpreC1 h4
              cases hldC4 : mem.load32 (caddr + 4) with
              | none =>
                exact False.elim (byteEvalInstrs_load32_none_absurd heff4 hldC4 h5)
              | some cm =>
                have hcmEq : cm = mem.read32 (caddr + 4) := by unfold ByteMem.load32 at hldC4; split at hldC4 <;> cases hldC4; rfl
                have hpreHit := eval_loop_load_c4 env locs2 gls1 mem caddr ce e cm maxDecl
                  (by simp only [locs2, locsTag, locsEoff, locs1, setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hlocMax])
                  heff4 hldC4
                obtain ⟨f6, _, h6⟩ := byteEvalInstrs_det_prefix hpreHit h5
                rcases byteEvalInstrs_ifEmpty_elim h6 with ⟨hhit, f7, _, hbrHit⟩ | ⟨_, f7, _, hmiss⟩
                · -- Cache hit! `ce == e` and `cm ≤ maxDecl` -> `br 1` exits `if` as `.br 0` (`$lp`)!
                  have hboth : ce = e ∧ cm ≤ maxDecl := by
                    cases h1b : (ce == e) <;> cases h2b : decide (cm ≤ maxDecl) <;> simp [h1b, h2b, boolToU32] at hhit
                    exact ⟨beq_iff_eq.mp h1b, of_decide_eq_true h2b⟩
                  have heCov : S e ∨ AllDeclsLt E maxDecl e := by
                    rcases hinv.cache_inv e (hceEq.symm.trans hboth.1) he0 with hall | ⟨_, hSe⟩
                    · exact Or.inr (AllDeclsLt.mono (hcmEq ▸ hboth.2) hall)
                    · exact Or.inl hSe
                  rcases hbrHit with ⟨_, hb | hb, _⟩ | ⟨rfl, hb⟩ | ⟨d, rfl, hb⟩
                  · obtain ⟨hc, _⟩ := byteEvalInstrs_br_elim hb; cases hc
                  · obtain ⟨hc, _⟩ := byteEvalInstrs_br_elim hb; cases hc
                  · obtain ⟨hc, _⟩ := byteEvalInstrs_br_elim hb; cases hc
                  · obtain ⟨hc, rfl⟩ := byteEvalInstrs_br_elim hb; cases hc
                    right; left; refine ⟨rfl, S, ?_⟩
                    refine {
                      spBase_ge := hspBaseGe
                      spBase_al := hspBaseAl
                      spBase_le := by simp [gls1, setAt]; omega
                      sp_le_lim := by simp [gls1, setAt]; omega
                      sp_align := by simp [gls1, setAt]; omega
                      loc_max := by simp [locs2, locsTag, locsEoff, locs1, setAt, hlocMax]
                      loc_spBase := by simp [locs2, locsTag, locsEoff, locs1, setAt, hlocSp]
                      loc_nat_d := by simp [locs2, locsTag, locsEoff, locs1, setAt]; exact hinv.loc_nat_d
                      loc_str_d := by simp [locs2, locsTag, locsEoff, locs1, setAt]; exact hinv.loc_str_d
                      stk_empty := rfl
                      expr_mem := hinv.expr_mem
                      seg0_closed := hinv.seg0_closed
                      stk_seg0 := by simpa [gls1, setAt] using hstkSeg0Pop
                      cache_inv := hinv.cache_inv
                      root_cov := by
                        rcases hinv.root_cov with rfl | hst | hS | hall
                        · exact Or.inl rfl
                        · rcases onStack_pop hspBaseGe hltSp hspAl hst with hst1 | hre
                          · exact Or.inr (Or.inl (by simpa [gls1, setAt] using hst1))
                          · rw [hre, ← heEq]; rcases heCov with hSe | hallE
                            · exact Or.inr (Or.inr (Or.inl hSe))
                            · exact Or.inr (Or.inr (Or.inr hallE))
                        · exact Or.inr (Or.inr (Or.inl hS))
                        · exact Or.inr (Or.inr (Or.inr hall))
                      s_node := hinv.s_node
                      s_closed := by
                        intro x y hSx hxy
                        rcases hinv.s_closed x y hSx hxy with rfl | hst | hSy | hall
                        · exact Or.inl rfl
                        · rcases onStack_pop hspBaseGe hltSp hspAl hst with hst1 | hye
                          · exact Or.inr (Or.inl (by simpa [gls1, setAt] using hst1))
                          · rw [hye, ← heEq]; rcases heCov with hSe | hallE
                            · exact Or.inr (Or.inr (Or.inl hSe))
                            · exact Or.inr (Or.inr (Or.inr hallE))
                        · exact Or.inr (Or.inr (Or.inl hSy))
                        · exact Or.inr (Or.inr (Or.inr hall))
                    }
                · -- Cache miss! Delegate to `par_loop_cache_miss`
                  exact par_loop_cache_miss (locs2 := locs2) H hinv hltSp hsp4 heEq he0 heSeg0
                    (by simp only [locs2, locsTag, locsEoff, locs1, setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hlocMax])
                    (by simp only [locs2, locsTag, locsEoff, locs1, setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hlocSp])
                    (by simp only [locs2, locsTag, locsEoff, locs1, setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte])
                    (by simp only [locs2, locsTag, locsEoff, setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, eoff])
                    (by simp only [locs2, setAt, beq_self_eq_true, ↓reduceIte, caddr])
                    (by simp only [locs2, locsTag, setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, htagEq])
                    (by simp only [locs2, locsTag, locsEoff, locs1, setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; exact hinv.loc_nat_d)
                    (by simp only [locs2, locsTag, locsEoff, locs1, setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; exact hinv.loc_str_d)
                    hmiss


end Proofs.ParAcyclicity
