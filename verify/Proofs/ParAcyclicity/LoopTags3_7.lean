import Proofs.ParAcyclicity.LoopTags8_11

namespace Proofs.ParAcyclicity

open Wasm Kernel Generated Generated.Deep Proofs.LevelOrder

theorem par_loop_tags_3_7 {env : ModuleEnv} {E : ExprGraph} (H : ParEnv env E)
    {root maxDecl spBase e : UInt32} {S : UInt32 → Prop}
    {locs gls locs3 : Nat → UInt32} {mem mem2 : ByteMem} {f : Nat} {ctrl : Control} {st' : ByteState}
    (hinv : ParLoopInv E root maxDecl spBase S { locals := locs, globals := gls, mem := mem, stack := [] })
    (hltSp : spBase.toNat < (gls Deep.GlobalId.g_sp_b).toNat)
    (hsp4 : (gls Deep.GlobalId.g_sp_b - 4).toNat = (gls Deep.GlobalId.g_sp_b).toNat - 4)
    (hl1 : locs3 1 = maxDecl) (hl2 : locs3 2 = spBase)
    (hl3 : locs3 3 = e) (hl4 : locs3 4 = e <<< (5 &&& 31)) (hl6 : locs3 6 = E.tag e)
    (hl9 : locs3 9 ≠ 0xFFFFFFFF → locs3 9 = E.envFind E.natName)
    (hl10 : locs3 10 ≠ 0xFFFFFFFF → locs3 10 = E.envFind E.strName)
    (he0 : e ≠ 0) (heSeg0 : e.toNat < 0x015FFFF0)
    (hexpr2 : MemMatchesExprGraph E mem2)
    (hstkSeg0 : ∀ y, OnStack spBase (gls Deep.GlobalId.g_sp_b - 4) mem2 y → y.toNat < 0x015FFFF0)
    (hcache2 : CacheInv E maxDecl (fun z => S z ∨ z = e) mem2)
    (hpop2 : ∀ y, OnStack spBase (gls Deep.GlobalId.g_sp_b) mem y →
        OnStack spBase (gls Deep.GlobalId.g_sp_b - 4) mem2 y ∨ y = e)
    (h10 : byteEvalInstrs env f parLoopTagsAll
      { locals := locs3, globals := setAt gls Deep.GlobalId.g_sp_b (gls Deep.GlobalId.g_sp_b - 4),
        mem := mem2, stack := [] } = .ok ctrl st') :
    (ctrl = .br 1 ∧ AllDeclsLt E maxDecl root ∧ CacheValid E st'.mem ∧
      st'.locals 2 = spBase ∧ st'.stack = []) ∨
    (ctrl = .br 0 ∧ ∃ S', ParLoopInv E root maxDecl spBase S' st') ∨
    ctrl = .br 2 := by
  have hspBaseLe := hinv.spBase_le; have hspLim := hinv.sp_le_lim
  have hspAl := hinv.sp_align; have hspBaseGe := hinv.spBase_ge; have hspBaseAl := hinv.spBase_al
  dsimp only at hspBaseLe hspLim hspAl
  let sp := gls Deep.GlobalId.g_sp_b
  have hspEqG : sp = gls Deep.GlobalId.g_sp_b := rfl
  rw [← hspEqG] at hspBaseLe hspLim hspAl hltSp hsp4 hpop2 hstkSeg0 h10
  let gls1 := setAt gls Deep.GlobalId.g_sp_b (sp - 4)
  let tag := E.tag e
  have heff4 : effectiveAddr (locs3 4) 0x06800004 = some ((0x06800004 : UInt32) + locs3 4) := by
    rw [hl4]; exact eff_exprSeg0 heSeg0 (by decide) (by decide)
  have heff8 : effectiveAddr (locs3 4) 0x06800008 = some ((0x06800008 : UInt32) + locs3 4) := by
    rw [hl4]; exact eff_exprSeg0 heSeg0 (by decide) (by decide)
  have heffC : effectiveAddr (locs3 4) 0x0680000C = some ((0x0680000C : UInt32) + locs3 4) := by
    rw [hl4]; exact eff_exprSeg0 heSeg0 (by decide) (by decide)
  have heff10 : effectiveAddr (locs3 4) 0x06800010 = some ((0x06800010 : UInt32) + locs3 4) := by
    rw [hl4]; exact eff_exprSeg0 heSeg0 (by decide) (by decide)
  change byteEvalInstrs env f
    ((((((((parLoopTagApp ++ parLoopTagConst) ++ parLoopTagLamForall) ++ parLoopTagLet) ++
      parLoopTagLitNat) ++ parLoopTagLitStr) ++ parLoopTagProj) ++ parLoopTagMData) ++ [.br 0])
    { locals := locs3, globals := gls1, mem := mem2, stack := [] } = .ok ctrl st' at h10
  -- 1. Tag 4: App (a = fn, b = arg)
  have hpreT4 : byteEvalInstrs env 10 [.localGet 6, .i32Const 4, .i32Eq]
      { locals := locs3, globals := gls1, mem := mem2, stack := [] } =
      .ok .normal { locals := locs3, globals := gls1, mem := mem2, stack := [boolToU32 (tag == 4)] } := by
    simp [byteEvalInstrs, byteEvalInstr, hl6, tag]
  obtain ⟨f11, _, h11⟩ := byteEvalInstrs_det_prefix hpreT4 h10
  rcases byteEvalInstrs_ifEmpty_elim h11 with ⟨ht4, f12, _, hthen4⟩ | ⟨hnt4, f12, _, helse4⟩
  · have htag4 : E.tag e = 4 := beq_iff_eq.mp (by cases hb : (tag == 4) <;> simp [hb, boolToU32] at ht4; rfl)
    have hbody4 : ∀ {cb stb},
        byteEvalInstrs env f12 [
          .localGet 4, .i32Load 2 0x06800008, .call Deep.FuncId.chk_spb_push, .i32Eqz,
          .ifElse .empty [.br 4] [],
          .localGet 4, .i32Load 2 0x06800004, .call Deep.FuncId.chk_spb_push, .i32Eqz,
          .ifElse .empty [.br 4] [], .br 1
        ] { locals := locs3, globals := gls1, mem := mem2, stack := [] } = .ok cb stb →
        cb = .br 3 ∨ (cb = .br 1 ∧ ParLoopInv E root maxDecl spBase (fun z => S z ∨ z = e) stb) := by
      intro cb stb hb
      rcases parPushChildLoad_elim H (childVal := E.b e) heff8 (by dsimp only; rw [hl4]; exact (hexpr2 e heSeg0).2.2.1) rfl hb with
        rfl | ⟨fa1, memA, _, hltA, hstA, ha1⟩
      · exact Or.inl rfl
      · have hglA : gls1 Deep.GlobalId.g_sp_b = sp - 4 := by simp [gls1, setAt]
        dsimp only at hltA hstA; rw [hglA] at hltA hstA
        have hexprA := memMatchesExprGraph_of_store_spb (by omega) hltA hstA hexpr2
        rcases parPushChildLoad_elim H (childVal := E.a e) heff4 (by dsimp only; rw [hl4]; exact (hexprA e heSeg0).2.1) rfl ha1 with
          rfl | ⟨fa2, memB, _, hltB, hstB, hbr1⟩
        · exact Or.inl rfl
        · obtain ⟨rfl, rfl⟩ := byteEvalInstrs_br_elim hbr1
          right; refine ⟨rfl, ?_⟩
          have hle1 : spBase.toNat ≤ (sp - 4).toNat := by omega
          have hsp1_4 : ((sp - 4) + 4).toNat = (sp - 4).toNat + 4 := by
            rw [UInt32.toNat_add]; have h4 : (4 : UInt32).toNat = 4 := rfl
            rw [h4, Nat.mod_eq_of_lt (by omega)]
          simp only [gls1, setAt, beq_self_eq_true, ↓reduceIte] at hltB hstB
          have hsp2_4 : (((sp - 4) + 4) + 4).toNat = ((sp - 4) + 4).toNat + 4 := by
            rw [UInt32.toNat_add]; have h4 : (4 : UInt32).toNat = 4 := rfl
            rw [h4, Nat.mod_eq_of_lt (by omega)]
          have hcacheA : CacheInv E maxDecl (fun z => S z ∨ z = e) memA :=
            cacheInv_of_store_spb (by omega) hltA hstA hcache2
          have hcacheB : CacheInv E maxDecl (fun z => S z ∨ z = e) memB :=
            cacheInv_of_store_spb (by omega) hltB hstB hcacheA
          have hexprB := memMatchesExprGraph_of_store_spb (by omega) hltB hstB hexprA
          have hstkA := onStack_push_seg0 hle1 hltA (by omega) hstA hstkSeg0
            (hinv.seg0_closed e (E.b e) heSeg0 ⟨he0, Or.inl ⟨htag4, Or.inr rfl⟩⟩)
          have hstkB := onStack_push_seg0 (by omega) hltB (by omega) hstB hstkA
            (hinv.seg0_closed e (E.a e) heSeg0 ⟨he0, Or.inl ⟨htag4, Or.inl rfl⟩⟩)
          exact mk_next_inv hinv
            (fun y hy => by
              rcases hpop2 y hy with hy1 | rfl
              · left; simp only [gls1, setAt, beq_self_eq_true, ↓reduceIte]
                exact onStack_push_old (by omega) hltB (by omega) hstB (onStack_push_old hle1 hltA (by omega) hstA hy1)
              · exact Or.inr rfl)
            (by simp [gls1, setAt]; omega) (by simp [gls1, setAt]; omega)
            (by simp [gls1, setAt]; omega)
            hl1 hl2 hl9 hl10 rfl hexprB
            (by simp only [gls1, setAt, beq_self_eq_true, ↓reduceIte]; exact hstkB)
            hcacheB
            ⟨(fun ht => by rw [htag4] at ht; cases ht), (fun ht => by rw [htag4] at ht; cases ht),
             (fun ht => by rw [htag4] at ht; cases ht), (fun ht => by rw [htag4] at ht; cases ht)⟩
            (fun y hxy => by
              simp only [gls1, setAt, beq_self_eq_true, ↓reduceIte]
              rcases hxy with ⟨_, ⟨_, rfl | rfl⟩ | ⟨h56, _⟩ | ⟨h7, _⟩ | ⟨h10, _⟩ | ⟨h11, _⟩⟩
              · exact onStack_push_new (by omega) hltB (by omega) hstB
              · exact onStack_push_old (by omega) hltB (by omega) hstB (onStack_push_new hle1 hltA (by omega) hstA)
              · rcases h56 with h | h <;> rw [htag4] at h <;> cases h
              · rw [htag4] at h7; cases h7
              · rw [htag4] at h10; cases h10
              · rw [htag4] at h11; cases h11)
    rcases hthen4 with ⟨_, hb | hb, _⟩ | ⟨rfl, hb⟩ | ⟨d, rfl, hb⟩
    · rcases hbody4 hb with hc | ⟨hc, _⟩ <;> cases hc
    · rcases hbody4 hb with hc | ⟨hc, _⟩ <;> cases hc
    · rcases hbody4 hb with hc | ⟨hc, _⟩ <;> cases hc
    · rcases hbody4 hb with hc | ⟨hc, hinv'⟩
      · cases hc; exact Or.inr (Or.inr rfl)
      · cases hc; exact Or.inr (Or.inl ⟨rfl, _, hinv'⟩)
  · -- 2. Not tag 4 -> Tag 3: Const (a = name)
    have hnt4' : E.tag e ≠ 4 := beq_eq_false_iff_ne.mp (by cases hb : (tag == 4) <;> simp [hb, boolToU32] at hnt4; rfl)
    have hpreT3 : byteEvalInstrs env 10 [.localGet 6, .i32Const 3, .i32Eq]
        { locals := locs3, globals := gls1, mem := mem2, stack := [] } =
        .ok .normal { locals := locs3, globals := gls1, mem := mem2, stack := [boolToU32 (tag == 3)] } := by
      simp [byteEvalInstrs, byteEvalInstr, hl6, tag]
    obtain ⟨f13, _, h13⟩ := byteEvalInstrs_det_prefix hpreT3 helse4
    rcases byteEvalInstrs_ifEmpty_elim h13 with ⟨ht3, f14, _, hthen3⟩ | ⟨hnt3, f14, _, helse3⟩
    · have htag3 : E.tag e = 3 := beq_iff_eq.mp (by cases hb : (tag == 3) <;> simp [hb, boolToU32] at ht3; rfl)
      have hbody3 : ∀ {cb stb},
          byteEvalInstrs env f14 [
            .localGet 4, .i32Load 2 0x06800004, .localSet 7,
            .localGet 7, .call Deep.FuncId.env_find, .localSet 8,
            .localGet 8, .i32Eqz, .localGet 8, .localGet 1, .i32GeU, .i32Or,
            .ifElse .empty [.i32Const 2, .localGet 7, .localGet 1, .call Generated.FuncId.set_error, .br 4] [],
            .br 1
          ] { locals := locs3, globals := gls1, mem := mem2, stack := [] } = .ok cb stb →
          cb = .br 3 ∨ (cb = .br 1 ∧ 0 < (E.envFind (E.a e)).toNat ∧ (E.envFind (E.a e)).toNat < maxDecl.toNat ∧
            stb.globals = gls1 ∧ stb.mem = mem2 ∧ stb.stack = [] ∧
            stb.locals 1 = maxDecl ∧ stb.locals 2 = spBase ∧
            (stb.locals 9 ≠ 0xFFFFFFFF → stb.locals 9 = E.envFind E.natName) ∧
            (stb.locals 10 ≠ 0xFFFFFFFF → stb.locals 10 = E.envFind E.strName)) := by
        intro cb stb hb
        have hs0 : ∀ f, byteEvalInstr env (f + 1) (.localGet 4) { locals := locs3, globals := gls1, mem := mem2, stack := [] } =
            .ok .normal { locals := locs3, globals := gls1, mem := mem2, stack := [locs3 4] } := fun _ => rfl
        obtain ⟨fa1, _, ha1⟩ := byteEvalInstrs_step hs0 hb
        cases hldA : mem2.load32 ((0x06800004 : UInt32) + locs3 4) with
        | none =>
          exact False.elim (byteEvalInstrs_load32_none_absurd heff4 hldA ha1)
        | some nm =>
          have hnm : nm = E.a e := by
            unfold ByteMem.load32 at hldA; split at hldA <;> cases hldA
            rw [hl4]; exact (hexpr2 e heSeg0).2.1
          subst hnm
          have hsLd : ∀ f, byteEvalInstr env (f + 1) (.i32Load 2 0x06800004)
              { locals := locs3, globals := gls1, mem := mem2, stack := [locs3 4] } =
              .ok .normal { locals := locs3, globals := gls1, mem := mem2, stack := [E.a e] } := by
            intro _; simp [byteEvalInstr, heff4, hldA]
          obtain ⟨fa2, _, ha2⟩ := byteEvalInstrs_step hsLd ha1
          let locs4 := setAt locs3 7 (E.a e)
          have hpreF : byteEvalInstrs env 10 [.localSet 7, .localGet 7]
              { locals := locs3, globals := gls1, mem := mem2, stack := [E.a e] } =
              .ok .normal { locals := locs4, globals := gls1, mem := mem2, stack := [E.a e] } := by
            simp [byteEvalInstrs, byteEvalInstr, locs4, setAt]
          obtain ⟨fa3, _, ha3⟩ := byteEvalInstrs_det_prefix hpreF ha2
          obtain ⟨fa4, stD, _, hcD, ha4⟩ := byteEvalInstrs_call_cons_elim ha3
          obtain ⟨_, rfl⟩ := H.h_env_find fa4 locs4 gls1 mem2 (E.a e) [] .normal stD hcD
          let locs5 := setAt locs4 8 (E.envFind (E.a e))
          have hs8 : ∀ f, byteEvalInstr env (f + 1) (.localSet 8)
              { locals := locs4, globals := gls1, mem := mem2, stack := [E.envFind (E.a e)] } =
              .ok .normal { locals := locs5, globals := gls1, mem := mem2, stack := [] } := fun _ => rfl
          obtain ⟨fa5, _, ha5⟩ := byteEvalInstrs_step hs8 ha4
          rcases parCheckDeclLt_elim (dIdx := 8) (errIdx := 7) rfl ha5 with rfl | ⟨hpos, hlt, fa6, _, hbr1⟩
          · exact Or.inl rfl
          · obtain ⟨rfl, rfl⟩ := byteEvalInstrs_br_elim hbr1
            have hl8 : locs5 8 = E.envFind (E.a e) := by simp [locs5, setAt]
            have hl1' : locs5 1 = maxDecl := by simp [locs5, locs4, setAt, hl1]
            dsimp only at hpos hlt; rw [hl8] at hpos hlt; rw [hl1'] at hlt
            exact Or.inr ⟨rfl, hpos, hlt, rfl, rfl, rfl, hl1',
              by simp [locs5, locs4, setAt, hl2],
              by simp [locs5, locs4, setAt]; exact hl9,
              by simp [locs5, locs4, setAt]; exact hl10⟩
      rcases hthen3 with ⟨_, hb | hb, _⟩ | ⟨rfl, hb⟩ | ⟨d, rfl, hb⟩
      · rcases hbody3 hb with hc | ⟨hc, _⟩ <;> cases hc
      · rcases hbody3 hb with hc | ⟨hc, _⟩ <;> cases hc
      · rcases hbody3 hb with hc | ⟨hc, _⟩ <;> cases hc
      · rcases hbody3 hb with hc | ⟨hc, hpos, hlt, hgl, hmem, hstk, hl1', hl2', hl9', hl10'⟩
        · cases hc; exact Or.inr (Or.inr rfl)
        · cases hc; right; left; refine ⟨rfl, fun z => S z ∨ z = e, ?_⟩
          exact mk_next_inv hinv
            (by rw [hgl, hmem]; simp only [gls1, setAt, beq_self_eq_true, ↓reduceIte]; exact hpop2)
            (by rw [hgl]; simp [gls1, setAt]; omega) (by rw [hgl]; simp [gls1, setAt]; omega)
            (by rw [hgl]; simp [gls1, setAt]; omega)
            hl1' hl2' hl9' hl10' hstk
            (by rw [hmem]; exact hexpr2)
            (by rw [hgl, hmem]; simpa [gls1, setAt] using hstkSeg0)
            (by rw [hmem]; exact hcache2)
            ⟨fun _ => ⟨hpos, hlt⟩, (fun ht => by rw [htag3] at ht; cases ht), (fun ht => by rw [htag3] at ht; cases ht), (fun ht => by rw [htag3] at ht; cases ht)⟩
            (fun y hxy => by unfold ExprChild at hxy; simp [htag3] at hxy)
    · -- 3. Not tag 3 -> Tags 5/6: Lam/ForallE (b = dom, c = body)
      have hnt3' : E.tag e ≠ 3 := beq_eq_false_iff_ne.mp (by cases hb : (tag == 3) <;> simp [hb, boolToU32] at hnt3; rfl)
      have hpreT56 : byteEvalInstrs env 12 [.localGet 6, .i32Const 5, .i32Eq, .localGet 6, .i32Const 6, .i32Eq, .i32Or]
          { locals := locs3, globals := gls1, mem := mem2, stack := [] } =
          .ok .normal { locals := locs3, globals := gls1, mem := mem2,
                        stack := [boolToU32 (tag == 5) ||| boolToU32 (tag == 6)] } := by
        simp [byteEvalInstrs, byteEvalInstr, hl6, tag]
      obtain ⟨f15, _, h15⟩ := byteEvalInstrs_det_prefix hpreT56 helse3
      rcases byteEvalInstrs_ifEmpty_elim h15 with ⟨ht56, f16, _, hthen56⟩ | ⟨hnt56, f16, _, helse56⟩
      · have htag56 : E.tag e = 5 ∨ E.tag e = 6 := by
          cases h5 : (tag == 5) <;> cases h6 : (tag == 6) <;> simp [h5, h6, boolToU32] at ht56
          · exact Or.inr (beq_iff_eq.mp h6)
          · exact Or.inl (beq_iff_eq.mp h5)
          · exact Or.inl (beq_iff_eq.mp h5)
        have hbody56 : ∀ {cb stb},
            byteEvalInstrs env f16 [
              .localGet 4, .i32Load 2 0x0680000C, .call Deep.FuncId.chk_spb_push, .i32Eqz,
              .ifElse .empty [.br 4] [],
              .localGet 4, .i32Load 2 0x06800008, .call Deep.FuncId.chk_spb_push, .i32Eqz,
              .ifElse .empty [.br 4] [], .br 1
            ] { locals := locs3, globals := gls1, mem := mem2, stack := [] } = .ok cb stb →
            cb = .br 3 ∨ (cb = .br 1 ∧ ParLoopInv E root maxDecl spBase (fun z => S z ∨ z = e) stb) := by
          intro cb stb hb
          rcases parPushChildLoad_elim H (childVal := E.c e) heffC (by dsimp only; rw [hl4]; exact (hexpr2 e heSeg0).2.2.2.1) rfl hb with
            rfl | ⟨fa1, memA, _, hltA, hstA, ha1⟩
          · exact Or.inl rfl
          · have hglA : gls1 Deep.GlobalId.g_sp_b = sp - 4 := by simp [gls1, setAt]
            dsimp only at hltA hstA; rw [hglA] at hltA hstA
            have hexprA := memMatchesExprGraph_of_store_spb (by omega) hltA hstA hexpr2
            rcases parPushChildLoad_elim H (childVal := E.b e) heff8 (by dsimp only; rw [hl4]; exact (hexprA e heSeg0).2.2.1) rfl ha1 with
              rfl | ⟨fa2, memB, _, hltB, hstB, hbr1⟩
            · exact Or.inl rfl
            · obtain ⟨rfl, rfl⟩ := byteEvalInstrs_br_elim hbr1
              right; refine ⟨rfl, ?_⟩
              have hle1 : spBase.toNat ≤ (sp - 4).toNat := by omega
              have hsp1_4 : ((sp - 4) + 4).toNat = (sp - 4).toNat + 4 := by
                rw [UInt32.toNat_add]; have h4 : (4 : UInt32).toNat = 4 := rfl
                rw [h4, Nat.mod_eq_of_lt (by omega)]
              simp only [gls1, setAt, beq_self_eq_true, ↓reduceIte] at hltB hstB
              have hsp2_4 : (((sp - 4) + 4) + 4).toNat = ((sp - 4) + 4).toNat + 4 := by
                rw [UInt32.toNat_add]; have h4 : (4 : UInt32).toNat = 4 := rfl
                rw [h4, Nat.mod_eq_of_lt (by omega)]
              have hcacheA := cacheInv_of_store_spb (by omega) hltA hstA hcache2
              have hcacheB := cacheInv_of_store_spb (by omega) hltB hstB hcacheA
              have hexprB := memMatchesExprGraph_of_store_spb (by omega) hltB hstB hexprA
              have hstkA := onStack_push_seg0 hle1 hltA (by omega) hstA hstkSeg0
                (hinv.seg0_closed e (E.c e) heSeg0 ⟨he0, Or.inr (Or.inl ⟨htag56, Or.inr rfl⟩)⟩)
              have hstkB := onStack_push_seg0 (by omega) hltB (by omega) hstB hstkA
                (hinv.seg0_closed e (E.b e) heSeg0 ⟨he0, Or.inr (Or.inl ⟨htag56, Or.inl rfl⟩)⟩)
              exact mk_next_inv hinv
                (fun y hy => by
                  rcases hpop2 y hy with hy1 | rfl
                  · left; simp only [gls1, setAt, beq_self_eq_true, ↓reduceIte]
                    exact onStack_push_old (by omega) hltB (by omega) hstB (onStack_push_old hle1 hltA (by omega) hstA hy1)
                  · exact Or.inr rfl)
                (by simp [gls1, setAt]; omega) (by simp [gls1, setAt]; omega)
                (by simp [gls1, setAt]; omega)
                hl1 hl2 hl9 hl10 rfl hexprB
                (by simp only [gls1, setAt, beq_self_eq_true, ↓reduceIte]; exact hstkB)
                hcacheB
                ⟨(fun ht => by rcases htag56 with h | h <;> rw [h] at ht <;> cases ht),
                 (fun ht => by rcases htag56 with h | h <;> rw [h] at ht <;> cases ht),
                 (fun ht => by rcases htag56 with h | h <;> rw [h] at ht <;> cases ht),
                 (fun ht => by rcases htag56 with h | h <;> rw [h] at ht <;> cases ht)⟩
                (fun y hxy => by
                  simp only [gls1, setAt, beq_self_eq_true, ↓reduceIte]
                  rcases hxy with ⟨_, ⟨h4, _⟩ | ⟨_, rfl | rfl⟩ | ⟨h7, _⟩ | ⟨h10, _⟩ | ⟨h11, _⟩⟩
                  · rcases htag56 with h | h <;> rw [h] at h4 <;> cases h4
                  · exact onStack_push_new (by omega) hltB (by omega) hstB
                  · exact onStack_push_old (by omega) hltB (by omega) hstB (onStack_push_new hle1 hltA (by omega) hstA)
                  · rcases htag56 with h | h <;> rw [h] at h7 <;> cases h7
                  · rcases htag56 with h | h <;> rw [h] at h10 <;> cases h10
                  · rcases htag56 with h | h <;> rw [h] at h11 <;> cases h11)
        rcases hthen56 with ⟨_, hb | hb, _⟩ | ⟨rfl, hb⟩ | ⟨d, rfl, hb⟩
        · rcases hbody56 hb with hc | ⟨hc, _⟩ <;> cases hc
        · rcases hbody56 hb with hc | ⟨hc, _⟩ <;> cases hc
        · rcases hbody56 hb with hc | ⟨hc, _⟩ <;> cases hc
        · rcases hbody56 hb with hc | ⟨hc, hinv'⟩
          · cases hc; exact Or.inr (Or.inr rfl)
          · cases hc; exact Or.inr (Or.inl ⟨rfl, _, hinv'⟩)
      · -- 4. Not 5/6 -> Tag 7: LetE (b = ty, c = val, d = body)
        have hnt56' : E.tag e ≠ 5 ∧ E.tag e ≠ 6 := by
          cases h5 : (tag == 5) <;> cases h6 : (tag == 6) <;> simp [h5, h6, boolToU32] at hnt56
          exact ⟨beq_eq_false_iff_ne.mp h5, beq_eq_false_iff_ne.mp h6⟩
        have hpreT7 : byteEvalInstrs env 10 [.localGet 6, .i32Const 7, .i32Eq]
            { locals := locs3, globals := gls1, mem := mem2, stack := [] } =
            .ok .normal { locals := locs3, globals := gls1, mem := mem2, stack := [boolToU32 (tag == 7)] } := by
          simp [byteEvalInstrs, byteEvalInstr, hl6, tag]
        obtain ⟨f17, _, h17⟩ := byteEvalInstrs_det_prefix hpreT7 helse56
        rcases byteEvalInstrs_ifEmpty_elim h17 with ⟨ht7, f18, _, hthen7⟩ | ⟨hnt7, f18, _, helse7⟩
        · have htag7 : E.tag e = 7 := beq_iff_eq.mp (by cases hb : (tag == 7) <;> simp [hb, boolToU32] at ht7; rfl)
          have hbody7 : ∀ {cb stb},
              byteEvalInstrs env f18 [
                .localGet 4, .i32Load 2 0x06800010, .call Deep.FuncId.chk_spb_push, .i32Eqz,
                .ifElse .empty [.br 4] [],
                .localGet 4, .i32Load 2 0x0680000C, .call Deep.FuncId.chk_spb_push, .i32Eqz,
                .ifElse .empty [.br 4] [],
                .localGet 4, .i32Load 2 0x06800008, .call Deep.FuncId.chk_spb_push, .i32Eqz,
                .ifElse .empty [.br 4] [], .br 1
              ] { locals := locs3, globals := gls1, mem := mem2, stack := [] } = .ok cb stb →
              cb = .br 3 ∨ (cb = .br 1 ∧ ParLoopInv E root maxDecl spBase (fun z => S z ∨ z = e) stb) := by
            intro cb stb hb
            rcases parPushChildLoad_elim H (childVal := E.d e) heff10 (by dsimp only; rw [hl4]; exact (hexpr2 e heSeg0).2.2.2.2) rfl hb with
              rfl | ⟨fa1, memA, _, hltA, hstA, ha1⟩
            · exact Or.inl rfl
            · have hglA : gls1 Deep.GlobalId.g_sp_b = sp - 4 := by simp [gls1, setAt]
              dsimp only at hltA hstA; rw [hglA] at hltA hstA
              have hexprA := memMatchesExprGraph_of_store_spb (by omega) hltA hstA hexpr2
              rcases parPushChildLoad_elim H (childVal := E.c e) heffC (by dsimp only; rw [hl4]; exact (hexprA e heSeg0).2.2.2.1) rfl ha1 with
                rfl | ⟨fa2, memB, _, hltB, hstB, ha2⟩
              · exact Or.inl rfl
              · have hsp1_4 : ((sp - 4) + 4).toNat = (sp - 4).toNat + 4 := by
                  rw [UInt32.toNat_add]; have h4 : (4 : UInt32).toNat = 4 := rfl
                  rw [h4, Nat.mod_eq_of_lt (by omega)]
                simp only [gls1, setAt, beq_self_eq_true, ↓reduceIte] at hltB hstB
                have hexprB := memMatchesExprGraph_of_store_spb (by omega) hltB hstB hexprA
                rcases parPushChildLoad_elim H (childVal := E.b e) heff8 (by dsimp only; rw [hl4]; exact (hexprB e heSeg0).2.2.1) rfl ha2 with
                  rfl | ⟨fa3, memC, _, hltC, hstC, hbr1⟩
                · exact Or.inl rfl
                · obtain ⟨rfl, rfl⟩ := byteEvalInstrs_br_elim hbr1
                  right; refine ⟨rfl, ?_⟩
                  have hle1 : spBase.toNat ≤ (sp - 4).toNat := by omega
                  have hsp2_4 : (((sp - 4) + 4) + 4).toNat = ((sp - 4) + 4).toNat + 4 := by
                    rw [UInt32.toNat_add]; have h4 : (4 : UInt32).toNat = 4 := rfl
                    rw [h4, Nat.mod_eq_of_lt (by omega)]
                  simp only [gls1, setAt, beq_self_eq_true, ↓reduceIte] at hltC hstC
                  have hsp3_4 : ((((sp - 4) + 4) + 4) + 4).toNat = (((sp - 4) + 4) + 4).toNat + 4 := by
                    rw [UInt32.toNat_add]; have h4 : (4 : UInt32).toNat = 4 := rfl
                    rw [h4, Nat.mod_eq_of_lt (by omega)]
                  have hcacheA := cacheInv_of_store_spb (by omega) hltA hstA hcache2
                  have hcacheB := cacheInv_of_store_spb (by omega) hltB hstB hcacheA
                  have hcacheC := cacheInv_of_store_spb (by omega) hltC hstC hcacheB
                  have hexprC := memMatchesExprGraph_of_store_spb (by omega) hltC hstC hexprB
                  have hstkA := onStack_push_seg0 hle1 hltA (by omega) hstA hstkSeg0
                    (hinv.seg0_closed e (E.d e) heSeg0 ⟨he0, Or.inr (Or.inr (Or.inl ⟨htag7, Or.inr (Or.inr rfl)⟩))⟩)
                  have hstkB := onStack_push_seg0 (by omega) hltB (by omega) hstB hstkA
                    (hinv.seg0_closed e (E.c e) heSeg0 ⟨he0, Or.inr (Or.inr (Or.inl ⟨htag7, Or.inr (Or.inl rfl)⟩))⟩)
                  have hstkC := onStack_push_seg0 (by omega) hltC (by omega) hstC hstkB
                    (hinv.seg0_closed e (E.b e) heSeg0 ⟨he0, Or.inr (Or.inr (Or.inl ⟨htag7, Or.inl rfl⟩))⟩)
                  exact mk_next_inv hinv
                    (fun y hy => by
                      rcases hpop2 y hy with hy1 | rfl
                      · left; simp only [gls1, setAt, beq_self_eq_true, ↓reduceIte]
                        exact onStack_push_old (by omega) hltC (by omega) hstC
                          (onStack_push_old (by omega) hltB (by omega) hstB (onStack_push_old hle1 hltA (by omega) hstA hy1))
                      · exact Or.inr rfl)
                    (by simp [gls1, setAt]; omega) (by simp [gls1, setAt]; omega)
                    (by simp [gls1, setAt]; omega)
                    hl1 hl2 hl9 hl10 rfl hexprC
                    (by simp only [gls1, setAt, beq_self_eq_true, ↓reduceIte]; exact hstkC)
                    hcacheC
                    ⟨(fun ht => by rw [htag7] at ht; cases ht), (fun ht => by rw [htag7] at ht; cases ht),
                     (fun ht => by rw [htag7] at ht; cases ht), (fun ht => by rw [htag7] at ht; cases ht)⟩
                    (fun y hxy => by
                      simp only [gls1, setAt, beq_self_eq_true, ↓reduceIte]
                      rcases hxy with ⟨_, ⟨h4, _⟩ | ⟨h56, _⟩ | ⟨_, rfl | rfl | rfl⟩ | ⟨h10, _⟩ | ⟨h11, _⟩⟩
                      · rw [htag7] at h4; cases h4
                      · rcases h56 with h | h <;> rw [htag7] at h <;> cases h
                      · exact onStack_push_new (by omega) hltC (by omega) hstC
                      · exact onStack_push_old (by omega) hltC (by omega) hstC (onStack_push_new (by omega) hltB (by omega) hstB)
                      · exact onStack_push_old (by omega) hltC (by omega) hstC
                          (onStack_push_old (by omega) hltB (by omega) hstB (onStack_push_new hle1 hltA (by omega) hstA))
                      · rw [htag7] at h10; cases h10
                      · rw [htag7] at h11; cases h11)
          rcases hthen7 with ⟨_, hb | hb, _⟩ | ⟨rfl, hb⟩ | ⟨d, rfl, hb⟩
          · rcases hbody7 hb with hc | ⟨hc, _⟩ <;> cases hc
          · rcases hbody7 hb with hc | ⟨hc, _⟩ <;> cases hc
          · rcases hbody7 hb with hc | ⟨hc, _⟩ <;> cases hc
          · rcases hbody7 hb with hc | ⟨hc, hinv'⟩
            · cases hc; exact Or.inr (Or.inr rfl)
            · cases hc; exact Or.inr (Or.inl ⟨rfl, _, hinv'⟩)
        · -- 5. Delegate tags 8–11 to `par_loop_tags_8_11`!
          have hnt7' : E.tag e ≠ 7 := beq_eq_false_iff_ne.mp (by cases hb : (tag == 7) <;> simp [hb, boolToU32] at hnt7; rfl)
          exact par_loop_tags_8_11 H hinv hltSp hsp4 hl1 hl2 hl3 hl6
            he0 heSeg0 hexpr2 hstkSeg0 hl9 hl10 hcache2 hpop2 hnt3' hnt4' hnt56' hnt7' helse7


end Proofs.ParAcyclicity
