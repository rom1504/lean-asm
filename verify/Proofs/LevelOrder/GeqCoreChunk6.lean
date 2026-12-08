import Proofs.LevelOrder.BaseOffset

namespace Proofs.LevelOrder

open Wasm Kernel Generated Generated.Deep Proofs.LevelZero Proofs.LevelAlgebra

theorem geqCoreChunk6_sound {env : ModuleEnv} (H : LevelOrderEnv env) {fuelBound fuel : Nat}
    (hrec : GeqCoreCallHyp env fuelBound)
    {l1 l2 : UInt32} {locs gls : Nat → UInt32} {mem : ByteMem} (A : LevelArena mem)
    {ctrl : Control} {st' : ByteState}
    (hf : fuel ≤ fuelBound) (hl1 : A.valid l1) (hl2 : A.valid l2)
    (hcl : CoreLocs l1 l2 (A.denote l1) (A.denote l2) locs)
    (h : byteEvalInstrs env fuel geqCoreChunk6 { locals := locs, globals := gls, mem := mem, stack := [] } = .ok ctrl st') :
    (ctrl = .normal ∨ ctrl = .ret) →
    ∃ A' : LevelArena st'.mem, ArenaExtends A A' ∧
      ∀ res, takeResults 1 st'.stack = some [res] → res ≠ 0 → (A.denote l1).geq (A.denote l2) := by
  intro hctrl
  obtain ⟨hl0, hl1', ha1, ha2, ht1, ht2⟩ := hcl
  have hs1 : ∀ f, byteEvalInstr env (f + 1) (.localGet 0)
      { locals := locs, globals := gls, mem := mem, stack := [] } =
      .ok .normal { locals := locs, globals := gls, mem := mem, stack := [l1] } := by
    intro f; simp [byteEvalInstr, hl0]
  obtain ⟨f1, rfl, h1⟩ := byteEvalInstrs_step hs1 h
  obtain ⟨f2, stB1, hf2, hcB1, h2⟩ := byteEvalInstrs_call_cons_elim h1
  obtain ⟨_, hlB1, hgB1, hmB1, b1, hstkB1, hvb1, hdb1⟩ :=
    eval_level_get_base_call_sound H.h_get_base A hl1 hcB1
  let locs1 := setAt locs 6 b1
  have hpreO1 : byteEvalInstrs env 10 [.localSet 6, .localGet 0] stB1 =
      .ok .normal { locals := locs1, globals := gls, mem := mem, stack := [l1] } := by
    rcases stB1 with ⟨lb, gb, mb, sb⟩; dsimp only at hlB1 hgB1 hmB1 hstkB1
    subst hlB1; subst hgB1; subst hmB1; subst hstkB1
    simp [byteEvalInstrs, byteEvalInstr, locs1, setAt, hl0]
  obtain ⟨f3, hf3, h3⟩ := byteEvalInstrs_det_prefix hpreO1 h2
  obtain ⟨f4, stO1, rfl, hcO1, h4⟩ := byteEvalInstrs_call_cons_elim h3
  obtain ⟨_, hlO1, hgO1, hmO1, o1, hstkO1, ho1⟩ :=
    eval_level_get_offset_call_sound H.h_get_offset A hl1 hcO1
  let locs2 := setAt locs1 8 o1
  have hpreB2 : byteEvalInstrs env 10 [.localSet 8, .localGet 1] stO1 =
      .ok .normal { locals := locs2, globals := gls, mem := mem, stack := [l2] } := by
    rcases stO1 with ⟨lo, go, mo, so⟩; dsimp only at hlO1 hgO1 hmO1 hstkO1
    subst hlO1; subst hgO1; subst hmO1; subst hstkO1
    simp [byteEvalInstrs, byteEvalInstr, locs2, locs1, setAt, hl1']
  obtain ⟨f5, hf5, h5⟩ := byteEvalInstrs_det_prefix hpreB2 h4
  obtain ⟨f6, stB2, rfl, hcB2, h6⟩ := byteEvalInstrs_call_cons_elim h5
  obtain ⟨_, hlB2, hgB2, hmB2, b2, hstkB2, hvb2, hdb2⟩ :=
    eval_level_get_base_call_sound H.h_get_base A hl2 hcB2
  let locs3 := setAt locs2 7 b2
  have hpreO2 : byteEvalInstrs env 10 [.localSet 7, .localGet 1] stB2 =
      .ok .normal { locals := locs3, globals := gls, mem := mem, stack := [l2] } := by
    rcases stB2 with ⟨lb, gb, mb, sb⟩; dsimp only at hlB2 hgB2 hmB2 hstkB2
    subst hlB2; subst hgB2; subst hmB2; subst hstkB2
    simp [byteEvalInstrs, byteEvalInstr, locs3, locs2, locs1, setAt, hl1']
  obtain ⟨f7, hf7, h7⟩ := byteEvalInstrs_det_prefix hpreO2 h6
  obtain ⟨f8, stO2, rfl, hcO2, h8⟩ := byteEvalInstrs_call_cons_elim h7
  obtain ⟨_, hlO2, hgO2, hmO2, o2, hstkO2, ho2⟩ :=
    eval_level_get_offset_call_sound H.h_get_offset A hl2 hcO2
  let locs4 := setAt locs3 9 o2
  have hpreCmp : byteEvalInstrs env 12 [.localSet 9, .localGet 6, .localGet 7, .i32Eq] stO2 =
      .ok .normal { locals := locs4, globals := gls, mem := mem, stack := [boolToU32 (b1 == b2)] } := by
    rcases stO2 with ⟨lo, go, mo, so⟩; dsimp only at hlO2 hgO2 hmO2 hstkO2
    subst hlO2; subst hgO2; subst hmO2; subst hstkO2
    simp [byteEvalInstrs, byteEvalInstr, locs4, locs3, locs2, locs1, setAt]
  obtain ⟨f9, hf9, h9⟩ := byteEvalInstrs_det_prefix hpreCmp h8
  rcases byteEvalInstrs_ifEmpty_elim h9 with ⟨hbeq, f10, rfl, hretGe⟩ | ⟨_, f10, rfl, hnext1⟩
  · have hb12 : b1 = b2 := beq_iff_eq.mp ((boolToU32_ne_zero_iff _).mp hbeq)
    have hdetGe : byteEvalInstrs env 10 [.localGet 8, .localGet 9, .i32GeU, .ret]
        { locals := locs4, globals := gls, mem := mem, stack := [] } =
        .ok .ret { locals := locs4, globals := gls, mem := mem, stack := [boolToU32 (o2 ≤ o1)] } := by
      simp [byteEvalInstrs, byteEvalInstr, locs4, locs3, locs2, locs1, setAt]
    rcases hretGe with ⟨_, h0 | h0, _⟩ | ⟨rfl, h0⟩ | ⟨_, rfl, h0⟩
    · obtain ⟨hc, _⟩ := byteEvalInstrs_det h0 hdetGe; cases hc
    · obtain ⟨hc, _⟩ := byteEvalInstrs_det h0 hdetGe; cases hc
    · obtain ⟨_, rfl⟩ := byteEvalInstrs_det h0 hdetGe
      refine ⟨A, ArenaExtends.refl A, fun r htk hne => ?_⟩
      simp only [takeResults, Option.some.injEq, List.cons.injEq, and_true] at htk
      subst htk
      have hole : o2 ≤ o1 := of_decide_eq_true ((boolToU32_ne_zero_iff _).mp hne)
      have holeNat : (A.denote l2).succOffset ≤ (A.denote l1).succOffset := by
        rw [← ho1, ← ho2]; exact UInt32.le_iff_toNat_le.mp hole
      exact MathLevel.geq_same_base (by rw [← hdb1, ← hdb2, hb12]) holeNat
    · obtain ⟨hc, _⟩ := byteEvalInstrs_det h0 hdetGe; cases hc
  · have hpreZ2 : byteEvalInstrs env 10 [.localGet 7, .i32Eqz]
        { locals := locs4, globals := gls, mem := mem, stack := [] } =
        .ok .normal { locals := locs4, globals := gls, mem := mem, stack := [boolToU32 (b2 == 0)] } := by
      simp [byteEvalInstrs, byteEvalInstr, locs4, locs3, locs2, locs1, setAt]
    obtain ⟨f11, hf11, h11⟩ := byteEvalInstrs_det_prefix hpreZ2 hnext1
    have htail : ∀ {fT}, fT ≤ f11 →
        byteEvalInstrs env fT [
          .localGet 8, .i32Const 0, .i32GtU,
          .ifElse .empty [
            .localGet 6, .localGet 1, .call Deep.FuncId.level_is_geq_core,
            .ifElse .empty [.i32Const 1, .ret] [],
            .i32Const 0x05000000, .localGet 6, .i32Const 4, .i32Shl, .i32Add, .localSet 10,
            .localGet 10, .i32Load 2 0, .i32Const 2, .i32Eq,
            .ifElse .empty [
              .localGet 10, .i32Const 4, .i32Add, .i32Load 2 0, .localGet 8, .call Deep.FuncId.level_mk_succ_n,
              .localGet 1, .call Deep.FuncId.level_is_geq_core,
              .ifElse .empty [.i32Const 1, .ret] [],
              .localGet 10, .i32Const 8, .i32Add, .i32Load 2 0, .localGet 8, .call Deep.FuncId.level_mk_succ_n,
              .localGet 1, .call Deep.FuncId.level_is_geq_core, .ret
            ] []
          ] [],
          .i32Const 0
        ] { locals := locs4, globals := gls, mem := mem, stack := [] } = .ok ctrl st' →
        ∃ A' : LevelArena st'.mem, ArenaExtends A A' ∧
          ∀ res, takeResults 1 st'.stack = some [res] → res ≠ 0 → (A.denote l1).geq (A.denote l2) := by
      intro fT hfT hT
      have hpreGt : byteEvalInstrs env 10 [.localGet 8, .i32Const 0, .i32GtU]
          { locals := locs4, globals := gls, mem := mem, stack := [] } =
          .ok .normal { locals := locs4, globals := gls, mem := mem, stack := [boolToU32 (0 < o1)] } := by
        simp [byteEvalInstrs, byteEvalInstr, locs4, locs3, locs2, locs1, setAt]
      obtain ⟨fT1, hfT1, hT1⟩ := byteEvalInstrs_det_prefix hpreGt hT
      rcases byteEvalInstrs_ifEmpty_elim hT1 with ⟨hgt, fT2, rfl, hgtThen⟩ | ⟨_, fT2, rfl, hgtElse⟩
      · have hgtBody : ∀ {cb stb},
            byteEvalInstrs env fT2 [
              .localGet 6, .localGet 1, .call Deep.FuncId.level_is_geq_core,
              .ifElse .empty [.i32Const 1, .ret] [],
              .i32Const 0x05000000, .localGet 6, .i32Const 4, .i32Shl, .i32Add, .localSet 10,
              .localGet 10, .i32Load 2 0, .i32Const 2, .i32Eq,
              .ifElse .empty [
                .localGet 10, .i32Const 4, .i32Add, .i32Load 2 0, .localGet 8, .call Deep.FuncId.level_mk_succ_n,
                .localGet 1, .call Deep.FuncId.level_is_geq_core,
                .ifElse .empty [.i32Const 1, .ret] [],
                .localGet 10, .i32Const 8, .i32Add, .i32Load 2 0, .localGet 8, .call Deep.FuncId.level_mk_succ_n,
                .localGet 1, .call Deep.FuncId.level_is_geq_core, .ret
              ] []
            ] { locals := locs4, globals := gls, mem := mem, stack := [] } = .ok cb stb →
            (cb = .normal ∧ stb.stack = [] ∧ ∃ A' : LevelArena stb.mem, ArenaExtends A A') ∨
            (cb = .ret ∧ ∃ A' : LevelArena stb.mem, ArenaExtends A A' ∧
              ∀ r, takeResults 1 stb.stack = some [r] → r ≠ 0 → (A.denote l1).geq (A.denote l2)) := by
          intro cb stb hb
          have hpreB1L2 : byteEvalInstrs env 10 [.localGet 6, .localGet 1]
              { locals := locs4, globals := gls, mem := mem, stack := [] } =
              .ok .normal { locals := locs4, globals := gls, mem := mem, stack := [l2, b1] } := by
            simp [byteEvalInstrs, byteEvalInstr, locs4, locs3, locs2, locs1, setAt, hl1']
          obtain ⟨fG1, hfG1, hG1⟩ := byteEvalInstrs_det_prefix hpreB1L2 hb
          obtain ⟨fG2, st1, rfl, hcB1L2, hG2⟩ := byteEvalInstrs_call_cons_elim hG1
          obtain ⟨_, hloc1, r1, A1, hstk1, hext1, hsound1⟩ :=
            hrec fG2 locs4 gls mem A b1 l2 [] .normal st1 (by omega) hvb1 hl2 hcB1L2
          rcases st1 with ⟨l1s, g1s, m1s, s1s⟩; dsimp only at hloc1 hstk1; subst hloc1; subst hstk1
          rcases byteEvalInstrs_ifEmpty_elim hG2 with ⟨hr1, fG3, rfl, hret1⟩ | ⟨_, fG3, rfl, hcont1⟩
          · rcases hret1 with ⟨_, h0 | h0, _⟩ | ⟨rfl, h0⟩ | ⟨_, rfl, h0⟩
            · obtain ⟨hc, _⟩ := byteEvalInstrs_const_ret_elim h0; cases hc
            · obtain ⟨hc, _⟩ := byteEvalInstrs_const_ret_elim h0; cases hc
            · obtain ⟨_, rfl⟩ := byteEvalInstrs_const_ret_elim h0
              exact Or.inr ⟨rfl, A1, hext1, fun _ _ _ =>
                MathLevel.geq_of_base_geq (by rw [← hdb1]; exact hsound1 hr1)⟩
            · obtain ⟨hc, _⟩ := byteEvalInstrs_const_ret_elim h0; cases hc
          · obtain ⟨hvb1_1, hdb1_1⟩ := hext1 b1 hvb1
            obtain ⟨hl2_1, hd2_1⟩ := hext1 l2 hl2
            have hldB1 := levelAddr_load0 m1s b1 A1.mem_ok (A1.valid_bound b1 hvb1_1)
            let locs5 := setAt locs4 10 (levelAddr b1)
            have hpreAddr1 : byteEvalInstrs env 20
                [.i32Const 0x05000000, .localGet 6, .i32Const 4, .i32Shl, .i32Add, .localSet 10,
                 .localGet 10, .i32Load 2 0, .i32Const 2, .i32Eq]
                { locals := locs4, globals := g1s, mem := m1s, stack := [] } =
                .ok .normal { locals := locs5, globals := g1s, mem := m1s, stack := [boolToU32 (m1s.read32 (levelAddr b1) == 2)] } := by
              have hldB1' : m1s.load32 ((0x05000000 : UInt32) + (b1 <<< (4 &&& 31))) =
                  some (m1s.read32 (levelAddr b1)) := hldB1
              simp only [byteEvalInstrs, byteEvalInstr, locs5, locs4, locs3, locs2, locs1, setAt,
                beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, eff_add_zero, hldB1']
              rfl
            obtain ⟨fG4, hfG4, hG4⟩ := byteEvalInstrs_det_prefix hpreAddr1 hcont1
            rcases byteEvalInstrs_ifEmpty_elim hG4 with ⟨hmax1, fG5, rfl, hmaxThen1⟩ | ⟨_, fG5, rfl, hmaxElse1⟩
            · have htB1 : tagOf (A1.denote b1) = 2 := by
                rw [← A1.read_tag hvb1_1]
                exact beq_iff_eq.mp ((boolToU32_ne_zero_iff _).mp hmax1)
              obtain ⟨a, b, hdenB1, hva, hvb, hda, hdb⟩ := A1.max_children hvb1_1 htB1
              have hl1eq : A.denote l1 = (MathLevel.max a b).addSucc o1.toNat := by
                rw [MathLevel.eq_addSucc_base_offset (A.denote l1), ← hdb1, ← hdb1_1, hdenB1, ho1]
              have hleftMax : ∀ {cm stm},
                  byteEvalInstrs env fG5 [
                    .localGet 10, .i32Const 4, .i32Add, .i32Load 2 0, .localGet 8, .call Deep.FuncId.level_mk_succ_n,
                    .localGet 1, .call Deep.FuncId.level_is_geq_core,
                    .ifElse .empty [.i32Const 1, .ret] [],
                    .localGet 10, .i32Const 8, .i32Add, .i32Load 2 0, .localGet 8, .call Deep.FuncId.level_mk_succ_n,
                    .localGet 1, .call Deep.FuncId.level_is_geq_core, .ret
                  ] { locals := locs5, globals := g1s, mem := m1s, stack := [] } = .ok cm stm →
                  cm = .ret ∧ ∃ A' : LevelArena stm.mem, ArenaExtends A A' ∧
                    ∀ r, takeResults 1 stm.stack = some [r] → r ≠ 0 → (A.denote l1).geq (A.denote l2) := by
                intro cm stm hm
                have hldA := levelAddr_load4 m1s b1 A1.mem_ok (A1.valid_bound b1 hvb1_1)
                have hpreS1 : byteEvalInstrs env 12 [.localGet 10, .i32Const 4, .i32Add, .i32Load 2 0, .localGet 8]
                    { locals := locs5, globals := g1s, mem := m1s, stack := [] } =
                    .ok .normal { locals := locs5, globals := g1s, mem := m1s, stack := [o1, m1s.read32 (levelAddr b1 + 4)] } := by
                  simp [byteEvalInstrs, byteEvalInstr, locs5, locs4, locs3, locs2, locs1, setAt, eff_add_zero, hldA]
                obtain ⟨fM1, hfM1, hM1⟩ := byteEvalInstrs_det_prefix hpreS1 hm
                obtain ⟨fM2, stS1, rfl, hcS1, hM2⟩ := byteEvalInstrs_call_cons_elim hM1
                obtain ⟨_, hlocS1, sa, A2, hstkS1, hext2, hvSa, hdSa⟩ :=
                  H.h_mk_succ_n fM2 locs5 g1s m1s A1 _ o1 [] .normal stS1 hva hcS1
                have hstepL2 : ∀ f, byteEvalInstr env (f + 1) (.localGet 1) stS1 =
                    .ok .normal { stS1 with stack := [l2, sa] } := by
                  intro f; simp [byteEvalInstr, hlocS1, hstkS1, locs5, locs4, locs3, locs2, locs1, setAt, hl1']
                obtain ⟨fM3, rfl, hM3⟩ := byteEvalInstrs_step hstepL2 hM2
                obtain ⟨hl2_2, hd2_2⟩ := hext2 l2 hl2_1
                obtain ⟨fM4, stG1, hfM4, hcG1, hM4⟩ := byteEvalInstrs_call_cons_elim hM3
                obtain ⟨_, hlocG1, rA, A3, hstkG1, hext3, hsoundA⟩ :=
                  hrec fM4 stS1.locals stS1.globals stS1.mem A2 sa l2 [] .normal stG1 (by omega) hvSa hl2_2 hcG1
                rcases stG1 with ⟨lg1, gg1, mg1, sg1⟩; dsimp only at hlocG1 hstkG1; subst hlocG1; subst hstkG1
                rcases byteEvalInstrs_ifEmpty_elim hM4 with ⟨hrA, fM5, rfl, hret1⟩ | ⟨_, fM5, rfl, hcont2⟩
                · rcases hret1 with ⟨_, h0 | h0, _⟩ | ⟨rfl, h0⟩ | ⟨_, rfl, h0⟩
                  · obtain ⟨hc, _⟩ := byteEvalInstrs_const_ret_elim h0; cases hc
                  · obtain ⟨hc, _⟩ := byteEvalInstrs_const_ret_elim h0; cases hc
                  · obtain ⟨_, rfl⟩ := byteEvalInstrs_const_ret_elim h0
                    refine ⟨rfl, A3, hext1.trans (hext2.trans hext3), fun _ _ _ => ?_⟩
                    rw [hl1eq]
                    exact MathLevel.geq_addSucc_max_left (Or.inl (by
                      rw [← hda, ← hdSa, ← hd2_1, ← hd2_2]; exact hsoundA hrA))
                  · obtain ⟨hc, _⟩ := byteEvalInstrs_const_ret_elim h0; cases hc
                · have hext13 := hext2.trans hext3
                  obtain ⟨hvb1_3, hdb1_3⟩ := hext13 b1 hvb1_1
                  obtain ⟨hl2_3, hd2_3⟩ := hext13 l2 hl2_1
                  have hspB1 := A3.node_spec b1 hvb1_3; rw [hdb1_3, hdenB1] at hspB1
                  have hldB := levelAddr_load8 mg1 b1 A3.mem_ok (A3.valid_bound b1 hvb1_3)
                  have hpreS2 : byteEvalInstrs env 12 [.localGet 10, .i32Const 8, .i32Add, .i32Load 2 0, .localGet 8]
                      { locals := stS1.locals, globals := gg1, mem := mg1, stack := [] } =
                      .ok .normal { locals := stS1.locals, globals := gg1, mem := mg1, stack := [o1, mg1.read32 (levelAddr b1 + 8)] } := by
                    simp [byteEvalInstrs, byteEvalInstr, hlocS1, locs5, locs4, locs3, locs2, locs1, setAt, eff_add_zero, hldB]
                  obtain ⟨fM6, hfM6, hM6⟩ := byteEvalInstrs_det_prefix hpreS2 hcont2
                  obtain ⟨fM7, stS2, rfl, hcS2, hM7⟩ := byteEvalInstrs_call_cons_elim hM6
                  obtain ⟨_, hlocS2, sb, A4, hstkS2, hext4, hvSb, hdSb⟩ :=
                    H.h_mk_succ_n fM7 stS1.locals gg1 mg1 A3 _ o1 [] .normal stS2 hspB1.2.2.1 hcS2
                  have hstepL2' : ∀ f, byteEvalInstr env (f + 1) (.localGet 1) stS2 =
                      .ok .normal { stS2 with stack := [l2, sb] } := by
                    intro f; simp [byteEvalInstr, hlocS2, hlocS1, hstkS2, locs5, locs4, locs3, locs2, locs1, setAt, hl1']
                  obtain ⟨fM8, rfl, hM8⟩ := byteEvalInstrs_step hstepL2' hM7
                  obtain ⟨hl2_4, hd2_4⟩ := hext4 l2 hl2_3
                  obtain ⟨fM9, stG2, hfM9, hcG2, hM9⟩ := byteEvalInstrs_call_cons_elim hM8
                  obtain ⟨_, _, rB, A5, hstkG2, hext5, hsoundB⟩ :=
                    hrec fM9 stS2.locals stS2.globals stS2.mem A4 sb l2 [] .normal stG2 (by omega) hvSb hl2_4 hcG2
                  obtain ⟨rfl, rfl⟩ := byteEvalInstrs_ret_elim hM9
                  refine ⟨rfl, A5, hext1.trans (hext13.trans (hext4.trans hext5)), fun r htk hne => ?_⟩
                  rw [hstkG2] at htk; simp only [takeResults, Option.some.injEq, List.cons.injEq, and_true] at htk
                  subst htk
                  rw [hl1eq]
                  exact MathLevel.geq_addSucc_max_left (Or.inr (by
                    rw [← hspB1.2.2.2.2, ← hdSb, ← hd2_1, ← hd2_3, ← hd2_4]; exact hsoundB hne))
              rcases hmaxThen1 with ⟨_, hm | hm, _⟩ | ⟨rfl, hm⟩ | ⟨_, rfl, hm⟩
              · obtain ⟨hc, _⟩ := hleftMax hm; cases hc
              · obtain ⟨hc, _⟩ := hleftMax hm; cases hc
              · obtain ⟨_, A', hext, hsound⟩ := hleftMax hm
                exact Or.inr ⟨rfl, A', hext, hsound⟩
              · obtain ⟨hc, _⟩ := hleftMax hm; cases hc
            · obtain ⟨rfl, rfl⟩ := byteEvalInstrs_nil_elim hmaxElse1
              exact Or.inl ⟨rfl, rfl, A1, hext1⟩
        rcases hgtThen with ⟨st1, hb | hb, hrest⟩ | ⟨rfl, hb⟩ | ⟨_, rfl, hb⟩
        · rcases hgtBody hb with ⟨_, hstk1, A1, hext1⟩ | ⟨hc, _⟩
          · have hdet0 : byteEvalInstrs env 5 [.i32Const 0] st1 = .ok .normal { st1 with stack := [0] } := by
              simp [byteEvalInstrs, byteEvalInstr, hstk1]
            obtain ⟨rfl, rfl⟩ := byteEvalInstrs_det hrest hdet0
            exact ⟨A1, hext1, fun r htk hne => by
              simp only [takeResults, Option.some.injEq, List.cons.injEq, and_true] at htk
              exact absurd htk.symm hne⟩
          · cases hc
        · rcases hgtBody hb with ⟨hc, _⟩ | ⟨hc, _⟩ <;> cases hc
        · rcases hgtBody hb with ⟨hc, _⟩ | ⟨_, A1, hext1, hsound⟩
          · cases hc
          · exact ⟨A1, hext1, hsound⟩
        · rcases hgtBody hb with ⟨hc, _⟩ | ⟨hc, _⟩ <;> cases hc
      · have hdet0 : byteEvalInstrs env 5 [.i32Const 0]
            { locals := locs4, globals := gls, mem := mem, stack := [] } =
            .ok .normal { locals := locs4, globals := gls, mem := mem, stack := [0] } := rfl
        obtain ⟨rfl, rfl⟩ := byteEvalInstrs_det hgtElse hdet0
        exact ⟨A, ArenaExtends.refl A, fun r htk hne => by
          simp only [takeResults, Option.some.injEq, List.cons.injEq, and_true] at htk
          exact absurd htk.symm hne⟩
    rcases byteEvalInstrs_ifEmpty_elim h11 with ⟨hz2, f12, rfl, hz2Then⟩ | ⟨_, f12, rfl, hz2Else⟩
    · have hb2z : b2 = 0 := beq_iff_eq.mp ((boolToU32_ne_zero_iff _).mp hz2)
      have hbase2z : (A.denote l2).base = .zero := by
        rw [← hdb2, hb2z]; exact (A.zero_iff 0 (hb2z ▸ hvb2)).mpr rfl
      have hgeBody : byteEvalInstrs env 12 [.localGet 8, .localGet 9, .i32GeU, .ifElse .empty [.i32Const 1, .ret] []]
          { locals := locs4, globals := gls, mem := mem, stack := [] } =
          if o2 ≤ o1 then
            .ok .ret { locals := locs4, globals := gls, mem := mem, stack := [1] }
          else
            .ok .normal { locals := locs4, globals := gls, mem := mem, stack := [] } := by
        by_cases hle : o2 ≤ o1
        · simp [byteEvalInstrs, byteEvalInstr, locs4, locs3, locs2, locs1, setAt, hle, boolToU32_ne_zero]
        · simp [byteEvalInstrs, byteEvalInstr, locs4, locs3, locs2, locs1, setAt, hle, boolToU32_ne_zero]
      by_cases hle : o2 ≤ o1
      · simp only [hle, ↓reduceIte] at hgeBody
        rcases hz2Then with ⟨_, h0 | h0, _⟩ | ⟨rfl, h0⟩ | ⟨_, rfl, h0⟩
        · obtain ⟨hc, _⟩ := byteEvalInstrs_det h0 hgeBody; cases hc
        · obtain ⟨hc, _⟩ := byteEvalInstrs_det h0 hgeBody; cases hc
        · obtain ⟨_, rfl⟩ := byteEvalInstrs_det h0 hgeBody
          have holeNat : (A.denote l2).succOffset ≤ (A.denote l1).succOffset := by
            rw [← ho1, ← ho2]; exact UInt32.le_iff_toNat_le.mp hle
          exact ⟨A, ArenaExtends.refl A, fun _ _ _ => MathLevel.geq_const_base hbase2z holeNat⟩
        · obtain ⟨hc, _⟩ := byteEvalInstrs_det h0 hgeBody; cases hc
      · simp only [hle, ↓reduceIte] at hgeBody
        rcases hz2Then with ⟨st1, h0 | h0, hrest⟩ | ⟨rfl, h0⟩ | ⟨_, rfl, h0⟩
        · obtain ⟨_, rfl⟩ := byteEvalInstrs_det h0 hgeBody
          exact htail (by omega) hrest
        · obtain ⟨hc, _⟩ := byteEvalInstrs_det h0 hgeBody; cases hc
        · obtain ⟨hc, _⟩ := byteEvalInstrs_det h0 hgeBody; cases hc
        · obtain ⟨hc, _⟩ := byteEvalInstrs_det h0 hgeBody; cases hc
    · exact htail (by omega) hz2Else


end Proofs.LevelOrder
