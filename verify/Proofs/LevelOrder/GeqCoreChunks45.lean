import Proofs.LevelOrder.BaseOffset

namespace Proofs.LevelOrder

open Wasm Kernel Generated Generated.Deep Proofs.LevelZero Proofs.LevelAlgebra

theorem geqCoreChunk4_sound {env : ModuleEnv} {fuelBound fuel : Nat}
    (hrec : GeqCoreCallHyp env fuelBound)
    {l1 l2 : UInt32} {locs gls : Nat → UInt32} {mem : ByteMem} (A : LevelArena mem)
    {ctrl : Control} {st' : ByteState}
    (hf : fuel ≤ fuelBound) (hl1 : A.valid l1) (hl2 : A.valid l2)
    (hcl : CoreLocs l1 l2 (A.denote l1) (A.denote l2) locs)
    (h : byteEvalInstrs env fuel geqCoreChunk4 { locals := locs, globals := gls, mem := mem, stack := [] } = .ok ctrl st') :
    ChunkPost A l1 l2 ctrl st' := by
  obtain ⟨hl0, hl1', ha1, ha2, ht1, ht2⟩ := hcl
  have hpre : byteEvalInstrs env 10 [.localGet 5, .i32Const 3, .i32Eq]
      { locals := locs, globals := gls, mem := mem, stack := [] } =
      .ok .normal { locals := locs, globals := gls, mem := mem, stack := [boolToU32 (tagOf (A.denote l2) == 3)] } := by
    simp [byteEvalInstrs, byteEvalInstr, ht2]
  obtain ⟨f1, hf1, h1⟩ := byteEvalInstrs_det_prefix hpre h
  rcases byteEvalInstrs_ifEmpty_elim h1 with ⟨hcond, f2, rfl, hthen⟩ | ⟨_, f2, rfl, helse⟩
  · have ht2' : tagOf (A.denote l2) = 3 := beq_iff_eq.mp ((boolToU32_ne_zero_iff _).mp hcond)
    obtain ⟨x2, y2, hden2, hvx2, hvy2, hdx2, hdy2⟩ := A.imax_children hl2 ht2'
    have hpart2 : ∀ {fA} {mA : ByteMem} (AA : LevelArena mA) {gA : Nat → UInt32} {cA stA},
        fA ≤ f2 → ArenaExtends A AA →
        byteEvalInstrs env fA [
          .localGet 0, .localGet 3, .i32Const 4, .i32Add, .i32Load 2 0,
          .call Deep.FuncId.level_is_geq_core,
          .localGet 0, .localGet 3, .i32Const 8, .i32Add, .i32Load 2 0,
          .call Deep.FuncId.level_is_geq_core,
          .i32And,
          .ifElse .empty [.i32Const 1, .ret] []
        ] { locals := locs, globals := gA, mem := mA, stack := [] } = .ok cA stA →
        ChunkPost A l1 l2 cA stA := by
      intro fA mA AA gA cA stA hfA hextA hb
      obtain ⟨hl1A, hd1A⟩ := hextA l1 hl1
      obtain ⟨hl2A, hd2A⟩ := hextA l2 hl2
      have hspec2 := AA.node_spec l2 hl2A
      rw [hd2A, hden2] at hspec2
      have hvx2A := hspec2.2.1; have hdx2A := hspec2.2.2.2.1
      have hldX2 := levelAddr_load4 mA l2 AA.mem_ok (AA.valid_bound l2 hl2A)
      have hpreX2 : byteEvalInstrs env 12 [.localGet 0, .localGet 3, .i32Const 4, .i32Add, .i32Load 2 0]
          { locals := locs, globals := gA, mem := mA, stack := [] } =
          .ok .normal { locals := locs, globals := gA, mem := mA, stack := [mA.read32 (levelAddr l2 + 4), l1] } := by
        simp [byteEvalInstrs, byteEvalInstr, hl0, ha2, eff_add_zero, hldX2]
      obtain ⟨fA1, hfA1, hA1⟩ := byteEvalInstrs_det_prefix hpreX2 hb
      obtain ⟨fA2, stB, rfl, hcX2, hA2⟩ := byteEvalInstrs_call_cons_elim hA1
      obtain ⟨_, hlocB, rX, AB, hstkB, hextB, hsoundX⟩ :=
        hrec fA2 locs gA mA AA l1 _ [] .normal stB (by omega) hl1A hvx2A hcX2
      have hextAB := hextA.trans hextB
      obtain ⟨hl1B, hd1B⟩ := hextAB l1 hl1
      obtain ⟨hl2B, hd2B⟩ := hextAB l2 hl2
      have hspec2B := AB.node_spec l2 hl2B
      rw [hd2B, hden2] at hspec2B
      have hvy2B := hspec2B.2.2.1; have hdy2B := hspec2B.2.2.2.2
      have hldY2 := levelAddr_load8 stB.mem l2 AB.mem_ok (AB.valid_bound l2 hl2B)
      have hpreY2 : byteEvalInstrs env 12 [.localGet 0, .localGet 3, .i32Const 8, .i32Add, .i32Load 2 0] stB =
          .ok .normal { stB with stack := [stB.mem.read32 (levelAddr l2 + 8), l1, rX] } := by
        rcases stB with ⟨lB, gB, mB, sB⟩
        dsimp only at hlocB hstkB; subst hlocB; subst hstkB
        simp [byteEvalInstrs, byteEvalInstr, hl0, ha2, eff_add_zero, hldY2]
      obtain ⟨fA3, hfA3, hA3⟩ := byteEvalInstrs_det_prefix hpreY2 hA2
      obtain ⟨fA4, stC, rfl, hcY2, hA4⟩ := byteEvalInstrs_call_cons_elim hA3
      obtain ⟨_, hlocC, rY, AC, hstkC, hextC, hsoundY⟩ :=
        hrec fA4 stB.locals stB.globals stB.mem AB l1 _ [rX] .normal stC (by omega) hl1B hvy2B hcY2
      have hstepAnd : ∀ f, byteEvalInstr env (f + 1) .i32And stC =
          .ok .normal { stC with stack := [rX &&& rY] } := by
        intro f; simp [byteEvalInstr, hstkC]
      obtain ⟨fA5, rfl, hA5⟩ := byteEvalInstrs_step hstepAnd hA4
      rcases byteEvalInstrs_ifEmpty_elim hA5 with ⟨hand, fA6, hfA6, hret1⟩ | ⟨_, fA6, hfA6, hnil⟩
      · obtain ⟨hrX, hrY⟩ := u32_and_ne_zero_imp hand
        have hgeqX : (A.denote l1).geq x2 := by rw [← hd1A, ← hdx2A]; exact hsoundX hrX
        have hgeqY : (A.denote l1).geq y2 := by rw [← hd1B, ← hdy2B]; exact hsoundY hrY
        rcases hret1 with ⟨_, h0 | h0, _⟩ | ⟨rfl, h0⟩ | ⟨_, rfl, h0⟩
        · obtain ⟨hc, _⟩ := byteEvalInstrs_const_ret_elim h0; cases hc
        · obtain ⟨hc, _⟩ := byteEvalInstrs_const_ret_elim h0; cases hc
        · obtain ⟨_, rfl⟩ := byteEvalInstrs_const_ret_elim h0
          refine Or.inr ⟨rfl, AC, hextAB.trans hextC, fun _ _ _ => ?_⟩
          rw [hden2]; exact MathLevel.geq_imax_right_of_both hgeqX hgeqY
        · obtain ⟨hc, _⟩ := byteEvalInstrs_const_ret_elim h0; cases hc
      · obtain ⟨rfl, rfl⟩ := byteEvalInstrs_nil_elim hnil
        exact Or.inl ⟨rfl, rfl, by rw [hlocC, hlocB]; exact ⟨hl0, hl1', ha1, ha2, ht1, ht2⟩,
          AC, hextAB.trans hextC⟩
    have hbody : ∀ {cb stb},
        byteEvalInstrs env f2 [
          .localGet 4, .i32Const 3, .i32Eq,
          .ifElse .empty [
            .localGet 2, .i32Const 4, .i32Add, .i32Load 2 0,
            .localGet 3, .i32Const 4, .i32Add, .i32Load 2 0,
            .call Deep.FuncId.level_is_geq_core,
            .localGet 2, .i32Const 8, .i32Add, .i32Load 2 0,
            .localGet 3, .i32Const 8, .i32Add, .i32Load 2 0,
            .call Deep.FuncId.level_is_geq_core,
            .i32And,
            .ifElse .empty [.i32Const 1, .ret] []
          ] [],
          .localGet 0, .localGet 3, .i32Const 4, .i32Add, .i32Load 2 0,
          .call Deep.FuncId.level_is_geq_core,
          .localGet 0, .localGet 3, .i32Const 8, .i32Add, .i32Load 2 0,
          .call Deep.FuncId.level_is_geq_core,
          .i32And,
          .ifElse .empty [.i32Const 1, .ret] []
        ] { locals := locs, globals := gls, mem := mem, stack := [] } = .ok cb stb →
        ChunkPost A l1 l2 cb stb := by
      intro cb stb hb
      have hpre1 : byteEvalInstrs env 10 [.localGet 4, .i32Const 3, .i32Eq]
          { locals := locs, globals := gls, mem := mem, stack := [] } =
          .ok .normal { locals := locs, globals := gls, mem := mem, stack := [boolToU32 (tagOf (A.denote l1) == 3)] } := by
        simp [byteEvalInstrs, byteEvalInstr, ht1]
      obtain ⟨f3, hf3, h3⟩ := byteEvalInstrs_det_prefix hpre1 hb
      rcases byteEvalInstrs_ifEmpty_elim h3 with ⟨hc1, f4, rfl, himax⟩ | ⟨_, f4, rfl, hskip⟩
      · have ht1' : tagOf (A.denote l1) = 3 := beq_iff_eq.mp ((boolToU32_ne_zero_iff _).mp hc1)
        obtain ⟨x1, y1, hden1, hvx1, hvy1, hdx1, hdy1⟩ := A.imax_children hl1 ht1'
        have hldX1 := levelAddr_load4 mem l1 A.mem_ok (A.valid_bound l1 hl1)
        have hldX2 := levelAddr_load4 mem l2 A.mem_ok (A.valid_bound l2 hl2)
        have hpreX : byteEvalInstrs env 15
            [.localGet 2, .i32Const 4, .i32Add, .i32Load 2 0, .localGet 3, .i32Const 4, .i32Add, .i32Load 2 0]
            { locals := locs, globals := gls, mem := mem, stack := [] } =
            .ok .normal { locals := locs, globals := gls, mem := mem, stack := [mem.read32 (levelAddr l2 + 4), mem.read32 (levelAddr l1 + 4)] } := by
          simp [byteEvalInstrs, byteEvalInstr, ha1, ha2, eff_add_zero, hldX1, hldX2]
        have himaxBody : ∀ {ci sti},
            byteEvalInstrs env f4 [
              .localGet 2, .i32Const 4, .i32Add, .i32Load 2 0,
              .localGet 3, .i32Const 4, .i32Add, .i32Load 2 0,
              .call Deep.FuncId.level_is_geq_core,
              .localGet 2, .i32Const 8, .i32Add, .i32Load 2 0,
              .localGet 3, .i32Const 8, .i32Add, .i32Load 2 0,
              .call Deep.FuncId.level_is_geq_core,
              .i32And,
              .ifElse .empty [.i32Const 1, .ret] []
            ] { locals := locs, globals := gls, mem := mem, stack := [] } = .ok ci sti →
            (ci = .normal ∧ sti.locals = locs ∧ sti.stack = [] ∧ ∃ AA : LevelArena sti.mem, ArenaExtends A AA) ∨
            (ci = .ret ∧ ∃ AA : LevelArena sti.mem, ArenaExtends A AA ∧
              ∀ r, takeResults 1 sti.stack = some [r] → r ≠ 0 → (A.denote l1).geq (A.denote l2)) := by
          intro ci sti hi
          obtain ⟨f5, hf5, h5⟩ := byteEvalInstrs_det_prefix hpreX hi
          obtain ⟨f6, st1, rfl, hcX, h6⟩ := byteEvalInstrs_call_cons_elim h5
          obtain ⟨_, hloc1, rX, A1, hstk1, hext1, hsoundX⟩ :=
            hrec f6 locs gls mem A _ _ [] .normal st1 (by omega) hvx1 hvx2 hcX
          obtain ⟨hl1_1, hd1_1⟩ := hext1 l1 hl1
          obtain ⟨hl2_1, hd2_1⟩ := hext1 l2 hl2
          have hsp1 := A1.node_spec l1 hl1_1; rw [hd1_1, hden1] at hsp1
          have hsp2 := A1.node_spec l2 hl2_1; rw [hd2_1, hden2] at hsp2
          have hldY1 := levelAddr_load8 st1.mem l1 A1.mem_ok (A1.valid_bound l1 hl1_1)
          have hldY2 := levelAddr_load8 st1.mem l2 A1.mem_ok (A1.valid_bound l2 hl2_1)
          have hpreY : byteEvalInstrs env 15
              [.localGet 2, .i32Const 8, .i32Add, .i32Load 2 0, .localGet 3, .i32Const 8, .i32Add, .i32Load 2 0] st1 =
              .ok .normal { st1 with stack := [st1.mem.read32 (levelAddr l2 + 8), st1.mem.read32 (levelAddr l1 + 8), rX] } := by
            rcases st1 with ⟨l1s, g1s, m1s, s1s⟩
            dsimp only at hloc1 hstk1; subst hloc1; subst hstk1
            simp [byteEvalInstrs, byteEvalInstr, ha1, ha2, eff_add_zero, hldY1, hldY2]
          obtain ⟨f7, hf7, h7⟩ := byteEvalInstrs_det_prefix hpreY h6
          obtain ⟨f8, st2, rfl, hcY, h8⟩ := byteEvalInstrs_call_cons_elim h7
          obtain ⟨_, hloc2, rY, A2, hstk2, hext2, hsoundY⟩ :=
            hrec f8 st1.locals st1.globals st1.mem A1 _ _ [rX] .normal st2 (by omega) hsp1.2.2.1 hsp2.2.2.1 hcY
          have hstepAnd : ∀ f, byteEvalInstr env (f + 1) .i32And st2 =
              .ok .normal { st2 with stack := [rX &&& rY] } := by
            intro f; simp [byteEvalInstr, hstk2]
          obtain ⟨f9, rfl, h9⟩ := byteEvalInstrs_step hstepAnd h8
          rcases byteEvalInstrs_ifEmpty_elim h9 with ⟨hand, f10, hf10, hret1⟩ | ⟨_, f10, hf10, hnil⟩
          · obtain ⟨hrX, hrY⟩ := u32_and_ne_zero_imp hand
            have hgeqX : x1.geq x2 := by rw [← hdx1, ← hdx2]; exact hsoundX hrX
            have hgeqY : y1.geq y2 := by rw [← hsp1.2.2.2.2, ← hsp2.2.2.2.2]; exact hsoundY hrY
            rcases hret1 with ⟨_, h0 | h0, _⟩ | ⟨rfl, h0⟩ | ⟨_, rfl, h0⟩
            · obtain ⟨hc, _⟩ := byteEvalInstrs_const_ret_elim h0; cases hc
            · obtain ⟨hc, _⟩ := byteEvalInstrs_const_ret_elim h0; cases hc
            · obtain ⟨_, rfl⟩ := byteEvalInstrs_const_ret_elim h0
              refine Or.inr ⟨rfl, A2, hext1.trans hext2, fun _ _ _ => ?_⟩
              rw [hden1, hden2]; exact MathLevel.geq_imax_imax hgeqX hgeqY
            · obtain ⟨hc, _⟩ := byteEvalInstrs_const_ret_elim h0; cases hc
          · obtain ⟨rfl, rfl⟩ := byteEvalInstrs_nil_elim hnil
            exact Or.inl ⟨rfl, by rw [hloc2, hloc1], rfl, A2, hext1.trans hext2⟩
        rcases himax with ⟨st1, hi | hi, hrest⟩ | ⟨rfl, hi⟩ | ⟨_, rfl, hi⟩
        · rcases himaxBody hi with ⟨_, hloc1, hstk1, A1, hext1⟩ | ⟨hc, _⟩
          · rcases st1 with ⟨l1s, g1s, m1s, s1s⟩
            dsimp only at hloc1 hstk1; subst hloc1; subst hstk1
            exact hpart2 A1 (by omega) hext1 hrest
          · cases hc
        · rcases himaxBody hi with ⟨hc, _⟩ | ⟨hc, _⟩ <;> cases hc
        · rcases himaxBody hi with ⟨hc, _⟩ | ⟨_, A1, hext1, hsound⟩
          · cases hc
          · exact Or.inr ⟨rfl, A1, hext1, hsound⟩
        · rcases himaxBody hi with ⟨hc, _⟩ | ⟨hc, _⟩ <;> cases hc
      · exact hpart2 A (by omega) (ArenaExtends.refl A) hskip
    rcases hthen with ⟨st1, hb | hb, hrest⟩ | ⟨rfl, hb⟩ | ⟨_, rfl, hb⟩
    · rcases hbody hb with ⟨_, hstk1, hcl1, A1, hext1⟩ | ⟨hc, _⟩
      · obtain ⟨rfl, rfl⟩ := byteEvalInstrs_nil_elim hrest
        exact Or.inl ⟨rfl, hstk1, hcl1, A1, hext1⟩
      · cases hc
    · rcases hbody hb with ⟨hc, _⟩ | ⟨hc, _⟩ <;> cases hc
    · rcases hbody hb with ⟨hc, _⟩ | ⟨_, A1, hext1, hsound⟩
      · cases hc
      · exact Or.inr ⟨rfl, A1, hext1, hsound⟩
    · rcases hbody hb with ⟨hc, _⟩ | ⟨hc, _⟩ <;> cases hc
  · obtain ⟨rfl, rfl⟩ := byteEvalInstrs_nil_elim helse
    exact Or.inl ⟨rfl, rfl, ⟨hl0, hl1', ha1, ha2, ht1, ht2⟩, A, ArenaExtends.refl A⟩

/-- Soundness of Chunk 5 of `$level_is_geq_core` (`Max` left-split + `IMax` left-reduction). -/
theorem geqCoreChunk5_sound {env : ModuleEnv} {fuelBound fuel : Nat}
    (hrec : GeqCoreCallHyp env fuelBound)
    {l1 l2 : UInt32} {locs gls : Nat → UInt32} {mem : ByteMem} (A : LevelArena mem)
    {ctrl : Control} {st' : ByteState}
    (hf : fuel ≤ fuelBound) (hl1 : A.valid l1) (hl2 : A.valid l2)
    (hcl : CoreLocs l1 l2 (A.denote l1) (A.denote l2) locs)
    (h : byteEvalInstrs env fuel geqCoreChunk5 { locals := locs, globals := gls, mem := mem, stack := [] } = .ok ctrl st') :
    ChunkPost A l1 l2 ctrl st' := by
  obtain ⟨hl0, hl1', ha1, ha2, ht1, ht2⟩ := hcl
  have hpreA : byteEvalInstrs env 10 [.localGet 4, .i32Const 2, .i32Eq]
      { locals := locs, globals := gls, mem := mem, stack := [] } =
      .ok .normal { locals := locs, globals := gls, mem := mem, stack := [boolToU32 (tagOf (A.denote l1) == 2)] } := by
    simp [byteEvalInstrs, byteEvalInstr, ht1]
  obtain ⟨f1, hf1, h1⟩ := byteEvalInstrs_det_prefix hpreA h
  rcases byteEvalInstrs_ifEmpty_elim h1 with ⟨hcond, f2, rfl, hthen⟩ | ⟨_, f2, rfl, helse⟩
  · have ht1' : tagOf (A.denote l1) = 2 := beq_iff_eq.mp ((boolToU32_ne_zero_iff _).mp hcond)
    obtain ⟨a, b, hden1, hva, hvb, hda, hdb⟩ := A.max_children hl1 ht1'
    have hbody : ∀ {cb stb},
        byteEvalInstrs env f2 [
          .localGet 2, .i32Const 4, .i32Add, .i32Load 2 0, .localGet 1,
          .call Deep.FuncId.level_is_geq_core,
          .ifElse .empty [.i32Const 1, .ret] [],
          .localGet 2, .i32Const 8, .i32Add, .i32Load 2 0, .localGet 1,
          .call Deep.FuncId.level_is_geq_core, .ret
        ] { locals := locs, globals := gls, mem := mem, stack := [] } = .ok cb stb →
        cb = .ret ∧ ∃ A' : LevelArena stb.mem, ArenaExtends A A' ∧
          ∀ r, takeResults 1 stb.stack = some [r] → r ≠ 0 → (A.denote l1).geq (A.denote l2) := by
      intro cb stb hb
      have hldA := levelAddr_load4 mem l1 A.mem_ok (A.valid_bound l1 hl1)
      have hpre1 : byteEvalInstrs env 12 [.localGet 2, .i32Const 4, .i32Add, .i32Load 2 0, .localGet 1]
          { locals := locs, globals := gls, mem := mem, stack := [] } =
          .ok .normal { locals := locs, globals := gls, mem := mem, stack := [l2, mem.read32 (levelAddr l1 + 4)] } := by
        simp [byteEvalInstrs, byteEvalInstr, ha1, hl1', eff_add_zero, hldA]
      obtain ⟨f3, hf3, h3⟩ := byteEvalInstrs_det_prefix hpre1 hb
      obtain ⟨f4, st1, rfl, hc1, h4⟩ := byteEvalInstrs_call_cons_elim h3
      obtain ⟨_, hloc1, r1, A1, hstk1, hext1, hsound1⟩ :=
        hrec f4 locs gls mem A _ l2 [] .normal st1 (by omega) hva hl2 hc1
      rcases st1 with ⟨l1s, g1s, m1s, s1s⟩
      dsimp only at hloc1 hstk1; subst hloc1; subst hstk1
      rcases byteEvalInstrs_ifEmpty_elim h4 with ⟨hr1, f5, rfl, hret1⟩ | ⟨_, f5, rfl, hcont⟩
      · rcases hret1 with ⟨_, h0 | h0, _⟩ | ⟨rfl, h0⟩ | ⟨_, rfl, h0⟩
        · obtain ⟨hc, _⟩ := byteEvalInstrs_const_ret_elim h0; cases hc
        · obtain ⟨hc, _⟩ := byteEvalInstrs_const_ret_elim h0; cases hc
        · obtain ⟨_, rfl⟩ := byteEvalInstrs_const_ret_elim h0
          refine ⟨rfl, A1, hext1, fun _ _ _ => ?_⟩
          rw [hden1]; exact MathLevel.geq_max_left (Or.inl (by rw [← hda]; exact hsound1 hr1))
        · obtain ⟨hc, _⟩ := byteEvalInstrs_const_ret_elim h0; cases hc
      · obtain ⟨hl1_1, hd1_1⟩ := hext1 l1 hl1
        obtain ⟨hl2_1, hd2_1⟩ := hext1 l2 hl2
        have hsp1 := A1.node_spec l1 hl1_1; rw [hd1_1, hden1] at hsp1
        have hldB := levelAddr_load8 m1s l1 A1.mem_ok (A1.valid_bound l1 hl1_1)
        have hpre2 : byteEvalInstrs env 12 [.localGet 2, .i32Const 8, .i32Add, .i32Load 2 0, .localGet 1]
            { locals := l1s, globals := g1s, mem := m1s, stack := [] } =
            .ok .normal { locals := l1s, globals := g1s, mem := m1s, stack := [l2, m1s.read32 (levelAddr l1 + 8)] } := by
          simp [byteEvalInstrs, byteEvalInstr, ha1, hl1', eff_add_zero, hldB]
        obtain ⟨f6, hf6, h6⟩ := byteEvalInstrs_det_prefix hpre2 hcont
        obtain ⟨f7, st2, rfl, hc2, h7⟩ := byteEvalInstrs_call_cons_elim h6
        obtain ⟨_, _, r2, A2, hstk2, hext2, hsound2⟩ :=
          hrec f7 l1s g1s m1s A1 _ l2 [] .normal st2 (by omega) hsp1.2.2.1 hl2_1 hc2
        obtain ⟨rfl, rfl⟩ := byteEvalInstrs_ret_elim h7
        refine ⟨rfl, A2, hext1.trans hext2, fun r htk hne => ?_⟩
        rw [hstk2] at htk; simp only [takeResults, Option.some.injEq, List.cons.injEq, and_true] at htk
        subst htk
        rw [hden1]
        exact MathLevel.geq_max_left (Or.inr (by rw [← hsp1.2.2.2.2, ← hd2_1]; exact hsound2 hne))
    rcases hthen with ⟨_, hb | hb, _⟩ | ⟨rfl, hb⟩ | ⟨_, rfl, hb⟩
    · obtain ⟨hc, _⟩ := hbody hb; cases hc
    · obtain ⟨hc, _⟩ := hbody hb; cases hc
    · obtain ⟨_, A', hext, hsound⟩ := hbody hb; exact Or.inr ⟨rfl, A', hext, hsound⟩
    · obtain ⟨hc, _⟩ := hbody hb; cases hc
  · have hpreB : byteEvalInstrs env 10 [.localGet 4, .i32Const 3, .i32Eq]
        { locals := locs, globals := gls, mem := mem, stack := [] } =
        .ok .normal { locals := locs, globals := gls, mem := mem, stack := [boolToU32 (tagOf (A.denote l1) == 3)] } := by
      simp [byteEvalInstrs, byteEvalInstr, ht1]
    obtain ⟨f3, hf3, h3⟩ := byteEvalInstrs_det_prefix hpreB helse
    rcases byteEvalInstrs_ifEmpty_elim h3 with ⟨hc3, f4, rfl, hthen3⟩ | ⟨_, f4, rfl, helse3⟩
    · have ht1' : tagOf (A.denote l1) = 3 := beq_iff_eq.mp ((boolToU32_ne_zero_iff _).mp hc3)
      obtain ⟨x1, y1, hden1, _, hvy1, _, hdy1⟩ := A.imax_children hl1 ht1'
      have hldY := levelAddr_load8 mem l1 A.mem_ok (A.valid_bound l1 hl1)
      have hpreY : byteEvalInstrs env 12 [.localGet 2, .i32Const 8, .i32Add, .i32Load 2 0, .localGet 1]
          { locals := locs, globals := gls, mem := mem, stack := [] } =
          .ok .normal { locals := locs, globals := gls, mem := mem, stack := [l2, mem.read32 (levelAddr l1 + 8)] } := by
        simp [byteEvalInstrs, byteEvalInstr, ha1, hl1', eff_add_zero, hldY]
      rcases hthen3 with ⟨_, hb | hb, _⟩ | ⟨rfl, hb⟩ | ⟨_, rfl, hb⟩
      · obtain ⟨f5, _, h5⟩ := byteEvalInstrs_det_prefix hpreY hb
        obtain ⟨_, _, rfl, _, hret⟩ := byteEvalInstrs_call_cons_elim h5
        obtain ⟨hc, _⟩ := byteEvalInstrs_ret_elim hret; cases hc
      · obtain ⟨f5, _, h5⟩ := byteEvalInstrs_det_prefix hpreY hb
        obtain ⟨_, _, rfl, _, hret⟩ := byteEvalInstrs_call_cons_elim h5
        obtain ⟨hc, _⟩ := byteEvalInstrs_ret_elim hret; cases hc
      · obtain ⟨f5, hf5, h5⟩ := byteEvalInstrs_det_prefix hpreY hb
        obtain ⟨f6, st1, rfl, hcY, hret⟩ := byteEvalInstrs_call_cons_elim h5
        obtain ⟨_, _, r1, A1, hstk1, hext1, hsound1⟩ :=
          hrec f6 locs gls mem A _ l2 [] .normal st1 (by omega) hvy1 hl2 hcY
        obtain ⟨_, rfl⟩ := byteEvalInstrs_ret_elim hret
        refine Or.inr ⟨rfl, A1, hext1, fun r htk hne => ?_⟩
        rw [hstk1] at htk; simp only [takeResults, Option.some.injEq, List.cons.injEq, and_true] at htk
        subst htk
        rw [hden1]; exact MathLevel.geq_imax_left (by rw [← hdy1]; exact hsound1 hne)
      · obtain ⟨f5, _, h5⟩ := byteEvalInstrs_det_prefix hpreY hb
        obtain ⟨_, _, rfl, _, hret⟩ := byteEvalInstrs_call_cons_elim h5
        obtain ⟨hc, _⟩ := byteEvalInstrs_ret_elim hret; cases hc
    · obtain ⟨rfl, rfl⟩ := byteEvalInstrs_nil_elim helse3
      exact Or.inl ⟨rfl, rfl, ⟨hl0, hl1', ha1, ha2, ht1, ht2⟩, A, ArenaExtends.refl A⟩


end Proofs.LevelOrder
