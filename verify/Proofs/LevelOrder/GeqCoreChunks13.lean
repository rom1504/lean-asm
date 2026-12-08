import Proofs.LevelOrder.BaseOffset

namespace Proofs.LevelOrder

open Wasm Kernel Generated Generated.Deep Proofs.LevelZero Proofs.LevelAlgebra

theorem geqCoreChunk1_sound {env : ModuleEnv} {fuel : Nat}
    {l1 l2 : UInt32} {gls : Nat → UInt32} {mem : ByteMem} (A : LevelArena mem)
    {ctrl : Control} {st' : ByteState}
    (hl1 : A.valid l1) (hl2 : A.valid l2)
    (h : byteEvalInstrs env fuel geqCoreChunk1
      { locals := initLocals [l1, l2], globals := gls, mem := mem, stack := [] } = .ok ctrl st') :
    ChunkPost A l1 l2 ctrl st' := by
  by_cases heq : l1 = l2
  · subst heq
    have hdet : byteEvalInstrs env 20 geqCoreChunk1
        { locals := initLocals [l1, l1], globals := gls, mem := mem, stack := [] } =
        .ok .ret { locals := initLocals [l1, l1], globals := gls, mem := mem, stack := [1] } := by
      unfold geqCoreChunk1
      simp only [byteEvalInstrs, byteEvalInstr, initLocals, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some, beq_self_eq_true, boolToU32_ne_zero, ↓reduceIte]
    obtain ⟨rfl, rfl⟩ := byteEvalInstrs_det h hdet
    exact Or.inr ⟨rfl, A, ArenaExtends.refl A, fun _ _ _ => MathLevel.geq_refl _⟩
  · by_cases hz : l2 = 0
    · subst hz
      have hbeqF : (l1 == 0) = false := beq_eq_false_iff_ne.mpr heq
      have hdet : byteEvalInstrs env 20 geqCoreChunk1
          { locals := initLocals [l1, 0], globals := gls, mem := mem, stack := [] } =
          .ok .ret { locals := initLocals [l1, 0], globals := gls, mem := mem, stack := [1] } := by
        unfold geqCoreChunk1
        simp only [byteEvalInstrs, byteEvalInstr, initLocals, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some, hbeqF, beq_self_eq_true,
          boolToU32_ne_zero, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨rfl, rfl⟩ := byteEvalInstrs_det h hdet
      have hden0 : A.denote 0 = .zero := (A.zero_iff 0 hl2).mpr rfl
      exact Or.inr ⟨rfl, A, ArenaExtends.refl A, fun _ _ _ => by rw [hden0]; exact MathLevel.geq_zero _⟩
    · have hbeqF : (l1 == l2) = false := beq_eq_false_iff_ne.mpr heq
      have hzF : (l2 == 0) = false := beq_eq_false_iff_ne.mpr hz
      have hld1 : mem.load32 ((0x05000000 : UInt32) + (l1 <<< (4 &&& 31))) = some (mem.read32 (levelAddr l1)) :=
        levelAddr_load0 mem l1 A.mem_ok (A.valid_bound l1 hl1)
      have hld2 : mem.load32 ((0x05000000 : UInt32) + (l2 <<< (4 &&& 31))) = some (mem.read32 (levelAddr l2)) :=
        levelAddr_load0 mem l2 A.mem_ok (A.valid_bound l2 hl2)
      let locsFinal := setAt (setAt (setAt (setAt (initLocals [l1, l2]) 2 (levelAddr l1)) 3 (levelAddr l2))
        4 (mem.read32 (levelAddr l1))) 5 (mem.read32 (levelAddr l2))
      have hdet : byteEvalInstrs env 35 geqCoreChunk1
          { locals := initLocals [l1, l2], globals := gls, mem := mem, stack := [] } =
          .ok .normal { locals := locsFinal, globals := gls, mem := mem, stack := [] } := by
        unfold geqCoreChunk1
        simp only [byteEvalInstrs, byteEvalInstr, initLocals, setAt, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some, hbeqF, hzF, beq_self_eq_true, Nat.reduceBEq,
          boolToU32_ne_zero, Bool.false_eq_true, ↓reduceIte, eff_add_zero, hld1, hld2]
        rfl
      obtain ⟨rfl, rfl⟩ := byteEvalInstrs_det h hdet
      left
      refine ⟨rfl, rfl, ?_, A, ArenaExtends.refl A⟩
      refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
      · exact A.read_tag hl1
      · exact A.read_tag hl2

/-- Soundness of Chunk 2 of `$level_is_geq_core` (`Succ/Succ` stripping + `Max` right-split). -/
theorem geqCoreChunk2_sound {env : ModuleEnv} {fuelBound fuel : Nat}
    (hrec : GeqCoreCallHyp env fuelBound)
    {l1 l2 : UInt32} {locs gls : Nat → UInt32} {mem : ByteMem} (A : LevelArena mem)
    {ctrl : Control} {st' : ByteState}
    (hf : fuel ≤ fuelBound) (hl1 : A.valid l1) (hl2 : A.valid l2)
    (hcl : CoreLocs l1 l2 (A.denote l1) (A.denote l2) locs)
    (h : byteEvalInstrs env fuel geqCoreChunk2 { locals := locs, globals := gls, mem := mem, stack := [] } = .ok ctrl st') :
    ChunkPost A l1 l2 ctrl st' := by
  obtain ⟨hl0, hl1', ha1, ha2, ht1, ht2⟩ := hcl
  let partB : List Instr := [
    .localGet 5, .i32Const 2, .i32Eq,
    .ifElse .empty [
      .localGet 0, .localGet 3, .i32Const 4, .i32Add, .i32Load 2 0,
      .call Deep.FuncId.level_is_geq_core, .i32Eqz,
      .ifElse .empty [.i32Const 0, .ret] [],
      .localGet 0, .localGet 3, .i32Const 8, .i32Add, .i32Load 2 0,
      .call Deep.FuncId.level_is_geq_core, .ret
    ] []
  ]
  have hpreA : byteEvalInstrs env 15 [.localGet 4, .i32Const 1, .i32Eq, .localGet 5, .i32Const 1, .i32Eq, .i32And]
      { locals := locs, globals := gls, mem := mem, stack := [] } =
      .ok .normal { locals := locs, globals := gls, mem := mem, stack := [boolToU32 (tagOf (A.denote l1) == 1) &&& boolToU32 (tagOf (A.denote l2) == 1)] } := by
    simp [byteEvalInstrs, byteEvalInstr, ht1, ht2]
  have hA : byteEvalInstrs env fuel
      ([.localGet 4, .i32Const 1, .i32Eq, .localGet 5, .i32Const 1, .i32Eq, .i32And] ++
        ([.ifElse .empty [
          .localGet 2, .i32Const 4, .i32Add, .i32Load 2 0,
          .localGet 3, .i32Const 4, .i32Add, .i32Load 2 0,
          .call Deep.FuncId.level_is_geq_core, .ret
        ] []] ++ partB))
      { locals := locs, globals := gls, mem := mem, stack := [] } = .ok ctrl st' := h
  obtain ⟨f1, hf1, h1⟩ := byteEvalInstrs_det_prefix hpreA hA
  rcases byteEvalInstrs_ifEmpty_elim h1 with ⟨hcond, f2, rfl, hthen⟩ | ⟨_, f2, rfl, helse⟩
  · obtain ⟨h1eq, h2eq⟩ := (u32_and_bool_ne_zero _ _).mp hcond
    have ht1' : tagOf (A.denote l1) = 1 := beq_iff_eq.mp h1eq
    have ht2' : tagOf (A.denote l2) = 1 := beq_iff_eq.mp h2eq
    obtain ⟨i1, hden1, hv1, hd1⟩ := A.succ_child hl1 ht1'
    obtain ⟨i2, hden2, hv2, hd2⟩ := A.succ_child hl2 ht2'
    have hld1 := levelAddr_load4 mem l1 A.mem_ok (A.valid_bound l1 hl1)
    have hld2 := levelAddr_load4 mem l2 A.mem_ok (A.valid_bound l2 hl2)
    have hpreLoad : byteEvalInstrs env 15
        [.localGet 2, .i32Const 4, .i32Add, .i32Load 2 0, .localGet 3, .i32Const 4, .i32Add, .i32Load 2 0]
        { locals := locs, globals := gls, mem := mem, stack := [] } =
        .ok .normal { locals := locs, globals := gls, mem := mem, stack := [mem.read32 (levelAddr l2 + 4), mem.read32 (levelAddr l1 + 4)] } := by
      simp [byteEvalInstrs, byteEvalInstr, ha1, ha2, eff_add_zero, hld1, hld2]
    rcases hthen with ⟨st1, htb | htb, _⟩ | ⟨rfl, htb⟩ | ⟨d, rfl, htb⟩
    · obtain ⟨f3, hf3, hcall⟩ := byteEvalInstrs_det_prefix hpreLoad htb
      obtain ⟨f4, st2, rfl, hc, hret⟩ := byteEvalInstrs_call_cons_elim hcall
      obtain ⟨hcr, _⟩ := byteEvalInstrs_ret_elim hret; cases hcr
    · obtain ⟨f3, hf3, hcall⟩ := byteEvalInstrs_det_prefix hpreLoad htb
      obtain ⟨f4, st2, rfl, hc, hret⟩ := byteEvalInstrs_call_cons_elim hcall
      obtain ⟨hcr, _⟩ := byteEvalInstrs_ret_elim hret; cases hcr
    · obtain ⟨f3, hf3, hcall⟩ := byteEvalInstrs_det_prefix hpreLoad htb
      obtain ⟨f4, st2, rfl, hc, hret⟩ := byteEvalInstrs_call_cons_elim hcall
      obtain ⟨_, _, res, A', hstk2, hext, hsound⟩ := hrec f4 locs gls mem A _ _ [] .normal st2 (by omega) hv1 hv2 hc
      obtain ⟨_, rfl⟩ := byteEvalInstrs_ret_elim hret
      refine Or.inr ⟨rfl, A', hext, fun r htk hne => ?_⟩
      rw [hstk2] at htk; simp only [takeResults, Option.some.injEq, List.cons.injEq, and_true] at htk
      subst htk
      rw [hden1, hden2]
      exact MathLevel.geq_succ_succ (by rw [← hd1, ← hd2]; exact hsound hne)
    · obtain ⟨f3, hf3, hcall⟩ := byteEvalInstrs_det_prefix hpreLoad htb
      obtain ⟨f4, st2, rfl, hc, hret⟩ := byteEvalInstrs_call_cons_elim hcall
      obtain ⟨hcr, _⟩ := byteEvalInstrs_ret_elim hret; cases hcr
  · have hpreB : byteEvalInstrs env 10 [.localGet 5, .i32Const 2, .i32Eq]
        { locals := locs, globals := gls, mem := mem, stack := [] } =
        .ok .normal { locals := locs, globals := gls, mem := mem, stack := [boolToU32 (tagOf (A.denote l2) == 2)] } := by
      simp [byteEvalInstrs, byteEvalInstr, ht2]
    obtain ⟨f3, hf3, h3⟩ := byteEvalInstrs_det_prefix hpreB helse
    rcases byteEvalInstrs_ifEmpty_elim h3 with ⟨hcond2, f4, rfl, hthen2⟩ | ⟨_, f4, rfl, helse2⟩
    · have ht2' : tagOf (A.denote l2) = 2 := beq_iff_eq.mp ((boolToU32_ne_zero_iff _).mp hcond2)
      obtain ⟨a, b, hden2, hva, hvb, hda, hdb⟩ := A.max_children hl2 ht2'
      have hldA := levelAddr_load4 mem l2 A.mem_ok (A.valid_bound l2 hl2)
      have hpre1 : byteEvalInstrs env 12 [.localGet 0, .localGet 3, .i32Const 4, .i32Add, .i32Load 2 0]
          { locals := locs, globals := gls, mem := mem, stack := [] } =
          .ok .normal { locals := locs, globals := gls, mem := mem, stack := [mem.read32 (levelAddr l2 + 4), l1] } := by
        simp [byteEvalInstrs, byteEvalInstr, hl0, ha2, eff_add_zero, hldA]
      have hbody : ∀ {cb stb},
          byteEvalInstrs env f4 [
            .localGet 0, .localGet 3, .i32Const 4, .i32Add, .i32Load 2 0,
            .call Deep.FuncId.level_is_geq_core, .i32Eqz,
            .ifElse .empty [.i32Const 0, .ret] [],
            .localGet 0, .localGet 3, .i32Const 8, .i32Add, .i32Load 2 0,
            .call Deep.FuncId.level_is_geq_core, .ret
          ] { locals := locs, globals := gls, mem := mem, stack := [] } = .ok cb stb →
          cb = .ret ∧ ∃ A' : LevelArena stb.mem, ArenaExtends A A' ∧
            ∀ r, takeResults 1 stb.stack = some [r] → r ≠ 0 → (A.denote l1).geq (A.denote l2) := by
        intro cb stb hb
        obtain ⟨f5, hf5, h5⟩ := byteEvalInstrs_det_prefix hpre1 hb
        obtain ⟨f6, st1, rfl, hc1, h6⟩ := byteEvalInstrs_call_cons_elim h5
        obtain ⟨_, hloc1, r1, A1, hstk1, hext1, hsound1⟩ :=
          hrec f6 locs gls mem A l1 _ [] .normal st1 (by omega) hl1 hva hc1
        have hstepEqz : ∀ f, byteEvalInstr env (f + 1) .i32Eqz st1 =
            .ok .normal { st1 with stack := [boolToU32 (r1 == 0)] } := by
          intro f; simp [byteEvalInstr, hstk1]
        obtain ⟨f7, rfl, h7⟩ := byteEvalInstrs_step hstepEqz h6
        rcases byteEvalInstrs_ifEmpty_elim h7 with ⟨hc0, f8, hf8, hret0⟩ | ⟨hc0, f8, hf8, hcont⟩
        · rcases hret0 with ⟨_, h0 | h0, _⟩ | ⟨rfl, h0⟩ | ⟨_, rfl, h0⟩
          · obtain ⟨hcr, _⟩ := byteEvalInstrs_const_ret_elim h0; cases hcr
          · obtain ⟨hcr, _⟩ := byteEvalInstrs_const_ret_elim h0; cases hcr
          · obtain ⟨_, rfl⟩ := byteEvalInstrs_const_ret_elim h0
            exact ⟨rfl, A1, hext1, fun r htk hne => by
              simp only [takeResults, Option.some.injEq, List.cons.injEq, and_true] at htk
              exact absurd htk.symm hne⟩
          · obtain ⟨hcr, _⟩ := byteEvalInstrs_const_ret_elim h0; cases hcr
        · have hr1ne : r1 ≠ 0 := beq_eq_false_iff_ne.mp ((boolToU32_eq_zero_iff _).mp hc0)
          have hgeqA : (A.denote l1).geq a := by rw [← hda]; exact hsound1 hr1ne
          obtain ⟨hl1_1, hden1_1⟩ := hext1 l1 hl1
          obtain ⟨hl2_1, hden2_1⟩ := hext1 l2 hl2
          have hspec2 := A1.node_spec l2 hl2_1
          rw [hden2_1, hden2] at hspec2
          have hvb1 : A1.valid (st1.mem.read32 (levelAddr l2 + 8)) := hspec2.2.2.1
          have hdb1 : A1.denote (st1.mem.read32 (levelAddr l2 + 8)) = b := hspec2.2.2.2.2
          have hldB := levelAddr_load8 st1.mem l2 A1.mem_ok (A1.valid_bound l2 hl2_1)
          have hpre2 : byteEvalInstrs env 12 [.localGet 0, .localGet 3, .i32Const 8, .i32Add, .i32Load 2 0]
              { locals := st1.locals, globals := st1.globals, mem := st1.mem, stack := [] } =
              .ok .normal { locals := st1.locals, globals := st1.globals, mem := st1.mem, stack := [st1.mem.read32 (levelAddr l2 + 8), l1] } := by
            simp [byteEvalInstrs, byteEvalInstr, hloc1, hl0, ha2, eff_add_zero, hldB]
          obtain ⟨f9, hf9, h9⟩ := byteEvalInstrs_det_prefix hpre2 hcont
          obtain ⟨f10, st2, rfl, hc2, h10⟩ := byteEvalInstrs_call_cons_elim h9
          obtain ⟨_, _, r2, A2, hstk2, hext2, hsound2⟩ :=
            hrec f10 st1.locals st1.globals st1.mem A1 l1 _ [] .normal st2 (by omega) hl1_1 hvb1 hc2
          obtain ⟨rfl, rfl⟩ := byteEvalInstrs_ret_elim h10
          refine ⟨rfl, A2, hext1.trans hext2, fun r htk hne => ?_⟩
          rw [hstk2] at htk; simp only [takeResults, Option.some.injEq, List.cons.injEq, and_true] at htk
          subst htk
          have hgeqB : (A.denote l1).geq b := by
            rw [← hden1_1, ← hdb1]; exact hsound2 hne
          rw [hden2]
          exact (MathLevel.geq_max_right_iff _ a b).mpr ⟨hgeqA, hgeqB⟩
      rcases hthen2 with ⟨st1, htb | htb, _⟩ | ⟨rfl, htb⟩ | ⟨d, rfl, htb⟩
      · obtain ⟨hc, _⟩ := hbody htb; cases hc
      · obtain ⟨hc, _⟩ := hbody htb; cases hc
      · obtain ⟨_, A', hext, hsound⟩ := hbody htb
        exact Or.inr ⟨rfl, A', hext, hsound⟩
      · obtain ⟨hc, _⟩ := hbody htb; cases hc
    · obtain ⟨rfl, rfl⟩ := byteEvalInstrs_nil_elim helse2
      exact Or.inl ⟨rfl, rfl, ⟨hl0, hl1', ha1, ha2, ht1, ht2⟩, A, ArenaExtends.refl A⟩

/-- Soundness of Chunk 3 of `$level_is_geq_core` (Wave 13 `Succ^o2(max(a, b))` right-distribution rule!). -/
theorem geqCoreChunk3_sound {env : ModuleEnv} (H : LevelOrderEnv env) {fuelBound fuel : Nat}
    (hrec : GeqCoreCallHyp env fuelBound)
    {l1 l2 : UInt32} {locs gls : Nat → UInt32} {mem : ByteMem} (A : LevelArena mem)
    {ctrl : Control} {st' : ByteState}
    (hf : fuel ≤ fuelBound) (hl1 : A.valid l1) (hl2 : A.valid l2)
    (hcl : CoreLocs l1 l2 (A.denote l1) (A.denote l2) locs)
    (h : byteEvalInstrs env fuel geqCoreChunk3 { locals := locs, globals := gls, mem := mem, stack := [] } = .ok ctrl st') :
    ChunkPost A l1 l2 ctrl st' := by
  obtain ⟨hl0, hl1', ha1, ha2, ht1, ht2⟩ := hcl
  have hpre : byteEvalInstrs env 10 [.localGet 5, .i32Const 1, .i32Eq]
      { locals := locs, globals := gls, mem := mem, stack := [] } =
      .ok .normal { locals := locs, globals := gls, mem := mem, stack := [boolToU32 (tagOf (A.denote l2) == 1)] } := by
    simp [byteEvalInstrs, byteEvalInstr, ht2]
  obtain ⟨f1, hf1, h1⟩ := byteEvalInstrs_det_prefix hpre h
  rcases byteEvalInstrs_ifEmpty_elim h1 with ⟨hcond, f2, rfl, hthen⟩ | ⟨_, f2, rfl, helse⟩
  · have hbody : ∀ {cb stb},
        byteEvalInstrs env f2 [
          .localGet 1, .call Generated.FuncId.level_get_base, .localSet 7,
          .i32Const 0x05000000, .localGet 7, .i32Const 4, .i32Shl, .i32Add, .localSet 10,
          .localGet 10, .i32Load 2 0, .i32Const 2, .i32Eq,
          .ifElse .empty [
            .localGet 1, .call Generated.FuncId.level_get_offset, .localSet 9,
            .localGet 0,
            .localGet 10, .i32Const 4, .i32Add, .i32Load 2 0, .localGet 9, .call Deep.FuncId.level_mk_succ_n,
            .call Deep.FuncId.level_is_geq_core, .i32Eqz,
            .ifElse .empty [.i32Const 0, .ret] [],
            .localGet 0,
            .localGet 10, .i32Const 8, .i32Add, .i32Load 2 0, .localGet 9, .call Deep.FuncId.level_mk_succ_n,
            .call Deep.FuncId.level_is_geq_core, .ret
          ] []
        ] { locals := locs, globals := gls, mem := mem, stack := [] } = .ok cb stb →
        (cb = .normal ∧ stb.stack = [] ∧ CoreLocs l1 l2 (A.denote l1) (A.denote l2) stb.locals ∧
          ∃ A' : LevelArena stb.mem, ArenaExtends A A') ∨
        (cb = .ret ∧ ∃ A' : LevelArena stb.mem, ArenaExtends A A' ∧
          ∀ r, takeResults 1 stb.stack = some [r] → r ≠ 0 → (A.denote l1).geq (A.denote l2)) := by
      intro cb stb hb
      have hstep0 : ∀ f, byteEvalInstr env (f + 1) (.localGet 1)
          { locals := locs, globals := gls, mem := mem, stack := [] } =
          .ok .normal { locals := locs, globals := gls, mem := mem, stack := [l2] } := by
        intro f; simp [byteEvalInstr, hl1']
      obtain ⟨f3, rfl, h3⟩ := byteEvalInstrs_step hstep0 hb
      obtain ⟨f4, st1, hf4, hcBase, h4⟩ := byteEvalInstrs_call_cons_elim h3
      obtain ⟨_, hloc1, hgl1, hmem1, b2, hstk1, hvb2, hdb2⟩ :=
        eval_level_get_base_call_sound H.h_get_base A hl2 hcBase
      have hldB2 := levelAddr_load0 mem b2 A.mem_ok (A.valid_bound b2 hvb2)
      let locs2 := setAt (setAt locs 7 b2) 10 (levelAddr b2)
      have hpreAddr : byteEvalInstrs env 20
          [.localSet 7, .i32Const 0x05000000, .localGet 7, .i32Const 4, .i32Shl, .i32Add, .localSet 10,
           .localGet 10, .i32Load 2 0, .i32Const 2, .i32Eq] st1 =
          .ok .normal { locals := locs2, globals := gls, mem := mem, stack := [boolToU32 (mem.read32 (levelAddr b2) == 2)] } := by
        rcases st1 with ⟨l1s, g1s, m1s, s1s⟩
        dsimp only at hloc1 hgl1 hmem1 hstk1
        subst hloc1; subst hgl1; subst hmem1; subst hstk1
        have hldB2' : m1s.load32 ((0x05000000 : UInt32) + (b2 <<< (4 &&& 31))) = some (m1s.read32 (levelAddr b2)) := hldB2
        simp only [byteEvalInstrs, byteEvalInstr, setAt, beq_self_eq_true, ↓reduceIte, eff_add_zero, hldB2']
        rfl
      obtain ⟨f5, hf5, h5⟩ := byteEvalInstrs_det_prefix hpreAddr h4
      rcases byteEvalInstrs_ifEmpty_elim h5 with ⟨hmaxCond, f6, rfl, hmaxThen⟩ | ⟨_, f6, rfl, hmaxElse⟩
      · have htB2 : tagOf (A.denote b2) = 2 := by
          rw [← A.read_tag hvb2]
          exact beq_iff_eq.mp ((boolToU32_ne_zero_iff _).mp hmaxCond)
        obtain ⟨a, b, hdenB2, hva, hvb, hda, hdb⟩ := A.max_children hvb2 htB2
        have hinner : ∀ {ci sti},
            byteEvalInstrs env f6 [
              .localGet 1, .call Generated.FuncId.level_get_offset, .localSet 9,
              .localGet 0,
              .localGet 10, .i32Const 4, .i32Add, .i32Load 2 0, .localGet 9, .call Deep.FuncId.level_mk_succ_n,
              .call Deep.FuncId.level_is_geq_core, .i32Eqz,
              .ifElse .empty [.i32Const 0, .ret] [],
              .localGet 0,
              .localGet 10, .i32Const 8, .i32Add, .i32Load 2 0, .localGet 9, .call Deep.FuncId.level_mk_succ_n,
              .call Deep.FuncId.level_is_geq_core, .ret
            ] { locals := locs2, globals := gls, mem := mem, stack := [] } = .ok ci sti →
            ci = .ret ∧ ∃ A' : LevelArena sti.mem, ArenaExtends A A' ∧
              ∀ r, takeResults 1 sti.stack = some [r] → r ≠ 0 → (A.denote l1).geq (A.denote l2) := by
          intro ci sti hi
          have hstepL1 : ∀ f, byteEvalInstr env (f + 1) (.localGet 1)
              { locals := locs2, globals := gls, mem := mem, stack := [] } =
              .ok .normal { locals := locs2, globals := gls, mem := mem, stack := [l2] } := by
            intro f; simp [byteEvalInstr, locs2, setAt, hl1']
          obtain ⟨f7, rfl, h7⟩ := byteEvalInstrs_step hstepL1 hi
          obtain ⟨f8, stOff, hf8, hcOff, h8⟩ := byteEvalInstrs_call_cons_elim h7
          obtain ⟨_, hlocO, hglO, hmemO, o2, hstkO, ho2⟩ :=
            eval_level_get_offset_call_sound H.h_get_offset A hl2 hcOff
          let locs3 := setAt locs2 9 o2
          have hldA := levelAddr_load4 mem b2 A.mem_ok (A.valid_bound b2 hvb2)
          have hpreSucc1 : byteEvalInstrs env 15
              [.localSet 9, .localGet 0, .localGet 10, .i32Const 4, .i32Add, .i32Load 2 0, .localGet 9] stOff =
              .ok .normal { locals := locs3, globals := gls, mem := mem, stack := [o2, mem.read32 (levelAddr b2 + 4), l1] } := by
            rcases stOff with ⟨lo, go, mo, so⟩
            dsimp only at hlocO hglO hmemO hstkO
            subst hlocO; subst hglO; subst hmemO; subst hstkO
            simp [byteEvalInstrs, byteEvalInstr, locs3, locs2, setAt, hl0, eff_add_zero, hldA]
          obtain ⟨f9, hf9, h9⟩ := byteEvalInstrs_det_prefix hpreSucc1 h8
          obtain ⟨f10, stS1, rfl, hcS1, h10⟩ := byteEvalInstrs_call_cons_elim h9
          obtain ⟨_, hlocS1, sa, A1, hstkS1, hext1, hvSa, hdSa⟩ :=
            H.h_mk_succ_n f10 locs3 gls mem A _ o2 [l1] .normal stS1 hva hcS1
          obtain ⟨hl1_1, hd1_1⟩ := hext1 l1 hl1
          obtain ⟨f11, stG1, rfl, hcG1, h11⟩ := byteEvalInstrs_call_cons_elim h10
          obtain ⟨_, hlocG1, r1, A2, hstkG1, hext2, hsound1⟩ :=
            hrec f11 stS1.locals stS1.globals stS1.mem A1 l1 sa [] .normal stG1 (by omega) hl1_1 hvSa (by
              rw [← hstkS1]; exact hcG1)
          have hstepEqz : ∀ f, byteEvalInstr env (f + 1) .i32Eqz stG1 =
              .ok .normal { stG1 with stack := [boolToU32 (r1 == 0)] } := by
            intro f; simp [byteEvalInstr, hstkG1]
          obtain ⟨f12, rfl, h12⟩ := byteEvalInstrs_step hstepEqz h11
          rcases byteEvalInstrs_ifEmpty_elim h12 with ⟨hc0, f13, hf13, hret0⟩ | ⟨hc0, f13, hf13, hcont⟩
          · rcases hret0 with ⟨_, h0 | h0, _⟩ | ⟨rfl, h0⟩ | ⟨_, rfl, h0⟩
            · obtain ⟨hcr, _⟩ := byteEvalInstrs_const_ret_elim h0; cases hcr
            · obtain ⟨hcr, _⟩ := byteEvalInstrs_const_ret_elim h0; cases hcr
            · obtain ⟨_, rfl⟩ := byteEvalInstrs_const_ret_elim h0
              exact ⟨rfl, A2, hext1.trans hext2, fun r htk hne => by
                simp only [takeResults, Option.some.injEq, List.cons.injEq, and_true] at htk
                exact absurd htk.symm hne⟩
            · obtain ⟨hcr, _⟩ := byteEvalInstrs_const_ret_elim h0; cases hcr
          · have hr1ne : r1 ≠ 0 := beq_eq_false_iff_ne.mp ((boolToU32_eq_zero_iff _).mp hc0)
            have hgeqA : (A.denote l1).geq (a.addSucc o2.toNat) := by
              rw [← hd1_1, ← hda, ← hdSa]; exact hsound1 hr1ne
            have hext12 : ArenaExtends A A2 := hext1.trans hext2
            obtain ⟨hl1_2, hd1_2⟩ := hext12 l1 hl1
            obtain ⟨hvb2_2, hdb2_2⟩ := hext12 b2 hvb2
            have hspecB2 := A2.node_spec b2 hvb2_2
            rw [hdb2_2, hdenB2] at hspecB2
            have hvb_2 : A2.valid (stG1.mem.read32 (levelAddr b2 + 8)) := hspecB2.2.2.1
            have hdb_2 : A2.denote (stG1.mem.read32 (levelAddr b2 + 8)) = b := hspecB2.2.2.2.2
            have hldB := levelAddr_load8 stG1.mem b2 A2.mem_ok (A2.valid_bound b2 hvb2_2)
            have hpreSucc2 : byteEvalInstrs env 15
                [.localGet 0, .localGet 10, .i32Const 8, .i32Add, .i32Load 2 0, .localGet 9]
                { locals := stG1.locals, globals := stG1.globals, mem := stG1.mem, stack := [] } =
                .ok .normal { locals := stG1.locals, globals := stG1.globals, mem := stG1.mem, stack := [o2, stG1.mem.read32 (levelAddr b2 + 8), l1] } := by
              simp [byteEvalInstrs, byteEvalInstr, hlocG1, hlocS1, locs3, locs2, setAt, hl0, eff_add_zero, hldB]
            obtain ⟨f14, hf14, h14⟩ := byteEvalInstrs_det_prefix hpreSucc2 hcont
            obtain ⟨f15, stS2, rfl, hcS2, h15⟩ := byteEvalInstrs_call_cons_elim h14
            obtain ⟨_, hlocS2, sb, A3, hstkS2, hext3, hvSb, hdSb⟩ :=
              H.h_mk_succ_n f15 stG1.locals stG1.globals stG1.mem A2 _ o2 [l1] .normal stS2 hvb_2 hcS2
            obtain ⟨hl1_3, hd1_3⟩ := hext3 l1 hl1_2
            obtain ⟨f16, stG2, rfl, hcG2, h16⟩ := byteEvalInstrs_call_cons_elim h15
            obtain ⟨_, _, r2, A4, hstkG2, hext4, hsound2⟩ :=
              hrec f16 stS2.locals stS2.globals stS2.mem A3 l1 sb [] .normal stG2 (by omega) hl1_3 hvSb (by
                rw [← hstkS2]; exact hcG2)
            obtain ⟨rfl, rfl⟩ := byteEvalInstrs_ret_elim h16
            refine ⟨rfl, A4, hext12.trans (hext3.trans hext4), fun r htk hne => ?_⟩
            rw [hstkG2] at htk; simp only [takeResults, Option.some.injEq, List.cons.injEq, and_true] at htk
            subst htk
            have hgeqB : (A.denote l1).geq (b.addSucc o2.toNat) := by
              rw [← hd1_2, ← hd1_3, ← hdb_2, ← hdSb]; exact hsound2 hne
            have hl2eq : A.denote l2 = (MathLevel.max a b).addSucc o2.toNat := by
              rw [MathLevel.eq_addSucc_base_offset (A.denote l2), ← hdb2, hdenB2, ho2]
            rw [hl2eq]
            exact (MathLevel.geq_addSucc_max_right_iff _ a b o2.toNat).mpr ⟨hgeqA, hgeqB⟩
        rcases hmaxThen with ⟨st1, hi | hi, _⟩ | ⟨rfl, hi⟩ | ⟨_, rfl, hi⟩
        · obtain ⟨hc, _⟩ := hinner hi; cases hc
        · obtain ⟨hc, _⟩ := hinner hi; cases hc
        · obtain ⟨_, A', hext, hsound⟩ := hinner hi
          exact Or.inr ⟨rfl, A', hext, hsound⟩
        · obtain ⟨hc, _⟩ := hinner hi; cases hc
      · obtain ⟨rfl, rfl⟩ := byteEvalInstrs_nil_elim hmaxElse
        left
        refine ⟨rfl, rfl, ?_, A, ArenaExtends.refl A⟩
        exact ⟨by simp [locs2, setAt, hl0], by simp [locs2, setAt, hl1'],
               by simp [locs2, setAt, ha1], by simp [locs2, setAt, ha2],
               by simp [locs2, setAt, ht1], by simp [locs2, setAt, ht2]⟩
    rcases hthen with ⟨st1, hb | hb, hrest⟩ | ⟨rfl, hb⟩ | ⟨_, rfl, hb⟩
    · rcases hbody hb with ⟨_, hstk1, hcl1, A1, hext1⟩ | ⟨hc, _⟩
      · obtain ⟨rfl, rfl⟩ := byteEvalInstrs_nil_elim hrest
        exact Or.inl ⟨rfl, hstk1, hcl1, A1, hext1⟩
      · cases hc
    · rcases hbody hb with ⟨hc, _⟩ | ⟨hc, _⟩ <;> cases hc
    · rcases hbody hb with ⟨hc, _⟩ | ⟨_, A', hext, hsound⟩
      · cases hc
      · exact Or.inr ⟨rfl, A', hext, hsound⟩
    · rcases hbody hb with ⟨hc, _⟩ | ⟨hc, _⟩ <;> cases hc
  · obtain ⟨rfl, rfl⟩ := byteEvalInstrs_nil_elim helse
    exact Or.inl ⟨rfl, rfl, ⟨hl0, hl1', ha1, ha2, ht1, ht2⟩, A, ArenaExtends.refl A⟩


end Proofs.LevelOrder
