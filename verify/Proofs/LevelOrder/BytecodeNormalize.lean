import Proofs.LevelOrder.BytecodeMaxImax

namespace Proofs.LevelOrder

open Wasm Kernel Generated Generated.Deep Proofs.LevelZero Proofs.LevelAlgebra

theorem LevelOrderBytecodeEnv.h_normalize {env : ModuleEnv} (H : LevelOrderBytecodeEnv env) :
    ∀ fuel locs gls mem (A : LevelArena mem) l rest ctrl st',
      A.valid l →
      byteEvalInstr env fuel (.call Deep.FuncId.level_normalize)
        { locals := locs, globals := gls, mem := mem, stack := l :: rest } = .ok ctrl st' →
      ctrl = .normal ∧ st'.locals = locs ∧
      ∃ (res : UInt32) (A' : LevelArena st'.mem),
        st'.stack = res :: rest ∧ ArenaExtends A A' ∧
        A'.valid res ∧ (A'.denote res).equiv (A.denote l) := by
  intro fuel
  refine Nat.strongRecOn fuel (fun fuel ih => ?_)
  · intro locs gls mem A l rest ctrl st' hl hcall
    obtain ⟨rfl, fsub, spec, body, args, cs, ctrlC, resSt, rv, hfsub, henv, hdec, hpop, hctrlC, hevC, htake, hstEq⟩ :=
      byteEvalInstr_call_elim hcall
    rw [H.h_normalize_code] at henv; cases henv
    rw [decode_level_normalize] at hdec; cases hdec
    simp only [popArgs, List.nil_append] at hpop; cases hpop
    by_cases hl0 : l = 0
    · subst hl0
      have hdet : byteEvalInstrs env 15 levelNormalizeInstrs
          { locals := initLocals [0], globals := gls, mem := mem, stack := [] } =
          .ok .ret { locals := initLocals [0], globals := gls, mem := mem, stack := [0] } := by
        unfold levelNormalizeInstrs
        simp [byteEvalInstrs, byteEvalInstr, initLocals, List.getD, boolToU32_ne_zero]
      obtain ⟨_, rfl⟩ := byteEvalInstrs_det hdet hevC
      simp only [takeResults, Option.some.injEq] at htake; subst htake
      rw [hstEq]
      exact ⟨rfl, rfl, 0, A, rfl, ArenaExtends.refl A, A.zero_valid, MathLevel.equiv_refl _⟩
    · have hl0F : (l == 0) = false := beq_eq_false_iff_ne.mpr hl0
      have hld0 := LevelArena.load32_tag A hl
      have hld4 := LevelArena.load32_a A hl
      have hld8 := LevelArena.load32_b A hl
      have htag := LevelArena.read_tag A hl
      have hshl4 : ((4 : UInt32) &&& 31) = 4 := by decide
      let locs2 := setAt (setAt (initLocals [l]) 1 (levelAddr l)) 2 (tagOf (A.denote l))
      cases hden : A.denote l with
      | zero =>
        exact absurd ((A.zero_iff l hl).mp hden) hl0
      | param p =>
        have hdet : byteEvalInstrs env 35 levelNormalizeInstrs
            { locals := initLocals [l], globals := gls, mem := mem, stack := [] } =
            .ok .ret { locals := locs2, globals := gls, mem := mem, stack := [l] } := by
          unfold levelNormalizeInstrs
          simp [byteEvalInstrs, byteEvalInstr, initLocals, List.getD, hl0F, boolToU32_ne_zero,
            hshl4, levelAddr_fold, locs2, setAt, eff_add_zero, hld0, htag, hden, tagOf]
        obtain ⟨_, rfl⟩ := byteEvalInstrs_det hdet hevC
        simp only [takeResults, Option.some.injEq] at htake; subst htake
        rw [hstEq]
        exact ⟨rfl, rfl, l, A, rfl, ArenaExtends.refl A, hl, by rw [hden]; exact MathLevel.equiv_refl _⟩
      | succ u =>
        have hspec := A.node_spec l hl; rw [hden] at hspec
        obtain ⟨_, hva, hda⟩ := hspec
        let locs3 := setAt locs2 3 (mem.read32 (levelAddr l + 4))
        have hpre : byteEvalInstrs env 45 [
            .localGet 0, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
            .i32Const 0x05000000, .localGet 0, .i32Const 4, .i32Shl, .i32Add, .localSet 1,
            .localGet 1, .i32Load 2 0, .localSet 2,
            .localGet 2, .i32Const 4, .i32Eq, .ifElse .empty [.localGet 0, .ret] [],
            .localGet 1, .i32Const 4, .i32Add, .i32Load 2 0, .localSet 3,
            .localGet 2, .i32Const 1, .i32Eq]
            { locals := initLocals [l], globals := gls, mem := mem, stack := [] } =
            .ok .normal { locals := locs3, globals := gls, mem := mem, stack := [1] } := by
          simp [byteEvalInstrs, byteEvalInstr, initLocals, List.getD, hl0F, boolToU32, boolToU32_ne_zero,
            hshl4, levelAddr_fold, locs3, locs2, setAt, eff_add_zero, hld0, hld4, htag, hden, tagOf]
        obtain ⟨f1, hf1, h1⟩ := byteEvalInstrs_det_prefix hpre hevC
        rcases byteEvalInstrs_ifEmpty_elim h1 with ⟨_, f2, hf2, hth⟩ | ⟨habs, _⟩
        · have hpreR1 : byteEvalInstrs env 5 [.localGet 3]
              { locals := locs3, globals := gls, mem := mem, stack := [] } =
              .ok .normal { locals := locs3, globals := gls, mem := mem, stack := [mem.read32 (levelAddr l + 4)] } := by
            simp [byteEvalInstrs, byteEvalInstr, locs3, setAt]
          rcases hth with ⟨_, hbn | hbn, _⟩ | ⟨rfl, hbr⟩ | ⟨_, hbrC, _⟩
          · exact False.elim (byteEvalInstrs_snoc_ret_ne_normal (xs := [
              .localGet 3, .call Deep.FuncId.level_normalize, .localSet 5,
              .localGet 5, .localGet 3, .i32Eq, .ifElse .empty [.localGet 0, .ret] [],
              .localGet 5, .call Generated.Vertical.FuncId.level_mk_succ]) hbn)
          · exact False.elim (byteEvalInstrs_noBr_ne_br hbn)
          · obtain ⟨f3, hf3, h3⟩ := byteEvalInstrs_det_prefix hpreR1 hbr
            obtain ⟨f4, st1, hf4, hc1, h4⟩ := byteEvalInstrs_call_cons_elim h3
            obtain ⟨_, hloc1, r1, A1, hstk1, hext1, hvr1, heqv1⟩ :=
              ih f4 (by omega) _ gls mem A _ [] .normal st1 hva hc1
            let locs5 := setAt locs3 5 r1
            have hpreEq : byteEvalInstrs env 15 [.localSet 5, .localGet 5, .localGet 3, .i32Eq] st1 =
                .ok .normal ⟨locs5, st1.globals, st1.mem,
                  [boolToU32 (r1 == mem.read32 (levelAddr l + 4))]⟩ := by
              rcases st1 with ⟨l1s, g1s, m1s, s1s⟩; dsimp only at hloc1 hstk1; subst hloc1; subst hstk1
              simp [byteEvalInstrs, byteEvalInstr, locs5, locs3, setAt]
            obtain ⟨f5, hf5, h5⟩ := byteEvalInstrs_det_prefix hpreEq h4
            rcases byteEvalInstrs_ifEmpty_elim h5 with ⟨hreq, _, _, hthEq⟩ | ⟨_, f6, hf6, hmk⟩
            · rcases hthEq with ⟨_, h0 | h0, _⟩ | ⟨_, h0⟩ | ⟨_, hc, _⟩
              · exact False.elim (byteEvalInstrs_snoc_ret_ne_normal (xs := [.localGet 0]) h0)
              · exact False.elim (byteEvalInstrs_noBr_ne_br h0)
              · have hdetL : byteEvalInstrs env 10 [.localGet 0, .ret]
                    { locals := locs5, globals := st1.globals, mem := st1.mem, stack := [] } =
                    .ok .ret { locals := locs5, globals := st1.globals, mem := st1.mem, stack := [l] } := by
                  simp [byteEvalInstrs, byteEvalInstr, locs5, locs3, locs2, setAt, initLocals, List.getD]
                obtain ⟨_, rfl⟩ := byteEvalInstrs_det hdetL h0
                simp only [takeResults, Option.some.injEq] at htake; subst htake
                rw [hstEq]
                obtain ⟨hl1, hdl1⟩ := hext1 l hl
                exact ⟨rfl, rfl, l, A1, rfl, hext1, hl1, by rw [hdl1, hden]; exact MathLevel.equiv_refl _⟩
              · cases hc
            · have hpreS : byteEvalInstrs env 5 [.localGet 5]
                  { locals := locs5, globals := st1.globals, mem := st1.mem, stack := [] } =
                  .ok .normal { locals := locs5, globals := st1.globals, mem := st1.mem, stack := [r1] } := by
                simp [byteEvalInstrs, byteEvalInstr, locs5, setAt]
              obtain ⟨f7, _, h7⟩ := byteEvalInstrs_det_prefix hpreS hmk
              obtain ⟨f8, stS, _, hcS, h8⟩ := byteEvalInstrs_call_cons_elim h7
              obtain ⟨_, _, rS, AS, hstkS, hextS, hvrS, hdrS⟩ :=
                H.h_mk_succ f8 _ st1.globals st1.mem A1 r1 [] .normal stS hvr1 hcS
              cases f8 with | zero => simp [byteEvalInstrs] at h8 | succ f9 =>
              cases f9 with | zero => simp [byteEvalInstrs, byteEvalInstr] at h8 | succ _ =>
              simp only [byteEvalInstrs, byteEvalInstr] at h8; cases h8
              rw [hstkS] at htake; simp only [takeResults, Option.some.injEq] at htake; subst htake
              rw [hstEq]
              refine ⟨rfl, rfl, rS, AS, rfl, ArenaExtends.trans hext1 hextS, hvrS, ?_⟩
              rw [hdrS, ← hda]
              exact equiv_succ_congr heqv1
          · rw [hbrC] at hctrlC; rcases hctrlC with hc | hc <;> cases hc
        · simp at habs
      | max u v =>
        have hspec := A.node_spec l hl; rw [hden] at hspec
        obtain ⟨_, hva, hvb, hda, hdb⟩ := hspec
        let locs4 := setAt (setAt locs2 3 (mem.read32 (levelAddr l + 4))) 4 (mem.read32 (levelAddr l + 8))
        have hpre : byteEvalInstrs env 65 [
            .localGet 0, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
            .i32Const 0x05000000, .localGet 0, .i32Const 4, .i32Shl, .i32Add, .localSet 1,
            .localGet 1, .i32Load 2 0, .localSet 2,
            .localGet 2, .i32Const 4, .i32Eq, .ifElse .empty [.localGet 0, .ret] [],
            .localGet 1, .i32Const 4, .i32Add, .i32Load 2 0, .localSet 3,
            .localGet 2, .i32Const 1, .i32Eq, .ifElse .empty [
              .localGet 3, .call Deep.FuncId.level_normalize, .localSet 5,
              .localGet 5, .localGet 3, .i32Eq, .ifElse .empty [.localGet 0, .ret] [],
              .localGet 5, .call Generated.Vertical.FuncId.level_mk_succ, .ret] [],
            .localGet 1, .i32Const 8, .i32Add, .i32Load 2 0, .localSet 4,
            .localGet 2, .i32Const 2, .i32Eq]
            { locals := initLocals [l], globals := gls, mem := mem, stack := [] } =
            .ok .normal { locals := locs4, globals := gls, mem := mem, stack := [1] } := by
          simp [byteEvalInstrs, byteEvalInstr, initLocals, List.getD, hl0F, boolToU32, boolToU32_ne_zero,
            hshl4, levelAddr_fold, locs4, locs2, setAt, eff_add_zero, hld0, hld4, hld8, htag, hden, tagOf]
        obtain ⟨f1, hf1, h1⟩ := byteEvalInstrs_det_prefix hpre hevC
        rcases byteEvalInstrs_ifEmpty_elim h1 with ⟨_, f2, hf2, hth⟩ | ⟨habs, _⟩
        · have hpreA : byteEvalInstrs env 5 [.localGet 3]
              { locals := locs4, globals := gls, mem := mem, stack := [] } =
              .ok .normal { locals := locs4, globals := gls, mem := mem, stack := [mem.read32 (levelAddr l + 4)] } := by
            simp [byteEvalInstrs, byteEvalInstr, locs4, setAt]
          rcases hth with ⟨_, hbn | hbn, _⟩ | ⟨rfl, hbr⟩ | ⟨_, hbrC, _⟩
          · exact False.elim (byteEvalInstrs_snoc_ret_ne_normal (xs := [
              .localGet 3, .call Deep.FuncId.level_normalize, .localGet 4, .call Deep.FuncId.level_normalize, .call Generated.Vertical.FuncId.level_mk_max]) hbn)
          · exact False.elim (byteEvalInstrs_noBr_ne_br hbn)
          · obtain ⟨f3, hf3, h3⟩ := byteEvalInstrs_det_prefix hpreA hbr
            obtain ⟨f4, st1, hf4, hc1, h4⟩ := byteEvalInstrs_call_cons_elim h3
            obtain ⟨_, hloc1, r1, A1, hstk1, hext1, hvr1, heqv1⟩ :=
              ih f4 (by omega) _ gls mem A _ [] .normal st1 hva hc1
            have hpreB : byteEvalInstrs env 5 [.localGet 4] st1 =
                .ok .normal { st1 with stack := [mem.read32 (levelAddr l + 8), r1] } := by
              rcases st1 with ⟨l1s, g1s, m1s, s1s⟩; dsimp only at hloc1 hstk1; subst hloc1; subst hstk1
              simp [byteEvalInstrs, byteEvalInstr, locs4, setAt]
            obtain ⟨f5, hf5, h5⟩ := byteEvalInstrs_det_prefix hpreB h4
            obtain ⟨f6, st2, hf6, hc2, h6⟩ := byteEvalInstrs_call_cons_elim h5
            obtain ⟨hvb1, hdb1⟩ := hext1 _ hvb
            obtain ⟨_, _, r2, A2, hstk2, hext2, hvr2, heqv2⟩ :=
              ih f6 (by omega) _ st1.globals st1.mem A1 _ [r1] .normal st2 hvb1 hc2
            obtain ⟨hvr1_2, hdr1_2⟩ := hext2 r1 hvr1
            obtain ⟨f7, stM, _, hcM, h7⟩ := byteEvalInstrs_call_cons_elim h6
            rcases st2 with ⟨l2s, g2s, m2s, s2s⟩; dsimp only at hstk2; subst hstk2
            obtain ⟨_, _, rM, AM, hstkM, hextM, hvrM, heqvM⟩ :=
              H.h_mk_max f7 l2s g2s m2s A2 r1 r2 [] .normal stM hvr1_2 hvr2 hcM
            cases f7 with | zero => simp [byteEvalInstrs] at h7 | succ f8 =>
            cases f8 with | zero => simp [byteEvalInstrs, byteEvalInstr] at h7 | succ _ =>
            simp only [byteEvalInstrs, byteEvalInstr] at h7; cases h7
            rw [hstkM] at htake; simp only [takeResults, Option.some.injEq] at htake; subst htake
            rw [hstEq]
            refine ⟨rfl, rfl, rM, AM, rfl, ArenaExtends.trans (ArenaExtends.trans hext1 hext2) hextM, hvrM, ?_⟩
            rw [hdr1_2] at heqvM
            rw [hdb1] at heqv2
            rw [← hda, ← hdb]
            exact MathLevel.equiv_trans heqvM (equiv_max_congr heqv1 heqv2)
          · rw [hbrC] at hctrlC; rcases hctrlC with hc | hc <;> cases hc
        · simp at habs
      | imax u v =>
        have hspec := A.node_spec l hl; rw [hden] at hspec
        obtain ⟨_, hva, hvb, hda, hdb⟩ := hspec
        let locs4 := setAt (setAt locs2 3 (mem.read32 (levelAddr l + 4))) 4 (mem.read32 (levelAddr l + 8))
        have hpre : byteEvalInstrs env 75 [
            .localGet 0, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
            .i32Const 0x05000000, .localGet 0, .i32Const 4, .i32Shl, .i32Add, .localSet 1,
            .localGet 1, .i32Load 2 0, .localSet 2,
            .localGet 2, .i32Const 4, .i32Eq, .ifElse .empty [.localGet 0, .ret] [],
            .localGet 1, .i32Const 4, .i32Add, .i32Load 2 0, .localSet 3,
            .localGet 2, .i32Const 1, .i32Eq, .ifElse .empty [
              .localGet 3, .call Deep.FuncId.level_normalize, .localSet 5,
              .localGet 5, .localGet 3, .i32Eq, .ifElse .empty [.localGet 0, .ret] [],
              .localGet 5, .call Generated.Vertical.FuncId.level_mk_succ, .ret] [],
            .localGet 1, .i32Const 8, .i32Add, .i32Load 2 0, .localSet 4,
            .localGet 2, .i32Const 2, .i32Eq, .ifElse .empty [
              .localGet 3, .call Deep.FuncId.level_normalize, .localGet 4, .call Deep.FuncId.level_normalize, .call Generated.Vertical.FuncId.level_mk_max, .ret] [],
            .localGet 4]
            { locals := initLocals [l], globals := gls, mem := mem, stack := [] } =
            .ok .normal ⟨locs4, gls, mem, [mem.read32 (levelAddr l + 8)]⟩ := by
          simp [byteEvalInstrs, byteEvalInstr, initLocals, List.getD, hl0F, boolToU32_ne_zero,
            hshl4, levelAddr_fold, locs4, locs2, setAt, eff_add_zero, hld0, hld4, hld8, htag, hden, tagOf]
        obtain ⟨f1, hf1, h1⟩ := byteEvalInstrs_det_prefix hpre hevC
        obtain ⟨f2, stR2, hf2, hcR2, h2⟩ := byteEvalInstrs_call_cons_elim h1
        obtain ⟨_, hlocR2, r2, A2, hstkR2, hext2, hvr2, heqv2⟩ :=
          ih f2 (by omega) _ gls mem A _ [] .normal stR2 hvb hcR2
        rw [hdb] at heqv2
        let locs6 := setAt locs4 6 r2
        have hpreR2z : byteEvalInstrs env 12 [.localSet 6, .localGet 6, .i32Eqz] stR2 =
            .ok .normal ⟨locs6, stR2.globals, stR2.mem, [boolToU32 (r2 == 0)]⟩ := by
          rcases stR2 with ⟨l2s, g2s, m2s, s2s⟩; dsimp only at hlocR2 hstkR2; subst hlocR2; subst hstkR2
          simp [byteEvalInstrs, byteEvalInstr, locs6, setAt]
        obtain ⟨f3, hf3, h3⟩ := byteEvalInstrs_det_prefix hpreR2z h2
        rcases byteEvalInstrs_ifEmpty_elim h3 with ⟨hr2z, _, _, hth0⟩ | ⟨_, f4, hf4, h4⟩
        · -- `r2 == 0` -> returns `0`
          have hr2Eq0 : r2 = 0 := eq_of_beq (by cases h : (r2 == 0) <;> simp [h, boolToU32] at hr2z ⊢)
          rcases hth0 with ⟨_, h0 | h0, _⟩ | ⟨_, h0⟩ | ⟨_, hc, _⟩
          · exact False.elim (byteEvalInstrs_snoc_ret_ne_normal (xs := [.i32Const 0]) h0)
          · exact False.elim (byteEvalInstrs_noBr_ne_br h0)
          · obtain ⟨_, hstEq'⟩ := byteEvalInstrs_const_ret_elim h0
            rw [hstEq'] at htake; simp only [takeResults, Option.some.injEq] at htake; subst htake
            rw [hstEq, hstEq']
            have hz0 : A2.denote 0 = .zero := (A2.zero_iff 0 A2.zero_valid).mpr rfl
            rw [hr2Eq0, hz0] at heqv2
            refine ⟨rfl, rfl, 0, A2, rfl, hext2, A2.zero_valid, ?_⟩
            rw [hz0]
            exact MathLevel.equiv_trans (MathLevel.equiv_symm (equiv_imax_zero_right u))
              (equiv_imax_congr (MathLevel.equiv_refl u) heqv2)
          · rw [hc] at hctrlC; rcases hctrlC with h | h <;> cases h
        · -- Call `$level_is_nonzero(r2)` (33)
          have hpreNz : byteEvalInstrs env 5 [.localGet 6]
              { locals := locs6, globals := stR2.globals, mem := stR2.mem, stack := [] } =
              .ok .normal { locals := locs6, globals := stR2.globals, mem := stR2.mem, stack := [r2] } := by
            simp [byteEvalInstrs, byteEvalInstr, locs6, setAt]
          obtain ⟨f5, hf5, h5⟩ := byteEvalInstrs_det_prefix hpreNz h4
          obtain ⟨f6, stNz, hf6, hcNz, h6⟩ := byteEvalInstrs_call_cons_elim h5
          obtain ⟨_, hlocNz, hgNz, hmNz, rNz, hstkNz, hnz⟩ :=
            level_is_nonzero_bytecode_sound H f6 _ stR2.globals stR2.mem A2 r2 [] .normal stNz hvr2 hcNz
          obtain ⟨hva2, hda2⟩ := hext2 _ hva
          rcases stNz with ⟨lNz, gNz, mNz, sNz⟩
          dsimp only at hlocNz hgNz hmNz hstkNz; subst hstkNz
          rcases byteEvalInstrs_ifEmpty_elim h6 with ⟨hrNz, f7, hf7, hthNz⟩ | ⟨_, f7, hf7, h7⟩
          · -- `r2` is nonzero -> returns `mk_max(normalize(a), r2)`
            have hrNzNe0 : rNz ≠ 0 := by intro h0; subst h0; simp at hrNz
            have hpreA : byteEvalInstrs env 5 [.localGet 3]
                ⟨lNz, gNz, mNz, []⟩ =
                .ok .normal ⟨lNz, gNz, mNz, [mem.read32 (levelAddr l + 4)]⟩ := by
              rw [hlocNz]; simp [byteEvalInstrs, byteEvalInstr, locs6, locs4, setAt]
            rcases hthNz with ⟨_, hbn | hbn, _⟩ | ⟨rfl, hbr⟩ | ⟨_, hbrC, _⟩
            · exact False.elim (byteEvalInstrs_snoc_ret_ne_normal (xs := [
                .localGet 3, .call Deep.FuncId.level_normalize, .localGet 6, .call Generated.Vertical.FuncId.level_mk_max]) hbn)
            · exact False.elim (byteEvalInstrs_noBr_ne_br hbn)
            · obtain ⟨f8, hf8, h8⟩ := byteEvalInstrs_det_prefix hpreA hbr
              obtain ⟨f9, stR1, hf9, hcR1, h9⟩ := byteEvalInstrs_call_cons_elim h8
              have hcR1' : byteEvalInstr env f9 (.call Deep.FuncId.level_normalize)
                  ⟨lNz, stR2.globals, stR2.mem, [mem.read32 (levelAddr l + 4)]⟩ = .ok .normal stR1 := by
                rw [← hgNz, ← hmNz]; exact hcR1
              obtain ⟨_, hlocR1, r1, A1, hstkR1, hext1, hvr1, heqv1⟩ :=
                ih f9 (by omega) _ stR2.globals stR2.mem A2 _ [] .normal stR1 hva2 hcR1'
              rw [hda2, hda] at heqv1
              have hpre6 : byteEvalInstrs env 5 [.localGet 6] stR1 =
                  .ok .normal { stR1 with stack := [r2, r1] } := by
                rcases stR1 with ⟨l1s, g1s, m1s, s1s⟩; dsimp only at hlocR1 hstkR1; subst hlocR1; subst hstkR1
                rw [hlocNz]; simp [byteEvalInstrs, byteEvalInstr, locs6, setAt]
              obtain ⟨f10, _, h10⟩ := byteEvalInstrs_det_prefix hpre6 h9
              obtain ⟨f11, stM, _, hcM, h11⟩ := byteEvalInstrs_call_cons_elim h10
              obtain ⟨hvr2_1, hdr2_1⟩ := hext1 r2 hvr2
              obtain ⟨_, _, rM, AM, hstkM, hextM, hvrM, heqvM⟩ :=
                H.h_mk_max f11 _ stR1.globals stR1.mem A1 r1 r2 [] .normal stM hvr1 hvr2_1 hcM
              cases f11 with | zero => simp [byteEvalInstrs] at h11 | succ f12 =>
              cases f12 with | zero => simp [byteEvalInstrs, byteEvalInstr] at h11 | succ _ =>
              simp only [byteEvalInstrs, byteEvalInstr] at h11; cases h11
              rw [hstkM] at htake; simp only [takeResults, Option.some.injEq] at htake; subst htake
              rw [hstEq]
              refine ⟨rfl, rfl, rM, AM, rfl, ArenaExtends.trans (ArenaExtends.trans hext2 hext1) hextM, hvrM, ?_⟩
              rw [hdr2_1] at heqvM
              exact MathLevel.equiv_trans heqvM
                (MathLevel.equiv_trans (equiv_max_congr heqv1 (MathLevel.equiv_refl _))
                  (MathLevel.equiv_trans (MathLevel.equiv_symm (equiv_imax_nonzero (hnz hrNzNe0)))
                    (equiv_imax_congr (MathLevel.equiv_refl u) heqv2)))
            · rw [hbrC] at hctrlC; rcases hctrlC with hc | hc <;> cases hc
          · -- Compute `r1 := normalize(a)` and inspect `tag(r2)`
            rw [hlocNz, hgNz, hmNz] at h7
            have hpreA : byteEvalInstrs env 5 [.localGet 3]
                ⟨locs6, stR2.globals, stR2.mem, []⟩ =
                .ok .normal ⟨locs6, stR2.globals, stR2.mem, [mem.read32 (levelAddr l + 4)]⟩ := by
              simp [byteEvalInstrs, byteEvalInstr, locs6, locs4, setAt]
            obtain ⟨f8, hf8, h8⟩ := byteEvalInstrs_det_prefix hpreA h7
            obtain ⟨f9, stR1, hf9, hcR1, h9⟩ := byteEvalInstrs_call_cons_elim h8
            obtain ⟨_, hlocR1, r1, A1, hstkR1, hext1, hvr1, heqv1⟩ :=
              ih f9 (by omega) _ stR2.globals stR2.mem A2 _ [] .normal stR1 hva2 hcR1
            rw [hda2, hda] at heqv1
            obtain ⟨hvr2_1, hdr2_1⟩ := hext1 r2 hvr2
            have hldR2 := LevelArena.load32_tag A1 hvr2_1
            have htagR2 := LevelArena.read_tag A1 hvr2_1
            let locs8 := setAt (setAt (setAt locs6 5 r1) 7 (levelAddr r2)) 8 (tagOf (A1.denote r2))
            have hpreR2tag : byteEvalInstrs env 25 [
                .localSet 5,
                .i32Const 0x05000000, .localGet 6, .i32Const 4, .i32Shl, .i32Add, .localSet 7,
                .localGet 7, .i32Load 2 0, .localSet 8,
                .localGet 8, .i32Const 2, .i32Eq] stR1 =
                .ok .normal ⟨locs8, stR1.globals, stR1.mem, [boolToU32 (tagOf (A1.denote r2) == 2)]⟩ := by
              rcases stR1 with ⟨l1s, g1s, m1s, s1s⟩; dsimp only at hlocR1 hstkR1; subst hlocR1; subst hstkR1
              simp [byteEvalInstrs, byteEvalInstr, locs8, locs6, setAt, hshl4, levelAddr_fold,
                eff_add_zero, hldR2, htagR2]
            obtain ⟨f10, hf10, h10⟩ := byteEvalInstrs_det_prefix hpreR2tag h9
            rcases byteEvalInstrs_ifEmpty_elim h10 with ⟨ht2, f11, hf11, hth2⟩ | ⟨_, f11, hf11, h11⟩
            · -- `r2 = max(x, y)`: `mk_max(normalize(mk_imax(r1, x)), normalize(mk_imax(r1, y)))`
              have ht2Eq : tagOf (A1.denote r2) = 2 := eq_of_beq (by
                cases h : (tagOf (A1.denote r2) == 2) <;> simp [h, boolToU32] at ht2 ⊢)
              obtain ⟨x, y, hdR2, hvx, hvy, hdx, hdy⟩ := LevelArena.max_children A1 hvr2_1 ht2Eq
              have hldX := LevelArena.load32_a A1 hvr2_1
              have hldY := LevelArena.load32_b A1 hvr2_1
              have hpreX : byteEvalInstrs env 15 [
                  .localGet 5, .localGet 7, .i32Const 4, .i32Add, .i32Load 2 0]
                  ⟨locs8, stR1.globals, stR1.mem, []⟩ =
                  .ok .normal ⟨locs8, stR1.globals, stR1.mem, [stR1.mem.read32 (levelAddr r2 + 4), r1]⟩ := by
                simp [byteEvalInstrs, byteEvalInstr, locs8, setAt, eff_add_zero, hldX]
              rcases hth2 with ⟨_, hbn | hbn, _⟩ | ⟨rfl, hbr⟩ | ⟨_, hbrC, _⟩
              · exact False.elim (byteEvalInstrs_snoc_ret_ne_normal (xs := [
                  .localGet 5, .localGet 7, .i32Const 4, .i32Add, .i32Load 2 0, .call Generated.Vertical.FuncId.level_mk_imax, .call Deep.FuncId.level_normalize,
                  .localGet 5, .localGet 7, .i32Const 8, .i32Add, .i32Load 2 0, .call Generated.Vertical.FuncId.level_mk_imax, .call Deep.FuncId.level_normalize,
                  .call Generated.Vertical.FuncId.level_mk_max]) hbn)
              · exact False.elim (byteEvalInstrs_noBr_ne_br hbn)
              · obtain ⟨f12, hf12, h12⟩ := byteEvalInstrs_det_prefix hpreX hbr
                obtain ⟨f13, stIx, hf13, hcIx, h13⟩ := byteEvalInstrs_call_cons_elim h12
                obtain ⟨_, hlocIx, rIx, AIx, hstkIx, hextIx, hvrIx, heqvIx⟩ :=
                  H.h_mk_imax f13 _ stR1.globals stR1.mem A1 r1 _ [] .normal stIx hvr1 hvx hcIx
                obtain ⟨f14, stNx, hf14, hcNx, h14⟩ := byteEvalInstrs_call_cons_elim h13
                rcases stIx with ⟨lIx, gIx, mIx, sIx⟩; dsimp only at hlocIx hstkIx; subst hstkIx
                obtain ⟨_, hlocNx, rNx, ANx, hstkNx, hextNx, hvrNx, heqvNx⟩ :=
                  ih f14 (by omega) lIx gIx mIx AIx rIx [] .normal stNx hvrIx hcNx
                obtain ⟨hvr2_nx, hdr2_nx⟩ := (ArenaExtends.trans hextIx hextNx) r2 hvr2_1
                have ht2Nx : tagOf (ANx.denote r2) = 2 := by rw [hdr2_nx]; exact ht2Eq
                obtain ⟨x', y', hdR2', _, hvy', _, hdy'⟩ := LevelArena.max_children ANx hvr2_nx ht2Nx
                have hyEq : y' = y := by rw [hdr2_nx, hdR2] at hdR2'; cases hdR2'; rfl
                rw [hyEq] at hdy'
                have hldYn := LevelArena.load32_b ANx hvr2_nx
                have hpreY : byteEvalInstrs env 15 [
                    .localGet 5, .localGet 7, .i32Const 8, .i32Add, .i32Load 2 0] stNx =
                    .ok .normal { stNx with stack := [stNx.mem.read32 (levelAddr r2 + 8), r1, rNx] } := by
                  rcases stNx with ⟨lNx, gNx, mNx, sNx⟩; dsimp only at hlocNx hstkNx hldYn ⊢
                  subst hlocNx; subst hlocIx; subst hstkNx
                  simp [byteEvalInstrs, byteEvalInstr, locs8, setAt, eff_add_zero, hldYn]
                obtain ⟨f15, hf15, h15⟩ := byteEvalInstrs_det_prefix hpreY h14
                obtain ⟨f16, stIy, hf16, hcIy, h16⟩ := byteEvalInstrs_call_cons_elim h15
                obtain ⟨hvr1_nx, hdr1_nx⟩ := (ArenaExtends.trans hextIx hextNx) r1 hvr1
                obtain ⟨_, _, rIy, AIy, hstkIy, hextIy, hvrIy, heqvIy⟩ :=
                  H.h_mk_imax f16 _ stNx.globals stNx.mem ANx r1 _ [rNx] .normal stIy hvr1_nx hvy' hcIy
                obtain ⟨f17, stNy, hf17, hcNy, h17⟩ := byteEvalInstrs_call_cons_elim h16
                rcases stIy with ⟨lIy, gIy, mIy, sIy⟩; dsimp only at hstkIy; subst hstkIy
                obtain ⟨_, _, rNy, ANy, hstkNy, hextNy, hvrNy, heqvNy⟩ :=
                  ih f17 (by omega) lIy gIy mIy AIy rIy [rNx] .normal stNy hvrIy hcNy
                obtain ⟨f18, stM, _, hcM, h18⟩ := byteEvalInstrs_call_cons_elim h17
                rcases stNy with ⟨lNy, gNy, mNy, sNy⟩; dsimp only at hstkNy; subst hstkNy
                obtain ⟨hvrNx_y, hdrNx_y⟩ := (ArenaExtends.trans hextIy hextNy) rNx hvrNx
                obtain ⟨_, _, rM, AM, hstkM, hextM, hvrM, heqvM⟩ :=
                  H.h_mk_max f18 lNy gNy mNy ANy rNx rNy [] .normal stM hvrNx_y hvrNy hcM
                cases f18 with | zero => simp [byteEvalInstrs] at h18 | succ f19 =>
                cases f19 with | zero => simp [byteEvalInstrs, byteEvalInstr] at h18 | succ _ =>
                simp only [byteEvalInstrs, byteEvalInstr] at h18; cases h18
                rw [hstkM] at htake; simp only [takeResults, Option.some.injEq] at htake; subst htake
                rw [hstEq]
                have hextAll : ArenaExtends A AM :=
                  ArenaExtends.trans (ArenaExtends.trans (ArenaExtends.trans (ArenaExtends.trans
                    (ArenaExtends.trans (ArenaExtends.trans hext2 hext1) hextIx) hextNx) hextIy) hextNy) hextM
                refine ⟨rfl, rfl, rM, AM, rfl, hextAll, hvrM, ?_⟩
                rw [hdrNx_y] at heqvM
                have hNxEqv : (ANx.denote rNx).equiv (.imax (A1.denote r1) x) := by
                  rw [hdx] at heqvIx; exact MathLevel.equiv_trans heqvNx heqvIx
                have hNyEqv : (ANy.denote rNy).equiv (.imax (A1.denote r1) y) := by
                  rw [hdr1_nx, hdy'] at heqvIy; exact MathLevel.equiv_trans heqvNy heqvIy
                have hR2Eqv : (MathLevel.max x y).equiv v := by
                  rw [← hdR2, hdr2_1]; exact heqv2
                exact MathLevel.equiv_trans heqvM
                  (MathLevel.equiv_trans (equiv_max_congr hNxEqv hNyEqv)
                    (MathLevel.equiv_trans (MathLevel.equiv_symm (equiv_imax_max _ x y))
                      (equiv_imax_congr heqv1 hR2Eqv)))
              · rw [hbrC] at hctrlC; rcases hctrlC with hc | hc <;> cases hc
            · -- Check `tag(r2) == 3` (`IMax`) vs default `mk_imax(r1, r2)`
              have hpre3 : byteEvalInstrs env 10 [.localGet 8, .i32Const 3, .i32Eq]
                  ⟨locs8, stR1.globals, stR1.mem, []⟩ =
                  .ok .normal ⟨locs8, stR1.globals, stR1.mem, [boolToU32 (tagOf (A1.denote r2) == 3)]⟩ := by
                simp [byteEvalInstrs, byteEvalInstr, locs8, setAt]
              obtain ⟨f12, hf12, h12⟩ := byteEvalInstrs_det_prefix hpre3 h11
              rcases byteEvalInstrs_ifEmpty_elim h12 with ⟨ht3, f13, hf13, hth3⟩ | ⟨_, f13, _, h13⟩
              · -- `r2 = imax(x, y)`: `mk_max(normalize(mk_imax(r1, y)), r2)`
                have ht3Eq : tagOf (A1.denote r2) = 3 := eq_of_beq (by
                  cases h : (tagOf (A1.denote r2) == 3) <;> simp [h, boolToU32] at ht3 ⊢)
                obtain ⟨x, y, hdR2, _, hvy, _, hdy⟩ := LevelArena.imax_children A1 hvr2_1 ht3Eq
                have hldY := LevelArena.load32_b A1 hvr2_1
                have hpreY : byteEvalInstrs env 15 [
                    .localGet 5, .localGet 7, .i32Const 8, .i32Add, .i32Load 2 0]
                    ⟨locs8, stR1.globals, stR1.mem, []⟩ =
                    .ok .normal ⟨locs8, stR1.globals, stR1.mem, [stR1.mem.read32 (levelAddr r2 + 8), r1]⟩ := by
                  simp [byteEvalInstrs, byteEvalInstr, locs8, setAt, eff_add_zero, hldY]
                rcases hth3 with ⟨_, hbn | hbn, _⟩ | ⟨rfl, hbr⟩ | ⟨_, hbrC, _⟩
                · exact False.elim (byteEvalInstrs_snoc_ret_ne_normal (xs := [
                    .localGet 5, .localGet 7, .i32Const 8, .i32Add, .i32Load 2 0, .call Generated.Vertical.FuncId.level_mk_imax, .call Deep.FuncId.level_normalize,
                    .localGet 6, .call Generated.Vertical.FuncId.level_mk_max]) hbn)
                · exact False.elim (byteEvalInstrs_noBr_ne_br hbn)
                · obtain ⟨f14, hf14, h14⟩ := byteEvalInstrs_det_prefix hpreY hbr
                  obtain ⟨f15, stIy, hf15, hcIy, h15⟩ := byteEvalInstrs_call_cons_elim h14
                  obtain ⟨_, hlocIy, rIy, AIy, hstkIy, hextIy, hvrIy, heqvIy⟩ :=
                    H.h_mk_imax f15 _ stR1.globals stR1.mem A1 r1 _ [] .normal stIy hvr1 hvy hcIy
                  obtain ⟨f16, stNy, hf16, hcNy, h16⟩ := byteEvalInstrs_call_cons_elim h15
                  rcases stIy with ⟨lIy, gIy, mIy, sIy⟩; dsimp only at hlocIy hstkIy; subst hstkIy
                  obtain ⟨_, hlocNy, rNy, ANy, hstkNy, hextNy, hvrNy, heqvNy⟩ :=
                    ih f16 (by omega) lIy gIy mIy AIy rIy [] .normal stNy hvrIy hcNy
                  have hpre6 : byteEvalInstrs env 5 [.localGet 6] stNy =
                      .ok .normal { stNy with stack := [r2, rNy] } := by
                    rcases stNy with ⟨lNy, gNy, mNy, sNy⟩; dsimp only at hlocNy hstkNy
                    subst hlocNy; subst hlocIy; subst hstkNy
                    simp [byteEvalInstrs, byteEvalInstr, locs8, locs6, setAt]
                  obtain ⟨f17, _, h17⟩ := byteEvalInstrs_det_prefix hpre6 h16
                  obtain ⟨f18, stM, _, hcM, h18⟩ := byteEvalInstrs_call_cons_elim h17
                  obtain ⟨hvr2_ny, hdr2_ny⟩ := (ArenaExtends.trans hextIy hextNy) r2 hvr2_1
                  obtain ⟨_, _, rM, AM, hstkM, hextM, hvrM, heqvM⟩ :=
                    H.h_mk_max f18 _ stNy.globals stNy.mem ANy rNy r2 [] .normal stM hvrNy hvr2_ny hcM
                  cases f18 with | zero => simp [byteEvalInstrs] at h18 | succ f19 =>
                  cases f19 with | zero => simp [byteEvalInstrs, byteEvalInstr] at h18 | succ _ =>
                  simp only [byteEvalInstrs, byteEvalInstr] at h18; cases h18
                  rw [hstkM] at htake; simp only [takeResults, Option.some.injEq] at htake; subst htake
                  rw [hstEq]
                  have hextAll : ArenaExtends A AM :=
                    ArenaExtends.trans (ArenaExtends.trans (ArenaExtends.trans
                      (ArenaExtends.trans hext2 hext1) hextIy) hextNy) hextM
                  refine ⟨rfl, rfl, rM, AM, rfl, hextAll, hvrM, ?_⟩
                  rw [hdr2_ny, hdR2] at heqvM
                  have hNyEqv : (ANy.denote rNy).equiv (.imax (A1.denote r1) y) := by
                    rw [hdy] at heqvIy; exact MathLevel.equiv_trans heqvNy heqvIy
                  have hR2Eqv : (MathLevel.imax x y).equiv v := by
                    rw [← hdR2, hdr2_1]; exact heqv2
                  exact MathLevel.equiv_trans heqvM
                    (MathLevel.equiv_trans (equiv_max_congr hNyEqv (MathLevel.equiv_refl _))
                      (MathLevel.equiv_trans (MathLevel.equiv_symm (equiv_imax_imax _ x y))
                        (equiv_imax_congr heqv1 hR2Eqv)))
                · rw [hbrC] at hctrlC; rcases hctrlC with hc | hc <;> cases hc
              · -- Default: `mk_imax(r1, r2)`
                have hpreDef : byteEvalInstrs env 10 [.localGet 5, .localGet 6]
                    ⟨locs8, stR1.globals, stR1.mem, []⟩ =
                    .ok .normal ⟨locs8, stR1.globals, stR1.mem, [r2, r1]⟩ := by
                  simp [byteEvalInstrs, byteEvalInstr, locs8, locs6, setAt]
                obtain ⟨f14, _, h14⟩ := byteEvalInstrs_det_prefix hpreDef h13
                obtain ⟨f15, stI, _, hcI, h15⟩ := byteEvalInstrs_call_cons_elim h14
                obtain ⟨rfl, rfl⟩ := byteEvalInstrs_nil_elim h15
                obtain ⟨_, _, rI, AI, hstkI, hextI, hvrI, heqvI⟩ :=
                  H.h_mk_imax f15 _ stR1.globals stR1.mem A1 r1 r2 [] .normal resSt hvr1 hvr2_1 hcI
                rw [hstkI] at htake; simp only [takeResults, Option.some.injEq] at htake; subst htake
                rw [hstEq]
                refine ⟨rfl, rfl, rI, AI, rfl, ArenaExtends.trans (ArenaExtends.trans hext2 hext1) hextI, hvrI, ?_⟩
                rw [hdr2_1] at heqvI
                exact MathLevel.equiv_trans heqvI (equiv_imax_congr heqv1 heqv2)

/--
  **L0 DISCHARGED (`LevelOrderEnv.ofBytecode`)**:
  Constructs a full `LevelOrderEnv env` directly from `LevelOrderBytecodeEnv env`,
  discharging BOTH `h_mk_succ` (`$level_mk_succ`, 10 bytes) AND `h_normalize`
  (`$level_normalize`, 242 bytes) — plus `$level_mk_max` (108 bytes), `$level_mk_imax`
  (92 bytes), and `$level_is_nonzero` (91 bytes) — directly from real Wasm32 bytecode!
-/
theorem LevelOrderEnv.ofBytecode {env : ModuleEnv} (H : LevelOrderBytecodeEnv env) :
    LevelOrderEnv env := {
  h_geq_core := H.h_geq_core
  h_geq := H.h_geq
  h_equiv := H.h_equiv
  h_get_base := H.h_get_base
  h_get_offset := H.h_get_offset
  h_mk_succ_n_code := H.h_mk_succ_n_code
  h_mk_succ := H.h_mk_succ
  h_normalize := H.h_normalize
}


end Proofs.LevelOrder
