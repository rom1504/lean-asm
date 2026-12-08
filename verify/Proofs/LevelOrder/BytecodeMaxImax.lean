import Proofs.LevelOrder.BytecodeEnv

namespace Proofs.LevelOrder

open Wasm Kernel Generated Generated.Deep Proofs.LevelZero Proofs.LevelAlgebra

theorem LevelOrderBytecodeEnv.h_mk_max {env : ModuleEnv} (H : LevelOrderBytecodeEnv env) :
    ∀ fuel locs gls mem (A : LevelArena mem) l1 l2 rest ctrl st',
      A.valid l1 → A.valid l2 →
      byteEvalInstr env fuel (.call Generated.FuncId.level_mk_max)
        { locals := locs, globals := gls, mem := mem, stack := l2 :: l1 :: rest } = .ok ctrl st' →
      ctrl = .normal ∧ st'.locals = locs ∧
      ∃ (res : UInt32) (A' : LevelArena st'.mem),
        st'.stack = res :: rest ∧ ArenaExtends A A' ∧
        A'.valid res ∧ (A'.denote res).equiv (.max (A.denote l1) (A.denote l2)) := by
  intro fuel
  refine Nat.strongRecOn fuel (fun fuel ih => ?_)
  · intro locs gls mem A l1 l2 rest ctrl st' hl1 hl2 hcall
    obtain ⟨rfl, fsub, spec, body, args, cs, ctrlC, resSt, rv, hfsub, henv, hdec, hpop, hctrlC, hevC, htake, hstEq⟩ :=
      byteEvalInstr_call_elim hcall
    rw [H.h_mk_max_code] at henv; cases henv
    rw [decode_level_mk_max] at hdec; cases hdec
    simp only [popArgs, List.nil_append, List.cons_append] at hpop; cases hpop
    by_cases h10 : l1 = 0
    · subst h10
      -- Fast-path `l1 == 0` returns `l2`
      have hdetFull : byteEvalInstrs env 20 [
          .localGet 0, .i32Eqz, .ifElse .empty [.localGet 1, .ret] [],
          .localGet 1, .i32Eqz, .ifElse .empty [.localGet 0, .ret] [],
          .localGet 0, .localGet 1, .i32Eq, .ifElse .empty [.localGet 0, .ret] [],
          .i32Const 0x05000000, .localGet 0, .i32Const 4, .i32Shl, .i32Add, .localSet 2,
          .i32Const 0x05000000, .localGet 1, .i32Const 4, .i32Shl, .i32Add, .localSet 3,
          .localGet 2, .i32Load 2 0, .i32Const 1, .i32Eq,
          .localGet 3, .i32Load 2 0, .i32Const 1, .i32Eq, .i32And,
          .ifElse .empty [
            .localGet 2, .i32Const 4, .i32Add, .i32Load 2 0,
            .localGet 3, .i32Const 4, .i32Add, .i32Load 2 0,
            .call Generated.FuncId.level_mk_max, .call Generated.Vertical.FuncId.level_mk_succ, .ret] [],
          .i32Const 2, .localGet 0, .localGet 1, .call Generated.Vertical.FuncId.level_intern]
          { locals := initLocals [0, l2], globals := gls, mem := mem, stack := [] } =
          .ok .ret { locals := initLocals [0, l2], globals := gls, mem := mem, stack := [l2] } := by
        simp [byteEvalInstrs, byteEvalInstr, initLocals, List.getD, boolToU32_ne_zero]
      obtain ⟨_, rfl⟩ := byteEvalInstrs_det hdetFull hevC
      simp only [takeResults, Option.some.injEq] at htake; subst htake
      rw [hstEq]
      have hz0 : A.denote 0 = .zero := (A.zero_iff 0 A.zero_valid).mpr rfl
      exact ⟨rfl, rfl, l2, A, rfl, ArenaExtends.refl A, hl2,
        by rw [hz0]; exact MathLevel.equiv_symm (equiv_max_zero_left _)⟩
    · have h10F : (l1 == 0) = false := beq_eq_false_iff_ne.mpr h10
      by_cases h20 : l2 = 0
      · subst h20
        have hdetFull : byteEvalInstrs env 25 [
            .localGet 0, .i32Eqz, .ifElse .empty [.localGet 1, .ret] [],
            .localGet 1, .i32Eqz, .ifElse .empty [.localGet 0, .ret] [],
            .localGet 0, .localGet 1, .i32Eq, .ifElse .empty [.localGet 0, .ret] [],
            .i32Const 0x05000000, .localGet 0, .i32Const 4, .i32Shl, .i32Add, .localSet 2,
            .i32Const 0x05000000, .localGet 1, .i32Const 4, .i32Shl, .i32Add, .localSet 3,
            .localGet 2, .i32Load 2 0, .i32Const 1, .i32Eq,
            .localGet 3, .i32Load 2 0, .i32Const 1, .i32Eq, .i32And,
            .ifElse .empty [
              .localGet 2, .i32Const 4, .i32Add, .i32Load 2 0,
              .localGet 3, .i32Const 4, .i32Add, .i32Load 2 0,
              .call Generated.FuncId.level_mk_max, .call Generated.Vertical.FuncId.level_mk_succ, .ret] [],
            .i32Const 2, .localGet 0, .localGet 1, .call Generated.Vertical.FuncId.level_intern]
            { locals := initLocals [l1, 0], globals := gls, mem := mem, stack := [] } =
            .ok .ret { locals := initLocals [l1, 0], globals := gls, mem := mem, stack := [l1] } := by
          simp [byteEvalInstrs, byteEvalInstr, initLocals, List.getD, h10F, boolToU32_ne_zero]
        obtain ⟨_, rfl⟩ := byteEvalInstrs_det hdetFull hevC
        simp only [takeResults, Option.some.injEq] at htake; subst htake
        rw [hstEq]
        have hz0 : A.denote 0 = .zero := (A.zero_iff 0 A.zero_valid).mpr rfl
        exact ⟨rfl, rfl, l1, A, rfl, ArenaExtends.refl A, hl1,
          by rw [hz0]; exact MathLevel.equiv_symm (equiv_max_zero_right _)⟩
      · have h20F : (l2 == 0) = false := beq_eq_false_iff_ne.mpr h20
        by_cases heq : l1 = l2
        · subst heq
          have hdetFull : byteEvalInstrs env 30 [
              .localGet 0, .i32Eqz, .ifElse .empty [.localGet 1, .ret] [],
              .localGet 1, .i32Eqz, .ifElse .empty [.localGet 0, .ret] [],
              .localGet 0, .localGet 1, .i32Eq, .ifElse .empty [.localGet 0, .ret] [],
              .i32Const 0x05000000, .localGet 0, .i32Const 4, .i32Shl, .i32Add, .localSet 2,
              .i32Const 0x05000000, .localGet 1, .i32Const 4, .i32Shl, .i32Add, .localSet 3,
              .localGet 2, .i32Load 2 0, .i32Const 1, .i32Eq,
              .localGet 3, .i32Load 2 0, .i32Const 1, .i32Eq, .i32And,
              .ifElse .empty [
                .localGet 2, .i32Const 4, .i32Add, .i32Load 2 0,
                .localGet 3, .i32Const 4, .i32Add, .i32Load 2 0,
                .call Generated.FuncId.level_mk_max, .call Generated.Vertical.FuncId.level_mk_succ, .ret] [],
              .i32Const 2, .localGet 0, .localGet 1, .call Generated.Vertical.FuncId.level_intern]
              { locals := initLocals [l1, l1], globals := gls, mem := mem, stack := [] } =
              .ok .ret { locals := initLocals [l1, l1], globals := gls, mem := mem, stack := [l1] } := by
            simp [byteEvalInstrs, byteEvalInstr, initLocals, List.getD, h10F, boolToU32_ne_zero]
          obtain ⟨_, rfl⟩ := byteEvalInstrs_det hdetFull hevC
          simp only [takeResults, Option.some.injEq] at htake; subst htake
          rw [hstEq]
          exact ⟨rfl, rfl, l1, A, rfl, ArenaExtends.refl A, hl1,
            MathLevel.equiv_symm (equiv_max_idem _)⟩
        · have heqF : (l1 == l2) = false := beq_eq_false_iff_ne.mpr heq
          have hld1 := LevelArena.load32_tag A hl1
          have hld2 := LevelArena.load32_tag A hl2
          have ht1 := LevelArena.read_tag A hl1
          have ht2 := LevelArena.read_tag A hl2
          have hshl4 : ((4 : UInt32) &&& 31) = 4 := by decide
          let locs2 := setAt (setAt (initLocals [l1, l2]) 2 (levelAddr l1)) 3 (levelAddr l2)
          have hpre : byteEvalInstrs env 50 [
              .localGet 0, .i32Eqz, .ifElse .empty [.localGet 1, .ret] [],
              .localGet 1, .i32Eqz, .ifElse .empty [.localGet 0, .ret] [],
              .localGet 0, .localGet 1, .i32Eq, .ifElse .empty [.localGet 0, .ret] [],
              .i32Const 0x05000000, .localGet 0, .i32Const 4, .i32Shl, .i32Add, .localSet 2,
              .i32Const 0x05000000, .localGet 1, .i32Const 4, .i32Shl, .i32Add, .localSet 3,
              .localGet 2, .i32Load 2 0, .i32Const 1, .i32Eq,
              .localGet 3, .i32Load 2 0, .i32Const 1, .i32Eq, .i32And]
              { locals := initLocals [l1, l2], globals := gls, mem := mem, stack := [] } =
              .ok .normal ⟨locs2, gls, mem,
                [boolToU32 (tagOf (A.denote l1) == 1) &&& boolToU32 (tagOf (A.denote l2) == 1)]⟩ := by
            simp [byteEvalInstrs, byteEvalInstr, initLocals, List.getD, h10F, h20F, heqF,
              boolToU32_ne_zero, hshl4, levelAddr_fold, locs2, setAt, eff_add_zero, hld1, hld2, ht1, ht2]
          obtain ⟨f1, hf1, h1⟩ := byteEvalInstrs_det_prefix hpre hevC
          rcases byteEvalInstrs_ifEmpty_elim h1 with ⟨hboth, f2, hf2, hth⟩ | ⟨_, f2, hf2, hcont⟩
          · -- Both are Succ!
            have ht1_1 : tagOf (A.denote l1) = 1 := by
              cases h : (tagOf (A.denote l1) == 1)
              · simp [h, boolToU32] at hboth
              · exact eq_of_beq h
            have ht2_1 : tagOf (A.denote l2) = 1 := by
              cases h : (tagOf (A.denote l2) == 1)
              · simp [h, boolToU32] at hboth
              · exact eq_of_beq h
            obtain ⟨u1, hd1, hva1, hda1⟩ := LevelArena.succ_child A hl1 ht1_1
            obtain ⟨u2, hd2, hva2, hda2⟩ := LevelArena.succ_child A hl2 ht2_1
            have hld1a := LevelArena.load32_a A hl1
            have hld2a := LevelArena.load32_a A hl2
            have hload : byteEvalInstrs env 20 [
                .localGet 2, .i32Const 4, .i32Add, .i32Load 2 0,
                .localGet 3, .i32Const 4, .i32Add, .i32Load 2 0]
                { locals := locs2, globals := gls, mem := mem, stack := [] } =
                .ok .normal ⟨locs2, gls, mem, [mem.read32 (levelAddr l2 + 4), mem.read32 (levelAddr l1 + 4)]⟩ := by
              simp [byteEvalInstrs, byteEvalInstr, locs2, setAt, eff_add_zero, hld1a, hld2a]
            rcases hth with ⟨_, hbn | hbn, _⟩ | ⟨rfl, hbr⟩ | ⟨_, hbrC, _⟩
            · exact False.elim (byteEvalInstrs_snoc_ret_ne_normal (xs := [
                .localGet 2, .i32Const 4, .i32Add, .i32Load 2 0,
                .localGet 3, .i32Const 4, .i32Add, .i32Load 2 0,
                .call Generated.FuncId.level_mk_max, .call Generated.Vertical.FuncId.level_mk_succ]) hbn)
            · exact False.elim (byteEvalInstrs_noBr_ne_br hbn)
            · obtain ⟨f3, hf3, h3⟩ := byteEvalInstrs_det_prefix hload hbr
              obtain ⟨f4, stM, hf4, hcM, h4⟩ := byteEvalInstrs_call_cons_elim h3
              obtain ⟨_, _, rM, AM, hstkM, hextM, hvrM, heqvM⟩ :=
                ih f4 (by omega) _ gls mem A _ _ [] .normal stM hva1 hva2 hcM
              obtain ⟨f5, stS, hf5, hcS, h5⟩ := byteEvalInstrs_call_cons_elim h4
              rcases stM with ⟨lMs, gMs, mMs, sMs⟩; dsimp only at hstkM; subst hstkM
              obtain ⟨_, _, rS, AS, hstkS, hextS, hvrS, hdrS⟩ :=
                H.h_mk_succ f5 lMs gMs mMs AM rM [] .normal stS hvrM hcS
              cases f5 with | zero => simp [byteEvalInstrs] at h5 | succ f6 =>
              cases f6 with | zero => simp [byteEvalInstrs, byteEvalInstr] at h5 | succ _ =>
              simp only [byteEvalInstrs, byteEvalInstr] at h5; cases h5
              rw [hstkS] at htake; simp only [takeResults, Option.some.injEq] at htake; subst htake
              rw [hstEq]
              refine ⟨rfl, rfl, rS, AS, rfl, ArenaExtends.trans hextM hextS, hvrS, ?_⟩
              rw [hdrS, hd1, hd2, hda1, hda2] at *
              exact MathLevel.equiv_trans (equiv_succ_congr heqvM) (equiv_max_succ_succ u1 u2)
            · rw [hbrC] at hctrlC; rcases hctrlC with hc | hc <;> cases hc
          · -- Fallthrough: `call $level_intern(2, l1, l2)`
            have hpreI : byteEvalInstrs env 10 [.i32Const 2, .localGet 0, .localGet 1]
                { locals := locs2, globals := gls, mem := mem, stack := [] } =
                .ok .normal { locals := locs2, globals := gls, mem := mem, stack := [l2, l1, 2] } := by
              simp [byteEvalInstrs, byteEvalInstr, locs2, setAt, initLocals, List.getD]
            obtain ⟨f3, _, h3⟩ := byteEvalInstrs_det_prefix hpreI hcont
            obtain ⟨f4, stI, _, hcI, h4⟩ := byteEvalInstrs_call_cons_elim h3
            obtain ⟨rfl, rfl⟩ := byteEvalInstrs_nil_elim h4
            obtain ⟨_, _, res, A', hstkI, hextI, hvr, hdr⟩ :=
              H.h_intern_max f4 _ gls mem A l1 l2 [] .normal resSt hl1 hl2 hcI
            rw [hstkI] at htake; simp only [takeResults, Option.some.injEq] at htake; subst htake
            rw [hstEq]
            exact ⟨rfl, rfl, res, A', rfl, hextI, hvr, by rw [hdr]; exact MathLevel.equiv_refl _⟩

/-- Direct real-bytecode soundness of `$level_mk_imax` (func 35, 92 bytes). -/
theorem LevelOrderBytecodeEnv.h_mk_imax {env : ModuleEnv} (H : LevelOrderBytecodeEnv env) :
    ∀ fuel locs gls mem (A : LevelArena mem) l1 l2 rest ctrl st',
      A.valid l1 → A.valid l2 →
      byteEvalInstr env fuel (.call Generated.FuncId.level_mk_imax)
        { locals := locs, globals := gls, mem := mem, stack := l2 :: l1 :: rest } = .ok ctrl st' →
      ctrl = .normal ∧ st'.locals = locs ∧
      ∃ (res : UInt32) (A' : LevelArena st'.mem),
        st'.stack = res :: rest ∧ ArenaExtends A A' ∧
        A'.valid res ∧ (A'.denote res).equiv (.imax (A.denote l1) (A.denote l2)) := by
  intro fuel locs gls mem A l1 l2 rest ctrl st' hl1 hl2 hcall
  obtain ⟨rfl, fsub, spec, body, args, cs, ctrlC, resSt, rv, _, henv, hdec, hpop, hctrlC, hevC, htake, hstEq⟩ :=
    byteEvalInstr_call_elim hcall
  rw [H.h_mk_imax_code] at henv; cases henv
  rw [decode_level_mk_imax] at hdec; cases hdec
  simp only [popArgs, List.nil_append, List.cons_append] at hpop; cases hpop
  by_cases h20 : l2 = 0
  · subst h20
    have hdet : byteEvalInstrs env 15 [
        .localGet 1, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
        .localGet 1, .call Generated.FuncId.level_is_nonzero,
        .ifElse .empty [.localGet 0, .localGet 1, .call Generated.FuncId.level_mk_max, .ret] [],
        .localGet 0, .i32Eqz, .ifElse .empty [.localGet 1, .ret] [],
        .i32Const 0x05000000, .localGet 0, .i32Const 4, .i32Shl, .i32Add, .localSet 2,
        .localGet 2, .i32Load 2 0, .i32Const 1, .i32Eq,
        .localGet 2, .i32Const 4, .i32Add, .i32Load 2 0, .i32Eqz, .i32And,
        .ifElse .empty [.localGet 1, .ret] [],
        .localGet 0, .localGet 1, .i32Eq, .ifElse .empty [.localGet 0, .ret] [],
        .i32Const 3, .localGet 0, .localGet 1, .call Generated.Vertical.FuncId.level_intern]
        { locals := initLocals [l1, 0], globals := gls, mem := mem, stack := [] } =
        .ok .ret { locals := initLocals [l1, 0], globals := gls, mem := mem, stack := [0] } := by
      simp [byteEvalInstrs, byteEvalInstr, initLocals, List.getD, boolToU32_ne_zero]
    obtain ⟨_, rfl⟩ := byteEvalInstrs_det hdet hevC
    simp only [takeResults, Option.some.injEq] at htake; subst htake
    rw [hstEq]
    have hz0 : A.denote 0 = .zero := (A.zero_iff 0 A.zero_valid).mpr rfl
    exact ⟨rfl, rfl, 0, A, rfl, ArenaExtends.refl A, A.zero_valid,
      by rw [hz0]; exact MathLevel.equiv_symm (equiv_imax_zero_right _)⟩
  · have h20F : (l2 == 0) = false := beq_eq_false_iff_ne.mpr h20
    have hpre1 : byteEvalInstrs env 15 [
        .localGet 1, .i32Eqz, .ifElse .empty [.localGet 0, .ret] []]
        { locals := initLocals [l1, l2], globals := gls, mem := mem, stack := [] } =
        .ok .normal { locals := initLocals [l1, l2], globals := gls, mem := mem, stack := [] } := by
      simp [byteEvalInstrs, byteEvalInstr, initLocals, List.getD, h20F, boolToU32_ne_zero]
    have hpre1' : byteEvalInstrs env 18 [
        .localGet 1, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [], .localGet 1]
        { locals := initLocals [l1, l2], globals := gls, mem := mem, stack := [] } =
        .ok .normal { locals := initLocals [l1, l2], globals := gls, mem := mem, stack := [l2] } := by
      simp [byteEvalInstrs, byteEvalInstr, initLocals, List.getD, h20F, boolToU32_ne_zero]
    obtain ⟨f1, _, h1⟩ := byteEvalInstrs_det_prefix hpre1' hevC
    obtain ⟨f2, stNz, _, hcNz, h2⟩ := byteEvalInstrs_call_cons_elim h1
    obtain ⟨_, hlocNz, hgNz, hmNz, rNz, hstkNz, hnz⟩ :=
      level_is_nonzero_bytecode_sound H f2 _ gls mem A l2 [] .normal stNz hl2 hcNz
    have h2' : byteEvalInstrs env f2
        (.ifElse .empty [.localGet 0, .localGet 1, .call Generated.FuncId.level_mk_max, .ret] [] ::
         [.localGet 0, .i32Eqz, .ifElse .empty [.localGet 1, .ret] [],
          .i32Const 0x05000000, .localGet 0, .i32Const 4, .i32Shl, .i32Add, .localSet 2,
          .localGet 2, .i32Load 2 0, .i32Const 1, .i32Eq,
          .localGet 2, .i32Const 4, .i32Add, .i32Load 2 0, .i32Eqz, .i32And,
          .ifElse .empty [.localGet 1, .ret] [],
          .localGet 0, .localGet 1, .i32Eq, .ifElse .empty [.localGet 0, .ret] [],
          .i32Const 3, .localGet 0, .localGet 1, .call Generated.Vertical.FuncId.level_intern])
        { locals := stNz.locals, globals := stNz.globals, mem := stNz.mem, stack := [rNz] } = .ok ctrlC resSt := by
      rcases stNz with ⟨lNz, gNz, mNz, sNz⟩; dsimp only at hstkNz; subst hstkNz; exact h2
    rcases byteEvalInstrs_ifEmpty_elim h2' with ⟨hrNz, _, _, hth⟩ | ⟨_, f3, _, hcont⟩
    · have hrNzNe0 : rNz ≠ 0 := by intro h0; subst h0; simp at hrNz
      have hpreM : byteEvalInstrs env 10 [.localGet 0, .localGet 1]
          { stNz with stack := [] } =
          .ok .normal { stNz with stack := [l2, l1] } := by
        rw [hlocNz]; simp [byteEvalInstrs, byteEvalInstr, initLocals, List.getD]
      rcases hth with ⟨_, hbn | hbn, _⟩ | ⟨rfl, hbr⟩ | ⟨_, hbrC, _⟩
      · obtain ⟨_, _, h3⟩ := byteEvalInstrs_det_prefix hpreM hbn
        obtain ⟨f4, _, _, _, h4⟩ := byteEvalInstrs_call_cons_elim h3
        cases f4 with | zero => simp [byteEvalInstrs] at h4 | succ f5 =>
        cases f5 with | zero => simp [byteEvalInstrs, byteEvalInstr] at h4 | succ _ =>
        simp [byteEvalInstrs, byteEvalInstr] at h4
      · obtain ⟨_, _, h3⟩ := byteEvalInstrs_det_prefix hpreM hbn
        obtain ⟨f4, _, _, _, h4⟩ := byteEvalInstrs_call_cons_elim h3
        cases f4 with | zero => simp [byteEvalInstrs] at h4 | succ f5 =>
        cases f5 with | zero => simp [byteEvalInstrs, byteEvalInstr] at h4 | succ _ =>
        simp [byteEvalInstrs, byteEvalInstr] at h4
      · obtain ⟨f3, _, h3⟩ := byteEvalInstrs_det_prefix hpreM hbr
        obtain ⟨f4, stM, _, hcM, h4⟩ := byteEvalInstrs_call_cons_elim h3
        have hcM' : byteEvalInstr env f4 (.call Generated.FuncId.level_mk_max)
            { locals := stNz.locals, globals := gls, mem := mem, stack := [l2, l1] } = .ok .normal stM := by
          rw [← hgNz, ← hmNz]; exact hcM
        obtain ⟨_, _, rM, AM, hstkM, hextM, hvrM, heqvM⟩ :=
          H.h_mk_max f4 _ gls mem A l1 l2 [] .normal stM hl1 hl2 hcM'
        cases f4 with | zero => simp [byteEvalInstrs] at h4 | succ f5 =>
        cases f5 with | zero => simp [byteEvalInstrs, byteEvalInstr] at h4 | succ _ =>
        simp only [byteEvalInstrs, byteEvalInstr] at h4; cases h4
        rw [hstkM] at htake; simp only [takeResults, Option.some.injEq] at htake; subst htake
        rw [hstEq]
        exact ⟨rfl, rfl, rM, AM, rfl, hextM, hvrM,
          MathLevel.equiv_trans heqvM (MathLevel.equiv_symm (equiv_imax_nonzero (hnz hrNzNe0)))⟩
      · rw [hbrC] at hctrlC; rcases hctrlC with hc | hc <;> cases hc
    · rw [hlocNz, hgNz, hmNz] at hcont
      by_cases h10 : l1 = 0
      · subst h10
        have hdet : byteEvalInstrs env 15 [
            .localGet 0, .i32Eqz, .ifElse .empty [.localGet 1, .ret] [],
            .i32Const 0x05000000, .localGet 0, .i32Const 4, .i32Shl, .i32Add, .localSet 2,
            .localGet 2, .i32Load 2 0, .i32Const 1, .i32Eq,
            .localGet 2, .i32Const 4, .i32Add, .i32Load 2 0, .i32Eqz, .i32And,
            .ifElse .empty [.localGet 1, .ret] [],
            .localGet 0, .localGet 1, .i32Eq, .ifElse .empty [.localGet 0, .ret] [],
            .i32Const 3, .localGet 0, .localGet 1, .call Generated.Vertical.FuncId.level_intern]
            { locals := initLocals [0, l2], globals := gls, mem := mem, stack := [] } =
            .ok .ret { locals := initLocals [0, l2], globals := gls, mem := mem, stack := [l2] } := by
          simp [byteEvalInstrs, byteEvalInstr, initLocals, List.getD, boolToU32_ne_zero]
        obtain ⟨_, rfl⟩ := byteEvalInstrs_det hdet hcont
        simp only [takeResults, Option.some.injEq] at htake; subst htake
        rw [hstEq]
        have hz0 : A.denote 0 = .zero := (A.zero_iff 0 A.zero_valid).mpr rfl
        exact ⟨rfl, rfl, l2, A, rfl, ArenaExtends.refl A, hl2,
          by rw [hz0]; exact MathLevel.equiv_symm (equiv_imax_zero_left _)⟩
      · have h10F : (l1 == 0) = false := beq_eq_false_iff_ne.mpr h10
        have hld1 := LevelArena.load32_tag A hl1
        have hld1a := LevelArena.load32_a A hl1
        have ht1 := LevelArena.read_tag A hl1
        have hshl4 : ((4 : UInt32) &&& 31) = 4 := by decide
        let locs2 := setAt (initLocals [l1, l2]) 2 (levelAddr l1)
        have hpre2 : byteEvalInstrs env 40 [
            .localGet 0, .i32Eqz, .ifElse .empty [.localGet 1, .ret] [],
            .i32Const 0x05000000, .localGet 0, .i32Const 4, .i32Shl, .i32Add, .localSet 2,
            .localGet 2, .i32Load 2 0, .i32Const 1, .i32Eq,
            .localGet 2, .i32Const 4, .i32Add, .i32Load 2 0, .i32Eqz, .i32And]
            { locals := initLocals [l1, l2], globals := gls, mem := mem, stack := [] } =
            .ok .normal ⟨locs2, gls, mem,
              [boolToU32 (tagOf (A.denote l1) == 1) &&&
                boolToU32 (mem.read32 (levelAddr l1 + 4) == 0)]⟩ := by
          simp [byteEvalInstrs, byteEvalInstr, initLocals, List.getD, h10F,
            boolToU32_ne_zero, hshl4, levelAddr_fold, locs2, setAt, eff_add_zero, hld1, hld1a, ht1]
        obtain ⟨f4, _, h4⟩ := byteEvalInstrs_det_prefix hpre2 hcont
        rcases byteEvalInstrs_ifEmpty_elim h4 with ⟨h1one, _, _, hth⟩ | ⟨_, f5, _, hcont2⟩
        · have ht1_1 : tagOf (A.denote l1) = 1 := by
            cases h : (tagOf (A.denote l1) == 1)
            · simp [h, boolToU32] at h1one
            · exact eq_of_beq h
          have ha0 : mem.read32 (levelAddr l1 + 4) = 0 := by
            cases h : (mem.read32 (levelAddr l1 + 4) == 0)
            · simp [h, boolToU32] at h1one
            · exact eq_of_beq h
          obtain ⟨u, hdu, hvu, hduEq⟩ := LevelArena.succ_child A hl1 ht1_1
          have hu0 : u = .zero := by
            rw [← hduEq, ha0]; exact (A.zero_iff 0 A.zero_valid).mpr rfl
          rcases hth with ⟨_, hbn | hbn, _⟩ | ⟨rfl, hbr⟩ | ⟨_, hbrC, _⟩
          · exact False.elim (byteEvalInstrs_snoc_ret_ne_normal (xs := [.localGet 1]) hbn)
          · exact False.elim (byteEvalInstrs_noBr_ne_br hbn)
          · have hdet1 : byteEvalInstrs env 10 [.localGet 1, .ret]
                { locals := locs2, globals := gls, mem := mem, stack := [] } =
                .ok .ret { locals := locs2, globals := gls, mem := mem, stack := [l2] } := by
              simp [byteEvalInstrs, byteEvalInstr, locs2, setAt, initLocals, List.getD]
            obtain ⟨_, rfl⟩ := byteEvalInstrs_det hdet1 hbr
            simp only [takeResults, Option.some.injEq] at htake; subst htake
            rw [hstEq]
            exact ⟨rfl, rfl, l2, A, rfl, ArenaExtends.refl A, hl2,
              by rw [hdu, hu0]; exact MathLevel.equiv_symm (equiv_imax_one_left _)⟩
          · rw [hbrC] at hctrlC; rcases hctrlC with hc | hc <;> cases hc
        · by_cases heq : l1 = l2
          · subst heq
            have hdetEq : byteEvalInstrs env 20 [
                .localGet 0, .localGet 1, .i32Eq, .ifElse .empty [.localGet 0, .ret] [],
                .i32Const 3, .localGet 0, .localGet 1, .call Generated.Vertical.FuncId.level_intern]
                { locals := locs2, globals := gls, mem := mem, stack := [] } =
                .ok .ret { locals := locs2, globals := gls, mem := mem, stack := [l1] } := by
              simp [byteEvalInstrs, byteEvalInstr, locs2, setAt, initLocals, List.getD, boolToU32_ne_zero]
            obtain ⟨_, rfl⟩ := byteEvalInstrs_det hdetEq hcont2
            simp only [takeResults, Option.some.injEq] at htake; subst htake
            rw [hstEq]
            exact ⟨rfl, rfl, l1, A, rfl, ArenaExtends.refl A, hl1,
              MathLevel.equiv_symm (equiv_imax_idem _)⟩
          · have heqF : (l1 == l2) = false := beq_eq_false_iff_ne.mpr heq
            have hpreI : byteEvalInstrs env 20 [
                .localGet 0, .localGet 1, .i32Eq, .ifElse .empty [.localGet 0, .ret] [],
                .i32Const 3, .localGet 0, .localGet 1]
                { locals := locs2, globals := gls, mem := mem, stack := [] } =
                .ok .normal { locals := locs2, globals := gls, mem := mem, stack := [l2, l1, 3] } := by
              simp [byteEvalInstrs, byteEvalInstr, locs2, setAt, initLocals, List.getD, heqF, boolToU32_ne_zero]
            obtain ⟨f6, _, h6⟩ := byteEvalInstrs_det_prefix hpreI hcont2
            obtain ⟨f7, stI, _, hcI, h7⟩ := byteEvalInstrs_call_cons_elim h6
            obtain ⟨rfl, rfl⟩ := byteEvalInstrs_nil_elim h7
            obtain ⟨_, _, res, A', hstkI, hextI, hvr, hdr⟩ :=
              H.h_intern_imax f7 _ gls mem A l1 l2 [] .normal resSt hl1 hl2 hcI
            rw [hstkI] at htake; simp only [takeResults, Option.some.injEq] at htake; subst htake
            rw [hstEq]
            exact ⟨rfl, rfl, res, A', rfl, hextI, hvr, by rw [hdr]; exact MathLevel.equiv_refl _⟩


end Proofs.LevelOrder
