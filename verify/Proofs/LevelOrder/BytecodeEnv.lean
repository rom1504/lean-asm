import Proofs.LevelOrder.BaseOffset

namespace Proofs.LevelOrder

open Wasm Kernel Generated Generated.Deep Proofs.LevelZero Proofs.LevelAlgebra

structure LevelOrderBytecodeEnv (env : ModuleEnv) : Prop where
  h_geq_core : env Deep.FuncId.level_is_geq_core =
    some { numParams := 2, numResults := 1, rawBytes := rawBody_level_is_geq_core }
  h_geq : env Deep.FuncId.level_is_geq =
    some { numParams := 2, numResults := 1, rawBytes := rawBody_level_is_geq }
  h_equiv : env Deep.FuncId.level_is_equiv =
    some { numParams := 2, numResults := 1, rawBytes := rawBody_level_is_equiv }
  h_get_base : env Generated.FuncId.level_get_base =
    some { numParams := 1, numResults := 1, rawBytes := Generated.rawBody_level_get_base }
  h_get_offset : env Generated.FuncId.level_get_offset =
    some { numParams := 1, numResults := 1, rawBytes := Generated.rawBody_level_get_offset }
  h_mk_succ_n_code : env Deep.FuncId.level_mk_succ_n =
    some { numParams := 2, numResults := 1, rawBytes := rawBody_level_mk_succ_n }
  h_mk_succ_code : env Deep.FuncId.level_mk_succ =
    some { numParams := 1, numResults := 1, rawBytes := Generated.Vertical.rawBody_level_mk_succ }
  h_is_nonzero_code : env Generated.FuncId.level_is_nonzero =
    some { numParams := 1, numResults := 1, rawBytes := Generated.rawBody_level_is_nonzero }
  h_mk_max_code : env Generated.FuncId.level_mk_max =
    some { numParams := 2, numResults := 1, rawBytes := Generated.rawBody_level_mk_max }
  h_mk_imax_code : env Generated.FuncId.level_mk_imax =
    some { numParams := 2, numResults := 1, rawBytes := Generated.rawBody_level_mk_imax }
  h_normalize_code : env Deep.FuncId.level_normalize =
    some { numParams := 1, numResults := 1, rawBytes := rawBody_level_normalize }
  h_intern_succ : ∀ fuel locs gls mem (A : LevelArena mem) a rest ctrl st',
    A.valid a →
    byteEvalInstr env fuel (.call Generated.Vertical.FuncId.level_intern)
      { locals := locs, globals := gls, mem := mem, stack := 0 :: a :: 1 :: rest } = .ok ctrl st' →
    ctrl = .normal ∧ st'.locals = locs ∧
    ∃ (res : UInt32) (A' : LevelArena st'.mem),
      st'.stack = res :: rest ∧ ArenaExtends A A' ∧
      A'.valid res ∧ A'.denote res = .succ (A.denote a)
  h_intern_max : ∀ fuel locs gls mem (A : LevelArena mem) a b rest ctrl st',
    A.valid a → A.valid b →
    byteEvalInstr env fuel (.call Generated.Vertical.FuncId.level_intern)
      { locals := locs, globals := gls, mem := mem, stack := b :: a :: 2 :: rest } = .ok ctrl st' →
    ctrl = .normal ∧ st'.locals = locs ∧
    ∃ (res : UInt32) (A' : LevelArena st'.mem),
      st'.stack = res :: rest ∧ ArenaExtends A A' ∧
      A'.valid res ∧ A'.denote res = .max (A.denote a) (A.denote b)
  h_intern_imax : ∀ fuel locs gls mem (A : LevelArena mem) a b rest ctrl st',
    A.valid a → A.valid b →
    byteEvalInstr env fuel (.call Generated.Vertical.FuncId.level_intern)
      { locals := locs, globals := gls, mem := mem, stack := b :: a :: 3 :: rest } = .ok ctrl st' →
    ctrl = .normal ∧ st'.locals = locs ∧
    ∃ (res : UInt32) (A' : LevelArena st'.mem),
      st'.stack = res :: rest ∧ ArenaExtends A A' ∧
      A'.valid res ∧ A'.denote res = .imax (A.denote a) (A.denote b)

theorem LevelArena.load32_tag {mem : ByteMem} (A : LevelArena mem) {id : UInt32} (hval : A.valid id) :
    mem.load32 (levelAddr id) = some (mem.read32 (levelAddr id)) :=
  levelAddr_load0 mem id A.mem_ok (A.valid_bound id hval)

theorem LevelArena.load32_a {mem : ByteMem} (A : LevelArena mem) {id : UInt32} (hval : A.valid id) :
    mem.load32 (levelAddr id + 4) = some (mem.read32 (levelAddr id + 4)) :=
  levelAddr_load4 mem id A.mem_ok (A.valid_bound id hval)

theorem LevelArena.load32_b {mem : ByteMem} (A : LevelArena mem) {id : UInt32} (hval : A.valid id) :
    mem.load32 (levelAddr id + 8) = some (mem.read32 (levelAddr id + 8)) :=
  levelAddr_load8 mem id A.mem_ok (A.valid_bound id hval)

theorem levelAddr_fold (id : UInt32) : (0x05000000 : UInt32) + (id <<< 4) = levelAddr id := rfl


theorem level_is_nonzero_bytecode_sound {env : ModuleEnv} (H : LevelOrderBytecodeEnv env) :
    ∀ fuel locs gls mem (A : LevelArena mem) l rest ctrl st',
      A.valid l →
      byteEvalInstr env fuel (.call Generated.FuncId.level_is_nonzero)
        { locals := locs, globals := gls, mem := mem, stack := l :: rest } = .ok ctrl st' →
      ctrl = .normal ∧ st'.locals = locs ∧ st'.globals = gls ∧ st'.mem = mem ∧
      ∃ r : UInt32, st'.stack = r :: rest ∧ (r ≠ 0 → ∀ ρ, 0 < (A.denote l).eval ρ) := by
  intro fuel
  refine Nat.strongRecOn fuel (fun fuel ih => ?_)
  · intro locs gls mem A l rest ctrl st' hl hcall
    obtain ⟨rfl, fsub, spec, body, args, cs, ctrlC, resSt, rv, hfsub, henv, hdec, hpop, hctrlC, hevC, htake, hstEq⟩ :=
      byteEvalInstr_call_elim hcall
    rw [H.h_is_nonzero_code] at henv; cases henv
    rw [decode_level_is_nonzero] at hdec; cases hdec
    simp only [popArgs, List.nil_append] at hpop; cases hpop
    have hlt := A.valid_bound l hl
    have hmem := A.mem_ok
    have hld0 := LevelArena.load32_tag A hl
    have hld4 := LevelArena.load32_a A hl
    have hld8 := LevelArena.load32_b A hl
    have htag := LevelArena.read_tag A hl
    have hshl4 : ((4 : UInt32) &&& 31) = 4 := by decide
    have hpre : byteEvalInstrs env 18 [
        .i32Const 0x05000000, .localGet 0, .i32Const 4, .i32Shl, .i32Add, .localSet 1,
        .localGet 1, .i32Load 2 0, .localSet 2]
        { locals := initLocals [l], globals := gls, mem := mem, stack := [] } =
        .ok .normal {
          locals := setAt (setAt (initLocals [l]) 1 (levelAddr l)) 2 (tagOf (A.denote l)),
          globals := gls, mem := mem, stack := [] } := by
      simp [byteEvalInstrs, byteEvalInstr, initLocals, List.getD, hshl4, levelAddr_fold, setAt,
        eff_add_zero, hld0, htag]
    obtain ⟨f1, hf1, h1⟩ := byteEvalInstrs_det_prefix hpre hevC
    cases hden : A.denote l with
    | succ u =>
      have hdet2 : byteEvalInstrs env 25 ([.localGet 2, .i32Const 1, .i32Eq, .ifElse .empty [.i32Const 1, .ret] []] ++
          [.localGet 2, .i32Const 2, .i32Eq,
           .ifElse .empty [
             .localGet 1, .i32Const 4, .i32Add, .i32Load 2 0, .call Generated.FuncId.level_is_nonzero,
             .ifElse .empty [.i32Const 1, .ret] [],
             .localGet 1, .i32Const 8, .i32Add, .i32Load 2 0, .call Generated.FuncId.level_is_nonzero, .ret] [],
           .localGet 2, .i32Const 3, .i32Eq,
           .ifElse .empty [
             .localGet 1, .i32Const 8, .i32Add, .i32Load 2 0, .call Generated.FuncId.level_is_nonzero, .ret] [],
           .i32Const 0])
          { locals := setAt (setAt (initLocals [l]) 1 (levelAddr l)) 2 (tagOf (A.denote l)),
            globals := gls, mem := mem, stack := [] } =
          .ok .ret {
            locals := setAt (setAt (initLocals [l]) 1 (levelAddr l)) 2 1,
            globals := gls, mem := mem, stack := [1] } := by
        simp [byteEvalInstrs, byteEvalInstr, hden, tagOf, setAt, boolToU32_ne_zero]
      obtain ⟨_, rfl⟩ := byteEvalInstrs_det hdet2 h1
      simp only [takeResults, Option.some.injEq] at htake; subst htake
      rw [hstEq]; exact ⟨rfl, rfl, rfl, rfl, 1, rfl, fun _ ρ => by simp [MathLevel.eval]⟩
    | zero =>
      have hdet : byteEvalInstrs env 40 [
          .localGet 2, .i32Const 1, .i32Eq, .ifElse .empty [.i32Const 1, .ret] [],
          .localGet 2, .i32Const 2, .i32Eq,
          .ifElse .empty [
            .localGet 1, .i32Const 4, .i32Add, .i32Load 2 0, .call Generated.FuncId.level_is_nonzero,
            .ifElse .empty [.i32Const 1, .ret] [],
            .localGet 1, .i32Const 8, .i32Add, .i32Load 2 0, .call Generated.FuncId.level_is_nonzero, .ret] [],
          .localGet 2, .i32Const 3, .i32Eq,
          .ifElse .empty [
            .localGet 1, .i32Const 8, .i32Add, .i32Load 2 0, .call Generated.FuncId.level_is_nonzero, .ret] [],
          .i32Const 0]
          { locals := setAt (setAt (initLocals [l]) 1 (levelAddr l)) 2 (tagOf (A.denote l)),
            globals := gls, mem := mem, stack := [] } =
          .ok .normal {
            locals := setAt (setAt (initLocals [l]) 1 (levelAddr l)) 2 0,
            globals := gls, mem := mem, stack := [0] } := by
        simp [byteEvalInstrs, byteEvalInstr, hden, tagOf, setAt, boolToU32_ne_zero]
      obtain ⟨_, rfl⟩ := byteEvalInstrs_det hdet h1
      simp only [takeResults, Option.some.injEq] at htake; subst htake
      rw [hstEq]; exact ⟨rfl, rfl, rfl, rfl, 0, rfl, fun h0 => absurd rfl h0⟩
    | param p =>
      have hdet : byteEvalInstrs env 40 [
          .localGet 2, .i32Const 1, .i32Eq, .ifElse .empty [.i32Const 1, .ret] [],
          .localGet 2, .i32Const 2, .i32Eq,
          .ifElse .empty [
            .localGet 1, .i32Const 4, .i32Add, .i32Load 2 0, .call Generated.FuncId.level_is_nonzero,
            .ifElse .empty [.i32Const 1, .ret] [],
            .localGet 1, .i32Const 8, .i32Add, .i32Load 2 0, .call Generated.FuncId.level_is_nonzero, .ret] [],
          .localGet 2, .i32Const 3, .i32Eq,
          .ifElse .empty [
            .localGet 1, .i32Const 8, .i32Add, .i32Load 2 0, .call Generated.FuncId.level_is_nonzero, .ret] [],
          .i32Const 0]
          { locals := setAt (setAt (initLocals [l]) 1 (levelAddr l)) 2 (tagOf (A.denote l)),
            globals := gls, mem := mem, stack := [] } =
          .ok .normal {
            locals := setAt (setAt (initLocals [l]) 1 (levelAddr l)) 2 4,
            globals := gls, mem := mem, stack := [0] } := by
        simp [byteEvalInstrs, byteEvalInstr, hden, tagOf, setAt, boolToU32_ne_zero]
      obtain ⟨_, rfl⟩ := byteEvalInstrs_det hdet h1
      simp only [takeResults, Option.some.injEq] at htake; subst htake
      rw [hstEq]; exact ⟨rfl, rfl, rfl, rfl, 0, rfl, fun h0 => absurd rfl h0⟩
    | max u v =>
      have hspec := A.node_spec l hl; rw [hden] at hspec
      obtain ⟨_, hva, hvb, hda, hdb⟩ := hspec
      have hpre2 : byteEvalInstrs env 20 [
          .localGet 2, .i32Const 1, .i32Eq, .ifElse .empty [.i32Const 1, .ret] [],
          .localGet 2, .i32Const 2, .i32Eq]
          { locals := setAt (setAt (initLocals [l]) 1 (levelAddr l)) 2 (tagOf (A.denote l)),
            globals := gls, mem := mem, stack := [] } =
          .ok .normal {
            locals := setAt (setAt (initLocals [l]) 1 (levelAddr l)) 2 2,
            globals := gls, mem := mem, stack := [1] } := by
        simp [byteEvalInstrs, byteEvalInstr, hden, tagOf, setAt, boolToU32, boolToU32_ne_zero]
      obtain ⟨f2, hf2, h2⟩ := byteEvalInstrs_det_prefix hpre2 h1
      rcases byteEvalInstrs_ifEmpty_elim h2 with ⟨_, f3, hf3, hbr⟩ | ⟨habs, _⟩
      · have hloadA : byteEvalInstrs env 12 [
            .localGet 1, .i32Const 4, .i32Add, .i32Load 2 0]
            { locals := setAt (setAt (initLocals [l]) 1 (levelAddr l)) 2 2,
              globals := gls, mem := mem, stack := [] } =
            .ok .normal {
              locals := setAt (setAt (initLocals [l]) 1 (levelAddr l)) 2 2,
              globals := gls, mem := mem, stack := [mem.read32 (levelAddr l + 4)] } := by
          simp [byteEvalInstrs, byteEvalInstr, setAt, eff_add_zero, hld4]
        rcases hbr with ⟨stM, hbn | hbn, _⟩ | ⟨rfl, hbr⟩ | ⟨_, hbrC, _⟩
        · exact False.elim (byteEvalInstrs_snoc_ret_ne_normal (xs := [
            .localGet 1, .i32Const 4, .i32Add, .i32Load 2 0, .call Generated.FuncId.level_is_nonzero,
            .ifElse .empty [.i32Const 1, .ret] [],
            .localGet 1, .i32Const 8, .i32Add, .i32Load 2 0, .call Generated.FuncId.level_is_nonzero]) hbn)
        · exact False.elim (byteEvalInstrs_noBr_ne_br hbn)
        · obtain ⟨f4, hf4, h4⟩ := byteEvalInstrs_det_prefix hloadA hbr
          obtain ⟨f5, stA, hf5, hcA, h5⟩ := byteEvalInstrs_call_cons_elim h4
          obtain ⟨_, hlocA, hgA, hmA, rA, hstkA, hnzA⟩ := ih f5 (by omega) _ gls mem A _ [] .normal stA hva hcA
          have h5' : byteEvalInstrs env f5
              [.ifElse .empty [.i32Const 1, .ret] [],
               .localGet 1, .i32Const 8, .i32Add, .i32Load 2 0, .call Generated.FuncId.level_is_nonzero, .ret]
              { locals := stA.locals, globals := stA.globals, mem := stA.mem, stack := [rA] } = .ok .ret resSt := by
            rcases stA with ⟨lA, gA, mA, sA⟩; dsimp only at hstkA; subst hstkA; exact h5
          rcases byteEvalInstrs_ifEmpty_elim h5' with ⟨hrA, _, _, hth⟩ | ⟨_, f6, hf6, hcont⟩
          · rcases hth with ⟨_, h0 | h0, _⟩ | ⟨_, h0⟩ | ⟨_, hc, _⟩
            · exact False.elim (byteEvalInstrs_snoc_ret_ne_normal (xs := [.i32Const 1]) h0)
            · exact False.elim (byteEvalInstrs_noBr_ne_br h0)
            · obtain ⟨_, hstEq'⟩ := byteEvalInstrs_const_ret_elim h0
              rw [hstEq'] at htake; simp only [takeResults, Option.some.injEq] at htake; subst htake
              have hrAne0 : rA ≠ 0 := by intro h0'; subst h0'; simp at hrA
              rw [hstEq, hstEq', hgA, hmA]
              exact ⟨rfl, rfl, rfl, rfl, 1, rfl, fun _ ρ => by
                have := hnzA hrAne0 ρ; rw [hda] at this; simp only [MathLevel.eval, Nat.max_def]; split <;> omega⟩
            · cases hc
          · rw [hlocA, hgA, hmA] at hcont
            have hloadB : byteEvalInstrs env 12 [
                .localGet 1, .i32Const 8, .i32Add, .i32Load 2 0]
                ⟨setAt (setAt (initLocals [l]) 1 (levelAddr l)) 2 2, gls, mem, []⟩ =
                .ok .normal ⟨setAt (setAt (initLocals [l]) 1 (levelAddr l)) 2 2, gls, mem, [mem.read32 (levelAddr l + 8)]⟩ := by
              simp [byteEvalInstrs, byteEvalInstr, setAt, eff_add_zero, hld8]
            obtain ⟨f7, hf7, h7⟩ := byteEvalInstrs_det_prefix hloadB hcont
            obtain ⟨f8, stB, hf8, hcB, h8⟩ := byteEvalInstrs_call_cons_elim h7
            obtain ⟨_, _, hgB, hmB, rB, hstkB, hnzB⟩ := ih f8 (by omega) _ gls mem A _ [] .normal stB hvb hcB
            cases f8 with | zero => simp [byteEvalInstrs] at h8 | succ f9 =>
            cases f9 with | zero => simp [byteEvalInstrs, byteEvalInstr] at h8 | succ _ =>
            simp only [byteEvalInstrs, byteEvalInstr] at h8; cases h8
            rw [hstkB] at htake; simp only [takeResults, Option.some.injEq] at htake; subst htake
            rw [hstEq, hgB, hmB]
            exact ⟨rfl, rfl, rfl, rfl, rB, rfl, fun hrB ρ => by
              have := hnzB hrB ρ; rw [hdb] at this; simp only [MathLevel.eval, Nat.max_def]; split <;> omega⟩
        · rw [hbrC] at hctrlC; rcases hctrlC with hc | hc <;> cases hc
      · simp at habs
    | imax u v =>
      have hspec := A.node_spec l hl; rw [hden] at hspec
      obtain ⟨_, _, hvb, _, hdb⟩ := hspec
      have hpre2 : byteEvalInstrs env 28 [
          .localGet 2, .i32Const 1, .i32Eq, .ifElse .empty [.i32Const 1, .ret] [],
          .localGet 2, .i32Const 2, .i32Eq,
          .ifElse .empty [
            .localGet 1, .i32Const 4, .i32Add, .i32Load 2 0, .call Generated.FuncId.level_is_nonzero,
            .ifElse .empty [.i32Const 1, .ret] [],
            .localGet 1, .i32Const 8, .i32Add, .i32Load 2 0, .call Generated.FuncId.level_is_nonzero, .ret] [],
          .localGet 2, .i32Const 3, .i32Eq]
          { locals := setAt (setAt (initLocals [l]) 1 (levelAddr l)) 2 (tagOf (A.denote l)),
            globals := gls, mem := mem, stack := [] } =
          .ok .normal {
            locals := setAt (setAt (initLocals [l]) 1 (levelAddr l)) 2 3,
            globals := gls, mem := mem, stack := [1] } := by
        simp [byteEvalInstrs, byteEvalInstr, hden, tagOf, setAt, boolToU32, boolToU32_ne_zero]
      obtain ⟨f2, hf2, h2⟩ := byteEvalInstrs_det_prefix hpre2 h1
      rcases byteEvalInstrs_ifEmpty_elim h2 with ⟨_, f3, hf3, hbr⟩ | ⟨habs, _⟩
      · have hloadB : byteEvalInstrs env 12 [
            .localGet 1, .i32Const 8, .i32Add, .i32Load 2 0]
            { locals := setAt (setAt (initLocals [l]) 1 (levelAddr l)) 2 3,
              globals := gls, mem := mem, stack := [] } =
            .ok .normal {
              locals := setAt (setAt (initLocals [l]) 1 (levelAddr l)) 2 3,
              globals := gls, mem := mem, stack := [mem.read32 (levelAddr l + 8)] } := by
          simp [byteEvalInstrs, byteEvalInstr, setAt, eff_add_zero, hld8]
        rcases hbr with ⟨_, hbn | hbn, _⟩ | ⟨rfl, hbr⟩ | ⟨_, hbrC, _⟩
        · exact False.elim (byteEvalInstrs_snoc_ret_ne_normal (xs := [
            .localGet 1, .i32Const 8, .i32Add, .i32Load 2 0, .call Generated.FuncId.level_is_nonzero]) hbn)
        · exact False.elim (byteEvalInstrs_noBr_ne_br hbn)
        · obtain ⟨f4, hf4, h4⟩ := byteEvalInstrs_det_prefix hloadB hbr
          obtain ⟨f5, stB, hf5, hcB, h5⟩ := byteEvalInstrs_call_cons_elim h4
          obtain ⟨_, _, hgB, hmB, rB, hstkB, hnzB⟩ := ih f5 (by omega) _ gls mem A _ [] .normal stB hvb hcB
          cases f5 with | zero => simp [byteEvalInstrs] at h5 | succ f6 =>
          cases f6 with | zero => simp [byteEvalInstrs, byteEvalInstr] at h5 | succ _ =>
          simp only [byteEvalInstrs, byteEvalInstr] at h5; cases h5
          rw [hstkB] at htake; simp only [takeResults, Option.some.injEq] at htake; subst htake
          rw [hstEq, hgB, hmB]
          exact ⟨rfl, rfl, rfl, rfl, rB, rfl, fun hrB ρ => by
            have hpos := hnzB hrB ρ; rw [hdb] at hpos
            have hvne : v.eval ρ ≠ 0 := by omega
            simp only [MathLevel.eval, hvne, ↓reduceIte, Nat.max_def]; split <;> omega⟩
        · rw [hbrC] at hctrlC; rcases hctrlC with hc | hc <;> cases hc
      · simp at habs

/-- **DISCHARGED (`h_mk_succ`)**: Direct real-bytecode soundness of `$level_mk_succ` (func 30, 10 bytes). -/
theorem LevelOrderBytecodeEnv.h_mk_succ {env : ModuleEnv} (H : LevelOrderBytecodeEnv env) :
    ∀ fuel locs gls mem (A : LevelArena mem) l rest ctrl st',
      A.valid l →
      byteEvalInstr env fuel (.call Deep.FuncId.level_mk_succ)
        { locals := locs, globals := gls, mem := mem, stack := l :: rest } = .ok ctrl st' →
      ctrl = .normal ∧ st'.locals = locs ∧
      ∃ (res : UInt32) (A' : LevelArena st'.mem),
        st'.stack = res :: rest ∧ ArenaExtends A A' ∧
        A'.valid res ∧ A'.denote res = .succ (A.denote l) := by
  intro fuel locs gls mem A l rest ctrl st' hl hcall
  obtain ⟨rfl, fsub, spec, body, args, cs, ctrlC, resSt, rv, _, henv, hdec, hpop, _, hevC, htake, hstEq⟩ :=
    byteEvalInstr_call_elim hcall
  rw [H.h_mk_succ_code] at henv; cases henv
  rw [decode_level_mk_succ] at hdec; cases hdec
  simp only [popArgs, List.nil_append] at hpop; cases hpop
  have hpre : byteEvalInstrs env 10 [.i32Const 1, .localGet 0, .i32Const 0]
      { locals := initLocals [l], globals := gls, mem := mem, stack := [] } =
      .ok .normal { locals := initLocals [l], globals := gls, mem := mem, stack := [0, l, 1] } := by
    simp [byteEvalInstrs, byteEvalInstr, initLocals, List.getD]
  obtain ⟨f1, _, h1⟩ := byteEvalInstrs_det_prefix hpre hevC
  obtain ⟨f2, stI, _, hcI, h2⟩ := byteEvalInstrs_call_cons_elim h1
  obtain ⟨rfl, rfl⟩ := byteEvalInstrs_nil_elim h2
  obtain ⟨_, _, res, A', hstkI, hextI, hvr, hdr⟩ := H.h_intern_succ f2 _ gls mem A l [] .normal resSt hl hcI
  rw [hstkI] at htake; simp only [takeResults, Option.some.injEq] at htake; subst htake
  rw [hstEq]
  exact ⟨rfl, rfl, res, A', rfl, hextI, hvr, hdr⟩


end Proofs.LevelOrder
