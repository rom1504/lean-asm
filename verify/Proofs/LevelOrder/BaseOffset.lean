import Proofs.LevelOrder.Semantics
import Proofs.LevelOrder.EvalHelpers
import Proofs.LevelOrder.Decode

namespace Proofs.LevelOrder

open Wasm Kernel Generated Generated.Deep Proofs.LevelZero Proofs.LevelAlgebra

-- =============================================================================
-- 4. Arbitrary-Fuel Soundness of `$level_get_base` & `$level_get_offset`
-- =============================================================================

/-- Arbitrary-fuel soundness of the `$level_get_base` loop (works for ANY `env` and ANY `fuel`). -/
theorem eval_level_get_base_loop_sound (env : ModuleEnv) (mem : ByteMem) (A : LevelArena mem) :
    ∀ fuel (st : ByteState) ctrl st',
      st.mem = mem → st.stack = [] → A.valid (st.locals 0) →
      byteEvalInstr env fuel (.loop .empty levelGetBaseLoopBody) st = .ok ctrl st' →
      ctrl = .normal ∧ st'.mem = mem ∧ st'.globals = st.globals ∧ st'.stack = [] ∧
      A.valid (st'.locals 0) ∧ A.denote (st'.locals 0) = (A.denote (st.locals 0)).base := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ h; simp [byteEvalInstr] at h
  | succ f ih =>
    intro st ctrl st' hm hstk hval h
    rcases st with ⟨locs, gls, m, stk⟩
    dsimp only at hm hstk hval
    cases hm; cases hstk
    have hbd := A.valid_bound (locs 0) hval
    have hld0 := levelAddr_load0 mem (locs 0) A.mem_ok hbd
    have hspec := A.node_spec (locs 0) hval
    simp only [byteEvalInstr] at h
    cases hb : byteEvalInstrs env f levelGetBaseLoopBody { locals := locs, globals := gls, mem := mem, stack := [] } with
    | trap _ => rw [hb] at h; cases h
    | ok cb stb =>
      rw [hb] at h
      cases hden : A.denote (locs 0) with
      | succ inner =>
        rw [hden] at hspec
        obtain ⟨htag, hva, hda⟩ := hspec
        have hld4 := levelAddr_load4 mem (locs 0) A.mem_ok hbd
        have hld0' : mem.load32 ((0x05000000 : UInt32) + (locs 0 <<< (4 &&& 31))) = some 1 := htag ▸ hld0
        have hld4' : mem.load32 ((0x05000000 : UInt32) + (locs 0 <<< (4 &&& 31)) + 4) =
            some (mem.read32 (levelAddr (locs 0) + 4)) := hld4
        have hdet : byteEvalInstrs env 20 levelGetBaseLoopBody
            { locals := locs, globals := gls, mem := mem, stack := [] } =
            .ok (.br 0) {
              locals := setAt (setAt locs 1 (levelAddr (locs 0))) 0 (mem.read32 (levelAddr (locs 0) + 4)),
              globals := gls, mem := mem, stack := [] } := by
          unfold levelGetBaseLoopBody
          simp only [byteEvalInstrs, byteEvalInstr, setAt, beq_self_eq_true, ↓reduceIte,
            eff_add_zero, hld0', hld4', boolToU32_ne_zero]
          rfl
        obtain ⟨rfl, rfl⟩ := byteEvalInstrs_det hb hdet
        have hrec := ih _ ctrl st' rfl rfl (by simp only [setAt, beq_self_eq_true, ↓reduceIte]; exact hva) h
        obtain ⟨hc, hm', hg', hs', hv', hd'⟩ := hrec
        refine ⟨hc, hm', hg', hs', hv', ?_⟩
        rw [hd']
        simp only [setAt, beq_self_eq_true, ↓reduceIte, hda, hden, MathLevel.base]
      | zero | max _ _ | imax _ _ | param _ =>
        rw [hden] at hspec
        have htagNe : mem.read32 (levelAddr (locs 0)) ≠ 1 := by
          try (rw [hspec]; decide)
          try (rw [hspec.1]; decide)
        have hbeqF : (mem.read32 (levelAddr (locs 0)) == 1) = false :=
          beq_eq_false_iff_ne.mpr htagNe
        have hld0' : mem.load32 ((0x05000000 : UInt32) + (locs 0 <<< (4 &&& 31))) =
            some (mem.read32 (levelAddr (locs 0))) := hld0
        have hdet : byteEvalInstrs env 20 levelGetBaseLoopBody
            { locals := locs, globals := gls, mem := mem, stack := [] } =
            .ok .normal { locals := setAt locs 1 (levelAddr (locs 0)), globals := gls, mem := mem, stack := [] } := by
          unfold levelGetBaseLoopBody
          simp only [byteEvalInstrs, byteEvalInstr, setAt, beq_self_eq_true, ↓reduceIte,
            eff_add_zero, hld0', hbeqF, boolToU32_ne_zero]
          rfl
        obtain ⟨rfl, rfl⟩ := byteEvalInstrs_det hb hdet
        cases h
        refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
        · simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; exact hval
        · simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hden, MathLevel.base]

/-- Arbitrary-fuel soundness of the `$level_get_offset` loop (works for ANY `env` and ANY `fuel`). -/
theorem eval_level_get_offset_loop_sound (env : ModuleEnv) (mem : ByteMem) (A : LevelArena mem) :
    ∀ fuel (st : ByteState) ctrl st',
      st.mem = mem → st.stack = [] → A.valid (st.locals 0) →
      (st.locals 2).toNat + (A.denote (st.locals 0)).succOffset < 2 ^ 32 →
      byteEvalInstr env fuel (.loop .empty levelGetOffsetLoopBody) st = .ok ctrl st' →
      ctrl = .normal ∧ st'.mem = mem ∧ st'.globals = st.globals ∧ st'.stack = [] ∧
      (st'.locals 2).toNat = (st.locals 2).toNat + (A.denote (st.locals 0)).succOffset := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ h; simp [byteEvalInstr] at h
  | succ f ih =>
    intro st ctrl st' hm hstk hval hlt h
    rcases st with ⟨locs, gls, m, stk⟩
    dsimp only at hm hstk hval hlt
    cases hm; cases hstk
    have hbd := A.valid_bound (locs 0) hval
    have hld0 := levelAddr_load0 mem (locs 0) A.mem_ok hbd
    have hspec := A.node_spec (locs 0) hval
    simp only [byteEvalInstr] at h
    cases hb : byteEvalInstrs env f levelGetOffsetLoopBody { locals := locs, globals := gls, mem := mem, stack := [] } with
    | trap _ => rw [hb] at h; cases h
    | ok cb stb =>
      rw [hb] at h
      cases hden : A.denote (locs 0) with
      | succ inner =>
        rw [hden] at hspec
        obtain ⟨htag, hva, hda⟩ := hspec
        have hld4 := levelAddr_load4 mem (locs 0) A.mem_ok hbd
        have hld0' : mem.load32 ((0x05000000 : UInt32) + (locs 0 <<< (4 &&& 31))) = some 1 := htag ▸ hld0
        have hld4' : mem.load32 ((0x05000000 : UInt32) + (locs 0 <<< (4 &&& 31)) + 4) =
            some (mem.read32 (levelAddr (locs 0) + 4)) := hld4
        let stNext : ByteState := {
          locals := setAt (setAt (setAt locs 1 (levelAddr (locs 0))) 0
              (mem.read32 (levelAddr (locs 0) + 4))) 2 (locs 2 + 1)
          globals := gls, mem := mem, stack := [] }
        have hdet : byteEvalInstrs env 26 levelGetOffsetLoopBody
            { locals := locs, globals := gls, mem := mem, stack := [] } = .ok (.br 0) stNext := by
          unfold levelGetOffsetLoopBody
          simp only [byteEvalInstrs, byteEvalInstr, setAt, beq_self_eq_true, ↓reduceIte,
            eff_add_zero, hld0', hld4', boolToU32_ne_zero]
          rfl
        obtain ⟨rfl, rfl⟩ := byteEvalInstrs_det hb hdet
        rw [hden, MathLevel.succOffset] at hlt
        have hadd1 : (locs 2 + 1).toNat = (locs 2).toNat + 1 := by
          rw [UInt32.toNat_add]; have h1 : (1 : UInt32).toNat = 1 := rfl
          rw [h1, Nat.mod_eq_of_lt (by omega)]
        have hrec := ih stNext ctrl st' rfl rfl
          (by simp only [stNext, setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; exact hva)
          (by simp only [stNext, setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hda, hadd1]; omega)
          h
        obtain ⟨hc, hm', hg', hs', hl2'⟩ := hrec
        refine ⟨hc, hm', hg', hs', ?_⟩
        simp only [stNext, setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hda, hadd1] at hl2'
        simp only [hden, MathLevel.succOffset]; omega
      | zero | max _ _ | imax _ _ | param _ =>
        rw [hden] at hspec
        have htagNe : mem.read32 (levelAddr (locs 0)) ≠ 1 := by
          try (rw [hspec]; decide)
          try (rw [hspec.1]; decide)
        have hbeqF : (mem.read32 (levelAddr (locs 0)) == 1) = false :=
          beq_eq_false_iff_ne.mpr htagNe
        have hld0' : mem.load32 ((0x05000000 : UInt32) + (locs 0 <<< (4 &&& 31))) =
            some (mem.read32 (levelAddr (locs 0))) := hld0
        have hdet : byteEvalInstrs env 26 levelGetOffsetLoopBody
            { locals := locs, globals := gls, mem := mem, stack := [] } =
            .ok .normal { locals := setAt locs 1 (levelAddr (locs 0)), globals := gls, mem := mem, stack := [] } := by
          unfold levelGetOffsetLoopBody
          simp only [byteEvalInstrs, byteEvalInstr, setAt, beq_self_eq_true, ↓reduceIte,
            eff_add_zero, hld0', hbeqF, boolToU32_ne_zero]
          rfl
        obtain ⟨rfl, rfl⟩ := byteEvalInstrs_det hb hdet
        cases h
        refine ⟨rfl, rfl, rfl, rfl, ?_⟩
        simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hden, MathLevel.succOffset, Nat.add_zero]

/-- Arbitrary-fuel call soundness of `$level_get_base`. -/
theorem eval_level_get_base_call_sound {env : ModuleEnv}
    (h_base : env Generated.FuncId.level_get_base =
      some { numParams := 1, numResults := 1, rawBytes := Generated.rawBody_level_get_base })
    {fuel : Nat} {locs gls : Nat → UInt32} {mem : ByteMem} (A : LevelArena mem)
    {l : UInt32} {rest : List UInt32} {ctrl : Control} {st' : ByteState}
    (hl : A.valid l)
    (h : byteEvalInstr env fuel (.call Generated.FuncId.level_get_base)
      { locals := locs, globals := gls, mem := mem, stack := l :: rest } = .ok ctrl st') :
    ctrl = .normal ∧ st'.locals = locs ∧ st'.globals = gls ∧ st'.mem = mem ∧
    ∃ base, st'.stack = base :: rest ∧ A.valid base ∧ A.denote base = (A.denote l).base := by
  obtain ⟨rfl, f, spec, body, args, callerStack, ctrlC, resSt, retVals,
    _, henv, hdec, hpop, hctrlC, hev, htake, rfl⟩ := byteEvalInstr_call_elim h
  rw [h_base] at henv; cases henv
  rw [decode_level_get_base] at hdec; cases hdec
  simp only [popArgs, List.nil_append] at hpop; cases hpop
  cases f with
  | zero => simp [byteEvalInstrs] at hev
  | succ f1 =>
    simp only [byteEvalInstrs] at hev
    cases hlp : byteEvalInstr env f1 (.loop .empty levelGetBaseLoopBody)
        { locals := initLocals [l], globals := gls, mem := mem, stack := [] } with
    | trap _ => rw [hlp] at hev; cases hev
    | ok c1 st1 =>
      rw [hlp] at hev
      obtain ⟨rfl, hm1, hg1, hs1, hv1, hd1⟩ := eval_level_get_base_loop_sound env mem A f1 _ c1 st1 rfl rfl hl hlp
      cases f1 with
      | zero => simp [byteEvalInstrs] at hev
      | succ f2 =>
        cases f2 with
        | zero => simp [byteEvalInstrs, byteEvalInstr] at hev
        | succ f3 =>
          simp only [byteEvalInstrs, byteEvalInstr, hs1] at hev
          cases hev
          simp only [takeResults, Option.some.injEq] at htake
          subst htake
          exact ⟨rfl, rfl, hg1, hm1, st1.locals 0, rfl, hv1, hd1⟩

/-- Arbitrary-fuel call soundness of `$level_get_offset`. -/
theorem eval_level_get_offset_call_sound {env : ModuleEnv}
    (h_off : env Generated.FuncId.level_get_offset =
      some { numParams := 1, numResults := 1, rawBytes := Generated.rawBody_level_get_offset })
    {fuel : Nat} {locs gls : Nat → UInt32} {mem : ByteMem} (A : LevelArena mem)
    {l : UInt32} {rest : List UInt32} {ctrl : Control} {st' : ByteState}
    (hl : A.valid l)
    (h : byteEvalInstr env fuel (.call Generated.FuncId.level_get_offset)
      { locals := locs, globals := gls, mem := mem, stack := l :: rest } = .ok ctrl st') :
    ctrl = .normal ∧ st'.locals = locs ∧ st'.globals = gls ∧ st'.mem = mem ∧
    ∃ off, st'.stack = off :: rest ∧ off.toNat = (A.denote l).succOffset := by
  obtain ⟨rfl, f, spec, body, args, callerStack, ctrlC, resSt, retVals,
    _, henv, hdec, hpop, hctrlC, hev, htake, rfl⟩ := byteEvalInstr_call_elim h
  rw [h_off] at henv; cases henv
  rw [decode_level_get_offset] at hdec; cases hdec
  simp only [popArgs, List.nil_append] at hpop; cases hpop
  cases f with
  | zero => simp [byteEvalInstrs] at hev
  | succ f1 =>
    simp only [byteEvalInstrs] at hev
    cases hlp : byteEvalInstr env f1 (.loop .empty levelGetOffsetLoopBody)
        { locals := initLocals [l], globals := gls, mem := mem, stack := [] } with
    | trap _ => rw [hlp] at hev; cases hev
    | ok c1 st1 =>
      rw [hlp] at hev
      have hlt0 : (initLocals [l] 2).toNat + (A.denote l).succOffset < 2 ^ 32 := by
        have h0 : (initLocals [l] 2).toNat = 0 := rfl
        have hbound := LevelArena.succOffset_lt A l hl
        unfold Kernel.levelMaxEntries at hbound
        omega
      obtain ⟨rfl, hm1, hg1, hs1, ho1⟩ :=
        eval_level_get_offset_loop_sound env mem A f1 _ c1 st1 rfl rfl hl hlt0 hlp
      cases f1 with
      | zero => simp [byteEvalInstrs] at hev
      | succ f2 =>
        cases f2 with
        | zero => simp [byteEvalInstrs, byteEvalInstr] at hev
        | succ f3 =>
          simp only [byteEvalInstrs, byteEvalInstr, hs1] at hev
          cases hev
          simp only [takeResults, Option.some.injEq] at htake
          subst htake
          have h0 : (initLocals [l] 2).toNat = 0 := rfl
          rw [h0, Nat.zero_add] at ho1
          exact ⟨rfl, rfl, hg1, hm1, st1.locals 2, rfl, ho1⟩

-- =============================================================================
-- 5. `LevelOrderEnv` & Chunk-by-Chunk Soundness of `$level_is_geq_core`
-- =============================================================================


structure LevelOrderEnv (env : ModuleEnv) : Prop where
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
  h_mk_succ : ∀ fuel locs gls mem (A : LevelArena mem) l rest ctrl st',
    A.valid l →
    byteEvalInstr env fuel (.call Deep.FuncId.level_mk_succ)
      { locals := locs, globals := gls, mem := mem, stack := l :: rest } = .ok ctrl st' →
    ctrl = .normal ∧ st'.locals = locs ∧
    ∃ (res : UInt32) (A' : LevelArena st'.mem),
      st'.stack = res :: rest ∧ ArenaExtends A A' ∧
      A'.valid res ∧ A'.denote res = .succ (A.denote l)
  h_normalize : ∀ fuel locs gls mem (A : LevelArena mem) l rest ctrl st',
    A.valid l →
    byteEvalInstr env fuel (.call Deep.FuncId.level_normalize)
      { locals := locs, globals := gls, mem := mem, stack := l :: rest } = .ok ctrl st' →
    ctrl = .normal ∧ st'.locals = locs ∧
    ∃ (res : UInt32) (A' : LevelArena st'.mem),
      st'.stack = res :: rest ∧ ArenaExtends A A' ∧
      A'.valid res ∧ (A'.denote res).equiv (A.denote l)

private theorem mathLevel_addSucc_succ (l : MathLevel) (n : Nat) :
    (MathLevel.succ l).addSucc n = l.addSucc (n + 1) := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [MathLevel.addSucc, ih]

/--
  Discharged loop soundness for `$level_mk_succ_n` directly over its real 30-byte bytecode:
  every terminating execution of the loop in `$level_mk_succ_n` extends `LevelArena` and
  computes `(A.denote (st.locals 0)).addSucc (st.locals 1).toNat`.
-/
private theorem eval_level_mk_succ_n_loop_sound {env : ModuleEnv} (H : LevelOrderEnv env) :
    ∀ fuel st (A : LevelArena st.mem) ctrl st',
      st.stack = [] →
      A.valid (st.locals 0) →
      byteEvalInstr env fuel (.loop .empty levelMkSuccNLoopBody) st = .ok ctrl st' →
      ctrl = .br 0 ∧ st'.stack = [] ∧
      ∃ (A' : LevelArena st'.mem),
        ArenaExtends A A' ∧ A'.valid (st'.locals 0) ∧
        A'.denote (st'.locals 0) = (A.denote (st.locals 0)).addSucc (st.locals 1).toNat := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ h; simp [byteEvalInstr] at h
  | succ f ih =>
    intro st A ctrl st' hstk hval hloop
    simp only [byteEvalInstr] at hloop
    -- Unroll the loop body: [.localGet 1, .i32Eqz, .brIf 1, ...]
    have hbody : ∀ {cb stb},
        byteEvalInstrs env f levelMkSuccNLoopBody st = .ok cb stb →
        (st.locals 1 = 0 ∧ cb = .br 1 ∧ stb = st) ∨
        (st.locals 1 ≠ 0 ∧ cb = .br 0 ∧ stb.stack = [] ∧
         ∃ (res : UInt32) (A1 : LevelArena stb.mem),
           stb.locals 0 = res ∧ stb.locals 1 = st.locals 1 - 1 ∧
           ArenaExtends A A1 ∧ A1.valid res ∧ A1.denote res = .succ (A.denote (st.locals 0))) := by
      intro cb stb h
      cases st with | mk locs gls mem stk =>
      simp only at hstk hval h ⊢; subst hstk
      have hpre1 : byteEvalInstrs env 6 [.localGet 1, .i32Eqz]
          { locals := locs, globals := gls, mem := mem, stack := [] } =
          .ok .normal { locals := locs, globals := gls, mem := mem, stack := [boolToU32 (locs 1 == 0)] } := rfl
      have hstep1 : ∀ f0, byteEvalInstr env (f0 + 1) (.localGet 1)
          { locals := locs, globals := gls, mem := mem, stack := [] } =
          .ok .normal { locals := locs, globals := gls, mem := mem, stack := [locs 1] } := fun _ => rfl
      obtain ⟨f1, _, h1⟩ := byteEvalInstrs_step hstep1 h
      have hstep2 : ∀ f0, byteEvalInstr env (f0 + 1) .i32Eqz
          { locals := locs, globals := gls, mem := mem, stack := [locs 1] } =
          .ok .normal { locals := locs, globals := gls, mem := mem, stack := [boolToU32 (locs 1 == 0)] } := fun _ => rfl
      obtain ⟨f2, _, h2⟩ := byteEvalInstrs_step hstep2 h1
      by_cases h0 : locs 1 = 0
      · have hbr : ∀ f0, byteEvalInstr env (f0 + 1) (.brIf 1)
            { locals := locs, globals := gls, mem := mem, stack := [boolToU32 (locs 1 == 0)] } =
            .ok (.br 1) { locals := locs, globals := gls, mem := mem, stack := [] } := by
          intro _; simp [byteEvalInstr, h0, boolToU32]
        cases f2 with
        | zero => simp [byteEvalInstrs, byteEvalInstr] at h2
        | succ f2' =>
          simp only [byteEvalInstrs, hbr, ByteEvalResult.ok.injEq] at h2
          exact Or.inl ⟨h0, h2.1.symm, h2.2.symm⟩
      · have hbeq : (locs 1 == 0) = false := beq_false_of_ne h0
        have hnbr : ∀ f0, byteEvalInstr env (f0 + 1) (.brIf 1)
            { locals := locs, globals := gls, mem := mem, stack := [boolToU32 (locs 1 == 0)] } =
            .ok .normal { locals := locs, globals := gls, mem := mem, stack := [] } := by
          intro _; simp [byteEvalInstr, hbeq, boolToU32]
        obtain ⟨f3, _, h3⟩ := byteEvalInstrs_step hnbr h2
        have hget0 : ∀ f0, byteEvalInstr env (f0 + 1) (.localGet 0)
            { locals := locs, globals := gls, mem := mem, stack := [] } =
            .ok .normal { locals := locs, globals := gls, mem := mem, stack := [locs 0] } := fun _ => rfl
        obtain ⟨f4, _, h4⟩ := byteEvalInstrs_step hget0 h3
        simp only [byteEvalInstrs] at h4
        cases hcall : byteEvalInstr env f4 (.call Deep.FuncId.level_mk_succ)
            { locals := locs, globals := gls, mem := mem, stack := [locs 0] } with
        | trap _ => simp [hcall] at h4
        | ok cc stc =>
          obtain ⟨rfl, hlocc, res', A1', hstkc, hext1, hval1, hden1⟩ :=
            H.h_mk_succ f4 locs gls mem A (locs 0) [] cc stc hval hcall
          simp only [hcall] at h4
          cases stc with | mk locsc glsc memc stkc =>
          simp only at hlocc hstkc; rw [hlocc, hstkc] at h4
          have hset0 : ∀ f0, byteEvalInstr env (f0 + 1) (.localSet 0)
              { locals := locs, globals := glsc, mem := memc, stack := [res'] } =
              .ok .normal { locals := setAt locs 0 res', globals := glsc, mem := memc, stack := [] } := fun _ => rfl
          obtain ⟨f5, _, h5⟩ := byteEvalInstrs_step hset0 h4
          have hget1 : ∀ f0, byteEvalInstr env (f0 + 1) (.localGet 1)
              { locals := setAt locs 0 res', globals := glsc, mem := memc, stack := [] } =
              .ok .normal { locals := setAt locs 0 res', globals := glsc, mem := memc, stack := [locs 1] } := by
            intro _; simp [byteEvalInstr, setAt]
          obtain ⟨f6, _, h6⟩ := byteEvalInstrs_step hget1 h5
          have hc1 : ∀ f0, byteEvalInstr env (f0 + 1) (.i32Const 1)
              { locals := setAt locs 0 res', globals := glsc, mem := memc, stack := [locs 1] } =
              .ok .normal { locals := setAt locs 0 res', globals := glsc, mem := memc, stack := [1, locs 1] } := fun _ => rfl
          obtain ⟨f7, _, h7⟩ := byteEvalInstrs_step hc1 h6
          have hsub : ∀ f0, byteEvalInstr env (f0 + 1) .i32Sub
              { locals := setAt locs 0 res', globals := glsc, mem := memc, stack := [1, locs 1] } =
              .ok .normal { locals := setAt locs 0 res', globals := glsc, mem := memc, stack := [locs 1 - 1] } := fun _ => rfl
          obtain ⟨f8, _, h8⟩ := byteEvalInstrs_step hsub h7
          have hset1 : ∀ f0, byteEvalInstr env (f0 + 1) (.localSet 1)
              { locals := setAt locs 0 res', globals := glsc, mem := memc, stack := [locs 1 - 1] } =
              .ok .normal { locals := setAt (setAt locs 0 res') 1 (locs 1 - 1), globals := glsc, mem := memc, stack := [] } := fun _ => rfl
          obtain ⟨f9, _, h9⟩ := byteEvalInstrs_step hset1 h8
          cases f9 with
          | zero => simp [byteEvalInstrs, byteEvalInstr] at h9
          | succ f9' =>
            simp only [byteEvalInstrs, byteEvalInstr, ByteEvalResult.ok.injEq] at h9
            rcases h9 with ⟨rfl, rfl⟩
            exact Or.inr ⟨h0, rfl, rfl, res', A1', by simp [setAt], by simp [setAt], hext1, hval1, hden1⟩
    cases hbe : byteEvalInstrs env f levelMkSuccNLoopBody st with
    | trap _ => simp [hbe] at hloop
    | ok cb stb =>
      rcases hbody hbe with ⟨h0, rfl, rfl⟩ | ⟨hne, rfl, hstkb, res, A1, hl0, hl1, hext1, hval1, hden1⟩
      · simp only [hbe, ByteEvalResult.ok.injEq] at hloop
        rcases hloop with ⟨rfl, rfl⟩
        refine ⟨rfl, hstk, A, ArenaExtends.refl A, hval, ?_⟩
        rw [h0]; rfl
      · simp only [hbe] at hloop
        have hvalb : A1.valid (stb.locals 0) := by rw [hl0]; exact hval1
        obtain ⟨rfl, hstk', A2, hext2, hval2, hden2⟩ := ih stb A1 ctrl st' hstkb hvalb hloop
        refine ⟨rfl, hstk', A2, ArenaExtends.trans hext1 hext2, hval2, ?_⟩
        rw [hden2, hl0, hden1, hl1]
        have hpos : 1 ≤ (st.locals 1).toNat := by
          have : (st.locals 1).toNat ≠ 0 := fun hz => hne (by
            apply UInt32.toNat_inj.mp; exact hz)
          omega
        have hsubNat : (st.locals 1 - 1).toNat = (st.locals 1).toNat - 1 := by
          rw [UInt32.toNat_sub_of_le (st.locals 1) 1 (UInt32.le_iff_toNat_le.mpr (by exact hpos))]
          rfl
        rw [hsubNat, mathLevel_addSucc_succ]
        congr 1; omega

/--
  Discharged soundness of `$level_mk_succ_n` directly against its exact 30-byte Wasm32 bytecode
  `rawBody_level_mk_succ_n` over `ByteMem` (zero unproven hypothesis for `$level_mk_succ_n`!).
-/
theorem LevelOrderEnv.h_mk_succ_n {env : ModuleEnv} (H : LevelOrderEnv env) :
    ∀ fuel locs gls mem (A : LevelArena mem) l n rest ctrl st',
    A.valid l →
    byteEvalInstr env fuel (.call Deep.FuncId.level_mk_succ_n)
      { locals := locs, globals := gls, mem := mem, stack := n :: l :: rest } = .ok ctrl st' →
    ctrl = .normal ∧ st'.locals = locs ∧
    ∃ (res : UInt32) (A' : LevelArena st'.mem),
      st'.stack = res :: rest ∧ ArenaExtends A A' ∧
      A'.valid res ∧ A'.denote res = (A.denote l).addSucc n.toNat := by
  intro fuel locs gls mem A l n rest ctrl st' hval hcall
  cases fuel with
  | zero => simp [byteEvalInstr] at hcall
  | succ f =>
    simp only [byteEvalInstr, H.h_mk_succ_n_code, decode_level_mk_succ_n,
      popArgs, List.nil_append, List.cons_append] at hcall
    cases hbody : byteEvalInstrs env f levelMkSuccNInstrs
        { locals := initLocals [l, n], globals := gls, mem := mem, stack := [] } with
    | trap _ => simp [hbody] at hcall
    | ok cb stb =>
      cases cb with
      | br _ => simp [hbody] at hcall
      | normal | ret =>
        simp only [hbody] at hcall
        -- Step through `.block .empty [.loop .empty levelMkSuccNLoopBody]` then `.localGet 0`
        cases f with
        | zero => simp [byteEvalInstrs] at hbody
        | succ f1 =>
          simp only [levelMkSuccNInstrs, byteEvalInstrs] at hbody
          cases hblk : byteEvalInstr env f1 (.block .empty [.loop .empty levelMkSuccNLoopBody])
              { locals := initLocals [l, n], globals := gls, mem := mem, stack := [] } with
          | trap _ => simp [hblk] at hbody
          | ok c1 st1 =>
            have hblk_res : c1 = .normal ∧ st1.stack = [] ∧
                ∃ (A' : LevelArena st1.mem), ArenaExtends A A' ∧ A'.valid (st1.locals 0) ∧
                A'.denote (st1.locals 0) = (A.denote l).addSucc n.toNat := by
              cases f1 with
              | zero => simp [byteEvalInstr] at hblk
              | succ f2 =>
                simp only [byteEvalInstr] at hblk
                cases f2 with
                | zero => simp [byteEvalInstrs] at hblk
                | succ f3 =>
                  simp only [byteEvalInstrs] at hblk
                  cases hlp : byteEvalInstr env f3 (.loop .empty levelMkSuccNLoopBody)
                      { locals := initLocals [l, n], globals := gls, mem := mem, stack := [] } with
                  | trap _ => simp [hlp] at hblk
                  | ok cl stl =>
                    obtain ⟨rfl, hstkl, A', hext, hval', hden'⟩ :=
                      eval_level_mk_succ_n_loop_sound H f3 _ A cl stl rfl hval hlp
                    simp only [hlp, ByteEvalResult.ok.injEq] at hblk
                    rcases hblk with ⟨rfl, rfl⟩
                    exact ⟨rfl, hstkl, A', hext, hval', hden'⟩
            obtain ⟨rfl, hstk1, A', hext, hval', hden'⟩ := hblk_res
            simp only [hblk] at hbody
            cases f1 with
            | zero => simp [byteEvalInstrs] at hbody
            | succ f2 =>
              cases f2 with
              | zero => simp [byteEvalInstrs, byteEvalInstr] at hbody
              | succ _ =>
                simp only [byteEvalInstrs, byteEvalInstr, ByteEvalResult.ok.injEq] at hbody
                rcases hbody with ⟨hcb, rfl⟩
                simp only [hstk1, takeResults, List.cons_append, List.nil_append,
                  ByteEvalResult.ok.injEq] at hcall
                rcases hcall with ⟨rfl, rfl⟩
                exact ⟨rfl, rfl, st1.locals 0, A', rfl, hext, hval', hden'⟩

/-- Local-variable invariant preserved across chunks 2–6 of `$level_is_geq_core`. -/
def CoreLocs (l1 l2 : UInt32) (ml1 ml2 : MathLevel) (locs : Nat → UInt32) : Prop :=
  locs 0 = l1 ∧ locs 1 = l2 ∧
  locs 2 = levelAddr l1 ∧ locs 3 = levelAddr l2 ∧
  locs 4 = tagOf ml1 ∧ locs 5 = tagOf ml2

/-- Deterministic straight-line prefix elimination via `byteEvalInstrs_append_elim` + `byteEvalInstrs_det`. -/

def ChunkPost {mem : ByteMem} (A : LevelArena mem) (l1 l2 : UInt32) (ctrl : Control) (st' : ByteState) : Prop :=
  (ctrl = .normal ∧ st'.stack = [] ∧ CoreLocs l1 l2 (A.denote l1) (A.denote l2) st'.locals ∧
    ∃ A' : LevelArena st'.mem, ArenaExtends A A') ∨
  (ctrl = .ret ∧ ∃ A' : LevelArena st'.mem, ArenaExtends A A' ∧
    ∀ res, takeResults 1 st'.stack = some [res] → res ≠ 0 → (A.denote l1).geq (A.denote l2))

/-- Inductive hypothesis for recursive calls to `$level_is_geq_core` at fuel `≤ fuelBound`. -/
def GeqCoreCallHyp (env : ModuleEnv) (fuelBound : Nat) : Prop :=
  ∀ f locs gls mem (A : LevelArena mem) l1 l2 rest ctrl st',
    f ≤ fuelBound → A.valid l1 → A.valid l2 →
    byteEvalInstr env f (.call Deep.FuncId.level_is_geq_core)
      { locals := locs, globals := gls, mem := mem, stack := l2 :: l1 :: rest } = .ok ctrl st' →
    ctrl = .normal ∧ st'.locals = locs ∧
    ∃ (res : UInt32) (A' : LevelArena st'.mem),
      st'.stack = res :: rest ∧ ArenaExtends A A' ∧
      (res ≠ 0 → (A.denote l1).geq (A.denote l2))


end Proofs.LevelOrder
