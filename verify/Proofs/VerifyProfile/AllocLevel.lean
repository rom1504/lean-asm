import Proofs.VerifyProfile.AllocCache
import Proofs.LevelOrder

/-!
  `Proofs.VerifyProfile.AllocLevel` — Wave 29 Track A2:
  Real-bytecode `PWP` discharges for universe-level helpers on `GeneratedVerify.verifyKernelEnv`:
  1. `v_lvlSucc_pwp` (`spec_30`, `$level_mk_succ`, 10 B) — full `KnotFrame` + `Inv`
  2. `v_lvlEquiv_semantic_pwp` (`spec_42`, `$level_is_equiv`, 57 B) — lifting `LevelOrderEnv.ofBytecode`
  3. `v_lvlImax_semantic_pwp` (`spec_35`, `$level_mk_imax`, 92 B) — lifting `LevelOrderBytecodeEnv.h_mk_imax`
-/

namespace Proofs.VerifyProfile

open Wasm Wasm.Hoare Kernel Spec Generated.All Generated.Vertical Generated.Decoded
open Proofs.VerticalCore Proofs.VerticalLeaf Proofs.DeclAlloc Proofs.VerticalF2 Proofs.VerticalF3
open Proofs.CoreDttSound Proofs.WhnfDefEqSound Proofs.LevelZero Proofs.LevelAlgebra Proofs.LevelOrder

-- =============================================================================
-- 1. `VLevel` <-> `MathLevel` Bridge & `ArenaValid -> LevelArena`
-- =============================================================================

/-- Canonical translation from `Spec.VLevel` to `Proofs.LevelAlgebra.MathLevel`. -/
def vlevelToMath : VLevel → MathLevel
  | .zero     => .zero
  | .succ l   => .succ (vlevelToMath l)
  | .max a b  => .max (vlevelToMath a) (vlevelToMath b)
  | .imax a b => .imax (vlevelToMath a) (vlevelToMath b)
  | .param n  => .param n.toNat

theorem vlevelToMath_eval (val : VName → Nat) : ∀ l : VLevel,
    (vlevelToMath l).eval (fun n => val (UInt32.ofNat n)) = l.eval val
  | .zero => rfl
  | .succ l => by simp [vlevelToMath, MathLevel.eval, VLevel.eval, vlevelToMath_eval val l]
  | .max a b => by simp [vlevelToMath, MathLevel.eval, VLevel.eval, vlevelToMath_eval val a, vlevelToMath_eval val b]
  | .imax a b => by simp [vlevelToMath, MathLevel.eval, VLevel.eval, vlevelToMath_eval val a, vlevelToMath_eval val b]
  | .param n => by simp [vlevelToMath, MathLevel.eval, VLevel.eval]

theorem vlevel_isEquiv_of_mathEquiv {l1 l2 : VLevel}
    (h : (vlevelToMath l1).equiv (vlevelToMath l2)) : l1.isEquiv l2 := by
  intro val
  have hv := h (fun n => val (UInt32.ofNat n))
  rwa [vlevelToMath_eval, vlevelToMath_eval] at hv

/-- Construct a `Proofs.LevelAlgebra.LevelArena` from any `ArenaValid` whose `Level[0]` tag is `0`. -/
def arenaToLevelArena {m g env lctx} (A : ArenaValid m g env lctx)
    (hZeroTag : m.read32 (VerticalCore.levelAddr 0) = 0) : LevelArena m where
  denote := fun id => vlevelToMath (A.denoteLevel id)
  valid := A.lvlValid
  mem_ok := A.mem_size
  valid_bound := fun id hid => Nat.lt_of_lt_of_le (A.lvl_valid_lt id hid) A.lvl_cnt_bound
  zero_valid := A.lvl_zero_valid
  zero_iff := fun id hid => by
    constructor
    · intro hz
      have hns := A.lvl_node_spec id hid
      cases hd : A.denoteLevel id with
      | zero => rw [hd] at hns; exact hns
      | succ _ | max _ _ | imax _ _ | param _ => rw [hd] at hz; cases hz
    · intro h0; subst h0; simp [A.lvl_zero_eq, vlevelToMath]
  node_spec := fun id hid => by
    have hns := A.lvl_node_spec id hid
    have hAddrEq : LevelAlgebra.levelAddr id = VerticalCore.levelAddr id := rfl
    dsimp only; rw [hAddrEq]
    cases hd : A.denoteLevel id with
    | zero => rw [hd] at hns; subst hns; simpa [vlevelToMath] using hZeroTag
    | succ u => rw [hd] at hns; dsimp only [vlevelToMath]; exact ⟨hns.2.1, hns.2.2.1, congrArg vlevelToMath hns.2.2.2⟩
    | max u v =>
      rw [hd] at hns; dsimp only [vlevelToMath]
      exact ⟨hns.2.1, hns.2.2.1, hns.2.2.2.2.1, congrArg vlevelToMath hns.2.2.2.1, congrArg vlevelToMath hns.2.2.2.2.2⟩
    | imax u v =>
      rw [hd] at hns; dsimp only [vlevelToMath]
      exact ⟨hns.2.1, hns.2.2.1, hns.2.2.2.2.1, congrArg vlevelToMath hns.2.2.2.1, congrArg vlevelToMath hns.2.2.2.2.2⟩
    | param n => rw [hd] at hns; dsimp only [vlevelToMath]; exact hns.2.1

-- =============================================================================
-- 2. `LevelInternKF` Contract & `$level_mk_succ` (`spec_30`, 10 B)
-- =============================================================================

set_option maxRecDepth 8192 in theorem v_h29 : GeneratedVerify.verifyKernelEnv FuncId.level_intern = some spec_29 := rfl
set_option maxRecDepth 8192 in theorem v_h30 : GeneratedVerify.verifyKernelEnv FuncId.level_mk_succ = some spec_30 := rfl
set_option maxRecDepth 8192 in theorem v_h35 : GeneratedVerify.verifyKernelEnv FuncId.level_mk_imax = some spec_35 := rfl
set_option maxRecDepth 8192 in theorem v_h42 : GeneratedVerify.verifyKernelEnv FuncId.level_is_equiv = some spec_42 := rfl

theorem v_dec_30 :
    Decode.decodeBody spec_30.rawBytes = some ⟨0, [.i32Const 1, .localGet 0, .i32Const 0, .call FuncId.level_intern]⟩ := rfl

/-- Single unified `$level_intern` (`spec_29`) `PWP` contract over `KnotFrame` + `Inv`
    on `GeneratedVerify.verifyKernelEnv`. -/
def LevelInternKF (env : VEnv) (Inv : KnotInv env) : Prop :=
  ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ (tag a b : UInt32) (resLvl : VLevel),
    ((tag = 1 ∧ A.lvlValid a ∧ resLvl = .succ (A.denoteLevel a)) ∨
     (tag = 2 ∧ A.lvlValid a ∧ A.lvlValid b ∧ resLvl = .max (A.denoteLevel a) (A.denoteLevel b)) ∨
     (tag = 3 ∧ A.lvlValid a ∧ A.lvlValid b ∧ resLvl = .imax (A.denoteLevel a) (A.denoteLevel b))) →
    ∃ body, Decode.decodeBody spec_29.rawBytes = some body ∧
      PWP GeneratedVerify.verifyKernelEnv body.instrs ⟨initLocals [tag, a, b], g, m, []⟩
        (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
          ∃ A1 : ArenaValid st1.mem st1.globals env lctx,
            KnotFrame A A1 ∧ Inv A1 ∧ A1.lvlValid r ∧ A1.denoteLevel r = resLvl)

/-- Real-bytecode `PWP` for `$level_mk_succ` (`spec_30`, 10 B) on `GeneratedVerify.verifyKernelEnv`. -/
theorem v_lvlSucc_pwp {env : VEnv} {Inv : KnotInv env} (hLI : LevelInternKF env Inv) :
    ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ (l : UInt32), A.lvlValid l →
      ∃ spec body, GeneratedVerify.verifyKernelEnv FuncId.level_mk_succ = some spec ∧
        Decode.decodeBody spec.rawBytes = some body ∧
        spec.numParams = 1 ∧ spec.numResults = 1 ∧
        PWP GeneratedVerify.verifyKernelEnv body.instrs ⟨initLocals [l], g, m, []⟩
          (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
            ∃ A1 : ArenaValid st1.mem st1.globals env lctx, KnotFrame A A1 ∧ Inv A1 ∧
              A1.lvlValid r ∧ A1.denoteLevel r = .succ (A.denoteLevel l)) := by
  intro m g lctx A hI l hlV
  refine ⟨spec_30, ⟨0, [.i32Const 1, .localGet 0, .i32Const 0, .call FuncId.level_intern]⟩, v_h30, v_dec_30, rfl, rfl, ?_⟩
  apply pwp_i32Const; apply pwp_localGet; apply pwp_i32Const
  obtain ⟨bd29, hDec29, hPwp29⟩ := hLI A hI 1 l 0 (.succ (A.denoteLevel l)) (Or.inl ⟨rfl, hlV, rfl⟩)
  refine pwp_call_raw v_h29 hDec29 rfl (hPwp29.weaken fun cb st1 hPost hcb rv hrv => ?_)
  cases hstk : st1.stack with
  | nil => rw [hstk, show spec_29.numResults = 1 from rfl] at hrv; cases hrv
  | cons r _ =>
    rw [hstk, show spec_29.numResults = 1 from rfl] at hrv
    simp only [takeResults, Option.some.injEq] at hrv; subst hrv
    apply pwp_nil
    intro _ r' htk
    simp only [List.append_nil, takeResults, Option.some.injEq, List.cons.injEq, and_true] at htk; subst htk
    exact hPost hcb r (by simp [hstk, takeResults])

-- =============================================================================
-- 3. `LevelOrderBytecodeEnv` on `GeneratedVerify.verifyKernelEnv` -> `lvlEquiv` & `lvlImax`
-- =============================================================================

set_option maxRecDepth 8192 in
theorem verifyKernelEnv_levelOrderBytecodeEnv
    (hInternSucc : ∀ fuel locs gls mem (A : LevelArena mem) a rest ctrl st',
      A.valid a →
      byteEvalInstr GeneratedVerify.verifyKernelEnv fuel (.call Generated.Vertical.FuncId.level_intern)
        { locals := locs, globals := gls, mem := mem, stack := 0 :: a :: 1 :: rest } = .ok ctrl st' →
      ctrl = .normal ∧ st'.locals = locs ∧
      ∃ (res : UInt32) (A' : LevelArena st'.mem),
        st'.stack = res :: rest ∧ ArenaExtends A A' ∧ A'.valid res ∧ A'.denote res = .succ (A.denote a))
    (hInternMax : ∀ fuel locs gls mem (A : LevelArena mem) a b rest ctrl st',
      A.valid a → A.valid b →
      byteEvalInstr GeneratedVerify.verifyKernelEnv fuel (.call Generated.Vertical.FuncId.level_intern)
        { locals := locs, globals := gls, mem := mem, stack := b :: a :: 2 :: rest } = .ok ctrl st' →
      ctrl = .normal ∧ st'.locals = locs ∧
      ∃ (res : UInt32) (A' : LevelArena st'.mem),
        st'.stack = res :: rest ∧ ArenaExtends A A' ∧ A'.valid res ∧ A'.denote res = .max (A.denote a) (A.denote b))
    (hInternImax : ∀ fuel locs gls mem (A : LevelArena mem) a b rest ctrl st',
      A.valid a → A.valid b →
      byteEvalInstr GeneratedVerify.verifyKernelEnv fuel (.call Generated.Vertical.FuncId.level_intern)
        { locals := locs, globals := gls, mem := mem, stack := b :: a :: 3 :: rest } = .ok ctrl st' →
      ctrl = .normal ∧ st'.locals = locs ∧
      ∃ (res : UInt32) (A' : LevelArena st'.mem),
        st'.stack = res :: rest ∧ ArenaExtends A A' ∧ A'.valid res ∧ A'.denote res = .imax (A.denote a) (A.denote b)) :
    LevelOrderBytecodeEnv GeneratedVerify.verifyKernelEnv where
  h_geq_core := rfl
  h_geq := rfl
  h_equiv := rfl
  h_get_base := rfl
  h_get_offset := rfl
  h_mk_succ_n_code := rfl
  h_mk_succ_code := rfl
  h_is_nonzero_code := rfl
  h_mk_max_code := rfl
  h_mk_imax_code := rfl
  h_normalize_code := rfl
  h_intern_succ := hInternSucc
  h_intern_max := hInternMax
  h_intern_imax := hInternImax

private theorem spec42_raw : spec_42.rawBytes = Generated.Deep.rawBody_level_is_equiv := rfl
private theorem spec35_raw : spec_35.rawBytes = Generated.rawBody_level_mk_imax := rfl

/-- Real-bytecode semantic soundness of `$level_is_equiv` (`spec_42`, 57 B) on `GeneratedVerify.verifyKernelEnv`:
    whenever `spec_42` returns `r ≠ 0`, `(A.denoteLevel l1).isEquiv (A.denoteLevel l2)` holds! -/
theorem v_lvlEquiv_semantic_pwp {env : VEnv}
    (H : LevelOrderBytecodeEnv GeneratedVerify.verifyKernelEnv)
    {m g lctx} (A : ArenaValid m g env lctx) (hZeroTag : m.read32 (VerticalCore.levelAddr 0) = 0)
    (l1 l2 : UInt32) (hl1 : A.lvlValid l1) (hl2 : A.lvlValid l2) :
    ∃ spec body, GeneratedVerify.verifyKernelEnv FuncId.level_is_equiv = some spec ∧
      Decode.decodeBody spec.rawBytes = some body ∧
      spec.numParams = 2 ∧ spec.numResults = 1 ∧
      PWP GeneratedVerify.verifyKernelEnv body.instrs ⟨initLocals [l1, l2], g, m, []⟩
        (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
          r ≠ 0 → (A.denoteLevel l1).isEquiv (A.denoteLevel l2)) := by
  refine ⟨spec_42, ⟨2, levelIsEquivInstrs⟩, v_h42, by rw [spec42_raw]; exact decode_level_is_equiv, rfl, rfl, ?_⟩
  intro fuel cc st1 hev _ r htk hrNe
  have HO := LevelOrderEnv.ofBytecode H
  let hLA := arenaToLevelArena A hZeroTag
  by_cases heq : l1 = l2
  · subst heq; exact VLevel.isEquiv_refl _
  · have hbeqF : (l1 == l2) = false := beq_false_of_ne heq
    have hpre : byteEvalInstrs GeneratedVerify.verifyKernelEnv 15 [
        .localGet 0, .localGet 1, .i32Eq, .ifElse .empty [.i32Const 1, .ret] [], .localGet 0]
        { locals := initLocals [l1, l2], globals := g, mem := m, stack := [] } =
        .ok .normal { locals := initLocals [l1, l2], globals := g, mem := m, stack := [l1] } := by
      simp [byteEvalInstrs, byteEvalInstr, initLocals, List.getD, hbeqF, boolToU32]
    obtain ⟨f1, _, h1⟩ := byteEvalInstrs_det_prefix hpre hev
    obtain ⟨f2, s1, rfl, hcN1, h2⟩ := byteEvalInstrs_call_cons_elim h1
    obtain ⟨_, hloc1, n1, A1, hstk1, hext1, hvn1, heqv1⟩ := HO.h_normalize f2 _ g m hLA l1 [] .normal s1 hl1 hcN1
    let locs1 := setAt (initLocals [l1, l2]) 2 n1
    have hpre2 : byteEvalInstrs GeneratedVerify.verifyKernelEnv 10 [.localSet 2, .localGet 1] s1 =
        .ok .normal { locals := locs1, globals := s1.globals, mem := s1.mem, stack := [l2] } := by
      rcases s1 with ⟨l1s, g1s, m1s, s1s⟩; dsimp only at hloc1 hstk1; subst hloc1 hstk1
      simp [byteEvalInstrs, byteEvalInstr, locs1, setAt, initLocals, List.getD]
    obtain ⟨f3, _, h3⟩ := byteEvalInstrs_det_prefix hpre2 h2
    obtain ⟨hl2_1, hd2_1⟩ := hext1 l2 hl2
    obtain ⟨f4, s2, rfl, hcN2, h4⟩ := byteEvalInstrs_call_cons_elim h3
    obtain ⟨_, hloc2, n2, A2, hstk2, hext2, hvn2, heqv2⟩ := HO.h_normalize f4 locs1 s1.globals s1.mem A1 l2 [] .normal s2 hl2_1 hcN2
    obtain ⟨hvn1_2, hdn1_2⟩ := hext2 n1 hvn1
    have heqv2' : (A2.denote n2).equiv (hLA.denote l2) := by rw [← hd2_1]; exact heqv2
    by_cases hn : n1 = n2
    · subst hn
      have h12 : (A1.denote n1).equiv (A2.denote n1) := by rw [hdn1_2]; exact MathLevel.equiv_refl _
      exact vlevel_isEquiv_of_mathEquiv (MathLevel.equiv_trans (MathLevel.equiv_symm heqv1) (MathLevel.equiv_trans h12 heqv2'))
    · let locs2 := setAt locs1 3 n2
      have hneqF : (n1 == n2) = false := beq_false_of_ne hn
      have hpre3 : byteEvalInstrs GeneratedVerify.verifyKernelEnv 18 [
          .localSet 3, .localGet 2, .localGet 3, .i32Eq, .ifElse .empty [.i32Const 1, .ret] [],
          .localGet 2, .localGet 3] s2 =
          .ok .normal { locals := locs2, globals := s2.globals, mem := s2.mem, stack := [n2, n1] } := by
        rcases s2 with ⟨l2s, g2s, m2s, s2s⟩; dsimp only at hloc2 hstk2; subst hloc2 hstk2
        simp [byteEvalInstrs, byteEvalInstr, locs2, locs1, setAt, hneqF, boolToU32]
      obtain ⟨f5, _, h5⟩ := byteEvalInstrs_det_prefix hpre3 h4
      obtain ⟨f6, s3, rfl, hcG1, h6⟩ := byteEvalInstrs_call_cons_elim h5
      obtain ⟨_, fsub1, spec1, body1, args1, cs1, ctrlC1, resSt1, rv1,
        _, henv1, hdec1, hpop1, hctrlC1, hevC1, htake1, hs3Eq⟩ := byteEvalInstr_call_elim hcG1
      rw [HO.h_geq_core] at henv1; cases henv1; rw [decode_level_is_geq_core] at hdec1; cases hdec1
      simp only [popArgs, List.nil_append, List.cons_append] at hpop1; cases hpop1
      obtain ⟨A3, hext3, hsound1⟩ := eval_level_is_geq_core_sound HO fsub1 n1 n2 s2.globals s2.mem A2 ctrlC1 resSt1
        hvn1_2 hvn2 hctrlC1 hevC1
      cases hs1 : resSt1.stack with
      | nil => simp [takeResults, hs1] at htake1
      | cons r1 rs1 =>
        simp only [takeResults, hs1, Option.some.injEq] at htake1; subst htake1
        have hstepEqz : ∀ f, byteEvalInstr GeneratedVerify.verifyKernelEnv (f + 1) .i32Eqz s3 =
            .ok .normal { s3 with stack := [boolToU32 (r1 == 0)] } := fun _ => by rw [hs3Eq]; rfl
        obtain ⟨f7, rfl, h7⟩ := byteEvalInstrs_step hstepEqz h6
        rcases byteEvalInstrs_ifEmpty_elim h7 with ⟨_, _, _, hret0⟩ | ⟨hc0, _, _, hcont⟩
        · rcases hret0 with ⟨_, h0 | h0, _⟩ | ⟨rfl, h0⟩ | ⟨_, rfl, h0⟩
          · obtain ⟨hc, _⟩ := byteEvalInstrs_const_ret_elim h0; cases hc
          · obtain ⟨hc, _⟩ := byteEvalInstrs_const_ret_elim h0; cases hc
          · obtain ⟨_, hstEq⟩ := byteEvalInstrs_const_ret_elim h0
            rw [hstEq] at htk; simp only [takeResults, Option.some.injEq, List.cons.injEq, and_true] at htk
            exact absurd htk.symm hrNe
          · obtain ⟨hc, _⟩ := byteEvalInstrs_const_ret_elim h0; cases hc
        · have hr1ne : r1 ≠ 0 := by
            intro h0; subst h0; simp [boolToU32] at hc0
          have hgeq12 : (A2.denote n1).geq (A2.denote n2) := hsound1 r1 (by simp [takeResults, hs1]) hr1ne
          have hpre4 : byteEvalInstrs GeneratedVerify.verifyKernelEnv 10 [.localGet 3, .localGet 2]
              { locals := s3.locals, globals := s3.globals, mem := s3.mem, stack := [] } =
              .ok .normal { locals := s3.locals, globals := s3.globals, mem := s3.mem, stack := [n1, n2] } := by
            rw [hs3Eq]; simp [byteEvalInstrs, byteEvalInstr, locs2, locs1, setAt]
          obtain ⟨f9, _, h9⟩ := byteEvalInstrs_det_prefix hpre4 hcont
          obtain ⟨f10, s4, rfl, hcG2, h10⟩ := byteEvalInstrs_call_cons_elim h9
          obtain ⟨rfl, rfl⟩ := byteEvalInstrs_nil_elim h10
          obtain ⟨_, fsub2, spec2, body2, args2, cs2, ctrlC2, resSt2, rv2,
            _, henv2, hdec2, hpop2, hctrlC2, hevC2, htake2, hs4Eq⟩ := byteEvalInstr_call_elim hcG2
          rw [HO.h_geq_core] at henv2; cases henv2; rw [decode_level_is_geq_core] at hdec2; cases hdec2
          simp only [popArgs, List.nil_append, List.cons_append] at hpop2; cases hpop2
          obtain ⟨hvn1_3, hdn1_3⟩ := hext3 n1 hvn1_2
          obtain ⟨hvn2_3, hdn2_3⟩ := hext3 n2 hvn2
          rw [hs3Eq] at hevC2
          obtain ⟨_, _, hsound2⟩ := eval_level_is_geq_core_sound HO fsub2 n2 n1 resSt1.globals resSt1.mem
            A3 ctrlC2 resSt2 hvn2_3 hvn1_3 hctrlC2 hevC2
          rw [hs4Eq] at htk
          have hrv2 : rv2 = [r] := by
            cases hrv : rv2 with
            | nil => rw [hrv] at htake2; cases hsr : resSt2.stack <;> simp [takeResults, hsr] at htake2
            | cons x xs =>
              rw [hrv] at htk; simp only [takeResults, List.append_nil, Option.some.injEq, List.cons.injEq, and_true] at htk
              have hxs : xs = [] := by
                cases hsr : resSt2.stack with
                | nil => rw [hsr] at htake2; simp [takeResults] at htake2
                | cons y ys => rw [hsr, hrv] at htake2; simp only [takeResults, Option.some.injEq, List.cons.injEq] at htake2; exact htake2.2.symm
              subst htk hxs; rfl
          have hgeq21 : (A2.denote n2).geq (A2.denote n1) := by
            have hg := hsound2 r (hrv2 ▸ htake2) hrNe
            rw [hdn1_3, hdn2_3] at hg; exact hg
          have heqvN : (A2.denote n1).equiv (A2.denote n2) :=
            (MathLevel.equiv_iff_geq_and_geq _ _).mpr ⟨hgeq12, hgeq21⟩
          rw [hdn1_2] at heqvN
          exact vlevel_isEquiv_of_mathEquiv (MathLevel.equiv_trans (MathLevel.equiv_symm heqv1) (MathLevel.equiv_trans heqvN heqv2'))

/-- Real-bytecode semantic soundness of `$level_mk_imax` (`spec_35`, 92 B) on `GeneratedVerify.verifyKernelEnv`:
    returns a valid level `r` semantically equivalent (`MathLevel.equiv`) to `.imax (A.denote l1) (A.denote l2)`! -/
theorem v_lvlImax_semantic_pwp {env : VEnv}
    (H : LevelOrderBytecodeEnv GeneratedVerify.verifyKernelEnv)
    {m g lctx} (A : ArenaValid m g env lctx) (hZeroTag : m.read32 (VerticalCore.levelAddr 0) = 0)
    (l1 l2 : UInt32) (hl1 : A.lvlValid l1) (hl2 : A.lvlValid l2) :
    ∃ spec body, GeneratedVerify.verifyKernelEnv FuncId.level_mk_imax = some spec ∧
      Decode.decodeBody spec.rawBytes = some body ∧
      spec.numParams = 2 ∧ spec.numResults = 1 ∧
      PWP GeneratedVerify.verifyKernelEnv body.instrs ⟨initLocals [l1, l2], g, m, []⟩
        (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
          ∃ A' : LevelArena st1.mem, ArenaExtends (arenaToLevelArena A hZeroTag) A' ∧
            A'.valid r ∧ (A'.denote r).equiv (.imax (vlevelToMath (A.denoteLevel l1)) (vlevelToMath (A.denoteLevel l2)))) := by
  refine ⟨spec_35, ⟨1, _⟩, v_h35, by rw [spec35_raw]; exact decode_level_mk_imax, rfl, rfl, ?_⟩
  intro fuel cc st1 hev hcc r htk
  have hCall : byteEvalInstr GeneratedVerify.verifyKernelEnv (fuel + 1) (.call Generated.FuncId.level_mk_imax)
      ⟨initLocals [], g, m, [l2, l1]⟩ = .ok .normal ⟨initLocals [], st1.globals, st1.mem, [r]⟩ := by
    simp only [byteEvalInstr, H.h_mk_imax_code, decode_level_mk_imax, popArgs, List.nil_append, List.cons_append]
    rw [hev]; rcases hcc with rfl | rfl <;> simp [htk]
  obtain ⟨_, _, res, A', hstk, hext, hval, heqv⟩ :=
    H.h_mk_imax (fuel + 1) (initLocals []) g m (arenaToLevelArena A hZeroTag) l1 l2 [] .normal _ hl1 hl2 hCall
  simp only [List.cons.injEq, and_true] at hstk; subst hstk
  exact ⟨A', hext, hval, heqv⟩

end Proofs.VerifyProfile
