import Proofs.LevelOrder.GeqCoreChunks13
import Proofs.LevelOrder.GeqCoreChunks45
import Proofs.LevelOrder.GeqCoreChunk6

namespace Proofs.LevelOrder

open Wasm Kernel Generated Generated.Deep Proofs.LevelZero Proofs.LevelAlgebra

-- =============================================================================
-- 6. Flagship Soundness Theorems: `$level_is_geq_core`, `$level_is_geq`, `$level_is_equiv`
-- =============================================================================

/--
  Internal strong-induction theorem for `$level_is_geq_core` (all 511 bytes):
  For ANY `fuel`, ANY valid `l1, l2` in a well-founded `LevelArena mem`, whenever
  evaluating `levelIsGeqCoreInstrs` finishes (`.normal` or `.ret`), the resulting memory
  extends `A` and if the returned `i32` is nonzero (`≠ 0`), then `(A.denote l1).geq (A.denote l2)`
  holds under ALL universe valuations `v : Nat → Nat`!
-/
theorem eval_level_is_geq_core_sound {env : ModuleEnv} (H : LevelOrderEnv env) :
    ∀ (fuel : Nat) (l1 l2 : UInt32) (gls : Nat → UInt32) (mem : ByteMem) (A : LevelArena mem)
      (ctrl : Control) (st' : ByteState),
      A.valid l1 → A.valid l2 →
      (ctrl = .normal ∨ ctrl = .ret) →
      byteEvalInstrs env fuel levelIsGeqCoreInstrs
        { locals := initLocals [l1, l2], globals := gls, mem := mem, stack := [] } = .ok ctrl st' →
      ∃ A' : LevelArena st'.mem, ArenaExtends A A' ∧
        ∀ res, takeResults 1 st'.stack = some [res] → res ≠ 0 → (A.denote l1).geq (A.denote l2) := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro l1 l2 gls mem A ctrl st' hl1 hl2 hctrl hev
    have hrec : GeqCoreCallHyp env fuel := by
      intro f locs' gls' mem' A' x1 x2 rest c' stC hf hx1 hx2 hcall
      obtain ⟨rfl, fsub, spec, body, args, callerStack, ctrlC, resSt, retVals,
        hfEq, henv, hdec, hpop, hctrlC, hevC, htake, rfl⟩ := byteEvalInstr_call_elim hcall
      rw [H.h_geq_core] at henv; cases henv
      rw [decode_level_is_geq_core] at hdec; cases hdec
      simp only [popArgs, List.nil_append, List.cons_append] at hpop; cases hpop
      have hlt : fsub < fuel := by omega
      obtain ⟨A'', hext, hsound⟩ := ih fsub hlt x1 x2 gls' mem' A' ctrlC resSt hx1 hx2 hctrlC hevC
      cases hs : resSt.stack with
      | nil => simp [takeResults, hs] at htake
      | cons v vs =>
        simp only [takeResults, hs, Option.some.injEq] at htake
        subst htake
        exact ⟨rfl, rfl, v, A'', rfl, hext, fun hne => hsound v (by simp [takeResults, hs]) hne⟩
    have h123456 : byteEvalInstrs env fuel
        (geqCoreChunk1 ++ (geqCoreChunk2 ++ (geqCoreChunk3 ++ (geqCoreChunk4 ++ (geqCoreChunk5 ++ geqCoreChunk6)))))
        { locals := initLocals [l1, l2], globals := gls, mem := mem, stack := [] } = .ok ctrl st' := by
      simpa [levelIsGeqCoreInstrs, List.append_assoc] using hev
    rcases byteEvalInstrs_append_elim h123456 with ⟨hne1, hc1⟩ | ⟨st1, f2, hf2, hc1, h23456⟩
    · rcases geqCoreChunk1_sound A hl1 hl2 hc1 with ⟨hnorm, _⟩ | ⟨_, A', hext, hs⟩
      · exact absurd hnorm hne1
      · exact ⟨A', hext, hs⟩
    · rcases geqCoreChunk1_sound A hl1 hl2 hc1 with ⟨_, hstk1, hcl1, A1, hext1⟩ | ⟨hret, _⟩
      · obtain ⟨hl1_1, hd1_1⟩ := hext1 l1 hl1; obtain ⟨hl2_1, hd2_1⟩ := hext1 l2 hl2
        rw [← hd1_1, ← hd2_1] at hcl1
        rcases st1 with ⟨l1s, g1s, m1s, s1s⟩; dsimp only at hstk1; subst hstk1
        rcases byteEvalInstrs_append_elim h23456 with ⟨hne2, hc2⟩ | ⟨st2, f3, hf3, hc2, h3456⟩
        · rcases geqCoreChunk2_sound hrec A1 hf2 hl1_1 hl2_1 hcl1 hc2 with ⟨hnorm, _⟩ | ⟨_, A', hext2, hs⟩
          · exact absurd hnorm hne2
          · exact ⟨A', hext1.trans hext2, fun r ht hne => by rw [← hd1_1, ← hd2_1]; exact hs r ht hne⟩
        · rcases geqCoreChunk2_sound hrec A1 hf2 hl1_1 hl2_1 hcl1 hc2 with ⟨_, hstk2, hcl2, A2, hext2⟩ | ⟨hret, _⟩
          · obtain ⟨hl1_2, hd1_2⟩ := hext2 l1 hl1_1; obtain ⟨hl2_2, hd2_2⟩ := hext2 l2 hl2_1
            rw [← hd1_2, ← hd2_2] at hcl2
            rcases st2 with ⟨l2s, g2s, m2s, s2s⟩; dsimp only at hstk2; subst hstk2
            rcases byteEvalInstrs_append_elim h3456 with ⟨hne3, hc3⟩ | ⟨st3, f4, hf4, hc3, h456⟩
            · rcases geqCoreChunk3_sound H hrec A2 (by omega) hl1_2 hl2_2 hcl2 hc3 with ⟨hnorm, _⟩ | ⟨_, A', hext3, hs⟩
              · exact absurd hnorm hne3
              · exact ⟨A', hext1.trans (hext2.trans hext3), fun r ht hne => by
                  rw [← hd1_1, ← hd2_1, ← hd1_2, ← hd2_2]; exact hs r ht hne⟩
            · rcases geqCoreChunk3_sound H hrec A2 (by omega) hl1_2 hl2_2 hcl2 hc3 with ⟨_, hstk3, hcl3, A3, hext3⟩ | ⟨hret, _⟩
              · obtain ⟨hl1_3, hd1_3⟩ := hext3 l1 hl1_2; obtain ⟨hl2_3, hd2_3⟩ := hext3 l2 hl2_2
                rw [← hd1_3, ← hd2_3] at hcl3
                rcases st3 with ⟨l3s, g3s, m3s, s3s⟩; dsimp only at hstk3; subst hstk3
                rcases byteEvalInstrs_append_elim h456 with ⟨hne4, hc4⟩ | ⟨st4, f5, hf5, hc4, h56⟩
                · rcases geqCoreChunk4_sound hrec A3 (by omega) hl1_3 hl2_3 hcl3 hc4 with ⟨hnorm, _⟩ | ⟨_, A', hext4, hs⟩
                  · exact absurd hnorm hne4
                  · exact ⟨A', hext1.trans (hext2.trans (hext3.trans hext4)), fun r ht hne => by
                      rw [← hd1_1, ← hd2_1, ← hd1_2, ← hd2_2, ← hd1_3, ← hd2_3]; exact hs r ht hne⟩
                · rcases geqCoreChunk4_sound hrec A3 (by omega) hl1_3 hl2_3 hcl3 hc4 with ⟨_, hstk4, hcl4, A4, hext4⟩ | ⟨hret, _⟩
                  · obtain ⟨hl1_4, hd1_4⟩ := hext4 l1 hl1_3; obtain ⟨hl2_4, hd2_4⟩ := hext4 l2 hl2_3
                    rw [← hd1_4, ← hd2_4] at hcl4
                    rcases st4 with ⟨l4s, g4s, m4s, s4s⟩; dsimp only at hstk4; subst hstk4
                    rcases byteEvalInstrs_append_elim h56 with ⟨hne5, hc5⟩ | ⟨st5, f6, hf6, hc5, h6⟩
                    · rcases geqCoreChunk5_sound hrec A4 (by omega) hl1_4 hl2_4 hcl4 hc5 with ⟨hnorm, _⟩ | ⟨_, A', hext5, hs⟩
                      · exact absurd hnorm hne5
                      · exact ⟨A', hext1.trans (hext2.trans (hext3.trans (hext4.trans hext5))), fun r ht hne => by
                          rw [← hd1_1, ← hd2_1, ← hd1_2, ← hd2_2, ← hd1_3, ← hd2_3, ← hd1_4, ← hd2_4]
                          exact hs r ht hne⟩
                    · rcases geqCoreChunk5_sound hrec A4 (by omega) hl1_4 hl2_4 hcl4 hc5 with ⟨_, hstk5, hcl5, A5, hext5⟩ | ⟨hret, _⟩
                      · obtain ⟨hl1_5, hd1_5⟩ := hext5 l1 hl1_4; obtain ⟨hl2_5, hd2_5⟩ := hext5 l2 hl2_4
                        rw [← hd1_5, ← hd2_5] at hcl5
                        rcases st5 with ⟨l5s, g5s, m5s, s5s⟩; dsimp only at hstk5; subst hstk5
                        obtain ⟨A6, hext6, hs6⟩ := geqCoreChunk6_sound H hrec A5 (by omega) hl1_5 hl2_5 hcl5 h6 hctrl
                        exact ⟨A6, hext1.trans (hext2.trans (hext3.trans (hext4.trans (hext5.trans hext6)))),
                          fun r ht hne => by
                            rw [← hd1_1, ← hd2_1, ← hd1_2, ← hd2_2, ← hd1_3, ← hd2_3, ← hd1_4, ← hd2_4, ← hd1_5, ← hd2_5]
                            exact hs6 r ht hne⟩
                      · cases hret
                  · cases hret
              · cases hret
          · cases hret
      · cases hret

/--
  **Flagship Theorem 1 (`$level_is_geq_core` Soundness — 511 bytes of real Wasm32 bytecode):**
  Whenever executing `rawBody_level_is_geq_core` returns `[res]` with `res ≠ 0` on valid levels
  `l1, l2` in a well-founded `LevelArena`, `(A.denote l1).geq (A.denote l2)` holds for ALL
  universe valuations `v : Nat → Nat`!
-/
theorem level_is_geq_core_sound {env : ModuleEnv} (H : LevelOrderEnv env)
    {fuel : Nat} {l1 l2 res : UInt32} {gls gls' : Nat → UInt32} {mem mem' : ByteMem}
    (A : LevelArena mem) (hl1 : A.valid l1) (hl2 : A.valid l2) (hres : res ≠ 0)
    (hexec : byteExecRaw env fuel rawBody_level_is_geq_core [l1, l2] gls mem = some ([res], gls', mem')) :
    (A.denote l1).geq (A.denote l2) := by
  unfold byteExecRaw at hexec
  rw [decode_level_is_geq_core] at hexec
  dsimp only at hexec
  cases hev : byteEvalInstrs env fuel levelIsGeqCoreInstrs
      { locals := initLocals [l1, l2], globals := gls, mem := mem, stack := [] } with
  | trap _ => rw [hev] at hexec; cases hexec
  | ok ctrl st' =>
    rw [hev] at hexec
    cases ctrl with
    | br _ => cases hexec
    | normal =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hexec
      obtain ⟨hstk, _, _⟩ := hexec
      obtain ⟨_, _, hsound⟩ := eval_level_is_geq_core_sound H fuel l1 l2 gls mem A .normal st' hl1 hl2 (Or.inl rfl) hev
      exact hsound res (by simp [takeResults, hstk]) hres
    | ret =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hexec
      obtain ⟨hstk, _, _⟩ := hexec
      obtain ⟨_, _, hsound⟩ := eval_level_is_geq_core_sound H fuel l1 l2 gls mem A .ret st' hl1 hl2 (Or.inr rfl) hev
      exact hsound res (by simp [takeResults, hstk]) hres

/--
  **Flagship Theorem 2 (`$level_is_geq` Soundness — 32 bytes of real Wasm32 bytecode):**
  Whenever executing `rawBody_level_is_geq` returns `[res]` with `res ≠ 0` on valid levels
  `l1, l2`, `(A.denote l1).geq (A.denote l2)` holds for ALL universe valuations `v : Nat → Nat`!
-/
theorem level_is_geq_sound {env : ModuleEnv} (H : LevelOrderEnv env)
    {fuel : Nat} {l1 l2 res : UInt32} {gls gls' : Nat → UInt32} {mem mem' : ByteMem}
    (A : LevelArena mem) (hl1 : A.valid l1) (hl2 : A.valid l2) (hres : res ≠ 0)
    (hexec : byteExecRaw env fuel rawBody_level_is_geq [l1, l2] gls mem = some ([res], gls', mem')) :
    (A.denote l1).geq (A.denote l2) := by
  by_cases heq : l1 = l2
  · subst heq; exact MathLevel.geq_refl _
  · by_cases hz : l2 = 0
    · subst hz; rw [(A.zero_iff 0 hl2).mpr rfl]; exact MathLevel.geq_zero _
    · unfold byteExecRaw at hexec
      rw [decode_level_is_geq] at hexec
      dsimp only at hexec
      cases hev : byteEvalInstrs env fuel levelIsGeqInstrs
          { locals := initLocals [l1, l2], globals := gls, mem := mem, stack := [] } with
      | trap _ => rw [hev] at hexec; cases hexec
      | ok ctrl st' =>
        rw [hev] at hexec
        have hctrl : ctrl = .normal ∨ ctrl = .ret := by
          cases ctrl <;> first | exact Or.inl rfl | exact Or.inr rfl | cases hexec
        have hstk : st'.stack = [res] := by
          rcases hctrl with rfl | rfl <;> (simp only [Option.some.injEq, Prod.mk.injEq] at hexec; exact hexec.1)
        have hbeqF : (l1 == l2) = false := beq_eq_false_iff_ne.mpr heq
        have hzF : (l2 == 0) = false := beq_eq_false_iff_ne.mpr hz
        have hpre : byteEvalInstrs env 20 [
            .localGet 0, .localGet 1, .i32Eq, .ifElse .empty [.i32Const 1, .ret] [],
            .localGet 1, .i32Eqz, .ifElse .empty [.i32Const 1, .ret] [], .localGet 0]
            { locals := initLocals [l1, l2], globals := gls, mem := mem, stack := [] } =
            .ok .normal { locals := initLocals [l1, l2], globals := gls, mem := mem, stack := [l1] } := by
          simp [byteEvalInstrs, byteEvalInstr, initLocals, List.getD, hbeqF, hzF, boolToU32_ne_zero]
        obtain ⟨f1, _, h1⟩ := byteEvalInstrs_det_prefix hpre hev
        obtain ⟨f2, st1, rfl, hcN1, h2⟩ := byteEvalInstrs_call_cons_elim h1
        obtain ⟨_, hloc1, n1, A1, hstk1, hext1, hvn1, heqv1⟩ :=
          H.h_normalize f2 _ gls mem A l1 [] .normal st1 hl1 hcN1
        have hstepL2 : ∀ f, byteEvalInstr env (f + 1) (.localGet 1) st1 =
            .ok .normal { st1 with stack := [l2, n1] } := by
          intro f; simp [byteEvalInstr, hloc1, hstk1, initLocals, List.getD]
        obtain ⟨f3, rfl, h3⟩ := byteEvalInstrs_step hstepL2 h2
        obtain ⟨hl2_1, hd2_1⟩ := hext1 l2 hl2
        obtain ⟨f4, st2, hf4, hcN2, h4⟩ := byteEvalInstrs_call_cons_elim h3
        obtain ⟨_, _, n2, A2, hstk2, hext2, hvn2, heqv2⟩ :=
          H.h_normalize f4 st1.locals st1.globals st1.mem A1 l2 [n1] .normal st2 hl2_1 hcN2
        obtain ⟨hvn1_2, hdn1_2⟩ := hext2 n1 hvn1
        obtain ⟨f5, st3, rfl, hcCore, h5⟩ := byteEvalInstrs_call_cons_elim h4
        obtain ⟨rfl, rfl⟩ := byteEvalInstrs_nil_elim h5
        obtain ⟨_, fsub, spec, body, args, callerStack, ctrlC, resSt, retVals,
          _, henv, hdec, hpop, hctrlC, hevC, htake, hst3Eq⟩ := byteEvalInstr_call_elim hcCore
        rw [H.h_geq_core] at henv; cases henv
        rw [decode_level_is_geq_core] at hdec; cases hdec
        rw [hstk2] at hpop; simp only [popArgs, List.nil_append, List.cons_append] at hpop; cases hpop
        obtain ⟨_, _, hsound⟩ := eval_level_is_geq_core_sound H fsub n1 n2 st2.globals st2.mem A2 ctrlC resSt
          hvn1_2 hvn2 hctrlC hevC
        have hrv : retVals = [res] := by
          rw [hst3Eq] at hstk; simpa using hstk
        have hgeqN : (A2.denote n1).geq (A2.denote n2) := hsound res (hrv ▸ htake) hres
        rw [hdn1_2] at hgeqN
        exact MathLevel.geq_of_equiv heqv1 (by rw [← hd2_1]; exact heqv2) hgeqN

/--
  **Flagship Theorem 3 (`$level_is_equiv` Soundness — 57 bytes of real Wasm32 bytecode):**
  Whenever executing `rawBody_level_is_equiv` returns `[res]` with `res ≠ 0` on valid levels
  `l1, l2`, `(A.denote l1).equiv (A.denote l2)` holds for ALL universe valuations `v : Nat → Nat`!
-/
theorem level_is_equiv_sound {env : ModuleEnv} (H : LevelOrderEnv env)
    {fuel : Nat} {l1 l2 res : UInt32} {gls gls' : Nat → UInt32} {mem mem' : ByteMem}
    (A : LevelArena mem) (hl1 : A.valid l1) (hl2 : A.valid l2) (hres : res ≠ 0)
    (hexec : byteExecRaw env fuel rawBody_level_is_equiv [l1, l2] gls mem = some ([res], gls', mem')) :
    (A.denote l1).equiv (A.denote l2) := by
  by_cases heq : l1 = l2
  · subst heq; exact MathLevel.equiv_refl _
  · unfold byteExecRaw at hexec
    rw [decode_level_is_equiv] at hexec
    dsimp only at hexec
    cases hev : byteEvalInstrs env fuel levelIsEquivInstrs
        { locals := initLocals [l1, l2], globals := gls, mem := mem, stack := [] } with
    | trap _ => rw [hev] at hexec; cases hexec
    | ok ctrl st' =>
      rw [hev] at hexec
      have hctrl : ctrl = .normal ∨ ctrl = .ret := by
        cases ctrl <;> first | exact Or.inl rfl | exact Or.inr rfl | cases hexec
      have hstk : st'.stack = [res] := by
        rcases hctrl with rfl | rfl <;> (simp only [Option.some.injEq, Prod.mk.injEq] at hexec; exact hexec.1)
      have hbeqF : (l1 == l2) = false := beq_eq_false_iff_ne.mpr heq
      have hpre : byteEvalInstrs env 15 [
          .localGet 0, .localGet 1, .i32Eq, .ifElse .empty [.i32Const 1, .ret] [], .localGet 0]
          { locals := initLocals [l1, l2], globals := gls, mem := mem, stack := [] } =
          .ok .normal { locals := initLocals [l1, l2], globals := gls, mem := mem, stack := [l1] } := by
        simp [byteEvalInstrs, byteEvalInstr, initLocals, List.getD, hbeqF, boolToU32_ne_zero]
      obtain ⟨f1, _, h1⟩ := byteEvalInstrs_det_prefix hpre hev
      obtain ⟨f2, st1, rfl, hcN1, h2⟩ := byteEvalInstrs_call_cons_elim h1
      obtain ⟨_, hloc1, n1, A1, hstk1, hext1, hvn1, heqv1⟩ :=
        H.h_normalize f2 _ gls mem A l1 [] .normal st1 hl1 hcN1
      let locs1 := setAt (initLocals [l1, l2]) 2 n1
      have hpre2 : byteEvalInstrs env 10 [.localSet 2, .localGet 1] st1 =
          .ok .normal { locals := locs1, globals := st1.globals, mem := st1.mem, stack := [l2] } := by
        rcases st1 with ⟨l1s, g1s, m1s, s1s⟩; dsimp only at hloc1 hstk1; subst hloc1; subst hstk1
        simp [byteEvalInstrs, byteEvalInstr, locs1, setAt, initLocals, List.getD]
      obtain ⟨f3, _, h3⟩ := byteEvalInstrs_det_prefix hpre2 h2
      obtain ⟨hl2_1, hd2_1⟩ := hext1 l2 hl2
      obtain ⟨f4, st2, rfl, hcN2, h4⟩ := byteEvalInstrs_call_cons_elim h3
      obtain ⟨_, hloc2, n2, A2, hstk2, hext2, hvn2, heqv2⟩ :=
        H.h_normalize f4 locs1 st1.globals st1.mem A1 l2 [] .normal st2 hl2_1 hcN2
      obtain ⟨hvn1_2, hdn1_2⟩ := hext2 n1 hvn1
      have heqv2' : (A2.denote n2).equiv (A.denote l2) := by rw [← hd2_1]; exact heqv2
      by_cases hn : n1 = n2
      · subst hn
        have h12 : (A1.denote n1).equiv (A2.denote n1) := by rw [hdn1_2]; exact MathLevel.equiv_refl _
        exact MathLevel.equiv_trans (MathLevel.equiv_symm heqv1) (MathLevel.equiv_trans h12 heqv2')
      · let locs2 := setAt locs1 3 n2
        have hneqF : (n1 == n2) = false := beq_eq_false_iff_ne.mpr hn
        have hpre3 : byteEvalInstrs env 18 [
            .localSet 3, .localGet 2, .localGet 3, .i32Eq, .ifElse .empty [.i32Const 1, .ret] [],
            .localGet 2, .localGet 3] st2 =
            .ok .normal { locals := locs2, globals := st2.globals, mem := st2.mem, stack := [n2, n1] } := by
          rcases st2 with ⟨l2s, g2s, m2s, s2s⟩; dsimp only at hloc2 hstk2; subst hloc2; subst hstk2
          simp [byteEvalInstrs, byteEvalInstr, locs2, locs1, setAt, hneqF, boolToU32_ne_zero]
        obtain ⟨f5, _, h5⟩ := byteEvalInstrs_det_prefix hpre3 h4
        obtain ⟨f6, st3, rfl, hcG1, h6⟩ := byteEvalInstrs_call_cons_elim h5
        obtain ⟨_, fsub1, spec1, body1, args1, cs1, ctrlC1, resSt1, rv1,
          _, henv1, hdec1, hpop1, hctrlC1, hevC1, htake1, hst3Eq⟩ := byteEvalInstr_call_elim hcG1
        rw [H.h_geq_core] at henv1; cases henv1
        rw [decode_level_is_geq_core] at hdec1; cases hdec1
        simp only [popArgs, List.nil_append, List.cons_append] at hpop1; cases hpop1
        obtain ⟨A3, hext3, hsound1⟩ := eval_level_is_geq_core_sound H fsub1 n1 n2 st2.globals st2.mem A2 ctrlC1 resSt1
          hvn1_2 hvn2 hctrlC1 hevC1
        cases hs1 : resSt1.stack with
        | nil => simp [takeResults, hs1] at htake1
        | cons r1 rs1 =>
          simp only [takeResults, hs1, Option.some.injEq] at htake1
          subst htake1
          have hstepEqz : ∀ f, byteEvalInstr env (f + 1) .i32Eqz st3 =
              .ok .normal { st3 with stack := [boolToU32 (r1 == 0)] } := by
            intro f; rw [hst3Eq]; rfl
          obtain ⟨f7, rfl, h7⟩ := byteEvalInstrs_step hstepEqz h6
          rcases byteEvalInstrs_ifEmpty_elim h7 with ⟨hc0, f8, hf8, hret0⟩ | ⟨hc0, f8, hf8, hcont⟩
          · rcases hret0 with ⟨_, h0 | h0, _⟩ | ⟨rfl, h0⟩ | ⟨_, rfl, h0⟩
            · obtain ⟨hc, _⟩ := byteEvalInstrs_const_ret_elim h0; cases hc
            · obtain ⟨hc, _⟩ := byteEvalInstrs_const_ret_elim h0; cases hc
            · obtain ⟨_, hstEq⟩ := byteEvalInstrs_const_ret_elim h0
              rw [hstEq] at hstk; simp only [List.cons.injEq, and_true] at hstk
              exact absurd hstk.symm hres
            · obtain ⟨hc, _⟩ := byteEvalInstrs_const_ret_elim h0; cases hc
          · have hr1ne : r1 ≠ 0 := beq_eq_false_iff_ne.mp ((boolToU32_eq_zero_iff _).mp hc0)
            have hgeq12 : (A2.denote n1).geq (A2.denote n2) := hsound1 r1 (by simp [takeResults, hs1]) hr1ne
            have hpre4 : byteEvalInstrs env 10 [.localGet 3, .localGet 2]
                { locals := st3.locals, globals := st3.globals, mem := st3.mem, stack := [] } =
                .ok .normal { locals := st3.locals, globals := st3.globals, mem := st3.mem, stack := [n1, n2] } := by
              rw [hst3Eq]; simp [byteEvalInstrs, byteEvalInstr, locs2, locs1, setAt]
            obtain ⟨f9, _, h9⟩ := byteEvalInstrs_det_prefix hpre4 hcont
            obtain ⟨f10, st4, rfl, hcG2, h10⟩ := byteEvalInstrs_call_cons_elim h9
            obtain ⟨rfl, rfl⟩ := byteEvalInstrs_nil_elim h10
            obtain ⟨_, fsub2, spec2, body2, args2, cs2, ctrlC2, resSt2, rv2,
              _, henv2, hdec2, hpop2, hctrlC2, hevC2, htake2, hst4Eq⟩ := byteEvalInstr_call_elim hcG2
            rw [H.h_geq_core] at henv2; cases henv2
            rw [decode_level_is_geq_core] at hdec2; cases hdec2
            simp only [popArgs, List.nil_append, List.cons_append] at hpop2; cases hpop2
            obtain ⟨hvn1_3, hdn1_3⟩ := hext3 n1 hvn1_2
            obtain ⟨hvn2_3, hdn2_3⟩ := hext3 n2 hvn2
            rw [hst3Eq] at hevC2
            obtain ⟨_, _, hsound2⟩ := eval_level_is_geq_core_sound H fsub2 n2 n1 resSt1.globals resSt1.mem
              A3 ctrlC2 resSt2 hvn2_3 hvn1_3 hctrlC2 hevC2
            have hrv2 : rv2 = [res] := by rw [hst4Eq] at hstk; simpa using hstk
            have hgeq21 : (A2.denote n2).geq (A2.denote n1) := by
              have hg := hsound2 res (hrv2 ▸ htake2) hres
              rw [hdn1_3, hdn2_3] at hg; exact hg
            have heqvN : (A2.denote n1).equiv (A2.denote n2) :=
              (MathLevel.equiv_iff_geq_and_geq _ _).mpr ⟨hgeq12, hgeq21⟩
            rw [hdn1_2] at heqvN
            exact MathLevel.equiv_trans (MathLevel.equiv_symm heqv1) (MathLevel.equiv_trans heqvN heqv2')

-- =============================================================================
-- 7. Unconditional Fast-Path Theorems (Zero Assumptions on `env` or `mem`!)
-- =============================================================================

/-- Unconditional fast-path reflexivity of `$level_is_geq`: returns `[1]` in O(1) with zero reads/writes. -/
theorem level_is_geq_refl (env : ModuleEnv) (l : UInt32) (gls : Nat → UInt32) (mem : ByteMem) :
    byteExecRaw env 20 rawBody_level_is_geq [l, l] gls mem = some ([1], gls, mem) := by
  unfold byteExecRaw; rw [decode_level_is_geq]
  simp only [levelIsGeqInstrs, byteEvalInstrs, byteEvalInstr, initLocals, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some, beq_self_eq_true, boolToU32_ne_zero, ↓reduceIte]

/-- Unconditional fast-path `Zero` bottom of `$level_is_geq`: `level_is_geq(l, 0) = [1]` with zero reads/writes. -/
theorem level_is_geq_zero_right (env : ModuleEnv) (l : UInt32) (gls : Nat → UInt32) (mem : ByteMem) :
    byteExecRaw env 20 rawBody_level_is_geq [l, 0] gls mem = some ([1], gls, mem) := by
  by_cases h0 : l = 0
  · subst h0; exact level_is_geq_refl env 0 gls mem
  · have hbeqF : (l == 0) = false := beq_eq_false_iff_ne.mpr h0
    unfold byteExecRaw; rw [decode_level_is_geq]
    simp only [levelIsGeqInstrs, byteEvalInstrs, byteEvalInstr, initLocals, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, hbeqF, beq_self_eq_true,
      boolToU32_ne_zero, Bool.false_eq_true, ↓reduceIte]

/-- Unconditional fast-path reflexivity of `$level_is_equiv`: returns `[1]` in O(1) with zero reads/writes. -/
theorem level_is_equiv_refl (env : ModuleEnv) (l : UInt32) (gls : Nat → UInt32) (mem : ByteMem) :
    byteExecRaw env 20 rawBody_level_is_equiv [l, l] gls mem = some ([1], gls, mem) := by
  unfold byteExecRaw; rw [decode_level_is_equiv]
  simp only [levelIsEquivInstrs, byteEvalInstrs, byteEvalInstr, initLocals, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some, beq_self_eq_true, boolToU32_ne_zero, ↓reduceIte]


end Proofs.LevelOrder
