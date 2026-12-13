import Proofs.ParAcyclicity.ReadOnlyFrame

/-!
  `Proofs.ParAcyclicity.RehashHt` — Real-Bytecode Frame Soundness for
  `$rehash_ht` (`spec_24`, 275 B) and `$rehash_name_ht` (`spec_25`, 61 B),
  preserving both `ParProtectedAgree sp` and `NameArenaMonotone oldCnt`.
-/

namespace Proofs.ParAcyclicity

open Wasm Kernel Generated Generated.Deep Generated.All Proofs.LevelOrder

private def rehashHtStoreBranch : List Instr :=
  [.localGet 14, .localGet 12, .localGet 6, .i32And, .localGet 9, .i32Or, .i32Store 2 0]

private def rehashHtInner0 : List Instr := [
  .localGet 2, .localGet 13, .i32Const 2, .i32Shl, .i32Add, .localSet 14,
  .localGet 14, .i32Load 2 0, .i32Eqz,
  .ifElse .empty rehashHtStoreBranch [
    .localGet 13, .i32Const 1, .i32Add, .localGet 5, .i32And, .localSet 13, .br 1
  ]
]

private def rehashHtOuter0 : List Instr := [
  .localGet 9, .localGet 4, .i32GeU, .brIf 1,
  .localGet 10, .i32Load 2 0, .localSet 12,
  .localGet 12, .localGet 5, .i32And, .localSet 13,
  .loop .empty rehashHtInner0,
  .localGet 10, .localGet 11, .i32Add, .localSet 10,
  .localGet 9, .i32Const 1, .i32Add, .localSet 9,
  .br 0
]

private def rehashHtInner1 : List Instr := [
  .localGet 2, .localGet 13, .i32Const 2, .i32Shl, .i32Add, .localSet 14,
  .localGet 14, .i32Load 2 0, .i32Eqz,
  .ifElse .empty rehashHtStoreBranch [
    .localGet 13, .i32Const 1, .i32Add, .localGet 5, .i32And, .localSet 13,
    .localGet 13, .localGet 3, .i32Eq, .ifElse .empty [.i32Const 0, .localSet 13] [],
    .br 1
  ]
]

private def rehashHtOuter1 : List Instr := [
  .localGet 9, .localGet 4, .i32GeU, .brIf 1,
  .localGet 10, .i32Load 2 0, .localSet 12,
  .localGet 12, .localGet 5, .i32And, .localSet 13,
  .localGet 13, .localGet 3, .i32Eq, .ifElse .empty [.i32Const 0, .localSet 13] [],
  .loop .empty rehashHtInner1,
  .localGet 10, .localGet 11, .i32Add, .localSet 10,
  .localGet 9, .i32Const 1, .i32Add, .localSet 9,
  .br 0
]

private def rehashHtInstrs : List Instr := [
  .localGet 5, .i32Const 1, .i32Add, .i32Const 2, .i32Shl, .localSet 7,
  .localGet 3, .i32Const 2, .i32Shl, .localSet 8,
  .localGet 7, .localGet 8, .i32GtU, .ifElse .empty [.localGet 8, .localSet 7] [],
  .localGet 2, .i32Const 0, .localGet 7, .memoryFill,
  .i32Const 1, .localGet 1, .i32Shl, .localSet 11,
  .localGet 0, .localGet 11, .i32Add, .localSet 10,
  .i32Const 1, .localSet 9,
  .localGet 5, .localGet 3, .i32LtU,
  .ifElse .empty [.block .empty [.loop .empty rehashHtOuter0], .ret] [],
  .block .empty [.loop .empty rehashHtOuter1]
]

set_option maxRecDepth 8192 in
private theorem decode_rehash_ht :
    Decode.decodeBody spec_24.rawBytes = some { numLocals := 8, instrs := rehashHtInstrs } := by rfl

private def rehashNameHtInstrs : List Instr := [
  .globalGet 17, .i32Const 2, .i32Shl, .i32Const 3, .i32Or, .localSet 0,
  .localGet 0, .i32Const 0x3FFFFF, .i32GtU, .ifElse .empty [.i32Const 0x3FFFFF, .localSet 0] [],
  .localGet 0, .globalSet 17,
  .i32Const 0x200000C, .i32Const 4, .i32Const 0x4000000, .i32Const 0x3FFFFF,
  .globalGet 1, .localGet 0, .i32Const 0, .call Generated.Vertical.FuncId.rehash_ht
]

private theorem decode_rehash_name_ht :
    Decode.decodeBody spec_25.rawBytes = some { numLocals := 1, instrs := rehashNameHtInstrs } := by rfl

private theorem rehashHt_store_elim {env : ModuleEnv} {sp oldCnt ea : UInt32}
    {locs gls : Nat → UInt32} {mem : ByteMem} {f : Nat} {cb : Control} {stb : ByteState}
    (hsp : sp.toNat ≤ 0x3C000000) (heaLo : 0x04000000 ≤ ea.toNat) (heaHi : ea.toNat + 4 ≤ 0x05000000)
    (hl14 : locs 14 = ea)
    (hthen : (∃ st1, (byteEvalInstrs env f rehashHtStoreBranch ⟨locs, gls, mem, []⟩ = .ok .normal st1 ∨
                      byteEvalInstrs env f rehashHtStoreBranch ⟨locs, gls, mem, []⟩ = .ok (.br 0) st1) ∧
                      byteEvalInstrs env f [] st1 = .ok cb stb) ∨
             (cb = .ret ∧ byteEvalInstrs env f rehashHtStoreBranch ⟨locs, gls, mem, []⟩ = .ok .ret stb) ∨
             (∃ d, cb = .br d ∧ byteEvalInstrs env f rehashHtStoreBranch ⟨locs, gls, mem, []⟩ = .ok (.br (d + 1)) stb)) :
    cb = .normal ∧ stb.locals = locs ∧ stb.globals = gls ∧ stb.stack = [] ∧
    ParProtectedAgree sp mem stb.mem ∧ NameArenaMonotone oldCnt mem stb.mem := by
  let val := (locs 12 &&& locs 6) ||| locs 9
  have hpreS : byteEvalInstrs env 16
      [.localGet 14, .localGet 12, .localGet 6, .i32And, .localGet 9, .i32Or]
      ⟨locs, gls, mem, []⟩ = .ok .normal ⟨locs, gls, mem, [val, ea]⟩ := by
    simp [byteEvalInstrs, byteEvalInstr, hl14, val]
  cases hst : mem.store32 ea val with
  | none =>
    exfalso
    rcases hthen with ⟨_, hbr | hbr, _⟩ | ⟨_, hbr⟩ | ⟨_, _, hbr⟩
    all_goals (unfold rehashHtStoreBranch at hbr
               obtain ⟨_, _, h'⟩ := byteEvalInstrs_det_prefix hpreS hbr
               exact byteEvalInstrs_store32_none_absurd (eff_add_zero ea) hst h')
  | some m1 =>
    have hdet : byteEvalInstrs env 20 rehashHtStoreBranch ⟨locs, gls, mem, []⟩ =
        .ok .normal ⟨locs, gls, m1, []⟩ := by
      unfold rehashHtStoreBranch
      simp [byteEvalInstrs, byteEvalInstr, hl14, val, eff_add_zero, hst]
    rcases hthen with ⟨_, hbr | hbr, hrest⟩ | ⟨_, hbr⟩ | ⟨_, _, hbr⟩
    · obtain ⟨_, rfl⟩ := byteEvalInstrs_det hbr hdet
      have hnil : byteEvalInstrs env 2 [] ⟨locs, gls, m1, []⟩ = .ok .normal ⟨locs, gls, m1, []⟩ := rfl
      obtain ⟨rfl, rfl⟩ := byteEvalInstrs_det hrest hnil
      exact ⟨rfl, rfl, rfl, rfl, parProtectedAgree_of_store32_lo hsp (by omega) hst,
        nameArenaMonotone_of_store32_outside (Or.inr (by omega)) (by omega) hst⟩
    · obtain ⟨hc, _⟩ := byteEvalInstrs_det hbr hdet; cases hc
    · obtain ⟨hc, _⟩ := byteEvalInstrs_det hbr hdet; cases hc
    · obtain ⟨hc, _⟩ := byteEvalInstrs_det hbr hdet; cases hc

private theorem eval_rehashHt_inner {env : ModuleEnv} {sp oldCnt : UInt32} (hsp : sp.toNat ≤ 0x3C000000)
    (is1 : Bool) :
    ∀ fuel (st : ByteState) (c : Control) (st' : ByteState),
      st.locals 2 = 0x04000000 → (st.locals 5).toNat ≤ 0x3FFFFF → (st.locals 13).toNat ≤ 0x3FFFFF →
      st.stack = [] →
      byteEvalInstr env fuel (.loop .empty (if is1 then rehashHtInner1 else rehashHtInner0)) st = .ok c st' →
      c = .normal ∧ st'.globals = st.globals ∧
      st'.locals 2 = 0x04000000 ∧ st'.locals 3 = st.locals 3 ∧ st'.locals 4 = st.locals 4 ∧
      st'.locals 5 = st.locals 5 ∧ st'.locals 6 = st.locals 6 ∧ st'.locals 9 = st.locals 9 ∧
      st'.locals 10 = st.locals 10 ∧ st'.locals 11 = st.locals 11 ∧ st'.stack = [] ∧
      ParProtectedAgree sp st.mem st'.mem ∧ NameArenaMonotone oldCnt st.mem st'.mem := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ h; simp [byteEvalInstr] at h
  | succ f ih =>
    intro st c st' hl2 hl5 hl13 hstk h
    rcases st with ⟨locs, gls, mem, stk⟩; dsimp only at hl2 hl5 hl13 hstk; subst hstk
    simp only [byteEvalInstr] at h
    let ea := (0x04000000 : UInt32) + (locs 13 <<< (2 &&& 31))
    let locs14 := setAt locs 14 ea
    have ⟨heaLo, heaHi⟩ := nameHtSlot_bounds (locs 13) hl13
    cases hbody : byteEvalInstrs env f (if is1 then rehashHtInner1 else rehashHtInner0)
        ⟨locs, gls, mem, []⟩ with
    | trap _ => rw [hbody] at h; cases h
    | ok cb stb =>
      rw [hbody] at h
      have hpre1 : byteEvalInstrs env 18
          [.localGet 2, .localGet 13, .i32Const 2, .i32Shl, .i32Add, .localSet 14, .localGet 14]
          ⟨locs, gls, mem, []⟩ = .ok .normal ⟨locs14, gls, mem, [ea]⟩ := by
        simp [byteEvalInstrs, byteEvalInstr, hl2, ea, locs14, setAt]
      cases is1
      · unfold rehashHtInner0 at hbody
        obtain ⟨_, _, h1⟩ := byteEvalInstrs_det_prefix hpre1 hbody
        cases hld : mem.load32 ea with
        | none => exact False.elim (byteEvalInstrs_load32_none_absurd (eff_add_zero ea) hld h1)
        | some v =>
          have hpre2 : byteEvalInstrs env 8 [.i32Load 2 0, .i32Eqz] ⟨locs14, gls, mem, [ea]⟩ =
              .ok .normal ⟨locs14, gls, mem, [boolToU32 (v == 0)]⟩ := by
            simp [byteEvalInstrs, byteEvalInstr, eff_add_zero, hld]
          obtain ⟨_, _, h2⟩ := byteEvalInstrs_det_prefix hpre2 h1
          rcases byteEvalInstrs_ifElse_elim h2 with ⟨_, _, _, hif⟩ | ⟨_, _, _, hif⟩
          · obtain ⟨rfl, hlb, hgb, hsb, hp, hn⟩ :=
              rehashHt_store_elim (oldCnt := oldCnt) hsp heaLo heaHi (by simp [locs14, ea, setAt]) hif
            cases h
            exact ⟨rfl, hgb, by rw [hlb]; simp [locs14, setAt, hl2], by rw [hlb]; simp [locs14, setAt],
              by rw [hlb]; simp [locs14, setAt], by rw [hlb]; simp [locs14, setAt],
              by rw [hlb]; simp [locs14, setAt], by rw [hlb]; simp [locs14, setAt],
              by rw [hlb]; simp [locs14, setAt], by rw [hlb]; simp [locs14, setAt], hsb, hp, hn⟩
          · let nxt13 := (locs 13 + 1) &&& locs 5
            let locsN := setAt locs14 13 nxt13
            have hdetE : byteEvalInstrs env 20
                [.localGet 13, .i32Const 1, .i32Add, .localGet 5, .i32And, .localSet 13, .br 1]
                ⟨locs14, gls, mem, []⟩ = .ok (.br 1) ⟨locsN, gls, mem, []⟩ := by
              simp [byteEvalInstrs, byteEvalInstr, locs14, locsN, nxt13, setAt]
            have hfin : cb = .br 0 ∧ stb = ⟨locsN, gls, mem, []⟩ := by
              rcases hif with ⟨_, hbr | hbr, _⟩ | ⟨_, hbr⟩ | ⟨d, rfl, hbr⟩
              · obtain ⟨hc, _⟩ := byteEvalInstrs_det hbr hdetE; cases hc
              · obtain ⟨hc, _⟩ := byteEvalInstrs_det hbr hdetE; cases hc
              · obtain ⟨hc, _⟩ := byteEvalInstrs_det hbr hdetE; cases hc
              · obtain ⟨hc, rfl⟩ := byteEvalInstrs_det hbr hdetE; cases hc; exact ⟨rfl, rfl⟩
            obtain ⟨rfl, rfl⟩ := hfin
            have hih := ih ⟨locsN, gls, mem, []⟩ c st'
              (by simp [locsN, locs14, setAt, hl2]) (by simp [locsN, locs14, setAt]; exact hl5)
              (by simp [locsN, setAt]; exact and_le_mask _ _ hl5) rfl h
            simpa [locsN, locs14, setAt] using hih
      · unfold rehashHtInner1 at hbody
        obtain ⟨_, _, h1⟩ := byteEvalInstrs_det_prefix hpre1 hbody
        cases hld : mem.load32 ea with
        | none => exact False.elim (byteEvalInstrs_load32_none_absurd (eff_add_zero ea) hld h1)
        | some v =>
          have hpre2 : byteEvalInstrs env 8 [.i32Load 2 0, .i32Eqz] ⟨locs14, gls, mem, [ea]⟩ =
              .ok .normal ⟨locs14, gls, mem, [boolToU32 (v == 0)]⟩ := by
            simp [byteEvalInstrs, byteEvalInstr, eff_add_zero, hld]
          obtain ⟨_, _, h2⟩ := byteEvalInstrs_det_prefix hpre2 h1
          rcases byteEvalInstrs_ifElse_elim h2 with ⟨_, _, _, hif⟩ | ⟨_, _, _, hif⟩
          · obtain ⟨rfl, hlb, hgb, hsb, hp, hn⟩ :=
              rehashHt_store_elim (oldCnt := oldCnt) hsp heaLo heaHi (by simp [locs14, ea, setAt]) hif
            cases h
            exact ⟨rfl, hgb, by rw [hlb]; simp [locs14, setAt, hl2], by rw [hlb]; simp [locs14, setAt],
              by rw [hlb]; simp [locs14, setAt], by rw [hlb]; simp [locs14, setAt],
              by rw [hlb]; simp [locs14, setAt], by rw [hlb]; simp [locs14, setAt],
              by rw [hlb]; simp [locs14, setAt], by rw [hlb]; simp [locs14, setAt], hsb, hp, hn⟩
          · let nxt13 := (locs 13 + 1) &&& locs 5
            let fin13 := if nxt13 == locs 3 then (0 : UInt32) else nxt13
            let locsN := setAt locs14 13 fin13
            have hdetE : byteEvalInstrs env 35
                [.localGet 13, .i32Const 1, .i32Add, .localGet 5, .i32And, .localSet 13,
                 .localGet 13, .localGet 3, .i32Eq, .ifElse .empty [.i32Const 0, .localSet 13] [], .br 1]
                ⟨locs14, gls, mem, []⟩ = .ok (.br 1) ⟨locsN, gls, mem, []⟩ := by
              by_cases heq : nxt13 == locs 3
              · simp [byteEvalInstrs, byteEvalInstr, locs14, locsN, fin13, nxt13, heq, boolToU32, setAt]
                funext i; by_cases hi : i = 13 <;> simp [hi, setAt]
              · have heqF : (nxt13 == locs 3) = false := Bool.eq_false_iff.mpr heq
                simp [byteEvalInstrs, byteEvalInstr, locs14, locsN, fin13, nxt13, heqF, boolToU32, setAt]
            have hfin : cb = .br 0 ∧ stb = ⟨locsN, gls, mem, []⟩ := by
              rcases hif with ⟨_, hbr | hbr, _⟩ | ⟨_, hbr⟩ | ⟨d, rfl, hbr⟩
              · obtain ⟨hc, _⟩ := byteEvalInstrs_det hbr hdetE; cases hc
              · obtain ⟨hc, _⟩ := byteEvalInstrs_det hbr hdetE; cases hc
              · obtain ⟨hc, _⟩ := byteEvalInstrs_det hbr hdetE; cases hc
              · obtain ⟨hc, rfl⟩ := byteEvalInstrs_det hbr hdetE; cases hc; exact ⟨rfl, rfl⟩
            obtain ⟨rfl, rfl⟩ := hfin
            have hfin13_le : fin13.toNat ≤ 0x3FFFFF := by
              dsimp only [fin13]; split
              · exact Nat.zero_le _
              · exact and_le_mask _ _ hl5
            have hih := ih ⟨locsN, gls, mem, []⟩ c st'
              (by simp [locsN, locs14, setAt, hl2]) (by simp [locsN, locs14, setAt]; exact hl5)
              (by simp [locsN, setAt]; exact hfin13_le) rfl h
            simpa [locsN, locs14, setAt] using hih

private theorem eval_rehashHt_outer {env : ModuleEnv} {sp oldCnt : UInt32} (hsp : sp.toNat ≤ 0x3C000000)
    (is1 : Bool) :
    ∀ fuel (st : ByteState) (c : Control) (st' : ByteState),
      st.locals 2 = 0x04000000 → (st.locals 5).toNat ≤ 0x3FFFFF → st.stack = [] →
      byteEvalInstr env fuel (.loop .empty (if is1 then rehashHtOuter1 else rehashHtOuter0)) st = .ok c st' →
      c = .br 0 ∧ st'.globals = st.globals ∧ st'.stack = [] ∧
      ParProtectedAgree sp st.mem st'.mem ∧ NameArenaMonotone oldCnt st.mem st'.mem := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ h; simp [byteEvalInstr] at h
  | succ f ih =>
    intro st c st' hl2 hl5 hstk h
    rcases st with ⟨locs, gls, mem, stk⟩; dsimp only at hl2 hl5 hstk; subst hstk
    simp only [byteEvalInstr] at h
    cases hb : byteEvalInstrs env f (if is1 then rehashHtOuter1 else rehashHtOuter0)
        ⟨locs, gls, mem, []⟩ with
    | trap _ => rw [hb] at h; cases h
    | ok cb stb =>
      rw [hb] at h
      by_cases hge : locs 4 ≤ locs 9
      · have hbr : cb = .br 1 ∧ stb = ⟨locs, gls, mem, []⟩ := by
          have hpreB : byteEvalInstrs env 8 [.localGet 9, .localGet 4, .i32GeU]
              ⟨locs, gls, mem, []⟩ = .ok .normal ⟨locs, gls, mem, [1]⟩ := by
            simp [byteEvalInstrs, byteEvalInstr, hge, boolToU32]
          cases is1
          · unfold rehashHtOuter0 at hb
            obtain ⟨f', _, hb'⟩ := byteEvalInstrs_det_prefix hpreB hb
            cases f' with | zero => simp [byteEvalInstrs] at hb' | succ f1 =>
            cases f1 with | zero => simp [byteEvalInstrs, byteEvalInstr] at hb' | succ _ =>
            simp only [byteEvalInstrs, byteEvalInstr, show ((1 : UInt32) != 0) = true by decide, ↓reduceIte] at hb'
            cases hb'; exact ⟨rfl, rfl⟩
          · unfold rehashHtOuter1 at hb
            obtain ⟨f', _, hb'⟩ := byteEvalInstrs_det_prefix hpreB hb
            cases f' with | zero => simp [byteEvalInstrs] at hb' | succ f1 =>
            cases f1 with | zero => simp [byteEvalInstrs, byteEvalInstr] at hb' | succ _ =>
            simp only [byteEvalInstrs, byteEvalInstr, show ((1 : UInt32) != 0) = true by decide, ↓reduceIte] at hb'
            cases hb'; exact ⟨rfl, rfl⟩
        obtain ⟨rfl, rfl⟩ := hbr; cases h
        exact ⟨rfl, rfl, rfl, ParProtectedAgree.refl sp mem, NameArenaMonotone.refl oldCnt mem⟩
      · have hpre : byteEvalInstrs env 12 [.localGet 9, .localGet 4, .i32GeU, .brIf 1, .localGet 10]
            ⟨locs, gls, mem, []⟩ = .ok .normal ⟨locs, gls, mem, [locs 10]⟩ := by
          simp [byteEvalInstrs, byteEvalInstr, hge, boolToU32]
        have hstep : ∀ {fRest} {sIn : ByteState},
            sIn.locals 2 = 0x04000000 → (sIn.locals 5).toNat ≤ 0x3FFFFF →
            (sIn.locals 13).toNat ≤ 0x3FFFFF → sIn.globals = gls → sIn.mem = mem → sIn.stack = [] →
            byteEvalInstrs env fRest [
              .loop .empty (if is1 then rehashHtInner1 else rehashHtInner0),
              .localGet 10, .localGet 11, .i32Add, .localSet 10,
              .localGet 9, .i32Const 1, .i32Add, .localSet 9, .br 0
            ] sIn = .ok cb stb →
            cb = .br 0 ∧ stb.globals = gls ∧ stb.locals 2 = 0x04000000 ∧
            (stb.locals 5).toNat ≤ 0x3FFFFF ∧ stb.stack = [] ∧
            ParProtectedAgree sp mem stb.mem ∧ NameArenaMonotone oldCnt mem stb.mem := by
          intro fRest sIn hl2' hl5' hl13' hg' hm' hs' hrest
          cases fRest with | zero => simp [byteEvalInstrs] at hrest | succ fr =>
          simp only [byteEvalInstrs] at hrest
          cases hlp : byteEvalInstr env fr (.loop .empty (if is1 then rehashHtInner1 else rehashHtInner0)) sIn with
          | trap _ => rw [hlp] at hrest; cases hrest
          | ok cl stl =>
            rw [hlp] at hrest
            obtain ⟨rfl, hgl, hl2l, _, _, hl5l, _, _, _, _, hstkl, hpag, hnam⟩ :=
              eval_rehashHt_inner (oldCnt := oldCnt) hsp is1 fr sIn cl stl hl2' hl5' hl13' hs' hlp
            have hdetTail : byteEvalInstrs env 20 [
                .localGet 10, .localGet 11, .i32Add, .localSet 10,
                .localGet 9, .i32Const 1, .i32Add, .localSet 9, .br 0] stl =
                .ok (.br 0) { stl with
                  locals := setAt (setAt stl.locals 10 (stl.locals 10 + stl.locals 11)) 9 (stl.locals 9 + 1) } := by
              rcases stl with ⟨ll, gl, ml, sl⟩; dsimp only at hstkl; subst hstkl
              simp [byteEvalInstrs, byteEvalInstr, setAt]
            obtain ⟨rfl, rfl⟩ := byteEvalInstrs_det hrest hdetTail
            rw [hg'] at hgl; rw [hm'] at hpag hnam
            exact ⟨rfl, hgl, by simp [setAt, hl2l], by simp [setAt, hl5l]; exact hl5', hstkl, hpag, hnam⟩
        have hstepRes : cb = .br 0 ∧ stb.globals = gls ∧ stb.locals 2 = 0x04000000 ∧
            (stb.locals 5).toNat ≤ 0x3FFFFF ∧ stb.stack = [] ∧
            ParProtectedAgree sp mem stb.mem ∧ NameArenaMonotone oldCnt mem stb.mem := by
          cases is1
          · unfold rehashHtOuter0 at hb
            obtain ⟨_, _, h1⟩ := byteEvalInstrs_det_prefix hpre hb
            cases hld : mem.load32 (locs 10) with
            | none => exact False.elim (byteEvalInstrs_load32_none_absurd (eff_add_zero _) hld h1)
            | some hval =>
              let locs13 := setAt (setAt locs 12 hval) 13 (hval &&& locs 5)
              have hpre2 : byteEvalInstrs env 14
                  [.i32Load 2 0, .localSet 12, .localGet 12, .localGet 5, .i32And, .localSet 13]
                  ⟨locs, gls, mem, [locs 10]⟩ = .ok .normal ⟨locs13, gls, mem, []⟩ := by
                simp [byteEvalInstrs, byteEvalInstr, eff_add_zero, hld, locs13, setAt]
              obtain ⟨_, _, h2⟩ := byteEvalInstrs_det_prefix hpre2 h1
              exact hstep (by simp [locs13, setAt, hl2]) (by simp [locs13, setAt]; exact hl5)
                (by simp [locs13, setAt]; exact and_le_mask _ _ hl5) rfl rfl rfl h2
          · unfold rehashHtOuter1 at hb
            obtain ⟨_, _, h1⟩ := byteEvalInstrs_det_prefix hpre hb
            cases hld : mem.load32 (locs 10) with
            | none => exact False.elim (byteEvalInstrs_load32_none_absurd (eff_add_zero _) hld h1)
            | some hval =>
              let s0 := hval &&& locs 5
              let s1 := if s0 == locs 3 then (0 : UInt32) else s0
              let locs13 := setAt (setAt locs 12 hval) 13 s1
              have hpre2 : byteEvalInstrs env 30
                  [.i32Load 2 0, .localSet 12, .localGet 12, .localGet 5, .i32And, .localSet 13,
                   .localGet 13, .localGet 3, .i32Eq, .ifElse .empty [.i32Const 0, .localSet 13] []]
                  ⟨locs, gls, mem, [locs 10]⟩ = .ok .normal ⟨locs13, gls, mem, []⟩ := by
                by_cases heq : s0 == locs 3
                · simp [byteEvalInstrs, byteEvalInstr, eff_add_zero, hld, locs13, s1, s0, heq, boolToU32, setAt]
                  funext i; by_cases hi : i = 13 <;> simp [hi, setAt]
                · have heqF : (s0 == locs 3) = false := Bool.eq_false_iff.mpr heq
                  simp [byteEvalInstrs, byteEvalInstr, eff_add_zero, hld, locs13, s1, s0, heqF, boolToU32, setAt]
              obtain ⟨_, _, h2⟩ := byteEvalInstrs_det_prefix hpre2 h1
              have hs1_le : s1.toNat ≤ 0x3FFFFF := by
                dsimp only [s1]; split
                · exact Nat.zero_le _
                · exact and_le_mask _ _ hl5
              exact hstep (by simp [locs13, setAt, hl2]) (by simp [locs13, setAt]; exact hl5)
                (by simp [locs13, setAt]; exact hs1_le) rfl rfl rfl h2
        obtain ⟨rfl, hgb, hl2b, hl5b, hstkb, hpag1, hnam1⟩ := hstepRes
        obtain ⟨rfl, hgf, hstkf, hpag2, hnam2⟩ := ih stb c st' hl2b hl5b hstkb h
        exact ⟨rfl, hgf.trans hgb, hstkf, hpag1.trans hpag2, hnam1.trans hnam2⟩

theorem eval_rehash_ht_par_protected {env : ModuleEnv}
    (henv24 : env Generated.Vertical.FuncId.rehash_ht = some spec_24)
    {fuel : Nat} {locs gls : Nat → UInt32} {mem : ByteMem}
    {a0 a1 a4 newMask a6 sp oldCnt : UInt32} {rest : List UInt32}
    {ctrl : Control} {st' : ByteState}
    (hsp : sp.toNat ≤ 0x3C000000) (hmask : newMask.toNat ≤ 0x3FFFFF)
    (hcall : byteEvalInstr env fuel (.call Generated.Vertical.FuncId.rehash_ht)
      ⟨locs, gls, mem, a6 :: newMask :: a4 :: 0x3FFFFF :: 0x04000000 :: a1 :: a0 :: rest⟩ = .ok ctrl st') :
    ctrl = .normal ∧ st'.locals = locs ∧ st'.globals = gls ∧ st'.stack = rest ∧
    ParProtectedAgree sp mem st'.mem ∧ NameArenaMonotone oldCnt mem st'.mem := by
  obtain ⟨rfl, _, _, _, _, _, _, resSt, _, _, henv, hdec, hpop, _, hev, htake, hstEq⟩ :=
    byteEvalInstr_call_elim hcall
  rw [henv24] at henv; cases henv
  rw [decode_rehash_ht] at hdec; cases hdec
  dsimp only [spec_24] at hpop htake
  simp only [popArgs, List.nil_append, Option.some.injEq, Prod.mk.injEq] at hpop
  obtain ⟨hargs, rfl⟩ := hpop; subst hargs
  let l7_0 := (newMask + 1) <<< 2
  let l8 := (0x3FFFFF : UInt32) <<< 2
  let l7 := if l8 < l7_0 then l8 else l7_0
  let locs8 := setAt (setAt (initLocals [a0, a1, 0x04000000, 0x3FFFFF, a4, newMask, a6]) 7 l7) 8 l8
  have hpre1 : byteEvalInstrs env 35 [
      .localGet 5, .i32Const 1, .i32Add, .i32Const 2, .i32Shl, .localSet 7,
      .localGet 3, .i32Const 2, .i32Shl, .localSet 8,
      .localGet 7, .localGet 8, .i32GtU, .ifElse .empty [.localGet 8, .localSet 7] [],
      .localGet 2, .i32Const 0, .localGet 7]
      ⟨initLocals [a0, a1, 0x04000000, 0x3FFFFF, a4, newMask, a6], gls, mem, []⟩ =
      .ok .normal ⟨locs8, gls, mem, [l7, 0, 0x04000000]⟩ := by
    have h2 : ((2 : UInt32) &&& 31) = 2 := by decide
    have hl8c : ((0x3FFFFF : UInt32) <<< 2) = 16777212 := by decide
    by_cases hgt : (16777212 : UInt32) < (newMask + 1) <<< 2
    · simp [byteEvalInstrs, byteEvalInstr, initLocals, List.getD, locs8, l7, l7_0, l8, h2, hl8c, hgt, boolToU32, setAt]
      funext i; by_cases hi : i = 7 <;> by_cases hi8 : i = 8 <;> simp [hi, hi8, setAt]
    · simp [byteEvalInstrs, byteEvalInstr, initLocals, List.getD, locs8, l7, l7_0, l8, h2, hl8c, hgt, boolToU32, setAt]
  obtain ⟨_, _, h1⟩ := byteEvalInstrs_det_prefix hpre1 hev
  have hl8_val : l8.toNat = 0x00FFFFFC := by decide
  have hl7_le : l7.toNat ≤ 0x00FFFFFC := by
    dsimp only [l7]; split
    · omega
    · rename_i hng; rw [UInt32.lt_iff_toNat_lt] at hng; omega
  cases hfl : mem.fillBytes 0x04000000 0 l7 with
  | none =>
    exfalso
    cases ‹Nat› with | zero => simp [byteEvalInstrs] at h1 | succ f' =>
    cases f' with | zero => simp [byteEvalInstrs, byteEvalInstr] at h1 | succ _ =>
    simp [byteEvalInstrs, byteEvalInstr, hfl] at h1
  | some m1 =>
    have hb04 : (0x04000000 : UInt32).toNat = 0x04000000 := by decide
    have hpag1 : ParProtectedAgree sp mem m1 := parProtectedAgree_of_fillBytes_lo hsp (by omega) hfl
    have hnam1 : NameArenaMonotone oldCnt mem m1 := nameArenaMonotone_of_fillBytes_ge (by decide) hfl
    let l11 := (1 : UInt32) <<< (a1 &&& 31)
    let locs9 := setAt (setAt (setAt locs8 11 l11) 10 (a0 + l11)) 9 1
    have hpre2 : byteEvalInstrs env 25 [
        .memoryFill, .i32Const 1, .localGet 1, .i32Shl, .localSet 11,
        .localGet 0, .localGet 11, .i32Add, .localSet 10, .i32Const 1, .localSet 9,
        .localGet 5, .localGet 3, .i32LtU]
        ⟨locs8, gls, mem, [l7, 0, 0x04000000]⟩ =
        .ok .normal ⟨locs9, gls, m1, [boolToU32 (newMask < 0x3FFFFF)]⟩ := by
      simp [byteEvalInstrs, byteEvalInstr, hfl, locs9, locs8, l11, setAt, initLocals, List.getD]
    obtain ⟨_, _, h2⟩ := byteEvalInstrs_det_prefix hpre2 h1
    have hbody : resSt.globals = gls ∧ ParProtectedAgree sp mem resSt.mem ∧
        NameArenaMonotone oldCnt mem resSt.mem := by
      rcases byteEvalInstrs_ifEmpty_elim h2 with ⟨_, _, _, hthen⟩ | ⟨_, _, _, helse⟩
      · have hrun : ∀ {f' c' s'},
            byteEvalInstrs env f' [.block .empty [.loop .empty rehashHtOuter0], .ret]
              ⟨locs9, gls, m1, []⟩ = .ok c' s' →
            c' = .ret ∧ s'.globals = gls ∧
            ParProtectedAgree sp m1 s'.mem ∧ NameArenaMonotone oldCnt m1 s'.mem := by
          intro f' c' s' hr
          obtain ⟨f3, cl, stl, hlp, hcont⟩ := byteEvalInstrs_block_loop_elim hr
          obtain ⟨rfl, hgl, _, hpag, hnam⟩ := eval_rehashHt_outer (oldCnt := oldCnt) hsp false f3 _ cl stl
            (by simp [locs9, locs8, setAt, initLocals, List.getD])
            (by simp [locs9, locs8, setAt, initLocals, List.getD]; exact hmask) rfl hlp
          rcases hcont with ⟨_, hret⟩ | ⟨hc, _⟩ | ⟨_, hc, _⟩
          · simp only [byteEvalInstrs, byteEvalInstr] at hret; cases hret
            exact ⟨rfl, hgl, hpag, hnam⟩
          · cases hc
          · cases hc
        rcases hthen with ⟨_, hbr | hbr, _⟩ | ⟨_, hbr⟩ | ⟨_, _, hbr⟩
        · obtain ⟨hc, _⟩ := hrun hbr; cases hc
        · obtain ⟨hc, _⟩ := hrun hbr; cases hc
        · obtain ⟨_, hg, hpag2, hnam2⟩ := hrun hbr
          exact ⟨hg, hpag1.trans hpag2, hnam1.trans hnam2⟩
        · obtain ⟨hc, _⟩ := hrun hbr; cases hc
      · obtain ⟨f3, cl, stl, hlp, hcont⟩ := byteEvalInstrs_block_loop_elim helse
        obtain ⟨rfl, hgl, _, hpag2, hnam2⟩ := eval_rehashHt_outer (oldCnt := oldCnt) hsp true f3 _ cl stl
          (by simp [locs9, locs8, setAt, initLocals, List.getD])
          (by simp [locs9, locs8, setAt, initLocals, List.getD]; exact hmask) rfl hlp
        rcases hcont with ⟨_, hnil⟩ | ⟨hc, _⟩ | ⟨_, hc, _⟩
        · simp only [byteEvalInstrs] at hnil; cases hnil
          exact ⟨hgl, hpag1.trans hpag2, hnam1.trans hnam2⟩
        · cases hc
        · cases hc
    simp only [takeResults, Option.some.injEq] at htake; subst htake
    rw [hstEq]
    exact ⟨rfl, rfl, hbody.1, rfl, hbody.2.1, hbody.2.2⟩

theorem eval_rehash_name_ht_par_protected {env : ModuleEnv}
    (henv24 : env Generated.Vertical.FuncId.rehash_ht = some spec_24)
    (henv25 : env Generated.Vertical.FuncId.rehash_name_ht = some spec_25)
    {fuel : Nat} {locs gls : Nat → UInt32} {mem : ByteMem} {sp oldCnt : UInt32}
    {rest : List UInt32} {ctrl : Control} {st' : ByteState}
    (hsp : sp.toNat ≤ 0x3C000000)
    (hcall : byteEvalInstr env fuel (.call Generated.Vertical.FuncId.rehash_name_ht)
      ⟨locs, gls, mem, rest⟩ = .ok ctrl st') :
    ctrl = .normal ∧ st'.locals = locs ∧ st'.stack = rest ∧
    (∀ gid, gid ≠ 17 → st'.globals gid = gls gid) ∧
    (st'.globals 17).toNat ≤ 0x3FFFFF ∧
    ParProtectedAgree sp mem st'.mem ∧ NameArenaMonotone oldCnt mem st'.mem := by
  obtain ⟨rfl, _, _, _, _, _, _, resSt, _, _, henv, hdec, hpop, _, hev, htake, hstEq⟩ :=
    byteEvalInstr_call_elim hcall
  rw [henv25] at henv; cases henv
  rw [decode_rehash_name_ht] at hdec; cases hdec
  dsimp only [spec_25] at hpop htake
  simp only [popArgs, Option.some.injEq, Prod.mk.injEq] at hpop
  obtain ⟨hargs, rfl⟩ := hpop; subst hargs
  let m0 := (gls 17 <<< 2) ||| 3
  let m1 := if (0x3FFFFF : UInt32) < m0 then (0x3FFFFF : UInt32) else m0
  let locs1 := setAt (initLocals []) 0 m1
  let gls1 := setAt gls 17 m1
  have hm1_le : m1.toNat ≤ 0x3FFFFF := by
    have hmax : (0x3FFFFF : UInt32).toNat = 0x3FFFFF := by decide
    dsimp only [m1]; split
    · omega
    · rename_i hng; rw [UInt32.lt_iff_toNat_lt] at hng; omega
  have hpre : byteEvalInstrs env 40 [
      .globalGet 17, .i32Const 2, .i32Shl, .i32Const 3, .i32Or, .localSet 0,
      .localGet 0, .i32Const 0x3FFFFF, .i32GtU, .ifElse .empty [.i32Const 0x3FFFFF, .localSet 0] [],
      .localGet 0, .globalSet 17,
      .i32Const 0x200000C, .i32Const 4, .i32Const 0x4000000, .i32Const 0x3FFFFF,
      .globalGet 1, .localGet 0, .i32Const 0]
      ⟨initLocals [], gls, mem, []⟩ =
      .ok .normal ⟨locs1, gls1, mem, [0, m1, gls 1, 0x3FFFFF, 0x04000000, 4, 0x0200000C]⟩ := by
    by_cases hgt : (0x3FFFFF : UInt32) < m0
    · simp [byteEvalInstrs, byteEvalInstr, locs1, gls1, m1, m0, hgt, boolToU32, setAt]
      funext i; by_cases hi : i = 0 <;> simp [hi, setAt]
    · simp [byteEvalInstrs, byteEvalInstr, locs1, gls1, m1, m0, hgt, boolToU32, setAt]
  obtain ⟨_, _, h1⟩ := byteEvalInstrs_det_prefix hpre hev
  obtain ⟨_, stR, _, hcR, h2⟩ := byteEvalInstrs_call_cons_elim h1
  obtain ⟨_, _, hgR, _, hpag, hnam⟩ := eval_rehash_ht_par_protected (oldCnt := oldCnt) henv24 hsp hm1_le hcR
  have hnil : byteEvalInstrs env 2 [] stR = .ok .normal stR := rfl
  obtain ⟨_, rfl⟩ := byteEvalInstrs_det h2 hnil
  simp only [takeResults, Option.some.injEq] at htake; subst htake
  rw [hstEq]
  refine ⟨rfl, rfl, rfl, fun gid hne => by rw [hgR]; simp [gls1, setAt, beq_false_of_ne hne],
    by rw [hgR]; simp [gls1, setAt]; exact hm1_le, hpag, hnam⟩

end Proofs.ParAcyclicity
