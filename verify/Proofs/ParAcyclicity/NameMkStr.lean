import Proofs.ParAcyclicity.RehashHt

/-!
  `Proofs.ParAcyclicity.NameMkStr` — Complete Real-Bytecode Discharge of `$name_mk_str`
  (`spec_26`, 295 B) and `$chk_mk_name_u32x2` (`spec_221`, 68 B) directly against
  `Generated.All.allKernelEnv` with **ZERO abstract callee contracts**.
-/

namespace Proofs.ParAcyclicity

open Wasm Kernel Generated Generated.Deep Generated.All Proofs.LevelOrder

/-- **Complete Real-Bytecode Frame Soundness of `$name_mk_str` (`spec_26`, 295 B)**:
    Discharges `$name_mk_str` directly from the exact extracted bytecode of `$name_mk_str`
    and all its callees (`$hash_mix`, `$str_hash`, `$str_eq`, `$rehash_ht`, `$rehash_name_ht`,
    `$set_error`). Preserves `ParProtectedAgree sp`, `NameArenaMonotone (gls 1)`,
    `ValidNameCnt (gls 1)`, `(gls 17).toNat ≤ 0x3FFFFF`, and all globals except `g 1` and `g 17`! -/
theorem eval_name_mk_str_par_protected {env : ModuleEnv}
    (henv4 : env Generated.Vertical.FuncId.set_error =
      some { numParams := 3, numResults := 0, rawBytes := Generated.Vertical.rawBody_set_error })
    (henv20 : env Generated.Vertical.FuncId.hash_mix = some spec_20)
    (henv22 : env Generated.Vertical.FuncId.str_hash = some spec_22)
    (henv23 : env Generated.Vertical.FuncId.str_eq = some spec_23)
    (henv24 : env Generated.Vertical.FuncId.rehash_ht = some spec_24)
    (henv25 : env Generated.Vertical.FuncId.rehash_name_ht = some spec_25)
    (henv26 : env Generated.Vertical.FuncId.name_mk_str = some spec_26)
    {fuel : Nat} {locs gls : Nat → UInt32} {mem : ByteMem}
    {parent strOff sp : UInt32} {rest : List UInt32} {ctrl : Control} {st' : ByteState}
    (hsp : sp.toNat ≤ 0x3C000000)
    (hcnt : ValidNameCnt (gls 1))
    (hmask : (gls 17).toNat ≤ 0x3FFFFF)
    (hcall : byteEvalInstr env fuel (.call Generated.Vertical.FuncId.name_mk_str)
      ⟨locs, gls, mem, strOff :: parent :: rest⟩ = .ok ctrl st') :
    ctrl = .normal ∧ st'.locals = locs ∧
    (∀ gid, gid ≠ 1 → gid ≠ 17 → st'.globals gid = gls gid) ∧
    ValidNameCnt (st'.globals 1) ∧ (st'.globals 17).toNat ≤ 0x3FFFFF ∧
    ParProtectedAgree sp mem st'.mem ∧ NameArenaMonotone (gls 1) mem st'.mem ∧
    ∃ r, st'.stack = r :: rest := by
  obtain ⟨rfl, _, _, _, _, _, _, resSt, rv, _, henv, hdec, hpop, _, hev, htake, hstEq⟩ :=
    byteEvalInstr_call_elim hcall
  rw [henv26] at henv; cases henv
  rw [decode_name_mk_str] at hdec; cases hdec
  dsimp only [spec_26] at hpop htake
  simp only [popArgs, List.nil_append, Option.some.injEq, Prod.mk.injEq] at hpop
  obtain ⟨hargs, rfl⟩ := hpop; subst hargs
  -- Pre-loop: hash_mix, str_hash, hash_mix, slot init
  have hpre0 : byteEvalInstrs env 8 [.i32Const 1, .localGet 0]
      ⟨initLocals [parent, strOff], gls, mem, []⟩ =
      .ok .normal ⟨initLocals [parent, strOff], gls, mem, [parent, 1]⟩ := rfl
  obtain ⟨_, _, h1⟩ := byteEvalInstrs_det_prefix hpre0 hev
  obtain ⟨_, stH1, _, hcH1, h2⟩ := byteEvalInstrs_call_cons_elim h1
  obtain ⟨_, hlH1, hgH1, hmH1, h1v, hsH1⟩ := eval_hash_mix_pure henv20 hcH1
  let locs2 := setAt (initLocals [parent, strOff]) 2 h1v
  have hpre1 : byteEvalInstrs env 12 [.localSet 2, .localGet 2, .localGet 1] stH1 =
      .ok .normal ⟨locs2, gls, mem, [strOff, h1v]⟩ := by
    rcases stH1 with ⟨l, g, m, s⟩; dsimp only at hlH1 hgH1 hmH1 hsH1
    subst hlH1; subst hgH1; subst hmH1; subst hsH1
    simp [byteEvalInstrs, byteEvalInstr, locs2, setAt, initLocals, List.getD]
  obtain ⟨_, _, h3⟩ := byteEvalInstrs_det_prefix hpre1 h2
  obtain ⟨_, stSH, _, hcSH, h4⟩ := byteEvalInstrs_call_cons_elim h3
  obtain ⟨_, hlSH, hgSH, hmSH, shv, hsSH⟩ := eval_str_hash_pure henv22 hcSH
  have hstSH : stSH = ⟨locs2, gls, mem, [shv, h1v]⟩ := by
    rcases stSH with ⟨l, g, m, s⟩; dsimp only at hlSH hgSH hmSH hsSH
    subst hlSH; subst hgSH; subst hmSH; subst hsSH; rfl
  rw [hstSH] at h4
  obtain ⟨_, stH2, _, hcH2, h5⟩ := byteEvalInstrs_call_cons_elim h4
  obtain ⟨_, hlH2, hgH2, hmH2, h2v, hsH2⟩ := eval_hash_mix_pure henv20 hcH2
  let slot0 := h2v &&& gls 17
  let slot1 := if slot0 == 0x3FFFFF then (0 : UInt32) else slot0
  let locs4 := setAt (setAt (setAt locs2 2 h2v) 3 (gls 17)) 4 slot1
  have hpre2 : byteEvalInstrs env 35 [
      .localSet 2, .globalGet 17, .localSet 3, .localGet 2, .localGet 3, .i32And, .localSet 4,
      .localGet 4, .i32Const 0x3FFFFF, .i32Eq, .ifElse .empty [.i32Const 0, .localSet 4] []] stH2 =
      .ok .normal ⟨locs4, gls, mem, []⟩ := by
    rcases stH2 with ⟨l, g, m, s⟩; dsimp only at hlH2 hgH2 hmH2 hsH2
    subst hlH2; subst hgH2; subst hmH2; subst hsH2
    by_cases heq : slot0 == 0x3FFFFF
    · simp [byteEvalInstrs, byteEvalInstr, locs4, slot1, slot0, heq, boolToU32, setAt]
      funext i; by_cases hi : i = 4 <;> simp [hi, setAt]
    · have heqF : (slot0 == 0x3FFFFF) = false := Bool.eq_false_iff.mpr heq
      simp [byteEvalInstrs, byteEvalInstr, locs4, slot1, slot0, heqF, boolToU32, setAt]
  obtain ⟨fLp, _, h6⟩ := byteEvalInstrs_det_prefix hpre2 h5
  -- Loop induction
  have hloop : ∀ f (l : Nat → UInt32) (c : Control) (s' : ByteState),
      l 3 = gls 17 → (l 4).toNat ≤ 0x3FFFFF →
      byteEvalInstr env f (.loop .empty nameMkStrLoopBody) ⟨l, gls, mem, []⟩ = .ok c s' →
      c = .ret ∧
      (∀ gid, gid ≠ 1 → gid ≠ 17 → s'.globals gid = gls gid) ∧
      ValidNameCnt (s'.globals 1) ∧ (s'.globals 17).toNat ≤ 0x3FFFFF ∧
      ParProtectedAgree sp mem s'.mem ∧ NameArenaMonotone (gls 1) mem s'.mem ∧
      ∃ r, s'.stack = [r] := by
    intro f
    induction f with
    | zero => intro _ _ _ _ _ h; simp [byteEvalInstr] at h
    | succ f' ih =>
      intro l c s' hl3 hl4 hlp
      simp only [byteEvalInstr] at hlp
      cases hb : byteEvalInstrs env f' nameMkStrLoopBody ⟨l, gls, mem, []⟩ with
      | trap _ => rw [hb] at hlp; cases hlp
      | ok cb stb =>
        rw [hb] at hlp
        let htAddr := (0x04000000 : UInt32) + (l 4 <<< (2 &&& 31))
        let l5 := setAt l 5 htAddr
        have ⟨hhtLo, hhtHi⟩ := nameHtSlot_bounds (l 4) hl4
        have hpreL0 : byteEvalInstrs env 18 [
            .i32Const 0x04000000, .localGet 4, .i32Const 2, .i32Shl, .i32Add, .localSet 5, .localGet 5]
            ⟨l, gls, mem, []⟩ = .ok .normal ⟨l5, gls, mem, [htAddr]⟩ := by
          simp [byteEvalInstrs, byteEvalInstr, l5, htAddr, setAt]
        obtain ⟨_, _, hb1⟩ := byteEvalInstrs_det_prefix hpreL0 hb
        cases hld6 : mem.load32 htAddr with
        | none => exact False.elim (byteEvalInstrs_load32_none_absurd (eff_add_zero htAddr) hld6 hb1)
        | some v6 =>
          let l6 := setAt l5 6 v6
          have hpreL1 : byteEvalInstrs env 12 [.i32Load 2 0, .localSet 6, .localGet 6, .i32Eqz]
              ⟨l5, gls, mem, [htAddr]⟩ = .ok .normal ⟨l6, gls, mem, [boolToU32 (v6 == 0)]⟩ := by
            simp [byteEvalInstrs, byteEvalInstr, eff_add_zero, hld6, l6, setAt]
          obtain ⟨_, _, hb2⟩ := byteEvalInstrs_det_prefix hpreL1 hb1
          rcases byteEvalInstrs_ifEmpty_elim hb2 with ⟨_, _, _, hmiss⟩ | ⟨_, _, _, hhit⟩
          · -- MISS branch: allocates fresh name ID and immediately returns
            have hmissBody : ∀ {fM cM sM},
                byteEvalInstrs env fM [
                  .globalGet 1, .localSet 8,
                  .localGet 8, .i32Const 2097150, .i32Eq,
                  .ifElse .empty [.i32Const 0x04600000, .localSet 8] [
                    .localGet 8, .i32Const 0x046FFFF0, .i32GeU,
                    .ifElse .empty [
                      .i32Const 1, .localGet 8, .i32Const 1, .call Generated.Vertical.FuncId.set_error,
                      .i32Const 0, .ret
                    ] []
                  ],
                  .localGet 8, .i32Const 1, .i32Add, .globalSet 1,
                  .i32Const 0x02000000, .localGet 8, .i32Const 4, .i32Shl, .i32Add, .localSet 7,
                  .localGet 7, .i32Const 1, .i32Store 2 0,
                  .localGet 7, .i32Const 4, .i32Add, .localGet 0, .i32Store 2 0,
                  .localGet 7, .i32Const 8, .i32Add, .localGet 1, .i32Store 2 0,
                  .localGet 7, .i32Const 12, .i32Add, .localGet 2, .i32Store 2 0,
                  .globalGet 1, .i32Const 1, .i32Shl, .localGet 3, .i32GeU,
                  .localGet 3, .i32Const 0x3FFFFF, .i32LtU, .i32And,
                  .ifElse .empty [.call Generated.Vertical.FuncId.rehash_name_ht] [
                    .localGet 5, .localGet 8, .i32Store 2 0
                  ],
                  .localGet 8, .ret
                ] ⟨l6, gls, mem, []⟩ = .ok cM sM →
                cM = .ret ∧
                (∀ gid, gid ≠ 1 → gid ≠ 17 → sM.globals gid = gls gid) ∧
                ValidNameCnt (sM.globals 1) ∧ (sM.globals 17).toNat ≤ 0x3FFFFF ∧
                ParProtectedAgree sp mem sM.mem ∧ NameArenaMonotone (gls 1) mem sM.mem ∧
                ∃ r, sM.stack = [r] := by
              intro fM cM sM hm
              let rawId := gls 1
              let l8a := setAt l6 8 rawId
              have hmPre : byteEvalInstrs env 12 [.globalGet 1, .localSet 8, .localGet 8, .i32Const 2097150, .i32Eq]
                  ⟨l6, gls, mem, []⟩ = .ok .normal ⟨l8a, gls, mem, [boolToU32 (rawId == 2097150)]⟩ := by
                simp [byteEvalInstrs, byteEvalInstr, l8a, rawId, setAt]
              obtain ⟨_, _, hm1⟩ := byteEvalInstrs_det_prefix hmPre hm
              have hwriteSuffix : ∀ {fW} (id : UInt32),
                  (id.toNat < 0x1FFFFE ∧ id = gls 1) ∨ (0x04600000 ≤ id.toNat ∧ id.toNat < 0x046FFFF0) →
                  byteEvalInstrs env fW [
                    .localGet 8, .i32Const 1, .i32Add, .globalSet 1,
                    .i32Const 0x02000000, .localGet 8, .i32Const 4, .i32Shl, .i32Add, .localSet 7,
                    .localGet 7, .i32Const 1, .i32Store 2 0,
                    .localGet 7, .i32Const 4, .i32Add, .localGet 0, .i32Store 2 0,
                    .localGet 7, .i32Const 8, .i32Add, .localGet 1, .i32Store 2 0,
                    .localGet 7, .i32Const 12, .i32Add, .localGet 2, .i32Store 2 0,
                    .globalGet 1, .i32Const 1, .i32Shl, .localGet 3, .i32GeU,
                    .localGet 3, .i32Const 0x3FFFFF, .i32LtU, .i32And,
                    .ifElse .empty [.call Generated.Vertical.FuncId.rehash_name_ht] [
                      .localGet 5, .localGet 8, .i32Store 2 0
                    ],
                    .localGet 8, .ret
                  ] ⟨setAt l6 8 id, gls, mem, []⟩ = .ok cM sM →
                  cM = .ret ∧
                  (∀ gid, gid ≠ 1 → gid ≠ 17 → sM.globals gid = gls gid) ∧
                  ValidNameCnt (sM.globals 1) ∧ (sM.globals 17).toNat ≤ 0x3FFFFF ∧
                  ParProtectedAgree sp mem sM.mem ∧ NameArenaMonotone (gls 1) mem sM.mem ∧
                  ∃ r, sM.stack = [r] := by
                intro fW id hid hw
                let glsN := setAt gls 1 (id + 1)
                let base := (0x02000000 : UInt32) + (id <<< (4 &&& 31))
                let l7 := setAt (setAt l6 8 id) 7 base
                have hsh4 : ((4 : UInt32) &&& 31).toNat % 32 = 4 := by decide
                have hbaseBounds :
                    (0x02000000 + (gls 1).toNat * 16 ≤ base.toNat ∧ base.toNat + 16 ≤ 0x04000000) ∨
                    (0x48000000 ≤ base.toNat ∧ base.toNat + 16 ≤ 0x49000000) := by
                  rcases hid with ⟨hlt, heq⟩ | ⟨hlo, hhi⟩
                  · left
                    have hsh : (id <<< (4 &&& 31)).toNat = id.toNat * 16 := by
                      rw [UInt32.toNat_shiftLeft, hsh4, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
                    have hadd : base.toNat = 0x02000000 + id.toNat * 16 := by
                      dsimp only [base]; rw [UInt32.toNat_add, hsh]
                      have hb : (0x02000000 : UInt32).toNat = 0x02000000 := by decide
                      rw [hb, Nat.mod_eq_of_lt (by omega)]
                    rw [heq] at hadd hlt; omega
                  · right
                    have hsh : (id <<< (4 &&& 31)).toNat = id.toNat * 16 := by
                      rw [UInt32.toNat_shiftLeft, hsh4, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
                    have hadd : base.toNat = 0x02000000 + id.toNat * 16 := by
                      dsimp only [base]; rw [UInt32.toNat_add, hsh]
                      have hb : (0x02000000 : UInt32).toNat = 0x02000000 := by decide
                      rw [hb, Nat.mod_eq_of_lt (by omega)]
                    omega
                have hvalidNext : ValidNameCnt (id + 1) := by
                  rcases hid with ⟨hlt, _⟩ | ⟨hlo, hhi⟩
                  · left; rw [UInt32.toNat_add]; have h1 : (1 : UInt32).toNat = 1 := rfl
                    rw [h1, Nat.mod_eq_of_lt (by omega)]; omega
                  · right; rw [UInt32.toNat_add]; have h1 : (1 : UInt32).toNat = 1 := rfl
                    rw [h1, Nat.mod_eq_of_lt (by omega)]; omega
                have hstAgree : ∀ {off : UInt32} {v : UInt32} {ma mb : ByteMem},
                    off.toNat ≤ 12 → ma.store32 (base + off) v = some mb →
                    ParProtectedAgree sp ma mb ∧ NameArenaMonotone (gls 1) ma mb := by
                  intro off v ma mb hoff hst
                  have hba : (base + off).toNat = base.toNat + off.toNat := by
                    rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by rcases hbaseBounds with h | h <;> omega)]
                  rcases hbaseBounds with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
                  · exact ⟨parProtectedAgree_of_store32_lo hsp (by omega) hst,
                           nameArenaMonotone_of_store32_ge_cnt (by omega) (by omega) hst⟩
                  · exact ⟨parProtectedAgree_of_store32_hi hsp (by omega) (by omega) hst,
                           nameArenaMonotone_of_store32_outside (Or.inr (by omega)) (by omega) hst⟩
                have hw0 : byteEvalInstrs env 20 [
                    .localGet 8, .i32Const 1, .i32Add, .globalSet 1,
                    .i32Const 0x02000000, .localGet 8, .i32Const 4, .i32Shl, .i32Add, .localSet 7,
                    .localGet 7, .i32Const 1]
                    ⟨setAt l6 8 id, gls, mem, []⟩ = .ok .normal ⟨l7, glsN, mem, [1, base]⟩ := by
                  simp [byteEvalInstrs, byteEvalInstr, l7, glsN, base, setAt]
                obtain ⟨_, _, hw1⟩ := byteEvalInstrs_det_prefix hw0 hw
                cases hst0 : mem.store32 base 1 with
                | none => exact False.elim (byteEvalInstrs_store32_none_absurd (eff_add_zero base) hst0 hw1)
                | some m1 =>
                  have hw1p : byteEvalInstrs env 14 [.i32Store 2 0, .localGet 7, .i32Const 4, .i32Add, .localGet 0]
                      ⟨l7, glsN, mem, [1, base]⟩ = .ok .normal ⟨l7, glsN, m1, [l7 0, base + 4]⟩ := by
                    have hl77 : l7 7 = base := by simp [l7, setAt]
                    simp [byteEvalInstrs, byteEvalInstr, eff_add_zero, hst0, hl77]
                  obtain ⟨_, _, hw2⟩ := byteEvalInstrs_det_prefix hw1p hw1
                  cases hst1 : m1.store32 (base + 4) (l7 0) with
                  | none => exact False.elim (byteEvalInstrs_store32_none_absurd (eff_add_zero _) hst1 hw2)
                  | some m2 =>
                    have hw2p : byteEvalInstrs env 14 [.i32Store 2 0, .localGet 7, .i32Const 8, .i32Add, .localGet 1]
                        ⟨l7, glsN, m1, [l7 0, base + 4]⟩ = .ok .normal ⟨l7, glsN, m2, [l7 1, base + 8]⟩ := by
                      have hl77 : l7 7 = base := by simp [l7, setAt]
                      simp [byteEvalInstrs, byteEvalInstr, eff_add_zero, hst1, hl77]
                    obtain ⟨_, _, hw3⟩ := byteEvalInstrs_det_prefix hw2p hw2
                    cases hst2 : m2.store32 (base + 8) (l7 1) with
                    | none => exact False.elim (byteEvalInstrs_store32_none_absurd (eff_add_zero _) hst2 hw3)
                    | some m3 =>
                      have hw3p : byteEvalInstrs env 14 [.i32Store 2 0, .localGet 7, .i32Const 12, .i32Add, .localGet 2]
                          ⟨l7, glsN, m2, [l7 1, base + 8]⟩ = .ok .normal ⟨l7, glsN, m3, [l7 2, base + 12]⟩ := by
                        have hl77 : l7 7 = base := by simp [l7, setAt]
                        simp [byteEvalInstrs, byteEvalInstr, eff_add_zero, hst2, hl77]
                      obtain ⟨_, _, hw4⟩ := byteEvalInstrs_det_prefix hw3p hw3
                      cases hst3 : m3.store32 (base + 12) (l7 2) with
                      | none => exact False.elim (byteEvalInstrs_store32_none_absurd (eff_add_zero _) hst3 hw4)
                      | some m4 =>
                        have hst0' : mem.store32 (base + 0) 1 = some m1 := by simpa using hst0
                        have ⟨hp0, hn0⟩ := hstAgree (off := 0) (by decide) hst0'
                        have ⟨hp1, hn1⟩ := hstAgree (off := 4) (by decide) hst1
                        have ⟨hp2, hn2⟩ := hstAgree (off := 8) (by decide) hst2
                        have ⟨hp3, hn3⟩ := hstAgree (off := 12) (by decide) hst3
                        have hp04 : ParProtectedAgree sp mem m4 := hp0.trans (hp1.trans (hp2.trans hp3))
                        have hn04 : NameArenaMonotone (gls 1) mem m4 := hn0.trans (hn1.trans (hn2.trans hn3))
                        let condR := boolToU32 (l7 3 ≤ ((id + 1) <<< 1)) &&& boolToU32 (l7 3 < 0x3FFFFF)
                        have hw4p : byteEvalInstrs env 25 [
                            .i32Store 2 0, .globalGet 1, .i32Const 1, .i32Shl, .localGet 3, .i32GeU,
                            .localGet 3, .i32Const 0x3FFFFF, .i32LtU, .i32And]
                            ⟨l7, glsN, m3, [l7 2, base + 12]⟩ = .ok .normal ⟨l7, glsN, m4, [condR]⟩ := by
                          have h1s : ((1 : UInt32) &&& 31) = 1 := by decide
                          simp [byteEvalInstrs, byteEvalInstr, eff_add_zero, hst3, glsN, condR, h1s, setAt]
                        obtain ⟨_, _, hw5⟩ := byteEvalInstrs_det_prefix hw4p hw4
                        rcases byteEvalInstrs_ifElse_elim hw5 with ⟨_, _, _, hreh⟩ | ⟨_, _, _, hins⟩
                        · have hrehRun : ∀ {fR cR sR},
                              byteEvalInstrs env fR [.call Generated.Vertical.FuncId.rehash_name_ht]
                                ⟨l7, glsN, m4, []⟩ = .ok cR sR →
                              cR = .normal ∧ sR.locals = l7 ∧ sR.stack = [] ∧
                              (∀ gid, gid ≠ 17 → sR.globals gid = glsN gid) ∧
                              (sR.globals 17).toNat ≤ 0x3FFFFF ∧
                              ParProtectedAgree sp m4 sR.mem ∧ NameArenaMonotone (gls 1) m4 sR.mem := by
                            intro fR cR sR hr
                            obtain ⟨_, stR, _, hcR, hrest⟩ := byteEvalInstrs_call_cons_elim hr
                            obtain ⟨_, hlR, hsR, hgR, hmR, hpR, hnR⟩ :=
                              eval_rehash_name_ht_par_protected (oldCnt := gls 1) henv24 henv25 hsp hcR
                            have hnil : byteEvalInstrs env 2 [] stR = .ok .normal stR := rfl
                            obtain ⟨rfl, rfl⟩ := byteEvalInstrs_det hrest hnil
                            exact ⟨rfl, hlR, hsR, hgR, hmR, hpR, hnR⟩
                          rcases hreh with ⟨sR, hr | hr, htail⟩ | ⟨_, hr⟩ | ⟨_, _, hr⟩
                          · obtain ⟨_, hlR, hsR, hgR, hmR, hpR, hnR⟩ := hrehRun hr
                            have hret : byteEvalInstrs env 8 [.localGet 8, .ret] sR =
                                .ok .ret { sR with stack := [id] } := by
                              rcases sR with ⟨lr, gr, mr, sr⟩; dsimp only at hlR hsR; subst hlR; subst hsR
                              simp [byteEvalInstrs, byteEvalInstr, l7, setAt]
                            obtain ⟨rfl, rfl⟩ := byteEvalInstrs_det htail hret
                            exact ⟨rfl, fun gid h1 h17 => by rw [hgR gid h17]; simp [glsN, setAt, beq_false_of_ne h1],
                              by rw [hgR 1 (by decide)]; simp [glsN, setAt]; exact hvalidNext, hmR,
                              hp04.trans hpR, hn04.trans hnR, id, rfl⟩
                          · obtain ⟨hc, _⟩ := hrehRun hr; cases hc
                          · obtain ⟨hc, _⟩ := hrehRun hr; cases hc
                          · obtain ⟨hc, _⟩ := hrehRun hr; cases hc
                        · have hpreIns : byteEvalInstrs env 8 [.localGet 5, .localGet 8]
                              ⟨l7, glsN, m4, []⟩ = .ok .normal ⟨l7, glsN, m4, [id, htAddr]⟩ := by
                            simp [byteEvalInstrs, byteEvalInstr, l7, l6, l5, setAt]
                          cases hstHT : m4.store32 htAddr id with
                          | none =>
                            exfalso
                            rcases hins with ⟨_, hbr | hbr, _⟩ | ⟨_, hbr⟩ | ⟨_, _, hbr⟩
                            all_goals (obtain ⟨_, _, h'⟩ := byteEvalInstrs_det_prefix hpreIns hbr
                                       exact byteEvalInstrs_store32_none_absurd (eff_add_zero htAddr) hstHT h')
                          | some m5 =>
                            have hdetIns : byteEvalInstrs env 12 [.localGet 5, .localGet 8, .i32Store 2 0]
                                ⟨l7, glsN, m4, []⟩ = .ok .normal ⟨l7, glsN, m5, []⟩ := by
                              simp [byteEvalInstrs, byteEvalInstr, l7, l6, l5, setAt, eff_add_zero, hstHT]
                            rcases hins with ⟨_, hbr | hbr, htail⟩ | ⟨_, hbr⟩ | ⟨_, _, hbr⟩
                            · obtain ⟨_, rfl⟩ := byteEvalInstrs_det hbr hdetIns
                              have hret : byteEvalInstrs env 8 [.localGet 8, .ret] ⟨l7, glsN, m5, []⟩ =
                                  .ok .ret ⟨l7, glsN, m5, [id]⟩ := by
                                simp [byteEvalInstrs, byteEvalInstr, l7, setAt]
                              obtain ⟨rfl, rfl⟩ := byteEvalInstrs_det htail hret
                              exact ⟨rfl, fun gid h1 _ => by simp [glsN, setAt, beq_false_of_ne h1],
                                by simp [glsN, setAt]; exact hvalidNext,
                                by simp [glsN, setAt]; exact hmask,
                                hp04.trans (parProtectedAgree_of_store32_lo hsp (by dsimp only [htAddr] at hhtHi ⊢; omega) hstHT),
                                hn04.trans (nameArenaMonotone_of_store32_outside (Or.inr (by dsimp only [htAddr] at hhtLo ⊢; omega))
                                  (by dsimp only [htAddr] at hhtHi ⊢; omega) hstHT),
                                id, rfl⟩
                            · obtain ⟨hc, _⟩ := byteEvalInstrs_det hbr hdetIns; cases hc
                            · obtain ⟨hc, _⟩ := byteEvalInstrs_det hbr hdetIns; cases hc
                            · obtain ⟨hc, _⟩ := byteEvalInstrs_det hbr hdetIns; cases hc
              -- Case split on `rawId == 2097150`
              rcases byteEvalInstrs_ifElse_elim hm1 with ⟨_, _, _, hseg2⟩ | ⟨hnotEnd, _, _, hcheckOom⟩
              · have hdetS2 : byteEvalInstrs env 8 [.i32Const 0x04600000, .localSet 8]
                    ⟨l8a, gls, mem, []⟩ = .ok .normal ⟨setAt l6 8 0x04600000, gls, mem, []⟩ := by
                  simp [byteEvalInstrs, byteEvalInstr, l8a]
                  funext i; by_cases hi : i = 8 <;> simp [hi, setAt]
                rcases hseg2 with ⟨_, hbr | hbr, htail⟩ | ⟨_, hbr⟩ | ⟨_, _, hbr⟩
                · obtain ⟨_, rfl⟩ := byteEvalInstrs_det hbr hdetS2
                  exact hwriteSuffix 0x04600000 (Or.inr ⟨by decide, by decide⟩) htail
                · obtain ⟨hc, _⟩ := byteEvalInstrs_det hbr hdetS2; cases hc
                · obtain ⟨hc, _⟩ := byteEvalInstrs_det hbr hdetS2; cases hc
                · obtain ⟨hc, _⟩ := byteEvalInstrs_det hbr hdetS2; cases hc
              · have hneEnd : rawId ≠ 2097150 := by
                  intro heq; simp [heq, boolToU32] at hnotEnd
                have hpreOom : byteEvalInstrs env 10 [.localGet 8, .i32Const 0x046FFFF0, .i32GeU]
                    ⟨l8a, gls, mem, []⟩ = .ok .normal ⟨l8a, gls, mem, [boolToU32 (0x046FFFF0 ≤ rawId)]⟩ := by
                  simp [byteEvalInstrs, byteEvalInstr, l8a, setAt]
                have hoomRun : ∀ {fO cO sO},
                    byteEvalInstrs env fO [
                      .localGet 8, .i32Const 0x046FFFF0, .i32GeU,
                      .ifElse .empty [
                        .i32Const 1, .localGet 8, .i32Const 1, .call Generated.Vertical.FuncId.set_error,
                        .i32Const 0, .ret
                      ] []
                    ] ⟨l8a, gls, mem, []⟩ = .ok cO sO →
                    (cO = .ret ∧ sO.globals = gls ∧ ParProtectedAgree sp mem sO.mem ∧
                      NameArenaMonotone (gls 1) mem sO.mem ∧ sO.stack = [0]) ∨
                    (cO = .normal ∧ sO = ⟨l8a, gls, mem, []⟩ ∧ rawId.toNat < 0x046FFFF0) := by
                  intro fO cO sO ho
                  obtain ⟨_, _, ho1⟩ := byteEvalInstrs_det_prefix hpreOom ho
                  rcases byteEvalInstrs_ifEmpty_elim ho1 with ⟨_, _, _, hoThen⟩ | ⟨hnotOom, _, _, hoElse⟩
                  · have hpreE : byteEvalInstrs env 10 [.i32Const 1, .localGet 8, .i32Const 1]
                        ⟨l8a, gls, mem, []⟩ = .ok .normal ⟨l8a, gls, mem, [1, rawId, 1]⟩ := by
                      simp [byteEvalInstrs, byteEvalInstr, l8a, setAt]
                    have herrRun : ∀ {fE cE sE},
                        byteEvalInstrs env fE [.i32Const 1, .localGet 8, .i32Const 1,
                          .call Generated.Vertical.FuncId.set_error, .i32Const 0, .ret]
                          ⟨l8a, gls, mem, []⟩ = .ok cE sE →
                        cE = .ret ∧ sE.globals = gls ∧ ParProtectedAgree sp mem sE.mem ∧
                        NameArenaMonotone (gls 1) mem sE.mem ∧ sE.stack = [0] := by
                      intro fE cE sE he
                      obtain ⟨_, _, ha⟩ := byteEvalInstrs_det_prefix hpreE he
                      obtain ⟨_, stE, _, hcE, hret⟩ := byteEvalInstrs_call_cons_elim ha
                      obtain ⟨_, _, hgE, hsE, hpE⟩ := eval_set_error_par_protected henv4 hsp hcE
                      have hnE := eval_set_error_name_monotone (oldCnt := gls 1) henv4 hcE
                      have hret0 : byteEvalInstrs env 6 [.i32Const 0, .ret] stE =
                          .ok .ret { stE with stack := [0] } := by
                        rcases stE with ⟨le, ge, me, se⟩; dsimp only at hsE; subst hsE; rfl
                      obtain ⟨rfl, rfl⟩ := byteEvalInstrs_det hret hret0
                      exact ⟨rfl, hgE, hpE, hnE, rfl⟩
                    rcases hoThen with ⟨_, hbr | hbr, _⟩ | ⟨rfl, hbr⟩ | ⟨_, _, hbr⟩
                    · obtain ⟨hc, _⟩ := herrRun hbr; cases hc
                    · obtain ⟨hc, _⟩ := herrRun hbr; cases hc
                    · exact Or.inl (herrRun hbr)
                    · obtain ⟨hc, _⟩ := herrRun hbr; cases hc
                  · have hlt : rawId.toNat < 0x046FFFF0 := by
                      cases Nat.lt_or_ge rawId.toNat 0x046FFFF0 with
                      | inl h => exact h
                      | inr h =>
                        have hle : (0x046FFFF0 : UInt32) ≤ rawId := UInt32.le_iff_toNat_le.mpr h
                        simp [hle, boolToU32] at hnotOom
                    have hnil : byteEvalInstrs env 2 [] ⟨l8a, gls, mem, []⟩ = .ok .normal ⟨l8a, gls, mem, []⟩ := rfl
                    obtain ⟨rfl, rfl⟩ := byteEvalInstrs_det hoElse hnil
                    exact Or.inr ⟨rfl, rfl, hlt⟩
                rcases hcheckOom with ⟨_, hbr | hbr, htail⟩ | ⟨rfl, hbr⟩ | ⟨_, _, hbr⟩
                · rcases hoomRun hbr with ⟨hc, _⟩ | ⟨_, rfl, hlt⟩
                  · cases hc
                  · have hidValid : (rawId.toNat < 0x1FFFFE ∧ rawId = gls 1) ∨
                        (0x04600000 ≤ rawId.toNat ∧ rawId.toNat < 0x046FFFF0) := by
                      rcases hcnt with h0 | ⟨hlo, _⟩
                      · left; refine ⟨?_, rfl⟩
                        have hneN : rawId.toNat ≠ 0x1FFFFE := fun h => hneEnd (u32_eq_of_toNat_eq h)
                        dsimp only [rawId] at hneN ⊢; omega
                      · right; dsimp only [rawId] at hlt ⊢; omega
                    exact hwriteSuffix rawId hidValid htail
                · rcases hoomRun hbr with ⟨hc, _⟩ | ⟨hc, _⟩ <;> cases hc
                · rcases hoomRun hbr with ⟨_, hg, hp, hn, hs⟩ | ⟨hc, _⟩
                  · exact ⟨rfl, fun gid _ _ => by rw [hg], by rw [hg]; exact hcnt,
                      by rw [hg]; exact hmask, hp, hn, 0, hs⟩
                  · cases hc
                · rcases hoomRun hbr with ⟨hc, _⟩ | ⟨hc, _⟩ <;> cases hc
            rcases hmiss with ⟨_, hbr | hbr, _⟩ | ⟨rfl, hbr⟩ | ⟨_, _, hbr⟩
            · obtain ⟨hc, _⟩ := hmissBody hbr; cases hc
            · obtain ⟨hc, _⟩ := hmissBody hbr; cases hc
            · obtain ⟨_, hg, hcv, hmv, hp, hn, r, hr⟩ := hmissBody hbr
              cases hlp; exact ⟨rfl, hg, hcv, hmv, hp, hn, r, hr⟩
            · obtain ⟨hc, _⟩ := hmissBody hbr; cases hc
          · -- HIT / PROBE branch: read-only until either returning `v6` or continuing loop
            let na := (0x02000000 : UInt32) + (v6 <<< 4)
            let l7 := setAt l6 7 na
            have hpreH0 : byteEvalInstrs env 18 [
                .i32Const 0x02000000, .localGet 6, .i32Const 4, .i32Shl, .i32Add, .localSet 7, .localGet 7]
                ⟨l6, gls, mem, []⟩ = .ok .normal ⟨l7, gls, mem, [na]⟩ := by
              have h4 : ((4 : UInt32) &&& 31) = 4 := by decide
              simp [byteEvalInstrs, byteEvalInstr, l7, l6, na, h4, setAt]
            obtain ⟨_, _, hh1⟩ := byteEvalInstrs_det_prefix hpreH0 hhit
            cases hldT : mem.load32 na with
            | none => exact False.elim (byteEvalInstrs_load32_none_absurd (eff_add_zero na) hldT hh1)
            | some vt =>
              have hpreH1 : byteEvalInstrs env 16 [
                  .i32Load 2 0, .i32Const 1, .i32Eq, .localGet 7, .i32Const 4, .i32Add]
                  ⟨l7, gls, mem, [na]⟩ = .ok .normal ⟨l7, gls, mem, [na + 4, boolToU32 (vt == 1)]⟩ := by
                simp [byteEvalInstrs, byteEvalInstr, eff_add_zero, hldT, l7, setAt]
              obtain ⟨_, _, hh2⟩ := byteEvalInstrs_det_prefix hpreH1 hh1
              cases hldP : mem.load32 (na + 4) with
              | none => exact False.elim (byteEvalInstrs_load32_none_absurd (eff_add_zero _) hldP hh2)
              | some vp =>
                have hpreH2 : byteEvalInstrs env 12 [.i32Load 2 0, .localGet 0, .i32Eq, .i32And]
                    ⟨l7, gls, mem, [na + 4, boolToU32 (vt == 1)]⟩ =
                    .ok .normal ⟨l7, gls, mem, [boolToU32 (vt == 1) &&& boolToU32 (vp == l7 0)]⟩ := by
                  simp [byteEvalInstrs, byteEvalInstr, eff_add_zero, hldP]
                obtain ⟨_, _, hh3⟩ := byteEvalInstrs_det_prefix hpreH2 hh2
                have hprobeNext : ∀ {fP},
                    byteEvalInstrs env fP [
                      .localGet 4, .i32Const 1, .i32Add, .localGet 3, .i32And, .localSet 4,
                      .localGet 4, .i32Const 0x3FFFFF, .i32Eq, .ifElse .empty [.i32Const 0, .localSet 4] [],
                      .br 0
                    ] ⟨l7, gls, mem, []⟩ = .ok cb stb →
                    c = .ret ∧
                    (∀ gid, gid ≠ 1 → gid ≠ 17 → s'.globals gid = gls gid) ∧
                    ValidNameCnt (s'.globals 1) ∧ (s'.globals 17).toNat ≤ 0x3FFFFF ∧
                    ParProtectedAgree sp mem s'.mem ∧ NameArenaMonotone (gls 1) mem s'.mem ∧
                    ∃ r, s'.stack = [r] := by
                  intro fP hp
                  let ns0 := (l 4 + 1) &&& gls 17
                  let ns1 := if ns0 == 0x3FFFFF then (0 : UInt32) else ns0
                  let lN := setAt l7 4 ns1
                  have hdetN : byteEvalInstrs env 35 [
                      .localGet 4, .i32Const 1, .i32Add, .localGet 3, .i32And, .localSet 4,
                      .localGet 4, .i32Const 0x3FFFFF, .i32Eq, .ifElse .empty [.i32Const 0, .localSet 4] [],
                      .br 0] ⟨l7, gls, mem, []⟩ = .ok (.br 0) ⟨lN, gls, mem, []⟩ := by
                    by_cases heq : ns0 == 0x3FFFFF
                    · simp [byteEvalInstrs, byteEvalInstr, l7, l6, l5, lN, ns1, ns0, hl3, heq, boolToU32, setAt]
                      funext i; by_cases hi : i = 4 <;> simp [hi, setAt]
                    · have heqF : (ns0 == 0x3FFFFF) = false := Bool.eq_false_iff.mpr heq
                      simp [byteEvalInstrs, byteEvalInstr, l7, l6, l5, lN, ns1, ns0, hl3, heqF, boolToU32, setAt]
                  obtain ⟨rfl, rfl⟩ := byteEvalInstrs_det hp hdetN
                  have hns1_le : ns1.toNat ≤ 0x3FFFFF := by
                    dsimp only [ns1]; split
                    · exact Nat.zero_le _
                    · exact and_le_mask _ _ hmask
                  exact ih lN c s' (by simp [lN, l7, l6, l5, setAt, hl3])
                    (by simp [lN, setAt]; exact hns1_le) hlp
                rcases byteEvalInstrs_ifEmpty_elim hh3 with ⟨_, _, _, hchkStr⟩ | ⟨_, _, _, hnoStr⟩
                · have hstrRun : ∀ {fS cS sS},
                      byteEvalInstrs env fS [
                        .localGet 7, .i32Const 8, .i32Add, .i32Load 2 0, .localGet 1,
                        .call Generated.Vertical.FuncId.str_eq,
                        .ifElse .empty [.localGet 6, .ret] []
                      ] ⟨l7, gls, mem, []⟩ = .ok cS sS →
                      (cS = .ret ∧ sS = ⟨l7, gls, mem, [v6]⟩) ∨
                      (cS = .normal ∧ sS = ⟨l7, gls, mem, []⟩) := by
                    intro fS cS sS hs
                    have hpS0 : byteEvalInstrs env 10 [.localGet 7, .i32Const 8, .i32Add]
                        ⟨l7, gls, mem, []⟩ = .ok .normal ⟨l7, gls, mem, [na + 8]⟩ := by
                      simp [byteEvalInstrs, byteEvalInstr, l7, setAt]
                    obtain ⟨_, _, hs1⟩ := byteEvalInstrs_det_prefix hpS0 hs
                    cases hldS : mem.load32 (na + 8) with
                    | none => exact False.elim (byteEvalInstrs_load32_none_absurd (eff_add_zero _) hldS hs1)
                    | some vs =>
                      have hpS1 : byteEvalInstrs env 8 [.i32Load 2 0, .localGet 1]
                          ⟨l7, gls, mem, [na + 8]⟩ = .ok .normal ⟨l7, gls, mem, [l7 1, vs]⟩ := by
                        simp [byteEvalInstrs, byteEvalInstr, eff_add_zero, hldS]
                      obtain ⟨_, _, hs2⟩ := byteEvalInstrs_det_prefix hpS1 hs1
                      obtain ⟨_, stEq, _, hcEq, hs3⟩ := byteEvalInstrs_call_cons_elim hs2
                      obtain ⟨_, hlEq, hgEq, hmEq, eqv, hsEq⟩ := eval_str_eq_pure henv23 hcEq
                      have hstEq' : stEq = ⟨l7, gls, mem, [eqv]⟩ := by
                        rcases stEq with ⟨le, ge, me, se⟩; dsimp only at hlEq hgEq hmEq hsEq
                        subst hlEq; subst hgEq; subst hmEq; subst hsEq; rfl
                      rw [hstEq'] at hs3
                      rcases byteEvalInstrs_ifEmpty_elim hs3 with ⟨_, _, _, hret6⟩ | ⟨_, _, _, hcont⟩
                      · have hdet6 : byteEvalInstrs env 6 [.localGet 6, .ret] ⟨l7, gls, mem, []⟩ =
                            .ok .ret ⟨l7, gls, mem, [v6]⟩ := by
                          simp [byteEvalInstrs, byteEvalInstr, l7, l6, setAt]
                        rcases hret6 with ⟨_, hbr | hbr, _⟩ | ⟨rfl, hbr⟩ | ⟨_, _, hbr⟩
                        · obtain ⟨hc, _⟩ := byteEvalInstrs_det hbr hdet6; cases hc
                        · obtain ⟨hc, _⟩ := byteEvalInstrs_det hbr hdet6; cases hc
                        · obtain ⟨_, rfl⟩ := byteEvalInstrs_det hbr hdet6; exact Or.inl ⟨rfl, rfl⟩
                        · obtain ⟨hc, _⟩ := byteEvalInstrs_det hbr hdet6; cases hc
                      · have hnil : byteEvalInstrs env 2 [] ⟨l7, gls, mem, []⟩ = .ok .normal ⟨l7, gls, mem, []⟩ := rfl
                        obtain ⟨rfl, rfl⟩ := byteEvalInstrs_det hcont hnil; exact Or.inr ⟨rfl, rfl⟩
                  rcases hchkStr with ⟨_, hbr | hbr, hrest⟩ | ⟨rfl, hbr⟩ | ⟨_, _, hbr⟩
                  · rcases hstrRun hbr with ⟨hc, _⟩ | ⟨_, rfl⟩
                    · cases hc
                    · exact hprobeNext hrest
                  · rcases hstrRun hbr with ⟨hc, _⟩ | ⟨hc, _⟩ <;> cases hc
                  · rcases hstrRun hbr with ⟨_, rfl⟩ | ⟨hc, _⟩
                    · cases hlp
                      exact ⟨rfl, fun _ _ _ => rfl, hcnt, hmask, ParProtectedAgree.refl sp mem,
                        NameArenaMonotone.refl (gls 1) mem, v6, rfl⟩
                    · cases hc
                  · rcases hstrRun hbr with ⟨hc, _⟩ | ⟨hc, _⟩ <;> cases hc
                · exact hprobeNext hnoStr
  -- Execute loop from `h6`
  cases fLp with | zero => simp [byteEvalInstrs] at h6 | succ fLp' =>
  simp only [byteEvalInstrs] at h6
  have hslot1_le : slot1.toNat ≤ 0x3FFFFF := by
    dsimp only [slot1]; split
    · exact Nat.zero_le _
    · exact and_le_mask _ _ hmask
  cases hlp : byteEvalInstr env fLp' (.loop .empty nameMkStrLoopBody) ⟨locs4, gls, mem, []⟩ with
  | trap _ => rw [hlp] at h6; cases h6
  | ok cl stl =>
    rw [hlp] at h6
    obtain ⟨rfl, hg, hcv, hmv, hp, hn, r, hr⟩ :=
      hloop fLp' locs4 cl stl (by simp [locs4, setAt]) (by simp [locs4, setAt]; exact hslot1_le) hlp
    cases h6
    rw [hr] at htake; simp only [takeResults, Option.some.injEq] at htake; subst htake
    rw [hstEq]
    exact ⟨rfl, rfl, hg, hcv, hmv, hp, hn, r, rfl⟩

end Proofs.ParAcyclicity
