import Proofs.ParAcyclicity.StrEqSound

/-!
  `Proofs.ParAcyclicity.NatStrProbe` — **P0 Closure: Parametric `Name HT` Probe Equality
  (`name_ht_probe_sound`) & Concrete `"Nat"` / `"String"` Instantiations on `allKernelEnv`**.

  Proves that whenever `NameHtChainHits mem (gls 17) parent (strBytesAt mem strOff) targetId`
  holds at the initial probe slot (no empty slot precedes `targetId` on its linear-probe chain,
  and `targetId` is the unique NameId matching `(1, parent, bytes)`), real `$name_mk_str`
  (`spec_26`) bytecode over `ByteMem` returns the exact `targetId` with `st'.mem = mem`,
  `st'.globals = gls`, and `NameStrMatches mem targetId parent (strBytesAt mem strOff)`.
  Instantiated concretely for `"Nat"` and `"String"` on `Generated.All.allKernelEnv`.
-/

namespace Proofs.ParAcyclicity

open Wasm Kernel Generated Generated.Deep Generated.All Proofs.LevelOrder

/-- Initial probe slot predicate: `slot1` is the masked hash slot computed by `$name_mk_str`
    for `(parent, strOff)` in `env`, `mem`, `gls`. -/
def NameHtInitSlot (env : ModuleEnv) (gls : Nat → UInt32) (mem : ByteMem)
    (parent strOff slot1 : UInt32) : Prop :=
  ∀ f1 f2 f3 h1v shv h2v l1 l2 l3,
    byteEvalInstr env f1 (.call Generated.Vertical.FuncId.hash_mix) ⟨l1, gls, mem, [parent, 1]⟩ =
      .ok .normal ⟨l1, gls, mem, [h1v]⟩ →
    byteEvalInstr env f2 (.call Generated.Vertical.FuncId.str_hash) ⟨l2, gls, mem, [strOff, h1v]⟩ =
      .ok .normal ⟨l2, gls, mem, [shv, h1v]⟩ →
    byteEvalInstr env f3 (.call Generated.Vertical.FuncId.hash_mix) ⟨l3, gls, mem, [shv, h1v]⟩ =
      .ok .normal ⟨l3, gls, mem, [h2v]⟩ →
    let s0 := h2v &&& gls 17
    slot1 = (if s0 == 0x3FFFFF then 0 else s0)

private theorem nameHtChainHits_step {m : ByteMem} {mask parent targetId slot : UInt32} {bytes : List UInt8}
    (hchain : NameHtChainHits m mask parent bytes targetId slot)
    (hnotMatch : ¬ NameStrMatches m (m.read32 ((0x04000000 : UInt32) + (slot <<< 2))) parent bytes) :
    NameHtChainHits m mask parent bytes targetId (nameHtNextSlot slot mask) := by
  obtain ⟨huniq, k, hk⟩ := hchain
  cases k with
  | zero =>
    have h0 := (hk 0 (Nat.le_refl 0)).2 rfl
    exact absurd h0.2 hnotMatch
  | succ k' =>
    refine ⟨huniq, k', fun j hj => ?_⟩
    have hrep : Nat.repeat (fun x => nameHtNextSlot x mask) j (nameHtNextSlot slot mask) =
        Nat.repeat (fun x => nameHtNextSlot x mask) (j + 1) slot := by
      induction j with
      | zero => rfl
      | succ n ih => exact congrArg (fun x => nameHtNextSlot x mask) (ih (by omega))
    rw [hrep]
    have h1 := hk (j + 1) (by omega)
    exact ⟨h1.1, fun hjk => h1.2 (by omega)⟩

/-- **General Parametric `Name HT` Probe Soundness (`name_ht_probe_sound`)**:
    For ANY `(parent, strOff)` whose initial probe slot `slot1` satisfies
    `NameHtChainHits mem (gls 17) parent (strBytesAt mem strOff) targetId slot1`,
    real `$name_mk_str` (`spec_26`) bytecode over `ByteMem` hits and returns the exact
    interned `targetId` with `st'.mem = mem`, `st'.globals = gls`, and
    `NameStrMatches mem targetId parent (strBytesAt mem strOff)`! -/
theorem name_ht_probe_sound {env : ModuleEnv}
    (henv20 : env Generated.Vertical.FuncId.hash_mix = some spec_20)
    (henv22 : env Generated.Vertical.FuncId.str_hash = some spec_22)
    (henv23 : env Generated.Vertical.FuncId.str_eq = some spec_23)
    (henv26 : env Generated.Vertical.FuncId.name_mk_str = some spec_26)
    {fuel : Nat} {locs gls : Nat → UInt32} {mem : ByteMem}
    {parent strOff targetId : UInt32} {rest : List UInt32} {ctrl : Control} {st' : ByteState}
    (hmask : (gls 17).toNat ≤ 0x3FFFFF)
    (hstrBounds : ∀ nid : UInt32, nid ≠ 0 →
      let na := (0x02000000 : UInt32) + (nid <<< 4)
      let so := mem.read32 (na + 8)
      so.toNat + 4 + (mem.read32 so).toNat < 2 ^ 32)
    (hchainInit : ∀ slot1 : UInt32, NameHtInitSlot env gls mem parent strOff slot1 →
      NameHtChainHits mem (gls 17) parent (strBytesAt mem strOff) targetId slot1)
    (hcall : byteEvalInstr env fuel (.call Generated.Vertical.FuncId.name_mk_str)
      ⟨locs, gls, mem, strOff :: parent :: rest⟩ = .ok ctrl st') :
    ctrl = .normal ∧ st'.locals = locs ∧ st'.globals = gls ∧ st'.mem = mem ∧
    st'.stack = targetId :: rest ∧ NameStrMatches mem targetId parent (strBytesAt mem strOff) := by
  obtain ⟨rfl, _, _, _, _, _, _, resSt, rv, _, henv, hdec, hpop, _, hev, htake, hstEq⟩ :=
    byteEvalInstr_call_elim hcall
  rw [henv26] at henv; cases henv
  rw [decode_name_mk_str] at hdec; cases hdec
  dsimp only [spec_26] at hpop htake
  simp only [popArgs, List.nil_append, Option.some.injEq, Prod.mk.injEq] at hpop
  obtain ⟨hargs, rfl⟩ := hpop; subst hargs
  have hpre0 : byteEvalInstrs env 8 [.i32Const 1, .localGet 0]
      ⟨initLocals [parent, strOff], gls, mem, []⟩ =
      .ok .normal ⟨initLocals [parent, strOff], gls, mem, [parent, 1]⟩ := rfl
  obtain ⟨_, _, h1⟩ := byteEvalInstrs_det_prefix hpre0 hev
  obtain ⟨fH1, stH1, _, hcH1, h2⟩ := byteEvalInstrs_call_cons_elim h1
  obtain ⟨_, hlH1, hgH1, hmH1, h1v, hsH1⟩ := eval_hash_mix_pure henv20 hcH1
  have hcH1' : byteEvalInstr env fH1 (.call Generated.Vertical.FuncId.hash_mix)
      ⟨initLocals [parent, strOff], gls, mem, [parent, 1]⟩ =
      .ok .normal ⟨initLocals [parent, strOff], gls, mem, [h1v]⟩ := by
    rcases stH1 with ⟨l, g, m, s⟩; dsimp only at hlH1 hgH1 hmH1 hsH1
    subst hlH1; subst hgH1; subst hmH1; subst hsH1; exact hcH1
  let locs2 := setAt (initLocals [parent, strOff]) 2 h1v
  have hpre1 : byteEvalInstrs env 12 [.localSet 2, .localGet 2, .localGet 1] stH1 =
      .ok .normal ⟨locs2, gls, mem, [strOff, h1v]⟩ := by
    rcases stH1 with ⟨l, g, m, s⟩; dsimp only at hlH1 hgH1 hmH1 hsH1
    subst hlH1; subst hgH1; subst hmH1; subst hsH1
    simp [byteEvalInstrs, byteEvalInstr, locs2, setAt, initLocals, List.getD]
  obtain ⟨_, _, h3⟩ := byteEvalInstrs_det_prefix hpre1 h2
  obtain ⟨fSH, stSH, _, hcSH, h4⟩ := byteEvalInstrs_call_cons_elim h3
  obtain ⟨_, hlSH, hgSH, hmSH, shv, hsSH⟩ := eval_str_hash_pure henv22 hcSH
  have hstSH : stSH = ⟨locs2, gls, mem, [shv, h1v]⟩ := by
    rcases stSH with ⟨l, g, m, s⟩; dsimp only at hlSH hgSH hmSH hsSH
    subst hlSH; subst hgSH; subst hmSH; subst hsSH; rfl
  rw [hstSH] at hcSH h4
  obtain ⟨fH2, stH2, _, hcH2, h5⟩ := byteEvalInstrs_call_cons_elim h4
  obtain ⟨_, hlH2, hgH2, hmH2, h2v, hsH2⟩ := eval_hash_mix_pure henv20 hcH2
  have hstH2 : stH2 = ⟨locs2, gls, mem, [h2v]⟩ := by
    rcases stH2 with ⟨l, g, m, s⟩; dsimp only at hlH2 hgH2 hmH2 hsH2
    subst hlH2; subst hgH2; subst hmH2; subst hsH2; rfl
  rw [hstH2] at hcH2
  let slot0 := h2v &&& gls 17
  let slot1 := if slot0 == 0x3FFFFF then (0 : UInt32) else slot0
  have hinitSlot : NameHtInitSlot env gls mem parent strOff slot1 := by
    intro f1 f2 f3 h1v' shv' h2v' l1 l2 l3 hc1 hc2 hc3
    have hdet1 : h1v' = h1v := by
      have h1a := byteEvalInstr_call_elim hc1; have h1b := byteEvalInstr_call_elim hcH1'
      obtain ⟨_, _, _, _, _, _, _, res1, rv1, _, he1, hd1, hp1, _, hev1, ht1, hs1⟩ := h1a
      obtain ⟨_, _, _, _, _, _, _, res2, rv2, _, he2, hd2, hp2, _, hev2, ht2, hs2⟩ := h1b
      rw [he2] at he1; cases he1; rw [hd2] at hd1; cases hd1; rw [hp2] at hp1; cases hp1
      obtain ⟨_, rfl⟩ := byteEvalInstrs_det hev1 hev2
      rw [ht2] at ht1; cases ht1
      have hstk1 := congrArg ByteState.stack hs1; have hstk2 := congrArg ByteState.stack hs2
      dsimp only at hstk1 hstk2; rw [← hstk2] at hstk1; simp at hstk1; exact hstk1
    subst hdet1
    have hdet2 : shv' = shv := by
      have h2a := byteEvalInstr_call_elim hc2; have h2b := byteEvalInstr_call_elim hcSH
      obtain ⟨_, _, _, _, _, _, _, res1, rv1, _, he1, hd1, hp1, _, hev1, ht1, hs1⟩ := h2a
      obtain ⟨_, _, _, _, _, _, _, res2, rv2, _, he2, hd2, hp2, _, hev2, ht2, hs2⟩ := h2b
      rw [he2] at he1; cases he1; rw [hd2] at hd1; cases hd1; rw [hp2] at hp1; cases hp1
      obtain ⟨_, rfl⟩ := byteEvalInstrs_det hev1 hev2
      rw [ht2] at ht1; cases ht1
      have hstk1 := congrArg ByteState.stack hs1; have hstk2 := congrArg ByteState.stack hs2
      dsimp only at hstk1 hstk2; rw [← hstk2] at hstk1; simp at hstk1; exact hstk1
    subst hdet2
    have hdet3 : h2v' = h2v := by
      have h3a := byteEvalInstr_call_elim hc3; have h3b := byteEvalInstr_call_elim hcH2
      obtain ⟨_, _, _, _, _, _, _, res1, rv1, _, he1, hd1, hp1, _, hev1, ht1, hs1⟩ := h3a
      obtain ⟨_, _, _, _, _, _, _, res2, rv2, _, he2, hd2, hp2, _, hev2, ht2, hs2⟩ := h3b
      rw [he2] at he1; cases he1; rw [hd2] at hd1; cases hd1; rw [hp2] at hp1; cases hp1
      obtain ⟨_, rfl⟩ := byteEvalInstrs_det hev1 hev2
      rw [ht2] at ht1; cases ht1
      have hstk1 := congrArg ByteState.stack hs1; have hstk2 := congrArg ByteState.stack hs2
      dsimp only at hstk1 hstk2; rw [← hstk2] at hstk1; simp at hstk1; exact hstk1
    subst hdet3
    rfl
  have hchain0 := hchainInit slot1 hinitSlot
  let locs4 := setAt (setAt (setAt locs2 2 h2v) 3 (gls 17)) 4 slot1
  have hpre2 : byteEvalInstrs env 35 [
      .localSet 2, .globalGet 17, .localSet 3, .localGet 2, .localGet 3, .i32And, .localSet 4,
      .localGet 4, .i32Const 0x3FFFFF, .i32Eq, .ifElse .empty [.i32Const 0, .localSet 4] []] stH2 =
      .ok .normal ⟨locs4, gls, mem, []⟩ := by
    rw [hstH2]
    by_cases heq : slot0 == 0x3FFFFF
    · simp [byteEvalInstrs, byteEvalInstr, locs4, slot1, slot0, heq, boolToU32, setAt]
      funext i; by_cases hi : i = 4 <;> simp [hi, setAt]
    · have heqF : (slot0 == 0x3FFFFF) = false := Bool.eq_false_iff.mpr heq
      simp [byteEvalInstrs, byteEvalInstr, locs4, slot1, slot0, heqF, boolToU32, setAt]
  obtain ⟨fLp, _, h6⟩ := byteEvalInstrs_det_prefix hpre2 h5
  have hloop : ∀ f (l : Nat → UInt32) (c : Control) (s' : ByteState),
      l 0 = parent → l 1 = strOff → l 3 = gls 17 → (l 4).toNat ≤ 0x3FFFFF →
      NameHtChainHits mem (gls 17) parent (strBytesAt mem strOff) targetId (l 4) →
      byteEvalInstr env f (.loop .empty nameMkStrLoopBody) ⟨l, gls, mem, []⟩ = .ok c s' →
      c = .ret ∧ s'.globals = gls ∧ s'.mem = mem ∧ s'.stack = [targetId] ∧
      NameStrMatches mem targetId parent (strBytesAt mem strOff) := by
    intro f; induction f with
    | zero => intro _ _ _ _ _ _ _ _ h; simp [byteEvalInstr] at h
    | succ f' ih =>
      intro l c s' hl0 hl1 hl3 hl4 hch hlp
      simp only [byteEvalInstr] at hlp
      cases hb : byteEvalInstrs env f' nameMkStrLoopBody ⟨l, gls, mem, []⟩ with
      | trap _ => rw [hb] at hlp; cases hlp
      | ok cb stb =>
        rw [hb] at hlp
        let htAddr := (0x04000000 : UInt32) + (l 4 <<< (2 &&& 31))
        let l5 := setAt l 5 htAddr
        have hpreL0 : byteEvalInstrs env 18 [
            .i32Const 0x04000000, .localGet 4, .i32Const 2, .i32Shl, .i32Add, .localSet 5, .localGet 5]
            ⟨l, gls, mem, []⟩ = .ok .normal ⟨l5, gls, mem, [htAddr]⟩ := by
          simp [byteEvalInstrs, byteEvalInstr, l5, htAddr, setAt]
        obtain ⟨_, _, hb1⟩ := byteEvalInstrs_det_prefix hpreL0 hb
        cases hld6 : mem.load32 htAddr with
        | none => exact False.elim (byteEvalInstrs_load32_none_absurd (eff_add_zero htAddr) hld6 hb1)
        | some v6 =>
          have hv6Eq : v6 = mem.read32 htAddr := load32_some_eq hld6
          let l6 := setAt l5 6 v6
          have hpreL1 : byteEvalInstrs env 12 [.i32Load 2 0, .localSet 6, .localGet 6, .i32Eqz]
              ⟨l5, gls, mem, [htAddr]⟩ = .ok .normal ⟨l6, gls, mem, [boolToU32 (v6 == 0)]⟩ := by
            simp [byteEvalInstrs, byteEvalInstr, eff_add_zero, hld6, l6, setAt]
          obtain ⟨_, _, hb2⟩ := byteEvalInstrs_det_prefix hpreL1 hb1
          have h2m : (2 &&& 31 : UInt32) = 2 := by decide
          rcases byteEvalInstrs_ifEmpty_elim hb2 with ⟨hv6z, _, _, _⟩ | ⟨hv6nz, _, _, hhit⟩
          · exfalso
            have hz : v6 = 0 := by
              cases h0 : (v6 == 0) with | true => exact eq_of_beq h0 | false => simp [h0, boolToU32] at hv6z
            obtain ⟨_, k, hk⟩ := hch
            have hne0 := (hk 0 (Nat.zero_le k)).1
            dsimp only [Nat.repeat] at hne0
            exact hne0 (by rw [← h2m]; exact hv6Eq.symm.trans hz)
          · have hv6Ne0 : v6 ≠ 0 := fun h => by subst h; simp [boolToU32] at hv6nz
            let na := (0x02000000 : UInt32) + (v6 <<< (4 &&& 31))
            let l7 := setAt l6 7 na
            have hpreH0 : byteEvalInstrs env 18 [
                .i32Const 0x02000000, .localGet 6, .i32Const 4, .i32Shl, .i32Add, .localSet 7, .localGet 7]
                ⟨l6, gls, mem, []⟩ = .ok .normal ⟨l7, gls, mem, [na]⟩ := by
              simp [byteEvalInstrs, byteEvalInstr, l7, l6, na, setAt]
            obtain ⟨_, _, hh1⟩ := byteEvalInstrs_det_prefix hpreH0 hhit
            cases hldT : mem.load32 na with
            | none => exact False.elim (byteEvalInstrs_load32_none_absurd (eff_add_zero na) hldT hh1)
            | some vt =>
              have hvtEq : vt = mem.read32 na := load32_some_eq hldT
              have hpreH1 : byteEvalInstrs env 18 [
                  .i32Load 2 0, .i32Const 1, .i32Eq, .localGet 7, .i32Const 4, .i32Add]
                  ⟨l7, gls, mem, [na]⟩ = .ok .normal ⟨l7, gls, mem, [na + 4, boolToU32 (vt == 1)]⟩ := by
                simp [byteEvalInstrs, byteEvalInstr, eff_add_zero, hldT, l7, setAt]
              obtain ⟨_, _, hh2⟩ := byteEvalInstrs_det_prefix hpreH1 hh1
              cases hldP : mem.load32 (na + 4) with
              | none => exact False.elim (byteEvalInstrs_load32_none_absurd (eff_add_zero _) hldP hh2)
              | some vp =>
                have hvpEq : vp = mem.read32 (na + 4) := load32_some_eq hldP
                have hpreH2 : byteEvalInstrs env 12 [.i32Load 2 0, .localGet 0, .i32Eq, .i32And]
                    ⟨l7, gls, mem, [na + 4, boolToU32 (vt == 1)]⟩ =
                    .ok .normal ⟨l7, gls, mem, [boolToU32 (vt == 1) &&& boolToU32 (vp == parent)]⟩ := by
                  simp [byteEvalInstrs, byteEvalInstr, eff_add_zero, hldP, l7, l6, l5, setAt, hl0]
                obtain ⟨_, _, hh3⟩ := byteEvalInstrs_det_prefix hpreH2 hh2
                have h4m : (4 &&& 31 : UInt32) = 4 := by decide
                have hprobeNext : ∀ {fP},
                    ¬ NameStrMatches mem v6 parent (strBytesAt mem strOff) →
                    byteEvalInstrs env fP [
                      .localGet 4, .i32Const 1, .i32Add, .localGet 3, .i32And, .localSet 4,
                      .localGet 4, .i32Const 0x3FFFFF, .i32Eq, .ifElse .empty [.i32Const 0, .localSet 4] [],
                      .br 0] ⟨l7, gls, mem, []⟩ = .ok cb stb →
                    c = .ret ∧ s'.globals = gls ∧ s'.mem = mem ∧ s'.stack = [targetId] ∧
                    NameStrMatches mem targetId parent (strBytesAt mem strOff) := by
                  intro fP hnotM hp
                  let ns1 := nameHtNextSlot (l 4) (gls 17)
                  let lN := setAt l7 4 ns1
                  have hdetN : byteEvalInstrs env 35 [
                      .localGet 4, .i32Const 1, .i32Add, .localGet 3, .i32And, .localSet 4,
                      .localGet 4, .i32Const 0x3FFFFF, .i32Eq, .ifElse .empty [.i32Const 0, .localSet 4] [],
                      .br 0] ⟨l7, gls, mem, []⟩ = .ok (.br 0) ⟨lN, gls, mem, []⟩ := by
                    by_cases heq : ((l 4 + 1) &&& gls 17) == 0x3FFFFF
                    · simp [byteEvalInstrs, byteEvalInstr, l7, l6, l5, lN, ns1, nameHtNextSlot, hl3, heq, boolToU32, setAt]
                      funext i; by_cases hi : i = 4 <;> simp [hi, setAt]
                    · have heqF : (((l 4 + 1) &&& gls 17) == 0x3FFFFF) = false := Bool.eq_false_iff.mpr heq
                      simp [byteEvalInstrs, byteEvalInstr, l7, l6, l5, lN, ns1, nameHtNextSlot, hl3, heqF, boolToU32, setAt]
                  obtain ⟨rfl, rfl⟩ := byteEvalInstrs_det hp hdetN
                  have hns1_le : ns1.toNat ≤ 0x3FFFFF := by
                    dsimp only [ns1, nameHtNextSlot]; split
                    · exact Nat.zero_le _
                    · exact and_le_mask _ _ hmask
                  have hchN : NameHtChainHits mem (gls 17) parent (strBytesAt mem strOff) targetId ns1 :=
                    nameHtChainHits_step hch (by rw [← h2m, ← hv6Eq]; exact hnotM)
                  exact ih lN c s' (by simp [lN, l7, l6, l5, setAt, hl0]) (by simp [lN, l7, l6, l5, setAt, hl1])
                    (by simp [lN, l7, l6, l5, setAt, hl3]) (by simp [lN, setAt]; exact hns1_le)
                    (by simp [lN, setAt]; exact hchN) hlp
                rcases byteEvalInstrs_ifEmpty_elim hh3 with ⟨htp, _, _, hchkStr⟩ | ⟨hnotTp, _, _, hnoStr⟩
                · have hvt1 : vt = 1 ∧ vp = parent := by
                    cases h1 : (vt == 1) with
                    | false => simp [h1, boolToU32] at htp
                    | true =>
                      cases h2 : (vp == parent) with
                      | false => simp [h1, h2, boolToU32] at htp
                      | true => exact ⟨eq_of_beq h1, eq_of_beq h2⟩
                  have hstrRun : ∀ {fS cS sS},
                      byteEvalInstrs env fS [
                        .localGet 7, .i32Const 8, .i32Add, .i32Load 2 0, .localGet 1,
                        .call Generated.Vertical.FuncId.str_eq,
                        .ifElse .empty [.localGet 6, .ret] []] ⟨l7, gls, mem, []⟩ = .ok cS sS →
                      (cS = .ret ∧ sS = ⟨l7, gls, mem, [v6]⟩ ∧ NameStrMatches mem v6 parent (strBytesAt mem strOff)) ∨
                      (cS = .normal ∧ sS = ⟨l7, gls, mem, []⟩ ∧ ¬ NameStrMatches mem v6 parent (strBytesAt mem strOff)) := by
                    intro fS cS sS hs
                    have hpS0 : byteEvalInstrs env 10 [.localGet 7, .i32Const 8, .i32Add]
                        ⟨l7, gls, mem, []⟩ = .ok .normal ⟨l7, gls, mem, [na + 8]⟩ := by
                      simp [byteEvalInstrs, byteEvalInstr, l7, setAt]
                    obtain ⟨_, _, hs1⟩ := byteEvalInstrs_det_prefix hpS0 hs
                    cases hldS : mem.load32 (na + 8) with
                    | none => exact False.elim (byteEvalInstrs_load32_none_absurd (eff_add_zero _) hldS hs1)
                    | some vs =>
                      have hvsEq : vs = mem.read32 (na + 8) := load32_some_eq hldS
                      have hpS1 : byteEvalInstrs env 8 [.i32Load 2 0, .localGet 1]
                          ⟨l7, gls, mem, [na + 8]⟩ = .ok .normal ⟨l7, gls, mem, [strOff, vs]⟩ := by
                        simp [byteEvalInstrs, byteEvalInstr, eff_add_zero, hldS, l7, l6, l5, setAt, hl1]
                      obtain ⟨_, _, hs2⟩ := byteEvalInstrs_det_prefix hpS1 hs1
                      obtain ⟨_, stEq, _, hcEq, hs3⟩ := byteEvalInstrs_call_cons_elim hs2
                      have hvsNw : vs.toNat + 4 + (mem.read32 vs).toNat < 2 ^ 32 := by
                        rw [hvsEq]; simpa [na, h4m] using hstrBounds v6 hv6Ne0
                      obtain ⟨_, hlEq, hgEq, hmEq, eqv, hsEq, hstrIff⟩ := eval_str_eq_iff henv23 hvsNw hcEq
                      have hstEq' : stEq = ⟨l7, gls, mem, [eqv]⟩ := by
                        rcases stEq with ⟨le, ge, me, se⟩; dsimp only at hlEq hgEq hmEq hsEq
                        subst hlEq; subst hgEq; subst hmEq; subst hsEq; rfl
                      rw [hstEq'] at hs3
                      have hnaEq : (0x02000000 : UInt32) + (v6 <<< 4) = na := by simp [na, h4m]
                      rcases byteEvalInstrs_ifEmpty_elim hs3 with ⟨heqvNe, _, _, hret6⟩ | ⟨heqvZ, _, _, hcont⟩
                      · have hdet6 : byteEvalInstrs env 6 [.localGet 6, .ret] ⟨l7, gls, mem, []⟩ =
                            .ok .ret ⟨l7, gls, mem, [v6]⟩ := by
                          simp [byteEvalInstrs, byteEvalInstr, l7, l6, setAt]
                        have hnm : NameStrMatches mem v6 parent (strBytesAt mem strOff) := by
                          unfold NameStrMatches; dsimp only; rw [hnaEq, ← hvtEq, ← hvpEq, ← hvsEq]
                          exact ⟨hvt1.1, hvt1.2, hstrIff.mp heqvNe⟩
                        rcases hret6 with ⟨_, hbr | hbr, _⟩ | ⟨rfl, hbr⟩ | ⟨_, _, hbr⟩
                        · obtain ⟨hc, _⟩ := byteEvalInstrs_det hbr hdet6; cases hc
                        · obtain ⟨hc, _⟩ := byteEvalInstrs_det hbr hdet6; cases hc
                        · obtain ⟨_, rfl⟩ := byteEvalInstrs_det hbr hdet6; exact Or.inl ⟨rfl, rfl, hnm⟩
                        · obtain ⟨hc, _⟩ := byteEvalInstrs_det hbr hdet6; cases hc
                      · have hnotNm : ¬ NameStrMatches mem v6 parent (strBytesAt mem strOff) := by
                          intro hnm; unfold NameStrMatches at hnm; dsimp only at hnm
                          rw [hnaEq, ← hvsEq] at hnm
                          exact absurd (hstrIff.mpr hnm.2.2) (by rw [heqvZ]; exact fun h => h rfl)
                        have hnil : byteEvalInstrs env 2 [] ⟨l7, gls, mem, []⟩ = .ok .normal ⟨l7, gls, mem, []⟩ := rfl
                        obtain ⟨rfl, rfl⟩ := byteEvalInstrs_det hcont hnil; exact Or.inr ⟨rfl, rfl, hnotNm⟩
                  rcases hchkStr with ⟨_, hbr | hbr, hrest⟩ | ⟨rfl, hbr⟩ | ⟨_, _, hbr⟩
                  · rcases hstrRun hbr with ⟨hc, _⟩ | ⟨_, rfl, hnotNm⟩
                    · cases hc
                    · exact hprobeNext hnotNm hrest
                  · rcases hstrRun hbr with ⟨hc, _⟩ | ⟨hc, _⟩ <;> cases hc
                  · rcases hstrRun hbr with ⟨_, rfl, hnm⟩ | ⟨hc, _⟩
                    · cases hlp
                      have hv6Tgt : v6 = targetId := hch.1 v6 hv6Ne0 hnm
                      rw [hv6Tgt] at hnm ⊢; exact ⟨rfl, rfl, rfl, rfl, hnm⟩
                    · cases hc
                  · rcases hstrRun hbr with ⟨hc, _⟩ | ⟨hc, _⟩ <;> cases hc
                · have hnotNm : ¬ NameStrMatches mem v6 parent (strBytesAt mem strOff) := by
                    intro hnm; unfold NameStrMatches at hnm; dsimp only at hnm
                    have hnaEq : (0x02000000 : UInt32) + (v6 <<< 4) = na := by simp [na, h4m]
                    rw [hnaEq, ← hvtEq, ← hvpEq] at hnm
                    simp [hnm.1, hnm.2.1, boolToU32] at hnotTp
                  exact hprobeNext hnotNm hnoStr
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
    obtain ⟨rfl, hg, hm, hstk, hnm⟩ :=
      hloop fLp' locs4 cl stl (by simp [locs4, locs2, setAt, initLocals, List.getD])
        (by simp [locs4, locs2, setAt, initLocals, List.getD]) (by simp [locs4, setAt])
        (by simp [locs4, setAt]; exact hslot1_le) (by simp [locs4, setAt]; exact hchain0) hlp
    cases h6
    rw [hstk] at htake; simp only [takeResults, Option.some.injEq] at htake; subst htake
    rw [hstEq, hg, hm]
    exact ⟨rfl, rfl, rfl, rfl, rfl, hnm⟩

set_option maxRecDepth 8192 in
/-- **P0 Closure (`"Nat"` Interned-Name Probe Equality on `allKernelEnv`)**:
    Probing `"Nat"` (`parent = 0`, `strOff` holding `natUtf8Bytes = u32x2Bytes 0x0074614E 0 3`)
    via real `spec_26` (`$name_mk_str`) bytecode returns the exact interned `targetId` whose
    Name Arena denotation equals `Name.str .anonymous "Nat"`. -/
theorem name_ht_probe_nat_allKernel
    {fuel : Nat} {locs gls : Nat → UInt32} {mem : ByteMem}
    {strOff targetId : UInt32} {rest : List UInt32} {ctrl : Control} {st' : ByteState}
    (hmask : (gls 17).toNat ≤ 0x3FFFFF)
    (hstrNat : strBytesAt mem strOff = natUtf8Bytes)
    (hstrBounds : ∀ nid : UInt32, nid ≠ 0 →
      let na := (0x02000000 : UInt32) + (nid <<< 4)
      let so := mem.read32 (na + 8)
      so.toNat + 4 + (mem.read32 so).toNat < 2 ^ 32)
    (hchainInit : ∀ slot1 : UInt32, NameHtInitSlot Generated.All.allKernelEnv gls mem 0 strOff slot1 →
      NameHtChainHits mem (gls 17) 0 natUtf8Bytes targetId slot1)
    (hcall : byteEvalInstr Generated.All.allKernelEnv fuel (.call Generated.Vertical.FuncId.name_mk_str)
      ⟨locs, gls, mem, strOff :: 0 :: rest⟩ = .ok ctrl st') :
    ctrl = .normal ∧ st'.locals = locs ∧ st'.globals = gls ∧ st'.mem = mem ∧
    st'.stack = targetId :: rest ∧ NameStrMatches mem targetId 0 natUtf8Bytes := by
  have h := name_ht_probe_sound rfl rfl rfl rfl hmask hstrBounds
    (fun s hs => by rw [hstrNat]; exact hchainInit s hs) hcall
  rw [hstrNat] at h; exact h

set_option maxRecDepth 8192 in
/-- **P0 Closure (`"String"` Interned-Name Probe Equality on `allKernelEnv`)**:
    Probing `"String"` (`parent = 0`, `strOff` holding `strUtf8Bytes = u32x2Bytes 0x69727453 0x0000676E 6`)
    via real `spec_26` (`$name_mk_str`) bytecode returns the exact interned `targetId` whose
    Name Arena denotation equals `Name.str .anonymous "String"`. -/
theorem name_ht_probe_string_allKernel
    {fuel : Nat} {locs gls : Nat → UInt32} {mem : ByteMem}
    {strOff targetId : UInt32} {rest : List UInt32} {ctrl : Control} {st' : ByteState}
    (hmask : (gls 17).toNat ≤ 0x3FFFFF)
    (hstrStr : strBytesAt mem strOff = strUtf8Bytes)
    (hstrBounds : ∀ nid : UInt32, nid ≠ 0 →
      let na := (0x02000000 : UInt32) + (nid <<< 4)
      let so := mem.read32 (na + 8)
      so.toNat + 4 + (mem.read32 so).toNat < 2 ^ 32)
    (hchainInit : ∀ slot1 : UInt32, NameHtInitSlot Generated.All.allKernelEnv gls mem 0 strOff slot1 →
      NameHtChainHits mem (gls 17) 0 strUtf8Bytes targetId slot1)
    (hcall : byteEvalInstr Generated.All.allKernelEnv fuel (.call Generated.Vertical.FuncId.name_mk_str)
      ⟨locs, gls, mem, strOff :: 0 :: rest⟩ = .ok ctrl st') :
    ctrl = .normal ∧ st'.locals = locs ∧ st'.globals = gls ∧ st'.mem = mem ∧
    st'.stack = targetId :: rest ∧ NameStrMatches mem targetId 0 strUtf8Bytes := by
  have h := name_ht_probe_sound rfl rfl rfl rfl hmask hstrBounds
    (fun s hs => by rw [hstrStr]; exact hchainInit s hs) hcall
  rw [hstrStr] at h; exact h

end Proofs.ParAcyclicity
