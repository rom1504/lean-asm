import Proofs.ParAcyclicity.Main

/-!
  `Proofs.ParAcyclicity.StrEqSound` — **P0 Helper: Byte-Level String/Name Denotation
  & Exact Real-Bytecode Equivalence (`eval_str_eq_iff`) of `$str_eq` (`spec_23`)**.
-/

namespace Proofs.ParAcyclicity

open Wasm Kernel Generated Generated.Deep Generated.All Proofs.LevelOrder

/-- Extract the UTF-8 byte sequence of an interned string at `off` in `ByteMem`. -/
def strBytesAt (m : ByteMem) (off : UInt32) : List UInt8 :=
  (List.range (m.read32 off).toNat).map fun i => m.read8 (off + 4 + UInt32.ofNat i)

/-- Extract the `len` little-endian bytes packed into `(w0, w1)` (for `len ≤ 8`). -/
def u32x2Bytes (w0 w1 len : UInt32) : List UInt8 :=
  (List.range len.toNat).map fun i =>
    if i < 4 then ((w0 >>> UInt32.ofNat (i * 8)) &&& 0xFF).toUInt8
    else ((w1 >>> UInt32.ofNat ((i - 4) * 8)) &&& 0xFF).toUInt8

/-- UTF-8/ASCII byte sequence of `"Nat"` (`0x4E, 0x61, 0x74`). -/
def natUtf8Bytes : List UInt8 := [0x4E, 0x61, 0x74]
/-- UTF-8/ASCII byte sequence of `"String"` (`0x53, 0x74, 0x72, 0x69, 0x6E, 0x67`). -/
def strUtf8Bytes : List UInt8 := [0x53, 0x74, 0x72, 0x69, 0x6E, 0x67]

theorem natBytes_eq : u32x2Bytes 0x0074614E 0 3 = natUtf8Bytes := by decide
theorem strBytes_eq : u32x2Bytes 0x69727453 0x0000676E 6 = strUtf8Bytes := by decide

/-- Name Arena node `nid` denotes `Name.str parent bytes` in `ByteMem`. -/
def NameStrMatches (m : ByteMem) (nid parent : UInt32) (bytes : List UInt8) : Prop :=
  let na := (0x02000000 : UInt32) + (nid <<< 4)
  m.read32 na = 1 ∧ m.read32 (na + 4) = parent ∧ strBytesAt m (m.read32 (na + 8)) = bytes

/-- Next probe slot in Name HT with mask `mask` (matching `$name_mk_str`). -/
def nameHtNextSlot (slot mask : UInt32) : UInt32 :=
  let ns := (slot + 1) &&& mask
  if ns == 0x3FFFFF then 0 else ns

/-- Predicate: starting at `slot`, the Name HT probe chain hits `targetId` within `k` steps
    with no empty (`0`) slot before `targetId`, and any matching entry equals `targetId`. -/
def NameHtChainHits (m : ByteMem) (mask parent : UInt32) (bytes : List UInt8)
    (targetId : UInt32) (slot : UInt32) : Prop :=
  (∀ nid, nid ≠ 0 → NameStrMatches m nid parent bytes → nid = targetId) ∧
  ∃ k : Nat, ∀ j : Nat, j ≤ k →
    let s := Nat.repeat (fun x => nameHtNextSlot x mask) j slot
    let v := m.read32 ((0x04000000 : UInt32) + (s <<< 2))
    v ≠ 0 ∧ (j = k → v = targetId ∧ NameStrMatches m v parent bytes)

/-- Exact decoded AST of `$str_eq` (`spec_23`, 107 B). -/
def strEqLoopBody : List Instr := [
  .localGet 3, .localGet 5, .i32GeU, .brIf 1,
  .localGet 3, .i32Load8U 0 0, .localGet 4, .i32Load8U 0 0, .i32Ne,
  .ifElse .empty [.i32Const 0, .ret] [],
  .localGet 3, .i32Const 1, .i32Add, .localSet 3,
  .localGet 4, .i32Const 1, .i32Add, .localSet 4,
  .br 0
]

def strEqInstrs : List Instr := [
  .localGet 0, .localGet 1, .i32Eq, .ifElse .empty [.i32Const 1, .ret] [],
  .localGet 0, .i32Load 2 0, .localSet 2,
  .localGet 2, .localGet 1, .i32Load 2 0, .i32Ne, .ifElse .empty [.i32Const 0, .ret] [],
  .localGet 0, .i32Const 4, .i32Add, .localSet 3,
  .localGet 1, .i32Const 4, .i32Add, .localSet 4,
  .localGet 3, .localGet 2, .i32Add, .localSet 5,
  .block .empty [.loop .empty strEqLoopBody],
  .i32Const 1
]

theorem decode_str_eq :
    Decode.decodeBody spec_23.rawBytes = some ⟨4, strEqInstrs⟩ := by rfl

theorem u32_add_toNat_eq {a b : UInt32} (h : a.toNat + b.toNat < 2 ^ 32) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt32.toNat_add, Nat.mod_eq_of_lt h]

theorem load32_some_eq {m : ByteMem} {a v : UInt32} (h : m.load32 a = some v) :
    v = m.read32 a := by
  unfold ByteMem.load32 at h; split at h <;> simp_all

theorem load8U_some_eq {m : ByteMem} {a v : UInt32} (h : m.load8U a = some v) :
    v = (m.read8 a).toUInt32 := by
  unfold ByteMem.load8U at h; split at h <;> simp_all

private theorem byteEvalInstrs_load8U_none_absurd {env : ModuleEnv} {f : Nat} {a : UInt32}
    {off : UInt32} {al : Nat} {rest : List Instr} {locs gls : Nat → UInt32} {mem : ByteMem}
    {stk : List UInt32} {c : Control} {s' : ByteState}
    (heff : effectiveAddr a off = some a) (hnone : mem.load8U a = none)
    (h : byteEvalInstrs env f (.i32Load8U al off :: rest) ⟨locs, gls, mem, a :: stk⟩ = .ok c s') : False := by
  cases f with
  | zero => simp [byteEvalInstrs] at h
  | succ f1 => cases f1 with
    | zero => simp [byteEvalInstrs, byteEvalInstr] at h
    | succ f2 => simp [byteEvalInstrs, byteEvalInstr, heff, hnone] at h

/-- **Real-Bytecode Soundness & Completeness of `$str_eq` (`spec_23`)**:
    Whenever `$str_eq(a, b)` returns `r` (with no 32-bit wraparound on `a + 4 + len`),
    `r ≠ 0 ↔ strBytesAt mem a = strBytesAt mem b`! -/
theorem eval_str_eq_iff {env : ModuleEnv}
    (henv23 : env Generated.Vertical.FuncId.str_eq = some spec_23)
    {fuel : Nat} {locs gls : Nat → UInt32} {mem : ByteMem} {a b : UInt32}
    {rest : List UInt32} {ctrl : Control} {st' : ByteState}
    (hnoWrapA : a.toNat + 4 + (mem.read32 a).toNat < 2 ^ 32)
    (hcall : byteEvalInstr env fuel (.call Generated.Vertical.FuncId.str_eq)
      ⟨locs, gls, mem, b :: a :: rest⟩ = .ok ctrl st') :
    ctrl = .normal ∧ st'.locals = locs ∧ st'.globals = gls ∧ st'.mem = mem ∧
    ∃ r, st'.stack = r :: rest ∧ (r ≠ 0 ↔ strBytesAt mem a = strBytesAt mem b) := by
  obtain ⟨rfl, hl, hg, hm, r, hstk⟩ := eval_str_eq_pure henv23 hcall
  refine ⟨rfl, hl, hg, hm, r, hstk, ?_⟩
  obtain ⟨_, _, _, _, _, _, cc, resSt, rv, _, henv, hdec, hpop, _, hev, htake, hstEq⟩ :=
    byteEvalInstr_call_elim hcall
  rw [henv23] at henv; cases henv
  rw [decode_str_eq] at hdec; cases hdec
  dsimp only [spec_23] at hpop htake
  simp only [popArgs, List.nil_append, Option.some.injEq, Prod.mk.injEq] at hpop
  obtain ⟨hargs, hrest⟩ := hpop; subst hargs; subst hrest
  have hresStk : ∃ tl, resSt.stack = r :: tl := by
    cases hs : resSt.stack with
    | nil => simp [takeResults, hs] at htake
    | cons x tl =>
      simp only [takeResults, hs, Option.some.injEq] at htake
      subst htake
      rw [hstEq] at hstk; dsimp only at hstk
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at hstk
      exact ⟨tl, by rw [hstk.1]⟩
  by_cases hab : a = b
  · subst hab
    have hdet1 : byteEvalInstrs env 12 strEqInstrs ⟨initLocals [a, a], gls, mem, []⟩ =
        .ok .ret ⟨initLocals [a, a], gls, mem, [1]⟩ := by
      simp [strEqInstrs, byteEvalInstrs, byteEvalInstr, initLocals, List.getD, boolToU32]
    obtain ⟨_, rfl⟩ := byteEvalInstrs_det hev hdet1
    obtain ⟨_, htl⟩ := hresStk; simp at htl; rw [← htl.1]; simp
  · have habF : (a == b) = false := beq_eq_false_iff_ne.mpr hab
    have hpre0 : byteEvalInstrs env 12 [.localGet 0, .localGet 1, .i32Eq, .ifElse .empty [.i32Const 1, .ret] [], .localGet 0]
        ⟨initLocals [a, b], gls, mem, []⟩ = .ok .normal ⟨initLocals [a, b], gls, mem, [a]⟩ := by
      simp [byteEvalInstrs, byteEvalInstr, initLocals, List.getD, habF, boolToU32]
    obtain ⟨_, _, h1⟩ := byteEvalInstrs_det_prefix hpre0 hev
    cases hldA : mem.load32 a with
    | none => exact False.elim (byteEvalInstrs_load32_none_absurd (eff_add_zero a) hldA h1)
    | some lenA =>
      have hlenAEq : lenA = mem.read32 a := load32_some_eq hldA
      let locs2 := setAt (initLocals [a, b]) 2 lenA
      have hpre1 : byteEvalInstrs env 14 [.i32Load 2 0, .localSet 2, .localGet 2, .localGet 1]
          ⟨initLocals [a, b], gls, mem, [a]⟩ = .ok .normal ⟨locs2, gls, mem, [b, lenA]⟩ := by
        simp [byteEvalInstrs, byteEvalInstr, eff_add_zero, hldA, locs2, setAt, initLocals, List.getD]
      obtain ⟨_, _, h2⟩ := byteEvalInstrs_det_prefix hpre1 h1
      cases hldB : mem.load32 b with
      | none => exact False.elim (byteEvalInstrs_load32_none_absurd (eff_add_zero b) hldB h2)
      | some lenB =>
        have hlenBEq : lenB = mem.read32 b := load32_some_eq hldB
        have hpre2 : byteEvalInstrs env 10 [.i32Load 2 0, .i32Ne]
            ⟨locs2, gls, mem, [b, lenA]⟩ = .ok .normal ⟨locs2, gls, mem, [boolToU32 (lenA != lenB)]⟩ := by
          simp [byteEvalInstrs, byteEvalInstr, eff_add_zero, hldB]
        obtain ⟨_, _, h3⟩ := byteEvalInstrs_det_prefix hpre2 h2
        rcases byteEvalInstrs_ifEmpty_elim h3 with ⟨hneLenC, _, _, hneLen⟩ | ⟨heqLen, _, _, hloopPre⟩
        · have hneAB : lenA ≠ lenB := by
            intro h; subst h; simp [boolToU32] at hneLenC
          have hdet0 : byteEvalInstrs env 6 [.i32Const 0, .ret] ⟨locs2, gls, mem, []⟩ =
              .ok .ret ⟨locs2, gls, mem, [0]⟩ := rfl
          have hr0 : r = 0 := by
            rcases hneLen with ⟨_, hbr | hbr, _⟩ | ⟨_, hbr⟩ | ⟨_, _, hbr⟩
            · obtain ⟨hc, _⟩ := byteEvalInstrs_det hbr hdet0; cases hc
            · obtain ⟨hc, _⟩ := byteEvalInstrs_det hbr hdet0; cases hc
            · obtain ⟨_, rfl⟩ := byteEvalInstrs_det hbr hdet0; obtain ⟨_, htl⟩ := hresStk; simp at htl; exact htl.1.symm
            · obtain ⟨hc, _⟩ := byteEvalInstrs_det hbr hdet0; cases hc
          rw [hr0]; constructor
          · intro h; exact absurd rfl h
          · intro hbytes
            have hlenEqN := congrArg List.length hbytes
            simp [strBytesAt, ← hlenAEq, ← hlenBEq] at hlenEqN
            exact absurd (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hlenEqN)) hneAB
        · have hlenEq : lenA = lenB := by
            cases hne : (lenA != lenB) with
            | false => exact eq_of_beq (by simpa [bne] using hne)
            | true => simp [hne, boolToU32] at heqLen
          let p1_0 := a + 4; let p2_0 := b + 4; let endA := p1_0 + lenA
          let locs5 := setAt (setAt (setAt locs2 3 p1_0) 4 p2_0) 5 endA
          have hpre3 : byteEvalInstrs env 30 [
              .localGet 0, .i32Const 4, .i32Add, .localSet 3,
              .localGet 1, .i32Const 4, .i32Add, .localSet 4,
              .localGet 3, .localGet 2, .i32Add, .localSet 5]
              ⟨locs2, gls, mem, []⟩ = .ok .normal ⟨locs5, gls, mem, []⟩ := by
            simp [byteEvalInstrs, byteEvalInstr, locs5, locs2, setAt, initLocals, List.getD, p1_0, p2_0, endA]
          obtain ⟨fBlk, _, h4⟩ := byteEvalInstrs_det_prefix hpre3 hloopPre
          have hlpSound : ∀ f (k : Nat) (l : Nat → UInt32) (c : Control) (s' : ByteState),
              k ≤ lenA.toNat → l 3 = p1_0 + UInt32.ofNat k → l 4 = p2_0 + UInt32.ofNat k → l 5 = endA →
              byteEvalInstr env f (.loop .empty strEqLoopBody) ⟨l, gls, mem, []⟩ = .ok c s' →
              (c = .ret ∧ s'.stack = [0] ∧ ∃ i, k ≤ i ∧ i < lenA.toNat ∧
                mem.read8 (p1_0 + UInt32.ofNat i) ≠ mem.read8 (p2_0 + UInt32.ofNat i)) ∨
              (c = .br 0 ∧ s'.stack = [] ∧ ∀ i, k ≤ i → i < lenA.toNat →
                mem.read8 (p1_0 + UInt32.ofNat i) = mem.read8 (p2_0 + UInt32.ofNat i)) := by
            intro f; induction f with
            | zero => intro _ _ _ _ _ _ _ _ h; simp [byteEvalInstr] at h
            | succ f' ih =>
              intro k l c s' hk hl3 hl4 hl5 hlp
              simp only [byteEvalInstr] at hlp
              cases hb : byteEvalInstrs env f' strEqLoopBody ⟨l, gls, mem, []⟩ with
              | trap _ => rw [hb] at hlp; cases hlp
              | ok cb stb =>
                rw [hb] at hlp
                have hp1N : (p1_0 + UInt32.ofNat k).toNat = a.toNat + 4 + k := by
                  have hnoW : a.toNat + 4 + lenA.toNat < 2 ^ 32 := by rw [hlenAEq]; exact hnoWrapA
                  have ha4 : p1_0.toNat = a.toNat + 4 := u32_add_toNat_eq (by change a.toNat + 4 < 2 ^ 32; omega)
                  have hkN : (UInt32.ofNat k).toNat = k := Nat.mod_eq_of_lt (by omega)
                  rw [u32_add_toNat_eq (by rw [ha4, hkN]; omega), ha4, hkN]
                have hendN : endA.toNat = a.toNat + 4 + lenA.toNat := by
                  have hnoW : a.toNat + 4 + lenA.toNat < 2 ^ 32 := by rw [hlenAEq]; exact hnoWrapA
                  have ha4 : p1_0.toNat = a.toNat + 4 := u32_add_toNat_eq (by change a.toNat + 4 < 2 ^ 32; omega)
                  exact (u32_add_toNat_eq (by rw [ha4]; omega)).trans (by rw [ha4])
                by_cases hdone : k = lenA.toNat
                · have hge : endA ≤ l 3 := by rw [hl3, UInt32.le_iff_toNat_le, hp1N, hendN, hdone]; exact Nat.le_refl _
                  have hdetD : byteEvalInstrs env 12 strEqLoopBody ⟨l, gls, mem, []⟩ = .ok (.br 1) ⟨l, gls, mem, []⟩ := by
                    simp [strEqLoopBody, byteEvalInstrs, byteEvalInstr, hl5, hge, boolToU32]
                  obtain ⟨rfl, rfl⟩ := byteEvalInstrs_det hb hdetD
                  cases hlp; exact Or.inr ⟨rfl, rfl, fun i hi1 hi2 => by omega⟩
                · have hkLt : k < lenA.toNat := by omega
                  have hnotGe : ¬(endA ≤ l 3) := by rw [hl3, UInt32.le_iff_toNat_le, hp1N, hendN]; omega
                  have hpreB0 : byteEvalInstrs env 15 [.localGet 3, .localGet 5, .i32GeU, .brIf 1, .localGet 3]
                      ⟨l, gls, mem, []⟩ = .ok .normal ⟨l, gls, mem, [l 3]⟩ := by
                    simp [byteEvalInstrs, byteEvalInstr, hl5, hnotGe, boolToU32]
                  obtain ⟨_, _, hb1⟩ := byteEvalInstrs_det_prefix hpreB0 hb
                  cases h8a : mem.load8U (l 3) with
                  | none => exact False.elim (byteEvalInstrs_load8U_none_absurd (eff_add_zero _) h8a hb1)
                  | some b1 =>
                    have hb1Eq : b1 = (mem.read8 (l 3)).toUInt32 := load8U_some_eq h8a
                    have hpreB1 : byteEvalInstrs env 8 [.i32Load8U 0 0, .localGet 4]
                        ⟨l, gls, mem, [l 3]⟩ = .ok .normal ⟨l, gls, mem, [l 4, b1]⟩ := by
                      simp [byteEvalInstrs, byteEvalInstr, eff_add_zero, h8a]
                    obtain ⟨_, _, hb2⟩ := byteEvalInstrs_det_prefix hpreB1 hb1
                    cases h8b : mem.load8U (l 4) with
                    | none => exact False.elim (byteEvalInstrs_load8U_none_absurd (eff_add_zero _) h8b hb2)
                    | some b2 =>
                      have hb2Eq : b2 = (mem.read8 (l 4)).toUInt32 := load8U_some_eq h8b
                      have hpreB2 : byteEvalInstrs env 10 [.i32Load8U 0 0, .i32Ne]
                          ⟨l, gls, mem, [l 4, b1]⟩ = .ok .normal ⟨l, gls, mem, [boolToU32 (b1 != b2)]⟩ := by
                        simp [byteEvalInstrs, byteEvalInstr, eff_add_zero, h8b]
                      obtain ⟨_, _, hb3⟩ := byteEvalInstrs_det_prefix hpreB2 hb2
                      rcases byteEvalInstrs_ifEmpty_elim hb3 with ⟨hneBC, _, _, hneB⟩ | ⟨heqB, _, _, hcont⟩
                      · have hbyteNe : mem.read8 (p1_0 + UInt32.ofNat k) ≠ mem.read8 (p2_0 + UInt32.ofNat k) := by
                          intro hEq
                          have h12 : b1 = b2 := by rw [hb1Eq, hb2Eq, hl3, hl4, hEq]
                          subst h12; simp [boolToU32] at hneBC
                        have hdet0 : byteEvalInstrs env 6 [.i32Const 0, .ret] ⟨l, gls, mem, []⟩ =
                            .ok .ret ⟨l, gls, mem, [0]⟩ := rfl
                        rcases hneB with ⟨_, hbr | hbr, _⟩ | ⟨rfl, hbr⟩ | ⟨_, _, hbr⟩
                        · obtain ⟨hc, _⟩ := byteEvalInstrs_det hbr hdet0; cases hc
                        · obtain ⟨hc, _⟩ := byteEvalInstrs_det hbr hdet0; cases hc
                        · obtain ⟨_, rfl⟩ := byteEvalInstrs_det hbr hdet0; cases hlp
                          exact Or.inl ⟨rfl, rfl, k, Nat.le_refl _, hkLt, hbyteNe⟩
                        · obtain ⟨hc, _⟩ := byteEvalInstrs_det hbr hdet0; cases hc
                      · have hbyteEq : mem.read8 (p1_0 + UInt32.ofNat k) = mem.read8 (p2_0 + UInt32.ofNat k) := by
                          have h12 : b1 = b2 := by
                            cases hne : (b1 != b2) with
                            | false => exact eq_of_beq (by simpa [bne] using hne)
                            | true => simp [hne, boolToU32] at heqB
                          rw [hb1Eq, hb2Eq, hl3, hl4] at h12
                          exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by
                            have := congrArg UInt32.toNat h12; simpa [UInt8.toNat_toUInt32] using this))
                        let lN := setAt (setAt l 3 (l 3 + 1)) 4 (l 4 + 1)
                        have hdetC : byteEvalInstrs env 20 [
                            .localGet 3, .i32Const 1, .i32Add, .localSet 3,
                            .localGet 4, .i32Const 1, .i32Add, .localSet 4, .br 0]
                            ⟨l, gls, mem, []⟩ = .ok (.br 0) ⟨lN, gls, mem, []⟩ := by
                          simp [byteEvalInstrs, byteEvalInstr, lN, setAt]
                        obtain ⟨rfl, rfl⟩ := byteEvalInstrs_det hcont hdetC
                        have hl3N : lN 3 = p1_0 + UInt32.ofNat (k + 1) := by
                          simp [lN, setAt, hl3, UInt32.add_assoc, UInt32.ofNat_add]
                        have hl4N : lN 4 = p2_0 + UInt32.ofNat (k + 1) := by
                          simp [lN, setAt, hl4, UInt32.add_assoc, UInt32.ofNat_add]
                        rcases ih (k + 1) lN c s' (by omega) hl3N hl4N (by simp [lN, setAt, hl5]) hlp with
                          ⟨rfl, h0, i, hi1, hi2, hne⟩ | ⟨rfl, hstkE, hall⟩
                        · exact Or.inl ⟨rfl, h0, i, by omega, hi2, hne⟩
                        · refine Or.inr ⟨rfl, hstkE, fun i hi1 hi2 => ?_⟩
                          by_cases hik : i = k
                          · subst hik; exact hbyteEq
                          · exact hall i (by omega) hi2
          cases fBlk with | zero => simp [byteEvalInstrs] at h4 | succ f1 =>
          cases f1 with | zero => simp [byteEvalInstrs, byteEvalInstr] at h4 | succ f2 =>
          cases f2 with | zero => simp [byteEvalInstrs, byteEvalInstr] at h4 | succ f3 =>
          simp only [byteEvalInstrs, byteEvalInstr] at h4
          cases hlp : byteEvalInstr env f3 (.loop .empty strEqLoopBody) ⟨locs5, gls, mem, []⟩ with
          | trap _ => rw [hlp] at h4; cases h4
          | ok cl stl =>
            rw [hlp] at h4
            rcases hlpSound f3 0 locs5 cl stl (Nat.zero_le _)
              (by simp [locs5, setAt]) (by simp [locs5, setAt]) (by simp [locs5, setAt]) hlp with
              ⟨rfl, h0, i, _, hiLt, hne⟩ | ⟨rfl, hstkE, hall⟩
            · cases h4; obtain ⟨_, htl⟩ := hresStk; rw [h0] at htl; simp at htl; rw [← htl.1]
              constructor
              · intro h; exact absurd rfl h
              · intro hbytes
                have hget := congrArg (fun l => l[i]?) hbytes
                have hiB : i < lenB.toNat := by rw [← hlenEq]; exact hiLt
                simp only [strBytesAt, ← hlenAEq, ← hlenBEq, hlenEq, List.getElem?_map,
                  List.getElem?_range hiB, Option.map_some, Option.some.injEq] at hget
                exact absurd hget hne
            · obtain ⟨_, rfl⟩ := h4; obtain ⟨_, htl⟩ := hresStk; simp [hstkE] at htl; rw [← htl.1]
              constructor
              · intro _; unfold strBytesAt; rw [← hlenAEq, ← hlenBEq, hlenEq]
                apply List.map_congr_left; intro i hi; rw [List.mem_range] at hi
                exact hall i (Nat.zero_le _) (by rw [hlenEq]; exact hi)
              · intro _; decide

end Proofs.ParAcyclicity
