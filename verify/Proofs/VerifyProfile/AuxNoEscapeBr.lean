import Proofs.VerifyProfile.VerifyAppBinderLet

/-!
  `Proofs.VerifyProfile.AuxNoEscapeBr` — Wave 28 Track A1:
  Byte-level non-escaping-`br` verifier (`brSafeStep` / `brSafeSteps` / `brSafeSteps8`)
  that certifies `instrsNoEscapeBr 0 body.instrs = true` directly on raw Wasm32 bytecode
  without materializing huge AST terms, discharging `noEscapeBr_verify_183` on
  `GeneratedVerify.spec_183` (2,793 bytes) with zero `maxHeartbeats` overrides!
-/

namespace Proofs.VerifyProfile

open Wasm

/-- Single byte-level step that tracks block nesting depth `relDepth` and checks that every
    `br k` / `br_if k` satisfies `k < baseDepth + relDepth`. Returns `none` on top-level
    (`relDepth = 0`) terminator `0x0b` / `0x05`, invalid bytecode, or escaping branch. -/
def brSafeStep (baseDepth : Nat) (bs : List UInt8) (relDepth : Nat) : Option (Nat × List UInt8) :=
  match bs with
  | [] => none
  | op :: rest =>
    if op == 0x0b then
      match relDepth with
      | 0 => none
      | r + 1 => some (r, rest)
    else if op == 0x05 then
      match relDepth with
      | 0 => none
      | r + 1 => some (r + 1, rest)
    else if op == 0x02 || op == 0x03 || op == 0x04 then
      match Decode.decodeBlockType rest with
      | some (_, r1) => some (relDepth + 1, r1)
      | none => none
    else
      match Decode.decodeAtom op rest with
      | some (instr, rNext) =>
        if instrNoEscapeBr (baseDepth + relDepth) instr then some (relDepth, rNext) else none
      | none => none

/-- Run `brSafeStep` for `n` steps. -/
def brSafeSteps (baseDepth : Nat) : Nat → Nat → List UInt8 → Option (Nat × List UInt8)
  | 0, r, bs => some (r, bs)
  | n + 1, r, bs =>
    match brSafeStep baseDepth bs r with
    | some (r', bs') => brSafeSteps baseDepth n r' bs'
    | none => none

/-- Chunked composition theorem for `brSafeSteps`. -/
theorem brSafeSteps_add (baseDepth : Nat) : ∀ (m n r : Nat) (bs : List UInt8),
    brSafeSteps baseDepth (m + n) r bs =
      match brSafeSteps baseDepth m r bs with
      | some (r', bs') => brSafeSteps baseDepth n r' bs'
      | none => none
  | 0, _, _, _ => by simp [brSafeSteps]
  | m + 1, n, r, bs => by
    rw [Nat.succ_add]; simp only [brSafeSteps]
    cases brSafeStep baseDepth bs r with
    | none => rfl
    | some p => exact brSafeSteps_add baseDepth m n p.1 p.2

/-- 8x-unrolled `brSafeSteps` (performs `8 * n` steps with recursion depth `n`). -/
def brSafeSteps8 (baseDepth : Nat) : Nat → Nat → List UInt8 → Option (Nat × List UInt8)
  | 0, r, bs => some (r, bs)
  | n + 1, r, bs =>
    match brSafeStep baseDepth bs r with
    | none => none
    | some (r1, b1) => match brSafeStep baseDepth b1 r1 with
      | none => none
      | some (r2, b2) => match brSafeStep baseDepth b2 r2 with
        | none => none
        | some (r3, b3) => match brSafeStep baseDepth b3 r3 with
          | none => none
          | some (r4, b4) => match brSafeStep baseDepth b4 r4 with
            | none => none
            | some (r5, b5) => match brSafeStep baseDepth b5 r5 with
              | none => none
              | some (r6, b6) => match brSafeStep baseDepth b6 r6 with
                | none => none
                | some (r7, b7) => match brSafeStep baseDepth b7 r7 with
                  | none => none
                  | some (r8, b8) => brSafeSteps8 baseDepth n r8 b8

theorem brSafeSteps8_eq (baseDepth : Nat) : ∀ (n r : Nat) (bs : List UInt8),
    brSafeSteps8 baseDepth n r bs = brSafeSteps baseDepth (8 * n) r bs
  | 0, _, _ => rfl
  | n + 1, r, bs => by
    have hmul : 8 * (n + 1) = 8 * n + 8 := by omega
    rw [hmul, Nat.add_comm (8 * n) 8, brSafeSteps_add]
    simp only [brSafeSteps8, brSafeSteps]
    cases brSafeStep baseDepth bs r with
    | none => rfl
    | some p1 =>
      rcases p1 with ⟨r1, b1⟩; dsimp only
      cases brSafeStep baseDepth b1 r1 with
      | none => rfl
      | some p2 =>
        rcases p2 with ⟨r2, b2⟩; dsimp only
        cases brSafeStep baseDepth b2 r2 with
        | none => rfl
        | some p3 =>
          rcases p3 with ⟨r3, b3⟩; dsimp only
          cases brSafeStep baseDepth b3 r3 with
          | none => rfl
          | some p4 =>
            rcases p4 with ⟨r4, b4⟩; dsimp only
            cases brSafeStep baseDepth b4 r4 with
            | none => rfl
            | some p5 =>
              rcases p5 with ⟨r5, b5⟩; dsimp only
              cases brSafeStep baseDepth b5 r5 with
              | none => rfl
              | some p6 =>
                rcases p6 with ⟨r6, b6⟩; dsimp only
                cases brSafeStep baseDepth b6 r6 with
                | none => rfl
                | some p7 =>
                  rcases p7 with ⟨r7, b7⟩; dsimp only
                  cases brSafeStep baseDepth b7 r7 with
                  | none => rfl
                  | some p8 =>
                    rcases p8 with ⟨r8, b8⟩; dsimp only
                    exact brSafeSteps8_eq baseDepth n r8 b8

private theorem decodeInstrs_term_eq : ∀ {fuel : Nat} {bs rEnd : List UInt8} {is : List Instr} {term : UInt8},
    Decode.decodeInstrs bs fuel = some (is, term, rEnd) → term = 0x0b ∨ term = 0x05
  | 0, _, _, _, _, h => by simp [Decode.decodeInstrs] at h
  | fuel + 1, bs, rEnd, is, term, h => by
    cases bs with
    | nil => simp [Decode.decodeInstrs] at h
    | cons op rest =>
      simp only [Decode.decodeInstrs] at h
      by_cases hterm : (op == 0x0b || op == 0x05) = true
      · simp only [hterm, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨_, rfl, _⟩ := h; simp only [Bool.or_eq_true, beq_iff_eq] at hterm; exact hterm
      · simp only [hterm, Bool.false_eq_true, ↓reduceIte] at h
        split at h
        · cases h
        · rename_i instr rNext _
          cases hd2 : Decode.decodeInstrs rNext fuel with
          | none => rw [hd2] at h; cases h
          | some q2 =>
            rw [hd2] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨_, rfl, rfl⟩ := h; exact decodeInstrs_term_eq hd2

private theorem brSafeStep_atom_ok {d r : Nat} {op : UInt8} {rest rNext : List UInt8} {instr : Instr} {r' : Nat} {bs' : List UInt8}
    (hterm : ¬(op == 0x0b || op == 0x05) = true) (h2 : ¬(op == 0x02) = true) (h3 : ¬(op == 0x03) = true) (h4 : ¬(op == 0x04) = true)
    (ha : Decode.decodeAtom op rest = some (instr, rNext))
    (hs : brSafeStep d (op :: rest) r = some (r', bs')) :
    r' = r ∧ bs' = rNext ∧ instrNoEscapeBr (d + r) instr = true := by
  have hb : (op == 0x0b) = false := by revert hterm; cases (op == 0x0b) <;> simp
  have h5 : (op == 0x05) = false := by revert hterm; cases (op == 0x05) <;> simp
  have hc : (op == 0x02 || op == 0x03 || op == 0x04) = false := by
    simp only [Bool.eq_false_iff]; intro h; simp only [Bool.or_eq_true] at h
    rcases h with (h | h) | h; exact h2 h; exact h3 h; exact h4 h
  simp only [brSafeStep, hb, h5, hc, Bool.false_eq_true, ↓reduceIte, ha] at hs
  split at hs
  · cases hs; exact ⟨rfl, rfl, by assumption⟩
  · cases hs

private theorem brSafeStep_ctrl {d r : Nat} {op : UInt8} {rest r1 : List UInt8} {bt : BlockType}
    (hctrl : op = 0x02 ∨ op = 0x03 ∨ op = 0x04)
    (hb : Decode.decodeBlockType rest = some (bt, r1)) :
    brSafeStep d (op :: rest) r = some (r + 1, r1) := by
  rcases hctrl with rfl | rfl | rfl <;> simp [brSafeStep, hb]

/-- Core soundness theorem: if `Decode.decodeInstrs` succeeds and `brSafeSteps` traverses the
    same bytecode without escaping, then `instrsNoEscapeBr` holds for the decoded AST. -/
theorem decodeInstrs_brSafeSteps :
    ∀ (fuel : Nat) (d n r : Nat) (bs rEnd : List UInt8) (is : List Instr) (term : UInt8) (endBs : List UInt8),
      Decode.decodeInstrs bs fuel = some (is, term, rEnd) →
      brSafeSteps d n r bs = some (0, endBs) →
      (r = 0 → endBs = term :: rEnd → instrsNoEscapeBr d is = true) ∧
      (∀ r', r = r' + 1 →
        instrsNoEscapeBr (d + r) is = true ∧
        ∃ n2, (term = 0x0b → brSafeSteps d n2 r' rEnd = some (0, endBs)) ∧
              (term = 0x05 → brSafeSteps d n2 (r' + 1) rEnd = some (0, endBs)))
  | 0, _, _, _, _, _, _, _, _, hd, _ => by simp [Decode.decodeInstrs] at hd
  | fuel + 1, d, n, r, bs, rEnd, is, term, endBs, hd, hs => by
    cases bs with
    | nil => simp [Decode.decodeInstrs] at hd
    | cons op rest =>
      have htermVal := decodeInstrs_term_eq hd
      simp only [Decode.decodeInstrs] at hd
      by_cases hterm : (op == 0x0b || op == 0x05) = true
      · simp only [hterm, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hd
        obtain ⟨rfl, rfl, rfl⟩ := hd
        refine ⟨fun _ _ => rfl, fun r' hr => ?_⟩
        subst hr; refine ⟨rfl, ?_⟩
        cases n with
        | zero => cases hs
        | succ n' =>
          simp only [brSafeSteps] at hs
          rcases htermVal with rfl | rfl
          · simp only [brSafeStep, beq_self_eq_true, ↓reduceIte] at hs
            exact ⟨n', fun _ => hs, (fun h => by cases h)⟩
          · simp only [brSafeStep, show ((0x05 : UInt8) == 0x0b) = false by decide, beq_self_eq_true,
              Bool.false_eq_true, ↓reduceIte] at hs
            exact ⟨n', (fun h => by cases h), fun _ => hs⟩
      · simp only [hterm, Bool.false_eq_true, ↓reduceIte] at hd
        have hopNeTerm : op ≠ term := by
          intro heq; subst heq; rcases htermVal with rfl | rfl <;> simp at hterm
        have hstepN : n = 0 → r = 0 → endBs = term :: rEnd → False := by
          intro hn hr hend; subst hn hr hend; cases hs; exact hopNeTerm rfl
        -- Factor out the common tail after decoding one instruction `(instr, rNext)`
        generalize hdec1 : (if op == 0x02 then
            match Decode.decodeBlockType rest with
            | some (bt, r1) => match Decode.decodeInstrs r1 fuel with | some (body, 0x0b, r2) => some (.block bt body, r2) | _ => none
            | none => none
          else if op == 0x03 then
            match Decode.decodeBlockType rest with
            | some (bt, r1) => match Decode.decodeInstrs r1 fuel with | some (body, 0x0b, r2) => some (.loop bt body, r2) | _ => none
            | none => none
          else if op == 0x04 then
            match Decode.decodeBlockType rest with
            | some (bt, r1) => match Decode.decodeInstrs r1 fuel with
              | some (thenBody, 0x0b, r2) => some (.ifElse bt thenBody [], r2)
              | some (thenBody, 0x05, r2) => match Decode.decodeInstrs r2 fuel with | some (elseBody, 0x0b, r3) => some (.ifElse bt thenBody elseBody, r3) | _ => none
              | _ => none
            | none => none
          else Decode.decodeAtom op rest) = decRes at hd
        cases decRes with
        | none => cases hd
        | some p =>
          rcases p with ⟨instr, rNext⟩
          dsimp only at hd
          cases hd2 : Decode.decodeInstrs rNext fuel with
          | none => rw [hd2] at hd; cases hd
          | some q2 =>
            rcases q2 with ⟨more, t2, rE2⟩
            rw [hd2] at hd; simp only [Option.some.injEq, Prod.mk.injEq] at hd
            obtain ⟨rfl, rfl, rfl⟩ := hd
            have hOne : ∀ n', n = n' + 1 → instrNoEscapeBr (d + r) instr = true ∧ ∃ n2, brSafeSteps d n2 r rNext = some (0, endBs) := by
              intro n' hn; subst hn; simp only [brSafeSteps] at hs
              by_cases h2 : (op == 0x02) = true
              · simp only [h2, ↓reduceIte] at hdec1
                cases hb : Decode.decodeBlockType rest with | none => rw [hb] at hdec1; cases hdec1 | some btp =>
                  rcases btp with ⟨bt, r1⟩; rw [hb] at hdec1; dsimp only at hdec1
                  rw [brSafeStep_ctrl (Or.inl (beq_iff_eq.mp h2)) hb] at hs; dsimp only at hs
                  cases hdb : Decode.decodeInstrs r1 fuel with | none => rw [hdb] at hdec1; cases hdec1 | some qb =>
                    rcases qb with ⟨body, tb, rb⟩; rw [hdb] at hdec1
                    by_cases htbe : tb = 0x0b
                    · subst htbe; simp only [Option.some.injEq, Prod.mk.injEq] at hdec1; obtain ⟨rfl, rfl⟩ := hdec1
                      have h1 := (decodeInstrs_brSafeSteps fuel d n' (r + 1) r1 rb body 0x0b endBs hdb hs).2 r rfl
                      exact ⟨by simp [instrNoEscapeBr, Nat.add_assoc, h1.1], h1.2.choose, h1.2.choose_spec.1 rfl⟩
                    · split at hdec1; exact False.elim (by rename_i heq; exact htbe (by cases heq; rfl)); cases hdec1
              · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hdec1
                by_cases h3 : (op == 0x03) = true
                · simp only [h3, ↓reduceIte] at hdec1
                  cases hb : Decode.decodeBlockType rest with | none => rw [hb] at hdec1; cases hdec1 | some btp =>
                    rcases btp with ⟨bt, r1⟩; rw [hb] at hdec1; dsimp only at hdec1
                    rw [brSafeStep_ctrl (Or.inr (Or.inl (beq_iff_eq.mp h3))) hb] at hs; dsimp only at hs
                    cases hdb : Decode.decodeInstrs r1 fuel with | none => rw [hdb] at hdec1; cases hdec1 | some qb =>
                      rcases qb with ⟨body, tb, rb⟩; rw [hdb] at hdec1
                      by_cases htbe : tb = 0x0b
                      · subst htbe; simp only [Option.some.injEq, Prod.mk.injEq] at hdec1; obtain ⟨rfl, rfl⟩ := hdec1
                        have h1 := (decodeInstrs_brSafeSteps fuel d n' (r + 1) r1 rb body 0x0b endBs hdb hs).2 r rfl
                        exact ⟨by simp [instrNoEscapeBr, Nat.add_assoc, h1.1], h1.2.choose, h1.2.choose_spec.1 rfl⟩
                      · split at hdec1; exact False.elim (by rename_i heq; exact htbe (by cases heq; rfl)); cases hdec1
                · simp only [h3, Bool.false_eq_true, ↓reduceIte] at hdec1
                  by_cases h4 : (op == 0x04) = true
                  · simp only [h4, ↓reduceIte] at hdec1
                    cases hb : Decode.decodeBlockType rest with | none => rw [hb] at hdec1; cases hdec1 | some btp =>
                      rcases btp with ⟨bt, r1⟩; rw [hb] at hdec1; dsimp only at hdec1
                      rw [brSafeStep_ctrl (Or.inr (Or.inr (beq_iff_eq.mp h4))) hb] at hs; dsimp only at hs
                      cases hdb : Decode.decodeInstrs r1 fuel with | none => rw [hdb] at hdec1; cases hdec1 | some qb =>
                        rcases qb with ⟨thB, tb, rb⟩; rw [hdb] at hdec1
                        by_cases htb1 : tb = 0x0b
                        · subst htb1; simp only [Option.some.injEq, Prod.mk.injEq] at hdec1; obtain ⟨rfl, rfl⟩ := hdec1
                          have h1 := (decodeInstrs_brSafeSteps fuel d n' (r + 1) r1 rb thB 0x0b endBs hdb hs).2 r rfl
                          exact ⟨by simp [instrNoEscapeBr, Nat.add_assoc, h1.1, instrsNoEscapeBr], h1.2.choose, h1.2.choose_spec.1 rfl⟩
                        · by_cases htb2 : tb = 0x05
                          · subst htb2; simp only at hdec1
                            cases hde : Decode.decodeInstrs rb fuel with | none => rw [hde] at hdec1; cases hdec1 | some qe =>
                              rcases qe with ⟨elB, te, re⟩; rw [hde] at hdec1
                              by_cases hte1 : te = 0x0b
                              · subst hte1; simp only [Option.some.injEq, Prod.mk.injEq] at hdec1; obtain ⟨rfl, rfl⟩ := hdec1
                                have h1 := (decodeInstrs_brSafeSteps fuel d n' (r + 1) r1 rb thB 0x05 endBs hdb hs).2 r rfl
                                have h2 := (decodeInstrs_brSafeSteps fuel d h1.2.choose (r + 1) rb re elB 0x0b endBs hde (h1.2.choose_spec.2 rfl)).2 r rfl
                                exact ⟨by simp [instrNoEscapeBr, Nat.add_assoc, h1.1, h2.1], h2.2.choose, h2.2.choose_spec.1 rfl⟩
                              · split at hdec1; exact False.elim (by rename_i heq; exact hte1 (by cases heq; rfl)); cases hdec1
                          · split at hdec1
                            · exact False.elim (by rename_i heq; exact htb1 (by cases heq; rfl))
                            · exact False.elim (by rename_i heq; exact htb2 (by cases heq; rfl))
                            · cases hdec1
                  · simp only [h4, Bool.false_eq_true, ↓reduceIte] at hdec1
                    cases hst : brSafeStep d (op :: rest) r with
                    | none => rw [hst] at hs; cases hs
                    | some st =>
                      rw [hst] at hs
                      obtain ⟨rfl, rfl, hok⟩ := brSafeStep_atom_ok hterm h2 h3 h4 hdec1 hst
                      exact ⟨hok, n', hs⟩
            refine ⟨fun hr hend => ?_, fun r' hr => ?_⟩
            · cases n with
              | zero => exact absurd hend (hstepN rfl hr)
              | succ n' =>
                obtain ⟨hiOk, n2, hs2⟩ := hOne n' rfl
                have hmOk := (decodeInstrs_brSafeSteps fuel d n2 r rNext rE2 more t2 endBs hd2 hs2).1 hr hend
                subst hr; simp only [Nat.add_zero] at hiOk; simp [instrsNoEscapeBr, hiOk, hmOk]
            · cases n with
              | zero => subst hr; cases hs
              | succ n' =>
                obtain ⟨hiOk, n2, hs2⟩ := hOne n' rfl
                obtain ⟨hmOk, n3, htail⟩ := (decodeInstrs_brSafeSteps fuel d n2 r rNext rE2 more t2 endBs hd2 hs2).2 r' hr
                exact ⟨by simp [instrsNoEscapeBr, hiOk, hmOk], n3, htail⟩

/-- Top-level `decodeBody` bridge: if `decodeLocals bs = some (nl, rest)` and `brSafeSteps 0 n 0 rest = some (0, [0x0b])`,
    then every decoded `body` has `instrsNoEscapeBr 0 body.instrs = true`. -/
theorem noEscapeBr_of_decodeBody {bs rest : List UInt8} {nl n : Nat}
    (hloc : Decode.decodeLocals bs = some (nl, rest))
    (hsafe : brSafeSteps 0 n 0 rest = some (0, [0x0b])) :
    ∀ body, Decode.decodeBody bs = some body → instrsNoEscapeBr 0 body.instrs = true := by
  intro body hdec
  unfold Decode.decodeBody at hdec; rw [hloc] at hdec; dsimp only at hdec
  cases hd : Decode.decodeInstrs rest (rest.length + 1) with
  | none => rw [hd] at hdec; cases hdec
  | some q =>
    rcases q with ⟨is, term, rem⟩; rw [hd] at hdec
    cases rem with
    | cons _ _ => simp at hdec
    | nil =>
      by_cases h11 : term = 0x0b
      · subst h11; simp only [Option.some.injEq] at hdec; subst hdec
        exact (decodeInstrs_brSafeSteps _ 0 n 0 rest [] is 0x0b [0x0b] hd hsafe).1 rfl rfl
      · split at hdec
        · rename_i heq; exact absurd (by cases heq; rfl) h11
        · cases hdec

/-- **Discharged `hNoBr183` on Real `GeneratedVerify.spec_183` (2,793 bytes, 1,494 instructions)**:
    Chunked byte-level proof (`400 + 400 + 400 + 288 + 6` steps via `brSafeSteps8`) with
    ZERO `maxHeartbeats` overrides and ZERO AST materialization! -/
private abbrev v183Body := GeneratedVerify.spec_183.rawBytes.drop 3
private abbrev v183C1 := Decode.dropFast 754 v183Body
private abbrev v183C2 := Decode.dropFast 748 v183C1
private abbrev v183C3 := Decode.dropFast 743 v183C2
private abbrev v183C4 := Decode.dropFast 533 v183C3

set_option maxRecDepth 8192 in private theorem v183_br_c1 : brSafeSteps8 0 50 0 v183Body = some (7, v183C1) := rfl
set_option maxRecDepth 8192 in private theorem v183_br_c2 : brSafeSteps8 0 50 7 v183C1 = some (1, v183C2) := rfl
set_option maxRecDepth 8192 in private theorem v183_br_c3 : brSafeSteps8 0 50 1 v183C2 = some (3, v183C3) := rfl
set_option maxRecDepth 8192 in private theorem v183_br_c4 : brSafeSteps8 0 36 3 v183C3 = some (1, v183C4) := rfl
private theorem v183_br_c5 : brSafeSteps 0 6 1 v183C4 = some (0, [0x0b]) := rfl

theorem noEscapeBr_verify_183 :
    ∀ body, Decode.decodeBody GeneratedVerify.spec_183.rawBytes = some body →
      instrsNoEscapeBr 0 body.instrs = true := by
  have hloc : Decode.decodeLocals GeneratedVerify.spec_183.rawBytes = some (58, v183Body) := rfl
  have hsafe : brSafeSteps 0 (8 * 50 + (8 * 50 + (8 * 50 + (8 * 36 + 6)))) 0 v183Body = some (0, [0x0b]) := by
    rw [brSafeSteps_add, ← brSafeSteps8_eq, v183_br_c1]; dsimp only
    rw [brSafeSteps_add, ← brSafeSteps8_eq, v183_br_c2]; dsimp only
    rw [brSafeSteps_add, ← brSafeSteps8_eq, v183_br_c3]; dsimp only
    rw [brSafeSteps_add, ← brSafeSteps8_eq, v183_br_c4]; dsimp only
    exact v183_br_c5
  exact noEscapeBr_of_decodeBody hloc hsafe

end Proofs.VerifyProfile
