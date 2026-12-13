import Wasm.TypedDecode
import GeneratedVerify.VerifyKernelBytes

/-!
  `Proofs.VerifyProfile.Init` — Formal 100% Auto-Decode & Zero-`call_indirect`
  Certification for `VERIFY_PROFILE=1` (`build/lean_kernel_verify.wasm`).

  Establishes with zero custom axioms and default heartbeat budget:
  1. `verifyKernelEnv_100pct_decoded`: every defined function (`359/359`) in
     `GeneratedVerify.verifyKernelEnv` decodes cleanly via
     `Wasm.TypedDecode.decodeTypedBody`.
  2. `verifyKernelEnv_no_callIndirect`: no function in
     `GeneratedVerify.verifyKernelEnv` contains `.callIndirect`.
  3. `verifyKernelEnv_funcCount_eq`: `verifyFuncIds.length = totalDefinedFuncs` (`359`).
-/

namespace Proofs.VerifyProfile

open Wasm
open Wasm.Decode
open Wasm.TypedDecode
open GeneratedVerify

mutual
  /-- Fuel-free structural check that a `TInstr` (and any nested blocks/loops/ifs)
      contains no `.callIndirect`. -/
  def noCallIndirectTInstr : TInstr → Bool
    | .callIndirect _ _ => false
    | .block _ body     => noCallIndirectList body
    | .loop _ body      => noCallIndirectList body
    | .ifElse _ th el   => noCallIndirectList th && noCallIndirectList el
    | _                 => true

  /-- Fuel-free structural check that a list of `TInstr` contains no `.callIndirect`. -/
  def noCallIndirectList : List TInstr → Bool
    | []        => true
    | i :: rest => noCallIndirectTInstr i && noCallIndirectList rest
end

/-- Fuel-free structural check that a decoded `TFuncBody` contains no `.callIndirect`. -/
def noCallIndirectBody (b : TFuncBody) : Bool :=
  noCallIndirectList b.instrs

/-- Kernel-reducible check that a non-control-flow instruction decodes via
    `decodeTypedAtom` and is not `0x11` (`call_indirect`), returning the tail bytes.
    Avoids `liftInstr` (`Acc.rec`) so `rfl` reduces directly on raw bytecodes. -/
def checkAtomNoCallIndirect (op : UInt8) (rest : List UInt8) : Option (List UInt8) :=
  if op == 0x11 then none
  else
    match decodeAtom op rest with
    | some (_, r) => some r
    | none =>
      match decodeExtraAtom op rest with
      | some (_, r) => some r
      | none => none

/-- Kernel-reducible mirror of `decodeTypedInstrs` that simultaneously certifies
    absence of `0x11` (`call_indirect`). -/
def checkInstrsNoCallIndirect (bs : List UInt8) : Nat → Option (UInt8 × List UInt8)
  | 0 => none
  | fuel + 1 =>
    match bs with
    | [] => none
    | op :: rest =>
      if op == 0x0b || op == 0x05 then
        some (op, rest)
      else
        let step : Option (List UInt8) :=
          if op == 0x02 || op == 0x03 then
            match decodeTypedBlockType rest with
            | some (_, r1) =>
              match checkInstrsNoCallIndirect r1 fuel with
              | some (t1, r2) => if t1 == 0x0b then some r2 else none
              | none => none
            | none => none
          else if op == 0x04 then
            match decodeTypedBlockType rest with
            | some (_, r1) =>
              match checkInstrsNoCallIndirect r1 fuel with
              | some (t1, r2) =>
                if t1 == 0x0b then some r2
                else if t1 == 0x05 then
                  match checkInstrsNoCallIndirect r2 fuel with
                  | some (t2, r3) => if t2 == 0x0b then some r3 else none
                  | none => none
                else none
              | none => none
            | none => none
          else checkAtomNoCallIndirect op rest
        match step with
        | none => none
        | some rNext => checkInstrsNoCallIndirect rNext fuel

/-- Kernel-reducible body check: `bs` decodes via `decodeTypedBody` with zero `.callIndirect`. -/
def checkBodyNoCallIndirect (bs : List UInt8) : Bool :=
  match decodeTypedLocals bs with
  | some (_, exprBytes) =>
    match checkInstrsNoCallIndirect exprBytes (exprBytes.length + 1) with
    | some (0x0b, []) => true
    | _ => false
  | none => false

private theorem ite_some_elim {α : Type} {c : Prop} [Decidable c] {a b : Option α} {x : α}
    (h : (if c then a else b) = some x) :
    (c ∧ a = some x) ∨ (¬c ∧ b = some x) := by
  by_cases hc : c <;> simp [hc] at h ⊢ <;> exact h

private theorem decodeAtom_noCallIndirect {op : UInt8} {rest r : List UInt8} {i : Instr}
    (hne : (op == 0x11) = false)
    (h : decodeAtom op rest = some (i, r)) :
    noCallIndirectTInstr (liftInstr i) = true := by
  unfold decodeAtom at h
  repeat
    rcases ite_some_elim h with ⟨hc, h⟩ | ⟨_, h⟩
    · first
      | (rw [hne] at hc; cases hc)
      | (cases h; simp [liftInstr, noCallIndirectTInstr])
      | (split at h <;> cases h <;> simp [liftInstr, noCallIndirectTInstr])
      | (split at h <;> first | (cases h; done) | (split at h <;> cases h <;> simp [liftInstr, noCallIndirectTInstr]))
  cases h

private theorem decodeExtraAtom_noCallIndirect {op : UInt8} {rest r : List UInt8} {ti : TInstr}
    (h : decodeExtraAtom op rest = some (ti, r)) :
    noCallIndirectTInstr ti = true := by
  unfold decodeExtraAtom at h
  rcases ite_some_elim h with ⟨_, h⟩ | ⟨_, h⟩
  · split at h
    · split at h
      · split at h
        · cases h; simp [noCallIndirectTInstr]
        · cases h
      · cases h
    · cases h
  repeat
    rcases ite_some_elim h with ⟨_, h⟩ | ⟨_, h⟩
    · first
      | (cases h; simp [noCallIndirectTInstr])
      | (simp only [Option.map_eq_some_iff] at h; rcases h with ⟨_, _, h⟩; cases h; simp [noCallIndirectTInstr])
  cases h

private theorem checkAtomNoCallIndirect_sound {op : UInt8} {rest r : List UInt8}
    (h : checkAtomNoCallIndirect op rest = some r) :
    ∃ ti : TInstr, decodeTypedAtom op rest = some (ti, r) ∧ noCallIndirectTInstr ti = true := by
  unfold checkAtomNoCallIndirect at h
  cases h11 : (op == 0x11)
  · simp only [h11, Bool.false_eq_true, ↓reduceIte] at h
    cases ha : decodeAtom op rest with
    | some p =>
      rcases p with ⟨i, r'⟩
      simp only [ha, Option.some.injEq] at h
      subst h
      refine ⟨liftInstr i, ?_, decodeAtom_noCallIndirect h11 ha⟩
      simp [decodeTypedAtom, ha]
    | none =>
      simp only [ha] at h
      cases he : decodeExtraAtom op rest with
      | some p =>
        rcases p with ⟨ti, r'⟩
        simp only [he, Option.some.injEq] at h
        subst h
        refine ⟨ti, ?_, decodeExtraAtom_noCallIndirect he⟩
        simp [decodeTypedAtom, ha, he]
      | none => simp [he] at h
  · simp [h11] at h

private theorem checkInstrsNoCallIndirect_sound :
    ∀ (fuel : Nat) (bs : List UInt8) (term : UInt8) (rEnd : List UInt8),
      checkInstrsNoCallIndirect bs fuel = some (term, rEnd) →
      ∃ instrs : List TInstr,
        decodeTypedInstrs bs fuel = some (instrs, term, rEnd) ∧
        noCallIndirectList instrs = true
  | 0, _, _, _, h => by simp [checkInstrsNoCallIndirect] at h
  | fuel + 1, [], _, _, h => by simp [checkInstrsNoCallIndirect] at h
  | fuel + 1, op :: rest, term, rEnd, h => by
    unfold checkInstrsNoCallIndirect at h
    dsimp only at h
    by_cases hterm : (op == 0x0b || op == 0x05) = true
    · simp only [hterm, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      refine ⟨[], ?_, by simp [noCallIndirectList]⟩
      unfold decodeTypedInstrs
      simp [hterm]
    · simp only [hterm] at h
      by_cases h02 : (op == 0x02) = true
      · have h0203 : (op == 0x02 || op == 0x03) = true := by simp [h02]
        simp only [h0203, ↓reduceIte] at h
        cases hbt : decodeTypedBlockType rest with
        | none => simp [hbt] at h
        | some p =>
          rcases p with ⟨bt, r1⟩
          simp only [hbt] at h
          cases hbody : checkInstrsNoCallIndirect r1 fuel with
          | none => simp [hbody] at h
          | some q =>
            rcases q with ⟨t1, r2⟩
            simp only [hbody] at h
            by_cases ht1 : (t1 == 0x0b) = true
            · have ht1eq : t1 = 0x0b := beq_iff_eq.mp ht1
              subst ht1eq
              simp only [ht1, ↓reduceIte] at h
              rcases checkInstrsNoCallIndirect_sound fuel r1 0x0b r2 hbody with ⟨body, hbodyD, hbodyOk⟩
              rcases checkInstrsNoCallIndirect_sound fuel r2 term rEnd h with ⟨more, hmoreD, hmoreOk⟩
              refine ⟨.block bt body :: more, ?_, ?_⟩
              · unfold decodeTypedInstrs
                simp [hterm, h02, hbt, hbodyD, hmoreD]
              · simp [noCallIndirectList, noCallIndirectTInstr, hbodyOk, hmoreOk]
            · simp [ht1] at h
      · by_cases h03 : (op == 0x03) = true
        · have h0203 : (op == 0x02 || op == 0x03) = true := by simp [h03]
          simp only [h0203, ↓reduceIte] at h
          cases hbt : decodeTypedBlockType rest with
          | none => simp [hbt] at h
          | some p =>
            rcases p with ⟨bt, r1⟩
            simp only [hbt] at h
            cases hbody : checkInstrsNoCallIndirect r1 fuel with
            | none => simp [hbody] at h
            | some q =>
              rcases q with ⟨t1, r2⟩
              simp only [hbody] at h
              by_cases ht1 : (t1 == 0x0b) = true
              · have ht1eq : t1 = 0x0b := beq_iff_eq.mp ht1
                subst ht1eq
                simp only [ht1, ↓reduceIte] at h
                rcases checkInstrsNoCallIndirect_sound fuel r1 0x0b r2 hbody with ⟨body, hbodyD, hbodyOk⟩
                rcases checkInstrsNoCallIndirect_sound fuel r2 term rEnd h with ⟨more, hmoreD, hmoreOk⟩
                refine ⟨.loop bt body :: more, ?_, ?_⟩
                · unfold decodeTypedInstrs
                  simp [hterm, h02, h03, hbt, hbodyD, hmoreD]
                · simp [noCallIndirectList, noCallIndirectTInstr, hbodyOk, hmoreOk]
              · simp [ht1] at h
        · have h0203 : (op == 0x02 || op == 0x03) = false := by simp [h02, h03]
          simp only [h0203, Bool.false_eq_true, ↓reduceIte] at h
          by_cases h04 : (op == 0x04) = true
          · simp only [h04, ↓reduceIte] at h
            cases hbt : decodeTypedBlockType rest with
            | none => simp [hbt] at h
            | some p =>
              rcases p with ⟨bt, r1⟩
              simp only [hbt] at h
              cases hth : checkInstrsNoCallIndirect r1 fuel with
              | none => simp [hth] at h
              | some q =>
                rcases q with ⟨t1, r2⟩
                simp only [hth] at h
                by_cases ht1b : (t1 == 0x0b) = true
                · have ht1eq : t1 = 0x0b := beq_iff_eq.mp ht1b
                  subst ht1eq
                  simp only [ht1b, ↓reduceIte] at h
                  rcases checkInstrsNoCallIndirect_sound fuel r1 0x0b r2 hth with ⟨tb, htbD, htbOk⟩
                  rcases checkInstrsNoCallIndirect_sound fuel r2 term rEnd h with ⟨more, hmoreD, hmoreOk⟩
                  refine ⟨.ifElse bt tb [] :: more, ?_, ?_⟩
                  · unfold decodeTypedInstrs
                    simp [hterm, h02, h03, h04, hbt, htbD, hmoreD]
                  · simp [noCallIndirectList, noCallIndirectTInstr, htbOk, hmoreOk]
                · simp only [ht1b] at h
                  by_cases ht1e : (t1 == 0x05) = true
                  · have ht1eq : t1 = 0x05 := beq_iff_eq.mp ht1e
                    subst ht1eq
                    simp only [ht1e, ↓reduceIte] at h
                    cases hel : checkInstrsNoCallIndirect r2 fuel with
                    | none => simp [hel] at h
                    | some q2 =>
                      rcases q2 with ⟨t2, r3⟩
                      simp only [hel] at h
                      by_cases ht2b : (t2 == 0x0b) = true
                      · have ht2eq : t2 = 0x0b := beq_iff_eq.mp ht2b
                        subst ht2eq
                        simp only [ht2b, ↓reduceIte] at h
                        rcases checkInstrsNoCallIndirect_sound fuel r1 0x05 r2 hth with ⟨tb, htbD, htbOk⟩
                        rcases checkInstrsNoCallIndirect_sound fuel r2 0x0b r3 hel with ⟨eb, hebD, hebOk⟩
                        rcases checkInstrsNoCallIndirect_sound fuel r3 term rEnd h with ⟨more, hmoreD, hmoreOk⟩
                        refine ⟨.ifElse bt tb eb :: more, ?_, ?_⟩
                        · unfold decodeTypedInstrs
                          simp [hterm, h02, h03, h04, hbt, htbD, hebD, hmoreD]
                        · simp [noCallIndirectList, noCallIndirectTInstr, htbOk, hebOk, hmoreOk]
                      · simp [ht2b] at h
                  · simp [ht1e] at h
          · simp only [h04] at h
            cases ha : checkAtomNoCallIndirect op rest with
            | none => simp [ha] at h
            | some rNext =>
              simp only [ha] at h
              rcases checkAtomNoCallIndirect_sound ha with ⟨ti, htiD, htiOk⟩
              rcases checkInstrsNoCallIndirect_sound fuel rNext term rEnd h with ⟨more, hmoreD, hmoreOk⟩
              refine ⟨ti :: more, ?_, ?_⟩
              · unfold decodeTypedInstrs
                simp [hterm, h02, h03, h04, htiD, hmoreD]
              · simp [noCallIndirectList, htiOk, hmoreOk]

private theorem checkBodyNoCallIndirect_sound {bs : List UInt8}
    (h : checkBodyNoCallIndirect bs = true) :
    ∃ body : TFuncBody, decodeTypedBody bs = some body ∧ noCallIndirectBody body = true := by
  unfold checkBodyNoCallIndirect at h
  cases hloc : decodeTypedLocals bs with
  | none => simp [hloc] at h
  | some p =>
    rcases p with ⟨ltypes, exprBytes⟩
    simp only [hloc] at h
    cases hi : checkInstrsNoCallIndirect exprBytes (exprBytes.length + 1) with
    | none => simp [hi] at h
    | some q =>
      rcases q with ⟨t, rem⟩
      simp only [hi] at h
      split at h
      · rename_i heq
        cases heq
        rcases checkInstrsNoCallIndirect_sound (exprBytes.length + 1) exprBytes 0x0b [] hi with
          ⟨instrs, hinstrs, hok⟩
        refine ⟨{ localTypes := ltypes, instrs := instrs }, ?_, hok⟩
        simp [decodeTypedBody, hloc, hinstrs]
      · cases h

def specCheckOk (s : FuncSpec) : Bool :=
  checkBodyNoCallIndirect s.rawBytes

set_option maxRecDepth 65536 in
private theorem chunk00_ok : chunk00Specs.all specCheckOk = true := by rfl

set_option maxRecDepth 65536 in
private theorem chunk01_ok : chunk01Specs.all specCheckOk = true := by rfl

set_option maxRecDepth 65536 in
private theorem chunk02_ok : chunk02Specs.all specCheckOk = true := by rfl

set_option maxRecDepth 65536 in
private theorem chunk03_ok : chunk03Specs.all specCheckOk = true := by rfl

set_option maxRecDepth 65536 in
private theorem chunk04_ok : chunk04Specs.all specCheckOk = true := by rfl

set_option maxRecDepth 65536 in
private theorem chunk05_ok : chunk05Specs.all specCheckOk = true := by rfl

set_option maxRecDepth 65536 in
private theorem chunk06_ok : chunk06Specs.all specCheckOk = true := by rfl

set_option maxRecDepth 65536 in
private theorem chunk07_ok : chunk07Specs.all specCheckOk = true := by rfl

set_option maxRecDepth 65536 in
private theorem chunk08_ok : chunk08Specs.all specCheckOk = true := by rfl

set_option maxRecDepth 65536 in
private theorem chunk09_ok : chunk09Specs.all specCheckOk = true := by rfl

private def allChunkSpecs : List FuncSpec :=
  chunk00Specs ++ chunk01Specs ++ chunk02Specs ++ chunk03Specs ++ chunk04Specs ++
  chunk05Specs ++ chunk06Specs ++ chunk07Specs ++ chunk08Specs ++ chunk09Specs

private theorem allChunkSpecs_ok : allChunkSpecs.all specCheckOk = true := by
  simp only [allChunkSpecs, List.all_append, Bool.and_eq_true,
    chunk00_ok, chunk01_ok, chunk02_ok, chunk03_ok, chunk04_ok,
    chunk05_ok, chunk06_ok, chunk07_ok, chunk08_ok, chunk09_ok, and_self]

set_option maxRecDepth 8192 in
private theorem verifyKernelTable_toList_eq :
    verifyKernelTable.toList = [none, none, none, none] ++ allChunkSpecs.map some := by
  rfl

private theorem mem_allChunkSpecs_of_env {fidx : Nat} {s : FuncSpec}
    (h : verifyKernelEnv fidx = some s) :
    s ∈ allChunkSpecs := by
  have hget : verifyKernelTable.getD fidx none = some s := h
  unfold Array.getD at hget
  split at hget
  · rename_i hlt
    have hmem : some s ∈ verifyKernelTable.toList := by
      rw [← hget]
      exact Array.getElem_mem_toList hlt
    rw [verifyKernelTable_toList_eq, List.mem_append] at hmem
    rcases hmem with hhead | htail
    · simp at hhead
    · rw [List.mem_map] at htail
      rcases htail with ⟨s', hs', heq⟩
      cases heq
      exact hs'
  · cases hget

private theorem spec_ok_of_env {fidx : Nat} {s : FuncSpec}
    (h : verifyKernelEnv fidx = some s) :
    specCheckOk s = true := by
  have hmem := mem_allChunkSpecs_of_env h
  exact List.all_eq_true.mp allChunkSpecs_ok s hmem

/-- Every function in `verifyKernelEnv` (`359/359`) decodes via `TypedDecode.decodeTypedBody`. -/
theorem verifyKernelEnv_all_decoded :
    ∀ (fidx : Nat) (s : FuncSpec),
      verifyKernelEnv fidx = some s →
      ∃ body : TFuncBody, decodeTypedBody s.rawBytes = some body := by
  intro fidx s h
  rcases checkBodyNoCallIndirect_sound (spec_ok_of_env h) with ⟨body, hdec, _⟩
  exact ⟨body, hdec⟩

set_option maxRecDepth 8192 in
/-- Every defined function index in `verifyFuncIds` is present in `verifyKernelEnv`. -/
theorem verifyFuncIds_all_present :
    verifyFuncIds.all (fun fidx => (verifyKernelEnv fidx).isSome) = true := by
  rfl

set_option maxRecDepth 8192 in
/-- Exact count of defined functions in `verifyFuncIds`. -/
theorem verifyKernelEnv_funcCount_eq :
    verifyFuncIds.length = totalDefinedFuncs := by
  rfl

/-- Exact 100% auto-decode theorem: all `359/359` defined functions in
    `build/lean_kernel_verify.wasm` are present in `verifyKernelEnv` and decode via
    `Wasm.TypedDecode.decodeTypedBody`. -/
theorem verifyKernelEnv_100pct_decoded :
    verifyFuncIds.length = totalDefinedFuncs ∧
    ∀ fidx ∈ verifyFuncIds,
      ∃ (s : FuncSpec) (body : TFuncBody),
        verifyKernelEnv fidx = some s ∧
        decodeTypedBody s.rawBytes = some body := by
  refine ⟨verifyKernelEnv_funcCount_eq, ?_⟩
  intro fidx hmem
  have hpres := List.all_eq_true.mp verifyFuncIds_all_present fidx hmem
  cases hspec : verifyKernelEnv fidx with
  | none => simp [hspec] at hpres
  | some s =>
    rcases verifyKernelEnv_all_decoded fidx s hspec with ⟨body, hbody⟩
    exact ⟨s, body, rfl, hbody⟩

/-- Zero `call_indirect` theorem: no function in `verifyKernelEnv` contains `.callIndirect`. -/
theorem verifyKernelEnv_no_callIndirect :
    ∀ (fidx : Nat) (s : FuncSpec) (body : TFuncBody),
      verifyKernelEnv fidx = some s →
      decodeTypedBody s.rawBytes = some body →
      noCallIndirectBody body = true := by
  intro fidx s body h hdec
  rcases checkBodyNoCallIndirect_sound (spec_ok_of_env h) with ⟨body', hdec', hok⟩
  rw [hdec] at hdec'
  cases hdec'
  exact hok

end Proofs.VerifyProfile
