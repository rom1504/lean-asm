import Wasm.Hoare
import Wasm.VCG
import Proofs.InferAppBinder.TypingLemmas

/-!
  `Proofs.InferAppBinder.PWP` — Partial Weakest Precondition (`PWP`) over `Wasm.byteEvalInstrs`
  and Pure Mathematical Typing Lemmas for Multi-Argument `App` and Multi-Binder `Lam`/`ForallE` Spines.

  `PWP env instrs st Q` states that for ANY fuel, if `byteEvalInstrs env fuel instrs st = .ok c st'`,
  then `Q c st'`. Every total `WasmWP` implies `PWP` in one line via `WasmWP.partial_sound`, and
  `.loop` admits an elementary fuel-induction invariant rule (`pwp_loop`) requiring no termination measure.
-/

namespace Proofs.InferAppBinder

open Wasm Wasm.Hoare Wasm.VCG Spec Proofs.SubstAbstract

/-! ## Section 1: Partial Weakest Precondition (`PWP`) -/

/-- Fuel-polymorphic partial correctness predicate over `byteEvalInstrs`. -/
def PWP (env : ModuleEnv) (instrs : List Instr) (st : ByteState) (Q : CtrlPred) : Prop :=
  ∀ fuel c st', byteEvalInstrs env fuel instrs st = .ok c st' → Q c st'

/-- Partial-correctness Hoare triple. -/
def PartialTriple (env : ModuleEnv) (P : StatePred) (instrs : List Instr) (Q : CtrlPred) : Prop :=
  ∀ st, P st → PWP env instrs st Q

/-- Every total-correctness `WasmWP` immediately yields `PWP`. -/
theorem PWP.of_wp {env is st Q} (h : WasmWP env is st Q) : PWP env is st Q :=
  fun _ _ _ hev => h.partial_sound hev

theorem PWP.weaken {env is st Q1 Q2} (h : PWP env is st Q1)
    (himp : ∀ c st', Q1 c st' → Q2 c st') : PWP env is st Q2 :=
  fun fuel c st' hev => himp c st' (h fuel c st' hev)

theorem pwp_nil {env st Q} (h : Q .normal st) : PWP env [] st Q := by
  intro fuel c st' hev
  cases fuel with
  | zero => simp [byteEvalInstrs] at hev
  | succ f =>
    simp [byteEvalInstrs] at hev
    obtain ⟨rfl, rfl⟩ := hev; exact h

theorem pwp_seq {env is1 is2 st Q}
    (h : PWP env is1 st (fun c st1 =>
      match c with
      | .normal => PWP env is2 st1 Q
      | .br d => Q (.br d) st1
      | .ret => Q .ret st1)) :
    PWP env (is1 ++ is2) st Q := by
  induction is1 generalizing st with
  | nil =>
    intro fuel c st' hev
    have h0 := h 1 .normal st (by simp [byteEvalInstrs])
    exact h0 fuel c st' hev
  | cons i rest ih =>
    intro fuel c st' hev
    cases fuel with
    | zero => simp [byteEvalInstrs] at hev
    | succ f =>
      simp only [List.cons_append, byteEvalInstrs] at hev
      cases h1 : byteEvalInstr env f i st with
      | trap msg => rw [h1] at hev; cases hev
      | ok c1 st1 =>
        rw [h1] at hev
        cases c1 with
        | normal =>
          have hRest : PWP env rest st1 (fun c st2 =>
              match c with
              | .normal => PWP env is2 st2 Q
              | .br d => Q (.br d) st2
              | .ret => Q .ret st2) := by
            intro fuel2 c2 st2 hev2
            have hMono := byteEvalInstr_mono h1 (Nat.le_max_left f fuel2)
            have hMono2 := byteEvalInstrs_mono hev2 (Nat.le_max_right f fuel2)
            exact h (Nat.max f fuel2 + 1) c2 st2 (by simp [byteEvalInstrs, hMono, hMono2])
          exact ih hRest f c st' hev
        | br d =>
          cases hev
          exact h (f + 1) (.br d) st' (by simp [byteEvalInstrs, h1])
        | ret =>
          cases hev
          exact h (f + 1) .ret st' (by simp [byteEvalInstrs, h1])

theorem pwp_cons_step {env i is st st1 Q}
    (hstep : ∀ f, byteEvalInstr env (f + 1) i st = .ok .normal st1)
    (hcont : PWP env is st1 Q) :
    PWP env (i :: is) st Q := by
  intro fuel c st' hev
  cases fuel with
  | zero => simp [byteEvalInstrs] at hev
  | succ f =>
    cases f with
    | zero => simp [byteEvalInstrs, byteEvalInstr] at hev
    | succ f' =>
      simp only [byteEvalInstrs, hstep f'] at hev
      exact hcont (f' + 1) c st' hev

theorem pwp_i32Const {env v is locals globals mem stack Q}
    (h : PWP env is ⟨locals, globals, mem, v :: stack⟩ Q) :
    PWP env (.i32Const v :: is) ⟨locals, globals, mem, stack⟩ Q :=
  pwp_cons_step (fun _ => rfl) h

theorem pwp_localGet {env idx is locals globals mem stack Q}
    (h : PWP env is ⟨locals, globals, mem, locals idx :: stack⟩ Q) :
    PWP env (.localGet idx :: is) ⟨locals, globals, mem, stack⟩ Q :=
  pwp_cons_step (fun _ => rfl) h

theorem pwp_localSet {env idx is locals globals mem v rest Q}
    (h : PWP env is ⟨setAt locals idx v, globals, mem, rest⟩ Q) :
    PWP env (.localSet idx :: is) ⟨locals, globals, mem, v :: rest⟩ Q :=
  pwp_cons_step (fun _ => rfl) h

theorem pwp_globalGet {env idx is locals globals mem stack Q}
    (h : PWP env is ⟨locals, globals, mem, globals idx :: stack⟩ Q) :
    PWP env (.globalGet idx :: is) ⟨locals, globals, mem, stack⟩ Q :=
  pwp_cons_step (fun _ => rfl) h

theorem pwp_globalSet {env idx is locals globals mem v rest Q}
    (h : PWP env is ⟨locals, setAt globals idx v, mem, rest⟩ Q) :
    PWP env (.globalSet idx :: is) ⟨locals, globals, mem, v :: rest⟩ Q :=
  pwp_cons_step (fun _ => rfl) h

theorem pwp_select {env is locals globals mem c v2 v1 rest Q}
    (h : PWP env is ⟨locals, globals, mem, (if c != 0 then v1 else v2) :: rest⟩ Q) :
    PWP env (.select :: is) ⟨locals, globals, mem, c :: v2 :: v1 :: rest⟩ Q :=
  pwp_cons_step (fun _ => rfl) h

theorem pwp_i32Eqz {env is locals globals mem a rest Q}
    (h : PWP env is ⟨locals, globals, mem, boolToU32 (a == 0) :: rest⟩ Q) :
    PWP env (.i32Eqz :: is) ⟨locals, globals, mem, a :: rest⟩ Q :=
  pwp_cons_step (fun _ => rfl) h

theorem pwp_i32Eq {env is locals globals mem a b rest Q}
    (h : PWP env is ⟨locals, globals, mem, boolToU32 (a == b) :: rest⟩ Q) :
    PWP env (.i32Eq :: is) ⟨locals, globals, mem, b :: a :: rest⟩ Q :=
  pwp_cons_step (fun _ => rfl) h

theorem pwp_i32Ne {env is locals globals mem a b rest Q}
    (h : PWP env is ⟨locals, globals, mem, boolToU32 (a != b) :: rest⟩ Q) :
    PWP env (.i32Ne :: is) ⟨locals, globals, mem, b :: a :: rest⟩ Q :=
  pwp_cons_step (fun _ => rfl) h

theorem pwp_i32LtS {env is locals globals mem a b rest Q}
    (h : PWP env is ⟨locals, globals, mem, boolToU32 (decide (toInt32 a < toInt32 b)) :: rest⟩ Q) :
    PWP env (.i32LtS :: is) ⟨locals, globals, mem, b :: a :: rest⟩ Q :=
  pwp_cons_step (fun _ => rfl) h

theorem pwp_i32GtU {env is locals globals mem a b rest Q}
    (h : PWP env is ⟨locals, globals, mem, boolToU32 (a > b) :: rest⟩ Q) :
    PWP env (.i32GtU :: is) ⟨locals, globals, mem, b :: a :: rest⟩ Q :=
  pwp_cons_step (fun _ => rfl) h

theorem pwp_i32GeU {env is locals globals mem a b rest Q}
    (h : PWP env is ⟨locals, globals, mem, boolToU32 (a ≥ b) :: rest⟩ Q) :
    PWP env (.i32GeU :: is) ⟨locals, globals, mem, b :: a :: rest⟩ Q :=
  pwp_cons_step (fun _ => rfl) h

theorem pwp_i32LeU {env is locals globals mem a b rest Q}
    (h : PWP env is ⟨locals, globals, mem, boolToU32 (a ≤ b) :: rest⟩ Q) :
    PWP env (.i32LeU :: is) ⟨locals, globals, mem, b :: a :: rest⟩ Q :=
  pwp_cons_step (fun _ => rfl) h

theorem pwp_i32Add {env is locals globals mem a b rest Q}
    (h : PWP env is ⟨locals, globals, mem, (a + b) :: rest⟩ Q) :
    PWP env (.i32Add :: is) ⟨locals, globals, mem, b :: a :: rest⟩ Q :=
  pwp_cons_step (fun _ => rfl) h

theorem pwp_i32Sub {env is locals globals mem a b rest Q}
    (h : PWP env is ⟨locals, globals, mem, (a - b) :: rest⟩ Q) :
    PWP env (.i32Sub :: is) ⟨locals, globals, mem, b :: a :: rest⟩ Q :=
  pwp_cons_step (fun _ => rfl) h

theorem pwp_i32And {env is locals globals mem a b rest Q}
    (h : PWP env is ⟨locals, globals, mem, (a &&& b) :: rest⟩ Q) :
    PWP env (.i32And :: is) ⟨locals, globals, mem, b :: a :: rest⟩ Q :=
  pwp_cons_step (fun _ => rfl) h

theorem pwp_i32Or {env is locals globals mem a b rest Q}
    (h : PWP env is ⟨locals, globals, mem, (a ||| b) :: rest⟩ Q) :
    PWP env (.i32Or :: is) ⟨locals, globals, mem, b :: a :: rest⟩ Q :=
  pwp_cons_step (fun _ => rfl) h

theorem pwp_i32Shl {env is locals globals mem} {a b : UInt32} {rest Q}
    (h : PWP env is ⟨locals, globals, mem, (a <<< (b &&& 31)) :: rest⟩ Q) :
    PWP env (.i32Shl :: is) ⟨locals, globals, mem, b :: a :: rest⟩ Q :=
  pwp_cons_step (fun _ => rfl) h

theorem pwp_ret {env is st Q} (h : Q .ret st) : PWP env (.ret :: is) st Q := by
  intro fuel c st' hev
  cases fuel with
  | zero => simp [byteEvalInstrs] at hev
  | succ f =>
    cases f <;> simp [byteEvalInstrs, byteEvalInstr] at hev
    obtain ⟨rfl, rfl⟩ := hev; exact h

theorem pwp_br {env d is st Q} (h : Q (.br d) st) : PWP env (.br d :: is) st Q := by
  intro fuel c st' hev
  cases fuel with
  | zero => simp [byteEvalInstrs] at hev
  | succ f =>
    cases f <;> simp [byteEvalInstrs, byteEvalInstr] at hev
    obtain ⟨rfl, rfl⟩ := hev; exact h

theorem pwp_brIf {env d is locals globals mem cond rest Q}
    (ht : (cond != 0) = true → Q (.br d) ⟨locals, globals, mem, rest⟩)
    (hf : (cond != 0) = false → PWP env is ⟨locals, globals, mem, rest⟩ Q) :
    PWP env (.brIf d :: is) ⟨locals, globals, mem, cond :: rest⟩ Q := by
  intro fuel c st' hev
  cases fuel with
  | zero => simp [byteEvalInstrs] at hev
  | succ f =>
    cases f with
    | zero => simp [byteEvalInstrs, byteEvalInstr] at hev
    | succ f' =>
      simp only [byteEvalInstrs, byteEvalInstr] at hev
      by_cases hc : (cond != 0) = true
      · simp only [hc, ↓reduceIte] at hev
        cases hev; exact ht hc
      · have hcf : (cond != 0) = false := Bool.eq_false_iff.mpr hc
        simp only [hcf, Bool.false_eq_true, ↓reduceIte] at hev
        exact hf hcf (f' + 1) c st' hev

theorem pwp_block {env bt body is st Q}
    (hbody : PWP env body st (fun c st1 =>
      match c with
      | .normal => PWP env is st1 Q
      | .br 0 => PWP env is st1 Q
      | .br (d + 1) => Q (.br d) st1
      | .ret => Q .ret st1)) :
    PWP env (.block bt body :: is) st Q := by
  intro fuel c st' hev
  cases fuel with
  | zero => simp [byteEvalInstrs] at hev
  | succ f =>
    cases f with
    | zero => simp [byteEvalInstrs, byteEvalInstr] at hev
    | succ f' =>
      simp only [byteEvalInstrs, byteEvalInstr] at hev
      cases h1 : byteEvalInstrs env f' body st with
      | trap msg => rw [h1] at hev; cases hev
      | ok c1 st1 =>
        rw [h1] at hev
        have hq := hbody f' c1 st1 h1
        cases c1 with
        | normal => exact hq (f' + 1) c st' hev
        | br d =>
          cases d with
          | zero => exact hq (f' + 1) c st' hev
          | succ d' => cases hev; exact hq
        | ret => cases hev; exact hq

theorem pwp_ifElse {env bt thenB elseB is locals globals mem} {cond : UInt32} {rest Q}
    (ht : (cond != 0) = true → PWP env thenB ⟨locals, globals, mem, rest⟩ (fun c st1 =>
      match c with
      | .normal => PWP env is st1 Q
      | .br 0 => PWP env is st1 Q
      | .br (d + 1) => Q (.br d) st1
      | .ret => Q .ret st1))
    (hf : (cond != 0) = false → PWP env elseB ⟨locals, globals, mem, rest⟩ (fun c st1 =>
      match c with
      | .normal => PWP env is st1 Q
      | .br 0 => PWP env is st1 Q
      | .br (d + 1) => Q (.br d) st1
      | .ret => Q .ret st1)) :
    PWP env (.ifElse bt thenB elseB :: is) ⟨locals, globals, mem, cond :: rest⟩ Q := by
  intro fuel c st' hev
  cases fuel with
  | zero => simp [byteEvalInstrs] at hev
  | succ f =>
    cases f with
    | zero => simp [byteEvalInstrs, byteEvalInstr] at hev
    | succ f' =>
      simp only [byteEvalInstrs, byteEvalInstr] at hev
      by_cases hc : (cond != 0) = true
      · simp only [hc, ↓reduceIte] at hev
        cases h1 : byteEvalInstrs env f' thenB ⟨locals, globals, mem, rest⟩ with
        | trap msg => rw [h1] at hev; cases hev
        | ok c1 st1 =>
          rw [h1] at hev
          have hq := ht hc f' c1 st1 h1
          cases c1 with
          | normal => exact hq (f' + 1) c st' hev
          | br d =>
            cases d with
            | zero => exact hq (f' + 1) c st' hev
            | succ d' => cases hev; exact hq
          | ret => cases hev; exact hq
      · have hcf : (cond != 0) = false := Bool.eq_false_iff.mpr hc
        simp only [hcf, Bool.false_eq_true, ↓reduceIte] at hev
        cases h1 : byteEvalInstrs env f' elseB ⟨locals, globals, mem, rest⟩ with
        | trap msg => rw [h1] at hev; cases hev
        | ok c1 st1 =>
          rw [h1] at hev
          have hq := hf hcf f' c1 st1 h1
          cases c1 with
          | normal => exact hq (f' + 1) c st' hev
          | br d =>
            cases d with
            | zero => exact hq (f' + 1) c st' hev
            | succ d' => cases hev; exact hq
          | ret => cases hev; exact hq

/-- Partial-correctness loop rule: requires ONLY a loop invariant `Inv` (no termination measure!). -/
theorem pwp_loop {env bt body is st Q}
    (Inv : StatePred) (hinit : Inv st)
    (hbody : ∀ s, Inv s → PWP env body s (fun c s' =>
      match c with
      | .normal => PWP env is s' Q
      | .br 0 => Inv s'
      | .br (d + 1) => Q (.br d) s'
      | .ret => Q .ret s')) :
    PWP env (.loop bt body :: is) st Q := by
  have hloop : ∀ fuel s, Inv s →
      ∀ c st', byteEvalInstr env fuel (.loop bt body) s = .ok c st' →
        match c with
        | .normal => PWP env is st' Q
        | .br d => Q (.br d) st'
        | .ret => Q .ret st' := by
    intro fuel
    induction fuel with
    | zero => intro _ _ _ _ hev; simp [byteEvalInstr] at hev
    | succ f ih =>
      intro s hInv c st' hev
      simp only [byteEvalInstr] at hev
      cases h1 : byteEvalInstrs env f body s with
      | trap msg => rw [h1] at hev; cases hev
      | ok c1 st1 =>
        rw [h1] at hev
        have hq := hbody s hInv f c1 st1 h1
        cases c1 with
        | normal => cases hev; exact hq
        | br d =>
          cases d with
          | zero => exact ih st1 hq c st' hev
          | succ d' => cases hev; exact hq
        | ret => cases hev; exact hq
  intro fuel c st' hev
  cases fuel with
  | zero => simp [byteEvalInstrs] at hev
  | succ f =>
    simp only [byteEvalInstrs] at hev
    cases h1 : byteEvalInstr env f (.loop bt body) st with
    | trap msg => rw [h1] at hev; cases hev
    | ok c1 st1 =>
      rw [h1] at hev
      have hq := hloop f st hinit c1 st1 h1
      cases c1 with
      | normal => exact hq f c st' hev
      | br d => cases hev; exact hq
      | ret => cases hev; exact hq

/-- Partial-correctness memory load rule. -/
theorem pwp_i32Load {env align off is locals globals mem base rest Q}
    (hcont : ∀ addr, effectiveAddr base off = some addr →
      addr.toNat + 4 ≤ mem.sizeBytes →
      PWP env is ⟨locals, globals, mem, mem.read32 addr :: rest⟩ Q) :
    PWP env (.i32Load align off :: is) ⟨locals, globals, mem, base :: rest⟩ Q := by
  intro fuel c st' hev
  cases fuel with
  | zero => simp [byteEvalInstrs] at hev
  | succ f =>
    cases f with
    | zero => simp [byteEvalInstrs, byteEvalInstr] at hev
    | succ f' =>
      simp only [byteEvalInstrs, byteEvalInstr] at hev
      cases heff : effectiveAddr base off with
      | none => rw [heff] at hev; cases hev
      | some addr =>
        rw [heff] at hev
        cases hle : mem.inBounds32 addr with
        | false => simp [ByteMem.load32, hle] at hev
        | true =>
          simp only [ByteMem.load32, hle, ↓reduceIte] at hev
          have hleN : addr.toNat + 4 ≤ mem.sizeBytes := by
            unfold ByteMem.inBounds32 at hle; exact decide_eq_true_eq.mp hle
          exact hcont addr heff hleN (f' + 1) c st' hev

/-- Partial-correctness memory store rule. -/
theorem pwp_i32Store {env align off is locals globals mem base val rest Q}
    (hcont : ∀ addr, effectiveAddr base off = some addr →
      addr.toNat + 4 ≤ mem.sizeBytes →
      PWP env is ⟨locals, globals, write32Raw mem addr val, rest⟩ Q) :
    PWP env (.i32Store align off :: is) ⟨locals, globals, mem, val :: base :: rest⟩ Q := by
  intro fuel c st' hev
  cases fuel with
  | zero => simp [byteEvalInstrs] at hev
  | succ f =>
    cases f with
    | zero => simp [byteEvalInstrs, byteEvalInstr] at hev
    | succ f' =>
      simp only [byteEvalInstrs, byteEvalInstr] at hev
      cases heff : effectiveAddr base off with
      | none => rw [heff] at hev; cases hev
      | some addr =>
        rw [heff] at hev
        cases hle : mem.inBounds32 addr with
        | false => simp [ByteMem.store32, hle] at hev
        | true =>
          simp only [ByteMem.store32, hle, ↓reduceIte] at hev
          have hleN : addr.toNat + 4 ≤ mem.sizeBytes := by
            unfold ByteMem.inBounds32 at hle; exact decide_eq_true_eq.mp hle
          exact hcont addr heff hleN (f' + 1) c st' hev

/-- Partial-correctness function call rule. -/
theorem pwp_call {env fidx spec body is locals globals mem stack args rest Q}
    (henv : env fidx = some spec)
    (hdec : Decode.decodeBody spec.rawBytes = some body)
    (hpop : popArgs spec.numParams stack = some (args, rest))
    (hcallee : PWP env body.instrs ⟨initLocals args, globals, mem, []⟩
      (fun c st1 =>
        (c = .normal ∨ c = .ret) →
        ∀ res, takeResults spec.numResults st1.stack = some res →
          PWP env is ⟨locals, st1.globals, st1.mem, res ++ rest⟩ Q)) :
    PWP env (.call fidx :: is) ⟨locals, globals, mem, stack⟩ Q := by
  intro fuel c st' hev
  cases fuel with
  | zero => simp [byteEvalInstrs] at hev
  | succ f =>
    cases f with
    | zero => simp [byteEvalInstrs, byteEvalInstr] at hev
    | succ f' =>
      simp only [byteEvalInstrs, byteEvalInstr, henv, hdec, hpop] at hev
      cases h1 : byteEvalInstrs env f' body.instrs ⟨initLocals args, globals, mem, []⟩ with
      | trap msg => rw [h1] at hev; cases hev
      | ok c1 st1 =>
        rw [h1] at hev
        cases c1 with
        | br d => simp at hev
        | normal =>
          cases htr : takeResults spec.numResults st1.stack with
          | none => simp [htr] at hev
          | some res =>
            simp only [htr] at hev
            exact hcallee f' .normal st1 h1 (Or.inl rfl) res htr (f' + 1) c st' hev
        | ret =>
          cases htr : takeResults spec.numResults st1.stack with
          | none => simp [htr] at hev
          | some res =>
            simp only [htr] at hev
            exact hcallee f' .ret st1 h1 (Or.inr rfl) res htr (f' + 1) c st' hev

theorem takeResults_one_eq {stk res : List UInt32}
    (h : takeResults 1 stk = some res) : ∃ r, res = [r] := by
  cases stk with
  | nil => simp [takeResults] at h
  | cons x _ => simp [takeResults] at h; exact ⟨x, h.symm⟩

/-- Lift `Proofs.InferAppBinder.PWP` into fuel-bounded `Wasm.Hoare.PWPn` at any fuel `n`. -/
theorem PWP.to_pwpn {env is st Q} (h : PWP env is st Q) (n : Nat) :
    Wasm.Hoare.PWPn env n is st Q :=
  fun f _ => h f

/-- Recover unbounded `Proofs.InferAppBinder.PWP` from `∀ n, Wasm.Hoare.PWPn env n`. -/
theorem pwp_of_forall_pwpn {env is st Q} (h : ∀ n : Nat, Wasm.Hoare.PWPn env n is st Q) :
    PWP env is st Q :=
  fun f => h f f (Nat.le_refl f)

/-- Fuel-decrement `PWPn` call rule with named parameter `rest` matching `Proofs.InferAppBinder.pwp_call`. -/
theorem pwpn_call_n {env n fidx spec body is locals globals mem stack args rest Q}
    (henv : env fidx = some spec)
    (hdec : Decode.decodeBody spec.rawBytes = some body)
    (hpop : popArgs spec.numParams stack = some (args, rest))
    (hcallee : Wasm.Hoare.PWPn env n body.instrs ⟨initLocals args, globals, mem, []⟩
      (fun c st1 =>
        (c = .normal ∨ c = .ret) →
        ∀ res, takeResults spec.numResults st1.stack = some res →
          Wasm.Hoare.PWPn env (n + 1) is ⟨locals, st1.globals, st1.mem, res ++ rest⟩ Q)) :
    Wasm.Hoare.PWPn env (n + 1) (.call fidx :: is) ⟨locals, globals, mem, stack⟩ Q :=
  Wasm.Hoare.pwpn_call_raw henv hdec hpop hcallee

end Proofs.InferAppBinder
