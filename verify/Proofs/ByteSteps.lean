import Wasm.Eval

/-!
  `Proofs.ByteSteps` — Fast, Non-Unfolding 1-Step Inversion Lemmas for `Wasm.byteEvalInstrs`
  over `Wasm.ByteMem`.

  Each lemma peels ONLY the head instruction of `byteEvalInstrs env fuel (i :: is) st = .ok c st'`,
  never unfolding `is`, enabling arbitrary-fuel soundness proofs to elaborate in milliseconds.
-/

namespace Proofs.ByteSteps

open Wasm

theorem effectiveAddr_zero (a : UInt32) : effectiveAddr a 0 = some a := by
  unfold effectiveAddr
  have hlt : (0 : UInt32).toNat + a.toNat < 2 ^ 32 := by
    have h0 : (0 : UInt32).toNat = 0 := rfl
    have h1 : a.toNat < 2 ^ 32 := a.toBitVec.isLt
    omega
  simp only [hlt, ↓reduceIte, UInt32.zero_add]

theorem load32_eq_some_val {m : ByteMem} {a v : UInt32} (h : m.load32 a = some v) :
    v = m.read32 a := by
  unfold ByteMem.load32 at h; split at h <;> cases h; rfl

theorem load8U_eq_some_val {m : ByteMem} {a v : UInt32} (h : m.load8U a = some v) :
    v = (m.read8 a).toUInt32 := by
  unfold ByteMem.load8U at h; split at h <;> cases h; rfl

theorem boolToU32_or (a b : Bool) : (boolToU32 a ||| boolToU32 b) = boolToU32 (a || b) := by
  cases a <;> cases b <;> decide

theorem boolToU32_and (a b : Bool) : (boolToU32 a &&& boolToU32 b) = boolToU32 (a && b) := by
  cases a <;> cases b <;> decide

theorem boolToU32_ne_zero (b : Bool) : (boolToU32 b != 0) = b := by
  cases b <;> decide

theorem step_nil {env f st c st'}
    (h : byteEvalInstrs env f [] st = .ok c st') : c = .normal ∧ st' = st := by
  cases f with
  | zero => simp [byteEvalInstrs] at h
  | succ _ => simp [byteEvalInstrs] at h; exact ⟨h.1.symm, h.2.symm⟩

theorem step_ret {env f is st c st'}
    (h : byteEvalInstrs env f (.ret :: is) st = .ok c st') : c = .ret ∧ st' = st := by
  rcases f with _ | _ | f
  · simp [byteEvalInstrs] at h
  · simp [byteEvalInstrs, byteEvalInstr] at h
  · simp [byteEvalInstrs, byteEvalInstr] at h; exact ⟨h.1.symm, h.2.symm⟩

theorem step_br {env f d is st c st'}
    (h : byteEvalInstrs env f (.br d :: is) st = .ok c st') : c = .br d ∧ st' = st := by
  rcases f with _ | _ | f
  · simp [byteEvalInstrs] at h
  · simp [byteEvalInstrs, byteEvalInstr] at h
  · simp [byteEvalInstrs, byteEvalInstr] at h; exact ⟨h.1.symm, h.2.symm⟩

theorem step_brIf {env f d is locals globals mem cond rest c st'}
    (h : byteEvalInstrs env f (.brIf d :: is) ⟨locals, globals, mem, cond :: rest⟩ = .ok c st') :
    ((cond != 0) = true ∧ c = .br d ∧ st' = ⟨locals, globals, mem, rest⟩) ∨
    ((cond != 0) = false ∧ ∃ f', f' < f ∧ byteEvalInstrs env f' is ⟨locals, globals, mem, rest⟩ = .ok c st') := by
  rcases f with _ | _ | f
  · simp [byteEvalInstrs] at h
  · simp [byteEvalInstrs, byteEvalInstr] at h
  · simp only [byteEvalInstrs, byteEvalInstr] at h
    by_cases hc : (cond != 0) = true
    · rw [hc] at h; simp at h; exact Or.inl ⟨hc, h.1.symm, h.2.symm⟩
    · simp only [Bool.not_eq_true] at hc
      rw [hc] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      exact Or.inr ⟨hc, f + 1, by omega, h⟩

theorem step_localGet {env f idx is locals globals mem stack c st'}
    (h : byteEvalInstrs env f (.localGet idx :: is) ⟨locals, globals, mem, stack⟩ = .ok c st') :
    ∃ f', f' < f ∧ byteEvalInstrs env f' is ⟨locals, globals, mem, locals idx :: stack⟩ = .ok c st' := by
  rcases f with _ | _ | f
  · simp [byteEvalInstrs] at h
  · simp [byteEvalInstrs, byteEvalInstr] at h
  · simp only [byteEvalInstrs, byteEvalInstr] at h; exact ⟨f + 1, by omega, h⟩

theorem step_localSet {env f idx is locals globals mem v rest c st'}
    (h : byteEvalInstrs env f (.localSet idx :: is) ⟨locals, globals, mem, v :: rest⟩ = .ok c st') :
    ∃ f', f' < f ∧ byteEvalInstrs env f' is ⟨setAt locals idx v, globals, mem, rest⟩ = .ok c st' := by
  rcases f with _ | _ | f
  · simp [byteEvalInstrs] at h
  · simp [byteEvalInstrs, byteEvalInstr] at h
  · simp only [byteEvalInstrs, byteEvalInstr] at h; exact ⟨f + 1, by omega, h⟩

theorem step_localTee {env f idx is locals globals mem v rest c st'}
    (h : byteEvalInstrs env f (.localTee idx :: is) ⟨locals, globals, mem, v :: rest⟩ = .ok c st') :
    ∃ f', f' < f ∧ byteEvalInstrs env f' is ⟨setAt locals idx v, globals, mem, v :: rest⟩ = .ok c st' := by
  rcases f with _ | _ | f
  · simp [byteEvalInstrs] at h
  · simp [byteEvalInstrs, byteEvalInstr] at h
  · simp only [byteEvalInstrs, byteEvalInstr] at h; exact ⟨f + 1, by omega, h⟩

theorem step_globalGet {env f idx is locals globals mem stack c st'}
    (h : byteEvalInstrs env f (.globalGet idx :: is) ⟨locals, globals, mem, stack⟩ = .ok c st') :
    ∃ f', f' < f ∧ byteEvalInstrs env f' is ⟨locals, globals, mem, globals idx :: stack⟩ = .ok c st' := by
  rcases f with _ | _ | f
  · simp [byteEvalInstrs] at h
  · simp [byteEvalInstrs, byteEvalInstr] at h
  · simp only [byteEvalInstrs, byteEvalInstr] at h; exact ⟨f + 1, by omega, h⟩

theorem step_globalSet {env f idx is locals globals mem v rest c st'}
    (h : byteEvalInstrs env f (.globalSet idx :: is) ⟨locals, globals, mem, v :: rest⟩ = .ok c st') :
    ∃ f', f' < f ∧ byteEvalInstrs env f' is ⟨locals, setAt globals idx v, mem, rest⟩ = .ok c st' := by
  rcases f with _ | _ | f
  · simp [byteEvalInstrs] at h
  · simp [byteEvalInstrs, byteEvalInstr] at h
  · simp only [byteEvalInstrs, byteEvalInstr] at h; exact ⟨f + 1, by omega, h⟩

theorem step_i32Const {env f v is locals globals mem stack c st'}
    (h : byteEvalInstrs env f (.i32Const v :: is) ⟨locals, globals, mem, stack⟩ = .ok c st') :
    ∃ f', f' < f ∧ byteEvalInstrs env f' is ⟨locals, globals, mem, v :: stack⟩ = .ok c st' := by
  rcases f with _ | _ | f
  · simp [byteEvalInstrs] at h
  · simp [byteEvalInstrs, byteEvalInstr] at h
  · simp only [byteEvalInstrs, byteEvalInstr] at h; exact ⟨f + 1, by omega, h⟩

theorem step_select {env f is locals globals mem cond v2 v1 rest c st'}
    (h : byteEvalInstrs env f (.select :: is) ⟨locals, globals, mem, cond :: v2 :: v1 :: rest⟩ = .ok c st') :
    ∃ f', f' < f ∧ byteEvalInstrs env f' is
      ⟨locals, globals, mem, (if cond != 0 then v1 else v2) :: rest⟩ = .ok c st' := by
  rcases f with _ | _ | f
  · simp [byteEvalInstrs] at h
  · simp [byteEvalInstrs, byteEvalInstr] at h
  · simp only [byteEvalInstrs, byteEvalInstr] at h; exact ⟨f + 1, by omega, h⟩

theorem step_i32Eqz {env f is locals globals mem a rest c st'}
    (h : byteEvalInstrs env f (.i32Eqz :: is) ⟨locals, globals, mem, a :: rest⟩ = .ok c st') :
    ∃ f', f' < f ∧ byteEvalInstrs env f' is ⟨locals, globals, mem, boolToU32 (a == 0) :: rest⟩ = .ok c st' := by
  rcases f with _ | _ | f
  · simp [byteEvalInstrs] at h
  · simp [byteEvalInstrs, byteEvalInstr] at h
  · simp only [byteEvalInstrs, byteEvalInstr] at h; exact ⟨f + 1, by omega, h⟩

theorem step_i32Eq {env f is locals globals mem b a rest c st'}
    (h : byteEvalInstrs env f (.i32Eq :: is) ⟨locals, globals, mem, b :: a :: rest⟩ = .ok c st') :
    ∃ f', f' < f ∧ byteEvalInstrs env f' is ⟨locals, globals, mem, boolToU32 (a == b) :: rest⟩ = .ok c st' := by
  rcases f with _ | _ | f
  · simp [byteEvalInstrs] at h
  · simp [byteEvalInstrs, byteEvalInstr] at h
  · simp only [byteEvalInstrs, byteEvalInstr] at h; exact ⟨f + 1, by omega, h⟩

theorem step_i32Ne {env f is locals globals mem b a rest c st'}
    (h : byteEvalInstrs env f (.i32Ne :: is) ⟨locals, globals, mem, b :: a :: rest⟩ = .ok c st') :
    ∃ f', f' < f ∧ byteEvalInstrs env f' is ⟨locals, globals, mem, boolToU32 (a != b) :: rest⟩ = .ok c st' := by
  rcases f with _ | _ | f
  · simp [byteEvalInstrs] at h
  · simp [byteEvalInstrs, byteEvalInstr] at h
  · simp only [byteEvalInstrs, byteEvalInstr] at h; exact ⟨f + 1, by omega, h⟩

theorem step_i32LtU {env f is locals globals mem b a rest c st'}
    (h : byteEvalInstrs env f (.i32LtU :: is) ⟨locals, globals, mem, b :: a :: rest⟩ = .ok c st') :
    ∃ f', f' < f ∧ byteEvalInstrs env f' is ⟨locals, globals, mem, boolToU32 (a < b) :: rest⟩ = .ok c st' := by
  rcases f with _ | _ | f
  · simp [byteEvalInstrs] at h
  · simp [byteEvalInstrs, byteEvalInstr] at h
  · simp only [byteEvalInstrs, byteEvalInstr] at h; exact ⟨f + 1, by omega, h⟩

theorem step_i32GtU {env f is locals globals mem b a rest c st'}
    (h : byteEvalInstrs env f (.i32GtU :: is) ⟨locals, globals, mem, b :: a :: rest⟩ = .ok c st') :
    ∃ f', f' < f ∧ byteEvalInstrs env f' is ⟨locals, globals, mem, boolToU32 (b < a) :: rest⟩ = .ok c st' := by
  rcases f with _ | _ | f
  · simp [byteEvalInstrs] at h
  · simp [byteEvalInstrs, byteEvalInstr] at h
  · simp only [byteEvalInstrs, byteEvalInstr] at h; exact ⟨f + 1, by omega, h⟩

theorem step_i32LeU {env f is locals globals mem b a rest c st'}
    (h : byteEvalInstrs env f (.i32LeU :: is) ⟨locals, globals, mem, b :: a :: rest⟩ = .ok c st') :
    ∃ f', f' < f ∧ byteEvalInstrs env f' is ⟨locals, globals, mem, boolToU32 (a ≤ b) :: rest⟩ = .ok c st' := by
  rcases f with _ | _ | f
  · simp [byteEvalInstrs] at h
  · simp [byteEvalInstrs, byteEvalInstr] at h
  · simp only [byteEvalInstrs, byteEvalInstr] at h; exact ⟨f + 1, by omega, h⟩

theorem step_i32GeU {env f is locals globals mem b a rest c st'}
    (h : byteEvalInstrs env f (.i32GeU :: is) ⟨locals, globals, mem, b :: a :: rest⟩ = .ok c st') :
    ∃ f', f' < f ∧ byteEvalInstrs env f' is ⟨locals, globals, mem, boolToU32 (b ≤ a) :: rest⟩ = .ok c st' := by
  rcases f with _ | _ | f
  · simp [byteEvalInstrs] at h
  · simp [byteEvalInstrs, byteEvalInstr] at h
  · simp only [byteEvalInstrs, byteEvalInstr] at h; exact ⟨f + 1, by omega, h⟩

theorem step_i32GeS {env f is locals globals mem b a rest c st'}
    (h : byteEvalInstrs env f (.i32GeS :: is) ⟨locals, globals, mem, b :: a :: rest⟩ = .ok c st') :
    ∃ f', f' < f ∧ byteEvalInstrs env f' is
      ⟨locals, globals, mem, boolToU32 (decide (toInt32 b ≤ toInt32 a)) :: rest⟩ = .ok c st' := by
  rcases f with _ | _ | f
  · simp [byteEvalInstrs] at h
  · simp [byteEvalInstrs, byteEvalInstr] at h
  · simp only [byteEvalInstrs, byteEvalInstr] at h; exact ⟨f + 1, by omega, h⟩

theorem step_i32Add {env f is locals globals mem b a rest c st'}
    (h : byteEvalInstrs env f (.i32Add :: is) ⟨locals, globals, mem, b :: a :: rest⟩ = .ok c st') :
    ∃ f', f' < f ∧ byteEvalInstrs env f' is ⟨locals, globals, mem, (a + b) :: rest⟩ = .ok c st' := by
  rcases f with _ | _ | f
  · simp [byteEvalInstrs] at h
  · simp [byteEvalInstrs, byteEvalInstr] at h
  · simp only [byteEvalInstrs, byteEvalInstr] at h; exact ⟨f + 1, by omega, h⟩

theorem step_i32Mul {env f is locals globals mem b a rest c st'}
    (h : byteEvalInstrs env f (.i32Mul :: is) ⟨locals, globals, mem, b :: a :: rest⟩ = .ok c st') :
    ∃ f', f' < f ∧ byteEvalInstrs env f' is ⟨locals, globals, mem, (a * b) :: rest⟩ = .ok c st' := by
  rcases f with _ | _ | f
  · simp [byteEvalInstrs] at h
  · simp [byteEvalInstrs, byteEvalInstr] at h
  · simp only [byteEvalInstrs, byteEvalInstr] at h; exact ⟨f + 1, by omega, h⟩

theorem step_i32And {env f is locals globals mem b a rest c st'}
    (h : byteEvalInstrs env f (.i32And :: is) ⟨locals, globals, mem, b :: a :: rest⟩ = .ok c st') :
    ∃ f', f' < f ∧ byteEvalInstrs env f' is ⟨locals, globals, mem, (a &&& b) :: rest⟩ = .ok c st' := by
  rcases f with _ | _ | f
  · simp [byteEvalInstrs] at h
  · simp [byteEvalInstrs, byteEvalInstr] at h
  · simp only [byteEvalInstrs, byteEvalInstr] at h; exact ⟨f + 1, by omega, h⟩

theorem step_i32Or {env f is locals globals mem b a rest c st'}
    (h : byteEvalInstrs env f (.i32Or :: is) ⟨locals, globals, mem, b :: a :: rest⟩ = .ok c st') :
    ∃ f', f' < f ∧ byteEvalInstrs env f' is ⟨locals, globals, mem, (a ||| b) :: rest⟩ = .ok c st' := by
  rcases f with _ | _ | f
  · simp [byteEvalInstrs] at h
  · simp [byteEvalInstrs, byteEvalInstr] at h
  · simp only [byteEvalInstrs, byteEvalInstr] at h; exact ⟨f + 1, by omega, h⟩

theorem step_i32Xor {env f is locals globals mem b a rest c st'}
    (h : byteEvalInstrs env f (.i32Xor :: is) ⟨locals, globals, mem, b :: a :: rest⟩ = .ok c st') :
    ∃ f', f' < f ∧ byteEvalInstrs env f' is ⟨locals, globals, mem, (a ^^^ b) :: rest⟩ = .ok c st' := by
  rcases f with _ | _ | f
  · simp [byteEvalInstrs] at h
  · simp [byteEvalInstrs, byteEvalInstr] at h
  · simp only [byteEvalInstrs, byteEvalInstr] at h; exact ⟨f + 1, by omega, h⟩

theorem step_i32Shl {env f is locals globals mem b a rest c st'}
    (h : byteEvalInstrs env f (.i32Shl :: is) ⟨locals, globals, mem, b :: a :: rest⟩ = .ok c st') :
    ∃ f', f' < f ∧ byteEvalInstrs env f' is ⟨locals, globals, mem, (a <<< (b &&& 31)) :: rest⟩ = .ok c st' := by
  rcases f with _ | _ | f
  · simp [byteEvalInstrs] at h
  · simp [byteEvalInstrs, byteEvalInstr] at h
  · simp only [byteEvalInstrs, byteEvalInstr] at h; exact ⟨f + 1, by omega, h⟩

theorem step_i32ShrU {env f is locals globals mem b a rest c st'}
    (h : byteEvalInstrs env f (.i32ShrU :: is) ⟨locals, globals, mem, b :: a :: rest⟩ = .ok c st') :
    ∃ f', f' < f ∧ byteEvalInstrs env f' is ⟨locals, globals, mem, (a >>> (b &&& 31)) :: rest⟩ = .ok c st' := by
  rcases f with _ | _ | f
  · simp [byteEvalInstrs] at h
  · simp [byteEvalInstrs, byteEvalInstr] at h
  · simp only [byteEvalInstrs, byteEvalInstr] at h; exact ⟨f + 1, by omega, h⟩

theorem step_i32Load {env f align off is locals globals mem base rest c st'}
    (h : byteEvalInstrs env f (.i32Load align off :: is) ⟨locals, globals, mem, base :: rest⟩ = .ok c st') :
    ∃ f' ea, f' < f ∧ effectiveAddr base off = some ea ∧
      byteEvalInstrs env f' is ⟨locals, globals, mem, mem.read32 ea :: rest⟩ = .ok c st' := by
  rcases f with _ | _ | f
  · simp [byteEvalInstrs] at h
  · simp [byteEvalInstrs, byteEvalInstr] at h
  · simp only [byteEvalInstrs, byteEvalInstr] at h
    cases hea : effectiveAddr base off with
    | none => rw [hea] at h; simp at h
    | some ea =>
      rw [hea] at h; dsimp only at h
      cases hld : mem.load32 ea with
      | none => rw [hld] at h; simp at h
      | some v =>
        rw [hld] at h; dsimp only at h
        have hv := load32_eq_some_val hld; subst hv
        exact ⟨f + 1, ea, by omega, rfl, h⟩

theorem step_i32Load0 {env f align is locals globals mem base rest c st'}
    (h : byteEvalInstrs env f (.i32Load align 0 :: is) ⟨locals, globals, mem, base :: rest⟩ = .ok c st') :
    ∃ f', f' < f ∧ byteEvalInstrs env f' is ⟨locals, globals, mem, mem.read32 base :: rest⟩ = .ok c st' := by
  obtain ⟨f', ea, hlt, hea, h'⟩ := step_i32Load h
  rw [effectiveAddr_zero] at hea; cases hea
  exact ⟨f', hlt, h'⟩

theorem step_i32Load8U {env f align off is locals globals mem base rest c st'}
    (h : byteEvalInstrs env f (.i32Load8U align off :: is) ⟨locals, globals, mem, base :: rest⟩ = .ok c st') :
    ∃ f' ea, f' < f ∧ effectiveAddr base off = some ea ∧
      byteEvalInstrs env f' is ⟨locals, globals, mem, (mem.read8 ea).toUInt32 :: rest⟩ = .ok c st' := by
  rcases f with _ | _ | f
  · simp [byteEvalInstrs] at h
  · simp [byteEvalInstrs, byteEvalInstr] at h
  · simp only [byteEvalInstrs, byteEvalInstr] at h
    cases hea : effectiveAddr base off with
    | none => rw [hea] at h; simp at h
    | some ea =>
      rw [hea] at h; dsimp only at h
      cases hld : mem.load8U ea with
      | none => rw [hld] at h; simp at h
      | some v =>
        rw [hld] at h; dsimp only at h
        have hv := load8U_eq_some_val hld; subst hv
        exact ⟨f + 1, ea, by omega, rfl, h⟩

theorem step_i32Store {env f align off is locals globals mem val base rest c st'}
    (h : byteEvalInstrs env f (.i32Store align off :: is) ⟨locals, globals, mem, val :: base :: rest⟩ = .ok c st') :
    ∃ f' ea m', f' < f ∧ effectiveAddr base off = some ea ∧ mem.store32 ea val = some m' ∧
      byteEvalInstrs env f' is ⟨locals, globals, m', rest⟩ = .ok c st' := by
  rcases f with _ | _ | f
  · simp [byteEvalInstrs] at h
  · simp [byteEvalInstrs, byteEvalInstr] at h
  · simp only [byteEvalInstrs, byteEvalInstr] at h
    cases hea : effectiveAddr base off with
    | none => rw [hea] at h; simp at h
    | some ea =>
      rw [hea] at h; dsimp only at h
      cases hst : mem.store32 ea val with
      | none => rw [hst] at h; simp at h
      | some m' =>
        rw [hst] at h; dsimp only at h
        exact ⟨f + 1, ea, m', by omega, rfl, hst, h⟩

theorem step_ifElse {env f bt tb eb is locals globals mem cond rest c st'}
    (h : byteEvalInstrs env f (.ifElse bt tb eb :: is) ⟨locals, globals, mem, cond :: rest⟩ = .ok c st') :
    ∃ fb f' cb st1, fb < f ∧ f' < f ∧
      byteEvalInstrs env fb (if cond != 0 then tb else eb) ⟨locals, globals, mem, rest⟩ = .ok cb st1 ∧
      ((cb = .normal ∧ byteEvalInstrs env f' is st1 = .ok c st') ∨
       (cb = .br 0 ∧ byteEvalInstrs env f' is st1 = .ok c st') ∨
       (∃ d, cb = .br (d + 1) ∧ c = .br d ∧ st' = st1) ∨
       (cb = .ret ∧ c = .ret ∧ st' = st1)) := by
  rcases f with _ | _ | f
  · simp [byteEvalInstrs] at h
  · simp [byteEvalInstrs, byteEvalInstr] at h
  · simp only [byteEvalInstrs, byteEvalInstr] at h
    cases hb : byteEvalInstrs env f (if cond != 0 then tb else eb) ⟨locals, globals, mem, rest⟩ with
    | trap msg => rw [hb] at h; simp at h
    | ok cb st1 =>
      rw [hb] at h
      cases cb with
      | normal => dsimp only at h; exact ⟨f, f + 1, .normal, st1, by omega, by omega, hb, Or.inl ⟨rfl, h⟩⟩
      | ret => dsimp only at h; cases h; exact ⟨f, f + 1, .ret, st', by omega, by omega, hb, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))⟩
      | br d =>
        cases d with
        | zero => dsimp only at h; exact ⟨f, f + 1, .br 0, st1, by omega, by omega, hb, Or.inr (Or.inl ⟨rfl, h⟩)⟩
        | succ d => dsimp only at h; cases h; exact ⟨f, f + 1, .br (d + 1), st', by omega, by omega, hb, Or.inr (Or.inr (Or.inl ⟨d, rfl, rfl, rfl⟩))⟩

theorem step_block {env f bt body is st c st'}
    (h : byteEvalInstrs env f (.block bt body :: is) st = .ok c st') :
    ∃ fb f' cb st1, fb < f ∧ f' < f ∧
      byteEvalInstrs env fb body st = .ok cb st1 ∧
      ((cb = .normal ∧ byteEvalInstrs env f' is st1 = .ok c st') ∨
       (cb = .br 0 ∧ byteEvalInstrs env f' is st1 = .ok c st') ∨
       (∃ d, cb = .br (d + 1) ∧ c = .br d ∧ st' = st1) ∨
       (cb = .ret ∧ c = .ret ∧ st' = st1)) := by
  rcases f with _ | _ | f
  · simp [byteEvalInstrs] at h
  · simp [byteEvalInstrs, byteEvalInstr] at h
  · simp only [byteEvalInstrs, byteEvalInstr] at h
    cases hb : byteEvalInstrs env f body st with
    | trap msg => rw [hb] at h; simp at h
    | ok cb st1 =>
      rw [hb] at h
      cases cb with
      | normal => dsimp only at h; exact ⟨f, f + 1, .normal, st1, by omega, by omega, hb, Or.inl ⟨rfl, h⟩⟩
      | ret => dsimp only at h; cases h; exact ⟨f, f + 1, .ret, st', by omega, by omega, hb, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))⟩
      | br d =>
        cases d with
        | zero => dsimp only at h; exact ⟨f, f + 1, .br 0, st1, by omega, by omega, hb, Or.inr (Or.inl ⟨rfl, h⟩)⟩
        | succ d => dsimp only at h; cases h; exact ⟨f, f + 1, .br (d + 1), st', by omega, by omega, hb, Or.inr (Or.inr (Or.inl ⟨d, rfl, rfl, rfl⟩))⟩

theorem step_loop_instr {env f bt body st c st'}
    (h : byteEvalInstr env f (.loop bt body) st = .ok c st') :
    ∃ fb cb st1, fb < f ∧
      byteEvalInstrs env fb body st = .ok cb st1 ∧
      ((cb = .normal ∧ c = .normal ∧ st' = st1) ∨
       (cb = .br 0 ∧ byteEvalInstr env fb (.loop bt body) st1 = .ok c st') ∨
       (∃ d, cb = .br (d + 1) ∧ c = .br d ∧ st' = st1) ∨
       (cb = .ret ∧ c = .ret ∧ st' = st1)) := by
  cases f with
  | zero => simp [byteEvalInstr] at h
  | succ f =>
    simp only [byteEvalInstr] at h
    cases hb : byteEvalInstrs env f body st with
    | trap msg => rw [hb] at h; simp at h
    | ok cb st1 =>
      rw [hb] at h
      cases cb with
      | normal => dsimp only at h; cases h; exact ⟨f, .normal, st', by omega, hb, Or.inl ⟨rfl, rfl, rfl⟩⟩
      | ret => dsimp only at h; cases h; exact ⟨f, .ret, st', by omega, hb, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))⟩
      | br d =>
        cases d with
        | zero => dsimp only at h; exact ⟨f, .br 0, st1, by omega, hb, Or.inr (Or.inl ⟨rfl, h⟩)⟩
        | succ d => dsimp only at h; cases h; exact ⟨f, .br (d + 1), st', by omega, hb, Or.inr (Or.inr (Or.inl ⟨d, rfl, rfl, rfl⟩))⟩

theorem step_loop_head {env f bt body is st c st'}
    (h : byteEvalInstrs env f (.loop bt body :: is) st = .ok c st') :
    ∃ fl f' cl st1, fl < f ∧ f' < f ∧
      byteEvalInstr env fl (.loop bt body) st = .ok cl st1 ∧
      ((cl = .normal ∧ byteEvalInstrs env f' is st1 = .ok c st') ∨
       (cl ≠ .normal ∧ c = cl ∧ st' = st1)) := by
  cases f with
  | zero => simp [byteEvalInstrs] at h
  | succ f =>
    simp only [byteEvalInstrs] at h
    cases hl : byteEvalInstr env f (.loop bt body) st with
    | trap msg => rw [hl] at h; simp at h
    | ok cl st1 =>
      rw [hl] at h
      cases cl with
      | normal => dsimp only at h; exact ⟨f, f, .normal, st1, by omega, by omega, hl, Or.inl ⟨rfl, h⟩⟩
      | ret => dsimp only at h; cases h; exact ⟨f, f, .ret, st', by omega, by omega, hl, Or.inr ⟨(fun hc => by cases hc), rfl, rfl⟩⟩
      | br d => dsimp only at h; cases h; exact ⟨f, f, .br d, st', by omega, by omega, hl, Or.inr ⟨(fun hc => by cases hc), rfl, rfl⟩⟩

theorem step_call {env f funcIdx is st c st' spec body}
    (henv : env funcIdx = some spec)
    (hdec : Decode.decodeBody spec.rawBytes = some body)
    (h : byteEvalInstrs env f (.call funcIdx :: is) st = .ok c st') :
    ∃ fc f' args callerStack resSt retVals cc,
      fc < f ∧ f' < f ∧
      popArgs spec.numParams st.stack = some (args, callerStack) ∧
      (cc = .normal ∨ cc = .ret) ∧
      byteEvalInstrs env fc body.instrs
        { locals := initLocals args, globals := st.globals, mem := st.mem, stack := [] } = .ok cc resSt ∧
      takeResults spec.numResults resSt.stack = some retVals ∧
      byteEvalInstrs env f' is
        { locals := st.locals, globals := resSt.globals, mem := resSt.mem, stack := retVals ++ callerStack } = .ok c st' := by
  rcases f with _ | _ | f
  · simp [byteEvalInstrs] at h
  · simp [byteEvalInstrs, byteEvalInstr] at h
  · simp only [byteEvalInstrs, byteEvalInstr, henv, hdec] at h
    cases hpop : popArgs spec.numParams st.stack with
    | none => rw [hpop] at h; simp at h
    | some p =>
      rcases p with ⟨args, callerStack⟩
      rw [hpop] at h; dsimp only at h
      cases hcall : byteEvalInstrs env f body.instrs
          { locals := initLocals args, globals := st.globals, mem := st.mem, stack := [] } with
      | trap msg => rw [hcall] at h; simp at h
      | ok cc resSt =>
        rw [hcall] at h
        cases cc with
        | br d => simp at h
        | normal =>
          dsimp only at h
          cases htake : takeResults spec.numResults resSt.stack with
          | none => rw [htake] at h; simp at h
          | some retVals =>
            rw [htake] at h; dsimp only at h
            exact ⟨f, f + 1, args, callerStack, resSt, retVals, .normal, by omega, by omega, rfl, Or.inl rfl, hcall, htake, h⟩
        | ret =>
          dsimp only at h
          cases htake : takeResults spec.numResults resSt.stack with
          | none => rw [htake] at h; simp at h
          | some retVals =>
            rw [htake] at h; dsimp only at h
            exact ⟨f, f + 1, args, callerStack, resSt, retVals, .ret, by omega, by omega, rfl, Or.inr rfl, hcall, htake, h⟩

theorem byteExecRaw_inv {env : ModuleEnv} {fuel : Nat} {rawBytes : List UInt8}
    {args res : List UInt32} {g g' : Nat → UInt32} {m m' : ByteMem} {body : FuncBody}
    (hdec : Decode.decodeBody rawBytes = some body)
    (h : byteExecRaw env fuel rawBytes args g m = some (res, g', m')) :
    ∃ c st', (c = .normal ∨ c = .ret) ∧
      byteEvalInstrs env fuel body.instrs
        { locals := initLocals args, globals := g, mem := m, stack := [] } = .ok c st' ∧
      st'.stack = res ∧ st'.globals = g' ∧ st'.mem = m' := by
  unfold byteExecRaw at h
  rw [hdec] at h; dsimp only at h
  cases hev : byteEvalInstrs env fuel body.instrs
      { locals := initLocals args, globals := g, mem := m, stack := [] } with
  | trap msg => rw [hev] at h; cases h
  | ok c st' =>
    rw [hev] at h
    cases c with
    | br d => simp at h
    | normal => dsimp only at h; cases h; exact ⟨.normal, st', Or.inl rfl, rfl, rfl, rfl, rfl⟩
    | ret => dsimp only at h; cases h; exact ⟨.ret, st', Or.inr rfl, rfl, rfl, rfl, rfl⟩

end Proofs.ByteSteps
