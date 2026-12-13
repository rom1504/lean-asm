import Proofs.CoreDttSound.RecursionKnot

/-!
  `Proofs.WhnfDefEqSound.PwpnRules` — Wave 27 Track A3:
  Fuel-indexed `PWPn` instruction rules, syntactic read-only meta-theorem (`instrsReadOnly`),
  and real-bytecode `allKernelEnv` helper discharges for `DefEqCachedPwpn` & `RealDefEqCorePwpn`.
-/

namespace Proofs.WhnfDefEqSound

open Wasm Wasm.Hoare Kernel Spec Generated.All Generated.Vertical Generated.Decoded
open Proofs.VerticalCore Proofs.VerticalLeaf Proofs.DeclAlloc Proofs.VerticalF2 Proofs.SubstRec Proofs.VerticalF3
open Proofs.CoreDttSound
open Proofs.InferAppBinder (ArenaMono)

-- =============================================================================
-- 1. Fuel-Indexed `PWPn` Instruction Rules & Fuel-Step Helpers
-- =============================================================================

theorem pwpn_weaken {env n is st Q1 Q2} (himp : ∀ c st', Q1 c st' → Q2 c st')
    (h : PWPn env n is st Q1) : PWPn env n is st Q2 :=
  fun f hf c st' hev => himp c st' (h f hf c st' hev)

theorem pwpn_i32Const_step {env n v is locals g m stk Q}
    (h : PWPn env n is ⟨locals, g, m, v :: stk⟩ Q) :
    PWPn env (n + 1) (.i32Const v :: is) ⟨locals, g, m, stk⟩ Q := by
  intro f hf c st' hev
  cases f with | zero => cases hev | succ f1 => cases f1 with | zero => cases hev | succ f2 =>
    exact h (f2 + 1) (by omega) c st' hev

theorem pwpn_localGet_step {env n idx is locals g m stk Q}
    (h : PWPn env n is ⟨locals, g, m, locals idx :: stk⟩ Q) :
    PWPn env (n + 1) (.localGet idx :: is) ⟨locals, g, m, stk⟩ Q := by
  intro f hf c st' hev
  cases f with | zero => cases hev | succ f1 => cases f1 with | zero => cases hev | succ f2 =>
    exact h (f2 + 1) (by omega) c st' hev

theorem pwpn_globalGet {env n idx is locals g m stk Q}
    (h : PWPn env n is ⟨locals, g, m, g idx :: stk⟩ Q) :
    PWPn env n (.globalGet idx :: is) ⟨locals, g, m, stk⟩ Q := by
  intro f hf c st' hev; cases f with | zero => cases hev | succ f1 => cases f1 with | zero => cases hev | succ f2 => exact h (f2 + 1) (by omega) c st' hev

theorem pwpn_globalSet {env n idx is locals g m v stk Q}
    (h : PWPn env n is ⟨locals, setAt g idx v, m, stk⟩ Q) :
    PWPn env n (.globalSet idx :: is) ⟨locals, g, m, v :: stk⟩ Q := by
  intro f hf c st' hev; cases f with | zero => cases hev | succ f1 => cases f1 with | zero => cases hev | succ f2 => exact h (f2 + 1) (by omega) c st' hev

theorem pwpn_i32Add {env n is locals g m a b stk Q}
    (h : PWPn env n is ⟨locals, g, m, (a + b) :: stk⟩ Q) :
    PWPn env n (.i32Add :: is) ⟨locals, g, m, b :: a :: stk⟩ Q := by
  intro f hf c st' hev; cases f with | zero => cases hev | succ f1 => cases f1 with | zero => cases hev | succ f2 => exact h (f2 + 1) (by omega) c st' hev

theorem pwpn_i32Sub {env n is locals g m a b stk Q}
    (h : PWPn env n is ⟨locals, g, m, (a - b) :: stk⟩ Q) :
    PWPn env n (.i32Sub :: is) ⟨locals, g, m, b :: a :: stk⟩ Q := by
  intro f hf c st' hev; cases f with | zero => cases hev | succ f1 => cases f1 with | zero => cases hev | succ f2 => exact h (f2 + 1) (by omega) c st' hev

theorem pwpn_i32Mul {env n is locals g m a b stk Q}
    (h : PWPn env n is ⟨locals, g, m, (a * b) :: stk⟩ Q) :
    PWPn env n (.i32Mul :: is) ⟨locals, g, m, b :: a :: stk⟩ Q := by
  intro f hf c st' hev; cases f with | zero => cases hev | succ f1 => cases f1 with | zero => cases hev | succ f2 => exact h (f2 + 1) (by omega) c st' hev

theorem pwpn_i32And {env n is locals g m a b stk Q}
    (h : PWPn env n is ⟨locals, g, m, (a &&& b) :: stk⟩ Q) :
    PWPn env n (.i32And :: is) ⟨locals, g, m, b :: a :: stk⟩ Q := by
  intro f hf c st' hev; cases f with | zero => cases hev | succ f1 => cases f1 with | zero => cases hev | succ f2 => exact h (f2 + 1) (by omega) c st' hev

theorem pwpn_i32Or {env n is locals g m a b stk Q}
    (h : PWPn env n is ⟨locals, g, m, (a ||| b) :: stk⟩ Q) :
    PWPn env n (.i32Or :: is) ⟨locals, g, m, b :: a :: stk⟩ Q := by
  intro f hf c st' hev; cases f with | zero => cases hev | succ f1 => cases f1 with | zero => cases hev | succ f2 => exact h (f2 + 1) (by omega) c st' hev

theorem pwpn_i32Xor {env n is locals g m a b stk Q}
    (h : PWPn env n is ⟨locals, g, m, (a ^^^ b) :: stk⟩ Q) :
    PWPn env n (.i32Xor :: is) ⟨locals, g, m, b :: a :: stk⟩ Q := by
  intro f hf c st' hev; cases f with | zero => cases hev | succ f1 => cases f1 with | zero => cases hev | succ f2 => exact h (f2 + 1) (by omega) c st' hev

theorem pwpn_i32Shl {env n is locals g m} {a b : UInt32} {stk Q}
    (h : PWPn env n is ⟨locals, g, m, (a <<< (b &&& 31)) :: stk⟩ Q) :
    PWPn env n (.i32Shl :: is) ⟨locals, g, m, b :: a :: stk⟩ Q := by
  intro f hf c st' hev; cases f with | zero => cases hev | succ f1 => cases f1 with | zero => cases hev | succ f2 => exact h (f2 + 1) (by omega) c st' hev

theorem pwpn_i32ShrU {env n is locals g m} {a b : UInt32} {stk Q}
    (h : PWPn env n is ⟨locals, g, m, (a >>> (b &&& 31)) :: stk⟩ Q) :
    PWPn env n (.i32ShrU :: is) ⟨locals, g, m, b :: a :: stk⟩ Q := by
  intro f hf c st' hev; cases f with | zero => cases hev | succ f1 => cases f1 with | zero => cases hev | succ f2 => exact h (f2 + 1) (by omega) c st' hev

theorem pwpn_i32LtS {env n is locals g m a b stk Q}
    (h : PWPn env n is ⟨locals, g, m, boolToU32 (decide (toInt32 a < toInt32 b)) :: stk⟩ Q) :
    PWPn env n (.i32LtS :: is) ⟨locals, g, m, b :: a :: stk⟩ Q := by
  intro f hf c st' hev; cases f with | zero => cases hev | succ f1 => cases f1 with | zero => cases hev | succ f2 => exact h (f2 + 1) (by omega) c st' hev

theorem pwpn_i32LeU {env n is locals g m a b stk Q}
    (h : PWPn env n is ⟨locals, g, m, boolToU32 (decide (a ≤ b)) :: stk⟩ Q) :
    PWPn env n (.i32LeU :: is) ⟨locals, g, m, b :: a :: stk⟩ Q := by
  intro f hf c st' hev; cases f with | zero => cases hev | succ f1 => cases f1 with | zero => cases hev | succ f2 => exact h (f2 + 1) (by omega) c st' hev

theorem pwpn_i32GeS {env n is locals g m a b stk Q}
    (h : PWPn env n is ⟨locals, g, m, boolToU32 (decide (toInt32 a ≥ toInt32 b)) :: stk⟩ Q) :
    PWPn env n (.i32GeS :: is) ⟨locals, g, m, b :: a :: stk⟩ Q := by
  intro f hf c st' hev; cases f with | zero => cases hev | succ f1 => cases f1 with | zero => cases hev | succ f2 => exact h (f2 + 1) (by omega) c st' hev

theorem pwpn_i32GeU {env n is locals g m a b stk Q}
    (h : PWPn env n is ⟨locals, g, m, boolToU32 (decide (a ≥ b)) :: stk⟩ Q) :
    PWPn env n (.i32GeU :: is) ⟨locals, g, m, b :: a :: stk⟩ Q := by
  intro f hf c st' hev; cases f with | zero => cases hev | succ f1 => cases f1 with | zero => cases hev | succ f2 => exact h (f2 + 1) (by omega) c st' hev

theorem pwpn_i32GtU {env n is locals g m a b stk Q}
    (h : PWPn env n is ⟨locals, g, m, boolToU32 (decide (a > b)) :: stk⟩ Q) :
    PWPn env n (.i32GtU :: is) ⟨locals, g, m, b :: a :: stk⟩ Q := by
  intro f hf c st' hev; cases f with | zero => cases hev | succ f1 => cases f1 with | zero => cases hev | succ f2 => exact h (f2 + 1) (by omega) c st' hev

theorem pwpn_i32Load {env n align off is locals g m base stk Q}
    (h : ∀ ea, effectiveAddr base off = some ea → ea.toNat + 4 ≤ m.sizeBytes →
      PWPn env n is ⟨locals, g, m, m.read32 ea :: stk⟩ Q) :
    PWPn env n (.i32Load align off :: is) ⟨locals, g, m, base :: stk⟩ Q := by
  intro f hf c st' hev; cases f with | zero => cases hev | succ f1 => cases f1 with | zero => cases hev | succ f2 =>
    simp only [byteEvalInstrs, byteEvalInstr] at hev
    cases hea : effectiveAddr base off with
    | none => rw [hea] at hev; cases hev
    | some ea =>
      rw [hea] at hev; dsimp only at hev
      cases hm : m.load32 ea with
      | none => rw [hm] at hev; cases hev
      | some v =>
        rw [hm] at hev
        unfold ByteMem.load32 ByteMem.inBounds32 at hm
        split at hm
        · cases hm; exact h ea hea (by simp_all) (f2 + 1) (by omega) c st' hev
        · cases hm

theorem pwpn_i32Store {env n align off is locals g m base val stk Q}
    (h : ∀ ea, effectiveAddr base off = some ea → ea.toNat + 4 ≤ m.sizeBytes →
      ∀ m', m.store32 ea val = some m' → PWPn env n is ⟨locals, g, m', stk⟩ Q) :
    PWPn env n (.i32Store align off :: is) ⟨locals, g, m, val :: base :: stk⟩ Q := by
  intro f hf c st' hev; cases f with | zero => cases hev | succ f1 => cases f1 with | zero => cases hev | succ f2 =>
    simp only [byteEvalInstrs, byteEvalInstr] at hev
    cases hea : effectiveAddr base off with
    | none => rw [hea] at hev; cases hev
    | some ea =>
      rw [hea] at hev; dsimp only at hev
      cases hm : m.store32 ea val with
      | none => rw [hm] at hev; cases hev
      | some m' =>
        rw [hm] at hev
        have hbd : ea.toNat + 4 ≤ m.sizeBytes := by
          unfold ByteMem.store32 ByteMem.inBounds32 at hm; split at hm
          · simp_all
          · cases hm
        exact h ea hea hbd m' hm (f2 + 1) (by omega) c st' hev

theorem pwpn_i64Load {env n align off is locals g m base stk Q}
    (h : ∀ ea, effectiveAddr base off = some ea → ea.toNat + 8 ≤ m.sizeBytes →
      PWPn env n is ⟨locals, g, m, u64Lo (m.read64 ea) :: u64Hi (m.read64 ea) :: stk⟩ Q) :
    PWPn env n (.i64Load align off :: is) ⟨locals, g, m, base :: stk⟩ Q := by
  intro f hf c st' hev; cases f with | zero => cases hev | succ f1 => cases f1 with | zero => cases hev | succ f2 =>
    simp only [byteEvalInstrs, byteEvalInstr] at hev
    cases hea : effectiveAddr base off with
    | none => rw [hea] at hev; cases hev
    | some ea =>
      rw [hea] at hev; dsimp only at hev
      cases hm : m.load64 ea with
      | none => rw [hm] at hev; cases hev
      | some v =>
        rw [hm] at hev; unfold ByteMem.load64 ByteMem.inBounds64 at hm; split at hm
        · cases hm; exact h ea hea (by simp_all) (f2 + 1) (by omega) c st' hev
        · cases hm

theorem pwpn_i64Store {env n align off is locals g m base lo hi stk Q}
    (h : ∀ ea, effectiveAddr base off = some ea → ea.toNat + 8 ≤ m.sizeBytes →
      ∀ m', m.store64 ea (u64OfHalves lo hi) = some m' → PWPn env n is ⟨locals, g, m', stk⟩ Q) :
    PWPn env n (.i64Store align off :: is) ⟨locals, g, m, lo :: hi :: base :: stk⟩ Q := by
  intro f hf c st' hev; cases f with | zero => cases hev | succ f1 => cases f1 with | zero => cases hev | succ f2 =>
    simp only [byteEvalInstrs, byteEvalInstr] at hev
    cases hea : effectiveAddr base off with
    | none => rw [hea] at hev; cases hev
    | some ea =>
      rw [hea] at hev; dsimp only at hev
      cases hm : m.store64 ea (u64OfHalves lo hi) with
      | none => rw [hm] at hev; cases hev
      | some m' =>
        rw [hm] at hev
        have hbd : ea.toNat + 8 ≤ m.sizeBytes := by
          unfold ByteMem.store64 ByteMem.inBounds64 at hm; split at hm
          · simp_all
          · cases hm
        exact h ea hea hbd m' hm (f2 + 1) (by omega) c st' hev

theorem pwpn_br {env n d is st Q} (h : Q (.br d) st) : PWPn env n (.br d :: is) st Q := by
  intro f _ c st' hev; cases f with | zero => cases hev | succ f1 => cases f1 with | zero => cases hev | succ f2 =>
    simp [byteEvalInstrs, byteEvalInstr] at hev; rcases hev with ⟨rfl, rfl⟩; exact h

theorem pwpn_brIf {env n d is locals g m cond stk Q}
    (ht : (cond != 0) = true → Q (.br d) ⟨locals, g, m, stk⟩)
    (hf : (cond != 0) = false → PWPn env n is ⟨locals, g, m, stk⟩ Q) :
    PWPn env n (.brIf d :: is) ⟨locals, g, m, cond :: stk⟩ Q := by
  intro f hle c st' hev; cases f with | zero => cases hev | succ f1 => cases f1 with | zero => cases hev | succ f2 =>
    simp only [byteEvalInstrs, byteEvalInstr] at hev
    by_cases hc : (cond != 0) = true
    · simp only [hc, ↓reduceIte] at hev; cases hev; exact ht hc
    · have hcf : (cond != 0) = false := Bool.eq_false_iff.mpr hc
      simp only [hcf, Bool.false_eq_true, ↓reduceIte] at hev; exact hf hcf (f2 + 1) (by omega) c st' hev

theorem pwpn_block {env n bt body is st Q}
    (h : PWPn env n body st (fun c st1 =>
      match c with | .normal | .br 0 => PWPn env n is st1 Q | .br (d + 1) => Q (.br d) st1 | .ret => Q .ret st1)) :
    PWPn env n (.block bt body :: is) st Q := by
  intro f hf c st' hev; cases f with | zero => cases hev | succ f1 => cases f1 with | zero => cases hev | succ f2 =>
    simp only [byteEvalInstrs, byteEvalInstr] at hev
    cases h1 : byteEvalInstrs env f2 body st with
    | trap _ => rw [h1] at hev; cases hev
    | ok c1 st1 =>
      rw [h1] at hev; have hq := h f2 (by omega) c1 st1 h1
      cases c1 with
      | normal => exact hq (f2 + 1) (by omega) c st' hev
      | ret => cases hev; exact hq
      | br d => cases d with | zero => exact hq (f2 + 1) (by omega) c st' hev | succ _ => cases hev; exact hq

theorem pwpn_loop {env n bt body is st Q} (Inv : StatePred) (hinit : Inv st)
    (hstep : ∀ s, Inv s → PWPn env n body s (fun c s1 =>
      match c with | .normal => PWPn env n is s1 Q | .br 0 => Inv s1 | .br (d + 1) => Q (.br d) s1 | .ret => Q .ret s1)) :
    PWPn env n (.loop bt body :: is) st Q := by
  have haux : ∀ k, k ≤ n → ∀ s, Inv s → ∀ c st',
      byteEvalInstr env k (.loop bt body) s = .ok c st' →
      (match c with | .normal => PWPn env n is st' Q | .br d => Q (.br d) st' | .ret => Q .ret st') := by
    intro k; induction k with
    | zero => intro _ _ _ _ _ h; cases h
    | succ k ih =>
      intro hk s hI c st' hev
      simp only [byteEvalInstr] at hev
      cases hb : byteEvalInstrs env k body s with
      | trap _ => rw [hb] at hev; cases hev
      | ok cb s1 =>
        rw [hb] at hev
        have hq := hstep s hI k (by omega) cb s1 hb
        cases cb with
        | normal => cases hev; exact hq
        | ret => cases hev; exact hq
        | br d => cases d with
          | zero => exact ih (by omega) s1 hq c st' hev
          | succ d' => cases hev; exact hq
  intro f hf c st' hev
  cases f with | zero => cases hev | succ f1 => cases f1 with | zero => cases hev | succ f2 =>
    simp only [byteEvalInstrs] at hev
    cases hl : byteEvalInstr env (f2 + 1) (.loop bt body) st with
    | trap _ => rw [hl] at hev; cases hev
    | ok c1 s1 =>
      rw [hl] at hev
      have hq := haux (f2 + 1) (by omega) st hinit c1 s1 hl
      cases c1 with
      | normal => exact hq (f2 + 1) (by omega) c st' hev
      | ret => cases hev; exact hq
      | br d => cases hev; exact hq

theorem pwpn_call_step_any_le {env : ModuleEnv} {n fidx : Nat} {spec : FuncSpec} {is : List Instr}
    {locals g : Nat → UInt32} {m : ByteMem} {stk args callerStk : List UInt32} {Q Qcallee : CtrlPred}
    (henv : env fidx = some spec) (hpop : popArgs spec.numParams stk = some (args, callerStk))
    (hcallee : ∀ body, Decode.decodeBody spec.rawBytes = some body → PWPn env n body.instrs ⟨initLocals args, g, m, []⟩ Qcallee)
    (hcont : ∀ cb resSt, (cb = .normal ∨ cb = .ret) → Qcallee cb resSt → ∀ retVals, takeResults spec.numResults resSt.stack = some retVals →
      PWPn env n is ⟨locals, resSt.globals, resSt.mem, retVals ++ callerStk⟩ Q) :
    PWPn env n (.call fidx :: is) ⟨locals, g, m, stk⟩ Q :=
  pwpn_mono (Nat.le_succ n) (pwpn_call_step_any henv hpop hcallee hcont)

theorem pwpn_call_pwp {env : ModuleEnv} {n fidx : Nat} {spec : FuncSpec} {myBody : FuncBody}
    {is : List Instr} {locals g : Nat → UInt32} {m : ByteMem} {stk args callerStk : List UInt32}
    {Q : CtrlPred} {Qcallee : StatePred}
    (henv : env fidx = some spec)
    (hdec : Decode.decodeBody spec.rawBytes = some myBody)
    (hpop : popArgs spec.numParams stk = some (args, callerStk))
    (hcallee : PWP env myBody.instrs ⟨initLocals args, g, m, []⟩ (FuncPost Qcallee))
    (hcont : ∀ resSt, Qcallee resSt → ∀ retVals, takeResults spec.numResults resSt.stack = some retVals →
      PWPn env n is ⟨locals, resSt.globals, resSt.mem, retVals ++ callerStk⟩ Q) :
    PWPn env n (.call fidx :: is) ⟨locals, g, m, stk⟩ Q :=
  pwpn_call_step_le henv (fun _ h => Option.some.inj (h.symm.trans hdec)) hpop
    (pwp_to_pwpn hcallee n) (fun _ resSt _ ⟨_, hQ⟩ rv hrv => hcont resSt hQ rv hrv)

-- =============================================================================
-- 2. Syntactic Read-Only Meta-Theorem (`instrsReadOnly`)
-- =============================================================================

mutual
def instrReadOnly (allowed : Nat → Bool) : Instr → Bool
  | .nop | .unreachable | .drop | .select | .ret | .br _ | .brIf _
  | .localGet _ | .localSet _ | .localTee _ | .globalGet _
  | .i32Load _ _ | .i64Load _ _ | .i32Load8U _ _
  | .i32Const _ | .i64Const _
  | .i32Eqz | .i32Eq | .i32Ne | .i32LtS | .i32LtU | .i32GtS | .i32GtU
  | .i32LeS | .i32LeU | .i32GeS | .i32GeU | .i64Eq | .i64Ne
  | .i32Add | .i32Sub | .i32Mul | .i32And | .i32Or | .i32Xor
  | .i32Shl | .i32ShrS | .i32ShrU | .i64Or | .i64Shl | .i64ExtendI32U => true
  | .call fidx => allowed fidx
  | .block _ body => instrsReadOnly allowed body
  | .loop _ body => instrsReadOnly allowed body
  | .ifElse _ tb eb => instrsReadOnly allowed tb && instrsReadOnly allowed eb
  | .globalSet _ | .i32Store _ _ | .i64Store _ _ | .i32Store8 _ _
  | .memoryCopy | .memoryFill | .callIndirect _ _ => false

def instrsReadOnly (allowed : Nat → Bool) : List Instr → Bool
  | [] => true
  | i :: is => instrReadOnly allowed i && instrsReadOnly allowed is
end

/-- Any Wasm32 instruction list passing `instrsReadOnly` (with a closed set of
    read-only callees) preserves `mem` and `globals` for ALL fuels. -/
theorem readOnly_preserves_mem_globals (env : ModuleEnv) (allowed : Nat → Bool)
    (hclosed : ∀ fidx, allowed fidx = true → ∀ spec body, env fidx = some spec →
      Decode.decodeBody spec.rawBytes = some body → instrsReadOnly allowed body.instrs = true) :
    ∀ f,
      (∀ instr st c st', instrReadOnly allowed instr = true →
        byteEvalInstr env f instr st = .ok c st' → st'.mem = st.mem ∧ st'.globals = st.globals) ∧
      (∀ is st c st', instrsReadOnly allowed is = true →
        byteEvalInstrs env f is st = .ok c st' → st'.mem = st.mem ∧ st'.globals = st.globals) := by
  intro f; induction f with
  | zero =>
    constructor
    · intro _ _ _ _ _ h; cases h
    · intro _ _ _ _ _ h; cases h
  | succ f ih =>
    rcases ih with ⟨ihI, ihIs⟩
    refine ⟨?_, ?_⟩
    · intro instr st c st' hro hev
      cases instr with
      | unreachable => simp only [byteEvalInstr] at hev; cases hev
      | nop | ret | br _ | localGet _ | globalGet _ | i32Const _ | i64Const _ =>
        simp only [byteEvalInstr] at hev; cases hev; exact ⟨rfl, rfl⟩
      | drop | localSet _ | localTee _ | i32Eqz | i64ExtendI32U =>
        rcases st with ⟨locs, g, m, stk⟩
        cases stk <;> simp only [byteEvalInstr] at hev <;> cases hev; exact ⟨rfl, rfl⟩
      | brIf _ =>
        rcases st with ⟨locs, g, m, stk⟩
        cases stk <;> simp only [byteEvalInstr] at hev
        · cases hev
        · split at hev <;> (cases hev; exact ⟨rfl, rfl⟩)
      | select =>
        rcases st with ⟨locs, g, m, stk⟩
        cases stk; · cases hev
        rename_i stk; cases stk; · cases hev
        rename_i stk; cases stk; · cases hev
        simp only [byteEvalInstr] at hev; cases hev; exact ⟨rfl, rfl⟩
      | i32Load _ _ | i64Load _ _ | i32Load8U _ _ =>
        rcases st with ⟨locs, g, m, stk⟩
        cases stk; · cases hev
        simp only [byteEvalInstr] at hev
        split at hev
        · split at hev
          · cases hev; exact ⟨rfl, rfl⟩
          · cases hev
        · cases hev
      | i32Eq | i32Ne | i32LtS | i32LtU | i32GtS | i32GtU
      | i32LeS | i32LeU | i32GeS | i32GeU
      | i32Add | i32Sub | i32Mul | i32And | i32Or | i32Xor
      | i32Shl | i32ShrS | i32ShrU =>
        rcases st with ⟨locs, g, m, stk⟩
        cases stk; · cases hev
        rename_i stk; cases stk; · cases hev
        simp only [byteEvalInstr] at hev; cases hev; exact ⟨rfl, rfl⟩
      | i64Eq | i64Ne | i64Or | i64Shl =>
        rcases st with ⟨locs, g, m, stk⟩
        cases stk; · cases hev
        rename_i stk; cases stk; · cases hev
        rename_i stk; cases stk; · cases hev
        rename_i stk; cases stk; · cases hev
        simp only [byteEvalInstr] at hev; cases hev; exact ⟨rfl, rfl⟩
      | globalSet _ | i32Store _ _ | i64Store _ _ | i32Store8 _ _
      | memoryCopy | memoryFill | callIndirect _ _ =>
        simp [instrReadOnly] at hro
      | block _ body =>
        simp only [instrReadOnly] at hro; simp only [byteEvalInstr] at hev
        cases h1 : byteEvalInstrs env f body st with
        | trap _ => rw [h1] at hev; cases hev
        | ok c1 st1 =>
          rw [h1] at hev; have hEq := ihIs body st c1 st1 hro h1
          cases c1 with | normal | ret => cases hev; exact hEq | br d => cases d <;> (cases hev; exact hEq)
      | loop _ body =>
        simp only [instrReadOnly] at hro; simp only [byteEvalInstr] at hev
        cases h1 : byteEvalInstrs env f body st with
        | trap _ => rw [h1] at hev; cases hev
        | ok c1 st1 =>
          rw [h1] at hev; have hEq := ihIs body st c1 st1 hro h1
          cases c1 with
          | normal | ret => cases hev; exact hEq
          | br d => cases d with
            | zero => have hEq2 := ihI (.loop _ body) st1 c st' hro hev; exact ⟨hEq2.1.trans hEq.1, hEq2.2.trans hEq.2⟩
            | succ _ => cases hev; exact hEq
      | ifElse _ tb eb =>
        simp only [instrReadOnly, Bool.and_eq_true] at hro; simp only [byteEvalInstr] at hev
        cases hstk : st.stack with
        | nil => rw [hstk] at hev; cases hev
        | cons cond rest =>
          rw [hstk] at hev; dsimp only at hev
          have hbr : instrsReadOnly allowed (if cond != 0 then tb else eb) = true := by
            split
            · exact hro.1
            · exact hro.2
          cases h1 : byteEvalInstrs env f (if cond != 0 then tb else eb) { st with stack := rest } with
          | trap _ => rw [h1] at hev; cases hev
          | ok c1 st1 =>
            rw [h1] at hev; have hEq := ihIs _ _ c1 st1 hbr h1
            cases c1 with | normal | ret => cases hev; exact hEq | br d => cases d <;> (cases hev; exact hEq)
      | call fidx =>
        simp only [instrReadOnly] at hro; simp only [byteEvalInstr] at hev
        cases henv : env fidx with
        | none => rw [henv] at hev; cases hev
        | some spec =>
          rw [henv] at hev; dsimp only at hev
          cases hdec : Decode.decodeBody spec.rawBytes with
          | none => rw [hdec] at hev; cases hev
          | some body =>
            rw [hdec] at hev; dsimp only at hev
            cases hpop : popArgs spec.numParams st.stack with
            | none => rw [hpop] at hev; cases hev
            | some p =>
              rw [hpop] at hev; dsimp only at hev
              cases hcb : byteEvalInstrs env f body.instrs ⟨initLocals p.1, st.globals, st.mem, []⟩ with
              | trap _ => rw [hcb] at hev; cases hev
              | ok cb resSt =>
                rw [hcb] at hev
                have hEq := ihIs body.instrs _ cb resSt (hclosed fidx hro spec body henv hdec) hcb
                cases cb with
                | br _ => cases hev
                | normal | ret =>
                  dsimp only at hev
                  cases htk : takeResults spec.numResults resSt.stack with
                  | none => rw [htk] at hev; cases hev
                  | some rv => rw [htk] at hev; cases hev; exact hEq
    · intro is st c st' hro hev
      cases is with
      | nil => simp [byteEvalInstrs] at hev; rcases hev with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
      | cons i rest =>
        simp only [instrsReadOnly, Bool.and_eq_true] at hro; simp only [byteEvalInstrs] at hev
        cases h1 : byteEvalInstr env f i st with
        | trap _ => rw [h1] at hev; cases hev
        | ok c1 st1 =>
          rw [h1] at hev; have hEq1 := ihI i st c1 st1 hro.1 h1
          cases c1 with
          | normal => have hEq2 := ihIs rest st1 c st' hro.2 hev; exact ⟨hEq2.1.trans hEq1.1, hEq2.2.trans hEq1.2⟩
          | br _ | ret => cases hev; exact hEq1

/-- Closed set of purely read-only DefEq cache & expression helpers in `allKernelEnv`. -/
def defEqReadOnlySet (fidx : Nat) : Bool :=
  fidx == FuncId.r2_is_redex_root || fidx == FuncId.r2_ctx_get || fidx == FuncId.r2_ctx_for2 ||
  fidx == FuncId.r2_expr_tag || fidx == FuncId.r2_expr_a || fidx == FuncId.r2_expr_flags

private theorem ro_116 : (Decode.decodeBody spec_116.rawBytes).map (fun b => instrsReadOnly defEqReadOnlySet b.instrs) = some true := rfl
private theorem ro_117 : (Decode.decodeBody spec_117.rawBytes).map (fun b => instrsReadOnly defEqReadOnlySet b.instrs) = some true := rfl
private theorem ro_122 : (Decode.decodeBody spec_122.rawBytes).map (fun b => instrsReadOnly defEqReadOnlySet b.instrs) = some true := rfl
private theorem ro_123 : (Decode.decodeBody spec_123.rawBytes).map (fun b => instrsReadOnly defEqReadOnlySet b.instrs) = some true := rfl
private theorem ro_124 : (Decode.decodeBody spec_124.rawBytes).map (fun b => instrsReadOnly defEqReadOnlySet b.instrs) = some true := rfl
private theorem ro_129 : (Decode.decodeBody spec_129.rawBytes).map (fun b => instrsReadOnly defEqReadOnlySet b.instrs) = some true := rfl

set_option maxRecDepth 8192 in
private theorem allKernelEnv_116 : allKernelEnv FuncId.r2_is_redex_root = some spec_116 := rfl
set_option maxRecDepth 8192 in
private theorem allKernelEnv_117 : allKernelEnv FuncId.r2_ctx_get = some spec_117 := rfl
set_option maxRecDepth 8192 in
private theorem allKernelEnv_122 : allKernelEnv FuncId.r2_ctx_for2 = some spec_122 := rfl
set_option maxRecDepth 8192 in
private theorem allKernelEnv_129 : allKernelEnv FuncId.r2_expr_flags = some spec_129 := rfl

private theorem defEqReadOnlySet_closed :
    ∀ fidx, defEqReadOnlySet fidx = true → ∀ spec body, allKernelEnv fidx = some spec →
      Decode.decodeBody spec.rawBytes = some body → instrsReadOnly defEqReadOnlySet body.instrs = true := by
  intro fidx hf spec body henv hdec
  unfold defEqReadOnlySet at hf
  simp only [Bool.or_eq_true, beq_iff_eq] at hf
  rcases hf with ((((rfl | rfl) | rfl) | rfl) | rfl) | rfl
  · rw [allKernelEnv_116] at henv; cases henv; have hro := ro_116; rw [hdec] at hro; exact Option.some.inj hro
  · rw [allKernelEnv_117] at henv; cases henv; have hro := ro_117; rw [hdec] at hro; exact Option.some.inj hro
  · rw [allKernelEnv_122] at henv; cases henv; have hro := ro_122; rw [hdec] at hro; exact Option.some.inj hro
  · rw [allKernelEnv_satisfies_realDefEqCoreBytecodeEnv.h123] at henv; cases henv; have hro := ro_123; rw [hdec] at hro; exact Option.some.inj hro
  · rw [allKernelEnv_satisfies_realDefEqCoreBytecodeEnv.h124] at henv; cases henv; have hro := ro_124; rw [hdec] at hro; exact Option.some.inj hro
  · rw [allKernelEnv_129] at henv; cases henv; have hro := ro_129; rw [hdec] at hro; exact Option.some.inj hro

/-- Generic `PWPn` call rule for any 1-result read-only function in `defEqReadOnlySet` on `allKernelEnv`. -/
theorem pwpn_call_readOnly1 {n fidx : Nat} {spec : FuncSpec} {is : List Instr}
    {locals g : Nat → UInt32} {m : ByteMem} {stk args callerStk : List UInt32} {Q : CtrlPred}
    (hro : defEqReadOnlySet fidx = true) (henv : allKernelEnv fidx = some spec)
    (hres : spec.numResults = 1) (hpop : popArgs spec.numParams stk = some (args, callerStk))
    (hk : ∀ r : UInt32, PWPn allKernelEnv n is ⟨locals, g, m, r :: callerStk⟩ Q) :
    PWPn allKernelEnv n (.call fidx :: is) ⟨locals, g, m, stk⟩ Q := by
  refine pwpn_call_step_any_le (Qcallee := fun _ resSt => resSt.mem = m ∧ resSt.globals = g) henv hpop (fun body hdec => ?_) ?_
  · intro f _ cb resSt hev
    exact (readOnly_preserves_mem_globals allKernelEnv defEqReadOnlySet defEqReadOnlySet_closed f).2
      body.instrs _ cb resSt (defEqReadOnlySet_closed fidx hro spec body henv hdec) hev
  · intro _ resSt _ ⟨hm, hg⟩ rv hrv
    rw [hres] at hrv
    cases hstk : resSt.stack with
    | nil => rw [hstk] at hrv; cases hrv
    | cons r _ =>
      rw [hstk] at hrv; simp only [takeResults, Option.some.injEq] at hrv; subst hrv
      rw [hm, hg]; exact hk r

-- =============================================================================
-- 3. Discharged Real-Bytecode `allKernelEnv` Call Helpers for `PWPn`
-- =============================================================================

theorem pwpn_call_r2_ctx_for2 {n : Nat} {locs g : Nat → UInt32} {m : ByteMem} {a0 a1 : UInt32} {rest is Q}
    (hk : ∀ ck : UInt32, PWPn allKernelEnv n is ⟨locs, g, m, ck :: rest⟩ Q) :
    PWPn allKernelEnv n (.call FuncId.r2_ctx_for2 :: is) ⟨locs, g, m, a1 :: a0 :: rest⟩ Q :=
  pwpn_call_readOnly1 (spec := spec_122) rfl allKernelEnv_122 rfl rfl hk

theorem pwpn_call_r2_is_redex_root {n : Nat} {locs g : Nat → UInt32} {m : ByteMem} {a0 : UInt32} {rest is Q}
    (hk : ∀ r : UInt32, PWPn allKernelEnv n is ⟨locs, g, m, r :: rest⟩ Q) :
    PWPn allKernelEnv n (.call FuncId.r2_is_redex_root :: is) ⟨locs, g, m, a0 :: rest⟩ Q :=
  pwpn_call_readOnly1 (spec := spec_116) rfl allKernelEnv_116 rfl rfl hk

theorem pwpn_call_r2_expr_flags {n : Nat} {locs g : Nat → UInt32} {m : ByteMem} {a0 : UInt32} {rest is Q}
    (hk : ∀ r : UInt32, PWPn allKernelEnv n is ⟨locs, g, m, r :: rest⟩ Q) :
    PWPn allKernelEnv n (.call FuncId.r2_expr_flags :: is) ⟨locs, g, m, a0 :: rest⟩ Q :=
  pwpn_call_readOnly1 (spec := spec_129) rfl allKernelEnv_129 rfl rfl hk

private theorem spec7_eq : spec_7 = { numParams := 1, numResults := 0, rawBytes := rawBody_stat_inc } := rfl
private theorem spec12_eq : spec_12 = { numParams := 2, numResults := 1, rawBytes := rawBody_cache_epoch_for } := rfl
private theorem spec13_eq : spec_13 = { numParams := 1, numResults := 1, rawBytes := rawBody_cache_epoch_valid } := rfl
private theorem spec123_eq : spec_123 = { numParams := 1, numResults := 1, rawBytes := rawBody_r2_expr_tag } := rfl
private theorem spec124_eq : spec_124 = { numParams := 1, numResults := 1, rawBytes := rawBody_r2_expr_a } := rfl
private theorem spec125_eq : spec_125 = { numParams := 1, numResults := 1, rawBytes := rawBody_r2_expr_b } := rfl
private theorem spec126_eq : spec_126 = { numParams := 1, numResults := 1, rawBytes := rawBody_r2_expr_c } := rfl
private theorem decode_r2_expr_a_pwpn :
    Decode.decodeBody rawBody_r2_expr_a = some ⟨0, [.i32Const 0x06800004, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]⟩ := rfl

theorem pwpn_call_cache_epoch_valid {n : Nat} {locs g : Nat → UInt32} {m : ByteMem} {ep : UInt32} {rest is Q}
    (hk : PWPn allKernelEnv n is ⟨locs, g, m, boolToU32 (cacheEpochValid g ep) :: rest⟩ Q) :
    PWPn allKernelEnv n (.call FuncId.cache_epoch_valid :: is) ⟨locs, g, m, ep :: rest⟩ Q := by
  have h : allKernelEnv FuncId.cache_epoch_valid = some { numParams := 1, numResults := 1, rawBytes := rawBody_cache_epoch_valid } :=
    by rw [allKernelEnv_satisfies_realDefEqCachedBytecodeEnv.h13, spec13_eq]
  refine pwpn_call_pwp h decode_cache_epoch_valid rfl ((cache_epoch_valid_triple allKernelEnv ep g m _ rfl).toPWP) ?_
  rintro st1 ⟨h1, h2, h3⟩ r hr; rw [h1] at hr; rw [h2, h3]; simp only [takeResults, Option.some.injEq] at hr; subst hr; exact hk

theorem pwpn_call_cache_epoch_for {n : Nat} {locs g : Nat → UInt32} {m : ByteMem} {a b : UInt32} {rest is Q}
    (hk : PWPn allKernelEnv n is ⟨locs, g, m, cacheEpochFor g a b :: rest⟩ Q) :
    PWPn allKernelEnv n (.call FuncId.cache_epoch_for :: is) ⟨locs, g, m, b :: a :: rest⟩ Q := by
  have h : allKernelEnv FuncId.cache_epoch_for = some { numParams := 2, numResults := 1, rawBytes := rawBody_cache_epoch_for } :=
    by rw [allKernelEnv_satisfies_realDefEqCachedBytecodeEnv.h12, spec12_eq]
  refine pwpn_call_pwp h decode_cache_epoch_for rfl ((cache_epoch_for_triple allKernelEnv a b g m _ rfl).toPWP) ?_
  rintro st1 ⟨h1, h2, h3⟩ r hr; rw [h1] at hr; rw [h2, h3]; simp only [takeResults, Option.some.injEq] at hr; subst hr; exact hk

theorem pwpn_call_expr_tag {n : Nat} {m : ByteMem} {g : Nat → UInt32} {env lctx} (A : ArenaValid m g env lctx)
    {e : UInt32} (heV : A.exprValid e) {locs rest is Q}
    (hk : PWPn allKernelEnv n is ⟨locs, g, m, (A.denoteExpr e).tag :: rest⟩ Q) :
    PWPn allKernelEnv n (.call FuncId.r2_expr_tag :: is) ⟨locs, g, m, e :: rest⟩ Q := by
  have h : allKernelEnv FuncId.r2_expr_tag = some { numParams := 1, numResults := 1, rawBytes := rawBody_r2_expr_tag } :=
    by rw [allKernelEnv_satisfies_realDefEqCoreBytecodeEnv.h123, spec123_eq]
  refine pwpn_call_pwp h DeclAlloc.decode_r2_expr_tag rfl ((r2_expr_tag_triple allKernelEnv A heV _ rfl).toPWP) ?_
  rintro st1 ⟨h1, h2, h3⟩ r hr; rw [h1] at hr; rw [h2, h3]; simp only [takeResults, Option.some.injEq] at hr; subst hr; exact hk

private theorem pwpn_call_expr_f {n fidx raw baseC off}
    (henv : allKernelEnv fidx = some { numParams := 1, numResults := 1, rawBytes := raw })
    (hdec : Decode.decodeBody raw = some ⟨0, [.i32Const baseC, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]⟩)
    (hoff : (0x06800000 : UInt32) + off = baseC) (hle : off.toNat ≤ 28)
    {m g env lctx} (A : ArenaValid m g env lctx) {e} (heV : A.exprValid e) {locs rest is Q}
    (hk : PWPn allKernelEnv n is ⟨locs, g, m, m.read32 (exprAddr e + off) :: rest⟩ Q) :
    PWPn allKernelEnv n (.call fidx :: is) ⟨locs, g, m, e :: rest⟩ Q := by
  refine pwpn_call_pwp henv hdec rfl ((r2_expr_field_triple allKernelEnv A hoff hle heV _ rfl).toPWP) ?_
  rintro st1 ⟨h1, h2, h3⟩ r hr; rw [h1] at hr; rw [h2, h3]; simp only [takeResults, Option.some.injEq] at hr; subst hr; exact hk

theorem pwpn_call_expr_a {n : Nat} {m g env lctx} (A : ArenaValid m g env lctx) {e} (heV : A.exprValid e) {locs rest is Q}
    (hk : PWPn allKernelEnv n is ⟨locs, g, m, m.read32 (exprAddr e + 4) :: rest⟩ Q) :
    PWPn allKernelEnv n (.call FuncId.r2_expr_a :: is) ⟨locs, g, m, e :: rest⟩ Q :=
  pwpn_call_expr_f (by rw [allKernelEnv_satisfies_realDefEqCoreBytecodeEnv.h124, spec124_eq]) decode_r2_expr_a_pwpn rfl (by decide) A heV hk

theorem pwpn_call_expr_b {n : Nat} {m g env lctx} (A : ArenaValid m g env lctx) {e} (heV : A.exprValid e) {locs rest is Q}
    (hk : PWPn allKernelEnv n is ⟨locs, g, m, m.read32 (exprAddr e + 8) :: rest⟩ Q) :
    PWPn allKernelEnv n (.call FuncId.r2_expr_b :: is) ⟨locs, g, m, e :: rest⟩ Q :=
  pwpn_call_expr_f (by rw [allKernelEnv_satisfies_realDefEqCoreBytecodeEnv.h125, spec125_eq]) decode_r2_expr_b rfl (by decide) A heV hk

theorem pwpn_call_expr_c {n : Nat} {m g env lctx} (A : ArenaValid m g env lctx) {e} (heV : A.exprValid e) {locs rest is Q}
    (hk : PWPn allKernelEnv n is ⟨locs, g, m, m.read32 (exprAddr e + 12) :: rest⟩ Q) :
    PWPn allKernelEnv n (.call FuncId.r2_expr_c :: is) ⟨locs, g, m, e :: rest⟩ Q :=
  pwpn_call_expr_f (by rw [allKernelEnv_satisfies_realDefEqCoreBytecodeEnv.h126, spec126_eq]) decode_r2_expr_c rfl (by decide) A heV hk

theorem pwpn_call_decl_val {n : Nat} {m g env lctx} (A : ArenaValid m g env lctx) {did} (hdLt : did.toNat < declMaxEntries) {locs rest is Q}
    (hk : PWPn allKernelEnv n is ⟨locs, g, m, m.read32 (declAddr did + 20) :: rest⟩ Q) :
    PWPn allKernelEnv n (.call FuncId.r2_decl_value :: is) ⟨locs, g, m, did :: rest⟩ Q := by
  refine pwpn_call_pwp allKernelEnv_satisfies_realDefEqCoreBytecodeEnv.h140 decode_r2_decl_value rfl
    ((r2_decl_field_triple allKernelEnv A (off := 20) rfl (by decide) hdLt _ rfl).toPWP) ?_
  rintro st1 ⟨h1, h2, h3⟩ r hr; rw [h1] at hr; rw [h2, h3]; dsimp only [spec_140, takeResults] at hr; cases hr; exact hk

theorem pwpn_call_decl_hints {n : Nat} {m g env lctx} (A : ArenaValid m g env lctx) {did} (hdLt : did.toNat < declMaxEntries) {locs rest is Q}
    (hk : PWPn allKernelEnv n is ⟨locs, g, m, m.read32 (declAddr did + 24) :: rest⟩ Q) :
    PWPn allKernelEnv n (.call FuncId.r2_decl_hints :: is) ⟨locs, g, m, did :: rest⟩ Q := by
  refine pwpn_call_pwp allKernelEnv_satisfies_realDefEqCoreBytecodeEnv.h141 decode_r2_decl_hints rfl
    ((r2_decl_field_triple allKernelEnv A (off := 24) rfl (by decide) hdLt _ rfl).toPWP) ?_
  rintro st1 ⟨h1, h2, h3⟩ r hr; rw [h1] at hr; rw [h2, h3]; dsimp only [spec_141, takeResults] at hr; cases hr; exact hk

theorem pwpn_call_stat_inc_knotFrame {n : Nat} {m : ByteMem} {g : Nat → UInt32} {env lctx}
    (A : ArenaValid m g env lctx) {addr : UInt32} (haddr : 28 ≤ addr.toNat ∧ addr.toNat + 4 ≤ 44) {locs rest is Q}
    (hk : ∀ m' (A' : ArenaValid m' g env lctx), KnotFrame A A' →
      A'.exprValid = A.exprValid → A'.denoteExpr = A.denoteExpr →
      m'.sizeBytes = m.sizeBytes → (∀ x : UInt32, 0x2C ≤ x.toNat → m'.read8 x = m.read8 x) →
      PWPn allKernelEnv n is ⟨locs, g, m', rest⟩ Q) :
    PWPn allKernelEnv n (.call FuncId.stat_inc :: is) ⟨locs, g, m, addr :: rest⟩ Q := by
  have h : allKernelEnv FuncId.stat_inc = some { numParams := 1, numResults := 0, rawBytes := rawBody_stat_inc } :=
    by rw [allKernelEnv_satisfies_knotBytecodeEnv.h7, spec7_eq]
  have hbd : addr.toNat + 4 ≤ m.sizeBytes := Nat.le_trans haddr.2 (Nat.le_trans (by decide) A.mem_size)
  refine pwpn_call_pwp h decode_stat_inc rfl ((stat_inc_triple allKernelEnv addr g m hbd (Nat.le_trans haddr.2 (by decide)) _ rfl).toPWP) ?_
  rintro st1 ⟨hstk, hg, hsz, hdisj⟩ r hr; rw [hstk] at hr; simp only [takeResults, Option.some.injEq] at hr; subst hr; rw [hg]
  have hge : ∀ x : UInt32, 0x2C ≤ x.toNat → st1.mem.read8 x = m.read8 x := fun x hx => hdisj x (Or.inr (by omega))
  let A' := ArenaValid.of_whnf_scratch_mod A hsz (fun x hx => hdisj x (by unfold WhnfScratchRegion at hx; omega)) (fun _ _ _ _ _ => rfl)
  have hF : KnotFrame A A' := by
    refine ⟨ArenaMono.refl A, hsz, rfl, rfl, rfl, rfl, rfl, fun x hx _ => (hge x (by omega)).symm,
      fun x hx _ => (hge x (by omega)).symm, fun x hx _ => (hge x (by omega)).symm, fun hAux e he nm ls hde => ?_⟩
    have hlt := A.expr_valid_lt e he; have hea := exprAddr_toNat e hlt
    have hr32 : ∀ c : UInt32, 0x2C ≤ c.toNat → c.toNat + 4 ≤ 2 ^ 32 → st1.mem.read32 c = m.read32 c := fun c hc hnw =>
      ByteMem.read32_eq_of_read8_eq (hge c hc)
        (hge (c + 1) (by rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl]; omega))
        (hge (c + 2) (by rw [UInt32.toNat_add, show (2 : UInt32).toNat = 2 from rfl]; omega))
        (hge (c + 3) (by rw [UInt32.toNat_add, show (3 : UInt32).toNat = 3 from rfl]; omega))
    have h8 : (exprAddr e + 8).toNat = (exprAddr e).toNat + 8 := by
      rw [UInt32.toNat_add, show (8 : UInt32).toNat = 8 from rfl]; unfold exprMaxEntries at hlt; omega
    have h12 : (exprAddr e + 12).toNat = (exprAddr e).toNat + 12 := by
      rw [UInt32.toNat_add, show (12 : UInt32).toNat = 12 from rfl]; unfold exprMaxEntries at hlt; omega
    rw [hr32 (exprAddr e + 8) (by omega) (by unfold exprMaxEntries at hlt; omega),
        hr32 (exprAddr e + 12) (by omega) (by unfold exprMaxEntries at hlt; omega)]
    exact hAux e he nm ls hde
  exact hk st1.mem A' hF rfl rfl hsz hge

theorem budget56Disjoint_of_agree_pwpn {m m' : ByteMem} {g g' : Nat → UInt32} {env lctx}
    {A : ArenaValid m g env lctx} (hB : Budget56Disjoint A)
    (A' : ArenaValid m' g' env lctx) (hEV : A'.exprValid = A.exprValid) (hg40 : g' 40 = g 40)
    (hag : memAgreeOn m m' 0x06800000 0x35000000) : Budget56Disjoint A' := by
  have hex : ∀ e off : UInt32, e.toNat < exprMaxEntries → off.toNat ≤ 28 →
      m'.read32 (exprAddr e + off) = m.read32 (exprAddr e + off) := fun e off he hoff => by
    have ha := exprAddr_toNat e he
    have hs : (exprAddr e + off).toNat = 0x06800000 + e.toNat * 32 + off.toNat := by
      rw [UInt32.toNat_add, ha]; unfold exprMaxEntries at he; omega
    exact (read32_eq_of_memAgreeOn hag (by omega) (by unfold exprMaxEntries at he; omega) (by unfold exprMaxEntries at he; omega)).symm
  have henv : ∀ s : UInt32, s.toNat ≤ 0x1FFFFF → m'.read32 (envHtAddr s) = m.read32 (envHtAddr s) := fun s hs => by
    have ha := envHtAddr_toNat s hs; exact (read32_eq_of_memAgreeOn hag (by omega) (by omega) (by omega)).symm
  have hdec : ∀ d off : UInt32, d.toNat < declMaxEntries → off.toNat ≤ 28 →
      m'.read32 (declAddr d + off) = m.read32 (declAddr d + off) := fun d off hd hoff => by
    have ha := declAddr_toNat d hd
    have hs : (declAddr d + off).toNat = 0x32800000 + d.toNat * 64 + off.toNat := by
      rw [UInt32.toNat_add, ha]; unfold declMaxEntries at hd; omega
    exact (read32_eq_of_memAgreeOn hag (by omega) (by unfold declMaxEntries at hd; omega) (by unfold declMaxEntries at hd; omega)).symm
  refine ⟨fun e he h3 h12 => ?_, fun s hs hne h12 => ?_⟩
  · rw [hEV] at he; have hlt := A.expr_valid_lt e he; have h0 := hex e 0 hlt (by decide); simp only [UInt32.add_zero] at h0
    rw [h0] at h3; rw [hex e 12 hlt (by decide)] at h12; rw [hex e 8 hlt (by decide)]; exact hB.1 e he h3 h12
  · rw [hg40] at hs; have hle := Nat.le_trans hs A.env_mask_bound; rw [henv s hle] at hne h12 ⊢
    have hdlt := (A.env_ht_sound s hs hne).1; rw [hdec _ 12 hdlt (by decide)] at h12; rw [hdec _ 8 hdlt (by decide)]; exact hB.2 s hs hne h12

theorem knotFrame_of_defEqCache_mod {m m' : ByteMem} {g : Nat → UInt32} {env lctx}
    (A : ArenaValid m g env lctx) (hsz : m'.sizeBytes = m.sizeBytes)
    (hdisj : ∀ x : UInt32, ¬ DefEqCacheRegion x.toNat → m'.read8 x = m.read8 x) :
    let A' := ArenaValid.of_whnf_scratch_mod A hsz (fun x hx => hdisj x (fun hc => hx (defEqCacheRegion_sub_scratch hc))) (fun _ _ _ _ _ => rfl)
    KnotFrame A A' ∧ A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr := by
  intro A'
  refine ⟨⟨ArenaMono.refl A, hsz, rfl, rfl, rfl, rfl, rfl,
    fun x _ h2 => (hdisj x (by unfold DefEqCacheRegion; omega)).symm,
    fun x _ h2 => (hdisj x (by unfold DefEqCacheRegion; omega)).symm,
    fun x h1 _ => (hdisj x (by unfold DefEqCacheRegion; omega)).symm, fun hAux e he nm ls hde => ?_⟩, rfl, rfl⟩
  have hlt := A.expr_valid_lt e he; have hea := exprAddr_toNat e hlt
  have hr32 : ∀ c : UInt32, c.toNat + 4 ≤ 0x37000000 → m'.read32 c = m.read32 c := fun c hc =>
    ByteMem.read32_eq_of_read8_eq (hdisj c (by unfold DefEqCacheRegion; omega))
      (hdisj (c + 1) (by unfold DefEqCacheRegion; rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl]; omega))
      (hdisj (c + 2) (by unfold DefEqCacheRegion; rw [UInt32.toNat_add, show (2 : UInt32).toNat = 2 from rfl]; omega))
      (hdisj (c + 3) (by unfold DefEqCacheRegion; rw [UInt32.toNat_add, show (3 : UInt32).toNat = 3 from rfl]; omega))
  have h8 : (exprAddr e + 8).toNat = (exprAddr e).toNat + 8 := by
    rw [UInt32.toNat_add, show (8 : UInt32).toNat = 8 from rfl]; unfold exprMaxEntries at hlt; omega
  have h12 : (exprAddr e + 12).toNat = (exprAddr e).toNat + 12 := by
    rw [UInt32.toNat_add, show (12 : UInt32).toNat = 12 from rfl]; unfold exprMaxEntries at hlt; omega
  rw [hr32 (exprAddr e + 8) (by unfold exprMaxEntries at hlt; omega),
      hr32 (exprAddr e + 12) (by unfold exprMaxEntries at hlt; omega)]
  exact hAux e he nm ls hde

end Proofs.WhnfDefEqSound
