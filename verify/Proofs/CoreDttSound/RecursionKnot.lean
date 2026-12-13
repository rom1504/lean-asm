import Proofs.InferAppBinder
import Proofs.WhnfDefEqSound
import Proofs.CoreDttSound.InferLet
import Proofs.VerticalF3Split.MonoContracts

/-!
  `Proofs.CoreDttSound.RecursionKnot` — Wave 26 Track 2:
  Fuel-Indexed Mutual-Recursion Knot for the Core DTT Engine on Real `Generated.All.allKernelEnv`.

  Closes the 16-function mutual-recursion cycle (`$infer_type`, `$chk_infer_{app,binder,lam,forall,let}`,
  `$chk_infer_sort`, `$ensure_sort`, `$chk_require_def_eq_types`, `$is_def_eq`, `$is_def_eq_types`,
  `$r2_is_def_eq_{core,cached}`, `$whnf`, `$whnf_core`, `$whnf_eval`) directly on real
  `Generated.All.allKernelEnv` (zero synthetic stubs!):
  1. Fuel-bounded `PWPn` calculus with strict fuel decrement on `.call` (`pwpn_call_step`),
     bridging `∀ n, PWPn` back to unbounded `PWP` and arbitrary-fuel `byteExecRaw`.
  2. Realistic monotone framing `KnotFrame A A'` (`ArenaMono A A'` + `memAgreeOn` on
     `[0x3C, 0x05000000)` and `[0x32800000, 0x35000000)`), allowing stat-counter writes in
     `[0, 0x2C)` (mechanically verified for real `spec_7` `$stat_inc`!) and speculative defeq
     budget writes in `[56, 60)` (`[0x38, 0x3C)`) without `AppOps.statInc_pwp`'s `st1.mem = m`.
  3. Zero-axiom `allKernelEnv` satisfiability of `KnotBytecodeEnv` (`rfl`) and 9 real-bytecode
     wrapper steps discharged directly from `decode_spec_*` + `pwpn_call_step`, leaving only
     the 7 non-wrapper single-step body transformers in `CoreDttKnotStepContracts`.
-/

namespace Proofs.CoreDttSound

open Wasm Wasm.Hoare Kernel Spec Generated.All Generated.Vertical Generated.Decoded
open Proofs.VerticalCore Proofs.VerticalF3 Proofs.WhnfDefEqSound
open Proofs.InferAppBinder (ArenaMono chkInferAppInstrs chkInferBinderInstrs
  ensureSortInstrs chkInferSortInstrs chkRequireDefEqTypesInstrs exprField_pwp
  decode_spec_206 decode_spec_207 decode_spec_226 decode_spec_235
  decode_spec_237 decode_spec_240 decode_spec_241 decode_spec_242)

-- 1. Fuel-Bounded `PWPn` Calculus & Strict Call Fuel Decrement

/-- Fuel-bounded partial weakest precondition: `Q` holds for every non-trapping
    execution of `instrs` with fuel `f ≤ n`. -/
def PWPn (env : ModuleEnv) (n : Nat) (instrs : List Instr) (st : ByteState) (Q : CtrlPred) : Prop :=
  ∀ f, f ≤ n → ∀ c st', byteEvalInstrs env f instrs st = .ok c st' → Q c st'
theorem pwpn_zero (env : ModuleEnv) (is : List Instr) (st : ByteState) (Q : CtrlPred) : PWPn env 0 is st Q :=
  fun f hf _ _ hev => by have := Nat.eq_zero_of_le_zero hf; subst this; cases hev
theorem pwpn_mono {env is st Q} {m n : Nat} (hle : m ≤ n) (h : PWPn env n is st Q) : PWPn env m is st Q := fun f hf => h f (Nat.le_trans hf hle)
theorem pwp_to_pwpn {env is st Q} (h : PWP env is st Q) (n : Nat) : PWPn env n is st Q := fun f _ => h f
theorem pwp_iff_forall_pwpn {env is st Q} : PWP env is st Q ↔ ∀ n : Nat, PWPn env n is st Q := ⟨fun h n => pwp_to_pwpn h n, fun h f => h f f (Nat.le_refl f)⟩
theorem pwpn_nil {env n st Q} (h : Q .normal st) : PWPn env n [] st Q := by
  intro f _ c st' hev; cases f with | zero => cases hev | succ _ => simp [byteEvalInstrs] at hev; rcases hev with ⟨rfl, rfl⟩; exact h
theorem pwpn_localGet {env n idx is locals g m stk Q} (h : PWPn env n is ⟨locals, g, m, locals idx :: stk⟩ Q) : PWPn env n (.localGet idx :: is) ⟨locals, g, m, stk⟩ Q := by
  intro f hf c st' hev; cases f with | zero => cases hev | succ f1 => cases f1 with | zero => cases hev | succ f2 => exact h (f2 + 1) (by omega) c st' hev
theorem pwpn_localSet {env n idx is locals g m v stk Q} (h : PWPn env n is ⟨setAt locals idx v, g, m, stk⟩ Q) : PWPn env n (.localSet idx :: is) ⟨locals, g, m, v :: stk⟩ Q := by
  intro f hf c st' hev; cases f with | zero => cases hev | succ f1 => cases f1 with | zero => cases hev | succ f2 => exact h (f2 + 1) (by omega) c st' hev
theorem pwpn_i32Const {env n v is locals g m stk Q} (h : PWPn env n is ⟨locals, g, m, v :: stk⟩ Q) : PWPn env n (.i32Const v :: is) ⟨locals, g, m, stk⟩ Q := by
  intro f hf c st' hev; cases f with | zero => cases hev | succ f1 => cases f1 with | zero => cases hev | succ f2 => exact h (f2 + 1) (by omega) c st' hev
theorem pwpn_i32Eqz {env n is locals g m a stk Q} (h : PWPn env n is ⟨locals, g, m, boolToU32 (a == 0) :: stk⟩ Q) : PWPn env n (.i32Eqz :: is) ⟨locals, g, m, a :: stk⟩ Q := by
  intro f hf c st' hev; cases f with | zero => cases hev | succ f1 => cases f1 with | zero => cases hev | succ f2 => exact h (f2 + 1) (by omega) c st' hev
theorem pwpn_i32Eq {env n is locals g m a b stk Q} (h : PWPn env n is ⟨locals, g, m, boolToU32 (a == b) :: stk⟩ Q) : PWPn env n (.i32Eq :: is) ⟨locals, g, m, b :: a :: stk⟩ Q := by
  intro f hf c st' hev; cases f with | zero => cases hev | succ f1 => cases f1 with | zero => cases hev | succ f2 => exact h (f2 + 1) (by omega) c st' hev
theorem pwpn_i32Ne {env n is locals g m a b stk Q} (h : PWPn env n is ⟨locals, g, m, boolToU32 (a != b) :: stk⟩ Q) : PWPn env n (.i32Ne :: is) ⟨locals, g, m, b :: a :: stk⟩ Q := by
  intro f hf c st' hev; cases f with | zero => cases hev | succ f1 => cases f1 with | zero => cases hev | succ f2 => exact h (f2 + 1) (by omega) c st' hev
theorem pwpn_ret {env n is st Q} (h : Q .ret st) : PWPn env n (.ret :: is) st Q := by
  intro f _ c st' hev; cases f with | zero => cases hev | succ f1 => cases f1 with | zero => cases hev | succ f2 => simp [byteEvalInstrs, byteEvalInstr] at hev; rcases hev with ⟨rfl, rfl⟩; exact h
theorem pwpn_ifElse {env n bt tb eb is locals g m} {cond : UInt32} {stk Q}
    (ht : (cond != 0) = true → PWPn env n tb ⟨locals, g, m, stk⟩ (fun c st1 =>
      match c with | .normal | .br 0 => PWPn env n is st1 Q | .br (d + 1) => Q (.br d) st1 | .ret => Q .ret st1))
    (he : (cond != 0) = false → PWPn env n eb ⟨locals, g, m, stk⟩ (fun c st1 =>
      match c with | .normal | .br 0 => PWPn env n is st1 Q | .br (d + 1) => Q (.br d) st1 | .ret => Q .ret st1)) :
    PWPn env n (.ifElse bt tb eb :: is) ⟨locals, g, m, cond :: stk⟩ Q := by
  intro f hf c st' hev; cases f with | zero => cases hev | succ f1 => cases f1 with | zero => cases hev | succ f2 =>
    simp only [byteEvalInstrs, byteEvalInstr] at hev
    have hbr : ∀ br, PWPn env n br ⟨locals, g, m, stk⟩ (fun c st1 =>
        match c with | .normal | .br 0 => PWPn env n is st1 Q | .br (d + 1) => Q (.br d) st1 | .ret => Q .ret st1) →
        (match (match byteEvalInstrs env f2 br ⟨locals, g, m, stk⟩ with
          | ByteEvalResult.ok .normal st1 => ByteEvalResult.ok .normal st1 | ByteEvalResult.ok (.br 0) st1 => ByteEvalResult.ok .normal st1
          | ByteEvalResult.ok (.br (d + 1)) st1 => ByteEvalResult.ok (.br d) st1 | ByteEvalResult.ok .ret st1 => ByteEvalResult.ok .ret st1 | ByteEvalResult.trap msg => ByteEvalResult.trap msg) with
         | ByteEvalResult.ok .normal st1 => byteEvalInstrs env (f2 + 1) is st1 | other => other) = ByteEvalResult.ok c st' → Q c st' := by
      intro br hP hE; cases h1 : byteEvalInstrs env f2 br ⟨locals, g, m, stk⟩ with
      | trap _ => rw [h1] at hE; cases hE
      | ok c1 st1 =>
        rw [h1] at hE; have hq := hP f2 (by omega) c1 st1 h1
        cases c1 with
        | normal => exact hq (f2 + 1) (by omega) c st' hE
        | ret => cases hE; exact hq
        | br d => cases d with | zero => exact hq (f2 + 1) (by omega) c st' hE | succ _ => cases hE; exact hq
    by_cases hc : (cond != 0) = true
    · simp only [hc, ↓reduceIte] at hev; exact hbr tb (ht hc) hev
    · have hcf : (cond != 0) = false := Bool.eq_false_iff.mpr hc
      simp only [hcf, Bool.false_eq_true, ↓reduceIte] at hev; exact hbr eb (he hcf) hev

/-- **Core Fuel-Decrement Call Rule (`pwpn_call_step_any`)**: `.call` consumes ≥ 2 fuel steps,
    so `PWPn env n` on the callee suffices for `PWPn env (n + 1)` on the caller! -/
theorem pwpn_call_step_any {env : ModuleEnv} {n fidx : Nat} {spec : FuncSpec} {is : List Instr} {locals g : Nat → UInt32}
    {m : ByteMem} {stk args callerStk : List UInt32} {Q Qcallee : CtrlPred} (henv : env fidx = some spec)
    (hpop : popArgs spec.numParams stk = some (args, callerStk))
    (hcallee : ∀ body, Decode.decodeBody spec.rawBytes = some body → PWPn env n body.instrs ⟨initLocals args, g, m, []⟩ Qcallee)
    (hcont : ∀ cb resSt, (cb = .normal ∨ cb = .ret) → Qcallee cb resSt → ∀ retVals, takeResults spec.numResults resSt.stack = some retVals →
      PWPn env n is ⟨locals, resSt.globals, resSt.mem, retVals ++ callerStk⟩ Q) :
    PWPn env (n + 1) (.call fidx :: is) ⟨locals, g, m, stk⟩ Q := by
  intro f hf c st' hev; cases f with | zero => cases hev | succ f1 => cases f1 with | zero => cases hev | succ f2 =>
    simp only [byteEvalInstrs, byteEvalInstr, henv] at hev
    cases hdec : Decode.decodeBody spec.rawBytes with
    | none => rw [hdec] at hev; cases hev
    | some body =>
      rw [hdec] at hev; dsimp only at hev; rw [hpop] at hev; dsimp only at hev
      cases hcb : byteEvalInstrs env f2 body.instrs ⟨initLocals args, g, m, []⟩ with
      | trap _ => rw [hcb] at hev; cases hev
      | ok cb resSt =>
        rw [hcb] at hev; have hQc := hcallee body hdec f2 (by omega) cb resSt hcb
        cases cb with | br _ => cases hev | normal | ret =>
          dsimp only at hev
          cases htk : takeResults spec.numResults resSt.stack with
          | none => rw [htk] at hev; cases hev
          | some rv => rw [htk] at hev; dsimp only at hev; exact hcont _ resSt (by simp) hQc rv htk (f2 + 1) (by omega) c st' hev
theorem pwpn_call_step {env : ModuleEnv} {n fidx : Nat} {spec : FuncSpec} {myBody : FuncBody} {is : List Instr} {locals g : Nat → UInt32}
    {m : ByteMem} {stk args callerStk : List UInt32} {Q Qcallee : CtrlPred} (henv : env fidx = some spec)
    (hdecElim : ∀ body, Decode.decodeBody spec.rawBytes = some body → body = myBody) (hpop : popArgs spec.numParams stk = some (args, callerStk))
    (hcallee : PWPn env n myBody.instrs ⟨initLocals args, g, m, []⟩ Qcallee)
    (hcont : ∀ cb resSt, (cb = .normal ∨ cb = .ret) → Qcallee cb resSt → ∀ retVals, takeResults spec.numResults resSt.stack = some retVals →
      PWPn env n is ⟨locals, resSt.globals, resSt.mem, retVals ++ callerStk⟩ Q) :
    PWPn env (n + 1) (.call fidx :: is) ⟨locals, g, m, stk⟩ Q :=
  pwpn_call_step_any henv hpop (fun body hdec => hdecElim body hdec ▸ hcallee) hcont
theorem pwpn_call_step_le {env : ModuleEnv} {n fidx : Nat} {spec : FuncSpec} {myBody : FuncBody} {is : List Instr} {locals g : Nat → UInt32}
    {m : ByteMem} {stk args callerStk : List UInt32} {Q Qcallee : CtrlPred} (henv : env fidx = some spec)
    (hdecElim : ∀ body, Decode.decodeBody spec.rawBytes = some body → body = myBody) (hpop : popArgs spec.numParams stk = some (args, callerStk))
    (hcallee : PWPn env n myBody.instrs ⟨initLocals args, g, m, []⟩ Qcallee)
    (hcont : ∀ cb resSt, (cb = .normal ∨ cb = .ret) → Qcallee cb resSt → ∀ retVals, takeResults spec.numResults resSt.stack = some retVals →
      PWPn env n is ⟨locals, resSt.globals, resSt.mem, retVals ++ callerStk⟩ Q) :
    PWPn env n (.call fidx :: is) ⟨locals, g, m, stk⟩ Q :=
  pwpn_mono (Nat.le_succ n) (pwpn_call_step henv hdecElim hpop hcallee hcont)
private theorem takeResults_one_eq {stk rv} (h : takeResults 1 stk = some rv) : ∃ v, rv = [v] := by
  cases stk with | nil => cases h | cons x _ => simp [takeResults] at h; exact ⟨x, h.symm⟩

/-- Bridge from `∀ n, PWPn` to arbitrary-fuel `byteExecRaw`. -/
theorem byteExecRaw_of_forall_pwpn {env : ModuleEnv} {raw : List UInt8} {myBody : FuncBody}
    {args res : List UInt32} {g g' : Nat → UInt32} {m m' : ByteMem} {f : Nat} {Q : CtrlPred}
    (hdecElim : ∀ b, Decode.decodeBody raw = some b → b = myBody)
    (hp : ∀ n : Nat, PWPn env n myBody.instrs ⟨initLocals args, g, m, []⟩ Q)
    (hexec : byteExecRaw env f raw args g m = some (res, g', m')) :
    ∃ c st', (c = .normal ∨ c = .ret) ∧ st'.stack = res ∧ st'.globals = g' ∧ st'.mem = m' ∧ Q c st' := by
  unfold byteExecRaw at hexec
  cases hdec : Decode.decodeBody raw with
  | none => rw [hdec] at hexec; cases hexec
  | some b =>
    rw [hdec] at hexec; dsimp only at hexec; have hEq := hdecElim b hdec; subst b
    cases hev : byteEvalInstrs env f myBody.instrs ⟨initLocals args, g, m, []⟩ with
    | trap _ => rw [hev] at hexec; cases hexec
    | ok c st' =>
      rw [hev] at hexec; cases c with | br _ => cases hexec | normal | ret =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hexec; obtain ⟨rfl, rfl, rfl⟩ := hexec
        exact ⟨_, st', by simp, rfl, rfl, rfl, hp f f (Nat.le_refl f) _ st' hev⟩

-- 2. Monotone `KnotFrame` (Allows Stat Counters `[0, 0x2C)` & Budget `[56, 60)`)

/-- Invariant predicate over monotone `ArenaValid` states for the recursion knot. -/
abbrev KnotInv (env : VEnv) := ∀ {m g lctx}, ArenaValid m g env lctx → Prop

/-- Monotone state-extension relation for the Core DTT mutual-recursion knot.
    Allows level/expr arena growth (`ArenaMono A1 A2`), cache/scratch updates,
    stat-counter writes in `[0, 0x2C)`, `r2_ctx_key` cache writes in `[0x2C, 0x38)`,
    and speculative defeq budget writes in `[56, 60)` (`[0x38, 0x3C)`), while preserving
    `g 5/6/10/40/41`, `sizeBytes`, `[0x3C, 0x05000000)`, `[0x32800000, 0x35000000)`, and `AuxDisjExpr`. -/
def KnotFrame {m1 m2 : ByteMem} {g1 g2 : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A1 : ArenaValid m1 g1 env lctx) (A2 : ArenaValid m2 g2 env lctx) : Prop :=
  ArenaMono A1 A2 ∧ m2.sizeBytes = m1.sizeBytes ∧
  g2 5 = g1 5 ∧ g2 6 = g1 6 ∧ g2 10 = g1 10 ∧ g2 40 = g1 40 ∧ g2 41 = g1 41 ∧
  memAgreeOn m1 m2 0x3C 0x05000000 ∧ memAgreeOn m1 m2 0x32800000 0x35000000 ∧
  (AuxDisjExpr A1 → AuxDisjExpr A2)
theorem KnotFrame.refl {m g env lctx} (A : ArenaValid m g env lctx) : KnotFrame A A :=
  ⟨ArenaMono.refl A, rfl, rfl, rfl, rfl, rfl, rfl, memAgreeOn_refl m _ _, memAgreeOn_refl m _ _, id⟩
theorem KnotFrame.trans {m1 m2 m3 g1 g2 g3 env lctx}
    {A1 : ArenaValid m1 g1 env lctx} {A2 : ArenaValid m2 g2 env lctx} {A3 : ArenaValid m3 g3 env lctx}
    (h12 : KnotFrame A1 A2) (h23 : KnotFrame A2 A3) : KnotFrame A1 A3 :=
  ⟨ArenaMono.trans h12.1 h23.1, h23.2.1.trans h12.2.1,
   h23.2.2.1.trans h12.2.2.1, h23.2.2.2.1.trans h12.2.2.2.1, h23.2.2.2.2.1.trans h12.2.2.2.2.1,
   h23.2.2.2.2.2.1.trans h12.2.2.2.2.2.1, h23.2.2.2.2.2.2.1.trans h12.2.2.2.2.2.2.1,
   memAgreeOn_trans h12.2.2.2.2.2.2.2.1 h23.2.2.2.2.2.2.2.1,
   memAgreeOn_trans h12.2.2.2.2.2.2.2.2.1 h23.2.2.2.2.2.2.2.2.1,
   fun h => h23.2.2.2.2.2.2.2.2.2 (h12.2.2.2.2.2.2.2.2.2 h)⟩
private theorem read32_eq_of_ge {m m' : ByteMem} {lo : Nat}
    (hdisj : ∀ x : UInt32, lo ≤ x.toNat → m'.read8 x = m.read8 x)
    (c : UInt32) (hc : lo ≤ c.toNat) (hnw : c.toNat + 4 ≤ 2 ^ 32) : m'.read32 c = m.read32 c :=
  ByteMem.read32_eq_of_read8_eq (hdisj c hc)
    (hdisj (c + 1) (by rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl]; omega))
    (hdisj (c + 2) (by rw [UInt32.toNat_add, show (2 : UInt32).toNat = 2 from rfl]; omega))
    (hdisj (c + 3) (by rw [UInt32.toNat_add, show (3 : UInt32).toNat = 3 from rfl]; omega))
private theorem auxDisj_of_ge {m m' : ByteMem} {g g' : Nat → UInt32} {env lctx} {lo : Nat}
    {A : ArenaValid m g env lctx} {A' : ArenaValid m' g' env lctx}
    (hlo : lo ≤ 0x06800000) (heV : A'.exprValid = A.exprValid) (heD : A'.denoteExpr = A.denoteExpr)
    (hr32 : ∀ c : UInt32, lo ≤ c.toNat → c.toNat + 4 ≤ 2 ^ 32 → m'.read32 c = m.read32 c) :
    AuxDisjExpr A → AuxDisjExpr A' := by
  intro hAux e he n ls hde; rw [heV] at he; rw [heD] at hde
  have hlt := A.expr_valid_lt e he; have hea := exprAddr_toNat e hlt
  have h8 : (exprAddr e + 8).toNat = (exprAddr e).toNat + 8 := by
    rw [UInt32.toNat_add, show (8 : UInt32).toNat = 8 from rfl]; unfold exprMaxEntries at hlt; omega
  have h12 : (exprAddr e + 12).toNat = (exprAddr e).toNat + 12 := by
    rw [UInt32.toNat_add, show (12 : UInt32).toNat = 12 from rfl]; unfold exprMaxEntries at hlt; omega
  rw [hr32 (exprAddr e + 8) (by omega) (by unfold exprMaxEntries at hlt; omega),
      hr32 (exprAddr e + 12) (by omega) (by unfold exprMaxEntries at hlt; omega)]
  exact hAux e he n ls hde

/-- Real Wasm32 `$stat_inc` (`spec_7`) at any stat counter address in `[0, 0x2C)` preserves
    `ArenaValid` and `KnotFrame` — ZERO reliance on `AppOps.statInc_pwp`'s old `st1.mem = m`! -/
theorem stat_inc_pwp_knotFrame {env : VEnv} {lctx : VLctx} {m : ByteMem} {g : Nat → UInt32}
    (A : ArenaValid m g env lctx) {addr : UInt32} (haddr : addr.toNat + 4 ≤ 0x2C) :
    PWP allKernelEnv [.localGet 0, .localGet 0, .i32Load 2 0, .i32Const 1, .i32Add, .i32Store 2 0]
      ⟨initLocals [addr], g, m, []⟩
      (fun c st' => (c = .normal ∨ c = .ret) → st'.stack = [] ∧ st'.globals = g ∧
        ∃ A' : ArenaValid st'.mem st'.globals env lctx, KnotFrame A A') := by
  apply Wasm.Hoare.pwp_localGet; apply Wasm.Hoare.pwp_localGet; apply Wasm.Hoare.pwp_i32Load; intro _ _ _
  apply Wasm.Hoare.pwp_i32Const; apply Wasm.Hoare.pwp_i32Add; apply Wasm.Hoare.pwp_i32Store; intro ea2 hea2 _ m' hm'
  have hea2Eq : ea2 = addr := by simp [effectiveAddr, initLocals] at hea2; exact hea2.2.symm
  subst hea2Eq
  have hdisj : ∀ x : UInt32, 0x2C ≤ x.toNat → m'.read8 x = m.read8 x := fun x hx =>
    ByteMem.read8_store32_disjoint hm' (by omega) (Or.inr (by omega))
  have hr32 := @read32_eq_of_ge m m' 0x2C hdisj
  let A' : ArenaValid m' g env lctx :=
    A.preserveDisjoint (ByteMem.store32_sizeBytes hm')
      (fun x hx _ => (hdisj x hx).symm) (fun x hx _ => (hdisj x (by omega)).symm)
      (fun x hx _ => (hdisj x (by omega)).symm) (fun s hs => by
        dsimp only
        have hsh : (s <<< 4).toNat = s.toNat * 16 := by
          rw [UInt32.toNat_shiftLeft, show (4 : UInt32).toNat % 32 = 4 by decide, Nat.shiftLeft_eq]; omega
        have hbase : ((0x36000000 : UInt32) + (s <<< 4)).toNat = 0x36000000 + s.toNat * 16 := by
          rw [UInt32.toNat_add, hsh, show (0x36000000 : UInt32).toNat = 0x36000000 from rfl]; omega
        have hc0 := hr32 ((0x36000000 : UInt32) + (s <<< 4)) (by omega) (by omega)
        have hcOff : ∀ off : UInt32, off.toNat ≤ 12 → m'.read32 ((0x36000000 : UInt32) + (s <<< 4) + off) =
            m.read32 ((0x36000000 : UInt32) + (s <<< 4) + off) := fun off hoff =>
          hr32 _ (by rw [UInt32.toNat_add, hbase]; omega) (by rw [UInt32.toNat_add, hbase]; omega)
        intro heV hep hlk hval hty
        rw [hc0] at heV hlk; rw [hcOff 4 (by decide)] at hlk; rw [hcOff 8 (by decide)] at hval hty
        rw [hcOff 12 (by decide)] at hep
        rw [r2CtxForKey_eq_of_memAgreeOn (A.expr_valid_lt _ heV) A.lctx_sp_bound
          (fun x hx _ => (hdisj x hx).symm) (fun x hx _ => (hdisj x (by omega)).symm)] at hlk
        rw [hc0, hcOff 8 (by decide)]; exact A.infer_cache_sound s hs heV hep hlk hval hty)
  apply Wasm.Hoare.pwp_nil
  exact fun _ => ⟨rfl, rfl, A', ArenaMono.refl A, ByteMem.store32_sizeBytes hm',
    rfl, rfl, rfl, rfl, rfl, fun x hx _ => (hdisj x (by omega)).symm,
    fun x hx _ => (hdisj x (by omega)).symm, auxDisj_of_ge (by decide) rfl rfl hr32⟩

/-- Writing the `[56, 60)` (`0x38`) speculative defeq budget word or updating `g 37`
    preserves `ArenaValid` and `KnotFrame`. -/
theorem budget56_preserves_knotFrame {env : VEnv} {lctx : VLctx} {m m' : ByteMem}
    {g g' : Nat → UInt32} (A : ArenaValid m g env lctx) (hB56 : Budget56Disjoint A)
    (hsize : m'.sizeBytes = m.sizeBytes)
    (hmem : ∀ x : UInt32, ¬ (56 ≤ x.toNat ∧ x.toNat < 60) → m'.read8 x = m.read8 x)
    (hglob : ∀ i : Nat, i ≠ 37 → g' i = g i) :
    ∃ A' : ArenaValid m' g' env lctx, KnotFrame A A' :=
  ⟨ArenaValid.of_budget56_g37_mod A hB56 hsize hmem hglob, ArenaMono.refl A, hsize,
   hglob 5 (by decide), hglob 6 (by decide), hglob 10 (by decide), hglob 40 (by decide), hglob 41 (by decide),
   fun x hx _ => (hmem x (by omega)).symm, fun x hx _ => (hmem x (by omega)).symm,
   auxDisj_of_ge (by decide) rfl rfl (@read32_eq_of_ge m m' 60 (fun x hx => hmem x (by omega)))⟩

-- 3. Real Bytecode Environment (`KnotBytecodeEnv`) & Zero-Axiom Satisfiability

/-- Purely syntactic Wasm32 bytecode bindings for all 20 functions in the Core DTT
    mutual-recursion knot (ZERO synthetic decode stubs). -/
structure KnotBytecodeEnv (envM : ModuleEnv) : Prop where
  h4   : envM FuncId.set_error = some spec_4
  h7   : envM FuncId.stat_inc = some spec_7
  h183 : envM FuncId.whnf_eval = some spec_183
  h184 : envM FuncId.whnf_core = some spec_184
  h187 : envM FuncId.whnf = some spec_187
  h202 : envM FuncId.r2_is_def_eq_core = some spec_202
  h203 : envM FuncId.is_def_eq = some spec_203
  h204 : envM FuncId.is_def_eq_types = some spec_204
  h205 : envM FuncId.r2_is_def_eq_cached = some spec_205
  h206 : envM FuncId.chk_expr_tag = some spec_206
  h207 : envM FuncId.chk_expr_a = some spec_207
  h226 : envM FuncId.ensure_sort = some spec_226
  h234 : envM FuncId.chk_infer_app = some spec_234
  h235 : envM FuncId.chk_infer_sort = some spec_235
  h237 : envM FuncId.chk_require_def_eq_types = some spec_237
  h240 : envM FuncId.chk_infer_binder = some spec_240
  h241 : envM FuncId.chk_infer_lam = some spec_241
  h242 : envM FuncId.chk_infer_forall = some spec_242
  h243 : envM FuncId.chk_infer_let = some spec_243
  h244 : envM FuncId.infer_type = some spec_244

set_option maxRecDepth 8192 in
/-- **Zero-Axiom Mechanical Satisfiability**: `Generated.All.allKernelEnv` satisfies
    every single field of `KnotBytecodeEnv` by `rfl`! -/
theorem allKernelEnv_satisfies_knotBytecodeEnv : KnotBytecodeEnv allKernelEnv where
  h4 := rfl; h7 := rfl; h183 := rfl; h184 := rfl; h187 := rfl; h202 := rfl; h203 := rfl
  h204 := rfl; h205 := rfl; h206 := rfl; h207 := rfl; h226 := rfl; h234 := rfl; h235 := rfl
  h237 := rfl; h240 := rfl; h241 := rfl; h242 := rfl; h243 := rfl; h244 := rfl

-- 4. Fuel-Indexed Core DTT Soundness Predicates & 9 Real-Bytecode Wrapper Steps
def InferPost {env : VEnv} (Inv : KnotInv env) {m g lctx} (A : ArenaValid m g env lctx) (e : UInt32) : CtrlPred :=
  fun c st' => (c = .normal ∨ c = .ret) → ∀ ty, takeResults 1 st'.stack = some [ty] → ty ≠ 0 →
    ∃ A' : ArenaValid st'.mem st'.globals env lctx, KnotFrame A A' ∧ Inv A' ∧ A'.exprValid ty ∧ Spec.HasType env lctx (A.denoteExpr e) (A'.denoteExpr ty)
def DefEqPost {env : VEnv} (Inv : KnotInv env) {m g lctx} (A : ArenaValid m g env lctx) (e1 e2 : UInt32) : CtrlPred :=
  fun c st' => (c = .normal ∨ c = .ret) → ∀ r, takeResults 1 st'.stack = some [r] →
    ∃ A' : ArenaValid st'.mem st'.globals env lctx, KnotFrame A A' ∧ Inv A' ∧ (r ≠ 0 → Spec.IsDefEq env lctx (A.denoteExpr e1) (A.denoteExpr e2))
def WhnfPost {env : VEnv} (Inv : KnotInv env) {m g lctx} (A : ArenaValid m g env lctx) (e : UInt32) : CtrlPred :=
  fun c st' => (c = .normal ∨ c = .ret) → ∀ w, takeResults 1 st'.stack = some [w] → w ≠ 0 →
    ∃ A' : ArenaValid st'.mem st'.globals env lctx, KnotFrame A A' ∧ Inv A' ∧ A'.exprValid w ∧ Spec.IsDefEq env lctx (A.denoteExpr e) (A'.denoteExpr w)
def EnsureSortPost {env : VEnv} (Inv : KnotInv env) {m g lctx} (A : ArenaValid m g env lctx) (e : UInt32) : CtrlPred :=
  fun c st' => (c = .normal ∨ c = .ret) → ∀ u, takeResults 1 st'.stack = some [u] → u ≠ 4294967295 →
    ∃ A' : ArenaValid st'.mem st'.globals env lctx, KnotFrame A A' ∧ Inv A' ∧ A'.lvlValid u ∧ Spec.IsDefEq env lctx (A.denoteExpr e) (.sort (A'.denoteLevel u))
def InferSortPost {env : VEnv} (Inv : KnotInv env) {m g lctx} (A : ArenaValid m g env lctx) (e : UInt32) : CtrlPred :=
  fun c st' => (c = .normal ∨ c = .ret) → ∀ u, takeResults 1 st'.stack = some [u] → u ≠ 4294967295 →
    ∃ A' : ArenaValid st'.mem st'.globals env lctx, KnotFrame A A' ∧ Inv A' ∧ A'.lvlValid u ∧ Spec.HasType env lctx (A.denoteExpr e) (.sort (A'.denoteLevel u))
def RequireDefEqPost {env : VEnv} (Inv : KnotInv env) {m g lctx} (A : ArenaValid m g env lctx) (e1 e2 : UInt32) : CtrlPred :=
  fun c st' => (c = .normal ∨ c = .ret) → ∀ r, takeResults 1 st'.stack = some [r] → r ≠ 0 →
    ∃ A' : ArenaValid st'.mem st'.globals env lctx, KnotFrame A A' ∧ Inv A' ∧ Spec.IsDefEq env lctx (A.denoteExpr e1) (A.denoteExpr e2)
def FuelInferSound (env : VEnv) (Inv : KnotInv env) (n : Nat) : Prop :=
  ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ e, A.exprValid e → InferReady g (A.denoteExpr e) →
    ∀ body, Decode.decodeBody spec_244.rawBytes = some body → PWPn allKernelEnv n body.instrs ⟨initLocals [e], g, m, []⟩ (InferPost Inv A e)
def FuelInferAppSound (env : VEnv) (Inv : KnotInv env) (n : Nat) : Prop :=
  ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ e, A.exprValid e → InferReady g (A.denoteExpr e) → PWPn allKernelEnv n chkInferAppInstrs ⟨initLocals [e], g, m, []⟩ (InferPost Inv A e)
def FuelInferBinderSound (env : VEnv) (Inv : KnotInv env) (n : Nat) : Prop :=
  ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ e isF, A.exprValid e → InferReady g (A.denoteExpr e) → PWPn allKernelEnv n chkInferBinderInstrs ⟨initLocals [e, isF], g, m, []⟩ (InferPost Inv A e)
def FuelInferLamSound (env : VEnv) (Inv : KnotInv env) (n : Nat) : Prop :=
  ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ e, A.exprValid e → InferReady g (A.denoteExpr e) → PWPn allKernelEnv n Proofs.InferAppBinder.chkInferLamInstrs ⟨initLocals [e], g, m, []⟩ (InferPost Inv A e)
def FuelInferForallSound (env : VEnv) (Inv : KnotInv env) (n : Nat) : Prop :=
  ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ e, A.exprValid e → InferReady g (A.denoteExpr e) → PWPn allKernelEnv n Proofs.InferAppBinder.chkInferForallInstrs ⟨initLocals [e], g, m, []⟩ (InferPost Inv A e)
def FuelInferLetSound (env : VEnv) (Inv : KnotInv env) (n : Nat) : Prop :=
  ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ e, A.exprValid e → InferReady g (A.denoteExpr e) → PWPn allKernelEnv n body_chk_infer_let.instrs ⟨initLocals [e], g, m, []⟩ (InferPost Inv A e)
def FuelDefEqCoreSound (env : VEnv) (Inv : KnotInv env) (n : Nat) : Prop :=
  ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ e1 e2 isType, A.exprValid e1 → A.exprValid e2 → PWPn allKernelEnv n body_r2_is_def_eq_core.instrs ⟨initLocals [e1, e2, isType], g, m, []⟩ (DefEqPost Inv A e1 e2)
def FuelDefEqCachedSound (env : VEnv) (Inv : KnotInv env) (n : Nat) : Prop :=
  ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ e1 e2 isType, A.exprValid e1 → A.exprValid e2 → PWPn allKernelEnv n body_r2_is_def_eq_cached.instrs ⟨initLocals [e1, e2, isType], g, m, []⟩ (DefEqPost Inv A e1 e2)
def FuelIsDefEqSound (env : VEnv) (Inv : KnotInv env) (n : Nat) : Prop :=
  ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ e1 e2, A.exprValid e1 → A.exprValid e2 → PWPn allKernelEnv n [.localGet 0, .localGet 1, .i32Const 0, .call FuncId.r2_is_def_eq_cached] ⟨initLocals [e1, e2], g, m, []⟩ (DefEqPost Inv A e1 e2)
def FuelDefEqSound (env : VEnv) (Inv : KnotInv env) (n : Nat) : Prop :=
  ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ e1 e2, A.exprValid e1 → A.exprValid e2 → PWPn allKernelEnv n [.localGet 0, .localGet 1, .i32Const 1, .call FuncId.r2_is_def_eq_cached] ⟨initLocals [e1, e2], g, m, []⟩ (DefEqPost Inv A e1 e2)
def FuelWhnfEvalSound (env : VEnv) (Inv : KnotInv env) (n : Nat) : Prop :=
  ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ e mode, A.exprValid e → ∀ body, Decode.decodeBody spec_183.rawBytes = some body → PWPn allKernelEnv n body.instrs ⟨initLocals [e, mode], g, m, []⟩ (WhnfPost Inv A e)
def FuelWhnfCoreSound (env : VEnv) (Inv : KnotInv env) (n : Nat) : Prop :=
  ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ e, A.exprValid e → PWPn allKernelEnv n whnfCoreInstrs ⟨initLocals [e], g, m, []⟩ (WhnfPost Inv A e)
def FuelWhnfSound (env : VEnv) (Inv : KnotInv env) (n : Nat) : Prop :=
  ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ e, A.exprValid e → PWPn allKernelEnv n whnfInstrs ⟨initLocals [e], g, m, []⟩ (WhnfPost Inv A e)
def FuelEnsureSortSound (env : VEnv) (Inv : KnotInv env) (n : Nat) : Prop :=
  ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ e, A.exprValid e → PWPn allKernelEnv n ensureSortInstrs ⟨initLocals [e], g, m, []⟩ (EnsureSortPost Inv A e)
def FuelInferSortSound (env : VEnv) (Inv : KnotInv env) (n : Nat) : Prop :=
  ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ e, A.exprValid e → InferReady g (A.denoteExpr e) → PWPn allKernelEnv n chkInferSortInstrs ⟨initLocals [e], g, m, []⟩ (InferSortPost Inv A e)
def FuelRequireDefEqTypesSound (env : VEnv) (Inv : KnotInv env) (n : Nat) : Prop :=
  ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ e1 e2, A.exprValid e1 → A.exprValid e2 → PWPn allKernelEnv n chkRequireDefEqTypesInstrs ⟨initLocals [e1, e2], g, m, []⟩ (RequireDefEqPost Inv A e1 e2)
private theorem decode_spec_4_knot : Decode.decodeBody spec_4.rawBytes = some ⟨0, Proofs.DeclAlloc.setErrorInstrs⟩ := rfl
private theorem decode_spec_187_knot : Decode.decodeBody spec_187.rawBytes = some ⟨0, whnfInstrs⟩ := rfl
private theorem decode_spec_204_knot :
    Decode.decodeBody spec_204.rawBytes = some ⟨0, [.localGet 0, .localGet 1, .i32Const 1, .call FuncId.r2_is_def_eq_cached]⟩ := rfl
private theorem fuel_binder_wrapper_step {env Inv n} (isF : UInt32) (hB : FuelInferBinderSound env Inv n) :
    ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ e, A.exprValid e → InferReady g (A.denoteExpr e) →
      PWPn allKernelEnv (n + 1) [.localGet 0, .i32Const isF, .call FuncId.chk_infer_binder] ⟨initLocals [e], g, m, []⟩ (InferPost Inv A e) := by
  intro m g lctx A hInv e heV heR; apply pwpn_localGet; apply pwpn_i32Const
  refine pwpn_call_step allKernelEnv_satisfies_knotBytecodeEnv.h240 (fun b hb => Option.some.inj (hb.symm.trans decode_spec_240)) rfl (hB A hInv e isF heV heR) ?_
  intro cb resSt hcb hPost rv hrv; obtain ⟨ty, rfl⟩ := takeResults_one_eq hrv
  apply pwpn_nil; intro _ ty' htk hty'
  simp only [List.append_nil, takeResults, Option.some.injEq, List.cons.injEq, and_true] at htk; subst htk; exact hPost hcb ty hrv hty'
theorem fuel_chk_infer_lam_step {env Inv n} (hB : FuelInferBinderSound env Inv n) : FuelInferLamSound env Inv (n + 1) := fuel_binder_wrapper_step 0 hB
theorem fuel_chk_infer_forall_step {env Inv n} (hB : FuelInferBinderSound env Inv n) : FuelInferForallSound env Inv (n + 1) := fuel_binder_wrapper_step 1 hB
private theorem fuel_whnf_wrapper_step {env Inv n} (mode : UInt32) (hW : FuelWhnfEvalSound env Inv n) :
    ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ e, A.exprValid e →
      PWPn allKernelEnv (n + 1) [.localGet 0, .i32Const mode, .call FuncId.whnf_eval] ⟨initLocals [e], g, m, []⟩ (WhnfPost Inv A e) := by
  intro m g lctx A hInv e heV; apply pwpn_localGet; apply pwpn_i32Const
  refine pwpn_call_step_any allKernelEnv_satisfies_knotBytecodeEnv.h183 rfl (hW A hInv e mode heV) ?_
  intro cb resSt hcb hPost rv hrv; obtain ⟨w, rfl⟩ := takeResults_one_eq hrv
  apply pwpn_nil; intro _ w' htk hw'
  simp only [List.append_nil, takeResults, Option.some.injEq, List.cons.injEq, and_true] at htk; subst htk; exact hPost hcb w hrv hw'
theorem fuel_whnf_core_step {env Inv n} (hW : FuelWhnfEvalSound env Inv n) : FuelWhnfCoreSound env Inv (n + 1) := fuel_whnf_wrapper_step 0 hW
theorem fuel_whnf_step {env Inv n} (hW : FuelWhnfEvalSound env Inv n) : FuelWhnfSound env Inv (n + 1) := fuel_whnf_wrapper_step 1 hW
private theorem fuel_defeq_wrapper_step {env Inv n} (isType : UInt32) (hC : FuelDefEqCachedSound env Inv n) :
    ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ e1 e2, A.exprValid e1 → A.exprValid e2 →
      PWPn allKernelEnv (n + 1) [.localGet 0, .localGet 1, .i32Const isType, .call FuncId.r2_is_def_eq_cached]
        ⟨initLocals [e1, e2], g, m, []⟩ (DefEqPost Inv A e1 e2) := by
  intro m g lctx A hInv e1 e2 h1V h2V; apply pwpn_localGet; apply pwpn_localGet; apply pwpn_i32Const
  refine pwpn_call_step allKernelEnv_satisfies_knotBytecodeEnv.h205 (fun _ => decode_r2_is_def_eq_cached) rfl (hC A hInv e1 e2 isType h1V h2V) ?_
  intro cb resSt hcb hPost rv hrv; obtain ⟨r, rfl⟩ := takeResults_one_eq hrv
  apply pwpn_nil; intro _ r' htk
  simp only [List.append_nil, takeResults, Option.some.injEq, List.cons.injEq, and_true] at htk; subst htk; exact hPost hcb r hrv
theorem fuel_is_def_eq_step {env Inv n} (hC : FuelDefEqCachedSound env Inv n) : FuelIsDefEqSound env Inv (n + 1) := fuel_defeq_wrapper_step 0 hC
theorem fuel_is_def_eq_types_step {env Inv n} (hC : FuelDefEqCachedSound env Inv n) : FuelDefEqSound env Inv (n + 1) := fuel_defeq_wrapper_step 1 hC
theorem fuel_require_def_eq_types_step {env Inv n} (hD : FuelDefEqSound env Inv n) :
    FuelRequireDefEqTypesSound env Inv (n + 1) := by
  intro m g lctx A hInv e1 e2 h1V h2V; unfold chkRequireDefEqTypesInstrs
  apply pwpn_localGet; apply pwpn_localGet; apply pwpn_i32Ne; apply pwpn_ifElse
  · intro _; apply pwpn_localGet; apply pwpn_localGet
    refine pwpn_call_step allKernelEnv_satisfies_knotBytecodeEnv.h204 (fun b hb => Option.some.inj (hb.symm.trans decode_spec_204_knot)) rfl (hD A hInv e1 e2 h1V h2V) ?_
    intro cb resSt hcb hPost rv hrv; obtain ⟨r, rfl⟩ := takeResults_one_eq hrv; obtain ⟨A1, hF1, hInv1, hDeq⟩ := hPost hcb r hrv
    apply pwpn_i32Eqz; apply pwpn_ifElse
    · intro _; apply pwpn_i32Const; apply pwpn_localGet; apply pwpn_localGet
      refine pwpn_call_step_le allKernelEnv_satisfies_knotBytecodeEnv.h4 (fun b hb => Option.some.inj (hb.symm.trans decode_spec_4_knot)) rfl (fun _ _ _ _ _ => trivial) ?_
      intro _ _ _ _ rv0 hrv0; simp only [spec_4, takeResults, Option.some.injEq] at hrv0; subst hrv0
      apply pwpn_i32Const; apply pwpn_ret; intro _ r' htk hr'
      simp only [takeResults, Option.some.injEq, List.cons.injEq, and_true] at htk; exact absurd htk.symm hr'
    · intro hRnz; have hr : r ≠ 0 := fun h => by subst h; simp [boolToU32] at hRnz
      apply pwpn_nil; apply pwpn_nil; apply pwpn_i32Const; apply pwpn_nil; intro _ _ _ _; exact ⟨A1, hF1, hInv1, hDeq hr⟩
  · intro hEq; simp [initLocals, boolToU32, bne_iff_ne] at hEq; subst hEq
    apply pwpn_nil; apply pwpn_i32Const; apply pwpn_nil; intro _ _ _ _; exact ⟨A, KnotFrame.refl A, hInv, Spec.IsDefEq.refl _⟩
private theorem pwpn_exprField {env lctx m g n} (A : ArenaValid m g env lctx) {w off : UInt32} (hw : A.exprValid w) (hoff : off.toNat ≤ 28) :
    PWPn allKernelEnv n [.i32Const (0x06800000 + off), .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]
      ⟨initLocals [w], g, m, []⟩ (fun _ s => s.globals = g ∧ s.mem = m ∧ s.stack = [m.read32 (exprAddr w + off)]) :=
  fun f _ c s hev => exprField_pwp A hw off hoff (Q := fun _ s => s.globals = g ∧ s.mem = m ∧ s.stack = [m.read32 (exprAddr w + off)]) ⟨rfl, rfl, rfl⟩ f c s hev
theorem fuel_ensure_sort_step {env Inv n} (hW : FuelWhnfSound env Inv n) : FuelEnsureSortSound env Inv (n + 1) := by
  intro m g lctx A hInv e heV; unfold ensureSortInstrs; apply pwpn_localGet; apply pwpn_i32Eqz; apply pwpn_ifElse
  · intro hEz; simp [initLocals, boolToU32] at hEz; exact absurd hEz (A.expr_valid_ne0 e heV)
  · intro _; apply pwpn_nil; apply pwpn_localGet
    refine pwpn_call_step allKernelEnv_satisfies_knotBytecodeEnv.h187 (fun b hb => Option.some.inj (hb.symm.trans decode_spec_187_knot)) rfl (hW A hInv e heV) ?_
    intro cb resSt hcb hPost rv hrv; obtain ⟨w, rfl⟩ := takeResults_one_eq hrv
    apply pwpn_localSet; apply pwpn_localGet; apply pwpn_i32Eqz; apply pwpn_ifElse
    · intro _; apply pwpn_i32Const; apply pwpn_localGet; apply pwpn_i32Const
      refine pwpn_call_step_le allKernelEnv_satisfies_knotBytecodeEnv.h4 (fun b hb => Option.some.inj (hb.symm.trans decode_spec_4_knot)) rfl (fun _ _ _ _ _ => trivial) ?_
      intro _ _ _ _ rv0 hrv0; simp only [spec_4, takeResults, Option.some.injEq] at hrv0; subst hrv0
      apply pwpn_i32Const; apply pwpn_ret; intro _ u htk hu; simp only [takeResults, Option.some.injEq, List.cons.injEq, and_true] at htk; exact absurd htk.symm hu
    · intro hWnz; have hw : w ≠ 0 := fun h => by simp [setAt, h, boolToU32] at hWnz
      obtain ⟨A1, hF1, hInv1, hwV, hDeq⟩ := hPost hcb w hrv hw
      apply pwpn_nil; apply pwpn_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
      refine pwpn_call_step_le allKernelEnv_satisfies_knotBytecodeEnv.h206 (fun b hb => Option.some.inj (hb.symm.trans decode_spec_206)) rfl (pwpn_exprField A1 hwV (by decide)) ?_
      intro _ _ _ hTag rvT hrvT; simp only [spec_206, takeResults, Option.some.injEq] at hrvT
      obtain ⟨hgT, hmT, hstkT⟩ := hTag; rw [hstkT] at hrvT; cases hrvT; rw [hgT, hmT]; simp only [List.cons_append, List.nil_append, UInt32.add_zero]
      apply pwpn_i32Const; apply pwpn_i32Eq; apply pwpn_ifElse
      · intro hTag2
        have ht2 : resSt.mem.read32 (exprAddr w) = 2 := Classical.byContradiction fun hne => by simp [boolToU32, beq_false_of_ne hne] at hTag2
        have hns := A1.expr_node_spec w hwV
        cases hden : A1.denoteExpr w with
        | sort u =>
          rw [hden] at hns hDeq; obtain ⟨_, huV, huD⟩ := hns
          apply pwpn_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
          refine pwpn_call_step_le allKernelEnv_satisfies_knotBytecodeEnv.h207 (fun b hb => Option.some.inj (hb.symm.trans decode_spec_207)) rfl (pwpn_exprField A1 hwV (by decide)) ?_
          intro _ _ _ hA rvA hrvA; simp only [spec_207, takeResults, Option.some.injEq] at hrvA
          obtain ⟨hgA, hmA, hstkA⟩ := hA; rw [hstkA] at hrvA; cases hrvA; rw [hgA, hmA]; apply pwpn_ret; intro _ u' htk _
          simp only [List.cons_append, List.nil_append, takeResults, Option.some.injEq, List.cons.injEq, and_true] at htk; subst htk; exact ⟨A1, hF1, hInv1, huV, by rw [huD]; exact hDeq⟩
        | bvar _ | fvar _ | const _ _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _ | letE _ _ _ _ | litNat _ _ _ | litStr _ | proj _ _ _ | mdata _ => rw [hden] at hns; simp [ht2] at hns
      · intro _; apply pwpn_nil; apply pwpn_i32Const; apply pwpn_localGet; apply pwpn_localGet
        refine pwpn_call_step_le allKernelEnv_satisfies_knotBytecodeEnv.h4 (fun b hb => Option.some.inj (hb.symm.trans decode_spec_4_knot)) rfl (fun _ _ _ _ _ => trivial) ?_
        intro _ _ _ _ rv0 hrv0; simp only [spec_4, takeResults, Option.some.injEq] at hrv0; subst hrv0
        apply pwpn_i32Const; apply pwpn_nil; intro _ u htk hu; simp only [takeResults, Option.some.injEq, List.cons.injEq, and_true] at htk; exact absurd htk.symm hu
theorem fuel_chk_infer_sort_step {env Inv n} (hI : FuelInferSound env Inv n) (hE : FuelEnsureSortSound env Inv n) :
    FuelInferSortSound env Inv (n + 1) := by
  intro m g lctx A hInv e heV heR; unfold chkInferSortInstrs; apply pwpn_localGet
  refine pwpn_call_step_any allKernelEnv_satisfies_knotBytecodeEnv.h244 rfl (hI A hInv e heV heR) ?_
  intro cb resSt hcb hPost rv hrv; obtain ⟨ty, rfl⟩ := takeResults_one_eq hrv
  apply pwpn_localSet; apply pwpn_localGet; apply pwpn_i32Eqz; apply pwpn_ifElse
  · intro _; apply pwpn_i32Const; apply pwpn_ret; intro _ u hu hune
    simp only [takeResults, Option.some.injEq, List.cons.injEq, and_true] at hu; exact absurd hu.symm hune
  · intro hTynz; have hty : ty ≠ 0 := fun h => by simp [setAt, h, boolToU32] at hTynz
    obtain ⟨A1, hF1, hInv1, htyV, hHasTy⟩ := hPost hcb ty hrv hty
    apply pwpn_nil; apply pwpn_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
    refine pwpn_call_step_le allKernelEnv_satisfies_knotBytecodeEnv.h226 (fun b hb => Option.some.inj (hb.symm.trans decode_spec_226)) rfl (hE A1 hInv1 ty htyV) ?_
    intro cb2 resSt2 hcb2 hPost2 rv2 hrv2; obtain ⟨u, rfl⟩ := takeResults_one_eq hrv2
    apply pwpn_nil; intro _ u' hu' hu'ne
    simp [takeResults] at hu'; subst hu'
    obtain ⟨A2, hF2, hInv2, huV, hDeq⟩ := hPost2 hcb2 u hrv2 hu'ne
    exact ⟨A2, KnotFrame.trans hF1 hF2, hInv2, huV, Spec.HasType.conv hHasTy hDeq (Spec.HasType.sort (A2.denoteLevel u))⟩

-- 5. Mutual Fuel-Induction Knot (`core_dtt_mutual_recursion_knot`) & Flagships

/-- All 16 mutually recursive Core DTT soundness predicates at fuel bound `n` on `allKernelEnv`. -/
structure CoreDttKnotState (env : VEnv) (Inv : KnotInv env) (n : Nat) : Prop where
  inferType    : FuelInferSound env Inv n
  inferApp     : FuelInferAppSound env Inv n
  inferBinder  : FuelInferBinderSound env Inv n
  inferLam     : FuelInferLamSound env Inv n
  inferForall  : FuelInferForallSound env Inv n
  inferLet     : FuelInferLetSound env Inv n
  defEqCore    : FuelDefEqCoreSound env Inv n
  defEqCached  : FuelDefEqCachedSound env Inv n
  isDefEq      : FuelIsDefEqSound env Inv n
  isDefEqTypes : FuelDefEqSound env Inv n
  whnfEval     : FuelWhnfEvalSound env Inv n
  whnfCore     : FuelWhnfCoreSound env Inv n
  whnf         : FuelWhnfSound env Inv n
  ensureSort   : FuelEnsureSortSound env Inv n
  inferSort    : FuelInferSortSound env Inv n
  reqDefEqTy   : FuelRequireDefEqTypesSound env Inv n

/-- The 7 single-step body transformers for the Core DTT mutual-recursion knot on `allKernelEnv`.
    All 9 wrapper/dispatch functions (`chk_infer_lam`, `chk_infer_forall`, `whnf_core`, `whnf`,
    `is_def_eq`, `is_def_eq_types`, `chk_require_def_eq_types`, `ensure_sort`, `chk_infer_sort`)
    are discharged directly from real decoded `allKernelEnv` bytecode with ZERO hypotheses! -/
structure CoreDttKnotStepContracts (env : VEnv) (Inv : KnotInv env) : Prop where
  step_inferType   : ∀ n, CoreDttKnotState env Inv n → FuelInferSound env Inv (n + 1)
  step_inferApp    : ∀ n, CoreDttKnotState env Inv n → FuelInferAppSound env Inv (n + 1)
  step_inferBinder : ∀ n, CoreDttKnotState env Inv n → FuelInferBinderSound env Inv (n + 1)
  step_inferLet    : ∀ n, CoreDttKnotState env Inv n → FuelInferLetSound env Inv (n + 1)
  step_defEqCore   : ∀ n, CoreDttKnotState env Inv n → FuelDefEqCoreSound env Inv (n + 1)
  step_defEqCached : ∀ n, CoreDttKnotState env Inv n → FuelDefEqCachedSound env Inv (n + 1)
  step_whnfEval    : ∀ n, CoreDttKnotState env Inv n → FuelWhnfEvalSound env Inv (n + 1)
theorem coreDttKnotState_zero (env : VEnv) (Inv : KnotInv env) : CoreDttKnotState env Inv 0 where
  inferType := fun _ _ _ _ _ _ _ => pwpn_zero _ _ _ _; inferApp := fun _ _ _ _ _ => pwpn_zero _ _ _ _
  inferBinder := fun _ _ _ _ _ _ => pwpn_zero _ _ _ _; inferLam := fun _ _ _ _ _ => pwpn_zero _ _ _ _
  inferForall := fun _ _ _ _ _ => pwpn_zero _ _ _ _; inferLet := fun _ _ _ _ _ => pwpn_zero _ _ _ _
  defEqCore := fun _ _ _ _ _ _ _ => pwpn_zero _ _ _ _; defEqCached := fun _ _ _ _ _ _ _ => pwpn_zero _ _ _ _
  isDefEq := fun _ _ _ _ _ _ => pwpn_zero _ _ _ _; isDefEqTypes := fun _ _ _ _ _ _ => pwpn_zero _ _ _ _
  whnfEval := fun _ _ _ _ _ _ _ => pwpn_zero _ _ _ _; whnfCore := fun _ _ _ _ => pwpn_zero _ _ _ _
  whnf := fun _ _ _ _ => pwpn_zero _ _ _ _; ensureSort := fun _ _ _ _ => pwpn_zero _ _ _ _
  inferSort := fun _ _ _ _ _ => pwpn_zero _ _ _ _; reqDefEqTy := fun _ _ _ _ _ _ => pwpn_zero _ _ _ _

/-- **Flagship Mutual Fuel-Induction Theorem (`core_dtt_mutual_recursion_knot`)**:
    Closes the entire 16-function Core DTT mutual-recursion knot on real
    **`Generated.All.allKernelEnv`** for ALL fuels `n : Nat`! -/
theorem core_dtt_mutual_recursion_knot {env : VEnv} {Inv : KnotInv env} (S : CoreDttKnotStepContracts env Inv) :
    ∀ n : Nat, CoreDttKnotState env Inv n
  | 0 => coreDttKnotState_zero env Inv
  | n + 1 =>
    let ih := core_dtt_mutual_recursion_knot S n
    { inferType := S.step_inferType n ih, inferApp := S.step_inferApp n ih,
      inferBinder := S.step_inferBinder n ih, inferLam := fuel_chk_infer_lam_step ih.inferBinder,
      inferForall := fuel_chk_infer_forall_step ih.inferBinder, inferLet := S.step_inferLet n ih,
      defEqCore := S.step_defEqCore n ih, defEqCached := S.step_defEqCached n ih,
      isDefEq := fuel_is_def_eq_step ih.defEqCached, isDefEqTypes := fuel_is_def_eq_types_step ih.defEqCached,
      whnfEval := S.step_whnfEval n ih, whnfCore := fuel_whnf_core_step ih.whnfEval,
      whnf := fuel_whnf_step ih.whnfEval, ensureSort := fuel_ensure_sort_step ih.whnf,
      inferSort := fuel_chk_infer_sort_step ih.inferType ih.ensureSort,
      reqDefEqTy := fuel_require_def_eq_types_step ih.isDefEqTypes }

/-- Arbitrary-fuel `$infer_type` (`spec_244`) soundness on `allKernelEnv` from the closed knot. -/
theorem allKernelEnv_infer_type_knot_sound {env : VEnv} {Inv : KnotInv env} (S : CoreDttKnotStepContracts env Inv)
    {f : Nat} {m m' : ByteMem} {g g' : Nat → UInt32} {lctx : VLctx} (A : ArenaValid m g env lctx) (hInv : Inv A)
    {e ty : UInt32} (heV : A.exprValid e) (heR : InferReady g (A.denoteExpr e)) (hty : ty ≠ 0)
    (hExec : byteExecRaw allKernelEnv f spec_244.rawBytes [e] g m = some ([ty], g', m')) :
    ∃ A' : ArenaValid m' g' env lctx, KnotFrame A A' ∧ Inv A' ∧ A'.exprValid ty ∧ Spec.HasType env lctx (A.denoteExpr e) (A'.denoteExpr ty) := by
  unfold byteExecRaw at hExec
  cases hdec : Decode.decodeBody spec_244.rawBytes with
  | none => rw [hdec] at hExec; cases hExec
  | some body =>
    rw [hdec] at hExec; dsimp only at hExec
    cases hev : byteEvalInstrs allKernelEnv f body.instrs ⟨initLocals [e], g, m, []⟩ with
    | trap _ => rw [hev] at hExec; cases hExec
    | ok c st' =>
      rw [hev] at hExec
      have hPost := (core_dtt_mutual_recursion_knot S f).inferType A hInv e heV heR body hdec f (Nat.le_refl f) c st' hev
      cases c with | br _ => cases hExec | normal | ret =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hExec; obtain ⟨hstk, rfl, rfl⟩ := hExec
        exact hPost (by simp) ty (by simp [hstk, takeResults]) hty

/-- Arbitrary-fuel `$is_def_eq_types` (`spec_204`) soundness on `allKernelEnv` from the closed knot. -/
theorem allKernelEnv_is_def_eq_types_knot_sound {env : VEnv} {Inv : KnotInv env} (S : CoreDttKnotStepContracts env Inv)
    {f : Nat} {m m' : ByteMem} {g g' : Nat → UInt32} {lctx : VLctx} (A : ArenaValid m g env lctx) (hInv : Inv A)
    {e1 e2 r : UInt32} (h1V : A.exprValid e1) (h2V : A.exprValid e2) (hr : r ≠ 0)
    (hExec : byteExecRaw allKernelEnv f spec_204.rawBytes [e1, e2] g m = some ([r], g', m')) :
    ∃ A' : ArenaValid m' g' env lctx, KnotFrame A A' ∧ Inv A' ∧ Spec.IsDefEq env lctx (A.denoteExpr e1) (A.denoteExpr e2) := by
  obtain ⟨c, st', hc, hstk, rfl, rfl, hPost⟩ := byteExecRaw_of_forall_pwpn
    (fun b hb => Option.some.inj (hb.symm.trans decode_spec_204_knot))
    (fun n => (core_dtt_mutual_recursion_knot S n).isDefEqTypes A hInv e1 e2 h1V h2V) hExec
  obtain ⟨A', hF, hInv', hDeq⟩ := hPost hc r (by simp [hstk, takeResults]); exact ⟨A', hF, hInv', hDeq hr⟩

/-- Arbitrary-fuel `$whnf` (`spec_187`) soundness on `allKernelEnv` from the closed knot. -/
theorem allKernelEnv_whnf_knot_sound {env : VEnv} {Inv : KnotInv env} (S : CoreDttKnotStepContracts env Inv)
    {f : Nat} {m m' : ByteMem} {g g' : Nat → UInt32} {lctx : VLctx} (A : ArenaValid m g env lctx) (hInv : Inv A)
    {e w : UInt32} (heV : A.exprValid e) (hw : w ≠ 0)
    (hExec : byteExecRaw allKernelEnv f spec_187.rawBytes [e] g m = some ([w], g', m')) :
    ∃ A' : ArenaValid m' g' env lctx, KnotFrame A A' ∧ Inv A' ∧ A'.exprValid w ∧ Spec.IsDefEq env lctx (A.denoteExpr e) (A'.denoteExpr w) := by
  obtain ⟨c, st', hc, hstk, rfl, rfl, hPost⟩ := byteExecRaw_of_forall_pwpn
    (fun b hb => Option.some.inj (hb.symm.trans decode_spec_187_knot))
    (fun n => (core_dtt_mutual_recursion_knot S n).whnf A hInv e heV) hExec
  exact hPost hc w (by simp [hstk, takeResults]) hw

end Proofs.CoreDttSound
