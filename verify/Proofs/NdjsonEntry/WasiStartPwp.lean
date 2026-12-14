import Proofs.NdjsonEntry.WasiStartContracts

/-!
  `Proofs.NdjsonEntry.WasiStartPwp` — Wave 28 Track A4:
  Modular `WasiPWP` Hoare combinators & reusable failure-exit lemmas for
  stepping through WASI Preview 1 `_start` (`GeneratedVerify.spec_362`, 591 B).
-/

namespace Proofs.NdjsonEntry

open Wasm Wasm.Hoare Wasm.TypedDecode Kernel Spec Generated.Vertical GeneratedVerify
open Proofs.VerticalCore Proofs.VerticalF3

-- =============================================================================
-- 1. Core `WasiPWP` Structural Combinators
-- =============================================================================

theorem wpwp_nil {host tenv st0 Q QExit} (h : Q .normal st0) :
    WasiPWP host tenv [] st0 Q QExit := by
  intro fuel; cases fuel with | zero => trivial | succ _ => exact h

theorem wpwp_cons {host tenv i is st0 Q QExit}
    (h : ∀ fuel, match wasiEvalInstr host tenv fuel i st0 with
      | .ok .normal st1 => WasiPWP host tenv is st1 Q QExit
      | .ok c st1       => Q c st1
      | .exited code st1 => QExit code st1
      | .trap _         => True) :
    WasiPWP host tenv (i :: is) st0 Q QExit := by
  intro fuel; cases fuel with
  | zero => trivial
  | succ n =>
    simp only [wasiEvalInstrs]
    have h1 := h n
    cases hev : wasiEvalInstr host tenv n i st0 with
    | trap _ => trivial
    | exited code st1 => rw [hev] at h1; exact h1
    | ok c1 st1 =>
      rw [hev] at h1
      cases c1 with
      | normal => exact h1 n
      | br _ | ret => exact h1

theorem wpwp_prim {host tenv i is st0 st1 Q QExit}
    (hp : evalTypedPrim i st0 = some (.ok .normal st1))
    (h : WasiPWP host tenv is st1 Q QExit) :
    WasiPWP host tenv (i :: is) st0 Q QExit := by
  apply wpwp_cons; intro fuel
  cases fuel with | zero => trivial | succ _ => simp only [wasiEvalInstr, hp]; exact h

theorem wpwp_ret {host tenv is st0 Q QExit} (h : Q .ret st0) :
    WasiPWP host tenv (.ret :: is) st0 Q QExit := by
  apply wpwp_cons; intro fuel
  cases fuel with | zero => trivial | succ _ => simp only [wasiEvalInstr, evalTypedPrim]; exact h

theorem wpwp_br {host tenv d is st0 Q QExit} (h : Q (.br d) st0) :
    WasiPWP host tenv (.br d :: is) st0 Q QExit := by
  apply wpwp_cons; intro fuel
  cases fuel with | zero => trivial | succ _ => simp only [wasiEvalInstr, evalTypedPrim]; exact h

theorem wpwp_brIf {host tenv d is locals globals mem} {c : UInt32} {stk Q QExit}
    (hT : (c != 0) = true → Q (.br d) { locals := locals, globals := globals, mem := mem, stack := stk })
    (hF : (c != 0) = false → WasiPWP host tenv is { locals := locals, globals := globals, mem := mem, stack := stk } Q QExit) :
    WasiPWP host tenv (.brIf d :: is) { locals := locals, globals := globals, mem := mem, stack := .i32 c :: stk } Q QExit := by
  apply wpwp_cons; intro fuel
  cases fuel with | zero => trivial | succ _ =>
    simp only [wasiEvalInstr, evalTypedPrim]
    cases hc : (c != 0) with
    | true => simp only [↓reduceIte]; exact hT hc
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact hF hc

theorem wpwp_ifElse_void {host tenv tb eb is locals globals mem} {c : UInt32} {stk Q QExit}
    (hT : (c != 0) = true →
      WasiPWP host tenv tb { locals := locals, globals := globals, mem := mem, stack := stk }
        (fun cb st' => match cb with
          | .normal => WasiPWP host tenv is st' Q QExit
          | .br 0   => WasiPWP host tenv is { st' with stack := stk } Q QExit
          | .br (d + 1) => Q (.br d) st'
          | .ret    => Q .ret st') QExit)
    (hF : (c != 0) = false →
      WasiPWP host tenv eb { locals := locals, globals := globals, mem := mem, stack := stk }
        (fun cb st' => match cb with
          | .normal => WasiPWP host tenv is st' Q QExit
          | .br 0   => WasiPWP host tenv is { st' with stack := stk } Q QExit
          | .br (d + 1) => Q (.br d) st'
          | .ret    => Q .ret st') QExit) :
    WasiPWP host tenv (.ifElse .empty tb eb :: is)
      { locals := locals, globals := globals, mem := mem, stack := .i32 c :: stk } Q QExit := by
  apply wpwp_cons; intro fuel
  cases fuel with | zero => trivial | succ n =>
    simp only [wasiEvalInstr, evalTypedPrim]
    cases hc : (c != 0) with
    | true =>
      simp only [↓reduceIte]; have hb := hT hc n
      cases hev : wasiEvalInstrs host tenv n tb { locals := locals, globals := globals, mem := mem, stack := stk } with
      | trap _ => trivial
      | exited code st' => rw [hev] at hb; exact hb
      | ok cb stb =>
        rw [hev] at hb
        cases cb with
        | normal | ret => exact hb
        | br d => cases d with
          | zero => simp only [TBlockType.arity, takeTypedVals, List.nil_append]; exact hb
          | succ _ => exact hb
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]; have hb := hF hc n
      cases hev : wasiEvalInstrs host tenv n eb { locals := locals, globals := globals, mem := mem, stack := stk } with
      | trap _ => trivial
      | exited code st' => rw [hev] at hb; exact hb
      | ok cb stb =>
        rw [hev] at hb
        cases cb with
        | normal | ret => exact hb
        | br d => cases d with
          | zero => simp only [TBlockType.arity, takeTypedVals, List.nil_append]; exact hb
          | succ _ => exact hb

theorem wpwp_block_void {host tenv body is st0 Q QExit}
    (hbody : WasiPWP host tenv body st0
      (fun c st' => match c with
        | .normal => WasiPWP host tenv is st' Q QExit
        | .br 0   => WasiPWP host tenv is { st' with stack := st0.stack } Q QExit
        | .br (d + 1) => Q (.br d) st'
        | .ret    => Q .ret st') QExit) :
    WasiPWP host tenv (.block .empty body :: is) st0 Q QExit := by
  apply wpwp_cons; intro fuel
  cases fuel with | zero => trivial | succ n =>
    simp only [wasiEvalInstr, evalTypedPrim]; have hb := hbody n
    cases hev : wasiEvalInstrs host tenv n body st0 with
    | trap _ => trivial
    | exited code st' => rw [hev] at hb; exact hb
    | ok cb stb =>
      rw [hev] at hb
      cases cb with
      | normal | ret => exact hb
      | br d => cases d with
        | zero => simp only [TBlockType.arity, takeTypedVals, List.nil_append]; exact hb
        | succ _ => exact hb

theorem wpwp_loop_void {host tenv body is st0 Q QExit} (I : TypedState → Prop)
    (hI0 : I st0)
    (hstep : ∀ st, I st →
      WasiPWP host tenv body st (fun c st' =>
        match c with
        | .normal => WasiPWP host tenv is st' Q QExit
        | .br 0   => I { st' with stack := st.stack }
        | .br (d + 1) => Q (.br d) st'
        | .ret    => Q .ret st') QExit) :
    WasiPWP host tenv (.loop .empty body :: is) st0 Q QExit := by
  have hloop : ∀ fuel st, I st →
      match wasiEvalInstr host tenv fuel (.loop .empty body) st with
      | .ok .normal st1 => WasiPWP host tenv is st1 Q QExit
      | .ok c st1       => Q c st1
      | .exited code st1 => QExit code st1
      | .trap _         => True := by
    intro fuel
    induction fuel with
    | zero => intro _ _; trivial
    | succ n ih =>
      intro st hI; simp only [wasiEvalInstr, evalTypedPrim]; have hb := hstep st hI n
      cases hev : wasiEvalInstrs host tenv n body st with
      | trap _ => trivial
      | exited code st' => rw [hev] at hb; exact hb
      | ok cb stb =>
        rw [hev] at hb
        cases cb with
        | normal | ret => exact hb
        | br d => cases d with
          | zero => exact ih { stb with stack := st.stack } hb
          | succ _ => exact hb
  exact wpwp_cons (fun fuel => hloop fuel st0 hI0)

theorem wpwp_call_defined {host tenv fidx spec body is locals globals mem args callerStk Q QExit}
    (hge : 4 ≤ fidx)
    (hfn : tenv.funcs fidx = some spec)
    (hdec : TypedDecode.decodeTypedBody spec.rawBytes = some body)
    (hpop : popTypedArgs spec.sig.paramTypes.length (args ++ callerStk) = some (args.reverse, callerStk))
    (hargs : checkValTypes args.reverse spec.sig.paramTypes = true)
    (hcallee : WasiPWP host tenv body.instrs
      { locals := initTypedLocals args.reverse body.localTypes, globals := globals, mem := mem, stack := [] }
      (fun cb resSt => (cb = .normal ∨ cb = .ret) ∧
        ∀ retVals, takeTypedVals spec.sig.resultTypes.length resSt.stack = some retVals →
          checkValTypes retVals.reverse spec.sig.resultTypes = true →
          WasiPWP host tenv is { locals := locals, globals := resSt.globals, mem := resSt.mem,
                                 stack := retVals ++ callerStk } Q QExit)
      QExit) :
    WasiPWP host tenv (.call fidx :: is)
      { locals := locals, globals := globals, mem := mem, stack := args ++ callerStk } Q QExit := by
  apply wpwp_cons; intro fuel
  cases fuel with | zero => trivial | succ n =>
    have h0 : (fidx == WasiImportId.fd_read) = false := beq_false_of_ne (by unfold WasiImportId.fd_read; omega)
    have h1 : (fidx == WasiImportId.fd_write) = false := beq_false_of_ne (by unfold WasiImportId.fd_write; omega)
    have h2 : (fidx == WasiImportId.clock_time_get) = false := beq_false_of_ne (by unfold WasiImportId.clock_time_get; omega)
    have h3 : (fidx == WasiImportId.proc_exit) = false := beq_false_of_ne (by unfold WasiImportId.proc_exit; omega)
    simp only [wasiEvalInstr, evalTypedPrim, h0, h1, h2, h3, Bool.false_eq_true, ↓reduceIte,
      hfn, hdec, hpop, hargs]
    have hb := hcallee n
    cases hev : wasiEvalInstrs host tenv n body.instrs
        { locals := initTypedLocals args.reverse body.localTypes, globals := globals, mem := mem, stack := [] } with
    | trap _ => trivial
    | exited code st' => rw [hev] at hb; exact hb
    | ok cb stb =>
      rw [hev] at hb
      cases cb with
      | br _ => simp at hb
      | normal | ret =>
        dsimp only; obtain ⟨_, hcont⟩ := hb
        cases htk : takeTypedVals spec.sig.resultTypes.length stb.stack with
        | none => trivial
        | some retVals =>
          cases hchk : checkValTypes retVals.reverse spec.sig.resultTypes with
          | false => simp [hchk]
          | true => simp only [hchk, ↓reduceIte]; exact hcont retVals htk hchk

-- =============================================================================
-- 2. Memory Load/Store & Scratch Preservation Helpers
-- =============================================================================

theorem wpwp_store32 {host tenv is locals globals mem} {addr val : UInt32} {stk Q QExit}
    (h : ∀ m', mem.store32 addr val = some m' →
      WasiPWP host tenv is { locals := locals, globals := globals, mem := m', stack := stk } Q QExit) :
    WasiPWP host tenv (.i32Store 2 0 :: is)
      { locals := locals, globals := globals, mem := mem, stack := .i32 val :: .i32 addr :: stk } Q QExit := by
  apply wpwp_cons; intro fuel
  cases fuel with | zero => trivial | succ _ =>
    simp only [wasiEvalInstr, evalTypedPrim]
    cases hea : effectiveAddr addr 0 with
    | none => trivial
    | some ea =>
      have hEq : ea = addr := by
        unfold effectiveAddr at hea; split at hea
        · simp only [UInt32.zero_add, Option.some.injEq] at hea; exact hea.symm
        · cases hea
      subst hEq; dsimp only
      cases hst : mem.store32 ea val with | none => trivial | some m' => exact h m' hst

theorem wpwp_store8 {host tenv is locals globals mem} {addr val : UInt32} {stk Q QExit}
    (h : ∀ m', mem.store8 addr val = some m' →
      WasiPWP host tenv is { locals := locals, globals := globals, mem := m', stack := stk } Q QExit) :
    WasiPWP host tenv (.i32Store8 0 0 :: is)
      { locals := locals, globals := globals, mem := mem, stack := .i32 val :: .i32 addr :: stk } Q QExit := by
  apply wpwp_cons; intro fuel
  cases fuel with | zero => trivial | succ _ =>
    simp only [wasiEvalInstr, evalTypedPrim]
    cases hea : effectiveAddr addr 0 with
    | none => trivial
    | some ea =>
      have hEq : ea = addr := by
        unfold effectiveAddr at hea; split at hea
        · simp only [UInt32.zero_add, Option.some.injEq] at hea; exact hea.symm
        · cases hea
      subst hEq; dsimp only
      cases hst : mem.store8 ea val with | none => trivial | some m' => exact h m' hst

theorem wpwp_load32 {host tenv is locals globals mem} {addr : UInt32} {stk Q QExit}
    (h : ∀ v, mem.load32 addr = some v →
      WasiPWP host tenv is { locals := locals, globals := globals, mem := mem, stack := .i32 v :: stk } Q QExit) :
    WasiPWP host tenv (.i32Load 2 0 :: is)
      { locals := locals, globals := globals, mem := mem, stack := .i32 addr :: stk } Q QExit := by
  apply wpwp_cons; intro fuel
  cases fuel with | zero => trivial | succ _ =>
    simp only [wasiEvalInstr, evalTypedPrim]
    cases hea : effectiveAddr addr 0 with
    | none => trivial
    | some ea =>
      have hEq : ea = addr := by
        unfold effectiveAddr at hea; split at hea
        · simp only [UInt32.zero_add, Option.some.injEq] at hea; exact hea.symm
        · cases hea
      subst hEq; dsimp only
      cases hld : mem.load32 ea with | none => trivial | some v => exact h v hld

theorem wpwp_load8U {host tenv is locals globals mem} {addr : UInt32} {stk Q QExit}
    (h : ∀ v, mem.load8U addr = some v →
      WasiPWP host tenv is { locals := locals, globals := globals, mem := mem, stack := .i32 v :: stk } Q QExit) :
    WasiPWP host tenv (.i32Load8U 0 0 :: is)
      { locals := locals, globals := globals, mem := mem, stack := .i32 addr :: stk } Q QExit := by
  apply wpwp_cons; intro fuel
  cases fuel with | zero => trivial | succ _ =>
    simp only [wasiEvalInstr, evalTypedPrim]
    cases hea : effectiveAddr addr 0 with
    | none => trivial
    | some ea =>
      have hEq : ea = addr := by
        unfold effectiveAddr at hea; split at hea
        · simp only [UInt32.zero_add, Option.some.injEq] at hea; exact hea.symm
        · cases hea
      subst hEq; dsimp only
      cases hld : mem.load8U ea with | none => trivial | some v => exact h v hld

theorem wpwp_load64 {host tenv is locals globals mem} {addr : UInt32} {stk Q QExit}
    (h : ∀ v, mem.load64 addr = some v →
      WasiPWP host tenv is { locals := locals, globals := globals, mem := mem, stack := .i64 v :: stk } Q QExit) :
    WasiPWP host tenv (.i64Load 3 0 :: is)
      { locals := locals, globals := globals, mem := mem, stack := .i32 addr :: stk } Q QExit := by
  apply wpwp_cons; intro fuel
  cases fuel with | zero => trivial | succ _ =>
    simp only [wasiEvalInstr, evalTypedPrim]
    cases hea : effectiveAddr addr 0 with
    | none => trivial
    | some ea =>
      have hEq : ea = addr := by
        unfold effectiveAddr at hea; split at hea
        · simp only [UInt32.zero_add, Option.some.injEq] at hea; exact hea.symm
        · cases hea
      subst hEq; dsimp only
      cases hld : mem.load64 ea with | none => trivial | some v => exact h v hld

theorem wasiArenaInv_store8_scratch {m0 m1 : ByteMem} {addr val : UInt32}
    {g : Nat → UInt32} {env : VEnv}
    (hAddr : 0x00000100 ≤ addr.toNat ∧ addr.toNat < 0x00000190)
    (hst : m0.store8 addr val = some m1) (hInv : WasiArenaInv m0 g env) :
    WasiArenaInv m1 g env := by
  refine wasiArenaInv_of_modifies_wasiWrite (ByteMem.store8_sizeBytes hst) (fun a ha => ?_) hInv
  have hMod : Modifies WasiWriteRegion NdjGlobals ⟨fun _ => 0, g, m0, []⟩ ⟨fun _ => 0, g, m1, []⟩ :=
    Modifies.store8 hst (Or.inr hAddr)
  exact hMod.2.1 a ha

theorem wasiArenaInv_store32_scratch {m0 m1 : ByteMem} {addr val : UInt32}
    {g : Nat → UInt32} {env : VEnv}
    (hAddr : 0x00000100 ≤ addr.toNat ∧ addr.toNat + 4 ≤ 0x00000190)
    (hst : m0.store32 addr val = some m1) (hInv : WasiArenaInv m0 g env) :
    WasiArenaInv m1 g env := by
  refine wasiArenaInv_of_modifies_wasiWrite (ByteMem.store32_sizeBytes hst) (fun a ha => ?_) hInv
  have hMod : Modifies WasiWriteRegion NdjGlobals ⟨fun _ => 0, g, m0, []⟩ ⟨fun _ => 0, g, m1, []⟩ :=
    Modifies.store32 hst (by omega) (fun k hk => Or.inr (by unfold WasiScratchRegion; omega))
  exact hMod.2.1 a ha

-- =============================================================================
-- 3. Reusable Failure-Path Lemmas (Every Failure Branch Exits Nonzero!)
-- =============================================================================

theorem wpwp_conseq {host tenv instrs st0 Q Q' QExit QExit'}
    (h : WasiPWP host tenv instrs st0 Q QExit)
    (hQ : ∀ c st, Q c st → Q' c st)
    (hE : ∀ ec st, QExit ec st → QExit' ec st) :
    WasiPWP host tenv instrs st0 Q' QExit' := by
  intro fuel; have hf := h fuel
  cases hev : wasiEvalInstrs host tenv fuel instrs st0 with
  | trap _ => trivial
  | ok c st => rw [hev] at hf; exact hQ c st hf
  | exited ec st => rw [hev] at hf; exact hE ec st hf

theorem wpwp_call_wasi_fail {host tenv} (hc : WasiStartContracts host tenv)
    {code : UInt32} {is locals g m Q QExit}
    (hNZ : ∀ ec st', ec ≠ 0 → QExit ec st') :
    WasiPWP host tenv (.call VerifyFuncId.wasi_fail :: is)
      { locals := locals, globals := liftLocals g, mem := m, stack := [.i32 code] } Q QExit := by
  obtain ⟨wfSpec, wfBody, hWfFn, hWfSig, hWfDec, hWfPwp⟩ := hc.wasiFail_exits_nonzero code m g
  exact wpwp_call_defined (by decide) (args := [.i32 code]) (callerStk := [])
    hWfFn hWfDec (by rw [hWfSig]; rfl) (by rw [hWfSig]; rfl)
    (wpwp_conseq hWfPwp (fun _ _ h => False.elim h) hNZ)

theorem wpwp_set_error_then_fail {host tenv} (hc : WasiStartContracts host tenv)
    {code a b failCode : UInt32} {locals g m Q QExit}
    (hNZ : ∀ ec st', ec ≠ 0 → QExit ec st') :
    WasiPWP host tenv
      [.call FuncId.set_error, .i32Const failCode, .call VerifyFuncId.wasi_fail, .ret]
      { locals := locals, globals := liftLocals g, mem := m, stack := [.i32 b, .i32 a, .i32 code] } Q QExit := by
  obtain ⟨seSpec, seBody, hSeFn, hSeSig, hSeDec, hSePwp⟩ := hc.setError_ok code a b m g
  refine wpwp_call_defined (by decide) (args := [.i32 b, .i32 a, .i32 code]) (callerStk := [])
    hSeFn hSeDec (by rw [hSeSig]; rfl) (by rw [hSeSig]; rfl)
    (wpwp_conseq hSePwp (fun _ _ ⟨hctrl, hstk, hg⟩ => ⟨hctrl, fun retVals htk _ => ?_⟩) hNZ)
  rw [hSeSig, hstk] at htk; simp [takeTypedVals] at htk; subst htk; rw [hg]
  refine wpwp_prim rfl ?_; dsimp only
  exact wpwp_call_wasi_fail hc hNZ

theorem wpwp_canaries_or_error_fail {host tenv} (hc : WasiStartContracts host tenv)
    {locals g m env Q QExit} (hInv : WasiArenaInv m g env)
    (hNZ : ∀ ec st', ec ≠ 0 → QExit ec st') :
    WasiPWP host tenv
      [ .call FuncId.check_canaries, .i32Eqz,
        .ifElse .empty
          [ .i32Const 99, .call VerifyFuncId.wasi_fail ]
          [ .call FuncId.get_error, .call VerifyFuncId.wasi_fail ],
        .ret ]
      { locals := locals, globals := liftLocals g, mem := m, stack := [] } Q QExit := by
  obtain ⟨ccSpec, ccBody, hCcFn, hCcSig, hCcDec, hCcPwp⟩ := hc.checkCanaries_ok m g env hInv
  refine wpwp_call_defined (by decide) (args := []) (callerStk := []) hCcFn hCcDec
    (by rw [hCcSig]; rfl) (by rw [hCcSig]; rfl)
    (wpwp_conseq hCcPwp (fun _ _ ⟨hctrl, ⟨cv, hstk⟩, hg, hm⟩ => ⟨hctrl, fun retVals htk _ => ?_⟩) hNZ)
  rw [hCcSig, hstk] at htk; simp [takeTypedVals] at htk; subst htk; rw [hg, hm]
  refine wpwp_prim rfl ?_; dsimp only
  apply wpwp_ifElse_void
  · intro _; refine wpwp_prim rfl ?_; dsimp only; exact wpwp_call_wasi_fail hc hNZ
  · intro _
    obtain ⟨geSpec, geBody, hGeFn, hGeSig, hGeDec, hGePwp⟩ := hc.getError_ok m g
    refine wpwp_call_defined (by decide) (args := []) (callerStk := []) hGeFn hGeDec
      (by rw [hGeSig]; rfl) (by rw [hGeSig]; rfl)
      (wpwp_conseq hGePwp (fun _ _ ⟨hctrlg, ⟨ev, hstkg⟩, hgg, hmg⟩ => ⟨hctrlg, fun retVals htk _ => ?_⟩) hNZ)
    rw [hGeSig, hstkg] at htk; simp [takeTypedVals] at htk; subst htk; rw [hgg, hmg]
    exact wpwp_call_wasi_fail hc hNZ

end Proofs.NdjsonEntry
