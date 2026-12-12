import Wasm.TypedBridge
import Proofs.VerticalCore
import Generated.AllKernelBytes

/-!
  `Proofs.CoreDttSound.SubEnv` — Closed `i32`-Exact Sub-Environments &
  Bidirectional `byteExecRaw` Agreement (`SubEnvOrTrap`).

  Provides:
  1. `SubEnvOrTrap env1 env2` + `allCallsIn` + bidirectional `byteExecRaw` agreement
     (`byteExecRaw_subEnvOrTrap_fwd` / `byteExecRaw_subEnvOrTrap_bwd`).
  2. Canonical closed `i32`-exact allocator environments:
     - `allocLvlEnv` (4 funcs + unreachable stub for dead `rehash_level_ht` 28)
     - `allocExprEnv` (23 scalar funcs + unreachable stub for dead SIMD func 53)
  3. Kernel-verified `EnvI32Exact` proofs (`allocLvlEnv_i32Exact`, `allocExprEnv_i32Exact`)
     and `EnvClosed` proofs (`allocLvlEnv_closed`, `allocExprEnv_closed`).
-/

namespace Proofs.CoreDttSound

open Wasm Kernel Generated.Vertical Generated.All Proofs.VerticalCore

-- =============================================================================
-- 1. `SubEnvOrTrap` & `allCallsIn`
-- =============================================================================

/-- Every function in `env1` is either identical in `env2`, or is a trapping
    `[.unreachable]` stub for a function absent (`none`) in `env2`. -/
def SubEnvOrTrap (env1 env2 : ModuleEnv) : Prop :=
  ∀ f s, env1 f = some s →
    env2 f = some s ∨ (env2 f = none ∧ Decode.decodeBody s.rawBytes = some ⟨0, [.unreachable]⟩)

mutual
  /-- Decidable check that every `.call f` inside `i` satisfies `hasFn f = true`
      and no `callIndirect` occurs. -/
  def allCallsInInstr (hasFn : Nat → Bool) : Instr → Bool
    | .call f => hasFn f
    | .callIndirect _ _ => false
    | .block _ b | .loop _ b => allCallsIn hasFn b
    | .ifElse _ tb eb => allCallsIn hasFn tb && allCallsIn hasFn eb
    | _ => true

  /-- Decidable check that every `.call f` inside `is` satisfies `hasFn f = true`
      and no `callIndirect` occurs. -/
  def allCallsIn (hasFn : Nat → Bool) : List Instr → Bool
    | [] => true
    | i :: is => allCallsInInstr hasFn i && allCallsIn hasFn is
end

/-- `env` is call-closed: every function in `env` decodes, uses no `callIndirect`,
    and every `.call` inside it targets a function present in `env`. -/
def EnvClosed (env : ModuleEnv) : Prop :=
  ∀ f s, env f = some s →
    ∃ body, Decode.decodeBody s.rawBytes = some body ∧
      allCallsIn (fun k => (env k).isSome) body.instrs = true

private theorem byteEvalInstrs_unreachable_trap {env : ModuleEnv} {fuel : Nat} {st : ByteState} :
    ∀ cc st', byteEvalInstrs env fuel [.unreachable] st ≠ .ok cc st' := by
  intro cc st' hev
  cases fuel with
  | zero => simp [byteEvalInstrs] at hev
  | succ f1 =>
    cases f1 with
    | zero => simp [byteEvalInstrs, byteEvalInstr] at hev
    | succ f2 => simp [byteEvalInstrs, byteEvalInstr] at hev

/-- Forward direction: any non-trapping execution in `env1` succeeds identically in `env2`. -/
theorem byteEvalInstrs_subEnvOrTrap_fwd {env1 env2 : ModuleEnv}
    (hcl : EnvClosed env1) (hsub : SubEnvOrTrap env1 env2) :
    ∀ (fuel : Nat) (is : List Instr) (st : ByteState) (cc : Control) (st' : ByteState),
      allCallsIn (fun k => (env1 k).isSome) is = true →
      byteEvalInstrs env1 fuel is st = .ok cc st' →
      byteEvalInstrs env2 fuel is st = .ok cc st'
  | 0, _, _, _, _, _, h => by simp [byteEvalInstrs] at h
  | _ + 1, [], _, _, _, _, h => by simpa [byteEvalInstrs] using h
  | fuel + 1, i :: is, st, cc, st', hAll, h => by
    simp only [allCallsIn, Bool.and_eq_true] at hAll
    simp only [byteEvalInstrs] at h ⊢
    cases hi : byteEvalInstr env1 fuel i st with
    | trap _ => rw [hi] at h; cases h
    | ok c1 st1 =>
      rw [hi] at h
      have hi2 := byteEvalInstr_subEnvOrTrap_fwd hcl hsub fuel i st c1 st1 hAll.1 hi
      rw [hi2]
      cases c1 with
      | normal => exact byteEvalInstrs_subEnvOrTrap_fwd hcl hsub fuel is st1 cc st' hAll.2 h
      | br _ | ret => exact h
where
  byteEvalInstr_subEnvOrTrap_fwd {env1 env2 : ModuleEnv}
      (hcl : EnvClosed env1) (hsub : SubEnvOrTrap env1 env2) :
      ∀ (fuel : Nat) (i : Instr) (st : ByteState) (cc : Control) (st' : ByteState),
        allCallsInInstr (fun k => (env1 k).isSome) i = true →
        byteEvalInstr env1 fuel i st = .ok cc st' →
        byteEvalInstr env2 fuel i st = .ok cc st'
    | 0, _, _, _, _, _, h => by simp [byteEvalInstr] at h
    | fuel + 1, i, st, cc, st', hC, h => by
      cases i with
      | block bt body =>
        simp only [allCallsInInstr] at hC
        simp only [byteEvalInstr] at h ⊢
        cases hb : byteEvalInstrs env1 fuel body st with
        | trap _ => rw [hb] at h; cases h
        | ok cb sb =>
          rw [hb] at h
          rw [byteEvalInstrs_subEnvOrTrap_fwd hcl hsub fuel body st cb sb hC hb]; exact h
      | loop bt body =>
        simp only [allCallsInInstr] at hC
        simp only [byteEvalInstr] at h ⊢
        cases hb : byteEvalInstrs env1 fuel body st with
        | trap _ => rw [hb] at h; cases h
        | ok cb sb =>
          rw [hb] at h
          rw [byteEvalInstrs_subEnvOrTrap_fwd hcl hsub fuel body st cb sb hC hb]
          cases cb with
          | normal | ret => exact h
          | br d =>
            cases d with
            | zero => exact byteEvalInstr_subEnvOrTrap_fwd hcl hsub fuel (.loop bt body) sb cc st' hC h
            | succ _ => exact h
      | ifElse bt tb eb =>
        simp only [allCallsInInstr, Bool.and_eq_true] at hC
        simp only [byteEvalInstr] at h ⊢
        cases hstk : st.stack with
        | nil => rw [hstk] at h; cases h
        | cons c rest =>
          rw [hstk] at h
          by_cases hc : (c != 0) = true
          · simp only [hc, ↓reduceIte] at h ⊢
            cases hb : byteEvalInstrs env1 fuel tb { st with stack := rest } with
            | trap _ => rw [hb] at h; cases h
            | ok cb sb =>
              rw [hb] at h
              rw [byteEvalInstrs_subEnvOrTrap_fwd hcl hsub fuel tb _ cb sb hC.1 hb]; exact h
          · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
            cases hb : byteEvalInstrs env1 fuel eb { st with stack := rest } with
            | trap _ => rw [hb] at h; cases h
            | ok cb sb =>
              rw [hb] at h
              rw [byteEvalInstrs_subEnvOrTrap_fwd hcl hsub fuel eb _ cb sb hC.2 hb]; exact h
      | call f =>
        simp only [byteEvalInstr] at h ⊢
        cases hf : env1 f with
        | none => rw [hf] at h; cases h
        | some spec =>
          rw [hf] at h; dsimp only at h
          rcases hsub f spec hf with h2 | ⟨_, hunr⟩
          · rw [h2]; dsimp only
            obtain ⟨body, hdec, hclB⟩ := hcl f spec hf
            rw [hdec] at h ⊢; dsimp only at h ⊢
            cases hp : popArgs spec.numParams st.stack with
            | none => rw [hp] at h; cases h
            | some p =>
              rw [hp] at h; dsimp only at h ⊢
              cases hc : byteEvalInstrs env1 fuel body.instrs
                  { locals := initLocals p.1, globals := st.globals, mem := st.mem, stack := [] } with
              | trap _ => rw [hc] at h; cases h
              | ok ccC stC =>
                rw [hc] at h
                rw [byteEvalInstrs_subEnvOrTrap_fwd hcl hsub fuel body.instrs _ ccC stC hclB hc]; exact h
          · rw [hunr] at h; dsimp only at h
            cases hp : popArgs spec.numParams st.stack with
            | none => rw [hp] at h; cases h
            | some p =>
              rw [hp] at h; dsimp only at h
              cases hc : byteEvalInstrs env1 fuel [.unreachable]
                  { locals := initLocals p.1, globals := st.globals, mem := st.mem, stack := [] } with
              | trap _ => rw [hc] at h; cases h
              | ok ccC stC => exact absurd hc (byteEvalInstrs_unreachable_trap ccC stC)
      | callIndirect _ _ => simp [allCallsInInstr] at hC
      | _ => exact h

/-- Backward direction: if `env1` is `EnvClosed` and `allCallsIn env1 is = true`, then any
    non-trapping execution in `env2` succeeds identically in `env1`. -/
theorem byteEvalInstrs_subEnvOrTrap_bwd {env1 env2 : ModuleEnv}
    (hcl : EnvClosed env1) (hsub : SubEnvOrTrap env1 env2) :
    ∀ (fuel : Nat) (is : List Instr) (st : ByteState) (cc : Control) (st' : ByteState),
      allCallsIn (fun k => (env1 k).isSome) is = true →
      byteEvalInstrs env2 fuel is st = .ok cc st' →
      byteEvalInstrs env1 fuel is st = .ok cc st'
  | 0, _, _, _, _, _, h => by simp [byteEvalInstrs] at h
  | _ + 1, [], _, _, _, _, h => by simpa [byteEvalInstrs] using h
  | fuel + 1, i :: is, st, cc, st', hAll, h => by
    simp only [allCallsIn, Bool.and_eq_true] at hAll
    simp only [byteEvalInstrs] at h ⊢
    cases hi : byteEvalInstr env2 fuel i st with
    | trap _ => rw [hi] at h; cases h
    | ok c1 st1 =>
      rw [hi] at h
      have hi1 := byteEvalInstr_subEnvOrTrap_bwd hcl hsub fuel i st c1 st1 hAll.1 hi
      rw [hi1]
      cases c1 with
      | normal => exact byteEvalInstrs_subEnvOrTrap_bwd hcl hsub fuel is st1 cc st' hAll.2 h
      | br _ | ret => exact h
where
  byteEvalInstr_subEnvOrTrap_bwd {env1 env2 : ModuleEnv}
      (hcl : EnvClosed env1) (hsub : SubEnvOrTrap env1 env2) :
      ∀ (fuel : Nat) (i : Instr) (st : ByteState) (cc : Control) (st' : ByteState),
        allCallsInInstr (fun k => (env1 k).isSome) i = true →
        byteEvalInstr env2 fuel i st = .ok cc st' →
        byteEvalInstr env1 fuel i st = .ok cc st'
    | 0, _, _, _, _, _, h => by simp [byteEvalInstr] at h
    | fuel + 1, i, st, cc, st', hC, h => by
      cases i with
      | block bt body =>
        simp only [allCallsInInstr] at hC
        simp only [byteEvalInstr] at h ⊢
        cases hb : byteEvalInstrs env2 fuel body st with
        | trap _ => rw [hb] at h; cases h
        | ok cb sb =>
          rw [hb] at h
          rw [byteEvalInstrs_subEnvOrTrap_bwd hcl hsub fuel body st cb sb hC hb]; exact h
      | loop bt body =>
        simp only [allCallsInInstr] at hC
        simp only [byteEvalInstr] at h ⊢
        cases hb : byteEvalInstrs env2 fuel body st with
        | trap _ => rw [hb] at h; cases h
        | ok cb sb =>
          rw [hb] at h
          rw [byteEvalInstrs_subEnvOrTrap_bwd hcl hsub fuel body st cb sb hC hb]
          cases cb with
          | normal | ret => exact h
          | br d =>
            cases d with
            | zero => exact byteEvalInstr_subEnvOrTrap_bwd hcl hsub fuel (.loop bt body) sb cc st' hC h
            | succ _ => exact h
      | ifElse bt tb eb =>
        simp only [allCallsInInstr, Bool.and_eq_true] at hC
        simp only [byteEvalInstr] at h ⊢
        cases hstk : st.stack with
        | nil => rw [hstk] at h; cases h
        | cons c rest =>
          rw [hstk] at h
          by_cases hc : (c != 0) = true
          · simp only [hc, ↓reduceIte] at h ⊢
            cases hb : byteEvalInstrs env2 fuel tb { st with stack := rest } with
            | trap _ => rw [hb] at h; cases h
            | ok cb sb =>
              rw [hb] at h
              rw [byteEvalInstrs_subEnvOrTrap_bwd hcl hsub fuel tb _ cb sb hC.1 hb]; exact h
          · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
            cases hb : byteEvalInstrs env2 fuel eb { st with stack := rest } with
            | trap _ => rw [hb] at h; cases h
            | ok cb sb =>
              rw [hb] at h
              rw [byteEvalInstrs_subEnvOrTrap_bwd hcl hsub fuel eb _ cb sb hC.2 hb]; exact h
      | call f =>
        simp only [allCallsInInstr] at hC
        simp only [byteEvalInstr] at h ⊢
        cases hf1 : env1 f with
        | none => simp [hf1] at hC
        | some spec =>
          dsimp only
          rcases hsub f spec hf1 with hf2 | ⟨hnone, _⟩
          · rw [hf2] at h; dsimp only at h
            obtain ⟨body, hdec, hclB⟩ := hcl f spec hf1
            rw [hdec] at h ⊢; dsimp only at h ⊢
            cases hp : popArgs spec.numParams st.stack with
            | none => rw [hp] at h; cases h
            | some p =>
              rw [hp] at h; dsimp only at h ⊢
              cases hc : byteEvalInstrs env2 fuel body.instrs
                  { locals := initLocals p.1, globals := st.globals, mem := st.mem, stack := [] } with
              | trap _ => rw [hc] at h; cases h
              | ok ccC stC =>
                rw [hc] at h
                rw [byteEvalInstrs_subEnvOrTrap_bwd hcl hsub fuel body.instrs _ ccC stC hclB hc]; exact h
          · rw [hnone] at h; cases h
      | callIndirect _ _ => simp [allCallsInInstr] at hC
      | _ => exact h

theorem byteExecRaw_subEnvOrTrap_fwd {env1 env2 : ModuleEnv}
    (hcl : EnvClosed env1) (hsub : SubEnvOrTrap env1 env2)
    {fuel : Nat} {raw : List UInt8} {body : FuncBody}
    {args : List UInt32} {g : Nat → UInt32} {m : ByteMem}
    {res : List UInt32} {g' : Nat → UInt32} {m' : ByteMem}
    (hdec : Decode.decodeBody raw = some body)
    (hclB : allCallsIn (fun k => (env1 k).isSome) body.instrs = true)
    (h : byteExecRaw env1 fuel raw args g m = some (res, g', m')) :
    byteExecRaw env2 fuel raw args g m = some (res, g', m') := by
  unfold byteExecRaw at h ⊢
  rw [hdec] at h ⊢; dsimp only at h ⊢
  cases hev : byteEvalInstrs env1 fuel body.instrs ⟨initLocals args, g, m, []⟩ with
  | trap _ => rw [hev] at h; cases h
  | ok cc st' =>
    rw [hev] at h
    rw [byteEvalInstrs_subEnvOrTrap_fwd hcl hsub fuel body.instrs _ cc st' hclB hev]; exact h

theorem byteExecRaw_subEnvOrTrap_bwd {env1 env2 : ModuleEnv}
    (hcl : EnvClosed env1) (hsub : SubEnvOrTrap env1 env2)
    {fuel : Nat} {raw : List UInt8} {body : FuncBody}
    {args : List UInt32} {g : Nat → UInt32} {m : ByteMem}
    {res : List UInt32} {g' : Nat → UInt32} {m' : ByteMem}
    (hdec : Decode.decodeBody raw = some body)
    (hclB : allCallsIn (fun k => (env1 k).isSome) body.instrs = true)
    (h : byteExecRaw env2 fuel raw args g m = some (res, g', m')) :
    byteExecRaw env1 fuel raw args g m = some (res, g', m') := by
  unfold byteExecRaw at h ⊢
  rw [hdec] at h ⊢; dsimp only at h ⊢
  cases hev : byteEvalInstrs env2 fuel body.instrs ⟨initLocals args, g, m, []⟩ with
  | trap _ => rw [hev] at h; cases h
  | ok cc st' =>
    rw [hev] at h
    rw [byteEvalInstrs_subEnvOrTrap_bwd hcl hsub fuel body.instrs _ cc st' hclB hev]; exact h

-- =============================================================================
-- 2. Canonical `i32`-Exact Allocator Environments (`allocLvlEnv`, `allocExprEnv`)
-- =============================================================================

private def specOk (env : ModuleEnv) (s : FuncSpec) : Bool :=
  match Decode.decodeBody s.rawBytes with
  | some body =>
    isI32ExactBody (envSigOf env) body.instrs && allCallsIn (fun k => (env k).isSome) body.instrs
  | none => false

private theorem exact_and_closed_of_specOk {env : ModuleEnv} {s : FuncSpec}
    (h : specOk env s = true) :
    ∃ body, Decode.decodeBody s.rawBytes = some body ∧
      isI32ExactBody (envSigOf env) body.instrs = true ∧
      allCallsIn (fun k => (env k).isSome) body.instrs = true := by
  unfold specOk at h
  cases hd : Decode.decodeBody s.rawBytes with
  | none => rw [hd] at h; cases h
  | some body =>
    rw [hd] at h; simp only [Bool.and_eq_true] at h
    exact ⟨body, rfl, h.1, h.2⟩

/-- Trapping stub for `rehash_ht` (func 24, `verticalEnv 24 = none`, never called
    under `((g 2 + 1) <<< 1) < g 18`). -/
def spec_24_trap : FuncSpec :=
  { numParams := 7, numResults := 0, rawBytes := [0x00, 0x00, 0x0B] }

/-- Closed 6-function `i32`-exact environment for `$level_mk_succ` (func 30). -/
def allocLvlEnv : ModuleEnv := fun f =>
  match f with
  | 4  => some { numParams := 3, numResults := 0, rawBytes := rawBody_set_error }
  | 20 => some { numParams := 2, numResults := 1, rawBytes := rawBody_hash_mix }
  | 24 => some spec_24_trap
  | 28 => some { numParams := 0, numResults := 0, rawBytes := rawBody_rehash_level_ht }
  | 29 => some { numParams := 3, numResults := 1, rawBytes := rawBody_level_intern }
  | 30 => some { numParams := 1, numResults := 1, rawBytes := rawBody_level_mk_succ }
  | _  => none

/-- Canonical lifted `TypedModuleEnv` for `$level_mk_succ`. -/
def typedAllocLvlEnv : TypedModuleEnv := liftModuleEnv allocLvlEnv

theorem allocLvlEnv_sub : SubEnvOrTrap allocLvlEnv verticalEnv := by
  intro f s h
  unfold allocLvlEnv at h
  split at h
  all_goals first | (cases h; exact Or.inl rfl) | (cases h; exact Or.inr ⟨rfl, rfl⟩) | cases h

private theorem lvl_ok_4  : specOk allocLvlEnv { numParams := 3, numResults := 0, rawBytes := rawBody_set_error } = true := by decide
private theorem lvl_ok_20 : specOk allocLvlEnv { numParams := 2, numResults := 1, rawBytes := rawBody_hash_mix } = true := by decide
private theorem lvl_ok_24 : specOk allocLvlEnv spec_24_trap = true := by decide
private theorem lvl_ok_28 : specOk allocLvlEnv { numParams := 0, numResults := 0, rawBytes := rawBody_rehash_level_ht } = true := by decide
set_option maxRecDepth 16384 in
private theorem lvl_ok_29 : specOk allocLvlEnv { numParams := 3, numResults := 1, rawBytes := rawBody_level_intern } = true := by decide
private theorem lvl_ok_30 : specOk allocLvlEnv { numParams := 1, numResults := 1, rawBytes := rawBody_level_mk_succ } = true := by decide

private theorem allocLvlEnv_specOk : ∀ f s, allocLvlEnv f = some s → specOk allocLvlEnv s = true := by
  intro f s hf; unfold allocLvlEnv at hf
  split at hf
  · cases hf; exact lvl_ok_4
  · cases hf; exact lvl_ok_20
  · cases hf; exact lvl_ok_24
  · cases hf; exact lvl_ok_28
  · cases hf; exact lvl_ok_29
  · cases hf; exact lvl_ok_30
  · cases hf

theorem allocLvlEnv_i32Exact : EnvI32Exact typedAllocLvlEnv allocLvlEnv where
  funcs_eq _ := rfl
  callees_exact f s hf := by
    obtain ⟨b, hd, hex, _⟩ := exact_and_closed_of_specOk (allocLvlEnv_specOk f s hf)
    exact ⟨b, hd, hex⟩

theorem allocLvlEnv_closed : EnvClosed allocLvlEnv := fun f s hf => by
  obtain ⟨b, hd, _, hcl⟩ := exact_and_closed_of_specOk (allocLvlEnv_specOk f s hf)
  exact ⟨b, hd, hcl⟩

/-- Trapping stub for dead SIMD helper `expr_ht_probe_intern_simd` (func 53, never reached
    when scalar flag `g 36 = 0`; `allKernelEnv 53 = none`). -/
def spec_53_trap : FuncSpec :=
  { numParams := 10, numResults := 1, rawBytes := [0x00, 0x00, 0x0B] }

/-- Closed 24-function `i32`-exact environment for all 7 Core DTT expr allocators
    (`spec_55`, `spec_64`, `spec_66`, `spec_72`, `spec_73`, `spec_74`, `spec_79`). -/
def allocExprEnv : ModuleEnv := fun f =>
  match f with
  | 4  => some spec_4   | 14 => some spec_14  | 20 => some spec_20  | 21 => some spec_21
  | 23 => some spec_23  | 24 => some spec_24  | 44 => some spec_44  | 45 => some spec_45
  | 46 => some spec_46  | 47 => some spec_47  | 48 => some spec_48  | 49 => some spec_49
  | 50 => some spec_50  | 51 => some spec_51  | 52 => some spec_52  | 53 => some spec_53_trap
  | 55 => some spec_55  | 63 => some spec_63  | 64 => some spec_64  | 66 => some spec_66
  | 72 => some spec_72  | 73 => some spec_73  | 74 => some spec_74  | 79 => some spec_79
  | _  => none

/-- Canonical lifted `TypedModuleEnv` for all 7 Core DTT expr allocators. -/
def typedAllocExprEnv : TypedModuleEnv := liftModuleEnv allocExprEnv

set_option maxRecDepth 16384 in
theorem allocExprEnv_sub : SubEnvOrTrap allocExprEnv allKernelEnv := by
  intro f s h; unfold allocExprEnv at h
  split at h
  all_goals first | (cases h; exact Or.inl rfl) | (cases h; exact Or.inr ⟨rfl, rfl⟩) | cases h

private theorem expr_ok_4  : specOk allocExprEnv spec_4  = true := by decide
private theorem expr_ok_14 : specOk allocExprEnv spec_14 = true := by decide
private theorem expr_ok_20 : specOk allocExprEnv spec_20 = true := by decide
private theorem expr_ok_21 : specOk allocExprEnv spec_21 = true := by decide
private theorem expr_ok_23 : specOk allocExprEnv spec_23 = true := by decide
set_option maxRecDepth 16384 in
private theorem expr_ok_24 : specOk allocExprEnv spec_24 = true := by decide
private theorem expr_ok_44 : specOk allocExprEnv spec_44 = true := by decide
private theorem expr_ok_45 : specOk allocExprEnv spec_45 = true := by decide
set_option maxRecDepth 16384 in
private theorem expr_ok_46 : specOk allocExprEnv spec_46 = true := by decide
set_option maxRecDepth 16384 in
private theorem expr_ok_47 : specOk allocExprEnv spec_47 = true := by decide
private theorem expr_ok_48 : specOk allocExprEnv spec_48 = true := by decide
private theorem expr_ok_49 : specOk allocExprEnv spec_49 = true := by decide
private theorem expr_ok_50 : specOk allocExprEnv spec_50 = true := by decide
set_option maxRecDepth 16384 in
private theorem expr_ok_51 : specOk allocExprEnv spec_51 = true := by decide
set_option maxRecDepth 16384 in
private theorem expr_ok_52 : specOk allocExprEnv spec_52 = true := by decide
private theorem expr_ok_53 : specOk allocExprEnv spec_53_trap = true := by decide
set_option maxRecDepth 16384 in
private theorem expr_ok_55 : specOk allocExprEnv spec_55 = true := by decide
set_option maxRecDepth 16384 in
private theorem expr_ok_63 : specOk allocExprEnv spec_63 = true := by decide
private theorem expr_ok_64 : specOk allocExprEnv spec_64 = true := by decide
private theorem expr_ok_66 : specOk allocExprEnv spec_66 = true := by decide
private theorem expr_ok_72 : specOk allocExprEnv spec_72 = true := by decide
private theorem expr_ok_73 : specOk allocExprEnv spec_73 = true := by decide
private theorem expr_ok_74 : specOk allocExprEnv spec_74 = true := by decide
private theorem expr_ok_79 : specOk allocExprEnv spec_79 = true := by decide

private theorem allocExprEnv_specOk : ∀ f s, allocExprEnv f = some s → specOk allocExprEnv s = true := by
  intro f s hf; unfold allocExprEnv at hf
  split at hf
  · cases hf; exact expr_ok_4
  · cases hf; exact expr_ok_14
  · cases hf; exact expr_ok_20
  · cases hf; exact expr_ok_21
  · cases hf; exact expr_ok_23
  · cases hf; exact expr_ok_24
  · cases hf; exact expr_ok_44
  · cases hf; exact expr_ok_45
  · cases hf; exact expr_ok_46
  · cases hf; exact expr_ok_47
  · cases hf; exact expr_ok_48
  · cases hf; exact expr_ok_49
  · cases hf; exact expr_ok_50
  · cases hf; exact expr_ok_51
  · cases hf; exact expr_ok_52
  · cases hf; exact expr_ok_53
  · cases hf; exact expr_ok_55
  · cases hf; exact expr_ok_63
  · cases hf; exact expr_ok_64
  · cases hf; exact expr_ok_66
  · cases hf; exact expr_ok_72
  · cases hf; exact expr_ok_73
  · cases hf; exact expr_ok_74
  · cases hf; exact expr_ok_79
  · cases hf

theorem allocExprEnv_i32Exact : EnvI32Exact typedAllocExprEnv allocExprEnv where
  funcs_eq _ := rfl
  callees_exact f s hf := by
    obtain ⟨b, hd, hex, _⟩ := exact_and_closed_of_specOk (allocExprEnv_specOk f s hf)
    exact ⟨b, hd, hex⟩

theorem allocExprEnv_closed : EnvClosed allocExprEnv := fun f s hf => by
  obtain ⟨b, hd, _, hcl⟩ := exact_and_closed_of_specOk (allocExprEnv_specOk f s hf)
  exact ⟨b, hd, hcl⟩

end Proofs.CoreDttSound
