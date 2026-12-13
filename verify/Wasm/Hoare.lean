import Wasm.Eval

/-!
  `Wasm.Hoare` — Zero-TCB Compositional Hoare Logic over `Wasm.ByteMem`.

  Every rule in this module is directly proved sound against `Wasm.byteEvalInstrs`
  and `Wasm.byteExecRaw` using ONLY Lean's standard core axioms
  (`propext`, `Classical.choice`, `Quot.sound`).

  Key features:
  - **Fuel-polymorphic total correctness (`WasmTriple` / `WasmWP`)**: proves both
    termination (non-trapping for all sufficiently large fuel) and functional
    postconditions, with zero manual fuel arithmetic at composition sites.
  - **Free arbitrary-fuel partial correctness (`WasmTriple.partial_sound`)**: via
    fuel monotonicity + determinism of `byteEvalInstrs`, any `WasmTriple` proof
    immediately implies arbitrary-fuel partial correctness for `byteExecRaw`.
  - **Full instruction coverage**: straight-line ops, all `i32` comparisons and
    arithmetic/bitwise ops, `ByteMem` loads/stores/copy, `if`, `block`, `br`,
    `br_if`, `return`, `loop` (invariant + decreasing measure), and `call`.
  - **Region Frame Rule (`hoare_frame` / `pwp_frame`)**: any predicate depending only
    on bytes in read-region `RBytes` and globals in `RGlobals` is automatically preserved
    across any block whose modifications stay inside disjoint `(W, G)`.
  - **Partial Weakest Precondition (`PWP` / `PartialTriple`)**: fuel-universally
    quantified partial correctness with `WasmWP.toPWP`, pure fuel-induction `pwp_loop`
    (no termination measure required), trap-eliminating load/store/call rules, and
    `pwp_frame`.
-/

namespace Wasm.Hoare

open Wasm

-- =============================================================================
-- 1. Fuel Monotonicity, Size Preservation & List-Append Lemmas
-- =============================================================================

/-- Mutual fuel monotonicity for `byteEvalInstr` and `byteEvalInstrs`:
    if evaluation succeeds with fuel `f`, it produces the exact same `.ok` result
    for every `f' ≥ f`. -/
theorem byteEval_mono_aux (env : ModuleEnv) :
    ∀ f,
      (∀ instr st ctrl st' f', f ≤ f' →
        byteEvalInstr env f instr st = .ok ctrl st' →
        byteEvalInstr env f' instr st = .ok ctrl st') ∧
      (∀ instrs st ctrl st' f', f ≤ f' →
        byteEvalInstrs env f instrs st = .ok ctrl st' →
        byteEvalInstrs env f' instrs st = .ok ctrl st') := by
  intro f
  induction f with
  | zero =>
    refine ⟨?_, ?_⟩
    · intro _ _ _ _ _ _ h; cases h
    · intro _ _ _ _ _ _ h; cases h
  | succ f ih =>
    rcases ih with ⟨ihI, ihIs⟩
    refine ⟨?_, ?_⟩
    · intro instr st ctrl st' f' hle h
      obtain ⟨k, rfl⟩ : ∃ k, f' = k + 1 := ⟨f' - 1, by omega⟩
      have hfk : f ≤ k := by omega
      cases instr with
      | nop | unreachable | drop | select | ret | br _ | brIf _
      | localGet _ | localSet _ | localTee _ | globalGet _ | globalSet _
      | i32Const _ | i64Const _
      | i32Load _ _ | i64Load _ _ | i32Load8U _ _
      | i32Store _ _ | i64Store _ _ | i32Store8 _ _
      | memoryCopy | memoryFill
      | i32Eqz | i32Eq | i32Ne | i32LtS | i32LtU | i32GtS | i32GtU
      | i32LeS | i32LeU | i32GeS | i32GeU | i64Eq | i64Ne
      | i32Add | i32Sub | i32Mul | i32And | i32Or | i32Xor
      | i32Shl | i32ShrS | i32ShrU | i64Or | i64Shl | i64ExtendI32U =>
        exact h
      | block bt body =>
        simp only [byteEvalInstr] at h ⊢
        cases hb : byteEvalInstrs env f body st with
        | trap _ => rw [hb] at h; cases h
        | ok cb st1 =>
          rw [hb] at h
          rw [ihIs body st cb st1 k hfk hb]
          exact h
      | loop bt body =>
        simp only [byteEvalInstr] at h ⊢
        cases hb : byteEvalInstrs env f body st with
        | trap _ => rw [hb] at h; cases h
        | ok cb st1 =>
          rw [hb] at h
          rw [ihIs body st cb st1 k hfk hb]
          cases cb with
          | normal => exact h
          | ret => exact h
          | br d =>
            cases d with
            | zero => exact ihI (.loop bt body) st1 ctrl st' k hfk h
            | succ _ => exact h
      | ifElse bt tb eb =>
        simp only [byteEvalInstr] at h ⊢
        cases hstk : st.stack with
        | nil => rw [hstk] at h; cases h
        | cons c rest =>
          rw [hstk] at h; dsimp only at h ⊢
          cases hb : byteEvalInstrs env f (if c != 0 then tb else eb) { st with stack := rest } with
          | trap _ => rw [hb] at h; cases h
          | ok cb st1 =>
            rw [hb] at h
            rw [ihIs (if c != 0 then tb else eb) { st with stack := rest } cb st1 k hfk hb]
            exact h
      | call funcIdx =>
        simp only [byteEvalInstr] at h ⊢
        cases henv : env funcIdx with
        | none => rw [henv] at h; cases h
        | some spec =>
          rw [henv] at h; dsimp only at h ⊢
          cases hdec : Decode.decodeBody spec.rawBytes with
          | none => rw [hdec] at h; cases h
          | some body =>
            rw [hdec] at h; dsimp only at h ⊢
            cases hpop : popArgs spec.numParams st.stack with
            | none => rw [hpop] at h; cases h
            | some p =>
              rw [hpop] at h; dsimp only at h ⊢
              let calleeSt : ByteState := {
                locals := initLocals p.1, globals := st.globals, mem := st.mem, stack := []
              }
              cases hc : byteEvalInstrs env f body.instrs calleeSt with
              | trap _ => rw [hc] at h; cases h
              | ok cc resSt =>
                rw [hc] at h
                rw [ihIs body.instrs calleeSt cc resSt k hfk hc]
                exact h
      | callIndirect _ tableIdx =>
        simp only [byteEvalInstr] at h ⊢
        cases hstk : st.stack with
        | nil => rw [hstk] at h; cases h
        | cons slot stkAfterSlot =>
          rw [hstk] at h; dsimp only at h ⊢
          cases henv : env (tableSlotKey tableIdx slot.toNat) with
          | none => rw [henv] at h; cases h
          | some spec =>
            rw [henv] at h; dsimp only at h ⊢
            cases hdec : Decode.decodeBody spec.rawBytes with
            | none => rw [hdec] at h; cases h
            | some body =>
              rw [hdec] at h; dsimp only at h ⊢
              cases hpop : popArgs spec.numParams stkAfterSlot with
              | none => rw [hpop] at h; cases h
              | some p =>
                rw [hpop] at h; dsimp only at h ⊢
                let calleeSt : ByteState := {
                  locals := initLocals p.1, globals := st.globals, mem := st.mem, stack := []
                }
                cases hc : byteEvalInstrs env f body.instrs calleeSt with
                | trap _ => rw [hc] at h; cases h
                | ok cc resSt =>
                  rw [hc] at h
                  rw [ihIs body.instrs calleeSt cc resSt k hfk hc]
                  exact h
    · intro instrs st ctrl st' f' hle h
      obtain ⟨k, rfl⟩ : ∃ k, f' = k + 1 := ⟨f' - 1, by omega⟩
      have hfk : f ≤ k := by omega
      cases instrs with
      | nil => simpa only [byteEvalInstrs] using h
      | cons i is =>
        simp only [byteEvalInstrs] at h ⊢
        cases hi : byteEvalInstr env f i st with
        | trap _ => rw [hi] at h; cases h
        | ok ci st1 =>
          rw [hi] at h
          rw [ihI i st ci st1 k hfk hi]
          cases ci with
          | normal => exact ihIs is st1 ctrl st' k hfk h
          | br _ => exact h
          | ret => exact h

theorem byteEvalInstr_mono {env : ModuleEnv} {f f' : Nat} {i : Instr}
    {st st' : ByteState} {ctrl : Control}
    (h : byteEvalInstr env f i st = .ok ctrl st') (hle : f ≤ f') :
    byteEvalInstr env f' i st = .ok ctrl st' :=
  (byteEval_mono_aux env f).1 i st ctrl st' f' hle h

theorem byteEvalInstrs_mono {env : ModuleEnv} {f f' : Nat} {is : List Instr}
    {st st' : ByteState} {ctrl : Control}
    (h : byteEvalInstrs env f is st = .ok ctrl st') (hle : f ≤ f') :
    byteEvalInstrs env f' is st = .ok ctrl st' :=
  (byteEval_mono_aux env f).2 is st ctrl st' f' hle h

/-- Sequential append lemma (normal exit of first list):
    if `is1` evaluates to `.ok .normal st1` in fuel `f1`, and `is2` evaluates to
    `.ok ctrl st2` in fuel `f2`, then `is1 ++ is2` evaluates to `.ok ctrl st2`
    for every `fuel ≥ f1 + f2`. -/
theorem byteEvalInstrs_append_normal {env : ModuleEnv}
    {is1 is2 : List Instr} {st st1 st2 : ByteState} {ctrl : Control}
    {f1 f2 fuel : Nat}
    (h1 : byteEvalInstrs env f1 is1 st = .ok .normal st1)
    (h2 : byteEvalInstrs env f2 is2 st1 = .ok ctrl st2)
    (hfuel : f1 + f2 ≤ fuel) :
    byteEvalInstrs env fuel (is1 ++ is2) st = .ok ctrl st2 := by
  induction is1 generalizing st f1 fuel with
  | nil =>
    cases f1 with
    | zero => cases h1
    | succ _ =>
      simp only [byteEvalInstrs, ByteEvalResult.ok.injEq, true_and] at h1
      subst h1
      exact byteEvalInstrs_mono h2 (by omega)
  | cons i rest ih =>
    cases f1 with
    | zero => cases h1
    | succ f1' =>
      obtain ⟨fuel', rfl⟩ : ∃ fuel', fuel = fuel' + 1 := ⟨fuel - 1, by omega⟩
      simp only [List.cons_append, byteEvalInstrs] at h1 ⊢
      cases hi : byteEvalInstr env f1' i st with
      | trap _ => rw [hi] at h1; cases h1
      | ok ci stMid =>
        rw [hi] at h1
        cases ci with
        | normal =>
          rw [byteEvalInstr_mono hi (by omega)]
          exact ih h1 (by omega)
        | br _ => cases h1
        | ret => cases h1

/-- Sequential append lemma (early exit `.br` or `.ret` of first list):
    if `is1` exits early with `ctrl ≠ .normal` in fuel `f1`, then `is1 ++ is2`
    exits with the exact same `.ok ctrl st1` for every `fuel ≥ f1`. -/
theorem byteEvalInstrs_append_early {env : ModuleEnv}
    {is1 is2 : List Instr} {st st1 : ByteState} {ctrl : Control}
    {f1 fuel : Nat}
    (h1 : byteEvalInstrs env f1 is1 st = .ok ctrl st1)
    (hne : ctrl ≠ .normal)
    (hfuel : f1 ≤ fuel) :
    byteEvalInstrs env fuel (is1 ++ is2) st = .ok ctrl st1 := by
  induction is1 generalizing st f1 fuel with
  | nil =>
    cases f1 with
    | zero => cases h1
    | succ _ =>
      simp only [byteEvalInstrs, ByteEvalResult.ok.injEq] at h1
      exact absurd h1.1.symm hne
  | cons i rest ih =>
    cases f1 with
    | zero => cases h1
    | succ f1' =>
      obtain ⟨fuel', rfl⟩ : ∃ fuel', fuel = fuel' + 1 := ⟨fuel - 1, by omega⟩
      simp only [List.cons_append, byteEvalInstrs] at h1 ⊢
      cases hi : byteEvalInstr env f1' i st with
      | trap _ => rw [hi] at h1; cases h1
      | ok ci stMid =>
        rw [hi] at h1
        rw [byteEvalInstr_mono hi (by omega)]
        cases ci with
        | normal => exact ih h1 (by omega)
        | br _ => exact h1
        | ret => exact h1

/-- Unchecked 32-bit little-endian write (exact payload of `ByteMem.store32` when in bounds). -/
def write32Raw (m : ByteMem) (addr val : UInt32) : ByteMem :=
  let b0 : UInt8 := (val &&& 0xFF).toUInt8
  let b1 : UInt8 := ((val >>> 8) &&& 0xFF).toUInt8
  let b2 : UInt8 := ((val >>> 16) &&& 0xFF).toUInt8
  let b3 : UInt8 := ((val >>> 24) &&& 0xFF).toUInt8
  { m with
    read8 := fun a =>
      if a == addr then b0
      else if a == addr + 1 then b1
      else if a == addr + 2 then b2
      else if a == addr + 3 then b3
      else m.read8 a
    writeLog := (addr.toNat, 4) :: m.writeLog
  }

/-- Unchecked 8-bit write (exact payload of `ByteMem.store8` when in bounds). -/
def write8Raw (m : ByteMem) (addr val : UInt32) : ByteMem :=
  let b : UInt8 := (val &&& 0xFF).toUInt8
  { m with
    read8 := fun a => if a == addr then b else m.read8 a
    writeLog := (addr.toNat, 1) :: m.writeLog
  }

theorem store32_eq_some_write32Raw {m : ByteMem} {addr val : UInt32}
    (h : addr.toNat + 4 ≤ m.sizeBytes) :
    m.store32 addr val = some (write32Raw m addr val) := by
  unfold ByteMem.store32 ByteMem.inBounds32 write32Raw
  simp only [h, decide_true, ↓reduceIte]

theorem store8_eq_some_write8Raw {m : ByteMem} {addr val : UInt32}
    (h : addr.toNat + 1 ≤ m.sizeBytes) :
    m.store8 addr val = some (write8Raw m addr val) := by
  unfold ByteMem.store8 ByteMem.inBounds8 write8Raw
  simp only [h, decide_true, ↓reduceIte]

theorem ByteMem.load32_eq_some_read32 {m : ByteMem} {addr : UInt32}
    (h : addr.toNat + 4 ≤ m.sizeBytes) :
    m.load32 addr = some (m.read32 addr) := by
  unfold ByteMem.load32 ByteMem.inBounds32
  simp only [h, decide_true, ↓reduceIte]

theorem ByteMem.load8U_eq_some_read8 {m : ByteMem} {addr : UInt32}
    (h : addr.toNat + 1 ≤ m.sizeBytes) :
    m.load8U addr = some (m.read8 addr).toUInt32 := by
  unfold ByteMem.load8U ByteMem.inBounds8
  simp only [h, decide_true, ↓reduceIte]

theorem ByteMem.store32_sizeBytes {m m' : ByteMem} {addr val : UInt32}
    (h : m.store32 addr val = some m') : m'.sizeBytes = m.sizeBytes := by
  unfold ByteMem.store32 at h; split at h <;> cases h; rfl

theorem ByteMem.store8_sizeBytes {m m' : ByteMem} {addr val : UInt32}
    (h : m.store8 addr val = some m') : m'.sizeBytes = m.sizeBytes := by
  unfold ByteMem.store8 at h; split at h <;> cases h; rfl

theorem ByteMem.copyBytes_sizeBytes {m m' : ByteMem} {dst src len : UInt32}
    (h : m.copyBytes dst src len = some m') : m'.sizeBytes = m.sizeBytes := by
  unfold ByteMem.copyBytes at h; split at h <;> cases h; rfl

theorem ByteMem.fillBytes_sizeBytes {m m' : ByteMem} {dst val len : UInt32}
    (h : m.fillBytes dst val len = some m') : m'.sizeBytes = m.sizeBytes := by
  unfold ByteMem.fillBytes at h; split at h <;> cases h; rfl

theorem ByteMem.load64_eq_some_read64 {m : ByteMem} {addr : UInt32}
    (h : addr.toNat + 8 ≤ m.sizeBytes) :
    m.load64 addr = some (m.read64 addr) := by
  unfold ByteMem.load64 ByteMem.inBounds64
  simp only [h, decide_true, ↓reduceIte]

theorem ByteMem.store64_sizeBytes {m m' : ByteMem} {addr : UInt32} {val : UInt64}
    (h : m.store64 addr val = some m') : m'.sizeBytes = m.sizeBytes := by
  unfold ByteMem.store64 at h; split at h <;> cases h; rfl

-- =============================================================================
-- 1b. Reusable UInt32 Address-Arithmetic Lemmas (Fast, No `decide`/`omega` Spam)
-- =============================================================================

theorem u32_toNat_lt (x : UInt32) : x.toNat < 2 ^ 32 :=
  x.toBitVec.isLt

theorem u32_add_toNat_of_lt {a b : UInt32} (h : a.toNat + b.toNat < 2 ^ 32) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt32.toNat_add, Nat.mod_eq_of_lt h]

theorem u32_add_ofNat_toNat {x : UInt32} {k : Nat} (hk : x.toNat + k < 2 ^ 32) :
    (x + UInt32.ofNat k).toNat = x.toNat + k := by
  have hklt : k < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.le_add_left k x.toNat) hk
  have hk' : (UInt32.ofNat k).toNat = k := Nat.mod_eq_of_lt hklt
  rw [UInt32.toNat_add, hk', Nat.mod_eq_of_lt hk]

theorem u32_sub_toNat_of_le {a b : UInt32} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat :=
  UInt32.toNat_sub_of_le a b (UInt32.le_iff_toNat_le.mpr h)

theorem u32_add_noWrap_of_le {a b : UInt32} {lim : Nat}
    (hlim : lim ≤ 2 ^ 32) (h : a.toNat + b.toNat < lim) :
    a.toNat + b.toNat < 2 ^ 32 :=
  Nat.lt_of_lt_of_le h hlim

theorem u32_addr_off_bounds {base off : UInt32} {span width sz : Nat}
    (hspan : base.toNat + span ≤ sz) (hsz : sz ≤ 2 ^ 32)
    (hoff : off.toNat + width ≤ span) (hw : 0 < width) :
    base.toNat + off.toNat < 2 ^ 32 ∧ base.toNat + off.toNat + width ≤ sz := by
  have h1 : base.toNat + off.toNat + width ≤ sz :=
    Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hoff base.toNat) hspan
  have h2 : base.toNat + off.toNat < sz :=
    Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hw) h1
  exact ⟨Nat.lt_of_lt_of_le h2 hsz, h1⟩

theorem u32_ne_of_toNat_lt {a b : UInt32} (h : a.toNat < b.toNat) : a ≠ b :=
  fun heq => Nat.ne_of_lt h (congrArg UInt32.toNat heq)

theorem effectiveAddr_zero (base : UInt32) : effectiveAddr base 0 = some base := by
  unfold effectiveAddr
  have hlt : (0 : UInt32).toNat + base.toNat < 2 ^ 32 := by
    rw [UInt32.toNat_zero, Nat.zero_add]
    exact base.toBitVec.isLt
  simp only [hlt, ↓reduceIte, UInt32.zero_add]

theorem effectiveAddr_of_lt {base offset : UInt32}
    (h : base.toNat + offset.toNat < 2 ^ 32) :
    effectiveAddr base offset = some (base + offset) := by
  unfold effectiveAddr
  have hcomm : offset.toNat + base.toNat < 2 ^ 32 := by rw [Nat.add_comm]; exact h
  simp only [hcomm, ↓reduceIte, UInt32.add_comm]

-- =============================================================================
-- 2. Core Hoare-Logic & Weakest-Precondition Definitions
-- =============================================================================

/-- Predicate on Wasm32 `ByteState`. -/
abbrev StatePred := ByteState → Prop

/-- Postcondition on `(Control, ByteState)` — handles `.normal`, `.br d`, and `.ret`. -/
abbrev CtrlPred := Control → ByteState → Prop

/-- Normal-exit postcondition: terminates with `.normal` and satisfies `Q`. -/
def NormalPost (Q : StatePred) : CtrlPred :=
  fun c st => c = .normal ∧ Q st

/-- Function-level postcondition: terminates with `.normal` or `.ret` and satisfies `Q`. -/
def FuncPost (Q : StatePred) : CtrlPred :=
  fun c st => (c = .normal ∨ c = .ret) ∧ Q st

/--
  Pointwise fuel-polymorphic weakest precondition:
  starting from state `st`, evaluating `instrs` succeeds (never traps) for all
  sufficiently large fuel `fuel ≥ F`, producing `.ok ctrl st'` satisfying `Q ctrl st'`.
-/
def WasmWP (env : ModuleEnv) (instrs : List Instr) (st : ByteState) (Q : CtrlPred) : Prop :=
  ∃ F, ∀ fuel, F ≤ fuel →
    ∃ ctrl st', byteEvalInstrs env fuel instrs st = .ok ctrl st' ∧ Q ctrl st'

/--
  Fuel-polymorphic compositional Hoare triple over `Wasm.ByteMem`:
  for every initial state `st` satisfying `P`, executing `instrs` terminates
  (for all sufficiently large fuel) with `.ok ctrl st'` satisfying `Q ctrl st'`.
-/
def WasmTriple (env : ModuleEnv) (P : StatePred) (instrs : List Instr) (Q : CtrlPred) : Prop :=
  ∀ st, P st → WasmWP env instrs st Q

-- =============================================================================
-- 3. Soundness Bridges to `byteExecRaw` (Both Total & Arbitrary-Fuel Partial!)
-- =============================================================================

/-- Any `WasmWP` implies arbitrary-fuel partial correctness via fuel monotonicity. -/
theorem WasmWP.partial_sound {env : ModuleEnv} {instrs : List Instr} {st : ByteState} {Q : CtrlPred}
    (hwp : WasmWP env instrs st Q)
    {fuel : Nat} {ctrl : Control} {st' : ByteState}
    (hev : byteEvalInstrs env fuel instrs st = .ok ctrl st') :
    Q ctrl st' := by
  obtain ⟨F, hF⟩ := hwp
  obtain ⟨ctrl2, st2, hev2, hQ⟩ := hF (max fuel F) (Nat.le_max_right fuel F)
  have hev1 := byteEvalInstrs_mono hev (Nat.le_max_left fuel F)
  rw [hev1] at hev2
  cases hev2
  exact hQ

/-- Any `WasmTriple` implies arbitrary-fuel partial correctness (zero fuel threshold needed!). -/
theorem WasmTriple.partial_sound {env : ModuleEnv} {P : StatePred} {instrs : List Instr} {Q : CtrlPred}
    (htriple : WasmTriple env P instrs Q)
    {fuel : Nat} {st st' : ByteState} {ctrl : Control}
    (hpre : P st)
    (hev : byteEvalInstrs env fuel instrs st = .ok ctrl st') :
    Q ctrl st' :=
  (htriple st hpre).partial_sound hev

/-- Total-correctness bridge from `WasmTriple` to `byteExecRaw`:
    there exists a fuel bound `F` such that for all `fuel ≥ F`, `byteExecRaw`
    succeeds with `some (st'.stack, st'.globals, st'.mem)` satisfying `Q st'`. -/
theorem byteExecRaw_of_triple
    {env : ModuleEnv} {rawBytes : List UInt8} {body : FuncBody}
    {P Q : StatePred}
    (hdec : Decode.decodeBody rawBytes = some body)
    (htriple : WasmTriple env P body.instrs (FuncPost Q))
    (args : List UInt32) (globals : Nat → UInt32) (mem : ByteMem)
    (hpre : P { locals := initLocals args, globals := globals, mem := mem, stack := [] }) :
    ∃ F, ∀ fuel, F ≤ fuel →
      ∃ st', byteExecRaw env fuel rawBytes args globals mem = some (st'.stack, st'.globals, st'.mem) ∧
        Q st' := by
  obtain ⟨F, hF⟩ := htriple _ hpre
  refine ⟨F, fun fuel hfuel => ?_⟩
  obtain ⟨ctrl, st', hev, hctrl, hQ⟩ := hF fuel hfuel
  refine ⟨st', ?_, hQ⟩
  unfold byteExecRaw
  rw [hdec]; dsimp only
  rw [hev]
  rcases hctrl with rfl | rfl <;> rfl

/-- Arbitrary-fuel partial-correctness bridge from `WasmTriple` to `byteExecRaw`:
    for ANY `fuel`, if `byteExecRaw` returns `some (res, g', m')`, then `Q` holds
    for some final state with `(res, g', m')`. -/
theorem byteExecRaw_partial_of_triple
    {env : ModuleEnv} {rawBytes : List UInt8} {body : FuncBody}
    {P Q : StatePred}
    (hdec : Decode.decodeBody rawBytes = some body)
    (htriple : WasmTriple env P body.instrs (FuncPost Q))
    {fuel : Nat} {args res : List UInt32} {globals g' : Nat → UInt32} {mem m' : ByteMem}
    (hpre : P { locals := initLocals args, globals := globals, mem := mem, stack := [] })
    (hexec : byteExecRaw env fuel rawBytes args globals mem = some (res, g', m')) :
    ∃ st', st'.stack = res ∧ st'.globals = g' ∧ st'.mem = m' ∧ Q st' := by
  unfold byteExecRaw at hexec
  rw [hdec] at hexec; dsimp only at hexec
  cases hev : byteEvalInstrs env fuel body.instrs
      { locals := initLocals args, globals := globals, mem := mem, stack := [] } with
  | trap _ => rw [hev] at hexec; cases hexec
  | ok ctrl st' =>
    rw [hev] at hexec
    cases ctrl with
    | br _ => cases hexec
    | normal =>
      dsimp only at hexec; cases hexec
      have ⟨_, hQ⟩ := htriple.partial_sound hpre hev
      exact ⟨st', rfl, rfl, rfl, hQ⟩
    | ret =>
      dsimp only at hexec; cases hexec
      have ⟨_, hQ⟩ := htriple.partial_sound hpre hev
      exact ⟨st', rfl, rfl, rfl, hQ⟩

-- =============================================================================
-- 4. Structural Hoare Rules
-- =============================================================================

theorem wp_conseq {env is st} {Q1 Q2 : CtrlPred}
    (h : WasmWP env is st Q1) (himp : ∀ c st', Q1 c st' → Q2 c st') :
    WasmWP env is st Q2 := by
  obtain ⟨F, hF⟩ := h
  exact ⟨F, fun fuel hf => let ⟨c, st', hev, hq⟩ := hF fuel hf; ⟨c, st', hev, himp c st' hq⟩⟩

theorem hoare_conseq {env} {P1 P2 : StatePred} {is : List Instr} {Q1 Q2 : CtrlPred}
    (hpre : ∀ st, P1 st → P2 st)
    (htriple : WasmTriple env P2 is Q1)
    (hpost : ∀ c st', Q1 c st' → Q2 c st') :
    WasmTriple env P1 is Q2 :=
  fun st hp => wp_conseq (htriple st (hpre st hp)) hpost

theorem hoare_conseq_pre {env} {P1 P2 : StatePred} {is : List Instr} {Q : CtrlPred}
    (hpre : ∀ st, P1 st → P2 st) (htriple : WasmTriple env P2 is Q) :
    WasmTriple env P1 is Q :=
  hoare_conseq hpre htriple (fun _ _ h => h)

theorem hoare_conseq_post {env} {P : StatePred} {is : List Instr} {Q1 Q2 : CtrlPred}
    (htriple : WasmTriple env P is Q1) (hpost : ∀ c st', Q1 c st' → Q2 c st') :
    WasmTriple env P is Q2 :=
  hoare_conseq (fun _ h => h) htriple hpost

theorem hoare_false {env is Q} : WasmTriple env (fun _ => False) is Q :=
  fun _ h => False.elim h

theorem hoare_pure {env} {p : Prop} {P : StatePred} {is : List Instr} {Q : CtrlPred}
    (h : p → WasmTriple env P is Q) :
    WasmTriple env (fun st => p ∧ P st) is Q :=
  fun st ⟨hp, hP⟩ => h hp st hP

theorem hoare_ex {env} {α : Type u} {P : α → StatePred} {is : List Instr} {Q : CtrlPred}
    (h : ∀ x, WasmTriple env (P x) is Q) :
    WasmTriple env (fun st => ∃ x, P x st) is Q :=
  fun st ⟨x, hx⟩ => h x st hx

theorem wp_nil {env st Q} (h : Q .normal st) : WasmWP env [] st Q :=
  ⟨1, fun fuel hf => by
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    exact ⟨.normal, st, rfl, h⟩⟩

theorem hoare_nil {env} {P : StatePred} {Q : CtrlPred}
    (h : ∀ st, P st → Q .normal st) :
    WasmTriple env P [] Q :=
  fun st hp => wp_nil (h st hp)

theorem wp_seq {env is1 is2 st} {Q : CtrlPred}
    (h : WasmWP env is1 st (fun c st1 =>
      match c with
      | .normal => WasmWP env is2 st1 Q
      | .br d => Q (.br d) st1
      | .ret => Q .ret st1)) :
    WasmWP env (is1 ++ is2) st Q := by
  obtain ⟨F1, hF1⟩ := h
  obtain ⟨c1, st1, hev1, hq1⟩ := hF1 F1 (Nat.le_refl F1)
  cases c1 with
  | normal =>
    obtain ⟨F2, hF2⟩ := hq1
    refine ⟨F1 + F2, fun fuel hfuel => ?_⟩
    obtain ⟨c2, st2, hev2, hq2⟩ := hF2 F2 (Nat.le_refl F2)
    exact ⟨c2, st2, byteEvalInstrs_append_normal hev1 hev2 hfuel, hq2⟩
  | br d =>
    refine ⟨F1, fun fuel hfuel => ?_⟩
    exact ⟨.br d, st1, byteEvalInstrs_append_early hev1 (fun hc => by cases hc) hfuel, hq1⟩
  | ret =>
    refine ⟨F1, fun fuel hfuel => ?_⟩
    exact ⟨.ret, st1, byteEvalInstrs_append_early hev1 (fun hc => by cases hc) hfuel, hq1⟩

theorem hoare_seq {env} {P : StatePred} {is1 is2 : List Instr} {Q1 Q2 : CtrlPred}
    (h1 : WasmTriple env P is1 Q1)
    (h2 : WasmTriple env (fun st => Q1 .normal st) is2 Q2)
    (hearly : ∀ c st, c ≠ .normal → Q1 c st → Q2 c st) :
    WasmTriple env P (is1 ++ is2) Q2 := by
  intro st hp
  apply wp_seq
  apply wp_conseq (h1 st hp)
  intro c st1 hq1
  cases c with
  | normal => exact h2 st1 hq1
  | br d => exact hearly (.br d) st1 (fun hc => by cases hc) hq1
  | ret => exact hearly .ret st1 (fun hc => by cases hc) hq1

theorem hoare_cons {env} {P : StatePred} {i : Instr} {is : List Instr} {Q1 Q2 : CtrlPred}
    (h1 : WasmTriple env P [i] Q1)
    (h2 : WasmTriple env (fun st => Q1 .normal st) is Q2)
    (hearly : ∀ c st, c ≠ .normal → Q1 c st → Q2 c st) :
    WasmTriple env P (i :: is) Q2 :=
  hoare_seq (is1 := [i]) (is2 := is) h1 h2 hearly

-- =============================================================================
-- 5. Straight-Line Instruction WP & Hoare Rules
-- =============================================================================

/-- Generic 1-step normal WP helper: if `byteEvalInstr env (f + 1) i st = .ok .normal st'`
    independently of `f`, then `WasmWP env is st' Q` implies `WasmWP env (i :: is) st Q`. -/
theorem wp_step_normal {env i is st st' Q}
    (hstep : ∀ f, byteEvalInstr env (f + 1) i st = .ok .normal st')
    (hcont : WasmWP env is st' Q) :
    WasmWP env (i :: is) st Q := by
  obtain ⟨F, hF⟩ := hcont
  refine ⟨F + 2, fun fuel hf => ?_⟩
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 2 := ⟨fuel - 2, by omega⟩
  obtain ⟨ctrl, stFinal, hev, hq⟩ := hF (f + 1) (by omega)
  refine ⟨ctrl, stFinal, ?_, hq⟩
  simp only [byteEvalInstrs, hstep f]
  exact hev

theorem wp_nop {env is st Q} (h : WasmWP env is st Q) :
    WasmWP env (.nop :: is) st Q :=
  wp_step_normal (fun _ => rfl) h

theorem hoare_nop {env} {P : StatePred} :
    WasmTriple env P [.nop] (NormalPost P) :=
  fun _ hp => wp_nop (wp_nil ⟨rfl, hp⟩)

theorem wp_drop {env is locals globals mem v rest Q}
    (h : WasmWP env is ⟨locals, globals, mem, rest⟩ Q) :
    WasmWP env (.drop :: is) ⟨locals, globals, mem, v :: rest⟩ Q :=
  wp_step_normal (fun _ => rfl) h

theorem hoare_drop {env} {Q : StatePred} :
    WasmTriple env
      (fun st => ∃ v rest, st.stack = v :: rest ∧ Q { st with stack := rest })
      [.drop] (NormalPost Q) := by
  rintro ⟨l, g, m, stk⟩ ⟨v, rest, rfl, hq⟩
  exact wp_drop (wp_nil ⟨rfl, hq⟩)

theorem wp_select {env is locals globals mem c v2 v1 rest Q}
    (h : WasmWP env is ⟨locals, globals, mem, (if c != 0 then v1 else v2) :: rest⟩ Q) :
    WasmWP env (.select :: is) ⟨locals, globals, mem, c :: v2 :: v1 :: rest⟩ Q :=
  wp_step_normal (fun _ => rfl) h

theorem hoare_select {env} {Q : StatePred} :
    WasmTriple env
      (fun st => ∃ c v2 v1 rest, st.stack = c :: v2 :: v1 :: rest ∧
        Q { st with stack := (if c != 0 then v1 else v2) :: rest })
      [.select] (NormalPost Q) := by
  rintro ⟨l, g, m, stk⟩ ⟨c, v2, v1, rest, rfl, hq⟩
  exact wp_select (wp_nil ⟨rfl, hq⟩)

theorem wp_i32Const {env v is locals globals mem stack Q}
    (h : WasmWP env is ⟨locals, globals, mem, v :: stack⟩ Q) :
    WasmWP env (.i32Const v :: is) ⟨locals, globals, mem, stack⟩ Q :=
  wp_step_normal (fun _ => rfl) h

theorem hoare_const {env} (v : UInt32) (Q : StatePred) :
    WasmTriple env (fun st => Q { st with stack := v :: st.stack }) [.i32Const v] (NormalPost Q) :=
  fun ⟨_, _, _, _⟩ hq => wp_i32Const (wp_nil ⟨rfl, hq⟩)

theorem wp_localGet {env idx is locals globals mem stack Q}
    (h : WasmWP env is ⟨locals, globals, mem, locals idx :: stack⟩ Q) :
    WasmWP env (.localGet idx :: is) ⟨locals, globals, mem, stack⟩ Q :=
  wp_step_normal (fun _ => rfl) h

theorem hoare_local_get {env} (idx : Nat) (Q : StatePred) :
    WasmTriple env (fun st => Q { st with stack := st.locals idx :: st.stack })
      [.localGet idx] (NormalPost Q) :=
  fun ⟨_, _, _, _⟩ hq => wp_localGet (wp_nil ⟨rfl, hq⟩)

theorem wp_localSet {env idx is locals globals mem v rest Q}
    (h : WasmWP env is ⟨setAt locals idx v, globals, mem, rest⟩ Q) :
    WasmWP env (.localSet idx :: is) ⟨locals, globals, mem, v :: rest⟩ Q :=
  wp_step_normal (fun _ => rfl) h

theorem hoare_local_set {env} (idx : Nat) (Q : StatePred) :
    WasmTriple env
      (fun st => ∃ v rest, st.stack = v :: rest ∧
        Q { st with locals := setAt st.locals idx v, stack := rest })
      [.localSet idx] (NormalPost Q) := by
  rintro ⟨l, g, m, stk⟩ ⟨v, rest, rfl, hq⟩
  exact wp_localSet (wp_nil ⟨rfl, hq⟩)

theorem wp_localTee {env idx is locals globals mem v rest Q}
    (h : WasmWP env is ⟨setAt locals idx v, globals, mem, v :: rest⟩ Q) :
    WasmWP env (.localTee idx :: is) ⟨locals, globals, mem, v :: rest⟩ Q :=
  wp_step_normal (fun _ => rfl) h

theorem hoare_local_tee {env} (idx : Nat) (Q : StatePred) :
    WasmTriple env
      (fun st => ∃ v rest, st.stack = v :: rest ∧
        Q { st with locals := setAt st.locals idx v, stack := v :: rest })
      [.localTee idx] (NormalPost Q) := by
  rintro ⟨l, g, m, stk⟩ ⟨v, rest, rfl, hq⟩
  exact wp_localTee (wp_nil ⟨rfl, hq⟩)

theorem wp_globalGet {env idx is locals globals mem stack Q}
    (h : WasmWP env is ⟨locals, globals, mem, globals idx :: stack⟩ Q) :
    WasmWP env (.globalGet idx :: is) ⟨locals, globals, mem, stack⟩ Q :=
  wp_step_normal (fun _ => rfl) h

theorem hoare_global_get {env} (idx : Nat) (Q : StatePred) :
    WasmTriple env (fun st => Q { st with stack := st.globals idx :: st.stack })
      [.globalGet idx] (NormalPost Q) :=
  fun ⟨_, _, _, _⟩ hq => wp_globalGet (wp_nil ⟨rfl, hq⟩)

theorem wp_globalSet {env idx is locals globals mem v rest Q}
    (h : WasmWP env is ⟨locals, setAt globals idx v, mem, rest⟩ Q) :
    WasmWP env (.globalSet idx :: is) ⟨locals, globals, mem, v :: rest⟩ Q :=
  wp_step_normal (fun _ => rfl) h

theorem hoare_global_set {env} (idx : Nat) (Q : StatePred) :
    WasmTriple env
      (fun st => ∃ v rest, st.stack = v :: rest ∧
        Q { st with globals := setAt st.globals idx v, stack := rest })
      [.globalSet idx] (NormalPost Q) := by
  rintro ⟨l, g, m, stk⟩ ⟨v, rest, rfl, hq⟩
  exact wp_globalSet (wp_nil ⟨rfl, hq⟩)

-- Unary & Binary i32 Operations

theorem wp_i32Eqz {env is locals globals mem a rest Q}
    (h : WasmWP env is ⟨locals, globals, mem, boolToU32 (a == 0) :: rest⟩ Q) :
    WasmWP env (.i32Eqz :: is) ⟨locals, globals, mem, a :: rest⟩ Q :=
  wp_step_normal (fun _ => rfl) h

theorem wp_i32Eq {env is locals globals mem b a rest Q}
    (h : WasmWP env is ⟨locals, globals, mem, boolToU32 (a == b) :: rest⟩ Q) :
    WasmWP env (.i32Eq :: is) ⟨locals, globals, mem, b :: a :: rest⟩ Q :=
  wp_step_normal (fun _ => rfl) h

theorem wp_i32Ne {env is locals globals mem b a rest Q}
    (h : WasmWP env is ⟨locals, globals, mem, boolToU32 (a != b) :: rest⟩ Q) :
    WasmWP env (.i32Ne :: is) ⟨locals, globals, mem, b :: a :: rest⟩ Q :=
  wp_step_normal (fun _ => rfl) h

theorem wp_i32LtS {env is locals globals mem b a rest Q}
    (h : WasmWP env is ⟨locals, globals, mem, boolToU32 (decide (toInt32 a < toInt32 b)) :: rest⟩ Q) :
    WasmWP env (.i32LtS :: is) ⟨locals, globals, mem, b :: a :: rest⟩ Q :=
  wp_step_normal (fun _ => rfl) h

theorem wp_i32LtU {env is locals globals mem b a rest Q}
    (h : WasmWP env is ⟨locals, globals, mem, boolToU32 (a < b) :: rest⟩ Q) :
    WasmWP env (.i32LtU :: is) ⟨locals, globals, mem, b :: a :: rest⟩ Q :=
  wp_step_normal (fun _ => rfl) h

theorem wp_i32GtS {env is locals globals mem b a rest Q}
    (h : WasmWP env is ⟨locals, globals, mem, boolToU32 (decide (toInt32 b < toInt32 a)) :: rest⟩ Q) :
    WasmWP env (.i32GtS :: is) ⟨locals, globals, mem, b :: a :: rest⟩ Q :=
  wp_step_normal (fun _ => rfl) h

theorem wp_i32GtU {env is locals globals mem b a rest Q}
    (h : WasmWP env is ⟨locals, globals, mem, boolToU32 (b < a) :: rest⟩ Q) :
    WasmWP env (.i32GtU :: is) ⟨locals, globals, mem, b :: a :: rest⟩ Q :=
  wp_step_normal (fun _ => rfl) h

theorem wp_i32LeS {env is locals globals mem b a rest Q}
    (h : WasmWP env is ⟨locals, globals, mem, boolToU32 (decide (toInt32 a ≤ toInt32 b)) :: rest⟩ Q) :
    WasmWP env (.i32LeS :: is) ⟨locals, globals, mem, b :: a :: rest⟩ Q :=
  wp_step_normal (fun _ => rfl) h

theorem wp_i32LeU {env is locals globals mem b a rest Q}
    (h : WasmWP env is ⟨locals, globals, mem, boolToU32 (a ≤ b) :: rest⟩ Q) :
    WasmWP env (.i32LeU :: is) ⟨locals, globals, mem, b :: a :: rest⟩ Q :=
  wp_step_normal (fun _ => rfl) h

theorem wp_i32GeS {env is locals globals mem b a rest Q}
    (h : WasmWP env is ⟨locals, globals, mem, boolToU32 (decide (toInt32 b ≤ toInt32 a)) :: rest⟩ Q) :
    WasmWP env (.i32GeS :: is) ⟨locals, globals, mem, b :: a :: rest⟩ Q :=
  wp_step_normal (fun _ => rfl) h

theorem wp_i32GeU {env is locals globals mem b a rest Q}
    (h : WasmWP env is ⟨locals, globals, mem, boolToU32 (b ≤ a) :: rest⟩ Q) :
    WasmWP env (.i32GeU :: is) ⟨locals, globals, mem, b :: a :: rest⟩ Q :=
  wp_step_normal (fun _ => rfl) h

theorem wp_i32Add {env is locals globals mem b a rest Q}
    (h : WasmWP env is ⟨locals, globals, mem, (a + b) :: rest⟩ Q) :
    WasmWP env (.i32Add :: is) ⟨locals, globals, mem, b :: a :: rest⟩ Q :=
  wp_step_normal (fun _ => rfl) h

theorem wp_i32Sub {env is locals globals mem b a rest Q}
    (h : WasmWP env is ⟨locals, globals, mem, (a - b) :: rest⟩ Q) :
    WasmWP env (.i32Sub :: is) ⟨locals, globals, mem, b :: a :: rest⟩ Q :=
  wp_step_normal (fun _ => rfl) h

theorem wp_i32Mul {env is locals globals mem b a rest Q}
    (h : WasmWP env is ⟨locals, globals, mem, (a * b) :: rest⟩ Q) :
    WasmWP env (.i32Mul :: is) ⟨locals, globals, mem, b :: a :: rest⟩ Q :=
  wp_step_normal (fun _ => rfl) h

theorem wp_i32And {env is locals globals mem b a rest Q}
    (h : WasmWP env is ⟨locals, globals, mem, (a &&& b) :: rest⟩ Q) :
    WasmWP env (.i32And :: is) ⟨locals, globals, mem, b :: a :: rest⟩ Q :=
  wp_step_normal (fun _ => rfl) h

theorem wp_i32Or {env is locals globals mem b a rest Q}
    (h : WasmWP env is ⟨locals, globals, mem, (a ||| b) :: rest⟩ Q) :
    WasmWP env (.i32Or :: is) ⟨locals, globals, mem, b :: a :: rest⟩ Q :=
  wp_step_normal (fun _ => rfl) h

theorem wp_i32Xor {env is locals globals mem b a rest Q}
    (h : WasmWP env is ⟨locals, globals, mem, (a ^^^ b) :: rest⟩ Q) :
    WasmWP env (.i32Xor :: is) ⟨locals, globals, mem, b :: a :: rest⟩ Q :=
  wp_step_normal (fun _ => rfl) h

theorem wp_i32Shl {env is locals globals mem} {b a : UInt32} {rest Q}
    (h : WasmWP env is ⟨locals, globals, mem, (a <<< (b &&& 31)) :: rest⟩ Q) :
    WasmWP env (.i32Shl :: is) ⟨locals, globals, mem, b :: a :: rest⟩ Q :=
  wp_step_normal (fun _ => rfl) h

theorem wp_i32ShrS {env is locals globals mem} {b a : UInt32} {rest Q}
    (h : WasmWP env is
      ⟨locals, globals, mem, UInt32.ofBitVec (BitVec.sshiftRight a.toBitVec (b &&& 31).toNat) :: rest⟩ Q) :
    WasmWP env (.i32ShrS :: is) ⟨locals, globals, mem, b :: a :: rest⟩ Q :=
  wp_step_normal (fun _ => rfl) h

theorem wp_i32ShrU {env is locals globals mem} {b a : UInt32} {rest Q}
    (h : WasmWP env is ⟨locals, globals, mem, (a >>> (b &&& 31)) :: rest⟩ Q) :
    WasmWP env (.i32ShrU :: is) ⟨locals, globals, mem, b :: a :: rest⟩ Q :=
  wp_step_normal (fun _ => rfl) h

/-- Pure binary operator semantics for `hoare_binop`. -/
def evalBinop : Instr → Option (UInt32 → UInt32 → UInt32)
  | .i32Add  => some (· + ·)
  | .i32Sub  => some (· - ·)
  | .i32Mul  => some (· * ·)
  | .i32And  => some (· &&& ·)
  | .i32Or   => some (· ||| ·)
  | .i32Xor  => some (· ^^^ ·)
  | .i32Shl  => some (fun a b => a <<< (b &&& 31))
  | .i32ShrU => some (fun a b => a >>> (b &&& 31))
  | .i32ShrS => some (fun a b => UInt32.ofBitVec (BitVec.sshiftRight a.toBitVec (b &&& 31).toNat))
  | .i32Eq   => some (fun a b => boolToU32 (a == b))
  | .i32Ne   => some (fun a b => boolToU32 (a != b))
  | .i32LtU  => some (fun a b => boolToU32 (a < b))
  | .i32LtS  => some (fun a b => boolToU32 (decide (toInt32 a < toInt32 b)))
  | .i32GtU  => some (fun a b => boolToU32 (b < a))
  | .i32GtS  => some (fun a b => boolToU32 (decide (toInt32 b < toInt32 a)))
  | .i32LeU  => some (fun a b => boolToU32 (a ≤ b))
  | .i32LeS  => some (fun a b => boolToU32 (decide (toInt32 a ≤ toInt32 b)))
  | .i32GeU  => some (fun a b => boolToU32 (b ≤ a))
  | .i32GeS  => some (fun a b => boolToU32 (decide (toInt32 b ≤ toInt32 a)))
  | _        => none

/-- Unified Hoare rule for all 19 binary `i32` instructions (`add`, `sub`, `mul`, `and`, `or`,
    `xor`, `shl`, `shr_u`, `shr_s`, `eq`, `ne`, `lt_u`, `lt_s`, `gt_u`, `gt_s`, `le_u`, `le_s`,
    `ge_u`, `ge_s`). -/
theorem hoare_binop {env} {instr : Instr} {op : UInt32 → UInt32 → UInt32}
    (hop : evalBinop instr = some op) (Q : StatePred) :
    WasmTriple env
      (fun st => ∃ b a rest, st.stack = b :: a :: rest ∧ Q { st with stack := op a b :: rest })
      [instr] (NormalPost Q) := by
  intro st h
  rcases st with ⟨l, g, m, stk⟩
  rcases h with ⟨b, a, rest, rfl, hq⟩
  cases instr <;> simp only [evalBinop, Option.some.injEq, reduceCtorEq] at hop <;> subst hop
  · exact wp_i32Eq (wp_nil ⟨rfl, hq⟩)
  · exact wp_i32Ne (wp_nil ⟨rfl, hq⟩)
  · exact wp_i32LtS (wp_nil ⟨rfl, hq⟩)
  · exact wp_i32LtU (wp_nil ⟨rfl, hq⟩)
  · exact wp_i32GtS (wp_nil ⟨rfl, hq⟩)
  · exact wp_i32GtU (wp_nil ⟨rfl, hq⟩)
  · exact wp_i32LeS (wp_nil ⟨rfl, hq⟩)
  · exact wp_i32LeU (wp_nil ⟨rfl, hq⟩)
  · exact wp_i32GeS (wp_nil ⟨rfl, hq⟩)
  · exact wp_i32GeU (wp_nil ⟨rfl, hq⟩)
  · exact wp_i32Add (wp_nil ⟨rfl, hq⟩)
  · exact wp_i32Sub (wp_nil ⟨rfl, hq⟩)
  · exact wp_i32Mul (wp_nil ⟨rfl, hq⟩)
  · exact wp_i32And (wp_nil ⟨rfl, hq⟩)
  · exact wp_i32Or (wp_nil ⟨rfl, hq⟩)
  · exact wp_i32Xor (wp_nil ⟨rfl, hq⟩)
  · exact wp_i32Shl (wp_nil ⟨rfl, hq⟩)
  · exact wp_i32ShrS (wp_nil ⟨rfl, hq⟩)
  · exact wp_i32ShrU (wp_nil ⟨rfl, hq⟩)

theorem hoare_eqz {env} (Q : StatePred) :
    WasmTriple env
      (fun st => ∃ a rest, st.stack = a :: rest ∧ Q { st with stack := boolToU32 (a == 0) :: rest })
      [.i32Eqz] (NormalPost Q) := by
  rintro ⟨l, g, m, stk⟩ ⟨a, rest, rfl, hq⟩
  exact wp_i32Eqz (wp_nil ⟨rfl, hq⟩)

-- =============================================================================
-- 6. Memory Load / Store / Copy WP & Hoare Rules
-- =============================================================================

theorem wp_i32Load {env align off is locals globals mem base rest Q ea}
    (heff : effectiveAddr base off = some ea)
    (hbounds : ea.toNat + 4 ≤ mem.sizeBytes)
    (h : WasmWP env is ⟨locals, globals, mem, mem.read32 ea :: rest⟩ Q) :
    WasmWP env (.i32Load align off :: is) ⟨locals, globals, mem, base :: rest⟩ Q := by
  apply wp_step_normal _ h
  intro f
  simp only [byteEvalInstr, heff, ByteMem.load32_eq_some_read32 hbounds]

theorem wp_i32Load0 {env align is locals globals mem base rest Q}
    (hbounds : base.toNat + 4 ≤ mem.sizeBytes)
    (h : WasmWP env is ⟨locals, globals, mem, mem.read32 base :: rest⟩ Q) :
    WasmWP env (.i32Load align 0 :: is) ⟨locals, globals, mem, base :: rest⟩ Q :=
  wp_i32Load (effectiveAddr_zero base) hbounds h

theorem hoare_load32 {env} (align : Nat) (off : UInt32) (Q : StatePred) :
    WasmTriple env
      (fun st => ∃ base rest ea, st.stack = base :: rest ∧
        effectiveAddr base off = some ea ∧
        ea.toNat + 4 ≤ st.mem.sizeBytes ∧
        Q { st with stack := st.mem.read32 ea :: rest })
      [.i32Load align off] (NormalPost Q) := by
  rintro ⟨l, g, m, stk⟩ ⟨base, rest, ea, rfl, heff, hbounds, hq⟩
  exact wp_i32Load heff hbounds (wp_nil ⟨rfl, hq⟩)

theorem wp_i32Load8U {env align off is locals globals mem base rest Q ea}
    (heff : effectiveAddr base off = some ea)
    (hbounds : ea.toNat + 1 ≤ mem.sizeBytes)
    (h : WasmWP env is ⟨locals, globals, mem, (mem.read8 ea).toUInt32 :: rest⟩ Q) :
    WasmWP env (.i32Load8U align off :: is) ⟨locals, globals, mem, base :: rest⟩ Q := by
  apply wp_step_normal _ h
  intro f
  simp only [byteEvalInstr, heff, ByteMem.load8U_eq_some_read8 hbounds]

theorem hoare_load8_u {env} (align : Nat) (off : UInt32) (Q : StatePred) :
    WasmTriple env
      (fun st => ∃ base rest ea, st.stack = base :: rest ∧
        effectiveAddr base off = some ea ∧
        ea.toNat + 1 ≤ st.mem.sizeBytes ∧
        Q { st with stack := (st.mem.read8 ea).toUInt32 :: rest })
      [.i32Load8U align off] (NormalPost Q) := by
  rintro ⟨l, g, m, stk⟩ ⟨base, rest, ea, rfl, heff, hbounds, hq⟩
  exact wp_i32Load8U heff hbounds (wp_nil ⟨rfl, hq⟩)

theorem wp_i32Store {env align off is locals globals mem val base rest Q ea}
    (heff : effectiveAddr base off = some ea)
    (hbounds : ea.toNat + 4 ≤ mem.sizeBytes)
    (h : ∀ m', mem.store32 ea val = some m' → WasmWP env is ⟨locals, globals, m', rest⟩ Q) :
    WasmWP env (.i32Store align off :: is) ⟨locals, globals, mem, val :: base :: rest⟩ Q := by
  have hst : mem.store32 ea val = some (write32Raw mem ea val) :=
    store32_eq_some_write32Raw hbounds
  apply wp_step_normal _ (h _ hst)
  intro f
  simp only [byteEvalInstr, heff, hst]

theorem wp_i32Store_raw {env align off is locals globals mem val base rest Q ea}
    (heff : effectiveAddr base off = some ea)
    (hbounds : ea.toNat + 4 ≤ mem.sizeBytes)
    (h : WasmWP env is ⟨locals, globals, write32Raw mem ea val, rest⟩ Q) :
    WasmWP env (.i32Store align off :: is) ⟨locals, globals, mem, val :: base :: rest⟩ Q :=
  wp_i32Store heff hbounds (fun m' hm' => by
    rw [store32_eq_some_write32Raw hbounds] at hm'
    cases hm'; exact h)

theorem hoare_store32 {env} (align : Nat) (off : UInt32) (Q : StatePred) :
    WasmTriple env
      (fun st => ∃ val base rest ea, st.stack = val :: base :: rest ∧
        effectiveAddr base off = some ea ∧
        ea.toNat + 4 ≤ st.mem.sizeBytes ∧
        ∀ m', st.mem.store32 ea val = some m' → Q { st with mem := m', stack := rest })
      [.i32Store align off] (NormalPost Q) := by
  rintro ⟨l, g, m, stk⟩ ⟨val, base, rest, ea, rfl, heff, hbounds, hq⟩
  exact wp_i32Store heff hbounds (fun m' hm' => wp_nil ⟨rfl, hq m' hm'⟩)

theorem wp_i32Store8 {env align off is locals globals mem val base rest Q ea}
    (heff : effectiveAddr base off = some ea)
    (hbounds : ea.toNat + 1 ≤ mem.sizeBytes)
    (h : ∀ m', mem.store8 ea val = some m' → WasmWP env is ⟨locals, globals, m', rest⟩ Q) :
    WasmWP env (.i32Store8 align off :: is) ⟨locals, globals, mem, val :: base :: rest⟩ Q := by
  have hst : mem.store8 ea val = some (write8Raw mem ea val) :=
    store8_eq_some_write8Raw hbounds
  apply wp_step_normal _ (h _ hst)
  intro f
  simp only [byteEvalInstr, heff, hst]

theorem wp_i32Store8_raw {env align off is locals globals mem val base rest Q ea}
    (heff : effectiveAddr base off = some ea)
    (hbounds : ea.toNat + 1 ≤ mem.sizeBytes)
    (h : WasmWP env is ⟨locals, globals, write8Raw mem ea val, rest⟩ Q) :
    WasmWP env (.i32Store8 align off :: is) ⟨locals, globals, mem, val :: base :: rest⟩ Q :=
  wp_i32Store8 heff hbounds (fun m' hm' => by
    rw [store8_eq_some_write8Raw hbounds] at hm'
    cases hm'; exact h)

theorem hoare_store8 {env} (align : Nat) (off : UInt32) (Q : StatePred) :
    WasmTriple env
      (fun st => ∃ val base rest ea, st.stack = val :: base :: rest ∧
        effectiveAddr base off = some ea ∧
        ea.toNat + 1 ≤ st.mem.sizeBytes ∧
        ∀ m', st.mem.store8 ea val = some m' → Q { st with mem := m', stack := rest })
      [.i32Store8 align off] (NormalPost Q) := by
  rintro ⟨l, g, m, stk⟩ ⟨val, base, rest, ea, rfl, heff, hbounds, hq⟩
  exact wp_i32Store8 heff hbounds (fun m' hm' => wp_nil ⟨rfl, hq m' hm'⟩)

theorem wp_memoryCopy {env is locals globals mem len src dst rest Q}
    (hdst : dst.toNat + len.toNat ≤ mem.sizeBytes)
    (hsrc : src.toNat + len.toNat ≤ mem.sizeBytes)
    (h : ∀ m', mem.copyBytes dst src len = some m' → WasmWP env is ⟨locals, globals, m', rest⟩ Q) :
    WasmWP env (.memoryCopy :: is) ⟨locals, globals, mem, len :: src :: dst :: rest⟩ Q := by
  have hcp : ∃ m', mem.copyBytes dst src len = some m' := by
    unfold ByteMem.copyBytes; simp only [hdst, hsrc, and_self, decide_true, ↓reduceIte]; exact ⟨_, rfl⟩
  obtain ⟨m', hm'⟩ := hcp
  apply wp_step_normal _ (h m' hm')
  intro f
  simp only [byteEvalInstr, hm']

theorem hoare_memory_copy {env} (Q : StatePred) :
    WasmTriple env
      (fun st => ∃ len src dst rest, st.stack = len :: src :: dst :: rest ∧
        dst.toNat + len.toNat ≤ st.mem.sizeBytes ∧
        src.toNat + len.toNat ≤ st.mem.sizeBytes ∧
        ∀ m', st.mem.copyBytes dst src len = some m' → Q { st with mem := m', stack := rest })
      [.memoryCopy] (NormalPost Q) := by
  rintro ⟨l, g, m, stk⟩ ⟨len, src, dst, rest, rfl, hdst, hsrc, hq⟩
  exact wp_memoryCopy hdst hsrc (fun m' hm' => wp_nil ⟨rfl, hq m' hm'⟩)

theorem wp_memoryFill {env is locals globals mem len val dst rest Q}
    (hdst : dst.toNat + len.toNat ≤ mem.sizeBytes)
    (h : ∀ m', mem.fillBytes dst val len = some m' → WasmWP env is ⟨locals, globals, m', rest⟩ Q) :
    WasmWP env (.memoryFill :: is) ⟨locals, globals, mem, len :: val :: dst :: rest⟩ Q := by
  have hfl : ∃ m', mem.fillBytes dst val len = some m' := by
    unfold ByteMem.fillBytes; simp only [hdst, decide_true, ↓reduceIte]; exact ⟨_, rfl⟩
  obtain ⟨m', hm'⟩ := hfl
  apply wp_step_normal _ (h m' hm')
  intro f
  simp only [byteEvalInstr, hm']

theorem hoare_memory_fill {env} (Q : StatePred) :
    WasmTriple env
      (fun st => ∃ len val dst rest, st.stack = len :: val :: dst :: rest ∧
        dst.toNat + len.toNat ≤ st.mem.sizeBytes ∧
        ∀ m', st.mem.fillBytes dst val len = some m' → Q { st with mem := m', stack := rest })
      [.memoryFill] (NormalPost Q) := by
  rintro ⟨l, g, m, stk⟩ ⟨len, val, dst, rest, rfl, hdst, hq⟩
  exact wp_memoryFill hdst (fun m' hm' => wp_nil ⟨rfl, hq m' hm'⟩)

-- Core `i64` WP & Hoare rules (2-word `(lo, hi)` representation on `ByteState.stack`)

theorem wp_i64Const {env v is locals globals mem stk Q}
    (h : WasmWP env is ⟨locals, globals, mem, u64Lo v :: u64Hi v :: stk⟩ Q) :
    WasmWP env (.i64Const v :: is) ⟨locals, globals, mem, stk⟩ Q :=
  wp_step_normal (fun _ => rfl) h

theorem wp_i64ExtendI32U {env is locals globals mem a rest Q}
    (h : WasmWP env is ⟨locals, globals, mem, a :: (0 : UInt32) :: rest⟩ Q) :
    WasmWP env (.i64ExtendI32U :: is) ⟨locals, globals, mem, a :: rest⟩ Q :=
  wp_step_normal (fun _ => rfl) h

theorem wp_i64Or {env is locals globals mem bLo bHi aLo aHi rest Q}
    (h : WasmWP env is ⟨locals, globals, mem, (aLo ||| bLo) :: (aHi ||| bHi) :: rest⟩ Q) :
    WasmWP env (.i64Or :: is) ⟨locals, globals, mem, bLo :: bHi :: aLo :: aHi :: rest⟩ Q :=
  wp_step_normal (fun _ => rfl) h

theorem wp_i64Shl {env is locals globals mem bLo bHi aLo aHi rest Q}
    (h : WasmWP env is ⟨locals, globals, mem,
      u64Lo (u64OfHalves aLo aHi <<< (u64OfHalves bLo bHi &&& 63)) ::
      u64Hi (u64OfHalves aLo aHi <<< (u64OfHalves bLo bHi &&& 63)) :: rest⟩ Q) :
    WasmWP env (.i64Shl :: is) ⟨locals, globals, mem, bLo :: bHi :: aLo :: aHi :: rest⟩ Q :=
  wp_step_normal (fun _ => rfl) h

theorem wp_i64Eq {env is locals globals mem bLo bHi aLo aHi rest Q}
    (h : WasmWP env is ⟨locals, globals, mem, boolToU32 (aLo == bLo && aHi == bHi) :: rest⟩ Q) :
    WasmWP env (.i64Eq :: is) ⟨locals, globals, mem, bLo :: bHi :: aLo :: aHi :: rest⟩ Q :=
  wp_step_normal (fun _ => rfl) h

theorem wp_i64Ne {env is locals globals mem bLo bHi aLo aHi rest Q}
    (h : WasmWP env is ⟨locals, globals, mem, boolToU32 (aLo != bLo || aHi != bHi) :: rest⟩ Q) :
    WasmWP env (.i64Ne :: is) ⟨locals, globals, mem, bLo :: bHi :: aLo :: aHi :: rest⟩ Q :=
  wp_step_normal (fun _ => rfl) h

theorem wp_i64Load {env align off is locals globals mem base rest ea Q}
    (heff : effectiveAddr base off = some ea)
    (hbounds : ea.toNat + 8 ≤ mem.sizeBytes)
    (h : WasmWP env is ⟨locals, globals, mem, u64Lo (mem.read64 ea) :: u64Hi (mem.read64 ea) :: rest⟩ Q) :
    WasmWP env (.i64Load align off :: is) ⟨locals, globals, mem, base :: rest⟩ Q := by
  apply wp_step_normal _ h
  intro f
  simp only [byteEvalInstr, heff, ByteMem.load64_eq_some_read64 hbounds]

theorem wp_i64Store {env align off is locals globals mem lo hi base rest ea Q}
    (heff : effectiveAddr base off = some ea)
    (hbounds : ea.toNat + 8 ≤ mem.sizeBytes)
    (h : ∀ m', mem.store64 ea (u64OfHalves lo hi) = some m' → WasmWP env is ⟨locals, globals, m', rest⟩ Q) :
    WasmWP env (.i64Store align off :: is) ⟨locals, globals, mem, lo :: hi :: base :: rest⟩ Q := by
  have hst : ∃ m', mem.store64 ea (u64OfHalves lo hi) = some m' := by
    unfold ByteMem.store64 ByteMem.inBounds64; simp only [hbounds, decide_true, ↓reduceIte]; exact ⟨_, rfl⟩
  obtain ⟨m', hm'⟩ := hst
  apply wp_step_normal _ (h m' hm')
  intro f
  simp only [byteEvalInstr, heff, hm']

theorem hoare_i64_const {env} (v : UInt64) (Q : StatePred) :
    WasmTriple env (fun st => Q { st with stack := u64Lo v :: u64Hi v :: st.stack })
      [.i64Const v] (NormalPost Q) :=
  fun ⟨_, _, _, _⟩ hq => wp_i64Const (wp_nil ⟨rfl, hq⟩)

theorem hoare_i64_load {env} (align : Nat) (off : UInt32) (Q : StatePred) :
    WasmTriple env
      (fun st => ∃ base rest ea, st.stack = base :: rest ∧
        effectiveAddr base off = some ea ∧
        ea.toNat + 8 ≤ st.mem.sizeBytes ∧
        Q { st with stack := u64Lo (st.mem.read64 ea) :: u64Hi (st.mem.read64 ea) :: rest })
      [.i64Load align off] (NormalPost Q) := by
  rintro ⟨l, g, m, stk⟩ ⟨base, rest, ea, rfl, heff, hbounds, hq⟩
  exact wp_i64Load heff hbounds (wp_nil ⟨rfl, hq⟩)

theorem hoare_i64_store {env} (align : Nat) (off : UInt32) (Q : StatePred) :
    WasmTriple env
      (fun st => ∃ lo hi base rest ea, st.stack = lo :: hi :: base :: rest ∧
        effectiveAddr base off = some ea ∧
        ea.toNat + 8 ≤ st.mem.sizeBytes ∧
        ∀ m', st.mem.store64 ea (u64OfHalves lo hi) = some m' → Q { st with mem := m', stack := rest })
      [.i64Store align off] (NormalPost Q) := by
  rintro ⟨l, g, m, stk⟩ ⟨lo, hi, base, rest, ea, rfl, heff, hbounds, hq⟩
  exact wp_i64Store heff hbounds (fun m' hm' => wp_nil ⟨rfl, hq m' hm'⟩)

-- =============================================================================
-- 7. Control Flow WP & Hoare Rules (`ret`, `br`, `br_if`, `if`, `block`, `loop`)
-- =============================================================================

theorem wp_ret {env is st Q} (h : Q .ret st) : WasmWP env (.ret :: is) st Q :=
  ⟨2, fun fuel hf => by
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 2 := ⟨fuel - 2, by omega⟩
    exact ⟨.ret, st, rfl, h⟩⟩

theorem hoare_return {env} {P : StatePred} {is : List Instr} {Q : CtrlPred}
    (h : ∀ st, P st → Q .ret st) :
    WasmTriple env P (.ret :: is) Q :=
  fun st hp => wp_ret (h st hp)

theorem wp_br {env d is st Q} (h : Q (.br d) st) : WasmWP env (.br d :: is) st Q :=
  ⟨2, fun fuel hf => by
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 2 := ⟨fuel - 2, by omega⟩
    exact ⟨.br d, st, rfl, h⟩⟩

theorem hoare_br {env} (d : Nat) {P : StatePred} {is : List Instr} {Q : CtrlPred}
    (h : ∀ st, P st → Q (.br d) st) :
    WasmTriple env P (.br d :: is) Q :=
  fun st hp => wp_br (h st hp)

theorem wp_brIf {env d is locals globals mem cond rest Q}
    (ht : (cond != 0) = true → Q (.br d) ⟨locals, globals, mem, rest⟩)
    (hf : (cond != 0) = false → WasmWP env is ⟨locals, globals, mem, rest⟩ Q) :
    WasmWP env (.brIf d :: is) ⟨locals, globals, mem, cond :: rest⟩ Q := by
  by_cases hc : (cond != 0) = true
  · refine ⟨2, fun fuel hfuel => ?_⟩
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 2 := ⟨fuel - 2, by omega⟩
    exact ⟨.br d, ⟨locals, globals, mem, rest⟩, by simp only [byteEvalInstrs, byteEvalInstr, hc, ↓reduceIte], ht hc⟩
  · have hcf : (cond != 0) = false := Bool.eq_false_iff.mpr hc
    apply wp_step_normal _ (hf hcf)
    intro f
    simp only [byteEvalInstr, hcf, Bool.false_eq_true, ↓reduceIte]

theorem hoare_br_if {env} (d : Nat) {P : StatePred} {is : List Instr} {Q : CtrlPred}
    (ht : ∀ l g m c rest, P ⟨l, g, m, c :: rest⟩ → (c != 0) = true → Q (.br d) ⟨l, g, m, rest⟩)
    (hf : WasmTriple env
      (fun st => ∃ c, (c != 0) = false ∧ P { st with stack := c :: st.stack }) is Q) :
    WasmTriple env
      (fun st => (∃ c rest, st.stack = c :: rest) ∧ P st)
      (.brIf d :: is) Q := by
  rintro ⟨l, g, m, stk⟩ ⟨⟨c, rest, rfl⟩, hp⟩
  exact wp_brIf (ht l g m c rest hp) (fun hcf => hf ⟨l, g, m, rest⟩ ⟨c, hcf, hp⟩)

theorem wp_block {env bt body is st Q}
    (h : WasmWP env body st (fun c st1 =>
      match c with
      | .normal => WasmWP env is st1 Q
      | .br 0 => WasmWP env is st1 Q
      | .br (d + 1) => Q (.br d) st1
      | .ret => Q .ret st1)) :
    WasmWP env (.block bt body :: is) st Q := by
  obtain ⟨Fb, hFb⟩ := h
  obtain ⟨cb, st1, hevb, hqb⟩ := hFb Fb (Nat.le_refl Fb)
  cases cb with
  | normal =>
    obtain ⟨Fi, hFi⟩ := hqb
    refine ⟨max Fb Fi + 2, fun fuel hfuel => ?_⟩
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 2 := ⟨fuel - 2, by omega⟩
    obtain ⟨c2, st2, hev2, hq2⟩ := hFi (f + 1) (by omega)
    refine ⟨c2, st2, ?_, hq2⟩
    simp only [byteEvalInstrs, byteEvalInstr, byteEvalInstrs_mono (f' := f) hevb (by omega)]
    exact hev2
  | ret =>
    refine ⟨Fb + 2, fun fuel hfuel => ?_⟩
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 2 := ⟨fuel - 2, by omega⟩
    refine ⟨.ret, st1, ?_, hqb⟩
    simp only [byteEvalInstrs, byteEvalInstr, byteEvalInstrs_mono (f' := f) hevb (by omega)]
  | br d =>
    cases d with
    | zero =>
      obtain ⟨Fi, hFi⟩ := hqb
      refine ⟨max Fb Fi + 2, fun fuel hfuel => ?_⟩
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 2 := ⟨fuel - 2, by omega⟩
      obtain ⟨c2, st2, hev2, hq2⟩ := hFi (f + 1) (by omega)
      refine ⟨c2, st2, ?_, hq2⟩
      simp only [byteEvalInstrs, byteEvalInstr, byteEvalInstrs_mono (f' := f) hevb (by omega)]
      exact hev2
    | succ d =>
      refine ⟨Fb + 2, fun fuel hfuel => ?_⟩
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 2 := ⟨fuel - 2, by omega⟩
      refine ⟨.br d, st1, ?_, hqb⟩
      simp only [byteEvalInstrs, byteEvalInstr, byteEvalInstrs_mono (f' := f) hevb (by omega)]

theorem hoare_block {env} (bt : BlockType) {P : StatePred} {body : List Instr} {Q : CtrlPred}
    (hbody : WasmTriple env P body (fun c st' =>
      match c with
      | .normal => Q .normal st'
      | .br 0 => Q .normal st'
      | .br (d + 1) => Q (.br d) st'
      | .ret => Q .ret st')) :
    WasmTriple env P [.block bt body] Q := by
  intro st hp
  apply wp_block
  apply wp_conseq (hbody st hp)
  intro c st1 hq
  cases c with
  | normal => exact wp_nil hq
  | ret => exact hq
  | br d =>
    cases d with
    | zero => exact wp_nil hq
    | succ _ => exact hq

theorem wp_ifElse {env bt tb eb is locals globals mem} {cond : UInt32} {rest Q}
    (ht : (cond != 0) = true →
      WasmWP env tb ⟨locals, globals, mem, rest⟩ (fun c st1 =>
        match c with
        | .normal => WasmWP env is st1 Q
        | .br 0 => WasmWP env is st1 Q
        | .br (d + 1) => Q (.br d) st1
        | .ret => Q .ret st1))
    (hf : (cond != 0) = false →
      WasmWP env eb ⟨locals, globals, mem, rest⟩ (fun c st1 =>
        match c with
        | .normal => WasmWP env is st1 Q
        | .br 0 => WasmWP env is st1 Q
        | .br (d + 1) => Q (.br d) st1
        | .ret => Q .ret st1)) :
    WasmWP env (.ifElse bt tb eb :: is) ⟨locals, globals, mem, cond :: rest⟩ Q := by
  have hbranch :
      WasmWP env (if cond != 0 then tb else eb) ⟨locals, globals, mem, rest⟩ (fun c st1 =>
        match c with
        | .normal => WasmWP env is st1 Q
        | .br 0 => WasmWP env is st1 Q
        | .br (d + 1) => Q (.br d) st1
        | .ret => Q .ret st1) := by
    by_cases hc : (cond != 0) = true
    · simp only [hc, ↓reduceIte]; exact ht hc
    · have hcf : (cond != 0) = false := Bool.eq_false_iff.mpr hc
      simp only [hcf, Bool.false_eq_true, ↓reduceIte]; exact hf hcf
  obtain ⟨Fb, hFb⟩ := hbranch
  obtain ⟨cb, st1, hevb, hqb⟩ := hFb Fb (Nat.le_refl Fb)
  cases cb with
  | normal =>
    obtain ⟨Fi, hFi⟩ := hqb
    refine ⟨max Fb Fi + 2, fun fuel hfuel => ?_⟩
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 2 := ⟨fuel - 2, by omega⟩
    obtain ⟨c2, st2, hev2, hq2⟩ := hFi (f + 1) (by omega)
    refine ⟨c2, st2, ?_, hq2⟩
    simp only [byteEvalInstrs, byteEvalInstr, byteEvalInstrs_mono (f' := f) hevb (by omega)]
    exact hev2
  | ret =>
    refine ⟨Fb + 2, fun fuel hfuel => ?_⟩
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 2 := ⟨fuel - 2, by omega⟩
    refine ⟨.ret, st1, ?_, hqb⟩
    simp only [byteEvalInstrs, byteEvalInstr, byteEvalInstrs_mono (f' := f) hevb (by omega)]
  | br d =>
    cases d with
    | zero =>
      obtain ⟨Fi, hFi⟩ := hqb
      refine ⟨max Fb Fi + 2, fun fuel hfuel => ?_⟩
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 2 := ⟨fuel - 2, by omega⟩
      obtain ⟨c2, st2, hev2, hq2⟩ := hFi (f + 1) (by omega)
      refine ⟨c2, st2, ?_, hq2⟩
      simp only [byteEvalInstrs, byteEvalInstr, byteEvalInstrs_mono (f' := f) hevb (by omega)]
      exact hev2
    | succ d =>
      refine ⟨Fb + 2, fun fuel hfuel => ?_⟩
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 2 := ⟨fuel - 2, by omega⟩
      refine ⟨.br d, st1, ?_, hqb⟩
      simp only [byteEvalInstrs, byteEvalInstr, byteEvalInstrs_mono (f' := f) hevb (by omega)]

theorem hoare_if {env} (bt : BlockType) {P : StatePred} {tb eb : List Instr} {Q : CtrlPred}
    (ht : WasmTriple env
      (fun st => ∃ c, (c != 0) = true ∧ P { st with stack := c :: st.stack }) tb
      (fun c st' =>
        match c with
        | .normal | .br 0 => Q .normal st'
        | .br (d + 1) => Q (.br d) st'
        | .ret => Q .ret st'))
    (hf : WasmTriple env
      (fun st => ∃ c, (c != 0) = false ∧ P { st with stack := c :: st.stack }) eb
      (fun c st' =>
        match c with
        | .normal | .br 0 => Q .normal st'
        | .br (d + 1) => Q (.br d) st'
        | .ret => Q .ret st')) :
    WasmTriple env
      (fun st => (∃ c rest, st.stack = c :: rest) ∧ P st)
      [.ifElse bt tb eb] Q := by
  rintro ⟨l, g, m, stk⟩ ⟨⟨c, rest, rfl⟩, hp⟩
  apply wp_ifElse
  · intro hct
    apply wp_conseq (ht ⟨l, g, m, rest⟩ ⟨c, hct, hp⟩)
    intro cb st1 hq
    cases cb with
    | normal => exact wp_nil hq
    | ret => exact hq
    | br d => cases d with | zero => exact wp_nil hq | succ _ => exact hq
  · intro hcf
    apply wp_conseq (hf ⟨l, g, m, rest⟩ ⟨c, hcf, hp⟩)
    intro cb st1 hq
    cases cb with
    | normal => exact wp_nil hq
    | ret => exact hq
    | br d => cases d with | zero => exact wp_nil hq | succ _ => exact hq

/-- Auxiliary strong-induction lemma for `loop` instruction evaluation. -/
private theorem loop_instr_wp_aux
    (env : ModuleEnv) (bt : BlockType) (body : List Instr)
    (Inv : StatePred) (Q : CtrlPred) (measure : ByteState → Nat)
    (hbody : ∀ k, WasmTriple env (fun st => Inv st ∧ measure st = k) body
      (fun c st' =>
        match c with
        | .normal => Q .normal st'
        | .br 0 => Inv st' ∧ measure st' < k
        | .br (d + 1) => Q (.br d) st'
        | .ret => Q .ret st')) :
    ∀ k st, Inv st → measure st ≤ k →
      ∃ F, ∀ fuel, F ≤ fuel →
        ∃ ctrl st', byteEvalInstr env fuel (.loop bt body) st = .ok ctrl st' ∧ Q ctrl st' := by
  intro k
  induction k with
  | zero =>
    intro st hinv hle
    have hm0 : measure st = 0 := by omega
    obtain ⟨Fb, hFb⟩ := hbody 0 st ⟨hinv, hm0⟩
    obtain ⟨cb, st1, hevb, hqb⟩ := hFb Fb (Nat.le_refl Fb)
    cases cb with
    | normal =>
      refine ⟨Fb + 1, fun fuel hfuel => ?_⟩
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      exact ⟨.normal, st1, by simp only [byteEvalInstr, byteEvalInstrs_mono (f' := f) hevb (by omega)], hqb⟩
    | ret =>
      refine ⟨Fb + 1, fun fuel hfuel => ?_⟩
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      exact ⟨.ret, st1, by simp only [byteEvalInstr, byteEvalInstrs_mono (f' := f) hevb (by omega)], hqb⟩
    | br d =>
      cases d with
      | zero => omega
      | succ d =>
        refine ⟨Fb + 1, fun fuel hfuel => ?_⟩
        obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
        exact ⟨.br d, st1, by simp only [byteEvalInstr, byteEvalInstrs_mono (f' := f) hevb (by omega)], hqb⟩
  | succ k ih =>
    intro st hinv hle
    obtain ⟨Fb, hFb⟩ := hbody (measure st) st ⟨hinv, rfl⟩
    obtain ⟨cb, st1, hevb, hqb⟩ := hFb Fb (Nat.le_refl Fb)
    cases cb with
    | normal =>
      refine ⟨Fb + 1, fun fuel hfuel => ?_⟩
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      exact ⟨.normal, st1, by simp only [byteEvalInstr, byteEvalInstrs_mono (f' := f) hevb (by omega)], hqb⟩
    | ret =>
      refine ⟨Fb + 1, fun fuel hfuel => ?_⟩
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      exact ⟨.ret, st1, by simp only [byteEvalInstr, byteEvalInstrs_mono (f' := f) hevb (by omega)], hqb⟩
    | br d =>
      cases d with
      | zero =>
        obtain ⟨hinv1, hlt1⟩ := hqb
        obtain ⟨Fr, hFr⟩ := ih st1 hinv1 (by omega)
        refine ⟨max Fb Fr + 1, fun fuel hfuel => ?_⟩
        obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
        obtain ⟨cf, stf, hevf, hqf⟩ := hFr f (by omega)
        refine ⟨cf, stf, ?_, hqf⟩
        simp only [byteEvalInstr, byteEvalInstrs_mono (f' := f) hevb (by omega)]
        exact hevf
      | succ d =>
        refine ⟨Fb + 1, fun fuel hfuel => ?_⟩
        obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
        exact ⟨.br d, st1, by simp only [byteEvalInstr, byteEvalInstrs_mono (f' := f) hevb (by omega)], hqb⟩

/-- Hoare loop rule with invariant `Inv` and decreasing measure `measure : ByteState → Nat`.
    Supports nested loops and recursive callees with zero uniform fuel bounds. -/
theorem hoare_loop
    (env : ModuleEnv) (bt : BlockType) (body : List Instr)
    (Inv : StatePred) (Q : CtrlPred) (measure : ByteState → Nat)
    (hbody : ∀ k, WasmTriple env (fun st => Inv st ∧ measure st = k) body
      (fun c st' =>
        match c with
        | .normal => Q .normal st'
        | .br 0 => Inv st' ∧ measure st' < k
        | .br (d + 1) => Q (.br d) st'
        | .ret => Q .ret st')) :
    WasmTriple env Inv [.loop bt body] Q := by
  intro st hinv
  obtain ⟨F, hF⟩ := loop_instr_wp_aux env bt body Inv Q measure hbody (measure st) st hinv (Nat.le_refl _)
  refine ⟨F + 1, fun fuel hfuel => ?_⟩
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
  obtain ⟨cl, st1, hevl, hql⟩ := hF f (by omega)
  cases cl with
  | normal =>
    cases f with
    | zero => cases hevl
    | succ f' =>
      refine ⟨.normal, st1, ?_, hql⟩
      simp only [byteEvalInstrs, hevl]
  | br d =>
    refine ⟨.br d, st1, ?_, hql⟩
    simp only [byteEvalInstrs, hevl]
  | ret =>
    refine ⟨.ret, st1, ?_, hql⟩
    simp only [byteEvalInstrs, hevl]

/-- WP loop rule for a `loop` followed by continuation `is`. -/
theorem wp_loop
    {env bt body is st Q}
    (Inv : StatePred) (measure : ByteState → Nat)
    (hinit : Inv st)
    (hbody : ∀ k, WasmTriple env (fun s => Inv s ∧ measure s = k) body
      (fun c s' =>
        match c with
        | .normal => WasmWP env is s' Q
        | .br 0 => Inv s' ∧ measure s' < k
        | .br (d + 1) => Q (.br d) s'
        | .ret => Q .ret s')) :
    WasmWP env (.loop bt body :: is) st Q := by
  have h1 : WasmWP env [.loop bt body] st (fun c s' =>
      match c with
      | .normal => WasmWP env is s' Q
      | .br d => Q (.br d) s'
      | .ret => Q .ret s') :=
    hoare_loop env bt body Inv
      (fun c s' => match c with | .normal => WasmWP env is s' Q | .br d => Q (.br d) s' | .ret => Q .ret s')
      measure hbody st hinit
  exact wp_seq (is1 := [.loop bt body]) (is2 := is) h1

-- =============================================================================
-- 8. Function Call WP & Hoare Rules (`call`)
-- =============================================================================

/-- WP rule for `Instr.call funcIdx`: plug in any proved callee `WasmWP` / `WasmTriple`! -/
theorem wp_call
    {env funcIdx is locals globals mem stack Q spec body}
    {args callerStack : List UInt32}
    {Qcallee : StatePred}
    (henv : env funcIdx = some spec)
    (hdec : Decode.decodeBody spec.rawBytes = some body)
    (hpop : popArgs spec.numParams stack = some (args, callerStack))
    (hcallee : WasmWP env body.instrs
      { locals := initLocals args, globals := globals, mem := mem, stack := [] }
      (FuncPost Qcallee))
    (hcont : ∀ resSt, Qcallee resSt →
      ∃ retVals, takeResults spec.numResults resSt.stack = some retVals ∧
        WasmWP env is
          { locals := locals, globals := resSt.globals, mem := resSt.mem, stack := retVals ++ callerStack }
          Q) :
    WasmWP env (.call funcIdx :: is) ⟨locals, globals, mem, stack⟩ Q := by
  obtain ⟨Fc, hFc⟩ := hcallee
  obtain ⟨cc, resSt, hevc, hcc, hQc⟩ := hFc Fc (Nat.le_refl Fc)
  obtain ⟨retVals, htake, hwpCont⟩ := hcont resSt hQc
  obtain ⟨Fi, hFi⟩ := hwpCont
  refine ⟨max Fc Fi + 2, fun fuel hfuel => ?_⟩
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 2 := ⟨fuel - 2, by omega⟩
  obtain ⟨cf, stf, hevf, hqf⟩ := hFi (f + 1) (by omega)
  refine ⟨cf, stf, ?_, hqf⟩
  simp only [byteEvalInstrs, byteEvalInstr, henv, hdec, hpop]
  rw [byteEvalInstrs_mono (f' := f) hevc (by omega)]
  rcases hcc with rfl | rfl <;> simp only [htake] <;> exact hevf

/-- Compositional Hoare rule for `Instr.call funcIdx` given a callee `WasmTriple`. -/
theorem hoare_call
    {env} {funcIdx : Nat} {spec : FuncSpec} {body : FuncBody}
    {Pcallee Qcallee : StatePred} {Q : StatePred}
    (henv : env funcIdx = some spec)
    (hdec : Decode.decodeBody spec.rawBytes = some body)
    (hcallee : WasmTriple env Pcallee body.instrs (FuncPost Qcallee)) :
    WasmTriple env
      (fun st => ∃ args callerStack,
        popArgs spec.numParams st.stack = some (args, callerStack) ∧
        Pcallee { locals := initLocals args, globals := st.globals, mem := st.mem, stack := [] } ∧
        ∀ resSt, Qcallee resSt →
          ∃ retVals, takeResults spec.numResults resSt.stack = some retVals ∧
            Q { locals := st.locals, globals := resSt.globals, mem := resSt.mem,
                stack := retVals ++ callerStack })
      [.call funcIdx] (NormalPost Q) := by
  rintro ⟨l, g, m, stk⟩ ⟨args, callerStack, hpop, hP, hQ⟩
  exact wp_call henv hdec hpop (hcallee _ hP)
    (fun resSt hQc =>
      let ⟨retVals, htake, hq⟩ := hQ resSt hQc
      ⟨retVals, htake, wp_nil ⟨rfl, hq⟩⟩)

-- =============================================================================
-- 9. Region Frame Rule (`hoare_frame`)
-- =============================================================================

/-- A byte-address region (predicate on byte addresses as `Nat`). -/
abbrev ByteRegion := Nat → Prop

/-- A set of Wasm global variable indices. -/
abbrev GlobalSet := Nat → Prop

/-- Disjointness of two regions / sets. -/
def Disjoint {α : Type} (A B : α → Prop) : Prop :=
  ∀ x, A x → ¬ B x

/-- State transition `(st, st')` preserves `mem.sizeBytes`, modifies only bytes in `W`,
    and modifies only globals in `G`. -/
def Modifies (W : ByteRegion) (G : GlobalSet) (st st' : ByteState) : Prop :=
  st'.mem.sizeBytes = st.mem.sizeBytes ∧
  (∀ a : UInt32, ¬ W a.toNat → st'.mem.read8 a = st.mem.read8 a) ∧
  (∀ g : Nat, ¬ G g → st'.globals g = st.globals g)

/-- Predicate `R` depends ONLY on `mem.sizeBytes`, bytes in `RBytes`, and globals in `RGlobals`. -/
def DependsOnly (RBytes : ByteRegion) (RGlobals : GlobalSet) (R : StatePred) : Prop :=
  ∀ st1 st2 : ByteState,
    st1.mem.sizeBytes = st2.mem.sizeBytes →
    (∀ a : UInt32, RBytes a.toNat → st1.mem.read8 a = st2.mem.read8 a) →
    (∀ g : Nat, RGlobals g → st1.globals g = st2.globals g) →
    R st1 → R st2

theorem Modifies.refl (W : ByteRegion) (G : GlobalSet) (st : ByteState) :
    Modifies W G st st :=
  ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem Modifies.trans {W : ByteRegion} {G : GlobalSet} {s1 s2 s3 : ByteState}
    (h12 : Modifies W G s1 s2) (h23 : Modifies W G s2 s3) :
    Modifies W G s1 s3 :=
  ⟨h23.1.trans h12.1,
   fun a ha => (h23.2.1 a ha).trans (h12.2.1 a ha),
   fun g hg => (h23.2.2 g hg).trans (h12.2.2 g hg)⟩

theorem Modifies.weaken {W1 W2 : ByteRegion} {G1 G2 : GlobalSet} {s1 s2 : ByteState}
    (hW : ∀ a, W1 a → W2 a) (hG : ∀ g, G1 g → G2 g) (h : Modifies W1 G1 s1 s2) :
    Modifies W2 G2 s1 s2 :=
  ⟨h.1, fun a ha => h.2.1 a (fun h1 => ha (hW a.toNat h1)),
        fun g hg => h.2.2 g (fun h1 => hg (hG g h1))⟩

theorem Modifies.localOnly {W : ByteRegion} {G : GlobalSet}
    {l1 l2 : Nat → UInt32} {g : Nat → UInt32} {m : ByteMem} {stk1 stk2 : List UInt32} :
    Modifies W G ⟨l1, g, m, stk1⟩ ⟨l2, g, m, stk2⟩ :=
  ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem Modifies.globalSet {W : ByteRegion} {G : GlobalSet}
    {l1 l2 : Nat → UInt32} {g : Nat → UInt32} {m : ByteMem} {stk1 stk2 : List UInt32}
    {idx : Nat} {v : UInt32} (hG : G idx) :
    Modifies W G ⟨l1, g, m, stk1⟩ ⟨l2, setAt g idx v, m, stk2⟩ := by
  refine ⟨rfl, fun _ _ => rfl, fun i hi => ?_⟩
  have hne : i ≠ idx := fun h => hi (h ▸ hG)
  simp only [setAt, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]

theorem Modifies.store32 {W : ByteRegion} {G : GlobalSet}
    {l1 l2 : Nat → UInt32} {g : Nat → UInt32} {m m' : ByteMem} {stk1 stk2 : List UInt32}
    {ea val : UInt32}
    (hst : m.store32 ea val = some m')
    (hnoWrap : ea.toNat + 4 ≤ 2 ^ 32)
    (hW : ∀ k, k < 4 → W (ea.toNat + k)) :
    Modifies W G ⟨l1, g, m, stk1⟩ ⟨l2, g, m', stk2⟩ := by
  refine ⟨ByteMem.store32_sizeBytes hst, fun a ha => ?_, fun _ _ => rfl⟩
  apply ByteMem.read8_store32_disjoint hst hnoWrap
  by_cases hlt : a.toNat < ea.toNat
  · exact Or.inl hlt
  · by_cases hge : ea.toNat + 4 ≤ a.toNat
    · exact Or.inr hge
    · exfalso
      have hk : a.toNat - ea.toNat < 4 := by omega
      have heq : ea.toNat + (a.toNat - ea.toNat) = a.toNat := by omega
      have hw := hW (a.toNat - ea.toNat) hk
      rw [heq] at hw
      exact ha hw

theorem Modifies.store8 {W : ByteRegion} {G : GlobalSet}
    {l1 l2 : Nat → UInt32} {g : Nat → UInt32} {m m' : ByteMem} {stk1 stk2 : List UInt32}
    {ea val : UInt32}
    (hst : m.store8 ea val = some m')
    (hW : W ea.toNat) :
    Modifies W G ⟨l1, g, m, stk1⟩ ⟨l2, g, m', stk2⟩ := by
  refine ⟨ByteMem.store8_sizeBytes hst, fun a ha => ?_, fun _ _ => rfl⟩
  apply ByteMem.read8_store8_disjoint hst
  intro heq; subst heq; exact ha hW

theorem Modifies.copyBytes {W : ByteRegion} {G : GlobalSet}
    {l1 l2 : Nat → UInt32} {g : Nat → UInt32} {m m' : ByteMem} {stk1 stk2 : List UInt32}
    {dst src len : UInt32}
    (hcp : m.copyBytes dst src len = some m')
    (hW : ∀ a, dst.toNat ≤ a → a < dst.toNat + len.toNat → W a) :
    Modifies W G ⟨l1, g, m, stk1⟩ ⟨l2, g, m', stk2⟩ := by
  refine ⟨ByteMem.copyBytes_sizeBytes hcp, fun a ha => ?_, fun _ _ => rfl⟩
  apply ByteMem.read8_copyBytes_disjoint hcp
  by_cases hlt : a.toNat < dst.toNat
  · exact Or.inl hlt
  · by_cases hge : dst.toNat + len.toNat ≤ a.toNat
    · exact Or.inr hge
    · exact False.elim (ha (hW a.toNat (by omega) (by omega)))

theorem Modifies.fillBytes {W : ByteRegion} {G : GlobalSet}
    {l1 l2 : Nat → UInt32} {g : Nat → UInt32} {m m' : ByteMem} {stk1 stk2 : List UInt32}
    {dst val len : UInt32}
    (hfl : m.fillBytes dst val len = some m')
    (hW : ∀ a, dst.toNat ≤ a → a < dst.toNat + len.toNat → W a) :
    Modifies W G ⟨l1, g, m, stk1⟩ ⟨l2, g, m', stk2⟩ := by
  refine ⟨ByteMem.fillBytes_sizeBytes hfl, fun a ha => ?_, fun _ _ => rfl⟩
  apply ByteMem.read8_fillBytes_disjoint hfl
  by_cases hlt : a.toNat < dst.toNat
  · exact Or.inl hlt
  · by_cases hge : dst.toNat + len.toNat ≤ a.toNat
    · exact Or.inr hge
    · exact False.elim (ha (hW a.toNat (by omega) (by omega)))

theorem DependsOnly.preserve {RBytes W : ByteRegion} {RGlobals G : GlobalSet} {R : StatePred}
    {st st' : ByteState}
    (hdisjMem : Disjoint RBytes W)
    (hdisjGlob : Disjoint RGlobals G)
    (hdep : DependsOnly RBytes RGlobals R)
    (hmod : Modifies W G st st')
    (hR : R st) :
    R st' :=
  hdep st st' hmod.1.symm
    (fun a ha => (hmod.2.1 a (hdisjMem a.toNat ha)).symm)
    (fun g hg => (hmod.2.2 g (hdisjGlob g hg)).symm)
    hR

theorem DependsOnly.and {RB RG} {R1 R2 : StatePred}
    (h1 : DependsOnly RB RG R1) (h2 : DependsOnly RB RG R2) :
    DependsOnly RB RG (fun st => R1 st ∧ R2 st) :=
  fun s1 s2 hs hm hg ⟨hr1, hr2⟩ => ⟨h1 s1 s2 hs hm hg hr1, h2 s1 s2 hs hm hg hr2⟩

theorem DependsOnly.forall {α : Sort u} {RB RG} {R : α → StatePred}
    (h : ∀ x, DependsOnly RB RG (R x)) :
    DependsOnly RB RG (fun st => ∀ x, R x st) :=
  fun s1 s2 hs hm hg hr x => h x s1 s2 hs hm hg (hr x)

theorem DependsOnly.weaken {RB1 RB2 : ByteRegion} {RG1 RG2 : GlobalSet} {R : StatePred}
    (hB : ∀ a, RB1 a → RB2 a) (hG : ∀ g, RG1 g → RG2 g)
    (h : DependsOnly RB1 RG1 R) :
    DependsOnly RB2 RG2 R :=
  fun s1 s2 hs hm hg hr => h s1 s2 hs (fun a ha => hm a (hB a.toNat ha)) (fun g hg' => hg g (hG g hg')) hr

theorem DependsOnly.read8 (addr : UInt32) (P : UInt8 → Prop) :
    DependsOnly (fun a => a = addr.toNat) (fun _ => False) (fun st => P (st.mem.read8 addr)) := by
  intro s1 s2 _ hm _ h
  rw [← hm addr rfl]; exact h

theorem DependsOnly.read32 (addr : UInt32) (hnoWrap : addr.toNat + 4 ≤ 2 ^ 32) (P : UInt32 → Prop) :
    DependsOnly (fun a => addr.toNat ≤ a ∧ a < addr.toNat + 4) (fun _ => False)
      (fun st => P (st.mem.read32 addr)) := by
  intro s1 s2 _ hm _ h
  have h1 : (addr + 1).toNat = addr.toNat + 1 := u32_add_ofNat_toNat (k := 1) (by omega)
  have h2 : (addr + 2).toNat = addr.toNat + 2 := u32_add_ofNat_toNat (k := 2) (by omega)
  have h3 : (addr + 3).toNat = addr.toNat + 3 := u32_add_ofNat_toNat (k := 3) (by omega)
  have heq : s2.mem.read32 addr = s1.mem.read32 addr :=
    ByteMem.read32_eq_of_read8_eq
      (hm addr (by omega)).symm
      (hm (addr + 1) (by omega)).symm
      (hm (addr + 2) (by omega)).symm
      (hm (addr + 3) (by omega)).symm
  rw [heq]; exact h

theorem DependsOnly.global (idx : Nat) (P : UInt32 → Prop) :
    DependsOnly (fun _ => False) (fun g => g = idx) (fun st => P (st.globals idx)) := by
  intro s1 s2 _ _ hg h
  rw [← hg idx rfl]; exact h

theorem DependsOnly.sizeBytes (P : Nat → Prop) :
    DependsOnly (fun _ => False) (fun _ => False) (fun st => P st.mem.sizeBytes) := by
  intro s1 s2 hs _ _ h
  rw [← hs]; exact h

/--
  **Region Frame Rule (`hoare_frame`)**:
  If `instrs` satisfies a Hoare triple establishing `Q` AND only modifying bytes in `W`
  and globals in `G`, then ANY frame invariant `R` depending only on a disjoint byte
  region `RBytes` and disjoint global set `RGlobals` is preserved automatically!
-/
theorem hoare_frame
    {env : ModuleEnv} {P : StatePred} {instrs : List Instr} {Q : CtrlPred}
    {W RBytes : ByteRegion} {G RGlobals : GlobalSet} {R : StatePred}
    (hdisjMem : Disjoint RBytes W)
    (hdisjGlob : Disjoint RGlobals G)
    (hdep : DependsOnly RBytes RGlobals R)
    (htriple : ∀ st0, WasmTriple env (fun st => st = st0 ∧ P st) instrs
      (fun c st' => Q c st' ∧ Modifies W G st0 st')) :
    WasmTriple env (fun st => P st ∧ R st) instrs (fun c st' => Q c st' ∧ R st') := by
  intro st ⟨hP, hR⟩
  apply wp_conseq (htriple st st ⟨rfl, hP⟩)
  intro c st' ⟨hQ, hmod⟩
  exact ⟨hQ, DependsOnly.preserve hdisjMem hdisjGlob hdep hmod hR⟩

/-- Special case of `hoare_frame` for read-only code (`W = ∅`, `G = ∅`):
    preserves ANY memory/global invariant automatically! -/
theorem hoare_frame_readonly
    {env : ModuleEnv} {P : StatePred} {instrs : List Instr} {Q : CtrlPred} {R : StatePred}
    (hdep : DependsOnly (fun _ => True) (fun _ => True) R)
    (htriple : ∀ st0, WasmTriple env (fun st => st = st0 ∧ P st) instrs
      (fun c st' => Q c st' ∧ Modifies (fun _ => False) (fun _ => False) st0 st')) :
    WasmTriple env (fun st => P st ∧ R st) instrs (fun c st' => Q c st' ∧ R st') :=
  hoare_frame (fun _ _ h => h) (fun _ _ h => h) hdep htriple

-- =============================================================================
-- 9b. Reusable `write32Raw` / `write8Raw` / `ByteRegion` Frame Helpers
-- =============================================================================

/-- Contiguous half-open byte range `[lo, hi)`. -/
def ByteRegion.range (lo hi : Nat) : ByteRegion :=
  fun a => lo ≤ a ∧ a < hi

theorem Disjoint.symm {α : Type} {A B : α → Prop} (h : Disjoint A B) : Disjoint B A :=
  fun x hb ha => h x ha hb

theorem Disjoint.empty_left {α : Type} (B : α → Prop) : Disjoint (fun _ => False) B :=
  fun _ h => False.elim h

theorem Disjoint.empty_right {α : Type} (A : α → Prop) : Disjoint A (fun _ => False) :=
  fun _ _ h => False.elim h

theorem Disjoint.range_of_le_left {lo1 hi1 lo2 hi2 : Nat} (h : hi1 ≤ lo2) :
    Disjoint (ByteRegion.range lo1 hi1) (ByteRegion.range lo2 hi2) :=
  fun _ ⟨_, h1⟩ ⟨h2, _⟩ => Nat.not_lt.mpr (Nat.le_trans h h2) h1

theorem Disjoint.range_of_le_right {lo1 hi1 lo2 hi2 : Nat} (h : hi2 ≤ lo1) :
    Disjoint (ByteRegion.range lo1 hi1) (ByteRegion.range lo2 hi2) :=
  fun _ ⟨h1, _⟩ ⟨_, h2⟩ => Nat.not_lt.mpr (Nat.le_trans h h1) h2

theorem write32Raw_read8_disjoint {m : ByteMem} {ea val a : UInt32}
    (hnoWrap : ea.toNat + 4 ≤ 2 ^ 32)
    (hdisj : a.toNat < ea.toNat ∨ ea.toNat + 4 ≤ a.toNat) :
    (write32Raw m ea val).read8 a = m.read8 a := by
  have h1 : (ea + 1).toNat = ea.toNat + 1 := u32_add_ofNat_toNat (k := 1) (by omega)
  have h2 : (ea + 2).toNat = ea.toNat + 2 := u32_add_ofNat_toNat (k := 2) (by omega)
  have h3 : (ea + 3).toNat = ea.toNat + 3 := u32_add_ofNat_toNat (k := 3) (by omega)
  have hne0 : a ≠ ea := fun h => by subst h; omega
  have hne1 : a ≠ ea + 1 := fun h => by rw [h, h1] at hdisj; omega
  have hne2 : a ≠ ea + 2 := fun h => by rw [h, h2] at hdisj; omega
  have hne3 : a ≠ ea + 3 := fun h => by rw [h, h3] at hdisj; omega
  simp only [write32Raw, beq_false_of_ne hne0, beq_false_of_ne hne1,
    beq_false_of_ne hne2, beq_false_of_ne hne3, Bool.false_eq_true, ↓reduceIte]

theorem write32Raw_read32_same {m : ByteMem} {ea val : UInt32}
    (hnoWrap : ea.toNat + 4 ≤ 2 ^ 32) :
    (write32Raw m ea val).read32 ea = val := by
  let mPad : ByteMem := { m with sizeBytes := max m.sizeBytes (ea.toNat + 4) }
  have hst : mPad.store32 ea val = some (write32Raw mPad ea val) :=
    store32_eq_some_write32Raw (Nat.le_max_right _ _)
  have hsame := ByteMem.read32_store32_same hst hnoWrap
  simpa only [mPad, write32Raw, ByteMem.read32] using hsame

theorem write32Raw_read32_disjoint {m : ByteMem} {ea val a : UInt32}
    (ha : a.toNat + 4 ≤ 2 ^ 32) (hea : ea.toNat + 4 ≤ 2 ^ 32)
    (hdisj : a.toNat + 4 ≤ ea.toNat ∨ ea.toNat + 4 ≤ a.toNat) :
    (write32Raw m ea val).read32 a = m.read32 a := by
  have h1 : (a + 1).toNat = a.toNat + 1 := u32_add_ofNat_toNat (k := 1) (by omega)
  have h2 : (a + 2).toNat = a.toNat + 2 := u32_add_ofNat_toNat (k := 2) (by omega)
  have h3 : (a + 3).toNat = a.toNat + 3 := u32_add_ofNat_toNat (k := 3) (by omega)
  exact ByteMem.read32_eq_of_read8_eq
    (write32Raw_read8_disjoint hea (by omega))
    (write32Raw_read8_disjoint hea (by omega))
    (write32Raw_read8_disjoint hea (by omega))
    (write32Raw_read8_disjoint hea (by omega))

theorem write8Raw_read8_same (m : ByteMem) (ea val : UInt32) :
    (write8Raw m ea val).read8 ea = (val &&& 0xFF).toUInt8 := by
  simp only [write8Raw, beq_self_eq_true, ↓reduceIte]

theorem write8Raw_read8_disjoint {m : ByteMem} {ea val a : UInt32} (hne : a ≠ ea) :
    (write8Raw m ea val).read8 a = m.read8 a := by
  simp only [write8Raw, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]

theorem Modifies.write32Raw {W : ByteRegion} {G : GlobalSet}
    {l1 l2 : Nat → UInt32} {g : Nat → UInt32} {m : ByteMem} {stk1 stk2 : List UInt32}
    {ea val : UInt32}
    (hnoWrap : ea.toNat + 4 ≤ 2 ^ 32)
    (hW : ∀ k, k < 4 → W (ea.toNat + k)) :
    Modifies W G ⟨l1, g, m, stk1⟩ ⟨l2, g, write32Raw m ea val, stk2⟩ := by
  refine ⟨rfl, fun a ha => ?_, fun _ _ => rfl⟩
  apply write32Raw_read8_disjoint hnoWrap
  by_cases hlt : a.toNat < ea.toNat
  · exact Or.inl hlt
  · by_cases hge : ea.toNat + 4 ≤ a.toNat
    · exact Or.inr hge
    · exfalso
      have hk : a.toNat - ea.toNat < 4 := by omega
      have heq : ea.toNat + (a.toNat - ea.toNat) = a.toNat := by omega
      have hw := hW (a.toNat - ea.toNat) hk
      rw [heq] at hw
      exact ha hw

theorem Modifies.write8Raw {W : ByteRegion} {G : GlobalSet}
    {l1 l2 : Nat → UInt32} {g : Nat → UInt32} {m : ByteMem} {stk1 stk2 : List UInt32}
    {ea val : UInt32} (hW : W ea.toNat) :
    Modifies W G ⟨l1, g, m, stk1⟩ ⟨l2, g, write8Raw m ea val, stk2⟩ := by
  refine ⟨rfl, fun a ha => ?_, fun _ _ => rfl⟩
  apply write8Raw_read8_disjoint
  intro heq; subst heq; exact ha hW

theorem Modifies.store32_range {lo hi : Nat} {G : GlobalSet}
    {l1 l2 : Nat → UInt32} {g : Nat → UInt32} {m m' : ByteMem} {stk1 stk2 : List UInt32}
    {ea val : UInt32}
    (hst : m.store32 ea val = some m')
    (hlo : lo ≤ ea.toNat) (hhi : ea.toNat + 4 ≤ hi) (hmax : hi ≤ 2 ^ 32) :
    Modifies (ByteRegion.range lo hi) G ⟨l1, g, m, stk1⟩ ⟨l2, g, m', stk2⟩ :=
  Modifies.store32 hst (Nat.le_trans hhi hmax) (fun _ hk => ⟨by omega, by omega⟩)

theorem Modifies.write32Raw_range {lo hi : Nat} {G : GlobalSet}
    {l1 l2 : Nat → UInt32} {g : Nat → UInt32} {m : ByteMem} {stk1 stk2 : List UInt32}
    {ea val : UInt32}
    (hlo : lo ≤ ea.toNat) (hhi : ea.toNat + 4 ≤ hi) (hmax : hi ≤ 2 ^ 32) :
    Modifies (ByteRegion.range lo hi) G ⟨l1, g, m, stk1⟩ ⟨l2, g, Wasm.Hoare.write32Raw m ea val, stk2⟩ :=
  Modifies.write32Raw (Nat.le_trans hhi hmax) (fun _ hk => ⟨by omega, by omega⟩)

theorem effectiveAddr_eq_some {base off ea : UInt32}
    (h : effectiveAddr base off = some ea) :
    base.toNat + off.toNat < 2 ^ 32 ∧ ea = base + off ∧ ea.toNat = base.toNat + off.toNat := by
  unfold effectiveAddr at h
  split at h
  · rename_i hlt
    cases h
    have hlt' : base.toNat + off.toNat < 2 ^ 32 := by omega
    refine ⟨hlt', UInt32.add_comm off base, ?_⟩
    rw [UInt32.add_comm off base]
    exact u32_add_toNat_of_lt hlt'
  · cases h

-- =============================================================================
-- 10. Partial Weakest Precondition (`PWP`) Calculus & Partial Hoare Logic
-- =============================================================================

/--
  Fuel-universally quantified partial weakest precondition over `Wasm.byteEvalInstrs`:
  for ANY `fuel`, if `byteEvalInstrs env fuel instrs st` succeeds with `.ok c st'`,
  then `Q c st'` holds.

  Advantages over `WasmWP` for looping/recursive kernel functions:
  - Every `WasmWP` / `WasmTriple` lifts in 1 line via `WasmWP.toPWP`.
  - `pwp_loop` uses pure fuel induction — NO termination measure required.
  - Trap-eliminating memory/call rules hand bounds & `takeResults` to continuations
    as hypotheses rather than proof obligations.
-/
def PWP (env : ModuleEnv) (instrs : List Instr) (st : ByteState) (Q : CtrlPred) : Prop :=
  ∀ fuel c st', byteEvalInstrs env fuel instrs st = .ok c st' → Q c st'

/-- Partial-correctness Hoare triple over `Wasm.ByteMem`. -/
def PartialTriple (env : ModuleEnv) (P : StatePred) (instrs : List Instr) (Q : CtrlPred) : Prop :=
  ∀ st, P st → PWP env instrs st Q

/-- Lift any total-correctness `WasmWP` into `PWP` in one line. -/
theorem WasmWP.toPWP {env is st Q} (h : WasmWP env is st Q) : PWP env is st Q :=
  fun _ _ _ hev => h.partial_sound hev

/-- Lift any total-correctness `WasmTriple` into `PartialTriple` in one line. -/
theorem WasmTriple.toPartialTriple {env P is Q} (h : WasmTriple env P is Q) :
    PartialTriple env P is Q :=
  fun st hp => (h st hp).toPWP

/-- Bridge from `PWP` to `byteExecRaw`: for ANY `fuel`, if `byteExecRaw` returns
    `some (res, g', m')`, then `Q` holds for some final state with `(res, g', m')`. -/
theorem byteExecRaw_partial_of_pwp
    {env : ModuleEnv} {rawBytes : List UInt8} {body : FuncBody} {Q : StatePred}
    {fuel : Nat} {args res : List UInt32} {globals g' : Nat → UInt32} {mem m' : ByteMem}
    (hdec : Decode.decodeBody rawBytes = some body)
    (hpwp : PWP env body.instrs
      { locals := initLocals args, globals := globals, mem := mem, stack := [] }
      (FuncPost Q))
    (hexec : byteExecRaw env fuel rawBytes args globals mem = some (res, g', m')) :
    ∃ st', st'.stack = res ∧ st'.globals = g' ∧ st'.mem = m' ∧ Q st' := by
  unfold byteExecRaw at hexec
  rw [hdec] at hexec; dsimp only at hexec
  cases hev : byteEvalInstrs env fuel body.instrs
      { locals := initLocals args, globals := globals, mem := mem, stack := [] } with
  | trap _ => rw [hev] at hexec; cases hexec
  | ok ctrl st' =>
    rw [hev] at hexec
    cases ctrl with
    | br _ => cases hexec
    | normal =>
      dsimp only at hexec; cases hexec
      exact ⟨st', rfl, rfl, rfl, (hpwp fuel .normal st' hev).2⟩
    | ret =>
      dsimp only at hexec; cases hexec
      exact ⟨st', rfl, rfl, rfl, (hpwp fuel .ret st' hev).2⟩

theorem byteExecRaw_partial_of_partialTriple
    {env : ModuleEnv} {rawBytes : List UInt8} {body : FuncBody} {P Q : StatePred}
    {fuel : Nat} {args res : List UInt32} {globals g' : Nat → UInt32} {mem m' : ByteMem}
    (hdec : Decode.decodeBody rawBytes = some body)
    (htriple : PartialTriple env P body.instrs (FuncPost Q))
    (hpre : P { locals := initLocals args, globals := globals, mem := mem, stack := [] })
    (hexec : byteExecRaw env fuel rawBytes args globals mem = some (res, g', m')) :
    ∃ st', st'.stack = res ∧ st'.globals = g' ∧ st'.mem = m' ∧ Q st' :=
  byteExecRaw_partial_of_pwp hdec (htriple _ hpre) hexec

-- Structural PWP Rules

theorem pwp_conseq {env is st} {Q1 Q2 : CtrlPred}
    (h : PWP env is st Q1) (himp : ∀ c st', Q1 c st' → Q2 c st') :
    PWP env is st Q2 :=
  fun fuel c st' hev => himp c st' (h fuel c st' hev)

theorem PWP.weaken {env is st} {Q1 Q2 : CtrlPred}
    (h : PWP env is st Q1) (himp : ∀ c st', Q1 c st' → Q2 c st') :
    PWP env is st Q2 :=
  pwp_conseq h himp

theorem partial_conseq {env} {P1 P2 : StatePred} {is : List Instr} {Q1 Q2 : CtrlPred}
    (hpre : ∀ st, P1 st → P2 st)
    (htriple : PartialTriple env P2 is Q1)
    (hpost : ∀ c st', Q1 c st' → Q2 c st') :
    PartialTriple env P1 is Q2 :=
  fun st hp => pwp_conseq (htriple st (hpre st hp)) hpost

theorem partial_conseq_pre {env} {P1 P2 : StatePred} {is : List Instr} {Q : CtrlPred}
    (hpre : ∀ st, P1 st → P2 st) (htriple : PartialTriple env P2 is Q) :
    PartialTriple env P1 is Q :=
  partial_conseq hpre htriple (fun _ _ h => h)

theorem partial_conseq_post {env} {P : StatePred} {is : List Instr} {Q1 Q2 : CtrlPred}
    (htriple : PartialTriple env P is Q1) (hpost : ∀ c st', Q1 c st' → Q2 c st') :
    PartialTriple env P is Q2 :=
  partial_conseq (fun _ h => h) htriple hpost

theorem pwp_nil {env st Q} (h : Q .normal st) : PWP env [] st Q := by
  intro fuel c st' hev
  cases fuel with
  | zero => cases hev
  | succ _ =>
    simp only [byteEvalInstrs, ByteEvalResult.ok.injEq] at hev
    obtain ⟨rfl, rfl⟩ := hev; exact h

theorem pwp_seq {env is1 is2 st} {Q : CtrlPred}
    (h : PWP env is1 st (fun c st1 =>
      match c with
      | .normal => PWP env is2 st1 Q
      | .br d => Q (.br d) st1
      | .ret => Q .ret st1)) :
    PWP env (is1 ++ is2) st Q := by
  induction is1 generalizing st with
  | nil =>
    intro fuel c st' hev
    exact h 1 .normal st rfl fuel c st' hev
  | cons i rest ih =>
    intro fuel c st' hev
    cases fuel with
    | zero => cases hev
    | succ f =>
      simp only [List.cons_append, byteEvalInstrs] at hev
      cases h1 : byteEvalInstr env f i st with
      | trap _ => rw [h1] at hev; cases hev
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
            exact h (Nat.max f fuel2 + 1) c2 st2 (by simp only [byteEvalInstrs, hMono, hMono2])
          exact ih hRest f c st' hev
        | br d =>
          cases hev
          exact h (f + 1) (.br d) st' (by simp only [byteEvalInstrs, h1])
        | ret =>
          cases hev
          exact h (f + 1) .ret st' (by simp only [byteEvalInstrs, h1])

/-- Generic 1-step normal PWP helper: if `byteEvalInstr env (f + 1) i st = .ok .normal st'`
    independently of `f`, then `PWP env is st' Q` implies `PWP env (i :: is) st Q`. -/
theorem pwp_step_normal {env i is st st' Q}
    (hstep : ∀ f, byteEvalInstr env (f + 1) i st = .ok .normal st')
    (hcont : PWP env is st' Q) :
    PWP env (i :: is) st Q := by
  intro fuel c stFinal hev
  cases fuel with
  | zero => cases hev
  | succ f =>
    cases f with
    | zero => cases hev
    | succ f' =>
      simp only [byteEvalInstrs, hstep f'] at hev
      exact hcont (f' + 1) c stFinal hev

theorem pwp_unreachable {env is st Q} : PWP env (.unreachable :: is) st Q := by
  intro fuel c st' hev
  cases fuel with
  | zero => cases hev
  | succ f =>
    cases f with
    | zero => cases hev
    | succ _ => cases hev

-- Straight-Line PWP Rules

theorem pwp_nop {env is st Q} (h : PWP env is st Q) :
    PWP env (.nop :: is) st Q :=
  pwp_step_normal (fun _ => rfl) h

theorem pwp_drop {env is locals globals mem v rest Q}
    (h : PWP env is ⟨locals, globals, mem, rest⟩ Q) :
    PWP env (.drop :: is) ⟨locals, globals, mem, v :: rest⟩ Q :=
  pwp_step_normal (fun _ => rfl) h

theorem pwp_select {env is locals globals mem c v2 v1 rest Q}
    (h : PWP env is ⟨locals, globals, mem, (if c != 0 then v1 else v2) :: rest⟩ Q) :
    PWP env (.select :: is) ⟨locals, globals, mem, c :: v2 :: v1 :: rest⟩ Q :=
  pwp_step_normal (fun _ => rfl) h

theorem pwp_i32Const {env v is locals globals mem stack Q}
    (h : PWP env is ⟨locals, globals, mem, v :: stack⟩ Q) :
    PWP env (.i32Const v :: is) ⟨locals, globals, mem, stack⟩ Q :=
  pwp_step_normal (fun _ => rfl) h

theorem pwp_localGet {env idx is locals globals mem stack Q}
    (h : PWP env is ⟨locals, globals, mem, locals idx :: stack⟩ Q) :
    PWP env (.localGet idx :: is) ⟨locals, globals, mem, stack⟩ Q :=
  pwp_step_normal (fun _ => rfl) h

theorem pwp_localSet {env idx is locals globals mem v rest Q}
    (h : PWP env is ⟨setAt locals idx v, globals, mem, rest⟩ Q) :
    PWP env (.localSet idx :: is) ⟨locals, globals, mem, v :: rest⟩ Q :=
  pwp_step_normal (fun _ => rfl) h

theorem pwp_localTee {env idx is locals globals mem v rest Q}
    (h : PWP env is ⟨setAt locals idx v, globals, mem, v :: rest⟩ Q) :
    PWP env (.localTee idx :: is) ⟨locals, globals, mem, v :: rest⟩ Q :=
  pwp_step_normal (fun _ => rfl) h

theorem pwp_globalGet {env idx is locals globals mem stack Q}
    (h : PWP env is ⟨locals, globals, mem, globals idx :: stack⟩ Q) :
    PWP env (.globalGet idx :: is) ⟨locals, globals, mem, stack⟩ Q :=
  pwp_step_normal (fun _ => rfl) h

theorem pwp_globalSet {env idx is locals globals mem v rest Q}
    (h : PWP env is ⟨locals, setAt globals idx v, mem, rest⟩ Q) :
    PWP env (.globalSet idx :: is) ⟨locals, globals, mem, v :: rest⟩ Q :=
  pwp_step_normal (fun _ => rfl) h

-- Unary & Binary i32 PWP Rules

theorem pwp_i32Eqz {env is locals globals mem a rest Q}
    (h : PWP env is ⟨locals, globals, mem, boolToU32 (a == 0) :: rest⟩ Q) :
    PWP env (.i32Eqz :: is) ⟨locals, globals, mem, a :: rest⟩ Q :=
  pwp_step_normal (fun _ => rfl) h

theorem pwp_i32Eq {env is locals globals mem b a rest Q}
    (h : PWP env is ⟨locals, globals, mem, boolToU32 (a == b) :: rest⟩ Q) :
    PWP env (.i32Eq :: is) ⟨locals, globals, mem, b :: a :: rest⟩ Q :=
  pwp_step_normal (fun _ => rfl) h

theorem pwp_i32Ne {env is locals globals mem b a rest Q}
    (h : PWP env is ⟨locals, globals, mem, boolToU32 (a != b) :: rest⟩ Q) :
    PWP env (.i32Ne :: is) ⟨locals, globals, mem, b :: a :: rest⟩ Q :=
  pwp_step_normal (fun _ => rfl) h

theorem pwp_i32LtS {env is locals globals mem b a rest Q}
    (h : PWP env is ⟨locals, globals, mem, boolToU32 (decide (toInt32 a < toInt32 b)) :: rest⟩ Q) :
    PWP env (.i32LtS :: is) ⟨locals, globals, mem, b :: a :: rest⟩ Q :=
  pwp_step_normal (fun _ => rfl) h

theorem pwp_i32LtU {env is locals globals mem b a rest Q}
    (h : PWP env is ⟨locals, globals, mem, boolToU32 (a < b) :: rest⟩ Q) :
    PWP env (.i32LtU :: is) ⟨locals, globals, mem, b :: a :: rest⟩ Q :=
  pwp_step_normal (fun _ => rfl) h

theorem pwp_i32GtS {env is locals globals mem b a rest Q}
    (h : PWP env is ⟨locals, globals, mem, boolToU32 (decide (toInt32 b < toInt32 a)) :: rest⟩ Q) :
    PWP env (.i32GtS :: is) ⟨locals, globals, mem, b :: a :: rest⟩ Q :=
  pwp_step_normal (fun _ => rfl) h

theorem pwp_i32GtU {env is locals globals mem b a rest Q}
    (h : PWP env is ⟨locals, globals, mem, boolToU32 (b < a) :: rest⟩ Q) :
    PWP env (.i32GtU :: is) ⟨locals, globals, mem, b :: a :: rest⟩ Q :=
  pwp_step_normal (fun _ => rfl) h

theorem pwp_i32LeS {env is locals globals mem b a rest Q}
    (h : PWP env is ⟨locals, globals, mem, boolToU32 (decide (toInt32 a ≤ toInt32 b)) :: rest⟩ Q) :
    PWP env (.i32LeS :: is) ⟨locals, globals, mem, b :: a :: rest⟩ Q :=
  pwp_step_normal (fun _ => rfl) h

theorem pwp_i32LeU {env is locals globals mem b a rest Q}
    (h : PWP env is ⟨locals, globals, mem, boolToU32 (a ≤ b) :: rest⟩ Q) :
    PWP env (.i32LeU :: is) ⟨locals, globals, mem, b :: a :: rest⟩ Q :=
  pwp_step_normal (fun _ => rfl) h

theorem pwp_i32GeS {env is locals globals mem b a rest Q}
    (h : PWP env is ⟨locals, globals, mem, boolToU32 (decide (toInt32 b ≤ toInt32 a)) :: rest⟩ Q) :
    PWP env (.i32GeS :: is) ⟨locals, globals, mem, b :: a :: rest⟩ Q :=
  pwp_step_normal (fun _ => rfl) h

theorem pwp_i32GeU {env is locals globals mem b a rest Q}
    (h : PWP env is ⟨locals, globals, mem, boolToU32 (b ≤ a) :: rest⟩ Q) :
    PWP env (.i32GeU :: is) ⟨locals, globals, mem, b :: a :: rest⟩ Q :=
  pwp_step_normal (fun _ => rfl) h

theorem pwp_i32Add {env is locals globals mem b a rest Q}
    (h : PWP env is ⟨locals, globals, mem, (a + b) :: rest⟩ Q) :
    PWP env (.i32Add :: is) ⟨locals, globals, mem, b :: a :: rest⟩ Q :=
  pwp_step_normal (fun _ => rfl) h

theorem pwp_i32Sub {env is locals globals mem b a rest Q}
    (h : PWP env is ⟨locals, globals, mem, (a - b) :: rest⟩ Q) :
    PWP env (.i32Sub :: is) ⟨locals, globals, mem, b :: a :: rest⟩ Q :=
  pwp_step_normal (fun _ => rfl) h

theorem pwp_i32Mul {env is locals globals mem b a rest Q}
    (h : PWP env is ⟨locals, globals, mem, (a * b) :: rest⟩ Q) :
    PWP env (.i32Mul :: is) ⟨locals, globals, mem, b :: a :: rest⟩ Q :=
  pwp_step_normal (fun _ => rfl) h

theorem pwp_i32And {env is locals globals mem b a rest Q}
    (h : PWP env is ⟨locals, globals, mem, (a &&& b) :: rest⟩ Q) :
    PWP env (.i32And :: is) ⟨locals, globals, mem, b :: a :: rest⟩ Q :=
  pwp_step_normal (fun _ => rfl) h

theorem pwp_i32Or {env is locals globals mem b a rest Q}
    (h : PWP env is ⟨locals, globals, mem, (a ||| b) :: rest⟩ Q) :
    PWP env (.i32Or :: is) ⟨locals, globals, mem, b :: a :: rest⟩ Q :=
  pwp_step_normal (fun _ => rfl) h

theorem pwp_i32Xor {env is locals globals mem b a rest Q}
    (h : PWP env is ⟨locals, globals, mem, (a ^^^ b) :: rest⟩ Q) :
    PWP env (.i32Xor :: is) ⟨locals, globals, mem, b :: a :: rest⟩ Q :=
  pwp_step_normal (fun _ => rfl) h

theorem pwp_i32Shl {env is locals globals mem} {b a : UInt32} {rest Q}
    (h : PWP env is ⟨locals, globals, mem, (a <<< (b &&& 31)) :: rest⟩ Q) :
    PWP env (.i32Shl :: is) ⟨locals, globals, mem, b :: a :: rest⟩ Q :=
  pwp_step_normal (fun _ => rfl) h

theorem pwp_i32ShrS {env is locals globals mem} {b a : UInt32} {rest Q}
    (h : PWP env is
      ⟨locals, globals, mem, UInt32.ofBitVec (BitVec.sshiftRight a.toBitVec (b &&& 31).toNat) :: rest⟩ Q) :
    PWP env (.i32ShrS :: is) ⟨locals, globals, mem, b :: a :: rest⟩ Q :=
  pwp_step_normal (fun _ => rfl) h

theorem pwp_i32ShrU {env is locals globals mem} {b a : UInt32} {rest Q}
    (h : PWP env is ⟨locals, globals, mem, (a >>> (b &&& 31)) :: rest⟩ Q) :
    PWP env (.i32ShrU :: is) ⟨locals, globals, mem, b :: a :: rest⟩ Q :=
  pwp_step_normal (fun _ => rfl) h

-- i64 PWP Rules

theorem pwp_i64Const {env v is locals globals mem stk Q}
    (h : PWP env is ⟨locals, globals, mem, u64Lo v :: u64Hi v :: stk⟩ Q) :
    PWP env (.i64Const v :: is) ⟨locals, globals, mem, stk⟩ Q :=
  pwp_step_normal (fun _ => rfl) h

theorem pwp_i64ExtendI32U {env is locals globals mem a rest Q}
    (h : PWP env is ⟨locals, globals, mem, a :: (0 : UInt32) :: rest⟩ Q) :
    PWP env (.i64ExtendI32U :: is) ⟨locals, globals, mem, a :: rest⟩ Q :=
  pwp_step_normal (fun _ => rfl) h

theorem pwp_i64Or {env is locals globals mem bLo bHi aLo aHi rest Q}
    (h : PWP env is ⟨locals, globals, mem, (aLo ||| bLo) :: (aHi ||| bHi) :: rest⟩ Q) :
    PWP env (.i64Or :: is) ⟨locals, globals, mem, bLo :: bHi :: aLo :: aHi :: rest⟩ Q :=
  pwp_step_normal (fun _ => rfl) h

theorem pwp_i64Shl {env is locals globals mem bLo bHi aLo aHi rest Q}
    (h : PWP env is ⟨locals, globals, mem,
      u64Lo (u64OfHalves aLo aHi <<< (u64OfHalves bLo bHi &&& 63)) ::
      u64Hi (u64OfHalves aLo aHi <<< (u64OfHalves bLo bHi &&& 63)) :: rest⟩ Q) :
    PWP env (.i64Shl :: is) ⟨locals, globals, mem, bLo :: bHi :: aLo :: aHi :: rest⟩ Q :=
  pwp_step_normal (fun _ => rfl) h

theorem pwp_i64Eq {env is locals globals mem bLo bHi aLo aHi rest Q}
    (h : PWP env is ⟨locals, globals, mem, boolToU32 (aLo == bLo && aHi == bHi) :: rest⟩ Q) :
    PWP env (.i64Eq :: is) ⟨locals, globals, mem, bLo :: bHi :: aLo :: aHi :: rest⟩ Q :=
  pwp_step_normal (fun _ => rfl) h

theorem pwp_i64Ne {env is locals globals mem bLo bHi aLo aHi rest Q}
    (h : PWP env is ⟨locals, globals, mem, boolToU32 (aLo != bLo || aHi != bHi) :: rest⟩ Q) :
    PWP env (.i64Ne :: is) ⟨locals, globals, mem, bLo :: bHi :: aLo :: aHi :: rest⟩ Q :=
  pwp_step_normal (fun _ => rfl) h

-- Trap-Eliminating Memory PWP Rules (Bounds Given as Hypotheses!)

theorem pwp_i32Load {env align off is locals globals mem base rest Q}
    (h : ∀ ea, effectiveAddr base off = some ea →
      ea.toNat + 4 ≤ mem.sizeBytes →
      PWP env is ⟨locals, globals, mem, mem.read32 ea :: rest⟩ Q) :
    PWP env (.i32Load align off :: is) ⟨locals, globals, mem, base :: rest⟩ Q := by
  intro fuel c st' hev
  cases fuel with
  | zero => cases hev
  | succ f =>
    cases f with
    | zero => cases hev
    | succ f' =>
      simp only [byteEvalInstrs, byteEvalInstr] at hev
      cases heff : effectiveAddr base off with
      | none => rw [heff] at hev; cases hev
      | some ea =>
        rw [heff] at hev
        cases hle : mem.inBounds32 ea with
        | false => simp only [ByteMem.load32, hle, Bool.false_eq_true, ↓reduceIte] at hev; cases hev
        | true =>
          simp only [ByteMem.load32, hle, ↓reduceIte] at hev
          have hleN : ea.toNat + 4 ≤ mem.sizeBytes := by
            unfold ByteMem.inBounds32 at hle; exact decide_eq_true_eq.mp hle
          exact h ea heff hleN (f' + 1) c st' hev

theorem pwp_i32Load0 {env align is locals globals mem base rest Q}
    (h : base.toNat + 4 ≤ mem.sizeBytes →
      PWP env is ⟨locals, globals, mem, mem.read32 base :: rest⟩ Q) :
    PWP env (.i32Load align 0 :: is) ⟨locals, globals, mem, base :: rest⟩ Q :=
  pwp_i32Load (fun ea heff hle => by
    rw [effectiveAddr_zero] at heff; cases heff; exact h hle)

theorem pwp_i32Load_add {env align off is locals globals mem base rest Q}
    (h : base.toNat + off.toNat < 2 ^ 32 →
      base.toNat + off.toNat + 4 ≤ mem.sizeBytes →
      PWP env is ⟨locals, globals, mem, mem.read32 (base + off) :: rest⟩ Q) :
    PWP env (.i32Load align off :: is) ⟨locals, globals, mem, base :: rest⟩ Q :=
  pwp_i32Load (fun ea heff hle => by
    obtain ⟨hnw, rfl, hsum⟩ := effectiveAddr_eq_some heff
    rw [hsum] at hle; exact h hnw hle)

theorem pwp_i32Load8U {env align off is locals globals mem base rest Q}
    (h : ∀ ea, effectiveAddr base off = some ea →
      ea.toNat + 1 ≤ mem.sizeBytes →
      PWP env is ⟨locals, globals, mem, (mem.read8 ea).toUInt32 :: rest⟩ Q) :
    PWP env (.i32Load8U align off :: is) ⟨locals, globals, mem, base :: rest⟩ Q := by
  intro fuel c st' hev
  cases fuel with
  | zero => cases hev
  | succ f =>
    cases f with
    | zero => cases hev
    | succ f' =>
      simp only [byteEvalInstrs, byteEvalInstr] at hev
      cases heff : effectiveAddr base off with
      | none => rw [heff] at hev; cases hev
      | some ea =>
        rw [heff] at hev
        cases hle : mem.inBounds8 ea with
        | false => simp only [ByteMem.load8U, hle, Bool.false_eq_true, ↓reduceIte] at hev; cases hev
        | true =>
          simp only [ByteMem.load8U, hle, ↓reduceIte] at hev
          have hleN : ea.toNat + 1 ≤ mem.sizeBytes := by
            unfold ByteMem.inBounds8 at hle; exact decide_eq_true_eq.mp hle
          exact h ea heff hleN (f' + 1) c st' hev

theorem pwp_i32Load8U0 {env align is locals globals mem base rest Q}
    (h : base.toNat + 1 ≤ mem.sizeBytes →
      PWP env is ⟨locals, globals, mem, (mem.read8 base).toUInt32 :: rest⟩ Q) :
    PWP env (.i32Load8U align 0 :: is) ⟨locals, globals, mem, base :: rest⟩ Q :=
  pwp_i32Load8U (fun ea heff hle => by
    rw [effectiveAddr_zero] at heff; cases heff; exact h hle)

theorem pwp_i32Load8U_add {env align off is locals globals mem base rest Q}
    (h : base.toNat + off.toNat < 2 ^ 32 →
      base.toNat + off.toNat + 1 ≤ mem.sizeBytes →
      PWP env is ⟨locals, globals, mem, (mem.read8 (base + off)).toUInt32 :: rest⟩ Q) :
    PWP env (.i32Load8U align off :: is) ⟨locals, globals, mem, base :: rest⟩ Q :=
  pwp_i32Load8U (fun ea heff hle => by
    obtain ⟨hnw, rfl, hsum⟩ := effectiveAddr_eq_some heff
    rw [hsum] at hle; exact h hnw hle)

theorem pwp_i32Store {env align off is locals globals mem val base rest Q}
    (h : ∀ ea, effectiveAddr base off = some ea →
      ea.toNat + 4 ≤ mem.sizeBytes →
      ∀ m', mem.store32 ea val = some m' →
      PWP env is ⟨locals, globals, m', rest⟩ Q) :
    PWP env (.i32Store align off :: is) ⟨locals, globals, mem, val :: base :: rest⟩ Q := by
  intro fuel c st' hev
  cases fuel with
  | zero => cases hev
  | succ f =>
    cases f with
    | zero => cases hev
    | succ f' =>
      simp only [byteEvalInstrs, byteEvalInstr] at hev
      cases heff : effectiveAddr base off with
      | none => rw [heff] at hev; cases hev
      | some ea =>
        rw [heff] at hev; dsimp only at hev
        cases hst : mem.store32 ea val with
        | none => rw [hst] at hev; cases hev
        | some m' =>
          rw [hst] at hev
          have hleN : ea.toNat + 4 ≤ mem.sizeBytes := by
            unfold ByteMem.store32 ByteMem.inBounds32 at hst
            split at hst
            · rename_i hdec; exact decide_eq_true_eq.mp hdec
            · cases hst
          exact h ea heff hleN m' hst (f' + 1) c st' hev

theorem pwp_i32Store0 {env align is locals globals mem val base rest Q}
    (h : base.toNat + 4 ≤ mem.sizeBytes →
      ∀ m', mem.store32 base val = some m' →
      PWP env is ⟨locals, globals, m', rest⟩ Q) :
    PWP env (.i32Store align 0 :: is) ⟨locals, globals, mem, val :: base :: rest⟩ Q :=
  pwp_i32Store (fun ea heff hle m' hm' => by
    rw [effectiveAddr_zero] at heff; cases heff; exact h hle m' hm')

theorem pwp_i32Store_add {env align off is locals globals mem val base rest Q}
    (h : base.toNat + off.toNat < 2 ^ 32 →
      base.toNat + off.toNat + 4 ≤ mem.sizeBytes →
      ∀ m', mem.store32 (base + off) val = some m' →
      PWP env is ⟨locals, globals, m', rest⟩ Q) :
    PWP env (.i32Store align off :: is) ⟨locals, globals, mem, val :: base :: rest⟩ Q :=
  pwp_i32Store (fun ea heff hle m' hm' => by
    obtain ⟨hnw, rfl, hsum⟩ := effectiveAddr_eq_some heff
    rw [hsum] at hle; exact h hnw hle m' hm')

theorem pwp_i32Store_raw {env align off is locals globals mem val base rest Q}
    (h : ∀ ea, effectiveAddr base off = some ea →
      ea.toNat + 4 ≤ mem.sizeBytes →
      PWP env is ⟨locals, globals, write32Raw mem ea val, rest⟩ Q) :
    PWP env (.i32Store align off :: is) ⟨locals, globals, mem, val :: base :: rest⟩ Q :=
  pwp_i32Store (fun ea heff hle m' hm' => by
    rw [store32_eq_some_write32Raw hle] at hm'; cases hm'; exact h ea heff hle)

theorem pwp_i32Store_raw_let {env align off is locals globals mem val base rest Q}
    (h : ∀ ea, effectiveAddr base off = some ea →
      ea.toNat + 4 ≤ mem.sizeBytes →
      let m' := write32Raw mem ea val
      m'.sizeBytes = mem.sizeBytes →
      PWP env is ⟨locals, globals, m', rest⟩ Q) :
    PWP env (.i32Store align off :: is) ⟨locals, globals, mem, val :: base :: rest⟩ Q :=
  pwp_i32Store_raw (fun ea heff hle => h ea heff hle rfl)

theorem pwp_i32Store0_raw {env align is locals globals mem val base rest Q}
    (h : base.toNat + 4 ≤ mem.sizeBytes →
      PWP env is ⟨locals, globals, write32Raw mem base val, rest⟩ Q) :
    PWP env (.i32Store align 0 :: is) ⟨locals, globals, mem, val :: base :: rest⟩ Q :=
  pwp_i32Store_raw (fun ea heff hle => by
    rw [effectiveAddr_zero] at heff; cases heff; exact h hle)

/-- Anti-bloat `let`-bound raw 32-bit store rule for `PWP` (offset 0). -/
theorem pwp_i32Store0_raw_let {env align is locals globals mem val base rest Q}
    (h : base.toNat + 4 ≤ mem.sizeBytes →
      let m' := write32Raw mem base val
      m'.sizeBytes = mem.sizeBytes →
      PWP env is ⟨locals, globals, m', rest⟩ Q) :
    PWP env (.i32Store align 0 :: is) ⟨locals, globals, mem, val :: base :: rest⟩ Q :=
  pwp_i32Store0_raw (fun hle => h hle rfl)

theorem pwp_i32Store_raw_add {env align off is locals globals mem val base rest Q}
    (h : base.toNat + off.toNat < 2 ^ 32 →
      base.toNat + off.toNat + 4 ≤ mem.sizeBytes →
      PWP env is ⟨locals, globals, write32Raw mem (base + off) val, rest⟩ Q) :
    PWP env (.i32Store align off :: is) ⟨locals, globals, mem, val :: base :: rest⟩ Q :=
  pwp_i32Store_raw (fun ea heff hle => by
    obtain ⟨hnw, rfl, hsum⟩ := effectiveAddr_eq_some heff
    rw [hsum] at hle; exact h hnw hle)

/-- Anti-bloat `let`-bound raw 32-bit store rule for `PWP` (general offset). -/
theorem pwp_i32Store_raw_add_let {env align off is locals globals mem val base rest Q}
    (h : base.toNat + off.toNat < 2 ^ 32 →
      base.toNat + off.toNat + 4 ≤ mem.sizeBytes →
      let m' := write32Raw mem (base + off) val
      m'.sizeBytes = mem.sizeBytes →
      PWP env is ⟨locals, globals, m', rest⟩ Q) :
    PWP env (.i32Store align off :: is) ⟨locals, globals, mem, val :: base :: rest⟩ Q :=
  pwp_i32Store_raw_add (fun hnw hle => h hnw hle rfl)

theorem pwp_i32Store8 {env align off is locals globals mem val base rest Q}
    (h : ∀ ea, effectiveAddr base off = some ea →
      ea.toNat + 1 ≤ mem.sizeBytes →
      ∀ m', mem.store8 ea val = some m' →
      PWP env is ⟨locals, globals, m', rest⟩ Q) :
    PWP env (.i32Store8 align off :: is) ⟨locals, globals, mem, val :: base :: rest⟩ Q := by
  intro fuel c st' hev
  cases fuel with
  | zero => cases hev
  | succ f =>
    cases f with
    | zero => cases hev
    | succ f' =>
      simp only [byteEvalInstrs, byteEvalInstr] at hev
      cases heff : effectiveAddr base off with
      | none => rw [heff] at hev; cases hev
      | some ea =>
        rw [heff] at hev; dsimp only at hev
        cases hst : mem.store8 ea val with
        | none => rw [hst] at hev; cases hev
        | some m' =>
          rw [hst] at hev
          have hleN : ea.toNat + 1 ≤ mem.sizeBytes := by
            unfold ByteMem.store8 ByteMem.inBounds8 at hst
            split at hst
            · rename_i hdec; exact decide_eq_true_eq.mp hdec
            · cases hst
          exact h ea heff hleN m' hst (f' + 1) c st' hev

theorem pwp_i32Store8_0 {env align is locals globals mem val base rest Q}
    (h : base.toNat + 1 ≤ mem.sizeBytes →
      ∀ m', mem.store8 base val = some m' →
      PWP env is ⟨locals, globals, m', rest⟩ Q) :
    PWP env (.i32Store8 align 0 :: is) ⟨locals, globals, mem, val :: base :: rest⟩ Q :=
  pwp_i32Store8 (fun ea heff hle m' hm' => by
    rw [effectiveAddr_zero] at heff; cases heff; exact h hle m' hm')

theorem pwp_i32Store8_add {env align off is locals globals mem val base rest Q}
    (h : base.toNat + off.toNat < 2 ^ 32 →
      base.toNat + off.toNat + 1 ≤ mem.sizeBytes →
      ∀ m', mem.store8 (base + off) val = some m' →
      PWP env is ⟨locals, globals, m', rest⟩ Q) :
    PWP env (.i32Store8 align off :: is) ⟨locals, globals, mem, val :: base :: rest⟩ Q :=
  pwp_i32Store8 (fun ea heff hle m' hm' => by
    obtain ⟨hnw, rfl, hsum⟩ := effectiveAddr_eq_some heff
    rw [hsum] at hle; exact h hnw hle m' hm')

theorem pwp_i32Store8_raw {env align off is locals globals mem val base rest Q}
    (h : ∀ ea, effectiveAddr base off = some ea →
      ea.toNat + 1 ≤ mem.sizeBytes →
      PWP env is ⟨locals, globals, write8Raw mem ea val, rest⟩ Q) :
    PWP env (.i32Store8 align off :: is) ⟨locals, globals, mem, val :: base :: rest⟩ Q :=
  pwp_i32Store8 (fun ea heff hle m' hm' => by
    rw [store8_eq_some_write8Raw hle] at hm'; cases hm'; exact h ea heff hle)

theorem pwp_i32Store8_raw_let {env align off is locals globals mem val base rest Q}
    (h : ∀ ea, effectiveAddr base off = some ea →
      ea.toNat + 1 ≤ mem.sizeBytes →
      let m' := write8Raw mem ea val
      m'.sizeBytes = mem.sizeBytes →
      PWP env is ⟨locals, globals, m', rest⟩ Q) :
    PWP env (.i32Store8 align off :: is) ⟨locals, globals, mem, val :: base :: rest⟩ Q :=
  pwp_i32Store8_raw (fun ea heff hle => h ea heff hle rfl)

theorem pwp_i32Store8_0_raw {env align is locals globals mem val base rest Q}
    (h : base.toNat + 1 ≤ mem.sizeBytes →
      PWP env is ⟨locals, globals, write8Raw mem base val, rest⟩ Q) :
    PWP env (.i32Store8 align 0 :: is) ⟨locals, globals, mem, val :: base :: rest⟩ Q :=
  pwp_i32Store8_raw (fun ea heff hle => by
    rw [effectiveAddr_zero] at heff; cases heff; exact h hle)

/-- Anti-bloat `let`-bound raw 8-bit store rule for `PWP` (offset 0). -/
theorem pwp_i32Store8_0_raw_let {env align is locals globals mem val base rest Q}
    (h : base.toNat + 1 ≤ mem.sizeBytes →
      let m' := write8Raw mem base val
      m'.sizeBytes = mem.sizeBytes →
      PWP env is ⟨locals, globals, m', rest⟩ Q) :
    PWP env (.i32Store8 align 0 :: is) ⟨locals, globals, mem, val :: base :: rest⟩ Q :=
  pwp_i32Store8_0_raw (fun hle => h hle rfl)

theorem pwp_i32Store8_raw_add {env align off is locals globals mem val base rest Q}
    (h : base.toNat + off.toNat < 2 ^ 32 →
      base.toNat + off.toNat + 1 ≤ mem.sizeBytes →
      PWP env is ⟨locals, globals, write8Raw mem (base + off) val, rest⟩ Q) :
    PWP env (.i32Store8 align off :: is) ⟨locals, globals, mem, val :: base :: rest⟩ Q :=
  pwp_i32Store8_raw (fun ea heff hle => by
    obtain ⟨hnw, rfl, hsum⟩ := effectiveAddr_eq_some heff
    rw [hsum] at hle; exact h hnw hle)

/-- Anti-bloat `let`-bound raw 8-bit store rule for `PWP` (general offset). -/
theorem pwp_i32Store8_raw_add_let {env align off is locals globals mem val base rest Q}
    (h : base.toNat + off.toNat < 2 ^ 32 →
      base.toNat + off.toNat + 1 ≤ mem.sizeBytes →
      let m' := write8Raw mem (base + off) val
      m'.sizeBytes = mem.sizeBytes →
      PWP env is ⟨locals, globals, m', rest⟩ Q) :
    PWP env (.i32Store8 align off :: is) ⟨locals, globals, mem, val :: base :: rest⟩ Q :=
  pwp_i32Store8_raw_add (fun hnw hle => h hnw hle rfl)

theorem pwp_i64Load {env align off is locals globals mem base rest Q}
    (h : ∀ ea, effectiveAddr base off = some ea →
      ea.toNat + 8 ≤ mem.sizeBytes →
      PWP env is ⟨locals, globals, mem, u64Lo (mem.read64 ea) :: u64Hi (mem.read64 ea) :: rest⟩ Q) :
    PWP env (.i64Load align off :: is) ⟨locals, globals, mem, base :: rest⟩ Q := by
  intro fuel c st' hev
  cases fuel with
  | zero => cases hev
  | succ f =>
    cases f with
    | zero => cases hev
    | succ f' =>
      simp only [byteEvalInstrs, byteEvalInstr] at hev
      cases heff : effectiveAddr base off with
      | none => rw [heff] at hev; cases hev
      | some ea =>
        rw [heff] at hev
        cases hle : mem.inBounds64 ea with
        | false => simp only [ByteMem.load64, hle, Bool.false_eq_true, ↓reduceIte] at hev; cases hev
        | true =>
          simp only [ByteMem.load64, hle, ↓reduceIte] at hev
          have hleN : ea.toNat + 8 ≤ mem.sizeBytes := by
            unfold ByteMem.inBounds64 at hle; exact decide_eq_true_eq.mp hle
          exact h ea heff hleN (f' + 1) c st' hev

theorem pwp_i64Store {env align off is locals globals mem lo hi base rest Q}
    (h : ∀ ea, effectiveAddr base off = some ea →
      ea.toNat + 8 ≤ mem.sizeBytes →
      ∀ m', mem.store64 ea (u64OfHalves lo hi) = some m' →
      PWP env is ⟨locals, globals, m', rest⟩ Q) :
    PWP env (.i64Store align off :: is) ⟨locals, globals, mem, lo :: hi :: base :: rest⟩ Q := by
  intro fuel c st' hev
  cases fuel with
  | zero => cases hev
  | succ f =>
    cases f with
    | zero => cases hev
    | succ f' =>
      simp only [byteEvalInstrs, byteEvalInstr] at hev
      cases heff : effectiveAddr base off with
      | none => rw [heff] at hev; cases hev
      | some ea =>
        rw [heff] at hev; dsimp only at hev
        cases hst : mem.store64 ea (u64OfHalves lo hi) with
        | none => rw [hst] at hev; cases hev
        | some m' =>
          rw [hst] at hev
          have hleN : ea.toNat + 8 ≤ mem.sizeBytes := by
            unfold ByteMem.store64 ByteMem.inBounds64 at hst
            split at hst
            · rename_i hdec; exact decide_eq_true_eq.mp hdec
            · cases hst
          exact h ea heff hleN m' hst (f' + 1) c st' hev

theorem pwp_memoryCopy {env is locals globals mem len src dst rest Q}
    (h : dst.toNat + len.toNat ≤ mem.sizeBytes →
      src.toNat + len.toNat ≤ mem.sizeBytes →
      ∀ m', mem.copyBytes dst src len = some m' →
      PWP env is ⟨locals, globals, m', rest⟩ Q) :
    PWP env (.memoryCopy :: is) ⟨locals, globals, mem, len :: src :: dst :: rest⟩ Q := by
  intro fuel c st' hev
  cases fuel with
  | zero => cases hev
  | succ f =>
    cases f with
    | zero => cases hev
    | succ f' =>
      simp only [byteEvalInstrs, byteEvalInstr] at hev
      cases hcp : mem.copyBytes dst src len with
      | none => rw [hcp] at hev; cases hev
      | some m' =>
        rw [hcp] at hev
        have hbounds : dst.toNat + len.toNat ≤ mem.sizeBytes ∧ src.toNat + len.toNat ≤ mem.sizeBytes := by
          unfold ByteMem.copyBytes at hcp
          split at hcp
          · rename_i hdec; exact decide_eq_true_eq.mp hdec
          · cases hcp
        exact h hbounds.1 hbounds.2 m' hcp (f' + 1) c st' hev

theorem pwp_memoryFill {env is locals globals mem len val dst rest Q}
    (h : dst.toNat + len.toNat ≤ mem.sizeBytes →
      ∀ m', mem.fillBytes dst val len = some m' →
      PWP env is ⟨locals, globals, m', rest⟩ Q) :
    PWP env (.memoryFill :: is) ⟨locals, globals, mem, len :: val :: dst :: rest⟩ Q := by
  intro fuel c st' hev
  cases fuel with
  | zero => cases hev
  | succ f =>
    cases f with
    | zero => cases hev
    | succ f' =>
      simp only [byteEvalInstrs, byteEvalInstr] at hev
      cases hfl : mem.fillBytes dst val len with
      | none => rw [hfl] at hev; cases hev
      | some m' =>
        rw [hfl] at hev
        have hdst : dst.toNat + len.toNat ≤ mem.sizeBytes := by
          unfold ByteMem.fillBytes at hfl
          split at hfl
          · rename_i hdec; exact decide_eq_true_eq.mp hdec
          · cases hfl
        exact h hdst m' hfl (f' + 1) c st' hev

-- Control Flow PWP Rules (`ret`, `br`, `br_if`, `block`, `if`, `loop`, `call`)

theorem pwp_ret {env is st Q} (h : Q .ret st) : PWP env (.ret :: is) st Q := by
  intro fuel c st' hev
  cases fuel with
  | zero => cases hev
  | succ f =>
    cases f with
    | zero => cases hev
    | succ _ =>
      simp only [byteEvalInstrs, byteEvalInstr, ByteEvalResult.ok.injEq] at hev
      obtain ⟨rfl, rfl⟩ := hev; exact h

theorem pwp_br {env d is st Q} (h : Q (.br d) st) : PWP env (.br d :: is) st Q := by
  intro fuel c st' hev
  cases fuel with
  | zero => cases hev
  | succ f =>
    cases f with
    | zero => cases hev
    | succ _ =>
      simp only [byteEvalInstrs, byteEvalInstr, ByteEvalResult.ok.injEq] at hev
      obtain ⟨rfl, rfl⟩ := hev; exact h

theorem pwp_brIf {env d is locals globals mem cond rest Q}
    (ht : (cond != 0) = true → Q (.br d) ⟨locals, globals, mem, rest⟩)
    (hf : (cond != 0) = false → PWP env is ⟨locals, globals, mem, rest⟩ Q) :
    PWP env (.brIf d :: is) ⟨locals, globals, mem, cond :: rest⟩ Q := by
  intro fuel c st' hev
  cases fuel with
  | zero => cases hev
  | succ f =>
    cases f with
    | zero => cases hev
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
  | zero => cases hev
  | succ f =>
    cases f with
    | zero => cases hev
    | succ f' =>
      simp only [byteEvalInstrs, byteEvalInstr] at hev
      cases h1 : byteEvalInstrs env f' body st with
      | trap _ => rw [h1] at hev; cases hev
      | ok c1 st1 =>
        rw [h1] at hev
        have hq := hbody f' c1 st1 h1
        cases c1 with
        | normal => exact hq (f' + 1) c st' hev
        | br d =>
          cases d with
          | zero => exact hq (f' + 1) c st' hev
          | succ _ => cases hev; exact hq
        | ret => cases hev; exact hq

theorem pwp_ifElse {env bt tb eb is locals globals mem} {cond : UInt32} {rest Q}
    (ht : (cond != 0) = true →
      PWP env tb ⟨locals, globals, mem, rest⟩ (fun c st1 =>
        match c with
        | .normal => PWP env is st1 Q
        | .br 0 => PWP env is st1 Q
        | .br (d + 1) => Q (.br d) st1
        | .ret => Q .ret st1))
    (hf : (cond != 0) = false →
      PWP env eb ⟨locals, globals, mem, rest⟩ (fun c st1 =>
        match c with
        | .normal => PWP env is st1 Q
        | .br 0 => PWP env is st1 Q
        | .br (d + 1) => Q (.br d) st1
        | .ret => Q .ret st1)) :
    PWP env (.ifElse bt tb eb :: is) ⟨locals, globals, mem, cond :: rest⟩ Q := by
  intro fuel c st' hev
  cases fuel with
  | zero => cases hev
  | succ f =>
    cases f with
    | zero => cases hev
    | succ f' =>
      simp only [byteEvalInstrs, byteEvalInstr] at hev
      by_cases hc : (cond != 0) = true
      · simp only [hc, ↓reduceIte] at hev
        cases h1 : byteEvalInstrs env f' tb ⟨locals, globals, mem, rest⟩ with
        | trap _ => rw [h1] at hev; cases hev
        | ok c1 st1 =>
          rw [h1] at hev
          have hq := ht hc f' c1 st1 h1
          cases c1 with
          | normal => exact hq (f' + 1) c st' hev
          | br d =>
            cases d with
            | zero => exact hq (f' + 1) c st' hev
            | succ _ => cases hev; exact hq
          | ret => cases hev; exact hq
      · have hcf : (cond != 0) = false := Bool.eq_false_iff.mpr hc
        simp only [hcf, Bool.false_eq_true, ↓reduceIte] at hev
        cases h1 : byteEvalInstrs env f' eb ⟨locals, globals, mem, rest⟩ with
        | trap _ => rw [h1] at hev; cases hev
        | ok c1 st1 =>
          rw [h1] at hev
          have hq := hf hcf f' c1 st1 h1
          cases c1 with
          | normal => exact hq (f' + 1) c st' hev
          | br d =>
            cases d with
            | zero => exact hq (f' + 1) c st' hev
            | succ _ => cases hev; exact hq
          | ret => cases hev; exact hq

/--
  **Partial-correctness loop rule (`pwp_loop`)**: pure fuel-induction, requiring ONLY
  a loop invariant `Inv` — NO termination measure needed!
-/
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
    | zero => intro _ _ _ _ hev; cases hev
    | succ f ih =>
      intro s hInv c st' hev
      simp only [byteEvalInstr] at hev
      cases h1 : byteEvalInstrs env f body s with
      | trap _ => rw [h1] at hev; cases hev
      | ok c1 st1 =>
        rw [h1] at hev
        have hq := hbody s hInv f c1 st1 h1
        cases c1 with
        | normal => cases hev; exact hq
        | br d =>
          cases d with
          | zero => exact ih st1 hq c st' hev
          | succ _ => cases hev; exact hq
        | ret => cases hev; exact hq
  intro fuel c st' hev
  cases fuel with
  | zero => cases hev
  | succ f =>
    simp only [byteEvalInstrs] at hev
    cases h1 : byteEvalInstr env f (.loop bt body) st with
    | trap _ => rw [h1] at hev; cases hev
    | ok c1 st1 =>
      rw [h1] at hev
      have hq := hloop f st hinit c1 st1 h1
      cases c1 with
      | normal => exact hq f c st' hev
      | br d => cases hev; exact hq
      | ret => cases hev; exact hq

/-- Partial-correctness Hoare loop rule (no termination measure required). -/
theorem partial_loop
    (env : ModuleEnv) (bt : BlockType) (body : List Instr)
    (Inv : StatePred) (Q : CtrlPred)
    (hbody : PartialTriple env Inv body (fun c s' =>
      match c with
      | .normal => Q .normal s'
      | .br 0 => Inv s'
      | .br (d + 1) => Q (.br d) s'
      | .ret => Q .ret s')) :
    PartialTriple env Inv [.loop bt body] Q := by
  intro st hinv
  refine pwp_loop Inv hinv ?_
  intro s hs
  refine pwp_conseq (hbody s hs) ?_
  intro c s' hq
  cases c with
  | normal => exact pwp_nil hq
  | br d => cases d with | zero => exact hq | succ _ => exact hq
  | ret => exact hq

/-- Continuation-style `PWP` call rule. -/
theorem pwp_call_raw {env fidx spec body is locals globals mem stack args callerStack Q}
    (henv : env fidx = some spec)
    (hdec : Decode.decodeBody spec.rawBytes = some body)
    (hpop : popArgs spec.numParams stack = some (args, callerStack))
    (hcallee : PWP env body.instrs ⟨initLocals args, globals, mem, []⟩
      (fun c st1 =>
        (c = .normal ∨ c = .ret) →
        ∀ retVals, takeResults spec.numResults st1.stack = some retVals →
          PWP env is ⟨locals, st1.globals, st1.mem, retVals ++ callerStack⟩ Q)) :
    PWP env (.call fidx :: is) ⟨locals, globals, mem, stack⟩ Q := by
  intro fuel c st' hev
  cases fuel with
  | zero => cases hev
  | succ f =>
    cases f with
    | zero => cases hev
    | succ f' =>
      simp only [byteEvalInstrs, byteEvalInstr, henv, hdec, hpop] at hev
      cases h1 : byteEvalInstrs env f' body.instrs ⟨initLocals args, globals, mem, []⟩ with
      | trap _ => rw [h1] at hev; cases hev
      | ok c1 st1 =>
        rw [h1] at hev
        cases c1 with
        | br _ => cases hev
        | normal =>
          cases htr : takeResults spec.numResults st1.stack with
          | none => simp only [htr] at hev; cases hev
          | some retVals =>
            simp only [htr] at hev
            exact hcallee f' .normal st1 h1 (Or.inl rfl) retVals htr (f' + 1) c st' hev
        | ret =>
          cases htr : takeResults spec.numResults st1.stack with
          | none => simp only [htr] at hev; cases hev
          | some retVals =>
            simp only [htr] at hev
            exact hcallee f' .ret st1 h1 (Or.inr rfl) retVals htr (f' + 1) c st' hev

/-- `FuncPost`-style `PWP` call rule: plug in any proved callee `PWP` / `PartialTriple`! -/
theorem pwp_call
    {env funcIdx is locals globals mem stack Q spec body}
    {args callerStack : List UInt32}
    {Qcallee : StatePred}
    (henv : env funcIdx = some spec)
    (hdec : Decode.decodeBody spec.rawBytes = some body)
    (hpop : popArgs spec.numParams stack = some (args, callerStack))
    (hcallee : PWP env body.instrs
      { locals := initLocals args, globals := globals, mem := mem, stack := [] }
      (FuncPost Qcallee))
    (hcont : ∀ resSt, Qcallee resSt →
      ∀ retVals, takeResults spec.numResults resSt.stack = some retVals →
        PWP env is
          { locals := locals, globals := resSt.globals, mem := resSt.mem, stack := retVals ++ callerStack }
          Q) :
    PWP env (.call funcIdx :: is) ⟨locals, globals, mem, stack⟩ Q :=
  pwp_call_raw henv hdec hpop (pwp_conseq hcallee (fun _ st1 hq _ retVals htr =>
    hcont st1 hq.2 retVals htr))

/-- `PWP` call rule accepting a total-correctness `WasmWP` callee directly! -/
theorem pwp_call_wp
    {env funcIdx is locals globals mem stack Q spec body}
    {args callerStack : List UInt32}
    {Qcallee : StatePred}
    (henv : env funcIdx = some spec)
    (hdec : Decode.decodeBody spec.rawBytes = some body)
    (hpop : popArgs spec.numParams stack = some (args, callerStack))
    (hcallee : WasmWP env body.instrs
      { locals := initLocals args, globals := globals, mem := mem, stack := [] }
      (FuncPost Qcallee))
    (hcont : ∀ resSt, Qcallee resSt →
      ∀ retVals, takeResults spec.numResults resSt.stack = some retVals →
        PWP env is
          { locals := locals, globals := resSt.globals, mem := resSt.mem, stack := retVals ++ callerStack }
          Q) :
    PWP env (.call funcIdx :: is) ⟨locals, globals, mem, stack⟩ Q :=
  pwp_call henv hdec hpop hcallee.toPWP hcont

-- Region Frame Rule for PWP (`pwp_frame` / `PWP.frame`)

/-- Pointwise Region Frame Rule for `PWP`. -/
theorem PWP.frame
    {env : ModuleEnv} {instrs : List Instr} {st : ByteState} {Q : CtrlPred}
    {W RBytes : ByteRegion} {G RGlobals : GlobalSet} {R : StatePred}
    (hdisjMem : Disjoint RBytes W)
    (hdisjGlob : Disjoint RGlobals G)
    (hdep : DependsOnly RBytes RGlobals R)
    (hR : R st)
    (hpwp : PWP env instrs st (fun c st' => Q c st' ∧ Modifies W G st st')) :
    PWP env instrs st (fun c st' => Q c st' ∧ R st') :=
  pwp_conseq hpwp (fun _ _ ⟨hQ, hmod⟩ => ⟨hQ, DependsOnly.preserve hdisjMem hdisjGlob hdep hmod hR⟩)

/-- **Region Frame Rule for `PartialTriple` (`pwp_frame`)**:
    mirrors `hoare_frame` for partial correctness! -/
theorem pwp_frame
    {env : ModuleEnv} {P : StatePred} {instrs : List Instr} {Q : CtrlPred}
    {W RBytes : ByteRegion} {G RGlobals : GlobalSet} {R : StatePred}
    (hdisjMem : Disjoint RBytes W)
    (hdisjGlob : Disjoint RGlobals G)
    (hdep : DependsOnly RBytes RGlobals R)
    (htriple : ∀ st0, PartialTriple env (fun st => st = st0 ∧ P st) instrs
      (fun c st' => Q c st' ∧ Modifies W G st0 st')) :
    PartialTriple env (fun st => P st ∧ R st) instrs (fun c st' => Q c st' ∧ R st') :=
  fun st ⟨hP, hR⟩ => (htriple st st ⟨rfl, hP⟩).frame hdisjMem hdisjGlob hdep hR

/-- Read-only special case of `pwp_frame` (`W = ∅`, `G = ∅`). -/
theorem pwp_frame_readonly
    {env : ModuleEnv} {P : StatePred} {instrs : List Instr} {Q : CtrlPred} {R : StatePred}
    (hdep : DependsOnly (fun _ => True) (fun _ => True) R)
    (htriple : ∀ st0, PartialTriple env (fun st => st = st0 ∧ P st) instrs
      (fun c st' => Q c st' ∧ Modifies (fun _ => False) (fun _ => False) st0 st')) :
    PartialTriple env (fun st => P st ∧ R st) instrs (fun c st' => Q c st' ∧ R st') :=
  pwp_frame (fun _ _ h => h) (fun _ _ h => h) hdep htriple

-- =============================================================================
-- 8. Fuel-Bounded Partial Weakest Precondition (`PWPn` / `PartialTripleN`)
-- =============================================================================

/--
  Fuel-bounded partial weakest precondition: `Q ctrl st'` holds for every
  non-trapping execution of `instrs` with fuel `f ≤ n`.
  Satisfies `PWP env instrs st Q ↔ ∀ n, PWPn env n instrs st Q`, while enabling
  mutual-recursion induction via strict fuel decrement (`n + 1 → n`) on `.call`.
-/
def PWPn (env : ModuleEnv) (n : Nat) (instrs : List Instr) (st : ByteState) (Q : CtrlPred) : Prop :=
  ∀ f, f ≤ n → ∀ c st', byteEvalInstrs env f instrs st = .ok c st' → Q c st'

/-- Fuel-bounded partial-correctness Hoare triple. -/
def PartialTripleN (env : ModuleEnv) (n : Nat) (P : StatePred) (instrs : List Instr) (Q : CtrlPred) : Prop :=
  ∀ st, P st → PWPn env n instrs st Q

theorem pwpn_zero (env : ModuleEnv) (is : List Instr) (st : ByteState) (Q : CtrlPred) :
    PWPn env 0 is st Q :=
  fun f hf _ _ hev => by have := Nat.eq_zero_of_le_zero hf; subst this; cases hev

theorem pwpn_mono {env is st Q} {m n : Nat} (hle : m ≤ n) (h : PWPn env n is st Q) :
    PWPn env m is st Q :=
  fun f hf => h f (Nat.le_trans hf hle)

theorem pwp_to_pwpn {env is st Q} (h : PWP env is st Q) (n : Nat) :
    PWPn env n is st Q :=
  fun f _ => h f

theorem PWP.toPWPn {env is st Q} (h : PWP env is st Q) (n : Nat) :
    PWPn env n is st Q :=
  pwp_to_pwpn h n

theorem WasmWP.toPWPn {env is st Q} (h : WasmWP env is st Q) (n : Nat) :
    PWPn env n is st Q :=
  pwp_to_pwpn h.toPWP n

theorem pwp_iff_forall_pwpn {env is st Q} :
    PWP env is st Q ↔ ∀ n : Nat, PWPn env n is st Q :=
  ⟨fun h n => pwp_to_pwpn h n, fun h f => h f f (Nat.le_refl f)⟩

theorem pwpn_conseq {env n is st} {Q1 Q2 : CtrlPred}
    (h : PWPn env n is st Q1) (himp : ∀ c st', Q1 c st' → Q2 c st') :
    PWPn env n is st Q2 :=
  fun f hf c st' hev => himp c st' (h f hf c st' hev)

theorem PWPn.weaken {env n is st} {Q1 Q2 : CtrlPred}
    (h : PWPn env n is st Q1) (himp : ∀ c st', Q1 c st' → Q2 c st') :
    PWPn env n is st Q2 :=
  pwpn_conseq h himp

theorem partialN_conseq {env n} {P1 P2 : StatePred} {is : List Instr} {Q1 Q2 : CtrlPred}
    (hpre : ∀ st, P1 st → P2 st)
    (htriple : PartialTripleN env n P2 is Q1)
    (hpost : ∀ c st', Q1 c st' → Q2 c st') :
    PartialTripleN env n P1 is Q2 :=
  fun st hp => pwpn_conseq (htriple st (hpre st hp)) hpost

theorem partialN_conseq_pre {env n} {P1 P2 : StatePred} {is : List Instr} {Q : CtrlPred}
    (hpre : ∀ st, P1 st → P2 st) (htriple : PartialTripleN env n P2 is Q) :
    PartialTripleN env n P1 is Q :=
  partialN_conseq hpre htriple (fun _ _ h => h)

theorem partialN_conseq_post {env n} {P : StatePred} {is : List Instr} {Q1 Q2 : CtrlPred}
    (htriple : PartialTripleN env n P is Q1) (hpost : ∀ c st', Q1 c st' → Q2 c st') :
    PartialTripleN env n P is Q2 :=
  partialN_conseq (fun _ h => h) htriple hpost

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
      rw [hev] at hexec; cases c with
      | br _ => cases hexec
      | normal | ret =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hexec; obtain ⟨rfl, rfl, rfl⟩ := hexec
        exact ⟨_, st', by simp, rfl, rfl, rfl, hp f f (Nat.le_refl f) _ st' hev⟩

theorem pwpn_nil {env n st Q} (h : Q .normal st) : PWPn env n [] st Q := by
  intro fuel _ c st' hev
  cases fuel with
  | zero => cases hev
  | succ _ =>
    simp only [byteEvalInstrs, ByteEvalResult.ok.injEq] at hev
    obtain ⟨rfl, rfl⟩ := hev; exact h

theorem pwpn_seq {env n is1 is2 st} {Q : CtrlPred}
    (h : PWPn env n is1 st (fun c st1 =>
      match c with
      | .normal => PWPn env n is2 st1 Q
      | .br d => Q (.br d) st1
      | .ret => Q .ret st1)) :
    PWPn env n (is1 ++ is2) st Q := by
  induction is1 generalizing st n with
  | nil =>
    intro fuel hle c st' hev
    cases fuel with
    | zero => cases hev
    | succ f =>
      exact h 1 (by omega) .normal st rfl (f + 1) hle c st' hev
  | cons i rest ih =>
    intro fuel hle c st' hev
    cases fuel with
    | zero => cases hev
    | succ f =>
      simp only [List.cons_append, byteEvalInstrs] at hev
      cases h1 : byteEvalInstr env f i st with
      | trap _ => rw [h1] at hev; cases hev
      | ok c1 st1 =>
        rw [h1] at hev
        cases c1 with
        | normal =>
          have hRest : PWPn env f rest st1 (fun c st2 =>
              match c with
              | .normal => PWPn env f is2 st2 Q
              | .br d => Q (.br d) st2
              | .ret => Q .ret st2) := by
            intro fuel2 hle2 c2 st2 hev2
            have hMono2 := byteEvalInstrs_mono hev2 hle2
            have hq := h (f + 1) hle c2 st2 (by simp only [byteEvalInstrs, h1, hMono2])
            cases c2 with
            | normal => exact pwpn_mono (by omega) hq
            | br _ => exact hq
            | ret => exact hq
          exact ih hRest f (Nat.le_refl f) c st' hev
        | br d =>
          cases hev
          exact h (f + 1) hle (.br d) st' (by simp only [byteEvalInstrs, h1])
        | ret =>
          cases hev
          exact h (f + 1) hle .ret st' (by simp only [byteEvalInstrs, h1])

/-- Generic 1-step normal `PWPn` helper: preserves the exact fuel bound `n`. -/
theorem pwpn_step_normal {env n i is st st' Q}
    (hstep : ∀ f, byteEvalInstr env (f + 1) i st = .ok .normal st')
    (hcont : PWPn env n is st' Q) :
    PWPn env n (i :: is) st Q := by
  intro fuel hle c stFinal hev
  cases fuel with
  | zero => cases hev
  | succ f =>
    cases f with
    | zero => cases hev
    | succ f' =>
      simp only [byteEvalInstrs, hstep f'] at hev
      exact hcont (f' + 1) (by omega) c stFinal hev

theorem pwpn_unreachable {env n is st Q} : PWPn env n (.unreachable :: is) st Q := by
  intro fuel _ c st' hev
  cases fuel with
  | zero => cases hev
  | succ f =>
    cases f with
    | zero => cases hev
    | succ _ => cases hev

-- Straight-Line `PWPn` Rules

theorem pwpn_nop {env n is st Q} (h : PWPn env n is st Q) :
    PWPn env n (.nop :: is) st Q :=
  pwpn_step_normal (fun _ => rfl) h

theorem pwpn_drop {env n is locals globals mem v rest Q}
    (h : PWPn env n is ⟨locals, globals, mem, rest⟩ Q) :
    PWPn env n (.drop :: is) ⟨locals, globals, mem, v :: rest⟩ Q :=
  pwpn_step_normal (fun _ => rfl) h

theorem pwpn_select {env n is locals globals mem c v2 v1 rest Q}
    (h : PWPn env n is ⟨locals, globals, mem, (if c != 0 then v1 else v2) :: rest⟩ Q) :
    PWPn env n (.select :: is) ⟨locals, globals, mem, c :: v2 :: v1 :: rest⟩ Q :=
  pwpn_step_normal (fun _ => rfl) h

theorem pwpn_i32Const {env n v is locals globals mem stack Q}
    (h : PWPn env n is ⟨locals, globals, mem, v :: stack⟩ Q) :
    PWPn env n (.i32Const v :: is) ⟨locals, globals, mem, stack⟩ Q :=
  pwpn_step_normal (fun _ => rfl) h

theorem pwpn_localGet {env n idx is locals globals mem stack Q}
    (h : PWPn env n is ⟨locals, globals, mem, locals idx :: stack⟩ Q) :
    PWPn env n (.localGet idx :: is) ⟨locals, globals, mem, stack⟩ Q :=
  pwpn_step_normal (fun _ => rfl) h

theorem pwpn_localSet {env n idx is locals globals mem v rest Q}
    (h : PWPn env n is ⟨setAt locals idx v, globals, mem, rest⟩ Q) :
    PWPn env n (.localSet idx :: is) ⟨locals, globals, mem, v :: rest⟩ Q :=
  pwpn_step_normal (fun _ => rfl) h

theorem pwpn_localTee {env n idx is locals globals mem v rest Q}
    (h : PWPn env n is ⟨setAt locals idx v, globals, mem, v :: rest⟩ Q) :
    PWPn env n (.localTee idx :: is) ⟨locals, globals, mem, v :: rest⟩ Q :=
  pwpn_step_normal (fun _ => rfl) h

theorem pwpn_globalGet {env n idx is locals globals mem stack Q}
    (h : PWPn env n is ⟨locals, globals, mem, globals idx :: stack⟩ Q) :
    PWPn env n (.globalGet idx :: is) ⟨locals, globals, mem, stack⟩ Q :=
  pwpn_step_normal (fun _ => rfl) h

theorem pwpn_globalSet {env n idx is locals globals mem v rest Q}
    (h : PWPn env n is ⟨locals, setAt globals idx v, mem, rest⟩ Q) :
    PWPn env n (.globalSet idx :: is) ⟨locals, globals, mem, v :: rest⟩ Q :=
  pwpn_step_normal (fun _ => rfl) h

-- Unary & Binary i32 `PWPn` Rules

theorem pwpn_i32Eqz {env n is locals globals mem a rest Q}
    (h : PWPn env n is ⟨locals, globals, mem, boolToU32 (a == 0) :: rest⟩ Q) :
    PWPn env n (.i32Eqz :: is) ⟨locals, globals, mem, a :: rest⟩ Q :=
  pwpn_step_normal (fun _ => rfl) h

theorem pwpn_i32Eq {env n is locals globals mem b a rest Q}
    (h : PWPn env n is ⟨locals, globals, mem, boolToU32 (a == b) :: rest⟩ Q) :
    PWPn env n (.i32Eq :: is) ⟨locals, globals, mem, b :: a :: rest⟩ Q :=
  pwpn_step_normal (fun _ => rfl) h

theorem pwpn_i32Ne {env n is locals globals mem b a rest Q}
    (h : PWPn env n is ⟨locals, globals, mem, boolToU32 (a != b) :: rest⟩ Q) :
    PWPn env n (.i32Ne :: is) ⟨locals, globals, mem, b :: a :: rest⟩ Q :=
  pwpn_step_normal (fun _ => rfl) h

theorem pwpn_i32LtS {env n is locals globals mem b a rest Q}
    (h : PWPn env n is ⟨locals, globals, mem, boolToU32 (decide (toInt32 a < toInt32 b)) :: rest⟩ Q) :
    PWPn env n (.i32LtS :: is) ⟨locals, globals, mem, b :: a :: rest⟩ Q :=
  pwpn_step_normal (fun _ => rfl) h

theorem pwpn_i32LtU {env n is locals globals mem b a rest Q}
    (h : PWPn env n is ⟨locals, globals, mem, boolToU32 (a < b) :: rest⟩ Q) :
    PWPn env n (.i32LtU :: is) ⟨locals, globals, mem, b :: a :: rest⟩ Q :=
  pwpn_step_normal (fun _ => rfl) h

theorem pwpn_i32GtS {env n is locals globals mem b a rest Q}
    (h : PWPn env n is ⟨locals, globals, mem, boolToU32 (decide (toInt32 b < toInt32 a)) :: rest⟩ Q) :
    PWPn env n (.i32GtS :: is) ⟨locals, globals, mem, b :: a :: rest⟩ Q :=
  pwpn_step_normal (fun _ => rfl) h

theorem pwpn_i32GtU {env n is locals globals mem b a rest Q}
    (h : PWPn env n is ⟨locals, globals, mem, boolToU32 (b < a) :: rest⟩ Q) :
    PWPn env n (.i32GtU :: is) ⟨locals, globals, mem, b :: a :: rest⟩ Q :=
  pwpn_step_normal (fun _ => rfl) h

theorem pwpn_i32LeS {env n is locals globals mem b a rest Q}
    (h : PWPn env n is ⟨locals, globals, mem, boolToU32 (decide (toInt32 a ≤ toInt32 b)) :: rest⟩ Q) :
    PWPn env n (.i32LeS :: is) ⟨locals, globals, mem, b :: a :: rest⟩ Q :=
  pwpn_step_normal (fun _ => rfl) h

theorem pwpn_i32LeU {env n is locals globals mem b a rest Q}
    (h : PWPn env n is ⟨locals, globals, mem, boolToU32 (a ≤ b) :: rest⟩ Q) :
    PWPn env n (.i32LeU :: is) ⟨locals, globals, mem, b :: a :: rest⟩ Q :=
  pwpn_step_normal (fun _ => rfl) h

theorem pwpn_i32GeS {env n is locals globals mem b a rest Q}
    (h : PWPn env n is ⟨locals, globals, mem, boolToU32 (decide (toInt32 b ≤ toInt32 a)) :: rest⟩ Q) :
    PWPn env n (.i32GeS :: is) ⟨locals, globals, mem, b :: a :: rest⟩ Q :=
  pwpn_step_normal (fun _ => rfl) h

theorem pwpn_i32GeU {env n is locals globals mem b a rest Q}
    (h : PWPn env n is ⟨locals, globals, mem, boolToU32 (b ≤ a) :: rest⟩ Q) :
    PWPn env n (.i32GeU :: is) ⟨locals, globals, mem, b :: a :: rest⟩ Q :=
  pwpn_step_normal (fun _ => rfl) h

theorem pwpn_i32Add {env n is locals globals mem b a rest Q}
    (h : PWPn env n is ⟨locals, globals, mem, (a + b) :: rest⟩ Q) :
    PWPn env n (.i32Add :: is) ⟨locals, globals, mem, b :: a :: rest⟩ Q :=
  pwpn_step_normal (fun _ => rfl) h

theorem pwpn_i32Sub {env n is locals globals mem b a rest Q}
    (h : PWPn env n is ⟨locals, globals, mem, (a - b) :: rest⟩ Q) :
    PWPn env n (.i32Sub :: is) ⟨locals, globals, mem, b :: a :: rest⟩ Q :=
  pwpn_step_normal (fun _ => rfl) h

theorem pwpn_i32Mul {env n is locals globals mem b a rest Q}
    (h : PWPn env n is ⟨locals, globals, mem, (a * b) :: rest⟩ Q) :
    PWPn env n (.i32Mul :: is) ⟨locals, globals, mem, b :: a :: rest⟩ Q :=
  pwpn_step_normal (fun _ => rfl) h

theorem pwpn_i32And {env n is locals globals mem b a rest Q}
    (h : PWPn env n is ⟨locals, globals, mem, (a &&& b) :: rest⟩ Q) :
    PWPn env n (.i32And :: is) ⟨locals, globals, mem, b :: a :: rest⟩ Q :=
  pwpn_step_normal (fun _ => rfl) h

theorem pwpn_i32Or {env n is locals globals mem b a rest Q}
    (h : PWPn env n is ⟨locals, globals, mem, (a ||| b) :: rest⟩ Q) :
    PWPn env n (.i32Or :: is) ⟨locals, globals, mem, b :: a :: rest⟩ Q :=
  pwpn_step_normal (fun _ => rfl) h

theorem pwpn_i32Xor {env n is locals globals mem b a rest Q}
    (h : PWPn env n is ⟨locals, globals, mem, (a ^^^ b) :: rest⟩ Q) :
    PWPn env n (.i32Xor :: is) ⟨locals, globals, mem, b :: a :: rest⟩ Q :=
  pwpn_step_normal (fun _ => rfl) h

theorem pwpn_i32Shl {env n is locals globals mem} {b a : UInt32} {rest Q}
    (h : PWPn env n is ⟨locals, globals, mem, (a <<< (b &&& 31)) :: rest⟩ Q) :
    PWPn env n (.i32Shl :: is) ⟨locals, globals, mem, b :: a :: rest⟩ Q :=
  pwpn_step_normal (fun _ => rfl) h

theorem pwpn_i32ShrS {env n is locals globals mem} {b a : UInt32} {rest Q}
    (h : PWPn env n is
      ⟨locals, globals, mem, UInt32.ofBitVec (BitVec.sshiftRight a.toBitVec (b &&& 31).toNat) :: rest⟩ Q) :
    PWPn env n (.i32ShrS :: is) ⟨locals, globals, mem, b :: a :: rest⟩ Q :=
  pwpn_step_normal (fun _ => rfl) h

theorem pwpn_i32ShrU {env n is locals globals mem} {b a : UInt32} {rest Q}
    (h : PWPn env n is ⟨locals, globals, mem, (a >>> (b &&& 31)) :: rest⟩ Q) :
    PWPn env n (.i32ShrU :: is) ⟨locals, globals, mem, b :: a :: rest⟩ Q :=
  pwpn_step_normal (fun _ => rfl) h

-- i64 `PWPn` Rules

theorem pwpn_i64Const {env n v is locals globals mem stk Q}
    (h : PWPn env n is ⟨locals, globals, mem, u64Lo v :: u64Hi v :: stk⟩ Q) :
    PWPn env n (.i64Const v :: is) ⟨locals, globals, mem, stk⟩ Q :=
  pwpn_step_normal (fun _ => rfl) h

theorem pwpn_i64ExtendI32U {env n is locals globals mem a rest Q}
    (h : PWPn env n is ⟨locals, globals, mem, a :: (0 : UInt32) :: rest⟩ Q) :
    PWPn env n (.i64ExtendI32U :: is) ⟨locals, globals, mem, a :: rest⟩ Q :=
  pwpn_step_normal (fun _ => rfl) h

theorem pwpn_i64Or {env n is locals globals mem bLo bHi aLo aHi rest Q}
    (h : PWPn env n is ⟨locals, globals, mem, (aLo ||| bLo) :: (aHi ||| bHi) :: rest⟩ Q) :
    PWPn env n (.i64Or :: is) ⟨locals, globals, mem, bLo :: bHi :: aLo :: aHi :: rest⟩ Q :=
  pwpn_step_normal (fun _ => rfl) h

theorem pwpn_i64Shl {env n is locals globals mem bLo bHi aLo aHi rest Q}
    (h : PWPn env n is ⟨locals, globals, mem,
      u64Lo (u64OfHalves aLo aHi <<< (u64OfHalves bLo bHi &&& 63)) ::
      u64Hi (u64OfHalves aLo aHi <<< (u64OfHalves bLo bHi &&& 63)) :: rest⟩ Q) :
    PWPn env n (.i64Shl :: is) ⟨locals, globals, mem, bLo :: bHi :: aLo :: aHi :: rest⟩ Q :=
  pwpn_step_normal (fun _ => rfl) h

theorem pwpn_i64Eq {env n is locals globals mem bLo bHi aLo aHi rest Q}
    (h : PWPn env n is ⟨locals, globals, mem, boolToU32 (aLo == bLo && aHi == bHi) :: rest⟩ Q) :
    PWPn env n (.i64Eq :: is) ⟨locals, globals, mem, bLo :: bHi :: aLo :: aHi :: rest⟩ Q :=
  pwpn_step_normal (fun _ => rfl) h

theorem pwpn_i64Ne {env n is locals globals mem bLo bHi aLo aHi rest Q}
    (h : PWPn env n is ⟨locals, globals, mem, boolToU32 (aLo != bLo || aHi != bHi) :: rest⟩ Q) :
    PWPn env n (.i64Ne :: is) ⟨locals, globals, mem, bLo :: bHi :: aLo :: aHi :: rest⟩ Q :=
  pwpn_step_normal (fun _ => rfl) h

-- Trap-Eliminating Memory `PWPn` Rules

theorem pwpn_i32Load {env n align off is locals globals mem base rest Q}
    (h : ∀ ea, effectiveAddr base off = some ea →
      ea.toNat + 4 ≤ mem.sizeBytes →
      PWPn env n is ⟨locals, globals, mem, mem.read32 ea :: rest⟩ Q) :
    PWPn env n (.i32Load align off :: is) ⟨locals, globals, mem, base :: rest⟩ Q := by
  intro fuel hle c st' hev
  cases fuel with
  | zero => cases hev
  | succ f =>
    cases f with
    | zero => cases hev
    | succ f' =>
      simp only [byteEvalInstrs, byteEvalInstr] at hev
      cases heff : effectiveAddr base off with
      | none => rw [heff] at hev; cases hev
      | some ea =>
        rw [heff] at hev
        cases hbd : mem.inBounds32 ea with
        | false => simp only [ByteMem.load32, hbd, Bool.false_eq_true, ↓reduceIte] at hev; cases hev
        | true =>
          simp only [ByteMem.load32, hbd, ↓reduceIte] at hev
          have hleN : ea.toNat + 4 ≤ mem.sizeBytes := by
            unfold ByteMem.inBounds32 at hbd; exact decide_eq_true_eq.mp hbd
          exact h ea heff hleN (f' + 1) (by omega) c st' hev

theorem pwpn_i32Load0 {env n align is locals globals mem base rest Q}
    (h : base.toNat + 4 ≤ mem.sizeBytes →
      PWPn env n is ⟨locals, globals, mem, mem.read32 base :: rest⟩ Q) :
    PWPn env n (.i32Load align 0 :: is) ⟨locals, globals, mem, base :: rest⟩ Q :=
  pwpn_i32Load (fun ea heff hle => by rw [effectiveAddr_zero] at heff; cases heff; exact h hle)

theorem pwpn_i32Load_add {env n align off is locals globals mem base rest Q}
    (h : base.toNat + off.toNat < 2 ^ 32 →
      base.toNat + off.toNat + 4 ≤ mem.sizeBytes →
      PWPn env n is ⟨locals, globals, mem, mem.read32 (base + off) :: rest⟩ Q) :
    PWPn env n (.i32Load align off :: is) ⟨locals, globals, mem, base :: rest⟩ Q :=
  pwpn_i32Load (fun ea heff hle => by
    obtain ⟨hnw, rfl, hsum⟩ := effectiveAddr_eq_some heff; rw [hsum] at hle; exact h hnw hle)

theorem pwpn_i32Load8U {env n align off is locals globals mem base rest Q}
    (h : ∀ ea, effectiveAddr base off = some ea →
      ea.toNat + 1 ≤ mem.sizeBytes →
      PWPn env n is ⟨locals, globals, mem, (mem.read8 ea).toUInt32 :: rest⟩ Q) :
    PWPn env n (.i32Load8U align off :: is) ⟨locals, globals, mem, base :: rest⟩ Q := by
  intro fuel hle c st' hev
  cases fuel with
  | zero => cases hev
  | succ f =>
    cases f with
    | zero => cases hev
    | succ f' =>
      simp only [byteEvalInstrs, byteEvalInstr] at hev
      cases heff : effectiveAddr base off with
      | none => rw [heff] at hev; cases hev
      | some ea =>
        rw [heff] at hev
        cases hbd : mem.inBounds8 ea with
        | false => simp only [ByteMem.load8U, hbd, Bool.false_eq_true, ↓reduceIte] at hev; cases hev
        | true =>
          simp only [ByteMem.load8U, hbd, ↓reduceIte] at hev
          have hleN : ea.toNat + 1 ≤ mem.sizeBytes := by
            unfold ByteMem.inBounds8 at hbd; exact decide_eq_true_eq.mp hbd
          exact h ea heff hleN (f' + 1) (by omega) c st' hev

theorem pwpn_i32Load8U0 {env n align is locals globals mem base rest Q}
    (h : base.toNat + 1 ≤ mem.sizeBytes →
      PWPn env n is ⟨locals, globals, mem, (mem.read8 base).toUInt32 :: rest⟩ Q) :
    PWPn env n (.i32Load8U align 0 :: is) ⟨locals, globals, mem, base :: rest⟩ Q :=
  pwpn_i32Load8U (fun ea heff hle => by rw [effectiveAddr_zero] at heff; cases heff; exact h hle)

theorem pwpn_i32Load8U_add {env n align off is locals globals mem base rest Q}
    (h : base.toNat + off.toNat < 2 ^ 32 →
      base.toNat + off.toNat + 1 ≤ mem.sizeBytes →
      PWPn env n is ⟨locals, globals, mem, (mem.read8 (base + off)).toUInt32 :: rest⟩ Q) :
    PWPn env n (.i32Load8U align off :: is) ⟨locals, globals, mem, base :: rest⟩ Q :=
  pwpn_i32Load8U (fun ea heff hle => by
    obtain ⟨hnw, rfl, hsum⟩ := effectiveAddr_eq_some heff; rw [hsum] at hle; exact h hnw hle)

theorem pwpn_i32Store {env n align off is locals globals mem val base rest Q}
    (h : ∀ ea, effectiveAddr base off = some ea →
      ea.toNat + 4 ≤ mem.sizeBytes →
      ∀ m', mem.store32 ea val = some m' →
      PWPn env n is ⟨locals, globals, m', rest⟩ Q) :
    PWPn env n (.i32Store align off :: is) ⟨locals, globals, mem, val :: base :: rest⟩ Q := by
  intro fuel hle c st' hev
  cases fuel with
  | zero => cases hev
  | succ f =>
    cases f with
    | zero => cases hev
    | succ f' =>
      simp only [byteEvalInstrs, byteEvalInstr] at hev
      cases heff : effectiveAddr base off with
      | none => rw [heff] at hev; cases hev
      | some ea =>
        rw [heff] at hev; dsimp only at hev
        cases hst : mem.store32 ea val with
        | none => rw [hst] at hev; cases hev
        | some m' =>
          rw [hst] at hev
          have hleN : ea.toNat + 4 ≤ mem.sizeBytes := by
            unfold ByteMem.store32 ByteMem.inBounds32 at hst
            split at hst
            · rename_i hdec; exact decide_eq_true_eq.mp hdec
            · cases hst
          exact h ea heff hleN m' hst (f' + 1) (by omega) c st' hev

theorem pwpn_i32Store0 {env n align is locals globals mem val base rest Q}
    (h : base.toNat + 4 ≤ mem.sizeBytes →
      ∀ m', mem.store32 base val = some m' →
      PWPn env n is ⟨locals, globals, m', rest⟩ Q) :
    PWPn env n (.i32Store align 0 :: is) ⟨locals, globals, mem, val :: base :: rest⟩ Q :=
  pwpn_i32Store (fun ea heff hle m' hm' => by
    rw [effectiveAddr_zero] at heff; cases heff; exact h hle m' hm')

theorem pwpn_i32Store_add {env n align off is locals globals mem val base rest Q}
    (h : base.toNat + off.toNat < 2 ^ 32 →
      base.toNat + off.toNat + 4 ≤ mem.sizeBytes →
      ∀ m', mem.store32 (base + off) val = some m' →
      PWPn env n is ⟨locals, globals, m', rest⟩ Q) :
    PWPn env n (.i32Store align off :: is) ⟨locals, globals, mem, val :: base :: rest⟩ Q :=
  pwpn_i32Store (fun ea heff hle m' hm' => by
    obtain ⟨hnw, rfl, hsum⟩ := effectiveAddr_eq_some heff; rw [hsum] at hle; exact h hnw hle m' hm')

theorem pwpn_i32Store_raw {env n align off is locals globals mem val base rest Q}
    (h : ∀ ea, effectiveAddr base off = some ea →
      ea.toNat + 4 ≤ mem.sizeBytes →
      PWPn env n is ⟨locals, globals, write32Raw mem ea val, rest⟩ Q) :
    PWPn env n (.i32Store align off :: is) ⟨locals, globals, mem, val :: base :: rest⟩ Q :=
  pwpn_i32Store (fun ea heff hle m' hm' => by
    rw [store32_eq_some_write32Raw hle] at hm'; cases hm'; exact h ea heff hle)

theorem pwpn_i32Store_raw_let {env n align off is locals globals mem val base rest Q}
    (h : ∀ ea, effectiveAddr base off = some ea →
      ea.toNat + 4 ≤ mem.sizeBytes →
      let m' := write32Raw mem ea val
      m'.sizeBytes = mem.sizeBytes →
      PWPn env n is ⟨locals, globals, m', rest⟩ Q) :
    PWPn env n (.i32Store align off :: is) ⟨locals, globals, mem, val :: base :: rest⟩ Q :=
  pwpn_i32Store_raw (fun ea heff hle => h ea heff hle rfl)

theorem pwpn_i32Store0_raw {env n align is locals globals mem val base rest Q}
    (h : base.toNat + 4 ≤ mem.sizeBytes →
      PWPn env n is ⟨locals, globals, write32Raw mem base val, rest⟩ Q) :
    PWPn env n (.i32Store align 0 :: is) ⟨locals, globals, mem, val :: base :: rest⟩ Q :=
  pwpn_i32Store_raw (fun ea heff hle => by rw [effectiveAddr_zero] at heff; cases heff; exact h hle)

theorem pwpn_i32Store0_raw_let {env n align is locals globals mem val base rest Q}
    (h : base.toNat + 4 ≤ mem.sizeBytes →
      let m' := write32Raw mem base val
      m'.sizeBytes = mem.sizeBytes →
      PWPn env n is ⟨locals, globals, m', rest⟩ Q) :
    PWPn env n (.i32Store align 0 :: is) ⟨locals, globals, mem, val :: base :: rest⟩ Q :=
  pwpn_i32Store0_raw (fun hle => h hle rfl)

theorem pwpn_i32Store_raw_add {env n align off is locals globals mem val base rest Q}
    (h : base.toNat + off.toNat < 2 ^ 32 →
      base.toNat + off.toNat + 4 ≤ mem.sizeBytes →
      PWPn env n is ⟨locals, globals, write32Raw mem (base + off) val, rest⟩ Q) :
    PWPn env n (.i32Store align off :: is) ⟨locals, globals, mem, val :: base :: rest⟩ Q :=
  pwpn_i32Store_raw (fun ea heff hle => by
    obtain ⟨hnw, rfl, hsum⟩ := effectiveAddr_eq_some heff; rw [hsum] at hle; exact h hnw hle)

theorem pwpn_i32Store_raw_add_let {env n align off is locals globals mem val base rest Q}
    (h : base.toNat + off.toNat < 2 ^ 32 →
      base.toNat + off.toNat + 4 ≤ mem.sizeBytes →
      let m' := write32Raw mem (base + off) val
      m'.sizeBytes = mem.sizeBytes →
      PWPn env n is ⟨locals, globals, m', rest⟩ Q) :
    PWPn env n (.i32Store align off :: is) ⟨locals, globals, mem, val :: base :: rest⟩ Q :=
  pwpn_i32Store_raw_add (fun hnw hle => h hnw hle rfl)

theorem pwpn_i32Store8 {env n align off is locals globals mem val base rest Q}
    (h : ∀ ea, effectiveAddr base off = some ea →
      ea.toNat + 1 ≤ mem.sizeBytes →
      ∀ m', mem.store8 ea val = some m' →
      PWPn env n is ⟨locals, globals, m', rest⟩ Q) :
    PWPn env n (.i32Store8 align off :: is) ⟨locals, globals, mem, val :: base :: rest⟩ Q := by
  intro fuel hle c st' hev
  cases fuel with
  | zero => cases hev
  | succ f =>
    cases f with
    | zero => cases hev
    | succ f' =>
      simp only [byteEvalInstrs, byteEvalInstr] at hev
      cases heff : effectiveAddr base off with
      | none => rw [heff] at hev; cases hev
      | some ea =>
        rw [heff] at hev; dsimp only at hev
        cases hst : mem.store8 ea val with
        | none => rw [hst] at hev; cases hev
        | some m' =>
          rw [hst] at hev
          have hleN : ea.toNat + 1 ≤ mem.sizeBytes := by
            unfold ByteMem.store8 ByteMem.inBounds8 at hst
            split at hst
            · rename_i hdec; exact decide_eq_true_eq.mp hdec
            · cases hst
          exact h ea heff hleN m' hst (f' + 1) (by omega) c st' hev

theorem pwpn_i32Store8_0 {env n align is locals globals mem val base rest Q}
    (h : base.toNat + 1 ≤ mem.sizeBytes →
      ∀ m', mem.store8 base val = some m' →
      PWPn env n is ⟨locals, globals, m', rest⟩ Q) :
    PWPn env n (.i32Store8 align 0 :: is) ⟨locals, globals, mem, val :: base :: rest⟩ Q :=
  pwpn_i32Store8 (fun ea heff hle m' hm' => by
    rw [effectiveAddr_zero] at heff; cases heff; exact h hle m' hm')

theorem pwpn_i32Store8_add {env n align off is locals globals mem val base rest Q}
    (h : base.toNat + off.toNat < 2 ^ 32 →
      base.toNat + off.toNat + 1 ≤ mem.sizeBytes →
      ∀ m', mem.store8 (base + off) val = some m' →
      PWPn env n is ⟨locals, globals, m', rest⟩ Q) :
    PWPn env n (.i32Store8 align off :: is) ⟨locals, globals, mem, val :: base :: rest⟩ Q :=
  pwpn_i32Store8 (fun ea heff hle m' hm' => by
    obtain ⟨hnw, rfl, hsum⟩ := effectiveAddr_eq_some heff; rw [hsum] at hle; exact h hnw hle m' hm')

theorem pwpn_i32Store8_raw {env n align off is locals globals mem val base rest Q}
    (h : ∀ ea, effectiveAddr base off = some ea →
      ea.toNat + 1 ≤ mem.sizeBytes →
      PWPn env n is ⟨locals, globals, write8Raw mem ea val, rest⟩ Q) :
    PWPn env n (.i32Store8 align off :: is) ⟨locals, globals, mem, val :: base :: rest⟩ Q :=
  pwpn_i32Store8 (fun ea heff hle m' hm' => by
    rw [store8_eq_some_write8Raw hle] at hm'; cases hm'; exact h ea heff hle)

theorem pwpn_i32Store8_raw_let {env n align off is locals globals mem val base rest Q}
    (h : ∀ ea, effectiveAddr base off = some ea →
      ea.toNat + 1 ≤ mem.sizeBytes →
      let m' := write8Raw mem ea val
      m'.sizeBytes = mem.sizeBytes →
      PWPn env n is ⟨locals, globals, m', rest⟩ Q) :
    PWPn env n (.i32Store8 align off :: is) ⟨locals, globals, mem, val :: base :: rest⟩ Q :=
  pwpn_i32Store8_raw (fun ea heff hle => h ea heff hle rfl)

theorem pwpn_i32Store8_0_raw {env n align is locals globals mem val base rest Q}
    (h : base.toNat + 1 ≤ mem.sizeBytes →
      PWPn env n is ⟨locals, globals, write8Raw mem base val, rest⟩ Q) :
    PWPn env n (.i32Store8 align 0 :: is) ⟨locals, globals, mem, val :: base :: rest⟩ Q :=
  pwpn_i32Store8_raw (fun ea heff hle => by rw [effectiveAddr_zero] at heff; cases heff; exact h hle)

theorem pwpn_i32Store8_0_raw_let {env n align is locals globals mem val base rest Q}
    (h : base.toNat + 1 ≤ mem.sizeBytes →
      let m' := write8Raw mem base val
      m'.sizeBytes = mem.sizeBytes →
      PWPn env n is ⟨locals, globals, m', rest⟩ Q) :
    PWPn env n (.i32Store8 align 0 :: is) ⟨locals, globals, mem, val :: base :: rest⟩ Q :=
  pwpn_i32Store8_0_raw (fun hle => h hle rfl)

theorem pwpn_i32Store8_raw_add {env n align off is locals globals mem val base rest Q}
    (h : base.toNat + off.toNat < 2 ^ 32 →
      base.toNat + off.toNat + 1 ≤ mem.sizeBytes →
      PWPn env n is ⟨locals, globals, write8Raw mem (base + off) val, rest⟩ Q) :
    PWPn env n (.i32Store8 align off :: is) ⟨locals, globals, mem, val :: base :: rest⟩ Q :=
  pwpn_i32Store8_raw (fun ea heff hle => by
    obtain ⟨hnw, rfl, hsum⟩ := effectiveAddr_eq_some heff; rw [hsum] at hle; exact h hnw hle)

theorem pwpn_i32Store8_raw_add_let {env n align off is locals globals mem val base rest Q}
    (h : base.toNat + off.toNat < 2 ^ 32 →
      base.toNat + off.toNat + 1 ≤ mem.sizeBytes →
      let m' := write8Raw mem (base + off) val
      m'.sizeBytes = mem.sizeBytes →
      PWPn env n is ⟨locals, globals, m', rest⟩ Q) :
    PWPn env n (.i32Store8 align off :: is) ⟨locals, globals, mem, val :: base :: rest⟩ Q :=
  pwpn_i32Store8_raw_add (fun hnw hle => h hnw hle rfl)

theorem pwpn_i64Load {env n align off is locals globals mem base rest Q}
    (h : ∀ ea, effectiveAddr base off = some ea →
      ea.toNat + 8 ≤ mem.sizeBytes →
      PWPn env n is ⟨locals, globals, mem, u64Lo (mem.read64 ea) :: u64Hi (mem.read64 ea) :: rest⟩ Q) :
    PWPn env n (.i64Load align off :: is) ⟨locals, globals, mem, base :: rest⟩ Q := by
  intro fuel hle c st' hev
  cases fuel with
  | zero => cases hev
  | succ f =>
    cases f with
    | zero => cases hev
    | succ f' =>
      simp only [byteEvalInstrs, byteEvalInstr] at hev
      cases heff : effectiveAddr base off with
      | none => rw [heff] at hev; cases hev
      | some ea =>
        rw [heff] at hev
        cases hbd : mem.inBounds64 ea with
        | false => simp only [ByteMem.load64, hbd, Bool.false_eq_true, ↓reduceIte] at hev; cases hev
        | true =>
          simp only [ByteMem.load64, hbd, ↓reduceIte] at hev
          have hleN : ea.toNat + 8 ≤ mem.sizeBytes := by
            unfold ByteMem.inBounds64 at hbd; exact decide_eq_true_eq.mp hbd
          exact h ea heff hleN (f' + 1) (by omega) c st' hev

theorem pwpn_i64Store {env n align off is locals globals mem lo hi base rest Q}
    (h : ∀ ea, effectiveAddr base off = some ea →
      ea.toNat + 8 ≤ mem.sizeBytes →
      ∀ m', mem.store64 ea (u64OfHalves lo hi) = some m' →
      PWPn env n is ⟨locals, globals, m', rest⟩ Q) :
    PWPn env n (.i64Store align off :: is) ⟨locals, globals, mem, lo :: hi :: base :: rest⟩ Q := by
  intro fuel hle c st' hev
  cases fuel with
  | zero => cases hev
  | succ f =>
    cases f with
    | zero => cases hev
    | succ f' =>
      simp only [byteEvalInstrs, byteEvalInstr] at hev
      cases heff : effectiveAddr base off with
      | none => rw [heff] at hev; cases hev
      | some ea =>
        rw [heff] at hev; dsimp only at hev
        cases hst : mem.store64 ea (u64OfHalves lo hi) with
        | none => rw [hst] at hev; cases hev
        | some m' =>
          rw [hst] at hev
          have hleN : ea.toNat + 8 ≤ mem.sizeBytes := by
            unfold ByteMem.store64 ByteMem.inBounds64 at hst
            split at hst
            · rename_i hdec; exact decide_eq_true_eq.mp hdec
            · cases hst
          exact h ea heff hleN m' hst (f' + 1) (by omega) c st' hev

theorem pwpn_memoryCopy {env n is locals globals mem len src dst rest Q}
    (h : dst.toNat + len.toNat ≤ mem.sizeBytes →
      src.toNat + len.toNat ≤ mem.sizeBytes →
      ∀ m', mem.copyBytes dst src len = some m' →
      PWPn env n is ⟨locals, globals, m', rest⟩ Q) :
    PWPn env n (.memoryCopy :: is) ⟨locals, globals, mem, len :: src :: dst :: rest⟩ Q := by
  intro fuel hle c st' hev
  cases fuel with
  | zero => cases hev
  | succ f =>
    cases f with
    | zero => cases hev
    | succ f' =>
      simp only [byteEvalInstrs, byteEvalInstr] at hev
      cases hcp : mem.copyBytes dst src len with
      | none => rw [hcp] at hev; cases hev
      | some m' =>
        rw [hcp] at hev
        have hbounds : dst.toNat + len.toNat ≤ mem.sizeBytes ∧ src.toNat + len.toNat ≤ mem.sizeBytes := by
          unfold ByteMem.copyBytes at hcp
          split at hcp
          · rename_i hdec; exact decide_eq_true_eq.mp hdec
          · cases hcp
        exact h hbounds.1 hbounds.2 m' hcp (f' + 1) (by omega) c st' hev

theorem pwpn_memoryFill {env n is locals globals mem len val dst rest Q}
    (h : dst.toNat + len.toNat ≤ mem.sizeBytes →
      ∀ m', mem.fillBytes dst val len = some m' →
      PWPn env n is ⟨locals, globals, m', rest⟩ Q) :
    PWPn env n (.memoryFill :: is) ⟨locals, globals, mem, len :: val :: dst :: rest⟩ Q := by
  intro fuel hle c st' hev
  cases fuel with
  | zero => cases hev
  | succ f =>
    cases f with
    | zero => cases hev
    | succ f' =>
      simp only [byteEvalInstrs, byteEvalInstr] at hev
      cases hfl : mem.fillBytes dst val len with
      | none => rw [hfl] at hev; cases hev
      | some m' =>
        rw [hfl] at hev
        have hdst : dst.toNat + len.toNat ≤ mem.sizeBytes := by
          unfold ByteMem.fillBytes at hfl
          split at hfl
          · rename_i hdec; exact decide_eq_true_eq.mp hdec
          · cases hfl
        exact h hdst m' hfl (f' + 1) (by omega) c st' hev

-- Control Flow `PWPn` Rules (`ret`, `br`, `br_if`, `block`, `if`, `loop`, `call`)

theorem pwpn_ret {env n is st Q} (h : Q .ret st) : PWPn env n (.ret :: is) st Q := by
  intro fuel _ c st' hev
  cases fuel with
  | zero => cases hev
  | succ f =>
    cases f with
    | zero => cases hev
    | succ _ =>
      simp only [byteEvalInstrs, byteEvalInstr, ByteEvalResult.ok.injEq] at hev
      obtain ⟨rfl, rfl⟩ := hev; exact h

theorem pwpn_br {env n d is st Q} (h : Q (.br d) st) : PWPn env n (.br d :: is) st Q := by
  intro fuel _ c st' hev
  cases fuel with
  | zero => cases hev
  | succ f =>
    cases f with
    | zero => cases hev
    | succ _ =>
      simp only [byteEvalInstrs, byteEvalInstr, ByteEvalResult.ok.injEq] at hev
      obtain ⟨rfl, rfl⟩ := hev; exact h

theorem pwpn_brIf {env n d is locals globals mem cond rest Q}
    (ht : (cond != 0) = true → Q (.br d) ⟨locals, globals, mem, rest⟩)
    (hf : (cond != 0) = false → PWPn env n is ⟨locals, globals, mem, rest⟩ Q) :
    PWPn env n (.brIf d :: is) ⟨locals, globals, mem, cond :: rest⟩ Q := by
  intro fuel hle c st' hev
  cases fuel with
  | zero => cases hev
  | succ f =>
    cases f with
    | zero => cases hev
    | succ f' =>
      simp only [byteEvalInstrs, byteEvalInstr] at hev
      by_cases hc : (cond != 0) = true
      · simp only [hc, ↓reduceIte] at hev
        cases hev; exact ht hc
      · have hcf : (cond != 0) = false := Bool.eq_false_iff.mpr hc
        simp only [hcf, Bool.false_eq_true, ↓reduceIte] at hev
        exact hf hcf (f' + 1) (by omega) c st' hev

theorem pwpn_block {env n bt body is st Q}
    (hbody : PWPn env n body st (fun c st1 =>
      match c with
      | .normal => PWPn env n is st1 Q
      | .br 0 => PWPn env n is st1 Q
      | .br (d + 1) => Q (.br d) st1
      | .ret => Q .ret st1)) :
    PWPn env n (.block bt body :: is) st Q := by
  intro fuel hle c st' hev
  cases fuel with
  | zero => cases hev
  | succ f =>
    cases f with
    | zero => cases hev
    | succ f' =>
      simp only [byteEvalInstrs, byteEvalInstr] at hev
      cases h1 : byteEvalInstrs env f' body st with
      | trap _ => rw [h1] at hev; cases hev
      | ok c1 st1 =>
        rw [h1] at hev
        have hq := hbody f' (by omega) c1 st1 h1
        cases c1 with
        | normal => exact hq (f' + 1) (by omega) c st' hev
        | br d =>
          cases d with
          | zero => exact hq (f' + 1) (by omega) c st' hev
          | succ _ => cases hev; exact hq
        | ret => cases hev; exact hq

theorem pwpn_ifElse {env n bt tb eb is locals globals mem} {cond : UInt32} {rest Q}
    (ht : (cond != 0) = true →
      PWPn env n tb ⟨locals, globals, mem, rest⟩ (fun c st1 =>
        match c with
        | .normal => PWPn env n is st1 Q
        | .br 0 => PWPn env n is st1 Q
        | .br (d + 1) => Q (.br d) st1
        | .ret => Q .ret st1))
    (hf : (cond != 0) = false →
      PWPn env n eb ⟨locals, globals, mem, rest⟩ (fun c st1 =>
        match c with
        | .normal => PWPn env n is st1 Q
        | .br 0 => PWPn env n is st1 Q
        | .br (d + 1) => Q (.br d) st1
        | .ret => Q .ret st1)) :
    PWPn env n (.ifElse bt tb eb :: is) ⟨locals, globals, mem, cond :: rest⟩ Q := by
  intro fuel hle c st' hev
  cases fuel with
  | zero => cases hev
  | succ f =>
    cases f with
    | zero => cases hev
    | succ f' =>
      simp only [byteEvalInstrs, byteEvalInstr] at hev
      by_cases hc : (cond != 0) = true
      · simp only [hc, ↓reduceIte] at hev
        cases h1 : byteEvalInstrs env f' tb ⟨locals, globals, mem, rest⟩ with
        | trap _ => rw [h1] at hev; cases hev
        | ok c1 st1 =>
          rw [h1] at hev
          have hq := ht hc f' (by omega) c1 st1 h1
          cases c1 with
          | normal => exact hq (f' + 1) (by omega) c st' hev
          | br d =>
            cases d with
            | zero => exact hq (f' + 1) (by omega) c st' hev
            | succ _ => cases hev; exact hq
          | ret => cases hev; exact hq
      · have hcf : (cond != 0) = false := Bool.eq_false_iff.mpr hc
        simp only [hcf, Bool.false_eq_true, ↓reduceIte] at hev
        cases h1 : byteEvalInstrs env f' eb ⟨locals, globals, mem, rest⟩ with
        | trap _ => rw [h1] at hev; cases hev
        | ok c1 st1 =>
          rw [h1] at hev
          have hq := hf hcf f' (by omega) c1 st1 h1
          cases c1 with
          | normal => exact hq (f' + 1) (by omega) c st' hev
          | br d =>
            cases d with
            | zero => exact hq (f' + 1) (by omega) c st' hev
            | succ _ => cases hev; exact hq
          | ret => cases hev; exact hq

/-- Alias for `pwpn_ifElse`. -/
abbrev pwpn_if := @pwpn_ifElse

/--
  **Fuel-bounded partial-correctness loop rule (`pwpn_loop`)**: pure fuel-induction,
  preserving the exact fuel bound `n` with NO termination measure needed!
-/
theorem pwpn_loop {env n bt body is st Q}
    (Inv : StatePred) (hinit : Inv st)
    (hbody : ∀ s, Inv s → PWPn env n body s (fun c s' =>
      match c with
      | .normal => PWPn env n is s' Q
      | .br 0 => Inv s'
      | .br (d + 1) => Q (.br d) s'
      | .ret => Q .ret s')) :
    PWPn env n (.loop bt body :: is) st Q := by
  have hloop : ∀ fuel, fuel ≤ n → ∀ s, Inv s →
      ∀ c st', byteEvalInstr env fuel (.loop bt body) s = .ok c st' →
        match c with
        | .normal => PWPn env n is st' Q
        | .br d => Q (.br d) st'
        | .ret => Q .ret st' := by
    intro fuel
    induction fuel with
    | zero => intro _ _ _ _ _ hev; cases hev
    | succ f ih =>
      intro hle s hInv c st' hev
      simp only [byteEvalInstr] at hev
      cases h1 : byteEvalInstrs env f body s with
      | trap _ => rw [h1] at hev; cases hev
      | ok c1 st1 =>
        rw [h1] at hev
        have hq := hbody s hInv f (by omega) c1 st1 h1
        cases c1 with
        | normal => cases hev; exact hq
        | br d =>
          cases d with
          | zero => exact ih (by omega) st1 hq c st' hev
          | succ _ => cases hev; exact hq
        | ret => cases hev; exact hq
  intro fuel hle c st' hev
  cases fuel with
  | zero => cases hev
  | succ f =>
    simp only [byteEvalInstrs] at hev
    cases h1 : byteEvalInstr env f (.loop bt body) st with
    | trap _ => rw [h1] at hev; cases hev
    | ok c1 st1 =>
      rw [h1] at hev
      have hq := hloop f (by omega) st hinit c1 st1 h1
      cases c1 with
      | normal => exact hq f (by omega) c st' hev
      | br d => cases hev; exact hq
      | ret => cases hev; exact hq

/-- Fuel-bounded partial-correctness Hoare loop rule. -/
theorem partialN_loop
    (env : ModuleEnv) (n : Nat) (bt : BlockType) (body : List Instr)
    (Inv : StatePred) (Q : CtrlPred)
    (hbody : PartialTripleN env n Inv body (fun c s' =>
      match c with
      | .normal => Q .normal s'
      | .br 0 => Inv s'
      | .br (d + 1) => Q (.br d) s'
      | .ret => Q .ret s')) :
    PartialTripleN env n Inv [.loop bt body] Q := by
  intro st hinv
  refine pwpn_loop Inv hinv ?_
  intro s hs
  refine pwpn_conseq (hbody s hs) ?_
  intro c s' hq
  cases c with
  | normal => exact pwpn_nil hq
  | br d => cases d with | zero => exact hq | succ _ => exact hq
  | ret => exact hq

/-- **Fuel-decrement continuation-style `PWPn` call rule (`n + 1 → n`)**:
    `.call` consumes ≥ 2 fuel steps, so a callee at fuel `n` suffices for `n + 1`
    while keeping the continuation at `n + 1`! -/
theorem pwpn_call_raw {env n fidx spec body is locals globals mem stack args callerStack Q}
    (henv : env fidx = some spec)
    (hdec : Decode.decodeBody spec.rawBytes = some body)
    (hpop : popArgs spec.numParams stack = some (args, callerStack))
    (hcallee : PWPn env n body.instrs ⟨initLocals args, globals, mem, []⟩
      (fun c st1 =>
        (c = .normal ∨ c = .ret) →
        ∀ retVals, takeResults spec.numResults st1.stack = some retVals →
          PWPn env (n + 1) is ⟨locals, st1.globals, st1.mem, retVals ++ callerStack⟩ Q)) :
    PWPn env (n + 1) (.call fidx :: is) ⟨locals, globals, mem, stack⟩ Q := by
  intro fuel hle c st' hev
  cases fuel with
  | zero => cases hev
  | succ f =>
    cases f with
    | zero => cases hev
    | succ f' =>
      simp only [byteEvalInstrs, byteEvalInstr, henv, hdec, hpop] at hev
      cases h1 : byteEvalInstrs env f' body.instrs ⟨initLocals args, globals, mem, []⟩ with
      | trap _ => rw [h1] at hev; cases hev
      | ok c1 st1 =>
        rw [h1] at hev
        cases c1 with
        | br _ => cases hev
        | normal =>
          cases htr : takeResults spec.numResults st1.stack with
          | none => simp only [htr] at hev; cases hev
          | some retVals =>
            simp only [htr] at hev
            exact hcallee f' (by omega) .normal st1 h1 (Or.inl rfl) retVals htr (f' + 1) (by omega) c st' hev
        | ret =>
          cases htr : takeResults spec.numResults st1.stack with
          | none => simp only [htr] at hev; cases hev
          | some retVals =>
            simp only [htr] at hev
            exact hcallee f' (by omega) .ret st1 h1 (Or.inr rfl) retVals htr (f' + 1) (by omega) c st' hev

/-- **Fuel-decrement `FuncPost`-style `PWPn` call rule (`n + 1 → n`)**. -/
theorem pwpn_call
    {env n funcIdx is locals globals mem stack Q spec body}
    {args callerStack : List UInt32}
    {Qcallee : StatePred}
    (henv : env funcIdx = some spec)
    (hdec : Decode.decodeBody spec.rawBytes = some body)
    (hpop : popArgs spec.numParams stack = some (args, callerStack))
    (hcallee : PWPn env n body.instrs
      { locals := initLocals args, globals := globals, mem := mem, stack := [] }
      (FuncPost Qcallee))
    (hcont : ∀ resSt, Qcallee resSt →
      ∀ retVals, takeResults spec.numResults resSt.stack = some retVals →
        PWPn env (n + 1) is
          { locals := locals, globals := resSt.globals, mem := resSt.mem, stack := retVals ++ callerStack }
          Q) :
    PWPn env (n + 1) (.call funcIdx :: is) ⟨locals, globals, mem, stack⟩ Q :=
  pwpn_call_raw henv hdec hpop (pwpn_conseq hcallee (fun _ st1 hq _ retVals htr =>
    hcont st1 hq.2 retVals htr))

/-- Direct same-fuel continuation-style `PWPn` call rule (`n → n`). -/
theorem pwpn_call_same_raw {env n fidx spec body is locals globals mem stack args callerStack Q}
    (henv : env fidx = some spec)
    (hdec : Decode.decodeBody spec.rawBytes = some body)
    (hpop : popArgs spec.numParams stack = some (args, callerStack))
    (hcallee : PWPn env n body.instrs ⟨initLocals args, globals, mem, []⟩
      (fun c st1 =>
        (c = .normal ∨ c = .ret) →
        ∀ retVals, takeResults spec.numResults st1.stack = some retVals →
          PWPn env n is ⟨locals, st1.globals, st1.mem, retVals ++ callerStack⟩ Q)) :
    PWPn env n (.call fidx :: is) ⟨locals, globals, mem, stack⟩ Q := by
  intro fuel hle c st' hev
  cases fuel with
  | zero => cases hev
  | succ f =>
    cases f with
    | zero => cases hev
    | succ f' =>
      simp only [byteEvalInstrs, byteEvalInstr, henv, hdec, hpop] at hev
      cases h1 : byteEvalInstrs env f' body.instrs ⟨initLocals args, globals, mem, []⟩ with
      | trap _ => rw [h1] at hev; cases hev
      | ok c1 st1 =>
        rw [h1] at hev
        cases c1 with
        | br _ => cases hev
        | normal =>
          cases htr : takeResults spec.numResults st1.stack with
          | none => simp only [htr] at hev; cases hev
          | some retVals =>
            simp only [htr] at hev
            exact hcallee f' (by omega) .normal st1 h1 (Or.inl rfl) retVals htr (f' + 1) (by omega) c st' hev
        | ret =>
          cases htr : takeResults spec.numResults st1.stack with
          | none => simp only [htr] at hev; cases hev
          | some retVals =>
            simp only [htr] at hev
            exact hcallee f' (by omega) .ret st1 h1 (Or.inr rfl) retVals htr (f' + 1) (by omega) c st' hev

/-- Same-fuel `FuncPost`-style `PWPn` call rule (`n → n`). -/
theorem pwpn_call_same
    {env n funcIdx is locals globals mem stack Q spec body}
    {args callerStack : List UInt32}
    {Qcallee : StatePred}
    (henv : env funcIdx = some spec)
    (hdec : Decode.decodeBody spec.rawBytes = some body)
    (hpop : popArgs spec.numParams stack = some (args, callerStack))
    (hcallee : PWPn env n body.instrs
      { locals := initLocals args, globals := globals, mem := mem, stack := [] }
      (FuncPost Qcallee))
    (hcont : ∀ resSt, Qcallee resSt →
      ∀ retVals, takeResults spec.numResults resSt.stack = some retVals →
        PWPn env n is
          { locals := locals, globals := resSt.globals, mem := resSt.mem, stack := retVals ++ callerStack }
          Q) :
    PWPn env n (.call funcIdx :: is) ⟨locals, globals, mem, stack⟩ Q :=
  pwpn_call_same_raw henv hdec hpop (pwpn_conseq hcallee (fun _ st1 hq _ retVals htr =>
    hcont st1 hq.2 retVals htr))

/-- `PWPn` call rule accepting an unbounded `PWP` callee directly at any fuel `n`. -/
theorem pwpn_call_pwp
    {env n funcIdx is locals globals mem stack Q spec body}
    {args callerStack : List UInt32}
    {Qcallee : StatePred}
    (henv : env funcIdx = some spec)
    (hdec : Decode.decodeBody spec.rawBytes = some body)
    (hpop : popArgs spec.numParams stack = some (args, callerStack))
    (hcallee : PWP env body.instrs
      { locals := initLocals args, globals := globals, mem := mem, stack := [] }
      (FuncPost Qcallee))
    (hcont : ∀ resSt, Qcallee resSt →
      ∀ retVals, takeResults spec.numResults resSt.stack = some retVals →
        PWPn env n is
          { locals := locals, globals := resSt.globals, mem := resSt.mem, stack := retVals ++ callerStack }
          Q) :
    PWPn env n (.call funcIdx :: is) ⟨locals, globals, mem, stack⟩ Q :=
  pwpn_call_same henv hdec hpop (pwp_to_pwpn hcallee n) hcont

/-- `PWPn` call rule accepting a total-correctness `WasmWP` callee directly at any fuel `n`. -/
theorem pwpn_call_wp
    {env n funcIdx is locals globals mem stack Q spec body}
    {args callerStack : List UInt32}
    {Qcallee : StatePred}
    (henv : env funcIdx = some spec)
    (hdec : Decode.decodeBody spec.rawBytes = some body)
    (hpop : popArgs spec.numParams stack = some (args, callerStack))
    (hcallee : WasmWP env body.instrs
      { locals := initLocals args, globals := globals, mem := mem, stack := [] }
      (FuncPost Qcallee))
    (hcont : ∀ resSt, Qcallee resSt →
      ∀ retVals, takeResults spec.numResults resSt.stack = some retVals →
        PWPn env n is
          { locals := locals, globals := resSt.globals, mem := resSt.mem, stack := retVals ++ callerStack }
          Q) :
    PWPn env n (.call funcIdx :: is) ⟨locals, globals, mem, stack⟩ Q :=
  pwpn_call_same henv hdec hpop (hcallee.toPWPn n) hcont

/-- Decode-polymorphic fuel-decrement call rule (`n + 1 → n`), matching `RecursionKnot`. -/
theorem pwpn_call_step_any {env : ModuleEnv} {n fidx : Nat} {spec : FuncSpec} {is : List Instr}
    {locals g : Nat → UInt32} {m : ByteMem} {stk args callerStk : List UInt32} {Q Qcallee : CtrlPred}
    (henv : env fidx = some spec)
    (hpop : popArgs spec.numParams stk = some (args, callerStk))
    (hcallee : ∀ body, Decode.decodeBody spec.rawBytes = some body →
      PWPn env n body.instrs ⟨initLocals args, g, m, []⟩ Qcallee)
    (hcont : ∀ cb resSt, (cb = .normal ∨ cb = .ret) → Qcallee cb resSt →
      ∀ retVals, takeResults spec.numResults resSt.stack = some retVals →
        PWPn env n is ⟨locals, resSt.globals, resSt.mem, retVals ++ callerStk⟩ Q) :
    PWPn env (n + 1) (.call fidx :: is) ⟨locals, g, m, stk⟩ Q := by
  intro f hf c st' hev
  cases f with
  | zero => cases hev
  | succ f1 =>
    cases f1 with
    | zero => cases hev
    | succ f2 =>
      simp only [byteEvalInstrs, byteEvalInstr, henv] at hev
      cases hdec : Decode.decodeBody spec.rawBytes with
      | none => rw [hdec] at hev; cases hev
      | some body =>
        rw [hdec] at hev; dsimp only at hev; rw [hpop] at hev; dsimp only at hev
        cases hcb : byteEvalInstrs env f2 body.instrs ⟨initLocals args, g, m, []⟩ with
        | trap _ => rw [hcb] at hev; cases hev
        | ok cb resSt =>
          rw [hcb] at hev; have hQc := hcallee body hdec f2 (by omega) cb resSt hcb
          cases cb with
          | br _ => cases hev
          | normal | ret =>
            dsimp only at hev
            cases htk : takeResults spec.numResults resSt.stack with
            | none => rw [htk] at hev; cases hev
            | some rv =>
              rw [htk] at hev; dsimp only at hev
              exact hcont _ resSt (by simp) hQc rv htk (f2 + 1) (by omega) c st' hev

/-- Fuel-decrement call rule with explicit decode elimination (`n + 1 → n`). -/
theorem pwpn_call_step {env : ModuleEnv} {n fidx : Nat} {spec : FuncSpec} {myBody : FuncBody}
    {is : List Instr} {locals g : Nat → UInt32} {m : ByteMem} {stk args callerStk : List UInt32}
    {Q Qcallee : CtrlPred}
    (henv : env fidx = some spec)
    (hdecElim : ∀ body, Decode.decodeBody spec.rawBytes = some body → body = myBody)
    (hpop : popArgs spec.numParams stk = some (args, callerStk))
    (hcallee : PWPn env n myBody.instrs ⟨initLocals args, g, m, []⟩ Qcallee)
    (hcont : ∀ cb resSt, (cb = .normal ∨ cb = .ret) → Qcallee cb resSt →
      ∀ retVals, takeResults spec.numResults resSt.stack = some retVals →
        PWPn env n is ⟨locals, resSt.globals, resSt.mem, retVals ++ callerStk⟩ Q) :
    PWPn env (n + 1) (.call fidx :: is) ⟨locals, g, m, stk⟩ Q :=
  pwpn_call_step_any henv hpop (fun body hdec => hdecElim body hdec ▸ hcallee) hcont

/-- Same-fuel call rule with explicit decode elimination (`n → n`). -/
theorem pwpn_call_step_le {env : ModuleEnv} {n fidx : Nat} {spec : FuncSpec} {myBody : FuncBody}
    {is : List Instr} {locals g : Nat → UInt32} {m : ByteMem} {stk args callerStk : List UInt32}
    {Q Qcallee : CtrlPred}
    (henv : env fidx = some spec)
    (hdecElim : ∀ body, Decode.decodeBody spec.rawBytes = some body → body = myBody)
    (hpop : popArgs spec.numParams stk = some (args, callerStk))
    (hcallee : PWPn env n myBody.instrs ⟨initLocals args, g, m, []⟩ Qcallee)
    (hcont : ∀ cb resSt, (cb = .normal ∨ cb = .ret) → Qcallee cb resSt →
      ∀ retVals, takeResults spec.numResults resSt.stack = some retVals →
        PWPn env n is ⟨locals, resSt.globals, resSt.mem, retVals ++ callerStk⟩ Q) :
    PWPn env n (.call fidx :: is) ⟨locals, g, m, stk⟩ Q :=
  pwpn_mono (Nat.le_succ n) (pwpn_call_step henv hdecElim hpop hcallee hcont)

-- Region Frame Rule for `PWPn` (`pwpn_frame` / `PWPn.frame`)

/-- Pointwise Region Frame Rule for `PWPn`. -/
theorem PWPn.frame
    {env : ModuleEnv} {n : Nat} {instrs : List Instr} {st : ByteState} {Q : CtrlPred}
    {W RBytes : ByteRegion} {G RGlobals : GlobalSet} {R : StatePred}
    (hdisjMem : Disjoint RBytes W)
    (hdisjGlob : Disjoint RGlobals G)
    (hdep : DependsOnly RBytes RGlobals R)
    (hR : R st)
    (hpwp : PWPn env n instrs st (fun c st' => Q c st' ∧ Modifies W G st st')) :
    PWPn env n instrs st (fun c st' => Q c st' ∧ R st') :=
  pwpn_conseq hpwp (fun _ _ ⟨hQ, hmod⟩ => ⟨hQ, DependsOnly.preserve hdisjMem hdisjGlob hdep hmod hR⟩)

/-- **Region Frame Rule for `PartialTripleN` (`pwpn_frame`)**. -/
theorem pwpn_frame
    {env : ModuleEnv} {n : Nat} {P : StatePred} {instrs : List Instr} {Q : CtrlPred}
    {W RBytes : ByteRegion} {G RGlobals : GlobalSet} {R : StatePred}
    (hdisjMem : Disjoint RBytes W)
    (hdisjGlob : Disjoint RGlobals G)
    (hdep : DependsOnly RBytes RGlobals R)
    (htriple : ∀ st0, PartialTripleN env n (fun st => st = st0 ∧ P st) instrs
      (fun c st' => Q c st' ∧ Modifies W G st0 st')) :
    PartialTripleN env n (fun st => P st ∧ R st) instrs (fun c st' => Q c st' ∧ R st') :=
  fun st ⟨hP, hR⟩ => (htriple st st ⟨rfl, hP⟩).frame hdisjMem hdisjGlob hdep hR

/-- Read-only special case of `pwpn_frame` (`W = ∅`, `G = ∅`). -/
theorem pwpn_frame_readonly
    {env : ModuleEnv} {n : Nat} {P : StatePred} {instrs : List Instr} {Q : CtrlPred} {R : StatePred}
    (hdep : DependsOnly (fun _ => True) (fun _ => True) R)
    (htriple : ∀ st0, PartialTripleN env n (fun st => st = st0 ∧ P st) instrs
      (fun c st' => Q c st' ∧ Modifies (fun _ => False) (fun _ => False) st0 st')) :
    PartialTripleN env n (fun st => P st ∧ R st) instrs (fun c st' => Q c st' ∧ R st') :=
  pwpn_frame (fun _ _ h => h) (fun _ _ h => h) hdep htriple

end Wasm.Hoare
