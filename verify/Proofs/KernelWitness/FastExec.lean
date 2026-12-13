import Proofs.KernelWitness.WordMem

/-!
  `Proofs.KernelWitness.FastExec` — Verified Fast Evaluator (`WordMap` + Pre-Decoded ASTs)
  Proven Sound Against `Wasm.byteEvalInstrs` and `Wasm.byteExecRaw` via `MemAgrees`.
-/

namespace Proofs.KernelWitness

open Wasm Kernel Generated.Vertical Generated.All Proofs.InitValid

-- =============================================================================
-- 1. Flat List Locals/Globals & Fast Evaluator (`fEvalInstrs`)
-- =============================================================================

def lGet (xs : List UInt32) (i : Nat) : UInt32 := xs.getD i 0

def lSet : List UInt32 → Nat → UInt32 → List UInt32
  | [], 0, v => [v]
  | [], n + 1, v => 0 :: lSet [] n v
  | _ :: tl, 0, v => v :: tl
  | hd :: tl, n + 1, v => hd :: lSet tl n v

theorem lGet_lSet (xs : List UInt32) (i : Nat) (v : UInt32) :
    lGet (lSet xs i v) = setAt (lGet xs) i v := by
  funext k
  induction xs generalizing i k with
  | nil =>
    induction i generalizing k with
    | zero => cases k <;> simp [lSet, lGet, setAt]
    | succ i ih =>
      cases k with
      | zero => simp [lSet, lGet, setAt]
      | succ k =>
        have h := ih k
        simp only [lSet, lGet, List.getD_cons_succ, setAt] at h ⊢
        simpa [Nat.succ_eq_add_one] using h
  | cons hd tl ih =>
    cases i with
    | zero => cases k <;> simp [lSet, lGet, setAt]
    | succ i =>
      cases k with
      | zero => simp [lSet, lGet, setAt]
      | succ k =>
        have h := ih i k
        simp only [lSet, lGet, List.getD_cons_succ, setAt] at h ⊢
        simpa [Nat.succ_eq_add_one] using h

structure FState where
  locals  : List UInt32
  globals : List UInt32
  mem     : WordMap
  stack   : List UInt32

inductive FRes where
  | ok (c : Control) (st : FState)
  | trap

abbrev AstEnv := Nat → Option (Nat × Nat × List Instr)

def fEvalSimple (i : Instr) (st : FState) : FRes :=
  match i with
  | .nop => .ok .normal st
  | .unreachable => .trap
  | .drop => match st.stack with | _ :: r => .ok .normal { st with stack := r } | [] => .trap
  | .select => match st.stack with
    | c :: v2 :: v1 :: r => .ok .normal { st with stack := (if c != 0 then v1 else v2) :: r }
    | _ => .trap
  | .ret => .ok .ret st
  | .br d => .ok (.br d) st
  | .brIf d => match st.stack with
    | c :: r => .ok (if c != 0 then .br d else .normal) { st with stack := r }
    | [] => .trap
  | .localGet idx => .ok .normal { st with stack := lGet st.locals idx :: st.stack }
  | .localSet idx => match st.stack with
    | v :: r => .ok .normal { st with locals := lSet st.locals idx v, stack := r }
    | [] => .trap
  | .localTee idx => match st.stack with
    | v :: r => .ok .normal { st with locals := lSet st.locals idx v, stack := v :: r }
    | [] => .trap
  | .globalGet idx => .ok .normal { st with stack := lGet st.globals idx :: st.stack }
  | .globalSet idx => match st.stack with
    | v :: r => .ok .normal { st with globals := lSet st.globals idx v, stack := r }
    | [] => .trap
  | .i32Const n => .ok .normal { st with stack := n :: st.stack }
  | .i32Load _ off => match st.stack with
    | base :: r =>
      match effectiveAddr base off with
      | some ea =>
        if ea.toNat + 4 ≤ Kernel.memSizeBytes then
          .ok .normal { st with stack := wGet32 st.mem ea :: r }
        else .trap
      | none => .trap
    | [] => .trap
  | .i32Load8U _ off => match st.stack with
    | base :: r =>
      match effectiveAddr base off with
      | some ea =>
        if ea.toNat + 1 ≤ Kernel.memSizeBytes then
          .ok .normal { st with stack := (wGet8 st.mem ea).toUInt32 :: r }
        else .trap
      | none => .trap
    | [] => .trap
  | .i32Store _ off => match st.stack with
    | v :: base :: r =>
      match effectiveAddr base off with
      | some ea =>
        if ea.toNat + 4 ≤ Kernel.memSizeBytes then
          .ok .normal { st with mem := wSet32 st.mem ea v, stack := r }
        else .trap
      | none => .trap
    | _ => .trap
  | .i32Store8 _ off => match st.stack with
    | v :: base :: r =>
      match effectiveAddr base off with
      | some ea =>
        if ea.toNat + 1 ≤ Kernel.memSizeBytes then
          .ok .normal { st with mem := wSet8 st.mem ea v.toUInt8, stack := r }
        else .trap
      | none => .trap
    | _ => .trap
  | .memoryFill => match st.stack with
    | len :: val :: dst :: r =>
      if dst.toNat + len.toNat ≤ Kernel.memSizeBytes then
        .ok .normal { st with mem := wFill st.mem dst (val &&& 0xFF).toUInt8 0 len.toNat, stack := r }
      else .trap
    | _ => .trap
  | .i32Eqz => match st.stack with | a :: r => .ok .normal { st with stack := boolToU32 (a == 0) :: r } | [] => .trap
  | .i32Eq => match st.stack with | b :: a :: r => .ok .normal { st with stack := boolToU32 (a == b) :: r } | _ => .trap
  | .i32Ne => match st.stack with | b :: a :: r => .ok .normal { st with stack := boolToU32 (a != b) :: r } | _ => .trap
  | .i32LtS => match st.stack with | b :: a :: r => .ok .normal { st with stack := boolToU32 (toInt32 a < toInt32 b) :: r } | _ => .trap
  | .i32LtU => match st.stack with | b :: a :: r => .ok .normal { st with stack := boolToU32 (a < b) :: r } | _ => .trap
  | .i32GtS => match st.stack with | b :: a :: r => .ok .normal { st with stack := boolToU32 (toInt32 a > toInt32 b) :: r } | _ => .trap
  | .i32GtU => match st.stack with | b :: a :: r => .ok .normal { st with stack := boolToU32 (a > b) :: r } | _ => .trap
  | .i32LeS => match st.stack with | b :: a :: r => .ok .normal { st with stack := boolToU32 (toInt32 a ≤ toInt32 b) :: r } | _ => .trap
  | .i32LeU => match st.stack with | b :: a :: r => .ok .normal { st with stack := boolToU32 (a ≤ b) :: r } | _ => .trap
  | .i32GeS => match st.stack with | b :: a :: r => .ok .normal { st with stack := boolToU32 (toInt32 a ≥ toInt32 b) :: r } | _ => .trap
  | .i32GeU => match st.stack with | b :: a :: r => .ok .normal { st with stack := boolToU32 (a ≥ b) :: r } | _ => .trap
  | .i32Add => match st.stack with | b :: a :: r => .ok .normal { st with stack := (a + b) :: r } | _ => .trap
  | .i32Sub => match st.stack with | b :: a :: r => .ok .normal { st with stack := (a - b) :: r } | _ => .trap
  | .i32Mul => match st.stack with | b :: a :: r => .ok .normal { st with stack := (a * b) :: r } | _ => .trap
  | .i32And => match st.stack with | b :: a :: r => .ok .normal { st with stack := (a &&& b) :: r } | _ => .trap
  | .i32Or => match st.stack with | b :: a :: r => .ok .normal { st with stack := (a ||| b) :: r } | _ => .trap
  | .i32Xor => match st.stack with | b :: a :: r => .ok .normal { st with stack := (a ^^^ b) :: r } | _ => .trap
  | .i32Shl => match st.stack with | b :: a :: r => .ok .normal { st with stack := (a <<< (b &&& 31)) :: r } | _ => .trap
  | .i32ShrS => match st.stack with
    | b :: a :: r => .ok .normal { st with stack := UInt32.ofBitVec (BitVec.sshiftRight a.toBitVec (b &&& 31).toNat) :: r }
    | _ => .trap
  | .i32ShrU => match st.stack with | b :: a :: r => .ok .normal { st with stack := (a >>> (b &&& 31)) :: r } | _ => .trap
  | _ => .trap

mutual
  def fEvalInstr (astEnv : AstEnv) : Nat → Instr → FState → FRes
    | 0, _, _ => .trap
    | fuel + 1, .call fidx, st =>
      match astEnv fidx with
      | none => .trap
      | some (np, nr, instrs) =>
        match popArgs np st.stack with
        | none => .trap
        | some (args, rest) =>
          match fEvalInstrs astEnv fuel instrs { locals := args, globals := st.globals, mem := st.mem, stack := [] } with
          | .trap => .trap
          | .ok (.br _) _ => .trap
          | .ok _ st1 =>
            match takeResults nr st1.stack with
            | none => .trap
            | some res => .ok .normal { st with globals := st1.globals, mem := st1.mem, stack := res ++ rest }
    | fuel + 1, .block _ body, st =>
      match fEvalInstrs astEnv fuel body st with
      | .ok (.br 0) st1 => .ok .normal st1
      | .ok (.br (d + 1)) st1 => .ok (.br d) st1
      | other => other
    | fuel + 1, .loop bt body, st =>
      match fEvalInstrs astEnv fuel body st with
      | .ok (.br 0) st1 => fEvalInstr astEnv fuel (.loop bt body) st1
      | .ok (.br (d + 1)) st1 => .ok (.br d) st1
      | other => other
    | fuel + 1, .ifElse _ tb eb, st =>
      match st.stack with
      | c :: rest =>
        match fEvalInstrs astEnv fuel (if c != 0 then tb else eb) { st with stack := rest } with
        | .ok (.br 0) st1 => .ok .normal st1
        | .ok (.br (d + 1)) st1 => .ok (.br d) st1
        | other => other
      | [] => .trap
    | _ + 1, i, st => fEvalSimple i st

  def fEvalInstrs (astEnv : AstEnv) : Nat → List Instr → FState → FRes
    | 0, _, _ => .trap
    | _ + 1, [], st => .ok .normal st
    | fuel + 1, i :: is, st =>
      match fEvalInstr astEnv fuel i st with
      | .trap => .trap
      | .ok .normal st1 => fEvalInstrs astEnv fuel is st1
      | .ok c st1 => .ok c st1
end

-- =============================================================================
-- 2. Soundness: `fEvalInstrs` Refines `byteEvalInstrs` Preserving `MemAgrees`
-- =============================================================================

private theorem fEvalSimple_sound (env : ModuleEnv) (fuel : Nat) (i : Instr)
    (st : FState) (m : ByteMem) (hA : MemAgrees st.mem m) (cc : Control) (st' : FState)
    (h : fEvalSimple i st = .ok cc st') :
    ∃ m' : ByteMem,
      byteEvalInstr env (fuel + 1) i ⟨lGet st.locals, lGet st.globals, m, st.stack⟩ =
        .ok cc ⟨lGet st'.locals, lGet st'.globals, m', st'.stack⟩ ∧
      MemAgrees st'.mem m' := by
  cases i
  all_goals simp only [fEvalSimple] at h
  -- Simple non-memory instructions
  case nop | ret | br | localGet | globalGet | i32Const =>
    cases h; exact ⟨m, rfl, hA⟩
  case unreachable | i64Const | i64Load | i64Store | memoryCopy | i64Eq | i64Ne
      | i64Or | i64Shl | i64ExtendI32U | block | loop | ifElse | call | callIndirect =>
    cases h
  case drop | localSet | localTee | globalSet | i32Eqz =>
    cases hs : st.stack with
    | nil => rw [hs] at h; cases h
    | cons a r =>
      rw [hs] at h; cases h
      exact ⟨m, by simp [byteEvalInstr, hs, lGet_lSet], hA⟩
  case brIf =>
    cases hs : st.stack with
    | nil => rw [hs] at h; cases h
    | cons a r =>
      rw [hs] at h; cases h
      by_cases hc : (a != 0) = true
      · exact ⟨m, by simp [byteEvalInstr, hs, hc], hA⟩
      · exact ⟨m, by simp [byteEvalInstr, hs, hc], hA⟩
  case select =>
    cases hs : st.stack with
    | nil => rw [hs] at h; cases h
    | cons c r1 =>
      cases r1 with
      | nil => rw [hs] at h; cases h
      | cons v2 r2 =>
        cases r2 with
        | nil => rw [hs] at h; cases h
        | cons v1 r =>
          rw [hs] at h; cases h
          exact ⟨m, by simp [byteEvalInstr, hs], hA⟩
  case i32Eq | i32Ne | i32LtS | i32LtU | i32GtS | i32GtU | i32LeS | i32LeU | i32GeS | i32GeU
      | i32Add | i32Sub | i32Mul | i32And | i32Or | i32Xor | i32Shl | i32ShrS | i32ShrU =>
    cases hs : st.stack with
    | nil => rw [hs] at h; cases h
    | cons b r1 =>
      cases r1 with
      | nil => rw [hs] at h; cases h
      | cons a r =>
        rw [hs] at h; cases h
        exact ⟨m, by simp [byteEvalInstr, hs], hA⟩
  case i32Load _ off =>
    cases hs : st.stack with
    | nil => rw [hs] at h; cases h
    | cons base r =>
      rw [hs] at h; dsimp only at h
      cases hea : effectiveAddr base off with
      | none => rw [hea] at h; cases h
      | some ea =>
        rw [hea] at h; dsimp only at h
        split at h
        · next hb =>
          cases h
          have hnw : ea.toNat + 4 ≤ 2 ^ 32 := by unfold Kernel.memSizeBytes at hb; omega
          have hb' : m.inBounds32 ea = true := decide_eq_true (by rw [hA.1]; exact hb)
          exact ⟨m, by simp [byteEvalInstr, hs, hea, ByteMem.load32, hb', wGet32_eq_read32 hA ea hnw], hA⟩
        · cases h
  case i32Load8U _ off =>
    cases hs : st.stack with
    | nil => rw [hs] at h; cases h
    | cons base r =>
      rw [hs] at h; dsimp only at h
      cases hea : effectiveAddr base off with
      | none => rw [hea] at h; cases h
      | some ea =>
        rw [hea] at h; dsimp only at h
        split at h
        · next hb =>
          cases h
          have hb' : m.inBounds8 ea = true := decide_eq_true (by rw [hA.1]; exact hb)
          exact ⟨m, by simp [byteEvalInstr, hs, hea, ByteMem.load8U, hb', hA.2 ea], hA⟩
        · cases h
  case i32Store _ off =>
    cases hs : st.stack with
    | nil => rw [hs] at h; cases h
    | cons v r1 =>
      cases r1 with
      | nil => rw [hs] at h; cases h
      | cons base r =>
        rw [hs] at h; dsimp only at h
        cases hea : effectiveAddr base off with
        | none => rw [hea] at h; cases h
        | some ea =>
          rw [hea] at h; dsimp only at h
          split at h
          · next hb =>
            cases h
            obtain ⟨m', hst, hA'⟩ := memAgrees_store32 hA ea v hb
            exact ⟨m', by simp [byteEvalInstr, hs, hea, hst], hA'⟩
          · cases h
  case i32Store8 _ off =>
    cases hs : st.stack with
    | nil => rw [hs] at h; cases h
    | cons v r1 =>
      cases r1 with
      | nil => rw [hs] at h; cases h
      | cons base r =>
        rw [hs] at h; dsimp only at h
        cases hea : effectiveAddr base off with
        | none => rw [hea] at h; cases h
        | some ea =>
          rw [hea] at h; dsimp only at h
          split at h
          · next hb =>
            cases h
            obtain ⟨m', hst, hA'⟩ := memAgrees_store8 hA ea v hb
            exact ⟨m', by simp [byteEvalInstr, hs, hea, hst], hA'⟩
          · cases h
  case memoryFill =>
    cases hs : st.stack with
    | nil => rw [hs] at h; cases h
    | cons len r1 =>
      cases r1 with
      | nil => rw [hs] at h; cases h
      | cons val r2 =>
        cases r2 with
        | nil => rw [hs] at h; cases h
        | cons dst r =>
          rw [hs] at h; dsimp only at h
          split at h
          · next hb =>
            cases h
            obtain ⟨m', hst, hA'⟩ := memAgrees_fillBytes hA dst val len hb
            exact ⟨m', by simp [byteEvalInstr, hs, hst], hA'⟩
          · cases h

/-- AST environment soundness condition: every entry in `astEnv` matches the decoded `env`. -/
def AstEnvMatches (astEnv : AstEnv) (env : ModuleEnv) : Prop :=
  ∀ f np nr instrs, astEnv f = some (np, nr, instrs) →
    ∃ spec body, env f = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
      spec.numParams = np ∧ spec.numResults = nr ∧ body.instrs = instrs

mutual
  theorem fEvalInstr_sound {astEnv : AstEnv} {env : ModuleEnv} (hm : AstEnvMatches astEnv env) :
      ∀ (fuel : Nat) (i : Instr) (st : FState) (m : ByteMem) (_ : MemAgrees st.mem m)
        (cc : Control) (st' : FState),
        fEvalInstr astEnv fuel i st = .ok cc st' →
        ∃ m' : ByteMem,
          byteEvalInstr env fuel i ⟨lGet st.locals, lGet st.globals, m, st.stack⟩ =
            .ok cc ⟨lGet st'.locals, lGet st'.globals, m', st'.stack⟩ ∧
          MemAgrees st'.mem m'
    | 0, _, _, _, _, _, _, h => by cases h
    | fuel + 1, i, st, m, hA, cc, st', h => by
      cases i with
      | call fidx =>
        simp only [fEvalInstr] at h
        cases ha : astEnv fidx with
        | none => rw [ha] at h; cases h
        | some entry =>
          rcases entry with ⟨np, nr, instrs⟩
          rw [ha] at h; dsimp only at h
          obtain ⟨spec, body, hsp, hdec, hnp, hnr, hi⟩ := hm fidx np nr instrs ha
          cases hp : popArgs np st.stack with
          | none => rw [hp] at h; cases h
          | some pr =>
            rcases pr with ⟨args, rest⟩
            rw [hp] at h; dsimp only at h
            cases hc : fEvalInstrs astEnv fuel instrs { locals := args, globals := st.globals, mem := st.mem, stack := [] } with
            | trap => rw [hc] at h; cases h
            | ok c1 st1 =>
              rw [hc] at h
              obtain ⟨m1, hcB, hA1⟩ := fEvalInstrs_sound hm fuel instrs { locals := args, globals := st.globals, mem := st.mem, stack := [] } m hA c1 st1 hc
              have hloc : lGet args = initLocals args := rfl
              cases c1 with
              | br _ => cases h
              | normal | ret =>
                simp only at h
                cases ht : takeResults nr st1.stack with
                | none => rw [ht] at h; cases h
                | some res =>
                  rw [ht] at h; cases h
                  refine ⟨m1, ?_, hA1⟩
                  simp only [byteEvalInstr, hsp, hdec, hnp, hnr, hi, hp, ← hloc]
                  dsimp only at hcB
                  rw [hcB]; simp only [ht]
      | block bt body =>
        simp only [fEvalInstr] at h
        cases hb : fEvalInstrs astEnv fuel body st with
        | trap => rw [hb] at h; cases h
        | ok cb sb =>
          rw [hb] at h
          obtain ⟨mb, hbB, hAb⟩ := fEvalInstrs_sound hm fuel body st m hA cb sb hb
          refine ⟨mb, ?_, ?_⟩
          · simp only [byteEvalInstr, hbB]
            cases cb with
            | normal | ret => cases h; rfl
            | br d => cases d <;> (cases h; rfl)
          · cases cb with
            | normal | ret => cases h; exact hAb
            | br d => cases d <;> (cases h; exact hAb)
      | loop bt body =>
        simp only [fEvalInstr] at h
        cases hb : fEvalInstrs astEnv fuel body st with
        | trap => rw [hb] at h; cases h
        | ok cb sb =>
          rw [hb] at h
          obtain ⟨mb, hbB, hAb⟩ := fEvalInstrs_sound hm fuel body st m hA cb sb hb
          cases cb with
          | normal | ret => cases h; exact ⟨mb, by simp [byteEvalInstr, hbB], hAb⟩
          | br d =>
            cases d with
            | zero =>
              obtain ⟨m', hloop, hA'⟩ := fEvalInstr_sound hm fuel (.loop bt body) sb mb hAb cc st' h
              exact ⟨m', by simp [byteEvalInstr, hbB, hloop], hA'⟩
            | succ d => cases h; exact ⟨mb, by simp [byteEvalInstr, hbB], hAb⟩
      | ifElse bt tb eb =>
        simp only [fEvalInstr] at h
        cases hs : st.stack with
        | nil => rw [hs] at h; cases h
        | cons c rest =>
          rw [hs] at h; dsimp only at h
          cases hb : fEvalInstrs astEnv fuel (if c != 0 then tb else eb) { st with stack := rest } with
          | trap => rw [hb] at h; cases h
          | ok cb sb =>
            rw [hb] at h
            obtain ⟨mb, hbB, hAb⟩ := fEvalInstrs_sound hm fuel (if c != 0 then tb else eb) { st with stack := rest } m hA cb sb hb
            refine ⟨mb, ?_, ?_⟩
            · simp only [byteEvalInstr, hs, hbB]
              cases cb with
              | normal | ret => cases h; rfl
              | br d => cases d <;> (cases h; rfl)
            · cases cb with
              | normal | ret => cases h; exact hAb
              | br d => cases d <;> (cases h; exact hAb)
      | _ => exact fEvalSimple_sound env fuel _ st m hA cc st' h

  theorem fEvalInstrs_sound {astEnv : AstEnv} {env : ModuleEnv} (hm : AstEnvMatches astEnv env) :
      ∀ (fuel : Nat) (is : List Instr) (st : FState) (m : ByteMem) (_ : MemAgrees st.mem m)
        (cc : Control) (st' : FState),
        fEvalInstrs astEnv fuel is st = .ok cc st' →
        ∃ m' : ByteMem,
          byteEvalInstrs env fuel is ⟨lGet st.locals, lGet st.globals, m, st.stack⟩ =
            .ok cc ⟨lGet st'.locals, lGet st'.globals, m', st'.stack⟩ ∧
          MemAgrees st'.mem m'
    | 0, _, _, _, _, _, _, h => by cases h
    | _ + 1, [], st, m, hA, cc, st', h => by cases h; exact ⟨m, rfl, hA⟩
    | fuel + 1, i :: is, st, m, hA, cc, st', h => by
      simp only [fEvalInstrs] at h
      cases hi : fEvalInstr astEnv fuel i st with
      | trap => rw [hi] at h; cases h
      | ok c1 st1 =>
        rw [hi] at h
        obtain ⟨m1, hiB, hA1⟩ := fEvalInstr_sound hm fuel i st m hA c1 st1 hi
        cases c1 with
        | normal =>
          obtain ⟨m', hisB, hA'⟩ := fEvalInstrs_sound hm fuel is st1 m1 hA1 cc st' h
          exact ⟨m', by simp [byteEvalInstrs, hiB, hisB], hA'⟩
        | br _ | ret => cases h; exact ⟨m1, by simp [byteEvalInstrs, hiB], hA1⟩
end

/-- Top-level fast function call wrapper. -/
def fCall (astEnv : AstEnv) (fuel : Nat) (fidx : Nat) (args g : List UInt32) (m : WordMap) :
    Option (List UInt32 × List UInt32 × WordMap) :=
  match astEnv fidx with
  | some (_, _, instrs) =>
    match fEvalInstrs astEnv fuel instrs { locals := args, globals := g, mem := m, stack := [] } with
    | .ok .normal st | .ok .ret st => some (st.stack, st.globals, st.mem)
    | _ => none
  | none => none

theorem fCall_sound {astEnv : AstEnv} {env : ModuleEnv} (hm : AstEnvMatches astEnv env)
    {fuel fidx np nr : Nat} {instrs : List Instr} {args g g' rs : List UInt32} {wm wm' : WordMap}
    {m : ByteMem} {spec : FuncSpec} {body : FuncBody}
    (hA : MemAgrees wm m)
    (ha : astEnv fidx = some (np, nr, instrs))
    (hspec : env fidx = some spec) (hdec : Decode.decodeBody spec.rawBytes = some body)
    (hi : body.instrs = instrs)
    (hrun : fCall astEnv fuel fidx args g wm = some (rs, g', wm')) :
    ∃ m' : ByteMem,
      byteExecRaw env fuel spec.rawBytes args (lGet g) m = some (rs, lGet g', m') ∧
      MemAgrees wm' m' := by
  unfold fCall at hrun; rw [ha] at hrun; dsimp only at hrun
  cases hev : fEvalInstrs astEnv fuel instrs { locals := args, globals := g, mem := wm, stack := [] } with
  | trap => rw [hev] at hrun; cases hrun
  | ok cc st' =>
    rw [hev] at hrun
    obtain ⟨m', hevB, hA'⟩ := fEvalInstrs_sound hm fuel instrs { locals := args, globals := g, mem := wm, stack := [] } m hA cc st' hev
    cases cc with
    | br _ => cases hrun
    | normal | ret =>
      cases hrun
      refine ⟨m', ?_, hA'⟩
      unfold byteExecRaw; rw [hdec]; dsimp only; rw [hi]
      have hloc : lGet args = initLocals args := rfl
      dsimp only at hevB
      rw [← hloc, hevB]

def initGList : List UInt32 := (List.range 45).map postInitGlobals

theorem lGet_initGList : lGet initGList = postInitGlobals := by
  funext k
  by_cases hk : k < 45
  · revert k hk; decide
  · unfold lGet initGList
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 45 := ⟨k - 45, by omega⟩
    simp [postInitGlobals, initGlobals, beq_false_of_ne (show m + 45 ≠ 16 by omega)]

end Proofs.KernelWitness
