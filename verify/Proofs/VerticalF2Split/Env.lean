import Proofs.VerticalCore
import Proofs.ByteSteps
import Proofs.VerticalF2Split.CoreDecode

namespace VerticalSoundnessF2

open Wasm Kernel Spec Generated.Vertical Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalF2

-- =============================================================================
-- 1. Decoded ASTs for `$chk_check_type` (255) & `$chk_verify_decl_pair` (256)
-- =============================================================================

def chkCheckTypePrefix : List Instr :=
  [.localGet 0, .localGet 1, .call FuncId.chk_count_lam_forall, .localSet 7,
   .localGet 7, .i32Eqz,
   .ifElse .empty
     [.localGet 0, .call FuncId.infer_type, .localSet 13,
      .localGet 13, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
      .localGet 13, .localGet 1, .call FuncId.chk_require_def_eq_types, .ret]
     []]

set_option maxRecDepth 16384 in
theorem decode_chk_check_type_prefix :
    ∃ rest : List Instr,
      Decode.decodeBody rawBody_chk_check_type = some ⟨12, chkCheckTypePrefix ++ rest⟩ :=
  ⟨_, rfl⟩

def chkVerifyDeclPairPrefix : List Instr :=
  [.localGet 0, .localGet 1, .call FuncId.chk_count_lam_forall, .localSet 8,
   .localGet 8, .i32Eqz,
   .ifElse .empty
     [.localGet 1, .call FuncId.chk_infer_sort, .localSet 13,
      .localGet 13, .i32Const 0, .i32LtS, .ifElse .empty [.i32Const 0, .ret] [],
      .localGet 2, .localGet 13, .call FuncId.level_is_zero, .i32Eqz, .i32And,
      .ifElse .empty [.i32Const 3, .localGet 1, .localGet 13, .call FuncId.set_error, .i32Const 0, .ret] [],
      .localGet 0, .localGet 1, .call FuncId.chk_check_type, .ret]
     []]

set_option maxRecDepth 16384 in
theorem decode_chk_verify_decl_pair_prefix :
    ∃ rest : List Instr,
      Decode.decodeBody rawBody_chk_verify_decl_pair = some ⟨12, chkVerifyDeclPairPrefix ++ rest⟩ :=
  ⟨_, rfl⟩

-- =============================================================================
-- 2. Environment Congruence (`ExtendsVerticalEnv`) for Closed Call-Graph Lifting
-- =============================================================================

/-- `envM` agrees with `verticalEnv` on every function except the 2 `Wasm.Decode`-blocked
    leaf callees (`192 = $whnf_eval` and `225 = $chk_decl_alloc`). -/
def ExtendsVerticalEnv (envM : ModuleEnv) : Prop :=
  ∀ fidx : Nat, fidx ≠ 183 → fidx ≠ 216 → envM fidx = verticalEnv fidx

-- Syntactic check that an instruction (or instruction list) only calls functions satisfying `ok`.
mutual
  def instrCallsOnly (ok : Nat → Bool) : Instr → Bool
    | .call fidx => ok fidx
    | .callIndirect _ _ => false
    | .block _ body => instrsCallsOnly ok body
    | .loop _ body => instrsCallsOnly ok body
    | .ifElse _ th el => instrsCallsOnly ok th && instrsCallsOnly ok el
    | _ => true

  def instrsCallsOnly (ok : Nat → Bool) : List Instr → Bool
    | [] => true
    | i :: is => instrCallsOnly ok i && instrsCallsOnly ok is
end

-- Closed-set congruence: if `env1` and `env2` agree on all `ok` functions and every `ok`
-- function body only calls `ok` functions, then `byteEvalInstrs` is identical in `env1` and `env2`.
mutual
  theorem byteEvalInstr_congr {env1 env2 : ModuleEnv} {ok : Nat → Bool}
      (hagree : ∀ fidx, ok fidx = true → env1 fidx = env2 fidx)
      (hclosed : ∀ fidx spec body, ok fidx = true → env1 fidx = some spec →
        Decode.decodeBody spec.rawBytes = some body → instrsCallsOnly ok body.instrs = true) :
      ∀ (f : Nat) (i : Instr) (st : ByteState),
        instrCallsOnly ok i = true →
        byteEvalInstr env1 f i st = byteEvalInstr env2 f i st
    | 0, _, _, _ => rfl
    | f + 1, .call fidx, st, hok => by
      simp only [instrCallsOnly] at hok
      simp only [byteEvalInstr, hagree fidx hok]
      cases hsp : env2 fidx with
      | none => rfl
      | some spec =>
        dsimp only
        cases hdec : Decode.decodeBody spec.rawBytes with
        | none => rfl
        | some body =>
          dsimp only
          cases hpop : popArgs spec.numParams st.stack with
          | none => rfl
          | some p =>
            dsimp only
            have h1 : env1 fidx = some spec := by rw [hagree fidx hok]; exact hsp
            have hbodyOk := hclosed fidx spec body hok h1 hdec
            rw [byteEvalInstrs_congr hagree hclosed f body.instrs _ hbodyOk]
    | f + 1, .block bt body, st, hok => by
      simp only [instrCallsOnly] at hok
      simp only [byteEvalInstr, byteEvalInstrs_congr hagree hclosed f body st hok]
    | f + 1, .loop bt body, st, hok => by
      simp only [instrCallsOnly] at hok
      simp only [byteEvalInstr]
      rw [byteEvalInstrs_congr hagree hclosed f body st hok]
      cases byteEvalInstrs env2 f body st with
      | trap _ => rfl
      | ok cb st1 =>
        cases cb with
        | normal | ret => rfl
        | br d =>
          cases d with
          | succ _ => rfl
          | zero => exact byteEvalInstr_congr hagree hclosed f (.loop bt body) st1 hok
    | f + 1, .ifElse bt th el, st, hok => by
      simp only [instrCallsOnly, Bool.and_eq_true] at hok
      simp only [byteEvalInstr]
      cases st.stack with
      | nil => rfl
      | cons cond rest =>
        dsimp only
        by_cases hc : (cond != 0) = true
        · simp only [hc, ↓reduceIte]
          rw [byteEvalInstrs_congr hagree hclosed f th _ hok.1]
        · simp only [hc, Bool.false_eq_true, ↓reduceIte]
          rw [byteEvalInstrs_congr hagree hclosed f el _ hok.2]
    | f + 1, .callIndirect _ _, _, hok => by simp [instrCallsOnly] at hok
    | f + 1, .nop, _, _ | f + 1, .unreachable, _, _ | f + 1, .drop, _, _ | f + 1, .select, _, _
    | f + 1, .ret, _, _ | f + 1, .br _, _, _ | f + 1, .brIf _, _, _ | f + 1, .localGet _, _, _
    | f + 1, .localSet _, _, _ | f + 1, .localTee _, _, _ | f + 1, .globalGet _, _, _
    | f + 1, .globalSet _, _, _ | f + 1, .i32Load _ _, _, _ | f + 1, .i64Load _ _, _, _
    | f + 1, .i32Load8U _ _, _, _
    | f + 1, .i32Store _ _, _, _ | f + 1, .i64Store _ _, _, _ | f + 1, .i32Store8 _ _, _, _
    | f + 1, .memoryCopy, _, _ | f + 1, .memoryFill, _, _
    | f + 1, .i32Const _, _, _ | f + 1, .i64Const _, _, _
    | f + 1, .i32Eqz, _, _ | f + 1, .i32Eq, _, _ | f + 1, .i32Ne, _, _
    | f + 1, .i32LtS, _, _ | f + 1, .i32LtU, _, _ | f + 1, .i32GtS, _, _ | f + 1, .i32GtU, _, _
    | f + 1, .i32LeS, _, _ | f + 1, .i32LeU, _, _ | f + 1, .i32GeS, _, _ | f + 1, .i32GeU, _, _
    | f + 1, .i64Eq, _, _ | f + 1, .i64Ne, _, _
    | f + 1, .i32Add, _, _ | f + 1, .i32Sub, _, _ | f + 1, .i32Mul, _, _ | f + 1, .i32And, _, _
    | f + 1, .i32Or, _, _ | f + 1, .i32Xor, _, _ | f + 1, .i32Shl, _, _ | f + 1, .i32ShrS, _, _
    | f + 1, .i32ShrU, _, _ | f + 1, .i64Or, _, _ | f + 1, .i64Shl, _, _ | f + 1, .i64ExtendI32U, _, _ => rfl

  theorem byteEvalInstrs_congr {env1 env2 : ModuleEnv} {ok : Nat → Bool}
      (hagree : ∀ fidx, ok fidx = true → env1 fidx = env2 fidx)
      (hclosed : ∀ fidx spec body, ok fidx = true → env1 fidx = some spec →
        Decode.decodeBody spec.rawBytes = some body → instrsCallsOnly ok body.instrs = true) :
      ∀ (f : Nat) (is : List Instr) (st : ByteState),
        instrsCallsOnly ok is = true →
        byteEvalInstrs env1 f is st = byteEvalInstrs env2 f is st
    | 0, _, _, _ => rfl
    | f + 1, [], _, _ => rfl
    | f + 1, i :: is, st, hok => by
      simp only [instrsCallsOnly, Bool.and_eq_true] at hok
      simp only [byteEvalInstrs]
      rw [byteEvalInstr_congr hagree hclosed f i st hok.1]
      cases byteEvalInstr env2 f i st with
      | trap _ => rfl
      | ok c st1 =>
        cases c with
        | normal => exact byteEvalInstrs_congr hagree hclosed f is st1 hok.2
        | br _ | ret => rfl
end

/-- Closed set of pure checker/validator function IDs (none of which touch `192` or `225`). -/
def isPureCheckFn (fidx : Nat) : Bool :=
  fidx == 4 || fidx == 11 || fidx == 32 || fidx == 49 ||
  fidx == 206 || fidx == 207 || fidx == 208 || fidx == 209 || fidx == 210 ||
  fidx == 211 || fidx == 212 || fidx == 213 || fidx == 214 || fidx == 215 ||
  fidx == 217 || fidx == 218 || fidx == 219 || fidx == 220 || fidx == 223 || fidx == 271

set_option maxRecDepth 32768 in
theorem pureCheckFn_closed :
    ∀ fidx spec body, isPureCheckFn fidx = true → verticalEnv fidx = some spec →
      Decode.decodeBody spec.rawBytes = some body → instrsCallsOnly isPureCheckFn body.instrs = true := by
  intro fidx spec body hok hv hdec
  have hmain : ∀ id, isPureCheckFn id = true →
      (match verticalEnv id with
       | some s => match Decode.decodeBody s.rawBytes with
         | some b => instrsCallsOnly isPureCheckFn b.instrs
         | none => false
       | none => false) = true := by
    intro id hid
    simp only [isPureCheckFn, Bool.or_eq_true, beq_iff_eq] at hid
    repeat (rcases hid with hid | rfl)
    all_goals ((try cases hid); rfl)
  have hm := hmain fidx hok
  simp only [hv, hdec] at hm
  exact hm

theorem byteEvalInstrs_pureCheck_to_vertical {envM : ModuleEnv} (hext : ExtendsVerticalEnv envM)
    {fidx : Nat} (hok : isPureCheckFn fidx = true) {spec : FuncSpec} {body : FuncBody}
    (hv : verticalEnv fidx = some spec) (hdec : Decode.decodeBody spec.rawBytes = some body)
    {f : Nat} {st : ByteState} :
    byteEvalInstrs envM f body.instrs st = byteEvalInstrs verticalEnv f body.instrs st := by
  have hagree : ∀ idx, isPureCheckFn idx = true → verticalEnv idx = envM idx := by
    intro idx h
    have h192 : idx ≠ 183 := by intro heq; subst heq; simp [isPureCheckFn] at h
    have h225 : idx ≠ 216 := by intro heq; subst heq; simp [isPureCheckFn] at h
    exact (hext idx h192 h225).symm
  exact (byteEvalInstrs_congr hagree pureCheckFn_closed f body.instrs st
    (pureCheckFn_closed fidx spec body hok hv hdec)).symm

-- =============================================================================
-- 5. Real Wasm32 `$ensure_sort` (235) Soundness
-- =============================================================================

theorem call_inv_spec_body {envM : ModuleEnv} {f : Nat} {fidx : Nat} {is : List Instr}
    {st st' : ByteState} {c : Control}
    (h : byteEvalInstrs envM f (.call fidx :: is) st = .ok c st') :
    ∃ spec body, envM fidx = some spec ∧ Decode.decodeBody spec.rawBytes = some body := by
  cases f with
  | zero => cases h
  | succ f' =>
    cases f' with
    | zero => simp [byteEvalInstrs, byteEvalInstr] at h
    | succ f'' =>
      simp only [byteEvalInstrs, byteEvalInstr] at h
      cases hsp : envM fidx with
      | none => simp [hsp] at h
      | some spec =>
        simp only [hsp] at h
        cases hdec : Decode.decodeBody spec.rawBytes with
        | none => simp [hdec] at h
        | some body => exact ⟨spec, body, rfl, hdec⟩
theorem step_i32LtS {env : ModuleEnv} {fuel : Nat} {is : List Instr}
    {locals globals : Nat → UInt32} {mem : ByteMem} {a b : UInt32} {rest : List UInt32}
    {c : Control} {st' : ByteState}
    (h : byteEvalInstrs env fuel (.i32LtS :: is) ⟨locals, globals, mem, b :: a :: rest⟩ = .ok c st') :
    ∃ fuel', fuel' < fuel ∧
      byteEvalInstrs env fuel' is ⟨locals, globals, mem, boolToU32 (decide (toInt32 a < toInt32 b)) :: rest⟩ = .ok c st' := by
  cases fuel with
  | zero => cases h
  | succ f' =>
    cases f' with
    | zero => simp [byteEvalInstrs, byteEvalInstr] at h
    | succ f'' => exact ⟨f'' + 1, by omega, h⟩

/-- Mathematical `VDecl` corresponding to Wasm `$chk_add_decl` kind (`1 = axiom`, `2 = def`, `3 = thm`). -/
def mkDeclOfKind (kind : UInt32) (name : VName) (lps : List VName) (ty val : VExpr) (hints : UInt32) : VDecl :=
  if kind == 1 then .axiom name lps ty
  else if kind == 2 then .defn name lps ty val hints
  else .thm name lps ty val


end VerticalSoundnessF2
