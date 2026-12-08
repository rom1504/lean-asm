import Proofs.VerticalF2Split.Env
import Proofs.VerticalF2Split.CoreSubst
import Proofs.VerticalMid

namespace VerticalSoundnessF2

open Wasm Kernel Spec Generated.Vertical Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf Proofs.VerticalMid Proofs.VerticalF2

-- =============================================================================
-- 6. Lifting F1 Helpers, `$infer_type` (253), & `$env_insert` (233) to `envM`
-- =============================================================================

/-- Closed set of all F1 helper functions + `$bump_cache_epoch` (11) + `$env_insert` (233)
    plus any `none` functions in `verticalEnv` (other than `192` and `225`). -/
def isF1HelperId (fidx : Nat) : Bool :=
  fidx == 4 || fidx == 7 || fidx == 11 || fidx == 12 || fidx == 13 || fidx == 18 ||
  fidx == 20 || fidx == 28 || fidx == 29 || fidx == 30 || fidx == 32 || fidx == 33 ||
  fidx == 34 || fidx == 35 || fidx == 43 || fidx == 49 || fidx == 52 || fidx == 55 ||
  fidx == 63 || fidx == 66 || fidx == 72 || fidx == 73 || fidx == 79 || fidx == 80 ||
  fidx == 90 || fidx == 117 || fidx == 121 || fidx == 129 ||
  fidx == 148 || fidx == 206 || fidx == 207 || fidx == 208 || fidx == 209 || fidx == 210 ||
  fidx == 211 || fidx == 212 || fidx == 213 || fidx == 214 || fidx == 215 || fidx == 217 ||
  fidx == 218 || fidx == 219 || fidx == 220 || fidx == 223 || fidx == 224 || fidx == 230 ||
  fidx == 231 || fidx == 271

def isF1HelperFn (fidx : Nat) : Bool :=
  fidx != 183 && fidx != 216 &&
  match verticalEnv fidx with
  | none => true
  | some _ => isF1HelperId fidx

set_option maxRecDepth 65536 in
theorem f1HelperFn_closed :
    ∀ fidx spec body, isF1HelperFn fidx = true → verticalEnv fidx = some spec →
      Decode.decodeBody spec.rawBytes = some body → instrsCallsOnly isF1HelperFn body.instrs = true := by
  intro fidx spec body hok hv hdec
  unfold isF1HelperFn at hok
  rw [hv] at hok
  simp only [Bool.and_eq_true] at hok
  have hid : isF1HelperId fidx = true := hok.2
  have hmain : ∀ id, isF1HelperId id = true →
      (match verticalEnv id with
       | some s => match Decode.decodeBody s.rawBytes with
         | some b => instrsCallsOnly isF1HelperFn b.instrs
         | none => false
       | none => false) = true := by
    intro id h
    simp only [isF1HelperId, Bool.or_eq_true, beq_iff_eq] at h
    repeat (rcases h with h | rfl)
    all_goals ((try cases h); rfl)
  have hm := hmain fidx hid
  simp only [hv, hdec] at hm
  exact hm

theorem byteEvalInstrs_f1Helper_to_vertical {envM : ModuleEnv} (hext : ExtendsVerticalEnv envM)
    {is : List Instr} (hok : instrsCallsOnly isF1HelperFn is = true)
    {f : Nat} {st : ByteState} :
    byteEvalInstrs envM f is st = byteEvalInstrs verticalEnv f is st := by
  have hagree : ∀ idx, isF1HelperFn idx = true → verticalEnv idx = envM idx := by
    intro idx h
    unfold isF1HelperFn at h
    simp only [Bool.and_eq_true, bne_iff_ne] at h
    exact (hext idx h.1.1 h.1.2).symm
  exact (byteEvalInstrs_congr hagree f1HelperFn_closed f is st hok).symm

-- Read-only check: an instruction list with no stores, no globalSets, and only read-only callees
-- never mutates `globals` or `mem`.
mutual
  def instrReadOnly (ok : Nat → Bool) : Instr → Bool
    | .globalSet _ | .i32Store _ _ | .i64Store _ _ | .i32Store8 _ _ | .memoryCopy | .memoryFill
    | .callIndirect _ _ => false
    | .call fidx => ok fidx
    | .block _ body => instrsReadOnly ok body
    | .loop _ body => instrsReadOnly ok body
    | .ifElse _ th el => instrsReadOnly ok th && instrsReadOnly ok el
    | _ => true

  def instrsReadOnly (ok : Nat → Bool) : List Instr → Bool
    | [] => true
    | i :: is => instrReadOnly ok i && instrsReadOnly ok is
end

mutual
  theorem byteEvalInstr_readOnly {envM : ModuleEnv} {ok : Nat → Bool}
      (hclosed : ∀ fidx spec body, ok fidx = true → envM fidx = some spec →
        Decode.decodeBody spec.rawBytes = some body → instrsReadOnly ok body.instrs = true) :
      ∀ (f : Nat) (i : Instr) (st : ByteState) (c : Control) (st' : ByteState),
        instrReadOnly ok i = true →
        byteEvalInstr envM f i st = .ok c st' →
        st'.globals = st.globals ∧ st'.mem = st.mem
    | 0, _, _, _, _, _, h => by cases h
    | f + 1, .call fidx, st, c, st', hok, h => by
      simp only [instrReadOnly] at hok
      simp only [byteEvalInstr] at h
      cases hsp : envM fidx with
      | none => simp [hsp] at h
      | some spec =>
        simp only [hsp] at h
        cases hdec : Decode.decodeBody spec.rawBytes with
        | none => simp [hdec] at h
        | some body =>
          simp only [hdec] at h
          cases hpop : popArgs spec.numParams st.stack with
          | none => simp [hpop] at h
          | some p =>
            simp only [hpop] at h
            cases hev : byteEvalInstrs envM f body.instrs
                { locals := initLocals p.1, globals := st.globals, mem := st.mem, stack := [] } with
            | trap _ => simp [hev] at h
            | ok cc resSt =>
              simp only [hev] at h
              have ⟨hg, hm⟩ := byteEvalInstrs_readOnly hclosed f body.instrs _ cc resSt
                (hclosed fidx spec body hok hsp hdec) hev
              cases cc with
              | normal | ret =>
                simp only at h
                cases ht : takeResults spec.numResults resSt.stack with
                | none => simp [ht] at h
                | some ret =>
                  simp only [ht] at h
                  cases h; exact ⟨hg, hm⟩
              | br _ => simp at h
    | f + 1, .block _ body, st, c, st', hok, h => by
      simp only [instrReadOnly] at hok
      simp only [byteEvalInstr] at h
      cases hev : byteEvalInstrs envM f body st with
      | trap _ => simp [hev] at h
      | ok cb st1 =>
        simp only [hev] at h
        have ⟨hg, hm⟩ := byteEvalInstrs_readOnly hclosed f body st cb st1 hok hev
        cases cb with
        | normal | ret => cases h; exact ⟨hg, hm⟩
        | br d => cases d <;> (cases h; exact ⟨hg, hm⟩)
    | f + 1, .loop bt body, st, c, st', hok, h => by
      simp only [instrReadOnly] at hok
      simp only [byteEvalInstr] at h
      cases hev : byteEvalInstrs envM f body st with
      | trap _ => simp [hev] at h
      | ok cb st1 =>
        simp only [hev] at h
        have ⟨hg1, hm1⟩ := byteEvalInstrs_readOnly hclosed f body st cb st1 hok hev
        cases cb with
        | normal | ret => cases h; exact ⟨hg1, hm1⟩
        | br d =>
          cases d with
          | succ _ => cases h; exact ⟨hg1, hm1⟩
          | zero =>
            have ⟨hg2, hm2⟩ := byteEvalInstr_readOnly hclosed f (.loop bt body) st1 c st' hok h
            exact ⟨hg2.trans hg1, hm2.trans hm1⟩
    | f + 1, .ifElse _ th el, st, c, st', hok, h => by
      simp only [instrReadOnly, Bool.and_eq_true] at hok
      simp only [byteEvalInstr] at h
      cases hst : st.stack with
      | nil => simp [hst] at h
      | cons cond rest =>
        simp only [hst] at h
        by_cases hc : (cond != 0) = true
        · simp only [hc, ↓reduceIte] at h
          cases hev : byteEvalInstrs envM f th { st with stack := rest } with
          | trap _ => simp [hev] at h
          | ok cb st1 =>
            simp only [hev] at h
            have ⟨hg, hm⟩ := byteEvalInstrs_readOnly hclosed f th _ cb st1 hok.1 hev
            cases cb with
            | normal | ret => cases h; exact ⟨hg, hm⟩
            | br d => cases d <;> (cases h; exact ⟨hg, hm⟩)
        · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
          cases hev : byteEvalInstrs envM f el { st with stack := rest } with
          | trap _ => simp [hev] at h
          | ok cb st1 =>
            simp only [hev] at h
            have ⟨hg, hm⟩ := byteEvalInstrs_readOnly hclosed f el _ cb st1 hok.2 hev
            cases cb with
            | normal | ret => cases h; exact ⟨hg, hm⟩
            | br d => cases d <;> (cases h; exact ⟨hg, hm⟩)
    | f + 1, .globalSet _, _, _, _, hok, _ => by simp [instrReadOnly] at hok
    | f + 1, .i32Store _ _, _, _, _, hok, _ => by simp [instrReadOnly] at hok
    | f + 1, .i64Store _ _, _, _, _, hok, _ => by simp [instrReadOnly] at hok
    | f + 1, .i32Store8 _ _, _, _, _, hok, _ => by simp [instrReadOnly] at hok
    | f + 1, .memoryCopy, _, _, _, hok, _ => by simp [instrReadOnly] at hok
    | f + 1, .memoryFill, _, _, _, hok, _ => by simp [instrReadOnly] at hok
    | f + 1, .callIndirect _ _, _, _, _, hok, _ => by simp [instrReadOnly] at hok
    | f + 1, .unreachable, _, _, _, _, h => by cases h
    | f + 1, .nop, _, _, _, _, h
    | f + 1, .drop, _, _, _, _, h | f + 1, .select, _, _, _, _, h
    | f + 1, .ret, _, _, _, _, h | f + 1, .br _, _, _, _, _, h
    | f + 1, .brIf _, _, _, _, _, h | f + 1, .localGet _, _, _, _, _, h
    | f + 1, .localSet _, _, _, _, _, h | f + 1, .localTee _, _, _, _, _, h
    | f + 1, .globalGet _, _, _, _, _, h | f + 1, .i32Load _ _, _, _, _, _, h
    | f + 1, .i64Load _ _, _, _, _, _, h
    | f + 1, .i32Load8U _ _, _, _, _, _, h | f + 1, .i32Const _, _, _, _, _, h
    | f + 1, .i64Const _, _, _, _, _, h
    | f + 1, .i32Eqz, _, _, _, _, h | f + 1, .i32Eq, _, _, _, _, h
    | f + 1, .i32Ne, _, _, _, _, h | f + 1, .i32LtS, _, _, _, _, h
    | f + 1, .i32LtU, _, _, _, _, h | f + 1, .i32GtS, _, _, _, _, h
    | f + 1, .i32GtU, _, _, _, _, h | f + 1, .i32LeS, _, _, _, _, h
    | f + 1, .i32LeU, _, _, _, _, h | f + 1, .i32GeS, _, _, _, _, h
    | f + 1, .i32GeU, _, _, _, _, h | f + 1, .i64Eq, _, _, _, _, h
    | f + 1, .i64Ne, _, _, _, _, h | f + 1, .i64Or, _, _, _, _, h
    | f + 1, .i64Shl, _, _, _, _, h | f + 1, .i64ExtendI32U, _, _, _, _, h
    | f + 1, .i32Add, _, _, _, _, h
    | f + 1, .i32Sub, _, _, _, _, h | f + 1, .i32Mul, _, _, _, _, h
    | f + 1, .i32And, _, _, _, _, h | f + 1, .i32Or, _, _, _, _, h
    | f + 1, .i32Xor, _, _, _, _, h | f + 1, .i32Shl, _, _, _, _, h
    | f + 1, .i32ShrS, _, _, _, _, h | f + 1, .i32ShrU, _, _, _, _, h => by
      simp only [byteEvalInstr] at h
      repeat (split at h <;> try cases h)
      all_goals (try (cases h; exact ⟨rfl, rfl⟩))
      all_goals exact ⟨rfl, rfl⟩

  theorem byteEvalInstrs_readOnly {envM : ModuleEnv} {ok : Nat → Bool}
      (hclosed : ∀ fidx spec body, ok fidx = true → envM fidx = some spec →
        Decode.decodeBody spec.rawBytes = some body → instrsReadOnly ok body.instrs = true) :
      ∀ (f : Nat) (is : List Instr) (st : ByteState) (c : Control) (st' : ByteState),
        instrsReadOnly ok is = true →
        byteEvalInstrs envM f is st = .ok c st' →
        st'.globals = st.globals ∧ st'.mem = st.mem
    | 0, _, _, _, _, _, h => by cases h
    | f + 1, [], st, _, _, _, h => by simp [byteEvalInstrs] at h; rcases h with ⟨_, rfl⟩; exact ⟨rfl, rfl⟩
    | f + 1, i :: is, st, c, st', hok, h => by
      simp only [instrsReadOnly, Bool.and_eq_true] at hok
      simp only [byteEvalInstrs] at h
      cases hev : byteEvalInstr envM f i st with
      | trap _ => simp [hev] at h
      | ok ci st1 =>
        simp only [hev] at h
        have ⟨hg1, hm1⟩ := byteEvalInstr_readOnly hclosed f i st ci st1 hok.1 hev
        cases ci with
        | normal =>
          have ⟨hg2, hm2⟩ := byteEvalInstrs_readOnly hclosed f is st1 c st' hok.2 h
          exact ⟨hg2.trans hg1, hm2.trans hm1⟩
        | br _ | ret => cases h; exact ⟨hg1, hm1⟩
end

/-- `$env_find` (232) never mutates `mem`, and never mutates `globals` when `1 < g 5 ∨ g 40 = 65535`. -/
theorem eval_env_find_readOnly {envM : ModuleEnv} (hext : ExtendsVerticalEnv envM)
    {f : Nat} {st st' : ByteState} {c : Control}
    (hgInit : 1 < (st.globals 5).toNat ∨ st.globals 40 = 65535)
    (h : byteEvalInstrs envM f envFindInstrs st = .ok c st') :
    st'.globals = st.globals ∧ st'.mem = st.mem := by
  unfold envFindInstrs at h
  obtain ⟨_, _, h⟩ := step_globalGet h
  obtain ⟨_, _, h⟩ := step_i32Const h
  obtain ⟨_, _, h⟩ := step_i32LeU h
  by_cases hle : (st.globals 5) ≤ 1
  · have ht : (boolToU32 (st.globals 5 ≤ 1) != 0) = true := by simp [hle, boolToU32]
    obtain ⟨_, _, _, _, _, _, hth, hrest⟩ := step_ifElse_true ht h
    obtain ⟨_, _, hth⟩ := step_i32Const hth
    obtain ⟨_, _, hth⟩ := step_globalSet hth
    obtain ⟨_, _, hth⟩ := step_i32Const hth
    obtain ⟨rfl, rfl⟩ := step_ret hth
    rcases hrest with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
    · cases h1
    · cases h1
    · cases h1
    · have hg40 : st.globals 40 = 65535 := by
        rcases hgInit with hgt | heq
        · have : (st.globals 5).toNat ≤ 1 := hle; omega
        · exact heq
      refine ⟨?_, rfl⟩
      funext k
      simp only [setAt]
      by_cases hk : k = 40
      · subst hk; simp [hg40]
      · simp [beq_false_of_ne hk]
  · have hf : (boolToU32 (decide (st.globals 5 ≤ 1)) != 0) = false := by
      simp [hle, boolToU32]
    obtain ⟨_, _, h⟩ := step_ifElse_false_empty hf h
    let ok : Nat → Bool := fun id => id == 213 || id == 214
    have hcl : ∀ fidx spec body, ok fidx = true → envM fidx = some spec →
        Decode.decodeBody spec.rawBytes = some body → instrsReadOnly ok body.instrs = true := by
      intro fidx spec body hok hsp hdec
      simp only [ok, Bool.or_eq_true, beq_iff_eq] at hok
      rcases hok with rfl | rfl
      · rw [hext 213 (by decide) (by decide)] at hsp
        have hv : verticalEnv 213 = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_decl_addr } := rfl
        rw [hv] at hsp; cases hsp; rw [decode_chk_decl_addr] at hdec; cases hdec; rfl
      · rw [hext 214 (by decide) (by decide)] at hsp
        have hv : verticalEnv 214 = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_name_hash } := rfl
        rw [hv] at hsp; cases hsp; rw [decode_chk_name_hash] at hdec; cases hdec; rfl
    exact byteEvalInstrs_readOnly hcl _ _ _ c st' rfl h


end VerticalSoundnessF2
