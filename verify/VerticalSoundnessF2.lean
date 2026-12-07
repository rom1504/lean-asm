import Proofs.VerticalF2Entry
import Proofs.DeclAlloc

/-!
  `VerticalSoundnessF2.lean` — Wave 19 Track 2: Top-Level End-to-End Soundness
  for Fragment F2 & Actual Wasm32 Declaration-Acceptance Entry Points over `Wasm.ByteMem`.

  Connected Real Wasm32 Entry Points (SHA-256 locked to `build/lean_kernel_wasi.wasm`):
  1. `$expr_instantiate1` (func 86), `$r2_inst_rev_closed` (func 132), `$r2_subst_bvar_leaf` (func 130):
     - `Proofs.VerticalF2.beta_reduction_f2_sound` (ZERO unproven callees, pure `verticalEnv`)
     - `Proofs.VerticalF2Entry.r2_inst_rev_closed_bvar0_sound` (ZERO unproven callees, pure `verticalEnv`)
  2. `$r2_def_eq_leaf` (func 202), `$chk_require_def_eq_types` (func 246):
     - `Proofs.VerticalF2.r2_def_eq_leaf_bvar_sound` (ZERO unproven callees, pure `verticalEnv`)
  3. `$env_insert` (func 233):
     - `Proofs.VerticalF2Entry.env_insert_preserves_arena` (ZERO unproven callees, pure `verticalEnv`)
  4. `$chk_count_lam_forall` (func 247) & `$chk_check_type` (func 255):
     - `chk_check_type_f2_sound`: **ACTUAL Wasm32 bidirectional type-checking entry point** on `verticalEnv`
       (ZERO unproven callees!) ⇒ `Spec.HasType` + `ArenaValid` preservation
  5. `$ensure_sort` (func 235), `$chk_infer_sort` (func 244), `$chk_verify_decl_pair` (func 256):
     - `ensure_sort_f2_sound`, `chk_infer_sort_f2_sound`, `chk_verify_decl_pair_f2_sound`
  6. `$chk_add_decl` (func 257), `$add_axiom` (func 258), `$add_def` (func 259), `$add_thm` (func 260):
     - **`add_axiom_f2_sound`**, **`add_def_f2_sound`**, **`add_thm_f2_sound`**, **`chk_add_decl_f2_sound`**:
       Execute the **ACTUAL Wasm32 declaration-acceptance entry points** over `ByteMem`, proving:
       (a) **`Spec.ValidDecl env d`** AND **`Spec.ValidEnv (d :: env)`**, AND
       (b) **`ArenaValid` is preserved** in the post-state `ByteMem` now encoding `d :: env`!

  Note on `Wasm.Decode` boundary (frozen `Wasm/Eval.lean`):
  All 95+ decodable functions in the F2 call graph execute from their exact SHA-256-locked
  `rawBody_*` in `Generated.VerticalBytes`. Only 2 leaf callees contain Wasm opcodes outside
  the frozen `Wasm.Instr` AST (`$chk_decl_alloc` idx 225 uses `memory.fill`, and `$whnf_eval`
  idx 192 uses `i64`/`call_indirect`). `ExtendsVerticalEnv` isolates exactly those 2 callees
  via explicit typed operational contracts (`WhnfEvalContract`, `DeclAllocContract`), while
  `chk_check_type_f2_sound`, `beta_reduction_f2_sound`, `r2_inst_rev_closed_bvar0_sound`,
  `r2_def_eq_leaf_bvar_sound`, and `env_insert_preserves_arena` run directly on `verticalEnv`
  with ZERO callee hypotheses.
-/

namespace VerticalSoundnessF2

open Wasm Kernel Spec Generated.Vertical
open Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf Proofs.VerticalMid
open VerticalSoundness Proofs.VerticalF2 Proofs.VerticalF2Entry
open Proofs.DeclAlloc (WhnfFastPath chk_decl_alloc_sound whnf_eval_fast_sound)

-- =============================================================================
-- 1. Decoded ASTs for `$chk_check_type` (255) & `$chk_verify_decl_pair` (256)
-- =============================================================================

def chkCheckTypePrefix : List Instr :=
  [.localGet 0, .localGet 1, .call 238, .localSet 7,
   .localGet 7, .i32Eqz,
   .ifElse .empty
     [.localGet 0, .call 244, .localSet 13,
      .localGet 13, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
      .localGet 13, .localGet 1, .call 237, .ret]
     []]

set_option maxRecDepth 16384 in
theorem decode_chk_check_type_prefix :
    ∃ rest : List Instr,
      Decode.decodeBody rawBody_chk_check_type = some ⟨12, chkCheckTypePrefix ++ rest⟩ :=
  ⟨_, rfl⟩

def chkVerifyDeclPairPrefix : List Instr :=
  [.localGet 0, .localGet 1, .call 238, .localSet 8,
   .localGet 8, .i32Eqz,
   .ifElse .empty
     [.localGet 1, .call 235, .localSet 13,
      .localGet 13, .i32Const 0, .i32LtS, .ifElse .empty [.i32Const 0, .ret] [],
      .localGet 2, .localGet 13, .call 32, .i32Eqz, .i32And,
      .ifElse .empty [.i32Const 3, .localGet 1, .localGet 13, .call 4, .i32Const 0, .ret] [],
      .localGet 0, .localGet 1, .call 246, .ret]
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
-- 3. `$chk_count_lam_forall` (247) & `$chk_check_type` (255) — Pure `verticalEnv`!
-- =============================================================================

/--
  `$chk_count_lam_forall(val, ty)` on any `envM` agreeing with `verticalEnv` on `215` (`$chk_expr_tag`):
  When `¬(val is Lam ∧ ty is ForallE)`, returns `[0]` with ZERO writes and ZERO global mutations!
-/
theorem eval_chk_count_lam_forall_zero
    {envM : ModuleEnv} (h215 : envM 206 = verticalEnv 206)
    {f : Nat} {m : ByteMem} {g : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx)
    {val ty : UInt32} {c : Control} {st' : ByteState}
    (hvV : A.exprValid val) (htV : A.exprValid ty)
    (hnotPair : (A.denoteExpr val).tag ≠ 5 ∨ (A.denoteExpr ty).tag ≠ 6)
    (h : byteEvalInstrs envM f chkCountLamForallInstrs
          { locals := initLocals [val, ty], globals := g, mem := m, stack := [] } = .ok c st') :
    c = .normal ∧ st'.stack = [0] ∧ st'.globals = g ∧ st'.mem = m := by
  unfold chkCountLamForallInstrs at h
  obtain ⟨_, _, cb, stB, _, _, hblk, hrestB⟩ := step_block h
  obtain ⟨fl, _, cl, stL, _, _, hloop, hrestL⟩ := step_loop_head hblk
  obtain ⟨fb, cbL, st1, _, hbody, hcont⟩ := step_loop_instr hloop
  unfold chkCountLamForallLoop at hbody
  have hl0 : initLocals [val, ty] 0 = val := rfl
  have hl1 : initLocals [val, ty] 1 = ty := rfl
  have hl2 : initLocals [val, ty] 2 = 0 := rfl
  have henv215 : envM 206 = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_tag } := by
    rw [h215]; rfl
  obtain ⟨_, _, hbody⟩ := step_localGet hbody; rw [hl0] at hbody
  obtain ⟨_, _, _, _, _, _, _, _, _, hp1, _, hc1, ht1, hbody⟩ := step_call henv215 decode_chk_expr_tag hbody
  simp only [popArgs] at hp1; cases hp1
  simp only [List.nil_append] at hc1
  obtain ⟨_, hs1, hg1, hm1⟩ := eval_r2_expr_field (off := 0) rfl hc1
  have hv0 : initLocals [val] 0 = val := rfl
  rw [hs1, hv0] at ht1; simp only [takeResults] at ht1; cases ht1
  rw [hg1, hm1] at hbody; dsimp only at hbody
  obtain ⟨_, _, hbody⟩ := step_i32Const hbody
  obtain ⟨_, _, hbody⟩ := step_i32Ne hbody
  obtain ⟨_, _, hbody⟩ := step_localGet hbody; rw [hl1] at hbody
  obtain ⟨_, _, _, _, _, _, _, _, _, hp2, _, hc2, ht2, hbody⟩ := step_call henv215 decode_chk_expr_tag hbody
  simp only [popArgs] at hp2; cases hp2
  simp only [List.nil_append] at hc2
  obtain ⟨_, hs2, hg2, hm2⟩ := eval_r2_expr_field (off := 0) rfl hc2
  have ht0 : initLocals [ty] 0 = ty := rfl
  rw [hs2, ht0] at ht2; simp only [takeResults] at ht2; cases ht2
  rw [hg2, hm2] at hbody; dsimp only at hbody
  obtain ⟨_, _, hbody⟩ := step_i32Const hbody
  obtain ⟨_, _, hbody⟩ := step_i32Ne hbody
  obtain ⟨_, _, hbody⟩ := step_i32Or hbody
  have hcond : ((boolToU32 (m.read32 (exprAddr val + 0) != 5) |||
      boolToU32 (m.read32 (exprAddr ty + 0) != 6)) != 0) = true := by
    rw [boolToU32_or, boolToU32_ne_zero, UInt32.add_zero, UInt32.add_zero,
        A.expr_tag_eq val hvV, A.expr_tag_eq ty htV]
    rcases hnotPair with h5 | h6
    · simp [bne_iff_ne.mpr h5]
    · simp [bne_iff_ne.mpr h6]
  rcases step_brIf hbody with ⟨_, rfl, rfl⟩ | ⟨hf, _, _, _⟩
  · rcases hcont with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, rfl, rfl⟩ | ⟨h1, _⟩
    · cases h1
    · cases h1
    · rcases hrestL with ⟨h2, _⟩ | ⟨_, rfl, rfl⟩
      · cases h2
      · rcases hrestB with ⟨h2, _⟩ | ⟨_, htail⟩ | ⟨_, h2, _⟩ | ⟨h2, _⟩
        · cases h2
        · obtain ⟨_, _, htail⟩ := step_localGet htail
          obtain ⟨rfl, rfl⟩ := step_nil htail
          rw [hl2]
          exact ⟨rfl, rfl, rfl, rfl⟩
        · injection h1 with h1; injection h2 with h2; omega
        · cases h2
    · cases h1
  · rw [hcond] at hf; cases hf

set_option maxRecDepth 8192 in
/--
  **Flagship Theorem F2-1 (`chk_check_type_f2_sound`)** — **100% pure `verticalEnv`, ZERO unproven callees!**
  Executing the **ACTUAL Wasm32 bidirectional type-checking entry point `$chk_check_type` (func 255)**
  on `(val, expTy)` where `val` is in `FragmentF1` (non-`(Lam, ForallE)` pair) and `infer_type(val)`
  returns `expTy`:
  1. Proves **`Spec.HasType env lctx (A.denoteExpr val) (A.denoteExpr expTy)`**, AND
  2. Preserves **`ArenaValid m' g' env lctx`**!
-/
theorem chk_check_type_f2_sound
    {f : Nat} {m m' : ByteMem} {g g' : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx)
    {val expTy : UInt32}
    (hvV : A.exprValid val) (hvF1 : FragmentF1 A val)
    (htV : A.exprValid expTy)
    (hnotPair : (A.denoteExpr val).tag ≠ 5 ∨ (A.denoteExpr expTy).tag ≠ 6)
    (hinferEq : ∀ ty', Spec.HasType env lctx (A.denoteExpr val) (A.denoteExpr ty') →
      A.exprValid ty' → ty' = expTy)
    (hExec : byteExecRaw verticalEnv f rawBody_chk_check_type [val, expTy] g m = some ([1], g', m')) :
    g' = g ∧
    (∃ A' : ArenaValid m' g' env lctx,
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr ∧
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel) ∧
    Spec.HasType env lctx (A.denoteExpr val) (A.denoteExpr expTy) := by
  obtain ⟨rest, hdec⟩ := decode_chk_check_type_prefix
  obtain ⟨c, st', hc, hev, hstk, hg', hm'⟩ := byteExecRaw_inv hdec hExec
  unfold chkCheckTypePrefix at hev
  simp only [List.cons_append, List.nil_append] at hev
  have hl0 : initLocals [val, expTy] 0 = val := rfl
  have hl1 : initLocals [val, expTy] 1 = expTy := rfl
  obtain ⟨_, _, hev⟩ := step_localGet hev; rw [hl0] at hev
  obtain ⟨_, _, hev⟩ := step_localGet hev; rw [hl1] at hev
  obtain ⟨_, _, args1, _, resSt1, ret1, _, _, _, hp1, _, hc1, ht1, hev⟩ :=
    step_call (by rfl : verticalEnv 238 = some _) decode_chk_count_lam_forall hev
  simp only [popArgs] at hp1
  obtain ⟨hargs1, hcs1⟩ := Prod.mk.inj (Option.some.inj hp1)
  rw [← hargs1] at hc1; rw [← hcs1] at hev
  simp only [List.nil_append, List.cons_append] at hc1
  obtain ⟨_, hstk1, hg1, hm1⟩ := eval_chk_count_lam_forall_zero rfl A hvV htV hnotPair hc1
  rw [hstk1] at ht1; simp only [takeResults] at ht1; cases ht1
  rw [hg1, hm1] at hev; dsimp only at hev
  obtain ⟨_, _, hev⟩ := step_localSet hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  simp only [setAt, beq_self_eq_true, ↓reduceIte] at hev
  obtain ⟨_, _, hev⟩ := step_i32Eqz hev
  obtain ⟨_, _, _, _, _, _, hth, hrest⟩ := step_ifElse_true (by decide) hev
  obtain ⟨_, _, hth⟩ := step_localGet hth
  simp only [setAt, beq_iff_eq, show (0 : Nat) ≠ 7 by decide, ↓reduceIte] at hth; rw [hl0] at hth
  -- Call `$infer_type(val)`
  obtain ⟨appB, lamB, piB, letB, litNatB, litStrB, projB, hdecInf⟩ := decode_infer_type
  obtain ⟨fcI, _, argsI, _, resStI, retI, ccI, _, _, hpI, hccI, hcI, htI, hth⟩ :=
    step_call (by rfl : verticalEnv 244 = some _) hdecInf hth
  simp only [popArgs] at hpI; cases hpI
  simp only [List.nil_append] at hcI
  obtain ⟨ty0, rfl⟩ := takeResults_one_eq_some htI
  obtain ⟨_, _, hth⟩ := step_localSet hth
  obtain ⟨_, _, hth⟩ := step_localGet hth
  simp only [setAt, beq_self_eq_true, ↓reduceIte] at hth
  obtain ⟨_, _, hth⟩ := step_i32Eqz hth
  by_cases hty0 : ty0 = 0
  · subst hty0
    obtain ⟨_, _, _, _, _, _, hthZ, hrestZ⟩ := step_ifElse_true (by decide) hth
    obtain ⟨_, _, hthZ⟩ := step_i32Const hthZ
    obtain ⟨rfl, rfl⟩ := step_ret hthZ
    rcases hrestZ with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
    · cases h1
    · cases h1
    · cases h1
    · rcases hrest with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
      · cases h1
      · cases h1
      · cases h1
      · have h01 : (0 : UInt32) = 1 := (List.cons.inj hstk).1
        cases h01
  · -- `ty0 ≠ 0`: apply `eval_infer_type_f1`!
    obtain ⟨hgI, _, _, _, ⟨AI, hAIeV, hAIeD, hAIlV, hAIlD⟩, htyV, hTyp⟩ :=
      eval_infer_type_f1 hdecInf fcI m g env lctx A val ty0 ccI resStI hvV hvF1 hcI htI hty0
    have htyEq : ty0 = expTy := hinferEq ty0 hTyp htyV
    have hty0F : (boolToU32 (ty0 == 0) != 0) = false := by rw [beq_false_of_ne hty0]; decide
    obtain ⟨_, _, hth⟩ := step_ifElse_false_empty hty0F hth
    obtain ⟨_, _, hth⟩ := step_localGet hth
    simp only [setAt, beq_self_eq_true, ↓reduceIte] at hth
    obtain ⟨_, _, hth⟩ := step_localGet hth
    simp only [setAt, beq_iff_eq, show (1 : Nat) ≠ 13 by decide, show (1 : Nat) ≠ 7 by decide, ↓reduceIte] at hth
    rw [hl1, htyEq] at hth
    -- Call `$chk_require_def_eq_types(expTy, expTy)` -> returns `[1]`, zero writes!
    obtain ⟨fcD, _, argsD, _, resStD, retD, ccD, _, _, hpD, hccD, hcD, htD, hth⟩ :=
      step_call (by rfl : verticalEnv 237 = some _) decode_chk_require_def_eq_types hth
    simp only [popArgs] at hpD
    obtain ⟨hargsD, hcsD⟩ := Prod.mk.inj (Option.some.inj hpD)
    rw [← hargsD] at hcD; rw [← hcsD] at hth
    simp only [List.nil_append, List.cons_append] at hcD
    unfold chkRequireDefEqTypesInstrs at hcD
    obtain ⟨_, _, hcD⟩ := step_localGet hcD
    obtain ⟨_, _, hcD⟩ := step_localGet hcD
    obtain ⟨_, _, hcD⟩ := step_i32Ne hcD
    have hdl0 : initLocals [expTy, expTy] 0 = expTy := rfl
    have hdl1 : initLocals [expTy, expTy] 1 = expTy := rfl
    rw [hdl0, hdl1] at hcD
    obtain ⟨_, _, hcD⟩ := step_ifElse_false_empty (by simp [boolToU32]) hcD
    obtain ⟨_, _, hcD⟩ := step_i32Const hcD
    obtain ⟨_, rfl⟩ := step_nil hcD
    obtain ⟨rfl, rfl⟩ := step_ret hth
    rcases hrest with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
    · cases h1
    · cases h1
    · cases h1
    · rw [← hg', ← hm']
      dsimp only
      rw [htyEq] at hTyp
      rw [hgI]
      exact ⟨rfl, ⟨AI, hAIeV, hAIeD, hAIlV, hAIlD⟩, hTyp⟩

-- =============================================================================
-- 4. Typed Contracts for the ONLY 2 `Wasm.Decode`-Blocked Leaf Callees (`192`, `225`)
-- =============================================================================

/--
  Operational soundness contract for `$whnf_eval` (func 192) on the F2/F3 WHNF fast-path
  (`WhnfFastPath`), now **DISCHARGED** directly from real 2,798-byte `rawBody_whnf_eval`
  over `ByteMem` by `whnf_eval_contract_discharged` (ZERO unproven callee hypotheses!).
-/
def WhnfEvalContract (envM : ModuleEnv) : Prop :=
  (∀ spec, envM 183 = some spec → spec.numParams = 2 ∧ spec.numResults = 1) ∧
  (∀ (f : Nat) (m : ByteMem) (g : Nat → UInt32) (env : VEnv) (lctx : VLctx)
    (A : ArenaValid m g env lctx) (e w : UInt32) (spec : FuncSpec) (body : FuncBody)
    (cc : Control) (st' : ByteState),
    envM 183 = some spec →
    Decode.decodeBody spec.rawBytes = some body →
    A.exprValid e →
    WhnfFastPath (A.denoteExpr e) →
    byteEvalInstrs envM f body.instrs
      { locals := initLocals [e, 1], globals := g, mem := m, stack := [] } = .ok cc st' →
    takeResults spec.numResults st'.stack = some [w] →
    w ≠ 0 →
    st'.globals = g ∧
    memAgreeOn m st'.mem 0x2C 0x35000000 ∧
    memAgreeOn m st'.mem 0x35201800 0x35202000 ∧
    (∃ A' : ArenaValid st'.mem st'.globals env lctx,
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr ∧
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel) ∧
    A.exprValid w ∧
    Spec.IsDefEq env lctx (A.denoteExpr e) (A.denoteExpr w))

/--
  **DISCHARGED**: Real 2,798-byte Wasm32 `$whnf_eval` (func 192) in `verticalEnv`
  satisfies `WhnfEvalContract` over `ByteMem` with ZERO unproven callee hypotheses!
-/
theorem whnf_eval_contract_discharged : WhnfEvalContract verticalEnv := by
  refine ⟨fun spec hsp => ?_, fun f m g env lctx A e w spec body cc st' hsp hdec heV hfast hev htake _ => ?_⟩
  · have h192 : verticalEnv 183 = some { numParams := 2, numResults := 1, rawBytes := rawBody_whnf_eval } := rfl
    rw [h192] at hsp; cases hsp; exact ⟨rfl, rfl⟩
  · have h123 : verticalEnv 123 = some { numParams := 1, numResults := 1, rawBytes := rawBody_r2_expr_tag } := rfl
    have h192 : verticalEnv 183 = some { numParams := 2, numResults := 1, rawBytes := rawBody_whnf_eval } := rfl
    obtain ⟨_, hg, _, hmag1, hmag2, hA', hwV, hdeq⟩ :=
      whnf_eval_fast_sound h123 h192 A hsp hdec heV hfast hev htake
    exact ⟨hg, hmag1, hmag2, hA', hwV, hdeq⟩

/--
  Operational contract for `$chk_decl_alloc` (func 225), now **DISCHARGED** directly from
  real 69-byte `rawBody_chk_decl_alloc` over `ByteMem` via `wasm_vcg` by
  `chk_decl_alloc_contract_discharged` (ZERO unproven callee hypotheses!).
-/
def DeclAllocContract (envM : ModuleEnv) : Prop :=
  (∀ spec, envM 216 = some spec → spec.numParams = 0 ∧ spec.numResults = 1) ∧
  (∀ (f : Nat) (m : ByteMem) (g : Nat → UInt32) (spec : FuncSpec) (body : FuncBody)
    (cc : Control) (st' : ByteState) (did : UInt32),
    envM 216 = some spec →
    Decode.decodeBody spec.rawBytes = some body →
    Kernel.memSizeBytes ≤ m.sizeBytes →
    (1 < (g 5).toNat ∨ g 40 = 65535) →
    byteEvalInstrs envM f body.instrs
      { locals := initLocals [], globals := g, mem := m, stack := [] } = .ok cc st' →
    takeResults spec.numResults st'.stack = some [did] →
    did ≠ 0 →
    did = g 5 ∧
    did.toNat < declMaxEntries ∧
    st'.globals = setAt g 5 (did + 1) ∧
    st'.mem.sizeBytes = m.sizeBytes ∧
    (∀ a : UInt32, a.toNat < (declAddr did).toNat ∨ (declAddr did).toNat + 64 ≤ a.toNat →
      st'.mem.read8 a = m.read8 a))

/--
  **DISCHARGED**: Real 69-byte Wasm32 `$chk_decl_alloc` (func 225, `memory.fill`) in `verticalEnv`
  satisfies `DeclAllocContract` over `ByteMem` with ZERO unproven callee hypotheses!
-/
theorem chk_decl_alloc_contract_discharged : DeclAllocContract verticalEnv := by
  refine ⟨fun spec hsp => ?_, fun f m g spec body cc st' did hsp hdec hsz hgInit hev htake hne0 => ?_⟩
  · have h225 : verticalEnv 216 = some { numParams := 0, numResults := 1, rawBytes := rawBody_chk_decl_alloc } := rfl
    rw [h225] at hsp; cases hsp; exact ⟨rfl, rfl⟩
  · have h4 : verticalEnv 4 = some { numParams := 3, numResults := 0, rawBytes := rawBody_set_error } := rfl
    have h222 : verticalEnv 213 = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_decl_addr } := rfl
    have h225 : verticalEnv 216 = some { numParams := 0, numResults := 1, rawBytes := rawBody_chk_decl_alloc } := rfl
    exact chk_decl_alloc_sound h4 h222 h225 hsp hdec hsz hgInit hev htake hne0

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

/--
  **Flagship Theorem F2-2 (`ensure_sort_f2_sound`)**:
  Executing real Wasm32 `$ensure_sort(e)` (func 235) -> `$whnf(e)` (196) -> `$whnf_eval(e, 1)` ->
  `$chk_expr_tag` (215) -> `$chk_expr_a` (216):
  If `$ensure_sort(e)` returns `lvl` with `toInt32 lvl ≥ 0`, then:
  1. `A.lvlValid lvl`,
  2. **`Spec.IsDefEq env lctx (A.denoteExpr e) (.sort (A.denoteLevel lvl))`**, AND
  3. **`ArenaValid` is preserved**!
-/
theorem ensure_sort_f2_sound
    {envM : ModuleEnv} (hext : ExtendsVerticalEnv envM) (hwhnf : WhnfEvalContract envM)
    {f : Nat} {m : ByteMem} {g : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx)
    {e lvl : UInt32} {c : Control} {st' : ByteState}
    (heV : A.exprValid e)
    (heFast : WhnfFastPath (A.denoteExpr e))
    (h : byteEvalInstrs envM f ensureSortInstrs
          { locals := initLocals [e], globals := g, mem := m, stack := [] } = .ok c st')
    (htake : takeResults 1 st'.stack = some [lvl])
    (hnonNeg : ¬(toInt32 lvl < 0)) :
    st'.globals = g ∧
    memAgreeOn m st'.mem 0x2C 0x35000000 ∧
    memAgreeOn m st'.mem 0x35201800 0x35202000 ∧
    (∃ A' : ArenaValid st'.mem st'.globals env lctx,
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr ∧
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel) ∧
    A.lvlValid lvl ∧
    Spec.IsDefEq env lctx (A.denoteExpr e) (.sort (A.denoteLevel lvl)) := by
  unfold ensureSortInstrs at h
  have hl0 : initLocals [e] 0 = e := rfl
  have henv4 : envM 4 = some { numParams := 3, numResults := 0, rawBytes := rawBody_set_error } := by
    rw [hext 4 (by decide) (by decide)]; rfl
  have henv196 : envM 187 = some { numParams := 1, numResults := 1, rawBytes := rawBody_whnf } := by
    rw [hext 187 (by decide) (by decide)]; rfl
  have henv215 : envM 206 = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_tag } := by
    rw [hext 206 (by decide) (by decide)]; rfl
  have henv216 : envM 207 = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_a } := by
    rw [hext 207 (by decide) (by decide)]; rfl
  -- `e ≠ 0`
  obtain ⟨_, _, h⟩ := step_localGet h; rw [hl0] at h
  obtain ⟨_, _, h⟩ := step_i32Eqz h
  have heNe0 : (boolToU32 (e == 0) != 0) = false := by rw [beq_false_of_ne (A.expr_valid_ne0 e heV)]; decide
  obtain ⟨_, _, h⟩ := step_ifElse_false_empty heNe0 h
  -- Call `$whnf(e)` (196) -> `$whnf_eval(e, 1)` (192)
  obtain ⟨_, _, h⟩ := step_localGet h; rw [hl0] at h
  obtain ⟨_, _, _, _, stW, retW, _, _, _, hpW, _, hcW, htW, h⟩ := step_call henv196 decode_whnf h
  simp only [popArgs] at hpW; cases hpW
  simp only [List.nil_append] at hcW
  obtain ⟨w, rfl⟩ := takeResults_one_eq_some htW
  -- Unpack `$whnf(e)` -> `.call 183`
  unfold whnfInstrs at hcW
  obtain ⟨_, _, hcW⟩ := step_localGet hcW
  have hw0 : initLocals [e] 0 = e := rfl
  rw [hw0] at hcW
  obtain ⟨_, _, hcW⟩ := step_i32Const hcW
  obtain ⟨spec192, body192, hsp192, hdec192⟩ := call_inv_spec_body hcW
  obtain ⟨hnp2, hnr1⟩ := hwhnf.1 spec192 hsp192
  obtain ⟨fc192, _, args192, _, resSt192, ret192, cc192, _, _, hp192, _, hc192, ht192, hcW⟩ :=
    step_call hsp192 hdec192 hcW
  rw [hnp2] at hp192; simp only [popArgs] at hp192
  obtain ⟨hargs192, hcs192⟩ := Prod.mk.inj (Option.some.inj hp192)
  rw [← hargs192] at hc192; rw [← hcs192] at hcW
  simp only [List.nil_append, List.cons_append] at hc192
  obtain ⟨_, rfl⟩ := step_nil hcW
  rw [hnr1] at ht192
  obtain ⟨w192, rfl⟩ := takeResults_one_eq_some ht192
  have hwEq : w192 = w := by simpa [takeResults] using htW
  subst w192
  -- Store `w` in local 1 and check `w == 0`
  obtain ⟨_, _, h⟩ := step_localSet h
  obtain ⟨_, _, h⟩ := step_localGet h
  simp only [setAt, beq_self_eq_true, ↓reduceIte] at h
  obtain ⟨_, _, h⟩ := step_i32Eqz h
  by_cases hw0 : w = 0
  · subst hw0
    obtain ⟨_, _, _, _, _, _, hth, hrest⟩ := step_ifElse_true (by decide) h
    obtain ⟨_, _, hth⟩ := step_i32Const hth
    obtain ⟨_, _, hth⟩ := step_localGet hth
    obtain ⟨_, _, hth⟩ := step_i32Const hth
    obtain ⟨_, _, _, _, _, _, _, _, _, hpE, _, hcE, htE, hth⟩ := step_call henv4 decode_set_error hth
    simp only [popArgs] at hpE
    obtain ⟨_, hcsE⟩ := Prod.mk.inj (Option.some.inj hpE)
    rw [← hcsE] at hth
    simp only [takeResults] at htE; cases htE
    obtain ⟨_, _, hth⟩ := step_i32Const hth
    obtain ⟨rfl, rfl⟩ := step_ret hth
    rcases hrest with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
    · cases h1
    · cases h1
    · cases h1
    · simp only [takeResults] at htake
      have hlvl : lvl = 4294967295 := (List.cons.inj (Option.some.inj htake)).1.symm
      subst hlvl; exact absurd (by decide) hnonNeg
  · -- `w ≠ 0`: apply `WhnfEvalContract`!
    have ht192' : takeResults spec192.numResults resSt192.stack = some [w] := by
      rw [hnr1]; exact ht192
    obtain ⟨hgW, hmagW, hmagW2, ⟨AW, hAWeV, hAWeD, hAWlV, hAWlD⟩, hwV, hDefEq⟩ :=
      hwhnf.2 fc192 m g env lctx A e w spec192 body192 cc192 resSt192 hsp192 hdec192 heV heFast hc192 ht192' hw0
    have hwF : (boolToU32 (w == 0) != 0) = false := by rw [beq_false_of_ne hw0]; decide
    obtain ⟨_, _, h⟩ := step_ifElse_false_empty hwF h
    -- Call `$chk_expr_tag(w)` (215)
    obtain ⟨_, _, h⟩ := step_localGet h
    simp only [setAt, beq_self_eq_true, ↓reduceIte] at h
    obtain ⟨_, _, _, _, _, _, _, _, _, hpT, _, hcT, htT, h⟩ := step_call henv215 decode_chk_expr_tag h
    simp only [popArgs] at hpT; cases hpT
    simp only [List.nil_append] at hcT
    obtain ⟨_, hsT, hgT, hmT⟩ := eval_r2_expr_field (off := 0) rfl hcT
    have hwt0 : initLocals [w] 0 = w := rfl
    rw [hsT, hwt0] at htT; simp only [takeResults] at htT; cases htT
    rw [hgT, hmT] at h; dsimp only at h
    obtain ⟨_, _, h⟩ := step_i32Const h
    obtain ⟨_, _, h⟩ := step_i32Eq h
    have hwV' : AW.exprValid w := by rw [hAWeV]; exact hwV
    have htagEq : resSt192.mem.read32 (exprAddr w + 0) = (A.denoteExpr w).tag := by
      rw [UInt32.add_zero, AW.expr_tag_eq w hwV', hAWeD]
    by_cases htag2 : (A.denoteExpr w).tag = 2
    · have hcondT : (boolToU32 (resSt192.mem.read32 (exprAddr w + 0) == 2) != 0) = true := by
        rw [htagEq, htag2]; decide
      obtain ⟨_, _, _, _, _, _, hth, hrest⟩ := step_ifElse_true hcondT h
      obtain ⟨_, _, hth⟩ := step_localGet hth
      simp only [setAt, beq_self_eq_true, ↓reduceIte] at hth
      obtain ⟨_, _, _, _, _, _, _, _, _, hpA, _, hcA, htA, hth⟩ := step_call henv216 decode_chk_expr_a hth
      simp only [popArgs] at hpA; cases hpA
      simp only [List.nil_append] at hcA
      obtain ⟨_, hsA, hgA, hmA⟩ := eval_r2_expr_field (off := 4) rfl hcA
      rw [hsA, hwt0] at htA; simp only [takeResults] at htA; cases htA
      rw [hgA, hmA] at hth; dsimp only at hth
      obtain ⟨rfl, rfl⟩ := step_ret hth
      rcases hrest with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
      · cases h1
      · cases h1
      · cases h1
      · have hlvlEq : resSt192.mem.read32 (exprAddr w + 4) = lvl :=
          (List.cons.inj (Option.some.inj htake)).1
        -- From `AW.expr_node_spec w`, since `(A.denoteExpr w).tag = 2`, `A.denoteExpr w = .sort ...`
        have hspec := AW.expr_node_spec w hwV'
        rw [hAWeD] at hspec
        cases hdw : A.denoteExpr w with
        | sort u =>
          rw [hdw] at hspec
          obtain ⟨_, hlv, hlu⟩ := hspec
          rw [hlvlEq, hAWlV] at hlv
          rw [hlvlEq, hAWlD] at hlu
          rw [hdw, ← hlu] at hDefEq
          exact ⟨hgW, hmagW, hmagW2, ⟨AW, hAWeV, hAWeD, hAWlV, hAWlD⟩, hlv, hDefEq⟩
        | bvar _ | fvar _ | const _ _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _
        | letE _ _ _ _ | litNat _ | litStr _ | proj _ _ _ | mdata _ =>
          rw [hdw] at htag2; simp [VExpr.tag] at htag2
    · -- `tag ≠ 2` -> falls through to `set_error`, returns `-1`, contradicting `hnonNeg`
      have hcondF : (boolToU32 (resSt192.mem.read32 (exprAddr w + 0) == 2) != 0) = false := by
        rw [htagEq, beq_false_of_ne htag2]; decide
      obtain ⟨_, _, h⟩ := step_ifElse_false_empty hcondF h
      obtain ⟨_, _, h⟩ := step_i32Const h
      obtain ⟨_, _, h⟩ := step_localGet h
      obtain ⟨_, _, h⟩ := step_localGet h
      obtain ⟨_, _, _, _, _, _, _, _, _, hpE, _, hcE, htE, h⟩ := step_call henv4 decode_set_error h
      simp only [popArgs] at hpE
      obtain ⟨_, hcsE⟩ := Prod.mk.inj (Option.some.inj hpE)
      rw [← hcsE] at h
      simp only [takeResults] at htE; cases htE
      obtain ⟨_, _, h⟩ := step_i32Const h
      obtain ⟨_, rfl⟩ := step_nil h
      simp only [takeResults] at htake
      have hlvl : lvl = 4294967295 := (List.cons.inj (Option.some.inj htake)).1.symm
      subst hlvl; exact absurd (by decide) hnonNeg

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

/-- Prefix congruence: if `is1` only calls `isF1HelperFn` functions, then `envM` and `verticalEnv`
    behave identically on `is1 ++ is2` whenever they agree on the continuation `is2`. -/
theorem byteEvalInstrs_prefix_to_vertical {envM : ModuleEnv} (hext : ExtendsVerticalEnv envM)
    {is1 is2 : List Instr} (hok : instrsCallsOnly isF1HelperFn is1 = true) :
    ∀ (f : Nat) (st : ByteState) (c : Control) (st' : ByteState),
      byteEvalInstrs envM f (is1 ++ is2) st = .ok c st' →
      (∀ f2 st2, f2 ≤ f →
        byteEvalInstrs envM f2 is2 st2 = .ok c st' →
        byteEvalInstrs verticalEnv f2 is2 st2 = .ok c st') →
      byteEvalInstrs verticalEnv f (is1 ++ is2) st = .ok c st' := by
  induction is1 with
  | nil =>
    intro f st c st' h hcont
    exact hcont f st (Nat.le_refl _) h
  | cons i rest ih =>
    intro f st c st' h hcont
    simp only [instrsCallsOnly, Bool.and_eq_true] at hok
    cases f with
    | zero => cases h
    | succ f' =>
      simp only [List.cons_append, byteEvalInstrs] at h ⊢
      have hagree : ∀ idx, isF1HelperFn idx = true → verticalEnv idx = envM idx := by
        intro idx hh
        unfold isF1HelperFn at hh
        simp only [Bool.and_eq_true, bne_iff_ne] at hh
        exact (hext idx hh.1.1 hh.1.2).symm
      rw [← byteEvalInstr_congr hagree f1HelperFn_closed f' i st hok.1] at h
      cases hev : byteEvalInstr verticalEnv f' i st with
      | trap _ => rw [hev] at h; cases h
      | ok ci st1 =>
        rw [hev] at h
        cases ci with
        | normal =>
          exact ih hok.2 f' st1 c st' h (fun f2 st2 hle h2 => hcont f2 st2 (Nat.le_trans hle (Nat.le_succ _)) h2)
        | br _ | ret => exact h

-- Check that an instruction list never mutates local `k`.
mutual
  def instrPreservesLocal (k : Nat) : Instr → Bool
    | .localSet j | .localTee j => j != k
    | .block _ body | .loop _ body => instrsPreservesLocal k body
    | .ifElse _ th el => instrsPreservesLocal k th && instrsPreservesLocal k el
    | _ => true

  def instrsPreservesLocal (k : Nat) : List Instr → Bool
    | [] => true
    | i :: is => instrPreservesLocal k i && instrsPreservesLocal k is
end

mutual
  theorem byteEvalInstr_preservesLocal {envM : ModuleEnv} {k : Nat} :
      ∀ (f : Nat) (i : Instr) (st : ByteState) (c : Control) (st' : ByteState),
        instrPreservesLocal k i = true →
        byteEvalInstr envM f i st = .ok c st' →
        st'.locals k = st.locals k
    | 0, _, _, _, _, _, h => by cases h
    | f + 1, .localSet j, st, c, st', hok, h => by
      simp only [instrPreservesLocal, bne_iff_ne] at hok
      simp only [byteEvalInstr] at h
      cases hst : st.stack with
      | nil => simp [hst] at h
      | cons v rest =>
        simp only [hst] at h; cases h
        simp [setAt, beq_false_of_ne (Ne.symm hok)]
    | f + 1, .localTee j, st, c, st', hok, h => by
      simp only [instrPreservesLocal, bne_iff_ne] at hok
      simp only [byteEvalInstr] at h
      cases hst : st.stack with
      | nil => simp [hst] at h
      | cons v rest =>
        simp only [hst] at h; cases h
        simp [setAt, beq_false_of_ne (Ne.symm hok)]
    | f + 1, .block _ body, st, c, st', hok, h => by
      simp only [instrPreservesLocal] at hok
      simp only [byteEvalInstr] at h
      cases hev : byteEvalInstrs envM f body st with
      | trap _ => simp [hev] at h
      | ok cb st1 =>
        simp only [hev] at h
        have hl := byteEvalInstrs_preservesLocal f body st cb st1 hok hev
        cases cb with
        | normal | ret => cases h; exact hl
        | br d => cases d <;> (cases h; exact hl)
    | f + 1, .loop bt body, st, c, st', hok, h => by
      simp only [instrPreservesLocal] at hok
      simp only [byteEvalInstr] at h
      cases hev : byteEvalInstrs envM f body st with
      | trap _ => simp [hev] at h
      | ok cb st1 =>
        simp only [hev] at h
        have hl1 := byteEvalInstrs_preservesLocal f body st cb st1 hok hev
        cases cb with
        | normal | ret => cases h; exact hl1
        | br d =>
          cases d with
          | succ _ => cases h; exact hl1
          | zero => exact (byteEvalInstr_preservesLocal f (.loop bt body) st1 c st' hok h).trans hl1
    | f + 1, .ifElse _ th el, st, c, st', hok, h => by
      simp only [instrPreservesLocal, Bool.and_eq_true] at hok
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
            have hl := byteEvalInstrs_preservesLocal f th _ cb st1 hok.1 hev
            cases cb with
            | normal | ret => cases h; exact hl
            | br d => cases d <;> (cases h; exact hl)
        · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
          cases hev : byteEvalInstrs envM f el { st with stack := rest } with
          | trap _ => simp [hev] at h
          | ok cb st1 =>
            simp only [hev] at h
            have hl := byteEvalInstrs_preservesLocal f el _ cb st1 hok.2 hev
            cases cb with
            | normal | ret => cases h; exact hl
            | br d => cases d <;> (cases h; exact hl)
    | f + 1, .call fidx, st, c, st', _, h => by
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
              cases cc with
              | normal | ret =>
                dsimp only at h
                cases ht : takeResults spec.numResults resSt.stack with
                | none => rw [ht] at h; cases h
                | some ret => rw [ht] at h; cases h; rfl
              | br _ => simp at h
    | f + 1, .unreachable, _, _, _, _, h => by cases h
    | f + 1, .nop, _, _, _, _, h
    | f + 1, .drop, _, _, _, _, h | f + 1, .select, _, _, _, _, h
    | f + 1, .ret, _, _, _, _, h | f + 1, .br _, _, _, _, _, h
    | f + 1, .brIf _, _, _, _, _, h | f + 1, .localGet _, _, _, _, _, h
    | f + 1, .globalGet _, _, _, _, _, h | f + 1, .globalSet _, _, _, _, _, h
    | f + 1, .i32Load _ _, _, _, _, _, h | f + 1, .i64Load _ _, _, _, _, _, h
    | f + 1, .i32Load8U _ _, _, _, _, _, h
    | f + 1, .i32Store _ _, _, _, _, _, h | f + 1, .i64Store _ _, _, _, _, _, h
    | f + 1, .i32Store8 _ _, _, _, _, _, h
    | f + 1, .memoryCopy, _, _, _, _, h | f + 1, .memoryFill, _, _, _, _, h
    | f + 1, .i32Const _, _, _, _, _, h | f + 1, .i64Const _, _, _, _, _, h
    | f + 1, .i32Eqz, _, _, _, _, h | f + 1, .i32Eq, _, _, _, _, h
    | f + 1, .i32Ne, _, _, _, _, h | f + 1, .i32LtS, _, _, _, _, h
    | f + 1, .i32LtU, _, _, _, _, h | f + 1, .i32GtS, _, _, _, _, h
    | f + 1, .i32GtU, _, _, _, _, h | f + 1, .i32LeS, _, _, _, _, h
    | f + 1, .i32LeU, _, _, _, _, h | f + 1, .i32GeS, _, _, _, _, h
    | f + 1, .i32GeU, _, _, _, _, h | f + 1, .i64Eq, _, _, _, _, h
    | f + 1, .i64Ne, _, _, _, _, h | f + 1, .i32Add, _, _, _, _, h
    | f + 1, .i32Sub, _, _, _, _, h | f + 1, .i32Mul, _, _, _, _, h
    | f + 1, .i32And, _, _, _, _, h | f + 1, .i32Or, _, _, _, _, h
    | f + 1, .i32Xor, _, _, _, _, h | f + 1, .i32Shl, _, _, _, _, h
    | f + 1, .i32ShrS, _, _, _, _, h | f + 1, .i32ShrU, _, _, _, _, h
    | f + 1, .i64Or, _, _, _, _, h | f + 1, .i64Shl, _, _, _, _, h
    | f + 1, .i64ExtendI32U, _, _, _, _, h => by
      simp only [byteEvalInstr] at h
      repeat (split at h <;> try cases h)
      all_goals (try (cases h; rfl))
      all_goals rfl
    | f + 1, .callIndirect _ tableIdx, st, _, _, _, h => by
      simp only [byteEvalInstr] at h
      cases hstk : st.stack with
      | nil => simp [hstk] at h
      | cons slot stk' =>
        simp only [hstk] at h
        cases hsp : envM (tableSlotKey tableIdx slot.toNat) with
        | none => simp [hsp] at h
        | some spec =>
          simp only [hsp] at h
          cases hdec : Decode.decodeBody spec.rawBytes with
          | none => simp [hdec] at h
          | some body =>
            simp only [hdec] at h
            cases hpop : popArgs spec.numParams stk' with
            | none => simp [hpop] at h
            | some p =>
              simp only [hpop] at h
              cases hev : byteEvalInstrs envM f body.instrs
                  { locals := initLocals p.1, globals := st.globals, mem := st.mem, stack := [] } with
              | trap _ => simp [hev] at h
              | ok cc resSt =>
                simp only [hev] at h
                cases cc with
                | normal | ret =>
                  dsimp only at h
                  cases ht : takeResults spec.numResults resSt.stack with
                  | none => rw [ht] at h; cases h
                  | some ret => rw [ht] at h; cases h; rfl
                | br _ => simp at h

  theorem byteEvalInstrs_preservesLocal {envM : ModuleEnv} {k : Nat} :
      ∀ (f : Nat) (is : List Instr) (st : ByteState) (c : Control) (st' : ByteState),
        instrsPreservesLocal k is = true →
        byteEvalInstrs envM f is st = .ok c st' →
        st'.locals k = st.locals k
    | 0, _, _, _, _, _, h => by cases h
    | f + 1, [], _, _, _, _, h => by simp [byteEvalInstrs] at h; rcases h with ⟨_, rfl⟩; rfl
    | f + 1, i :: is, st, c, st', hok, h => by
      simp only [instrsPreservesLocal, Bool.and_eq_true] at hok
      simp only [byteEvalInstrs] at h
      cases hev : byteEvalInstr envM f i st with
      | trap _ => simp [hev] at h
      | ok ci st1 =>
        simp only [hev] at h
        have hl1 := byteEvalInstr_preservesLocal f i st ci st1 hok.1 hev
        cases ci with
        | normal => exact (byteEvalInstrs_preservesLocal f is st1 c st' hok.2 h).trans hl1
        | br _ | ret => cases h; exact hl1
end

-- Syntactic check that an instruction never exits with `.br d` (only `.normal` or `.ret`).
mutual
  def instrNoBr : Instr → Bool
    | .br _ | .brIf _ => false
    | .block _ body | .loop _ body => instrsNoBr body
    | .ifElse _ th el => instrsNoBr th && instrsNoBr el
    | _ => true

  def instrsNoBr : List Instr → Bool
    | [] => true
    | i :: is => instrNoBr i && instrsNoBr is
end

mutual
  theorem byteEvalInstr_noBr {envM : ModuleEnv} :
      ∀ (f : Nat) (i : Instr) (st : ByteState) (c : Control) (st' : ByteState),
        instrNoBr i = true →
        byteEvalInstr envM f i st = .ok c st' →
        c = .normal ∨ c = .ret
    | 0, _, _, _, _, _, h => by cases h
    | f + 1, .br _, _, _, _, hok, _ => by simp [instrNoBr] at hok
    | f + 1, .brIf _, _, _, _, hok, _ => by simp [instrNoBr] at hok
    | f + 1, .block _ body, st, c, st', hok, h => by
      simp only [instrNoBr] at hok; simp only [byteEvalInstr] at h
      cases hev : byteEvalInstrs envM f body st with
      | trap _ => simp [hev] at h
      | ok cb st1 =>
        simp only [hev] at h
        rcases byteEvalInstrs_noBr f body st cb st1 hok hev with rfl | rfl <;> (cases h; simp)
    | f + 1, .loop _ body, st, c, st', hok, h => by
      simp only [instrNoBr] at hok; simp only [byteEvalInstr] at h
      cases hev : byteEvalInstrs envM f body st with
      | trap _ => simp [hev] at h
      | ok cb st1 =>
        simp only [hev] at h
        rcases byteEvalInstrs_noBr f body st cb st1 hok hev with rfl | rfl <;> (cases h; simp)
    | f + 1, .ifElse _ th el, st, c, st', hok, h => by
      simp only [instrNoBr, Bool.and_eq_true] at hok; simp only [byteEvalInstr] at h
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
            rcases byteEvalInstrs_noBr f th _ cb st1 hok.1 hev with rfl | rfl <;> (cases h; simp)
        · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
          cases hev : byteEvalInstrs envM f el { st with stack := rest } with
          | trap _ => simp [hev] at h
          | ok cb st1 =>
            simp only [hev] at h
            rcases byteEvalInstrs_noBr f el _ cb st1 hok.2 hev with rfl | rfl <;> (cases h; simp)
    | f + 1, .call fidx, st, c, st', _, h => by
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
              cases cc with
              | normal | ret =>
                dsimp only at h
                cases ht : takeResults spec.numResults resSt.stack with
                | none => rw [ht] at h; cases h
                | some ret => rw [ht] at h; cases h; exact Or.inl rfl
              | br _ => simp at h
    | f + 1, .ret, _, _, _, _, h => by simp [byteEvalInstr] at h; rcases h with ⟨rfl, _⟩; exact Or.inr rfl
    | f + 1, .unreachable, _, _, _, _, h => by cases h
    | f + 1, .nop, _, _, _, _, h
    | f + 1, .drop, _, _, _, _, h | f + 1, .select, _, _, _, _, h
    | f + 1, .localGet _, _, _, _, _, h | f + 1, .localSet _, _, _, _, _, h
    | f + 1, .localTee _, _, _, _, _, h | f + 1, .globalGet _, _, _, _, _, h
    | f + 1, .globalSet _, _, _, _, _, h | f + 1, .i32Load _ _, _, _, _, _, h
    | f + 1, .i64Load _ _, _, _, _, _, h
    | f + 1, .i32Load8U _ _, _, _, _, _, h | f + 1, .i32Store _ _, _, _, _, _, h
    | f + 1, .i64Store _ _, _, _, _, _, h
    | f + 1, .i32Store8 _ _, _, _, _, _, h | f + 1, .memoryCopy, _, _, _, _, h
    | f + 1, .memoryFill, _, _, _, _, h
    | f + 1, .i32Const _, _, _, _, _, h | f + 1, .i64Const _, _, _, _, _, h
    | f + 1, .i32Eqz, _, _, _, _, h
    | f + 1, .i32Eq, _, _, _, _, h | f + 1, .i32Ne, _, _, _, _, h
    | f + 1, .i32LtS, _, _, _, _, h | f + 1, .i32LtU, _, _, _, _, h
    | f + 1, .i32GtS, _, _, _, _, h | f + 1, .i32GtU, _, _, _, _, h
    | f + 1, .i32LeS, _, _, _, _, h | f + 1, .i32LeU, _, _, _, _, h
    | f + 1, .i32GeS, _, _, _, _, h | f + 1, .i32GeU, _, _, _, _, h
    | f + 1, .i64Eq, _, _, _, _, h | f + 1, .i64Ne, _, _, _, _, h
    | f + 1, .i32Add, _, _, _, _, h | f + 1, .i32Sub, _, _, _, _, h
    | f + 1, .i32Mul, _, _, _, _, h | f + 1, .i32And, _, _, _, _, h
    | f + 1, .i32Or, _, _, _, _, h | f + 1, .i32Xor, _, _, _, _, h
    | f + 1, .i32Shl, _, _, _, _, h | f + 1, .i32ShrS, _, _, _, _, h
    | f + 1, .i32ShrU, _, _, _, _, h | f + 1, .i64Or, _, _, _, _, h
    | f + 1, .i64Shl, _, _, _, _, h | f + 1, .i64ExtendI32U, _, _, _, _, h => by
      simp only [byteEvalInstr] at h
      repeat (split at h <;> try cases h)
      all_goals (try (cases h; exact Or.inl rfl))
      all_goals exact Or.inl rfl
    | f + 1, .callIndirect _ tableIdx, st, _, _, _, h => by
      simp only [byteEvalInstr] at h
      cases hstk : st.stack with
      | nil => simp [hstk] at h
      | cons slot stk' =>
        simp only [hstk] at h
        cases hsp : envM (tableSlotKey tableIdx slot.toNat) with
        | none => simp [hsp] at h
        | some spec =>
          simp only [hsp] at h
          cases hdec : Decode.decodeBody spec.rawBytes with
          | none => simp [hdec] at h
          | some body =>
            simp only [hdec] at h
            cases hpop : popArgs spec.numParams stk' with
            | none => simp [hpop] at h
            | some p =>
              simp only [hpop] at h
              cases hev : byteEvalInstrs envM f body.instrs
                  { locals := initLocals p.1, globals := st.globals, mem := st.mem, stack := [] } with
              | trap _ => simp [hev] at h
              | ok cc resSt =>
                simp only [hev] at h
                cases cc with
                | normal | ret =>
                  dsimp only at h
                  cases ht : takeResults spec.numResults resSt.stack with
                  | none => rw [ht] at h; cases h
                  | some ret => rw [ht] at h; cases h; exact Or.inl rfl
                | br _ => simp at h

  theorem byteEvalInstrs_noBr {envM : ModuleEnv} :
      ∀ (f : Nat) (is : List Instr) (st : ByteState) (c : Control) (st' : ByteState),
        instrsNoBr is = true →
        byteEvalInstrs envM f is st = .ok c st' →
        c = .normal ∨ c = .ret
    | 0, _, _, _, _, _, h => by cases h
    | f + 1, [], _, _, _, _, h => by simp [byteEvalInstrs] at h; rcases h with ⟨rfl, _⟩; exact Or.inl rfl
    | f + 1, i :: is, st, c, st', hok, h => by
      simp only [instrsNoBr, Bool.and_eq_true] at hok
      simp only [byteEvalInstrs] at h
      cases hev : byteEvalInstr envM f i st with
      | trap _ => simp [hev] at h
      | ok ci st1 =>
        simp only [hev] at h
        rcases byteEvalInstr_noBr f i st ci st1 hok.1 hev with rfl | rfl
        · exact byteEvalInstrs_noBr f is st1 c st' hok.2 h
        · cases h; exact Or.inr rfl
end

def instrsAlwaysRetOrBrGe1 : List Instr → Bool
  | [] => false
  | [.ret] => true
  | [.br d] => d ≥ 1
  | [_] => false
  | i :: i2 :: rest => instrNoBr i && instrsAlwaysRetOrBrGe1 (i2 :: rest)

theorem byteEvalInstrs_alwaysRetOrBrGe1 {envM : ModuleEnv} :
    ∀ (is : List Instr) (f : Nat) (st : ByteState) (c : Control) (st' : ByteState),
      instrsAlwaysRetOrBrGe1 is = true →
      byteEvalInstrs envM f is st = .ok c st' →
      c = .ret ∨ ∃ d, c = .br (d + 1)
  | [], _, _, _, _, hok, _ => by simp [instrsAlwaysRetOrBrGe1] at hok
  | [i], f, st, c, st', hok, h => by
    cases i with
    | ret => obtain ⟨rfl, _⟩ := step_ret h; exact Or.inl rfl
    | br d =>
      simp only [instrsAlwaysRetOrBrGe1, decide_eq_true_eq] at hok
      obtain ⟨rfl, _⟩ := step_br h
      cases d with
      | zero => omega
      | succ d' => exact Or.inr ⟨d', rfl⟩
    | _ => simp [instrsAlwaysRetOrBrGe1] at hok
  | i :: i2 :: rest, f, st, c, st', hok, h => by
    simp only [instrsAlwaysRetOrBrGe1, Bool.and_eq_true] at hok
    cases f with
    | zero => cases h
    | succ f' =>
      simp only [byteEvalInstrs] at h
      cases hev : byteEvalInstr envM f' i st with
      | trap _ => rw [hev] at h; cases h
      | ok ci st1 =>
        rw [hev] at h
        rcases byteEvalInstr_noBr f' i st ci st1 hok.1 hev with rfl | rfl
        · exact byteEvalInstrs_alwaysRetOrBrGe1 (i2 :: rest) f' st1 c st' hok.2 h
        · cases h; exact Or.inl rfl

/--
  Lift `eval_infer_type_f1` from `verticalEnv` to ANY `envM` satisfying `ExtendsVerticalEnv envM`
  for `FVar`/`Sort`/`Const` expressions (`tag ≤ 3`): since none of those paths invoke `192` or `225`,
  execution in `envM` is identical to execution in `verticalEnv`!
-/
theorem eval_infer_type_f1_ext
    {envM : ModuleEnv} (hext : ExtendsVerticalEnv envM)
    {appB lamB piB letB litNatB litStrB projB : List Instr}
    (hdec : Decode.decodeBody rawBody_infer_type = some ⟨9,
      inferTypePrefix ++ [.block .empty (inferTypeDispatch appB lamB piB letB litNatB litStrB projB)] ++
      inferTypeEpilogue⟩)
    {f : Nat} {m : ByteMem} {g : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx) {e ty : UInt32} {cc : Control} {st' : ByteState}
    (heV : A.exprValid e) (heF1 : FragmentF1 A e)
    (htagLe3 : (A.denoteExpr e).tag = 1 ∨ (A.denoteExpr e).tag = 2 ∨ (A.denoteExpr e).tag = 3)
    (h : byteEvalInstrs envM f
          (inferTypePrefix ++ [.block .empty (inferTypeDispatch appB lamB piB letB litNatB litStrB projB)] ++
           inferTypeEpilogue)
          { locals := initLocals [e], globals := g, mem := m, stack := [] } = .ok cc st')
    (htake : takeResults 1 st'.stack = some [ty])
    (hty : ty ≠ 0) :
    st'.globals = g ∧
    memAgreeOn m st'.mem 0x2C 0x35000000 ∧
    memAgreeOn m st'.mem 0x35201800 0x35202000 ∧
    (∃ A' : ArenaValid st'.mem g env lctx,
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr ∧
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel) ∧
    A.exprValid ty ∧
    Spec.HasType env lctx (A.denoteExpr e) (A.denoteExpr ty) := by
  have hagree : ∀ idx, isF1HelperFn idx = true → verticalEnv idx = envM idx := by
    intro idx hh
    unfold isF1HelperFn at hh
    simp only [Bool.and_eq_true, bne_iff_ne] at hh
    exact (hext idx hh.1.1 hh.1.2).symm
  -- Split `inferTypePrefix` right after setting local 2 := `chk_expr_tag(e)`!
  let prefHead : List Instr :=
    [.localGet 0, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
     .i32Const 36, .call 7, .localGet 0, .call 206, .localSet 2]
  let prefTail : List Instr :=
    [.localGet 2, .i32Const 1, .i32LeU, .ifElse .empty inferTypeFvarBranch [],
     .localGet 0, .call 121, .localSet 1,
     .localGet 0, .localGet 1, .call 230, .localSet 3,
     .localGet 3, .ifElse .empty [.i32Const 40, .call 7, .localGet 3, .ret] [],
     .localGet 0, .call 207, .localSet 4,
     .localGet 0, .call 208, .localSet 5,
     .localGet 0, .call 209, .localSet 6,
     .localGet 0, .call 210, .localSet 7,
     .i32Const 0, .localSet 3]
  have hsplit : inferTypePrefix ++ [.block .empty (inferTypeDispatch appB lamB piB letB litNatB litStrB projB)] ++
      inferTypeEpilogue =
      prefHead ++ (prefTail ++ ([.block .empty (inferTypeDispatch appB lamB piB letB litNatB litStrB projB)] ++
        inferTypeEpilogue)) := rfl
  rw [hsplit] at h
  -- Step `prefHead` directly in `envM` to learn `stH.locals 2 = (A.denoteExpr e).tag`
  have hvEq : byteEvalInstrs verticalEnv f
      (prefHead ++ (prefTail ++ ([.block .empty (inferTypeDispatch appB lamB piB letB litNatB litStrB projB)] ++
        inferTypeEpilogue)))
      { locals := initLocals [e], globals := g, mem := m, stack := [] } = .ok cc st' := by
    have hprefTailOk : instrsCallsOnly isF1HelperFn prefTail = true := rfl
    have hepiOk : instrsCallsOnly isF1HelperFn inferTypeEpilogue = true := rfl
    have hsortOk : instrsCallsOnly isF1HelperFn inferTypeSortBranch = true := rfl
    have hconstOk : instrsCallsOnly isF1HelperFn inferTypeConstBranch = true := rfl
    have hl0 : initLocals [e] 0 = e := rfl
    have heNe0 : (boolToU32 (e == 0) != 0) = false := by rw [beq_false_of_ne (A.expr_valid_ne0 e heV)]; decide
    -- Peel the 8 instructions of `prefHead` with `cases f` so `envM` and `verticalEnv` stay in lockstep
    -- and we obtain `resSt7.mem.read32 (exprAddr e + 0) = (A.denoteExpr e).tag` in local 2!
    dsimp only [prefHead] at h ⊢
    simp only [List.cons_append, List.nil_append] at h ⊢
    cases f with | zero => cases h | succ f1 =>
    cases f1 with | zero => simp [byteEvalInstrs, byteEvalInstr] at h | succ f2 =>
    simp only [byteEvalInstrs, byteEvalInstr, hl0] at h ⊢
    cases f2 with | zero => simp [byteEvalInstrs, byteEvalInstr] at h | succ f3 =>
    simp only [byteEvalInstrs, byteEvalInstr] at h ⊢
    cases f3 with | zero => simp [byteEvalInstrs, byteEvalInstr] at h | succ f4 =>
    simp only [byteEvalInstrs, byteEvalInstr, heNe0, Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases f4 with | zero => simp [byteEvalInstrs, byteEvalInstr] at h | succ f5 =>
    simp only [byteEvalInstrs, byteEvalInstr] at h ⊢
    rw [← byteEvalInstr_congr hagree f1HelperFn_closed f5 (.call 7) _ (by rfl)] at h
    cases h7 : byteEvalInstr verticalEnv f5 (.call 7) _ with
    | trap _ => rw [h7] at h; cases h
    | ok c7 st7 =>
      rw [h7] at h
      cases c7 with
      | br _ | ret => exact h
      | normal =>
        have h7m : memAgreeOn m st7.mem 0x05000000 0x37400000 := by
          cases f5 with
          | zero => simp [byteEvalInstr] at h7
          | succ f5' =>
            simp only [byteEvalInstr] at h7
            have hsp7 : verticalEnv 7 = some { numParams := 1, numResults := 0, rawBytes := rawBody_stat_inc } := rfl
            simp only [hsp7, decode_stat_inc, popArgs, List.nil_append] at h7
            cases h7e : byteEvalInstrs verticalEnv f5'
                [.localGet 0, .localGet 0, .i32Load 2 0, .i32Const 1, .i32Add, .i32Store 2 0]
                { locals := initLocals [36], globals := g, mem := m, stack := [] } with
            | trap _ => rw [h7e] at h7; cases h7
            | ok cc7 res7 =>
              rw [h7e] at h7
              obtain ⟨_, _, _, hm7st⟩ := eval_stat_inc h7e
              have hm7Lo : memAgreeOn m res7.mem 0x05000000 0x37400000 :=
                memAgreeOn_store32_disjoint hm7st (by decide) (Or.inl (by decide))
              cases cc7 with
              | normal | ret => simp only [takeResults] at h7; cases h7; exact hm7Lo
              | br _ => simp at h7
        have hst7l0 : st7.locals 0 = e ∧ st7.stack = [] := by
          cases f5 with
          | zero => simp [byteEvalInstr] at h7
          | succ f5' =>
            simp only [byteEvalInstr] at h7
            have hsp7 : verticalEnv 7 = some { numParams := 1, numResults := 0, rawBytes := rawBody_stat_inc } := rfl
            simp only [hsp7, decode_stat_inc, popArgs, List.nil_append] at h7
            cases h7e : byteEvalInstrs verticalEnv f5'
                [.localGet 0, .localGet 0, .i32Load 2 0, .i32Const 1, .i32Add, .i32Store 2 0]
                { locals := initLocals [36], globals := g, mem := m, stack := [] } with
            | trap _ => rw [h7e] at h7; cases h7
            | ok cc7 res7 =>
              rw [h7e] at h7
              cases cc7 with
              | normal | ret => simp only [takeResults] at h7; cases h7; exact ⟨hl0, rfl⟩
              | br _ => simp at h7
        cases f5 with | zero => cases h | succ f7 =>
        cases f7 with | zero => simp [byteEvalInstrs, byteEvalInstr] at h | succ f8 =>
        simp only [byteEvalInstrs, byteEvalInstr, hst7l0.1, hst7l0.2] at h ⊢
        rw [← byteEvalInstr_congr hagree f1HelperFn_closed f8 (.call 206) _ (by rfl)] at h
        cases h215 : byteEvalInstr verticalEnv f8 (.call 206) _ with
        | trap _ => rw [h215] at h; cases h
        | ok c215 st215 =>
          rw [h215] at h
          cases c215 with
          | br _ | ret => exact h
          | normal =>
            have hst215stk : st215.stack = [(A.denoteExpr e).tag] := by
              cases f8 with
              | zero => simp [byteEvalInstr] at h215
              | succ f8' =>
                simp only [byteEvalInstr] at h215
                have hsp215 : verticalEnv 206 = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_tag } := rfl
                simp only [hsp215, decode_chk_expr_tag, popArgs, List.nil_append] at h215
                cases h215e : byteEvalInstrs verticalEnv f8' (exprFieldInstrs 109051904)
                    { locals := initLocals [e], globals := st7.globals, mem := st7.mem, stack := [] } with
                | trap _ => rw [h215e] at h215; cases h215
                | ok cc215 res215 =>
                  rw [h215e] at h215
                  obtain ⟨hcc215, hs215, _, _⟩ := eval_r2_expr_field (off := 0) rfl h215e
                  subst hcc215
                  dsimp only at h215
                  rw [hs215] at h215
                  simp only [takeResults, List.nil_append, hst7l0.2] at h215
                  cases h215
                  have he0 : initLocals [e] 0 = e := rfl
                  rw [he0, UInt32.add_zero]
                  have hlt := A.expr_valid_lt e heV
                  have hea := exprAddr_toNat e hlt
                  have heq := (read32_eq_of_memAgreeOn h7m (c := exprAddr e) (by omega) (by unfold exprMaxEntries at hlt; omega) (by unfold exprMaxEntries at hlt; omega)).symm
                  rw [heq, A.expr_tag_eq e heV]
                  rfl
            cases f8 with | zero => cases h | succ f10 =>
            cases f10 with | zero => simp [byteEvalInstrs, byteEvalInstr] at h | succ f11 =>
            simp only [byteEvalInstrs, byteEvalInstr, hst215stk] at h ⊢
            rcases htagLe3 with h1t | h23t
            · dsimp only [prefTail] at h ⊢
              simp only [List.cons_append, List.nil_append] at h ⊢
              have hfvOk : instrsCallsOnly isF1HelperFn inferTypeFvarBranch = true := rfl
              cases f11 with | zero => cases h | succ fa =>
              cases fa with | zero => simp [byteEvalInstrs, byteEvalInstr] at h | succ fb =>
              simp only [byteEvalInstrs, byteEvalInstr, setAt, beq_self_eq_true, ↓reduceIte, h1t] at h ⊢
              cases fb with | zero => simp [byteEvalInstrs, byteEvalInstr] at h | succ fc =>
              simp only [byteEvalInstrs, byteEvalInstr] at h ⊢
              cases fc with | zero => simp [byteEvalInstrs, byteEvalInstr] at h | succ fd =>
              simp only [byteEvalInstrs, byteEvalInstr] at h ⊢
              have hc1 : (boolToU32 ((1 : UInt32) ≤ 1) != 0) = true := by decide
              simp only [hc1, ↓reduceIte] at h ⊢
              rw [byteEvalInstrs_f1Helper_to_vertical hext hfvOk] at h
              cases hfv : byteEvalInstrs verticalEnv fd inferTypeFvarBranch
                  { locals := setAt st215.locals 2 1, globals := st215.globals, mem := st215.mem, stack := [] } with
              | trap _ => rw [hfv] at h; cases h
              | ok cf stf =>
                rw [hfv] at h
                rcases byteEvalInstrs_alwaysRetOrBrGe1 inferTypeFvarBranch fd _ cf stf rfl hfv with rfl | ⟨d, rfl⟩
                · exact h
                · exact h
            · have hpres : ∀ (is1 is2 : List Instr) (fk : Nat) (stk : ByteState),
                  instrsCallsOnly isF1HelperFn is1 = true →
                  instrsPreservesLocal 2 is1 = true →
                  stk.locals 2 = (A.denoteExpr e).tag →
                  byteEvalInstrs envM fk (is1 ++ is2) stk = .ok cc st' →
                  (∀ f2 st2, st2.locals 2 = (A.denoteExpr e).tag →
                    byteEvalInstrs envM f2 is2 st2 = .ok cc st' →
                    byteEvalInstrs verticalEnv f2 is2 st2 = .ok cc st') →
                  byteEvalInstrs verticalEnv fk (is1 ++ is2) stk = .ok cc st' := by
                intro is1 is2
                induction is1 with
                | nil => intro fk stk _ _ hl2 hk hcont; exact hcont fk stk hl2 hk
                | cons ii rr ih =>
                  intro fk stk hok hpr hl2 hk hcont
                  simp only [instrsCallsOnly, Bool.and_eq_true] at hok
                  simp only [instrsPreservesLocal, Bool.and_eq_true] at hpr
                  cases fk with
                  | zero => cases hk
                  | succ fk' =>
                    simp only [List.cons_append, byteEvalInstrs] at hk ⊢
                    rw [← byteEvalInstr_congr hagree f1HelperFn_closed fk' ii stk hok.1] at hk
                    cases hevi : byteEvalInstr verticalEnv fk' ii stk with
                    | trap _ => rw [hevi] at hk; cases hk
                    | ok ci st1 =>
                      rw [hevi] at hk
                      cases ci with
                      | normal =>
                        have hl2' : st1.locals 2 = (A.denoteExpr e).tag :=
                          (byteEvalInstr_preservesLocal fk' ii stk .normal st1 hpr.1 hevi).trans hl2
                        exact ih fk' st1 hok.2 hpr.2 hl2' hk hcont
                      | br _ | ret => exact hk
              refine hpres prefTail _ (f11 + 1) _ hprefTailOk rfl (by simp [setAt]) h ?_
              intro f2 st2 hl2 hblkEpi
              cases f2 with
              | zero => cases hblkEpi
              | succ f2' =>
                simp only [List.cons_append, List.nil_append, byteEvalInstrs] at hblkEpi ⊢
                cases f2' with
                | zero => simp [byteEvalInstr] at hblkEpi
                | succ f2'' =>
                  simp only [byteEvalInstr] at hblkEpi ⊢
                  have hdispEq : byteEvalInstrs envM f2''
                      (inferTypeDispatch appB lamB piB letB litNatB litStrB projB) st2 =
                      byteEvalInstrs verticalEnv f2''
                      (inferTypeDispatch appB lamB piB letB litNatB litStrB projB) st2 := by
                    rcases h23t with h2t | h3t
                    · unfold inferTypeDispatch
                      cases f2'' with | zero => rfl | succ fa =>
                      cases fa with | zero => rfl | succ fb =>
                      simp only [byteEvalInstrs, byteEvalInstr, hl2, h2t]
                      cases fb with | zero => rfl | succ fc =>
                      simp only [byteEvalInstrs, byteEvalInstr]
                      cases fc with | zero => rfl | succ fd =>
                      simp only [byteEvalInstrs, byteEvalInstr]
                      cases fd with | zero => rfl | succ fe =>
                      simp only [byteEvalInstrs, byteEvalInstr]
                      have hcond2 : (boolToU32 ((2 : UInt32) == 2) != 0) = true := by decide
                      simp only [hcond2, ↓reduceIte]
                      rw [byteEvalInstrs_f1Helper_to_vertical hext hsortOk]
                      cases hsb : byteEvalInstrs verticalEnv fe inferTypeSortBranch _ with
                      | trap _ => rfl
                      | ok cs sts =>
                        rcases byteEvalInstrs_alwaysRetOrBrGe1 inferTypeSortBranch fe _ cs sts rfl hsb with rfl | ⟨d, rfl⟩
                        · rfl
                        · rfl
                    · unfold inferTypeDispatch
                      cases f2'' with | zero => rfl | succ fa =>
                      cases fa with | zero => rfl | succ fb =>
                      simp only [byteEvalInstrs, byteEvalInstr, hl2, h3t]
                      cases fb with | zero => rfl | succ fc =>
                      simp only [byteEvalInstrs, byteEvalInstr]
                      cases fc with | zero => rfl | succ fd =>
                      simp only [byteEvalInstrs, byteEvalInstr]
                      cases fd with | zero => rfl | succ fe =>
                      simp only [byteEvalInstrs, byteEvalInstr]
                      have hcond2 : (boolToU32 ((3 : UInt32) == 2) != 0) = false := by decide
                      simp only [hcond2, Bool.false_eq_true, ↓reduceIte]
                      cases fe with | zero => rfl | succ ff =>
                      simp only [byteEvalInstrs, byteEvalInstr, hl2, h3t]
                      cases ff with | zero => rfl | succ fg =>
                      simp only [byteEvalInstrs, byteEvalInstr]
                      cases fg with | zero => rfl | succ fh =>
                      simp only [byteEvalInstrs, byteEvalInstr]
                      cases fh with | zero => rfl | succ fi =>
                      simp only [byteEvalInstrs, byteEvalInstr]
                      have hcond3 : (boolToU32 ((3 : UInt32) == 3) != 0) = true := by decide
                      simp only [hcond3, ↓reduceIte]
                      rw [byteEvalInstrs_f1Helper_to_vertical hext hconstOk]
                      cases hcb : byteEvalInstrs verticalEnv fi inferTypeConstBranch _ with
                      | trap _ => rfl
                      | ok cs sts =>
                        rcases byteEvalInstrs_alwaysRetOrBrGe1 inferTypeConstBranch fi _ cs sts rfl hcb with rfl | ⟨d, rfl⟩
                        · rfl
                        · rfl
                  rw [hdispEq] at hblkEpi
                  cases hdb : byteEvalInstrs verticalEnv f2''
                      (inferTypeDispatch appB lamB piB letB litNatB litStrB projB) st2 with
                  | trap _ => rw [hdb] at hblkEpi; cases hblkEpi
                  | ok cd std =>
                    rw [hdb] at hblkEpi
                    cases cd with
                    | normal =>
                      dsimp only at hblkEpi ⊢
                      rw [byteEvalInstrs_f1Helper_to_vertical hext hepiOk] at hblkEpi
                      exact hblkEpi
                    | ret => exact hblkEpi
                    | br d =>
                      cases d with
                      | zero =>
                        dsimp only at hblkEpi ⊢
                        rw [byteEvalInstrs_f1Helper_to_vertical hext hepiOk] at hblkEpi
                        exact hblkEpi
                      | succ _ => exact hblkEpi
  rw [← hsplit] at hvEq
  obtain ⟨hg, hmag, hmag2, _, hA', htyV, hTyp⟩ :=
    eval_infer_type_f1 hdec f m g env lctx A e ty cc st' heV heF1 hvEq htake hty
  exact ⟨hg, hmag, hmag2, hA', htyV, hTyp⟩

-- =============================================================================
-- 7. `$chk_infer_sort` (244), `$chk_check_type` (255), & `$chk_verify_decl_pair` (256)
-- =============================================================================

/--
  Real Wasm32 `$chk_infer_sort(e)` (func 244) soundness:
  Calls `$infer_type(e)` -> `$ensure_sort(ty)` ⇒ `Spec.HasType env lctx (denoteExpr e) (.sort (denoteLevel lvl))`!
-/
theorem chk_infer_sort_f2_sound
    {envM : ModuleEnv} (hext : ExtendsVerticalEnv envM) (hwhnf : WhnfEvalContract envM)
    {f : Nat} {m : ByteMem} {g : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx)
    {e lvl : UInt32} {c : Control} {st' : ByteState}
    (heV : A.exprValid e) (heF1 : FragmentF1 A e)
    (htagLe3 : (A.denoteExpr e).tag = 1 ∨ (A.denoteExpr e).tag = 2 ∨ (A.denoteExpr e).tag = 3)
    (heTyWhnf : ∀ ty, Spec.HasType env lctx (A.denoteExpr e) (A.denoteExpr ty) →
      A.exprValid ty → WhnfFastPath (A.denoteExpr ty))
    (h : byteEvalInstrs envM f chkInferSortInstrs
          { locals := initLocals [e], globals := g, mem := m, stack := [] } = .ok c st')
    (htake : takeResults 1 st'.stack = some [lvl])
    (hnonNeg : ¬(toInt32 lvl < 0)) :
    st'.globals = g ∧
    memAgreeOn m st'.mem 0x2C 0x35000000 ∧
    memAgreeOn m st'.mem 0x35201800 0x35202000 ∧
    (∃ A' : ArenaValid st'.mem st'.globals env lctx,
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr ∧
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel) ∧
    A.lvlValid lvl ∧
    Spec.HasType env lctx (A.denoteExpr e) (.sort (A.denoteLevel lvl)) := by
  unfold chkInferSortInstrs at h
  have hl0 : initLocals [e] 0 = e := rfl
  have henv253 : envM 244 = some { numParams := 1, numResults := 1, rawBytes := rawBody_infer_type } := by
    rw [hext 244 (by decide) (by decide)]; rfl
  have henv235 : envM 226 = some { numParams := 1, numResults := 1, rawBytes := rawBody_ensure_sort } := by
    rw [hext 226 (by decide) (by decide)]; rfl
  obtain ⟨_, _, h⟩ := step_localGet h; rw [hl0] at h
  obtain ⟨appB, lamB, piB, letB, litNatB, litStrB, projB, hdecInf⟩ := decode_infer_type
  obtain ⟨_, _, _, _, resI, _, _, _, _, hpI, _, hcI, htI, h⟩ := step_call henv253 hdecInf h
  simp only [popArgs] at hpI; cases hpI
  simp only [List.nil_append] at hcI
  obtain ⟨ty0, rfl⟩ := takeResults_one_eq_some htI
  obtain ⟨_, _, h⟩ := step_localSet h
  obtain ⟨_, _, h⟩ := step_localGet h
  simp only [setAt, beq_self_eq_true, ↓reduceIte] at h
  obtain ⟨_, _, h⟩ := step_i32Eqz h
  by_cases hty0 : ty0 = 0
  · subst hty0
    obtain ⟨_, _, _, _, _, _, hth, hrest⟩ := step_ifElse_true (by decide) h
    obtain ⟨_, _, hth⟩ := step_i32Const hth
    obtain ⟨rfl, rfl⟩ := step_ret hth
    rcases hrest with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
    · cases h1
    · cases h1
    · cases h1
    · simp only [takeResults] at htake
      have hlvl : lvl = 4294967295 := (List.cons.inj (Option.some.inj htake)).1.symm
      subst hlvl; exact absurd (by decide) hnonNeg
  · obtain ⟨hgI, hmagI, hmagI2, ⟨AI, hAIeV, hAIeD, hAIlV, hAIlD⟩, htyV, hTyp⟩ :=
      eval_infer_type_f1_ext hext hdecInf A heV heF1 htagLe3 hcI htI hty0
    have htyF : (boolToU32 (ty0 == 0) != 0) = false := by rw [beq_false_of_ne hty0]; decide
    obtain ⟨_, _, h⟩ := step_ifElse_false_empty htyF h
    obtain ⟨_, _, h⟩ := step_localGet h
    simp only [setAt, beq_self_eq_true, ↓reduceIte] at h
    obtain ⟨_, _, _, _, resS, _, _, _, _, hpS, _, hcS, htS, h⟩ := step_call henv235 decode_ensure_sort h
    simp only [popArgs] at hpS; cases hpS
    simp only [List.nil_append] at hcS
    obtain ⟨lvlS, rfl⟩ := takeResults_one_eq_some htS
    obtain ⟨_, rfl⟩ := step_nil h
    have hlvlEq : lvlS = lvl := by simpa [takeResults] using htake
    subst hlvlEq
    have htyV' : AI.exprValid ty0 := by rw [hAIeV]; exact htyV
    have htyFast : WhnfFastPath (AI.denoteExpr ty0) := by rw [hAIeD]; exact heTyWhnf ty0 hTyp htyV
    rw [hgI] at hcS
    obtain ⟨hgS, hmagS, hmagS2, ⟨AS, hASeV, hASeD, hASlV, hASlD⟩, hlvlV, hDefEq⟩ :=
      ensure_sort_f2_sound hext hwhnf AI htyV' htyFast hcS htS hnonNeg
    rw [hAIlV] at hlvlV
    rw [hAIeD, hAIlD] at hDefEq
    exact ⟨hgS, memAgreeOn_trans hmagI hmagS, memAgreeOn_trans hmagI2 hmagS2,
      ⟨AS, hASeV.trans hAIeV, hASeD.trans hAIeD, hASlV.trans hAIlV, hASlD.trans hAIlD⟩, hlvlV,
      Spec.HasType.conv hTyp hDefEq (Spec.HasType.sort (A.denoteLevel lvlS))⟩

/--
  Real Wasm32 `$chk_check_type(val, expTy)` (func 255) in `envM` (lifted version of `chk_check_type_f2_sound`).
-/
theorem chk_check_type_f2_sound_ext
    {envM : ModuleEnv} (hext : ExtendsVerticalEnv envM)
    {rest : List Instr}
    (hdec : Decode.decodeBody rawBody_chk_check_type = some ⟨12, chkCheckTypePrefix ++ rest⟩)
    {f : Nat} {m : ByteMem} {g : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx)
    {val expTy : UInt32} {c : Control} {st' : ByteState}
    (hvV : A.exprValid val) (hvF1 : FragmentF1 A val)
    (htagLe3 : (A.denoteExpr val).tag = 1 ∨ (A.denoteExpr val).tag = 2 ∨ (A.denoteExpr val).tag = 3)
    (htV : A.exprValid expTy)
    (hnotPair : (A.denoteExpr val).tag ≠ 5 ∨ (A.denoteExpr expTy).tag ≠ 6)
    (hinferEq : ∀ ty', Spec.HasType env lctx (A.denoteExpr val) (A.denoteExpr ty') →
      A.exprValid ty' → ty' = expTy)
    (h : byteEvalInstrs envM f (chkCheckTypePrefix ++ rest)
          { locals := initLocals [val, expTy], globals := g, mem := m, stack := [] } = .ok c st')
    {res : UInt32} (hresNe0 : res ≠ 0)
    (htake : takeResults 1 st'.stack = some [res]) :
    st'.globals = g ∧
    memAgreeOn m st'.mem 0x2C 0x35000000 ∧
    (∃ A' : ArenaValid st'.mem st'.globals env lctx,
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr ∧
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel) ∧
    Spec.HasType env lctx (A.denoteExpr val) (A.denoteExpr expTy) := by
  have henv247 : envM 238 = some { numParams := 2, numResults := 1, rawBytes := rawBody_chk_count_lam_forall } := by
    rw [hext 238 (by decide) (by decide)]; rfl
  have henv253 : envM 244 = some { numParams := 1, numResults := 1, rawBytes := rawBody_infer_type } := by
    rw [hext 244 (by decide) (by decide)]; rfl
  have henv246 : envM 237 = some { numParams := 2, numResults := 1, rawBytes := rawBody_chk_require_def_eq_types } := by
    rw [hext 237 (by decide) (by decide)]; rfl
  unfold chkCheckTypePrefix at h
  simp only [List.cons_append, List.nil_append] at h
  have hl0 : initLocals [val, expTy] 0 = val := rfl
  have hl1 : initLocals [val, expTy] 1 = expTy := rfl
  obtain ⟨_, _, h⟩ := step_localGet h; rw [hl0] at h
  obtain ⟨_, _, h⟩ := step_localGet h; rw [hl1] at h
  obtain ⟨_, _, args1, _, resSt1, ret1, _, _, _, hp1, _, hc1, ht1, h⟩ :=
    step_call henv247 decode_chk_count_lam_forall h
  simp only [popArgs] at hp1
  obtain ⟨hargs1, hcs1⟩ := Prod.mk.inj (Option.some.inj hp1)
  rw [← hargs1] at hc1; rw [← hcs1] at h
  simp only [List.nil_append, List.cons_append] at hc1
  obtain ⟨_, hstk1, hg1, hm1⟩ := eval_chk_count_lam_forall_zero (hext 206 (by decide) (by decide)) A hvV htV hnotPair hc1
  rw [hstk1] at ht1; simp only [takeResults] at ht1; cases ht1
  rw [hg1, hm1] at h; dsimp only at h
  obtain ⟨_, _, h⟩ := step_localSet h
  obtain ⟨_, _, h⟩ := step_localGet h
  simp only [setAt, beq_self_eq_true, ↓reduceIte] at h
  obtain ⟨_, _, h⟩ := step_i32Eqz h
  obtain ⟨_, _, _, _, _, _, hth, hrest⟩ := step_ifElse_true (by decide) h
  obtain ⟨_, _, hth⟩ := step_localGet hth
  simp only [setAt, beq_iff_eq, show (0 : Nat) ≠ 7 by decide, ↓reduceIte] at hth; rw [hl0] at hth
  obtain ⟨appB, lamB, piB, letB, litNatB, litStrB, projB, hdecInf⟩ := decode_infer_type
  obtain ⟨_, _, _, _, resStI, _, _, _, _, hpI, _, hcI, htI, hth⟩ := step_call henv253 hdecInf hth
  simp only [popArgs] at hpI; cases hpI
  simp only [List.nil_append] at hcI
  obtain ⟨ty0, rfl⟩ := takeResults_one_eq_some htI
  obtain ⟨_, _, hth⟩ := step_localSet hth
  obtain ⟨_, _, hth⟩ := step_localGet hth
  simp only [setAt, beq_self_eq_true, ↓reduceIte] at hth
  obtain ⟨_, _, hth⟩ := step_i32Eqz hth
  by_cases hty0 : ty0 = 0
  · subst hty0
    obtain ⟨_, _, _, _, _, _, hthZ, hrestZ⟩ := step_ifElse_true (by decide) hth
    obtain ⟨_, _, hthZ⟩ := step_i32Const hthZ
    obtain ⟨rfl, rfl⟩ := step_ret hthZ
    rcases hrestZ with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
    · cases h1
    · cases h1
    · cases h1
    · rcases hrest with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
      · cases h1
      · cases h1
      · cases h1
      · simp only [takeResults] at htake
        have h0r : (0 : UInt32) = res := (List.cons.inj (Option.some.inj htake)).1
        exact absurd h0r.symm hresNe0
  · obtain ⟨hgI, hmagI, _, ⟨AI, hAIeV, hAIeD, hAIlV, hAIlD⟩, htyV, hTyp⟩ :=
      eval_infer_type_f1_ext hext hdecInf A hvV hvF1 htagLe3 hcI htI hty0
    have htyEq : ty0 = expTy := hinferEq ty0 hTyp htyV
    have hty0F : (boolToU32 (ty0 == 0) != 0) = false := by rw [beq_false_of_ne hty0]; decide
    obtain ⟨_, _, hth⟩ := step_ifElse_false_empty hty0F hth
    obtain ⟨_, _, hth⟩ := step_localGet hth
    simp only [setAt, beq_self_eq_true, ↓reduceIte] at hth
    obtain ⟨_, _, hth⟩ := step_localGet hth
    simp only [setAt, beq_iff_eq, show (1 : Nat) ≠ 13 by decide, show (1 : Nat) ≠ 7 by decide, ↓reduceIte] at hth
    rw [hl1, htyEq] at hth
    obtain ⟨_, _, argsD, _, resStD, retD, _, _, _, hpD, _, hcD, htD, hth⟩ :=
      step_call henv246 decode_chk_require_def_eq_types hth
    simp only [popArgs] at hpD
    obtain ⟨hargsD, hcsD⟩ := Prod.mk.inj (Option.some.inj hpD)
    rw [← hargsD] at hcD; rw [← hcsD] at hth
    simp only [List.nil_append, List.cons_append] at hcD
    unfold chkRequireDefEqTypesInstrs at hcD
    obtain ⟨_, _, hcD⟩ := step_localGet hcD
    obtain ⟨_, _, hcD⟩ := step_localGet hcD
    obtain ⟨_, _, hcD⟩ := step_i32Ne hcD
    have hdl0 : initLocals [expTy, expTy] 0 = expTy := rfl
    have hdl1 : initLocals [expTy, expTy] 1 = expTy := rfl
    rw [hdl0, hdl1] at hcD
    obtain ⟨_, _, hcD⟩ := step_ifElse_false_empty (by simp [boolToU32]) hcD
    obtain ⟨_, _, hcD⟩ := step_i32Const hcD
    obtain ⟨_, rfl⟩ := step_nil hcD
    obtain ⟨rfl, rfl⟩ := step_ret hth
    rcases hrest with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
    · cases h1
    · cases h1
    · cases h1
    · dsimp only
      rw [htyEq] at hTyp
      rw [hgI]
      exact ⟨rfl, hmagI, ⟨AI, hAIeV, hAIeD, hAIlV, hAIlD⟩, hTyp⟩

/--
  Real Wasm32 `$chk_verify_decl_pair(val, ty, requireProp)` (func 256) soundness:
  Proves:
  1. `∃ u, Spec.HasType env [] (denoteExpr ty) (.sort u)`,
  2. `requireProp = 1 → Spec.HasType env [] (denoteExpr ty) (.sort .zero)`,
  3. `Spec.HasType env [] (denoteExpr val) (denoteExpr ty)`, AND
  4. `ArenaValid` + `memAgreeOn 0x2C 0x35000000` preserved!
-/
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

private theorem decode_level_is_zero_local :
    Decode.decodeBody rawBody_level_is_zero = some ⟨0, [.localGet 0, .i32Eqz]⟩ := rfl

theorem chk_verify_decl_pair_f2_sound
    {envM : ModuleEnv} (hext : ExtendsVerticalEnv envM) (hwhnf : WhnfEvalContract envM)
    {rest : List Instr}
    (hdec : Decode.decodeBody rawBody_chk_verify_decl_pair = some ⟨12, chkVerifyDeclPairPrefix ++ rest⟩)
    {f : Nat} {m : ByteMem} {g : Nat → UInt32} {env : VEnv}
    (A : ArenaValid m g env [])
    {val ty reqProp : UInt32} {c : Control} {st' : ByteState}
    (hvV : A.exprValid val) (hvF1 : FragmentF1 A val)
    (hvTag : (A.denoteExpr val).tag = 1 ∨ (A.denoteExpr val).tag = 2 ∨ (A.denoteExpr val).tag = 3)
    (htV : A.exprValid ty) (htF1 : FragmentF1 A ty)
    (htTag : (A.denoteExpr ty).tag = 1 ∨ (A.denoteExpr ty).tag = 2 ∨ (A.denoteExpr ty).tag = 3)
    (htTyWhnf : ∀ t, Spec.HasType env [] (A.denoteExpr ty) (A.denoteExpr t) →
      A.exprValid t → WhnfFastPath (A.denoteExpr t))
    (hinferEq : ∀ ty', Spec.HasType env [] (A.denoteExpr val) (A.denoteExpr ty') →
      A.exprValid ty' → ty' = ty)
    (h : byteEvalInstrs envM f (chkVerifyDeclPairPrefix ++ rest)
          { locals := initLocals [val, ty, reqProp], globals := g, mem := m, stack := [] } = .ok c st')
    {res : UInt32} (hresNe0 : res ≠ 0)
    (htake : takeResults 1 st'.stack = some [res]) :
    st'.globals = g ∧
    memAgreeOn m st'.mem 0x2C 0x35000000 ∧
    (∃ A' : ArenaValid st'.mem st'.globals env [],
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr ∧
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel) ∧
    (∃ u : VLevel, Spec.HasType env [] (A.denoteExpr ty) (.sort u)) ∧
    (reqProp = 1 → Spec.HasType env [] (A.denoteExpr ty) (.sort .zero)) ∧
    Spec.HasType env [] (A.denoteExpr val) (A.denoteExpr ty) := by
  have henv4 : envM 4 = some { numParams := 3, numResults := 0, rawBytes := rawBody_set_error } := by
    rw [hext 4 (by decide) (by decide)]; rfl
  have henv32 : envM 32 = some { numParams := 1, numResults := 1, rawBytes := rawBody_level_is_zero } := by
    rw [hext 32 (by decide) (by decide)]; rfl
  have henv244 : envM 235 = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_infer_sort } := by
    rw [hext 235 (by decide) (by decide)]; rfl
  have henv247 : envM 238 = some { numParams := 2, numResults := 1, rawBytes := rawBody_chk_count_lam_forall } := by
    rw [hext 238 (by decide) (by decide)]; rfl
  have henv255 : envM 246 = some { numParams := 2, numResults := 1, rawBytes := rawBody_chk_check_type } := by
    rw [hext 246 (by decide) (by decide)]; rfl
  have hnotPair : (A.denoteExpr val).tag ≠ 5 ∨ (A.denoteExpr ty).tag ≠ 6 := by
    left; rcases hvTag with h1 | h1 | h1 <;> simp [h1]
  unfold chkVerifyDeclPairPrefix at h
  simp only [List.cons_append, List.nil_append] at h
  have hl0 : initLocals [val, ty, reqProp] 0 = val := rfl
  have hl1 : initLocals [val, ty, reqProp] 1 = ty := rfl
  have hl2 : initLocals [val, ty, reqProp] 2 = reqProp := rfl
  obtain ⟨_, _, h⟩ := step_localGet h; rw [hl0] at h
  obtain ⟨_, _, h⟩ := step_localGet h; rw [hl1] at h
  obtain ⟨_, _, args1, _, resSt1, ret1, _, _, _, hp1, _, hc1, ht1, h⟩ :=
    step_call henv247 decode_chk_count_lam_forall h
  simp only [popArgs] at hp1
  obtain ⟨hargs1, hcs1⟩ := Prod.mk.inj (Option.some.inj hp1)
  rw [← hargs1] at hc1; rw [← hcs1] at h
  simp only [List.nil_append, List.cons_append] at hc1
  obtain ⟨_, hstk1, hg1, hm1⟩ := eval_chk_count_lam_forall_zero (hext 206 (by decide) (by decide)) A hvV htV hnotPair hc1
  rw [hstk1] at ht1; simp only [takeResults] at ht1; cases ht1
  rw [hg1, hm1] at h; dsimp only at h
  obtain ⟨_, _, h⟩ := step_localSet h
  obtain ⟨_, _, h⟩ := step_localGet h
  simp only [setAt, beq_self_eq_true, ↓reduceIte] at h
  obtain ⟨_, _, h⟩ := step_i32Eqz h
  obtain ⟨_, _, _, _, _, _, hth, hrest⟩ := step_ifElse_true (by decide) h
  -- Call `$chk_infer_sort(ty)` (244)
  obtain ⟨_, _, hth⟩ := step_localGet hth
  simp only [setAt, beq_iff_eq, show (1 : Nat) ≠ 8 by decide, ↓reduceIte] at hth; rw [hl1] at hth
  obtain ⟨_, _, _, _, resS, _, _, _, _, hpS, _, hcS, htS, hth⟩ :=
    step_call henv244 decode_chk_infer_sort hth
  simp only [popArgs] at hpS; cases hpS
  simp only [List.nil_append] at hcS
  obtain ⟨lvl, rfl⟩ := takeResults_one_eq_some htS
  obtain ⟨_, _, hth⟩ := step_localSet hth
  obtain ⟨_, _, hth⟩ := step_localGet hth
  simp only [setAt, beq_self_eq_true, ↓reduceIte] at hth
  obtain ⟨_, _, hth⟩ := step_i32Const hth
  obtain ⟨_, _, hth⟩ := step_i32LtS hth
  by_cases hneg : toInt32 lvl < 0
  · have hltT : (boolToU32 (decide (toInt32 lvl < toInt32 0)) != 0) = true := by
      have : toInt32 0 = 0 := rfl
      rw [this]; simp [hneg, boolToU32]
    obtain ⟨_, _, _, _, _, _, hthZ, hrestZ⟩ := step_ifElse_true hltT hth
    obtain ⟨_, _, hthZ⟩ := step_i32Const hthZ
    obtain ⟨rfl, rfl⟩ := step_ret hthZ
    rcases hrestZ with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
    · cases h1
    · cases h1
    · cases h1
    · rcases hrest with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
      · cases h1
      · cases h1
      · cases h1
      · simp only [takeResults] at htake
        have h0r : (0 : UInt32) = res := (List.cons.inj (Option.some.inj htake)).1
        exact absurd h0r.symm hresNe0
  · have hltF : (boolToU32 (decide (toInt32 lvl < toInt32 0)) != 0) = false := by
      have : toInt32 0 = 0 := rfl
      rw [this]; simp [hneg, boolToU32]
    obtain ⟨_, _, hth⟩ := step_ifElse_false_empty hltF hth
    obtain ⟨hgS, hmagS, hmagS2, ⟨AS, hASeV, hASeD, hASlV, hASlD⟩, hlvlV, hTySort⟩ :=
      chk_infer_sort_f2_sound hext hwhnf A htV htF1 htTag htTyWhnf hcS htS hneg
    -- Check `reqProp && (level_is_zero(lvl) == 0)`
    obtain ⟨_, _, hth⟩ := step_localGet hth
    simp only [setAt, beq_iff_eq, show (2 : Nat) ≠ 13 by decide, show (2 : Nat) ≠ 8 by decide, ↓reduceIte] at hth
    rw [hl2] at hth
    obtain ⟨_, _, hth⟩ := step_localGet hth
    simp only [setAt, beq_self_eq_true, ↓reduceIte] at hth
    obtain ⟨_, _, _, _, resZ, _, _, _, _, hpZ, _, hcZ, htZ, hth⟩ :=
      step_call henv32 decode_level_is_zero_local hth
    simp only [popArgs] at hpZ; cases hpZ
    simp only [List.nil_append] at hcZ
    obtain ⟨_, _, hcZ⟩ := step_localGet hcZ
    obtain ⟨_, _, hcZ⟩ := step_i32Eqz hcZ
    obtain ⟨_, rfl⟩ := step_nil hcZ
    have hzl0 : initLocals [lvl] 0 = lvl := rfl
    rw [hzl0] at htZ; simp only [takeResults] at htZ; cases htZ
    obtain ⟨_, _, hth⟩ := step_i32Eqz hth
    obtain ⟨_, _, hth⟩ := step_i32And hth
    have hpropOk : reqProp = 1 → lvl = 0 := by
      intro hreq
      refine Decidable.byContradiction fun hne0 => ?_
      have hcondT : ((reqProp &&& boolToU32 (boolToU32 (lvl == 0) == 0)) != 0) = true := by
        rw [hreq, beq_false_of_ne hne0]; decide
      obtain ⟨_, _, _, _, _, _, hthE, hrestE⟩ := step_ifElse_true hcondT hth
      obtain ⟨_, _, hthE⟩ := step_i32Const hthE
      obtain ⟨_, _, hthE⟩ := step_localGet hthE
      obtain ⟨_, _, hthE⟩ := step_localGet hthE
      obtain ⟨_, _, _, _, _, _, _, _, _, hpE, _, _, htE, hthE⟩ := step_call henv4 decode_set_error hthE
      simp only [popArgs] at hpE
      obtain ⟨_, hcsE⟩ := Prod.mk.inj (Option.some.inj hpE)
      rw [← hcsE] at hthE
      simp only [takeResults] at htE; cases htE
      obtain ⟨_, _, hthE⟩ := step_i32Const hthE
      obtain ⟨rfl, rfl⟩ := step_ret hthE
      rcases hrestE with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
      · cases h1
      · cases h1
      · cases h1
      · rcases hrest with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
        · cases h1
        · cases h1
        · cases h1
        · simp only [takeResults] at htake
          have h0r : (0 : UInt32) = res := (List.cons.inj (Option.some.inj htake)).1
          exact absurd h0r.symm hresNe0
    by_cases hcondB : ((reqProp &&& boolToU32 (boolToU32 (lvl == 0) == 0)) != 0) = true
    · obtain ⟨_, _, _, _, _, _, hthE, hrestE⟩ := step_ifElse_true hcondB hth
      obtain ⟨_, _, hthE⟩ := step_i32Const hthE
      obtain ⟨_, _, hthE⟩ := step_localGet hthE
      obtain ⟨_, _, hthE⟩ := step_localGet hthE
      obtain ⟨_, _, _, _, _, _, _, _, _, hpE, _, _, htE, hthE⟩ := step_call henv4 decode_set_error hthE
      simp only [popArgs] at hpE
      obtain ⟨_, hcsE⟩ := Prod.mk.inj (Option.some.inj hpE)
      rw [← hcsE] at hthE
      simp only [takeResults] at htE; cases htE
      obtain ⟨_, _, hthE⟩ := step_i32Const hthE
      obtain ⟨rfl, rfl⟩ := step_ret hthE
      rcases hrestE with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
      · cases h1
      · cases h1
      · cases h1
      · rcases hrest with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
        · cases h1
        · cases h1
        · cases h1
        · simp only [takeResults] at htake
          have h0r : (0 : UInt32) = res := (List.cons.inj (Option.some.inj htake)).1
          exact absurd h0r.symm hresNe0
    · have hcondF : ((reqProp &&& boolToU32 (boolToU32 (lvl == 0) == 0)) != 0) = false := by
        cases h0 : ((reqProp &&& boolToU32 (boolToU32 (lvl == 0) == 0)) != 0)
        · rfl
        · exact absurd h0 hcondB
      obtain ⟨_, _, hth⟩ := step_ifElse_false_empty hcondF hth
      -- Call `$chk_check_type(val, ty)` (255)
      obtain ⟨_, _, hth⟩ := step_localGet hth
      simp only [setAt, beq_iff_eq, show (0 : Nat) ≠ 13 by decide, show (0 : Nat) ≠ 8 by decide, ↓reduceIte] at hth
      rw [hl0] at hth
      obtain ⟨_, _, hth⟩ := step_localGet hth
      simp only [setAt, beq_iff_eq, show (1 : Nat) ≠ 13 by decide, show (1 : Nat) ≠ 8 by decide, ↓reduceIte] at hth
      rw [hl1] at hth
      obtain ⟨restC, hdecC⟩ := decode_chk_check_type_prefix
      obtain ⟨_, _, argsC, _, resC, retC, _, _, _, hpC, _, hcC, htC, hth⟩ :=
        step_call henv255 hdecC hth
      simp only [popArgs] at hpC
      obtain ⟨hargsC, hcsC⟩ := Prod.mk.inj (Option.some.inj hpC)
      rw [← hargsC] at hcC; rw [← hcsC] at hth
      simp only [List.nil_append, List.cons_append] at hcC
      obtain ⟨rfl, rfl⟩ := step_ret hth
      rcases hrest with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
      · cases h1
      · cases h1
      · cases h1
      · obtain ⟨rC, rfl⟩ := takeResults_one_eq_some htC
        have hrCEq : rC = res := by simpa [takeResults] using htake
        subst hrCEq
        have hvV' : AS.exprValid val := by rw [hASeV]; exact hvV
        have htV' : AS.exprValid ty := by rw [hASeV]; exact htV
        have hvF1' : FragmentF1 AS val := by
          cases hgS
          exact FragmentF1.preserveCore hASeV hASeD hASlV hASlD hmagS hmagS2 hvF1
        have hvTag' : (AS.denoteExpr val).tag = 1 ∨ (AS.denoteExpr val).tag = 2 ∨ (AS.denoteExpr val).tag = 3 := by
          rw [hASeD]; exact hvTag
        have hnotPair' : (AS.denoteExpr val).tag ≠ 5 ∨ (AS.denoteExpr ty).tag ≠ 6 := by
          rw [hASeD]; exact hnotPair
        have hinferEq' : ∀ ty', Spec.HasType env [] (AS.denoteExpr val) (AS.denoteExpr ty') →
            AS.exprValid ty' → ty' = ty := by
          intro ty' hT hV; rw [hASeD] at hT; rw [hASeV] at hV; exact hinferEq ty' hT hV
        obtain ⟨hgC, hmagC, ⟨AC, hACeV, hACeD, hAClV, hAClD⟩, hValTyp⟩ :=
          chk_check_type_f2_sound_ext hext hdecC AS hvV' hvF1' hvTag' htV' hnotPair' hinferEq' hcC hresNe0 htC
        rw [hASeD] at hValTyp
        refine ⟨hgC.trans hgS, memAgreeOn_trans hmagS hmagC,
          ⟨AC, hACeV.trans hASeV, hACeD.trans hASeD, hAClV.trans hASlV, hAClD.trans hASlD⟩,
          ⟨A.denoteLevel lvl, hTySort⟩, ?_, hValTyp⟩
        intro hreq
        have hlvl0 := hpropOk hreq
        rw [hlvl0, A.lvl_zero_eq] at hTySort
        exact hTySort

-- =============================================================================
-- 8. Actual Wasm32 Declaration-Acceptance Entry Point: `$chk_add_decl` (257)
-- =============================================================================

/-- Mathematical `VDecl` corresponding to Wasm `$chk_add_decl` kind (`1 = axiom`, `2 = def`, `3 = thm`). -/
def mkDeclOfKind (kind : UInt32) (name : VName) (lps : List VName) (ty val : VExpr) (hints : UInt32) : VDecl :=
  if kind == 1 then .axiom name lps ty
  else if kind == 2 then .defn name lps ty val hints
  else .thm name lps ty val

private theorem store32_decl_field_facts {m m' : ByteMem} {did off v : UInt32}
    (hdidLt : did.toNat < declMaxEntries) (hoff : off.toNat ≤ 24)
    (hs : m.store32 (declAddr did + off) v = some m') :
    m'.sizeBytes = m.sizeBytes ∧
    (∀ a : UInt32, a.toNat < (declAddr did).toNat ∨ (declAddr did).toNat + 64 ≤ a.toNat →
      m'.read8 a = m.read8 a) ∧
    m'.read32 (declAddr did + off) = v ∧
    (∀ off' : UInt32, off'.toNat ≤ 24 → (off'.toNat + 4 ≤ off.toNat ∨ off.toNat + 4 ≤ off'.toNat) →
      m'.read32 (declAddr did + off') = m.read32 (declAddr did + off')) := by
  have hda := declAddr_toNat did hdidLt
  have hnoWrap : (declAddr did + off).toNat + 4 ≤ 2 ^ 32 := by
    rw [UInt32.toNat_add, hda]; unfold declMaxEntries at hdidLt; omega
  have hsum : (declAddr did + off).toNat = (declAddr did).toNat + off.toNat := by
    rw [UInt32.toNat_add, hda]; unfold declMaxEntries at hdidLt
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨by unfold ByteMem.store32 at hs; split at hs <;> cases hs; rfl, ?_, ByteMem.read32_store32_same hs hnoWrap, ?_⟩
  · intro a ha
    exact ByteMem.read8_store32_disjoint hs hnoWrap (by omega)
  · intro off' hoff' hdisj
    have hsum' : (declAddr did + off').toNat = (declAddr did).toNat + off'.toNat := by
      rw [UInt32.toNat_add, hda]; unfold declMaxEntries at hdidLt
      exact Nat.mod_eq_of_lt (by omega)
    have hnoWrap' : (declAddr did + off').toNat + 4 ≤ 2 ^ 32 := by omega
    exact ByteMem.read32_store32_disjoint hs hnoWrap hnoWrap' (by omega)

/-- Helper: `$env_find` (232) starting from empty stack always leaves a 1-element stack `[v]`. -/
private theorem eval_env_find_stack_singleton {f : Nat} {m : ByteMem} {g : Nat → UInt32}
    {env : VEnv} {lctx : VLctx} (A : ArenaValid m g env lctx)
    {name : UInt32} {c : Control} {st' : ByteState}
    (h : byteEvalInstrs verticalEnv f envFindInstrs
          { locals := initLocals [name], globals := g, mem := m, stack := [] } = .ok c st') :
    ∃ v : UInt32, st'.stack = [v] := by
  unfold envFindInstrs at h
  obtain ⟨_, _, h⟩ := step_globalGet h
  obtain ⟨_, _, h⟩ := step_i32Const h
  obtain ⟨_, _, h⟩ := step_i32LeU h
  by_cases hle : g 5 ≤ 1
  · have ht : (boolToU32 (decide (g 5 ≤ 1)) != 0) = true := by simp [hle, boolToU32]
    obtain ⟨_, _, _, _, _, _, hth, hrest⟩ := step_ifElse_true ht h
    obtain ⟨_, _, hth⟩ := step_i32Const hth
    obtain ⟨_, _, hth⟩ := step_globalSet hth
    obtain ⟨_, _, hth⟩ := step_i32Const hth
    obtain ⟨rfl, rfl⟩ := step_ret hth
    rcases hrest with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
    · cases h1
    · cases h1
    · cases h1
    · exact ⟨0, rfl⟩
  · have hf : (boolToU32 (decide (g 5 ≤ 1)) != 0) = false := by simp [hle, boolToU32]
    obtain ⟨_, _, h⟩ := step_ifElse_false_empty hf h
    obtain ⟨_, _, h⟩ := step_globalGet h
    obtain ⟨_, _, h⟩ := step_localSet h
    obtain ⟨_, _, h⟩ := step_localGet h
    have hl0 : setAt (initLocals [name]) 1 (g 40) 0 = name := rfl
    rw [hl0] at h
    obtain ⟨_, _, _, _, _, _, _, _, _, hp, _, hcH, htH, h⟩ :=
      step_call (by rfl : verticalEnv 214 = some _) decode_chk_name_hash h
    simp only [popArgs] at hp; cases hp
    simp only [List.nil_append] at hcH
    obtain ⟨_, hsH, hgH, hmH⟩ := eval_chk_name_hash_any hcH
    rw [hsH] at htH; simp only [takeResults] at htH; cases htH
    rw [hgH, hmH] at h; dsimp only at h
    obtain ⟨_, _, h⟩ := step_localGet h
    have hl1 : setAt (initLocals [name]) 1 (g 40) 1 = g 40 := rfl
    rw [hl1] at h
    obtain ⟨_, _, h⟩ := step_i32And h
    obtain ⟨_, _, h⟩ := step_localSet h
    obtain ⟨_, _, h⟩ := step_i32Const h
    obtain ⟨_, _, h⟩ := step_localSet h
    obtain ⟨_, _, cb, stB, _, _, hblk, hrestB⟩ := step_block h
    obtain ⟨_, _, cl, stL, _, _, hloop, hrestL⟩ := step_loop_head hblk
    have hloc2Le : (chkNameHash m name &&& g 40).toNat ≤ (g 40).toNat := by
      rw [UInt32.toNat_and]; exact Nat.and_le_right
    obtain ⟨_, _, hresL⟩ := eval_env_find_loop A name _ _ cl stL rfl rfl hloc2Le hloop
    rcases hresL with ⟨rfl, did, hstkL, _⟩ | ⟨rfl, hstkL⟩
    · rcases hrestL with ⟨h1, _⟩ | ⟨_, rfl, rfl⟩
      · cases h1
      · rcases hrestB with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
        · cases h1
        · cases h1
        · cases h1
        · exact ⟨did, hstkL⟩
    · rcases hrestL with ⟨h1, _⟩ | ⟨_, rfl, rfl⟩
      · cases h1
      · rcases hrestB with ⟨h1, _⟩ | ⟨_, htail⟩ | ⟨_, h1, _⟩ | ⟨h1, _⟩
        · cases h1
        · obtain ⟨_, _, htail⟩ := step_i32Const htail
          obtain ⟨_, rfl⟩ := step_nil htail
          exact ⟨0, by simp [hstkL]⟩
        · cases h1
        · cases h1

private theorem eval_chk_is_closed_ne0 {f : Nat} {m : ByteMem} {g : Nat → UInt32}
    {env : VEnv} {lctx : VLctx} (A : ArenaValid m g env lctx)
    {e cl : UInt32} {c : Control} {st' : ByteState}
    (he : A.exprValid e) (hne0 : cl ≠ 0)
    (h : byteEvalInstrs verticalEnv f chkIsClosedInstrs
          { locals := initLocals [e], globals := g, mem := m, stack := [] } = .ok c st')
    (htake : takeResults 1 st'.stack = some [cl]) :
    (A.denoteExpr e).isClosed ∧ st'.globals = g ∧ st'.mem = m := by
  have hstk1 : st'.stack = [1] := by
    unfold chkIsClosedInstrs at h
    have hl0 : initLocals [e] 0 = e := rfl
    obtain ⟨_, _, h⟩ := step_localGet h; rw [hl0] at h
    obtain ⟨_, _, h⟩ := step_i32Eqz h
    have heF : (boolToU32 (e == 0) != 0) = false := by rw [beq_false_of_ne (A.expr_valid_ne0 e he)]; decide
    obtain ⟨_, _, h⟩ := step_ifElse_false_empty heF h
    obtain ⟨_, _, h⟩ := step_localGet h; rw [hl0] at h
    obtain ⟨_, _, _, _, _, _, _, _, _, hp1, _, hc1, ht1, h⟩ :=
      step_call (by rfl : verticalEnv 211 = some _) decode_chk_expr_loose_bvar h
    simp only [popArgs] at hp1; cases hp1; simp only [List.nil_append] at hc1
    obtain ⟨_, hs1, hg1, hm1⟩ := eval_r2_expr_field (off := 24) rfl hc1
    rw [hs1, hl0] at ht1; simp only [takeResults] at ht1; cases ht1
    rw [hg1, hm1] at h; simp only [List.cons_append, List.nil_append] at h
    by_cases h1 : (m.read32 (exprAddr e + 24) != 0) = true
    · obtain ⟨_, _, _, _, _, _, hth, hrest⟩ := step_ifElse_true h1 h
      obtain ⟨_, _, hth⟩ := step_i32Const hth
      obtain ⟨_, _, hth⟩ := step_localGet hth
      obtain ⟨_, _, hth⟩ := step_localGet hth
      obtain ⟨_, _, _, _, _, _, _, _, _, hpL, _, hcL, htL, hth⟩ :=
        step_call (by rfl : verticalEnv 211 = some _) decode_chk_expr_loose_bvar hth
      obtain ⟨_, _, _, _, _, _, _, _, _, hpE, _, hcE, htE, hth⟩ :=
        step_call (by rfl : verticalEnv 4 = some _) decode_set_error hth
      obtain ⟨_, _, hth⟩ := step_i32Const hth
      obtain ⟨rfl, rfl⟩ := step_ret hth
      rcases hrest with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _⟩ | ⟨_, rfl, rfl⟩
      · cases h0
      · cases h0
      · cases h0
      · have h0c : (0 : UInt32) = cl := by simpa [takeResults] using htake
        exact absurd h0c.symm hne0
    · have h1F : (m.read32 (exprAddr e + 24) != 0) = false := by
        cases hb : (m.read32 (exprAddr e + 24) != 0) with
        | false => rfl
        | true => exact absurd hb h1
      obtain ⟨_, _, h⟩ := step_ifElse_false_empty h1F h
      obtain ⟨_, _, h⟩ := step_localGet h; rw [hl0] at h
      obtain ⟨_, _, _, _, _, _, _, _, _, hp2, _, hc2, ht2, h⟩ :=
        step_call (by rfl : verticalEnv 212 = some _) decode_chk_expr_flags h
      simp only [popArgs] at hp2; cases hp2; simp only [List.nil_append] at hc2
      obtain ⟨_, hs2, hg2, hm2⟩ := eval_r2_expr_field (off := 28) rfl hc2
      rw [hs2, hl0] at ht2; simp only [takeResults] at ht2; cases ht2
      rw [hg2, hm2] at h; simp only [List.cons_append, List.nil_append] at h
      obtain ⟨_, _, h⟩ := step_i32Const h
      obtain ⟨_, _, h⟩ := step_i32And h
      by_cases h2 : ((m.read32 (exprAddr e + 28) &&& 1) != 0) = true
      · obtain ⟨_, _, _, _, _, _, hth, hrest⟩ := step_ifElse_true h2 h
        obtain ⟨_, _, hth⟩ := step_i32Const hth
        obtain ⟨_, _, hth⟩ := step_localGet hth
        obtain ⟨_, _, hth⟩ := step_i32Const hth
        obtain ⟨_, _, _, _, _, _, _, _, _, hpE, _, hcE, htE, hth⟩ :=
          step_call (by rfl : verticalEnv 4 = some _) decode_set_error hth
        obtain ⟨_, _, hth⟩ := step_i32Const hth
        obtain ⟨rfl, rfl⟩ := step_ret hth
        rcases hrest with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _⟩ | ⟨_, rfl, rfl⟩
        · cases h0
        · cases h0
        · cases h0
        · have h0c : (0 : UInt32) = cl := by simpa [takeResults] using htake
          exact absurd h0c.symm hne0
      · have h2F : ((m.read32 (exprAddr e + 28) &&& 1) != 0) = false := by
          cases hb : ((m.read32 (exprAddr e + 28) &&& 1) != 0) with
          | false => rfl
          | true => exact absurd hb h2
        obtain ⟨_, _, h⟩ := step_ifElse_false_empty h2F h
        obtain ⟨_, _, h⟩ := step_i32Const h
        obtain ⟨_, rfl⟩ := step_nil h
        rfl
  exact eval_chk_is_closed_sound A he h hstk1

/--
  Internal `byteEvalInstrs` form of `chk_add_decl_f2_sound` (takes `takeResults 1 st'.stack = some [1]`,
  allowing direct composition from `$add_axiom`, `$add_def`, and `$add_thm`).
-/
theorem eval_chk_add_decl_f2_sound
    {envM : ModuleEnv} (hext : ExtendsVerticalEnv envM)
    (hwhnf : WhnfEvalContract envM) (halloc : DeclAllocContract envM)
    {f : Nat} {m : ByteMem} {g : Nat → UInt32} {env : VEnv}
    (A : ArenaValid m g env [])
    {kind name lpsOff lpsLen typeE valE hints reqProp : UInt32}
    (hkind : kind = 1 ∨ kind = 2 ∨ (kind = 3 ∧ reqProp = 1))
    (hnameLt : name.toNat < 2097151)
    (hgInit : 1 < (g 5).toNat ∨ g 40 = 65535)
    (hclean60 : m.read32 60 = 0)
    (htV : A.exprValid typeE) (htF1 : FragmentF1 A typeE)
    (htTag : (A.denoteExpr typeE).tag = 1 ∨ (A.denoteExpr typeE).tag = 2 ∨ (A.denoteExpr typeE).tag = 3)
    (htNoLp : exprHasLpBit m typeE = false)
    (htTyWhnf : ∀ t, Spec.HasType env [] (A.denoteExpr typeE) (A.denoteExpr t) →
      A.exprValid t → WhnfFastPath (A.denoteExpr t))
    (hvInfo : kind ≠ 1 →
      A.exprValid valE ∧ FragmentF1 A valE ∧
      ((A.denoteExpr valE).tag = 1 ∨ (A.denoteExpr valE).tag = 2 ∨ (A.denoteExpr valE).tag = 3) ∧
      exprHasLpBit m valE = false ∧
      (∀ ty', Spec.HasType env [] (A.denoteExpr valE) (A.denoteExpr ty') → A.exprValid ty' → ty' = typeE))
    (hlpBuf : lpsLen.toNat = 0 ∨ (0x2C ≤ lpsOff.toNat ∧ lpsOff.toNat + lpsLen.toNat * 4 ≤ 0x32800000))
    (hAuxDisjExpr : ∀ e : UInt32, A.exprValid e → ∀ n ls, A.denoteExpr e = .const n ls →
      (m.read32 (exprAddr e + 12)).toNat = 0 ∨
      (m.read32 (exprAddr e + 8)).toNat + (m.read32 (exprAddr e + 12)).toNat * 4 ≤ 0x32800000)
    (hAuxDisjDecl : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat →
      let did' := m.read32 (envHtAddr slot)
      did' ≠ 0 →
        (m.read32 (declAddr did' + 12)).toNat = 0 ∨
        (m.read32 (declAddr did' + 8)).toNat + (m.read32 (declAddr did' + 12)).toNat * 4 ≤ 0x32800000)
    (hdidFreshSlot : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat → m.read32 (envHtAddr slot) ≠ g 5)
    (hgCntGt1 : ¬(g 5 + 1 ≤ 1))
    (hgCntBound : (g 5 + 1).toNat ≤ declMaxEntries)
    (hnoGrow : ¬(g 40 < 0xFFFFF ∧ g 40 >>> 1 < g 5 + 1))
    {c : Control} {st' : ByteState}
    (hev : byteEvalInstrs envM f chkAddDeclInstrs
      { locals := initLocals [kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp],
        globals := g, mem := m, stack := [] } = .ok c st')
    (hstk : takeResults 1 st'.stack = some [1]) :
    let lps := readU32ListFrom m lpsOff 0 lpsLen.toNat
    let d := mkDeclOfKind kind name lps (A.denoteExpr typeE) (A.denoteExpr valE) hints
    Spec.ValidDecl env d ∧
    (Spec.ValidEnv env → Spec.ValidEnv (d :: env)) ∧
    st'.globals = setAt g 5 (g 5 + 1) ∧
    ∃ A' : ArenaValid st'.mem st'.globals (d :: env) [],
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel ∧
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr := by
  intro lps d
  unfold chkAddDeclInstrs at hev
  have hl0 : initLocals [kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp] 0 = kind := rfl
  have hl1 : initLocals [kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp] 1 = name := rfl
  have hl2 : initLocals [kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp] 2 = lpsOff := rfl
  have hl3 : initLocals [kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp] 3 = lpsLen := rfl
  have hl4 : initLocals [kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp] 4 = typeE := rfl
  have hl5 : initLocals [kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp] 5 = valE := rfl
  have hl6 : initLocals [kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp] 6 = hints := rfl
  have hl7 : initLocals [kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp] 7 = reqProp := rfl
  have henv4 : envM 4 = some { numParams := 3, numResults := 0, rawBytes := rawBody_set_error } := by
    rw [hext 4 (by decide) (by decide)]; rfl
  have henv222 : envM 213 = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_decl_addr } := by
    rw [hext 213 (by decide) (by decide)]; rfl
  have henv226 : envM 217 = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_is_closed } := by
    rw [hext 217 (by decide) (by decide)]; rfl
  have henv227 : envM 218 = some { numParams := 2, numResults := 1, rawBytes := rawBody_chk_lparams_unique } := by
    rw [hext 218 (by decide) (by decide)]; rfl
  have henv229 : envM 220 = some { numParams := 3, numResults := 1, rawBytes := rawBody_chk_expr_lparams_ok } := by
    rw [hext 220 (by decide) (by decide)]; rfl
  have henv232 : envM 223 = some { numParams := 1, numResults := 1, rawBytes := rawBody_env_find } := by
    rw [hext 223 (by decide) (by decide)]; rfl
  have henv233 : envM 224 = some { numParams := 1, numResults := 1, rawBytes := rawBody_env_insert } := by
    rw [hext 224 (by decide) (by decide)]; rfl
  have henv235 : envM 226 = some { numParams := 1, numResults := 1, rawBytes := rawBody_ensure_sort } := by
    rw [hext 226 (by decide) (by decide)]; rfl
  have henv253 : envM 244 = some { numParams := 1, numResults := 1, rawBytes := rawBody_infer_type } := by
    rw [hext 244 (by decide) (by decide)]; rfl
  have henv256 : envM 247 = some { numParams := 3, numResults := 1, rawBytes := rawBody_chk_verify_decl_pair } := by
    rw [hext 247 (by decide) (by decide)]; rfl
  -- Step 1: `$env_find(name)` == 0 -> `VEnv.find? env name = none`
  obtain ⟨_, _, hev⟩ := step_localGet hev; rw [hl1] at hev
  obtain ⟨fcF, _, _, _, resF, _, ccF, _, _, hpF, hccF, hcF, htF, hev⟩ :=
    step_call henv232 decode_env_find hev
  simp only [popArgs] at hpF; cases hpF
  simp only [List.nil_append] at hcF
  obtain ⟨found, rfl⟩ := takeResults_one_eq_some htF
  obtain ⟨hgF, hmF⟩ := eval_env_find_readOnly hext hgInit hcF
  rw [hgF, hmF] at hev; dsimp only at hev
  have hfound0 : found = 0 := by
    refine Decidable.byContradiction fun hne => ?_
    have hcondT : (found != 0) = true := bne_iff_ne.mpr hne
    obtain ⟨_, _, _, _, _, _, hth, hrest⟩ := step_ifElse_true hcondT hev
    obtain ⟨_, _, hth⟩ := step_i32Const hth
    obtain ⟨_, _, hth⟩ := step_localGet hth
    obtain ⟨_, _, hth⟩ := step_i32Const hth
    obtain ⟨_, _, _, _, _, _, _, _, _, hpE, _, _, htE, hth⟩ := step_call henv4 decode_set_error hth
    simp only [popArgs] at hpE
    obtain ⟨_, hcsE⟩ := Prod.mk.inj (Option.some.inj hpE)
    rw [← hcsE] at hth
    simp only [takeResults] at htE; cases htE
    obtain ⟨_, _, hth⟩ := step_i32Const hth
    obtain ⟨rfl, rfl⟩ := step_ret hth
    rcases hrest with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
    · cases h1
    · cases h1
    · cases h1
    · have h01 : (0 : UInt32) = 1 := (by simpa [takeResults] using hstk); cases h01
  subst hfound0
  have hfreshName : VEnv.find? env name = none := by
    rw [byteEvalInstrs_f1Helper_to_vertical hext (by rfl)] at hcF
    obtain ⟨vf, hstkF⟩ := eval_env_find_stack_singleton A hcF
    rw [hstkF] at htF
    have hv0 : vf = 0 := by simpa [takeResults] using htF
    subst hv0
    have hExecF : byteExecRaw verticalEnv fcF rawBody_env_find [name] g m = some ([0], g, m) := by
      unfold byteExecRaw; rw [decode_env_find]; dsimp only
      rw [hcF]; rcases hccF with rfl | rfl <;> simp [hstkF, hgF, hmF]
    exact env_find_zero_fresh A hnameLt hExecF
  obtain ⟨_, _, hev⟩ := step_ifElse_false_empty (by decide) hev
  -- Step 2: `$chk_is_closed(typeE)` == 1 -> `(A.denoteExpr typeE).isClosed`
  obtain ⟨_, _, hev⟩ := step_localGet hev; rw [hl4] at hev
  obtain ⟨fcClT, _, _, _, resClT, _, ccClT, _, _, hpClT, hccClT, hcClT, htClT, hev⟩ :=
    step_call henv226 decode_chk_is_closed hev
  simp only [popArgs] at hpClT; cases hpClT
  simp only [List.nil_append] at hcClT
  obtain ⟨clT, rfl⟩ := takeResults_one_eq_some htClT
  obtain ⟨_, _, hev⟩ := step_i32Eqz hev
  have hclTNe0 : clT ≠ 0 := by
    intro h0; subst h0
    obtain ⟨_, _, _, _, _, _, hth, hrest⟩ := step_ifElse_true (by decide) hev
    obtain ⟨_, _, hth⟩ := step_i32Const hth
    obtain ⟨rfl, rfl⟩ := step_ret hth
    rcases hrest with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
    · cases h1
    · cases h1
    · cases h1
    · have h01 : (0 : UInt32) = 1 := (by simpa [takeResults] using hstk); cases h01
  have htypeClosed : (A.denoteExpr typeE).isClosed ∧ resClT.globals = g ∧ resClT.mem = m := by
    rw [byteEvalInstrs_f1Helper_to_vertical hext (by rfl)] at hcClT
    exact eval_chk_is_closed_ne0 A htV hclTNe0 hcClT htClT
  rw [htypeClosed.2.1, htypeClosed.2.2] at hev; dsimp only at hev
  have hclTF : (boolToU32 (clT == 0) != 0) = false := by rw [beq_false_of_ne hclTNe0]; decide
  obtain ⟨_, _, hev⟩ := step_ifElse_false_empty hclTF hev
  -- Step 3: if `kind ≠ 1`, `$chk_is_closed(valE)` == 1 -> `(A.denoteExpr valE).isClosed`
  obtain ⟨_, _, hev⟩ := step_localGet hev; rw [hl0] at hev
  obtain ⟨_, _, hev⟩ := step_i32Const hev
  obtain ⟨_, _, hev⟩ := step_i32Ne hev
  have hstep3 : (kind ≠ 1 → (A.denoteExpr valE).isClosed) ∧
      ∃ f3, byteEvalInstrs envM f3
        [.localGet 2, .localGet 3, .call 218, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
         .localGet 4, .localGet 2, .localGet 3, .call 220, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
         .localGet 0, .i32Const 1, .i32Eq,
         .ifElse .empty
           [.localGet 4, .call 244, .localSet 8,
            .localGet 8, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
            .localGet 8, .call 226, .i32Const 0, .i32LtS, .ifElse .empty [.i32Const 0, .ret] []]
           [.localGet 5, .localGet 2, .localGet 3, .call 220, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
            .localGet 5, .localGet 4, .localGet 7, .call 247, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] []],
         .call 216, .localSet 9,
         .localGet 9, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
         .localGet 9, .call 213, .localSet 10,
         .localGet 10, .localGet 0, .i32Store 2 0,
         .localGet 10, .localGet 1, .i32Store 2 4,
         .localGet 10, .localGet 2, .i32Store 2 8,
         .localGet 10, .localGet 3, .i32Store 2 12,
         .localGet 10, .localGet 4, .i32Store 2 16,
         .localGet 10, .localGet 5, .i32Store 2 20,
         .localGet 10, .localGet 6, .i32Store 2 24,
         .localGet 9, .call 224, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
         .i32Const 60, .i32Load 2 0,
         .ifElse .empty [.i32Const 60, .i32Const 0, .i32Store 2 0, .call 11] [],
         .i32Const 1]
        { locals := initLocals [kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp],
          globals := g, mem := m, stack := [] } = .ok c st' := by
    by_cases hk1 : kind = 1
    · subst hk1
      obtain ⟨f3, _, hev⟩ := step_ifElse_false_empty (by decide) hev
      exact ⟨fun hne => absurd rfl hne, f3, hev⟩
    · have hneT : (boolToU32 (kind != 1) != 0) = true := by rw [bne_iff_ne.mpr hk1]; decide
      obtain ⟨_, _, _, _, _, _, hth, hrest⟩ := step_ifElse_true hneT hev
      obtain ⟨_, _, hth⟩ := step_localGet hth; rw [hl5] at hth
      obtain ⟨fcClV, _, _, _, resClV, _, ccClV, _, _, hpClV, hccClV, hcClV, htClV, hth⟩ :=
        step_call henv226 decode_chk_is_closed hth
      simp only [popArgs] at hpClV; cases hpClV
      simp only [List.nil_append] at hcClV
      obtain ⟨clV, rfl⟩ := takeResults_one_eq_some htClV
      obtain ⟨_, _, hth⟩ := step_i32Eqz hth
      have hclVNe0 : clV ≠ 0 := by
        intro h0; subst h0
        obtain ⟨_, _, _, _, _, _, hthZ, hrestZ⟩ := step_ifElse_true (by decide) hth
        obtain ⟨_, _, hthZ⟩ := step_i32Const hthZ
        obtain ⟨rfl, rfl⟩ := step_ret hthZ
        rcases hrestZ with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
        · cases h1
        · cases h1
        · cases h1
        · rcases hrest with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
          · cases h1
          · cases h1
          · cases h1
          · have h01 : (0 : UInt32) = 1 := (by simpa [takeResults] using hstk); cases h01
      have hvalClosed : (A.denoteExpr valE).isClosed ∧ resClV.globals = g ∧ resClV.mem = m := by
        rw [byteEvalInstrs_f1Helper_to_vertical hext (by rfl)] at hcClV
        exact eval_chk_is_closed_ne0 A (hvInfo hk1).1 hclVNe0 hcClV htClV
      rw [hvalClosed.2.1, hvalClosed.2.2] at hth; dsimp only at hth
      have hclVF : (boolToU32 (clV == 0) != 0) = false := by rw [beq_false_of_ne hclVNe0]; decide
      obtain ⟨_, _, hth⟩ := step_ifElse_false_empty hclVF hth
      obtain ⟨hcb, rfl⟩ := step_nil hth
      rcases hrest with ⟨_, hev⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨h1, _⟩
      · exact ⟨fun _ => hvalClosed.1, _, hev⟩
      · cases hcb.symm.trans h1
      · cases hcb.symm.trans h1
      · cases hcb.symm.trans h1
  obtain ⟨hvalClosedFn, f3, hev⟩ := hstep3
  -- Step 4: `$chk_lparams_unique(lpsOff, lpsLen)` == 1 -> `lps.Nodup`
  obtain ⟨_, _, hev⟩ := step_localGet hev; rw [hl2] at hev
  obtain ⟨_, _, hev⟩ := step_localGet hev; rw [hl3] at hev
  obtain ⟨fcU, _, argsU, _, resU, _, ccU, _, _, hpU, hccU, hcU, htU, hev⟩ :=
    step_call henv227 decode_chk_lparams_unique hev
  simp only [popArgs] at hpU
  obtain ⟨hargsU, hcsU⟩ := Prod.mk.inj (Option.some.inj hpU)
  rw [← hargsU] at hcU; rw [← hcsU] at hev
  simp only [List.nil_append, List.cons_append] at hcU
  obtain ⟨uRes, rfl⟩ := takeResults_one_eq_some htU
  obtain ⟨_, _, hev⟩ := step_i32Eqz hev
  have huNe0 : uRes ≠ 0 := by
    intro h0; subst h0
    obtain ⟨_, _, _, _, _, _, hth, hrest⟩ := step_ifElse_true (by decide) hev
    obtain ⟨_, _, hth⟩ := step_i32Const hth
    obtain ⟨rfl, rfl⟩ := step_ret hth
    rcases hrest with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
    · cases h1
    · cases h1
    · cases h1
    · have h01 : (0 : UInt32) = 1 := (by simpa [takeResults] using hstk); cases h01
  have hu1 : uRes = 1 ∧ resU.stack = [1] := by
    rw [byteEvalInstrs_f1Helper_to_vertical hext (by rfl)] at hcU
    unfold chkLparamsUniqueInstrs at hcU
    obtain ⟨_, _, hcU⟩ := step_i32Const hcU
    obtain ⟨_, _, hcU⟩ := step_localSet hcU
    obtain ⟨_, _, _, _, _, _, hbb, hcb⟩ := step_block hcU
    obtain ⟨_, _, _, _, _, _, hlp, hcl⟩ := step_loop_head hbb
    rcases eval_chk_lparams_unique_outer lpsOff lpsLen _ 0 _ _ _ rfl rfl rfl (Nat.zero_le _) hlp with
      ⟨rfl, hst0⟩ | ⟨hcl0, _, _, hstkl, _⟩
    · rcases hcl with ⟨h0, _⟩ | ⟨_, rfl, rfl⟩
      · cases h0
      · rcases hcb with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h0, _⟩ | ⟨_, rfl, rfl⟩
        · cases h0
        · cases h0
        · cases h0
        · rw [hst0] at htU; simp only [takeResults] at htU
          have h0 := (List.cons.inj (Option.some.inj htU)).1
          exact absurd h0.symm huNe0
    · rcases hcl with ⟨h0, _⟩ | ⟨_, rfl, rfl⟩
      · cases hcl0.symm.trans h0
      · rcases hcb with ⟨h0, _⟩ | ⟨_, htail⟩ | ⟨_, h0, _⟩ | ⟨h0, _⟩
        · cases hcl0.symm.trans h0
        · obtain ⟨_, _, htail⟩ := step_i32Const htail
          obtain ⟨_, rfl⟩ := step_nil htail
          simp only [takeResults] at htU
          exact ⟨(List.cons.inj (Option.some.inj htU)).1.symm, by simp [hstkl]⟩
        · cases hcl0.symm.trans h0
        · cases hcl0.symm.trans h0
  obtain ⟨rfl, hstkU⟩ := hu1
  have hlpsNodup : lps.Nodup ∧ resU.globals = g ∧ resU.mem = m := by
    rw [byteEvalInstrs_f1Helper_to_vertical hext (by rfl)] at hcU
    have hExecU : byteExecRaw verticalEnv fcU rawBody_chk_lparams_unique [lpsOff, lpsLen] g m =
        some ([1], resU.globals, resU.mem) := by
      unfold byteExecRaw; rw [decode_chk_lparams_unique]; dsimp only
      rw [hcU]; rcases hccU with rfl | rfl <;> simp [hstkU]
    exact chk_lparams_unique_sound hExecU
  rw [hlpsNodup.2.1, hlpsNodup.2.2] at hev; dsimp only at hev
  obtain ⟨_, _, hev⟩ := step_ifElse_false_empty (by decide) hev
  -- Step 5: `$chk_expr_lparams_ok(typeE, lpsOff, lpsLen)` == 1 -> `(A.denoteExpr typeE).lparamsOk lps`
  obtain ⟨_, _, hev⟩ := step_localGet hev; rw [hl4] at hev
  obtain ⟨_, _, hev⟩ := step_localGet hev; rw [hl2] at hev
  obtain ⟨_, _, hev⟩ := step_localGet hev; rw [hl3] at hev
  obtain ⟨restLpT, hdecLpT⟩ := decode_chk_expr_lparams_ok_prefix
  obtain ⟨fcLpT, _, argsLpT, _, resLpT, _, ccLpT, _, _, hpLpT, hccLpT, hcLpT, htLpT, hev⟩ :=
    step_call henv229 hdecLpT hev
  simp only [popArgs] at hpLpT
  obtain ⟨hargsLpT, hcsLpT⟩ := Prod.mk.inj (Option.some.inj hpLpT)
  rw [← hargsLpT] at hcLpT; rw [← hcsLpT] at hev
  simp only [List.nil_append, List.cons_append] at hcLpT
  obtain ⟨lpTRes, rfl⟩ := takeResults_one_eq_some htLpT
  obtain ⟨_, _, hev⟩ := step_i32Eqz hev
  have hlpTNe0 : lpTRes ≠ 0 := by
    intro h0; subst h0
    obtain ⟨_, _, _, _, _, _, hth, hrest⟩ := step_ifElse_true (by decide) hev
    obtain ⟨_, _, hth⟩ := step_i32Const hth
    obtain ⟨rfl, rfl⟩ := step_ret hth
    rcases hrest with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
    · cases h1
    · cases h1
    · cases h1
    · have h01 : (0 : UInt32) = 1 := (by simpa [takeResults] using hstk); cases h01
  -- Since `htNoLp : exprHasLpBit m typeE = false`, `chk_expr_lparams_ok` immediately returns `[1]`!
  have hlpT1 : lpTRes = 1 ∧ resLpT.globals = g ∧ resLpT.mem = m := by
    have hok229 : instrsCallsOnly isF1HelperFn
        ([.localGet 0, .i32Eqz, .ifElse .empty [.i32Const 1, .ret] [],
          .localGet 0, .call 49, .i32Eqz, .ifElse .empty [.i32Const 1, .ret] []] ++ restLpT) = true := by
      have hv229 : verticalEnv 220 = some { numParams := 3, numResults := 1, rawBytes := rawBody_chk_expr_lparams_ok } := rfl
      exact f1HelperFn_closed 220 _ _ (by rfl) hv229 hdecLpT
    simp only [List.cons_append, List.nil_append] at hok229
    rw [byteEvalInstrs_f1Helper_to_vertical hext hok229] at hcLpT
    have hl0t : initLocals [typeE, lpsOff, lpsLen] 0 = typeE := rfl
    obtain ⟨_, _, hcLpT⟩ := step_localGet hcLpT; rw [hl0t] at hcLpT
    obtain ⟨_, _, hcLpT⟩ := step_i32Eqz hcLpT
    have htNe0F : (boolToU32 (typeE == 0) != 0) = false := by rw [beq_false_of_ne (A.expr_valid_ne0 typeE htV)]; decide
    obtain ⟨_, _, hcLpT⟩ := step_ifElse_false_empty htNe0F hcLpT
    obtain ⟨_, _, hcLpT⟩ := step_localGet hcLpT; rw [hl0t] at hcLpT
    obtain ⟨_, _, _, _, _, _, _, _, _, hp49, _, hc49, ht49, hcLpT⟩ :=
      step_call (by rfl : verticalEnv 49 = some _) decode_expr_get_has_lp hcLpT
    simp only [popArgs] at hp49; cases hp49
    simp only [List.nil_append] at hc49
    obtain ⟨_, hs49, hg49, hm49⟩ := eval_expr_get_has_lp hc49
    have hbit0 : (((m.read8 ((0x62000000 : UInt32) + (typeE >>> 3))).toUInt32 >>> (typeE &&& 7)) &&& 1) = 0 := by
      unfold exprHasLpBit at htNoLp
      simpa [bne_eq_false_iff_eq] using htNoLp
    rw [hs49, hbit0] at ht49; simp only [takeResults] at ht49; cases ht49
    rw [hg49, hm49] at hcLpT; dsimp only at hcLpT
    obtain ⟨_, _, hcLpT⟩ := step_i32Eqz hcLpT
    obtain ⟨_, _, _, _, _, _, hthL, hrestL⟩ := step_ifElse_true (by decide) hcLpT
    obtain ⟨_, _, hthL⟩ := step_i32Const hthL
    obtain ⟨rfl, rfl⟩ := step_ret hthL
    rcases hrestL with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
    · cases h1
    · cases h1
    · cases h1
    · simp only [takeResults] at htLpT
      exact ⟨(List.cons.inj (Option.some.inj htLpT)).1.symm, rfl, rfl⟩
  obtain ⟨rfl, hglpT, hmlpT⟩ := hlpT1
  have htypeLpOk : (A.denoteExpr typeE).lparamsOk lps :=
    VExpr.lparamsOk_of_no_lp lps (A.denoteExpr typeE) (by rw [← A.expr_lp_sound typeE htV]; exact htNoLp)
  rw [hglpT, hmlpT] at hev; dsimp only at hev
  obtain ⟨_, _, hev⟩ := step_ifElse_false_empty (by decide) hev
  -- Step 6: Branch on `kind == 1` (Axiom) vs `kind ≠ 1` (Def / Thm)
  obtain ⟨_, _, hev⟩ := step_localGet hev; rw [hl0] at hev
  obtain ⟨_, _, hev⟩ := step_i32Const hev
  obtain ⟨_, _, hev⟩ := step_i32Eq hev
  have hstep6 : ∃ (f6 : Nat) (loc6 : Nat → UInt32) (m6 : ByteMem) (A6 : ArenaValid m6 g env []),
      (∀ i < 8, loc6 i = initLocals [kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp] i) ∧
      A6.exprValid = A.exprValid ∧ A6.denoteExpr = A.denoteExpr ∧
      A6.lvlValid = A.lvlValid ∧ A6.denoteLevel = A.denoteLevel ∧
      memAgreeOn m m6 0x2C 0x35000000 ∧
      Spec.ValidDecl env d ∧
      byteEvalInstrs envM f6
        [.call 216, .localSet 9,
         .localGet 9, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
         .localGet 9, .call 213, .localSet 10,
         .localGet 10, .localGet 0, .i32Store 2 0,
         .localGet 10, .localGet 1, .i32Store 2 4,
         .localGet 10, .localGet 2, .i32Store 2 8,
         .localGet 10, .localGet 3, .i32Store 2 12,
         .localGet 10, .localGet 4, .i32Store 2 16,
         .localGet 10, .localGet 5, .i32Store 2 20,
         .localGet 10, .localGet 6, .i32Store 2 24,
         .localGet 9, .call 224, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
         .i32Const 60, .i32Load 2 0,
         .ifElse .empty [.i32Const 60, .i32Const 0, .i32Store 2 0, .call 11] [],
         .i32Const 1]
        { locals := loc6, globals := g, mem := m6, stack := [] } = .ok c st' := by
    by_cases hk1 : kind = 1
    · -- Axiom branch (`kind == 1`): `$infer_type(typeE)` + `$ensure_sort(ty0)`
      have hcondT : (boolToU32 (kind == 1) != 0) = true := by rw [hk1]; decide
      obtain ⟨_, _, _, _, _, _, hth, hrest⟩ := step_ifElse_true hcondT hev
      obtain ⟨_, _, hth⟩ := step_localGet hth; rw [hl4] at hth
      obtain ⟨appB, lamB, piB, letB, litNatB, litStrB, projB, hdecInf⟩ := decode_infer_type
      obtain ⟨_, _, _, _, resI, _, _, _, _, hpI, _, hcI, htI, hth⟩ := step_call henv253 hdecInf hth
      simp only [popArgs] at hpI; cases hpI
      simp only [List.nil_append] at hcI
      obtain ⟨ty0, rfl⟩ := takeResults_one_eq_some htI
      obtain ⟨_, _, hth⟩ := step_localSet hth
      obtain ⟨_, _, hth⟩ := step_localGet hth
      simp only [setAt, beq_self_eq_true, ↓reduceIte] at hth
      obtain ⟨_, _, hth⟩ := step_i32Eqz hth
      by_cases hty0 : ty0 = 0
      · subst hty0
        obtain ⟨_, _, _, _, _, _, hthZ, hrestZ⟩ := step_ifElse_true (by decide) hth
        obtain ⟨_, _, hthZ⟩ := step_i32Const hthZ
        obtain ⟨rfl, rfl⟩ := step_ret hthZ
        rcases hrestZ with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
        · cases h1
        · cases h1
        · cases h1
        · rcases hrest with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
          · cases h1
          · cases h1
          · cases h1
          · have h01 : (0 : UInt32) = 1 := (by simpa [takeResults] using hstk); cases h01
      · obtain ⟨hgI, hmagI, _, ⟨AI, hAIeV, hAIeD, hAIlV, hAIlD⟩, htyV, hTyp⟩ :=
          eval_infer_type_f1_ext hext hdecInf A htV htF1 htTag hcI htI hty0
        have hty0F : (boolToU32 (ty0 == 0) != 0) = false := by rw [beq_false_of_ne hty0]; decide
        obtain ⟨_, _, hth⟩ := step_ifElse_false_empty hty0F hth
        obtain ⟨_, _, hth⟩ := step_localGet hth
        simp only [setAt, beq_self_eq_true, ↓reduceIte] at hth
        obtain ⟨_, _, _, _, resS, _, _, _, _, hpS, _, hcS, htS, hth⟩ :=
          step_call henv235 decode_ensure_sort hth
        simp only [popArgs] at hpS; cases hpS
        simp only [List.nil_append] at hcS
        obtain ⟨lvl, rfl⟩ := takeResults_one_eq_some htS
        obtain ⟨_, _, hth⟩ := step_i32Const hth
        obtain ⟨_, _, hth⟩ := step_i32LtS hth
        by_cases hneg : toInt32 lvl < 0
        · have hltT : (boolToU32 (decide (toInt32 lvl < toInt32 0)) != 0) = true := by
            have : toInt32 0 = 0 := rfl
            rw [this]; simp [hneg, boolToU32]
          obtain ⟨_, _, _, _, _, _, hthZ, hrestZ⟩ := step_ifElse_true hltT hth
          obtain ⟨_, _, hthZ⟩ := step_i32Const hthZ
          obtain ⟨rfl, rfl⟩ := step_ret hthZ
          rcases hrestZ with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
          · cases h1
          · cases h1
          · cases h1
          · rcases hrest with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
            · cases h1
            · cases h1
            · cases h1
            · have h01 : (0 : UInt32) = 1 := (by simpa [takeResults] using hstk); cases h01
        · have hltF : (boolToU32 (decide (toInt32 lvl < toInt32 0)) != 0) = false := by
            have : toInt32 0 = 0 := rfl
            rw [this]; simp [hneg, boolToU32]
          obtain ⟨_, _, hth⟩ := step_ifElse_false_empty hltF hth
          obtain ⟨hcb, rfl⟩ := step_nil hth
          have htyV' : AI.exprValid ty0 := by rw [hAIeV]; exact htyV
          have htyFast : WhnfFastPath (AI.denoteExpr ty0) := by rw [hAIeD]; exact htTyWhnf ty0 hTyp htyV
          rw [hgI] at hcS
          obtain ⟨hgS, hmagS, _, ⟨AS, hASeV, hASeD, hASlV, hASlD⟩, hlvlV, hDefEq⟩ :=
            ensure_sort_f2_sound hext hwhnf AI htyV' htyFast hcS htS hneg
          rw [hAIeD, hAIlD] at hDefEq
          have hTySort : Spec.HasType env [] (A.denoteExpr typeE) (.sort (A.denoteLevel lvl)) :=
            Spec.HasType.conv hTyp hDefEq (Spec.HasType.sort (A.denoteLevel lvl))
          have hValid : Spec.ValidDecl env d := by
            dsimp only [d, mkDeclOfKind]
            rw [hk1]; simp only [beq_self_eq_true, ↓reduceIte, Spec.ValidDecl]
            exact ⟨hfreshName, hlpsNodup.1, htypeClosed.1, htypeLpOk, A.denoteLevel lvl, hTySort⟩
          rcases hrest with ⟨_, hev6⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨h1, _⟩
          · have hAS' : ∃ A6 : ArenaValid resS.mem g env [],
                A6.exprValid = A.exprValid ∧ A6.denoteExpr = A.denoteExpr ∧
                A6.lvlValid = A.lvlValid ∧ A6.denoteLevel = A.denoteLevel := by
              cases hgS
              exact ⟨AS, hASeV.trans hAIeV, hASeD.trans hAIeD, hASlV.trans hAIlV, hASlD.trans hAIlD⟩
            obtain ⟨A6, hA6eV, hA6eD, hA6lV, hA6lD⟩ := hAS'
            rw [hgS] at hev6
            refine ⟨_, _, resS.mem, A6, ?_, hA6eV, hA6eD, hA6lV, hA6lD, memAgreeOn_trans hmagI hmagS, hValid, hev6⟩
            intro i hi; simp [setAt, beq_false_of_ne (by omega : i ≠ 8)]
          · cases hcb.symm.trans h1
          · cases hcb.symm.trans h1
          · cases hcb.symm.trans h1
    · -- Def / Thm branch (`kind ≠ 1`): `$chk_expr_lparams_ok(valE, ...)` + `$chk_verify_decl_pair(valE, typeE, reqProp)`
      obtain ⟨hvV, hvF1, hvTag, hvNoLp, hvalInferEq⟩ := hvInfo hk1
      have hcondF : (boolToU32 (kind == 1) != 0) = false := by rw [beq_false_of_ne hk1]; decide
      obtain ⟨_, _, _, _, _, _, hel, hrest⟩ := step_ifElse hev
      rw [hcondF] at hel; simp only [Bool.false_eq_true, ↓reduceIte] at hel
      obtain ⟨_, _, hel⟩ := step_localGet hel; rw [hl5] at hel
      obtain ⟨_, _, hel⟩ := step_localGet hel; rw [hl2] at hel
      obtain ⟨_, _, hel⟩ := step_localGet hel; rw [hl3] at hel
      obtain ⟨restLpV, hdecLpV⟩ := decode_chk_expr_lparams_ok_prefix
      obtain ⟨_, _, argsLpV, _, resLpV, _, _, _, _, hpLpV, _, hcLpV, htLpV, hel⟩ :=
        step_call henv229 hdecLpV hel
      simp only [popArgs] at hpLpV
      obtain ⟨hargsLpV, hcsLpV⟩ := Prod.mk.inj (Option.some.inj hpLpV)
      rw [← hargsLpV] at hcLpV; rw [← hcsLpV] at hel
      simp only [List.nil_append, List.cons_append] at hcLpV
      obtain ⟨lpVRes, rfl⟩ := takeResults_one_eq_some htLpV
      obtain ⟨_, _, hel⟩ := step_i32Eqz hel
      have hlpV1 : lpVRes = 1 ∧ resLpV.globals = g ∧ resLpV.mem = m := by
        have hok229 : instrsCallsOnly isF1HelperFn
            ([.localGet 0, .i32Eqz, .ifElse .empty [.i32Const 1, .ret] [],
              .localGet 0, .call 49, .i32Eqz, .ifElse .empty [.i32Const 1, .ret] []] ++ restLpV) = true := by
          have hv229 : verticalEnv 220 = some { numParams := 3, numResults := 1, rawBytes := rawBody_chk_expr_lparams_ok } := rfl
          exact f1HelperFn_closed 220 _ _ (by rfl) hv229 hdecLpV
        simp only [List.cons_append, List.nil_append] at hok229
        rw [byteEvalInstrs_f1Helper_to_vertical hext hok229] at hcLpV
        have hl0v : initLocals [valE, lpsOff, lpsLen] 0 = valE := rfl
        obtain ⟨_, _, hcLpV⟩ := step_localGet hcLpV; rw [hl0v] at hcLpV
        obtain ⟨_, _, hcLpV⟩ := step_i32Eqz hcLpV
        have hvNe0F : (boolToU32 (valE == 0) != 0) = false := by rw [beq_false_of_ne (A.expr_valid_ne0 valE hvV)]; decide
        obtain ⟨_, _, hcLpV⟩ := step_ifElse_false_empty hvNe0F hcLpV
        obtain ⟨_, _, hcLpV⟩ := step_localGet hcLpV; rw [hl0v] at hcLpV
        obtain ⟨_, _, _, _, _, _, _, _, _, hp49, _, hc49, ht49, hcLpV⟩ :=
          step_call (by rfl : verticalEnv 49 = some _) decode_expr_get_has_lp hcLpV
        simp only [popArgs] at hp49; cases hp49
        simp only [List.nil_append] at hc49
        obtain ⟨_, hs49, hg49, hm49⟩ := eval_expr_get_has_lp hc49
        have hbit0 : (((m.read8 ((0x62000000 : UInt32) + (valE >>> 3))).toUInt32 >>> (valE &&& 7)) &&& 1) = 0 := by
          unfold exprHasLpBit at hvNoLp
          simpa [bne_eq_false_iff_eq] using hvNoLp
        rw [hs49, hbit0] at ht49; simp only [takeResults] at ht49; cases ht49
        rw [hg49, hm49] at hcLpV; dsimp only at hcLpV
        obtain ⟨_, _, hcLpV⟩ := step_i32Eqz hcLpV
        obtain ⟨_, _, _, _, _, _, hthL, hrestL⟩ := step_ifElse_true (by decide) hcLpV
        obtain ⟨_, _, hthL⟩ := step_i32Const hthL
        obtain ⟨rfl, rfl⟩ := step_ret hthL
        rcases hrestL with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
        · cases h1
        · cases h1
        · cases h1
        · simp only [takeResults] at htLpV
          exact ⟨(List.cons.inj (Option.some.inj htLpV)).1.symm, rfl, rfl⟩
      obtain ⟨rfl, hglpV, hmlpV⟩ := hlpV1
      have hvalLpOk : (A.denoteExpr valE).lparamsOk lps :=
        VExpr.lparamsOk_of_no_lp lps (A.denoteExpr valE) (by rw [← A.expr_lp_sound valE hvV]; exact hvNoLp)
      rw [hglpV, hmlpV] at hel; dsimp only at hel
      obtain ⟨_, _, hel⟩ := step_ifElse_false_empty (by decide) hel
      -- Call `$chk_verify_decl_pair(valE, typeE, reqProp)` (256)
      obtain ⟨_, _, hel⟩ := step_localGet hel; rw [hl5] at hel
      obtain ⟨_, _, hel⟩ := step_localGet hel; rw [hl4] at hel
      obtain ⟨_, _, hel⟩ := step_localGet hel; rw [hl7] at hel
      obtain ⟨restP, hdecP⟩ := decode_chk_verify_decl_pair_prefix
      obtain ⟨_, _, argsP, _, resP, _, _, _, _, hpP, _, hcP, htP, hel⟩ :=
        step_call henv256 hdecP hel
      simp only [popArgs] at hpP
      obtain ⟨hargsP, hcsP⟩ := Prod.mk.inj (Option.some.inj hpP)
      rw [← hargsP] at hcP; rw [← hcsP] at hel
      simp only [List.nil_append, List.cons_append] at hcP
      obtain ⟨pRes, rfl⟩ := takeResults_one_eq_some htP
      obtain ⟨_, _, hel⟩ := step_i32Eqz hel
      by_cases hp0 : pRes = 0
      · subst hp0
        obtain ⟨_, _, _, _, _, _, hthZ, hrestZ⟩ := step_ifElse_true (by decide) hel
        obtain ⟨_, _, hthZ⟩ := step_i32Const hthZ
        obtain ⟨rfl, rfl⟩ := step_ret hthZ
        rcases hrestZ with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
        · cases h1
        · cases h1
        · cases h1
        · rcases hrest with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
          · cases h1
          · cases h1
          · cases h1
          · have h01 : (0 : UInt32) = 1 := (by simpa [takeResults] using hstk); cases h01
      · have hpF : (boolToU32 (pRes == 0) != 0) = false := by rw [beq_false_of_ne hp0]; decide
        obtain ⟨_, _, hel⟩ := step_ifElse_false_empty hpF hel
        obtain ⟨hcb, rfl⟩ := step_nil hel
        obtain ⟨hgP, hmagP, ⟨AP, hAPeV, hAPeD, hAPlV, hAPlD⟩, hTySort, hPropSort, hValTyp⟩ :=
          chk_verify_decl_pair_f2_sound hext hwhnf hdecP A hvV hvF1 hvTag htV htF1 htTag htTyWhnf hvalInferEq hcP hp0 htP
        have hValid : Spec.ValidDecl env d := by
          rcases hkind with rfl | rfl | ⟨rfl, rfl⟩
          · exact absurd rfl hk1
          · dsimp only [d, mkDeclOfKind]; simp only [Spec.ValidDecl]
            exact ⟨hfreshName, hlpsNodup.1, htypeClosed.1, hvalClosedFn hk1, htypeLpOk, hvalLpOk, hTySort, hValTyp⟩
          · dsimp only [d, mkDeclOfKind]; simp only [Spec.ValidDecl]
            exact ⟨hfreshName, hlpsNodup.1, htypeClosed.1, hvalClosedFn hk1, htypeLpOk, hvalLpOk, hPropSort rfl, hValTyp⟩
        rcases hrest with ⟨_, hev6⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨h1, _⟩
        · have hAP' : ∃ A6 : ArenaValid resP.mem g env [],
              A6.exprValid = A.exprValid ∧ A6.denoteExpr = A.denoteExpr ∧
              A6.lvlValid = A.lvlValid ∧ A6.denoteLevel = A.denoteLevel := by
            cases hgP; exact ⟨AP, hAPeV, hAPeD, hAPlV, hAPlD⟩
          obtain ⟨A6, hA6eV, hA6eD, hA6lV, hA6lD⟩ := hAP'
          rw [hgP] at hev6
          exact ⟨_, _, resP.mem, A6, fun _ _ => rfl, hA6eV, hA6eD, hA6lV, hA6lD, hmagP, hValid, hev6⟩
        · cases hcb.symm.trans h1
        · cases hcb.symm.trans h1
        · cases hcb.symm.trans h1
  obtain ⟨f6, loc6, m6, A6, hloc6, hA6eV, hA6eD, hA6lV, hA6lD, hmag6, hValid, hev⟩ := hstep6
  -- Step 7: Call `$chk_decl_alloc()` (225) via `DeclAllocContract`
  obtain ⟨spec225, body225, hsp225, hdec225⟩ := call_inv_spec_body hev
  obtain ⟨hnp0, hnr1⟩ := halloc.1 spec225 hsp225
  obtain ⟨fc225, _, args225, _, resA, retA, cc225, _, _, hp225, _, hc225, ht225, hev⟩ :=
    step_call hsp225 hdec225 hev
  rw [hnp0] at hp225; simp only [popArgs] at hp225; cases hp225
  rw [hnr1] at ht225
  obtain ⟨did, rfl⟩ := takeResults_one_eq_some ht225
  obtain ⟨_, _, hev⟩ := step_localSet hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  simp only [setAt, beq_self_eq_true, ↓reduceIte] at hev
  obtain ⟨_, _, hev⟩ := step_i32Eqz hev
  by_cases hdid0 : did = 0
  · subst hdid0
    obtain ⟨_, _, _, _, _, _, hthZ, hrestZ⟩ := step_ifElse_true (by decide) hev
    obtain ⟨_, _, hthZ⟩ := step_i32Const hthZ
    obtain ⟨rfl, rfl⟩ := step_ret hthZ
    rcases hrestZ with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
    · cases h1
    · cases h1
    · cases h1
    · have h01 : (0 : UInt32) = 1 := (by simpa [takeResults] using hstk); cases h01
  · have ht225' : takeResults spec225.numResults resA.stack = some [did] := by rw [hnr1]; exact ht225
    obtain ⟨hdidEq, hdidLt, hgA, hmASize, hmAAgree⟩ :=
      halloc.2 fc225 m6 g spec225 body225 cc225 resA did hsp225 hdec225 A6.mem_size hgInit hc225 ht225' hdid0
    have hdidF : (boolToU32 (did == 0) != 0) = false := by rw [beq_false_of_ne hdid0]; decide
    obtain ⟨_, _, hev⟩ := step_ifElse_false_empty hdidF hev
    -- Step 8: `addr := $chk_decl_addr(did)` (222) and 7 `i32.store`s at `addr + 0..24`!
    obtain ⟨_, _, hev⟩ := step_localGet hev
    simp only [setAt, beq_self_eq_true, ↓reduceIte] at hev
    obtain ⟨_, _, _, _, _, _, _, _, _, hp222, _, hc222, ht222, hev⟩ :=
      step_call henv222 decode_chk_decl_addr hev
    simp only [popArgs] at hp222; cases hp222
    simp only [List.nil_append] at hc222
    obtain ⟨_, hs222, hg222, hm222⟩ := eval_chk_decl_addr_any hc222
    rw [hs222] at ht222; simp only [takeResults] at ht222; cases ht222
    rw [hg222, hm222] at hev; dsimp only at hev
    obtain ⟨_, _, hev⟩ := step_localSet hev
    have hloc10 : ∀ i < 8, (setAt (setAt loc6 9 did) 10 (declAddr did)) i =
        initLocals [kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp] i := by
      intro i hi; simp [setAt, beq_false_of_ne (by omega : i ≠ 10), beq_false_of_ne (by omega : i ≠ 9), hloc6 i hi]
    have hda := declAddr_toNat did hdidLt
    have h0n : (0 : UInt32).toNat = 0 := rfl
    have h4n : (4 : UInt32).toNat = 4 := rfl
    have h8n : (8 : UInt32).toNat = 8 := rfl
    have h12n : (12 : UInt32).toNat = 12 := rfl
    have h16n : (16 : UInt32).toNat = 16 := rfl
    have h20n : (20 : UInt32).toNat = 20 := rfl
    have h24n : (24 : UInt32).toNat = 24 := rfl
    -- Store 0: `addr + 0 := kind`
    obtain ⟨_, _, hev⟩ := step_localGet hev; simp only [setAt, beq_self_eq_true, ↓reduceIte] at hev
    obtain ⟨_, _, hev⟩ := step_localGet hev; rw [hloc10 0 (by decide), hl0] at hev
    obtain ⟨_, ea0, mS0, _, hea0, hst0, hev⟩ := step_i32Store hev
    have hea0Eq : ea0 = declAddr did + 0 := effectiveAddr_eq_add hea0 (by unfold declMaxEntries at hdidLt; omega)
    rw [hea0Eq] at hst0
    obtain ⟨hsz0, hag0, _, _⟩ := store32_decl_field_facts hdidLt (by decide) hst0
    -- Store 1: `addr + 4 := name`
    obtain ⟨_, _, hev⟩ := step_localGet hev; simp only [setAt, beq_self_eq_true, ↓reduceIte] at hev
    obtain ⟨_, _, hev⟩ := step_localGet hev; rw [hloc10 1 (by decide), hl1] at hev
    obtain ⟨_, ea1, mS1, _, hea1, hst1, hev⟩ := step_i32Store hev
    have hea1Eq : ea1 = declAddr did + 4 := effectiveAddr_eq_add hea1 (by unfold declMaxEntries at hdidLt; omega)
    rw [hea1Eq] at hst1
    obtain ⟨hsz1, hag1, hr1_4, _⟩ := store32_decl_field_facts hdidLt (by decide) hst1
    -- Store 2: `addr + 8 := lpsOff`
    obtain ⟨_, _, hev⟩ := step_localGet hev; simp only [setAt, beq_self_eq_true, ↓reduceIte] at hev
    obtain ⟨_, _, hev⟩ := step_localGet hev; rw [hloc10 2 (by decide), hl2] at hev
    obtain ⟨_, ea2, mS2, _, hea2, hst2, hev⟩ := step_i32Store hev
    have hea2Eq : ea2 = declAddr did + 8 := effectiveAddr_eq_add hea2 (by unfold declMaxEntries at hdidLt; omega)
    rw [hea2Eq] at hst2
    obtain ⟨hsz2, hag2, hr2_8, hpr2⟩ := store32_decl_field_facts hdidLt (by decide) hst2
    -- Store 3: `addr + 12 := lpsLen`
    obtain ⟨_, _, hev⟩ := step_localGet hev; simp only [setAt, beq_self_eq_true, ↓reduceIte] at hev
    obtain ⟨_, _, hev⟩ := step_localGet hev; rw [hloc10 3 (by decide), hl3] at hev
    obtain ⟨_, ea3, mS3, _, hea3, hst3, hev⟩ := step_i32Store hev
    have hea3Eq : ea3 = declAddr did + 12 := effectiveAddr_eq_add hea3 (by unfold declMaxEntries at hdidLt; omega)
    rw [hea3Eq] at hst3
    obtain ⟨hsz3, hag3, hr3_12, hpr3⟩ := store32_decl_field_facts hdidLt (by decide) hst3
    -- Store 4: `addr + 16 := typeE`
    obtain ⟨_, _, hev⟩ := step_localGet hev; simp only [setAt, beq_self_eq_true, ↓reduceIte] at hev
    obtain ⟨_, _, hev⟩ := step_localGet hev; rw [hloc10 4 (by decide), hl4] at hev
    obtain ⟨_, ea4, mS4, _, hea4, hst4, hev⟩ := step_i32Store hev
    have hea4Eq : ea4 = declAddr did + 16 := effectiveAddr_eq_add hea4 (by unfold declMaxEntries at hdidLt; omega)
    rw [hea4Eq] at hst4
    obtain ⟨hsz4, hag4, hr4_16, hpr4⟩ := store32_decl_field_facts hdidLt (by decide) hst4
    -- Store 5: `addr + 20 := valE`
    obtain ⟨_, _, hev⟩ := step_localGet hev; simp only [setAt, beq_self_eq_true, ↓reduceIte] at hev
    obtain ⟨_, _, hev⟩ := step_localGet hev; rw [hloc10 5 (by decide), hl5] at hev
    obtain ⟨_, ea5, mS5, _, hea5, hst5, hev⟩ := step_i32Store hev
    have hea5Eq : ea5 = declAddr did + 20 := effectiveAddr_eq_add hea5 (by unfold declMaxEntries at hdidLt; omega)
    rw [hea5Eq] at hst5
    obtain ⟨hsz5, hag5, _, hpr5⟩ := store32_decl_field_facts hdidLt (by decide) hst5
    -- Store 6: `addr + 24 := hints`
    obtain ⟨_, _, hev⟩ := step_localGet hev; simp only [setAt, beq_self_eq_true, ↓reduceIte] at hev
    obtain ⟨_, _, hev⟩ := step_localGet hev; rw [hloc10 6 (by decide), hl6] at hev
    obtain ⟨_, ea6, mS6, _, hea6, hst6, hev⟩ := step_i32Store hev
    have hea6Eq : ea6 = declAddr did + 24 := effectiveAddr_eq_add hea6 (by unfold declMaxEntries at hdidLt; omega)
    rw [hea6Eq] at hst6
    obtain ⟨hsz6, hag6, _, hpr6⟩ := store32_decl_field_facts hdidLt (by decide) hst6
    -- Combine the 7 store facts into `mS6`!
    have hm1Size : mS6.sizeBytes = m6.sizeBytes := by omega
    have hm1Agree : ∀ a : UInt32, a.toNat < (declAddr did).toNat ∨ (declAddr did).toNat + 64 ≤ a.toNat →
        mS6.read8 a = m6.read8 a := fun a ha => by
      rw [hag6 a ha, hag5 a ha, hag4 a ha, hag3 a ha, hag2 a ha, hag1 a ha, hag0 a ha, hmAAgree a ha]
    have hdName : mS6.read32 (declAddr did + 4) = d.name := by
      rw [hpr6 4 (by decide) (by decide), hpr5 4 (by decide) (by decide),
          hpr4 4 (by decide) (by decide), hpr3 4 (by decide) (by decide),
          hpr2 4 (by decide) (by decide), hr1_4]
      rcases hkind with rfl | rfl | ⟨rfl, _⟩ <;> rfl
    have hdLpOff : mS6.read32 (declAddr did + 8) = lpsOff := by
      rw [hpr6 8 (by decide) (by decide), hpr5 8 (by decide) (by decide),
          hpr4 8 (by decide) (by decide), hpr3 8 (by decide) (by decide), hr2_8]
    have hdLpLen : mS6.read32 (declAddr did + 12) = lpsLen := by
      rw [hpr6 12 (by decide) (by decide), hpr5 12 (by decide) (by decide),
          hpr4 12 (by decide) (by decide), hr3_12]
    have hdTy : mS6.read32 (declAddr did + 16) = typeE := by
      rw [hpr6 16 (by decide) (by decide), hpr5 16 (by decide) (by decide), hr4_16]
    have hdLpsEq : d.lparams = lps := by rcases hkind with rfl | rfl | ⟨rfl, _⟩ <;> rfl
    have hdTyEq : d.type = A.denoteExpr typeE := by rcases hkind with rfl | rfl | ⟨rfl, _⟩ <;> rfl
    have hdNameEq : d.name = name := by rcases hkind with rfl | rfl | ⟨rfl, _⟩ <;> rfl
    -- Step 9: Call `$env_insert(did)` (233) -> `ArenaValid m2 g2 (d :: env) []`!
    obtain ⟨_, _, hev⟩ := step_localGet hev
    simp only [setAt, beq_iff_eq, show (9 : Nat) ≠ 10 by decide, beq_self_eq_true, ↓reduceIte] at hev
    obtain ⟨fcIns, _, _, _, resIns, _, ccIns, _, _, hpIns, hccIns, hcIns, htIns, hev⟩ :=
      step_call henv233 decode_env_insert hev
    simp only [popArgs] at hpIns; cases hpIns
    simp only [List.nil_append] at hcIns
    obtain ⟨insRes, rfl⟩ := takeResults_one_eq_some htIns
    obtain ⟨_, _, hev⟩ := step_i32Eqz hev
    by_cases hins0 : insRes = 0
    · subst hins0
      obtain ⟨_, _, _, _, _, _, hthZ, hrestZ⟩ := step_ifElse_true (by decide) hev
      obtain ⟨_, _, hthZ⟩ := step_i32Const hthZ
      obtain ⟨rfl, rfl⟩ := step_ret hthZ
      rcases hrestZ with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
      · cases h1
      · cases h1
      · cases h1
      · have h01 : (0 : UInt32) = 1 := (by simpa [takeResults] using hstk); cases h01
    · have hinsF : (boolToU32 (insRes == 0) != 0) = false := by rw [beq_false_of_ne hins0]; decide
      obtain ⟨_, _, hev⟩ := step_ifElse_false_empty hinsF hev
      -- Apply `eval_env_insert_preserves_arena` directly on `A6`!
      have hdidFresh6 : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat → m6.read32 (envHtAddr slot) ≠ did := by
        intro slot hs
        have hlt := Nat.le_trans hs A.env_mask_bound
        have hea := envHtAddr_toNat slot hlt
        have heq := (read32_eq_of_memAgreeOn hmag6 (c := envHtAddr slot) (by omega) (by omega) (by omega)).symm
        rw [heq, hdidEq]; exact hdidFreshSlot slot hs
      have hAuxE6 : ∀ e : UInt32, A6.exprValid e → ∀ n ls, A6.denoteExpr e = .const n ls →
          (m6.read32 (exprAddr e + 12)).toNat = 0 ∨
          (m6.read32 (exprAddr e + 8)).toNat + (m6.read32 (exprAddr e + 12)).toNat * 4 ≤ 0x32800000 := by
        intro e he n ls hde
        rw [hA6eV] at he; rw [hA6eD] at hde
        have hlt := A.expr_valid_lt e he
        have hea := exprAddr_toNat e hlt
        have h8eq : (exprAddr e + 8).toNat = (exprAddr e).toNat + 8 := by
          rw [UInt32.toNat_add, hea, h8n]; unfold exprMaxEntries at hlt; exact Nat.mod_eq_of_lt (by omega)
        have h12eq : (exprAddr e + 12).toNat = (exprAddr e).toNat + 12 := by
          rw [UInt32.toNat_add, hea, h12n]; unfold exprMaxEntries at hlt; exact Nat.mod_eq_of_lt (by omega)
        have hr8 : m6.read32 (exprAddr e + 8) = m.read32 (exprAddr e + 8) :=
          (read32_eq_of_memAgreeOn hmag6 (c := exprAddr e + 8) (by omega) (by unfold exprMaxEntries at hlt; omega) (by unfold exprMaxEntries at hlt; omega)).symm
        have hr12 : m6.read32 (exprAddr e + 12) = m.read32 (exprAddr e + 12) :=
          (read32_eq_of_memAgreeOn hmag6 (c := exprAddr e + 12) (by omega) (by unfold exprMaxEntries at hlt; omega) (by unfold exprMaxEntries at hlt; omega)).symm
        rw [hr8, hr12]; exact hAuxDisjExpr e he n ls hde
      have hAuxD6 : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat →
          let did' := m6.read32 (envHtAddr slot)
          did' ≠ 0 →
            (m6.read32 (declAddr did' + 12)).toNat = 0 ∨
            (m6.read32 (declAddr did' + 8)).toNat + (m6.read32 (declAddr did' + 12)).toNat * 4 ≤ 0x32800000 := by
        intro slot hs
        have hlt := Nat.le_trans hs A.env_mask_bound
        have hea := envHtAddr_toNat slot hlt
        have heq := (read32_eq_of_memAgreeOn hmag6 (c := envHtAddr slot) (by omega) (by omega) (by omega)).symm
        dsimp only; rw [heq]; intro hne
        have hdlt := (A.env_ht_sound slot hs hne).1
        have hda' := declAddr_toNat _ hdlt
        have h8eq : (declAddr (m.read32 (envHtAddr slot)) + 8).toNat = (declAddr (m.read32 (envHtAddr slot))).toNat + 8 := by
          rw [UInt32.toNat_add, hda', h8n]; unfold declMaxEntries at hdlt; exact Nat.mod_eq_of_lt (by omega)
        have h12eq : (declAddr (m.read32 (envHtAddr slot)) + 12).toNat = (declAddr (m.read32 (envHtAddr slot))).toNat + 12 := by
          rw [UInt32.toNat_add, hda', h12n]; unfold declMaxEntries at hdlt; exact Nat.mod_eq_of_lt (by omega)
        have hr8 : m6.read32 (declAddr (m.read32 (envHtAddr slot)) + 8) = m.read32 (declAddr (m.read32 (envHtAddr slot)) + 8) :=
          (read32_eq_of_memAgreeOn hmag6 (c := declAddr _ + 8) (by omega) (by unfold declMaxEntries at hdlt; omega) (by unfold declMaxEntries at hdlt; omega)).symm
        have hr12 : m6.read32 (declAddr (m.read32 (envHtAddr slot)) + 12) = m.read32 (declAddr (m.read32 (envHtAddr slot)) + 12) :=
          (read32_eq_of_memAgreeOn hmag6 (c := declAddr _ + 12) (by omega) (by unfold declMaxEntries at hdlt; omega) (by unfold declMaxEntries at hdlt; omega)).symm
        rw [hr8, hr12]; exact hAuxDisjDecl slot hs hne
      have hdLpList : d.lparams.length = 0 ∨
          (0x2C ≤ (mS6.read32 (declAddr did + 8)).toNat ∧
           (mS6.read32 (declAddr did + 8)).toNat + d.lparams.length * 4 ≤ 0x32800000 ∧
           readU32ListFrom mS6 (mS6.read32 (declAddr did + 8)) 0 d.lparams.length = d.lparams) := by
        rw [hdLpOff, hdLpsEq]
        have hlenEq : lps.length = lpsLen.toNat := readU32ListFrom_length m lpsOff 0 lpsLen.toNat
        rw [hlenEq]
        rcases hlpBuf with h0 | ⟨hlo, hhi⟩
        · exact Or.inl h0
        · refine Or.inr ⟨hlo, hhi, ?_⟩
          have hagBuf : memAgreeOn mS6 m 0x2C 0x32800000 := fun a ha1 ha2 => by
            have h1 := hm1Agree a (Or.inl (by omega))
            have h2 := (hmag6 a ha1 (by omega)).symm
            exact h1.trans h2
          exact readU32ListFrom_eq_of_memAgreeOn hagBuf 0 lpsLen.toNat hlo hhi (by decide)
      obtain ⟨hgIns, hmagIns, A2, hA2lV, hA2lD, hA2eV, hA2eD⟩ :=
        eval_env_insert_preserves_arena
          (hext 4 (by decide) (by decide)) (hext 213 (by decide) (by decide)) (hext 214 (by decide) (by decide))
          A6 hdid0 hdidLt hdidFresh6 (by rw [hdNameEq]; exact hfreshName) (by rw [hdNameEq]; exact hnameLt)
          hm1Size hm1Agree hdName
          (by rw [hdLpLen, hdLpsEq]; exact (readU32ListFrom_length m lpsOff 0 lpsLen.toNat).symm)
          hdLpList hAuxE6 hAuxD6
          (by rw [hdTy, hA6eV]; exact htV)
          (by rw [hdTy, hA6eD, hdTyEq])
          hgA (by rw [hgA, hdidEq]; simp only [setAt, beq_self_eq_true, ↓reduceIte]; exact hgCntGt1)
          (by rw [hgA, hdidEq]; simp only [setAt, beq_self_eq_true, ↓reduceIte]; exact hgCntBound)
          (by rw [hgA, hdidEq]; simp only [setAt, beq_self_eq_true, beq_iff_eq, show (40 : Nat) ≠ 5 by decide, ↓reduceIte]; exact hnoGrow)
          hccIns hins0 hcIns htIns
      -- Step 10: Check `mem[60] == 0` -> returns `[1]`!
      obtain ⟨_, _, hev⟩ := step_i32Const hev
      obtain ⟨_, ea60, _, hea60, hev⟩ := step_i32Load hev
      have hea60Eq : ea60 = 60 := by rw [effectiveAddr_zero] at hea60; exact Option.some.inj hea60.symm
      rw [hea60Eq] at hev
      have h60_0 : resIns.mem.read32 60 = 0 := by
        have h60_6 : m6.read32 60 = m.read32 60 :=
          (read32_eq_of_memAgreeOn hmag6 (c := 60) (by decide) (by decide) (by decide)).symm
        have h60_ins : resIns.mem.read32 60 = m6.read32 60 :=
          (read32_eq_of_memAgreeOn hmagIns (c := 60) (by decide) (by decide) (by decide)).symm
        rw [h60_ins, h60_6, hclean60]
      rw [h60_0] at hev
      obtain ⟨_, _, hev⟩ := step_ifElse_false_empty (by decide) hev
      obtain ⟨_, _, hev⟩ := step_i32Const hev
      obtain ⟨_, rfl⟩ := step_nil hev
      exact ⟨hValid, fun hEnv => Spec.ValidEnv.cons hEnv hValid,
        hgIns.trans (by rw [hgA, hdidEq]),
        A2, hA2lV.trans hA6lV, hA2lD.trans hA6lD, hA2eV.trans hA6eV, hA2eD.trans hA6eD⟩

/--
  **Flagship Theorem F2-3 (`chk_add_decl_f2_sound`)**:
  Executing the **ACTUAL Wasm32 declaration-acceptance kernel entry point `$chk_add_decl` (func 257)**
  (`rawBody_chk_add_decl`) on `(kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp)`
  for `kind ∈ {1 (Axiom), 2 (Def), 3 (Thm)}` in a valid `ByteMem` (`ArenaValid m g env []`):
  If `$chk_add_decl` returns `[1]`, then for `d := mkDeclOfKind kind name lps (denoteExpr typeE) (denoteExpr valE) hints`:
  1. **`Spec.ValidDecl env d`** (and if `Spec.ValidEnv env`, then **`Spec.ValidEnv (d :: env)`**), AND
  2. **`ArenaValid m' g' (d :: env) []`** is **PRESERVED** in the post-state `ByteMem`
     (with identical `lvlValid`, `denoteLevel`, `exprValid`, `denoteExpr`)!
-/
theorem chk_add_decl_f2_sound
    {envM : ModuleEnv} (hext : ExtendsVerticalEnv envM)
    (hwhnf : WhnfEvalContract envM) (halloc : DeclAllocContract envM)
    {f : Nat} {m m' : ByteMem} {g g' : Nat → UInt32} {env : VEnv}
    (A : ArenaValid m g env [])
    {kind name lpsOff lpsLen typeE valE hints reqProp : UInt32}
    (hkind : kind = 1 ∨ kind = 2 ∨ (kind = 3 ∧ reqProp = 1))
    (hnameLt : name.toNat < 2097151)
    (hgInit : 1 < (g 5).toNat ∨ g 40 = 65535)
    (hclean60 : m.read32 60 = 0)
    (htV : A.exprValid typeE) (htF1 : FragmentF1 A typeE)
    (htTag : (A.denoteExpr typeE).tag = 1 ∨ (A.denoteExpr typeE).tag = 2 ∨ (A.denoteExpr typeE).tag = 3)
    (htNoLp : exprHasLpBit m typeE = false)
    (htTyWhnf : ∀ t, Spec.HasType env [] (A.denoteExpr typeE) (A.denoteExpr t) →
      A.exprValid t → WhnfFastPath (A.denoteExpr t))
    (hvInfo : kind ≠ 1 →
      A.exprValid valE ∧ FragmentF1 A valE ∧
      ((A.denoteExpr valE).tag = 1 ∨ (A.denoteExpr valE).tag = 2 ∨ (A.denoteExpr valE).tag = 3) ∧
      exprHasLpBit m valE = false ∧
      (∀ ty', Spec.HasType env [] (A.denoteExpr valE) (A.denoteExpr ty') → A.exprValid ty' → ty' = typeE))
    (hlpBuf : lpsLen.toNat = 0 ∨ (0x2C ≤ lpsOff.toNat ∧ lpsOff.toNat + lpsLen.toNat * 4 ≤ 0x32800000))
    (hAuxDisjExpr : ∀ e : UInt32, A.exprValid e → ∀ n ls, A.denoteExpr e = .const n ls →
      (m.read32 (exprAddr e + 12)).toNat = 0 ∨
      (m.read32 (exprAddr e + 8)).toNat + (m.read32 (exprAddr e + 12)).toNat * 4 ≤ 0x32800000)
    (hAuxDisjDecl : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat →
      let did' := m.read32 (envHtAddr slot)
      did' ≠ 0 →
        (m.read32 (declAddr did' + 12)).toNat = 0 ∨
        (m.read32 (declAddr did' + 8)).toNat + (m.read32 (declAddr did' + 12)).toNat * 4 ≤ 0x32800000)
    (hdidFreshSlot : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat → m.read32 (envHtAddr slot) ≠ g 5)
    (hgCntGt1 : ¬(g 5 + 1 ≤ 1))
    (hgCntBound : (g 5 + 1).toNat ≤ declMaxEntries)
    (hnoGrow : ¬(g 40 < 0xFFFFF ∧ g 40 >>> 1 < g 5 + 1))
    (hExec : byteExecRaw envM f rawBody_chk_add_decl
      [kind, name, lpsOff, lpsLen, typeE, valE, hints, reqProp] g m = some ([1], g', m')) :
    let lps := readU32ListFrom m lpsOff 0 lpsLen.toNat
    let d := mkDeclOfKind kind name lps (A.denoteExpr typeE) (A.denoteExpr valE) hints
    Spec.ValidDecl env d ∧
    (Spec.ValidEnv env → Spec.ValidEnv (d :: env)) ∧
    g' = setAt g 5 (g 5 + 1) ∧
    ∃ A' : ArenaValid m' g' (d :: env) [],
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel ∧
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr := by
  obtain ⟨_, st', _, hev, hstk, hg', hm'⟩ := byteExecRaw_inv decode_chk_add_decl hExec
  rw [← hg', ← hm']
  exact eval_chk_add_decl_f2_sound hext hwhnf halloc A hkind hnameLt hgInit hclean60
    htV htF1 htTag htNoLp htTyWhnf hvInfo hlpBuf hAuxDisjExpr hAuxDisjDecl
    hdidFreshSlot hgCntGt1 hgCntBound hnoGrow hev (by simp [hstk, takeResults])

-- =============================================================================
-- 9. Top-Level Wasm32 Kernel APIs: `$add_axiom` (258), `$add_def` (259), `$add_thm` (260)
-- =============================================================================

/--
  **Flagship Theorem F2-4 (`add_axiom_f2_sound`)**:
  Executing the **ACTUAL Wasm32 `$add_axiom` (func 258)** bytecode (`rawBody_add_axiom`)
  directly over `ByteMem` ⇒ `Spec.ValidDecl env (.axiom ...)`, `Spec.ValidEnv (ax :: env)`,
  AND **`ArenaValid` preserved** on `ax :: env`!
-/
theorem add_axiom_f2_sound
    {envM : ModuleEnv} (hext : ExtendsVerticalEnv envM)
    (hwhnf : WhnfEvalContract envM) (halloc : DeclAllocContract envM)
    {f : Nat} {m m' : ByteMem} {g g' : Nat → UInt32} {env : VEnv}
    (A : ArenaValid m g env [])
    {name lpsOff lpsLen typeE : UInt32}
    (hnameLt : name.toNat < 2097151)
    (hgInit : 1 < (g 5).toNat ∨ g 40 = 65535)
    (hclean60 : m.read32 60 = 0)
    (htV : A.exprValid typeE) (htF1 : FragmentF1 A typeE)
    (htTag : (A.denoteExpr typeE).tag = 1 ∨ (A.denoteExpr typeE).tag = 2 ∨ (A.denoteExpr typeE).tag = 3)
    (htNoLp : exprHasLpBit m typeE = false)
    (htTyWhnf : ∀ t, Spec.HasType env [] (A.denoteExpr typeE) (A.denoteExpr t) →
      A.exprValid t → WhnfFastPath (A.denoteExpr t))
    (hlpBuf : lpsLen.toNat = 0 ∨ (0x2C ≤ lpsOff.toNat ∧ lpsOff.toNat + lpsLen.toNat * 4 ≤ 0x32800000))
    (hAuxDisjExpr : ∀ e : UInt32, A.exprValid e → ∀ n ls, A.denoteExpr e = .const n ls →
      (m.read32 (exprAddr e + 12)).toNat = 0 ∨
      (m.read32 (exprAddr e + 8)).toNat + (m.read32 (exprAddr e + 12)).toNat * 4 ≤ 0x32800000)
    (hAuxDisjDecl : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat →
      let did' := m.read32 (envHtAddr slot)
      did' ≠ 0 →
        (m.read32 (declAddr did' + 12)).toNat = 0 ∨
        (m.read32 (declAddr did' + 8)).toNat + (m.read32 (declAddr did' + 12)).toNat * 4 ≤ 0x32800000)
    (hdidFreshSlot : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat → m.read32 (envHtAddr slot) ≠ g 5)
    (hgCntGt1 : ¬(g 5 + 1 ≤ 1))
    (hgCntBound : (g 5 + 1).toNat ≤ declMaxEntries)
    (hnoGrow : ¬(g 40 < 0xFFFFF ∧ g 40 >>> 1 < g 5 + 1))
    (hExec : byteExecRaw envM f rawBody_add_axiom [name, lpsOff, lpsLen, typeE] g m = some ([1], g', m')) :
    let lps := readU32ListFrom m lpsOff 0 lpsLen.toNat
    let d := VDecl.axiom name lps (A.denoteExpr typeE)
    Spec.ValidDecl env d ∧
    (Spec.ValidEnv env → Spec.ValidEnv (d :: env)) ∧
    g' = setAt g 5 (g 5 + 1) ∧
    ∃ A' : ArenaValid m' g' (d :: env) [],
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel ∧
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr := by
  obtain ⟨_, st', _, hev, hstk, hg', hm'⟩ := byteExecRaw_inv decode_add_axiom hExec
  unfold addAxiomInstrs at hev
  obtain ⟨_, _, hev⟩ := step_i32Const hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  obtain ⟨_, _, hev⟩ := step_i32Const hev
  obtain ⟨_, _, hev⟩ := step_i32Const hev
  obtain ⟨_, _, hev⟩ := step_i32Const hev
  have henv257 : envM 248 = some { numParams := 8, numResults := 1, rawBytes := rawBody_chk_add_decl } := by
    rw [hext 248 (by decide) (by decide)]; rfl
  obtain ⟨fc, _, args, _, resC, retC, ccC, _, _, hpC, hccC, hcC, htC, hev⟩ :=
    step_call henv257 decode_chk_add_decl hev
  simp only [popArgs] at hpC
  obtain ⟨hargs, hcs⟩ := Prod.mk.inj (Option.some.inj hpC)
  rw [← hargs] at hcC; rw [← hcs] at hev
  obtain ⟨_, rfl⟩ := step_nil hev
  simp only [List.append_nil] at hstk; subst hstk
  have hl : initLocals [name, lpsOff, lpsLen, typeE] 0 = name ∧
      initLocals [name, lpsOff, lpsLen, typeE] 1 = lpsOff ∧
      initLocals [name, lpsOff, lpsLen, typeE] 2 = lpsLen ∧
      initLocals [name, lpsOff, lpsLen, typeE] 3 = typeE := ⟨rfl, rfl, rfl, rfl⟩
  simp only [List.nil_append, List.cons_append, hl] at hcC
  rw [← hg', ← hm']; dsimp only
  exact eval_chk_add_decl_f2_sound hext hwhnf halloc A (Or.inl rfl) hnameLt hgInit hclean60
    htV htF1 htTag htNoLp htTyWhnf (fun h => absurd rfl h) hlpBuf hAuxDisjExpr hAuxDisjDecl
    hdidFreshSlot hgCntGt1 hgCntBound hnoGrow hcC htC

/--
  **Flagship Theorem F2-5 (`add_def_f2_sound`)**:
  Executing the **ACTUAL Wasm32 `$add_def` (func 259)** bytecode (`rawBody_add_def`)
  directly over `ByteMem` ⇒ `Spec.ValidDecl env (.defn ...)`, `Spec.ValidEnv (d :: env)`,
  AND **`ArenaValid` preserved** on `d :: env`!
-/
theorem add_def_f2_sound
    {envM : ModuleEnv} (hext : ExtendsVerticalEnv envM)
    (hwhnf : WhnfEvalContract envM) (halloc : DeclAllocContract envM)
    {f : Nat} {m m' : ByteMem} {g g' : Nat → UInt32} {env : VEnv}
    (A : ArenaValid m g env [])
    {name lpsOff lpsLen typeE valE hints : UInt32}
    (hnameLt : name.toNat < 2097151)
    (hgInit : 1 < (g 5).toNat ∨ g 40 = 65535)
    (hclean60 : m.read32 60 = 0)
    (htV : A.exprValid typeE) (htF1 : FragmentF1 A typeE)
    (htTag : (A.denoteExpr typeE).tag = 1 ∨ (A.denoteExpr typeE).tag = 2 ∨ (A.denoteExpr typeE).tag = 3)
    (htNoLp : exprHasLpBit m typeE = false)
    (htTyWhnf : ∀ t, Spec.HasType env [] (A.denoteExpr typeE) (A.denoteExpr t) →
      A.exprValid t → WhnfFastPath (A.denoteExpr t))
    (hvV : A.exprValid valE) (hvF1 : FragmentF1 A valE)
    (hvTag : (A.denoteExpr valE).tag = 1 ∨ (A.denoteExpr valE).tag = 2 ∨ (A.denoteExpr valE).tag = 3)
    (hvNoLp : exprHasLpBit m valE = false)
    (hvalInferEq : ∀ ty', Spec.HasType env [] (A.denoteExpr valE) (A.denoteExpr ty') → A.exprValid ty' → ty' = typeE)
    (hlpBuf : lpsLen.toNat = 0 ∨ (0x2C ≤ lpsOff.toNat ∧ lpsOff.toNat + lpsLen.toNat * 4 ≤ 0x32800000))
    (hAuxDisjExpr : ∀ e : UInt32, A.exprValid e → ∀ n ls, A.denoteExpr e = .const n ls →
      (m.read32 (exprAddr e + 12)).toNat = 0 ∨
      (m.read32 (exprAddr e + 8)).toNat + (m.read32 (exprAddr e + 12)).toNat * 4 ≤ 0x32800000)
    (hAuxDisjDecl : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat →
      let did' := m.read32 (envHtAddr slot)
      did' ≠ 0 →
        (m.read32 (declAddr did' + 12)).toNat = 0 ∨
        (m.read32 (declAddr did' + 8)).toNat + (m.read32 (declAddr did' + 12)).toNat * 4 ≤ 0x32800000)
    (hdidFreshSlot : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat → m.read32 (envHtAddr slot) ≠ g 5)
    (hgCntGt1 : ¬(g 5 + 1 ≤ 1))
    (hgCntBound : (g 5 + 1).toNat ≤ declMaxEntries)
    (hnoGrow : ¬(g 40 < 0xFFFFF ∧ g 40 >>> 1 < g 5 + 1))
    (hExec : byteExecRaw envM f rawBody_add_def [name, lpsOff, lpsLen, typeE, valE, hints] g m = some ([1], g', m')) :
    let lps := readU32ListFrom m lpsOff 0 lpsLen.toNat
    let d := VDecl.defn name lps (A.denoteExpr typeE) (A.denoteExpr valE) hints
    Spec.ValidDecl env d ∧
    (Spec.ValidEnv env → Spec.ValidEnv (d :: env)) ∧
    g' = setAt g 5 (g 5 + 1) ∧
    ∃ A' : ArenaValid m' g' (d :: env) [],
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel ∧
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr := by
  obtain ⟨_, st', _, hev, hstk, hg', hm'⟩ := byteExecRaw_inv decode_add_def hExec
  unfold addDefInstrs at hev
  obtain ⟨_, _, hev⟩ := step_i32Const hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  obtain ⟨_, _, hev⟩ := step_i32Const hev
  have henv257 : envM 248 = some { numParams := 8, numResults := 1, rawBytes := rawBody_chk_add_decl } := by
    rw [hext 248 (by decide) (by decide)]; rfl
  obtain ⟨fc, _, args, _, resC, retC, ccC, _, _, hpC, hccC, hcC, htC, hev⟩ :=
    step_call henv257 decode_chk_add_decl hev
  simp only [popArgs] at hpC
  obtain ⟨hargs, hcs⟩ := Prod.mk.inj (Option.some.inj hpC)
  rw [← hargs] at hcC; rw [← hcs] at hev
  obtain ⟨_, rfl⟩ := step_nil hev
  simp only [List.append_nil] at hstk; subst hstk
  have hl : initLocals [name, lpsOff, lpsLen, typeE, valE, hints] 0 = name ∧
      initLocals [name, lpsOff, lpsLen, typeE, valE, hints] 1 = lpsOff ∧
      initLocals [name, lpsOff, lpsLen, typeE, valE, hints] 2 = lpsLen ∧
      initLocals [name, lpsOff, lpsLen, typeE, valE, hints] 3 = typeE ∧
      initLocals [name, lpsOff, lpsLen, typeE, valE, hints] 4 = valE ∧
      initLocals [name, lpsOff, lpsLen, typeE, valE, hints] 5 = hints := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp only [List.nil_append, List.cons_append, hl] at hcC
  rw [← hg', ← hm']; dsimp only
  exact eval_chk_add_decl_f2_sound hext hwhnf halloc A (Or.inr (Or.inl rfl)) hnameLt hgInit hclean60
    htV htF1 htTag htNoLp htTyWhnf (fun _ => ⟨hvV, hvF1, hvTag, hvNoLp, hvalInferEq⟩) hlpBuf hAuxDisjExpr hAuxDisjDecl
    hdidFreshSlot hgCntGt1 hgCntBound hnoGrow hcC htC

/--
  **Flagship Theorem F2-6 (`add_thm_f2_sound`)**:
  Executing the **ACTUAL Wasm32 `$add_thm` (func 260)** bytecode (`rawBody_add_thm`)
  directly over `ByteMem` ⇒ `Spec.ValidDecl env (.thm ...)` (including `Prop` check `HasType env [] type (.sort .zero)`!),
  `Spec.ValidEnv (d :: env)`, AND **`ArenaValid` preserved** on `d :: env`!
-/
theorem add_thm_f2_sound
    {envM : ModuleEnv} (hext : ExtendsVerticalEnv envM)
    (hwhnf : WhnfEvalContract envM) (halloc : DeclAllocContract envM)
    {f : Nat} {m m' : ByteMem} {g g' : Nat → UInt32} {env : VEnv}
    (A : ArenaValid m g env [])
    {name lpsOff lpsLen typeE valE : UInt32}
    (hnameLt : name.toNat < 2097151)
    (hgInit : 1 < (g 5).toNat ∨ g 40 = 65535)
    (hclean60 : m.read32 60 = 0)
    (htV : A.exprValid typeE) (htF1 : FragmentF1 A typeE)
    (htTag : (A.denoteExpr typeE).tag = 1 ∨ (A.denoteExpr typeE).tag = 2 ∨ (A.denoteExpr typeE).tag = 3)
    (htNoLp : exprHasLpBit m typeE = false)
    (htTyWhnf : ∀ t, Spec.HasType env [] (A.denoteExpr typeE) (A.denoteExpr t) →
      A.exprValid t → WhnfFastPath (A.denoteExpr t))
    (hvV : A.exprValid valE) (hvF1 : FragmentF1 A valE)
    (hvTag : (A.denoteExpr valE).tag = 1 ∨ (A.denoteExpr valE).tag = 2 ∨ (A.denoteExpr valE).tag = 3)
    (hvNoLp : exprHasLpBit m valE = false)
    (hvalInferEq : ∀ ty', Spec.HasType env [] (A.denoteExpr valE) (A.denoteExpr ty') → A.exprValid ty' → ty' = typeE)
    (hlpBuf : lpsLen.toNat = 0 ∨ (0x2C ≤ lpsOff.toNat ∧ lpsOff.toNat + lpsLen.toNat * 4 ≤ 0x32800000))
    (hAuxDisjExpr : ∀ e : UInt32, A.exprValid e → ∀ n ls, A.denoteExpr e = .const n ls →
      (m.read32 (exprAddr e + 12)).toNat = 0 ∨
      (m.read32 (exprAddr e + 8)).toNat + (m.read32 (exprAddr e + 12)).toNat * 4 ≤ 0x32800000)
    (hAuxDisjDecl : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat →
      let did' := m.read32 (envHtAddr slot)
      did' ≠ 0 →
        (m.read32 (declAddr did' + 12)).toNat = 0 ∨
        (m.read32 (declAddr did' + 8)).toNat + (m.read32 (declAddr did' + 12)).toNat * 4 ≤ 0x32800000)
    (hdidFreshSlot : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat → m.read32 (envHtAddr slot) ≠ g 5)
    (hgCntGt1 : ¬(g 5 + 1 ≤ 1))
    (hgCntBound : (g 5 + 1).toNat ≤ declMaxEntries)
    (hnoGrow : ¬(g 40 < 0xFFFFF ∧ g 40 >>> 1 < g 5 + 1))
    (hExec : byteExecRaw envM f rawBody_add_thm [name, lpsOff, lpsLen, typeE, valE] g m = some ([1], g', m')) :
    let lps := readU32ListFrom m lpsOff 0 lpsLen.toNat
    let d := VDecl.thm name lps (A.denoteExpr typeE) (A.denoteExpr valE)
    Spec.ValidDecl env d ∧
    (Spec.ValidEnv env → Spec.ValidEnv (d :: env)) ∧
    g' = setAt g 5 (g 5 + 1) ∧
    ∃ A' : ArenaValid m' g' (d :: env) [],
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel ∧
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr := by
  obtain ⟨_, st', _, hev, hstk, hg', hm'⟩ := byteExecRaw_inv decode_add_thm hExec
  unfold addThmInstrs at hev
  obtain ⟨_, _, hev⟩ := step_i32Const hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  obtain ⟨_, _, hev⟩ := step_i32Const hev
  obtain ⟨_, _, hev⟩ := step_i32Const hev
  have henv257 : envM 248 = some { numParams := 8, numResults := 1, rawBytes := rawBody_chk_add_decl } := by
    rw [hext 248 (by decide) (by decide)]; rfl
  obtain ⟨fc, _, args, _, resC, retC, ccC, _, _, hpC, hccC, hcC, htC, hev⟩ :=
    step_call henv257 decode_chk_add_decl hev
  simp only [popArgs] at hpC
  obtain ⟨hargs, hcs⟩ := Prod.mk.inj (Option.some.inj hpC)
  rw [← hargs] at hcC; rw [← hcs] at hev
  obtain ⟨_, rfl⟩ := step_nil hev
  simp only [List.append_nil] at hstk; subst hstk
  have hl : initLocals [name, lpsOff, lpsLen, typeE, valE] 0 = name ∧
      initLocals [name, lpsOff, lpsLen, typeE, valE] 1 = lpsOff ∧
      initLocals [name, lpsOff, lpsLen, typeE, valE] 2 = lpsLen ∧
      initLocals [name, lpsOff, lpsLen, typeE, valE] 3 = typeE ∧
      initLocals [name, lpsOff, lpsLen, typeE, valE] 4 = valE := ⟨rfl, rfl, rfl, rfl, rfl⟩
  simp only [List.nil_append, List.cons_append, hl] at hcC
  rw [← hg', ← hm']; dsimp only
  exact eval_chk_add_decl_f2_sound hext hwhnf halloc A (Or.inr (Or.inr ⟨rfl, rfl⟩)) hnameLt hgInit hclean60
    htV htF1 htTag htNoLp htTyWhnf (fun _ => ⟨hvV, hvF1, hvTag, hvNoLp, hvalInferEq⟩) hlpBuf hAuxDisjExpr hAuxDisjDecl
    hdidFreshSlot hgCntGt1 hgCntBound hnoGrow hcC htC

-- =============================================================================
-- 10. Zero-Contract Top-Level Entry Points Directly on `verticalEnv`
-- =============================================================================

/-- `verticalEnv` trivially satisfies `ExtendsVerticalEnv`. -/
theorem verticalEnv_extends : ExtendsVerticalEnv verticalEnv :=
  fun _ _ _ => rfl

/--
  **ZERO-CONTRACT `$add_axiom` (func 258)** directly on `verticalEnv` with
  ZERO unproven callee hypotheses (`whnf_eval_contract_discharged` + `chk_decl_alloc_contract_discharged`)!
-/
theorem add_axiom_f2_sound_zero_contract
    {f : Nat} {m m' : ByteMem} {g g' : Nat → UInt32} {env : VEnv}
    (A : ArenaValid m g env [])
    {name lpsOff lpsLen typeE : UInt32}
    (hnameLt : name.toNat < 2097151)
    (hgInit : 1 < (g 5).toNat ∨ g 40 = 65535)
    (hclean60 : m.read32 60 = 0)
    (htV : A.exprValid typeE) (htF1 : FragmentF1 A typeE)
    (htTag : (A.denoteExpr typeE).tag = 1 ∨ (A.denoteExpr typeE).tag = 2 ∨ (A.denoteExpr typeE).tag = 3)
    (htNoLp : exprHasLpBit m typeE = false)
    (htTyWhnf : ∀ t, Spec.HasType env [] (A.denoteExpr typeE) (A.denoteExpr t) →
      A.exprValid t → WhnfFastPath (A.denoteExpr t))
    (hlpBuf : lpsLen.toNat = 0 ∨ (0x2C ≤ lpsOff.toNat ∧ lpsOff.toNat + lpsLen.toNat * 4 ≤ 0x32800000))
    (hAuxDisjExpr : ∀ e : UInt32, A.exprValid e → ∀ n ls, A.denoteExpr e = .const n ls →
      (m.read32 (exprAddr e + 12)).toNat = 0 ∨
      (m.read32 (exprAddr e + 8)).toNat + (m.read32 (exprAddr e + 12)).toNat * 4 ≤ 0x32800000)
    (hAuxDisjDecl : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat →
      let did' := m.read32 (envHtAddr slot)
      did' ≠ 0 →
        (m.read32 (declAddr did' + 12)).toNat = 0 ∨
        (m.read32 (declAddr did' + 8)).toNat + (m.read32 (declAddr did' + 12)).toNat * 4 ≤ 0x32800000)
    (hdidFreshSlot : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat → m.read32 (envHtAddr slot) ≠ g 5)
    (hgCntGt1 : ¬(g 5 + 1 ≤ 1))
    (hgCntBound : (g 5 + 1).toNat ≤ declMaxEntries)
    (hnoGrow : ¬(g 40 < 0xFFFFF ∧ g 40 >>> 1 < g 5 + 1))
    (hExec : byteExecRaw verticalEnv f rawBody_add_axiom [name, lpsOff, lpsLen, typeE] g m = some ([1], g', m')) :
    let lps := readU32ListFrom m lpsOff 0 lpsLen.toNat
    let d := VDecl.axiom name lps (A.denoteExpr typeE)
    Spec.ValidDecl env d ∧
    (Spec.ValidEnv env → Spec.ValidEnv (d :: env)) ∧
    g' = setAt g 5 (g 5 + 1) ∧
    ∃ A' : ArenaValid m' g' (d :: env) [],
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel ∧
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr :=
  add_axiom_f2_sound verticalEnv_extends whnf_eval_contract_discharged chk_decl_alloc_contract_discharged
    A hnameLt hgInit hclean60 htV htF1 htTag htNoLp htTyWhnf hlpBuf hAuxDisjExpr hAuxDisjDecl
    hdidFreshSlot hgCntGt1 hgCntBound hnoGrow hExec

/--
  **ZERO-CONTRACT `$add_def` (func 259)** directly on `verticalEnv` with
  ZERO unproven callee hypotheses (`whnf_eval_contract_discharged` + `chk_decl_alloc_contract_discharged`)!
-/
theorem add_def_f2_sound_zero_contract
    {f : Nat} {m m' : ByteMem} {g g' : Nat → UInt32} {env : VEnv}
    (A : ArenaValid m g env [])
    {name lpsOff lpsLen typeE valE hints : UInt32}
    (hnameLt : name.toNat < 2097151)
    (hgInit : 1 < (g 5).toNat ∨ g 40 = 65535)
    (hclean60 : m.read32 60 = 0)
    (htV : A.exprValid typeE) (htF1 : FragmentF1 A typeE)
    (htTag : (A.denoteExpr typeE).tag = 1 ∨ (A.denoteExpr typeE).tag = 2 ∨ (A.denoteExpr typeE).tag = 3)
    (htNoLp : exprHasLpBit m typeE = false)
    (htTyWhnf : ∀ t, Spec.HasType env [] (A.denoteExpr typeE) (A.denoteExpr t) →
      A.exprValid t → WhnfFastPath (A.denoteExpr t))
    (hvV : A.exprValid valE) (hvF1 : FragmentF1 A valE)
    (hvTag : (A.denoteExpr valE).tag = 1 ∨ (A.denoteExpr valE).tag = 2 ∨ (A.denoteExpr valE).tag = 3)
    (hvNoLp : exprHasLpBit m valE = false)
    (hvalInferEq : ∀ ty', Spec.HasType env [] (A.denoteExpr valE) (A.denoteExpr ty') → A.exprValid ty' → ty' = typeE)
    (hlpBuf : lpsLen.toNat = 0 ∨ (0x2C ≤ lpsOff.toNat ∧ lpsOff.toNat + lpsLen.toNat * 4 ≤ 0x32800000))
    (hAuxDisjExpr : ∀ e : UInt32, A.exprValid e → ∀ n ls, A.denoteExpr e = .const n ls →
      (m.read32 (exprAddr e + 12)).toNat = 0 ∨
      (m.read32 (exprAddr e + 8)).toNat + (m.read32 (exprAddr e + 12)).toNat * 4 ≤ 0x32800000)
    (hAuxDisjDecl : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat →
      let did' := m.read32 (envHtAddr slot)
      did' ≠ 0 →
        (m.read32 (declAddr did' + 12)).toNat = 0 ∨
        (m.read32 (declAddr did' + 8)).toNat + (m.read32 (declAddr did' + 12)).toNat * 4 ≤ 0x32800000)
    (hdidFreshSlot : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat → m.read32 (envHtAddr slot) ≠ g 5)
    (hgCntGt1 : ¬(g 5 + 1 ≤ 1))
    (hgCntBound : (g 5 + 1).toNat ≤ declMaxEntries)
    (hnoGrow : ¬(g 40 < 0xFFFFF ∧ g 40 >>> 1 < g 5 + 1))
    (hExec : byteExecRaw verticalEnv f rawBody_add_def [name, lpsOff, lpsLen, typeE, valE, hints] g m = some ([1], g', m')) :
    let lps := readU32ListFrom m lpsOff 0 lpsLen.toNat
    let d := VDecl.defn name lps (A.denoteExpr typeE) (A.denoteExpr valE) hints
    Spec.ValidDecl env d ∧
    (Spec.ValidEnv env → Spec.ValidEnv (d :: env)) ∧
    g' = setAt g 5 (g 5 + 1) ∧
    ∃ A' : ArenaValid m' g' (d :: env) [],
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel ∧
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr :=
  add_def_f2_sound verticalEnv_extends whnf_eval_contract_discharged chk_decl_alloc_contract_discharged
    A hnameLt hgInit hclean60 htV htF1 htTag htNoLp htTyWhnf hvV hvF1 hvTag hvNoLp hvalInferEq
    hlpBuf hAuxDisjExpr hAuxDisjDecl hdidFreshSlot hgCntGt1 hgCntBound hnoGrow hExec

/--
  **ZERO-CONTRACT `$add_thm` (func 260)** directly on `verticalEnv` with
  ZERO unproven callee hypotheses (`whnf_eval_contract_discharged` + `chk_decl_alloc_contract_discharged`)!
-/
theorem add_thm_f2_sound_zero_contract
    {f : Nat} {m m' : ByteMem} {g g' : Nat → UInt32} {env : VEnv}
    (A : ArenaValid m g env [])
    {name lpsOff lpsLen typeE valE : UInt32}
    (hnameLt : name.toNat < 2097151)
    (hgInit : 1 < (g 5).toNat ∨ g 40 = 65535)
    (hclean60 : m.read32 60 = 0)
    (htV : A.exprValid typeE) (htF1 : FragmentF1 A typeE)
    (htTag : (A.denoteExpr typeE).tag = 1 ∨ (A.denoteExpr typeE).tag = 2 ∨ (A.denoteExpr typeE).tag = 3)
    (htNoLp : exprHasLpBit m typeE = false)
    (htTyWhnf : ∀ t, Spec.HasType env [] (A.denoteExpr typeE) (A.denoteExpr t) →
      A.exprValid t → WhnfFastPath (A.denoteExpr t))
    (hvV : A.exprValid valE) (hvF1 : FragmentF1 A valE)
    (hvTag : (A.denoteExpr valE).tag = 1 ∨ (A.denoteExpr valE).tag = 2 ∨ (A.denoteExpr valE).tag = 3)
    (hvNoLp : exprHasLpBit m valE = false)
    (hvalInferEq : ∀ ty', Spec.HasType env [] (A.denoteExpr valE) (A.denoteExpr ty') → A.exprValid ty' → ty' = typeE)
    (hlpBuf : lpsLen.toNat = 0 ∨ (0x2C ≤ lpsOff.toNat ∧ lpsOff.toNat + lpsLen.toNat * 4 ≤ 0x32800000))
    (hAuxDisjExpr : ∀ e : UInt32, A.exprValid e → ∀ n ls, A.denoteExpr e = .const n ls →
      (m.read32 (exprAddr e + 12)).toNat = 0 ∨
      (m.read32 (exprAddr e + 8)).toNat + (m.read32 (exprAddr e + 12)).toNat * 4 ≤ 0x32800000)
    (hAuxDisjDecl : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat →
      let did' := m.read32 (envHtAddr slot)
      did' ≠ 0 →
        (m.read32 (declAddr did' + 12)).toNat = 0 ∨
        (m.read32 (declAddr did' + 8)).toNat + (m.read32 (declAddr did' + 12)).toNat * 4 ≤ 0x32800000)
    (hdidFreshSlot : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat → m.read32 (envHtAddr slot) ≠ g 5)
    (hgCntGt1 : ¬(g 5 + 1 ≤ 1))
    (hgCntBound : (g 5 + 1).toNat ≤ declMaxEntries)
    (hnoGrow : ¬(g 40 < 0xFFFFF ∧ g 40 >>> 1 < g 5 + 1))
    (hExec : byteExecRaw verticalEnv f rawBody_add_thm [name, lpsOff, lpsLen, typeE, valE] g m = some ([1], g', m')) :
    let lps := readU32ListFrom m lpsOff 0 lpsLen.toNat
    let d := VDecl.thm name lps (A.denoteExpr typeE) (A.denoteExpr valE)
    Spec.ValidDecl env d ∧
    (Spec.ValidEnv env → Spec.ValidEnv (d :: env)) ∧
    g' = setAt g 5 (g 5 + 1) ∧
    ∃ A' : ArenaValid m' g' (d :: env) [],
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel ∧
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr :=
  add_thm_f2_sound verticalEnv_extends whnf_eval_contract_discharged chk_decl_alloc_contract_discharged
    A hnameLt hgInit hclean60 htV htF1 htTag htNoLp htTyWhnf hvV hvF1 hvTag hvNoLp hvalInferEq
    hlpBuf hAuxDisjExpr hAuxDisjDecl hdidFreshSlot hgCntGt1 hgCntBound hnoGrow hExec

end VerticalSoundnessF2
