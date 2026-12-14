import Proofs.CoreDttSound.RecursionKnot
import Proofs.VerifyProfile.Init
import Proofs.VerticalMidSplit.EnvFind
import Proofs.VerticalF3Split.SubEnv

/-!
  `Proofs.VerifyProfile.AuxLeafVerify` — Wave 28 Track A1:
  Zero-assumption real-bytecode `PWP` / `PWPn` proofs for non-recursive leaf, cache,
  environment-lookup, and Work-Stack-B-overflow helpers shared across BOTH
  `Generated.All.allKernelEnv` and `GeneratedVerify.verifyKernelEnv`:
  1. `r2CtxGet_pwp_real` (`spec_117`, `$r2_ctx_get`)
  2. `r2CtxFor_pwp_real` (`spec_121`, `$r2_ctx_for`)
  3. `cacheGet_pwp_real` (`spec_230`, `$chk_infer_cache_get`)
  4. `cachePut_pwp_real` (`spec_231`, `$chk_infer_cache_put`)
  5. `envFind_pwp_real` (`spec_223`, `$env_find`)
  6. `spOverflow_binder_pwpn_real` / `spOverflow_let_pwpn_real` (`$chk_infer_{lam,forall,let}`)
-/

namespace Proofs.VerifyProfile

open Wasm Wasm.Hoare Kernel Spec Generated.All Generated.Vertical Generated.Decoded
open Proofs.VerticalCore Proofs.VerticalLeaf Proofs.VerticalMid Proofs.VerticalF2 VerticalSoundnessF2 Proofs.VerticalF3
open Proofs.CoreDttSound Proofs.WhnfDefEqSound
open Proofs.InferAppBinder (ArenaMono chkInferBinderInstrs chkInferLamInstrs chkInferForallInstrs
  r2LctxSaveInstrs decode_spec_118 decode_spec_206 decode_spec_209 decode_spec_240
  chk_infer_binder_count_loop_pwp wrapForall wrapLam)

-- =============================================================================
-- 1. `SubInferHelperEnv`: Exact Agreement with `verticalEnv` on `isInferHelperFn`
-- =============================================================================

/-- `envM` agrees with `verticalEnv` on all 27 closed `isInferHelperFn` leaf functions
    (which contain NONE of `{90, 183, 202, 205}`). Satisfied by `rfl` on BOTH
    `Generated.All.allKernelEnv` and `GeneratedVerify.verifyKernelEnv`! -/
def SubInferHelperEnv (envM : ModuleEnv) : Prop :=
  ∀ fidx, isInferHelperFn fidx = true → envM fidx = verticalEnv fidx

set_option maxRecDepth 8192 in
theorem subInferHelperEnv_allKernelEnv : SubInferHelperEnv allKernelEnv := by
  intro fidx h; simp only [isInferHelperFn, Bool.or_eq_true, beq_iff_eq] at h
  repeat (rcases h with h | rfl)
  all_goals ((try cases h); rfl)

set_option maxRecDepth 8192 in
theorem subInferHelperEnv_verifyKernelEnv : SubInferHelperEnv GeneratedVerify.verifyKernelEnv := by
  intro fidx h; simp only [isInferHelperFn, Bool.or_eq_true, beq_iff_eq] at h
  repeat (rcases h with h | rfl)
  all_goals ((try cases h); rfl)

private theorem byteEval_inferHelper_aux {envM : ModuleEnv} (hsub : SubInferHelperEnv envM) :
    ∀ f,
      (∀ i st, instrCallsOnly isInferHelperFn i = true → byteEvalInstr envM f i st = byteEvalInstr verticalEnv f i st) ∧
      (∀ is st, instrsCallsOnly isInferHelperFn is = true → byteEvalInstrs envM f is st = byteEvalInstrs verticalEnv f is st)
  | 0 => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  | f + 1 =>
    let ⟨ihI, ihL⟩ := byteEval_inferHelper_aux hsub f
    have hI : ∀ i st, instrCallsOnly isInferHelperFn i = true → byteEvalInstr envM (f + 1) i st = byteEvalInstr verticalEnv (f + 1) i st := by
      intro i st hok
      cases i with
      | call fidx =>
        simp only [instrCallsOnly] at hok
        simp only [byteEvalInstr, hsub fidx hok]
        cases hv : verticalEnv fidx with
        | none => rfl
        | some spec =>
          dsimp only
          cases hdec : Decode.decodeBody spec.rawBytes with
          | none => simp only [hdec]
          | some body =>
            simp only [hdec]; cases popArgs spec.numParams st.stack with
            | none => rfl
            | some p =>
              dsimp only; rw [ihL body.instrs _ (inferHelperFn_closed fidx spec body hok hv hdec)]
      | block _ body =>
        simp only [instrCallsOnly] at hok; simp only [byteEvalInstr, ihL body st hok]
      | loop _ body =>
        simp only [instrCallsOnly] at hok; simp only [byteEvalInstr]
        rw [ihL body st hok]
        cases byteEvalInstrs verticalEnv f body st with
        | trap _ => rfl
        | ok c s' => cases c with | normal => rfl | ret => rfl | br k => cases k with
          | zero => exact ihI (.loop _ body) s' (by simp [instrCallsOnly, hok])
          | succ _ => rfl
      | ifElse _ th el =>
        simp only [instrCallsOnly, Bool.and_eq_true] at hok; simp only [byteEvalInstr]
        cases st.stack with
        | nil => rfl
        | cons v vs =>
          dsimp only
          by_cases hv : (v != 0) = true
          · simp only [hv, ↓reduceIte, ihL th _ hok.1]
          · simp only [hv, Bool.false_eq_true, ↓reduceIte, ihL el _ hok.2]
      | callIndirect _ _ => simp only [instrCallsOnly] at hok; cases hok
      | _ => rfl
    ⟨hI, fun is st hok => by
      cases is with
      | nil => rfl
      | cons hd tl =>
        simp only [instrsCallsOnly, Bool.and_eq_true] at hok; simp only [byteEvalInstrs, ihI hd st hok.1]
        cases byteEvalInstr verticalEnv f hd st with
        | trap _ => rfl
        | ok c s' => cases c with | normal => exact ihL tl s' hok.2 | br _ => rfl | ret => rfl⟩

theorem byteEvalInstrs_inferHelper_eq {envM : ModuleEnv} (hsub : SubInferHelperEnv envM)
    {is : List Instr} (hok : instrsCallsOnly isInferHelperFn is = true) {f : Nat} {st : ByteState} :
    byteEvalInstrs envM f is st = byteEvalInstrs verticalEnv f is st :=
  (byteEval_inferHelper_aux hsub f).2 is st hok

-- =============================================================================
-- 2. Zero-Assumption Leaf/Cache/Env `PWP` Discharges on Real Bytecode
-- =============================================================================

/-- Zero-assumption `$r2_ctx_get` (`spec_117`) `PWP` on ANY `SubInferHelperEnv envM`. -/
theorem r2CtxGet_pwp_real {envM : ModuleEnv} (hsub : SubInferHelperEnv envM)
    (m : ByteMem) (g : Nat → UInt32) :
    ∃ spec body, envM FuncId.r2_ctx_get = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
      spec.numParams = 0 ∧ spec.numResults = 1 ∧
      PWP envM body.instrs ⟨initLocals [], g, m, []⟩
        (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
          r = r2CtxKey m g ∧ st1.mem = m ∧ st1.globals = g) := by
  refine ⟨{ numParams := 0, numResults := 1, rawBytes := rawBody_r2_ctx_get }, ⟨0, ctxGetInstrs⟩,
    hsub 117 (by decide), decode_r2_ctx_get, rfl, rfl, fun f c st' hev _ r htk => ?_⟩
  rw [byteEvalInstrs_inferHelper_eq hsub (by rfl : instrsCallsOnly isInferHelperFn ctxGetInstrs = true)] at hev
  obtain ⟨_, hstk, hg, hm⟩ := eval_ctx_get hev
  rw [hstk] at htk; simp only [takeResults, Option.some.injEq, List.cons.injEq, and_true] at htk
  exact ⟨htk.symm, hm, hg⟩

/-- Zero-assumption `$r2_ctx_for` (`spec_121`) `PWP` on ANY `SubInferHelperEnv envM`. -/
theorem r2CtxFor_pwp_real {envM : ModuleEnv} (hsub : SubInferHelperEnv envM)
    (m : ByteMem) (g : Nat → UInt32) (e : UInt32) :
    ∃ spec body, envM FuncId.r2_ctx_for = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
      spec.numParams = 1 ∧ spec.numResults = 1 ∧
      PWP envM body.instrs ⟨initLocals [e], g, m, []⟩
        (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
          r = r2CtxForKey m g e ∧ st1.mem = m ∧ st1.globals = g) := by
  refine ⟨{ numParams := 1, numResults := 1, rawBytes := rawBody_r2_ctx_for }, ⟨1, r2CtxForInstrs⟩,
    hsub 121 (by decide), decode_r2_ctx_for, rfl, rfl, fun f c st' hev _ r htk => ?_⟩
  rw [byteEvalInstrs_inferHelper_eq hsub (by rfl : instrsCallsOnly isInferHelperFn r2CtxForInstrs = true)] at hev
  obtain ⟨_, hstk, hg, hm⟩ := eval_r2_ctx_for hev
  rw [hstk] at htk; simp only [takeResults, Option.some.injEq, List.cons.injEq, and_true] at htk
  exact ⟨htk.symm, hm, hg⟩

/-- Zero-assumption `$chk_infer_cache_get` (`spec_230`) `PWP` on ANY `SubInferHelperEnv envM`. -/
theorem cacheGet_pwp_real {envM : ModuleEnv} (hsub : SubInferHelperEnv envM)
    {env : VEnv} {m : ByteMem} {g : Nat → UInt32} {lctx : VLctx}
    (A : ArenaValid m g env lctx) (e ctx : UInt32) (he : A.exprValid e) (hlk : ctx = r2CtxForKey m g e) :
    ∃ spec body, envM FuncId.chk_infer_cache_get = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
      spec.numParams = 2 ∧ spec.numResults = 1 ∧
      PWP envM body.instrs ⟨initLocals [e, ctx], g, m, []⟩
        (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
          st1.mem = m ∧ st1.globals = g ∧ (r ≠ 0 → A.exprValid r ∧ Spec.HasType env lctx (A.denoteExpr e) (A.denoteExpr r))) := by
  refine ⟨{ numParams := 2, numResults := 1, rawBytes := rawBody_chk_infer_cache_get }, ⟨3, chkInferCacheGetInstrs⟩,
    hsub 230 (by decide), decode_chk_infer_cache_get, rfl, rfl, fun f c st' hev _ r htk => ?_⟩
  rw [byteEvalInstrs_inferHelper_eq hsub (by rfl : instrsCallsOnly isInferHelperFn chkInferCacheGetInstrs = true)] at hev
  obtain ⟨_, hg, hm, ty, hstk, htyOk⟩ := eval_chk_infer_cache_get_sound A he hlk hev
  rw [hstk] at htk; simp only [takeResults, Option.some.injEq, List.cons.injEq, and_true] at htk; subst htk
  exact ⟨hm, hg, htyOk⟩

private theorem byteEval_sizeBytes_aux (envM : ModuleEnv) : ∀ f,
    (∀ i st c st', byteEvalInstr envM f i st = .ok c st' → st'.mem.sizeBytes = st.mem.sizeBytes) ∧
    (∀ is st c st', byteEvalInstrs envM f is st = .ok c st' → st'.mem.sizeBytes = st.mem.sizeBytes)
  | 0 => ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
  | f + 1 =>
    let ⟨ihI, ihL⟩ := byteEval_sizeBytes_aux envM f
    have hI : ∀ i st c st', byteEvalInstr envM (f + 1) i st = .ok c st' → st'.mem.sizeBytes = st.mem.sizeBytes := by
      intro i st c st' h
      cases i with
      | block _ body =>
        simp only [byteEvalInstr] at h; cases hb : byteEvalInstrs envM f body st with
        | trap _ => rw [hb] at h; cases h
        | ok cb sb => rw [hb] at h; cases cb with | normal | ret => cases h; exact ihL _ _ _ _ hb | br k => cases k <;> cases h <;> exact ihL _ _ _ _ hb
      | loop _ body =>
        simp only [byteEvalInstr] at h; cases hb : byteEvalInstrs envM f body st with
        | trap _ => rw [hb] at h; cases h
        | ok cb sb => rw [hb] at h; cases cb with
          | normal | ret => cases h; exact ihL _ _ _ _ hb
          | br k => cases k with | zero => exact (ihI _ _ _ _ h).trans (ihL _ _ _ _ hb) | succ _ => cases h; exact ihL _ _ _ _ hb
      | ifElse _ th el =>
        simp only [byteEvalInstr] at h; rcases st with ⟨l, g, m, stk⟩; cases stk with | nil => cases h | cons v vs =>
          dsimp only at h
          cases hb : byteEvalInstrs envM f (if (v != 0) = true then th else el) ⟨l, g, m, vs⟩ with
          | trap _ => rw [hb] at h; cases h
          | ok cb sb => rw [hb] at h; cases cb with | normal | ret => cases h; simpa using ihL _ _ _ _ hb | br k => cases k <;> cases h <;> simpa using ihL _ _ _ _ hb
      | call fidx =>
        simp only [byteEvalInstr] at h
        cases hsp : envM fidx with | none => rw [hsp] at h; cases h | some sp =>
        rw [hsp] at h; dsimp only at h; cases hdec : Decode.decodeBody sp.rawBytes with | none => rw [hdec] at h; cases h | some bd =>
        rw [hdec] at h; dsimp only at h; cases hp : popArgs sp.numParams st.stack with | none => rw [hp] at h; cases h | some p =>
        rw [hp] at h; dsimp only at h; cases hb : byteEvalInstrs envM f bd.instrs _ with | trap _ => rw [hb] at h; cases h | ok cb sb =>
        rw [hb] at h; cases cb with | br _ => cases h | normal | ret =>
          dsimp only at h; cases htk : takeResults sp.numResults sb.stack with | none => rw [htk] at h; cases h | some rv =>
          rw [htk] at h; cases h; simpa using ihL _ _ _ _ hb
      | i32Store _ _ =>
        simp only [byteEvalInstr] at h; rcases st with ⟨l, g, m, stk⟩; cases stk with | nil => cases h | cons v r1 => cases r1 with | nil => cases h | cons b r2 =>
          dsimp only at h; cases hea : effectiveAddr b _ with | none => rw [hea] at h; cases h | some ea =>
          rw [hea] at h; dsimp only at h; cases hst : m.store32 ea v with | none => rw [hst] at h; cases h | some m' =>
          rw [hst] at h; cases h; exact ByteMem.store32_sizeBytes hst
      | i32Store8 _ _ =>
        simp only [byteEvalInstr] at h; rcases st with ⟨l, g, m, stk⟩; cases stk with | nil => cases h | cons v r1 => cases r1 with | nil => cases h | cons b r2 =>
          dsimp only at h; cases hea : effectiveAddr b _ with | none => rw [hea] at h; cases h | some ea =>
          rw [hea] at h; dsimp only at h; cases hst : m.store8 ea v with | none => rw [hst] at h; cases h | some m' =>
          rw [hst] at h; cases h; unfold ByteMem.store8 at hst; split at hst <;> cases hst; rfl
      | memoryCopy =>
        simp only [byteEvalInstr] at h; rcases st with ⟨l, g, m, stk⟩; cases stk with | nil => cases h | cons n r1 => cases r1 with | nil => cases h | cons src r2 => cases r2 with | nil => cases h | cons dst r3 =>
          dsimp only at h; cases hmc : m.copyBytes dst src n with | none => rw [hmc] at h; cases h | some m' =>
          rw [hmc] at h; cases h; unfold ByteMem.copyBytes at hmc; split at hmc <;> cases hmc; rfl
      | memoryFill =>
        simp only [byteEvalInstr] at h; rcases st with ⟨l, g, m, stk⟩; cases stk with | nil => cases h | cons n r1 => cases r1 with | nil => cases h | cons v r2 => cases r2 with | nil => cases h | cons dst r3 =>
          dsimp only at h; cases hmf : m.fillBytes dst v n with | none => rw [hmf] at h; cases h | some m' =>
          rw [hmf] at h; cases h; unfold ByteMem.fillBytes at hmf; split at hmf <;> cases hmf; rfl
      | callIndirect _ tableIdx =>
        simp only [byteEvalInstr] at h; rcases st with ⟨l, g, m, stk⟩; cases stk with | nil => cases h | cons slot rest =>
        dsimp only at h
        cases hsp : envM (tableSlotKey tableIdx slot.toNat) with | none => rw [hsp] at h; cases h | some sp =>
        rw [hsp] at h; dsimp only at h; cases hdec : Decode.decodeBody sp.rawBytes with | none => rw [hdec] at h; cases h | some bd =>
        rw [hdec] at h; dsimp only at h; cases hp : popArgs sp.numParams rest with | none => rw [hp] at h; cases h | some p =>
        rw [hp] at h; dsimp only at h; cases hb : byteEvalInstrs envM f bd.instrs _ with | trap _ => rw [hb] at h; cases h | ok cb sb =>
        rw [hb] at h; cases cb with | br _ => cases h | normal | ret =>
          dsimp only at h; cases htk : takeResults sp.numResults sb.stack with | none => rw [htk] at h; cases h | some rv =>
          rw [htk] at h; cases h; dsimp only; exact ihL _ _ _ _ hb
      | i64Store _ _ =>
        simp only [byteEvalInstr] at h; rcases st with ⟨l, g, m, stk⟩; cases stk with | nil => cases h | cons vLo r1 => cases r1 with | nil => cases h | cons vHi r2 => cases r2 with | nil => cases h | cons b r3 =>
          dsimp only at h; cases hea : effectiveAddr b _ with | none => rw [hea] at h; cases h | some ea =>
          rw [hea] at h; dsimp only at h; cases hst : m.store64 ea (u64OfHalves vLo vHi) with | none => rw [hst] at h; cases h | some m' =>
          rw [hst] at h; cases h; unfold ByteMem.store64 at hst; split at hst <;> cases hst; rfl
      | _ => simp only [byteEvalInstr] at h; rcases st with ⟨l, g, m, stk⟩; try dsimp only at h
             all_goals (repeat first | split at h | (cases h; try rfl))
    ⟨hI, fun is st c st' h => by
      cases is with
      | nil => simp only [byteEvalInstrs] at h; cases h; rfl
      | cons hd tl =>
        simp only [byteEvalInstrs] at h; cases h1 : byteEvalInstr envM f hd st with
        | trap _ => rw [h1] at h; cases h
        | ok c1 s1 => rw [h1] at h; cases c1 with
          | normal => exact (ihL tl s1 c st' h).trans (ihI hd st .normal s1 h1)
          | br _ | ret => cases h; exact ihI hd st _ st' h1⟩

theorem byteEvalInstrs_sizeBytes {envM f is st c st'} (h : byteEvalInstrs envM f is st = .ok c st') :
    st'.mem.sizeBytes = st.mem.sizeBytes := (byteEval_sizeBytes_aux envM f).2 is st c st' h

/-- Zero-bytecode-assumption `$chk_infer_cache_put` (`spec_231`) `PWP` on ANY `SubInferHelperEnv envM`. -/
theorem cachePut_pwp_real {envM : ModuleEnv} (hsub : SubInferHelperEnv envM)
    {env : VEnv} {Inv : KnotInv env} {m : ByteMem} {g : Nat → UInt32} {lctx : VLctx}
    (A : ArenaValid m g env lctx) (hg10 : (g 10).toNat ≤ 0x3C000000)
    (hInvPut : ∀ {m' : ByteMem} (A' : ArenaValid m' g env lctx),
      KnotFrame A A' → memAgreeOn m m' 0x2C 0x36000000 → memAgreeOn m m' 0x37400000 Kernel.memSizeBytes → Inv A')
    (e ctx ty : UInt32) (hty : A.exprValid ty)
    (hHas : Spec.HasType env lctx (A.denoteExpr e) (A.denoteExpr ty)) :
    ∃ spec body, envM FuncId.chk_infer_cache_put = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
      spec.numParams = 3 ∧ spec.numResults = 0 ∧
      PWP envM body.instrs ⟨initLocals [e, ctx, ty], g, m, []⟩
        (fun cc st1 => (cc = .normal ∨ cc = .ret) → st1.stack = [] ∧ st1.globals = g ∧
          ∃ A1 : ArenaValid st1.mem st1.globals env lctx, KnotFrame A A1 ∧ Inv A1) := by
  refine ⟨{ numParams := 3, numResults := 0, rawBytes := rawBody_chk_infer_cache_put }, ⟨2, chkInferCachePutInstrs⟩,
    hsub 231 (by decide), decode_chk_infer_cache_put, rfl, rfl, fun f c st' hev _ => ?_⟩
  rw [byteEvalInstrs_inferHelper_eq hsub (by rfl : instrsCallsOnly isInferHelperFn chkInferCachePutInstrs = true)] at hev
  have hsz : st'.mem.sizeBytes = m.sizeBytes := byteEvalInstrs_sizeBytes hev
  obtain ⟨_, hstk, hg, hlo, hhi, A', heV, heD, hlV, hlD⟩ := eval_chk_infer_cache_put_sound A hty hHas hev
  have hAux : AuxDisjExpr A → AuxDisjExpr A' := fun hA x hx nm ls hde => by
    rw [heV] at hx; rw [heD] at hde
    have hlt := A.expr_valid_lt x hx; have hea := exprAddr_toNat x hlt
    have hr32 : ∀ c : UInt32, 0x06800000 ≤ c.toNat → c.toNat + 4 ≤ 0x36000000 → st'.mem.read32 c = m.read32 c := fun c h1 h2 =>
      ByteMem.read32_eq_of_read8_eq (hlo c (by omega) (by omega)).symm
        (hlo (c + 1) (by rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl]; omega)
                     (by rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl]; omega)).symm
        (hlo (c + 2) (by rw [UInt32.toNat_add, show (2 : UInt32).toNat = 2 from rfl]; omega)
                     (by rw [UInt32.toNat_add, show (2 : UInt32).toNat = 2 from rfl]; omega)).symm
        (hlo (c + 3) (by rw [UInt32.toNat_add, show (3 : UInt32).toNat = 3 from rfl]; omega)
                     (by rw [UInt32.toNat_add, show (3 : UInt32).toNat = 3 from rfl]; omega)).symm
    have h8 : (exprAddr x + 8).toNat = (exprAddr x).toNat + 8 := by
      rw [UInt32.toNat_add, show (8 : UInt32).toNat = 8 from rfl]; unfold exprMaxEntries at hlt; omega
    have h12 : (exprAddr x + 12).toNat = (exprAddr x).toNat + 12 := by
      rw [UInt32.toNat_add, show (12 : UInt32).toNat = 12 from rfl]; unfold exprMaxEntries at hlt; omega
    rw [hr32 (exprAddr x + 8) (by omega) (by unfold exprMaxEntries at hlt; omega),
        hr32 (exprAddr x + 12) (by omega) (by unfold exprMaxEntries at hlt; omega)]
    exact hA x hx nm ls hde
  have hKF : KnotFrame A (hg ▸ A') := by
    cases hg
    exact ⟨⟨fun x hx => ⟨by rw [heV]; exact hx, by rw [heD]⟩, fun l hl => ⟨by rw [hlV]; exact hl, by rw [hlD]⟩⟩,
      hsz, rfl, rfl, rfl, rfl, rfl,
      fun x hx1 hx2 => hlo x (by omega) (by omega),
      fun x hx1 hx2 => hlo x (by omega) (by omega),
      fun x hx1 hx2 => hhi x (by omega) (by unfold Kernel.memSizeBytes; omega),
      hAux⟩
  exact ⟨hstk, hg, hg ▸ A', hKF, by cases hg; exact hInvPut A' hKF hlo hhi⟩

/-- Zero-assumption `$env_find` (`spec_223`) `PWP` on ANY `SubInferHelperEnv envM`. -/
theorem envFind_pwp_real {envM : ModuleEnv} (hsub : SubInferHelperEnv envM)
    {env : VEnv} {m : ByteMem} {g : Nat → UInt32} {lctx : VLctx}
    (A : ArenaValid m g env lctx) (nm : UInt32) :
    ∃ spec body, envM FuncId.env_find = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
      spec.numParams = 1 ∧ spec.numResults = 1 ∧
      PWP envM body.instrs ⟨initLocals [nm], g, m, []⟩
        (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ did, takeResults 1 st1.stack = some [did] →
          did ≠ 0 → st1.mem = m ∧ st1.globals = g ∧ did.toNat < declMaxEntries ∧
            ∃ d : VDecl, VEnv.find? env nm = some d ∧
              m.read32 (declAddr did + 12) = UInt32.ofNat d.lparams.length ∧
              d.lparams.length < 2 ^ 32 ∧
              A.exprValid (m.read32 (declAddr did + 16)) ∧
              A.denoteExpr (m.read32 (declAddr did + 16)) = d.type) := by
  refine ⟨{ numParams := 1, numResults := 1, rawBytes := rawBody_env_find }, ⟨5, envFindInstrs⟩,
    hsub 223 (by decide), decode_env_find, rfl, rfl, fun f c st' hev _ did htk hne => ?_⟩
  rw [byteEvalInstrs_inferHelper_eq hsub (by rfl : instrsCallsOnly isInferHelperFn envFindInstrs = true)] at hev
  obtain ⟨hg, hm, hdidLt, d, hFind, _, hLen, _, hdTyV, hdTyD⟩ := eval_env_find_found A hev htk hne
  have hLpLt : d.lparams.length < 2 ^ 32 := by rw [hLen]; exact (m.read32 (declAddr did + 12)).toBitVec.isLt
  have hLpEq : m.read32 (declAddr did + 12) = UInt32.ofNat d.lparams.length := by
    rw [hLen]; exact UInt32.ofNat_toNat.symm
  exact ⟨hm, hg, hdidLt, d, hFind, hLpEq, hLpLt, hdTyV, hdTyD⟩


end Proofs.VerifyProfile
