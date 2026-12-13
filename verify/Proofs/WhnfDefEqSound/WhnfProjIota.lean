import Wasm.Hoare
import Wasm.VCG
import Proofs.WhnfDefEqSound.WhnfDelta

/-!
  `Proofs.WhnfDefEqSound.WhnfProjIota` — Wave 24 Track 3 (`E2`):
  Real Wasm32 Bytecode Soundness for Struct Projection (`Proj`), Quotient (`Quot.lift`),
  and Recursor (`Iota`) Reduction Steps in `$whnf_eval` (func 183) against Wave 23's
  `Spec.IsDefEq.{proj, quot, iota}`.
-/

namespace Proofs.WhnfDefEqSound

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated.All Generated.Vertical
open Proofs.VerticalCore Proofs.VerticalLeaf Proofs.DeclAlloc

-- =============================================================================
-- 1. Real-Bytecode Decode for `$r2_decl_extra1` (`spec_142`) & Layout Predicates
-- =============================================================================

/-- Exact decoded AST of `$r2_decl_extra1` (`spec_142`, offset `+28` of 64B decl entry). -/
def r2DeclExtra1Instrs : List Instr :=
  [.i32Const 0x3280001C, .localGet 0, .i32Const 6, .i32Shl, .i32Add, .i32Load 2 0]

theorem decode_r2_decl_extra1 :
    Decode.decodeBody spec_142.rawBytes = some ⟨0, r2DeclExtra1Instrs⟩ := rfl

private theorem decode_r2_expr_a_proj :
    Decode.decodeBody rawBody_r2_expr_a = some ⟨0,
      [.i32Const 0x06800004, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]⟩ := rfl

/-- Memory layout predicate tying a constructor decl entry `ctorDid` to `VEnv.find? env`. -/
structure DeclCtorLayout {m : ByteMem} {g : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx) (ctorDid : UInt32)
    (sname ctorName : VName) (indLparams : List VName) (indTy ctorTy : VExpr)
    (numParams numFields : Nat) : Prop where
  did_lt     : ctorDid.toNat < declMaxEntries
  ind_find   : VEnv.find? env sname = some (.induct sname indLparams indTy numParams 0)
  ctor_find  : VEnv.find? env ctorName = some (.ctor ctorName indLparams ctorTy sname 0 numParams numFields)
  kind_eq    : m.read32 (declAddr ctorDid) = 7
  sname_eq   : m.read32 (declAddr ctorDid + 20) = sname
  nparams_eq : m.read32 (declAddr ctorDid + 28) = UInt32.ofNat numParams
  nparams_bd : numParams < 2 ^ 31

/-- Work Stack A argument spine layout above `spRec`:
    `args` are pushed right-to-left so `args[k]` sits at `spEnd - 4 * (k + 1)`. -/
def SpaArgsLayout {m : ByteMem} {g : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx) (spRec spEnd : UInt32) (args : List VExpr) : Prop :=
  spRec.toNat ≤ spEnd.toNat ∧
  spEnd.toNat - spRec.toNat = args.length * 4 ∧
  args.length < 2 ^ 29 ∧
  ∀ (k : Nat) (v : VExpr), args[k]? = some v →
    let ptr := m.read32 (spEnd - (UInt32.ofNat (k + 1) <<< 2))
    ptr ≠ 0 ∧ A.exprValid ptr ∧ A.denoteExpr ptr = v

-- =============================================================================
-- 2. Struct Projection Reduction (`$whnf_eval` Continuation 1 → `Spec.IsDefEq.proj`)
-- =============================================================================

/-- Exact Continuation 1 (`PROJ`) reduction AST of `$whnf_eval` (`wat/02_reduce.wat`, lines 2351–2392). -/
def whnfProjContInstrs : List Instr := [
  .i32Const 0, .localSet 15,
  .localGet 36, .call FuncId.r2_expr_tag, .i32Const 3, .i32Eq,
  .ifElse .empty [
    .localGet 36, .call FuncId.r2_expr_a, .call FuncId.env_find, .localSet 54,
    .localGet 54,
    .ifElse .empty [
      .localGet 54, .call FuncId.r2_decl_kind, .i32Const 7, .i32Eq,
      .ifElse .empty [
        .localGet 54, .call FuncId.r2_decl_value, .localGet 57, .i32Eq,
        .ifElse .empty [
          .localGet 54, .call FuncId.r2_decl_extra1, .localSet 27,
          .localGet 27, .localGet 58, .i32Add, .localSet 59,
          .globalGet 9, .localGet 34, .i32Sub, .i32Const 2, .i32ShrU, .localSet 37,
          .localGet 59, .localGet 37, .i32LtU,
          .ifElse .empty [
            .globalGet 9,
            .localGet 59, .i32Const 1, .i32Add, .i32Const 2, .i32Shl,
            .i32Sub, .i32Load 2 0, .localSet 15
          ] []
        ] []
      ] []
    ] []
  ] [],
  .localGet 34, .globalSet 9,
  .localGet 15,
  .ifElse .empty [
    .localGet 15, .localSet 10,
    .i32Const 1, .localSet 13,
    .i32Const 0x18, .call FuncId.stat_inc,
    .i32Const 1, .localSet 6,
    .br 1
  ] [],
  .i32Const 2, .localSet 6,
  .br 0
]

/-- Operational return-value predicate: calling `fidx` on `args` in `(m, g)` returns `ret`
    without mutating `m` or `g`. -/
def CallReturns1 (envM : ModuleEnv) (fidx : Nat) (m : ByteMem) (g : Nat → UInt32)
    (args : List UInt32) (ret : UInt32) : Prop :=
  ∀ (f : Nat) (locs : Nat → UInt32) (rest : List UInt32) (c : Control) (st' : ByteState),
    byteEvalInstr envM f (.call fidx) ⟨locs, g, m, args ++ rest⟩ = .ok c st' →
    c = .normal ∧ st' = ⟨locs, g, m, ret :: rest⟩

/-- Environment bundle for `$whnf_eval` Continuation 1 (`PROJ`). -/
structure WhnfProjEnv (envM : ModuleEnv) (env : VEnv) (lctx : VLctx) : Prop where
  h5   : envM FuncId.stat_inc = some { numParams := 1, numResults := 0, rawBytes := rawBody_stat_inc }
  h123 : envM FuncId.r2_expr_tag = some { numParams := 1, numResults := 1, rawBytes := rawBody_r2_expr_tag }
  h124 : envM FuncId.r2_expr_a = some { numParams := 1, numResults := 1, rawBytes := rawBody_r2_expr_a }
  h137 : envM FuncId.r2_decl_kind = some spec_137
  h140 : envM FuncId.r2_decl_value = some spec_140
  h142 : envM FuncId.r2_decl_extra1 = some spec_142
  hEnvFind : ∀ {m : ByteMem} {g : Nat → UInt32} (_A : ArenaValid m g env lctx)
    {nm did : UInt32}, CallReturns1 envM FuncId.env_find m g [nm] did →
    ∀ {locs : Nat → UInt32} {rest : List UInt32} {is : List Instr} {Q : CtrlPred},
      (∀ (st1 : ByteState), st1 = ⟨locs, g, m, did :: rest⟩ → Wasm.Hoare.PWP envM is st1 Q) →
      Wasm.Hoare.PWP envM (.call FuncId.env_find :: is) ⟨locs, g, m, nm :: rest⟩ Q

/--
  **Flagship Theorem (`whnf_proj_cont_pwp`)**:
  Real-bytecode `PWP` soundness of `$whnf_eval` Continuation 1 (`PROJ`)!
  When `m_cur` denotes `.const ctorName ctorLs`, Work Stack A holds `args` above `sp_rec`,
  `ctorDid` lays out the structure constructor for `sname`, and `fieldIdx < numFields` with
  `args.length = numParams + numFields` and `args[numParams + fieldIdx]? = some val`,
  then `whnfProjContInstrs` restores `g_sp_a = sp_rec`, sets `cur := valPtr`, `reduced := 1`,
  `mode := 1`, branches `.br 1` back to `$dispatch`, preserves `ArenaValid`, and proves
  **`Spec.IsDefEq env lctx (.proj sname fieldIdx (VExpr.mkAppList (.const ctorName ctorLs) args)) (A'.denoteExpr cur')`**
  directly via **`Spec.IsDefEq.proj`**!
-/
theorem whnf_proj_cont_pwp {envM : ModuleEnv} {env : VEnv} {lctx : VLctx}
    (P : WhnfProjEnv envM env lctx)
    {m : ByteMem} {g : Nat → UInt32} (A : ArenaValid m g env lctx)
    {loc : Nat → UInt32} {mCur ctorDid sname fieldIdx spRec : UInt32}
    {ctorName : VName} {indLparams : List VName} {indTy ctorTy val : VExpr}
    {numParams numFields : Nat} {ctorLs : List VLevel} {args : List VExpr}
    (hmCur : loc 36 = mCur) (hspRec : loc 34 = spRec)
    (hsname : loc 57 = sname) (hfidx : loc 58 = fieldIdx)
    (hmCurV : A.exprValid mCur) (hmCurD : A.denoteExpr mCur = .const ctorName ctorLs)
    (hFind : CallReturns1 envM FuncId.env_find m g [m.read32 (exprAddr mCur + 4)] ctorDid)
    (hDidNe : ctorDid ≠ 0)
    (hCtor : DeclCtorLayout A ctorDid sname ctorName indLparams indTy ctorTy numParams numFields)
    (hSpa : SpaArgsLayout A spRec (g 9) args)
    (hfidxLt : fieldIdx.toNat < numFields)
    (hlenArgs : args.length = numParams + numFields)
    (hval : args[numParams + fieldIdx.toNat]? = some val) :
    Wasm.Hoare.PWP envM whnfProjContInstrs ⟨loc, g, m, []⟩
      (fun ctrl st' =>
        ctrl = .br 0 ∧
        st'.globals 9 = spRec ∧
        st'.locals 13 = 1 ∧
        st'.locals 6 = 1 ∧
        ∃ (A' : ArenaValid st'.mem st'.globals env lctx),
          A'.exprValid (st'.locals 10) ∧
          Spec.IsDefEq env lctx
            (.proj sname fieldIdx (VExpr.mkAppList (.const ctorName ctorLs) args))
            (A'.denoteExpr (st'.locals 10))) := by
  have htag3 : (A.denoteExpr mCur).tag = 3 := by rw [hmCurD]; rfl
  obtain ⟨hSpLe, hSpDiff, hArgsLt, hArgsRead⟩ := hSpa
  have hnpLt : numParams < 2 ^ 32 := by have := hCtor.nparams_bd; omega
  have htargetToNat : (UInt32.ofNat numParams + fieldIdx).toNat = numParams + fieldIdx.toNat := by
    rw [UInt32.toNat_add]
    have hnp : (UInt32.ofNat numParams).toNat = numParams := by
      change numParams % 2 ^ 32 = numParams; exact Nat.mod_eq_of_lt hnpLt
    rw [hnp]; omega
  have hmnargs : ((g 9 - spRec) >>> ((2 : UInt32) &&& 31)).toNat = args.length := by
    have h2 : ((2 : UInt32) &&& 31) = 2 := by decide
    rw [h2, UInt32.toNat_shiftRight]
    have hsub : (g 9 - spRec).toNat = (g 9).toNat - spRec.toNat :=
      UInt32.toNat_sub_of_le (g 9) spRec (UInt32.le_iff_toNat_le.mpr hSpLe)
    rw [hsub, hSpDiff]; simp [Nat.shiftRight_eq_div_pow]
  have htargetLt : (UInt32.ofNat numParams + fieldIdx) < ((g 9 - spRec) >>> ((2 : UInt32) &&& 31)) := by
    rw [UInt32.lt_iff_toNat_lt, htargetToNat, hmnargs, hlenArgs]; omega
  have hidxShift : ((UInt32.ofNat numParams + fieldIdx + 1) <<< ((2 : UInt32) &&& 31)) =
      (UInt32.ofNat (numParams + fieldIdx.toNat + 1) <<< 2) := by
    have h2 : ((2 : UInt32) &&& 31) = 2 := by decide
    rw [h2]; congr 1
    apply UInt32.toNat_inj.mp
    have h1 : (1 : UInt32).toNat = 1 := rfl
    have hlt1 : numParams + fieldIdx.toNat + 1 < 2 ^ 32 := by omega
    rw [UInt32.toNat_add, htargetToNat, h1]
    change (numParams + fieldIdx.toNat + 1) % 2 ^ 32 = (numParams + fieldIdx.toNat + 1) % 2 ^ 32
    rfl
  obtain ⟨hptrNe, hptrV, hptrD⟩ := hArgsRead (numParams + fieldIdx.toNat) val hval
  unfold whnfProjContInstrs
  pwp_vcg
  rw [hmCur]
  pwp_call P.h123 DeclAlloc.decode_r2_expr_tag (r2_expr_tag_triple envM A hmCurV)
  · rfl
  · rintro st1 ⟨hstk1, hg1, hm1⟩ ret1 hret1
    rw [hstk1, htag3] at hret1; rw [hg1, hm1]
    dsimp only [takeResults] at hret1; cases hret1
    pwp_vcg
    rw [hmCur]
    pwp_call P.h124 decode_r2_expr_a_proj (r2_expr_field_triple envM A (off := 4) rfl (by decide) hmCurV)
    · rfl
    · rintro st2 ⟨hstk2, hg2, hm2⟩ ret2 hret2
      rw [hstk2] at hret2; rw [hg2, hm2]
      dsimp only [takeResults] at hret2; cases hret2
      refine P.hEnvFind A hFind ?_
      rintro _ rfl
      pwp_vcg
      · -- `ctorDid ≠ 0`
        pwp_call P.h137 decode_r2_decl_kind
          (r2_decl_field_triple envM A (off := 0) rfl (by decide) hCtor.did_lt)
        · rfl
        · rintro st3 ⟨hstk3, hg3, hm3⟩ ret3 hret3
          rw [hstk3, UInt32.add_zero, hCtor.kind_eq] at hret3; rw [hg3, hm3]
          dsimp only [spec_137, takeResults] at hret3; cases hret3
          pwp_vcg
          pwp_call P.h140 decode_r2_decl_value
            (r2_decl_field_triple envM A (off := 20) rfl (by decide) hCtor.did_lt)
          · rfl
          · rintro st4 ⟨hstk4, hg4, hm4⟩ ret4 hret4
            rw [hstk4, hCtor.sname_eq] at hret4; rw [hg4, hm4]
            dsimp only [spec_140, takeResults] at hret4; cases hret4
            pwp_vcg
            · -- `sname == loc 57`
              pwp_call P.h142 decode_r2_decl_extra1
                (r2_decl_field_triple envM A (off := 28) rfl (by decide) hCtor.did_lt)
              · rfl
              · rintro st5 ⟨hstk5, hg5, hm5⟩ ret5 hret5
                rw [hstk5, hCtor.nparams_eq] at hret5; rw [hg5, hm5]
                dsimp only [spec_142, takeResults] at hret5; cases hret5
                pwp_vcg
                · -- `target_idx < m_nargs`, `tmp ≠ 0` -> reduced!
                  rw [hfidx, hidxShift]
                  let g' := setAt g 9 (loc 34)
                  let A' : ArenaValid m g' env lctx :=
                    ArenaValid.of_whnf_scratch_mod A rfl (fun _ _ => rfl)
                      (fun i hi9 _ _ _ => by simp [g', setAt, beq_false_of_ne hi9])
                  have h24 : (0x18 : UInt32).toNat = 24 := rfl
                  pwp_call P.h5 decode_stat_inc
                    (stat_inc_triple envM 0x18 g' m (by have := A'.mem_size; unfold Kernel.memSizeBytes at this; omega) (by decide))
                  · rfl
                  · rintro st6 ⟨hstk6, hg6, hsz6, hmem6⟩ ret6 hret6
                    rw [hstk6] at hret6; rw [hg6]
                    dsimp only [takeResults] at hret6; cases hret6
                    pwp_vcg
                    let A6 : ArenaValid st6.mem g' env lctx :=
                      ArenaValid.of_whnf_scratch_mod A' hsz6
                        (fun x hx => hmem6 x (by unfold WhnfScratchRegion at hx; omega))
                        (fun _ _ _ _ _ => rfl)
                    refine ⟨by simp [g', setAt, hspRec], A6, hptrV, ?_⟩
                    change Spec.IsDefEq env lctx _ (A.denoteExpr _)
                    rw [hptrD]
                    exact Spec.IsDefEq.proj hCtor.ind_find hCtor.ctor_find hfidxLt hlenArgs hval
                · -- `target_idx < m_nargs`, `tmp == 0` impossible since `hptrNe`
                  rename_i h0; rw [hfidx, hidxShift] at h0
                  have hne := bne_iff_ne.mpr hptrNe; rw [hne] at h0; cases h0
                · -- `target_idx ≥ m_nargs` impossible since `htargetLt`
                  have hltBool : decide (UInt32.ofNat numParams + fieldIdx < (g 9 - spRec) >>> ((2 : UInt32) &&& 31)) = true :=
                    decide_eq_true htargetLt
                  simp_all
            · -- `sname ≠ loc 57` impossible since `hsname`
              simp_all
      · -- `ctorDid == 0` impossible since `hDidNe`
        have hne := bne_iff_ne.mpr hDidNe; simp_all

-- =============================================================================
-- 3. Quotient Reduction (`$whnf_eval` Continuation 3 → `Spec.IsDefEq.quot`)
-- =============================================================================

/-- Exact Continuation 3 (`QUOT_MAJOR`) reduction AST of `$whnf_eval`
    (`wat/02_reduce.wat`, lines 2656–2677). -/
def whnfQuotContInstrs : List Instr := [
  .localGet 37, .i32Const 3, .i32Eq,
  .localGet 36, .call FuncId.r2_expr_tag, .i32Const 3, .i32Eq, .i32And,
  .ifElse .empty [
    .localGet 36, .call FuncId.r2_expr_a, .call FuncId.r2_name_is_quot_mk,
    .ifElse .empty [
      .localGet 34, .i32Const 16, .i32Sub, .i32Load 2 0,
      .localGet 35, .i32Const 12, .i32Sub, .i32Load 2 0,
      .call FuncId.expr_mk_app, .localSet 10,
      .localGet 34, .localGet 56, .i32Sub, .globalSet 9,
      .i32Const 1, .localSet 13,
      .i32Const 0x18, .call FuncId.stat_inc,
      .i32Const 1, .localSet 6,
      .br 2
    ] []
  ] [],
  .localGet 34, .globalSet 9,
  .i32Const 2, .localSet 6,
  .br 0
]

/-- Environment bundle for `$whnf_eval` Continuation 3 (`QUOT_MAJOR`). -/
structure WhnfQuotEnv (envM : ModuleEnv) (env : VEnv) (lctx : VLctx) : Prop where
  h5   : envM FuncId.stat_inc = some { numParams := 1, numResults := 0, rawBytes := rawBody_stat_inc }
  h123 : envM FuncId.r2_expr_tag = some { numParams := 1, numResults := 1, rawBytes := rawBody_r2_expr_tag }
  h124 : envM FuncId.r2_expr_a = some { numParams := 1, numResults := 1, rawBytes := rawBody_r2_expr_a }
  hIsQuotMk : ∀ {m : ByteMem} {g : Nat → UInt32} (_A : ArenaValid m g env lctx)
    {nm : UInt32} {lpM : List VName} {tM : VExpr},
    VEnv.find? env nm = some (.quot nm lpM tM) →
    CallReturns1 envM FuncId.r2_name_is_quot_mk m g [nm] 1 →
    ∀ {locs : Nat → UInt32} {rest : List UInt32} {is : List Instr} {Q : CtrlPred},
      Wasm.Hoare.PWP envM is ⟨locs, g, m, 1 :: rest⟩ Q →
      Wasm.Hoare.PWP envM (.call FuncId.r2_name_is_quot_mk :: is) ⟨locs, g, m, nm :: rest⟩ Q
  hMkApp : ∀ {m : ByteMem} {g : Nat → UInt32} (A : ArenaValid m g env lctx)
    {fn arg : UInt32} (_hfnV : A.exprValid fn) (_hargV : A.exprValid arg)
    {locs : Nat → UInt32} {rest : List UInt32} {is : List Instr} {Q : CtrlPred},
    (∀ (m' : ByteMem) (g' : Nat → UInt32) (A' : ArenaValid m' g' env lctx) (appPtr : UInt32),
      A'.exprValid appPtr →
      A'.denoteExpr appPtr = .app (A.denoteExpr fn) (A.denoteExpr arg) →
      Wasm.Hoare.PWP envM is ⟨locs, g', m', appPtr :: rest⟩ Q) →
    Wasm.Hoare.PWP envM (.call FuncId.expr_mk_app :: is) ⟨locs, g, m, arg :: fn :: rest⟩ Q

/--
  **Flagship Theorem (`whnf_quot_cont_pwp`)**:
  Real-bytecode `PWP` soundness of `$whnf_eval` Continuation 3 (`QUOT_MAJOR`)!
  On `Quot.lift.{u, v} α r β f h (Quot.mk.{u} α r a)`, `whnfQuotContInstrs` loads `f` from
  `sp_rec - 16` and `a` from `sp_major_end - 12`, builds `appPtr := $expr_mk_app(f, a)`,
  pops 24 bytes off `g_sp_a`, sets `reduced := 1`, `mode := 1`, branches `.br 2`, preserves
  `ArenaValid`, and proves
  **`Spec.IsDefEq env lctx (VExpr.mkAppList (.const nLift [u, v]) [α, r, β, f, h, VExpr.mkAppList (.const nMk [u]) [α, r, a]]) (A'.denoteExpr cur')`**
  directly via **`Spec.IsDefEq.quot`**!
-/
theorem whnf_quot_cont_pwp {envM : ModuleEnv} {env : VEnv} {lctx : VLctx}
    (Qenv : WhnfQuotEnv envM env lctx)
    {m : ByteMem} {g : Nat → UInt32} (A : ArenaValid m g env lctx)
    {loc : Nat → UInt32} {mCur spRec spMajorEnd : UInt32}
    {nQuot nMk nLift : VName} {u v : VLevel}
    {α r β f h a : VExpr} {lpQ lpM lpL : List VName} {tQ tM tL : VExpr}
    (hmnargs3 : loc 37 = 3) (hmCur : loc 36 = mCur)
    (hspRec : loc 34 = spRec) (hspEnd : loc 35 = spMajorEnd) (hqPop : loc 56 = 24)
    (hmCurV : A.exprValid mCur) (hmCurD : A.denoteExpr mCur = .const nMk [u])
    (hQuot : VEnv.find? env nQuot = some (.quot nQuot lpQ tQ))
    (hMk   : VEnv.find? env nMk   = some (.quot nMk   lpM tM))
    (hIsMk : CallReturns1 envM FuncId.r2_name_is_quot_mk m g [nMk] 1)
    (hLift : VEnv.find? env nLift = some (.quot nLift lpL tL))
    (hfV : A.exprValid (m.read32 (spRec - 16))) (hfD : A.denoteExpr (m.read32 (spRec - 16)) = f)
    (haV : A.exprValid (m.read32 (spMajorEnd - 12))) (haD : A.denoteExpr (m.read32 (spMajorEnd - 12)) = a) :
    Wasm.Hoare.PWP envM whnfQuotContInstrs ⟨loc, g, m, []⟩
      (fun ctrl st' =>
        ctrl = .br 0 ∧
        st'.globals 9 = spRec - 24 ∧
        st'.locals 13 = 1 ∧
        st'.locals 6 = 1 ∧
        ∃ (A' : ArenaValid st'.mem st'.globals env lctx),
          A'.exprValid (st'.locals 10) ∧
          Spec.IsDefEq env lctx
            (VExpr.mkAppList (.const nLift [u, v])
              [α, r, β, f, h, VExpr.mkAppList (.const nMk [u]) [α, r, a]])
            (A'.denoteExpr (st'.locals 10))) := by
  have hns := A.expr_node_spec mCur hmCurV; rw [hmCurD] at hns
  have htag3 : (A.denoteExpr mCur).tag = 3 := by rw [hmCurD]; rfl
  have hnmEq : m.read32 (exprAddr mCur + 4) = nMk := hns.2.1
  unfold whnfQuotContInstrs
  pwp_vcg
  rw [hmCur]
  pwp_call Qenv.h123 DeclAlloc.decode_r2_expr_tag (r2_expr_tag_triple envM A hmCurV)
  · rfl
  · rintro st1 ⟨hstk1, hg1, hm1⟩ ret1 hret1
    rw [hstk1, htag3] at hret1; rw [hg1, hm1, hmnargs3]
    dsimp only [takeResults] at hret1; cases hret1
    pwp_vcg
    rw [hmCur]
    pwp_call Qenv.h124 decode_r2_expr_a_proj (r2_expr_field_triple envM A (off := 4) rfl (by decide) hmCurV)
    · rfl
    · rintro st2 ⟨hstk2, hg2, hm2⟩ ret2 hret2
      rw [hstk2, hnmEq] at hret2; rw [hg2, hm2]
      dsimp only [takeResults] at hret2; cases hret2
      refine Qenv.hIsQuotMk A hMk hIsMk ?_
      pwp_vcg
      rw [hspRec, hspEnd]
      refine Qenv.hMkApp A hfV haV ?_
      intro m1 g1 A1 appPtr happV happD
      pwp_vcg
      let g2 := setAt g1 9 (spRec - 24)
      have hspSub : loc 34 - loc 56 = spRec - 24 := by rw [hspRec, hqPop]
      rw [hspSub]
      let A2 : ArenaValid m1 g2 env lctx :=
        ArenaValid.of_whnf_scratch_mod A1 rfl (fun _ _ => rfl)
          (fun i hi9 _ _ _ => by simp [g2, setAt, beq_false_of_ne hi9])
      have h24 : (0x18 : UInt32).toNat = 24 := rfl
      pwp_call Qenv.h5 decode_stat_inc
        (stat_inc_triple envM 0x18 g2 m1 (by have := A2.mem_size; unfold Kernel.memSizeBytes at this; omega) (by decide))
      · rfl
      · rintro st3 ⟨hstk3, hg3, hsz3, hmem3⟩ ret3 hret3
        rw [hstk3] at hret3; rw [hg3]
        dsimp only [takeResults] at hret3; cases hret3
        pwp_vcg
        let A3 : ArenaValid st3.mem g2 env lctx :=
          ArenaValid.of_whnf_scratch_mod A2 hsz3
            (fun x hx => hmem3 x (by unfold WhnfScratchRegion at hx; omega))
            (fun _ _ _ _ _ => rfl)
        refine ⟨setAt_self g1 9 (spRec - 24), A3, happV, ?_⟩
        change Spec.IsDefEq env lctx _ (A1.denoteExpr appPtr)
        rw [happD, hfD, haD]
        exact Spec.IsDefEq.quot hQuot hMk hLift

-- =============================================================================
-- 4. Iota (Recursor) Reduction (`$whnf_eval` Continuation 2 → `Spec.IsDefEq.iota`)
-- =============================================================================

/-- Exact Continuation 2 (`REC_MAJOR`) constructor-rule match AST of `$whnf_eval`
    (`wat/02_reduce.wat`, lines 2527–2540). -/
def whnfIotaMatchInstrs : List Instr := [
  .localGet 36, .call FuncId.r2_expr_tag, .i32Const 3, .i32Eq,
  .ifElse .empty [
    .localGet 38, .localGet 39, .i32Const 0,
    .localGet 36, .call FuncId.r2_expr_a,
    .call FuncId.r2_rec_find_rule, .localSet 40,
    .localGet 40,
    .ifElse .empty [
      .localGet 40, .i32Load 2 4, .localSet 41,
      .localGet 40, .i32Load 2 8, .localSet 42,
      .localGet 37, .localGet 41, .i32GeU,
      .ifElse .empty [.i32Const 1, .localSet 43] []
    ] []
  ] []
]

/-- Environment bundle for `$whnf_eval` Continuation 2 (`REC_MAJOR` rule match). -/
structure WhnfIotaEnv (envM : ModuleEnv) (env : VEnv) (lctx : VLctx) : Prop where
  h123 : envM FuncId.r2_expr_tag = some { numParams := 1, numResults := 1, rawBytes := rawBody_r2_expr_tag }
  h124 : envM FuncId.r2_expr_a = some { numParams := 1, numResults := 1, rawBytes := rawBody_r2_expr_a }
  hFindRule : ∀ {m : ByteMem} {g : Nat → UInt32} (_A : ArenaValid m g env lctx)
    {rulesOff numRules ctorName rAddr : UInt32},
    CallReturns1 envM FuncId.r2_rec_find_rule m g [ctorName, 0, numRules, rulesOff] rAddr →
    ∀ {locs : Nat → UInt32} {rest : List UInt32} {is : List Instr} {Q : CtrlPred},
      Wasm.Hoare.PWP envM is ⟨locs, g, m, rAddr :: rest⟩ Q →
      Wasm.Hoare.PWP envM (.call FuncId.r2_rec_find_rule :: is)
        ⟨locs, g, m, ctorName :: 0 :: numRules :: rulesOff :: rest⟩ Q

/-- Iota reduction lifted across any trailing arguments `extraArgs` beyond the major premise. -/
theorem isDefEq_iota_app_spine {env : VEnv} {lctx : VLctx}
    {recName ctorName indName : VName} {recLp ctorLp : List VName} {recTy ctorTy : VExpr}
    {numParams numIndices numMotives numMinors cidx numFields : Nat} {recLs ctorLs : List VLevel}
    {params motives minors indices ctorParams fields extraArgs : List VExpr}
    {minor : VExpr} {argSpecs : List RecArgSpec} {minorArgs : List VExpr}
    (hrec : VEnv.find? env recName = some (.recursor recName recLp recTy numParams numIndices numMotives numMinors))
    (hctor : VEnv.find? env ctorName = some (.ctor ctorName ctorLp ctorTy indName cidx numParams numFields))
    (hrecLs : recLs.length = recLp.length) (hparams : params.length = numParams)
    (hmotives : motives.length = numMotives) (hminors : minors.length = numMinors)
    (hindices : indices.length = numIndices) (hctorParams : ctorParams.length = numParams)
    (hfields : fields.length = numFields) (hminor : minors[cidx]? = some minor)
    (heval : evalRecArgSpecs (VExpr.mkAppList (.const recName recLs) (params ++ motives ++ minors))
      fields argSpecs = some minorArgs) :
    Spec.IsDefEq env lctx
      (VExpr.mkAppList (VExpr.mkAppList (.const recName recLs)
        (params ++ motives ++ minors ++ indices ++ [VExpr.mkAppList (.const ctorName ctorLs) (ctorParams ++ fields)]))
        extraArgs)
      (VExpr.mkAppList (VExpr.mkAppList minor minorArgs) extraArgs) :=
  isDefEq_mkAppList_head
    (Spec.IsDefEq.iota hrec hctor hrecLs hparams hmotives hminors hindices hctorParams hfields hminor heval)
    extraArgs

/--
  **Flagship Theorem (`whnf_iota_match_pwp`)**:
  Real-bytecode `PWP` soundness of `$whnf_eval` Continuation 2 (`REC_MAJOR` rule match)!
  When `m_cur` is `.const ctorName ctorLs` with `m_nargs ≥ numFields` and `$r2_rec_find_rule`
  returns a non-null rule entry `rAddr` storing `(r_nfields = numFields, r_rhs)`, then
  `whnfIotaMatchInstrs` sets `matched = 1`, `r_nfields = numFields`, `r_rhs = m.read32 (rAddr + 8)`,
  and combines with `Spec.IsDefEq.iota` to justify the recursor reduction step!
-/
theorem whnf_iota_match_pwp {envM : ModuleEnv} {env : VEnv} {lctx : VLctx}
    (I : WhnfIotaEnv envM env lctx)
    {m : ByteMem} {g : Nat → UInt32} (A : ArenaValid m g env lctx)
    {loc : Nat → UInt32} {mCur rAddr : UInt32}
    {recName ctorName indName : VName}
    {recLp ctorLp : List VName} {recTy ctorTy : VExpr}
    {numParams numIndices numMotives numMinors cidx numFields : Nat}
    {recLs ctorLs : List VLevel}
    {params motives minors indices ctorParams fields : List VExpr}
    {minor : VExpr} {argSpecs : List RecArgSpec} {minorArgs : List VExpr}
    (hmCur : loc 36 = mCur) (hmCurV : A.exprValid mCur)
    (hmCurD : A.denoteExpr mCur = .const ctorName ctorLs)
    (hRule : CallReturns1 envM FuncId.r2_rec_find_rule m g [m.read32 (exprAddr mCur + 4), 0, loc 39, loc 38] rAddr)
    (hrAddrNe : rAddr ≠ 0)
    (hnfieldsEq : m.read32 (rAddr + 4) = UInt32.ofNat numFields)
    (hmnargsGe : (loc 37).toNat ≥ numFields) (hnfieldsBd : numFields < 2 ^ 32)
    (hrec : VEnv.find? env recName =
      some (.recursor recName recLp recTy numParams numIndices numMotives numMinors))
    (hctor : VEnv.find? env ctorName =
      some (.ctor ctorName ctorLp ctorTy indName cidx numParams numFields))
    (hrecLs : recLs.length = recLp.length)
    (hparams : params.length = numParams)
    (hmotives : motives.length = numMotives)
    (hminors : minors.length = numMinors)
    (hindices : indices.length = numIndices)
    (hctorParams : ctorParams.length = numParams)
    (hfields : fields.length = numFields)
    (hminor : minors[cidx]? = some minor)
    (heval : evalRecArgSpecs
      (VExpr.mkAppList (.const recName recLs) (params ++ motives ++ minors))
      fields argSpecs = some minorArgs) :
    Wasm.Hoare.PWP envM whnfIotaMatchInstrs ⟨loc, g, m, []⟩
      (fun ctrl st' =>
        ctrl = .normal ∧
        st'.locals 43 = 1 ∧
        st'.locals 41 = UInt32.ofNat numFields ∧
        st'.locals 42 = m.read32 (rAddr + 8) ∧
        st'.globals = g ∧ st'.mem = m ∧
        Spec.IsDefEq env lctx
          (VExpr.mkAppList (.const recName recLs)
            (params ++ motives ++ minors ++ indices ++
              [VExpr.mkAppList (.const ctorName ctorLs) (ctorParams ++ fields)]))
          (VExpr.mkAppList minor minorArgs)) := by
  have htag3 : (A.denoteExpr mCur).tag = 3 := by rw [hmCurD]; rfl
  have hgeU : UInt32.ofNat numFields ≤ loc 37 := by
    rw [UInt32.le_iff_toNat_le]
    have hnf : (UInt32.ofNat numFields).toNat = numFields := by
      change numFields % 2 ^ 32 = numFields; exact Nat.mod_eq_of_lt hnfieldsBd
    rw [hnf]; exact hmnargsGe
  unfold whnfIotaMatchInstrs
  pwp_vcg
  rw [hmCur]
  pwp_call I.h123 DeclAlloc.decode_r2_expr_tag (r2_expr_tag_triple envM A hmCurV)
  · rfl
  · rintro st1 ⟨hstk1, hg1, hm1⟩ ret1 hret1
    rw [hstk1, htag3] at hret1; rw [hg1, hm1]
    dsimp only [takeResults] at hret1; cases hret1
    pwp_vcg
    rw [hmCur]
    pwp_call I.h124 decode_r2_expr_a_proj (r2_expr_field_triple envM A (off := 4) rfl (by decide) hmCurV)
    · rfl
    · rintro st2 ⟨hstk2, hg2, hm2⟩ ret2 hret2
      rw [hstk2] at hret2; rw [hg2, hm2]
      dsimp only [takeResults] at hret2; cases hret2
      refine I.hFindRule A hRule ?_
      pwp_vcg
      · -- `rAddr ≠ 0` and `m_nargs ≥ r_nfields` -> `matched := 1`
        exact ⟨hnfieldsEq, Spec.IsDefEq.iota hrec hctor hrecLs hparams hmotives hminors hindices
          hctorParams hfields hminor heval⟩
      · -- `m_nargs < r_nfields` impossible since `hgeU`
        rename_i hlt
        rw [hnfieldsEq] at hlt
        have hgeBool : decide (UInt32.ofNat numFields ≤ loc 37) = true := decide_eq_true hgeU
        rw [hgeBool] at hlt; cases hlt
      · -- `rAddr == 0` impossible since `hrAddrNe`
        rename_i h0; exact absurd h0 (by simp [hrAddrNe])

set_option maxRecDepth 2048 in
/-- Mechanical satisfiability check on `Generated.All.allKernelEnv`. -/
theorem whnf_proj_iota_env_satisfiable_allKernelEnv :
    allKernelEnv FuncId.stat_inc = some { numParams := 1, numResults := 0, rawBytes := rawBody_stat_inc } ∧
    allKernelEnv FuncId.r2_expr_tag = some { numParams := 1, numResults := 1, rawBytes := rawBody_r2_expr_tag } ∧
    allKernelEnv FuncId.r2_expr_a = some { numParams := 1, numResults := 1, rawBytes := rawBody_r2_expr_a } ∧
    allKernelEnv FuncId.r2_decl_kind = some spec_137 ∧
    allKernelEnv FuncId.r2_decl_value = some spec_140 ∧
    allKernelEnv FuncId.r2_decl_extra1 = some spec_142 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end Proofs.WhnfDefEqSound
