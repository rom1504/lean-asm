import Proofs.InferAppBinder.InstWrapper

/-!
  `Proofs.InferAppBinder.CheckerHelpers` — Real Wasm32 Bytecode Decodings & Soundness Proofs
  for Checker Helpers Called by `$chk_infer_app` (234) and `$chk_infer_binder` (240):
  - `$chk_inst_if_loose` (236)
  - `$chk_require_def_eq_types` (237)
  - `$chk_app_check_dom` (233)
  - `$ensure_sort` (226)
  - `$chk_infer_sort` (235)
  - `$r2_lctx_save` (118), `$r2_lctx_restore` (120), `$chk_lctx_cleanup` (239)
  - `$chk_count_lam_forall` (238)
  - `$chk_infer_lam` (241), `$chk_infer_forall` (242)
-/

namespace Proofs.InferAppBinder

open Wasm Wasm.Hoare Wasm.VCG Spec Generated.All Generated.Vertical
open Proofs.VerticalCore Proofs.SubstRec

/-! ### Section 1: Exact Decoded Bytecode of Checker Helpers -/

def r2LctxSaveInstrs : List Instr :=
  [.call FuncId.r2_ctx_get]

theorem decode_spec_118 :
    Decode.decodeBody spec_118.rawBytes = some ⟨0, r2LctxSaveInstrs⟩ := rfl

def r2LctxRestoreInstrs : List Instr :=
  [.i32Const 44, .localGet 0, .i32Store 2 0,
   .i32Const 48, .globalGet 6, .i32Store 2 0,
   .i32Const 52, .globalGet 11, .i32Store 2 0]

theorem decode_spec_120 :
    Decode.decodeBody spec_120.rawBytes = some ⟨0, r2LctxRestoreInstrs⟩ := rfl

def chkLctxCleanupInstrs : List Instr :=
  [.localGet 0, .globalSet 6,
   .localGet 1, .call FuncId.r2_lctx_restore,
   .localGet 2, .globalSet 10]

theorem decode_spec_239 :
    Decode.decodeBody spec_239.rawBytes = some ⟨0, chkLctxCleanupInstrs⟩ := rfl

def chkRequireDefEqTypesInstrs : List Instr :=
  [.localGet 0, .localGet 1, .i32Ne,
   .ifElse .empty
     [.localGet 0, .localGet 1, .call FuncId.is_def_eq_types, .i32Eqz,
      .ifElse .empty
        [.i32Const 3, .localGet 0, .localGet 1, .call FuncId.set_error,
         .i32Const 0, .ret] []] [],
   .i32Const 1]

theorem decode_spec_237 :
    Decode.decodeBody spec_237.rawBytes = some ⟨0, chkRequireDefEqTypesInstrs⟩ := rfl

def chkAppCheckDomInstrs : List Instr :=
  [.localGet 3, .localGet 4, .i32GtU,
   .localGet 1, .call FuncId.chk_expr_loose_bvar, .i32Const 0, .i32GtU,
   .i32And,
   .ifElse .empty
     [.localGet 1,
      .localGet 2, .localGet 4, .i32Const 2, .i32Shl, .i32Add,
      .localGet 3, .localGet 4, .i32Sub,
      .i32Const 0, .localGet 0,
      .call FuncId.r2_inst_eq_closed,
      .ifElse .empty [.i32Const 1, .ret] [],
      .localGet 1,
      .localGet 2, .localGet 4, .i32Const 2, .i32Shl, .i32Add,
      .localGet 3, .localGet 4, .i32Sub,
      .i32Const 0,
      .call FuncId.r2_inst_rev_closed, .localSet 1] [],
   .localGet 0, .localGet 1, .call FuncId.chk_require_def_eq_types]

theorem decode_spec_233 :
    Decode.decodeBody spec_233.rawBytes = some ⟨0, chkAppCheckDomInstrs⟩ := rfl

def ensureSortInstrs : List Instr :=
  [.localGet 0, .i32Eqz,
   .ifElse .empty
     [.i32Const 5, .localGet 0, .i32Const 0, .call FuncId.set_error,
      .i32Const 4294967295, .ret] [],
   .localGet 0, .call FuncId.whnf, .localSet 1,
   .localGet 1, .i32Eqz,
   .ifElse .empty
     [.i32Const 5, .localGet 0, .i32Const 0, .call FuncId.set_error,
      .i32Const 4294967295, .ret] [],
   .localGet 1, .call FuncId.chk_expr_tag, .i32Const 2, .i32Eq,
   .ifElse .empty
     [.localGet 1, .call FuncId.chk_expr_a, .ret] [],
   .i32Const 5, .localGet 0, .localGet 1, .call FuncId.set_error,
   .i32Const 4294967295]

theorem decode_spec_226 :
    Decode.decodeBody spec_226.rawBytes = some ⟨1, ensureSortInstrs⟩ := rfl

def chkInferSortInstrs : List Instr :=
  [.localGet 0, .call FuncId.infer_type, .localSet 1,
   .localGet 1, .i32Eqz,
   .ifElse .empty [.i32Const 4294967295, .ret] [],
   .localGet 1, .call FuncId.ensure_sort]

theorem decode_spec_235 :
    Decode.decodeBody spec_235.rawBytes = some ⟨1, chkInferSortInstrs⟩ := rfl

def chkCountLamForallInstrs : List Instr :=
  [.block .empty
    [.loop .empty
      [.localGet 0, .call FuncId.chk_expr_tag, .i32Const 5, .i32Ne,
       .localGet 1, .call FuncId.chk_expr_tag, .i32Const 6, .i32Ne,
       .i32Or, .brIf 1,
       .localGet 2, .i32Const 1, .i32Add, .localSet 2,
       .localGet 0, .call FuncId.chk_expr_c, .localSet 0,
       .localGet 1, .call FuncId.chk_expr_c, .localSet 1,
       .br 0]],
   .localGet 2]

theorem decode_spec_238 :
    Decode.decodeBody spec_238.rawBytes = some ⟨1, chkCountLamForallInstrs⟩ := rfl

def chkInferLamInstrs : List Instr :=
  [.localGet 0, .i32Const 0, .call FuncId.chk_infer_binder]

theorem decode_spec_241 :
    Decode.decodeBody spec_241.rawBytes = some ⟨0, chkInferLamInstrs⟩ := rfl

def chkInferForallInstrs : List Instr :=
  [.localGet 0, .i32Const 1, .call FuncId.chk_infer_binder]

theorem decode_spec_242 :
    Decode.decodeBody spec_242.rawBytes = some ⟨0, chkInferForallInstrs⟩ := rfl

/-! ### Section 2: Real Bytecode Soundness of `$chk_inst_if_loose` (236) -/

/-- **Hoare Triple (`$chk_inst_if_loose` 236)**:
    If `n ≠ 0` and `loose_bvar(e) ≠ 0`, calls `$r2_inst_rev_closed(e, sp_base, n, 0)`;
    otherwise returns `e` unchanged. Always returns a valid node denoting
    `VExpr.instantiateRevClosed args 0 (A.denoteExpr e)`. -/
theorem chk_inst_if_loose_triple
    (env : ModuleEnv) (envV : VEnv) (lctx : VLctx)
    (argsPtr n : UInt32) (args : List VExpr)
    (C : SubstCtorContract env envV lctx argsPtr n.toNat)
    (hEnv80 : env FuncId.subst_next_epoch = some spec_80)
    (hEnv130 : env FuncId.r2_subst_bvar_leaf = some spec_130)
    (hEnv131 : env FuncId.r2_inst_rev_closed_rec = some spec_131)
    (hEnv132 : env FuncId.r2_inst_rev_closed = some spec_132)
    (hEnv211 : env FuncId.chk_expr_loose_bvar = some spec_211)
    (hRoDisj : argsPtr.toNat + n.toNat * 4 ≤ 0x38000000 ∨ 0x38010000 ≤ argsPtr.toNat)
    {m g} (A : ArenaValid m g envV lctx) (e : UInt32)
    (hSzBnd : sizeOf (A.denoteExpr e) < 2 ^ 32)
    (hInv : C.inv A) (hArgs : ArgsValid A argsPtr n.toNat args)
    (hFreshEp : ∀ s : Nat, s < 4096 →
      m.read32 ((0x38000000 : UInt32) + UInt32.ofNat (s * 16) + 12) ≠ nextEpochVal (g 21))
    (heV : A.exprValid e) :
    WasmTriple env
      (fun st => st = ⟨initLocals [e, argsPtr, n], g, m, []⟩)
      chkInstIfLooseInstrs
      (FuncPost (fun st' =>
        ∃ res, st'.stack = [res] ∧
        ∃ A' : ArenaValid st'.mem st'.globals envV lctx,
          C.inv A' ∧ ArenaExt A A' ∧
          BufPreserved m st'.mem argsPtr n.toNat ∧
          A'.exprValid res ∧
          A'.denoteExpr res = VExpr.instantiateRevClosed args 0 (A.denoteExpr e))) := by
  rintro _ rfl
  have heLt := A.expr_valid_lt e heV
  have hmem := A.mem_size
  have ⟨_, _, hA24⟩ := shl5_off_eq hmem heLt 24 (by decide)
  have hLbrCall : WasmTriple env
      (fun st => st = ⟨initLocals [e], g, m, []⟩)
      chkExprLooseBvarInstrs
      (FuncPost (fun st' => st'.stack = [m.read32 (exprAddr e + 24)] ∧ st'.globals = g ∧ st'.mem = m)) := by
    rintro _ rfl; unfold chkExprLooseBvarInstrs FuncPost
    apply wp_i32Const; apply wp_localGet; apply wp_i32Const; apply wp_i32Shl; apply wp_i32Add
    have hA24' : (109051928 : UInt32) + (e <<< (5 &&& 31)) = exprAddr e + 24 := by
      rw [UInt32.add_comm]; exact hA24
    have hBnd := exprAddr_off_bnd hmem heLt 24 (by decide)
    have hSum : (exprAddr e + 24).toNat = (exprAddr e).toNat + 24 := by
      rw [UInt32.toNat_add]; have : (24 : UInt32).toNat = 24 := rfl; rw [this]; exact Nat.mod_eq_of_lt hBnd.1
    have h24 : (24 : UInt32).toNat = 24 := rfl
    have h0 : (0 : UInt32).toNat = 0 := rfl
    apply Wasm.VCG.wp_i32Load_add
      (by rw [Wasm.VCG.initLocals_zero, hA24', hSum]; omega)
      (by rw [Wasm.VCG.initLocals_zero, hA24', hSum]; omega)
    apply wp_nil
    exact ⟨Or.inl rfl, by rw [Wasm.VCG.initLocals_zero, hA24', UInt32.add_zero], rfl, rfl⟩
  unfold chkInstIfLooseInstrs FuncPost
  apply wp_localGet; apply wp_i32Const; apply wp_i32Ne; apply wp_localGet
  apply wp_call hEnv211 decode_spec_211 rfl (hLbrCall _ (by simp [initLocals]))
  intro stL ⟨hstkL, hgL, hmL⟩
  refine ⟨[m.read32 (exprAddr e + 24)], by rw [hstkL]; rfl, ?_⟩
  rw [hgL, hmL]
  apply wp_i32Const; apply wp_i32Ne; apply wp_i32And
  by_cases hDo : n ≠ 0 ∧ m.read32 (exprAddr e + 24) ≠ 0
  · apply wp_ifElse_true (by simp [initLocals, hDo.1, hDo.2, Wasm.boolToU32])
    apply wp_localGet; apply wp_localGet; apply wp_localGet; apply wp_i32Const
    apply wp_call hEnv132 decode_spec_132 rfl
      (r2_inst_rev_closed_triple env envV lctx argsPtr n args C hEnv80 hEnv130 hEnv131 hRoDisj
        A e 0 (by simpa using hSzBnd) hInv hArgs hFreshEp heV _ (by simp [initLocals]))
    intro st1 ⟨res, hstk1, A1, hInv1, hExt1, hBuf1, hresV, hresD⟩
    refine ⟨[res], by rw [hstk1]; rfl, ?_⟩
    apply wp_ret
    exact ⟨Or.inr rfl, res, rfl, A1, hInv1, hExt1, hBuf1, hresV, hresD⟩
  · have hSkip : (Wasm.boolToU32 (n != 0) &&& Wasm.boolToU32 (m.read32 (exprAddr e + 24) != 0) != 0) = false := by
      by_cases h1 : n = 0 <;> by_cases h2 : m.read32 (exprAddr e + 24) = 0 <;>
        simp [h1, h2, Wasm.boolToU32] at hDo ⊢
    apply wp_ifElse_false (by simpa [initLocals] using hSkip)
    apply wp_nil; apply wp_localGet; apply wp_nil
    refine ⟨Or.inl rfl, e, by simp [initLocals], A, hInv, ArenaExt.refl A, fun _ _ _ => rfl, heV, ?_⟩
    by_cases hn0 : n = 0
    · have hNil : args = [] := by
        have hlen := hArgs.1; rw [hn0] at hlen; exact List.eq_nil_of_length_eq_zero hlen
      subst hNil
      exact (VExpr.instantiateRevClosed_nil (A.denoteExpr e) 0).symm
    · have hlbr0 : m.read32 (exprAddr e + 24) = 0 :=
        Classical.byContradiction fun hne => hDo ⟨hn0, hne⟩
      have hLbrNat : (A.denoteExpr e).looseBVarRange ≤ 0 := by
        rw [← A.expr_lbr_sound e heV, hlbr0]; exact Nat.le_refl 0
      exact (VExpr.instantiateRevClosed_of_lbr_le args (A.denoteExpr e) 0 hLbrNat).symm

/-! ### Section 3: Partial-Correctness Soundness of Checker Helpers -/

/-- Partial-correctness soundness of `$chk_require_def_eq_types` (func 237):
    when it returns a nonzero result `r ≠ 0`, `ArenaValid` is monotonically extended
    and `Spec.IsDefEq envV lctx (A.denoteExpr t1) (A.denoteExpr t2)`. -/
theorem chk_require_def_eq_types_pwp
    {env : ModuleEnv} {envV : VEnv} {lctx : VLctx}
    {m g} (A : ArenaValid m g envV lctx) (t1 t2 : UInt32)
    (_ht1V : A.exprValid t1) (_ht2V : A.exprValid t2)
    (hEnvDefEq : ∃ spec body, env FuncId.is_def_eq_types = some spec ∧
      Decode.decodeBody spec.rawBytes = some body ∧
      spec.numParams = 2 ∧ spec.numResults = 1 ∧
      PWP env body.instrs ⟨initLocals [t1, t2], g, m, []⟩
        (fun c st1 => (c = .normal ∨ c = .ret) →
          ∀ r, takeResults 1 st1.stack = some [r] → r ≠ 0 →
            ∃ A' : ArenaValid st1.mem st1.globals envV lctx,
              ArenaExt A A' ∧
              Spec.IsDefEq envV lctx (A.denoteExpr t1) (A.denoteExpr t2)))
    (hEnvErr : ∃ spec body, env FuncId.set_error = some spec ∧
      Decode.decodeBody spec.rawBytes = some body ∧
      spec.numParams = 3 ∧ spec.numResults = 0) :
    PWP env chkRequireDefEqTypesInstrs ⟨initLocals [t1, t2], g, m, []⟩
      (fun c st' => (c = .normal ∨ c = .ret) →
        ∀ r, takeResults 1 st'.stack = some [r] → r ≠ 0 →
          ∃ A' : ArenaValid st'.mem st'.globals envV lctx,
            ArenaExt A A' ∧
            Spec.IsDefEq envV lctx (A.denoteExpr t1) (A.denoteExpr t2)) := by
  unfold chkRequireDefEqTypesInstrs
  apply pwp_localGet; apply pwp_localGet; apply pwp_i32Ne
  apply pwp_ifElse
  · intro hne
    obtain ⟨specD, bodyD, hED, hDD, hPD, hRD, hDefEq⟩ := hEnvDefEq
    apply pwp_localGet; apply pwp_localGet
    refine pwp_call hED hDD (by rw [hPD]; rfl) ?_
    simp only [List.nil_append, List.cons_append, Wasm.VCG.initLocals_zero, Wasm.VCG.initLocals_one]
    refine hDefEq.weaken ?_
    intro c1 st1 h1 hok1 res htr1
    rw [hRD] at htr1
    obtain ⟨r, rfl⟩ := takeResults_one_eq htr1
    simp only [List.cons_append, List.nil_append]
    apply pwp_i32Eqz
    apply pwp_ifElse
    · intro hr0
      obtain ⟨specE, bodyE, hEE, hDE, hPE, hRE⟩ := hEnvErr
      apply pwp_i32Const; apply pwp_localGet; apply pwp_localGet
      refine pwp_call hEE hDE (by rw [hPE]; rfl) ?_
      intro _ _ _ _ _ _ _
      apply pwp_i32Const; apply pwp_ret
      intro _ r' htr' hr'ne
      simp [takeResults] at htr'
      exact absurd htr'.symm hr'ne
    · intro hrne
      have hrne0 : r ≠ 0 := by
        intro h; subst h; simp [Wasm.boolToU32] at hrne
      apply pwp_nil; apply pwp_nil; apply pwp_i32Const; apply pwp_nil
      intro _ _ _ _
      exact h1 hok1 r htr1 hrne0
  · intro heq
    have htEq : t1 = t2 := by
      simp [initLocals, Wasm.boolToU32] at heq; exact heq
    apply pwp_nil; apply pwp_i32Const; apply pwp_nil
    intro _ _ _ _
    exact ⟨A, ArenaExt.refl A, by rw [htEq]; exact IsDefEq.refl _⟩

/-- Helper: `$chk_infer_lam` (func 241) delegates directly to `$chk_infer_binder(root, 0)`. -/
theorem chk_infer_lam_of_binder
    {env : ModuleEnv} {m g} (root : UInt32) {Q : UInt32 → (Nat → UInt32) → ByteMem → Prop}
    (hEnv240 : ∃ spec body, env FuncId.chk_infer_binder = some spec ∧
      Decode.decodeBody spec.rawBytes = some body ∧
      spec.numParams = 2 ∧ spec.numResults = 1 ∧
      PWP env body.instrs ⟨initLocals [root, 0], g, m, []⟩
        (fun c st' => (c = .normal ∨ c = .ret) →
          ∀ ty, takeResults 1 st'.stack = some [ty] → ty ≠ 0 → Q ty st'.globals st'.mem)) :
    PWP env chkInferLamInstrs ⟨initLocals [root], g, m, []⟩
      (fun c st' => (c = .normal ∨ c = .ret) →
        ∀ ty, takeResults 1 st'.stack = some [ty] → ty ≠ 0 → Q ty st'.globals st'.mem) := by
  obtain ⟨spec, body, hE, hD, hP, hR, hB⟩ := hEnv240
  unfold chkInferLamInstrs
  apply pwp_localGet; apply pwp_i32Const
  refine pwp_call hE hD (by rw [hP]; rfl) ?_
  simp only [List.nil_append, List.cons_append, Wasm.VCG.initLocals_zero]
  refine hB.weaken ?_
  intro c1 st1 h1 hok1 res htr1
  rw [hR] at htr1
  obtain ⟨ty, rfl⟩ := takeResults_one_eq htr1
  apply pwp_nil
  intro _ ty' htr' hne'
  simp [takeResults] at htr'; subst htr'
  exact h1 hok1 ty htr1 hne'

/-- Helper: `$chk_infer_forall` (func 242) delegates directly to `$chk_infer_binder(root, 1)`. -/
theorem chk_infer_forall_of_binder
    {env : ModuleEnv} {m g} (root : UInt32) {Q : UInt32 → (Nat → UInt32) → ByteMem → Prop}
    (hEnv240 : ∃ spec body, env FuncId.chk_infer_binder = some spec ∧
      Decode.decodeBody spec.rawBytes = some body ∧
      spec.numParams = 2 ∧ spec.numResults = 1 ∧
      PWP env body.instrs ⟨initLocals [root, 1], g, m, []⟩
        (fun c st' => (c = .normal ∨ c = .ret) →
          ∀ ty, takeResults 1 st'.stack = some [ty] → ty ≠ 0 → Q ty st'.globals st'.mem)) :
    PWP env chkInferForallInstrs ⟨initLocals [root], g, m, []⟩
      (fun c st' => (c = .normal ∨ c = .ret) →
        ∀ ty, takeResults 1 st'.stack = some [ty] → ty ≠ 0 → Q ty st'.globals st'.mem) := by
  obtain ⟨spec, body, hE, hD, hP, hR, hB⟩ := hEnv240
  unfold chkInferForallInstrs
  apply pwp_localGet; apply pwp_i32Const
  refine pwp_call hE hD (by rw [hP]; rfl) ?_
  simp only [List.nil_append, List.cons_append, Wasm.VCG.initLocals_zero]
  refine hB.weaken ?_
  intro c1 st1 h1 hok1 res htr1
  rw [hR] at htr1
  obtain ⟨ty, rfl⟩ := takeResults_one_eq htr1
  apply pwp_nil
  intro _ ty' htr' hne'
  simp [takeResults] at htr'; subst htr'
  exact h1 hok1 ty htr1 hne'

/-- Partial-correctness soundness of `$ensure_sort` (func 226):
    when it returns a non-negative `i32` level ID `lvl` (`toInt32 lvl ≥ 0`),
    `ArenaValid` is monotonically extended, `A'.lvlValid lvl`, and
    `Spec.IsDefEq envV lctx (A.denoteExpr e) (.sort (A'.denoteLevel lvl))`. -/
theorem ensure_sort_pwp
    {env : ModuleEnv} {envV : VEnv} {lctx : VLctx}
    {m g} (A : ArenaValid m g envV lctx) (e : UInt32) (_heV : A.exprValid e)
    (hEnv206 : env FuncId.chk_expr_tag = some spec_206)
    (hEnv207 : env FuncId.chk_expr_a = some spec_207)
    (hEnvWhnf : ∃ spec body, env FuncId.whnf = some spec ∧
      Decode.decodeBody spec.rawBytes = some body ∧
      spec.numParams = 1 ∧ spec.numResults = 1 ∧
      PWP env body.instrs ⟨initLocals [e], g, m, []⟩
        (fun c st1 => (c = .normal ∨ c = .ret) →
          ∀ w, takeResults 1 st1.stack = some [w] → w ≠ 0 →
            ∃ A' : ArenaValid st1.mem st1.globals envV lctx,
              ArenaExt A A' ∧ A'.exprValid w ∧
              Spec.IsDefEq envV lctx (A.denoteExpr e) (A'.denoteExpr w)))
    (hEnvErr : ∃ spec body, env FuncId.set_error = some spec ∧
      Decode.decodeBody spec.rawBytes = some body ∧
      spec.numParams = 3 ∧ spec.numResults = 0) :
    PWP env ensureSortInstrs ⟨initLocals [e], g, m, []⟩
      (fun c st' => (c = .normal ∨ c = .ret) →
        ∀ lvl, takeResults 1 st'.stack = some [lvl] → toInt32 lvl ≥ 0 →
          ∃ A' : ArenaValid st'.mem st'.globals envV lctx,
            ArenaExt A A' ∧ A'.lvlValid lvl ∧
            Spec.IsDefEq envV lctx (A.denoteExpr e) (.sort (A'.denoteLevel lvl))) := by
  have hNeg1 : ¬ toInt32 (4294967295 : UInt32) ≥ 0 := by decide
  have hDec206 : Decode.decodeBody spec_206.rawBytes = some ⟨0,
      [.i32Const 109051904, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]⟩ := rfl
  have hDec207 : Decode.decodeBody spec_207.rawBytes = some ⟨0,
      [.i32Const 109051908, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]⟩ := rfl
  unfold ensureSortInstrs
  apply pwp_localGet; apply pwp_i32Eqz
  apply pwp_ifElse
  · intro _
    obtain ⟨specE, bodyE, hEE, hDE, hPE, hRE⟩ := hEnvErr
    apply pwp_i32Const; apply pwp_localGet; apply pwp_i32Const
    refine pwp_call hEE hDE (by rw [hPE]; rfl) ?_
    intro _ _ _ _ _ _ _
    apply pwp_i32Const; apply pwp_ret
    intro _ lvl htr hge; simp [takeResults] at htr; subst htr; exact absurd hge hNeg1
  · intro _
    apply pwp_nil; apply pwp_localGet
    obtain ⟨specW, bodyW, hEW, hDW, hPW, hRW, hWhnf⟩ := hEnvWhnf
    refine pwp_call hEW hDW (by rw [hPW]; rfl) ?_
    simp only [List.nil_append, Wasm.VCG.initLocals_zero]
    refine hWhnf.weaken ?_
    intro c1 st1 h1 hok1 res htr1
    rw [hRW] at htr1
    obtain ⟨w, rfl⟩ := takeResults_one_eq htr1
    simp only [List.cons_append, List.nil_append]
    apply pwp_localSet; apply pwp_localGet; apply pwp_i32Eqz
    apply pwp_ifElse
    · intro _
      obtain ⟨specE, bodyE, hEE, hDE, hPE, hRE⟩ := hEnvErr
      apply pwp_i32Const; apply pwp_localGet; apply pwp_i32Const
      refine pwp_call hEE hDE (by rw [hPE]; rfl) ?_
      intro _ _ _ _ _ _ _
      apply pwp_i32Const; apply pwp_ret
      intro _ lvl htr hge; simp [takeResults] at htr; subst htr; exact absurd hge hNeg1
    · intro hwne
      have hwne0 : w ≠ 0 := by
        intro h; subst h; simp [setAt, Wasm.boolToU32] at hwne
      obtain ⟨A1, hExt1, hwV, hDefEq⟩ := h1 hok1 w htr1 hwne0
      have hwLt := A1.expr_valid_lt w hwV
      have hmem1 := A1.mem_size
      apply pwp_nil; apply pwp_localGet
      refine pwp_call hEnv206 hDec206 rfl ?_
      · -- $chk_expr_tag w
        simp only [List.nil_append, Wasm.VCG.setAt_self]
        apply pwp_i32Const; apply pwp_localGet; apply pwp_i32Const; apply pwp_i32Shl; apply pwp_i32Add
        apply pwp_i32Load
        intro addr heff _
        have hAddr : addr = exprAddr w := by
          rw [Wasm.VCG.initLocals_zero] at heff
          have h0 : effectiveAddr ((109051904 : UInt32) + (w <<< (5 &&& 31))) 0 =
              some ((109051904 : UInt32) + (w <<< (5 &&& 31))) := by
            unfold effectiveAddr; simp; omega
          rw [h0] at heff; cases heff
          have h5 : (5 : UInt32) &&& 31 = 5 := by decide
          rw [h5]; rfl
        apply pwp_nil
        intro _ resT htrT
        obtain ⟨tag, rfl⟩ := takeResults_one_eq htrT
        change takeResults 1 [st1.mem.read32 addr] = some [tag] at htrT
        simp [takeResults] at htrT; subst htrT; rw [hAddr]
        apply pwp_i32Const; apply pwp_i32Eq
        apply pwp_ifElse
        · intro hTag2
          have hTag2Eq : st1.mem.read32 (exprAddr w) = 2 := by
            simp [Wasm.boolToU32] at hTag2; exact hTag2
          apply pwp_localGet
          refine pwp_call hEnv207 hDec207 rfl ?_
          · -- $chk_expr_a w
            simp only [List.nil_append, Wasm.VCG.setAt_self]
            apply pwp_i32Const; apply pwp_localGet; apply pwp_i32Const; apply pwp_i32Shl; apply pwp_i32Add
            apply pwp_i32Load
            intro addrA heffA _
            have hAddrA : addrA = exprAddr w + 4 := by
              rw [Wasm.VCG.initLocals_zero] at heffA
              have ⟨_, _, hA4⟩ := shl5_off_eq hmem1 hwLt 4 (by decide)
              have h0 : effectiveAddr ((109051908 : UInt32) + (w <<< (5 &&& 31))) 0 =
                  some ((109051908 : UInt32) + (w <<< (5 &&& 31))) := by
                unfold effectiveAddr; simp; omega
              rw [h0] at heffA; cases heffA
              rw [UInt32.add_comm]; exact hA4
            apply pwp_nil
            intro _ resA htrA
            obtain ⟨lvl, rfl⟩ := takeResults_one_eq htrA
            change takeResults 1 [st1.mem.read32 addrA] = some [lvl] at htrA
            simp [takeResults] at htrA; subst htrA; rw [hAddrA]
            apply pwp_ret
            intro _ lvl' htr' _
            simp [takeResults] at htr'; subst htr'
            have hns := A1.expr_node_spec w hwV
            cases hdw : A1.denoteExpr w <;> simp [hdw] at hns <;>
              try (rw [hns.1] at hTag2Eq; cases hTag2Eq)
            obtain ⟨_, hlvlV, hlvlD⟩ := hns
            refine ⟨A1, hExt1, hlvlV, ?_⟩
            rw [hdw, ← hlvlD] at hDefEq; exact hDefEq
        · intro _
          obtain ⟨specE, bodyE, hEE, hDE, hPE, hRE⟩ := hEnvErr
          apply pwp_nil; apply pwp_i32Const; apply pwp_localGet; apply pwp_localGet
          refine pwp_call hEE hDE (by rw [hPE]; rfl) ?_
          intro _ _ _ _ _ _ _
          apply pwp_i32Const; apply pwp_nil
          intro _ lvl htr hge; simp [takeResults] at htr; subst htr; exact absurd hge hNeg1

/-- Partial-correctness soundness of `$chk_infer_sort` (func 235):
    calls `$infer_type(e)` then `$ensure_sort(t)`; whenever it returns `lvl` with `toInt32 lvl ≥ 0`,
    `ArenaValid` is monotonically extended, `A'.lvlValid lvl`, and
    `Spec.HasType envV lctx (A.denoteExpr e) (.sort (A'.denoteLevel lvl))`. -/
theorem chk_infer_sort_pwp
    {env : ModuleEnv} {envV : VEnv} {lctx : VLctx}
    {m g} (A : ArenaValid m g envV lctx) (e : UInt32) (_heV : A.exprValid e)
    (hEnv206 : env FuncId.chk_expr_tag = some spec_206)
    (hEnv207 : env FuncId.chk_expr_a = some spec_207)
    (hEnv226 : env FuncId.ensure_sort = some spec_226)
    (hEnvInfer : ∃ spec body, env FuncId.infer_type = some spec ∧
      Decode.decodeBody spec.rawBytes = some body ∧
      spec.numParams = 1 ∧ spec.numResults = 1 ∧
      PWP env body.instrs ⟨initLocals [e], g, m, []⟩
        (fun c st1 => (c = .normal ∨ c = .ret) →
          ∀ t, takeResults 1 st1.stack = some [t] → t ≠ 0 →
            ∃ A1 : ArenaValid st1.mem st1.globals envV lctx,
              ArenaExt A A1 ∧ A1.exprValid t ∧
              Spec.HasType envV lctx (A.denoteExpr e) (A1.denoteExpr t)))
    (hWhnf : ∀ {m1 g1} (A1 : ArenaValid m1 g1 envV lctx) (t : UInt32), A1.exprValid t →
      ∃ spec body, env FuncId.whnf = some spec ∧
        Decode.decodeBody spec.rawBytes = some body ∧
        spec.numParams = 1 ∧ spec.numResults = 1 ∧
        PWP env body.instrs ⟨initLocals [t], g1, m1, []⟩
          (fun c st2 => (c = .normal ∨ c = .ret) →
            ∀ w, takeResults 1 st2.stack = some [w] → w ≠ 0 →
              ∃ A2 : ArenaValid st2.mem st2.globals envV lctx,
                ArenaExt A1 A2 ∧ A2.exprValid w ∧
                Spec.IsDefEq envV lctx (A1.denoteExpr t) (A2.denoteExpr w)))
    (hEnvErr : ∃ spec body, env FuncId.set_error = some spec ∧
      Decode.decodeBody spec.rawBytes = some body ∧
      spec.numParams = 3 ∧ spec.numResults = 0) :
    PWP env chkInferSortInstrs ⟨initLocals [e], g, m, []⟩
      (fun c st' => (c = .normal ∨ c = .ret) →
        ∀ lvl, takeResults 1 st'.stack = some [lvl] → toInt32 lvl ≥ 0 →
          ∃ A' : ArenaValid st'.mem st'.globals envV lctx,
            ArenaExt A A' ∧ A'.lvlValid lvl ∧
            Spec.HasType envV lctx (A.denoteExpr e) (.sort (A'.denoteLevel lvl))) := by
  have hNeg1 : ¬ toInt32 (4294967295 : UInt32) ≥ 0 := by decide
  obtain ⟨specI, bodyI, hEI, hDI, hPI, hRI, hInfer⟩ := hEnvInfer
  unfold chkInferSortInstrs
  apply pwp_localGet
  refine pwp_call hEI hDI (by rw [hPI]; rfl) ?_
  simp only [List.nil_append, Wasm.VCG.initLocals_zero]
  refine hInfer.weaken ?_
  intro c1 st1 h1 hok1 res htr1
  rw [hRI] at htr1
  obtain ⟨t, rfl⟩ := takeResults_one_eq htr1
  simp only [List.cons_append, List.nil_append]
  apply pwp_localSet; apply pwp_localGet; apply pwp_i32Eqz
  apply pwp_ifElse
  · intro _
    apply pwp_i32Const; apply pwp_ret
    intro _ lvl htr hge; simp [takeResults] at htr; subst htr; exact absurd hge hNeg1
  · intro htne
    have htne0 : t ≠ 0 := by
      intro h; subst h; simp [setAt, Wasm.boolToU32] at htne
    obtain ⟨A1, hExt1, htV, hTy⟩ := h1 hok1 t htr1 htne0
    apply pwp_nil; apply pwp_localGet
    refine pwp_call hEnv226 decode_spec_226 rfl ?_
    simp only [List.nil_append, Wasm.VCG.setAt_self]
    have hEs := ensure_sort_pwp A1 t htV hEnv206 hEnv207 (hWhnf A1 t htV) hEnvErr
    refine hEs.weaken ?_
    intro c2 st2 h2 hok2 res2 htr2
    obtain ⟨lvl, rfl⟩ := takeResults_one_eq htr2
    apply pwp_nil
    intro _ lvl' htr' hge'
    simp [takeResults] at htr'; subst htr'
    obtain ⟨A2, hExt12, hlvlV, hDefEq⟩ := h2 hok2 lvl htr2 hge'
    exact ⟨A2, ArenaExt.trans hExt1 hExt12, hlvlV,
      HasType.conv hTy hDefEq (HasType.sort (A2.denoteLevel lvl))⟩

end Proofs.InferAppBinder
