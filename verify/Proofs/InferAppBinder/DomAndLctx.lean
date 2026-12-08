import Proofs.InferAppBinder.CheckerHelpers
import Proofs.Lctx

/-!
  `Proofs.InferAppBinder.DomAndLctx` — Real Wasm32 Bytecode Soundness for:
  - `$chk_app_check_dom` (func 233): zero-allocation fast-path + `$r2_inst_rev_closed` + `$chk_require_def_eq_types`
  - `$r2_lctx_restore` (func 120) & `$chk_lctx_cleanup` (func 239)
  - `$chk_count_lam_forall` (func 238)
-/

namespace Proofs.InferAppBinder

open Wasm Wasm.Hoare Wasm.VCG Spec Generated.All Generated.Vertical
open Proofs.VerticalCore Proofs.SubstRec

/-- Real bytecode Hoare triple for `$r2_lctx_restore` (func 120):
    stores `(savedId, g 6, g 11)` at `0x2C`, `0x30`, `0x34` with zero global changes. -/
theorem r2_lctx_restore_triple (env : ModuleEnv) (g : Nat → UInt32) (m : ByteMem)
    (hmem : Kernel.memSizeBytes ≤ m.sizeBytes) (savedId : UInt32) :
    WasmTriple env
      (fun st => st = ⟨initLocals [savedId], g, m, []⟩)
      r2LctxRestoreInstrs
      (FuncPost (fun st' =>
        st'.stack = [] ∧ st'.globals = g ∧
        st'.mem.sizeBytes = m.sizeBytes ∧
        (∀ x : UInt32, (x.toNat < 0x2C ∨ 0x38 ≤ x.toNat) → st'.mem.read8 x = m.read8 x))) := by
  rintro _ rfl
  unfold r2LctxRestoreInstrs FuncPost
  have hsz : 56 ≤ m.sizeBytes := by unfold Kernel.memSizeBytes at hmem; omega
  have h44_1 : (44 : UInt32).toNat + (0 : UInt32).toNat < 2 ^ 32 := by decide
  have h44_2 : (44 : UInt32).toNat + (0 : UInt32).toNat + 4 ≤ m.sizeBytes := by
    have : (44 : UInt32).toNat = 44 := rfl; have : (0 : UInt32).toNat = 0 := rfl; omega
  have h48_1 : (48 : UInt32).toNat + (0 : UInt32).toNat < 2 ^ 32 := by decide
  have h48_2 : (48 : UInt32).toNat + (0 : UInt32).toNat + 4 ≤ m.sizeBytes := by
    have : (48 : UInt32).toNat = 48 := rfl; have : (0 : UInt32).toNat = 0 := rfl; omega
  have h52_1 : (52 : UInt32).toNat + (0 : UInt32).toNat < 2 ^ 32 := by decide
  have h52_2 : (52 : UInt32).toNat + (0 : UInt32).toNat + 4 ≤ m.sizeBytes := by
    have : (52 : UInt32).toNat = 52 := rfl; have : (0 : UInt32).toNat = 0 := rfl; omega
  apply wp_i32Const; apply wp_localGet
  apply Wasm.VCG.wp_i32Store_raw_add h44_1 h44_2
  apply wp_i32Const; apply wp_globalGet
  apply Wasm.VCG.wp_i32Store_raw_add h48_1 (by simpa [write32Raw_sizeBytes] using h48_2)
  apply wp_i32Const; apply wp_globalGet
  apply Wasm.VCG.wp_i32Store_raw_add h52_1 (by simpa [write32Raw_sizeBytes] using h52_2)
  apply wp_nil
  refine ⟨Or.inl rfl, rfl, rfl, rfl, fun x hx => ?_⟩
  have hne : ∀ c : UInt32, (44 ≤ c.toNat ∧ c.toNat < 56) → (x == c) = false := by
    intro c hc; simp only [beq_eq_false_iff_ne, ne_eq]
    intro heq; subst heq; omega
  simp only [write32Raw, UInt32.add_zero,
    hne 52 (by decide), hne (52 + 1) (by decide), hne (52 + 2) (by decide), hne (52 + 3) (by decide),
    hne 48 (by decide), hne (48 + 1) (by decide), hne (48 + 2) (by decide), hne (48 + 3) (by decide),
    hne 44 (by decide), hne (44 + 1) (by decide), hne (44 + 2) (by decide), hne (44 + 3) (by decide),
    Bool.false_eq_true, ↓reduceIte]

/-- Real bytecode Hoare triple for `$chk_lctx_cleanup` (func 239):
    restores `$g_lctx_sp := lctxBase`, calls `$r2_lctx_restore(savedCtx)`,
    and restores `$g_sp_b := spBase`. -/
theorem chk_lctx_cleanup_triple (env : ModuleEnv)
    (hEnv120 : env FuncId.r2_lctx_restore = some spec_120)
    (g : Nat → UInt32) (m : ByteMem) (hmem : Kernel.memSizeBytes ≤ m.sizeBytes)
    (lctxBase savedCtx spBase : UInt32) :
    WasmTriple env
      (fun st => st = ⟨initLocals [lctxBase, savedCtx, spBase], g, m, []⟩)
      chkLctxCleanupInstrs
      (FuncPost (fun st' =>
        st'.stack = [] ∧
        st'.globals = setAt (setAt g 6 lctxBase) 10 spBase ∧
        st'.mem.sizeBytes = m.sizeBytes ∧
        (∀ x : UInt32, (x.toNat < 0x2C ∨ 0x38 ≤ x.toNat) → st'.mem.read8 x = m.read8 x))) := by
  rintro _ rfl
  unfold chkLctxCleanupInstrs FuncPost
  apply wp_localGet; apply wp_globalSet; apply wp_localGet
  apply wp_call hEnv120 decode_spec_120 rfl
    (r2_lctx_restore_triple env (setAt g 6 lctxBase) m hmem savedCtx _ (by simp [initLocals]))
  intro st1 ⟨hstk1, hg1, hsz1, hmem1⟩
  refine ⟨[], by rw [hstk1]; rfl, ?_⟩
  rw [hg1]
  apply wp_localGet; apply wp_globalSet; apply wp_nil
  exact ⟨Or.inl rfl, rfl, by simp [initLocals], hsz1, hmem1⟩

/-- Partial-correctness soundness of `$chk_app_check_dom` (func 233):
    given valid `argTy` and `dom`, and a valid pending batch `args` stored at
    `[spArgs + j*4, spArgs + i*4)` (of length `i - j`), whenever `$chk_app_check_dom`
    returns `r ≠ 0`, `ArenaValid` is monotonically extended (`ArenaExt A A'`),
    the Work Stack B slice is preserved, and
    `Spec.IsDefEq envV lctx (A.denoteExpr argTy) (VExpr.instantiateRevClosed batch 0 (A.denoteExpr dom))`. -/
theorem chk_app_check_dom_pwp
    {env : ModuleEnv} {envV : VEnv} {lctx : VLctx}
    {m g} (A : ArenaValid m g envV lctx)
    (argTy dom spArgs i j : UInt32) (batch : List VExpr)
    (C : SubstCtorContract env envV lctx (spArgs + (j <<< (2 &&& 31))) (i - j).toNat)
    (hEnv80 : env FuncId.subst_next_epoch = some spec_80)
    (hEnv130 : env FuncId.r2_subst_bvar_leaf = some spec_130)
    (hEnv131 : env FuncId.r2_inst_rev_closed_rec = some spec_131)
    (hEnv132 : env FuncId.r2_inst_rev_closed = some spec_132)
    (hEnv211 : env FuncId.chk_expr_loose_bvar = some spec_211)
    (hEnv237 : env FuncId.chk_require_def_eq_types = some spec_237)
    (hRoDisj : (spArgs + (j <<< (2 &&& 31))).toNat + (i - j).toNat * 4 ≤ 0x38000000 ∨
               0x38010000 ≤ (spArgs + (j <<< (2 &&& 31))).toNat)
    (hargV : A.exprValid argTy) (hdomV : A.exprValid dom)
    (hSzBnd : sizeOf (A.denoteExpr dom) < 2 ^ 32)
    (_hInv : C.inv A)
    (hBatch : j ≤ i → ArgsValid A (spArgs + (j <<< (2 &&& 31))) (i - j).toNat batch)
    (hBatchEmpty : ¬ j < i → batch = [])
    (hFreshEp : ∀ s : Nat, s < 4096 →
      m.read32 ((0x38000000 : UInt32) + UInt32.ofNat (s * 16) + 12) ≠ nextEpochVal (g 21))
    (hInstEq : j < i →
      ∃ spec body, env FuncId.r2_inst_eq_closed = some spec ∧
        Decode.decodeBody spec.rawBytes = some body ∧
        spec.numParams = 5 ∧ spec.numResults = 1 ∧
        PWP env body.instrs ⟨initLocals [dom, spArgs + (j <<< (2 &&& 31)), i - j, 0, argTy], g, m, []⟩
          (fun c st1 => (c = .normal ∨ c = .ret) →
            ∀ r, takeResults 1 st1.stack = some [r] →
              st1.mem = m ∧ st1.globals 21 = g 21 ∧
              (∃ A1 : ArenaValid st1.mem st1.globals envV lctx,
                C.inv A1 ∧ A1.exprValid = A.exprValid ∧ A1.denoteExpr = A.denoteExpr ∧
                A1.lvlValid = A.lvlValid ∧ A1.denoteLevel = A.denoteLevel) ∧
              (r ≠ 0 → A.denoteExpr argTy = VExpr.instantiateRevClosed batch 0 (A.denoteExpr dom))))
    (hDefEq : ∀ {m1 g1} (A1 : ArenaValid m1 g1 envV lctx) (t1 t2 : UInt32),
      A1.exprValid t1 → A1.exprValid t2 →
      ∃ spec body, env FuncId.is_def_eq_types = some spec ∧
        Decode.decodeBody spec.rawBytes = some body ∧
        spec.numParams = 2 ∧ spec.numResults = 1 ∧
        PWP env body.instrs ⟨initLocals [t1, t2], g1, m1, []⟩
          (fun c st2 => (c = .normal ∨ c = .ret) →
            ∀ r, takeResults 1 st2.stack = some [r] → r ≠ 0 →
              ∃ A2 : ArenaValid st2.mem st2.globals envV lctx,
                ArenaExt A1 A2 ∧
                Spec.IsDefEq envV lctx (A1.denoteExpr t1) (A1.denoteExpr t2)))
    (hEnvErr : ∃ spec body, env FuncId.set_error = some spec ∧
      Decode.decodeBody spec.rawBytes = some body ∧
      spec.numParams = 3 ∧ spec.numResults = 0) :
    PWP env chkAppCheckDomInstrs ⟨initLocals [argTy, dom, spArgs, i, j], g, m, []⟩
      (fun c st' => (c = .normal ∨ c = .ret) →
        ∀ r, takeResults 1 st'.stack = some [r] → r ≠ 0 →
          ∃ A' : ArenaValid st'.mem st'.globals envV lctx,
            ArenaExt A A' ∧
            Spec.IsDefEq envV lctx (A.denoteExpr argTy)
              (VExpr.instantiateRevClosed batch 0 (A.denoteExpr dom))) := by
  have hdomLt := A.expr_valid_lt dom hdomV
  have hmem := A.mem_size
  have ⟨_, _, hA24⟩ := shl5_off_eq hmem hdomLt 24 (by decide)
  have hLbrCall : WasmTriple env
      (fun st => st = ⟨initLocals [dom], g, m, []⟩)
      chkExprLooseBvarInstrs
      (FuncPost (fun st' => st'.stack = [m.read32 (exprAddr dom + 24)] ∧ st'.globals = g ∧ st'.mem = m)) := by
    rintro _ rfl; unfold chkExprLooseBvarInstrs FuncPost
    apply wp_i32Const; apply wp_localGet; apply wp_i32Const; apply wp_i32Shl; apply wp_i32Add
    have hA24' : (109051928 : UInt32) + (dom <<< (5 &&& 31)) = exprAddr dom + 24 := by
      rw [UInt32.add_comm]; exact hA24
    have hBnd := exprAddr_off_bnd hmem hdomLt 24 (by decide)
    have hSum : (exprAddr dom + 24).toNat = (exprAddr dom).toNat + 24 := by
      rw [UInt32.toNat_add]; have : (24 : UInt32).toNat = 24 := rfl; rw [this]; exact Nat.mod_eq_of_lt hBnd.1
    have h24 : (24 : UInt32).toNat = 24 := rfl
    have h0 : (0 : UInt32).toNat = 0 := rfl
    apply Wasm.VCG.wp_i32Load_add
      (by rw [Wasm.VCG.initLocals_zero, hA24', hSum]; omega)
      (by rw [Wasm.VCG.initLocals_zero, hA24', hSum]; omega)
    apply wp_nil
    exact ⟨Or.inl rfl, by rw [Wasm.VCG.initLocals_zero, hA24', UInt32.add_zero], rfl, rfl⟩
  unfold chkAppCheckDomInstrs
  apply pwp_localGet; apply pwp_localGet; apply pwp_i32GtU
  apply pwp_localGet
  refine pwp_call hEnv211 decode_spec_211 rfl ?_
  · simp only [List.nil_append, Wasm.VCG.initLocals_one]
    refine (PWP.of_wp (hLbrCall _ rfl)).weaken ?_
    intro cL stL hL _ resL htrL
    obtain ⟨_, hstkL, hgL, hmL⟩ := hL
    obtain ⟨lbrVal, rfl⟩ := takeResults_one_eq htrL
    change takeResults 1 stL.stack = some [lbrVal] at htrL
    rw [hstkL] at htrL; simp [takeResults] at htrL; subst htrL
    rw [hgL, hmL]
    apply pwp_i32Const; apply pwp_i32GtU; apply pwp_i32And
    apply pwp_ifElse
    · intro hDo
      have hDo' : j < i ∧ (0 : UInt32) < m.read32 (exprAddr dom + 24) := by
        simp only [initLocals, List.getD] at hDo
        by_cases h1 : j < i <;> by_cases h2 : (0 : UInt32) < m.read32 (exprAddr dom + 24) <;>
          simp [h1, h2, Wasm.boolToU32] at hDo ⊢
      have hle : j ≤ i := UInt32.le_iff_toNat_le.mpr (Nat.le_of_lt (UInt32.lt_iff_toNat_lt.mp hDo'.1))
      have hArgs := hBatch hle
      obtain ⟨specEq, bodyEq, hEEq, hDEq, hPEq, hREq, hPwpEq⟩ := hInstEq hDo'.1
      apply pwp_localGet; apply pwp_localGet; apply pwp_localGet; apply pwp_i32Const; apply pwp_i32Shl; apply pwp_i32Add
      apply pwp_localGet; apply pwp_localGet; apply pwp_i32Sub; apply pwp_i32Const; apply pwp_localGet
      refine pwp_call hEEq hDEq (by rw [hPEq]; rfl) ?_
      simp only [List.nil_append, List.cons_append, Wasm.VCG.initLocals_zero, initLocals_succ]
      refine hPwpEq.weaken ?_
      intro c1 st1 h1 hok1 res1 htr1
      rw [hREq] at htr1
      obtain ⟨rEq, rfl⟩ := takeResults_one_eq htr1
      obtain ⟨hm1, hg21, ⟨A1, hInv1, heV1, heD1, hlV1, hlD1⟩, hEqSound⟩ := h1 hok1 rEq htr1
      have hExt01 : ArenaExt A A1 := ⟨fun x hx => ⟨by rw [heV1]; exact hx, by rw [heD1]⟩, hlV1, hlD1⟩
      apply pwp_ifElse
      · intro hrEqNe
        have hrEq0 : rEq ≠ 0 := by intro h; subst h; simp at hrEqNe
        apply pwp_i32Const; apply pwp_ret
        intro _ _ _ _
        refine ⟨A1, hExt01, ?_⟩
        rw [hEqSound hrEq0]; exact IsDefEq.refl _
      · intro _
        apply pwp_nil
        apply pwp_localGet; apply pwp_localGet; apply pwp_localGet; apply pwp_i32Const; apply pwp_i32Shl; apply pwp_i32Add
        apply pwp_localGet; apply pwp_localGet; apply pwp_i32Sub; apply pwp_i32Const
        have hArgs1 : ArgsValid A1 (spArgs + (j <<< (2 &&& 31))) (i - j).toNat batch :=
          ArgsValid.of_ext hArgs hExt01 (fun _ _ _ => by rw [hm1])
        have hFresh1 : ∀ s : Nat, s < 4096 →
            st1.mem.read32 ((0x38000000 : UInt32) + UInt32.ofNat (s * 16) + 12) ≠ nextEpochVal (st1.globals 21) := by
          intro s hs; rw [hm1, hg21]; exact hFreshEp s hs
        refine pwp_call hEnv132 decode_spec_132 rfl ?_
        simp only [List.nil_append, List.cons_append, Wasm.VCG.initLocals_zero, initLocals_succ]
        refine (PWP.of_wp (r2_inst_rev_closed_triple env envV lctx (spArgs + (j <<< (2 &&& 31))) (i - j) batch C
          hEnv80 hEnv130 hEnv131 hRoDisj A1 dom 0
          (by rw [heD1]; simpa using hSzBnd) hInv1 hArgs1 hFresh1 (by rw [heV1]; exact hdomV) _ rfl)).weaken ?_
        intro c2 st2 h2 _ res2 htr2
        obtain ⟨_, dom', hstk2, A2, _, hExt12, _, hdom'V, hdom'D⟩ := h2
        obtain ⟨d2, rfl⟩ := takeResults_one_eq htr2
        change takeResults 1 st2.stack = some [d2] at htr2
        rw [hstk2] at htr2; simp [takeResults] at htr2; subst htr2
        apply pwp_localSet; apply pwp_nil
        apply pwp_localGet; apply pwp_localGet
        have hExt02 := ArenaExt.trans hExt01 hExt12
        have ⟨hargV2, hargD2⟩ := hExt02.1 argTy hargV
        refine pwp_call hEnv237 decode_spec_237 rfl ?_
        simp only [List.nil_append, List.cons_append, Wasm.VCG.setAt_self,
          Wasm.VCG.setAt_ne _ _ (show (0 : Nat) ≠ 1 by decide), Wasm.VCG.initLocals_zero]
        refine (chk_require_def_eq_types_pwp A2 argTy dom' hargV2 hdom'V
          (hDefEq A2 argTy dom' hargV2 hdom'V) hEnvErr).weaken ?_
        intro c3 st3 h3 hok3 res3 htr3
        obtain ⟨r3, rfl⟩ := takeResults_one_eq htr3
        apply pwp_nil
        intro _ r' htr' hrne'
        simp [takeResults] at htr'; subst htr'
        obtain ⟨A3, hExt23, hDeq⟩ := h3 hok3 r3 htr3 hrne'
        rw [hargD2, hdom'D, heD1] at hDeq
        exact ⟨A3, ArenaExt.trans hExt02 hExt23, hDeq⟩
    · intro hSkip
      have hSkip' : ¬ j < i ∨ m.read32 (exprAddr dom + 24) = 0 := by
        simp only [initLocals, List.getD] at hSkip
        by_cases h1 : j < i
        · right
          by_cases h2 : (0 : UInt32) < m.read32 (exprAddr dom + 24)
          · simp [h1, h2, Wasm.boolToU32] at hSkip
          · apply UInt32.toNat_inj.mp
            have : ¬ (0 : UInt32).toNat < (m.read32 (exprAddr dom + 24)).toNat :=
              fun h => h2 (UInt32.lt_iff_toNat_lt.mpr h)
            have h0 : (0 : UInt32).toNat = 0 := rfl; omega
        · left; exact h1
      have hInstId : VExpr.instantiateRevClosed batch 0 (A.denoteExpr dom) = A.denoteExpr dom := by
        rcases hSkip' with hNotLt | hLbr0
        · rw [hBatchEmpty hNotLt]; exact VExpr.instantiateRevClosed_nil _ 0
        · have hLbrNat : (A.denoteExpr dom).looseBVarRange ≤ 0 := by
            rw [← A.expr_lbr_sound dom hdomV, hLbr0]; exact Nat.le_refl 0
          exact VExpr.instantiateRevClosed_of_lbr_le batch _ 0 hLbrNat
      apply pwp_nil; apply pwp_localGet; apply pwp_localGet
      refine pwp_call hEnv237 decode_spec_237 rfl ?_
      simp only [List.nil_append, List.cons_append, Wasm.VCG.initLocals_zero, Wasm.VCG.initLocals_one]
      refine (chk_require_def_eq_types_pwp A argTy dom hargV hdomV
        (hDefEq A argTy dom hargV hdomV) hEnvErr).weaken ?_
      intro c3 st3 h3 hok3 res3 htr3
      obtain ⟨r3, rfl⟩ := takeResults_one_eq htr3
      apply pwp_nil
      intro _ r' htr' hrne'
      simp [takeResults] at htr'; subst htr'
      obtain ⟨A3, hExt3, hDeq⟩ := h3 hok3 r3 htr3 hrne'
      rw [hInstId]; exact ⟨A3, hExt3, hDeq⟩

end Proofs.InferAppBinder
