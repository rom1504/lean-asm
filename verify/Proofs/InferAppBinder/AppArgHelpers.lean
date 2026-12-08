import Proofs.InferAppBinder.AppRevLoop

/-!
  `Proofs.InferAppBinder.AppArgHelpers` — Composable Real-Bytecode `PWP` Helpers for
  `$chk_infer_app`'s Inner `$arg_loop` (func 234):
  - `ArgsValid.slice`: sub-slice `args[j..k)` at `spArgs + j*4`
  - `pwp_call_inst_rev_closed`: calls `$r2_inst_rev_closed` (132 -> `Proofs.SubstRec`, ZERO assumed subst)
  - `chk_app_check_dom_ops_pwp`: calls `$chk_app_check_dom` (233) + `$chk_require_def_eq_types` (237)
  - `app_step_advance_pwp`: shared domain-check + advance (`fTy := chk_expr_c fTy; i := i + 1; br d`)
  - `app_arg_done_pwp`: `i ≥ argc` completion (flush, `cache_put`, top-level return OR 28-byte frame pop)
-/

namespace Proofs.InferAppBinder

open Wasm Wasm.Hoare Wasm.VCG Spec Generated.All Generated.Vertical
open Proofs.VerticalCore Proofs.SubstRec

/-- `ArgsValid` on a sub-slice `args[j..k)` at `spArgs + (j <<< 2)` of length `k - j`. -/
theorem ArgsValid.slice {m g envV lctx} {A : ArenaValid m g envV lctx}
    {spArgs j k : UInt32} {n : Nat} {args : List VExpr}
    (hArgs : ArgsValid A spArgs n args)
    (hSpHi : spArgs.toNat + n * 4 ≤ 0x3C000000)
    (hjk : j.toNat ≤ k.toNat) (hkn : k.toNat ≤ n) :
    ArgsValid A (spArgs + (j <<< ((2 : UInt32) &&& 31))) (k - j).toNat
      ((args.drop j.toNat).take (k.toNat - j.toNat)) := by
  have hLen := hArgs.1
  have hkjNat : (k - j).toNat = k.toNat - j.toNat :=
    UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr hjk)
  have hjAddr : (spArgs + (j <<< ((2 : UInt32) &&& 31))).toNat = spArgs.toNat + j.toNat * 4 :=
    wsB_shl2_toNat (by omega)
  refine ⟨by simp [hkjNat, hLen]; omega, by omega, by unfold Kernel.memSizeBytes; omega, fun idx hidx => ?_⟩
  have hidxLt : idx < k.toNat - j.toNat := by simp [hLen] at hidx; omega
  have hSlotEq : (spArgs + (j <<< ((2 : UInt32) &&& 31))) + UInt32.ofNat (idx * 4) =
      spArgs + UInt32.ofNat ((j.toNat + idx) * 4) := by
    apply u32_eq_of_toNat
    rw [UInt32.toNat_add, hjAddr, ofNat_toNat_lt (by omega), UInt32.toNat_add, ofNat_toNat_lt (by omega)]
    omega
  rw [hSlotEq, List.getElem_take, List.getElem_drop]
  exact hArgs.2.2.2 (j.toNat + idx) (by omega)

/-- `ArgsValid` is preserved by `ArenaMono` + `workStackBAgree` on `[0x3B000000, 0x3C000000)`. -/
theorem ArgsValid.of_mono_wsB {m m' : ByteMem} {g g' : Nat → UInt32} {envV : VEnv} {lctx : VLctx}
    {A : ArenaValid m g envV lctx} {A' : ArenaValid m' g' envV lctx}
    (hMono : ArenaMono A A') (hWsB : workStackBAgree m m')
    {spArgs : UInt32} {n : Nat} {args : List VExpr}
    (hSpLo : 0x3B000000 ≤ spArgs.toNat) (hSpHi : spArgs.toNat + n * 4 ≤ 0x3C000000)
    (hArgs : ArgsValid A spArgs n args) :
    ArgsValid A' spArgs n args := by
  have hSlice := memSliceAgree_of_wsB hWsB hSpLo hSpHi
  refine ⟨hArgs.1, hArgs.2.1, hArgs.2.2.1, fun k hk => ?_⟩
  have hkLt : k < n := by rw [← hArgs.1]; exact hk
  have hSlot : (spArgs + UInt32.ofNat (k * 4)).toNat = spArgs.toNat + k * 4 := by
    rw [UInt32.toNat_add, ofNat_toNat_lt (by omega)]; omega
  rw [read32_eq_of_memSliceAgree hSlice (by omega) (by omega) (by omega)]
  have ⟨hv, hd⟩ := hArgs.2.2.2 k hk
  exact ⟨(hMono.1 _ hv).1, (hMono.1 _ hv).2.trans hd⟩

/-- Convert `ArenaExt` to `ArenaMono`. -/
theorem ArenaMono.of_ext {m m' : ByteMem} {g g' : Nat → UInt32} {envV : VEnv} {lctx : VLctx}
    {A : ArenaValid m g envV lctx} {A' : ArenaValid m' g' envV lctx}
    (hExt : ArenaExt A A') : ArenaMono A A' :=
  ⟨hExt.1, fun l hl => ⟨by rw [hExt.2.1]; exact hl, by rw [hExt.2.2]⟩⟩

/-- Real-bytecode `PWP` wrapper for calling `$r2_inst_rev_closed` (func 132 -> `Proofs.SubstRec`,
    ZERO assumed substitution!) on a Work Stack B slice `args[j..k)`. -/
theorem pwp_call_inst_rev_closed {env : ModuleEnv} {envV : VEnv} {lctx : VLctx}
    (O : AppOps env envV lctx) {m g} (A : ArenaValid m g envV lctx)
    {e spArgs j k : UInt32} {n : Nat} {args : List VExpr} {is locals rest Q}
    (hInv : O.inv A) (heV : A.exprValid e) (hSz : sizeOf (A.denoteExpr e) < 2 ^ 31)
    (hSpLo : 0x3B000000 ≤ spArgs.toNat) (hSpHi : spArgs.toNat + n * 4 ≤ 0x3C000000)
    (hjk : j.toNat ≤ k.toNat) (hkn : k.toNat ≤ n)
    (hArgs : ArgsValid A spArgs n args)
    (hcont : ∀ m' g' (A' : ArenaValid m' g' envV lctx) (res : UInt32),
      ArenaMono A A' → O.inv A' → workStackBAgree m m' →
      g' 6 = g 6 → g' 10 = g 10 → g' 41 = g 41 →
      A'.exprValid res →
      A'.denoteExpr res =
        VExpr.instantiateRevClosed ((args.drop j.toNat).take (k.toNat - j.toNat)) 0 (A.denoteExpr e) →
      PWP env is ⟨locals, g', m', res :: rest⟩ Q) :
    PWP env (.call FuncId.r2_inst_rev_closed :: is)
      ⟨locals, g, m, 0 :: (k - j) :: (spArgs + (j <<< ((2 : UInt32) &&& 31))) :: e :: rest⟩ Q := by
  let ptr := spArgs + (j <<< ((2 : UInt32) &&& 31))
  let len := k - j
  let batch := (args.drop j.toNat).take (k.toNat - j.toNat)
  have hPtrNat : ptr.toNat = spArgs.toNat + j.toNat * 4 := wsB_shl2_toNat (by omega)
  have hArgsSlice : ArgsValid A ptr len.toNat batch := ArgsValid.slice hArgs hSpHi hjk hkn
  refine pwp_call (args := [e, ptr, len, 0]) (rest := rest) O.hEnv132 decode_spec_132 rfl ?_
  have hTr := r2_inst_rev_closed_triple env envV lctx ptr len batch (O.substCtor m g ptr len.toNat)
    O.hEnv80 O.hEnv130 O.hEnv131 (Or.inr (by omega)) A e 0 (by simp; omega)
    (O.substCtor_init A ptr len.toNat hInv) hArgsSlice (O.freshEpoch A hInv) heV
  refine (PWP.of_wp (hTr _ rfl)).weaken (fun c1 st1 h1 _ res1 hres1 => ?_)
  obtain ⟨_, res, hstk1, A1, hCInv1, hExt1, _, hresV1, hresD1⟩ := h1
  obtain ⟨r1, rfl⟩ := takeResults_one_eq hres1
  change takeResults 1 st1.stack = some [r1] at hres1
  rw [hstk1] at hres1; simp [takeResults] at hres1; subst hres1
  obtain ⟨hInv1, hWsB1, hG6_1, hG10_1, hG41_1⟩ := O.substCtor_out A1 ptr len.toNat hCInv1
  exact hcont st1.mem st1.globals A1 res (ArenaMono.of_ext hExt1) hInv1 hWsB1
    hG6_1 hG10_1 hG41_1 hresV1 (by simpa using hresD1)

/-- Real-bytecode `PWP` for `$chk_require_def_eq_types` (func 237) using `AppOps`. -/
theorem chk_require_def_eq_types_ops_pwp {env : ModuleEnv} {envV : VEnv} {lctx : VLctx}
    (O : AppOps env envV lctx) {m g} (A : ArenaValid m g envV lctx)
    (hInv : O.inv A) {t1 t2 : UInt32} (ht1 : A.exprValid t1) (ht2 : A.exprValid t2) :
    PWP env chkRequireDefEqTypesInstrs ⟨initLocals [t1, t2], g, m, []⟩
      (fun c st1 => (c = .normal ∨ c = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
        r ≠ 0 → ∃ A1 : ArenaValid st1.mem st1.globals envV lctx,
          ArenaMono A A1 ∧ O.inv A1 ∧ workStackBAgree m st1.mem ∧
          st1.globals 6 = g 6 ∧ st1.globals 10 = g 10 ∧ st1.globals 41 = g 41 ∧
          IsDefEq envV lctx (A.denoteExpr t1) (A.denoteExpr t2)) := by
  unfold chkRequireDefEqTypesInstrs
  apply pwp_localGet; apply pwp_localGet; apply pwp_i32Ne
  simp only [Wasm.VCG.initLocals_zero, Wasm.VCG.initLocals_one]
  apply pwp_ifElse
  · intro _
    apply pwp_localGet; apply pwp_localGet
    simp only [Wasm.VCG.initLocals_zero, Wasm.VCG.initLocals_one]
    obtain ⟨spD, bD, hspD, hbD, hpD, hrD, hPwpD⟩ := O.defEqTypes_pwp A hInv t1 t2 ht1 ht2
    refine pwp_call (stack := [t2, t1]) (args := [t1, t2]) (rest := []) hspD hbD (by rw [hpD]; rfl) ?_
    refine hPwpD.weaken (fun c1 st1 h1 hcc1 res1 hres1 => ?_)
    obtain ⟨rD, rfl⟩ := takeResults_one_eq (by simpa [hrD] using hres1)
    obtain ⟨_, hWsB, hG6, hG10, hG41, hSound⟩ := h1 hcc1 rD (by simpa [hrD] using hres1)
    apply pwp_i32Eqz; apply pwp_ifElse
    · intro _
      apply pwp_i32Const; apply pwp_localGet; apply pwp_localGet
      obtain ⟨spE, bE, hspE, hbE, hpE, hrE, hPwpE⟩ := O.setError_pwp st1.mem st1.globals 3 t1 t2
      simp only [Wasm.VCG.initLocals_zero, Wasm.VCG.initLocals_one]
      refine pwp_call (stack := [t2, t1, 3]) (args := [3, t1, t2]) (rest := []) hspE hbE (by rw [hpE]; rfl) ?_
      refine hPwpE.weaken (fun c2 st2 h2 hcc2 res2 hres2 => ?_)
      have _ := h2 hcc2; simp only [hrE, takeResults] at hres2; cases hres2
      apply pwp_i32Const; apply pwp_ret
      intro _ r hr hrne; simp [takeResults] at hr; exact absurd hr.symm hrne
    · intro hNe0
      have hrDNe : rD ≠ 0 := by
        simp only [boolToU32] at hNe0
        intro h; subst h; simp at hNe0
      apply pwp_nil; apply pwp_nil; apply pwp_i32Const; apply pwp_nil
      intro _ r hr _
      obtain ⟨A1, hM1, hI1, hDeq⟩ := hSound hrDNe
      exact ⟨A1, hM1, hI1, hWsB, hG6, hG10, hG41, hDeq⟩
  · intro hEq
    have hEq12 : t1 = t2 := by
      simp only [boolToU32] at hEq
      by_cases h : (t1 != t2) = true
      · simp [h] at hEq
      · exact beq_iff_eq.mp (by simpa using h)
    apply pwp_nil; apply pwp_i32Const; apply pwp_nil
    intro _ r hr _
    rw [hEq12]
    exact ⟨A, ArenaMono.refl A, hInv, fun _ _ _ => rfl, rfl, rfl, rfl, IsDefEq.refl _⟩

/-- Real-bytecode `PWP` for `$chk_app_check_dom` (func 233) using `AppOps` + `Proofs.SubstRec`! -/
theorem chk_app_check_dom_ops_pwp {env : ModuleEnv} {envV : VEnv} {lctx : VLctx}
    (O : AppOps env envV lctx) {m g} (A : ArenaValid m g envV lctx)
    (hInv : O.inv A) {argTy dom spArgs idxI idxJ : UInt32} {n : Nat} {args : List VExpr}
    (hargV : A.exprValid argTy) (hdomV : A.exprValid dom) (hdomSz : sizeOf (A.denoteExpr dom) < 2 ^ 31)
    (hSpLo : 0x3B000000 ≤ spArgs.toNat) (hSpHi : spArgs.toNat + n * 4 ≤ 0x3C000000)
    (hji : idxJ.toNat ≤ idxI.toNat) (hin : idxI.toNat ≤ n)
    (hArgs : ArgsValid A spArgs n args) :
    PWP env chkAppCheckDomInstrs ⟨initLocals [argTy, dom, spArgs, idxI, idxJ], g, m, []⟩
      (fun c st1 => (c = .normal ∨ c = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
        r ≠ 0 → ∃ A1 : ArenaValid st1.mem st1.globals envV lctx,
          ArenaMono A A1 ∧ O.inv A1 ∧ workStackBAgree m st1.mem ∧
          st1.globals 6 = g 6 ∧ st1.globals 10 = g 10 ∧ st1.globals 41 = g 41 ∧
          IsDefEq envV lctx (A.denoteExpr argTy)
            (VExpr.instantiateRevClosed ((args.drop idxJ.toNat).take (idxI.toNat - idxJ.toNat)) 0
              (A.denoteExpr dom))) := by
  let batch := (args.drop idxJ.toNat).take (idxI.toNat - idxJ.toNat)
  unfold chkAppCheckDomInstrs
  apply pwp_localGet; apply pwp_localGet; apply pwp_i32GtU
  apply pwp_localGet
  simp only [Wasm.VCG.initLocals_zero, initLocals_succ]
  have hDec211 : Decode.decodeBody spec_211.rawBytes = some ⟨0,
      [.i32Const ((0x06800000 : UInt32) + 24), .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]⟩ :=
    decode_spec_211
  refine pwp_call_exprField A O.hEnv211 hDec211 rfl rfl hdomV (by decide) ?_
  apply pwp_i32Const; apply pwp_i32GtU; apply pwp_i32And
  apply pwp_ifElse
  · -- `idxI > idxJ ∧ lbr(dom) > 0`: try `r2_inst_eq_closed`, fallback `r2_inst_rev_closed` + `chk_require_def_eq_types`
    intro _
    apply pwp_localGet; apply pwp_localGet; apply pwp_localGet; apply pwp_i32Const; apply pwp_i32Shl; apply pwp_i32Add
    apply pwp_localGet; apply pwp_localGet; apply pwp_i32Sub; apply pwp_i32Const; apply pwp_localGet
    simp only [Wasm.VCG.initLocals_zero, initLocals_succ]
    have hArgsSl : ArgsValid A (spArgs + (idxJ <<< ((2 : UInt32) &&& 31))) (idxI - idxJ).toNat batch :=
      ArgsValid.slice hArgs hSpHi hji hin
    obtain ⟨spEq, bEq, hspEq, hbEq, hpEq, hrEq, hPwpEq⟩ :=
      O.instEq_pwp A hInv dom (spArgs + (idxJ <<< ((2 : UInt32) &&& 31))) (idxI - idxJ) argTy batch hArgsSl
    refine pwp_call (args := [dom, spArgs + (idxJ <<< ((2 : UInt32) &&& 31)), idxI - idxJ, 0, argTy]) (rest := [])
      hspEq hbEq (by rw [hpEq]; rfl) ?_
    refine hPwpEq.weaken (fun c1 st1 h1 hcc1 res1 hres1 => ?_)
    obtain ⟨rEq, rfl⟩ := takeResults_one_eq (by simpa [hrEq] using hres1)
    obtain ⟨hMem1, hGlob1, hEqSound⟩ := h1 hcc1 rEq (by simpa [hrEq] using hres1)
    rw [hMem1, hGlob1]
    apply pwp_ifElse
    · intro hEqNe
      have hrEqNe : rEq ≠ 0 := fun h => by subst h; simp at hEqNe
      apply pwp_i32Const; apply pwp_ret
      intro _ r hr _
      refine ⟨A, ArenaMono.refl A, hInv, fun _ _ _ => rfl, rfl, rfl, rfl, ?_⟩
      rw [hEqSound hrEqNe]; exact IsDefEq.refl _
    · intro _
      apply pwp_nil
      apply pwp_localGet; apply pwp_localGet; apply pwp_localGet; apply pwp_i32Const; apply pwp_i32Shl; apply pwp_i32Add
      apply pwp_localGet; apply pwp_localGet; apply pwp_i32Sub; apply pwp_i32Const
      simp only [Wasm.VCG.initLocals_zero, initLocals_succ]
      refine pwp_call_inst_rev_closed O A hInv hdomV hdomSz hSpLo hSpHi hji hin hArgs ?_
      intro m2 g2 A2 dom' hMono2 hInv2 hWsB2 hG6_2 hG10_2 hG41_2 hdom'V hdom'D
      apply pwp_localSet; apply pwp_nil
      apply pwp_localGet; apply pwp_localGet
      simp only [setAt, show (0 == 1) = false by decide, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte,
        Wasm.VCG.initLocals_zero]
      refine pwp_call (args := [argTy, dom']) (rest := []) O.hEnv237 decode_spec_237 rfl ?_
      refine (chk_require_def_eq_types_ops_pwp O A2 hInv2 (hMono2.1 _ hargV).1 hdom'V).weaken ?_
      intro c3 st3 h3 hcc3 res3 hres3
      obtain ⟨r3, rfl⟩ := takeResults_one_eq hres3
      apply pwp_nil
      intro _ r hr hrne
      simp [takeResults] at hr; subst hr
      obtain ⟨A3, hMono3, hInv3, hWsB3, hG6_3, hG10_3, hG41_3, hDeq⟩ := h3 hcc3 r3 hres3 hrne
      rw [(hMono2.1 _ hargV).2, hdom'D] at hDeq
      exact ⟨A3, ArenaMono.trans hMono2 hMono3, hInv3,
        fun x h1 h2 => (hWsB3 x h1 h2).trans (hWsB2 x h1 h2),
        hG6_3.trans hG6_2, hG10_3.trans hG10_2, hG41_3.trans hG41_2, hDeq⟩
  · -- Skip instantiation: `idxI ≤ idxJ ∨ lbr(dom) = 0` -> `instantiateRevClosed batch 0 dom = dom`!
    intro hSkip
    have hInstId : VExpr.instantiateRevClosed batch 0 (A.denoteExpr dom) = A.denoteExpr dom := by
      by_cases h1 : idxI > idxJ
      · have hLbr0 : m.read32 (exprAddr dom + 24) = 0 := by
          by_cases h2 : m.read32 (exprAddr dom + 24) > 0
          · simp [h1, h2, boolToU32] at hSkip
          · apply u32_eq_of_toNat
            have : ¬ (0 : UInt32).toNat < (m.read32 (exprAddr dom + 24)).toNat :=
              fun h => h2 (UInt32.lt_iff_toNat_lt.mpr h)
            have h0 : (0 : UInt32).toNat = 0 := rfl; omega
        have hLbrNat : (A.denoteExpr dom).looseBVarRange ≤ 0 := by
          rw [← A.expr_lbr_sound dom hdomV, hLbr0]; exact Nat.le_refl 0
        exact VExpr.instantiateRevClosed_of_lbr_le batch _ 0 hLbrNat
      · have hEqIJ : idxI.toNat - idxJ.toNat = 0 := by
          have : ¬ idxJ.toNat < idxI.toNat := fun h => h1 (UInt32.lt_iff_toNat_lt.mpr h)
          omega
        simp [batch, hEqIJ, VExpr.instantiateRevClosed_nil]
    apply pwp_nil; apply pwp_localGet; apply pwp_localGet
    simp only [Wasm.VCG.initLocals_zero, Wasm.VCG.initLocals_one]
    refine pwp_call (args := [argTy, dom]) (rest := []) O.hEnv237 decode_spec_237 rfl ?_
    refine (chk_require_def_eq_types_ops_pwp O A hInv hargV hdomV).weaken ?_
    intro c3 st3 h3 hcc3 res3 hres3
    obtain ⟨r3, rfl⟩ := takeResults_one_eq hres3
    apply pwp_nil
    intro _ r hr hrne
    simp [takeResults] at hr; subst hr
    obtain ⟨A3, hM3, hI3, hW3, hG6, hG10, hG41, hDeq⟩ := h3 hcc3 r3 hres3 hrne
    rw [hInstId]
    exact ⟨A3, hM3, hI3, hW3, hG6, hG10, hG41, hDeq⟩

/-- Shared tail of `$arg_loop` (lines 44–49 and 118–123): checks `chk_app_check_dom`,
    advances `fTy := chk_expr_c fTy` and `i := i + 1`, and branches (`br depth`) back to `AppArgInv`! -/
theorem app_step_advance_pwp {env : ModuleEnv} {envV : VEnv} {lctx : VLctx}
    (O : AppOps env envV lctx) {m0 g0} (A0 : ArenaValid m0 g0 envV lctx)
    {origRoot spBase : UInt32} {depth : Nat} {locals globals : Nat → UInt32} {mem : ByteMem}
    {A : ArenaValid mem globals envV lctx}
    {frames : List AppFrame} {head : VExpr} {args : List VExpr} {nm : VName} {body : VExpr} {bi : UInt32}
    {Q : CtrlPred}
    (hL1 : locals 1 = spBase) (hBaseLo : 0x3B000000 ≤ spBase.toNat)
    (hG6 : globals 6 = g0 6) (hG41 : globals 41 = 0)
    (hSpLo : 0x3B000000 ≤ (locals 2).toNat)
    (hSpHi : (locals 2).toNat + (locals 4).toNat * 4 ≤ 0x3C000000)
    (hG10 : globals 10 = locals 2 + (locals 4 <<< ((2 : UInt32) &&& 31)))
    (hji : (locals 6).toNat ≤ (locals 5).toNat) (hiLt : (locals 5).toNat < (locals 4).toNat)
    (hMono : ArenaMono A0 A) (hInv : O.inv A)
    (hFr : FramesValid A origRoot spBase frames (locals 2) (locals 0))
    (hRtV : A.exprValid (locals 0)) (hRtSz : sizeOf (A.denoteExpr (locals 0)) < 2 ^ 31)
    (hRtD : A.denoteExpr (locals 0) = mkAppSpine head args)
    (hArgs : ArgsValid A (locals 2) (locals 4).toNat args)
    (hArgsCl : ∀ x ∈ args, x.looseBVarRange = 0)
    (hfV : A.exprValid (locals 10)) (hfSz : sizeOf (A.denoteExpr (locals 10)) < 2 ^ 31)
    (hfD : A.denoteExpr (locals 10) = .forallE nm (A.denoteExpr (locals 11)) body bi)
    (hdomV : A.exprValid (locals 11)) (hdomSz : sizeOf (A.denoteExpr (locals 11)) < 2 ^ 31)
    (hargTyV : A.exprValid (locals 13))
    (hTy : HasType envV lctx (mkAppSpine head (args.take (locals 5).toNat))
      (VExpr.instantiateRevClosed ((args.drop (locals 6).toNat).take ((locals 5).toNat - (locals 6).toNat)) 0
        (A.denoteExpr (locals 10))))
    (hArgTy : HasType envV lctx (args[(locals 5).toNat]'(by have := hArgs.1; omega))
      (A.denoteExpr (locals 13)))
    (hBr : ∀ st, AppArgInv O A0 origRoot spBase st → Q (.br depth) st)
    (hRet0 : ∀ st, takeResults 1 st.stack = some [0] → Q .ret st) :
    PWP env
      [.localGet 13, .localGet 11, .localGet 2, .localGet 5, .localGet 6,
       .call FuncId.chk_app_check_dom, .i32Eqz,
       .ifElse .empty [.localGet 1, .globalSet 10, .i32Const 0, .ret] [],
       .localGet 10, .call FuncId.chk_expr_c, .localSet 10,
       .localGet 5, .i32Const 1, .i32Add, .localSet 5,
       .br depth]
      ⟨locals, globals, mem, []⟩ Q := by
  apply pwp_localGet; apply pwp_localGet; apply pwp_localGet; apply pwp_localGet; apply pwp_localGet
  refine pwp_call (args := [locals 13, locals 11, locals 2, locals 5, locals 6]) (rest := [])
    O.hEnv233 decode_spec_233 rfl ?_
  refine (chk_app_check_dom_ops_pwp O A hInv hargTyV hdomV hdomSz hSpLo hSpHi hji (by omega) hArgs).weaken ?_
  intro c1 st1 h1 hcc1 res1 hres1
  obtain ⟨rDom, rfl⟩ := takeResults_one_eq hres1
  apply pwp_i32Eqz; apply pwp_ifElse
  · intro _
    apply pwp_localGet; apply pwp_globalSet; apply pwp_i32Const; apply pwp_ret
    exact hRet0 _ (by simp [takeResults])
  · intro hDomOk
    have hrDomNe : rDom ≠ 0 := by
      simp only [boolToU32] at hDomOk
      intro h; subst h; simp at hDomOk
    obtain ⟨A1, hMono1, hInv1, hWsB1, hG6_1, hG10_1, hG41_1, hDeq⟩ := h1 hcc1 rDom hres1 hrDomNe
    apply pwp_nil; apply pwp_localGet
    refine pwp_call_exprField A1 O.hEnv209 decode_spec_209 rfl rfl (hMono1.1 _ hfV).1 (by decide) ?_
    apply pwp_localSet; apply pwp_localGet; apply pwp_i32Const; apply pwp_i32Add; apply pwp_localSet
    apply pwp_br
    -- Extract `chk_expr_c(fTy)` validity & denotation (`body`) directly from `A1.expr_node_spec`
    have hSpec1 := A1.expr_node_spec (locals 10) (hMono1.1 _ hfV).1
    have hfD1 : A1.denoteExpr (locals 10) = .forallE nm (A.denoteExpr (locals 11)) body bi :=
      (hMono1.1 _ hfV).2.trans hfD
    simp only [hfD1] at hSpec1
    rcases hSpec1 with ⟨_, _, _, _, hBodyV, hBodyD, _⟩
    have hBodySz : sizeOf body < 2 ^ 31 := by
      rw [hfD] at hfSz
      have : sizeOf body < sizeOf (VExpr.forallE nm (A.denoteExpr (locals 11)) body bi) := by
        simp [VExpr.forallE.sizeOf_spec]; omega
      omega
    -- Typing step via `HasType.app_spine_step` + `O.hasType_sort` + `O.forall_dom_sort`
    let batch := (args.drop (locals 6).toNat).take ((locals 5).toNat - (locals 6).toNat)
    have hBatchCl : ∀ x ∈ batch, x.looseBVarRange = 0 := fun x hx =>
      hArgsCl x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
    have hLen := hArgs.1
    have hArgMem : args[(locals 5).toNat]'(by omega) ∈ args := List.getElem_mem _
    have hArgCl : (args[(locals 5).toNat]'(by omega)).looseBVarRange = 0 := hArgsCl _ hArgMem
    rw [hfD] at hTy
    have hInstForall : VExpr.instantiateRevClosed batch 0 (.forallE nm (A.denoteExpr (locals 11)) body bi) =
        .forallE nm (VExpr.instantiateRevClosed batch 0 (A.denoteExpr (locals 11)))
          (VExpr.instantiateRevClosed batch 1 body) bi := rfl
    have ⟨uF, hFSort⟩ := O.hasType_sort (hInstForall ▸ hTy)
    have ⟨uD, hDomSort⟩ := O.forall_dom_sort hFSort
    have hStep := HasType.app_spine_step hBatchCl hArgCl hTy hArgTy hDeq hDomSort
    have hi1Nat : (locals 5 + 1).toNat = (locals 5).toNat + 1 := by
      rw [UInt32.toNat_add]; have : (1 : UInt32).toNat = 1 := rfl; rw [this]; omega
    have hTakeSucc : args.take ((locals 5).toNat + 1) =
        args.take (locals 5).toNat ++ [args[(locals 5).toNat]'(by omega)] := by
      rw [List.take_succ_eq_append_getElem (by omega)]
    have hBatchSucc : (args.drop (locals 6).toNat).take ((locals 5).toNat + 1 - (locals 6).toNat) =
        batch ++ [args[(locals 5).toNat]'(by omega)] := by
      have hsub : (locals 5).toNat + 1 - (locals 6).toNat = ((locals 5).toNat - (locals 6).toNat) + 1 := by omega
      rw [hsub, List.take_succ_eq_append_getElem (by simp [hLen]; omega)]
      simp [batch, List.getElem_drop, show (locals 6).toNat + ((locals 5).toNat - (locals 6).toNat) = (locals 5).toNat by omega]
    have hSliceFr : memSliceAgree mem st1.mem spBase.toNat (locals 2).toNat :=
      memSliceAgree_of_wsB hWsB1 (by have := hFr.spBase_le; omega) (by omega)
    have hFr1 := hFr.of_mono_slice hMono1 hSliceFr
    have hArgs1 := ArgsValid.of_mono_wsB hMono1 hWsB1 hSpLo hSpHi hArgs
    apply hBr
    refine ⟨rfl, by simp [setAt, hL1], hG6_1.trans hG6, hG41_1.trans hG41,
      A1, ArenaMono.trans hMono hMono1, hInv1,
      by simp [setAt]; exact hSpLo, by simp [setAt]; exact hSpHi,
      by simp [setAt, hG10_1, hG10], by simp [setAt, hi1Nat]; omega, by simp [setAt, hi1Nat]; omega,
      by simp [setAt]; exact (hMono1.1 _ hRtV).1,
      by simp [setAt, (hMono1.1 _ hRtV).2]; exact hRtSz,
      by simp [setAt]; exact hBodyV,
      by simp [setAt, hBodyD]; exact hBodySz,
      frames, head, args, by simp [setAt]; exact hFr1,
      by simp [setAt, (hMono1.1 _ hRtV).2, hRtD],
      by simp [setAt]; exact hArgs1, hArgsCl, ?_⟩
    simp only [setAt, show (5 == 10) = false by decide, show (6 == 5) = false by decide,
      show (6 == 10) = false by decide, show (10 == 5) = false by decide,
      Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, hi1Nat, hBodyD, hTakeSucc, hBatchSucc]
    exact hStep

end Proofs.InferAppBinder
