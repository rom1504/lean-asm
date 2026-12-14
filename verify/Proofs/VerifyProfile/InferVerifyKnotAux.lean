import Proofs.VerifyProfile.VerifyAppBinderLet
import Proofs.VerifyProfile.AuxLeafVerify

/-!
  `Proofs.VerifyProfile.InferVerifyKnotAux` — Wave 28 Track A1:
  Zero-axiom bytecode bindings (`verifyKernelEnv_satisfies_knotAuxBytecodeEnv`),
  real-bytecode leaf discharges (`set_error_pwp_verifyKernelEnv`, `stat_inc_pwp_knotFrame_verify`),
  and the non-recursive auxiliary helper bundle `VerifyKnotAuxOps` on `GeneratedVerify.verifyKernelEnv`.
-/

namespace Proofs.VerifyProfile

open Wasm Wasm.Hoare Kernel Spec Generated.All Generated.Vertical Generated.Decoded
open Proofs.VerticalCore Proofs.VerticalLeaf Proofs.DeclAlloc Proofs.VerticalF2 VerticalSoundnessF2 Proofs.VerticalF3
open Proofs.CoreDttSound Proofs.WhnfDefEqSound
open Proofs.InferAppBinder (ArenaMono)

set_option maxRecDepth 8192 in
theorem verifyKernelEnv_satisfies_knotAuxBytecodeEnv :
    KnotAuxBytecodeEnv GeneratedVerify.verifyKernelEnv where
  h80 := rfl; h118 := rfl; h120 := rfl; h130 := rfl; h131 := rfl; h132 := rfl
  h135 := rfl; h136 := rfl; h208 := rfl; h209 := rfl; h210 := rfl; h211 := rfl
  h212 := rfl; h233 := rfl; h236 := rfl; h239 := rfl

theorem v_dec_4' : Decode.decodeBody spec_4.rawBytes = some ⟨0, Proofs.DeclAlloc.setErrorInstrs⟩ := rfl
theorem v_dec_7' :
    Decode.decodeBody spec_7.rawBytes =
      some ⟨0, [.localGet 0, .localGet 0, .i32Load 2 0, .i32Const 1, .i32Add, .i32Store 2 0]⟩ := rfl
theorem v_dec_187' : Decode.decodeBody spec_187.rawBytes = some ⟨0, Proofs.WhnfDefEqSound.whnfInstrs⟩ := rfl

/-- Real Wasm32 `$set_error` (`spec_4`) on `GeneratedVerify.verifyKernelEnv` with ZERO assumptions. -/
theorem set_error_pwp_verifyKernelEnv (m : ByteMem) (g : Nat → UInt32) (a b c : UInt32) :
    PWP GeneratedVerify.verifyKernelEnv Proofs.DeclAlloc.setErrorInstrs ⟨initLocals [a, b, c], g, m, []⟩
      (fun cc st1 => (cc = .normal ∨ cc = .ret) → st1.stack = [] ∧ st1.mem.sizeBytes = m.sizeBytes) := by
  unfold Proofs.DeclAlloc.setErrorInstrs
  apply Wasm.Hoare.pwp_i32Const; apply Wasm.Hoare.pwp_i32Load; intro _ _ _
  apply Wasm.Hoare.pwp_i32Eqz; apply Wasm.Hoare.pwp_localGet; apply Wasm.Hoare.pwp_i32Eqz
  apply Wasm.Hoare.pwp_i32Or; apply Wasm.Hoare.pwp_ifElse
  · intro _
    apply Wasm.Hoare.pwp_i32Const; apply Wasm.Hoare.pwp_localGet; apply Wasm.Hoare.pwp_i32Store; intro _ _ _ m1 hm1
    apply Wasm.Hoare.pwp_i32Const; apply Wasm.Hoare.pwp_localGet; apply Wasm.Hoare.pwp_i32Store; intro _ _ _ m2 hm2
    apply Wasm.Hoare.pwp_i32Const; apply Wasm.Hoare.pwp_localGet; apply Wasm.Hoare.pwp_i32Store; intro _ _ _ m3 hm3
    apply Wasm.Hoare.pwp_nil; apply Wasm.Hoare.pwp_nil
    exact fun _ => ⟨rfl, (ByteMem.store32_sizeBytes hm3).trans ((ByteMem.store32_sizeBytes hm2).trans (ByteMem.store32_sizeBytes hm1))⟩
  · intro _; apply Wasm.Hoare.pwp_nil; apply Wasm.Hoare.pwp_nil; exact fun _ => ⟨rfl, rfl⟩

/-- Real Wasm32 `$stat_inc` (`spec_7`) on `GeneratedVerify.verifyKernelEnv` with ZERO assumptions. -/
theorem stat_inc_pwp_knotFrame_verify {env : VEnv} {lctx : VLctx} {m : ByteMem} {g : Nat → UInt32}
    (A : ArenaValid m g env lctx) {addr : UInt32} (haddr : addr.toNat + 4 ≤ 0x2C) :
    PWP GeneratedVerify.verifyKernelEnv [.localGet 0, .localGet 0, .i32Load 2 0, .i32Const 1, .i32Add, .i32Store 2 0]
      ⟨initLocals [addr], g, m, []⟩
      (fun c st' => (c = .normal ∨ c = .ret) → st'.stack = [] ∧ st'.globals = g ∧
        (∀ a : UInt32, (a.toNat < addr.toNat ∨ addr.toNat + 4 ≤ a.toNat) → st'.mem.read8 a = m.read8 a) ∧
        ∃ A' : ArenaValid st'.mem st'.globals env lctx, KnotFrame A A') := by
  intro f c st' hev
  rw [byteEvalInstrs_inferHelper_eq subInferHelperEnv_verifyKernelEnv (by rfl : instrsCallsOnly isInferHelperFn _ = true)] at hev
  rw [← byteEvalInstrs_inferHelper_eq subInferHelperEnv_allKernelEnv (by rfl : instrsCallsOnly isInferHelperFn _ = true)] at hev
  exact stat_inc_pwp_knotFrame A haddr f c st' hev

theorem v_knotFrameCore_of_wsB {env lctx} {m m' : ByteMem} {g g' : Nat → UInt32}
    (A : ArenaValid m g env lctx) (hsz : m'.sizeBytes = m.sizeBytes) (hg : ∀ k, k ≠ 10 → g' k = g k)
    (hmem : ∀ x : UInt32, (x.toNat < 0x3B000000 ∨ 0x3C000000 ≤ x.toNat) → m'.read8 x = m.read8 x) :
    KnotFrameCore A (Proofs.InferAppBinder.ArenaValid.of_workStackB_mod A hsz hg hmem) := by
  refine ⟨ArenaMono.refl A, hsz, hg 5 (by decide), hg 40 (by decide), hg 41 (by decide),
    fun x hx1 hx2 => (hmem x (Or.inl (by omega))).symm, fun x hx1 hx2 => (hmem x (Or.inl (by omega))).symm, ?_⟩
  intro hAux e he n ls hde
  have hlt := A.expr_valid_lt e he; have hea := exprAddr_toNat e hlt
  have h8 : (exprAddr e + 8).toNat = (exprAddr e).toNat + 8 := by
    rw [UInt32.toNat_add, show (8 : UInt32).toNat = 8 from rfl]; unfold exprMaxEntries at hlt; omega
  have h12 : (exprAddr e + 12).toNat = (exprAddr e).toNat + 12 := by
    rw [UInt32.toNat_add, show (12 : UInt32).toNat = 12 from rfl]; unfold exprMaxEntries at hlt; omega
  have hr32 : ∀ c : UInt32, c.toNat + 4 ≤ 0x3B000000 → m'.read32 c = m.read32 c := fun c hc =>
    ByteMem.read32_eq_of_read8_eq (hmem c (Or.inl (by omega)))
      (hmem (c + 1) (Or.inl (by rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl]; omega)))
      (hmem (c + 2) (Or.inl (by rw [UInt32.toNat_add, show (2 : UInt32).toNat = 2 from rfl]; omega)))
      (hmem (c + 3) (Or.inl (by rw [UInt32.toNat_add, show (3 : UInt32).toNat = 3 from rfl]; omega)))
  rw [hr32 (exprAddr e + 8) (by unfold exprMaxEntries at hlt; omega),
      hr32 (exprAddr e + 12) (by unfold exprMaxEntries at hlt; omega)]
  exact hAux e he n ls hde

/-- Non-recursive auxiliary helper contracts for `$chk_infer_{app,binder,let}` on
    `GeneratedVerify.verifyKernelEnv`. Note: `$set_error` (`spec_4`), `$stat_inc` (`spec_7`),
    `$r2_ctx_get` (`spec_117`), `$r2_ctx_for` (`spec_121`), `$chk_expr_*` (`spec_206..212`),
    `$r2_inst_rev_closed` (`spec_132`), `$r2_abstract_range` (`spec_136`), `$chk_inst_if_loose`
    (`spec_236`), `$chk_app_check_dom` (`spec_233`), `$chk_require_def_eq_types` (`spec_237`),
    `$r2_lctx_{save,restore}` (`spec_118, 120`), and `$chk_lctx_cleanup` (`spec_239`) are ALL
    discharged directly from real `verifyKernelEnv` bytecode with ZERO assumptions! -/
structure VerifyKnotAuxOps (env : VEnv) (Inv : KnotInv env) where
  inv_wsB : ∀ {m m' : ByteMem} {g g' : Nat → UInt32} {lctx : VLctx} (A : ArenaValid m g env lctx)
    (hsz : m'.sizeBytes = m.sizeBytes) (hg : ∀ k, k ≠ 10 → g' k = g k)
    (hmem : ∀ x : UInt32, (x.toNat < 0x3B000000 ∨ 0x3C000000 ≤ x.toNat) → m'.read8 x = m.read8 x),
    Inv A → Inv (Proofs.InferAppBinder.ArenaValid.of_workStackB_mod A hsz hg hmem)
  lctxRestore_arena : ∀ {m g lctx0 lctxExt} (Aext : ArenaValid m g env lctxExt) (m' : ByteMem)
    (lctxBase : UInt32), Inv Aext → m'.sizeBytes = m.sizeBytes →
    (∀ x : UInt32, (x.toNat < 0x2C ∨ 0x38 ≤ x.toNat) → m'.read8 x = m.read8 x) →
    (∀ id : UInt32, id ≠ 0 → id ≤ lctxBase → VLctx.find? lctx0 id = VLctx.find? lctxExt id) →
    lctxBase.toNat ≤ Kernel.lctxMaxEntries →
    ∃ A0 : ArenaValid m' (setAt g 6 lctxBase) env lctx0,
      A0.exprValid = Aext.exprValid ∧ A0.denoteExpr = Aext.denoteExpr ∧
      A0.lvlValid = Aext.lvlValid ∧ A0.denoteLevel = Aext.denoteLevel ∧
      KnotFrameCore Aext A0 ∧ Inv A0
  inv_expr_ready_bounds : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A →
    ∀ e, A.exprValid e → sizeOf (A.denoteExpr e) < 2 ^ 28 ∧ (g 6).toNat + sizeOf (A.denoteExpr e) < 2 ^ 32
  freshEpoch : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A →
    ∀ s : Nat, s < 4096 →
      m.read32 ((0x38000000 : UInt32) + UInt32.ofNat (s * 16) + 12) ≠ Proofs.SubstRec.nextEpochVal (g 21)
  substCtor : ∀ {m_a g_a lctx_a} (_Aa : ArenaValid m_a g_a env lctx_a) (_floor : Nat)
    (lctx : VLctx) (_m0 : ByteMem) (_g0 : Nat → UInt32) (roBase : UInt32) (roLen : Nat),
    Proofs.SubstRec.SubstCtorContract GeneratedVerify.verifyKernelEnv env lctx roBase roLen
  substCtor_init : ∀ {m_a g_a lctx_a} (Aa : ArenaValid m_a g_a env lctx_a) (floor : Nat)
    {m g lctx} (A : ArenaValid m g env lctx) (roBase : UInt32) (roLen : Nat),
    Inv A → KnotFrameCore Aa A → memAgreeOn m_a m 0x3B000000 floor → floor ≤ (g 10).toNat →
    (substCtor Aa floor lctx m g roBase roLen).inv A
  substCtor_out : ∀ {m_a g_a lctx_a} (Aa : ArenaValid m_a g_a env lctx_a) (floor : Nat)
    {m0 g0 m1 g1 lctx} (A1 : ArenaValid m1 g1 env lctx) (roBase : UInt32) (roLen : Nat),
    (substCtor Aa floor lctx m0 g0 roBase roLen).inv A1 →
    Inv A1 ∧ KnotFrameCore Aa A1 ∧ memAgreeOn m_a m1 0x3B000000 floor ∧ floor ≤ (g1 10).toNat ∧
    memAgreeOn m0 m1 0x3B000000 (g0 10).toNat ∧ g1 6 = g0 6 ∧ g1 10 = g0 10 ∧ g1 41 = g0 41
  -- DTT regularity & weakening
  hasType_sort : ∀ {lctx e ty}, Spec.HasType env lctx e ty → ∃ u, Spec.HasType env lctx ty (.sort u)
  forall_dom_sort : ∀ {lctx nm dom body bi u},
    Spec.HasType env lctx (.forallE nm dom body bi) (.sort u) → ∃ u1, Spec.HasType env lctx dom (.sort u1)
  whnf_type_sort : ∀ {lctx e t w},
    Spec.HasType env lctx e t → Spec.IsDefEq env lctx t w → ∃ u, Spec.HasType env lctx w (.sort u)
  hasType_closed : ∀ {lctx e ty}, Spec.HasType env lctx e ty → ty.looseBVarRange = 0
  defEq_weaken : ∀ {lctx lctxExt t1 t2},
    (∀ id d, VLctx.find? lctx id = some d → VLctx.find? lctxExt id = some d) →
    Spec.IsDefEq env lctx t1 t2 → Spec.IsDefEq env lctxExt t1 t2
  -- Pure `Inv` preservation + remaining leaf/arena/subst helpers on `verifyKernelEnv`
  statInc_inv : ∀ {m m' : ByteMem} {g g' : Nat → UInt32} {lctx} (A : ArenaValid m g env lctx), Inv A → ∀ (idx : UInt32),
    0x18 ≤ idx.toNat ∧ idx.toNat + 4 ≤ 0x2C → g' = g → ∀ (A' : ArenaValid m' g' env lctx), KnotFrame A A' →
      (∀ a : UInt32, (a.toNat < idx.toNat ∨ idx.toNat + 4 ≤ a.toNat) → m'.read8 a = m.read8 a) → Inv A'
  cacheGet_pwp : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ (e ctx : UInt32), A.exprValid e →
    ∃ spec body, GeneratedVerify.verifyKernelEnv FuncId.chk_infer_cache_get = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
      spec.numParams = 2 ∧ spec.numResults = 1 ∧
      PWP GeneratedVerify.verifyKernelEnv body.instrs ⟨initLocals [e, ctx], g, m, []⟩
        (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
          st1.mem = m ∧ st1.globals = g ∧ (r ≠ 0 → A.exprValid r ∧ Spec.HasType env lctx (A.denoteExpr e) (A.denoteExpr r)))
  cacheLookup_pwp : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ (e : UInt32), A.exprValid e →
    ∃ spec body, GeneratedVerify.verifyKernelEnv FuncId.chk_infer_cache_lookup = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
      spec.numParams = 1 ∧ spec.numResults = 1 ∧
      PWP GeneratedVerify.verifyKernelEnv body.instrs ⟨initLocals [e], g, m, []⟩
        (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
          st1.mem = m ∧ st1.globals = g ∧ (r ≠ 0 → A.exprValid r ∧ Spec.HasType env lctx (A.denoteExpr e) (A.denoteExpr r)))
  cachePut_pwp : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ (e ctx ty : UInt32),
    A.exprValid e → A.exprValid ty → Spec.HasType env lctx (A.denoteExpr e) (A.denoteExpr ty) →
    ∃ spec body, GeneratedVerify.verifyKernelEnv FuncId.chk_infer_cache_put = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
      spec.numParams = 3 ∧ spec.numResults = 0 ∧
      PWP GeneratedVerify.verifyKernelEnv body.instrs ⟨initLocals [e, ctx, ty], g, m, []⟩
        (fun cc st1 => (cc = .normal ∨ cc = .ret) → st1.stack = [] ∧ st1.globals = g ∧
          ∃ A1 : ArenaValid st1.mem st1.globals env lctx, KnotFrame A A1 ∧ Inv A1)
  instEq_pwp : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A →
    ∀ (dom ptr len argTy : UInt32) (batch : List VExpr), Proofs.SubstRec.ArgsValid A ptr len.toNat batch →
      ∃ spec body, GeneratedVerify.verifyKernelEnv FuncId.r2_inst_eq_closed = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
        spec.numParams = 5 ∧ spec.numResults = 1 ∧
        PWP GeneratedVerify.verifyKernelEnv body.instrs ⟨initLocals [dom, ptr, len, 0, argTy], g, m, []⟩
          (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
            st1.mem = m ∧ st1.globals = g ∧
            (r ≠ 0 → A.denoteExpr argTy = VExpr.instantiateRevClosed batch 0 (A.denoteExpr dom)))
  lctxPush_pwp : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ (nm ty bi : UInt32), A.exprValid ty →
    ∃ spec body, GeneratedVerify.verifyKernelEnv FuncId.r2_lctx_push = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
      spec.numParams = 4 ∧ spec.numResults = 1 ∧
      PWP GeneratedVerify.verifyKernelEnv body.instrs ⟨initLocals [nm, ty, 0, bi], g, m, []⟩
        (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
          st1.mem.sizeBytes = m.sizeBytes ∧ memAgreeOn m st1.mem 0x3B000000 (g 10).toNat ∧
          st1.globals 10 = g 10 ∧ st1.globals 41 = g 41 ∧
          (r ≠ 0 → r = g 6 + 1 ∧ st1.globals 6 = r ∧ (g 6).toNat + 1 < 2 ^ 32 ∧ VLctx.find? lctx r = none ∧
            ∃ A1 : ArenaValid st1.mem st1.globals env ({ fvarId := r, type := A.denoteExpr ty, val? := none } :: lctx),
              KnotFrameCore A A1 ∧ Inv A1))
  lctxPushLet_pwp : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A →
    ∀ (nm ty val bi : UInt32), A.exprValid ty → A.exprValid val →
      ∃ spec body, GeneratedVerify.verifyKernelEnv FuncId.r2_lctx_push = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
        spec.numParams = 4 ∧ spec.numResults = 1 ∧
        PWP GeneratedVerify.verifyKernelEnv body.instrs ⟨initLocals [nm, ty, val, bi], g, m, []⟩
          (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
            st1.mem.sizeBytes = m.sizeBytes ∧ memAgreeOn m st1.mem 0x3B000000 (g 10).toNat ∧
            st1.globals 10 = g 10 ∧ st1.globals 41 = g 41 ∧
            (r ≠ 0 → r = g 6 + 1 ∧ st1.globals 6 = r ∧ (g 6).toNat + 1 < 2 ^ 32 ∧ VLctx.find? lctx r = none ∧
              ∃ A1 : ArenaValid st1.mem st1.globals env ({ fvarId := r, type := A.denoteExpr ty, val? := some (A.denoteExpr val) } :: lctx),
                KnotFrameCore A A1 ∧ Inv A1))
  mkFVar_pwp : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ (fid : UInt32),
    ∃ spec body, GeneratedVerify.verifyKernelEnv FuncId.expr_mk_fvar = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
      spec.numParams = 1 ∧ spec.numResults = 1 ∧
      PWP GeneratedVerify.verifyKernelEnv body.instrs ⟨initLocals [fid], g, m, []⟩
        (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
          ∃ A1 : ArenaValid st1.mem st1.globals env lctx, KnotFrame A A1 ∧ Inv A1 ∧ A1.exprValid r ∧ A1.denoteExpr r = .fvar fid)
  mkSort_pwp : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ (u : UInt32), A.lvlValid u →
    ∃ spec body, GeneratedVerify.verifyKernelEnv FuncId.expr_mk_sort = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
      spec.numParams = 1 ∧ spec.numResults = 1 ∧
      PWP GeneratedVerify.verifyKernelEnv body.instrs ⟨initLocals [u], g, m, []⟩
        (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
          ∃ A1 : ArenaValid st1.mem st1.globals env lctx, KnotFrame A A1 ∧ Inv A1 ∧ A1.exprValid r ∧ A1.denoteExpr r = .sort (A.denoteLevel u))
  mkForall_pwp : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A →
    ∀ (nm dom bd bi : UInt32), A.exprValid dom → A.exprValid bd →
      ∃ spec body, GeneratedVerify.verifyKernelEnv FuncId.expr_mk_forall = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
        spec.numParams = 4 ∧ spec.numResults = 1 ∧
        PWP GeneratedVerify.verifyKernelEnv body.instrs ⟨initLocals [nm, dom, bd, bi], g, m, []⟩
          (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
            ∃ A1 : ArenaValid st1.mem st1.globals env lctx, KnotFrame A A1 ∧ Inv A1 ∧ A1.exprValid r ∧
              A1.denoteExpr r = .forallE nm (A.denoteExpr dom) (A.denoteExpr bd) bi)
  lvlSucc_pwp : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ (l : UInt32), A.lvlValid l →
    ∃ spec body, GeneratedVerify.verifyKernelEnv FuncId.level_mk_succ = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
      spec.numParams = 1 ∧ spec.numResults = 1 ∧
      PWP GeneratedVerify.verifyKernelEnv body.instrs ⟨initLocals [l], g, m, []⟩
        (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
          ∃ A1 : ArenaValid st1.mem st1.globals env lctx, KnotFrame A A1 ∧ Inv A1 ∧ A1.lvlValid r ∧ A1.denoteLevel r = .succ (A.denoteLevel l))
  lvlEquiv_pwp : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ (l1 l2 : UInt32), A.lvlValid l1 → A.lvlValid l2 →
    ∃ spec body, GeneratedVerify.verifyKernelEnv FuncId.level_is_equiv = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
      spec.numParams = 2 ∧ spec.numResults = 1 ∧
      PWP GeneratedVerify.verifyKernelEnv body.instrs ⟨initLocals [l1, l2], g, m, []⟩
        (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
          ∃ A1 : ArenaValid st1.mem st1.globals env lctx, KnotFrame A A1 ∧ Inv A1 ∧ (r ≠ 0 → (A.denoteLevel l1).isEquiv (A.denoteLevel l2)))
  lvlImax_pwp : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ (l1 l2 : UInt32), A.lvlValid l1 → A.lvlValid l2 →
    ∃ spec body, GeneratedVerify.verifyKernelEnv FuncId.level_mk_imax = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
      spec.numParams = 2 ∧ spec.numResults = 1 ∧
      PWP GeneratedVerify.verifyKernelEnv body.instrs ⟨initLocals [l1, l2], g, m, []⟩
        (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
          ∃ A1 : ArenaValid st1.mem st1.globals env lctx, KnotFrame A A1 ∧ Inv A1 ∧ A1.lvlValid r ∧ A1.denoteLevel r = .imax (A.denoteLevel l1) (A.denoteLevel l2))
  abstract1_pwp : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ (e fid : UInt32), A.exprValid e →
    ∃ spec body, GeneratedVerify.verifyKernelEnv FuncId.expr_abstract1 = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
      spec.numParams = 2 ∧ spec.numResults = 1 ∧
      PWP GeneratedVerify.verifyKernelEnv body.instrs ⟨initLocals [e, fid], g, m, []⟩
        (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
          ∃ A1 : ArenaValid st1.mem st1.globals env lctx, KnotFrame A A1 ∧ Inv A1 ∧ A1.exprValid r ∧ A1.denoteExpr r = (A.denoteExpr e).abstract1 fid)
  instantiate1_pwp : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ (e val : UInt32), A.exprValid e → A.exprValid val →
    ∃ spec body, GeneratedVerify.verifyKernelEnv FuncId.expr_instantiate1 = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
      spec.numParams = 2 ∧ spec.numResults = 1 ∧
      PWP GeneratedVerify.verifyKernelEnv body.instrs ⟨initLocals [e, val], g, m, []⟩
        (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
          ∃ A1 : ArenaValid st1.mem st1.globals env lctx, KnotFrame A A1 ∧ Inv A1 ∧ A1.exprValid r ∧ A1.denoteExpr r = (A.denoteExpr e).instantiate1 (A.denoteExpr val))
  checkType_pwpn : ∀ n, VerifyKnotState env Inv n →
    ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ (e ty : UInt32), A.exprValid e → A.exprValid ty →
      ∃ spec body, GeneratedVerify.verifyKernelEnv FuncId.chk_check_type = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
        spec.numParams = 2 ∧ spec.numResults = 1 ∧
        PWPn GeneratedVerify.verifyKernelEnv n body.instrs ⟨initLocals [e, ty], g, m, []⟩
          (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] → r ≠ 0 →
            ∃ A1 : ArenaValid st1.mem st1.globals env lctx, KnotFrame A A1 ∧ Inv A1 ∧ Spec.HasType env lctx (A.denoteExpr e) (A.denoteExpr ty))

end Proofs.VerifyProfile
