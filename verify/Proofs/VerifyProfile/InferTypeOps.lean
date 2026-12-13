import Proofs.CoreDttSound.RecursionKnot
import Proofs.WhnfDefEqSound.PwpnRules
import Proofs.VerifyProfile.Init

/-!
  `Proofs.VerifyProfile.InferTypeOps` — Wave 27 Track B1:
  Bytecode environment (`InferTypeBytecodeEnv`), auxiliary helper bundle (`InferTypeAuxOps`),
  recursive knot callee bundle (`InferTypeKnotCallees`), and real-bytecode `PWPn` leaf call rules
  for `$infer_type` (`spec_244`), shared across BOTH `allKernelEnv` and `verifyKernelEnv`.
-/

namespace Proofs.VerifyProfile

open Wasm Wasm.Hoare Kernel Spec Generated.All Generated.Vertical Generated.Decoded
open Proofs.VerticalCore Proofs.VerticalLeaf Proofs.DeclAlloc Proofs.VerticalF2 Proofs.VerticalF3
open Proofs.CoreDttSound Proofs.WhnfDefEqSound Proofs.KernelWitness
open Proofs.InferAppBinder (ArenaMono chkInferAppInstrs
  decode_spec_206 decode_spec_207 decode_spec_241 decode_spec_242)

-- =============================================================================
-- 1. Bytecode Environment (`InferTypeBytecodeEnv`) — Identical on `all` & `verify`
-- =============================================================================

/-- Purely syntactic Wasm32 bytecode bindings for `$infer_type` (`spec_244`) and its
    directly-decoded callees. Satisfied by `rfl` on BOTH `allKernelEnv` and `verifyKernelEnv`. -/
structure InferTypeBytecodeEnv (envM : ModuleEnv) : Prop where
  h4   : envM FuncId.set_error = some spec_4
  h7   : envM FuncId.stat_inc = some spec_7
  h18  : envM FuncId.lctx_get_type = some spec_18
  h206 : envM FuncId.chk_expr_tag = some spec_206
  h207 : envM FuncId.chk_expr_a = some spec_207
  h208 : envM FuncId.chk_expr_b = some spec_208
  h209 : envM FuncId.chk_expr_c = some spec_209
  h210 : envM FuncId.chk_expr_d = some spec_210
  h213 : envM FuncId.chk_decl_addr = some spec_213
  h234 : envM FuncId.chk_infer_app = some spec_234
  h241 : envM FuncId.chk_infer_lam = some spec_241
  h242 : envM FuncId.chk_infer_forall = some spec_242
  h243 : envM FuncId.chk_infer_let = some spec_243
  h244 : envM FuncId.infer_type = some spec_244

set_option maxRecDepth 8192 in
theorem allKernelEnv_inferTypeBytecodeEnv : InferTypeBytecodeEnv allKernelEnv where
  h4 := rfl; h7 := rfl; h18 := rfl; h206 := rfl; h207 := rfl; h208 := rfl; h209 := rfl
  h210 := rfl; h213 := rfl; h234 := rfl; h241 := rfl; h242 := rfl; h243 := rfl; h244 := rfl

set_option maxRecDepth 8192 in
theorem verifyKernelEnv_inferTypeBytecodeEnv :
    InferTypeBytecodeEnv GeneratedVerify.verifyKernelEnv where
  h4 := rfl; h7 := rfl; h18 := rfl; h206 := rfl; h207 := rfl; h208 := rfl; h209 := rfl
  h210 := rfl; h213 := rfl; h234 := rfl; h241 := rfl; h242 := rfl; h243 := rfl; h244 := rfl

-- =============================================================================
-- 2. Non-Recursive Auxiliary Callees & Recursive Knot Callers for `$infer_type`
-- =============================================================================

/-- Non-recursive auxiliary helper contracts for `$infer_type` (`spec_244`) on `envM`. -/
structure InferTypeAuxOps (envM : ModuleEnv) (env : VEnv) (Inv : KnotInv env) where
  statInc_inv : ∀ {m m' : ByteMem} {g g' : Nat → UInt32} {lctx} (A : ArenaValid m g env lctx),
    Inv A → ∀ (idx : UInt32), 0x18 ≤ idx.toNat ∧ idx.toNat + 4 ≤ 0x2C → g' = g →
    ∀ (A' : ArenaValid m' g' env lctx), KnotFrame A A' →
      (∀ a : UInt32, (a.toNat < idx.toNat ∨ idx.toNat + 4 ≤ a.toNat) → m'.read8 a = m.read8 a) → Inv A'
  r2CtxGet_pwp : ∀ (m : ByteMem) (g : Nat → UInt32),
    ∃ spec body, envM FuncId.r2_ctx_get = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
      spec.numParams = 0 ∧ spec.numResults = 1 ∧
      PWP envM body.instrs ⟨initLocals [], g, m, []⟩
        (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] → st1.mem = m ∧ st1.globals = g)
  r2CtxFor_pwp : ∀ (m : ByteMem) (g : Nat → UInt32) (e : UInt32),
    ∃ spec body, envM FuncId.r2_ctx_for = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
      spec.numParams = 1 ∧ spec.numResults = 1 ∧
      PWP envM body.instrs ⟨initLocals [e], g, m, []⟩
        (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] → st1.mem = m ∧ st1.globals = g)
  cacheGet_pwp : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ (e ctx : UInt32), A.exprValid e →
    ∃ spec body, envM FuncId.chk_infer_cache_get = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
      spec.numParams = 2 ∧ spec.numResults = 1 ∧
      PWP envM body.instrs ⟨initLocals [e, ctx], g, m, []⟩
        (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
          st1.mem = m ∧ st1.globals = g ∧ (r ≠ 0 → A.exprValid r ∧ Spec.HasType env lctx (A.denoteExpr e) (A.denoteExpr r)))
  cachePut_pwp : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ (e ctx ty : UInt32),
    A.exprValid e → A.exprValid ty → Spec.HasType env lctx (A.denoteExpr e) (A.denoteExpr ty) →
    ∃ spec body, envM FuncId.chk_infer_cache_put = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
      spec.numParams = 3 ∧ spec.numResults = 0 ∧
      PWP envM body.instrs ⟨initLocals [e, ctx, ty], g, m, []⟩
        (fun cc st1 => (cc = .normal ∨ cc = .ret) → st1.stack = [] ∧ st1.globals = g ∧
          ∃ A1 : ArenaValid st1.mem st1.globals env lctx, KnotFrame A A1 ∧ Inv A1)
  lvlSucc_pwp : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ (l : UInt32), A.lvlValid l →
    ∃ spec body, envM FuncId.level_mk_succ = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
      spec.numParams = 1 ∧ spec.numResults = 1 ∧
      PWP envM body.instrs ⟨initLocals [l], g, m, []⟩
        (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
          ∃ A1 : ArenaValid st1.mem st1.globals env lctx, KnotFrame A A1 ∧ Inv A1 ∧ A1.lvlValid r ∧
            A1.denoteLevel r = .succ (A.denoteLevel l))
  mkSort_pwp : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ (u : UInt32), A.lvlValid u →
    ∃ spec body, envM FuncId.expr_mk_sort = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
      spec.numParams = 1 ∧ spec.numResults = 1 ∧
      PWP envM body.instrs ⟨initLocals [u], g, m, []⟩
        (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
          ∃ A1 : ArenaValid st1.mem st1.globals env lctx, KnotFrame A A1 ∧ Inv A1 ∧ A1.exprValid r ∧
            A1.denoteExpr r = .sort (A.denoteLevel u))
  envFind_pwp : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ (nm : UInt32),
    ∃ spec body, envM FuncId.env_find = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
      spec.numParams = 1 ∧ spec.numResults = 1 ∧
      PWP envM body.instrs ⟨initLocals [nm], g, m, []⟩
        (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ did, takeResults 1 st1.stack = some [did] →
          st1.mem = m ∧ st1.globals = g ∧
          (did ≠ 0 → did.toNat < declMaxEntries ∧
            ∃ d : VDecl, VEnv.find? env nm = some d ∧
              m.read32 (declAddr did + 12) = UInt32.ofNat d.lparams.length ∧
              d.lparams.length < 2 ^ 32 ∧
              A.exprValid (m.read32 (declAddr did + 16)) ∧
              A.denoteExpr (m.read32 (declAddr did + 16)) = d.type))
  substLevels_pwp : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A →
    ∀ (tyIdx lpOff lvlsOff lvlsLen : UInt32) (d : VDecl) (ls : List VLevel),
      A.exprValid tyIdx → A.denoteExpr tyIdx = d.type → ls.length = d.lparams.length →
      lvlsLen.toNat = ls.length →
      ∃ spec body, envM FuncId.r2_subst_levels = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
        spec.numParams = 4 ∧ spec.numResults = 1 ∧
        PWP envM body.instrs ⟨initLocals [tyIdx, lpOff, lvlsOff, lvlsLen], g, m, []⟩
          (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
            ∃ A1 : ArenaValid st1.mem st1.globals env lctx, KnotFrame A A1 ∧ Inv A1 ∧
              (r ≠ 0 → A1.exprValid r ∧ A1.denoteExpr r = d.type.substLevels d.lparams ls))
  mkNameU32x2_pwp : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ (a b c d : UInt32),
    ∃ spec body, envM FuncId.chk_mk_name_u32x2 = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
      spec.numParams = 4 ∧ spec.numResults = 1 ∧
      PWP envM body.instrs ⟨initLocals [a, b, c, d], g, m, []⟩
        (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ nm, takeResults 1 st1.stack = some [nm] →
          ∃ A1 : ArenaValid st1.mem st1.globals env lctx, KnotFrame A A1 ∧ Inv A1 ∧
            (∀ decl : VDecl, VEnv.find? env nm = some decl → decl.lparams = []))
  mkConst_pwp : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ (nm : UInt32),
    ∃ spec body, envM FuncId.expr_mk_const = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
      spec.numParams = 3 ∧ spec.numResults = 1 ∧
      PWP envM body.instrs ⟨initLocals [nm, 0, 0], g, m, []⟩
        (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
          ∃ A1 : ArenaValid st1.mem st1.globals env lctx, KnotFrame A A1 ∧ Inv A1 ∧
            (r ≠ 0 → A1.exprValid r ∧ A1.denoteExpr r = .const nm []))
  inferProj_pwpn : ∀ (n : Nat) {m g lctx} (A : ArenaValid m g env lctx), Inv A →
    ∀ (e : UInt32), A.exprValid e → (A.denoteExpr e).tag = 10 → InferReady0 g (A.denoteExpr e) →
    ∃ spec body, envM FuncId.chk_infer_proj = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
      spec.numParams = 1 ∧ spec.numResults = 1 ∧
      PWPn envM n body.instrs ⟨initLocals [e], g, m, []⟩ (InferPost Inv A e)
  spOverflow_binder : ∀ (n : Nat) {m g lctx} (A : ArenaValid m g env lctx), Inv A →
    ∀ (e : UInt32), A.exprValid e → 0x3BFFFFF0 < (g 10).toNat → InferReady0 g (A.denoteExpr e) →
    PWPn envM n Proofs.InferAppBinder.chkInferLamInstrs ⟨initLocals [e], g, m, []⟩ (InferPost Inv A e) ∧
    PWPn envM n Proofs.InferAppBinder.chkInferForallInstrs ⟨initLocals [e], g, m, []⟩ (InferPost Inv A e) ∧
    PWPn envM n body_chk_infer_let.instrs ⟨initLocals [e], g, m, []⟩ (InferPost Inv A e)

/-- The 5 recursive knot callees invoked by `$infer_type` (`spec_244`), all supplied directly
    from `CoreDttKnotState` at fuel `n`. -/
structure InferTypeKnotCallees (envM : ModuleEnv) (env : VEnv) (Inv : KnotInv env) (n : Nat) : Prop where
  inferType : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ e, A.exprValid e →
    InferReady0 g (A.denoteExpr e) → PWPn envM n ast_244 ⟨initLocals [e], g, m, []⟩ (InferPost Inv A e)
  inferApp : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ e, A.exprValid e →
    InferReady0 g (A.denoteExpr e) → PWPn envM n chkInferAppInstrs ⟨initLocals [e], g, m, []⟩ (InferPost Inv A e)
  inferLam : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ e, A.exprValid e →
    InferReady g (A.denoteExpr e) → PWPn envM n Proofs.InferAppBinder.chkInferLamInstrs ⟨initLocals [e], g, m, []⟩ (InferPost Inv A e)
  inferForall : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ e, A.exprValid e →
    InferReady g (A.denoteExpr e) → PWPn envM n Proofs.InferAppBinder.chkInferForallInstrs ⟨initLocals [e], g, m, []⟩ (InferPost Inv A e)
  inferLet : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ e, A.exprValid e →
    InferReady g (A.denoteExpr e) → PWPn envM n body_chk_infer_let.instrs ⟨initLocals [e], g, m, []⟩ (InferPost Inv A e)

-- =============================================================================
-- 3. Small Real-Bytecode Helper Lemmas (Zero Assumptions)
-- =============================================================================

theorem dec_4_it   : Decode.decodeBody spec_4.rawBytes   = some ⟨0, Proofs.DeclAlloc.setErrorInstrs⟩ := rfl
theorem dec_7_it   : Decode.decodeBody spec_7.rawBytes   = some ⟨0, [.localGet 0, .localGet 0, .i32Load 2 0, .i32Const 1, .i32Add, .i32Store 2 0]⟩ := rfl
theorem dec_18_it  : Decode.decodeBody spec_18.rawBytes  = some ⟨0, ast_18⟩ := rfl
theorem dec_208_it : Decode.decodeBody spec_208.rawBytes = some ⟨0, [.i32Const 0x06800008, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]⟩ := rfl
theorem dec_209_it : Decode.decodeBody spec_209.rawBytes = some ⟨0, [.i32Const 0x0680000C, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]⟩ := rfl
theorem dec_210_it : Decode.decodeBody spec_210.rawBytes = some ⟨0, [.i32Const 0x06800010, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]⟩ := rfl
theorem dec_213_it : Decode.decodeBody spec_213.rawBytes = some ⟨0, ast_213⟩ := rfl

theorem pwpn_call_set_error_it {envM n g m a b c locs rest is Q}
    (h4 : envM FuncId.set_error = some spec_4)
    (hk : ∀ g' m', PWPn envM n is ⟨locs, g', m', rest⟩ Q) :
    PWPn envM n (.call FuncId.set_error :: is) ⟨locs, g, m, c :: b :: a :: rest⟩ Q := by
  refine pwpn_call_step_le h4 (fun bd h => Option.some.inj (h.symm.trans dec_4_it)) rfl
    (fun _ _ _ _ _ => trivial) ?_
  intro _ st' _ _ rv hrv
  simp only [spec_4, takeResults, Option.some.injEq] at hrv; subst hrv; exact hk st'.globals st'.mem

theorem pwpn_call_stat_inc_it {envM env Inv n m g lctx}
    (h7 : envM FuncId.stat_inc = some spec_7)
    (aux : InferTypeAuxOps envM env Inv) (A : ArenaValid m g env lctx) (hI : Inv A)
    {addr : UInt32} (hlo : 0x18 ≤ addr.toNat) (hhi : addr.toNat + 4 ≤ 0x2C) {locs rest is Q}
    (hk : ∀ m' (A' : ArenaValid m' g env lctx), KnotFrame A A' → Inv A' →
      PWPn envM n is ⟨locs, g, m', rest⟩ Q) :
    PWPn envM n (.call FuncId.stat_inc :: is) ⟨locs, g, m, addr :: rest⟩ Q := by
  have hbody : PWP envM [.localGet 0, .localGet 0, .i32Load 2 0, .i32Const 1, .i32Add, .i32Store 2 0]
      ⟨initLocals [addr], g, m, []⟩
      (fun c st' => (c = .normal ∨ c = .ret) → st'.stack = [] ∧ st'.globals = g ∧
        (∀ a : UInt32, (a.toNat < addr.toNat ∨ addr.toNat + 4 ≤ a.toNat) → st'.mem.read8 a = m.read8 a) ∧
        ∃ A' : ArenaValid st'.mem st'.globals env lctx, KnotFrame A A') := by
    apply pwp_localGet; apply pwp_localGet; apply pwp_i32Load; intro _ _ _
    apply pwp_i32Const; apply pwp_i32Add; apply pwp_i32Store; intro ea hea _ m' hm'
    have heaEq : ea = addr := by simp [effectiveAddr, initLocals] at hea; exact hea.2.symm
    subst heaEq
    have hdisj : ∀ x : UInt32, 0x2C ≤ x.toNat → m'.read8 x = m.read8 x := fun x hx =>
      ByteMem.read8_store32_disjoint hm' (by omega) (Or.inr (by omega))
    have hr32 : ∀ c : UInt32, 0x2C ≤ c.toNat → c.toNat + 4 ≤ 2 ^ 32 → m'.read32 c = m.read32 c := fun c hc hnw =>
      ByteMem.read32_eq_of_read8_eq (hdisj c hc)
        (hdisj (c + 1) (by rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl]; omega))
        (hdisj (c + 2) (by rw [UInt32.toNat_add, show (2 : UInt32).toNat = 2 from rfl]; omega))
        (hdisj (c + 3) (by rw [UInt32.toNat_add, show (3 : UInt32).toNat = 3 from rfl]; omega))
    let A' : ArenaValid m' g env lctx :=
      A.preserveDisjoint (ByteMem.store32_sizeBytes hm')
        (fun x hx _ => (hdisj x hx).symm) (fun x hx _ => (hdisj x (by omega)).symm)
        (fun x hx _ => (hdisj x (by omega)).symm) (fun s hs => by
          dsimp only
          have hsh : (s <<< 4).toNat = s.toNat * 16 := by
            rw [UInt32.toNat_shiftLeft, show (4 : UInt32).toNat % 32 = 4 by decide, Nat.shiftLeft_eq]; omega
          have hbase : ((0x36000000 : UInt32) + (s <<< 4)).toNat = 0x36000000 + s.toNat * 16 := by
            rw [UInt32.toNat_add, hsh, show (0x36000000 : UInt32).toNat = 0x36000000 from rfl]; omega
          have hc0 := hr32 ((0x36000000 : UInt32) + (s <<< 4)) (by omega) (by omega)
          have hcOff : ∀ off : UInt32, off.toNat ≤ 12 → m'.read32 ((0x36000000 : UInt32) + (s <<< 4) + off) =
              m.read32 ((0x36000000 : UInt32) + (s <<< 4) + off) := fun off hoff =>
            hr32 _ (by rw [UInt32.toNat_add, hbase]; omega) (by rw [UInt32.toNat_add, hbase]; omega)
          intro heV hep hlk hval hty
          rw [hc0] at heV hlk; rw [hcOff 4 (by decide)] at hlk; rw [hcOff 8 (by decide)] at hval hty
          rw [hcOff 12 (by decide)] at hep
          rw [r2CtxForKey_eq_of_memAgreeOn (A.expr_valid_lt _ heV) A.lctx_sp_bound
            (fun x hx _ => (hdisj x hx).symm) (fun x hx _ => (hdisj x (by omega)).symm)] at hlk
          rw [hc0, hcOff 8 (by decide)]; exact A.infer_cache_sound s hs heV hep hlk hval hty)
    apply pwp_nil
    refine fun _ => ⟨rfl, rfl, fun a ha => ByteMem.read8_store32_disjoint hm' (by omega) ha,
      A', ArenaMono.refl A, ByteMem.store32_sizeBytes hm', rfl, rfl, rfl, rfl, rfl,
      fun x hx _ => (hdisj x (by omega)).symm, fun x hx _ => (hdisj x (by omega)).symm,
      fun x hx _ => (hdisj x (by omega)).symm, fun hAux e he nm ls hde => ?_⟩
    have hlt := A.expr_valid_lt e he; have hea2 := exprAddr_toNat e hlt
    have h8 : (exprAddr e + 8).toNat = (exprAddr e).toNat + 8 := by
      rw [UInt32.toNat_add, show (8 : UInt32).toNat = 8 from rfl]; unfold exprMaxEntries at hlt; omega
    have h12 : (exprAddr e + 12).toNat = (exprAddr e).toNat + 12 := by
      rw [UInt32.toNat_add, show (12 : UInt32).toNat = 12 from rfl]; unfold exprMaxEntries at hlt; omega
    rw [hr32 (exprAddr e + 8) (by omega) (by unfold exprMaxEntries at hlt; omega),
        hr32 (exprAddr e + 12) (by omega) (by unfold exprMaxEntries at hlt; omega)]
    exact hAux e he nm ls hde
  refine pwpn_call_step_le h7 (fun bd h => Option.some.inj (h.symm.trans dec_7_it)) rfl (fun f _ => hbody f) ?_
  intro cb st' hcb hPost rv hrv
  obtain ⟨_, hg, hdisj, A', hKF⟩ := hPost hcb
  simp only [spec_7, takeResults, Option.some.injEq] at hrv; subst hrv; cases hg
  exact hk st'.mem A' hKF (aux.statInc_inv A hI addr ⟨hlo, hhi⟩ rfl A' hKF hdisj)

theorem pwpn_call_exprField_it {envM env lctx m g n fidx spec off e locs rest is Q}
    (A : ArenaValid m g env lctx) (heV : A.exprValid e) (hoff : off.toNat ≤ 28)
    (henv : envM fidx = some spec)
    (hdec : Decode.decodeBody spec.rawBytes = some ⟨0, [.i32Const ((0x06800000 : UInt32) + off), .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]⟩)
    (hp : spec.numParams = 1) (hr : spec.numResults = 1)
    (hk : PWPn envM n is ⟨locs, g, m, m.read32 (exprAddr e + off) :: rest⟩ Q) :
    PWPn envM n (.call fidx :: is) ⟨locs, g, m, e :: rest⟩ Q := by
  have hP : PWPn envM n [.i32Const ((0x06800000 : UInt32) + off), .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]
      ⟨initLocals [e], g, m, []⟩ (fun _ s => s.globals = g ∧ s.mem = m ∧ s.stack = [m.read32 (exprAddr e + off)]) :=
    fun f _ => Proofs.InferAppBinder.exprField_pwp A heV off hoff ⟨rfl, rfl, rfl⟩ f
  refine pwpn_call_step_le henv (fun bd h => Option.some.inj (h.symm.trans hdec)) (by rw [hp]; rfl) hP ?_
  intro _ st' _ ⟨hg, hm, hstk⟩ rv hrv
  rw [hstk, hr] at hrv; simp only [takeResults, Option.some.injEq] at hrv; subst hrv hg hm; exact hk

theorem pwpn_call_lctx_get_type_it {envM env lctx m g n id locs rest is Q}
    (A : ArenaValid m g env lctx) (h18 : envM FuncId.lctx_get_type = some spec_18)
    (hid : id.toNat ≤ Kernel.lctxMaxEntries)
    (hk : PWPn envM n is ⟨locs, g, m, m.read32 (lctxAddr id) :: rest⟩ Q) :
    PWPn envM n (.call FuncId.lctx_get_type :: is) ⟨locs, g, m, id :: rest⟩ Q := by
  have hP : PWP envM ast_18 ⟨initLocals [id], g, m, []⟩
      (fun _ s => s.globals = g ∧ s.mem = m ∧ s.stack = [m.read32 (lctxAddr id)]) := by
    unfold ast_18
    apply pwp_i32Const; apply pwp_localGet; apply pwp_i32Const; apply pwp_i32Shl; apply pwp_i32Add; apply pwp_i32Load
    intro ea hea _; apply pwp_nil
    have heaEq : ea = lctxAddr id := by
      unfold effectiveAddr at hea
      simp only [initLocals, List.getD, List.getElem?_cons_zero, Option.getD_some,
        show (0 : UInt32).toNat = 0 from rfl] at hea
      split at hea <;> cases hea; rw [UInt32.zero_add]; rfl
    subst heaEq; exact ⟨rfl, rfl, rfl⟩
  refine pwpn_call_step_le h18 (fun bd h => Option.some.inj (h.symm.trans dec_18_it)) rfl (fun f _ => hP f) ?_
  intro _ st' _ ⟨hg, hm, hstk⟩ rv hrv
  rw [hstk] at hrv; simp only [spec_18, takeResults, Option.some.injEq] at hrv; subst hrv hg hm; exact hk

theorem pwpn_call_decl_addr_it {envM m g n did locs rest is Q}
    (h213 : envM FuncId.chk_decl_addr = some spec_213)
    (hk : PWPn envM n is ⟨locs, g, m, declAddr did :: rest⟩ Q) :
    PWPn envM n (.call FuncId.chk_decl_addr :: is) ⟨locs, g, m, did :: rest⟩ Q := by
  have hP : PWP envM ast_213 ⟨initLocals [did], g, m, []⟩
      (fun _ s => s.globals = g ∧ s.mem = m ∧ s.stack = [declAddr did]) := by
    unfold ast_213
    apply pwp_i32Const; apply pwp_localGet; apply pwp_i32Const; apply pwp_i32Shl; apply pwp_i32Add; apply pwp_nil
    exact ⟨rfl, rfl, rfl⟩
  refine pwpn_call_step_le h213 (fun bd h => Option.some.inj (h.symm.trans dec_213_it)) rfl (fun f _ => hP f) ?_
  intro _ st' _ ⟨hg, hm, hstk⟩ rv hrv
  rw [hstk] at hrv; simp only [spec_213, takeResults, Option.some.injEq] at hrv; subst hrv hg hm; exact hk

theorem inferPost_ret0 {env Inv m g lctx} {A : ArenaValid m g env lctx} {e : UInt32} {locs g' m'} :
    InferPost Inv A e .ret ⟨locs, g', m', [0]⟩ := by
  intro _ ty htk hne; simp only [takeResults, Option.some.injEq, List.cons.injEq, and_true] at htk
  exact absurd htk.symm hne

theorem inferPost_single {env Inv m g lctx} {A : ArenaValid m g env lctx} {e ty : UInt32}
    {m' : ByteMem} {g' : Nat → UInt32} {locs : Nat → UInt32} {c : Control}
    (A' : ArenaValid m' g' env lctx) (hF : KnotFrame A A') (hInv : Inv A')
    (hOk : ty ≠ 0 → A'.exprValid ty ∧ Spec.HasType env lctx (A.denoteExpr e) (A'.denoteExpr ty)) :
    InferPost Inv A e c ⟨locs, g', m', [ty]⟩ := by
  intro _ ty' htk hne; simp only [takeResults, Option.some.injEq, List.cons.injEq, and_true] at htk; subst htk
  obtain ⟨hv, ht⟩ := hOk hne; exact ⟨A', hF, hInv, hv, ht⟩

theorem inferReady0_mdata {g : Nat → UInt32} {inn : VExpr}
    (h : InferReady0 g (.mdata inn)) : InferReady0 g inn := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7⟩
  have hsz : sizeOf inn < sizeOf (VExpr.mdata inn) := by simp [VExpr.mdata.sizeOf_spec]
  exact ⟨h1, by omega, h3, h4, by omega, h6, fun id hid => h7 id hid⟩

end Proofs.VerifyProfile
