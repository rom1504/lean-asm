import Proofs.InferAppBinder.AppArgCheck

/-!
  `Proofs.InferAppBinder.AppOpsN` — Fuel-Indexed `PWPn` Callee Interface &
  Below-SP Frame-Stack Invariants for `$chk_infer_app` (func 234, `spec_234`).

  Upgrades `AppOps` to native fuel-indexed `Wasm.Hoare.PWPn`:
  - Recursive callees (`infer_type`, `whnf`, `chk_check_type`, `is_def_eq_types`) use
    `PWPn env fuelN` with realistic below-SP Work Stack B preservation
    `memAgreeOn m st1.mem 0x3B000000 (g 10).toNat`.
  - Non-recursive callees remain full `PWP` and lift to `PWPn env fuelN` via `.to_pwpn`.
  - `FramesFresh` tracks `sizeOf ≤ origSz` and `occursFVar` freshness across suspended
    parent frames independently of `ArenaValid`.
-/

namespace Proofs.InferAppBinder

open Wasm Wasm.Hoare Wasm.VCG Spec Generated.All Generated.Vertical
open Proofs.VerticalCore Proofs.SubstRec

/-- `ArgsValid` is preserved by `ArenaMono` + below-SP memory agreement `[0x3B000000, hi)`. -/
theorem ArgsValid.of_mono_below {m m' : ByteMem} {g g' : Nat → UInt32} {envV : VEnv} {lctx : VLctx}
    {A : ArenaValid m g envV lctx} {A' : ArenaValid m' g' envV lctx}
    (hMono : ArenaMono A A') {hi : Nat} (hAg : memAgreeOn m m' 0x3B000000 hi)
    {spArgs : UInt32} {n : Nat} {args : List VExpr}
    (hSpLo : 0x3B000000 ≤ spArgs.toNat) (hSpHi : spArgs.toNat + n * 4 ≤ hi)
    (hHiMax : hi ≤ 0x3C000000)
    (hArgs : ArgsValid A spArgs n args) :
    ArgsValid A' spArgs n args := by
  have hSlice : memSliceAgree m m' spArgs.toNat (spArgs.toNat + n * 4) :=
    fun x hx1 hx2 => (hAg x (by omega) (by omega)).symm
  refine ⟨hArgs.1, hArgs.2.1, hArgs.2.2.1, fun k hk => ?_⟩
  have hkLt : k < n := by rw [← hArgs.1]; exact hk
  have hSlot : (spArgs + UInt32.ofNat (k * 4)).toNat = spArgs.toNat + k * 4 := by
    rw [UInt32.toNat_add, ofNat_toNat_lt (by omega)]; omega
  rw [read32_eq_of_memSliceAgree hSlice (by omega) (by omega) (by omega)]
  have ⟨hv, hd⟩ := hArgs.2.2.2 k hk
  exact ⟨(hMono.1 _ hv).1, (hMono.1 _ hv).2.trans hd⟩

/-- `FramesValid` is preserved by `ArenaMono` + below-SP memory agreement `[0x3B000000, hi)`. -/
theorem FramesValid.of_mono_below {m m' : ByteMem} {g g' : Nat → UInt32} {envV : VEnv} {lctx : VLctx}
    {A : ArenaValid m g envV lctx} {A' : ArenaValid m' g' envV lctx}
    (hMono : ArenaMono A A') {hi : Nat} (hAg : memAgreeOn m m' 0x3B000000 hi)
    {origRoot spBase spTop curRoot : UInt32} {frames : List AppFrame}
    (hBaseLo : 0x3B000000 ≤ spBase.toNat) (hTopHi : spTop.toNat ≤ hi)
    (hF : FramesValid A origRoot spBase frames spTop curRoot) :
    FramesValid A' origRoot spBase frames spTop curRoot :=
  hF.of_mono_slice hMono (fun x hx1 hx2 => (hAg x (by omega) (by omega)).symm)

/-- Calling `chk_expr_tag/a/b/c/loose_bvar` in `PWPn env (fuelN + 1)`. -/
theorem pwpn_call_exprField {env : ModuleEnv} {m g envV lctx} (A : ArenaValid m g envV lctx)
    {fuelN fidx : Nat} {spec : FuncSpec} {off : UInt32} {e : UInt32} {is locals rest Q}
    (henv : env fidx = some spec)
    (hdec : Decode.decodeBody spec.rawBytes = some ⟨0,
      [.i32Const ((0x06800000 : UInt32) + off), .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]⟩)
    (hp : spec.numParams = 1) (hr : spec.numResults = 1)
    (heV : A.exprValid e) (hoff : off.toNat ≤ 28)
    (hcont : PWPn env (fuelN + 1) is ⟨locals, g, m, m.read32 (exprAddr e + off) :: rest⟩ Q) :
    PWPn env (fuelN + 1) (.call fidx :: is) ⟨locals, g, m, e :: rest⟩ Q := by
  refine pwpn_call_raw (args := [e]) (callerStack := rest) henv hdec (by simp [popArgs, hp]) ?_
  refine (exprField_pwp A heV off hoff (fun _ res hres => ?_)).to_pwpn fuelN
  simp only [hr, takeResults] at hres; cases hres; exact hcont

/-- `sizeOf` of the head of `mkAppSpine head args` is `≤ sizeOf (mkAppSpine head args)`. -/
theorem sizeOf_head_le_mkAppSpine (head : VExpr) (args : List VExpr) :
    sizeOf head ≤ sizeOf (mkAppSpine head args) := by
  induction args generalizing head with
  | nil => exact Nat.le_refl _
  | cons a tl ih =>
    have h1 : sizeOf head < sizeOf (VExpr.app head a) := by simp [VExpr.app.sizeOf_spec]; omega
    exact Nat.le_trans (Nat.le_of_lt h1) (ih (.app head a))

/-- `occursFVar` on `mkAppSpine head args`: if `mkAppSpine head args` does not contain `id`,
    neither `head` nor any argument `x ∈ args` contains `id`. -/
theorem occursFVar_mkAppSpine {head : VExpr} {args : List VExpr} {id : VName}
    (h : (mkAppSpine head args).occursFVar id = false) :
    head.occursFVar id = false ∧ ∀ x ∈ args, x.occursFVar id = false := by
  induction args generalizing head with
  | nil => exact ⟨h, fun _ hx => by cases hx⟩
  | cons a tl ih =>
    obtain ⟨hApp, hTl⟩ := ih h
    simp only [VExpr.occursFVar, Bool.or_eq_false_iff] at hApp
    refine ⟨hApp.1, fun x hx => ?_⟩
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hmem
    · exact hApp.2
    · exact hTl x hmem

/-- `sizeOf` and `occursFVar` freshness for suspended parent frames (independent of `ArenaValid`). -/
def FramesFresh (origSz : Nat) (g6 : UInt32) : List AppFrame → Prop
  | [] => True
  | fr :: rest =>
      sizeOf (mkAppSpine fr.head fr.args) ≤ origSz ∧
      (∀ id : VName, g6.toNat < id.toNat → (mkAppSpine fr.head fr.args).occursFVar id = false) ∧
      FramesFresh origSz g6 rest

/-- Fuel-indexed `PWPn` callee interface for `$chk_infer_app` (func 234). -/
structure AppOpsN (env : ModuleEnv) (envV : VEnv) (lctx : VLctx) (fuelN : Nat) where
  spFloor : UInt32
  hFloorLo : 0x3B000000 ≤ spFloor.toNat
  hEnv80  : env FuncId.subst_next_epoch = some spec_80
  hEnv130 : env FuncId.r2_subst_bvar_leaf = some spec_130
  hEnv131 : env FuncId.r2_inst_rev_closed_rec = some spec_131
  hEnv132 : env FuncId.r2_inst_rev_closed = some spec_132
  hEnv206 : env FuncId.chk_expr_tag = some spec_206
  hEnv207 : env FuncId.chk_expr_a = some spec_207
  hEnv208 : env FuncId.chk_expr_b = some spec_208
  hEnv209 : env FuncId.chk_expr_c = some spec_209
  hEnv211 : env FuncId.chk_expr_loose_bvar = some spec_211
  hEnv233 : env FuncId.chk_app_check_dom = some spec_233
  hEnv237 : env FuncId.chk_require_def_eq_types = some spec_237
  inv : ∀ {m g}, ArenaValid m g envV lctx → Prop
  inv_wsB : ∀ {m m' : ByteMem} {g g' : Nat → UInt32} (A : ArenaValid m g envV lctx)
    (hsz : m'.sizeBytes = m.sizeBytes) (hg : ∀ k, k ≠ 10 → g' k = g k)
    (hmem : ∀ x : UInt32, (x.toNat < spFloor.toNat ∨ 0x3C000000 ≤ x.toNat) → m'.read8 x = m.read8 x),
    inv A → inv (Proofs.InferAppBinder.ArenaValid.of_workStackB_mod A hsz hg
      (fun x hx => hmem x (Or.elim hx (fun h => Or.inl (by omega)) Or.inr)))
  substCtor : ∀ (_m0 : ByteMem) (_g0 : Nat → UInt32) (roBase : UInt32) (roLen : Nat),
    SubstCtorContract env envV lctx roBase roLen
  substCtor_init : ∀ {m g} (A : ArenaValid m g envV lctx) (roBase : UInt32) (roLen : Nat),
    inv A → (substCtor m g roBase roLen).inv A
  substCtor_out : ∀ {m0 g0 m1 g1} (A1 : ArenaValid m1 g1 envV lctx) (roBase : UInt32) (roLen : Nat),
    (substCtor m0 g0 roBase roLen).inv A1 →
    inv A1 ∧ memAgreeOn m0 m1 0x3B000000 (g0 10).toNat ∧ g1 6 = g0 6 ∧ g1 10 = g0 10 ∧ g1 41 = g0 41
  freshEpoch : ∀ {m g} (A : ArenaValid m g envV lctx), inv A →
    ∀ s : Nat, s < 4096 →
      m.read32 ((0x38000000 : UInt32) + UInt32.ofNat (s * 16) + 12) ≠ nextEpochVal (g 21)
  -- Type-theory regularity
  hasType_sort : ∀ {e ty : VExpr}, HasType envV lctx e ty → ∃ u : VLevel, HasType envV lctx ty (.sort u)
  forall_dom_sort : ∀ {nm dom body bi u},
    HasType envV lctx (.forallE nm dom body bi) (.sort u) → ∃ u1 : VLevel, HasType envV lctx dom (.sort u1)
  whnf_type_sort : ∀ {e t w : VExpr},
    HasType envV lctx e t → IsDefEq envV lctx t w → ∃ u, HasType envV lctx w (.sort u)
  -- Non-recursive auxiliary callees (`PWP`)
  setError_pwp : ∀ (m : ByteMem) (g : Nat → UInt32) (a b c : UInt32),
    ∃ spec body, env FuncId.set_error = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
      spec.numParams = 3 ∧ spec.numResults = 0 ∧
      PWP env body.instrs ⟨initLocals [a, b, c], g, m, []⟩
        (fun cc st1 => (cc = .normal ∨ cc = .ret) → st1.stack = [])
  statInc_pwp : ∀ {m g} (A : ArenaValid m g envV lctx), inv A → ∀ (idx : UInt32),
    0x18 ≤ idx.toNat ∧ idx.toNat + 4 ≤ 0x2C →
    ∃ spec body, env FuncId.stat_inc = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
      spec.numParams = 1 ∧ spec.numResults = 0 ∧
      PWP env body.instrs ⟨initLocals [idx], g, m, []⟩
        (fun cc st1 => (cc = .normal ∨ cc = .ret) →
          st1.stack = [] ∧ st1.globals = g ∧ st1.mem.sizeBytes = m.sizeBytes ∧
          (∀ a : UInt32, (a.toNat < idx.toNat ∨ idx.toNat + 4 ≤ a.toNat) → st1.mem.read8 a = m.read8 a) ∧
          ∃ A1 : ArenaValid st1.mem st1.globals envV lctx, ArenaMono A A1 ∧ inv A1)
  r2CtxGet_pwp : ∀ (m : ByteMem) (g : Nat → UInt32),
    ∃ spec body, env FuncId.r2_ctx_get = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
      spec.numParams = 0 ∧ spec.numResults = 1 ∧
      PWP env body.instrs ⟨initLocals [], g, m, []⟩
        (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
          st1.mem = m ∧ st1.globals = g)
  r2CtxFor_pwp : ∀ (m : ByteMem) (g : Nat → UInt32) (e : UInt32),
    ∃ spec body, env FuncId.r2_ctx_for = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
      spec.numParams = 1 ∧ spec.numResults = 1 ∧
      PWP env body.instrs ⟨initLocals [e], g, m, []⟩
        (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
          st1.mem = m ∧ st1.globals = g)
  cacheGet_pwp : ∀ {m g} (A : ArenaValid m g envV lctx), inv A → ∀ (e ctx : UInt32), A.exprValid e →
    ∃ spec body, env FuncId.chk_infer_cache_get = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
      spec.numParams = 2 ∧ spec.numResults = 1 ∧
      PWP env body.instrs ⟨initLocals [e, ctx], g, m, []⟩
        (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
          st1.mem = m ∧ st1.globals = g ∧
          (r ≠ 0 → A.exprValid r ∧ sizeOf (A.denoteExpr r) < 2 ^ 31 ∧
            HasType envV lctx (A.denoteExpr e) (A.denoteExpr r)))
  cacheLookup_pwp : ∀ {m g} (A : ArenaValid m g envV lctx), inv A → ∀ (e : UInt32), A.exprValid e →
    ∃ spec body, env FuncId.chk_infer_cache_lookup = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
      spec.numParams = 1 ∧ spec.numResults = 1 ∧
      PWP env body.instrs ⟨initLocals [e], g, m, []⟩
        (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
          st1.mem = m ∧ st1.globals = g ∧
          (r ≠ 0 → A.exprValid r ∧ HasType envV lctx (A.denoteExpr e) (A.denoteExpr r)))
  cachePut_pwp : ∀ {m g} (A : ArenaValid m g envV lctx), inv A → ∀ (e ctx ty : UInt32),
    A.exprValid e → A.exprValid ty → HasType envV lctx (A.denoteExpr e) (A.denoteExpr ty) →
    ∃ spec body, env FuncId.chk_infer_cache_put = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
      spec.numParams = 3 ∧ spec.numResults = 0 ∧
      PWP env body.instrs ⟨initLocals [e, ctx, ty], g, m, []⟩
        (fun cc st1 => (cc = .normal ∨ cc = .ret) → st1.stack = [] ∧
          st1.mem.sizeBytes = m.sizeBytes ∧ memAgreeOn m st1.mem 0x3B000000 (g 10).toNat ∧
          st1.globals = g ∧
          ∃ A1 : ArenaValid st1.mem st1.globals envV lctx, ArenaMono A A1 ∧ inv A1)
  instEq_pwp : ∀ {m g} (A : ArenaValid m g envV lctx), inv A →
    ∀ (dom ptr len argTy : UInt32) (batch : List VExpr),
      ArgsValid A ptr len.toNat batch →
      ∃ spec body, env FuncId.r2_inst_eq_closed = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
        spec.numParams = 5 ∧ spec.numResults = 1 ∧
        PWP env body.instrs ⟨initLocals [dom, ptr, len, 0, argTy], g, m, []⟩
          (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
            st1.mem = m ∧ st1.globals = g ∧
            (r ≠ 0 → A.denoteExpr argTy = VExpr.instantiateRevClosed batch 0 (A.denoteExpr dom)))
  -- Fuel-indexed recursive checker steps (`PWPn env fuelN`) with realistic below-SP preservation
  infer_pwpn : ∀ {m g} (A : ArenaValid m g envV lctx), inv A → ∀ (e : UInt32), A.exprValid e →
    (A.denoteExpr e).looseBVarRange = 0 →
    sizeOf (A.denoteExpr e) < 2 ^ 28 →
    0x3B000000 ≤ (g 10).toNat → (g 10).toNat ≤ 0x3C000000 →
    (g 6).toNat + sizeOf (A.denoteExpr e) < 2 ^ 32 →
    (g 41 = 0 ∨ g 41 = 1) →
    (∀ id : VName, (g 6).toNat < id.toNat → (A.denoteExpr e).occursFVar id = false) →
    ∃ spec body, env FuncId.infer_type = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
      spec.numParams = 1 ∧ spec.numResults = 1 ∧
      PWPn env fuelN body.instrs ⟨initLocals [e], g, m, []⟩
        (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ ty, takeResults 1 st1.stack = some [ty] →
          ty ≠ 0 →
          st1.mem.sizeBytes = m.sizeBytes ∧ memAgreeOn m st1.mem 0x3B000000 (g 10).toNat ∧
          st1.globals 6 = g 6 ∧ st1.globals 10 = g 10 ∧ st1.globals 41 = g 41 ∧
          ∃ A1 : ArenaValid st1.mem st1.globals envV lctx,
            ArenaMono A A1 ∧ inv A1 ∧ A1.exprValid ty ∧
            sizeOf (A1.denoteExpr ty) < 2 ^ 31 ∧
            HasType envV lctx (A.denoteExpr e) (A1.denoteExpr ty))
  whnf_pwpn : ∀ {m g} (A : ArenaValid m g envV lctx), inv A → ∀ (e : UInt32), A.exprValid e →
    ∃ spec body, env FuncId.whnf = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
      spec.numParams = 1 ∧ spec.numResults = 1 ∧
      PWPn env fuelN body.instrs ⟨initLocals [e], g, m, []⟩
        (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
          st1.mem.sizeBytes = m.sizeBytes ∧ memAgreeOn m st1.mem 0x3B000000 (g 10).toNat ∧
          st1.globals 6 = g 6 ∧ st1.globals 10 = g 10 ∧ st1.globals 41 = g 41 ∧
          ∃ A1 : ArenaValid st1.mem st1.globals envV lctx,
            ArenaMono A A1 ∧ inv A1 ∧ A1.exprValid r ∧
            sizeOf (A1.denoteExpr r) < 2 ^ 31 ∧
            IsDefEq envV lctx (A.denoteExpr e) (A1.denoteExpr r))
  checkType_pwpn : ∀ {m g} (A : ArenaValid m g envV lctx), inv A → ∀ (e ty : UInt32),
    A.exprValid e → A.exprValid ty →
    ∃ spec body, env FuncId.chk_check_type = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
      spec.numParams = 2 ∧ spec.numResults = 1 ∧
      PWPn env fuelN body.instrs ⟨initLocals [e, ty], g, m, []⟩
        (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
          r ≠ 0 →
          st1.mem.sizeBytes = m.sizeBytes ∧ memAgreeOn m st1.mem 0x3B000000 (g 10).toNat ∧
          st1.globals 6 = g 6 ∧ st1.globals 10 = g 10 ∧ st1.globals 41 = g 41 ∧
          ∃ A1 : ArenaValid st1.mem st1.globals envV lctx,
            ArenaMono A A1 ∧ inv A1 ∧ HasType envV lctx (A.denoteExpr e) (A.denoteExpr ty))
  reqDefEqTy_pwpn : ∀ {m g} (A : ArenaValid m g envV lctx), inv A → ∀ (t1 t2 : UInt32),
    A.exprValid t1 → A.exprValid t2 →
    PWPn env fuelN chkRequireDefEqTypesInstrs ⟨initLocals [t1, t2], g, m, []⟩
      (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
        r ≠ 0 →
        st1.mem.sizeBytes = m.sizeBytes ∧ memAgreeOn m st1.mem 0x3B000000 (g 10).toNat ∧
        st1.globals 6 = g 6 ∧ st1.globals 10 = g 10 ∧ st1.globals 41 = g 41 ∧
        ∃ A1 : ArenaValid st1.mem st1.globals envV lctx,
          ArenaMono A A1 ∧ inv A1 ∧ IsDefEq envV lctx (A.denoteExpr t1) (A.denoteExpr t2))

/-- Outer `$enter_root` loop invariant for `$chk_infer_app` (func 234) with below-SP preservation. -/
def AppOuterInvN {env : ModuleEnv} {envV : VEnv} {lctx : VLctx} {fuelN : Nat}
    (O : AppOpsN env envV lctx fuelN) {m0 g0} (A0 : ArenaValid m0 g0 envV lctx)
    (origRoot spBase : UInt32) : StatePred := fun s =>
  s.stack = [] ∧ s.locals 1 = spBase ∧
  s.globals 6 = g0 6 ∧ s.globals 41 = 0 ∧
  memAgreeOn m0 s.mem 0x3B000000 spBase.toNat ∧
  ∃ A : ArenaValid s.mem s.globals envV lctx,
    ArenaMono A0 A ∧ O.inv A ∧
    A.exprValid (s.locals 0) ∧
    (A.denoteExpr (s.locals 0)).looseBVarRange = 0 ∧
    sizeOf (A.denoteExpr (s.locals 0)) ≤ sizeOf (A0.denoteExpr origRoot) ∧
    (∀ id : VName, (g0 6).toNat < id.toNat → (A.denoteExpr (s.locals 0)).occursFVar id = false) ∧
    ∃ frames : List AppFrame,
      FramesValid A origRoot spBase frames (s.globals 10) (s.locals 0) ∧
      FramesFresh (sizeOf (A0.denoteExpr origRoot)) (g0 6) frames

/-- Inner `$arg_loop` invariant for `$chk_infer_app` (func 234) with below-SP preservation. -/
def AppArgInvN {env : ModuleEnv} {envV : VEnv} {lctx : VLctx} {fuelN : Nat}
    (O : AppOpsN env envV lctx fuelN) {m0 g0} (A0 : ArenaValid m0 g0 envV lctx)
    (origRoot spBase : UInt32) : StatePred := fun s =>
  s.stack = [] ∧ s.locals 1 = spBase ∧
  s.globals 6 = g0 6 ∧ s.globals 41 = 0 ∧
  memAgreeOn m0 s.mem 0x3B000000 spBase.toNat ∧
  ∃ A : ArenaValid s.mem s.globals envV lctx,
    ArenaMono A0 A ∧ O.inv A ∧
    let curRoot := s.locals 0
    let spArgs  := s.locals 2
    let argc    := s.locals 4
    let idxI    := s.locals 5
    let idxJ    := s.locals 6
    let fTy     := s.locals 10
    0x3B000000 ≤ spArgs.toNat ∧
    spArgs.toNat + argc.toNat * 4 ≤ 0x3C000000 ∧
    s.globals 10 = spArgs + (argc <<< (2 &&& 31)) ∧
    idxJ.toNat ≤ idxI.toNat ∧ idxI.toNat ≤ argc.toNat ∧
    A.exprValid curRoot ∧ sizeOf (A.denoteExpr curRoot) ≤ sizeOf (A0.denoteExpr origRoot) ∧
    (∀ id : VName, (g0 6).toNat < id.toNat → (A.denoteExpr curRoot).occursFVar id = false) ∧
    A.exprValid fTy ∧ sizeOf (A.denoteExpr fTy) < 2 ^ 31 ∧
    ∃ (frames : List AppFrame) (head : VExpr) (args : List VExpr),
      FramesValid A origRoot spBase frames spArgs curRoot ∧
      FramesFresh (sizeOf (A0.denoteExpr origRoot)) (g0 6) frames ∧
      A.denoteExpr curRoot = mkAppSpine head args ∧
      ArgsValid A spArgs argc.toNat args ∧
      (∀ x ∈ args, x.looseBVarRange = 0) ∧
      HasType envV lctx (mkAppSpine head (args.take idxI.toNat))
        (VExpr.instantiateRevClosed ((args.drop idxJ.toNat).take (idxI.toNat - idxJ.toNat)) 0
          (A.denoteExpr fTy))

end Proofs.InferAppBinder
