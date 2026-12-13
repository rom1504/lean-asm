import Proofs.InferAppBinder.BinderOps
import Proofs.InferAppBinder.InferApp

/-!
  `Proofs.InferAppBinder.AppOps` — Callee Interface & Frame-Stack Invariants for
  `$chk_infer_app` (func 234, `decode_spec_234`):
  - `AppOps`: modular interface for cache/context/error/recursive checker callees
    (ZERO assumed substitution or domain-check: `r2_inst_rev_closed` -> `SubstRec` and
    `chk_app_check_dom` -> `DomAndLctx` are composed directly from their real Wasm32 bytecodes!)
  - `AppFrame`, `FramesValid`: 28-byte Work Stack B frame stack representation & validity
  - `AppOuterInv`, `AppArgInv`: outer `$enter_root` and inner `$arg_loop` invariants
-/

namespace Proofs.InferAppBinder

open Wasm Wasm.Hoare Wasm.VCG Spec Generated.All Generated.Vertical
open Proofs.VerticalCore Proofs.SubstRec

/-- Agreement on a sub-range `[lo, hi)` of `ByteMem`. -/
def memSliceAgree (m1 m2 : ByteMem) (lo hi : Nat) : Prop :=
  ∀ x : UInt32, lo ≤ x.toNat → x.toNat < hi → m2.read8 x = m1.read8 x

theorem memSliceAgree_of_wsB {m1 m2 : ByteMem} (h : workStackBAgree m1 m2)
    {lo hi : Nat} (hlo : 0x3B000000 ≤ lo) (hhi : hi ≤ 0x3C000000) :
    memSliceAgree m1 m2 lo hi :=
  fun x hx1 hx2 => h x (by omega) (by omega)

theorem read32_eq_of_memSliceAgree {m1 m2 : ByteMem} {lo hi : Nat}
    (h : memSliceAgree m1 m2 lo hi) {a : UInt32} (h1 : lo ≤ a.toNat) (h2 : a.toNat + 4 ≤ hi)
    (h3 : a.toNat + 4 ≤ 2 ^ 32) :
    m2.read32 a = m1.read32 a :=
  (read32_eq_of_memAgreeOn (fun x hx1 hx2 => (h x hx1 hx2).symm) h1 h2 h3).symm

/-- Modular callee interface for `$chk_infer_app` (func 234):
    - `r2_inst_rev_closed` (132 -> `SubstRec`), `chk_app_check_dom` (233), `chk_require_def_eq_types` (237),
      and `chk_expr_*` (206..211) are verified directly from their real `spec_*` bytecodes!
    - Cache/error/recursive checker callees (`infer_type`, `whnf`, `chk_check_type`, `is_def_eq_types`,
      `r2_inst_eq_closed`, `chk_infer_cache_*`, `r2_ctx_*`, `stat_inc`, `set_error`) are bundled cleanly here. -/
structure AppOps (env : ModuleEnv) (envV : VEnv) (lctx : VLctx) where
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
    (hmem : ∀ x : UInt32, (x.toNat < 0x3B000000 ∨ 0x3C000000 ≤ x.toNat) → m'.read8 x = m.read8 x),
    inv A → inv (Proofs.InferAppBinder.ArenaValid.of_workStackB_mod A hsz hg hmem)
  substCtor : ∀ (_m0 : ByteMem) (_g0 : Nat → UInt32) (roBase : UInt32) (roLen : Nat),
    SubstCtorContract env envV lctx roBase roLen
  substCtor_init : ∀ {m g} (A : ArenaValid m g envV lctx) (roBase : UInt32) (roLen : Nat),
    inv A → (substCtor m g roBase roLen).inv A
  substCtor_out : ∀ {m0 g0 m1 g1} (A1 : ArenaValid m1 g1 envV lctx) (roBase : UInt32) (roLen : Nat),
    (substCtor m0 g0 roBase roLen).inv A1 →
    inv A1 ∧ workStackBAgree m0 m1 ∧ g1 6 = g0 6 ∧ g1 10 = g0 10 ∧ g1 41 = g0 41
  freshEpoch : ∀ {m g} (A : ArenaValid m g envV lctx), inv A →
    ∀ s : Nat, s < 4096 →
      m.read32 ((0x38000000 : UInt32) + UInt32.ofNat (s * 16) + 12) ≠ nextEpochVal (g 21)
  -- Type-theory regularity (needed by `HasType.conv` in `app_spine_step` / `app_spine_whnf`)
  hasType_sort : ∀ {e ty : VExpr}, HasType envV lctx e ty → ∃ u : VLevel, HasType envV lctx ty (.sort u)
  forall_dom_sort : ∀ {nm dom body bi u},
    HasType envV lctx (.forallE nm dom body bi) (.sort u) → ∃ u1 : VLevel, HasType envV lctx dom (.sort u1)
  -- Auxiliary callees (error, stat, context key, cache)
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
          st1.stack = [] ∧ st1.globals = g ∧
          st1.mem.sizeBytes = m.sizeBytes ∧
          (∀ a : UInt32, (a.toNat < idx.toNat ∨ idx.toNat + 4 ≤ a.toNat) →
            st1.mem.read8 a = m.read8 a) ∧
          ∃ A1 : ArenaValid st1.mem st1.globals envV lctx,
            ArenaMono A A1 ∧ inv A1)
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
          st1.mem.sizeBytes = m.sizeBytes ∧ workStackBAgree m st1.mem ∧
          st1.globals = g ∧
          ∃ A1 : ArenaValid st1.mem st1.globals envV lctx,
            ArenaMono A A1 ∧ inv A1)
  -- Fast-path equality check inside `$chk_app_check_dom` (233)
  instEq_pwp : ∀ {m g} (A : ArenaValid m g envV lctx), inv A →
    ∀ (dom ptr len argTy : UInt32) (batch : List VExpr),
      ArgsValid A ptr len.toNat batch →
      ∃ spec body, env FuncId.r2_inst_eq_closed = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
        spec.numParams = 5 ∧ spec.numResults = 1 ∧
        PWP env body.instrs ⟨initLocals [dom, ptr, len, 0, argTy], g, m, []⟩
          (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
            st1.mem = m ∧ st1.globals = g ∧
            (r ≠ 0 → A.denoteExpr argTy = VExpr.instantiateRevClosed batch 0 (A.denoteExpr dom)))
  -- Recursive checker steps: `$infer_type` (244), `$whnf` (225), `$chk_check_type` (246), `$is_def_eq_types` (213)
  infer_pwp : ∀ {m g} (A : ArenaValid m g envV lctx), inv A → ∀ (e : UInt32), A.exprValid e →
    ∃ spec body, env FuncId.infer_type = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
      spec.numParams = 1 ∧ spec.numResults = 1 ∧
      PWP env body.instrs ⟨initLocals [e], g, m, []⟩
        (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ ty, takeResults 1 st1.stack = some [ty] →
          st1.mem.sizeBytes = m.sizeBytes ∧ workStackBAgree m st1.mem ∧
          st1.globals 6 = g 6 ∧ st1.globals 10 = g 10 ∧ st1.globals 41 = g 41 ∧
          (ty ≠ 0 → ∃ A1 : ArenaValid st1.mem st1.globals envV lctx,
            ArenaMono A A1 ∧ inv A1 ∧ A1.exprValid ty ∧
            sizeOf (A1.denoteExpr ty) < 2 ^ 31 ∧
            HasType envV lctx (A.denoteExpr e) (A1.denoteExpr ty)))
  whnf_pwp : ∀ {m g} (A : ArenaValid m g envV lctx), inv A → ∀ (e : UInt32), A.exprValid e →
    ∃ spec body, env FuncId.whnf = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
      spec.numParams = 1 ∧ spec.numResults = 1 ∧
      PWP env body.instrs ⟨initLocals [e], g, m, []⟩
        (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
          st1.mem.sizeBytes = m.sizeBytes ∧ workStackBAgree m st1.mem ∧
          st1.globals 6 = g 6 ∧ st1.globals 10 = g 10 ∧ st1.globals 41 = g 41 ∧
          ∃ A1 : ArenaValid st1.mem st1.globals envV lctx,
            ArenaMono A A1 ∧ inv A1 ∧ A1.exprValid r ∧
            sizeOf (A1.denoteExpr r) < 2 ^ 31 ∧
            IsDefEq envV lctx (A.denoteExpr e) (A1.denoteExpr r))
  checkType_pwp : ∀ {m g} (A : ArenaValid m g envV lctx), inv A → ∀ (e ty : UInt32),
    A.exprValid e → A.exprValid ty →
    ∃ spec body, env FuncId.chk_check_type = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
      spec.numParams = 2 ∧ spec.numResults = 1 ∧
      PWP env body.instrs ⟨initLocals [e, ty], g, m, []⟩
        (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
          st1.mem.sizeBytes = m.sizeBytes ∧ workStackBAgree m st1.mem ∧
          st1.globals 6 = g 6 ∧ st1.globals 10 = g 10 ∧ st1.globals 41 = g 41 ∧
          (r ≠ 0 → ∃ A1 : ArenaValid st1.mem st1.globals envV lctx,
            ArenaMono A A1 ∧ inv A1 ∧ HasType envV lctx (A.denoteExpr e) (A.denoteExpr ty)))
  defEqTypes_pwp : ∀ {m g} (A : ArenaValid m g envV lctx), inv A → ∀ (t1 t2 : UInt32),
    A.exprValid t1 → A.exprValid t2 →
    ∃ spec body, env FuncId.is_def_eq_types = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
      spec.numParams = 2 ∧ spec.numResults = 1 ∧
      PWP env body.instrs ⟨initLocals [t1, t2], g, m, []⟩
        (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
          st1.mem.sizeBytes = m.sizeBytes ∧ workStackBAgree m st1.mem ∧
          st1.globals 6 = g 6 ∧ st1.globals 10 = g 10 ∧ st1.globals 41 = g 41 ∧
          (r ≠ 0 → ∃ A1 : ArenaValid st1.mem st1.globals envV lctx,
            ArenaMono A A1 ∧ inv A1 ∧ IsDefEq envV lctx (A.denoteExpr t1) (A.denoteExpr t2)))
  /-- Regularity for `$whnf` on inferred types: any def-eq reduct of an inferred type is a valid type (`Sort u`). -/
  whnf_type_sort : ∀ {e t w : VExpr},
    HasType envV lctx e t → IsDefEq envV lctx t w → ∃ u, HasType envV lctx w (.sort u)

/-- A suspended parent application frame stored as 28 bytes on Work Stack B (`[frPtr, frPtr + 28)`). -/
structure AppFrame where
  root   : UInt32
  spArgs : UInt32
  argc   : UInt32
  idxI   : UInt32
  idxJ   : UInt32
  fTy    : UInt32
  dom    : UInt32
  head   : VExpr
  args   : List VExpr
  nm     : VName
  body   : VExpr
  bi     : UInt32

/-- Base address of the 28-byte frame record for `fr` on Work Stack B. -/
def AppFrame.frPtr (fr : AppFrame) : UInt32 :=
  fr.spArgs + (fr.argc <<< (2 &&& 31))

/-- Validity of a suspended frame stack `frames` laid out contiguously in `[spBase, spTop)`. -/
inductive FramesValid {m g envV lctx} (A : ArenaValid m g envV lctx)
    (origRoot spBase : UInt32) : List AppFrame → UInt32 → UInt32 → Prop where
  | nil :
      FramesValid A origRoot spBase [] spBase origRoot
  | cons (fr : AppFrame) (rest : List AppFrame) (curRoot : UInt32) :
      FramesValid A origRoot spBase rest fr.spArgs fr.root →
      0x3B000000 ≤ fr.spArgs.toNat →
      fr.spArgs.toNat + fr.argc.toNat * 4 + 28 ≤ 0x3C000000 →
      fr.idxJ.toNat ≤ fr.idxI.toNat →
      (hiLt : fr.idxI.toNat < fr.argc.toNat) →
      A.exprValid fr.root →
      sizeOf (A.denoteExpr fr.root) < 2 ^ 31 →
      A.denoteExpr fr.root = mkAppSpine fr.head fr.args →
      (hArgs : ArgsValid A fr.spArgs fr.argc.toNat fr.args) →
      (∀ x ∈ fr.args, x.looseBVarRange = 0) →
      A.exprValid fr.fTy →
      sizeOf (A.denoteExpr fr.fTy) < 2 ^ 31 →
      A.denoteExpr fr.fTy = .forallE fr.nm (A.denoteExpr fr.dom) fr.body fr.bi →
      A.exprValid fr.dom →
      sizeOf (A.denoteExpr fr.dom) < 2 ^ 31 →
      HasType envV lctx (mkAppSpine fr.head (fr.args.take fr.idxI.toNat))
        (VExpr.instantiateRevClosed ((fr.args.drop fr.idxJ.toNat).take (fr.idxI.toNat - fr.idxJ.toNat)) 0
          (A.denoteExpr fr.fTy)) →
      A.exprValid curRoot →
      A.denoteExpr curRoot = fr.args[fr.idxI.toNat]'(by have := hArgs.1; omega) →
      -- 28-byte frame stored at `fr.frPtr`
      m.read32 fr.frPtr = fr.root →
      m.read32 (fr.frPtr + 4) = fr.spArgs →
      m.read32 (fr.frPtr + 8) = fr.argc →
      m.read32 (fr.frPtr + 12) = fr.idxI →
      m.read32 (fr.frPtr + 16) = fr.idxJ →
      m.read32 (fr.frPtr + 20) = fr.fTy →
      m.read32 (fr.frPtr + 24) = fr.dom →
      FramesValid A origRoot spBase (fr :: rest) (fr.frPtr + 28) curRoot

/-- Helper: `fr.frPtr.toNat = fr.spArgs.toNat + fr.argc.toNat * 4`. -/
theorem AppFrame.frPtr_toNat (fr : AppFrame)
    (hHi : fr.spArgs.toNat + fr.argc.toNat * 4 ≤ 0x3C000000) :
    fr.frPtr.toNat = fr.spArgs.toNat + fr.argc.toNat * 4 := by
  unfold AppFrame.frPtr
  have hsh : (fr.argc <<< (2 &&& 31)).toNat = fr.argc.toNat * 4 := by
    rw [UInt32.toNat_shiftLeft]
    have h2 : ((2 : UInt32) &&& 31).toNat % 32 = 2 := by decide
    rw [h2, Nat.shiftLeft_eq]; omega
  rw [UInt32.toNat_add, hsh]; omega

/-- Helper: `spBase ≤ spTop` for any valid frame stack. -/
theorem FramesValid.spBase_le {m g envV lctx} {A : ArenaValid m g envV lctx}
    {origRoot spBase spTop curRoot : UInt32} {frames : List AppFrame}
    (hF : FramesValid A origRoot spBase frames spTop curRoot) :
    spBase.toNat ≤ spTop.toNat := by
  induction hF with
  | nil => exact Nat.le_refl _
  | @cons fr _ _ _ _ h2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    have hfr := fr.frPtr_toNat (by omega)
    have hTop : (fr.frPtr + 28).toNat = fr.spArgs.toNat + fr.argc.toNat * 4 + 28 := by
      rw [UInt32.toNat_add, hfr]; have h28 : (28 : UInt32).toNat = 28 := rfl; rw [h28]; omega
    omega

/-- Helper: `spBase ≤ spTop` and `spTop ≤ 0x3C000000` for any valid frame stack. -/
theorem FramesValid.bounds {m g envV lctx} {A : ArenaValid m g envV lctx}
    {origRoot spBase spTop curRoot : UInt32} {frames : List AppFrame}
    (hBaseHi : spBase.toNat ≤ 0x3C000000)
    (hF : FramesValid A origRoot spBase frames spTop curRoot) :
    spBase.toNat ≤ spTop.toNat ∧ spTop.toNat ≤ 0x3C000000 := by
  induction hF with
  | nil => exact ⟨Nat.le_refl _, hBaseHi⟩
  | @cons fr _ _ _ _ h2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    have hfr := fr.frPtr_toNat (by omega)
    have hTop : (fr.frPtr + 28).toNat = fr.spArgs.toNat + fr.argc.toNat * 4 + 28 := by
      rw [UInt32.toNat_add, hfr]; have h28 : (28 : UInt32).toNat = 28 := rfl; rw [h28]; omega
    omega

/-- `FramesValid` is preserved by `ArenaMono` + memory agreement on `[spBase, spTop)`. -/
theorem FramesValid.of_mono_slice {m m' : ByteMem} {g g' : Nat → UInt32} {envV : VEnv} {lctx : VLctx}
    {A : ArenaValid m g envV lctx} {A' : ArenaValid m' g' envV lctx}
    (hMono : ArenaMono A A')
    {origRoot spBase spTop curRoot : UInt32} {frames : List AppFrame}
    (hSlice : memSliceAgree m m' spBase.toNat spTop.toNat)
    (hF : FramesValid A origRoot spBase frames spTop curRoot) :
    FramesValid A' origRoot spBase frames spTop curRoot := by
  induction hF with
  | nil => exact .nil
  | @cons fr rest curRoot hRest hSpLo hSpHi hji hiLt hrtV hrtSz hrtD hArgs hCl hfV hfSz hfD hdomV hdomSz hTy hcurV hcurD
      hr0 hr4 hr8 hr12 hr16 hr20 hr24 ih =>
    have hfrPtr := fr.frPtr_toNat (by omega)
    have hTopNat : (fr.frPtr + 28).toNat = fr.spArgs.toNat + fr.argc.toNat * 4 + 28 := by
      rw [UInt32.toNat_add, hfrPtr]; have h28 : (28 : UInt32).toNat = 28 := rfl; rw [h28]; omega
    have hBaseLeFr : spBase.toNat ≤ fr.spArgs.toNat := hRest.spBase_le
    have hRest' := ih (fun x hx1 hx2 => hSlice x hx1 (by omega))
    have hArgs' : ArgsValid A' fr.spArgs fr.argc.toNat fr.args := by
      refine ⟨hArgs.1, hArgs.2.1, hArgs.2.2.1, fun k hk => ?_⟩
      have hkLt : k < fr.argc.toNat := by rw [← hArgs.1]; exact hk
      have hSlot : (fr.spArgs + UInt32.ofNat (k * 4)).toNat = fr.spArgs.toNat + k * 4 := by
        rw [UInt32.toNat_add, ofNat_toNat_lt (by omega)]; omega
      rw [read32_eq_of_memSliceAgree hSlice (by omega) (by omega) (by omega)]
      have ⟨hv, hd⟩ := hArgs.2.2.2 k hk
      exact ⟨(hMono.1 _ hv).1, (hMono.1 _ hv).2.trans hd⟩
    have hR : ∀ off : UInt32, off.toNat ≤ 24 →
        m'.read32 (fr.frPtr + off) = m.read32 (fr.frPtr + off) := by
      intro off hoff
      have hsum : (fr.frPtr + off).toNat = fr.spArgs.toNat + fr.argc.toNat * 4 + off.toNat := by
        rw [UInt32.toNat_add, hfrPtr]; omega
      exact read32_eq_of_memSliceAgree hSlice (by omega) (by omega) (by omega)
    exact .cons fr rest curRoot hRest' hSpLo hSpHi hji hiLt
      (hMono.1 _ hrtV).1 (by rw [(hMono.1 _ hrtV).2]; exact hrtSz) ((hMono.1 _ hrtV).2.trans hrtD) hArgs' hCl
      (hMono.1 _ hfV).1 (by rw [(hMono.1 _ hfV).2]; exact hfSz)
      (by rw [(hMono.1 _ hfV).2, (hMono.1 _ hdomV).2]; exact hfD)
      (hMono.1 _ hdomV).1 (by rw [(hMono.1 _ hdomV).2]; exact hdomSz)
      (by rw [(hMono.1 _ hfV).2]; exact hTy)
      (hMono.1 _ hcurV).1 ((hMono.1 _ hcurV).2.trans hcurD)
      (by have h0 := hR 0 (by decide); simpa using h0.trans (by simpa using hr0))
      ((hR 4 (by decide)).trans hr4) ((hR 8 (by decide)).trans hr8)
      ((hR 12 (by decide)).trans hr12) ((hR 16 (by decide)).trans hr16)
      ((hR 20 (by decide)).trans hr20) ((hR 24 (by decide)).trans hr24)

/-- `FramesValid` is preserved by `ArenaMono` + Work Stack B agreement `[0x3B000000, 0x3C000000)`. -/
theorem FramesValid.of_mono_wsB {m m' : ByteMem} {g g' : Nat → UInt32} {envV : VEnv} {lctx : VLctx}
    {A : ArenaValid m g envV lctx} {A' : ArenaValid m' g' envV lctx}
    (hMono : ArenaMono A A')
    {origRoot spBase spTop curRoot : UInt32} {frames : List AppFrame}
    (hWsB : memSliceAgree m m' 0x3B000000 0x3C000000)
    (hF : FramesValid A origRoot spBase frames spTop curRoot) :
    FramesValid A' origRoot spBase frames spTop curRoot := by
  have hBaseGe : frames ≠ [] → 0x3B000000 ≤ spBase.toNat ∧ spTop.toNat ≤ 0x3C000000 := by
    induction hF with
    | nil => intro h; exact absurd rfl h
    | @cons fr rest _ hRest hLo hHi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
      intro _
      have hfr := fr.frPtr_toNat (by omega)
      have hTop : (fr.frPtr + 28).toNat = fr.spArgs.toNat + fr.argc.toNat * 4 + 28 := by
        rw [UInt32.toNat_add, hfr]; have h28 : (28 : UInt32).toNat = 28 := rfl; rw [h28]; omega
      cases rest with
      | nil => cases hRest; exact ⟨hLo, by omega⟩
      | cons _ _ => exact ⟨(ih (List.cons_ne_nil _ _)).1, by omega⟩
  cases frames with
  | nil => cases hF; exact .nil
  | cons fr rest =>
    obtain ⟨h1, h2⟩ := hBaseGe (List.cons_ne_nil _ _)
    exact hF.of_mono_slice hMono (fun x hx1 hx2 => hWsB x (by omega) (by omega))

/-- Outer `$enter_root` loop invariant for `$chk_infer_app` (func 234). -/
def AppOuterInv {env : ModuleEnv} {envV : VEnv} {lctx : VLctx}
    (O : AppOps env envV lctx) {m0 g0} (A0 : ArenaValid m0 g0 envV lctx)
    (origRoot spBase : UInt32) : StatePred := fun s =>
  s.stack = [] ∧ s.locals 1 = spBase ∧
  s.globals 6 = g0 6 ∧ s.globals 41 = 0 ∧
  ∃ A : ArenaValid s.mem s.globals envV lctx,
    ArenaMono A0 A ∧ O.inv A ∧
    A.exprValid (s.locals 0) ∧
    (A.denoteExpr (s.locals 0)).looseBVarRange = 0 ∧
    sizeOf (A.denoteExpr (s.locals 0)) < 2 ^ 31 ∧
    ∃ frames : List AppFrame,
      FramesValid A origRoot spBase frames (s.globals 10) (s.locals 0)

/-- Inner `$arg_loop` invariant for `$chk_infer_app` (func 234). -/
def AppArgInv {env : ModuleEnv} {envV : VEnv} {lctx : VLctx}
    (O : AppOps env envV lctx) {m0 g0} (A0 : ArenaValid m0 g0 envV lctx)
    (origRoot spBase : UInt32) : StatePred := fun s =>
  s.stack = [] ∧ s.locals 1 = spBase ∧
  s.globals 6 = g0 6 ∧ s.globals 41 = 0 ∧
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
    A.exprValid curRoot ∧ sizeOf (A.denoteExpr curRoot) < 2 ^ 31 ∧
    A.exprValid fTy ∧ sizeOf (A.denoteExpr fTy) < 2 ^ 31 ∧
    ∃ (frames : List AppFrame) (head : VExpr) (args : List VExpr),
      FramesValid A origRoot spBase frames spArgs curRoot ∧
      A.denoteExpr curRoot = mkAppSpine head args ∧
      ArgsValid A spArgs argc.toNat args ∧
      (∀ x ∈ args, x.looseBVarRange = 0) ∧
      HasType envV lctx (mkAppSpine head (args.take idxI.toNat))
        (VExpr.instantiateRevClosed ((args.drop idxJ.toNat).take (idxI.toNat - idxJ.toNat)) 0
          (A.denoteExpr fTy))

end Proofs.InferAppBinder
