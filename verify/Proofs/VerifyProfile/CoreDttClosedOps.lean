import Proofs.VerifyProfile.CoreDttKnot
import Proofs.VerifyProfile.DefEqIsPropDischarge
import Proofs.VerifyProfile.WhnfBundleDischarge

/-!
  `Proofs.VerifyProfile.CoreDttClosedOps` — Wave 28 Track B1:
  Deduplicated, minimal open-hypothesis bundles (`VerifyClosedInvOps`, `VerifyClosedAllocSubstOps`,
  `VerifyClosedWhnfDefEqOps`, `VerifyClosedOps`) for the closed 16-function Core DTT soundness
  knot on `GeneratedVerify.verifyKernelEnv`.
-/

namespace Proofs.VerifyProfile

open Wasm Wasm.Hoare Kernel Spec Generated.All Generated.Vertical Generated.Decoded
open Proofs.VerticalCore Proofs.VerticalLeaf Proofs.DeclAlloc Proofs.VerticalF2 VerticalSoundnessF2
open Proofs.SubstRec Proofs.VerticalF3 VerticalSoundnessF3 Proofs.CoreDttSound
open Proofs.WhnfDefEqSound (DefEqCachedInvOps SpaArgsLayout WhnfScratchRegion WhnfCacheValid)

/-- Pure invariant preservation, memory-frame bounds, `SubstCtor`, and DTT regularity/weakening
    properties of `Inv : KnotInv env` on `GeneratedVerify.verifyKernelEnv`. -/
structure VerifyClosedInvOps (env : VEnv) (Inv : KnotInv env) where
  defEqCacheOps : DefEqCachedInvOps env Inv
  hgInit        : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → 1 < (g 5).toNat ∨ g 40 = 65535
  hSpABounds    : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → 0x3A000000 ≤ (g 9).toNat ∧ (g 9).toNat ≤ 0x3B000000
  hSpBBounds    : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → 0x3B000000 ≤ (g 10).toNat ∧ (g 10).toNat ≤ 0x3C000000
  hWhnfCache    : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → WhnfCacheValid A
  lctxVal_sound : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ (id : UInt32),
    1 ≤ id.toNat → id ≤ g 6 → let v := m.read32 (lctxAddr id + 4); v ≠ 0 → A.exprValid v ∧ Spec.IsDefEq env lctx (.fvar id) (A.denoteExpr v)
  hConstLvls    : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ e c ls,
    A.exprValid e → A.denoteExpr e = .const c ls →
    ∀ l ∈ readU32ListFrom m (m.read32 (exprAddr e + 8)) 0 (m.read32 (exprAddr e + 12)).toNat, A.lvlValid l
  hConstFound   : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ cur c ls,
    A.exprValid cur → A.denoteExpr cur = .const c ls → c.toNat < 2097151 ∧ ∃ d, VEnv.find? env c = some d
  hDefValValid  : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ did : UInt32,
    did ≠ 0 → did.toNat < declMaxEntries → m.read32 (declAddr did) = 2 → A.exprValid (m.read32 (declAddr did + 20))
  inv_expr_ready_bounds : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A →
    ∀ e, A.exprValid e → sizeOf (A.denoteExpr e) < 2 ^ 28 ∧ (g 6).toNat + sizeOf (A.denoteExpr e) < 2 ^ 32
  freshEpoch    : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A →
    ∀ s : Nat, s < 4096 → m.read32 ((0x38000000 : UInt32) + UInt32.ofNat (s * 16) + 12) ≠ nextEpochVal (g 21)
  statInc_inv   : ∀ {m m' : ByteMem} {g g' : Nat → UInt32} {lctx} (A : ArenaValid m g env lctx), Inv A →
    ∀ (idx : UInt32), 0x18 ≤ idx.toNat ∧ idx.toNat + 4 ≤ 0x2C → g' = g → ∀ (A' : ArenaValid m' g' env lctx),
    KnotFrame A A' → (∀ a : UInt32, (a.toNat < idx.toNat ∨ idx.toNat + 4 ≤ a.toNat) → m'.read8 a = m.read8 a) → Inv A'
  cachePut_inv  : ∀ {m m' : ByteMem} {g : Nat → UInt32} {lctx} (A : ArenaValid m g env lctx), Inv A →
    ∀ (A' : ArenaValid m' g env lctx), KnotFrame A A' →
      memAgreeOn m m' 0x2C 0x36000000 → memAgreeOn m m' 0x37400000 Kernel.memSizeBytes → Inv A'
  inv_wsB       : ∀ {m m' : ByteMem} {g g' : Nat → UInt32} {lctx : VLctx} (A : ArenaValid m g env lctx)
    (hsz : m'.sizeBytes = m.sizeBytes) (hg : ∀ k, k ≠ 10 → g' k = g k)
    (hmem : ∀ x : UInt32, (x.toNat < 0x3B000000 ∨ 0x3C000000 ≤ x.toNat) → m'.read8 x = m.read8 x),
    Inv A → Inv (Proofs.InferAppBinder.ArenaValid.of_workStackB_mod A hsz hg hmem)
  hG41Mod       : ∀ {m : ByteMem} {g : Nat → UInt32} {lctx} (A : ArenaValid m g env lctx), Inv A → ∀ (v : UInt32),
    ∃ A' : ArenaValid m (setAt g 41 v) env lctx,
      Proofs.InferAppBinder.ArenaMono A A' ∧ Inv A' ∧ A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr ∧
      (AuxDisjExpr A → AuxDisjExpr A')
  hScratchMod   : ∀ {m m' : ByteMem} {g g' : Nat → UInt32} {lctx} (A : ArenaValid m g env lctx), Inv A →
    m'.sizeBytes = m.sizeBytes → (∀ x : UInt32, ¬ WhnfScratchRegion x.toNat → m'.read8 x = m.read8 x) →
    (∀ i : Nat, i ≠ 9 → i ≠ 10 → i ≠ 33 → i ≠ 34 → g' i = g i) → g' 10 = g 10 →
    (∀ x : UInt32, 0x3B000000 ≤ x.toNat → x.toNat < (g 10).toNat → m'.read8 x = m.read8 x) →
    ∃ A' : ArenaValid m' g' env lctx, KnotFrame A A' ∧ Inv A' ∧ A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr
  hWsBMod       : ∀ {m m' : ByteMem} {g g' : Nat → UInt32} {lctx} (A : ArenaValid m g env lctx), Inv A →
    m'.sizeBytes = m.sizeBytes → (∀ x : UInt32, ¬ WhnfScratchRegion x.toNat → m'.read8 x = m.read8 x) →
    (∀ i : Nat, i ≠ 9 → i ≠ 10 → g' i = g i) →
    (∀ x : UInt32, 0x3B000000 ≤ x.toNat → x.toNat < (g 10).toNat → m'.read8 x = m.read8 x) →
    ∃ A' : ArenaValid m' g' env lctx, Proofs.InferAppBinder.ArenaMono A A' ∧ Inv A' ∧
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr ∧ m'.sizeBytes = m.sizeBytes ∧
      g' 5 = g 5 ∧ g' 6 = g 6 ∧ g' 40 = g 40 ∧ g' 41 = g 41 ∧
      memAgreeOn m m' 0x3C 0x05000000 ∧ memAgreeOn m m' 0x32800000 0x35000000 ∧ (AuxDisjExpr A → AuxDisjExpr A')
  hSpaStat      : ∀ {m m' : ByteMem} {g : Nat → UInt32} {lctx} (A : ArenaValid m g env lctx) (A' : ArenaValid m' g env lctx)
    {spRec spEnd : UInt32} {args : List VExpr},
    SpaArgsLayout A spRec spEnd args → A'.exprValid = A.exprValid → A'.denoteExpr = A.denoteExpr →
    (∀ x : UInt32, 0x2C ≤ x.toNat → m'.read8 x = m.read8 x) → SpaArgsLayout A' spRec spEnd args
  lctxRestore_arena : ∀ {m g lctx0 lctxExt} (Aext : ArenaValid m g env lctxExt) (m' : ByteMem) (lctxBase : UInt32),
    Inv Aext → m'.sizeBytes = m.sizeBytes →
    (∀ x : UInt32, (x.toNat < 0x2C ∨ 0x38 ≤ x.toNat) → m'.read8 x = m.read8 x) →
    (∀ id : UInt32, id ≠ 0 → id ≤ lctxBase → VLctx.find? lctx0 id = VLctx.find? lctxExt id) →
    lctxBase.toNat ≤ Kernel.lctxMaxEntries →
    ∃ A0 : ArenaValid m' (setAt g 6 lctxBase) env lctx0,
      A0.exprValid = Aext.exprValid ∧ A0.denoteExpr = Aext.denoteExpr ∧
      A0.lvlValid = Aext.lvlValid ∧ A0.denoteLevel = Aext.denoteLevel ∧ KnotFrameCore Aext A0 ∧ Inv A0
  substCtor     : ∀ {m_a g_a lctx_a} (_Aa : ArenaValid m_a g_a env lctx_a) (_floor : Nat)
    (lctx : VLctx) (_m0 : ByteMem) (_g0 : Nat → UInt32) (roBase : UInt32) (roLen : Nat),
    SubstCtorContract GeneratedVerify.verifyKernelEnv env lctx roBase roLen
  substCtor_init : ∀ {m_a g_a lctx_a} (Aa : ArenaValid m_a g_a env lctx_a) (floor : Nat)
    {m g lctx} (A : ArenaValid m g env lctx) (roBase : UInt32) (roLen : Nat),
    Inv A → KnotFrameCore Aa A → memAgreeOn m_a m 0x3B000000 floor → floor ≤ (g 10).toNat →
    (substCtor Aa floor lctx m g roBase roLen).inv A
  substCtor_out : ∀ {m_a g_a lctx_a} (Aa : ArenaValid m_a g_a env lctx_a) (floor : Nat)
    {m0 g0 m1 g1 lctx} (A1 : ArenaValid m1 g1 env lctx) (roBase : UInt32) (roLen : Nat),
    (substCtor Aa floor lctx m0 g0 roBase roLen).inv A1 →
    Inv A1 ∧ KnotFrameCore Aa A1 ∧ memAgreeOn m_a m1 0x3B000000 floor ∧ floor ≤ (g1 10).toNat ∧
    memAgreeOn m0 m1 0x3B000000 (g0 10).toNat ∧ g1 6 = g0 6 ∧ g1 10 = g0 10 ∧ g1 41 = g0 41
  -- Pure DTT regularity, weakening, and `.proj` congruence
  hasType_sort    : ∀ {lctx e ty}, Spec.HasType env lctx e ty → ∃ u, Spec.HasType env lctx ty (.sort u)
  forall_dom_sort : ∀ {lctx nm dom body bi u}, Spec.HasType env lctx (.forallE nm dom body bi) (.sort u) → ∃ u1, Spec.HasType env lctx dom (.sort u1)
  whnf_type_sort  : ∀ {lctx e t w}, Spec.HasType env lctx e t → Spec.IsDefEq env lctx t w → ∃ u, Spec.HasType env lctx w (.sort u)
  hasType_closed  : ∀ {lctx e ty}, Spec.HasType env lctx e ty → ty.looseBVarRange = 0
  defEq_weaken    : ∀ {lctx lctxExt t1 t2}, (∀ id d, VLctx.find? lctx id = some d → VLctx.find? lctxExt id = some d) →
    Spec.IsDefEq env lctx t1 t2 → Spec.IsDefEq env lctxExt t1 t2
  hProjCong       : ∀ {lctx : VLctx} {s idx : UInt32} {i1 i2 : VExpr},
    Spec.IsDefEq env lctx i1 i2 → Spec.IsDefEq env lctx (.proj s idx i1) (.proj s idx i2)

/-- Remaining arena-allocator, substitution, and typing-helper contracts on `GeneratedVerify.verifyKernelEnv`
    (with `cachePut_pwp`, `set_error`, `stat_inc`, `r2_ctx_*`, `env_find`, `spOverflow_*` all discharged,
    and `lvlSucc_pwp` / `mkSort_pwp` deduplicated across `VerifyKnotAuxOps` & `InferTypeAuxOps`). -/
structure VerifyClosedAllocSubstOps (env : VEnv) (Inv : KnotInv env) where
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
  instEq_pwp : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A →
    ∀ (dom ptr len argTy : UInt32) (batch : List VExpr), ArgsValid A ptr len.toNat batch →
      ∃ spec body, GeneratedVerify.verifyKernelEnv FuncId.r2_inst_eq_closed = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
        spec.numParams = 5 ∧ spec.numResults = 1 ∧
        PWP GeneratedVerify.verifyKernelEnv body.instrs ⟨initLocals [dom, ptr, len, 0, argTy], g, m, []⟩
          (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
            st1.mem = m ∧ st1.globals = g ∧ (r ≠ 0 → A.denoteExpr argTy = VExpr.instantiateRevClosed batch 0 (A.denoteExpr dom)))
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
  mkForall_pwp : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ (nm dom bd bi : UInt32), A.exprValid dom → A.exprValid bd →
    ∃ spec body, GeneratedVerify.verifyKernelEnv FuncId.expr_mk_forall = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
      spec.numParams = 4 ∧ spec.numResults = 1 ∧
      PWP GeneratedVerify.verifyKernelEnv body.instrs ⟨initLocals [nm, dom, bd, bi], g, m, []⟩
        (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
          ∃ A1 : ArenaValid st1.mem st1.globals env lctx, KnotFrame A A1 ∧ Inv A1 ∧ A1.exprValid r ∧
            A1.denoteExpr r = .forallE nm (A.denoteExpr dom) (A.denoteExpr bd) bi)
  mkConst_pwp : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ (nm : UInt32),
    ∃ spec body, GeneratedVerify.verifyKernelEnv FuncId.expr_mk_const = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
      spec.numParams = 3 ∧ spec.numResults = 1 ∧
      PWP GeneratedVerify.verifyKernelEnv body.instrs ⟨initLocals [nm, 0, 0], g, m, []⟩
        (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
          ∃ A1 : ArenaValid st1.mem st1.globals env lctx, KnotFrame A A1 ∧ Inv A1 ∧ (r ≠ 0 → A1.exprValid r ∧ A1.denoteExpr r = .const nm []))
  mkApp_spa_pwp : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A →
    ∀ (fn arg baseSp : UInt32) (restArgs : List VExpr),
      A.exprValid fn → A.exprValid arg → SpaArgsLayout A baseSp (g 9) restArgs →
      ∀ {locs rest is Q},
        (∀ m' g' (A' : ArenaValid m' g' env lctx) r, KnotFrame A A' → Inv A' →
          SpaArgsLayout A' baseSp (g' 9) restArgs → A'.exprValid r →
          A'.denoteExpr r = .app (A.denoteExpr fn) (A.denoteExpr arg) →
          PWP GeneratedVerify.verifyKernelEnv is ⟨locs, g', m', r :: rest⟩ Q) →
        PWP GeneratedVerify.verifyKernelEnv (.call FuncId.expr_mk_app :: is) ⟨locs, g, m, arg :: fn :: rest⟩ Q
  mkNameU32x2_pwp : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ (a b c d : UInt32),
    ∃ spec body, GeneratedVerify.verifyKernelEnv FuncId.chk_mk_name_u32x2 = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
      spec.numParams = 4 ∧ spec.numResults = 1 ∧
      PWP GeneratedVerify.verifyKernelEnv body.instrs ⟨initLocals [a, b, c, d], g, m, []⟩
        (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ nm, takeResults 1 st1.stack = some [nm] →
          ∃ A1 : ArenaValid st1.mem st1.globals env lctx, KnotFrame A A1 ∧ Inv A1 ∧
            (∀ decl : VDecl, VEnv.find? env nm = some decl → decl.lparams = []))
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
  inst1_spa_pwp : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A →
    ∀ (bd val spRec : UInt32) (args : List VExpr), A.exprValid bd → A.exprValid val → SpaArgsLayout A spRec (g 9) args →
    ∃ spec body, GeneratedVerify.verifyKernelEnv FuncId.expr_instantiate1 = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
      spec.numParams = 2 ∧ spec.numResults = 1 ∧
      PWP GeneratedVerify.verifyKernelEnv body.instrs ⟨initLocals [bd, val], g, m, []⟩
        (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
          ∃ A1 : ArenaValid st1.mem st1.globals env lctx, KnotFrame A A1 ∧ Inv A1 ∧ SpaArgsLayout A1 spRec (st1.globals 9) args ∧
            A1.exprValid r ∧ A1.denoteExpr r = (A.denoteExpr bd).instantiate1 (A.denoteExpr val))
  instRevClosed_spa_pwp : ∀ (n : Nat) {m g lctx} (A : ArenaValid m g env lctx), Inv A →
    ∀ (bd spB0 cnt spRec : UInt32) (pushed remArgs : List VExpr),
      A.exprValid bd → SpaArgsLayout A spRec (g 9) remArgs → cnt.toNat = pushed.length → (∀ x ∈ pushed, x.looseBVarRange = 0) →
      ∀ {locs rest is Q},
        (∀ m' g' (A' : ArenaValid m' g' env lctx) r, KnotFrame A A' → Inv A' → g' 10 = g 10 →
          SpaArgsLayout A' spRec (g' 9) remArgs → A'.exprValid r ∧ A'.denoteExpr r = VExpr.instantiateRevClosed pushed 0 (A.denoteExpr bd) →
          PWPn GeneratedVerify.verifyKernelEnv n is ⟨locs, g', m', r :: rest⟩ Q) →
        PWPn GeneratedVerify.verifyKernelEnv n (.call FuncId.r2_inst_rev_closed :: is) ⟨locs, g, m, (0 : UInt32) :: cnt :: spB0 :: bd :: rest⟩ Q
  substLevels_pwp : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A →
    ∀ (tyIdx lpOff lvlsOff lvlsLen : UInt32) (d : VDecl) (ls : List VLevel),
      A.exprValid tyIdx → A.denoteExpr tyIdx = d.type → ls.length = d.lparams.length → lvlsLen.toNat = ls.length →
      ∃ spec body, GeneratedVerify.verifyKernelEnv FuncId.r2_subst_levels = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
        spec.numParams = 4 ∧ spec.numResults = 1 ∧
        PWP GeneratedVerify.verifyKernelEnv body.instrs ⟨initLocals [tyIdx, lpOff, lvlsOff, lvlsLen], g, m, []⟩
          (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
            ∃ A1 : ArenaValid st1.mem st1.globals env lctx, KnotFrame A A1 ∧ Inv A1 ∧
              (r ≠ 0 → A1.exprValid r ∧ A1.denoteExpr r = d.type.substLevels d.lparams ls))
  checkType_pwpn : ∀ n, VerifyKnotState env Inv n →
    ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ (e ty : UInt32), A.exprValid e → A.exprValid ty →
      ∃ spec body, GeneratedVerify.verifyKernelEnv FuncId.chk_check_type = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
        spec.numParams = 2 ∧ spec.numResults = 1 ∧
        PWPn GeneratedVerify.verifyKernelEnv n body.instrs ⟨initLocals [e, ty], g, m, []⟩
          (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] → r ≠ 0 →
            ∃ A1 : ArenaValid st1.mem st1.globals env lctx, KnotFrame A A1 ∧ Inv A1 ∧ Spec.HasType env lctx (A.denoteExpr e) (A.denoteExpr ty))
  inferProj_pwpn : ∀ (n : Nat) {m g lctx} (A : ArenaValid m g env lctx), Inv A →
    ∀ (e : UInt32), A.exprValid e → (A.denoteExpr e).tag = 10 → InferReady0 g (A.denoteExpr e) →
    ∃ spec body, GeneratedVerify.verifyKernelEnv FuncId.chk_infer_proj = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
      spec.numParams = 1 ∧ spec.numResults = 1 ∧
      PWPn GeneratedVerify.verifyKernelEnv n body.instrs ⟨initLocals [e], g, m, []⟩ (InferPost Inv A e)

/-- Remaining open `DefEqCore` (7/18 + `hProjCong` in `VerifyClosedInvOps`) & `WhnfEval` (3/11)
    helpers after discharging **10/18** `DefEqCore` and **4/11** `WhnfEval` fields from real bytecode! -/
structure VerifyClosedWhnfDefEqOps (env : VEnv) (Inv : KnotInv env) where
  -- 5 tiny leaf predicates feeding the 10 discharged DefEqCore proofs
  hLvl       : ∀ n, VerifyLevelIsEquivPwpn env n
  hNat       : ∀ n, VerifyNatBeqPwpn env Inv n
  hStr       : ∀ n, VerifyStrEqPwpn env Inv n
  hUninst    : ∀ n, VerifyUninstTypePwpn env Inv n
  hInferType : ∀ n {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ {e : UInt32}, A.exprValid e →
    ∀ {locs rest is Q},
      (∀ m' g' (A' : ArenaValid m' g' env lctx) ty, KnotFrame A A' → Inv A' →
        (ty ≠ 0 → A'.exprValid ty ∧ HasType env lctx (A.denoteExpr e) (A'.denoteExpr ty)) →
        PWPn GeneratedVerify.verifyKernelEnv n is ⟨locs, g', m', ty :: rest⟩ Q) →
      PWPn GeneratedVerify.verifyKernelEnv n (.call FuncId.infer_type :: is) ⟨locs, g, m, e :: rest⟩ Q
  -- 7 remaining open `VerifyDefEqCoreCallees` (down from 18!)
  hBinding   : ∀ n, VDefEqBin3Pwpn env Inv n FuncId.r2_is_def_eq_binding
  hUnfoldDef : ∀ n {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ {e : UInt32} (_ : A.exprValid e) {locs rest is Q},
    (∀ m' g' (A' : ArenaValid m' g' env lctx) u, KnotFrame A A' → Inv A' →
      (u ≠ 0 → A'.exprValid u ∧ Spec.IsDefEq env lctx (A.denoteExpr e) (A'.denoteExpr u)) →
      PWPn GeneratedVerify.verifyKernelEnv n is ⟨locs, g', m', u :: rest⟩ Q) →
    PWPn GeneratedVerify.verifyKernelEnv n (.call FuncId.r2_unfold_def_step :: is) ⟨locs, g, m, e :: rest⟩ Q
  hEta       : ∀ n, VDefEqBinPwpn env Inv n FuncId.r2_def_eq_eta
  hLitNat    : ∀ n, VDefEqBinPwpn env Inv n FuncId.r2_def_eq_lit_nat
  hLitStr    : ∀ n, VDefEqBinPwpn env Inv n FuncId.r2_def_eq_lit_str
  hStructEta : ∀ n, VDefEqBinPwpn env Inv n FuncId.r2_try_struct_eta
  hUnit      : ∀ n, VDefEqBinPwpn env Inv n FuncId.r2_try_def_eq_unit
  -- 3 remaining open `WhnfEvalAuxOps` bytecode blocks (down from 11!)
  cacheStore_pwp : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A →
    ∀ (orig res ctx : UInt32), A.exprValid orig → A.exprValid res →
    Spec.IsDefEq env lctx (A.denoteExpr orig) (A.denoteExpr res) →
    ∃ spec body, GeneratedVerify.verifyKernelEnv FuncId.r2_whnf_cache_store = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
      spec.numParams = 3 ∧ spec.numResults = 0 ∧
      PWP GeneratedVerify.verifyKernelEnv body.instrs ⟨initLocals [orig, res, ctx], g, m, []⟩
        (fun cc st1 => (cc = .normal ∨ cc = .ret) → st1.stack = [] ∧
          ∃ A1 : ArenaValid st1.mem st1.globals env lctx, KnotFrame A A1 ∧ Inv A1)
  hProjConstBlock : ∀ (n : Nat) (projBody constBody : List Instr)
    {m0 m g0 g lctx} (A0 : ArenaValid m0 g0 env lctx) (A : ArenaValid m g env lctx)
    (e0 : UInt32) (locs : Nat → UInt32) (Q : CtrlPred),
    WhnfMainState Inv A0 A e0 locs →
    (∀ st' (A' : ArenaValid st'.mem st'.globals env lctx), WhnfMainState Inv A0 A' e0 st'.locals → st'.stack = [] →
      Q .normal st' ∧ Q (.br 0) st' ∧ Q (.br 1) st') →
    (∀ st', WhnfDispInv Inv A0 e0 st' → Q (.br 4) st') →
    PWPn GeneratedVerify.verifyKernelEnv n [.localGet 11, .i32Const 10, .i32Eq, .ifElse .empty projBody [],
      .localGet 11, .i32Const 3, .i32Eq, .ifElse .empty constBody [], .br 1] ⟨locs, g, m, []⟩ Q
  hLoopRest : ∀ (n : Nat) (loopRest : List Instr)
    {m0 m g0 g lctx} (A0 : ArenaValid m0 g0 env lctx) (A : ArenaValid m g env lctx)
    (e0 : UInt32) (locs : Nat → UInt32) (Q : CtrlPred),
    KnotFrame A0 A → Inv A → locs 2 = e0 → locs 4 ≠ 0 →
    (∀ st', WhnfDispInv Inv A0 e0 st' → Q (.br 0) st') →
    (∀ st', WhnfPost Inv A0 e0 .ret st' → Q .ret st') →
    PWPn GeneratedVerify.verifyKernelEnv n loopRest ⟨locs, g, m, []⟩ Q

/-- Unified minimal closed-knot hypothesis bundle for `GeneratedVerify.verifyKernelEnv`. -/
structure VerifyClosedOps (env : VEnv) (Inv : KnotInv env) where
  inv : VerifyClosedInvOps env Inv
  alc : VerifyClosedAllocSubstOps env Inv
  wd  : VerifyClosedWhnfDefEqOps env Inv

end Proofs.VerifyProfile
