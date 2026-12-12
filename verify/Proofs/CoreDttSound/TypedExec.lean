import Proofs.CoreDttSound.SubEnv
import Proofs.KernelWitness

/-!
  `Proofs.CoreDttSound.TypedExec` — `Wasm.TypedEval` Execution Relation
  (`TypedExecKernelTrace` / `TypedExecKernel`) & Bidirectional `TypedBridge` Lifting.

  Defines:
  1. `TypedExecKernelTrace` / `TypedExecKernel`: multi-step kernel execution directly over
     `Wasm.typedExecRaw` (`Wasm.TypedEval`) using typed `Val.i32` values and `liftLocals`.
  2. Bidirectional lifting theorems `execKernelTrace_of_typedExecKernelTrace` and
     `typedExecKernelTrace_of_execKernelTrace` via `Wasm.byteExecRaw_of_typedExecRaw` /
     `Wasm.typedExecRaw_of_byteExecRaw` + `SubEnvOrTrap`.
-/

namespace Proofs.CoreDttSound

open Wasm Kernel Spec Generated.Vertical Generated.All
open Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf Proofs.VerticalMid
open VerticalSoundness Proofs.VerticalF2 VerticalSoundnessF2
open Proofs.VerticalF3 VerticalSoundnessF3 Proofs.InitValid Proofs.ArenaAlloc
open Proofs.KernelWitness

-- =============================================================================
-- 1. `TypedExecKernelTrace` & `TypedExecKernel` over `Wasm.TypedEval`
-- =============================================================================

/--
  Multi-step Wasm32 kernel execution relation directly over **`Wasm.TypedEval`**
  (`Wasm.typedExecRaw`), tracking allocated levels `lvls` and expressions `exprs`
  across real compiled Wasm32 allocator calls and `$chk_add_decl` acceptances.
-/
inductive TypedExecKernelTrace (tenvM : TypedModuleEnv) :
    List VLevel → List VExpr → ByteMem → (Nat → UInt32) → VEnv →
    List VDecl → ByteMem → (Nat → UInt32) → VEnv → Prop
  | nil {lvls exprs m g env} :
      TypedExecKernelTrace tenvM lvls exprs m g env [] m g env
  | allocLevelSucc {lvls exprs m m1 m' g g1 g' env env' ds fuel} {l res : UInt32}
      (hlLt : l.toNat < lvls.length)
      (hmiss : levelInternMiss m g 1 l 0)
      (hidLt : (g 2).toNat < Kernel.levelMaxEntries)
      (hnoRehash : ((g 2 + 1) <<< 1) < g 18)
      (hconstList : ∀ e : UInt32, (h : 0 < e.toNat ∧ e.toNat ≤ exprs.length) →
        ∀ n ls, exprs[e.toNat - 1]'(by omega) = .const n ls →
          let bOff := m.read32 (exprAddr e + 8)
          let cLen := m.read32 (exprAddr e + 12)
          cLen.toNat = 0 ∨
            (0x06800000 ≤ bOff.toNat ∧ bOff.toNat + cLen.toNat * 4 ≤ 0x36000000 ∧
             ∀ x ∈ readU32ListFrom m bOff 0 cLen.toNat, x ≠ g 2))
      (hdeclList : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat →
        let did := m.read32 (envHtAddr slot)
        did ≠ 0 →
          let daddr := declAddr did
          let off := m.read32 (daddr + 8)
          let len := (m.read32 (daddr + 12)).toNat
          len = 0 ∨ (0x06800000 ≤ off.toNat ∧ off.toNat + len * 4 ≤ 0x36000000))
      (hSortL1Fresh : (g 2).toNat < 256 →
        (m.read32 (sortL1Addr (g 2)) == 1 || m.read32 (sortL1Addr (g 2)) == (g 14 <<< 1)) = false)
      (hExec : typedExecRaw typedAllocLvlEnv fuel rawBody_level_mk_succ
        ([l].map .i32) (liftLocals g) m = some ([.i32 res], liftLocals g1, m1))
      (hRest : TypedExecKernelTrace tenvM (lvls ++ [.succ (lvls[l.toNat]'hlLt)]) exprs m1 g1 env ds m' g' env') :
      TypedExecKernelTrace tenvM lvls exprs m g env ds m' g' env'
  | allocExprBVar {lvls exprs m m1 m' g g1 g' env env' ds fuel} {idx res : UInt32}
      (hlt32 : idx.toNat + 1 < 2 ^ 32)
      (hSide : ConcreteExprSide m g exprs)
      (hEmpty : m.read32 (((exprHtSlotIdx (unaryHash 0 idx) (g 19)) <<< 2) + 0x44000000) = 0)
      (hL1Miss : idx < 256 →
        let caddr := (891293696 : UInt32) + (idx <<< 3)
        m.read32 caddr ≠ 1 ∧ m.read32 caddr ≠ (g 14 <<< 1))
      (hExec : typedExecRaw typedAllocExprEnv fuel spec_64.rawBytes
        ([idx].map .i32) (liftLocals g) m = some ([.i32 res], liftLocals g1, m1))
      (hRest : TypedExecKernelTrace tenvM lvls (exprs ++ [.bvar idx.toNat]) m1 g1 env ds m' g' env') :
      TypedExecKernelTrace tenvM lvls exprs m g env ds m' g' env'
  | allocExprSort {lvls exprs m m1 m' g g1 g' env env' ds fuel} {lvl res : UInt32}
      (hlLt : lvl.toNat < lvls.length)
      (hlp01 : (m.read8 (0x37400000 + lvl)).toNat ≤ 1)
      (hSide : ConcreteExprSide m g exprs)
      (hEmpty : m.read32 (((exprHtSlotIdx (unaryHash 2 lvl) (g 19)) <<< 2) + 0x44000000) = 0)
      (hL1Miss : lvl < 256 →
        let caddr := sortL1Addr lvl
        m.read32 caddr ≠ 1 ∧ m.read32 caddr ≠ (g 14 <<< 1))
      (hExec : typedExecRaw typedAllocExprEnv fuel spec_66.rawBytes
        ([lvl].map .i32) (liftLocals g) m = some ([.i32 res], liftLocals g1, m1))
      (hRest : TypedExecKernelTrace tenvM lvls (exprs ++ [.sort (lvls[lvl.toNat]'hlLt)]) m1 g1 env ds m' g' env') :
      TypedExecKernelTrace tenvM lvls exprs m g env ds m' g' env'
  | allocExprApp {lvls exprs m m1 m' g g1 g' env env' ds fuel} {fn arg h lbr flags res : UInt32}
      (hfn : 0 < fn.toNat ∧ fn.toNat ≤ exprs.length)
      (harg : 0 < arg.toNat ∧ arg.toNat ≤ exprs.length)
      (hSide : ConcreteExprSide m g exprs)
      (hEmpty : m.read32 (((exprHtSlotIdx h (g 19)) <<< 2) + 0x44000000) = 0)
      (hExec : typedExecRaw typedAllocExprEnv fuel spec_55.rawBytes
        ([4, fn, arg, 0, 0, h, lbr, flags].map .i32) (liftLocals g) m = some ([.i32 res], liftLocals g1, m1))
      (hRest : TypedExecKernelTrace tenvM lvls
        (exprs ++ [.app (exprs[fn.toNat - 1]'(by omega)) (exprs[arg.toNat - 1]'(by omega))])
        m1 g1 env ds m' g' env') :
      TypedExecKernelTrace tenvM lvls exprs m g env ds m' g' env'
  | allocExprLam {lvls exprs m m1 m' g g1 g' env env' ds fuel} {name ty body bi res : UInt32}
      (hty : 0 < ty.toNat ∧ ty.toNat ≤ exprs.length)
      (hbd : 0 < body.toNat ∧ body.toNat ≤ exprs.length)
      (hSide : ConcreteExprSide m g exprs)
      (hEmpty : m.read32 (((exprHtSlotIdx (quadHash 261 name ty body bi) (g 19)) <<< 2) + 0x44000000) = 0)
      (hExec : typedExecRaw typedAllocExprEnv fuel spec_72.rawBytes
        ([name, ty, body, bi].map .i32) (liftLocals g) m = some ([.i32 res], liftLocals g1, m1))
      (hRest : TypedExecKernelTrace tenvM lvls
        (exprs ++ [.lam name (exprs[ty.toNat - 1]'(by omega)) (exprs[body.toNat - 1]'(by omega)) bi])
        m1 g1 env ds m' g' env') :
      TypedExecKernelTrace tenvM lvls exprs m g env ds m' g' env'
  | allocExprForall {lvls exprs m m1 m' g g1 g' env env' ds fuel} {name ty body bi res : UInt32}
      (hty : 0 < ty.toNat ∧ ty.toNat ≤ exprs.length)
      (hbd : 0 < body.toNat ∧ body.toNat ≤ exprs.length)
      (hSide : ConcreteExprSide m g exprs)
      (hEmpty : m.read32 (((exprHtSlotIdx (quadHash 262 name ty body bi) (g 19)) <<< 2) + 0x44000000) = 0)
      (hExec : typedExecRaw typedAllocExprEnv fuel spec_73.rawBytes
        ([name, ty, body, bi].map .i32) (liftLocals g) m = some ([.i32 res], liftLocals g1, m1))
      (hRest : TypedExecKernelTrace tenvM lvls
        (exprs ++ [.forallE name (exprs[ty.toNat - 1]'(by omega)) (exprs[body.toNat - 1]'(by omega)) bi])
        m1 g1 env ds m' g' env') :
      TypedExecKernelTrace tenvM lvls exprs m g env ds m' g' env'
  | allocExprLet {lvls exprs m m1 m' g g1 g' env env' ds fuel} {name ty val body res : UInt32}
      (hty : 0 < ty.toNat ∧ ty.toNat ≤ exprs.length)
      (hval : 0 < val.toNat ∧ val.toNat ≤ exprs.length)
      (hbd : 0 < body.toNat ∧ body.toNat ≤ exprs.length)
      (hSide : ConcreteExprSide m g exprs)
      (hEmpty : m.read32 (((exprHtSlotIdx (quadHash 263 name ty val body) (g 19)) <<< 2) + 0x44000000) = 0)
      (hExec : typedExecRaw typedAllocExprEnv fuel spec_74.rawBytes
        ([name, ty, val, body].map .i32) (liftLocals g) m = some ([.i32 res], liftLocals g1, m1))
      (hRest : TypedExecKernelTrace tenvM lvls
        (exprs ++ [.letE name (exprs[ty.toNat - 1]'(by omega)) (exprs[val.toNat - 1]'(by omega))
          (exprs[body.toNat - 1]'(by omega))])
        m1 g1 env ds m' g' env') :
      TypedExecKernelTrace tenvM lvls exprs m g env ds m' g' env'
  | allocExprMData {lvls exprs m m1 m' g g1 g' env env' ds fuel} {inner res : UInt32}
      (hinn : 0 < inner.toNat ∧ inner.toNat ≤ exprs.length)
      (hSide : ConcreteExprSide m g exprs)
      (hEmpty : m.read32 (((exprHtSlotIdx (hashMixVal 267 inner) (g 19)) <<< 2) + 0x44000000) = 0)
      (hExec : typedExecRaw typedAllocExprEnv fuel spec_79.rawBytes
        ([inner].map .i32) (liftLocals g) m = some ([.i32 res], liftLocals g1, m1))
      (hRest : TypedExecKernelTrace tenvM lvls (exprs ++ [.mdata (exprs[inner.toNat - 1]'(by omega))])
        m1 g1 env ds m' g' env') :
      TypedExecKernelTrace tenvM lvls exprs m g env ds m' g' env'
  | addDecl {lvls exprs m m1 m' g g1 g' env env' ds fuel} {req : F3DeclReq} {d : VDecl}
      (hkind : req.kind = 1 ∨ req.kind = 2 ∨ (req.kind = 3 ∧ req.reqProp = 1))
      (hnameLt : req.name.toNat < 2097151)
      (hlpBuf : req.lpsLen.toNat = 0 ∨
        (0x2C ≤ req.lpsOff.toNat ∧ req.lpsOff.toNat + req.lpsLen.toNat * 4 ≤ 0x32800000))
      (hgCntGt1 : ¬((g 5 + 1 : UInt32) ≤ 1))
      (hgCntBound : (g 5 + 1).toNat ≤ declMaxEntries)
      (hnoGrow : ¬(g 40 < (0xFFFFF : UInt32) ∧ g 40 >>> (1 : UInt32) < g 5 + 1))
      (htIdx : 0 < req.typeE.toNat ∧ req.typeE.toNat ≤ exprs.length)
      (htCore : IsCoreDttExpr (exprs[req.typeE.toNat - 1]'(by omega)))
      (htTyWhnf : ∀ tyIdx : UInt32, (h : 0 < tyIdx.toNat ∧ tyIdx.toNat ≤ exprs.length) →
        Spec.HasType env [] (exprs[req.typeE.toNat - 1]'(by omega)) (exprs[tyIdx.toNat - 1]'(by omega)) →
        Proofs.DeclAlloc.WhnfFastPath (exprs[tyIdx.toNat - 1]'(by omega)))
      (htNoLp : exprHasLpBit m req.typeE = false)
      (hvInfo : req.kind ≠ 1 →
        ∃ (hvIdx : 0 < req.valE.toNat ∧ req.valE.toNat ≤ exprs.length),
          IsCoreDttExpr (exprs[req.valE.toNat - 1]'(by omega)) ∧
          exprHasLpBit m req.valE = false ∧
          ((exprs[req.valE.toNat - 1]'(by omega)).tag ≠ 5 ∨
           (exprs[req.typeE.toNat - 1]'(by omega)).tag ≠ 6))
      (hdEq : d = mkDeclOfKind req.kind req.name (readU32ListFrom m req.lpsOff 0 req.lpsLen.toNat)
                    (exprs[req.typeE.toNat - 1]'(by omega))
                    (if h : 0 < req.valE.toNat ∧ req.valE.toNat ≤ exprs.length
                     then exprs[req.valE.toNat - 1]'(by omega) else .sort .zero)
                    req.hints)
      (hExec : typedExecRaw tenvM fuel rawBody_chk_add_decl
        ([req.kind, req.name, req.lpsOff, req.lpsLen, req.typeE, req.valE, req.hints, req.reqProp].map .i32)
        (liftLocals g) m = some ([.i32 1], liftLocals g1, m1))
      (hRest : TypedExecKernelTrace tenvM lvls exprs m1 g1 (d :: env) ds m' g' env') :
      TypedExecKernelTrace tenvM lvls exprs m g env (d :: ds) m' g' env'

/-- Top-level `Wasm.TypedEval` kernel execution starting from initial tables `[.zero]`, `[]`. -/
def TypedExecKernel (tenvM : TypedModuleEnv) (m : ByteMem) (g : Nat → UInt32) (env : VEnv)
    (ds : List VDecl) (m' : ByteMem) (g' : Nat → UInt32) (env' : VEnv) : Prop :=
  TypedExecKernelTrace tenvM [.zero] [] m g env ds m' g' env'

-- =============================================================================
-- 2. Bidirectional Lifting: `TypedExecKernelTrace ↔ ExecKernelTrace`
-- =============================================================================

private theorem liftLocals_inj {g1 g2 : Nat → UInt32} (h : liftLocals g1 = liftLocals g2) :
    g1 = g2 := by
  funext k; have hk := congrFun h k; simp only [liftLocals, Val.i32.injEq] at hk; exact hk

private theorem byteExec_of_typed_single {tenv : TypedModuleEnv} {env envBig : ModuleEnv}
    (hex : EnvI32Exact tenv env) (hcl : EnvClosed env) (hsub : SubEnvOrTrap env envBig)
    {fidx : Nat} {s : FuncSpec} (hf : env fidx = some s)
    {fuel : Nat} {args : List UInt32} {g g1 : Nat → UInt32} {m m1 : ByteMem} {res : UInt32}
    (ht : typedExecRaw tenv fuel s.rawBytes (args.map .i32) (liftLocals g) m =
      some ([.i32 res], liftLocals g1, m1)) :
    byteExecRaw envBig fuel s.rawBytes args g m = some ([res], g1, m1) := by
  obtain ⟨body, hdec, hexB⟩ := hex.callees_exact fidx s hf
  obtain ⟨body', hdec', hclB⟩ := hcl fidx s hf
  rw [hdec] at hdec'; cases hdec'
  obtain ⟨rs, g', hrs, hg', hb⟩ := byteExecRaw_of_typedExecRaw hex hdec hexB ht
  have hgEq : g1 = g' := liftLocals_inj hg'
  subst hgEq
  cases rs with
  | nil => cases hrs
  | cons v tl =>
    cases tl with
    | cons _ _ => cases hrs
    | nil =>
      simp only [List.map_cons, List.map_nil, List.cons.injEq, Val.i32.injEq, and_true] at hrs
      subst hrs
      exact byteExecRaw_subEnvOrTrap_fwd hcl hsub hdec hclB hb

private theorem typed_of_byteExec_single {tenv : TypedModuleEnv} {env envBig : ModuleEnv}
    (hex : EnvI32Exact tenv env) (hcl : EnvClosed env) (hsub : SubEnvOrTrap env envBig)
    {fidx : Nat} {s : FuncSpec} (hf : env fidx = some s)
    {fuel : Nat} {args : List UInt32} {g g1 : Nat → UInt32} {m m1 : ByteMem} {res : UInt32}
    (hb : byteExecRaw envBig fuel s.rawBytes args g m = some ([res], g1, m1)) :
    typedExecRaw tenv fuel s.rawBytes (args.map .i32) (liftLocals g) m =
      some ([.i32 res], liftLocals g1, m1) := by
  obtain ⟨body, hdec, hexB⟩ := hex.callees_exact fidx s hf
  obtain ⟨body', hdec', hclB⟩ := hcl fidx s hf
  rw [hdec] at hdec'; cases hdec'
  have hb1 := byteExecRaw_subEnvOrTrap_bwd hcl hsub hdec hclB hb
  exact typedExecRaw_of_byteExecRaw hex hdec hexB hb1

/-- Soundness direction: ANY `TypedExecKernelTrace` lifts to `ExecKernelTrace` via `TypedBridge`. -/
theorem execKernelTrace_of_typedExecKernelTrace
    {envM : ModuleEnv} {tenvM : TypedModuleEnv}
    (hext : ExtendsVerticalEnv envM) (hExactM : EnvI32Exact tenvM envM)
    {lvls : List VLevel} {exprs : List VExpr}
    {m m' : ByteMem} {g g' : Nat → UInt32} {env env' : VEnv} {ds : List VDecl}
    (hRun : TypedExecKernelTrace tenvM lvls exprs m g env ds m' g' env') :
    ExecKernelTrace envM lvls exprs m g env ds m' g' env' := by
  have h248 : envM FuncId.chk_add_decl =
      some { numParams := 8, numResults := 1, rawBytes := rawBody_chk_add_decl } := by
    rw [hext FuncId.chk_add_decl (by decide) (by decide)]; rfl
  obtain ⟨body248, hdec248, hex248⟩ := hExactM.callees_exact FuncId.chk_add_decl _ h248
  induction hRun with
  | nil => exact .nil
  | allocLevelSucc hlLt hm hid hnr hcl hdl hsl1 hex _ ih =>
    exact .allocLevelSucc hlLt hm hid hnr hcl hdl hsl1
      (byteExec_of_typed_single allocLvlEnv_i32Exact allocLvlEnv_closed allocLvlEnv_sub
        (fidx := FuncId.level_mk_succ)
        (s := { numParams := 1, numResults := 1, rawBytes := rawBody_level_mk_succ }) rfl hex) ih
  | allocExprBVar h32 hS hE hL1 hex _ ih =>
    exact .allocExprBVar h32 hS hE hL1
      (byteExec_of_typed_single allocExprEnv_i32Exact allocExprEnv_closed allocExprEnv_sub
        (fidx := 64) (s := spec_64) rfl hex) ih
  | allocExprSort hlLt hlp hS hE hL1 hex _ ih =>
    exact .allocExprSort hlLt hlp hS hE hL1
      (byteExec_of_typed_single allocExprEnv_i32Exact allocExprEnv_closed allocExprEnv_sub
        (fidx := 66) (s := spec_66) rfl hex) ih
  | allocExprApp hfn harg hS hE hex _ ih =>
    exact .allocExprApp hfn harg hS hE
      (byteExec_of_typed_single allocExprEnv_i32Exact allocExprEnv_closed allocExprEnv_sub
        (fidx := 55) (s := spec_55) rfl hex) ih
  | allocExprLam hty hbd hS hE hex _ ih =>
    exact .allocExprLam hty hbd hS hE
      (byteExec_of_typed_single allocExprEnv_i32Exact allocExprEnv_closed allocExprEnv_sub
        (fidx := 72) (s := spec_72) rfl hex) ih
  | allocExprForall hty hbd hS hE hex _ ih =>
    exact .allocExprForall hty hbd hS hE
      (byteExec_of_typed_single allocExprEnv_i32Exact allocExprEnv_closed allocExprEnv_sub
        (fidx := 73) (s := spec_73) rfl hex) ih
  | allocExprLet hty hval hbd hS hE hex _ ih =>
    exact .allocExprLet hty hval hbd hS hE
      (byteExec_of_typed_single allocExprEnv_i32Exact allocExprEnv_closed allocExprEnv_sub
        (fidx := 74) (s := spec_74) rfl hex) ih
  | allocExprMData hinn hS hE hex _ ih =>
    exact .allocExprMData hinn hS hE
      (byteExec_of_typed_single allocExprEnv_i32Exact allocExprEnv_closed allocExprEnv_sub
        (fidx := 79) (s := spec_79) rfl hex) ih
  | addDecl hk hn hlp hc1 hc2 hng hti htc htw hnlp hvi hd hex _ ih =>
    obtain ⟨gB, hgB, hAddB⟩ := byteExecRaw_accept_of_typedExecRaw hExactM hdec248 hex248 hex
    have hgEq : _ = gB := liftLocals_inj hgB
    rw [hgEq] at ih
    exact .addDecl hk hn hlp hc1 hc2 hng hti htc htw hnlp hvi hd hAddB ih

/-- Witness direction: ANY `ExecKernelTrace` lifts to `TypedExecKernelTrace` via `TypedBridge`. -/
theorem typedExecKernelTrace_of_execKernelTrace
    {envM : ModuleEnv} {tenvM : TypedModuleEnv}
    (hext : ExtendsVerticalEnv envM) (hExactM : EnvI32Exact tenvM envM)
    {lvls : List VLevel} {exprs : List VExpr}
    {m m' : ByteMem} {g g' : Nat → UInt32} {env env' : VEnv} {ds : List VDecl}
    (hRun : ExecKernelTrace envM lvls exprs m g env ds m' g' env') :
    TypedExecKernelTrace tenvM lvls exprs m g env ds m' g' env' := by
  have h248 : envM FuncId.chk_add_decl =
      some { numParams := 8, numResults := 1, rawBytes := rawBody_chk_add_decl } := by
    rw [hext FuncId.chk_add_decl (by decide) (by decide)]; rfl
  obtain ⟨body248, hdec248, hex248⟩ := hExactM.callees_exact FuncId.chk_add_decl _ h248
  induction hRun with
  | nil => exact .nil
  | allocLevelSucc hlLt hm hid hnr hcl hdl hsl1 hex _ ih =>
    exact .allocLevelSucc hlLt hm hid hnr hcl hdl hsl1
      (typed_of_byteExec_single allocLvlEnv_i32Exact allocLvlEnv_closed allocLvlEnv_sub
        (fidx := FuncId.level_mk_succ)
        (s := { numParams := 1, numResults := 1, rawBytes := rawBody_level_mk_succ }) rfl hex) ih
  | allocExprBVar h32 hS hE hL1 hex _ ih =>
    exact .allocExprBVar h32 hS hE hL1
      (typed_of_byteExec_single allocExprEnv_i32Exact allocExprEnv_closed allocExprEnv_sub
        (fidx := 64) (s := spec_64) rfl hex) ih
  | allocExprSort hlLt hlp hS hE hL1 hex _ ih =>
    exact .allocExprSort hlLt hlp hS hE hL1
      (typed_of_byteExec_single allocExprEnv_i32Exact allocExprEnv_closed allocExprEnv_sub
        (fidx := 66) (s := spec_66) rfl hex) ih
  | allocExprApp hfn harg hS hE hex _ ih =>
    exact .allocExprApp hfn harg hS hE
      (typed_of_byteExec_single allocExprEnv_i32Exact allocExprEnv_closed allocExprEnv_sub
        (fidx := 55) (s := spec_55) rfl hex) ih
  | allocExprLam hty hbd hS hE hex _ ih =>
    exact .allocExprLam hty hbd hS hE
      (typed_of_byteExec_single allocExprEnv_i32Exact allocExprEnv_closed allocExprEnv_sub
        (fidx := 72) (s := spec_72) rfl hex) ih
  | allocExprForall hty hbd hS hE hex _ ih =>
    exact .allocExprForall hty hbd hS hE
      (typed_of_byteExec_single allocExprEnv_i32Exact allocExprEnv_closed allocExprEnv_sub
        (fidx := 73) (s := spec_73) rfl hex) ih
  | allocExprLet hty hval hbd hS hE hex _ ih =>
    exact .allocExprLet hty hval hbd hS hE
      (typed_of_byteExec_single allocExprEnv_i32Exact allocExprEnv_closed allocExprEnv_sub
        (fidx := 74) (s := spec_74) rfl hex) ih
  | allocExprMData hinn hS hE hex _ ih =>
    exact .allocExprMData hinn hS hE
      (typed_of_byteExec_single allocExprEnv_i32Exact allocExprEnv_closed allocExprEnv_sub
        (fidx := 79) (s := spec_79) rfl hex) ih
  | addDecl hk hn hlp hc1 hc2 hng hti htc htw hnlp hvi hd hex _ ih =>
    exact .addDecl hk hn hlp hc1 hc2 hng hti htc htw hnlp hvi hd
      (typedExecRaw_of_byteExecRaw hExactM hdec248 hex248 hex) ih

end Proofs.CoreDttSound
