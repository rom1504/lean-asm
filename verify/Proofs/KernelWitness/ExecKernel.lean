import Proofs.KernelWitness.AllocLevel

/-!
  `Proofs.KernelWitness.ExecKernel` — Honest, Non-Vacuous Multi-Step Kernel
  Execution Relation (`ExecKernelTrace` / `ExecKernel`) & Universal Inductive
  Soundness Theorem.

  Eliminates the `ExecDeclSeqF3` vacuity bug: starting from `postKernelInit`,
  the expression arena is empty (`g 3 = 1`), so a relation with only `$chk_add_decl`
  steps could only admit `ds = []`. `ExecKernelTrace` threads the concrete level
  and expression tables `(lvls, exprs)` across real Wasm32 level/expression
  allocation steps (`$level_mk_succ`, `$expr_mk_bvar`, `$expr_mk_sort`,
  `$expr_intern` [App], `$expr_mk_lam`, `$expr_mk_forall`, `$expr_mk_let`,
  `$expr_mk_mdata`) and real Wasm32 `$chk_add_decl` acceptance steps — with ZERO
  `∀ A : ArenaValid` quantifiers, making it directly instantiable on concrete
  nonempty execution witnesses from `postKernelInit`.
-/

namespace Proofs.KernelWitness

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated.Vertical Generated.All
open Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf Proofs.VerticalMid
open VerticalSoundness Proofs.VerticalF2 VerticalSoundnessF2
open Proofs.VerticalF3 VerticalSoundnessF3 Proofs.InitValid Proofs.ArenaAlloc

/-- Concrete (non-`ArenaValid`-quantified) side conditions for an expr-allocation step. -/
structure ConcreteExprSide (m : ByteMem) (g : Nat → UInt32) (exprs : List VExpr) : Prop where
  hnextLt     : (g 3 + 1).toNat < exprMaxEntries
  hNoRehash   : (g 19).toNat = 16777215 ∨ (g 3 + 1).toNat < (g 19 - (g 19 >>> 2)).toNat
  hInferFresh : ∀ s : UInt32, s.toNat < 16384 →
    let caddr := (0x36000000 : UInt32) + (s <<< 4)
    cacheEpochValid g (m.read32 (caddr + 12)) = true →
    m.read32 caddr ≠ g 3
  hConstLo    : ∀ e : UInt32, (h : 0 < e.toNat ∧ e.toNat ≤ exprs.length) →
    ∀ n ls, exprs[e.toNat - 1]'(by omega) = .const n ls →
      let cLen := m.read32 (exprAddr e + 12)
      let bOff := m.read32 (exprAddr e + 8)
      cLen = 0 ∨ (0x2C ≤ bOff.toNat ∧ bOff.toNat + cLen.toNat * 4 ≤ (exprAddr (g 3)).toNat)
  hDeclLo     : ∀ slot : UInt32, slot.toNat ≤ (g 40).toNat →
    let did := m.read32 (envHtAddr slot)
    did ≠ 0 →
      let daddr := declAddr did
      let off := m.read32 (daddr + 8)
      let len := (m.read32 (daddr + 12)).toNat
      len = 0 ∨ (0x2C ≤ off.toNat ∧ off.toNat + len * 4 ≤ (exprAddr (g 3)).toNat)

theorem ConcreteExprSide.toExprStepSide {m g env lvls exprs}
    {A : ArenaValid m g env []} (hM : ArenaMatchesTrace lvls exprs A)
    (hC : ConcreteExprSide m g exprs) : ExprStepSide A where
  hnextLt     := hC.hnextLt
  hNoRehash   := hC.hNoRehash
  hInferFresh := hC.hInferFresh
  hConstLo    := fun e he n ls hde => by
    have hidx := (hM.hExprV e).mp he
    rw [hM.hExprD e hidx] at hde
    exact hC.hConstLo e hidx n ls hde
  hDeclLo     := hC.hDeclLo

/-- Syntactic Fragment F3 check on a `VExpr` (covers all core DTT constructors
    `App`, `Lam`, `ForallE`, `LetE`, `FVar`, `Const` mono; for `Sort` see `FragmentF3`). -/
def IsCoreDttExpr : VExpr → Prop
  | .fvar _          => True
  | .const _ []      => True
  | .app _ _         => True
  | .lam _ _ _ _     => True
  | .forallE _ _ _ _ => True
  | .letE _ _ _ _    => True
  | _                => False

theorem fragmentF3_of_isCoreDtt {m g env} {A : ArenaValid m g env []} {e : UInt32}
    (heV : A.exprValid e) (hCore : IsCoreDttExpr (A.denoteExpr e)) : FragmentF3 A e := by
  cases h : A.denoteExpr e with
  | fvar fid => exact .fvar heV h
  | const c ls =>
    cases ls with
    | nil => exact .const_mono heV h
    | cons _ _ => rw [h] at hCore; exact False.elim hCore
  | app fn arg => exact .app heV h
  | lam n d b bi => exact .lam heV h
  | forallE n d b bi => exact .forallE heV h
  | letE n t v b => exact .letE heV h
  | bvar _ | sort _ | litNat _ _ _ | litStr _ | proj _ _ _ | mdata _ =>
    rw [h] at hCore; exact False.elim hCore

/--
  Honest, **non-vacuous** multi-step Wasm32 kernel execution relation tracking
  allocated levels `lvls` and expressions `exprs` across real compiled Wasm32
  allocator calls and `$chk_add_decl` acceptances.
-/
inductive ExecKernelTrace (envM : ModuleEnv) :
    List VLevel → List VExpr → ByteMem → (Nat → UInt32) → VEnv →
    List VDecl → ByteMem → (Nat → UInt32) → VEnv → Prop
  | nil {lvls exprs m g env} :
      ExecKernelTrace envM lvls exprs m g env [] m g env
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
      (hExec : byteExecRaw verticalEnv fuel rawBody_level_mk_succ [l] g m = some ([res], g1, m1))
      (hRest : ExecKernelTrace envM (lvls ++ [.succ (lvls[l.toNat]'hlLt)]) exprs m1 g1 env ds m' g' env') :
      ExecKernelTrace envM lvls exprs m g env ds m' g' env'
  | allocExprBVar {lvls exprs m m1 m' g g1 g' env env' ds fuel} {idx res : UInt32}
      (hlt32 : idx.toNat + 1 < 2 ^ 32)
      (hSide : ConcreteExprSide m g exprs)
      (hEmpty : m.read32 (((exprHtSlotIdx (unaryHash 0 idx) (g 19)) <<< 2) + 0x44000000) = 0)
      (hL1Miss : idx < 256 →
        let caddr := (891293696 : UInt32) + (idx <<< 3)
        m.read32 caddr ≠ 1 ∧ m.read32 caddr ≠ (g 14 <<< 1))
      (hExec : byteExecRaw allKernelEnv fuel spec_64.rawBytes [idx] g m = some ([res], g1, m1))
      (hRest : ExecKernelTrace envM lvls (exprs ++ [.bvar idx.toNat]) m1 g1 env ds m' g' env') :
      ExecKernelTrace envM lvls exprs m g env ds m' g' env'
  | allocExprSort {lvls exprs m m1 m' g g1 g' env env' ds fuel} {lvl res : UInt32}
      (hlLt : lvl.toNat < lvls.length)
      (hlp01 : (m.read8 (0x37400000 + lvl)).toNat ≤ 1)
      (hSide : ConcreteExprSide m g exprs)
      (hEmpty : m.read32 (((exprHtSlotIdx (unaryHash 2 lvl) (g 19)) <<< 2) + 0x44000000) = 0)
      (hL1Miss : lvl < 256 →
        let caddr := sortL1Addr lvl
        m.read32 caddr ≠ 1 ∧ m.read32 caddr ≠ (g 14 <<< 1))
      (hExec : byteExecRaw allKernelEnv fuel spec_66.rawBytes [lvl] g m = some ([res], g1, m1))
      (hRest : ExecKernelTrace envM lvls (exprs ++ [.sort (lvls[lvl.toNat]'hlLt)]) m1 g1 env ds m' g' env') :
      ExecKernelTrace envM lvls exprs m g env ds m' g' env'
  | allocExprApp {lvls exprs m m1 m' g g1 g' env env' ds fuel} {fn arg h lbr flags res : UInt32}
      (hfn : 0 < fn.toNat ∧ fn.toNat ≤ exprs.length)
      (harg : 0 < arg.toNat ∧ arg.toNat ≤ exprs.length)
      (hSide : ConcreteExprSide m g exprs)
      (hEmpty : m.read32 (((exprHtSlotIdx h (g 19)) <<< 2) + 0x44000000) = 0)
      (hExec : byteExecRaw allKernelEnv fuel spec_55.rawBytes [4, fn, arg, 0, 0, h, lbr, flags] g m =
        some ([res], g1, m1))
      (hRest : ExecKernelTrace envM lvls
        (exprs ++ [.app (exprs[fn.toNat - 1]'(by omega)) (exprs[arg.toNat - 1]'(by omega))])
        m1 g1 env ds m' g' env') :
      ExecKernelTrace envM lvls exprs m g env ds m' g' env'
  | allocExprLam {lvls exprs m m1 m' g g1 g' env env' ds fuel} {name ty body bi res : UInt32}
      (hty : 0 < ty.toNat ∧ ty.toNat ≤ exprs.length)
      (hbd : 0 < body.toNat ∧ body.toNat ≤ exprs.length)
      (hSide : ConcreteExprSide m g exprs)
      (hEmpty : m.read32 (((exprHtSlotIdx (quadHash 261 name ty body bi) (g 19)) <<< 2) + 0x44000000) = 0)
      (hExec : byteExecRaw allKernelEnv fuel spec_72.rawBytes [name, ty, body, bi] g m = some ([res], g1, m1))
      (hRest : ExecKernelTrace envM lvls
        (exprs ++ [.lam name (exprs[ty.toNat - 1]'(by omega)) (exprs[body.toNat - 1]'(by omega)) bi])
        m1 g1 env ds m' g' env') :
      ExecKernelTrace envM lvls exprs m g env ds m' g' env'
  | allocExprForall {lvls exprs m m1 m' g g1 g' env env' ds fuel} {name ty body bi res : UInt32}
      (hty : 0 < ty.toNat ∧ ty.toNat ≤ exprs.length)
      (hbd : 0 < body.toNat ∧ body.toNat ≤ exprs.length)
      (hSide : ConcreteExprSide m g exprs)
      (hEmpty : m.read32 (((exprHtSlotIdx (quadHash 262 name ty body bi) (g 19)) <<< 2) + 0x44000000) = 0)
      (hExec : byteExecRaw allKernelEnv fuel spec_73.rawBytes [name, ty, body, bi] g m = some ([res], g1, m1))
      (hRest : ExecKernelTrace envM lvls
        (exprs ++ [.forallE name (exprs[ty.toNat - 1]'(by omega)) (exprs[body.toNat - 1]'(by omega)) bi])
        m1 g1 env ds m' g' env') :
      ExecKernelTrace envM lvls exprs m g env ds m' g' env'
  | allocExprLet {lvls exprs m m1 m' g g1 g' env env' ds fuel} {name ty val body res : UInt32}
      (hty : 0 < ty.toNat ∧ ty.toNat ≤ exprs.length)
      (hval : 0 < val.toNat ∧ val.toNat ≤ exprs.length)
      (hbd : 0 < body.toNat ∧ body.toNat ≤ exprs.length)
      (hSide : ConcreteExprSide m g exprs)
      (hEmpty : m.read32 (((exprHtSlotIdx (quadHash 263 name ty val body) (g 19)) <<< 2) + 0x44000000) = 0)
      (hExec : byteExecRaw allKernelEnv fuel spec_74.rawBytes [name, ty, val, body] g m = some ([res], g1, m1))
      (hRest : ExecKernelTrace envM lvls
        (exprs ++ [.letE name (exprs[ty.toNat - 1]'(by omega)) (exprs[val.toNat - 1]'(by omega))
          (exprs[body.toNat - 1]'(by omega))])
        m1 g1 env ds m' g' env') :
      ExecKernelTrace envM lvls exprs m g env ds m' g' env'
  | allocExprMData {lvls exprs m m1 m' g g1 g' env env' ds fuel} {inner res : UInt32}
      (hinn : 0 < inner.toNat ∧ inner.toNat ≤ exprs.length)
      (hSide : ConcreteExprSide m g exprs)
      (hEmpty : m.read32 (((exprHtSlotIdx (hashMixVal 267 inner) (g 19)) <<< 2) + 0x44000000) = 0)
      (hExec : byteExecRaw allKernelEnv fuel spec_79.rawBytes [inner] g m = some ([res], g1, m1))
      (hRest : ExecKernelTrace envM lvls (exprs ++ [.mdata (exprs[inner.toNat - 1]'(by omega))])
        m1 g1 env ds m' g' env') :
      ExecKernelTrace envM lvls exprs m g env ds m' g' env'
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
      (hExec : byteExecRaw envM fuel rawBody_chk_add_decl
        [req.kind, req.name, req.lpsOff, req.lpsLen, req.typeE, req.valE, req.hints, req.reqProp]
        g m = some ([1], g1, m1))
      (hRest : ExecKernelTrace envM lvls exprs m1 g1 (d :: env) ds m' g' env') :
      ExecKernelTrace envM lvls exprs m g env (d :: ds) m' g' env'

/-- Top-level non-vacuous multi-step kernel execution starting from initial tables `[.zero]`, `[]`. -/
def ExecKernel (envM : ModuleEnv) (m : ByteMem) (g : Nat → UInt32) (env : VEnv)
    (ds : List VDecl) (m' : ByteMem) (g' : Nat → UInt32) (env' : VEnv) : Prop :=
  ExecKernelTrace envM [.zero] [] m g env ds m' g' env'

/-- Universal inductive soundness over ANY `ExecKernelTrace` run. -/
theorem execKernelTrace_sound
    {envM : ModuleEnv} (hext : ExtendsVerticalEnv envM) (hc : F3Contracts envM)
    {lvls : List VLevel} {exprs : List VExpr}
    {m m' : ByteMem} {g g' : Nat → UInt32} {env env' : VEnv} {ds : List VDecl}
    (S : KernelExecState m g env lvls exprs)
    (hRun : ExecKernelTrace envM lvls exprs m g env ds m' g' env') :
    env' = ds.reverse ++ env ∧
    Nonempty (ArenaValid m' g' env' []) ∧
    Spec.ValidEnv env' := by
  induction hRun with
  | nil =>
    exact ⟨rfl, ⟨S.f3.arena⟩, S.f3.validEnv⟩
  | @allocLevelSucc lvls exprs m m1 m' g g1 g' env env' ds fuel l res
      hlLt hmiss hidLt hnoR hcl hdl hsl1 hExec _ ih =>
    have hlV := (S.hMatch.hLvlV l).mpr hlLt
    have hcl' : ∀ e, S.f3.arena.exprValid e → ∀ n ls, S.f3.arena.denoteExpr e = .const n ls →
        let bOff := m.read32 (exprAddr e + 8)
        let cLen := m.read32 (exprAddr e + 12)
        cLen.toNat = 0 ∨ (0x06800000 ≤ bOff.toNat ∧ bOff.toNat + cLen.toNat * 4 ≤ 0x36000000 ∧
          ∀ x ∈ readU32ListFrom m bOff 0 cLen.toNat, x ≠ g 2) := fun e he n ls hde => by
      have hidx := (S.hMatch.hExprV e).mp he
      rw [S.hMatch.hExprD e hidx] at hde
      exact hcl e hidx n ls hde
    obtain ⟨_, _, ⟨S1⟩⟩ := kernelExecState_level_mk_succ S hlV hmiss hidLt hnoR hcl' hdl hsl1 hExec
    rw [S.hMatch.hLvlD l hlLt] at S1
    exact ih S1
  | allocExprBVar hlt32 hSide hEmpty hL1Miss hExec _ ih =>
    obtain ⟨_, _, ⟨S1⟩⟩ := kernelExecState_expr_mk_bvar S hlt32 (hSide.toExprStepSide S.hMatch) hEmpty hL1Miss hExec
    exact ih S1
  | @allocExprSort lvls exprs m m1 m' g g1 g' env env' ds fuel lvl res
      hlLt hlp01 hSide hEmpty hL1Miss hExec _ ih =>
    have hlV := (S.hMatch.hLvlV lvl).mpr hlLt
    obtain ⟨_, _, ⟨S1⟩⟩ := kernelExecState_expr_mk_sort S hlV hlp01 (hSide.toExprStepSide S.hMatch) hEmpty hL1Miss hExec
    rw [S.hMatch.hLvlD lvl hlLt] at S1
    exact ih S1
  | @allocExprApp lvls exprs m m1 m' g g1 g' env env' ds fuel fn arg h lbr flags res
      hfn harg hSide hEmpty hExec _ ih =>
    have hfnV := (S.hMatch.hExprV fn).mpr hfn
    have hargV := (S.hMatch.hExprV arg).mpr harg
    have hspec : ValidNewExpr S.f3.arena 4 fn arg 0 0 lbr flags
        (.app (S.f3.arena.denoteExpr fn) (S.f3.arena.denoteExpr arg)) :=
      Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, hfnV, hargV, rfl⟩)))
    obtain ⟨_, _, ⟨S1⟩⟩ := kernelExecState_expr_intern S hspec (fun _ _ h => by cases h)
      (hSide.toExprStepSide S.hMatch) hEmpty hExec
    rw [S.hMatch.hExprD fn hfn, S.hMatch.hExprD arg harg] at S1
    exact ih S1
  | @allocExprLam lvls exprs m m1 m' g g1 g' env env' ds fuel name ty body bi res
      hty hbd hSide hEmpty hExec _ ih =>
    have htyV := (S.hMatch.hExprV ty).mpr hty
    have hbdV := (S.hMatch.hExprV body).mpr hbd
    obtain ⟨_, _, ⟨S1⟩⟩ := kernelExecState_expr_mk_lam S htyV hbdV (hSide.toExprStepSide S.hMatch) hEmpty hExec
    rw [S.hMatch.hExprD ty hty, S.hMatch.hExprD body hbd] at S1
    exact ih S1
  | @allocExprForall lvls exprs m m1 m' g g1 g' env env' ds fuel name ty body bi res
      hty hbd hSide hEmpty hExec _ ih =>
    have htyV := (S.hMatch.hExprV ty).mpr hty
    have hbdV := (S.hMatch.hExprV body).mpr hbd
    obtain ⟨_, _, ⟨S1⟩⟩ := kernelExecState_expr_mk_forall S htyV hbdV (hSide.toExprStepSide S.hMatch) hEmpty hExec
    rw [S.hMatch.hExprD ty hty, S.hMatch.hExprD body hbd] at S1
    exact ih S1
  | @allocExprLet lvls exprs m m1 m' g g1 g' env env' ds fuel name ty val body res
      hty hval hbd hSide hEmpty hExec _ ih =>
    have htyV := (S.hMatch.hExprV ty).mpr hty
    have hvV := (S.hMatch.hExprV val).mpr hval
    have hbdV := (S.hMatch.hExprV body).mpr hbd
    obtain ⟨_, _, ⟨S1⟩⟩ := kernelExecState_expr_mk_let S htyV hvV hbdV (hSide.toExprStepSide S.hMatch) hEmpty hExec
    rw [S.hMatch.hExprD ty hty, S.hMatch.hExprD val hval, S.hMatch.hExprD body hbd] at S1
    exact ih S1
  | @allocExprMData lvls exprs m m1 m' g g1 g' env env' ds fuel inner res
      hinn hSide hEmpty hExec _ ih =>
    have hinV := (S.hMatch.hExprV inner).mpr hinn
    obtain ⟨_, _, ⟨S1⟩⟩ := kernelExecState_expr_mk_mdata S hinV (hSide.toExprStepSide S.hMatch) hEmpty hExec
    rw [S.hMatch.hExprD inner hinn] at S1
    exact ih S1
  | @addDecl lvls exprs m m1 m' g g1 g' env env' ds fuel req d
      hkind hnameLt hlpBuf hgCntGt1 hgCntBound hnoGrow htIdx htCore htTyWhnf htNoLp hvInfo hdEq hExec _ ih =>
    have htV := (S.hMatch.hExprV req.typeE).mpr htIdx
    have htD := S.hMatch.hExprD req.typeE htIdx
    have htF3 : FragmentF3 S.f3.arena req.typeE :=
      fragmentF3_of_isCoreDtt htV (by rw [htD]; exact htCore)
    have htTyWhnf' : ∀ ty, Spec.HasType env [] (S.f3.arena.denoteExpr req.typeE) (S.f3.arena.denoteExpr ty) →
        S.f3.arena.exprValid ty → Proofs.DeclAlloc.WhnfFastPath (S.f3.arena.denoteExpr ty) := by
      intro ty htyp htyV
      have htyIdx := (S.hMatch.hExprV ty).mp htyV
      rw [S.hMatch.hExprD ty htyIdx]
      rw [htD, S.hMatch.hExprD ty htyIdx] at htyp
      exact htTyWhnf ty htyIdx htyp
    have hvInfo' : req.kind ≠ 1 →
        S.f3.arena.exprValid req.valE ∧ FragmentF3 S.f3.arena req.valE ∧ exprHasLpBit m req.valE = false ∧
        ((S.f3.arena.denoteExpr req.valE).tag ≠ 5 ∨ (S.f3.arena.denoteExpr req.typeE).tag ≠ 6) := by
      intro hne1
      obtain ⟨hvIdx, hvCore, hvNoLp, hnotPair⟩ := hvInfo hne1
      have hvV := (S.hMatch.hExprV req.valE).mpr hvIdx
      have hvD := S.hMatch.hExprD req.valE hvIdx
      exact ⟨hvV, fragmentF3_of_isCoreDtt hvV (by rw [hvD]; exact hvCore), hvNoLp,
             by rw [hvD, htD]; exact hnotPair⟩
    have hdEq' : d = mkDeclOfKind req.kind req.name (readU32ListFrom m req.lpsOff 0 req.lpsLen.toNat)
        (S.f3.arena.denoteExpr req.typeE) (S.f3.arena.denoteExpr req.valE) req.hints := by
      rw [hdEq, htD]
      rcases hkind with hk1 | hk2 | ⟨hk3, _⟩
      · simp [mkDeclOfKind, hk1]
      · obtain ⟨hvIdx, _, _, _⟩ := hvInfo (by rw [hk2]; decide)
        simp [hvIdx, S.hMatch.hExprD req.valE hvIdx]
      · obtain ⟨hvIdx, _, _, _⟩ := hvInfo (by rw [hk3]; decide)
        simp [hvIdx, S.hMatch.hExprD req.valE hvIdx]
    obtain ⟨S1⟩ := kernelExecState_of_addDecl hext hc S hkind hnameLt hlpBuf
      hgCntGt1 hgCntBound hnoGrow ⟨htV, htF3, htTyWhnf', htNoLp, hvInfo', hdEq'⟩ hExec
    obtain ⟨henv', hA', hVE'⟩ := ih S1
    refine ⟨?_, hA', hVE'⟩
    rw [henv', List.reverse_cons, List.append_assoc]; rfl

/--
  **Flagship Wave 22 Theorem (`kernel_init_to_valid_env_execKernel`)**:
  End-to-End Non-Vacuous Multi-Step Kernel Soundness (`Init → (Alloc | AddDecl)* → ValidEnv`).
-/
theorem kernel_init_to_valid_env_execKernel
    {envM : ModuleEnv} (hext : ExtendsVerticalEnv envM) (hc : F3Contracts envM) :
    ∃ m1 m2 m_init : ByteMem,
      initMem.store32 0x0200000C 0x811C9DC5 = some m1 ∧
      m1.store32 0x0500000C 0x9E3779B9 = some m2 ∧
      byteExecRaw kernelEnv 100 Generated.rawBody_write_canaries [] postInitGlobals m2 =
        some ([], postInitGlobals, m_init) ∧
      byteExecRaw kernelEnv 130 Generated.rawBody_check_canaries [] postInitGlobals m_init =
        some ([1], postInitGlobals, m_init) ∧
      Nonempty (ArenaValid m_init postInitGlobals [] []) ∧
      (∀ (ds : List VDecl) (m_n : ByteMem) (g_n : Nat → UInt32) (env_n : VEnv),
        ExecKernel envM m_init postInitGlobals [] ds m_n g_n env_n →
        env_n = ds.reverse ∧
        Nonempty (ArenaValid m_n g_n ds.reverse []) ∧
        Spec.ValidEnv ds.reverse) := by
  obtain ⟨m1, m2, m_init, hm1, hm2, hwc, hcc, ⟨S0⟩⟩ := postKernelInit_kernelExecState
  refine ⟨m1, m2, m_init, hm1, hm2, hwc, hcc, ⟨S0.f3.arena⟩, ?_⟩
  intro ds m_n g_n env_n hRun
  obtain ⟨henv, hA', hVE'⟩ := execKernelTrace_sound hext hc S0 hRun
  simp only [List.append_nil] at henv
  subst henv
  exact ⟨rfl, hA', hVE'⟩

end Proofs.KernelWitness
