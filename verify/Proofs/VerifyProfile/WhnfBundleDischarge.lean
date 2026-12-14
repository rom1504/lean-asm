import Proofs.VerifyProfile.WhnfBetaDischarge
import Proofs.VerifyProfile.WhnfCacheDischarge

/-!
  `Proofs.VerifyProfile.WhnfBundleDischarge` — Wave 28 Track A2:
  Clean constructor bundle **`WhnfEvalAuxOps.ofDischarge`** assembling ALL 11 fields of
  `WhnfEvalAuxOps` (for BOTH `allKernelEnv` and `GeneratedVerify.verifyKernelEnv`) from our
  **4 discharged real-bytecode proofs**:
  1. `r2CtxFor_pwp` (0-hyp, real 75B `$r2_ctx_for`, `spec_121`)
  2. `spaPush_pwp` (real 47B `$r2_spa_push`, `spec_149`, push + overflow)
  3. `rebuildApp_pwp` (real 37B `$r2_rebuild_app`, `spec_152`, arbitrary spine loop)
  4. `hBetaBlock` (real 241B `whnfBetaInstrs`, single-beta + multi-Lam batch-beta loop)
  plus the 7 remaining open fields for Track B1/B2.
-/

namespace Proofs.VerifyProfile

open Wasm Wasm.Hoare Kernel Spec Generated.All Generated.Vertical Generated.Decoded
open Proofs.VerticalCore Proofs.VerticalLeaf Proofs.DeclAlloc Proofs.VerticalF2 Proofs.SubstRec Proofs.VerticalF3
open Proofs.CoreDttSound
open Proofs.WhnfDefEqSound (SpaArgsLayout WhnfScratchRegion WhnfCacheValid)

/-- Assembles ALL 11 fields of `WhnfEvalAuxOps` from our 4 real-bytecode discharges
    (`r2CtxFor_pwp_discharged`, `spaPush_pwp_discharged`, `rebuildApp_pwp_discharged`,
    `hBetaBlock_discharged`) + the 7 residual open fields. -/
theorem WhnfEvalAuxOps.ofDischarge {envM : ModuleEnv} {env : VEnv} {Inv : KnotInv env}
    (B : WhnfEvalBytecodeEnv envM)
    (H : WhnfAuxHelperEnv envM)
    (h128 : envM FuncId.r2_expr_lbr = some spec_128)
    (hWhnfCache : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → WhnfCacheValid A)
    (hScratchMod : ∀ {m m' : ByteMem} {g g' : Nat → UInt32} {lctx} (A : ArenaValid m g env lctx), Inv A →
      m'.sizeBytes = m.sizeBytes →
      (∀ x : UInt32, ¬ WhnfScratchRegion x.toNat → m'.read8 x = m.read8 x) →
      (∀ i : Nat, i ≠ 9 → i ≠ 10 → i ≠ 33 → i ≠ 34 → g' i = g i) →
      g' 10 = g 10 →
      (∀ x : UInt32, 0x3B000000 ≤ x.toNat → x.toNat < (g 10).toNat → m'.read8 x = m.read8 x) →
      ∃ A' : ArenaValid m' g' env lctx, KnotFrame A A' ∧ Inv A' ∧ A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr)
    (hSpABounds : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → 0x3A000000 ≤ (g 9).toNat ∧ (g 9).toNat ≤ 0x3B000000)
    (hSpBLo : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → 0x3B000000 ≤ (g 10).toNat)
    (hSetErr : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ (c a1 a2 : UInt32) {locs rest is Q},
      (∀ m' (A' : ArenaValid m' g env lctx), KnotFrame A A' → Inv A' → PWP envM is ⟨locs, g, m', rest⟩ Q) →
      PWP envM (.call FuncId.set_error :: is) ⟨locs, g, m, a2 :: a1 :: c :: rest⟩ Q)
    (hMkApp : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A →
      ∀ (fn arg baseSp : UInt32) (restArgs : List VExpr),
        A.exprValid fn → A.exprValid arg → SpaArgsLayout A baseSp (g 9) restArgs →
        ∀ {locs rest is Q},
          (∀ m' g' (A' : ArenaValid m' g' env lctx) r, KnotFrame A A' → Inv A' →
            SpaArgsLayout A' baseSp (g' 9) restArgs → A'.exprValid r →
            A'.denoteExpr r = .app (A.denoteExpr fn) (A.denoteExpr arg) →
            PWP envM is ⟨locs, g', m', r :: rest⟩ Q) →
          PWP envM (.call FuncId.expr_mk_app :: is) ⟨locs, g, m, arg :: fn :: rest⟩ Q)
    (hStatMod : ∀ {m m' : ByteMem} {g : Nat → UInt32} {lctx} (A : ArenaValid m g env lctx) (A' : ArenaValid m' g env lctx)
      {spRec spEnd : UInt32} {args : List VExpr},
      SpaArgsLayout A spRec spEnd args → A'.exprValid = A.exprValid → A'.denoteExpr = A.denoteExpr →
      (∀ x : UInt32, 0x2C ≤ x.toNat → m'.read8 x = m.read8 x) → SpaArgsLayout A' spRec spEnd args)
    (hInstRevClosed : ∀ (n : Nat) {m g lctx} (A : ArenaValid m g env lctx), Inv A →
      ∀ (bd spB0 cnt spRec : UInt32) (pushed remArgs : List VExpr),
        A.exprValid bd → SpaArgsLayout A spRec (g 9) remArgs → cnt.toNat = pushed.length →
        (∀ x ∈ pushed, x.looseBVarRange = 0) →
        ∀ {locs rest is Q},
          (∀ m' g' (A' : ArenaValid m' g' env lctx) r, KnotFrame A A' → Inv A' →
            g' 10 = g 10 → SpaArgsLayout A' spRec (g' 9) remArgs →
            A'.exprValid r ∧ A'.denoteExpr r = VExpr.instantiateRevClosed pushed 0 (A.denoteExpr bd) →
            PWPn envM n is ⟨locs, g', m', r :: rest⟩ Q) →
          PWPn envM n (.call FuncId.r2_inst_rev_closed :: is) ⟨locs, g, m, (0 : UInt32) :: cnt :: spB0 :: bd :: rest⟩ Q)
    (hWsBMod : ∀ {m m' : ByteMem} {g g' : Nat → UInt32} {lctx} (A : ArenaValid m g env lctx), Inv A →
      m'.sizeBytes = m.sizeBytes →
      (∀ x : UInt32, ¬ WhnfScratchRegion x.toNat → m'.read8 x = m.read8 x) →
      (∀ i : Nat, i ≠ 9 → i ≠ 10 → g' i = g i) →
      (∀ x : UInt32, 0x3B000000 ≤ x.toNat → x.toNat < (g 10).toNat → m'.read8 x = m.read8 x) →
      ∃ A' : ArenaValid m' g' env lctx, Proofs.InferAppBinder.ArenaMono A A' ∧ Inv A' ∧ A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr ∧
        m'.sizeBytes = m.sizeBytes ∧ g' 5 = g 5 ∧ g' 6 = g 6 ∧ g' 40 = g 40 ∧ g' 41 = g 41 ∧
        memAgreeOn m m' 0x3C 0x05000000 ∧ memAgreeOn m m' 0x32800000 0x35000000 ∧ (AuxDisjExpr A → AuxDisjExpr A'))
    (cacheStore_pwp : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A →
      ∀ (orig res ctx : UInt32), A.exprValid orig → A.exprValid res →
      Spec.IsDefEq env lctx (A.denoteExpr orig) (A.denoteExpr res) →
      ∃ spec body, envM FuncId.r2_whnf_cache_store = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
        spec.numParams = 3 ∧ spec.numResults = 0 ∧
        PWP envM body.instrs ⟨initLocals [orig, res, ctx], g, m, []⟩
          (fun cc st1 => (cc = .normal ∨ cc = .ret) → st1.stack = [] ∧
            ∃ A1 : ArenaValid st1.mem st1.globals env lctx, KnotFrame A A1 ∧ Inv A1))
    (inst1_pwp : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A →
      ∀ (bd val spRec : UInt32) (args : List VExpr), A.exprValid bd → A.exprValid val → SpaArgsLayout A spRec (g 9) args →
      ∃ spec body, envM FuncId.expr_instantiate1 = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
        spec.numParams = 2 ∧ spec.numResults = 1 ∧
        PWP envM body.instrs ⟨initLocals [bd, val], g, m, []⟩
          (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
            ∃ A1 : ArenaValid st1.mem st1.globals env lctx, KnotFrame A A1 ∧ Inv A1 ∧
              SpaArgsLayout A1 spRec (st1.globals 9) args ∧
              A1.exprValid r ∧ A1.denoteExpr r = (A.denoteExpr bd).instantiate1 (A.denoteExpr val)))
    (lctxVal_sound : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A →
      ∀ (id : UInt32), 1 ≤ id.toNat → id ≤ g 6 →
        let v := m.read32 (lctxAddr id + 4)
        v ≠ 0 → A.exprValid v ∧ Spec.IsDefEq env lctx (.fvar id) (A.denoteExpr v))
    (hProjConstBlock : ∀ (n : Nat) (projBody constBody : List Instr)
      {m0 m g0 g lctx} (A0 : ArenaValid m0 g0 env lctx) (A : ArenaValid m g env lctx)
      (e0 : UInt32) (locs : Nat → UInt32) (Q : CtrlPred),
      WhnfMainState Inv A0 A e0 locs →
      (∀ st' (A' : ArenaValid st'.mem st'.globals env lctx), WhnfMainState Inv A0 A' e0 st'.locals → st'.stack = [] →
        Q .normal st' ∧ Q (.br 0) st' ∧ Q (.br 1) st') →
      (∀ st', WhnfDispInv Inv A0 e0 st' → Q (.br 4) st') →
      PWPn envM n [.localGet 11, .i32Const 10, .i32Eq, .ifElse .empty projBody [],
        .localGet 11, .i32Const 3, .i32Eq, .ifElse .empty constBody [], .br 1] ⟨locs, g, m, []⟩ Q)
    (hLoopRest : ∀ (n : Nat) (loopRest : List Instr)
      {m0 m g0 g lctx} (A0 : ArenaValid m0 g0 env lctx) (A : ArenaValid m g env lctx)
      (e0 : UInt32) (locs : Nat → UInt32) (Q : CtrlPred),
      KnotFrame A0 A → Inv A → locs 2 = e0 → locs 4 ≠ 0 →
      (∀ st', WhnfDispInv Inv A0 e0 st' → Q (.br 0) st') →
      (∀ st', WhnfPost Inv A0 e0 .ret st' → Q .ret st') →
      PWPn envM n loopRest ⟨locs, g, m, []⟩ Q) :
    WhnfEvalAuxOps envM env Inv where
  hWhnfCache      := hWhnfCache
  hScratchMod     := hScratchMod
  r2CtxFor_pwp    := r2CtxFor_pwp_discharged H
  spaPush_pwp     := spaPush_pwp_discharged H hScratchMod (fun A hI => (hSpABounds A hI).1) hSetErr
  rebuildApp_pwp  := rebuildApp_pwp_discharged H hScratchMod hMkApp
  cacheStore_pwp  := cacheStore_pwp
  inst1_pwp       := inst1_pwp
  lctxVal_sound   := lctxVal_sound
  hBetaBlock      := hBetaBlock_discharged B h128 hScratchMod hStatMod inst1_pwp hInstRevClosed hWsBMod hSpBLo (fun A hI => (hSpABounds A hI).2)
  hProjConstBlock := hProjConstBlock
  hLoopRest       := hLoopRest

/-- Wave 29 Track A2 upgraded constructor: discharges **5/11** `WhnfEvalAuxOps` fields from real
    bytecode — adding `cacheStore_pwp_discharged` (`$r2_whnf_cache_store`, `spec_171`) on top of
    `r2CtxFor_pwp`, `spaPush_pwp`, `rebuildApp_pwp`, and `hBetaBlock`! -/
theorem WhnfEvalAuxOps.ofDischargeV2 {envM : ModuleEnv} {env : VEnv} {Inv : KnotInv env}
    (B : WhnfEvalBytecodeEnv envM)
    (H : WhnfAuxHelperEnv envM)
    (HC : WhnfCacheStoreEnv envM)
    (h128 : envM FuncId.r2_expr_lbr = some spec_128)
    (hWhnfCache : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → WhnfCacheValid A)
    (hScratchMod : ∀ {m m' : ByteMem} {g g' : Nat → UInt32} {lctx} (A : ArenaValid m g env lctx), Inv A →
      m'.sizeBytes = m.sizeBytes →
      (∀ x : UInt32, ¬ WhnfScratchRegion x.toNat → m'.read8 x = m.read8 x) →
      (∀ i : Nat, i ≠ 9 → i ≠ 10 → i ≠ 33 → i ≠ 34 → g' i = g i) →
      g' 10 = g 10 →
      (∀ x : UInt32, 0x3B000000 ≤ x.toNat → x.toNat < (g 10).toNat → m'.read8 x = m.read8 x) →
      ∃ A' : ArenaValid m' g' env lctx, KnotFrame A A' ∧ Inv A' ∧ A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr)
    (hCacheStoreMod : ∀ {m m' : ByteMem} {g : Nat → UInt32} {lctx} (A : ArenaValid m g env lctx), Inv A →
      m'.sizeBytes = m.sizeBytes →
      (∀ x : UInt32, ¬ WhnfCacheStoreRegion x.toNat → m'.read8 x = m.read8 x) →
      ∃ A' : ArenaValid m' g env lctx, KnotFrame A A' ∧ Inv A')
    (hSpABounds : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → 0x3A000000 ≤ (g 9).toNat ∧ (g 9).toNat ≤ 0x3B000000)
    (hSpBLo : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → 0x3B000000 ≤ (g 10).toNat)
    (hSetErr : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A → ∀ (c a1 a2 : UInt32) {locs rest is Q},
      (∀ m' (A' : ArenaValid m' g env lctx), KnotFrame A A' → Inv A' → PWP envM is ⟨locs, g, m', rest⟩ Q) →
      PWP envM (.call FuncId.set_error :: is) ⟨locs, g, m, a2 :: a1 :: c :: rest⟩ Q)
    (hMkApp : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A →
      ∀ (fn arg baseSp : UInt32) (restArgs : List VExpr),
        A.exprValid fn → A.exprValid arg → SpaArgsLayout A baseSp (g 9) restArgs →
        ∀ {locs rest is Q},
          (∀ m' g' (A' : ArenaValid m' g' env lctx) r, KnotFrame A A' → Inv A' →
            SpaArgsLayout A' baseSp (g' 9) restArgs → A'.exprValid r →
            A'.denoteExpr r = .app (A.denoteExpr fn) (A.denoteExpr arg) →
            PWP envM is ⟨locs, g', m', r :: rest⟩ Q) →
          PWP envM (.call FuncId.expr_mk_app :: is) ⟨locs, g, m, arg :: fn :: rest⟩ Q)
    (hStatMod : ∀ {m m' : ByteMem} {g : Nat → UInt32} {lctx} (A : ArenaValid m g env lctx) (A' : ArenaValid m' g env lctx)
      {spRec spEnd : UInt32} {args : List VExpr},
      SpaArgsLayout A spRec spEnd args → A'.exprValid = A.exprValid → A'.denoteExpr = A.denoteExpr →
      (∀ x : UInt32, 0x2C ≤ x.toNat → m'.read8 x = m.read8 x) → SpaArgsLayout A' spRec spEnd args)
    (hInstRevClosed : ∀ (n : Nat) {m g lctx} (A : ArenaValid m g env lctx), Inv A →
      ∀ (bd spB0 cnt spRec : UInt32) (pushed remArgs : List VExpr),
        A.exprValid bd → SpaArgsLayout A spRec (g 9) remArgs → cnt.toNat = pushed.length →
        (∀ x ∈ pushed, x.looseBVarRange = 0) →
        ∀ {locs rest is Q},
          (∀ m' g' (A' : ArenaValid m' g' env lctx) r, KnotFrame A A' → Inv A' →
            g' 10 = g 10 → SpaArgsLayout A' spRec (g' 9) remArgs →
            A'.exprValid r ∧ A'.denoteExpr r = VExpr.instantiateRevClosed pushed 0 (A.denoteExpr bd) →
            PWPn envM n is ⟨locs, g', m', r :: rest⟩ Q) →
          PWPn envM n (.call FuncId.r2_inst_rev_closed :: is) ⟨locs, g, m, (0 : UInt32) :: cnt :: spB0 :: bd :: rest⟩ Q)
    (hWsBMod : ∀ {m m' : ByteMem} {g g' : Nat → UInt32} {lctx} (A : ArenaValid m g env lctx), Inv A →
      m'.sizeBytes = m.sizeBytes →
      (∀ x : UInt32, ¬ WhnfScratchRegion x.toNat → m'.read8 x = m.read8 x) →
      (∀ i : Nat, i ≠ 9 → i ≠ 10 → g' i = g i) →
      (∀ x : UInt32, 0x3B000000 ≤ x.toNat → x.toNat < (g 10).toNat → m'.read8 x = m.read8 x) →
      ∃ A' : ArenaValid m' g' env lctx, Proofs.InferAppBinder.ArenaMono A A' ∧ Inv A' ∧ A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr ∧
        m'.sizeBytes = m.sizeBytes ∧ g' 5 = g 5 ∧ g' 6 = g 6 ∧ g' 40 = g 40 ∧ g' 41 = g 41 ∧
        memAgreeOn m m' 0x3C 0x05000000 ∧ memAgreeOn m m' 0x32800000 0x35000000 ∧ (AuxDisjExpr A → AuxDisjExpr A'))
    (inst1_pwp : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A →
      ∀ (bd val spRec : UInt32) (args : List VExpr), A.exprValid bd → A.exprValid val → SpaArgsLayout A spRec (g 9) args →
      ∃ spec body, envM FuncId.expr_instantiate1 = some spec ∧ Decode.decodeBody spec.rawBytes = some body ∧
        spec.numParams = 2 ∧ spec.numResults = 1 ∧
        PWP envM body.instrs ⟨initLocals [bd, val], g, m, []⟩
          (fun cc st1 => (cc = .normal ∨ cc = .ret) → ∀ r, takeResults 1 st1.stack = some [r] →
            ∃ A1 : ArenaValid st1.mem st1.globals env lctx, KnotFrame A A1 ∧ Inv A1 ∧
              SpaArgsLayout A1 spRec (st1.globals 9) args ∧
              A1.exprValid r ∧ A1.denoteExpr r = (A.denoteExpr bd).instantiate1 (A.denoteExpr val)))
    (lctxVal_sound : ∀ {m g lctx} (A : ArenaValid m g env lctx), Inv A →
      ∀ (id : UInt32), 1 ≤ id.toNat → id ≤ g 6 →
        let v := m.read32 (lctxAddr id + 4)
        v ≠ 0 → A.exprValid v ∧ Spec.IsDefEq env lctx (.fvar id) (A.denoteExpr v))
    (hProjConstBlock : ∀ (n : Nat) (projBody constBody : List Instr)
      {m0 m g0 g lctx} (A0 : ArenaValid m0 g0 env lctx) (A : ArenaValid m g env lctx)
      (e0 : UInt32) (locs : Nat → UInt32) (Q : CtrlPred),
      WhnfMainState Inv A0 A e0 locs →
      (∀ st' (A' : ArenaValid st'.mem st'.globals env lctx), WhnfMainState Inv A0 A' e0 st'.locals → st'.stack = [] →
        Q .normal st' ∧ Q (.br 0) st' ∧ Q (.br 1) st') →
      (∀ st', WhnfDispInv Inv A0 e0 st' → Q (.br 4) st') →
      PWPn envM n [.localGet 11, .i32Const 10, .i32Eq, .ifElse .empty projBody [],
        .localGet 11, .i32Const 3, .i32Eq, .ifElse .empty constBody [], .br 1] ⟨locs, g, m, []⟩ Q)
    (hLoopRest : ∀ (n : Nat) (loopRest : List Instr)
      {m0 m g0 g lctx} (A0 : ArenaValid m0 g0 env lctx) (A : ArenaValid m g env lctx)
      (e0 : UInt32) (locs : Nat → UInt32) (Q : CtrlPred),
      KnotFrame A0 A → Inv A → locs 2 = e0 → locs 4 ≠ 0 →
      (∀ st', WhnfDispInv Inv A0 e0 st' → Q (.br 0) st') →
      (∀ st', WhnfPost Inv A0 e0 .ret st' → Q .ret st') →
      PWPn envM n loopRest ⟨locs, g, m, []⟩ Q) :
    WhnfEvalAuxOps envM env Inv :=
  WhnfEvalAuxOps.ofDischarge B H h128 hWhnfCache hScratchMod hSpABounds hSpBLo hSetErr hMkApp
    hStatMod hInstRevClosed hWsBMod (cacheStore_pwp_discharged HC hCacheStoreMod)
    inst1_pwp lctxVal_sound hProjConstBlock hLoopRest

end Proofs.VerifyProfile
