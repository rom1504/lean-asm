import Proofs.VerticalF3Split.SubEnv
import Proofs.VerticalF3Split.CoreContracts
import Proofs.InferAppBinder.BinderOps

/-!
  `Proofs.VerticalF3Split.MonoContracts` — Wave 25 Monotone-Arena (`ArenaMono`)
  Operational Contracts for Core DTT Sub-Engines on Real `allKernelEnv`.

  Replaces the Wave 21-24 no-allocation invariant (`st'.globals = g ∧ A'.exprValid = A.exprValid`)
  with monotone arena growth (`Proofs.InferAppBinder.ArenaMono A A'`) and realistic
  declaration/environment framing (`DeclMonoInv`, `MonoFrame`), allowing level and
  expression arenas (`g 2`, `g 3`, `[0x05000000, 0x32800000)`, caches, Work Stack B,
  expr HT) to grow monotonically during type inference, WHNF, and definitional equality.
-/

namespace Proofs.VerticalF3

open Wasm Wasm.Hoare Kernel Spec Generated.Vertical Generated.All
open Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf Proofs.VerticalMid
open VerticalSoundness Proofs.VerticalF2 VerticalSoundnessF2
open Proofs.InferAppBinder (ArenaMono)

-- =============================================================================
-- 1. Monotone Arena Frame & Declaration-Phase Invariant
-- =============================================================================

/-- Every valid `.const` expression in `A` stores its level-parameter array below `0x32800000`
    (disjoint from the declaration table `[0x32800000, 0x34800000)`). -/
def AuxDisjExpr {m : ByteMem} {g : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx) : Prop :=
  ∀ e : UInt32, A.exprValid e → ∀ n ls, A.denoteExpr e = .const n ls →
    (m.read32 (exprAddr e + 12)).toNat = 0 ∨
    (m.read32 (exprAddr e + 8)).toNat + (m.read32 (exprAddr e + 12)).toNat * 4 ≤ 0x32800000

/-- Declaration-phase state invariant anchored at `(m0, g0)`:
    preserved across arbitrary monotone arena-allocating typing, WHNF, and defeq calls
    inside `$chk_add_decl` while allowing `g 2` (levels), `g 3` (exprs), HT masks
    (`g 18`, `g 19`), caches, and Work Stack B to evolve freely. -/
def DeclMonoInv (m0 : ByteMem) (g0 : Nat → UInt32)
    {m : ByteMem} {g : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx) : Prop :=
  g 5 = g0 5 ∧
  g 40 = g0 40 ∧
  memAgreeOn m0 m 0x2C 0x38 ∧
  memAgreeOn m0 m 0x3C 0x05000000 ∧
  memAgreeOn m0 m 0x32800000 0x35000000 ∧
  AuxDisjExpr A

theorem DeclMonoInv.init {m0 : ByteMem} {g0 : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A0 : ArenaValid m0 g0 env lctx) (hAux : AuxDisjExpr A0) :
    DeclMonoInv m0 g0 A0 :=
  ⟨rfl, rfl, memAgreeOn_refl m0 _ _, memAgreeOn_refl m0 _ _, memAgreeOn_refl m0 _ _, hAux⟩

/-- `DeclMonoInv` is preserved across any non-allocating step that preserves `g`,
    `[0x2C, 0x35000000)`, and `exprValid`/`denoteExpr`. -/
theorem DeclMonoInv.of_coreFrame {m0 m1 m2 : ByteMem} {g0 g : Nat → UInt32}
    {env : VEnv} {lctx : VLctx}
    {A1 : ArenaValid m1 g env lctx} {A2 : ArenaValid m2 g env lctx}
    (hInv1 : DeclMonoInv m0 g0 A1)
    (hmag : memAgreeOn m1 m2 0x2C 0x35000000)
    (heV : A2.exprValid = A1.exprValid) (heD : A2.denoteExpr = A1.denoteExpr) :
    DeclMonoInv m0 g0 A2 := by
  refine ⟨hInv1.1, hInv1.2.1,
    memAgreeOn_trans hInv1.2.2.1 (fun a h1 h2 => hmag a h1 (by omega)),
    memAgreeOn_trans hInv1.2.2.2.1 (fun a h1 h2 => hmag a (by omega) (by omega)),
    memAgreeOn_trans hInv1.2.2.2.2.1 (fun a h1 h2 => hmag a (by omega) h2),
    fun e he n ls hde => ?_⟩
  rw [heV] at he; rw [heD] at hde
  have hlt := A1.expr_valid_lt e he
  have hea := exprAddr_toNat e hlt
  have h8n : (8 : UInt32).toNat = 8 := rfl
  have h12n : (12 : UInt32).toNat = 12 := rfl
  have h8 : (exprAddr e + 8).toNat = (exprAddr e).toNat + 8 := by
    rw [UInt32.toNat_add, hea, h8n]; unfold exprMaxEntries at hlt; exact Nat.mod_eq_of_lt (by omega)
  have h12 : (exprAddr e + 12).toNat = (exprAddr e).toNat + 12 := by
    rw [UInt32.toNat_add, hea, h12n]; unfold exprMaxEntries at hlt; exact Nat.mod_eq_of_lt (by omega)
  have hr8 : m2.read32 (exprAddr e + 8) = m1.read32 (exprAddr e + 8) :=
    (read32_eq_of_memAgreeOn hmag (c := exprAddr e + 8) (by omega)
      (by unfold exprMaxEntries at hlt; omega) (by unfold exprMaxEntries at hlt; omega)).symm
  have hr12 : m2.read32 (exprAddr e + 12) = m1.read32 (exprAddr e + 12) :=
    (read32_eq_of_memAgreeOn hmag (c := exprAddr e + 12) (by omega)
      (by unfold exprMaxEntries at hlt; omega) (by unfold exprMaxEntries at hlt; omega)).symm
  rw [hr8, hr12]
  exact hInv1.2.2.2.2.2 e he n ls hde

/-- Relational monotone frame between two `ArenaValid` states (independent of anchor). -/
def MonoFrame {m1 m2 : ByteMem} {g1 g2 : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A1 : ArenaValid m1 g1 env lctx) (A2 : ArenaValid m2 g2 env lctx) : Prop :=
  ArenaMono A1 A2 ∧
  g2 5 = g1 5 ∧ g2 6 = g1 6 ∧ g2 10 = g1 10 ∧ g2 40 = g1 40 ∧ g2 41 = g1 41 ∧
  memAgreeOn m1 m2 0x2C 0x38 ∧
  memAgreeOn m1 m2 0x3C 0x05000000 ∧
  memAgreeOn m1 m2 0x32800000 0x35000000 ∧
  (AuxDisjExpr A1 → AuxDisjExpr A2)

theorem MonoFrame.refl {m g env lctx} (A : ArenaValid m g env lctx) : MonoFrame A A :=
  ⟨ArenaMono.refl A, rfl, rfl, rfl, rfl, rfl,
   memAgreeOn_refl m _ _, memAgreeOn_refl m _ _, memAgreeOn_refl m _ _, id⟩

theorem MonoFrame.trans {m1 m2 m3 g1 g2 g3 env lctx}
    {A1 : ArenaValid m1 g1 env lctx} {A2 : ArenaValid m2 g2 env lctx}
    {A3 : ArenaValid m3 g3 env lctx}
    (h12 : MonoFrame A1 A2) (h23 : MonoFrame A2 A3) : MonoFrame A1 A3 :=
  ⟨ArenaMono.trans h12.1 h23.1,
   h23.2.1.trans h12.2.1, h23.2.2.1.trans h12.2.2.1,
   h23.2.2.2.1.trans h12.2.2.2.1, h23.2.2.2.2.1.trans h12.2.2.2.2.1,
   h23.2.2.2.2.2.1.trans h12.2.2.2.2.2.1,
   memAgreeOn_trans h12.2.2.2.2.2.2.1 h23.2.2.2.2.2.2.1,
   memAgreeOn_trans h12.2.2.2.2.2.2.2.1 h23.2.2.2.2.2.2.2.1,
   memAgreeOn_trans h12.2.2.2.2.2.2.2.2.1 h23.2.2.2.2.2.2.2.2.1,
   fun h => h23.2.2.2.2.2.2.2.2.2 (h12.2.2.2.2.2.2.2.2.2 h)⟩

theorem DeclMonoInv.of_monoFrame {m0 m1 m2 : ByteMem} {g0 g1 g2 : Nat → UInt32}
    {env : VEnv} {lctx : VLctx}
    {A1 : ArenaValid m1 g1 env lctx} {A2 : ArenaValid m2 g2 env lctx}
    (hInv1 : DeclMonoInv m0 g0 A1) (hF : MonoFrame A1 A2) :
    DeclMonoInv m0 g0 A2 :=
  ⟨hF.2.1.trans hInv1.1,
   hF.2.2.2.2.1.trans hInv1.2.1,
   memAgreeOn_trans hInv1.2.2.1 hF.2.2.2.2.2.2.1,
   memAgreeOn_trans hInv1.2.2.2.1 hF.2.2.2.2.2.2.2.1,
   memAgreeOn_trans hInv1.2.2.2.2.1 hF.2.2.2.2.2.2.2.2.1,
   hF.2.2.2.2.2.2.2.2.2 hInv1.2.2.2.2.2⟩

-- =============================================================================
-- 2. Expression Side Conditions for Allocating Real-Bytecode Type Inference
-- =============================================================================

/-- Top-level expression well-formedness side conditions required by the real
    allocating Wasm32 bytecode proofs (`chk_infer_app_pwp`, `chk_infer_binder_pwp`,
    `chk_infer_let_pwp`). All hold trivially for every closed Core DTT declaration
    in `lctx = []` with `g 6 = 0`, `g 10 = 0x3B000000`, `g 41 = 0`. -/
def InferReady (g : Nat → UInt32) (e : VExpr) : Prop :=
  e.looseBVarRange = 0 ∧
  sizeOf e < 2 ^ 28 ∧
  0x3B000000 ≤ (g 10).toNat ∧ (g 10).toNat ≤ 0x3BFFFFF0 ∧
  (g 6).toNat + sizeOf e < 2 ^ 32 ∧
  g 41 = 0 ∧
  (∀ id : VName, (g 6).toNat < id.toNat → e.occursFVar id = false)

theorem InferReady.of_globals_eq {g1 g2 : Nat → UInt32} {e : VExpr}
    (hg6 : g2 6 = g1 6) (hg10 : g2 10 = g1 10) (hg41 : g2 41 = g1 41)
    (h : InferReady g1 e) : InferReady g2 e := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7⟩
  exact ⟨h1, h2, by rw [hg10]; exact h3, by rw [hg10]; exact h4,
         by rw [hg6]; exact h5, by rw [hg41]; exact h6,
         fun id hid => h7 id (by rw [← hg6]; exact hid)⟩

-- =============================================================================
-- 3. Monotone Operational Contracts (`F3MonoContractsFor` & `F3MonoContracts`)
-- =============================================================================

/-- Monotone `$whnf_eval` (183) contract parameterized by `Inv`
    (general WHNF — removes the `WhnfFastPath` restriction!). -/
def WhnfEvalMonoContractFor (envM : ModuleEnv) (env : VEnv)
    (Inv : ∀ {m g}, ArenaValid m g env [] → Prop) : Prop :=
  (∀ spec, envM 183 = some spec → spec.numParams = 2 ∧ spec.numResults = 1) ∧
  (∀ (f : Nat) (m : ByteMem) (g : Nat → UInt32)
    (A : ArenaValid m g env []) (e w : UInt32) (spec : FuncSpec) (body : FuncBody)
    (cc : Control) (st' : ByteState),
    envM 183 = some spec →
    Decode.decodeBody spec.rawBytes = some body →
    Inv A →
    A.exprValid e →
    byteEvalInstrs envM f body.instrs
      { locals := initLocals [e, 1], globals := g, mem := m, stack := [] } = .ok cc st' →
    takeResults spec.numResults st'.stack = some [w] →
    w ≠ 0 →
    st'.globals 6 = g 6 ∧ st'.globals 10 = g 10 ∧ st'.globals 41 = g 41 ∧
    ∃ A' : ArenaValid st'.mem st'.globals env [],
      ArenaMono A A' ∧ Inv A' ∧ A'.exprValid w ∧
      Spec.IsDefEq env [] (A.denoteExpr e) (A'.denoteExpr w))

/-- Monotone `$r2_is_def_eq_cached` (205) contract parameterized by `Inv`. -/
def DefEqCachedMonoContractFor (envM : ModuleEnv) (env : VEnv)
    (Inv : ∀ {m g}, ArenaValid m g env [] → Prop) : Prop :=
  (∀ spec, envM 205 = some spec → spec.numParams = 3 ∧ spec.numResults = 1) ∧
  (∀ (f : Nat) (m : ByteMem) (g : Nat → UInt32)
    (A : ArenaValid m g env []) (e1 e2 isType r : UInt32) (spec : FuncSpec) (body : FuncBody)
    (cc : Control) (st' : ByteState),
    envM 205 = some spec →
    Decode.decodeBody spec.rawBytes = some body →
    Inv A →
    A.exprValid e1 → A.exprValid e2 →
    byteEvalInstrs envM f body.instrs
      { locals := initLocals [e1, e2, isType], globals := g, mem := m, stack := [] } = .ok cc st' →
    takeResults spec.numResults st'.stack = some [r] →
    r ≠ 0 →
    st'.globals 6 = g 6 ∧ st'.globals 10 = g 10 ∧ st'.globals 41 = g 41 ∧
    (∃ A' : ArenaValid st'.mem st'.globals env [],
      ArenaMono A A' ∧ Inv A') ∧
    Spec.IsDefEq env [] (A.denoteExpr e1) (A.denoteExpr e2))

/-- Monotone `$chk_infer_app` (234) contract parameterized by `Inv`
    (matches `Proofs.InferAppBinder.chk_infer_app_pwp` directly!). -/
def InferAppMonoContractFor (envM : ModuleEnv) (env : VEnv)
    (Inv : ∀ {m g}, ArenaValid m g env [] → Prop) : Prop :=
  (∀ spec, envM 234 = some spec → spec.numParams = 1 ∧ spec.numResults = 1) ∧
  (∀ (f : Nat) (m : ByteMem) (g : Nat → UInt32)
    (A : ArenaValid m g env []) (e ty : UInt32) (spec : FuncSpec) (body : FuncBody)
    (cc : Control) (st' : ByteState),
    envM 234 = some spec →
    Decode.decodeBody spec.rawBytes = some body →
    Inv A →
    A.exprValid e → (A.denoteExpr e).tag = 4 →
    InferReady g (A.denoteExpr e) →
    (cc = .normal ∨ cc = .ret) →
    byteEvalInstrs envM f body.instrs
      { locals := initLocals [e], globals := g, mem := m, stack := [] } = .ok cc st' →
    takeResults spec.numResults st'.stack = some [ty] →
    ty ≠ 0 →
    st'.globals 6 = g 6 ∧ st'.globals 10 = g 10 ∧ st'.globals 41 = g 41 ∧
    ∃ A' : ArenaValid st'.mem st'.globals env [],
      ArenaMono A A' ∧ Inv A' ∧ A'.exprValid ty ∧
      Spec.HasType env [] (A.denoteExpr e) (A'.denoteExpr ty))

/-- Monotone `$chk_infer_binder` (240) contract parameterized by `Inv`
    (matches `Proofs.InferAppBinder.chk_infer_binder_pwp` directly!). -/
def InferBinderMonoContractFor (envM : ModuleEnv) (env : VEnv)
    (Inv : ∀ {m g}, ArenaValid m g env [] → Prop) : Prop :=
  (∀ spec, envM 240 = some spec → spec.numParams = 2 ∧ spec.numResults = 1) ∧
  (∀ (f : Nat) (m : ByteMem) (g : Nat → UInt32)
    (A : ArenaValid m g env []) (e isForall ty : UInt32) (spec : FuncSpec) (body : FuncBody)
    (cc : Control) (st' : ByteState),
    envM 240 = some spec →
    Decode.decodeBody spec.rawBytes = some body →
    Inv A →
    A.exprValid e →
    ((isForall = 0 ∧ (A.denoteExpr e).tag = 5) ∨ (isForall = 1 ∧ (A.denoteExpr e).tag = 6)) →
    InferReady g (A.denoteExpr e) →
    (cc = .normal ∨ cc = .ret) →
    byteEvalInstrs envM f body.instrs
      { locals := initLocals [e, isForall], globals := g, mem := m, stack := [] } = .ok cc st' →
    takeResults spec.numResults st'.stack = some [ty] →
    ty ≠ 0 →
    st'.globals 6 = g 6 ∧ st'.globals 10 = g 10 ∧ st'.globals 41 = g 41 ∧
    ∃ A' : ArenaValid st'.mem st'.globals env [],
      ArenaMono A A' ∧ Inv A' ∧ A'.exprValid ty ∧
      Spec.HasType env [] (A.denoteExpr e) (A'.denoteExpr ty))

/-- Monotone `$chk_infer_let` (243) contract parameterized by `Inv`
    (matches `Proofs.CoreDttSound.chk_infer_let_pwp` directly!). -/
def InferLetMonoContractFor (envM : ModuleEnv) (env : VEnv)
    (Inv : ∀ {m g}, ArenaValid m g env [] → Prop) : Prop :=
  (∀ spec, envM 243 = some spec → spec.numParams = 1 ∧ spec.numResults = 1) ∧
  (∀ (f : Nat) (m : ByteMem) (g : Nat → UInt32)
    (A : ArenaValid m g env []) (e ty : UInt32) (spec : FuncSpec) (body : FuncBody)
    (cc : Control) (st' : ByteState),
    envM 243 = some spec →
    Decode.decodeBody spec.rawBytes = some body →
    Inv A →
    A.exprValid e → (A.denoteExpr e).tag = 7 →
    InferReady g (A.denoteExpr e) →
    (cc = .normal ∨ cc = .ret) →
    byteEvalInstrs envM f body.instrs
      { locals := initLocals [e], globals := g, mem := m, stack := [] } = .ok cc st' →
    takeResults spec.numResults st'.stack = some [ty] →
    ty ≠ 0 →
    st'.globals 6 = g 6 ∧ st'.globals 10 = g 10 ∧ st'.globals 41 = g 41 ∧
    ∃ A' : ArenaValid st'.mem st'.globals env [],
      ArenaMono A A' ∧ Inv A' ∧ A'.exprValid ty ∧
      Spec.HasType env [] (A.denoteExpr e) (A'.denoteExpr ty))

/-- Bundled monotone operational contracts for F3 sub-engines with state invariant `Inv`. -/
structure F3MonoContractsFor (envM : ModuleEnv) (env : VEnv)
    (Inv : ∀ {m g}, ArenaValid m g env [] → Prop) : Prop where
  whnfEval    : WhnfEvalMonoContractFor envM env Inv
  declAlloc   : DeclAllocContract envM
  defEqCached : DefEqCachedMonoContractFor envM env Inv
  inferApp    : InferAppMonoContractFor envM env Inv
  inferBinder : InferBinderMonoContractFor envM env Inv
  inferLet    : InferLetMonoContractFor envM env Inv

/-- Universal (anchor-independent) monotone F3 contracts. -/
def F3MonoContracts (envM : ModuleEnv) : Prop :=
  ∀ (env : VEnv) (m0 : ByteMem) (g0 : Nat → UInt32),
    F3MonoContractsFor envM env (DeclMonoInv m0 g0)

-- =============================================================================
-- 4. Lifting Zero-Allocation Contracts to Monotone Contracts
-- =============================================================================

/-- Every legacy zero-allocation `F3Contracts envM` (plus general WHNF) implies `F3MonoContracts envM`. -/
theorem f3MonoContracts_of_f3Contracts {envM : ModuleEnv} (hc : F3Contracts envM)
    (hwhnf : ∀ env m0 g0, WhnfEvalMonoContractFor envM env (DeclMonoInv m0 g0)) :
    F3MonoContracts envM := by
  intro env m0 g0
  refine {
    whnfEval := hwhnf env m0 g0
    declAlloc := hc.declAlloc
    defEqCached := ⟨hc.defEqCached.1, fun f m g A e1 e2 isType r spec body cc st'
        hsp hdec hInv he1 he2 hev htake hr => by
      obtain ⟨hg, hmag1, _, ⟨A', heV', heD', hlV', hlD'⟩, hdeq⟩ :=
        hc.defEqCached.2 f m g env [] A e1 e2 isType r spec body cc st'
          hsp hdec he1 he2 hev htake hr
      have hMono : ArenaMono A A' :=
        ⟨fun x hx => ⟨by rw [heV']; exact hx, by rw [heD']⟩,
         fun l hl => ⟨by rw [hlV']; exact hl, by rw [hlD']⟩⟩
      have hInv' : DeclMonoInv m0 g0 A' := by
        cases hg; exact DeclMonoInv.of_coreFrame hInv hmag1 heV' heD'
      exact ⟨by rw [hg], by rw [hg], by rw [hg], ⟨A', hMono, hInv'⟩, hdeq⟩⟩
    inferApp := ⟨hc.inferApp.1, fun f m g A e ty spec body cc st'
        hsp hdec hInv heV htag _ _ hev htake hty => by
      obtain ⟨hg, hmag1, _, _, ⟨A', heV', heD', hlV', hlD'⟩, htyV, htyp⟩ :=
        hc.inferApp.2 f m g env [] A e ty spec body cc st' hsp hdec heV htag hev htake hty
      have hMono : ArenaMono A A' :=
        ⟨fun x hx => ⟨by rw [heV']; exact hx, by rw [heD']⟩,
         fun l hl => ⟨by rw [hlV']; exact hl, by rw [hlD']⟩⟩
      have hInv' : DeclMonoInv m0 g0 A' := by
        cases hg; exact DeclMonoInv.of_coreFrame hInv hmag1 heV' heD'
      exact ⟨by rw [hg], by rw [hg], by rw [hg], A', hMono, hInv',
             by rw [heV']; exact htyV, by rw [heD']; exact htyp⟩⟩
    inferBinder := ⟨hc.inferBinder.1, fun f m g A e isF ty spec body cc st'
        hsp hdec hInv heV htag _ _ hev htake hty => by
      obtain ⟨hg, hmag1, _, _, ⟨A', heV', heD', hlV', hlD'⟩, htyV, htyp⟩ :=
        hc.inferBinder.2 f m g env [] A e isF ty spec body cc st' hsp hdec heV htag hev htake hty
      have hMono : ArenaMono A A' :=
        ⟨fun x hx => ⟨by rw [heV']; exact hx, by rw [heD']⟩,
         fun l hl => ⟨by rw [hlV']; exact hl, by rw [hlD']⟩⟩
      have hInv' : DeclMonoInv m0 g0 A' := by
        cases hg; exact DeclMonoInv.of_coreFrame hInv hmag1 heV' heD'
      exact ⟨by rw [hg], by rw [hg], by rw [hg], A', hMono, hInv',
             by rw [heV']; exact htyV, by rw [heD']; exact htyp⟩⟩
    inferLet := ⟨hc.inferLet.1, fun f m g A e ty spec body cc st'
        hsp hdec hInv heV htag _ _ hev htake hty => by
      obtain ⟨hg, hmag1, _, _, ⟨A', heV', heD', hlV', hlD'⟩, htyV, htyp⟩ :=
        hc.inferLet.2 f m g env [] A e ty spec body cc st' hsp hdec heV htag hev htake hty
      have hMono : ArenaMono A A' :=
        ⟨fun x hx => ⟨by rw [heV']; exact hx, by rw [heD']⟩,
         fun l hl => ⟨by rw [hlV']; exact hl, by rw [hlD']⟩⟩
      have hInv' : DeclMonoInv m0 g0 A' := by
        cases hg; exact DeclMonoInv.of_coreFrame hInv hmag1 heV' heD'
      exact ⟨by rw [hg], by rw [hg], by rw [hg], A', hMono, hInv',
             by rw [heV']; exact htyV, by rw [heD']; exact htyp⟩⟩
  }

-- =============================================================================
-- 5. Monotone Core DTT Expression Fragment (`IsMonoF3Expr`)
-- =============================================================================

/-- Pure semantic Core DTT expression fragment for monotone `$infer_type` (244):
    covers `App` (4), `Lam` (5), `ForallE` (6), `LetE` (7), and `MData` (11)
    wrapping any `IsMonoF3Expr`. Because it depends only on `VExpr`, it is
    trivially preserved across any `ArenaMono A1 A2`! -/
def IsMonoF3Expr : VExpr → Prop
  | .app _ _ => True
  | .lam _ _ _ _ => True
  | .forallE _ _ _ _ => True
  | .letE _ _ _ _ => True
  | .mdata inner => IsMonoF3Expr inner
  | _ => False

end Proofs.VerticalF3
