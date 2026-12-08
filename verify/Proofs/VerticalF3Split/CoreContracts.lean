import Proofs.VerticalF3Split.CoreDecode
import Proofs.VerticalF2Split.Contracts

namespace Proofs.VerticalF3

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated.Vertical
open Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf Proofs.VerticalMid
open VerticalSoundness Proofs.VerticalF2 VerticalSoundnessF2

-- =============================================================================
-- 3. Typed Operational Contracts for F3 Sub-Engines (`F3Contracts`)
-- =============================================================================

/--
  Operational soundness contract for `$r2_is_def_eq_cached` (func 214, called by
  `$is_def_eq` 212 and `$is_def_eq_types` 213): whenever it returns a nonzero result `[r]`
  (`r ≠ 0`) on valid expressions `(e1, e2)` in `ArenaValid m g env lctx`, `ArenaValid` is
  preserved and `Spec.IsDefEq env lctx (A.denoteExpr e1) (A.denoteExpr e2)`.
-/
def DefEqCachedContract (envM : ModuleEnv) : Prop :=
  (∀ spec, envM 205 = some spec → spec.numParams = 3 ∧ spec.numResults = 1) ∧
  (∀ (f : Nat) (m : ByteMem) (g : Nat → UInt32) (env : VEnv) (lctx : VLctx)
    (A : ArenaValid m g env lctx) (e1 e2 isType r : UInt32) (spec : FuncSpec) (body : FuncBody)
    (cc : Control) (st' : ByteState),
    envM 205 = some spec →
    Decode.decodeBody spec.rawBytes = some body →
    A.exprValid e1 → A.exprValid e2 →
    byteEvalInstrs envM f body.instrs
      { locals := initLocals [e1, e2, isType], globals := g, mem := m, stack := [] } = .ok cc st' →
    takeResults spec.numResults st'.stack = some [r] →
    r ≠ 0 →
    st'.globals = g ∧
    memAgreeOn m st'.mem 0x2C 0x35000000 ∧
    memAgreeOn m st'.mem 0x35201800 0x35202000 ∧
    (∃ A' : ArenaValid st'.mem st'.globals env lctx,
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr ∧
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel) ∧
    Spec.IsDefEq env lctx (A.denoteExpr e1) (A.denoteExpr e2))

/--
  Operational soundness contract for `$chk_infer_app` (func 243, called by `$infer_type` 253
  on tag 4 `App`): whenever it returns `[ty]` (`ty ≠ 0`) on a valid `App` expression `e`,
  `ArenaValid` is preserved, `A.exprValid ty`, and `Spec.HasType env lctx (denoteExpr e) (denoteExpr ty)`.
-/
def InferAppContract (envM : ModuleEnv) : Prop :=
  (∀ spec, envM 234 = some spec → spec.numParams = 1 ∧ spec.numResults = 1) ∧
  (∀ (f : Nat) (m : ByteMem) (g : Nat → UInt32) (env : VEnv) (lctx : VLctx)
    (A : ArenaValid m g env lctx) (e ty : UInt32) (spec : FuncSpec) (body : FuncBody)
    (cc : Control) (st' : ByteState),
    envM 234 = some spec →
    Decode.decodeBody spec.rawBytes = some body →
    A.exprValid e → (A.denoteExpr e).tag = 4 →
    byteEvalInstrs envM f body.instrs
      { locals := initLocals [e], globals := g, mem := m, stack := [] } = .ok cc st' →
    takeResults spec.numResults st'.stack = some [ty] →
    ty ≠ 0 →
    st'.globals = g ∧
    memAgreeOn m st'.mem 0x2C 0x35000000 ∧
    memAgreeOn m st'.mem 0x35201800 0x35202000 ∧
    memAgreeOn m st'.mem 0x37400000 Kernel.memSizeBytes ∧
    (∃ A' : ArenaValid st'.mem st'.globals env lctx,
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr ∧
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel) ∧
    A.exprValid ty ∧
    Spec.HasType env lctx (A.denoteExpr e) (A.denoteExpr ty))

/--
  Operational soundness contract for `$chk_infer_binder` (func 249, called by
  `$chk_infer_lam` 250 with `isForall = 0` and `$chk_infer_forall` 251 with `isForall = 1`):
  whenever it returns `[ty]` (`ty ≠ 0`) on a valid `Lam`/`ForallE` expression `e`,
  `ArenaValid` is preserved, `A.exprValid ty`, and `Spec.HasType env lctx (denoteExpr e) (denoteExpr ty)`.
-/
def InferBinderContract (envM : ModuleEnv) : Prop :=
  (∀ spec, envM 240 = some spec → spec.numParams = 2 ∧ spec.numResults = 1) ∧
  (∀ (f : Nat) (m : ByteMem) (g : Nat → UInt32) (env : VEnv) (lctx : VLctx)
    (A : ArenaValid m g env lctx) (e isForall ty : UInt32) (spec : FuncSpec) (body : FuncBody)
    (cc : Control) (st' : ByteState),
    envM 240 = some spec →
    Decode.decodeBody spec.rawBytes = some body →
    A.exprValid e →
    ((isForall = 0 ∧ (A.denoteExpr e).tag = 5) ∨ (isForall = 1 ∧ (A.denoteExpr e).tag = 6)) →
    byteEvalInstrs envM f body.instrs
      { locals := initLocals [e, isForall], globals := g, mem := m, stack := [] } = .ok cc st' →
    takeResults spec.numResults st'.stack = some [ty] →
    ty ≠ 0 →
    st'.globals = g ∧
    memAgreeOn m st'.mem 0x2C 0x35000000 ∧
    memAgreeOn m st'.mem 0x35201800 0x35202000 ∧
    memAgreeOn m st'.mem 0x37400000 Kernel.memSizeBytes ∧
    (∃ A' : ArenaValid st'.mem st'.globals env lctx,
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr ∧
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel) ∧
    A.exprValid ty ∧
    Spec.HasType env lctx (A.denoteExpr e) (A.denoteExpr ty))

/--
  Operational soundness contract for `$chk_infer_let` (func 252, called by `$infer_type` 253
  on tag 7 `LetE`): whenever it returns `[ty]` (`ty ≠ 0`) on a valid `LetE` expression `e`,
  `ArenaValid` is preserved, `A.exprValid ty`, and `Spec.HasType env lctx (denoteExpr e) (denoteExpr ty)`.
-/
def InferLetContract (envM : ModuleEnv) : Prop :=
  (∀ spec, envM 243 = some spec → spec.numParams = 1 ∧ spec.numResults = 1) ∧
  (∀ (f : Nat) (m : ByteMem) (g : Nat → UInt32) (env : VEnv) (lctx : VLctx)
    (A : ArenaValid m g env lctx) (e ty : UInt32) (spec : FuncSpec) (body : FuncBody)
    (cc : Control) (st' : ByteState),
    envM 243 = some spec →
    Decode.decodeBody spec.rawBytes = some body →
    A.exprValid e → (A.denoteExpr e).tag = 7 →
    byteEvalInstrs envM f body.instrs
      { locals := initLocals [e], globals := g, mem := m, stack := [] } = .ok cc st' →
    takeResults spec.numResults st'.stack = some [ty] →
    ty ≠ 0 →
    st'.globals = g ∧
    memAgreeOn m st'.mem 0x2C 0x35000000 ∧
    memAgreeOn m st'.mem 0x35201800 0x35202000 ∧
    memAgreeOn m st'.mem 0x37400000 Kernel.memSizeBytes ∧
    (∃ A' : ArenaValid st'.mem st'.globals env lctx,
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr ∧
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel) ∧
    A.exprValid ty ∧
    Spec.HasType env lctx (A.denoteExpr e) (A.denoteExpr ty))

/-- Bundled compositional contracts for the F3 sub-engines. -/
structure F3Contracts (envM : ModuleEnv) : Prop where
  whnfEval    : WhnfEvalContract envM
  declAlloc   : DeclAllocContract envM
  defEqCached : DefEqCachedContract envM
  inferApp    : InferAppContract envM
  inferBinder : InferBinderContract envM
  inferLet    : InferLetContract envM

-- =============================================================================
-- 4. Fragment F3 Predicate: Full Core Dependent Type Theory (8 Expr Constructors)
-- =============================================================================

/--
  Vertical Slice Fragment F3 (`FragmentF3 A e`):
  Full Core Dependent Type Theory expressions supported by `$infer_type` (func 253):
  - F1 core: `FVar` (1), `Sort u` (2), `Const c ls` (3, mono & poly), `MData` (11)
  - F3 DTT widening: `App` (4), `Lam` (5), `ForallE` (6), `LetE` (7)!
-/
inductive FragmentF3 {m : ByteMem} {g : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx) : UInt32 → Prop
  | fvar {e : UInt32} {fid : VName} :
      A.exprValid e →
      A.denoteExpr e = .fvar fid →
      FragmentF3 A e
  | sort {e : UInt32} {u : VLevel} :
      A.exprValid e →
      A.denoteExpr e = .sort u →
      levelInternCached m g 1 (m.read32 (exprAddr e + 4)) 0 →
      (∀ r : UInt32,
        A.lvlValid r → A.denoteLevel r = .succ u →
        r.toNat < 256 ∧
        (m.read32 (sortL1Addr r) == 1 || m.read32 (sortL1Addr r) == (g 14 <<< 1)) = true) →
      FragmentF3 A e
  | const_mono {e : UInt32} {c : VName} :
      A.exprValid e →
      A.denoteExpr e = .const c [] →
      FragmentF3 A e
  | const_poly {e : UInt32} {c : VName} {ls : List VLevel} :
      A.exprValid e →
      A.denoteExpr e = .const c ls →
      (∀ d : VDecl, VEnv.find? env c = some d → d.type.hasLevelParam = false) →
      FragmentF3 A e
  | app {e : UInt32} {fn arg : VExpr} :
      A.exprValid e →
      A.denoteExpr e = .app fn arg →
      FragmentF3 A e
  | lam {e : UInt32} {n : VName} {dom body : VExpr} {bi : UInt32} :
      A.exprValid e →
      A.denoteExpr e = .lam n dom body bi →
      FragmentF3 A e
  | forallE {e : UInt32} {n : VName} {dom body : VExpr} {bi : UInt32} :
      A.exprValid e →
      A.denoteExpr e = .forallE n dom body bi →
      FragmentF3 A e
  | letE {e : UInt32} {n : VName} {ty val body : VExpr} :
      A.exprValid e →
      A.denoteExpr e = .letE n ty val body →
      FragmentF3 A e
  | mdata {e : UInt32} {inner : VExpr} :
      A.exprValid e →
      A.denoteExpr e = .mdata inner →
      FragmentF3 A (m.read32 (exprAddr e + 4)) →
      FragmentF3 A e

/-- Every `FragmentF1` expression is in `FragmentF3`. -/
theorem FragmentF3.ofF1 {m : ByteMem} {g : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    {A : ArenaValid m g env lctx} {e : UInt32} (h : FragmentF1 A e) :
    FragmentF3 A e := by
  induction h with
  | fvar hv hd => exact .fvar hv hd
  | sort hv hd hc hsl => exact .sort hv hd hc hsl
  | const_mono hv hd => exact .const_mono hv hd
  | const_poly hv hd hnlp => exact .const_poly hv hd hnlp
  | mdata hv hd _ ih => exact .mdata hv hd ih

private theorem levelProbeChain_eq_of_g18 {g1 g2 : Nat → UInt32} (hg18 : g2 18 = g1 18)
    (tag a b : UInt32) : ∀ j : Nat, levelProbeChain g2 tag a b j = levelProbeChain g1 tag a b j
  | 0 => by simp [levelProbeChain, levelHashSlot, hg18]
  | j + 1 => by simp [levelProbeChain, levelNextSlot, hg18, levelProbeChain_eq_of_g18 hg18 tag a b j]

private theorem levelInternCached_preserve {m1 m2 : ByteMem} {g1 g2 : Nat → UInt32}
    {env : VEnv} {lctx : VLctx} (A1 : ArenaValid m1 g1 env lctx)
    (hg18 : g2 18 = g1 18) (h1 : memAgreeOn m1 m2 0x2C 0x32800000)
    {tag a b : UInt32} (hc : levelInternCached m1 g1 tag a b) :
    levelInternCached m2 g2 tag a b := by
  unfold levelInternCached at hc ⊢
  obtain ⟨k, hneAll, hhit0, hhit4, hhit8⟩ := hc
  have hchain : ∀ j, levelProbeChain g2 tag a b j = levelProbeChain g1 tag a b j :=
    levelProbeChain_eq_of_g18 hg18 tag a b
  have hlhtEq : ∀ j, m2.read32 (lvlHtAddr (levelProbeChain g2 tag a b j)) =
      m1.read32 (lvlHtAddr (levelProbeChain g1 tag a b j)) := by
    intro j; rw [hchain j]
    have hslotLe := levelProbeChain_le g1 tag a b j
    have hmaskLe := A1.lvl_ht_mask_le
    have hla := lvlHtAddr_toNat (levelProbeChain g1 tag a b j) (by omega)
    exact (read32_eq_of_memAgreeOn h1 (by omega) (by omega) (by omega)).symm
  let r := m1.read32 (lvlHtAddr (levelProbeChain g1 tag a b k))
  have hslotK := levelProbeChain_le g1 tag a b k
  have hlv : A1.lvlValid r := A1.lvl_ht_sound _ hslotK (hneAll k (Nat.le_refl k))
  have hltL : r.toNat < Kernel.levelMaxEntries :=
    Nat.lt_of_lt_of_le (A1.lvl_valid_lt _ hlv) A1.lvl_cnt_bound
  have hbase := levelAddr_toNat r hltL
  unfold Kernel.levelMaxEntries at hltL
  have h4a : (levelAddr r + 4).toNat = (levelAddr r).toNat + 4 := by
    rw [UInt32.toNat_add]; have : (4 : UInt32).toNat = 4 := rfl; omega
  have h8a : (levelAddr r + 8).toNat = (levelAddr r).toNat + 8 := by
    rw [UInt32.toNat_add]; have : (8 : UInt32).toNat = 8 := rfl; omega
  refine ⟨k, fun j hj => by rw [hlhtEq j]; exact hneAll j hj, ?_, ?_, ?_⟩
  · rw [hlhtEq k]; change m2.read32 (levelAddr r) = tag
    rw [(read32_eq_of_memAgreeOn h1 (by omega) (by omega) (by omega)).symm]; exact hhit0
  · rw [hlhtEq k]; change m2.read32 (levelAddr r + 4) = a
    rw [(read32_eq_of_memAgreeOn h1 (by omega) (by omega) (by omega)).symm]; exact hhit4
  · rw [hlhtEq k]; change m2.read32 (levelAddr r + 8) = b
    rw [(read32_eq_of_memAgreeOn h1 (by omega) (by omega) (by omega)).symm]; exact hhit8

private theorem read32_expr_a_preserve {m1 m2 : ByteMem} {g1 : Nat → UInt32}
    {env : VEnv} {lctx : VLctx} (A1 : ArenaValid m1 g1 env lctx)
    (h1 : memAgreeOn m1 m2 0x2C 0x32800000) {e : UInt32} (hv : A1.exprValid e) :
    m2.read32 (exprAddr e + 4) = m1.read32 (exprAddr e + 4) := by
  have hlt := A1.expr_valid_lt e hv
  have h := exprAddr_toNat e hlt
  have hmax : exprMaxEntries = 20971519 := rfl
  have hea : (exprAddr e + 4).toNat = (exprAddr e).toNat + 4 := by
    rw [UInt32.toNat_add]; have : (4 : UInt32).toNat = 4 := rfl; omega
  exact (read32_eq_of_memAgreeOn h1 (by omega) (by omega) (by omega)).symm

/-- `FragmentF3` is preserved whenever core memory regions and denotations are preserved. -/
theorem FragmentF3.preserveCore {m1 m2 : ByteMem} {g : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    {A1 : ArenaValid m1 g env lctx} {A2 : ArenaValid m2 g env lctx}
    (heV : A2.exprValid = A1.exprValid)
    (heD : A2.denoteExpr = A1.denoteExpr)
    (hlV : A2.lvlValid = A1.lvlValid)
    (hlD : A2.denoteLevel = A1.denoteLevel)
    (h1 : memAgreeOn m1 m2 0x2C 0x35000000)
    (h2 : memAgreeOn m1 m2 0x35201800 0x35202000)
    {e : UInt32} (hf : FragmentF3 A1 e) :
    FragmentF3 A2 e := by
  have h1' : memAgreeOn m1 m2 0x2C 0x32800000 := fun a hlo hhi => h1 a hlo (by omega)
  induction hf with
  | fvar hv hd => exact .fvar (by rw [heV]; exact hv) (by rw [heD]; exact hd)
  | @sort e _ hv hd hcached hsortL1 =>
    refine .sort (by rw [heV]; exact hv) (by rw [heD]; exact hd) ?_ ?_
    · rw [read32_expr_a_preserve A1 h1' hv]
      exact levelInternCached_preserve A1 rfl h1' hcached
    · intro r hrV hrD
      rw [hlV] at hrV; rw [hlD] at hrD
      obtain ⟨hrLt, hrEq⟩ := hsortL1 r hrV hrD
      have hsa := sortL1Addr_toNat r hrLt
      have hsr : m2.read32 (sortL1Addr r) = m1.read32 (sortL1Addr r) :=
        (read32_eq_of_memAgreeOn h2 (by omega) (by omega) (by omega)).symm
      rw [hsr]; exact ⟨hrLt, hrEq⟩
  | const_mono hv hd => exact .const_mono (by rw [heV]; exact hv) (by rw [heD]; exact hd)
  | const_poly hv hd hnlp => exact .const_poly (by rw [heV]; exact hv) (by rw [heD]; exact hd) hnlp
  | app hv hd => exact .app (by rw [heV]; exact hv) (by rw [heD]; exact hd)
  | lam hv hd => exact .lam (by rw [heV]; exact hv) (by rw [heD]; exact hd)
  | forallE hv hd => exact .forallE (by rw [heV]; exact hv) (by rw [heD]; exact hd)
  | letE hv hd => exact .letE (by rw [heV]; exact hv) (by rw [heD]; exact hd)
  | @mdata e _ hv hd _ ih =>
    exact .mdata (by rw [heV]; exact hv) (by rw [heD]; exact hd)
      (by rw [read32_expr_a_preserve A1 h1' hv]; exact ih)

/-- `FragmentF3` is preserved when a fresh declaration `d` is prepended to `env`
    (assuming `g` only changes at `g 5`, which is disjoint from `g 14` and `g 18`). -/
theorem FragmentF3.weakenEnv {m1 m2 : ByteMem} {g1 g2 : Nat → UInt32}
    {env : VEnv} {d : VDecl} {lctx : VLctx}
    {A1 : ArenaValid m1 g1 env lctx} {A2 : ArenaValid m2 g2 (d :: env) lctx}
    (heV : A2.exprValid = A1.exprValid)
    (heD : A2.denoteExpr = A1.denoteExpr)
    (hlV : A2.lvlValid = A1.lvlValid)
    (hlD : A2.denoteLevel = A1.denoteLevel)
    (hg14 : g2 14 = g1 14) (hg18 : g2 18 = g1 18)
    (h1 : memAgreeOn m1 m2 0x2C 0x32800000)
    (h2 : memAgreeOn m1 m2 0x35201800 0x35202000)
    (hdNoLp : d.type.hasLevelParam = false)
    {e : UInt32} (hf : FragmentF3 A1 e) :
    FragmentF3 A2 e := by
  induction hf with
  | fvar hv hd => exact .fvar (by rw [heV]; exact hv) (by rw [heD]; exact hd)
  | @sort e _ hv hd hcached hsortL1 =>
    refine .sort (by rw [heV]; exact hv) (by rw [heD]; exact hd) ?_ ?_
    · rw [read32_expr_a_preserve A1 h1 hv]
      exact levelInternCached_preserve A1 hg18 h1 hcached
    · intro r hrV hrD
      rw [hlV] at hrV; rw [hlD] at hrD
      obtain ⟨hrLt, hrEq⟩ := hsortL1 r hrV hrD
      have hsa := sortL1Addr_toNat r hrLt
      have hsr : m2.read32 (sortL1Addr r) = m1.read32 (sortL1Addr r) :=
        (read32_eq_of_memAgreeOn h2 (by omega) (by omega) (by omega)).symm
      rw [hsr, hg14]; exact ⟨hrLt, hrEq⟩
  | const_mono hv hd => exact .const_mono (by rw [heV]; exact hv) (by rw [heD]; exact hd)
  | @const_poly e c ls hv hd hnlp =>
    refine .const_poly (by rw [heV]; exact hv) (by rw [heD]; exact hd) ?_
    intro d' hd'
    unfold VEnv.find? at hd'
    simp only [List.find?_cons] at hd'
    by_cases hdn : (d.name == c) = true
    · simp [hdn] at hd'; subst hd'; exact hdNoLp
    · simp [hdn] at hd'; exact hnlp d' hd'
  | app hv hd => exact .app (by rw [heV]; exact hv) (by rw [heD]; exact hd)
  | lam hv hd => exact .lam (by rw [heV]; exact hv) (by rw [heD]; exact hd)
  | forallE hv hd => exact .forallE (by rw [heV]; exact hv) (by rw [heD]; exact hd)
  | letE hv hd => exact .letE (by rw [heV]; exact hv) (by rw [heD]; exact hd)
  | @mdata e _ hv hd _ ih =>
    exact .mdata (by rw [heV]; exact hv) (by rw [heD]; exact hd)
      (by rw [read32_expr_a_preserve A1 h1 hv]; exact ih)


end Proofs.VerticalF3
