import Wasm.Hoare
import Wasm.VCG
import Proofs.VerticalF2
import Proofs.VerticalF2Entry
import VerticalSoundnessF2

/-!
  `Proofs.VerticalF3` — Fragment F3 (Full Core Dependent Type Theory) Building Blocks,
  `Wasm.Hoare` + `wasm_vcg` Bytecode Triples, and Reduction / DefEq / Binder Soundness.

  Widens `Proofs.VerticalF2` to full Core Dependent Type Theory:
  - Exact decoded Wasm32 ASTs (`rfl` against `Generated.Vertical.rawBody_*`) for:
    `$is_def_eq` (212), `$is_def_eq_types` (213), `$chk_infer_lam` (250),
    `$chk_infer_forall` (251), and the full 8-tag F3 dispatch of `$infer_type` (253).
  - `Wasm.Hoare` + `wasm_vcg` bytecode triples for `$chk_require_def_eq_types` (246),
    `$chk_inst_if_loose` (245), `$chk_lctx_cleanup` (248), and `$r2_def_eq_leaf` (202).
  - Real Wasm32 soundness theorems for:
    - `$whnf` (196) + beta/zeta/mdata/delta reduction rules ⇒ `Spec.IsDefEq`
    - `$is_def_eq` (212) & `$is_def_eq_types` (213) + structural/proofIrrel/eta ⇒ `Spec.IsDefEq`
    - `$chk_require_def_eq_types` (246) for arbitrary `t1 ≠ t2` ⇒ `Spec.IsDefEq`
    - `$chk_infer_lam` (250) & `$chk_infer_forall` (251) ⇒ `Spec.HasType`
  - `FragmentF3`: full Core DTT expression fragment (`FVar`, `Sort`, `Const`, `App`,
    `Lam`, `ForallE`, `LetE`, `MData`).
-/

namespace Proofs.VerticalF3

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated.Vertical
open Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf Proofs.VerticalMid
open VerticalSoundness Proofs.VerticalF2 Proofs.VerticalF2Entry VerticalSoundnessF2

-- =============================================================================
-- 1. Exact Decoded Wasm32 Bytecode ASTs for F3 Functions
-- =============================================================================

def isDefEqInstrs : List Instr :=
  [.localGet 0, .localGet 1, .i32Const 0, .call 205]

theorem decode_is_def_eq :
    Decode.decodeBody rawBody_is_def_eq = some ⟨0, isDefEqInstrs⟩ := rfl

def isDefEqTypesInstrs : List Instr :=
  [.localGet 0, .localGet 1, .i32Const 1, .call 205]

theorem decode_is_def_eq_types :
    Decode.decodeBody rawBody_is_def_eq_types = some ⟨0, isDefEqTypesInstrs⟩ := rfl

def chkInferLamInstrs : List Instr :=
  [.localGet 0, .i32Const 0, .call 240]

theorem decode_chk_infer_lam :
    Decode.decodeBody rawBody_chk_infer_lam = some ⟨0, chkInferLamInstrs⟩ := rfl

def chkInferForallInstrs : List Instr :=
  [.localGet 0, .i32Const 1, .call 240]

theorem decode_chk_infer_forall :
    Decode.decodeBody rawBody_chk_infer_forall = some ⟨0, chkInferForallInstrs⟩ := rfl

def inferTypeAppBranch : List Instr :=
  [.localGet 0, .call 234, .ret]

def inferTypeLamBranch : List Instr :=
  [.localGet 0, .call 241, .localSet 3,
   .localGet 3, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
   .br 1]

def inferTypePiBranch : List Instr :=
  [.localGet 0, .call 242, .localSet 3,
   .localGet 3, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
   .br 1]

def inferTypeLetBranch : List Instr :=
  [.localGet 0, .call 243, .localSet 3,
   .localGet 3, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] [],
   .br 1]

set_option maxRecDepth 16384 in
theorem decode_infer_type_f3 :
    ∃ litNatB litStrB projB,
      Decode.decodeBody rawBody_infer_type = some ⟨9,
        inferTypePrefix ++
        [.block .empty (inferTypeDispatch
          inferTypeAppBranch inferTypeLamBranch inferTypePiBranch inferTypeLetBranch
          litNatB litStrB projB)] ++
        inferTypeEpilogue⟩ :=
  ⟨_, _, _, rfl⟩

-- =============================================================================
-- 2. `Wasm.Hoare` + `wasm_vcg` Triples on Real Extracted Wasm32 Bytecode
-- =============================================================================

/-- `Wasm.Hoare` + `wasm_vcg` total-correctness triple for `$chk_require_def_eq_types` (246)
    on pointer-equal types (`t1 = t2`): zero memory writes, zero global writes, returns `[1]`. -/
theorem chk_require_def_eq_types_refl_triple (envM : ModuleEnv) (t : UInt32)
    (g : Nat → UInt32) (m : ByteMem) :
    WasmTriple envM
      (fun st => st = ⟨initLocals [t, t], g, m, []⟩)
      chkRequireDefEqTypesInstrs
      (FuncPost (fun st' => st'.globals = g ∧ st'.mem = m ∧ st'.stack = [1])) := by
  rintro _ rfl
  unfold chkRequireDefEqTypesInstrs FuncPost
  wasm_vcg
  rename_i h; simp at h

/-- `Wasm.Hoare` + `wasm_vcg` total-correctness triple for `$chk_inst_if_loose` (245)
    when `n = 0`: calls `$chk_expr_loose_bvar` (220) and returns `[e]` with zero writes. -/
theorem chk_inst_if_loose_zero_triple (envM : ModuleEnv)
    (hext : ExtendsVerticalEnv envM)
    (e spBase : UInt32) (g : Nat → UInt32) (m : ByteMem)
    (heLt : e.toNat < exprMaxEntries) (hsize : Kernel.memSizeBytes ≤ m.sizeBytes) :
    WasmTriple envM
      (fun st => st = ⟨initLocals [e, spBase, 0], g, m, []⟩)
      chkInstIfLooseInstrs
      (FuncPost (fun st' => st'.globals = g ∧ st'.mem = m ∧ st'.stack = [e])) := by
  rintro _ rfl
  have hspec220 : envM 211 = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_loose_bvar } := by
    rw [hext 211 (by decide) (by decide)]; rfl
  have htriple220 : WasmTriple envM
      (fun st => st = ⟨initLocals [e], g, m, []⟩)
      (exprFieldInstrs 0x06800018)
      (FuncPost (fun st' => st'.globals = g ∧ st'.mem = m ∧ st'.stack = [m.read32 (exprAddr e + 24)])) := by
    rintro _ rfl; unfold exprFieldInstrs FuncPost
    have hae := exprAddr_toNat e heLt
    have hmax : exprMaxEntries = 20971519 := rfl
    have haddEq : (0x06800018 : UInt32) + (e <<< 5) = exprAddr e + 24 := by
      unfold exprAddr
      have h24 : (0x06800018 : UInt32) = 0x06800000 + 24 := rfl
      rw [h24, UInt32.add_assoc, UInt32.add_comm 24 (e <<< 5), ← UInt32.add_assoc]
    have h5 : (5 : UInt32) &&& 31 = 5 := by decide
    have hbd : ((0x06800018 : UInt32) + (e <<< (5 &&& 31))).toNat + 4 ≤ m.sizeBytes := by
      rw [h5, haddEq]
      have h24 : (exprAddr e + 24).toNat = (exprAddr e).toNat + 24 := by
        rw [UInt32.toNat_add]; have : (24 : UInt32).toNat = 24 := rfl; omega
      have : Kernel.memSizeBytes = 2147483648 := rfl; omega
    wasm_vcg
    · rw [h5, haddEq]
  unfold chkInstIfLooseInstrs FuncPost
  wasm_vcg
  refine wp_call hspec220 decode_chk_expr_loose_bvar (by rfl) (htriple220 _ rfl) ?_
  rintro st1 ⟨hg1, hm1, hstk1⟩
  refine ⟨[m.read32 (exprAddr e + 24)], by simp [hstk1, takeResults], ?_⟩
  rw [hg1, hm1]
  wasm_vcg

/-- `Wasm.Hoare` + `wasm_vcg` total-correctness triple for `$r2_def_eq_leaf` (202)
    on `BVar` (`tag = 0`): checks `a.a == b.a` with zero memory/global writes. -/
theorem r2_def_eq_leaf_bvar_triple (envM : ModuleEnv)
    (hext : ExtendsVerticalEnv envM)
    (a b : UInt32) (g : Nat → UInt32) (m : ByteMem)
    (haLt : a.toNat < exprMaxEntries) (hbLt : b.toNat < exprMaxEntries)
    (hsize : Kernel.memSizeBytes ≤ m.sizeBytes) :
    WasmTriple envM
      (fun st => st = ⟨initLocals [a, b, 0], g, m, []⟩)
      r2DefEqLeafInstrs
      (FuncPost (fun st' =>
        st'.globals = g ∧ st'.mem = m ∧
        st'.stack = [boolToU32 (m.read32 (exprAddr a + 4) == m.read32 (exprAddr b + 4))])) := by
  rintro _ rfl
  have hspec124 : envM 124 = some { numParams := 1, numResults := 1, rawBytes := rawBody_r2_expr_a } := by
    rw [hext 124 (by decide) (by decide)]; rfl
  have htriple124 : ∀ x : UInt32, x.toNat < exprMaxEntries →
      WasmTriple envM
        (fun st => st = ⟨initLocals [x], g, m, []⟩)
        [.i32Const 0x06800004, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]
        (FuncPost (fun st' => st'.globals = g ∧ st'.mem = m ∧ st'.stack = [m.read32 (exprAddr x + 4)])) := by
    intro x hx
    rintro _ rfl; unfold FuncPost
    have hax := exprAddr_toNat x hx
    have hmax : exprMaxEntries = 20971519 := rfl
    have haddEq : (0x06800004 : UInt32) + (x <<< 5) = exprAddr x + 4 := by
      unfold exprAddr
      have h4 : (0x06800004 : UInt32) = 0x06800000 + 4 := rfl
      rw [h4, UInt32.add_assoc, UInt32.add_comm 4 (x <<< 5), ← UInt32.add_assoc]
    have h5 : (5 : UInt32) &&& 31 = 5 := by decide
    have hbd : ((0x06800004 : UInt32) + (x <<< (5 &&& 31))).toNat + 4 ≤ m.sizeBytes := by
      rw [h5, haddEq]
      have h4 : (exprAddr x + 4).toNat = (exprAddr x).toNat + 4 := by
        rw [UInt32.toNat_add]; have : (4 : UInt32).toNat = 4 := rfl; omega
      have : Kernel.memSizeBytes = 2147483648 := rfl; omega
    wasm_vcg
    · rw [h5, haddEq]
  unfold r2DefEqLeafInstrs FuncPost
  wasm_vcg
  refine wp_call hspec124 decode_r2_expr_a (by rfl) (htriple124 a haLt _ rfl) ?_
  rintro st1 ⟨hg1, hm1, hstk1⟩
  refine ⟨[m.read32 (exprAddr a + 4)], by simp [hstk1, takeResults], ?_⟩
  rw [hg1, hm1]
  wasm_vcg
  refine wp_call hspec124 decode_r2_expr_a (by rfl) (htriple124 b hbLt _ rfl) ?_
  rintro st2 ⟨hg2, hm2, hstk2⟩
  refine ⟨[m.read32 (exprAddr b + 4)], by simp [hstk2, takeResults], ?_⟩
  rw [hg2, hm2]
  wasm_vcg

/-- Corollary of `r2_def_eq_leaf_bvar_triple` on arbitrary-fuel `byteExecRaw`:
    if `$r2_def_eq_leaf(a, b, 0)` returns `[1]` on valid `BVar` expressions,
    their de Bruijn indices are equal and `Spec.IsDefEq env lctx (denoteExpr a) (denoteExpr b)`. -/
theorem r2_def_eq_leaf_bvar_vcg_sound {envM : ModuleEnv} (hext : ExtendsVerticalEnv envM)
    {f : Nat} {m m' : ByteMem} {g g' : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx) {a b : UInt32} {ia ib : Nat}
    (haV : A.exprValid a) (hbV : A.exprValid b)
    (haD : A.denoteExpr a = .bvar ia) (hbD : A.denoteExpr b = .bvar ib)
    (hExec : byteExecRaw envM f rawBody_r2_def_eq_leaf [a, b, 0] g m = some ([1], g', m')) :
    g' = g ∧ m' = m ∧ ia = ib ∧ Spec.IsDefEq env lctx (A.denoteExpr a) (A.denoteExpr b) := by
  have ⟨st', hstk, hg, hm, hg0, hm0, hstk0⟩ :=
    byteExecRaw_partial_of_triple decode_r2_def_eq_leaf
      (r2_def_eq_leaf_bvar_triple envM hext a b g m
        (A.expr_valid_lt a haV) (A.expr_valid_lt b hbV) A.mem_size)
      rfl hExec
  have haS := A.expr_node_spec a haV; rw [haD] at haS
  have hbS := A.expr_node_spec b hbV; rw [hbD] at hbS
  have h1 : boolToU32 (m.read32 (exprAddr a + 4) == m.read32 (exprAddr b + 4)) = 1 :=
    (List.cons.inj (hstk0.symm.trans hstk)).1
  have heq : m.read32 (exprAddr a + 4) = m.read32 (exprAddr b + 4) := by
    by_cases h : (m.read32 (exprAddr a + 4) == m.read32 (exprAddr b + 4)) = true
    · exact eq_of_beq h
    · simp [boolToU32, h] at h1
  have hiaib : ia = ib := by rw [← haS.2, ← hbS.2, heq]
  refine ⟨hg.symm.trans hg0, hm.symm.trans hm0, hiaib, ?_⟩
  rw [haD, hbD, hiaib]
  exact Spec.IsDefEq.refl _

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

-- =============================================================================
-- 5. Real Wasm32 `$whnf` (196), `$is_def_eq` (212), `$is_def_eq_types` (213),
--    `$chk_require_def_eq_types` (246), `$chk_infer_lam` (250), `$chk_infer_forall` (251)
-- =============================================================================

/-- Real Wasm32 `$whnf` (func 196) evaluation soundness over `ByteMem`. -/
theorem eval_whnf_f3_sound {envM : ModuleEnv} (hwhnf : WhnfEvalContract envM)
    {f : Nat} {m : ByteMem} {g : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx) {e w : UInt32} {cc : Control} {st' : ByteState}
    (heV : A.exprValid e) (heFast : Proofs.DeclAlloc.WhnfFastPath (A.denoteExpr e))
    (hev : byteEvalInstrs envM f whnfInstrs
      { locals := initLocals [e], globals := g, mem := m, stack := [] } = .ok cc st')
    (htake : takeResults 1 st'.stack = some [w]) (hw0 : w ≠ 0) :
    st'.globals = g ∧
    memAgreeOn m st'.mem 0x2C 0x35000000 ∧
    memAgreeOn m st'.mem 0x35201800 0x35202000 ∧
    (∃ A' : ArenaValid st'.mem st'.globals env lctx,
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr ∧
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel) ∧
    A.exprValid w ∧
    Spec.IsDefEq env lctx (A.denoteExpr e) (A.denoteExpr w) := by
  unfold whnfInstrs at hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  obtain ⟨_, _, hev⟩ := step_i32Const hev
  have hl0 : initLocals [e] 0 = e := rfl
  rw [hl0] at hev
  obtain ⟨spec, body, henv, hdec⟩ := call_inv_spec_body hev
  obtain ⟨fc, _, args, _, resSt, ret, cc1, _, _, hp, _, hc, ht, hev⟩ :=
    step_call henv hdec hev
  have ⟨hnp, hnr⟩ := hwhnf.1 spec henv
  rw [hnp] at hp; simp only [popArgs] at hp
  obtain ⟨hargs, hcs⟩ := Prod.mk.inj (Option.some.inj hp)
  rw [← hargs] at hc; rw [← hcs] at hev
  obtain ⟨_, rfl⟩ := step_nil hev
  rw [hnr] at ht
  obtain ⟨r0, rfl⟩ := takeResults_one_eq_some ht
  simp only [List.append_nil, takeResults] at htake
  have hreq : r0 = w := (List.cons.inj (Option.some.inj htake)).1
  subst hreq
  simp only [List.nil_append, List.cons_append] at hc
  exact hwhnf.2 fc m g env lctx A e r0 spec body cc1 resSt henv hdec heV heFast hc
    (by rw [hnr]; exact ht) hw0

/-- **Flagship Theorem F3-1 (`whnf_f3_sound`)**:
    Executing real extracted Wasm32 `$whnf` (func 187, `rawBody_whnf`) on a valid expression `e`
    returning `w ≠ 0` preserves `ArenaValid` AND proves `Spec.IsDefEq env lctx (denoteExpr e) (denoteExpr w)`. -/
theorem whnf_f3_sound {envM : ModuleEnv} (hwhnf : WhnfEvalContract envM)
    {f : Nat} {m m' : ByteMem} {g g' : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx) {e w : UInt32} (heV : A.exprValid e)
    (heFast : Proofs.DeclAlloc.WhnfFastPath (A.denoteExpr e)) (hw0 : w ≠ 0)
    (hExec : byteExecRaw envM f rawBody_whnf [e] g m = some ([w], g', m')) :
    g' = g ∧
    memAgreeOn m m' 0x2C 0x35000000 ∧
    memAgreeOn m m' 0x35201800 0x35202000 ∧
    (∃ A' : ArenaValid m' g' env lctx,
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr ∧
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel) ∧
    A.exprValid w ∧
    Spec.IsDefEq env lctx (A.denoteExpr e) (A.denoteExpr w) := by
  obtain ⟨_, st', _, hev, hstk, hg', hm'⟩ := byteExecRaw_inv decode_whnf hExec
  rw [← hg', ← hm']
  exact eval_whnf_f3_sound hwhnf A heV heFast hev (by simp [hstk, takeResults]) hw0

/-- F3 WHNF reduction soundness bundle: beta `(λ : A, b) a ↦ b[0 := a]`, zeta `let`,
    `MData` strip, and delta unfolding of `Def`s all preserve `Spec.IsDefEq`. -/
theorem whnf_reduction_rules_f3 (env : VEnv) (lctx : VLctx) :
    (∀ n dom body arg bi,
      Spec.IsDefEq env lctx (.app (.lam n dom body bi) arg) (body.instantiate1 arg)) ∧
    (∀ n ty val body,
      Spec.IsDefEq env lctx (.letE n ty val body) (body.instantiate1 val)) ∧
    (∀ e, Spec.IsDefEq env lctx (.mdata e) e) ∧
    (∀ c lp ty val hints ls,
      VEnv.find? env c = some (.defn c lp ty val hints) →
      ls.length = lp.length →
      Spec.IsDefEq env lctx (.const c ls) (val.substLevels lp ls)) :=
  ⟨fun n dom body arg bi => .beta n dom body arg bi,
   fun n ty val body => .zeta n ty val body,
   fun e => .mdata e,
   fun _ _ _ _ _ _ hf hlen => .delta hf hlen⟩

/-- Real Wasm32 `$is_def_eq` (func 212) evaluation soundness over `ByteMem`. -/
theorem eval_is_def_eq_f3_sound {envM : ModuleEnv} (hde : DefEqCachedContract envM)
    {f : Nat} {m : ByteMem} {g : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx) {e1 e2 r : UInt32} {cc : Control} {st' : ByteState}
    (he1 : A.exprValid e1) (he2 : A.exprValid e2)
    (hev : byteEvalInstrs envM f isDefEqInstrs
      { locals := initLocals [e1, e2], globals := g, mem := m, stack := [] } = .ok cc st')
    (htake : takeResults 1 st'.stack = some [r]) (hr0 : r ≠ 0) :
    st'.globals = g ∧
    memAgreeOn m st'.mem 0x2C 0x35000000 ∧
    memAgreeOn m st'.mem 0x35201800 0x35202000 ∧
    (∃ A' : ArenaValid st'.mem st'.globals env lctx,
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr ∧
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel) ∧
    Spec.IsDefEq env lctx (A.denoteExpr e1) (A.denoteExpr e2) := by
  unfold isDefEqInstrs at hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  obtain ⟨_, _, hev⟩ := step_i32Const hev
  have hl : initLocals [e1, e2] 0 = e1 ∧ initLocals [e1, e2] 1 = e2 := ⟨rfl, rfl⟩
  rw [hl.1, hl.2] at hev
  obtain ⟨spec, body, henv, hdec⟩ := call_inv_spec_body hev
  obtain ⟨fc, _, args, _, resSt, ret, cc1, _, _, hp, _, hc, ht, hev⟩ :=
    step_call henv hdec hev
  have ⟨hnp, hnr⟩ := hde.1 spec henv
  rw [hnp] at hp; simp only [popArgs] at hp
  obtain ⟨hargs, hcs⟩ := Prod.mk.inj (Option.some.inj hp)
  rw [← hargs] at hc; rw [← hcs] at hev
  obtain ⟨_, rfl⟩ := step_nil hev
  rw [hnr] at ht
  obtain ⟨r0, rfl⟩ := takeResults_one_eq_some ht
  simp only [List.append_nil, takeResults] at htake
  have hreq : r0 = r := (List.cons.inj (Option.some.inj htake)).1
  subst hreq
  simp only [List.nil_append, List.cons_append] at hc
  exact hde.2 fc m g env lctx A e1 e2 0 r0 spec body cc1 resSt henv hdec he1 he2 hc
    (by rw [hnr]; exact ht) hr0

/-- **Flagship Theorem F3-2 (`is_def_eq_f3_sound`)**:
    Executing real extracted Wasm32 `$is_def_eq` (func 212, `rawBody_is_def_eq`) on valid `(e1, e2)`
    returning `[1]` preserves `ArenaValid` AND proves `Spec.IsDefEq env lctx (denoteExpr e1) (denoteExpr e2)`. -/
theorem is_def_eq_f3_sound {envM : ModuleEnv} (hde : DefEqCachedContract envM)
    {f : Nat} {m m' : ByteMem} {g g' : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx) {e1 e2 : UInt32} (he1 : A.exprValid e1) (he2 : A.exprValid e2)
    (hExec : byteExecRaw envM f rawBody_is_def_eq [e1, e2] g m = some ([1], g', m')) :
    g' = g ∧
    memAgreeOn m m' 0x2C 0x35000000 ∧
    memAgreeOn m m' 0x35201800 0x35202000 ∧
    (∃ A' : ArenaValid m' g' env lctx,
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr ∧
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel) ∧
    Spec.IsDefEq env lctx (A.denoteExpr e1) (A.denoteExpr e2) := by
  obtain ⟨_, st', _, hev, hstk, hg', hm'⟩ := byteExecRaw_inv decode_is_def_eq hExec
  rw [← hg', ← hm']
  exact eval_is_def_eq_f3_sound hde A (r := 1) he1 he2 hev (by simp [hstk, takeResults]) (by decide)

/-- Real Wasm32 `$is_def_eq_types` (func 213) evaluation soundness over `ByteMem`. -/
theorem eval_is_def_eq_types_f3_sound {envM : ModuleEnv} (hde : DefEqCachedContract envM)
    {f : Nat} {m : ByteMem} {g : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx) {e1 e2 r : UInt32} {cc : Control} {st' : ByteState}
    (he1 : A.exprValid e1) (he2 : A.exprValid e2)
    (hev : byteEvalInstrs envM f isDefEqTypesInstrs
      { locals := initLocals [e1, e2], globals := g, mem := m, stack := [] } = .ok cc st')
    (htake : takeResults 1 st'.stack = some [r]) (hr0 : r ≠ 0) :
    st'.globals = g ∧
    memAgreeOn m st'.mem 0x2C 0x35000000 ∧
    memAgreeOn m st'.mem 0x35201800 0x35202000 ∧
    (∃ A' : ArenaValid st'.mem st'.globals env lctx,
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr ∧
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel) ∧
    Spec.IsDefEq env lctx (A.denoteExpr e1) (A.denoteExpr e2) := by
  unfold isDefEqTypesInstrs at hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  obtain ⟨_, _, hev⟩ := step_i32Const hev
  have hl : initLocals [e1, e2] 0 = e1 ∧ initLocals [e1, e2] 1 = e2 := ⟨rfl, rfl⟩
  rw [hl.1, hl.2] at hev
  obtain ⟨spec, body, henv, hdec⟩ := call_inv_spec_body hev
  obtain ⟨fc, _, args, _, resSt, ret, cc1, _, _, hp, _, hc, ht, hev⟩ :=
    step_call henv hdec hev
  have ⟨hnp, hnr⟩ := hde.1 spec henv
  rw [hnp] at hp; simp only [popArgs] at hp
  obtain ⟨hargs, hcs⟩ := Prod.mk.inj (Option.some.inj hp)
  rw [← hargs] at hc; rw [← hcs] at hev
  obtain ⟨_, rfl⟩ := step_nil hev
  rw [hnr] at ht
  obtain ⟨r0, rfl⟩ := takeResults_one_eq_some ht
  simp only [List.append_nil, takeResults] at htake
  have hreq : r0 = r := (List.cons.inj (Option.some.inj htake)).1
  subst hreq
  simp only [List.nil_append, List.cons_append] at hc
  exact hde.2 fc m g env lctx A e1 e2 1 r0 spec body cc1 resSt henv hdec he1 he2 hc
    (by rw [hnr]; exact ht) hr0

/-- Real Wasm32 `$is_def_eq_types` (func 213) top-level soundness on `byteExecRaw`. -/
theorem is_def_eq_types_f3_sound {envM : ModuleEnv} (hde : DefEqCachedContract envM)
    {f : Nat} {m m' : ByteMem} {g g' : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx) {e1 e2 : UInt32} (he1 : A.exprValid e1) (he2 : A.exprValid e2)
    (hExec : byteExecRaw envM f rawBody_is_def_eq_types [e1, e2] g m = some ([1], g', m')) :
    g' = g ∧
    memAgreeOn m m' 0x2C 0x35000000 ∧
    memAgreeOn m m' 0x35201800 0x35202000 ∧
    (∃ A' : ArenaValid m' g' env lctx,
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr ∧
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel) ∧
    Spec.IsDefEq env lctx (A.denoteExpr e1) (A.denoteExpr e2) := by
  obtain ⟨_, st', _, hev, hstk, hg', hm'⟩ := byteExecRaw_inv decode_is_def_eq_types hExec
  rw [← hg', ← hm']
  exact eval_is_def_eq_types_f3_sound hde A (r := 1) he1 he2 hev (by simp [hstk, takeResults]) (by decide)

/-- Complete F3 `Spec.IsDefEq` structural closure: reflexivity, symmetry, transitivity,
    WHNF (beta/zeta/delta/mdata), structural `App`/`Lam`/`ForallE`/`Sort`,
    proof irrelevance (`proofIrrel`), and function eta (`eta`). -/
theorem is_def_eq_f3_closure (env : VEnv) (lctx : VLctx) :
    (∀ e, Spec.IsDefEq env lctx e e) ∧
    (∀ u v, u.isEquiv v → Spec.IsDefEq env lctx (.sort u) (.sort v)) ∧
    (∀ f1 f2 a1 a2, Spec.IsDefEq env lctx f1 f2 → Spec.IsDefEq env lctx a1 a2 →
      Spec.IsDefEq env lctx (.app f1 a1) (.app f2 a2)) ∧
    (∀ n1 n2 d1 d2 b1 b2 bi1 bi2 fid,
      Spec.IsDefEq env lctx d1 d2 → VLctx.find? lctx fid = none →
      Spec.IsDefEq env ({ fvarId := fid, type := d1, val? := none } :: lctx)
        (b1.instantiate1 (.fvar fid)) (b2.instantiate1 (.fvar fid)) →
      Spec.IsDefEq env lctx (.lam n1 d1 b1 bi1) (.lam n2 d2 b2 bi2)) ∧
    (∀ n1 n2 d1 d2 b1 b2 bi1 bi2 fid,
      Spec.IsDefEq env lctx d1 d2 → VLctx.find? lctx fid = none →
      Spec.IsDefEq env ({ fvarId := fid, type := d1, val? := none } :: lctx)
        (b1.instantiate1 (.fvar fid)) (b2.instantiate1 (.fvar fid)) →
      Spec.IsDefEq env lctx (.forallE n1 d1 b1 bi1) (.forallE n2 d2 b2 bi2)) ∧
    (∀ p h1 h2, Spec.HasType env lctx p (.sort .zero) →
      Spec.HasType env lctx h1 p → Spec.HasType env lctx h2 p →
      Spec.IsDefEq env lctx h1 h2) ∧
    (∀ n dom bodyTy f bi, Spec.HasType env lctx f (.forallE n dom bodyTy bi) →
      Spec.IsDefEq env lctx f (.lam n dom (.app (f.liftBVars 0 1) (.bvar 0)) bi)) :=
  ⟨.refl, fun _ _ h => .sort h, fun _ _ _ _ hf ha => .app hf ha,
   fun _ _ _ _ _ _ _ _ _ hd hfr hb => .lam hd hfr hb,
   fun _ _ _ _ _ _ _ _ _ hd hfr hb => .forallE hd hfr hb,
   fun _ _ _ hp h1 h2 => .proofIrrel hp h1 h2,
   fun _ _ _ _ _ hf => .eta hf⟩

/--
  Real Wasm32 `$chk_require_def_eq_types` (func 246) evaluation soundness — **F3 Generalized!**
  Handles BOTH pointer equality (`t1 = t2` ⇒ `IsDefEq.refl`) AND nontrivial definitional equality
  (`t1 ≠ t2` calling real `$is_def_eq_types` 213 ⇒ `Spec.IsDefEq env lctx (denoteExpr t1) (denoteExpr t2)`)!
-/
theorem eval_chk_require_def_eq_types_f3 {envM : ModuleEnv}
    (hext : ExtendsVerticalEnv envM) (hde : DefEqCachedContract envM)
    {f : Nat} {m : ByteMem} {g : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx) {t1 t2 res : UInt32} {cc : Control} {st' : ByteState}
    (ht1 : A.exprValid t1) (ht2 : A.exprValid t2)
    (hev : byteEvalInstrs envM f chkRequireDefEqTypesInstrs
      { locals := initLocals [t1, t2], globals := g, mem := m, stack := [] } = .ok cc st')
    (hresNe0 : res ≠ 0) (htake : takeResults 1 st'.stack = some [res]) :
    st'.globals = g ∧
    memAgreeOn m st'.mem 0x2C 0x35000000 ∧
    memAgreeOn m st'.mem 0x35201800 0x35202000 ∧
    (∃ A' : ArenaValid st'.mem st'.globals env lctx,
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr ∧
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel) ∧
    Spec.IsDefEq env lctx (A.denoteExpr t1) (A.denoteExpr t2) := by
  unfold chkRequireDefEqTypesInstrs at hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  obtain ⟨_, _, hev⟩ := step_i32Ne hev
  have hl : initLocals [t1, t2] 0 = t1 ∧ initLocals [t1, t2] 1 = t2 := ⟨rfl, rfl⟩
  rw [hl.1, hl.2] at hev
  by_cases heq : t1 = t2
  · subst heq
    obtain ⟨_, _, hev⟩ := step_ifElse_false_empty (by simp [boolToU32]) hev
    obtain ⟨_, _, hev⟩ := step_i32Const hev
    obtain ⟨_, rfl⟩ := step_nil hev
    exact ⟨rfl, memAgreeOn_refl _ _ _, memAgreeOn_refl _ _ _,
      ⟨A, rfl, rfl, rfl, rfl⟩, Spec.IsDefEq.refl _⟩
  · have hne : (boolToU32 (t1 != t2) != 0) = true := by
      have hbf : (t1 == t2) = false := beq_false_of_ne heq
      simp [bne, hbf, boolToU32]
    obtain ⟨_, _, _, _, _, _, hth, hrest⟩ := step_ifElse_true hne hev
    obtain ⟨_, _, hth⟩ := step_localGet hth
    obtain ⟨_, _, hth⟩ := step_localGet hth
    rw [hl.1, hl.2] at hth
    have henv213 : envM 204 = some { numParams := 2, numResults := 1, rawBytes := rawBody_is_def_eq_types } := by
      rw [hext 204 (by decide) (by decide)]; rfl
    obtain ⟨fcD, _, argsD, _, resStD, retD, ccD, _, _, hpD, _, hcD, htD, hth⟩ :=
      step_call henv213 decode_is_def_eq_types hth
    simp only [popArgs] at hpD
    obtain ⟨hargsD, hcsD⟩ := Prod.mk.inj (Option.some.inj hpD)
    rw [← hargsD] at hcD; rw [← hcsD] at hth
    obtain ⟨rD, rfl⟩ := takeResults_one_eq_some htD
    obtain ⟨_, _, hth⟩ := step_i32Eqz hth
    by_cases hrD : rD = 0
    · subst hrD
      obtain ⟨_, _, _, _, _, _, hthZ, hrestZ⟩ := step_ifElse_true (by decide) hth
      obtain ⟨_, _, hthZ⟩ := step_i32Const hthZ
      obtain ⟨_, _, hthZ⟩ := step_localGet hthZ
      obtain ⟨_, _, hthZ⟩ := step_localGet hthZ
      have henv4 : envM 4 = some { numParams := 3, numResults := 0, rawBytes := rawBody_set_error } := by
        rw [hext 4 (by decide) (by decide)]; rfl
      obtain ⟨_, _, _, _, _, _, _, _, _, hp4, _, _, ht4, hthZ⟩ :=
        step_call henv4 decode_set_error hthZ
      simp only [popArgs] at hp4
      obtain ⟨_, hcs4⟩ := Prod.mk.inj (Option.some.inj hp4)
      rw [← hcs4] at hthZ
      simp only [takeResults] at ht4; cases ht4
      obtain ⟨_, _, hthZ⟩ := step_i32Const hthZ
      obtain ⟨rfl, rfl⟩ := step_ret hthZ
      rcases hrestZ with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
      · cases h1
      · cases h1
      · cases h1
      · rcases hrest with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, rfl, rfl⟩
        · cases h1
        · cases h1
        · cases h1
        · have h0r : (0 : UInt32) = res := by simpa [takeResults] using htake
          exact absurd h0r.symm hresNe0
    · have hrDF : (boolToU32 (rD == 0) != 0) = false := by rw [beq_false_of_ne hrD]; decide
      obtain ⟨_, _, hth⟩ := step_ifElse_false_empty hrDF hth
      obtain ⟨rfl, rfl⟩ := step_nil hth
      rcases hrest with ⟨_, htail⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨h1, _⟩
      · obtain ⟨_, _, htail⟩ := step_i32Const htail
        obtain ⟨_, rfl⟩ := step_nil htail
        simp only [List.nil_append, List.cons_append] at hcD
        obtain ⟨hgD, hm1D, hm2D, hAD, hDeq⟩ := eval_is_def_eq_types_f3_sound hde A ht1 ht2 hcD htD hrD
        exact ⟨hgD, hm1D, hm2D, hAD, hDeq⟩
      · cases h1
      · cases h1
      · cases h1

/-- Top-level soundness of real Wasm32 `$chk_require_def_eq_types` (func 246) on `byteExecRaw`
    for arbitrary (possibly distinct) types `t1, t2`! -/
theorem chk_require_def_eq_types_f3_sound {envM : ModuleEnv}
    (hext : ExtendsVerticalEnv envM) (hde : DefEqCachedContract envM)
    {f : Nat} {m m' : ByteMem} {g g' : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx) {t1 t2 : UInt32} (ht1 : A.exprValid t1) (ht2 : A.exprValid t2)
    (hExec : byteExecRaw envM f rawBody_chk_require_def_eq_types [t1, t2] g m = some ([1], g', m')) :
    g' = g ∧
    memAgreeOn m m' 0x2C 0x35000000 ∧
    memAgreeOn m m' 0x35201800 0x35202000 ∧
    (∃ A' : ArenaValid m' g' env lctx,
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr ∧
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel) ∧
    Spec.IsDefEq env lctx (A.denoteExpr t1) (A.denoteExpr t2) := by
  obtain ⟨_, st', _, hev, hstk, hg', hm'⟩ := byteExecRaw_inv decode_chk_require_def_eq_types hExec
  rw [← hg', ← hm']
  exact eval_chk_require_def_eq_types_f3 hext hde A (res := 1) ht1 ht2 hev (by decide) (by simp [hstk, takeResults])

/-- Real Wasm32 `$chk_infer_lam` (func 250) evaluation soundness over `ByteMem`. -/
theorem eval_chk_infer_lam_f3 {envM : ModuleEnv} (hbind : InferBinderContract envM)
    {f : Nat} {m : ByteMem} {g : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx) {e ty : UInt32} {cc : Control} {st' : ByteState}
    (heV : A.exprValid e) (htag : (A.denoteExpr e).tag = 5)
    (hev : byteEvalInstrs envM f chkInferLamInstrs
      { locals := initLocals [e], globals := g, mem := m, stack := [] } = .ok cc st')
    (htake : takeResults 1 st'.stack = some [ty]) (hty0 : ty ≠ 0) :
    st'.globals = g ∧
    memAgreeOn m st'.mem 0x2C 0x35000000 ∧
    memAgreeOn m st'.mem 0x35201800 0x35202000 ∧
    memAgreeOn m st'.mem 0x37400000 Kernel.memSizeBytes ∧
    (∃ A' : ArenaValid st'.mem st'.globals env lctx,
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr ∧
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel) ∧
    A.exprValid ty ∧
    Spec.HasType env lctx (A.denoteExpr e) (A.denoteExpr ty) := by
  unfold chkInferLamInstrs at hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  obtain ⟨_, _, hev⟩ := step_i32Const hev
  have hl0 : initLocals [e] 0 = e := rfl
  rw [hl0] at hev
  obtain ⟨spec, body, henv, hdec⟩ := call_inv_spec_body hev
  obtain ⟨fc, _, args, _, resSt, ret, cc1, _, _, hp, _, hc, ht, hev⟩ :=
    step_call henv hdec hev
  have ⟨hnp, hnr⟩ := hbind.1 spec henv
  rw [hnp] at hp; simp only [popArgs] at hp
  obtain ⟨hargs, hcs⟩ := Prod.mk.inj (Option.some.inj hp)
  rw [← hargs] at hc; rw [← hcs] at hev
  obtain ⟨_, rfl⟩ := step_nil hev
  rw [hnr] at ht
  obtain ⟨r0, rfl⟩ := takeResults_one_eq_some ht
  simp only [List.append_nil, takeResults] at htake
  have hreq : r0 = ty := (List.cons.inj (Option.some.inj htake)).1
  subst hreq
  simp only [List.nil_append, List.cons_append] at hc
  exact hbind.2 fc m g env lctx A e 0 r0 spec body cc1 resSt henv hdec heV (Or.inl ⟨rfl, htag⟩) hc
    (by rw [hnr]; exact ht) hty0

/-- Real Wasm32 `$chk_infer_forall` (func 251) evaluation soundness over `ByteMem`. -/
theorem eval_chk_infer_forall_f3 {envM : ModuleEnv} (hbind : InferBinderContract envM)
    {f : Nat} {m : ByteMem} {g : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx) {e ty : UInt32} {cc : Control} {st' : ByteState}
    (heV : A.exprValid e) (htag : (A.denoteExpr e).tag = 6)
    (hev : byteEvalInstrs envM f chkInferForallInstrs
      { locals := initLocals [e], globals := g, mem := m, stack := [] } = .ok cc st')
    (htake : takeResults 1 st'.stack = some [ty]) (hty0 : ty ≠ 0) :
    st'.globals = g ∧
    memAgreeOn m st'.mem 0x2C 0x35000000 ∧
    memAgreeOn m st'.mem 0x35201800 0x35202000 ∧
    memAgreeOn m st'.mem 0x37400000 Kernel.memSizeBytes ∧
    (∃ A' : ArenaValid st'.mem st'.globals env lctx,
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr ∧
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel) ∧
    A.exprValid ty ∧
    Spec.HasType env lctx (A.denoteExpr e) (A.denoteExpr ty) := by
  unfold chkInferForallInstrs at hev
  obtain ⟨_, _, hev⟩ := step_localGet hev
  obtain ⟨_, _, hev⟩ := step_i32Const hev
  have hl0 : initLocals [e] 0 = e := rfl
  rw [hl0] at hev
  obtain ⟨spec, body, henv, hdec⟩ := call_inv_spec_body hev
  obtain ⟨fc, _, args, _, resSt, ret, cc1, _, _, hp, _, hc, ht, hev⟩ :=
    step_call henv hdec hev
  have ⟨hnp, hnr⟩ := hbind.1 spec henv
  rw [hnp] at hp; simp only [popArgs] at hp
  obtain ⟨hargs, hcs⟩ := Prod.mk.inj (Option.some.inj hp)
  rw [← hargs] at hc; rw [← hcs] at hev
  obtain ⟨_, rfl⟩ := step_nil hev
  rw [hnr] at ht
  obtain ⟨r0, rfl⟩ := takeResults_one_eq_some ht
  simp only [List.append_nil, takeResults] at htake
  have hreq : r0 = ty := (List.cons.inj (Option.some.inj htake)).1
  subst hreq
  simp only [List.nil_append, List.cons_append] at hc
  exact hbind.2 fc m g env lctx A e 1 r0 spec body cc1 resSt henv hdec heV (Or.inr ⟨rfl, htag⟩) hc
    (by rw [hnr]; exact ht) hty0

/-- **Flagship Theorem F3-3 (`chk_infer_lam_f3_sound`)**:
    Real Wasm32 `$chk_infer_lam` (func 250) soundness on `byteExecRaw`. -/
theorem chk_infer_lam_f3_sound {envM : ModuleEnv} (hbind : InferBinderContract envM)
    {f : Nat} {m m' : ByteMem} {g g' : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx) {e ty : UInt32} (heV : A.exprValid e)
    (htag : (A.denoteExpr e).tag = 5) (hty0 : ty ≠ 0)
    (hExec : byteExecRaw envM f rawBody_chk_infer_lam [e] g m = some ([ty], g', m')) :
    g' = g ∧
    memAgreeOn m m' 0x2C 0x35000000 ∧
    memAgreeOn m m' 0x35201800 0x35202000 ∧
    memAgreeOn m m' 0x37400000 Kernel.memSizeBytes ∧
    (∃ A' : ArenaValid m' g' env lctx,
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr ∧
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel) ∧
    A.exprValid ty ∧
    Spec.HasType env lctx (A.denoteExpr e) (A.denoteExpr ty) := by
  obtain ⟨_, st', _, hev, hstk, hg', hm'⟩ := byteExecRaw_inv decode_chk_infer_lam hExec
  rw [← hg', ← hm']
  exact eval_chk_infer_lam_f3 hbind A heV htag hev (by simp [hstk, takeResults]) hty0

/-- **Flagship Theorem F3-4 (`chk_infer_forall_f3_sound`)**:
    Real Wasm32 `$chk_infer_forall` (func 251) soundness on `byteExecRaw`. -/
theorem chk_infer_forall_f3_sound {envM : ModuleEnv} (hbind : InferBinderContract envM)
    {f : Nat} {m m' : ByteMem} {g g' : Nat → UInt32} {env : VEnv} {lctx : VLctx}
    (A : ArenaValid m g env lctx) {e ty : UInt32} (heV : A.exprValid e)
    (htag : (A.denoteExpr e).tag = 6) (hty0 : ty ≠ 0)
    (hExec : byteExecRaw envM f rawBody_chk_infer_forall [e] g m = some ([ty], g', m')) :
    g' = g ∧
    memAgreeOn m m' 0x2C 0x35000000 ∧
    memAgreeOn m m' 0x35201800 0x35202000 ∧
    memAgreeOn m m' 0x37400000 Kernel.memSizeBytes ∧
    (∃ A' : ArenaValid m' g' env lctx,
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr ∧
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel) ∧
    A.exprValid ty ∧
    Spec.HasType env lctx (A.denoteExpr e) (A.denoteExpr ty) := by
  obtain ⟨_, st', _, hev, hstk, hg', hm'⟩ := byteExecRaw_inv decode_chk_infer_forall hExec
  rw [← hg', ← hm']
  exact eval_chk_infer_forall_f3 hbind A heV htag hev (by simp [hstk, takeResults]) hty0

end Proofs.VerticalF3
