import Wasm.Hoare
import Wasm.VCG
import Generated.AllKernelBytes
import Generated.Decoded.DefEqCache
import Proofs.WhnfDefEqSound.WhnfDelta

/-!
  `Proofs.WhnfDefEqSound.RealDefEqCore` — Wave 25 Track 2 (`E2`):
  Real Wasm32 Bytecode Soundness of **`$r2_is_def_eq_core`** (`spec_202`, 1,098 bytes)
  directly on `Generated.Decoded.body_r2_is_def_eq_core` and `Generated.All.allKernelEnv`.
-/

namespace Proofs.WhnfDefEqSound

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated.All Generated.Vertical Generated.Decoded
open Proofs.VerticalCore Proofs.VerticalLeaf Proofs.DeclAlloc

-- 1. Exact Decode of `spec_202` (`body_r2_is_def_eq_core`) & `PWP` Helpers
theorem pwp_call_of_decode_elim {envM : ModuleEnv} {fidx : Nat} {spec : FuncSpec} {myBody : FuncBody}
    {is : List Instr} {locals globals : Nat → UInt32} {mem : ByteMem} {stack args callerStack : List UInt32} {Q : CtrlPred} {Qcallee : StatePred}
    (henv : envM fidx = some spec) (hdecElim : ∀ body, Decode.decodeBody spec.rawBytes = some body → body = myBody)
    (hpop : popArgs spec.numParams stack = some (args, callerStack))
    (hcallee : PWP envM myBody.instrs ⟨initLocals args, globals, mem, []⟩ (FuncPost Qcallee))
    (hcont : ∀ resSt, Qcallee resSt → ∀ retVals, takeResults spec.numResults resSt.stack = some retVals → PWP envM is ⟨locals, resSt.globals, resSt.mem, retVals ++ callerStack⟩ Q) :
    PWP envM (.call fidx :: is) ⟨locals, globals, mem, stack⟩ Q := by
  intro fuel c st' hev
  cases hdec : Decode.decodeBody spec.rawBytes with
  | none => cases fuel with | zero => cases hev | succ f => cases f with | zero => cases hev | succ _ => simp only [byteEvalInstrs, byteEvalInstr, henv, hdec] at hev; cases hev
  | some body => have hEq := hdecElim body hdec; subst hEq; exact pwp_call henv hdec hpop hcallee hcont fuel c st' hev
theorem decodeInstrs_end_0b {f : Nat} {r : List Instr} (h : Decode.decodeInstrs [0x0b] f = some (r, 0x0b, [])) : r = [] := by
  cases f with | zero => simp [Decode.decodeInstrs] at h | succ _ =>
    simp only [Decode.decodeInstrs] at h; have h0b : ((0x0b : UInt8) == 0x0b || (0x0b : UInt8) == 0x05) = true := by decide
    rw [h0b] at h; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h; exact h.1.symm
set_option maxRecDepth 16384 in
/-- Exact kernel-verified decode theorem for `$r2_is_def_eq_core` (`spec_202`, 1,098 bytes). -/
theorem decode_r2_is_def_eq_core {body : FuncBody} (hdec : Decode.decodeBody spec_202.rawBytes = some body) :
    body = body_r2_is_def_eq_core := by
  let s0 := spec_202.rawBytes.drop 3; let s1 := s0.drop 142; let s2 := s1.drop 534; let s3 := s2.drop 143; let s4 := s3.drop 228
  have hloc : Decode.decodeLocals spec_202.rawBytes = some (14, s0) := rfl
  have hp1 : Decode.decodePrefix s0 27 80 = some (body_r2_is_def_eq_core.instrs.extract 0 27, s1) := rfl
  have hp2 : Decode.decodePrefix s1 16 200 = some (body_r2_is_def_eq_core.instrs.extract 27 43, s2) := rfl
  have hp3 : Decode.decodePrefix s2 50 80 = some (body_r2_is_def_eq_core.instrs.extract 43 93, s3) := rfl
  have hp4 : Decode.decodePrefix s3 12 120 = some (body_r2_is_def_eq_core.instrs.extract 93 105, s4) := rfl
  have hp5 : Decode.decodePrefix s4 4 80 = some (body_r2_is_def_eq_core.instrs.extract 105 109, [0x0b]) := rfl
  obtain ⟨hnl, _, hd0⟩ := Decode.decodeBody_elim hdec hloc
  obtain ⟨_, _, h1, hd1⟩ := Decode.decodeInstrs_of_decodePrefix hp1 hd0; obtain ⟨_, _, h2, hd2⟩ := Decode.decodeInstrs_of_decodePrefix hp2 hd1
  obtain ⟨_, _, h3, hd3⟩ := Decode.decodeInstrs_of_decodePrefix hp3 hd2; obtain ⟨_, _, h4, hd4⟩ := Decode.decodeInstrs_of_decodePrefix hp4 hd3
  obtain ⟨_, _, h5, hd5⟩ := Decode.decodeInstrs_of_decodePrefix hp5 hd4; have hr5 := decodeInstrs_end_0b hd5
  have hall : body_r2_is_def_eq_core.instrs.extract 0 27 ++ (body_r2_is_def_eq_core.instrs.extract 27 43 ++
      (body_r2_is_def_eq_core.instrs.extract 43 93 ++ (body_r2_is_def_eq_core.instrs.extract 93 105 ++
      (body_r2_is_def_eq_core.instrs.extract 105 109 ++ [])))) = body_r2_is_def_eq_core.instrs := rfl
  have hin : body.instrs = body_r2_is_def_eq_core.instrs := by rw [h1, h2, h3, h4, h5, hr5, hall]
  cases body; change FuncBody.mk _ _ = FuncBody.mk 14 body_r2_is_def_eq_core.instrs; simp only [FuncBody.mk.injEq]; exact ⟨hnl, hin⟩
-- 2. Real Bytecode Environment & Candid Callee Contracts for `spec_202`
/-- Purely syntactic Wasm32 bytecode environment for `$r2_is_def_eq_core` (`spec_202`). -/
structure RealDefEqCoreBytecodeEnv (envM : ModuleEnv) : Prop where
  h123 : envM FuncId.r2_expr_tag = some spec_123
  h124 : envM FuncId.r2_expr_a = some spec_124
  h125 : envM FuncId.r2_expr_b = some spec_125
  h126 : envM FuncId.r2_expr_c = some spec_126
  h140 : envM FuncId.r2_decl_value = some spec_140
  h141 : envM FuncId.r2_decl_hints = some spec_141
  h202 : envM FuncId.r2_is_def_eq_core = some spec_202
  h203 : envM FuncId.is_def_eq = some spec_203
  h204 : envM FuncId.is_def_eq_types = some spec_204
  hTab0 : envM (tableSlotKey 0 0) = some spec_nbe_try_def_eq
set_option maxRecDepth 8192 in
/-- **Zero-Axiom Mechanical Satisfiability**: `allKernelEnv` satisfies `RealDefEqCoreBytecodeEnv` by `rfl`. -/
theorem allKernelEnv_satisfies_realDefEqCoreBytecodeEnv : RealDefEqCoreBytecodeEnv allKernelEnv where
  h123 := rfl; h124 := rfl; h125 := rfl; h126 := rfl; h140 := rfl; h141 := rfl; h202 := rfl; h203 := rfl; h204 := rfl; hTab0 := rfl
private theorem spec123_raw : spec_123 = { numParams := 1, numResults := 1, rawBytes := rawBody_r2_expr_tag } := rfl
private theorem spec124_raw : spec_124 = { numParams := 1, numResults := 1, rawBytes := rawBody_r2_expr_a } := rfl
private theorem spec125_raw : spec_125 = { numParams := 1, numResults := 1, rawBytes := rawBody_r2_expr_b } := rfl
private theorem spec126_raw : spec_126 = { numParams := 1, numResults := 1, rawBytes := rawBody_r2_expr_c } := rfl
private theorem decode_r2_expr_a_real : Decode.decodeBody rawBody_r2_expr_a = some ⟨0, [.i32Const 0x06800004, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]⟩ := rfl
/-- Monotone arena + frame invariant + `g 37` preservation relation. -/
def DefEqStateExt {env : VEnv} {lctx : VLctx} (Inv : ∀ {m g}, ArenaValid m g env lctx → Prop)
    {m m' : ByteMem} {g g' : Nat → UInt32} (A : ArenaValid m g env lctx) (A' : ArenaValid m' g' env lctx) : Prop :=
  Inv A' ∧ g' 37 = g 37 ∧ (∀ x, A.exprValid x → A'.exprValid x ∧ A'.denoteExpr x = A.denoteExpr x)
theorem defEqStateExt_refl {env lctx} {Inv : ∀ {m g}, ArenaValid m g env lctx → Prop} {m g} (A : ArenaValid m g env lctx) (hI : Inv A) : DefEqStateExt Inv A A := ⟨hI, rfl, fun _ h => ⟨h, rfl⟩⟩
theorem defEqStateExt_trans {env lctx} {Inv : ∀ {m g}, ArenaValid m g env lctx → Prop} {m1 m2 m3 g1 g2 g3} {A1 : ArenaValid m1 g1 env lctx} {A2 : ArenaValid m2 g2 env lctx} {A3 : ArenaValid m3 g3 env lctx}
    (h12 : DefEqStateExt Inv A1 A2) (h23 : DefEqStateExt Inv A2 A3) : DefEqStateExt Inv A1 A3 :=
  ⟨h23.1, h23.2.1.trans h12.2.1, fun x hx => let ⟨h2, hd2⟩ := h12.2.2 x hx; let ⟨h3, hd3⟩ := h23.2.2 x h2; ⟨h3, hd3.trans hd2⟩⟩
abbrev DefEqBinSpec (envM : ModuleEnv) (env : VEnv) (lctx : VLctx) (Inv : ∀ {m g}, ArenaValid m g env lctx → Prop) (fid : Nat) : Prop :=
  ∀ {m g} (A : ArenaValid m g env lctx), Inv A → ∀ {e1 e2} (_ : A.exprValid e1) (_ : A.exprValid e2) {locs rest is Q},
    (∀ m' g' (A' : ArenaValid m' g' env lctx) r, DefEqStateExt Inv A A' → (r ≠ 0 → Spec.IsDefEq env lctx (A.denoteExpr e1) (A.denoteExpr e2)) →
      PWP envM is ⟨locs, g', m', r :: rest⟩ Q) → PWP envM (.call fid :: is) ⟨locs, g, m, e2 :: e1 :: rest⟩ Q
abbrev DefEqBin3Spec (envM : ModuleEnv) (env : VEnv) (lctx : VLctx) (Inv : ∀ {m g}, ArenaValid m g env lctx → Prop) (fid : Nat) : Prop :=
  ∀ {m g} (A : ArenaValid m g env lctx), Inv A → ∀ {e1 e2 a3} (_ : A.exprValid e1) (_ : A.exprValid e2) {locs rest is Q},
    (∀ m' g' (A' : ArenaValid m' g' env lctx) r, DefEqStateExt Inv A A' → (r ≠ 0 → Spec.IsDefEq env lctx (A.denoteExpr e1) (A.denoteExpr e2)) →
      PWP envM is ⟨locs, g', m', r :: rest⟩ Q) → PWP envM (.call fid :: is) ⟨locs, g, m, a3 :: e2 :: e1 :: rest⟩ Q
abbrev DefEqPure1Spec (envM : ModuleEnv) (env : VEnv) (lctx : VLctx) (Inv : ∀ {m g}, ArenaValid m g env lctx → Prop) (fid : Nat) : Prop :=
  ∀ {m g} (A : ArenaValid m g env lctx), Inv A → ∀ {a0} {locs rest is Q},
    (∀ m' g' (A' : ArenaValid m' g' env lctx) r, DefEqStateExt Inv A A' → PWP envM is ⟨locs, g', m', r :: rest⟩ Q) →
    PWP envM (.call fid :: is) ⟨locs, g, m, a0 :: rest⟩ Q
/-- Candid, explicitly itemized callee `PWP` contracts for `$r2_is_def_eq_core` (`spec_202`). -/
structure RealDefEqCoreCallees (envM : ModuleEnv) (env : VEnv) (lctx : VLctx) (Inv : ∀ {m g}, ArenaValid m g env lctx → Prop) : Prop where
  hBudget56 : ∀ {m m' g} (A : ArenaValid m g env lctx), Inv A → m'.sizeBytes = m.sizeBytes →
    (∀ x : UInt32, ¬ (56 ≤ x.toNat ∧ x.toNat < 60) → m'.read8 x = m.read8 x) → ∃ A' : ArenaValid m' g env lctx, DefEqStateExt Inv A A'
  hWhnfCore : ∀ {m g} (A : ArenaValid m g env lctx), Inv A → ∀ {e} (_ : A.exprValid e) {locs rest is Q},
    (∀ m' g' (A' : ArenaValid m' g' env lctx) w, DefEqStateExt Inv A A' → A'.exprValid w →
      Spec.IsDefEq env lctx (A.denoteExpr e) (A'.denoteExpr w) → PWP envM is ⟨locs, g', m', w :: rest⟩ Q) →
    PWP envM (.call FuncId.whnf_core :: is) ⟨locs, g, m, e :: rest⟩ Q
  hLeaf : ∀ {m g} (A : ArenaValid m g env lctx), Inv A → ∀ {e1 e2 tag} (_ : A.exprValid e1) (_ : A.exprValid e2) {locs rest is Q},
    (∀ m' g' (A' : ArenaValid m' g' env lctx) r, DefEqStateExt Inv A A' →
      (toInt32 r ≥ 0 → r ≠ 0 → Spec.IsDefEq env lctx (A.denoteExpr e1) (A.denoteExpr e2)) → PWP envM is ⟨locs, g', m', r :: rest⟩ Q) →
    PWP envM (.call FuncId.r2_def_eq_leaf :: is) ⟨locs, g, m, tag :: e2 :: e1 :: rest⟩ Q
  hLevelsEquiv : ∀ {m g} (A : ArenaValid m g env lctx), Inv A →
    ∀ {e1 e2 c1 c2 ls1 ls2} (_ : A.exprValid e1) (_ : A.exprValid e2) (_ : A.denoteExpr e1 = .const c1 ls1) (_ : A.denoteExpr e2 = .const c2 ls2) {locs rest is Q},
    (∀ m' g' (A' : ArenaValid m' g' env lctx) r, DefEqStateExt Inv A A' → (r ≠ 0 → VLevel.listEquiv ls1 ls2) → PWP envM is ⟨locs, g', m', r :: rest⟩ Q) →
    PWP envM (.call FuncId.r2_levels_equiv :: is) ⟨locs, g, m, m.read32 (exprAddr e2 + 12) :: m.read32 (exprAddr e2 + 8) :: m.read32 (exprAddr e1 + 12) :: m.read32 (exprAddr e1 + 8) :: rest⟩ Q
  hBinding      : DefEqBin3Spec envM env lctx Inv FuncId.r2_is_def_eq_binding
  hSpine        : DefEqBin3Spec envM env lctx Inv FuncId.r2_is_def_eq_spine
  hNotProof     : DefEqPure1Spec envM env lctx Inv FuncId.r2_statically_not_proof
  hMatchNatOp   : DefEqPure1Spec envM env lctx Inv FuncId.red_match_nat_op
  hExprFlags    : DefEqPure1Spec envM env lctx Inv FuncId.r2_expr_flags
  hInferOnly : ∀ {m g} (A : ArenaValid m g env lctx), Inv A → ∀ {e} (_ : A.exprValid e) {locs rest is Q},
    (∀ m' g' (A' : ArenaValid m' g' env lctx) ty, DefEqStateExt Inv A A' → (ty ≠ 0 → A'.exprValid ty ∧ HasType env lctx (A.denoteExpr e) (A'.denoteExpr ty)) → PWP envM is ⟨locs, g', m', ty :: rest⟩ Q) →
    PWP envM (.call FuncId.infer_type_only :: is) ⟨locs, g, m, e :: rest⟩ Q
  hIsProp : ∀ {m g} (A : ArenaValid m g env lctx), Inv A → ∀ {ty} (_ : A.exprValid ty) {locs rest is Q},
    (∀ m' g' (A' : ArenaValid m' g' env lctx) r, DefEqStateExt Inv A A' → (r ≠ 0 → HasType env lctx (A.denoteExpr ty) (.sort .zero)) → PWP envM is ⟨locs, g', m', r :: rest⟩ Q) →
    PWP envM (.call FuncId.is_prop :: is) ⟨locs, g, m, ty :: rest⟩ Q
  hIsDefEqTypes : DefEqBinSpec envM env lctx Inv FuncId.is_def_eq_types
  hIsDefEq      : DefEqBinSpec envM env lctx Inv FuncId.is_def_eq
  hGetDefDecl : ∀ {m g} (A : ArenaValid m g env lctx), Inv A → ∀ {e} (_ : A.exprValid e) {locs rest is Q},
    (∀ m' g' (A' : ArenaValid m' g' env lctx) did, DefEqStateExt Inv A A' → did.toNat < declMaxEntries →
      (did ≠ 0 → A'.exprValid (m'.read32 (declAddr did + 20))) → PWP envM is ⟨locs, g', m', did :: rest⟩ Q) →
    PWP envM (.call FuncId.r2_get_def_decl :: is) ⟨locs, g, m, e :: rest⟩ Q
  hUnfoldDef : ∀ {m g} (A : ArenaValid m g env lctx), Inv A → ∀ {e} (_ : A.exprValid e) {locs rest is Q},
    (∀ m' g' (A' : ArenaValid m' g' env lctx) u, DefEqStateExt Inv A A' → (u ≠ 0 → A'.exprValid u ∧ Spec.IsDefEq env lctx (A.denoteExpr e) (A'.denoteExpr u)) → PWP envM is ⟨locs, g', m', u :: rest⟩ Q) →
    PWP envM (.call FuncId.r2_unfold_def_step :: is) ⟨locs, g, m, e :: rest⟩ Q
  hEta       : DefEqBinSpec envM env lctx Inv FuncId.r2_def_eq_eta
  hLitNat    : DefEqBinSpec envM env lctx Inv FuncId.r2_def_eq_lit_nat
  hLitStr    : DefEqBinSpec envM env lctx Inv FuncId.r2_def_eq_lit_str
  hStructEta : DefEqBinSpec envM env lctx Inv FuncId.r2_try_struct_eta
  hUnit      : DefEqBinSpec envM env lctx Inv FuncId.r2_try_def_eq_unit
  hNbeTryDefEq : ∀ {m g} (A : ArenaValid m g env lctx), Inv A → ∀ {e1 e2} (_ : A.exprValid e1) (_ : A.exprValid e2) {locs rest is Q},
    (∀ m' g' (A' : ArenaValid m' g' env lctx) r, DefEqStateExt Inv A A' → (toInt32 r ≥ 0 → r ≠ 0 → Spec.IsDefEq env lctx (A.denoteExpr e1) (A.denoteExpr e2)) → PWP envM is ⟨locs, g', m', r :: rest⟩ Q) →
    PWP envM (.callIndirect 0 0 :: is) ⟨locs, g, m, 0 :: e2 :: e1 :: rest⟩ Q
  hProjCong  : ∀ {s idx : UInt32} {i1 i2 : VExpr}, Spec.IsDefEq env lctx i1 i2 → Spec.IsDefEq env lctx (.proj s idx i1) (.proj s idx i2)
-- 3. Semantic & Real-Bytecode Accessor Helpers
/-- Postcondition for `$r2_is_def_eq_core` (`spec_202`). -/
def DefEqCorePost {env : VEnv} {lctx : VLctx} (Inv : ∀ {m g}, ArenaValid m g env lctx → Prop)
    {m : ByteMem} {g : Nat → UInt32} (A : ArenaValid m g env lctx) (e1 e2 : UInt32) : CtrlPred :=
  FuncPost (fun st' => ∃ (A' : ArenaValid st'.mem st'.globals env lctx) (res : UInt32),
    DefEqStateExt Inv A A' ∧ st'.stack = [res] ∧ (res ≠ 0 → Spec.IsDefEq env lctx (A.denoteExpr e1) (A.denoteExpr e2)))
private theorem denote_tag1 {m g env lctx} (A : ArenaValid m g env lctx) {e} (hV : A.exprValid e) (ht : (A.denoteExpr e).tag = 1) : A.denoteExpr e = .fvar (m.read32 (exprAddr e + 4)) := by
  have hns := A.expr_node_spec e hV; cases hd : A.denoteExpr e <;> simp only [hd, VExpr.tag] at ht hns; all_goals first | (exfalso; revert ht; decide) | (rw [hns.2])
private theorem denote_tag3 {m g env lctx} (A : ArenaValid m g env lctx) {e} (hV : A.exprValid e) (ht : (A.denoteExpr e).tag = 3) : ∃ ls, A.denoteExpr e = .const (m.read32 (exprAddr e + 4)) ls := by
  have hns := A.expr_node_spec e hV; cases hd : A.denoteExpr e <;> simp only [hd, VExpr.tag] at ht hns; all_goals first | (exfalso; revert ht; decide) | exact ⟨_, by rw [hns.2.1]⟩
private theorem denote_tag5_body {m g env lctx} (A : ArenaValid m g env lctx) {e} (hV : A.exprValid e) (ht : (A.denoteExpr e).tag = 5) : A.exprValid (m.read32 (exprAddr e + 12)) := by
  have hns := A.expr_node_spec e hV; cases hd : A.denoteExpr e <;> simp only [hd, VExpr.tag] at ht hns; all_goals first | (exfalso; revert ht; decide) | exact hns.2.2.2.2.1
private theorem denote_tag10 {m g env lctx} (A : ArenaValid m g env lctx) {e} (hV : A.exprValid e) (ht : (A.denoteExpr e).tag = 10) :
    A.exprValid (m.read32 (exprAddr e + 12)) ∧ A.denoteExpr e = .proj (m.read32 (exprAddr e + 4)) (m.read32 (exprAddr e + 8)) (A.denoteExpr (m.read32 (exprAddr e + 12))) := by
  have hns := A.expr_node_spec e hV; cases hd : A.denoteExpr e <;> simp only [hd, VExpr.tag] at ht hns; all_goals first | (exfalso; revert ht; decide) | exact ⟨hns.2.2.2.1, by rw [hns.2.1, hns.2.2.1, hns.2.2.2.2]⟩
private theorem call_expr_tag {envM} (B : RealDefEqCoreBytecodeEnv envM) {m g env lctx} (A : ArenaValid m g env lctx) {e} (heV : A.exprValid e) {locs rest is Q}
    (hk : PWP envM is ⟨locs, g, m, (A.denoteExpr e).tag :: rest⟩ Q) : PWP envM (.call FuncId.r2_expr_tag :: is) ⟨locs, g, m, e :: rest⟩ Q := by
  have h : envM FuncId.r2_expr_tag = some { numParams := 1, numResults := 1, rawBytes := rawBody_r2_expr_tag } := by rw [B.h123, spec123_raw]
  pwp_call h DeclAlloc.decode_r2_expr_tag (r2_expr_tag_triple envM A heV); · rfl
  · rintro st1 ⟨h1, h2, h3⟩ r hr; rw [h1] at hr; rw [h2, h3]; simp only [takeResults, Option.some.injEq] at hr; subst hr; exact hk

private theorem call_expr_f {envM fidx raw baseC off} (henv : envM fidx = some { numParams := 1, numResults := 1, rawBytes := raw })
    (hdec : Decode.decodeBody raw = some ⟨0, [.i32Const baseC, .localGet 0, .i32Const 5, .i32Shl, .i32Add, .i32Load 2 0]⟩) (hoff : (0x06800000 : UInt32) + off = baseC) (hle : off.toNat ≤ 28)
    {m g env lctx} (A : ArenaValid m g env lctx) {e} (heV : A.exprValid e) {locs rest is Q} (hk : PWP envM is ⟨locs, g, m, m.read32 (exprAddr e + off) :: rest⟩ Q) :
    PWP envM (.call fidx :: is) ⟨locs, g, m, e :: rest⟩ Q := by
  pwp_call henv hdec (r2_expr_field_triple envM A hoff hle heV); · rfl
  · rintro st1 ⟨h1, h2, h3⟩ r hr; rw [h1] at hr; rw [h2, h3]; simp only [takeResults, Option.some.injEq] at hr; subst hr; exact hk

private theorem call_expr_a {envM} (B : RealDefEqCoreBytecodeEnv envM) {m g env lctx} (A : ArenaValid m g env lctx) {e} (heV : A.exprValid e) {locs rest is Q} (hk : PWP envM is ⟨locs, g, m, m.read32 (exprAddr e + 4) :: rest⟩ Q) : PWP envM (.call FuncId.r2_expr_a :: is) ⟨locs, g, m, e :: rest⟩ Q := call_expr_f (by rw [B.h124, spec124_raw]) decode_r2_expr_a_real rfl (by decide) A heV hk
private theorem call_expr_b {envM} (B : RealDefEqCoreBytecodeEnv envM) {m g env lctx} (A : ArenaValid m g env lctx) {e} (heV : A.exprValid e) {locs rest is Q} (hk : PWP envM is ⟨locs, g, m, m.read32 (exprAddr e + 8) :: rest⟩ Q) : PWP envM (.call FuncId.r2_expr_b :: is) ⟨locs, g, m, e :: rest⟩ Q := call_expr_f (by rw [B.h125, spec125_raw]) decode_r2_expr_b rfl (by decide) A heV hk
private theorem call_expr_c {envM} (B : RealDefEqCoreBytecodeEnv envM) {m g env lctx} (A : ArenaValid m g env lctx) {e} (heV : A.exprValid e) {locs rest is Q} (hk : PWP envM is ⟨locs, g, m, m.read32 (exprAddr e + 12) :: rest⟩ Q) : PWP envM (.call FuncId.r2_expr_c :: is) ⟨locs, g, m, e :: rest⟩ Q := call_expr_f (by rw [B.h126, spec126_raw]) decode_r2_expr_c rfl (by decide) A heV hk
private theorem call_decl_val {envM} (B : RealDefEqCoreBytecodeEnv envM) {m g env lctx} (A : ArenaValid m g env lctx) {did} (hdLt : did.toNat < declMaxEntries) {locs rest is Q} (hk : PWP envM is ⟨locs, g, m, m.read32 (declAddr did + 20) :: rest⟩ Q) : PWP envM (.call FuncId.r2_decl_value :: is) ⟨locs, g, m, did :: rest⟩ Q := by
  pwp_call B.h140 decode_r2_decl_value (r2_decl_field_triple envM A (off := 20) rfl (by decide) hdLt); · rfl
  · rintro st1 ⟨h1, h2, h3⟩ r hr; rw [h1] at hr; rw [h2, h3]; dsimp only [spec_140, takeResults] at hr; cases hr; exact hk
private theorem call_decl_hints {envM} (B : RealDefEqCoreBytecodeEnv envM) {m g env lctx} (A : ArenaValid m g env lctx) {did} (hdLt : did.toNat < declMaxEntries) {locs rest is Q} (hk : PWP envM is ⟨locs, g, m, m.read32 (declAddr did + 24) :: rest⟩ Q) : PWP envM (.call FuncId.r2_decl_hints :: is) ⟨locs, g, m, did :: rest⟩ Q := by
  pwp_call B.h141 decode_r2_decl_hints (r2_decl_field_triple envM A (off := 24) rfl (by decide) hdLt); · rfl
  · rintro st1 ⟨h1, h2, h3⟩ r hr; rw [h1] at hr; rw [h2, h3]; dsimp only [spec_141, takeResults] at hr; cases hr; exact hk

private theorem eq_of_bool_true {a b : UInt32} (h : (a == b) = true) : a = b := beq_iff_eq.mp h
private theorem ne0_of_bne_true {x : UInt32} (h : (x != 0) = true) : x ≠ 0 := fun h0 => by rw [h0] at h; cases h
private theorem eq_and_ne0_of_and {a b r : UInt32} (h : ((boolToU32 (a == b) &&& r) != 0) = true) : a = b ∧ r ≠ 0 :=
  ⟨eq_of_bool_true (by cases hb : (a == b) <;> simp [hb, boolToU32] at h ⊢), fun h0 => by rw [h0] at h; simp [boolToU32] at h⟩

private theorem toInt32_ge0_of_geS {r : UInt32} (h : (boolToU32 (decide (toInt32 0 ≤ toInt32 r)) != 0) = true) : toInt32 r ≥ 0 := by
  have h0 : toInt32 0 = 0 := rfl; rw [← h0]; exact of_decide_eq_true (by cases hb : decide (toInt32 0 ≤ toInt32 r) <;> simp [hb, boolToU32] at h ⊢)
-- 4. Full Real-Bytecode `PWP` Soundness of `body_r2_is_def_eq_core` (`spec_202`)

private abbrev suInstrs : List Instr :=
  [.call FuncId.r2_try_struct_eta, .ifElse .empty [.i32Const 1, .ret] [],
   .localGet 4, .localGet 3, .call FuncId.r2_try_struct_eta, .ifElse .empty [.i32Const 1, .ret] [],
   .localGet 3, .localGet 4, .call FuncId.r2_try_def_eq_unit, .ifElse .empty [.i32Const 1, .ret] []]

/-- Post-loop structural dispatch of `body_r2_is_def_eq_core` (indices 43..109). -/
private theorem r2_def_eq_core_post_loop_pwp {envM : ModuleEnv} {env : VEnv} {lctx : VLctx}
    {Inv : ∀ {m g}, ArenaValid m g env lctx → Prop} (B : RealDefEqCoreBytecodeEnv envM) (C : RealDefEqCoreCallees envM env lctx Inv)
    {m0 m : ByteMem} {g0 g : Nat → UInt32} (A0 : ArenaValid m0 g0 env lctx) (A : ArenaValid m g env lctx)
    (hExt : DefEqStateExt Inv A0 A) {e1 e2 : UInt32} {locs : Nat → UInt32}
    (hw1V : A.exprValid (locs 3)) (hw2V : A.exprValid (locs 4))
    (hEq1 : Spec.IsDefEq env lctx (A0.denoteExpr e1) (A.denoteExpr (locs 3)))
    (hEq2 : Spec.IsDefEq env lctx (A0.denoteExpr e2) (A.denoteExpr (locs 4))) :
    PWP envM (body_r2_is_def_eq_core.instrs.drop 43) ⟨locs, g, m, []⟩ (DefEqCorePost Inv A0 e1 e2) := by
  have hcl : Spec.IsDefEq env lctx (A.denoteExpr (locs 3)) (A.denoteExpr (locs 4)) → Spec.IsDefEq env lctx (A0.denoteExpr e1) (A0.denoteExpr e2) :=
    fun h => Spec.IsDefEq.trans hEq1 (Spec.IsDefEq.trans h (Spec.IsDefEq.symm hEq2))
  let suQ : CtrlPred := fun c st1 => match c with
    | .normal | .br 0 => PWP envM [.i32Const 0] st1 (DefEqCorePost Inv A0 e1 e2)
    | .br (d + 1) => DefEqCorePost Inv A0 e1 e2 (.br d) st1 | .ret => DefEqCorePost Inv A0 e1 e2 .ret st1
  have hStructUnit : ∀ {mT gT} (AT : ArenaValid mT gT env lctx) (hET : DefEqStateExt Inv A AT) (lT : Nat → UInt32),
      lT 3 = locs 3 → lT 4 = locs 4 → PWP envM suInstrs ⟨lT, gT, mT, [lT 4, lT 3]⟩ suQ := by
    intro mT gT AT hET lT hl3 hl4; dsimp only [suInstrs, suQ]; have ⟨h1V, h1D⟩ := hET.2.2 (locs 3) hw1V; have ⟨h2V, h2D⟩ := hET.2.2 (locs 4) hw2V
    rw [hl3, hl4]; refine C.hStructEta AT hET.1 h1V h2V fun m1 g1 A1 r1 hE1 hr1 => ?_; pwp_vcg
    · rename_i hnz; exact ⟨Or.inr rfl, A1, 1, defEqStateExt_trans hExt (defEqStateExt_trans hET hE1), rfl, fun _ => hcl (by rw [← h1D, ← h2D]; exact hr1 (ne0_of_bne_true hnz))⟩
    have ⟨h1V1, h1D1⟩ := hE1.2.2 (locs 3) h1V; have ⟨h2V1, h2D1⟩ := hE1.2.2 (locs 4) h2V
    rw [hl3, hl4]; refine C.hStructEta A1 hE1.1 h2V1 h1V1 fun m2 g2 A2 r2 hE2 hr2 => ?_; pwp_vcg
    · rename_i hnz; exact ⟨Or.inr rfl, A2, 1, defEqStateExt_trans hExt (defEqStateExt_trans hET (defEqStateExt_trans hE1 hE2)), rfl, fun _ => hcl (Spec.IsDefEq.symm (by rw [← h1D, ← h2D, ← h1D1, ← h2D1]; exact hr2 (ne0_of_bne_true hnz)))⟩
    have ⟨h1V2, h1D2⟩ := hE2.2.2 (locs 3) h1V1; have ⟨h2V2, h2D2⟩ := hE2.2.2 (locs 4) h2V1
    rw [hl3, hl4]; refine C.hUnit A2 hE2.1 h1V2 h2V2 fun m3 g3 A3 r3 hE3 hr3 => ?_; pwp_vcg
    · rename_i hnz; exact ⟨Or.inr rfl, A3, 1, defEqStateExt_trans hExt (defEqStateExt_trans hET (defEqStateExt_trans hE1 (defEqStateExt_trans hE2 hE3))), rfl, fun _ => hcl (by rw [← h1D, ← h2D, ← h1D1, ← h2D1, ← h1D2, ← h2D2]; exact hr3 (ne0_of_bne_true hnz))⟩
    · exact ⟨Or.inl rfl, A3, 0, defEqStateExt_trans hExt (defEqStateExt_trans hET (defEqStateExt_trans hE1 (defEqStateExt_trans hE2 hE3))), rfl, fun h => absurd rfl h⟩
  have hSameBody : ∀ {mS gS} (AS : ArenaValid mS gS env lctx) (hES : DefEqStateExt Inv A AS) (lS : Nat → UInt32),
      lS 3 = locs 3 → lS 4 = locs 4 → lS 7 = (A.denoteExpr (locs 3)).tag → (A.denoteExpr (locs 3)).tag = (A.denoteExpr (locs 4)).tag →
      PWP envM ((match body_r2_is_def_eq_core.instrs.getD 104 .nop with | Instr.ifElse _ tb _ => tb | _ => []).drop 3)
        ⟨lS, gS, mS, [lS 7, lS 4, lS 3]⟩ (fun c st1 => match c with
          | .normal | .br 0 => PWP envM (body_r2_is_def_eq_core.instrs.drop 105) st1 (DefEqCorePost Inv A0 e1 e2)
          | .br (d + 1) => DefEqCorePost Inv A0 e1 e2 (.br d) st1 | .ret => DefEqCorePost Inv A0 e1 e2 .ret st1) := by
    intro mS gS AS hES lS hl3 hl4 hl7 htagEq0
    dsimp only [body_r2_is_def_eq_core, List.getD, List.drop, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    have ⟨h1VS, h1DS⟩ := hES.2.2 (locs 3) hw1V; have ⟨h2VS, h2DS⟩ := hES.2.2 (locs 4) hw2V
    have htagEq : (AS.denoteExpr (locs 3)).tag = (AS.denoteExpr (locs 4)).tag := by rw [h1DS, h2DS, htagEq0]
    rw [hl3, hl4]; refine C.hLeaf AS hES.1 h1VS h2VS fun m1 g1 A1 r1 hE1 hr1 => ?_
    have ⟨h1V1, h1D1⟩ := hE1.2.2 (locs 3) h1VS; have ⟨h2V1, h2D1⟩ := hE1.2.2 (locs 4) h2VS
    have hSU1 : ∀ {mF gF} (AF : ArenaValid mF gF env lctx) (hEF : DefEqStateExt Inv A1 AF), PWP envM suInstrs ⟨setAt lS 15 r1, gF, mF, [lS 4, lS 3]⟩ suQ :=
      fun AF hEF => hStructUnit AF (defEqStateExt_trans hES (defEqStateExt_trans hE1 hEF)) _ (by simp [setAt, hl3]) (by simp [setAt, hl4])
    pwp_vcg
    · rename_i hge; exact ⟨Or.inr rfl, A1, r1, defEqStateExt_trans hExt (defEqStateExt_trans hES hE1), rfl, fun hnz => hcl (by rw [← h1DS, ← h2DS]; exact hr1 (of_decide_eq_true hge) hnz)⟩
    · rename_i ht1
      have ht1E : (A1.denoteExpr (locs 3)).tag = 1 := by rw [h1D1, h1DS, ← hl7]; exact eq_of_bool_true ht1
      have ht1E2 : (A1.denoteExpr (locs 4)).tag = 1 := by rw [h2D1, ← htagEq, ← h1D1, ht1E]
      rw [hl3]; refine call_expr_a B A1 h1V1 ?_; pwp_vcg; rw [hl4]; refine call_expr_a B A1 h2V1 ?_; pwp_vcg
      · rename_i haq; exact ⟨Or.inr rfl, A1, 1, defEqStateExt_trans hExt (defEqStateExt_trans hES hE1), rfl,
          fun _ => hcl (by rw [← h1DS, ← h2DS, ← h1D1, ← h2D1, denote_tag1 A1 h1V1 ht1E, denote_tag1 A1 h2V1 ht1E2, eq_of_bool_true haq]; exact Spec.IsDefEq.refl _)⟩
      all_goals first | exact hSU1 A1 (defEqStateExt_refl A1 hE1.1) | exact ⟨Or.inl rfl, A1, 0, defEqStateExt_trans hExt (defEqStateExt_trans hES hE1), rfl, fun h => absurd rfl h⟩ | (exfalso; simp_all)
    · rename_i _ ht3
      have ht3E : (A1.denoteExpr (locs 3)).tag = 3 := by rw [h1D1, h1DS, ← hl7]; exact eq_of_bool_true ht3
      have ht3E2 : (A1.denoteExpr (locs 4)).tag = 3 := by rw [h2D1, ← htagEq, ← h1D1, ht3E]
      obtain ⟨ls1, hd1C⟩ := denote_tag3 A1 h1V1 ht3E; obtain ⟨ls2, hd2C⟩ := denote_tag3 A1 h2V1 ht3E2
      rw [hl3]; refine call_expr_a B A1 h1V1 ?_; pwp_vcg; rw [hl4]; refine call_expr_a B A1 h2V1 ?_; pwp_vcg
      rw [hl3]; refine call_expr_b B A1 h1V1 ?_; pwp_vcg; rw [hl3]; refine call_expr_c B A1 h1V1 ?_; pwp_vcg
      rw [hl4]; refine call_expr_b B A1 h2V1 ?_; pwp_vcg; rw [hl4]; refine call_expr_c B A1 h2V1 ?_
      refine C.hLevelsEquiv A1 hE1.1 h1V1 h2V1 hd1C hd2C fun m2 g2 A2 r2 hE2 hr2 => ?_; pwp_vcg
      · rename_i hboth; obtain ⟨hnmEq, hr2ne⟩ := eq_and_ne0_of_and hboth
        exact ⟨Or.inr rfl, A2, 1, defEqStateExt_trans hExt (defEqStateExt_trans hES (defEqStateExt_trans hE1 hE2)), rfl,
          fun _ => hcl (by rw [← h1DS, ← h2DS, ← h1D1, ← h2D1, hd1C, hd2C, hnmEq]; exact Spec.IsDefEq.const (hr2 hr2ne))⟩
      all_goals first | exact hSU1 A2 hE2 | exact ⟨Or.inl rfl, A2, 0, defEqStateExt_trans hExt (defEqStateExt_trans hES (defEqStateExt_trans hE1 hE2)), rfl, fun h => absurd rfl h⟩ | (exfalso; simp_all)
    · rename_i _ _ ht4; rw [hl3, hl4]; refine C.hSpine A1 hE1.1 h1V1 h2V1 fun m2 g2 A2 r2 hE2 hr2 => ?_; pwp_vcg
      · rename_i hnz; exact ⟨Or.inr rfl, A2, 1, defEqStateExt_trans hExt (defEqStateExt_trans hES (defEqStateExt_trans hE1 hE2)), rfl, fun _ => hcl (by rw [← h1DS, ← h2DS, ← h1D1, ← h2D1]; exact hr2 (ne0_of_bne_true hnz))⟩
      all_goals first | exact hSU1 A2 hE2 | exact ⟨Or.inl rfl, A2, 0, defEqStateExt_trans hExt (defEqStateExt_trans hES (defEqStateExt_trans hE1 hE2)), rfl, fun h => absurd rfl h⟩ | (exfalso; simp_all)
    · rename_i _ _ _ ht56; rw [hl3, hl4]; refine C.hBinding A1 hE1.1 h1V1 h2V1 fun m2 g2 A2 r2 hE2 hr2 => ?_; pwp_vcg
      · rename_i hnz; exact ⟨Or.inr rfl, A2, 1, defEqStateExt_trans hExt (defEqStateExt_trans hES (defEqStateExt_trans hE1 hE2)), rfl, fun _ => hcl (by rw [← h1DS, ← h2DS, ← h1D1, ← h2D1]; exact hr2 (ne0_of_bne_true hnz))⟩
      · exact ⟨Or.inr rfl, A2, 0, defEqStateExt_trans hExt (defEqStateExt_trans hES (defEqStateExt_trans hE1 hE2)), rfl, fun h => absurd rfl h⟩
      all_goals first | exact hSU1 A2 hE2 | exact ⟨Or.inl rfl, A2, 0, defEqStateExt_trans hExt (defEqStateExt_trans hES (defEqStateExt_trans hE1 hE2)), rfl, fun h => absurd rfl h⟩ | (exfalso; simp_all)
    · rename_i _ _ _ _ ht10
      have ht10E : (A1.denoteExpr (locs 3)).tag = 10 := by rw [h1D1, h1DS, ← hl7]; exact eq_of_bool_true ht10
      have ht10E2 : (A1.denoteExpr (locs 4)).tag = 10 := by rw [h2D1, ← htagEq, ← h1D1, ht10E]
      obtain ⟨hc1V, hd1P⟩ := denote_tag10 A1 h1V1 ht10E; obtain ⟨hc2V, hd2P⟩ := denote_tag10 A1 h2V1 ht10E2
      rw [hl3]; refine call_expr_a B A1 h1V1 ?_; pwp_vcg; rw [hl4]; refine call_expr_a B A1 h2V1 ?_; pwp_vcg
      rw [hl3]; refine call_expr_b B A1 h1V1 ?_; pwp_vcg; rw [hl4]; refine call_expr_b B A1 h2V1 ?_; pwp_vcg
      · rename_i hab
        have ⟨haB, hbB⟩ : (m1.read32 (exprAddr (locs 3) + 4) == m1.read32 (exprAddr (locs 4) + 4)) = true ∧ (m1.read32 (exprAddr (locs 3) + 8) == m1.read32 (exprAddr (locs 4) + 8)) = true := by
          cases ha : (m1.read32 (exprAddr (locs 3) + 4) == m1.read32 (exprAddr (locs 4) + 4)) <;> cases hb : (m1.read32 (exprAddr (locs 3) + 8) == m1.read32 (exprAddr (locs 4) + 8)) <;> simp [ha, hb] at hab ⊢
        rw [hl3]; refine call_expr_c B A1 h1V1 ?_; pwp_vcg; rw [hl4]; refine call_expr_c B A1 h2V1 ?_
        refine C.hIsDefEq A1 hE1.1 hc1V hc2V fun m2 g2 A2 r2 hE2 hr2 => ?_; pwp_vcg
        · rename_i hnz; exact ⟨Or.inr rfl, A2, 1, defEqStateExt_trans hExt (defEqStateExt_trans hES (defEqStateExt_trans hE1 hE2)), rfl,
            fun _ => hcl (by rw [← h1DS, ← h2DS, ← h1D1, ← h2D1, hd1P, hd2P, eq_of_bool_true haB, eq_of_bool_true hbB]; exact C.hProjCong (hr2 (ne0_of_bne_true hnz)))⟩
        · exact hSU1 A2 hE2
        · exact ⟨Or.inl rfl, A2, 0, defEqStateExt_trans hExt (defEqStateExt_trans hES (defEqStateExt_trans hE1 hE2)), rfl, fun h => absurd rfl h⟩
      · exact hSU1 A1 (defEqStateExt_refl A1 hE1.1)
      · exact ⟨Or.inl rfl, A1, 0, defEqStateExt_trans hExt (defEqStateExt_trans hES hE1), rfl, fun h => absurd rfl h⟩
    · exact hSU1 A1 (defEqStateExt_refl A1 hE1.1)
    · exact ⟨Or.inl rfl, A1, 0, defEqStateExt_trans hExt (defEqStateExt_trans hES hE1), rfl, fun h => absurd rfl h⟩
  have hAfterEta : ∀ {mE gE} (AE : ArenaValid mE gE env lctx) (hEE : DefEqStateExt Inv A AE),
      PWP envM (body_r2_is_def_eq_core.instrs.drop 69) ⟨setAt (setAt locs 7 (A.denoteExpr (locs 3)).tag) 8 (A.denoteExpr (locs 4)).tag, gE, mE, []⟩ (DefEqCorePost Inv A0 e1 e2) := by
    intro mE gE AE hEE; dsimp only [body_r2_is_def_eq_core, List.drop]
    have ⟨h1VE, h1DE⟩ := hEE.2.2 (locs 3) hw1V; have ⟨h2VE, h2DE⟩ := hEE.2.2 (locs 4) hw2V; pwp_vcg
    · refine C.hLitNat AE hEE.1 h1VE h2VE fun m1 g1 A1 r1 hE1 hr1 => ?_; pwp_vcg; exact ⟨Or.inr rfl, A1, r1, defEqStateExt_trans hExt (defEqStateExt_trans hEE hE1), rfl, fun hnz => hcl (by rw [← h1DE, ← h2DE]; exact hr1 hnz)⟩
    · refine C.hLitNat AE hEE.1 h2VE h1VE fun m1 g1 A1 r1 hE1 hr1 => ?_; pwp_vcg; exact ⟨Or.inr rfl, A1, r1, defEqStateExt_trans hExt (defEqStateExt_trans hEE hE1), rfl, fun hnz => hcl (Spec.IsDefEq.symm (by rw [← h1DE, ← h2DE]; exact hr1 hnz))⟩
    · refine C.hLitStr AE hEE.1 h1VE h2VE fun m1 g1 A1 r1 hE1 hr1 => ?_; pwp_vcg; exact ⟨Or.inr rfl, A1, r1, defEqStateExt_trans hExt (defEqStateExt_trans hEE hE1), rfl, fun hnz => hcl (by rw [← h1DE, ← h2DE]; exact hr1 hnz)⟩
    · refine C.hLitStr AE hEE.1 h2VE h1VE fun m1 g1 A1 r1 hE1 hr1 => ?_; pwp_vcg; exact ⟨Or.inr rfl, A1, r1, defEqStateExt_trans hExt (defEqStateExt_trans hEE hE1), rfl, fun hnz => hcl (Spec.IsDefEq.symm (by rw [← h1DE, ← h2DE]; exact hr1 hnz))⟩
    · rename_i hteq; exact hSameBody AE hEE _ (by simp [setAt]) (by simp [setAt]) (by simp [setAt]) (eq_of_bool_true hteq)
    · exact hStructUnit AE hEE _ (by simp [setAt]) (by simp [setAt])
    · exact ⟨Or.inl rfl, AE, 0, defEqStateExt_trans hExt hEE, rfl, fun h => absurd rfl h⟩
  dsimp only [body_r2_is_def_eq_core, List.drop]; pwp_vcg
  · rename_i heq; exact ⟨Or.inr rfl, A, 1, hExt, rfl, fun _ => hcl (by rw [eq_of_bool_true heq]; exact Spec.IsDefEq.refl _)⟩
  pwp_vcg; refine call_expr_tag B A hw1V ?_; pwp_vcg; refine call_expr_tag B A hw2V ?_; apply pwp_localSet
  have hEta2 : ∀ {m1 g1} (A1 : ArenaValid m1 g1 env lctx) (hE1 : DefEqStateExt Inv A A1),
      PWP envM (body_r2_is_def_eq_core.instrs.drop 61) ⟨setAt (setAt locs 7 (A.denoteExpr (locs 3)).tag) 8 (A.denoteExpr (locs 4)).tag, g1, m1, []⟩ (DefEqCorePost Inv A0 e1 e2) := by
    intro m1 g1 A1 hE1; dsimp only [body_r2_is_def_eq_core, List.drop]
    have ⟨h1V1, h1D1⟩ := hE1.2.2 (locs 3) hw1V; have ⟨h2V1, h2D1⟩ := hE1.2.2 (locs 4) hw2V
    apply pwp_localGet; apply pwp_i32Const; apply pwp_i32Ne; apply pwp_localGet; apply pwp_i32Const; apply pwp_i32Eq; apply pwp_i32And; apply pwp_ifElse
    · intro _; apply pwp_localGet; apply pwp_localGet; simp only [setAt, show (3 == 8) = false from rfl, show (3 == 7) = false from rfl, show (4 == 8) = false from rfl, show (4 == 7) = false from rfl]
      refine C.hEta A1 hE1.1 h2V1 h1V1 fun m2 g2 A2 r2 hE2 hr2 => ?_; apply pwp_ifElse
      · intro hnz; apply pwp_i32Const; apply pwp_ret; exact ⟨Or.inr rfl, A2, 1, defEqStateExt_trans hExt (defEqStateExt_trans hE1 hE2), rfl, fun _ => hcl (Spec.IsDefEq.symm (by rw [← h1D1, ← h2D1]; exact hr2 (ne0_of_bne_true hnz)))⟩
      · intro _; exact pwp_nil (pwp_nil (hAfterEta A2 (defEqStateExt_trans hE1 hE2)))
    · intro _; exact pwp_nil (hAfterEta A1 hE1)
  apply pwp_localGet; apply pwp_i32Const; apply pwp_i32Eq; apply pwp_localGet; apply pwp_i32Const; apply pwp_i32Ne; apply pwp_i32And; apply pwp_ifElse
  · intro _; apply pwp_localGet; apply pwp_localGet; simp only [setAt, show (3 == 8) = false from rfl, show (3 == 7) = false from rfl, show (4 == 8) = false from rfl, show (4 == 7) = false from rfl]
    refine C.hEta A hExt.1 hw1V hw2V fun m1 g1 A1 r1 hE1 hr1 => ?_; apply pwp_ifElse
    · intro hnz; apply pwp_i32Const; apply pwp_ret; exact ⟨Or.inr rfl, A1, 1, defEqStateExt_trans hExt hE1, rfl, fun _ => hcl (hr1 (ne0_of_bne_true hnz))⟩
    · intro _; exact pwp_nil (pwp_nil (hEta2 A1 hE1))
  · intro _; exact pwp_nil (hEta2 A (defEqStateExt_refl A hExt.1))

private def deltaLoopInstrs : List Instr :=
  match body_r2_is_def_eq_core.instrs.getD 42 .nop with | Instr.block _ [Instr.loop _ is] => is | _ => []

/-- Lazy-delta unfolding loop of `body_r2_is_def_eq_core` (index 42) + post-loop dispatch. -/
private theorem r2_def_eq_core_delta_loop_pwp {envM : ModuleEnv} {env : VEnv} {lctx : VLctx}
    {Inv : ∀ {m g}, ArenaValid m g env lctx → Prop} (B : RealDefEqCoreBytecodeEnv envM) (C : RealDefEqCoreCallees envM env lctx Inv)
    {m0 m : ByteMem} {g0 g : Nat → UInt32} (A0 : ArenaValid m0 g0 env lctx) (A : ArenaValid m g env lctx)
    (hExt : DefEqStateExt Inv A0 A) {e1 e2 : UInt32} {locs : Nat → UInt32}
    (hw1V : A.exprValid (locs 3)) (hw2V : A.exprValid (locs 4))
    (hEq1 : Spec.IsDefEq env lctx (A0.denoteExpr e1) (A.denoteExpr (locs 3)))
    (hEq2 : Spec.IsDefEq env lctx (A0.denoteExpr e2) (A.denoteExpr (locs 4))) :
    PWP envM (body_r2_is_def_eq_core.instrs.drop 42) ⟨locs, g, m, []⟩ (DefEqCorePost Inv A0 e1 e2) := by
  let LoopInv : StatePred := fun s => ∃ (AL : ArenaValid s.mem s.globals env lctx), DefEqStateExt Inv A0 AL ∧ s.stack = [] ∧
    AL.exprValid (s.locals 3) ∧ AL.exprValid (s.locals 4) ∧
    Spec.IsDefEq env lctx (A0.denoteExpr e1) (AL.denoteExpr (s.locals 3)) ∧ Spec.IsDefEq env lctx (A0.denoteExpr e2) (AL.denoteExpr (s.locals 4))
  let BlockQ : CtrlPred := fun c1 s1 => match c1 with
    | .normal => PWP envM (body_r2_is_def_eq_core.instrs.drop 43) s1 (DefEqCorePost Inv A0 e1 e2)
    | .br 0 => PWP envM (body_r2_is_def_eq_core.instrs.drop 43) s1 (DefEqCorePost Inv A0 e1 e2)
    | .br (d + 1) => DefEqCorePost Inv A0 e1 e2 (.br d) s1 | .ret => DefEqCorePost Inv A0 e1 e2 .ret s1
  let LoopQ : CtrlPred := fun c s' => match c with
    | .normal => PWP envM [] s' BlockQ | .br 0 => LoopInv s'
    | .br (d + 1) => BlockQ (.br d) s' | .ret => DefEqCorePost Inv A0 e1 e2 .ret s'
  dsimp only [body_r2_is_def_eq_core, List.drop]; apply pwp_block
  refine pwp_loop LoopInv ⟨A, hExt, rfl, hw1V, hw2V, hEq1, hEq2⟩ fun s hInv => ?_
  obtain ⟨AL, hEL, hstkL, h1VL, h2VL, hEq1L, hEq2L⟩ := hInv
  rcases s with ⟨lL, gL, mL, stkL⟩; dsimp only at hstkL h1VL h2VL hEq1L hEq2L; subst hstkL
  have hclL : Spec.IsDefEq env lctx (AL.denoteExpr (lL 3)) (AL.denoteExpr (lL 4)) → Spec.IsDefEq env lctx (A0.denoteExpr e1) (A0.denoteExpr e2) :=
    fun h => Spec.IsDefEq.trans hEq1L (Spec.IsDefEq.trans h (Spec.IsDefEq.symm hEq2L))
  pwp_vcg
  · rename_i heq; exact ⟨Or.inr rfl, AL, 1, hEL, rfl, fun _ => hclL (by rw [eq_of_bool_true heq]; exact Spec.IsDefEq.refl _)⟩
  refine C.hGetDefDecl AL hEL.1 h1VL fun m1 g1 A1 d1 hE1 hd1Lt _ => ?_
  have ⟨h1V1, _⟩ := hE1.2.2 (lL 3) h1VL; have ⟨h2V1, _⟩ := hE1.2.2 (lL 4) h2VL; pwp_vcg
  refine C.hGetDefDecl A1 hE1.1 h2V1 fun m2 g2 A2 d2 hE2 hd2Lt hd2Val => ?_
  have hE12 := defEqStateExt_trans hE1 hE2; have hEL2 := defEqStateExt_trans hEL hE12
  have ⟨h1V2, h1D2⟩ := hE12.2.2 (lL 3) h1VL; have ⟨h2V2, h2D2⟩ := hE12.2.2 (lL 4) h2VL
  have hPost : ∀ {mP gP} (AP : ArenaValid mP gP env lctx) (hEP : DefEqStateExt Inv A0 AP) (lP : Nat → UInt32),
      AP.exprValid (lP 3) → AP.exprValid (lP 4) → Spec.IsDefEq env lctx (A0.denoteExpr e1) (AP.denoteExpr (lP 3)) →
      Spec.IsDefEq env lctx (A0.denoteExpr e2) (AP.denoteExpr (lP 4)) → PWP envM (body_r2_is_def_eq_core.instrs.drop 43) ⟨lP, gP, mP, []⟩ (DefEqCorePost Inv A0 e1 e2) :=
    fun AP hEP _ h1P h2P hq1 hq2 => r2_def_eq_core_post_loop_pwp B C A0 AP hEP h1P h2P hq1 hq2
  have hUnfold : ∀ {mU gU} (AU : ArenaValid mU gU env lctx) (hEU : DefEqStateExt Inv A2 AU) (lU : Nat → UInt32),
      lU 3 = lL 3 → lU 4 = lL 4 → lU 11 = d1 → lU 12 = d2 → PWP envM (deltaLoopInstrs.drop 69) ⟨lU, gU, mU, []⟩ LoopQ := by
    intro mU gU AU hEU lU hl3 hl4 hl11 hl12; dsimp only [deltaLoopInstrs, body_r2_is_def_eq_core, List.getD, List.drop, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    have hELU := defEqStateExt_trans hEL2 hEU; have ⟨h1VU, h1DU⟩ := hEU.2.2 (lL 3) h1V2; have ⟨h2VU, h2DU⟩ := hEU.2.2 (lL 4) h2V2
    have hEq1U : Spec.IsDefEq env lctx (A0.denoteExpr e1) (AU.denoteExpr (lU 3)) := by rw [hl3, h1DU, h1D2]; exact hEq1L
    have hEq2U : Spec.IsDefEq env lctx (A0.denoteExpr e2) (AU.denoteExpr (lU 4)) := by rw [hl4, h2DU, h2D2]; exact hEq2L
    rw [← hl3] at h1VU; rw [← hl4] at h2VU
    have hSide2 : ∀ {mS gS} (AS : ArenaValid mS gS env lctx) (hES : DefEqStateExt Inv A0 AS) (lS : Nat → UInt32),
        AS.exprValid (lS 3) → AS.exprValid (lS 4) → Spec.IsDefEq env lctx (A0.denoteExpr e1) (AS.denoteExpr (lS 3)) →
        Spec.IsDefEq env lctx (A0.denoteExpr e2) (AS.denoteExpr (lS 4)) →
        PWP envM [.localGet 11, .localGet 12, .i32Eq, .localGet 14, .localGet 13, .i32GeU, .i32Or,
          .ifElse .empty [.localGet 4, .call FuncId.r2_unfold_def_step, .localSet 10, .localGet 10,
            .ifElse .empty [.localGet 10, .call FuncId.whnf_core, .localSet 4, .i32Const 1, .localSet 15] []] [],
          .localGet 15, .i32Eqz, .brIf 2, .br 1] ⟨lS, gS, mS, []⟩ (fun c s' => match c with
          | .normal => PWP envM (deltaLoopInstrs.drop 77) s' LoopQ | .br 0 => PWP envM (deltaLoopInstrs.drop 77) s' LoopQ
          | .br (d + 1) => LoopQ (.br d) s' | .ret => DefEqCorePost Inv A0 e1 e2 .ret s') := by
      intro mS gS AS hES lS h1S h2S hq1S hq2S; pwp_vcg
      · refine C.hUnfoldDef AS hES.1 h2S fun mT gT AT u2 hET hu2 => ?_; pwp_vcg
        · rename_i hu2nz; obtain ⟨hu2V, hu2Eq⟩ := hu2 (ne0_of_bne_true hu2nz)
          refine C.hWhnfCore AT hET.1 hu2V fun mW gW AW w2 hEW hw2V hw2Eq => ?_; pwp_vcg
          have ⟨h1VW, h1DW⟩ := (defEqStateExt_trans hET hEW).2.2 (lS 3) h1S
          exact ⟨AW, defEqStateExt_trans hES (defEqStateExt_trans hET hEW), rfl, by simp [setAt, h1VW], by simp [setAt, hw2V], by simp [setAt, h1DW, hq1S], by simp [setAt]; exact Spec.IsDefEq.trans hq2S (Spec.IsDefEq.trans hu2Eq hw2Eq)⟩
        · have ⟨h1VT, h1DT⟩ := hET.2.2 (lS 3) h1S; have ⟨h2VT, h2DT⟩ := hET.2.2 (lS 4) h2S; exact hPost AT (defEqStateExt_trans hES hET) _ (by simp [setAt, h1VT]) (by simp [setAt, h2VT]) (by simp [setAt, h1DT, hq1S]) (by simp [setAt, h2DT, hq2S])
        · have ⟨h1VT, h1DT⟩ := hET.2.2 (lS 3) h1S; have ⟨h2VT, h2DT⟩ := hET.2.2 (lS 4) h2S; exact ⟨AT, defEqStateExt_trans hES hET, rfl, by simp [setAt, h1VT], by simp [setAt, h2VT], by simp [setAt, h1DT, hq1S], by simp [setAt, h2DT, hq2S]⟩
      · exact hPost AS hES lS h1S h2S hq1S hq2S
      · exact ⟨AS, hES, rfl, h1S, h2S, hq1S, hq2S⟩
    pwp_vcg
    · rw [hl11]; refine call_decl_hints B AU hd1Lt ?_; pwp_vcg; rw [hl12]; refine call_decl_hints B AU hd2Lt ?_
      apply pwp_localSet; apply pwp_i32Const; apply pwp_localSet; apply pwp_localGet; apply pwp_localGet; apply pwp_i32Eq; apply pwp_localGet; apply pwp_localGet; apply pwp_i32GeU; apply pwp_i32Or; apply pwp_ifElse
      · intro _; apply pwp_localGet; simp only [setAt, show (3 == 15) = false from rfl, show (3 == 14) = false from rfl, show (3 == 13) = false from rfl]
        refine C.hUnfoldDef AU hELU.1 h1VU fun mT gT AT u1 hET hu1 => ?_; apply pwp_localSet; apply pwp_localGet; apply pwp_ifElse
        · intro hu1nz; simp only [setAt, beq_self_eq_true, ↓reduceIte] at hu1nz; obtain ⟨hu1V, hu1Eq⟩ := hu1 (ne0_of_bne_true hu1nz)
          apply pwp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
          refine C.hWhnfCore AT hET.1 hu1V fun mW gW AW w1 hEW hw1V hw1Eq => ?_; apply pwp_localSet; apply pwp_i32Const; apply pwp_localSet
          have ⟨h2VW, h2DW⟩ := (defEqStateExt_trans hET hEW).2.2 (lU 4) h2VU; repeat apply pwp_nil
          exact hSide2 AW (defEqStateExt_trans hELU (defEqStateExt_trans hET hEW)) _ (by simp [setAt, hw1V]) (by simp [setAt, h2VW]) (by simp [setAt]; exact Spec.IsDefEq.trans hEq1U (Spec.IsDefEq.trans hu1Eq hw1Eq)) (by simp [setAt, h2DW, hEq2U])
        · intro _; have ⟨h1VT, h1DT⟩ := hET.2.2 (lU 3) h1VU; have ⟨h2VT, h2DT⟩ := hET.2.2 (lU 4) h2VU; repeat apply pwp_nil
          exact hSide2 AT (defEqStateExt_trans hELU hET) _ (by simp [setAt, h1VT]) (by simp [setAt, h2VT]) (by simp [setAt, h1DT, hEq1U]) (by simp [setAt, h2DT, hEq2U])
      · intro _; (repeat apply pwp_nil); exact hSide2 AU hELU _ (by simp [setAt, h1VU]) (by simp [setAt, h2VU]) (by simp [setAt, hEq1U]) (by simp [setAt, hEq2U])
    · refine C.hUnfoldDef AU hELU.1 h1VU fun mT gT AT u1 hET hu1 => ?_; pwp_vcg
      · have ⟨h1VT, h1DT⟩ := hET.2.2 (lU 3) h1VU; have ⟨h2VT, h2DT⟩ := hET.2.2 (lU 4) h2VU; exact hPost AT (defEqStateExt_trans hELU hET) _ (by simp [setAt, h1VT]) (by simp [setAt, h2VT]) (by simp [setAt, h1DT, hEq1U]) (by simp [setAt, h2DT, hEq2U])
      · rename_i hu1nz; obtain ⟨hu1V, hu1Eq⟩ := hu1 (fun h0 => by rw [h0] at hu1nz; cases hu1nz)
        refine C.hWhnfCore AT hET.1 hu1V fun mW gW AW w1 hEW hw1V hw1Eq => ?_; pwp_vcg; have ⟨h2VW, h2DW⟩ := (defEqStateExt_trans hET hEW).2.2 (lU 4) h2VU
        exact ⟨AW, defEqStateExt_trans hELU (defEqStateExt_trans hET hEW), rfl, by simp [setAt, hw1V], by simp [setAt, h2VW], by simp [setAt]; exact Spec.IsDefEq.trans hEq1U (Spec.IsDefEq.trans hu1Eq hw1Eq), by simp [setAt, h2DW, hEq2U]⟩
    · refine C.hUnfoldDef AU hELU.1 h2VU fun mT gT AT u2 hET hu2 => ?_; pwp_vcg
      · have ⟨h1VT, h1DT⟩ := hET.2.2 (lU 3) h1VU; have ⟨h2VT, h2DT⟩ := hET.2.2 (lU 4) h2VU; exact hPost AT (defEqStateExt_trans hELU hET) _ (by simp [setAt, h1VT]) (by simp [setAt, h2VT]) (by simp [setAt, h1DT, hEq1U]) (by simp [setAt, h2DT, hEq2U])
      · rename_i hu2nz; obtain ⟨hu2V, hu2Eq⟩ := hu2 (fun h0 => by rw [h0] at hu2nz; cases hu2nz)
        refine C.hWhnfCore AT hET.1 hu2V fun mW gW AW w2 hEW hw2V hw2Eq => ?_; pwp_vcg; have ⟨h1VW, h1DW⟩ := (defEqStateExt_trans hET hEW).2.2 (lU 3) h1VU
        exact ⟨AW, defEqStateExt_trans hELU (defEqStateExt_trans hET hEW), rfl, by simp [setAt, h1VW], by simp [setAt, hw2V], by simp [setAt, h1DW, hEq1U], by simp [setAt]; exact Spec.IsDefEq.trans hEq2U (Spec.IsDefEq.trans hu2Eq hw2Eq)⟩
  have hHook : ∀ {mH gH} (AH : ArenaValid mH gH env lctx) (hEH : DefEqStateExt Inv A2 AH) (lH : Nat → UInt32),
      lH 3 = lL 3 → lH 4 = lL 4 → lH 11 = d1 → lH 12 = d2 → PWP envM (deltaLoopInstrs.drop 24) ⟨lH, gH, mH, []⟩ LoopQ := by
    intro mH gH AH hEH lH hl3 hl4 hl11 hl12; dsimp only [deltaLoopInstrs, body_r2_is_def_eq_core, List.getD, List.drop, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    have ⟨h1VH, _⟩ := hEH.2.2 (lL 3) h1V2; have ⟨h2VH, _⟩ := hEH.2.2 (lL 4) h2V2; rw [← hl3] at h1VH; rw [← hl4] at h2VH; pwp_vcg
    refine call_expr_tag B AH h1VH ?_; pwp_vcg; refine call_expr_tag B AH h2VH ?_; pwp_vcg
    refine C.hMatchNatOp AH hEH.1 fun m3 g3 A3 _ hE3 => ?_; pwp_vcg; refine C.hMatchNatOp A3 hE3.1 fun m4 g4 A4 _ hE4 => ?_
    apply pwp_i32Eqz; apply pwp_i32Or; apply pwp_i32And; apply pwp_i32And; apply pwp_i32And; apply pwp_i32Or; apply pwp_i32And; apply pwp_ifElse
    · intro _; apply pwp_i32Const; apply pwp_localSet; apply pwp_localGet
      refine C.hExprFlags A4 hE4.1 fun m5 g5 A5 _ hE5 => ?_; apply pwp_localGet; refine C.hExprFlags A5 hE5.1 fun m6 g6 A6 _ hE6 => ?_
      apply pwp_i32Or; apply pwp_i32Const; apply pwp_i32And; apply pwp_i32Eqz; apply pwp_ifElse
      · intro _; apply pwp_localGet; apply pwp_localGet; apply pwp_i32Const
        have hE36 := defEqStateExt_trans hE3 (defEqStateExt_trans hE4 (defEqStateExt_trans hE5 hE6))
        have ⟨h1V6, h1D6⟩ := hE36.2.2 (lL 3) (by rw [← hl3]; exact h1VH); have ⟨h2V6, h2D6⟩ := hE36.2.2 (lL 4) (by rw [← hl4]; exact h2VH)
        simp only [setAt, show (3 == 16) = false from rfl, show (4 == 16) = false from rfl, hl3, hl4]
        refine C.hNbeTryDefEq A6 hE6.1 h1V6 h2V6 fun m7 g7 A7 r7 hE7 hr7 => ?_
        apply pwp_localSet; apply pwp_localGet; apply pwp_i32Const; apply pwp_i32GeS; apply pwp_ifElse
        · intro hge; apply pwp_localGet; apply pwp_ret; simp only [setAt, beq_self_eq_true, ↓reduceIte] at hge ⊢
          exact ⟨Or.inr rfl, A7, r7, defEqStateExt_trans hEL2 (defEqStateExt_trans hEH (defEqStateExt_trans hE36 hE7)), rfl, fun hnz => hclL (by rw [← h1D2, ← h2D2, ← (hEH.2.2 (lL 3) h1V2).2, ← (hEH.2.2 (lL 4) h2V2).2, ← h1D6, ← h2D6]; exact hr7 (toInt32_ge0_of_geS hge) hnz)⟩
        · intro _; exact pwp_nil (pwp_nil (pwp_nil (hUnfold A7 (defEqStateExt_trans hEH (defEqStateExt_trans hE36 hE7)) _ (by simp [setAt, hl3]) (by simp [setAt, hl4]) (by simp [setAt, hl11]) (by simp [setAt, hl12]))))
      · intro _; exact pwp_nil (pwp_nil (hUnfold A6 (defEqStateExt_trans hEH (defEqStateExt_trans hE3 (defEqStateExt_trans hE4 (defEqStateExt_trans hE5 hE6)))) _ (by simp [setAt, hl3]) (by simp [setAt, hl4]) (by simp [setAt, hl11]) (by simp [setAt, hl12])))
    · intro _; apply pwp_localGet; apply pwp_i32Const; apply pwp_i32Add; apply pwp_localSet
      exact pwp_nil (hUnfold A4 (defEqStateExt_trans hEH (defEqStateExt_trans hE3 hE4)) _ (by simp [setAt, hl3]) (by simp [setAt, hl4]) (by simp [setAt, hl11]) (by simp [setAt, hl12]))
  apply pwp_localSet; apply pwp_localGet; apply pwp_i32Eqz; apply pwp_localGet; apply pwp_i32Eqz; apply pwp_i32And; apply pwp_ifElse
  · intro _; apply pwp_br; exact hPost A2 hEL2 _ (by simp [setAt, h1V2]) (by simp [setAt, h2V2]) (by simp [setAt, h1D2, hEq1L]) (by simp [setAt, h2D2, hEq2L])
  · intro _; apply pwp_nil; apply pwp_localGet; apply pwp_i32Const; apply pwp_i32Ne; apply pwp_localGet; apply pwp_i32Const; apply pwp_i32Ne; apply pwp_i32And; apply pwp_ifElse
    · intro hd12nz; apply pwp_localGet; apply pwp_localGet; apply pwp_i32Eq; apply pwp_localGet
      simp only [setAt, show (11 == 12) = false from rfl, beq_self_eq_true, ↓reduceIte]
      refine call_decl_hints B A2 hd1Lt ?_; apply pwp_i32Const; apply pwp_i32Ne; apply pwp_i32And; apply pwp_ifElse
      · intro hsameDecl
        have hd1ne : d1 ≠ 0 := fun h0 => by simp [h0, setAt, boolToU32] at hd12nz
        have hd1eq2 : d1 = d2 := eq_of_bool_true (by cases hb : (d1 == d2) <;> simp [hb, boolToU32] at hsameDecl ⊢)
        have hd1V2 : A2.exprValid (m2.read32 (declAddr d1 + 20)) := by rw [hd1eq2]; exact hd2Val (hd1eq2 ▸ hd1ne)
        apply pwp_localGet; simp only [setAt, show (11 == 12) = false from rfl, beq_self_eq_true, ↓reduceIte]; refine call_decl_val B A2 hd1Lt ?_; apply pwp_localSet
        let LamInv : StatePred := fun s => s.mem = m2 ∧ s.globals = g2 ∧ s.stack = [] ∧ A2.exprValid (s.locals 9) ∧ s.locals 3 = lL 3 ∧ s.locals 4 = lL 4 ∧ s.locals 11 = d1 ∧ s.locals 12 = d2
        apply pwp_block
        refine pwp_loop LamInv ⟨rfl, rfl, rfl, by simp [setAt, hd1V2], by simp [setAt], by simp [setAt], by simp [setAt], by simp [setAt]⟩ fun sI hI => ?_
        · rcases sI with ⟨lI, gI, mI, stkI⟩; obtain ⟨hmI, hgI, hstkI, h9V, hl3I, hl4I, hl11I, hl12I⟩ := hI
          dsimp only at hmI hgI hstkI h9V hl3I hl4I hl11I hl12I; rcases hmI with rfl; rcases hgI with rfl; rcases hstkI with rfl
          apply pwp_localGet; refine call_expr_tag B A2 h9V ?_; apply pwp_i32Const; apply pwp_i32Ne; apply pwp_brIf
          · intro _; apply pwp_localGet; refine call_expr_tag B A2 h9V ?_; apply pwp_i32Const; apply pwp_i32Ne; apply pwp_localSet; apply pwp_localGet; apply pwp_ifElse
            · intro _; apply pwp_i32Const; apply pwp_i32Load; intro _ _ _; apply pwp_i32Eqz; apply pwp_ifElse
              · intro _; apply pwp_i32Const; apply pwp_i32Const; apply pwp_i32Store; intro ea hea _ mS1 hmS1
                have hea56 : ea = 56 := Option.some.inj (hea.symm.trans (by decide)); subst hea56
                obtain ⟨AS1, hES1⟩ := C.hBudget56 A2 hEL2.1 (ByteMem.store32_sizeBytes hmS1) (fun x hx => ByteMem.read8_store32_disjoint hmS1 (by decide) (by have : (56 : UInt32).toNat = 56 := rfl; omega))
                have ⟨h1VS1, h1DS1⟩ := hES1.2.2 (lL 3) h1V2; have ⟨h2VS1, h2DS1⟩ := hES1.2.2 (lL 4) h2V2
                apply pwp_localGet; apply pwp_localGet; apply pwp_localGet; simp only [setAt, show (3 == 15) = false from rfl, show (4 == 15) = false from rfl, show (11 == 15) = false from rfl, hl3I, hl4I]
                refine C.hSpine AS1 hES1.1 h1VS1 h2VS1 fun mS2 gS2 AS2 rSp hESp hrSp => ?_
                apply pwp_localSet; apply pwp_i32Const; apply pwp_i32Const; apply pwp_i32Store; intro ea2 hea2 _ mS3 hmS3
                have hea256 : ea2 = 56 := Option.some.inj (hea2.symm.trans (by decide)); subst hea256
                obtain ⟨AS3, hES3⟩ := C.hBudget56 AS2 hESp.1 (ByteMem.store32_sizeBytes hmS3) (fun x hx => ByteMem.read8_store32_disjoint hmS3 (by decide) (by have : (56 : UInt32).toNat = 56 := rfl; omega))
                have hE23 := defEqStateExt_trans hES1 (defEqStateExt_trans hESp hES3); apply pwp_localGet; apply pwp_ifElse
                · intro hnz; simp only [setAt, beq_self_eq_true, ↓reduceIte] at hnz; apply pwp_i32Const; apply pwp_ret
                  exact ⟨Or.inr rfl, AS3, 1, defEqStateExt_trans hEL2 hE23, rfl, fun _ => hclL (by rw [← h1D2, ← h2D2, ← h1DS1, ← h2DS1]; exact hrSp (ne0_of_bne_true hnz))⟩
                · intro _; (repeat apply pwp_nil); exact hHook AS3 hE23 _ (by simp [setAt, hl3I]) (by simp [setAt, hl4I]) (by simp [setAt, hl11I]) (by simp [setAt, hl12I])
              · intro _; apply pwp_localGet; apply pwp_localGet; apply pwp_localGet; simp only [setAt, show (3 == 15) = false from rfl, show (4 == 15) = false from rfl, show (11 == 15) = false from rfl, hl3I, hl4I]
                refine C.hSpine A2 hEL2.1 h1V2 h2V2 fun mS2 gS2 AS2 rSp hESp hrSp => ?_; apply pwp_ifElse
                · intro hnz; apply pwp_i32Const; apply pwp_ret; exact ⟨Or.inr rfl, AS2, 1, defEqStateExt_trans hEL2 hESp, rfl, fun _ => hclL (by rw [← h1D2, ← h2D2]; exact hrSp (ne0_of_bne_true hnz))⟩
                · intro _; (repeat apply pwp_nil); exact hHook AS2 hESp _ (by simp [setAt, hl3I]) (by simp [setAt, hl4I]) (by simp [setAt, hl11I]) (by simp [setAt, hl12I])
            · intro _; (repeat apply pwp_nil); exact hHook A2 (defEqStateExt_refl A2 hEL2.1) _ (by simp [setAt, hl3I]) (by simp [setAt, hl4I]) (by simp [setAt, hl11I]) (by simp [setAt, hl12I])
          · intro ht5F
            have ht5 : (A2.denoteExpr (lI 9)).tag = 5 := Classical.byContradiction fun hne => by have hbt : ((A2.denoteExpr (lI 9)).tag != 5) = true := bne_iff_ne.mpr hne; simp [hbt, boolToU32] at ht5F
            apply pwp_localGet; refine call_expr_c B A2 h9V ?_; apply pwp_localSet; apply pwp_br
            exact ⟨rfl, rfl, rfl, by simp [setAt, denote_tag5_body A2 h9V ht5], by simp [setAt, hl3I], by simp [setAt, hl4I], by simp [setAt, hl11I], by simp [setAt, hl12I]⟩
      · intro _; (repeat apply pwp_nil); exact hHook A2 (defEqStateExt_refl A2 hEL2.1) _ (by simp [setAt]) (by simp [setAt]) (by simp [setAt]) (by simp [setAt])
    · intro _; (repeat apply pwp_nil); exact hHook A2 (defEqStateExt_refl A2 hEL2.1) _ (by simp [setAt]) (by simp [setAt]) (by simp [setAt]) (by simp [setAt])

/-- **Flagship Theorem (`r2_is_def_eq_core_pwp`)**: Full `PWP` soundness of the actual
    1,098-byte `Generated.Decoded.body_r2_is_def_eq_core` (`spec_202`). -/
theorem r2_is_def_eq_core_pwp {envM : ModuleEnv} {env : VEnv} {lctx : VLctx}
    {Inv : ∀ {m g}, ArenaValid m g env lctx → Prop} (B : RealDefEqCoreBytecodeEnv envM) (C : RealDefEqCoreCallees envM env lctx Inv)
    {m : ByteMem} {g : Nat → UInt32} (A : ArenaValid m g env lctx) (hI : Inv A) {e1 e2 isType : UInt32} (h1V : A.exprValid e1) (h2V : A.exprValid e2) :
    PWP envM body_r2_is_def_eq_core.instrs ⟨initLocals [e1, e2, isType], g, m, []⟩ (DefEqCorePost Inv A e1 e2) := by
  dsimp only [body_r2_is_def_eq_core]; pwp_vcg
  refine C.hWhnfCore A hI h1V fun m1 g1 A1 w1 hE1 hw1V hw1Eq => ?_; pwp_vcg; have ⟨h2V1, h2D1⟩ := hE1.2.2 e2 h2V
  refine C.hWhnfCore A1 hE1.1 h2V1 fun m2 g2 A2 w2 hE2 hw2V hw2Eq => ?_
  have hE12 := defEqStateExt_trans hE1 hE2; have ⟨hw1V2, hw1D2⟩ := hE2.2.2 w1 hw1V
  have hEq1 : Spec.IsDefEq env lctx (A.denoteExpr e1) (A2.denoteExpr w1) := by rw [hw1D2]; exact hw1Eq
  have hEq2 : Spec.IsDefEq env lctx (A.denoteExpr e2) (A2.denoteExpr w2) := by rw [← h2D1]; exact hw2Eq
  have hcl : Spec.IsDefEq env lctx (A2.denoteExpr w1) (A2.denoteExpr w2) → Spec.IsDefEq env lctx (A.denoteExpr e1) (A.denoteExpr e2) :=
    fun h => Spec.IsDefEq.trans hEq1 (Spec.IsDefEq.trans h (Spec.IsDefEq.symm hEq2))
  pwp_vcg
  · rename_i heq; exact ⟨Or.inr rfl, A2, 1, hE12, rfl, fun _ => hcl (by rw [eq_of_bool_true heq]; exact Spec.IsDefEq.refl _)⟩
  pwp_vcg; refine call_expr_tag B A2 hw1V2 ?_; pwp_vcg; refine call_expr_tag B A2 hw2V ?_; apply pwp_localSet
  have hProofIrrel : ∀ {mP gP} (AP : ArenaValid mP gP env lctx) (hEP : DefEqStateExt Inv A2 AP) (lP : Nat → UInt32),
      lP 3 = w1 → lP 4 = w2 → lP 5 = w1 → lP 6 = w2 → PWP envM (body_r2_is_def_eq_core.instrs.drop 24) ⟨lP, gP, mP, []⟩ (DefEqCorePost Inv A e1 e2) := by
    intro mP gP AP hEP lP hl3 hl4 hl5 hl6; have hE0P := defEqStateExt_trans hE12 hEP
    have ⟨h1VP, h1DP⟩ := hEP.2.2 w1 hw1V2; have ⟨h2VP, h2DP⟩ := hEP.2.2 w2 hw2V
    have hDelta : ∀ {mD gD} (AD : ArenaValid mD gD env lctx) (hED : DefEqStateExt Inv AP AD) (lD : Nat → UInt32),
        lD 3 = w1 → lD 4 = w2 → PWP envM (body_r2_is_def_eq_core.instrs.drop 42) ⟨lD, gD, mD, []⟩ (DefEqCorePost Inv A e1 e2) := by
      intro mD gD AD hED lD h3D h4D; have ⟨h1VD, h1DD⟩ := hED.2.2 w1 h1VP; have ⟨h2VD, h2DD⟩ := hED.2.2 w2 h2VP
      exact r2_def_eq_core_delta_loop_pwp B C A AD (defEqStateExt_trans hE0P hED) (by rw [h3D]; exact h1VD) (by rw [h4D]; exact h2VD) (by rw [h3D, h1DD, h1DP]; exact hEq1) (by rw [h4D, h2DD, h2DP]; exact hEq2)
    dsimp only [body_r2_is_def_eq_core, List.drop]; pwp_vcg; refine C.hNotProof AP hEP.1 fun m3 g3 A3 _ hE3 => ?_
    apply pwp_i32Eqz; apply pwp_i32And; apply pwp_i32And; apply pwp_ifElse
    · intro _; have ⟨h1V3, h1D3⟩ := hE3.2.2 w1 h1VP; have ⟨h2V3, h2D3⟩ := hE3.2.2 w2 h2VP
      apply pwp_localGet; rw [hl5]; refine C.hInferOnly A3 hE3.1 h1V3 fun m4 g4 A4 t1 hE4 ht1 => ?_; apply pwp_localSet; apply pwp_localGet; apply pwp_ifElse
      · intro ht1nz; simp only [setAt, beq_self_eq_true, ↓reduceIte] at ht1nz; obtain ⟨ht1V, ht1Has⟩ := ht1 (ne0_of_bne_true ht1nz)
        apply pwp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
        refine C.hIsProp A4 hE4.1 ht1V fun m5 g5 A5 rp hE5 hrp => ?_; apply pwp_ifElse
        · intro hrpnz; have ht1Prop := hrp (ne0_of_bne_true hrpnz); have ⟨h2V5, h2D5⟩ := (defEqStateExt_trans hE4 hE5).2.2 w2 h2V3
          apply pwp_localGet; simp only [setAt, show (6 == 9) = false from rfl, hl6]
          refine C.hInferOnly A5 hE5.1 h2V5 fun m6 g6 A6 t2 hE6 ht2 => ?_; apply pwp_localSet; apply pwp_localGet; apply pwp_ifElse
          · intro ht2nz; simp only [setAt, beq_self_eq_true, ↓reduceIte] at ht2nz; obtain ⟨ht2V, ht2Has⟩ := ht2 (ne0_of_bne_true ht2nz)
            have ⟨ht1V6, ht1D6⟩ := (defEqStateExt_trans hE5 hE6).2.2 t1 ht1V
            apply pwp_localGet; apply pwp_localGet; simp only [setAt, show (9 == 10) = false from rfl, beq_self_eq_true, ↓reduceIte]
            refine C.hIsDefEqTypes A6 hE6.1 ht1V6 ht2V fun m7 g7 A7 r7 hE7 hr7 => ?_; apply pwp_ret
            refine ⟨Or.inr rfl, A7, r7, defEqStateExt_trans hE0P (defEqStateExt_trans hE3 (defEqStateExt_trans hE4 (defEqStateExt_trans hE5 (defEqStateExt_trans hE6 hE7)))), rfl, fun hr7nz => hcl ?_⟩
            have htEq := hr7 hr7nz; rw [ht1D6] at htEq; rw [h1D3, h1DP] at ht1Has; rw [h2D5, h2D3, h2DP] at ht2Has
            exact Spec.IsDefEq.proofIrrel ht1Prop ht1Has (HasType.conv ht2Has (Spec.IsDefEq.symm htEq) ht1Prop)
          · intro _; exact pwp_nil (pwp_nil (pwp_nil (pwp_nil (hDelta A6 (defEqStateExt_trans hE3 (defEqStateExt_trans hE4 (defEqStateExt_trans hE5 hE6))) _ (by simp [setAt, hl3]) (by simp [setAt, hl4])))))
        · intro _; exact pwp_nil (pwp_nil (pwp_nil (hDelta A5 (defEqStateExt_trans hE3 (defEqStateExt_trans hE4 hE5)) _ (by simp [setAt, hl3]) (by simp [setAt, hl4]))))
      · intro _; exact pwp_nil (pwp_nil (hDelta A4 (defEqStateExt_trans hE3 hE4) _ (by simp [setAt, hl3]) (by simp [setAt, hl4])))
    · intro _; exact pwp_nil (hDelta A3 hE3 lP hl3 hl4)
  apply pwp_localGet; apply pwp_localGet; apply pwp_i32Eq; apply pwp_ifElse
  · intro hteqC
    have htagEq : (A2.denoteExpr w1).tag = (A2.denoteExpr w2).tag := by
      simp only [setAt, beq_self_eq_true, ↓reduceIte] at hteqC
      exact eq_of_bool_true (by cases hb : ((A2.denoteExpr w1).tag == (A2.denoteExpr w2).tag) <;> simp [hb, boolToU32] at hteqC ⊢)
    apply pwp_localGet; apply pwp_localGet; apply pwp_localGet
    simp only [setAt, show (3 == 8) = false from rfl, show (3 == 7) = false from rfl, show (3 == 6) = false from rfl, show (3 == 5) = false from rfl, show (3 == 4) = false from rfl,
      show (4 == 8) = false from rfl, show (4 == 7) = false from rfl, show (4 == 6) = false from rfl, show (4 == 5) = false from rfl, show (7 == 8) = false from rfl, beq_self_eq_true, ↓reduceIte]
    refine C.hLeaf A2 hE12.1 hw1V2 hw2V fun m3 g3 A3 r3 hE3 hr3 => ?_
    have ⟨h1V3, h1D3⟩ := hE3.2.2 w1 hw1V2; have ⟨h2V3, h2D3⟩ := hE3.2.2 w2 hw2V
    apply pwp_localSet; apply pwp_localGet; apply pwp_i32Const; apply pwp_i32GeS; apply pwp_ifElse
    · intro hge; apply pwp_localGet; apply pwp_ret; simp only [setAt, beq_self_eq_true, ↓reduceIte] at hge
      have hge0 : toInt32 r3 ≥ 0 := by have h0 : toInt32 0 = 0 := rfl; rw [← h0]; exact of_decide_eq_true (by cases hb : decide (toInt32 0 ≤ toInt32 r3) <;> simp [hb, boolToU32] at hge ⊢)
      exact ⟨Or.inr rfl, A3, r3, defEqStateExt_trans hE12 hE3, rfl, fun hnz => hcl (hr3 hge0 hnz)⟩
    · intro _; apply pwp_nil; apply pwp_localGet; apply pwp_i32Const; apply pwp_i32Eq; apply pwp_ifElse
      · intro _; apply pwp_localGet; apply pwp_localGet; apply pwp_i32Const
        have hL3 : setAt (setAt (setAt (setAt (setAt (setAt (setAt (initLocals [e1, e2, isType]) 3 w1) 4 w2) 5 w1) 6 w2) 7 (A2.denoteExpr w1).tag) 8 (A2.denoteExpr w2).tag) 15 r3 3 = w1 := rfl
        have hL4 : setAt (setAt (setAt (setAt (setAt (setAt (setAt (initLocals [e1, e2, isType]) 3 w1) 4 w2) 5 w1) 6 w2) 7 (A2.denoteExpr w1).tag) 8 (A2.denoteExpr w2).tag) 15 r3 4 = w2 := rfl
        rw [hL3, hL4]; refine C.hBinding A3 hE3.1 h1V3 h2V3 fun m4 g4 A4 r4 hE4 hr4 => ?_; apply pwp_ret
        exact ⟨Or.inr rfl, A4, r4, defEqStateExt_trans hE12 (defEqStateExt_trans hE3 hE4), rfl, fun hnz => hcl (by rw [← h1D3, ← h2D3]; exact hr4 hnz)⟩
      · intro _; apply pwp_nil; apply pwp_localGet; apply pwp_i32Const; apply pwp_i32Eq; apply pwp_ifElse
        · intro ht3
          have ht3E : (A3.denoteExpr w1).tag = 3 := by simp only [setAt, show (7 == 15) = false from rfl, show (7 == 8) = false from rfl, beq_self_eq_true, ↓reduceIte] at ht3; rw [h1D3]; exact eq_of_bool_true (by cases hb : ((A2.denoteExpr w1).tag == 3) <;> simp [hb, boolToU32] at ht3 ⊢)
          have ht3E2 : (A3.denoteExpr w2).tag = 3 := by rw [h2D3, ← htagEq, ← h1D3, ht3E]
          obtain ⟨ls1, hd1C⟩ := denote_tag3 A3 h1V3 ht3E; obtain ⟨ls2, hd2C⟩ := denote_tag3 A3 h2V3 ht3E2
          have hL3 : setAt (setAt (setAt (setAt (setAt (setAt (setAt (initLocals [e1, e2, isType]) 3 w1) 4 w2) 5 w1) 6 w2) 7 (A2.denoteExpr w1).tag) 8 (A2.denoteExpr w2).tag) 15 r3 3 = w1 := rfl
          have hL4 : setAt (setAt (setAt (setAt (setAt (setAt (setAt (initLocals [e1, e2, isType]) 3 w1) 4 w2) 5 w1) 6 w2) 7 (A2.denoteExpr w1).tag) 8 (A2.denoteExpr w2).tag) 15 r3 4 = w2 := rfl
          apply pwp_localGet; rw [hL3]; refine call_expr_a B A3 h1V3 ?_; apply pwp_localGet; rw [hL4]; refine call_expr_a B A3 h2V3 ?_; apply pwp_i32Eq
          apply pwp_localGet; rw [hL3]; refine call_expr_b B A3 h1V3 ?_; apply pwp_localGet; rw [hL3]; refine call_expr_c B A3 h1V3 ?_
          apply pwp_localGet; rw [hL4]; refine call_expr_b B A3 h2V3 ?_; apply pwp_localGet; rw [hL4]; refine call_expr_c B A3 h2V3 ?_
          refine C.hLevelsEquiv A3 hE3.1 h1V3 h2V3 hd1C hd2C fun m4 g4 A4 r4 hE4 hr4 => ?_; apply pwp_i32And; apply pwp_ifElse
          · intro hboth; apply pwp_i32Const; apply pwp_ret; obtain ⟨hnmEq, hr4ne⟩ := eq_and_ne0_of_and hboth
            exact ⟨Or.inr rfl, A4, 1, defEqStateExt_trans hE12 (defEqStateExt_trans hE3 hE4), rfl, fun _ => hcl (by rw [← h1D3, ← h2D3, hd1C, hd2C, hnmEq]; exact Spec.IsDefEq.const (hr4 hr4ne))⟩
          · intro _; exact pwp_nil (pwp_nil (pwp_nil (hProofIrrel A4 (defEqStateExt_trans hE3 hE4) _ (by simp [setAt]) (by simp [setAt]) (by simp [setAt]) (by simp [setAt]))))
        · intro _; exact pwp_nil (pwp_nil (hProofIrrel A3 hE3 _ (by simp [setAt]) (by simp [setAt]) (by simp [setAt]) (by simp [setAt])))
  · intro _; exact pwp_nil (hProofIrrel A2 (defEqStateExt_refl A2 hE12.1) _ (by simp [setAt]) (by simp [setAt]) (by simp [setAt]) (by simp [setAt]))

end Proofs.WhnfDefEqSound
