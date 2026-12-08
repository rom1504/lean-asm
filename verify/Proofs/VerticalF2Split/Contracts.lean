import Proofs.DeclAlloc
import Proofs.VerticalF2Split.Env

namespace VerticalSoundnessF2

open Wasm Kernel Spec Generated.Vertical Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalF2
open Proofs.DeclAlloc (WhnfFastPath chk_decl_alloc_sound whnf_eval_fast_sound)

-- =============================================================================
-- 4. Typed Contracts for the ONLY 2 `Wasm.Decode`-Blocked Leaf Callees (`192`, `225`)
-- =============================================================================

/--
  Operational soundness contract for `$whnf_eval` (func 192) on the F2/F3 WHNF fast-path
  (`WhnfFastPath`), now **DISCHARGED** directly from real 2,798-byte `rawBody_whnf_eval`
  over `ByteMem` by `whnf_eval_contract_discharged` (ZERO unproven callee hypotheses!).
-/
def WhnfEvalContract (envM : ModuleEnv) : Prop :=
  (∀ spec, envM 183 = some spec → spec.numParams = 2 ∧ spec.numResults = 1) ∧
  (∀ (f : Nat) (m : ByteMem) (g : Nat → UInt32) (env : VEnv) (lctx : VLctx)
    (A : ArenaValid m g env lctx) (e w : UInt32) (spec : FuncSpec) (body : FuncBody)
    (cc : Control) (st' : ByteState),
    envM 183 = some spec →
    Decode.decodeBody spec.rawBytes = some body →
    A.exprValid e →
    WhnfFastPath (A.denoteExpr e) →
    byteEvalInstrs envM f body.instrs
      { locals := initLocals [e, 1], globals := g, mem := m, stack := [] } = .ok cc st' →
    takeResults spec.numResults st'.stack = some [w] →
    w ≠ 0 →
    st'.globals = g ∧
    memAgreeOn m st'.mem 0x2C 0x35000000 ∧
    memAgreeOn m st'.mem 0x35201800 0x35202000 ∧
    (∃ A' : ArenaValid st'.mem st'.globals env lctx,
      A'.exprValid = A.exprValid ∧ A'.denoteExpr = A.denoteExpr ∧
      A'.lvlValid = A.lvlValid ∧ A'.denoteLevel = A.denoteLevel) ∧
    A.exprValid w ∧
    Spec.IsDefEq env lctx (A.denoteExpr e) (A.denoteExpr w))

/--
  **DISCHARGED**: Real 2,798-byte Wasm32 `$whnf_eval` (func 192) in `verticalEnv`
  satisfies `WhnfEvalContract` over `ByteMem` with ZERO unproven callee hypotheses!
-/
theorem whnf_eval_contract_discharged : WhnfEvalContract verticalEnv := by
  refine ⟨fun spec hsp => ?_, fun f m g env lctx A e w spec body cc st' hsp hdec heV hfast hev htake _ => ?_⟩
  · have h192 : verticalEnv 183 = some { numParams := 2, numResults := 1, rawBytes := rawBody_whnf_eval } := rfl
    rw [h192] at hsp; cases hsp; exact ⟨rfl, rfl⟩
  · have h123 : verticalEnv 123 = some { numParams := 1, numResults := 1, rawBytes := rawBody_r2_expr_tag } := rfl
    have h192 : verticalEnv 183 = some { numParams := 2, numResults := 1, rawBytes := rawBody_whnf_eval } := rfl
    obtain ⟨_, hg, _, hmag1, hmag2, hA', hwV, hdeq⟩ :=
      whnf_eval_fast_sound h123 h192 A hsp hdec heV hfast hev htake
    exact ⟨hg, hmag1, hmag2, hA', hwV, hdeq⟩

/--
  Operational contract for `$chk_decl_alloc` (func 225), now **DISCHARGED** directly from
  real 69-byte `rawBody_chk_decl_alloc` over `ByteMem` via `wasm_vcg` by
  `chk_decl_alloc_contract_discharged` (ZERO unproven callee hypotheses!).
-/
def DeclAllocContract (envM : ModuleEnv) : Prop :=
  (∀ spec, envM 216 = some spec → spec.numParams = 0 ∧ spec.numResults = 1) ∧
  (∀ (f : Nat) (m : ByteMem) (g : Nat → UInt32) (spec : FuncSpec) (body : FuncBody)
    (cc : Control) (st' : ByteState) (did : UInt32),
    envM 216 = some spec →
    Decode.decodeBody spec.rawBytes = some body →
    Kernel.memSizeBytes ≤ m.sizeBytes →
    (1 < (g 5).toNat ∨ g 40 = 65535) →
    byteEvalInstrs envM f body.instrs
      { locals := initLocals [], globals := g, mem := m, stack := [] } = .ok cc st' →
    takeResults spec.numResults st'.stack = some [did] →
    did ≠ 0 →
    did = g 5 ∧
    did.toNat < declMaxEntries ∧
    st'.globals = setAt g 5 (did + 1) ∧
    st'.mem.sizeBytes = m.sizeBytes ∧
    (∀ a : UInt32, a.toNat < (declAddr did).toNat ∨ (declAddr did).toNat + 64 ≤ a.toNat →
      st'.mem.read8 a = m.read8 a))

/--
  **DISCHARGED**: Real 69-byte Wasm32 `$chk_decl_alloc` (func 225, `memory.fill`) in `verticalEnv`
  satisfies `DeclAllocContract` over `ByteMem` with ZERO unproven callee hypotheses!
-/
theorem chk_decl_alloc_contract_discharged : DeclAllocContract verticalEnv := by
  refine ⟨fun spec hsp => ?_, fun f m g spec body cc st' did hsp hdec hsz hgInit hev htake hne0 => ?_⟩
  · have h225 : verticalEnv 216 = some { numParams := 0, numResults := 1, rawBytes := rawBody_chk_decl_alloc } := rfl
    rw [h225] at hsp; cases hsp; exact ⟨rfl, rfl⟩
  · have h4 : verticalEnv 4 = some { numParams := 3, numResults := 0, rawBytes := rawBody_set_error } := rfl
    have h222 : verticalEnv 213 = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_decl_addr } := rfl
    have h225 : verticalEnv 216 = some { numParams := 0, numResults := 1, rawBytes := rawBody_chk_decl_alloc } := rfl
    exact chk_decl_alloc_sound h4 h222 h225 hsp hdec hsz hgInit hev htake hne0


end VerticalSoundnessF2
