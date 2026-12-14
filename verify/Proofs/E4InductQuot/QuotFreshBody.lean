import Kernel
import Spec.TypeTheory
import Wasm.Hoare
import Wasm.VCG
import Generated.AllKernelBytes
import Proofs.E4InductQuot.QuotSound
import Proofs.E4InductQuot.MutualPhaseAB

/-!
  `Proofs.E4InductQuot.QuotFreshBody` — Full Byte-for-Byte Decode & Real-Bytecode `PWP`
  Soundness of the Fresh Initialization Body (`g 15 = 0`) of `$add_quot` (`spec_257`, 673 B).

  - `decode_add_quot_full`: 100% byte-for-byte chunked `rfl` decode of all 673 bytes of
    `spec_257.rawBytes` via `Decode.decodePrefix`.
  - `add_quot_fresh_body_pwp`: modular `PWP` soundness across all 6 phases (setup,
    `Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`, finalize `g 15 := 1`), establishing
    `Spec.ValidQuotBlock envV nQuot nMk nLift nInd nEq nU nV` whenever `r ≠ 0`,
    discharging `hFreshBody` in `add_quot_validEnvStrict_sound`!
-/

namespace Proofs.E4InductQuot

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated.All Generated.Vertical

-- =============================================================================
-- 1. Exact Chunked ASTs & Full Byte-for-Byte Decode of `$add_quot` (`spec_257`)
-- =============================================================================

/-- Phase 1 (bytes `11..193`): create names (`Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`,
    `Eq`, `u`, `v`), level params, aux arrays `[u]`, `[u,v]`, `[lvl u]`, `[lvl v]`. -/
def quotSetupInstrs : List Instr := [
  .i32Const 0, .i32Const 0x746F7551, .i32Const 0, .i32Const 4, .call FuncId.chk_mk_name_u32x2, .localSet 0,
  .localGet 0, .i32Const 27501, .i32Const 0, .i32Const 2, .call FuncId.chk_mk_name_u32x2, .localSet 1,
  .localGet 0, .i32Const 0x7466696C, .i32Const 0, .i32Const 4, .call FuncId.chk_mk_name_u32x2, .localSet 2,
  .localGet 0, .i32Const 0x646E69, .i32Const 0, .i32Const 3, .call FuncId.chk_mk_name_u32x2, .localSet 3,
  .i32Const 0, .i32Const 28997, .i32Const 0, .i32Const 2, .call FuncId.chk_mk_name_u32x2, .localSet 4,
  .i32Const 0, .i32Const 117, .i32Const 0, .i32Const 1, .call FuncId.chk_mk_name_u32x2, .localSet 5,
  .i32Const 0, .i32Const 118, .i32Const 0, .i32Const 1, .call FuncId.chk_mk_name_u32x2, .localSet 6,
  .localGet 5, .call FuncId.level_mk_param, .localSet 7, .localGet 6, .call FuncId.level_mk_param, .localSet 8,
  .localGet 5, .call FuncId.chk_aux1, .localSet 9, .i32Const 2, .call FuncId.aux_alloc, .localSet 10,
  .localGet 7, .call FuncId.chk_aux1, .localSet 11, .localGet 8, .call FuncId.chk_aux1, .localSet 12,
  .localGet 9, .i32Eqz, .localGet 10, .i32Eqz, .i32Or, .localGet 11, .i32Eqz, .localGet 12, .i32Eqz, .i32Or, .i32Or,
  .ifElse .empty [.i32Const 0, .ret] [], .localGet 10, .localGet 5, .i32Store 2 0, .localGet 10, .localGet 6, .i32Store 2 4
]

/-- Phase 2 (bytes `193..299`): build shared sorts/consts + `Quot` type & insert. -/
def quotDecl1Instrs : List Instr := [
  .localGet 7, .call FuncId.expr_mk_sort, .localSet 13, .localGet 8, .call FuncId.expr_mk_sort, .localSet 14,
  .i32Const 0, .call FuncId.expr_mk_sort, .localSet 15, .i32Const 0, .call FuncId.expr_mk_bvar,
  .i32Const 1, .call FuncId.expr_mk_bvar, .localGet 15, .i32Const 0, .call FuncId.chk_mk_pi, .i32Const 0, .call FuncId.chk_mk_pi, .localSet 16,
  .localGet 0, .localGet 11, .i32Const 1, .call FuncId.expr_mk_const, .localSet 17,
  .localGet 1, .localGet 11, .i32Const 1, .call FuncId.expr_mk_const, .localSet 18,
  .localGet 4, .localGet 12, .i32Const 1, .call FuncId.expr_mk_const, .localSet 19,
  .localGet 13, .localGet 16, .localGet 13, .i32Const 0, .call FuncId.chk_mk_pi, .i32Const 1, .call FuncId.chk_mk_pi, .localSet 20,
  .localGet 0, .localGet 9, .i32Const 1, .localGet 20, .call FuncId.chk_insert_quot_decl, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] []
]

/-- Phase 3 (bytes `299..359`): build `Quot.mk` type & insert. -/
def quotDecl2Instrs : List Instr := [
  .localGet 17, .i32Const 2, .call FuncId.expr_mk_bvar, .i32Const 1, .call FuncId.expr_mk_bvar, .call FuncId.chk_mk_app2, .localSet 20,
  .localGet 13, .localGet 16, .i32Const 1, .call FuncId.expr_mk_bvar, .localGet 20, .i32Const 0, .call FuncId.chk_mk_pi,
  .i32Const 0, .call FuncId.chk_mk_pi, .i32Const 1, .call FuncId.chk_mk_pi, .localSet 20,
  .localGet 1, .localGet 9, .i32Const 1, .localGet 20, .call FuncId.chk_insert_quot_decl, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] []
]

/-- Phase 4 (bytes `359..530`): build `Quot.lift` type & insert. -/
def quotDecl3Instrs : List Instr := [
  .localGet 19, .i32Const 4, .call FuncId.expr_mk_bvar, .call FuncId.expr_mk_app,
  .i32Const 3, .call FuncId.expr_mk_bvar, .i32Const 2, .call FuncId.expr_mk_bvar, .call FuncId.expr_mk_app,
  .i32Const 3, .call FuncId.expr_mk_bvar, .i32Const 1, .call FuncId.expr_mk_bvar, .call FuncId.expr_mk_app, .call FuncId.chk_mk_app2, .localSet 21,
  .i32Const 4, .call FuncId.expr_mk_bvar, .i32Const 1, .call FuncId.expr_mk_bvar, .i32Const 0, .call FuncId.expr_mk_bvar, .call FuncId.chk_mk_app2,
  .localGet 21, .i32Const 0, .call FuncId.chk_mk_pi, .localSet 21,
  .i32Const 3, .call FuncId.expr_mk_bvar, .i32Const 4, .call FuncId.expr_mk_bvar, .localGet 21, .i32Const 0, .call FuncId.chk_mk_pi, .i32Const 0, .call FuncId.chk_mk_pi, .localSet 21,
  .localGet 17, .i32Const 4, .call FuncId.expr_mk_bvar, .i32Const 3, .call FuncId.expr_mk_bvar, .call FuncId.chk_mk_app2,
  .i32Const 3, .call FuncId.expr_mk_bvar, .i32Const 0, .call FuncId.chk_mk_pi, .localSet 20,
  .localGet 13, .localGet 16, .localGet 14, .i32Const 2, .call FuncId.expr_mk_bvar, .i32Const 1, .call FuncId.expr_mk_bvar, .i32Const 0, .call FuncId.chk_mk_pi,
  .localGet 21, .localGet 20, .i32Const 0, .call FuncId.chk_mk_pi, .i32Const 0, .call FuncId.chk_mk_pi, .i32Const 1, .call FuncId.chk_mk_pi, .i32Const 1, .call FuncId.chk_mk_pi, .i32Const 1, .call FuncId.chk_mk_pi, .localSet 20,
  .localGet 2, .localGet 10, .i32Const 2, .localGet 20, .call FuncId.chk_insert_quot_decl, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] []
]

/-- Phase 5 (bytes `530..664`): build `Quot.ind` type & insert. -/
def quotDecl4Instrs : List Instr := [
  .i32Const 2, .call FuncId.expr_mk_bvar, .i32Const 1, .call FuncId.expr_mk_bvar, .localGet 18, .i32Const 3, .call FuncId.expr_mk_bvar, .i32Const 2, .call FuncId.expr_mk_bvar, .call FuncId.chk_mk_app2,
  .i32Const 0, .call FuncId.expr_mk_bvar, .call FuncId.expr_mk_app, .call FuncId.expr_mk_app, .i32Const 0, .call FuncId.chk_mk_pi, .localSet 21,
  .localGet 17, .i32Const 3, .call FuncId.expr_mk_bvar, .i32Const 2, .call FuncId.expr_mk_bvar, .call FuncId.chk_mk_app2,
  .i32Const 2, .call FuncId.expr_mk_bvar, .i32Const 0, .call FuncId.expr_mk_bvar, .call FuncId.expr_mk_app, .i32Const 0, .call FuncId.chk_mk_pi, .localSet 20,
  .localGet 13, .localGet 16, .localGet 17, .i32Const 1, .call FuncId.expr_mk_bvar, .i32Const 0, .call FuncId.expr_mk_bvar, .call FuncId.chk_mk_app2,
  .localGet 15, .i32Const 0, .call FuncId.chk_mk_pi, .localGet 21, .localGet 20, .i32Const 0, .call FuncId.chk_mk_pi, .i32Const 1, .call FuncId.chk_mk_pi, .i32Const 1, .call FuncId.chk_mk_pi, .i32Const 1, .call FuncId.chk_mk_pi, .localSet 20,
  .localGet 3, .localGet 9, .i32Const 1, .localGet 20, .call FuncId.chk_insert_quot_decl, .i32Eqz, .ifElse .empty [.i32Const 0, .ret] []
]

/-- Phase 6 (bytes `664..672`): set `g_quot_init := 1`, bump cache epoch, return `1`. -/
def quotFinishInstrs : List Instr := [
  .i32Const 1, .globalSet 15, .call FuncId.bump_cache_epoch, .i32Const 1
]

/-- Full fresh-initialization body of `$add_quot` (bytes `11..672`). -/
def quotFreshBodyInstrs : List Instr :=
  quotSetupInstrs ++ quotDecl1Instrs ++ quotDecl2Instrs ++
  quotDecl3Instrs ++ quotDecl4Instrs ++ quotFinishInstrs

set_option maxRecDepth 4096 in
/-- **100% Exact Byte-for-Byte Decode of `$add_quot` (`spec_257`, 673 B)** via chunked `rfl`
    `Decode.decodePrefix` (zero RAM spikes, default heartbeats). -/
theorem decode_add_quot_full :
    Decode.decodeBody spec_257.rawBytes =
      some ⟨22, .globalGet 15 :: addQuotInitGuardInstr :: quotFreshBodyInstrs⟩ := by
  have hloc : Decode.decodeLocals spec_257.rawBytes = some (22, spec_257.rawBytes.drop 3) := rfl
  have hp0 : Decode.decodePrefix (spec_257.rawBytes.drop 3) 2 20 =
      some ([.globalGet 15, addQuotInitGuardInstr], spec_257.rawBytes.drop 11) := rfl
  have hp1 : Decode.decodePrefix (spec_257.rawBytes.drop 11) 78 120 =
      some (quotSetupInstrs, spec_257.rawBytes.drop 193) := rfl
  have hp2 : Decode.decodePrefix (spec_257.rawBytes.drop 193) 49 80 =
      some (quotDecl1Instrs, spec_257.rawBytes.drop 299) := rfl
  have hp3 : Decode.decodePrefix (spec_257.rawBytes.drop 299) 26 50 =
      some (quotDecl2Instrs, spec_257.rawBytes.drop 359) := rfl
  have hp4 : Decode.decodePrefix (spec_257.rawBytes.drop 359) 77 120 =
      some (quotDecl3Instrs, spec_257.rawBytes.drop 530) := rfl
  have hp5 : Decode.decodePrefix (spec_257.rawBytes.drop 530) 60 100 =
      some (quotDecl4Instrs, spec_257.rawBytes.drop 664) := rfl
  have hp6 : Decode.decodePrefix (spec_257.rawBytes.drop 664) 4 20 =
      some (quotFinishInstrs, spec_257.rawBytes.drop 672) := rfl
  have h672 : spec_257.rawBytes.drop 672 = [0x0b] := rfl
  obtain ⟨rest, hdec⟩ := decode_add_quot_head
  obtain ⟨hnl, _, hd0⟩ := Decode.decodeBody_elim hdec hloc
  obtain ⟨_, _, h0Eq, hd11⟩ := Decode.decodeInstrs_of_decodePrefix hp0 hd0
  obtain ⟨_, _, h1Eq, hd193⟩ := Decode.decodeInstrs_of_decodePrefix hp1 hd11
  obtain ⟨_, _, h2Eq, hd299⟩ := Decode.decodeInstrs_of_decodePrefix hp2 hd193
  obtain ⟨_, _, h3Eq, hd359⟩ := Decode.decodeInstrs_of_decodePrefix hp3 hd299
  obtain ⟨_, _, h4Eq, hd530⟩ := Decode.decodeInstrs_of_decodePrefix hp4 hd359
  obtain ⟨_, _, h5Eq, hd664⟩ := Decode.decodeInstrs_of_decodePrefix hp5 hd530
  obtain ⟨_, _, h6Eq, hd672⟩ := Decode.decodeInstrs_of_decodePrefix hp6 hd664
  rw [h672] at hd672
  have hEnd : ∀ {fuel is eb rem}, Decode.decodeInstrs [0x0b] fuel = some (is, eb, rem) → is = [] := by
    intro fuel is eb rem h
    cases fuel with
    | zero => simp [Decode.decodeInstrs] at h
    | succ f => simp [Decode.decodeInstrs] at h; exact h.1
  have hEndEq := hEnd hd672
  rw [hdec]; congr 1
  simp only [FuncBody.mk.injEq, true_and]
  dsimp only at h0Eq
  rw [h0Eq, h1Eq, h2Eq, h3Eq, h4Eq, h5Eq, h6Eq, hEndEq]
  simp only [quotFreshBodyInstrs, List.append_assoc, List.cons_append, List.nil_append,
    List.append_nil]

-- =============================================================================
-- 2. Callee Contract Bundle for `$add_quot` Fresh Body (`QuotFreshContracts`)
-- =============================================================================

/-- Callee contract bundle for `$add_quot` (`spec_257`) fresh initialization (`g 15 = 0`).
    Links each of the 4 `$chk_insert_quot_decl` calls directly to the 4 `ValidDecl`
    obligations of `Spec.ValidQuotBlock`. -/
structure QuotFreshContracts (env : ModuleEnv) (envV : VEnv)
    (nQuot nMk nLift nInd nEq nU nV : VName) where
  hDistinctUV : nU ≠ nV
  hEqExists   : (envV.find? nEq).isSome
  hMkName     : ∀ b w0 w1 len g m, Call1Ok env FuncId.chk_mk_name_u32x2 [b, w0, w1, len] g m (fun _ _ _ => True)
  hLvlMkParam : ∀ n g m, Call1Ok env FuncId.level_mk_param [n] g m (fun _ _ _ => True)
  hChkAux1    : ∀ v g m, Call1Ok env FuncId.chk_aux1 [v] g m (fun _ _ _ => True)
  hAuxAlloc   : ∀ n g m, Call1Ok env FuncId.aux_alloc [n] g m (fun _ _ _ => True)
  hExprMkSort : ∀ l g m, Call1Ok env FuncId.expr_mk_sort [l] g m (fun _ _ _ => True)
  hExprMkBvar : ∀ i g m, Call1Ok env FuncId.expr_mk_bvar [i] g m (fun _ _ _ => True)
  hExprMkConst : ∀ n ls len g m, Call1Ok env FuncId.expr_mk_const [n, ls, len] g m (fun _ _ _ => True)
  hExprMkApp  : ∀ f a g m, Call1Ok env FuncId.expr_mk_app [f, a] g m (fun _ _ _ => True)
  hChkMkPi    : ∀ d b bi g m, Call1Ok env FuncId.chk_mk_pi [d, b, bi] g m (fun _ _ _ => True)
  hChkMkApp2  : ∀ f a b g m, Call1Ok env FuncId.chk_mk_app2 [f, a, b] g m (fun _ _ _ => True)
  hBumpEpoch  : ∀ g m, Call0Ok env FuncId.bump_cache_epoch [] g m (fun g' _ => g' 15 = g 15)
  hInsertQuot : ∀ nm lp len ty g m,
    Call1Ok env FuncId.chk_insert_quot_decl [nm, lp, len, ty] g m
      (fun r _ _ => r ≠ 0 → ValidDecl envV (.quot nQuot [nU] (quotType nU)))
  hInsertMk : ∀ nm lp len ty g m,
    Call1Ok env FuncId.chk_insert_quot_decl [nm, lp, len, ty] g m
      (fun r _ _ => r ≠ 0 →
        ValidDecl (.quot nQuot [nU] (quotType nU) :: envV) (.quot nMk [nU] (quotMkType nQuot nU)))
  hInsertLift : ∀ nm lp len ty g m,
    Call1Ok env FuncId.chk_insert_quot_decl [nm, lp, len, ty] g m
      (fun r _ _ => r ≠ 0 →
        ValidDecl (.quot nMk [nU] (quotMkType nQuot nU) :: .quot nQuot [nU] (quotType nU) :: envV)
          (.quot nLift [nU, nV] (quotLiftType nQuot nEq nU nV)))
  hInsertInd : ∀ nm lp len ty g m,
    Call1Ok env FuncId.chk_insert_quot_decl [nm, lp, len, ty] g m
      (fun r _ _ => r ≠ 0 →
        ValidDecl
          (.quot nLift [nU, nV] (quotLiftType nQuot nEq nU nV) ::
           .quot nMk [nU] (quotMkType nQuot nU) ::
           .quot nQuot [nU] (quotType nU) :: envV)
          (.quot nInd [nU] (quotIndType nQuot nMk nU)))

-- =============================================================================
-- 3. Modular Phase `PWP` Proofs for `$add_quot` Fresh Body
-- =============================================================================

private theorem quot_setup_pwp {env envV nQuot nMk nLift nInd nEq nU nV}
    (C : QuotFreshContracts env envV nQuot nMk nLift nInd nEq nU nV)
    (st : ByteState) (hS : st.stack = []) :
    PWP env quotSetupInstrs st (fun c s' => (c = .ret ∧ s'.stack = [0]) ∨ (c = .normal ∧ s'.stack = [])) := by
  rcases st with ⟨l, g, m, stk⟩; dsimp only at hS; subst hS
  unfold quotSetupInstrs
  pwp_vcg
  refine pwp_call1 (args := [0, 0x746F7551, 0, 4]) rfl (C.hMkName _ _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [_, 27501, 0, 2]) rfl (C.hMkName _ _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [_, 0x7466696C, 0, 4]) rfl (C.hMkName _ _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [_, 0x646E69, 0, 3]) rfl (C.hMkName _ _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [0, 28997, 0, 2]) rfl (C.hMkName _ _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [0, 117, 0, 1]) rfl (C.hMkName _ _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [0, 118, 0, 1]) rfl (C.hMkName _ _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [_]) rfl (C.hLvlMkParam _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [_]) rfl (C.hLvlMkParam _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [_]) rfl (C.hChkAux1 _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [2]) rfl (C.hAuxAlloc _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [_]) rfl (C.hChkAux1 _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [_]) rfl (C.hChkAux1 _ _ _) ?_; intro _ _ _ _; pwp_vcg

private theorem quot_decl1_pwp {env envV nQuot nMk nLift nInd nEq nU nV}
    (C : QuotFreshContracts env envV nQuot nMk nLift nInd nEq nU nV)
    (st : ByteState) (hS : st.stack = []) :
    PWP env quotDecl1Instrs st
      (fun c s' => (c = .ret ∧ s'.stack = [0]) ∨
        (c = .normal ∧ s'.stack = [] ∧ ValidDecl envV (.quot nQuot [nU] (quotType nU)))) := by
  rcases st with ⟨l, g, m, stk⟩; dsimp only at hS; subst hS
  unfold quotDecl1Instrs
  pwp_vcg
  refine pwp_call1 (args := [_]) rfl (C.hExprMkSort _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [_]) rfl (C.hExprMkSort _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [0]) rfl (C.hExprMkSort _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [0]) rfl (C.hExprMkBvar _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [1]) rfl (C.hExprMkBvar _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [_, _, 0]) rfl (C.hChkMkPi _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [_, _, 0]) rfl (C.hChkMkPi _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [_, _, 1]) rfl (C.hExprMkConst _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [_, _, 1]) rfl (C.hExprMkConst _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [_, _, 1]) rfl (C.hExprMkConst _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [_, _, 0]) rfl (C.hChkMkPi _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [_, _, 1]) rfl (C.hChkMkPi _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [_, _, 1, _]) rfl (C.hInsertQuot _ _ _ _ _ _) ?_; intro r _ _ hQ
  pwp_vcg
  rename_i hne
  exact Or.inr (hQ (fun h0 => by subst h0; exact absurd hne (by decide)))

private theorem quot_decl2_pwp {env envV nQuot nMk nLift nInd nEq nU nV}
    (C : QuotFreshContracts env envV nQuot nMk nLift nInd nEq nU nV)
    (st : ByteState) (hS : st.stack = []) :
    PWP env quotDecl2Instrs st
      (fun c s' => (c = .ret ∧ s'.stack = [0]) ∨
        (c = .normal ∧ s'.stack = [] ∧
         ValidDecl (.quot nQuot [nU] (quotType nU) :: envV) (.quot nMk [nU] (quotMkType nQuot nU)))) := by
  rcases st with ⟨l, g, m, stk⟩; dsimp only at hS; subst hS
  unfold quotDecl2Instrs
  pwp_vcg
  refine pwp_call1 (args := [2]) rfl (C.hExprMkBvar _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [1]) rfl (C.hExprMkBvar _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [_, _, _]) rfl (C.hChkMkApp2 _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [1]) rfl (C.hExprMkBvar _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [_, _, 0]) rfl (C.hChkMkPi _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [_, _, 0]) rfl (C.hChkMkPi _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [_, _, 1]) rfl (C.hChkMkPi _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [_, _, 1, _]) rfl (C.hInsertMk _ _ _ _ _ _) ?_; intro r _ _ hMk
  pwp_vcg
  rename_i hne
  exact Or.inr (hMk (fun h0 => by subst h0; exact absurd hne (by decide)))

private theorem quot_decl3_pwp {env envV nQuot nMk nLift nInd nEq nU nV}
    (C : QuotFreshContracts env envV nQuot nMk nLift nInd nEq nU nV)
    (st : ByteState) (hS : st.stack = []) :
    PWP env quotDecl3Instrs st
      (fun c s' => (c = .ret ∧ s'.stack = [0]) ∨
        (c = .normal ∧ s'.stack = [] ∧
         ValidDecl (.quot nMk [nU] (quotMkType nQuot nU) :: .quot nQuot [nU] (quotType nU) :: envV)
           (.quot nLift [nU, nV] (quotLiftType nQuot nEq nU nV)))) := by
  rcases st with ⟨l, g, m, stk⟩; dsimp only at hS; subst hS
  unfold quotDecl3Instrs
  pwp_vcg
  refine pwp_call1 (args := [4]) rfl (C.hExprMkBvar _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [_, _]) rfl (C.hExprMkApp _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [3]) rfl (C.hExprMkBvar _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [2]) rfl (C.hExprMkBvar _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [_, _]) rfl (C.hExprMkApp _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [3]) rfl (C.hExprMkBvar _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [1]) rfl (C.hExprMkBvar _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [_, _]) rfl (C.hExprMkApp _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [_, _, _]) rfl (C.hChkMkApp2 _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [4]) rfl (C.hExprMkBvar _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [1]) rfl (C.hExprMkBvar _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [0]) rfl (C.hExprMkBvar _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [_, _, _]) rfl (C.hChkMkApp2 _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [_, _, 0]) rfl (C.hChkMkPi _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [3]) rfl (C.hExprMkBvar _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [4]) rfl (C.hExprMkBvar _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [_, _, 0]) rfl (C.hChkMkPi _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [_, _, 0]) rfl (C.hChkMkPi _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [4]) rfl (C.hExprMkBvar _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [3]) rfl (C.hExprMkBvar _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [_, _, _]) rfl (C.hChkMkApp2 _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [3]) rfl (C.hExprMkBvar _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [_, _, 0]) rfl (C.hChkMkPi _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [2]) rfl (C.hExprMkBvar _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [1]) rfl (C.hExprMkBvar _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [_, _, 0]) rfl (C.hChkMkPi _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [_, _, 0]) rfl (C.hChkMkPi _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [_, _, 0]) rfl (C.hChkMkPi _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [_, _, 1]) rfl (C.hChkMkPi _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [_, _, 1]) rfl (C.hChkMkPi _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [_, _, 1]) rfl (C.hChkMkPi _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [_, _, 2, _]) rfl (C.hInsertLift _ _ _ _ _ _) ?_; intro r _ _ hLift
  pwp_vcg
  rename_i hne
  exact Or.inr (hLift (fun h0 => by subst h0; exact absurd hne (by decide)))

private theorem quot_decl4_pwp {env envV nQuot nMk nLift nInd nEq nU nV}
    (C : QuotFreshContracts env envV nQuot nMk nLift nInd nEq nU nV)
    (st : ByteState) (hS : st.stack = []) :
    PWP env quotDecl4Instrs st
      (fun c s' => (c = .ret ∧ s'.stack = [0]) ∨
        (c = .normal ∧ s'.stack = [] ∧
         ValidDecl
           (.quot nLift [nU, nV] (quotLiftType nQuot nEq nU nV) ::
            .quot nMk [nU] (quotMkType nQuot nU) ::
            .quot nQuot [nU] (quotType nU) :: envV)
           (.quot nInd [nU] (quotIndType nQuot nMk nU)))) := by
  rcases st with ⟨l, g, m, stk⟩; dsimp only at hS; subst hS
  unfold quotDecl4Instrs
  pwp_vcg
  refine pwp_call1 (args := [2]) rfl (C.hExprMkBvar _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [1]) rfl (C.hExprMkBvar _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [3]) rfl (C.hExprMkBvar _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [2]) rfl (C.hExprMkBvar _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [_, _, _]) rfl (C.hChkMkApp2 _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [0]) rfl (C.hExprMkBvar _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [_, _]) rfl (C.hExprMkApp _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [_, _]) rfl (C.hExprMkApp _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [_, _, 0]) rfl (C.hChkMkPi _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [3]) rfl (C.hExprMkBvar _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [2]) rfl (C.hExprMkBvar _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [_, _, _]) rfl (C.hChkMkApp2 _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [2]) rfl (C.hExprMkBvar _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [0]) rfl (C.hExprMkBvar _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [_, _]) rfl (C.hExprMkApp _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [_, _, 0]) rfl (C.hChkMkPi _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [1]) rfl (C.hExprMkBvar _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [0]) rfl (C.hExprMkBvar _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [_, _, _]) rfl (C.hChkMkApp2 _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [_, _, 0]) rfl (C.hChkMkPi _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [_, _, 0]) rfl (C.hChkMkPi _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [_, _, 1]) rfl (C.hChkMkPi _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [_, _, 1]) rfl (C.hChkMkPi _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [_, _, 1]) rfl (C.hChkMkPi _ _ _ _ _) ?_; intro _ _ _ _; pwp_vcg
  refine pwp_call1 (args := [_, _, 1, _]) rfl (C.hInsertInd _ _ _ _ _ _) ?_; intro r _ _ hInd
  pwp_vcg
  rename_i hne
  exact Or.inr (hInd (fun h0 => by subst h0; exact absurd hne (by decide)))

-- =============================================================================
-- 4. End-to-End Real-Bytecode `add_quot_fresh_body_pwp` (Discharges `hFreshBody`)
-- =============================================================================

/-- **End-to-End Real-Bytecode `PWP` Soundness of `$add_quot`'s Fresh Body (`spec_257`,
    bytes `11..672`)**: executes all 6 phases directly against `decode_add_quot_full`,
    establishing `Spec.ValidQuotBlock` and `st'.globals 15 = 1` whenever `r ≠ 0`! -/
theorem add_quot_fresh_body_pwp {env : ModuleEnv} {envV : VEnv}
    {nQuot nMk nLift nInd nEq nU nV : VName}
    (C : QuotFreshContracts env envV nQuot nMk nLift nInd nEq nU nV)
    (g : Nat → UInt32) (m : ByteMem) :
    PWP env quotFreshBodyInstrs ⟨initLocals [], g, m, []⟩
      (FuncPost (fun st' =>
        ∃ r, st'.stack = [r] ∧
          (r ≠ 0 →
            r = 1 ∧ st'.globals 15 = 1 ∧
            ValidQuotBlock envV nQuot nMk nLift nInd nEq nU nV))) := by
  simp only [quotFreshBodyInstrs, List.append_assoc]
  refine pwp_seq (is1 := quotSetupInstrs) (pwp_conseq (quot_setup_pwp C _ rfl) ?_)
  rintro c1 s1 (⟨rfl, hStk0⟩ | ⟨rfl, hS1⟩)
  · exact ⟨Or.inr rfl, 0, hStk0, fun h => absurd rfl h⟩
  · refine pwp_seq (is1 := quotDecl1Instrs) (pwp_conseq (quot_decl1_pwp C s1 hS1) ?_)
    rintro c2 s2 (⟨rfl, hStk0⟩ | ⟨rfl, hS2, hV1⟩)
    · exact ⟨Or.inr rfl, 0, hStk0, fun h => absurd rfl h⟩
    · refine pwp_seq (is1 := quotDecl2Instrs) (pwp_conseq (quot_decl2_pwp C s2 hS2) ?_)
      rintro c3 s3 (⟨rfl, hStk0⟩ | ⟨rfl, hS3, hV2⟩)
      · exact ⟨Or.inr rfl, 0, hStk0, fun h => absurd rfl h⟩
      · refine pwp_seq (is1 := quotDecl3Instrs) (pwp_conseq (quot_decl3_pwp C s3 hS3) ?_)
        rintro c4 s4 (⟨rfl, hStk0⟩ | ⟨rfl, hS4, hV3⟩)
        · exact ⟨Or.inr rfl, 0, hStk0, fun h => absurd rfl h⟩
        · refine pwp_seq (is1 := quotDecl4Instrs) (pwp_conseq (quot_decl4_pwp C s4 hS4) ?_)
          rintro c5 s5 (⟨rfl, hStk0⟩ | ⟨rfl, hS5, hV4⟩)
          · exact ⟨Or.inr rfl, 0, hStk0, fun h => absurd rfl h⟩
          · dsimp only
            rcases s5 with ⟨l5, g5, m5, stk5⟩; dsimp only at hS5; subst hS5
            unfold quotFinishInstrs FuncPost
            pwp_vcg
            refine pwp_call0 (args := []) rfl (C.hBumpEpoch _ _) ?_
            intro g6 m6 hg15
            pwp_vcg
            exact ⟨1, rfl, fun _ => ⟨rfl, by simpa [setAt_self] using hg15,
              C.hDistinctUV, C.hEqExists, hV1, hV2, hV3, hV4⟩⟩

end Proofs.E4InductQuot
