import Proofs.Completeness.WorkStackB

/-!
  `Proofs.Completeness.FusedDeclPairComplete` — Real-Bytecode Fused `(Lam, ForallE)` Loop
  Completeness in `$chk_verify_decl_pair` (`spec_247`, 391 bytes) on `Generated.All.allKernelEnv`
  under `ArenaBudget` + `ArenaMono` + `CompleteState`.

  Handles top-level `def` (`reqProp = 0`) and `thm` (`reqProp = 1`, `u = .zero`) lambda
  definitions without allocating intermediate Pi/Lam types, covering both the pointer-identical
  domain fast path (`v_dom = orig_t_dom`) and the distinct-domain DefEq path (`v_dom ≠ orig_t_dom`).
-/

namespace Proofs.Completeness

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated.Vertical Generated.All Generated.Decoded
open Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf Proofs.VerticalMid
open VerticalSoundness Proofs.VerticalF2 VerticalSoundnessF2
open Proofs.VerticalF3 VerticalSoundnessF3 Proofs.DeclAlloc Proofs.ArenaAlloc Proofs.InitValid
-- 1. Exact Full Decode of 391-Byte `$chk_verify_decl_pair` (`spec_247`)
/-- Full Wasm32 instruction body of `$chk_verify_decl_pair` (func idx 247, 391 bytes). -/
def chkVerifyDeclPairInstrs : List Instr :=
  chkVerifyDeclPairPrefix ++ [
    .globalGet 10, .localSet 3, .localGet 3, .localGet 8, .i32Const 2, .i32Shl, .i32Add, .i32Const 0x3BFFFFF0, .i32GtU,
    .ifElse .empty [.i32Const 13, .localGet 0, .localGet 8, .call FuncId.set_error, .i32Const 0, .ret] [],
    .localGet 3, .localGet 8, .i32Const 2, .i32Shl, .i32Add, .globalSet 10, .globalGet 6, .localSet 4, .call FuncId.r2_lctx_save, .localSet 5,
    .block .empty [
      .localGet 0, .localSet 6, .localGet 1, .localSet 7, .i32Const 0, .localSet 9,
      .block .empty [.loop .empty [
        .localGet 9, .localGet 8, .i32GeU, .brIf 1, .localGet 6, .call FuncId.chk_expr_b, .localSet 10,
        .localGet 7, .call FuncId.chk_expr_b, .localSet 12,
        .localGet 12, .localGet 3, .localGet 9, .call FuncId.chk_inst_if_loose, .localSet 11,
        .localGet 11, .i32Eqz, .brIf 2, .localGet 11, .call FuncId.chk_infer_sort, .i32Const 0, .i32LtS, .brIf 2,
        .localGet 10, .localGet 12, .i32Ne,
        .ifElse .empty [
          .localGet 10, .localGet 3, .localGet 9, .call FuncId.chk_inst_if_loose, .localSet 10, .localGet 10, .i32Eqz, .brIf 3,
          .localGet 10, .call FuncId.chk_infer_sort, .i32Const 0, .i32LtS, .brIf 3,
          .localGet 10, .localGet 11, .call FuncId.chk_require_def_eq_types, .i32Eqz, .brIf 3] [],
        .localGet 7, .call FuncId.chk_expr_a, .localGet 11, .i32Const 0, .localGet 7, .call FuncId.chk_expr_d, .call FuncId.r2_lctx_push, .localSet 14,
        .localGet 14, .i32Eqz, .brIf 2, .localGet 3, .localGet 9, .i32Const 2, .i32Shl, .i32Add, .localGet 14, .call FuncId.expr_mk_fvar, .i32Store 2 0,
        .localGet 6, .call FuncId.chk_expr_c, .localSet 6, .localGet 7, .call FuncId.chk_expr_c, .localSet 7,
        .localGet 9, .i32Const 1, .i32Add, .localSet 9, .br 0]],
      .localGet 7, .localGet 3, .localGet 8, .call FuncId.chk_inst_if_loose, .localSet 7, .localGet 7, .i32Eqz, .brIf 0,
      .localGet 7, .call FuncId.chk_infer_sort, .localSet 13, .localGet 13, .i32Const 0, .i32LtS, .brIf 0,
      .localGet 2, .localGet 13, .call FuncId.level_is_zero, .i32Eqz, .i32And,
      .ifElse .empty [.i32Const 3, .localGet 1, .localGet 13, .call FuncId.set_error, .br 1] [],
      .localGet 6, .localGet 3, .localGet 8, .call FuncId.chk_inst_if_loose, .localSet 6, .localGet 6, .i32Eqz, .brIf 0,
      .localGet 6, .localGet 7, .call FuncId.chk_check_type, .i32Eqz, .brIf 0,
      .localGet 4, .localGet 5, .localGet 3, .call FuncId.chk_lctx_cleanup, .i32Const 1, .ret],
    .localGet 4, .localGet 5, .localGet 3, .call FuncId.chk_lctx_cleanup, .i32Const 0]

set_option maxRecDepth 16384 in
theorem decode_chk_verify_decl_pair_full :
    Decode.decodeBody rawBody_chk_verify_decl_pair = some ⟨12, chkVerifyDeclPairInstrs⟩ := rfl

-- 2. `$chk_count_lam_forall` (n = 1) Real-Bytecode Triple

/-- Real-bytecode triple for `$chk_count_lam_forall` returning `[1]` on a single
    `(Lam, ForallE)` pair whose bodies are not a `(Lam, ForallE)` pair (zero writes). -/
theorem chk_count_lam_forall_one_triple
    {envM : ModuleEnv} (hsub : SubVerticalNonTyping envM)
    {m g env lctx} (A : ArenaValid m g env lctx) {valE typeE : UInt32}
    (hvV : A.exprValid valE) (htV : A.exprValid typeE)
    (hvLam : m.read32 (exprAddr valE) = 5) (htForall : m.read32 (exprAddr typeE) = 6)
    (hvbV : A.exprValid (m.read32 (exprAddr valE + 12)))
    (htbV : A.exprValid (m.read32 (exprAddr typeE + 12)))
    (hBodyNotPair : m.read32 (exprAddr (m.read32 (exprAddr valE + 12))) ≠ 5 ∨
      m.read32 (exprAddr (m.read32 (exprAddr typeE + 12))) ≠ 6) :
    WasmTriple envM (fun st => st = ⟨initLocals [valE, typeE], g, m, []⟩) chkCountLamForallInstrs
      (FuncPost (fun st' => st'.stack = [1] ∧ st'.globals = g ∧ st'.mem = m)) := by
  have h206 : envM FuncId.chk_expr_tag = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_tag } := hsub.get (by decide) rfl
  have h209 : envM FuncId.chk_expr_c = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_c } := hsub.get (by decide) rfl
  rintro _ rfl; unfold chkCountLamForallInstrs chkCountLamForallLoop FuncPost
  let vb := m.read32 (exprAddr valE + 12); let tb := m.read32 (exprAddr typeE + 12)
  let Inv : ByteState → Prop := fun s =>
    s = ⟨initLocals [valE, typeE], g, m, []⟩ ∨
    (s.globals = g ∧ s.mem = m ∧ s.stack = [] ∧ s.locals 0 = vb ∧ s.locals 1 = tb ∧ s.locals 2 = 1)
  let Meas : ByteState → Nat := fun s => if s.locals 2 = 0 then 1 else 0
  apply wp_block; refine wp_loop Inv Meas (Or.inl rfl) ?_
  intro k s ⟨hs, hmeas⟩
  rcases hs with rfl | ⟨hg, hm, hstk, hl0, hl1, hl2⟩
  · apply wp_localGet; wasm_norm
    refine wp_call h206 decode_chk_expr_tag (by rfl) (chk_expr_field_triple' A hvV 0 ⟨rfl, by decide⟩ _ rfl) ?_
    rintro st1 ⟨hstk1, hg1, hm1⟩; rw [hg1, hm1]; refine ⟨[5], by simp [hstk1, takeResults, hvLam], ?_⟩
    apply wp_i32Const; apply wp_i32Ne; apply wp_localGet; wasm_norm
    refine wp_call h206 decode_chk_expr_tag (by rfl) (chk_expr_field_triple' A htV 0 ⟨rfl, by decide⟩ _ rfl) ?_
    rintro st2 ⟨hstk2, hg2, hm2⟩; rw [hg2, hm2]; refine ⟨[6], by simp [hstk2, takeResults, htForall], ?_⟩
    apply wp_i32Const; apply wp_i32Ne; apply wp_i32Or; apply wp_brIf (fun h => by cases h); intro _
    apply wp_localGet; apply wp_i32Const; apply wp_i32Add; apply wp_localSet; apply wp_localGet; wasm_norm
    refine wp_call h209 decode_chk_expr_c (by rfl) (chk_expr_field_triple' A hvV 12 ⟨rfl, by decide⟩ _ rfl) ?_
    rintro st3 ⟨hstk3, hg3, hm3⟩; rw [hg3, hm3]; refine ⟨[vb], by simp [hstk3, takeResults, vb], ?_⟩
    apply wp_localSet; apply wp_localGet; wasm_norm
    refine wp_call h209 decode_chk_expr_c (by rfl) (chk_expr_field_triple' A htV 12 ⟨rfl, by decide⟩ _ rfl) ?_
    rintro st4 ⟨hstk4, hg4, hm4⟩; rw [hg4, hm4]; refine ⟨[tb], by simp [hstk4, takeResults, tb], ?_⟩
    apply wp_localSet; apply wp_br
    refine ⟨Or.inr ⟨rfl, rfl, rfl, by simp [setAt], by simp [setAt], by simp [setAt]⟩, ?_⟩
    dsimp only [Meas] at hmeas ⊢; simp [setAt, initLocals] at hmeas ⊢; omega
  · cases s with | mk sl sg sm ss =>
    dsimp only at hg hm hstk hl0 hl1 hl2; cases hg; cases hm; cases hstk
    apply wp_localGet; rw [hl0]
    refine wp_call h206 decode_chk_expr_tag (by rfl) (chk_expr_field_triple' A hvbV 0 ⟨rfl, by decide⟩ _ rfl) ?_
    rintro st1 ⟨hstk1, hg1, hm1⟩; rw [hg1, hm1]; refine ⟨[m.read32 (exprAddr vb + 0)], by simp [hstk1, takeResults, vb], ?_⟩
    apply wp_i32Const; apply wp_i32Ne; apply wp_localGet; rw [hl1]
    refine wp_call h206 decode_chk_expr_tag (by rfl) (chk_expr_field_triple' A htbV 0 ⟨rfl, by decide⟩ _ rfl) ?_
    rintro st2 ⟨hstk2, hg2, hm2⟩; rw [hg2, hm2]; refine ⟨[m.read32 (exprAddr tb + 0)], by simp [hstk2, takeResults, tb], ?_⟩
    apply wp_i32Const; apply wp_i32Ne; apply wp_i32Or
    have hcond : ((boolToU32 (m.read32 (exprAddr vb + 0) != 5) ||| boolToU32 (m.read32 (exprAddr tb + 0) != 6)) != 0) = true := by
      simp only [UInt32.add_zero]
      rcases hBodyNotPair with h | h
      · rw [show (m.read32 (exprAddr vb) != 5) = true by simp [bne_iff_ne]; exact h]; cases (m.read32 (exprAddr tb) != 6) <;> decide
      · rw [show (m.read32 (exprAddr tb) != 6) = true by simp [bne_iff_ne]; exact h]; cases (m.read32 (exprAddr vb) != 5) <;> decide
    apply wp_brIf
    · intro _; apply wp_localGet; rw [hl2]; apply wp_nil; exact ⟨Or.inl rfl, rfl, rfl, rfl⟩
    · intro h; rw [hcond] at h; cases h

-- 3. Fused `(Lam, ForallE)` Loop Completeness of `$chk_verify_decl_pair`

/-- Post-loop continuation contract for `$chk_verify_decl_pair` (`cur_t` inst + sort + `reqProp`,
    `cur_v` inst + `chk_check_type`, and `chk_lctx_cleanup`). -/
def FusedPostBody {m g env} {l2 e2 dRem : Nat}
    (S : CompleteState m g env) (valBody typeBody sp reqProp tok : UInt32)
    (gIn : Nat → UInt32) (mIn : ByteMem) : Prop :=
  WasmTriple allKernelEnv (fun st => st = ⟨initLocals [typeBody, sp, 1], gIn, mIn, []⟩)
    body_chk_inst_if_loose.instrs
    (FuncPost (fun stT => ∃ curT : UInt32, curT ≠ 0 ∧ stT.stack = [curT] ∧
      WasmTriple allKernelEnv (fun st => st = ⟨initLocals [curT], stT.globals, stT.mem, []⟩) chkInferSortInstrs
        (FuncPost (fun stS => ∃ lvl : UInt32, stS.stack = [lvl] ∧ ¬(toInt32 lvl < 0) ∧ (reqProp = 0 ∨ lvl = 0) ∧
          WasmTriple allKernelEnv (fun st => st = ⟨initLocals [valBody, sp, 1], stS.globals, stS.mem, []⟩)
            body_chk_inst_if_loose.instrs
            (FuncPost (fun stV => ∃ curV : UInt32, curV ≠ 0 ∧ stV.stack = [curV] ∧
              ∃ bodyC : FuncBody, Decode.decodeBody rawBody_chk_check_type = some bodyC ∧
              WasmTriple allKernelEnv (fun st => st = ⟨initLocals [curV, curT], stV.globals, stV.mem, []⟩) bodyC.instrs
                (FuncPost (fun stC => ∃ ok : UInt32, ok ≠ 0 ∧ stC.stack = [ok] ∧
                  WasmTriple allKernelEnv (fun st => st = ⟨initLocals [0, tok, sp], stC.globals, stC.mem, []⟩)
                    body_chk_lctx_cleanup.instrs
                    (FuncPost (fun stCl => stCl.stack = [] ∧ ArenaBudget stCl.mem stCl.globals l2 e2 dRem ∧
                      ∃ S2 : CompleteState stCl.mem stCl.globals env, ArenaMono S.f3.arena S2.f3.arena))))))))))

/-- Post-domain-check continuation contract (`r2_lctx_push`, `expr_mk_fvar`, Work Stack B store,
    and `FusedPostBody`). -/
def FusedAfterDom {m g env} {l2 e2 dRem : Nat}
    (S : CompleteState m g env) (valE typeE reqProp tok : UInt32) (gD : Nat → UInt32) (mD : ByteMem) : Prop :=
  let sp := g 10; let tDom := m.read32 (exprAddr typeE + 8)
  let tNm := m.read32 (exprAddr typeE + 4); let tBi := m.read32 (exprAddr typeE + 16)
  let valBody := m.read32 (exprAddr valE + 12); let typeBody := m.read32 (exprAddr typeE + 12)
  ∃ AD : ArenaValid mD gD env [], ArenaMono S.f3.arena AD ∧
  mD.read32 (exprAddr typeE + 4) = tNm ∧ mD.read32 (exprAddr typeE + 16) = tBi ∧
  mD.read32 (exprAddr valE + 12) = valBody ∧ mD.read32 (exprAddr typeE + 12) = typeBody ∧
  ∃ bodyP : FuncBody, allKernelEnv FuncId.r2_lctx_push = some { numParams := 4, numResults := 1, rawBytes := spec_111.rawBytes } ∧
  Decode.decodeBody spec_111.rawBytes = some bodyP ∧
  WasmTriple allKernelEnv (fun st => st = ⟨initLocals [tNm, tDom, 0, tBi], gD, mD, []⟩) bodyP.instrs
    (FuncPost (fun stP => ∃ fid : UInt32, fid ≠ 0 ∧ stP.stack = [fid] ∧
      ∃ bodyFv : FuncBody, allKernelEnv FuncId.expr_mk_fvar = some { numParams := 1, numResults := 1, rawBytes := spec_65.rawBytes } ∧
      Decode.decodeBody spec_65.rawBytes = some bodyFv ∧
      WasmTriple allKernelEnv (fun st => st = ⟨initLocals [fid], stP.globals, stP.mem, []⟩) bodyFv.instrs
        (FuncPost (fun stF => ∃ fvE : UInt32, stF.stack = [fvE] ∧ Kernel.memSizeBytes ≤ stF.mem.sizeBytes ∧
          ∃ AF : ArenaValid stF.mem stF.globals env [], ArenaMono AD AF ∧
          stF.mem.read32 (exprAddr valE + 12) = valBody ∧ stF.mem.read32 (exprAddr typeE + 12) = typeBody ∧
          ∀ (mW : ByteMem), stF.mem.store32 sp fvE = some mW →
            FusedPostBody (l2 := l2) (e2 := e2) (dRem := dRem) S valBody typeBody sp reqProp tok stF.globals mW))))

/-- Structured recursive callee completeness contract for the fused single-binder
    `(Lam, ForallE)` peeling loop of `$chk_verify_decl_pair` (`spec_247`) on `allKernelEnv`
    under `ArenaBudget` + `ArenaMono`. -/
def FusedDeclPairContract {m g env} {l2 e2 dRem : Nat}
    (S : CompleteState m g env) (valE typeE reqProp tok : UInt32) : Prop :=
  let gW := setAt g 10 (g 10 + 4); let vDom := m.read32 (exprAddr valE + 8); let tDom := m.read32 (exprAddr typeE + 8)
  WasmTriple allKernelEnv (fun st => st = ⟨initLocals [tDom], gW, m, []⟩) chkInferSortInstrs
    (FuncPost (fun st1 => ∃ u1 : UInt32, st1.stack = [u1] ∧ ¬(toInt32 u1 < 0) ∧
      (vDom = tDom → FusedAfterDom (l2 := l2) (e2 := e2) (dRem := dRem) S valE typeE reqProp tok st1.globals st1.mem) ∧
      (vDom ≠ tDom →
        ∃ A1 : ArenaValid st1.mem st1.globals env [], ArenaMono S.f3.arena A1 ∧
        WasmTriple allKernelEnv (fun st => st = ⟨initLocals [vDom], st1.globals, st1.mem, []⟩) chkInferSortInstrs
          (FuncPost (fun st2 => ∃ u2 : UInt32, st2.stack = [u2] ∧ ¬(toInt32 u2 < 0) ∧
            WasmTriple allKernelEnv (fun st => st = ⟨initLocals [vDom, tDom], st2.globals, st2.mem, []⟩)
              body_chk_require_def_eq_types.instrs
              (FuncPost (fun st3 => ∃ okD : UInt32, okD ≠ 0 ∧ st3.stack = [okD] ∧
                FusedAfterDom (l2 := l2) (e2 := e2) (dRem := dRem) S valE typeE reqProp tok st3.globals st3.mem)))))))

set_option maxRecDepth 8192 in
/-- **Real-Bytecode Fused `(Lam, ForallE)` Loop Completeness of `$chk_verify_decl_pair` (`spec_247`)**
    on `allKernelEnv` under `ArenaBudget` + `ArenaMono` + `CompleteState`.
    Covers both `v_dom = orig_t_dom` (pointer-identical domain fast path) and `v_dom ≠ orig_t_dom`
    (DefEq domain check), as well as `def` (`reqProp = 0`) and `thm` (`reqProp = 1`). -/
theorem verifyPairComplete_fused_lam_forall_allKernelEnv
    {m g env l1 e1 l2 e2 dRem} (S : CompleteState m g env) (B : ArenaBudget m g l1 e1 dRem) {valE typeE reqProp : UInt32}
    (hvV : S.f3.arena.exprValid valE) (htV : S.f3.arena.exprValid typeE)
    (hvLam : m.read32 (exprAddr valE) = 5) (htForall : m.read32 (exprAddr typeE) = 6)
    (hvbV : S.f3.arena.exprValid (m.read32 (exprAddr valE + 12))) (htbV : S.f3.arena.exprValid (m.read32 (exprAddr typeE + 12)))
    (hvdV : S.f3.arena.exprValid (m.read32 (exprAddr valE + 8))) (htdV : S.f3.arena.exprValid (m.read32 (exprAddr typeE + 8)))
    (hBodyNotPair : m.read32 (exprAddr (m.read32 (exprAddr valE + 12))) ≠ 5 ∨ m.read32 (exprAddr (m.read32 (exprAddr typeE + 12))) ≠ 6)
    (hSpLo : 0x3B000000 ≤ (g 10).toNat) (hSpHi : (g 10).toNat + 4 ≤ 0x3BFFFFF0)
    (hSave : ∃ bodyS : FuncBody, allKernelEnv FuncId.r2_lctx_save = some { numParams := 0, numResults := 1, rawBytes := spec_115.rawBytes } ∧
      Decode.decodeBody spec_115.rawBytes = some bodyS ∧
      ∃ tok : UInt32, WasmTriple allKernelEnv (fun st => st = ⟨initLocals [], setAt g 10 (g 10 + 4), m, []⟩) bodyS.instrs
        (FuncPost (fun st' => st'.stack = [tok] ∧ st'.globals = setAt g 10 (g 10 + 4) ∧ st'.mem = m)) ∧
        FusedDeclPairContract (l2 := l2) (e2 := e2) (dRem := dRem) S valE typeE reqProp tok) :
    ∃ body : FuncBody, Decode.decodeBody rawBody_chk_verify_decl_pair = some body ∧
      WasmTriple allKernelEnv (fun st => st = ⟨initLocals [valE, typeE, reqProp], g, m, []⟩) body.instrs
        (FuncPost (fun st' => st'.stack = [1] ∧ ArenaBudget st'.mem st'.globals l2 e2 dRem ∧
          ∃ S2 : CompleteState st'.mem st'.globals env, ArenaMono S.f3.arena S2.f3.arena)) := by
  have hsub := subVertical_allKernelEnv
  have h207 : allKernelEnv FuncId.chk_expr_a = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_a } := hsub.get (by decide) rfl
  have h208 : allKernelEnv FuncId.chk_expr_b = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_b } := hsub.get (by decide) rfl
  have h209 : allKernelEnv FuncId.chk_expr_c = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_c } := hsub.get (by decide) rfl
  have h210 : allKernelEnv FuncId.chk_expr_d = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_d } := hsub.get (by decide) rfl
  have h235 : allKernelEnv FuncId.chk_infer_sort = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_infer_sort } := hsub.get (by decide) rfl
  have h236 : allKernelEnv FuncId.chk_inst_if_loose = some { numParams := 3, numResults := 1, rawBytes := rawBody_chk_inst_if_loose } := rfl
  have h237 : allKernelEnv FuncId.chk_require_def_eq_types = some { numParams := 2, numResults := 1, rawBytes := rawBody_chk_require_def_eq_types } := hsub.get (by decide) rfl
  have h238 : allKernelEnv FuncId.chk_count_lam_forall = some { numParams := 2, numResults := 1, rawBytes := rawBody_chk_count_lam_forall } := hsub.get (by decide) rfl
  have h239 : allKernelEnv FuncId.chk_lctx_cleanup = some { numParams := 3, numResults := 0, rawBytes := rawBody_chk_lctx_cleanup } := rfl
  have h246 : allKernelEnv FuncId.chk_check_type = some { numParams := 2, numResults := 1, rawBytes := rawBody_chk_check_type } := hsub.get (by decide) rfl
  have h36 : allKernelEnv FuncId.level_is_zero = some { numParams := 1, numResults := 1, rawBytes := rawBody_level_is_zero } := hsub.get (by decide) rfl
  have hDec36 : Decode.decodeBody rawBody_level_is_zero = some ⟨0, [.localGet 0, .i32Eqz]⟩ := rfl
  obtain ⟨bodyS, hEnvS, hDecS, tok, hSaveTr, hContract⟩ := hSave
  refine ⟨⟨12, chkVerifyDeclPairInstrs⟩, decode_chk_verify_decl_pair_full, ?_⟩
  rintro _ rfl; unfold chkVerifyDeclPairInstrs chkVerifyDeclPairPrefix FuncPost; simp only [List.cons_append, List.nil_append]
  apply wp_localGet; apply wp_localGet; wasm_norm
  wasm_call h238 decode_chk_count_lam_forall (chk_count_lam_forall_one_triple hsub S.f3.arena hvV htV hvLam htForall hvbV htbV hBodyNotPair)
  · rfl
  · rintro stC ⟨hstkC, hgC, hmC⟩; rw [hstkC, hgC, hmC]; refine ⟨[1], rfl, ?_⟩
    apply wp_localSet; apply wp_localGet; wasm_norm; apply wp_i32Eqz; apply wp_ifElse_false (by decide); apply wp_nil
    apply wp_globalGet; apply wp_localSet; apply wp_localGet; apply wp_localGet; apply wp_i32Const; apply wp_i32Shl
    apply wp_i32Add; apply wp_i32Const; apply wp_i32GtU; wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    have hshl4 : (1 : UInt32) <<< (2 &&& 31) = 4 := by decide
    have hgtF : (boolToU32 ((0x3BFFFFF0 : UInt32) < g 10 + 4) != 0) = false := by
      have hle : ¬((0x3BFFFFF0 : UInt32) < g 10 + 4) := by
        rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_add]; have h4 : (4 : UInt32).toNat = 4 := rfl
        have hhi : (0x3BFFFFF0 : UInt32).toNat = 0x3BFFFFF0 := (by decide)
        rw [h4, hhi, Nat.mod_eq_of_lt (by omega)]; omega
      simp [hle, boolToU32]
    rw [hshl4]; apply wp_ifElse_false hgtF; apply wp_nil
    apply wp_localGet; apply wp_localGet; apply wp_i32Const; apply wp_i32Shl; apply wp_i32Add
    apply wp_globalSet; wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; rw [hshl4]
    apply wp_globalGet; apply wp_localSet; have hgW6 : setAt g 10 (g 10 + 4) 6 = 0 := by simp [setAt, B.lctxEmpty]
    rw [hgW6]; refine wp_call hEnvS hDecS (by rfl) (hSaveTr _ rfl) ?_
    rintro stSv ⟨hstkSv, hgSv, hmSv⟩; rw [hgSv, hmSv]; refine ⟨[tok], by simp [hstkSv, takeResults], ?_⟩
    apply wp_localSet; apply wp_block; apply wp_localGet; apply wp_localSet; apply wp_localGet; apply wp_localSet; apply wp_i32Const; apply wp_localSet; wasm_norm
    let gW := setAt g 10 (g 10 + 4)
    obtain ⟨SW, hMonoW⟩ := completeState_of_workStackB_mod S B rfl (g' := gW) (fun k hk => by dsimp only [gW]; simp [setAt, hk]) (fun _ _ => rfl)
    let hAW := SW.f3.arena; let vDom := m.read32 (exprAddr valE + 8); let tDom := m.read32 (exprAddr typeE + 8)
    let valBody := m.read32 (exprAddr valE + 12); let typeBody := m.read32 (exprAddr typeE + 12)
    let Inv : ByteState → Prop := fun st =>
      (st.globals = gW ∧ st.mem = m ∧ st.stack = [] ∧ st.locals 0 = valE ∧ st.locals 1 = typeE ∧ st.locals 2 = reqProp ∧
       st.locals 3 = g 10 ∧ st.locals 4 = 0 ∧ st.locals 5 = tok ∧ st.locals 6 = valE ∧ st.locals 7 = typeE ∧ st.locals 8 = 1 ∧ st.locals 9 = 0) ∨
      (st.stack = [] ∧ st.locals 0 = valE ∧ st.locals 1 = typeE ∧ st.locals 2 = reqProp ∧ st.locals 3 = g 10 ∧ st.locals 4 = 0 ∧ st.locals 5 = tok ∧
       st.locals 6 = valBody ∧ st.locals 7 = typeBody ∧ st.locals 8 = 1 ∧ st.locals 9 = 1 ∧
       FusedPostBody (l2 := l2) (e2 := e2) (dRem := dRem) S valBody typeBody (g 10) reqProp tok st.globals st.mem)
    let Meas : ByteState → Nat := fun st => if st.locals 9 = 0 then 1 else 0
    apply wp_block
    refine wp_loop Inv Meas (Or.inl ⟨rfl, rfl, rfl, by simp [setAt, initLocals], by simp [setAt, initLocals],
      by simp [setAt, initLocals], by simp [setAt], by simp [setAt], by simp [setAt],
      by simp [setAt], by simp [setAt], by simp [setAt], by simp [setAt]⟩) ?_
    intro k s ⟨hs, hmeas⟩
    rcases hs with ⟨hg, hm, hstk, hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9⟩ |
      ⟨hstk, hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9, hInstT⟩
    · cases s with | mk sl sg sm ss =>
      dsimp only at hg hm hstk hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9; cases hg; cases hm; cases hstk
      apply wp_localGet; apply wp_localGet; rw [hl9, hl8]; apply wp_i32GeU; apply wp_brIf (fun h => by cases h); intro _
      apply wp_localGet; rw [hl6]
      refine wp_call h208 decode_chk_expr_b (by rfl) (chk_expr_field_triple' hAW (hMonoW.1 valE hvV).1 8 ⟨rfl, by decide⟩ _ rfl) ?_
      rintro stB1 ⟨hstkB1, hgB1, hmB1⟩; rw [hgB1, hmB1]; refine ⟨[vDom], by simp [hstkB1, takeResults, vDom], ?_⟩
      apply wp_localSet; apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl7]
      refine wp_call h208 decode_chk_expr_b (by rfl) (chk_expr_field_triple' hAW (hMonoW.1 typeE htV).1 8 ⟨rfl, by decide⟩ _ rfl) ?_
      rintro stB2 ⟨hstkB2, hgB2, hmB2⟩; rw [hgB2, hmB2]; refine ⟨[tDom], by simp [hstkB2, takeResults, tDom], ?_⟩
      apply wp_localSet; apply wp_localGet; apply wp_localGet; apply wp_localGet
      simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl3, hl9]
      refine wp_call h236 Generated.Decoded.decode_chk_inst_if_loose (by rfl) (chk_inst_if_loose_zero_triple hsub hAW (hMonoW.1 tDom htdV).1 _ rfl) ?_
      rintro stI1 ⟨hstkI1, hgI1, hmI1⟩; rw [hgI1, hmI1]; refine ⟨[tDom], by simp [hstkI1, takeResults], ?_⟩
      apply wp_localSet; apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]; apply wp_i32Eqz
      have htdNe0 : (tDom == 0) = false := beq_false_of_ne (S.f3.arena.expr_valid_ne0 tDom htdV)
      apply wp_brIf (fun h => by simp [boolToU32, htdNe0] at h); intro _
      apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
      refine wp_call h235 Proofs.VerticalF2.decode_chk_infer_sort (by rfl) (hContract _ rfl) ?_
      rintro st1 ⟨u1, hstk1, hu1, hSame, hDiff⟩; refine ⟨[u1], by simp [hstk1, takeResults], ?_⟩
      apply wp_i32Const; apply wp_i32LtS
      have hu1F : (boolToU32 (decide (toInt32 u1 < toInt32 0)) != 0) = false := by have h0 : toInt32 0 = 0 := rfl; simp [h0, hu1, boolToU32]
      apply wp_brIf (fun h => by rw [hu1F] at h; cases h); intro _
      let domIf : List Instr := [.localGet 10, .localGet 12, .i32Ne, .ifElse .empty [
        .localGet 10, .localGet 3, .localGet 9, .call FuncId.chk_inst_if_loose, .localSet 10, .localGet 10, .i32Eqz, .brIf 3,
        .localGet 10, .call FuncId.chk_infer_sort, .i32Const 0, .i32LtS, .brIf 3,
        .localGet 10, .localGet 11, .call FuncId.chk_require_def_eq_types, .i32Eqz, .brIf 3] []]
      have hif : WasmWP allKernelEnv domIf ⟨setAt (setAt (setAt sl 10 vDom) 12 tDom) 11 tDom, st1.globals, st1.mem, []⟩
          (fun c stD => c = .normal ∧ stD.stack = [] ∧ stD.locals 0 = valE ∧ stD.locals 1 = typeE ∧ stD.locals 2 = reqProp ∧
            stD.locals 3 = g 10 ∧ stD.locals 4 = 0 ∧ stD.locals 5 = tok ∧ stD.locals 6 = valE ∧ stD.locals 7 = typeE ∧
            stD.locals 8 = 1 ∧ stD.locals 9 = 0 ∧ stD.locals 11 = tDom ∧
            FusedAfterDom (l2 := l2) (e2 := e2) (dRem := dRem) S valE typeE reqProp tok stD.globals stD.mem) := by
        dsimp only [domIf]; apply wp_localGet; apply wp_localGet
        simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]; apply wp_i32Ne
        by_cases hDomEq : vDom = tDom
        · apply wp_ifElse_false (by simp [hDomEq, boolToU32]); apply wp_nil; apply wp_nil
          exact ⟨rfl, rfl, by simp [setAt, hl0], by simp [setAt, hl1], by simp [setAt, hl2], by simp [setAt, hl3],
            by simp [setAt, hl4], by simp [setAt, hl5], by simp [setAt, hl6], by simp [setAt, hl7], by simp [setAt, hl8],
            by simp [setAt, hl9], by simp [setAt], hSame hDomEq⟩
        · apply wp_ifElse_true (by simp [bne_iff_ne, hDomEq, boolToU32]); obtain ⟨A1, hMono1, hSort2Tr⟩ := hDiff hDomEq
          apply wp_localGet; apply wp_localGet; apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl3, hl9]
          refine wp_call h236 Generated.Decoded.decode_chk_inst_if_loose (by rfl) (chk_inst_if_loose_zero_triple hsub A1 (hMono1.1 vDom hvdV).1 _ rfl) ?_
          rintro stI2 ⟨hstkI2, hgI2, hmI2⟩; rw [hgI2, hmI2]; refine ⟨[vDom], by simp [hstkI2, takeResults], ?_⟩
          apply wp_localSet; apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]; apply wp_i32Eqz
          have hvdNe0 : (vDom == 0) = false := beq_false_of_ne (S.f3.arena.expr_valid_ne0 vDom hvdV)
          apply wp_brIf (fun h => by simp [boolToU32, hvdNe0] at h); intro _
          apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
          refine wp_call h235 Proofs.VerticalF2.decode_chk_infer_sort (by rfl) (hSort2Tr _ rfl) ?_
          rintro st2 ⟨u2, hstk2, hu2, hReqTr⟩; refine ⟨[u2], by simp [hstk2, takeResults], ?_⟩
          apply wp_i32Const; apply wp_i32LtS
          have hu2F : (boolToU32 (decide (toInt32 u2 < toInt32 0)) != 0) = false := by have h0 : toInt32 0 = 0 := rfl; simp [h0, hu2, boolToU32]
          apply wp_brIf (fun h => by rw [hu2F] at h; cases h); intro _
          apply wp_localGet; apply wp_localGet; simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
          refine wp_call h237 Generated.Decoded.decode_chk_require_def_eq_types (by rfl) (hReqTr _ rfl) ?_
          rintro st3 ⟨okD, hokD, hstk3, hAfter3⟩; refine ⟨[okD], by simp [hstk3, takeResults], ?_⟩
          apply wp_i32Eqz; apply wp_brIf (fun h => by simp [boolToU32, beq_false_of_ne hokD] at h); intro _; apply wp_nil; apply wp_nil
          exact ⟨rfl, rfl, by simp [setAt, hl0], by simp [setAt, hl1], by simp [setAt, hl2], by simp [setAt, hl3],
            by simp [setAt, hl4], by simp [setAt, hl5], by simp [setAt, hl6], by simp [setAt, hl7], by simp [setAt, hl8],
            by simp [setAt, hl9], by simp [setAt], hAfter3⟩
      refine wp_seq (is1 := domIf) (wp_conseq hif ?_)
      rintro c ⟨slD, gD, mD, ssD⟩ ⟨rfl, hssD, hd0, hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8, hd9, hd11, hAD⟩
      dsimp only at hssD hd0 hd1 hd2 hd3 hd4 hd5 hd6 hd7 hd8 hd9 hd11 hAD; cases hssD
      obtain ⟨AD, hMonoD, htNmD, htBiD, hvbD, htbD, bodyP, hEnvP, hDecP, hPushTr⟩ := hAD
      have htVD : AD.exprValid typeE := (hMonoD.1 typeE htV).1
      apply wp_localGet; rw [hd7]
      refine wp_call h207 decode_chk_expr_a (by rfl) (chk_expr_field_triple' AD htVD 4 ⟨rfl, by decide⟩ _ rfl) ?_
      rintro stA ⟨hstkA, hgA, hmA⟩; rw [hgA, hmA]; refine ⟨[m.read32 (exprAddr typeE + 4)], by simp [hstkA, takeResults, htNmD], ?_⟩
      apply wp_localGet; rw [hd11]; apply wp_i32Const; apply wp_localGet; rw [hd7]
      refine wp_call h210 decode_chk_expr_d (by rfl) (chk_expr_field_triple' AD htVD 16 ⟨rfl, by decide⟩ _ rfl) ?_
      rintro stD ⟨hstkD, hgD, hmD⟩; rw [hgD, hmD]; refine ⟨[m.read32 (exprAddr typeE + 16)], by simp [hstkD, takeResults, htBiD], ?_⟩
      refine wp_call hEnvP hDecP (by rfl) (hPushTr _ rfl) ?_
      rintro stP ⟨fid, hfid0, hstkP, bodyFv, hEnvFv, hDecFv, hFvTr⟩; refine ⟨[fid], by simp [hstkP, takeResults], ?_⟩
      apply wp_localSet; apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]; apply wp_i32Eqz
      apply wp_brIf (fun h => by simp [boolToU32, beq_false_of_ne hfid0] at h); intro _
      apply wp_localGet; apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hd3, hd9]
      apply wp_i32Const; apply wp_i32Shl; apply wp_i32Add
      have hsp0 : g 10 + (0 : UInt32) <<< (2 &&& 31) = g 10 := by change g 10 + 0 = g 10; exact UInt32.add_zero _
      rw [hsp0]; apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
      refine wp_call hEnvFv hDecFv (by rfl) (hFvTr _ rfl) ?_
      rintro stF ⟨fvE, hstkF, hszF, AF, hMonoF, hvbF, htbF, hInstT⟩; refine ⟨[fvE], by simp [hstkF, takeResults], ?_⟩
      have hms : Kernel.memSizeBytes = 2147483648 := rfl
      apply wp_i32Store0 (by omega); intro mW hmW
      let hAW' : ArenaValid mW stF.globals env [] :=
        Proofs.InferAppBinder.ArenaValid.of_workStackB_mod AF (ByteMem.store32_sizeBytes hmW) (fun _ _ => rfl)
          (fun x hx => ByteMem.read8_store32_disjoint hmW (by omega) (by omega))
      have hMonoFW : ArenaMono S.f3.arena hAW' := hMonoD.trans (hMonoF.trans ⟨fun _ h => ⟨h, rfl⟩, fun _ h => ⟨h, rfl⟩⟩)
      have hReadDisj : ∀ e : UInt32, S.f3.arena.exprValid e → mW.read32 (exprAddr e + 12) = stF.mem.read32 (exprAddr e + 12) := by
        intro e he; have hlt := S.f3.arena.expr_valid_lt e he; have hea := exprAddr_toNat e hlt
        have hmax : exprMaxEntries = 20971519 := rfl; have h12 : (12 : UInt32).toNat = 12 := rfl
        have hdisj : ∀ k : UInt32, k.toNat < 4 → mW.read8 (exprAddr e + 12 + k) = stF.mem.read8 (exprAddr e + 12 + k) := fun k hk =>
          ByteMem.read8_store32_disjoint hmW (by omega)
            (Or.inl (by rw [UInt32.toNat_add, UInt32.toNat_add, h12, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega))
        unfold ByteMem.read32; have h0 := hdisj 0 (by decide); simp only [UInt32.add_zero] at h0
        rw [h0, hdisj 1 (by decide), hdisj 2 (by decide), hdisj 3 (by decide)]
      apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hd6]
      refine wp_call h209 decode_chk_expr_c (by rfl) (chk_expr_field_triple' hAW' (hMonoFW.1 valE hvV).1 12 ⟨rfl, by decide⟩ _ rfl) ?_
      rintro stC1 ⟨hstkC1, hgC1, hmC1⟩; rw [hgC1, hmC1]; refine ⟨[valBody], by simp [hstkC1, takeResults, hReadDisj valE hvV, hvbF, valBody], ?_⟩
      apply wp_localSet; apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hd7]
      refine wp_call h209 decode_chk_expr_c (by rfl) (chk_expr_field_triple' hAW' (hMonoFW.1 typeE htV).1 12 ⟨rfl, by decide⟩ _ rfl) ?_
      rintro stC2 ⟨hstkC2, hgC2, hmC2⟩; rw [hgC2, hmC2]; refine ⟨[typeBody], by simp [hstkC2, takeResults, hReadDisj typeE htV, htbF, typeBody], ?_⟩
      apply wp_localSet; apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hd9]
      apply wp_i32Const; apply wp_i32Add; apply wp_localSet; apply wp_br
      refine ⟨Or.inr ⟨rfl, by simp [setAt, hd0], by simp [setAt, hd1], by simp [setAt, hd2], by simp [setAt, hd3],
        by simp [setAt, hd4], by simp [setAt, hd5], by simp [setAt], by simp [setAt], by simp [setAt, hd8], by simp [setAt], hInstT mW hmW⟩, ?_⟩
      dsimp only [Meas] at hmeas ⊢; simp [setAt, hl9] at hmeas ⊢; omega
    · cases s with | mk sl sg sm ss =>
      dsimp only at hstk hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9; cases hstk
      apply wp_localGet; apply wp_localGet; rw [hl9, hl8]; apply wp_i32GeU; apply wp_brIf
      · intro _; apply wp_localGet; apply wp_localGet; apply wp_localGet; rw [hl7, hl3, hl8]
        refine wp_call h236 Generated.Decoded.decode_chk_inst_if_loose (by rfl) (hInstT _ rfl) ?_
        rintro stT ⟨curT, hcurT0, hstkT, hSortT⟩; refine ⟨[curT], by simp [hstkT, takeResults], ?_⟩
        apply wp_localSet; apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]; apply wp_i32Eqz
        apply wp_brIf (fun h => by simp [boolToU32, beq_false_of_ne hcurT0] at h); intro _
        apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]
        refine wp_call h235 Proofs.VerticalF2.decode_chk_infer_sort (by rfl) (hSortT _ rfl) ?_
        rintro stS ⟨lvl, hstkS, hlvl, hReq, hInstV⟩; refine ⟨[lvl], by simp [hstkS, takeResults], ?_⟩
        apply wp_localSet; apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]; apply wp_i32Const; apply wp_i32LtS
        have hlvlF : (boolToU32 (decide (toInt32 lvl < toInt32 0)) != 0) = false := by have h0 : toInt32 0 = 0 := rfl; simp [h0, hlvl, boolToU32]
        apply wp_brIf (fun h => by rw [hlvlF] at h; cases h); intro _
        apply wp_localGet; apply wp_localGet; simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl2]
        wasm_call h36 hDec36 (level_is_zero_triple allKernelEnv lvl stS.globals stS.mem)
        · rfl
        · rintro stZ ⟨hstkZ, hgZ, hmZ⟩; rw [hstkZ, hgZ, hmZ]; refine ⟨[boolToU32 (lvl == 0)], rfl, ?_⟩
          apply wp_i32Eqz; apply wp_i32And
          have hPropF : ((reqProp &&& boolToU32 (boolToU32 (lvl == 0) == 0)) != 0) = false := by
            rcases hReq with rfl | rfl <;> simp [boolToU32]
          apply wp_ifElse_false hPropF; apply wp_nil
          apply wp_localGet; apply wp_localGet; apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl6, hl3, hl8]
          refine wp_call h236 Generated.Decoded.decode_chk_inst_if_loose (by rfl) (hInstV _ rfl) ?_
          rintro stV ⟨curV, hcurV0, hstkV, bodyC, hDecC, hChkTr⟩; refine ⟨[curV], by simp [hstkV, takeResults], ?_⟩
          apply wp_localSet; apply wp_localGet; simp only [setAt, beq_self_eq_true, ↓reduceIte]; apply wp_i32Eqz
          apply wp_brIf (fun h => by simp [boolToU32, beq_false_of_ne hcurV0] at h); intro _
          apply wp_localGet; apply wp_localGet; simp only [setAt, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
          refine wp_call h246 hDecC (by rfl) (hChkTr _ rfl) ?_
          rintro stC ⟨ok, hok0, hstkC, hClTr⟩; refine ⟨[ok], by simp [hstkC, takeResults], ?_⟩
          apply wp_i32Eqz; apply wp_brIf (fun h => by simp [boolToU32, beq_false_of_ne hok0] at h); intro _
          apply wp_localGet; apply wp_localGet; apply wp_localGet; simp only [setAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl4, hl5, hl3]
          refine wp_call h239 Generated.Decoded.decode_chk_lctx_cleanup (by rfl) (hClTr _ rfl) ?_
          rintro stCl ⟨_, hB2, S2, hMono2⟩; refine ⟨[], by simp [takeResults], ?_⟩
          apply wp_i32Const; apply wp_ret; exact ⟨Or.inr trivial, rfl, hB2, S2, hMono2⟩
      · intro h; cases h

end Proofs.Completeness
