import Proofs.Completeness.WorkStackB

/-!
  `Proofs.Completeness.LetComplete` — Real-Bytecode `LetE` (`tag = 7`, `$chk_infer_let`,
  `spec_243`, `Generated.Decoded.body_chk_infer_let`) Body Completeness on
  `Generated.All.allKernelEnv` under `ArenaBudget` + `ArenaMono`.
-/

namespace Proofs.Completeness

open Wasm Wasm.Hoare Wasm.VCG Kernel Spec Generated.Vertical Generated.All Generated.Decoded
open Proofs.VerticalCore Proofs.ByteSteps Proofs.VerticalLeaf Proofs.VerticalMid
open VerticalSoundness Proofs.VerticalF2 VerticalSoundnessF2
open Proofs.VerticalF3 VerticalSoundnessF3 Proofs.DeclAlloc Proofs.ArenaAlloc
open Proofs.InitValid

-- =============================================================================
-- Real-Bytecode `$chk_infer_let` (`spec_243`) Body Completeness on `allKernelEnv`
-- =============================================================================

/-- Recursive callee completeness bundle for single-binder `$chk_infer_let` (`spec_243`)
    on `allKernelEnv` under `ArenaBudget` + `ArenaMono`. -/
def LetBodyContract {m g env} {l2 e2 l3 e3 dRem : Nat}
    (S : CompleteState m g env) (e : UInt32) (nm : VName) (tyV valV bodyV : VExpr)
    (tok : UInt32) : Prop :=
  let gW := setAt g 10 (g 10 + 8)
  let tyE := m.read32 (exprAddr e + 8)
  let valE := m.read32 (exprAddr e + 12)
  let bodyE := m.read32 (exprAddr e + 16)
  WasmTriple allKernelEnv (fun st => st = ⟨initLocals [tyE], gW, m, []⟩) chkInferSortInstrs
    (FuncPost (fun st1 => ∃ uLvl : UInt32, st1.stack = [uLvl] ∧ ¬(toInt32 uLvl < 0) ∧
      ∃ bodyI : FuncBody, Decode.decodeBody rawBody_infer_type = some bodyI ∧
      WasmTriple allKernelEnv (fun st => st = ⟨initLocals [valE], st1.globals, st1.mem, []⟩) bodyI.instrs
        (FuncPost (fun st2 => ∃ valTy : UInt32, valTy ≠ 0 ∧ st2.stack = [valTy] ∧
          WasmTriple allKernelEnv (fun st => st = ⟨initLocals [valTy, tyE], st2.globals, st2.mem, []⟩)
            body_chk_require_def_eq_types.instrs
            (FuncPost (fun st3 => ∃ ok : UInt32, ok ≠ 0 ∧ st3.stack = [ok] ∧
              ∃ A3 : ArenaValid st3.mem st3.globals env [], ArenaMono S.f3.arena A3 ∧
              ∃ bodyP : FuncBody, allKernelEnv FuncId.r2_lctx_push = some { numParams := 4, numResults := 1, rawBytes := spec_111.rawBytes } ∧
              Decode.decodeBody spec_111.rawBytes = some bodyP ∧
              WasmTriple allKernelEnv (fun st => st = ⟨initLocals [nm, tyE, valE, 0], st3.globals, st3.mem, []⟩) bodyP.instrs
                (FuncPost (fun st4 => ∃ fid : UInt32, fid ≠ 0 ∧ st4.stack = [fid] ∧
                  ∃ bodyFv : FuncBody, allKernelEnv FuncId.expr_mk_fvar = some { numParams := 1, numResults := 1, rawBytes := spec_65.rawBytes } ∧
                  Decode.decodeBody spec_65.rawBytes = some bodyFv ∧
                  WasmTriple allKernelEnv (fun st => st = ⟨initLocals [fid], st4.globals, st4.mem, []⟩) bodyFv.instrs
                    (FuncPost (fun st5 => ∃ fvE : UInt32, st5.stack = [fvE] ∧
                      Kernel.memSizeBytes ≤ st5.mem.sizeBytes ∧
                      st5.mem.read32 (exprAddr e + 16) = bodyE ∧
                      ∀ (mW : ByteMem), mW.sizeBytes = st5.mem.sizeBytes →
                        mW.read32 (g 10) = fvE → mW.read32 (g 10 + 4) = valE →
                        WasmTriple allKernelEnv (fun st => st = ⟨initLocals [bodyE, g 10, 1], st5.globals, mW, []⟩)
                          body_chk_inst_if_loose.instrs
                          (FuncPost (fun st6 => ∃ bodyInst : UInt32, bodyInst ≠ 0 ∧ st6.stack = [bodyInst] ∧
                            WasmTriple allKernelEnv (fun st => st = ⟨initLocals [bodyInst], st6.globals, st6.mem, []⟩) bodyI.instrs
                              (FuncPost (fun st7 => ∃ bodyTy : UInt32, bodyTy ≠ 0 ∧ st7.stack = [bodyTy] ∧
                                ∃ bodyR : FuncBody, allKernelEnv FuncId.r2_lctx_restore = some { numParams := 1, numResults := 0, rawBytes := spec_116.rawBytes } ∧
                                Decode.decodeBody spec_116.rawBytes = some bodyR ∧
                                WasmTriple allKernelEnv (fun st => st = ⟨initLocals [tok], setAt st7.globals 6 0, st7.mem, []⟩) bodyR.instrs
                                  (FuncPost (fun st8 => st8.stack = [] ∧
                                    ArenaBudget st8.mem st8.globals l2 e2 dRem ∧
                                    ∃ S2 : CompleteState st8.mem st8.globals env,
                                      ArenaMono S.f3.arena S2.f3.arena ∧ S2.f3.arena.exprValid bodyTy ∧
                                      st8.mem.read32 (g 10) = fvE ∧ st8.mem.read32 (g 10 + 4) = valE ∧
                                      S2.f3.arena.exprValid fvE ∧
                                      ((st8.mem.read32 (exprAddr bodyTy + 28) &&& 1) = 0 →
                                        Spec.HasType env [] (.letE nm tyV valV bodyV) (S2.f3.arena.denoteExpr bodyTy) ∧
                                        WasmTriple allKernelEnv (fun st => st = ⟨initLocals [tok], st8.globals, st8.mem, []⟩) bodyR.instrs
                                          (FuncPost (fun st9 => st9.stack = [] ∧ st9.globals = st8.globals ∧ st9.mem = st8.mem))) ∧
                                      ((st8.mem.read32 (exprAddr bodyTy + 28) &&& 1) ≠ 0 →
                                        let fid' := st8.mem.read32 (exprAddr fvE + 4)
                                        ∃ bodyAbs : FuncBody, allKernelEnv FuncId.expr_abstract1 = some { numParams := 2, numResults := 1, rawBytes := spec_75.rawBytes } ∧
                                        Decode.decodeBody spec_75.rawBytes = some bodyAbs ∧
                                        WasmTriple allKernelEnv (fun st => st = ⟨initLocals [bodyTy, fid'], st8.globals, st8.mem, []⟩) bodyAbs.instrs
                                          (FuncPost (fun stA => ∃ absE : UInt32, stA.stack = [absE] ∧
                                            ∃ bodyInst1 : FuncBody, allKernelEnv FuncId.expr_instantiate1 = some { numParams := 2, numResults := 1, rawBytes := spec_77.rawBytes } ∧
                                            Decode.decodeBody spec_77.rawBytes = some bodyInst1 ∧
                                            WasmTriple allKernelEnv (fun st => st = ⟨initLocals [absE, valE], stA.globals, stA.mem, []⟩) bodyInst1.instrs
                                              (FuncPost (fun stB => ∃ res : UInt32, res ≠ 0 ∧ stB.stack = [res] ∧
                                                ArenaBudget stB.mem stB.globals l3 e3 dRem ∧
                                                ∃ S3 : CompleteState stB.mem stB.globals env,
                                                  ArenaMono S2.f3.arena S3.f3.arena ∧ S3.f3.arena.exprValid res ∧
                                                  Spec.HasType env [] (.letE nm tyV valV bodyV) (S3.f3.arena.denoteExpr res) ∧
                                                  WasmTriple allKernelEnv (fun st => st = ⟨initLocals [tok], stB.globals, stB.mem, []⟩) bodyR.instrs
                                                    (FuncPost (fun st9 => st9.stack = [] ∧ st9.globals = stB.globals ∧ st9.mem = stB.mem)))))))))))))))))))))))

set_option maxRecDepth 8192 in
/-- **Real-Bytecode `$chk_infer_let` (`spec_243`, `body_chk_infer_let`) Body Completeness**
    on `allKernelEnv` for `LetE nm ty val body` (`tag = 7`, `body` not `LetE`) under
    `ArenaBudget` + `ArenaMono` + `CompleteState`. -/
theorem chk_infer_let_body_complete_allKernelEnv
    {m g env l1 e1 l2 e2 l3 e3 dRem} (S : CompleteState m g env) (B : ArenaBudget m g l1 e1 dRem)
    {e : UInt32} {nm : VName} {tyV valV bodyV : VExpr}
    (heV : S.f3.arena.exprValid e) (heD : S.f3.arena.denoteExpr e = .letE nm tyV valV bodyV)
    (hBodyNotLet : m.read32 (exprAddr (m.read32 (exprAddr e + 16))) ≠ 7)
    (hSpLo : 0x3B000000 ≤ (g 10).toNat) (hSpHi : (g 10).toNat + 8 ≤ 0x3BFFFFF0)
    (hG41 : g 41 = 0)
    (hSave : ∃ bodyS : FuncBody, allKernelEnv FuncId.r2_lctx_save = some { numParams := 0, numResults := 1, rawBytes := spec_115.rawBytes } ∧
      Decode.decodeBody spec_115.rawBytes = some bodyS ∧
      ∃ tok : UInt32, WasmTriple allKernelEnv (fun st => st = ⟨initLocals [], g, m, []⟩) bodyS.instrs
        (FuncPost (fun st' => st'.stack = [tok] ∧ st'.globals = g ∧ st'.mem = m)) ∧
      LetBodyContract (l2 := l2) (e2 := e2) (l3 := l3) (e3 := e3) (dRem := dRem) S e nm tyV valV bodyV tok)
    (hl3Le : l3 ≤ l2) (he3Le : e3 ≤ e2) :
    WasmTriple allKernelEnv
      (fun st => st = ⟨initLocals [e], g, m, []⟩)
      body_chk_infer_let.instrs
      (FuncPost (fun st' =>
        ∃ ty : UInt32, ty ≠ 0 ∧ st'.stack = [ty] ∧
          ArenaBudget st'.mem st'.globals l3 e3 dRem ∧
          ∃ S' : CompleteState st'.mem st'.globals env,
            ArenaMono S.f3.arena S'.f3.arena ∧ S'.f3.arena.exprValid ty ∧
            Spec.HasType env [] (.letE nm tyV valV bodyV) (S'.f3.arena.denoteExpr ty))) := by
  have h206 : allKernelEnv FuncId.chk_expr_tag = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_tag } := subVertical_allKernelEnv.get (by decide) rfl
  have h207 : allKernelEnv FuncId.chk_expr_a = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_a } := subVertical_allKernelEnv.get (by decide) rfl
  have h208 : allKernelEnv FuncId.chk_expr_b = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_b } := subVertical_allKernelEnv.get (by decide) rfl
  have h209 : allKernelEnv FuncId.chk_expr_c = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_c } := subVertical_allKernelEnv.get (by decide) rfl
  have h210 : allKernelEnv FuncId.chk_expr_d = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_d } := subVertical_allKernelEnv.get (by decide) rfl
  have h212 : allKernelEnv FuncId.chk_expr_flags = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_expr_flags } := subVertical_allKernelEnv.get (by decide) rfl
  have h235 : allKernelEnv FuncId.chk_infer_sort = some { numParams := 1, numResults := 1, rawBytes := rawBody_chk_infer_sort } := subVertical_allKernelEnv.get (by decide) rfl
  have h236 : allKernelEnv FuncId.chk_inst_if_loose = some { numParams := 3, numResults := 1, rawBytes := rawBody_chk_inst_if_loose } := rfl
  have h237 : allKernelEnv FuncId.chk_require_def_eq_types = some { numParams := 2, numResults := 1, rawBytes := rawBody_chk_require_def_eq_types } := subVertical_allKernelEnv.get (by decide) rfl
  have h244 : allKernelEnv FuncId.infer_type = some { numParams := 1, numResults := 1, rawBytes := rawBody_infer_type } := subVertical_allKernelEnv.get (by decide) rfl
  have hspec := S.f3.arena.expr_node_spec e heV; rw [heD] at hspec
  obtain ⟨htag, hnmEq, htyV, _, hvalV, _, hbodyV, _⟩ := hspec
  obtain ⟨bodyS, h115, hdecS, tok, hTrS, hContract⟩ := hSave
  have hms : Kernel.memSizeBytes = 2147483648 := rfl
  have hmax : exprMaxEntries = 20971519 := rfl
  have heLt := S.f3.arena.expr_valid_lt e heV
  have hea := exprAddr_toNat e heLt
  rintro _ rfl; unfold body_chk_infer_let FuncPost; dsimp only
  apply wp_globalGet; apply wp_localSet; apply wp_globalGet; apply wp_localSet
  refine wp_call h115 hdecS (by rfl) (hTrS _ rfl) ?_
  rintro stS ⟨hstkS, hgS, hmS⟩; refine ⟨[tok], by simp [hstkS, takeResults], ?_⟩; rw [hgS, hmS]
  apply wp_localSet; apply wp_localGet; apply wp_localSet; apply wp_i32Const; apply wp_localSet
  -- Count loop (1 iteration)
  apply wp_block
  let cntInv : StatePred := fun s =>
    s.globals = g ∧ s.mem = m ∧ s.stack = [] ∧ s.locals 0 = e ∧ s.locals 1 = g 10 ∧
    s.locals 3 = g 6 ∧ s.locals 13 = tok ∧
    ((s.locals 4 = e ∧ s.locals 5 = 0) ∨ (s.locals 4 = m.read32 (exprAddr e + 16) ∧ s.locals 5 = 1))
  refine wp_loop cntInv (fun s => if s.locals 5 = 0 then 1 else 0) ?_ ?_
  · exact ⟨rfl, rfl, rfl, by simp [setAt, initLocals], by simp [setAt], by simp [setAt], by simp [setAt],
      Or.inl ⟨by simp [setAt, initLocals], by simp [setAt]⟩⟩
  · intro _ s ⟨⟨hgs, hms', hstks, hl0, hl1, hl3, hl13, hcase⟩, hmeas⟩
    rcases s with ⟨loc, gs, ms, stks⟩; dsimp only at hgs hms' hstks hl0 hl1 hl3 hl13 hcase hmeas
    cases hgs; cases hms'; cases hstks
    rcases hcase with ⟨hl4, hl5⟩ | ⟨hl4, hl5⟩
    · apply wp_localGet; rw [hl4]
      refine wp_call h206 decode_chk_expr_tag (by rfl) (chk_expr_field_triple' S.f3.arena heV 0 ⟨rfl, by decide⟩ _ rfl) ?_
      rintro stT ⟨hstkT, hgT, hmT⟩; rw [show m.read32 (exprAddr e + 0) = 7 by simpa using htag] at hstkT
      refine ⟨[7], by simp [hstkT, takeResults], ?_⟩; rw [hgT, hmT]
      apply wp_i32Const; apply wp_i32Ne
      refine wp_brIf (fun h => by simp [boolToU32] at h) (fun _ => ?_)
      apply wp_localGet; rw [hl5]; apply wp_i32Const; apply wp_i32Add; apply wp_localSet
      apply wp_localGet; wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl4]
      refine wp_call h210 decode_chk_expr_d (by rfl) (chk_expr_field_triple' S.f3.arena heV 16 ⟨rfl, by decide⟩ _ rfl) ?_
      rintro stD ⟨hstkD, hgD, hmD⟩; refine ⟨[m.read32 (exprAddr e + 16)], by simp [hstkD, takeResults], ?_⟩; rw [hgD, hmD]
      apply wp_localSet; apply wp_br; wasm_norm
      exact ⟨⟨rfl, rfl, rfl, by simp [setAt, hl0], by simp [setAt, hl1], by simp [setAt, hl3], by simp [setAt, hl13],
        Or.inr ⟨by simp [setAt], by simp [setAt]⟩⟩, by simp [setAt, hl5] at hmeas ⊢; omega⟩
    · apply wp_localGet; rw [hl4]
      refine wp_call h206 decode_chk_expr_tag (by rfl) (chk_expr_field_triple' S.f3.arena hbodyV 0 ⟨rfl, by decide⟩ _ rfl) ?_
      rintro stT ⟨hstkT, hgT, hmT⟩
      refine ⟨[m.read32 (exprAddr (m.read32 (exprAddr e + 16)) + 0)], by simp [hstkT, takeResults], ?_⟩; rw [hgT, hmT]
      apply wp_i32Const; apply wp_i32Ne
      have hne7 : m.read32 (exprAddr (m.read32 (exprAddr e + 16)) + 0) ≠ 7 := by simpa using hBodyNotLet
      refine wp_brIf (fun _ => ?_) (fun h => by
        have hbt : (m.read32 (exprAddr (m.read32 (exprAddr e + 16)) + 0) != 7) = true := by rw [bne_iff_ne]; exact hne7
        rw [hbt] at h; simp [boolToU32] at h)
      have h2s : (2 : UInt32) &&& 31 = 2 := (by decide)
      have hsp4 : (g 10 + ((1 : UInt32) <<< (2 &&& 31))).toNat = (g 10).toNat + 4 := by
        rw [h2s, UInt32.toNat_add]; have : ((1 : UInt32) <<< 2).toNat = 4 := by decide
        rw [this, Nat.mod_eq_of_lt (by omega)]
      have hsp8 : (g 10 + ((1 : UInt32) <<< (2 &&& 31)) + ((1 : UInt32) <<< (2 &&& 31))).toNat = (g 10).toNat + 8 := by
        rw [UInt32.toNat_add, hsp4, h2s]; have : ((1 : UInt32) <<< 2).toNat = 4 := by decide
        rw [this, Nat.mod_eq_of_lt (by omega)]
      have hsp8Eq : g 10 + ((1 : UInt32) <<< (2 &&& 31)) + ((1 : UInt32) <<< (2 &&& 31)) = g 10 + 8 := by
        apply u32_eq_of_toNat; rw [hsp8, UInt32.toNat_add]; have : (8 : UInt32).toNat = 8 := rfl
        rw [this, Nat.mod_eq_of_lt (by omega)]
      have hsp4Eq : g 10 + ((1 : UInt32) <<< (2 &&& 31)) = g 10 + 4 := by
        apply u32_eq_of_toNat; rw [hsp4, UInt32.toNat_add]; have : (4 : UInt32).toNat = 4 := rfl
        rw [this, Nat.mod_eq_of_lt (by omega)]
      apply wp_localGet; apply wp_localGet; apply wp_i32Const; apply wp_i32Shl; apply wp_i32Add; apply wp_localSet
      apply wp_localGet; apply wp_localGet; apply wp_i32Const; apply wp_i32Shl; apply wp_i32Add; apply wp_i32Const; apply wp_i32GtU
      wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl1, hl5]
      have hnotGt : ¬((0x3BFFFFF0 : UInt32) < g 10 + ((1 : UInt32) <<< (2 &&& 31)) + ((1 : UInt32) <<< (2 &&& 31))) := by
        rw [UInt32.lt_iff_toNat_lt, hsp8]; have : (0x3BFFFFF0 : UInt32).toNat = 0x3BFFFFF0 := rfl; omega
      apply wp_ifElse_false (by rw [decide_eq_false hnotGt]; decide); apply wp_nil
      apply wp_localGet; apply wp_localGet; apply wp_i32Const; apply wp_i32Shl; apply wp_i32Add; apply wp_globalSet
      wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hl5, hsp8Eq]
      -- Inner block
      apply wp_block
      apply wp_localGet; apply wp_localSet; apply wp_i32Const; apply wp_localSet
      -- Down loop (1 iteration)
      apply wp_block
      let gW := setAt g 10 (g 10 + 8)
      obtain ⟨S_gW, hMono_gW⟩ := completeState_of_workStackB_mod (g' := gW) S B rfl (fun k hk => by dsimp [gW, setAt]; rw [beq_false_of_ne hk]; rfl) (fun _ _ => rfl)
      let hA_gW : ArenaValid m gW env [] := S_gW.f3.arena
      let downPost : ByteState → Prop := fun stD =>
        ∃ fvE : UInt32,
          WasmTriple allKernelEnv (fun st => st = ⟨initLocals [m.read32 (exprAddr e + 16), g 10, 1], stD.globals, stD.mem, []⟩)
            body_chk_inst_if_loose.instrs
            (FuncPost (fun st6 => ∃ bodyInst : UInt32, bodyInst ≠ 0 ∧ st6.stack = [bodyInst] ∧
              ∃ bodyI : FuncBody, Decode.decodeBody rawBody_infer_type = some bodyI ∧
              WasmTriple allKernelEnv (fun st => st = ⟨initLocals [bodyInst], st6.globals, st6.mem, []⟩) bodyI.instrs
                (FuncPost (fun st7 => ∃ bodyTy : UInt32, bodyTy ≠ 0 ∧ st7.stack = [bodyTy] ∧
                  ∃ bodyR : FuncBody, allKernelEnv FuncId.r2_lctx_restore = some { numParams := 1, numResults := 0, rawBytes := spec_116.rawBytes } ∧
                  Decode.decodeBody spec_116.rawBytes = some bodyR ∧
                  WasmTriple allKernelEnv (fun st => st = ⟨initLocals [tok], setAt st7.globals 6 0, st7.mem, []⟩) bodyR.instrs
                    (FuncPost (fun st8 => st8.stack = [] ∧
                      ArenaBudget st8.mem st8.globals l2 e2 dRem ∧
                      ∃ S2 : CompleteState st8.mem st8.globals env,
                        ArenaMono S.f3.arena S2.f3.arena ∧ S2.f3.arena.exprValid bodyTy ∧
                        st8.mem.read32 (g 10) = fvE ∧ st8.mem.read32 (g 10 + 4) = m.read32 (exprAddr e + 12) ∧
                        S2.f3.arena.exprValid fvE ∧
                        ((st8.mem.read32 (exprAddr bodyTy + 28) &&& 1) = 0 →
                          Spec.HasType env [] (.letE nm tyV valV bodyV) (S2.f3.arena.denoteExpr bodyTy) ∧
                          WasmTriple allKernelEnv (fun st => st = ⟨initLocals [tok], st8.globals, st8.mem, []⟩) bodyR.instrs
                            (FuncPost (fun st9 => st9.stack = [] ∧ st9.globals = st8.globals ∧ st9.mem = st8.mem))) ∧
                        ((st8.mem.read32 (exprAddr bodyTy + 28) &&& 1) ≠ 0 →
                          let fid' := st8.mem.read32 (exprAddr fvE + 4)
                          ∃ bodyAbs : FuncBody, allKernelEnv FuncId.expr_abstract1 = some { numParams := 2, numResults := 1, rawBytes := spec_75.rawBytes } ∧
                          Decode.decodeBody spec_75.rawBytes = some bodyAbs ∧
                          WasmTriple allKernelEnv (fun st => st = ⟨initLocals [bodyTy, fid'], st8.globals, st8.mem, []⟩) bodyAbs.instrs
                            (FuncPost (fun stA => ∃ absE : UInt32, stA.stack = [absE] ∧
                              ∃ bodyInst1 : FuncBody, allKernelEnv FuncId.expr_instantiate1 = some { numParams := 2, numResults := 1, rawBytes := spec_77.rawBytes } ∧
                              Decode.decodeBody spec_77.rawBytes = some bodyInst1 ∧
                              WasmTriple allKernelEnv (fun st => st = ⟨initLocals [absE, m.read32 (exprAddr e + 12)], stA.globals, stA.mem, []⟩) bodyInst1.instrs
                                (FuncPost (fun stB => ∃ res : UInt32, res ≠ 0 ∧ stB.stack = [res] ∧
                                  ArenaBudget stB.mem stB.globals l3 e3 dRem ∧
                                  ∃ S3 : CompleteState stB.mem stB.globals env,
                                    ArenaMono S2.f3.arena S3.f3.arena ∧ S3.f3.arena.exprValid res ∧
                                    Spec.HasType env [] (.letE nm tyV valV bodyV) (S3.f3.arena.denoteExpr res) ∧
                                    WasmTriple allKernelEnv (fun st => st = ⟨initLocals [tok], stB.globals, stB.mem, []⟩) bodyR.instrs
                                      (FuncPost (fun st9 => st9.stack = [] ∧ st9.globals = stB.globals ∧ st9.mem = stB.mem)))))))))))))
      let downInv : StatePred := fun s =>
        s.stack = [] ∧ s.locals 1 = g 10 ∧ s.locals 2 = g 10 + 4 ∧ s.locals 3 = g 6 ∧
        s.locals 5 = 1 ∧ s.locals 13 = tok ∧
        ((s.globals = gW ∧ s.mem = m ∧ s.locals 4 = e ∧ s.locals 6 = 0) ∨
         (s.locals 4 = m.read32 (exprAddr e + 16) ∧ s.locals 6 = 1 ∧ downPost s))
      refine wp_loop downInv (fun s => if s.locals 6 = 0 then 1 else 0) ?_ ?_
      · exact ⟨rfl, by simp [setAt, hl1], by simp [setAt, hl1, hl5, hsp4Eq], by simp [setAt, hl3],
          by simp [setAt, hl5], by simp [setAt, hl13],
          Or.inl ⟨rfl, rfl, by simp [setAt, hl0], by simp [setAt]⟩⟩
      · intro _ sd ⟨⟨hdstk, hdl1, hdl2, hdl3, hdl5, hdl13, hdcase⟩, hdmeas⟩
        rcases sd with ⟨dloc, dgs, dms, dstks⟩; dsimp only at hdstk hdl1 hdl2 hdl3 hdl5 hdl13 hdcase hdmeas
        cases hdstk
        rcases hdcase with ⟨hdg, hdm, hdl4, hdl6⟩ | ⟨hdl4, hdl6, hdp⟩
        · cases hdg; cases hdm
          apply wp_localGet; apply wp_localGet; apply wp_i32GeU; rw [hdl6, hdl5]
          refine wp_brIf (fun h => by simp [boolToU32] at h) (fun _ => ?_)
          have heV_gW : hA_gW.exprValid e := (hMono_gW.1 _ heV).1
          have htyV_gW : hA_gW.exprValid (m.read32 (exprAddr e + 8)) := (hMono_gW.1 _ htyV).1
          have hvalV_gW : hA_gW.exprValid (m.read32 (exprAddr e + 12)) := (hMono_gW.1 _ hvalV).1
          apply wp_localGet; rw [hdl4]
          refine wp_call h208 decode_chk_expr_b (by rfl) (chk_expr_field_triple' hA_gW heV_gW 8 ⟨rfl, by decide⟩ _ rfl) ?_
          rintro stB ⟨hstkB, hgB, hmB⟩; refine ⟨[m.read32 (exprAddr e + 8)], by simp [hstkB, takeResults], ?_⟩; rw [hgB, hmB]
          apply wp_localGet; apply wp_localGet; rw [hdl1, hdl6]
          refine wp_call h236 Generated.Decoded.decode_chk_inst_if_loose (by rfl) (chk_inst_if_loose_zero_triple subVertical_allKernelEnv hA_gW htyV_gW _ rfl) ?_
          rintro stIL1 ⟨hstkIL1, hgIL1, hmIL1⟩; refine ⟨[m.read32 (exprAddr e + 8)], by simp [hstkIL1, takeResults], ?_⟩; rw [hgIL1, hmIL1]
          apply wp_localSet; apply wp_localGet; apply wp_i32Eqz; wasm_norm
          refine wp_brIf (fun h => by rw [beq_false_of_ne (S.f3.arena.expr_valid_ne0 _ htyV)] at h; simp [boolToU32] at h) (fun _ => ?_)
          apply wp_localGet; wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hdl4]
          refine wp_call h209 decode_chk_expr_c (by rfl) (chk_expr_field_triple' hA_gW heV_gW 12 ⟨rfl, by decide⟩ _ rfl) ?_
          rintro stC ⟨hstkC, hgC, hmC⟩; refine ⟨[m.read32 (exprAddr e + 12)], by simp [hstkC, takeResults], ?_⟩; rw [hgC, hmC]
          apply wp_localGet; apply wp_localGet; wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hdl1, hdl6]
          refine wp_call h236 Generated.Decoded.decode_chk_inst_if_loose (by rfl) (chk_inst_if_loose_zero_triple subVertical_allKernelEnv hA_gW hvalV_gW _ rfl) ?_
          rintro stIL2 ⟨hstkIL2, hgIL2, hmIL2⟩; refine ⟨[m.read32 (exprAddr e + 12)], by simp [hstkIL2, takeResults], ?_⟩; rw [hgIL2, hmIL2]
          apply wp_localSet; apply wp_localGet; apply wp_i32Eqz; wasm_norm
          refine wp_brIf (fun h => by rw [beq_false_of_ne (S.f3.arena.expr_valid_ne0 _ hvalV)] at h; simp [boolToU32] at h) (fun _ => ?_)
          apply wp_globalGet; apply wp_i32Eqz
          have hgW41 : gW 41 = 0 := by simp [gW, setAt, hG41]
          rw [hgW41]; apply wp_ifElse_true (by decide)
          apply wp_localGet; wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
          refine wp_call h235 VerticalF2.decode_chk_infer_sort (by rfl) (hContract _ rfl) ?_
          rintro st1 ⟨uLvl', hstk1, huNonneg, bodyI, hdecI, hTrVal⟩
          refine ⟨[uLvl'], by simp [hstk1, takeResults], ?_⟩
          apply wp_i32Const; apply wp_i32LtS
          refine wp_brIf (fun h => by have h0 : toInt32 0 = 0 := rfl; rw [h0] at h; simp [huNonneg, boolToU32] at h) (fun _ => ?_)
          apply wp_localGet; wasm_norm
          refine wp_call h244 hdecI (by rfl) (hTrVal _ rfl) ?_
          rintro st2 ⟨valTy, hvalTy0, hstk2, hTrReq⟩
          refine ⟨[valTy], by simp [hstk2, takeResults], ?_⟩
          apply wp_localSet; apply wp_localGet; apply wp_i32Eqz; wasm_norm
          refine wp_brIf (fun h => by rw [beq_false_of_ne hvalTy0] at h; simp [boolToU32] at h) (fun _ => ?_)
          apply wp_localGet; apply wp_localGet; wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
          refine wp_call h237 Generated.Decoded.decode_chk_require_def_eq_types (by rfl) (hTrReq _ rfl) ?_
          rintro st3 ⟨ok, hok0, hstk3, A3, hMono3, bodyP, h111, hdecP, hTrP⟩
          refine ⟨[ok], by simp [hstk3, takeResults], ?_⟩
          apply wp_i32Eqz
          refine wp_brIf (fun h => by rw [beq_false_of_ne hok0] at h; simp [boolToU32] at h) (fun _ => ?_)
          apply wp_nil
          apply wp_localGet; wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hdl4]
          obtain ⟨heV3, heD3⟩ := hMono3.1 e heV
          have hnm3 : st3.mem.read32 (exprAddr e + 4) = nm := by
            have hs3 := A3.expr_node_spec e heV3; rw [heD3, heD] at hs3; exact hs3.2.1
          refine wp_call h207 decode_chk_expr_a (by rfl) (chk_expr_field_triple' A3 heV3 4 ⟨rfl, by decide⟩ _ rfl) ?_
          rintro stA ⟨hstkA, hgA, hmA⟩; rw [hnm3] at hstkA; refine ⟨[nm], by simp [hstkA, takeResults], ?_⟩; rw [hgA, hmA]
          apply wp_localGet; apply wp_localGet; apply wp_i32Const; wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
          refine wp_call h111 hdecP (by rfl) (hTrP _ rfl) ?_
          rintro st4 ⟨fid, hfid0, hstk4, bodyFv, h65, hdecFv, hTrFv⟩
          refine ⟨[fid], by simp [hstk4, takeResults], ?_⟩
          apply wp_localSet; apply wp_localGet; apply wp_i32Eqz; wasm_norm
          refine wp_brIf (fun h => by rw [beq_false_of_ne hfid0] at h; simp [boolToU32] at h) (fun _ => ?_)
          apply wp_localGet; apply wp_localGet; apply wp_i32Const; apply wp_i32Shl; apply wp_i32Add
          apply wp_localGet; wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hdl1, hdl6]
          refine wp_call h65 hdecFv (by rfl) (hTrFv _ rfl) ?_
          rintro st5 ⟨fvE, hstk5, hsz5, hbody5, hAfterStore⟩
          refine ⟨[fvE], by simp [hstk5, takeResults], ?_⟩
          have h0s : ((0 : UInt32) <<< (2 &&& 31)) = 0 := by decide
          rw [h0s, UInt32.add_zero]
          apply wp_i32Store0 (by omega); intro mW1 hmW1
          have hszW1 := ByteMem.store32_sizeBytes hmW1
          apply wp_localGet; apply wp_localGet; apply wp_i32Const; apply wp_i32Shl; apply wp_i32Add; apply wp_localGet
          wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hdl2, hdl6, h0s, UInt32.add_zero]
          have hsp4N : (g 10 + 4).toNat = (g 10).toNat + 4 := by
            rw [UInt32.toNat_add]; have : (4 : UInt32).toNat = 4 := rfl; rw [this, Nat.mod_eq_of_lt (by omega)]
          apply wp_i32Store0 (by rw [hszW1]; omega); intro mW2 hmW2
          have hszW2 := ByteMem.store32_sizeBytes hmW2
          have hrW2_0 : mW2.read32 (g 10) = fvE := by
            have hdisj : ∀ k : UInt32, k.toNat < 4 → mW2.read8 (g 10 + k) = mW1.read8 (g 10 + k) := fun k hk =>
              ByteMem.read8_store32_disjoint hmW2 (by omega) (Or.inl (by rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega))
            have hEq : mW2.read32 (g 10) = mW1.read32 (g 10) := by
              unfold ByteMem.read32; have h0 := hdisj 0 (by decide); simp only [UInt32.add_zero] at h0
              rw [h0, hdisj 1 (by decide), hdisj 2 (by decide), hdisj 3 (by decide)]
            rw [hEq, read32_store32_self' hmW1 (by omega)]
          have hrW2_4 : mW2.read32 (g 10 + 4) = m.read32 (exprAddr e + 12) :=
            read32_store32_self' hmW2 (by omega)
          have hrBodyW2 : mW2.read32 (exprAddr e + 16) = m.read32 (exprAddr e + 16) := by
            have h16 : (exprAddr e + 16).toNat = 0x06800000 + e.toNat * 32 + 16 := by
              rw [UInt32.toNat_add, hea]; have : (16 : UInt32).toNat = 16 := rfl; omega
            have hdisj : ∀ k : UInt32, k.toNat < 4 → mW2.read8 (exprAddr e + 16 + k) = st5.mem.read8 (exprAddr e + 16 + k) := fun k hk => by
              rw [ByteMem.read8_store32_disjoint hmW2 (by omega) (Or.inl (by rw [UInt32.toNat_add, h16, Nat.mod_eq_of_lt (by omega)]; omega)),
                  ByteMem.read8_store32_disjoint hmW1 (by omega) (Or.inl (by rw [UInt32.toNat_add, h16, Nat.mod_eq_of_lt (by omega)]; omega))]
            have hEq : mW2.read32 (exprAddr e + 16) = st5.mem.read32 (exprAddr e + 16) := by
              unfold ByteMem.read32; have h0 := hdisj 0 (by decide); simp only [UInt32.add_zero] at h0
              rw [h0, hdisj 1 (by decide), hdisj 2 (by decide), hdisj 3 (by decide)]
            rw [hEq, hbody5]
          -- `chk_expr_d(e)` on `mW2` returns `bodyE`
          have hTrD : WasmTriple allKernelEnv (fun st => st = ⟨initLocals [e], st5.globals, mW2, []⟩)
              (exprFieldInstrs 0x06800010)
              (FuncPost (fun st' => st'.stack = [m.read32 (exprAddr e + 16)] ∧ st'.globals = st5.globals ∧ st'.mem = mW2)) := by
            rintro _ rfl; unfold exprFieldInstrs FuncPost; apply wp_i32Const; apply wp_localGet; apply wp_i32Const; apply wp_i32Shl; apply wp_i32Add; wasm_norm
            have h5s : (5 : UInt32) &&& 31 = 5 := by decide
            have hEqD : (0x06800010 : UInt32) + e <<< (5 &&& 31) = exprAddr e + 16 := by
              rw [h5s]; apply u32_eq_of_toNat
              have hsh : (e <<< 5).toNat = e.toNat * 32 := by
                rw [UInt32.toNat_shiftLeft]; have : (5 : UInt32).toNat % 32 = 5 := by decide
                rw [this, Nat.shiftLeft_eq]; simp only [Nat.pow_succ, Nat.pow_zero]; omega
              rw [UInt32.toNat_add, UInt32.toNat_add, hsh, hea]
              have h16n : (16 : UInt32).toNat = 16 := rfl; have hb : (0x06800010 : UInt32).toNat = 0x06800010 := rfl
              rw [h16n, hb, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
            rw [hEqD]; have h16n : (16 : UInt32).toNat = 16 := rfl
            apply wp_i32Load0 (by rw [UInt32.toNat_add, hea, h16n, Nat.mod_eq_of_lt (by omega), hszW2, hszW1]; omega); apply wp_nil
            exact ⟨Or.inl rfl, by rw [hrBodyW2], rfl, rfl⟩
          apply wp_localGet; wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hdl4]
          refine wp_call h210 decode_chk_expr_d (by rfl) (hTrD _ rfl) ?_
          rintro stD ⟨hstkD, hgD, hmD⟩; refine ⟨[m.read32 (exprAddr e + 16)], by simp [hstkD, takeResults], ?_⟩; rw [hgD, hmD]
          apply wp_localSet; apply wp_localGet; apply wp_i32Const; apply wp_i32Add; apply wp_localSet; apply wp_br; wasm_norm
          refine ⟨⟨rfl, by simp [setAt, hdl1], by simp [setAt, hdl2], by simp [setAt, hdl3], by simp [setAt, hdl5], by simp [setAt, hdl13],
            Or.inr ⟨by simp [setAt], by simp [setAt, hdl6], fvE, ?_⟩⟩, by simp [setAt, hdl6] at hdmeas ⊢; omega⟩
          have hPost := hAfterStore mW2 (by rw [hszW2, hszW1]) hrW2_0 hrW2_4
          intro st hst; refine wp_conseq (hPost st hst) ?_
          rintro c st6 ⟨hc6, bodyInst, hbi0, hstk6, hTr6⟩
          exact ⟨hc6, bodyInst, hbi0, hstk6, bodyI, hdecI, hTr6⟩
        · -- `i = 1 ≥ 1`: exit down loop!
          apply wp_localGet; apply wp_localGet; apply wp_i32GeU; rw [hdl6, hdl5]
          refine wp_brIf (fun _ => ?_) (fun h => by simp [boolToU32] at h)
          obtain ⟨fvE, hTrInst⟩ := hdp
          apply wp_localGet; apply wp_localGet; apply wp_localGet; rw [hdl4, hdl1, hdl5]
          refine wp_call h236 Generated.Decoded.decode_chk_inst_if_loose (by rfl) (hTrInst _ rfl) ?_
          rintro st6 ⟨bodyInst, hbi0, hstk6, bodyI, hdecI, hTrBody⟩
          refine ⟨[bodyInst], by simp [hstk6, takeResults], ?_⟩
          apply wp_localSet; apply wp_localGet; apply wp_i32Eqz; wasm_norm
          refine wp_brIf (fun h => by rw [beq_false_of_ne hbi0] at h; simp [boolToU32] at h) (fun _ => ?_)
          apply wp_localGet; wasm_norm
          refine wp_call h244 hdecI (by rfl) (hTrBody _ rfl) ?_
          rintro st7 ⟨bodyTy, hbt0, hstk7, bodyR, h116, hdecR, hTrR⟩
          refine ⟨[bodyTy], by simp [hstk7, takeResults], ?_⟩
          apply wp_localSet; apply wp_localGet; wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hdl3, B.lctxEmpty]
          apply wp_globalSet; apply wp_localGet; wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hdl13]
          refine wp_call h116 hdecR (by rfl) (hTrR _ rfl) ?_
          rintro st8 ⟨hstk8, B2, S2, hMono2, hbtV2, hsp0_8, hsp4_8, hfvV2, hNoFv, hHasFv⟩
          refine ⟨[], by simp [hstk8, takeResults], ?_⟩
          apply wp_localGet; apply wp_i32Eqz; wasm_norm
          refine wp_brIf (fun h => by rw [beq_false_of_ne hbt0] at h; simp [boolToU32] at h) (fun _ => ?_)
          apply wp_localGet; apply wp_localSet; wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hdl5]
          -- Up loop: 0 or 1 iteration
          apply wp_block
          let upInv : StatePred := fun s =>
            s.stack = [] ∧ s.locals 1 = g 10 ∧ s.locals 2 = g 10 + 4 ∧ s.locals 13 = tok ∧
            ((s.globals = st8.globals ∧ s.mem = st8.mem ∧ s.locals 6 = 1 ∧ s.locals 11 = bodyTy) ∨
             (s.locals 6 = 0 ∧ s.locals 11 ≠ 0 ∧ ArenaBudget s.mem s.globals l3 e3 dRem ∧
              ∃ S3 : CompleteState s.mem s.globals env,
                ArenaMono S2.f3.arena S3.f3.arena ∧ S3.f3.arena.exprValid (s.locals 11) ∧
                Spec.HasType env [] (.letE nm tyV valV bodyV) (S3.f3.arena.denoteExpr (s.locals 11)) ∧
                WasmTriple allKernelEnv (fun st => st = ⟨initLocals [tok], s.globals, s.mem, []⟩) bodyR.instrs
                  (FuncPost (fun st9 => st9.stack = [] ∧ st9.globals = s.globals ∧ st9.mem = s.mem))))
          refine wp_loop upInv (fun s => if s.locals 6 = 0 then 0 else 1) ?_ ?_
          · exact ⟨rfl, by simp [setAt, hdl1], by simp [setAt, hdl2], by simp [setAt, hdl13],
              Or.inl ⟨rfl, rfl, by simp [setAt], by simp [setAt]⟩⟩
          · intro _ su ⟨⟨hustk, hul1, hul2, hul13, hucase⟩, humeas⟩
            rcases su with ⟨uloc, ugs, ums, ustks⟩; dsimp only at hustk hul1 hul2 hul13 hucase humeas
            cases hustk
            rcases hucase with ⟨hug, hum, hul6, hul11⟩ | ⟨hul6, hul11_0, B3, S3, hMono3, hresV3, hTyp3, hTrR3⟩
            · cases hug; cases hum
              apply wp_localGet; rw [hul6]; apply wp_i32Eqz
              refine wp_brIf (fun h => by simp [boolToU32] at h) (fun _ => ?_)
              apply wp_localGet; rw [hul11]
              refine wp_call h212 decode_chk_expr_flags (by rfl) (chk_expr_field28_triple S2.f3.arena hbtV2 28 ⟨rfl, by decide⟩ _ rfl) ?_
              rintro stFl ⟨hstkFl, hgFl, hmFl⟩
              refine ⟨[st8.mem.read32 (exprAddr bodyTy + 28)], by simp [hstkFl, takeResults], ?_⟩; rw [hgFl, hmFl]
              apply wp_i32Const; apply wp_i32And; apply wp_i32Eqz
              by_cases hfvBit : (st8.mem.read32 (exprAddr bodyTy + 28) &&& 1) = 0
              · -- Early exit: `bodyTy` contains no fvars!
                refine wp_brIf (fun _ => ?_) (fun h => by rw [hfvBit] at h; simp [boolToU32] at h)
                obtain ⟨hTypNoFv, hTrR2⟩ := hNoFv hfvBit
                apply wp_localGet; rw [hul13]
                refine wp_call h116 hdecR (by rfl) (hTrR2 _ rfl) ?_
                rintro st9 ⟨hstk9, hg9, hm9⟩; refine ⟨[], by simp [hstk9, takeResults], ?_⟩; rw [hg9, hm9]
                apply wp_localGet; rw [hul1]; apply wp_globalSet; apply wp_localGet; rw [hul11]; apply wp_ret
                have B2' : ArenaBudget st8.mem (setAt st8.globals 10 (g 10)) l3 e3 dRem :=
                  (arenaBudget_of_workStackB_mod B2 rfl (fun k hk => by dsimp [setAt]; rw [beq_false_of_ne hk]; rfl) (fun _ _ => rfl)).mono hl3Le he3Le (Nat.le_refl _)
                obtain ⟨S2', hMono2'⟩ := completeState_of_workStackB_mod (g' := setAt st8.globals 10 (g 10)) S2 B2 rfl (fun k hk => by dsimp [setAt]; rw [beq_false_of_ne hk]; rfl) (fun _ _ => rfl)
                obtain ⟨hbtV2', hbtD2'⟩ := hMono2'.1 bodyTy hbtV2
                exact ⟨Or.inr trivial, bodyTy, hbt0, rfl, B2', S2', (hMono2.trans hMono2'), hbtV2', by rw [hbtD2']; exact hTypNoFv⟩
              · -- `bodyTy` contains fvars -> run `expr_abstract1` + `expr_instantiate1`!
                refine wp_brIf (fun h => by rw [beq_false_of_ne hfvBit] at h; simp [boolToU32] at h) (fun _ => ?_)
                obtain ⟨bodyAbs, h75, hdecAbs, hTrAbs⟩ := hHasFv hfvBit
                apply wp_localGet; rw [hul6]; apply wp_i32Const; apply wp_i32Sub; apply wp_localSet
                have h1m1 : (1 : UInt32) - 1 = 0 := rfl
                have h0s : ((0 : UInt32) <<< (2 &&& 31)) = 0 := by decide
                have hsz8 := S2.f3.arena.mem_size
                apply wp_localGet; apply wp_localGet; apply wp_i32Const; apply wp_i32Shl; apply wp_i32Add
                wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hul1, h1m1, h0s, UInt32.add_zero]
                apply wp_i32Load0 (by omega); rw [hsp0_8]
                refine wp_call h207 decode_chk_expr_a (by rfl) (chk_expr_field_triple' S2.f3.arena hfvV2 4 ⟨rfl, by decide⟩ _ rfl) ?_
                rintro stFa ⟨hstkFa, hgFa, hmFa⟩
                refine ⟨[st8.mem.read32 (exprAddr fvE + 4)], by simp [hstkFa, takeResults], ?_⟩; rw [hgFa, hmFa]
                apply wp_localSet
                have hsp4N : (g 10 + 4).toNat = (g 10).toNat + 4 := by
                  rw [UInt32.toNat_add]; have : (4 : UInt32).toNat = 4 := rfl; rw [this, Nat.mod_eq_of_lt (by omega)]
                apply wp_localGet; apply wp_localGet; apply wp_i32Const; apply wp_i32Shl; apply wp_i32Add
                wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hul2, h1m1, h0s, UInt32.add_zero]
                apply wp_i32Load0 (by omega); rw [hsp4_8]; apply wp_localSet
                apply wp_localGet; apply wp_localGet; wasm_norm; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hul11]
                refine wp_call h75 hdecAbs (by rfl) (hTrAbs _ rfl) ?_
                rintro stA ⟨absE, hstkA, bodyInst1, h77, hdecInst1, hTrInst1⟩
                refine ⟨[absE], by simp [hstkA, takeResults], ?_⟩
                apply wp_localGet; wasm_norm
                refine wp_call h77 hdecInst1 (by rfl) (hTrInst1 _ rfl) ?_
                rintro stB ⟨res, hres0, hstkB, B3, S3, hMono3, hresV3, hTyp3, hTrR3⟩
                refine ⟨[res], by simp [hstkB, takeResults], ?_⟩
                apply wp_localSet; apply wp_br; wasm_norm
                exact ⟨⟨rfl, by simp [setAt, hul1], by simp [setAt, hul2], by simp [setAt, hul13],
                  Or.inr ⟨by simp [setAt], by simp [setAt, hres0], B3, S3, hMono3, by simp [setAt, hresV3],
                    by simp [setAt, hTyp3], hTrR3⟩⟩, by change 0 < _; split at humeas; exact absurd (hul6.symm.trans ‹_›) (by decide); omega⟩
            · -- Up loop exit (`loc 6 = 0`): restore lctx + `g 10 := sp0` + return `res`!
              apply wp_localGet; rw [hul6]; apply wp_i32Eqz
              refine wp_brIf (fun _ => ?_) (fun h => by simp [boolToU32] at h)
              apply wp_localGet; rw [hul13]
              refine wp_call h116 hdecR (by rfl) (hTrR3 _ rfl) ?_
              rintro st9 ⟨hstk9, hg9, hm9⟩; refine ⟨[], by simp [takeResults], ?_⟩; rw [hg9, hm9]
              apply wp_localGet; rw [hul1]; apply wp_globalSet; apply wp_localGet; apply wp_ret
              have B3' : ArenaBudget ums (setAt ugs 10 (g 10)) l3 e3 dRem :=
                arenaBudget_of_workStackB_mod B3 rfl (fun k hk => by dsimp [setAt]; rw [beq_false_of_ne hk]; rfl) (fun _ _ => rfl)
              obtain ⟨S3', hMono3'⟩ := completeState_of_workStackB_mod (g' := setAt ugs 10 (g 10)) S3 B3 rfl (fun k hk => by dsimp [setAt]; rw [beq_false_of_ne hk]; rfl) (fun _ _ => rfl)
              obtain ⟨hresV3', hresD3'⟩ := hMono3'.1 (uloc 11) hresV3
              exact ⟨Or.inr trivial, uloc 11, hul11_0, rfl, B3', S3', (hMono2.trans (hMono3.trans hMono3')), hresV3', by rw [hresD3']; exact hTyp3⟩

end Proofs.Completeness
